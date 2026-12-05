module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keita Ishizuka, "Classification of binary,
   ternary and quaternary Hermitian LCD codes", arXiv:2610.30561 (v1),
   https://arxiv.org/abs/2610.30561. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2610_30561.Defs

import all Papers.arxiv_2610_30561.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ternary Euclidean LCD Mass Formula and Length-16 Lower Bound

This file proves the closed-form mass formula of Carlet, Mesnager, Tang, and Qi (2019) for ternary
(`q = 3`) Euclidean LCD codes across all four parity cases of `(n, k)` (Section 2.2 of Ishizuka,
arXiv:2610.30561v1), together with the Section 4 lower bounds for ternary length `16`
(`> 7.68 × 10^12` equivalence classes, `> 23 TB` at 3 bytes per class).

## Main declarations

* `Papers.«arxiv-2610.30561».L3Formula`: computable closed-form formula matching the four parity
  cases of Section 2.2 verbatim via `qBinom 9`.
* `Papers.«arxiv-2610.30561».numAllLCD_ternary_eq`:
  `numAllLCD (RingEquiv.refl (ZMod 3)) n k = L3Formula n k` for `0 < k < n`.
* `Papers.«arxiv-2610.30561».ternary_len16_rat_lower_bound` and
  `Papers.«arxiv-2610.30561».ternary_len16_storage_lower_bound`: Section 4 numerical bounds.
-/

public section

open Matrix Module TauCeti

namespace Papers.arxiv_2610_30561

/-! ### 1. Computable closed-form formula `L3Formula` -/

/-- Computable closed-form expression for `L_3[n, k]` (Carlet–Mesnager–Tang–Qi 2019; Section 2.2),
matching all four parity cases verbatim via `qBinom 9` (with `χ((-1)^(n/2)) = (-1)^(n/2)` in
`𝔽_3`). -/
@[expose] def L3Formula (n k : ℕ) : ℕ :=
  if k % 2 = 1 then
    if n % 2 = 0 then
      3 ^ ((k * (n - k) - 1) / 2) *
        (if (n / 2) % 2 = 0 then 3 ^ (n / 2) - 1 else 3 ^ (n / 2) + 1) *
        qBinom 9 (n / 2 - 1) ((k - 1) / 2)
    else
      3 ^ ((k + 1) * (n - k) / 2) * qBinom 9 ((n - 1) / 2) ((k - 1) / 2)
  else
    if n % 2 = 1 then
      3 ^ (k * (n - k + 1) / 2) * qBinom 9 ((n - 1) / 2) (k / 2)
    else
      3 ^ (k * (n - k) / 2) * qBinom 9 (n / 2) (k / 2)

/-! ### 2. Ternary quadratic geometry and discriminant invariants -/

section TernaryMassFormula

private abbrev σ₃ : ZMod 3 ≃+* ZMod 3 := RingEquiv.refl (ZMod 3)

private lemma qBinom_mul_prod_pow_sub_one_3 (q M : ℕ) :
    ∀ r : ℕ, r ≤ M →
      qBinom q M r * ∏ j ∈ Finset.range r, (q ^ (r - j) - 1) =
        ∏ j ∈ Finset.range r, (q ^ (M - j) - 1) := by
  intro r; induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    have hprod_l : ∏ j ∈ Finset.range (r + 1), (q ^ (r + 1 - j) - 1) =
        (q ^ (r + 1) - 1) * ∏ j ∈ Finset.range r, (q ^ (r - j) - 1) := by
      rw [Finset.prod_range_succ', Nat.sub_zero, mul_comm]
      exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by congr 2; omega)
    rw [hprod_l, Finset.prod_range_succ, ← mul_assoc, qBinom_mul_pow_sub_one q M r,
      mul_right_comm, ih (Nat.le_of_succ_le hr)]

private lemma mem_refl_galoisDual_iff_3 {n : ℕ} {V : LinearCode (ZMod 3) (Fin n)}
    {y : Fin n → ZMod 3} : y ∈ σ₃.galoisDual V ↔ ∀ x ∈ V, x ⬝ᵥ y = 0 := by
  simp [dotProduct]

private lemma mem_refl_galoisDual_span_singleton_3 {n : ℕ} {v y : Fin n → ZMod 3} :
    y ∈ σ₃.galoisDual (Submodule.span (ZMod 3) {v}) ↔ v ⬝ᵥ y = 0 := by
  rw [mem_refl_galoisDual_iff_3]
  constructor
  · intro h; exact h v (Submodule.subset_span rfl)
  · intro h x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [smul_dotProduct, h, smul_zero]

/-- Orthogonal complement of an anisotropic vector `v ∈ V` (`v ⬝ᵥ v ≠ 0`) inside a ternary LCD
subspace `V` is LCD of codimension `1` in `V`. -/
private lemma orthCompl_anisotropic_zmod3 {n : ℕ} {V : LinearCode (ZMod 3) (Fin n)}
    (hLCD : IsGaloisLCD σ₃ V) {v : Fin n → ZMod 3} (hv : v ∈ V) (hvv : v ⬝ᵥ v ≠ 0) :
    IsGaloisLCD σ₃ (V ⊓ σ₃.galoisDual (Submodule.span (ZMod 3) {v})) ∧
      Module.finrank (ZMod 3) ↥(V ⊓ σ₃.galoisDual (Submodule.span (ZMod 3) {v})) + 1 =
        Module.finrank (ZMod 3) V := by
  set L : LinearCode (ZMod 3) (Fin n) := Submodule.span (ZMod 3) {v}
  set V' : LinearCode (ZMod 3) (Fin n) := V ⊓ σ₃.galoisDual L
  have hproj : ∀ y ∈ V, y - ((y ⬝ᵥ v) * (v ⬝ᵥ v)⁻¹) • v ∈ V' := fun y hy ↦ by
    refine ⟨V.sub_mem hy (V.smul_mem _ hv), mem_refl_galoisDual_span_singleton_3.mpr ?_⟩
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hvv, mul_one,
      dotProduct_comm, sub_self]
  have hLCD' : IsGaloisLCD σ₃ V' := by
    rw [isGaloisLCD_iff_galoisHull_eq_bot, eq_bot_iff]
    intro x hx
    rw [mem_galoisHull] at hx
    rcases hx with ⟨⟨hxV, hxL⟩, hxV'⟩
    have hvx : v ⬝ᵥ x = 0 := mem_refl_galoisDual_span_singleton_3.mp hxL
    have hxdual : x ∈ σ₃.galoisDual V := mem_refl_galoisDual_iff_3.mpr fun y hy ↦ by
      have h1 : (y - ((y ⬝ᵥ v) * (v ⬝ᵥ v)⁻¹) • v) ⬝ᵥ x = 0 :=
        mem_refl_galoisDual_iff_3.mp hxV' _ (hproj y hy)
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, hvx, mul_zero, sub_zero] at h1
      exact h1
    have hmem : x ∈ galoisHull σ₃ V := mem_galoisHull.mpr ⟨hxV, hxdual⟩
    rw [isGaloisLCD_iff_galoisHull_eq_bot.mp hLCD] at hmem
    exact hmem
  have hsup : L ⊔ V' = V := by
    refine le_antisymm
      (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)) inf_le_left) fun y hy ↦ ?_
    have hdecomp : y = ((y ⬝ᵥ v) * (v ⬝ᵥ v)⁻¹) • v + (y - ((y ⬝ᵥ v) * (v ⬝ᵥ v)⁻¹) • v) := by
      abel
    rw [hdecomp]
    exact Submodule.add_mem_sup (L.smul_mem _ (Submodule.subset_span rfl)) (hproj y hy)
  have hinf : L ⊓ V' = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxL, _, hxdual⟩
    rw [Submodule.mem_bot]
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxL
    have h0 : v ⬝ᵥ (a • v) = 0 := mem_refl_galoisDual_span_singleton_3.mp hxdual
    rw [dotProduct_smul, smul_eq_mul] at h0
    simp [(mul_eq_zero.mp h0).resolve_right hvv]
  have hv0 : v ≠ 0 := fun h0 ↦ hvv (by simp [h0])
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq L V'
  rw [hsup, hinf, finrank_bot, add_zero, finrank_span_singleton hv0, add_comm] at hsum
  exact ⟨hLCD', hsum.symm⟩

private lemma zmod3_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma zmod3_sq_eq_one {a : ZMod 3} (ha : a ≠ 0) : a * a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · decide
  · decide

/-- Encoding of the two nonzero elements of `𝔽_3` (`true ↦ 1`, `false ↦ 2 = -1`). -/
private def eps3 (b : Bool) : ZMod 3 := if b then 1 else 2

/-- Integer sign `±1` associated with `b : Bool`. -/
private def sgn3 (b : Bool) : ℤ := if b then 1 else -1

private lemma eps3_ne_zero (b : Bool) : eps3 b ≠ 0 := by cases b <;> decide
private lemma eps3_mul (a b : Bool) : eps3 a * eps3 b = eps3 (a == b) := by
  cases a <;> cases b <;> decide
private lemma eps3_inj {a b : Bool} (h : eps3 a = eps3 b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
private lemma sgn3_sq (b : Bool) : sgn3 b ^ 2 = 1 := by cases b <;> decide

/-- Canonical diagonal entries `(eps3 b, 1, ..., 1)` on `Fin m`. -/
private def diag3 (m : ℕ) (b : Bool) (i : Fin m) : ZMod 3 :=
  if i.val = 0 then eps3 b else 1

private lemma diag3_ne_zero {m : ℕ} (b : Bool) (i : Fin m) : diag3 m b i ≠ 0 := by
  unfold diag3; split_ifs
  · exact eps3_ne_zero b
  · decide

private lemma prod_diag3 {m : ℕ} (hm : 1 ≤ m) (b : Bool) :
    ∏ i : Fin m, diag3 m b i = eps3 b := by
  let i0 : Fin m := ⟨0, hm⟩
  rw [Finset.prod_eq_single i0]
  · simp [diag3, i0]
  · intro i _ hi
    have hval : i.val ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
    simp [diag3, hval]
  · intro h; exact absurd (Finset.mem_univ i0) h

/-- Canonical ternary non-degenerate symmetric bilinear form of discriminant `eps3 b`. -/
private def stdForm3 {m : ℕ} (b : Bool) (x y : Fin m → ZMod 3) : ZMod 3 :=
  ∑ i : Fin m, diag3 m b i * x i * y i

private lemma stdForm3_snoc {m : ℕ} (hm : 1 ≤ m) (b : Bool) (x : Fin m → ZMod 3) (a : ZMod 3) :
    stdForm3 b (Fin.snoc x a) (Fin.snoc x a) = stdForm3 b x x + a * a := by
  unfold stdForm3
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [diag3, Fin.snoc_castSucc]
  · have hm0 : m ≠ 0 := by omega
    simp [diag3, Fin.snoc_last, hm0]

/-- An ordered `k`-tuple in `V` with Gram matrix `diag(eps3 b, 1, ..., 1)`. -/
private abbrev StdFrame3 {n : ℕ} (V : LinearCode (ZMod 3) (Fin n)) (k : ℕ) (b : Bool) : Type _ :=
  {f : Fin k → V // ∀ i j : Fin k, (f i).1 ⬝ᵥ (f j).1 = if i = j then diag3 k b i else 0}

/-- Any diagonal orthogonal `m`-frame in `V` with nonzero diagonal entries `d` and `finrank V = m`
induces a linear equivalence `(Fin m → ZMod 3) ≃ₗ[ZMod 3] V` realizing the diagonal form `d`. -/
private lemma exists_diagIso3 {n m : ℕ} {V : LinearCode (ZMod 3) (Fin n)}
    (hdim : Module.finrank (ZMod 3) V = m) (d : Fin m → ZMod 3) (hd : ∀ i, d i ≠ 0)
    (f : Fin m → V) (hf : ∀ i j : Fin m, (f i).1 ⬝ᵥ (f j).1 = if i = j then d i else 0) :
    ∃ e : (Fin m → ZMod 3) ≃ₗ[ZMod 3] V,
      (∀ i, e (Pi.single i 1) = f i) ∧
      ∀ x y : Fin m → ZMod 3, (e x).1 ⬝ᵥ (e y).1 = ∑ i : Fin m, d i * x i * y i := by
  let φ : (Fin m → ZMod 3) →ₗ[ZMod 3] V :=
    { toFun := fun x ↦ ∑ i : Fin m, x i • f i
      map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a x ↦ by simp [Finset.smul_sum, mul_smul] }
  have hval : ∀ x : Fin m → ZMod 3, (φ x).1 = ∑ i : Fin m, x i • (f i).1 := fun x ↦ by
    change (∑ i : Fin m, x i • f i : V).1 = _; simp
  have hisom : ∀ x y : Fin m → ZMod 3, (φ x).1 ⬝ᵥ (φ y).1 = ∑ i : Fin m, d i * x i * y i := by
    intro x y
    rw [hval x, hval y, sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct_sum, Finset.sum_eq_single i]
    · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hf i i]
      simp only [ite_true]; ring
    · intro j _ hji
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hf i j]
      simp only [hji.symm, ite_false, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hinj : Function.Injective φ := by
    intro x y hxy
    have h0 : φ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    funext i
    apply sub_eq_zero.mp
    let ei : Fin m → ZMod 3 := Pi.single i (1 : ZMod 3)
    have hdot : (φ (x - y)).1 ⬝ᵥ (φ ei).1 = 0 := by rw [h0]; simp
    rw [hisom] at hdot
    have hsingle : ∑ j : Fin m, d j * (x - y) j * ei j = d i * (x - y) i := by
      rw [Finset.sum_eq_single i]
      · simp [ei]
      · intro j _ hji; simp [ei, Pi.single_eq_of_ne hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsingle] at hdot
    exact (mul_eq_zero.mp hdot).resolve_left (hd i)
  have hbij : Function.Bijective φ :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hdim])).mp hinj⟩
  refine ⟨LinearEquiv.ofBijective φ hbij, fun i ↦ ?_, hisom⟩
  let ei : Fin m → ZMod 3 := Pi.single i (1 : ZMod 3)
  change ∑ j : Fin m, ei j • f j = f i
  rw [Finset.sum_eq_single i]
  · simp [ei]
  · intro j _ hji; simp [ei, Pi.single_eq_of_ne hji]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Determinant invariant over `𝔽_3`: any two orthogonal bases of `V` with nonzero diagonal
entries `d₁, d₂` have equal diagonal product `∏ i, d₁ i = ∏ i, d₂ i`. -/
private lemma prod_diag_eq_of_orthBases {n m : ℕ} {V : LinearCode (ZMod 3) (Fin n)}
    (hdim : Module.finrank (ZMod 3) V = m)
    {d₁ d₂ : Fin m → ZMod 3} (hd₁ : ∀ i, d₁ i ≠ 0) (hd₂ : ∀ i, d₂ i ≠ 0)
    (f₁ : Fin m → V) (hf₁ : ∀ i j, (f₁ i).1 ⬝ᵥ (f₁ j).1 = if i = j then d₁ i else 0)
    (f₂ : Fin m → V) (hf₂ : ∀ i j, (f₂ i).1 ⬝ᵥ (f₂ j).1 = if i = j then d₂ i else 0) :
    ∏ i : Fin m, d₁ i = ∏ i : Fin m, d₂ i := by
  obtain ⟨e₁, _, he₁⟩ := exists_diagIso3 hdim d₁ hd₁ f₁ hf₁
  let P : Matrix (Fin m) (Fin m) (ZMod 3) := fun i j ↦ e₁.symm (f₂ i) j
  have hcong : P * Matrix.diagonal d₁ * Pᵀ = Matrix.diagonal d₂ := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.diagonal_apply]
    have hrow : ∑ k : Fin m, P i k * d₁ k * P j k =
        ∑ k : Fin m, d₁ k * e₁.symm (f₂ i) k * e₁.symm (f₂ j) k :=
      Finset.sum_congr rfl fun k _ ↦ by dsimp [P]; ring
    rw [hrow, ← he₁, e₁.apply_symm_apply, e₁.apply_symm_apply, hf₂ i j]
  have hdet := congrArg Matrix.det hcong
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    Matrix.det_diagonal] at hdet
  have hprod2_ne : ∏ i : Fin m, d₂ i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd₂ i
  have hP_ne : P.det ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_mul] at hdet; exact hprod2_ne hdet.symm
  have hPsq : P.det * P.det = 1 := zmod3_sq_eq_one hP_ne
  calc ∏ i : Fin m, d₁ i
      = (P.det * P.det) * ∏ i : Fin m, d₁ i := by rw [hPsq, one_mul]
    _ = P.det * (∏ i : Fin m, d₁ i) * P.det := by ring
    _ = ∏ i : Fin m, d₂ i := hdet

/-- Every nonzero ternary LCD subspace contains an anisotropic vector (`v ⬝ᵥ v ≠ 0`). -/
private lemma exists_anisotropic_zmod3 {n : ℕ} {V : LinearCode (ZMod 3) (Fin n)}
    (hLCD : IsGaloisLCD σ₃ V) (hpos : 1 ≤ Module.finrank (ZMod 3) V) :
    ∃ v ∈ V, v ⬝ᵥ v ≠ 0 := by
  have hne : V ≠ ⊥ := by intro hbot; rw [hbot, finrank_bot] at hpos; omega
  obtain ⟨x, hxV, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  by_cases hxx : x ⬝ᵥ x ≠ 0
  · exact ⟨x, hxV, hxx⟩
  push Not at hxx
  have hxnot : x ∉ σ₃.galoisDual V := fun hxdual ↦ by
    have hmem : x ∈ galoisHull σ₃ V := mem_galoisHull.mpr ⟨hxV, hxdual⟩
    rw [isGaloisLCD_iff_galoisHull_eq_bot.mp hLCD, Submodule.mem_bot] at hmem
    exact hx0 hmem
  rw [mem_refl_galoisDual_iff_3] at hxnot
  push Not at hxnot
  obtain ⟨y, hyV, hyx⟩ := hxnot
  by_cases hyy : y ⬝ᵥ y ≠ 0
  · exact ⟨y, hyV, hyy⟩
  push Not at hyy
  refine ⟨x + y, V.add_mem hxV hyV, ?_⟩
  rw [add_dotProduct, dotProduct_add, dotProduct_add, hxx, hyy, zero_add, add_zero,
    dotProduct_comm x y]
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  have hsum : y ⬝ᵥ x + y ⬝ᵥ x = (2 : ZMod 3) * (y ⬝ᵥ x) := by ring
  rw [hsum]
  exact mul_ne_zero h2 hyx

/-- Every ternary LCD subspace of dimension `m ≥ 1` admits a `StdFrame3 V m b` for some
`b : Bool`. -/
private lemma exists_stdFrame3 {n : ℕ} :
    ∀ m : ℕ, 1 ≤ m → ∀ V : LinearCode (ZMod 3) (Fin n),
      IsGaloisLCD σ₃ V → Module.finrank (ZMod 3) V = m →
      ∃ b : Bool, Nonempty (StdFrame3 V m b) := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    rcases m with _ | m
    · intro _ V hLCD hdim
      obtain ⟨v, hv, hvv⟩ := exists_anisotropic_zmod3 hLCD (by omega)
      rcases zmod3_cases (v ⬝ᵥ v) with h0 | h1 | h2
      · exact absurd h0 hvv
      · refine ⟨true, ⟨⟨fun _ ↦ ⟨v, hv⟩, fun i j ↦ ?_⟩⟩⟩
        fin_cases i; fin_cases j; simp [diag3, eps3, h1]
      · refine ⟨false, ⟨⟨fun _ ↦ ⟨v, hv⟩, fun i j ↦ ?_⟩⟩⟩
        fin_cases i; fin_cases j; simp [diag3, eps3, h2]
    · intro _ V hLCD hdim
      obtain ⟨v, hv, hvv⟩ := exists_anisotropic_zmod3 hLCD (by omega)
      set V' : LinearCode (ZMod 3) (Fin n) := V ⊓ σ₃.galoisDual (Submodule.span (ZMod 3) {v})
      obtain ⟨hLCD', hdim'⟩ := orthCompl_anisotropic_zmod3 hLCD hv hvv
      have hdimV' : Module.finrank (ZMod 3) V' = m + 1 := by
        rw [hdim] at hdim'; exact Nat.add_right_cancel hdim'
      obtain ⟨b', ⟨⟨g, hg⟩⟩⟩ := ih (by omega) V' hLCD' hdimV'
      have hvg : ∀ i : Fin (m + 1), v ⬝ᵥ (g i).1 = 0 := fun i ↦
        mem_refl_galoisDual_span_singleton_3.mp (g i).2.2
      rcases zmod3_cases (v ⬝ᵥ v) with h0 | hv1 | hv2
      · exact absurd h0 hvv
      · -- `v · v = 1`: append `v` at `Fin.last (m + 1)`, keeping discriminant `b'`
        refine ⟨b', ⟨⟨Fin.snoc (fun i ↦ ⟨(g i).1, (g i).2.1⟩) ⟨v, hv⟩, fun i j ↦ ?_⟩⟩⟩
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp [Fin.snoc_last, diag3, hv1]
        · have hne : Fin.last (m + 1) ≠ Fin.castSucc j' := (Fin.castSucc_lt_last j').ne'
          simp [Fin.snoc_last, Fin.snoc_castSucc, hne, hvg j']
        · have hne : Fin.castSucc i' ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last i').ne
          simp [Fin.snoc_last, Fin.snoc_castSucc, hne, dotProduct_comm _ v, hvg i']
        · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
          simpa [diag3] using hg i' j'
      · cases b' with
        | true =>
          -- `v · v = 2`, `g` orthonormal: prepend `v` at `0`, giving discriminant `false`
          refine ⟨false, ⟨⟨Fin.cons ⟨v, hv⟩ (fun i ↦ ⟨(g i).1, (g i).2.1⟩), fun i j ↦ ?_⟩⟩⟩
          refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
          · simp [diag3, eps3, hv2]
          · have hne : (0 : Fin (m + 2)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
            simp [hne, hvg j']
          · simp [Fin.succ_ne_zero, dotProduct_comm _ v, hvg i']
          · simp only [Fin.cons_succ, Fin.succ_inj]
            have := hg i' j'
            by_cases hij : i' = j'
            · subst hij; simpa [diag3, eps3] using this
            · simpa [hij] using this
        | false =>
          -- `v · v = 2`, `g 0 · g 0 = 2`: rotate `(v, w) ↦ (v + w, v - w)` to norm `(1, 1)`
          let w : Fin n → ZMod 3 := (g 0).1
          have hwV : w ∈ V := (g 0).2.1
          have hww : w ⬝ᵥ w = 2 := by simpa [w, diag3, eps3] using hg 0 0
          have hvw : v ⬝ᵥ w = 0 := hvg 0
          have hwv : w ⬝ᵥ v = 0 := by rw [dotProduct_comm, hvw]
          let u₁ : V := ⟨v + w, V.add_mem hv hwV⟩
          let u₂ : V := ⟨v - w, V.sub_mem hv hwV⟩
          have hu₁₁ : u₁.1 ⬝ᵥ u₁.1 = 1 := by
            change (v + w) ⬝ᵥ (v + w) = 1
            rw [add_dotProduct, dotProduct_add, dotProduct_add, hv2, hvw, hwv, hww]; decide
          have hu₂₂ : u₂.1 ⬝ᵥ u₂.1 = 1 := by
            change (v - w) ⬝ᵥ (v - w) = 1
            rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hv2, hvw, hwv, hww]; decide
          have hu₁₂ : u₁.1 ⬝ᵥ u₂.1 = 0 := by
            change (v + w) ⬝ᵥ (v - w) = 0
            rw [add_dotProduct, dotProduct_sub, dotProduct_sub, hv2, hvw, hwv, hww]; decide
          have hu₁g : ∀ i : Fin m, u₁.1 ⬝ᵥ (g i.succ).1 = 0 := fun i ↦ by
            change (v + w) ⬝ᵥ (g i.succ).1 = 0
            rw [add_dotProduct, hvg i.succ]
            have h0s : (0 : Fin (m + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
            simpa [w, h0s] using hg 0 i.succ
          have hu₂g : ∀ i : Fin m, u₂.1 ⬝ᵥ (g i.succ).1 = 0 := fun i ↦ by
            change (v - w) ⬝ᵥ (g i.succ).1 = 0
            rw [sub_dotProduct, hvg i.succ]
            have h0s : (0 : Fin (m + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
            simpa [w, h0s] using hg 0 i.succ
          let f : Fin (m + 2) → V :=
            Fin.cons u₁ (Fin.cons u₂ (fun i : Fin m ↦ ⟨(g i.succ).1, (g i.succ).2.1⟩))
          refine ⟨true, ⟨⟨f, fun i j ↦ ?_⟩⟩⟩
          have hd_true : ∀ k : Fin (m + 2), diag3 (m + 2) true k = 1 := fun k ↦ by
            simp [diag3, eps3]
          simp only [hd_true]
          refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun i'' ↦ ?_) i') i <;>
            refine Fin.cases ?_ (fun j' ↦ Fin.cases ?_ (fun j'' ↦ ?_) j') j
          · simp [f, hu₁₁]
          · simp [f, hu₁₂]
          · have hne : (0 : Fin (m + 2)) ≠ j''.succ.succ := (Fin.succ_ne_zero _).symm
            simp [f, hne, hu₁g j'']
          · simp [f, dotProduct_comm, hu₁₂]
          · simp [f, hu₂₂]
          · have hne : (1 : Fin (m + 2)) ≠ j''.succ.succ := fun h ↦ by
              have := congrArg Fin.val h; simp at this
            simp [f, hne, hu₂g j'']
          · simp [f, Fin.succ_ne_zero, dotProduct_comm _ u₁.1, hu₁g i'']
          · have hne : i''.succ.succ ≠ (1 : Fin (m + 2)) := fun h ↦ by
              have := congrArg Fin.val h; simp at this
            simp [f, hne, dotProduct_comm _ u₂.1, hu₂g i'']
          · simp only [f, Fin.cons_succ, Fin.succ_inj]
            have := hg i''.succ j''.succ
            by_cases hij : i'' = j''
            · subst hij; simpa [diag3] using this
            · simpa [hij, Fin.succ_inj] using this

/-- Uniqueness of discriminant: a ternary LCD subspace of dimension `m ≥ 1` has at most one
discriminant `b : Bool`. -/
private lemma stdFrame3_disc_unique {n m : ℕ} (hm : 1 ≤ m) {V : LinearCode (ZMod 3) (Fin n)}
    (hdim : Module.finrank (ZMod 3) V = m) {b₁ b₂ : Bool}
    (f₁ : StdFrame3 V m b₁) (f₂ : StdFrame3 V m b₂) : b₁ = b₂ := by
  have hprod := prod_diag_eq_of_orthBases hdim (diag3_ne_zero b₁) (diag3_ne_zero b₂)
    f₁.1 f₁.2 f₂.1 f₂.2
  rw [prod_diag3 hm b₁, prod_diag3 hm b₂] at hprod
  exact eps3_inj hprod

/-- If `V` has discriminant `bV` (`m ≥ 2`) and `v ∈ V` satisfies `v · v = eps3 bv`, then
`V' = V ⊓ v^⊥` has discriminant `bv == bV`. -/
private lemma exists_stdFrame3_orthCompl {n m : ℕ} (hm : 2 ≤ m)
    {V : LinearCode (ZMod 3) (Fin n)} (hLCD : IsGaloisLCD σ₃ V)
    (hdim : Module.finrank (ZMod 3) V = m) {bV bv : Bool} (fV : StdFrame3 V m bV)
    {v : Fin n → ZMod 3} (hv : v ∈ V) (hvv : v ⬝ᵥ v = eps3 bv) :
    Nonempty (StdFrame3 (V ⊓ σ₃.galoisDual (Submodule.span (ZMod 3) {v})) (m - 1) (bv == bV)) := by
  have hvv_ne : v ⬝ᵥ v ≠ 0 := by rw [hvv]; exact eps3_ne_zero bv
  set V' : LinearCode (ZMod 3) (Fin n) := V ⊓ σ₃.galoisDual (Submodule.span (ZMod 3) {v})
  obtain ⟨hLCD', hdim'⟩ := orthCompl_anisotropic_zmod3 hLCD hv hvv_ne
  have hdimV' : Module.finrank (ZMod 3) V' = m - 1 := by
    rw [← hdim]; exact Nat.eq_sub_of_add_eq hdim'
  obtain ⟨b', ⟨g⟩⟩ := exists_stdFrame3 (m - 1) (by omega) V' hLCD' hdimV'
  suffices hb' : b' = (bv == bV) by subst hb'; exact ⟨g⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hm' : 1 ≤ m' := by omega
  have hsub : m' + 1 - 1 = m' := by omega
  let d : Fin (m' + 1) → ZMod 3 := Fin.cons (eps3 bv) (diag3 m' b')
  have hd : ∀ i, d i ≠ 0 := Fin.cases (eps3_ne_zero bv) (fun i ↦ diag3_ne_zero b' i)
  let h : Fin (m' + 1) → V :=
    Fin.cons ⟨v, hv⟩ (fun i ↦ ⟨(g.1 (Fin.cast hsub.symm i)).1, (g.1 (Fin.cast hsub.symm i)).2.1⟩)
  have hh : ∀ i j, (h i).1 ⬝ᵥ (h j).1 = if i = j then d i else 0 := by
    intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [h, d, hvv]
    · have hne : (0 : Fin (m' + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
      simp only [h, Fin.cons_zero, Fin.cons_succ, hne, ite_false]
      exact mem_refl_galoisDual_span_singleton_3.mp (g.1 (Fin.cast hsub.symm j')).2.2
    · simp only [h, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ite_false, dotProduct_comm _ v]
      exact mem_refl_galoisDual_span_singleton_3.mp (g.1 (Fin.cast hsub.symm i')).2.2
    · simp only [h, d, Fin.cons_succ, Fin.succ_inj]
      simpa [Fin.ext_iff, diag3] using g.2 (Fin.cast hsub.symm i') (Fin.cast hsub.symm j')
  have hprod := prod_diag_eq_of_orthBases hdim hd (diag3_ne_zero bV) h hh fV.1 fV.2
  rw [Fin.prod_univ_succ] at hprod
  simp only [d, Fin.cons_zero, Fin.cons_succ] at hprod
  rw [prod_diag3 hm' b', prod_diag3 (by omega : 1 ≤ m' + 1) bV, eps3_mul] at hprod
  have heq : (bv == b') = bV := eps3_inj hprod
  cases bv <;> cases b' <;> cases bV <;> simp_all

/-! ### 3. Counting vectors of given norm in `(𝔽_3^m, stdForm3 b)` -/

/-- Number of vectors `x ∈ 𝔽_3^m` with `stdForm3 b x x = val`. -/
private noncomputable def countNorm3 (m : ℕ) (b : Bool) (val : ZMod 3) : ℕ :=
  Nat.card {x : Fin m → ZMod 3 // stdForm3 b x x = val}

/-- Closed-form integer expression for `countNorm3 m b val` (`m ≥ 1`). -/
private def countNorm3Z (m : ℕ) (b : Bool) (val : ZMod 3) : ℤ :=
  if m % 2 = 0 then
    let r := m / 2
    if val = 0 then 3 ^ (2 * r - 1) + 2 * (-1) ^ r * sgn3 b * 3 ^ (r - 1)
    else 3 ^ (2 * r - 1) - (-1) ^ r * sgn3 b * 3 ^ (r - 1)
  else
    let r := m / 2
    if val = 0 then 3 ^ (2 * r)
    else if val = 1 then 3 ^ (2 * r) + (-1) ^ r * sgn3 b * 3 ^ r
    else 3 ^ (2 * r) - (-1) ^ r * sgn3 b * 3 ^ r

private lemma sigma_norm3_ext {m : ℕ} {b : Bool} {val a₁ a₂ : ZMod 3}
    {x₁ : {y : Fin m → ZMod 3 // stdForm3 b y y = val - a₁ * a₁}}
    {x₂ : {y : Fin m → ZMod 3 // stdForm3 b y y = val - a₂ * a₂}}
    (ha : a₁ = a₂) (hx : x₁.1 = x₂.1) :
    (⟨a₁, x₁⟩ : Σ a : ZMod 3, {y : Fin m → ZMod 3 // stdForm3 b y y = val - a * a}) =
      ⟨a₂, x₂⟩ := by
  subst ha; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hx))

private lemma countNorm3_succ {m : ℕ} (hm : 1 ≤ m) (b : Bool) (val : ZMod 3) :
    countNorm3 (m + 1) b val = countNorm3 m b val + 2 * countNorm3 m b (val - 1) := by
  classical
  let e : {x : Fin (m + 1) → ZMod 3 // stdForm3 b x x = val} ≃
      Σ a : ZMod 3, {y : Fin m → ZMod 3 // stdForm3 b y y = val - a * a} :=
    { toFun := fun ⟨x, hx⟩ ↦
        ⟨x (Fin.last m), ⟨Fin.init x, by
          have hsnoc : Fin.snoc (Fin.init x) (x (Fin.last m)) = x := Fin.snoc_init_self x
          rw [← hsnoc, stdForm3_snoc hm] at hx; exact eq_sub_of_add_eq hx⟩⟩
      invFun := fun ⟨a, ⟨y, hy⟩⟩ ↦
        ⟨Fin.snoc y a, by rw [stdForm3_snoc hm, hy, sub_add_cancel]⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (Fin.snoc_init_self x)
      right_inv := fun ⟨a, ⟨y, _⟩⟩ ↦
        sigma_norm3_ext (by simp) (by ext i; simp [Fin.init, Fin.snoc_castSucc]) }
  unfold countNorm3
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hsum : ∑ a : ZMod 3, Fintype.card {y : Fin m → ZMod 3 // stdForm3 b y y = val - a * a} =
      Fintype.card {y : Fin m → ZMod 3 // stdForm3 b y y = val - 0 * 0} +
        Fintype.card {y : Fin m → ZMod 3 // stdForm3 b y y = val - 1 * 1} +
        Fintype.card {y : Fin m → ZMod 3 // stdForm3 b y y = val - 2 * 2} := by
    have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    omega
  rw [hsum]
  have h0 : val - (0 : ZMod 3) * 0 = val := by ring
  have h1 : val - (1 : ZMod 3) * 1 = val - 1 := by ring
  have h2 : val - (2 : ZMod 3) * 2 = val - 1 := by
    have : (2 : ZMod 3) * 2 = 1 := by decide
    rw [this]
  simp only [h0, h1, h2, Nat.card_eq_fintype_card]; omega

private lemma countNorm3_one (b : Bool) (val : ZMod 3) :
    (countNorm3 1 b val : ℤ) = countNorm3Z 1 b val := by
  have hcard : countNorm3 1 b val = Fintype.card {a : ZMod 3 // eps3 b * a * a = val} := by
    unfold countNorm3; rw [Nat.card_eq_fintype_card]
    refine Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x 0, by simpa [stdForm3, diag3] using hx⟩
        invFun := fun ⟨a, ha⟩ ↦ ⟨fun _ ↦ a, by simpa [stdForm3, diag3] using ha⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [hcard]; cases b <;> fin_cases val <;> decide

/-- Closed form for `countNorm3 m b val` in `ℤ` for every `m ≥ 1`. -/
private lemma countNorm3_int : ∀ m : ℕ, 1 ≤ m → ∀ (b : Bool) (val : ZMod 3),
    (countNorm3 m b val : ℤ) = countNorm3Z m b val := by
  intro m; induction m with
  | zero => intro h; omega
  | succ m ih =>
    rcases m with _ | m
    · intro _ b val; exact countNorm3_one b val
    · intro _ b val
      rw [countNorm3_succ (by omega : 1 ≤ m + 1), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        ih (by omega), ih (by omega)]
      unfold countNorm3Z
      have h01 : (0 : ZMod 3) - 1 ≠ 0 := by decide
      have h01' : (0 : ZMod 3) - 1 ≠ 1 := by decide
      have h11 : (1 : ZMod 3) - 1 = 0 := by decide
      have h21 : (2 : ZMod 3) - 1 = 1 := by decide
      have h10 : (1 : ZMod 3) ≠ 0 := by decide
      have h20 : (2 : ZMod 3) ≠ 0 := by decide
      have h21' : (2 : ZMod 3) ≠ 1 := by decide
      by_cases hpar : (m + 1) % 2 = 0
      · obtain ⟨r, hr⟩ : ∃ r, m + 1 = 2 * r := ⟨(m + 1) / 2, by omega⟩
        have hr1 : 1 ≤ r := by omega
        have hpar' : (m + 2) % 2 ≠ 0 := by omega
        have hdiv1 : (m + 1) / 2 = r := by omega
        have hdiv2 : (m + 2) / 2 = r := by omega
        simp only [hpar, hpar', hdiv1, hdiv2, ite_true, ite_false]
        have hpow1 : (3 : ℤ) ^ (2 * r) = 3 * (3 : ℤ) ^ (2 * r - 1) := by
          rw [← pow_succ', (by omega : 2 * r - 1 + 1 = 2 * r)]
        have hpow2 : (3 : ℤ) ^ r = 3 * (3 : ℤ) ^ (r - 1) := by
          rw [← pow_succ', (by omega : r - 1 + 1 = r)]
        rcases zmod3_cases val with rfl | rfl | rfl
        · simp only [h01, ite_true, ite_false, hpow1]; ring
        · simp only [h11, h10, ite_true, ite_false, hpow1, hpow2]; ring
        · simp only [h21, h10, h20, h21', ite_false, hpow1, hpow2]; ring
      · obtain ⟨r, hr⟩ : ∃ r, m + 1 = 2 * r + 1 := ⟨(m + 1) / 2, by omega⟩
        have hpar' : (m + 2) % 2 = 0 := by omega
        have hdiv1 : (m + 1) / 2 = r := by omega
        have hdiv2 : (m + 2) / 2 = r + 1 := by omega
        simp only [hpar, hpar', hdiv1, hdiv2, ite_true, ite_false]
        have hsub1 : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
        have hsub2 : r + 1 - 1 = r := by omega
        rw [hsub1, hsub2, pow_succ, pow_succ]
        rcases zmod3_cases val with rfl | rfl | rfl
        · simp only [h01, h01', ite_true, ite_false]; ring
        · simp only [h11, h10, ite_true, ite_false]; ring
        · simp only [h21, h10, h20, h21', ite_true, ite_false]; ring

private lemma countNorm3_even_eq_12 (M : ℕ) (hM : 1 ≤ M) (b : Bool) :
    countNorm3 (2 * M) b 2 = countNorm3 (2 * M) b 1 := by
  apply (Nat.cast_inj (R := ℤ)).mp
  rw [countNorm3_int (2 * M) (by omega), countNorm3_int (2 * M) (by omega)]
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  simp [countNorm3Z, h10, h20]

private lemma card_norm_of_stdFrame3 {n m : ℕ} {V : LinearCode (ZMod 3) (Fin n)}
    (hdim : Module.finrank (ZMod 3) V = m) {b : Bool} (f : StdFrame3 V m b) (val : ZMod 3) :
    Nat.card {v : V // v.1 ⬝ᵥ v.1 = val} = countNorm3 m b val := by
  obtain ⟨e, _, he⟩ := exists_diagIso3 hdim (diag3 m b) (diag3_ne_zero b) f.1 f.2
  let eqv : {x : Fin m → ZMod 3 // stdForm3 b x x = val} ≃ {v : V // v.1 ⬝ᵥ v.1 = val} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨e x, by rw [he x x]; exact hx⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨e.symm v, by
        have := he (e.symm v) (e.symm v)
        rw [e.apply_symm_apply] at this
        exact this.symm.trans hv⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.apply_symm_apply v) }
  exact (Nat.card_congr eqv).symm

/-! ### 4. Frame counting and double counting over `𝔽_3` -/

/-- Number of ordered orthonormal `k`-frames in `(𝔽_3^m, stdForm3 b)`. -/
private noncomputable def on3Count : ℕ → Bool → ℕ → ℕ
  | _, _, 0 => 1
  | m, b, k + 1 => countNorm3 m b 1 * on3Count (m - 1) b k

/-- Number of ordered `StdFrame3` `k`-frames of discriminant `bK` in `(𝔽_3^m, stdForm3 bV)`. -/
private noncomputable def frame3Count (m : ℕ) (bV : Bool) (k : ℕ) (bK : Bool) : ℕ :=
  countNorm3 m bV (eps3 bK) * on3Count (m - 1) (bK == bV) (k - 1)

private lemma on3Count_add : ∀ a c m : ℕ, ∀ b : Bool,
    on3Count m b (a + c) = on3Count m b a * on3Count (m - a) b c := by
  intro a
  induction a with
  | zero => intro c m b; simp [on3Count]
  | succ a ih =>
    intro c m b
    have hsucc : a + 1 + c = (a + c) + 1 := by omega
    rw [hsucc, on3Count, on3Count, ih c (m - 1) b, Nat.sub_sub, add_comm 1 a, mul_assoc]

private lemma card_stdFrame3_true {n : ℕ} :
    ∀ k m : ℕ, k ≤ m → ∀ (V : LinearCode (ZMod 3) (Fin n)) (bV : Bool),
      IsGaloisLCD σ₃ V → Module.finrank (ZMod 3) V = m → Nonempty (StdFrame3 V m bV) →
      Nat.card (StdFrame3 V k true) = on3Count m bV k := by
  intro k
  induction k with
  | zero =>
    intro m _ V bV _ _ _
    have huniq : Unique (StdFrame3 V 0 true) :=
      { default := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
        uniq := fun ⟨f, _⟩ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i) }
    rw [Nat.card_unique]; rfl
  | succ k ih =>
    rcases k with _ | k
    · intro m _ V bV _ hdim ⟨fV⟩
      let e1 : StdFrame3 V 1 true ≃ {v : V // v.1 ⬝ᵥ v.1 = 1} :=
        { toFun := fun ⟨f, hf⟩ ↦ ⟨f 0, by simpa [diag3, eps3] using hf 0 0⟩
          invFun := fun ⟨v, hv⟩ ↦ ⟨fun _ ↦ v, fun i j ↦ by
            fin_cases i; fin_cases j; simpa [diag3, eps3] using hv⟩
          left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Nat.card_congr e1, card_norm_of_stdFrame3 hdim fV 1]
      simp [on3Count]
    · intro m hm V bV hLCD hdim ⟨fV⟩
      classical
      let V' (v : V) : LinearCode (ZMod 3) (Fin n) :=
        V ⊓ σ₃.galoisDual (Submodule.span (ZMod 3) {v.1})
      let UnitV := {v : V // v.1 ⬝ᵥ v.1 = 1}
      let e : StdFrame3 V (k + 2) true ≃ Σ v : UnitV, StdFrame3 (V' v.1) (k + 1) true :=
        { toFun := fun ⟨f, hf⟩ ↦
            ⟨⟨f 0, by simpa [diag3, eps3] using hf 0 0⟩,
              ⟨fun i ↦ ⟨(f i.succ).1, (f i.succ).2, mem_refl_galoisDual_span_singleton_3.mpr (by
                have hne : (0 : Fin (k + 2)) ≠ i.succ := (Fin.succ_ne_zero i).symm
                simpa [hne] using hf 0 i.succ)⟩,
                fun i j ↦ by
                  have := hf i.succ j.succ
                  by_cases hij : i = j
                  · subst hij; simpa [diag3, eps3] using this
                  · simpa [hij, Fin.succ_inj] using this⟩⟩
          invFun := fun ⟨⟨v, hv1⟩, ⟨g, hg⟩⟩ ↦
            ⟨Fin.cons v (fun i ↦ ⟨(g i).1, (g i).2.1⟩), fun i j ↦ by
              refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
              · simpa [diag3, eps3] using hv1
              · have hne : (0 : Fin (k + 2)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
                simpa [hne] using mem_refl_galoisDual_span_singleton_3.mp (g j').2.2
              · rw [dotProduct_comm]
                simpa [Fin.succ_ne_zero] using mem_refl_galoisDual_span_singleton_3.mp (g i').2.2
              · have := hg i' j'
                by_cases hij : i' = j'
                · subst hij; simpa [diag3, eps3] using this
                · simpa [hij, Fin.succ_inj] using this⟩
          left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦
            Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun _ ↦ Subtype.ext rfl))) }
      have hfiber : ∀ v : UnitV,
          Nat.card (StdFrame3 (V' v.1) (k + 1) true) = on3Count (m - 1) bV (k + 1) := by
        rintro ⟨v, hv1⟩
        have hvv_ne : v.1 ⬝ᵥ v.1 ≠ 0 := by rw [hv1]; decide
        obtain ⟨hLCD', hdim'⟩ := orthCompl_anisotropic_zmod3 hLCD v.2 hvv_ne
        have hdim'' : Module.finrank (ZMod 3) (V' v) = m - 1 := by
          rw [← hdim]; exact Nat.eq_sub_of_add_eq hdim'
        have hdisc' := exists_stdFrame3_orthCompl (by omega) hLCD hdim fV v.2
          (hv1.trans (show (1 : ZMod 3) = eps3 true from rfl))
        have htrue : (true == bV) = bV := by cases bV <;> rfl
        rw [htrue] at hdisc'
        exact ih (m - 1) (by omega) (V' v) bV hLCD' hdim'' hdisc'
      calc Nat.card (StdFrame3 V (k + 2) true)
          = Nat.card (Σ v : UnitV, StdFrame3 (V' v.1) (k + 1) true) := Nat.card_congr e
        _ = ∑ v : UnitV, Nat.card (StdFrame3 (V' v.1) (k + 1) true) := by
            simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
        _ = ∑ _v : UnitV, on3Count (m - 1) bV (k + 1) := Finset.sum_congr rfl fun v _ ↦ hfiber v
        _ = Nat.card UnitV * on3Count (m - 1) bV (k + 1) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
        _ = on3Count m bV (k + 2) := by
            rw [card_norm_of_stdFrame3 hdim fV 1]; rfl

private lemma card_stdFrame3 {n m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    {V : LinearCode (ZMod 3) (Fin n)} {bV bK : Bool}
    (hLCD : IsGaloisLCD σ₃ V) (hdim : Module.finrank (ZMod 3) V = m)
    (hdisc : Nonempty (StdFrame3 V m bV)) :
    Nat.card (StdFrame3 V k bK) = frame3Count m bV k bK := by
  obtain ⟨fV⟩ := hdisc
  rcases k with _ | k
  · omega
  rcases k with _ | k
  · let e1 : StdFrame3 V 1 bK ≃ {v : V // v.1 ⬝ᵥ v.1 = eps3 bK} :=
      { toFun := fun ⟨f, hf⟩ ↦ ⟨f 0, by simpa [diag3] using hf 0 0⟩
        invFun := fun ⟨v, hv⟩ ↦ ⟨fun _ ↦ v, fun i j ↦ by
          fin_cases i; fin_cases j; simpa [diag3] using hv⟩
        left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Nat.card_congr e1, card_norm_of_stdFrame3 hdim fV (eps3 bK)]
    simp [frame3Count, on3Count]
  · classical
    let V' (v : V) : LinearCode (ZMod 3) (Fin n) :=
      V ⊓ σ₃.galoisDual (Submodule.span (ZMod 3) {v.1})
    let FirstV := {v : V // v.1 ⬝ᵥ v.1 = eps3 bK}
    let e : StdFrame3 V (k + 2) bK ≃ Σ v : FirstV, StdFrame3 (V' v.1) (k + 1) true :=
      { toFun := fun ⟨f, hf⟩ ↦
          ⟨⟨f 0, by simpa [diag3] using hf 0 0⟩,
            ⟨fun i ↦ ⟨(f i.succ).1, (f i.succ).2, mem_refl_galoisDual_span_singleton_3.mpr (by
              have hne : (0 : Fin (k + 2)) ≠ i.succ := (Fin.succ_ne_zero i).symm
              simpa [hne] using hf 0 i.succ)⟩,
              fun i j ↦ by
                have := hf i.succ j.succ
                by_cases hij : i = j
                · subst hij; simpa [diag3, eps3, Fin.succ_ne_zero] using this
                · simpa [hij, Fin.succ_inj] using this⟩⟩
        invFun := fun ⟨⟨v, hv1⟩, ⟨g, hg⟩⟩ ↦
          ⟨Fin.cons v (fun i ↦ ⟨(g i).1, (g i).2.1⟩), fun i j ↦ by
            refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
            · simpa [diag3] using hv1
            · have hne : (0 : Fin (k + 2)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
              simpa [hne] using mem_refl_galoisDual_span_singleton_3.mp (g j').2.2
            · rw [dotProduct_comm]
              simpa [Fin.succ_ne_zero] using mem_refl_galoisDual_span_singleton_3.mp (g i').2.2
            · have := hg i' j'
              by_cases hij : i' = j'
              · subst hij; simpa [diag3, eps3, Fin.succ_ne_zero] using this
              · simpa [hij, Fin.succ_inj] using this⟩
        left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦
          Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun _ ↦ Subtype.ext rfl))) }
    have hfiber : ∀ v : FirstV,
        Nat.card (StdFrame3 (V' v.1) (k + 1) true) = on3Count (m - 1) (bK == bV) (k + 1) := by
      rintro ⟨v, hv1⟩
      have hvv_ne : v.1 ⬝ᵥ v.1 ≠ 0 := by rw [hv1]; exact eps3_ne_zero bK
      obtain ⟨hLCD', hdim'⟩ := orthCompl_anisotropic_zmod3 hLCD v.2 hvv_ne
      have hdim'' : Module.finrank (ZMod 3) (V' v) = m - 1 := by
        rw [← hdim]; exact Nat.eq_sub_of_add_eq hdim'
      have hdisc' := exists_stdFrame3_orthCompl (by omega) hLCD hdim fV v.2 hv1
      exact card_stdFrame3_true (k + 1) (m - 1) (by omega) (V' v) (bK == bV) hLCD' hdim'' hdisc'
    calc Nat.card (StdFrame3 V (k + 2) bK)
        = Nat.card (Σ v : FirstV, StdFrame3 (V' v.1) (k + 1) true) := Nat.card_congr e
      _ = ∑ v : FirstV, Nat.card (StdFrame3 (V' v.1) (k + 1) true) := by
          simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
      _ = ∑ _v : FirstV, on3Count (m - 1) (bK == bV) (k + 1) :=
          Finset.sum_congr rfl fun v _ ↦ hfiber v
      _ = Nat.card FirstV * on3Count (m - 1) (bK == bV) (k + 1) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
      _ = frame3Count m bV (k + 2) bK := by
          rw [card_norm_of_stdFrame3 hdim fV (eps3 bK)]; rfl

private lemma sigma_stdFrame3_ext {n k : ℕ} {bK : Bool}
    {C₁ C₂ : {C : LCDCode σ₃ n k // Nonempty (StdFrame3 C.1 k bK)}}
    {x : StdFrame3 C₁.1.1 k bK} {y : StdFrame3 C₂.1.1 k bK}
    (hC : C₁ = C₂) (hxy : ∀ i, (x.1 i).1 = (y.1 i).1) :
    (⟨C₁, x⟩ : Σ C : {C : LCDCode σ₃ n k // Nonempty (StdFrame3 C.1 k bK)},
      StdFrame3 C.1.1 k bK) = ⟨C₂, y⟩ := by
  subst hC
  congr 1
  exact Subtype.ext (funext fun i ↦ Subtype.ext (hxy i))

/-- Double-counting `StdFrame3` frames of discriminant `bK` in `𝔽_3^n` (`1 ≤ k ≤ n`):
`#LCD_bK(n, k) * frame3Count k bK k bK = frame3Count n true k bK`. -/
private lemma card_disc_mul_frame3Count {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (bK : Bool) :
    Nat.card {C : LCDCode σ₃ n k // Nonempty (StdFrame3 C.1 k bK)} * frame3Count k bK k bK =
      frame3Count n true k bK := by
  classical
  let DiscT := {C : LCDCode σ₃ n k // Nonempty (StdFrame3 C.1 k bK)}
  have hspan : ∀ f : StdFrame3 (⊤ : LinearCode (ZMod 3) (Fin n)) k bK,
      let G : Matrix (Fin k) (Fin n) (ZMod 3) := fun i j ↦ (f.1 i).1 j
      IsGaloisLCD σ₃ G.generatedBy ∧ Module.finrank (ZMod 3) G.generatedBy = k ∧
        Nonempty (StdFrame3 G.generatedBy k bK) := by
    intro ⟨f, hf⟩ G
    have hgram : gramMatrix σ₃ G = Matrix.diagonal (diag3 k bK) := by
      ext i j
      rw [gramMatrix_apply, Matrix.diagonal_apply]
      simpa [dotProduct, G] using hf i j
    have hdet : (gramMatrix σ₃ G).det ≠ 0 := by
      rw [hgram, Matrix.det_diagonal, prod_diag3 hk bK]
      exact eps3_ne_zero bK
    obtain ⟨hli, hLCD⟩ :=
      (det_gramMatrix_ne_zero_iff_linearIndependent_and_isGaloisLCD (fun _ ↦ rfl) G).mp hdet
    have hdimG : Module.finrank (ZMod 3) G.generatedBy = k := by
      rw [Matrix.generatedBy_def]
      have hinj : Function.Injective G.vecMulLinear := Matrix.vecMul_injective_iff.mpr hli
      simpa [Module.finrank_fintype_fun_eq_card] using LinearMap.finrank_range_of_inj hinj
    refine ⟨hLCD, hdimG, ⟨⟨fun i ↦ ⟨(f i).1, Matrix.row_mem_generatedBy G i⟩, hf⟩⟩⟩
  let e : StdFrame3 (⊤ : LinearCode (ZMod 3) (Fin n)) k bK ≃
      Σ C : DiscT, StdFrame3 C.1.1 k bK :=
    { toFun := fun f ↦
        let G : Matrix (Fin k) (Fin n) (ZMod 3) := fun i j ↦ (f.1 i).1 j
        ⟨⟨⟨G.generatedBy, (hspan f).1, (hspan f).2.1⟩, (hspan f).2.2⟩,
          ⟨fun i ↦ ⟨(f.1 i).1, Matrix.row_mem_generatedBy G i⟩, f.2⟩⟩
      invFun := fun ⟨_, g⟩ ↦ ⟨fun i ↦ ⟨(g.1 i).1, Submodule.mem_top⟩, g.2⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun _ ↦ Subtype.ext rfl)
      right_inv := fun ⟨⟨⟨C, hCLCD, hCdim⟩, hCdisc⟩, ⟨g, hg⟩⟩ ↦ by
        let G : Matrix (Fin k) (Fin n) (ZMod 3) := fun i j ↦ (g i).1 j
        have hle : G.generatedBy ≤ C := by
          intro x hx
          obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
          have hsum : a ᵥ* G = ∑ i : Fin k, a i • (g i).1 := by
            ext j; simp [vecMul, dotProduct, G]
          rw [hsum]
          exact C.sum_mem fun i _ ↦ C.smul_mem _ (g i).2
        have hdimG : Module.finrank (ZMod 3) G.generatedBy = k :=
          (hspan ⟨fun i ↦ ⟨(g i).1, Submodule.mem_top⟩, hg⟩).2.1
        have heqC : G.generatedBy = C :=
          Submodule.eq_of_le_of_finrank_eq hle (hdimG.trans hCdim.symm)
        exact sigma_stdFrame3_ext (Subtype.ext (Subtype.ext heqC)) (fun _ ↦ rfl) }
  have htop_dim : Module.finrank (ZMod 3) (⊤ : LinearCode (ZMod 3) (Fin n)) = n := by
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have htop_disc : Nonempty (StdFrame3 (⊤ : LinearCode (ZMod 3) (Fin n)) n true) :=
    ⟨⟨fun i ↦ ⟨Pi.single i 1, Submodule.mem_top⟩, fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp [diag3, eps3, dotProduct, Pi.single_apply]
      · simp [hij, Ne.symm hij, dotProduct, Pi.single_apply]⟩⟩
  calc Nat.card DiscT * frame3Count k bK k bK
      = ∑ _C : DiscT, frame3Count k bK k bK := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
    _ = ∑ C : DiscT, Nat.card (StdFrame3 C.1.1 k bK) :=
          Finset.sum_congr rfl fun C _ ↦ (card_stdFrame3 hk le_rfl C.1.2.1 C.1.2.2 C.2).symm
    _ = Nat.card (Σ C : DiscT, StdFrame3 C.1.1 k bK) := by
          simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
    _ = Nat.card (StdFrame3 (⊤ : LinearCode (ZMod 3) (Fin n)) k bK) := (Nat.card_congr e).symm
    _ = frame3Count n true k bK :=
          card_stdFrame3 hk hkn (isGaloisLCD_top σ₃) htop_dim htop_disc

private lemma numAllLCD_ternary_eq_add_disc {n k : ℕ} (hk : 1 ≤ k) :
    numAllLCD σ₃ n k =
      Nat.card {C : LCDCode σ₃ n k // Nonempty (StdFrame3 C.1 k true)} +
        Nat.card {C : LCDCode σ₃ n k // Nonempty (StdFrame3 C.1 k false)} := by
  classical
  change Nat.card (LCDCode σ₃ n k) = _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hiff : ∀ C : LCDCode σ₃ n k,
      Nonempty (StdFrame3 C.1 k true) ↔ ¬ Nonempty (StdFrame3 C.1 k false) := fun C ↦ by
    constructor
    · rintro ⟨fT⟩ ⟨fF⟩; exact absurd (stdFrame3_disc_unique hk C.2.2 fT fF) (by decide)
    · intro hnotF
      obtain ⟨b, hb⟩ := exists_stdFrame3 k hk C.1 C.2.1 C.2.2
      cases b with | true => exact hb | false => exact absurd hb hnotF
  rw [Fintype.card_congr (Equiv.subtypeEquivRight hiff), Fintype.card_subtype_compl]
  have hle : Fintype.card {C : LCDCode σ₃ n k // Nonempty (StdFrame3 C.1 k false)} ≤
      Fintype.card (LCDCode σ₃ n k) := Fintype.card_subtype_le _
  omega

/-! ### 5. Algebraic evaluation of `on3Count` / `frame3Count` and proof of `numAllLCD_ternary_eq` -/

private lemma countNorm3_one_true : countNorm3 1 true 1 = 2 := by
  apply (Nat.cast_inj (R := ℤ)).mp; rw [countNorm3_one]; simp [countNorm3Z, sgn3]

private lemma countNorm3_two_step_mul (M : ℕ) (hM : 1 ≤ M) (b : Bool) :
    countNorm3 (2 * M + 1) b 1 * countNorm3 (2 * M) b 1 = 3 ^ (2 * M - 1) * (9 ^ M - 1) := by
  apply (Nat.cast_inj (R := ℤ)).mp
  have h9 : 1 ≤ 9 ^ M := Nat.one_le_pow M 9 (by norm_num)
  rw [Nat.cast_mul, countNorm3_int (2 * M + 1) (by omega), countNorm3_int (2 * M) (by omega),
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.ofNat_sub h9, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one]
  unfold countNorm3Z
  have hm1 : (2 * M + 1) % 2 ≠ 0 := by omega
  have hm2 : (2 * M) % 2 = 0 := by omega
  have hd1 : (2 * M + 1) / 2 = M := by omega
  have hd2 : (2 * M) / 2 = M := by omega
  have hne : (1 : ZMod 3) ≠ 0 := by decide
  simp only [hm1, hm2, hd1, hd2, hne, ite_true, ite_false]
  have h3sq : (9 : ℤ) ^ M = (3 : ℤ) ^ M * (3 : ℤ) ^ M := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have h3c : (3 : ℤ) ^ (2 * M - 1) = (3 : ℤ) ^ M * (3 : ℤ) ^ (M - 1) := by
    rw [← pow_add, (by omega : M + (M - 1) = 2 * M - 1)]
  have h3d : (3 : ℤ) ^ (2 * M) = (3 : ℤ) ^ M * (3 : ℤ) ^ M := by rw [← pow_add, two_mul]
  have hs : ((-1 : ℤ) ^ M * sgn3 b) ^ 2 = 1 := by
    rw [mul_pow, ← pow_mul, mul_comm M 2, pow_mul, sgn3_sq]; norm_num
  calc ((3 : ℤ) ^ (2 * M) + (-1) ^ M * sgn3 b * 3 ^ M) *
        ((3 : ℤ) ^ (2 * M - 1) - (-1) ^ M * sgn3 b * 3 ^ (M - 1))
      = ((3 : ℤ) ^ M * (3 : ℤ) ^ (M - 1)) *
          ((3 : ℤ) ^ M * (3 : ℤ) ^ M - ((-1 : ℤ) ^ M * sgn3 b) ^ 2) := by rw [h3c, h3d]; ring
    _ = (3 : ℤ) ^ (2 * M - 1) * ((9 : ℤ) ^ M - 1) := by rw [← h3c, hs, ← h3sq]

private lemma on3Count_odd_even : ∀ r M : ℕ, r ≤ M → ∀ b : Bool,
    on3Count (2 * M + 1) b (2 * r) =
      3 ^ (r * (2 * M - r)) * ∏ j ∈ Finset.range r, (9 ^ (M - j) - 1) := by
  intro r; induction r with
  | zero => intro M _ b; simp [on3Count]
  | succ r ih =>
    intro M hr b
    have hstep : on3Count (2 * M + 1) b (2 * (r + 1)) =
        (countNorm3 (2 * M + 1) b 1 * countNorm3 (2 * M) b 1) *
          on3Count (2 * (M - 1) + 1) b (2 * r) := by
      have hsub1 : 2 * M + 1 - 1 = 2 * M := by omega
      have hsub2 : 2 * M - 1 = 2 * (M - 1) + 1 := by omega
      change countNorm3 (2 * M + 1) b 1 *
          (countNorm3 (2 * M + 1 - 1) b 1 * on3Count (2 * M + 1 - 1 - 1) b (2 * r)) = _
      rw [hsub1, hsub2, mul_assoc]
    rw [hstep, countNorm3_two_step_mul M (by omega) b, ih (M - 1) (by omega) b]
    have hprod : ∏ j ∈ Finset.range (r + 1), (9 ^ (M - j) - 1) =
        (9 ^ M - 1) * ∏ j ∈ Finset.range r, (9 ^ (M - 1 - j) - 1) := by
      rw [Finset.prod_range_succ', Nat.sub_zero, mul_comm]
      exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by congr 2; omega)
    rw [hprod]
    have hexp : 2 * M - 1 + r * (2 * (M - 1) - r) = (r + 1) * (2 * M - (r + 1)) := by
      have h1 : 1 ≤ M := by omega
      have h2 : 1 ≤ 2 * M := by omega
      have h3 : r ≤ 2 * (M - 1) := by omega
      have h4 : r + 1 ≤ 2 * M := by omega
      zify [h1, h2, h3, h4]; ring
    rw [← hexp, pow_add]; ring

private lemma countNorm3_diag_mul_even (M : ℕ) (hM : 1 ≤ M) (b : Bool) :
    countNorm3 (2 * M + 1) true (eps3 b) * countNorm3 (2 * M) b 1 =
      3 ^ (2 * M - 1) * (9 ^ M - 1) := by
  have heq : countNorm3 (2 * M + 1) true (eps3 b) = countNorm3 (2 * M + 1) b 1 := by
    apply (Nat.cast_inj (R := ℤ)).mp
    rw [countNorm3_int (2 * M + 1) (by omega), countNorm3_int (2 * M + 1) (by omega)]
    unfold countNorm3Z
    have hm : (2 * M + 1) % 2 ≠ 0 := by omega
    have h20 : (2 : ZMod 3) ≠ 0 := by decide
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    simp only [hm, ite_false]
    cases b <;> simp [eps3, sgn3, h20, h21]; ring
  rw [heq, countNorm3_two_step_mul M hM b]

private lemma countNorm3_self_mul_even (r : ℕ) (hr : 1 ≤ r) (b : Bool) :
    countNorm3 (2 * r + 1) b (eps3 b) * countNorm3 (2 * r) true 1 =
      3 ^ (2 * r - 1) * (9 ^ r - 1) := by
  have heq : countNorm3 (2 * r + 1) b (eps3 b) = countNorm3 (2 * r + 1) true 1 := by
    apply (Nat.cast_inj (R := ℤ)).mp
    rw [countNorm3_int (2 * r + 1) (by omega), countNorm3_int (2 * r + 1) (by omega)]
    unfold countNorm3Z
    have hm : (2 * r + 1) % 2 ≠ 0 := by omega
    have h20 : (2 : ZMod 3) ≠ 0 := by decide
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    simp only [hm, ite_false]
    cases b <;> simp [eps3, sgn3, h20, h21]
  rw [heq, countNorm3_two_step_mul r hr true]

private lemma frame3Count_diag_odd (r : ℕ) (b : Bool) :
    frame3Count (2 * r + 1) b (2 * r + 1) b =
      2 * 3 ^ (r ^ 2) * ∏ j ∈ Finset.range r, (9 ^ (r - j) - 1) := by
  rcases r with _ | r
  · have h1 : countNorm3 1 b (eps3 b) = 2 := by
      apply (Nat.cast_inj (R := ℤ)).mp
      have h20 : (2 : ZMod 3) ≠ 0 := by decide
      have h21 : (2 : ZMod 3) ≠ 1 := by decide
      rw [countNorm3_one]; cases b <;> simp [countNorm3Z, eps3, sgn3, h20, h21]
    simp [frame3Count, on3Count, h1]
  · unfold frame3Count
    have hbb : (b == b) = true := by cases b <;> rfl
    have hsub1 : 2 * (r + 1) + 1 - 1 = 2 * (r + 1) := by omega
    rw [hbb, hsub1]
    have hon : on3Count (2 * (r + 1)) true (2 * (r + 1)) =
        countNorm3 (2 * (r + 1)) true 1 *
          (on3Count (2 * r + 1) true (2 * r) * countNorm3 1 true 1) := by
      have h1 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
      conv_lhs => rw [h1, on3Count, Nat.add_sub_cancel, ← h1]
      rw [on3Count_add (2 * r) 1 (2 * r + 1) true, (by omega : 2 * r + 1 - 2 * r = 1)]
      simp [on3Count]
    rw [hon, countNorm3_one_true, ← mul_assoc, countNorm3_self_mul_even (r + 1) (by omega) b,
      on3Count_odd_even r r le_rfl true]
    have hprod : ∏ j ∈ Finset.range (r + 1), (9 ^ (r + 1 - j) - 1) =
        (9 ^ (r + 1) - 1) * ∏ j ∈ Finset.range r, (9 ^ (r - j) - 1) := by
      rw [Finset.prod_range_succ', Nat.sub_zero, mul_comm]
      exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by congr 2; omega)
    rw [hprod]
    have hexp : 2 * (r + 1) - 1 + r * (2 * r - r) = (r + 1) ^ 2 := by
      have hrr : r ≤ 2 * r := by omega
      zify [hrr, (by omega : 1 ≤ 2 * (r + 1))]; ring
    rw [← hexp, pow_add]; ring

private lemma frame3Count_diag_odd_pos (r : ℕ) (b : Bool) :
    0 < frame3Count (2 * r + 1) b (2 * r + 1) b := by
  rw [frame3Count_diag_odd]
  refine Nat.mul_pos (by positivity) (Finset.prod_pos fun j hj ↦ ?_)
  rw [Finset.mem_range] at hj
  have h9 : 9 ≤ 9 ^ (r - j) := by
    simpa using Nat.pow_le_pow_right (by norm_num : 0 < 9) (by omega : 1 ≤ r - j)
  omega

private lemma countNorm3_even_pos (r : ℕ) (hr : 1 ≤ r) (b : Bool) :
    0 < countNorm3 (2 * r) b 1 := by
  have hmul := countNorm3_two_step_mul r hr b
  have h9 : 9 ≤ 9 ^ r := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 9) hr
  have hpos : 0 < 3 ^ (2 * r - 1) * (9 ^ r - 1) := Nat.mul_pos (by positivity) (by omega)
  rw [← hmul] at hpos
  exact Nat.pos_of_mul_pos_left hpos

private lemma on3Count_odd_even_pos (r : ℕ) (b : Bool) :
    0 < on3Count (2 * r + 1) b (2 * r) := by
  rw [on3Count_odd_even r r le_rfl b]
  refine Nat.mul_pos (by positivity) (Finset.prod_pos fun j hj ↦ ?_)
  rw [Finset.mem_range] at hj
  have h9 : 9 ≤ 9 ^ (r - j) := by
    simpa using Nat.pow_le_pow_right (by norm_num : 0 < 9) (by omega : 1 ≤ r - j)
  omega

private lemma numAllLCD_ternary_odd_odd {M r : ℕ} (hrM : r ≤ M) :
    numAllLCD σ₃ (2 * M + 1) (2 * r + 1) = 3 ^ (2 * (r + 1) * (M - r)) * qBinom 9 M r := by
  apply Nat.eq_of_mul_eq_mul_right (frame3Count_diag_odd_pos r true)
  have hF_eq : frame3Count (2 * r + 1) false (2 * r + 1) false =
      frame3Count (2 * r + 1) true (2 * r + 1) true := by
    rw [frame3Count_diag_odd, frame3Count_diag_odd]
  have hsum : numAllLCD σ₃ (2 * M + 1) (2 * r + 1) *
      frame3Count (2 * r + 1) true (2 * r + 1) true =
      frame3Count (2 * M + 1) true (2 * r + 1) true +
        frame3Count (2 * M + 1) true (2 * r + 1) false := by
    rw [numAllLCD_ternary_eq_add_disc (by omega), add_mul,
      card_disc_mul_frame3Count (by omega) (by omega) true, ← hF_eq,
      card_disc_mul_frame3Count (by omega) (by omega) false]
  rw [hsum]
  have hsum_odd : ∀ d : ℕ, countNorm3 (2 * d + 1) true 1 + countNorm3 (2 * d + 1) false 1 =
      2 * 3 ^ (2 * d) := fun d ↦ by
    apply (Nat.cast_inj (R := ℤ)).mp
    rw [Nat.cast_add, countNorm3_int (2 * d + 1) (by omega),
      countNorm3_int (2 * d + 1) (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Nat.cast_ofNat]
    unfold countNorm3Z
    have hm : (2 * d + 1) % 2 ≠ 0 := by omega
    have hd : (2 * d + 1) / 2 = d := by omega
    have hne1 : (1 : ZMod 3) ≠ 0 := by decide
    simp only [hm, hd, hne1, ite_false, ite_true, show sgn3 true = 1 from rfl,
      show sgn3 false = -1 from rfl]
    ring
  have hL : frame3Count (2 * M + 1) true (2 * r + 1) true +
      frame3Count (2 * M + 1) true (2 * r + 1) false =
      2 * 3 ^ (2 * (M - r) + r * (2 * M - r)) * ∏ j ∈ Finset.range r, (9 ^ (M - j) - 1) := by
    rcases r with _ | r
    · unfold frame3Count
      have h2eq : countNorm3 (2 * M + 1) true (eps3 false) = countNorm3 (2 * M + 1) false 1 := by
        apply (Nat.cast_inj (R := ℤ)).mp
        rw [countNorm3_int (2 * M + 1) (by omega), countNorm3_int (2 * M + 1) (by omega)]
        unfold countNorm3Z
        have hm : (2 * M + 1) % 2 ≠ 0 := by omega
        have h20 : (2 : ZMod 3) ≠ 0 := by decide
        have h21 : (2 : ZMod 3) ≠ 1 := by decide
        simp only [hm, ite_false, show eps3 false = 2 from rfl, h20, h21,
          show sgn3 true = 1 from rfl, show sgn3 false = -1 from rfl,
          show (1 : ZMod 3) ≠ 0 from by decide, ite_true]
        ring
      simp only [mul_zero, zero_add, zero_mul, add_zero, Nat.sub_zero, Nat.sub_self, on3Count,
        mul_one, Finset.range_zero, Finset.prod_empty]
      rw [show eps3 true = 1 from rfl, h2eq, hsum_odd M]
    · have hframe_b : ∀ b : Bool, frame3Count (2 * M + 1) true (2 * (r + 1) + 1) b =
          3 ^ (2 * M - 1 + r * (2 * (M - 1) - r)) *
            (∏ j ∈ Finset.range (r + 1), (9 ^ (M - j) - 1)) *
            countNorm3 (2 * (M - (r + 1)) + 1) b 1 := fun b ↦ by
        unfold frame3Count
        have hbT : (b == true) = b := by cases b <;> rfl
        have hs1 : 2 * M + 1 - 1 = 2 * M := by omega
        have hs2 : 2 * (r + 1) + 1 - 1 = 2 * r + 1 + 1 := by omega
        have hs3 : 2 * M - 1 = 2 * (M - 1) + 1 := by omega
        rw [hbT, hs1, hs2, on3Count, ← mul_assoc, countNorm3_diag_mul_even M (by omega) b]
        have hon : on3Count (2 * M - 1) b (2 * r + 1) =
            3 ^ (r * (2 * (M - 1) - r)) * (∏ j ∈ Finset.range r, (9 ^ (M - 1 - j) - 1)) *
              countNorm3 (2 * (M - (r + 1)) + 1) b 1 := by
          rw [hs3, on3Count_add (2 * r) 1 (2 * (M - 1) + 1) b,
            (by omega : 2 * (M - 1) + 1 - 2 * r = 2 * (M - (r + 1)) + 1)]
          simp only [on3Count, mul_one]
          rw [on3Count_odd_even r (M - 1) (by omega) b]
        rw [hon]
        have hprod : ∏ j ∈ Finset.range (r + 1), (9 ^ (M - j) - 1) =
            (9 ^ M - 1) * ∏ j ∈ Finset.range r, (9 ^ (M - 1 - j) - 1) := by
          rw [Finset.prod_range_succ', Nat.sub_zero, mul_comm]
          exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by congr 2; omega)
        rw [hprod, pow_add]; ring
      rw [hframe_b true, hframe_b false, ← mul_add, hsum_odd (M - (r + 1))]
      have hexp : 2 * M - 1 + r * (2 * (M - 1) - r) + 2 * (M - (r + 1)) =
          2 * (M - (r + 1)) + (r + 1) * (2 * M - (r + 1)) := by
        have h1 : 1 ≤ M := by omega
        have h2 : 1 ≤ 2 * M := by omega
        have h3 : r ≤ 2 * (M - 1) := by omega
        have h4 : r + 1 ≤ 2 * M := by omega
        zify [h1, h2, h3, h4, hrM]; ring
      rw [← hexp, pow_add]; ring
  rw [hL, frame3Count_diag_odd, ← qBinom_mul_prod_pow_sub_one_3 9 M r hrM]
  have hexp : 2 * (r + 1) * (M - r) + r ^ 2 = 2 * (M - r) + r * (2 * M - r) := by
    zify [hrM, (by omega : r ≤ 2 * M)]; ring
  rw [← hexp, pow_add]; ring

/-- **Carlet–Mesnager–Tang–Qi (2019)** (Section 2.2): closed-form mass formula for ternary
Euclidean LCD `[n, k]` codes (`0 < k < n`) across all four parity cases. -/
theorem numAllLCD_ternary_eq {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    numAllLCD (RingEquiv.refl (ZMod 3)) n k = L3Formula n k := by
  unfold L3Formula
  by_cases hk_odd : k % 2 = 1
  · by_cases hn_even : n % 2 = 0
    · -- Case 1: `k` odd, `n` even
      simp only [hk_odd, hn_even, ite_true]
      obtain ⟨M, rfl⟩ : ∃ M, n = 2 * M := ⟨n / 2, by omega⟩
      obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r + 1 := ⟨k / 2, by omega⟩
      have hM : 1 ≤ M := by omega
      have hrM : r ≤ M - 1 := by omega
      apply Nat.eq_of_mul_eq_mul_right (frame3Count_diag_odd_pos r true)
      have hF_eq : frame3Count (2 * r + 1) false (2 * r + 1) false =
          frame3Count (2 * r + 1) true (2 * r + 1) true := by
        rw [frame3Count_diag_odd, frame3Count_diag_odd]
      have hsum : numAllLCD σ₃ (2 * M) (2 * r + 1) *
          frame3Count (2 * r + 1) true (2 * r + 1) true =
          frame3Count (2 * M) true (2 * r + 1) true +
            frame3Count (2 * M) true (2 * r + 1) false := by
        rw [numAllLCD_ternary_eq_add_disc (by omega), add_mul,
          card_disc_mul_frame3Count (by omega) (by omega) true, ← hF_eq,
          card_disc_mul_frame3Count (by omega) (by omega) false]
      rw [hsum]
      have hM1 : 2 * M - 1 = 2 * (M - 1) + 1 := by omega
      have hfac : countNorm3 (2 * M) true 1 + countNorm3 (2 * M) true 2 =
          2 * 3 ^ (M - 1) * (if M % 2 = 0 then 3 ^ M - 1 else 3 ^ M + 1) := by
        apply (Nat.cast_inj (R := ℤ)).mp
        rw [Nat.cast_add, countNorm3_int (2 * M) (by omega), countNorm3_int (2 * M) (by omega),
          Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
        unfold countNorm3Z
        have hm : (2 * M) % 2 = 0 := by omega
        have hd : (2 * M) / 2 = M := by omega
        have hne1 : (1 : ZMod 3) ≠ 0 := by decide
        have hne2 : (2 : ZMod 3) ≠ 0 := by decide
        simp only [hm, hd, hne1, hne2, ite_true, ite_false, sgn3]
        have hpow : (3 : ℤ) ^ (2 * M - 1) = (3 : ℤ) ^ M * (3 : ℤ) ^ (M - 1) := by
          rw [← pow_add, (by omega : M + (M - 1) = 2 * M - 1)]
        split_ifs with hMe
        · have hev : Even M := Nat.even_iff.mpr hMe
          have h1 : 1 ≤ 3 ^ M := Nat.one_le_pow M 3 (by norm_num)
          rw [Int.ofNat_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hev.neg_one_pow, hpow]
          ring
        · have hodd : Odd M := Nat.odd_iff.mpr (by omega)
          rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hodd.neg_one_pow, hpow]
          ring
      have hL : frame3Count (2 * M) true (2 * r + 1) true +
          frame3Count (2 * M) true (2 * r + 1) false =
          (countNorm3 (2 * M) true 1 + countNorm3 (2 * M) true 2) *
            (3 ^ (r * (2 * (M - 1) - r)) * ∏ j ∈ Finset.range r, (9 ^ (M - 1 - j) - 1)) := by
        unfold frame3Count
        rw [show eps3 true = 1 from rfl, show eps3 false = 2 from rfl, hM1,
          (by omega : 2 * r + 1 - 1 = 2 * r), on3Count_odd_even r (M - 1) hrM,
          on3Count_odd_even r (M - 1) hrM]
        ring
      rw [hL, hfac, frame3Count_diag_odd, (by omega : 2 * M / 2 = M),
        (by omega : (2 * r + 1 - 1) / 2 = r), ← qBinom_mul_prod_pow_sub_one_3 9 (M - 1) r hrM]
      have hexp : ((2 * r + 1) * (2 * M - (2 * r + 1)) - 1) / 2 + r ^ 2 =
          M - 1 + r * (2 * (M - 1) - r) := by
        have hsq : r ^ 2 ≤ M - 1 + r * (2 * (M - 1) - r) := by
          have : r * r ≤ r * (2 * (M - 1) - r) := Nat.mul_le_mul_left r (by omega)
          rw [sq]; omega
        have h2 : 2 * (M - 1 + r * (2 * (M - 1) - r) - r ^ 2) =
            (2 * r + 1) * (2 * M - (2 * r + 1)) - 1 := by
          have h1 : 1 ≤ (2 * r + 1) * (2 * M - (2 * r + 1)) :=
            Nat.mul_pos (by omega) (by omega)
          have h3 : r ≤ 2 * (M - 1) := by omega
          zify [hM, h1, h3, hsq, (by omega : 2 * r + 1 ≤ 2 * M)]; ring
        omega
      have hpow : 3 ^ (M - 1) * 3 ^ (r * (2 * (M - 1) - r)) =
          3 ^ (((2 * r + 1) * (2 * M - (2 * r + 1)) - 1) / 2) * 3 ^ (r ^ 2) := by
        rw [← pow_add, ← pow_add, hexp]
      calc _ = 2 * (3 ^ (M - 1) * 3 ^ (r * (2 * (M - 1) - r))) *
            (if M % 2 = 0 then 3 ^ M - 1 else 3 ^ M + 1) *
            qBinom 9 (M - 1) r * ∏ j ∈ Finset.range r, (9 ^ (r - j) - 1) := by ring
        _ = _ := by rw [hpow]; ring
    · -- Case 2: `k` odd, `n` odd
      simp only [hk_odd, hn_even, ite_true, ite_false]
      obtain ⟨M, rfl⟩ : ∃ M, n = 2 * M + 1 := ⟨n / 2, by omega⟩
      obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r + 1 := ⟨k / 2, by omega⟩
      rw [numAllLCD_ternary_odd_odd (by omega)]
      congr 1
      · congr 1
        have h2 : 2 * (2 * (r + 1) * (M - r)) = (2 * r + 1 + 1) * (2 * M + 1 - (2 * r + 1)) := by
          zify [(by omega : r ≤ M), (by omega : 2 * r + 1 ≤ 2 * M + 1)]; ring
        omega
      · congr 1 <;> omega
  · by_cases hn_odd : n % 2 = 1
    · -- Case 3: `k` even, `n` odd — by duality `L_3[n, k] = L_3[n, n - k]`
      simp only [hk_odd, hn_odd, ite_true, ite_false]
      rw [numAllLCD_sub (fun _ ↦ rfl) (Nat.le_of_lt hkn)]
      obtain ⟨M, rfl⟩ : ∃ M, n = 2 * M + 1 := ⟨n / 2, by omega⟩
      obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r := ⟨k / 2, by omega⟩
      have hsub : 2 * M + 1 - 2 * r = 2 * (M - r) + 1 := by omega
      rw [hsub, numAllLCD_ternary_odd_odd (by omega), qBinom_symm 9 (by omega),
        Nat.sub_sub_self (by omega : r ≤ M)]
      congr 1
      · congr 1
        have h2 : 2 * (2 * (M - r + 1) * r) = 2 * r * (2 * (M - r) + 1 + 1) := by ring
        omega
      · congr 1 <;> omega
    · -- Case 4: `k` even, `n` even
      simp only [hk_odd, hn_odd, ite_false]
      obtain ⟨M, rfl⟩ : ∃ M, n = 2 * M := ⟨n / 2, by omega⟩
      obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r := ⟨k / 2, by omega⟩
      have hr : 1 ≤ r := by omega
      have hrM : r ≤ M := by omega
      have hM : 1 ≤ M := by omega
      let D : ℕ := countNorm3 (2 * r) true 1 * countNorm3 (2 * r) false 1 *
          on3Count (2 * r - 1) true (2 * r - 1)
      have hD_pos : 0 < D := by
        have hon_pos : 0 < on3Count (2 * r - 1) true (2 * r - 1) := by
          rw [(by omega : 2 * r - 1 = 2 * (r - 1) + 1),
            on3Count_add (2 * (r - 1)) 1 (2 * (r - 1) + 1) true,
            (by omega : 2 * (r - 1) + 1 - 2 * (r - 1) = 1)]
          simp only [on3Count, mul_one, countNorm3_one_true]
          exact Nat.mul_pos (on3Count_odd_even_pos (r - 1) true) (by decide)
        exact Nat.mul_pos (Nat.mul_pos (countNorm3_even_pos r hr true)
          (countNorm3_even_pos r hr false)) hon_pos
      apply Nat.eq_of_mul_eq_mul_right hD_pos
      have hD_eq_T : D = frame3Count (2 * r) true (2 * r) true * countNorm3 (2 * r) false 1 := by
        dsimp only [D]; unfold frame3Count; rw [show eps3 true = 1 from rfl]; simp; ring
      have hD_eq_F : D = frame3Count (2 * r) false (2 * r) false * countNorm3 (2 * r) true 1 := by
        dsimp only [D]; unfold frame3Count
        rw [show eps3 false = 2 from rfl, countNorm3_even_eq_12 r hr false, beq_self_eq_true]; ring
      have hsum : numAllLCD σ₃ (2 * M) (2 * r) * D =
          frame3Count (2 * M) true (2 * r) true * countNorm3 (2 * r) false 1 +
            frame3Count (2 * M) true (2 * r) false * countNorm3 (2 * r) true 1 := by
        rw [numAllLCD_ternary_eq_add_disc (by omega), add_mul]
        conv_lhs => arg 1; rw [hD_eq_T, ← mul_assoc,
          card_disc_mul_frame3Count (by omega) (by omega) true]
        conv_lhs => arg 2; rw [hD_eq_F, ← mul_assoc,
          card_disc_mul_frame3Count (by omega) (by omega) false]
      rw [hsum]
      have hon_decomp : ∀ (m : ℕ) (b : Bool), 1 ≤ m → r ≤ m →
          on3Count (2 * m - 1) b (2 * r - 1) =
            3 ^ ((r - 1) * (2 * (m - 1) - (r - 1))) *
              (∏ j ∈ Finset.range (r - 1), (9 ^ (m - 1 - j) - 1)) *
              countNorm3 (2 * (m - r) + 1) b 1 := fun m b hm hrm ↦ by
        have hs1 : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
        have hs2 : 2 * r - 1 = 2 * (r - 1) + 1 := by omega
        rw [hs1, hs2, on3Count_add (2 * (r - 1)) 1 (2 * (m - 1) + 1) b,
          (by omega : 2 * (m - 1) + 1 - 2 * (r - 1) = 2 * (m - r) + 1)]
        simp only [on3Count, mul_one]
        rw [on3Count_odd_even (r - 1) (m - 1) (by omega) b]
      have hcross : countNorm3 (2 * M) true 1 *
          (countNorm3 (2 * (M - r) + 1) true 1 * countNorm3 (2 * r) false 1 +
            countNorm3 (2 * (M - r) + 1) false 1 * countNorm3 (2 * r) true 1) =
          2 * 3 ^ (2 * M - 2) * (9 ^ M - 1) := by
        apply (Nat.cast_inj (R := ℤ)).mp
        have h9 : 1 ≤ 9 ^ M := Nat.one_le_pow M 9 (by norm_num)
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
          countNorm3_int (2 * M) (by omega), countNorm3_int (2 * (M - r) + 1) (by omega),
          countNorm3_int (2 * r) (by omega), countNorm3_int (2 * (M - r) + 1) (by omega),
          countNorm3_int (2 * r) (by omega), Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_pow, Nat.cast_ofNat, Int.ofNat_sub h9, Nat.cast_pow, Nat.cast_ofNat,
          Nat.cast_one]
        unfold countNorm3Z
        have hmM : (2 * M) % 2 = 0 := by omega
        have hmr : (2 * r) % 2 = 0 := by omega
        have hmd : (2 * (M - r) + 1) % 2 ≠ 0 := by omega
        have hdM : (2 * M) / 2 = M := by omega
        have hdr : (2 * r) / 2 = r := by omega
        have hdd : (2 * (M - r) + 1) / 2 = M - r := by omega
        have hne1 : (1 : ZMod 3) ≠ 0 := by decide
        simp only [hmM, hmr, hmd, hdM, hdr, hdd, hne1, ite_true, ite_false, sgn3]
        have hpM1 : (3 : ℤ) ^ (2 * M - 1) = (3 : ℤ) ^ M * (3 : ℤ) ^ (M - 1) := by
          rw [← pow_add, (by omega : M + (M - 1) = 2 * M - 1)]
        have hpM2 : (3 : ℤ) ^ (2 * M - 2) = (3 : ℤ) ^ (M - 1) * (3 : ℤ) ^ (M - 1) := by
          rw [← pow_add, (by omega : M - 1 + (M - 1) = 2 * M - 2)]
        have hpr : (3 : ℤ) ^ (2 * r - 1) = (3 : ℤ) ^ r * (3 : ℤ) ^ (r - 1) := by
          rw [← pow_add, (by omega : r + (r - 1) = 2 * r - 1)]
        have hpdr : (3 : ℤ) ^ (M - r) * (3 : ℤ) ^ (r - 1) = (3 : ℤ) ^ (M - 1) := by
          rw [← pow_add, (by omega : M - r + (r - 1) = M - 1)]
        have hpdr2 : (3 : ℤ) ^ (2 * (M - r)) = (3 : ℤ) ^ (M - r) * (3 : ℤ) ^ (M - r) := by
          rw [← pow_add, two_mul]
        have hpM : (3 : ℤ) ^ (M - r) * (3 : ℤ) ^ r = (3 : ℤ) ^ M := by
          rw [← pow_add, (by omega : M - r + r = M)]
        have hsign : (-1 : ℤ) ^ (M - r) * (-1 : ℤ) ^ r = (-1 : ℤ) ^ M := by
          rw [← pow_add, (by omega : M - r + r = M)]
        have hsign2 : ((-1 : ℤ) ^ M) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm M 2, pow_mul]; norm_num
        have h9M : (9 : ℤ) ^ M = (3 : ℤ) ^ M * (3 : ℤ) ^ M := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc ((3 : ℤ) ^ (2 * M - 1) - (-1) ^ M * 1 * 3 ^ (M - 1)) *
              (((3 : ℤ) ^ (2 * (M - r)) + (-1) ^ (M - r) * 1 * 3 ^ (M - r)) *
                  ((3 : ℤ) ^ (2 * r - 1) - (-1) ^ r * -1 * 3 ^ (r - 1)) +
                ((3 : ℤ) ^ (2 * (M - r)) + (-1) ^ (M - r) * -1 * 3 ^ (M - r)) *
                  ((3 : ℤ) ^ (2 * r - 1) - (-1) ^ r * 1 * 3 ^ (r - 1)))
            = ((3 : ℤ) ^ (M - 1) * ((3 : ℤ) ^ M - (-1) ^ M)) *
                (2 * ((3 : ℤ) ^ (M - r) * (3 : ℤ) ^ (r - 1)) *
                  ((3 : ℤ) ^ (M - r) * (3 : ℤ) ^ r + (-1) ^ (M - r) * (-1) ^ r)) := by
                rw [hpM1, hpr, hpdr2]; ring
          _ = 2 * ((3 : ℤ) ^ (M - 1) * (3 : ℤ) ^ (M - 1)) *
                ((3 : ℤ) ^ M * (3 : ℤ) ^ M - ((-1 : ℤ) ^ M) ^ 2) := by
                rw [hpdr, hpM, hsign]; ring
          _ = 2 * (3 : ℤ) ^ (2 * M - 2) * ((9 : ℤ) ^ M - 1) := by rw [← hpM2, hsign2, ← h9M]
      have hden_pair : countNorm3 (2 * r) true 1 * countNorm3 (2 * r) false 1 =
          3 ^ (2 * r - 2) * (9 ^ r - 1) := by
        apply (Nat.cast_inj (R := ℤ)).mp
        have h9 : 1 ≤ 9 ^ r := Nat.one_le_pow r 9 (by norm_num)
        rw [Nat.cast_mul, countNorm3_int (2 * r) (by omega), countNorm3_int (2 * r) (by omega),
          Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.ofNat_sub h9, Nat.cast_pow,
          Nat.cast_ofNat, Nat.cast_one]
        unfold countNorm3Z
        have hmr : (2 * r) % 2 = 0 := by omega
        have hdr : (2 * r) / 2 = r := by omega
        have hne1 : (1 : ZMod 3) ≠ 0 := by decide
        simp only [hmr, hdr, hne1, ite_true, ite_false, sgn3]
        have hpr1 : (3 : ℤ) ^ (2 * r - 1) = (3 : ℤ) ^ r * (3 : ℤ) ^ (r - 1) := by
          rw [← pow_add, (by omega : r + (r - 1) = 2 * r - 1)]
        have hpr2 : (3 : ℤ) ^ (2 * r - 2) = (3 : ℤ) ^ (r - 1) * (3 : ℤ) ^ (r - 1) := by
          rw [← pow_add, (by omega : r - 1 + (r - 1) = 2 * r - 2)]
        have hsign2 : ((-1 : ℤ) ^ r) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm r 2, pow_mul]; norm_num
        have h9r : (9 : ℤ) ^ r = (3 : ℤ) ^ r * (3 : ℤ) ^ r := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc ((3 : ℤ) ^ (2 * r - 1) - (-1) ^ r * 1 * 3 ^ (r - 1)) *
              ((3 : ℤ) ^ (2 * r - 1) - (-1) ^ r * -1 * 3 ^ (r - 1))
            = ((3 : ℤ) ^ (r - 1) * (3 : ℤ) ^ (r - 1)) *
                ((3 : ℤ) ^ r * (3 : ℤ) ^ r - ((-1 : ℤ) ^ r) ^ 2) := by rw [hpr1]; ring
          _ = (3 : ℤ) ^ (2 * r - 2) * ((9 : ℤ) ^ r - 1) := by rw [← hpr2, hsign2, ← h9r]
      have hprod_step : ∀ m : ℕ, ∏ j ∈ Finset.range r, (9 ^ (m - j) - 1) =
          (9 ^ m - 1) * ∏ j ∈ Finset.range (r - 1), (9 ^ (m - 1 - j) - 1) := fun m ↦ by
        have hr1 : r = (r - 1) + 1 := by omega
        conv_lhs => rw [hr1, Finset.prod_range_succ', Nat.sub_zero, mul_comm]
        exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by congr 2; omega)
      have hLHS : frame3Count (2 * M) true (2 * r) true * countNorm3 (2 * r) false 1 +
          frame3Count (2 * M) true (2 * r) false * countNorm3 (2 * r) true 1 =
          2 * 3 ^ (2 * M - 2 + (r - 1) * (2 * (M - 1) - (r - 1))) *
            ∏ j ∈ Finset.range r, (9 ^ (M - j) - 1) := by
        unfold frame3Count
        rw [show eps3 true = 1 from rfl, show eps3 false = 2 from rfl,
          countNorm3_even_eq_12 M hM true, beq_self_eq_true, show (false == true) = false from rfl,
          hon_decomp M true hM hrM, hon_decomp M false hM hrM, hprod_step M, pow_add]
        calc _ = (countNorm3 (2 * M) true 1 *
              (countNorm3 (2 * (M - r) + 1) true 1 * countNorm3 (2 * r) false 1 +
                countNorm3 (2 * (M - r) + 1) false 1 * countNorm3 (2 * r) true 1)) *
              (3 ^ ((r - 1) * (2 * (M - 1) - (r - 1))) *
                ∏ j ∈ Finset.range (r - 1), (9 ^ (M - 1 - j) - 1)) := by ring
          _ = _ := by rw [hcross]; ring
      have hD_simp : D = 2 * 3 ^ (2 * r - 2 + (r - 1) * (2 * (r - 1) - (r - 1))) *
          ∏ j ∈ Finset.range r, (9 ^ (r - j) - 1) := by
        dsimp only [D]
        rw [hden_pair, hon_decomp r true hr le_rfl, Nat.sub_self, mul_zero, zero_add,
          countNorm3_one_true, hprod_step r, pow_add]; ring
      rw [hLHS, hD_simp, (by omega : 2 * M / 2 = M), (by omega : 2 * r / 2 = r),
        ← qBinom_mul_prod_pow_sub_one_3 9 M r hrM]
      have hexp : 2 * r * (2 * M - 2 * r) / 2 +
          (2 * r - 2 + (r - 1) * (2 * (r - 1) - (r - 1))) =
          2 * M - 2 + (r - 1) * (2 * (M - 1) - (r - 1)) := by
        have hdiv : 2 * r * (2 * M - 2 * r) / 2 = 2 * r * (M - r) := by
          have : 2 * r * (2 * M - 2 * r) = 2 * (2 * r * (M - r)) := by
            zify [hrM, (by omega : 2 * r ≤ 2 * M)]; ring
          omega
        rw [hdiv]
        zify [hM, hr, hrM, (by omega : 2 ≤ 2 * r), (by omega : 2 ≤ 2 * M),
          (by omega : r - 1 ≤ 2 * (r - 1)), (by omega : r - 1 ≤ 2 * (M - 1))]; ring
      rw [← hexp, pow_add]; ring

/-! ### 6. Section 4 ternary length-16 lower bounds -/

private lemma ternary_len16_sum_ge :
    768 * 10 ^ 10 * (2 ^ 15 * Nat.factorial 16) ≤ ∑ k ∈ Finset.Icc 1 8, L3Formula 16 k := by
  decide

private lemma ternary_len16_storage_sum_ge :
    23 * 10 ^ 12 * (2 ^ 15 * Nat.factorial 16) ≤ 3 * ∑ k ∈ Finset.Icc 1 8, L3Formula 16 k := by
  decide

/-- Section 4 rational mass-formula lower bound for ternary length `16` (`1 ≤ k ≤ 8`):
`∑_{k=1}^{8} L_3[16, k] / (2^15 * 16!) ≥ 7.68 × 10^12` (exact value ≈ `7.6881 × 10^12`). -/
theorem ternary_len16_rat_lower_bound :
    (768 : ℚ) * 10 ^ 10 ≤
      ∑ k ∈ Finset.Icc 1 8, (L3Formula 16 k : ℚ) / (2 ^ 15 * Nat.factorial 16 : ℚ) := by
  have hd : (0 : ℚ) < (2 ^ 15 * Nat.factorial 16 : ℚ) := by positivity
  rw [← Finset.sum_div, le_div_iff₀ hd]
  exact_mod_cast ternary_len16_sum_ge

/-- Section 4 storage lower bound for ternary length `16` at `3` bytes per class:
exceeds `23 TB` (`2.3 × 10^13` bytes). -/
theorem ternary_len16_storage_lower_bound :
    (23 : ℚ) * 10 ^ 12 ≤
      3 * ∑ k ∈ Finset.Icc 1 8, (L3Formula 16 k : ℚ) / (2 ^ 15 * Nat.factorial 16 : ℚ) := by
  have hd : (0 : ℚ) < (2 ^ 15 * Nat.factorial 16 : ℚ) := by positivity
  rw [← Finset.sum_div, mul_div_assoc', le_div_iff₀ hd]
  exact_mod_cast ternary_len16_storage_sum_ge

end TernaryMassFormula

end Papers.arxiv_2610_30561
