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
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2610_30561.Defs

import all Papers.arxiv_2610_30561.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Cast.Order
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quaternary Hermitian LCD Mass Formula and Length-14 Lower Bound

This file proves the closed-form mass formula of Li, Shi, Li, and Ling (2024, Theorem 3.4) for
quaternary Hermitian LCD codes (Section 2.2 of Ishizuka, arXiv:2610.30561v1), together with the
computable formula `L4Formula` and the Section 4 length-14 lower bound (`> 2.3 × 10^12` equivalence
classes, `> 7 TB` at 3 bytes per class).

## Main declarations

* `Papers.«arxiv-2610.30561».L4Formula`: computable natural-number formula for `L_4[n, k]`.
* `Papers.«arxiv-2610.30561».numAllLCD_quaternary_mul_prod`: natural-number product identity for
  `numAllLCD (frobeniusEquiv F 2) n k`.
* `Papers.«arxiv-2610.30561».numAllLCD_quaternary_eq`: `numAllLCD (frobeniusEquiv F 2) n k =
  L4Formula n k` for every `n, k` and every finite field `F` of cardinality `4`.
* `Papers.«arxiv-2610.30561».numAllLCD_quaternary_rat`: rational closed form
  `L_4[n, k] = 2^(k(n-k)) * ∏_{i=1}^k (2^(n-k+i) - (-1)^(n-k+i)) / (2^i - (-1)^i)`.
* `Papers.«arxiv-2610.30561».quaternary_len14_ceil_lower_bound`,
  `Papers.«arxiv-2610.30561».quaternary_len14_rat_lower_bound`, and
  `Papers.«arxiv-2610.30561».quaternary_len14_storage_lower_bound`: Section 4 lower bounds for
  quaternary Hermitian length `14`.
-/

public section

open Matrix Module TauCeti

namespace Papers.arxiv_2610_30561

/-! ### 1. Computable closed-form expression `L4Formula` -/

/-- The alternating factor `2^m - (-1)^m` in `ℕ`: `2^m - 1` for even `m`, `2^m + 1` for odd `m`. -/
@[expose] def q4Factor (m : ℕ) : ℕ :=
  if m % 2 = 0 then 2 ^ m - 1 else 2 ^ m + 1

/-- Computable closed-form expression for the number `L_4[n, k]` of quaternary Hermitian LCD
`[n, k]` codes (Li–Shi–Li–Ling 2024, Theorem 3.4; Section 2.2). -/
@[expose] def L4Formula (n k : ℕ) : ℕ :=
  if k ≤ n then
    (2 ^ (k * (n - k)) * ∏ i ∈ Finset.Icc 1 k, q4Factor (n - k + i)) /
      ∏ i ∈ Finset.Icc 1 k, q4Factor i
  else 0

theorem q4Factor_pos {m : ℕ} (hm : 1 ≤ m) : 0 < q4Factor m := by
  unfold q4Factor
  split_ifs
  · have h2 : 2 ≤ 2 ^ m := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hm
    omega
  · exact Nat.succ_pos _

theorem q4Factor_cast_rat (m : ℕ) :
    (q4Factor m : ℚ) = (2 : ℚ) ^ m - (-1 : ℚ) ^ m := by
  unfold q4Factor
  split_ifs with h
  · have hev : Even m := Nat.even_iff.mpr h
    have hpow : (1 : ℕ) ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    rw [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hev.neg_one_pow]
  · have hodd : Odd m := Nat.odd_iff.mpr (by omega)
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hodd.neg_one_pow]
    ring

theorem q4Factor_cast_int (m : ℕ) :
    (q4Factor m : ℤ) = (2 : ℤ) ^ m - (-1 : ℤ) ^ m := by
  unfold q4Factor
  split_ifs with h
  · have hev : Even m := Nat.even_iff.mpr h
    have hpow : (1 : ℕ) ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    rw [Int.ofNat_sub hpow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hev.neg_one_pow]
  · have hodd : Odd m := Nat.odd_iff.mpr (by omega)
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hodd.neg_one_pow]
    ring

/-! ### 2. Hermitian geometry over `𝔽_4` -/

section HermInner

variable {F : Type*} [Field F]

/-- The standard Hermitian inner product `∑ i, x i * σ (y i)` on `Fin n → F`. -/
private def hermInner (σ : F ≃+* F) {n : ℕ} (x y : Fin n → F) : F :=
  ∑ i : Fin n, x i * σ (y i)

private lemma hermInner_add_left (σ : F ≃+* F) {n : ℕ} (x y z : Fin n → F) :
    hermInner σ (x + y) z = hermInner σ x z + hermInner σ y z := by
  simp [hermInner, add_mul, Finset.sum_add_distrib]

private lemma hermInner_add_right (σ : F ≃+* F) {n : ℕ} (x y z : Fin n → F) :
    hermInner σ x (y + z) = hermInner σ x y + hermInner σ x z := by
  simp [hermInner, map_add, mul_add, Finset.sum_add_distrib]

private lemma hermInner_sub_left (σ : F ≃+* F) {n : ℕ} (x y z : Fin n → F) :
    hermInner σ (x - y) z = hermInner σ x z - hermInner σ y z := by
  simp [hermInner, sub_mul, Finset.sum_sub_distrib]

private lemma hermInner_smul_left (σ : F ≃+* F) {n : ℕ} (a : F) (x y : Fin n → F) :
    hermInner σ (a • x) y = a * hermInner σ x y := by
  simp [hermInner, Finset.mul_sum, mul_assoc]

private lemma hermInner_smul_right (σ : F ≃+* F) {n : ℕ} (a : F) (x y : Fin n → F) :
    hermInner σ x (a • y) = σ a * hermInner σ x y := by
  simp only [hermInner, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hermInner_zero_left (σ : F ≃+* F) {n : ℕ} (y : Fin n → F) :
    hermInner σ 0 y = 0 := by
  simp [hermInner]

private lemma hermInner_zero_right (σ : F ≃+* F) {n : ℕ} (x : Fin n → F) :
    hermInner σ x 0 = 0 := by
  simp [hermInner]

end HermInner

section QuaternaryGeometry

variable {F : Type*} [Field F] [Finite F] [CharP F 2]

omit [Field F] [Finite F] [CharP F 2] in
private lemma card_fintype_eq_four [Fintype F] (hF : Nat.card F = 4) :
    Fintype.card F = 4 := by
  simpa only [Nat.card_eq_fintype_card] using hF

private lemma frobeniusEquiv_two_involutive (hF : Nat.card F = 4) :
    Function.Involutive (frobeniusEquiv F 2) := by
  let _ := Fintype.ofFinite F
  have hcard : Fintype.card F = 4 := card_fintype_eq_four hF
  intro x
  change (x ^ 2) ^ 2 = x
  rw [← pow_mul]
  simpa [hcard] using FiniteField.pow_card x

private lemma frobeniusEquiv_two_mul_self (hF : Nat.card F = 4) {x : F} (hx : x ≠ 0) :
    x * frobeniusEquiv F 2 x = 1 :=
  (isUnitaryMonomial_def _).mp (isUnitaryMonomial_quaternary hF) (Units.mk0 x hx)

private lemma frobeniusEquiv_two_fixed_iff (x : F) :
    frobeniusEquiv F 2 x = x ↔ x = 0 ∨ x = 1 := by
  change x ^ 2 = x ↔ x = 0 ∨ x = 1
  constructor
  · intro h
    have h0 : x * (x - 1) = 0 := by
      rw [mul_sub, mul_one, ← sq, sub_eq_zero]
      exact h
    rcases mul_eq_zero.mp h0 with rfl | hx1
    · exact Or.inl rfl
    · exact Or.inr (sub_eq_zero.mp hx1)
  · rintro (rfl | rfl) <;> simp

private lemma exists_nonfixed_frobeniusEquiv_two (hF : Nat.card F = 4) :
    ∃ ω : F, ω + frobeniusEquiv F 2 ω ≠ 0 := by
  classical
  let _ := Fintype.ofFinite F
  have hcard : Fintype.card F = 4 := card_fintype_eq_four hF
  have hlt : ({0, 1} : Finset F).card < (Finset.univ : Finset F).card := by
    calc ({0, 1} : Finset F).card ≤ 2 := Finset.card_le_two
      _ < 4 := by norm_num
      _ = (Finset.univ : Finset F).card := by rw [Finset.card_univ, hcard]
  obtain ⟨ω, _, hω⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨ω, fun hsum ↦ hω ?_⟩
  have hfix : frobeniusEquiv F 2 ω = ω := (CharTwo.add_eq_zero.mp hsum).symm
  rcases (frobeniusEquiv_two_fixed_iff ω).mp hfix with rfl | rfl <;> simp

private lemma hermInner_symm (hF : Nat.card F = 4) {n : ℕ} (x y : Fin n → F) :
    hermInner (frobeniusEquiv F 2) y x =
      frobeniusEquiv F 2 (hermInner (frobeniusEquiv F 2) x y) := by
  have hσ := frobeniusEquiv_two_involutive hF
  simp only [hermInner, map_sum, map_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hσ (y i), mul_comm]

private lemma hermInner_self_eq_zero_or_one (hF : Nat.card F = 4) {n : ℕ} (x : Fin n → F) :
    hermInner (frobeniusEquiv F 2) x x = 0 ∨ hermInner (frobeniusEquiv F 2) x x = 1 := by
  rw [← frobeniusEquiv_two_fixed_iff]
  exact (hermInner_symm hF x x).symm

/-- Every nonzero Hermitian LCD code over `𝔽_4` contains an anisotropic vector `v` with
`⟨v, v⟩ = 1`. -/
private lemma exists_anisotropic_of_isGaloisLCD (hF : Nat.card F = 4) {n : ℕ}
    {V : LinearCode F (Fin n)} (hLCD : IsGaloisLCD (frobeniusEquiv F 2) V) (hne : V ≠ ⊥) :
    ∃ v ∈ V, hermInner (frobeniusEquiv F 2) v v = 1 := by
  set σ := frobeniusEquiv F 2
  by_contra hno
  push Not at hno
  have hiso : ∀ v ∈ V, hermInner σ v v = 0 := fun v hv ↦
    (hermInner_self_eq_zero_or_one hF v).resolve_right (hno v hv)
  obtain ⟨ω, hω⟩ := exists_nonfixed_frobeniusEquiv_two hF
  have horth : ∀ x ∈ V, ∀ y ∈ V, hermInner σ x y = 0 := fun x hx y hy ↦ by
    have hxy0 : hermInner σ (x + y) (x + y) = 0 := hiso _ (V.add_mem hx hy)
    rw [hermInner_add_left, hermInner_add_right, hermInner_add_right,
      hiso x hx, hiso y hy, zero_add, add_zero, hermInner_symm hF x y] at hxy0
    have hsym : σ (hermInner σ x y) = hermInner σ x y := (CharTwo.add_eq_zero.mp hxy0).symm
    have hωxy : hermInner σ (ω • x + y) (ω • x + y) = 0 :=
      hiso _ (V.add_mem (V.smul_mem ω hx) hy)
    rw [hermInner_add_left, hermInner_add_right, hermInner_add_right,
      hermInner_smul_left, hermInner_smul_right, hermInner_smul_left, hermInner_smul_right,
      hiso x hx, hiso y hy, mul_zero, mul_zero, zero_add, add_zero,
      hermInner_symm hF x y, hsym, ← add_mul] at hωxy
    exact (mul_eq_zero.mp hωxy).resolve_left hω
  have hle : V ≤ σ.galoisDual V := fun y hy ↦
    (RingEquiv.mem_galoisDual σ V y).mpr fun x hx ↦ horth x hx y hy
  exact hne (le_bot_iff.mp (((isGaloisLCD_def σ V).mp hLCD) le_rfl hle))

/-- Given an anisotropic vector `v ∈ V` (`⟨v, v⟩ = 1`) in a Hermitian LCD subspace `V`, the
orthogonal complement `V ⊓ (F ∙ v)^⊥` is Hermitian LCD of codimension `1` in `V`. -/
private lemma orthCompl_anisotropic_isGaloisLCD_and_finrank (hF : Nat.card F = 4) {n : ℕ}
    {V : LinearCode F (Fin n)} (hLCD : IsGaloisLCD (frobeniusEquiv F 2) V)
    {v : Fin n → F} (hv : v ∈ V) (hvv : hermInner (frobeniusEquiv F 2) v v = 1) :
    IsGaloisLCD (frobeniusEquiv F 2) (V ⊓ (frobeniusEquiv F 2).galoisDual (Submodule.span F {v})) ∧
      Module.finrank F ↥(V ⊓ (frobeniusEquiv F 2).galoisDual (Submodule.span F {v})) + 1 =
        Module.finrank F V := by
  set σ := frobeniusEquiv F 2
  set L : LinearCode F (Fin n) := Submodule.span F {v}
  set V' : LinearCode F (Fin n) := V ⊓ σ.galoisDual L
  have hmem_L_dual : ∀ w : Fin n → F, w ∈ σ.galoisDual L ↔ hermInner σ v w = 0 := fun w ↦ by
    rw [RingEquiv.mem_galoisDual]
    constructor
    · intro h
      exact h v (Submodule.subset_span (Set.mem_singleton v))
    · intro h x hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      change hermInner σ (a • v) w = 0
      rw [hermInner_smul_left, h, mul_zero]
  have hproj : ∀ y ∈ V, y - hermInner σ y v • v ∈ V' := fun y hy ↦ by
    refine ⟨V.sub_mem hy (V.smul_mem _ hv), (hmem_L_dual _).mpr ?_⟩
    rw [hermInner_symm hF, hermInner_sub_left, hermInner_smul_left, hvv, mul_one, sub_self,
      map_zero]
  have hLCD' : IsGaloisLCD σ V' := by
    rw [isGaloisLCD_iff_galoisHull_eq_bot, eq_bot_iff]
    intro x hx
    rw [mem_galoisHull] at hx
    rcases hx with ⟨⟨hxV, hxL⟩, hxV'⟩
    rw [Submodule.mem_bot]
    have hxdual : x ∈ σ.galoisDual V := by
      rw [RingEquiv.mem_galoisDual]
      intro y hy
      have hy' : y - hermInner σ y v • v ∈ V' := hproj y hy
      have h1 : hermInner σ (y - hermInner σ y v • v) x = 0 :=
        (RingEquiv.mem_galoisDual σ V' x).mp hxV' _ hy'
      have h2 : hermInner σ v x = 0 := (hmem_L_dual x).mp hxL
      rw [hermInner_sub_left, hermInner_smul_left, h2, mul_zero, sub_zero] at h1
      exact h1
    exact (Submodule.mem_bot F).mp (((isGaloisLCD_def σ V).mp hLCD).le_bot ⟨hxV, hxdual⟩)
  have hsup : L ⊔ V' = V := by
    refine le_antisymm (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
      inf_le_left) ?_
    intro y hy
    have hdecomp : y = hermInner σ y v • v + (y - hermInner σ y v • v) := by abel
    rw [hdecomp]
    exact Submodule.add_mem_sup (Submodule.smul_mem L _ (Submodule.subset_span rfl)) (hproj y hy)
  have hinf : L ⊓ V' = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxL, _, hxdual⟩
    rw [Submodule.mem_bot]
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxL
    have h0 : hermInner σ v (a • v) = 0 := (hmem_L_dual _).mp hxdual
    rw [hermInner_smul_right, hvv, mul_one] at h0
    have ha : a = 0 := (σ.map_eq_zero_iff).mp h0
    simp [ha]
  have hv0 : v ≠ 0 := fun h0 ↦ by
    rw [h0, hermInner_zero_left] at hvv
    exact zero_ne_one hvv
  have hfinL : Module.finrank F L = 1 := finrank_span_singleton hv0
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq L V'
  rw [hsup, hinf, finrank_bot, add_zero, hfinL, add_comm] at hsum
  exact ⟨hLCD', hsum.symm⟩

/-- Every `m`-dimensional Hermitian LCD subspace of `𝔽_4^n` is isometric to `𝔽_4^m`. -/
private lemma exists_hermitian_isometry (hF : Nat.card F = 4) {n m : ℕ}
    {V : LinearCode F (Fin n)} (hLCD : IsGaloisLCD (frobeniusEquiv F 2) V)
    (hdim : Module.finrank F V = m) :
    ∃ e : (Fin m → F) ≃ₗ[F] V,
      ∀ x y : Fin m → F,
        hermInner (frobeniusEquiv F 2) (e x).1 (e y).1 = hermInner (frobeniusEquiv F 2) x y := by
  induction m generalizing V with
  | zero =>
    have hVbot : V = ⊥ := Submodule.finrank_eq_zero.mp hdim
    have hfin0 : Module.finrank F (Fin 0 → F) = Module.finrank F V := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hdim]
    refine ⟨LinearEquiv.ofFinrankEq (Fin 0 → F) V hfin0, fun x y ↦ ?_⟩
    have hx : (LinearEquiv.ofFinrankEq (Fin 0 → F) V hfin0 x).1 = 0 :=
      (Submodule.mem_bot F).mp
        ((SetLike.ext_iff.mp hVbot _).mp (LinearEquiv.ofFinrankEq (Fin 0 → F) V hfin0 x).2)
    simp [hermInner, hx]
  | succ m ih =>
    have hne : V ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hdim
      exact Nat.succ_ne_zero m hdim.symm
    obtain ⟨v, hv, hvv⟩ := exists_anisotropic_of_isGaloisLCD hF hLCD hne
    obtain ⟨hLCD', hdim'⟩ := orthCompl_anisotropic_isGaloisLCD_and_finrank hF hLCD hv hvv
    have hm :
        Module.finrank F ↥(V ⊓ (frobeniusEquiv F 2).galoisDual (Submodule.span F {v})) = m := by
      omega
    obtain ⟨e', he'⟩ := ih hLCD' hm
    have hv_orth : ∀ w : Fin m → F, hermInner (frobeniusEquiv F 2) v (e' w).1 = 0 := fun w ↦
      (RingEquiv.mem_galoisDual (frobeniusEquiv F 2) (Submodule.span F {v}) (e' w).1).mp
        (e' w).2.2 v (Submodule.subset_span (Set.mem_singleton v))
    have hφ_mem : ∀ x : Fin (m + 1) → F, x 0 • v + (e' (Fin.tail x)).1 ∈ V := fun x ↦
      V.add_mem (V.smul_mem _ hv) (e' (Fin.tail x)).2.1
    let φ : (Fin (m + 1) → F) →ₗ[F] V :=
      { toFun := fun x ↦ ⟨x 0 • v + (e' (Fin.tail x)).1, hφ_mem x⟩
        map_add' := fun x y ↦ Subtype.ext <| by
          change (x 0 + y 0) • v + (e' (Fin.tail (x + y))).1 =
            x 0 • v + (e' (Fin.tail x)).1 + (y 0 • v + (e' (Fin.tail y)).1)
          have htail : Fin.tail (x + y) = Fin.tail x + Fin.tail y := rfl
          rw [htail, map_add, Submodule.coe_add, add_smul]
          abel_nf
        map_smul' := fun a x ↦ Subtype.ext <| by
          change (a * x 0) • v + (e' (Fin.tail (a • x))).1 =
            a • (x 0 • v + (e' (Fin.tail x)).1)
          have htail : Fin.tail (a • x) = a • Fin.tail x := rfl
          rw [htail, map_smul, Submodule.coe_smul, smul_add, mul_smul] }
    have hisom : ∀ x y : Fin (m + 1) → F,
        hermInner (frobeniusEquiv F 2) (φ x).1 (φ y).1 = hermInner (frobeniusEquiv F 2) x y := by
      intro x y
      change hermInner (frobeniusEquiv F 2) (x 0 • v + (e' (Fin.tail x)).1)
        (y 0 • v + (e' (Fin.tail y)).1) = _
      have h1 : hermInner (frobeniusEquiv F 2) v (e' (Fin.tail y)).1 = 0 := hv_orth (Fin.tail y)
      have h2 : hermInner (frobeniusEquiv F 2) (e' (Fin.tail x)).1 v = 0 := by
        rw [hermInner_symm hF, hv_orth (Fin.tail x), map_zero]
      rw [hermInner_add_left, hermInner_add_right, hermInner_add_right,
        hermInner_smul_left, hermInner_smul_right, hvv, mul_one,
        hermInner_smul_left, h1, mul_zero, add_zero,
        hermInner_smul_right, h2, mul_zero, zero_add, he' (Fin.tail x) (Fin.tail y)]
      simpa [hermInner, Fin.tail] using
        (Fin.sum_univ_succ (fun i : Fin (m + 1) ↦ x i * frobeniusEquiv F 2 (y i))).symm
    have hinj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hx0 : (φ x).1 = 0 := congrArg Subtype.val hx
      have h0 : x 0 = 0 := by
        have hdot : hermInner (frobeniusEquiv F 2) (φ x).1 v = 0 := by
          rw [hx0, hermInner_zero_left]
        change hermInner (frobeniusEquiv F 2) (x 0 • v + (e' (Fin.tail x)).1) v = 0 at hdot
        have h2 : hermInner (frobeniusEquiv F 2) (e' (Fin.tail x)).1 v = 0 := by
          rw [hermInner_symm hF, hv_orth (Fin.tail x), map_zero]
        rw [hermInner_add_left, hermInner_smul_left, hvv, mul_one, h2, add_zero] at hdot
        exact hdot
      have htail0 : Fin.tail x = 0 := by
        have hval : (e' (Fin.tail x)).1 = 0 := by
          change x 0 • v + (e' (Fin.tail x)).1 = 0 at hx0
          rw [h0, zero_smul, zero_add] at hx0
          exact hx0
        exact e'.injective (Subtype.ext (hval.trans (by simp)))
      ext i
      refine Fin.cases h0 (fun j ↦ ?_) i
      exact congrFun htail0 j
    have hbij : Function.Bijective φ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hdim])).mp hinj
        |> fun hsurj ↦ ⟨hinj, hsurj⟩
    exact ⟨LinearEquiv.ofBijective φ hbij, hisom⟩

/-! ### 3. Counting anisotropic vectors and orthonormal frames in `𝔽_4^n` -/

section
variable (F)
/-- Number of anisotropic vectors `v ∈ 𝔽_4^m` with `⟨v, v⟩_H = 1`. -/
private noncomputable def anisoCount4 (m : ℕ) : ℕ :=
  Nat.card {v : Fin m → F // hermInner (frobeniusEquiv F 2) v v = 1}
end

private lemma anisoCount4_zero : anisoCount4 F 0 = 0 := by
  unfold anisoCount4
  have hempty : IsEmpty {v : Fin 0 → F // hermInner (frobeniusEquiv F 2) v v = 1} :=
    ⟨fun ⟨v, hv⟩ ↦ by simp [hermInner] at hv⟩
  exact Nat.card_eq_zero.mpr (Or.inl hempty)

private lemma anisoCount4_succ (hF : Nat.card F = 4) (m : ℕ) :
    anisoCount4 F (m + 1) = anisoCount4 F m + 3 * (4 ^ m - anisoCount4 F m) := by
  classical
  let _ := Fintype.ofFinite F
  have hcardF : Fintype.card F = 4 := card_fintype_eq_four hF
  set σ := frobeniusEquiv F 2
  have hcard_all : Fintype.card (Fin m → F) = 4 ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin, hcardF]
  have hzero_count :
      Nat.card {w : Fin m → F // hermInner σ w w = 0} = 4 ^ m - anisoCount4 F m := by
    have hiff : ∀ w : Fin m → F, hermInner σ w w = 0 ↔ ¬ hermInner σ w w = 1 := fun w ↦ by
      rcases hermInner_self_eq_zero_or_one hF w with h0 | h1
      · constructor
        · intro _ h1'; exact zero_ne_one (h0.symm.trans h1')
        · intro _; exact h0
      · constructor
        · intro h0; exact absurd (h0.symm.trans h1) zero_ne_one
        · intro hne; exact absurd h1 hne
    have h0eq : Nat.card {w : Fin m → F // hermInner σ w w = 0} =
        Fintype.card {w : Fin m → F // ¬ hermInner σ w w = 1} := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_congr (Equiv.subtypeEquivRight hiff)
    rw [h0eq, Fintype.card_subtype_compl, hcard_all]
    unfold anisoCount4
    rw [Nat.card_eq_fintype_card]
  have hnz_card : Nat.card {a : F // a ≠ 0} = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcardF]
  let e :
      {v : Fin (m + 1) → F // hermInner σ v v = 1} ≃
        {w : Fin m → F // hermInner σ w w = 1} ⊕
          ({a : F // a ≠ 0} × {w : Fin m → F // hermInner σ w w = 0}) :=
    { toFun := fun ⟨v, hv⟩ ↦
        if h0 : v 0 = 0 then
          Sum.inl ⟨Fin.tail v, by
            rw [hermInner, Fin.sum_univ_succ, h0, zero_mul, zero_add] at hv
            exact hv⟩
        else
          Sum.inr ⟨⟨v 0, h0⟩, ⟨Fin.tail v, by
            rw [hermInner, Fin.sum_univ_succ, frobeniusEquiv_two_mul_self hF h0] at hv
            have : (1 : F) + hermInner σ (Fin.tail v) (Fin.tail v) = 1 + 0 := by
              simpa [hermInner, Fin.tail] using hv
            exact add_left_cancel this⟩⟩
      invFun := fun s ↦ match s with
        | Sum.inl ⟨w, hw⟩ =>
          ⟨Fin.cons 0 w, by
            rw [hermInner, Fin.sum_univ_succ]
            simpa [hermInner] using hw⟩
        | Sum.inr ⟨⟨a, ha⟩, ⟨w, hw⟩⟩ =>
          ⟨Fin.cons a w, by
            rw [hermInner, Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            rw [frobeniusEquiv_two_mul_self hF ha]
            change 1 + hermInner σ w w = 1
            rw [hw, add_zero]⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        apply Subtype.ext
        by_cases h0 : v 0 = 0
        · simp only [h0, dite_true]
          change Fin.cons 0 (Fin.tail v) = v
          rw [← h0]
          exact Fin.cons_self_tail v
        · simp only [h0, dite_false]
          exact Fin.cons_self_tail v
      right_inv := fun s ↦ match s with
        | Sum.inl ⟨w, hw⟩ => by simp
        | Sum.inr ⟨⟨a, ha⟩, ⟨w, hw⟩⟩ => by simp [ha] }
  calc anisoCount4 F (m + 1)
      = Nat.card ({w : Fin m → F // hermInner σ w w = 1} ⊕
          ({a : F // a ≠ 0} × {w : Fin m → F // hermInner σ w w = 0})) := Nat.card_congr e
    _ = anisoCount4 F m + 3 * (4 ^ m - anisoCount4 F m) := by
        rw [Nat.card_sum, Nat.card_prod, hnz_card, hzero_count]
        rfl

private lemma two_mul_anisoCount4_int (hF : Nat.card F = 4) (m : ℕ) :
    2 * (anisoCount4 F m : ℤ) = (4 : ℤ) ^ m - (-2 : ℤ) ^ m := by
  induction m with
  | zero => simp [anisoCount4_zero]
  | succ m ih =>
    have hle : anisoCount4 F m ≤ 4 ^ m := by
      classical
      let _ := Fintype.ofFinite F
      have hcardF : Fintype.card F = 4 := card_fintype_eq_four hF
      unfold anisoCount4
      rw [Nat.card_eq_fintype_card]
      calc Fintype.card {v : Fin m → F // hermInner (frobeniusEquiv F 2) v v = 1}
          ≤ Fintype.card (Fin m → F) := Fintype.card_subtype_le _
        _ = 4 ^ m := by rw [Fintype.card_fun, Fintype.card_fin, hcardF]
    rw [anisoCount4_succ hF m, Nat.cast_add, Nat.cast_mul, Int.ofNat_sub hle]
    push_cast
    linarith [pow_succ (4 : ℤ) m, pow_succ (-2 : ℤ) m]

private lemma anisoCount4_eq (hF : Nat.card F = 4) {m : ℕ} (hm : 1 ≤ m) :
    anisoCount4 F m = 2 ^ (m - 1) * q4Factor m := by
  refine (Nat.cast_inj (R := ℤ)).mp ?_
  have h2 := two_mul_anisoCount4_int hF m
  have hq := q4Factor_cast_int m
  have hpow : (2 : ℤ) * (2 : ℤ) ^ (m - 1) = (2 : ℤ) ^ m := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  have h4 : (4 : ℤ) ^ m = (2 : ℤ) ^ m * (2 : ℤ) ^ m := by
    rw [← mul_pow]; norm_num
  have hneg2 : (-2 : ℤ) ^ m = (2 : ℤ) ^ m * (-1 : ℤ) ^ m := by
    rw [← mul_pow]; norm_num
  push_cast
  rw [hq]
  have hmul : 2 * (anisoCount4 F m : ℤ) =
      2 * ((2 : ℤ) ^ (m - 1) * ((2 : ℤ) ^ m - (-1 : ℤ) ^ m)) := by
    rw [h2, h4, hneg2]
    calc (2 : ℤ) ^ m * (2 : ℤ) ^ m - (2 : ℤ) ^ m * (-1 : ℤ) ^ m
        = (2 : ℤ) ^ m * ((2 : ℤ) ^ m - (-1 : ℤ) ^ m) := by ring
      _ = 2 * ((2 : ℤ) ^ (m - 1) * ((2 : ℤ) ^ m - (-1 : ℤ) ^ m)) := by rw [← hpow]; ring
  omega

private lemma card_anisotropic_of_isGaloisLCD (hF : Nat.card F = 4) {n m : ℕ}
    {V : LinearCode F (Fin n)} (hLCD : IsGaloisLCD (frobeniusEquiv F 2) V)
    (hdim : Module.finrank F V = m) :
    Nat.card {v : V // hermInner (frobeniusEquiv F 2) v.1 v.1 = 1} = anisoCount4 F m := by
  obtain ⟨e, he⟩ := exists_hermitian_isometry hF hLCD hdim
  refine (Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ ⟨e x, by rw [he x x]; exact hx⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, by
        have h := he (e.symm y) (e.symm y)
        rw [e.apply_symm_apply] at h
        exact h.symm.trans hy⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y) }).symm

/-- Ordered orthonormal `k`-tuples inside a subspace `V ≤ 𝔽_4^n`. -/
private abbrev ONFrame4 (σ : F ≃+* F) {n : ℕ} (V : LinearCode F (Fin n)) (k : ℕ) : Type _ :=
  {f : Fin k → V // ∀ i j : Fin k, hermInner σ (f i).1 (f j).1 = if i = j then 1 else 0}

private lemma card_onFrame4 (hF : Nat.card F = 4) {n : ℕ} :
    ∀ k m : ℕ, k ≤ m → ∀ V : LinearCode F (Fin n),
      IsGaloisLCD (frobeniusEquiv F 2) V → Module.finrank F V = m →
      Nat.card (ONFrame4 (frobeniusEquiv F 2) V k) =
        ∏ j ∈ Finset.range k, anisoCount4 F (m - j) := by
  intro k
  induction k with
  | zero =>
    intro m _ V _ _
    let _ : Unique (ONFrame4 (frobeniusEquiv F 2) V 0) :=
      { default := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
        uniq := fun ⟨f, _⟩ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i) }
    simp
  | succ k ih =>
    intro m hkm V hLCD hdim
    let V' (v : V) : LinearCode F (Fin n) :=
      V ⊓ (frobeniusEquiv F 2).galoisDual (Submodule.span F {v.1})
    let e :
        ONFrame4 (frobeniusEquiv F 2) V (k + 1) ≃
          Σ v : {v : V // hermInner (frobeniusEquiv F 2) v.1 v.1 = 1},
            ONFrame4 (frobeniusEquiv F 2) (V' v.1) k :=
      { toFun := fun ⟨f, hf⟩ ↦
          ⟨⟨f 0, by simpa using hf 0 0⟩,
            ⟨fun i ↦ ⟨(f i.succ).1, (f i.succ).2,
              (RingEquiv.mem_galoisDual (frobeniusEquiv F 2) _ _).mpr fun x hx ↦ by
                obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
                have hne : (0 : Fin (k + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
                have h0i : hermInner (frobeniusEquiv F 2) (f 0).1 (f i.succ).1 = 0 := by
                  simpa [hne] using hf 0 i.succ
                change hermInner (frobeniusEquiv F 2) (a • (f 0).1) (f i.succ).1 = 0
                rw [hermInner_smul_left, h0i, mul_zero]⟩,
              fun i j ↦ by
                have hij : i.succ = j.succ ↔ i = j := Fin.succ_inj
                simpa [hij] using hf i.succ j.succ⟩⟩
        invFun := fun ⟨⟨v, hv⟩, ⟨g, hg⟩⟩ ↦
          ⟨Fin.cons v (fun i ↦ ⟨(g i).1, (g i).2.1⟩), fun i j ↦ by
            refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
            · simpa using hv
            · have hne : (0 : Fin (k + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
              have h0 : hermInner (frobeniusEquiv F 2) v.1 (g j').1 = 0 :=
                (RingEquiv.mem_galoisDual (frobeniusEquiv F 2) _ (g j').1).mp (g j').2.2 v.1
                  (Submodule.subset_span rfl)
              simpa [hne] using h0
            · have h0 : hermInner (frobeniusEquiv F 2) v.1 (g i').1 = 0 :=
                (RingEquiv.mem_galoisDual (frobeniusEquiv F 2) _ (g i').1).mp (g i').2.2 v.1
                  (Submodule.subset_span rfl)
              have h0' : hermInner (frobeniusEquiv F 2) (g i').1 v.1 = 0 := by
                rw [hermInner_symm hF, h0, map_zero]
              simpa [Fin.succ_ne_zero] using h0'
            · simpa [Fin.succ_inj] using hg i' j'⟩
        left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
        right_inv := fun ⟨⟨v, _⟩, ⟨g, _⟩⟩ ↦ by
          refine Sigma.ext rfl (heq_of_eq ?_)
          exact Subtype.ext (funext fun i ↦ Subtype.ext rfl) }
    classical
    let _ := Fintype.ofFinite F
    have hfiber : ∀ v : {v : V // hermInner (frobeniusEquiv F 2) v.1 v.1 = 1},
        Nat.card (ONFrame4 (frobeniusEquiv F 2) (V' v.1) k) =
          ∏ j ∈ Finset.range k, anisoCount4 F (m - 1 - j) := by
      rintro ⟨v, hv⟩
      obtain ⟨hLCD', hdim'⟩ := orthCompl_anisotropic_isGaloisLCD_and_finrank hF hLCD v.2 hv
      have hdim'' : Module.finrank F (V' v) = m - 1 := by
        change Module.finrank F ↥(V ⊓ (frobeniusEquiv F 2).galoisDual (Submodule.span F {v.1})) =
          m - 1
        omega
      exact ih (m - 1) (by omega) (V' v) hLCD' hdim''
    calc Nat.card (ONFrame4 (frobeniusEquiv F 2) V (k + 1))
        = Nat.card (Σ v : {v : V // hermInner (frobeniusEquiv F 2) v.1 v.1 = 1},
            ONFrame4 (frobeniusEquiv F 2) (V' v.1) k) :=
          Nat.card_congr e
      _ = ∑ v : {v : V // hermInner (frobeniusEquiv F 2) v.1 v.1 = 1},
            Nat.card (ONFrame4 (frobeniusEquiv F 2) (V' v.1) k) := by
          simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
      _ = ∑ _v : {v : V // hermInner (frobeniusEquiv F 2) v.1 v.1 = 1},
            ∏ j ∈ Finset.range k, anisoCount4 F (m - 1 - j) :=
          Finset.sum_congr rfl fun v _ ↦ hfiber v
      _ = Nat.card {v : V // hermInner (frobeniusEquiv F 2) v.1 v.1 = 1} *
            ∏ j ∈ Finset.range k, anisoCount4 F (m - 1 - j) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
      _ = anisoCount4 F m * ∏ j ∈ Finset.range k, anisoCount4 F (m - 1 - j) := by
          rw [card_anisotropic_of_isGaloisLCD hF hLCD hdim]
      _ = ∏ j ∈ Finset.range (k + 1), anisoCount4 F (m - j) := by
          rw [Finset.prod_range_succ', Nat.sub_zero, mul_comm]
          congr 1
          exact Finset.prod_congr rfl fun j _ ↦ by congr 1; omega

omit [Finite F] [CharP F 2] in
private lemma sigma_onFrame4_ext {σ : F ≃+* F} {n k : ℕ}
    {C₁ C₂ : LCDCode σ n k} {x : ONFrame4 σ C₁.1 k} {y : ONFrame4 σ C₂.1 k}
    (hC : C₁ = C₂) (hxy : ∀ i, (x.1 i).1 = (y.1 i).1) :
    (⟨C₁, x⟩ : Σ C : LCDCode σ n k, ONFrame4 σ C.1 k) = ⟨C₂, y⟩ := by
  subst hC
  congr 1
  exact Subtype.ext (funext fun i ↦ Subtype.ext (hxy i))

private lemma card_onFrame4_top_eq_mul (hF : Nat.card F = 4) {n k : ℕ} :
    Nat.card (ONFrame4 (frobeniusEquiv F 2) (⊤ : LinearCode F (Fin n)) k) =
      numAllLCD (frobeniusEquiv F 2) n k * ∏ j ∈ Finset.range k, anisoCount4 F (k - j) := by
  classical
  let _ := Fintype.ofFinite F
  set σ := frobeniusEquiv F 2
  have hσ := frobeniusEquiv_two_involutive hF
  have hspan : ∀ f : ONFrame4 σ (⊤ : LinearCode F (Fin n)) k,
      let G : Matrix (Fin k) (Fin n) F := fun i j ↦ (f.1 i).1 j
      IsGaloisLCD σ G.generatedBy ∧ Module.finrank F G.generatedBy = k := by
    intro ⟨f, hf⟩ G
    have hgram : gramMatrix σ G = 1 := by
      ext i j
      rw [gramMatrix_apply, Matrix.one_apply]
      simpa [hermInner, G] using hf i j
    have hdet : (gramMatrix σ G).det ≠ 0 := by rw [hgram, Matrix.det_one]; exact one_ne_zero
    obtain ⟨hli, hLCD⟩ :=
      (det_gramMatrix_ne_zero_iff_linearIndependent_and_isGaloisLCD hσ G).mp hdet
    refine ⟨hLCD, ?_⟩
    rw [Matrix.generatedBy_def]
    have hinj : Function.Injective G.vecMulLinear := Matrix.vecMul_injective_iff.mpr hli
    simpa [Module.finrank_fintype_fun_eq_card] using LinearMap.finrank_range_of_inj hinj
  let e :
      ONFrame4 σ (⊤ : LinearCode F (Fin n)) k ≃ Σ C : LCDCode σ n k, ONFrame4 σ C.1 k :=
    { toFun := fun f ↦
        let G : Matrix (Fin k) (Fin n) F := fun i j ↦ (f.1 i).1 j
        ⟨⟨G.generatedBy, hspan f⟩,
          ⟨fun i ↦ ⟨(f.1 i).1, Matrix.row_mem_generatedBy G i⟩, fun i j ↦ f.2 i j⟩⟩
      invFun := fun ⟨C, g⟩ ↦
        ⟨fun i ↦ ⟨(g.1 i).1, Submodule.mem_top⟩, fun i j ↦ g.2 i j⟩
      left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (funext fun i ↦ Subtype.ext rfl)
      right_inv := fun ⟨⟨C, hCLCD, hCdim⟩, ⟨g, hg⟩⟩ ↦ by
        let G : Matrix (Fin k) (Fin n) F := fun i j ↦ (g i).1 j
        have hle : G.generatedBy ≤ C := by
          intro x hx
          obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
          have hsum : a ᵥ* G = ∑ i : Fin k, a i • (g i).1 := by
            ext j; simp [vecMul, dotProduct, G]
          rw [hsum]
          exact C.sum_mem fun i _ ↦ C.smul_mem _ (g i).2
        have hdimG : Module.finrank F G.generatedBy = k :=
          (hspan ⟨fun i ↦ ⟨(g i).1, Submodule.mem_top⟩, hg⟩).2
        have heqC : G.generatedBy = C :=
          Submodule.eq_of_le_of_finrank_eq hle (hdimG.trans hCdim.symm)
        exact sigma_onFrame4_ext (Subtype.ext heqC) (fun _ ↦ rfl) }
  calc Nat.card (ONFrame4 σ (⊤ : LinearCode F (Fin n)) k)
      = Nat.card (Σ C : LCDCode σ n k, ONFrame4 σ C.1 k) := Nat.card_congr e
    _ = ∑ C : LCDCode σ n k, Nat.card (ONFrame4 σ C.1 k) := by
        simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
    _ = ∑ _C : LCDCode σ n k, ∏ j ∈ Finset.range k, anisoCount4 F (k - j) :=
        Finset.sum_congr rfl fun C _ ↦ card_onFrame4 hF k k le_rfl C.1 C.2.1 C.2.2
    _ = numAllLCD σ n k * ∏ j ∈ Finset.range k, anisoCount4 F (k - j) := by
        change _ = Nat.card (LCDCode σ n k) * _
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

private lemma prod_range_sub_eq_prod_Icc {α : Type*} [CommMonoid α] (f : ℕ → α)
    {m k : ℕ} (hk : k ≤ m) :
    ∏ j ∈ Finset.range k, f (m - j) = ∏ i ∈ Finset.Icc 1 k, f (m - k + i) := by
  refine Finset.prod_bij (fun j _ ↦ k - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_range] at hj₁ hj₂
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact ⟨k - i, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rw [Finset.mem_range] at hj
    congr 1
    omega

/-! ### 4. Main closed-form mass formula theorems for `L_4[n, k]` -/

/-- Natural-number product form of **Li–Shi–Li–Ling (2024, Theorem 3.4)**:
`L_4[n, k] * ∏_{i=1}^k (2^i - (-1)^i) = 2^(k(n-k)) * ∏_{i=1}^k (2^(n-k+i) - (-1)^(n-k+i))`. -/
theorem numAllLCD_quaternary_mul_prod (hF : Nat.card F = 4) {n k : ℕ} (hk : k ≤ n) :
    numAllLCD (frobeniusEquiv F 2) n k * ∏ i ∈ Finset.Icc 1 k, q4Factor i =
      2 ^ (k * (n - k)) * ∏ i ∈ Finset.Icc 1 k, q4Factor (n - k + i) := by
  set σ := frobeniusEquiv F 2
  have htop_dim : Module.finrank F (⊤ : LinearCode F (Fin n)) = n := by
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hmain := (card_onFrame4 hF k n hk ⊤ (isGaloisLCD_top σ) htop_dim).symm.trans
    (card_onFrame4_top_eq_mul hF)
  rw [prod_range_sub_eq_prod_Icc (anisoCount4 F) hk,
    prod_range_sub_eq_prod_Icc (anisoCount4 F) le_rfl] at hmain
  have hlhs : ∏ i ∈ Finset.Icc 1 k, anisoCount4 F (k - k + i) =
      (∏ i ∈ Finset.Icc 1 k, 2 ^ (i - 1)) * ∏ i ∈ Finset.Icc 1 k, q4Factor i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Nat.sub_self, zero_add]
    exact anisoCount4_eq hF (Finset.mem_Icc.mp hi).1
  have hrhs : ∏ i ∈ Finset.Icc 1 k, anisoCount4 F (n - k + i) =
      (∏ i ∈ Finset.Icc 1 k, 2 ^ (i - 1)) *
        (2 ^ (k * (n - k)) * ∏ i ∈ Finset.Icc 1 k, q4Factor (n - k + i)) := by
    have hpow : ∏ i ∈ Finset.Icc 1 k, 2 ^ (n - k + i - 1) =
        (∏ i ∈ Finset.Icc 1 k, 2 ^ (i - 1)) * 2 ^ (k * (n - k)) := by
      have hconst : (2 : ℕ) ^ (k * (n - k)) = ∏ _i ∈ Finset.Icc 1 k, 2 ^ (n - k) := by
        rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← pow_mul, mul_comm]
      rw [hconst, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      rw [← pow_add]
      congr 1
      omega
    calc ∏ i ∈ Finset.Icc 1 k, anisoCount4 F (n - k + i)
        = ∏ i ∈ Finset.Icc 1 k, (2 ^ (n - k + i - 1) * q4Factor (n - k + i)) :=
          Finset.prod_congr rfl fun i hi ↦
            anisoCount4_eq hF (by have := (Finset.mem_Icc.mp hi).1; omega)
      _ = (∏ i ∈ Finset.Icc 1 k, 2 ^ (n - k + i - 1)) *
            ∏ i ∈ Finset.Icc 1 k, q4Factor (n - k + i) := Finset.prod_mul_distrib
      _ = (∏ i ∈ Finset.Icc 1 k, 2 ^ (i - 1)) *
            (2 ^ (k * (n - k)) * ∏ i ∈ Finset.Icc 1 k, q4Factor (n - k + i)) := by
          rw [hpow, mul_assoc]
  rw [hlhs, hrhs] at hmain
  have hpos : 0 < ∏ i ∈ Finset.Icc 1 k, 2 ^ (i - 1) :=
    Finset.prod_pos fun i _ ↦ pow_pos (by norm_num) _
  have hmain' : (∏ i ∈ Finset.Icc 1 k, 2 ^ (i - 1)) *
      (numAllLCD σ n k * ∏ i ∈ Finset.Icc 1 k, q4Factor i) =
      (∏ i ∈ Finset.Icc 1 k, 2 ^ (i - 1)) *
      (2 ^ (k * (n - k)) * ∏ i ∈ Finset.Icc 1 k, q4Factor (n - k + i)) := by
    linarith [hmain]
  exact Nat.eq_of_mul_eq_mul_left hpos hmain'

/-- Exact equality `numAllLCD (frobeniusEquiv F 2) n k = L4Formula n k` for all `n, k : ℕ`
(including `k > n`, where both vanish). -/
theorem numAllLCD_quaternary_eq (hF : Nat.card F = 4) (n k : ℕ) :
    numAllLCD (frobeniusEquiv F 2) n k = L4Formula n k := by
  unfold L4Formula
  split_ifs with hk
  · have hden_pos : 0 < ∏ i ∈ Finset.Icc 1 k, q4Factor i :=
      Finset.prod_pos fun i hi ↦ q4Factor_pos (Finset.mem_Icc.mp hi).1
    exact Nat.eq_div_of_mul_eq_left hden_pos.ne' (numAllLCD_quaternary_mul_prod hF hk)
  · change Nat.card (LCDCode (frobeniusEquiv F 2) n k) = 0
    have hempty : IsEmpty (LCDCode (frobeniusEquiv F 2) n k) := ⟨fun ⟨C, _, hC⟩ ↦ by
      have hle : Module.finrank F C ≤ n := by
        simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
      omega⟩
    exact Nat.card_eq_zero.mpr (Or.inl hempty)

/-- **Li–Shi–Li–Ling (2024, Theorem 3.4)** (Section 2.2): rational closed-form mass formula for
quaternary Hermitian LCD `[n, k]` codes (`0 ≤ k ≤ n`):
`L_4[n, k] = 2^(k(n-k)) * ∏_{i=1}^k (2^(n-k+i) - (-1)^(n-k+i)) / (2^i - (-1)^i)`. -/
theorem numAllLCD_quaternary_rat (hF : Nat.card F = 4) {n k : ℕ} (hk : k ≤ n) :
    (numAllLCD (frobeniusEquiv F 2) n k : ℚ) =
      (2 : ℚ) ^ (k * (n - k)) *
        ∏ i ∈ Finset.Icc 1 k,
          ((2 : ℚ) ^ (n - k + i) - (-1 : ℚ) ^ (n - k + i)) /
            ((2 : ℚ) ^ i - (-1 : ℚ) ^ i) := by
  have hnat := numAllLCD_quaternary_mul_prod hF hk
  have hrat :
      (numAllLCD (frobeniusEquiv F 2) n k : ℚ) *
          ∏ i ∈ Finset.Icc 1 k, (q4Factor i : ℚ) =
        (2 : ℚ) ^ (k * (n - k)) *
          ∏ i ∈ Finset.Icc 1 k, (q4Factor (n - k + i) : ℚ) := by
    exact_mod_cast hnat
  have hden_ne : (∏ i ∈ Finset.Icc 1 k, (q4Factor i : ℚ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
    exact Nat.cast_ne_zero.mpr (q4Factor_pos (Finset.mem_Icc.mp hi).1).ne'
  rw [Finset.prod_div_distrib]
  simp_rw [← q4Factor_cast_rat]
  rw [mul_div_assoc', eq_div_iff hden_ne]
  exact hrat

end QuaternaryGeometry

/-! ### 5. Section 4 length-14 lower bounds -/

private lemma quaternary_len14_sum_ge :
    23 * 10 ^ 11 * (3 ^ 13 * Nat.factorial 14) ≤ ∑ k ∈ Finset.Icc 1 7, L4Formula 14 k := by
  decide

private lemma quaternary_len14_storage_sum_ge :
    7 * 10 ^ 12 * (3 ^ 13 * Nat.factorial 14) ≤ 3 * ∑ k ∈ Finset.Icc 1 7, L4Formula 14 k := by
  decide

/-- Section 4 integer-ceiling lower bound for quaternary Hermitian length `14` (`1 ≤ k ≤ 7`):
at least `2.3 × 10^12` inequivalent LCD codes. -/
theorem quaternary_len14_ceil_lower_bound :
    23 * 10 ^ 11 ≤
      ∑ k ∈ Finset.Icc 1 7,
        (L4Formula 14 k + 3 ^ 13 * Nat.factorial 14 - 1) / (3 ^ 13 * Nat.factorial 14) := by
  decide

/-- Section 4 rational mass-formula lower bound for quaternary Hermitian length `14` (`1 ≤ k ≤ 7`):
`∑_{k=1}^7 L_4[14, k] / (3^13 · 14!) ≥ 2.3 × 10^12` (exact value ≈ `2.3545 × 10^12`). -/
theorem quaternary_len14_rat_lower_bound :
    (23 : ℚ) * 10 ^ 11 ≤
      ∑ k ∈ Finset.Icc 1 7, (L4Formula 14 k : ℚ) / (3 ^ 13 * Nat.factorial 14 : ℚ) := by
  have hd : (0 : ℚ) < (3 ^ 13 * Nat.factorial 14 : ℚ) := by positivity
  rw [← Finset.sum_div, le_div_iff₀ hd]
  exact_mod_cast quaternary_len14_sum_ge

/-- Section 4 storage lower bound for quaternary Hermitian length `14` at `3` bytes per class:
exceeds `7 TB` (`7 × 10^12` bytes). -/
theorem quaternary_len14_storage_lower_bound :
    (7 : ℚ) * 10 ^ 12 ≤
      3 * ∑ k ∈ Finset.Icc 1 7, (L4Formula 14 k : ℚ) / (3 ^ 13 * Nat.factorial 14 : ℚ) := by
  have hd : (0 : ℚ) < (3 ^ 13 * Nat.factorial 14 : ℚ) := by positivity
  rw [← Finset.sum_div, mul_div_assoc', le_div_iff₀ hd]
  exact_mod_cast quaternary_len14_storage_sum_ge

end Papers.arxiv_2610_30561
