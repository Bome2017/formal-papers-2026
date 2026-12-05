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
# Binary Euclidean LCD Mass Formula and Length-20 Lower Bound

This file proves the closed-form mass formula of Carlet, Mesnager, Tang, and Qi (2019) for binary
(`q = 2`) Euclidean LCD codes across all four parity cases of `(n, k)` (Section 2.2 of Ishizuka,
arXiv:2610.30561v1), together with the Section 4 lower bounds for binary length `20`
(`> 1.18 × 10^12` equivalence classes, `> 3.5 TB` at 3 bytes per class).

## Main declarations

* `Papers.«arxiv-2610.30561».L2Formula`: computable closed-form formula matching the four parity
  cases of Section 2.2 verbatim via `qBinom 4`.
* `Papers.«arxiv-2610.30561».numAllLCD_binary_eq`:
  `numAllLCD (RingEquiv.refl (ZMod 2)) n k = L2Formula n k` for `0 < k < n`.
* `Papers.«arxiv-2610.30561».binary_len20_rat_lower_bound` and
  `Papers.«arxiv-2610.30561».binary_len20_storage_lower_bound`: Section 4 numerical bounds.
-/

public section

open Matrix Module TauCeti

namespace Papers.arxiv_2610_30561

/-! ### 1. Computable closed-form formula `L2Formula` -/

/-- Computable closed-form expression for `L_2[n, k]` (Carlet–Mesnager–Tang–Qi 2019; Section 2.2),
matching all four parity cases verbatim via `qBinom 4`. -/
@[expose] def L2Formula (n k : ℕ) : ℕ :=
  if k % 2 = 1 then
    if n % 2 = 0 then
      2 ^ ((n * k - k ^ 2 + n - 1) / 2) * qBinom 4 (n / 2 - 1) ((k - 1) / 2)
    else
      2 ^ ((k + 1) * (n - k) / 2) * qBinom 4 ((n - 1) / 2) ((k - 1) / 2)
  else
    if n % 2 = 1 then
      2 ^ (k * (n - k + 1) / 2) * qBinom 4 ((n - 1) / 2) (k / 2)
    else
      2 ^ (k * (n - k) / 2) *
        (2 ^ (n - k) * qBinom 4 (n / 2 - 1) (k / 2 - 1) + qBinom 4 (n / 2 - 1) (k / 2))

/-! ### 2. Shared Euclidean and Gaussian-binomial helpers -/

section SharedHelpers

/-- Product identity for `qBinom`:
`qBinom q M r * ∏_{j=0}^{r-1} (q^(r-j) - 1) = ∏_{j=0}^{r-1} (q^(M-j) - 1)` for `r ≤ M`. -/
private lemma qBinom_mul_prod_pow_sub_one (q M : ℕ) :
    ∀ r : ℕ, r ≤ M →
      qBinom q M r * ∏ j ∈ Finset.range r, (q ^ (r - j) - 1) =
        ∏ j ∈ Finset.range r, (q ^ (M - j) - 1) := by
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    have hprod_l : ∏ j ∈ Finset.range (r + 1), (q ^ (r + 1 - j) - 1) =
        (q ^ (r + 1) - 1) * ∏ j ∈ Finset.range r, (q ^ (r - j) - 1) := by
      rw [Finset.prod_range_succ', Nat.sub_zero, mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun j _ ↦ by congr 2; omega
    have hprod_r : ∏ j ∈ Finset.range (r + 1), (q ^ (M - j) - 1) =
        (∏ j ∈ Finset.range r, (q ^ (M - j) - 1)) * (q ^ (M - r) - 1) :=
      Finset.prod_range_succ _ r
    rw [hprod_l, hprod_r, ← mul_assoc, qBinom_mul_pow_sub_one q M r, mul_right_comm,
      ih (Nat.le_of_succ_le hr)]

variable {F : Type*} [Field F]

private lemma mem_refl_galoisDual_iff {n : ℕ} {V : LinearCode F (Fin n)} {y : Fin n → F} :
    y ∈ (RingEquiv.refl F).galoisDual V ↔ ∀ x ∈ V, x ⬝ᵥ y = 0 := by
  simp [dotProduct]

private lemma mem_refl_galoisDual_span_singleton {n : ℕ} {v y : Fin n → F} :
    y ∈ (RingEquiv.refl F).galoisDual (Submodule.span F {v}) ↔ v ⬝ᵥ y = 0 := by
  rw [mem_refl_galoisDual_iff]
  constructor
  · intro h; exact h v (Submodule.subset_span rfl)
  · intro h x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [smul_dotProduct, h, smul_zero]

/-- Orthogonal complement of an anisotropic vector `v ∈ V` (`v ⬝ᵥ v ≠ 0`) inside a Euclidean LCD
subspace `V` is Euclidean LCD of codimension `1` in `V`. -/
private lemma orthCompl_anisotropic_euclidean {n : ℕ} {V : LinearCode F (Fin n)}
    (hLCD : IsGaloisLCD (RingEquiv.refl F) V) {v : Fin n → F} (hv : v ∈ V) (hvv : v ⬝ᵥ v ≠ 0) :
    IsGaloisLCD (RingEquiv.refl F) (V ⊓ (RingEquiv.refl F).galoisDual (Submodule.span F {v})) ∧
      Module.finrank F ↥(V ⊓ (RingEquiv.refl F).galoisDual (Submodule.span F {v})) + 1 =
        Module.finrank F V := by
  set σ := RingEquiv.refl F
  set L : LinearCode F (Fin n) := Submodule.span F {v}
  set V' : LinearCode F (Fin n) := V ⊓ σ.galoisDual L
  have hproj : ∀ y ∈ V, y - ((y ⬝ᵥ v) * (v ⬝ᵥ v)⁻¹) • v ∈ V' := fun y hy ↦ by
    refine ⟨V.sub_mem hy (V.smul_mem _ hv), mem_refl_galoisDual_span_singleton.mpr ?_⟩
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm v y]
    have hinv : (v ⬝ᵥ v)⁻¹ * (v ⬝ᵥ v) = 1 := inv_mul_cancel₀ hvv
    calc y ⬝ᵥ v - (y ⬝ᵥ v) * (v ⬝ᵥ v)⁻¹ * (v ⬝ᵥ v)
        = y ⬝ᵥ v - (y ⬝ᵥ v) * ((v ⬝ᵥ v)⁻¹ * (v ⬝ᵥ v)) := by ring
      _ = 0 := by rw [hinv, mul_one, sub_self]
  have hLCD' : IsGaloisLCD σ V' := by
    rw [isGaloisLCD_iff_galoisHull_eq_bot, eq_bot_iff]
    intro x hx
    rw [mem_galoisHull] at hx
    rcases hx with ⟨⟨hxV, hxL⟩, hxV'⟩
    rw [Submodule.mem_bot]
    have hxdual : x ∈ σ.galoisDual V := by
      rw [mem_refl_galoisDual_iff]
      intro y hy
      have h1 : (y - ((y ⬝ᵥ v) * (v ⬝ᵥ v)⁻¹) • v) ⬝ᵥ x = 0 :=
        mem_refl_galoisDual_iff.mp hxV' _ (hproj y hy)
      have h2 : v ⬝ᵥ x = 0 := mem_refl_galoisDual_span_singleton.mp hxL
      rw [sub_dotProduct, smul_dotProduct, h2, smul_zero, sub_zero] at h1
      exact h1
    exact (Submodule.mem_bot F).mp (((isGaloisLCD_def σ V).mp hLCD).le_bot ⟨hxV, hxdual⟩)
  have hsup : L ⊔ V' = V := by
    refine le_antisymm (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
      inf_le_left) ?_
    intro y hy
    have hdecomp : y = ((y ⬝ᵥ v) * (v ⬝ᵥ v)⁻¹) • v + (y - ((y ⬝ᵥ v) * (v ⬝ᵥ v)⁻¹) • v) := by
      abel
    rw [hdecomp]
    exact Submodule.add_mem_sup (Submodule.smul_mem L _ (Submodule.subset_span rfl)) (hproj y hy)
  have hinf : L ⊓ V' = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxL, _, hxdual⟩
    rw [Submodule.mem_bot]
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxL
    have h0 : v ⬝ᵥ (a • v) = 0 := mem_refl_galoisDual_span_singleton.mp hxdual
    rw [dotProduct_smul, smul_eq_mul] at h0
    have ha : a = 0 := (mul_eq_zero.mp h0).resolve_right hvv
    simp [ha]
  have hv0 : v ≠ 0 := fun h0 ↦ hvv (by simp [h0])
  have hfinL : Module.finrank F L = 1 := finrank_span_singleton hv0
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq L V'
  rw [hsup, hinf, finrank_bot, add_zero, hfinL, add_comm] at hsum
  exact ⟨hLCD', hsum.symm⟩

/-- Cardinality of a nonempty fiber of a linear functional `φ : W →ₗ[F] F` on a finite vector space:
if `φ ≠ 0`, every fiber `{w : W // φ w = c}` has cardinality `|F|^(finrank W - 1)`. -/
private lemma card_linearForm_fiber [Fintype F] {W : Type*} [AddCommGroup W] [Module F W]
    [Finite W] (φ : W →ₗ[F] F) (hφ : ∃ u : W, φ u ≠ 0) (c : F) :
    Nat.card {w : W // φ w = c} = Fintype.card F ^ (Module.finrank F W - 1) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨u, hu⟩ := hφ
  set w0 : W := (c * (φ u)⁻¹) • u
  have hw0 : φ w0 = c := by
    simp [w0, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hu]
  have hsurj : Function.Surjective φ := fun y ↦
    ⟨(y * (φ u)⁻¹) • u, by simp [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hu]⟩
  have hker_dim : Module.finrank F (LinearMap.ker φ) = Module.finrank F W - 1 := by
    have hr := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hr
    omega
  let e : LinearMap.ker φ ≃ {w : W // φ w = c} :=
    { toFun := fun ⟨k, hk⟩ ↦ ⟨k + w0, by rw [map_add, LinearMap.mem_ker.mp hk, zero_add, hw0]⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨w - w0, by rw [LinearMap.mem_ker, map_sub, hw, hw0, sub_self]⟩
      left_inv := fun ⟨k, _⟩ ↦ Subtype.ext (add_sub_cancel_right k w0)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (sub_add_cancel w w0) }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F),
    hker_dim]

end SharedHelpers

/-! ### 3. Binary Euclidean LCD codes (`𝔽_2`) -/

section BinaryMassFormula

private abbrev σ₂ : ZMod 2 ≃+* ZMod 2 := RingEquiv.refl (ZMod 2)

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

private lemma dotProduct_self_add_zmod2 {n : ℕ} (x y : Fin n → ZMod 2) :
    (x + y) ⬝ᵥ (x + y) = x ⬝ᵥ x + y ⬝ᵥ y := by
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm y x]
  calc x ⬝ᵥ x + x ⬝ᵥ y + (x ⬝ᵥ y + y ⬝ᵥ y)
      = x ⬝ᵥ x + (x ⬝ᵥ y + x ⬝ᵥ y) + y ⬝ᵥ y := by ring
    _ = x ⬝ᵥ x + y ⬝ᵥ y := by rw [zmod2_add_self, add_zero]

private lemma dotProduct_self_eq_dotProduct_ones {n : ℕ} (x : Fin n → ZMod 2) :
    x ⬝ᵥ x = x ⬝ᵥ (fun _ ↦ 1) := by
  simp only [dotProduct, mul_one]
  exact Finset.sum_congr rfl fun i _ ↦ zmod2_mul_self (x i)

/-- A binary code is Type II (even/alternating) if every codeword satisfies `v · v = 0`. -/
private def IsTypeII {n : ℕ} (V : LinearCode (ZMod 2) (Fin n)) : Prop :=
  ∀ v ∈ V, v ⬝ᵥ v = 0

/-- A binary code is Type I (odd / non-alternating) if it contains an odd-weight codeword. -/
private def IsTypeI {n : ℕ} (V : LinearCode (ZMod 2) (Fin n)) : Prop :=
  ∃ v ∈ V, v ⬝ᵥ v = 1

private lemma not_isTypeII_iff_isTypeI {n : ℕ} (V : LinearCode (ZMod 2) (Fin n)) :
    ¬ IsTypeII V ↔ IsTypeI V := by
  unfold IsTypeII IsTypeI
  push Not
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rcases zmod2_eq_zero_or_one (v ⬝ᵥ v) with h | h <;> simp [h]

/-! #### 3a. Symplectic (Type II) binary subspaces with arbitrary radical -/

/-- Orthogonal complement of a hyperbolic pair `(u, w)` (`u · w = 1`) in a Type II binary
subspace `V` preserves Type II, preserves the radical `galoisHull σ₂ V`, and drops dimension
by `2`. -/
private lemma orthCompl_hyperbolic_zmod2 {n : ℕ} {V : LinearCode (ZMod 2) (Fin n)}
    (hII : IsTypeII V) {u w : Fin n → ZMod 2} (hu : u ∈ V) (hw : w ∈ V) (huw : u ⬝ᵥ w = 1) :
    galoisHull σ₂ (V ⊓ σ₂.galoisDual (Submodule.span (ZMod 2) {u, w})) = galoisHull σ₂ V ∧
      IsTypeII (V ⊓ σ₂.galoisDual (Submodule.span (ZMod 2) {u, w})) ∧
      Module.finrank (ZMod 2) ↥(V ⊓ σ₂.galoisDual (Submodule.span (ZMod 2) {u, w})) + 2 =
        Module.finrank (ZMod 2) V := by
  classical
  set H : LinearCode (ZMod 2) (Fin n) := Submodule.span (ZMod 2) {u, w}
  set V' : LinearCode (ZMod 2) (Fin n) := V ⊓ σ₂.galoisDual H
  have huu : u ⬝ᵥ u = 0 := hII u hu
  have hww : w ⬝ᵥ w = 0 := hII w hw
  have hwu : w ⬝ᵥ u = 1 := by rw [dotProduct_comm, huw]
  have hmemH : ∀ y : Fin n → ZMod 2, y ∈ σ₂.galoisDual H ↔ u ⬝ᵥ y = 0 ∧ w ⬝ᵥ y = 0 := fun y ↦ by
    rw [mem_refl_galoisDual_iff]
    constructor
    · intro h
      exact ⟨h u (Submodule.subset_span (by simp)), h w (Submodule.subset_span (by simp))⟩
    · rintro ⟨h1, h2⟩ x hx
      rw [Submodule.mem_span_pair] at hx
      rcases hx with ⟨a, b, rfl⟩
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, h1, h2]
      simp
  have hproj : ∀ y ∈ V, y + (y ⬝ᵥ w) • u + (y ⬝ᵥ u) • w ∈ V' := fun y hy ↦ by
    refine ⟨V.add_mem (V.add_mem hy (V.smul_mem _ hu)) (V.smul_mem _ hw), (hmemH _).mpr ⟨?_, ?_⟩⟩
    · rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, huu, mul_zero, add_zero, huw, mul_one, dotProduct_comm u y, zmod2_add_self]
    · rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, hwu, mul_one, hww, mul_zero, add_zero, dotProduct_comm w y, zmod2_add_self]
  have hrad : galoisHull σ₂ V' = galoisHull σ₂ V := by
    ext x
    simp only [mem_galoisHull]
    constructor
    · rintro ⟨⟨hxV, hxH⟩, hxV'⟩
      obtain ⟨hux, hwx⟩ := (hmemH x).mp hxH
      refine ⟨hxV, mem_refl_galoisDual_iff.mpr fun y hy ↦ ?_⟩
      have h1 : (y + (y ⬝ᵥ w) • u + (y ⬝ᵥ u) • w) ⬝ᵥ x = 0 :=
        mem_refl_galoisDual_iff.mp hxV' _ (hproj y hy)
      rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, hux, hwx] at h1
      simpa using h1
    · rintro ⟨hxV, hxdual⟩
      refine ⟨⟨hxV, (hmemH x).mpr
        ⟨mem_refl_galoisDual_iff.mp hxdual u hu, mem_refl_galoisDual_iff.mp hxdual w hw⟩⟩,
        mem_refl_galoisDual_iff.mpr fun y hy ↦ mem_refl_galoisDual_iff.mp hxdual y hy.1⟩
  have hII' : IsTypeII V' := fun v hv ↦ hII v hv.1
  have hHle : H ≤ V :=
    Submodule.span_le.mpr (by intro x hx; rcases hx with rfl | rfl <;> assumption)
  have hsup : H ⊔ V' = V := by
    refine le_antisymm (sup_le hHle inf_le_left) ?_
    intro y hy
    have hdecomp : y = ((y ⬝ᵥ w) • u + (y ⬝ᵥ u) • w) + (y + (y ⬝ᵥ w) • u + (y ⬝ᵥ u) • w) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : (y ⬝ᵥ w) * u i + (y ⬝ᵥ w) * u i = 0 := zmod2_add_self _
      have h2 : (y ⬝ᵥ u) * w i + (y ⬝ᵥ u) * w i = 0 := zmod2_add_self _
      calc y i = y i + 0 + 0 := by ring
        _ = y i + ((y ⬝ᵥ w) * u i + (y ⬝ᵥ w) * u i) + ((y ⬝ᵥ u) * w i + (y ⬝ᵥ u) * w i) := by
          rw [h1, h2]
        _ = (y ⬝ᵥ w) * u i + (y ⬝ᵥ u) * w i + (y i + (y ⬝ᵥ w) * u i + (y ⬝ᵥ u) * w i) := by ring
    rw [hdecomp]
    exact Submodule.add_mem_sup
      (H.add_mem (H.smul_mem _ (Submodule.subset_span (by simp)))
        (H.smul_mem _ (Submodule.subset_span (by simp))))
      (hproj y hy)
  have hinf : H ⊓ V' = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxH, _, hxdual⟩
    rw [Submodule.mem_bot]
    change x ∈ Submodule.span (ZMod 2) {u, w} at hxH
    rw [Submodule.mem_span_pair] at hxH
    rcases hxH with ⟨a, b, rfl⟩
    obtain ⟨h1, h2⟩ := (hmemH _).mp hxdual
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, huu, huw,
      mul_zero, zero_add, mul_one] at h1
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hwu, hww,
      mul_one, mul_zero, add_zero] at h2
    simp [h1, h2]
  have hfinH : Module.finrank (ZMod 2) H = 2 := by
    have hcardH : Fintype.card H = 4 := by
      let eH : (ZMod 2 × ZMod 2) ≃ H :=
        { toFun := fun ⟨a, b⟩ ↦ ⟨a • u + b • w,
            H.add_mem (H.smul_mem _ (Submodule.subset_span (by simp)))
              (H.smul_mem _ (Submodule.subset_span (by simp)))⟩
          invFun := fun ⟨x, _⟩ ↦ (x ⬝ᵥ w, x ⬝ᵥ u)
          left_inv := fun ⟨a, b⟩ ↦ by
            apply Prod.ext
            · simp [add_dotProduct, smul_dotProduct, huw, hww]
            · simp [add_dotProduct, smul_dotProduct, huu, hwu]
          right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
            change x ∈ Submodule.span (ZMod 2) {u, w} at hx
            rw [Submodule.mem_span_pair] at hx
            rcases hx with ⟨a, b, rfl⟩
            change ((a • u + b • w) ⬝ᵥ w) • u + ((a • u + b • w) ⬝ᵥ u) • w = a • u + b • w
            have h1 : (a • u + b • w) ⬝ᵥ w = a := by
              simp [add_dotProduct, smul_dotProduct, huw, hww]
            have h2 : (a • u + b • w) ⬝ᵥ u = b := by
              simp [add_dotProduct, smul_dotProduct, huu, hwu]
            rw [h1, h2] }
      rw [← Fintype.card_congr eH]
      decide
    have hpow := Module.card_eq_pow_finrank (K := ZMod 2) (V := H)
    rw [hcardH, ZMod.card] at hpow
    have : 2 ^ 2 = 2 ^ Module.finrank (ZMod 2) H := by norm_num; exact hpow
    exact (Nat.pow_right_injective (by norm_num : 1 < 2) this).symm
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq H V'
  rw [hsup, hinf, finrank_bot, add_zero, hfinH, add_comm] at hsum
  exact ⟨hrad, hII', hsum.symm⟩

private lemma exists_hyperbolic_pair_of_isTypeII {n : ℕ} {V : LinearCode (ZMod 2) (Fin n)}
    (hLCD : IsGaloisLCD σ₂ V) (hne : V ≠ ⊥) :
    ∃ u ∈ V, ∃ w ∈ V, u ⬝ᵥ w = 1 := by
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hnotdual : u ∉ σ₂.galoisDual V := fun hmem ↦
    hu0 ((Submodule.mem_bot (ZMod 2)).mp (((isGaloisLCD_def σ₂ V).mp hLCD).le_bot ⟨hu, hmem⟩))
  rw [mem_refl_galoisDual_iff] at hnotdual
  push Not at hnotdual
  obtain ⟨w, hw, hwu⟩ := hnotdual
  refine ⟨u, hu, w, hw, ?_⟩
  rw [dotProduct_comm]
  exact (zmod2_eq_zero_or_one (w ⬝ᵥ u)).resolve_left hwu

/-- Every Type II binary LCD subspace has even dimension. -/
private lemma even_finrank_of_isTypeII {n : ℕ} :
    ∀ m : ℕ, ∀ V : LinearCode (ZMod 2) (Fin n),
      IsGaloisLCD σ₂ V → IsTypeII V → Module.finrank (ZMod 2) V = m → m % 2 = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V hLCD hII hdim
    rcases m with _ | _ | m
    · rfl
    · have hne : V ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hdim; omega
      obtain ⟨u, hu, w, hw, huw⟩ := exists_hyperbolic_pair_of_isTypeII hLCD hne
      obtain ⟨_, _, hdim'⟩ := orthCompl_hyperbolic_zmod2 hII hu hw huw
      omega
    · have hne : V ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hdim; omega
      obtain ⟨u, hu, w, hw, huw⟩ := exists_hyperbolic_pair_of_isTypeII hLCD hne
      obtain ⟨hrad', hII', hdim'⟩ := orthCompl_hyperbolic_zmod2 hII hu hw huw
      have hLCD' : IsGaloisLCD σ₂ (V ⊓ σ₂.galoisDual (Submodule.span (ZMod 2) {u, w})) := by
        rw [isGaloisLCD_iff_galoisHull_eq_bot, hrad', ← isGaloisLCD_iff_galoisHull_eq_bot]
        exact hLCD
      have hm := ih m (by omega) _ hLCD' hII' (by omega)
      omega

/-- Ordered symplectic `r`-frames `(u_0, w_0, ..., u_{r-1}, w_{r-1})` in a binary subspace `V`. -/
private abbrev SympFrame {n : ℕ} (V : LinearCode (ZMod 2) (Fin n)) (r : ℕ) : Type _ :=
  {f : Fin r → V × V //
    (∀ i j, (f i).1.1 ⬝ᵥ (f j).1.1 = 0) ∧
    (∀ i j, (f i).2.1 ⬝ᵥ (f j).2.1 = 0) ∧
    (∀ i j, (f i).1.1 ⬝ᵥ (f j).2.1 = if i = j then 1 else 0)}

/-- Number of symplectic `r`-frames in a Type II binary subspace `V` of dimension `2 * M + d`
whose radical `galoisHull σ₂ V` has dimension `d`:
`∏_{j=0}^{r-1} (2^d * (4^(M - j) - 1)) * 2^(2 * (M - j) + d - 1)`. -/
private lemma card_sympFrame {n : ℕ} :
    ∀ r M d : ℕ, r ≤ M → ∀ V : LinearCode (ZMod 2) (Fin n),
      IsTypeII V → Module.finrank (ZMod 2) V = 2 * M + d →
      Module.finrank (ZMod 2) (galoisHull σ₂ V) = d →
      Nat.card (SympFrame V r) =
        ∏ j ∈ Finset.range r, 2 ^ d * (4 ^ (M - j) - 1) * 2 ^ (2 * (M - j) + d - 1) := by
  intro r
  induction r with
  | zero =>
    intro M d _ V _ _ _
    let _ : Unique (SympFrame V 0) :=
      { default := ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
        uniq := fun ⟨f, _⟩ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i) }
    simp
  | succ r ih =>
    intro M d hrM V hII hdim hrad
    classical
    let P := {p : V × V // p.1.1 ⬝ᵥ p.2.1 = 1}
    let V' (p : P) : LinearCode (ZMod 2) (Fin n) :=
      V ⊓ σ₂.galoisDual (Submodule.span (ZMod 2) {p.1.1.1, p.1.2.1})
    let e : SympFrame V (r + 1) ≃ Σ p : P, SympFrame (V' p) r :=
      { toFun := fun ⟨f, h11, h22, h12⟩ ↦
          ⟨⟨f 0, by simpa using h12 0 0⟩,
            ⟨fun i ↦
              (⟨(f i.succ).1.1, (f i.succ).1.2, (mem_refl_galoisDual_iff.mpr fun x hx ↦ by
                rw [Submodule.mem_span_pair] at hx
                rcases hx with ⟨a, b, rfl⟩
                have ha : (f 0).1.1 ⬝ᵥ (f i.succ).1.1 = 0 := h11 0 i.succ
                have hb : (f 0).2.1 ⬝ᵥ (f i.succ).1.1 = 0 := by
                  rw [dotProduct_comm]; simpa [Fin.succ_ne_zero] using h12 i.succ 0
                rw [add_dotProduct, smul_dotProduct, smul_dotProduct, ha, hb]; simp)⟩,
               ⟨(f i.succ).2.1, (f i.succ).2.2, (mem_refl_galoisDual_iff.mpr fun x hx ↦ by
                rw [Submodule.mem_span_pair] at hx
                rcases hx with ⟨a, b, rfl⟩
                have hne : (0 : Fin (r + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
                have ha : (f 0).1.1 ⬝ᵥ (f i.succ).2.1 = 0 := by simpa [hne] using h12 0 i.succ
                have hb : (f 0).2.1 ⬝ᵥ (f i.succ).2.1 = 0 := h22 0 i.succ
                rw [add_dotProduct, smul_dotProduct, smul_dotProduct, ha, hb]; simp)⟩),
              fun i j ↦ h11 i.succ j.succ, fun i j ↦ h22 i.succ j.succ,
              fun i j ↦ by simpa [Fin.succ_inj] using h12 i.succ j.succ⟩⟩
        invFun := fun ⟨⟨⟨u, w⟩, huw⟩, ⟨g, g11, g22, g12⟩⟩ ↦
          ⟨Fin.cons (u, w) (fun i ↦ (⟨(g i).1.1, (g i).1.2.1⟩, ⟨(g i).2.1, (g i).2.2.1⟩)),
            fun i j ↦ by
              refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
              · exact hII u.1 u.2
              · exact mem_refl_galoisDual_iff.mp (g j').1.2.2 u.1 (Submodule.subset_span (by simp))
              · rw [dotProduct_comm]
                exact mem_refl_galoisDual_iff.mp (g i').1.2.2 u.1 (Submodule.subset_span (by simp))
              · exact g11 i' j',
            fun i j ↦ by
              refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
              · exact hII w.1 w.2
              · exact mem_refl_galoisDual_iff.mp (g j').2.2.2 w.1 (Submodule.subset_span (by simp))
              · rw [dotProduct_comm]
                exact mem_refl_galoisDual_iff.mp (g i').2.2.2 w.1 (Submodule.subset_span (by simp))
              · exact g22 i' j',
            fun i j ↦ by
              refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
              · simpa using huw
              · have hne : (0 : Fin (r + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
                simpa [hne] using
                  mem_refl_galoisDual_iff.mp (g j').2.2.2 u.1 (Submodule.subset_span (by simp))
              · rw [dotProduct_comm]
                simpa [Fin.succ_ne_zero] using
                  mem_refl_galoisDual_iff.mp (g i').1.2.2 w.1 (Submodule.subset_span (by simp))
              · simpa [Fin.succ_inj] using g12 i' j'⟩
        left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
        right_inv := fun ⟨⟨⟨u, w⟩, _⟩, ⟨g, _⟩⟩ ↦ by
          refine Sigma.ext rfl (heq_of_eq ?_)
          exact Subtype.ext (funext fun i ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)) }
    have hcardP : Nat.card P = 2 ^ d * (4 ^ M - 1) * 2 ^ (2 * M + d - 1) := by
      let NonRad := {u : V // u.1 ∉ galoisHull σ₂ V}
      let eP : P ≃ Σ u : NonRad, {w : V // u.1.1 ⬝ᵥ w.1 = 1} :=
        { toFun := fun ⟨⟨u, w⟩, huw⟩ ↦
            ⟨⟨u, fun hmem ↦ by
              have h0 : w.1 ⬝ᵥ u.1 = 0 := mem_refl_galoisDual_iff.mp hmem.2 w.1 w.2
              rw [dotProduct_comm] at h0
              exact one_ne_zero (huw.symm.trans h0)⟩, ⟨w, huw⟩⟩
          invFun := fun ⟨⟨u, _⟩, ⟨w, huw⟩⟩ ↦ ⟨⟨u, w⟩, huw⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
      have hcard_nr : Nat.card NonRad = 2 ^ d * (4 ^ M - 1) := by
        have hrad_sub : Fintype.card {u : V // u.1 ∈ galoisHull σ₂ V} = 2 ^ d := by
          let eR : galoisHull σ₂ V ≃ {u : V // u.1 ∈ galoisHull σ₂ V} :=
            { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, hx.1⟩, hx⟩
              invFun := fun ⟨u, hu⟩ ↦ ⟨u.1, hu⟩
              left_inv := fun ⟨_, _⟩ ↦ rfl
              right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
          rw [← Fintype.card_congr eR, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hrad]
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
          Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hdim, hrad_sub,
          Nat.mul_sub_left_distrib, mul_one, pow_add, mul_comm (2 ^ (2 * M)), pow_mul]
        norm_num
      have hfiber_w : ∀ u : NonRad,
          Nat.card {w : V // u.1.1 ⬝ᵥ w.1 = 1} = 2 ^ (2 * M + d - 1) := fun ⟨u, hu⟩ ↦ by
        let φ : V →ₗ[ZMod 2] ZMod 2 :=
          { toFun := fun w ↦ u.1 ⬝ᵥ w.1
            map_add' := fun x y ↦ dotProduct_add u.1 x.1 y.1
            map_smul' := fun a x ↦ by simp [dotProduct_smul] }
        have hφ : ∃ w : V, φ w ≠ 0 := by
          by_contra h0
          push Not at h0
          exact hu ⟨u.2, mem_refl_galoisDual_iff.mpr fun x hx ↦ by
            rw [dotProduct_comm]; exact h0 ⟨x, hx⟩⟩
        simpa [φ, ZMod.card, hdim] using card_linearForm_fiber φ hφ 1
      calc Nat.card P
          = Nat.card (Σ u : NonRad, {w : V // u.1.1 ⬝ᵥ w.1 = 1}) := Nat.card_congr eP
        _ = ∑ u : NonRad, Nat.card {w : V // u.1.1 ⬝ᵥ w.1 = 1} := by
            simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
        _ = ∑ _u : NonRad, 2 ^ (2 * M + d - 1) := Finset.sum_congr rfl fun u _ ↦ hfiber_w u
        _ = 2 ^ d * (4 ^ M - 1) * 2 ^ (2 * M + d - 1) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
              hcard_nr]
    have hfiber : ∀ p : P, Nat.card (SympFrame (V' p) r) =
        ∏ j ∈ Finset.range r,
          2 ^ d * (4 ^ (M - 1 - j) - 1) * 2 ^ (2 * (M - 1 - j) + d - 1) := by
      rintro ⟨⟨u, w⟩, huw⟩
      obtain ⟨hrad', hII', hdim'⟩ := orthCompl_hyperbolic_zmod2 hII u.2 w.2 huw
      have hdim'' : Module.finrank (ZMod 2) (V' ⟨⟨u, w⟩, huw⟩) = 2 * (M - 1) + d := by
        change Module.finrank (ZMod 2) ↥(V ⊓ σ₂.galoisDual (Submodule.span (ZMod 2) {u.1, w.1})) =
          2 * (M - 1) + d
        omega
      have hrad'' : Module.finrank (ZMod 2) (galoisHull σ₂ (V' ⟨⟨u, w⟩, huw⟩)) = d := by
        change Module.finrank (ZMod 2) (galoisHull σ₂ (V ⊓ σ₂.galoisDual _)) = d
        rw [hrad', hrad]
      exact ih (M - 1) d (by omega) (V' ⟨⟨u, w⟩, huw⟩) hII' hdim'' hrad''
    calc Nat.card (SympFrame V (r + 1))
        = Nat.card (Σ p : P, SympFrame (V' p) r) := Nat.card_congr e
      _ = ∑ p : P, Nat.card (SympFrame (V' p) r) := by
          simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
      _ = ∑ _p : P, ∏ j ∈ Finset.range r,
            2 ^ d * (4 ^ (M - 1 - j) - 1) * 2 ^ (2 * (M - 1 - j) + d - 1) :=
          Finset.sum_congr rfl fun p _ ↦ hfiber p
      _ = Nat.card P * ∏ j ∈ Finset.range r,
            2 ^ d * (4 ^ (M - 1 - j) - 1) * 2 ^ (2 * (M - 1 - j) + d - 1) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
      _ = ∏ j ∈ Finset.range (r + 1),
            2 ^ d * (4 ^ (M - j) - 1) * 2 ^ (2 * (M - j) + d - 1) := by
          rw [hcardP, Finset.prod_range_succ', Nat.sub_zero, mul_comm]
          congr 1
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          have hsub : M - (j + 1) = M - 1 - j := by omega
          rw [hsub]

private lemma sigma_sympFrame_ext {n r : ℕ} {W : LinearCode (ZMod 2) (Fin n)}
    {D₁ D₂ : {D : LinearCode (ZMod 2) (Fin n) //
      D ≤ W ∧ IsGaloisLCD σ₂ D ∧ Module.finrank (ZMod 2) D = 2 * r}}
    {x : SympFrame D₁.1 r} {y : SympFrame D₂.1 r}
    (hD : D₁ = D₂) (hxy : ∀ i, (x.1 i).1.1 = (y.1 i).1.1 ∧ (x.1 i).2.1 = (y.1 i).2.1) :
    (⟨D₁, x⟩ : Σ D : {D : LinearCode (ZMod 2) (Fin n) //
      D ≤ W ∧ IsGaloisLCD σ₂ D ∧ Module.finrank (ZMod 2) D = 2 * r}, SympFrame D.1 r) =
      ⟨D₂, y⟩ := by
  subst hD
  congr 1
  exact Subtype.ext (funext fun i ↦ Prod.ext (Subtype.ext (hxy i).1) (Subtype.ext (hxy i).2))

/-- Number of `2r`-dimensional LCD subspaces inside a Type II binary space `W` of dimension
`2 * M + d` with `d`-dimensional radical: `2^(2 * r * (M - r + d)) * qBinom 4 M r`. -/
private lemma card_subspaces_in_typeII {n M d r : ℕ} (hr : r ≤ M)
    {W : LinearCode (ZMod 2) (Fin n)} (hII : IsTypeII W)
    (hdim : Module.finrank (ZMod 2) W = 2 * M + d)
    (hrad : Module.finrank (ZMod 2) (galoisHull σ₂ W) = d) :
    Nat.card {D : LinearCode (ZMod 2) (Fin n) //
        D ≤ W ∧ IsGaloisLCD σ₂ D ∧ Module.finrank (ZMod 2) D = 2 * r} =
      2 ^ (2 * r * (M - r + d)) * qBinom 4 M r := by
  classical
  let SubT := {D : LinearCode (ZMod 2) (Fin n) //
    D ≤ W ∧ IsGaloisLCD σ₂ D ∧ Module.finrank (ZMod 2) D = 2 * r}
  let spanLin (f : SympFrame W r) :
      ((Fin r → ZMod 2) × (Fin r → ZMod 2)) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun p ↦ ∑ i : Fin r, (p.1 i • (f.1 i).1.1 + p.2 i • (f.1 i).2.1)
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by abel
      map_smul' := fun a p ↦ by
        change ∑ i : Fin r, ((a * p.1 i) • (f.1 i).1.1 + (a * p.2 i) • (f.1 i).2.1) =
          a • ∑ i : Fin r, (p.1 i • (f.1 i).1.1 + p.2 i • (f.1 i).2.1)
        simp only [Finset.smul_sum, smul_add, mul_smul] }
  let spanOf (f : SympFrame W r) : LinearCode (ZMod 2) (Fin n) := LinearMap.range (spanLin f)
  have hspan_prop : ∀ f : SympFrame W r,
      spanOf f ≤ W ∧ IsGaloisLCD σ₂ (spanOf f) ∧ Module.finrank (ZMod 2) (spanOf f) = 2 * r := by
    intro ⟨f, h11, h22, h12⟩
    have hdot_u : ∀ (a b : Fin r → ZMod 2) (j : Fin r),
        (∑ i : Fin r, (a i • (f i).1.1 + b i • (f i).2.1)) ⬝ᵥ (f j).1.1 = b j := fun a b j ↦ by
      rw [sum_dotProduct]
      calc ∑ i : Fin r, (a i • (f i).1.1 + b i • (f i).2.1) ⬝ᵥ (f j).1.1
          = ∑ i : Fin r, if i = j then b i else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
              h11 i j, mul_zero, zero_add, dotProduct_comm, h12 j i]
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij, Ne.symm hij]
        _ = b j := by simp
    have hdot_w : ∀ (a b : Fin r → ZMod 2) (j : Fin r),
        (∑ i : Fin r, (a i • (f i).1.1 + b i • (f i).2.1)) ⬝ᵥ (f j).2.1 = a j := fun a b j ↦ by
      rw [sum_dotProduct]
      calc ∑ i : Fin r, (a i • (f i).1.1 + b i • (f i).2.1) ⬝ᵥ (f j).2.1
          = ∑ i : Fin r, if i = j then a i else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
              h22 i j, mul_zero, add_zero, h12 i j]
            by_cases hij : i = j <;> simp [hij]
        _ = a j := by simp
    have hmem_u : ∀ j : Fin r, (f j).1.1 ∈ spanOf ⟨f, h11, h22, h12⟩ := fun j ↦
      ⟨(Pi.single j 1, 0), by simp [spanLin, Pi.single_apply]⟩
    have hmem_w : ∀ j : Fin r, (f j).2.1 ∈ spanOf ⟨f, h11, h22, h12⟩ := fun j ↦
      ⟨(0, Pi.single j 1), by simp [spanLin, Pi.single_apply]⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro x ⟨⟨a, b⟩, rfl⟩
      change ∑ i : Fin r, (a i • (f i).1.1 + b i • (f i).2.1) ∈ W
      exact W.sum_mem fun i _ ↦ W.add_mem (W.smul_mem _ (f i).1.2) (W.smul_mem _ (f i).2.2)
    · rw [isGaloisLCD_iff_galoisHull_eq_bot, eq_bot_iff]
      intro x hx
      rw [mem_galoisHull] at hx
      rcases hx with ⟨⟨⟨a, b⟩, rfl⟩, hxdual⟩
      rw [Submodule.mem_bot]
      have ha : ∀ j, a j = 0 := fun j ↦ by
        have h := mem_refl_galoisDual_iff.mp hxdual _ (hmem_w j)
        rw [dotProduct_comm] at h
        exact (hdot_w a b j).symm.trans h
      have hb : ∀ j, b j = 0 := fun j ↦ by
        have h := mem_refl_galoisDual_iff.mp hxdual _ (hmem_u j)
        rw [dotProduct_comm] at h
        exact (hdot_u a b j).symm.trans h
      simp [spanLin, ha, hb]
    · have hinj : Function.Injective (spanLin ⟨f, h11, h22, h12⟩) := by
        intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
        have heq0 : ∑ i : Fin r, ((a₁ - a₂) i • (f i).1.1 + (b₁ - b₂) i • (f i).2.1) = 0 := by
          have hsub : spanLin ⟨f, h11, h22, h12⟩ (a₁ - a₂, b₁ - b₂) = 0 := by
            change spanLin ⟨f, h11, h22, h12⟩ ((a₁, b₁) - (a₂, b₂)) = 0
            rw [map_sub, h, sub_self]
          exact hsub
        have ha : a₁ = a₂ := funext fun j ↦ sub_eq_zero.mp <| by
          have := hdot_w (a₁ - a₂) (b₁ - b₂) j
          rw [heq0, zero_dotProduct] at this; exact this.symm
        have hb : b₁ = b₂ := funext fun j ↦ sub_eq_zero.mp <| by
          have := hdot_u (a₁ - a₂) (b₁ - b₂) j
          rw [heq0, zero_dotProduct] at this; exact this.symm
        exact Prod.ext ha hb
      rw [show spanOf ⟨f, h11, h22, h12⟩ = LinearMap.range (spanLin ⟨f, h11, h22, h12⟩) from rfl,
        LinearMap.finrank_range_of_inj hinj, Module.finrank_prod,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin, two_mul]
  let e : SympFrame W r ≃ Σ D : SubT, SympFrame D.1 r :=
    { toFun := fun f ↦
        ⟨⟨spanOf f, hspan_prop f⟩,
          ⟨fun i ↦ (⟨(f.1 i).1.1, ⟨(Pi.single i 1, 0), by simp [spanLin, Pi.single_apply]⟩⟩,
                    ⟨(f.1 i).2.1, ⟨(0, Pi.single i 1), by simp [spanLin, Pi.single_apply]⟩⟩),
            f.2.1, f.2.2.1, f.2.2.2⟩⟩
      invFun := fun ⟨D, g⟩ ↦
        ⟨fun i ↦ (⟨(g.1 i).1.1, D.2.1 (g.1 i).1.2⟩, ⟨(g.1 i).2.1, D.2.1 (g.1 i).2.2⟩),
          g.2.1, g.2.2.1, g.2.2.2⟩
      left_inv := fun ⟨f, _⟩ ↦
        Subtype.ext (funext fun i ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))
      right_inv := fun ⟨⟨D, hDW, hDLCD, hDdim⟩, ⟨g, g11, g22, g12⟩⟩ ↦ by
        let f' : SympFrame W r :=
          ⟨fun i ↦ (⟨(g i).1.1, hDW (g i).1.2⟩, ⟨(g i).2.1, hDW (g i).2.2⟩), g11, g22, g12⟩
        have hle : spanOf f' ≤ D := by
          rintro x ⟨⟨a, b⟩, rfl⟩
          change ∑ i : Fin r, (a i • (g i).1.1 + b i • (g i).2.1) ∈ D
          exact D.sum_mem fun i _ ↦ D.add_mem (D.smul_mem _ (g i).1.2) (D.smul_mem _ (g i).2.2)
        have heqD : spanOf f' = D :=
          Submodule.eq_of_le_of_finrank_eq hle ((hspan_prop f').2.2.trans hDdim.symm)
        exact sigma_sympFrame_ext (Subtype.ext heqD) (fun _ ↦ ⟨rfl, rfl⟩) }
  have hdouble :
      ∏ j ∈ Finset.range r, 2 ^ d * (4 ^ (M - j) - 1) * 2 ^ (2 * (M - j) + d - 1) =
        Nat.card SubT * ∏ j ∈ Finset.range r, (4 ^ (r - j) - 1) * 2 ^ (2 * (r - j) - 1) := by
    calc ∏ j ∈ Finset.range r, 2 ^ d * (4 ^ (M - j) - 1) * 2 ^ (2 * (M - j) + d - 1)
        = Nat.card (SympFrame W r) := (card_sympFrame r M d hr W hII hdim hrad).symm
      _ = Nat.card (Σ D : SubT, SympFrame D.1 r) := Nat.card_congr e
      _ = ∑ D : SubT, Nat.card (SympFrame D.1 r) := by
          simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
      _ = ∑ _D : SubT, ∏ j ∈ Finset.range r, (4 ^ (r - j) - 1) * 2 ^ (2 * (r - j) - 1) := by
          refine Finset.sum_congr rfl fun D _ ↦ ?_
          have hrad0 : Module.finrank (ZMod 2) (galoisHull σ₂ D.1) = 0 := by
            rw [isGaloisLCD_iff_galoisHull_eq_bot.mp D.2.2.1, finrank_bot]
          have h := card_sympFrame r r 0 le_rfl D.1 (fun v hv ↦ hII v (D.2.1 hv))
            (by omega) hrad0
          simpa using h
      _ = Nat.card SubT * ∏ j ∈ Finset.range r, (4 ^ (r - j) - 1) * 2 ^ (2 * (r - j) - 1) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  have hpow2 : ∏ j ∈ Finset.range r, (2 ^ d * 2 ^ (2 * (M - j) + d - 1)) =
      2 ^ (2 * r * (M - r + d)) * ∏ j ∈ Finset.range r, 2 ^ (2 * (r - j) - 1) := by
    have hconst : 2 ^ (2 * r * (M - r + d)) = ∏ _j ∈ Finset.range r, 2 ^ (2 * (M - r + d)) := by
      rw [Finset.prod_const, Finset.card_range, ← pow_mul]; congr 1; ring
    rw [hconst, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hlhs_split :
      ∏ j ∈ Finset.range r, 2 ^ d * (4 ^ (M - j) - 1) * 2 ^ (2 * (M - j) + d - 1) =
        (∏ j ∈ Finset.range r, (4 ^ (M - j) - 1)) *
          ∏ j ∈ Finset.range r, (2 ^ d * 2 ^ (2 * (M - j) + d - 1)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by ring
  rw [hlhs_split, hpow2, Finset.prod_mul_distrib] at hdouble
  set Den := (∏ j ∈ Finset.range r, (4 ^ (r - j) - 1)) *
    ∏ j ∈ Finset.range r, 2 ^ (2 * (r - j) - 1)
  have hDpos : 0 < Den := by
    refine Nat.mul_pos (Finset.prod_pos fun j hj ↦ ?_)
      (Finset.prod_pos fun _ _ ↦ pow_pos (by norm_num) _)
    rw [Finset.mem_range] at hj
    have : 4 ≤ 4 ^ (r - j) := by
      simpa using Nat.pow_le_pow_right (by norm_num : 0 < 4) (by omega : 1 ≤ r - j)
    omega
  have hmul : Nat.card SubT * Den = (2 ^ (2 * r * (M - r + d)) * qBinom 4 M r) * Den := by
    have hq := qBinom_mul_prod_pow_sub_one 4 M r hr
    calc Nat.card SubT * Den
        = (∏ j ∈ Finset.range r, (4 ^ (M - j) - 1)) *
            (2 ^ (2 * r * (M - r + d)) * ∏ j ∈ Finset.range r, 2 ^ (2 * (r - j) - 1)) :=
          hdouble.symm
      _ = (qBinom 4 M r * ∏ j ∈ Finset.range r, (4 ^ (r - j) - 1)) *
            (2 ^ (2 * r * (M - r + d)) * ∏ j ∈ Finset.range r, 2 ^ (2 * (r - j) - 1)) := by
          rw [hq]
      _ = (2 ^ (2 * r * (M - r + d)) * qBinom 4 M r) * Den := by dsimp only [Den]; ring
  exact Nat.eq_of_mul_eq_mul_right hDpos hmul

/-- Number of Type II binary LCD `[2M, 2r]` codes (`1 ≤ M`, `r ≤ M - 1`):
`2^(2r(M - r)) * qBinom 4 (M - 1) r`. -/
private lemma card_typeII_even {M r : ℕ} (hM : 1 ≤ M) (hr : r ≤ M - 1) :
    Nat.card {C : LCDCode σ₂ (2 * M) (2 * r) // IsTypeII C.1} =
      2 ^ (2 * r * (M - r)) * qBinom 4 (M - 1) r := by
  let ones : Fin (2 * M) → ZMod 2 := fun _ ↦ 1
  have hones_ne : ones ≠ 0 := fun h0 ↦ by
    have := congrFun h0 ⟨0, by omega⟩; simp [ones] at this
  have hones_self : ones ⬝ᵥ ones = 0 := by
    simp only [dotProduct, ones, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← ZMod.natCast_mod, (by omega : (2 * M) % 2 = 0)]; rfl
  let L : LinearCode (ZMod 2) (Fin (2 * M)) := Submodule.span (ZMod 2) {ones}
  let E : LinearCode (ZMod 2) (Fin (2 * M)) := σ₂.galoisDual L
  have hmemE : ∀ x : Fin (2 * M) → ZMod 2, x ∈ E ↔ x ⬝ᵥ x = 0 := fun x ↦ by
    rw [mem_refl_galoisDual_span_singleton, dotProduct_comm, ← dotProduct_self_eq_dotProduct_ones]
  have hE_II : IsTypeII E := fun v hv ↦ (hmemE v).mp hv
  have hE_dim : Module.finrank (ZMod 2) E = 2 * (M - 1) + 1 := by
    have hsum := RingEquiv.finrank_add_finrank_galoisDual σ₂ L
    rw [Fintype.card_fin, finrank_span_singleton hones_ne] at hsum
    change 1 + Module.finrank (ZMod 2) E = 2 * M at hsum
    omega
  have hE_rad : Module.finrank (ZMod 2) (galoisHull σ₂ E) = 1 := by
    have hrad_eq : galoisHull σ₂ E = L := by
      rw [galoisHull_def, RingEquiv.galoisDual_galoisDual σ₂ (fun _ ↦ rfl), inf_eq_right]
      exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ((hmemE ones).mpr hones_self))
    rw [hrad_eq, finrank_span_singleton hones_ne]
  let e : {C : LCDCode σ₂ (2 * M) (2 * r) // IsTypeII C.1} ≃
      {D : LinearCode (ZMod 2) (Fin (2 * M)) //
        D ≤ E ∧ IsGaloisLCD σ₂ D ∧ Module.finrank (ZMod 2) D = 2 * r} :=
    { toFun := fun ⟨⟨C, hLCD, hdim⟩, hII⟩ ↦ ⟨C, fun x hx ↦ (hmemE x).mpr (hII x hx), hLCD, hdim⟩
      invFun := fun ⟨D, hDE, hLCD, hdim⟩ ↦ ⟨⟨D, hLCD, hdim⟩, fun x hx ↦ (hmemE x).mp (hDE hx)⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
  rw [Nat.card_congr e, card_subspaces_in_typeII hr hE_II hE_dim hE_rad]
  have hsub : M - 1 - r + 1 = M - r := by omega
  rw [hsub]

/-! #### 3b. Type I (non-alternating) binary LCD subspaces and orthonormal frames -/

/-- Every Type I binary LCD subspace `V` of dimension `m ≥ 1` is isometric to `𝔽_2^m`. -/
private lemma exists_isometry_of_isTypeI {n : ℕ} :
    ∀ m : ℕ, 1 ≤ m → ∀ V : LinearCode (ZMod 2) (Fin n),
      IsGaloisLCD σ₂ V → IsTypeI V → Module.finrank (ZMod 2) V = m →
      ∃ e : (Fin m → ZMod 2) ≃ₗ[ZMod 2] V,
        ∀ x y : Fin m → ZMod 2, (e x).1 ⬝ᵥ (e y).1 = x ⬝ᵥ y := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro _ V hLCD hI hdim
    rcases m with _ | m
    · obtain ⟨v, hv, hvv⟩ := hI
      have hv0 : v ≠ 0 := fun h0 ↦ by rw [h0] at hvv; simp at hvv
      let φ : (Fin 1 → ZMod 2) →ₗ[ZMod 2] V :=
        { toFun := fun x ↦ ⟨x 0 • v, V.smul_mem _ hv⟩
          map_add' := fun x y ↦ Subtype.ext (add_smul _ _ v)
          map_smul' := fun a x ↦ Subtype.ext (mul_smul _ _ v) }
      have hinj : Function.Injective φ := fun x y h ↦ by
        have h0 : x 0 • v = y 0 • v := congrArg Subtype.val h
        have hxy : x 0 = y 0 := smul_left_injective (ZMod 2) hv0 h0
        ext i; fin_cases i; exact hxy
      have hbij : Function.Bijective φ :=
        ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hdim])).mp hinj⟩
      refine ⟨LinearEquiv.ofBijective φ hbij, fun x y ↦ ?_⟩
      change (x 0 • v) ⬝ᵥ (y 0 • v) = x ⬝ᵥ y
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hvv, mul_one]
      simp [dotProduct]
    · obtain ⟨v, hv, hvv⟩ := hI
      have hvv_ne : v ⬝ᵥ v ≠ 0 := by rw [hvv]; decide
      obtain ⟨hLCD', hdim'⟩ := orthCompl_anisotropic_euclidean hLCD hv hvv_ne
      set V' := V ⊓ σ₂.galoisDual (Submodule.span (ZMod 2) {v})
      have hsplit : ∃ v₁ ∈ V, v₁ ⬝ᵥ v₁ = 1 ∧
          IsTypeI (V ⊓ σ₂.galoisDual (Submodule.span (ZMod 2) {v₁})) := by
        by_cases hI' : IsTypeI V'
        · exact ⟨v, hv, hvv, hI'⟩
        · have hII' : IsTypeII V' := by
            by_contra h; exact hI' ((not_isTypeII_iff_isTypeI V').mp h)
          have hne' : V' ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hdim'; omega
          obtain ⟨u, hu, w, hw, huw⟩ := exists_hyperbolic_pair_of_isTypeII hLCD' hne'
          have huu : u ⬝ᵥ u = 0 := hII' u hu
          have hww : w ⬝ᵥ w = 0 := hII' w hw
          have hvu : v ⬝ᵥ u = 0 := mem_refl_galoisDual_span_singleton.mp hu.2
          have hvw : v ⬝ᵥ w = 0 := mem_refl_galoisDual_span_singleton.mp hw.2
          refine ⟨v + u + w, V.add_mem (V.add_mem hv hu.1) hw.1, ?_, v + u, ?_, ?_⟩
          · rw [dotProduct_self_add_zmod2, dotProduct_self_add_zmod2, hvv, huu, hww]; simp
          · refine ⟨V.add_mem hv hu.1, mem_refl_galoisDual_span_singleton.mpr ?_⟩
            rw [add_dotProduct, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_add,
              hvv, hvu, dotProduct_comm u v, hvu, huu, dotProduct_comm w v, hvw,
              dotProduct_comm w u, huw]
            decide
          · rw [dotProduct_self_add_zmod2, hvv, huu, add_zero]
      obtain ⟨v₁, hv₁, hv₁v₁, hI₁⟩ := hsplit
      have hv₁_ne : v₁ ⬝ᵥ v₁ ≠ 0 := by rw [hv₁v₁]; decide
      obtain ⟨hLCD₁, hdim₁⟩ := orthCompl_anisotropic_euclidean hLCD hv₁ hv₁_ne
      obtain ⟨e', he'⟩ := ih (by omega) _ hLCD₁ hI₁ (by omega)
      have hv₁_orth : ∀ w : Fin (m + 1) → ZMod 2, v₁ ⬝ᵥ (e' w).1 = 0 := fun w ↦
        mem_refl_galoisDual_span_singleton.mp (e' w).2.2
      let φ : (Fin (m + 2) → ZMod 2) →ₗ[ZMod 2] V :=
        { toFun := fun x ↦ ⟨x 0 • v₁ + (e' (Fin.tail x)).1,
            V.add_mem (V.smul_mem _ hv₁) (e' (Fin.tail x)).2.1⟩
          map_add' := fun x y ↦ Subtype.ext <| by
            change (x 0 + y 0) • v₁ + (e' (Fin.tail (x + y))).1 =
              x 0 • v₁ + (e' (Fin.tail x)).1 + (y 0 • v₁ + (e' (Fin.tail y)).1)
            have htail : Fin.tail (x + y) = Fin.tail x + Fin.tail y := rfl
            rw [htail, map_add, Submodule.coe_add, add_smul]; abel_nf
          map_smul' := fun a x ↦ Subtype.ext <| by
            change (a * x 0) • v₁ + (e' (Fin.tail (a • x))).1 =
              a • (x 0 • v₁ + (e' (Fin.tail x)).1)
            have htail : Fin.tail (a • x) = a • Fin.tail x := rfl
            rw [htail, map_smul, Submodule.coe_smul, smul_add, mul_smul] }
      have hisom : ∀ x y : Fin (m + 2) → ZMod 2, (φ x).1 ⬝ᵥ (φ y).1 = x ⬝ᵥ y := fun x y ↦ by
        change (x 0 • v₁ + (e' (Fin.tail x)).1) ⬝ᵥ (y 0 • v₁ + (e' (Fin.tail y)).1) = _
        have h1 : v₁ ⬝ᵥ (e' (Fin.tail y)).1 = 0 := hv₁_orth (Fin.tail y)
        have h2 : (e' (Fin.tail x)).1 ⬝ᵥ v₁ = 0 := by rw [dotProduct_comm]; exact hv₁_orth _
        rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          hv₁v₁, h1, h2, he' (Fin.tail x) (Fin.tail y)]
        simp only [mul_one, mul_zero, add_zero, zero_add]
        simpa [dotProduct, Fin.tail] using
          (Fin.sum_univ_succ (fun i : Fin (m + 2) ↦ x i * y i)).symm
      have hinj : Function.Injective φ := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        have hx0 : (φ x).1 = 0 := congrArg Subtype.val hx
        have h0 : x 0 = 0 := by
          have hdot : (φ x).1 ⬝ᵥ v₁ = 0 := by rw [hx0, zero_dotProduct]
          change (x 0 • v₁ + (e' (Fin.tail x)).1) ⬝ᵥ v₁ = 0 at hdot
          have h2 : (e' (Fin.tail x)).1 ⬝ᵥ v₁ = 0 := by rw [dotProduct_comm]; exact hv₁_orth _
          rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hv₁v₁, mul_one, h2, add_zero] at hdot
          exact hdot
        have htail0 : Fin.tail x = 0 := by
          have hval : (e' (Fin.tail x)).1 = 0 := by
            change x 0 • v₁ + (e' (Fin.tail x)).1 = 0 at hx0
            rw [h0, zero_smul, zero_add] at hx0
            exact hx0
          exact e'.injective (Subtype.ext (hval.trans (by simp)))
        ext i; refine Fin.cases h0 (fun j ↦ congrFun htail0 j) i
      have hbij : Function.Bijective φ :=
        ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hdim])).mp hinj⟩
      exact ⟨LinearEquiv.ofBijective φ hbij, hisom⟩

/-- Number of odd-weight vectors in a Type I binary LCD subspace `V` of dimension `m` is
`2^(m - 1)`. -/
private lemma card_odd_of_isTypeI {n m : ℕ} {V : LinearCode (ZMod 2) (Fin n)}
    (hI : IsTypeI V) (hdim : Module.finrank (ZMod 2) V = m) :
    Nat.card {v : V // v.1 ⬝ᵥ v.1 = 1} = 2 ^ (m - 1) := by
  classical
  let φ : V →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v ↦ v.1 ⬝ᵥ v.1
      map_add' := fun x y ↦ dotProduct_self_add_zmod2 x.1 y.1
      map_smul' := fun a x ↦ by
        change (a • x.1) ⬝ᵥ (a • x.1) = a * (x.1 ⬝ᵥ x.1)
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
          zmod2_mul_self] }
  obtain ⟨v, hv, hvv⟩ := hI
  have hφ : ∃ u : V, φ u ≠ 0 := ⟨⟨v, hv⟩, by change v ⬝ᵥ v ≠ 0; rw [hvv]; decide⟩
  simpa [φ, ZMod.card, hdim] using card_linearForm_fiber φ hφ 1

/-- Number of odd-weight vectors `v ∈ V` whose orthogonal complement in `V` is still Type I:
`2^(m - 1)` if `m` is even (`m ≥ 2`), and `2^(m - 1) - 1` if `m` is odd (`m ≥ 1`). -/
private lemma card_odd_typeI_compl {n m : ℕ} (hm : 1 ≤ m) {V : LinearCode (ZMod 2) (Fin n)}
    (hLCD : IsGaloisLCD σ₂ V) (hI : IsTypeI V) (hdim : Module.finrank (ZMod 2) V = m) :
    Nat.card {v : V // v.1 ⬝ᵥ v.1 = 1 ∧
        IsTypeI (V ⊓ σ₂.galoisDual (Submodule.span (ZMod 2) {v.1}))} =
      if m % 2 = 0 then 2 ^ (m - 1) else 2 ^ (m - 1) - 1 := by
  classical
  split_ifs with hev
  · have hall : ∀ v : V, v.1 ⬝ᵥ v.1 = 1 →
        IsTypeI (V ⊓ σ₂.galoisDual (Submodule.span (ZMod 2) {v.1})) := fun v hv ↦ by
      have hvv_ne : v.1 ⬝ᵥ v.1 ≠ 0 := by rw [hv]; decide
      obtain ⟨hLCD', hdim'⟩ := orthCompl_anisotropic_euclidean hLCD v.2 hvv_ne
      rw [← not_isTypeII_iff_isTypeI]
      intro hII'
      have := even_finrank_of_isTypeII (m - 1) _ hLCD' hII' (by omega)
      omega
    have hiff : ∀ v : V,
        (v.1 ⬝ᵥ v.1 = 1 ∧ IsTypeI (V ⊓ σ₂.galoisDual (Submodule.span (ZMod 2) {v.1}))) ↔
          v.1 ⬝ᵥ v.1 = 1 := fun v ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hall v h⟩⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight hiff)]
    exact card_odd_of_isTypeI hI hdim
  · obtain ⟨e, he⟩ := exists_isometry_of_isTypeI m hm V hLCD hI hdim
    let onesM : Fin m → ZMod 2 := fun _ ↦ 1
    have hones_odd : onesM ⬝ᵥ onesM = 1 := by
      simp only [dotProduct, onesM, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [← ZMod.natCast_mod, (by omega : m % 2 = 1)]; rfl
    have htypeI_iff : ∀ x : Fin m → ZMod 2, x ⬝ᵥ x = 1 →
        (IsTypeI (V ⊓ σ₂.galoisDual (Submodule.span (ZMod 2) {(e x).1})) ↔ x ≠ onesM) := by
      intro x hx
      rw [← not_isTypeII_iff_isTypeI, not_iff_not]
      constructor
      · intro hII'
        by_contra hne
        have hnotspan : onesM ∉ Submodule.span (ZMod 2) {x} := by
          intro hmem
          obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
          rcases zmod2_eq_zero_or_one a with rfl | rfl
          · rw [zero_smul] at ha; rw [← ha] at hones_odd; simp at hones_odd
          · rw [one_smul] at ha; exact hne ha
        have hnotle : ¬ (σ₂.galoisDual (Submodule.span (ZMod 2) {x}) ≤
            σ₂.galoisDual (Submodule.span (ZMod 2) {onesM})) := by
          intro hle
          have hdual := RingEquiv.galoisDual_antitone σ₂ hle
          rw [RingEquiv.galoisDual_galoisDual σ₂ (fun _ ↦ rfl),
            RingEquiv.galoisDual_galoisDual σ₂ (fun _ ↦ rfl)] at hdual
          exact hnotspan (hdual (Submodule.subset_span rfl))
        rw [IsConcreteLE.not_le_iff_exists] at hnotle
        obtain ⟨y, hyx, hy1⟩ := hnotle
        have hxy0 : x ⬝ᵥ y = 0 := mem_refl_galoisDual_span_singleton.mp hyx
        have hyy1 : y ⬝ᵥ y = 1 := by
          have h1 : onesM ⬝ᵥ y ≠ 0 := fun h0 ↦ hy1 (mem_refl_galoisDual_span_singleton.mpr h0)
          rw [dotProduct_comm, ← dotProduct_self_eq_dotProduct_ones] at h1
          exact (zmod2_eq_zero_or_one (y ⬝ᵥ y)).resolve_left h1
        have hey_mem : (e y).1 ∈ V ⊓ σ₂.galoisDual (Submodule.span (ZMod 2) {(e x).1}) :=
          ⟨(e y).2, mem_refl_galoisDual_span_singleton.mpr (by rw [he x y, hxy0])⟩
        have h0 := hII' (e y).1 hey_mem
        rw [he y y, hyy1] at h0
        exact one_ne_zero h0
      · rintro rfl v ⟨hvV, hv_orth⟩
        obtain ⟨y, hy⟩ := e.surjective ⟨v, hvV⟩
        have hv_eq : (e y).1 = v := congrArg Subtype.val hy
        rw [← hv_eq, he y y, dotProduct_self_eq_dotProduct_ones, dotProduct_comm,
          ← he onesM y, hv_eq]
        exact mem_refl_galoisDual_span_singleton.mp hv_orth
    let eSub : {v : V // v.1 ⬝ᵥ v.1 = 1 ∧
        IsTypeI (V ⊓ σ₂.galoisDual (Submodule.span (ZMod 2) {v.1}))} ≃
        {x : {x : Fin m → ZMod 2 // x ⬝ᵥ x = 1} // x.1 ≠ onesM} :=
      { toFun := fun ⟨v, hv1, hvI⟩ ↦
          let x := e.symm v
          have hx1 : x ⬝ᵥ x = 1 := by
            have := he x x; rw [e.apply_symm_apply] at this; exact this.symm.trans hv1
          ⟨⟨x, hx1⟩, (htypeI_iff x hx1).mp (by simpa [x] using hvI)⟩
        invFun := fun ⟨⟨x, hx1⟩, hxne⟩ ↦
          ⟨e x, by rw [he x x]; exact hx1, (htypeI_iff x hx1).mpr hxne⟩
        left_inv := fun ⟨v, _, _⟩ ↦ Subtype.ext (e.apply_symm_apply v)
        right_inv := fun ⟨⟨x, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (e.symm_apply_apply x)) }
    have hcard_odd : Fintype.card {x : Fin m → ZMod 2 // x ⬝ᵥ x = 1} = 2 ^ (m - 1) := by
      have htop_dim : Module.finrank (ZMod 2) (⊤ : LinearCode (ZMod 2) (Fin m)) = m := by
        rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      rw [← Nat.card_eq_fintype_card]
      have eTop : {x : Fin m → ZMod 2 // x ⬝ᵥ x = 1} ≃
          {v : (⊤ : LinearCode (ZMod 2) (Fin m)) // v.1 ⬝ᵥ v.1 = 1} :=
        { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, Submodule.mem_top⟩, hx⟩
          invFun := fun ⟨v, hv⟩ ↦ ⟨v.1, hv⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr eTop, card_odd_of_isTypeI ⟨onesM, Submodule.mem_top, hones_odd⟩ htop_dim]
    have hcompl : Fintype.card {x : {x : Fin m → ZMod 2 // x ⬝ᵥ x = 1} // x.1 ≠ onesM} =
        Fintype.card {x : {x : Fin m → ZMod 2 // x ⬝ᵥ x = 1} // x ≠ ⟨onesM, hones_odd⟩} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp [Subtype.ext_iff])
    rw [Nat.card_congr eSub, Nat.card_eq_fintype_card, hcompl, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, hcard_odd]

/-- Ordered orthonormal `k`-tuples in a binary subspace `V`. -/
private abbrev ONFrame2 {n : ℕ} (V : LinearCode (ZMod 2) (Fin n)) (k : ℕ) : Type _ :=
  {f : Fin k → V // ∀ i j : Fin k, (f i).1 ⬝ᵥ (f j).1 = if i = j then 1 else 0}

/-- Exact count of ordered orthonormal `k`-tuples in `𝔽_2^m` (`1 ≤ k ≤ m`). -/
private def on2Count : ℕ → ℕ → ℕ
  | _, 0 => 1
  | m, 1 => 2 ^ (m - 1)
  | m, k + 2 => (if m % 2 = 0 then 2 ^ (m - 1) else 2 ^ (m - 1) - 1) * on2Count (m - 1) (k + 1)

private lemma card_onFrame2 {n : ℕ} :
    ∀ k m : ℕ, 1 ≤ k → k ≤ m → ∀ V : LinearCode (ZMod 2) (Fin n),
      IsGaloisLCD σ₂ V → IsTypeI V → Module.finrank (ZMod 2) V = m →
      Nat.card (ONFrame2 V k) = on2Count m k := by
  intro k
  induction k with
  | zero => intro _ h; omega
  | succ k ih =>
    rcases k with _ | k
    · intro m _ _ V _ hI hdim
      let e1 : ONFrame2 V 1 ≃ {v : V // v.1 ⬝ᵥ v.1 = 1} :=
        { toFun := fun ⟨f, hf⟩ ↦ ⟨f 0, by simpa using hf 0 0⟩
          invFun := fun ⟨v, hv⟩ ↦ ⟨fun _ ↦ v, fun i j ↦ by
            fin_cases i; fin_cases j; simpa using hv⟩
          left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Nat.card_congr e1, card_odd_of_isTypeI hI hdim]; rfl
    · intro m _ hkm V hLCD hI hdim
      classical
      let V' (v : V) : LinearCode (ZMod 2) (Fin n) :=
        V ⊓ σ₂.galoisDual (Submodule.span (ZMod 2) {v.1})
      let Good := {v : V // v.1 ⬝ᵥ v.1 = 1 ∧ IsTypeI (V' v)}
      let e : ONFrame2 V (k + 2) ≃ Σ v : Good, ONFrame2 (V' v.1) (k + 1) :=
        { toFun := fun ⟨f, hf⟩ ↦
            have h00 : (f 0).1 ⬝ᵥ (f 0).1 = 1 := by simpa using hf 0 0
            have h1_mem : (f (1 : Fin (k + 2))).1 ∈ V' (f 0) :=
              ⟨(f 1).2, mem_refl_galoisDual_span_singleton.mpr (by
                have hne : (0 : Fin (k + 2)) ≠ 1 := by simp
                simpa [hne] using hf 0 1)⟩
            have h11 : (f (1 : Fin (k + 2))).1 ⬝ᵥ (f (1 : Fin (k + 2))).1 = 1 := by
              simpa using hf 1 1
            ⟨⟨f 0, h00, (f 1).1, h1_mem, h11⟩,
              ⟨fun i ↦ ⟨(f i.succ).1, (f i.succ).2, mem_refl_galoisDual_span_singleton.mpr (by
                have hne : (0 : Fin (k + 2)) ≠ i.succ := (Fin.succ_ne_zero i).symm
                simpa [hne] using hf 0 i.succ)⟩,
                fun i j ↦ by simpa [Fin.succ_inj] using hf i.succ j.succ⟩⟩
          invFun := fun ⟨⟨v, hv1, _⟩, ⟨g, hg⟩⟩ ↦
            ⟨Fin.cons v (fun i ↦ ⟨(g i).1, (g i).2.1⟩), fun i j ↦ by
              refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
              · simpa using hv1
              · have hne : (0 : Fin (k + 2)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
                simpa [hne] using mem_refl_galoisDual_span_singleton.mp (g j').2.2
              · rw [dotProduct_comm]
                simpa [Fin.succ_ne_zero] using mem_refl_galoisDual_span_singleton.mp (g i').2.2
              · simpa [Fin.succ_inj] using hg i' j'⟩
          left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
          right_inv := fun ⟨⟨v, _, _⟩, ⟨g, _⟩⟩ ↦
            Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun _ ↦ Subtype.ext rfl))) }
      have hfiber : ∀ v : Good,
          Nat.card (ONFrame2 (V' v.1) (k + 1)) = on2Count (m - 1) (k + 1) := by
        rintro ⟨v, hv1, hvI⟩
        have hvv_ne : v.1 ⬝ᵥ v.1 ≠ 0 := by rw [hv1]; decide
        obtain ⟨hLCD', hdim'⟩ := orthCompl_anisotropic_euclidean hLCD v.2 hvv_ne
        have hdim'' : Module.finrank (ZMod 2) (V' v) = m - 1 := by
          rw [← hdim]; exact Nat.eq_sub_of_add_eq hdim'
        exact ih (m - 1) (by omega) (by omega) (V' v) hLCD' hvI hdim''
      calc Nat.card (ONFrame2 V (k + 2))
          = Nat.card (Σ v : Good, ONFrame2 (V' v.1) (k + 1)) := Nat.card_congr e
        _ = ∑ v : Good, Nat.card (ONFrame2 (V' v.1) (k + 1)) := by
            simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
        _ = ∑ _v : Good, on2Count (m - 1) (k + 1) := Finset.sum_congr rfl fun v _ ↦ hfiber v
        _ = Nat.card Good * on2Count (m - 1) (k + 1) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
        _ = on2Count m (k + 2) := by
            rw [card_odd_typeI_compl (by omega) hLCD hI hdim]; rfl

private lemma sigma_onFrame2_ext {n k : ℕ}
    {C₁ C₂ : {C : LCDCode σ₂ n k // IsTypeI C.1}}
    {x : ONFrame2 C₁.1.1 k} {y : ONFrame2 C₂.1.1 k}
    (hC : C₁ = C₂) (hxy : ∀ i, (x.1 i).1 = (y.1 i).1) :
    (⟨C₁, x⟩ : Σ C : {C : LCDCode σ₂ n k // IsTypeI C.1}, ONFrame2 C.1.1 k) = ⟨C₂, y⟩ := by
  subst hC
  congr 1
  exact Subtype.ext (funext fun i ↦ Subtype.ext (hxy i))

/-- Double-counting orthonormal `k`-frames in `𝔽_2^n` (`1 ≤ k ≤ n`):
`#TypeI(n, k) * on2Count k k = on2Count n k`. -/
private lemma card_typeI_mul_on2Count {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Nat.card {C : LCDCode σ₂ n k // IsTypeI C.1} * on2Count k k = on2Count n k := by
  classical
  let TypeIT := {C : LCDCode σ₂ n k // IsTypeI C.1}
  have hspan : ∀ f : ONFrame2 (⊤ : LinearCode (ZMod 2) (Fin n)) k,
      let G : Matrix (Fin k) (Fin n) (ZMod 2) := fun i j ↦ (f.1 i).1 j
      IsGaloisLCD σ₂ G.generatedBy ∧ Module.finrank (ZMod 2) G.generatedBy = k ∧
        IsTypeI G.generatedBy := by
    intro ⟨f, hf⟩ G
    have hgram : gramMatrix σ₂ G = 1 := by
      ext i j
      rw [gramMatrix_apply, Matrix.one_apply]
      simpa [dotProduct, G] using hf i j
    have hdet : (gramMatrix σ₂ G).det ≠ 0 := by rw [hgram, Matrix.det_one]; exact one_ne_zero
    obtain ⟨hli, hLCD⟩ :=
      (det_gramMatrix_ne_zero_iff_linearIndependent_and_isGaloisLCD (fun _ ↦ rfl) G).mp hdet
    have hdimG : Module.finrank (ZMod 2) G.generatedBy = k := by
      rw [Matrix.generatedBy_def]
      have hinj : Function.Injective G.vecMulLinear := Matrix.vecMul_injective_iff.mpr hli
      simpa [Module.finrank_fintype_fun_eq_card] using LinearMap.finrank_range_of_inj hinj
    let i0 : Fin k := ⟨0, by omega⟩
    have hI : IsTypeI G.generatedBy :=
      ⟨G.row i0, Matrix.row_mem_generatedBy G i0, by simpa [G, Matrix.row] using hf i0 i0⟩
    exact ⟨hLCD, hdimG, hI⟩
  let e : ONFrame2 (⊤ : LinearCode (ZMod 2) (Fin n)) k ≃ Σ C : TypeIT, ONFrame2 C.1.1 k :=
    { toFun := fun f ↦
        let G : Matrix (Fin k) (Fin n) (ZMod 2) := fun i j ↦ (f.1 i).1 j
        ⟨⟨⟨G.generatedBy, (hspan f).1, (hspan f).2.1⟩, (hspan f).2.2⟩,
          ⟨fun i ↦ ⟨(f.1 i).1, Matrix.row_mem_generatedBy G i⟩, f.2⟩⟩
      invFun := fun ⟨C, g⟩ ↦ ⟨fun i ↦ ⟨(g.1 i).1, Submodule.mem_top⟩, g.2⟩
      left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (funext fun i ↦ Subtype.ext rfl)
      right_inv := fun ⟨⟨⟨C, hCLCD, hCdim⟩, hCI⟩, ⟨g, hg⟩⟩ ↦ by
        let G : Matrix (Fin k) (Fin n) (ZMod 2) := fun i j ↦ (g i).1 j
        have hle : G.generatedBy ≤ C := by
          intro x hx
          obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
          have hsum : a ᵥ* G = ∑ i : Fin k, a i • (g i).1 := by
            ext j; simp [vecMul, dotProduct, G]
          rw [hsum]
          exact C.sum_mem fun i _ ↦ C.smul_mem _ (g i).2
        have hdimG : Module.finrank (ZMod 2) G.generatedBy = k :=
          (hspan ⟨fun i ↦ ⟨(g i).1, Submodule.mem_top⟩, hg⟩).2.1
        have heqC : G.generatedBy = C :=
          Submodule.eq_of_le_of_finrank_eq hle (hdimG.trans hCdim.symm)
        exact sigma_onFrame2_ext (Subtype.ext (Subtype.ext heqC)) (fun _ ↦ rfl) }
  have htop_dim : Module.finrank (ZMod 2) (⊤ : LinearCode (ZMod 2) (Fin n)) = n := by
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have htop_I : IsTypeI (⊤ : LinearCode (ZMod 2) (Fin n)) :=
    ⟨Pi.single ⟨0, by omega⟩ 1, Submodule.mem_top, by simp [dotProduct, Pi.single_apply]⟩
  calc Nat.card TypeIT * on2Count k k
      = ∑ _C : TypeIT, on2Count k k := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
    _ = ∑ C : TypeIT, Nat.card (ONFrame2 C.1.1 k) :=
          Finset.sum_congr rfl fun C _ ↦
            (card_onFrame2 k k hk le_rfl C.1.1 C.1.2.1 C.2 C.1.2.2).symm
    _ = Nat.card (Σ C : TypeIT, ONFrame2 C.1.1 k) := by
          simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
    _ = Nat.card (ONFrame2 (⊤ : LinearCode (ZMod 2) (Fin n)) k) := (Nat.card_congr e).symm
    _ = on2Count n k := card_onFrame2 k n hk hkn ⊤ (isGaloisLCD_top σ₂) htop_I htop_dim

/-! #### 3c. Algebraic evaluation of `on2Count` and proof of `numAllLCD_binary_eq` -/

private lemma on2Count_pos : ∀ k m : ℕ, 1 ≤ k → k ≤ m → 0 < on2Count m k := by
  intro k; induction k with
  | zero => intro _ h; omega
  | succ k ih =>
    rcases k with _ | k
    · intro m _ _; simp only [on2Count]; positivity
    · intro m _ hkm
      simp only [on2Count]
      refine Nat.mul_pos ?_ (ih (m - 1) (by omega) (by omega))
      split_ifs
      · positivity
      · have h2 : 2 ≤ 2 ^ (m - 1) := by
          simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 1 ≤ m - 1)
        omega

private lemma on2Count_odd_odd : ∀ r M : ℕ, r ≤ M →
    on2Count (2 * M + 1) (2 * r + 1) =
      2 ^ (2 * r * M - r ^ 2 + 2 * (M - r)) * ∏ j ∈ Finset.range r, (4 ^ (M - j) - 1) := by
  intro r; induction r with
  | zero => intro M _; simp [on2Count]
  | succ r ih =>
    intro M hr
    have hstep1 : on2Count (2 * M + 1) (2 * (r + 1) + 1) =
        (4 ^ M - 1) * (2 ^ (2 * M - 1) * on2Count (2 * (M - 1) + 1) (2 * r + 1)) := by
      have hm1 : (2 * M + 1) % 2 ≠ 0 := by omega
      have hm2 : (2 * M) % 2 = 0 := by omega
      have h4 : 2 ^ (2 * M) = 4 ^ M := by rw [pow_mul]; norm_num
      have hsub1 : 2 * M + 1 - 1 = 2 * M := by omega
      have hsub2 : 2 * M - 1 = 2 * (M - 1) + 1 := by omega
      change (if (2 * M + 1) % 2 = 0 then 2 ^ (2 * M + 1 - 1) else 2 ^ (2 * M + 1 - 1) - 1) *
          on2Count (2 * M + 1 - 1) (2 * r + 2) = _
      simp only [hm1, ite_false, hsub1, h4]; congr 1
      change (if (2 * M) % 2 = 0 then 2 ^ (2 * M - 1) else 2 ^ (2 * M - 1) - 1) *
          on2Count (2 * M - 1) (2 * r + 1) = _
      simp only [hm2, ite_true, ← hsub2]
    rw [hstep1, ih (M - 1) (by omega)]
    have hprod : ∏ j ∈ Finset.range (r + 1), (4 ^ (M - j) - 1) =
        (4 ^ M - 1) * ∏ j ∈ Finset.range r, (4 ^ (M - 1 - j) - 1) := by
      rw [Finset.prod_range_succ', Nat.sub_zero, mul_comm]
      exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by congr 2; omega)
    rw [hprod]
    have hexp : 2 * M - 1 + (2 * r * (M - 1) - r ^ 2 + 2 * (M - 1 - r)) =
        2 * (r + 1) * M - (r + 1) ^ 2 + 2 * (M - (r + 1)) := by
      have hrm : r ≤ M - 1 := by omega
      have hsq : r ^ 2 ≤ 2 * r * (M - 1) := by nlinarith
      have hsq2 : (r + 1) ^ 2 ≤ 2 * (r + 1) * M := by nlinarith
      zify [hsq, hsq2, hrm, (by omega : 1 ≤ 2 * M), (by omega : 1 ≤ M), (by omega : r + 1 ≤ M)]
      ring
    rw [← hexp, pow_add]; ring

private lemma on2Count_even_odd : ∀ r M : ℕ, 1 ≤ M → r ≤ M - 1 →
    on2Count (2 * M) (2 * r + 1) =
      2 ^ ((r + 1) * (2 * M - 1 - r)) * ∏ j ∈ Finset.range r, (4 ^ (M - 1 - j) - 1) := by
  intro r; induction r with
  | zero => intro M _ _; simp [on2Count]
  | succ r ih =>
    intro M hM hr
    have hstep : on2Count (2 * M) (2 * (r + 1) + 1) =
        2 ^ (2 * M - 1) * ((4 ^ (M - 1) - 1) * on2Count (2 * (M - 1)) (2 * r + 1)) := by
      have hm1 : (2 * M) % 2 = 0 := by omega
      have hm2 : (2 * M - 1) % 2 ≠ 0 := by omega
      have hsub : 2 * M - 1 - 1 = 2 * (M - 1) := by omega
      have h4 : 2 ^ (2 * M - 1 - 1) = 4 ^ (M - 1) := by rw [hsub, pow_mul]; norm_num
      change (if (2 * M) % 2 = 0 then 2 ^ (2 * M - 1) else 2 ^ (2 * M - 1) - 1) *
          on2Count (2 * M - 1) (2 * r + 2) = _
      simp only [hm1, ite_true]; congr 1
      change (if (2 * M - 1) % 2 = 0 then 2 ^ (2 * M - 1 - 1) else 2 ^ (2 * M - 1 - 1) - 1) *
          on2Count (2 * M - 1 - 1) (2 * r + 1) = _
      simp only [hm2, ite_false]
      rw [h4, hsub]
    rw [hstep, ih (M - 1) (by omega) (by omega)]
    have hprod : ∏ j ∈ Finset.range (r + 1), (4 ^ (M - 1 - j) - 1) =
        (4 ^ (M - 1) - 1) * ∏ j ∈ Finset.range r, (4 ^ (M - 1 - 1 - j) - 1) := by
      rw [Finset.prod_range_succ', Nat.sub_zero, mul_comm]
      exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by congr 2; omega)
    rw [hprod]
    have hexp : 2 * M - 1 + (r + 1) * (2 * (M - 1) - 1 - r) =
        (r + 1 + 1) * (2 * M - 1 - (r + 1)) := by
      have h1 : 1 ≤ 2 * (M - 1) := by omega
      have h2 : r ≤ 2 * (M - 1) - 1 := by omega
      have h3 : 1 ≤ 2 * M := by omega
      have h4 : r + 1 ≤ 2 * M - 1 := by omega
      zify [hM, h1, h2, h3, h4]; ring
    rw [← hexp, pow_add]; ring

private lemma on2Count_even_even {M r : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r) (hrM : r ≤ M) :
    on2Count (2 * M) (2 * r) =
      2 ^ (2 * M - 1 + (2 * (r - 1) * (M - 1) - (r - 1) ^ 2 + 2 * (M - 1 - (r - 1)))) *
        ∏ j ∈ Finset.range (r - 1), (4 ^ (M - 1 - j) - 1) := by
  have hm : (2 * M) % 2 = 0 := by omega
  have hr2 : 2 * r = (2 * (r - 1)) + 2 := by omega
  have hsub : 2 * M - 1 = 2 * (M - 1) + 1 := by omega
  rw [hr2]
  change (if (2 * M) % 2 = 0 then 2 ^ (2 * M - 1) else 2 ^ (2 * M - 1) - 1) *
      on2Count (2 * M - 1) (2 * (r - 1) + 1) = _
  simp only [hm, ite_true]
  rw [hsub, on2Count_odd_odd (r - 1) (M - 1) (by omega), ← hsub, ← mul_assoc, ← pow_add]

private lemma card_typeI_eq_of_odd_odd {M r : ℕ} (hr : r ≤ M) :
    Nat.card {C : LCDCode σ₂ (2 * M + 1) (2 * r + 1) // IsTypeI C.1} =
      2 ^ (2 * (r + 1) * (M - r)) * qBinom 4 M r := by
  have hmul := card_typeI_mul_on2Count (n := 2 * M + 1) (k := 2 * r + 1) (by omega) (by omega)
  apply Nat.eq_of_mul_eq_mul_right (on2Count_pos (2 * r + 1) (2 * r + 1) (by omega) le_rfl)
  rw [hmul, on2Count_odd_odd r M hr, on2Count_odd_odd r r le_rfl, Nat.sub_self, mul_zero, add_zero]
  have hexp : 2 * (r + 1) * (M - r) + (2 * r * r - r ^ 2) = 2 * r * M - r ^ 2 + 2 * (M - r) := by
    have h1 : r ^ 2 ≤ 2 * r * r := by nlinarith
    have h2 : r ^ 2 ≤ 2 * r * M := by nlinarith
    zify [h1, h2, hr]; ring
  rw [← hexp, pow_add, ← qBinom_mul_prod_pow_sub_one 4 M r hr]; ring

private lemma card_typeI_eq_of_even_odd {M r : ℕ} (hM : 1 ≤ M) (hr : r ≤ M - 1) :
    Nat.card {C : LCDCode σ₂ (2 * M) (2 * r + 1) // IsTypeI C.1} =
      2 ^ (2 * r * (M - 1 - r) + 2 * M - 1) * qBinom 4 (M - 1) r := by
  have hmul := card_typeI_mul_on2Count (n := 2 * M) (k := 2 * r + 1) (by omega) (by omega)
  apply Nat.eq_of_mul_eq_mul_right (on2Count_pos (2 * r + 1) (2 * r + 1) (by omega) le_rfl)
  rw [hmul, on2Count_even_odd r M hM hr, on2Count_odd_odd r r le_rfl, Nat.sub_self, mul_zero,
    add_zero]
  have hexp : 2 * r * (M - 1 - r) + 2 * M - 1 + (2 * r * r - r ^ 2) = (r + 1) * (2 * M - 1 - r) :=
    by
      have h1 : r ^ 2 ≤ 2 * r * r := by nlinarith
      have h2 : 1 ≤ 2 * r * (M - 1 - r) + 2 * M := by omega
      have h3 : 1 ≤ 2 * M := by omega
      have h4 : r ≤ 2 * M - 1 := by omega
      zify [h1, h2, h3, h4, hM, hr]; ring
  rw [← hexp, pow_add, ← qBinom_mul_prod_pow_sub_one 4 (M - 1) r hr]; ring

private lemma card_typeI_eq_of_even_even {M r : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r) (hrM : r ≤ M) :
    Nat.card {C : LCDCode σ₂ (2 * M) (2 * r) // IsTypeI C.1} =
      2 ^ (2 * r * (M - r) + 2 * (M - r)) * qBinom 4 (M - 1) (r - 1) := by
  have hmul := card_typeI_mul_on2Count (n := 2 * M) (k := 2 * r) (by omega) (by omega)
  apply Nat.eq_of_mul_eq_mul_right (on2Count_pos (2 * r) (2 * r) (by omega) le_rfl)
  rw [hmul, on2Count_even_even hM hr hrM, on2Count_even_even (by omega) hr le_rfl, Nat.sub_self,
    mul_zero, add_zero]
  have hexp : 2 * r * (M - r) + 2 * (M - r) + (2 * r - 1 + (2 * (r - 1) * (r - 1) - (r - 1) ^ 2)) =
      2 * M - 1 + (2 * (r - 1) * (M - 1) - (r - 1) ^ 2 + 2 * (M - 1 - (r - 1))) := by
    have hsub : r - 1 ≤ M - 1 := by omega
    have h1 : (r - 1) ^ 2 ≤ 2 * (r - 1) * (r - 1) := by nlinarith
    have h2 : (r - 1) ^ 2 ≤ 2 * (r - 1) * (M - 1) := by nlinarith
    zify [h1, h2, hM, hr, hrM, hsub, (by omega : 1 ≤ 2 * r), (by omega : 1 ≤ 2 * M)]; ring
  rw [← hexp, pow_add, ← qBinom_mul_prod_pow_sub_one 4 (M - 1) (r - 1) (by omega)]; ring

private lemma numAllLCD_binary_eq_typeI_add_typeII (n k : ℕ) :
    numAllLCD σ₂ n k =
      Nat.card {C : LCDCode σ₂ n k // IsTypeI C.1} +
        Nat.card {C : LCDCode σ₂ n k // IsTypeII C.1} := by
  classical
  change Nat.card (LCDCode σ₂ n k) = _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hiff : ∀ C : LCDCode σ₂ n k, IsTypeI C.1 ↔ ¬ IsTypeII C.1 :=
    fun C ↦ (not_isTypeII_iff_isTypeI C.1).symm
  rw [Fintype.card_congr (Equiv.subtypeEquivRight hiff), Fintype.card_subtype_compl]
  have hle : Fintype.card {C : LCDCode σ₂ n k // IsTypeII C.1} ≤ Fintype.card (LCDCode σ₂ n k) :=
    Fintype.card_subtype_le _
  omega

private lemma card_typeII_eq_zero_of_odd {n k : ℕ} (hk : k % 2 = 1) :
    Nat.card {C : LCDCode σ₂ n k // IsTypeII C.1} = 0 := by
  have hempty : IsEmpty {C : LCDCode σ₂ n k // IsTypeII C.1} := ⟨fun ⟨C, hII⟩ ↦ by
    have := even_finrank_of_isTypeII k C.1 C.2.1 hII C.2.2; omega⟩
  exact Nat.card_eq_zero.mpr (Or.inl hempty)

/-- **Carlet–Mesnager–Tang–Qi (2019)** (Section 2.2): closed-form mass formula for binary
Euclidean LCD `[n, k]` codes (`0 < k < n`) across all four parity cases. -/
theorem numAllLCD_binary_eq {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    numAllLCD (RingEquiv.refl (ZMod 2)) n k = L2Formula n k := by
  unfold L2Formula
  split_ifs with hk_odd hn_par hn_par'
  · -- Case 1: `k` odd, `n` even
    obtain ⟨M, rfl⟩ : ∃ M, n = 2 * M := ⟨n / 2, by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r + 1 := ⟨k / 2, by omega⟩
    rw [numAllLCD_binary_eq_typeI_add_typeII, card_typeII_eq_zero_of_odd (by omega), add_zero,
      card_typeI_eq_of_even_odd (by omega) (by omega)]
    congr 1
    · congr 1
      have hsq : (2 * r + 1) ^ 2 ≤ 2 * M * (2 * r + 1) := by nlinarith
      have h2 : 2 * (2 * r * (M - 1 - r) + 2 * M - 1) =
          2 * M * (2 * r + 1) - (2 * r + 1) ^ 2 + 2 * M - 1 := by
        have ha : 1 ≤ 2 * r * (M - 1 - r) + 2 * M := by omega
        have hb : 1 ≤ 2 * M * (2 * r + 1) - (2 * r + 1) ^ 2 + 2 * M := by omega
        zify [hsq, ha, hb, (by omega : 1 ≤ M), (by omega : r ≤ M - 1)]; ring
      omega
    · congr 1 <;> omega
  · -- Case 2: `k` odd, `n` odd
    obtain ⟨M, rfl⟩ : ∃ M, n = 2 * M + 1 := ⟨n / 2, by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r + 1 := ⟨k / 2, by omega⟩
    rw [numAllLCD_binary_eq_typeI_add_typeII, card_typeII_eq_zero_of_odd (by omega), add_zero,
      card_typeI_eq_of_odd_odd (by omega)]
    congr 1
    · congr 1
      have h2 : 2 * (2 * (r + 1) * (M - r)) = (2 * r + 1 + 1) * (2 * M + 1 - (2 * r + 1)) := by
        zify [(by omega : r ≤ M), (by omega : 2 * r + 1 ≤ 2 * M + 1)]; ring
      omega
    · congr 1 <;> omega
  · -- Case 3: `k` even, `n` odd — by duality `L_2[n, k] = L_2[n, n - k]`
    rw [numAllLCD_sub (fun _ ↦ rfl) (Nat.le_of_lt hkn)]
    obtain ⟨M, rfl⟩ : ∃ M, n = 2 * M + 1 := ⟨n / 2, by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r := ⟨k / 2, by omega⟩
    have hsub : 2 * M + 1 - 2 * r = 2 * (M - r) + 1 := by omega
    rw [hsub, numAllLCD_binary_eq_typeI_add_typeII, card_typeII_eq_zero_of_odd (by omega), add_zero,
      card_typeI_eq_of_odd_odd (by omega), qBinom_symm 4 (by omega),
      Nat.sub_sub_self (by omega : r ≤ M)]
    congr 1
    · congr 1
      have h2 : 2 * (2 * (M - r + 1) * r) = 2 * r * (2 * (M - r) + 1 + 1) := by ring
      omega
    · congr 1 <;> omega
  · -- Case 4: `k` even, `n` even
    obtain ⟨M, rfl⟩ : ∃ M, n = 2 * M := ⟨n / 2, by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r := ⟨k / 2, by omega⟩
    rw [numAllLCD_binary_eq_typeI_add_typeII,
      card_typeI_eq_of_even_even (by omega) (by omega) (by omega),
      card_typeII_even (by omega) (by omega), pow_add]
    have hexp1 : 2 * r * (2 * M - 2 * r) / 2 = 2 * r * (M - r) := by
      have : 2 * r * (2 * M - 2 * r) = 2 * (2 * r * (M - r)) := by
        zify [(by omega : r ≤ M), (by omega : 2 * r ≤ 2 * M)]; ring
      omega
    rw [hexp1, (by omega : 2 * M - 2 * r = 2 * (M - r)), (by omega : 2 * M / 2 - 1 = M - 1),
      (by omega : 2 * r / 2 - 1 = r - 1), (by omega : 2 * r / 2 = r)]
    ring

/-! #### 3d. Section 4 binary length-20 lower bounds -/

private lemma binary_len20_sum_ge :
    118 * 10 ^ 10 * Nat.factorial 20 ≤ ∑ k ∈ Finset.Icc 1 10, L2Formula 20 k := by
  decide

private lemma binary_len20_storage_sum_ge :
    35 * 10 ^ 11 * Nat.factorial 20 ≤ 3 * ∑ k ∈ Finset.Icc 1 10, L2Formula 20 k := by
  decide

/-- Section 4 rational mass-formula lower bound for binary length `20` (`1 ≤ k ≤ 10`):
`∑_{k=1}^{10} L_2[20, k] / 20! ≥ 1.18 × 10^12` (exact value ≈ `1.1827 × 10^12`). -/
theorem binary_len20_rat_lower_bound :
    (118 : ℚ) * 10 ^ 10 ≤ ∑ k ∈ Finset.Icc 1 10, (L2Formula 20 k : ℚ) / (Nat.factorial 20 : ℚ) := by
  have hd : (0 : ℚ) < (Nat.factorial 20 : ℚ) := by positivity
  rw [← Finset.sum_div, le_div_iff₀ hd]
  exact_mod_cast binary_len20_sum_ge

/-- Section 4 storage lower bound for binary length `20` at `3` bytes per class:
exceeds `3.5 TB` (`3.5 × 10^12` bytes). -/
theorem binary_len20_storage_lower_bound :
    (35 : ℚ) * 10 ^ 11 ≤
      3 * ∑ k ∈ Finset.Icc 1 10, (L2Formula 20 k : ℚ) / (Nat.factorial 20 : ℚ) := by
  have hd : (0 : ℚ) < (Nat.factorial 20 : ℚ) := by positivity
  rw [← Finset.sum_div, mul_div_assoc', le_div_iff₀ hd]
  exact_mod_cast binary_len20_storage_sum_ge

end BinaryMassFormula

end Papers.arxiv_2610_30561

