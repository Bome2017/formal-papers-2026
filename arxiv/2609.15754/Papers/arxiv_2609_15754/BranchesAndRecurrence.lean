module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Scheuerle, "Direct Generation of a
   Somos-4 Sequence from an Algebraic Generating Function", arXiv:2609.15754,
   https://arxiv.org/abs/2609.15754. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.PowerSeries.DFinite
public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Papers.arxiv_2609_15754.AlgebraicGF
public import Papers.arxiv_2609_15754.CompanionAndNonuniqueness

import Mathlib.Tactic.Positivity

/-!
# Algebraic Branches, Desingularization, Coefficient Recurrence, and D-Finiteness

Local branch analysis, desingularization, quadratic coefficient convolution recurrence, branch
uniqueness, algebraicity, and Stanley D-finiteness of the Somos-4 generating function from
Thomas Scheuerle's preprint *"Direct Generation of a Somos-4 Sequence from an Algebraic
Generating Function"* (`arXiv:2609.15754`), under standard Lean axioms.

## Main declarations

* `somosQuad_constantCoeff_eq`, `coeff_one_somosQuadEval_one_C`: origin double root and `m = 1`.
* `desingD`, `desingE`, `desingQuadEval`, `somosQuadEval_C_add_X_mul`,
  `first_coeff_factorization`: desingularized quadratic and first-coefficient slope selection.
* `somosSqrtDiscr`, `selectedStieltjesGF_eq_radical_branch`, `companion_radical_branch_quad`,
  `selectedStieltjesGF_rationalized_branch`, `somosAbsSqrtDiscr`,
  `nonuniform_sign_posSqrt_rat`, `nonuniform_sign_witnesses_rat`: explicit radical branches.
* `selfConvSeq`, `extZeroSeq`, `desingQuadEval_coeff_eq`, `desing_coeff_recurrence`,
  `eq_of_somosQuadEval_eq_zero`, `eq_selectedStieltjesGF_of_quadratic`: recurrence & uniqueness.
* `somosQuadPoly`, `desingQuadPoly`, `isAlgebraic_selectedStieltjesGF`,
  `isDFinite_selectedStieltjesGF`, `exists_pRecursive_selectedStieltjesGF`: algebraicity.
-/

public section

namespace Papers.arxiv_2609_15754

open scoped Polynomial PowerSeries

private lemma mul4_ne_zero_of_prod {R : Type*} [CommRing R]
    {a b c d : R} (h : a * b * c * d ≠ 0) : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 :=
  ⟨left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h)),
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h)),
    right_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

private lemma coeff_one_mul {R : Type*} [CommRing R] (f g : R⟦X⟧) :
    PowerSeries.coeff 1 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 1 g +
      PowerSeries.coeff 1 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one]

section CommRingTheory

variable {R : Type*} [CommRing R]

/-- At `z = 0`, `A_0 x^2 + B_0 x + C_0` collapses to `A_0 (x - l)^2`. -/
theorem somosQuad_constantCoeff_eq (l m r η τ x : R) :
    (somosPolyA l m r η τ).coeff 0 * x ^ 2 + (somosPolyB l m r η τ).coeff 0 * x +
      (somosPolyC l m r η τ).coeff 0 = (somosPolyA l m r η τ).coeff 0 * (x - l) ^ 2 := by
  simp only [coeff_zero_somosPolyA, coeff_zero_somosPolyB, coeff_zero_somosPolyC]; ring

/-- Constant coefficient of `somosQuadEval l m r η τ Y` is `A_0 * (constantCoeff Y - l) ^ 2`. -/
theorem constantCoeff_somosQuadEval (l m r η τ : R) (Y : R⟦X⟧) :
    PowerSeries.constantCoeff (somosQuadEval l m r η τ Y) =
      (somosPolyA l m r η τ).coeff 0 * (PowerSeries.constantCoeff Y - l) ^ 2 := by
  rw [somosQuadEval_def]; simp only [map_add, map_mul, map_pow, Polynomial.constantCoeff_coe]
  exact somosQuad_constantCoeff_eq l m r η τ (PowerSeries.constantCoeff Y)

/-- Partial `X`-derivative of `A_0 X^2 + B_0 X + C_0` vanishes at `X = l`: `2 A_0 l + B_0 = 0`. -/
theorem vanishing_derivative_at_origin (l m r η τ : R) :
    2 * (somosPolyA l m r η τ).coeff 0 * l + (somosPolyB l m r η τ).coeff 0 = 0 := by
  simp only [coeff_zero_somosPolyA, coeff_zero_somosPolyB]; ring

/-- At `m = 1`, the constant coefficient of `somosPolyA` vanishes. -/
theorem coeff_zero_somosPolyA_one (l r η τ : R) : (somosPolyA l 1 r η τ).coeff 0 = 0 := by simp
/-- At `m = 1`, the constant coefficient of `somosPolyB` vanishes. -/
theorem coeff_zero_somosPolyB_one (l r η τ : R) : (somosPolyB l 1 r η τ).coeff 0 = 0 := by simp
/-- At `m = 1`, the constant coefficient of `somosPolyC` vanishes. -/
theorem coeff_zero_somosPolyC_one (l r η τ : R) : (somosPolyC l 1 r η τ).coeff 0 = 0 := by simp

/-- At `m = 1`, the constant coefficient of `somosQuadEval l 1 r η τ Y` vanishes identically. -/
theorem constantCoeff_somosQuadEval_one (l r η τ : R) (Y : R⟦X⟧) :
    PowerSeries.constantCoeff (somosQuadEval l 1 r η τ Y) = 0 := by
  rw [constantCoeff_somosQuadEval, coeff_zero_somosPolyA_one, zero_mul]

/-- At `m = 1`, `coeff 1 (somosQuadEval l 1 r η τ (C x))` factors over `x`. -/
theorem coeff_one_somosQuadEval_one_C (l r η τ x : R) :
    PowerSeries.coeff 1 (somosQuadEval l 1 r η τ (PowerSeries.C x)) =
      l * r ^ 2 * (x - l) * ((l * r + τ - η) * x - l * (l * r + τ)) := by
  rw [somosQuadEval_def, ← map_pow PowerSeries.C]
  simp only [map_add, PowerSeries.coeff_mul_C, Polynomial.coeff_coe, coeff_one_somosPolyA,
    coeff_one_somosPolyB, coeff_one_somosPolyC]
  ring

/-- Roots of the cancelled `m = 1` constant-term quadratic over a field `F`. -/
theorem coeff_one_somosQuadEval_one_C_eq_zero_iff {F : Type*} [Field F] {l r η τ x : F}
    (hl : l ≠ 0) (hr : r ≠ 0) (hden : l * r + τ - η ≠ 0) :
    PowerSeries.coeff 1 (somosQuadEval l 1 r η τ (PowerSeries.C x)) = 0 ↔
      x = l ∨ x = l * (l * r + τ) / (l * r + τ - η) := by
  rw [coeff_one_somosQuadEval_one_C, mul_assoc (l * r ^ 2), mul_eq_zero,
    or_iff_right (mul_ne_zero hl (pow_ne_zero 2 hr)), mul_eq_zero, sub_eq_zero, sub_eq_zero]
  exact or_congr_right ⟨fun h ↦ eq_div_of_mul_eq hden (by linear_combination h),
    fun h ↦ by rw [h, mul_div_cancel₀ _ hden]⟩

/-- Constant term of any solution `Y` to `somosQuadEval l 1 r η τ Y = 0` over `F`. -/
theorem constantCoeff_eq_of_somosQuadEval_one_eq_zero {F : Type*} [Field F] {l r η τ : F}
    (hl : l ≠ 0) (hr : r ≠ 0) (hden : l * r + τ - η ≠ 0) {Y : F⟦X⟧}
    (hY : somosQuadEval l 1 r η τ Y = 0) : PowerSeries.constantCoeff Y = l ∨
      PowerSeries.constantCoeff Y = l * (l * r + τ) / (l * r + τ - η) := by
  rw [← coeff_one_somosQuadEval_one_C_eq_zero_iff hl hr hden]
  have h1 : PowerSeries.coeff 1 (somosQuadEval l 1 r η τ Y) = 0 := by rw [hY, map_zero]
  rw [← h1, somosQuadEval_def, somosQuadEval_def, ← map_pow PowerSeries.C]
  simp only [map_add, coeff_one_mul, PowerSeries.coeff_mul_C, Polynomial.coeff_coe,
    coeff_zero_somosPolyA_one, coeff_zero_somosPolyB_one, zero_mul, zero_add,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_C, map_pow]

/-- Linear desingularized coefficient `D_j = 2 l A_j + B_j`. -/
noncomputable def desingD (l m r η τ : R) (j : ℕ) : R :=
  2 * l * (somosPolyA l m r η τ).coeff j + (somosPolyB l m r η τ).coeff j

/-- Definitional expansion of `desingD`. -/
theorem desingD_def (l m r η τ : R) (j : ℕ) : desingD l m r η τ j =
    2 * l * (somosPolyA l m r η τ).coeff j + (somosPolyB l m r η τ).coeff j := by rfl

/-- Constant desingularized coefficient `E_j = l^2 A_j + l B_j + C_j`. -/
noncomputable def desingE (l m r η τ : R) (j : ℕ) : R :=
  l ^ 2 * (somosPolyA l m r η τ).coeff j + l * (somosPolyB l m r η τ).coeff j +
    (somosPolyC l m r η τ).coeff j

/-- Definitional expansion of `desingE`. -/
theorem desingE_def (l m r η τ : R) (j : ℕ) : desingE l m r η τ j =
    l ^ 2 * (somosPolyA l m r η τ).coeff j + l * (somosPolyB l m r η τ).coeff j +
      (somosPolyC l m r η τ).coeff j := by rfl

/-- Double-root vanishing `D_0 = 0`. -/
@[simp, grind =] theorem desingD_zero (l m r η τ : R) : desingD l m r η τ 0 = 0 := by
  rw [desingD_def, coeff_zero_somosPolyA, coeff_zero_somosPolyB]; ring

/-- Double-root vanishing `E_0 = 0`. -/
@[simp, grind =] theorem desingE_zero (l m r η τ : R) : desingE l m r η τ 0 = 0 := by
  rw [desingE_def, coeff_zero_somosPolyA, coeff_zero_somosPolyB, coeff_zero_somosPolyC]; ring

/-- Compatibility vanishing `E_1 = 0`. -/
@[simp, grind =] theorem desingE_one (l m r η τ : R) : desingE l m r η τ 1 = 0 := by
  rw [desingE_def, coeff_one_somosPolyA, coeff_one_somosPolyB, coeff_one_somosPolyC]; ring

/-- Closed form `D_1 = -l^2 η m (2 m - 1) r^2`. -/
theorem desingD_one (l m r η τ : R) :
    desingD l m r η τ 1 = -l ^ 2 * η * m * (2 * m - 1) * r ^ 2 := by
  rw [desingD_def, coeff_one_somosPolyA, coeff_one_somosPolyB]; ring

/-- Closed form `E_2 = l^2 η m^2 r^3`. -/
theorem desingE_two (l m r η τ : R) : desingE l m r η τ 2 = l ^ 2 * η * m ^ 2 * r ^ 3 := by
  rw [desingE_def, coeff_two_somosPolyA, coeff_two_somosPolyB, coeff_two_somosPolyC]; ring

/-- Vanishing of `desingD l m r η τ j` for `j > 3`. -/
theorem desingD_of_three_lt (l m r η τ : R) {j : ℕ} (hj : 3 < j) : desingD l m r η τ j = 0 := by
  rw [desingD_def, coeff_of_three_lt_somosPolyA _ _ _ _ _ hj,
    coeff_of_three_lt_somosPolyB _ _ _ _ _ hj]; ring

/-- Vanishing of `desingE l m r η τ j` for `j > 3`. -/
theorem desingE_of_three_lt (l m r η τ : R) {j : ℕ} (hj : 3 < j) : desingE l m r η τ j = 0 := by
  rw [desingE_def, coeff_of_three_lt_somosPolyA _ _ _ _ _ hj,
    coeff_of_three_lt_somosPolyB _ _ _ _ _ hj, coeff_of_three_lt_somosPolyC _ _ _ _ _ hj]; ring

/-- Desingularized quadratic `A(X) F^2 + (D_1 + D_2 X + D_3 X^2) F + (E_2 + E_3 X)` in `R⟦X⟧`. -/
noncomputable def desingQuadEval (l m r η τ : R) (F_ser : R⟦X⟧) : R⟦X⟧ :=
  (somosPolyA l m r η τ : R⟦X⟧) * F_ser ^ 2 +
    (PowerSeries.C (desingD l m r η τ 1) + PowerSeries.C (desingD l m r η τ 2) * PowerSeries.X +
      PowerSeries.C (desingD l m r η τ 3) * PowerSeries.X ^ 2) * F_ser +
    (PowerSeries.C (desingE l m r η τ 2) + PowerSeries.C (desingE l m r η τ 3) * PowerSeries.X)

/-- Definitional expansion of `desingQuadEval`. -/
theorem desingQuadEval_def (l m r η τ : R) (F_ser : R⟦X⟧) : desingQuadEval l m r η τ F_ser =
    (somosPolyA l m r η τ : R⟦X⟧) * F_ser ^ 2 +
      (PowerSeries.C (desingD l m r η τ 1) + PowerSeries.C (desingD l m r η τ 2) * PowerSeries.X +
        PowerSeries.C (desingD l m r η τ 3) * PowerSeries.X ^ 2) * F_ser +
      (PowerSeries.C (desingE l m r η τ 2) +
        PowerSeries.C (desingE l m r η τ 3) * PowerSeries.X) := by rfl

private lemma poly_coe_eq_of_natDegree_le_three (p : R[X]) (hp : p.natDegree ≤ 3) :
    (p : R⟦X⟧) = PowerSeries.C (p.coeff 0) + PowerSeries.C (p.coeff 1) * PowerSeries.X +
      PowerSeries.C (p.coeff 2) * PowerSeries.X ^ 2 +
      PowerSeries.C (p.coeff 3) * PowerSeries.X ^ 3 := by
  ext q; rcases q with _ | _ | _ | _ | q
  · simp
  · simp [PowerSeries.coeff_X_pow]
  · simp [PowerSeries.coeff_X_pow]
  · simp [PowerSeries.coeff_X_pow]
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < q + 4)]

/-- Substitution identity `somosQuadEval l m r η τ (C l + X * F) = X^2 * desingQuadEval`. -/
theorem somosQuadEval_C_add_X_mul (l m r η τ : R) (F_ser : R⟦X⟧) :
    somosQuadEval l m r η τ (PowerSeries.C l + PowerSeries.X * F_ser) =
      PowerSeries.X ^ 2 * desingQuadEval l m r η τ F_ser := by
  have hD0 : PowerSeries.C (desingD l m r η τ 0) = 0 := by rw [desingD_zero, map_zero]
  have hE0 : PowerSeries.C (desingE l m r η τ 0) = 0 := by rw [desingE_zero, map_zero]
  have hE1 : PowerSeries.C (desingE l m r η τ 1) = 0 := by rw [desingE_one, map_zero]
  rw [somosQuadEval_def, desingQuadEval_def,
    poly_coe_eq_of_natDegree_le_three _ (natDegree_somosPolyA_le l m r η τ),
    poly_coe_eq_of_natDegree_le_three _ (natDegree_somosPolyB_le l m r η τ),
    poly_coe_eq_of_natDegree_le_three _
      ((natDegree_somosPolyC_le l m r η τ).trans (by omega))]
  simp only [desingD_def, desingE_def, map_add, map_mul, map_pow, map_ofNat] at hD0 hE0 hE1 ⊢
  linear_combination hE0 + PowerSeries.X * hE1 + PowerSeries.X * F_ser * hD0

/-- Desingularized equivalence `somosQuadEval (C l + X * F) = 0 ↔ desingQuadEval F = 0`. -/
theorem somosQuadEval_C_add_X_mul_eq_zero_iff (l m r η τ : R) (F_ser : R⟦X⟧) :
    somosQuadEval l m r η τ (PowerSeries.C l + PowerSeries.X * F_ser) = 0 ↔
      desingQuadEval l m r η τ F_ser = 0 := by
  rw [somosQuadEval_C_add_X_mul]; nth_rw 1 [← mul_zero (PowerSeries.X ^ 2)]
  exact PowerSeries.X_pow_mul_inj

/-- Factorization `A_0 f_0^2 + D_1 f_0 + E_2 = l^2 η m r (f_0 - r) ((m - 1) f_0 - m r)`. -/
theorem first_coeff_factorization (l m r η τ f₀ : R) :
    (somosPolyA l m r η τ).coeff 0 * f₀ ^ 2 + desingD l m r η τ 1 * f₀ + desingE l m r η τ 2 =
      l ^ 2 * η * m * r * (f₀ - r) * ((m - 1) * f₀ - m * r) := by
  rw [coeff_zero_somosPolyA, desingD_one, desingE_two]; ring

/-- Selected-branch nondegeneracy denominator `2 A_0 r + D_1 = -l^2 η m r^2`. -/
theorem selected_branch_denominator (l m r η τ : R) :
    2 * (somosPolyA l m r η τ).coeff 0 * r + desingD l m r η τ 1 = -l ^ 2 * η * m * r ^ 2 := by
  rw [coeff_zero_somosPolyA, desingD_one]; ring

/-- Branch discriminant identity `(2 A_0 r + D_1)^2 = D_1^2 - 4 A_0 E_2`. -/
theorem branch_discriminant (l m r η τ : R) :
    (2 * (somosPolyA l m r η τ).coeff 0 * r + desingD l m r η τ 1) ^ 2 =
      desingD l m r η τ 1 ^ 2 - 4 * (somosPolyA l m r η τ).coeff 0 * desingE l m r η τ 2 := by
  rw [coeff_zero_somosPolyA, desingD_one, desingE_two]; ring

/-- Self-convolution sequence `U_q = ∑_{k=0}^q f_k f_{q-k}`. -/
def selfConvSeq (f : ℕ → R) (q : ℕ) : R := ∑ k ∈ Finset.range (q + 1), f k * f (q - k)

/-- Definitional expansion of `selfConvSeq`. -/
theorem selfConvSeq_def (f : ℕ → R) (q : ℕ) :
    selfConvSeq f q = ∑ k ∈ Finset.range (q + 1), f k * f (q - k) := by rfl

/-- Zero-extended sequence on `ℤ`: equals `u z.toNat` for `0 ≤ z` and `0` for `z < 0`. -/
def extZeroSeq {S : Type*} [Zero S] (u : ℕ → S) (z : ℤ) : S := if 0 ≤ z then u z.toNat else 0

/-- Definitional expansion of `extZeroSeq`. -/
theorem extZeroSeq_def {S : Type*} [Zero S] (u : ℕ → S) (z : ℤ) :
    extZeroSeq u z = if 0 ≤ z then u z.toNat else 0 := by rfl

/-- Zero-extended sequence on a natural cast `n : ℤ` agrees with `u n`. -/
@[simp] theorem extZeroSeq_natCast {S : Type*} [Zero S] (u : ℕ → S) (n : ℕ) :
    extZeroSeq u (n : ℤ) = u n := by
  rw [extZeroSeq_def, ite_eq_left_iff.mpr (fun h ↦ absurd (Int.natCast_nonneg n) h),
    Int.toNat_natCast]

/-- Zero-extended sequence at `0 : ℤ` equals `u 0`. -/
@[simp] theorem extZeroSeq_zero {S : Type*} [Zero S] (u : ℕ → S) : extZeroSeq u 0 = u 0 :=
  extZeroSeq_natCast u 0

/-- Zero-extended sequence at `1 : ℤ` equals `u 1`. -/
@[simp] theorem extZeroSeq_one {S : Type*} [Zero S] (u : ℕ → S) : extZeroSeq u 1 = u 1 :=
  extZeroSeq_natCast u 1

/-- Zero-extended sequence vanishes at negative integers. -/
@[simp] theorem extZeroSeq_of_neg {S : Type*} [Zero S] (u : ℕ → S) {z : ℤ} (hz : z < 0) :
    extZeroSeq u z = 0 := by
  rw [extZeroSeq_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hz))]

private lemma extZeroSeq_natCast_sub {S : Type*} [Zero S] (u : ℕ → S) (q j : ℕ) :
    extZeroSeq u ((q : ℤ) - j) = if j ≤ q then u (q - j) else 0 := by
  by_cases hj : j ≤ q
  · rw [extZeroSeq_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : (0 : ℤ) ≤ q - j) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]; congr 1; omega
  · rw [extZeroSeq_of_neg u (by omega), ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]

/-- Coefficient extraction of `F_ser ^ 2` equals `selfConvSeq`. -/
theorem coeff_sq_eq_selfConvSeq (F_ser : R⟦X⟧) (q : ℕ) :
    PowerSeries.coeff q (F_ser ^ 2) = selfConvSeq (fun k ↦ PowerSeries.coeff k F_ser) q := by
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    selfConvSeq_def]

/-- Splitting `selfConvSeq f q` for `q ≥ 1` into `2 f_0 f_q + ∑_{k=1}^{q-1} f_k f_{q-k}`. -/
theorem selfConvSeq_split (f : ℕ → R) {q : ℕ} (hq : 1 ≤ q) :
    selfConvSeq f q = 2 * f 0 * f q + ∑ k ∈ Finset.Ico 1 q, f k * f (q - k) := by
  rw [selfConvSeq_def, Finset.sum_range_succ, Nat.sub_self, ← Nat.Ico_zero_eq_range,
    Finset.sum_eq_sum_Ico_succ_bot hq, Nat.sub_zero]; ring

private lemma coeff_C_mul_X_pow_mul (a : R) (j : ℕ) (S : R⟦X⟧) (q : ℕ) :
    PowerSeries.coeff q (PowerSeries.C a * PowerSeries.X ^ j * S) =
      a * extZeroSeq (fun k ↦ PowerSeries.coeff k S) ((q : ℤ) - j) := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', extZeroSeq_natCast_sub]

private lemma coeff_C_mul_X_mul (a : R) (S : R⟦X⟧) (q : ℕ) :
    PowerSeries.coeff q (PowerSeries.C a * PowerSeries.X * S) =
      a * extZeroSeq (fun k ↦ PowerSeries.coeff k S) ((q : ℤ) - 1) := by
  simpa using coeff_C_mul_X_pow_mul a 1 S q

/-- Convolution formula for coefficient `q` of `desingQuadEval l m r η τ (PowerSeries.mk f)`. -/
theorem desingQuadEval_coeff_eq (l m r η τ : R) (f : ℕ → R) (q : ℕ) :
    PowerSeries.coeff q (desingQuadEval l m r η τ (PowerSeries.mk f)) =
      (∑ j ∈ Finset.range 4,
          (somosPolyA l m r η τ).coeff j * extZeroSeq (selfConvSeq f) ((q : ℤ) - j)) +
        desingD l m r η τ 1 * f q + desingD l m r η τ 2 * extZeroSeq f ((q : ℤ) - 1) +
        desingD l m r η τ 3 * extZeroSeq f ((q : ℤ) - 2) + desingE l m r η τ (q + 2) := by
  rw [desingQuadEval_def, poly_coe_eq_of_natDegree_le_three _ (natDegree_somosPolyA_le l m r η τ)]
  simp only [add_mul, map_add, PowerSeries.coeff_C_mul, coeff_C_mul_X_mul, coeff_C_mul_X_pow_mul,
    coeff_sq_eq_selfConvSeq, PowerSeries.coeff_mk, Finset.sum_range_succ]
  rcases q with _ | _ | q
  · simp [PowerSeries.coeff_C, PowerSeries.coeff_X]
  · simp [PowerSeries.coeff_X]; ring
  · have hE : desingE l m r η τ (q + 4) = 0 := desingE_of_three_lt l m r η τ (by omega)
    simp only [Nat.cast_zero, sub_zero, extZeroSeq_natCast, Nat.cast_one, Nat.cast_ofNat,
      PowerSeries.coeff_C, PowerSeries.coeff_X, show q + 2 ≠ 0 by omega,
      show q + 2 ≠ 1 by omega, ite_false, mul_zero, add_zero, hE]
    ring

end CommRingTheory

section FieldTheory

variable {F : Type*} [Field F]

/-- Possible constant terms `r` and `m r / (m - 1)` of any root of `desingQuadEval`. -/
theorem constantCoeff_desingQuadEval_eq_zero_roots {l m r η τ : F} (hne : l * η * m * r ≠ 0)
    {F_ser : F⟦X⟧} (hF : desingQuadEval l m r η τ F_ser = 0) :
    PowerSeries.constantCoeff F_ser = r ∨
      (m - 1) * PowerSeries.constantCoeff F_ser = m * r := by
  obtain ⟨hl, hη, hm, hr⟩ := mul4_ne_zero_of_prod hne
  have h0 := congrArg PowerSeries.constantCoeff hF
  simp only [desingQuadEval_def, map_zero, map_add, map_mul, map_pow, PowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_X, mul_zero, add_zero, zero_pow (by omega : 2 ≠ 0),
    Polynomial.constantCoeff_coe, first_coeff_factorization] at h0
  have hpref : l ^ 2 * η * m * r ≠ 0 := by simp [hl, hη, hm, hr]
  rwa [mul_assoc (l ^ 2 * η * m * r), mul_eq_zero, or_iff_right hpref, mul_eq_zero,
    sub_eq_zero, sub_eq_zero] at h0

/-- Canonical formal square root of `somosPolyDiscr l m r η τ`. -/
noncomputable def somosSqrtDiscr [Invertible (2 : F)] (l m r η τ : F) : F⟦X⟧ :=
  PowerSeries.C (l ^ 2 * η * m * r ^ 2) * PowerSeries.X * PowerSeries.posSqrt
    ((((1 - Polynomial.C (somosInvariantJ l m r η τ) * Polynomial.X +
      Polynomial.C τ * Polynomial.X ^ 2) ^ 2 - 4 * Polynomial.X ^ 3 : F[X]) : F⟦X⟧))

/-- Definitional expansion of `somosSqrtDiscr`. -/
theorem somosSqrtDiscr_def [Invertible (2 : F)] (l m r η τ : F) : somosSqrtDiscr l m r η τ =
    PowerSeries.C (l ^ 2 * η * m * r ^ 2) * PowerSeries.X * PowerSeries.posSqrt
      ((((1 - Polynomial.C (somosInvariantJ l m r η τ) * Polynomial.X +
        Polynomial.C τ * Polynomial.X ^ 2) ^ 2 - 4 * Polynomial.X ^ 3 : F[X]) : F⟦X⟧)) := by
  rfl

private lemma constantCoeff_discrFactor_eq_one (J τ : F) : PowerSeries.constantCoeff
    ((((1 - Polynomial.C J * Polynomial.X + Polynomial.C τ * Polynomial.X ^ 2) ^ 2 -
      4 * Polynomial.X ^ 3 : F[X]) : F⟦X⟧)) = 1 := by
  rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]; simp

private lemma poly_coe_four : ((4 : F[X]) : F⟦X⟧) = 4 := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_ofNat]

/-- Squaring `somosSqrtDiscr l m r η τ` recovers `(somosPolyDiscr l m r η τ : F⟦X⟧)`. -/
theorem somosSqrtDiscr_sq [Invertible (2 : F)] {l m r η τ : F}
    (hl : l ≠ 0) (hm : m ≠ 0) (hr : r ≠ 0) (hη : η ≠ 0) :
    somosSqrtDiscr l m r η τ ^ 2 = (somosPolyDiscr l m r η τ : F⟦X⟧) := by
  rw [somosSqrtDiscr_def, mul_pow,
    PowerSeries.posSqrt_sq (constantCoeff_discrFactor_eq_one (somosInvariantJ l m r η τ) τ),
    somosPoly_discriminant_factorization hl hm hr hη]
  simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_add,
    Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X, poly_coe_four]

/-- Constant coefficient of `somosSqrtDiscr l m r η τ` vanishes. -/
@[simp] theorem constantCoeff_somosSqrtDiscr [Invertible (2 : F)] (l m r η τ : F) :
    PowerSeries.constantCoeff (somosSqrtDiscr l m r η τ) = 0 := by rw [somosSqrtDiscr_def]; simp

/-- Linear coefficient of `somosSqrtDiscr l m r η τ` equals `l^2 η m r^2`. -/
@[simp] theorem coeff_one_somosSqrtDiscr [Invertible (2 : F)] (l m r η τ : F) :
    PowerSeries.coeff 1 (somosSqrtDiscr l m r η τ) = l ^ 2 * η * m * r ^ 2 := by
  rw [somosSqrtDiscr_def, mul_assoc (PowerSeries.C _), PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_posSqrt, mul_one]

/-- Branch sign selection for any root `G` of `somosQuadEval` with `(g_0, g_1) = (l, r)`. -/
theorem two_mul_somosPolyA_mul_add_B_eq_neg_somosSqrtDiscr [Invertible (2 : F)] {l m r η τ : F}
    (hl : l ≠ 0) (hm : m ≠ 0) (hr : r ≠ 0) (hη : η ≠ 0) {G : F⟦X⟧}
    (hquad : somosQuadEval l m r η τ G = 0) (hg0 : PowerSeries.coeff 0 G = l)
    (hg1 : PowerSeries.coeff 1 G = r) : 2 * (somosPolyA l m r η τ : F⟦X⟧) * G +
      (somosPolyB l m r η τ : F⟦X⟧) = -somosSqrtDiscr l m r η τ := by
  have hsq : (2 * (somosPolyA l m r η τ : F⟦X⟧) * G + (somosPolyB l m r η τ : F⟦X⟧)) ^ 2 =
      somosSqrtDiscr l m r η τ ^ 2 := by
    rw [somosSqrtDiscr_sq hl hm hr hη, somosPolyDiscr_def]
    simp only [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_mul, poly_coe_four]
    rw [somosQuadEval_def] at hquad
    linear_combination 4 * (somosPolyA l m r η τ : F⟦X⟧) * hquad
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left fun hpos ↦ ?_
  have h1 := congrArg (PowerSeries.coeff 1) hpos
  rw [coeff_one_somosSqrtDiscr, map_add, mul_assoc (2 : F⟦X⟧),
    ← map_ofNat (PowerSeries.C : F →+* F⟦X⟧), PowerSeries.coeff_C_mul, coeff_one_mul,
    Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_coe, hg0, hg1,
    coeff_zero_somosPolyA, coeff_one_somosPolyA, coeff_one_somosPolyB] at h1
  exact (mul_eq_zero.mp (by linear_combination -h1 : 2 * (l ^ 2 * η * m * r ^ 2) = 0)).elim
    (Invertible.ne_zero 2) (by simp [hl, hη, hm, hr])

/-- Sign selection on the selected Stieltjes branch: `2 A(X) G(X) + B(X) = -somosSqrtDiscr`. -/
theorem two_mul_somosPolyA_mul_selectedStieltjesGF_add_B [Invertible (2 : F)] {l m r η τ : F}
    (hc : ∀ k, somosStieltjesCoeff l m r η τ k ≠ 0) :
    2 * (somosPolyA l m r η τ : F⟦X⟧) * selectedStieltjesGF l m r η τ +
        (somosPolyB l m r η τ : F⟦X⟧) = -somosSqrtDiscr l m r η τ := by
  obtain ⟨hl, hm, hr, hη, _⟩ := params_ne_zero_of_somosStieltjesCoeff_ne_zero hc
  have hsel := selectedStieltjesGF_hankel_somos4 hc
  exact two_mul_somosPolyA_mul_add_B_eq_neg_somosSqrtDiscr hl hm hr hη
    (selectedStieltjesGF_quadratic hc) hsel.2.2.2.2.2.1 hsel.2.2.2.2.2.2

/-- When `m ≠ 1` and `l, m, r, η ≠ 0` (with `2` invertible), `2 A(X)` is a unit in `F⟦X⟧`. -/
theorem isUnit_two_mul_somosPolyA [Invertible (2 : F)] {l m r η τ : F}
    (hl : l ≠ 0) (hm : m ≠ 0) (hr : r ≠ 0) (hη : η ≠ 0) (hm1 : m ≠ 1) :
    IsUnit (2 * (somosPolyA l m r η τ : F⟦X⟧)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, map_ofNat, Polynomial.constantCoeff_coe,
    coeff_zero_somosPolyA]
  exact IsUnit.mk0 _ (by simp [Invertible.ne_zero (2 : F), hl, hη, hm, hr, sub_ne_zero.mpr hm1])

/-- Explicit radical branch (`m ≠ 1`): `selectedStieltjesGF = (-B - somosSqrtDiscr) * (2 A)⁻¹`. -/
theorem selectedStieltjesGF_eq_radical_branch [Invertible (2 : F)] {l m r η τ : F}
    (hc : ∀ k, somosStieltjesCoeff l m r η τ k ≠ 0) (hm1 : m ≠ 1) :
    IsUnit (2 * (somosPolyA l m r η τ : F⟦X⟧)) ∧ selectedStieltjesGF l m r η τ =
      (-(somosPolyB l m r η τ : F⟦X⟧) - somosSqrtDiscr l m r η τ) *
        (2 * (somosPolyA l m r η τ : F⟦X⟧))⁻¹ := by
  obtain ⟨hl, hm, hr, hη, _⟩ := params_ne_zero_of_somosStieltjesCoeff_ne_zero hc
  have hunit := isUnit_two_mul_somosPolyA (τ := τ) hl hm hr hη hm1
  have hinv : (2 * (somosPolyA l m r η τ : F⟦X⟧)) * (2 * (somosPolyA l m r η τ : F⟦X⟧))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (PowerSeries.isUnit_iff_constantCoeff.mp hunit).ne_zero
  refine ⟨hunit, ?_⟩
  linear_combination (2 * (somosPolyA l m r η τ : F⟦X⟧))⁻¹ *
    two_mul_somosPolyA_mul_selectedStieltjesGF_add_B (τ := τ) hc -
      selectedStieltjesGF l m r η τ * hinv

/-- Companion branch `(-B + somosSqrtDiscr) * (2 A)⁻¹` has `(g_0, g_1) = (l, m r / (m - 1))`. -/
theorem companion_radical_branch_quad [Invertible (2 : F)] {l m r η τ : F}
    (hl : l ≠ 0) (hm : m ≠ 0) (hr : r ≠ 0) (hη : η ≠ 0) (hm1 : m ≠ 1) :
    let Gc := (-(somosPolyB l m r η τ : F⟦X⟧) + somosSqrtDiscr l m r η τ) *
      (2 * (somosPolyA l m r η τ : F⟦X⟧))⁻¹
    somosQuadEval l m r η τ Gc = 0 ∧
      PowerSeries.coeff 0 Gc = l ∧ PowerSeries.coeff 1 Gc = m * r / (m - 1) := by
  intro Gc
  set U : F⟦X⟧ := 2 * (somosPolyA l m r η τ : F⟦X⟧)
  have hunit : IsUnit U := isUnit_two_mul_somosPolyA (τ := τ) hl hm hr hη hm1
  have hmul : U * Gc = -(somosPolyB l m r η τ : F⟦X⟧) + somosSqrtDiscr l m r η τ := by
    dsimp [Gc]; rw [mul_comm (_ + _), ← mul_assoc, PowerSeries.mul_inv_cancel _
      (PowerSeries.isUnit_iff_constantCoeff.mp hunit).ne_zero, one_mul]
  have hquad : somosQuadEval l m r η τ Gc = 0 := by
    have hsq : (U * Gc + (somosPolyB l m r η τ : F⟦X⟧)) ^ 2 =
        (somosPolyDiscr l m r η τ : F⟦X⟧) := by
      rw [hmul, neg_add_cancel_comm]; exact somosSqrtDiscr_sq hl hm hr hη
    rw [somosPolyDiscr_def] at hsq
    simp only [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_mul, poly_coe_four] at hsq
    have h4A : 4 * (somosPolyA l m r η τ : F⟦X⟧) * somosQuadEval l m r η τ Gc = 0 := by
      rw [somosQuadEval_def]; dsimp [U] at hsq; linear_combination hsq
    have h2ne : (2 : F⟦X⟧) ≠ 0 := fun h0 ↦ Invertible.ne_zero (2 : F) <| by
      have h0' := congrArg PowerSeries.constantCoeff h0; rwa [map_ofNat, map_zero] at h0'
    rw [show 4 * (somosPolyA l m r η τ : F⟦X⟧) = 2 * U by dsimp [U]; ring] at h4A
    exact (mul_eq_zero.mp h4A).resolve_left (mul_ne_zero h2ne hunit.ne_zero)
  have h2A0 : 2 * (l ^ 2 * η * m * (m - 1) * r) ≠ 0 := by
    simp [Invertible.ne_zero (2 : F), hl, hη, hm, hr, sub_ne_zero.mpr hm1]
  have hg0 : PowerSeries.coeff 0 Gc = l := by
    have h0 := congrArg PowerSeries.constantCoeff hmul
    simp only [U, map_mul, map_add, map_neg, map_ofNat, constantCoeff_somosSqrtDiscr, add_zero,
      Polynomial.constantCoeff_coe, coeff_zero_somosPolyA, coeff_zero_somosPolyB] at h0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0
    exact mul_left_cancel₀ h2A0 (by linear_combination h0)
  have hg1 : PowerSeries.coeff 1 Gc = m * r / (m - 1) := by
    have h1 := congrArg (PowerSeries.coeff 1) hmul
    rw [map_add, map_neg, coeff_one_somosSqrtDiscr,
      show U = PowerSeries.C 2 * (somosPolyA l m r η τ : F⟦X⟧) by dsimp [U]; rw [map_ofNat],
      mul_assoc (PowerSeries.C 2), PowerSeries.coeff_C_mul, coeff_one_mul, Polynomial.coeff_coe,
      Polynomial.coeff_coe, Polynomial.coeff_coe, hg0, coeff_zero_somosPolyA,
      coeff_one_somosPolyA, coeff_one_somosPolyB] at h1
    exact eq_div_of_mul_eq (sub_ne_zero.mpr hm1)
      (mul_left_cancel₀ h2A0 (by linear_combination (m - 1) * h1))
  exact ⟨hquad, hg0, hg1⟩

/-- Rationalized branch identity (valid even when `m = 1`): `G * (B - somosSqrtDiscr) = -2 C`. -/
theorem selectedStieltjesGF_rationalized_branch [Invertible (2 : F)] {l m r η τ : F}
    (hc : ∀ k, somosStieltjesCoeff l m r η τ k ≠ 0) :
    selectedStieltjesGF l m r η τ *
        ((somosPolyB l m r η τ : F⟦X⟧) - somosSqrtDiscr l m r η τ) =
      -2 * (somosPolyC l m r η τ : F⟦X⟧) := by
  have hq := selectedStieltjesGF_quadratic hc; rw [somosQuadEval_def] at hq
  linear_combination 2 * hq -
    selectedStieltjesGF l m r η τ * two_mul_somosPolyA_mul_selectedStieltjesGF_add_B (τ := τ) hc

/-- Rational discriminant square root normalized by `|l^2 η m r^2|`. -/
noncomputable def somosAbsSqrtDiscr (l m r η τ : ℚ) : ℚ⟦X⟧ :=
  PowerSeries.C |l ^ 2 * η * m * r ^ 2| * PowerSeries.X * PowerSeries.posSqrt
    ((((1 - Polynomial.C (somosInvariantJ l m r η τ) * Polynomial.X +
      Polynomial.C τ * Polynomial.X ^ 2) ^ 2 - 4 * Polynomial.X ^ 3 : ℚ[X]) : ℚ⟦X⟧))

/-- Definitional expansion of `somosAbsSqrtDiscr`. -/
theorem somosAbsSqrtDiscr_def (l m r η τ : ℚ) : somosAbsSqrtDiscr l m r η τ =
    PowerSeries.C |l ^ 2 * η * m * r ^ 2| * PowerSeries.X * PowerSeries.posSqrt
      ((((1 - Polynomial.C (somosInvariantJ l m r η τ) * Polynomial.X + Polynomial.C τ *
        Polynomial.X ^ 2) ^ 2 - 4 * Polynomial.X ^ 3 : ℚ[X]) : ℚ⟦X⟧)) := by rfl

/-- Sign non-uniformity over `ℚ` between `0 < η * m` (`-somosAbsSqrtDiscr`) and `η * m < 0`. -/
theorem nonuniform_sign_posSqrt_rat {l m r η τ : ℚ}
    (hc : ∀ k, somosStieltjesCoeff l m r η τ k ≠ 0) :
    somosAbsSqrtDiscr l m r η τ ^ 2 = (somosPolyDiscr l m r η τ : ℚ⟦X⟧) ∧
      (0 < η * m → 2 * (somosPolyA l m r η τ : ℚ⟦X⟧) * selectedStieltjesGF l m r η τ +
        (somosPolyB l m r η τ : ℚ⟦X⟧) = -somosAbsSqrtDiscr l m r η τ) ∧
      (η * m < 0 → 2 * (somosPolyA l m r η τ : ℚ⟦X⟧) * selectedStieltjesGF l m r η τ +
        (somosPolyB l m r η τ : ℚ⟦X⟧) = somosAbsSqrtDiscr l m r η τ) := by
  obtain ⟨hl, hm, hr, hη, _⟩ := params_ne_zero_of_somosStieltjesCoeff_ne_zero hc
  have hlin := two_mul_somosPolyA_mul_selectedStieltjesGF_add_B (τ := τ) hc
  refine ⟨?_, fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · rw [← somosSqrtDiscr_sq hl hm hr hη, somosAbsSqrtDiscr_def, somosSqrtDiscr_def]
    simp only [mul_pow, ← map_pow, sq_abs]
  · have hnn : 0 ≤ l ^ 2 * η * m * r ^ 2 := by
      rw [show l ^ 2 * η * m * r ^ 2 = l ^ 2 * r ^ 2 * (η * m) by ring]
      exact mul_nonneg (by positivity) hpos.le
    rw [show somosAbsSqrtDiscr l m r η τ = somosSqrtDiscr l m r η τ by
      simp [somosAbsSqrtDiscr_def, somosSqrtDiscr_def, abs_of_nonneg hnn], hlin]
  · have hnp : l ^ 2 * η * m * r ^ 2 ≤ 0 := by
      rw [show l ^ 2 * η * m * r ^ 2 = l ^ 2 * r ^ 2 * (η * m) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le
    have habs : somosAbsSqrtDiscr l m r η τ = -somosSqrtDiscr l m r η τ := by
      simp [somosAbsSqrtDiscr_def, somosSqrtDiscr_def, abs_of_nonpos hnp]
    rw [habs]; linear_combination hlin

/-- Explicit rational orbits witnessing both sign regimes `η * m > 0` and `η * m < 0`. -/
theorem nonuniform_sign_witnesses_rat :
    (∀ k, somosStieltjesCoeff (1 : ℚ) 1 1 1 2 k ≠ 0) ∧ (0 < (1 : ℚ) * 1) ∧
      (∀ k, somosStieltjesCoeff (1 : ℚ) (-1) 1 1 0 k ≠ 0) ∧ ((1 : ℚ) * (-1) < 0) := by
  have hc1 : ∀ k, somosStieltjesCoeff (1 : ℚ) 1 1 1 2 k ≠ 0 := fun k ↦
    (somosStieltjesCoeff_rat_pos zero_lt_one zero_lt_one zero_lt_one zero_lt_one
      (by norm_num) k).ne'
  have hc2_pm : ∀ k, somosStieltjesCoeff (1 : ℚ) (-1) 1 1 0 k = 1 ∨
      somosStieltjesCoeff (1 : ℚ) (-1) 1 1 0 k = -1 := by
    intro k; induction k using Nat.strong_induction_on with | _ k ih =>
    rcases k with _ | _ | _ | _ | _ | _ | j
    · exact Or.inl (somosStieltjesCoeff_zero _ _ _ _ _)
    · exact Or.inl (by simp [somosStieltjesCoeff_one])
    · exact Or.inr (by simp [somosStieltjesCoeff_two])
    · exact Or.inr (by simp [somosStieltjesCoeff_three])
    · exact Or.inr (by simp [somosStieltjesCoeff_four])
    · exact Or.inl (by simp [somosStieltjesCoeff_five])
    · rcases Nat.even_or_odd j with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · rw [show s + s + 6 = 2 * (s + 3) by omega, somosStieltjesCoeff_even (by omega)]
        rcases ih (2 * (s + 3) - 2) (by omega) with h1 | h1 <;>
          rcases ih (2 * (s + 3) - 1) (by omega) with h2 | h2 <;> simp [h1, h2]
      · rw [show 2 * s + 1 + 6 = 2 * (s + 3) + 1 by omega, somosStieltjesCoeff_odd (by omega)]
        simp only [zero_div, add_zero]; exact ih (2 * (s + 3) - 2) (by omega)
  exact ⟨hc1, by norm_num, fun k ↦ by rcases hc2_pm k with h | h <;> simp [h], by norm_num⟩

/-- Quadratic convolution recurrence for `f q` (`q ≥ 1`) when `2 A_0 r + D_1 ≠ 0`. -/
theorem desing_coeff_recurrence {l m r η τ : F} {f : ℕ → F}
    (hdeg : desingQuadEval l m r η τ (PowerSeries.mk f) = 0) (hf0 : f 0 = r)
    (hden : 2 * (somosPolyA l m r η τ).coeff 0 * r + desingD l m r η τ 1 ≠ 0)
    {q : ℕ} (hq : 1 ≤ q) :
    f q = -((somosPolyA l m r η τ).coeff 0 * ∑ k ∈ Finset.Ico 1 q, f k * f (q - k) +
        ∑ j ∈ Finset.Ico 1 4, (somosPolyA l m r η τ).coeff j *
          extZeroSeq (selfConvSeq f) ((q : ℤ) - j) +
        desingD l m r η τ 2 * extZeroSeq f ((q : ℤ) - 1) +
        desingD l m r η τ 3 * extZeroSeq f ((q : ℤ) - 2) + desingE l m r η τ (q + 2)) /
      (2 * (somosPolyA l m r η τ).coeff 0 * r + desingD l m r η τ 1) := by
  have hq0 := congrArg (PowerSeries.coeff q) hdeg
  rw [map_zero, desingQuadEval_coeff_eq, ← Nat.Ico_zero_eq_range,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < 4), Nat.cast_zero, sub_zero,
    extZeroSeq_natCast, selfConvSeq_split f hq, hf0] at hq0
  exact eq_div_of_mul_eq hden (by linear_combination hq0)

private lemma eq_of_desingQuadEval_eq_zero {l m r η τ : F}
    (hden : 2 * (somosPolyA l m r η τ).coeff 0 * r + desingD l m r η τ 1 ≠ 0)
    {F₁ F₂ : F⟦X⟧} (h1 : desingQuadEval l m r η τ F₁ = 0)
    (h2 : desingQuadEval l m r η τ F₂ = 0)
    (h1_0 : PowerSeries.coeff 0 F₁ = r) (h2_0 : PowerSeries.coeff 0 F₂ = r) : F₁ = F₂ := by
  let f₁ := fun k ↦ PowerSeries.coeff k F₁
  let f₂ := fun k ↦ PowerSeries.coeff k F₂
  have hmk1 : PowerSeries.mk f₁ = F₁ := by ext k; simp [f₁]
  have hmk2 : PowerSeries.mk f₂ = F₂ := by ext k; simp [f₂]
  rw [← hmk1] at h1; rw [← hmk2] at h2
  suffices ∀ q : ℕ, f₁ q = f₂ q by ext q; exact this q
  intro q; induction q using Nat.strong_induction_on with | _ q ih =>
  rcases q with _ | q
  · exact h1_0.trans h2_0.symm
  · rw [desing_coeff_recurrence h1 h1_0 hden (Nat.succ_pos q),
      desing_coeff_recurrence h2 h2_0 hden (Nat.succ_pos q)]
    have hext_conv : ∀ {j : ℕ}, 1 ≤ j → extZeroSeq (selfConvSeq f₁) (((q + 1 : ℕ) : ℤ) - j) =
        extZeroSeq (selfConvSeq f₂) (((q + 1 : ℕ) : ℤ) - j) := fun {j} hj ↦ by
      rw [extZeroSeq_natCast_sub, extZeroSeq_natCast_sub]; split_ifs
      · exact Finset.sum_congr rfl fun k hk ↦ by
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [ih k (by omega), ih (q + 1 - j - k) (by omega)]
      · rfl
    have hext_f : ∀ {j : ℕ}, 1 ≤ j → extZeroSeq f₁ (((q + 1 : ℕ) : ℤ) - j) =
        extZeroSeq f₂ (((q + 1 : ℕ) : ℤ) - j) := fun {j} hj ↦ by
      rw [extZeroSeq_natCast_sub, extZeroSeq_natCast_sub]; split_ifs <;>
        first | exact ih _ (by omega) | rfl
    have hself : ∑ k ∈ Finset.Ico 1 (q + 1), f₁ k * f₁ (q + 1 - k) =
        ∑ k ∈ Finset.Ico 1 (q + 1), f₂ k * f₂ (q + 1 - k) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hkm := Finset.mem_Ico.mp hk; rw [ih k hkm.2, ih (q + 1 - k) (by omega)]
    have hcsum : ∑ j ∈ Finset.Ico 1 4, (somosPolyA l m r η τ).coeff j *
          extZeroSeq (selfConvSeq f₁) (((q + 1 : ℕ) : ℤ) - j) =
        ∑ j ∈ Finset.Ico 1 4, (somosPolyA l m r η τ).coeff j *
          extZeroSeq (selfConvSeq f₂) (((q + 1 : ℕ) : ℤ) - j) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hext_conv (Finset.mem_Ico.mp hj).1]
    rw [hself, hcsum, show (1 : ℤ) = (1 : ℕ) by rfl, show (2 : ℤ) = (2 : ℕ) by rfl,
      hext_f (by omega : 1 ≤ 1), hext_f (by omega : 1 ≤ 2)]

private lemma selected_branch_den_ne_zero {l m r η τ : F} (hne : l * η * m * r ≠ 0) :
    2 * (somosPolyA l m r η τ).coeff 0 * r + desingD l m r η τ 1 ≠ 0 := by
  obtain ⟨hl, hη, hm, hr⟩ := mul4_ne_zero_of_prod hne; rw [selected_branch_denominator]
  simp [hl, hη, hm, hr]

/-- Uniqueness of the root of `somosQuadEval l m r η τ G = 0` with `(g_0, g_1) = (l, r)`. -/
theorem eq_of_somosQuadEval_eq_zero {l m r η τ : F} (hne : l * η * m * r ≠ 0) {G₁ G₂ : F⟦X⟧}
    (hq1 : somosQuadEval l m r η τ G₁ = 0) (hq2 : somosQuadEval l m r η τ G₂ = 0)
    (h10 : PowerSeries.coeff 0 G₁ = l) (h20 : PowerSeries.coeff 0 G₂ = l)
    (h11 : PowerSeries.coeff 1 G₁ = r) (h21 : PowerSeries.coeff 1 G₂ = r) : G₁ = G₂ := by
  have hG1 : PowerSeries.C l + PowerSeries.X * coeffTailSeries G₁ = G₁ := by
    nth_rw 1 [← h10]; exact (eq_C_add_X_mul_coeffTailSeries G₁).symm
  have hG2 : PowerSeries.C l + PowerSeries.X * coeffTailSeries G₂ = G₂ := by
    nth_rw 1 [← h20]; exact (eq_C_add_X_mul_coeffTailSeries G₂).symm
  have hd1 : desingQuadEval l m r η τ (coeffTailSeries G₁) = 0 := by
    rw [← somosQuadEval_C_add_X_mul_eq_zero_iff l m r η τ, hG1]; exact hq1
  have hd2 : desingQuadEval l m r η τ (coeffTailSeries G₂) = 0 := by
    rw [← somosQuadEval_C_add_X_mul_eq_zero_iff l m r η τ, hG2]; exact hq2
  rw [← hG1, ← hG2, eq_of_desingQuadEval_eq_zero (selected_branch_den_ne_zero hne) hd1 hd2
    (by simpa using h11) (by simpa using h21)]

/-- `selectedStieltjesGF` is the unique quadratic root with `(g_0, g_1) = (l, r)`. -/
theorem eq_selectedStieltjesGF_of_quadratic {l m r η τ : F}
    (hc : ∀ k, somosStieltjesCoeff l m r η τ k ≠ 0) {G' : F⟦X⟧}
    (hq : somosQuadEval l m r η τ G' = 0) (hg0 : PowerSeries.coeff 0 G' = l)
    (hg1 : PowerSeries.coeff 1 G' = r) : G' = selectedStieltjesGF l m r η τ := by
  obtain ⟨hl, hm, hr, hη, _⟩ := params_ne_zero_of_somosStieltjesCoeff_ne_zero hc
  have hsel := selectedStieltjesGF_hankel_somos4 hc
  exact eq_of_somosQuadEval_eq_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hl hη) hm) hr)
    hq (selectedStieltjesGF_quadratic hc) hg0 hsel.2.2.2.2.2.1 hg1 hsel.2.2.2.2.2.2

/-- Quadratic minimal-polynomial candidate `A(X) Y^2 + B(X) Y + C(X)` in `F[X][Y]`. -/
noncomputable def somosQuadPoly (l m r η τ : F) : (F[X])[X] :=
  Polynomial.C (somosPolyA l m r η τ) * Polynomial.X ^ 2 +
    Polynomial.C (somosPolyB l m r η τ) * Polynomial.X + Polynomial.C (somosPolyC l m r η τ)

/-- Definitional expansion of `somosQuadPoly`. -/
theorem somosQuadPoly_def (l m r η τ : F) : somosQuadPoly l m r η τ =
    Polynomial.C (somosPolyA l m r η τ) * Polynomial.X ^ 2 +
      Polynomial.C (somosPolyB l m r η τ) * Polynomial.X +
      Polynomial.C (somosPolyC l m r η τ) := by rfl

/-- Desingularized quadratic polynomial `A Y^2 + (D_1 + D_2 X + D_3 X^2) Y + (E_2 + E_3 X)`. -/
noncomputable def desingQuadPoly (l m r η τ : F) : (F[X])[X] :=
  Polynomial.C (somosPolyA l m r η τ) * Polynomial.X ^ 2 +
    Polynomial.C (Polynomial.C (desingD l m r η τ 1) + Polynomial.C (desingD l m r η τ 2) *
      Polynomial.X + Polynomial.C (desingD l m r η τ 3) * Polynomial.X ^ 2) * Polynomial.X +
    Polynomial.C (Polynomial.C (desingE l m r η τ 2) +
      Polynomial.C (desingE l m r η τ 3) * Polynomial.X)

/-- Definitional expansion of `desingQuadPoly`. -/
theorem desingQuadPoly_def (l m r η τ : F) : desingQuadPoly l m r η τ =
    Polynomial.C (somosPolyA l m r η τ) * Polynomial.X ^ 2 +
      Polynomial.C (Polynomial.C (desingD l m r η τ 1) + Polynomial.C (desingD l m r η τ 2) *
        Polynomial.X + Polynomial.C (desingD l m r η τ 3) * Polynomial.X ^ 2) * Polynomial.X +
      Polynomial.C (Polynomial.C (desingE l m r η τ 2) +
        Polynomial.C (desingE l m r η τ 3) * Polynomial.X) := by rfl

/-- Both `somosQuadPoly` and `desingQuadPoly` have `Y`-degree at most `2`. -/
theorem natDegree_quadPoly_le (l m r η τ : F) :
    (somosQuadPoly l m r η τ).natDegree ≤ 2 ∧ (desingQuadPoly l m r η τ).natDegree ≤ 2 :=
  ⟨by rw [somosQuadPoly_def]; compute_degree!, by rw [desingQuadPoly_def]; compute_degree!⟩

private lemma algebraMap_polynomial_eq_coe (p : F[X]) :
    algebraMap F[X] F⟦X⟧ p = (p : F⟦X⟧) := by
  rw [PowerSeries.algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id]; rfl

/-- Evaluating `somosQuadPoly` at `Y : F⟦X⟧` agrees with `somosQuadEval`. -/
theorem aeval_somosQuadPoly (l m r η τ : F) (Y : F⟦X⟧) :
    Polynomial.aeval Y (somosQuadPoly l m r η τ) = somosQuadEval l m r η τ Y := by
  rw [somosQuadPoly_def, somosQuadEval_def]
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    algebraMap_polynomial_eq_coe]

/-- Evaluating `desingQuadPoly` at `F_ser : F⟦X⟧` agrees with `desingQuadEval`. -/
theorem aeval_desingQuadPoly (l m r η τ : F) (F_ser : F⟦X⟧) :
    Polynomial.aeval F_ser (desingQuadPoly l m r η τ) = desingQuadEval l m r η τ F_ser := by
  rw [desingQuadPoly_def, desingQuadEval_def]
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    algebraMap_polynomial_eq_coe, Polynomial.coe_C, Polynomial.coe_X]

/-- Nonvanishing of `somosQuadPoly` and `desingQuadPoly` when `l * η * m * r ≠ 0`. -/
theorem quadPoly_ne_zero {l m r η τ : F} (hne : l * η * m * r ≠ 0) :
    somosQuadPoly l m r η τ ≠ 0 ∧ desingQuadPoly l m r η τ ≠ 0 := by
  have hden := selected_branch_den_ne_zero (τ := τ) (r := r) (l := l) (m := m) (η := η) hne
  refine ⟨fun h0 ↦ hden ?_, fun h0 ↦ hden ?_⟩
  · have h2 : somosPolyA l m r η τ = 0 := by
      simpa [somosQuadPoly_def, -map_add, -map_mul, -map_pow] using
        congrArg (fun p : (F[X])[X] ↦ p.coeff 2) h0
    have h1 : somosPolyB l m r η τ = 0 := by
      simpa [somosQuadPoly_def, -map_add, -map_mul, -map_pow] using
        congrArg (fun p : (F[X])[X] ↦ p.coeff 1) h0
    rw [desingD_def, h2, h1]; simp
  · have h2 : somosPolyA l m r η τ = 0 := by
      simpa [desingQuadPoly_def, -map_add, -map_mul, -map_pow] using
        congrArg (fun p : (F[X])[X] ↦ p.coeff 2) h0
    have h1 : desingD l m r η τ 1 = 0 := by
      simpa [desingQuadPoly_def, -map_add, -map_mul, -map_pow] using
        congrArg (fun p : (F[X])[X] ↦ (p.coeff 1).coeff 0) h0
    rw [h2, h1]; simp

/-- Algebraicity of `coeffTailSeries (selectedStieltjesGF l m r η τ)` over `F[X]`. -/
theorem isAlgebraic_coeffTailSeries_selectedStieltjesGF {l m r η τ : F}
    (hc : ∀ k, somosStieltjesCoeff l m r η τ k ≠ 0) :
    IsAlgebraic F[X] (coeffTailSeries (selectedStieltjesGF l m r η τ)) := by
  obtain ⟨hl, hm, hr, hη, _⟩ := params_ne_zero_of_somosStieltjesCoeff_ne_zero hc
  have hne : l * η * m * r ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hl hη) hm) hr
  have hg0 := (selectedStieltjesGF_hankel_somos4 hc).2.2.2.2.2.1
  have hG : PowerSeries.C l + PowerSeries.X * coeffTailSeries (selectedStieltjesGF l m r η τ) =
      selectedStieltjesGF l m r η τ := by
    nth_rw 1 [← hg0]; exact (eq_C_add_X_mul_coeffTailSeries _).symm
  have hdeg : desingQuadEval l m r η τ (coeffTailSeries (selectedStieltjesGF l m r η τ)) = 0 := by
    rw [← somosQuadEval_C_add_X_mul_eq_zero_iff l m r η τ, hG]
    exact selectedStieltjesGF_quadratic hc
  exact ⟨desingQuadPoly l m r η τ, (quadPoly_ne_zero hne).2,
    (aeval_desingQuadPoly l m r η τ _).trans hdeg⟩

/-- Algebraicity of the generating series `selectedStieltjesGF l m r η τ` over `F[X]`. -/
theorem isAlgebraic_selectedStieltjesGF {l m r η τ : F}
    (hc : ∀ k, somosStieltjesCoeff l m r η τ k ≠ 0) :
    IsAlgebraic F[X] (selectedStieltjesGF l m r η τ) := by
  obtain ⟨hl, hm, hr, hη, _⟩ := params_ne_zero_of_somosStieltjesCoeff_ne_zero hc
  exact ⟨somosQuadPoly l m r η τ,
    (quadPoly_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hl hη) hm) hr)).1,
    (aeval_somosQuadPoly l m r η τ _).trans (selectedStieltjesGF_quadratic hc)⟩

/-- D-finiteness of `coeffTailSeries (selectedStieltjesGF l m r η τ)` via Stanley's theorem. -/
theorem isDFinite_coeffTailSeries_selectedStieltjesGF {l m r η τ : F}
    (hc : ∀ k, somosStieltjesCoeff l m r η τ k ≠ 0) :
    PowerSeries.IsDFinite F (coeffTailSeries (selectedStieltjesGF l m r η τ)) :=
  PowerSeries.isDFinite_of_isAlgebraic (isAlgebraic_coeffTailSeries_selectedStieltjesGF hc)

/-- D-finiteness of `selectedStieltjesGF l m r η τ` via Stanley's theorem. -/
theorem isDFinite_selectedStieltjesGF {l m r η τ : F}
    (hc : ∀ k, somosStieltjesCoeff l m r η τ k ≠ 0) :
    PowerSeries.IsDFinite F (selectedStieltjesGF l m r η τ) :=
  PowerSeries.isDFinite_of_isAlgebraic (isAlgebraic_selectedStieltjesGF hc)

/-- Fixed-width P-recurrence for the shifted tail coefficients of `selectedStieltjesGF`. -/
theorem exists_pRecursive_coeffTail {l m r η τ : F}
    (hc : ∀ k, somosStieltjesCoeff l m r η τ k ≠ 0) :
    ∃ (d : ℕ) (p : Fin (d + 1) → F[X]), p (Fin.last d) ≠ 0 ∧
      ∀ n : ℕ, ∑ i, (p i).eval (n : F) •
        PowerSeries.coeff (n + i) (coeffTailSeries (selectedStieltjesGF l m r η τ)) = 0 :=
  PowerSeries.isDFinite_iff_pRecursive.mp (isDFinite_coeffTailSeries_selectedStieltjesGF hc)

/-- Fixed-width P-recurrence for the generating-series coefficients of `selectedStieltjesGF`. -/
theorem exists_pRecursive_selectedStieltjesGF {l m r η τ : F}
    (hc : ∀ k, somosStieltjesCoeff l m r η τ k ≠ 0) :
    ∃ (d : ℕ) (p : Fin (d + 1) → F[X]), p (Fin.last d) ≠ 0 ∧
      ∀ n : ℕ, ∑ i, (p i).eval (n : F) •
        PowerSeries.coeff (n + i) (selectedStieltjesGF l m r η τ) = 0 :=
  PowerSeries.isDFinite_iff_pRecursive.mp (isDFinite_selectedStieltjesGF hc)

end FieldTheory

end Papers.arxiv_2609_15754
