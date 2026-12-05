module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Xiong, "Sharp Euler-factor positivity
   for the BG-rank-refined five-core crank", arXiv:2610.28186v1, https://arxiv.org/abs/2610.28186v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28186.CommonTheta
public import Papers.arxiv_2610_28186.QuarticSlices
public import Papers.arxiv_2610_28186.LocalCertificates

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar Slices and Even Spectrum for the First Local Compensation Inequality

Formalization of Sections 9.1–9.2 of `arXiv:2610.28186`: the target series $L_1$, four-factor
kernel $R_1$, three scalar slices $R_0, g_+, g_-$, their slice reductions
(`eq:l1-slice-reduction`), and Lemma `lem:l1-even-spectrum` showing that $[x^3] R_0 = -1$ is the
unique negative coefficient of $R_0$.

All results are proved under standard Lean axioms.

## Main declarations

- `localL1`, `localL1_def`, `localL1_eq_kernelB_add`: the target series
  $\mathsf{B} + q^3 \mathsf{A}$.
- `localR1`, `localR1_def`, `localL1_eq_thetaS_mul`: four-factor kernel $R_1$ with $L_1 = X R_1$.
- `l1EvenSlice`, `l1OddPlus`, `l1OddMinus` and their `*_def` and `coeffU_localR1_*` slice
  reductions (`eq:l1-slice-reduction`).
- `coeff_l1EvenSlice_three`, `isNonnegZ_l1EvenSlice_add_X_cube`: Lemma `lem:l1-even-spectrum`.

## Source correspondence

- `bg_five_core_20261020.tex` (`arXiv:2610.28186`), Section 9:
  Equations `eq:l1-target`–`eq:l1-even-rational-bounds` and Lemma `lem:l1-even-spectrum`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_28186

open scoped BigOperators
open PowerSeries LaurentPolynomial Finset

/-! ### Section 9.1: The target series, four-factor kernel, and three scalar slices -/

/-- The first local compensation series (`eq:l1-target`):
$(X^3 Y^2 - q u X Y^4 + q^3 (u^{-1} X^5 - q X^3 Y^2)) / D$. -/
noncomputable def localL1 : SeriesUQ :=
  (thetaS ^ 3 * thetaSInv ^ 2 -
    PowerSeries.X * PowerSeries.C (LaurentPolynomial.T 1) * thetaS * thetaSInv ^ 4 +
    PowerSeries.X ^ 3 * (PowerSeries.C (LaurentPolynomial.T (-1)) * thetaS ^ 5 -
      PowerSeries.X * thetaS ^ 3 * thetaSInv ^ 2)) * eulerDInvUQ

/-- Definitional formula for `localL1`. -/
lemma localL1_def :
    localL1 =
      (thetaS ^ 3 * thetaSInv ^ 2 -
        PowerSeries.X * PowerSeries.C (LaurentPolynomial.T 1) * thetaS * thetaSInv ^ 4 +
        PowerSeries.X ^ 3 * (PowerSeries.C (LaurentPolynomial.T (-1)) * thetaS ^ 5 -
          PowerSeries.X * thetaS ^ 3 * thetaSInv ^ 2)) * eulerDInvUQ := by rfl

/-- Identification `localL1 = kernelB + q^3 * kernelA`. -/
lemma localL1_eq_kernelB_add : localL1 = kernelB + PowerSeries.X ^ 3 * kernelA := by
  rw [localL1_def, kernelB_def, kernelA_def, thetaK_def, thetaK_def, thetaK_def,
    thetaU_def, thetaU_def, thetaU_def]
  norm_num [LaurentPolynomial.T_zero]
  ring

/-- The four-factor kernel $R_1(u, q) = ((1 - q^4) U_{4, 2} + q^3 U_{4, 0} - q U_{4, 4}) / D$
(`eq:l1-four-kernel`). -/
noncomputable def localR1 : SeriesUQ :=
  ((1 - PowerSeries.X ^ 4) * thetaU 4 2 + PowerSeries.X ^ 3 * thetaU 4 0 -
    PowerSeries.X * thetaU 4 4) * eulerDInvUQ

/-- Definitional formula for `localR1`. -/
lemma localR1_def :
    localR1 =
      ((1 - PowerSeries.X ^ 4) * thetaU 4 2 + PowerSeries.X ^ 3 * thetaU 4 0 -
        PowerSeries.X * thetaU 4 4) * eulerDInvUQ := by rfl

/-- Factorization `localL1 = X * localR1` (`eq:l1-four-kernel`). -/
lemma localL1_eq_thetaS_mul : localL1 = thetaS * localR1 := by
  rw [localL1_def, localR1_def, thetaU_def, thetaU_def, thetaU_def]
  norm_num [LaurentPolynomial.T_zero]
  ring

/-- The even scalar slice $R_0(x) = T_0 ((1 + x) P^2 - 4 x T_0^2) / \prod_{k \ge 2} (1 - x^k)$
(`eq:l1-even-scalar`). -/
noncomputable def l1EvenSlice : SeriesZ :=
  thetaT0 * ((1 + PowerSeries.X) * phiSeries ^ 2 - 4 * PowerSeries.X * thetaT0 ^ 2) * scalarQ2

/-- Definitional formula for `l1EvenSlice`. -/
lemma l1EvenSlice_def :
    l1EvenSlice =
      thetaT0 * ((1 + PowerSeries.X) * phiSeries ^ 2 - 4 * PowerSeries.X * thetaT0 ^ 2) *
        scalarQ2 := by rfl

/-- The $s \equiv 1 \pmod 4$ scalar slice
$g_+(x) = (a K_2 L + x b L_2 K + x (1 - x) P a b) / E$ (`eq:l1-oddplus-scalar`). -/
noncomputable def l1OddPlus : SeriesZ :=
  (scalarA * scalarK2 * scalarL + PowerSeries.X * scalarB * scalarL2 * scalarK +
    PowerSeries.X * (1 - PowerSeries.X) * phiSeries * scalarA * scalarB) * eulerEInv

/-- Definitional formula for `l1OddPlus`. -/
lemma l1OddPlus_def :
    l1OddPlus =
      (scalarA * scalarK2 * scalarL + PowerSeries.X * scalarB * scalarL2 * scalarK +
        PowerSeries.X * (1 - PowerSeries.X) * phiSeries * scalarA * scalarB) * eulerEInv := by rfl

/-- The $s \equiv -1 \pmod 4$ scalar slice
$g_-(x) = (x a L_2 L + b K_2 K + x (1 - x) P a b) / E$ (`eq:l1-oddminus-scalar`). -/
noncomputable def l1OddMinus : SeriesZ :=
  (PowerSeries.X * scalarA * scalarL2 * scalarL + scalarB * scalarK2 * scalarK +
    PowerSeries.X * (1 - PowerSeries.X) * phiSeries * scalarA * scalarB) * eulerEInv

/-- Definitional formula for `l1OddMinus`. -/
lemma l1OddMinus_def :
    l1OddMinus =
      (PowerSeries.X * scalarA * scalarL2 * scalarL + scalarB * scalarK2 * scalarK +
        PowerSeries.X * (1 - PowerSeries.X) * phiSeries * scalarA * scalarB) * eulerEInv := by rfl

/-- Dilation of `PowerSeries.X` by $2$ gives $X^2$. -/
lemma expand2_X : expand 2 (NeZero.ne 2) (PowerSeries.X : SeriesZ) = PowerSeries.X ^ 2 := by
  ext n; by_cases h2 : 2 ∣ n
  · obtain ⟨m, rfl⟩ := h2
    rw [coeff_expand_mul, coeff_X, coeff_X_pow]
    simp [show 2 * m = 2 ↔ m = 1 by omega]
  · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2, coeff_X_pow]
    have hne : n ≠ 2 := fun h ↦ h2 ⟨1, by omega⟩
    simp [hne]

/-- Stripping the $(1 - x)$ factor from $E^{-1}$ yields $Q_2$. -/
lemma one_sub_X_mul_eulerEInv : (1 - PowerSeries.X) * eulerEInv = scalarQ2 := by
  rw [show (1 - PowerSeries.X : SeriesZ) = 1 - PowerSeries.X ^ 1 by simp,
    ← eulerProd_const_one, scalarQ2_def,
    one_sub_X_pow_mul_eulerProd (d := 1) le_rfl (by decide : 1 ≤ (fun _ ↦ 1) 1)]
  exact eulerProd_congr fun k hk ↦ by
    by_cases hk1 : k = 1
    · subst hk1; simp [Function.update]
    · simp [Function.update, hk1, show 2 ≤ k by omega]

private lemma localR1_eq_quartic_comb :
    localR1 =
      liftZToUQ (PowerSeries.X ^ 3 * eulerDInv) * thetaU 4 0 +
      liftZToUQ ((1 - PowerSeries.X ^ 4) * eulerDInv) * thetaU 4 2 +
      liftZToUQ (-(PowerSeries.X * eulerDInv)) * thetaU 4 4 := by
  rw [localR1_def, eulerDInvUQ_def]
  simp only [map_mul, map_neg, map_sub, map_one, map_pow, liftZToUQ_X]
  ring

private lemma coeffU_zero_localR1 :
    coeffU 0 localR1 = expand 2 (NeZero.ne 2) l1EvenSlice := by
  rw [localR1_eq_quartic_comb, coeffU_add, coeffU_add, coeffU_liftZToUQ_mul,
    coeffU_liftZToUQ_mul, coeffU_liftZToUQ_mul, coeffU_zero_thetaU_4_0,
    coeffU_zero_thetaU_4_2, coeffU_zero_thetaU_4_4, eulerDInv_def, l1EvenSlice_def,
    ← one_sub_X_mul_eulerEInv]
  simp only [map_mul, map_add, map_sub, map_ofNat, map_one, map_pow, expand2_X]
  ring

private lemma l1OddPlus_num_eq :
    scalarA * scalarK2 * scalarL + PowerSeries.X * scalarB * scalarL2 * scalarK +
      PowerSeries.X * (1 - PowerSeries.X) * phiSeries * scalarA * scalarB =
    2 * (1 - PowerSeries.X ^ 2) * phiSeries * thetaT0 ^ 2 +
      PowerSeries.X * halfP3SubM3 - halfP3AddM3 := by
  rw [show 2 * (1 - PowerSeries.X ^ 2) * phiSeries * thetaT0 ^ 2 =
        (1 - PowerSeries.X ^ 2) * phiSeries * (2 * thetaT0 ^ 2) by ring,
    two_mul_thetaT0_sq_eq, halfP3SubM3_def, halfP3AddM3_def, phiSeries_eq_alpha_add,
    scalarK2_def, scalarL2_def, scalarK_def, scalarL_def]
  have hA2 := scalarA_sq_eq
  have hB2 := scalarB_sq_eq
  linear_combination
    -(scalarAlpha - PowerSeries.X ^ 2 * scalarBeta) * hA2 -
    PowerSeries.X ^ 2 * (scalarBeta - scalarAlpha) * hB2

private lemma l1OddMinus_num_eq :
    PowerSeries.X * scalarA * scalarL2 * scalarL + scalarB * scalarK2 * scalarK +
      PowerSeries.X * (1 - PowerSeries.X) * phiSeries * scalarA * scalarB =
    2 * (1 - PowerSeries.X ^ 2) * phiSeries * thetaT0 ^ 2 +
      PowerSeries.X * halfP3AddM3 - halfP3SubM3 := by
  rw [show 2 * (1 - PowerSeries.X ^ 2) * phiSeries * thetaT0 ^ 2 =
        (1 - PowerSeries.X ^ 2) * phiSeries * (2 * thetaT0 ^ 2) by ring,
    two_mul_thetaT0_sq_eq, halfP3AddM3_def, halfP3SubM3_def, phiSeries_eq_alpha_add,
    scalarK2_def, scalarL2_def, scalarK_def, scalarL_def]
  have hA2 := scalarA_sq_eq
  have hB2 := scalarB_sq_eq
  linear_combination
    -PowerSeries.X * (scalarBeta - scalarAlpha) * hA2 -
    PowerSeries.X * (scalarAlpha - PowerSeries.X ^ 2 * scalarBeta) * hB2

private lemma coeffU_one_localR1 :
    coeffU 1 localR1 = PowerSeries.X * expand 2 (NeZero.ne 2) l1OddPlus := by
  rw [localR1_eq_quartic_comb, coeffU_add, coeffU_add, coeffU_liftZToUQ_mul,
    coeffU_liftZToUQ_mul, coeffU_liftZToUQ_mul, coeffU_one_thetaU_4_0,
    coeffU_one_thetaU_4_2, coeffU_one_thetaU_4_4, eulerDInv_def, l1OddPlus_def,
    l1OddPlus_num_eq]
  simp only [map_mul, map_add, map_sub, map_ofNat, map_one, map_pow, expand2_X]
  ring

private lemma coeffU_neg_one_localR1 :
    coeffU (-1) localR1 = PowerSeries.X * expand 2 (NeZero.ne 2) l1OddMinus := by
  rw [localR1_eq_quartic_comb, coeffU_add, coeffU_add, coeffU_liftZToUQ_mul,
    coeffU_liftZToUQ_mul, coeffU_liftZToUQ_mul, coeffU_neg_one_thetaU_4_0,
    coeffU_neg_one_thetaU_4_2, coeffU_neg_one_thetaU_4_4, eulerDInv_def, l1OddMinus_def,
    l1OddMinus_num_eq]
  simp only [map_mul, map_add, map_sub, map_ofNat, map_one, map_pow, expand2_X]
  ring

/-- Slice reduction (`eq:l1-slice-reduction`) for even $s$:
$[u^s] R_1 = q^{s^2 / 2} R_0(q^2)$. -/
theorem coeffU_localR1_even {s : ℤ} (hs : Even s) :
    coeffU s localR1 =
      PowerSeries.X ^ (s ^ 2 / 2).toNat * expand 2 (NeZero.ne 2) l1EvenSlice := by
  rw [localR1_eq_quartic_comb, coeffU_quartic_comb_even _ _ _ hs, ← localR1_eq_quartic_comb,
    coeffU_zero_localR1]

/-- Slice reduction (`eq:l1-slice-reduction`) for $s \equiv 1 \pmod 4$:
$[u^s] R_1 = q^{(s^2 + 1) / 2} g_+(q^2)$. -/
theorem coeffU_localR1_one_mod_four (h : ℤ) :
    coeffU (1 + 4 * h) localR1 =
      PowerSeries.X ^ (((1 + 4 * h) ^ 2 + 1) / 2).toNat * expand 2 (NeZero.ne 2) l1OddPlus := by
  rw [localR1_eq_quartic_comb, coeffU_quartic_comb_one_mod_four, ← localR1_eq_quartic_comb,
    coeffU_one_localR1, ← mul_assoc, ← pow_succ]
  congr 2
  have h1 : ((1 + 4 * h) ^ 2 - 1) / 2 = 8 * h ^ 2 + 4 * h := by
    rw [show (1 + 4 * h) ^ 2 - 1 = 2 * (8 * h ^ 2 + 4 * h) by ring,
      Int.mul_ediv_cancel_left _ two_ne_zero]
  have h2 : ((1 + 4 * h) ^ 2 + 1) / 2 = 8 * h ^ 2 + 4 * h + 1 := by
    rw [show (1 + 4 * h) ^ 2 + 1 = 2 * (8 * h ^ 2 + 4 * h + 1) by ring,
      Int.mul_ediv_cancel_left _ two_ne_zero]
  have hnn : 0 ≤ 8 * h ^ 2 + 4 * h := by rcases le_or_gt h (-1) with hh | hh <;> nlinarith
  rw [h1, h2]; omega

/-- Slice reduction (`eq:l1-slice-reduction`) for $s \equiv -1 \pmod 4$:
$[u^s] R_1 = q^{(s^2 + 1) / 2} g_-(q^2)$. -/
theorem coeffU_localR1_neg_one_mod_four (h : ℤ) :
    coeffU (-1 + 4 * h) localR1 =
      PowerSeries.X ^ (((-1 + 4 * h) ^ 2 + 1) / 2).toNat * expand 2 (NeZero.ne 2) l1OddMinus := by
  rw [localR1_eq_quartic_comb, coeffU_quartic_comb_neg_one_mod_four, ← localR1_eq_quartic_comb,
    coeffU_neg_one_localR1, ← mul_assoc, ← pow_succ]
  congr 2
  have h1 : ((-1 + 4 * h) ^ 2 - 1) / 2 = 8 * h ^ 2 - 4 * h := by
    rw [show (-1 + 4 * h) ^ 2 - 1 = 2 * (8 * h ^ 2 - 4 * h) by ring,
      Int.mul_ediv_cancel_left _ two_ne_zero]
  have h2 : ((-1 + 4 * h) ^ 2 + 1) / 2 = 8 * h ^ 2 - 4 * h + 1 := by
    rw [show (-1 + 4 * h) ^ 2 + 1 = 2 * (8 * h ^ 2 - 4 * h + 1) by ring,
      Int.mul_ediv_cancel_left _ two_ne_zero]
  have hnn : 0 ≤ 8 * h ^ 2 - 4 * h := by rcases le_or_gt h 0 with hh | hh <;> nlinarith
  rw [h1, h2]; omega

/-! ### Shared Euler-factor absorption and small-coefficient helpers -/

/-- When $d \mid m$ with $d \ge 1$, the quotient $(1 - x^m)/(1 - x^d)$ is nonnegative. -/
lemma isNonnegZ_one_sub_mul_eulerFactorInv_dvd {d m : ℕ} (hd : 1 ≤ d) (hdm : d ∣ m) :
    IsNonnegZ ((1 - PowerSeries.X ^ m) * eulerFactorInv d) := by
  rw [one_sub_X_pow_mul_eulerFactorInv_dvd hd hdm]
  exact isNonnegZ_sum _ fun _ _ ↦ isNonnegZ_X_pow _

/-- Splitting a sub-product `eulerProd s` out of `eulerProd c` when $s \le c$ on $k \ge 1$. -/
lemma eulerProd_extract_le {c s : ℕ → ℕ} (hle : ∀ k, 1 ≤ k → s k ≤ c k) :
    ∃ r : SeriesZ, IsNonnegZ r ∧ eulerProd c = eulerProd s * r := by
  refine ⟨eulerProd (fun k ↦ c k - s k), isNonnegZ_eulerProd _, ?_⟩
  rw [← eulerProd_add]
  exact eulerProd_congr fun k hk ↦ (Nat.add_sub_of_le (hle k hk)).symm

/-- Small coefficients of $a(x) = \phi(x^2)$ through degree $3$. -/
lemma coeff_scalarA_small :
    scalarA.coeff 0 = 1 ∧ scalarA.coeff 1 = 0 ∧ scalarA.coeff 2 = 2 ∧ scalarA.coeff 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [scalarA_def, coeff_theta0_zero]
  · rw [scalarA_def]; exact coeff_theta0_eq_zero fun r ↦ by omega
  · rw [scalarA_def]; simpa using coeff_theta0_two_mul_sq (r := 1) (by omega)
  · rw [scalarA_def]; exact coeff_theta0_eq_zero fun r ↦ by
      rcases le_or_gt r 1 with h | h <;> nlinarith

/-- Small coefficients of $b(x) = 2\psi(x^4)$ through degree $3$. -/
lemma coeff_scalarB_small :
    scalarB.coeff 0 = 2 ∧ scalarB.coeff 1 = 0 ∧ scalarB.coeff 2 = 0 ∧ scalarB.coeff 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [scalarB_def]; exact coeff_theta1_two_mul_mul_succ 0
  · rw [scalarB_def]; exact coeff_theta1_eq_zero fun r ↦ by
      rcases le_or_gt r 0 with h | h <;> nlinarith
  · rw [scalarB_def]; exact coeff_theta1_eq_zero fun r ↦ by
      rcases le_or_gt r 0 with h | h <;> nlinarith
  · rw [scalarB_def]; exact coeff_theta1_eq_zero fun r ↦ by
      rcases le_or_gt r 0 with h | h <;> nlinarith

/-! ### Section 9.2: Even slice and Lemma `lem:l1-even-spectrum` -/

private def evenMult (k : ℕ) : ℕ :=
  if 3 ≤ k ∧ k % 2 = 1 then 1 else if 2 ≤ k ∧ k % 4 = 2 then 2 else 0

private noncomputable def evenV : SeriesZ := eulerProd evenMult

private lemma expand2_eulerFactorInv {k : ℕ} (hk : 1 ≤ k) :
    expand 2 (NeZero.ne 2) (eulerFactorInv k) = eulerFactorInv (2 * k) := by
  ext n; rw [coeff_eulerFactorInv (by omega)]
  by_cases h2 : 2 ∣ n
  · obtain ⟨m, rfl⟩ := h2; rw [coeff_expand_mul, coeff_eulerFactorInv hk]
    simp [show k ∣ m ↔ 2 * k ∣ 2 * m from
      ⟨fun ⟨q, hq⟩ ↦ ⟨q, by linarith⟩, fun ⟨q, hq⟩ ↦ ⟨q, by linarith⟩⟩]
  · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2]
    simp [show ¬ 2 * k ∣ n from fun ⟨q, hq⟩ ↦ h2 ⟨k * q, by linarith⟩]

private lemma expand2_eulerProd (c : ℕ → ℕ) :
    expand 2 (NeZero.ne 2) (eulerProd c) =
      eulerProd (fun k ↦ if Even k then c (k / 2) else 0) := by
  have hprod : ∀ n : ℕ,
      ∏ k ∈ Icc 1 n, eulerFactorInv k ^ (if Even k then c (k / 2) else 0) =
        expand 2 (NeZero.ne 2) (∏ k ∈ Icc 1 (n / 2), eulerFactorInv k ^ c k) := fun n ↦ by
    have hfilt : ∏ k ∈ Icc 1 n, eulerFactorInv k ^ (if Even k then c (k / 2) else 0) =
        ∏ k ∈ (Icc 1 n).filter Even, eulerFactorInv k ^ c (k / 2) := by
      rw [prod_filter]; exact prod_congr rfl fun k _ ↦ by split_ifs <;> simp
    rw [map_prod, hfilt]
    exact (prod_bij (fun k _ ↦ 2 * k)
      (fun k hk ↦ mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := (mem_Icc.mp hk).1; omega,
        by have := (mem_Icc.mp hk).2; omega⟩, ⟨k, by ring⟩⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ by
        obtain ⟨hj1, ⟨k, hk⟩⟩ := mem_filter.mp hj
        exact ⟨k, mem_Icc.mpr ⟨by have := (mem_Icc.mp hj1).1; omega,
          by have := (mem_Icc.mp hj1).2; omega⟩, by omega⟩)
      (fun k hk ↦ by
        rw [map_pow, expand2_eulerFactorInv (mem_Icc.mp hk).1,
          show 2 * k / 2 = k by omega])).symm
  ext n; rw [coeff_eulerProd_eq_prod_of_le _ le_rfl, hprod]
  by_cases h2 : 2 ∣ n
  · obtain ⟨m, rfl⟩ := h2
    rw [coeff_expand_mul, coeff_expand_mul, show 2 * m / 2 = m by omega,
      coeff_eulerProd_eq_prod_of_le _ le_rfl]
  · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2,
      coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2]

private lemma thetaT0_mul_scalarQ2_eq_evenV : thetaT0 * scalarQ2 = evenV := by
  have h1 : thetaT0 * eulerDInv = expand 2 (NeZero.ne 2) (oddEulerInv ^ 2) := by
    rw [thetaT0_def, eulerDInv_def, ← map_mul, psi_mul_eulerEInv_eq]
  have h2 : scalarQ2 = (1 - PowerSeries.X) * oddEulerInv * eulerDInv := by
    rw [← one_sub_X_mul_eulerEInv, eulerEInv_eq_oddEulerInv_mul_eulerDInv]; ring
  have h3 : (1 - PowerSeries.X) * oddEulerInv =
      eulerProd (fun k ↦ if 3 ≤ k ∧ k % 2 = 1 then 1 else 0) := by
    rw [show (1 - PowerSeries.X : SeriesZ) = 1 - PowerSeries.X ^ 1 by simp,
      oddEulerInv_def,
      one_sub_X_pow_mul_eulerProd (d := 1) le_rfl (by simp)]
    exact eulerProd_congr fun k hk ↦ by
      by_cases hk1 : k = 1
      · subst hk1; simp [Function.update]
      · simp only [Function.update, hk1, ↓reduceIte, Nat.odd_iff]
        by_cases hm : k % 2 = 1
        · simp [hm, show 3 ≤ k by omega]
        · simp [hm]
  have h4 : expand 2 (NeZero.ne 2) (oddEulerInv ^ 2) =
      eulerProd (fun k ↦ if 2 ≤ k ∧ k % 4 = 2 then 2 else 0) := by
    rw [oddEulerInv_def, sq, ← eulerProd_add, expand2_eulerProd]
    exact eulerProd_congr fun k hk ↦ by
      by_cases he : Even k
      · simp only [he, ↓reduceIte]
        obtain ⟨m, rfl⟩ := he
        simp only [show (m + m) / 2 = m by omega, Nat.odd_iff]
        by_cases hm : m % 2 = 1
        · simp [hm, show 2 ≤ m + m by omega, show (m + m) % 4 = 2 by omega]
        · simp [hm, show (m + m) % 4 ≠ 2 by omega]
      · have hne : (k % 4) ≠ 2 := fun h ↦ he ⟨k / 2, by omega⟩
        simp [he, hne]
  rw [h2, show thetaT0 * ((1 - PowerSeries.X) * oddEulerInv * eulerDInv) =
      (1 - PowerSeries.X) * oddEulerInv * (thetaT0 * eulerDInv) by ring,
    h1, h3, h4, ← eulerProd_add, evenV]
  exact eulerProd_congr fun k hk ↦ by
    unfold evenMult
    by_cases hodd : k % 2 = 1
    · have h4ne : k % 4 ≠ 2 := by omega
      by_cases h3k : 3 ≤ k <;> simp [hodd, h4ne, h3k]
    · by_cases h4eq : k % 4 = 2
      · simp [hodd, h4eq, show 2 ≤ k by omega]
      · simp [hodd, h4eq]

private lemma l1EvenSlice_eq_evenV_mul :
    l1EvenSlice =
      evenV * (scalarA ^ 2 + PowerSeries.X * scalarL ^ 2 + PowerSeries.X ^ 2 * scalarB ^ 2) := by
  rw [l1EvenSlice_def, show thetaT0 * ((1 + PowerSeries.X) * phiSeries ^ 2 -
        4 * PowerSeries.X * thetaT0 ^ 2) * scalarQ2 =
      (thetaT0 * scalarQ2) * ((1 + PowerSeries.X) * phiSeries ^ 2 -
        2 * PowerSeries.X * (2 * thetaT0 ^ 2)) by ring,
    thetaT0_mul_scalarQ2_eq_evenV, phiSeries_sq_eq, two_mul_thetaT0_sq_eq, scalarL_def]
  congr 1; ring

private lemma isNonnegZ_evenV_mul_squares {m n : ℕ} (hm : 1 ≤ m)
    (hgood : m ≠ 1 ∧ m ≠ 2 ∧ m ≠ 4) :
    IsNonnegZ (evenV * (1 - PowerSeries.X ^ (2 * m)) ^ 2 * (1 - PowerSeries.X ^ (2 * n)) ^ 2) := by
  have h2dvd : 2 ∣ 2 * n := ⟨n, rfl⟩
  have hsqn : IsNonnegZ ((1 - PowerSeries.X ^ (2 * n)) ^ 2 * eulerFactorInv 2 ^ 2) := by
    rw [show (1 - PowerSeries.X ^ (2 * n)) ^ 2 * eulerFactorInv 2 ^ 2 =
        ((1 - PowerSeries.X ^ (2 * n)) * eulerFactorInv 2) ^ 2 by ring]
    exact isNonnegZ_pow (isNonnegZ_one_sub_mul_eulerFactorInv_dvd (by omega) h2dvd) 2
  by_cases hm3 : m = 3
  · subst hm3
    let s : ℕ → ℕ := fun k ↦ if k = 2 ∨ k = 6 then 2 else 0
    obtain ⟨r, hr, hfac⟩ := eulerProd_extract_le (c := evenMult) (s := s) fun k _ ↦ by
      unfold evenMult s
      by_cases h2 : k = 2
      · subst h2; decide
      · by_cases h6 : k = 6
        · subst h6; decide
        · simp [h2, h6]
    have hs : eulerProd s = eulerFactorInv 2 ^ 2 * eulerFactorInv 6 ^ 2 := by
      rw [← eulerProd_single (by omega : 1 ≤ 2) 2, ← eulerProd_single (by omega : 1 ≤ 6) 2,
        ← eulerProd_add]
      exact eulerProd_congr fun k _ ↦ by
        by_cases h2 : k = 2
        · subst h2; simp [s]
        · by_cases h6 : k = 6 <;> simp [s, h2, h6]
    rw [evenV, hfac, hs,
      show eulerFactorInv 2 ^ 2 * eulerFactorInv 6 ^ 2 * r * (1 - PowerSeries.X ^ (2 * 3)) ^ 2 *
          (1 - PowerSeries.X ^ (2 * n)) ^ 2 =
        ((1 - PowerSeries.X ^ 6) * eulerFactorInv 6) ^ 2 *
          ((1 - PowerSeries.X ^ (2 * n)) ^ 2 * eulerFactorInv 2 ^ 2) * r by ring,
      one_sub_X_pow_mul_eulerFactorInv (by omega : 1 ≤ 6), one_pow, one_mul]
    exact isNonnegZ_mul hsqn hr
  · by_cases hm5 : m = 5
    · subst hm5
      let s : ℕ → ℕ := fun k ↦ if k = 2 then 2 else if k = 3 ∨ k = 5 ∨ k = 7 then 1 else 0
      obtain ⟨r, hr, hfac⟩ := eulerProd_extract_le (c := evenMult) (s := s) fun k _ ↦ by
        unfold evenMult s
        by_cases h2 : k = 2
        · subst h2; decide
        · by_cases h3 : k = 3
          · subst h3; decide
          · by_cases h5 : k = 5
            · subst h5; decide
            · by_cases h7 : k = 7
              · subst h7; decide
              · simp [h2, h3, h5, h7]
      have hs : eulerProd s =
          eulerFactorInv 2 ^ 2 * eulerFactorInv 3 * eulerFactorInv 5 * eulerFactorInv 7 := by
        rw [← pow_one (eulerFactorInv 3), ← pow_one (eulerFactorInv 5),
          ← pow_one (eulerFactorInv 7), ← eulerProd_single (by omega : 1 ≤ 2) 2,
          ← eulerProd_single (by omega : 1 ≤ 3) 1, ← eulerProd_single (by omega : 1 ≤ 5) 1,
          ← eulerProd_single (by omega : 1 ≤ 7) 1, ← eulerProd_add, ← eulerProd_add,
          ← eulerProd_add]
        exact eulerProd_congr fun k _ ↦ by
          by_cases h2 : k = 2
          · subst h2; simp [s]
          · by_cases h3 : k = 3
            · subst h3; simp [s]
            · by_cases h5 : k = 5
              · subst h5; simp [s]
              · by_cases h7 : k = 7 <;> simp [s, h2, h3, h5, h7]
      have h10 : IsNonnegZ ((1 - PowerSeries.X ^ 10) * eulerFactorInv 3 * eulerFactorInv 7) := by
        simpa using isNonnegZ_pair_absorption (r := 3) (s := 7) (by omega) (by omega)
      have h5 : IsNonnegZ ((1 - PowerSeries.X ^ 10) * eulerFactorInv 5) :=
        isNonnegZ_one_sub_mul_eulerFactorInv_dvd (by omega) (by decide : 5 ∣ 10)
      rw [evenV, hfac, hs,
        show eulerFactorInv 2 ^ 2 * eulerFactorInv 3 * eulerFactorInv 5 * eulerFactorInv 7 * r *
            (1 - PowerSeries.X ^ (2 * 5)) ^ 2 * (1 - PowerSeries.X ^ (2 * n)) ^ 2 =
          ((1 - PowerSeries.X ^ 10) * eulerFactorInv 3 * eulerFactorInv 7) *
            ((1 - PowerSeries.X ^ 10) * eulerFactorInv 5) *
            ((1 - PowerSeries.X ^ (2 * n)) ^ 2 * eulerFactorInv 2 ^ 2) * r by ring]
      exact isNonnegZ_mul (isNonnegZ_mul (isNonnegZ_mul h10 h5) hsqn) hr
    · have hm6 : 6 ≤ m := by omega
      let d : ℕ := 2 * m
      have hd12 : 12 ≤ d := by omega
      let s : ℕ → ℕ :=
        fun k ↦ if k = 2 then 2 else if k = 3 ∨ k = 5 ∨ k = d - 5 ∨ k = d - 3 then 1 else 0
      obtain ⟨r, hr, hfac⟩ := eulerProd_extract_le (c := evenMult) (s := s) fun k _ ↦ by
        unfold evenMult s
        by_cases h2 : k = 2
        · subst h2; simp
        · by_cases hk : k = 3 ∨ k = 5 ∨ k = d - 5 ∨ k = d - 3
          · have hodd : 3 ≤ k ∧ k % 2 = 1 := by rcases hk with rfl | rfl | rfl | rfl <;> omega
            simp [h2, hk, hodd]
          · simp [h2, hk]
      have hs : eulerProd s =
          eulerFactorInv 2 ^ 2 * eulerFactorInv 3 * eulerFactorInv 5 *
            eulerFactorInv (d - 5) * eulerFactorInv (d - 3) := by
        rw [← pow_one (eulerFactorInv 3), ← pow_one (eulerFactorInv 5),
          ← pow_one (eulerFactorInv (d - 5)), ← pow_one (eulerFactorInv (d - 3)),
          ← eulerProd_single (by omega : 1 ≤ 2) 2, ← eulerProd_single (by omega : 1 ≤ 3) 1,
          ← eulerProd_single (by omega : 1 ≤ 5) 1, ← eulerProd_single (by omega : 1 ≤ d - 5) 1,
          ← eulerProd_single (by omega : 1 ≤ d - 3) 1, ← eulerProd_add, ← eulerProd_add,
          ← eulerProd_add, ← eulerProd_add]
        exact eulerProd_congr fun k _ ↦ by
          by_cases h2 : k = 2
          · subst h2; simp [s, show (2 : ℕ) ≠ d - 5 by omega, show (2 : ℕ) ≠ d - 3 by omega]
          · by_cases h3 : k = 3
            · subst h3; simp [s, show (3 : ℕ) ≠ d - 5 by omega, show (3 : ℕ) ≠ d - 3 by omega]
            · by_cases h5 : k = 5
              · subst h5; simp [s, show (5 : ℕ) ≠ d - 5 by omega, show (5 : ℕ) ≠ d - 3 by omega]
              · by_cases hd5 : k = d - 5
                · subst hd5; simp [s, show d - 5 ≠ d - 3 by omega,
                    show d - 5 ≠ 2 by omega, show d - 5 ≠ 3 by omega, show d - 5 ≠ 5 by omega]
                · by_cases hd3 : k = d - 3
                  · subst hd3; simp [s, show d - 3 ≠ 2 by omega, show d - 3 ≠ 3 by omega,
                      show d - 3 ≠ 5 by omega, show d - 3 ≠ d - 5 by omega]
                  · simp [s, h2, h3, h5, hd5, hd3]
      have hp1 : IsNonnegZ ((1 - PowerSeries.X ^ d) * eulerFactorInv 3 *
          eulerFactorInv (d - 3)) := by
        have h := isNonnegZ_pair_absorption (r := 3) (s := d - 3) (by omega) (by omega)
        rwa [show 3 + (d - 3) = d by omega] at h
      have hp2 : IsNonnegZ ((1 - PowerSeries.X ^ d) * eulerFactorInv 5 *
          eulerFactorInv (d - 5)) := by
        have h := isNonnegZ_pair_absorption (r := 5) (s := d - 5) (by omega) (by omega)
        rwa [show 5 + (d - 5) = d by omega] at h
      rw [evenV, hfac, hs,
        show eulerFactorInv 2 ^ 2 * eulerFactorInv 3 * eulerFactorInv 5 *
            eulerFactorInv (d - 5) * eulerFactorInv (d - 3) * r *
            (1 - PowerSeries.X ^ (2 * m)) ^ 2 * (1 - PowerSeries.X ^ (2 * n)) ^ 2 =
          ((1 - PowerSeries.X ^ d) * eulerFactorInv 3 * eulerFactorInv (d - 3)) *
            ((1 - PowerSeries.X ^ d) * eulerFactorInv 5 * eulerFactorInv (d - 5)) *
            ((1 - PowerSeries.X ^ (2 * n)) ^ 2 * eulerFactorInv 2 ^ 2) * r by
            dsimp only [d]; ring]
      exact isNonnegZ_mul (isNonnegZ_mul (isNonnegZ_mul hp1 hp2) hsqn) hr

private lemma isNonnegZ_evenV_mul_L_sq_sub :
    IsNonnegZ (evenV * (scalarL ^ 2 - evenLStar ^ 2)) ∧
      ∀ k ≤ 2, (evenV * (scalarL ^ 2 - evenLStar ^ 2)).coeff k = 0 := by
  let t : ℕ → SeriesZ := fun m ↦
    PowerSeries.X ^ (2 * m * (m - 1)) * (1 - PowerSeries.X ^ (2 * m)) ^ 2
  have hLstar : evenLStar = t 1 + t 2 + t 4 := by
    rw [evenLStar_def, evenT1_def, evenT2_def, evenT4_def]; simp [t]
  have hcoeff_eq : ∀ n : ℕ,
      (evenV * (scalarL ^ 2 - evenLStar ^ 2)).coeff n =
        (∑ m ∈ Icc 1 (n + 4), ∑ j ∈ Icc 1 (n + 4),
          if (m = 1 ∨ m = 2 ∨ m = 4) ∧ (j = 1 ∨ j = 2 ∨ j = 4) then 0
          else evenV * (t m * t j)).coeff n := by
    intro n
    set M := n + 4 with hMdef
    have hM : n < 2 * M * (M + 1) := by rw [hMdef]; nlinarith
    have hL : ∀ k ≤ n, scalarL.coeff k = (∑ m ∈ Icc 1 M, t m).coeff k := fun k hk ↦ by
      rw [scalarL_def, scalarB_def, scalarA_def]
      exact coeff_theta1_sub_theta0 (lt_of_le_of_lt hk hM)
    have hL2 : ∀ k ≤ n, (scalarL ^ 2).coeff k = ((∑ m ∈ Icc 1 M, t m) ^ 2).coeff k :=
      fun k hk ↦ by
        rw [sq, sq, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine sum_congr rfl fun x hx ↦ ?_
        have := mem_antidiagonal.mp hx
        rw [hL x.1 (by omega), hL x.2 (by omega)]
    have hmul : (evenV * (scalarL ^ 2 - evenLStar ^ 2)).coeff n =
        (evenV * ((∑ m ∈ Icc 1 M, t m) ^ 2 - evenLStar ^ 2)).coeff n := by
      rw [mul_comm evenV, mul_comm evenV]
      exact coeff_mul_congr_left fun k hk ↦ by rw [map_sub, map_sub, hL2 k hk]
    rw [hmul]
    congr 1
    have hS : evenLStar = ∑ m ∈ Icc 1 M, if m = 1 ∨ m = 2 ∨ m = 4 then t m else 0 := by
      rw [← sum_filter, show (Icc 1 M).filter (fun m ↦ m = 1 ∨ m = 2 ∨ m = 4) = {1, 2, 4} by
        ext m; simp only [mem_filter, mem_Icc, mem_insert, mem_singleton]; omega]
      rw [sum_insert (by simp), sum_insert (by simp), sum_singleton, hLstar]; ring
    have hexp1 : (∑ m ∈ Icc 1 M, t m) ^ 2 = ∑ m ∈ Icc 1 M, ∑ j ∈ Icc 1 M, t m * t j := by
      rw [sq, sum_mul]; refine sum_congr rfl fun m _ ↦ mul_sum _ _ _
    have hexp2 : evenLStar ^ 2 =
        ∑ m ∈ Icc 1 M, ∑ j ∈ Icc 1 M,
          if (m = 1 ∨ m = 2 ∨ m = 4) ∧ (j = 1 ∨ j = 2 ∨ j = 4) then t m * t j else 0 := by
      conv_lhs => rw [hS, sq, sum_mul]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ ↦ by
        split_ifs <;> simp_all
    rw [hexp1, hexp2, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun j _ ↦ by
      split_ifs <;> ring
  have hterm_nn : ∀ m j, 1 ≤ m → 1 ≤ j →
      ¬ ((m = 1 ∨ m = 2 ∨ m = 4) ∧ (j = 1 ∨ j = 2 ∨ j = 4)) →
      IsNonnegZ (evenV * (t m * t j)) := fun m j hm hj hnot ↦ by
    have hdeg : evenV * (t m * t j) =
        PowerSeries.X ^ (2 * m * (m - 1) + 2 * j * (j - 1)) *
          (evenV * (1 - PowerSeries.X ^ (2 * m)) ^ 2 * (1 - PowerSeries.X ^ (2 * j)) ^ 2) := by
      dsimp only [t]; rw [pow_add]; ring
    rw [hdeg]
    refine isNonnegZ_mul (isNonnegZ_X_pow _) ?_
    by_cases hm3 : m = 1 ∨ m = 2 ∨ m = 4
    · have hjg : j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 4 := by tauto
      rw [show evenV * (1 - PowerSeries.X ^ (2 * m)) ^ 2 * (1 - PowerSeries.X ^ (2 * j)) ^ 2 =
          evenV * (1 - PowerSeries.X ^ (2 * j)) ^ 2 * (1 - PowerSeries.X ^ (2 * m)) ^ 2 by ring]
      exact isNonnegZ_evenV_mul_squares hj hjg
    · exact isNonnegZ_evenV_mul_squares hm (by tauto)
  refine ⟨isNonnegZ_iff.mpr fun n ↦ ?_, fun k hk ↦ ?_⟩
  · rw [hcoeff_eq n]
    refine isNonnegZ_iff.mp (isNonnegZ_sum _ fun m hm ↦ isNonnegZ_sum _ fun j hj ↦ ?_) n
    split_ifs with h
    · exact isNonnegZ_zero
    · exact hterm_nn m j (mem_Icc.mp hm).1 (mem_Icc.mp hj).1 h
  · rw [hcoeff_eq k, map_sum]
    refine sum_eq_zero fun m hm ↦ ?_
    rw [map_sum]
    refine sum_eq_zero fun j hj ↦ ?_
    split_ifs with h
    · simp
    · have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
      have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
      have hge12 : 12 ≤ 2 * m * (m - 1) + 2 * j * (j - 1) := by
        by_cases hmb : m = 1 ∨ m = 2 ∨ m = 4
        · have hj3 : 3 ≤ j := by omega
          have hj2 : 2 ≤ j - 1 := by omega
          have : 12 ≤ 2 * j * (j - 1) := by nlinarith
          omega
        · have hm3 : 3 ≤ m := by omega
          have hm2 : 2 ≤ m - 1 := by omega
          have : 12 ≤ 2 * m * (m - 1) := by nlinarith
          omega
      rw [show evenV * (t m * t j) =
          PowerSeries.X ^ (2 * m * (m - 1) + 2 * j * (j - 1)) *
            (evenV * (1 - PowerSeries.X ^ (2 * m)) ^ 2 * (1 - PowerSeries.X ^ (2 * j)) ^ 2) by
            dsimp only [t]; rw [pow_add]; ring,
        coeff_X_pow_mul']
      simp [show ¬ (2 * m * (m - 1) + 2 * j * (j - 1) ≤ k) by omega]

private lemma isNonnegZ_a_sq_add_x2_b_sq_sub :
    IsNonnegZ (scalarA ^ 2 + PowerSeries.X ^ 2 * scalarB ^ 2 - (1 + 8 * PowerSeries.X ^ 2)) ∧
      ∀ k ≤ 3, (scalarA ^ 2 + PowerSeries.X ^ 2 * scalarB ^ 2 -
        (1 + 8 * PowerSeries.X ^ 2)).coeff k = 0 := by
  have hA := coeff_scalarA_small
  have hB := coeff_scalarB_small
  have h8 : (8 : SeriesZ) = PowerSeries.C 8 := by simp
  have hsqA : ∀ k ≤ 3, (scalarA ^ 2).coeff k = if k = 0 then 1 else if k = 2 then 4 else 0 := by
    intro k hk; rw [sq, PowerSeries.coeff_mul]
    interval_cases k
    · simp [hA.1]
    · simp [Finset.Nat.antidiagonal_succ, hA.1, hA.2.1]
    · simp [Finset.Nat.antidiagonal_succ, hA.1, hA.2.1, hA.2.2.1]
    · simp [Finset.Nat.antidiagonal_succ, hA.1, hA.2.1, hA.2.2.1, hA.2.2.2]
  have hsqB : ∀ k ≤ 1, (scalarB ^ 2).coeff k = if k = 0 then 4 else 0 := by
    intro k hk; rw [sq, PowerSeries.coeff_mul]
    interval_cases k
    · simp [hB.1]
    · simp [Finset.Nat.antidiagonal_succ, hB.1, hB.2.1]
  have hvan : ∀ k ≤ 3, (scalarA ^ 2 + PowerSeries.X ^ 2 * scalarB ^ 2 -
      (1 + 8 * PowerSeries.X ^ 2)).coeff k = 0 := by
    intro k hk
    rw [h8, map_sub, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_one,
      coeff_X_pow, coeff_X_pow_mul', hsqA k hk]
    interval_cases k
    · simp
    · simp
    · simp [hsqB 0 (by omega)]
    · simp [hsqB 1 (by omega)]
  refine ⟨isNonnegZ_iff.mpr fun n ↦ ?_, hvan⟩
  by_cases hn : n ≤ 3
  · rw [hvan n hn]
  · rw [h8, map_sub, map_add (PowerSeries.coeff n) 1 _, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_one, coeff_X_pow]
    simp only [show n ≠ 0 by omega, show n ≠ 2 by omega, ↓reduceIte, mul_zero, add_zero, sub_zero]
    exact isNonnegZ_iff.mp (isNonnegZ_add (isNonnegZ_pow isNonnegZ_scalarA 2)
      (isNonnegZ_mul (isNonnegZ_X_pow 2) (isNonnegZ_pow isNonnegZ_scalarB 2))) n

private lemma isNonnegZ_l1EvenSlice_sub_evenV_mul_evenPStar :
    IsNonnegZ (l1EvenSlice - evenV * evenPStar) ∧
      ∀ k ≤ 3, (l1EvenSlice - evenV * evenPStar).coeff k = 0 := by
  have hdecomp : l1EvenSlice - evenV * evenPStar =
      evenV * (scalarA ^ 2 + PowerSeries.X ^ 2 * scalarB ^ 2 - (1 + 8 * PowerSeries.X ^ 2)) +
      PowerSeries.X * (evenV * (scalarL ^ 2 - evenLStar ^ 2)) := by
    rw [l1EvenSlice_eq_evenV_mul, evenPStar_def]; ring
  rw [hdecomp]
  obtain ⟨h1nn, h1z⟩ := isNonnegZ_a_sq_add_x2_b_sq_sub
  obtain ⟨h2nn, h2z⟩ := isNonnegZ_evenV_mul_L_sq_sub
  refine ⟨isNonnegZ_add (isNonnegZ_mul (isNonnegZ_eulerProd _) h1nn)
      (isNonnegZ_mul isNonnegZ_X h2nn), fun k hk ↦ ?_⟩
  rw [map_add, PowerSeries.coeff_mul, sum_eq_zero fun x hx ↦ ?_, zero_add]
  · cases k with
    | zero => simp
    | succ j => rw [coeff_succ_X_mul]; exact h2z j (by omega)
  · have := mem_antidiagonal.mp hx
    rw [h1z x.2 (by omega), mul_zero]

private def evenTailMult (k : ℕ) : ℕ :=
  if 5 ≤ k then evenMult k else 0

private lemma evenV_mul_evenPStar_eq_evenQ_mul_tail :
    evenV * evenPStar = evenQ * eulerProd evenTailMult := by
  have hsplit : evenV = eulerFactorInv 2 ^ 2 * eulerFactorInv 3 * eulerProd evenTailMult := by
    rw [evenV, ← pow_one (eulerFactorInv 3), ← eulerProd_single (by omega : 1 ≤ 2) 2,
      ← eulerProd_single (by omega : 1 ≤ 3) 1, ← eulerProd_add, ← eulerProd_add]
    exact eulerProd_congr fun k hk ↦ by
      unfold evenTailMult evenMult
      by_cases h5 : 5 ≤ k
      · have hne2 : k ≠ 2 := by omega
        have hne3 : k ≠ 3 := by omega
        simp [h5, hne2, hne3]
      · interval_cases k <;> decide
  rw [hsplit, evenQ_def]; ring

private lemma l1Even_tail_cap :
    IsNonnegZ ((evenQ + PowerSeries.X ^ 3) -
      PowerSeries.X ^ 3 * PowerSeries.mk fun k ↦ if 5 ≤ k then (evenMult k : ℤ) else 0) := by
  refine isNonnegZ_iff.mpr fun n ↦ ?_
  rw [map_sub, map_add, coeff_X_pow, coeff_X_pow_mul']
  by_cases hn3 : 3 ≤ n
  · simp only [hn3, ↓reduceIte, PowerSeries.coeff_mk]
    by_cases hn8 : 5 ≤ n - 3
    · have hge2 := evenQ_bounds.2.2.1 n (by omega : 4 ≤ n)
      have hcle2 : (evenMult (n - 3) : ℤ) ≤ 2 := by
        unfold evenMult; split_ifs <;> norm_num
      have hne3 : n ≠ 3 := by omega
      simp only [hn8, hne3, ↓reduceIte, add_zero]
      omega
    · simp only [hn8, ↓reduceIte, sub_zero]
      have h1 := isNonnegZ_iff.mp isNonnegZ_evenQ_add_X_cube n
      rw [map_add, coeff_X_pow] at h1; exact h1
  · simp only [hn3, ↓reduceIte, sub_zero]
    have h1 := isNonnegZ_iff.mp isNonnegZ_evenQ_add_X_cube n
    rw [map_add, coeff_X_pow] at h1; exact h1

/-- **Lemma `lem:l1-even-spectrum`** (part 1): $[x^3] R_0 = -1$. -/
theorem coeff_l1EvenSlice_three : l1EvenSlice.coeff 3 = -1 := by
  let W : SeriesZ := eulerProd evenTailMult
  have hexact := euler_tail_allocation_exact (b := 5) (by omega) evenMult
    (P := PowerSeries.X ^ 3) (A_plus := evenQ + PowerSeries.X ^ 3)
    (isNonnegZ_X_pow 3) l1Even_tail_cap
    (fun d hd ↦ by rw [coeff_X_pow]; simp [show d ≠ 3 by omega])
    (fun d hd ↦ by
      rw [coeff_X_pow] at hd
      have hd3 : d = 3 := by by_contra h; simp [h] at hd
      subst hd3; rw [map_add, coeff_evenQ_three, coeff_X_pow]; simp)
  have hQ3 : (evenQ * W).coeff 3 = -1 := by
    have h := hexact.1 3 (by rw [coeff_X_pow]; simp)
    rw [show evenQ + PowerSeries.X ^ 3 - PowerSeries.X ^ 3 = evenQ by ring] at h
    have hW : eulerProd (fun k ↦ if 5 ≤ k then evenMult k else 0) = W := rfl
    rw [hW, coeff_X_pow] at h; simpa using h
  have hrem := isNonnegZ_l1EvenSlice_sub_evenV_mul_evenPStar.2 3 le_rfl
  rw [map_sub, evenV_mul_evenPStar_eq_evenQ_mul_tail, hQ3] at hrem
  linarith

/-- **Lemma `lem:l1-even-spectrum`** (part 2): $R_0 + x^3 \ge 0$, so $[x^3] R_0 = -1$ is the
unique negative coefficient of $R_0$. -/
theorem isNonnegZ_l1EvenSlice_add_X_cube : IsNonnegZ (l1EvenSlice + PowerSeries.X ^ 3) := by
  have halloc := (euler_tail_allocation (b := 5) (by omega) evenMult
    (P := PowerSeries.X ^ 3) (A_plus := evenQ + PowerSeries.X ^ 3)
    (isNonnegZ_X_pow 3) l1Even_tail_cap).2
  rw [show evenQ + PowerSeries.X ^ 3 - PowerSeries.X ^ 3 = evenQ by ring] at halloc
  have hQW : IsNonnegZ (evenV * evenPStar + PowerSeries.X ^ 3) := by
    rw [evenV_mul_evenPStar_eq_evenQ_mul_tail]; exact halloc
  rw [show l1EvenSlice + PowerSeries.X ^ 3 =
      (l1EvenSlice - evenV * evenPStar) + (evenV * evenPStar + PowerSeries.X ^ 3) by ring]
  exact isNonnegZ_add isNonnegZ_l1EvenSlice_sub_evenV_mul_evenPStar.1 hQW

end Papers.arxiv_2610_28186
