/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihua Liang, Jianfeng Huang, "Bifurcation
   of limit cycles in a class of piecewise smooth generalized Abel equations with two asymmetric
   zones", arXiv:2603.25149, https://arxiv.org/abs/2603.25149. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25149.MelnikovFirstSurj

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric-Separatrix `θ₁ = π` Second-Order Melnikov Formula and Surjectivity (`cor1`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Section 2.2.2 (`θ₁ = π`, Assumption `(H)`, and Proposition `\label{cor1}`) for `arXiv:2603.25149`
inside `namespace Papers.arxiv_2603_25149`.

## Main declarations

* `AssumptionH`: the zone-matching hypothesis `P₁.aP k = P₁.aM k` for `1 ≤ k ≤ m`.
* `zoneMeanDrift_pi_eq_of_assumptionH`: reduction `p₁₀ = π * (b₁₀⁺ + b₁₀⁻)` under `(H)`.
* `piQuotPoly`, `piQuotTrigA`, `piQuotTrigB`: exact quotient polynomial
  `Qtilde₁^+(θ) * P_o(θ - π) / sin θ` and its exact degree-`2m - 1` Fourier coefficients.
* `cor1_formula`, `cor1_eq_sum_prop37`, `sum_prop37Tuple`: explicit `abelM2` representation onto
  `prop37Tuple m α` of length `4 * m + 2`.
* `piQuotHighRealize`, `cor1_surjective`: full `(4m + 2)`-parameter surjectivity of `abelM2`
  at `θ₁ = π` with `M₁ ≡ 0` and `(H)` for all `1 ≤ m`.

## Source correspondence

* `LiangHuang-PiecewiseAbelEqu-ANS-accept.tex` (`arXiv:2603.25149`),
  Assumption `(H)` (line 947) and Proposition `\label{cor1}`.

## Formalization Notes

* Notice `P_o(θ - π)` on `[0, π]` evaluates to
  `(1/2) ∑_{k=1}^m ((b₁ₖ⁺ + b₁ₖ⁻)/k) sin(kθ)` directly without an alternating `(-1)^(k+1)` sign
  factor (in `(poequa-1)`/`(poequa-12)` of the source TeX, a missing `(-1)^k` in `cos(k(s + π))`
  partially cancels `sin(k(θ - π))`), and `M₂(ρ)` carries `|ρ|^α`, `|ρ + 2|^α` on both
  period-annulus components `Iio (-2)` and `Ioi 0`.
-/

public section

noncomputable section

open Filter intervalIntegral MeasureTheory Real Set

namespace Papers.arxiv_2603_25149

/-! ### 1. Assumption `(H)`, Mean Drift at `θ₁ = π`, and Symmetry IBP -/

section AssumptionHAndIBP

/-- Assumption `(H)` (`L947`): equality of first-order sine coefficients `a₁ₖ⁺ = a₁ₖ⁻` for
`1 ≤ k ≤ m`. -/
def AssumptionH (m : ℕ) (P₁ : TwoZoneTrigCoeffs) : Prop :=
  ∀ k ∈ Finset.Icc 1 m, P₁.aP k = P₁.aM k

theorem assumptionH_def (m : ℕ) (P₁ : TwoZoneTrigCoeffs) :
    AssumptionH m P₁ = ∀ k ∈ Finset.Icc 1 m, P₁.aP k = P₁.aM k := by rfl

@[simp, grind =]
theorem assumptionH_iff {m : ℕ} {P₁ : TwoZoneTrigCoeffs} :
    AssumptionH m P₁ ↔ ∀ k ∈ Finset.Icc 1 m, P₁.aP k = P₁.aM k := Iff.rfl

private lemma cos_nat_mul_two_pi_sub_pi (k : ℕ) (θ : ℝ) :
    cos ((k : ℝ) * (2 * π - θ)) = cos ((k : ℝ) * θ) := by
  have hsin : sin ((k : ℝ) * (2 * π)) = 0 := by simpa using sin_add_nat_mul_two_pi 0 k
  rw [mul_sub, cos_sub, cos_nat_mul_two_pi, hsin]
  ring

private lemma sin_nat_mul_two_pi_sub_pi (k : ℕ) (θ : ℝ) :
    sin ((k : ℝ) * (2 * π - θ)) = -sin ((k : ℝ) * θ) := by
  have hsin : sin ((k : ℝ) * (2 * π)) = 0 := by simpa using sin_add_nat_mul_two_pi 0 k
  rw [mul_sub, sin_sub, cos_nat_mul_two_pi, hsin]
  ring

private lemma evalMinus_two_pi_sub (m : ℕ) (P : TwoZoneTrigCoeffs) (θ : ℝ) :
    P.evalMinus m (2 * π - θ) = trigPoly m (fun k ↦ -P.aM k) P.bM θ := by
  simp only [TwoZoneTrigCoeffs.evalMinus_apply, trigPoly_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sin_nat_mul_two_pi_sub_pi, cos_nat_mul_two_pi_sub_pi]
  ring

private lemma integral_cos_zero_pi_of_pos {k : ℕ} (hk : 1 ≤ k) :
    (∫ θ in (0 : ℝ)..π, cos ((k : ℝ) * θ)) = 0 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd : ∀ t ∈ uIcc (0 : ℝ) π,
      HasDerivAt (fun s ↦ sin ((k : ℝ) * s) / (k : ℝ)) (cos ((k : ℝ) * t)) t := fun t _ ↦ by
    have h1 := ((hasDerivAt_sin ((k : ℝ) * t)).comp t
      ((hasDerivAt_id t).const_mul (k : ℝ))).div_const (k : ℝ)
    refine h1.congr_deriv ?_
    simp only [mul_one]; field_simp [hk0]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 π)]
  have hsin : sin ((k : ℝ) * π) = 0 := Real.sin_nat_mul_pi k
  simp [hsin]

/-- Under Assumption `(H)`, the mean drift at `θ₁ = π` reduces to `π * (P₁.bP 0 + P₁.bM 0)`. -/
theorem zoneMeanDrift_pi_eq_of_assumptionH {m : ℕ} {P₁ : TwoZoneTrigCoeffs}
    (hH : AssumptionH m P₁) :
    zoneMeanDrift π m P₁ = π * (P₁.bP 0 + P₁.bM 0) := by
  have hsub : (∫ θ in π..(2 * π), P₁.evalMinus m θ) =
      ∫ θ in (0 : ℝ)..π, trigPoly m (fun k ↦ -P₁.aM k) P₁.bM θ := by
    have hic := intervalIntegral.integral_comp_sub_left (a := 0) (b := π)
      (fun θ ↦ P₁.evalMinus m θ) (2 * π)
    simp only [sub_zero, show (2 * π - π : ℝ) = π by ring] at hic
    rw [← hic]
    exact intervalIntegral.integral_congr fun θ _ ↦ evalMinus_two_pi_sub m P₁ θ
  have hc1 : Continuous (P₁.evalPlus m) :=
    (contDiff_trigPoly m P₁.aP P₁.bP (n := 0)).continuous.congr
      fun θ ↦ (TwoZoneTrigCoeffs.evalPlus_apply m P₁ θ).symm
  have hc2 : Continuous (trigPoly m (fun k ↦ -P₁.aM k) P₁.bM) :=
    (contDiff_trigPoly m (fun k ↦ -P₁.aM k) P₁.bM (n := 0)).continuous
  have hadd : (fun θ ↦ P₁.evalPlus m θ + trigPoly m (fun k ↦ -P₁.aM k) P₁.bM θ) =
      fun θ ↦ (P₁.bP 0 + P₁.bM 0) +
        ∑ k ∈ Finset.Icc 1 m, (P₁.bP k + P₁.bM k) * cos ((k : ℝ) * θ) := by
    ext θ
    rw [TwoZoneTrigCoeffs.evalPlus_apply, trigPoly_eq_const_add_Icc, trigPoly_eq_const_add_Icc]
    have hsum : (∑ k ∈ Finset.Icc 1 m,
          (P₁.aP k * sin ((k : ℝ) * θ) + P₁.bP k * cos ((k : ℝ) * θ))) +
        (∑ k ∈ Finset.Icc 1 m, (-P₁.aM k * sin ((k : ℝ) * θ) + P₁.bM k * cos ((k : ℝ) * θ))) =
        ∑ k ∈ Finset.Icc 1 m, (P₁.bP k + P₁.bM k) * cos ((k : ℝ) * θ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hH k hk]; ring
    linarith
  have hci : ∀ k ∈ Finset.Icc 1 m, IntervalIntegrable
      (fun θ ↦ (P₁.bP k + P₁.bM k) * cos ((k : ℝ) * θ)) volume 0 π := fun k _ ↦
    (continuous_const.mul (continuous_cos.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 π
  have hsumi : IntervalIntegrable
      (fun θ ↦ ∑ k ∈ Finset.Icc 1 m, (P₁.bP k + P₁.bM k) * cos ((k : ℝ) * θ)) volume 0 π := by
    have heq : (fun θ ↦ ∑ k ∈ Finset.Icc 1 m, (P₁.bP k + P₁.bM k) * cos ((k : ℝ) * θ)) =
        ∑ k ∈ Finset.Icc 1 m, fun θ ↦ (P₁.bP k + P₁.bM k) * cos ((k : ℝ) * θ) :=
      funext fun θ ↦ by simp only [Finset.sum_apply]
    rw [heq]; exact IntervalIntegrable.sum (Finset.Icc 1 m) hci
  rw [zoneMeanDrift_apply, hsub, ← intervalIntegral.integral_add (hc1.intervalIntegrable 0 π)
      (hc2.intervalIntegrable 0 π),
    hadd, intervalIntegral.integral_add intervalIntegrable_const hsumi,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_finsetSum hci]
  have h0 : (∑ k ∈ Finset.Icc 1 m, ∫ θ in (0 : ℝ)..π, (P₁.bP k + P₁.bM k) * cos ((k : ℝ) * θ)) =
      0 := Finset.sum_eq_zero fun k hk ↦ by
    rw [intervalIntegral.integral_const_mul, integral_cos_zero_pi_of_pos (Finset.mem_Icc.mp hk).1,
      mul_zero]
  rw [h0, add_zero]

private lemma intervalIntegrable_eval_pi (m : ℕ) (P : TwoZoneTrigCoeffs) (a b : ℝ) :
    IntervalIntegrable (fun s ↦ P.eval m π s) volume a b := by
  have heq : (fun s ↦ P.eval m π s) = fun s ↦ if s < π then P.evalPlus m s else P.evalMinus m s :=
    funext (TwoZoneTrigCoeffs.eval_apply m π P)
  have hc1 : Continuous (P.evalPlus m) :=
    (contDiff_trigPoly m P.aP P.bP (n := 0)).continuous.congr
      fun s ↦ (TwoZoneTrigCoeffs.evalPlus_apply m P s).symm
  have hc2 : Continuous (P.evalMinus m) :=
    (contDiff_trigPoly m P.aM P.bM (n := 0)).continuous.congr
      fun s ↦ (TwoZoneTrigCoeffs.evalMinus_apply m P s).symm
  rw [heq]
  exact ((hc1.norm.add hc2.norm).intervalIntegrable a b).mono_fun'
    ((hc1.measurable.ite measurableSet_Iio hc2.measurable).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun s ↦ by
      dsimp only; split_ifs
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · exact le_add_of_nonneg_left (norm_nonneg _))

private lemma integral_diff_two_pi_sub_pi {m : ℕ} {P₁ : TwoZoneTrigCoeffs}
    (hH : AssumptionH m P₁) (hb0 : P₁.bP 0 + P₁.bM 0 = 0) {θ : ℝ} (_h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    (∫ s in (0 : ℝ)..θ, P₁.eval m π s) - (∫ s in (0 : ℝ)..(2 * π - θ), P₁.eval m π s) =
      ∑ k ∈ Finset.Icc 1 m, ((P₁.bP k + P₁.bM k) / (k : ℝ)) * sin ((k : ℝ) * θ) := by
  have hint := intervalIntegrable_eval_pi m P₁
  have h1 : (∫ s in (0 : ℝ)..θ, P₁.eval m π s) - (∫ s in (0 : ℝ)..(2 * π - θ), P₁.eval m π s) =
      -((∫ s in θ..π, P₁.eval m π s) + ∫ s in π..(2 * π - θ), P₁.eval m π s) := by
    have ha := intervalIntegral.integral_add_adjacent_intervals (hint 0 θ) (hint θ π)
    have hb := intervalIntegral.integral_add_adjacent_intervals (hint 0 π) (hint π (2 * π - θ))
    linarith
  have hp : (∫ s in θ..π, P₁.eval m π s) = ∫ s in θ..π, P₁.evalPlus m s := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ s ∂volume, s ≠ π := MeasureTheory.ae_iff.mpr (by simp)
    filter_upwards [hne] with s hs hmem
    rw [uIoc_of_le hπ] at hmem
    have hlt : s < π := lt_of_le_of_ne hmem.2 hs
    rw [TwoZoneTrigCoeffs.eval_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
  have hm : (∫ s in π..(2 * π - θ), P₁.eval m π s) = ∫ s in π..(2 * π - θ), P₁.evalMinus m s := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hmem ↦ ?_)
    rw [uIoc_of_le (by linarith : π ≤ 2 * π - θ)] at hmem
    rw [TwoZoneTrigCoeffs.eval_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hmem.1.le))]
  have hsub : (∫ s in π..(2 * π - θ), P₁.evalMinus m s) =
      ∫ s in θ..π, trigPoly m (fun k ↦ -P₁.aM k) P₁.bM s := by
    have hic := intervalIntegral.integral_comp_sub_left (a := θ) (b := π)
      (fun s ↦ P₁.evalMinus m s) (2 * π)
    rw [show (2 * π - π : ℝ) = π by ring] at hic
    rw [← hic]
    exact intervalIntegral.integral_congr fun s _ ↦ evalMinus_two_pi_sub m P₁ s
  have hc1 : Continuous (P₁.evalPlus m) :=
    (contDiff_trigPoly m P₁.aP P₁.bP (n := 0)).continuous.congr
      fun s ↦ (TwoZoneTrigCoeffs.evalPlus_apply m P₁ s).symm
  have hc2 : Continuous (trigPoly m (fun k ↦ -P₁.aM k) P₁.bM) :=
    (contDiff_trigPoly m (fun k ↦ -P₁.aM k) P₁.bM (n := 0)).continuous
  have heq_integrand : (fun s ↦ P₁.evalPlus m s + trigPoly m (fun k ↦ -P₁.aM k) P₁.bM s) =
      fun s ↦ ∑ k ∈ Finset.Icc 1 m, (P₁.bP k + P₁.bM k) * cos ((k : ℝ) * s) := by
    ext s
    rw [TwoZoneTrigCoeffs.evalPlus_apply, trigPoly_eq_const_add_Icc, trigPoly_eq_const_add_Icc]
    have hsum : (∑ k ∈ Finset.Icc 1 m,
          (P₁.aP k * sin ((k : ℝ) * s) + P₁.bP k * cos ((k : ℝ) * s))) +
        (∑ k ∈ Finset.Icc 1 m,
          (-P₁.aM k * sin ((k : ℝ) * s) + P₁.bM k * cos ((k : ℝ) * s))) =
        ∑ k ∈ Finset.Icc 1 m, (P₁.bP k + P₁.bM k) * cos ((k : ℝ) * s) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hH k hk]; ring
    linarith
  have hci : ∀ k ∈ Finset.Icc 1 m, IntervalIntegrable
      (fun s ↦ (P₁.bP k + P₁.bM k) * cos ((k : ℝ) * s)) volume θ π := fun k _ ↦
    (continuous_const.mul (continuous_cos.comp
      (continuous_const.mul continuous_id))).intervalIntegrable θ π
  rw [h1, hp, hm, hsub, ← intervalIntegral.integral_add (hc1.intervalIntegrable θ π)
      (hc2.intervalIntegrable θ π), heq_integrand, intervalIntegral.integral_finsetSum hci,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd : ∀ s ∈ uIcc θ π,
      HasDerivAt (fun t ↦ ((P₁.bP k + P₁.bM k) / (k : ℝ)) * sin ((k : ℝ) * t))
        ((P₁.bP k + P₁.bM k) * cos ((k : ℝ) * s)) s := fun s _ ↦ by
    have hcos := ((hasDerivAt_sin ((k : ℝ) * s)).comp s
      ((hasDerivAt_id s).const_mul (k : ℝ))).const_mul ((P₁.bP k + P₁.bM k) / (k : ℝ))
    refine hcos.congr_deriv ?_
    simp only [mul_one]; field_simp [hk0]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hci k hk)]
  have hsin : sin ((k : ℝ) * π) = 0 := Real.sin_nat_mul_pi k
  rw [hsin, mul_zero, zero_sub, neg_neg]

end AssumptionHAndIBP

/-! ### 2. `piQuotPoly` Fourier Expansion and Integration by Parts for `I(ρ)` at `θ₁ = π` -/

section PiQuotPolyAndCor1Formula

/-- Quotient trigonometric polynomial `(Qtilde₁^+(θ) * P_o(θ - π)) / sin θ` of degree `2m - 1`
in the `θ₁ = π` integration by parts. -/
def piQuotPoly (m : ℕ) (s a b : ℕ → ℝ) (θ : ℝ) : ℝ :=
  trigPoly m a b θ * ∑ k ∈ Finset.Icc 1 m, s k * chebUTrig (k - 1) θ

theorem piQuotPoly_def (m : ℕ) (s a b : ℕ → ℝ) (θ : ℝ) :
    piQuotPoly m s a b θ =
      trigPoly m a b θ * ∑ k ∈ Finset.Icc 1 m, s k * chebUTrig (k - 1) θ := by rfl

@[simp, grind =]
theorem piQuotPoly_apply (m : ℕ) (s a b : ℕ → ℝ) (θ : ℝ) :
    piQuotPoly m s a b θ =
      trigPoly m a b θ * ∑ k ∈ Finset.Icc 1 m, s k * chebUTrig (k - 1) θ := by rfl

/-- Sine Fourier coefficients of `piQuotPoly` for `k = 1, ..., 2m - 1`. -/
def piQuotTrigA (m : ℕ) (s a : ℕ → ℝ) (k : ℕ) : ℝ :=
  (if k ∈ Finset.Icc 1 m then qHat11 m s * a k else 0) +
    ∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
      prop3QSum m s i * a l *
        ((if l + i = k then (1 : ℝ) else 0) +
          if Int.natAbs ((l : ℤ) - i) = k then (if i ≤ l then (1 : ℝ) else -1) else 0)

/-- Cosine Fourier coefficients of `piQuotPoly` for `k = 0, ..., 2m - 1`. -/
def piQuotTrigB (m : ℕ) (s b : ℕ → ℝ) (k : ℕ) : ℝ :=
  (if k ∈ Finset.Icc 0 m then qHat11 m s * b k else 0) +
    (if k ∈ Finset.Icc 1 (m - 1) then 2 * b 0 * prop3QSum m s k else 0) +
    ∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
      prop3QSum m s i * b l *
        ((if l + i = k then (1 : ℝ) else 0) +
          if Int.natAbs ((l : ℤ) - i) = k then (1 : ℝ) else 0)

theorem piQuotTrigA_def (m : ℕ) (s a : ℕ → ℝ) (k : ℕ) :
    piQuotTrigA m s a k =
      (if k ∈ Finset.Icc 1 m then qHat11 m s * a k else 0) +
        ∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
          prop3QSum m s i * a l *
            ((if l + i = k then (1 : ℝ) else 0) +
              if Int.natAbs ((l : ℤ) - i) = k then (if i ≤ l then (1 : ℝ) else -1) else 0) :=
  by rfl

theorem piQuotTrigB_def (m : ℕ) (s b : ℕ → ℝ) (k : ℕ) :
    piQuotTrigB m s b k =
      (if k ∈ Finset.Icc 0 m then qHat11 m s * b k else 0) +
        (if k ∈ Finset.Icc 1 (m - 1) then 2 * b 0 * prop3QSum m s k else 0) +
        ∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
          prop3QSum m s i * b l *
            ((if l + i = k then (1 : ℝ) else 0) +
              if Int.natAbs ((l : ℤ) - i) = k then (1 : ℝ) else 0) := by rfl

private lemma sum_Icc1_chebU (m : ℕ) (s : ℕ → ℝ) (θ : ℝ) :
    (∑ k ∈ Finset.Icc 1 m, s k * chebUTrig (k - 1) θ) =
      qHat11 m s + 2 * ∑ i ∈ Finset.Icc 1 (m - 1), prop3QSum m s i * cos ((i : ℝ) * θ) := by
  have heq : (∑ k ∈ Finset.Icc 1 m, s k * chebUTrig (k - 1) θ) =
      qHat11 m s + 2 * ∑ k ∈ Finset.Icc 1 m,
        s k * ∑ i ∈ (Finset.Icc 1 (k - 1)).filter (fun i ↦ Even (k - 1 - i)),
          cos ((i : ℝ) * θ) := by
    rw [Finset.mul_sum, qHat11_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [chebUTrig_apply]; ring
  have h12 : (∑ k ∈ Finset.Icc 1 m,
        s k * ∑ i ∈ (Finset.Icc 1 (k - 1)).filter (fun i ↦ Even (k - 1 - i)), cos ((i : ℝ) * θ)) =
      ∑ k ∈ Finset.Icc 2 m,
        s k * ∑ i ∈ (Finset.Icc 1 (k - 1)).filter (fun i ↦ Even (k - 1 - i)),
          cos ((i : ℝ) * θ) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hsp : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsp, Finset.sum_insert (by simp)]
      simp
  have hswap : (∑ k ∈ Finset.Icc 2 m,
        s k * ∑ i ∈ (Finset.Icc 1 (k - 1)).filter (fun i ↦ Even (k - 1 - i)), cos ((i : ℝ) * θ)) =
      ∑ i ∈ Finset.Icc 1 (m - 1), prop3QSum m s i * cos ((i : ℝ) * θ) := by
    have heq2 : ∀ k ∈ Finset.Icc 2 m,
        (s k * ∑ i ∈ (Finset.Icc 1 (k - 1)).filter (fun i ↦ Even (k - 1 - i)), cos ((i : ℝ) * θ)) =
          ∑ i ∈ Finset.Icc 1 (m - 1),
            if i ≤ k - 1 ∧ Even (k - 1 - i) then s k * cos ((i : ℝ) * θ) else 0 := fun k hk ↦ by
      have hk' := Finset.mem_Icc.mp hk
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i; simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨⟨h1, h2⟩, he⟩ ↦ ⟨⟨h1, by omega⟩, h2, he⟩,
        fun ⟨⟨h1, _⟩, h2, he⟩ ↦ ⟨⟨h1, h2⟩, he⟩⟩
    rw [Finset.sum_congr rfl heq2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_Icc.mp hi
    rw [prop3QSum_apply, Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    have hsub : ∀ k, k - 1 - i = k - (i + 1) := fun k ↦ by rw [Nat.sub_sub, add_comm 1 i]
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc, hsub]
    exact ⟨fun ⟨⟨h1, h2⟩, h3, he⟩ ↦ ⟨⟨by omega, h2⟩, he⟩,
      fun ⟨⟨h1, h2⟩, he⟩ ↦ ⟨⟨by omega, h2⟩, by omega, he⟩⟩
  rw [heq, h12, hswap]

private lemma two_cos_mul_sin' (i l : ℕ) (θ : ℝ) :
    2 * cos ((i : ℝ) * θ) * sin ((l : ℝ) * θ) =
      sin (((l + i : ℕ) : ℝ) * θ) +
        (if i ≤ l then (1 : ℝ) else -1) * sin ((Int.natAbs ((l : ℤ) - i) : ℝ) * θ) := by
  have hsin : (if i ≤ l then (1 : ℝ) else -1) * sin ((Int.natAbs ((l : ℤ) - i) : ℝ) * θ) =
      sin (((l : ℝ) - i) * θ) := by
    split_ifs with hil
    · have hn : Int.natAbs ((l : ℤ) - i) = l - i := by omega
      rw [hn, Nat.cast_sub hil, one_mul]
    · have hn : Int.natAbs ((l : ℤ) - i) = i - l := by omega
      rw [hn, Nat.cast_sub (by omega : l ≤ i),
        show ((i : ℝ) - l) * θ = -(((l : ℝ) - i) * θ) by ring, Real.sin_neg]
      ring
  rw [hsin]; push_cast; rw [add_mul, sub_mul, Real.sin_add, Real.sin_sub]; ring

private lemma two_cos_mul_cos' (i l : ℕ) (θ : ℝ) :
    2 * cos ((i : ℝ) * θ) * cos ((l : ℝ) * θ) =
      cos (((l + i : ℕ) : ℝ) * θ) + cos ((Int.natAbs ((l : ℤ) - i) : ℝ) * θ) := by
  have hcos : cos ((Int.natAbs ((l : ℤ) - i) : ℝ) * θ) = cos (((l : ℝ) - i) * θ) := by
    rcases le_total i l with hil | hli
    · have hn : Int.natAbs ((l : ℤ) - i) = l - i := by omega
      rw [hn, Nat.cast_sub hil]
    · have hn : Int.natAbs ((l : ℤ) - i) = i - l := by omega
      rw [hn, Nat.cast_sub hli, show ((i : ℝ) - l) * θ = -(((l : ℝ) - i) * θ) by ring,
        Real.cos_neg]
  rw [hcos]; push_cast; rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]; ring

/-- Exact identity expressing `piQuotPoly` as a `trigPoly` of degree `2m - 1` for `1 ≤ m`. -/
theorem piQuotPoly_eq_trigPoly {m : ℕ} (hm : 1 ≤ m) (s a b : ℕ → ℝ) (θ : ℝ) :
    piQuotPoly m s a b θ =
      trigPoly (2 * m - 1) (piQuotTrigA m s a) (piQuotTrigB m s b) θ := by
  rw [piQuotPoly_apply, sum_Icc1_chebU, trigPoly_eq_const_add_Icc m a b θ]
  have hq : qHat11 m s * (b 0 + ∑ l ∈ Finset.Icc 1 m, (a l * sin ((l : ℝ) * θ) +
        b l * cos ((l : ℝ) * θ))) =
      (∑ k ∈ Finset.range (2 * m),
        (if k ∈ Finset.Icc 1 m then qHat11 m s * a k else 0) * sin ((k : ℝ) * θ)) +
      (∑ k ∈ Finset.range (2 * m),
        (if k ∈ Finset.Icc 0 m then qHat11 m s * b k else 0) * cos ((k : ℝ) * θ)) := by
    have ha_s : (∑ k ∈ Finset.range (2 * m),
          (if k ∈ Finset.Icc 1 m then qHat11 m s * a k else 0) * sin ((k : ℝ) * θ)) =
        ∑ l ∈ Finset.Icc 1 m, qHat11 m s * (a l * sin ((l : ℝ) * θ)) := by
      have hsub : Finset.Icc 1 m ⊆ Finset.range (2 * m) := fun k hk ↦
        Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega)
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hb_s : (∑ k ∈ Finset.range (2 * m),
          (if k ∈ Finset.Icc 0 m then qHat11 m s * b k else 0) * cos ((k : ℝ) * θ)) =
        qHat11 m s * b 0 + ∑ l ∈ Finset.Icc 1 m, qHat11 m s * (b l * cos ((l : ℝ) * θ)) := by
      have hsub : Finset.Icc 0 m ⊆ Finset.range (2 * m) := fun k hk ↦
        Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega)
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
        show Finset.Icc 0 m = insert 0 (Finset.Icc 1 m) by
          ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp)]
      simp only [Nat.cast_zero, zero_mul, cos_zero, mul_one]
      congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [ha_s, hb_s, mul_add, Finset.mul_sum]
    simp_rw [mul_add]; rw [Finset.sum_add_distrib]; ring
  have hb0 : b 0 * (2 * ∑ i ∈ Finset.Icc 1 (m - 1), prop3QSum m s i * cos ((i : ℝ) * θ)) =
      ∑ k ∈ Finset.range (2 * m),
        (if k ∈ Finset.Icc 1 (m - 1) then 2 * b 0 * prop3QSum m s k else 0) *
          cos ((k : ℝ) * θ) := by
    have hsub : Finset.Icc 1 (m - 1) ⊆ Finset.range (2 * m) := fun k hk ↦
      Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega)
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcross :
      (∑ l ∈ Finset.Icc 1 m, (a l * sin ((l : ℝ) * θ) + b l * cos ((l : ℝ) * θ))) *
        (2 * ∑ i ∈ Finset.Icc 1 (m - 1), prop3QSum m s i * cos ((i : ℝ) * θ)) =
      (∑ k ∈ Finset.range (2 * m),
        (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1), prop3QSum m s i * a l *
          ((if l + i = k then (1 : ℝ) else 0) +
            if Int.natAbs ((l : ℤ) - i) = k then (if i ≤ l then (1 : ℝ) else -1) else 0)) *
          sin ((k : ℝ) * θ)) +
      (∑ k ∈ Finset.range (2 * m),
        (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1), prop3QSum m s i * b l *
          ((if l + i = k then (1 : ℝ) else 0) +
            if Int.natAbs ((l : ℤ) - i) = k then (1 : ℝ) else 0)) * cos ((k : ℝ) * θ)) := by
    have hprod :
        (∑ l ∈ Finset.Icc 1 m, (a l * sin ((l : ℝ) * θ) + b l * cos ((l : ℝ) * θ))) *
          (2 * ∑ i ∈ Finset.Icc 1 (m - 1), prop3QSum m s i * cos ((i : ℝ) * θ)) =
        ∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
          (prop3QSum m s i * a l * (sin (((l + i : ℕ) : ℝ) * θ) +
              (if i ≤ l then (1 : ℝ) else -1) * sin ((Int.natAbs ((l : ℤ) - i) : ℝ) * θ)) +
            prop3QSum m s i * b l *
              (cos (((l + i : ℕ) : ℝ) * θ) + cos ((Int.natAbs ((l : ℤ) - i) : ℝ) * θ))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 := two_cos_mul_sin' i l θ
      have h2 := two_cos_mul_cos' i l θ
      calc (a l * sin ((l : ℝ) * θ) + b l * cos ((l : ℝ) * θ)) *
            (2 * (prop3QSum m s i * cos ((i : ℝ) * θ)))
          = prop3QSum m s i * a l * (2 * cos ((i : ℝ) * θ) * sin ((l : ℝ) * θ)) +
              prop3QSum m s i * b l * (2 * cos ((i : ℝ) * θ) * cos ((l : ℝ) * θ)) := by ring
        _ = _ := by rw [h1, h2]
    have hswapA :
        (∑ k ∈ Finset.range (2 * m),
          (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1), prop3QSum m s i * a l *
            ((if l + i = k then (1 : ℝ) else 0) +
              if Int.natAbs ((l : ℤ) - i) = k then (if i ≤ l then (1 : ℝ) else -1) else 0)) *
            sin ((k : ℝ) * θ)) =
        ∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1), prop3QSum m s i * a l *
          (sin (((l + i : ℕ) : ℝ) * θ) +
            (if i ≤ l then (1 : ℝ) else -1) * sin ((Int.natAbs ((l : ℤ) - i) : ℝ) * θ)) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hl' := Finset.mem_Icc.mp hl; have hi' := Finset.mem_Icc.mp hi
      have h1 : l + i < 2 * m := by omega
      have h2 : Int.natAbs ((l : ℤ) - i) < 2 * m := by omega
      simp_rw [mul_assoc (prop3QSum m s i * a l), ← Finset.mul_sum, add_mul, ite_mul,
        zero_mul, one_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_range,
        ite_eq_left h1, ite_eq_left h2]
    have hswapB :
        (∑ k ∈ Finset.range (2 * m),
          (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1), prop3QSum m s i * b l *
            ((if l + i = k then (1 : ℝ) else 0) +
              if Int.natAbs ((l : ℤ) - i) = k then (1 : ℝ) else 0)) * cos ((k : ℝ) * θ)) =
        ∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1), prop3QSum m s i * b l *
          (cos (((l + i : ℕ) : ℝ) * θ) + cos ((Int.natAbs ((l : ℤ) - i) : ℝ) * θ)) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hl' := Finset.mem_Icc.mp hl; have hi' := Finset.mem_Icc.mp hi
      have h1 : l + i < 2 * m := by omega
      have h2 : Int.natAbs ((l : ℤ) - i) < 2 * m := by omega
      simp_rw [mul_assoc (prop3QSum m s i * b l), ← Finset.mul_sum, add_mul, ite_mul,
        zero_mul, one_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_range,
        ite_eq_left h1, ite_eq_left h2]
    rw [hprod]
    have hsplit : (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
          (prop3QSum m s i * a l * (sin (((l + i : ℕ) : ℝ) * θ) +
              (if i ≤ l then (1 : ℝ) else -1) * sin ((Int.natAbs ((l : ℤ) - i) : ℝ) * θ)) +
            prop3QSum m s i * b l *
              (cos (((l + i : ℕ) : ℝ) * θ) + cos ((Int.natAbs ((l : ℤ) - i) : ℝ) * θ)))) =
        (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
          prop3QSum m s i * a l * (sin (((l + i : ℕ) : ℝ) * θ) +
            (if i ≤ l then (1 : ℝ) else -1) * sin ((Int.natAbs ((l : ℤ) - i) : ℝ) * θ))) +
        ∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1),
          prop3QSum m s i * b l *
            (cos (((l + i : ℕ) : ℝ) * θ) + cos ((Int.natAbs ((l : ℤ) - i) : ℝ) * θ)) := by
      simp_rw [Finset.sum_add_distrib]
    rw [hsplit, hswapA, hswapB]
  have htrig : trigPoly (2 * m - 1) (piQuotTrigA m s a) (piQuotTrigB m s b) θ =
      (∑ k ∈ Finset.range (2 * m), piQuotTrigA m s a k * sin ((k : ℝ) * θ)) +
        ∑ k ∈ Finset.range (2 * m), piQuotTrigB m s b k * cos ((k : ℝ) * θ) := by
    rw [trigPoly_apply, show (2 * m - 1) + 1 = 2 * m by omega, Finset.sum_add_distrib]
  have hsplitA : (∑ k ∈ Finset.range (2 * m), piQuotTrigA m s a k * sin ((k : ℝ) * θ)) =
      (∑ k ∈ Finset.range (2 * m),
        (if k ∈ Finset.Icc 1 m then qHat11 m s * a k else 0) * sin ((k : ℝ) * θ)) +
      ∑ k ∈ Finset.range (2 * m),
        (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1), prop3QSum m s i * a l *
          ((if l + i = k then (1 : ℝ) else 0) +
            if Int.natAbs ((l : ℤ) - i) = k then (if i ≤ l then (1 : ℝ) else -1) else 0)) *
          sin ((k : ℝ) * θ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [piQuotTrigA_def]; ring
  have hsplitB : (∑ k ∈ Finset.range (2 * m), piQuotTrigB m s b k * cos ((k : ℝ) * θ)) =
      (∑ k ∈ Finset.range (2 * m),
        (if k ∈ Finset.Icc 0 m then qHat11 m s * b k else 0) * cos ((k : ℝ) * θ)) +
      (∑ k ∈ Finset.range (2 * m),
        (if k ∈ Finset.Icc 1 (m - 1) then 2 * b 0 * prop3QSum m s k else 0) *
          cos ((k : ℝ) * θ)) +
      ∑ k ∈ Finset.range (2 * m),
        (∑ l ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 (m - 1), prop3QSum m s i * b l *
          ((if l + i = k then (1 : ℝ) else 0) +
            if Int.natAbs ((l : ℤ) - i) = k then (1 : ℝ) else 0)) * cos ((k : ℝ) * θ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [piQuotTrigB_def]; ring
  rw [htrig, hsplitA, hsplitB]
  calc (b 0 + ∑ l ∈ Finset.Icc 1 m, (a l * sin ((l : ℝ) * θ) + b l * cos ((l : ℝ) * θ))) *
        (qHat11 m s + 2 * ∑ i ∈ Finset.Icc 1 (m - 1), prop3QSum m s i * cos ((i : ℝ) * θ))
      = qHat11 m s * (b 0 + ∑ l ∈ Finset.Icc 1 m,
          (a l * sin ((l : ℝ) * θ) + b l * cos ((l : ℝ) * θ))) +
        b 0 * (2 * ∑ i ∈ Finset.Icc 1 (m - 1), prop3QSum m s i * cos ((i : ℝ) * θ)) +
        (∑ l ∈ Finset.Icc 1 m, (a l * sin ((l : ℝ) * θ) + b l * cos ((l : ℝ) * θ))) *
          (2 * ∑ i ∈ Finset.Icc 1 (m - 1), prop3QSum m s i * cos ((i : ℝ) * θ)) := by ring
    _ = _ := by rw [hq, hb0, hcross]; ring

private lemma hasDerivAt_trigPoly (N : ℕ) (A B : ℕ → ℝ) (θ : ℝ) :
    HasDerivAt (trigPoly N A B)
      (trigPoly N (fun k ↦ -(k : ℝ) * B k) (fun k ↦ (k : ℝ) * A k) θ) θ := by
  have hfn : trigPoly N A B = fun t ↦ ∑ k ∈ Finset.range (N + 1),
      (A k * sin ((k : ℝ) * t) + B k * cos ((k : ℝ) * t)) := funext (trigPoly_apply N A B)
  rw [hfn, trigPoly_apply]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have h1 := ((hasDerivAt_sin ((k : ℝ) * θ)).comp θ
    ((hasDerivAt_id θ).const_mul (k : ℝ))).const_mul (A k)
  have h2 := ((hasDerivAt_cos ((k : ℝ) * θ)).comp θ
    ((hasDerivAt_id θ).const_mul (k : ℝ))).const_mul (B k)
  refine (h1.add h2).congr_deriv ?_
  simp only [mul_one]; ring

/-- Integration-by-parts reduction for `α * I(ρ)` at `θ₁ = π` under `M₁ ≡ 0` and Assumption
`(H)`. -/
theorem signedSecondOrderI_pi_mul_alpha_eq {C : Set ℝ}
    (hC : C = reducedNegComponent ∨ C = reducedPosComponent) {m : ℕ} (hm : 1 ≤ m)
    (P₁ : TwoZoneTrigCoeffs) {Qtilde₁ : TwoZoneTrigCoeffs} {α : ℝ} (hα : ∀ j : ℕ, α ≠ j)
    (hM1 : ∀ ρ' ∈ C, abelM1 π m P₁ Qtilde₁ α ρ' = 0) (hH : AssumptionH m P₁)
    {ρ : ℝ} (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) :
    let s : ℕ → ℝ := fun k ↦ (P₁.bP k + P₁.bM k) / (k : ℝ)
    let A : ℕ → ℝ := piQuotTrigA m s Qtilde₁.aP
    let B : ℕ → ℝ := piQuotTrigB m s Qtilde₁.bP
    α * signedSecondOrderI π m P₁ Qtilde₁ α ρ =
      piQuotPoly m s Qtilde₁.aP Qtilde₁.bP π * |ρ + 2| ^ α -
        piQuotPoly m s Qtilde₁.aP Qtilde₁.bP 0 * |ρ| ^ α +
        ∫ θ in (0 : ℝ)..π,
          trigPoly (2 * m - 1) (fun k ↦ (k : ℝ) * B k) (fun k ↦ -(k : ℝ) * A k) θ *
            |1 + ρ - cos θ| ^ α := by
  intro s A B
  obtain ⟨hdrift, hodd, -, -, hpi_b, hpi_a⟩ :=
    prop1_add_one hC ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩ hα hM1 (fun h ↦ by
      exfalso; linarith [Real.pi_pos])
  have hb0_sum : P₁.bP 0 + P₁.bM 0 = 0 := by
    rw [zoneMeanDrift_pi_eq_of_assumptionH hH] at hdrift
    exact (mul_eq_zero.mp hdrift).resolve_left Real.pi_pos.ne'
  let w : ℝ → ℝ := fun θ ↦ |1 + ρ - cos θ| ^ α
  let w' : ℝ → ℝ := fun θ ↦ (α * |1 + ρ - cos θ| ^ α / (1 + ρ - cos θ)) * sin θ
  have hw_deriv : ∀ θ : ℝ, HasDerivAt w (w' θ) θ := fun θ ↦ by
    simpa only [w, w', unperturbedOrbit_eq_one_add] using hasDerivAt_abs_unperturbedOrbit_rpow hρ
  let F : ℝ → ℝ := fun θ ↦
    Qtilde₁.eval m π θ * (|unperturbedOrbit ρ θ| ^ α / unperturbedOrbit ρ θ) *
      ∫ t in (0 : ℝ)..θ, P₁.eval m π t
  have hQ_neg : ∀ θ : ℝ, θ ∈ Ioo 0 π →
      Qtilde₁.eval m π (2 * π - θ) = -Qtilde₁.evalPlus m θ := fun θ hθ ↦ by
    have ht : θ - π ≠ 0 := by linarith [hθ.2]
    have h1 := hodd (θ - π) ht
    have he1 : -(θ - π) + π = 2 * π - θ := by ring
    have he2 : (θ - π) + π = θ := by ring
    rw [he1, he2, TwoZoneTrigCoeffs.eval_apply,
      ite_eq_right (by linarith [hθ.2] : ¬ (2 * π - θ < π)),
      TwoZoneTrigCoeffs.eval_apply, ite_eq_left hθ.2] at h1
    rw [TwoZoneTrigCoeffs.eval_apply, ite_eq_right (by linarith [hθ.2] : ¬ (2 * π - θ < π))]
    exact h1
  have hint_F : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b ↦ by
    let LP : ℝ → ℝ := fun θ ↦ ∫ t in (0 : ℝ)..θ, P₁.eval m π t
    have hLP : Continuous LP :=
      intervalIntegral.continuous_primitive (intervalIntegrable_eval_pi m P₁) 0
    have hw_cont : Continuous (fun θ ↦ |unperturbedOrbit ρ θ| ^ α / unperturbedOrbit ρ θ) := by
      have hy : Continuous (fun θ ↦ unperturbedOrbit ρ θ) := by
        rw [show (fun θ ↦ unperturbedOrbit ρ θ) = fun θ ↦ 1 + ρ - cos θ from
          funext (unperturbedOrbit_eq_one_add ρ)]
        exact continuous_const.sub continuous_cos
      have ha : Continuous (fun θ ↦ |unperturbedOrbit ρ θ| ^ α) := by
        rw [show (fun θ ↦ |unperturbedOrbit ρ θ| ^ α) = fun θ ↦ |1 + ρ - cos θ| ^ α from
          funext fun θ ↦ congrArg (fun x ↦ |x| ^ α) (unperturbedOrbit_eq_one_add ρ θ)]
        exact continuous_abs_one_add_sub_cos_rpow hρ α
      exact ha.div hy fun θ ↦ unperturbedOrbit_ne_zero hρ
    have hc1 : Continuous (Qtilde₁.evalPlus m) :=
      (contDiff_trigPoly m Qtilde₁.aP Qtilde₁.bP (n := 0)).continuous.congr
        fun θ ↦ (TwoZoneTrigCoeffs.evalPlus_apply m Qtilde₁ θ).symm
    have hc2 : Continuous (Qtilde₁.evalMinus m) :=
      (contDiff_trigPoly m Qtilde₁.aM Qtilde₁.bM (n := 0)).continuous.congr
        fun θ ↦ (TwoZoneTrigCoeffs.evalMinus_apply m Qtilde₁ θ).symm
    let Fp := fun θ ↦ Qtilde₁.evalPlus m θ * (|unperturbedOrbit ρ θ| ^ α /
      unperturbedOrbit ρ θ) * LP θ
    let Fm := fun θ ↦ Qtilde₁.evalMinus m θ * (|unperturbedOrbit ρ θ| ^ α /
      unperturbedOrbit ρ θ) * LP θ
    have hFp : Continuous Fp := (hc1.mul hw_cont).mul hLP
    have hFm : Continuous Fm := (hc2.mul hw_cont).mul hLP
    have heq : F = fun θ ↦ if θ < π then Fp θ else Fm θ := by
      ext θ; dsimp only [F, Fp, Fm, LP]; rw [TwoZoneTrigCoeffs.eval_apply]; split_ifs <;> rfl
    rw [heq]
    exact ((hFp.norm.add hFm.norm).intervalIntegrable a b).mono_fun'
      ((hFp.measurable.ite measurableSet_Iio hFm.measurable).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun θ ↦ by
        dsimp only; split_ifs
        · exact le_add_of_nonneg_right (norm_nonneg _)
        · exact le_add_of_nonneg_left (norm_nonneg _))
  have hI_fold : signedSecondOrderI π m P₁ Qtilde₁ α ρ =
      ∫ θ in (0 : ℝ)..π,
        Qtilde₁.evalPlus m θ * (|unperturbedOrbit ρ θ| ^ α / unperturbedOrbit ρ θ) *
          ((∫ t in (0 : ℝ)..θ, P₁.eval m π t) - ∫ t in (0 : ℝ)..(2 * π - θ), P₁.eval m π t) := by
    rw [signedSecondOrderI_apply]
    change (∫ θ in (0 : ℝ)..(2 * π), F θ) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_F 0 π) (hint_F π (2 * π))]
    have hpi_sub : (∫ θ in π..(2 * π), F θ) = ∫ θ in (0 : ℝ)..π, F (2 * π - θ) := by
      have hic := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) F (2 * π)
      simp only [sub_zero, show (2 * π - π : ℝ) = π by ring] at hic
      exact hic.symm
    have hint_sub : IntervalIntegrable (fun θ ↦ F (2 * π - θ)) volume 0 π := by
      have hsub := (hint_F π (2 * π)).comp_sub_left (2 * π)
      rw [show (2 * π - π : ℝ) = π by ring, show (2 * π - 2 * π : ℝ) = 0 by ring] at hsub
      exact hsub.symm
    rw [hpi_sub, ← intervalIntegral.integral_add (hint_F 0 π) hint_sub]
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ θ ∂volume, θ ≠ 0 ∧ θ ≠ π :=
      (MeasureTheory.ae_iff.mpr (by simp)).and (MeasureTheory.ae_iff.mpr (by simp))
    filter_upwards [hae] with θ hne hmem
    rw [uIoc_of_le Real.pi_pos.le] at hmem
    have hθ_oo : θ ∈ Ioo 0 π := ⟨lt_of_le_of_ne hmem.1.le hne.1.symm, lt_of_le_of_ne hmem.2 hne.2⟩
    have hQe : Qtilde₁.eval m π θ = Qtilde₁.evalPlus m θ := by
      rw [TwoZoneTrigCoeffs.eval_apply, ite_eq_left hθ_oo.2]
    have hy : unperturbedOrbit ρ (2 * π - θ) = unperturbedOrbit ρ θ := by
      simp only [unperturbedOrbit_eq_one_add, cos_two_pi_sub]
    dsimp only [F]
    rw [hQe, hQ_neg θ hθ_oo, hy]
    ring
  have hU_int : ∀ θ ∈ uIcc (0 : ℝ) π,
      α * (Qtilde₁.evalPlus m θ * (|unperturbedOrbit ρ θ| ^ α / unperturbedOrbit ρ θ) *
        ((∫ t in (0 : ℝ)..θ, P₁.eval m π t) - ∫ t in (0 : ℝ)..(2 * π - θ), P₁.eval m π t)) =
      piQuotPoly m s Qtilde₁.aP Qtilde₁.bP θ * w' θ := by
    intro θ hθ
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    rw [integral_diff_two_pi_sub_pi hH hb0_sum hθ.1 hθ.2, piQuotPoly_apply,
      ← TwoZoneTrigCoeffs.evalPlus_apply]
    have hsum : (∑ k ∈ Finset.Icc 1 m, s k * sin ((k : ℝ) * θ)) =
        (∑ k ∈ Finset.Icc 1 m, s k * chebUTrig (k - 1) θ) * sin θ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [mul_assoc, chebUTrig_mul_sin (k - 1) θ, show (k - 1 + 1 : ℕ) = k by omega]
    dsimp only [s, w']
    rw [hsum, unperturbedOrbit_eq_one_add]
    ring
  have hfn_eq : piQuotPoly m s Qtilde₁.aP Qtilde₁.bP =
      trigPoly (2 * m - 1) A B := funext (piQuotPoly_eq_trigPoly hm s Qtilde₁.aP Qtilde₁.bP)
  have hderiv_U : ∀ θ ∈ uIcc (0 : ℝ) π,
      HasDerivAt (piQuotPoly m s Qtilde₁.aP Qtilde₁.bP)
        (trigPoly (2 * m - 1) (fun k ↦ -(k : ℝ) * B k) (fun k ↦ (k : ℝ) * A k) θ) θ :=
    fun θ _ ↦ by rw [hfn_eq]; exact hasDerivAt_trigPoly (2 * m - 1) A B θ
  have hUc : Continuous (trigPoly (2 * m - 1) (fun k ↦ -(k : ℝ) * B k) (fun k ↦ (k : ℝ) * A k)) :=
    (contDiff_trigPoly (2 * m - 1) _ _ (n := 0)).continuous
  have hwc : Continuous w' := by
    have hw0 := continuous_abs_one_add_sub_cos_rpow hρ α
    exact ((continuous_const.mul hw0).div (continuous_const.sub continuous_cos)
      fun θ ↦ one_add_sub_cos_ne_zero hρ).mul continuous_sin
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := π)
    hderiv_U (fun θ _ ↦ hw_deriv θ) (hUc.intervalIntegrable 0 π) (hwc.intervalIntegrable 0 π)
  rw [hI_fold, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_congr hU_int, hibp]
  have hwπ : w π = |ρ + 2| ^ α := by
    dsimp only [w]; rw [cos_pi]; congr 1; ring_nf
  have hw0 : w 0 = |ρ| ^ α := by
    dsimp only [w]; rw [cos_zero]; congr 1; ring_nf
  have hneg : -(∫ θ in (0 : ℝ)..π,
        trigPoly (2 * m - 1) (fun k ↦ -(k : ℝ) * B k) (fun k ↦ (k : ℝ) * A k) θ * w θ) =
      ∫ θ in (0 : ℝ)..π,
        trigPoly (2 * m - 1) (fun k ↦ (k : ℝ) * B k) (fun k ↦ -(k : ℝ) * A k) θ * w θ := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [trigPoly_apply, ← neg_mul, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hwπ, hw0]
  linarith

/-- Proposition `cor1` (`equam2cor-1`) at `θ₁ = π` under `1 ≤ m`, `M₁ ≡ 0` on `C`, and
Assumption `(H)`. -/
theorem cor1_formula {C : Set ℝ} (hC : C = reducedNegComponent ∨ C = reducedPosComponent)
    {m : ℕ} (hm : 1 ≤ m) (P₁ P₂ : TwoZoneTrigCoeffs) {Qtilde₁ Qtilde₂ : TwoZoneTrigCoeffs}
    {α : ℝ} (hα : ∀ j : ℕ, α ≠ j) (hM1 : ∀ ρ' ∈ C, abelM1 π m P₁ Qtilde₁ α ρ' = 0)
    (hH : AssumptionH m P₁) {ρ : ℝ} (hρ : ρ ∈ reducedNegComponent ∪ reducedPosComponent) :
    let s : ℕ → ℝ := fun k ↦ (P₁.bP k + P₁.bM k) / (k : ℝ)
    let A : ℕ → ℝ := piQuotTrigA m s Qtilde₁.aP
    let B : ℕ → ℝ := piQuotTrigB m s Qtilde₁.bP
    let varpi₁ : ℝ := -piQuotPoly m s Qtilde₁.aP Qtilde₁.bP 0
    let varpi₂ : ℝ := piQuotPoly m s Qtilde₁.aP Qtilde₁.bP π
    let lam : ℕ → ℝ := fun k ↦ (if k ≤ m then Qtilde₂.aP k - Qtilde₂.aM k else 0) + (k : ℝ) * B k
    let μ : ℕ → ℝ := fun k ↦ (if k ≤ m then Qtilde₂.bP k + Qtilde₂.bM k else 0) - (k : ℝ) * A k
    abelM2 π m P₁ P₂ Qtilde₁ Qtilde₂ α ρ =
      zoneMeanDrift π m P₂ + varpi₁ * |ρ| ^ α + varpi₂ * |ρ + 2| ^ α +
        ∑ k ∈ Finset.Icc 1 (2 * m - 1), lam k * integSin k 0 π ρ α +
        ∑ k ∈ Finset.range (2 * m), μ k * integCos k 0 π ρ α := by
  intro s A B varpi₁ varpi₂ lam μ
  have hθ₁ : π ∈ Ioc 0 (2 * π) := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hred := abelM2_eq_drift_add_signedI_of_M1_zero hC hθ₁ P₁ P₂ (Qtilde₂ := Qtilde₂) hα hM1
    (fun h ↦ by exfalso; linarith [Real.pi_pos]) hρ
  have hI := signedSecondOrderI_pi_mul_alpha_eq hC hm P₁ hα hM1 hH hρ
  have hQ2p : (∫ θ in (0 : ℝ)..π, Qtilde₂.evalPlus m θ * |1 + ρ - cos θ| ^ α) =
      ∑ k ∈ Finset.range (m + 1),
        (Qtilde₂.aP k * integSin k 0 π ρ α + Qtilde₂.bP k * integCos k 0 π ρ α) := by
    simp_rw [TwoZoneTrigCoeffs.evalPlus_apply]
    exact integral_trigPoly_mul_abs_rpow m Qtilde₂.aP Qtilde₂.bP 0 π hρ α
  have hQ2m : (∫ θ in π..(2 * π), Qtilde₂.evalMinus m θ * |1 + ρ - cos θ| ^ α) =
      ∑ k ∈ Finset.range (m + 1),
        (-Qtilde₂.aM k * integSin k 0 π ρ α + Qtilde₂.bM k * integCos k 0 π ρ α) := by
    simp_rw [TwoZoneTrigCoeffs.evalMinus_apply]
    rw [integral_trigPoly_mul_abs_rpow m Qtilde₂.aM Qtilde₂.bM π (2 * π) hρ α]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    obtain ⟨hS, hC, _⟩ := lemforSCD_part1 k π hρ α
    have hzero : integCos k π π ρ α = 0 := by
      rw [integCos_apply, intervalIntegral.integral_same]
    rw [hS, hC, hzero, mul_zero, add_zero]
    ring
  have hQ2_sum : (∫ θ in (0 : ℝ)..π, Qtilde₂.evalPlus m θ * |1 + ρ - cos θ| ^ α) +
      (∫ θ in π..(2 * π), Qtilde₂.evalMinus m θ * |1 + ρ - cos θ| ^ α) =
      (∑ k ∈ Finset.Icc 1 (2 * m - 1),
        (if k ≤ m then Qtilde₂.aP k - Qtilde₂.aM k else 0) * integSin k 0 π ρ α) +
      ∑ k ∈ Finset.range (2 * m),
        (if k ≤ m then Qtilde₂.bP k + Qtilde₂.bM k else 0) * integCos k 0 π ρ α := by
    rw [hQ2p, hQ2m, ← Finset.sum_add_distrib]
    have hsplit : (∑ k ∈ Finset.range (m + 1),
          ((Qtilde₂.aP k * integSin k 0 π ρ α + Qtilde₂.bP k * integCos k 0 π ρ α) +
           (-Qtilde₂.aM k * integSin k 0 π ρ α + Qtilde₂.bM k * integCos k 0 π ρ α))) =
        (∑ k ∈ Finset.range (m + 1), (Qtilde₂.aP k - Qtilde₂.aM k) * integSin k 0 π ρ α) +
        ∑ k ∈ Finset.range (m + 1), (Qtilde₂.bP k + Qtilde₂.bM k) * integCos k 0 π ρ α := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs_low : (∑ k ∈ Finset.range (m + 1), (Qtilde₂.aP k - Qtilde₂.aM k) * integSin k 0 π ρ α) =
        ∑ k ∈ Finset.Icc 1 m, (Qtilde₂.aP k - Qtilde₂.aM k) * integSin k 0 π ρ α := by
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m),
        show Finset.Ico 1 m.succ = Finset.Icc 1 m from Finset.Ico_succ_right_eq_Icc 1 m,
        integSin_zero, mul_zero, zero_add]
    have hsu : Finset.Icc 1 (2 * m - 1) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m - 1) := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hsd : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (2 * m - 1)) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
    have hs_pad : (∑ k ∈ Finset.Icc 1 m, (Qtilde₂.aP k - Qtilde₂.aM k) * integSin k 0 π ρ α) =
        ∑ k ∈ Finset.Icc 1 (2 * m - 1),
          (if k ≤ m then Qtilde₂.aP k - Qtilde₂.aM k else 0) * integSin k 0 π ρ α := by
      rw [hsu, Finset.sum_union hsd]
      have hhi : (∑ k ∈ Finset.Icc (m + 1) (2 * m - 1),
            (if k ≤ m then Qtilde₂.aP k - Qtilde₂.aM k else 0) * integSin k 0 π ρ α) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have := (Finset.mem_Icc.mp hk).1
          rw [ite_eq_right (by omega), zero_mul]
      have hlo : (∑ k ∈ Finset.Icc 1 m,
            (if k ≤ m then Qtilde₂.aP k - Qtilde₂.aM k else 0) * integSin k 0 π ρ α) =
          ∑ k ∈ Finset.Icc 1 m, (Qtilde₂.aP k - Qtilde₂.aM k) * integSin k 0 π ρ α :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [ite_eq_left (Finset.mem_Icc.mp hk).2]
      rw [hhi, hlo, add_zero]
    have hcu : Finset.range (2 * m) = Finset.range (m + 1) ∪ Finset.Icc (m + 1) (2 * m - 1) := by
      ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
    have hcd : Disjoint (Finset.range (m + 1)) (Finset.Icc (m + 1) (2 * m - 1)) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega
    have hc_pad : (∑ k ∈ Finset.range (m + 1),
          (Qtilde₂.bP k + Qtilde₂.bM k) * integCos k 0 π ρ α) =
        ∑ k ∈ Finset.range (2 * m),
          (if k ≤ m then Qtilde₂.bP k + Qtilde₂.bM k else 0) * integCos k 0 π ρ α := by
      rw [hcu, Finset.sum_union hcd]
      have hhi : (∑ k ∈ Finset.Icc (m + 1) (2 * m - 1),
            (if k ≤ m then Qtilde₂.bP k + Qtilde₂.bM k else 0) * integCos k 0 π ρ α) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have := (Finset.mem_Icc.mp hk).1
          rw [ite_eq_right (by omega), zero_mul]
      have hlo : (∑ k ∈ Finset.range (m + 1),
            (if k ≤ m then Qtilde₂.bP k + Qtilde₂.bM k else 0) * integCos k 0 π ρ α) =
          ∑ k ∈ Finset.range (m + 1), (Qtilde₂.bP k + Qtilde₂.bM k) * integCos k 0 π ρ α :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      rw [hhi, hlo, add_zero]
    rw [hsplit, hs_low, hs_pad, hc_pad]
  have hU_int : (∫ θ in (0 : ℝ)..π,
        trigPoly (2 * m - 1) (fun k ↦ (k : ℝ) * B k) (fun k ↦ -(k : ℝ) * A k) θ *
          |1 + ρ - cos θ| ^ α) =
      (∑ k ∈ Finset.Icc 1 (2 * m - 1), ((k : ℝ) * B k) * integSin k 0 π ρ α) +
      ∑ k ∈ Finset.range (2 * m), (-(k : ℝ) * A k) * integCos k 0 π ρ α := by
    rw [integral_trigPoly_mul_abs_rpow (2 * m - 1) _ _ 0 π hρ α,
      show (2 * m - 1) + 1 = 2 * m by omega, Finset.sum_add_distrib,
      Finset.sum_range_eq_add_Ico _ (by omega : 0 < 2 * m),
      show Finset.Ico 1 (2 * m) = Finset.Icc 1 (2 * m - 1) by ext k; simp; omega]
    simp only [Nat.cast_zero, zero_mul, integSin_zero, zero_add]
  have hlam : (∑ k ∈ Finset.Icc 1 (2 * m - 1), lam k * integSin k 0 π ρ α) =
      (∑ k ∈ Finset.Icc 1 (2 * m - 1),
        (if k ≤ m then Qtilde₂.aP k - Qtilde₂.aM k else 0) * integSin k 0 π ρ α) +
      ∑ k ∈ Finset.Icc 1 (2 * m - 1), ((k : ℝ) * B k) * integSin k 0 π ρ α := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by dsimp only [lam]; ring
  have hμ : (∑ k ∈ Finset.range (2 * m), μ k * integCos k 0 π ρ α) =
      (∑ k ∈ Finset.range (2 * m),
        (if k ≤ m then Qtilde₂.bP k + Qtilde₂.bM k else 0) * integCos k 0 π ρ α) +
      ∑ k ∈ Finset.range (2 * m), (-(k : ℝ) * A k) * integCos k 0 π ρ α := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by dsimp only [μ]; ring
  rw [hred, hI, hU_int, add_assoc (zoneMeanDrift π m P₂), hQ2_sum, hlam, hμ]
  dsimp only [varpi₁, varpi₂]
  ring

/-- Exact `Fin (4 * m + 2)` linear expansion of `prop37Tuple m α` into `1`, `|ρ|^α`, `|ρ + 2|^α`,
`S_k^{[0, π]}`, and `C_k^{[0, π]}`. -/
theorem sum_prop37Tuple {m : ℕ} (hm : 1 ≤ m) (α ρ c0 v1 v2 : ℝ) (lam μ : ℕ → ℝ) :
    let coeff : Fin (4 * m + 2) → ℝ := fun i ↦
      if i.1 = 0 then c0
      else if i.1 = 1 then v1
      else if i.1 = 2 then v2
      else if i.1 ≤ 2 * m + 2 then μ (i.1 - 3)
      else lam (4 * m + 2 - i.1)
    (∑ i : Fin (4 * m + 2), coeff i * prop37Tuple m α i ρ) =
      c0 + v1 * |ρ| ^ α + v2 * |ρ + 2| ^ α +
        ∑ k ∈ Finset.Icc 1 (2 * m - 1), lam k * integSin k 0 π ρ α +
        ∑ k ∈ Finset.range (2 * m), μ k * integCos k 0 π ρ α := by
  intro coeff
  let term : ℕ → ℝ := fun i ↦
    if hi : i < 4 * m + 2 then coeff ⟨i, hi⟩ * prop37Tuple m α ⟨i, hi⟩ ρ else 0
  have heq : (∑ i : Fin (4 * m + 2), coeff i * prop37Tuple m α i ρ) =
      ∑ i ∈ Finset.range (4 * m + 2), term i := by
    trans ∑ i : Fin (4 * m + 2), term i.1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [term]; rw [dite_eq_left i.isLt]
    · exact Fin.sum_univ_eq_sum_range term (4 * m + 2)
  rw [heq, show 4 * m + 2 = 3 + 2 * m + (2 * m - 1) by omega,
    Finset.sum_range_add, Finset.sum_range_add]
  have h012 : (∑ i ∈ Finset.range 3, term i) =
      c0 + v1 * |ρ| ^ α + v2 * |ρ + 2| ^ α := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have ht0 : term 0 = c0 := by
      dsimp only [term, coeff]
      rw [dite_eq_left (by omega : 0 < 4 * m + 2), ite_eq_left rfl]
      change _ * prop37Tuple m α 0 ρ = c0
      rw [prop37Tuple_zero, mul_one]
    have ht1 : term 1 = v1 * |ρ| ^ α := by
      dsimp only [term, coeff]
      rw [dite_eq_left (by omega : 1 < 4 * m + 2), ite_eq_right (by decide : 1 ≠ 0),
        ite_eq_left rfl]
      change _ * prop37Tuple m α 1 ρ = _
      rw [prop37Tuple_one]
    have ht2 : term 2 = v2 * |ρ + 2| ^ α := by
      dsimp only [term, coeff]
      rw [dite_eq_left (by omega : 2 < 4 * m + 2), ite_eq_right (by decide : 2 ≠ 0),
        ite_eq_right (by decide : 2 ≠ 1), ite_eq_left rfl, prop37Tuple_two hm]
    rw [ht0, ht1, ht2]
  have hcos : (∑ k ∈ Finset.range (2 * m), term (3 + k)) =
      ∑ k ∈ Finset.range (2 * m), μ k * integCos k 0 π ρ α := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    have hpt : prop37Tuple m α ⟨3 + k, by omega⟩ ρ = integCos k 0 π ρ α := by
      have hfin : (⟨3 + k, by omega⟩ : Fin (4 * m + 2)) = ⟨k + 3, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hfin, prop37Tuple_add_three_cos hm α (by omega : k ≤ 2 * m - 1)]
    dsimp only [term, coeff]
    rw [dite_eq_left (by omega : 3 + k < 4 * m + 2), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega : 3 + k ≤ 2 * m + 2), show 3 + k - 3 = k by omega, hpt]
  have hsin : (∑ j ∈ Finset.range (2 * m - 1), term (3 + 2 * m + j)) =
      ∑ k ∈ Finset.Icc 1 (2 * m - 1), lam k * integSin k 0 π ρ α := by
    refine Finset.sum_bij (fun j _ ↦ 2 * m - 1 - j)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega, by omega⟩)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
      (fun k hk ↦ ⟨2 * m - 1 - k, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩)
      fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj
    have hpt : prop37Tuple m α ⟨3 + 2 * m + j, by omega⟩ ρ =
        integSin (2 * m - 1 - j) 0 π ρ α := by
      have hfin : (⟨3 + 2 * m + j, by omega⟩ : Fin (4 * m + 2)) =
          ⟨4 * m + 2 - (2 * m - 1 - j), by omega⟩ := Fin.ext (by simp; omega)
      rw [hfin, prop37Tuple_add_three_sin hm α (by omega : 1 ≤ 2 * m - 1 - j) (by omega)]
    dsimp only [term, coeff]
    rw [dite_eq_left (by omega : 3 + 2 * m + j < 4 * m + 2),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega : ¬ 3 + 2 * m + j ≤ 2 * m + 2),
      show 4 * m + 2 - (3 + 2 * m + j) = 2 * m - 1 - j by omega, hpt]
  rw [h012, hcos, hsin]
  ring

/-- Expression of `abelM2 π` on a component `C` as a linear combination of `prop37Tuple m α` under
`M₁ ≡ 0` and `(H)`. -/
theorem cor1_eq_sum_prop37 {C : Set ℝ} (hC : C = reducedNegComponent ∨ C = reducedPosComponent)
    {m : ℕ} (hm : 1 ≤ m) (P₁ P₂ : TwoZoneTrigCoeffs) {Qtilde₁ Qtilde₂ : TwoZoneTrigCoeffs}
    {α : ℝ} (hα : ∀ j : ℕ, α ≠ j) (hM1 : ∀ ρ' ∈ C, abelM1 π m P₁ Qtilde₁ α ρ' = 0)
    (hH : AssumptionH m P₁) :
    ∃ coeff : Fin (4 * m + 2) → ℝ, ∀ ρ ∈ reducedNegComponent ∪ reducedPosComponent,
      abelM2 π m P₁ P₂ Qtilde₁ Qtilde₂ α ρ =
        ∑ i : Fin (4 * m + 2), coeff i * prop37Tuple m α i ρ := by
  let s : ℕ → ℝ := fun k ↦ (P₁.bP k + P₁.bM k) / (k : ℝ)
  let A : ℕ → ℝ := piQuotTrigA m s Qtilde₁.aP
  let B : ℕ → ℝ := piQuotTrigB m s Qtilde₁.bP
  let varpi₁ : ℝ := -piQuotPoly m s Qtilde₁.aP Qtilde₁.bP 0
  let varpi₂ : ℝ := piQuotPoly m s Qtilde₁.aP Qtilde₁.bP π
  let lam : ℕ → ℝ := fun k ↦ (if k ≤ m then Qtilde₂.aP k - Qtilde₂.aM k else 0) + (k : ℝ) * B k
  let μ : ℕ → ℝ := fun k ↦ (if k ≤ m then Qtilde₂.bP k + Qtilde₂.bM k else 0) - (k : ℝ) * A k
  refine ⟨fun i ↦
    if i.1 = 0 then zoneMeanDrift π m P₂
    else if i.1 = 1 then varpi₁
    else if i.1 = 2 then varpi₂
    else if i.1 ≤ 2 * m + 2 then μ (i.1 - 3)
    else lam (4 * m + 2 - i.1), fun ρ hρ ↦ ?_⟩
  rw [cor1_formula hC hm P₁ P₂ hα hM1 hH hρ,
    sum_prop37Tuple hm α ρ (zoneMeanDrift π m P₂) varpi₁ varpi₂ lam μ]

end PiQuotPolyAndCor1Formula

/-! ### 3. High-Frequency Upper-Triangular Realization and `cor1_surjective` -/

section Cor1Surjectivity

/-- Upper-triangular downward solver realizing `piQuotTrig{A,B} m s_top w r = target r` for
`r ∈ [m + 1 .. 2m - 1]`, where `s_top k = if k = m then 1 else 0`, leaving entries outside
`[2 .. m]` equal to `0`. -/
def piQuotHighRealize (m : ℕ) (target : ℕ → ℝ) : ℕ → ℝ :=
  downwardCoeffSeq m
    (fun prev k ↦ target (k + m - 1) - ∑ l ∈ Finset.Icc (k + 1) m,
      if k + m - 1 - l ≤ m - 1 ∧ Even (m - 1 - (k + m - 1 - l)) then prev l else 0) (m - 1)

private lemma natAbs_sub_ne_of_le {m l i r : ℕ}
    (hl1 : 1 ≤ l) (hlm : l ≤ m) (hi1 : 1 ≤ i) (him : i ≤ m) (hir : m + 1 ≤ r) :
    Int.natAbs ((l : ℤ) - i) ≠ r := by
  rcases le_total i l with h | h
  · have heq : (l : ℤ) - i = ((l - i : ℕ) : ℤ) := by omega
    rw [heq, Int.natAbs_natCast]; omega
  · have heq : (l : ℤ) - i = -((i - l : ℕ) : ℤ) := by omega
    rw [heq, Int.natAbs_neg, Int.natAbs_natCast]; omega

private lemma prop3QSum_topBasis {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    prop3QSum m (fun k ↦ if k = m then (1 : ℝ) else 0) i =
      if i ≤ m - 1 ∧ Even (m - 1 - i) then 1 else 0 := by
  rw [prop3QSum_apply]
  by_cases hi : i ≤ m - 1 ∧ Even (m - 1 - i)
  · rw [ite_eq_left hi, Finset.sum_eq_single m]
    · rw [ite_eq_left rfl]
    · intro k _ hkm; rw [ite_eq_right hkm]
    · intro hm_not; exfalso; apply hm_not
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
      rw [show m - (i + 1) = m - 1 - i by omega]
      exact hi.2
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk' := Finset.mem_filter.mp hk
    have hki := Finset.mem_Icc.mp hk'.1
    split_ifs with hkm
    · subst hkm; exfalso; apply hi
      refine ⟨by omega, ?_⟩
      rw [show k - (i + 1) = k - 1 - i by omega] at hk'
      exact hk'.2
    · rfl

private lemma piQuotTrigA_hi_eq {m : ℕ} (hm : 2 ≤ m) (w : ℕ → ℝ) {r : ℕ}
    (hr : r ∈ Finset.Icc (m + 1) (2 * m - 1)) :
    piQuotTrigA m (fun k ↦ if k = m then 1 else 0) w r =
      ∑ l ∈ Finset.Icc 1 m,
        if l < r ∧ r - l ≤ m - 1 ∧ Even (m - 1 - (r - l)) then w l else 0 := by
  have hr' := Finset.mem_Icc.mp hr
  have hr_not : r ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
  rw [piQuotTrigA_def, ite_eq_right hr_not, zero_add]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_Icc.mp hl
  by_cases hcond : l < r ∧ r - l ≤ m - 1 ∧ Even (m - 1 - (r - l))
  · rw [ite_eq_left hcond, Finset.sum_eq_single (r - l)]
    · have hna := natAbs_sub_ne_of_le hl'.1 hl'.2 (by omega : 1 ≤ r - l)
        (hcond.2.1.trans (Nat.sub_le m 1)) hr'.1
      rw [prop3QSum_topBasis (by omega),
        ite_eq_left (⟨hcond.2.1, hcond.2.2⟩ : r - l ≤ m - 1 ∧ Even (m - 1 - (r - l))),
        ite_eq_left (by omega : l + (r - l) = r),
        ite_eq_right hna]
      ring
    · intro i hi hne
      have hi' := Finset.mem_Icc.mp hi
      have hi1 : l + i ≠ r := by omega
      have hi2 : Int.natAbs ((l : ℤ) - i) ≠ r :=
        natAbs_sub_ne_of_le hl'.1 hl'.2 hi'.1 (by omega) hr'.1
      rw [ite_eq_right hi1, ite_eq_right hi2, add_zero, mul_zero]
    · intro hnot; exfalso; apply hnot
      exact Finset.mem_Icc.mpr ⟨by omega, hcond.2.1⟩
  · rw [ite_eq_right hcond]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' := Finset.mem_Icc.mp hi
    have hna : Int.natAbs ((l : ℤ) - i) ≠ r :=
      natAbs_sub_ne_of_le hl'.1 hl'.2 hi'.1 (by omega) hr'.1
    rw [ite_eq_right hna, add_zero]
    by_cases hli : l + i = r
    · rw [ite_eq_left hli, prop3QSum_topBasis (by omega),
        ite_eq_right (fun hc ↦ hcond ⟨by omega, by omega, by
          rw [show r - l = i by omega]; exact hc.2⟩)]
      ring
    · rw [ite_eq_right hli, mul_zero]

private lemma piQuotTrigB_hi_eq {m : ℕ} (hm : 2 ≤ m) (w : ℕ → ℝ) {r : ℕ}
    (hr : r ∈ Finset.Icc (m + 1) (2 * m - 1)) :
    piQuotTrigB m (fun k ↦ if k = m then 1 else 0) w r =
      ∑ l ∈ Finset.Icc 1 m,
        if l < r ∧ r - l ≤ m - 1 ∧ Even (m - 1 - (r - l)) then w l else 0 := by
  have hr' := Finset.mem_Icc.mp hr
  have hr1 : r ∉ Finset.Icc 0 m := by simp only [Finset.mem_Icc]; omega
  have hr2 : r ∉ Finset.Icc 1 (m - 1) := by simp only [Finset.mem_Icc]; omega
  rw [piQuotTrigB_def, ite_eq_right hr1, ite_eq_right hr2, add_zero, zero_add]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_Icc.mp hl
  by_cases hcond : l < r ∧ r - l ≤ m - 1 ∧ Even (m - 1 - (r - l))
  · rw [ite_eq_left hcond, Finset.sum_eq_single (r - l)]
    · have hna := natAbs_sub_ne_of_le hl'.1 hl'.2 (by omega : 1 ≤ r - l)
        (hcond.2.1.trans (Nat.sub_le m 1)) hr'.1
      rw [prop3QSum_topBasis (by omega),
        ite_eq_left (⟨hcond.2.1, hcond.2.2⟩ : r - l ≤ m - 1 ∧ Even (m - 1 - (r - l))),
        ite_eq_left (by omega : l + (r - l) = r),
        ite_eq_right hna]
      ring
    · intro i hi hne
      have hi' := Finset.mem_Icc.mp hi
      have hi1 : l + i ≠ r := by omega
      have hi2 : Int.natAbs ((l : ℤ) - i) ≠ r :=
        natAbs_sub_ne_of_le hl'.1 hl'.2 hi'.1 (by omega) hr'.1
      rw [ite_eq_right hi1, ite_eq_right hi2, add_zero, mul_zero]
    · intro hnot; exfalso; apply hnot
      exact Finset.mem_Icc.mpr ⟨by omega, hcond.2.1⟩
  · rw [ite_eq_right hcond]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' := Finset.mem_Icc.mp hi
    have hna : Int.natAbs ((l : ℤ) - i) ≠ r :=
      natAbs_sub_ne_of_le hl'.1 hl'.2 hi'.1 (by omega) hr'.1
    rw [ite_eq_right hna, add_zero]
    by_cases hli : l + i = r
    · rw [ite_eq_left hli, prop3QSum_topBasis (by omega),
        ite_eq_right (fun hc ↦ hcond ⟨by omega, by omega, by
          rw [show r - l = i by omega]; exact hc.2⟩)]
      ring
    · rw [ite_eq_right hli, mul_zero]

private lemma piQuotHighRealize_eq {m : ℕ} (hm : 2 ≤ m) (target : ℕ → ℝ) :
    (∀ k, k < 2 ∨ m < k → piQuotHighRealize m target k = 0) ∧
      (∀ r ∈ Finset.Icc (m + 1) (2 * m - 1),
        piQuotTrigA m (fun k ↦ if k = m then 1 else 0)
          (piQuotHighRealize m target) r = target r ∧
        piQuotTrigB m (fun k ↦ if k = m then 1 else 0)
          (piQuotHighRealize m target) r = target r) := by
  let step : (ℕ → ℝ) → ℕ → ℝ := fun prev k ↦ target (k + m - 1) -
    ∑ l ∈ Finset.Icc (k + 1) m,
      if k + m - 1 - l ≤ m - 1 ∧ Even (m - 1 - (k + m - 1 - l)) then prev l else 0
  have hspec := downwardCoeffSeq_spec step (m := m) fun u v k _ _ huv ↦ by
    dsimp only [step]; congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_Icc.mp hl
    split_ifs <;> simp [huv l hl'.1 hl'.2]
  refine ⟨hspec.1, fun r hr ↦ ?_⟩
  have hsolve : (∑ l ∈ Finset.Icc 1 m,
      if l < r ∧ r - l ≤ m - 1 ∧ Even (m - 1 - (r - l)) then
        piQuotHighRealize m target l else 0) = target r := by
    obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
    let k := r + 1 - m
    have hk_mem : k ∈ Finset.Icc 2 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hr_eq : k + m - 1 = r := by dsimp [k]; omega
    rw [show Finset.Icc 1 m = Finset.Icc 1 (k - 1) ∪ insert k (Finset.Icc (k + 1) m) by
        ext l; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_insert]; omega]
    have hdisj : Disjoint (Finset.Icc 1 (k - 1)) (insert k (Finset.Icc (k + 1) m)) :=
      Finset.disjoint_left.mpr fun l h1 h2 ↦ by
        rw [Finset.mem_Icc] at h1; rw [Finset.mem_insert, Finset.mem_Icc] at h2; omega
    have hnot : k ∉ Finset.Icc (k + 1) m := by simp [Finset.mem_Icc]
    have hzero : (∑ l ∈ Finset.Icc 1 (k - 1),
        if l < r ∧ r - l ≤ m - 1 ∧ Even (m - 1 - (r - l)) then
          piQuotHighRealize m target l else 0) = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        have hl' := Finset.mem_Icc.mp hl
        rw [ite_eq_right (fun h ↦ by exfalso; have := h.2.1; dsimp [k] at hk_mem; omega)]
    rw [Finset.sum_union hdisj, hzero, zero_add, Finset.sum_insert hnot]
    have hcond_k : k < r ∧ r - k ≤ m - 1 ∧ Even (m - 1 - (r - k)) := by
      have hksub : r - k = m - 1 := by dsimp [k]; omega
      refine ⟨by dsimp [k]; omega, by omega, by rw [hksub, Nat.sub_self]; exact Even.zero⟩
    rw [ite_eq_left hcond_k, show piQuotHighRealize m target k =
      step (piQuotHighRealize m target) k from hspec.2 k hk_mem]
    dsimp only [step]
    simp_rw [hr_eq]
    have htail : (∑ l ∈ Finset.Icc (k + 1) m,
          if l < r ∧ r - l ≤ m - 1 ∧ Even (m - 1 - (r - l)) then
            piQuotHighRealize m target l else 0) =
        ∑ l ∈ Finset.Icc (k + 1) m,
          if r - l ≤ m - 1 ∧ Even (m - 1 - (r - l)) then
            piQuotHighRealize m target l else 0 := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' := Finset.mem_Icc.mp hl
      have hlr : l < r := by omega
      simp only [hlr, true_and]
    rw [htail]; ring
  rw [piQuotTrigA_hi_eq hm _ hr, piQuotTrigB_hi_eq hm _ hr]
  exact ⟨hsolve, hsolve⟩

/-- Full `(4m + 2)`-parameter surjectivity of `abelM2` at `θ₁ = π` (`cor1`) for all `1 ≤ m`:
every target `c : Fin (4 * m + 2) → ℝ` is realized with `M₁ ≡ 0`, Assumption `(H)`, and
`2 ≤ m → Qtilde₁.aP m = -c ⟨2 * m + 2, _⟩ / (2 * m - 1)` (while `Qtilde₁.aP 1 = 1` at `m = 1`). -/
theorem cor1_surjective {m : ℕ} (hm : 1 ≤ m) (c : Fin (4 * m + 2) → ℝ) :
    ∃ P₁ P₂ Qtilde₁ Qtilde₂ : TwoZoneTrigCoeffs,
      AssumptionH m P₁ ∧
      (∀ α : ℝ, ∀ ρ ∈ reducedNegComponent ∪ reducedPosComponent,
        abelM1 π m P₁ Qtilde₁ α ρ = 0) ∧
      (∀ {α : ℝ}, (∀ j : ℕ, α ≠ j) → ∀ ρ ∈ reducedNegComponent ∪ reducedPosComponent,
        abelM2 π m P₁ P₂ Qtilde₁ Qtilde₂ α ρ =
          ∑ i : Fin (4 * m + 2), c i * prop37Tuple m α i ρ) := by
  let P₁ : TwoZoneTrigCoeffs :=
    ⟨fun _ ↦ 0, fun _ ↦ 0, fun k ↦ if k = m then (m : ℝ) else 0, fun _ ↦ 0⟩
  have hH : AssumptionH m P₁ := fun _ _ ↦ rfl
  let s : ℕ → ℝ := fun k ↦ (P₁.bP k + P₁.bM k) / (k : ℝ)
  have hs : s = fun k ↦ if k = m then 1 else 0 := by
    ext k; dsimp only [s, P₁]
    by_cases hkm : k = m
    · subst hkm
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [hk0]
    · simp [hkm]
  let q : ℕ → ℝ :=
    if hm2 : 2 ≤ m then
      piQuotHighRealize m (fun r ↦ if hr : r < 2 * m then -c ⟨r + 3, by omega⟩ / (r : ℝ) else 0)
    else fun k ↦ if k = 1 then 1 else 0
  let qb_hi : ℕ → ℝ :=
    if hm2 : 2 ≤ m then
      piQuotHighRealize m
        (fun r ↦ if hr : 1 ≤ r ∧ r < 2 * m then c ⟨4 * m + 2 - r, by omega⟩ / (r : ℝ) else 0)
    else fun _ ↦ 0
  let S_even : ℝ := ∑ k ∈ Finset.Icc 2 m, qb_hi k
  let S_alt : ℝ := ∑ k ∈ Finset.Icc 2 m, (-1 : ℝ) ^ k * qb_hi k
  let A_lin : ℝ := -(c 1) / (m : ℝ) - S_even
  let B_lin : ℝ := (-1 : ℝ) ^ (m - 1) * c ⟨2, by omega⟩ / (m : ℝ) - S_alt
  let qb : ℕ → ℝ := fun k ↦
    if k = 0 then (A_lin + B_lin) / 2
    else if k = 1 then (A_lin - B_lin) / 2
    else qb_hi k
  let Qtilde₁ : TwoZoneTrigCoeffs := ⟨q, q, qb, fun k ↦ -qb k⟩
  let A : ℕ → ℝ := piQuotTrigA m s q
  let B : ℕ → ℝ := piQuotTrigB m s qb
  let lam_t : ℕ → ℝ := fun k ↦
    if hk : 1 ≤ k ∧ k ≤ 2 * m - 1 then c ⟨4 * m + 2 - k, by omega⟩ else 0
  let μ_t : ℕ → ℝ := fun k ↦ if hk : k ≤ 2 * m - 1 then c ⟨k + 3, by omega⟩ else 0
  let Qtilde₂ : TwoZoneTrigCoeffs :=
    ⟨fun k ↦ lam_t k - (k : ℝ) * B k, fun _ ↦ 0,
     fun k ↦ μ_t k + (k : ℝ) * A k, fun _ ↦ 0⟩
  have hpi0 : (2 * π : ℝ) ≠ 0 := by positivity
  let P₂ : TwoZoneTrigCoeffs := ⟨fun _ ↦ 0, fun _ ↦ 0,
    fun k ↦ if k = 0 then c 0 / (2 * π) else 0,
    fun k ↦ if k = 0 then c 0 / (2 * π) else 0⟩
  have hP2_ag : P₂.ZonesAgree m := (TwoZoneTrigCoeffs.zonesAgree_iff m P₂).mpr fun _ _ ↦ ⟨rfl, rfl⟩
  have hdrift2 : zoneMeanDrift π m P₂ = c 0 := by
    rw [zoneMeanDrift_eq_two_pi_b0_of_zonesAgree hP2_ag]
    dsimp only [P₂]
    rw [ite_eq_left rfl]
    exact mul_div_cancel₀ (c 0) hpi0
  have hdrift1 : zoneMeanDrift π m P₁ = 0 := by
    rw [zoneMeanDrift_pi_eq_of_assumptionH hH]
    dsimp only [P₁]
    rw [ite_eq_right (by omega : 0 ≠ m)]
    ring
  have hM1 : ∀ α : ℝ, ∀ ρ ∈ reducedNegComponent ∪ reducedPosComponent,
      abelM1 π m P₁ Qtilde₁ α ρ = 0 := fun α ρ hρ ↦ by
    rw [prop1_case3_pi m P₁ Qtilde₁ α hρ, hdrift1]
    simp [Qtilde₁]
  refine ⟨P₁, P₂, Qtilde₁, Qtilde₂, hH, hM1, fun {α} hα ρ hρ ↦ ?_⟩
  have hform := cor1_formula (Or.inl rfl) hm P₁ P₂ (Qtilde₂ := Qtilde₂) hα
    (fun ρ' hρ' ↦ hM1 α ρ' (Or.inl hρ')) hH hρ
  rw [hform, hdrift2]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_cheb0 : (∑ k ∈ Finset.Icc 1 m, s k * chebUTrig (k - 1) 0) = (m : ℝ) := by
    rw [hs, Finset.sum_eq_single m]
    · dsimp only; rw [ite_eq_left rfl, one_mul, chebUTrig_zero_eval, Nat.cast_sub hm]; ring
    · intro k _ hkm; dsimp only; rw [ite_eq_right hkm, zero_mul]
    · intro hm_not; exfalso; exact hm_not (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩)
  have hsum_chebpi : (∑ k ∈ Finset.Icc 1 m, s k * chebUTrig (k - 1) π) =
      (-1 : ℝ) ^ (m - 1) * (m : ℝ) := by
    rw [hs, Finset.sum_eq_single m]
    · dsimp only; rw [ite_eq_left rfl, one_mul, chebUTrig_pi_eval, Nat.cast_sub hm]; ring
    · intro k _ hkm; dsimp only; rw [ite_eq_right hkm, zero_mul]
    · intro hm_not; exfalso; exact hm_not (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩)
  have hIcc1m : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hvarpi₁ : -piQuotPoly m s q qb 0 = c 1 := by
    rw [piQuotPoly_apply, hsum_cheb0, trigPoly_eq_const_add_Icc]
    have hsin0 : (∑ k ∈ Finset.Icc 1 m, (q k * sin ((k : ℝ) * 0) + qb k * cos ((k : ℝ) * 0))) =
        qb 1 + S_even := by
      simp only [mul_zero, sin_zero, zero_add, cos_zero, mul_one]
      rw [hIcc1m, Finset.sum_insert (by simp)]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_Icc.mp hk
      dsimp only [qb]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hsum_eq : qb 0 + (qb 1 + S_even) = -(c 1) / (m : ℝ) := by
      dsimp only [qb]
      rw [ite_eq_left rfl, ite_eq_right (by decide : 1 ≠ 0), ite_eq_left rfl]
      dsimp only [A_lin, B_lin]; ring
    rw [hsin0, hsum_eq]
    field_simp [hm_ne]
  have hvarpi₂ : piQuotPoly m s q qb π = c ⟨2, by omega⟩ := by
    rw [piQuotPoly_apply, hsum_chebpi, trigPoly_eq_const_add_Icc]
    have hcos_pi : (∑ k ∈ Finset.Icc 1 m, (q k * sin ((k : ℝ) * π) + qb k * cos ((k : ℝ) * π))) =
        -qb 1 + S_alt := by
      have heq : (∑ k ∈ Finset.Icc 1 m, (q k * sin ((k : ℝ) * π) + qb k * cos ((k : ℝ) * π))) =
          ∑ k ∈ Finset.Icc 1 m, (-1 : ℝ) ^ k * qb k :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [Real.sin_nat_mul_pi, mul_zero, zero_add, Real.cos_nat_mul_pi]; ring
      rw [heq, hIcc1m, Finset.sum_insert (by simp)]
      have htail : (∑ k ∈ Finset.Icc 2 m, (-1 : ℝ) ^ k * qb k) = S_alt :=
        Finset.sum_congr rfl fun k hk ↦ ?_
      · rw [htail]; ring
      · have hk' := Finset.mem_Icc.mp hk
        dsimp only [qb]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hsum_eq : qb 0 + (-qb 1 + S_alt) =
        (-1 : ℝ) ^ (m - 1) * c ⟨2, by omega⟩ / (m : ℝ) := by
      dsimp only [qb]
      rw [ite_eq_left rfl, ite_eq_right (by decide : 1 ≠ 0), ite_eq_left rfl]
      dsimp only [A_lin, B_lin]; ring
    have hpow2 : (-1 : ℝ) ^ (m - 1) * (-1 : ℝ) ^ (m - 1) = 1 := by
      rw [← mul_pow]; simp
    rw [hcos_pi, hsum_eq]
    calc ((-1 : ℝ) ^ (m - 1) * c ⟨2, by omega⟩ / (m : ℝ)) * ((-1 : ℝ) ^ (m - 1) * (m : ℝ))
        = ((m : ℝ) / (m : ℝ)) * ((-1 : ℝ) ^ (m - 1) * (-1 : ℝ) ^ (m - 1)) *
            c ⟨2, by omega⟩ := by ring
      _ = c ⟨2, by omega⟩ := by rw [div_self hm_ne, hpow2]; ring
  have hhi_eq : ∀ {w₁ w₂ : ℕ → ℝ} {r : ℕ}, 2 ≤ m → m + 1 ≤ r →
      (∀ k, 2 ≤ k → w₁ k = w₂ k) →
      piQuotTrigB m s w₁ r = piQuotTrigB m s w₂ r := by
    intro w₁ w₂ r hm2 hr hww
    have hr1 : r ∉ Finset.Icc 0 m := by simp [Finset.mem_Icc]; omega
    have hr2 : r ∉ Finset.Icc 1 (m - 1) := by simp [Finset.mem_Icc]; omega
    rw [piQuotTrigB_def, piQuotTrigB_def]
    simp_rw [ite_eq_right hr1, ite_eq_right hr2, add_zero, zero_add]
    refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_Icc.mp hi
    have hl' := Finset.mem_Icc.mp hl
    have hna : Int.natAbs ((l : ℤ) - i) ≠ r :=
      natAbs_sub_ne_of_le hl'.1 hl'.2 hi'.1 (by omega) hr
    rw [ite_eq_right hna, add_zero]
    by_cases hli : l + i = r
    · have hl2 : 2 ≤ l := by omega
      rw [ite_eq_left hli, hww l hl2]
    · rw [ite_eq_right hli]; ring
  have hlam : ∀ k ∈ Finset.Icc 1 (2 * m - 1),
      ((if k ≤ m then Qtilde₂.aP k - Qtilde₂.aM k else 0) + (k : ℝ) * piQuotTrigB m s qb k) =
        lam_t k := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    by_cases hkm : k ≤ m
    · rw [ite_eq_left hkm]
      dsimp only [Qtilde₂, B]
      ring
    · rw [ite_eq_right hkm]
      have hm2 : 2 ≤ m := by omega
      have hk_hi : k ∈ Finset.Icc (m + 1) (2 * m - 1) := Finset.mem_Icc.mpr ⟨by omega, hk'.2⟩
      have hqb_hi : qb_hi = piQuotHighRealize m
          (fun r ↦ if hr : 1 ≤ r ∧ r < 2 * m then
            c ⟨4 * m + 2 - r, by omega⟩ / (r : ℝ) else 0) :=
        dite_eq_left hm2
      have heq_B : piQuotTrigB m s qb k = piQuotTrigB m s qb_hi k :=
        hhi_eq hm2 (by omega) fun l hl2 ↦ by
          dsimp only [qb]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have hsol := ((piQuotHighRealize_eq hm2
        (fun r ↦ if hr : 1 ≤ r ∧ r < 2 * m then
          c ⟨4 * m + 2 - r, by omega⟩ / (r : ℝ) else 0)).2
        k hk_hi).2
      rw [hs] at heq_B ⊢
      rw [zero_add, heq_B, hqb_hi, hsol, dite_eq_left (by omega : 1 ≤ k ∧ k < 2 * m)]
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [lam_t]
      rw [dite_eq_left hk', mul_div_cancel₀ _ hk0]
  have hμ : ∀ k ∈ Finset.range (2 * m),
      ((if k ≤ m then Qtilde₂.bP k + Qtilde₂.bM k else 0) - (k : ℝ) * piQuotTrigA m s q k) =
        μ_t k := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    by_cases hkm : k ≤ m
    · rw [ite_eq_left hkm]
      dsimp only [Qtilde₂, A]
      ring
    · rw [ite_eq_right hkm]
      have hm2 : 2 ≤ m := by omega
      have hk_hi : k ∈ Finset.Icc (m + 1) (2 * m - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hq_eq : q = piQuotHighRealize m
          (fun r ↦ if hr : r < 2 * m then -c ⟨r + 3, by omega⟩ / (r : ℝ) else 0) :=
        dite_eq_left hm2
      have hsol := ((piQuotHighRealize_eq hm2
        (fun r ↦ if hr : r < 2 * m then -c ⟨r + 3, by omega⟩ / (r : ℝ) else 0)).2
        k hk_hi).1
      rw [hs]
      rw [zero_sub, hq_eq, hsol, dite_eq_left hk']
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [μ_t]
      rw [dite_eq_left (by omega : k ≤ 2 * m - 1)]
      field_simp [hk0]
  have hsum_S : (∑ k ∈ Finset.Icc 1 (2 * m - 1),
        ((if k ≤ m then Qtilde₂.aP k - Qtilde₂.aM k else 0) +
          (k : ℝ) * piQuotTrigB m s Qtilde₁.bP k) * integSin k 0 π ρ α) =
      ∑ k ∈ Finset.Icc 1 (2 * m - 1), lam_t k * integSin k 0 π ρ α :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hlam k hk]
  have hsum_C : (∑ k ∈ Finset.range (2 * m),
        ((if k ≤ m then Qtilde₂.bP k + Qtilde₂.bM k else 0) -
          (k : ℝ) * piQuotTrigA m s Qtilde₁.aP k) * integCos k 0 π ρ α) =
      ∑ k ∈ Finset.range (2 * m), μ_t k * integCos k 0 π ρ α :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hμ k hk]
  dsimp only [s, A, B] at hsum_S hsum_C ⊢
  rw [hvarpi₁, hvarpi₂, hsum_S, hsum_C,
    ← sum_prop37Tuple hm α ρ (c 0) (c 1) (c ⟨2, by omega⟩) lam_t μ_t]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  dsimp only
  split_ifs with h0 h1 h2 h3
  · exact (congrArg c (Fin.ext (by simp [h0])))
  · exact (congrArg c (Fin.ext (by simp [h1])))
  · exact (congrArg c (Fin.ext (by simp [h2])))
  · dsimp only [μ_t]
    rw [dite_eq_left (by omega : i.1 - 3 ≤ 2 * m - 1)]
    exact (congrArg c (Fin.ext (by dsimp; omega)))
  · dsimp only [lam_t]
    rw [dite_eq_left (by omega : 1 ≤ 4 * m + 2 - i.1 ∧ 4 * m + 2 - i.1 ≤ 2 * m - 1)]
    exact (congrArg c (Fin.ext (by dsimp; omega)))

end Cor1Surjectivity

end Papers.arxiv_2603_25149
