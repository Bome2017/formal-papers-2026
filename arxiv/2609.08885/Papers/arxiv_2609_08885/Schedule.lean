module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eren Ercan, "A $(\log n)^{1/4}$ Bound for
   the Komlós Problem", arXiv:2609.08885, https://arxiv.org/abs/2609.08885. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Class Schedule, Covariance Budget Slack, and Rational Threshold-Sum Certificate

This module formalizes the fixed geometric and spectral-independence parameters, the prescribed
depth-`R` class schedule, the schedule and budget inequalities, the rational logarithm and
root-comparison certificate, and the explicit threshold-sum bounds under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_08885.largeRowCutoff`, `classSize`, `coordSI`, `traceFrac`, `affineSI`:
  fixed geometric and spectral-independence parameters.
- `Papers.arxiv_2609_08885.classWeight`, `classDelta`, `classLogParam`, `classThreshold`,
  `classLambda`, `classBeta`, `classTheta`, `classRho`, `classNormK`: depth-`R` class schedule
  and potential-normalization parameters.
- `Papers.arxiv_2609_08885.schedule_inequalities`: schedule mass, logarithmic parameter,
  drift, potential-normalization, and fourth-power budget inequalities.
- `Papers.arxiv_2609_08885.atanhSeries16`, `atanhRem16`, `atanhSeries16_le_log_and_log_le`:
  degree-31 hyperbolic-arctangent logarithm enclosure on `[1, 2]`.
- `Papers.arxiv_2609_08885.certA`, `certD`, `fourthTerm_lt_certA`, `sqrtTerm_lt_certD`:
  rational root-comparison certificate for classes `0 ≤ k ≤ 128`.
- `Papers.arxiv_2609_08885.summable_classThreshold_zero`, `tsum_classThreshold_zero_lt`,
  `tsum_classThreshold_zero_lt_bound`, `sum_classThreshold_le`, `numerical_reserve_eq`:
  summability, rational certificate upper bound, depth-`R` threshold sum bound, and endpoint
  reserve identity.

## Source correspondence

- `eq:fixed-parameters`: `largeRowCutoff`, `classSize`, `coordSI`, `traceFrac`, `affineSI`,
  `classSize_cutoff_le_inv`, `two_mul_sum_sqrt_classSize_lt`.
- `eq:regularized`, `eq:lambda-theta`, `eq:potential-normalization`, `eq:weights`,
  `eq:thresholds`: `classBeta`, `classTheta`, `classRho`, `classNormK`, `classWeight`,
  `classDelta`, `classLogParam`, `classThreshold`, `classLambda`.
- `lem:schedule` (`eq:weight-sums`, `eq:schedule-basic`, `eq:K-bound`, `eq:fourth-budget`):
  `hasSum_classWeight`, `tsum_classWeight`, `hasSum_classDelta`, `tsum_classDelta`,
  `one_lt_classLogParam`, `log_inv_classWeight_lt`, `classLambda_pos`,
  `classLambda_le_classTheta`, `four_mul_exp_neg_classLogParam_div_classSize`,
  `exp_neg_classLogParam_mul_classNormK_le`, `fourth_power_budget_lt`, `schedule_inequalities`.
- `eq:exact-sdp-slack`: `exact_sdp_slack_eq`, `exact_sdp_slack_pos`.
- `app:certificate` (`eq:logarithm-identities`, `eq:logarithm-enclosure`, `eq:root-comparisons`,
  `eq:integer-root-construction`, `eq:prefix-sums`, `eq:tail-ratios`, `eq:certified-tail-ratios`,
  `tab:roots`): `atanhSeries16`, `atanhRem16`, `atanhSeries16_le_log_and_log_le`,
  `classLogParam_zero_enclosure`, `classLogParam_one_enclosure`, `log_34_div_15_enclosure`,
  `certA`, `certD`, `certA_spec`, `certD_spec`, `fourthTerm_lt_certA`, `sqrtTerm_lt_certD`,
  `sum_certA_range_128`, `sum_certD_range_128`, `fourthTerm_tail_ratio_lt`,
  `sqrtTerm_tail_ratio_lt`, `certified_tail_ratios`.
- `prop:threshold-sum` (`eq:threshold-sum`, `eq:depth-sum`, `eq:numerical-reserve`):
  `summable_classThreshold_zero`, `tsum_classThreshold_zero_lt`,
  `tsum_classThreshold_zero_lt_bound`, `sum_classThreshold_le`, `numerical_reserve_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_08885

/-! ### Fixed parameters and geometric class sizes -/

/-- Large-row squared `ℓ₂` size cutoff `M = 60 / 7`. -/
noncomputable def largeRowCutoff : ℝ := 60 / 7

theorem largeRowCutoff_def : largeRowCutoff = 60 / 7 := rfl

theorem largeRowCutoff_pos : 0 < largeRowCutoff := by
  rw [largeRowCutoff_def]
  norm_num

/-- Dyadic squared `ℓ₂` size bound `s_k = M 2^{-k}` of class `k`. -/
noncomputable def classSize (k : ℕ) : ℝ := largeRowCutoff / (2 : ℝ) ^ k

theorem classSize_def (k : ℕ) : classSize k = largeRowCutoff / (2 : ℝ) ^ k := rfl

@[simp, grind =]
theorem classSize_zero : classSize 0 = largeRowCutoff := by
  simp [classSize_def]

@[simp, grind =]
theorem classSize_succ (k : ℕ) : classSize (k + 1) = classSize k / 2 := by
  rw [classSize_def, classSize_def, pow_succ, div_div]

theorem classSize_pos (k : ℕ) : 0 < classSize k :=
  div_pos largeRowCutoff_pos (by positivity)

/-- Coordinate spectral-independence parameter `η = 61 / 18`. -/
noncomputable def coordSI : ℝ := 61 / 18

theorem coordSI_def : coordSI = 61 / 18 := rfl

theorem coordSI_pos : 0 < coordSI := by
  rw [coordSI_def]
  norm_num

/-- Reserved trace fraction `κ = 1 / 65536` in the covariance feasibility bound. -/
noncomputable def traceFrac : ℝ := 1 / 65536

theorem traceFrac_def : traceFrac = 1 / 65536 := rfl

theorem traceFrac_pos : 0 < traceFrac := by
  rw [traceFrac_def]
  norm_num

/-- Affine spectral-independence coefficient `α_k = 1973 / (100 s_k)` in class `k`. -/
noncomputable def affineSI (k : ℕ) : ℝ := 1973 / (100 * classSize k)

theorem affineSI_def (k : ℕ) : affineSI k = 1973 / (100 * classSize k) := rfl

theorem affineSI_pos (k : ℕ) : 0 < affineSI k := by
  have hs : 0 < classSize k := classSize_pos k
  rw [affineSI_def]
  positivity

/-- The finite class cutoff `K = q + 3` satisfies `s_{K+1} ≤ 1 / q` for every positive column
count `1 ≤ q`. -/
theorem classSize_cutoff_le_inv {q : ℕ} (hq : 1 ≤ q) :
    classSize ((q + 3) + 1) ≤ 1 / (q : ℝ) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hlt : q < 2 ^ q := q.lt_two_pow_self
  have hle : (q : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast hlt.le
  rw [classSize_def, largeRowCutoff_def, Nat.add_assoc, pow_add]
  rw [div_le_div_iff₀ (by positivity) hq_pos]
  calc
    (60 / 7 : ℝ) * q ≤ 16 * q := by nlinarith
    _ ≤ 16 * (2 : ℝ) ^ q := by nlinarith
    _ = 1 * ((2 : ℝ) ^ q * (2 : ℝ) ^ (3 + 1)) := by ring

/-- Exact finite-mesh geometric sum bound `2 ∑_{k=0}^K √s_k < 21` for every cutoff `K`. -/
theorem two_mul_sum_sqrt_classSize_lt (K : ℕ) :
    2 * ∑ k ∈ Finset.range (K + 1), √(classSize k) < 21 := by
  have hsqrtM : √largeRowCutoff < 3 := by
    rw [largeRowCutoff_def]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsqrt2 : (1 : ℝ) / √2 < 5 / 7 := by
    have h2 : (7 / 5 : ℝ) < √2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    linarith
  have hsqrt_pow : ∀ k : ℕ, √((2 : ℝ) ^ k) = √2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  have hterm : ∀ k : ℕ, √(classSize k) ≤ 3 * (5 / 7 : ℝ) ^ k := by
    intro k
    rw [classSize_def, Real.sqrt_div largeRowCutoff_pos.le, hsqrt_pow k]
    rw [div_eq_mul_inv, ← inv_pow, ← one_div]
    exact mul_le_mul hsqrtM.le (pow_le_pow_left₀ (by positivity) hsqrt2.le k)
      (by positivity) (by norm_num)
  have hsum_le : ∑ k ∈ Finset.range (K + 1), √(classSize k) ≤
      ∑ k ∈ Finset.range (K + 1), 3 * (5 / 7 : ℝ) ^ k :=
    Finset.sum_le_sum fun k _ ↦ hterm k
  have hgeom : ∑ k ∈ Finset.range (K + 1), (5 / 7 : ℝ) ^ k < 7 / 2 := by
    have hpow_pos : (0 : ℝ) < (5 / 7 : ℝ) ^ (K + 1) := by positivity
    have hsub : ((5 / 7 : ℝ) ^ (K + 1) - 1) / ((5 / 7 : ℝ) - 1) =
        (7 / 2 : ℝ) * (1 - (5 / 7 : ℝ) ^ (K + 1)) := by ring
    rw [geom_sum_eq (by norm_num), hsub]
    linarith
  have hsum_lt : ∑ k ∈ Finset.range (K + 1), 3 * (5 / 7 : ℝ) ^ k < 21 / 2 := by
    rw [← Finset.mul_sum]
    linarith
  linarith

/-- Exact semidefinite-programming covariance budget slack identity. -/
theorem exact_sdp_slack_eq :
    (239 / 480 : ℝ) - (coordSI⁻¹ + traceFrac + 400 / 1973) = 9759761 / 118311813120 := by
  rw [coordSI_def, traceFrac_def]
  norm_num

/-- Strict positivity of the semidefinite-programming covariance budget slack. -/
theorem exact_sdp_slack_pos :
    0 < (239 / 480 : ℝ) - (coordSI⁻¹ + traceFrac + 400 / 1973) := by
  rw [exact_sdp_slack_eq]
  norm_num

/-! ### Depth-`R` class schedule and potential-normalization parameters -/

/-- Potential weight `w_k` of class `k`: `w_0 = 17 / 140` and
`w_k = (123 / 1190) (15 / 17)^{k - 1}` for `k ≥ 1`. -/
noncomputable def classWeight (k : ℕ) : ℝ :=
  if k = 0 then 17 / 140 else (123 / 1190) * (15 / 17 : ℝ) ^ (k - 1)

theorem classWeight_def (k : ℕ) :
    classWeight k = if k = 0 then 17 / 140 else (123 / 1190) * (15 / 17 : ℝ) ^ (k - 1) := rfl

@[simp, grind =]
theorem classWeight_zero : classWeight 0 = 17 / 140 := by
  simp [classWeight_def]

@[simp, grind =]
theorem classWeight_succ (k : ℕ) :
    classWeight (k + 1) = (123 / 1190) * (15 / 17 : ℝ) ^ k := by
  simp [classWeight_def]

theorem classWeight_pos (k : ℕ) : 0 < classWeight k := by
  rw [classWeight_def]
  split_ifs <;> positivity

/-- Dangerous-family dimension fraction `δ_k = (43 / 80) w_k` in class `k`. -/
noncomputable def classDelta (k : ℕ) : ℝ := (43 / 80) * classWeight k

theorem classDelta_def (k : ℕ) : classDelta k = (43 / 80) * classWeight k := rfl

theorem classDelta_pos (k : ℕ) : 0 < classDelta k := by
  have hw : 0 < classWeight k := classWeight_pos k
  rw [classDelta_def]
  positivity

/-- Logarithmic cap parameter `L_k = \log (32 / (δ_k s_k))` in class `k`. -/
noncomputable def classLogParam (k : ℕ) : ℝ :=
  Real.log (32 / (classDelta k * classSize k))

theorem classLogParam_def (k : ℕ) :
    classLogParam k = Real.log (32 / (classDelta k * classSize k)) := rfl

/-- Discrepancy threshold `B_k(R)` at depth `R` in class `k`. -/
noncomputable def classThreshold (R : ℝ) (k : ℕ) : ℝ :=
  ((1925648 / 675) * (classSize k * classLogParam k * (classLogParam k + R) / classDelta k)) ^
      ((1 : ℝ) / 4) +
    √((244 / 9) * classSize k * classLogParam k)

theorem classThreshold_def (R : ℝ) (k : ℕ) :
    classThreshold R k =
      ((1925648 / 675) *
          (classSize k * classLogParam k * (classLogParam k + R) / classDelta k)) ^
          ((1 : ℝ) / 4) +
        √((244 / 9) * classSize k * classLogParam k) := rfl

/-- Exponential scale parameter `λ_k(R) = L_k / B_k(R)` in class `k`. -/
noncomputable def classLambda (R : ℝ) (k : ℕ) : ℝ := classLogParam k / classThreshold R k

theorem classLambda_def (R : ℝ) (k : ℕ) :
    classLambda R k = classLogParam k / classThreshold R k := rfl

/-- Regularized-discrepancy energy weight `β_k(R) = B_k(R) / (2 s_k)` in class `k`. -/
noncomputable def classBeta (R : ℝ) (k : ℕ) : ℝ := classThreshold R k / (2 * classSize k)

theorem classBeta_def (R : ℝ) (k : ℕ) :
    classBeta R k = classThreshold R k / (2 * classSize k) := rfl

/-- Normalized drift parameter `θ_k(R) = B_k(R) / (8 η s_k)` in class `k`. -/
noncomputable def classTheta (R : ℝ) (k : ℕ) : ℝ :=
  classThreshold R k / (8 * coordSI * classSize k)

theorem classTheta_def (R : ℝ) (k : ℕ) :
    classTheta R k = classThreshold R k / (8 * coordSI * classSize k) := rfl

/-- Mass-cap parameter `ρ_k(R) = 1973 / (100 B_k(R)^2)` in class `k`. -/
noncomputable def classRho (R : ℝ) (k : ℕ) : ℝ := 1973 / (100 * classThreshold R k ^ 2)

theorem classRho_def (R : ℝ) (k : ℕ) :
    classRho R k = 1973 / (100 * classThreshold R k ^ 2) := rfl

/-- Outer-exponential potential normalization `K_k(R)` in class `k`. -/
noncomputable def classNormK (R : ℝ) (k : ℕ) : ℝ :=
  (classLambda R k * classRho R k * Real.exp (classLogParam k)) /
    (2 * (classTheta R k - classLambda R k / 2))

theorem classNormK_def (R : ℝ) (k : ℕ) :
    classNormK R k =
      (classLambda R k * classRho R k * Real.exp (classLogParam k)) /
        (2 * (classTheta R k - classLambda R k / 2)) := rfl

/-! ### Schedule and covariance budget inequalities -/

/-- Exact infinite sum `∑_{k=0}^∞ w_k = 1` of the class weights. -/
theorem hasSum_classWeight : HasSum classWeight 1 := by
  rw [← hasSum_nat_add_iff' 1]
  have hgeom : HasSum (fun k : ℕ ↦ (123 / 1190 : ℝ) * (15 / 17 : ℝ) ^ k) (123 / 140) := by
    have h0 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 15 / 17)
      (by norm_num : (15 / 17 : ℝ) < 1)).mul_left (123 / 1190 : ℝ)
    convert h0 using 1
    norm_num
  have heq : (fun k : ℕ ↦ classWeight (k + 1)) =
      fun k : ℕ ↦ (123 / 1190 : ℝ) * (15 / 17 : ℝ) ^ k := by
    ext k
    exact classWeight_succ k
  rw [Finset.sum_range_one, classWeight_zero, heq]
  convert hgeom using 1
  norm_num

theorem summable_classWeight : Summable classWeight :=
  hasSum_classWeight.summable

/-- Total mass identity `∑' k, w_k = 1`. -/
theorem tsum_classWeight : ∑' k, classWeight k = 1 :=
  hasSum_classWeight.tsum_eq

/-- Partial sums of the class weights are at most `1`. -/
theorem sum_classWeight_le_one (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), classWeight k ≤ 1 := by
  rw [← tsum_classWeight]
  exact Summable.sum_le_tsum (Finset.range (K + 1)) (fun k _ ↦ (classWeight_pos k).le)
    summable_classWeight

/-- Exact infinite sum `∑_{k=0}^∞ δ_k = 43 / 80` of the dangerous-family fractions. -/
theorem hasSum_classDelta : HasSum classDelta (43 / 80) := by
  have h : HasSum (fun k : ℕ ↦ (43 / 80 : ℝ) * classWeight k) ((43 / 80 : ℝ) * 1) :=
    hasSum_classWeight.mul_left (43 / 80 : ℝ)
  convert h using 1
  · ext k
    exact (classDelta_def k).symm
  · norm_num

theorem summable_classDelta : Summable classDelta :=
  hasSum_classDelta.summable

/-- Total dangerous-fraction mass identity `∑' k, δ_k = 43 / 80`. -/
theorem tsum_classDelta : ∑' k, classDelta k = 43 / 80 :=
  hasSum_classDelta.tsum_eq

/-- Partial sums of `δ_k` are at most `43 / 80`. -/
theorem sum_classDelta_le (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), classDelta k ≤ 43 / 80 := by
  rw [← tsum_classDelta]
  exact Summable.sum_le_tsum (Finset.range (K + 1)) (fun k _ ↦ (classDelta_pos k).le)
    summable_classDelta

private lemma arg_classLogParam_pos (k : ℕ) : 0 < 32 / (classDelta k * classSize k) := by
  have hd : 0 < classDelta k := classDelta_pos k
  have hs : 0 < classSize k := classSize_pos k
  positivity

/-- Exact identity `L_0 = \log (125440 / 2193)`. -/
theorem classLogParam_zero_eq : classLogParam 0 = Real.log (125440 / 2193) := by
  rw [classLogParam_def, classDelta_def, classWeight_zero, classSize_zero, largeRowCutoff_def]
  norm_num

/-- Exact identity `L_1 = \log (2132480 / 15867)`. -/
theorem classLogParam_one_eq : classLogParam 1 = Real.log (2132480 / 15867) := by
  rw [classLogParam_def, classDelta_def, classWeight_succ, classSize_def, largeRowCutoff_def]
  norm_num

/-- Exact affine progression `L_{k+1} = L_1 + k \log (34 / 15)` for all `k ≥ 0`. -/
theorem classLogParam_succ_eq (k : ℕ) :
    classLogParam (k + 1) = classLogParam 1 + (k : ℝ) * Real.log (34 / 15) := by
  have harg : 32 / (classDelta (k + 1) * classSize (k + 1)) =
      (2132480 / 15867 : ℝ) * (34 / 15 : ℝ) ^ k := by
    rw [classDelta_def, classWeight_succ, classSize_def, largeRowCutoff_def, pow_succ]
    have hpow : (2 : ℝ) ^ k / (15 / 17 : ℝ) ^ k = (34 / 15 : ℝ) ^ k := by
      rw [← div_pow]
      norm_num
    calc
      32 / (43 / 80 * (123 / 1190 * (15 / 17 : ℝ) ^ k) * (60 / 7 / ((2 : ℝ) ^ k * 2)))
        = (2132480 / 15867 : ℝ) * ((2 : ℝ) ^ k / (15 / 17 : ℝ) ^ k) := by field_simp; ring
      _ = (2132480 / 15867 : ℝ) * (34 / 15 : ℝ) ^ k := by rw [hpow]
  rw [classLogParam_def, harg, classLogParam_one_eq,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]

/-- Exponential identity `e^{L_0} = 125440 / 2193`. -/
theorem exp_classLogParam_zero : Real.exp (classLogParam 0) = 125440 / 2193 := by
  rw [classLogParam_zero_eq, Real.exp_log (by norm_num)]

/-- Exponential identity `e^{L_1} = 2132480 / 15867`. -/
theorem exp_classLogParam_one : Real.exp (classLogParam 1) = 2132480 / 15867 := by
  rw [classLogParam_one_eq, Real.exp_log (by norm_num)]

/-- Every class logarithmic parameter satisfies `1 < L_k`. -/
theorem one_lt_classLogParam (k : ℕ) : 1 < classLogParam k := by
  have he : Real.exp 1 < 3 := Real.exp_one_lt_three
  cases k with
  | zero =>
    rw [← Real.exp_lt_exp, exp_classLogParam_zero]
    linarith
  | succ k =>
    have h1 : 1 < classLogParam 1 := by
      rw [← Real.exp_lt_exp, exp_classLogParam_one]
      linarith
    have hd : 0 < Real.log (34 / 15) := Real.log_pos (by norm_num)
    have hk : 0 ≤ (k : ℝ) * Real.log (34 / 15) := mul_nonneg (Nat.cast_nonneg k) hd.le
    rw [classLogParam_succ_eq]
    linarith

theorem classLogParam_pos (k : ℕ) : 0 < classLogParam k :=
  lt_trans zero_lt_one (one_lt_classLogParam k)

/-- Strict upper bound `\log (1 / w_k) < L_k` for every class `k`. -/
theorem log_inv_classWeight_lt (k : ℕ) :
    Real.log (1 / classWeight k) < classLogParam k := by
  have hw : 0 < classWeight k := classWeight_pos k
  have hs_le : classSize k ≤ 60 / 7 := by
    rw [classSize_def, largeRowCutoff_def]
    have hp : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    exact div_le_self (by norm_num) hp
  rw [classLogParam_def, classDelta_def]
  apply Real.log_lt_log (by positivity)
  rw [div_lt_div_iff₀ hw (mul_pos (mul_pos (by norm_num) hw) (classSize_pos k))]
  nlinarith

/-- Strict positivity of the depth-`R` class threshold `B_k(R)` for `0 ≤ R`. -/
theorem classThreshold_pos {R : ℝ} (hR : 0 ≤ R) (k : ℕ) : 0 < classThreshold R k := by
  have hs : 0 < classSize k := classSize_pos k
  have hL : 0 < classLogParam k := classLogParam_pos k
  have hd : 0 < classDelta k := classDelta_pos k
  have hLR : 0 < classLogParam k + R := by linarith
  rw [classThreshold_def]
  have h1 : 0 < ((1925648 / 675 : ℝ) *
      (classSize k * classLogParam k * (classLogParam k + R) / classDelta k)) ^
      ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by positivity) _
  have h2 : 0 < √((244 / 9 : ℝ) * classSize k * classLogParam k) :=
    Real.sqrt_pos.mpr (by positivity)
  linarith

/-- Strict positivity of `λ_k(R)` for `0 ≤ R`. -/
theorem classLambda_pos {R : ℝ} (hR : 0 ≤ R) (k : ℕ) : 0 < classLambda R k :=
  div_pos (classLogParam_pos k) (classThreshold_pos hR k)

/-- Strict positivity of `β_k(R)` for `0 ≤ R`. -/
theorem classBeta_pos {R : ℝ} (hR : 0 ≤ R) (k : ℕ) : 0 < classBeta R k := by
  have hB : 0 < classThreshold R k := classThreshold_pos hR k
  have hs : 0 < classSize k := classSize_pos k
  rw [classBeta_def]
  positivity

/-- Strict positivity of `θ_k(R)` for `0 ≤ R`. -/
theorem classTheta_pos {R : ℝ} (hR : 0 ≤ R) (k : ℕ) : 0 < classTheta R k := by
  have hB : 0 < classThreshold R k := classThreshold_pos hR k
  have hs : 0 < classSize k := classSize_pos k
  have heta : 0 < coordSI := coordSI_pos
  rw [classTheta_def]
  positivity

/-- Strict positivity of `ρ_k(R)` for `0 ≤ R`. -/
theorem classRho_pos {R : ℝ} (hR : 0 ≤ R) (k : ℕ) : 0 < classRho R k := by
  have hB : 0 < classThreshold R k := classThreshold_pos hR k
  rw [classRho_def]
  positivity

/-- Drift dominance `λ_k(R) ≤ θ_k(R)` for `0 ≤ R`. -/
theorem classLambda_le_classTheta {R : ℝ} (hR : 0 ≤ R) (k : ℕ) :
    classLambda R k ≤ classTheta R k := by
  have hs : 0 < classSize k := classSize_pos k
  have hL : 0 < classLogParam k := classLogParam_pos k
  have hd : 0 < classDelta k := classDelta_pos k
  have hLR : 0 ≤ classLogParam k + R := by linarith
  have hB : 0 < classThreshold R k := classThreshold_pos hR k
  have hsqrt_le : √((244 / 9 : ℝ) * classSize k * classLogParam k) ≤ classThreshold R k := by
    rw [classThreshold_def]
    have h1 : 0 ≤ ((1925648 / 675 : ℝ) *
        (classSize k * classLogParam k * (classLogParam k + R) / classDelta k)) ^
        ((1 : ℝ) / 4) := Real.rpow_nonneg (by positivity) _
    linarith
  have hsq : (244 / 9 : ℝ) * classSize k * classLogParam k ≤ classThreshold R k ^ 2 := by
    have h0 : 0 ≤ (244 / 9 : ℝ) * classSize k * classLogParam k := by positivity
    calc
      (244 / 9 : ℝ) * classSize k * classLogParam k
        = √((244 / 9 : ℝ) * classSize k * classLogParam k) ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ classThreshold R k ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  rw [classLambda_def, classTheta_def, coordSI_def]
  rw [div_le_div_iff₀ hB (by positivity)]
  nlinarith

/-- Strict positivity of `K_k(R)` for `0 ≤ R`. -/
theorem classNormK_pos {R : ℝ} (hR : 0 ≤ R) (k : ℕ) : 0 < classNormK R k := by
  have hlam : 0 < classLambda R k := classLambda_pos hR k
  have hrho : 0 < classRho R k := classRho_pos hR k
  have hle : classLambda R k ≤ classTheta R k := classLambda_le_classTheta hR k
  have hden : 0 < 2 * (classTheta R k - classLambda R k / 2) := by linarith
  rw [classNormK_def]
  exact div_pos (mul_pos (mul_pos hlam hrho) (Real.exp_pos _)) hden

/-- Exact first dangerous-count identity `4 e^{-L_k} / s_k = δ_k / 8`. -/
theorem four_mul_exp_neg_classLogParam_div_classSize (k : ℕ) :
    4 * Real.exp (-classLogParam k) / classSize k = classDelta k / 8 := by
  have hs : 0 < classSize k := classSize_pos k
  have hexp : Real.exp (-classLogParam k) = classDelta k * classSize k / 32 := by
    rw [Real.exp_neg, classLogParam_def, Real.exp_log (arg_classLogParam_pos k), inv_div]
  rw [hexp]
  field_simp [hs.ne']
  ring

/-- Potential-normalization bound `e^{-L_k} K_k(R) ≤ (120353 / 225) s_k L_k / B_k(R)^4`. -/
theorem exp_neg_classLogParam_mul_classNormK_le {R : ℝ} (hR : 0 ≤ R) (k : ℕ) :
    Real.exp (-classLogParam k) * classNormK R k ≤
      (120353 / 225) * (classSize k * classLogParam k / classThreshold R k ^ 4) := by
  have hs : 0 < classSize k := classSize_pos k
  have hB : 0 < classThreshold R k := classThreshold_pos hR k
  have hlam : 0 < classLambda R k := classLambda_pos hR k
  have hrho : 0 < classRho R k := classRho_pos hR k
  have hth : 0 < classTheta R k := classTheta_pos hR k
  have hle : classLambda R k ≤ classTheta R k := classLambda_le_classTheta hR k
  have hden : classTheta R k ≤ 2 * (classTheta R k - classLambda R k / 2) := by linarith
  calc
    Real.exp (-classLogParam k) * classNormK R k
      = (classLambda R k * classRho R k) / (2 * (classTheta R k - classLambda R k / 2)) := by
        rw [classNormK_def, Real.exp_neg]
        have hexp : Real.exp (classLogParam k) ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hexp]
    _ ≤ (classLambda R k * classRho R k) / classTheta R k :=
        div_le_div_of_nonneg_left (by positivity) hth hden
    _ = (120353 / 225) * (classSize k * classLogParam k / classThreshold R k ^ 4) := by
        rw [classLambda_def, classRho_def, classTheta_def, coordSI_def]
        field_simp [hB.ne', hs.ne']
        ring

/-- Strict fourth-power budget inequality
`(240706 / 225) s_k L_k (L_k + R) / B_k(R)^4 < 3 δ_k / 8`. -/
theorem fourth_power_budget_lt {R : ℝ} (hR : 0 ≤ R) (k : ℕ) :
    (240706 / 225) *
        (classSize k * classLogParam k * (classLogParam k + R) / classThreshold R k ^ 4) <
      3 * classDelta k / 8 := by
  have hs : 0 < classSize k := classSize_pos k
  have hL : 0 < classLogParam k := classLogParam_pos k
  have hd : 0 < classDelta k := classDelta_pos k
  have hB : 0 < classThreshold R k := classThreshold_pos hR k
  have hLR : 0 < classLogParam k + R := by linarith
  set u := (1925648 / 675 : ℝ) *
      (classSize k * classLogParam k * (classLogParam k + R) / classDelta k)
  have hu_pos : 0 < u := by positivity
  have hfourth_pos : 0 < u ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hu_pos _
  have hsqrt_pos : 0 < √((244 / 9 : ℝ) * classSize k * classLogParam k) :=
    Real.sqrt_pos.mpr (by positivity)
  have hlt_B : u ^ ((1 : ℝ) / 4) < classThreshold R k := by
    rw [classThreshold_def]
    linarith
  have hu_lt : u < classThreshold R k ^ 4 := by
    have hpow : (u ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = u := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
      norm_num
    calc
      u = (u ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) := hpow.symm
      _ < classThreshold R k ^ 4 := pow_lt_pow_left₀ hlt_B hfourth_pos.le (by omega)
  have hB4 : 0 < classThreshold R k ^ 4 := by positivity
  rw [mul_div_assoc', div_lt_iff₀ hB4]
  have hkey : (240706 / 225 : ℝ) * (classSize k * classLogParam k * (classLogParam k + R)) =
      (3 * classDelta k / 8) * u := by
    dsimp [u]
    field_simp [hd.ne']
    ring
  rw [hkey]
  exact mul_lt_mul_of_pos_left hu_lt (by positivity)

/-- Complete schedule inequality package for depth `0 ≤ R`: total weight and dangerous-fraction
sums, logarithmic and drift bounds, dangerous-count normalization bounds, and strict fourth-power
budget inequality. -/
theorem schedule_inequalities {R : ℝ} (hR : 0 ≤ R) :
    (∑' k, classWeight k = 1 ∧ ∑' k, classDelta k = 43 / 80) ∧
      (∀ k : ℕ, 1 < classLogParam k ∧
        Real.log (1 / classWeight k) < classLogParam k ∧
        0 < classLambda R k ∧
        classLambda R k ≤ classTheta R k) ∧
      (∀ k : ℕ, 4 * Real.exp (-classLogParam k) / classSize k = classDelta k / 8 ∧
        Real.exp (-classLogParam k) * classNormK R k ≤
          (120353 / 225) * (classSize k * classLogParam k / classThreshold R k ^ 4)) ∧
      (∀ k : ℕ, (240706 / 225) *
          (classSize k * classLogParam k * (classLogParam k + R) / classThreshold R k ^ 4) <
        3 * classDelta k / 8) :=
  ⟨⟨tsum_classWeight, tsum_classDelta⟩,
    fun k ↦ ⟨one_lt_classLogParam k, log_inv_classWeight_lt k, classLambda_pos hR k,
      classLambda_le_classTheta hR k⟩,
    fun k ↦ ⟨four_mul_exp_neg_classLogParam_div_classSize k,
      exp_neg_classLogParam_mul_classNormK_le hR k⟩,
    fun k ↦ fourth_power_budget_lt hR k⟩

/-! ### Rational logarithm enclosures -/

/-- Degree-31 truncated hyperbolic-arctangent series
`S_{16}(u) = 2 ∑_{t=0}^{15} u^{2t+1} / (2t + 1)`. -/
noncomputable def atanhSeries16 (u : ℝ) : ℝ :=
  2 * ∑ t ∈ Finset.range 16, u ^ (2 * t + 1) / (2 * t + 1 : ℝ)

theorem atanhSeries16_def (u : ℝ) :
    atanhSeries16 u = 2 * ∑ t ∈ Finset.range 16, u ^ (2 * t + 1) / (2 * t + 1 : ℝ) := rfl

/-- Geometric remainder bound `E_{16}(u) = 2 u^{33} / (33 (1 - u^2))` for `S_{16}(u)`. -/
noncomputable def atanhRem16 (u : ℝ) : ℝ :=
  2 * u ^ 33 / (33 * (1 - u ^ 2))

theorem atanhRem16_def (u : ℝ) :
    atanhRem16 u = 2 * u ^ 33 / (33 * (1 - u ^ 2)) := rfl

private lemma hasDerivAt_atanhSeries16 (t : ℝ) :
    HasDerivAt atanhSeries16 (2 * ∑ k ∈ Finset.range 16, (t ^ 2) ^ k) t := by
  have hsum : HasDerivAt (fun x : ℝ ↦ ∑ k ∈ Finset.range 16, x ^ (2 * k + 1) / (2 * k + 1 : ℝ))
      (∑ k ∈ Finset.range 16, (t ^ 2) ^ k) t := by
    have h0 := HasDerivAt.sum fun k (_ : k ∈ Finset.range 16) ↦ by
      have hp : HasDerivAt (fun x : ℝ ↦ x ^ (2 * k + 1))
          (((2 * k + 1 : ℕ) : ℝ) * t ^ (2 * k)) t := by
        simpa using hasDerivAt_pow (2 * k + 1) t
      exact hp.div_const (2 * k + 1 : ℝ)
    convert h0 using 1
    · ext x
      simp [Finset.sum_apply]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      have hcast : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
      rw [hcast, mul_div_cancel_left₀ _ hne, pow_mul]
  have hm := hsum.const_mul (2 : ℝ)
  convert hm using 1
  ext x
  exact (atanhSeries16_def x).symm

private lemma hasDerivAt_log_one_add_div_one_sub {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    HasDerivAt (fun x : ℝ ↦ Real.log ((1 + x) / (1 - x))) (2 / (1 - t ^ 2)) t := by
  have hpos1 : 0 < 1 + t := by linarith
  have hpos2 : 0 < 1 - t := by linarith
  have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) ((1 + t)⁻¹) t := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t := (hasDerivAt_id' t).const_add 1
    have hc := (Real.hasDerivAt_log hpos1.ne').comp t h1
    simpa [Function.comp_def] using hc
  have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-(1 - t)⁻¹) t := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
      convert (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t) using 1
      norm_num
    exact ((Real.hasDerivAt_log hpos2.ne').comp t hsub).congr_deriv (by ring)
  have hdiff := hd1.sub hd2
  have heq : (fun x : ℝ ↦ Real.log ((1 + x) / (1 - x))) =ᶠ[nhds t]
      fun x : ℝ ↦ Real.log (1 + x) - Real.log (1 - x) := by
    have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds t := Ioo_mem_nhds ht1 ht2
    filter_upwards [hmem] with x hx
    exact Real.log_div (by linarith [hx.1]) (by linarith [hx.2])
  refine (hdiff.congr_of_eventuallyEq heq).congr_deriv ?_
  have h1 : 1 + t ≠ 0 := hpos1.ne'
  have h2 : 1 - t ≠ 0 := hpos2.ne'
  have h3 : 1 - t ^ 2 ≠ 0 := by nlinarith
  field_simp [h1, h2, h3]
  ring

/-- Hyperbolic-arctangent logarithm enclosure on `[1, 2]`: for `1 ≤ y ≤ 2` and
`u = (y - 1) / (y + 1)`, we have `S_{16}(u) ≤ \log y ≤ S_{16}(u) + E_{16}(u)`. -/
theorem atanhSeries16_le_log_and_log_le {y : ℝ} (hy1 : 1 ≤ y) (hy2 : y ≤ 2) :
    let u := (y - 1) / (y + 1)
    atanhSeries16 u ≤ Real.log y ∧ Real.log y ≤ atanhSeries16 u + atanhRem16 u := by
  intro u
  have hy_pos : 0 < y + 1 := by linarith
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hy_pos.le
  have hu_third : u ≤ 1 / 3 := by
    dsimp [u]
    rw [div_le_div_iff₀ hy_pos (by norm_num)]
    linarith
  have hu1 : u < 1 := by linarith
  have hy_eq : y = (1 + u) / (1 - u) := by
    have hden : 1 - u ≠ 0 := by linarith
    dsimp [u]
    field_simp [hy_pos.ne', hden]
    ring
  let f : ℝ → ℝ := fun t ↦ Real.log ((1 + t) / (1 - t)) - atanhSeries16 t
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt f (2 * t ^ 32 / (1 - t ^ 2)) t := by
    intro t ht
    have ht_lt1 : t < 1 := lt_of_le_of_lt ht.2 hu1
    have ht_gt_neg1 : -1 < t := by linarith [ht.1]
    have hd := (hasDerivAt_log_one_add_div_one_sub ht_gt_neg1 ht_lt1).sub
      (hasDerivAt_atanhSeries16 t)
    refine hd.congr_deriv ?_
    have ht2_ne : t ^ 2 ≠ 1 := by nlinarith
    have h1mt2_ne : 1 - t ^ 2 ≠ 0 := by nlinarith
    rw [geom_sum_eq ht2_ne]
    field_simp [h1mt2_ne]
    ring
  have hf_cont : ContinuousOn f (Set.Icc 0 u) := fun t ht ↦
    (hf_deriv t ht).continuousAt.continuousWithinAt
  have hf0 : f 0 = 0 := by
    simp [f, atanhSeries16_def]
  have hlo : 0 ≤ f u := by
    have hmono : MonotoneOn f (Set.Icc 0 u) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u) hf_cont
        (fun t ht ↦ (hf_deriv t (interior_subset ht)).hasDerivWithinAt)
        (fun t ht ↦ by
          have hsub := interior_subset ht
          have hden : 0 < 1 - t ^ 2 := by nlinarith [hsub.1, hsub.2, hu1]
          positivity)
    have h := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    rwa [hf0] at h
  let g : ℝ → ℝ := fun t ↦ 2 * t ^ 33 / (33 * (1 - u ^ 2)) - f t
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt g (2 * t ^ 32 / (1 - u ^ 2) - 2 * t ^ 32 / (1 - t ^ 2)) t := by
    intro t ht
    have hp : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 33 / (33 * (1 - u ^ 2)))
        (2 * t ^ 32 / (1 - u ^ 2)) t := by
      have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 33) (33 * t ^ 32) t := by
        simpa using hasDerivAt_pow 33 t
      have hm := (hpow.const_mul 2).div_const (33 * (1 - u ^ 2))
      refine hm.congr_deriv ?_
      have hden : 1 - u ^ 2 ≠ 0 := by nlinarith
      field_simp [hden]
    exact hp.sub (hf_deriv t ht)
  have hg_cont : ContinuousOn g (Set.Icc 0 u) := fun t ht ↦
    (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg0 : g 0 = 0 := by
    simp [g, hf0]
  have hhi : 0 ≤ g u := by
    have hmono : MonotoneOn g (Set.Icc 0 u) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u) hg_cont
        (fun t ht ↦ (hg_deriv t (interior_subset ht)).hasDerivWithinAt)
        (fun t ht ↦ by
          have hsub := interior_subset ht
          have ht0 : 0 ≤ t := hsub.1
          have htu : t ≤ u := hsub.2
          have hden_u : 0 < 1 - u ^ 2 := by nlinarith
          have hden_le : 1 - u ^ 2 ≤ 1 - t ^ 2 := by nlinarith
          have hdiv : 2 * t ^ 32 / (1 - t ^ 2) ≤ 2 * t ^ 32 / (1 - u ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) hden_u hden_le
          linarith)
    have h := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    rwa [hg0] at h
  rw [hy_eq]
  dsimp [f, g] at hlo hhi
  rw [atanhRem16_def]
  constructor <;> linarith

private lemma log_two_enclosure :
    atanhSeries16 (1 / 3) ≤ Real.log 2 ∧
      Real.log 2 ≤ atanhSeries16 (1 / 3) + atanhRem16 (1 / 3) := by
  simpa [show ((2 : ℝ) - 1) / (2 + 1) = 1 / 3 by norm_num] using
    atanhSeries16_le_log_and_log_le (y := 2) (by norm_num) le_rfl

/-- Certified rational enclosure for `L_0`:
`4046557087166 / 10^12 ≤ L_0 ≤ 4046557087167 / 10^12`. -/
theorem classLogParam_zero_enclosure :
    4046557087166 / (10 : ℝ) ^ 12 ≤ classLogParam 0 ∧
      classLogParam 0 ≤ 4046557087167 / (10 : ℝ) ^ 12 := by
  have hdecomp : Real.log (125440 / 2193 : ℝ) =
      5 * Real.log 2 + Real.log (3920 / 2193) := by
    have h1 : (125440 / 2193 : ℝ) = (2 : ℝ) ^ 5 * (3920 / 2193) := by norm_num
    rw [h1, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    ring
  have h2 := log_two_enclosure
  have hy := atanhSeries16_le_log_and_log_le (y := 3920 / 2193) (by norm_num) (by norm_num)
  dsimp only at hy
  have hu : ((3920 / 2193 : ℝ) - 1) / (3920 / 2193 + 1) = 1727 / 6113 := by norm_num
  rw [hu] at hy
  have hnum :
      4046557087166 / (10 : ℝ) ^ 12 ≤ 5 * atanhSeries16 (1 / 3) + atanhSeries16 (1727 / 6113) ∧
      5 * (atanhSeries16 (1 / 3) + atanhRem16 (1 / 3)) +
        (atanhSeries16 (1727 / 6113) + atanhRem16 (1727 / 6113)) ≤
          4046557087167 / (10 : ℝ) ^ 12 := by
    simp only [atanhSeries16_def, atanhRem16_def, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [classLogParam_zero_eq, hdecomp]
  constructor <;> linarith

/-- Certified rational enclosure for `L_1`:
`4900799419906 / 10^12 ≤ L_1 ≤ 4900799419907 / 10^12`. -/
theorem classLogParam_one_enclosure :
    4900799419906 / (10 : ℝ) ^ 12 ≤ classLogParam 1 ∧
      classLogParam 1 ≤ 4900799419907 / (10 : ℝ) ^ 12 := by
  have hdecomp : Real.log (2132480 / 15867 : ℝ) =
      7 * Real.log 2 + Real.log (16660 / 15867) := by
    have h1 : (2132480 / 15867 : ℝ) = (2 : ℝ) ^ 7 * (16660 / 15867) := by norm_num
    rw [h1, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    ring
  have h2 := log_two_enclosure
  have hy := atanhSeries16_le_log_and_log_le (y := 16660 / 15867) (by norm_num) (by norm_num)
  dsimp only at hy
  have hu : ((16660 / 15867 : ℝ) - 1) / (16660 / 15867 + 1) = 793 / 32527 := by norm_num
  rw [hu] at hy
  have hnum :
      4900799419906 / (10 : ℝ) ^ 12 ≤ 7 * atanhSeries16 (1 / 3) + atanhSeries16 (793 / 32527) ∧
      7 * (atanhSeries16 (1 / 3) + atanhRem16 (1 / 3)) +
        (atanhSeries16 (793 / 32527) + atanhRem16 (793 / 32527)) ≤
          4900799419907 / (10 : ℝ) ^ 12 := by
    simp only [atanhSeries16_def, atanhRem16_def, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [classLogParam_one_eq, hdecomp]
  constructor <;> linarith

/-- Certified rational enclosure for `d = \log (34 / 15)`:
`818310323513 / 10^12 ≤ \log (34 / 15) ≤ 818310323514 / 10^12`. -/
theorem log_34_div_15_enclosure :
    818310323513 / (10 : ℝ) ^ 12 ≤ Real.log (34 / 15) ∧
      Real.log (34 / 15) ≤ 818310323514 / (10 : ℝ) ^ 12 := by
  have hdecomp : Real.log (34 / 15 : ℝ) = Real.log 2 + Real.log (17 / 15) := by
    have h1 : (34 / 15 : ℝ) = 2 * (17 / 15) := by norm_num
    rw [h1, Real.log_mul (by norm_num) (by norm_num)]
  have h2 := log_two_enclosure
  have hy := atanhSeries16_le_log_and_log_le (y := 17 / 15) (by norm_num) (by norm_num)
  dsimp only at hy
  have hu : ((17 / 15 : ℝ) - 1) / (17 / 15 + 1) = 1 / 16 := by norm_num
  rw [hu] at hy
  have hnum :
      818310323513 / (10 : ℝ) ^ 12 ≤ atanhSeries16 (1 / 3) + atanhSeries16 (1 / 16) ∧
      (atanhSeries16 (1 / 3) + atanhRem16 (1 / 3)) +
        (atanhSeries16 (1 / 16) + atanhRem16 (1 / 16)) ≤
          818310323514 / (10 : ℝ) ^ 12 := by
    simp only [atanhSeries16_def, atanhRem16_def, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [hdecomp]
  constructor <;> linarith

/-! ### Finite root comparisons and integer certificate -/

/-- Fourth-root summand `a_k = ((1925648 / 675) s_k L_k^2 / δ_k)^{1/4}` of `B_k(0)`. -/
noncomputable def fourthTerm (k : ℕ) : ℝ :=
  ((1925648 / 675) * (classSize k * classLogParam k ^ 2 / classDelta k)) ^ ((1 : ℝ) / 4)

theorem fourthTerm_def (k : ℕ) :
    fourthTerm k =
      ((1925648 / 675) * (classSize k * classLogParam k ^ 2 / classDelta k)) ^ ((1 : ℝ) / 4) :=
  rfl

/-- Square-root summand `b_k = √((244 / 9) s_k L_k)` of `B_k(0)`. -/
noncomputable def sqrtTerm (k : ℕ) : ℝ :=
  √((244 / 9) * classSize k * classLogParam k)

theorem sqrtTerm_def (k : ℕ) :
    sqrtTerm k = √((244 / 9) * classSize k * classLogParam k) := rfl

theorem classThreshold_zero_eq (k : ℕ) :
    classThreshold 0 k = fourthTerm k + sqrtTerm k := by
  rw [classThreshold_def, fourthTerm_def, sqrtTerm_def]
  simp [sq, mul_assoc]

theorem fourthTerm_pos (k : ℕ) : 0 < fourthTerm k := by
  have hs : 0 < classSize k := classSize_pos k
  have hL : 0 < classLogParam k := classLogParam_pos k
  have hd : 0 < classDelta k := classDelta_pos k
  rw [fourthTerm_def]
  exact Real.rpow_pos_of_pos (by positivity) _

theorem sqrtTerm_pos (k : ℕ) : 0 < sqrtTerm k := by
  have hs : 0 < classSize k := classSize_pos k
  have hL : 0 < classLogParam k := classLogParam_pos k
  rw [sqrtTerm_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Certified integer upper bound `A_k` (with grid `g = 10^6`) for the fourth-root summand of
`B_k(0)` on `0 ≤ k ≤ 128`. -/
def certA (k : ℕ) : ℕ :=
  (#[
    49767931, 47948321, 44940310, 41687607, 38366183, 35090213, 31932737, 28938804, 26134186,
    23531329, 21133501, 18937723, 16936864, 15121141, 13479199, 11998875, 10667750, 9473526,
    8404287, 7448672, 6595978, 5836218, 5160147, 4559259, 4025772, 3552593, 3133287, 2762032,
    2433576, 2143194, 1886644, 1660126, 1460240, 1283952, 1128556, 991640, 871063, 764919,
    671519, 589364, 517127, 453631, 397838, 348827, 305788, 268004, 234841, 205742, 180216,
    157828, 138198, 120989, 105907, 92690, 81111, 70968, 62085, 54306, 47496, 41534, 36317,
    31751, 27756, 24261, 21204, 18530, 16191, 14147, 12359, 10796, 9430, 8236, 7193, 6281, 5485,
    4789, 4181, 3650, 3186, 2781, 2427, 2118, 1849, 1613, 1408, 1228, 1072, 935, 816, 711, 621,
    541, 472, 412, 359, 313, 273, 238, 208, 181, 158, 138, 120, 105, 91, 80, 70, 61, 53, 46, 40,
    35, 31, 27, 23, 21, 18, 16, 14, 12, 11, 9, 8, 7, 6, 6, 5, 4, 4
  ] : Array ℕ).getD k 0

/-- Certified integer upper bound `D_k` (with grid `g = 10^6`) for the square-root summand of
`B_k(0)` on `0 ≤ k ≤ 128`. -/
def certD (k : ℕ) : ℕ :=
  (#[
    30665010, 23862654, 18227810, 13780294, 10336017, 7704487, 5714088, 4220311, 3106175,
    2279379, 1668379, 1218440, 888101, 646200, 469461, 340588, 246783, 178611, 129137, 93279,
    67319, 48545, 34981, 25189, 18127, 13037, 9371, 6733, 4835, 3470, 2490, 1786, 1280, 918, 657,
    471, 337, 242, 173, 124, 89, 64, 46, 33, 24, 17, 12, 9, 6, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1
  ] : Array ℕ).getD k 0

/-- Rational upper bound `L_k^+` on the logarithmic parameter `L_k` from the certificate table. -/
noncomputable def certLogUpper (k : ℕ) : ℝ :=
  if k = 0 then 4046557087167 / (10 : ℝ) ^ 12
  else (4900799419907 + (k - 1 : ℕ) * 818310323514 : ℝ) / (10 : ℝ) ^ 12

/-- Rational lower bound `L_k^-` on the logarithmic parameter `L_k` from the certificate table. -/
noncomputable def certLogLower (k : ℕ) : ℝ :=
  if k = 0 then 4046557087166 / (10 : ℝ) ^ 12
  else (4900799419906 + (k - 1 : ℕ) * 818310323513 : ℝ) / (10 : ℝ) ^ 12

/-- Integer numerator `10^{12} L_k^+` of the certificate logarithmic upper bound. -/
def certLogUpperNum (k : ℕ) : ℕ :=
  if k = 0 then 4046557087167 else 4900799419907 + (k - 1) * 818310323514

private lemma certLogUpper_eq_num (k : ℕ) :
    certLogUpper k = (certLogUpperNum k : ℝ) / (10 : ℝ) ^ 12 := by
  unfold certLogUpper certLogUpperNum
  split_ifs with hk
  · norm_num
  · push_cast
    rfl

theorem certLogLower_le_and_le_certLogUpper (k : ℕ) :
    certLogLower k ≤ classLogParam k ∧ classLogParam k ≤ certLogUpper k := by
  cases k with
  | zero =>
    simpa [certLogLower, certLogUpper] using classLogParam_zero_enclosure
  | succ k =>
    have h1 := classLogParam_one_enclosure
    have hd := log_34_div_15_enclosure
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hlo_mul : (k : ℝ) * (818310323513 / (10 : ℝ) ^ 12) ≤
        (k : ℝ) * Real.log (34 / 15) := mul_le_mul_of_nonneg_left hd.1 hk
    have hhi_mul : (k : ℝ) * Real.log (34 / 15) ≤
        (k : ℝ) * (818310323514 / (10 : ℝ) ^ 12) := mul_le_mul_of_nonneg_left hd.2 hk
    rw [classLogParam_succ_eq]
    unfold certLogLower certLogUpper
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    constructor <;> linarith

/-- Scaled integer numerator `p_A(k)` of `(10^6)^4 (1925648 / 675) s_k (L_k^+)^2 / δ_k`. -/
def certPA (k : ℕ) : ℕ :=
  if k = 0 then 2464829440 * certLogUpperNum 0 ^ 2
  else 10475525120 * 17 ^ (k - 1) * certLogUpperNum k ^ 2

/-- Scaled integer denominator `q_A(k)` of `(10^6)^4 (1925648 / 675) s_k (L_k^+)^2 / δ_k`. -/
def certQA (k : ℕ) : ℕ :=
  if k = 0 then 6579 else 47601 * 30 ^ (k - 1)

/-- Scaled integer numerator `p_D(k)` of `(10^6)^2 (244 / 9) s_k L_k^+`. -/
def certPD (k : ℕ) : ℕ := 4880 * certLogUpperNum k

/-- Scaled integer denominator `q_D(k)` of `(10^6)^2 (244 / 9) s_k L_k^+`. -/
def certQD (k : ℕ) : ℕ := 21 * 2 ^ k

private def checkCertA (k : ℕ) : Bool :=
  decide (certQA k * (certA k - 1) ^ 4 ≤ certPA k ∧ certPA k < certQA k * certA k ^ 4)

private def checkCertD (k : ℕ) : Bool :=
  decide (certQD k * (certD k - 1) ^ 2 ≤ certPD k ∧ certPD k < certQD k * certD k ^ 2)

private theorem checkCertA_all : ∀ k ∈ List.range 129, checkCertA k = true := by decide +kernel

private theorem checkCertD_all : ∀ k ∈ List.range 129, checkCertD k = true := by decide +kernel

/-- Exact integer minimality and upper-root specification for `A_k` on `0 ≤ k ≤ 128`. -/
theorem certA_spec {k : ℕ} (hk : k ≤ 128) :
    certQA k * (certA k - 1) ^ 4 ≤ certPA k ∧ certPA k < certQA k * certA k ^ 4 := by
  have hmem : k ∈ List.range 129 := List.mem_range.mpr (by omega)
  have h := checkCertA_all k hmem
  simpa [checkCertA] using h

/-- Exact integer minimality and upper-root specification for `D_k` on `0 ≤ k ≤ 128`. -/
theorem certD_spec {k : ℕ} (hk : k ≤ 128) :
    certQD k * (certD k - 1) ^ 2 ≤ certPD k ∧ certPD k < certQD k * certD k ^ 2 := by
  have hmem : k ∈ List.range 129 := List.mem_range.mpr (by omega)
  have h := checkCertD_all k hmem
  simpa [checkCertD] using h

/-- Exact prefix sum `∑_{k=0}^{127} A_k = 557621898`. -/
theorem sum_certA_range_128 : ∑ k ∈ Finset.range 128, certA k = 557621898 := by
  decide +kernel

/-- Exact prefix sum `∑_{k=0}^{127} D_k = 126015679`. -/
theorem sum_certD_range_128 : ∑ k ∈ Finset.range 128, certD k = 126015679 := by
  decide +kernel

@[simp, grind =]
theorem certA_128 : certA 128 = 4 := by decide +kernel

@[simp, grind =]
theorem certD_128 : certD 128 = 1 := by decide +kernel

private lemma certA_pos {k : ℕ} (hk : k ≤ 128) : 0 < certA k := by
  have hlt : certPA k < certQA k * certA k ^ 4 := (certA_spec hk).2
  by_contra h0
  have hzero : certA k = 0 := by omega
  simp [hzero] at hlt

private lemma radA_upper_eq (k : ℕ) :
    (1925648 / 675 : ℝ) * (classSize k * certLogUpper k ^ 2 / classDelta k) =
      (certPA k : ℝ) / ((certQA k : ℝ) * ((10 : ℝ) ^ 6) ^ 4) := by
  rw [certLogUpper_eq_num]
  cases k with
  | zero =>
    rw [classSize_zero, largeRowCutoff_def, classDelta_def, classWeight_zero]
    simp only [certPA, certQA, ↓reduceIte]
    push_cast
    norm_num
    ring
  | succ k =>
    rw [classSize_def, largeRowCutoff_def, classDelta_def, classWeight_succ, pow_succ]
    simp only [certPA, certQA, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    push_cast
    have hpow : (15 / 17 : ℝ) ^ k * (2 : ℝ) ^ k * (17 : ℝ) ^ k = (30 : ℝ) ^ k := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      norm_num
    field_simp
    calc
      1925648 * 60 * (certLogUpperNum (k + 1) : ℝ) ^ 2 * 80 * 1190 * 47601 * (30 : ℝ) ^ k
        = (certLogUpperNum (k + 1) : ℝ) ^ 2 * (30 : ℝ) ^ k * 523577744798976000 := by ring
      _ = (certLogUpperNum (k + 1) : ℝ) ^ 2 *
            ((15 / 17 : ℝ) ^ k * (2 : ℝ) ^ k * (17 : ℝ) ^ k) * 523577744798976000 := by
            rw [hpow]
      _ = 675 * 7 * (2 : ℝ) ^ k * 2 * (certLogUpperNum (k + 1) : ℝ) ^ 2 * 43 * 123 *
            (15 / 17 : ℝ) ^ k * 10475525120 * (17 : ℝ) ^ k := by ring

private lemma radD_upper_eq (k : ℕ) :
    (244 / 9 : ℝ) * classSize k * certLogUpper k =
      (certPD k : ℝ) / ((certQD k : ℝ) * ((10 : ℝ) ^ 6) ^ 2) := by
  rw [certLogUpper_eq_num, classSize_def, largeRowCutoff_def]
  simp only [certPD, certQD]
  push_cast
  field_simp
  ring

/-- Certified rational upper comparison `(A_k / 10^6)^4 > (1925648 / 675) s_k (L_k^+)^2 / δ_k`
for `0 ≤ k ≤ 128`. -/
theorem certA_radicand_lt {k : ℕ} (hk : k ≤ 128) :
    (1925648 / 675 : ℝ) * (classSize k * certLogUpper k ^ 2 / classDelta k) <
      ((certA k : ℝ) / (10 : ℝ) ^ 6) ^ 4 := by
  have hspec : (certPA k : ℝ) < (certQA k : ℝ) * (certA k : ℝ) ^ 4 := by
    exact_mod_cast (certA_spec hk).2
  have hq_pos : 0 < (certQA k : ℝ) := by
    unfold certQA
    split_ifs <;> positivity
  rw [radA_upper_eq, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Certified rational upper comparison `(D_k / 10^6)^2 > (244 / 9) s_k L_k^+` for
`0 ≤ k ≤ 128`. -/
theorem certD_radicand_lt {k : ℕ} (hk : k ≤ 128) :
    (244 / 9 : ℝ) * classSize k * certLogUpper k <
      ((certD k : ℝ) / (10 : ℝ) ^ 6) ^ 2 := by
  have hspec : (certPD k : ℝ) < (certQD k : ℝ) * (certD k : ℝ) ^ 2 := by
    exact_mod_cast (certD_spec hk).2
  have hq_pos : 0 < (certQD k : ℝ) := by
    unfold certQD
    positivity
  rw [radD_upper_eq, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Certified upper bound `a_k < A_k / 10^6` on the fourth-root summand of `B_k(0)` for
`0 ≤ k ≤ 128`. -/
theorem fourthTerm_lt_certA {k : ℕ} (hk : k ≤ 128) :
    fourthTerm k < (certA k : ℝ) / (10 : ℝ) ^ 6 := by
  have hs : 0 < classSize k := classSize_pos k
  have hL : 0 < classLogParam k := classLogParam_pos k
  have hd : 0 < classDelta k := classDelta_pos k
  have hL_le : classLogParam k ≤ certLogUpper k := (certLogLower_le_and_le_certLogUpper k).2
  have hsq : classLogParam k ^ 2 ≤ certLogUpper k ^ 2 :=
    pow_le_pow_left₀ hL.le hL_le 2
  have hrad_le : (1925648 / 675 : ℝ) * (classSize k * classLogParam k ^ 2 / classDelta k) ≤
      (1925648 / 675 : ℝ) * (classSize k * certLogUpper k ^ 2 / classDelta k) := by
    gcongr
  have hrad_lt := lt_of_le_of_lt hrad_le (certA_radicand_lt hk)
  have hA_pos : 0 < (certA k : ℝ) / (10 : ℝ) ^ 6 :=
    div_pos (Nat.cast_pos.mpr (certA_pos hk)) (by norm_num)
  rw [fourthTerm_def]
  calc
    ((1925648 / 675 : ℝ) * (classSize k * classLogParam k ^ 2 / classDelta k)) ^ ((1 : ℝ) / 4)
      < (((certA k : ℝ) / (10 : ℝ) ^ 6) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
        Real.rpow_lt_rpow (by positivity) hrad_lt (by norm_num)
    _ = (certA k : ℝ) / (10 : ℝ) ^ 6 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le]
        have h4 : ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 := by norm_num
        rw [h4, Real.rpow_one]

/-- Certified upper bound `b_k < D_k / 10^6` on the square-root summand of `B_k(0)` for
`0 ≤ k ≤ 128`. -/
theorem sqrtTerm_lt_certD {k : ℕ} (hk : k ≤ 128) :
    sqrtTerm k < (certD k : ℝ) / (10 : ℝ) ^ 6 := by
  have hs : 0 < classSize k := classSize_pos k
  have hL : 0 < classLogParam k := classLogParam_pos k
  have hL_le : classLogParam k ≤ certLogUpper k := (certLogLower_le_and_le_certLogUpper k).2
  have hrad_le : (244 / 9 : ℝ) * classSize k * classLogParam k ≤
      (244 / 9 : ℝ) * classSize k * certLogUpper k := by
    gcongr
  have hrad_lt := lt_of_le_of_lt hrad_le (certD_radicand_lt hk)
  have hD_nonneg : 0 ≤ (certD k : ℝ) / (10 : ℝ) ^ 6 := by positivity
  rw [sqrtTerm_def]
  calc
    √((244 / 9 : ℝ) * classSize k * classLogParam k)
      < √(((certD k : ℝ) / (10 : ℝ) ^ 6) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hrad_lt
    _ = (certD k : ℝ) / (10 : ℝ) ^ 6 := Real.sqrt_sq hD_nonneg

/-! ### Certified geometric tail ratios and threshold-sum bounds -/

/-- Exact ratio `(a_{k+1} / a_k)^4 = (17 / 30) (1 + \log (34 / 15) / L_k)^2` for `k ≥ 1`. -/
theorem fourthTerm_ratio_pow_four {k : ℕ} (hk : 1 ≤ k) :
    (fourthTerm (k + 1) / fourthTerm k) ^ 4 =
      (17 / 30 : ℝ) * (1 + Real.log (34 / 15) / classLogParam k) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hs : 0 < classSize (m + 1) := classSize_pos (m + 1)
  have hs2 : 0 < classSize (m + 2) := classSize_pos (m + 2)
  have hL : 0 < classLogParam (m + 1) := classLogParam_pos (m + 1)
  have hL2 : 0 < classLogParam (m + 2) := classLogParam_pos (m + 2)
  have hd : 0 < classDelta (m + 1) := classDelta_pos (m + 1)
  have hd2 : 0 < classDelta (m + 2) := classDelta_pos (m + 2)
  have hL_step : classLogParam (m + 2) = classLogParam (m + 1) + Real.log (34 / 15) := by
    rw [classLogParam_succ_eq (m + 1), classLogParam_succ_eq m]
    push_cast
    ring
  have hp4 : ∀ {x : ℝ}, 0 ≤ x → (x ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = x := by
    intro x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    have h4 : ((1 : ℝ) / 4) * ((4 : ℕ) : ℝ) = 1 := by norm_num
    rw [h4, Real.rpow_one]
  rw [div_pow, fourthTerm_def, fourthTerm_def, hp4 (by positivity), hp4 (by positivity)]
  rw [classSize_succ (m + 1), classDelta_def (m + 2), classDelta_def (m + 1),
    classWeight_succ (m + 1), classWeight_succ m, pow_succ, hL_step]
  field_simp [hs.ne', hL.ne']
  ring

/-- Exact ratio `(b_{k+1} / b_k)^2 = (1 / 2) (1 + \log (34 / 15) / L_k)` for `k ≥ 1`. -/
theorem sqrtTerm_ratio_sq {k : ℕ} (hk : 1 ≤ k) :
    (sqrtTerm (k + 1) / sqrtTerm k) ^ 2 =
      (1 / 2 : ℝ) * (1 + Real.log (34 / 15) / classLogParam k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hs : 0 < classSize (m + 1) := classSize_pos (m + 1)
  have hs2 : 0 < classSize (m + 2) := classSize_pos (m + 2)
  have hL : 0 < classLogParam (m + 1) := classLogParam_pos (m + 1)
  have hL2 : 0 < classLogParam (m + 2) := classLogParam_pos (m + 2)
  have hL_step : classLogParam (m + 2) = classLogParam (m + 1) + Real.log (34 / 15) := by
    rw [classLogParam_succ_eq (m + 1), classLogParam_succ_eq m]
    push_cast
    ring
  rw [div_pow, sqrtTerm_def, sqrtTerm_def, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), classSize_succ (m + 1), hL_step]
  field_simp [hs.ne', hL.ne']

/-- Certified rational tail inequalities at `k = 128`. -/
theorem certified_tail_ratios :
    (17 / 30 : ℝ) * (1 + (818310323514 / (10 : ℝ) ^ 12) / certLogLower 128) ^ 2 < (7 / 8 : ℝ) ^ 4 ∧
      (1 / 2 : ℝ) * (1 + (818310323514 / (10 : ℝ) ^ 12) / certLogLower 128) < (3 / 4 : ℝ) ^ 2 := by
  unfold certLogLower
  norm_num

private lemma certLogLower_128_le_classLogParam {k : ℕ} (hk : 128 ≤ k) :
    certLogLower 128 ≤ classLogParam k := by
  have h128 := (certLogLower_le_and_le_certLogUpper 128).1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hd : 0 < Real.log (34 / 15) := Real.log_pos (by norm_num)
  have hstep : classLogParam 128 ≤ classLogParam (128 + m) := by
    rw [show 128 + m = (127 + m) + 1 by omega, show (128 : ℕ) = 127 + 1 by rfl,
      classLogParam_succ_eq (127 + m), classLogParam_succ_eq 127]
    have hm : (127 : ℝ) ≤ ((127 + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 127 ≤ 127 + m)
    nlinarith
  exact le_trans h128 hstep

/-- Certified tail ratio `(a_{k+1} / a_k)^4 < (7 / 8)^4` for all `k ≥ 128`. -/
theorem fourthTerm_tail_ratio_lt {k : ℕ} (hk : 128 ≤ k) :
    (fourthTerm (k + 1) / fourthTerm k) ^ 4 < (7 / 8 : ℝ) ^ 4 := by
  have hk1 : 1 ≤ k := by omega
  rw [fourthTerm_ratio_pow_four hk1]
  have hL_mono : certLogLower 128 ≤ classLogParam k := certLogLower_128_le_classLogParam hk
  have hlow_pos : 0 < certLogLower 128 := by
    unfold certLogLower
    norm_num
  have hd_hi : Real.log (34 / 15) ≤ 818310323514 / (10 : ℝ) ^ 12 := log_34_div_15_enclosure.2
  have hdiv : Real.log (34 / 15) / classLogParam k ≤
      (818310323514 / (10 : ℝ) ^ 12) / certLogLower 128 := by
    have hd_pos : 0 ≤ Real.log (34 / 15) := (Real.log_pos (by norm_num)).le
    exact div_le_div₀ (by norm_num) hd_hi hlow_pos hL_mono
  have hbase_nonneg : 0 ≤ 1 + Real.log (34 / 15) / classLogParam k := by
    have hd_pos : 0 ≤ Real.log (34 / 15) := (Real.log_pos (by norm_num)).le
    have hLk_pos : 0 < classLogParam k := classLogParam_pos k
    positivity
  have hsq : (1 + Real.log (34 / 15) / classLogParam k) ^ 2 ≤
      (1 + (818310323514 / (10 : ℝ) ^ 12) / certLogLower 128) ^ 2 :=
    pow_le_pow_left₀ hbase_nonneg (by linarith) 2
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsq (by norm_num)) certified_tail_ratios.1

/-- Certified tail ratio `(b_{k+1} / b_k)^2 < (3 / 4)^2` for all `k ≥ 128`. -/
theorem sqrtTerm_tail_ratio_lt {k : ℕ} (hk : 128 ≤ k) :
    (sqrtTerm (k + 1) / sqrtTerm k) ^ 2 < (3 / 4 : ℝ) ^ 2 := by
  have hk1 : 1 ≤ k := by omega
  rw [sqrtTerm_ratio_sq hk1]
  have hL_mono : certLogLower 128 ≤ classLogParam k := certLogLower_128_le_classLogParam hk
  have hlow_pos : 0 < certLogLower 128 := by
    unfold certLogLower
    norm_num
  have hd_hi : Real.log (34 / 15) ≤ 818310323514 / (10 : ℝ) ^ 12 := log_34_div_15_enclosure.2
  have hdiv : Real.log (34 / 15) / classLogParam k ≤
      (818310323514 / (10 : ℝ) ^ 12) / certLogLower 128 :=
    div_le_div₀ (by norm_num) hd_hi hlow_pos hL_mono
  exact lt_of_le_of_lt (by linarith) certified_tail_ratios.2

private lemma fourthTerm_tail_geom (m : ℕ) :
    fourthTerm (128 + m) ≤ fourthTerm 128 * (7 / 8 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrat := fourthTerm_tail_ratio_lt (k := 128 + m) (by omega)
    have hpos : 0 < fourthTerm (128 + m) := fourthTerm_pos (128 + m)
    have hstep_div : fourthTerm (128 + m + 1) / fourthTerm (128 + m) < 7 / 8 := by
      by_contra hge
      push Not at hge
      have hp : (7 / 8 : ℝ) ^ 4 ≤ (fourthTerm (128 + m + 1) / fourthTerm (128 + m)) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hge 4
      linarith
    have hstep : fourthTerm (128 + m + 1) ≤ fourthTerm (128 + m) * (7 / 8) := by
      linarith [(div_lt_iff₀ hpos).mp hstep_div]
    rw [Nat.add_assoc 128 m 1] at hstep
    calc
      fourthTerm (128 + (m + 1)) ≤ fourthTerm (128 + m) * (7 / 8) := hstep
      _ ≤ (fourthTerm 128 * (7 / 8 : ℝ) ^ m) * (7 / 8) := by gcongr
      _ = fourthTerm 128 * (7 / 8 : ℝ) ^ (m + 1) := by rw [pow_succ, mul_assoc]

private lemma sqrtTerm_tail_geom (m : ℕ) :
    sqrtTerm (128 + m) ≤ sqrtTerm 128 * (3 / 4 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrat := sqrtTerm_tail_ratio_lt (k := 128 + m) (by omega)
    have hpos : 0 < sqrtTerm (128 + m) := sqrtTerm_pos (128 + m)
    have hstep_div : sqrtTerm (128 + m + 1) / sqrtTerm (128 + m) < 3 / 4 := by
      by_contra hge
      push Not at hge
      have hp : (3 / 4 : ℝ) ^ 2 ≤ (sqrtTerm (128 + m + 1) / sqrtTerm (128 + m)) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hge 2
      linarith
    have hstep : sqrtTerm (128 + m + 1) ≤ sqrtTerm (128 + m) * (3 / 4) := by
      linarith [(div_lt_iff₀ hpos).mp hstep_div]
    rw [Nat.add_assoc 128 m 1] at hstep
    calc
      sqrtTerm (128 + (m + 1)) ≤ sqrtTerm (128 + m) * (3 / 4) := hstep
      _ ≤ (sqrtTerm 128 * (3 / 4 : ℝ) ^ m) * (3 / 4) := by gcongr
      _ = sqrtTerm 128 * (3 / 4 : ℝ) ^ (m + 1) := by rw [pow_succ, mul_assoc]

/-- Summability of the depth-zero class threshold series `∑_{k=0}^∞ B_k(0)`. -/
theorem summable_classThreshold_zero : Summable (classThreshold 0) := by
  rw [← summable_nat_add_iff 128]
  have hmaj : Summable fun m : ℕ ↦
      fourthTerm 128 * (7 / 8 : ℝ) ^ m + sqrtTerm 128 * (3 / 4 : ℝ) ^ m :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).add
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
  refine Summable.of_nonneg_of_le (fun m ↦ (classThreshold_pos le_rfl (m + 128)).le)
    (fun m ↦ ?_) hmaj
  rw [Nat.add_comm m 128, classThreshold_zero_eq]
  exact add_le_add (fourthTerm_tail_geom m) (sqrtTerm_tail_geom m)

/-- Certified upper bound `∑_{k=0}^∞ B_k(0) < 683637613 / 10^6`. -/
theorem tsum_classThreshold_zero_lt :
    ∑' k, classThreshold 0 k < 683637613 / (10 : ℝ) ^ 6 := by
  have htsum_eq : ∑' k, classThreshold 0 k =
      (∑ k ∈ Finset.range 128, classThreshold 0 k) +
        ∑' m, classThreshold 0 (m + 128) :=
    (Summable.sum_add_tsum_nat_add 128 summable_classThreshold_zero).symm
  have hpref : ∑ k ∈ Finset.range 128, classThreshold 0 k <
      (557621898 + 126015679 : ℝ) / (10 : ℝ) ^ 6 := by
    have hterm : ∀ k ∈ Finset.range 128,
        classThreshold 0 k < ((certA k : ℝ) + (certD k : ℝ)) / (10 : ℝ) ^ 6 := by
      intro k hk
      have hk_le : k ≤ 128 := by have := Finset.mem_range.mp hk; omega
      rw [classThreshold_zero_eq, add_div]
      exact add_lt_add (fourthTerm_lt_certA hk_le) (sqrtTerm_lt_certD hk_le)
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hterm
    have hrhs : ∑ k ∈ Finset.range 128, ((certA k : ℝ) + (certD k : ℝ)) / (10 : ℝ) ^ 6 =
        (557621898 + 126015679 : ℝ) / (10 : ℝ) ^ 6 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, Finset.sum_add_distrib]
      have hA : ∑ k ∈ Finset.range 128, (certA k : ℝ) = 557621898 := by
        exact_mod_cast sum_certA_range_128
      have hD : ∑ k ∈ Finset.range 128, (certD k : ℝ) = 126015679 := by
        exact_mod_cast sum_certD_range_128
      rw [hA, hD]
    linarith
  have htail : ∑' m, classThreshold 0 (m + 128) < (8 * 4 + 4 * 1 : ℝ) / (10 : ℝ) ^ 6 := by
    have hsub_sum : Summable (fun m : ℕ ↦ classThreshold 0 (m + 128)) :=
      (summable_nat_add_iff 128).mpr summable_classThreshold_zero
    have hmaj_hasSum : HasSum (fun m : ℕ ↦
        fourthTerm 128 * (7 / 8 : ℝ) ^ m + sqrtTerm 128 * (3 / 4 : ℝ) ^ m)
        (8 * fourthTerm 128 + 4 * sqrtTerm 128) := by
      have hg1 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 7 / 8)
        (by norm_num : (7 / 8 : ℝ) < 1)).mul_left (fourthTerm 128)
      have hg2 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num : (3 / 4 : ℝ) < 1)).mul_left (sqrtTerm 128)
      convert hg1.add hg2 using 1
      ring
    have hle : ∑' m, classThreshold 0 (m + 128) ≤ 8 * fourthTerm 128 + 4 * sqrtTerm 128 := by
      rw [← hmaj_hasSum.tsum_eq]
      refine Summable.tsum_le_tsum (fun m ↦ ?_) hsub_sum hmaj_hasSum.summable
      rw [Nat.add_comm m 128, classThreshold_zero_eq]
      exact add_le_add (fourthTerm_tail_geom m) (sqrtTerm_tail_geom m)
    have ha128 : fourthTerm 128 < 4 / (10 : ℝ) ^ 6 := by
      simpa [certA_128] using fourthTerm_lt_certA (k := 128) le_rfl
    have hb128 : sqrtTerm 128 < 1 / (10 : ℝ) ^ 6 := by
      simpa [certD_128] using sqrtTerm_lt_certD (k := 128) le_rfl
    linarith
  rw [htsum_eq]
  linarith

/-- Simplified rational upper bound `∑_{k=0}^∞ B_k(0) < 17091 / 25`. -/
theorem tsum_classThreshold_zero_lt_bound :
    ∑' k, classThreshold 0 k < 17091 / 25 :=
  lt_trans tsum_classThreshold_zero_lt (by norm_num)

/-- Pointwise depth scaling `B_k(R) ≤ B_k(0) (1 + R)^{1/4}` for all `0 ≤ R` and `k ≥ 0`. -/
theorem classThreshold_le_zero_mul {R : ℝ} (hR : 0 ≤ R) (k : ℕ) :
    classThreshold R k ≤ classThreshold 0 k * (1 + R) ^ ((1 : ℝ) / 4) := by
  have hs : 0 < classSize k := classSize_pos k
  have hL1 : 1 < classLogParam k := one_lt_classLogParam k
  have hL : 0 < classLogParam k := lt_trans zero_lt_one hL1
  have hd : 0 < classDelta k := classDelta_pos k
  have hz_ge1 : 1 ≤ (1 + R) ^ ((1 : ℝ) / 4) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hL_le_sq : classLogParam k ≤ classLogParam k ^ 2 := by nlinarith
  have hLR_mul : classLogParam k * R ≤ classLogParam k ^ 2 * R :=
    mul_le_mul_of_nonneg_right hL_le_sq hR
  have hLR : classLogParam k * (classLogParam k + R) ≤ classLogParam k ^ 2 * (1 + R) := by
    linarith
  have hfourth :
      ((1925648 / 675 : ℝ) *
          (classSize k * classLogParam k * (classLogParam k + R) / classDelta k)) ^
          ((1 : ℝ) / 4) ≤
        fourthTerm k * (1 + R) ^ ((1 : ℝ) / 4) := by
    have hrad : (1925648 / 675 : ℝ) *
          (classSize k * classLogParam k * (classLogParam k + R) / classDelta k) ≤
        ((1925648 / 675 : ℝ) * (classSize k * classLogParam k ^ 2 / classDelta k)) *
          (1 + R) := by
      have hdiv : classSize k * classLogParam k * (classLogParam k + R) / classDelta k ≤
          (classSize k * classLogParam k ^ 2 / classDelta k) * (1 + R) := by
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hd.le
        calc
          classSize k * classLogParam k * (classLogParam k + R)
            = classSize k * (classLogParam k * (classLogParam k + R)) := by ring
          _ ≤ classSize k * (classLogParam k ^ 2 * (1 + R)) :=
              mul_le_mul_of_nonneg_left hLR hs.le
          _ = classSize k * classLogParam k ^ 2 * (1 + R) := by ring
      nlinarith
    calc
      ((1925648 / 675 : ℝ) *
          (classSize k * classLogParam k * (classLogParam k + R) / classDelta k)) ^
          ((1 : ℝ) / 4)
        ≤ (((1925648 / 675 : ℝ) * (classSize k * classLogParam k ^ 2 / classDelta k)) *
            (1 + R)) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) hrad (by norm_num)
      _ = fourthTerm k * (1 + R) ^ ((1 : ℝ) / 4) := by
          rw [fourthTerm_def, Real.mul_rpow (by positivity) (by linarith)]
  have hsqrt : sqrtTerm k ≤ sqrtTerm k * (1 + R) ^ ((1 : ℝ) / 4) :=
    le_mul_of_one_le_right (sqrtTerm_pos k).le hz_ge1
  rw [classThreshold_def, classThreshold_zero_eq, ← sqrtTerm_def]
  linarith

/-- Depth-`R` partial threshold sum bound `∑_{k=0}^K B_k(R) ≤ (17091 / 25) (1 + R)^{1/4}` for
every `0 ≤ R` and finite cutoff `K`. -/
theorem sum_classThreshold_le {R : ℝ} (hR : 0 ≤ R) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), classThreshold R k ≤
      (17091 / 25) * (1 + R) ^ ((1 : ℝ) / 4) := by
  have hz_pos : 0 ≤ (1 + R) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (by linarith) _
  have hsum_le : ∑ k ∈ Finset.range (K + 1), classThreshold R k ≤
      (∑ k ∈ Finset.range (K + 1), classThreshold 0 k) * (1 + R) ^ ((1 : ℝ) / 4) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ ↦ classThreshold_le_zero_mul hR k
  have hpart_le : ∑ k ∈ Finset.range (K + 1), classThreshold 0 k ≤
      ∑' k, classThreshold 0 k :=
    Summable.sum_le_tsum (Finset.range (K + 1))
      (fun k _ ↦ (classThreshold_pos le_rfl k).le) summable_classThreshold_zero
  have hpart_lt : ∑ k ∈ Finset.range (K + 1), classThreshold 0 k ≤ 17091 / 25 :=
    le_trans hpart_le tsum_classThreshold_zero_lt_bound.le
  exact le_trans hsum_le (mul_le_mul_of_nonneg_right hpart_lt hz_pos)

/-- Exact numerical endpoint reserve `(7 / 2) (17091 / 25) + 2 = 2395 - 13 / 50`. -/
theorem numerical_reserve_eq :
    (7 / 2 : ℝ) * (17091 / 25) + 2 = 2395 - 13 / 50 := by
  norm_num

end Papers.arxiv_2609_08885
