module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "OptEMA: Adaptive Exponential
   Moving Average for Stochastic Optimization with Zero-Noise Optimality", arXiv:2603.09923,
   https://arxiv.org/abs/2603.09923. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09923.Measurability

import PaperLib.Optimization.FirstOrder.AdaptiveStepsize
import PaperLib.Probability.StochasticApproximation.VarianceReduction
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Analytical Supporting Lemmas for OptEMA Convergence

Scalar logarithmic and power inequalities, adaptive cumulative sum bounds, nondecreasing-weight Abel
summation bounds, properties of the corrected AdaGrad-Norm schedule `correctedRho`, and
self-normalized stochastic-gradient noise domination.

## Main declarations

* **Scalar bounds**: `log_exp_add_mul_le`, `log_one_add_mul_le_mul_log_exp`,
  `log_one_add_mul_le_one_add_log`, `le_two_mul_add_two_mul_sq_of_div_sqrt`,
  `norm_add_sq_le_two_norm_sq`, `norm_sub_sq_le_two_norm_sq`.
* **Adaptive sums & Abel summation**: `sum_Icc_div_one_add_partialSum_le_log`,
  `sum_Icc_div_sqrt_one_add_partialSum_le`, `sum_Icc_div_one_add_partialSum_rpow_le`,
  `sum_Icc_mul_sub_le_mul_of_bdd`,
  `sum_Icc_mul_sub_pred_le_mul_of_bdd`, `sum_Icc_mul_sub_le_mul_sup`.
* **Corrected AdaGrad-Norm bounds**: `correctedRho_ge_sqrt_div`,
  `correctedRho_le_one`, `correctedRho_ratio_bounds`, `correctedRho_antitone`,
  `inv_correctedRho_le`, `correctedRho_sq_le`, `correctedRho_diff_sq_div_le`,
  `inv_correctedRho_le_sqrt_one_add_gradEnergy`.
* **Self-normalized noise domination**:
  `condExp_selfNormalizedNoise_ae_le`, `integral_mul_selfNormalizedNoise_le`,
  `condExp_optEMA_selfNormalizedNoise_ae_le`, `integral_mul_optEMA_selfNormalizedNoise_le`.

## Source correspondence

* Section 3: Lemma `\label{lemma:corrected}` and its proof in
  Appendix `\label{app:lemma:corrected}`.
* Appendix `\label{app:sect:note}`: Lemma `\label{lemma:adaptive:important}`,
  Lemma `\label{lemma:sum_by_parts}`, and Lemma `\label{lemma:self:normalized:noise}`.
* Appendix `\label{app:sect:it:EMA:M}`: scalar log/sqrt helpers used in
  `\label{lemma:sum:tail}`, and `\label{lemma:M:weighted:m}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2603_09923

/-! ### Scalar logarithmic, power, and norm inequalities -/

section ScalarInequalities

/-- Elementary lower bound `e * b ≤ (e + b) * log (e + b)` for `0 ≤ b`. -/
private lemma real_exp_mul_le_add_mul_log {b : ℝ} (hb : 0 ≤ b) :
    Real.exp 1 * b ≤ (Real.exp 1 + b) * Real.log (Real.exp 1 + b) := by
  set u : ℝ := Real.log (Real.exp 1 + b)
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hsum_pos : 0 < Real.exp 1 + b := by linarith
  have hu_exp : Real.exp u = Real.exp 1 + b := Real.exp_log hsum_pos
  have hexp_lt : Real.exp 1 - 1 - u ≤ 2 - u := by
    have hlt := Real.exp_one_lt_d9
    linarith
  have h1 : Real.exp 1 - u ≤ Real.exp (Real.exp 1 - 1 - u) := by
    have hadd := Real.add_one_le_exp (Real.exp 1 - 1 - u)
    linarith
  have h2 : Real.exp (Real.exp 1 - 1 - u) ≤ Real.exp (2 - u) := Real.exp_le_exp.mpr hexp_lt
  have h3 : Real.exp (2 - u) = (Real.exp 1 * Real.exp 1) / Real.exp u := by
    rw [Real.exp_sub, show (2 : ℝ) = 1 + 1 by ring, Real.exp_add]
  have hmul : (Real.exp 1 - u) * Real.exp u ≤ Real.exp 1 * Real.exp 1 := by
    have h4 : Real.exp 1 - u ≤ (Real.exp 1 * Real.exp 1) / Real.exp u := by
      linarith [h1.trans h2, h3]
    exact (le_div_iff₀ (Real.exp_pos u)).mp h4
  rw [hu_exp] at hmul
  linarith

/-- Bernoulli-type inequality `1 + v * x ≤ (1 + x) ^ v` for `0 ≤ x` and `1 ≤ v`. -/
theorem one_add_mul_le_rpow_of_one_le {x v : ℝ} (hx : 0 ≤ x) (hv : 1 ≤ v) :
    1 + v * x ≤ (1 + x) ^ v := by
  have hv_pos : 0 < v := by linarith
  have hw1 : 0 ≤ 1 / v := by positivity
  have hw2 : 0 ≤ 1 - 1 / v := sub_nonneg.mpr ((div_le_one hv_pos).mpr hv)
  have hp1 : 0 ≤ (1 + x) ^ v := by positivity
  have hsum : 1 / v + (1 - 1 / v) = 1 := by ring
  have ham := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hp1 zero_le_one hsum
  have hpow : ((1 + x) ^ v) ^ (1 / v) = 1 + x := by
    rw [← Real.rpow_mul (by linarith), mul_one_div_cancel hv_pos.ne', Real.rpow_one]
  rw [hpow, Real.one_rpow, mul_one, mul_one] at ham
  have hmul : v * (1 + x) ≤ v * ((1 / v) * (1 + x) ^ v + (1 - 1 / v)) :=
    mul_le_mul_of_nonneg_left ham hv_pos.le
  have hrhs : v * ((1 / v) * (1 + x) ^ v + (1 - 1 / v)) = (1 + x) ^ v + (v - 1) := by
    field_simp [hv_pos.ne']
  linarith

/-- Product-argument logarithm bound `log (e + a * b) ≤ log (e + a) * log (e + b)`
for `0 ≤ a, b`. -/
theorem log_exp_add_mul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.log (Real.exp 1 + a * b) ≤ Real.log (Real.exp 1 + a) * Real.log (Real.exp 1 + b) := by
  set e : ℝ := Real.exp 1
  set v : ℝ := Real.log (e + b)
  have he_pos : 0 < e := Real.exp_pos 1
  have hv_ge : 1 ≤ v := by
    rw [show (1 : ℝ) = Real.log e by simp [e]]
    exact Real.log_le_log he_pos (by linarith)
  have hv_exp : e ^ v = e + b := by
    rw [Real.rpow_def_of_pos he_pos]
    simp [e, v, Real.exp_log (by linarith : 0 < e + b)]
  have hbern := one_add_mul_le_rpow_of_one_le (div_nonneg ha he_pos.le) hv_ge
  have hfac : e + a = e * (1 + a / e) := by field_simp [he_pos.ne']
  have hrpow : (e + a) ^ v = (e + b) * (1 + a / e) ^ v := by
    rw [hfac, Real.mul_rpow he_pos.le (by positivity), hv_exp]
  have hstep1 :
      (e + b) * (1 + v * (a / e)) ≤ (e + a) ^ v := by
    rw [hrpow]
    exact mul_le_mul_of_nonneg_left hbern (by linarith)
  have heb := real_exp_mul_le_add_mul_log hb
  have heb_div : b ≤ (e + b) * v / e := (le_div_iff₀ he_pos).mpr (by linarith)
  have hprod : a * b ≤ a * ((e + b) * v / e) := mul_le_mul_of_nonneg_left heb_div ha
  have hident : (e + b) * (1 + v * (a / e)) = e + b + a * ((e + b) * v / e) := by
    field_simp [he_pos.ne']
  have hmain : e + a * b ≤ (e + a) ^ v := by linarith
  have hlog := Real.log_le_log (by positivity) hmain
  rw [Real.log_rpow (by linarith)] at hlog
  linarith

/-- Corollary `log (1 + a * b) ≤ log (e + a) * log (e + b)` for `0 ≤ a, b`. -/
theorem log_one_add_mul_le_mul_log_exp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.log (1 + a * b) ≤ Real.log (Real.exp 1 + a) * Real.log (Real.exp 1 + b) := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h1 : Real.log (1 + a * b) ≤ Real.log (Real.exp 1 + a * b) :=
    Real.log_le_log (by positivity) (by linarith)
  exact h1.trans (log_exp_add_mul_le ha hb)

/-- Scalar factor pull-out `log (1 + κ * a) ≤ (1 + log κ) * log (e + a)` for `1 ≤ κ` and
`0 ≤ a`. -/
theorem log_one_add_mul_le_one_add_log {κ a : ℝ} (hκ : 1 ≤ κ) (ha : 0 ≤ a) :
    Real.log (1 + κ * a) ≤ (1 + Real.log κ) * Real.log (Real.exp 1 + a) := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hprod : 1 + κ * a ≤ κ * (Real.exp 1 + a) := by nlinarith
  have hlog1 : Real.log (1 + κ * a) ≤ Real.log (κ * (Real.exp 1 + a)) :=
    Real.log_le_log (by positivity) hprod
  rw [Real.log_mul (by linarith) (by positivity)] at hlog1
  have hlogκ : 0 ≤ Real.log κ := Real.log_nonneg hκ
  have hloga : 1 ≤ Real.log (Real.exp 1 + a) := calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 + a) := Real.log_le_log he_pos (by linarith)
  nlinarith

/-- For any `x ≥ 0`, `1 ≤ log (e + x)`, `0 ≤ log (e + x)`, and `log (e + x) ≤ log (e + x) ^ 2`. -/
theorem one_le_log_exp_add {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ Real.log (Real.exp 1 + x) ∧
      Real.log (Real.exp 1 + x) ≤ Real.log (Real.exp 1 + x) ^ 2 := by
  have hge : 1 ≤ Real.log (Real.exp 1 + x) := calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 + x) := Real.log_le_log (Real.exp_pos 1) (by linarith)
  exact ⟨hge, by nlinarith⟩

/-- Self-normalized quadratic decoupling: if `0 ≤ q` and `q / √(1 + q) ≤ w`, then
`q ≤ 2 * w + 2 * w ^ 2`. -/
theorem le_two_mul_add_two_mul_sq_of_div_sqrt {q w : ℝ} (hq : 0 ≤ q)
    (hw : q / Real.sqrt (1 + q) ≤ w) : q ≤ 2 * w + 2 * w ^ 2 := by
  have hw0 : 0 ≤ w := (div_nonneg hq (Real.sqrt_nonneg _)).trans hw
  by_cases hq1 : q ≤ 1
  · have hsqrt : Real.sqrt (1 + q) ≤ 2 := by
      calc Real.sqrt (1 + q) ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 := Real.sqrt_sq (by norm_num)
    have h1 : q = (q / Real.sqrt (1 + q)) * Real.sqrt (1 + q) := by
      have hspos : 0 < Real.sqrt (1 + q) := Real.sqrt_pos.mpr (by linarith)
      field_simp [hspos.ne']
    have h2 : q ≤ w * 2 := by
      rw [h1]
      exact mul_le_mul hw hsqrt (Real.sqrt_nonneg _) hw0
    linarith [sq_nonneg w]
  · have hq_gt : 1 < q := lt_of_not_ge hq1
    have hden : Real.sqrt (1 + q) ≤ Real.sqrt (2 * q) := Real.sqrt_le_sqrt (by linarith)
    have hs1 : 0 < Real.sqrt (1 + q) := Real.sqrt_pos.mpr (by linarith)
    have hs2 : 0 < Real.sqrt (2 * q) := Real.sqrt_pos.mpr (by linarith)
    have hdiv : q / Real.sqrt (2 * q) ≤ w :=
      (div_le_div_of_nonneg_left hq hs1 hden).trans hw
    have hmul : q ≤ w * Real.sqrt (2 * q) := (div_le_iff₀ hs2).mp hdiv
    have hsq : q ^ 2 ≤ 2 * w ^ 2 * q := by
      calc q ^ 2 ≤ (w * Real.sqrt (2 * q)) ^ 2 :=
            pow_le_pow_left₀ hq hmul 2
        _ = w ^ 2 * (Real.sqrt (2 * q)) ^ 2 := by ring
        _ = w ^ 2 * (2 * q) := by rw [Real.sq_sqrt (by linarith)]
        _ = 2 * w ^ 2 * q := by ring
    have hq_le : q ≤ 2 * w ^ 2 := by
      nlinarith
    linarith

/-- Parallelogram-style upper bound `‖u + v‖^2 ≤ 2 * ‖u‖^2 + 2 * ‖v‖^2`. -/
theorem norm_add_sq_le_two_norm_sq {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  have h2 : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (‖u‖ + ‖v‖) ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  exact h2.trans h3

/-- Parallelogram-style upper bound `‖u - v‖^2 ≤ 2 * ‖u‖^2 + 2 * ‖v‖^2`. -/
theorem norm_sub_sq_le_two_norm_sq {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_sq_le_two_norm_sq u (-v)

end ScalarInequalities

/-! ### Adaptive cumulative sum bounds and Abel summation (`lemma:adaptive:important`,
`lemma:sum_by_parts`) -/

section AdaptiveSumsAndAbel

/-- Helper shifting `Finset.Icc 1 k` sums to `Finset.range k` sums. -/
private lemma sum_Icc_one_eq_sum_range (b : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, b i = ∑ j ∈ Finset.range k, b (j + 1) := by
  refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
    exact Finset.mem_range.mpr (by omega)
  · intro i₁ hi₁ i₂ hi₂ h
    rcases Finset.mem_Icc.mp hi₁ with ⟨h1, _⟩
    rcases Finset.mem_Icc.mp hi₂ with ⟨h2, _⟩
    omega
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    exact ⟨j + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos j, hj'⟩, by omega⟩
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨h1, _⟩
    have hsucc : i - 1 + 1 = i := by omega
    rw [hsucc]

/-- **Lemma `lemma:adaptive:important` (a)**: for `b_1, ..., b_T ≥ 0`,
`∑ t ∈ Icc 1 T, b t / (1 + ∑ i ∈ Icc 1 t, b i) ≤ log (1 + ∑ t ∈ Icc 1 T, b t)`. -/
theorem sum_Icc_div_one_add_partialSum_le_log {b : ℕ → ℝ} {T : ℕ}
    (hb : ∀ t ∈ Finset.Icc 1 T, 0 ≤ b t) :
    ∑ t ∈ Finset.Icc 1 T, b t / (1 + ∑ i ∈ Finset.Icc 1 t, b i) ≤
      Real.log (1 + ∑ t ∈ Finset.Icc 1 T, b t) := by
  let a : ℕ → ℝ := fun j ↦ if j < T then b (j + 1) else 0
  have ha : ∀ j, 0 ≤ a j := fun j ↦ by
    by_cases hj : j < T
    · simp only [a, hj, ↓reduceIte]
      exact hb (j + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos j, hj⟩)
    · simp [a, hj]
  have hpart : ∀ k ≤ T, ∑ i ∈ Finset.Icc 1 k, b i = ∑ j ∈ Finset.range k, a j := by
    intro k hk
    rw [sum_Icc_one_eq_sum_range]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j < T := (Finset.mem_range.mp hj).trans_le hk
    simp [a, hj']
  have hsum :
      ∑ t ∈ Finset.Icc 1 T, b t / (1 + ∑ i ∈ Finset.Icc 1 t, b i) =
        ∑ j ∈ Finset.range T, a j / (1 + ∑ l ∈ Finset.range (j + 1), a l) := by
    rw [sum_Icc_one_eq_sum_range]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j < T := Finset.mem_range.mp hj
    simp only [a, hj', ↓reduceIte, hpart (j + 1) hj']
  rw [hsum, hpart T le_rfl]
  simpa using Optimization.sum_range_div_add_partialSum_le_log one_pos ha T

/-- Square-root AdaGrad-Norm cumulative sum bound over `Finset.Icc 1 T`:
`∑ t ∈ Icc 1 T, b t / √(1 + ∑ i ∈ Icc 1 t, b i) ≤ 2 * (√(1 + ∑ t ∈ Icc 1 T, b t) - 1)`. -/
theorem sum_Icc_div_sqrt_one_add_partialSum_le {b : ℕ → ℝ} {T : ℕ}
    (hb : ∀ t ∈ Finset.Icc 1 T, 0 ≤ b t) :
    ∑ t ∈ Finset.Icc 1 T, b t / Real.sqrt (1 + ∑ i ∈ Finset.Icc 1 t, b i) ≤
      2 * (Real.sqrt (1 + ∑ t ∈ Finset.Icc 1 T, b t) - 1) := by
  let a : ℕ → ℝ := fun j ↦ if j < T then b (j + 1) else 0
  have ha : ∀ j, 0 ≤ a j := fun j ↦ by
    by_cases hj : j < T
    · simp only [a, hj, ↓reduceIte]
      exact hb (j + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos j, hj⟩)
    · simp [a, hj]
  have hpart : ∀ k ≤ T, ∑ i ∈ Finset.Icc 1 k, b i = ∑ j ∈ Finset.range k, a j := by
    intro k hk
    rw [sum_Icc_one_eq_sum_range]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j < T := (Finset.mem_range.mp hj).trans_le hk
    simp [a, hj']
  have hsum :
      ∑ t ∈ Finset.Icc 1 T, b t / Real.sqrt (1 + ∑ i ∈ Finset.Icc 1 t, b i) =
        ∑ j ∈ Finset.range T, a j / Real.sqrt (1 + ∑ l ∈ Finset.range (j + 1), a l) := by
    rw [sum_Icc_one_eq_sum_range]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j < T := Finset.mem_range.mp hj
    simp only [a, hj', ↓reduceIte, hpart (j + 1) hj']
  rw [hsum, hpart T le_rfl]
  simpa using Optimization.sum_range_div_sqrt_add_partialSum_le_sub one_pos ha T

/-- Single-step inequality for `lemma:adaptive:important` (b): for `0 < u ≤ v` and `p ∈ (0, 1)`,
`(v - u) / v ^ p ≤ (1 / (1 - p)) * (v ^ (1 - p) - u ^ (1 - p))`. -/
private lemma rpow_weighted_step_le {u v p : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hp0 : 0 < p) (hp1 : p < 1) :
    (v - u) / v ^ p ≤ (1 / (1 - p)) * (v ^ (1 - p) - u ^ (1 - p)) := by
  have hv : 0 < v := hu.trans_le huv
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have ham := Real.geom_mean_le_arith_mean2_weighted hq.le hp0.le hu.le hv.le (by ring)
  have harith : (1 - p) * u + p * v = v - (1 - p) * (v - u) := by ring
  have hvp_pos : 0 < v ^ p := Real.rpow_pos_of_pos hv p
  have hmul : v ^ p * v ^ (1 - p) = v := by
    rw [← Real.rpow_add hv, add_sub_cancel, Real.rpow_one]
  have hsub : v ^ p * (v ^ (1 - p) - u ^ (1 - p)) = v - u ^ (1 - p) * v ^ p := by
    rw [mul_sub, hmul, mul_comm (v ^ p) (u ^ (1 - p))]
  have hrhs : (1 - p) * (v - u) ≤ v ^ p * (v ^ (1 - p) - u ^ (1 - p)) := by
    linarith [ham, harith, hsub]
  rw [div_le_iff₀ hvp_pos, mul_comm ((1 : ℝ) / (1 - p)) _]
  rw [show (v ^ (1 - p) - u ^ (1 - p)) * (1 / (1 - p)) * v ^ p =
      (v ^ p * (v ^ (1 - p) - u ^ (1 - p))) / (1 - p) by ring]
  exact (le_div_iff₀ hq).mpr (by linarith)

/-- **Lemma `lemma:adaptive:important` (b)**: for `b_1, ..., b_T ≥ 0` and `p ∈ (0, 1)`,
`∑ t ∈ Icc 1 T, b t / (1 + ∑ i ∈ Icc 1 t, b i) ^ p ≤
(1 / (1 - p)) * (1 + ∑ t ∈ Icc 1 T, b t) ^ (1 - p)`. -/
theorem sum_Icc_div_one_add_partialSum_rpow_le {b : ℕ → ℝ} {T : ℕ}
    (hb : ∀ t ∈ Finset.Icc 1 T, 0 ≤ b t) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∑ t ∈ Finset.Icc 1 T, b t / (1 + ∑ i ∈ Finset.Icc 1 t, b i) ^ p ≤
      (1 / (1 - p)) * (1 + ∑ t ∈ Finset.Icc 1 T, b t) ^ (1 - p) := by
  have hsharp : ∀ k : ℕ, k ≤ T →
      ∑ t ∈ Finset.Icc 1 k, b t / (1 + ∑ i ∈ Finset.Icc 1 t, b i) ^ p ≤
        (1 / (1 - p)) * ((1 + ∑ t ∈ Finset.Icc 1 k, b t) ^ (1 - p) - 1) := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      have hmT : m ≤ T := Nat.le_of_succ_le hk
      have ih' := ih hmT
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      set S : ℝ := ∑ i ∈ Finset.Icc 1 m, b i
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i hi ↦
        hb i (Finset.Icc_subset_Icc_right hmT hi)
      have hbm : 0 ≤ b (m + 1) := hb (m + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, hk⟩)
      have hS_succ : ∑ i ∈ Finset.Icc 1 (m + 1), b i = S + b (m + 1) := by
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      rw [hS_succ]
      have hstep := rpow_weighted_step_le (u := 1 + S) (v := 1 + (S + b (m + 1)))
        (by linarith) (by linarith) hp0 hp1
      have hsub : 1 + (S + b (m + 1)) - (1 + S) = b (m + 1) := by ring
      rw [hsub] at hstep
      calc (∑ t ∈ Finset.Icc 1 m, b t / (1 + ∑ i ∈ Finset.Icc 1 t, b i) ^ p) +
            b (m + 1) / (1 + (S + b (m + 1))) ^ p
          ≤ (1 / (1 - p)) * ((1 + S) ^ (1 - p) - 1) +
              (1 / (1 - p)) * ((1 + (S + b (m + 1))) ^ (1 - p) - (1 + S) ^ (1 - p)) :=
            add_le_add ih' hstep
        _ = (1 / (1 - p)) * ((1 + (S + b (m + 1))) ^ (1 - p) - 1) := by ring
  have h1 := hsharp T le_rfl
  have hS_nn : 0 ≤ ∑ t ∈ Finset.Icc 1 T, b t := Finset.sum_nonneg hb
  have hsub : (1 + ∑ t ∈ Finset.Icc 1 T, b t) ^ (1 - p) - 1 ≤
      (1 + ∑ t ∈ Finset.Icc 1 T, b t) ^ (1 - p) := by linarith
  have hq_nn : 0 ≤ 1 / (1 - p) := by positivity
  exact h1.trans (mul_le_mul_of_nonneg_left hsub hq_nn)

/-- **Lemma `lemma:sum_by_parts` (uniform-bound form)**: if `1 ≤ T`, `A` is nonnegative and
nondecreasing on `1..T`, `0 ≤ B (T + 1)`, and `B t ≤ M` for `t ∈ Icc 1 T` (`0 ≤ M`), then
`∑ t ∈ Icc 1 T, A t * (B t - B (t + 1)) ≤ A T * M`. -/
theorem sum_Icc_mul_sub_le_mul_of_bdd {A B : ℕ → ℝ} {T : ℕ} {M : ℝ} (hT : 1 ≤ T)
    (hA_nonneg : ∀ t ∈ Finset.Icc 1 T, 0 ≤ A t)
    (hA_mono : ∀ t, 1 ≤ t → t < T → A t ≤ A (t + 1))
    (hB_last : 0 ≤ B (T + 1)) (hB_le : ∀ t ∈ Finset.Icc 1 T, B t ≤ M) :
    ∑ t ∈ Finset.Icc 1 T, A t * (B t - B (t + 1)) ≤ A T * M := by
  let A' : ℕ → ℝ := fun j ↦ A (j + 1)
  let B' : ℕ → ℝ := fun j ↦ B (j + 1)
  have hshift :
      ∑ t ∈ Finset.Icc 1 T, A t * (B t - B (t + 1)) =
        ∑ j ∈ Finset.range T, A' j * (B' j - B' (j + 1)) :=
    sum_Icc_one_eq_sum_range (fun t ↦ A t * (B t - B (t + 1))) T
  rw [hshift]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hT)
  have hA0 : 0 ≤ A' 0 := hA_nonneg 1 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos m⟩)
  have hAm : ∀ i < m, A' i ≤ A' (i + 1) := fun i hi ↦
    hA_mono (i + 1) (Nat.succ_pos i) (Nat.succ_lt_succ hi)
  have hBm : ∀ t ≤ m, B' t ≤ M := fun t ht ↦
    hB_le (t + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos t, Nat.succ_le_succ ht⟩)
  have hres := Optimization.sum_mul_sub_le_mul_of_bdd hA0 hAm (show 0 ≤ B' (m + 1) from hB_last) hBm
  simpa [A'] using hres

/-- Shifted Abel summation bound for `∑ t ∈ Icc 1 T, A t * (r (t - 1) - r t)` (including `T = 0`):
when `A` is nonnegative and nondecreasing on `1..T`, `0 ≤ r T`, and `r t ≤ M` for all `t ≤ T`,
we have `∑ t ∈ Icc 1 T, A t * (r (t - 1) - r t) ≤ A T * M`. -/
theorem sum_Icc_mul_sub_pred_le_mul_of_bdd {A r : ℕ → ℝ} {T : ℕ} {M : ℝ}
    (hA_nonneg : ∀ t ∈ Finset.Icc 1 T, 0 ≤ A t)
    (hA_mono : ∀ t, 1 ≤ t → t < T → A t ≤ A (t + 1))
    (hr_last : 0 ≤ r T) (hM : 0 ≤ M) (hr_le : ∀ t ≤ T, r t ≤ M) (hAT : 0 ≤ A T) :
    ∑ t ∈ Finset.Icc 1 T, A t * (r (t - 1) - r t) ≤ A T * M := by
  cases T with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty]
    exact mul_nonneg hAT hM
  | succ m =>
    let B : ℕ → ℝ := fun t ↦ r (t - 1)
    have hsum :
        ∑ t ∈ Finset.Icc 1 (m + 1), A t * (r (t - 1) - r t) =
          ∑ t ∈ Finset.Icc 1 (m + 1), A t * (B t - B (t + 1)) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      simp [B]
    rw [hsum]
    refine sum_Icc_mul_sub_le_mul_of_bdd (Nat.succ_pos m) hA_nonneg hA_mono
      (show 0 ≤ B (m + 1 + 1) from hr_last) fun t ht ↦ ?_
    rcases Finset.mem_Icc.mp ht with ⟨_, htm⟩
    exact hr_le (t - 1) (by omega)

/-- **Lemma `lemma:sum_by_parts` (maximum form)**: if `1 ≤ T`, `A` is nonnegative and
nondecreasing on `1..T`, and `0 ≤ B (T + 1)`, then
`∑ t ∈ Icc 1 T, A t * (B t - B (t + 1)) ≤ A T * (Finset.Icc 1 T).sup' ... B`. -/
theorem sum_Icc_mul_sub_le_mul_sup {A B : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hA_nonneg : ∀ t ∈ Finset.Icc 1 T, 0 ≤ A t)
    (hA_mono : ∀ t, 1 ≤ t → t < T → A t ≤ A (t + 1))
    (hB_last : 0 ≤ B (T + 1)) :
    ∑ t ∈ Finset.Icc 1 T, A t * (B t - B (t + 1)) ≤
      A T * (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) B := by
  have h1 : 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl, hT⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hT)
  let A' : ℕ → ℝ := fun j ↦ A (j + 1)
  let B' : ℕ → ℝ := fun j ↦ B (j + 1)
  have hshift :
      ∑ t ∈ Finset.Icc 1 (m + 1), A t * (B t - B (t + 1)) =
        ∑ j ∈ Finset.range (m + 1), A' j * (B' j - B' (j + 1)) :=
    sum_Icc_one_eq_sum_range (fun t ↦ A t * (B t - B (t + 1))) (m + 1)
  have hres := Optimization.sum_mul_sub_le_mul_sup
    (hA_nonneg 1 h1)
    (fun i hi ↦ hA_mono (i + 1) (Nat.succ_pos i) (Nat.succ_lt_succ hi))
    (show 0 ≤ B' (m + 1) from hB_last)
  have hsup_eq :
      (Finset.range (m + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m)) B' =
        (Finset.Icc 1 (m + 1)).sup' (Finset.nonempty_Icc.mpr hT) B := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun j hj ↦ ?_
      have hj' : j < m + 1 := Finset.mem_range.mp hj
      exact Finset.le_sup' B (Finset.mem_Icc.mpr ⟨Nat.succ_pos j, hj'⟩)
    · refine Finset.sup'_le _ _ fun t ht ↦ ?_
      rcases Finset.mem_Icc.mp ht with ⟨ht1, htm⟩
      have hmem : t - 1 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.le_sup' B' hmem
      have hsucc : t - 1 + 1 = t := by omega
      calc B t = B' (t - 1) := by simp [B', hsucc]
        _ ≤ (Finset.range (m + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m)) B' :=
            hle
  rw [hshift]
  refine hres.trans_eq ?_
  change A (m + 1) *
      (Finset.range (m + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m)) B' =
    A (m + 1) * (Finset.Icc 1 (m + 1)).sup' (Finset.nonempty_Icc.mpr hT) B
  rw [hsup_eq]

end AdaptiveSumsAndAbel

/-! ### Properties of the corrected AdaGrad-Norm schedule (`lemma:corrected`) -/

section CorrectedRhoProperties

variable {n : ℕ}

/-- **Lemma `lemma:corrected` (a)**: for `τ ∈ [0, 1]` and `t ≥ 1`,
`√(τ / t) ≤ correctedRho τ g t ≤ 1`. -/
theorem correctedRho_ge_sqrt_div {τ : ℝ} (_hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (g : ℕ → EuclideanSpace ℝ (Fin n)) {t : ℕ} (ht : 1 ≤ t) :
    Real.sqrt (τ / (t : ℝ)) ≤ correctedRho τ g t := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  rw [correctedRho_succ]
  refine Real.sqrt_le_sqrt ?_
  have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hG : 0 ≤ gradEnergy g (k + 1) := gradEnergy_nonneg g (k + 1)
  have hden : 0 < 1 + gradEnergy g (k + 1) := by linarith
  have htau_le : τ / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hk_pos]
    exact hτ1.trans (by exact_mod_cast Nat.succ_pos k)
  rw [div_le_div_iff₀ hk_pos hden]
  have hktau : (τ / ((k + 1 : ℕ) : ℝ)) * ((k + 1 : ℕ) : ℝ) = τ :=
    div_mul_cancel₀ _ hk_pos.ne'
  have hk_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  calc τ * (1 + gradEnergy g (k + 1))
      = τ + τ * gradEnergy g (k + 1) := by ring
    _ ≤ ((k + 1 : ℕ) : ℝ) +
          ((τ / ((k + 1 : ℕ) : ℝ)) * ((k + 1 : ℕ) : ℝ)) * gradEnergy g (k + 1) := by
        rw [hktau]
        have h1 : τ ≤ ((k + 1 : ℕ) : ℝ) := hτ1.trans hk_ge1
        linarith
    _ = (1 + (τ / ((k + 1 : ℕ) : ℝ)) * gradEnergy g (k + 1)) * ((k + 1 : ℕ) : ℝ) := by ring

/-- **Lemma `lemma:corrected` (a), upper bound**: for `τ ≤ 1` and all `t : ℕ`,
`correctedRho τ g t ≤ 1`. -/
theorem correctedRho_le_one {τ : ℝ} (hτ1 : τ ≤ 1)
    (g : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    correctedRho τ g t ≤ 1 := by
  cases t with
  | zero => simp
  | succ k =>
    rw [correctedRho_succ]
    refine Real.sqrt_le_one.mpr ?_
    have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hG := gradEnergy_nonneg g (k + 1)
    have htau_le : τ / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hk_pos]
      exact hτ1.trans (by exact_mod_cast Nat.succ_pos k)
    exact div_le_one_of_le₀ (by nlinarith) (by linarith)

/-- Averaged gradient energy bound: `gradEnergy g t ≤ t * maxGradNorm g t ^ 2`. -/
private lemma gradEnergy_le_mul_maxGradNorm_sq (g : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    gradEnergy g t ≤ (t : ℝ) * maxGradNorm g t ^ 2 := by
  rw [gradEnergy_def]
  have hterm : ∀ i ∈ Finset.Icc 1 t, ‖g i‖ ^ 2 ≤ maxGradNorm g t ^ 2 := fun i hi ↦ by
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hit⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_maxGradNorm hi1 hit) 2
  have hsum := Finset.sum_le_sum hterm
  simpa [Nat.card_Icc, nsmul_eq_mul] using hsum

/-- **Lemma `lemma:corrected` (b)**: for `τ ∈ [0, 1]` and `t ≥ 1`,
`1 ≤ ρ_{t-1} / ρ_t ≤ √(1 + \hat{g}_t^2 / (1 + G_{t-1}))`. -/
theorem correctedRho_ratio_bounds {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (g : ℕ → EuclideanSpace ℝ (Fin n)) {t : ℕ} (ht : 1 ≤ t) :
    1 ≤ correctedRho τ g (t - 1) / correctedRho τ g t ∧
      correctedRho τ g (t - 1) / correctedRho τ g t ≤
        Real.sqrt (1 + maxGradNorm g t ^ 2 / (1 + gradEnergy g (t - 1))) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  rw [Nat.add_sub_cancel]
  have hrho_pos : 0 < correctedRho τ g (k + 1) := correctedRho_pos hτ0 g (k + 1)
  have hrho_prev_pos : 0 < correctedRho τ g k := correctedRho_pos hτ0 g k
  have hG_k : 0 ≤ gradEnergy g k := gradEnergy_nonneg g k
  have hG_succ : 0 ≤ gradEnergy g (k + 1) := gradEnergy_nonneg g (k + 1)
  have hden_k : 0 < 1 + gradEnergy g k := by linarith
  have hden_succ : 0 < 1 + gradEnergy g (k + 1) := by linarith
  have hk_succ_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hmono : correctedRho τ g (k + 1) ≤ correctedRho τ g k := by
    cases k with
    | zero => simpa using correctedRho_le_one hτ1 g 1
    | succ m =>
      rw [correctedRho_succ, correctedRho_succ]
      refine Real.sqrt_le_sqrt ?_
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hm_le : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (m + 1)
      have htau_mono : τ / ((m + 2 : ℕ) : ℝ) ≤ τ / ((m + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left hτ0 hm_pos hm_le
      have hG_mono : gradEnergy g (m + 1) ≤ gradEnergy g (m + 2) :=
        gradEnergy_mono (Nat.le_succ (m + 1))
      have hphi_mono :
          (1 + (τ / ((m + 2 : ℕ) : ℝ)) * gradEnergy g (m + 2)) / (1 + gradEnergy g (m + 2)) ≤
            (1 + (τ / ((m + 2 : ℕ) : ℝ)) * gradEnergy g (m + 1)) / (1 + gradEnergy g (m + 1)) := by
        have hm2_le : τ / ((m + 2 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact hτ1.trans (by exact_mod_cast Nat.succ_pos (m + 1))
        rw [div_le_div_iff₀ (by linarith) (by linarith [gradEnergy_nonneg g (m + 1)])]
        nlinarith [sub_nonneg.mpr hG_mono, sub_nonneg.mpr hm2_le]
      have hphi_tau :
          (1 + (τ / ((m + 2 : ℕ) : ℝ)) * gradEnergy g (m + 1)) / (1 + gradEnergy g (m + 1)) ≤
            (1 + (τ / ((m + 1 : ℕ) : ℝ)) * gradEnergy g (m + 1)) / (1 + gradEnergy g (m + 1)) := by
        refine div_le_div_of_nonneg_right ?_ (by linarith [gradEnergy_nonneg g (m + 1)])
        have hGm1 := gradEnergy_nonneg g (m + 1)
        gcongr
      exact hphi_mono.trans hphi_tau
  have hge1 : 1 ≤ correctedRho τ g k / correctedRho τ g (k + 1) := (one_le_div hrho_pos).mpr hmono
  refine ⟨hge1, ?_⟩
  have hratio_sq :
      (correctedRho τ g k / correctedRho τ g (k + 1)) ^ 2 ≤
        1 + maxGradNorm g (k + 1) ^ 2 / (1 + gradEnergy g k) := by
    have hdiff_sq :
        correctedRho τ g k ^ 2 - correctedRho τ g (k + 1) ^ 2 ≤
          (maxGradNorm g (k + 1) ^ 2 / (1 + gradEnergy g k)) * correctedRho τ g (k + 1) ^ 2 := by
      cases k with
      | zero =>
        simp only [correctedRho_zero, one_pow, correctedRho_succ, Nat.zero_add, Nat.cast_one,
          div_one, gradEnergy_zero, add_zero]
        have hsq_g : gradEnergy g 1 = ‖g 1‖ ^ 2 := by simp [gradEnergy_def]
        have hrho1_sq :
            Real.sqrt ((1 + τ * gradEnergy g 1) / (1 + gradEnergy g 1)) ^ 2 =
              (1 + τ * gradEnergy g 1) / (1 + gradEnergy g 1) :=
          Real.sq_sqrt (div_nonneg (by positivity) (by linarith))
        rw [hrho1_sq, hsq_g]
        have hmax1 : ‖g 1‖ ^ 2 ≤ maxGradNorm g 1 ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_maxGradNorm le_rfl le_rfl) 2
        have hnorm1 : 0 ≤ ‖g 1‖ ^ 2 := sq_nonneg _
        have h1 : (1 - τ) * ‖g 1‖ ^ 2 ≤ maxGradNorm g 1 ^ 2 := by nlinarith
        have h2 : maxGradNorm g 1 ^ 2 ≤ maxGradNorm g 1 ^ 2 * (1 + τ * ‖g 1‖ ^ 2) := by
          have hm0 : 0 ≤ maxGradNorm g 1 ^ 2 := sq_nonneg _
          have hfac : 1 ≤ 1 + τ * ‖g 1‖ ^ 2 := by nlinarith
          nlinarith
        have hnum : (1 - τ) * ‖g 1‖ ^ 2 ≤ maxGradNorm g 1 ^ 2 * (1 + τ * ‖g 1‖ ^ 2) := h1.trans h2
        have hden1 : (0 : ℝ) < 1 + ‖g 1‖ ^ 2 := by positivity
        calc 1 - (1 + τ * ‖g 1‖ ^ 2) / (1 + ‖g 1‖ ^ 2)
            = ((1 - τ) * ‖g 1‖ ^ 2) / (1 + ‖g 1‖ ^ 2) := by
              field_simp [hden1.ne']; ring
          _ ≤ (maxGradNorm g 1 ^ 2 * (1 + τ * ‖g 1‖ ^ 2)) / (1 + ‖g 1‖ ^ 2) :=
              div_le_div_of_nonneg_right hnum hden1.le
          _ = maxGradNorm g 1 ^ 2 * ((1 + τ * ‖g 1‖ ^ 2) / (1 + ‖g 1‖ ^ 2)) := by ring
      | succ m =>
        have hsq1 : correctedRho τ g (m + 1) ^ 2 =
            (1 + (τ / ((m + 1 : ℕ) : ℝ)) * gradEnergy g (m + 1)) /
              (1 + gradEnergy g (m + 1)) := by
          rw [correctedRho_succ]
          exact Real.sq_sqrt
            (div_nonneg (by positivity) (by linarith [gradEnergy_nonneg g (m + 1)]))
        have hsq2 : correctedRho τ g (m + 2) ^ 2 =
            (1 + (τ / ((m + 2 : ℕ) : ℝ)) * gradEnergy g (m + 2)) /
              (1 + gradEnergy g (m + 2)) := by
          rw [correctedRho_succ]
          exact Real.sq_sqrt
            (div_nonneg (by positivity) (by linarith [gradEnergy_nonneg g (m + 2)]))
        rw [hsq1, hsq2]
        set G1 : ℝ := gradEnergy g (m + 1)
        set G2 : ℝ := gradEnergy g (m + 2)
        set g2 : ℝ := ‖g (m + 2)‖ ^ 2
        set gMax2 : ℝ := maxGradNorm g (m + 2) ^ 2
        set n1 : ℝ := ((m + 1 : ℕ) : ℝ)
        set n2 : ℝ := ((m + 2 : ℕ) : ℝ)
        have hn2_eq : n2 = n1 + 1 := by simp only [n1, n2]; push_cast; ring
        have hG2_eq : G2 = G1 + g2 := gradEnergy_succ g (m + 1)
        have hG1_le : G1 ≤ n1 * gMax2 := by
          have hm_le : maxGradNorm g (m + 1) ^ 2 ≤ gMax2 :=
            pow_le_pow_left₀ (maxGradNorm_nonneg g (m + 1))
              (maxGradNorm_mono (Nat.le_succ (m + 1))) 2
          calc G1 ≤ n1 * maxGradNorm g (m + 1) ^ 2 :=
                gradEnergy_le_mul_maxGradNorm_sq g (m + 1)
            _ ≤ n1 * gMax2 := mul_le_mul_of_nonneg_left hm_le (by positivity)
        have hg2_le : g2 ≤ gMax2 := pow_le_pow_left₀ (norm_nonneg _)
          (norm_le_maxGradNorm (Nat.succ_pos (m + 1)) le_rfl) 2
        have hn1_pos : 0 < n1 := by positivity
        have hn2_pos : 0 < n2 := by positivity
        have hG1_nn : 0 ≤ G1 := gradEnergy_nonneg g (m + 1)
        have hG2_nn : 0 ≤ G2 := gradEnergy_nonneg g (m + 2)
        have hden1 : 0 < 1 + G1 := by linarith
        have hden2 : 0 < 1 + G2 := by linarith
        have hsplit :
            (1 + (τ / n1) * G1) / (1 + G1) - (1 + (τ / n2) * G2) / (1 + G2) =
              (τ * G1) / (n2 * n1 * (1 + G1)) + ((n2 - τ) * g2) / (n2 * (1 + G1) * (1 + G2)) := by
          field_simp [hn1_pos.ne', hn2_pos.ne', hden1.ne', hden2.ne']
          rw [hG2_eq, hn2_eq]
          ring
        rw [hsplit]
        have hterm1 :
            (τ * G1) / (n2 * n1 * (1 + G1)) ≤ (τ * gMax2) / (n2 * (1 + G1)) := by
          have h1 : τ * G1 ≤ τ * (n1 * gMax2) := mul_le_mul_of_nonneg_left hG1_le hτ0
          calc (τ * G1) / (n2 * n1 * (1 + G1))
              ≤ (τ * (n1 * gMax2)) / (n2 * n1 * (1 + G1)) :=
                div_le_div_of_nonneg_right h1 (by positivity)
            _ = (τ * gMax2) / (n2 * (1 + G1)) := by
                field_simp [hn1_pos.ne', hn2_pos.ne', hden1.ne']
        have hterm2 :
            ((n2 - τ) * g2) / (n2 * (1 + G1) * (1 + G2)) ≤
              ((n2 - τ) * gMax2) / (n2 * (1 + G1) * (1 + G2)) := by
          have hn2_ge1 : (1 : ℝ) ≤ n2 := by dsimp [n2]; norm_cast
          have hcoeff : 0 ≤ n2 - τ := by linarith
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg2_le hcoeff) (by positivity)
        have hsum_eq :
            (τ * gMax2) / (n2 * (1 + G1)) + ((n2 - τ) * gMax2) / (n2 * (1 + G1) * (1 + G2)) =
              (gMax2 / (1 + G1)) * ((1 + (τ / n2) * G2) / (1 + G2)) := by
          field_simp [hn2_pos.ne', hden1.ne', hden2.ne']
          ring
        linarith [hterm1, hterm2, hsum_eq]
    have hrho_sq_pos : 0 < correctedRho τ g (k + 1) ^ 2 := sq_pos_of_pos hrho_pos
    rw [div_pow, div_le_iff₀ hrho_sq_pos]
    linarith
  calc correctedRho τ g k / correctedRho τ g (k + 1)
      = Real.sqrt ((correctedRho τ g k / correctedRho τ g (k + 1)) ^ 2) :=
        (Real.sqrt_sq (div_nonneg hrho_prev_pos.le hrho_pos.le)).symm
    _ ≤ Real.sqrt (1 + maxGradNorm g (k + 1) ^ 2 / (1 + gradEnergy g k)) :=
        Real.sqrt_le_sqrt hratio_sq

/-- `correctedRho τ g` is antitone in `t`: for `s ≤ t`,
`correctedRho τ g t ≤ correctedRho τ g s`. -/
theorem correctedRho_antitone {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (g : ℕ → EuclideanSpace ℝ (Fin n)) {s t : ℕ} (hst : s ≤ t) :
    correctedRho τ g t ≤ correctedRho τ g s := by
  have hstep : ∀ k : ℕ, correctedRho τ g (k + 1) ≤ correctedRho τ g k := fun k ↦ by
    have h1 := (correctedRho_ratio_bounds hτ0 hτ1 g (Nat.succ_pos k)).1
    have hpos := correctedRho_pos hτ0 g (k + 1)
    simp only [Nat.succ_sub_one] at h1
    exact (one_le_div hpos).mp h1
  exact antitone_nat_of_succ_le hstep hst

/-- Consequence of `lemma:corrected` (b) under `‖g i‖ ≤ gHat` (`1 ≤ i ≤ t`):
`1 / ρ_t ≤ (1 + gHat) / ρ_{t-1}` for `t ≥ 1`. -/
theorem inv_correctedRho_le {τ gHat : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hgHat : 0 ≤ gHat)
    {g : ℕ → EuclideanSpace ℝ (Fin n)} {t : ℕ} (ht : 1 ≤ t)
    (hg : ∀ i, 1 ≤ i → i ≤ t → ‖g i‖ ≤ gHat) :
    (1 : ℝ) / correctedRho τ g t ≤ (1 + gHat) / correctedRho τ g (t - 1) := by
  have hratio := (correctedRho_ratio_bounds hτ0 hτ1 g ht).2
  have hmax : maxGradNorm g t ≤ gHat := maxGradNorm_le_of_forall hgHat hg
  have hG : 0 ≤ gradEnergy g (t - 1) := gradEnergy_nonneg g (t - 1)
  have hden : 1 ≤ 1 + gradEnergy g (t - 1) := by linarith
  have h1 :
      Real.sqrt (1 + maxGradNorm g t ^ 2 / (1 + gradEnergy g (t - 1))) ≤
        Real.sqrt (1 + gHat ^ 2) := by
    refine Real.sqrt_le_sqrt ?_
    have hdiv : maxGradNorm g t ^ 2 / (1 + gradEnergy g (t - 1)) ≤ maxGradNorm g t ^ 2 :=
      div_le_self (sq_nonneg _) hden
    have hsq : maxGradNorm g t ^ 2 ≤ gHat ^ 2 :=
      pow_le_pow_left₀ (maxGradNorm_nonneg g t) hmax 2
    linarith
  have h2 : Real.sqrt (1 + gHat ^ 2) ≤ 1 + gHat := by
    refine (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩
  have hbd : correctedRho τ g (t - 1) / correctedRho τ g t ≤ 1 + gHat := hratio.trans (h1.trans h2)
  have hprev : 0 < correctedRho τ g (t - 1) := correctedRho_pos hτ0 g (t - 1)
  have hcur : 0 < correctedRho τ g t := correctedRho_pos hτ0 g t
  rw [div_le_div_iff₀ hcur hprev]
  rw [div_le_iff₀ hcur] at hbd
  linarith

/-- **Lemma `lemma:corrected` (c)**: for `τ ∈ [0, 1]` and `t ≥ 1`,
`ρ_t^2 ≤ (1 + \hat{g}_t^2) / (1 + G_t)`. -/
theorem correctedRho_sq_le {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (g : ℕ → EuclideanSpace ℝ (Fin n)) {t : ℕ} (ht : 1 ≤ t) :
    correctedRho τ g t ^ 2 ≤ (1 + maxGradNorm g t ^ 2) / (1 + gradEnergy g t) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  have hG_nn : 0 ≤ gradEnergy g (k + 1) := gradEnergy_nonneg g (k + 1)
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  rw [correctedRho_succ, Real.sq_sqrt (div_nonneg (by positivity) (by linarith))]
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  have hG := gradEnergy_le_mul_maxGradNorm_sq g (k + 1)
  have hdiv : (τ / ((k + 1 : ℕ) : ℝ)) * gradEnergy g (k + 1) ≤ maxGradNorm g (k + 1) ^ 2 := by
    calc (τ / ((k + 1 : ℕ) : ℝ)) * gradEnergy g (k + 1)
        ≤ (1 / ((k + 1 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) * maxGradNorm g (k + 1) ^ 2) :=
          mul_le_mul (div_le_div_of_nonneg_right hτ1 hk_pos.le) hG hG_nn (by positivity)
      _ = maxGradNorm g (k + 1) ^ 2 := by field_simp [hk_pos.ne']
  linarith

/-- **Lemma `lemma:corrected` (d)**: for `τ ∈ [0, 1]` and `t ≥ 1`,
`(ρ_{t-1} - ρ_t)^2 / ρ_t ≤ \hat{g}_t^3 / (1 + G_t)`. -/
theorem correctedRho_diff_sq_div_le {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (g : ℕ → EuclideanSpace ℝ (Fin n)) {t : ℕ} (ht : 1 ≤ t) :
    (correctedRho τ g (t - 1) - correctedRho τ g t) ^ 2 / correctedRho τ g t ≤
      maxGradNorm g t ^ 3 / (1 + gradEnergy g t) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  rw [Nat.add_sub_cancel]
  set rPrev : ℝ := correctedRho τ g k
  set rCur : ℝ := correctedRho τ g (k + 1)
  set x : ℝ := rPrev / rCur
  set M : ℝ := maxGradNorm g (k + 1)
  set A : ℝ := 1 + gradEnergy g k
  set y : ℝ := M ^ 2 / A
  have hrPrev_pos : 0 < rPrev := correctedRho_pos hτ0 g k
  have hrPrev_le : rPrev ≤ 1 := correctedRho_le_one hτ1 g k
  have hrCur_pos : 0 < rCur := correctedRho_pos hτ0 g (k + 1)
  have hM_nn : 0 ≤ M := maxGradNorm_nonneg g (k + 1)
  have hA_ge1 : 1 ≤ A := by linarith [gradEnergy_nonneg g k]
  have hy_nn : 0 ≤ y := div_nonneg (sq_nonneg M) (by linarith)
  have hx_bounds := correctedRho_ratio_bounds hτ0 hτ1 g ht
  rw [Nat.add_sub_cancel] at hx_bounds
  have hx_ge1 : 1 ≤ x := hx_bounds.1
  have hx_le : x ≤ Real.sqrt (1 + y) := hx_bounds.2
  have h1 : (rPrev - rCur) ^ 2 / rCur ≤ (x - 1) ^ 2 / x := by
    have heq : (rPrev - rCur) ^ 2 / rCur = rPrev * ((x - 1) ^ 2 / x) := by
      simp only [x]
      field_simp [hrPrev_pos.ne', hrCur_pos.ne']
    rw [heq]
    have hnn : 0 ≤ (x - 1) ^ 2 / x := by positivity
    nlinarith
  have h2 : (x - 1) ^ 2 / x ≤ (Real.sqrt (1 + y) - 1) ^ 2 / Real.sqrt (1 + y) := by
    set s : ℝ := Real.sqrt (1 + y)
    have hs_ge1 : 1 ≤ s := Real.one_le_sqrt.mpr (by linarith)
    have hdiff :
        (s - 1) ^ 2 / s - (x - 1) ^ 2 / x =
          (s - x) * (x * s - 1) / (x * s) := by
      field_simp [(by linarith : 0 < x), (by linarith : 0 < s)]
      ring
    have hnonneg : 0 ≤ (s - x) * (x * s - 1) / (x * s) := by
      have hxs : 1 ≤ x * s := one_le_mul_of_one_le_of_one_le hx_ge1 hs_ge1
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hx_le) (sub_nonneg.mpr hxs)) (by positivity)
    linarith
  have h3 : (Real.sqrt (1 + y) - 1) ^ 2 / Real.sqrt (1 + y) ≤
      M ^ 3 / (Real.sqrt A * (A + M ^ 2)) := by
    by_cases hM0 : M = 0
    · simp only [y, hM0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        add_zero, Real.sqrt_one, sub_self, div_one, le_refl]
    · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
      have hs_pos : 0 < Real.sqrt (1 + y) := Real.sqrt_pos.mpr (by linarith)
      have hs_sq : Real.sqrt (1 + y) ^ 2 = 1 + y := Real.sq_sqrt (by linarith)
      have hconj : Real.sqrt (1 + y) - 1 = y / (Real.sqrt (1 + y) + 1) := by
        rw [eq_div_iff (by positivity)]
        nlinarith [hs_sq]
      have hsqrt_le : Real.sqrt (y * (1 + y)) ≤ (Real.sqrt (1 + y) + 1) ^ 2 := by
        have h1y : Real.sqrt (y * (1 + y)) ≤ 1 + y := by
          refine Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
        have h2y : 1 + y ≤ (Real.sqrt (1 + y) + 1) ^ 2 := by
          nlinarith [hs_sq, Real.sqrt_nonneg (1 + y)]
        exact h1y.trans h2y
      have hsqrt_y : Real.sqrt (y * (1 + y)) = (M / Real.sqrt A) * Real.sqrt (1 + y) := by
        rw [Real.sqrt_mul hy_nn, show Real.sqrt y = M / Real.sqrt A by
          rw [show y = (M / Real.sqrt A) ^ 2 by rw [div_pow, Real.sq_sqrt (by linarith)],
            Real.sqrt_sq (by positivity)]]
      have hden_pos : 0 < Real.sqrt (1 + y) * Real.sqrt (y * (1 + y)) := by
        rw [hsqrt_y]
        positivity
      have hbound1 :
          (Real.sqrt (1 + y) - 1) ^ 2 / Real.sqrt (1 + y) ≤
            y ^ 2 / (Real.sqrt (1 + y) * Real.sqrt (y * (1 + y))) := by
        rw [hconj, div_pow, div_div]
        refine div_le_div_of_nonneg_left (sq_nonneg y) hden_pos ?_
        rw [mul_comm (Real.sqrt (1 + y))]
        exact mul_le_mul_of_nonneg_right hsqrt_le hs_pos.le
      have hsqrtA_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr (by linarith)
      have heq_rhs :
          y ^ 2 / (Real.sqrt (1 + y) * Real.sqrt (y * (1 + y))) =
            M ^ 3 / (Real.sqrt A * (A + M ^ 2)) := by
        rw [hsqrt_y]
        set sA : ℝ := Real.sqrt A
        have hsA_sq : sA ^ 2 = A := Real.sq_sqrt (by linarith)
        have hs1 : Real.sqrt (1 + y) ^ 2 = 1 + y := hs_sq
        have hA_ne : A ≠ 0 := by linarith
        have hden_ne : sA ^ 2 + M ^ 2 ≠ 0 := by positivity
        have hy_eq : y = M ^ 2 / sA ^ 2 := by rw [hsA_sq]
        calc y ^ 2 / (Real.sqrt (1 + y) * (M / sA * Real.sqrt (1 + y)))
            = (y ^ 2 * sA) / (M * Real.sqrt (1 + y) ^ 2) := by
              field_simp [hM_pos.ne', hsqrtA_pos.ne', hs_pos.ne']
          _ = (y ^ 2 * sA) / (M * (1 + y)) := by rw [hs1]
          _ = M ^ 3 / (sA * (sA ^ 2 + M ^ 2)) := by
              rw [hy_eq]
              field_simp [hsqrtA_pos.ne', hM_pos.ne', hden_ne]
          _ = M ^ 3 / (sA * (A + M ^ 2)) := by rw [hsA_sq]
      exact hbound1.trans_eq heq_rhs
  have h4 : M ^ 3 / (Real.sqrt A * (A + M ^ 2)) ≤ M ^ 3 / (1 + gradEnergy g (k + 1)) := by
    have hsqrtA_ge1 : 1 ≤ Real.sqrt A := Real.one_le_sqrt.mpr hA_ge1
    have hg_le : ‖g (k + 1)‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_le_maxGradNorm (Nat.succ_pos k) le_rfl) 2
    have hden_le : 1 + gradEnergy g (k + 1) ≤ Real.sqrt A * (A + M ^ 2) := by
      have hG_eq : 1 + gradEnergy g (k + 1) = A + ‖g (k + 1)‖ ^ 2 := by
        simp only [A, gradEnergy_succ]
        ring
      rw [hG_eq]
      have hstep : A + ‖g (k + 1)‖ ^ 2 ≤ A + M ^ 2 := by linarith
      have hmul : A + M ^ 2 ≤ Real.sqrt A * (A + M ^ 2) := by nlinarith
      exact hstep.trans hmul
    exact div_le_div_of_nonneg_left (pow_nonneg hM_nn 3)
      (by linarith [gradEnergy_nonneg g (k + 1)]) hden_le
  exact h1.trans (h2.trans (h3.trans h4))

/-- Inverse corrected-rho bound `1 / ρ_t ≤ √(1 + G_t)` for `0 ≤ τ` and all `t : ℕ`. -/
theorem inv_correctedRho_le_sqrt_one_add_gradEnergy {τ : ℝ} (hτ0 : 0 ≤ τ)
    (g : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    (1 : ℝ) / correctedRho τ g t ≤ Real.sqrt (1 + gradEnergy g t) := by
  cases t with
  | zero => simp
  | succ k =>
    rw [correctedRho_succ]
    have hG := gradEnergy_nonneg g (k + 1)
    have hnum_ge : 1 ≤ 1 + (τ / ((k + 1 : ℕ) : ℝ)) * gradEnergy g (k + 1) := by
      have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      nlinarith [div_nonneg hτ0 hk_pos.le]
    have hden_pos : 0 < 1 + gradEnergy g (k + 1) := by linarith
    have hdiv :
        (1 : ℝ) / ((1 + (τ / ((k + 1 : ℕ) : ℝ)) * gradEnergy g (k + 1)) /
            (1 + gradEnergy g (k + 1))) ≤ 1 + gradEnergy g (k + 1) := by
      rw [one_div_div]
      exact div_le_self hden_pos.le hnum_ge
    have hsq_inv :
        (1 : ℝ) / Real.sqrt ((1 + (τ / ((k + 1 : ℕ) : ℝ)) * gradEnergy g (k + 1)) /
            (1 + gradEnergy g (k + 1))) =
          Real.sqrt ((1 : ℝ) / ((1 + (τ / ((k + 1 : ℕ) : ℝ)) * gradEnergy g (k + 1)) /
            (1 + gradEnergy g (k + 1)))) := by
      rw [one_div, one_div, Real.sqrt_inv]
    rw [hsq_inv]
    exact Real.sqrt_le_sqrt hdiv

end CorrectedRhoProperties

/-! ### Self-normalized noise domination (`lemma:self:normalized:noise`) -/

section SelfNormalizedNoise

variable {n : ℕ} {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}

/-- **Lemma `lemma:self:normalized:noise` (conditional form)**: if `g` is `ℱ t`-measurable,
`grad` and `A` are `ℱ (t - 1)`-measurable, `E[g | ℱ (t-1)] = grad` a.s., `‖g‖ ≤ gHat` a.s.,
`‖grad‖ ≤ gHat` a.s., and `1 ≤ A` a.s., then
`E[‖g - grad‖^2 / (A + ‖g‖^2) | ℱ (t-1)] ≤ (4 + 2 gHat^2) * E[‖g‖^2 / (A + ‖g‖^2) | ℱ (t-1)]`
almost surely. -/
theorem condExp_selfNormalizedNoise_ae_le
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {t : ℕ} (_ht : 1 ≤ t)
    {g grad : Ω → EuclideanSpace ℝ (Fin n)} {A : Ω → ℝ} {gHat : ℝ} (_hgHat : 0 ≤ gHat)
    (hg_meas : Measurable[ℱ t] g) (hgrad_meas : Measurable[ℱ (t - 1)] grad)
    (hA_meas : Measurable[ℱ (t - 1)] A)
    (hg_unbiased : μ[g | ℱ (t - 1)] =ᵐ[μ] grad)
    (hg_bdd : ∀ᵐ ω ∂μ, ‖g ω‖ ≤ gHat)
    (hgrad_bdd : ∀ᵐ ω ∂μ, ‖grad ω‖ ≤ gHat)
    (hA_ge : ∀ᵐ ω ∂μ, 1 ≤ A ω) :
    μ[(fun ω ↦ ‖g ω - grad ω‖ ^ 2 / (A ω + ‖g ω‖ ^ 2)) | ℱ (t - 1)] ≤ᵐ[μ]
      fun ω ↦ (4 + 2 * gHat ^ 2) *
        μ[(fun ω' ↦ ‖g ω'‖ ^ 2 / (A ω' + ‖g ω'‖ ^ 2)) | ℱ (t - 1)] ω := by
  have hm_prev : ℱ (t - 1) ≤ mΩ := ℱ.le (t - 1)
  have hm_cur : ℱ t ≤ mΩ := ℱ.le t
  have hgrad_cur : Measurable[ℱ t] grad := hgrad_meas.mono (ℱ.mono (Nat.sub_le t 1)) le_rfl
  have hA_cur : Measurable[ℱ t] A := hA_meas.mono (ℱ.mono (Nat.sub_le t 1)) le_rfl
  have hg_sm : StronglyMeasurable[ℱ t] g := hg_meas.stronglyMeasurable
  have hgrad_sm : StronglyMeasurable[ℱ (t - 1)] grad := hgrad_meas.stronglyMeasurable
  have hA_sm : StronglyMeasurable[ℱ (t - 1)] A := hA_meas.stronglyMeasurable
  have hg_L2 : MemLp g 2 μ :=
    MemLp.of_bound (hg_sm.mono hm_cur).aestronglyMeasurable gHat hg_bdd
  have hgrad_L2 : MemLp grad 2 μ :=
    MemLp.of_bound (hgrad_sm.mono hm_prev).aestronglyMeasurable gHat hgrad_bdd
  have hnoise_L2 : MemLp (fun ω ↦ g ω - grad ω) 2 μ := hg_L2.sub hgrad_L2
  have hg_int : Integrable g μ := hg_L2.integrable one_le_two
  have hgrad_int : Integrable grad μ := hgrad_L2.integrable one_le_two
  have hnoise_zero : μ[(fun ω ↦ g ω - grad ω) | ℱ (t - 1)] =ᵐ[μ] 0 := by
    have hsub := condExp_sub hg_int hgrad_int (ℱ (t - 1))
    have hgrad_ce : μ[grad | ℱ (t - 1)] = grad :=
      condExp_of_stronglyMeasurable hm_prev hgrad_sm hgrad_int
    filter_upwards [hsub, hg_unbiased] with ω hs hu
    change (μ[(fun ω' ↦ g ω' - grad ω') | ℱ (t - 1)]) ω = 0
    rw [show (fun ω' ↦ g ω' - grad ω') = g - grad from rfl, hs]
    simp only [Pi.sub_apply]
    rw [hu, hgrad_ce, sub_self]
  have h_l2 := ProbabilityTheory.condExp_norm_add_sq_ae_eq_of_condExp_zero
    (ℱ := ℱ) (k := t - 1) (Z := g) hgrad_sm hgrad_L2 hnoise_L2 hnoise_zero
    (ae_of_all _ fun ω ↦ by simp only [Pi.add_apply, add_sub_cancel])
  have hnoise_nonneg :
      (0 : Ω → ℝ) ≤ᵐ[μ] μ[(fun ω ↦ ‖g ω - grad ω‖ ^ 2) | ℱ (t - 1)] :=
    condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hgrad_sq_le_ce :
      (fun ω ↦ ‖grad ω‖ ^ 2) ≤ᵐ[μ] μ[(fun ω ↦ ‖g ω‖ ^ 2) | ℱ (t - 1)] := by
    filter_upwards [h_l2, hnoise_nonneg] with ω hl2 hn
    simp only [Pi.add_apply, Pi.zero_apply] at hl2 hn
    linarith
  let ψ₁ : Ω → ℝ := fun ω ↦ ‖g ω - grad ω‖ ^ 2 / (A ω + ‖g ω‖ ^ 2)
  let ψ₂ : Ω → ℝ := fun ω ↦ ‖g ω‖ ^ 2 / (A ω + ‖g ω‖ ^ 2)
  let ratio : Ω → ℝ := fun ω ↦ ‖grad ω‖ ^ 2 / A ω
  have hg_norm_sq : Measurable[ℱ t] (fun ω ↦ ‖g ω‖ ^ 2) :=
    (continuous_norm.measurable.comp hg_meas).pow_const 2
  have hdiff_norm_sq : Measurable[ℱ t] (fun ω ↦ ‖g ω - grad ω‖ ^ 2) :=
    (continuous_norm.measurable.comp (hg_meas.sub hgrad_cur)).pow_const 2
  have hden_cur : Measurable[ℱ t] (fun ω ↦ A ω + ‖g ω‖ ^ 2) := hA_cur.add hg_norm_sq
  have hψ₁_meas : Measurable[ℱ t] ψ₁ := hdiff_norm_sq.div hden_cur
  have hψ₂_meas : Measurable[ℱ t] ψ₂ := hg_norm_sq.div hden_cur
  have hratio_meas : Measurable[ℱ (t - 1)] ratio :=
    ((continuous_norm.measurable.comp hgrad_meas).pow_const 2).div hA_meas
  have hψ₁_int : Integrable ψ₁ μ := by
    refine (MemLp.of_bound (hψ₁_meas.mono hm_cur le_rfl).stronglyMeasurable.aestronglyMeasurable
      ((2 * gHat) ^ 2) ?_).integrable one_le_two
    filter_upwards [hg_bdd, hgrad_bdd, hA_ge] with ω hgω hgradω hAω
    have hden : 1 ≤ A ω + ‖g ω‖ ^ 2 := by linarith [sq_nonneg ‖g ω‖]
    have hnum : ‖g ω - grad ω‖ ≤ 2 * gHat :=
      (norm_sub_le _ _).trans (by linarith)
    have hnn : 0 ≤ ψ₁ ω := div_nonneg (sq_nonneg _) (by linarith)
    rw [Real.norm_of_nonneg hnn]
    exact (div_le_self (sq_nonneg _) hden).trans (pow_le_pow_left₀ (norm_nonneg _) hnum 2)
  have hψ₂_int : Integrable ψ₂ μ := by
    refine (MemLp.of_bound (hψ₂_meas.mono hm_cur le_rfl).stronglyMeasurable.aestronglyMeasurable
      1 ?_).integrable one_le_two
    filter_upwards [hA_ge] with ω hAω
    have hnn : 0 ≤ ψ₂ ω := div_nonneg (sq_nonneg _) (by linarith [sq_nonneg ‖g ω‖])
    rw [Real.norm_of_nonneg hnn]
    exact div_le_one_of_le₀ (by linarith) (by linarith [sq_nonneg ‖g ω‖])
  have hratio_int : Integrable ratio μ := by
    refine (MemLp.of_bound (hratio_meas.mono hm_prev le_rfl).stronglyMeasurable.aestronglyMeasurable
      (gHat ^ 2) ?_).integrable one_le_two
    filter_upwards [hgrad_bdd, hA_ge] with ω hgradω hAω
    have hnn : 0 ≤ ratio ω := div_nonneg (sq_nonneg _) (by linarith)
    rw [Real.norm_of_nonneg hnn]
    exact (div_le_self (sq_nonneg _) hAω).trans (pow_le_pow_left₀ (norm_nonneg _) hgradω 2)
  have hpt : ψ₁ ≤ᵐ[μ] fun ω ↦ 2 * ψ₂ ω + 2 * ratio ω := by
    filter_upwards [hA_ge] with ω hAω
    have hA_pos : 0 < A ω := by linarith
    have hden_pos : 0 < A ω + ‖g ω‖ ^ 2 := by linarith [sq_nonneg ‖g ω‖]
    have hsq := norm_sub_sq_le_two_norm_sq (g ω) (grad ω)
    have h1 : ψ₁ ω ≤ 2 * ψ₂ ω + 2 * (‖grad ω‖ ^ 2 / (A ω + ‖g ω‖ ^ 2)) := by
      simp only [ψ₁, ψ₂]
      rw [show 2 * (‖g ω‖ ^ 2 / (A ω + ‖g ω‖ ^ 2)) + 2 * (‖grad ω‖ ^ 2 / (A ω + ‖g ω‖ ^ 2)) =
          (2 * ‖g ω‖ ^ 2 + 2 * ‖grad ω‖ ^ 2) / (A ω + ‖g ω‖ ^ 2) by ring]
      exact div_le_div_of_nonneg_right hsq hden_pos.le
    have h2 : ‖grad ω‖ ^ 2 / (A ω + ‖g ω‖ ^ 2) ≤ ratio ω :=
      div_le_div_of_nonneg_left (sq_nonneg _) hA_pos (by linarith [sq_nonneg ‖g ω‖])
    linarith
  have hce1 : μ[ψ₁ | ℱ (t - 1)] ≤ᵐ[μ]
      (2 : ℝ) • μ[ψ₂ | ℱ (t - 1)] + (2 : ℝ) • μ[ratio | ℱ (t - 1)] := by
    have hpt' : ψ₁ ≤ᵐ[μ] (2 : ℝ) • ψ₂ + (2 : ℝ) • ratio := by
      filter_upwards [hpt] with ω hω
      simpa [smul_eq_mul] using hω
    have hmono := condExp_mono (m := ℱ (t - 1))
      hψ₁_int ((hψ₂_int.smul (2 : ℝ)).add (hratio_int.smul (2 : ℝ))) hpt'
    have hadd := condExp_add (hψ₂_int.smul (2 : ℝ)) (hratio_int.smul (2 : ℝ)) (ℱ (t - 1))
    have hs1 := condExp_smul (m₀ := mΩ) (μ := μ) (2 : ℝ) ψ₂ (ℱ (t - 1))
    have hs2 := condExp_smul (m₀ := mΩ) (μ := μ) (2 : ℝ) ratio (ℱ (t - 1))
    filter_upwards [hmono, hadd, hs1, hs2] with ω hm ha hs1ω hs2ω
    simp only [Pi.add_apply] at ha ⊢
    rw [← hs1ω, ← hs2ω, ← ha]
    exact hm
  have hratio_ce : μ[ratio | ℱ (t - 1)] = ratio :=
    condExp_of_stronglyMeasurable hm_prev hratio_meas.stronglyMeasurable hratio_int
  have hg_sq_int : Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ := hg_L2.integrable_norm_pow (by norm_num)
  have hinvA_sm : StronglyMeasurable[ℱ (t - 1)] (fun ω ↦ (A ω)⁻¹) :=
    hA_meas.inv.stronglyMeasurable
  have hinvA_bdd : ∀ᵐ ω ∂μ, ‖(A ω)⁻¹‖ ≤ 1 := by
    filter_upwards [hA_ge] with ω hAω
    have hpos : 0 ≤ (A ω)⁻¹ := inv_nonneg.mpr (by linarith)
    rw [Real.norm_of_nonneg hpos]
    exact inv_le_one_of_one_le₀ hAω
  have hpull := condExp_stronglyMeasurable_mul_of_bound hm_prev hinvA_sm hg_sq_int 1 hinvA_bdd
  have hpt_g : (fun ω ↦ (A ω)⁻¹ * ‖g ω‖ ^ 2) ≤ᵐ[μ]
      fun ω ↦ (1 + gHat ^ 2) * ψ₂ ω := by
    filter_upwards [hg_bdd, hA_ge] with ω hgω hAω
    have hA_pos : 0 < A ω := by linarith
    have hden_pos : 0 < A ω + ‖g ω‖ ^ 2 := by linarith [sq_nonneg ‖g ω‖]
    have hg_sq_le : ‖g ω‖ ^ 2 ≤ gHat ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgω 2
    have hfac : 1 + ‖g ω‖ ^ 2 / A ω ≤ 1 + gHat ^ 2 := by
      have := div_le_self (sq_nonneg ‖g ω‖) hAω
      linarith
    calc (A ω)⁻¹ * ‖g ω‖ ^ 2
        = (1 + ‖g ω‖ ^ 2 / A ω) * ψ₂ ω := by
          simp only [ψ₂]
          field_simp [hA_pos.ne', hden_pos.ne']
      _ ≤ (1 + gHat ^ 2) * ψ₂ ω :=
          mul_le_mul_of_nonneg_right hfac (div_nonneg (sq_nonneg _) hden_pos.le)
  have hce2 : μ[(fun ω ↦ (A ω)⁻¹ * ‖g ω‖ ^ 2) | ℱ (t - 1)] ≤ᵐ[μ]
      (1 + gHat ^ 2) • μ[ψ₂ | ℱ (t - 1)] := by
    have hmul_int : Integrable (fun ω ↦ (A ω)⁻¹ * ‖g ω‖ ^ 2) μ := by
      refine (MemLp.of_bound ((hA_meas.mono hm_prev le_rfl).inv.mul
        ((hg_meas.mono hm_cur le_rfl).norm.pow_const 2)).stronglyMeasurable.aestronglyMeasurable
        (gHat ^ 2) ?_).integrable one_le_two
      filter_upwards [hg_bdd, hA_ge] with ω hgω hAω
      have hnn : 0 ≤ (A ω)⁻¹ * ‖g ω‖ ^ 2 := by positivity
      simp only [Pi.mul_apply, Pi.inv_apply]
      rw [Real.norm_of_nonneg hnn]
      have h1 : (A ω)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hAω
      have h2 : ‖g ω‖ ^ 2 ≤ gHat ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgω 2
      nlinarith [sq_nonneg ‖g ω‖]
    have hpt_g' : (fun ω ↦ (A ω)⁻¹ * ‖g ω‖ ^ 2) ≤ᵐ[μ] (1 + gHat ^ 2) • ψ₂ := by
      filter_upwards [hpt_g] with ω hω
      simpa [smul_eq_mul] using hω
    have hm := condExp_mono (m := ℱ (t - 1)) hmul_int (hψ₂_int.smul (1 + gHat ^ 2)) hpt_g'
    have hs := condExp_smul (m₀ := mΩ) (μ := μ) (1 + gHat ^ 2) ψ₂ (ℱ (t - 1))
    filter_upwards [hm, hs] with ω hmω hsω
    exact hmω.trans_eq hsω
  filter_upwards [hce1, hgrad_sq_le_ce, hpull, hce2, hA_ge] with ω h1ω hgradω hpω h2ω hAω
  rw [hratio_ce] at h1ω
  have hratio_le : ratio ω ≤ (1 + gHat ^ 2) * μ[ψ₂ | ℱ (t - 1)] ω := by
    have hinv_nn : 0 ≤ (A ω)⁻¹ := inv_nonneg.mpr (by linarith)
    calc ratio ω = (A ω)⁻¹ * ‖grad ω‖ ^ 2 := by simp [ratio, div_eq_inv_mul]
      _ ≤ (A ω)⁻¹ * μ[(fun ω' ↦ ‖g ω'‖ ^ 2) | ℱ (t - 1)] ω :=
          mul_le_mul_of_nonneg_left hgradω hinv_nn
      _ = μ[(fun ω' ↦ (A ω')⁻¹ * ‖g ω'‖ ^ 2) | ℱ (t - 1)] ω := hpω.symm
      _ ≤ (1 + gHat ^ 2) * μ[ψ₂ | ℱ (t - 1)] ω := by simpa [smul_eq_mul] using h2ω
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1ω
  linarith

/-- **Lemma `lemma:self:normalized:noise` (predictable-multiplier expectation form)**:
for any nonnegative integrable `ℱ (t - 1)`-measurable `H`,
`E[H * ‖g - grad‖^2 / (A + ‖g‖^2)] ≤ (4 + 2 gHat^2) * E[H * ‖g‖^2 / (A + ‖g‖^2)]`. -/
theorem integral_mul_selfNormalizedNoise_le
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {t : ℕ} (ht : 1 ≤ t)
    {g grad : Ω → EuclideanSpace ℝ (Fin n)} {A H : Ω → ℝ} {gHat : ℝ} (hgHat : 0 ≤ gHat)
    (hg_meas : Measurable[ℱ t] g) (hgrad_meas : Measurable[ℱ (t - 1)] grad)
    (hA_meas : Measurable[ℱ (t - 1)] A) (hH_meas : Measurable[ℱ (t - 1)] H)
    (hg_unbiased : μ[g | ℱ (t - 1)] =ᵐ[μ] grad)
    (hg_bdd : ∀ᵐ ω ∂μ, ‖g ω‖ ≤ gHat)
    (hgrad_bdd : ∀ᵐ ω ∂μ, ‖grad ω‖ ≤ gHat)
    (hA_ge : ∀ᵐ ω ∂μ, 1 ≤ A ω)
    (hH_nn : ∀ᵐ ω ∂μ, 0 ≤ H ω) (hH_int : Integrable H μ) :
    ∫ ω, H ω * (‖g ω - grad ω‖ ^ 2 / (A ω + ‖g ω‖ ^ 2)) ∂μ ≤
      (4 + 2 * gHat ^ 2) * ∫ ω, H ω * (‖g ω‖ ^ 2 / (A ω + ‖g ω‖ ^ 2)) ∂μ := by
  have hm_prev : ℱ (t - 1) ≤ mΩ := ℱ.le (t - 1)
  have hm_cur : ℱ t ≤ mΩ := ℱ.le t
  have hgrad_cur : Measurable[ℱ t] grad := hgrad_meas.mono (ℱ.mono (Nat.sub_le t 1)) le_rfl
  have hA_cur : Measurable[ℱ t] A := hA_meas.mono (ℱ.mono (Nat.sub_le t 1)) le_rfl
  let ψ₁ : Ω → ℝ := fun ω ↦ ‖g ω - grad ω‖ ^ 2 / (A ω + ‖g ω‖ ^ 2)
  let ψ₂ : Ω → ℝ := fun ω ↦ ‖g ω‖ ^ 2 / (A ω + ‖g ω‖ ^ 2)
  have hg_norm_sq : Measurable[ℱ t] (fun ω ↦ ‖g ω‖ ^ 2) :=
    (continuous_norm.measurable.comp hg_meas).pow_const 2
  have hdiff_norm_sq : Measurable[ℱ t] (fun ω ↦ ‖g ω - grad ω‖ ^ 2) :=
    (continuous_norm.measurable.comp (hg_meas.sub hgrad_cur)).pow_const 2
  have hden_cur : Measurable[ℱ t] (fun ω ↦ A ω + ‖g ω‖ ^ 2) := hA_cur.add hg_norm_sq
  have hψ₁_cur : Measurable[ℱ t] ψ₁ := hdiff_norm_sq.div hden_cur
  have hψ₂_cur : Measurable[ℱ t] ψ₂ := hg_norm_sq.div hden_cur
  have hψ₁_meas : Measurable ψ₁ := hψ₁_cur.mono hm_cur le_rfl
  have hψ₂_meas : Measurable ψ₂ := hψ₂_cur.mono hm_cur le_rfl
  have hψ₁_bdd : ∀ᵐ ω ∂μ, ‖ψ₁ ω‖ ≤ (2 * gHat) ^ 2 := by
    filter_upwards [hg_bdd, hgrad_bdd, hA_ge] with ω hgω hgradω hAω
    have hden : 1 ≤ A ω + ‖g ω‖ ^ 2 := by linarith [sq_nonneg ‖g ω‖]
    have hnum : ‖g ω - grad ω‖ ≤ 2 * gHat := (norm_sub_le _ _).trans (by linarith)
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (by linarith))]
    exact (div_le_self (sq_nonneg _) hden).trans (pow_le_pow_left₀ (norm_nonneg _) hnum 2)
  have hψ₂_bdd : ∀ᵐ ω ∂μ, ‖ψ₂ ω‖ ≤ 1 := by
    filter_upwards [hA_ge] with ω hAω
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (by linarith [sq_nonneg ‖g ω‖]))]
    exact div_le_one_of_le₀ (by linarith) (by linarith [sq_nonneg ‖g ω‖])
  have hψ₁_int : Integrable ψ₁ μ :=
    (MemLp.of_bound hψ₁_meas.stronglyMeasurable.aestronglyMeasurable
      ((2 * gHat) ^ 2) hψ₁_bdd).integrable one_le_two
  have hψ₂_int : Integrable ψ₂ μ :=
    (MemLp.of_bound hψ₂_meas.stronglyMeasurable.aestronglyMeasurable
      1 hψ₂_bdd).integrable one_le_two
  have hHψ₁_int : Integrable (fun ω ↦ H ω * ψ₁ ω) μ :=
    (hH_int.bdd_mul hψ₁_meas.stronglyMeasurable.aestronglyMeasurable hψ₁_bdd).congr
      (ae_of_all _ fun ω ↦ mul_comm _ _)
  have hHψ₂_int : Integrable (fun ω ↦ H ω * ψ₂ ω) μ :=
    (hH_int.bdd_mul hψ₂_meas.stronglyMeasurable.aestronglyMeasurable hψ₂_bdd).congr
      (ae_of_all _ fun ω ↦ mul_comm _ _)
  have hpull1 := condExp_mul_of_stronglyMeasurable_left hH_meas.stronglyMeasurable hHψ₁_int hψ₁_int
  have hpull2 := condExp_mul_of_stronglyMeasurable_left hH_meas.stronglyMeasurable hHψ₂_int hψ₂_int
  have hcond := condExp_selfNormalizedNoise_ae_le ht hgHat hg_meas hgrad_meas hA_meas
    hg_unbiased hg_bdd hgrad_bdd hA_ge
  have hcomp :
      μ[(fun ω ↦ H ω * ψ₁ ω) | ℱ (t - 1)] ≤ᵐ[μ]
        (4 + 2 * gHat ^ 2) • μ[(fun ω ↦ H ω * ψ₂ ω) | ℱ (t - 1)] := by
    filter_upwards [hpull1, hpull2, hcond, hH_nn] with ω h1 h2 hc hHω
    have h1' : μ[(fun ω' ↦ H ω' * ψ₁ ω') | ℱ (t - 1)] ω = H ω * μ[ψ₁ | ℱ (t - 1)] ω := h1
    have h2' : μ[(fun ω' ↦ H ω' * ψ₂ ω') | ℱ (t - 1)] ω = H ω * μ[ψ₂ | ℱ (t - 1)] ω := h2
    change μ[(fun ω' ↦ H ω' * ψ₁ ω') | ℱ (t - 1)] ω ≤
      (4 + 2 * gHat ^ 2) * μ[(fun ω' ↦ H ω' * ψ₂ ω') | ℱ (t - 1)] ω
    rw [h1', h2']
    calc H ω * μ[ψ₁ | ℱ (t - 1)] ω
        ≤ H ω * ((4 + 2 * gHat ^ 2) * μ[ψ₂ | ℱ (t - 1)] ω) := mul_le_mul_of_nonneg_left hc hHω
      _ = (4 + 2 * gHat ^ 2) * (H ω * μ[ψ₂ | ℱ (t - 1)] ω) := by ring
  calc ∫ ω, H ω * ψ₁ ω ∂μ
      = ∫ ω, μ[(fun ω' ↦ H ω' * ψ₁ ω') | ℱ (t - 1)] ω ∂μ := (integral_condExp hm_prev).symm
    _ ≤ ∫ ω, ((4 + 2 * gHat ^ 2) * μ[(fun ω' ↦ H ω' * ψ₂ ω') | ℱ (t - 1)] ω) ∂μ :=
        integral_mono_ae integrable_condExp (integrable_condExp.const_mul _) hcomp
    _ = (4 + 2 * gHat ^ 2) * ∫ ω, μ[(fun ω' ↦ H ω' * ψ₂ ω') | ℱ (t - 1)] ω ∂μ :=
        integral_const_mul _ _
    _ = (4 + 2 * gHat ^ 2) * ∫ ω, H ω * ψ₂ ω ∂μ := by rw [integral_condExp hm_prev]

/-- OptEMA trajectory specialization of `lemma:self:normalized:noise` (conditional form). -/
theorem condExp_optEMA_selfNormalizedNoise_ae_le [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {D : Measure Ξ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hf : Optimization.IsLipschitzGrad L f)
    {stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f stochGrad D σ)
    (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) (θ ε τ : ℝ)
    {chooseAlpha : ℕ → ℝ → ℝ} {chooseBeta : ℕ → ℝ → ℝ} {chooseGamma : ℝ → ℝ → ℝ}
    (hα : ∀ k : ℕ, Measurable (chooseAlpha (k + 1)))
    (hβ : ∀ k : ℕ, Measurable (chooseBeta (k + 1)))
    (hγ : Measurable (Function.uncurry chooseGamma))
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAG stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma t)
      μ gHat)
    {t : ℕ} (ht : 1 ≤ t) :
    μ[(fun ω ↦ ‖optEMAG stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma t -
          gradient f (optEMAX stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
            chooseAlpha chooseBeta chooseGamma t)‖ ^ 2 /
        (1 + optEMAGradEnergy stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
          chooseAlpha chooseBeta chooseGamma t)) | ℱ (t - 1)] ≤ᵐ[μ]
      fun ω ↦ (4 + 2 * gHat ^ 2) *
        μ[(fun ω' ↦ ‖optEMAG stochGrad x₁ (fun j ↦ ξ j ω') θ ε τ
              chooseAlpha chooseBeta chooseGamma t‖ ^ 2 /
            (1 + optEMAGradEnergy stochGrad x₁ (fun j ↦ ξ j ω') θ ε τ
              chooseAlpha chooseBeta chooseGamma t)) | ℱ (t - 1)] ω := by
  rcases isStochGradOracle_iff.mp hσ with ⟨_, hsg, _, _, _⟩
  rcases isAdaptedIIDNoise_iff.mp hIID with ⟨hξ, _, _⟩
  rcases hasBoundedStochGrad_iff.mp hBG with ⟨hgHat_pos, hg_bdd⟩
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  have hG_eq : ∀ ω, 1 + optEMAGradEnergy stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
        chooseAlpha chooseBeta chooseGamma (k + 1) =
      (1 + optEMAGradEnergy stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
        chooseAlpha chooseBeta chooseGamma k) +
      ‖optEMAG stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1)‖ ^ 2 :=
    fun ω ↦ by rw [optEMAGradEnergy_succ]; ring
  simp_rw [hG_eq]
  have hx_meas := measurable_optEMAX_pred hsg x₁ hξ θ ε τ hα hβ hγ ht
  have hg_meas := (optEMA_measurable_all hsg x₁ hξ θ ε τ hα hβ hγ (k + 1)).2.2.2.1
  have hG_meas := (optEMA_measurable_all hsg x₁ hξ θ ε τ hα hβ hγ k).2.2.2.2.1
  have hgrad_meas : Measurable[ℱ (k + 1 - 1)] (fun ω ↦ gradient f (optEMAX stochGrad x₁
      (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1))) :=
    hf.continuous_gradient.measurable.comp hx_meas
  have hA_meas : Measurable[ℱ (k + 1 - 1)] (fun ω ↦ 1 + optEMAGradEnergy stochGrad x₁
      (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma k) := by
    rw [Nat.add_sub_cancel]
    exact measurable_const.add hG_meas
  have hg_unbiased := condExp_optEMAG_ae_eq_gradient hσ x₁ hIID θ ε τ hα hβ hγ hBG ht
  have hgrad_bdd := ae_norm_gradient_optEMAX_le hσ x₁ hIID θ ε τ hα hβ hγ hBG (k + 1)
  have hA_ge : ∀ᵐ ω ∂μ, 1 ≤ 1 + optEMAGradEnergy stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
      chooseAlpha chooseBeta chooseGamma k := by
    refine ae_of_all _ fun ω ↦ ?_
    have hG_nn := optEMAGradEnergy_nonneg stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
      chooseAlpha chooseBeta chooseGamma k
    linarith
  exact condExp_selfNormalizedNoise_ae_le ht hgHat_pos.le hg_meas hgrad_meas hA_meas
    hg_unbiased (hg_bdd (k + 1) ht) hgrad_bdd hA_ge

/-- OptEMA trajectory specialization of `lemma:self:normalized:noise` (predictable-multiplier
expectation form). -/
theorem integral_mul_optEMA_selfNormalizedNoise_le [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {D : Measure Ξ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hf : Optimization.IsLipschitzGrad L f)
    {stochGrad : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)} {σ gHat : ℝ}
    (hσ : IsStochGradOracle f stochGrad D σ)
    (x₁ : EuclideanSpace ℝ (Fin n)) {ξ : ℕ → Ω → Ξ}
    (hIID : IsAdaptedIIDNoise ξ ℱ μ D) (θ ε τ : ℝ)
    {chooseAlpha : ℕ → ℝ → ℝ} {chooseBeta : ℕ → ℝ → ℝ} {chooseGamma : ℝ → ℝ → ℝ}
    (hα : ∀ k : ℕ, Measurable (chooseAlpha (k + 1)))
    (hβ : ∀ k : ℕ, Measurable (chooseBeta (k + 1)))
    (hγ : Measurable (Function.uncurry chooseGamma))
    (hBG : HasBoundedStochGrad
      (fun t ω ↦ optEMAG stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma t)
      μ gHat)
    {t : ℕ} (ht : 1 ≤ t) {H : Ω → ℝ}
    (hH_meas : Measurable[ℱ (t - 1)] H) (hH_nn : ∀ᵐ ω ∂μ, 0 ≤ H ω) (hH_int : Integrable H μ) :
    ∫ ω, H ω * (‖optEMAG stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma t -
          gradient f (optEMAX stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
            chooseAlpha chooseBeta chooseGamma t)‖ ^ 2 /
        (1 + optEMAGradEnergy stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
          chooseAlpha chooseBeta chooseGamma t)) ∂μ ≤
      (4 + 2 * gHat ^ 2) * ∫ ω, H ω * (‖optEMAG stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
          chooseAlpha chooseBeta chooseGamma t‖ ^ 2 /
        (1 + optEMAGradEnergy stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
          chooseAlpha chooseBeta chooseGamma t)) ∂μ := by
  rcases isStochGradOracle_iff.mp hσ with ⟨_, hsg, _, _, _⟩
  rcases isAdaptedIIDNoise_iff.mp hIID with ⟨hξ, _, _⟩
  rcases hasBoundedStochGrad_iff.mp hBG with ⟨hgHat_pos, hg_bdd⟩
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  have hG_eq : ∀ ω, 1 + optEMAGradEnergy stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
        chooseAlpha chooseBeta chooseGamma (k + 1) =
      (1 + optEMAGradEnergy stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
        chooseAlpha chooseBeta chooseGamma k) +
      ‖optEMAG stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1)‖ ^ 2 :=
    fun ω ↦ by rw [optEMAGradEnergy_succ]; ring
  simp_rw [hG_eq]
  have hx_meas := measurable_optEMAX_pred hsg x₁ hξ θ ε τ hα hβ hγ ht
  have hg_meas := (optEMA_measurable_all hsg x₁ hξ θ ε τ hα hβ hγ (k + 1)).2.2.2.1
  have hG_meas := (optEMA_measurable_all hsg x₁ hξ θ ε τ hα hβ hγ k).2.2.2.2.1
  have hgrad_meas : Measurable[ℱ (k + 1 - 1)] (fun ω ↦ gradient f (optEMAX stochGrad x₁
      (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma (k + 1))) :=
    hf.continuous_gradient.measurable.comp hx_meas
  have hA_meas : Measurable[ℱ (k + 1 - 1)] (fun ω ↦ 1 + optEMAGradEnergy stochGrad x₁
      (fun j ↦ ξ j ω) θ ε τ chooseAlpha chooseBeta chooseGamma k) := by
    rw [Nat.add_sub_cancel]
    exact measurable_const.add hG_meas
  have hg_unbiased := condExp_optEMAG_ae_eq_gradient hσ x₁ hIID θ ε τ hα hβ hγ hBG ht
  have hgrad_bdd := ae_norm_gradient_optEMAX_le hσ x₁ hIID θ ε τ hα hβ hγ hBG (k + 1)
  have hA_ge : ∀ᵐ ω ∂μ, 1 ≤ 1 + optEMAGradEnergy stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
      chooseAlpha chooseBeta chooseGamma k := by
    refine ae_of_all _ fun ω ↦ ?_
    have hG_nn := optEMAGradEnergy_nonneg stochGrad x₁ (fun j ↦ ξ j ω) θ ε τ
      chooseAlpha chooseBeta chooseGamma k
    linarith
  exact integral_mul_selfNormalizedNoise_le ht hgHat_pos.le hg_meas hgrad_meas hA_meas hH_meas
    hg_unbiased (hg_bdd (k + 1) ht) hgrad_bdd hA_ge hH_nn hH_int

end SelfNormalizedNoise

end Papers.arxiv_2603_09923
