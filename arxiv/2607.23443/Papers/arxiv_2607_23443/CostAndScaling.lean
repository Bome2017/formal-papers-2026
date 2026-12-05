module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Sharif Curi Martínez, Rodrigo
   Ramele, "Renting the Cracking Machine with a Cost-and-Time Analysis of Exhaustive DES-56 Key
   Search in the Cloud", arXiv:2607.23443, https://arxiv.org/abs/2607.23443. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Empirical Statistics, OLS Linear Regression, and Cloud Cost-Time Scaling

This module formalizes the statistical analysis and cloud-economics scaling laws from Section 4
(`main.tex:323-462`) of Curi Martínez and Ramele (`arXiv:2607.23443`):

1. **General finite-sample statistics and ordinary least squares (OLS)**: exact OLS global
   optimality (`ols_minimizes_sumSqResiduals`) and coefficient-of-determination identity / bounds
   (`olsRSquared_mem_Icc`).
2. **Group A and Group B empirical statistics** (Table 1 and Figure 2, `main.tex:342-409`): exact
   mean `116.8 s`, sample SD `20.14 s`, cost mean `$0.408`, Group B OLS throughput
   `r ∈ (2.909M, 2.910M)` keys/s, and `R² ∈ (0.99938, 0.99939)`.
3. **Cloud cost model and elastic cost-time trade-off** (Eq. (2) and Figure 3,
   `main.tex:328-330, 411-462`): sequential-launch upper-bound savings, strict fleet-size
   invariance of total exhaustion cost, hyperbolic time-instance scaling, and verified numerical
   extrapolations (`≈ 21` years / `≈ 10.6` years for 37 instances, `≈ $2.3M` worst-case /
   `≈ $1.2M` expected-case cost, and `≈ 1.43 × 10^5` instances for a 1-day expected search).

## Main results

* `Papers.arxiv_2607_23443.ols_minimizes_sumSqResiduals`,
  `Papers.arxiv_2607_23443.olsRSquared_mem_Icc`: general OLS optimality and `R² ∈ [0, 1]`.
* `Papers.arxiv_2607_23443.groupA_mean_time`,
  `Papers.arxiv_2607_23443.groupA_sd_time_bounds`,
  `Papers.arxiv_2607_23443.groupB_ols_throughput_bounds`,
  `Papers.arxiv_2607_23443.groupB_ols_rSquared_bounds`: verification of Table 1 and Fig. 2
  statistics.
* `Papers.arxiv_2607_23443.worstCaseCost_indep_of_fleetSize`,
  `Papers.arxiv_2607_23443.expectedCost_indep_of_fleetSize`,
  `Papers.arxiv_2607_23443.doubling_fleet_halves_time`,
  `Papers.arxiv_2607_23443.instancesForTargetTime_hyperbolic`,
  `Papers.arxiv_2607_23443.sequentialLaunch_cost_upperBound`: elastic scaling theorems.
* `Papers.arxiv_2607_23443.fullExhaustion_cost_bounds`,
  `Papers.arxiv_2607_23443.oneDay_fleetSize_bounds`: verified numerical extrapolations.
-/

public section

namespace Papers.arxiv_2607_23443

noncomputable section

/-! ### General finite-sample statistics and OLS linear regression -/

/-- Sample mean `μ = (1 / n) ∑ x_i`. -/
def sampleMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, x i) / (n : ℝ)

/-- Sum of squared deviations `S_xx = ∑ (x_i - μ_x)^2`. -/
def sumSqDev {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i - sampleMean x) ^ 2

/-- Sum of cross deviations `S_xy = ∑ (x_i - μ_x)(y_i - μ_y)`. -/
def sumCrossDev {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i - sampleMean x) * (y i - sampleMean y)

/-- Unbiased sample variance `s^2 = S_xx / (n - 1)` (valid for `n ≥ 2`). -/
def sampleVariance {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  sumSqDev x / ((n : ℝ) - 1)

/-- Ordinary least squares (OLS) slope `a* = S_xy / S_xx`. -/
def olsSlope {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  sumCrossDev x y / sumSqDev x

/-- Ordinary least squares (OLS) intercept `b* = μ_y - a* μ_x`. -/
def olsIntercept {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  sampleMean y - olsSlope x y * sampleMean x

/-- Coefficient of determination `R^2 = S_xy^2 / (S_xx S_yy)`. -/
def olsRSquared {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  (sumCrossDev x y) ^ 2 / (sumSqDev x * sumSqDev y)

/-- Sum of squared residuals `SSR(a, b) = ∑ (y_i - (a x_i + b))^2`. -/
def sumSqResiduals {n : ℕ} (x y : Fin n → ℝ) (a b : ℝ) : ℝ :=
  ∑ i : Fin n, (y i - (a * x i + b)) ^ 2

theorem sumSqDev_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ sumSqDev x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sum_dev_eq_zero {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∑ i : Fin n, (x i - sampleMean x) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold sampleMean
  field_simp [hn']
  ring

/-- Exact residual decomposition identity for simple linear regression: any line `a x + b` has
sum of squared residuals exceeding the OLS minimum by a sum of two nonnegative squares. -/
theorem sumSqResiduals_decomp {n : ℕ} (hn : 0 < n) (x y : Fin n → ℝ)
    (hx : 0 < sumSqDev x) (a b : ℝ) :
    sumSqResiduals x y a b =
      sumSqResiduals x y (olsSlope x y) (olsIntercept x y) +
        sumSqDev x * (a - olsSlope x y) ^ 2 +
        (n : ℝ) * ((b - olsIntercept x y) + (a - olsSlope x y) * sampleMean x) ^ 2 := by
  set a0 := olsSlope x y
  set b0 := olsIntercept x y
  set mx := sampleMean x
  set my := sampleMean y
  set da := a - a0
  set db := (b - b0) + da * mx
  have hdx : ∑ i : Fin n, (x i - mx) = 0 := sum_dev_eq_zero hn x
  have hdy : ∑ i : Fin n, (y i - my) = 0 := sum_dev_eq_zero hn y
  have hne : sumSqDev x ≠ 0 := ne_of_gt hx
  have horth : ∑ i : Fin n, (y i - (a0 * x i + b0)) * (x i - mx) = 0 := by
    have hrew : ∀ i : Fin n, (y i - (a0 * x i + b0)) * (x i - mx) =
        (x i - mx) * (y i - my) - a0 * (x i - mx) ^ 2 := by
      intro i
      dsimp only [b0, my, mx]
      unfold olsIntercept
      ring
    simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change sumCrossDev x y - a0 * sumSqDev x = 0
    dsimp only [a0]
    unfold olsSlope
    field_simp [hne]
    ring
  have hres0 : ∑ i : Fin n, (y i - (a0 * x i + b0)) = 0 := by
    have hrew : ∀ i : Fin n, y i - (a0 * x i + b0) = (y i - my) - a0 * (x i - mx) := by
      intro i
      dsimp only [b0, my, mx]
      unfold olsIntercept
      ring
    simp_rw [hrew]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hdy, hdx]
    ring
  have hexpand : ∀ i : Fin n,
      (y i - (a * x i + b)) ^ 2 =
        (y i - (a0 * x i + b0)) ^ 2 + da ^ 2 * (x i - mx) ^ 2 + db ^ 2 -
          2 * da * ((y i - (a0 * x i + b0)) * (x i - mx)) -
          2 * db * (y i - (a0 * x i + b0)) +
          2 * da * db * (x i - mx) := by
    intro i
    dsimp only [da, db]
    ring
  unfold sumSqResiduals
  simp_rw [hexpand]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, horth, hres0, hdx,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change _ = _ + sumSqDev x * da ^ 2 + (n : ℝ) * db ^ 2
  unfold sumSqDev
  ring

/-- Global optimality of OLS: `(olsSlope x y, olsIntercept x y)` minimizes the sum of squared
residuals over all affine predictors `a x + b`. -/
theorem ols_minimizes_sumSqResiduals {n : ℕ} (hn : 0 < n) (x y : Fin n → ℝ)
    (hx : 0 < sumSqDev x) (a b : ℝ) :
    sumSqResiduals x y (olsSlope x y) (olsIntercept x y) ≤ sumSqResiduals x y a b := by
  rw [sumSqResiduals_decomp hn x y hx a b]
  have h1 : 0 ≤ sumSqDev x * (a - olsSlope x y) ^ 2 := mul_nonneg (le_of_lt hx) (sq_nonneg _)
  have h2 : 0 ≤ (n : ℝ) * ((b - olsIntercept x y) + (a - olsSlope x y) * sampleMean x) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
  linarith

/-- Explained-variance identity: `SSR(a*, b*) = S_yy * (1 - R^2)`. -/
theorem sumSqResiduals_ols_eq {n : ℕ} (x y : Fin n → ℝ)
    (hx : 0 < sumSqDev x) (hy : 0 < sumSqDev y) :
    sumSqResiduals x y (olsSlope x y) (olsIntercept x y) =
      sumSqDev y * (1 - olsRSquared x y) := by
  have hxne : sumSqDev x ≠ 0 := ne_of_gt hx
  have hyne : sumSqDev y ≠ 0 := ne_of_gt hy
  have hrew : ∀ i : Fin n,
      (y i - (olsSlope x y * x i + olsIntercept x y)) ^ 2 =
        (y i - sampleMean y) ^ 2 -
          2 * olsSlope x y * ((x i - sampleMean x) * (y i - sampleMean y)) +
          (olsSlope x y) ^ 2 * (x i - sampleMean x) ^ 2 := by
    intro i
    unfold olsIntercept
    ring
  unfold sumSqResiduals
  simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change sumSqDev y - 2 * olsSlope x y * sumCrossDev x y + (olsSlope x y) ^ 2 * sumSqDev x =
    sumSqDev y * (1 - olsRSquared x y)
  unfold olsSlope olsRSquared
  field_simp [hxne, hyne]
  ring

/-- The OLS coefficient of determination always satisfies `0 ≤ R^2 ≤ 1`. -/
theorem olsRSquared_mem_Icc {n : ℕ} (x y : Fin n → ℝ)
    (hx : 0 < sumSqDev x) (hy : 0 < sumSqDev y) :
    0 ≤ olsRSquared x y ∧ olsRSquared x y ≤ 1 := by
  constructor
  · unfold olsRSquared
    exact div_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt hx) (le_of_lt hy))
  · have hssr : 0 ≤ sumSqResiduals x y (olsSlope x y) (olsIntercept x y) :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [sumSqResiduals_ols_eq x y hx hy] at hssr
    nlinarith

/-! ### Cloud cost model and elastic cost-time scaling laws (`main.tex:328-330, 411-462`) -/

/-- Monetary cloud cost for `W` instances billed at `hourlyRate` ($/h) over `tSec` seconds
(`main.tex:328`). -/
def cloudCost (W hourlyRate tSec : ℝ) : ℝ :=
  W * (hourlyRate / 3600) * tSec

/-- Worst-case wall-clock time `K / (W * r)` to exhaust a keyspace of size `K` using `W` workers
each achieving throughput `r` keys/s (`main.tex:415`). -/
def worstCaseTime (K W r : ℝ) : ℝ :=
  K / (W * r)

/-- Expected wall-clock time `(K / 2) / (W * r)` for uniform random key recovery
(`main.tex:415-416`). -/
def expectedTime (K W r : ℝ) : ℝ :=
  (K / 2) / (W * r)

/-- Number of worker instances `W(T) = (K / 2) / (r * T)` needed to achieve expected-case
exhaustion in target wall-clock time `T` seconds (`main.tex:445-447`, Fig. `fig:scaling`). -/
def instancesForTargetTime (K r targetSec : ℝ) : ℝ :=
  (K / 2) / (r * targetSec)

/-- Cost-invariance theorem (Eq. (2), `main.tex:422-426`): total worst-case exhaustion cost is
strictly independent of fleet size `W ≠ 0`, depending only on keyspace size `K`, per-worker
throughput `r`, and hourly rate. -/
theorem worstCaseCost_indep_of_fleetSize (K W r hourlyRate : ℝ) (hW : W ≠ 0) (hr : r ≠ 0) :
    cloudCost W hourlyRate (worstCaseTime K W r) = (K / (r * 3600)) * hourlyRate := by
  unfold cloudCost worstCaseTime
  field_simp [hW, hr]

/-- Expected-case cost-invariance theorem (`main.tex:427, 458-459`): total expected-case exhaustion
cost is strictly independent of fleet size `W ≠ 0` and equals half the worst-case cost. -/
theorem expectedCost_indep_of_fleetSize (K W r hourlyRate : ℝ) (hW : W ≠ 0) (hr : r ≠ 0) :
    cloudCost W hourlyRate (expectedTime K W r) = (K / (2 * r * 3600)) * hourlyRate ∧
      cloudCost W hourlyRate (expectedTime K W r) =
        cloudCost W hourlyRate (worstCaseTime K W r) / 2 := by
  unfold cloudCost expectedTime worstCaseTime
  constructor <;> field_simp [hW, hr]

/-- Linear time-money trade-off (`main.tex:418-420`): doubling the number of cloud instances halves
both worst-case and expected wall-clock time while keeping total worst-case cost constant. -/
theorem doubling_fleet_halves_time (K W r hourlyRate : ℝ) (hW : W ≠ 0) (hr : r ≠ 0) :
    worstCaseTime K (2 * W) r = worstCaseTime K W r / 2 ∧
      expectedTime K (2 * W) r = expectedTime K W r / 2 ∧
      cloudCost (2 * W) hourlyRate (worstCaseTime K (2 * W) r) =
        cloudCost W hourlyRate (worstCaseTime K W r) := by
  have h2W : 2 * W ≠ 0 := mul_ne_zero (by norm_num) hW
  refine ⟨?_, ?_, ?_⟩
  · unfold worstCaseTime
    field_simp [hW, hr]
  · unfold expectedTime
    field_simp [hW, hr]
  · rw [worstCaseCost_indep_of_fleetSize K (2 * W) r hourlyRate h2W hr,
      worstCaseCost_indep_of_fleetSize K W r hourlyRate hW hr]

/-- Hyperbolic scaling law of Figure 3 (`main.tex:445-461`): `W(T) * T = (K / 2) / r`, deploying
`W(T)` instances hits target expected time `T`, and total expected cost remains constant along the
entire curve. -/
theorem instancesForTargetTime_hyperbolic (K r targetSec hourlyRate : ℝ)
    (hK : 0 < K) (hr : 0 < r) (hT : 0 < targetSec) :
    instancesForTargetTime K r targetSec * targetSec = (K / 2) / r ∧
      expectedTime K (instancesForTargetTime K r targetSec) r = targetSec ∧
      cloudCost (instancesForTargetTime K r targetSec) hourlyRate targetSec =
        (K / (2 * r * 3600)) * hourlyRate := by
  have hKne : K ≠ 0 := ne_of_gt hK
  have hrne : r ≠ 0 := ne_of_gt hr
  have hTne : targetSec ≠ 0 := ne_of_gt hT
  have hWne : instancesForTargetTime K r targetSec ≠ 0 := by
    unfold instancesForTargetTime
    positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold instancesForTargetTime
    field_simp [hrne, hTne]
  · unfold expectedTime instancesForTargetTime
    field_simp [hKne, hrne, hTne]
  · unfold cloudCost instancesForTargetTime
    field_simp [hrne, hTne]

/-- Sequential-launch upper-bound property (`main.tex:328-330`): if `W ≥ 2` instances are launched
evenly over a ramp window `[0, L]` (`t_i = (i / (W - 1)) * L`), their exact total runtime is
`W * (tTotal - L / 2)`, so `cloudCost W hourlyRate tTotal` strictly overestimates actual cost by
`cloudCost W hourlyRate (L / 2)`. -/
theorem sequentialLaunch_cost_upperBound (W : ℕ) (hW : 2 ≤ W) (hourlyRate tTotal L : ℝ)
    (hrate : 0 < hourlyRate) (hL : 0 < L) :
    (∑ i : Fin W, (hourlyRate / 3600) * (tTotal - (i.val : ℝ) / ((W : ℝ) - 1) * L)) =
        cloudCost (W : ℝ) hourlyRate (tTotal - L / 2) ∧
      cloudCost (W : ℝ) hourlyRate (tTotal - L / 2) <
        cloudCost (W : ℝ) hourlyRate tTotal := by
  have hW1 : ((W : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
    linarith
  have hsum_fin : ∑ i : Fin W, (i.val : ℝ) = (W : ℝ) * ((W : ℝ) - 1) / 2 := by
    have hnat : 2 * (∑ i : Fin W, i.val) = W * (W - 1) := by
      have h1 := Finset.sum_range_id_mul_two W
      have h2 : ∑ i : Fin W, i.val = ∑ i ∈ Finset.range W, i :=
        Fin.sum_univ_eq_sum_range (fun x => x) W
      rw [h2]
      linarith
    have hcast : (2 : ℝ) * (∑ i : Fin W, (i.val : ℝ)) = (W : ℝ) * ((W : ℝ) - 1) := by
      have h1W : 1 ≤ W := by omega
      have hsub : ((W - 1 : ℕ) : ℝ) = (W : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) h1W
      have := congrArg (fun n : ℕ => (n : ℝ)) hnat
      push_cast at this
      rw [hsub] at this
      exact this
    linarith
  have hsum_run :
      (∑ i : Fin W, (hourlyRate / 3600) * (tTotal - (i.val : ℝ) / ((W : ℝ) - 1) * L)) =
        cloudCost (W : ℝ) hourlyRate (tTotal - L / 2) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hdiv : ∑ i : Fin W, (i.val : ℝ) / ((W : ℝ) - 1) * L =
        (∑ i : Fin W, (i.val : ℝ)) * (L / ((W : ℝ) - 1)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hdiv, hsum_fin]
    unfold cloudCost
    field_simp [hW1]
  refine ⟨hsum_run, ?_⟩
  unfold cloudCost
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
  have hdiff : (W : ℝ) * (hourlyRate / 3600) * tTotal -
      (W : ℝ) * (hourlyRate / 3600) * (tTotal - L / 2) =
      (W : ℝ) * hourlyRate * L / 7200 := by ring
  have hpos : 0 < (W : ℝ) * hourlyRate * L / 7200 := by positivity
  linarith

/-! ### Verification of Table 1 Group A and Group B statistics (`main.tex:342-409`) -/

/-- Group A (trials 1--10, boot-dominated) measured wall-clock times in seconds
(Table 1, `main.tex:342-351`). -/
def groupATimes : Fin 10 → ℝ :=
  ![101, 105, 100, 106, 101, 106, 131, 127, 129, 162]

/-- Group A reported per-trial costs in USD (Table 1, `main.tex:342-351`). -/
def groupAReportedCosts : Fin 10 → ℝ :=
  ![0.35, 0.37, 0.35, 0.37, 0.35, 0.37, 0.46, 0.44, 0.45, 0.57]

/-- Group A exact unrounded costs computed from `37 * $0.34/h * t_total` (`main.tex:328`). -/
def groupAExactCosts : Fin 10 → ℝ :=
  fun i => cloudCost 37 0.34 (groupATimes i)

/-- Group A mean wall-clock time is exactly `116.8 s` (Table 1, `main.tex:352`). -/
theorem groupA_mean_time : sampleMean groupATimes = 116.8 := by
  simp only [sampleMean, Fin.sum_univ_succ, Fin.sum_univ_zero, groupATimes, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  norm_num

/-- Group A sample standard deviation of wall-clock time lies in `(20.1, 20.15)` s, matching
`116.8 ± 20.1 s` (Table 1, `main.tex:352`). -/
theorem groupA_sd_time_bounds :
    (20.1 : ℝ) < Real.sqrt (sampleVariance groupATimes) ∧
      Real.sqrt (sampleVariance groupATimes) < 20.15 := by
  have hvar : sampleVariance groupATimes = 6086 / 15 := by
    unfold sampleVariance sumSqDev
    rw [groupA_mean_time]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, groupATimes, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    norm_num
  rw [hvar]
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- Group A mean reported cost is exactly `$0.408` (Table 1, `main.tex:352`). -/
theorem groupA_mean_reportedCost : sampleMean groupAReportedCosts = 0.408 := by
  simp only [sampleMean, Fin.sum_univ_succ, Fin.sum_univ_zero, groupAReportedCosts,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num

/-- Group A exact unrounded cost sample mean and standard deviation verify `$0.408 ± 0.070`
(Table 1, `main.tex:352`). -/
theorem groupA_exactCost_stats_bounds :
    (0.408 : ℝ) < sampleMean groupAExactCosts ∧
      sampleMean groupAExactCosts < 0.4082 ∧
      (0.070 : ℝ) < Real.sqrt (sampleVariance groupAExactCosts) ∧
      Real.sqrt (sampleVariance groupAExactCosts) < 0.0705 := by
  have hmean : sampleMean groupAExactCosts = 37 * (0.34 / 3600) * 116.8 := by
    simp only [sampleMean, groupAExactCosts, cloudCost, Fin.sum_univ_succ, Fin.sum_univ_zero,
      groupATimes, Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
  have hvar : sampleVariance groupAExactCosts = (37 * (0.34 / 3600)) ^ 2 * (6086 / 15) := by
    unfold sampleVariance sumSqDev
    rw [hmean]
    simp only [groupAExactCosts, cloudCost, Fin.sum_univ_succ, Fin.sum_univ_zero, groupATimes,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmean]; norm_num
  · rw [hmean]; norm_num
  · rw [hvar, Real.lt_sqrt (by norm_num)]; norm_num
  · rw [hvar, Real.sqrt_lt' (by norm_num)]; norm_num

/-- Group B (trials 11--15, search-dominated) keyspace offsets (Table 1 & Fig. 2,
`main.tex:354-358, 398`). -/
def groupBOffsets : Fin 5 → ℝ :=
  ![1e9, 3e9, 5e9, 10e9, 15e9]

/-- Group B measured wall-clock times in seconds: `6m 35s = 395s`, `17m 06s = 1026s`,
`27m 35s = 1655s`, `56m 39s = 3399s`, `1h 26m 31s = 5191s` (`main.tex:354-358, 398`). -/
def groupBTimes : Fin 5 → ℝ :=
  ![395, 1026, 1655, 3399, 5191]

private theorem groupB_mean_offsets : sampleMean groupBOffsets = 6800000000 := by
  simp only [sampleMean, Fin.sum_univ_succ, Fin.sum_univ_zero, groupBOffsets,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num

private theorem groupB_mean_times : sampleMean groupBTimes = 2333.2 := by
  simp only [sampleMean, Fin.sum_univ_succ, Fin.sum_univ_zero, groupBTimes,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num

private theorem groupB_sumSqDev_offsets : sumSqDev groupBOffsets = 128800000000000000000 := by
  unfold sumSqDev
  rw [groupB_mean_offsets]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, groupBOffsets, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  norm_num

private theorem groupB_sumCrossDev : sumCrossDev groupBOffsets groupBTimes = 44274200000000 := by
  unfold sumCrossDev
  rw [groupB_mean_offsets, groupB_mean_times]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, groupBOffsets, groupBTimes,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num

private theorem groupB_sumSqDev_times : sumSqDev groupBTimes = 15228296.8 := by
  unfold sumSqDev
  rw [groupB_mean_times]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, groupBTimes, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  norm_num

/-- Group B OLS regression verifies per-worker throughput `r = 1 / slope ∈ (2.909M, 2.910M)` keys/s
(`2.91 M keys/s`, Section 4.2 and Fig. 2, `main.tex:375-377, 407`). -/
theorem groupB_ols_throughput_bounds :
    (2909000 : ℝ) < 1 / olsSlope groupBOffsets groupBTimes ∧
      1 / olsSlope groupBOffsets groupBTimes < 2910000 := by
  unfold olsSlope
  rw [groupB_sumCrossDev, groupB_sumSqDev_offsets]
  constructor <;> norm_num

/-- Group B OLS coefficient of determination satisfies `0.99938 < R^2 < 0.99939`, verifying
`R^2 = 0.9994` (Section 4.2 and Fig. 2, `main.tex:377, 407`). -/
theorem groupB_ols_rSquared_bounds :
    (99938 : ℝ) / 100000 < olsRSquared groupBOffsets groupBTimes ∧
      olsRSquared groupBOffsets groupBTimes < 99939 / 100000 := by
  unfold olsRSquared
  rw [groupB_sumCrossDev, groupB_sumSqDev_offsets, groupB_sumSqDev_times]
  constructor <;> norm_num

/-! ### Full DES-56 exhaustion extrapolations (`main.tex:69, 411-462`) -/

/-- Aggregate throughput of 37 instances at `2.91 M keys/s` per worker is `107.67 M keys/s`
(`≈ 108 M keys/s`, `main.tex:69, 377`). -/
theorem aws_aggregate_throughput : (37 : ℝ) * 2910000 = 107670000 := by
  norm_num

/-- The largest tested offset `1.5 × 10^10` covers `≈ 2.08 × 10⁻⁵%` (`≈ 2 × 10⁻⁵%`) of the `2^56`
effective keyspace (`main.tex:413`). -/
theorem maxOffset_keyspace_fraction :
    (208 : ℝ) / 10 ^ 9 < (15 * 10 ^ 9 : ℝ) / (2 ^ 56 : ℝ) ∧
      (15 * 10 ^ 9 : ℝ) / (2 ^ 56 : ℝ) < 209 / 10 ^ 9 := by
  constructor <;> norm_num

/-- At `108 M keys/s` aggregate throughput, full `2^56` exhaustion requires `≈ 6.67 × 10^8 s`
(`≈ 21.2` years worst case, `≈ 10.6` years expected case, `main.tex:414-416`). -/
theorem fullExhaustion_time_bounds :
    (667 : ℝ) * 10 ^ 6 < (2 ^ 56 : ℝ) / (108 * 10 ^ 6) ∧
      (2 ^ 56 : ℝ) / (108 * 10 ^ 6) < 668 * 10 ^ 6 ∧
      (21.1 : ℝ) < (2 ^ 56 : ℝ) / (108 * 10 ^ 6) / (365 * 86400) ∧
      (2 ^ 56 : ℝ) / (108 * 10 ^ 6) / (365 * 86400) < 21.2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Full DES-56 exhaustion cost bounds at `r = 2.91 M keys/s` and `$0.34/h` (Eq. (2),
`main.tex:422-427`): worst-case cost lies in `($2.338M, $2.339M)` (`≈ $2.3M`) and expected-case
cost lies in `($1.169M, $1.170M)` (`≈ $1.2M`). -/
theorem fullExhaustion_cost_bounds :
    (2338000 : ℝ) < cloudCost 37 0.34 (worstCaseTime (2 ^ 56) 37 2910000) ∧
      cloudCost 37 0.34 (worstCaseTime (2 ^ 56) 37 2910000) < 2339000 ∧
      (1169000 : ℝ) < cloudCost 37 0.34 (expectedTime (2 ^ 56) 37 2910000) ∧
      cloudCost 37 0.34 (expectedTime (2 ^ 56) 37 2910000) < 1170000 := by
  rw [worstCaseCost_indep_of_fleetSize _ 37 2910000 0.34 (by norm_num) (by norm_num),
    (expectedCost_indep_of_fleetSize _ 37 2910000 0.34 (by norm_num) (by norm_num)).1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Fleet size required for a one-day (`86400 s`) expected-case DES-56 exhaustion at `2.91 M keys/s`
per worker lies in `(1.43 × 10^5, 1.44 × 10^5)` instances (`≈ 1.43 × 10^5`, Fig. 3 and
`main.tex:428, 449, 460`). -/
theorem oneDay_fleetSize_bounds :
    (143000 : ℝ) < instancesForTargetTime (2 ^ 56) 2910000 86400 ∧
      instancesForTargetTime (2 ^ 56) 2910000 86400 < 144000 := by
  unfold instancesForTargetTime
  constructor <;> norm_num

/-- Joint non-vacuity witness instantiating the general OLS and elastic cloud-scaling theorems on
the paper's actual Group B measurements and AWS EC2 fleet parameters. -/
theorem costAndScaling_nonvacuity :
    0 < sumSqDev groupBOffsets ∧
      0 < sumSqDev groupBTimes ∧
      (∀ a b : ℝ,
        sumSqResiduals groupBOffsets groupBTimes
          (olsSlope groupBOffsets groupBTimes) (olsIntercept groupBOffsets groupBTimes) ≤
          sumSqResiduals groupBOffsets groupBTimes a b) ∧
      expectedTime (2 ^ 56) (instancesForTargetTime (2 ^ 56) 2910000 86400) 2910000 = 86400 := by
  have hx : 0 < sumSqDev groupBOffsets := by rw [groupB_sumSqDev_offsets]; norm_num
  have hy : 0 < sumSqDev groupBTimes := by rw [groupB_sumSqDev_times]; norm_num
  refine ⟨hx, hy, fun a b => ols_minimizes_sumSqResiduals (by omega) _ _ hx a b, ?_⟩
  exact (instancesForTargetTime_hyperbolic (2 ^ 56) 2910000 86400 0.34
    (by norm_num) (by norm_num) (by norm_num)).2.1

end

end Papers.arxiv_2607_23443
