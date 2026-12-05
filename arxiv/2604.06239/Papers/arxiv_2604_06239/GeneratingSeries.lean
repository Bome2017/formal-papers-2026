module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "The Domb Ap'ery-limit and a
   proof of the Ramanujan Machine conjecture Z2", arXiv:2604.06239,
   https://arxiv.org/abs/2604.06239. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.DeltaDomain
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2604_06239.Recurrence

import PaperLib.Analysis.ODE.ComplexLinear.Cauchy
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Domb and Companion Generating Series, Theta/Ordinary ODEs, and Holomorphic Extension

Formalization of the generating series, third-order differential equations, and analytic
continuation of Sections 1 and 3 of Alex Shvets's paper *"The Domb Apéry-limit and a proof of the
Ramanujan Machine conjecture Z2"* (`arXiv:2604.06239`):

1. **Generating functions on `ball 0 (1 / 16)`**: `dombGenSeries` ($\mathcal{A}(z)$) and
   `dombCompanionGenSeries` ($\mathcal{B}(z)$), their power-series convergence (`HasSum`),
   analyticity (`AnalyticOnNhd`), Taylor coefficients, and initial values at `z = 0`.
2. **Theta-operator ODEs**: `thetaDeriv` ($\theta = z\,\mathrm{d}/\mathrm{d}z$),
   `dombThetaOperator`, verification of `\eqref{eq:domb-theta-ode}`
   (`dombThetaOperator dombGenSeries z = 0`) and `\eqref{eq:B-theta-inhom}`
   (`dombThetaOperator dombCompanionGenSeries z = z`) on `ball 0 (1 / 16)`, and uniqueness of
   holomorphic solutions at `0`.
3. **Ordinary differential form and source erratum**: `dombOrdinaryOperator`, factorization
   `dombThetaOperator y z = z * dombOrdinaryOperator y z`, `\eqref{eq:A-ordinary}` for
   `dombGenSeries`, repaired equation `dombOrdinaryOperator dombCompanionGenSeries z = 1`, and a
   formal disproof of the printed right-hand side `z` at `domb_apery_lim.tex` line 285.
4. **Holomorphic continuation to $\Delta$-domains**: radial ODE continuation from `ball 0 (1 / 16)`
   onto `dombSlitDisc = rescaledDeltaDomain (1 / 16) 0 4`, yielding `dombGenSeriesExt` and
   `dombCompanionGenSeriesExt` solving the ODEs throughout `dombSlitDisc`.

## Main declarations

- `dombGenSeries`, `dombGenSeries_def`, `hasSum_dombGenSeries`, `analyticOnNhd_dombGenSeries`,
  `differentiableOn_dombGenSeries`, `dombGenSeries_zero`, `deriv_dombGenSeries_zero`,
  `iteratedDeriv_two_dombGenSeries_zero`.
- `dombCompanionGenSeries`, `dombCompanionGenSeries_def`, `hasSum_dombCompanionGenSeries`,
  `analyticOnNhd_dombCompanionGenSeries`, `differentiableOn_dombCompanionGenSeries`,
  `dombCompanionGenSeries_zero`, `deriv_dombCompanionGenSeries_zero`,
  `iteratedDeriv_two_dombCompanionGenSeries_zero`.
- `thetaDeriv`, `thetaDeriv_def`, `thetaDeriv_apply`, `dombThetaOperator`,
  `dombThetaOperator_def`, `dombThetaOperator_apply`, `dombThetaOperator_eq_factored`,
  `dombThetaOperator_dombGenSeries`, `dombThetaOperator_dombCompanionGenSeries`,
  `eventuallyEq_dombGenSeries_of_dombThetaOperator`,
  `eventuallyEq_dombCompanionGenSeries_of_dombThetaOperator`.
- `dombOrdinaryOperator`, `dombOrdinaryOperator_def`, `dombOrdinaryOperator_apply`,
  `dombThetaOperator_eq_mul_dombOrdinaryOperator`, `dombOrdinaryOperator_dombGenSeries`,
  `dombOrdinaryOperator_dombCompanionGenSeries`,
  `dombOrdinaryOperator_dombCompanionGenSeries_zero_ne`,
  `not_dombOrdinaryOperator_dombCompanionGenSeries_eq_id`.
- `dombSlitDisc`, `dombSlitDisc_def`, `mem_dombSlitDisc_iff`, `dombGenSeriesExt`,
  `dombCompanionGenSeriesExt`, `analyticOnNhd_dombGenSeriesExt_dombSlitDisc`,
  `differentiableOn_dombGenSeriesExt`, `analyticOnNhd_dombCompanionGenSeriesExt_dombSlitDisc`,
  `differentiableOn_dombCompanionGenSeriesExt`, `eqOn_dombGenSeriesExt_ball`,
  `eqOn_dombCompanionGenSeriesExt_ball`, `dombOrdinaryOperator_dombGenSeriesExt`,
  `dombOrdinaryOperator_dombCompanionGenSeriesExt`.

## Source correspondence

- `domb_apery_lim.tex`, lines 82–90 (`\eqref{eq:domb-theta-ode}`):
  `dombGenSeries`, `dombThetaOperator`, `dombThetaOperator_dombGenSeries`,
  `eventuallyEq_dombGenSeries_of_dombThetaOperator`.
- `domb_apery_lim.tex`, lines 269–285
  (`\eqref{eq:B-theta-inhom}`, `\eqref{eq:A-ordinary}`):
  `dombCompanionGenSeries`, `dombThetaOperator_dombCompanionGenSeries`, `dombOrdinaryOperator`,
  `dombThetaOperator_eq_mul_dombOrdinaryOperator`, `dombOrdinaryOperator_dombGenSeries`,
  `dombOrdinaryOperator_dombCompanionGenSeries`.

## Formalization Notes

- **`domb_apery_lim.tex`, line 285 (`arXiv:2604.06239`)**:
  After dividing `\eqref{eq:B-theta-inhom}` (`L_θ(ℬ) = z`) by `z` via
  `L_θ(y)(z) = z * L_ord(y)(z)`, the source states that $y = \mathcal{B}$ satisfies
  `\eqref{eq:A-ordinary}` with right-hand side `z`. In fact the right-hand side is `1`
  (`dombOrdinaryOperator_dombCompanionGenSeries`), as shown at `z = 0` where
  `dombOrdinaryOperator dombCompanionGenSeries 0 = 1 ≠ 0`
  (`dombOrdinaryOperator_dombCompanionGenSeries_zero_ne`,
  `not_dombOrdinaryOperator_dombCompanionGenSeries_eq_id`). Subsequent sections (line 354) use `1`.
-/

public section

namespace Papers.arxiv_2604_06239

open Filter Metric Set
open scoped Matrix Topology

/-! ### 1. Generating Functions and Convergence on `ball 0 (1 / 16)` -/

section GeneratingSeries

/-- Ordinary generating function $\mathcal{A}(z) = \sum_{n \ge 0} D_n z^n$ of the Domb
numbers. -/
@[expose] noncomputable def dombGenSeries (z : ℂ) : ℂ :=
  ∑' n : ℕ, (dombNumber n : ℂ) * z ^ n

/-- Definitional unfolding of `dombGenSeries`. -/
theorem dombGenSeries_def (z : ℂ) :
    dombGenSeries z = ∑' n : ℕ, (dombNumber n : ℂ) * z ^ n := rfl

/-- Ordinary generating function $\mathcal{B}(z) = \sum_{n \ge 0} B_n z^n$ of the companion
sequence. -/
@[expose] noncomputable def dombCompanionGenSeries (z : ℂ) : ℂ :=
  ∑' n : ℕ, (dombCompanion n : ℂ) * z ^ n

/-- Definitional unfolding of `dombCompanionGenSeries`. -/
theorem dombCompanionGenSeries_def (z : ℂ) :
    dombCompanionGenSeries z = ∑' n : ℕ, (dombCompanion n : ℂ) * z ^ n := rfl

private lemma hasFPowerSeriesOnBall_of_norm_le_sixteen_pow {c : ℕ → ℂ}
    (hc : ∀ n : ℕ, ‖c n‖ ≤ (16 : ℝ) ^ n) :
    HasFPowerSeriesOnBall (fun z : ℂ ↦ ∑' n : ℕ, c n * z ^ n)
      (FormalMultilinearSeries.ofScalars ℂ c) 0 (ENNReal.ofReal (1 / 16 : ℝ)) := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  refine ⟨ENNReal.le_of_forall_nnreal_lt fun r' hr' ↦ ?_, ENNReal.ofReal_pos.mpr (by norm_num),
    fun {w} hw ↦ ?_⟩
  · have hr'_lt : (r' : ℝ) < 1 / 16 := by
      rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hr'
    refine p.le_radius_of_bound 1 fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    have hmul : (16 : ℝ) * r' ≤ 1 := by linarith
    calc ‖c n‖ * (r' : ℝ) ^ n ≤ (16 : ℝ) ^ n * (r' : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right (hc n) (pow_nonneg r'.2 n)
      _ = ((16 : ℝ) * r') ^ n := by rw [← mul_pow]
      _ ≤ 1 ^ n := pow_le_pow_left₀ (by positivity) hmul n
      _ = 1 := one_pow n
  · have hw_lt : ‖w‖ < 1 / 16 := by
      rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
        ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hw
    have hq_lt : 16 * ‖w‖ < 1 := by linarith
    have hsumm : Summable fun n : ℕ ↦ c n * w ^ n := by
      refine Summable.of_norm_bounded (summable_geometric_of_lt_one (by positivity) hq_lt)
        fun n ↦ ?_
      calc ‖c n * w ^ n‖ = ‖c n‖ * ‖w‖ ^ n := by rw [norm_mul, norm_pow]
        _ ≤ (16 : ℝ) ^ n * ‖w‖ ^ n :=
            mul_le_mul_of_nonneg_right (hc n) (pow_nonneg (norm_nonneg w) n)
        _ = (16 * ‖w‖) ^ n := by rw [← mul_pow]
    simpa only [zero_add, p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
      mul_comm (c _)] using hsumm.hasSum

private lemma analyticOnNhd_of_norm_le_sixteen_pow {c : ℕ → ℂ}
    (hc : ∀ n : ℕ, ‖c n‖ ≤ (16 : ℝ) ^ n) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ∑' n : ℕ, c n * z ^ n) (Metric.ball 0 (1 / 16)) := by
  simpa only [Metric.eball_ofReal] using
    (hasFPowerSeriesOnBall_of_norm_le_sixteen_pow hc).analyticOnNhd

private lemma iteratedDeriv_of_norm_le_sixteen_pow {c : ℕ → ℂ}
    (hc : ∀ n : ℕ, ‖c n‖ ≤ (16 : ℝ) ^ n) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ ∑' k : ℕ, c k * z ^ k) 0 = (n.factorial : ℂ) * c n := by
  have hfac := (hasFPowerSeriesOnBall_of_norm_le_sixteen_pow hc).factorial_smul 1 n
  rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    ← iteratedDeriv_eq_iteratedFDeriv] at hfac
  simpa [nsmul_eq_mul] using hfac.symm

private lemma dombNumber_norm_le_sixteen_pow (n : ℕ) :
    ‖(dombNumber n : ℂ)‖ ≤ (16 : ℝ) ^ n := by
  rw [Complex.norm_natCast]; exact_mod_cast dombNumber_le_pow_sixteen n

private lemma dombCompanion_norm_le_sixteen_pow (n : ℕ) :
    ‖(dombCompanion n : ℂ)‖ ≤ (16 : ℝ) ^ n := by
  change ‖((dombCompanion n : ℝ) : ℂ)‖ ≤ (16 : ℝ) ^ n
  rw [Complex.norm_real, Real.norm_of_nonneg (by exact_mod_cast dombCompanion_nonneg n)]
  exact dombCompanion_le_pow_sixteen_real n

/-- The Domb generating series converges to `dombGenSeries z` on `Metric.ball 0 (1 / 16)`. -/
theorem hasSum_dombGenSeries {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (1 / 16)) :
    HasSum (fun n : ℕ ↦ (dombNumber n : ℂ) * z ^ n) (dombGenSeries z) := by
  have heball : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal (1 / 16 : ℝ)) := by
    simpa only [Metric.eball_ofReal] using hz
  simpa [dombGenSeries_def, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    mul_comm] using (hasFPowerSeriesOnBall_of_norm_le_sixteen_pow
      dombNumber_norm_le_sixteen_pow).hasSum heball

/-- `dombGenSeries` is complex-analytic on `Metric.ball 0 (1 / 16)`. -/
theorem analyticOnNhd_dombGenSeries :
    AnalyticOnNhd ℂ dombGenSeries (Metric.ball (0 : ℂ) (1 / 16)) :=
  analyticOnNhd_of_norm_le_sixteen_pow dombNumber_norm_le_sixteen_pow

/-- `dombGenSeries` is complex-differentiable on `Metric.ball 0 (1 / 16)`. -/
theorem differentiableOn_dombGenSeries :
    DifferentiableOn ℂ dombGenSeries (Metric.ball (0 : ℂ) (1 / 16)) :=
  analyticOnNhd_dombGenSeries.differentiableOn

/-- `n`-th derivative of `dombGenSeries` at `0`: $\mathcal{A}^{(n)}(0) = n!\, D_n$. -/
theorem iteratedDeriv_dombGenSeries_zero (n : ℕ) :
    iteratedDeriv n dombGenSeries 0 = (n.factorial : ℂ) * (dombNumber n : ℂ) :=
  iteratedDeriv_of_norm_le_sixteen_pow dombNumber_norm_le_sixteen_pow n

/-- Normalized `n`-th Taylor coefficient of `dombGenSeries` at `0` equals `D_n`. -/
@[simp, grind =]
theorem iteratedDeriv_dombGenSeries_zero_div_factorial (n : ℕ) :
    iteratedDeriv n dombGenSeries 0 / (n.factorial : ℂ) = (dombNumber n : ℂ) := by
  rw [iteratedDeriv_dombGenSeries_zero]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

/-- Value at zero: $\mathcal{A}(0) = 1$. -/
@[simp, grind =]
theorem dombGenSeries_zero : dombGenSeries 0 = 1 := by
  simpa using iteratedDeriv_dombGenSeries_zero 0

/-- First derivative at zero: $\mathcal{A}'(0) = 4$. -/
@[simp, grind =]
theorem deriv_dombGenSeries_zero : deriv dombGenSeries 0 = 4 := by
  simpa [iteratedDeriv_one] using iteratedDeriv_dombGenSeries_zero 1

/-- Second iterated derivative at zero: $\mathcal{A}''(0) = 56$. -/
@[simp, grind =]
theorem iteratedDeriv_two_dombGenSeries_zero : iteratedDeriv 2 dombGenSeries 0 = 56 := by
  have h := iteratedDeriv_dombGenSeries_zero 2; rw [dombNumber_two] at h; norm_num at h; exact h

/-- Second derivative at zero: `deriv (deriv dombGenSeries) 0 = 56`. -/
@[simp, grind =]
theorem deriv_deriv_dombGenSeries_zero : deriv (deriv dombGenSeries) 0 = 56 := by
  have h := iteratedDeriv_two_dombGenSeries_zero; rwa [iteratedDeriv_succ, iteratedDeriv_one] at h

/-- The companion generating series converges to `dombCompanionGenSeries z` on
`Metric.ball 0 (1 / 16)`. -/
theorem hasSum_dombCompanionGenSeries {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (1 / 16)) :
    HasSum (fun n : ℕ ↦ (dombCompanion n : ℂ) * z ^ n) (dombCompanionGenSeries z) := by
  have heball : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal (1 / 16 : ℝ)) := by
    simpa only [Metric.eball_ofReal] using hz
  simpa [dombCompanionGenSeries_def, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    mul_comm] using (hasFPowerSeriesOnBall_of_norm_le_sixteen_pow
      dombCompanion_norm_le_sixteen_pow).hasSum heball

/-- `dombCompanionGenSeries` is complex-analytic on `Metric.ball 0 (1 / 16)`. -/
theorem analyticOnNhd_dombCompanionGenSeries :
    AnalyticOnNhd ℂ dombCompanionGenSeries (Metric.ball (0 : ℂ) (1 / 16)) :=
  analyticOnNhd_of_norm_le_sixteen_pow dombCompanion_norm_le_sixteen_pow

/-- `dombCompanionGenSeries` is complex-differentiable on `Metric.ball 0 (1 / 16)`. -/
theorem differentiableOn_dombCompanionGenSeries :
    DifferentiableOn ℂ dombCompanionGenSeries (Metric.ball (0 : ℂ) (1 / 16)) :=
  analyticOnNhd_dombCompanionGenSeries.differentiableOn

/-- `n`-th derivative of `dombCompanionGenSeries` at `0`: $\mathcal{B}^{(n)}(0) = n!\, B_n$. -/
theorem iteratedDeriv_dombCompanionGenSeries_zero (n : ℕ) :
    iteratedDeriv n dombCompanionGenSeries 0 = (n.factorial : ℂ) * (dombCompanion n : ℂ) :=
  iteratedDeriv_of_norm_le_sixteen_pow dombCompanion_norm_le_sixteen_pow n

/-- Normalized `n`-th Taylor coefficient of `dombCompanionGenSeries` at `0` equals `B_n`. -/
@[simp, grind =]
theorem iteratedDeriv_dombCompanionGenSeries_zero_div_factorial (n : ℕ) :
    iteratedDeriv n dombCompanionGenSeries 0 / (n.factorial : ℂ) = (dombCompanion n : ℂ) := by
  rw [iteratedDeriv_dombCompanionGenSeries_zero]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

/-- Value at zero: $\mathcal{B}(0) = 0$. -/
@[simp, grind =]
theorem dombCompanionGenSeries_zero : dombCompanionGenSeries 0 = 0 := by
  simpa using iteratedDeriv_dombCompanionGenSeries_zero 0

/-- First derivative at zero: $\mathcal{B}'(0) = 1$. -/
@[simp, grind =]
theorem deriv_dombCompanionGenSeries_zero : deriv dombCompanionGenSeries 0 = 1 := by
  simpa [iteratedDeriv_one] using iteratedDeriv_dombCompanionGenSeries_zero 1

/-- Second iterated derivative at zero: $\mathcal{B}''(0) = 18$. -/
@[simp, grind =]
theorem iteratedDeriv_two_dombCompanionGenSeries_zero :
    iteratedDeriv 2 dombCompanionGenSeries 0 = 18 := by
  have h := iteratedDeriv_dombCompanionGenSeries_zero 2
  rw [dombCompanion_two] at h; norm_num at h; exact h

/-- Second derivative at zero: `deriv (deriv dombCompanionGenSeries) 0 = 18`. -/
@[simp, grind =]
theorem deriv_deriv_dombCompanionGenSeries_zero :
    deriv (deriv dombCompanionGenSeries) 0 = 18 := by
  have h := iteratedDeriv_two_dombCompanionGenSeries_zero
  rwa [iteratedDeriv_succ, iteratedDeriv_one] at h

end GeneratingSeries

/-! ### 2. Theta Differential Operator and Power-Series ODEs -/

section ThetaOperator

/-- The complex Euler differential operator $(\theta f)(z) = z f'(z)$. -/
@[expose] noncomputable def thetaDeriv (f : ℂ → ℂ) (z : ℂ) : ℂ := z * deriv f z

/-- Definitional unfolding of `thetaDeriv`. -/
theorem thetaDeriv_def (f : ℂ → ℂ) (z : ℂ) : thetaDeriv f z = z * deriv f z := rfl

/-- Evaluation formula for `thetaDeriv`. -/
@[simp, grind =]
theorem thetaDeriv_apply (f : ℂ → ℂ) (z : ℂ) : thetaDeriv f z = z * deriv f z := rfl

/-- Evaluation of `thetaDeriv` at `0` vanishes. -/
theorem thetaDeriv_at_zero (f : ℂ → ℂ) : thetaDeriv f 0 = 0 := by simp

/-- The third-order Domb $\theta$-operator:
$L_\theta(y)(z) = \theta^3 y(z) - 2 z (2\theta + 1)(5\theta^2 + 5\theta + 2) y(z) +
  64 z^2 (\theta + 1)^3 y(z)$, with factors $10\theta^3 + 15\theta^2 + 9\theta + 2$ and
$\theta^3 + 3\theta^2 + 3\theta + 1$. -/
@[expose] noncomputable def dombThetaOperator (y : ℂ → ℂ) (z : ℂ) : ℂ :=
  thetaDeriv^[3] y z - 2 * z * (10 * thetaDeriv^[3] y z + 15 * thetaDeriv^[2] y z +
    9 * thetaDeriv y z + 2 * y z) + 64 * z ^ 2 * (thetaDeriv^[3] y z +
    3 * thetaDeriv^[2] y z + 3 * thetaDeriv y z + y z)

/-- Definitional unfolding of `dombThetaOperator`. -/
theorem dombThetaOperator_def (y : ℂ → ℂ) (z : ℂ) : dombThetaOperator y z =
    thetaDeriv^[3] y z - 2 * z * (10 * thetaDeriv^[3] y z + 15 * thetaDeriv^[2] y z +
      9 * thetaDeriv y z + 2 * y z) + 64 * z ^ 2 * (thetaDeriv^[3] y z +
      3 * thetaDeriv^[2] y z + 3 * thetaDeriv y z + y z) := rfl

/-- Evaluation formula for `dombThetaOperator`. -/
@[simp, grind =]
theorem dombThetaOperator_apply (y : ℂ → ℂ) (z : ℂ) : dombThetaOperator y z =
    thetaDeriv^[3] y z - 2 * z * (10 * thetaDeriv^[3] y z + 15 * thetaDeriv^[2] y z +
      9 * thetaDeriv y z + 2 * y z) + 64 * z ^ 2 * (thetaDeriv^[3] y z +
      3 * thetaDeriv^[2] y z + 3 * thetaDeriv y z + y z) := rfl

private lemma analyticAt_thetaDeriv {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (thetaDeriv f) z := analyticAt_id.mul hf.deriv

private lemma analyticAt_thetaDeriv_iterate {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    ∀ k : ℕ, AnalyticAt ℂ (thetaDeriv^[k] f) z
  | 0 => hf
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact analyticAt_thetaDeriv (analyticAt_thetaDeriv_iterate hf k)

private lemma analyticAt_dombThetaOperator {y : ℂ → ℂ} {z : ℂ} (hy : AnalyticAt ℂ y z) :
    AnalyticAt ℂ (dombThetaOperator y) z := by
  have h1 := analyticAt_thetaDeriv hy
  have h2 := analyticAt_thetaDeriv_iterate hy 2
  have h3 := analyticAt_thetaDeriv_iterate hy 3
  change AnalyticAt ℂ (fun w ↦ thetaDeriv^[3] y w - 2 * w * (10 * thetaDeriv^[3] y w +
    15 * thetaDeriv^[2] y w + 9 * thetaDeriv y w + 2 * y w) + 64 * w ^ 2 *
    (thetaDeriv^[3] y w + 3 * thetaDeriv^[2] y w + 3 * thetaDeriv y w + y w)) z
  exact (h3.sub ((analyticAt_const.mul analyticAt_id).mul ((((analyticAt_const.mul h3).add
    (analyticAt_const.mul h2)).add (analyticAt_const.mul h1)).add (analyticAt_const.mul hy)))).add
    ((analyticAt_const.mul (analyticAt_id.pow 2)).mul
      (((h3.add (analyticAt_const.mul h2)).add (analyticAt_const.mul h1)).add hy))

private lemma analyticOnNhd_dombThetaOperator {y : ℂ → ℂ} {U : Set ℂ}
    (hy : AnalyticOnNhd ℂ y U) : AnalyticOnNhd ℂ (dombThetaOperator y) U :=
  fun z hz ↦ analyticAt_dombThetaOperator (hy z hz)

private lemma thetaDeriv_add_at {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    thetaDeriv (fun w ↦ f w + g w) z = thetaDeriv f z + thetaDeriv g z := by
  simp only [thetaDeriv_def, deriv_fun_add hf.differentiableAt hg.differentiableAt]; ring

private lemma thetaDeriv_const_mul_at {c : ℂ} {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    thetaDeriv (fun w ↦ c * f w) z = c * thetaDeriv f z := by
  simp only [thetaDeriv_def, deriv_const_mul _ hf.differentiableAt]; ring

/-- Factored composition form of `dombThetaOperator` for analytic functions:
$L_\theta(y)(z) = \theta^3 y(z) - 2 z (2\theta + 1)(5\theta^2 + 5\theta + 2) y(z) +
  64 z^2 (\theta + 1)^3 y(z)$. -/
theorem dombThetaOperator_eq_factored {y : ℂ → ℂ} {z : ℂ} (hy : AnalyticAt ℂ y z) :
    let P : (ℂ → ℂ) → (ℂ → ℂ) := fun f w ↦ 5 * thetaDeriv^[2] f w + 5 * thetaDeriv f w + 2 * f w
    let Q : (ℂ → ℂ) → (ℂ → ℂ) := fun f w ↦ 2 * thetaDeriv f w + f w
    let R : (ℂ → ℂ) → (ℂ → ℂ) := fun f w ↦ thetaDeriv f w + f w
    dombThetaOperator y z =
      thetaDeriv^[3] y z - 2 * z * Q (P y) z + 64 * z ^ 2 * R^[3] y z := by
  intro P Q R
  have h1 := analyticAt_thetaDeriv hy
  have h2 := analyticAt_thetaDeriv_iterate hy 2
  have hPy : thetaDeriv (P y) z =
      5 * thetaDeriv^[3] y z + 5 * thetaDeriv^[2] y z + 2 * thetaDeriv y z := by
    change thetaDeriv (fun w ↦ (5 * thetaDeriv^[2] y w + 5 * thetaDeriv y w) + 2 * y w) z = _
    rw [thetaDeriv_add_at (f := fun w ↦ 5 * thetaDeriv^[2] y w + 5 * thetaDeriv y w)
        (g := fun w ↦ 2 * y w) ((analyticAt_const.mul h2).add (analyticAt_const.mul h1))
        (analyticAt_const.mul hy),
      thetaDeriv_add_at (f := fun w ↦ 5 * thetaDeriv^[2] y w) (g := fun w ↦ 5 * thetaDeriv y w)
        (analyticAt_const.mul h2) (analyticAt_const.mul h1),
      thetaDeriv_const_mul_at (c := 5) h2, thetaDeriv_const_mul_at (c := 5) h1,
      thetaDeriv_const_mul_at (c := 2) hy]; rfl
  have hQPy : Q (P y) z =
      10 * thetaDeriv^[3] y z + 15 * thetaDeriv^[2] y z + 9 * thetaDeriv y z + 2 * y z := by
    dsimp only [Q]; rw [hPy]; dsimp only [P]; ring
  have hR2y_eq : ∀ {w}, AnalyticAt ℂ y w → R (R y) w =
      thetaDeriv^[2] y w + 2 * thetaDeriv y w + y w := fun {w} hw ↦ by
    dsimp only [R]; rw [thetaDeriv_add_at (analyticAt_thetaDeriv hw) hw]
    change (thetaDeriv^[2] y w) + thetaDeriv y w + (thetaDeriv y w + y w) = _; ring
  have hR3y : R^[3] y z =
      thetaDeriv^[3] y z + 3 * thetaDeriv^[2] y z + 3 * thetaDeriv y z + y z := by
    change thetaDeriv (R (R y)) z + R (R y) z = _
    have hev : R (R y) =ᶠ[𝓝 z] fun w ↦ thetaDeriv^[2] y w + 2 * thetaDeriv y w + y w := by
      filter_upwards [hy.eventually_analyticAt] with w hw; exact hR2y_eq hw
    have hderiv_eq : thetaDeriv (R (R y)) z =
        thetaDeriv^[3] y z + 2 * thetaDeriv^[2] y z + thetaDeriv y z := by
      rw [thetaDeriv_def, hev.deriv_eq]
      change thetaDeriv (fun w ↦ (thetaDeriv^[2] y w + 2 * thetaDeriv y w) + y w) z = _
      rw [thetaDeriv_add_at (f := fun w ↦ thetaDeriv^[2] y w + 2 * thetaDeriv y w) (g := y)
          (h2.add (analyticAt_const.mul h1)) hy,
        thetaDeriv_add_at (f := thetaDeriv^[2] y) (g := fun w ↦ 2 * thetaDeriv y w) h2
          (analyticAt_const.mul h1),
        thetaDeriv_const_mul_at (c := 2) h1]; rfl
    rw [hderiv_eq, hR2y_eq hy]; ring
  rw [dombThetaOperator_def, hQPy, hR3y]

private lemma iteratedDeriv_id_mul_zero_succ {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (k : ℕ) :
    iteratedDeriv (k + 1) (fun z : ℂ ↦ z * h z) 0 =
      ((k + 1 : ℕ) : ℂ) * iteratedDeriv k h 0 := by
  have hfac := PaperLib.ODE.iteratedDeriv_pow_sub_mul_at_center hh
    (Filter.Eventually.of_forall fun z : ℂ ↦ by simp : (fun z : ℂ ↦ z * h z) =ᶠ[𝓝 0]
      fun z ↦ (z - 0) ^ 1 * h z) k
  rw [show 1 + k = k + 1 by omega] at hfac
  simpa [Nat.descFactorial_succ, Nat.descFactorial_zero] using hfac

private lemma iteratedDeriv_sq_mul_zero_one {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) :
    iteratedDeriv 1 (fun z : ℂ ↦ z ^ 2 * h z) 0 = 0 := by
  have hd : HasDerivAt (fun z : ℂ ↦ z ^ 2 * h z) 0 0 := by
    simpa using (hasDerivAt_pow 2 0).fun_mul hh.differentiableAt.hasDerivAt
  simpa [iteratedDeriv_one] using hd.deriv

private lemma iteratedDeriv_sq_mul_zero_add_two {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (k : ℕ) :
    iteratedDeriv (k + 2) (fun z : ℂ ↦ z ^ 2 * h z) 0 =
      ((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * iteratedDeriv k h 0 := by
  have hfac := PaperLib.ODE.iteratedDeriv_pow_sub_mul_at_center hh
    (Filter.Eventually.of_forall fun z : ℂ ↦ by simp : (fun z : ℂ ↦ z ^ 2 * h z) =ᶠ[𝓝 0]
      fun z ↦ (z - 0) ^ 2 * h z) k
  have hdesc : (k + 2).descFactorial 2 = (k + 2) * (k + 1) := by
    rw [Nat.descFactorial_succ, show k + 2 - 1 = k + 1 by omega, Nat.descFactorial_one]; ring
  rw [show 2 + k = k + 2 by omega, hdesc] at hfac; push_cast at hfac ⊢; rw [hfac]

private lemma iteratedDeriv_thetaDeriv_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    iteratedDeriv n (thetaDeriv f) 0 = (n : ℂ) * iteratedDeriv n f 0 := by
  change iteratedDeriv n (fun z : ℂ ↦ z * deriv f z) 0 = _
  cases n with
  | zero => simp
  | succ k => rw [iteratedDeriv_id_mul_zero_succ hf.deriv k, iteratedDeriv_succ']

private lemma iteratedDeriv_thetaDeriv_iterate_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (k n : ℕ) : iteratedDeriv n (thetaDeriv^[k] f) 0 = (n : ℂ) ^ k * iteratedDeriv n f 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      iteratedDeriv_thetaDeriv_zero (analyticAt_thetaDeriv_iterate hf k) n, ih]; ring

private lemma iteratedDeriv_dombThetaOperator_zero_zero {y : ℂ → ℂ} (_hy : AnalyticAt ℂ y 0) :
    iteratedDeriv 0 (dombThetaOperator y) 0 = 0 := by
  simp

private noncomputable def dombThetaH1 (y : ℂ → ℂ) (z : ℂ) : ℂ :=
  2 * (10 * thetaDeriv^[3] y z + 15 * thetaDeriv^[2] y z + 9 * thetaDeriv y z + 2 * y z)

private noncomputable def dombThetaH2 (y : ℂ → ℂ) (z : ℂ) : ℂ :=
  64 * (thetaDeriv^[3] y z + 3 * thetaDeriv^[2] y z + 3 * thetaDeriv y z + y z)

private lemma analyticAt_dombThetaH1 {y : ℂ → ℂ} (hy : AnalyticAt ℂ y 0) :
    AnalyticAt ℂ (dombThetaH1 y) 0 :=
  analyticAt_const.mul ((((analyticAt_const.mul (analyticAt_thetaDeriv_iterate hy 3)).add
    (analyticAt_const.mul (analyticAt_thetaDeriv_iterate hy 2))).add
      (analyticAt_const.mul (analyticAt_thetaDeriv hy))).add (analyticAt_const.mul hy))

private lemma analyticAt_dombThetaH2 {y : ℂ → ℂ} (hy : AnalyticAt ℂ y 0) :
    AnalyticAt ℂ (dombThetaH2 y) 0 :=
  analyticAt_const.mul ((((analyticAt_thetaDeriv_iterate hy 3).add
    (analyticAt_const.mul (analyticAt_thetaDeriv_iterate hy 2))).add
      (analyticAt_const.mul (analyticAt_thetaDeriv hy))).add hy)

private lemma dombThetaOperator_split (y : ℂ → ℂ) :
    dombThetaOperator y =
      ((thetaDeriv^[3] y) - (fun z ↦ z * dombThetaH1 y z)) + (fun z ↦ z ^ 2 * dombThetaH2 y z) := by
  ext z; dsimp only [dombThetaH1, dombThetaH2, Pi.sub_apply, Pi.add_apply]
  rw [dombThetaOperator_def]; ring

private lemma iteratedDeriv_dombThetaOperator_split {y : ℂ → ℂ} (hy : AnalyticAt ℂ y 0) (k : ℕ) :
    iteratedDeriv k (dombThetaOperator y) 0 =
      iteratedDeriv k (thetaDeriv^[3] y) 0 -
        iteratedDeriv k (fun z ↦ z * dombThetaH1 y z) 0 +
        iteratedDeriv k (fun z ↦ z ^ 2 * dombThetaH2 y z) 0 := by
  have ht3 := analyticAt_thetaDeriv_iterate hy 3
  have hm1 : AnalyticAt ℂ (fun z ↦ z * dombThetaH1 y z) 0 :=
    analyticAt_id.mul (analyticAt_dombThetaH1 hy)
  have hm2 : AnalyticAt ℂ (fun z ↦ z ^ 2 * dombThetaH2 y z) 0 :=
    (analyticAt_id.pow 2).mul (analyticAt_dombThetaH2 hy)
  rw [dombThetaOperator_split y]
  change iteratedDeriv k (((thetaDeriv^[3] y) - (fun z ↦ z * dombThetaH1 y z)) +
    (fun z ↦ z ^ 2 * dombThetaH2 y z)) 0 = _
  rw [iteratedDeriv_add (ht3.sub hm1).contDiffAt hm2.contDiffAt,
    iteratedDeriv_sub ht3.contDiffAt hm1.contDiffAt]

private lemma iteratedDeriv_dombThetaOperator_one_zero {y : ℂ → ℂ} (hy : AnalyticAt ℂ y 0) :
    iteratedDeriv 1 (dombThetaOperator y) 0 = iteratedDeriv 1 y 0 - 4 * y 0 := by
  rw [iteratedDeriv_dombThetaOperator_split hy 1, iteratedDeriv_thetaDeriv_iterate_zero hy 3 1,
    iteratedDeriv_id_mul_zero_succ (analyticAt_dombThetaH1 hy) 0,
    iteratedDeriv_sq_mul_zero_one (analyticAt_dombThetaH2 hy), iteratedDeriv_zero]
  have hz1 : dombThetaH1 y 0 = 4 * y 0 := by
    dsimp only [dombThetaH1]
    rw [thetaDeriv_at_zero y, show (thetaDeriv^[2] y) 0 = 0 from thetaDeriv_at_zero (thetaDeriv y),
      show (thetaDeriv^[3] y) 0 = 0 from thetaDeriv_at_zero (thetaDeriv^[2] y)]; ring
  rw [hz1]; ring

private lemma iteratedDeriv_theta_lincomb4 {y : ℂ → ℂ} (hy : AnalyticAt ℂ y 0)
    (c₃ c₂ c₁ c₀ : ℂ) (k : ℕ) :
    iteratedDeriv k (fun z ↦ c₃ * thetaDeriv^[3] y z + c₂ * thetaDeriv^[2] y z +
        c₁ * thetaDeriv y z + c₀ * y z) 0 =
      (c₃ * (k : ℂ) ^ 3 + c₂ * (k : ℂ) ^ 2 + c₁ * (k : ℂ) + c₀) * iteratedDeriv k y 0 := by
  let f3 : ℂ → ℂ := fun z ↦ c₃ * thetaDeriv^[3] y z
  let f2 : ℂ → ℂ := fun z ↦ c₂ * thetaDeriv^[2] y z
  let f1 : ℂ → ℂ := fun z ↦ c₁ * thetaDeriv y z
  let f0 : ℂ → ℂ := fun z ↦ c₀ * y z
  have ha3 : AnalyticAt ℂ f3 0 := analyticAt_const.mul (analyticAt_thetaDeriv_iterate hy 3)
  have ha2 : AnalyticAt ℂ f2 0 := analyticAt_const.mul (analyticAt_thetaDeriv_iterate hy 2)
  have ha1 : AnalyticAt ℂ f1 0 := analyticAt_const.mul (analyticAt_thetaDeriv hy)
  have ha0 : AnalyticAt ℂ f0 0 := analyticAt_const.mul hy
  change iteratedDeriv k (((f3 + f2) + f1) + f0) 0 = _
  rw [iteratedDeriv_add ((ha3.add ha2).add ha1).contDiffAt ha0.contDiffAt,
    iteratedDeriv_add (ha3.add ha2).contDiffAt ha1.contDiffAt,
    iteratedDeriv_add ha3.contDiffAt ha2.contDiffAt]
  dsimp only [f3, f2, f1, f0]
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_thetaDeriv_iterate_zero hy 3 k, iteratedDeriv_thetaDeriv_iterate_zero hy 2 k,
    iteratedDeriv_thetaDeriv_zero hy k]; ring

private lemma iteratedDeriv_dombThetaOperator_add_two_zero {y : ℂ → ℂ} (hy : AnalyticAt ℂ y 0)
    (m : ℕ) : iteratedDeriv (m + 2) (dombThetaOperator y) 0 = ((m + 2).factorial : ℂ) *
      ((((m + 2 : ℕ) : ℂ) ^ 3) * (iteratedDeriv (m + 2) y 0 / ((m + 2).factorial : ℂ)) -
        (2 * (m : ℂ) + 3) * (10 * (m : ℂ) ^ 2 + 30 * (m : ℂ) + 24) *
          (iteratedDeriv (m + 1) y 0 / ((m + 1).factorial : ℂ)) +
        64 * (((m + 1 : ℕ) : ℂ) ^ 3) * (iteratedDeriv m y 0 / (m.factorial : ℂ))) := by
  rw [iteratedDeriv_dombThetaOperator_split hy (m + 2),
    iteratedDeriv_thetaDeriv_iterate_zero hy 3 (m + 2),
    iteratedDeriv_id_mul_zero_succ (analyticAt_dombThetaH1 hy) (m + 1),
    iteratedDeriv_sq_mul_zero_add_two (analyticAt_dombThetaH2 hy) m]
  have hh1_deriv : iteratedDeriv (m + 1) (dombThetaH1 y) 0 = 2 * (10 * ((m + 1 : ℕ) : ℂ) ^ 3 +
      15 * ((m + 1 : ℕ) : ℂ) ^ 2 + 9 * ((m + 1 : ℕ) : ℂ) + 2) * iteratedDeriv (m + 1) y 0 := by
    change iteratedDeriv (m + 1) (fun z ↦ 2 * (10 * thetaDeriv^[3] y z + 15 * thetaDeriv^[2] y z +
      9 * thetaDeriv y z + 2 * y z)) 0 = _
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_theta_lincomb4 hy 10 15 9 2 (m + 1)]; ring
  have hh2_deriv : iteratedDeriv m (dombThetaH2 y) 0 =
      64 * ((m : ℂ) ^ 3 + 3 * (m : ℂ) ^ 2 + 3 * (m : ℂ) + 1) * iteratedDeriv m y 0 := by
    change iteratedDeriv m (fun z ↦ 64 * (thetaDeriv^[3] y z + 3 * thetaDeriv^[2] y z +
      3 * thetaDeriv y z + y z)) 0 = _
    have hlin := iteratedDeriv_theta_lincomb4 hy 1 3 3 1 m
    simp only [one_mul] at hlin; rw [iteratedDeriv_const_mul_field, hlin]; ring
  rw [hh1_deriv, hh2_deriv]
  have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hf1 : ((m + 1).factorial : ℂ) = ((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ) := by
    exact_mod_cast Nat.factorial_succ m
  have hf2 : ((m + 2).factorial : ℂ) = ((m + 2 : ℕ) : ℂ) * ((m + 1).factorial : ℂ) := by
    exact_mod_cast Nat.factorial_succ (m + 1)
  rw [hf2, hf1]; push_cast; field_simp [hm0]; ring

/-- The Domb generating function $\mathcal{A}(z)$ satisfies `dombThetaOperator dombGenSeries z = 0`
on `Metric.ball 0 (1 / 16)`. -/
theorem dombThetaOperator_dombGenSeries {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (1 / 16)) :
    dombThetaOperator dombGenSeries z = 0 := by
  rw [← Complex.taylorSeries_eq_on_ball' hz
    (analyticOnNhd_dombThetaOperator analyticOnNhd_dombGenSeries).differentiableOn]
  have hzero : ∀ n : ℕ, iteratedDeriv n (dombThetaOperator dombGenSeries) 0 = 0 := by
    intro n; have hy0 := analyticOnNhd_dombGenSeries 0 (Metric.mem_ball_self (by norm_num))
    rcases n with _ | _ | m
    · exact iteratedDeriv_dombThetaOperator_zero_zero hy0
    · rw [iteratedDeriv_dombThetaOperator_one_zero hy0, iteratedDeriv_one,
        deriv_dombGenSeries_zero, dombGenSeries_zero]; norm_num
    · rw [iteratedDeriv_dombThetaOperator_add_two_zero hy0 m,
        iteratedDeriv_dombGenSeries_zero_div_factorial (m + 2),
        iteratedDeriv_dombGenSeries_zero_div_factorial (m + 1),
        iteratedDeriv_dombGenSeries_zero_div_factorial m]
      have hrec : ((m + 2 : ℂ) ^ 3) * (dombNumber (m + 2) : ℂ) -
          (2 * (m : ℂ) + 3) * (10 * (m : ℂ) ^ 2 + 30 * (m : ℂ) + 24) * (dombNumber (m + 1) : ℂ) +
          64 * ((m + 1 : ℂ) ^ 3) * (dombNumber m : ℂ) = 0 := by
        exact_mod_cast dombNumber_recurrence_shifted m
      push_cast; rw [hrec, mul_zero]
  simp [hzero]

/-- The companion generating function $\mathcal{B}(z)$ satisfies
`dombThetaOperator dombCompanionGenSeries z = z` on `Metric.ball 0 (1 / 16)`. -/
theorem dombThetaOperator_dombCompanionGenSeries {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (1 / 16)) : dombThetaOperator dombCompanionGenSeries z = z := by
  let g : ℂ → ℂ := fun w ↦ dombThetaOperator dombCompanionGenSeries w - w
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 (1 / 16)) :=
    (analyticOnNhd_dombThetaOperator analyticOnNhd_dombCompanionGenSeries).sub analyticOnNhd_id
  have hzero : ∀ n : ℕ, iteratedDeriv n g 0 = 0 := by
    intro n; have hy0 := analyticOnNhd_dombCompanionGenSeries 0 (Metric.mem_ball_self (by norm_num))
    change iteratedDeriv n (dombThetaOperator dombCompanionGenSeries - id) 0 = 0
    rw [iteratedDeriv_sub (analyticAt_dombThetaOperator hy0).contDiffAt analyticAt_id.contDiffAt]
    rcases n with _ | _ | m
    · simp [iteratedDeriv_dombThetaOperator_zero_zero hy0]
    · rw [iteratedDeriv_dombThetaOperator_one_zero hy0, iteratedDeriv_one, iteratedDeriv_one,
        deriv_dombCompanionGenSeries_zero, dombCompanionGenSeries_zero]; simp
    · rw [iteratedDeriv_dombThetaOperator_add_two_zero hy0 m,
        iteratedDeriv_dombCompanionGenSeries_zero_div_factorial (m + 2),
        iteratedDeriv_dombCompanionGenSeries_zero_div_factorial (m + 1),
        iteratedDeriv_dombCompanionGenSeries_zero_div_factorial m]
      have hrec : (((m + 2 : ℕ) : ℂ) ^ 3) * (dombCompanion (m + 2) : ℂ) -
          (2 * (m : ℂ) + 3) * (10 * (m : ℂ) ^ 2 + 30 * (m : ℂ) + 24) *
            (dombCompanion (m + 1) : ℂ) +
          64 * (((m + 1 : ℕ) : ℂ) ^ 3) * (dombCompanion m : ℂ) = 0 := by
        have hq := congrArg (Rat.cast : ℚ → ℂ) (dombCompanion_recurrence_shifted m)
        push_cast at hq ⊢; exact hq
      have hid_zero : iteratedDeriv (m + 2) (id : ℂ → ℂ) 0 = 0 := by
        rw [iteratedDeriv_succ', show (deriv (id : ℂ → ℂ)) = fun _ ↦ 1 from by ext; simp,
          iteratedDeriv_const]; simp
      rw [hrec, mul_zero, hid_zero, sub_zero]
  have heq : g z = 0 := by
    rw [← Complex.taylorSeries_eq_on_ball' hz hg_an.differentiableOn]; simp [hzero]
  exact sub_eq_zero.mp heq

private lemma eq_taylor_coeff_of_dombThetaOperator {y : ℂ → ℂ} (hy : AnalyticAt ℂ y 0)
    (c : ℕ → ℂ) (h0 : y 0 = c 0) (h1 : iteratedDeriv 1 y 0 = c 1)
    (h2 : ∀ m : ℕ, iteratedDeriv (m + 2) (dombThetaOperator y) 0 = 0)
    (hrec : ∀ m : ℕ, ((m + 2 : ℂ) ^ 3) * c (m + 2) - (2 * (m : ℂ) + 3) *
      (10 * (m : ℂ) ^ 2 + 30 * (m : ℂ) + 24) * c (m + 1) + 64 * ((m + 1 : ℂ) ^ 3) * c m = 0)
    (n : ℕ) : iteratedDeriv n y 0 / (n.factorial : ℂ) = c n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simpa using h0
    · simpa using h1
    · have h2m := h2 m; rw [iteratedDeriv_dombThetaOperator_add_two_zero hy m] at h2m
      have hlin := (mul_eq_zero.mp h2m).resolve_left
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 2)))
      rw [ih (m + 1) (by omega), ih m (by omega)] at hlin
      have hm2_cube : ((m : ℂ) + 2) ^ 3 ≠ 0 :=
        pow_ne_zero 3 (by exact_mod_cast (by positivity : (0 : ℝ) < (m : ℝ) + 2).ne')
      push_cast at hlin ⊢; apply mul_left_cancel₀ hm2_cube; linear_combination hlin - hrec m

private lemma eventuallyEq_ball_of_taylor_eq {y f : ℂ → ℂ} (hy : AnalyticAt ℂ y 0)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 (1 / 16)))
    (hc : ∀ n : ℕ, iteratedDeriv n y 0 / (n.factorial : ℂ) =
      iteratedDeriv n f 0 / (n.factorial : ℂ)) : y =ᶠ[𝓝 (0 : ℂ)] f := by
  obtain ⟨r, hr_pos, hy_ball⟩ := hy.exists_ball_analyticOnNhd
  let R : ℝ := min r (1 / 16)
  refine Filter.eventually_of_mem
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (lt_min hr_pos (by norm_num) : 0 < R)))
    fun z hz ↦ ?_
  rw [← Complex.taylorSeries_eq_on_ball' (Metric.ball_subset_ball (min_le_left _ _) hz)
      hy_ball.differentiableOn,
    ← Complex.taylorSeries_eq_on_ball' (Metric.ball_subset_ball (min_le_right _ _) hz) hf]
  refine tsum_congr fun n ↦ ?_
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hyn := hc n; rw [div_eq_div_iff hfac hfac] at hyn; rw [mul_right_cancel₀ hfac hyn]

/-- Uniqueness at `0` for `dombThetaOperator y z = 0` with `y 0 = 1`. -/
theorem eventuallyEq_dombGenSeries_of_dombThetaOperator {y : ℂ → ℂ}
    (hy : AnalyticAt ℂ y 0) (hy0 : y 0 = 1)
    (hode : ∀ᶠ z in 𝓝 (0 : ℂ), dombThetaOperator y z = 0) :
    y =ᶠ[𝓝 (0 : ℂ)] dombGenSeries := by
  change dombThetaOperator y =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 0 at hode
  refine eventuallyEq_ball_of_taylor_eq hy differentiableOn_dombGenSeries fun n ↦ ?_
  rw [iteratedDeriv_dombGenSeries_zero_div_factorial]
  refine eq_taylor_coeff_of_dombThetaOperator hy (fun k ↦ (dombNumber k : ℂ))
    (by simpa using hy0) ?_
    (fun m ↦ by rw [hode.iteratedDeriv_eq (m + 2), iteratedDeriv_const]; simp)
    (fun m ↦ by exact_mod_cast dombNumber_recurrence_shifted m) n
  have h1 : iteratedDeriv 1 (dombThetaOperator y) 0 = 0 := by
    rw [hode.iteratedDeriv_eq 1, iteratedDeriv_const]; simp
  rw [iteratedDeriv_dombThetaOperator_one_zero hy, hy0, iteratedDeriv_one] at h1
  have hdy : deriv y 0 = 4 := by linear_combination h1
  rw [iteratedDeriv_one, hdy, dombNumber_one]; norm_num

/-- Uniqueness at `0` for `dombThetaOperator y z = z` with `y 0 = 0`. -/
theorem eventuallyEq_dombCompanionGenSeries_of_dombThetaOperator {y : ℂ → ℂ}
    (hy : AnalyticAt ℂ y 0) (hy0 : y 0 = 0)
    (hode : ∀ᶠ z in 𝓝 (0 : ℂ), dombThetaOperator y z = z) :
    y =ᶠ[𝓝 (0 : ℂ)] dombCompanionGenSeries := by
  change dombThetaOperator y =ᶠ[𝓝 (0 : ℂ)] id at hode
  refine eventuallyEq_ball_of_taylor_eq hy differentiableOn_dombCompanionGenSeries fun n ↦ ?_
  rw [iteratedDeriv_dombCompanionGenSeries_zero_div_factorial]
  refine eq_taylor_coeff_of_dombThetaOperator hy (fun k ↦ (dombCompanion k : ℂ))
    (by simpa using hy0) ?_ ?_ (fun m ↦ ?_) n
  · have h1 : iteratedDeriv 1 (dombThetaOperator y) 0 = 1 := by
      rw [hode.iteratedDeriv_eq 1]; simp [iteratedDeriv_one]
    rw [iteratedDeriv_dombThetaOperator_one_zero hy, hy0, iteratedDeriv_one] at h1
    have hdy : deriv y 0 = 1 := by linear_combination h1
    rw [iteratedDeriv_one, hdy, dombCompanion_one]; norm_num
  · intro m
    rw [hode.iteratedDeriv_eq (m + 2), iteratedDeriv_succ',
      show deriv (id : ℂ → ℂ) = fun _ ↦ 1 from by ext; simp, iteratedDeriv_const]; simp
  · have hq := congrArg (Rat.cast : ℚ → ℂ) (dombCompanion_recurrence_shifted m)
    push_cast at hq; exact hq

end ThetaOperator

/-! ### 3. Ordinary Differential Form and Confirmed Source Erratum -/

section OrdinaryOperator

/-- The third-order Domb ordinary differential operator:
$L_{\mathrm{ord}}(y)(z) = z^2(4z-1)(16z-1) y'''(z) + 3z(128z^2-30z+1) y''(z) +
  (448z^2-68z+1) y'(z) + 4(16z-1) y(z)$. -/
@[expose] noncomputable def dombOrdinaryOperator (y : ℂ → ℂ) (z : ℂ) : ℂ :=
  z ^ 2 * (4 * z - 1) * (16 * z - 1) * iteratedDeriv 3 y z +
    3 * z * (128 * z ^ 2 - 30 * z + 1) * iteratedDeriv 2 y z +
    (448 * z ^ 2 - 68 * z + 1) * deriv y z + 4 * (16 * z - 1) * y z

/-- Definitional unfolding of `dombOrdinaryOperator`. -/
theorem dombOrdinaryOperator_def (y : ℂ → ℂ) (z : ℂ) : dombOrdinaryOperator y z =
    z ^ 2 * (4 * z - 1) * (16 * z - 1) * iteratedDeriv 3 y z +
      3 * z * (128 * z ^ 2 - 30 * z + 1) * iteratedDeriv 2 y z +
      (448 * z ^ 2 - 68 * z + 1) * deriv y z + 4 * (16 * z - 1) * y z := rfl

/-- Evaluation formula for `dombOrdinaryOperator`. -/
@[simp, grind =]
theorem dombOrdinaryOperator_apply (y : ℂ → ℂ) (z : ℂ) : dombOrdinaryOperator y z =
    z ^ 2 * (4 * z - 1) * (16 * z - 1) * iteratedDeriv 3 y z +
      3 * z * (128 * z ^ 2 - 30 * z + 1) * iteratedDeriv 2 y z +
      (448 * z ^ 2 - 68 * z + 1) * deriv y z + 4 * (16 * z - 1) * y z := rfl

private lemma thetaDeriv_two_eq_of_analyticAt {y : ℂ → ℂ} {z : ℂ} (hy : AnalyticAt ℂ y z) :
    (thetaDeriv^[2] y) z = z * deriv y z + z ^ 2 * iteratedDeriv 2 y z := by
  change z * deriv (fun w ↦ w * deriv y w) z = _
  have hd := (hasDerivAt_id' z).fun_mul hy.deriv.differentiableAt.hasDerivAt
  rw [hd.deriv, iteratedDeriv_succ, iteratedDeriv_one]; ring

private lemma thetaDeriv_three_eq_of_analyticAt {y : ℂ → ℂ} {z : ℂ} (hy : AnalyticAt ℂ y z) :
    (thetaDeriv^[3] y) z =
      z * deriv y z + 3 * z ^ 2 * iteratedDeriv 2 y z + z ^ 3 * iteratedDeriv 3 y z := by
  change z * deriv (thetaDeriv^[2] y) z = _
  have hev : (thetaDeriv^[2] y) =ᶠ[𝓝 z] fun w ↦ w * deriv y w + w ^ 2 * iteratedDeriv 2 y w := by
    filter_upwards [hy.eventually_analyticAt] with w hw; exact thetaDeriv_two_eq_of_analyticAt hw
  rw [hev.deriv_eq]
  have hd1 : HasDerivAt (fun w ↦ w * deriv y w) (1 * deriv y z + z * iteratedDeriv 2 y z) z := by
    convert (hasDerivAt_id' z).fun_mul hy.deriv.differentiableAt.hasDerivAt using 1
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hy2 : AnalyticAt ℂ (iteratedDeriv 2 y) z := by
    rw [show iteratedDeriv 2 y = deriv (deriv y) from by
      ext w; rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact hy.deriv.deriv
  have hdd : HasDerivAt (iteratedDeriv 2 y) (iteratedDeriv 3 y z) z := by
    rw [iteratedDeriv_succ (n := 2)]; exact hy2.differentiableAt.hasDerivAt
  rw [(hd1.fun_add ((hasDerivAt_pow 2 z).fun_mul hdd)).deriv]; ring

/-- Algebraic equivalence $L_\theta(y)(z) = z \cdot L_{\mathrm{ord}}(y)(z)$ for analytic `y`. -/
theorem dombThetaOperator_eq_mul_dombOrdinaryOperator {y : ℂ → ℂ} {z : ℂ}
    (hy : AnalyticAt ℂ y z) : dombThetaOperator y z = z * dombOrdinaryOperator y z := by
  rw [dombThetaOperator_def, dombOrdinaryOperator_def,
    thetaDeriv_three_eq_of_analyticAt hy, thetaDeriv_two_eq_of_analyticAt hy, thetaDeriv_def]; ring

/-- The Domb generating function $\mathcal{A}(z)$ satisfies
`dombOrdinaryOperator dombGenSeries z = 0` on `Metric.ball 0 (1 / 16)`. -/
theorem dombOrdinaryOperator_dombGenSeries {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (1 / 16)) :
    dombOrdinaryOperator dombGenSeries z = 0 := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  · have hmul := dombThetaOperator_eq_mul_dombOrdinaryOperator (analyticOnNhd_dombGenSeries z hz)
    rw [dombThetaOperator_dombGenSeries hz] at hmul
    exact (mul_eq_zero.mp hmul.symm).resolve_left hz0

/-- Value of `dombOrdinaryOperator dombCompanionGenSeries` at `0` is `1`. -/
@[grind =]
theorem dombOrdinaryOperator_dombCompanionGenSeries_zero :
    dombOrdinaryOperator dombCompanionGenSeries 0 = 1 := by simp

/-- Inhomogeneous ordinary differential equation for $\mathcal{B}(z)$:
`dombOrdinaryOperator dombCompanionGenSeries z = 1` for all `z ∈ Metric.ball 0 (1 / 16)`. -/
theorem dombOrdinaryOperator_dombCompanionGenSeries {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (1 / 16)) :
    dombOrdinaryOperator dombCompanionGenSeries z = 1 := by
  by_cases hz0 : z = 0
  · subst hz0; exact dombOrdinaryOperator_dombCompanionGenSeries_zero
  · have hmul :=
      dombThetaOperator_eq_mul_dombOrdinaryOperator (analyticOnNhd_dombCompanionGenSeries z hz)
    rw [dombThetaOperator_dombCompanionGenSeries hz] at hmul
    exact mul_left_cancel₀ hz0 (by simpa using hmul.symm)

/-- Nonvanishing at `0`: `dombOrdinaryOperator dombCompanionGenSeries 0 ≠ 0`. -/
theorem dombOrdinaryOperator_dombCompanionGenSeries_zero_ne :
    dombOrdinaryOperator dombCompanionGenSeries 0 ≠ 0 := by
  rw [dombOrdinaryOperator_dombCompanionGenSeries_zero]; exact one_ne_zero

/-- `dombOrdinaryOperator dombCompanionGenSeries` is identically `1`, not `id`, on
`Metric.ball 0 (1 / 16)`. -/
theorem not_dombOrdinaryOperator_dombCompanionGenSeries_eq_id :
    ¬ ∀ z ∈ Metric.ball (0 : ℂ) (1 / 16), dombOrdinaryOperator dombCompanionGenSeries z = z :=
  fun h ↦ dombOrdinaryOperator_dombCompanionGenSeries_zero_ne
    (h 0 (Metric.mem_ball_self (by norm_num)))

/-- Uniqueness at `0` for `dombOrdinaryOperator y z = 0` with `y 0 = 1`. -/
theorem eventuallyEq_dombGenSeries_of_dombOrdinaryOperator {y : ℂ → ℂ}
    (hy : AnalyticAt ℂ y 0) (hy0 : y 0 = 1)
    (hode : ∀ᶠ z in 𝓝 (0 : ℂ), dombOrdinaryOperator y z = 0) :
    y =ᶠ[𝓝 (0 : ℂ)] dombGenSeries := by
  refine eventuallyEq_dombGenSeries_of_dombThetaOperator hy hy0 ?_
  filter_upwards [hy.eventually_analyticAt, hode] with z hya hdz
  rw [dombThetaOperator_eq_mul_dombOrdinaryOperator hya, hdz, mul_zero]

/-- Uniqueness at `0` for `dombOrdinaryOperator y z = 1` with `y 0 = 0`. -/
theorem eventuallyEq_dombCompanionGenSeries_of_dombOrdinaryOperator {y : ℂ → ℂ}
    (hy : AnalyticAt ℂ y 0) (hy0 : y 0 = 0)
    (hode : ∀ᶠ z in 𝓝 (0 : ℂ), dombOrdinaryOperator y z = 1) :
    y =ᶠ[𝓝 (0 : ℂ)] dombCompanionGenSeries := by
  refine eventuallyEq_dombCompanionGenSeries_of_dombThetaOperator hy hy0 ?_
  filter_upwards [hy.eventually_analyticAt, hode] with z hya hdz
  rw [dombThetaOperator_eq_mul_dombOrdinaryOperator hya, hdz, mul_one]

end OrdinaryOperator

/-! ### 4. Analytic Continuation to Flajolet–Odlyzko $\Delta$-Domains -/

section AnalyticContinuation

/-- The open disc of radius `1 / 4` slit along `[1 / 16, 1 / 4)`, defined as
`Combinatorics.Analytic.rescaledDeltaDomain (1 / 16 : ℂ) 0 4`. -/
@[expose] noncomputable def dombSlitDisc : Set ℂ :=
  Combinatorics.Analytic.rescaledDeltaDomain (1 / 16 : ℂ) 0 4

/-- Definitional unfolding of `dombSlitDisc`. -/
theorem dombSlitDisc_def :
    dombSlitDisc = Combinatorics.Analytic.rescaledDeltaDomain (1 / 16 : ℂ) 0 4 := rfl

/-- Membership characterization for `dombSlitDisc`. -/
theorem mem_dombSlitDisc_iff {z : ℂ} :
    z ∈ dombSlitDisc ↔ 16 * z ∈ Combinatorics.Analytic.deltaDomain 0 4 := by
  rw [dombSlitDisc_def, Combinatorics.Analytic.mem_rescaledDeltaDomain_iff]; ring_nf

/-- `dombSlitDisc` is an open subset of `ℂ`. -/
theorem isOpen_dombSlitDisc : IsOpen dombSlitDisc :=
  Combinatorics.Analytic.isOpen_rescaledDeltaDomain le_rfl Real.pi_pos

private lemma re_lt_norm_iff_im_ne_zero_or_re_lt_zero (u : ℂ) :
    u.re < ‖u‖ ↔ u.im ≠ 0 ∨ u.re < 0 := by
  constructor
  · intro hlt; by_contra hnot; push Not at hnot
    have hnorm : ‖u‖ = u.re := by
      rw [Complex.norm_def, Complex.normSq_apply, hnot.1, mul_zero, add_zero, ← sq,
        Real.sqrt_sq hnot.2]
    linarith
  · rintro (him | hre)
    · refine lt_of_le_of_ne (Complex.re_le_norm u) fun heq ↦ him (sq_eq_zero_iff.mp ?_)
      have hsq : u.re ^ 2 = ‖u‖ ^ 2 := by rw [heq]
      rw [Complex.sq_norm, Complex.normSq_apply] at hsq; linarith
    · exact hre.trans_le (norm_nonneg u)

/-- `0` lies in `dombSlitDisc`. -/
theorem zero_mem_dombSlitDisc : (0 : ℂ) ∈ dombSlitDisc := by
  rw [mem_dombSlitDisc_iff, mul_zero]
  exact Combinatorics.Analytic.zero_mem_deltaDomain Real.pi_pos (by norm_num)

/-- `dombSlitDisc` is star-convex about `0`. -/
theorem starConvex_dombSlitDisc : StarConvex ℝ (0 : ℂ) dombSlitDisc := by
  intro z hz a b ha hb hab; have hb1 : b ≤ 1 := by linarith
  rw [smul_zero, zero_add, Complex.real_smul]
  rw [mem_dombSlitDisc_iff, Combinatorics.Analytic.mem_deltaDomain_iff_re_lt_cos_mul_norm
    le_rfl Real.pi_pos, Real.cos_zero, one_mul] at hz ⊢
  refine ⟨?_, ?_⟩
  · rw [show 16 * ((b : ℂ) * z) = (b : ℂ) * (16 * z) by ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hb]
    exact (mul_le_mul_of_nonneg_right hb1 (norm_nonneg _)).trans_lt (by simpa using hz.1)
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp
    · rw [re_lt_norm_iff_im_ne_zero_or_re_lt_zero]
      rcases (re_lt_norm_iff_im_ne_zero_or_re_lt_zero (16 * z - 1)).mp hz.2 with him | hre
      · left; simpa [mul_assoc] using mul_ne_zero hb_pos.ne' (by simpa using him : (16 * z).im ≠ 0)
      · right
        have hre' : (16 * z).re < 1 := by simpa using sub_lt_zero.mp hre
        have hbw : (16 * ((b : ℂ) * z) - 1).re = b * (16 * z).re - 1 := by
          rw [show 16 * ((b : ℂ) * z) = (b : ℂ) * (16 * z) by ring]; simp [Complex.mul_re]
        rw [hbw]; rcases le_or_gt (16 * z).re 0 with hle | hpos <;> nlinarith

/-- `dombSlitDisc` is preconnected. -/
theorem isPreconnected_dombSlitDisc : IsPreconnected dombSlitDisc :=
  (starConvex_dombSlitDisc.isPathConnected zero_mem_dombSlitDisc).isConnected.isPreconnected

/-- The convergence disc `Metric.ball 0 (1 / 16)` is contained in `dombSlitDisc`. -/
theorem ball_one_div_sixteen_subset_dombSlitDisc : Metric.ball (0 : ℂ) (1 / 16) ⊆ dombSlitDisc := by
  intro z hz
  rw [mem_dombSlitDisc_iff, Combinatorics.Analytic.mem_deltaDomain_iff_re_lt_cos_mul_norm
    le_rfl Real.pi_pos, Real.cos_zero, one_mul]
  have hz1 : ‖16 * z‖ < 1 := by
    rw [norm_mul, show ‖(16 : ℂ)‖ = 16 by norm_num]
    have hz' : ‖z‖ < 1 / 16 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    linarith
  exact ⟨by linarith, (by simpa using sub_lt_zero.mpr ((Complex.re_le_norm (16 * z)).trans_lt
    hz1) : (16 * z - 1).re < 0).trans_le (norm_nonneg _)⟩

/-- Every rescaled $\Delta$-domain `rescaledDeltaDomain (1 / 16) φ R` with `0 ≤ φ < π`, `R ≤ 4` is
contained in `dombSlitDisc`. -/
theorem rescaledDeltaDomain_subset_dombSlitDisc {φ R : ℝ} (hφ : 0 ≤ φ) (hR : R ≤ 4) :
    Combinatorics.Analytic.rescaledDeltaDomain (1 / 16 : ℂ) φ R ⊆ dombSlitDisc :=
  Combinatorics.Analytic.rescaledDeltaDomain_mono hφ hR

/-- The leading coefficient $z^2 (4z - 1)(16z - 1)$ is nonzero on `dombSlitDisc \ {0}`. -/
theorem dombLeadCoeff_ne_zero_of_mem_dombSlitDisc {z : ℂ} (hz : z ∈ dombSlitDisc)
    (hz0 : z ≠ 0) : z ^ 2 * (4 * z - 1) * (16 * z - 1) ≠ 0 := by
  rw [mem_dombSlitDisc_iff, Combinatorics.Analytic.mem_deltaDomain_iff] at hz
  have hnorm : ‖4 * z‖ < 1 := by
    have h16 : 16 * ‖z‖ < 4 := by
      simpa [norm_mul, show ‖(16 : ℂ)‖ = 16 by norm_num] using hz.1
    rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]; linarith
  have h4z : 4 * z - 1 ≠ 0 := fun h ↦ by
    have : ‖4 * z‖ = 1 := by rw [sub_eq_zero.mp h, norm_one]
    linarith
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hz0) h4z) fun h ↦ hz.2.1 (sub_eq_zero.mp h)

private lemma linear_system_any_basepoint_ball {m : ℕ} {U : Set ℂ} (hU : IsOpen U)
    {A : ℂ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hA : ∀ i j : Fin (m + 1), AnalyticOnNhd ℂ (fun z ↦ A z i j) U) {x : ℂ} (hx : x ∈ U) :
    ∃ δ > 0, Metric.ball x δ ⊆ U ∧ ∀ p ∈ Metric.ball x δ, ∀ v : Fin (m + 1) → ℂ,
      ∃ y : ℂ → Fin (m + 1) → ℂ, y p = v ∧
        (∀ i : Fin (m + 1), AnalyticOnNhd ℂ (fun z ↦ y z i) (Metric.ball x δ)) ∧
        ∀ z ∈ Metric.ball x δ, ∀ i : Fin (m + 1),
          HasDerivAt (fun w ↦ y w i) ((A z *ᵥ y z) i) z := by
  let N := m + 1
  choose rj hrj_pos hrj_sub Φ hΦ_at hΦ_an hΦ_sol using fun j : Fin N ↦
    PaperLib.ODE.exists_analyticOnNhd_ball_complex_linear_system hU hA hx (Pi.single j (1 : ℂ))
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty rj
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hrj_pos j
  have hδ_le : ∀ j : Fin N, δ ≤ rj j := fun j ↦ Finset.inf'_le rj (Finset.mem_univ j)
  have hδ_sub : Metric.ball x δ ⊆ U := (Metric.ball_subset_ball (hδ_le 0)).trans (hrj_sub 0)
  have hcomb_an : ∀ c : Fin N → ℂ, ∀ i : Fin N,
      AnalyticOnNhd ℂ (fun z ↦ ∑ j : Fin N, c j * Φ j z i) (Metric.ball x δ) := fun c i z hz ↦
    Finset.analyticAt_fun_sum Finset.univ fun j _ ↦
      analyticAt_const.mul (hΦ_an j i z (Metric.ball_subset_ball (hδ_le j) hz))
  have hcomb_sol : ∀ c : Fin N → ℂ, ∀ z ∈ Metric.ball x δ, ∀ i : Fin N,
      HasDerivAt (fun w ↦ ∑ j : Fin N, c j * Φ j w i)
        ((A z *ᵥ (fun l ↦ ∑ j : Fin N, c j * Φ j z l)) i) z := fun c z hz i ↦ by
    have hd := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (hΦ_sol j z (Metric.ball_subset_ball (hδ_le j) hz) i).const_mul (c j)
    convert hd using 1; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨δ, hδ_pos, hδ_sub, fun p hp v ↦ ?_⟩
  let L : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) :=
    { toFun := fun c i ↦ ∑ j : Fin N, c j * Φ j p i
      map_add' := fun _ _ ↦ by ext _; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext _; simp [smul_eq_mul, Finset.mul_sum, mul_assoc] }
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]; intro c hc
    let rp : ℝ := δ - dist p x
    have hrp_pos : 0 < rp := sub_pos.mpr (Metric.mem_ball.mp hp)
    have hrp_sub : Metric.ball p rp ⊆ Metric.ball x δ := fun w hw ↦ by
      rw [Metric.mem_ball] at hw ⊢; linarith [dist_triangle w p x]
    have hy_ball : EqOn (fun z i ↦ ∑ j : Fin N, c j * Φ j z i) 0 (Metric.ball p rp) :=
      PaperLib.ODE.eqOn_ball_of_complex_linear_system hrp_pos
        (fun i j ↦ (hA i j).continuousOn.mono (hrp_sub.trans hδ_sub))
        (fun z hz i ↦ hcomb_sol c z (hrp_sub hz) i)
        (fun z _ i ↦ by simpa using hasDerivAt_const z (0 : ℂ)) (by ext i; exact congrFun hc i)
    ext i
    have hxi := (hcomb_an c i).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball x δ).isPreconnected hp
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrp_pos))
        fun z hz ↦ congrFun (hy_ball hz) i) (Metric.mem_ball_self hδ_pos)
    simp_rw [hΦ_at] at hxi
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne' hj])
      (fun h ↦ (h (Finset.mem_univ i)).elim)] at hxi
    simpa using hxi
  obtain ⟨c, hc⟩ := (LinearMap.surjective_of_injective hL_inj) v
  exact ⟨fun z i ↦ ∑ j : Fin N, c j * Φ j z i, hc, hcomb_an c, hcomb_sol c⟩

private noncomputable def SegBall (z : ℂ) (t r : ℝ) : Set ℂ :=
  ⋃ s ∈ Set.Icc (0 : ℝ) t, Metric.ball ((s : ℂ) * z) r

private lemma isOpen_segBall (z : ℂ) (t r : ℝ) : IsOpen (SegBall z t r) :=
  isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball

private lemma convex_segBall (z : ℂ) (t r : ℝ) : Convex ℝ (SegBall z t r) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rcases Set.mem_iUnion₂.mp hw₁ with ⟨s₁, hs₁, hw₁b⟩
  rcases Set.mem_iUnion₂.mp hw₂ with ⟨s₂, hs₂, hw₂b⟩
  have hle : a * s₁ + b * s₂ ≤ t := calc
    a * s₁ + b * s₂ ≤ a * t + b * t :=
      add_le_add (mul_le_mul_of_nonneg_left hs₁.2 ha) (mul_le_mul_of_nonneg_left hs₂.2 hb)
    _ = t := by rw [← add_mul, hab, one_mul]
  refine Set.mem_iUnion₂.mpr ⟨a * s₁ + b * s₂,
    ⟨add_nonneg (mul_nonneg ha hs₁.1) (mul_nonneg hb hs₂.1), hle⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hw₁b hw₂b ⊢
  rw [show a • w₁ + b • w₂ - ((a * s₁ + b * s₂ : ℝ) : ℂ) * z =
      a • (w₁ - (s₁ : ℂ) * z) + b • (w₂ - (s₂ : ℂ) * z) by
    simp only [Complex.real_smul]; push_cast; ring]
  calc ‖a • (w₁ - (s₁ : ℂ) * z) + b • (w₂ - (s₂ : ℂ) * z)‖
      ≤ ‖a • (w₁ - (s₁ : ℂ) * z)‖ + ‖b • (w₂ - (s₂ : ℂ) * z)‖ := norm_add_le _ _
    _ = a * ‖w₁ - (s₁ : ℂ) * z‖ + b * ‖w₂ - (s₂ : ℂ) * z‖ := by
        simp [Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ < a * r + b * r := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hw₂b
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hw₁b ha_pos)
            (mul_le_mul_of_nonneg_left hw₂b.le hb)
    _ = r := by rw [← add_mul, hab, one_mul]

private lemma ball_subset_segBall_zero {z : ℂ} {t r ρ : ℝ} (ht : 0 ≤ t) (hρ : ρ ≤ r) :
    Metric.ball (0 : ℂ) ρ ⊆ SegBall z t r := fun _ hw ↦
  Set.mem_iUnion₂.mpr ⟨0, ⟨le_rfl, ht⟩, by simpa using Metric.ball_subset_ball hρ hw⟩

private def IsTubeSol {m : ℕ} (A : ℂ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (Y₀ : ℂ → Fin (m + 1) → ℂ) (z : ℂ) (t r : ℝ) (Y : ℂ → Fin (m + 1) → ℂ) : Prop :=
  0 < r ∧ SegBall z t r ⊆ dombSlitDisc ∧
    (∀ i : Fin (m + 1), AnalyticOnNhd ℂ (fun w ↦ Y w i) (SegBall z t r)) ∧
    EqOn Y Y₀ (SegBall z t r ∩ Metric.ball 0 (1 / 16)) ∧
    ∀ w ∈ SegBall z t r \ {0}, ∀ i : Fin (m + 1), HasDerivAt (fun ζ ↦ Y ζ i) ((A w *ᵥ Y w) i) w

private lemma tubeSol_eqOn {m : ℕ} {A : ℂ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    {Y₀ : ℂ → Fin (m + 1) → ℂ} {z : ℂ} {t r₁ r₂ : ℝ} (ht : 0 ≤ t)
    {Y₁ Y₂ : ℂ → Fin (m + 1) → ℂ} (h₁ : IsTubeSol A Y₀ z t r₁ Y₁)
    (h₂ : IsTubeSol A Y₀ z t r₂ Y₂) : EqOn Y₁ Y₂ (SegBall z t (min r₁ r₂)) := by
  let r' := min r₁ r₂
  have hsub1 : SegBall z t r' ⊆ SegBall z t r₁ :=
    Set.biUnion_mono (Subset.refl _) fun _ _ ↦ Metric.ball_subset_ball (min_le_left _ _)
  have hsub2 : SegBall z t r' ⊆ SegBall z t r₂ :=
    Set.biUnion_mono (Subset.refl _) fun _ _ ↦ Metric.ball_subset_ball (min_le_right _ _)
  let ρ := min r' (1 / 16 : ℝ)
  have hρ : 0 < ρ := lt_min (lt_min h₁.1 h₂.1) (by norm_num)
  have hball_sub : Metric.ball (0 : ℂ) ρ ⊆ SegBall z t r' ∩ Metric.ball 0 (1 / 16) :=
    Set.subset_inter (ball_subset_segBall_zero ht (min_le_left _ _))
      (Metric.ball_subset_ball (min_le_right _ _))
  intro w hw; ext i
  refine ((h₁.2.2.1 i).mono hsub1).eqOn_of_preconnected_of_eventuallyEq
    ((h₂.2.2.1 i).mono hsub2) (convex_segBall z t r').isPreconnected
    (ball_subset_segBall_zero ht (min_le_left _ _) (Metric.mem_ball_self hρ))
    (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ)) fun u hu ↦
      (congrFun (h₁.2.2.2.1 ⟨hsub1 (hball_sub hu).1, (hball_sub hu).2⟩) i).trans
        (congrFun (h₂.2.2.2.1 ⟨hsub2 (hball_sub hu).1, (hball_sub hu).2⟩) i).symm) hw

private lemma exists_tubeSol_one {m : ℕ} {A : ℂ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hA : ∀ i j : Fin (m + 1), AnalyticOnNhd ℂ (fun z ↦ A z i j) (dombSlitDisc \ {0}))
    {Y₀ : ℂ → Fin (m + 1) → ℂ}
    (hY₀_an : ∀ i : Fin (m + 1), AnalyticOnNhd ℂ (fun z ↦ Y₀ z i) (Metric.ball 0 (1 / 16)))
    (hY₀_sol : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 16) \ {0}, ∀ i : Fin (m + 1),
      HasDerivAt (fun ζ ↦ Y₀ ζ i) ((A z *ᵥ Y₀ z) i) z)
    {z : ℂ} (hz : z ∈ dombSlitDisc \ {0}) : ∃ r Y, IsTubeSol A Y₀ z 1 r Y := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz.2
  let t₀ : ℝ := min 1 (1 / (32 * ‖z‖))
  have ht₀_pos : 0 < t₀ := lt_min zero_lt_one (by positivity)
  have ht₀_bd : t₀ * ‖z‖ ≤ 1 / 32 := calc
    t₀ * ‖z‖ ≤ 1 / (32 * ‖z‖) * ‖z‖ :=
      mul_le_mul_of_nonneg_right (min_le_right 1 (1 / (32 * ‖z‖))) hz_pos.le
    _ = 1 / 32 := by field_simp [hz_pos.ne']
  have ht₀_sub : SegBall z t₀ (1 / 32) ⊆ Metric.ball (0 : ℂ) (1 / 16) := by
    intro w hw; rcases Set.mem_iUnion₂.mp hw with ⟨s, hs, hwb⟩
    rw [Metric.mem_ball, dist_eq_norm] at hwb; rw [Metric.mem_ball, dist_zero_right]
    have hsn : ‖(s : ℂ) * z‖ ≤ 1 / 32 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      exact (mul_le_mul_of_nonneg_right hs.2 hz_pos.le).trans ht₀_bd
    have htr := norm_add_le (w - (s : ℂ) * z) ((s : ℂ) * z)
    rw [sub_add_cancel] at htr; linarith
  let S : Set ℝ := { t ∈ Set.Icc (0 : ℝ) 1 | ∃ r Y, IsTubeSol A Y₀ z t r Y }
  have ht₀_mem : t₀ ∈ S :=
    ⟨⟨ht₀_pos.le, min_le_left _ _⟩, 1 / 32, Y₀, by norm_num,
      ht₀_sub.trans ball_one_div_sixteen_subset_dombSlitDisc,
      fun i w hw ↦ hY₀_an i w (ht₀_sub hw), fun _ _ ↦ rfl,
      fun w hw i ↦ hY₀_sol w ⟨ht₀_sub hw.1, hw.2⟩ i⟩
  let T : ℝ := sSup S
  have hT_le : T ≤ 1 := csSup_le ⟨t₀, ht₀_mem⟩ fun _ h ↦ h.1.2
  have hT_pos : 0 < T := ht₀_pos.trans_le (le_csSup ⟨1, fun _ h ↦ h.1.2⟩ ht₀_mem)
  let x : ℂ := (T : ℂ) * z
  have hx_mem : x ∈ dombSlitDisc \ {0} := ⟨by
    simpa [x, Complex.real_smul] using
      starConvex_dombSlitDisc hz.1 (sub_nonneg.mpr hT_le) hT_pos.le (sub_add_cancel 1 T),
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hT_pos.ne') hz.2⟩
  obtain ⟨δ, hδ_pos, hδ_sub, hδ_ball⟩ :=
    linear_system_any_basepoint_ball (isOpen_dombSlitDisc.sdiff isClosed_singleton) hA hx_mem
  obtain ⟨t₁, ht₁_mem, ht₁_gt⟩ :=
    exists_lt_of_lt_csSup ⟨t₀, ht₀_mem⟩ (sub_lt_self T (by positivity : 0 < δ / (4 * ‖z‖)))
  have ht₁_le : t₁ ≤ T := le_csSup ⟨1, fun _ h ↦ h.1.2⟩ ht₁_mem
  obtain ⟨r₁, Y₁, hr₁_pos, hr₁_sub, hY₁_an, hY₁_ball, hY₁_sol⟩ := ht₁_mem.2
  let p : ℂ := (t₁ : ℂ) * z
  have hp_seg : p ∈ SegBall z t₁ r₁ :=
    Set.mem_iUnion₂.mpr ⟨t₁, ⟨ht₁_mem.1.1, le_rfl⟩, Metric.mem_ball_self hr₁_pos⟩
  have hp_ball : p ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, dist_eq_norm, show p - x = ((t₁ - T : ℝ) : ℂ) * z by
      dsimp only [p, x]; push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr ht₁_le), neg_sub]
    calc (T - t₁) * ‖z‖ < (δ / (4 * ‖z‖)) * ‖z‖ := by gcongr; linarith
      _ = δ / 4 := by field_simp [hz_pos.ne']
      _ < δ := by linarith
  obtain ⟨Yb, hYb_p, hYb_an, hYb_sol⟩ := hδ_ball p hp_ball (Y₁ p)
  have hYb_eq : EqOn Y₁ Yb (SegBall z t₁ r₁ ∩ Metric.ball x δ) := by
    have hev : Y₁ =ᶠ[𝓝 p] Yb := PaperLib.ODE.eventuallyEq_of_complex_linear_system
      (fun i j ↦ (hA i j p (hδ_sub hp_ball)).continuousAt)
      (Filter.eventually_of_mem
        (((isOpen_segBall z t₁ r₁).sdiff isClosed_singleton).mem_nhds ⟨hp_seg, (hδ_sub hp_ball).2⟩)
        fun w hw ↦ hY₁_sol w hw)
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hp_ball) fun w hw ↦ hYb_sol w hw)
      hYb_p.symm
    intro w hw; ext i
    exact ((hY₁_an i).mono Set.inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      ((hYb_an i).mono Set.inter_subset_right)
      ((convex_segBall z t₁ r₁).inter (convex_ball x δ)).isPreconnected ⟨hp_seg, hp_ball⟩
      (hev.mono fun _ h ↦ congrFun h i) hw
  let t_next : ℝ := min 1 (T + δ / (4 * ‖z‖))
  let r_next : ℝ := min r₁ (δ / 4)
  have hnext_sub : SegBall z t_next r_next ⊆ SegBall z t₁ r₁ ∪ Metric.ball x δ := by
    intro w hw; rcases Set.mem_iUnion₂.mp hw with ⟨s, hs, hwb⟩
    rcases le_or_gt s t₁ with hs1 | hs1
    · exact Or.inl (Set.mem_iUnion₂.mpr
        ⟨s, ⟨hs.1, hs1⟩, Metric.ball_subset_ball (min_le_left _ _) hwb⟩)
    · right; rw [Metric.mem_ball] at hwb ⊢
      have hsx : dist ((s : ℂ) * z) x ≤ δ / 4 := by
        rw [dist_eq_norm, show (s : ℂ) * z - x = ((s - T : ℝ) : ℂ) * z by
          dsimp only [x]; push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have habs : |s - T| ≤ δ / (4 * ‖z‖) :=
          abs_le.mpr ⟨by linarith, by linarith [hs.2.trans (min_le_right 1 _)]⟩
        calc |s - T| * ‖z‖ ≤ (δ / (4 * ‖z‖)) * ‖z‖ := mul_le_mul_of_nonneg_right habs hz_pos.le
          _ = δ / 4 := by field_simp [hz_pos.ne']
      linarith [dist_triangle w ((s : ℂ) * z) x, hwb.trans_le (min_le_right r₁ (δ / 4))]
  classical
  let Y_next : ℂ → Fin (m + 1) → ℂ := fun w ↦ if w ∈ SegBall z t₁ r₁ then Y₁ w else Yb w
  have hYn_ev₁ : ∀ {w}, w ∈ SegBall z t₁ r₁ → Y_next =ᶠ[𝓝 w] Y₁ := fun {w} hw ↦
    Filter.eventually_of_mem ((isOpen_segBall z t₁ r₁).mem_nhds hw) fun u hu ↦ by simp [Y_next, hu]
  have hYn_evb : ∀ {w}, w ∈ Metric.ball x δ → Y_next =ᶠ[𝓝 w] Yb := fun {w} hw ↦
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) fun u hu ↦ by
      dsimp only [Y_next]; split_ifs with hu1
      · exact hYb_eq ⟨hu1, hu⟩
      · rfl
  have hYn_an : ∀ i, AnalyticOnNhd ℂ (fun w ↦ Y_next w i) (SegBall z t_next r_next) := fun i w hw ↦
    (hnext_sub hw).elim
      (fun h1 ↦ (hY₁_an i w h1).congr ((hYn_ev₁ h1).mono fun _ h ↦ congrFun h.symm i))
      (fun h2 ↦ (hYb_an i w h2).congr ((hYn_evb h2).mono fun _ h ↦ congrFun h.symm i))
  have hYn_ball : EqOn Y_next Y₀ (SegBall z t_next r_next ∩ Metric.ball 0 (1 / 16)) := by
    let ρ := min r_next (1 / 16 : ℝ)
    have hρ : 0 < ρ := lt_min (lt_min hr₁_pos (by positivity)) (by norm_num)
    have h0_mem : (0 : ℂ) ∈ SegBall z t_next r_next ∩ Metric.ball 0 (1 / 16) :=
      ⟨ball_subset_segBall_zero (r := r_next) (ρ := ρ) (le_min zero_le_one (by linarith))
        (min_le_left _ _) (Metric.mem_ball_self hρ), Metric.mem_ball_self (by norm_num)⟩
    intro w hw; ext i
    refine ((hYn_an i).mono Set.inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      ((hY₀_an i).mono Set.inter_subset_right)
      ((convex_segBall z t_next r_next).inter (convex_ball (0 : ℂ) (1 / 16))).isPreconnected h0_mem
      (Filter.eventually_of_mem
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ)) fun u hu ↦ by
          have hu1 := ball_subset_segBall_zero (z := z) (r := r₁) ht₁_mem.1.1
            ((min_le_left _ _).trans (min_le_left _ _)) hu
          have hball_u := hY₁_ball ⟨hu1, Metric.ball_subset_ball (min_le_right _ _) hu⟩
          simp [Y_next, hu1, congrFun hball_u i]) hw
  have hYn_sol : ∀ w ∈ SegBall z t_next r_next \ {0}, ∀ i,
      HasDerivAt (fun ζ ↦ Y_next ζ i) ((A w *ᵥ Y_next w) i) w := fun w hw i ↦ by
    rcases hnext_sub hw.1 with h1 | h2
    · simpa [Y_next, h1] using (hY₁_sol w ⟨h1, hw.2⟩ i).congr_of_eventuallyEq
        ((hYn_ev₁ h1).mono fun _ h ↦ congrFun h i)
    · have hYw : Y_next w = Yb w := (hYn_evb h2).eq_of_nhds
      simpa [hYw] using
        (hYb_sol w h2 i).congr_of_eventuallyEq ((hYn_evb h2).mono fun _ h ↦ congrFun h i)
  have hnext_in_S : t_next ∈ S :=
    ⟨⟨le_min zero_le_one (by linarith), min_le_left _ _⟩, r_next, Y_next,
      lt_min hr₁_pos (by positivity),
      fun w hw ↦ (hnext_sub hw).elim (fun h ↦ hr₁_sub h) (fun h ↦ (hδ_sub h).1),
      hYn_an, hYn_ball, hYn_sol⟩
  have hnext_le : t_next ≤ T := le_csSup ⟨1, fun _ h ↦ h.1.2⟩ hnext_in_S
  have hT_eq1 : T = 1 := by
    by_contra hne
    have hgt : T < t_next :=
      lt_min (lt_of_le_of_ne hT_le hne) (lt_add_of_pos_right T (by positivity))
    linarith
  rw [show t_next = 1 from min_eq_left (by linarith)] at hnext_in_S; exact hnext_in_S.2

private lemma segBall_one_mem {z : ℂ} {r : ℝ} (hr : 0 < r) : z ∈ SegBall z 1 r :=
  Set.mem_iUnion₂.mpr ⟨1, ⟨zero_le_one, le_rfl⟩,
    by rw [Complex.ofReal_one, one_mul]; exact Metric.mem_ball_self hr⟩

private lemma exists_analyticOnNhd_dombSlitDisc_continuation {m : ℕ}
    {A : ℂ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hA : ∀ i j : Fin (m + 1), AnalyticOnNhd ℂ (fun z ↦ A z i j) (dombSlitDisc \ {0}))
    {Y₀ : ℂ → Fin (m + 1) → ℂ}
    (hY₀_an : ∀ i : Fin (m + 1), AnalyticOnNhd ℂ (fun z ↦ Y₀ z i) (Metric.ball 0 (1 / 16)))
    (hY₀_sol : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 16) \ {0}, ∀ i : Fin (m + 1),
      HasDerivAt (fun ζ ↦ Y₀ ζ i) ((A z *ᵥ Y₀ z) i) z) :
    ∃ Y : ℂ → Fin (m + 1) → ℂ, (∀ i : Fin (m + 1), AnalyticOnNhd ℂ (fun z ↦ Y z i) dombSlitDisc) ∧
      EqOn Y Y₀ (Metric.ball 0 (1 / 16)) ∧ ∀ z ∈ dombSlitDisc \ {0}, ∀ i : Fin (m + 1),
        HasDerivAt (fun w ↦ Y w i) ((A z *ᵥ Y z) i) z := by
  classical
  let r_of : ∀ {z}, z ∈ dombSlitDisc \ {0} → ℝ :=
    fun hz ↦ Classical.choose (exists_tubeSol_one hA hY₀_an hY₀_sol hz)
  let Y_of : ∀ {z}, z ∈ dombSlitDisc \ {0} → ℂ → Fin (m + 1) → ℂ :=
    fun hz ↦ Classical.choose (Classical.choose_spec (exists_tubeSol_one hA hY₀_an hY₀_sol hz))
  have spec_of : ∀ {z} (hz : z ∈ dombSlitDisc \ {0}), IsTubeSol A Y₀ z 1 (r_of hz) (Y_of hz) :=
    fun hz ↦ Classical.choose_spec (Classical.choose_spec (exists_tubeSol_one hA hY₀_an hY₀_sol hz))
  let Y : ℂ → Fin (m + 1) → ℂ := fun z ↦ if h : z ∈ dombSlitDisc \ {0} then Y_of h z else Y₀ z
  have hY_eq_of : ∀ {z} (hz : z ∈ dombSlitDisc \ {0}), Y z = Y_of hz z := fun hz ↦ by
    dsimp only [Y]; split_ifs; rfl
  have hY_ball : EqOn Y Y₀ (Metric.ball 0 (1 / 16)) := by
    intro z hz; by_cases hz0 : z = 0
    · subst hz0; have h0 : (0 : ℂ) ∉ dombSlitDisc \ {0} := fun h ↦ h.2 rfl
      dsimp only [Y]; split_ifs; rfl
    · have hdom : z ∈ dombSlitDisc \ {0} := ⟨ball_one_div_sixteen_subset_dombSlitDisc hz, hz0⟩
      rw [hY_eq_of hdom]
      exact (spec_of hdom).2.2.2.1 ⟨segBall_one_mem (spec_of hdom).1, hz⟩
  have hY_loc : ∀ z ∈ dombSlitDisc \ {0},
      (∀ i : Fin (m + 1), AnalyticAt ℂ (fun w ↦ Y w i) z) ∧
      ∀ i : Fin (m + 1), HasDerivAt (fun w ↦ Y w i) ((A z *ᵥ Y z) i) z := by
    intro z hz; have hspec := spec_of hz
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ :=
      Metric.isOpen_iff.mp (isOpen_dombSlitDisc.sdiff isClosed_singleton) z hz
    let δ := min (r_of hz / 2) ρ
    have hδ_pos : 0 < δ := lt_min (half_pos hspec.1) hρ_pos
    have hδ_seg : Metric.ball z δ ⊆ SegBall z 1 (r_of hz) := fun w hw ↦
      Set.mem_iUnion₂.mpr ⟨1, ⟨zero_le_one, le_rfl⟩, by
        rw [Complex.ofReal_one, one_mul]
        exact Metric.ball_subset_ball (half_le_self hspec.1.le)
          (Metric.ball_subset_ball (min_le_left _ _) hw)⟩
    have heq_ball : ∀ w ∈ Metric.ball z δ, Y w = Y_of hz w := fun w hw ↦ by
      have hw_dom : w ∈ dombSlitDisc \ {0} := hρ_sub (Metric.ball_subset_ball (min_le_right _ _) hw)
      have hsub_w : SegBall w 1 (r_of hz / 2) ⊆ SegBall z 1 (r_of hz) := by
        intro u hu; rcases Set.mem_iUnion₂.mp hu with ⟨s, hs, hub⟩
        refine Set.mem_iUnion₂.mpr ⟨s, hs, ?_⟩
        rw [Metric.mem_ball, dist_eq_norm] at hw; rw [Metric.mem_ball] at hub ⊢
        have hw_lt : ‖w - z‖ < r_of hz / 2 := hw.trans_le (min_le_left _ _)
        calc dist u ((s : ℂ) * z) ≤ dist u ((s : ℂ) * w) + dist ((s : ℂ) * w) ((s : ℂ) * z) :=
              dist_triangle _ _ _
          _ = dist u ((s : ℂ) * w) + s * ‖w - z‖ := by
              rw [dist_eq_norm ((s : ℂ) * w), show (s : ℂ) * w - (s : ℂ) * z = (s : ℂ) * (w - z) by
                ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
          _ < r_of hz / 2 + 1 * (r_of hz / 2) :=
              add_lt_add hub (by nlinarith [hs.1, hs.2, hw_lt, norm_nonneg (w - z)])
          _ = r_of hz := by ring
      have htube_half : IsTubeSol A Y₀ w 1 (r_of hz / 2) (Y_of hz) :=
        ⟨half_pos hspec.1, hsub_w.trans hspec.2.1, fun i ↦ (hspec.2.2.1 i).mono hsub_w,
          hspec.2.2.2.1.mono (Set.inter_subset_inter_left _ hsub_w),
          fun u hu ↦ hspec.2.2.2.2 u ⟨hsub_w hu.1, hu.2⟩⟩
      rw [hY_eq_of hw_dom]
      exact tubeSol_eqOn zero_le_one (spec_of hw_dom) htube_half
        (segBall_one_mem (lt_min (spec_of hw_dom).1 (half_pos hspec.1)))
    have hnhds : Metric.ball z δ ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)
    constructor
    · intro i
      exact (hspec.2.2.1 i z (hδ_seg (Metric.mem_ball_self hδ_pos))).congr
        (Filter.eventually_of_mem hnhds fun w hw ↦ (congrFun (heq_ball w hw) i).symm)
    · intro i
      have hd := (hspec.2.2.2.2 z ⟨hδ_seg (Metric.mem_ball_self hδ_pos), hz.2⟩ i)
      simpa [heq_ball z (Metric.mem_ball_self hδ_pos)] using hd.congr_of_eventuallyEq
        (Filter.eventually_of_mem hnhds fun w hw ↦ congrFun (heq_ball w hw) i)
  refine ⟨Y, fun i z hz ↦ ?_, hY_ball, fun z hz i ↦ (hY_loc z hz).2 i⟩
  by_cases hz0 : z = 0
  · subst hz0
    exact (hY₀_an i 0 (Metric.mem_ball_self (by norm_num))).congr (Filter.eventually_of_mem
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 16)))
      fun w hw ↦ (congrFun (hY_ball hw) i).symm)
  · exact (hY_loc z ⟨hz, hz0⟩).1 i

private noncomputable def dombCoeff3 (z : ℂ) : ℂ := z ^ 2 * (4 * z - 1) * (16 * z - 1)
private noncomputable def dombCoeff2 (z : ℂ) : ℂ := 3 * z * (128 * z ^ 2 - 30 * z + 1)
private noncomputable def dombCoeff1 (z : ℂ) : ℂ := 448 * z ^ 2 - 68 * z + 1
private noncomputable def dombCoeff0 (z : ℂ) : ℂ := 4 * (16 * z - 1)

private noncomputable def dombSysMatrix (z : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 0, 0; 0, 0, 1, 0; -(dombCoeff0 z / dombCoeff3 z), -(dombCoeff1 z / dombCoeff3 z),
     -(dombCoeff2 z / dombCoeff3 z), 1 / dombCoeff3 z; 0, 0, 0, 0]

private lemma analyticOnNhd_dombSysMatrix :
    ∀ i j : Fin 4, AnalyticOnNhd ℂ (fun z ↦ dombSysMatrix z i j) (dombSlitDisc \ {0}) := by
  have h3 : AnalyticOnNhd ℂ dombCoeff3 (dombSlitDisc \ {0}) := fun _ _ ↦
    ((analyticAt_id.pow 2).mul ((analyticAt_const.mul analyticAt_id).sub analyticAt_const)).mul
      ((analyticAt_const.mul analyticAt_id).sub analyticAt_const)
  have h2 : AnalyticOnNhd ℂ dombCoeff2 (dombSlitDisc \ {0}) := fun _ _ ↦
    (analyticAt_const.mul analyticAt_id).mul (((analyticAt_const.mul (analyticAt_id.pow 2)).sub
      (analyticAt_const.mul analyticAt_id)).add analyticAt_const)
  have h1 : AnalyticOnNhd ℂ dombCoeff1 (dombSlitDisc \ {0}) := fun _ _ ↦
    ((analyticAt_const.mul (analyticAt_id.pow 2)).sub
      (analyticAt_const.mul analyticAt_id)).add analyticAt_const
  have h0 : AnalyticOnNhd ℂ dombCoeff0 (dombSlitDisc \ {0}) := fun _ _ ↦
    analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).sub analyticAt_const)
  have hne : ∀ z ∈ dombSlitDisc \ {0}, dombCoeff3 z ≠ 0 :=
    fun z hz ↦ dombLeadCoeff_ne_zero_of_mem_dombSlitDisc hz.1 hz.2
  intro i j; fin_cases i <;> fin_cases j <;> simp only [dombSysMatrix, Matrix.of_apply]
  all_goals first | exact analyticOnNhd_const | exact (h0.div h3 hne).neg |
    exact (h1.div h3 hne).neg | exact (h2.div h3 hne).neg | exact analyticOnNhd_const.div h3 hne

private lemma exists_domb_continuation {f₀ : ℂ → ℂ} (c : ℂ)
    (hf₀ : AnalyticOnNhd ℂ f₀ (Metric.ball 0 (1 / 16)))
    (hode : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 16), dombOrdinaryOperator f₀ z = c) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f dombSlitDisc ∧ EqOn f f₀ (Metric.ball 0 (1 / 16)) ∧
      ∀ z ∈ dombSlitDisc, dombOrdinaryOperator f z = c := by
  let Y₀ : ℂ → Fin 4 → ℂ := fun z ↦ ![f₀ z, deriv f₀ z, iteratedDeriv 2 f₀ z, c]
  have hd2_an : AnalyticOnNhd ℂ (iteratedDeriv 2 f₀) (Metric.ball 0 (1 / 16)) := by
    rw [show iteratedDeriv 2 f₀ = deriv (deriv f₀) from by
      ext w; rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact hf₀.deriv.deriv
  have hY₀_an : ∀ i : Fin 4, AnalyticOnNhd ℂ (fun z ↦ Y₀ z i) (Metric.ball 0 (1 / 16)) := by
    intro i; fin_cases i
    · simpa [Y₀] using hf₀
    · simpa [Y₀] using hf₀.deriv
    · simpa [Y₀] using hd2_an
    · simpa [Y₀] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ ↦ c) (Metric.ball 0 (1 / 16)))
  have hY₀_sol : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 16) \ {0}, ∀ i : Fin 4,
      HasDerivAt (fun ζ ↦ Y₀ ζ i) ((dombSysMatrix z *ᵥ Y₀ z) i) z := by
    intro z hz i
    have h3ne : dombCoeff3 z ≠ 0 :=
      dombLeadCoeff_ne_zero_of_mem_dombSlitDisc (ball_one_div_sixteen_subset_dombSlitDisc hz.1) hz.2
    fin_cases i
    · simpa [Y₀, dombSysMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using
        (hf₀ z hz.1).differentiableAt.hasDerivAt
    · have hdd : HasDerivAt (deriv f₀) (iteratedDeriv 2 f₀ z) z := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (hf₀ z hz.1).deriv.differentiableAt.hasDerivAt
      simpa [Y₀, dombSysMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using hdd
    · have hd3 : HasDerivAt (iteratedDeriv 2 f₀) (iteratedDeriv 3 f₀ z) z := by
        rw [iteratedDeriv_succ (n := 2)]; exact (hd2_an z hz.1).differentiableAt.hasDerivAt
      have hode_z := hode z hz.1; rw [dombOrdinaryOperator_def] at hode_z
      have hval : iteratedDeriv 3 f₀ z = -(dombCoeff0 z / dombCoeff3 z) * f₀ z +
          -(dombCoeff1 z / dombCoeff3 z) * deriv f₀ z +
          -(dombCoeff2 z / dombCoeff3 z) * iteratedDeriv 2 f₀ z + 1 / dombCoeff3 z * c := by
        apply mul_left_cancel₀ h3ne; field_simp [h3ne]
        dsimp only [dombCoeff0, dombCoeff1, dombCoeff2, dombCoeff3]; linear_combination hode_z
      simpa [Y₀, dombSysMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hval] using hd3
    · simpa [Y₀, dombSysMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using
        hasDerivAt_const z c
  obtain ⟨Y, hY_an, hY_ball, hY_sol⟩ := exists_analyticOnNhd_dombSlitDisc_continuation
    analyticOnNhd_dombSysMatrix hY₀_an hY₀_sol
  let f : ℂ → ℂ := fun z ↦ Y z 0
  have hf_ball : EqOn f f₀ (Metric.ball 0 (1 / 16)) := fun z hz ↦ congrFun (hY_ball hz) 0
  have hz0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 16) := Metric.mem_ball_self (by norm_num)
  have hball_nhds : Metric.ball (0 : ℂ) (1 / 16) ∈ 𝓝 (0 : ℂ) := Metric.isOpen_ball.mem_nhds hz0_mem
  have hY3_eq : ∀ z ∈ dombSlitDisc, Y z 3 = c := fun z hz ↦
    (hY_an 3).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_dombSlitDisc
      zero_mem_dombSlitDisc
      (Filter.eventually_of_mem hball_nhds fun w hw ↦ congrFun (hY_ball hw) 3) hz
  have hY1_eq : ∀ z ∈ dombSlitDisc, deriv f z = Y z 1 := fun z hz ↦
    (hY_an 0).deriv.eqOn_of_preconnected_of_eventuallyEq (hY_an 1) isPreconnected_dombSlitDisc
      zero_mem_dombSlitDisc (Filter.eventually_of_mem hball_nhds fun w hw ↦ by
        have hev : f =ᶠ[𝓝 w] f₀ :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) fun u hu ↦ hf_ball hu
        rw [hev.deriv_eq]; exact (congrFun (hY_ball hw) 1).symm) hz
  have hY2_eq : ∀ z ∈ dombSlitDisc, iteratedDeriv 2 f z = Y z 2 := fun z hz ↦ by
    have hev_d : deriv f =ᶠ[𝓝 z] fun w ↦ Y w 1 :=
      Filter.eventually_of_mem (isOpen_dombSlitDisc.mem_nhds hz) fun w hw ↦ hY1_eq w hw
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev_d.deriv_eq]
    have hd1 : HasDerivAt (fun w ↦ Y w 1) ((dombSysMatrix z *ᵥ Y z) 1) z := by
      by_cases hz0 : z = 0
      · subst hz0
        have hev1 : (fun w ↦ Y w 1) =ᶠ[𝓝 0] deriv f₀ :=
          Filter.eventually_of_mem hball_nhds fun w hw ↦ congrFun (hY_ball hw) 1
        have hd0 : HasDerivAt (deriv f₀) (iteratedDeriv 2 f₀ 0) 0 := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          exact (hf₀ 0 hz0_mem).deriv.differentiableAt.hasDerivAt
        have hY20 : Y 0 2 = iteratedDeriv 2 f₀ 0 := by simpa [Y₀] using congrFun (hY_ball hz0_mem) 2
        simpa [dombSysMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hY20] using
          hd0.congr_of_eventuallyEq hev1
      · exact hY_sol z ⟨hz, hz0⟩ 1
    simpa [dombSysMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using hd1.deriv
  refine ⟨f, hY_an 0, hf_ball, fun z hz ↦ ?_⟩
  by_cases hz0 : z = 0
  · subst hz0
    have hev : f =ᶠ[𝓝 0] f₀ := Filter.eventually_of_mem hball_nhds fun w hw ↦ hf_ball hw
    rw [dombOrdinaryOperator_def, hev.iteratedDeriv_eq 3, hev.iteratedDeriv_eq 2, hev.deriv_eq,
      hf_ball hz0_mem]; exact hode 0 hz0_mem
  · have h3ne : dombCoeff3 z ≠ 0 := dombLeadCoeff_ne_zero_of_mem_dombSlitDisc hz hz0
    have hev2 : iteratedDeriv 2 f =ᶠ[𝓝 z] fun w ↦ Y w 2 :=
      Filter.eventually_of_mem (isOpen_dombSlitDisc.mem_nhds hz) fun w hw ↦ hY2_eq w hw
    have hd3 : iteratedDeriv 3 f z = (dombSysMatrix z *ᵥ Y z) 2 := by
      rw [iteratedDeriv_succ (n := 2), hev2.deriv_eq]; exact (hY_sol z ⟨hz, hz0⟩ 2).deriv
    rw [dombOrdinaryOperator_def, hd3, hY2_eq z hz, hY1_eq z hz]
    simp only [dombSysMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hY3_eq z hz]
    change dombCoeff3 z * (-(dombCoeff0 z / dombCoeff3 z) * f z +
      -(dombCoeff1 z / dombCoeff3 z) * Y z 1 + -(dombCoeff2 z / dombCoeff3 z) * Y z 2 +
      1 / dombCoeff3 z * c) + dombCoeff2 z * Y z 2 + dombCoeff1 z * Y z 1 +
      dombCoeff0 z * f z = c
    field_simp [h3ne]; ring

private lemma dombGenSeries_ext_spec :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f dombSlitDisc ∧ EqOn f dombGenSeries (Metric.ball 0 (1 / 16)) ∧
      ∀ z ∈ dombSlitDisc, dombOrdinaryOperator f z = 0 :=
  exists_domb_continuation 0 analyticOnNhd_dombGenSeries
    fun _ hz ↦ dombOrdinaryOperator_dombGenSeries hz

private lemma dombCompanionGenSeries_ext_spec :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f dombSlitDisc ∧
      EqOn f dombCompanionGenSeries (Metric.ball 0 (1 / 16)) ∧
      ∀ z ∈ dombSlitDisc, dombOrdinaryOperator f z = 1 :=
  exists_domb_continuation 1 analyticOnNhd_dombCompanionGenSeries fun _ hz ↦
    dombOrdinaryOperator_dombCompanionGenSeries hz

/-- Holomorphic continuation $\mathcal{A}_{\mathrm{ext}}$ of `dombGenSeries` on `dombSlitDisc`. -/
noncomputable def dombGenSeriesExt : ℂ → ℂ := Classical.choose dombGenSeries_ext_spec

/-- Holomorphic continuation $\mathcal{B}_{\mathrm{ext}}$ of `dombCompanionGenSeries` on
`dombSlitDisc`. -/
noncomputable def dombCompanionGenSeriesExt : ℂ → ℂ :=
  Classical.choose dombCompanionGenSeries_ext_spec

/-- `dombGenSeriesExt` is complex-analytic throughout `dombSlitDisc`. -/
theorem analyticOnNhd_dombGenSeriesExt_dombSlitDisc :
    AnalyticOnNhd ℂ dombGenSeriesExt dombSlitDisc :=
  (Classical.choose_spec dombGenSeries_ext_spec).1

/-- `dombGenSeriesExt` is analytic on `rescaledDeltaDomain (1 / 16) φ R` (`0 ≤ φ, R ≤ 4`). -/
theorem analyticOnNhd_dombGenSeriesExt_rescaledDeltaDomain {φ R : ℝ} (hφ : 0 ≤ φ) (hR : R ≤ 4) :
    AnalyticOnNhd ℂ dombGenSeriesExt
      (Combinatorics.Analytic.rescaledDeltaDomain (1 / 16 : ℂ) φ R) :=
  analyticOnNhd_dombGenSeriesExt_dombSlitDisc.mono (rescaledDeltaDomain_subset_dombSlitDisc hφ hR)

/-- `dombGenSeriesExt` is differentiable on `rescaledDeltaDomain (1 / 16) φ R` (`0 ≤ φ, R ≤ 4`). -/
theorem differentiableOn_dombGenSeriesExt_rescaledDeltaDomain {φ R : ℝ} (hφ : 0 ≤ φ) (hR : R ≤ 4) :
    DifferentiableOn ℂ dombGenSeriesExt
      (Combinatorics.Analytic.rescaledDeltaDomain (1 / 16 : ℂ) φ R) :=
  (analyticOnNhd_dombGenSeriesExt_rescaledDeltaDomain hφ hR).differentiableOn

/-- `dombGenSeriesExt` is differentiable on `rescaledDeltaDomain (1 / 16) (π / 4) (3 / 2)`. -/
theorem differentiableOn_dombGenSeriesExt : DifferentiableOn ℂ dombGenSeriesExt
    (Combinatorics.Analytic.rescaledDeltaDomain (1 / 16 : ℂ) (Real.pi / 4) (3 / 2)) :=
  differentiableOn_dombGenSeriesExt_rescaledDeltaDomain (by positivity) (by norm_num)

/-- `dombGenSeriesExt` agrees with `dombGenSeries` on `Metric.ball 0 (1 / 16)`. -/
theorem eqOn_dombGenSeriesExt_ball : EqOn dombGenSeriesExt dombGenSeries (Metric.ball 0 (1 / 16)) :=
  (Classical.choose_spec dombGenSeries_ext_spec).2.1

/-- Near `z = 0`, the Domb power series converges to `dombGenSeriesExt z`. -/
theorem hasSum_dombGenSeriesExt_nhds_zero :
    ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (dombNumber n : ℂ) * z ^ n) (dombGenSeriesExt z) :=
  Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 16)))
    fun _ hz ↦ eqOn_dombGenSeriesExt_ball hz ▸ hasSum_dombGenSeries hz

/-- `dombGenSeriesExt` solves `dombOrdinaryOperator dombGenSeriesExt z = 0` on `dombSlitDisc`. -/
theorem dombOrdinaryOperator_dombGenSeriesExt {z : ℂ} (hz : z ∈ dombSlitDisc) :
    dombOrdinaryOperator dombGenSeriesExt z = 0 :=
  (Classical.choose_spec dombGenSeries_ext_spec).2.2 z hz

/-- `dombGenSeriesExt` solves `dombThetaOperator dombGenSeriesExt z = 0` on `dombSlitDisc`. -/
theorem dombThetaOperator_dombGenSeriesExt {z : ℂ} (hz : z ∈ dombSlitDisc) :
    dombThetaOperator dombGenSeriesExt z = 0 := by
  rw [dombThetaOperator_eq_mul_dombOrdinaryOperator
      (analyticOnNhd_dombGenSeriesExt_dombSlitDisc z hz),
    dombOrdinaryOperator_dombGenSeriesExt hz, mul_zero]

/-- `dombCompanionGenSeriesExt` is complex-analytic throughout `dombSlitDisc`. -/
theorem analyticOnNhd_dombCompanionGenSeriesExt_dombSlitDisc :
    AnalyticOnNhd ℂ dombCompanionGenSeriesExt dombSlitDisc :=
  (Classical.choose_spec dombCompanionGenSeries_ext_spec).1

/-- `dombCompanionGenSeriesExt` is analytic on `rescaledDeltaDomain (1 / 16) φ R` (`0 ≤ φ, R ≤ 4`).
-/
theorem analyticOnNhd_dombCompanionGenSeriesExt_rescaledDeltaDomain {φ R : ℝ} (hφ : 0 ≤ φ)
    (hR : R ≤ 4) : AnalyticOnNhd ℂ dombCompanionGenSeriesExt
      (Combinatorics.Analytic.rescaledDeltaDomain (1 / 16 : ℂ) φ R) :=
  analyticOnNhd_dombCompanionGenSeriesExt_dombSlitDisc.mono
    (rescaledDeltaDomain_subset_dombSlitDisc hφ hR)

/-- `dombCompanionGenSeriesExt` is differentiable on `rescaledDeltaDomain (1 / 16) φ R`
(`0 ≤ φ, R ≤ 4`). -/
theorem differentiableOn_dombCompanionGenSeriesExt_rescaledDeltaDomain {φ R : ℝ} (hφ : 0 ≤ φ)
    (hR : R ≤ 4) : DifferentiableOn ℂ dombCompanionGenSeriesExt
      (Combinatorics.Analytic.rescaledDeltaDomain (1 / 16 : ℂ) φ R) :=
  (analyticOnNhd_dombCompanionGenSeriesExt_rescaledDeltaDomain hφ hR).differentiableOn

/-- `dombCompanionGenSeriesExt` is differentiable on
`rescaledDeltaDomain (1 / 16) (π / 4) (3 / 2)`. -/
theorem differentiableOn_dombCompanionGenSeriesExt : DifferentiableOn ℂ dombCompanionGenSeriesExt
    (Combinatorics.Analytic.rescaledDeltaDomain (1 / 16 : ℂ) (Real.pi / 4) (3 / 2)) :=
  differentiableOn_dombCompanionGenSeriesExt_rescaledDeltaDomain (by positivity) (by norm_num)

/-- `dombCompanionGenSeriesExt` agrees with `dombCompanionGenSeries` on `Metric.ball 0 (1 / 16)`. -/
theorem eqOn_dombCompanionGenSeriesExt_ball :
    EqOn dombCompanionGenSeriesExt dombCompanionGenSeries (Metric.ball 0 (1 / 16)) :=
  (Classical.choose_spec dombCompanionGenSeries_ext_spec).2.1

/-- Near `z = 0`, the companion power series converges to `dombCompanionGenSeriesExt z`. -/
theorem hasSum_dombCompanionGenSeriesExt_nhds_zero : ∀ᶠ z in 𝓝 (0 : ℂ),
    HasSum (fun n : ℕ ↦ (dombCompanion n : ℂ) * z ^ n) (dombCompanionGenSeriesExt z) :=
  Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 16)))
    fun _ hz ↦ eqOn_dombCompanionGenSeriesExt_ball hz ▸ hasSum_dombCompanionGenSeries hz

/-- `dombCompanionGenSeriesExt` solves `dombOrdinaryOperator dombCompanionGenSeriesExt z = 1`
on `dombSlitDisc`. -/
theorem dombOrdinaryOperator_dombCompanionGenSeriesExt {z : ℂ} (hz : z ∈ dombSlitDisc) :
    dombOrdinaryOperator dombCompanionGenSeriesExt z = 1 :=
  (Classical.choose_spec dombCompanionGenSeries_ext_spec).2.2 z hz

/-- `dombCompanionGenSeriesExt` solves `dombThetaOperator dombCompanionGenSeriesExt z = z`
on `dombSlitDisc`. -/
theorem dombThetaOperator_dombCompanionGenSeriesExt {z : ℂ} (hz : z ∈ dombSlitDisc) :
    dombThetaOperator dombCompanionGenSeriesExt z = z := by
  rw [dombThetaOperator_eq_mul_dombOrdinaryOperator
      (analyticOnNhd_dombCompanionGenSeriesExt_dombSlitDisc z hz),
    dombOrdinaryOperator_dombCompanionGenSeriesExt hz, mul_one]

end AnalyticContinuation

end Papers.arxiv_2604_06239
