module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Inoue, Michel Mandjes, Liron
   Ravner, "Structure-Aware Online Optimization of the Age of Information with Unknown System
   Statistics", arXiv:2610.13142 (v1), https://arxiv.org/abs/2610.13142. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13142.AoIModel
public import PaperLib.Probability.StochasticApproximation.ProjectedRobbinsMonro
public import PaperLib.Probability.StochasticApproximation.StepSize

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Structure-Aware Projected SGD Algorithm and Almost-Sure Convergence Analysis

This module formalizes the projected stochastic gradient descent (SGD) algorithm for Age of
Information (AoI) optimization over an allowable rate interval $\mathcal{L} =
[\lambda_{\min}, \lambda_{\max}]$, its bias-variance-projection decomposition, the conditional
mean-squared error and summable mean-bias bounds, the general Robbins–Monro and polynomial-schedule
almost-sure convergence theorems, the strictly convex AoI boundary-inclusive corollary, and
intended-domain witnesses under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_13142.projAllowable`, `Papers.arxiv_2610_13142.sgdStepSize`,
  `Papers.arxiv_2610_13142.sgdSampleScale`, `Papers.arxiv_2610_13142.sgdSampleCount`,
  `Papers.arxiv_2610_13142.isRobbinsMonroStepSize_sgdStepSize`,
  `Papers.arxiv_2610_13142.summable_sgdStepSize_div_sqrt`:
  projection $\Pi_{\mathcal{L}}$ onto $\mathcal{L}$, polynomial step-size schedule
  $\gamma^{\langle k \rangle} = c_1 (k + 1)^{-\alpha}$, sample-size lower-bound scale
  $c_2 (k + 1)^\beta$ and integer realization, Robbins–Monro verification for $\alpha \in (1/2, 1]$,
  and summability of $\sum_k \gamma^{\langle k \rangle} / \sqrt{n^{\langle k \rangle}}$ for
  $\beta > 2(1 - \alpha)$.
* `Papers.arxiv_2610_13142.sgdEstGrad`, `Papers.arxiv_2610_13142.sgdStep`,
  `Papers.arxiv_2610_13142.sgdGradBias`, `Papers.arxiv_2610_13142.sgdProjResidual`,
  `Papers.arxiv_2610_13142.sgdStep_eq_add_residual`, `Papers.arxiv_2610_13142.sgdAbsMeanBias`:
  plug-in gradient estimate $\widehat{G}^{\langle k \rangle} = g(\lambda; \hat{\theta}) +
  \kappa'(\lambda)$, projected update step, gradient estimation error $B^{\langle k \rangle}$,
  projection residual $Y^{\langle k \rangle}$, Kushner–Yin decomposition, and conditional absolute
  mean bias $b^{\langle k \rangle}$.
* `Papers.arxiv_2610_13142.memLp_two_sgdGradBias`,
  `Papers.arxiv_2610_13142.condExp_sgdGradBias_sq_le`,
  `Papers.arxiv_2610_13142.sgdAbsMeanBias_ae_le`,
  `Papers.arxiv_2610_13142.ae_summable_stepSize_mul_sgdAbsMeanBias`,
  `Papers.arxiv_2610_13142.RegularityAssumptions.continuousOn_stationaryGrad`,
  `Papers.arxiv_2610_13142.RegularityAssumptions.isMinOn_iff_coercive`:
  $L^2$ integrability, $O(1 / n^{\langle k \rangle})$ and uniform $C_1^2 C_2$ conditional second
  moment bounds, conditional Cauchy–Schwarz bias rate, almost-sure summability of weighted bias,
  continuity of the stationary objective gradient, and equivalence between global optimality of
  $\lambda_*$ and strict variational coercivity.
* `Papers.arxiv_2610_13142.thm_SGD_convergence_general`,
  `Papers.arxiv_2610_13142.thm_SGD_convergence_2`,
  `Papers.arxiv_2610_13142.thm_SGD_convergence_2_sgdSampleCount`,
  `Papers.arxiv_2610_13142.existsUnique_isMinOn_stationaryObjective_of_strictConvexOn`,
  `Papers.arxiv_2610_13142.thm_SGD_convergence_general_of_strictConvexOn`,
  `Papers.arxiv_2610_13142.thm_SGD_convergence_of_strictConvexOn`:
  almost-sure convergence $\lambda^{\langle k \rangle} \to \lambda_*$ under general Robbins–Monro
  schedules, polynomial schedules, and strictly convex stationary mean AoI (allowing boundary
  minimizers with non-vanishing gradient).
* `Papers.arxiv_2610_13142.not_converge_to_lamStar_without_isMinOn_counterexample`,
  `Papers.arxiv_2610_13142.exists_sgd_convergence_witness`:
  genuine information-update-system counterexample when $\lambda_*$ is a unique stationary point
  that fails global optimality, and non-degenerate noisy stochastic convergence witness.

## Source correspondence

* `arXiv:2610.13142v1`, Section III:
  `\eqref{eq:update-lambda}`, `\eqref{eq:step-size}`, `\eqref{eq:sample-size}`:
  `projAllowable`, `sgdStepSize`, `sgdSampleScale`, `sgdSampleCount`, `sgdEstGrad`, `sgdStep`.
* `arXiv:2610.13142v1`, Section III, proof of Theorem 1 (`\eqref{eq:bias_g}`,
  `\eqref{eq:variance_bound}`, `\eqref{eq:bias}`):
  `sgdGradBias`, `sgdProjResidual`, `sgdStep_eq_add_residual`, `sgdAbsMeanBias`,
  `memLp_two_sgdGradBias`, `condExp_sgdGradBias_sq_le`, `sgdAbsMeanBias_ae_le`,
  `ae_summable_stepSize_mul_sgdAbsMeanBias`, `summable_sgdStepSize_div_sqrt`.
* `arXiv:2610.13142v1`, Section III, Theorem 1 (`\label{thm:SGD_convergence_2}`,
  `\eqref{eq:lambda_convergence}`) and Remark 2:
  `thm_SGD_convergence_general`, `thm_SGD_convergence_2`, `thm_SGD_convergence_2_sgdSampleCount`,
  `thm_SGD_convergence_of_strictConvexOn`.

## Formalization notes

* In `arXiv:2610.13142v1`, Section III, Assumption 1(iii) requires only
  that $\lambda_* \in \mathcal{L}$ be the unique solution of the first-order stationary equation
  $g(\lambda_*; \theta_{\lambda_*}) + \kappa'(\lambda_*) = 0$ (`\eqref{eq:zero_gradient}`), and the
  prose following `\eqref{eq:lambda-opt-def}` asserts that global minimization of
  $\mathbb{E}_\lambda[A] + \kappa(\lambda)$ on $\mathcal{L}$ is equivalent to
  `\eqref{eq:zero_gradient}` under Assumption 1(i)–(iii). Without convexity of
  $\mathbb{E}_\lambda[A]$ or explicit global minimality (`\eqref{eq:lambda-opt-def}`), a unique
  stationary point can be a strict global maximizer (concave stationary objective), in which case
  projected gradient descent is repelled from $\lambda_*$ to the boundary of $\mathcal{L}$.
  `not_converge_to_lamStar_without_isMinOn_counterexample` constructs an explicit non-overtaking
  information-update system satisfying all clauses of Assumption 1 whose SGD iterates converge to
  $\lambda_{\max} = 3 \ne 2 = \lambda_*$; `thm_SGD_convergence_general` and `thm_SGD_convergence_2`
  include the optimality hypothesis `IsMinOn (stationaryObjective meanAoI κ) (allowableInterval
  lamMin lamMax) lamStar` from `\eqref{eq:lambda-opt-def}` (which holds automatically whenever
  `meanAoI` is convex via `RegularityAssumptions.isMinOn_stationaryObjective_of_convexOn`).
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped MeasureTheory ProbabilityTheory ENNReal

namespace Papers.arxiv_2610_13142

/-! ### Projection, Step-Size Schedule, Sample-Size Schedule, and Projected SGD Update -/

/-- Projection operator $\Pi_{\mathcal{L}}[x] = \max\{\min\{x, \lambda_{\max}\}, \lambda_{\min}\}$
onto the allowable rate interval $\mathcal{L} = [\lambda_{\min}, \lambda_{\max}]$. -/
def projAllowable (lamMin lamMax x : ℝ) : ℝ :=
  ProbabilityTheory.projIcc lamMin lamMax x

/-- Unapplied characterization of `projAllowable` via `ProbabilityTheory.projIcc`. -/
theorem projAllowable_def (lamMin lamMax : ℝ) :
    projAllowable lamMin lamMax = ProbabilityTheory.projIcc lamMin lamMax := by
  rfl

/-- Pointwise identification of `projAllowable` with `ProbabilityTheory.projIcc`. -/
theorem projAllowable_eq_projIcc (lamMin lamMax x : ℝ) :
    projAllowable lamMin lamMax x = ProbabilityTheory.projIcc lamMin lamMax x := by
  rfl

/-- Pointwise clamping formula for `projAllowable`. -/
@[simp]
theorem projAllowable_apply (lamMin lamMax x : ℝ) :
    projAllowable lamMin lamMax x = max (min x lamMax) lamMin :=
  ProbabilityTheory.projIcc_apply lamMin lamMax x

/-- Whenever $\lambda_{\min} \le \lambda_{\max}$, `projAllowable` maps every real number into
`allowableInterval lamMin lamMax`. -/
theorem projAllowable_mem_allowableInterval {lamMin lamMax : ℝ} (h : lamMin ≤ lamMax) (x : ℝ) :
    projAllowable lamMin lamMax x ∈ allowableInterval lamMin lamMax := by
  rw [allowableInterval_eq_Icc, projAllowable_eq_projIcc]
  exact ProbabilityTheory.projIcc_mem_Icc h x

/-- Points in `allowableInterval lamMin lamMax` are fixed by `projAllowable`. -/
theorem projAllowable_eq_self {lamMin lamMax x : ℝ} (hx : x ∈ allowableInterval lamMin lamMax) :
    projAllowable lamMin lamMax x = x := by
  rw [allowableInterval_eq_Icc] at hx
  rw [projAllowable_eq_projIcc]
  exact ProbabilityTheory.projIcc_eq_self hx

/-- Polynomial SGD step-size schedule $\gamma^{\langle k \rangle} = c_1 (k + 1)^{-\alpha}$
(zero-indexed for epoch $k + 1 \ge 1$). -/
noncomputable def sgdStepSize (c₁ α : ℝ) (k : ℕ) : ℝ :=
  c₁ * ((k : ℝ) + 1) ^ (-α)

/-- Unapplied characterization of `sgdStepSize`. -/
theorem sgdStepSize_def (c₁ α : ℝ) :
    sgdStepSize c₁ α = fun k : ℕ ↦ c₁ * ((k : ℝ) + 1) ^ (-α) := by
  rfl

/-- Pointwise evaluation of `sgdStepSize`. -/
@[simp]
theorem sgdStepSize_apply (c₁ α : ℝ) (k : ℕ) :
    sgdStepSize c₁ α k = c₁ * ((k : ℝ) + 1) ^ (-α) := by
  rfl

/-- Identification of `sgdStepSize c₁ α` with `ProbabilityTheory.polyStepSize c₁ 1 α`. -/
theorem sgdStepSize_eq_polyStepSize (c₁ α : ℝ) :
    sgdStepSize c₁ α = ProbabilityTheory.polyStepSize c₁ 1 α := by
  ext k
  have hpos : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  rw [sgdStepSize_apply, ProbabilityTheory.polyStepSize_apply, Real.rpow_neg hpos, div_eq_mul_inv]

/-- Strict positivity of `sgdStepSize c₁ α k` whenever $c_1 > 0$. -/
theorem sgdStepSize_pos {c₁ : ℝ} (hc₁ : 0 < c₁) (α : ℝ) (k : ℕ) :
    0 < sgdStepSize c₁ α k := by
  rw [sgdStepSize_eq_polyStepSize]
  exact ProbabilityTheory.polyStepSize_pos hc₁ one_pos k

/-- Nonnegativity of `sgdStepSize c₁ α k` whenever $c_1 \ge 0$. -/
theorem sgdStepSize_nonneg {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (α : ℝ) (k : ℕ) :
    0 ≤ sgdStepSize c₁ α k := by
  rw [sgdStepSize_eq_polyStepSize]
  exact ProbabilityTheory.polyStepSize_nonneg hc₁ one_pos k

/-- Exact characterization of when `sgdStepSize c₁ α` satisfies the Robbins–Monro step-size
conditions for $c_1 > 0$. -/
theorem isRobbinsMonroStepSize_sgdStepSize_iff {c₁ α : ℝ} (hc₁ : 0 < c₁) :
    ProbabilityTheory.IsRobbinsMonroStepSize (sgdStepSize c₁ α) ↔ 1 / 2 < α ∧ α ≤ 1 := by
  rw [sgdStepSize_eq_polyStepSize]
  exact ProbabilityTheory.isRobbinsMonroStepSize_polyStepSize_iff hc₁ one_pos

/-- For $c_1 > 0$ and $\alpha \in (1/2, 1]$, `sgdStepSize c₁ α` satisfies the Robbins–Monro
step-size conditions $\sum_k \gamma^{\langle k \rangle} = \infty$ and
$\sum_k (\gamma^{\langle k \rangle})^2 < \infty$. -/
theorem isRobbinsMonroStepSize_sgdStepSize {c₁ α : ℝ} (hc₁ : 0 < c₁) (hα_gt : 1 / 2 < α)
    (hα_le : α ≤ 1) :
    ProbabilityTheory.IsRobbinsMonroStepSize (sgdStepSize c₁ α) :=
  (isRobbinsMonroStepSize_sgdStepSize_iff hc₁).mpr ⟨hα_gt, hα_le⟩

/-- Real-valued polynomial sample-size scale $c_2 (k + 1)^\beta$ (zero-indexed for epoch
$k + 1 \ge 1$). -/
noncomputable def sgdSampleScale (c₂ β : ℝ) (k : ℕ) : ℝ :=
  c₂ * ((k : ℝ) + 1) ^ β

/-- Unapplied characterization of `sgdSampleScale`. -/
theorem sgdSampleScale_def (c₂ β : ℝ) :
    sgdSampleScale c₂ β = fun k : ℕ ↦ c₂ * ((k : ℝ) + 1) ^ β := by
  rfl

/-- Pointwise evaluation of `sgdSampleScale`. -/
@[simp]
theorem sgdSampleScale_apply (c₂ β : ℝ) (k : ℕ) :
    sgdSampleScale c₂ β k = c₂ * ((k : ℝ) + 1) ^ β := by
  rfl

/-- Strict positivity of `sgdSampleScale c₂ β k` whenever $c_2 > 0$. -/
theorem sgdSampleScale_pos {c₂ : ℝ} (hc₂ : 0 < c₂) (β : ℝ) (k : ℕ) :
    0 < sgdSampleScale c₂ β k := by
  rw [sgdSampleScale_apply]
  positivity

/-- Positive integer sample-size realization $\max(1, \lceil c_2 (k + 1)^\beta \rceil)$ of
`sgdSampleScale`. -/
noncomputable def sgdSampleCount (c₂ β : ℝ) (k : ℕ) : ℕ :=
  max 1 ⌈sgdSampleScale c₂ β k⌉₊

/-- Unapplied characterization of `sgdSampleCount`. -/
theorem sgdSampleCount_def (c₂ β : ℝ) :
    sgdSampleCount c₂ β = fun k : ℕ ↦ max 1 ⌈sgdSampleScale c₂ β k⌉₊ := by
  rfl

/-- Pointwise evaluation of `sgdSampleCount`. -/
@[simp]
theorem sgdSampleCount_apply (c₂ β : ℝ) (k : ℕ) :
    sgdSampleCount c₂ β k = max 1 ⌈sgdSampleScale c₂ β k⌉₊ := by
  rfl

/-- Every epoch sample count `sgdSampleCount c₂ β k` is strictly positive. -/
theorem sgdSampleCount_pos (c₂ β : ℝ) (k : ℕ) :
    0 < sgdSampleCount c₂ β k := by
  rw [sgdSampleCount_apply]
  exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- The integer sample count `sgdSampleCount c₂ β k` dominates the real scale
`sgdSampleScale c₂ β k`. -/
theorem sgdSampleScale_le_sgdSampleCount (c₂ β : ℝ) (k : ℕ) :
    sgdSampleScale c₂ β k ≤ (sgdSampleCount c₂ β k : ℝ) := by
  rw [sgdSampleCount_apply, Nat.cast_max]
  exact (Nat.le_ceil _).trans (le_max_right _ _)

/-- Whenever $c_1 > 0$, $c_2 > 0$, $\beta > 2(1 - \alpha)$, and $n^{\langle k \rangle} \ge
c_2 (k + 1)^\beta$, the bias-weighting series $\sum_k \gamma^{\langle k \rangle} /
\sqrt{n^{\langle k \rangle}}$ converges. -/
theorem summable_sgdStepSize_div_sqrt {c₁ α c₂ β : ℝ} {nStep : ℕ → ℕ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hβ : 2 * (1 - α) < β)
    (hnStep : ∀ k, sgdSampleScale c₂ β k ≤ (nStep k : ℝ)) :
    Summable (fun k : ℕ ↦ sgdStepSize c₁ α k / √(nStep k : ℝ)) := by
  have hpoly_eq : ∀ k : ℕ,
      sgdStepSize c₁ α k / √(sgdSampleScale c₂ β k) =
        ProbabilityTheory.polyStepSize (c₁ / √c₂) 1 (α + β / 2) k := by
    intro k
    have hbase : 0 < (k : ℝ) + 1 := by positivity
    have hsqrt_pow : √(((k : ℝ) + 1) ^ β) = ((k : ℝ) + 1) ^ (β / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hbase.le]
      ring_nf
    have hsqrt : √(sgdSampleScale c₂ β k) = √c₂ * ((k : ℝ) + 1) ^ (β / 2) := by
      rw [sgdSampleScale_apply, Real.sqrt_mul hc₂.le, hsqrt_pow]
    have hstep : sgdStepSize c₁ α k = c₁ / ((k : ℝ) + 1) ^ α := by
      rw [sgdStepSize_eq_polyStepSize, ProbabilityTheory.polyStepSize_apply]
    rw [hstep, hsqrt, ProbabilityTheory.polyStepSize_apply, div_div,
      show ((k : ℝ) + 1) ^ α * (√c₂ * ((k : ℝ) + 1) ^ (β / 2)) =
        √c₂ * (((k : ℝ) + 1) ^ α * ((k : ℝ) + 1) ^ (β / 2)) by ring,
      ← Real.rpow_add hbase, ← div_div]
  have hsum : Summable (ProbabilityTheory.polyStepSize (c₁ / √c₂) 1 (α + β / 2)) :=
    (ProbabilityTheory.summable_polyStepSize_iff
      (div_pos hc₁ (Real.sqrt_pos.mpr hc₂)) one_pos).mpr (by linarith)
  refine Summable.of_nonneg_of_le
    (fun k ↦ div_nonneg (sgdStepSize_pos hc₁ α k).le (Real.sqrt_nonneg _))
    (fun k ↦ ?_) hsum
  rw [← hpoly_eq k]
  exact div_le_div_of_nonneg_left (sgdStepSize_pos hc₁ α k).le
    (Real.sqrt_pos.mpr (sgdSampleScale_pos hc₂ β k)) (Real.sqrt_le_sqrt (hnStep k))

/-- Specialization of `summable_sgdStepSize_div_sqrt` to the canonical integer sample schedule
`sgdSampleCount c₂ β`. -/
theorem summable_sgdStepSize_div_sqrt_sgdSampleCount {c₁ α c₂ β : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hβ : 2 * (1 - α) < β) :
    Summable (fun k : ℕ ↦ sgdStepSize c₁ α k / √(sgdSampleCount c₂ β k : ℝ)) :=
  summable_sgdStepSize_div_sqrt hc₁ hc₂ hβ (sgdSampleScale_le_sgdSampleCount c₂ β)

/-- Plug-in total objective gradient estimate
$\widehat{G} = g(\lambda; \hat{\theta}) + \kappa'(\lambda)$. -/
def sgdEstGrad {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (κ' : ℝ → ℝ)
    (lam : ℝ) (θHat : EuclideanSpace ℝ (Fin d)) : ℝ :=
  g lam θHat + κ' lam

/-- Unapplied characterization of `sgdEstGrad`. -/
theorem sgdEstGrad_def {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (κ' : ℝ → ℝ) :
    sgdEstGrad g κ' = fun lam θHat ↦ g lam θHat + κ' lam := by
  rfl

/-- Pointwise evaluation of `sgdEstGrad`. -/
@[simp]
theorem sgdEstGrad_apply {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (κ' : ℝ → ℝ)
    (lam : ℝ) (θHat : EuclideanSpace ℝ (Fin d)) :
    sgdEstGrad g κ' lam θHat = g lam θHat + κ' lam := by
  rfl

/-- One projected SGD update step
$\Pi_{\mathcal{L}}[\lambda - \gamma \{g(\lambda; \hat{\theta}) + \kappa'(\lambda)\}]$. -/
def sgdStep {d : ℕ} (lamMin lamMax : ℝ) (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (κ' : ℝ → ℝ)
    (γ lam : ℝ) (θHat : EuclideanSpace ℝ (Fin d)) : ℝ :=
  projAllowable lamMin lamMax (lam - γ * sgdEstGrad g κ' lam θHat)

/-- Unapplied characterization of `sgdStep`. -/
theorem sgdStep_def {d : ℕ} (lamMin lamMax : ℝ) (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (κ' : ℝ → ℝ) (γ : ℝ) :
    sgdStep lamMin lamMax g κ' γ =
      fun lam θHat ↦ projAllowable lamMin lamMax (lam - γ * sgdEstGrad g κ' lam θHat) := by
  rfl

/-- Pointwise evaluation of `sgdStep`. -/
@[simp]
theorem sgdStep_apply {d : ℕ} (lamMin lamMax : ℝ) (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (κ' : ℝ → ℝ) (γ lam : ℝ) (θHat : EuclideanSpace ℝ (Fin d)) :
    sgdStep lamMin lamMax g κ' γ lam θHat =
      projAllowable lamMin lamMax (lam - γ * sgdEstGrad g κ' lam θHat) := by
  rfl

/-- Exact bridge identifying `sgdStep` with `ProbabilityTheory.projIccRobbinsMonroStep`. -/
theorem sgdStep_eq_projIccRobbinsMonroStep {d : ℕ} (lamMin lamMax : ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (κ' : ℝ → ℝ) (γ lam : ℝ)
    (θHat : EuclideanSpace ℝ (Fin d)) :
    sgdStep lamMin lamMax g κ' γ lam θHat =
      ProbabilityTheory.projIccRobbinsMonroStep lamMin lamMax γ lam
        (sgdEstGrad g κ' lam θHat) := by
  rw [sgdStep_apply, projAllowable_eq_projIcc, ProbabilityTheory.projIccRobbinsMonroStep_apply]

/-- Feasibility of every projected SGD step whenever $\lambda_{\min} \le \lambda_{\max}$. -/
theorem sgdStep_mem_allowableInterval {d : ℕ} {lamMin lamMax : ℝ} (h : lamMin ≤ lamMax)
    (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (κ' : ℝ → ℝ) (γ lam : ℝ)
    (θHat : EuclideanSpace ℝ (Fin d)) :
    sgdStep lamMin lamMax g κ' γ lam θHat ∈ allowableInterval lamMin lamMax :=
  projAllowable_mem_allowableInterval h _

/-- Gradient estimation error $B = g(\lambda; \theta_\lambda) - g(\lambda; \hat{\theta})$ between
the true structural gradient and the plug-in estimate. -/
def sgdGradBias {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ℝ → EuclideanSpace ℝ (Fin d)) (lam : ℝ) (θHat : EuclideanSpace ℝ (Fin d)) : ℝ :=
  g lam (θ lam) - g lam θHat

/-- Unapplied characterization of `sgdGradBias`. -/
theorem sgdGradBias_def {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ℝ → EuclideanSpace ℝ (Fin d)) :
    sgdGradBias g θ = fun lam θHat ↦ g lam (θ lam) - g lam θHat := by
  rfl

/-- Pointwise evaluation of `sgdGradBias`. -/
@[simp]
theorem sgdGradBias_apply {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ℝ → EuclideanSpace ℝ (Fin d)) (lam : ℝ) (θHat : EuclideanSpace ℝ (Fin d)) :
    sgdGradBias g θ lam θHat = g lam (θ lam) - g lam θHat := by
  rfl

/-- Cancellation of $\kappa'(\lambda)$ between the true stationary objective gradient and
`sgdEstGrad`. -/
theorem stationaryGrad_sub_sgdEstGrad {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (κ' : ℝ → ℝ) (θ : ℝ → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (θHat : EuclideanSpace ℝ (Fin d)) :
    (g lam (θ lam) + κ' lam) - sgdEstGrad g κ' lam θHat = sgdGradBias g θ lam θHat := by
  simp only [sgdEstGrad_apply, sgdGradBias_apply]
  ring

/-- Boundary projection residual
$Y = \Pi_{\mathcal{L}}[\lambda - \gamma \widehat{G}] - (\lambda - \gamma \widehat{G})$ of a
projected SGD update. -/
def sgdProjResidual {d : ℕ} (lamMin lamMax : ℝ) (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (κ' : ℝ → ℝ) (γ lam : ℝ) (θHat : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sgdStep lamMin lamMax g κ' γ lam θHat - (lam - γ * sgdEstGrad g κ' lam θHat)

/-- Unapplied characterization of `sgdProjResidual`. -/
theorem sgdProjResidual_def {d : ℕ} (lamMin lamMax : ℝ) (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (κ' : ℝ → ℝ) (γ : ℝ) :
    sgdProjResidual lamMin lamMax g κ' γ = fun lam θHat ↦
      sgdStep lamMin lamMax g κ' γ lam θHat - (lam - γ * sgdEstGrad g κ' lam θHat) := by
  rfl

/-- Pointwise evaluation of `sgdProjResidual`. -/
@[simp]
theorem sgdProjResidual_apply {d : ℕ} (lamMin lamMax : ℝ) (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (κ' : ℝ → ℝ) (γ lam : ℝ) (θHat : EuclideanSpace ℝ (Fin d)) :
    sgdProjResidual lamMin lamMax g κ' γ lam θHat =
      sgdStep lamMin lamMax g κ' γ lam θHat - (lam - γ * sgdEstGrad g κ' lam θHat) := by
  rfl

/-- Exact bridge identifying `sgdProjResidual` with
`ProbabilityTheory.projIccRobbinsMonroResidual`. -/
theorem sgdProjResidual_eq_projIccRobbinsMonroResidual {d : ℕ} (lamMin lamMax : ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (κ' : ℝ → ℝ) (γ lam : ℝ)
    (θHat : EuclideanSpace ℝ (Fin d)) :
    sgdProjResidual lamMin lamMax g κ' γ lam θHat =
      ProbabilityTheory.projIccRobbinsMonroResidual lamMin lamMax γ lam
        (sgdEstGrad g κ' lam θHat) := by
  rw [sgdProjResidual_apply, sgdStep_eq_projIccRobbinsMonroStep,
    ProbabilityTheory.projIccRobbinsMonroResidual_apply,
    ProbabilityTheory.projIccRobbinsMonroStep_apply]

/-- Exact Kushner–Yin drift, estimation-bias, and boundary-projection decomposition of one
projected SGD update step. -/
theorem sgdStep_eq_add_residual {d : ℕ} (lamMin lamMax : ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (κ' : ℝ → ℝ)
    (θ : ℝ → EuclideanSpace ℝ (Fin d)) (γ lam : ℝ) (θHat : EuclideanSpace ℝ (Fin d)) :
    sgdStep lamMin lamMax g κ' γ lam θHat =
      lam - γ * (g lam (θ lam) + κ' lam) + γ * sgdGradBias g θ lam θHat +
        sgdProjResidual lamMin lamMax g κ' γ lam θHat := by
  rw [sgdStep_eq_projIccRobbinsMonroStep, sgdProjResidual_eq_projIccRobbinsMonroResidual,
    ← stationaryGrad_sub_sgdEstGrad g κ' θ lam θHat]
  exact ProbabilityTheory.projIccRobbinsMonroStep_eq_add_residual lamMin lamMax
    (fun x ↦ g x (θ x) + κ' x) γ lam (sgdEstGrad g κ' lam θHat)

/-- Conditional absolute mean gradient bias
$b^{\langle k \rangle}(\omega) = |\mathbb{E}[B^{\langle k \rangle} \mid \mathcal{F}_k](\omega)|$. -/
noncomputable def sgdAbsMeanBias {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ → EuclideanSpace ℝ (Fin d))
    (lamStep : ℕ → Ω → ℝ) (θHat : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : Ω) : ℝ :=
  |P[fun ω' ↦ sgdGradBias g θ (lamStep k ω') (θHat k ω') | ℱ k] ω|

/-- Unapplied characterization of `sgdAbsMeanBias`. -/
theorem sgdAbsMeanBias_def {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ → EuclideanSpace ℝ (Fin d))
    (lamStep : ℕ → Ω → ℝ) (θHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    sgdAbsMeanBias P ℱ g θ lamStep θHat k =
      fun ω ↦ |P[fun ω' ↦ sgdGradBias g θ (lamStep k ω') (θHat k ω') | ℱ k] ω| := by
  rfl

/-- Pointwise evaluation of `sgdAbsMeanBias`. -/
@[simp]
theorem sgdAbsMeanBias_apply {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (θ : ℝ → EuclideanSpace ℝ (Fin d))
    (lamStep : ℕ → Ω → ℝ) (θHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) :
    sgdAbsMeanBias P ℱ g θ lamStep θHat k ω =
      |P[fun ω' ↦ sgdGradBias g θ (lamStep k ω') (θHat k ω') | ℱ k] ω| := by
  rfl

/-! ### Conditional Variance, Mean-Bias Bounds, and Variational Coercivity -/

private lemma continuousOn_comp_stronglyMeasurable {Ω E F : Type*} {m : MeasurableSpace Ω}
    [PseudoMetricSpace E] [TopologicalSpace F]
    {K : Set E} {H : E → F} (hH : ContinuousOn H K) {f : Ω → E} (hf : StronglyMeasurable[m] f)
    (hmem : ∀ ω, f ω ∈ K) :
    StronglyMeasurable[m] (fun ω ↦ H (f ω)) := by
  let fK : Ω → ↥K := fun ω ↦ ⟨f ω, hmem ω⟩
  have hfK : StronglyMeasurable[m] fK :=
    (Embedding.comp_stronglyMeasurable_iff (m := m) Topology.IsEmbedding.subtypeVal).mp hf
  exact (continuousOn_iff_continuous_domRestrict.mp hH).comp_stronglyMeasurable hfK

private lemma continuousOn_aoigrad_of_contDiffOn {d : ℕ} {lamMin lamMax : ℝ} {meanAoI : ℝ → ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {θ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hlam_lt : lamMin < lamMax)
    (hAoI_contDiff : ContDiffOn ℝ 1 meanAoI (allowableInterval lamMin lamMax))
    (hAoI_grad : ∀ lam ∈ allowableInterval lamMin lamMax,
      HasDerivWithinAt meanAoI (g lam (θ lam)) (allowableInterval lamMin lamMax) lam) :
    ContinuousOn (fun lam ↦ g lam (θ lam)) (allowableInterval lamMin lamMax) := by
  have hU : UniqueDiffOn ℝ (allowableInterval lamMin lamMax) :=
    uniqueDiffOn_allowableInterval hlam_lt
  exact (hAoI_contDiff.continuousOn_derivWithin hU le_rfl).congr
    fun lam hlam ↦ ((hAoI_grad lam hlam).derivWithin (hU lam hlam)).symm

section ConvergenceAnalysis

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {lamMin lamMax : ℝ} {meanAoI κ κ' : ℝ → ℝ}
  {g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
  {θ : ℝ → EuclideanSpace ℝ (Fin d)} {lamStar : ℝ}
  {ℱ : Filtration ℕ mΩ} {lamStep : ℕ → Ω → ℝ}
  {θHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {nStep : ℕ → ℕ}

private lemma stronglyMeasurable_sgdGradBias_core
    (hlam_lt : lamMin < lamMax)
    (hAoI_contDiff : ContDiffOn ℝ 1 meanAoI (allowableInterval lamMin lamMax))
    (hAoI_grad : ∀ lam ∈ allowableInterval lamMin lamMax,
      HasDerivWithinAt meanAoI (g lam (θ lam)) (allowableInterval lamMin lamMax) lam)
    (hg_meas : Measurable
      ((allowableInterval lamMin lamMax ×ˢ Θ).domRestrict (Function.uncurry g)))
    (hlamStep_meas : ∀ k, StronglyMeasurable[ℱ k] (lamStep k))
    (hlamStep_mem : ∀ k ω, lamStep k ω ∈ allowableInterval lamMin lamMax)
    (hθHat_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (θHat k))
    (hθHat_mem : ∀ k ω, θHat k ω ∈ Θ) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ sgdGradBias g θ (lamStep k ω) (θHat k ω)) := by
  have hlam_k1 : StronglyMeasurable[ℱ (k + 1)] (lamStep k) :=
    (hlamStep_meas k).mono (ℱ.mono k.le_succ)
  have htrue : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ g (lamStep k ω) (θ (lamStep k ω))) :=
    continuousOn_comp_stronglyMeasurable
      (continuousOn_aoigrad_of_contDiffOn hlam_lt hAoI_contDiff hAoI_grad)
      hlam_k1 (hlamStep_mem k)
  have hpair : Measurable[ℱ (k + 1)]
      (fun ω ↦ (⟨(lamStep k ω, θHat k ω), ⟨hlamStep_mem k ω, hθHat_mem k ω⟩⟩ :
        ↥(allowableInterval lamMin lamMax ×ˢ Θ))) :=
    (hlam_k1.measurable.prodMk (hθHat_meas k).measurable).subtype_mk
  have hest : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ g (lamStep k ω) (θHat k ω)) :=
    (hg_meas.comp hpair).stronglyMeasurable
  exact htrue.sub hest

private lemma memLp_two_and_condExp_sq_sgdGradBias_core
    (hlam_lt : lamMin < lamMax)
    (hAoI_contDiff : ContDiffOn ℝ 1 meanAoI (allowableInterval lamMin lamMax))
    (hθ_mem : ∀ lam ∈ allowableInterval lamMin lamMax, θ lam ∈ Θ)
    (hAoI_grad : ∀ lam ∈ allowableInterval lamMin lamMax,
      HasDerivWithinAt meanAoI (g lam (θ lam)) (allowableInterval lamMin lamMax) lam)
    (hg_meas : Measurable
      ((allowableInterval lamMin lamMax ×ˢ Θ).domRestrict (Function.uncurry g)))
    {C₁ C₂ : ℝ}
    (hC₁ : ∀ lam ∈ allowableInterval lamMin lamMax, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
      |g lam θ₁ - g lam θ₂| ≤ C₁ * ‖θ₁ - θ₂‖)
    (hlamStep_meas : ∀ k, StronglyMeasurable[ℱ k] (lamStep k))
    (hlamStep_mem : ∀ k ω, lamStep k ω ∈ allowableInterval lamMin lamMax)
    (hθHat_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (θHat k))
    (hθHat_mem : ∀ k ω, θHat k ω ∈ Θ)
    (hMSE_int : ∀ k, Integrable (fun ω ↦ ‖θ (lamStep k ω) - θHat k ω‖ ^ 2) P)
    (hMSE : ∀ k,
      P[fun ω ↦ ‖θ (lamStep k ω) - θHat k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ C₂ / (nStep k : ℝ))
    (k : ℕ) :
    MemLp (fun ω ↦ sgdGradBias g θ (lamStep k ω) (θHat k ω)) 2 P ∧
      P[fun ω ↦ (sgdGradBias g θ (lamStep k ω) (θHat k ω)) ^ 2 | ℱ k] ≤ᵐ[P]
        fun _ ↦ C₁ ^ 2 * C₂ / (nStep k : ℝ) := by
  have hsm : StronglyMeasurable (fun ω ↦ sgdGradBias g θ (lamStep k ω) (θHat k ω)) :=
    (stronglyMeasurable_sgdGradBias_core hlam_lt hAoI_contDiff hAoI_grad hg_meas
      hlamStep_meas hlamStep_mem hθHat_meas hθHat_mem k).mono (ℱ.le (k + 1))
  have hpt : ∀ ω, (sgdGradBias g θ (lamStep k ω) (θHat k ω)) ^ 2 ≤
      C₁ ^ 2 * ‖θ (lamStep k ω) - θHat k ω‖ ^ 2 := fun ω ↦ by
    have hlip := hC₁ (lamStep k ω) (hlamStep_mem k ω) (θ (lamStep k ω))
      (hθ_mem _ (hlamStep_mem k ω)) (θHat k ω) (hθHat_mem k ω)
    simpa only [sgdGradBias_apply, sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hlip 2
  have hint_rhs : Integrable (fun ω ↦ C₁ ^ 2 * ‖θ (lamStep k ω) - θHat k ω‖ ^ 2) P :=
    (hMSE_int k).const_mul (C₁ ^ 2)
  have hint_sq : Integrable (fun ω ↦ (sgdGradBias g θ (lamStep k ω) (θHat k ω)) ^ 2) P :=
    hint_rhs.mono' (hsm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hpt ω)
  have hL2 : MemLp (fun ω ↦ sgdGradBias g θ (lamStep k ω) (θHat k ω)) 2 P :=
    (memLp_two_iff_integrable_sq hsm.aestronglyMeasurable).mpr hint_sq
  have hmono := condExp_mono (m := ℱ k) hint_sq hint_rhs (Eventually.of_forall hpt)
  have hsmul : P[fun ω ↦ C₁ ^ 2 * ‖θ (lamStep k ω) - θHat k ω‖ ^ 2 | ℱ k] =ᵐ[P]
      (C₁ ^ 2) • P[fun ω ↦ ‖θ (lamStep k ω) - θHat k ω‖ ^ 2 | ℱ k] := by
    rw [show (fun ω ↦ C₁ ^ 2 * ‖θ (lamStep k ω) - θHat k ω‖ ^ 2) =
      (C₁ ^ 2) • fun ω ↦ ‖θ (lamStep k ω) - θHat k ω‖ ^ 2 by ext; simp [smul_eq_mul]]
    exact condExp_smul (C₁ ^ 2) _ (ℱ k)
  refine ⟨hL2, ?_⟩
  filter_upwards [hmono, hsmul, hMSE k] with ω hm hs hmse
  simp only [Pi.smul_apply, smul_eq_mul] at hs
  calc P[fun ω' ↦ (sgdGradBias g θ (lamStep k ω') (θHat k ω')) ^ 2 | ℱ k] ω
      ≤ C₁ ^ 2 * P[fun ω' ↦ ‖θ (lamStep k ω') - θHat k ω'‖ ^ 2 | ℱ k] ω := hm.trans_eq hs
    _ ≤ C₁ ^ 2 * (C₂ / (nStep k : ℝ)) := mul_le_mul_of_nonneg_left hmse (sq_nonneg C₁)
    _ = C₁ ^ 2 * C₂ / (nStep k : ℝ) := (mul_div_assoc (C₁ ^ 2) C₂ _).symm

/-- Under `RegularityAssumptions`, the gradient estimation error $B^{\langle k \rangle}$ belongs
to $L^2(P)$ at every decision epoch $k$. -/
theorem memLp_two_sgdGradBias
    (h : RegularityAssumptions d P lamMin lamMax meanAoI κ κ' g Θ θ lamStar
      ℱ lamStep θHat nStep)
    (k : ℕ) :
    MemLp (fun ω ↦ sgdGradBias g θ (lamStep k ω) (θHat k ω)) 2 P :=
  (memLp_two_and_condExp_sq_sgdGradBias_core h.hlam_lt h.hAoI_contDiff h.hθ_mem h.hAoI_grad
    h.hg_meas h.hLips.choose_spec.2 h.hlamStep_meas h.hlamStep_mem h.hθHat_meas h.hθHat_mem
    h.hMSE_int h.hMSE.choose_spec.2 k).1

/-- Conditional variance bound for the gradient estimation error: under `RegularityAssumptions`,
there exist $C_1 > 0$ and $C_2 > 0$ such that
$\mathbb{E}[(B^{\langle k \rangle})^2 \mid \mathcal{F}_k] \le C_1^2 C_2 / n^{\langle k \rangle}
\le C_1^2 C_2$ almost everywhere for every epoch $k$. -/
theorem condExp_sgdGradBias_sq_le
    (h : RegularityAssumptions d P lamMin lamMax meanAoI κ κ' g Θ θ lamStar
      ℱ lamStep θHat nStep) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ k,
      (P[fun ω ↦ (sgdGradBias g θ (lamStep k ω) (θHat k ω)) ^ 2 | ℱ k] ≤ᵐ[P]
        fun _ ↦ C₁ ^ 2 * C₂ / (nStep k : ℝ)) ∧
      (P[fun ω ↦ (sgdGradBias g θ (lamStep k ω) (θHat k ω)) ^ 2 | ℱ k] ≤ᵐ[P]
        fun _ ↦ C₁ ^ 2 * C₂) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := h.hLips
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := h.hMSE
  refine ⟨C₁, hC₁_pos, C₂, hC₂_pos, fun k ↦ ?_⟩
  have hrate := (memLp_two_and_condExp_sq_sgdGradBias_core h.hlam_lt h.hAoI_contDiff h.hθ_mem
    h.hAoI_grad h.hg_meas hC₁ h.hlamStep_meas h.hlamStep_mem h.hθHat_meas h.hθHat_mem
    h.hMSE_int hC₂ k).2
  refine ⟨hrate, hrate.trans (Eventually.of_forall fun _ ↦ ?_)⟩
  exact div_le_self (by positivity) (Nat.one_le_cast.mpr (h.hnStep_pos k))

/-- Conditional Cauchy–Schwarz bound on the absolute mean bias: under `RegularityAssumptions`,
there exist $C_1 > 0$ and $C_2 > 0$ such that
$b^{\langle k \rangle} \le C_1 \sqrt{C_2} / \sqrt{n^{\langle k \rangle}}$ almost everywhere for
every epoch $k$. -/
theorem sgdAbsMeanBias_ae_le
    (h : RegularityAssumptions d P lamMin lamMax meanAoI κ κ' g Θ θ lamStar
      ℱ lamStep θHat nStep) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ k,
      sgdAbsMeanBias P ℱ g θ lamStep θHat k ≤ᵐ[P]
        fun _ ↦ C₁ * √C₂ / √(nStep k : ℝ) := by
  obtain ⟨C₁, hC₁_pos, C₂, hC₂_pos, hsq⟩ := condExp_sgdGradBias_sq_le h
  refine ⟨C₁, hC₁_pos, C₂, hC₂_pos, fun k ↦ ?_⟩
  have hcs := ProbabilityTheory.abs_condExp_le_div_sqrt_of_condExp_sq_le
    (by positivity : 0 ≤ C₁ ^ 2 * C₂) (memLp_two_sgdGradBias h k) (hsq k).1
  have hsqrt : √(C₁ ^ 2 * C₂) = C₁ * √C₂ := by
    rw [Real.sqrt_mul (sq_nonneg C₁), Real.sqrt_sq hC₁_pos.le]
  simpa only [sgdAbsMeanBias_def, hsqrt] using hcs

/-- Almost-sure summability $\sum_k \gamma^{\langle k \rangle} b^{\langle k \rangle} < \infty$
whenever $\gamma^{\langle k \rangle} \ge 0$ and
$\sum_k \gamma^{\langle k \rangle} / \sqrt{n^{\langle k \rangle}} < \infty$. -/
theorem ae_summable_stepSize_mul_sgdAbsMeanBias {γ : ℕ → ℝ}
    (h : RegularityAssumptions d P lamMin lamMax meanAoI κ κ' g Θ θ lamStar
      ℱ lamStep θHat nStep)
    (hγ : ∀ k, 0 ≤ γ k) (hSum : Summable (fun k ↦ γ k / √(nStep k : ℝ))) :
    ∀ᵐ ω ∂P, Summable (fun k ↦ γ k * sgdAbsMeanBias P ℱ g θ lamStep θHat k ω) := by
  obtain ⟨C₁, _, C₂, _, hbias⟩ := sgdAbsMeanBias_ae_le h
  filter_upwards [ae_all_iff.mpr hbias] with ω hω
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (hγ k) (abs_nonneg _))
    (fun k ↦ ?_) (hSum.mul_left (C₁ * √C₂))
  calc γ k * sgdAbsMeanBias P ℱ g θ lamStep θHat k ω
      ≤ γ k * (C₁ * √C₂ / √(nStep k : ℝ)) := mul_le_mul_of_nonneg_left (hω k) (hγ k)
    _ = C₁ * √C₂ * (γ k / √(nStep k : ℝ)) := by ring

/-- Under `RegularityAssumptions`, the stationary total-cost gradient
$\lambda \mapsto g(\lambda; \theta_\lambda) + \kappa'(\lambda)$ is continuous on
$\mathcal{L} = [\lambda_{\min}, \lambda_{\max}]$. -/
theorem RegularityAssumptions.continuousOn_stationaryGrad
    (h : RegularityAssumptions d P lamMin lamMax meanAoI κ κ' g Θ θ lamStar
      ℱ lamStep θHat nStep) :
    ContinuousOn (fun lam ↦ g lam (θ lam) + κ' lam) (allowableInterval lamMin lamMax) := by
  have hconv : ConvexOn ℝ (Set.Icc lamMin lamMax) κ := by
    simpa only [← allowableInterval_eq_Icc] using h.hκ_conv
  have hderiv : ∀ x ∈ Set.Icc lamMin lamMax,
      HasDerivWithinAt κ (κ' x) (Set.Icc lamMin lamMax) x := by
    simpa only [← allowableInterval_eq_Icc] using h.hκ_deriv
  have hκ' : ContinuousOn κ' (allowableInterval lamMin lamMax) := by
    rw [allowableInterval_eq_Icc]
    exact (ProbabilityTheory.monotoneOn_and_continuousOn_deriv_of_convexOn_Icc hconv hderiv).2
  exact h.continuousOn_aoigrad.add hκ'

/-- Under `RegularityAssumptions`, global optimality of $\lambda_*$ for
`stationaryObjective meanAoI κ` on $\mathcal{L}$ is equivalent to strict variational coercivity
$(\lambda - \lambda_*) (g(\lambda; \theta_\lambda) + \kappa'(\lambda)) > 0$ for all
$\lambda \in \mathcal{L} \setminus \{\lambda_*\}$. -/
theorem RegularityAssumptions.isMinOn_iff_coercive
    (h : RegularityAssumptions d P lamMin lamMax meanAoI κ κ' g Θ θ lamStar
      ℱ lamStep θHat nStep) :
    IsMinOn (stationaryObjective meanAoI κ) (allowableInterval lamMin lamMax) lamStar ↔
      ∀ lam ∈ allowableInterval lamMin lamMax, lam ≠ lamStar →
        0 < (lam - lamStar) * (g lam (θ lam) + κ' lam) := by
  have hcont : ContinuousOn (fun lam ↦ g lam (θ lam) + κ' lam) (Set.Icc lamMin lamMax) := by
    simpa only [← allowableInterval_eq_Icc] using h.continuousOn_stationaryGrad
  have hderiv : ∀ x ∈ Set.Icc lamMin lamMax,
      HasDerivWithinAt (stationaryObjective meanAoI κ) (g x (θ x) + κ' x)
        (Set.Icc lamMin lamMax) x := by
    intro x hx
    rw [← allowableInterval_eq_Icc] at hx ⊢
    exact h.hasDerivWithinAt_stationaryObjective hx
  have hxStar : lamStar ∈ Set.Icc lamMin lamMax := by
    simpa only [← allowableInterval_eq_Icc] using h.hlamStar_mem
  have huniq : ∀ x ∈ Set.Icc lamMin lamMax, g x (θ x) + κ' x = 0 → x = lamStar := by
    simpa only [← allowableInterval_eq_Icc] using h.hlamStar_unique
  simpa only [allowableInterval_eq_Icc] using
    ProbabilityTheory.isMinOn_iff_pos_mul_deriv_of_unique_zero_Icc hcont hderiv hxStar huniq

/-! ### Almost-Sure Convergence of Projected SGD -/

/-- Almost-sure convergence of projected SGD under general Robbins–Monro step-size and sample-size
schedules satisfying $\sum_k \gamma^{\langle k \rangle} = \infty$,
$\sum_k (\gamma^{\langle k \rangle})^2 < \infty$, and
$\sum_k \gamma^{\langle k \rangle} / \sqrt{n^{\langle k \rangle}} < \infty$. -/
theorem thm_SGD_convergence_general [IsProbabilityMeasure P] {γ : ℕ → ℝ}
    (hReg : RegularityAssumptions d P lamMin lamMax meanAoI κ κ' g Θ θ lamStar
      ℱ lamStep θHat nStep)
    (hMin : IsMinOn (stationaryObjective meanAoI κ) (allowableInterval lamMin lamMax) lamStar)
    (hγ : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    (hSum : Summable (fun k ↦ γ k / √(nStep k : ℝ)))
    (hIter : ∀ k, lamStep (k + 1) =ᵐ[P]
      fun ω ↦ sgdStep lamMin lamMax g κ' (γ k) (lamStep k ω) (θHat k ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ lamStep k ω) atTop (𝓝 lamStar) := by
  obtain ⟨C₁, hC₁_pos, C₂, hC₂_pos, hMSE_bd⟩ := condExp_sgdGradBias_sq_le hReg
  have hxStar : lamStar ∈ Set.Icc lamMin lamMax := by
    simpa only [← allowableInterval_eq_Icc] using hReg.hlamStar_mem
  have hH_cont : ContinuousOn (fun lam ↦ g lam (θ lam) + κ' lam) (Set.Icc lamMin lamMax) := by
    simpa only [← allowableInterval_eq_Icc] using hReg.continuousOn_stationaryGrad
  have hcoerc : ∀ x ∈ Set.Icc lamMin lamMax, x ≠ lamStar →
      0 < (x - lamStar) * (g x (θ x) + κ' x) := by
    simpa only [← allowableInterval_eq_Icc] using hReg.isMinOn_iff_coercive.mp hMin
  have hX0 : ∀ᵐ ω ∂P, lamStep 0 ω ∈ Set.Icc lamMin lamMax := by
    refine Eventually.of_forall fun ω ↦ ?_
    simpa only [← allowableInterval_eq_Icc] using hReg.hlamStep_mem 0 ω
  have hstep : ∀ k, lamStep (k + 1) =ᵐ[P] fun ω ↦
      ProbabilityTheory.projIccRobbinsMonroStep lamMin lamMax (γ k) (lamStep k ω)
        (sgdEstGrad g κ' (lamStep k ω) (θHat k ω)) := fun k ↦
    (hIter k).trans (Eventually.of_forall fun ω ↦
      sgdStep_eq_projIccRobbinsMonroStep lamMin lamMax g κ' (γ k) (lamStep k ω) (θHat k ω))
  have hB_L2 : ∀ k,
      MemLp (fun ω ↦ (g (lamStep k ω) (θ (lamStep k ω)) + κ' (lamStep k ω)) -
        sgdEstGrad g κ' (lamStep k ω) (θHat k ω)) 2 P := fun k ↦ by
    simpa only [stationaryGrad_sub_sgdEstGrad] using memLp_two_sgdGradBias hReg k
  have hMSE' : ∀ k,
      P[fun ω ↦ ((g (lamStep k ω) (θ (lamStep k ω)) + κ' (lamStep k ω)) -
        sgdEstGrad g κ' (lamStep k ω) (θHat k ω)) ^ 2 | ℱ k] ≤ᵐ[P]
          fun _ ↦ (C₁ ^ 2 * C₂) / (nStep k : ℝ) := fun k ↦ by
    simpa only [stationaryGrad_sub_sgdEstGrad] using (hMSE_bd k).1
  exact (ProbabilityTheory.ae_tendsto_projIccRobbinsMonro_of_condMSE
    hReg.hlam_lt.le hxStar (by positivity) one_pos
    (fun k ↦ Nat.one_le_cast.mpr (hReg.hnStep_pos k))
    hH_cont hcoerc hγ hSum hReg.hlamStep_meas hX0 hstep hB_L2 hMSE').2.2

/-- Almost-sure convergence $\lambda^{\langle k \rangle} \to \lambda_*$ of the structure-aware
projected SGD algorithm under polynomial step sizes $\gamma^{\langle k \rangle} =
c_1 (k + 1)^{-\alpha}$ ($c_1 > 0$, $\alpha \in (1/2, 1]$) and integer sample counts
$n^{\langle k \rangle} \ge c_2 (k + 1)^\beta$ ($c_2 > 0$, $\beta > 2(1 - \alpha)$). -/
theorem thm_SGD_convergence_2 [IsProbabilityMeasure P] {c₁ α c₂ β : ℝ}
    (hReg : RegularityAssumptions d P lamMin lamMax meanAoI κ κ' g Θ θ lamStar
      ℱ lamStep θHat nStep)
    (hMin : IsMinOn (stationaryObjective meanAoI κ) (allowableInterval lamMin lamMax) lamStar)
    (hc₁ : 0 < c₁) (hα_gt : 1 / 2 < α) (hα_le : α ≤ 1)
    (hc₂ : 0 < c₂) (hβ : 2 * (1 - α) < β)
    (hnStep : ∀ k, sgdSampleScale c₂ β k ≤ (nStep k : ℝ))
    (hIter : ∀ k, lamStep (k + 1) =ᵐ[P]
      fun ω ↦ sgdStep lamMin lamMax g κ' (sgdStepSize c₁ α k) (lamStep k ω) (θHat k ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ lamStep k ω) atTop (𝓝 lamStar) :=
  thm_SGD_convergence_general hReg hMin
    (isRobbinsMonroStepSize_sgdStepSize hc₁ hα_gt hα_le)
    (summable_sgdStepSize_div_sqrt hc₁ hc₂ hβ hnStep) hIter

/-- Direct specialization of `thm_SGD_convergence_2` to the integer sample-count schedule
`nStep = sgdSampleCount c₂ β`. -/
theorem thm_SGD_convergence_2_sgdSampleCount [IsProbabilityMeasure P] {c₁ α c₂ β : ℝ}
    (hReg : RegularityAssumptions d P lamMin lamMax meanAoI κ κ' g Θ θ lamStar
      ℱ lamStep θHat (sgdSampleCount c₂ β))
    (hMin : IsMinOn (stationaryObjective meanAoI κ) (allowableInterval lamMin lamMax) lamStar)
    (hc₁ : 0 < c₁) (hα_gt : 1 / 2 < α) (hα_le : α ≤ 1)
    (hc₂ : 0 < c₂) (hβ : 2 * (1 - α) < β)
    (hIter : ∀ k, lamStep (k + 1) =ᵐ[P]
      fun ω ↦ sgdStep lamMin lamMax g κ' (sgdStepSize c₁ α k) (lamStep k ω) (θHat k ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ lamStep k ω) atTop (𝓝 lamStar) :=
  thm_SGD_convergence_2 hReg hMin hc₁ hα_gt hα_le hc₂ hβ
    (sgdSampleScale_le_sgdSampleCount c₂ β) hIter

/-- Existence and uniqueness of the constrained global minimizer $\lambda_* \in \mathcal{L}$ of
`stationaryObjective meanAoI κ` whenever $\mathbb{E}_\lambda[A]$ is strictly convex and
continuous and $\kappa$ is convex and differentiable on $\mathcal{L} = [\lambda_{\min},
\lambda_{\max}]$ with $\lambda_{\min} \le \lambda_{\max}$. -/
theorem existsUnique_isMinOn_stationaryObjective_of_strictConvexOn
    (hlam_le : lamMin ≤ lamMax)
    (hAoI_cont : ContinuousOn meanAoI (allowableInterval lamMin lamMax))
    (hAoI_strictConv : StrictConvexOn ℝ (allowableInterval lamMin lamMax) meanAoI)
    (hκ_conv : ConvexOn ℝ (allowableInterval lamMin lamMax) κ)
    (hκ_deriv : ∀ lam ∈ allowableInterval lamMin lamMax,
      HasDerivWithinAt κ (κ' lam) (allowableInterval lamMin lamMax) lam) :
    ∃! lamStar, lamStar ∈ allowableInterval lamMin lamMax ∧
      IsMinOn (stationaryObjective meanAoI κ) (allowableInterval lamMin lamMax) lamStar := by
  let L := allowableInterval lamMin lamMax
  let F := stationaryObjective meanAoI κ
  have hκ_cont : ContinuousOn κ L := fun lam hlam ↦ (hκ_deriv lam hlam).continuousWithinAt
  have hF_cont : ContinuousOn F L := by
    dsimp only [F]
    rw [stationaryObjective_def]
    exact hAoI_cont.add hκ_cont
  have hF_sconv : StrictConvexOn ℝ L F := by
    dsimp only [F]
    rw [stationaryObjective_def]
    exact hAoI_strictConv.add_convexOn hκ_conv
  obtain ⟨x₀, hmem, hmin⟩ :=
    (isCompact_allowableInterval lamMin lamMax).exists_isMinOn
      (nonempty_allowableInterval hlam_le) hF_cont
  refine ⟨x₀, ⟨hmem, hmin⟩, fun y ⟨hy_mem, hy_min⟩ ↦ ?_⟩
  by_contra hne
  have hmid_mem : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x₀ ∈ L :=
    (convex_allowableInterval lamMin lamMax) hy_mem hmem (by norm_num) (by norm_num) (by norm_num)
  have hstrict : F ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x₀) <
      (1 / 2 : ℝ) * F y + (1 / 2 : ℝ) * F x₀ :=
    hF_sconv.2 hy_mem hmem hne (by norm_num) (by norm_num) (by norm_num)
  have hle_y : F x₀ ≤ F ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x₀) := hmin hmid_mem
  have hle_eq : F y ≤ F x₀ := hy_min hmem
  simp only [smul_eq_mul] at hstrict hle_y
  linarith

/-- Almost-sure convergence $\lambda^{\langle k \rangle} \to \lambda_*$ when the stationary mean
AoI is strictly convex on $\mathcal{L}$, under general Robbins–Monro step sizes and summable
bias weights, without requiring $g(\lambda_*; \theta_{\lambda_*}) + \kappa'(\lambda_*) = 0$
(covering both interior and boundary minimizers). -/
theorem thm_SGD_convergence_general_of_strictConvexOn [IsProbabilityMeasure P] {γ : ℕ → ℝ}
    (hlam_lt : lamMin < lamMax)
    (hκ_conv : ConvexOn ℝ (allowableInterval lamMin lamMax) κ)
    (hκ_deriv : ∀ lam ∈ allowableInterval lamMin lamMax,
      HasDerivWithinAt κ (κ' lam) (allowableInterval lamMin lamMax) lam)
    (hAoI_contDiff : ContDiffOn ℝ 1 meanAoI (allowableInterval lamMin lamMax))
    (hAoI_strictConv : StrictConvexOn ℝ (allowableInterval lamMin lamMax) meanAoI)
    (hθ_mem : ∀ lam ∈ allowableInterval lamMin lamMax, θ lam ∈ Θ)
    (hAoI_grad : ∀ lam ∈ allowableInterval lamMin lamMax,
      HasDerivWithinAt meanAoI (g lam (θ lam)) (allowableInterval lamMin lamMax) lam)
    (hlamStar_mem : lamStar ∈ allowableInterval lamMin lamMax)
    (hMin : IsMinOn (stationaryObjective meanAoI κ) (allowableInterval lamMin lamMax) lamStar)
    (hg_meas : Measurable
      ((allowableInterval lamMin lamMax ×ˢ Θ).domRestrict (Function.uncurry g)))
    (hLips : ∃ C₁ > 0, ∀ lam ∈ allowableInterval lamMin lamMax, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
      |g lam θ₁ - g lam θ₂| ≤ C₁ * ‖θ₁ - θ₂‖)
    (hlamStep_meas : ∀ k, StronglyMeasurable[ℱ k] (lamStep k))
    (hlamStep_mem : ∀ k ω, lamStep k ω ∈ allowableInterval lamMin lamMax)
    (hθHat_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (θHat k))
    (hθHat_mem : ∀ k ω, θHat k ω ∈ Θ)
    (hnStep_pos : ∀ k, 0 < nStep k)
    (hMSE_int : ∀ k, Integrable (fun ω ↦ ‖θ (lamStep k ω) - θHat k ω‖ ^ 2) P)
    (hMSE : ∃ C₂ > 0, ∀ k,
      P[fun ω ↦ ‖θ (lamStep k ω) - θHat k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ C₂ / (nStep k : ℝ))
    (hγ : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    (hSum : Summable (fun k ↦ γ k / √(nStep k : ℝ)))
    (hIter : ∀ k, lamStep (k + 1) =ᵐ[P]
      fun ω ↦ sgdStep lamMin lamMax g κ' (γ k) (lamStep k ω) (θHat k ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ lamStep k ω) atTop (𝓝 lamStar) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hLips
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := hMSE
  have hcore := fun k ↦ memLp_two_and_condExp_sq_sgdGradBias_core hlam_lt hAoI_contDiff hθ_mem
    hAoI_grad hg_meas hC₁ hlamStep_meas hlamStep_mem hθHat_meas hθHat_mem hMSE_int hC₂ k
  have hκ_conv_Icc : ConvexOn ℝ (Set.Icc lamMin lamMax) κ := by
    simpa only [← allowableInterval_eq_Icc] using hκ_conv
  have hκ_deriv_Icc : ∀ x ∈ Set.Icc lamMin lamMax,
      HasDerivWithinAt κ (κ' x) (Set.Icc lamMin lamMax) x := by
    simpa only [← allowableInterval_eq_Icc] using hκ_deriv
  have hAoI_cont_Icc : ContinuousOn (fun lam ↦ g lam (θ lam)) (Set.Icc lamMin lamMax) := by
    simpa only [← allowableInterval_eq_Icc] using
      continuousOn_aoigrad_of_contDiffOn hlam_lt hAoI_contDiff hAoI_grad
  have hH_cont : ContinuousOn (fun lam ↦ g lam (θ lam) + κ' lam) (Set.Icc lamMin lamMax) :=
    hAoI_cont_Icc.add
      (ProbabilityTheory.monotoneOn_and_continuousOn_deriv_of_convexOn_Icc
        hκ_conv_Icc hκ_deriv_Icc).2
  have hF_sconv : StrictConvexOn ℝ (Set.Icc lamMin lamMax) (stationaryObjective meanAoI κ) := by
    rw [← allowableInterval_eq_Icc, stationaryObjective_def]
    exact hAoI_strictConv.add_convexOn hκ_conv
  have hF_deriv : ∀ x ∈ Set.Icc lamMin lamMax,
      HasDerivWithinAt (stationaryObjective meanAoI κ) (g x (θ x) + κ' x)
        (Set.Icc lamMin lamMax) x := by
    intro x hx
    rw [← allowableInterval_eq_Icc] at hx ⊢
    exact hasDerivWithinAt_stationaryObjective (hAoI_grad x hx) (hκ_deriv x hx)
  have hxStar : lamStar ∈ Set.Icc lamMin lamMax := by
    simpa only [← allowableInterval_eq_Icc] using hlamStar_mem
  have hMin_Icc : IsMinOn (stationaryObjective meanAoI κ) (Set.Icc lamMin lamMax) lamStar := by
    simpa only [← allowableInterval_eq_Icc] using hMin
  have hcoerc :=
    ProbabilityTheory.pos_mul_deriv_of_strictConvexOn_isMinOn_Icc hF_sconv hF_deriv hxStar hMin_Icc
  have hX0 : ∀ᵐ ω ∂P, lamStep 0 ω ∈ Set.Icc lamMin lamMax := by
    refine Eventually.of_forall fun ω ↦ ?_
    simpa only [← allowableInterval_eq_Icc] using hlamStep_mem 0 ω
  have hstep : ∀ k, lamStep (k + 1) =ᵐ[P] fun ω ↦
      ProbabilityTheory.projIccRobbinsMonroStep lamMin lamMax (γ k) (lamStep k ω)
        (sgdEstGrad g κ' (lamStep k ω) (θHat k ω)) := fun k ↦
    (hIter k).trans (Eventually.of_forall fun ω ↦
      sgdStep_eq_projIccRobbinsMonroStep lamMin lamMax g κ' (γ k) (lamStep k ω) (θHat k ω))
  have hB_L2 : ∀ k,
      MemLp (fun ω ↦ (g (lamStep k ω) (θ (lamStep k ω)) + κ' (lamStep k ω)) -
        sgdEstGrad g κ' (lamStep k ω) (θHat k ω)) 2 P := fun k ↦ by
    simpa only [stationaryGrad_sub_sgdEstGrad] using (hcore k).1
  have hMSE' : ∀ k,
      P[fun ω ↦ ((g (lamStep k ω) (θ (lamStep k ω)) + κ' (lamStep k ω)) -
        sgdEstGrad g κ' (lamStep k ω) (θHat k ω)) ^ 2 | ℱ k] ≤ᵐ[P]
          fun _ ↦ (C₁ ^ 2 * C₂) / (nStep k : ℝ) := fun k ↦ by
    simpa only [stationaryGrad_sub_sgdEstGrad] using (hcore k).2
  exact (ProbabilityTheory.ae_tendsto_projIccRobbinsMonro_of_condMSE
    hlam_lt.le hxStar (by positivity) one_pos
    (fun k ↦ Nat.one_le_cast.mpr (hnStep_pos k))
    hH_cont hcoerc hγ hSum hlamStep_meas hX0 hstep hB_L2 hMSE').2.2

/-- Polynomial-schedule almost-sure convergence $\lambda^{\langle k \rangle} \to \lambda_*$ when
the stationary mean AoI is strictly convex on $\mathcal{L}$, allowing interior or boundary
minimizers $\lambda_* \in \mathcal{L}$ without requiring a vanishing gradient at $\lambda_*$. -/
theorem thm_SGD_convergence_of_strictConvexOn [IsProbabilityMeasure P] {c₁ α c₂ β : ℝ}
    (hlam_lt : lamMin < lamMax)
    (hκ_conv : ConvexOn ℝ (allowableInterval lamMin lamMax) κ)
    (hκ_deriv : ∀ lam ∈ allowableInterval lamMin lamMax,
      HasDerivWithinAt κ (κ' lam) (allowableInterval lamMin lamMax) lam)
    (hAoI_contDiff : ContDiffOn ℝ 1 meanAoI (allowableInterval lamMin lamMax))
    (hAoI_strictConv : StrictConvexOn ℝ (allowableInterval lamMin lamMax) meanAoI)
    (hθ_mem : ∀ lam ∈ allowableInterval lamMin lamMax, θ lam ∈ Θ)
    (hAoI_grad : ∀ lam ∈ allowableInterval lamMin lamMax,
      HasDerivWithinAt meanAoI (g lam (θ lam)) (allowableInterval lamMin lamMax) lam)
    (hlamStar_mem : lamStar ∈ allowableInterval lamMin lamMax)
    (hMin : IsMinOn (stationaryObjective meanAoI κ) (allowableInterval lamMin lamMax) lamStar)
    (hg_meas : Measurable
      ((allowableInterval lamMin lamMax ×ˢ Θ).domRestrict (Function.uncurry g)))
    (hLips : ∃ C₁ > 0, ∀ lam ∈ allowableInterval lamMin lamMax, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
      |g lam θ₁ - g lam θ₂| ≤ C₁ * ‖θ₁ - θ₂‖)
    (hlamStep_meas : ∀ k, StronglyMeasurable[ℱ k] (lamStep k))
    (hlamStep_mem : ∀ k ω, lamStep k ω ∈ allowableInterval lamMin lamMax)
    (hθHat_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (θHat k))
    (hθHat_mem : ∀ k ω, θHat k ω ∈ Θ)
    (hMSE_int : ∀ k, Integrable (fun ω ↦ ‖θ (lamStep k ω) - θHat k ω‖ ^ 2) P)
    (hMSE : ∃ C₂ > 0, ∀ k,
      P[fun ω ↦ ‖θ (lamStep k ω) - θHat k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ C₂ / (nStep k : ℝ))
    (hc₁ : 0 < c₁) (hα_gt : 1 / 2 < α) (hα_le : α ≤ 1)
    (hc₂ : 0 < c₂) (hβ : 2 * (1 - α) < β)
    (hnStep : ∀ k, sgdSampleScale c₂ β k ≤ (nStep k : ℝ))
    (hIter : ∀ k, lamStep (k + 1) =ᵐ[P]
      fun ω ↦ sgdStep lamMin lamMax g κ' (sgdStepSize c₁ α k) (lamStep k ω) (θHat k ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ lamStep k ω) atTop (𝓝 lamStar) := by
  have hnStep_pos : ∀ k, 0 < nStep k := fun k ↦
    Nat.cast_pos.mp ((sgdSampleScale_pos hc₂ β k).trans_le (hnStep k))
  exact thm_SGD_convergence_general_of_strictConvexOn hlam_lt hκ_conv hκ_deriv hAoI_contDiff
    hAoI_strictConv hθ_mem hAoI_grad hlamStar_mem hMin hg_meas hLips hlamStep_meas hlamStep_mem
    hθHat_meas hθHat_mem hnStep_pos hMSE_int hMSE
    (isRobbinsMonroStepSize_sgdStepSize hc₁ hα_gt hα_le)
    (summable_sgdStepSize_div_sqrt hc₁ hc₂ hβ hnStep) hIter

end ConvergenceAnalysis

/-! ### Counterexample Without Global Minimality and Intended-Domain Non-Vacuity Witness -/

private lemma norm_euclidean_fin_one (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private lemma tendsto_const_add_div_atTop (a c : ℝ) :
    Tendsto (fun τ : ℝ ↦ a + c / τ) atTop (𝓝 a) := by
  have h := (tendsto_const_nhds (x := a)).add ((tendsto_const_nhds (x := c)).div_atTop tendsto_id)
  rw [add_zero] at h
  exact h.congr fun _ ↦ rfl

private lemma tendsto_timeAvg_const_interGen_delay {d : ℝ} (hd : 0 < d) :
    let G : ℕ → ℝ := fun _ ↦ 2
    let D : ℕ → ℝ := fun _ ↦ d
    Tendsto (fun τ : ℝ ↦
        (1 / τ) * ∫ t in (0 : ℝ)..τ,
          aoiProcess (informativeArrival 0 G D) (informativeReception 0 G D) t)
      atTop (𝓝 (stationaryMeanAoIFormula (2 * d) 2 4)) := by
  intro G D
  have hArr : ∀ n : ℕ, arrivalTime 0 G n = 2 * (n : ℝ) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [arrivalTime_succ, ih]; dsimp only [G]; push_cast; ring
  have hRec : ∀ n : ℕ, receptionTime 0 G D n = 2 * (n : ℝ) + d := fun n ↦ by
    rw [receptionTime_apply, hArr]
  have hMono : StrictMono (receptionTime 0 G D) := fun m n hmn ↦ by
    rw [hRec, hRec]
    linarith [show (m : ℝ) < (n : ℝ) from Nat.cast_lt.mpr hmn]
  have hTop : Tendsto (receptionTime 0 G D) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add
      (tendsto_const_nhds (x := d))).congr fun n ↦ (hRec n).symm
  let αDag := informativeArrival 0 G D
  let βDag := informativeReception 0 G D
  have hαDag : ∀ ℓ : ℕ, αDag ℓ = 2 * (ℓ : ℝ) := fun ℓ ↦ by
    dsimp only [αDag]
    rw [informativeArrival_apply, informativeIndex_apply_of_strictMono hMono, hArr]
  have hβDag : ∀ ℓ : ℕ, βDag ℓ = 2 * (ℓ : ℝ) + d := fun ℓ ↦ by
    dsimp only [βDag]
    rw [informativeReception_apply, informativeIndex_apply_of_strictMono hMono, hRec]
  have hMonoβ : StrictMono βDag := fun m n hmn ↦ by
    rw [hβDag, hβDag]
    linarith [show (m : ℝ) < (n : ℝ) from Nat.cast_lt.mpr hmn]
  have hTopβ : Tendsto βDag atTop atTop := hTop.congr fun n ↦ by rw [hRec, hβDag]
  have hPktInt : ∀ M : ℕ,
      ∫ t in βDag 0..βDag M, aoiProcess αDag βDag t = 2 * (d + 1) * (M : ℝ) := fun M ↦ by
    rw [integral_aoiProcess_zero_to_pkt αDag hMonoβ hTopβ M]
    have hterm : ∀ ℓ ∈ Finset.Icc 1 M,
        (αDag ℓ - αDag (ℓ - 1)) * (βDag ℓ - αDag ℓ) + (αDag ℓ - αDag (ℓ - 1)) ^ 2 / 2 =
          2 * (d + 1) := fun ℓ hℓ ↦ by
      rw [hαDag, hαDag, hβDag, Nat.cast_sub (Finset.mem_Icc.mp hℓ).1]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul]
    simp only [hαDag, hβDag]
    ring
  let c₀ : ℝ := ∫ t in (0 : ℝ)..βDag 0, aoiProcess αDag βDag t
  have hBounds : ∀ τ : ℝ, max d 1 ≤ τ →
      c₀ + (d + 1) * (τ - d - 2) ≤ ∫ t in (0 : ℝ)..τ, aoiProcess αDag βDag t ∧
      ∫ t in (0 : ℝ)..τ, aoiProcess αDag βDag t ≤ c₀ + (d + 1) * (τ - d) + 2 * (d + 2) := by
    intro τ hτ
    have hτ_ge_d : d ≤ τ := (le_max_left d 1).trans hτ
    set M : ℕ := ⌊(τ - d) / 2⌋₊
    have hM_le : 2 * (M : ℝ) ≤ τ - d := by
      linarith [Nat.floor_le (div_nonneg (sub_nonneg.mpr hτ_ge_d) zero_le_two)]
    have hM_gt : τ - d - 2 < 2 * (M : ℝ) := by
      linarith [Nat.lt_floor_add_one ((τ - d) / 2)]
    have hβM_le : βDag M ≤ τ := by rw [hβDag]; linarith
    have hτ_lt : τ < βDag (M + 1) := by rw [hβDag]; push_cast; linarith
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_aoiProcess αDag hTopβ 0 (βDag 0))
      (intervalIntegrable_aoiProcess αDag hTopβ (βDag 0) τ)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_aoiProcess αDag hTopβ (βDag 0) (βDag M))
      (intervalIntegrable_aoiProcess αDag hTopβ (βDag M) τ)
    have htail_nn : 0 ≤ ∫ t in βDag M..τ, aoiProcess αDag βDag t := by
      refine intervalIntegral.integral_nonneg hβM_le fun t ht ↦ ?_
      rw [aoiProcess_eq_on_Ico αDag hMonoβ hTopβ M ⟨ht.1, lt_of_le_of_lt ht.2 hτ_lt⟩, hαDag]
      have : 2 * (M : ℝ) + d ≤ t := by simpa [hβDag] using ht.1
      linarith
    have htail_le : ∫ t in βDag M..τ, aoiProcess αDag βDag t ≤ 2 * (d + 2) := by
      have hcongr : ∀ t ∈ Set.uIoc (βDag M) τ, aoiProcess αDag βDag t = t - 2 * (M : ℝ) := by
        intro t ht
        rw [Set.uIoc_of_le hβM_le] at ht
        rw [aoiProcess_eq_on_Ico αDag hMonoβ hTopβ M ⟨ht.1.le, lt_of_le_of_lt ht.2 hτ_lt⟩, hαDag]
      rw [intervalIntegral.integral_congr_ae (Eventually.of_forall hcongr)]
      have hbound : ∫ t in βDag M..τ, (t - 2 * (M : ℝ)) ≤ ∫ _ in βDag M..τ, (d + 2) :=
        intervalIntegral.integral_mono_on hβM_le
          ((continuous_id.sub continuous_const).intervalIntegrable _ _)
          intervalIntegrable_const fun t ht ↦ by linarith [ht.2]
      rw [intervalIntegral.integral_const, smul_eq_mul] at hbound
      have hlen : τ - βDag M ≤ 2 := by rw [hβDag]; linarith
      nlinarith
    rw [← hsplit1, ← hsplit2, hPktInt M]
    dsimp only [c₀]
    exact ⟨by nlinarith, by nlinarith⟩
  have hFormula : stationaryMeanAoIFormula (2 * d) 2 4 = d + 1 := by
    rw [stationaryMeanAoIFormula_apply]
    ring
  rw [hFormula]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_add_div_atTop (d + 1) (c₀ - 2 * (d + 1) * (d / 2 + 1)))
    (tendsto_const_add_div_atTop (d + 1) (c₀ - (d + 1) * d + 2 * (d + 2))) ?_ ?_
  · filter_upwards [eventually_ge_atTop (max d 1)] with τ hτ
    have hτ_pos : 0 < τ := lt_of_lt_of_le one_pos ((le_max_right d 1).trans hτ)
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hτ_pos]
    calc (d + 1 + (c₀ - 2 * (d + 1) * (d / 2 + 1)) / τ) * τ
        = c₀ + (d + 1) * (τ - d - 2) := by field_simp [hτ_pos.ne']; ring
      _ ≤ ∫ t in (0 : ℝ)..τ, aoiProcess αDag βDag t := (hBounds τ hτ).1
  · filter_upwards [eventually_ge_atTop (max d 1)] with τ hτ
    have hτ_pos : 0 < τ := lt_of_lt_of_le one_pos ((le_max_right d 1).trans hτ)
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hτ_pos]
    calc ∫ t in (0 : ℝ)..τ, aoiProcess αDag βDag t
        ≤ c₀ + (d + 1) * (τ - d) + 2 * (d + 2) := (hBounds τ hτ).2
      _ = (d + 1 + (c₀ - (d + 1) * d + 2 * (d + 2)) / τ) * τ := by
          field_simp [hτ_pos.ne']; ring

private noncomputable def concaveCounterexampleIter : ℕ → ℝ
  | 0 => 5 / 2
  | k + 1 =>
    sgdStep 1 3 (fun _ v ↦ v 0) (fun _ ↦ 0) (sgdStepSize 1 1 k) (concaveCounterexampleIter k)
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ -2 * (concaveCounterexampleIter k - 2)))

private lemma concaveCounterexampleIter_zero : concaveCounterexampleIter 0 = 5 / 2 := rfl

private lemma concaveCounterexampleIter_succ (k : ℕ) :
    concaveCounterexampleIter (k + 1) =
      sgdStep 1 3 (fun _ v ↦ v 0) (fun _ ↦ 0) (sgdStepSize 1 1 k) (concaveCounterexampleIter k)
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ -2 * (concaveCounterexampleIter k - 2))) := rfl

private lemma concaveCounterexampleIter_eq_three (k : ℕ) :
    concaveCounterexampleIter (k + 1) = 3 := by
  induction k with
  | zero =>
    rw [concaveCounterexampleIter_succ, concaveCounterexampleIter_zero, sgdStep_apply,
      sgdEstGrad_apply, sgdStepSize_apply, projAllowable_apply]
    dsimp only [WithLp.ofLp_toLp]
    norm_num
  | succ m ih =>
    rw [concaveCounterexampleIter_succ, ih, sgdStep_apply, sgdEstGrad_apply,
      projAllowable_eq_projIcc]
    have hpos : 0 < sgdStepSize 1 1 (m + 1) := sgdStepSize_pos one_pos 1 (m + 1)
    exact ProbabilityTheory.projIcc_of_ge_right (by norm_num)
      (by dsimp only [WithLp.ofLp_toLp]; linarith)

/-- Genuine information-update-system counterexample showing that unique stationarity
$g(\lambda_*; \theta_{\lambda_*}) + \kappa'(\lambda_*) = 0$ without global minimality
`IsMinOn (stationaryObjective meanAoI κ) (allowableInterval lamMin lamMax) lamStar` does not
imply convergence to $\lambda_*$: for constant inter-generation time $G_n \equiv 2$ and positive
state-dependent delay $D_n(\lambda) \equiv 9 - (\lambda - 2)^2$ on $\mathcal{L} = [1, 3]$, every
packet is informative, the sample-path time-average AoI converges to
$\mathbb{E}_\lambda[A] = 10 - (\lambda - 2)^2$, all clauses of `RegularityAssumptions` hold with
unique stationary point $\lambda_* = 2$, yet $\lambda_* = 2$ is a strict global maximizer and the
projected SGD trajectory starting from $\lambda^{\langle 0 \rangle} = 5 / 2$ converges to the
boundary point $3 \ne \lambda_*$. -/
theorem not_converge_to_lamStar_without_isMinOn_counterexample :
    let G : ℕ → ℝ := fun _ ↦ 2
    let D : ℝ → ℕ → ℝ := fun lam _ ↦ 9 - (lam - 2) ^ 2
    let meanAoI : ℝ → ℝ := fun lam ↦ 10 - (lam - 2) ^ 2
    let κ : ℝ → ℝ := fun _ ↦ 0
    let κ' : ℝ → ℝ := fun _ ↦ 0
    let Θ : Set (EuclideanSpace ℝ (Fin 1)) := {v | ‖v‖ ≤ 2}
    let θ : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun lam ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ -2 * (lam - 2))
    let g : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ v ↦ v 0
    (∀ lam ∈ allowableInterval 1 3,
      informativePackets (receptionTime 0 G (D lam)) = Set.univ ∧
      (∀ ℓ, informativeInterGen 0 G (D lam) (ℓ + 1) = 2) ∧
      (∀ ℓ, informativeDelay 0 G (D lam) ℓ = 9 - (lam - 2) ^ 2) ∧
      0 < 9 - (lam - 2) ^ 2 ∧
      meanAoI lam = stationaryMeanAoIFormula (2 * (9 - (lam - 2) ^ 2)) 2 4 ∧
      Tendsto (fun τ : ℝ ↦ (1 / τ) * ∫ t in (0 : ℝ)..τ,
          aoiProcess (informativeArrival 0 G (D lam)) (informativeReception 0 G (D lam)) t)
        atTop (𝓝 (meanAoI lam))) ∧
    ¬ IsMinOn (stationaryObjective meanAoI κ) (allowableInterval 1 3) 2 ∧
    ∃ (lamStep : ℕ → Unit → ℝ) (θHat : ℕ → Unit → EuclideanSpace ℝ (Fin 1)),
      lamStep 0 () = 5 / 2 ∧
      (∀ k ω, θHat k ω = θ (lamStep k ω)) ∧
      RegularityAssumptions 1 (Measure.dirac ()) 1 3 meanAoI κ κ' g Θ θ 2
        ⊤ lamStep θHat (sgdSampleCount 1 1) ∧
      (∀ k ω, lamStep (k + 1) ω =
        sgdStep 1 3 g κ' (sgdStepSize 1 1 k) (lamStep k ω) (θHat k ω)) ∧
      Tendsto (fun k ↦ lamStep k ()) atTop (𝓝 3) ∧
      ¬ Tendsto (fun k ↦ lamStep k ()) atTop (𝓝 2) ∧
      ¬ (∀ᵐ ω ∂(Measure.dirac ()), Tendsto (fun k ↦ lamStep k ω) atTop (𝓝 2)) := by
  intro G D meanAoI κ κ' Θ θ g
  let lamStep : ℕ → Unit → ℝ := fun k _ ↦ concaveCounterexampleIter k
  let θHat : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun k ω ↦ θ (lamStep k ω)
  have hIter_mem : ∀ k, concaveCounterexampleIter k ∈ allowableInterval 1 3 := fun k ↦ by
    cases k with
    | zero =>
      rw [mem_allowableInterval_iff]
      change (1 : ℝ) ≤ 5 / 2 ∧ (5 / 2 : ℝ) ≤ 3
      norm_num
    | succ m =>
      rw [concaveCounterexampleIter_eq_three m, mem_allowableInterval_iff]
      norm_num
  have hθ_in_Θ : ∀ lam ∈ allowableInterval 1 3, θ lam ∈ Θ := fun lam hlam ↦ by
    obtain ⟨hl, hu⟩ := mem_allowableInterval_iff.mp hlam
    change ‖θ lam‖ ≤ 2
    rw [norm_euclidean_fin_one]
    simp only [θ, abs_le]
    exact ⟨by linarith, by linarith⟩
  have h3 : Tendsto (fun k ↦ lamStep k ()) atTop (𝓝 3) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact tendsto_const_nhds.congr fun k ↦ (concaveCounterexampleIter_eq_three k).symm
  have hnot2 : ¬ Tendsto (fun k ↦ lamStep k ()) atTop (𝓝 2) := fun h2 ↦ by
    have heq : (3 : ℝ) = 2 := tendsto_nhds_unique h3 h2
    norm_num at heq
  refine ⟨?_, ?_, lamStep, θHat, rfl, fun _ _ ↦ rfl, ?_, fun _ _ ↦ rfl, h3, hnot2, ?_⟩
  · intro lam hlam
    obtain ⟨hl, hu⟩ := mem_allowableInterval_iff.mp hlam
    have hd_pos : 0 < 9 - (lam - 2) ^ 2 := by nlinarith
    have hMono : StrictMono (receptionTime 0 G (D lam)) := fun m n hmn ↦ by
      have hArr : ∀ j : ℕ, arrivalTime 0 G j = 2 * (j : ℝ) := fun j ↦ by
        induction j with
        | zero => simp
        | succ j ih => rw [arrivalTime_succ, ih]; dsimp [G]; push_cast; ring
      rw [receptionTime_apply, receptionTime_apply, hArr, hArr]
      dsimp only [D]
      linarith [show (m : ℝ) < (n : ℝ) from Nat.cast_lt.mpr hmn]
    refine ⟨informativePackets_eq_univ_of_strictMono hMono,
      fun ℓ ↦ informativeInterGen_succ_of_strictMono hMono ℓ,
      fun ℓ ↦ informativeDelay_of_strictMono hMono ℓ,
      hd_pos,
      by rw [stationaryMeanAoIFormula_apply]; dsimp only [meanAoI]; ring,
      ?_⟩
    have hEq : meanAoI lam = stationaryMeanAoIFormula (2 * (9 - (lam - 2) ^ 2)) 2 4 := by
      rw [stationaryMeanAoIFormula_apply]; dsimp only [meanAoI]; ring
    rw [hEq]
    exact tendsto_timeAvg_const_interGen_delay hd_pos
  · intro hmin
    have h1_mem : (1 : ℝ) ∈ allowableInterval 1 3 := by rw [mem_allowableInterval_iff]; norm_num
    have hle : stationaryObjective meanAoI κ 2 ≤ stationaryObjective meanAoI κ 1 := hmin h1_mem
    simp only [stationaryObjective_apply, meanAoI, κ] at hle
    norm_num at hle
  · refine
      { hlam_pos := one_pos
        hlam_lt := by norm_num
        hκ_mono := monotoneOn_const
        hκ_conv := convexOn_const 0 (convex_allowableInterval 1 3)
        hκ_deriv := fun lam _ ↦ hasDerivWithinAt_const lam _ 0
        hAoI_contDiff := by
          have hsub : ContDiff ℝ 1 (fun lam : ℝ ↦ lam - 2) := contDiff_id.sub contDiff_const
          exact (contDiff_const.sub (hsub.pow 2)).contDiffOn
        hθ_mem := hθ_in_Θ
        hAoI_grad := fun lam _ ↦ by
          have hsub : HasDerivAt (fun x : ℝ ↦ x - 2) 1 lam := (hasDerivAt_id lam).sub_const 2
          have hsq := hsub.pow 2
          have hd := ((hasDerivAt_const lam (10 : ℝ)).sub hsq).hasDerivWithinAt
            (s := allowableInterval 1 3)
          exact hd.congr_deriv (by simp only [g, θ]; ring)
        hlamStar_mem := by rw [mem_allowableInterval_iff]; norm_num
        hlamStar_zero := by simp [g, θ, κ']
        hlamStar_unique := fun lam _ hz ↦ by
          simp only [g, θ, κ'] at hz
          linarith
        hg_meas := (continuousOn_iff_continuous_domRestrict.mp
          (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
            continuous_snd).continuousOn)).measurable
        hLips := ⟨1, one_pos, fun _ _ θ₁ _ θ₂ _ ↦ by
          rw [one_mul, norm_euclidean_fin_one (θ₁ - θ₂)]
          simp [g]⟩
        hlamStep_meas := fun k ↦ by
          change StronglyMeasurable[(⊤ : Filtration ℕ (inferInstance : MeasurableSpace Unit)) k]
            (fun _ : Unit ↦ concaveCounterexampleIter k)
          exact stronglyMeasurable_const
        hlamStep_mem := fun k _ ↦ hIter_mem k
        hθHat_meas := fun k ↦ by
          change StronglyMeasurable[(⊤ : Filtration ℕ (inferInstance : MeasurableSpace Unit))
            (k + 1)] (fun _ : Unit ↦ θ (concaveCounterexampleIter k))
          exact stronglyMeasurable_const
        hθHat_mem := fun k _ ↦ hθ_in_Θ _ (hIter_mem k)
        hnStep_pos := sgdSampleCount_pos 1 1
        hMSE_int := fun _ ↦ Integrable.of_finite
        hMSE := ⟨1, one_pos, fun k ↦ by
          have hzero : (fun ω : Unit ↦ ‖θ (lamStep k ω) - θHat k ω‖ ^ 2) = 0 := by
            ext; simp [θHat]
          simp only [hzero, condExp_zero]
          exact Eventually.of_forall fun _ ↦ by positivity⟩ }
  · intro hae
    have hsub : Set.univ ⊆ {ω : Unit | ¬ Tendsto (fun k ↦ lamStep k ω) atTop (𝓝 2)} := by
      intro ω _
      cases ω
      exact hnot2
    have hzero := measure_mono_null hsub (ae_iff.mp hae)
    simp at hzero

private noncomputable def sgdWitnessCoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

private local instance instIsProbabilityMeasureSgdWitnessCoin :
    IsProbabilityMeasure sgdWitnessCoinMeasure := by
  constructor
  simp only [sgdWitnessCoinMeasure, one_div, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply,
    Pi.add_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private def sgdWitnessFiltration : Filtration ℕ (⊤ : MeasurableSpace Bool) where
  seq
    | 0 => ⊥
    | _ + 1 => ⊤
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ _ =>
      cases j with
      | zero => omega
      | succ _ => exact le_rfl
  le' i := by cases i <;> simp

private lemma stronglyMeasurable_top_bool {E : Type*} [TopologicalSpace E] (f : Bool → E) :
    StronglyMeasurable[(⊤ : MeasurableSpace Bool)] f := by
  have heq : f = fun ω : Bool ↦ if ω = true then f true else f false := by
    ext ω
    cases ω <;> rfl
  rw [heq]
  exact stronglyMeasurable_const.ite trivial stronglyMeasurable_const

private noncomputable def sgdWitnessNoise (k : ℕ) (ω : Bool) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (if ω then (1 : ℝ) else -1) / ((k : ℝ) + 1))

private noncomputable def sgdWitnessIter : ℕ → Bool → ℝ
  | 0, _ => 3 / 2
  | k + 1, ω =>
    sgdStep (1 / 2) 2 (fun _ v ↦ v 0) (fun _ ↦ 1) (sgdStepSize 1 1 k) (sgdWitnessIter k ω)
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * sgdWitnessIter k ω - 3) + sgdWitnessNoise k ω)

/-- Joint intended-domain non-vacuity witness for `thm_SGD_convergence_2`: on a fair-coin
probability space over `Bool` with non-constant filtration $\mathcal{F}_0 = \bot \subsetneq
\mathcal{F}_{k+1} = \top$, strictly convex AoI curve $\mathbb{E}_\lambda[A] = (\lambda - 3/2)^2 +
1$, positive linear cost $\kappa(\lambda) = \lambda$, non-constant random parameter estimates
$\hat{\theta}^{\langle 0 \rangle}(\mathrm{true}) \ne
\hat{\theta}^{\langle 0 \rangle}(\mathrm{false})$ with nonzero estimation error at every epoch, and
initial iterate $\lambda^{\langle 0 \rangle} = 3/2 \ne 1 = \lambda_*$ whose trajectory branches
nontrivially across sample paths, all hypotheses of `thm_SGD_convergence_2` hold jointly and
$\lambda^{\langle k \rangle}(\omega) \to \lambda_* = 1$ almost surely. -/
theorem exists_sgd_convergence_witness :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (meanAoI κ κ' : ℝ → ℝ) (g : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (Θ : Set (EuclideanSpace ℝ (Fin 1))) (θ : ℝ → EuclideanSpace ℝ (Fin 1))
      (ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool))
      (lamStep : ℕ → Bool → ℝ) (θHat : ℕ → Bool → EuclideanSpace ℝ (Fin 1)),
      StrictConvexOn ℝ (allowableInterval (1 / 2) 2) meanAoI ∧
      RegularityAssumptions 1 P (1 / 2) 2 meanAoI κ κ' g Θ θ 1
        ℱ lamStep θHat (sgdSampleCount 1 1) ∧
      IsMinOn (stationaryObjective meanAoI κ) (allowableInterval (1 / 2) 2) 1 ∧
      (∀ ω, lamStep 0 ω ≠ 1) ∧
      lamStep 1 true ≠ lamStep 1 false ∧
      θHat 0 true ≠ θHat 0 false ∧
      (∀ k ω, θHat k ω ≠ θ (lamStep k ω)) ∧
      (∀ k ω, lamStep (k + 1) ω =
        sgdStep (1 / 2) 2 g κ' (sgdStepSize 1 1 k) (lamStep k ω) (θHat k ω)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ lamStep k ω) atTop (𝓝 1)) := by
  let meanAoI : ℝ → ℝ := fun lam ↦ (lam - 3 / 2) ^ 2 + 1
  let κ : ℝ → ℝ := id
  let κ' : ℝ → ℝ := fun _ ↦ 1
  let Θ : Set (EuclideanSpace ℝ (Fin 1)) := {v | ‖v‖ ≤ 3}
  let θ : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun lam ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * lam - 3)
  let g : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ v ↦ v 0
  let θHat : ℕ → Bool → EuclideanSpace ℝ (Fin 1) :=
    fun k ω ↦ θ (sgdWitnessIter k ω) + sgdWitnessNoise k ω
  have hIter_mem : ∀ k ω, sgdWitnessIter k ω ∈ allowableInterval (1 / 2) 2 := fun k ω ↦ by
    cases k with
    | zero =>
      rw [mem_allowableInterval_iff]
      change (1 / 2 : ℝ) ≤ 3 / 2 ∧ (3 / 2 : ℝ) ≤ 2
      norm_num
    | succ m =>
      exact sgdStep_mem_allowableInterval (by norm_num) g κ' (sgdStepSize 1 1 m)
        (sgdWitnessIter m ω) (θHat m ω)
  have hθ_mem : ∀ lam ∈ allowableInterval (1 / 2) 2, θ lam ∈ Θ := fun lam hlam ↦ by
    obtain ⟨hl, hu⟩ := mem_allowableInterval_iff.mp hlam
    change ‖θ lam‖ ≤ 3
    rw [norm_euclidean_fin_one]
    simp only [θ, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hNoise_norm : ∀ k ω, ‖sgdWitnessNoise k ω‖ = 1 / ((k : ℝ) + 1) := fun k ω ↦ by
    have hpos : 0 < (k : ℝ) + 1 := by positivity
    rw [norm_euclidean_fin_one]
    simp only [sgdWitnessNoise, abs_div, abs_of_pos hpos]
    cases ω <;> norm_num
  have hSConv : StrictConvexOn ℝ (allowableInterval (1 / 2) 2) meanAoI := by
    refine ⟨convex_allowableInterval (1 / 2) 2, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    simp only [meanAoI, smul_eq_mul]
    have hpos : 0 < a * b * (x - y) ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    have hid : (a * x + b * y - 3 / 2) ^ 2 + 1 =
        (a * ((x - 3 / 2) ^ 2 + 1) + b * ((y - 3 / 2) ^ 2 + 1)) - a * b * (x - y) ^ 2 := by
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq
      ring
    linarith
  have hReg : RegularityAssumptions 1 sgdWitnessCoinMeasure (1 / 2) 2 meanAoI κ κ' g Θ θ 1
      sgdWitnessFiltration sgdWitnessIter θHat (sgdSampleCount 1 1) :=
    { hlam_pos := by norm_num
      hlam_lt := by norm_num
      hκ_mono := monotone_id.monotoneOn _
      hκ_conv := convexOn_id (convex_allowableInterval _ _)
      hκ_deriv := fun lam _ ↦ hasDerivWithinAt_id lam _
      hAoI_contDiff := by
        have hsub : ContDiff ℝ 1 (fun lam : ℝ ↦ lam - 3 / 2) := contDiff_id.sub contDiff_const
        exact ((hsub.pow 2).add contDiff_const).contDiffOn
      hθ_mem := hθ_mem
      hAoI_grad := fun lam _ ↦ by
        have hsub : HasDerivAt (fun x : ℝ ↦ x - 3 / 2) 1 lam :=
          (hasDerivAt_id lam).sub_const (3 / 2)
        have hd := ((hsub.pow 2).add_const 1).hasDerivWithinAt (s := allowableInterval (1 / 2) 2)
        exact hd.congr_deriv (by simp only [g, θ]; ring)
      hlamStar_mem := by rw [mem_allowableInterval_iff]; norm_num
      hlamStar_zero := by simp [g, θ, κ']; norm_num
      hlamStar_unique := fun lam _ hz ↦ by
        simp only [g, θ, κ'] at hz
        linarith
      hg_meas := (continuousOn_iff_continuous_domRestrict.mp
        (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
          continuous_snd).continuousOn)).measurable
      hLips := ⟨1, one_pos, fun _ _ θ₁ _ θ₂ _ ↦ by
        rw [one_mul, norm_euclidean_fin_one (θ₁ - θ₂)]
        simp [g]⟩
      hlamStep_meas := fun k ↦ by
        cases k with
        | zero =>
          change StronglyMeasurable[sgdWitnessFiltration 0] (fun _ : Bool ↦ (3 / 2 : ℝ))
          exact stronglyMeasurable_const
        | succ m =>
          exact stronglyMeasurable_top_bool (sgdWitnessIter (m + 1))
      hlamStep_mem := hIter_mem
      hθHat_meas := fun k ↦ stronglyMeasurable_top_bool (θHat k)
      hθHat_mem := fun k ω ↦ by
        obtain ⟨hl, hu⟩ := mem_allowableInterval_iff.mp (hIter_mem k ω)
        have hθ_le : ‖θ (sgdWitnessIter k ω)‖ ≤ 2 := by
          rw [norm_euclidean_fin_one]
          simp only [θ, abs_le]
          exact ⟨by linarith, by linarith⟩
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hN_le : ‖sgdWitnessNoise k ω‖ ≤ 1 := by
          rw [hNoise_norm]
          exact div_le_one_of_le₀ (by linarith) (by positivity)
        change ‖θ (sgdWitnessIter k ω) + sgdWitnessNoise k ω‖ ≤ 3
        exact (norm_add_le _ _).trans (by linarith)
      hnStep_pos := sgdSampleCount_pos 1 1
      hMSE_int := fun _ ↦ Integrable.of_finite
      hMSE := ⟨1, one_pos, fun k ↦ by
        have hconst : (fun ω : Bool ↦ ‖θ (sgdWitnessIter k ω) - θHat k ω‖ ^ 2) =
            fun _ ↦ 1 / ((k : ℝ) + 1) ^ 2 := by
          ext ω
          have hsub : θ (sgdWitnessIter k ω) - θHat k ω = -sgdWitnessNoise k ω := by simp [θHat]
          rw [hsub, norm_neg, hNoise_norm, div_pow, one_pow]
        rw [hconst, condExp_const (sgdWitnessFiltration.le k)]
        refine Eventually.of_forall fun _ ↦ ?_
        have hpos : 0 < (k : ℝ) + 1 := by positivity
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hcnt : sgdSampleCount 1 1 k = k + 1 := by
          rw [sgdSampleCount_apply, sgdSampleScale_apply, one_mul, Real.rpow_one]
          have hceil : ⌈(k : ℝ) + 1⌉₊ = k + 1 := by exact_mod_cast Nat.ceil_natCast (k + 1)
          rw [hceil]
          exact max_eq_right (Nat.le_add_left 1 k)
        rw [hcnt, Nat.cast_add, Nat.cast_one]
        exact div_le_div_of_nonneg_left zero_le_one hpos (by nlinarith)⟩ }
  have hMin : IsMinOn (stationaryObjective meanAoI κ) (allowableInterval (1 / 2) 2) 1 :=
    hReg.isMinOn_stationaryObjective_of_convexOn hSConv.convexOn
  refine ⟨sgdWitnessCoinMeasure, inferInstance, meanAoI, κ, κ', g, Θ, θ,
    sgdWitnessFiltration, sgdWitnessIter, θHat, hSConv, hReg, hMin,
    fun _ ↦ by change (3 / 2 : ℝ) ≠ 1; norm_num, ?_, ?_, ?_, fun _ _ ↦ rfl,
    thm_SGD_convergence_2_sgdSampleCount hReg hMin one_pos (by norm_num) le_rfl
      one_pos (by norm_num) fun _ ↦ EventuallyEq.rfl⟩
  · have ht : sgdWitnessIter 1 true = 1 / 2 := by
      dsimp only [sgdWitnessIter, sgdWitnessNoise]
      rw [sgdStep_apply, sgdEstGrad_apply, sgdStepSize_apply, projAllowable_apply]
      norm_num
    have hf : sgdWitnessIter 1 false = 3 / 2 := by
      dsimp only [sgdWitnessIter, sgdWitnessNoise]
      rw [sgdStep_apply, sgdEstGrad_apply, sgdStepSize_apply, projAllowable_apply]
      norm_num
    rw [ht, hf]
    norm_num
  · intro hEq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hEq
    dsimp only [θHat, θ, sgdWitnessIter, sgdWitnessNoise] at h0
    norm_num at h0
  · intro k ω hEq
    have hzero : ‖sgdWitnessNoise k ω‖ = 0 := by
      have : sgdWitnessNoise k ω = 0 := by simpa only [θHat, add_eq_left] using hEq
      rw [this, norm_zero]
    rw [hNoise_norm] at hzero
    linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]

end Papers.arxiv_2610_13142
