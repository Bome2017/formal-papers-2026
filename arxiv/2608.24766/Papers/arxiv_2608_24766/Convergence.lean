module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barsha Shaw, Md Abu Talhamainuddin Ansary,
   Soundararajan Ganesan, Minvydas Ragulskis, "A Novel Fractional-Order Accelerated Gradient
   Descent Method for Nonlinear Optimization with Application to Posture Recognition",
   arXiv:2608.24766, https://arxiv.org/abs/2608.24766. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24766.AccelerationStep

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# CFAGD Algorithm and Global / Linear Convergence Analysis

Formalizes Section 4 (`\label{sec3}`, `main.tex:293-321` and `main.tex:405-499`) of
`arXiv:2608.24766` on real normed and inner product spaces under standard Lean axioms:

- Algorithmic parameters `CFAGDParams` and iteration predicate `IsCFAGDRun` capturing the CFAGD
  update rule, backtracking step-size termination conditions, two-sided
  curvature estimates, optimal quadratic step scaling $\varsigma_k = a_k / b_k$, optimal-scaling
  descent bound (`\eqref{eq10}`), and quadratic upper-bound step inequality
  (`\eqref{eq:taylor_step}`).
- Theorem 4.1: monotone objective decrease `cfagd_antitone`, sublevel-set
  invariance `cfagd_mem_sublevel`, boundedness of strongly convex sublevel sets
  `strongConvexOn_sublevel_bounded`, square-summability of gradient norms
  `cfagd_summable_grad_norm_sq`, convergence of gradient norms and consecutive objective
  differences to zero, and stationarity of any accumulation point
  `theorem1_accumulation_stationary`.
- Theorem 4.2: Polyak--Łojasiewicz inequality
  `polyak_lojasiewicz_of_strongConvex_quadLower` (`\eqref{equation12}`), strict contraction factor
  `cfagdContractionFactor` in $(0, 1)$, Q-linear convergence of objective values
  `theorem2_linear_convergence`, and R-linear squared-distance convergence of iterates
  `theorem2_iterate_linear_convergence`.
- Concrete joint-satisfiability witness `exists_cfagd_joint_witness_remark31Quad` executing CFAGD
  on the two-dimensional strongly convex quadratic benchmark `remark31Quad` starting at $0$.

## Main declarations

- `Papers.arxiv_2608_24766.CFAGDParams`, `Papers.arxiv_2608_24766.IsCFAGDRun`: CFAGD
  hyperparameters and valid algorithm execution predicate.
- `Papers.arxiv_2608_24766.cfagdDecreaseConst`,
  `Papers.arxiv_2608_24766.cfagd_step_sufficient_decrease`: guaranteed per-step decrease constant
  and sufficient-decrease bound (`\eqref{equation11}`).
- `Papers.arxiv_2608_24766.strongConvexOn_sublevel_bounded`,
  `Papers.arxiv_2608_24766.theorem1_subseq_grad_tendsto_zero`,
  `Papers.arxiv_2608_24766.theorem1_accumulation_stationary`: sublevel boundedness and
  global stationarity of accumulation points.
- `Papers.arxiv_2608_24766.polyak_lojasiewicz_of_strongConvex_quadLower`,
  `Papers.arxiv_2608_24766.cfagdContractionFactor`,
  `Papers.arxiv_2608_24766.theorem2_linear_convergence`,
  `Papers.arxiv_2608_24766.theorem2_iterate_linear_convergence`: Polyak--Łojasiewicz bound
  (`\eqref{equation12}`) and linear convergence rates.
- `Papers.arxiv_2608_24766.exists_cfagd_joint_witness_remark31Quad`: concrete joint witness on
  `remark31Quad`.

## Source correspondence

- `main.tex` (`\label{sec3}`, lines 293–321 and 405–499):
  - CFAGD algorithm (`\label{algorithm1}`, `main.tex:293-321`): `CFAGDParams`, `IsCFAGDRun`.
  - Theorem 4.1 (`\label{theorem1}`, `main.tex:405-470`): `cfagdDecreaseConst`,
    `unscaled_step_armijo_bound`, `backtracking_factor_ge`, `cfagd_step_sufficient_decrease`,
    `cfagd_antitone`, `cfagd_mem_sublevel`, `cfagd_summable_grad_norm_sq`,
    `cfagd_tendsto_grad_norm_zero`, `cfagd_tendsto_diff_zero`,
    `strongConvexOn_sublevel_bounded`, `theorem1_subseq_grad_tendsto_zero`,
    `theorem1_accumulation_stationary`.
  - Theorem 4.2 (`\label{theorem2}`, `main.tex:471-494`):
    `polyak_lojasiewicz_of_strongConvex_quadLower`, `cfagdContractionFactor`,
    `cfagdContractionFactor_mem_Ioo`, `theorem2_one_step_contraction`,
    `theorem2_linear_convergence`, `theorem2_iterate_linear_convergence`.

## Formalization Notes

- In `main.tex:489-493`, the proof of Theorem 4.2 bounds $2 m \mathcal{M} < 1$ via auxiliary
  quantities $\mathcal{M}' := \frac{2 m c_1 \sigma}{M} + \frac{(1 - M)^2 m}{M}$ and
  $\mathcal{M}'' := \frac{2 m c_1 \sigma}{M} + \frac{(1 - \sigma)^2 m}{M}$, claiming
  $\mathcal{M}', \mathcal{M}'' < 1$ whenever $0 \le m \le M$ and $0 \le c_1 \le 1/2$. When $M > 2$
  (for example, $m = M = 9$, $c_1 = 1/4$, $\sigma = 1/2$ as on `remark31Quad`), $(1 - M)^2 m / M =
  64 > 1$, so $\mathcal{M}' > 1$ and $1 - 2 m \mathcal{M}$ need not remain positive. Using the
  sharp guaranteed decrease constant `cfagdDecreaseConst params = min c₁ (c₁ * σ / M)` instead
  gives `cfagdContractionFactor params = 1 - 2 * m * cfagdDecreaseConst params ∈ (0, 1)` for all
  `0 < m ≤ M`, `0 < c₁ ≤ 1 / 2`, and `0 < σ < 1` (`cfagdContractionFactor_mem_Ioo`).
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2608_24766

/-! ### CFAGD Algorithm Parameters and Run Predicate -/

/-- Hyperparameters and conditioning bounds `(c₁, σ, m, M)` for the CFAGD algorithm
(`\label{algorithm1}`, `main.tex:293-321`, `main.tex:405-418`). -/
structure CFAGDParams where
  /-- Armijo sufficient-decrease parameter `c₁ ∈ (0, 1/2]`. -/
  c₁ : ℝ
  /-- Backtracking contraction factor `σ ∈ (0, 1)`. -/
  σ : ℝ
  /-- Strong convexity / lower curvature modulus `m > 0`. -/
  m : ℝ
  /-- Upper curvature / Lipschitz gradient modulus `M ≥ m`. -/
  M : ℝ
  /-- Positivity of `c₁`. -/
  hc₁_pos : 0 < c₁
  /-- Upper bound `c₁ ≤ 1 / 2` used in the unscaled step estimate (`main.tex:424`). -/
  hc₁_le : c₁ ≤ 1 / 2
  /-- Positivity of `σ`. -/
  hσ_pos : 0 < σ
  /-- Strict upper bound `σ < 1`. -/
  hσ_lt : σ < 1
  /-- Positivity of `m`. -/
  hm_pos : 0 < m
  /-- Ordering `m ≤ M` between lower and upper curvature bounds. -/
  hm_le_M : m ≤ M

/-- Strict positivity of the upper curvature modulus `params.M`. -/
theorem CFAGDParams.hM_pos (params : CFAGDParams) : 0 < params.M :=
  lt_of_lt_of_le params.hm_pos params.hm_le_M

/-- Strict upper bound `params.c₁ < 1`. -/
theorem CFAGDParams.hc₁_lt_one (params : CFAGDParams) : params.c₁ < 1 :=
  lt_of_le_of_lt params.hc₁_le (by norm_num)

section NormedConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Predicate expressing that iterates `x`, step sizes `η`, scaling factors `ς`, and curvature
estimates `b` form a valid execution of the CFAGD algorithm (`\label{algorithm1}`,
`main.tex:293-321`, `main.tex:405-447`) for objective `f` and fractional gradient sequence `g`. -/
@[expose] def IsCFAGDRun (params : CFAGDParams) (f : E → ℝ) (g : ℕ → E → E)
    (x : ℕ → E) (η ς b : ℕ → ℝ) : Prop :=
  ∀ k : ℕ,
    0 < η k ∧
    η k ≤ 1 / params.M ∧
    (η k = 1 ∨ params.σ / params.M ≤ η k) ∧
    params.m * η k ^ 2 * ‖g k (x k)‖ ^ 2 ≤ b k ∧
    b k ≤ params.M * η k ^ 2 * ‖g k (x k)‖ ^ 2 ∧
    (g k (x k) ≠ 0 → ς k = optimalScaling (η k * ‖g k (x k)‖ ^ 2) (b k)) ∧
    (g k (x k) ≠ 0 →
      f (x (k + 1)) ≤
        f (x k + η k • cfagdDirection (g k (x k))) -
          (η k * ‖g k (x k)‖ ^ 2 - b k) ^ 2 / (2 * b k)) ∧
    (g k (x k) = 0 → x (k + 1) = x k) ∧
    f (x k + η k • cfagdDirection (g k (x k))) ≤
      f (x k) - η k * ‖g k (x k)‖ ^ 2 + (params.M * η k ^ 2 / 2) * ‖g k (x k)‖ ^ 2

/-- Definitional unfolding of `IsCFAGDRun`. -/
lemma isCFAGDRun_def (params : CFAGDParams) (f : E → ℝ) (g : ℕ → E → E)
    (x : ℕ → E) (η ς b : ℕ → ℝ) :
    IsCFAGDRun params f g x η ς b =
      (∀ k : ℕ,
        0 < η k ∧
        η k ≤ 1 / params.M ∧
        (η k = 1 ∨ params.σ / params.M ≤ η k) ∧
        params.m * η k ^ 2 * ‖g k (x k)‖ ^ 2 ≤ b k ∧
        b k ≤ params.M * η k ^ 2 * ‖g k (x k)‖ ^ 2 ∧
        (g k (x k) ≠ 0 → ς k = optimalScaling (η k * ‖g k (x k)‖ ^ 2) (b k)) ∧
        (g k (x k) ≠ 0 →
          f (x (k + 1)) ≤
            f (x k + η k • cfagdDirection (g k (x k))) -
              (η k * ‖g k (x k)‖ ^ 2 - b k) ^ 2 / (2 * b k)) ∧
        (g k (x k) = 0 → x (k + 1) = x k) ∧
        f (x k + η k • cfagdDirection (g k (x k))) ≤
          f (x k) - η k * ‖g k (x k)‖ ^ 2 + (params.M * η k ^ 2 / 2) * ‖g k (x k)‖ ^ 2) := rfl

/-- Characterization of `IsCFAGDRun`. -/
@[simp]
theorem isCFAGDRun_iff (params : CFAGDParams) (f : E → ℝ) (g : ℕ → E → E)
    (x : ℕ → E) (η ς b : ℕ → ℝ) :
    IsCFAGDRun params f g x η ς b ↔
      ∀ k : ℕ,
        0 < η k ∧
        η k ≤ 1 / params.M ∧
        (η k = 1 ∨ params.σ / params.M ≤ η k) ∧
        params.m * η k ^ 2 * ‖g k (x k)‖ ^ 2 ≤ b k ∧
        b k ≤ params.M * η k ^ 2 * ‖g k (x k)‖ ^ 2 ∧
        (g k (x k) ≠ 0 → ς k = optimalScaling (η k * ‖g k (x k)‖ ^ 2) (b k)) ∧
        (g k (x k) ≠ 0 →
          f (x (k + 1)) ≤
            f (x k + η k • cfagdDirection (g k (x k))) -
              (η k * ‖g k (x k)‖ ^ 2 - b k) ^ 2 / (2 * b k)) ∧
        (g k (x k) = 0 → x (k + 1) = x k) ∧
        f (x k + η k • cfagdDirection (g k (x k))) ≤
          f (x k) - η k * ‖g k (x k)‖ ^ 2 + (params.M * η k ^ 2 / 2) * ‖g k (x k)‖ ^ 2 :=
  Iff.rfl

/-! ### Theorem 4.1: Sufficient Decrease, Sublevel Boundedness, and Stationarity -/

/-- Guaranteed per-step sufficient decrease constant
$M_0 := \min\{c_1,\, c_1 \sigma / M\}$ (`\eqref{equation10}`, `main.tex:442`). -/
@[expose] noncomputable def cfagdDecreaseConst (params : CFAGDParams) : ℝ :=
  min params.c₁ (params.c₁ * params.σ / params.M)

/-- Definitional unfolding of `cfagdDecreaseConst`. -/
lemma cfagdDecreaseConst_def (params : CFAGDParams) :
    cfagdDecreaseConst params = min params.c₁ (params.c₁ * params.σ / params.M) := rfl

/-- Evaluation of `cfagdDecreaseConst`. -/
@[simp]
theorem cfagdDecreaseConst_apply (params : CFAGDParams) :
    cfagdDecreaseConst params = min params.c₁ (params.c₁ * params.σ / params.M) := rfl

/-- Strict positivity of `cfagdDecreaseConst params`. -/
theorem cfagdDecreaseConst_pos (params : CFAGDParams) : 0 < cfagdDecreaseConst params := by
  rw [cfagdDecreaseConst_def]
  exact lt_min params.hc₁_pos
    (div_pos (mul_pos params.hc₁_pos params.hσ_pos) params.hM_pos)

/-- `cfagdDecreaseConst params` is bounded above by `params.c₁`. -/
theorem cfagdDecreaseConst_le_c₁ (params : CFAGDParams) :
    cfagdDecreaseConst params ≤ params.c₁ :=
  min_le_left _ _

/-- `cfagdDecreaseConst params` is bounded above by `params.c₁ * params.σ / params.M`. -/
theorem cfagdDecreaseConst_le_right (params : CFAGDParams) :
    cfagdDecreaseConst params ≤ params.c₁ * params.σ / params.M :=
  min_le_right _ _

/-- Unscaled step Armijo decrease bound (`main.tex:418-424`): for `0 ≤ η ≤ 1 / M` and
`c₁ ≤ 1 / 2`, the quadratic upper bound along `cfagdDirection g` implies
`f (x + η • cfagdDirection g) ≤ f x - c₁ * η * ‖g‖ ^ 2`. -/
theorem unscaled_step_armijo_bound {f : E → ℝ} {g : E} {c₁ M η : ℝ} {x : E}
    (htaylor : f (x + η • cfagdDirection g) ≤
      f x - η * ‖g‖ ^ 2 + (M * η ^ 2 / 2) * ‖g‖ ^ 2)
    (hc₁_le : c₁ ≤ 1 / 2) (hM : 0 < M) (hη_nonneg : 0 ≤ η) (hη_le : η ≤ 1 / M) :
    f (x + η • cfagdDirection g) ≤ f x - c₁ * η * ‖g‖ ^ 2 := by
  have hMη : M * η ≤ 1 := by
    have := (le_div_iff₀ hM).mp hη_le
    linarith
  have hquad_le : M * η ^ 2 / 2 ≤ η / 2 := by
    have hmul : M * η * η ≤ 1 * η := mul_le_mul_of_nonneg_right hMη hη_nonneg
    nlinarith
  have hgnorm : 0 ≤ ‖g‖ ^ 2 := sq_nonneg _
  have hterm1 : (M * η ^ 2 / 2) * ‖g‖ ^ 2 ≤ (η / 2) * ‖g‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hquad_le hgnorm
  have hterm2 : c₁ * η * ‖g‖ ^ 2 ≤ (1 / 2) * η * ‖g‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc₁_le hη_nonneg) hgnorm
  linarith

/-- Backtracking lower bound (`main.tex:431-443`): when `η = 1` or `params.σ / params.M ≤ η`,
the effective Armijo coefficient `params.c₁ * η` is at least `cfagdDecreaseConst params`. -/
theorem backtracking_factor_ge (params : CFAGDParams) {η : ℝ}
    (hη : η = 1 ∨ params.σ / params.M ≤ η) :
    cfagdDecreaseConst params ≤ params.c₁ * η := by
  rw [cfagdDecreaseConst_def]
  rcases hη with rfl | hη_ge
  · rw [mul_one]
    exact min_le_left _ _
  · refine le_trans (min_le_right _ _) ?_
    have hmul : params.c₁ * (params.σ / params.M) ≤ params.c₁ * η :=
      mul_le_mul_of_nonneg_left hη_ge params.hc₁_pos.le
    linarith [show params.c₁ * params.σ / params.M = params.c₁ * (params.σ / params.M) by ring]

/-- Per-step sufficient decrease inequality (`\eqref{equation11}`, `main.tex:467`):
`cfagdDecreaseConst params * ‖g k (x k)‖ ^ 2 ≤ f (x k) - f (x (k + 1))`. -/
theorem cfagd_step_sufficient_decrease {params : CFAGDParams} {f : E → ℝ} {g : ℕ → E → E}
    {x : ℕ → E} {η ς b : ℕ → ℝ} (hrun : IsCFAGDRun params f g x η ς b) (k : ℕ) :
    cfagdDecreaseConst params * ‖g k (x k)‖ ^ 2 ≤ f (x k) - f (x (k + 1)) := by
  obtain ⟨hη_pos, hη_le, hη_bt, hb_low, _, _, hstep_nz, hstep_z, htaylor⟩ := hrun k
  by_cases hg : g k (x k) = 0
  · rw [hg, norm_zero, sq, mul_zero, mul_zero, hstep_z hg, sub_self]
  · have hgnorm_pos : 0 < ‖g k (x k)‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hg)
    have hb_pos : 0 < b k :=
      lt_of_lt_of_le (mul_pos (mul_pos params.hm_pos (sq_pos_of_pos hη_pos)) hgnorm_pos) hb_low
    have haccel_nonneg : 0 ≤ (η k * ‖g k (x k)‖ ^ 2 - b k) ^ 2 / (2 * b k) := by positivity
    have h1 : f (x (k + 1)) ≤ f (x k + η k • cfagdDirection (g k (x k))) := by
      linarith [hstep_nz hg]
    have h2 : f (x k + η k • cfagdDirection (g k (x k))) ≤
        f (x k) - params.c₁ * η k * ‖g k (x k)‖ ^ 2 :=
      unscaled_step_armijo_bound htaylor params.hc₁_le params.hM_pos hη_pos.le hη_le
    have h3 : cfagdDecreaseConst params * ‖g k (x k)‖ ^ 2 ≤
        params.c₁ * η k * ‖g k (x k)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (backtracking_factor_ge params hη_bt) hgnorm_pos.le
    linarith

/-- Monotone non-increase of objective values along any CFAGD run (`main.tex:409`). -/
theorem cfagd_antitone {params : CFAGDParams} {f : E → ℝ} {g : ℕ → E → E}
    {x : ℕ → E} {η ς b : ℕ → ℝ} (hrun : IsCFAGDRun params f g x η ς b) :
    Antitone (fun k ↦ f (x k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hdec := cfagd_step_sufficient_decrease hrun k
  have hnonneg : 0 ≤ cfagdDecreaseConst params * ‖g k (x k)‖ ^ 2 :=
    mul_nonneg (cfagdDecreaseConst_pos params).le (sq_nonneg _)
  linarith

/-- Every CFAGD iterate remains in the initial sublevel set `{y | f y ≤ f (x 0)}`
(`main.tex:409`). -/
theorem cfagd_mem_sublevel {params : CFAGDParams} {f : E → ℝ} {g : ℕ → E → E}
    {x : ℕ → E} {η ς b : ℕ → ℝ} (hrun : IsCFAGDRun params f g x η ς b) (k : ℕ) :
    x k ∈ {y | f y ≤ f (x 0)} :=
  cfagd_antitone hrun (Nat.zero_le k)

/-- Square-summability of fractional gradient norms along a lower-bounded CFAGD run. -/
theorem cfagd_summable_grad_norm_sq {params : CFAGDParams} {f : E → ℝ} {g : ℕ → E → E}
    {x : ℕ → E} {η ς b : ℕ → ℝ} (hrun : IsCFAGDRun params f g x η ς b)
    (hbdd : BddBelow (Set.range (fun k ↦ f (x k)))) :
    Summable (fun k ↦ ‖g k (x k)‖ ^ 2) := by
  obtain ⟨B, hB⟩ := hbdd
  have hM0 := cfagdDecreaseConst_pos params
  refine summable_of_sum_range_le (c := (f (x 0) - B) / cfagdDecreaseConst params)
    (fun k ↦ sq_nonneg _) fun N ↦ ?_
  have htel :
      ∑ k ∈ Finset.range N, (f (x k) - f (x (k + 1))) = f (x 0) - f (x N) := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hsum :
      ∑ k ∈ Finset.range N, cfagdDecreaseConst params * ‖g k (x k)‖ ^ 2 ≤
        ∑ k ∈ Finset.range N, (f (x k) - f (x (k + 1))) :=
    Finset.sum_le_sum fun k _ ↦ cfagd_step_sufficient_decrease hrun k
  have hBN : B ≤ f (x N) := hB ⟨N, rfl⟩
  rw [← Finset.mul_sum, htel] at hsum
  exact (le_div_iff₀' hM0).mpr (by linarith)

/-- Convergence of fractional gradient norms to zero (`main.tex:469`). -/
theorem cfagd_tendsto_grad_norm_zero {params : CFAGDParams} {f : E → ℝ} {g : ℕ → E → E}
    {x : ℕ → E} {η ς b : ℕ → ℝ} (hrun : IsCFAGDRun params f g x η ς b)
    (hbdd : BddBelow (Set.range (fun k ↦ f (x k)))) :
    Tendsto (fun k ↦ ‖g k (x k)‖) atTop (𝓝 0) := by
  have hsq : Tendsto (fun k ↦ ‖g k (x k)‖ ^ 2) atTop (𝓝 0) :=
    (cfagd_summable_grad_norm_sq hrun hbdd).tendsto_atTop_zero
  have hsqrt : Tendsto (fun k ↦ Real.sqrt (‖g k (x k)‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- Convergence of consecutive objective differences `f (x (k + 1)) - f (x k)` to zero
(`main.tex:409`). -/
theorem cfagd_tendsto_diff_zero {params : CFAGDParams} {f : E → ℝ} {g : ℕ → E → E}
    {x : ℕ → E} {η ς b : ℕ → ℝ} (hrun : IsCFAGDRun params f g x η ς b)
    (hbdd : BddBelow (Set.range (fun k ↦ f (x k)))) :
    Tendsto (fun k ↦ f (x (k + 1)) - f (x k)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (⨅ k, f (x k))) :=
    tendsto_atTop_ciInf (cfagd_antitone hrun) hbdd
  have hlim_succ : Tendsto (fun k ↦ f (x (k + 1))) atTop (𝓝 (⨅ k, f (x k))) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  simpa using hlim_succ.sub hlim

/-- Boundedness of sublevel sets of a lower-bounded strongly convex function on any real normed
space (`main.tex:409`), proved via midpoint strong convexity. -/
theorem strongConvexOn_sublevel_bounded {s : Set E} {m : ℝ} {f : E → ℝ} {x₀ : E}
    (hf : StrongConvexOn s m f) (hm : 0 < m) (hx₀ : x₀ ∈ s)
    (hlow : ∃ B, ∀ y ∈ s, B ≤ f y) :
    Bornology.IsBounded {y ∈ s | f y ≤ f x₀} := by
  obtain ⟨B, hB⟩ := hlow
  have hBx₀ : B ≤ f x₀ := hB x₀ hx₀
  set R : ℝ := Real.sqrt (8 * (f x₀ - B) / m)
  refine isBounded_iff_forall_norm_le.mpr ⟨R + ‖x₀‖, fun y hy ↦ ?_⟩
  rcases hy with ⟨hy_s, hfy⟩
  have hmid_mem : (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • y ∈ s :=
    hf.1 hx₀ hy_s (by norm_num) (by norm_num) (by norm_num)
  have hmid_ineq := hf.2 hx₀ hy_s (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hmid_ineq
  have hBmid : B ≤ f ((1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • y) := hB _ hmid_mem
  have hdist_sq : ‖x₀ - y‖ ^ 2 ≤ 8 * (f x₀ - B) / m := by
    rw [le_div_iff₀ hm]
    linarith
  have hdist : ‖y - x₀‖ ≤ R := by
    rw [norm_sub_rev]
    exact Real.le_sqrt_of_sq_le hdist_sq
  have hnorm_le : ‖y‖ ≤ ‖y - x₀‖ + ‖x₀‖ := by
    simpa [sub_add_cancel] using norm_add_le (y - x₀) x₀
  linarith

/-- Along any strictly monotone subsequence `φ`, if the fractional gradients
`g (φ j) (x (φ j))` converge to `gStar`, then `gStar = 0`. -/
theorem theorem1_subseq_grad_tendsto_zero {params : CFAGDParams} {f : E → ℝ} {g : ℕ → E → E}
    {x : ℕ → E} {η ς b : ℕ → ℝ} (hrun : IsCFAGDRun params f g x η ς b)
    (hbdd : BddBelow (Set.range (fun k ↦ f (x k))))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {gStar : E}
    (hg : Tendsto (fun j ↦ g (φ j) (x (φ j))) atTop (𝓝 gStar)) :
    gStar = 0 := by
  have hnorm0 : Tendsto (fun j ↦ ‖g (φ j) (x (φ j))‖) atTop (𝓝 0) :=
    (cfagd_tendsto_grad_norm_zero hrun hbdd).comp hφ.tendsto_atTop
  have hnormStar : Tendsto (fun j ↦ ‖g (φ j) (x (φ j))‖) atTop (𝓝 ‖gStar‖) :=
    hg.norm
  exact norm_eq_zero.mp (tendsto_nhds_unique hnormStar hnorm0)

/-- Stationarity at accumulation points: for a stationary fractional gradient operator
`g k = grad` continuous at `xStar`, any accumulation point `xStar` of `{x k}` satisfies
`grad xStar = 0`. -/
theorem theorem1_accumulation_stationary {params : CFAGDParams} {f : E → ℝ}
    {grad : E → E} {x : ℕ → E} {η ς b : ℕ → ℝ}
    (hrun : IsCFAGDRun params f (fun _ ↦ grad) x η ς b)
    (hbdd : BddBelow (Set.range (fun k ↦ f (x k))))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xStar : E}
    (hx : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 xStar))
    (hgrad : ContinuousAt grad xStar) :
    grad xStar = 0 :=
  theorem1_subseq_grad_tendsto_zero hrun hbdd hφ (hgrad.tendsto.comp hx)

end NormedConvergence

/-! ### Theorem 4.2: Polyak--Łojasiewicz Inequality and Linear Convergence -/

section InnerProductConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Polyak--Łojasiewicz inequality (`\eqref{equation12}`, `main.tex:482`): from the strong
convexity quadratic lower bound `f y - f xStar ≤ ⟪g y, y - xStar⟫_ℝ - (m / 2) * ‖y - xStar‖ ^ 2`
with `0 < m`, deduce `2 * m * (f y - f xStar) ≤ ‖g y‖ ^ 2`. -/
theorem polyak_lojasiewicz_of_strongConvex_quadLower {f : E → ℝ} {g : E → E} {m : ℝ} {xStar y : E}
    (hquad : f y - f xStar ≤ ⟪g y, y - xStar⟫_ℝ - (m / 2) * ‖y - xStar‖ ^ 2)
    (hm : 0 < m) :
    2 * m * (f y - f xStar) ≤ ‖g y‖ ^ 2 := by
  have hcs : ⟪g y, y - xStar⟫_ℝ ≤ ‖g y‖ * ‖y - xStar‖ := real_inner_le_norm (g y) (y - xStar)
  have hsq : 0 ≤ (‖g y‖ - m * ‖y - xStar‖) ^ 2 := sq_nonneg _
  nlinarith

/-- Extracts the quadratic lower inequality from `HasTwoSidedQuadBoundOn f g m M s`. -/
theorem strongConvex_quadLower_of_twoSidedQuadBound {f : E → ℝ} {g : E → E} {m M : ℝ} {s : Set E}
    (hbnd : HasTwoSidedQuadBoundOn f g m M s) {xStar y : E} (hxStar : xStar ∈ s) (hy : y ∈ s) :
    f y - f xStar ≤ ⟪g y, y - xStar⟫_ℝ - (m / 2) * ‖y - xStar‖ ^ 2 := by
  have h := (hbnd y hy xStar hxStar).1
  rw [← neg_sub y xStar, inner_neg_right, norm_neg] at h
  linarith

/-- Quadratic growth around a stationary point `xStar` (`g xStar = 0`) under
`HasTwoSidedQuadBoundOn f g m M s`. -/
theorem quadGrowth_of_twoSidedQuadBound_stationary {f : E → ℝ} {g : E → E} {m M : ℝ} {s : Set E}
    (hbnd : HasTwoSidedQuadBoundOn f g m M s) {xStar y : E}
    (hxStar : xStar ∈ s) (hy : y ∈ s) (hstat : g xStar = 0) :
    f xStar + (m / 2) * ‖y - xStar‖ ^ 2 ≤ f y := by
  have h := (hbnd xStar hxStar y hy).1
  rw [hstat, inner_zero_left, add_zero] at h
  exact h

/-- Linear convergence contraction factor $e_0 := 1 - 2 m M_0$ (`main.tex:484`), defined using
the sharp sufficient decrease constant `cfagdDecreaseConst params`. -/
@[expose] noncomputable def cfagdContractionFactor (params : CFAGDParams) : ℝ :=
  1 - 2 * params.m * cfagdDecreaseConst params

/-- Definitional unfolding of `cfagdContractionFactor`. -/
lemma cfagdContractionFactor_def (params : CFAGDParams) :
    cfagdContractionFactor params = 1 - 2 * params.m * cfagdDecreaseConst params := rfl

/-- Evaluation of `cfagdContractionFactor`. -/
@[simp]
theorem cfagdContractionFactor_apply (params : CFAGDParams) :
    cfagdContractionFactor params = 1 - 2 * params.m * cfagdDecreaseConst params := rfl

/-- For every valid `CFAGDParams`, `cfagdContractionFactor params` lies strictly in `(0, 1)`. -/
theorem cfagdContractionFactor_mem_Ioo (params : CFAGDParams) :
    cfagdContractionFactor params ∈ Set.Ioo 0 1 := by
  rw [cfagdContractionFactor_def, Set.mem_Ioo]
  have hM0_pos := cfagdDecreaseConst_pos params
  have hM0_le := cfagdDecreaseConst_le_right params
  have hm_pos := params.hm_pos
  have hM_pos := params.hM_pos
  have hprod_pos : 0 < 2 * params.m * cfagdDecreaseConst params := by positivity
  have hratio_le : params.m / params.M ≤ 1 := (div_le_one hM_pos).mpr params.hm_le_M
  have hc1_two : 2 * params.c₁ ≤ 1 := by linarith [params.hc₁_le]
  have hprod_lt : 2 * params.m * cfagdDecreaseConst params < 1 := by
    calc
      2 * params.m * cfagdDecreaseConst params
        ≤ 2 * params.m * (params.c₁ * params.σ / params.M) :=
          mul_le_mul_of_nonneg_left hM0_le (by positivity)
      _ = (2 * params.c₁) * (params.m / params.M) * params.σ := by ring
      _ ≤ 1 * 1 * params.σ := by
          have h1 : (2 * params.c₁) * (params.m / params.M) ≤ 1 * 1 :=
            mul_le_mul hc1_two hratio_le (div_nonneg hm_pos.le hM_pos.le) zero_le_one
          exact mul_le_mul_of_nonneg_right h1 params.hσ_pos.le
      _ = params.σ := by ring
      _ < 1 := params.hσ_lt
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity of `cfagdContractionFactor params`. -/
theorem cfagdContractionFactor_pos (params : CFAGDParams) :
    0 < cfagdContractionFactor params :=
  (cfagdContractionFactor_mem_Ioo params).1

/-- Strict upper bound `cfagdContractionFactor params < 1`. -/
theorem cfagdContractionFactor_lt_one (params : CFAGDParams) :
    cfagdContractionFactor params < 1 :=
  (cfagdContractionFactor_mem_Ioo params).2

/-- One-step objective contraction (`main.tex:489`):
`f (x (k + 1)) - f xStar ≤ cfagdContractionFactor params * (f (x k) - f xStar)`. -/
theorem theorem2_one_step_contraction {params : CFAGDParams} {f : E → ℝ} {g : ℕ → E → E}
    {x : ℕ → E} {η ς b : ℕ → ℝ} (hrun : IsCFAGDRun params f g x η ς b)
    {xStar : E} {k : ℕ}
    (hquad : f (x k) - f xStar ≤ ⟪g k (x k), x k - xStar⟫_ℝ - (params.m / 2) * ‖x k - xStar‖ ^ 2) :
    f (x (k + 1)) - f xStar ≤ cfagdContractionFactor params * (f (x k) - f xStar) := by
  have hpl := polyak_lojasiewicz_of_strongConvex_quadLower hquad params.hm_pos
  have hdec := cfagd_step_sufficient_decrease hrun k
  have hM0 := cfagdDecreaseConst_pos params
  have hmul : cfagdDecreaseConst params * (2 * params.m * (f (x k) - f xStar)) ≤
      cfagdDecreaseConst params * ‖g k (x k)‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hpl hM0.le
  rw [cfagdContractionFactor_def]
  linarith

/-- Any subsequential limit `L` of an antitone sequence `u : ℕ → ℝ` is a global lower bound for
`u`. -/
theorem antitone_le_of_tendsto_subseq {u : ℕ → ℝ} (hu : Antitone u) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {L : ℝ} (hlim : Tendsto (fun j ↦ u (φ j)) atTop (𝓝 L)) (k : ℕ) :
    L ≤ u k :=
  le_of_tendsto hlim
    (Filter.eventually_atTop.mpr ⟨k, fun j hj ↦ hu (le_trans hj (hφ.id_le j))⟩)

/-- Linear convergence of objective values along a CFAGD run:
`f (x k) - f xStar ≤ cfagdContractionFactor params ^ k * (f (x 0) - f xStar)` for all `k`, and
`f (x k) → f xStar` as `k → ∞`. -/
theorem theorem2_linear_convergence {params : CFAGDParams} {f : E → ℝ} {g : ℕ → E → E}
    {x : ℕ → E} {η ς b : ℕ → ℝ} (hrun : IsCFAGDRun params f g x η ς b)
    {xStar : E}
    (hquad : ∀ k,
      f (x k) - f xStar ≤ ⟪g k (x k), x k - xStar⟫_ℝ - (params.m / 2) * ‖x k - xStar‖ ^ 2)
    (hmin : ∀ k, f xStar ≤ f (x k)) :
    (∀ k, f (x k) - f xStar ≤ cfagdContractionFactor params ^ k * (f (x 0) - f xStar)) ∧
      Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xStar)) := by
  have he_pos := cfagdContractionFactor_pos params
  have he_lt := cfagdContractionFactor_lt_one params
  have hrate :
      ∀ k, f (x k) - f xStar ≤ cfagdContractionFactor params ^ k * (f (x 0) - f xStar) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        f (x (k + 1)) - f xStar
          ≤ cfagdContractionFactor params * (f (x k) - f xStar) :=
            theorem2_one_step_contraction hrun (hquad k)
        _ ≤ cfagdContractionFactor params *
              (cfagdContractionFactor params ^ k * (f (x 0) - f xStar)) :=
            mul_le_mul_of_nonneg_left ih he_pos.le
        _ = cfagdContractionFactor params ^ (k + 1) * (f (x 0) - f xStar) := by
            rw [pow_succ']
            ring
  refine ⟨hrate, ?_⟩
  have hpow : Tendsto (fun k ↦ cfagdContractionFactor params ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one he_pos.le he_lt
  have hrhs : Tendsto (fun k ↦ cfagdContractionFactor params ^ k * (f (x 0) - f xStar))
      atTop (𝓝 0) := by
    simpa using hpow.mul_const (f (x 0) - f xStar)
  have hdiff : Tendsto (fun k ↦ f (x k) - f xStar) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun k ↦ sub_nonneg.mpr (hmin k)) hrate
  simpa using hdiff.add_const (f xStar)

/-- Linear convergence rate for the squared iterate distance to `xStar`:
`‖x k - xStar‖ ^ 2 ≤ (2 / params.m) * cfagdContractionFactor params ^ k * (f (x 0) - f xStar)`. -/
theorem theorem2_iterate_linear_convergence {params : CFAGDParams} {f : E → ℝ} {g : ℕ → E → E}
    {x : ℕ → E} {η ς b : ℕ → ℝ} (hrun : IsCFAGDRun params f g x η ς b)
    {xStar : E}
    (hquad : ∀ k,
      f (x k) - f xStar ≤ ⟪g k (x k), x k - xStar⟫_ℝ - (params.m / 2) * ‖x k - xStar‖ ^ 2)
    (hgrowth : ∀ k, f xStar + (params.m / 2) * ‖x k - xStar‖ ^ 2 ≤ f (x k))
    (k : ℕ) :
    ‖x k - xStar‖ ^ 2 ≤
      (2 / params.m) * cfagdContractionFactor params ^ k * (f (x 0) - f xStar) := by
  have hmin : ∀ j, f xStar ≤ f (x j) := fun j ↦ by
    have hnonneg : 0 ≤ (params.m / 2) * ‖x j - xStar‖ ^ 2 := by
      have := params.hm_pos
      positivity
    linarith [hgrowth j]
  have hobj := (theorem2_linear_convergence hrun hquad hmin).1 k
  have h1 : (params.m / 2) * ‖x k - xStar‖ ^ 2 ≤
      cfagdContractionFactor params ^ k * (f (x 0) - f xStar) := by
    linarith [hgrowth k]
  have hm_half : 0 < params.m / 2 := half_pos params.hm_pos
  have h2 := (le_div_iff₀' hm_half).mpr h1
  calc
    ‖x k - xStar‖ ^ 2
      ≤ cfagdContractionFactor params ^ k * (f (x 0) - f xStar) / (params.m / 2) := h2
    _ = (2 / params.m) * cfagdContractionFactor params ^ k * (f (x 0) - f xStar) := by
      field_simp [params.hm_pos.ne']

/-- Convergence of the iterates `x k` to `xStar` under the quadratic growth and strong-convexity
hypotheses along a CFAGD run. -/
theorem theorem2_tendsto_minimizer {params : CFAGDParams} {f : E → ℝ} {g : ℕ → E → E}
    {x : ℕ → E} {η ς b : ℕ → ℝ} (hrun : IsCFAGDRun params f g x η ς b)
    {xStar : E}
    (hquad : ∀ k,
      f (x k) - f xStar ≤ ⟪g k (x k), x k - xStar⟫_ℝ - (params.m / 2) * ‖x k - xStar‖ ^ 2)
    (hgrowth : ∀ k, f xStar + (params.m / 2) * ‖x k - xStar‖ ^ 2 ≤ f (x k)) :
    Tendsto x atTop (𝓝 xStar) := by
  have he_pos := cfagdContractionFactor_pos params
  have he_lt := cfagdContractionFactor_lt_one params
  have hpow : Tendsto (fun k ↦ cfagdContractionFactor params ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one he_pos.le he_lt
  have hrhs : Tendsto
      (fun k ↦ (2 / params.m) * cfagdContractionFactor params ^ k * (f (x 0) - f xStar))
      atTop (𝓝 0) := by
    have hmul := (hpow.const_mul (2 / params.m)).mul_const (f (x 0) - f xStar)
    simpa [mul_assoc] using hmul
  have hsq : Tendsto (fun k ↦ ‖x k - xStar‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ sq_nonneg _) (theorem2_iterate_linear_convergence hrun hquad hgrowth)
  have hnorm : Tendsto (fun k ↦ ‖x k - xStar‖) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun k ↦ Real.sqrt (‖x k - xStar‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

/-! ### Concrete Joint-Satisfiability Witness on `remark31Quad` -/

/-- Concrete CFAGD parameter bundle for `remark31Quad` with `c₁ = 1 / 4`, `σ = 1 / 2`,
`m = 3 / 2`, and `M = 9`. -/
private noncomputable def remark31WitnessParams : CFAGDParams where
  c₁ := 1 / 4
  σ := 1 / 2
  m := 3 / 2
  M := 9
  hc₁_pos := by norm_num
  hc₁_le := by norm_num
  hσ_pos := by norm_num
  hσ_lt := by norm_num
  hm_pos := by norm_num
  hm_le_M := by norm_num

/-- Concrete CFAGD iterate sequence on `remark31Quad` initialized at `0` with constant base
step size `η = 1 / 9` and upper-curvature model `b_k = 9 (1/9)^2 ‖∇f(x^k)‖^2`. -/
private noncomputable def remark31WitnessSeq : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => 0
  | k + 1 =>
    remark31WitnessSeq k + (1 / 9 : ℝ) • cfagdDirection (remark31Grad (remark31WitnessSeq k))

/-- Concrete curvature estimates `b_k` along `remark31WitnessSeq`. -/
private noncomputable def remark31WitnessB (k : ℕ) : ℝ :=
  9 * (1 / 9 : ℝ) ^ 2 * ‖remark31Grad (remark31WitnessSeq k)‖ ^ 2

/-- Concrete optimal scaling sequence `ς_k` along `remark31WitnessSeq`. -/
private noncomputable def remark31WitnessSigma (k : ℕ) : ℝ :=
  optimalScaling ((1 / 9 : ℝ) * ‖remark31Grad (remark31WitnessSeq k)‖ ^ 2) (remark31WitnessB k)

/-- Verification that `remark31WitnessSeq` satisfies `IsCFAGDRun` for `remark31Quad`. -/
private theorem remark31Witness_isCFAGDRun :
    IsCFAGDRun remark31WitnessParams remark31Quad (fun _ ↦ remark31Grad)
      remark31WitnessSeq (fun _ ↦ 1 / 9) remark31WitnessSigma remark31WitnessB := by
  intro k
  dsimp only [remark31WitnessParams, remark31WitnessB, remark31WitnessSigma]
  refine ⟨by norm_num, by norm_num, Or.inr (by norm_num), ?_, le_rfl, ?_, ?_, ?_, ?_⟩
  · have hgnorm : 0 ≤ ‖remark31Grad (remark31WitnessSeq k)‖ ^ 2 := sq_nonneg _
    nlinarith
  · intro _
    rfl
  · intro _
    have hdiff : (1 / 9 : ℝ) * ‖remark31Grad (remark31WitnessSeq k)‖ ^ 2 -
        9 * (1 / 9 : ℝ) ^ 2 * ‖remark31Grad (remark31WitnessSeq k)‖ ^ 2 = 0 := by ring
    rw [hdiff, zero_pow two_ne_zero, zero_div, sub_zero]
    rfl
  · intro hg
    simp [remark31WitnessSeq, cfagdDirection_apply, hg]
  · have hstep := hasTwoSidedQuadBoundOn_remark31Quad.step_bounds
      (mem_univ (remark31WitnessSeq k))
      (mem_univ (remark31WitnessSeq k +
        (1 / 9 : ℝ) • cfagdDirection (remark31Grad (remark31WitnessSeq k))))
    have hhigh := hstep.2
    rw [cfagdDirection_apply] at hhigh ⊢
    rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_neg] at hhigh
    linarith

/-- Joint-satisfiability witness on the two-dimensional strongly convex quadratic benchmark
`remark31Quad`: starting at `0` with `c₁ = 1 / 4`, `σ = 1 / 2`, `m = 3 / 2`, `M = 9`, and
`η k = 1 / 9`, there exists a valid `IsCFAGDRun` satisfying the strong-convexity, sublevel
boundedness, vanishing gradient norm, and linear convergence conclusions simultaneously. -/
theorem exists_cfagd_joint_witness_remark31Quad :
    ∃ (params : CFAGDParams) (x : ℕ → EuclideanSpace ℝ (Fin 2)) (η ς b : ℕ → ℝ),
      params.c₁ = 1 / 4 ∧
      params.σ = 1 / 2 ∧
      params.m = 3 / 2 ∧
      params.M = 9 ∧
      (∀ k, η k = 1 / 9) ∧
      x 0 = 0 ∧
      IsCFAGDRun params remark31Quad (fun _ ↦ remark31Grad) x η ς b ∧
      StrongConvexOn Set.univ params.m remark31Quad ∧
      Bornology.IsBounded
        {y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) |
          remark31Quad y ≤ remark31Quad (x 0)} ∧
      Tendsto (fun k ↦ ‖remark31Grad (x k)‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ remark31Quad (x k)) atTop (𝓝 (-19 / 15)) ∧
      Tendsto x atTop (𝓝 remark31Minimizer) := by
  refine ⟨remark31WitnessParams, remark31WitnessSeq, fun _ ↦ 1 / 9,
    remark31WitnessSigma, remark31WitnessB,
    rfl, rfl, rfl, rfl, fun _ ↦ rfl, rfl, remark31Witness_isCFAGDRun,
    strongConvexOn_remark31Quad, ?_, ?_, ?_, ?_⟩
  · exact strongConvexOn_sublevel_bounded strongConvexOn_remark31Quad (by norm_num)
      (mem_univ _) ⟨-19 / 15, fun y _ ↦ remark31Minimizer_isMin y⟩
  · exact cfagd_tendsto_grad_norm_zero remark31Witness_isCFAGDRun
      ⟨-19 / 15, fun _ ⟨k, hk⟩ ↦ hk ▸ remark31Minimizer_isMin _⟩
  · have hquad : ∀ k,
        remark31Quad (remark31WitnessSeq k) - remark31Quad remark31Minimizer ≤
          ⟪remark31Grad (remark31WitnessSeq k),
            remark31WitnessSeq k - remark31Minimizer⟫_ℝ -
          (remark31WitnessParams.m / 2) *
            ‖remark31WitnessSeq k - remark31Minimizer‖ ^ 2 := fun k ↦
      strongConvex_quadLower_of_twoSidedQuadBound hasTwoSidedQuadBoundOn_remark31Quad
        (mem_univ _) (mem_univ _)
    have hmin : ∀ k, remark31Quad remark31Minimizer ≤ remark31Quad (remark31WitnessSeq k) :=
      fun k ↦ by
        rw [remark31Quad_minimizer]
        exact remark31Minimizer_isMin _
    have hconv := (theorem2_linear_convergence remark31Witness_isCFAGDRun hquad hmin).2
    rwa [remark31Quad_minimizer] at hconv
  · have hquad : ∀ k,
        remark31Quad (remark31WitnessSeq k) - remark31Quad remark31Minimizer ≤
          ⟪remark31Grad (remark31WitnessSeq k),
            remark31WitnessSeq k - remark31Minimizer⟫_ℝ -
          (remark31WitnessParams.m / 2) *
            ‖remark31WitnessSeq k - remark31Minimizer‖ ^ 2 := fun k ↦
      strongConvex_quadLower_of_twoSidedQuadBound hasTwoSidedQuadBoundOn_remark31Quad
        (mem_univ _) (mem_univ _)
    have hgrowth : ∀ k,
        remark31Quad remark31Minimizer +
          (remark31WitnessParams.m / 2) *
            ‖remark31WitnessSeq k - remark31Minimizer‖ ^ 2 ≤
        remark31Quad (remark31WitnessSeq k) := fun k ↦
      quadGrowth_of_twoSidedQuadBound_stationary hasTwoSidedQuadBoundOn_remark31Quad
        (mem_univ _) (mem_univ _) remark31Grad_minimizer
    exact theorem2_tendsto_minimizer remark31Witness_isCFAGDRun hquad hgrowth

end InnerProductConvergence

end Papers.arxiv_2608_24766
