module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Cianchi, Reza Rahimi Baghbadorani,
   Anibal Sanjab, Sergio Grammatico, "Learning-Based Stackelberg Equilibrium Seeking with
   Application to Demand-Side Energy Management", arXiv:2605.00588,
   https://arxiv.org/abs/2605.00588. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00588.Formulation

/-!
# Parametric Surrogate Estimation and Trust-Region Approximation Bounds

This module formalizes Section III-B of `arXiv:2605.00588` under standard Lean axioms:

1. **Empirical suboptimality loss (Equation (11))**:
   `empiricalSuboptLoss` measuring mean squared leader-objective discrepancy across `M` collected
   tariff-response pairs (including the `M = 2 * K` two-point sample schedule), nonnegativity
   (`empiricalSuboptLoss_nonneg`), vanishing at exact lower-level parameters
   (`empiricalSuboptLoss_eq_zero_of_exact`), and pointwise objective-agreement equivalence for
   `0 < M` (`empiricalSuboptLoss_eq_zero_iff`).
2. **Uniform trust-region Lipschitzness and surrogate attainment**:
   `trustRegionObjLipConst`, uniform Lipschitz bounds for `leaderObj` in the follower response on
   closed and open trust-region balls (`norm_leaderObj_sub_le_of_mem_closedBall`,
   `norm_leaderObj_sub_le_of_mem_ball`), and existence of a trust-region minimizer of the
   estimated Stackelberg objective (`exists_isMinOn_surrogate_closedBall`).
3. **Theorem 2 — Local surrogate validity and trust-region objective jump bounds
   (Equations (12)–(13))**:
   uniform response error bounds on trust-region balls (`theorem2_exists_ball_response_bound`,
   `theorem2_exists_openBall_response_bound`, `theorem2_forall_eps_of_interp`), general and
   interpolating trust-region objective jump bounds (`theorem2_jump_bound_general`,
   `theorem2_jump_bound_of_interp`, `theorem2_jump_bound_of_interp_openBall`), and the combined
   Theorem 2 formulations (`theorem2_combined`, `theorem2_combined_of_interp`).
4. **Proof-step fidelity analysis at zero tariff**:
   `leaderObj_zero_left` and `theorem2_zero_loss_without_interp_counterexample`, showing on a
   compact nonempty-interior polyhedral instance that zero empirical suboptimality loss at `y_k = 0`
   does not force response interpolation `paramResponse ... Θ_A_hat Θ_b_hat 0 = x_k`, explaining why
   response interpolation (or `δ₀ ≤ ε`) is required in the proof of Theorem 2.

## Main declarations

- `empiricalSuboptLoss`, `empiricalSuboptLoss_def`, `empiricalSuboptLoss_twoMul_def`,
  `empiricalSuboptLoss_nonneg`, `empiricalSuboptLoss_eq_zero_of_exact`,
  `empiricalSuboptLoss_exactData_eq_zero`, `empiricalSuboptLoss_eq_zero_iff`,
  `empiricalSuboptLoss_twoMul_eq_zero_iff`.
- `trustRegionObjLipConst`, `trustRegionObjLipConst_def`, `trustRegionObjLipConst_nonneg`,
  `norm_leaderObj_sub_le_of_mem_closedBall`, `norm_leaderObj_sub_le_of_mem_ball`,
  `lipschitzWith_leaderObj_right_of_mem_closedBall`, `exists_isMinOn_surrogate_closedBall`.
- `norm_paramResponse_sub_le`, `theorem2_exists_ball_response_bound`,
  `theorem2_exists_openBall_response_bound`, `theorem2_forall_eps_of_interp`,
  `theorem2_forall_eps_openBall_of_interp`, `theorem2_jump_bound_general`,
  `theorem2_jump_bound_general_openBall`, `theorem2_jump_bound_of_interp`,
  `theorem2_jump_bound_of_interp_openBall`, `theorem2_combined_of_interp`, `theorem2_combined`.
- `leaderObj_zero_left`, `theorem2_zero_loss_without_interp_counterexample`.

## Source correspondence

Anchored to `main.tex` (Section III-B, lines 269–293):
- Equation (11) (lines 272–275): `empiricalSuboptLoss`, `empiricalSuboptLoss_nonneg`,
  `empiricalSuboptLoss_eq_zero_of_exact`, `empiricalSuboptLoss_eq_zero_iff`.
- Theorem 2, Equations (12)–(13) & proof (lines 278–292): `trustRegionObjLipConst`,
  `norm_leaderObj_sub_le_of_mem_closedBall`, `exists_isMinOn_surrogate_closedBall`,
  `theorem2_exists_ball_response_bound`, `theorem2_forall_eps_of_interp`,
  `theorem2_jump_bound_of_interp`, `theorem2_jump_bound_general`, `theorem2_combined`,
  `theorem2_zero_loss_without_interp_counterexample`.
-/

public section

open Filter Set Topology Matrix
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_00588

/-! ### Part 1: Empirical Suboptimality Loss -/

section EmpiricalLoss
variable {q T M : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Empirical suboptimality loss
$\frac{1}{M}\sum_{k=1}^M \bigl(J_0(y_k, x_k) - J_0(y_k, x^*(y_k; \hat{\Theta}_A, \hat{\Theta}_b))
\bigr)^2$ on a finite tariff-response dataset `D` (with $M = 2K$ in Equation (11)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def empiricalSuboptLoss (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (μ lam yBar : ℝ) (D : Fin M → TariffSpace T × EuclideanSpace ℝ ι)
    (Θ_A_hat : Matrix ι (Fin T) ℝ) (Θ_b_hat : EuclideanSpace ℝ ι) : ℝ :=
  (1 / (M : ℝ)) * ∑ k : Fin M,
    (leaderObj A Λ μ lam yBar (D k).1 (D k).2 -
      leaderObj A Λ μ lam yBar (D k).1 (paramResponse G h hne Θ_A_hat Θ_b_hat (D k).1)) ^ 2

/-- Definitional unfolding of `empiricalSuboptLoss`. -/
theorem empiricalSuboptLoss_def (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (μ lam yBar : ℝ) (D : Fin M → TariffSpace T × EuclideanSpace ℝ ι)
    (Θ_A_hat : Matrix ι (Fin T) ℝ) (Θ_b_hat : EuclideanSpace ℝ ι) :
    empiricalSuboptLoss G h hne A Λ μ lam yBar D Θ_A_hat Θ_b_hat =
      (1 / (M : ℝ)) * ∑ k : Fin M,
        (leaderObj A Λ μ lam yBar (D k).1 (D k).2 -
          leaderObj A Λ μ lam yBar (D k).1 (paramResponse G h hne Θ_A_hat Θ_b_hat (D k).1)) ^ 2 :=
  rfl

/-- Explicit `2 * K`-sample specialization of `empiricalSuboptLoss` matching Equation (11). -/
theorem empiricalSuboptLoss_twoMul_def {K : ℕ} (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (μ lam yBar : ℝ) (D : Fin (2 * K) → TariffSpace T × EuclideanSpace ℝ ι)
    (Θ_A_hat : Matrix ι (Fin T) ℝ) (Θ_b_hat : EuclideanSpace ℝ ι) :
    empiricalSuboptLoss G h hne A Λ μ lam yBar D Θ_A_hat Θ_b_hat =
      (1 / ((2 * K : ℕ) : ℝ)) * ∑ k : Fin (2 * K),
        (leaderObj A Λ μ lam yBar (D k).1 (D k).2 -
          leaderObj A Λ μ lam yBar (D k).1 (paramResponse G h hne Θ_A_hat Θ_b_hat (D k).1)) ^ 2 :=
  rfl

/-- `empiricalSuboptLoss` is always nonnegative. -/
theorem empiricalSuboptLoss_nonneg (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (μ lam yBar : ℝ) (D : Fin M → TariffSpace T × EuclideanSpace ℝ ι)
    (Θ_A_hat : Matrix ι (Fin T) ℝ) (Θ_b_hat : EuclideanSpace ℝ ι) :
    0 ≤ empiricalSuboptLoss G h hne A Λ μ lam yBar D Θ_A_hat Θ_b_hat :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `empiricalSuboptLoss` vanishes at true parameters `(Θ_A, Θ_b)` whenever every recorded
response `(D k).2` equals `paramResponse G h hne Θ_A Θ_b (D k).1`. -/
theorem empiricalSuboptLoss_eq_zero_of_exact (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (μ lam yBar : ℝ) (D : Fin M → TariffSpace T × EuclideanSpace ℝ ι)
    (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (hexact : ∀ k : Fin M, (D k).2 = paramResponse G h hne Θ_A Θ_b (D k).1) :
    empiricalSuboptLoss G h hne A Λ μ lam yBar D Θ_A Θ_b = 0 := by
  simp [empiricalSuboptLoss_def, hexact]

/-- Specialization of `empiricalSuboptLoss_eq_zero_of_exact` to a noiseless response dataset
`k ↦ (yData k, paramResponse G h hne Θ_A Θ_b (yData k))`. -/
theorem empiricalSuboptLoss_exactData_eq_zero (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (μ lam yBar : ℝ) (yData : Fin M → TariffSpace T)
    (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι) :
    empiricalSuboptLoss G h hne A Λ μ lam yBar
      (fun k ↦ (yData k, paramResponse G h hne Θ_A Θ_b (yData k))) Θ_A Θ_b = 0 :=
  empiricalSuboptLoss_eq_zero_of_exact G h hne A Λ μ lam yBar
    (fun k ↦ (yData k, paramResponse G h hne Θ_A Θ_b (yData k))) Θ_A Θ_b fun _ ↦ rfl

/-- For `0 < M`, `empiricalSuboptLoss` vanishes if and only if the surrogate leader objective
matches the observed leader objective at every sample `k : Fin M`. -/
theorem empiricalSuboptLoss_eq_zero_iff (hM : 0 < M) (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (μ lam yBar : ℝ) (D : Fin M → TariffSpace T × EuclideanSpace ℝ ι)
    (Θ_A_hat : Matrix ι (Fin T) ℝ) (Θ_b_hat : EuclideanSpace ℝ ι) :
    empiricalSuboptLoss G h hne A Λ μ lam yBar D Θ_A_hat Θ_b_hat = 0 ↔
      ∀ k : Fin M, leaderObj A Λ μ lam yBar (D k).1 (D k).2 =
        leaderObj A Λ μ lam yBar (D k).1 (paramResponse G h hne Θ_A_hat Θ_b_hat (D k).1) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [empiricalSuboptLoss_def, mul_eq_zero, one_div, inv_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [hMpos.ne', sub_eq_zero]

/-- Specialization of `empiricalSuboptLoss_eq_zero_iff` to `M = 2 * K` with `0 < K`. -/
theorem empiricalSuboptLoss_twoMul_eq_zero_iff {K : ℕ} (hK : 0 < K) (G : Matrix (Fin q) ι ℝ)
    (h : Fin q → ℝ) (hne : (polyhedron G h).Nonempty) (A : Matrix (Fin T) ι ℝ)
    (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar : ℝ)
    (D : Fin (2 * K) → TariffSpace T × EuclideanSpace ℝ ι)
    (Θ_A_hat : Matrix ι (Fin T) ℝ) (Θ_b_hat : EuclideanSpace ℝ ι) :
    empiricalSuboptLoss G h hne A Λ μ lam yBar D Θ_A_hat Θ_b_hat = 0 ↔
      ∀ k : Fin (2 * K), leaderObj A Λ μ lam yBar (D k).1 (D k).2 =
        leaderObj A Λ μ lam yBar (D k).1 (paramResponse G h hne Θ_A_hat Θ_b_hat (D k).1) :=
  empiricalSuboptLoss_eq_zero_iff (by omega) G h hne A Λ μ lam yBar D Θ_A_hat Θ_b_hat

end EmpiricalLoss

/-! ### Part 2: Uniform Trust-Region Lipschitzness and Surrogate Attainment -/

section TrustRegionLipschitz
variable {q T : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Uniform Lipschitz constant $L = (\|y_k\| + \rho) \|\Lambda A\|$ of `x ↦ leaderObj ... y x`
over tariffs `y` in the trust region around `y_k` of radius `ρ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def trustRegionObjLipConst (A : Matrix (Fin T) ι ℝ)
    (Λ : Matrix (Fin T) (Fin T) ℝ) (y_k : TariffSpace T) (ρ : ℝ) : ℝ :=
  (‖y_k‖ + ρ) * ‖eucLin (Λ * A)‖

/-- Definitional unfolding of `trustRegionObjLipConst`. -/
theorem trustRegionObjLipConst_def (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (y_k : TariffSpace T) (ρ : ℝ) :
    trustRegionObjLipConst A Λ y_k ρ = (‖y_k‖ + ρ) * ‖eucLin (Λ * A)‖ :=
  rfl

/-- `trustRegionObjLipConst` is nonnegative whenever `0 ≤ ρ`. -/
theorem trustRegionObjLipConst_nonneg (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (y_k : TariffSpace T) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ trustRegionObjLipConst A Λ y_k ρ :=
  mul_nonneg (add_nonneg (norm_nonneg y_k) hρ) (norm_nonneg _)

/-- Uniform Lipschitz bound on `leaderObj` in the second argument for every tariff `y` in the
closed trust-region ball `Metric.closedBall y_k ρ`. -/
theorem norm_leaderObj_sub_le_of_mem_closedBall (A : Matrix (Fin T) ι ℝ)
    (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar : ℝ) (y_k : TariffSpace T) {ρ : ℝ}
    {y : TariffSpace T} (hy : y ∈ Metric.closedBall y_k ρ) (x₁ x₂ : EuclideanSpace ℝ ι) :
    |leaderObj A Λ μ lam yBar y x₁ - leaderObj A Λ μ lam yBar y x₂| ≤
      trustRegionObjLipConst A Λ y_k ρ * ‖x₁ - x₂‖ := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  have hy_norm : ‖y‖ ≤ ‖y_k‖ + ρ := by
    have htri : ‖y‖ ≤ ‖y_k‖ + ‖y - y_k‖ := by
      simpa [add_sub_cancel] using norm_add_le y_k (y - y_k)
    linarith
  have hlip : |leaderObj A Λ μ lam yBar y x₁ - leaderObj A Λ μ lam yBar y x₂| ≤
      ‖y‖ * ‖eucLin (Λ * A)‖ * ‖x₁ - x₂‖ := by
    simpa [Real.dist_eq, dist_eq_norm, NNReal.coe_mul, coe_nnNorm] using
      (lipschitzWith_leaderObj_right A Λ μ lam yBar y).dist_le_mul x₁ x₂
  have hmul : ‖y‖ * ‖eucLin (Λ * A)‖ ≤ trustRegionObjLipConst A Λ y_k ρ :=
    mul_le_mul_of_nonneg_right hy_norm (norm_nonneg _)
  exact hlip.trans (mul_le_mul_of_nonneg_right hmul (norm_nonneg _))

/-- Uniform Lipschitz bound on `leaderObj` in the second argument for every tariff `y` in the
open trust-region ball `Metric.ball y_k ρ`. -/
theorem norm_leaderObj_sub_le_of_mem_ball (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (μ lam yBar : ℝ) (y_k : TariffSpace T) {ρ : ℝ} {y : TariffSpace T}
    (hy : y ∈ Metric.ball y_k ρ) (x₁ x₂ : EuclideanSpace ℝ ι) :
    |leaderObj A Λ μ lam yBar y x₁ - leaderObj A Λ μ lam yBar y x₂| ≤
      trustRegionObjLipConst A Λ y_k ρ * ‖x₁ - x₂‖ :=
  norm_leaderObj_sub_le_of_mem_closedBall A Λ μ lam yBar y_k
    (Metric.ball_subset_closedBall hy) x₁ x₂

/-- Global `LipschitzWith` formulation of `norm_leaderObj_sub_le_of_mem_closedBall` on
`Metric.closedBall y_k ρ`. -/
theorem lipschitzWith_leaderObj_right_of_mem_closedBall (A : Matrix (Fin T) ι ℝ)
    (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar : ℝ) (y_k : TariffSpace T) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {y : TariffSpace T} (hy : y ∈ Metric.closedBall y_k ρ) :
    LipschitzWith (Real.toNNReal (trustRegionObjLipConst A Λ y_k ρ))
      (leaderObj A Λ μ lam yBar y) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm,
    Real.coe_toNNReal _ (trustRegionObjLipConst_nonneg A Λ y_k hρ)]
  exact norm_leaderObj_sub_le_of_mem_closedBall A Λ μ lam yBar y_k hy x₁ x₂

/-- For every `0 ≤ ρ`, the estimated Stackelberg objective attains a minimum on the closed
trust-region ball `Metric.closedBall y_k ρ`. -/
theorem exists_isMinOn_surrogate_closedBall (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (Θ_A_hat : Matrix ι (Fin T) ℝ)
    (Θ_b_hat : EuclideanSpace ℝ ι) (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (μ lam yBar : ℝ) (y_k : TariffSpace T) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ yHatStar ∈ Metric.closedBall y_k ρ,
      IsMinOn
        (fun y ↦ leaderObj A Λ μ lam yBar y (paramResponse G h hne Θ_A_hat Θ_b_hat y))
        (Metric.closedBall y_k ρ) yHatStar :=
  (isCompact_closedBall y_k ρ).exists_isMinOn ⟨y_k, Metric.mem_closedBall_self hρ⟩ <| by
    simpa only [← reducedLeaderObj_def] using
      (continuous_reducedLeaderObj G h hne Θ_A_hat Θ_b_hat A Λ μ lam yBar).continuousOn

end TrustRegionLipschitz

/-! ### Part 3: Theorem 2 — Local Surrogate Validity and Objective Jump Bounds -/

section Theorem2Response
variable {q T : ℕ} {ι : Type*} [Fintype ι]

/-- Pointwise response discrepancy bound comparing true and estimated parametric responses at `y`
against their discrepancy at `y_k`. -/
theorem norm_paramResponse_sub_le (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (Θ_A_hat : Matrix ι (Fin T) ℝ) (Θ_b_hat : EuclideanSpace ℝ ι) (y_k y : TariffSpace T) :
    ‖paramResponse G h hne Θ_A Θ_b y - paramResponse G h hne Θ_A_hat Θ_b_hat y‖ ≤
      (‖eucLin Θ_A‖ + ‖eucLin Θ_A_hat‖) * ‖y - y_k‖ +
        ‖paramResponse G h hne Θ_A Θ_b y_k - paramResponse G h hne Θ_A_hat Θ_b_hat y_k‖ := by
  set x := paramResponse G h hne Θ_A Θ_b y
  set xk := paramResponse G h hne Θ_A Θ_b y_k
  set xh := paramResponse G h hne Θ_A_hat Θ_b_hat y
  set xhk := paramResponse G h hne Θ_A_hat Θ_b_hat y_k
  have hx : ‖x - xk‖ ≤ ‖eucLin Θ_A‖ * ‖y - y_k‖ := by
    simpa [x, xk, dist_eq_norm, coe_nnNorm] using
      (lipschitzWith_paramResponse G h hne Θ_A Θ_b).dist_le_mul y y_k
  have hxh : ‖xhk - xh‖ ≤ ‖eucLin Θ_A_hat‖ * ‖y - y_k‖ := by
    rw [norm_sub_rev]
    simpa [xh, xhk, dist_eq_norm, coe_nnNorm] using
      (lipschitzWith_paramResponse G h hne Θ_A_hat Θ_b_hat).dist_le_mul y y_k
  have hdecomp : x - xh = (x - xk) + ((xk - xhk) + (xhk - xh)) := by abel
  have htri : ‖x - xh‖ ≤ ‖x - xk‖ + (‖xk - xhk‖ + ‖xhk - xh‖) := by
    rw [hdecomp]
    exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  linarith

/-- Theorem 2, Part 1 (unconditional closed-ball form): for any true and estimated parameters and
any `y_k`, there exist `ε > 0` and `ρ > 0` such that the parametric response error is bounded by
`ε` on `Metric.closedBall y_k ρ`. -/
theorem theorem2_exists_ball_response_bound (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (Θ_A_hat : Matrix ι (Fin T) ℝ) (Θ_b_hat : EuclideanSpace ℝ ι) (y_k : TariffSpace T) :
    ∃ ε > 0, ∃ ρ > 0, ∀ y ∈ Metric.closedBall y_k ρ,
      ‖paramResponse G h hne Θ_A Θ_b y - paramResponse G h hne Θ_A_hat Θ_b_hat y‖ ≤ ε := by
  let δ₀ := ‖paramResponse G h hne Θ_A Θ_b y_k - paramResponse G h hne Θ_A_hat Θ_b_hat y_k‖
  refine ⟨‖eucLin Θ_A‖ + ‖eucLin Θ_A_hat‖ + δ₀ + 1, by positivity, 1, zero_lt_one, fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  have hlip := norm_paramResponse_sub_le G h hne Θ_A Θ_b Θ_A_hat Θ_b_hat y_k y
  have hmul : (‖eucLin Θ_A‖ + ‖eucLin Θ_A_hat‖) * ‖y - y_k‖ ≤
      (‖eucLin Θ_A‖ + ‖eucLin Θ_A_hat‖) * 1 :=
    mul_le_mul_of_nonneg_left hy (by positivity)
  linarith

/-- Theorem 2, Part 1 (unconditional open-ball form): there exist `ε > 0` and `ρ > 0` such that
the parametric response error is bounded by `ε` on `Metric.ball y_k ρ`. -/
theorem theorem2_exists_openBall_response_bound (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (Θ_A_hat : Matrix ι (Fin T) ℝ) (Θ_b_hat : EuclideanSpace ℝ ι) (y_k : TariffSpace T) :
    ∃ ε > 0, ∃ ρ > 0, ∀ y ∈ Metric.ball y_k ρ,
      ‖paramResponse G h hne Θ_A Θ_b y - paramResponse G h hne Θ_A_hat Θ_b_hat y‖ ≤ ε := by
  obtain ⟨ε, hε, ρ, hρ, hball⟩ :=
    theorem2_exists_ball_response_bound G h hne Θ_A Θ_b Θ_A_hat Θ_b_hat y_k
  exact ⟨ε, hε, ρ, hρ, fun y hy ↦ hball y (Metric.ball_subset_closedBall hy)⟩

/-- Theorem 2, Part 1 (arbitrarily small `ε > 0` under response interpolation at `y_k`): when
`paramResponse G h hne Θ_A_hat Θ_b_hat y_k = paramResponse G h hne Θ_A Θ_b y_k`, for every `ε > 0`
and `ρ = ε / (‖eucLin Θ_A‖ + ‖eucLin Θ_A_hat‖ + 1) > 0`, the response discrepancy is at most `ε`
throughout `Metric.closedBall y_k ρ`. -/
theorem theorem2_forall_eps_of_interp (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (Θ_A_hat : Matrix ι (Fin T) ℝ) (Θ_b_hat : EuclideanSpace ℝ ι) (y_k : TariffSpace T)
    (hinterp : paramResponse G h hne Θ_A_hat Θ_b_hat y_k = paramResponse G h hne Θ_A Θ_b y_k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ y ∈ Metric.closedBall y_k ρ,
      ‖paramResponse G h hne Θ_A Θ_b y - paramResponse G h hne Θ_A_hat Θ_b_hat y‖ ≤ ε := by
  let L := ‖eucLin Θ_A‖ + ‖eucLin Θ_A_hat‖
  have hL : 0 ≤ L := by positivity
  have hL1 : 0 < L + 1 := by linarith
  refine ⟨ε / (L + 1), div_pos hε hL1, fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  have hlip := norm_paramResponse_sub_le G h hne Θ_A Θ_b Θ_A_hat Θ_b_hat y_k y
  rw [hinterp, sub_self, norm_zero, add_zero] at hlip
  calc ‖paramResponse G h hne Θ_A Θ_b y - paramResponse G h hne Θ_A_hat Θ_b_hat y‖
      ≤ L * ‖y - y_k‖ := hlip
    _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hy hL
    _ ≤ (L + 1) * (ε / (L + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hε.le hL1.le)
    _ = ε := mul_div_cancel₀ ε hL1.ne'

/-- Open-ball version of `theorem2_forall_eps_of_interp`. -/
theorem theorem2_forall_eps_openBall_of_interp (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (Θ_A_hat : Matrix ι (Fin T) ℝ) (Θ_b_hat : EuclideanSpace ℝ ι) (y_k : TariffSpace T)
    (hinterp : paramResponse G h hne Θ_A_hat Θ_b_hat y_k = paramResponse G h hne Θ_A Θ_b y_k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ y ∈ Metric.ball y_k ρ,
      ‖paramResponse G h hne Θ_A Θ_b y - paramResponse G h hne Θ_A_hat Θ_b_hat y‖ ≤ ε := by
  obtain ⟨ρ, hρ, hball⟩ :=
    theorem2_forall_eps_of_interp G h hne Θ_A Θ_b Θ_A_hat Θ_b_hat y_k hinterp hε
  exact ⟨ρ, hρ, fun y hy ↦ hball y (Metric.ball_subset_closedBall hy)⟩

end Theorem2Response

section Theorem2Jump
variable {q T : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Theorem 2, Part 2 (general closed-ball jump bound without interpolation): for any surrogate
minimizer `yHatStar ∈ Metric.closedBall y_k ρ` with `0 ≤ ρ`, setting
`δ₀ = ‖paramResponse G h hne Θ_A Θ_b y_k - paramResponse G h hne Θ_A_hat Θ_b_hat y_k‖`, the true
reduced objective increases by at most `trustRegionObjLipConst A Λ y_k ρ * (ε + δ₀)`. -/
theorem theorem2_jump_bound_general (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (Θ_A_hat : Matrix ι (Fin T) ℝ) (Θ_b_hat : EuclideanSpace ℝ ι) (A : Matrix (Fin T) ι ℝ)
    (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar : ℝ) (y_k : TariffSpace T) {ρ ε : ℝ}
    (hρ : 0 ≤ ρ)
    (herr : ∀ y ∈ Metric.closedBall y_k ρ,
      ‖paramResponse G h hne Θ_A Θ_b y - paramResponse G h hne Θ_A_hat Θ_b_hat y‖ ≤ ε)
    {yHatStar : TariffSpace T} (hyHatMem : yHatStar ∈ Metric.closedBall y_k ρ)
    (hyHatMin : IsMinOn (reducedLeaderObj G h hne Θ_A_hat Θ_b_hat A Λ μ lam yBar)
      (Metric.closedBall y_k ρ) yHatStar) :
    reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar yHatStar ≤
      reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar y_k +
        trustRegionObjLipConst A Λ y_k ρ *
          (ε + ‖paramResponse G h hne Θ_A Θ_b y_k -
            paramResponse G h hne Θ_A_hat Θ_b_hat y_k‖) := by
  let L := trustRegionObjLipConst A Λ y_k ρ
  have hL : 0 ≤ L := trustRegionObjLipConst_nonneg A Λ y_k hρ
  have h1 : reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar yHatStar ≤
      reducedLeaderObj G h hne Θ_A_hat Θ_b_hat A Λ μ lam yBar yHatStar + L * ε := by
    have hdiff := norm_leaderObj_sub_le_of_mem_closedBall A Λ μ lam yBar y_k hyHatMem
      (paramResponse G h hne Θ_A Θ_b yHatStar) (paramResponse G h hne Θ_A_hat Θ_b_hat yHatStar)
    have hmul : L * ‖paramResponse G h hne Θ_A Θ_b yHatStar -
        paramResponse G h hne Θ_A_hat Θ_b_hat yHatStar‖ ≤ L * ε :=
      mul_le_mul_of_nonneg_left (herr yHatStar hyHatMem) hL
    rw [reducedLeaderObj_def, reducedLeaderObj_def]
    linarith [le_abs_self (leaderObj A Λ μ lam yBar yHatStar
      (paramResponse G h hne Θ_A Θ_b yHatStar) -
      leaderObj A Λ μ lam yBar yHatStar (paramResponse G h hne Θ_A_hat Θ_b_hat yHatStar))]
  have h2 : reducedLeaderObj G h hne Θ_A_hat Θ_b_hat A Λ μ lam yBar yHatStar ≤
      reducedLeaderObj G h hne Θ_A_hat Θ_b_hat A Λ μ lam yBar y_k :=
    hyHatMin (Metric.mem_closedBall_self hρ)
  have h3 : reducedLeaderObj G h hne Θ_A_hat Θ_b_hat A Λ μ lam yBar y_k ≤
      reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar y_k +
        L * ‖paramResponse G h hne Θ_A Θ_b y_k - paramResponse G h hne Θ_A_hat Θ_b_hat y_k‖ := by
    have hdiff := norm_leaderObj_sub_le_of_mem_closedBall A Λ μ lam yBar y_k
      (Metric.mem_closedBall_self hρ)
      (paramResponse G h hne Θ_A_hat Θ_b_hat y_k) (paramResponse G h hne Θ_A Θ_b y_k)
    rw [norm_sub_rev] at hdiff
    rw [reducedLeaderObj_def, reducedLeaderObj_def]
    linarith [le_abs_self (leaderObj A Λ μ lam yBar y_k
      (paramResponse G h hne Θ_A_hat Θ_b_hat y_k) -
      leaderObj A Λ μ lam yBar y_k (paramResponse G h hne Θ_A Θ_b y_k))]
  linarith [show L * (ε + ‖paramResponse G h hne Θ_A Θ_b y_k -
    paramResponse G h hne Θ_A_hat Θ_b_hat y_k‖) =
    L * ε + L * ‖paramResponse G h hne Θ_A Θ_b y_k -
      paramResponse G h hne Θ_A_hat Θ_b_hat y_k‖ by ring]

/-- Theorem 2, Part 2 (general open-ball jump bound without interpolation): for any surrogate
minimizer `yHatStar ∈ Metric.ball y_k ρ`, the true reduced objective increases by at most
`trustRegionObjLipConst A Λ y_k ρ * (ε + δ₀)`. -/
theorem theorem2_jump_bound_general_openBall (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (Θ_A_hat : Matrix ι (Fin T) ℝ) (Θ_b_hat : EuclideanSpace ℝ ι) (A : Matrix (Fin T) ι ℝ)
    (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar : ℝ) (y_k : TariffSpace T) {ρ ε : ℝ}
    (herr : ∀ y ∈ Metric.ball y_k ρ,
      ‖paramResponse G h hne Θ_A Θ_b y - paramResponse G h hne Θ_A_hat Θ_b_hat y‖ ≤ ε)
    {yHatStar : TariffSpace T} (hyHatMem : yHatStar ∈ Metric.ball y_k ρ)
    (hyHatMin : IsMinOn (reducedLeaderObj G h hne Θ_A_hat Θ_b_hat A Λ μ lam yBar)
      (Metric.ball y_k ρ) yHatStar) :
    reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar yHatStar ≤
      reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar y_k +
        trustRegionObjLipConst A Λ y_k ρ *
          (ε + ‖paramResponse G h hne Θ_A Θ_b y_k -
            paramResponse G h hne Θ_A_hat Θ_b_hat y_k‖) := by
  have hρpos : 0 < ρ := dist_nonneg.trans_lt (Metric.mem_ball.mp hyHatMem)
  have hρ : 0 ≤ ρ := hρpos.le
  let L := trustRegionObjLipConst A Λ y_k ρ
  have hL : 0 ≤ L := trustRegionObjLipConst_nonneg A Λ y_k hρ
  have h1 : reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar yHatStar ≤
      reducedLeaderObj G h hne Θ_A_hat Θ_b_hat A Λ μ lam yBar yHatStar + L * ε := by
    have hdiff := norm_leaderObj_sub_le_of_mem_ball A Λ μ lam yBar y_k hyHatMem
      (paramResponse G h hne Θ_A Θ_b yHatStar) (paramResponse G h hne Θ_A_hat Θ_b_hat yHatStar)
    have hmul : L * ‖paramResponse G h hne Θ_A Θ_b yHatStar -
        paramResponse G h hne Θ_A_hat Θ_b_hat yHatStar‖ ≤ L * ε :=
      mul_le_mul_of_nonneg_left (herr yHatStar hyHatMem) hL
    rw [reducedLeaderObj_def, reducedLeaderObj_def]
    linarith [le_abs_self (leaderObj A Λ μ lam yBar yHatStar
      (paramResponse G h hne Θ_A Θ_b yHatStar) -
      leaderObj A Λ μ lam yBar yHatStar (paramResponse G h hne Θ_A_hat Θ_b_hat yHatStar))]
  have h2 : reducedLeaderObj G h hne Θ_A_hat Θ_b_hat A Λ μ lam yBar yHatStar ≤
      reducedLeaderObj G h hne Θ_A_hat Θ_b_hat A Λ μ lam yBar y_k :=
    hyHatMin (Metric.mem_ball_self hρpos)
  have h3 : reducedLeaderObj G h hne Θ_A_hat Θ_b_hat A Λ μ lam yBar y_k ≤
      reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar y_k +
        L * ‖paramResponse G h hne Θ_A Θ_b y_k - paramResponse G h hne Θ_A_hat Θ_b_hat y_k‖ := by
    have hdiff := norm_leaderObj_sub_le_of_mem_ball A Λ μ lam yBar y_k (Metric.mem_ball_self hρpos)
      (paramResponse G h hne Θ_A_hat Θ_b_hat y_k) (paramResponse G h hne Θ_A Θ_b y_k)
    rw [norm_sub_rev] at hdiff
    rw [reducedLeaderObj_def, reducedLeaderObj_def]
    linarith [le_abs_self (leaderObj A Λ μ lam yBar y_k
      (paramResponse G h hne Θ_A_hat Θ_b_hat y_k) -
      leaderObj A Λ μ lam yBar y_k (paramResponse G h hne Θ_A Θ_b y_k))]
  linarith [show L * (ε + ‖paramResponse G h hne Θ_A Θ_b y_k -
    paramResponse G h hne Θ_A_hat Θ_b_hat y_k‖) =
    L * ε + L * ‖paramResponse G h hne Θ_A Θ_b y_k -
      paramResponse G h hne Θ_A_hat Θ_b_hat y_k‖ by ring]

/-- Theorem 2, Part 2 (closed-ball jump bound under response interpolation at `y_k`): establishes
both the sharp `L * ε` bound and Equation (13)'s `2 * L * ε` bound. -/
theorem theorem2_jump_bound_of_interp (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (Θ_A_hat : Matrix ι (Fin T) ℝ) (Θ_b_hat : EuclideanSpace ℝ ι) (A : Matrix (Fin T) ι ℝ)
    (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar : ℝ) (y_k : TariffSpace T) {ρ ε : ℝ}
    (hρ : 0 ≤ ρ)
    (hinterp : paramResponse G h hne Θ_A_hat Θ_b_hat y_k = paramResponse G h hne Θ_A Θ_b y_k)
    (herr : ∀ y ∈ Metric.closedBall y_k ρ,
      ‖paramResponse G h hne Θ_A Θ_b y - paramResponse G h hne Θ_A_hat Θ_b_hat y‖ ≤ ε)
    {yHatStar : TariffSpace T} (hyHatMem : yHatStar ∈ Metric.closedBall y_k ρ)
    (hyHatMin : IsMinOn (reducedLeaderObj G h hne Θ_A_hat Θ_b_hat A Λ μ lam yBar)
      (Metric.closedBall y_k ρ) yHatStar) :
    reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar yHatStar ≤
      reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar y_k +
        trustRegionObjLipConst A Λ y_k ρ * ε ∧
    reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar yHatStar ≤
      reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar y_k +
        2 * trustRegionObjLipConst A Λ y_k ρ * ε := by
  have hgen := theorem2_jump_bound_general G h hne Θ_A Θ_b Θ_A_hat Θ_b_hat A Λ μ lam yBar y_k hρ
    herr hyHatMem hyHatMin
  rw [hinterp, sub_self, norm_zero, add_zero] at hgen
  have hε : 0 ≤ ε := (norm_nonneg _).trans (herr yHatStar hyHatMem)
  have hnonneg : 0 ≤ trustRegionObjLipConst A Λ y_k ρ * ε :=
    mul_nonneg (trustRegionObjLipConst_nonneg A Λ y_k hρ) hε
  exact ⟨hgen, by linarith⟩

/-- Theorem 2, Part 2 (open-ball jump bound under response interpolation at `y_k`): establishes
both the sharp `L * ε` bound and Equation (13)'s `2 * L * ε` bound on `Metric.ball y_k ρ`. -/
theorem theorem2_jump_bound_of_interp_openBall (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (Θ_A_hat : Matrix ι (Fin T) ℝ) (Θ_b_hat : EuclideanSpace ℝ ι) (A : Matrix (Fin T) ι ℝ)
    (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar : ℝ) (y_k : TariffSpace T) {ρ ε : ℝ}
    (hinterp : paramResponse G h hne Θ_A_hat Θ_b_hat y_k = paramResponse G h hne Θ_A Θ_b y_k)
    (herr : ∀ y ∈ Metric.ball y_k ρ,
      ‖paramResponse G h hne Θ_A Θ_b y - paramResponse G h hne Θ_A_hat Θ_b_hat y‖ ≤ ε)
    {yHatStar : TariffSpace T} (hyHatMem : yHatStar ∈ Metric.ball y_k ρ)
    (hyHatMin : IsMinOn (reducedLeaderObj G h hne Θ_A_hat Θ_b_hat A Λ μ lam yBar)
      (Metric.ball y_k ρ) yHatStar) :
    reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar yHatStar ≤
      reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar y_k +
        trustRegionObjLipConst A Λ y_k ρ * ε ∧
    reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar yHatStar ≤
      reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar y_k +
        2 * trustRegionObjLipConst A Λ y_k ρ * ε := by
  have hρ : 0 ≤ ρ := dist_nonneg.trans (Metric.mem_ball.mp hyHatMem).le
  have hgen := theorem2_jump_bound_general_openBall G h hne Θ_A Θ_b Θ_A_hat Θ_b_hat A Λ μ lam yBar
    y_k herr hyHatMem hyHatMin
  rw [hinterp, sub_self, norm_zero, add_zero] at hgen
  have hε : 0 ≤ ε := (norm_nonneg _).trans (herr yHatStar hyHatMem)
  have hnonneg : 0 ≤ trustRegionObjLipConst A Λ y_k ρ * ε :=
    mul_nonneg (trustRegionObjLipConst_nonneg A Λ y_k hρ) hε
  exact ⟨hgen, by linarith⟩

/-- Combined Theorem 2 under response interpolation at `y_k`: for every `ε > 0`, there exists a
trust-region radius `ρ > 0` on which the response discrepancy is at most `ε`, the surrogate
problem attains a minimizer on `Metric.closedBall y_k ρ`, and every such minimizer obeys the
objective jump bound `reducedLeaderObj ... yHatStar ≤ reducedLeaderObj ... y_k + 2 * L * ε`. -/
theorem theorem2_combined_of_interp (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (Θ_A_hat : Matrix ι (Fin T) ℝ) (Θ_b_hat : EuclideanSpace ℝ ι) (A : Matrix (Fin T) ι ℝ)
    (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar : ℝ) (y_k : TariffSpace T)
    (hinterp : paramResponse G h hne Θ_A_hat Θ_b_hat y_k = paramResponse G h hne Θ_A Θ_b y_k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0,
      (∀ y ∈ Metric.closedBall y_k ρ,
        ‖paramResponse G h hne Θ_A Θ_b y - paramResponse G h hne Θ_A_hat Θ_b_hat y‖ ≤ ε) ∧
      (∃ yHatStar ∈ Metric.closedBall y_k ρ,
        IsMinOn (reducedLeaderObj G h hne Θ_A_hat Θ_b_hat A Λ μ lam yBar)
          (Metric.closedBall y_k ρ) yHatStar) ∧
      (∀ yHatStar ∈ Metric.closedBall y_k ρ,
        IsMinOn (reducedLeaderObj G h hne Θ_A_hat Θ_b_hat A Λ μ lam yBar)
          (Metric.closedBall y_k ρ) yHatStar →
        reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar yHatStar ≤
          reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar y_k +
            2 * trustRegionObjLipConst A Λ y_k ρ * ε) := by
  obtain ⟨ρ, hρ, herr⟩ :=
    theorem2_forall_eps_of_interp G h hne Θ_A Θ_b Θ_A_hat Θ_b_hat y_k hinterp hε
  refine ⟨ρ, hρ, herr, ?_, fun yHatStar hyHatMem hyHatMin ↦ ?_⟩
  · simpa only [← reducedLeaderObj_def] using
      exists_isMinOn_surrogate_closedBall G h hne Θ_A_hat Θ_b_hat A Λ μ lam yBar y_k hρ.le
  exact (theorem2_jump_bound_of_interp G h hne Θ_A Θ_b Θ_A_hat Θ_b_hat A Λ μ lam yBar y_k
    hρ.le hinterp herr hyHatMem hyHatMin).2

/-- Combined Theorem 2 (unconditional existential statement matching Theorem 2,
Equations (12)–(13)): for any true and estimated parameters and any tariff `y_k`, there exist
`ε > 0` and `ρ > 0` such that on `Metric.closedBall y_k ρ`, the response discrepancy is at most
`ε`, the surrogate attains a minimizer `yHatStar`, and
`reducedLeaderObj ... yHatStar ≤ reducedLeaderObj ... y_k + 2 * L * ε`. -/
theorem theorem2_combined (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (Θ_A_hat : Matrix ι (Fin T) ℝ) (Θ_b_hat : EuclideanSpace ℝ ι) (A : Matrix (Fin T) ι ℝ)
    (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar : ℝ) (y_k : TariffSpace T) :
    ∃ ε > 0, ∃ ρ > 0,
      (∀ y ∈ Metric.closedBall y_k ρ,
        ‖paramResponse G h hne Θ_A Θ_b y - paramResponse G h hne Θ_A_hat Θ_b_hat y‖ ≤ ε) ∧
      (∃ yHatStar ∈ Metric.closedBall y_k ρ,
        IsMinOn (reducedLeaderObj G h hne Θ_A_hat Θ_b_hat A Λ μ lam yBar)
          (Metric.closedBall y_k ρ) yHatStar) ∧
      (∀ yHatStar ∈ Metric.closedBall y_k ρ,
        IsMinOn (reducedLeaderObj G h hne Θ_A_hat Θ_b_hat A Λ μ lam yBar)
          (Metric.closedBall y_k ρ) yHatStar →
        reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar yHatStar ≤
          reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar y_k +
            2 * trustRegionObjLipConst A Λ y_k ρ * ε) := by
  let δ₀ := ‖paramResponse G h hne Θ_A Θ_b y_k - paramResponse G h hne Θ_A_hat Θ_b_hat y_k‖
  let ε := ‖eucLin Θ_A‖ + ‖eucLin Θ_A_hat‖ + δ₀ + 1
  have hε : 0 < ε := by positivity
  have herr : ∀ y ∈ Metric.closedBall y_k 1,
      ‖paramResponse G h hne Θ_A Θ_b y - paramResponse G h hne Θ_A_hat Θ_b_hat y‖ ≤ ε := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have hlip := norm_paramResponse_sub_le G h hne Θ_A Θ_b Θ_A_hat Θ_b_hat y_k y
    have hmul : (‖eucLin Θ_A‖ + ‖eucLin Θ_A_hat‖) * ‖y - y_k‖ ≤
        (‖eucLin Θ_A‖ + ‖eucLin Θ_A_hat‖) * 1 :=
      mul_le_mul_of_nonneg_left hy (by positivity)
    dsimp only [ε, δ₀]; linarith
  refine ⟨ε, hε, 1, zero_lt_one, herr, ?_, fun yHatStar hyHatMem hyHatMin ↦ ?_⟩
  · simpa only [← reducedLeaderObj_def] using
      exists_isMinOn_surrogate_closedBall G h hne Θ_A_hat Θ_b_hat A Λ μ lam yBar y_k zero_le_one
  have hgen := theorem2_jump_bound_general G h hne Θ_A Θ_b Θ_A_hat Θ_b_hat A Λ μ lam yBar y_k
    zero_le_one herr hyHatMem hyHatMin
  have hL1 : 0 ≤ ‖eucLin Θ_A‖ := norm_nonneg _
  have hL2 : 0 ≤ ‖eucLin Θ_A_hat‖ := norm_nonneg _
  have hδ : δ₀ ≤ ε := by dsimp only [ε, δ₀]; linarith
  have hL : 0 ≤ trustRegionObjLipConst A Λ y_k 1 :=
    trustRegionObjLipConst_nonneg A Λ y_k zero_le_one
  have hmul : trustRegionObjLipConst A Λ y_k 1 * (ε + δ₀) ≤
      2 * trustRegionObjLipConst A Λ y_k 1 * ε := by
    nlinarith
  exact hgen.trans (add_le_add_right hmul _)

end Theorem2Jump

/-! ### Part 4: Proof-Step Fidelity Counterexample at Zero Tariff -/

section ZeroTariffCounterexample

/-- At zero tariff `y = 0`, `leaderObj A Λ μ lam yBar 0 x` equals `μ * yBar ^ 2` independently of
the follower response `x`. -/
@[simp] theorem leaderObj_zero_left {T : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar : ℝ)
    (x : EuclideanSpace ℝ ι) :
    leaderObj A Λ μ lam yBar 0 x = μ * yBar ^ 2 := by
  rw [leaderObj_def]; simp

private def cexG : Matrix (Fin 2) (Fin 1) ℝ := fun r _ ↦ if r = 0 then 1 else -1
private def cexH : Fin 2 → ℝ := fun _ ↦ 10
private def cexA : Matrix (Fin 1) (Fin 1) ℝ := 1
private def cexΛ : Matrix (Fin 1) (Fin 1) ℝ := 1
private def cexThetaBHat : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))

private lemma cex_mem_polyhedron_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ polyhedron cexG cexH ↔ -10 ≤ x 0 ∧ x 0 ≤ 10 := by
  rw [mem_polyhedron_iff]
  refine ⟨fun hall ↦ ?_, fun ⟨hlo, hhi⟩ r ↦ ?_⟩
  · have h0 : x 0 ≤ 10 := by simpa [cexG, cexH, mulVec, dotProduct] using hall 0
    have h1 : -x 0 ≤ 10 := by simpa [cexG, cexH, mulVec, dotProduct] using hall 1
    exact ⟨by linarith, h0⟩
  · fin_cases r <;> simp [cexG, cexH, mulVec, dotProduct] <;> linarith

/-- Proof-step fidelity counterexample for `main.tex:291`: on a genuine compact nonempty-interior
polyhedral instance (`[-10, 10]`), a dataset with sample tariff `y_0 = 0` and exact response
`x_0 = paramResponse G h hne Θ_A Θ_b 0 = 0` achieves `empiricalSuboptLoss = 0` at
`(Θ_A_hat, Θ_b_hat)` even though `paramResponse G h hne Θ_A_hat Θ_b_hat 0 = 1 ≠ x_0` and
the trust-region minimizer on `Metric.closedBall 0 1` increases the true reduced objective from `0`
to `1 / 8`. -/
theorem theorem2_zero_loss_without_interp_counterexample :
    ∃ (G : Matrix (Fin 2) (Fin 1) ℝ) (h : Fin 2 → ℝ) (hne : (polyhedron G h).Nonempty)
      (A : Matrix (Fin 1) (Fin 1) ℝ) (Λ : Matrix (Fin 1) (Fin 1) ℝ) (μ lam yBar : ℝ)
      (Θ_A Θ_A_hat : Matrix (Fin 1) (Fin 1) ℝ) (Θ_b Θ_b_hat : EuclideanSpace ℝ (Fin 1))
      (D : Fin 1 → TariffSpace 1 × EuclideanSpace ℝ (Fin 1)),
      IsCompact (polyhedron G h) ∧
      (interior (polyhedron G h)).Nonempty ∧
      (D 0).1 = 0 ∧
      (D 0).2 = paramResponse G h hne Θ_A Θ_b (D 0).1 ∧
      empiricalSuboptLoss G h hne A Λ μ lam yBar D Θ_A_hat Θ_b_hat = 0 ∧
      paramResponse G h hne Θ_A_hat Θ_b_hat (D 0).1 ≠ (D 0).2 ∧
      ∃ yHatStar ∈ Metric.closedBall (0 : TariffSpace 1) 1,
        IsMinOn (reducedLeaderObj G h hne Θ_A_hat Θ_b_hat A Λ μ lam yBar)
          (Metric.closedBall (0 : TariffSpace 1) 1) yHatStar ∧
        reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar 0 <
          reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar yHatStar := by
  have hne : (polyhedron cexG cexH).Nonempty := ⟨0, (cex_mem_polyhedron_iff 0).mpr (by norm_num)⟩
  have hbd : Bornology.IsBounded (polyhedron cexG cexH) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))]
    refine ⟨10, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx' := (cex_mem_polyhedron_iff x).mp hx
    refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    nlinarith
  have hcomp : IsCompact (polyhedron cexG cexH) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_polyhedron cexG cexH, hbd⟩
  have hint : (interior (polyhedron cexG cexH)).Nonempty := by
    refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 1))
      (by norm_num : (0 : ℝ) < 5)] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hsq : |x 0| ^ 2 ≤ 5 ^ 2 := by
      have hle : |x 0| ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg x]
    have hcoord := abs_le.mp (abs_le_of_sq_le_sq' hsq (by norm_num)).2
    rw [cex_mem_polyhedron_iff]; exact ⟨by linarith, by linarith⟩
  let D : Fin 1 → TariffSpace 1 × EuclideanSpace ℝ (Fin 1) :=
    fun _ ↦ ((0 : TariffSpace 1),
      paramResponse cexG cexH hne (0 : Matrix (Fin 1) (Fin 1) ℝ)
        (0 : EuclideanSpace ℝ (Fin 1)) (0 : TariffSpace 1))
  have hresp_true (y : TariffSpace 1) : paramResponse cexG cexH hne 0 0 y = 0 := by
    rw [paramResponse_def, eucLin_zero, zero_apply, sub_zero,
      projPolyhedron_eq_self hne ((cex_mem_polyhedron_iff 0).mpr (by norm_num))]
  have hresp_hat (y : TariffSpace 1) :
      paramResponse cexG cexH hne 0 cexThetaBHat y = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by
    have heval : eucLin (0 : Matrix (Fin 1) (Fin 1) ℝ) y - cexThetaBHat =
        WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by
      ext i; fin_cases i; simp [cexThetaBHat]
    rw [paramResponse_def, heval,
      projPolyhedron_eq_self hne ((cex_mem_polyhedron_iff _).mpr (by norm_num))]
  have hloss : empiricalSuboptLoss cexG cexH hne cexA cexΛ 1 1 0 D 0 cexThetaBHat = 0 := by
    simp [empiricalSuboptLoss_def, D]
  have hneq : paramResponse cexG cexH hne 0 cexThetaBHat (D 0).1 ≠ (D 0).2 := by
    intro heq
    have hval := congrFun (congrArg WithLp.ofLp heq) 0
    simp [D, hresp_true, hresp_hat] at hval
  let yStar : TariffSpace 1 := WithLp.toLp 2 (fun _ ↦ (1 / 4 : ℝ))
  have hyStar_mem : yStar ∈ Metric.closedBall (0 : TariffSpace 1) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    rw [PiLp.norm_sq_eq_of_L2]
    simp [yStar]; norm_num
  have hhat_formula (y : TariffSpace 1) :
      reducedLeaderObj cexG cexH hne 0 cexThetaBHat cexA cexΛ 1 1 0 y =
        2 * (y 0 - 1 / 4) ^ 2 - 1 / 8 := by
    rw [reducedLeaderObj_def, leaderObj_def, hresp_hat]
    have hinner : ⟪y, eucLin (cexΛ * cexA) (WithLp.toLp 2 (fun _ ↦ (1 : ℝ)))⟫ = y 0 := by
      simp [PiLp.inner_apply, cexΛ, cexA]
    have hnorm : ‖y‖ ^ 2 = (y 0) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
    rw [hinner, hnorm, inner_onesVec_left]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      sub_zero]
    ring
  have hyStar_min : IsMinOn (reducedLeaderObj cexG cexH hne 0 cexThetaBHat cexA cexΛ 1 1 0)
      (Metric.closedBall (0 : TariffSpace 1) 1) yStar := by
    rw [isMinOn_iff]
    intro y _
    rw [hhat_formula yStar, hhat_formula y]
    have hy0 : yStar 0 = 1 / 4 := rfl
    rw [hy0]
    nlinarith [sq_nonneg (y 0 - 1 / 4)]
  have htrue_0 : reducedLeaderObj cexG cexH hne 0 0 cexA cexΛ 1 1 0 0 = 0 := by
    rw [reducedLeaderObj_def, leaderObj_zero_left]; norm_num
  have htrue_yStar : reducedLeaderObj cexG cexH hne 0 0 cexA cexΛ 1 1 0 yStar = 1 / 8 := by
    rw [reducedLeaderObj_def, leaderObj_def, hresp_true]
    have hnorm : ‖yStar‖ ^ 2 = 1 / 16 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [yStar]; norm_num
    rw [map_zero, inner_zero_right, inner_onesVec_left, hnorm]
    simp [yStar]; norm_num
  refine ⟨cexG, cexH, hne, cexA, cexΛ, 1, 1, 0, 0, 0, 0, cexThetaBHat, D, hcomp, hint,
    rfl, rfl, hloss, hneq, yStar, hyStar_mem, hyStar_min, ?_⟩
  linarith

/-- Concrete standalone non-vacuous witness instantiating `theorem2_combined` with genuinely
distinct true and estimated parameters `(Θ_A, Θ_b) ≠ (Θ_A_hat, Θ_b_hat)` and nonzero response
error at the trust-region center `y_k = (2 : ℝ) • onesVec 1`. -/
theorem theorem2_combined_concrete_witness :
    ∃ (G : Matrix (Fin 2) (Fin 1) ℝ) (h : Fin 2 → ℝ) (hne : (polyhedron G h).Nonempty)
      (Θ_A Θ_A_hat : Matrix (Fin 1) (Fin 1) ℝ) (Θ_b Θ_b_hat : EuclideanSpace ℝ (Fin 1))
      (A : Matrix (Fin 1) (Fin 1) ℝ) (Λ : Matrix (Fin 1) (Fin 1) ℝ)
      (μ lam yBar : ℝ) (y_k : TariffSpace 1),
      IsCompact (polyhedron G h) ∧
      (interior (polyhedron G h)).Nonempty ∧
      Θ_A_hat ≠ Θ_A ∧
      Θ_b_hat ≠ Θ_b ∧
      paramResponse G h hne Θ_A_hat Θ_b_hat y_k ≠ paramResponse G h hne Θ_A Θ_b y_k ∧
      ∃ ε > 0, ∃ ρ > 0,
        (∀ y ∈ Metric.closedBall y_k ρ,
          ‖paramResponse G h hne Θ_A Θ_b y - paramResponse G h hne Θ_A_hat Θ_b_hat y‖ ≤ ε) ∧
        (∃ yHatStar ∈ Metric.closedBall y_k ρ,
          IsMinOn (reducedLeaderObj G h hne Θ_A_hat Θ_b_hat A Λ μ lam yBar)
            (Metric.closedBall y_k ρ) yHatStar) ∧
        (∀ yHatStar ∈ Metric.closedBall y_k ρ,
          IsMinOn (reducedLeaderObj G h hne Θ_A_hat Θ_b_hat A Λ μ lam yBar)
            (Metric.closedBall y_k ρ) yHatStar →
          reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar yHatStar ≤
            reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar y_k +
              2 * trustRegionObjLipConst A Λ y_k ρ * ε) := by
  have hne : (polyhedron cexG cexH).Nonempty := ⟨0, (cex_mem_polyhedron_iff 0).mpr (by norm_num)⟩
  have hbd : Bornology.IsBounded (polyhedron cexG cexH) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))]
    refine ⟨10, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx' := (cex_mem_polyhedron_iff x).mp hx
    refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    nlinarith
  have hcomp : IsCompact (polyhedron cexG cexH) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_polyhedron cexG cexH, hbd⟩
  have hint : (interior (polyhedron cexG cexH)).Nonempty := by
    refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 1))
      (by norm_num : (0 : ℝ) < 5)] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hsq : |x 0| ^ 2 ≤ 5 ^ 2 := by
      have hle : |x 0| ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg x]
    have hcoord := abs_le.mp (abs_le_of_sq_le_sq' hsq (by norm_num)).2
    rw [cex_mem_polyhedron_iff]; exact ⟨by linarith, by linarith⟩
  let y_k : TariffSpace 1 := (2 : ℝ) • onesVec 1
  have hA_ne : (0 : Matrix (Fin 1) (Fin 1) ℝ) ≠ 1 := by
    intro heq; have h0 := congrFun (congrFun heq 0) 0; simp at h0
  have hb_ne : cexThetaBHat ≠ 0 := by
    intro heq; have h0 := congrFun (congrArg WithLp.ofLp heq) 0; simp [cexThetaBHat] at h0
  have hresp_true : paramResponse cexG cexH hne 1 0 y_k = WithLp.toLp 2 (fun _ ↦ (2 : ℝ)) := by
    have heval : eucLin (1 : Matrix (Fin 1) (Fin 1) ℝ) y_k - 0 =
        WithLp.toLp 2 (fun _ ↦ (2 : ℝ)) := by
      ext i; fin_cases i; simp [y_k]
    rw [paramResponse_def, heval,
      projPolyhedron_eq_self hne ((cex_mem_polyhedron_iff _).mpr (by norm_num))]
  have hresp_hat : paramResponse cexG cexH hne 0 cexThetaBHat y_k =
      WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by
    have heval : eucLin (0 : Matrix (Fin 1) (Fin 1) ℝ) y_k - cexThetaBHat =
        WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by
      ext i; fin_cases i; simp [cexThetaBHat]
    rw [paramResponse_def, heval,
      projPolyhedron_eq_self hne ((cex_mem_polyhedron_iff _).mpr (by norm_num))]
  have hresp_ne : paramResponse cexG cexH hne 0 cexThetaBHat y_k ≠
      paramResponse cexG cexH hne 1 0 y_k := by
    rw [hresp_hat, hresp_true]
    intro heq; have h0 := congrFun (congrArg WithLp.ofLp heq) 0; norm_num at h0
  exact ⟨cexG, cexH, hne, 1, 0, 0, cexThetaBHat, cexA, cexΛ, 1, 1, 0, y_k,
    hcomp, hint, hA_ne, hb_ne, hresp_ne,
    theorem2_combined cexG cexH hne 1 0 0 cexThetaBHat cexA cexΛ 1 1 0 y_k⟩

end ZeroTariffCounterexample

end Papers.arxiv_2605_00588
