module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaichen Shen, Peng Chen, "Sequential
   Bayesian Optimal Experimental Design in Infinite Dimensions via Policy Gradient
   Reinforcement Learning", arXiv:2601.05868 (v1), https://arxiv.org/abs/2601.05868.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05868.AdvectionDiffusion

/-!
# Contaminant Source Tracking: Second-Order Adjoint Hessian and Sensitivity Duality

This module formalizes Section 6.4 Part 2 and Section 6.5 ("Case study: Optimal tracking of
contaminant source", lines 790–878) of Shen and Chen (`arXiv:2601.05868v1`) under standard Lean
axioms on bounded Euclidean domains equipped with `MeasureTheory.GaussGreenBundle` and
`MeasureTheory.IsGaussGreenBoundaryDomain`, building on
`Papers.arxiv_2601_05868.AdvectionDiffusion`.

## Main declarations

* `Papers.arxiv_2601_05868.secondOrderLagrangian`,
  `Papers.arxiv_2601_05868.paperIncrementalForwardWeak`,
  `Papers.arxiv_2601_05868.not_exists_paperIncrementalForwardWeak_ball2`,
  `Papers.arxiv_2601_05868.deriv_secondOrderLagrangian_p`,
  `Papers.arxiv_2601_05868.repairedIncrementalForwardWeak`,
  `Papers.arxiv_2601_05868.deriv_secondOrderLagrangian_p_repaired`,
  `Papers.arxiv_2601_05868.exists_repairedIncrementalForwardWeak_ball2`: second-order
  Lagrangian, nonexistence counterexample on $B(0, 1) \subset \mathbb{R}^2$ for the stated
  incremental forward equation, repaired incremental forward variation, and consistency witness.
* `Papers.arxiv_2601_05868.incrementalAdjointWeak`,
  `Papers.arxiv_2601_05868.deriv_secondOrderLagrangian_u`,
  `Papers.arxiv_2601_05868.costHessWeak`, `Papers.arxiv_2601_05868.costHessStrong`,
  `Papers.arxiv_2601_05868.deriv_secondOrderLagrangian_m`,
  `Papers.arxiv_2601_05868.costHessWeak_eq_strong_robin`,
  `Papers.arxiv_2601_05868.eqOn_costHessStrong_of_robin_weak`,
  `Papers.arxiv_2601_05868.gaussNewtonHessWeak`,
  `Papers.arxiv_2601_05868.gaussNewtonHessWeak_eq`,
  `Papers.arxiv_2601_05868.gaussNewtonHessWeak_self_nonneg`: incremental adjoint variation,
  weak/strong Hessian action, and Gauss–Newton symmetric positive-semidefinite factorization.
* `Papers.arxiv_2601_05868.backwardAdjointOp`,
  `Papers.arxiv_2601_05868.sensitivity_adjoint_conservation`,
  `Papers.arxiv_2601_05868.adjoint_jacobian_inner_eq`,
  `Papers.arxiv_2601_05868.adjoint_jacobian_norm_sq_eq`,
  `Papers.arxiv_2601_05868.eqOn_two_mul_adjoint_zero_of_inner_eq`,
  `Papers.arxiv_2601_05868.swirlingDiskVelocity_div_free_tangential`: backward adjoint PDE,
  spatial-temporal duality conservation $\int_\Omega \hat{u}(t) p(t) =
  \int_\Omega \hat{u}(0) p(0)$, active-subspace adjoint Jacobian identity
  $(\nabla_m u(t))^* \hat{u}(t) = 2 m p(0)$, and non-vacuity swirling velocity witness on
  $B(0, 1) \subset \mathbb{R}^2$.

## Source correspondence

* §6.4 Part 2 (`\eqref{eq: second-order Lagrangian}`–
  `\eqref{eq: cost functional Hessian evaluation}`, lines 790–830): `secondOrderLagrangian`,
  `paperIncrementalForwardWeak`, `repairedIncrementalForwardWeak`, `incrementalAdjointWeak`,
  `costHessWeak`, `costHessStrong`, `gaussNewtonHessWeak`, `gaussNewtonHessWeak_eq`.
* §6.5 (`\eqref{eq: Jacobian computation initial condition derivative}`–
  `\eqref{eq: Jacobian computation adjoint PDE}`, lines 831–878): `backwardAdjointOp`,
  `sensitivity_adjoint_conservation`, `adjoint_jacobian_inner_eq`,
  `adjoint_jacobian_norm_sq_eq`, `eqOn_two_mul_adjoint_zero_of_inner_eq`,
  `swirlingDiskVelocity_div_free_tangential`.

## Formalization Notes

* In `arXiv:2601.05868v1`, Section 6.4, `\eqref{eq: incremental forward problem weak form}`
  (lines 802–805), integrating $-\int_0^T \int_\Omega \tilde{u}\,\partial_t \hat{p}\,dx\,dt$
  by parts in $t$ under the terminal test condition $\hat{p}(T, x) = 0$ produces the $t = 0$
  boundary term $+\int_\Omega \tilde{u}(0, x)\hat{p}(0, x)\,dx$. Line 805 sets
  $\tilde{u}(0, x) = 0$, which removes that boundary term while retaining
  $-\int_\Omega 2 \hat{p}(0, x) m(x) \tilde{m}(x)\,dx$ in
  `\eqref{eq: incremental forward problem weak form}`. Because no $L^1([0, T] \times \Omega)$
  time derivative can reproduce a nonzero $t = 0$ boundary trace against arbitrary smooth test
  functions $\hat{p}$ with $\hat{p}(T, \cdot) = 0$, the resulting problem has no $C^1$
  solution whenever $2 m \tilde{m}$ is nonzero on $\Omega$; see
  `not_exists_paperIncrementalForwardWeak_ball2` on $B(0, 1) \subset \mathbb{R}^2$ under the
  paper's standing parameters $T = 4.0$, $\kappa = 0.001$, $\vec{v} = 0$, $m = 3.0$, and
  $\tilde{m} = 1.0$. Retaining $\tilde{u}(0, x)$ in the integration by parts
  (`deriv_secondOrderLagrangian_p`) yields the boundary term
  $\int_\Omega (\tilde{u}(0, x) - 2 m(x)\tilde{m}(x))\hat{p}(0, x)\,dx$, which cancels
  identically under the linearized initial condition $\tilde{u}(0, x) = 2 m(x)\tilde{m}(x)$
  correctly used by the authors in Section 6.5 (`\eqref{eq: Jacobian computation sensitivity PDE}`,
  line 844), giving the repaired homogeneous weak form `repairedIncrementalForwardWeak`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Gradient InnerProductSpace Laplacian Topology

namespace Papers.arxiv_2601_05868

/-! ### Second-Order Lagrangian, Source Erratum Counterexample, Hessian, and Gauss–Newton -/

section SecondOrderLagrangianAndSourceErratum

/-- Second-order Lagrangian functional $\mathcal{L}^h(u, p, m, \tilde{u}, \tilde{p}, \tilde{q},
\tilde{m})$ for evaluating the Hessian action in direction $\tilde{m}$. -/
def secondOrderLagrangian {d_x K d_y : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d_x))) (T κ σ : ℝ)
    (v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    (t_obs : Fin K → ℝ)
    (B : Fin K → ((EuclideanSpace ℝ (Fin d_x) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_y)))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) (active : Finset (Fin K))
    (γ δ : ℝ) (m_prior : EuclideanSpace ℝ (Fin d_x) → ℝ)
    (u p : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) (m : EuclideanSpace ℝ (Fin d_x) → ℝ)
    (u_tilde p_tilde : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ)
    (q_tilde m_tilde : EuclideanSpace ℝ (Fin d_x) → ℝ) : ℝ :=
  costGradWeak Ω γ δ m_prior (p 0) m m_tilde +
    (∫ t in (0 : ℝ)..T, ∫ x in Ω,
      (deriv (fun τ ↦ u τ x) t * p_tilde t x +
        κ * ⟪gradient (u t) x, gradient (p_tilde t) x⟫_ℝ +
        ⟪v x, gradient (u t) x⟫_ℝ * p_tilde t x)) +
    (∫ x in Ω, q_tilde x * (u 0 x - squaredInitialCond m x)) +
    adjointWeakResidual Ω T κ σ v t_obs B y active u p u_tilde
/-- Definitional unfolding of `secondOrderLagrangian`. -/
theorem secondOrderLagrangian_def {d_x K d_y : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d_x)))
    (T κ σ : ℝ) (v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    (t_obs : Fin K → ℝ)
    (B : Fin K → ((EuclideanSpace ℝ (Fin d_x) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_y)))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) (active : Finset (Fin K))
    (γ δ : ℝ) (m_prior : EuclideanSpace ℝ (Fin d_x) → ℝ)
    (u p : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) (m : EuclideanSpace ℝ (Fin d_x) → ℝ)
    (u_tilde p_tilde : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ)
    (q_tilde m_tilde : EuclideanSpace ℝ (Fin d_x) → ℝ) :
    secondOrderLagrangian Ω T κ σ v t_obs B y active γ δ m_prior u p m
        u_tilde p_tilde q_tilde m_tilde =
      costGradWeak Ω γ δ m_prior (p 0) m m_tilde +
        (∫ t in (0 : ℝ)..T, ∫ x in Ω,
          (deriv (fun τ ↦ u τ x) t * p_tilde t x +
            κ * ⟪gradient (u t) x, gradient (p_tilde t) x⟫_ℝ +
            ⟪v x, gradient (u t) x⟫_ℝ * p_tilde t x)) +
        (∫ x in Ω, q_tilde x * (u 0 x - squaredInitialCond m x)) +
        adjointWeakResidual Ω T κ σ v t_obs B y active u p u_tilde := by rfl

/-- Exact weak incremental forward expression stated in `arXiv:2601.05868v1` (lines 802–805),
which drops $+\int_\Omega \tilde{u}(0, x)\hat{p}(0, x)\,dx$ by setting $\tilde{u}(0, x) = 0$
while keeping $-\int_\Omega 2 \hat{p}(0, x) m(x)\tilde{m}(x)\,dx$. -/
def paperIncrementalForwardWeak {d_x : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d_x))) (T κ : ℝ)
    (v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    (m m_tilde : EuclideanSpace ℝ (Fin d_x) → ℝ)
    (u_tilde p_hat : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) : ℝ :=
  -(∫ x in Ω, 2 * p_hat 0 x * m x * m_tilde x) +
    ∫ t in (0 : ℝ)..T, ∫ x in Ω,
      (deriv (fun τ ↦ u_tilde τ x) t * p_hat t x +
        κ * ⟪gradient (u_tilde t) x, gradient (p_hat t) x⟫_ℝ +
        ⟪v x, gradient (u_tilde t) x⟫_ℝ * p_hat t x)
/-- Definitional unfolding of `paperIncrementalForwardWeak`. -/
theorem paperIncrementalForwardWeak_def {d_x : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d_x)))
    (T κ : ℝ) (v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    (m m_tilde : EuclideanSpace ℝ (Fin d_x) → ℝ)
    (u_tilde p_hat : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) :
    paperIncrementalForwardWeak Ω T κ v m m_tilde u_tilde p_hat =
      -(∫ x in Ω, 2 * p_hat 0 x * m x * m_tilde x) +
        ∫ t in (0 : ℝ)..T, ∫ x in Ω,
          (deriv (fun τ ↦ u_tilde τ x) t * p_hat t x +
            κ * ⟪gradient (u_tilde t) x, gradient (p_hat t) x⟫_ℝ +
            ⟪v x, gradient (u_tilde t) x⟫_ℝ * p_hat t x) := by rfl

/-- Repaired homogeneous weak incremental forward evolution integral (valid under the linearized
initial condition $\tilde{u}(0, x) = 2 m(x)\tilde{m}(x)$). -/
def repairedIncrementalForwardWeak {d_x : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d_x))) (T κ : ℝ)
    (v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    (u_tilde p_hat : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ∫ x in Ω,
    (deriv (fun τ ↦ u_tilde τ x) t * p_hat t x +
      κ * ⟪gradient (u_tilde t) x, gradient (p_hat t) x⟫_ℝ +
      ⟪v x, gradient (u_tilde t) x⟫_ℝ * p_hat t x)
/-- Definitional unfolding of `repairedIncrementalForwardWeak`. -/
theorem repairedIncrementalForwardWeak_def {d_x : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d_x)))
    (T κ : ℝ) (v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    (u_tilde p_hat : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) :
    repairedIncrementalForwardWeak Ω T κ v u_tilde p_hat =
      ∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (deriv (fun τ ↦ u_tilde τ x) t * p_hat t x +
          κ * ⟪gradient (u_tilde t) x, gradient (p_hat t) x⟫_ℝ +
          ⟪v x, gradient (u_tilde t) x⟫_ℝ * p_hat t x) := by rfl

/-- Counterexample on the genuine 2D Euclidean unit disk $B(0, 1) \subset \mathbb{R}^2$
(`TauCeti.PDE.isGaussGreenBoundaryDomain_ball`) under the paper's exact standing parameters
$T = 4.0$, $\kappa = 0.001$, $\vec{v} = 0$, $m = 3.0$, and perturbation $\tilde{m} = 1.0$:
no $C^1$ space-time state $\tilde{u}$ satisfies `paperIncrementalForwardWeak = 0` against all
$C^1$ test functions $\hat{p}$ with $\hat{p}(T, \cdot) = 0$ (even before imposing
$\tilde{u}(0, \cdot) = 0$, and in particular together with $\tilde{u}(0, \cdot) = 0$). -/
theorem not_exists_paperIncrementalForwardWeak_ball2 :
    MeasureTheory.IsGaussGreenBoundaryDomain (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (TauCeti.PDE.ballGaussGreenBundle 0 1) ∧
    ¬ ∃ u_tilde : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ 1 (Function.uncurry u_tilde) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, u_tilde 0 x = 0) ∧
      ∀ p_hat : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiff ℝ 1 (Function.uncurry p_hat) →
        (∀ x, p_hat caseTerminalTime x = 0) →
        paperIncrementalForwardWeak (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
          caseTerminalTime caseDiffusivity 0 (fun _ ↦ casePriorMean) (fun _ ↦ 1)
          u_tilde p_hat = 0 := by
  let Ω₂ : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
  refine ⟨TauCeti.PDE.isGaussGreenBoundaryDomain_ball (by omega) 0 zero_lt_one, ?_⟩
  rintro ⟨u_tilde, hu, _, hweak⟩
  have hvol_pos : 0 < volume.real Ω₂ :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  let du : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ :=
    Function.uncurry fun t x ↦ deriv (fun τ ↦ u_tilde τ x) t
  have hdu_cont : Continuous du := continuous_uncurry_time_deriv hu
  have hK : IsCompact (Icc (0 : ℝ) 4 ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_Icc.prod (isCompact_closedBall 0 1)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hdu_cont.continuousOn
  let M : ℝ := max C 0 + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hdu_le : ∀ t ∈ Icc (0 : ℝ) 4, ∀ x ∈ Ω₂, |deriv (fun τ ↦ u_tilde τ x) t| ≤ M := by
    intro t ht x hx
    have hmem : (t, x) ∈ Icc (0 : ℝ) 4 ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨ht, ball_subset_closedBall hx⟩
    have hc_le : ‖du (t, x)‖ ≤ C := hC (t, x) hmem
    rw [Real.norm_eq_abs] at hc_le
    dsimp [du] at hc_le
    exact hc_le.trans ((le_max_left C 0).trans (by dsimp [M]; linarith))
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * M)
  let p_n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t _ ↦ (1 - t / 4) ^ (n + 1)
  have hp_n_cd : ContDiff ℝ 1 (Function.uncurry p_n) := by
    change ContDiff ℝ 1 (fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (1 - z.1 / 4) ^ (n + 1))
    exact (contDiff_const.sub (contDiff_fst.div_const 4)).pow (n + 1)
  have hp_n_T : ∀ x, p_n caseTerminalTime x = 0 := fun x ↦ by
    simp [p_n, caseTerminalTime_def]
  have hw := hweak p_n hp_n_cd hp_n_T
  rw [paperIncrementalForwardWeak_def] at hw
  have hbd_val : (∫ x in Ω₂, 2 * p_n 0 x * (fun _ ↦ casePriorMean) x * (fun _ ↦ (1 : ℝ)) x) =
      6 * volume.real Ω₂ := by
    have h6 : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        2 * p_n 0 x * (fun _ ↦ casePriorMean) x * (fun _ ↦ (1 : ℝ)) x) = fun _ ↦ (6 : ℝ) := by
      ext x; simp [p_n, casePriorMean_def]; norm_num
    rw [h6, setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
  have hgrad_pn : ∀ t x, gradient (p_n t) x = 0 := fun t x ↦ gradient_const_eq_zero _ x
  have hsimp_int : (∫ t in (0 : ℝ)..caseTerminalTime, ∫ x in Ω₂,
      (deriv (fun τ ↦ u_tilde τ x) t * p_n t x +
        caseDiffusivity * ⟪gradient (u_tilde t) x, gradient (p_n t) x⟫_ℝ +
        ⟪(0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x,
          gradient (u_tilde t) x⟫_ℝ * p_n t x)) =
      ∫ t in (0 : ℝ)..4, (1 - t / 4) ^ (n + 1) * ∫ x in Ω₂, deriv (fun τ ↦ u_tilde τ x) t := by
    rw [caseTerminalTime_def]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hpt : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        deriv (fun τ ↦ u_tilde τ x) t * p_n t x +
          caseDiffusivity * ⟪gradient (u_tilde t) x, gradient (p_n t) x⟫_ℝ +
          ⟪(0 : EuclideanSpace ℝ (Fin 2)), gradient (u_tilde t) x⟫_ℝ * p_n t x) =
        fun x ↦ (1 - t / 4) ^ (n + 1) * deriv (fun τ ↦ u_tilde τ x) t := by
      ext x; rw [hgrad_pn, inner_zero_right, inner_zero_left]; simp [p_n, mul_comm]
    simp only [Pi.zero_apply]
    rw [hpt, integral_const_mul]
  rw [hbd_val, hsimp_int] at hw
  have hslice_le : ∀ t ∈ Ioc (0 : ℝ) 4,
      (1 - t / 4) ^ (n + 1) * (∫ x in Ω₂, deriv (fun τ ↦ u_tilde τ x) t) ≤
        M * volume.real Ω₂ * (1 - t / 4) ^ (n + 1) := by
    intro t ht
    have ht_cc : t ∈ Icc (0 : ℝ) 4 := Ioc_subset_Icc_self ht
    have hpow_nn : 0 ≤ (1 - t / 4) ^ (n + 1) := pow_nonneg (by linarith [ht_cc.2]) _
    have hint_du : IntegrableOn (fun x ↦ deriv (fun τ ↦ u_tilde τ x) t) Ω₂ volume :=
      integrableOn_of_continuous_of_isBounded isBounded_ball
        (hdu_cont.comp (continuous_const.prodMk continuous_id))
    have hle_int : (∫ x in Ω₂, deriv (fun τ ↦ u_tilde τ x) t) ≤ ∫ _ in Ω₂, M :=
      setIntegral_mono_on hint_du (integrableOn_const (hs := measure_ball_lt_top.ne))
        measurableSet_ball fun x hx ↦ (le_abs_self _).trans (hdu_le t ht_cc x hx)
    rw [setIntegral_const, smul_eq_mul, mul_comm _ M] at hle_int
    change _ ≤ M * volume.real Ω₂ at hle_int
    nlinarith
  have hi_lhs : IntervalIntegrable
      (fun t ↦ (1 - t / 4) ^ (n + 1) * ∫ x in Ω₂, deriv (fun τ ↦ u_tilde τ x) t) volume 0 4 := by
    have hc_p : Continuous (fun t : ℝ ↦ (1 - t / 4) ^ (n + 1)) :=
      (continuous_const.sub (continuous_id.div_const 4)).pow (n + 1)
    have hprod : (fun t ↦ (1 - t / 4) ^ (n + 1) * ∫ x in Ω₂, deriv (fun τ ↦ u_tilde τ x) t) =
        fun t ↦ ∫ x in Ω₂, (1 - t / 4) ^ (n + 1) * deriv (fun τ ↦ u_tilde τ x) t := by
      ext t; rw [integral_const_mul]
    rw [hprod]
    exact intervalIntegrable_setIntegral_of_continuous isBounded_ball
      (f := fun t x ↦ (1 - t / 4) ^ (n + 1) * deriv (fun τ ↦ u_tilde τ x) t)
      ((hc_p.comp continuous_fst).mul hdu_cont)
  have hi_rhs : IntervalIntegrable
      (fun t ↦ M * volume.real Ω₂ * (1 - t / 4) ^ (n + 1)) volume 0 4 :=
    (continuous_const.mul ((continuous_const.sub (continuous_id.div_const 4)).pow
      (n + 1))).intervalIntegrable 0 4
  have hint_le : (∫ t in (0 : ℝ)..4,
      (1 - t / 4) ^ (n + 1) * ∫ x in Ω₂, deriv (fun τ ↦ u_tilde τ x) t) ≤
      ∫ t in (0 : ℝ)..4, M * volume.real Ω₂ * (1 - t / 4) ^ (n + 1) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_mono_on hi_lhs.1 hi_rhs.1 measurableSet_Ioc hslice_le
  have hpoly_int : (∫ t in (0 : ℝ)..4, (1 - t / 4) ^ (n + 1)) = 4 / ((n : ℝ) + 2) := by
    have hnpos : (n : ℝ) + 2 ≠ 0 := by positivity
    have hd : ∀ t ∈ uIcc (0 : ℝ) 4,
        HasDerivAt (fun τ : ℝ ↦ -4 / ((n : ℝ) + 2) * (1 - τ / 4) ^ (n + 2))
          ((1 - t / 4) ^ (n + 1)) t := fun t _ ↦ by
      have hinner : HasDerivAt (fun τ : ℝ ↦ 1 - τ / 4) (-1 / 4) t := by
        simpa [one_div] using ((hasDerivAt_const t (1 : ℝ)).fun_sub
          ((hasDerivAt_id t).div_const 4)).congr_deriv (by norm_num)
      have hp := (hinner.pow (n + 2)).const_mul (-4 / ((n : ℝ) + 2))
      refine hp.congr_deriv ?_
      have hcast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
      rw [hcast, show n + 2 - 1 = n + 1 by omega]; field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_const.sub (continuous_id.div_const 4)).pow (n + 1)).intervalIntegrable 0 4)]
    simp; ring
  rw [intervalIntegral.integral_const_mul, hpoly_int] at hint_le
  have hlt1 : 4 * M / ((n : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [hn]
  have hbound : M * volume.real Ω₂ * (4 / ((n : ℝ) + 2)) < volume.real Ω₂ := by
    have heq : M * volume.real Ω₂ * (4 / ((n : ℝ) + 2)) =
        (4 * M / ((n : ℝ) + 2)) * volume.real Ω₂ := by ring
    rw [heq]; nlinarith
  linarith

/-- Exact variation $\delta_p \mathcal{L}^h \hat{p}$ of `secondOrderLagrangian` under
$\hat{p}(T, x) = 0$ on $\Omega$: equals the initial-trace residual
$\int_\Omega (\tilde{u}(0, x) - 2 m(x)\tilde{m}(x))\hat{p}(0, x)\,dx$ plus
`repairedIncrementalForwardWeak`. -/
theorem deriv_secondOrderLagrangian_p {d_x K d_y : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d_x))} (hΩ_bd : Bornology.IsBounded Ω)
    {T κ σ : ℝ} (hT : 0 ≤ T)
    {v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x)} (hv : Continuous v)
    (t_obs : Fin K → ℝ)
    (B : Fin K → ((EuclideanSpace ℝ (Fin d_x) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_y)))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) (active : Finset (Fin K))
    (γ δ : ℝ) (m_prior : EuclideanSpace ℝ (Fin d_x) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) {p p_hat : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ}
    {m : EuclideanSpace ℝ (Fin d_x) → ℝ}
    {u_tilde p_tilde : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ}
    (q_tilde : EuclideanSpace ℝ (Fin d_x) → ℝ) {m_tilde : EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hu_tilde : ContDiff ℝ 1 (Function.uncurry u_tilde))
    (hp : ContDiff ℝ 1 (Function.uncurry p)) (hp_hat : ContDiff ℝ 1 (Function.uncurry p_hat))
    (hm : Continuous m) (hm_tilde : Continuous m_tilde)
    (hp_hat_T : ∀ x ∈ Ω, p_hat T x = 0) :
    deriv (fun ε : ℝ ↦ secondOrderLagrangian Ω T κ σ v t_obs B y active γ δ m_prior u
      (fun t x ↦ p t x + ε * p_hat t x) m u_tilde p_tilde q_tilde m_tilde) 0 =
      (∫ x in Ω, (u_tilde 0 x - 2 * m x * m_tilde x) * p_hat 0 x) +
        repairedIncrementalForwardWeak Ω T κ v u_tilde p_hat := by
  have hquad : (fun ε : ℝ ↦ secondOrderLagrangian Ω T κ σ v t_obs B y active γ δ m_prior u
      (fun t x ↦ p t x + ε * p_hat t x) m u_tilde p_tilde q_tilde m_tilde) =
      fun ε : ℝ ↦ secondOrderLagrangian Ω T κ σ v t_obs B y active γ δ m_prior u p m
        u_tilde p_tilde q_tilde m_tilde +
        ε * (-(∫ x in Ω, 2 * p_hat 0 x * m x * m_tilde x) +
          ∫ t in (0 : ℝ)..T, ∫ x in Ω, weakAdjIntegrand κ v u_tilde p_hat t x) +
        ε ^ 2 * 0 := by
    ext ε
    have hcg : costGradWeak Ω γ δ m_prior (fun x ↦ p 0 x + ε * p_hat 0 x) m m_tilde =
        costGradWeak Ω γ δ m_prior (p 0) m m_tilde -
          ε * ∫ x in Ω, 2 * p_hat 0 x * m x * m_tilde x := by
      simp only [costGradWeak_def]
      have hf : (fun x ↦ 2 * (p 0 x + ε * p_hat 0 x) * m x * m_tilde x) =
          fun x ↦ 2 * p 0 x * m x * m_tilde x + ε * (2 * p_hat 0 x * m x * m_tilde x) := by
        ext x; ring
      have hc0 : Continuous fun x ↦ 2 * p 0 x * m x * m_tilde x :=
        ((continuous_const.mul (hp.continuous.comp (continuous_const.prodMk continuous_id))).mul
          hm).mul hm_tilde
      have hc1 : Continuous fun x ↦ ε * (2 * p_hat 0 x * m x * m_tilde x) :=
        continuous_const.mul (((continuous_const.mul
          (hp_hat.continuous.comp (continuous_const.prodMk continuous_id))).mul hm).mul hm_tilde)
      rw [hf, setIntegral_add_of_cont hΩ_bd hc0 hc1, integral_const_mul]; ring
    have hadj := weakAdj_linear_right (κ := κ) hΩ_bd (T := T) ε hv hu_tilde hp hp_hat
    simp only [weakAdjIntegrand_apply] at hadj
    simp only [secondOrderLagrangian_def, adjointWeakResidual_def, weakAdjIntegrand_apply]
    rw [hcg, hadj]
    ring
  rw [hquad, (hasDerivAt_quad_zero _ _ _).deriv]
  have hibp := weakFwd_sub_weakAdj_eq (κ := κ) hΩ_bd hT hv hu_tilde hp_hat
  have hT0 : (∫ x in Ω, u_tilde T x * p_hat T x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hp_hat_T x hx, mul_zero]
  have hbd : (∫ x in Ω, u_tilde 0 x * p_hat 0 x) -
      (∫ x in Ω, 2 * p_hat 0 x * m x * m_tilde x) =
      ∫ x in Ω, (u_tilde 0 x - 2 * m x * m_tilde x) * p_hat 0 x := by
    have hc0 : Continuous fun x ↦ u_tilde 0 x * p_hat 0 x :=
      (hu_tilde.continuous.comp (continuous_const.prodMk continuous_id)).mul
        (hp_hat.continuous.comp (continuous_const.prodMk continuous_id))
    have hc1 : Continuous fun x ↦ 2 * p_hat 0 x * m x * m_tilde x :=
      ((continuous_const.mul
        (hp_hat.continuous.comp (continuous_const.prodMk continuous_id))).mul hm).mul hm_tilde
    rw [← setIntegral_sub_of_cont hΩ_bd hc0 hc1]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  rw [repairedIncrementalForwardWeak_def]
  simp_rw [← weakFwdIntegrand_apply]
  linarith

/-- Under the repaired linearized initial condition $\tilde{u}(0, x) = 2 m(x)\tilde{m}(x)$ on
$\Omega$, the $t = 0$ boundary term cancels and $\delta_p \mathcal{L}^h \hat{p}$ reduces to
`repairedIncrementalForwardWeak`. -/
theorem deriv_secondOrderLagrangian_p_repaired {d_x K d_y : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d_x))} (hΩ_bd : Bornology.IsBounded Ω)
    {T κ σ : ℝ} (hT : 0 ≤ T)
    {v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x)} (hv : Continuous v)
    (t_obs : Fin K → ℝ)
    (B : Fin K → ((EuclideanSpace ℝ (Fin d_x) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_y)))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) (active : Finset (Fin K))
    (γ δ : ℝ) (m_prior : EuclideanSpace ℝ (Fin d_x) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) {p p_hat : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ}
    {m : EuclideanSpace ℝ (Fin d_x) → ℝ}
    {u_tilde p_tilde : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ}
    (q_tilde : EuclideanSpace ℝ (Fin d_x) → ℝ) {m_tilde : EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hu_tilde : ContDiff ℝ 1 (Function.uncurry u_tilde))
    (hp : ContDiff ℝ 1 (Function.uncurry p)) (hp_hat : ContDiff ℝ 1 (Function.uncurry p_hat))
    (hm : Continuous m) (hm_tilde : Continuous m_tilde)
    (hp_hat_T : ∀ x ∈ Ω, p_hat T x = 0)
    (hic : ∀ x ∈ Ω, u_tilde 0 x = 2 * m x * m_tilde x) :
    deriv (fun ε : ℝ ↦ secondOrderLagrangian Ω T κ σ v t_obs B y active γ δ m_prior u
      (fun t x ↦ p t x + ε * p_hat t x) m u_tilde p_tilde q_tilde m_tilde) 0 =
      repairedIncrementalForwardWeak Ω T κ v u_tilde p_hat := by
  rw [deriv_secondOrderLagrangian_p hΩ_bd hT hv t_obs B y active γ δ m_prior u q_tilde
    hu_tilde hp hp_hat hm hm_tilde hp_hat_T]
  have h0 : (∫ x in Ω, (u_tilde 0 x - 2 * m x * m_tilde x) * p_hat 0 x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hic x hx, sub_self, zero_mul]
  rw [h0, zero_add]

/-- Consistency check for the repaired incremental forward problem on the same 2D unit disk
benchmark ($T = 4.0$, $\kappa = 0.001$, $\vec{v} = 0$, $m = 3.0$, $\tilde{m} = 1.0$): the
constant sensitivity state $\tilde{u}(t, x) = 6.0$ satisfies both $\tilde{u}(0, x) =
2 m(x)\tilde{m}(x)$ and `repairedIncrementalForwardWeak = 0` for all $p_{\mathrm{hat}}$. -/
theorem exists_repairedIncrementalForwardWeak_ball2 :
    ∃ u_tilde : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ∞ (Function.uncurry u_tilde) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        u_tilde 0 x = 2 * casePriorMean * 1) ∧
      ∀ p_hat : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ,
        repairedIncrementalForwardWeak (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
          caseTerminalTime caseDiffusivity 0 u_tilde p_hat = 0 := by
  refine ⟨fun _ _ ↦ 6, contDiff_const, fun _ _ ↦ by norm_num [casePriorMean_def], fun p_hat ↦ ?_⟩
  rw [repairedIncrementalForwardWeak_def]
  have h0 : ∀ t, (∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (deriv (fun _ : ℝ ↦ (6 : ℝ)) t * p_hat t x +
        caseDiffusivity * ⟪gradient (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (6 : ℝ)) x,
          gradient (p_hat t) x⟫_ℝ +
        ⟪(0 : EuclideanSpace ℝ (Fin 2)),
          gradient (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (6 : ℝ)) x⟫_ℝ * p_hat t x)) = 0 := by
    intro t
    simp [deriv_const, gradient_const_eq_zero]
  simp_rw [Pi.zero_apply, h0, intervalIntegral.integral_zero]

/-- Weak incremental adjoint expression tested against a state perturbation $\hat{u}$. -/
def incrementalAdjointWeak {d_x K d_y : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d_x))) (T κ σ : ℝ)
    (v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    (t_obs : Fin K → ℝ)
    (B : Fin K → ((EuclideanSpace ℝ (Fin d_x) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_y)))
    (active : Finset (Fin K))
    (u_tilde p_tilde u_hat : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, ∫ x in Ω,
    (-deriv (fun τ ↦ p_tilde τ x) t * u_hat t x +
      κ * ⟪gradient (u_hat t) x, gradient (p_tilde t) x⟫_ℝ +
      ⟪v x, gradient (u_hat t) x⟫_ℝ * p_tilde t x)) +
    (1 / σ ^ 2) * ∑ k ∈ active, ⟪B k (u_hat (t_obs k)), B k (u_tilde (t_obs k))⟫_ℝ
/-- Definitional unfolding of `incrementalAdjointWeak`. -/
theorem incrementalAdjointWeak_def {d_x K d_y : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d_x)))
    (T κ σ : ℝ) (v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    (t_obs : Fin K → ℝ)
    (B : Fin K → ((EuclideanSpace ℝ (Fin d_x) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_y)))
    (active : Finset (Fin K))
    (u_tilde p_tilde u_hat : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) :
    incrementalAdjointWeak Ω T κ σ v t_obs B active u_tilde p_tilde u_hat =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (-deriv (fun τ ↦ p_tilde τ x) t * u_hat t x +
          κ * ⟪gradient (u_hat t) x, gradient (p_tilde t) x⟫_ℝ +
          ⟪v x, gradient (u_hat t) x⟫_ℝ * p_tilde t x)) +
        (1 / σ ^ 2) * ∑ k ∈ active, ⟪B k (u_hat (t_obs k)), B k (u_tilde (t_obs k))⟫_ℝ := by rfl

/-- Variation $\delta_u \mathcal{L}^h \hat{u}$ of `secondOrderLagrangian` under
$\tilde{p}(T, x) = 0$ and $\tilde{q}(x) = \tilde{p}(0, x)$ on $\Omega$, yielding
`incrementalAdjointWeak`. -/
theorem deriv_secondOrderLagrangian_u {d_x K d_y : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d_x))} (hΩ_open : IsOpen Ω) (hΩ_bd : Bornology.IsBounded Ω)
    {T κ σ : ℝ} (hT : 0 ≤ T)
    {v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x)} (hv : Continuous v)
    (t_obs : Fin K → ℝ)
    (B : Fin K → ((EuclideanSpace ℝ (Fin d_x) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_y)))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) (active : Finset (Fin K))
    (γ δ : ℝ) (m_prior : EuclideanSpace ℝ (Fin d_x) → ℝ)
    {u u_hat : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ} (p : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ)
    {m : EuclideanSpace ℝ (Fin d_x) → ℝ}
    (u_tilde : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) {p_tilde : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ}
    {q_tilde : EuclideanSpace ℝ (Fin d_x) → ℝ} (m_tilde : EuclideanSpace ℝ (Fin d_x) → ℝ)
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hu_hat : ContDiff ℝ 1 (Function.uncurry u_hat))
    (hp_tilde : ContDiff ℝ 1 (Function.uncurry p_tilde))
    (hq_tilde : Continuous q_tilde) (hm : Continuous m)
    (hp_tilde_T : ∀ x ∈ Ω, p_tilde T x = 0) (hq_tilde_p : ∀ x ∈ Ω, q_tilde x = p_tilde 0 x) :
    deriv (fun ε : ℝ ↦ secondOrderLagrangian Ω T κ σ v t_obs B y active γ δ m_prior
      (fun t x ↦ u t x + ε * u_hat t x) p m u_tilde p_tilde q_tilde m_tilde) 0 =
      incrementalAdjointWeak Ω T κ σ v t_obs B active u_tilde p_tilde u_hat := by
  have hquad : (fun ε : ℝ ↦ secondOrderLagrangian Ω T κ σ v t_obs B y active γ δ m_prior
      (fun t x ↦ u t x + ε * u_hat t x) p m u_tilde p_tilde q_tilde m_tilde) =
      fun ε : ℝ ↦ secondOrderLagrangian Ω T κ σ v t_obs B y active γ δ m_prior u p m
        u_tilde p_tilde q_tilde m_tilde +
        ε * ((∫ t in (0 : ℝ)..T, ∫ x in Ω, weakFwdIntegrand κ v u_hat p_tilde t x) +
          (∫ x in Ω, q_tilde x * u_hat 0 x) +
          (1 / σ ^ 2) * ∑ k ∈ active, ⟪B k (u_hat (t_obs k)), B k (u_tilde (t_obs k))⟫_ℝ) +
        ε ^ 2 * 0 := by
    ext ε
    have hpde := weakFwd_linear_left (κ := κ) hΩ_bd (T := T) ε hv hu hu_hat hp_tilde
    have hic : (∫ x in Ω, q_tilde x * ((u 0 x + ε * u_hat 0 x) - squaredInitialCond m x)) =
        (∫ x in Ω, q_tilde x * (u 0 x - squaredInitialCond m x)) +
          ε * ∫ x in Ω, q_tilde x * u_hat 0 x := by
      have hf : (fun x ↦ q_tilde x * ((u 0 x + ε * u_hat 0 x) - squaredInitialCond m x)) =
          fun x ↦ q_tilde x * (u 0 x - squaredInitialCond m x) +
            ε * (q_tilde x * u_hat 0 x) := by ext x; ring
      have hc0 : Continuous fun x ↦ q_tilde x * (u 0 x - squaredInitialCond m x) :=
        hq_tilde.mul ((hu.continuous.comp (continuous_const.prodMk continuous_id)).sub
          (by rw [squaredInitialCond_def]; exact hm.pow 2))
      have hc1 : Continuous fun x ↦ ε * (q_tilde x * u_hat 0 x) :=
        continuous_const.mul
          (hq_tilde.mul (hu_hat.continuous.comp (continuous_const.prodMk continuous_id)))
      rw [hf, setIntegral_add_of_cont hΩ_bd hc0 hc1, integral_const_mul]
    have hmis : (∑ k ∈ active,
        ⟪B k (fun x ↦ u (t_obs k) x + ε * u_hat (t_obs k) x) - y k, B k (u_tilde (t_obs k))⟫_ℝ) =
        (∑ k ∈ active, ⟪B k (u (t_obs k)) - y k, B k (u_tilde (t_obs k))⟫_ℝ) +
          ε * ∑ k ∈ active, ⟪B k (u_hat (t_obs k)), B k (u_tilde (t_obs k))⟫_ℝ := by
      have hterm : ∀ k ∈ active,
          ⟪B k (fun x ↦ u (t_obs k) x + ε * u_hat (t_obs k) x) - y k,
            B k (u_tilde (t_obs k))⟫_ℝ =
          ⟪B k (u (t_obs k)) - y k, B k (u_tilde (t_obs k))⟫_ℝ +
            ε * ⟪B k (u_hat (t_obs k)), B k (u_tilde (t_obs k))⟫_ℝ := fun k _ ↦ by
        have hlin : B k (fun x ↦ u (t_obs k) x + ε * u_hat (t_obs k) x) - y k =
            (B k (u (t_obs k)) - y k) + ε • B k (u_hat (t_obs k)) := by
          change B k (u (t_obs k) + ε • u_hat (t_obs k)) - y k = _
          rw [map_add, map_smul]; abel
        rw [hlin, inner_add_left, inner_smul_left]; simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [weakFwdIntegrand_apply] at hpde
    simp only [secondOrderLagrangian_def, adjointWeakResidual_def, weakFwdIntegrand_apply]
    rw [hpde, hic, hmis]
    ring
  rw [hquad, (hasDerivAt_quad_zero _ _ _).deriv]
  have hibp := weakFwd_sub_weakAdj_eq (κ := κ) hΩ_bd hT hv hu_hat hp_tilde
  have hT0 : (∫ x in Ω, u_hat T x * p_tilde T x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hp_tilde_T x hx, mul_zero]
  have hq0 : (∫ x in Ω, q_tilde x * u_hat 0 x) = ∫ x in Ω, u_hat 0 x * p_tilde 0 x :=
    setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ by rw [hq_tilde_p x hx, mul_comm]
  have hrew_adj : (∫ t in (0 : ℝ)..T, ∫ x in Ω, weakAdjIntegrand κ v u_hat p_tilde t x) =
      ∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (-deriv (fun τ ↦ p_tilde τ x) t * u_hat t x +
          κ * ⟪gradient (u_hat t) x, gradient (p_tilde t) x⟫_ℝ +
          ⟪v x, gradient (u_hat t) x⟫_ℝ * p_tilde t x) := by
    refine intervalIntegral.integral_congr fun t _ ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [weakAdjIntegrand_apply]; ring
  rw [incrementalAdjointWeak_def, ← hrew_adj]
  linarith

/-- Weak Hessian action $(H(m)\tilde{m}, \hat{m})$ in directions $(\tilde{m}, \hat{m})$. -/
def costHessWeak {d_x : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d_x))) (γ δ : ℝ)
    (p0 p_tilde0 m m_tilde m_hat : EuclideanSpace ℝ (Fin d_x) → ℝ) : ℝ :=
  (∫ x in Ω, ellipticMaternOp γ δ m_hat x * ellipticMaternOp γ δ m_tilde x) -
    (∫ x in Ω, p0 x * (2 * m_hat x * m_tilde x)) -
    ∫ x in Ω, p_tilde0 x * (2 * m x * m_hat x)
/-- Definitional unfolding of `costHessWeak`. -/
theorem costHessWeak_def {d_x : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d_x))) (γ δ : ℝ)
    (p0 p_tilde0 m m_tilde m_hat : EuclideanSpace ℝ (Fin d_x) → ℝ) :
    costHessWeak Ω γ δ p0 p_tilde0 m m_tilde m_hat =
      (∫ x in Ω, ellipticMaternOp γ δ m_hat x * ellipticMaternOp γ δ m_tilde x) -
        (∫ x in Ω, p0 x * (2 * m_hat x * m_tilde x)) -
        ∫ x in Ω, p_tilde0 x * (2 * m x * m_hat x) := by rfl

/-- Strong interior Hessian action $H(m)\tilde{m}(x) = \mathcal{A}^2\tilde{m}(x) -
2 p(0, x)\tilde{m}(x) - 2 \tilde{p}(0, x) m(x)$. -/
def costHessStrong {d_x : ℕ} (γ δ : ℝ) (p0 p_tilde0 m m_tilde : EuclideanSpace ℝ (Fin d_x) → ℝ)
    (x : EuclideanSpace ℝ (Fin d_x)) : ℝ :=
  ellipticMaternOp γ δ (ellipticMaternOp γ δ m_tilde) x -
    2 * p0 x * m_tilde x - 2 * p_tilde0 x * m x
/-- Definitional unfolding of `costHessStrong`. -/
theorem costHessStrong_def {d_x : ℕ} (γ δ : ℝ)
    (p0 p_tilde0 m m_tilde : EuclideanSpace ℝ (Fin d_x) → ℝ) :
    costHessStrong γ δ p0 p_tilde0 m m_tilde =
      fun x ↦ ellipticMaternOp γ δ (ellipticMaternOp γ δ m_tilde) x -
        2 * p0 x * m_tilde x - 2 * p_tilde0 x * m x := by rfl
/-- Pointwise evaluation of `costHessStrong`. -/
@[simp, grind =] theorem costHessStrong_apply {d_x : ℕ} (γ δ : ℝ)
    (p0 p_tilde0 m m_tilde : EuclideanSpace ℝ (Fin d_x) → ℝ) (x : EuclideanSpace ℝ (Fin d_x)) :
    costHessStrong γ δ p0 p_tilde0 m m_tilde x =
      ellipticMaternOp γ δ (ellipticMaternOp γ δ m_tilde) x -
        2 * p0 x * m_tilde x - 2 * p_tilde0 x * m x := by rfl

/-- Variation $\delta_m \mathcal{L}^h \hat{m}$ of `secondOrderLagrangian` under
$\tilde{q}(x) = \tilde{p}(0, x)$ on $\Omega$, yielding `costHessWeak`. -/
theorem deriv_secondOrderLagrangian_m {d_x K d_y : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d_x))} (hΩ_open : IsOpen Ω) (hΩ_bd : Bornology.IsBounded Ω)
    (T κ σ : ℝ) (v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    (t_obs : Fin K → ℝ)
    (B : Fin K → ((EuclideanSpace ℝ (Fin d_x) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_y)))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) (active : Finset (Fin K))
    (γ δ : ℝ) {m_prior : EuclideanSpace ℝ (Fin d_x) → ℝ}
    (u p : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) {m m_hat : EuclideanSpace ℝ (Fin d_x) → ℝ}
    (u_tilde p_tilde : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ)
    {q_tilde m_tilde : EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hm : ContDiff ℝ 2 m) (hm_prior : ContDiff ℝ 2 m_prior)
    (hm_tilde : ContDiff ℝ 2 m_tilde) (hm_hat : ContDiff ℝ 2 m_hat)
    (hu0 : Continuous (u 0)) (hp0 : Continuous (p 0)) (hq_tilde : Continuous q_tilde)
    (hq_tilde_p : ∀ x ∈ Ω, q_tilde x = p_tilde 0 x) :
    deriv (fun ε : ℝ ↦ secondOrderLagrangian Ω T κ σ v t_obs B y active γ δ m_prior u p
      (fun x ↦ m x + ε * m_hat x) u_tilde p_tilde q_tilde m_tilde) 0 =
      costHessWeak Ω γ δ (p 0) (p_tilde 0) m m_tilde m_hat := by
  have hquad : (fun ε : ℝ ↦ secondOrderLagrangian Ω T κ σ v t_obs B y active γ δ m_prior u p
      (fun x ↦ m x + ε * m_hat x) u_tilde p_tilde q_tilde m_tilde) =
      fun ε : ℝ ↦ secondOrderLagrangian Ω T κ σ v t_obs B y active γ δ m_prior u p m
        u_tilde p_tilde q_tilde m_tilde +
        ε * ((∫ x in Ω, ellipticMaternOp γ δ m_hat x * ellipticMaternOp γ δ m_tilde x) -
          (∫ x in Ω, p 0 x * (2 * m_hat x * m_tilde x)) -
          ∫ x in Ω, q_tilde x * (2 * m x * m_hat x)) +
        ε ^ 2 * (-(∫ x in Ω, q_tilde x * (m_hat x) ^ 2)) := by
    ext ε
    have hcg : costGradWeak Ω γ δ m_prior (p 0) (fun x ↦ m x + ε * m_hat x) m_tilde =
        costGradWeak Ω γ δ m_prior (p 0) m m_tilde +
          ε * ((∫ x in Ω, ellipticMaternOp γ δ m_hat x * ellipticMaternOp γ δ m_tilde x) -
            ∫ x in Ω, p 0 x * (2 * m_hat x * m_tilde x)) := by
      simp only [costGradWeak_def]
      have hf1 : (fun x ↦ ellipticMaternOp γ δ (fun z ↦ (m z + ε * m_hat z) - m_prior z) x *
          ellipticMaternOp γ δ m_tilde x) =
          fun x ↦ ellipticMaternOp γ δ (fun z ↦ m z - m_prior z) x *
            ellipticMaternOp γ δ m_tilde x +
            ε * (ellipticMaternOp γ δ m_hat x * ellipticMaternOp γ δ m_tilde x) := by
        ext x
        have hsub : (fun z ↦ (m z + ε * m_hat z) - m_prior z) =
            fun z ↦ (m z - m_prior z) + ε * m_hat z := by ext z; ring
        rw [hsub, ellipticMaternOp_add γ δ (hm.sub hm_prior) (contDiff_const.mul hm_hat) x,
          ellipticMaternOp_const_mul γ δ ε hm_hat x]; ring
      have hf2 : (fun x ↦ 2 * p 0 x * (m x + ε * m_hat x) * m_tilde x) =
          fun x ↦ 2 * p 0 x * m x * m_tilde x + ε * (p 0 x * (2 * m_hat x * m_tilde x)) := by
        ext x; ring
      have hc10 : Continuous fun x ↦
          ellipticMaternOp γ δ (fun z ↦ m z - m_prior z) x * ellipticMaternOp γ δ m_tilde x :=
        (continuous_ellipticMaternOp γ δ (hm.sub hm_prior)).mul
          (continuous_ellipticMaternOp γ δ hm_tilde)
      have hc11 : Continuous fun x ↦
          ε * (ellipticMaternOp γ δ m_hat x * ellipticMaternOp γ δ m_tilde x) :=
        continuous_const.mul ((continuous_ellipticMaternOp γ δ hm_hat).mul
          (continuous_ellipticMaternOp γ δ hm_tilde))
      have hc20 : Continuous fun x ↦ 2 * p 0 x * m x * m_tilde x :=
        ((continuous_const.mul hp0).mul hm.continuous).mul hm_tilde.continuous
      have hc21 : Continuous fun x ↦ ε * (p 0 x * (2 * m_hat x * m_tilde x)) :=
        continuous_const.mul
          (hp0.mul ((continuous_const.mul hm_hat.continuous).mul hm_tilde.continuous))
      rw [hf1, hf2, setIntegral_add_of_cont hΩ_bd hc10 hc11,
        setIntegral_add_of_cont hΩ_bd hc20 hc21, integral_const_mul, integral_const_mul]; ring
    have hic : (∫ x in Ω, q_tilde x * (u 0 x - squaredInitialCond (fun z ↦ m z + ε * m_hat z) x)) =
        ((∫ x in Ω, q_tilde x * (u 0 x - squaredInitialCond m x)) -
          ε * ∫ x in Ω, q_tilde x * (2 * m x * m_hat x)) -
          ε ^ 2 * ∫ x in Ω, q_tilde x * (m_hat x) ^ 2 := by
      have hf : (fun x ↦ q_tilde x * (u 0 x - squaredInitialCond (fun z ↦ m z + ε * m_hat z) x)) =
          fun x ↦ (q_tilde x * (u 0 x - squaredInitialCond m x) -
            ε * (q_tilde x * (2 * m x * m_hat x))) - ε ^ 2 * (q_tilde x * (m_hat x) ^ 2) := by
        ext x; rw [squaredInitialCond_line_expand]; ring
      have hc0 : Continuous fun x ↦ q_tilde x * (u 0 x - squaredInitialCond m x) :=
        hq_tilde.mul (hu0.sub (by rw [squaredInitialCond_def]; exact hm.continuous.pow 2))
      have hc1 : Continuous fun x ↦ ε * (q_tilde x * (2 * m x * m_hat x)) :=
        continuous_const.mul (hq_tilde.mul ((continuous_const.mul hm.continuous).mul
          hm_hat.continuous))
      have hc2 : Continuous fun x ↦ ε ^ 2 * (q_tilde x * (m_hat x) ^ 2) :=
        continuous_const.mul (hq_tilde.mul (hm_hat.continuous.pow 2))
      have hsub1 := setIntegral_sub_of_cont hΩ_bd (hc0.sub hc1) hc2
      have hsub2 := setIntegral_sub_of_cont hΩ_bd hc0 hc1
      rw [hf]
      change (∫ x in Ω,
          ((fun x ↦ q_tilde x * (u 0 x - squaredInitialCond m x)) -
            fun x ↦ ε * (q_tilde x * (2 * m x * m_hat x))) x -
            ε ^ 2 * (q_tilde x * m_hat x ^ 2)) = _
      rw [hsub1]
      change (∫ x in Ω, q_tilde x * (u 0 x - squaredInitialCond m x) -
          ε * (q_tilde x * (2 * m x * m_hat x))) -
          ∫ x in Ω, ε ^ 2 * (q_tilde x * m_hat x ^ 2) = _
      rw [hsub2, integral_const_mul, integral_const_mul]
    simp only [secondOrderLagrangian_def]
    rw [hcg, hic]; ring
  rw [hquad, (hasDerivAt_quad_zero _ _ _).deriv, costHessWeak_def]
  congr 1
  exact setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ by rw [hq_tilde_p x hx]

/-- Under Robin boundary conditions on $\mathcal{A}\tilde{m}$ and $\hat{m}$, `costHessWeak`
equals the $L^2(\Omega)$ inner product with `costHessStrong`. -/
theorem costHessWeak_eq_strong_robin {d_x : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d_x))}
    {D : MeasureTheory.GaussGreenBundle d_x}
    (hΩ : Bornology.IsBounded Ω) (hGG : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    (γ δ β : ℝ) {p0 p_tilde0 m m_tilde m_hat : EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hm : Continuous m) (hm_tilde : ContDiff ℝ 4 m_tilde) (hm_hat : ContDiff ℝ 2 m_hat)
    (hp0 : Continuous p0) (hp_tilde0 : Continuous p_tilde0)
    (hbc_Atilde : ∀ x ∈ frontier Ω,
      γ * ⟪gradient (ellipticMaternOp γ δ m_tilde) x, D.outwardNormal x⟫_ℝ +
        β * ellipticMaternOp γ δ m_tilde x = 0)
    (hbc_hat : ∀ x ∈ frontier Ω,
      γ * ⟪gradient m_hat x, D.outwardNormal x⟫_ℝ + β * m_hat x = 0) :
    costHessWeak Ω γ δ p0 p_tilde0 m m_tilde m_hat =
      ∫ x in Ω, costHessStrong γ δ p0 p_tilde0 m m_tilde x * m_hat x := by
  have hsymm : (∫ x in Ω, ellipticMaternOp γ δ m_hat x * ellipticMaternOp γ δ m_tilde x) =
      ∫ x in Ω, ellipticMaternOp γ δ (ellipticMaternOp γ δ m_tilde) x * m_hat x := by
    have hcomm : (∫ x in Ω, ellipticMaternOp γ δ m_hat x * ellipticMaternOp γ δ m_tilde x) =
        ∫ x in Ω, ellipticMaternOp γ δ m_tilde x * ellipticMaternOp γ δ m_hat x :=
      integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
    rw [hcomm]
    exact ellipticMaternOp_robin_symm hΩ hGG γ δ β
      (contDiff_ellipticMaternOp γ δ hm_tilde (by norm_num)) hm_hat hbc_Atilde hbc_hat
  rw [costHessWeak_def, hsymm]
  have hcA2 := continuous_ellipticMaternOp γ δ
    (contDiff_ellipticMaternOp γ δ hm_tilde (by norm_num))
  have hc1 : Continuous fun x ↦
      ellipticMaternOp γ δ (ellipticMaternOp γ δ m_tilde) x * m_hat x := hcA2.mul hm_hat.continuous
  have hc2 : Continuous fun x ↦ p0 x * (2 * m_hat x * m_tilde x) :=
    hp0.mul ((continuous_const.mul hm_hat.continuous).mul hm_tilde.continuous)
  have hc3 : Continuous fun x ↦ p_tilde0 x * (2 * m x * m_hat x) :=
    hp_tilde0.mul ((continuous_const.mul hm).mul hm_hat.continuous)
  have hsub1 := setIntegral_sub_of_cont hΩ hc1 hc2
  have hsub2 := setIntegral_sub_of_cont hΩ (hc1.sub hc2) hc3
  simp only [Pi.sub_apply] at hsub2
  change (∫ x in Ω, ellipticMaternOp γ δ (ellipticMaternOp γ δ m_tilde) x * m_hat x) -
      (∫ x in Ω, p0 x * (2 * m_hat x * m_tilde x)) -
      ∫ x in Ω, p_tilde0 x * (2 * m x * m_hat x) = _
  rw [← hsub1, ← hsub2]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [costHessStrong_apply]; ring)

/-- Riesz uniqueness of the strong Hessian action on an open bounded domain $\Omega$. -/
theorem eqOn_costHessStrong_of_robin_weak {d_x : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d_x))}
    {D : MeasureTheory.GaussGreenBundle d_x}
    (hΩ_open : IsOpen Ω) (hΩ_bd : Bornology.IsBounded Ω)
    (hGG : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    (γ δ β : ℝ) {p0 p_tilde0 m m_tilde H_act : EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hm : Continuous m) (hm_tilde : ContDiff ℝ 4 m_tilde)
    (hp0 : Continuous p0) (hp_tilde0 : Continuous p_tilde0) (hH : Continuous H_act)
    (hbc_Atilde : ∀ x ∈ frontier Ω,
      γ * ⟪gradient (ellipticMaternOp γ δ m_tilde) x, D.outwardNormal x⟫_ℝ +
        β * ellipticMaternOp γ δ m_tilde x = 0)
    (hrep : ∀ m_hat : EuclideanSpace ℝ (Fin d_x) → ℝ, ContDiff ℝ 2 m_hat →
      (∀ x ∈ frontier Ω, γ * ⟪gradient m_hat x, D.outwardNormal x⟫_ℝ + β * m_hat x = 0) →
      (∫ x in Ω, H_act x * m_hat x) = costHessWeak Ω γ δ p0 p_tilde0 m m_tilde m_hat) :
    ∀ x ∈ Ω, H_act x = costHessStrong γ δ p0 p_tilde0 m m_tilde x := by
  have hcS : Continuous (costHessStrong γ δ p0 p_tilde0 m m_tilde) :=
    ((continuous_ellipticMaternOp γ δ (contDiff_ellipticMaternOp γ δ hm_tilde (by norm_num))).sub
      ((continuous_const.mul hp0).mul hm_tilde.continuous)).sub
      ((continuous_const.mul hp_tilde0).mul hm)
  refine eqOn_of_setIntegral_mul_eq_of_isOpen hΩ_open hH hcS fun φ hφ _ hsupp ↦ ?_
  have hbc_φ := robin_bc_of_tsupport_subset_open hΩ_open γ β D.outwardNormal hsupp
  rw [hrep φ (hφ.of_le (WithTop.coe_le_coe.mpr le_top)) hbc_φ,
    costHessWeak_eq_strong_robin hΩ_bd hGG γ δ β hm hm_tilde
      (hφ.of_le (WithTop.coe_le_coe.mpr le_top)) hp0 hp_tilde0 hbc_Atilde hbc_φ]

/-- Weak Gauss–Newton Hessian bilinear form obtained by omitting the second-order state-residual
term $-\int_\Omega p(0, x) (2 \hat{m}(x)\tilde{m}(x))\,dx$ from `costHessWeak`. -/
def gaussNewtonHessWeak {d_x : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d_x))) (γ δ : ℝ)
    (p_tilde0 m m_tilde m_hat : EuclideanSpace ℝ (Fin d_x) → ℝ) : ℝ :=
  (∫ x in Ω, ellipticMaternOp γ δ m_hat x * ellipticMaternOp γ δ m_tilde x) -
    ∫ x in Ω, p_tilde0 x * (2 * m x * m_hat x)
/-- Definitional unfolding of `gaussNewtonHessWeak`. -/
theorem gaussNewtonHessWeak_def {d_x : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d_x))) (γ δ : ℝ)
    (p_tilde0 m m_tilde m_hat : EuclideanSpace ℝ (Fin d_x) → ℝ) :
    gaussNewtonHessWeak Ω γ δ p_tilde0 m m_tilde m_hat =
      (∫ x in Ω, ellipticMaternOp γ δ m_hat x * ellipticMaternOp γ δ m_tilde x) -
        ∫ x in Ω, p_tilde0 x * (2 * m x * m_hat x) := by rfl

/-- Exact Gauss–Newton symmetric positive-semidefinite structure: when $\tilde{p}$ solves the
incremental adjoint problem for $\tilde{u}$ with $\tilde{p}(T) = 0$ and $\hat{u}$ solves the
repaired incremental forward problem in direction $\hat{m}$ with $\hat{u}(0) = 2 m \hat{m}$,
`gaussNewtonHessWeak` equals $\int_\Omega (\mathcal{A}\hat{m})(\mathcal{A}\tilde{m}) +
\sigma^{-2} \sum_{k \in \mathrm{active}} \langle \mathcal{B}_k \hat{u}(t_k),
\mathcal{B}_k \tilde{u}(t_k) \rangle$. -/
theorem gaussNewtonHessWeak_eq {d_x K d_y : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d_x))} (hΩ_open : IsOpen Ω) (hΩ_bd : Bornology.IsBounded Ω)
    {T κ σ : ℝ} (hT : 0 ≤ T)
    {v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x)} (hv : Continuous v)
    (t_obs : Fin K → ℝ)
    (B : Fin K → ((EuclideanSpace ℝ (Fin d_x) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_y)))
    (active : Finset (Fin K)) (γ δ : ℝ)
    {m m_tilde m_hat : EuclideanSpace ℝ (Fin d_x) → ℝ}
    {u_tilde p_tilde u_hat : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hu_hat : ContDiff ℝ 1 (Function.uncurry u_hat))
    (hp_tilde : ContDiff ℝ 1 (Function.uncurry p_tilde))
    (hfwd_hat : repairedIncrementalForwardWeak Ω T κ v u_hat p_tilde = 0)
    (hic_hat : ∀ x ∈ Ω, u_hat 0 x = 2 * m x * m_hat x)
    (hadj_tilde : incrementalAdjointWeak Ω T κ σ v t_obs B active u_tilde p_tilde u_hat = 0)
    (hp_tilde_T : ∀ x ∈ Ω, p_tilde T x = 0) :
    gaussNewtonHessWeak Ω γ δ (p_tilde 0) m m_tilde m_hat =
      (∫ x in Ω, ellipticMaternOp γ δ m_hat x * ellipticMaternOp γ δ m_tilde x) +
        (1 / σ ^ 2) * ∑ k ∈ active, ⟪B k (u_hat (t_obs k)), B k (u_tilde (t_obs k))⟫_ℝ := by
  have hibp := weakFwd_sub_weakAdj_eq (κ := κ) hΩ_bd hT hv hu_hat hp_tilde
  have hT0 : (∫ x in Ω, u_hat T x * p_tilde T x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hp_tilde_T x hx, mul_zero]
  have hic_eq : (∫ x in Ω, u_hat 0 x * p_tilde 0 x) =
      ∫ x in Ω, p_tilde 0 x * (2 * m x * m_hat x) :=
    setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ by rw [hic_hat x hx, mul_comm]
  have hrew_adj : (∫ t in (0 : ℝ)..T, ∫ x in Ω, weakAdjIntegrand κ v u_hat p_tilde t x) =
      ∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (-deriv (fun τ ↦ p_tilde τ x) t * u_hat t x +
          κ * ⟪gradient (u_hat t) x, gradient (p_tilde t) x⟫_ℝ +
          ⟪v x, gradient (u_hat t) x⟫_ℝ * p_tilde t x) := by
    refine intervalIntegral.integral_congr fun t _ ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [weakAdjIntegrand_apply]; ring
  rw [repairedIncrementalForwardWeak_def] at hfwd_hat
  simp_rw [← weakFwdIntegrand_apply] at hfwd_hat
  rw [incrementalAdjointWeak_def, ← hrew_adj] at hadj_tilde
  rw [gaussNewtonHessWeak_def]
  linarith

/-- Nonnegativity of the quadratic Gauss–Newton Hessian form $(H_{\mathrm{GN}}(m)\hat{m},
\hat{m}) \ge 0$. -/
theorem gaussNewtonHessWeak_self_nonneg {d_x K d_y : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d_x))} (hΩ_open : IsOpen Ω) (hΩ_bd : Bornology.IsBounded Ω)
    {T κ σ : ℝ} (hT : 0 ≤ T)
    {v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x)} (hv : Continuous v)
    (t_obs : Fin K → ℝ)
    (B : Fin K → ((EuclideanSpace ℝ (Fin d_x) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_y)))
    (active : Finset (Fin K)) (γ δ : ℝ)
    {m m_hat : EuclideanSpace ℝ (Fin d_x) → ℝ}
    {u_hat p_tilde : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hu_hat : ContDiff ℝ 1 (Function.uncurry u_hat))
    (hp_tilde : ContDiff ℝ 1 (Function.uncurry p_tilde))
    (hfwd_hat : repairedIncrementalForwardWeak Ω T κ v u_hat p_tilde = 0)
    (hic_hat : ∀ x ∈ Ω, u_hat 0 x = 2 * m x * m_hat x)
    (hadj_tilde : incrementalAdjointWeak Ω T κ σ v t_obs B active u_hat p_tilde u_hat = 0)
    (hp_tilde_T : ∀ x ∈ Ω, p_tilde T x = 0) :
    0 ≤ gaussNewtonHessWeak Ω γ δ (p_tilde 0) m m_hat m_hat := by
  rw [gaussNewtonHessWeak_eq hΩ_open hΩ_bd hT hv t_obs B active γ δ hu_hat hp_tilde hfwd_hat
    hic_hat hadj_tilde hp_tilde_T]
  have h1 : 0 ≤ ∫ x in Ω, ellipticMaternOp γ δ m_hat x * ellipticMaternOp γ δ m_hat x :=
    integral_nonneg fun x ↦ mul_self_nonneg _
  have h2 : 0 ≤ (1 / σ ^ 2) * ∑ k ∈ active, ⟪B k (u_hat (t_obs k)), B k (u_hat (t_obs k))⟫_ℝ :=
    mul_nonneg (div_nonneg zero_le_one (sq_nonneg σ))
      (Finset.sum_nonneg fun k _ ↦ real_inner_self_nonneg)
  linarith

end SecondOrderLagrangianAndSourceErratum

/-! ### Sensitivity PDE, Backward Adjoint Conservation Law, and Active Subspace Jacobian -/

section SensitivityPDEAndAdjointJacobian

/-- Strong backward adjoint PDE operator
$-\partial_\tau p(\tau, x) - \kappa \Delta p(\tau, x) - \langle v(x), \nabla p(\tau, x) \rangle$.
-/
def backwardAdjointOp {d_x : ℕ} (κ : ℝ)
    (v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    (p : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin d_x)) : ℝ :=
  -deriv (fun s ↦ p s x) τ - κ * Δ (p τ) x - ⟪v x, gradient (p τ) x⟫_ℝ
/-- Definitional unfolding of `backwardAdjointOp`. -/
theorem backwardAdjointOp_def {d_x : ℕ} (κ : ℝ)
    (v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    (p : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) :
    backwardAdjointOp κ v p =
      fun τ x ↦ -deriv (fun s ↦ p s x) τ - κ * Δ (p τ) x - ⟪v x, gradient (p τ) x⟫_ℝ := by rfl
/-- Pointwise evaluation of `backwardAdjointOp`. -/
@[simp, grind =] theorem backwardAdjointOp_apply {d_x : ℕ} (κ : ℝ)
    (v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    (p : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ) (τ : ℝ) (x : EuclideanSpace ℝ (Fin d_x)) :
    backwardAdjointOp κ v p τ x =
      -deriv (fun s ↦ p s x) τ - κ * Δ (p τ) x - ⟪v x, gradient (p τ) x⟫_ℝ := by rfl

/-- Spatial-temporal duality conservation law: if $v \in C^1$ is divergence-free in $\Omega$ and
tangential on $\partial\Omega$ ($\langle v, n \rangle = 0$), $\hat{u}$ solves the forward
sensitivity PDE on $(0, t) \times \Omega$ with homogeneous Neumann boundary conditions, and $p$
solves the backward adjoint PDE on $(0, t) \times \Omega$ with homogeneous Neumann boundary
conditions, then $\int_\Omega \hat{u}(t, x) p(t, x)\,dx = \int_\Omega \hat{u}(0, x) p(0, x)\,dx$.
-/
theorem sensitivity_adjoint_conservation {d_x : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d_x))} {D : MeasureTheory.GaussGreenBundle d_x}
    (hΩ_open : IsOpen Ω) (hΩ_bd : Bornology.IsBounded Ω)
    (hGG : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    {t κ : ℝ} (ht : 0 ≤ t)
    {v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x)}
    (hv : ContDiff ℝ 1 v) (hdiv : ∀ x ∈ Ω, MeasureTheory.fderivDivergence v x = 0)
    (hvn : ∀ x ∈ frontier Ω, ⟪v x, D.outwardNormal x⟫_ℝ = 0)
    {u_hat p : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hu_t : ContDiff ℝ 1 (Function.uncurry u_hat)) (hp_t : ContDiff ℝ 1 (Function.uncurry p))
    (hu_x : ∀ τ ∈ Ioo 0 t, ContDiff ℝ 2 (u_hat τ))
    (hp_x : ∀ τ ∈ Ioo 0 t, ContDiff ℝ 2 (p τ))
    (hu_pde : ∀ τ ∈ Ioo 0 t, ∀ x ∈ Ω, advectionDiffusionOp κ v u_hat τ x = 0)
    (hp_pde : ∀ τ ∈ Ioo 0 t, ∀ x ∈ Ω, backwardAdjointOp κ v p τ x = 0)
    (hu_bc : ∀ τ ∈ Ioo 0 t, ∀ x ∈ frontier Ω, ⟪gradient (u_hat τ) x, D.outwardNormal x⟫_ℝ = 0)
    (hp_bc : ∀ τ ∈ Ioo 0 t, ∀ x ∈ frontier Ω, ⟪gradient (p τ) x, D.outwardNormal x⟫_ℝ = 0) :
    (∫ x in Ω, u_hat t x * p t x) = ∫ x in Ω, u_hat 0 x * p 0 x := by
  have hibp := intervalIntegral_setIntegral_time_ibp hΩ_bd ht hu_t hp_t
  have hii1 : IntervalIntegrable (fun τ ↦ ∫ x in Ω, deriv (fun s ↦ u_hat s x) τ * p τ x)
      volume 0 t :=
    intervalIntegrable_setIntegral_of_continuous hΩ_bd
      (f := fun τ x ↦ deriv (fun s ↦ u_hat s x) τ * p τ x)
      ((continuous_uncurry_time_deriv hu_t).mul hp_t.continuous)
  have hii2 : IntervalIntegrable (fun τ ↦ ∫ x in Ω, u_hat τ x * deriv (fun s ↦ p s x) τ)
      volume 0 t :=
    intervalIntegrable_setIntegral_of_continuous hΩ_bd
      (f := fun τ x ↦ u_hat τ x * deriv (fun s ↦ p s x) τ)
      (hu_t.continuous.mul (continuous_uncurry_time_deriv hp_t))
  have hsum0 : (∫ τ in (0 : ℝ)..t, ∫ x in Ω, deriv (fun s ↦ u_hat s x) τ * p τ x) +
      (∫ τ in (0 : ℝ)..t, ∫ x in Ω, u_hat τ x * deriv (fun s ↦ p s x) τ) = 0 := by
    rw [← intervalIntegral.integral_add hii1 hii2, intervalIntegral.integral_of_le ht,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
    have hu1 : ContDiff ℝ 1 (u_hat τ) := (hu_x τ hτ).of_le (by norm_num)
    have hp1 : ContDiff ℝ 1 (p τ) := (hp_x τ hτ).of_le (by norm_num)
    have hc_du : Continuous fun x ↦ deriv (fun s ↦ u_hat s x) τ :=
      (continuous_uncurry_time_deriv hu_t).comp (continuous_const.prodMk continuous_id)
    have hc_dp : Continuous fun x ↦ deriv (fun s ↦ p s x) τ :=
      (continuous_uncurry_time_deriv hp_t).comp (continuous_const.prodMk continuous_id)
    have hlap_u := neumann_laplacian_ibp hΩ_bd hGG κ (hu_x τ hτ) hp1 (hu_bc τ hτ)
    have hlap_p := neumann_laplacian_ibp hΩ_bd hGG κ (hp_x τ hτ) hu1 (hp_bc τ hτ)
    have hgrad_comm : (∫ x in Ω, ⟪gradient (p τ) x, gradient (u_hat τ) x⟫_ℝ) =
        ∫ x in Ω, ⟪gradient (u_hat τ) x, gradient (p τ) x⟫_ℝ :=
      integral_congr_ae (ae_of_all _ fun _ ↦ real_inner_comm _ _)
    rw [hgrad_comm] at hlap_p
    have hadv := advective_ibp_of_div_free_tangential hΩ_open hΩ_bd hGG hv hdiv hvn hu1 hp1
    have hf1 : (∫ x in Ω, deriv (fun s ↦ u_hat s x) τ * p τ x) =
        -(∫ x in Ω, (-κ * Δ (u_hat τ) x) * p τ x) -
          ∫ x in Ω, ⟪v x, gradient (u_hat τ) x⟫_ℝ * p τ x := by
      have hcongr : (∫ x in Ω, advectionDiffusionOp κ v u_hat τ x * p τ x) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hu_pde τ hτ x hx, zero_mul]
      have hsplit : (fun x ↦ advectionDiffusionOp κ v u_hat τ x * p τ x) =
          fun x ↦ (deriv (fun s ↦ u_hat s x) τ * p τ x + (-κ * Δ (u_hat τ) x) * p τ x) +
            ⟪v x, gradient (u_hat τ) x⟫_ℝ * p τ x := by
        ext x; simp only [advectionDiffusionOp_apply]; ring
      have hcA : Continuous fun x ↦ deriv (fun s ↦ u_hat s x) τ * p τ x := hc_du.mul hp1.continuous
      have hcB : Continuous fun x ↦ (-κ * Δ (u_hat τ) x) * p τ x :=
        (continuous_const.mul (hu_x τ hτ).continuous_laplacian).mul hp1.continuous
      have hcC : Continuous fun x ↦ ⟪v x, gradient (u_hat τ) x⟫_ℝ * p τ x :=
        (hv.continuous.inner (TauCeti.PDE.contDiff_gradient (k := 0) hu1).continuous).mul
          hp1.continuous
      have hadd1 := setIntegral_add_of_cont hΩ_bd (hcA.add hcB) hcC
      have hadd2 := setIntegral_add_of_cont hΩ_bd hcA hcB
      rw [hsplit] at hcongr
      change (∫ x in Ω,
          ((fun x ↦ deriv (fun s ↦ u_hat s x) τ * p τ x) +
            fun x ↦ (-κ * Δ (u_hat τ) x) * p τ x) x +
            ⟪v x, gradient (u_hat τ) x⟫_ℝ * p τ x) = 0 at hcongr
      rw [hadd1] at hcongr
      change (∫ x in Ω,
          deriv (fun s ↦ u_hat s x) τ * p τ x + (-κ * Δ (u_hat τ) x) * p τ x) +
          ∫ x in Ω, ⟪v x, gradient (u_hat τ) x⟫_ℝ * p τ x = 0 at hcongr
      rw [hadd2] at hcongr
      linarith
    have hf2 : (∫ x in Ω, u_hat τ x * deriv (fun s ↦ p s x) τ) =
        (∫ x in Ω, (-κ * Δ (p τ) x) * u_hat τ x) -
          ∫ x in Ω, u_hat τ x * ⟪v x, gradient (p τ) x⟫_ℝ := by
      have hcongr : (∫ x in Ω, u_hat τ x * backwardAdjointOp κ v p τ x) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hp_pde τ hτ x hx, mul_zero]
      have hsplit : (fun x ↦ u_hat τ x * backwardAdjointOp κ v p τ x) =
          fun x ↦ ((-κ * Δ (p τ) x) * u_hat τ x - u_hat τ x * deriv (fun s ↦ p s x) τ) -
            u_hat τ x * ⟪v x, gradient (p τ) x⟫_ℝ := by
        ext x; simp only [backwardAdjointOp_apply]; ring
      have hcA : Continuous fun x ↦ (-κ * Δ (p τ) x) * u_hat τ x :=
        (continuous_const.mul (hp_x τ hτ).continuous_laplacian).mul hu1.continuous
      have hcB : Continuous fun x ↦ u_hat τ x * deriv (fun s ↦ p s x) τ := hu1.continuous.mul hc_dp
      have hcC : Continuous fun x ↦ u_hat τ x * ⟪v x, gradient (p τ) x⟫_ℝ :=
        hu1.continuous.mul (hv.continuous.inner
          (TauCeti.PDE.contDiff_gradient (k := 0) hp1).continuous)
      have hsub1 := setIntegral_sub_of_cont hΩ_bd (hcA.sub hcB) hcC
      have hsub2 := setIntegral_sub_of_cont hΩ_bd hcA hcB
      rw [hsplit] at hcongr
      change (∫ x in Ω,
          ((fun x ↦ (-κ * Δ (p τ) x) * u_hat τ x) -
            fun x ↦ u_hat τ x * deriv (fun s ↦ p s x) τ) x -
            u_hat τ x * ⟪v x, gradient (p τ) x⟫_ℝ) = 0 at hcongr
      rw [hsub1] at hcongr
      change (∫ x in Ω, (-κ * Δ (p τ) x) * u_hat τ x - u_hat τ x * deriv (fun s ↦ p s x) τ) -
          ∫ x in Ω, u_hat τ x * ⟪v x, gradient (p τ) x⟫_ℝ = 0 at hcongr
      rw [hsub2] at hcongr
      linarith
    linarith
  linarith

/-- General $L^2(\Omega)$ adjoint Jacobian pairing: under the linearized initial condition
$\hat{u}(0, x) = 2 m(x)\hat{m}(x)$ and terminal adjoint condition $p(t, x) = w(x)$ on $\Omega$,
$\int_\Omega w(x)\hat{u}(t, x)\,dx = \int_\Omega (2 m(x) p(0, x))\hat{m}(x)\,dx$. -/
theorem adjoint_jacobian_inner_eq {d_x : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d_x))} {D : MeasureTheory.GaussGreenBundle d_x}
    (hΩ_open : IsOpen Ω) (hΩ_bd : Bornology.IsBounded Ω)
    (hGG : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    {t κ : ℝ} (ht : 0 ≤ t)
    {v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x)}
    (hv : ContDiff ℝ 1 v) (hdiv : ∀ x ∈ Ω, MeasureTheory.fderivDivergence v x = 0)
    (hvn : ∀ x ∈ frontier Ω, ⟪v x, D.outwardNormal x⟫_ℝ = 0)
    {m m_hat w : EuclideanSpace ℝ (Fin d_x) → ℝ}
    {u_hat p : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hu_t : ContDiff ℝ 1 (Function.uncurry u_hat)) (hp_t : ContDiff ℝ 1 (Function.uncurry p))
    (hu_x : ∀ τ ∈ Ioo 0 t, ContDiff ℝ 2 (u_hat τ))
    (hp_x : ∀ τ ∈ Ioo 0 t, ContDiff ℝ 2 (p τ))
    (hu_pde : ∀ τ ∈ Ioo 0 t, ∀ x ∈ Ω, advectionDiffusionOp κ v u_hat τ x = 0)
    (hp_pde : ∀ τ ∈ Ioo 0 t, ∀ x ∈ Ω, backwardAdjointOp κ v p τ x = 0)
    (hu_bc : ∀ τ ∈ Ioo 0 t, ∀ x ∈ frontier Ω, ⟪gradient (u_hat τ) x, D.outwardNormal x⟫_ℝ = 0)
    (hp_bc : ∀ τ ∈ Ioo 0 t, ∀ x ∈ frontier Ω, ⟪gradient (p τ) x, D.outwardNormal x⟫_ℝ = 0)
    (hu0 : ∀ x ∈ Ω, u_hat 0 x = 2 * m x * m_hat x)
    (hpt : ∀ x ∈ Ω, p t x = w x) :
    (∫ x in Ω, w x * u_hat t x) = ∫ x in Ω, (2 * m x * p 0 x) * m_hat x := by
  have hcons := sensitivity_adjoint_conservation hΩ_open hΩ_bd hGG ht hv hdiv hvn hu_t hp_t
    hu_x hp_x hu_pde hp_pde hu_bc hp_bc
  have hlhs : (∫ x in Ω, w x * u_hat t x) = ∫ x in Ω, u_hat t x * p t x :=
    setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ by rw [hpt x hx, mul_comm]
  have hrhs : (∫ x in Ω, u_hat 0 x * p 0 x) = ∫ x in Ω, (2 * m x * p 0 x) * m_hat x :=
    setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ by rw [hu0 x hx]; ring
  exact hlhs.trans (hcons.trans hrhs)

/-- Active-subspace self-paired Jacobian identity ($p(t, x) = \hat{u}(t, x)$ on $\Omega$):
$\int_\Omega \hat{u}(t, x)^2\,dx = \int_\Omega (2 m(x) p(0, x))\hat{m}(x)\,dx$, identifying
$(\nabla_m u(t))^* \hat{u}(t) = 2 m p(0)$ in $L^2(\Omega)$. -/
theorem adjoint_jacobian_norm_sq_eq {d_x : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d_x))} {D : MeasureTheory.GaussGreenBundle d_x}
    (hΩ_open : IsOpen Ω) (hΩ_bd : Bornology.IsBounded Ω)
    (hGG : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    {t κ : ℝ} (ht : 0 ≤ t)
    {v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x)}
    (hv : ContDiff ℝ 1 v) (hdiv : ∀ x ∈ Ω, MeasureTheory.fderivDivergence v x = 0)
    (hvn : ∀ x ∈ frontier Ω, ⟪v x, D.outwardNormal x⟫_ℝ = 0)
    {m m_hat : EuclideanSpace ℝ (Fin d_x) → ℝ}
    {u_hat p : ℝ → EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hu_t : ContDiff ℝ 1 (Function.uncurry u_hat)) (hp_t : ContDiff ℝ 1 (Function.uncurry p))
    (hu_x : ∀ τ ∈ Ioo 0 t, ContDiff ℝ 2 (u_hat τ))
    (hp_x : ∀ τ ∈ Ioo 0 t, ContDiff ℝ 2 (p τ))
    (hu_pde : ∀ τ ∈ Ioo 0 t, ∀ x ∈ Ω, advectionDiffusionOp κ v u_hat τ x = 0)
    (hp_pde : ∀ τ ∈ Ioo 0 t, ∀ x ∈ Ω, backwardAdjointOp κ v p τ x = 0)
    (hu_bc : ∀ τ ∈ Ioo 0 t, ∀ x ∈ frontier Ω, ⟪gradient (u_hat τ) x, D.outwardNormal x⟫_ℝ = 0)
    (hp_bc : ∀ τ ∈ Ioo 0 t, ∀ x ∈ frontier Ω, ⟪gradient (p τ) x, D.outwardNormal x⟫_ℝ = 0)
    (hu0 : ∀ x ∈ Ω, u_hat 0 x = 2 * m x * m_hat x)
    (hpt : ∀ x ∈ Ω, p t x = u_hat t x) :
    (∫ x in Ω, (u_hat t x) ^ 2) = ∫ x in Ω, (2 * m x * p 0 x) * m_hat x := by
  have h := adjoint_jacobian_inner_eq hΩ_open hΩ_bd hGG ht hv hdiv hvn hu_t hp_t hu_x hp_x
    hu_pde hp_pde hu_bc hp_bc hu0 hpt
  simpa [sq] using h

/-- Pointwise Riesz identification of $(\nabla_m u(t))^* w = 2 m p(0)$ on $\Omega$: any
continuous representative $J_{\mathrm{adj}}$ satisfying $\int_\Omega J_{\mathrm{adj}} \hat{m} =
\int_\Omega (2 m p(0)) \hat{m}$ for all compactly supported smooth perturbations $\hat{m}$ in
$\Omega$ equals $2 m(x) p(0, x)$ everywhere on $\Omega$. -/
theorem eqOn_two_mul_adjoint_zero_of_inner_eq {d_x : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d_x))} (hΩ_open : IsOpen Ω)
    {m p0 J_adj : EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hm : Continuous m) (hp0 : Continuous p0) (hJ : Continuous J_adj)
    (h : ∀ m_hat : EuclideanSpace ℝ (Fin d_x) → ℝ, ContDiff ℝ ∞ m_hat →
      HasCompactSupport m_hat → tsupport m_hat ⊆ Ω →
      (∫ x in Ω, J_adj x * m_hat x) = ∫ x in Ω, (2 * m x * p0 x) * m_hat x) :
    ∀ x ∈ Ω, J_adj x = 2 * m x * p0 x :=
  eqOn_of_setIntegral_mul_eq_of_isOpen hΩ_open hJ ((continuous_const.mul hm).mul hp0) h

/-- Non-zero divergence-free tangential swirling velocity field $v(x_1, x_2) = (-x_2, x_1)$ on
$B(0, 1) \subset \mathbb{R}^2$ demonstrating joint non-vacuity of the velocity hypotheses in
`sensitivity_adjoint_conservation`. -/
def swirlingDiskVelocity : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  -(EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

/-- Joint non-vacuity of the swirling velocity field on $B(0, 1) \subset \mathbb{R}^2$:
`swirlingDiskVelocity` is $C^\infty$, non-zero, divergence-free everywhere, and strictly
orthogonal to the outward normal of `TauCeti.PDE.ballGaussGreenBundle 0 1` on $\partial B(0, 1)$.
-/
theorem swirlingDiskVelocity_div_free_tangential :
    ContDiff ℝ ∞ swirlingDiskVelocity ∧
      swirlingDiskVelocity (EuclideanSpace.single 0 1) ≠ 0 ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), MeasureTheory.fderivDivergence swirlingDiskVelocity x = 0) ∧
      ∀ x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
        ⟪swirlingDiskVelocity x,
          (TauCeti.PDE.ballGaussGreenBundle 0 1).outwardNormal x⟫_ℝ = 0 := by
  refine ⟨swirlingDiskVelocity.contDiff, ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · intro h0
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h0
    simp [swirlingDiskVelocity] at h1
  · rw [MeasureTheory.fderivDivergence_apply, Fin.sum_univ_two]
    let c0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := -(EuclideanSpace.proj (1 : Fin 2))
    let c1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    have hc0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ swirlingDiskVelocity y 0) = c0 := by
      ext y; simp [swirlingDiskVelocity, c0]
    have hc1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ swirlingDiskVelocity y 1) = c1 := by
      ext y; simp [swirlingDiskVelocity, c1]
    rw [hc0, hc1, c0.fderiv, c1.fderiv]
    simp [c0, c1]
  · rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm] at hx
    rw [TauCeti.PDE.ballGaussGreenBundle_outwardNormal]
    simp [sub_zero, hx, PiLp.inner_apply, Fin.sum_univ_two, swirlingDiskVelocity]; ring

end SensitivityPDEAndAdjointJacobian

end Papers.arxiv_2601_05868

end
