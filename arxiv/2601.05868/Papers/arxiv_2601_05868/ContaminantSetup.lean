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

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces
public import PaperLib.Analysis.ParabolicEllipticSchauder.UnitBallDomain
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Contaminant Source Tracking: Physical Setup, Sensor Placement, and Elliptic Matérn Operator

This module formalizes Sections 6.1–6.3 and the elliptic Matérn / Gauss–Green calculus of
Section 6.4 ("Case study: Optimal tracking of contaminant source", lines 620–760) of Shen and
Chen (`arXiv:2601.05868v1`) under standard Lean axioms on bounded Euclidean domains equipped
with `MeasureTheory.GaussGreenBundle` and `MeasureTheory.IsGaussGreenBoundaryDomain`.

The continuous MAP objective, first-order Lagrangian adjoint gradient, second-order Lagrangian
Hessian analysis, `\eqref{eq: incremental forward problem weak form}` counterexample, and
Section 6.5 sensitivity/backward-adjoint duality are formalized downstream in
`Papers.arxiv_2601_05868.AdvectionDiffusion` and
`Papers.arxiv_2601_05868.AdjointHessian`.

## Main declarations

* `Papers.arxiv_2601_05868.caseTerminalTime`, `Papers.arxiv_2601_05868.caseDiffusivity`,
  `Papers.arxiv_2601_05868.caseReynolds`, `Papers.arxiv_2601_05868.casePriorMean`,
  `Papers.arxiv_2601_05868.caseAlpha`, `Papers.arxiv_2601_05868.caseGamma`,
  `Papers.arxiv_2601_05868.caseDelta`, `Papers.arxiv_2601_05868.caseRobinBeta`: physical and
  prior hyperparameters with positivity lemmas.
* `Papers.arxiv_2601_05868.squaredInitialCond`,
  `Papers.arxiv_2601_05868.deriv_squaredInitialCond_line`: nonnegativity and exact directional
  linearization $2 m \hat{m}$ of the squared initial condition $u(0, x) = m(x)^2$.
* `Papers.arxiv_2601_05868.casePhysicalDomain`,
  `Papers.arxiv_2601_05868.steadyNavierStokesResidual`,
  `Papers.arxiv_2601_05868.boundaryVelG1`, `Papers.arxiv_2601_05868.boundaryVelG2`,
  `Papers.arxiv_2601_05868.inner_boundaryVelG1_wall_normal_eq_zero`,
  `Papers.arxiv_2601_05868.inner_boundaryVelG2_wall_normal_eq_zero`: two-building perforated
  unit-square domain, steady-state Navier–Stokes operator, and wall-normal orthogonality
  $\vec{g}_i \cdot \vec{n} = 0$ on all outer and interior building walls.
* `Papers.arxiv_2601_05868.caseStageSchedule`, `Papers.arxiv_2601_05868.caseObsTime`,
  `Papers.arxiv_2601_05868.caseSimTime`, `Papers.arxiv_2601_05868.pointwiseSensorObs`,
  `Papers.arxiv_2601_05868.sensorStep`, `Papers.arxiv_2601_05868.sensorTrajectory`,
  `Papers.arxiv_2601_05868.sensorTrajectory_mem_box`: observation schedule partition,
  simulation time-grid embedding, sequential sensor updates, and all-stage rectangular box
  invariance under $N$-step clearance bounds.
* `Papers.arxiv_2601_05868.ellipticMaternOp`,
  `Papers.arxiv_2601_05868.greens_first_identity`,
  `Papers.arxiv_2601_05868.ellipticMaternOp_robin_symm`,
  `Papers.arxiv_2601_05868.eqOn_of_setIntegral_mul_eq_of_isOpen`: elliptic Matérn precision
  factor $\mathcal{A} = -\gamma \Delta + \delta I$, Green's first identity, Robin
  self-adjointness, and the fundamental lemma of the calculus of variations.

## Source correspondence

* §6.1 (`\eqref{eq: time-dependent advection-diffusion equation}`,
  `\eqref{eq: steady-state Navier-Stokes}`, lines 625–671): `caseTerminalTime`,
  `caseDiffusivity`, `caseReynolds`, `squaredInitialCond`, `casePhysicalDomain`,
  `steadyNavierStokesResidual`, `boundaryVelG1`, `boundaryVelG2`,
  `inner_boundaryVelG1_wall_normal_eq_zero`.
* §6.2 (`\eqref{eq: sets of indices of observation time points}`, lines 673–700):
  `casePriorMean`, `caseAlpha`, `caseGamma`, `caseDelta`, `caseRobinBeta`,
  `caseStageSchedule`, `caseObsTime`, `caseSimTime`, `caseObsTime_eq_caseSimTime`,
  `caseNoiseVar`.
* §6.3 (`\eqref{eq: sensor placement update x coordinate}`–
  `\eqref{eq: sensor placement update y coordinate}`, lines 701–739): `pointwiseSensorObs`,
  `sensorStep`, `sensorTrajectory`, `sensorTrajectory_mem_box`,
  `benchmarkSensor_trajectory_mem_box`.
* §6.4 elliptic Matérn operator and Robin symmetry: `ellipticMaternOp`,
  `greens_first_identity`, `neumann_laplacian_ibp`, `advective_ibp_of_div_free_tangential`,
  `ellipticMaternOp_robin_symm`, `ellipticMaternOp_sq_robin`, `robinDiskWitness_satisfies_robin`.

## Formalization Notes

None for §6.1–§6.3; see `Papers.arxiv-2601.05868.AdjointHessian` for the
`\eqref{eq: incremental forward problem weak form}` discrepancy in §6.4 Part 2.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Gradient InnerProductSpace Laplacian Topology

namespace Papers.arxiv_2601_05868

/-! ### Physical Parameters, Perforated Domain, Initial Condition, and Lid-Driven Velocity -/

section PhysicalParametersAndInitialField

/-- Terminal time $T = 4.0$ of the contaminant transport case study. -/
def caseTerminalTime : ℝ := 4
/-- Definitional value of `caseTerminalTime`. -/
@[simp, grind =] theorem caseTerminalTime_def : caseTerminalTime = 4 := by rfl

/-- Diffusivity coefficient $\kappa = 0.001$ of the contaminant transport model. -/
def caseDiffusivity : ℝ := (1 : ℝ) / 1000
/-- Definitional value of `caseDiffusivity`. -/
@[simp, grind =] theorem caseDiffusivity_def : caseDiffusivity = (1 : ℝ) / 1000 := by rfl

/-- Reynolds number $\mathrm{Re} = 100$ of the driving steady-state Navier–Stokes flow. -/
def caseReynolds : ℝ := 100
/-- Definitional value of `caseReynolds`. -/
@[simp, grind =] theorem caseReynolds_def : caseReynolds = 100 := by rfl

/-- Constant prior mean value $m_{\mathrm{prior}} = 3.0$ of the Gaussian random field. -/
def casePriorMean : ℝ := 3
/-- Definitional value of `casePriorMean`. -/
@[simp, grind =] theorem casePriorMean_def : casePriorMean = 3 := by rfl

/-- Matérn covariance exponent $\alpha = 2$. -/
def caseAlpha : ℝ := 2
/-- Definitional value of `caseAlpha`. -/
@[simp, grind =] theorem caseAlpha_def : caseAlpha = 2 := by rfl

/-- Elliptic Matérn Laplacian weight $\gamma = 0.1$. -/
def caseGamma : ℝ := (1 : ℝ) / 10
/-- Definitional value of `caseGamma`. -/
@[simp, grind =] theorem caseGamma_def : caseGamma = (1 : ℝ) / 10 := by rfl

/-- Elliptic Matérn screening weight $\delta = 0.8$. -/
def caseDelta : ℝ := (8 : ℝ) / 10
/-- Definitional value of `caseDelta`. -/
@[simp, grind =] theorem caseDelta_def : caseDelta = (8 : ℝ) / 10 := by rfl

/-- Boundary-artifact-mitigating Robin coefficient
$\beta(\gamma, \delta) = \gamma \sqrt{\delta / \gamma} / 1.42$. -/
def caseRobinBeta (γ δ : ℝ) : ℝ := γ * Real.sqrt (δ / γ) / 1.42
/-- Definitional formula for `caseRobinBeta`. -/
theorem caseRobinBeta_def (γ δ : ℝ) : caseRobinBeta γ δ = γ * Real.sqrt (δ / γ) / 1.42 := by rfl
/-- Pointwise evaluation of `caseRobinBeta`. -/
@[simp, grind =] theorem caseRobinBeta_apply (γ δ : ℝ) :
    caseRobinBeta γ δ = γ * Real.sqrt (δ / γ) / 1.42 := by rfl

/-- Positivity of `caseTerminalTime`. -/
theorem caseTerminalTime_pos : 0 < caseTerminalTime := by norm_num [caseTerminalTime_def]
/-- Positivity of `caseDiffusivity`. -/
theorem caseDiffusivity_pos : 0 < caseDiffusivity := by norm_num [caseDiffusivity_def]
/-- Positivity of `caseReynolds`. -/
theorem caseReynolds_pos : 0 < caseReynolds := by norm_num [caseReynolds_def]
/-- Positivity of `caseGamma`. -/
theorem caseGamma_pos : 0 < caseGamma := by norm_num [caseGamma_def]
/-- Positivity of `caseDelta`. -/
theorem caseDelta_pos : 0 < caseDelta := by norm_num [caseDelta_def]

/-- The Robin coefficient $\beta(\gamma, \delta)$ is strictly positive whenever $\gamma > 0$
and $\delta > 0$. -/
theorem caseRobinBeta_pos {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) : 0 < caseRobinBeta γ δ :=
  div_pos (mul_pos hγ (Real.sqrt_pos.mpr (div_pos hδ hγ))) (by norm_num)

/-- Positivity of the case-study Robin coefficient `caseRobinBeta caseGamma caseDelta`. -/
theorem caseRobinBeta_caseGamma_caseDelta_pos : 0 < caseRobinBeta caseGamma caseDelta :=
  caseRobinBeta_pos caseGamma_pos caseDelta_pos

/-- Squared initial concentration field $u_0(x) = m(x)^2$ induced by a parameter field $m$. -/
def squaredInitialCond {d_x : ℕ} (m : EuclideanSpace ℝ (Fin d_x) → ℝ)
    (x : EuclideanSpace ℝ (Fin d_x)) : ℝ := (m x) ^ 2
/-- Function-level unfolding of `squaredInitialCond`. -/
theorem squaredInitialCond_def {d_x : ℕ} (m : EuclideanSpace ℝ (Fin d_x) → ℝ) :
    squaredInitialCond m = fun x ↦ (m x) ^ 2 := by rfl
/-- Pointwise evaluation of `squaredInitialCond`. -/
@[simp, grind =] theorem squaredInitialCond_apply {d_x : ℕ}
    (m : EuclideanSpace ℝ (Fin d_x) → ℝ) (x : EuclideanSpace ℝ (Fin d_x)) :
    squaredInitialCond m x = (m x) ^ 2 := by rfl

/-- Squaring the parameter field guarantees nonnegativity of the initial contaminant
concentration everywhere on $\mathbb{R}^{d_x}$. -/
theorem squaredInitialCond_nonneg {d_x : ℕ} (m : EuclideanSpace ℝ (Fin d_x) → ℝ)
    (x : EuclideanSpace ℝ (Fin d_x)) : 0 ≤ squaredInitialCond m x := sq_nonneg (m x)

/-- Exact scalar Fréchet derivative of the squaring map $s \mapsto s^2$ on $\mathbb{R}$. -/
theorem hasFDerivAt_sq_scalar (s : ℝ) :
    HasFDerivAt (fun r : ℝ ↦ r ^ 2) ((2 * s) • ContinuousLinearMap.id ℝ ℝ) s := by
  have h := (hasDerivAt_pow 2 s).hasFDerivAt
  refine h.congr_fderiv ?_
  ext; simp [two_mul]

/-- Exact quadratic expansion of `squaredInitialCond` along $m + \varepsilon \hat{m}$. -/
theorem squaredInitialCond_line_expand {d_x : ℕ}
    (m m_hat : EuclideanSpace ℝ (Fin d_x) → ℝ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin d_x)) :
    squaredInitialCond (fun y ↦ m y + ε * m_hat y) x =
      squaredInitialCond m x + ε * (2 * m x * m_hat x) + ε ^ 2 * (m_hat x) ^ 2 := by
  simp only [squaredInitialCond_apply]; ring

/-- Directional derivative `HasDerivAt` of `squaredInitialCond` at $\varepsilon = 0$ in
direction $\hat{m}$, yielding $2 m(x) \hat{m}(x)$. -/
theorem hasDerivAt_squaredInitialCond_line {d_x : ℕ}
    (m m_hat : EuclideanSpace ℝ (Fin d_x) → ℝ) (x : EuclideanSpace ℝ (Fin d_x)) :
    HasDerivAt (fun ε : ℝ ↦ squaredInitialCond (fun y ↦ m y + ε * m_hat y) x)
      (2 * m x * m_hat x) 0 := by
  have h : HasDerivAt (fun ε : ℝ ↦ m x + ε * m_hat x) (m_hat x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (m_hat x)).const_add (m x)
  have hsq : HasDerivAt (fun ε : ℝ ↦ (m x + ε * m_hat x) ^ 2)
      ((2 : ℝ) * (m x + 0 * m_hat x) ^ (2 - 1) * m_hat x) 0 := h.pow 2
  simpa [squaredInitialCond_apply, mul_comm, mul_left_comm, mul_assoc] using hsq

/-- Pointwise directional derivative of `squaredInitialCond` in direction $\hat{m}$. -/
theorem deriv_squaredInitialCond_line {d_x : ℕ}
    (m m_hat : EuclideanSpace ℝ (Fin d_x) → ℝ) (x : EuclideanSpace ℝ (Fin d_x)) :
    deriv (fun ε : ℝ ↦ squaredInitialCond (fun y ↦ m y + ε * m_hat y) x) 0 =
      2 * m x * m_hat x :=
  (hasDerivAt_squaredInitialCond_line m m_hat x).deriv

/-- Second-order directional derivative of `squaredInitialCond` in directions $\hat{m}$ and
$\tilde{m}$, yielding $2 \tilde{m}(x) \hat{m}(x)$. -/
theorem second_deriv_squaredInitialCond {d_x : ℕ}
    (m m_hat m_tilde : EuclideanSpace ℝ (Fin d_x) → ℝ) (x : EuclideanSpace ℝ (Fin d_x)) :
    deriv (fun ε : ℝ ↦ deriv (fun τ : ℝ ↦
      squaredInitialCond (fun y ↦ m y + ε * m_tilde y + τ * m_hat y) x) 0) 0 =
      2 * m_tilde x * m_hat x := by
  have h1 : (fun ε : ℝ ↦ deriv (fun τ : ℝ ↦
      squaredInitialCond (fun y ↦ m y + ε * m_tilde y + τ * m_hat y) x) 0) =
      fun ε : ℝ ↦ 2 * m x * m_hat x + ε * (2 * m_tilde x * m_hat x) := by
    ext ε; rw [deriv_squaredInitialCond_line]; ring
  rw [h1]
  exact (((hasDerivAt_id (0 : ℝ)).mul_const (2 * m_tilde x * m_hat x)).const_add
    (2 * m x * m_hat x) |>.congr_deriv (by ring)).deriv

/-- Open unit square $(0, 1)^2 \subset \mathbb{R}^2$. -/
private def unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1}

/-- First impenetrable rectangular building block $[0.25, 0.50] \times [0.15, 0.40]$ inside
$(0, 1)^2$. -/
def caseBuildingOne : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc (0.25 : ℝ) 0.50 ∧ x 1 ∈ Icc (0.15 : ℝ) 0.40}
/-- Definitional unfolding of `caseBuildingOne`. -/
theorem caseBuildingOne_def :
    caseBuildingOne = {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ Icc (0.25 : ℝ) 0.50 ∧ x 1 ∈ Icc (0.15 : ℝ) 0.40} := by rfl

/-- Second impenetrable rectangular building block $[0.60, 0.75] \times [0.60, 0.85]$ inside
$(0, 1)^2$. -/
def caseBuildingTwo : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc (0.60 : ℝ) 0.75 ∧ x 1 ∈ Icc (0.60 : ℝ) 0.85}
/-- Definitional unfolding of `caseBuildingTwo`. -/
theorem caseBuildingTwo_def :
    caseBuildingTwo = {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ Icc (0.60 : ℝ) 0.75 ∧ x 1 ∈ Icc (0.60 : ℝ) 0.85} := by rfl

/-- Explicit two-building perforated unit-square domain
$\Omega = (0, 1)^2 \setminus (B_1 \cup B_2) \subset \mathbb{R}^2$. -/
def casePhysicalDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  unitSquareOpen \ (caseBuildingOne ∪ caseBuildingTwo)
/-- Definitional unfolding of `casePhysicalDomain`. -/
theorem casePhysicalDomain_def :
    casePhysicalDomain = {x : EuclideanSpace ℝ (Fin 2) |
      (x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1) ∧
      ¬ (x 0 ∈ Icc (0.25 : ℝ) 0.50 ∧ x 1 ∈ Icc (0.15 : ℝ) 0.40) ∧
      ¬ (x 0 ∈ Icc (0.60 : ℝ) 0.75 ∧ x 1 ∈ Icc (0.60 : ℝ) 0.85)} := by
  ext x
  simp [casePhysicalDomain, unitSquareOpen, caseBuildingOne, caseBuildingTwo, not_or]

/-- The two interior building obstacles are disjoint. -/
theorem disjoint_caseBuildingOne_caseBuildingTwo : Disjoint caseBuildingOne caseBuildingTwo := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  rw [caseBuildingOne_def, mem_ofPred_eq, mem_Icc] at hx1
  rw [caseBuildingTwo_def, mem_ofPred_eq, mem_Icc] at hx2
  linarith [hx1.1.2, hx2.1.1]

/-- The perforated physical domain `casePhysicalDomain` is open in $\mathbb{R}^2$. -/
theorem isOpen_casePhysicalDomain : IsOpen casePhysicalDomain := by
  have hsq : IsOpen unitSquareOpen :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)
  have hb1 : IsClosed caseBuildingOne :=
    (isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)
  have hb2 : IsClosed caseBuildingTwo :=
    (isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)
  exact hsq.sdiff (hb1.union hb2)

/-- The perforated physical domain `casePhysicalDomain` is bounded in $\mathbb{R}^2$. -/
theorem isBounded_casePhysicalDomain : Bornology.IsBounded casePhysicalDomain := by
  refine Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2)) |>.mpr ⟨2, ?_⟩
  intro x hx
  rw [casePhysicalDomain_def, mem_ofPred_eq] at hx
  rw [mem_closedBall_zero_iff]
  have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hx0 : x 0 ^ 2 ≤ 1 := by
      have h0 : |x 0| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1.1.1], hx.1.1.2.le⟩
      have hsq0 : |x 0| ^ 2 ≤ 1 ^ 2 := by nlinarith [abs_nonneg (x 0)]
      simpa [sq_abs] using hsq0
    have hx1 : x 1 ^ 2 ≤ 1 := by
      have h1 : |x 1| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1.2.1], hx.1.2.2.le⟩
      have hsq1 : |x 1| ^ 2 ≤ 1 ^ 2 := by nlinarith [abs_nonneg (x 1)]
      simpa [sq_abs] using hsq1
    simp only [Real.norm_eq_abs, sq_abs]
    linarith
  nlinarith [norm_nonneg x]

/-- The perforated physical domain `casePhysicalDomain` is nonempty (contains $(0.1, 0.1)$). -/
theorem nonempty_casePhysicalDomain : casePhysicalDomain.Nonempty := by
  refine ⟨WithLp.toLp 2 ![0.1, 0.1], ?_⟩
  rw [casePhysicalDomain_def, mem_ofPred_eq]
  norm_num [mem_Ioo, mem_Icc]

/-- Steady-state incompressible Navier–Stokes momentum residual
$-(1 / \mathrm{Re}) \Delta \vec{v}(x) + \nabla q(x) + D\vec{v}(x)(\vec{v}(x))$ on
$\mathbb{R}^{d_x}$. -/
def steadyNavierStokesResidual {d_x : ℕ} (Re : ℝ)
    (v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    (q : EuclideanSpace ℝ (Fin d_x) → ℝ) (x : EuclideanSpace ℝ (Fin d_x)) :
    EuclideanSpace ℝ (Fin d_x) :=
  -(1 / Re) • Δ v x + gradient q x + fderiv ℝ v x (v x)
/-- Definitional unfolding of `steadyNavierStokesResidual`. -/
theorem steadyNavierStokesResidual_def {d_x : ℕ} (Re : ℝ)
    (v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    (q : EuclideanSpace ℝ (Fin d_x) → ℝ) :
    steadyNavierStokesResidual Re v q =
      fun x ↦ -(1 / Re) • Δ v x + gradient q x + fderiv ℝ v x (v x) := by rfl
/-- Pointwise evaluation of `steadyNavierStokesResidual`. -/
@[simp, grind =] theorem steadyNavierStokesResidual_apply {d_x : ℕ} (Re : ℝ)
    (v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    (q : EuclideanSpace ℝ (Fin d_x) → ℝ) (x : EuclideanSpace ℝ (Fin d_x)) :
    steadyNavierStokesResidual Re v q x =
      -(1 / Re) • Δ v x + gradient q x + fderiv ℝ v x (v x) := by rfl

/-- For any differentiable vector field $w$, the $i$-th component of $Dw(x)(v(x))$ equals the
convective inner product $\langle v(x), \nabla w_i(x) \rangle$. -/
theorem fderiv_vector_apply_eq_inner_gradient {d_x : ℕ}
    (v w : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    (x : EuclideanSpace ℝ (Fin d_x)) (hw : DifferentiableAt ℝ w x) (i : Fin d_x) :
    fderiv ℝ w x (v x) i = ⟪v x, gradient (fun y ↦ w y i) x⟫_ℝ := by
  let pi_i : EuclideanSpace ℝ (Fin d_x) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcomp : HasFDerivAt (fun y ↦ w y i) (pi_i.comp (fderiv ℝ w x)) x :=
    pi_i.hasFDerivAt.comp x hw.hasFDerivAt
  rw [real_inner_comm, inner_gradient_left, hcomp.fderiv]; rfl

/-- Classical steady-state Navier–Stokes solution predicate on $\Omega$ with Dirichlet boundary
velocity $g$ on $\partial\Omega$. -/
def IsSteadyNavierStokesSolution {d_x : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d_x))) (Re : ℝ)
    (g v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    (q : EuclideanSpace ℝ (Fin d_x) → ℝ) : Prop :=
  (∀ x ∈ Ω, steadyNavierStokesResidual Re v q x = 0) ∧
    (∀ x ∈ Ω, MeasureTheory.fderivDivergence v x = 0) ∧ (∀ x ∈ frontier Ω, v x = g x)
/-- Definitional unfolding of `IsSteadyNavierStokesSolution`. -/
theorem isSteadyNavierStokesSolution_def {d_x : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d_x)))
    (Re : ℝ) (g v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    (q : EuclideanSpace ℝ (Fin d_x) → ℝ) :
    IsSteadyNavierStokesSolution Ω Re g v q =
      ((∀ x ∈ Ω, steadyNavierStokesResidual Re v q x = 0) ∧
        (∀ x ∈ Ω, MeasureTheory.fderivDivergence v x = 0) ∧
        (∀ x ∈ frontier Ω, v x = g x)) := by rfl
/-- Characterization of `IsSteadyNavierStokesSolution`. -/
@[simp, grind =] theorem isSteadyNavierStokesSolution_iff {d_x : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d_x))} {Re : ℝ}
    {g v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x)}
    {q : EuclideanSpace ℝ (Fin d_x) → ℝ} :
    IsSteadyNavierStokesSolution Ω Re g v q ↔
      (∀ x ∈ Ω, steadyNavierStokesResidual Re v q x = 0) ∧
        (∀ x ∈ Ω, MeasureTheory.fderivDivergence v x = 0) ∧
        (∀ x ∈ frontier Ω, v x = g x) := Iff.rfl

/-- Primary lid-driven Dirichlet boundary velocity $\vec{g}_1$ on $\mathbb{R}^2$: zero on the
horizontal walls $x_2 \in \{0, 1\}$, $+\vec{e}_2$ on the left wall $x_1 = 0$, $-\vec{e}_2$ on
the right wall $x_1 = 1$, and zero on all interior obstacle boundaries. -/
def boundaryVelG1 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if x 1 = 0 ∨ x 1 = 1 then 0
  else if x 0 = 0 then EuclideanSpace.single 1 1
  else if x 0 = 1 then -EuclideanSpace.single 1 1 else 0
/-- Definitional unfolding of `boundaryVelG1`. -/
theorem boundaryVelG1_def (x : EuclideanSpace ℝ (Fin 2)) :
    boundaryVelG1 x = if x 1 = 0 ∨ x 1 = 1 then 0 else if x 0 = 0 then EuclideanSpace.single 1 1
      else if x 0 = 1 then -EuclideanSpace.single 1 1 else 0 := by rfl
/-- Pointwise evaluation of `boundaryVelG1`. -/
@[simp, grind =] theorem boundaryVelG1_apply (x : EuclideanSpace ℝ (Fin 2)) :
    boundaryVelG1 x = if x 1 = 0 ∨ x 1 = 1 then 0 else if x 0 = 0 then EuclideanSpace.single 1 1
      else if x 0 = 1 then -EuclideanSpace.single 1 1 else 0 := by rfl

/-- Reversed lid-driven Dirichlet boundary velocity $\vec{g}_2 = -\vec{g}_1$ on $\mathbb{R}^2$. -/
def boundaryVelG2 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := -boundaryVelG1 x
/-- Definitional unfolding of `boundaryVelG2`. -/
theorem boundaryVelG2_def : boundaryVelG2 = fun x ↦ -boundaryVelG1 x := by rfl
/-- Pointwise negation relation `boundaryVelG2 x = -boundaryVelG1 x`. -/
@[simp, grind =] theorem boundaryVelG2_apply (x : EuclideanSpace ℝ (Fin 2)) :
    boundaryVelG2 x = -boundaryVelG1 x := by rfl

/-- Value of `boundaryVelG1` on the open left wall $x_1 = 0$, $x_2 \notin \{0, 1\}$. -/
theorem boundaryVelG1_left_wall {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x 0 = 0) (hx1_0 : x 1 ≠ 0) (hx1_1 : x 1 ≠ 1) :
    boundaryVelG1 x = EuclideanSpace.single 1 1 := by simp [boundaryVelG1_apply, hx0, hx1_0, hx1_1]

/-- Value of `boundaryVelG1` on the open right wall $x_1 = 1$, $x_2 \notin \{0, 1\}$. -/
theorem boundaryVelG1_right_wall {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x 0 = 1) (hx1_0 : x 1 ≠ 0) (hx1_1 : x 1 ≠ 1) :
    boundaryVelG1 x = -EuclideanSpace.single 1 1 := by
  simp [boundaryVelG1_apply, hx0, hx1_0, hx1_1, one_ne_zero]

/-- Value of `boundaryVelG1` on the bottom ($x_2 = 0$) and top ($x_2 = 1$) walls. -/
theorem boundaryVelG1_horizontal_wall {x : EuclideanSpace ℝ (Fin 2)} (hx1 : x 1 = 0 ∨ x 1 = 1) :
    boundaryVelG1 x = 0 := by simp [boundaryVelG1_apply, hx1]

/-- Value of `boundaryVelG1` on any interior obstacle wall ($x_1 \notin \{0, 1\}$). -/
theorem boundaryVelG1_interior_obstacle {x : EuclideanSpace ℝ (Fin 2)}
    (hx0_0 : x 0 ≠ 0) (hx0_1 : x 0 ≠ 1) : boundaryVelG1 x = 0 := by
  simp [boundaryVelG1_apply, hx0_0, hx0_1]

/-- Predicate classifying boundary point-normal pairs $(x, n)$ of the unit-square physical
domain with interior impenetrable building obstacles. -/
def IsCaseBoundaryWallNormal (x n : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (x 0 = 0 ∧ n = -EuclideanSpace.single 0 1) ∨ (x 0 = 1 ∧ n = EuclideanSpace.single 0 1) ∨
    x 1 = 0 ∨ x 1 = 1 ∨ (x 0 ≠ 0 ∧ x 0 ≠ 1)
/-- Definitional unfolding of `IsCaseBoundaryWallNormal`. -/
theorem isCaseBoundaryWallNormal_def (x n : EuclideanSpace ℝ (Fin 2)) :
    IsCaseBoundaryWallNormal x n =
      ((x 0 = 0 ∧ n = -EuclideanSpace.single 0 1) ∨ (x 0 = 1 ∧ n = EuclideanSpace.single 0 1) ∨
        x 1 = 0 ∨ x 1 = 1 ∨ (x 0 ≠ 0 ∧ x 0 ≠ 1)) := by rfl
/-- Characterization of `IsCaseBoundaryWallNormal`. -/
@[simp, grind =] theorem isCaseBoundaryWallNormal_iff {x n : EuclideanSpace ℝ (Fin 2)} :
    IsCaseBoundaryWallNormal x n ↔
      (x 0 = 0 ∧ n = -EuclideanSpace.single 0 1) ∨ (x 0 = 1 ∧ n = EuclideanSpace.single 0 1) ∨
        x 1 = 0 ∨ x 1 = 1 ∨ (x 0 ≠ 0 ∧ x 0 ≠ 1) := Iff.rfl

/-- On every outer wall of $[0, 1]^2$ and every interior building wall, $\vec{g}_1$ is orthogonal
to the outward wall normal: $\langle \vec{g}_1(x), n \rangle = 0$. -/
theorem inner_boundaryVelG1_wall_normal_eq_zero {x n : EuclideanSpace ℝ (Fin 2)}
    (hw : IsCaseBoundaryWallNormal x n) : ⟪boundaryVelG1 x, n⟫_ℝ = 0 := by
  rcases hw with ⟨hx0, rfl⟩ | ⟨hx0, rfl⟩ | hx1 | hx1 | ⟨hx0_0, hx0_1⟩
  · simp only [boundaryVelG1_apply, hx0, ↓reduceIte]
    split_ifs <;> simp [EuclideanSpace.inner_single_left]
  · simp only [boundaryVelG1_apply, hx0, one_ne_zero, ↓reduceIte]
    split_ifs <;> simp [EuclideanSpace.inner_single_left]
  · rw [boundaryVelG1_horizontal_wall (Or.inl hx1), inner_zero_left]
  · rw [boundaryVelG1_horizontal_wall (Or.inr hx1), inner_zero_left]
  · rw [boundaryVelG1_interior_obstacle hx0_0 hx0_1, inner_zero_left]

/-- On every outer wall of $[0, 1]^2$ and every interior building wall, $\vec{g}_2$ is orthogonal
to the outward wall normal: $\langle \vec{g}_2(x), n \rangle = 0$. -/
theorem inner_boundaryVelG2_wall_normal_eq_zero {x n : EuclideanSpace ℝ (Fin 2)}
    (hw : IsCaseBoundaryWallNormal x n) : ⟪boundaryVelG2 x, n⟫_ℝ = 0 := by
  rw [boundaryVelG2_apply, inner_neg_left, inner_boundaryVelG1_wall_normal_eq_zero hw, neg_zero]

/-- Any steady-state Navier–Stokes velocity field $v$ satisfying $v = \vec{g}_1$ or
$v = \vec{g}_2$ on $\partial\Omega$ satisfies $\langle v(x), n(x) \rangle = 0$ on
$\partial\Omega$ whenever $(x, n(x))$ satisfies `IsCaseBoundaryWallNormal`. -/
theorem steadyNavierStokes_boundary_normal_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {Re : ℝ} {g v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {q : EuclideanSpace ℝ (Fin 2) → ℝ} {n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hsol : IsSteadyNavierStokesSolution Ω Re g v q)
    (hg : g = boundaryVelG1 ∨ g = boundaryVelG2)
    (hwall : ∀ x ∈ frontier Ω, IsCaseBoundaryWallNormal x (n x)) :
    ∀ x ∈ frontier Ω, ⟪v x, n x⟫_ℝ = 0 := by
  intro x hx; rw [hsol.2.2 x hx]
  rcases hg with rfl | rfl
  · exact inner_boundaryVelG1_wall_normal_eq_zero (hwall x hx)
  · exact inner_boundaryVelG2_wall_normal_eq_zero (hwall x hx)

end PhysicalParametersAndInitialField

/-! ### Observation Schedule, Simulation Grid, and Sensor Box Invariance -/

section ObservationScheduleAndSensorPlacement

/-- Four-stage partition of the $K = 19$ observation indices (0-indexed in `Fin 19`). -/
def caseStageSchedule (n : Fin 4) : Finset (Fin 19) :=
  match n with
  | ⟨0, _⟩ => {⟨0, by omega⟩, ⟨1, by omega⟩}
  | ⟨1, _⟩ => {⟨2, by omega⟩, ⟨3, by omega⟩}
  | ⟨2, _⟩ => {⟨4, by omega⟩, ⟨5, by omega⟩}
  | ⟨3, _⟩ => Finset.univ.filter (fun k : Fin 19 ↦ 6 ≤ k.val)
/-- Definitional unfolding of `caseStageSchedule`. -/
theorem caseStageSchedule_def (n : Fin 4) :
    caseStageSchedule n = match n with
      | ⟨0, _⟩ => {⟨0, by omega⟩, ⟨1, by omega⟩}
      | ⟨1, _⟩ => {⟨2, by omega⟩, ⟨3, by omega⟩}
      | ⟨2, _⟩ => {⟨4, by omega⟩, ⟨5, by omega⟩}
      | ⟨3, _⟩ => Finset.univ.filter (fun k : Fin 19 ↦ 6 ≤ k.val) := by rfl

/-- Membership characterization for `caseStageSchedule`. -/
@[simp, grind =] theorem mem_caseStageSchedule_iff {n : Fin 4} {k : Fin 19} :
    k ∈ caseStageSchedule n ↔
      (n.val = 0 ∧ (k.val = 0 ∨ k.val = 1)) ∨ (n.val = 1 ∧ (k.val = 2 ∨ k.val = 3)) ∨
        (n.val = 2 ∧ (k.val = 4 ∨ k.val = 5)) ∨ (n.val = 3 ∧ 6 ≤ k.val) := by
  fin_cases n <;>
    simp only [caseStageSchedule, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, Fin.ext_iff] <;>
    omega

/-- Every experimental stage $n \in \{0, 1, 2, 3\}$ contains at least one observation index. -/
theorem caseStageSchedule_nonempty (n : Fin 4) : (caseStageSchedule n).Nonempty := by
  fin_cases n
  · exact ⟨⟨0, by omega⟩, by simp⟩
  · exact ⟨⟨2, by omega⟩, by simp⟩
  · exact ⟨⟨4, by omega⟩, by simp⟩
  · exact ⟨⟨6, by omega⟩, by simp⟩

/-- Distinct experimental stages have disjoint observation-time index sets. -/
theorem pairwiseDisjoint_caseStageSchedule :
    (Set.univ : Set (Fin 4)).PairwiseDisjoint caseStageSchedule := by
  intro m _ n _ hmn
  change Disjoint (caseStageSchedule m) (caseStageSchedule n)
  rw [Finset.disjoint_left]; intro k hkm hkn
  rw [mem_caseStageSchedule_iff] at hkm hkn; apply hmn; ext; omega

/-- The union of the four stage schedules covers all $19$ observation indices. -/
theorem biUnion_caseStageSchedule :
    Finset.univ.biUnion caseStageSchedule = (Finset.univ : Finset (Fin 19)) := by
  ext k; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  by_cases h0 : k.val < 2
  · exact ⟨0, by rw [mem_caseStageSchedule_iff]; simp only [Fin.val_zero, true_and]; omega⟩
  · by_cases h1 : k.val < 4
    · refine ⟨1, ?_⟩
      rw [mem_caseStageSchedule_iff]; right; left; exact ⟨rfl, by omega⟩
    · by_cases h2 : k.val < 6
      · refine ⟨2, ?_⟩
        rw [mem_caseStageSchedule_iff]; right; right; left; exact ⟨rfl, by omega⟩
      · refine ⟨3, ?_⟩
        rw [mem_caseStageSchedule_iff]; right; right; right; exact ⟨rfl, by omega⟩

/-- The cardinalities of the four stage observation sets sum to $K = 19$. -/
theorem sum_card_caseStageSchedule : ∑ n : Fin 4, (caseStageSchedule n).card = 19 := by
  have hdisj : (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint
      caseStageSchedule := by simpa using pairwiseDisjoint_caseStageSchedule
  rw [← Finset.card_biUnion hdisj, biUnion_caseStageSchedule]; simp

/-- Observation time grid $t_k = 0.4 + 0.2 k$ for $k \in \{0, \dots, 18\}$. -/
def caseObsTime (k : Fin 19) : ℝ := 0.4 + 0.2 * (k.val : ℝ)
/-- Definitional formula for `caseObsTime`. -/
theorem caseObsTime_def (k : Fin 19) : caseObsTime k = 0.4 + 0.2 * (k.val : ℝ) := by rfl
/-- Pointwise evaluation of `caseObsTime`. -/
@[simp, grind =] theorem caseObsTime_apply (k : Fin 19) :
    caseObsTime k = 0.4 + 0.2 * (k.val : ℝ) := by rfl

/-- Simulation time grid $t'_{k'} = 0.1 k'$ for $k' \in \{0, \dots, 40\}$ spanning $[0, 4.0]$. -/
def caseSimTime (k' : Fin 41) : ℝ := 0.1 * (k'.val : ℝ)
/-- Definitional formula for `caseSimTime`. -/
theorem caseSimTime_def (k' : Fin 41) : caseSimTime k' = 0.1 * (k'.val : ℝ) := by rfl
/-- Pointwise evaluation of `caseSimTime`. -/
@[simp, grind =] theorem caseSimTime_apply (k' : Fin 41) :
    caseSimTime k' = 0.1 * (k'.val : ℝ) := by rfl

/-- Initial observation time $0.4$ and terminal observation time $4.0 = T$. -/
theorem caseObsTime_endpoints :
    caseObsTime ⟨0, by omega⟩ = 0.4 ∧ caseObsTime ⟨18, by omega⟩ = caseTerminalTime := by
  norm_num [caseObsTime_apply, caseTerminalTime_def]

/-- Stage-boundary observation start times $0.4, 0.8, 1.2, 1.6$ for the four experiments. -/
theorem caseObsTime_stage_starts :
    caseObsTime ⟨0, by omega⟩ = 0.4 ∧ caseObsTime ⟨2, by omega⟩ = 0.8 ∧
      caseObsTime ⟨4, by omega⟩ = 1.2 ∧ caseObsTime ⟨6, by omega⟩ = 1.6 := by
  norm_num [caseObsTime_apply]

/-- Strict monotonicity of the observation time grid `caseObsTime`. -/
theorem strictMono_caseObsTime : StrictMono caseObsTime := fun j k hjk ↦ by
  rw [caseObsTime_apply, caseObsTime_apply]
  linarith [show (j.val : ℝ) < (k.val : ℝ) from Nat.cast_lt.mpr hjk]

/-- Every observation time lies in $(0, T]$. -/
theorem caseObsTime_mem_Ioc (k : Fin 19) : caseObsTime k ∈ Ioc 0 caseTerminalTime := by
  rw [mem_Ioc, caseObsTime_apply, caseTerminalTime_def]
  have hk : (k.val : ℝ) ≤ 18 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
  constructor <;> linarith

/-- Initial simulation time $0.0$ and terminal simulation time $4.0 = T$. -/
theorem caseSimTime_endpoints :
    caseSimTime ⟨0, by omega⟩ = 0 ∧ caseSimTime ⟨40, by omega⟩ = caseTerminalTime := by
  norm_num [caseSimTime_apply, caseTerminalTime_def]

/-- Strict monotonicity of the simulation time grid `caseSimTime`. -/
theorem strictMono_caseSimTime : StrictMono caseSimTime := fun j k hjk ↦ by
  rw [caseSimTime_apply, caseSimTime_apply]
  linarith [show (j.val : ℝ) < (k.val : ℝ) from Nat.cast_lt.mpr hjk]

/-- Exact embedding of the $19$ observation times into the $41$-point simulation time grid:
$t_k = t'_{2k + 4}$. -/
theorem caseObsTime_eq_caseSimTime (k : Fin 19) :
    caseObsTime k = caseSimTime ⟨2 * k.val + 4, by omega⟩ := by
  rw [caseObsTime_apply, caseSimTime_apply]; push_cast; ring

/-- Diagonal observation noise variance $\sigma^2 = (0.01 y_{\max})^2$. -/
def caseNoiseVar (y_max : ℝ) : ℝ := (0.01 * y_max) ^ 2
/-- Definitional formula for `caseNoiseVar`. -/
theorem caseNoiseVar_def (y_max : ℝ) : caseNoiseVar y_max = (0.01 * y_max) ^ 2 := by rfl
/-- Pointwise evaluation of `caseNoiseVar`. -/
@[simp, grind =] theorem caseNoiseVar_apply (y_max : ℝ) :
    caseNoiseVar y_max = (0.01 * y_max) ^ 2 := by rfl
/-- Positivity of `caseNoiseVar y_max` whenever $y_{\max} > 0$. -/
theorem caseNoiseVar_pos {y_max : ℝ} (hy : 0 < y_max) : 0 < caseNoiseVar y_max := by
  rw [caseNoiseVar_apply]; positivity

/-- Linear pointwise multi-sensor observation operator evaluating a spatial field at sensor
positions $\mathrm{pos} : \mathrm{Fin}\,S \to \mathbb{R}^{d_x}$. -/
def pointwiseSensorObs {d_x S : ℕ} (pos : Fin S → EuclideanSpace ℝ (Fin d_x)) :
    (EuclideanSpace ℝ (Fin d_x) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin S) where
  toFun w := WithLp.toLp 2 (fun s ↦ w (pos s))
  map_add' _ _ := by ext s; simp
  map_smul' _ _ := by ext s; simp
/-- Definitional evaluation of `pointwiseSensorObs`. -/
theorem pointwiseSensorObs_def {d_x S : ℕ} (pos : Fin S → EuclideanSpace ℝ (Fin d_x))
    (w : EuclideanSpace ℝ (Fin d_x) → ℝ) :
    pointwiseSensorObs pos w = WithLp.toLp 2 (fun s ↦ w (pos s)) := by rfl
/-- Coordinate evaluation of `pointwiseSensorObs`. -/
@[simp, grind =] theorem pointwiseSensorObs_apply {d_x S : ℕ}
    (pos : Fin S → EuclideanSpace ℝ (Fin d_x)) (w : EuclideanSpace ℝ (Fin d_x) → ℝ) (s : Fin S) :
    pointwiseSensorObs pos w s = w (pos s) := by rfl

/-- Single-stage sensor displacement update in $\mathbb{R}^2$ for $S$ sensors under design
vector $d \in \mathbb{R}^{2S}$. -/
def sensorStep {S : ℕ} (p : Fin S → Fin 2 → ℝ) (d : Fin (2 * S) → ℝ) : Fin S → Fin 2 → ℝ :=
  fun s coord ↦ match coord with
    | ⟨0, _⟩ => p s 0 + d ⟨2 * s.val, by omega⟩
    | ⟨1, _⟩ => p s 1 + d ⟨2 * s.val + 1, by omega⟩
/-- Definitional unfolding of `sensorStep`. -/
theorem sensorStep_def {S : ℕ} (p : Fin S → Fin 2 → ℝ) (d : Fin (2 * S) → ℝ) :
    sensorStep p d = fun s coord ↦ match coord with
      | ⟨0, _⟩ => p s 0 + d ⟨2 * s.val, by omega⟩
      | ⟨1, _⟩ => p s 1 + d ⟨2 * s.val + 1, by omega⟩ := by rfl
/-- Horizontal coordinate update `sensorStep p d s 0`. -/
@[simp, grind =] theorem sensorStep_zero {S : ℕ} (p : Fin S → Fin 2 → ℝ)
    (d : Fin (2 * S) → ℝ) (s : Fin S) :
    sensorStep p d s 0 = p s 0 + d ⟨2 * s.val, by omega⟩ := by rfl
/-- Vertical coordinate update `sensorStep p d s 1`. -/
@[simp, grind =] theorem sensorStep_one {S : ℕ} (p : Fin S → Fin 2 → ℝ)
    (d : Fin (2 * S) → ℝ) (s : Fin S) :
    sensorStep p d s 1 = p s 1 + d ⟨2 * s.val + 1, by omega⟩ := by rfl

/-- Multi-stage sensor trajectory across $N$ sequential experiments, indexed by stage
$k \in \{0, \dots, N\}$. -/
def sensorTrajectory {S N : ℕ} (p₀ : Fin S → Fin 2 → ℝ)
    (d : Fin N → Fin (2 * S) → ℝ) : Fin (N + 1) → Fin S → Fin 2 → ℝ :=
  Fin.induction p₀ (fun m prev ↦ sensorStep prev (d m))
/-- Definitional unfolding of `sensorTrajectory`. -/
theorem sensorTrajectory_def {S N : ℕ} (p₀ : Fin S → Fin 2 → ℝ)
    (d : Fin N → Fin (2 * S) → ℝ) :
    sensorTrajectory p₀ d = Fin.induction p₀ (fun m prev ↦ sensorStep prev (d m)) := by rfl
/-- Initial sensor configuration at stage $0$. -/
@[simp, grind =] theorem sensorTrajectory_zero {S N : ℕ} (p₀ : Fin S → Fin 2 → ℝ)
    (d : Fin N → Fin (2 * S) → ℝ) : sensorTrajectory p₀ d 0 = p₀ :=
  Fin.induction_zero (motive := fun _ ↦ Fin S → Fin 2 → ℝ) p₀ (fun m prev ↦ sensorStep prev (d m))
/-- Recursive transition of `sensorTrajectory` from `m.castSucc` to `m.succ`. -/
@[simp, grind =] theorem sensorTrajectory_succ {S N : ℕ} (p₀ : Fin S → Fin 2 → ℝ)
    (d : Fin N → Fin (2 * S) → ℝ) (m : Fin N) :
    sensorTrajectory p₀ d m.succ = sensorStep (sensorTrajectory p₀ d m.castSucc) (d m) :=
  Fin.induction_succ (motive := fun _ ↦ Fin S → Fin 2 → ℝ) p₀ (fun m prev ↦ sensorStep prev (d m)) m

private lemma filter_lt_succ_eq_insert {N : ℕ} (m : Fin N) :
    Finset.univ.filter (fun n : Fin N ↦ n.val < m.succ.val) =
      insert m (Finset.univ.filter (fun n : Fin N ↦ n.val < m.castSucc.val)) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
  omega

private lemma card_filter_lt_le {N : ℕ} (k : Fin (N + 1)) :
    (Finset.univ.filter (fun n : Fin N ↦ n.val < k.val)).card ≤ N :=
  (Finset.card_le_univ _).trans (by simp)

/-- Closed-form cumulative horizontal coordinate at stage $k$. -/
theorem sensorTrajectory_coord_zero {S N : ℕ} (p₀ : Fin S → Fin 2 → ℝ)
    (d : Fin N → Fin (2 * S) → ℝ) (k : Fin (N + 1)) (s : Fin S) :
    sensorTrajectory p₀ d k s 0 =
      p₀ s 0 + ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < k.val),
        d n ⟨2 * s.val, by omega⟩ := by
  induction k using Fin.induction with
  | zero => simp
  | succ m ih =>
    have hnotmem : m ∉ Finset.univ.filter (fun n : Fin N ↦ n.val < m.castSucc.val) := by
      simp [Fin.val_castSucc]
    rw [sensorTrajectory_succ, sensorStep_zero, ih, filter_lt_succ_eq_insert,
      Finset.sum_insert hnotmem]; ring

/-- Closed-form cumulative vertical coordinate at stage $k$. -/
theorem sensorTrajectory_coord_one {S N : ℕ} (p₀ : Fin S → Fin 2 → ℝ)
    (d : Fin N → Fin (2 * S) → ℝ) (k : Fin (N + 1)) (s : Fin S) :
    sensorTrajectory p₀ d k s 1 =
      p₀ s 1 + ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < k.val),
        d n ⟨2 * s.val + 1, by omega⟩ := by
  induction k using Fin.induction with
  | zero => simp
  | succ m ih =>
    have hnotmem : m ∉ Finset.univ.filter (fun n : Fin N ↦ n.val < m.castSucc.val) := by
      simp [Fin.val_castSucc]
    rw [sensorTrajectory_succ, sensorStep_one, ih, filter_lt_succ_eq_insert,
      Finset.sum_insert hnotmem]; ring

/-- Nearest-boundary horizontal clearance $\min(p_0(s)_1 - a_1(s),\, b_1(s) - p_0(s)_1)$. -/
def sensorClearanceX {S : ℕ} (a₁ b₁ : Fin S → ℝ) (p₀ : Fin S → Fin 2 → ℝ) (s : Fin S) : ℝ :=
  min (p₀ s 0 - a₁ s) (b₁ s - p₀ s 0)
/-- Definitional formula for `sensorClearanceX`. -/
theorem sensorClearanceX_def {S : ℕ} (a₁ b₁ : Fin S → ℝ) (p₀ : Fin S → Fin 2 → ℝ) (s : Fin S) :
    sensorClearanceX a₁ b₁ p₀ s = min (p₀ s 0 - a₁ s) (b₁ s - p₀ s 0) := by rfl
/-- Pointwise evaluation of `sensorClearanceX`. -/
@[simp, grind =] theorem sensorClearanceX_apply {S : ℕ} (a₁ b₁ : Fin S → ℝ)
    (p₀ : Fin S → Fin 2 → ℝ) (s : Fin S) :
    sensorClearanceX a₁ b₁ p₀ s = min (p₀ s 0 - a₁ s) (b₁ s - p₀ s 0) := by rfl

/-- Nearest-boundary vertical clearance $\min(p_0(s)_2 - a_2(s),\, b_2(s) - p_0(s)_2)$. -/
def sensorClearanceY {S : ℕ} (a₂ b₂ : Fin S → ℝ) (p₀ : Fin S → Fin 2 → ℝ) (s : Fin S) : ℝ :=
  min (p₀ s 1 - a₂ s) (b₂ s - p₀ s 1)
/-- Definitional formula for `sensorClearanceY`. -/
theorem sensorClearanceY_def {S : ℕ} (a₂ b₂ : Fin S → ℝ) (p₀ : Fin S → Fin 2 → ℝ) (s : Fin S) :
    sensorClearanceY a₂ b₂ p₀ s = min (p₀ s 1 - a₂ s) (b₂ s - p₀ s 1) := by rfl
/-- Pointwise evaluation of `sensorClearanceY`. -/
@[simp, grind =] theorem sensorClearanceY_apply {S : ℕ} (a₂ b₂ : Fin S → ℝ)
    (p₀ : Fin S → Fin 2 → ℝ) (s : Fin S) :
    sensorClearanceY a₂ b₂ p₀ s = min (p₀ s 1 - a₂ s) (b₂ s - p₀ s 1) := by rfl

/-- All-stage rectangular domain invariance: if sensor $s$ starts in
$[a_1(s), b_1(s)] \times [a_2(s), b_2(s)]$ and each stage-$n$ displacement entry is bounded in
magnitude by the nearest-boundary clearance divided by $N$ ($N \ge 1$), then at every stage
$0 \le k \le N$ the updated sensor location remains inside
$[a_1(s), b_1(s)] \times [a_2(s), b_2(s)]$. -/
theorem sensorTrajectory_mem_box {S N : ℕ} (hN : 1 ≤ N)
    (a₁ b₁ a₂ b₂ : Fin S → ℝ) (p₀ : Fin S → Fin 2 → ℝ)
    (d : Fin N → Fin (2 * S) → ℝ) (s : Fin S)
    (hp₀_x : p₀ s 0 ∈ Icc (a₁ s) (b₁ s)) (hp₀_y : p₀ s 1 ∈ Icc (a₂ s) (b₂ s))
    (hd_x : ∀ n : Fin N, |d n ⟨2 * s.val, by omega⟩| ≤ sensorClearanceX a₁ b₁ p₀ s / (N : ℝ))
    (hd_y : ∀ n : Fin N, |d n ⟨2 * s.val + 1, by omega⟩| ≤ sensorClearanceY a₂ b₂ p₀ s / (N : ℝ))
    (k : Fin (N + 1)) :
    sensorTrajectory p₀ d k s 0 ∈ Icc (a₁ s) (b₁ s) ∧
      sensorTrajectory p₀ d k s 1 ∈ Icc (a₂ s) (b₂ s) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let Fk := Finset.univ.filter (fun n : Fin N ↦ n.val < k.val)
  have hcard : (Fk.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast card_filter_lt_le k
  constructor
  · have hΔx_nn : 0 ≤ sensorClearanceX a₁ b₁ p₀ s :=
      le_min (sub_nonneg.mpr hp₀_x.1) (sub_nonneg.mpr hp₀_x.2)
    have hsum_x : |∑ n ∈ Fk, d n ⟨2 * s.val, by omega⟩| ≤ sensorClearanceX a₁ b₁ p₀ s :=
      calc |∑ n ∈ Fk, d n ⟨2 * s.val, by omega⟩|
          ≤ ∑ n ∈ Fk, |d n ⟨2 * s.val, by omega⟩| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Fk, (sensorClearanceX a₁ b₁ p₀ s / (N : ℝ)) :=
            Finset.sum_le_sum fun n _ ↦ hd_x n
        _ = (Fk.card : ℝ) * (sensorClearanceX a₁ b₁ p₀ s / (N : ℝ)) := by simp
        _ ≤ (N : ℝ) * (sensorClearanceX a₁ b₁ p₀ s / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard (div_nonneg hΔx_nn hN_pos.le)
        _ = sensorClearanceX a₁ b₁ p₀ s := mul_div_cancel₀ _ hN_pos.ne'
    rw [sensorTrajectory_coord_zero, mem_Icc]; rw [sensorClearanceX_apply, abs_le] at hsum_x
    constructor <;> linarith [hsum_x.1, hsum_x.2,
      min_le_left (p₀ s 0 - a₁ s) (b₁ s - p₀ s 0), min_le_right (p₀ s 0 - a₁ s) (b₁ s - p₀ s 0)]
  · have hΔy_nn : 0 ≤ sensorClearanceY a₂ b₂ p₀ s :=
      le_min (sub_nonneg.mpr hp₀_y.1) (sub_nonneg.mpr hp₀_y.2)
    have hsum_y : |∑ n ∈ Fk, d n ⟨2 * s.val + 1, by omega⟩| ≤ sensorClearanceY a₂ b₂ p₀ s :=
      calc |∑ n ∈ Fk, d n ⟨2 * s.val + 1, by omega⟩|
          ≤ ∑ n ∈ Fk, |d n ⟨2 * s.val + 1, by omega⟩| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Fk, (sensorClearanceY a₂ b₂ p₀ s / (N : ℝ)) :=
            Finset.sum_le_sum fun n _ ↦ hd_y n
        _ = (Fk.card : ℝ) * (sensorClearanceY a₂ b₂ p₀ s / (N : ℝ)) := by simp
        _ ≤ (N : ℝ) * (sensorClearanceY a₂ b₂ p₀ s / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard (div_nonneg hΔy_nn hN_pos.le)
        _ = sensorClearanceY a₂ b₂ p₀ s := mul_div_cancel₀ _ hN_pos.ne'
    rw [sensorTrajectory_coord_one, mem_Icc]; rw [sensorClearanceY_apply, abs_le] at hsum_y
    constructor <;> linarith [hsum_y.1, hsum_y.2,
      min_le_left (p₀ s 1 - a₂ s) (b₂ s - p₀ s 1), min_le_right (p₀ s 1 - a₂ s) (b₂ s - p₀ s 1)]

/-- Concrete verification for the case-study sensor initialized at $(0.800, 0.375)$ inside a
permissible box $[0.600, 1.000] \times [0.150, 0.600]$ with nearest-boundary distances $0.200$
and $0.225$ over $N = 4$ stages (per-stage step limits $0.050$ and $0.05625$). -/
theorem benchmarkSensor_trajectory_mem_box
    (p₀ : Fin 3 → Fin 2 → ℝ) (d : Fin 4 → Fin 6 → ℝ) (s : Fin 3)
    (hp₀_0 : p₀ s 0 = 0.800) (hp₀_1 : p₀ s 1 = 0.375)
    (hd_x : ∀ n : Fin 4, |d n ⟨2 * s.val, by omega⟩| ≤ 0.050)
    (hd_y : ∀ n : Fin 4, |d n ⟨2 * s.val + 1, by omega⟩| ≤ 0.05625) (k : Fin 5) :
    sensorTrajectory p₀ d k s 0 ∈ Icc 0.600 1.000 ∧
      sensorTrajectory p₀ d k s 1 ∈ Icc 0.150 0.600 := by
  let a₁ : Fin 3 → ℝ := fun _ ↦ 0.600
  let b₁ : Fin 3 → ℝ := fun _ ↦ 1.000
  let a₂ : Fin 3 → ℝ := fun _ ↦ 0.150
  let b₂ : Fin 3 → ℝ := fun _ ↦ 0.600
  have hcx : sensorClearanceX a₁ b₁ p₀ s / (4 : ℝ) = 0.050 := by
    simp only [sensorClearanceX_apply, a₁, b₁, hp₀_0]; norm_num
  have hcy : sensorClearanceY a₂ b₂ p₀ s / (4 : ℝ) = 0.05625 := by
    simp only [sensorClearanceY_apply, a₂, b₂, hp₀_1]; norm_num
  exact sensorTrajectory_mem_box (S := 3) (N := 4) (by omega) a₁ b₁ a₂ b₂ p₀ d s
    (by simp [a₁, b₁, hp₀_0]; norm_num) (by simp [a₂, b₂, hp₀_1]; norm_num)
    (fun n ↦ hcx.symm ▸ hd_x n) (fun n ↦ hcy.symm ▸ hd_y n) k

end ObservationScheduleAndSensorPlacement

/-! ### Elliptic Matérn Operator, Green's Identities, and Robin Symmetry -/

section EllipticMaternAndGaussGreen

lemma integrableOn_of_continuous_of_isBounded {d_x : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d_x))} (hΩ : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin d_x) → ℝ} (hg : Continuous g) :
    IntegrableOn g Ω volume :=
  (hg.continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure

lemma setIntegral_add_of_cont {d_x : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d_x))}
    (hΩ : Bornology.IsBounded Ω) {f g : EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in Ω, (f x + g x)) = (∫ x in Ω, f x) + ∫ x in Ω, g x :=
  integral_add (integrableOn_of_continuous_of_isBounded hΩ hf)
    (integrableOn_of_continuous_of_isBounded hΩ hg)

lemma setIntegral_sub_of_cont {d_x : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d_x))}
    (hΩ : Bornology.IsBounded Ω) {f g : EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in Ω, (f x - g x)) = (∫ x in Ω, f x) - ∫ x in Ω, g x :=
  integral_sub (integrableOn_of_continuous_of_isBounded hΩ hf)
    (integrableOn_of_continuous_of_isBounded hΩ hg)

lemma hasDerivAt_quad_zero (c₀ c₁ c₂ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ c₀ + ε * c₁ + ε ^ 2 * c₂) c₁ 0 := by
  have h1 : HasDerivAt (fun ε : ℝ ↦ c₀ + ε * c₁) c₁ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c₁).const_add c₀
  have h2 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * c₂) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const c₂
  simpa using h1.fun_add h2

lemma gradient_const_eq_zero {d_x : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d_x)) :
    gradient (fun _ : EuclideanSpace ℝ (Fin d_x) ↦ c) x = 0 := by
  ext i
  rw [TauCeti.PDE.gradient_apply_eq_fderiv]
  change (fderiv ℝ (Function.const (EuclideanSpace ℝ (Fin d_x)) c) x)
    (EuclideanSpace.single i 1) = 0
  simp

private lemma gradient_add_of_diff {d_x : ℕ} {u v : EuclideanSpace ℝ (Fin d_x) → ℝ}
    {x : EuclideanSpace ℝ (Fin d_x)} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    gradient (fun y ↦ u y + v y) x = gradient u x + gradient v x := by
  ext i
  have hsum := (hu.hasFDerivAt.fun_add hv.hasFDerivAt).fderiv
  rw [PiLp.add_apply, TauCeti.PDE.gradient_apply_eq_fderiv,
    TauCeti.PDE.gradient_apply_eq_fderiv, TauCeti.PDE.gradient_apply_eq_fderiv, hsum]
  simp

private lemma gradient_const_mul_of_diff {d_x : ℕ} (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d_x) → ℝ} {x : EuclideanSpace ℝ (Fin d_x)}
    (hu : DifferentiableAt ℝ u x) :
    gradient (fun y ↦ c * u y) x = c • gradient u x := by
  ext i
  have hsm := (hu.hasFDerivAt.const_mul c).fderiv
  rw [PiLp.smul_apply, smul_eq_mul, TauCeti.PDE.gradient_apply_eq_fderiv,
    TauCeti.PDE.gradient_apply_eq_fderiv, hsm]
  simp

private lemma gradient_mul_of_diff {d_x : ℕ} {u v : EuclideanSpace ℝ (Fin d_x) → ℝ}
    {x : EuclideanSpace ℝ (Fin d_x)} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    gradient (fun y ↦ u y * v y) x = v x • gradient u x + u x • gradient v x := by
  ext i
  have hmul := (hu.hasFDerivAt.fun_mul hv.hasFDerivAt).fderiv
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    TauCeti.PDE.gradient_apply_eq_fderiv, TauCeti.PDE.gradient_apply_eq_fderiv,
    TauCeti.PDE.gradient_apply_eq_fderiv, hmul]
  simp; ring

private lemma fderivDivergence_add_of_contDiff {d_x : ℕ}
    {F G : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x)}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (x : EuclideanSpace ℝ (Fin d_x)) :
    MeasureTheory.fderivDivergence (fun y ↦ F y + G y) x =
      MeasureTheory.fderivDivergence F x + MeasureTheory.fderivDivergence G x := by
  rw [MeasureTheory.fderivDivergence_apply, MeasureTheory.fderivDivergence_apply,
    MeasureTheory.fderivDivergence_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let qj : EuclideanSpace ℝ (Fin d_x) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hFj : DifferentiableAt ℝ (fun y ↦ F y j) x :=
    (qj.contDiff.comp hF).differentiable one_ne_zero x
  have hGj : DifferentiableAt ℝ (fun y ↦ G y j) x :=
    (qj.contDiff.comp hG).differentiable one_ne_zero x
  have hsum := (hFj.hasFDerivAt.fun_add hGj.hasFDerivAt).fderiv
  have hfn : (fun y ↦ (F y + G y) j) = fun y ↦ F y j + G y j := rfl
  rw [hfn, hsum]; simp

private lemma laplacian_add_of_contDiff {d_x : ℕ}
    {u v : EuclideanSpace ℝ (Fin d_x) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (x : EuclideanSpace ℝ (Fin d_x)) :
    Δ (fun y ↦ u y + v y) x = Δ u x + Δ v x := by
  have huv : ContDiff ℝ 2 (fun y ↦ u y + v y) := hu.add hv
  rw [← TauCeti.PDE.fderivDivergence_gradient_eq_laplacian huv,
    ← TauCeti.PDE.fderivDivergence_gradient_eq_laplacian hu,
    ← TauCeti.PDE.fderivDivergence_gradient_eq_laplacian hv]
  have hgrad : gradient (fun y ↦ u y + v y) = fun y ↦ gradient u y + gradient v y := by
    ext y i
    exact congrArg (fun w ↦ w i)
      (gradient_add_of_diff (hu.differentiable (by norm_num) y)
        (hv.differentiable (by norm_num) y))
  rw [hgrad]
  exact fderivDivergence_add_of_contDiff (TauCeti.PDE.contDiff_gradient hu)
    (TauCeti.PDE.contDiff_gradient hv) x

private lemma laplacian_const_mul_of_contDiff {d_x : ℕ} (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d_x) → ℝ} (hu : ContDiff ℝ 2 u)
    (x : EuclideanSpace ℝ (Fin d_x)) :
    Δ (fun y ↦ c * u y) x = c * Δ u x := by
  have hcu : ContDiff ℝ 2 (fun y ↦ c * u y) := contDiff_const.mul hu
  rw [← TauCeti.PDE.fderivDivergence_gradient_eq_laplacian hcu,
    ← TauCeti.PDE.fderivDivergence_gradient_eq_laplacian hu]
  have hgrad : gradient (fun y ↦ c * u y) = fun y ↦ c • gradient u y := by
    ext y i
    exact congrArg (fun w ↦ w i)
      (gradient_const_mul_of_diff c (hu.differentiable (by norm_num) y))
  rw [hgrad, TauCeti.PDE.fderivDivergence_smul_eq contDiff_const
    (TauCeti.PDE.contDiff_gradient hu) x, gradient_const_eq_zero, inner_zero_left, zero_add]

private lemma laplacian_sub_of_contDiff {d_x : ℕ}
    {u v : EuclideanSpace ℝ (Fin d_x) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (x : EuclideanSpace ℝ (Fin d_x)) :
    Δ (fun y ↦ u y - v y) x = Δ u x - Δ v x := by
  have hsub : (fun y ↦ u y - v y) = fun y ↦ u y + (-1 : ℝ) * v y := by ext y; ring
  rw [hsub, laplacian_add_of_contDiff hu (contDiff_const.mul hv),
    laplacian_const_mul_of_contDiff (-1) hv]
  ring

/-- Elliptic Matérn differential operator $\mathcal{A} m(x) = -\gamma \Delta m(x) + \delta m(x)$
governing the Gaussian prior precision $\mathcal{C}_{\mathrm{prior}}^{-1} = \mathcal{A}^2$. -/
def ellipticMaternOp {d_x : ℕ} (γ δ : ℝ) (m : EuclideanSpace ℝ (Fin d_x) → ℝ)
    (x : EuclideanSpace ℝ (Fin d_x)) : ℝ :=
  -γ * Δ m x + δ * m x
/-- Definitional unfolding of `ellipticMaternOp`. -/
theorem ellipticMaternOp_def {d_x : ℕ} (γ δ : ℝ) (m : EuclideanSpace ℝ (Fin d_x) → ℝ) :
    ellipticMaternOp γ δ m = fun x ↦ -γ * Δ m x + δ * m x := by rfl
/-- Pointwise evaluation of `ellipticMaternOp`. -/
@[simp, grind =] theorem ellipticMaternOp_apply {d_x : ℕ} (γ δ : ℝ)
    (m : EuclideanSpace ℝ (Fin d_x) → ℝ) (x : EuclideanSpace ℝ (Fin d_x)) :
    ellipticMaternOp γ δ m x = -γ * Δ m x + δ * m x := by rfl

/-- Regularity of `ellipticMaternOp`: if $m \in C^n(\mathbb{R}^{d_x})$ with $k + 2 \le n$, then
$\mathcal{A} m \in C^k(\mathbb{R}^{d_x})$. -/
theorem contDiff_ellipticMaternOp {d_x : ℕ} {k n : WithTop ℕ∞} (γ δ : ℝ)
    {m : EuclideanSpace ℝ (Fin d_x) → ℝ} (hm : ContDiff ℝ n m) (hkn : k + 2 ≤ n) :
    ContDiff ℝ k (ellipticMaternOp γ δ m) := by
  rw [ellipticMaternOp_def]
  have hle : k ≤ n := le_trans (le_self_add) hkn
  exact (contDiff_const.mul (hm.laplacian hkn)).add (contDiff_const.mul (hm.of_le hle))

/-- Continuity of `ellipticMaternOp γ δ m` for $m \in C^2(\mathbb{R}^{d_x})$. -/
theorem continuous_ellipticMaternOp {d_x : ℕ} (γ δ : ℝ)
    {m : EuclideanSpace ℝ (Fin d_x) → ℝ} (hm : ContDiff ℝ 2 m) :
    Continuous (ellipticMaternOp γ δ m) :=
  (contDiff_ellipticMaternOp (k := 0) γ δ hm (by norm_num)).continuous

/-- Additivity of `ellipticMaternOp` on $C^2$ fields. -/
theorem ellipticMaternOp_add {d_x : ℕ} (γ δ : ℝ)
    {u v : EuclideanSpace ℝ (Fin d_x) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (x : EuclideanSpace ℝ (Fin d_x)) :
    ellipticMaternOp γ δ (fun y ↦ u y + v y) x =
      ellipticMaternOp γ δ u x + ellipticMaternOp γ δ v x := by
  simp only [ellipticMaternOp_apply, laplacian_add_of_contDiff hu hv]; ring

/-- Subtraction linearity of `ellipticMaternOp` on $C^2$ fields. -/
theorem ellipticMaternOp_sub {d_x : ℕ} (γ δ : ℝ)
    {u v : EuclideanSpace ℝ (Fin d_x) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (x : EuclideanSpace ℝ (Fin d_x)) :
    ellipticMaternOp γ δ (fun y ↦ u y - v y) x =
      ellipticMaternOp γ δ u x - ellipticMaternOp γ δ v x := by
  simp only [ellipticMaternOp_apply, laplacian_sub_of_contDiff hu hv]; ring

/-- Scalar-multiplication linearity of `ellipticMaternOp` on $C^2$ fields. -/
theorem ellipticMaternOp_const_mul {d_x : ℕ} (γ δ c : ℝ)
    {u : EuclideanSpace ℝ (Fin d_x) → ℝ} (hu : ContDiff ℝ 2 u)
    (x : EuclideanSpace ℝ (Fin d_x)) :
    ellipticMaternOp γ δ (fun y ↦ c * u y) x = c * ellipticMaternOp γ δ u x := by
  simp only [ellipticMaternOp_apply, laplacian_const_mul_of_contDiff c hu]; ring

/-- Green's first identity on any bounded `IsGaussGreenBoundaryDomain`: for $u \in C^2$ and
$p \in C^1$, $\int_\Omega p\,\Delta u = \int_{\partial\Omega} p \langle \nabla u, n \rangle -
\int_\Omega \langle \nabla u, \nabla p \rangle$. -/
theorem greens_first_identity {d_x : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d_x))}
    {D : MeasureTheory.GaussGreenBundle d_x}
    (hΩ : Bornology.IsBounded Ω) (hGG : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    {u p : EuclideanSpace ℝ (Fin d_x) → ℝ} (hu : ContDiff ℝ 2 u) (hp : ContDiff ℝ 1 p) :
    (∫ x in Ω, p x * Δ u x) =
      (∫ x in frontier Ω, p x * ⟪gradient u x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure) -
        ∫ x in Ω, ⟪gradient u x, gradient p x⟫_ℝ := by
  have hgu : ContDiff ℝ 1 (gradient u) := TauCeti.PDE.contDiff_gradient (k := 1) hu
  let F : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x) := fun x ↦ p x • gradient u x
  have hF : ContDiff ℝ 1 F := hp.smul hgu
  have hdiv := ((MeasureTheory.isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.2.2.2.2 F hF).2.2
  have hpt : ∀ x, MeasureTheory.fderivDivergence F x =
      ⟪gradient u x, gradient p x⟫_ℝ + p x * Δ u x := fun x ↦ by
    rw [TauCeti.PDE.fderivDivergence_smul_eq hp hgu x,
      TauCeti.PDE.fderivDivergence_gradient_eq_laplacian hu x, real_inner_comm]
  have hint1 : IntegrableOn (fun x ↦ ⟪gradient u x, gradient p x⟫_ℝ) Ω volume :=
    integrableOn_of_continuous_of_isBounded hΩ
      (hgu.continuous.inner (TauCeti.PDE.contDiff_gradient (k := 0) hp).continuous)
  have hint2 : IntegrableOn (fun x ↦ p x * Δ u x) Ω volume :=
    integrableOn_of_continuous_of_isBounded hΩ (hp.continuous.mul hu.continuous_laplacian)
  simp_rw [hpt] at hdiv
  rw [integral_add hint1 hint2] at hdiv
  have hbd : (∫ x in frontier Ω, ⟪F x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure) =
      ∫ x in frontier Ω, p x * ⟪gradient u x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [F, inner_smul_left]
  rw [hbd] at hdiv
  linarith

/-- Homogeneous Neumann integration by parts: when $\langle \nabla u, n \rangle = 0$ on
$\partial\Omega$, $-\kappa \int_\Omega (\Delta u) p = \kappa \int_\Omega \langle \nabla u,
\nabla p \rangle$. -/
theorem neumann_laplacian_ibp {d_x : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d_x))}
    {D : MeasureTheory.GaussGreenBundle d_x}
    (hΩ : Bornology.IsBounded Ω) (hGG : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    (κ : ℝ) {u p : EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hu : ContDiff ℝ 2 u) (hp : ContDiff ℝ 1 p)
    (hbc : ∀ x ∈ frontier Ω, ⟪gradient u x, D.outwardNormal x⟫_ℝ = 0) :
    (∫ x in Ω, (-κ * Δ u x) * p x) = κ * ∫ x in Ω, ⟪gradient u x, gradient p x⟫_ℝ := by
  have hbd0 : (∫ x in frontier Ω, p x * ⟪gradient u x, D.outwardNormal x⟫_ℝ
      ∂D.boundaryMeasure) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hbc x hx, mul_zero]
  have hrew : (∫ x in Ω, (-κ * Δ u x) * p x) = -κ * ∫ x in Ω, p x * Δ u x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  rw [hrew, greens_first_identity hΩ hGG hu hp, hbd0, zero_sub, mul_neg, neg_mul, neg_neg]

/-- Advective integration by parts on an open bounded `IsGaussGreenBoundaryDomain`: if
$\mathrm{div}\,v = 0$ in $\Omega$ and $\langle v, n \rangle = 0$ on $\partial\Omega$, then
$\int_\Omega \langle v, \nabla u \rangle p = -\int_\Omega u \langle v, \nabla p \rangle$. -/
theorem advective_ibp_of_div_free_tangential {d_x : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d_x))}
    {D : MeasureTheory.GaussGreenBundle d_x}
    (hΩ_open : IsOpen Ω) (hΩ_bd : Bornology.IsBounded Ω)
    (hGG : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    {v : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x)}
    (hv : ContDiff ℝ 1 v) (hdiv : ∀ x ∈ Ω, MeasureTheory.fderivDivergence v x = 0)
    (hvn : ∀ x ∈ frontier Ω, ⟪v x, D.outwardNormal x⟫_ℝ = 0)
    {u p : EuclideanSpace ℝ (Fin d_x) → ℝ} (hu : ContDiff ℝ 1 u) (hp : ContDiff ℝ 1 p) :
    (∫ x in Ω, ⟪v x, gradient u x⟫_ℝ * p x) =
      -∫ x in Ω, u x * ⟪v x, gradient p x⟫_ℝ := by
  let φ : EuclideanSpace ℝ (Fin d_x) → ℝ := fun x ↦ u x * p x
  have hφ : ContDiff ℝ 1 φ := hu.mul hp
  let F : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x) := fun x ↦ φ x • v x
  have hgg := ((MeasureTheory.isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.2.2.2.2
    F (hφ.smul hv)).2.2
  have hbd0 : (∫ x in frontier Ω, ⟪F x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [F, inner_smul_left, hvn x hx]
  have hpt : ∀ x ∈ Ω, MeasureTheory.fderivDivergence F x =
      ⟪v x, gradient u x⟫_ℝ * p x + u x * ⟪v x, gradient p x⟫_ℝ := by
    intro x hx
    rw [TauCeti.PDE.fderivDivergence_smul_eq hφ hv x, hdiv x hx, mul_zero, add_zero]
    have hgm := gradient_mul_of_diff (hu.differentiable one_ne_zero x)
      (hp.differentiable one_ne_zero x)
    change ⟪gradient (fun y ↦ u y * p y) x, v x⟫_ℝ = _
    rw [hgm, inner_add_left, inner_smul_left, inner_smul_left, real_inner_comm (gradient u x),
      real_inner_comm (gradient p x)]
    simp only [RCLike.conj_to_real]; ring
  rw [hbd0, setIntegral_congr_fun hΩ_open.measurableSet hpt] at hgg
  have hi1 : IntegrableOn (fun x ↦ ⟪v x, gradient u x⟫_ℝ * p x) Ω volume :=
    integrableOn_of_continuous_of_isBounded hΩ_bd
      ((hv.continuous.inner (TauCeti.PDE.contDiff_gradient (k := 0) hu).continuous).mul
        hp.continuous)
  have hi2 : IntegrableOn (fun x ↦ u x * ⟪v x, gradient p x⟫_ℝ) Ω volume :=
    integrableOn_of_continuous_of_isBounded hΩ_bd
      (hu.continuous.mul
        (hv.continuous.inner (TauCeti.PDE.contDiff_gradient (k := 0) hp).continuous))
  rw [integral_add hi1 hi2] at hgg; linarith

private lemma integral_mul_ellipticMaternOp_robin {d_x : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d_x))} {D : MeasureTheory.GaussGreenBundle d_x}
    (hΩ : Bornology.IsBounded Ω) (hGG : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    (γ δ β : ℝ) {w f : EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hw : ContDiff ℝ 1 w) (hf : ContDiff ℝ 2 f)
    (hbc : ∀ x ∈ frontier Ω, γ * ⟪gradient f x, D.outwardNormal x⟫_ℝ + β * f x = 0) :
    (∫ x in Ω, w x * ellipticMaternOp γ δ f x) =
      (∫ x in frontier Ω, β * (w x * f x) ∂D.boundaryMeasure) +
        γ * (∫ x in Ω, ⟪gradient f x, gradient w x⟫_ℝ) + δ * (∫ x in Ω, w x * f x) := by
  have hsplit : (fun x ↦ w x * ellipticMaternOp γ δ f x) =
      fun x ↦ (-γ) * (w x * Δ f x) + δ * (w x * f x) := by
    ext x; simp only [ellipticMaternOp_apply]; ring
  have hi1 : IntegrableOn (fun x ↦ (-γ) * (w x * Δ f x)) Ω volume :=
    integrableOn_of_continuous_of_isBounded hΩ
      (continuous_const.mul (hw.continuous.mul hf.continuous_laplacian))
  have hi2 : IntegrableOn (fun x ↦ δ * (w x * f x)) Ω volume :=
    integrableOn_of_continuous_of_isBounded hΩ
      (continuous_const.mul (hw.continuous.mul hf.continuous))
  rw [hsplit, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
    greens_first_identity hΩ hGG hf hw]
  have hbd : (-γ) * (∫ x in frontier Ω, w x * ⟪gradient f x, D.outwardNormal x⟫_ℝ
        ∂D.boundaryMeasure) = ∫ x in frontier Ω, β * (w x * f x) ∂D.boundaryMeasure := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ ?_
    have h1 : γ * ⟪gradient f x, D.outwardNormal x⟫_ℝ = -(β * f x) := eq_neg_of_add_eq_zero_left
      (hbc x hx)
    calc (-γ) * (w x * ⟪gradient f x, D.outwardNormal x⟫_ℝ)
        = -w x * (γ * ⟪gradient f x, D.outwardNormal x⟫_ℝ) := by ring
      _ = -w x * -(β * f x) := by rw [h1]
      _ = β * (w x * f x) := by ring
  linarith

/-- Self-adjointness of `ellipticMaternOp` on $L^2(\Omega)$ under homogeneous Robin boundary
conditions $\gamma \langle \nabla f, n \rangle + \beta f = 0$ on $\partial\Omega$. -/
theorem ellipticMaternOp_robin_symm {d_x : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d_x))}
    {D : MeasureTheory.GaussGreenBundle d_x}
    (hΩ : Bornology.IsBounded Ω) (hGG : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    (γ δ β : ℝ) {w m_hat : EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hw : ContDiff ℝ 2 w) (hm_hat : ContDiff ℝ 2 m_hat)
    (hbc_w : ∀ x ∈ frontier Ω, γ * ⟪gradient w x, D.outwardNormal x⟫_ℝ + β * w x = 0)
    (hbc_m : ∀ x ∈ frontier Ω, γ * ⟪gradient m_hat x, D.outwardNormal x⟫_ℝ + β * m_hat x = 0) :
    (∫ x in Ω, w x * ellipticMaternOp γ δ m_hat x) =
      ∫ x in Ω, ellipticMaternOp γ δ w x * m_hat x := by
  have h1 := integral_mul_ellipticMaternOp_robin hΩ hGG γ δ β (hw.of_le (by norm_num)) hm_hat hbc_m
  have h2 := integral_mul_ellipticMaternOp_robin hΩ hGG γ δ β (hm_hat.of_le (by norm_num)) hw hbc_w
  have hcomm_lhs : (∫ x in Ω, ellipticMaternOp γ δ w x * m_hat x) =
      ∫ x in Ω, m_hat x * ellipticMaternOp γ δ w x :=
    integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
  have hcomm_bd : (∫ x in frontier Ω, β * (m_hat x * w x) ∂D.boundaryMeasure) =
      ∫ x in frontier Ω, β * (w x * m_hat x) ∂D.boundaryMeasure :=
    integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  have hcomm_grad : (∫ x in Ω, ⟪gradient w x, gradient m_hat x⟫_ℝ) =
      ∫ x in Ω, ⟪gradient m_hat x, gradient w x⟫_ℝ :=
    integral_congr_ae (ae_of_all _ fun _ ↦ real_inner_comm _ _)
  have hcomm_vol : (∫ x in Ω, m_hat x * w x) = ∫ x in Ω, w x * m_hat x :=
    integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
  rw [hcomm_lhs, h1, h2, hcomm_bd, hcomm_grad, hcomm_vol]

/-- Fourth-order Matérn precision identity $\int_\Omega \mathcal{A}(m - m_{\mathrm{prior}})\,
\mathcal{A}\hat{m} = \int_\Omega \mathcal{A}^2(m - m_{\mathrm{prior}})\,\hat{m}$ under Robin
boundary conditions on $\mathcal{A}(m - m_{\mathrm{prior}})$ and $\hat{m}$. -/
theorem ellipticMaternOp_sq_robin {d_x : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d_x))}
    {D : MeasureTheory.GaussGreenBundle d_x}
    (hΩ : Bornology.IsBounded Ω) (hGG : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    (γ δ β : ℝ) {m m_prior m_hat : EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hm : ContDiff ℝ 4 m) (hm_prior : ContDiff ℝ 4 m_prior) (hm_hat : ContDiff ℝ 2 m_hat)
    (hbc_Am : ∀ x ∈ frontier Ω,
      γ * ⟪gradient (ellipticMaternOp γ δ (fun z ↦ m z - m_prior z)) x, D.outwardNormal x⟫_ℝ +
        β * ellipticMaternOp γ δ (fun z ↦ m z - m_prior z) x = 0)
    (hbc_hat : ∀ x ∈ frontier Ω,
      γ * ⟪gradient m_hat x, D.outwardNormal x⟫_ℝ + β * m_hat x = 0) :
    (∫ x in Ω, ellipticMaternOp γ δ (fun z ↦ m z - m_prior z) x * ellipticMaternOp γ δ m_hat x) =
      ∫ x in Ω, ellipticMaternOp γ δ (ellipticMaternOp γ δ (fun z ↦ m z - m_prior z)) x *
        m_hat x :=
  ellipticMaternOp_robin_symm hΩ hGG γ δ β
    (contDiff_ellipticMaternOp γ δ (hm.sub hm_prior) (by norm_num)) hm_hat hbc_Am hbc_hat

/-- Smooth compactly supported test functions inside an open domain $\Omega$ automatically
satisfy the homogeneous Robin boundary condition on $\partial\Omega$. -/
theorem robin_bc_of_tsupport_subset_open {d_x : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d_x))}
    (hΩ_open : IsOpen Ω) (γ β : ℝ) (n : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_x))
    {φ : EuclideanSpace ℝ (Fin d_x) → ℝ} (hsupp : tsupport φ ⊆ Ω) :
    ∀ x ∈ frontier Ω, γ * ⟪gradient φ x, n x⟫_ℝ + β * φ x = 0 := by
  intro x hx
  have hx_not_Ω : x ∉ Ω := by rw [hΩ_open.frontier_eq] at hx; exact hx.2
  have hev : φ =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun hm ↦ hx_not_Ω (hsupp hm))
  have hg0 : gradient φ x = 0 := by
    ext i; rw [TauCeti.PDE.gradient_apply_eq_fderiv, hev.fderiv_eq]; simp
  have hx0 : φ x = 0 := hev.eq_of_nhds
  rw [hx0, hg0, inner_zero_left]; ring

/-- Fundamental lemma of the calculus of variations on an open Euclidean domain $\Omega$: two
continuous fields agreeing in $L^2(\Omega)$-duality against all smooth compactly supported
functions in $\Omega$ coincide pointwise on $\Omega$. -/
theorem eqOn_of_setIntegral_mul_eq_of_isOpen {d_x : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d_x))}
    (hΩ_open : IsOpen Ω) {f₁ f₂ : EuclideanSpace ℝ (Fin d_x) → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (h : ∀ φ : EuclideanSpace ℝ (Fin d_x) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → (∫ x in Ω, f₁ x * φ x) = ∫ x in Ω, f₂ x * φ x) :
    ∀ x ∈ Ω, f₁ x = f₂ x := by
  intro x₀ hx₀; by_contra hne
  let g : EuclideanSpace ℝ (Fin d_x) → ℝ := fun x ↦ f₁ x - f₂ x
  let s : ℝ := if 0 < g x₀ then 1 else -1
  let hfn : EuclideanSpace ℝ (Fin d_x) → ℝ := fun x ↦ s * g x
  have hh_cont : Continuous hfn := continuous_const.mul (hf₁.sub hf₂)
  have hh_pos : 0 < hfn x₀ := by
    dsimp [hfn, s, g]; split_ifs with hp
    · linarith
    · linarith [lt_of_le_of_ne (not_lt.mp hp) (sub_ne_zero.mpr hne)]
  let ε : ℝ := hfn x₀ / 2
  have hε : 0 < ε := half_pos hh_pos
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
    (hh_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hh_pos)))
    (hΩ_open.mem_nhds hx₀))
  let r : ℝ := δ / 2
  have hr : 0 < r := half_pos hδ
  have hcb : closedBall x₀ r ⊆ {x | ε < hfn x} ∩ Ω :=
    (closedBall_subset_ball (half_lt_self hδ)).trans hball
  let β : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hβ_cd : ContDiff ℝ ∞ (β : EuclideanSpace ℝ (Fin d_x) → ℝ) := β.contDiff
  have hβ_cont : Continuous (β : EuclideanSpace ℝ (Fin d_x) → ℝ) := hβ_cd.continuous
  have hsupp_β : tsupport (β : EuclideanSpace ℝ (Fin d_x) → ℝ) ⊆ Ω :=
    β.tsupport_eq.trans_subset fun x hx ↦ (hcb hx).2
  have hi1 : IntegrableOn (fun x ↦ f₁ x * β x) Ω volume :=
    ((hf₁.mul hβ_cont).integrable_of_hasCompactSupport (β.hasCompactSupport.mul_left)).integrableOn
  have hi2 : IntegrableOn (fun x ↦ f₂ x * β x) Ω volume :=
    ((hf₂.mul hβ_cont).integrable_of_hasCompactSupport (β.hasCompactSupport.mul_left)).integrableOn
  have hint0 : (∫ x in Ω, hfn x * β x) = 0 := by
    have hrew : (fun x ↦ hfn x * β x) =
        fun x ↦ s * ((fun y ↦ f₁ y * β y) x - (fun y ↦ f₂ y * β y) x) := by
      ext x; dsimp [hfn, g]; ring
    rw [hrew, integral_const_mul, integral_sub hi1 hi2,
      h β hβ_cd β.hasCompactSupport hsupp_β, sub_self, mul_zero]
  have hih : IntegrableOn (fun x ↦ hfn x * β x) Ω volume :=
    ((hh_cont.mul hβ_cont).integrable_of_hasCompactSupport
      (β.hasCompactSupport.mul_left)).integrableOn
  have hnn : ∀ x ∈ Ω, 0 ≤ hfn x * β x := fun x _ ↦ by
    by_cases hx : x ∈ closedBall x₀ r
    · exact mul_nonneg (hε.trans (hcb hx).1).le β.nonneg
    · simp [image_eq_zero_of_notMem_tsupport (by rwa [β.tsupport_eq])]
  have hb_sub : ball x₀ (r / 2) ⊆ Ω :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (half_lt_self hr).le)).trans
      fun x hx ↦ (hcb hx).2
  have hmono1 : (∫ _ in ball x₀ (r / 2), ε) ≤ ∫ x in ball x₀ (r / 2), hfn x * β x := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
      (hih.mono_set hb_sub) measurableSet_ball fun x hx ↦ ?_
    rw [β.one_of_mem_closedBall (ball_subset_closedBall hx), mul_one]
    exact (hcb (closedBall_subset_closedBall (half_lt_self hr).le (ball_subset_closedBall hx))).1.le
  have hmono2 : (∫ x in ball x₀ (r / 2), hfn x * β x) ≤ ∫ x in Ω, hfn x * β x :=
    setIntegral_mono_set hih (ae_restrict_of_forall_mem hΩ_open.measurableSet hnn)
      (Eventually.of_forall hb_sub)
  have hpos_vol : 0 < ∫ _ in ball x₀ (r / 2), ε := by
    rw [setIntegral_const, smul_eq_mul]
    exact mul_pos
      (ENNReal.toReal_pos (measure_ball_pos volume x₀ (half_pos hr)).ne' measure_ball_lt_top.ne) hε
  linarith

/-- Non-constant $C^\infty$ radial quadratic field on $\mathbb{R}^2$ satisfying the homogeneous
Robin condition $\gamma \langle \nabla f, n \rangle + \beta f = 0$ on $\partial B(0, 1)$. -/
def robinDiskWitness (γ β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(1 + 2 * γ / β) + ‖x‖ ^ 2
/-- Definitional formula for `robinDiskWitness`. -/
theorem robinDiskWitness_def (γ β : ℝ) :
    robinDiskWitness γ β = fun x ↦ -(1 + 2 * γ / β) + ‖x‖ ^ 2 := by rfl
/-- Pointwise evaluation of `robinDiskWitness`. -/
@[simp, grind =] theorem robinDiskWitness_apply (γ β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    robinDiskWitness γ β x = -(1 + 2 * γ / β) + ‖x‖ ^ 2 := by rfl

/-- Non-vacuity witness on $B(0, 1) \subset \mathbb{R}^2$: `robinDiskWitness` is smooth,
non-constant, and satisfies the homogeneous Robin boundary condition whenever $\beta \ne 0$. -/
theorem robinDiskWitness_satisfies_robin {γ β : ℝ} (hβ : β ≠ 0) :
    ContDiff ℝ ∞ (robinDiskWitness γ β) ∧
      robinDiskWitness γ β 0 ≠ robinDiskWitness γ β (EuclideanSpace.single 0 1) ∧
      ∀ x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
        γ * ⟪gradient (robinDiskWitness γ β) x,
            (TauCeti.PDE.ballGaussGreenBundle 0 1).outwardNormal x⟫_ℝ +
          β * robinDiskWitness γ β x = 0 := by
  refine ⟨contDiff_const.add (contDiff_norm_sq ℝ), by simp [robinDiskWitness_apply], fun x hx ↦ ?_⟩
  rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm] at hx
  rw [TauCeti.PDE.ballGaussGreenBundle_outwardNormal]
  have hgrad : gradient (robinDiskWitness γ β) x = (2 : ℝ) • x := by
    ext i
    rw [TauCeti.PDE.gradient_apply_eq_fderiv]
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(1 + 2 * γ / β) + ‖y‖ ^ 2)
        (0 + ((2 : ℕ) • innerSL ℝ x)) x :=
      (hasFDerivAt_const _ x).fun_add (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    change (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(1 + 2 * γ / β) + ‖y‖ ^ 2) x)
      (EuclideanSpace.single i 1) = _
    rw [hd.fderiv]; simp [EuclideanSpace.inner_single_right, two_mul]
  change γ * ⟪gradient (robinDiskWitness γ β) x, ‖x - 0‖⁻¹ • (x - 0)⟫_ℝ +
      β * robinDiskWitness γ β x = 0
  have hnorm_eq : ‖x - 0‖⁻¹ • (x - 0) = x := by simp [sub_zero, hx]
  rw [hnorm_eq, hgrad, inner_smul_left, real_inner_self_eq_norm_sq, hx, robinDiskWitness_apply, hx]
  simp only [RCLike.conj_to_real]; field_simp; ring

end EllipticMaternAndGaussGreen

end Papers.arxiv_2601_05868

end
