module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Berret, Frédéric Jean,
   "Stochastic Optimal Feedforward-Feedback Control for Partially Observable Sensorimotor
   Systems", arXiv:2603.04994 (v1), https://arxiv.org/abs/2603.04994. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ParameterSeparableGradient.Basic
public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoSDE
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Topology.Instances.Matrix

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Partially Observable Stochastic Optimal Control Formulation and Moment Cost

This module formalizes the partially observable nonlinear stochastic optimal control formulation,
affine state-estimate feedback policies in $\mathcal{L}^2$ Hilbert spaces, partial Fréchet
linearizations, the linearized Kalman filter, the exact quadratic moment cost representation, and
the general statistical linearization operator under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2603.04994».PartiallyObservedSDE`,
  `Papers.«arxiv-2603.04994».PartiallyObservedSDE.IsInvertibleObsDiff`: nonlinear state-observation
  SDE coefficients $(f, G, g, H)$ and observation-diffusion invertibility.
- `Papers.«arxiv-2603.04994».QuadraticBolzaCost`,
  `Papers.«arxiv-2603.04994».QuadraticBolzaCost.runningCost`,
  `Papers.«arxiv-2603.04994».QuadraticBolzaCost.terminalCost`,
  `Papers.«arxiv-2603.04994».QuadraticBolzaCost.pathCost`,
  `Papers.«arxiv-2603.04994».QuadraticBolzaCost.IsRegularOn`: non-homogeneous quadratic Bolza cost
  functional and regularity hypothesis $(H)$.
- `Papers.«arxiv-2603.04994».horizonMeasure`, `Papers.«arxiv-2603.04994».OpenLoopControlL2`,
  `Papers.«arxiv-2603.04994».FeedbackGainL2`, `Papers.«arxiv-2603.04994».MemOpenLoopL2`,
  `Papers.«arxiv-2603.04994».MemGainL2`, `Papers.«arxiv-2603.04994».MemOpenLoopL2.toLp`,
  `Papers.«arxiv-2603.04994».MemGainL2.toLp`, `Papers.«arxiv-2603.04994».openLoopRep`,
  `Papers.«arxiv-2603.04994».gainRep`: $\mathcal{L}^2([0, T], \mathbb{R}^m)$ and
  $\mathcal{L}^2([0, T], M_{m,n}(\mathbb{R}))$ control and feedback-gain Hilbert spaces.
- `Papers.«arxiv-2603.04994».stateNoiseDiffCol`, `Papers.«arxiv-2603.04994».obsNoiseDiffCol`,
  `Papers.«arxiv-2603.04994».IsControlledPartiallyObservedSol`,
  `Papers.«arxiv-2603.04994».obsNaturalFiltration`, `Papers.«arxiv-2603.04994».IsObsAdapted`,
  `Papers.«arxiv-2603.04994».IsNominalMeanTrajOn`: controlled multi-Brownian Itô state-observation
  dynamics, observation filtration, and deterministic nominal mean trajectory.
- `Papers.«arxiv-2603.04994».linStateMat`, `Papers.«arxiv-2603.04994».linControlMat`,
  `Papers.«arxiv-2603.04994».linObsMat`, `Papers.«arxiv-2603.04994».linStateDiff`,
  `Papers.«arxiv-2603.04994».linObsDiff`, `Papers.«arxiv-2603.04994».kalmanGain`,
  `Papers.«arxiv-2603.04994».optimalControlGain`, `Papers.«arxiv-2603.04994».affineControlLaw`,
  `Papers.«arxiv-2603.04994».IsLinearizedKalmanFilter`: partial Fréchet linearization matrices,
  Kalman and LQR feedback gains, affine feedback law, and linearized Kalman filter SDE.
- `Papers.«arxiv-2603.04994».restrictedControlSet`,
  `Papers.«arxiv-2603.04994».sInf_image_restrictedControlSet_eq`,
  `Papers.«arxiv-2603.04994».iInf_restrictedControlSet_eq`: restricted policy optimization
  identities.
- `Papers.«arxiv-2603.04994».quadraticMomentCost`,
  `Papers.«arxiv-2603.04994».memLp_affineControlLaw_of_bddSecondMoment`,
  `Papers.«arxiv-2603.04994».expected_pathCost_affineControlLaw_eq_quadraticMomentCost`,
  `Papers.«arxiv-2603.04994».expected_pathCost_affineControlLaw_eq_of_bddSecondMoment`: exact
  mean-covariance decomposition of the expected quadratic Bolza cost under an affine policy.
- `Papers.«arxiv-2603.04994».statLinJacobian`, `Papers.«arxiv-2603.04994».statLinCovRHS`,
  `Papers.«arxiv-2603.04994».IsStatLinTrajectoryOn`,
  `Papers.«arxiv-2603.04994».exists_partiallyObservedSDE_and_regularCost_fin_two`: general
  statistical linearization differential equations and 2D multi-Wiener benchmark realization.

## Source correspondence

- `arXiv:2603.04994v1`, Section "Partially observable stochastic optimal control problem"
  (`\label{se:soc}`, `\label{eq:sde}`, `\label{eq:sde_obs}`, `\label{eq:moyenne}`,
  `\label{eq:LKF}`, `\label{eq:LKFgain}`, `\label{eq:ricc_sigma}`, Hypothesis `(H)`, statistical
  linearization system) and Methods, first part of the proof of `\label{th:main}` (moment cost
  decomposition and `\label{eq:LQgain}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2603_04994

/-! ### 1. Partially Observed SDEs and Quadratic Bolza Cost -/

section SDEAndCost

variable {n m p k : ℕ}

/-- Concrete coefficients $(f, G, g, H)$ of a continuous-time partially observed controlled
stochastic differential equation with state dimension $n$, control dimension $m$, observation
dimension $p$, and state-noise dimension $k$:
$$dx_t = f(t, x_t, u_t)\,dt + G(t, x_t, u_t)\,dw_t, \qquad
  dy_t = g(t, x_t)\,dt + H(t, x_t)\,dv_t.$$ -/
@[ext]
structure PartiallyObservedSDE (n m p k : ℕ) where
  /-- Controlled state drift $f : \mathbb{R} \times \mathbb{R}^n \times \mathbb{R}^m \to
  \mathbb{R}^n$. -/
  drift : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)
  /-- Controlled state diffusion $G : \mathbb{R} \times \mathbb{R}^n \times \mathbb{R}^m \to
  M_{n,k}(\mathbb{R})$. -/
  diff : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → Matrix (Fin n) (Fin k) ℝ
  /-- Observation drift $g : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^p$. -/
  obsDrift : ℝ → (Fin n → ℝ) → (Fin p → ℝ)
  /-- Observation diffusion $H : \mathbb{R} \times \mathbb{R}^n \to M_{p,p}(\mathbb{R})$. -/
  obsDiff : ℝ → (Fin n → ℝ) → Matrix (Fin p) (Fin p) ℝ

/-- Pointwise invertibility of the $(p \times p)$ observation diffusion matrix $H(t, x)$ for all
$(t, x) \in \mathbb{R} \times \mathbb{R}^n$. -/
def PartiallyObservedSDE.IsInvertibleObsDiff (sde : PartiallyObservedSDE n m p k) : Prop :=
  ∀ (t : ℝ) (x : Fin n → ℝ), IsUnit (sde.obsDiff t x)

theorem PartiallyObservedSDE.isInvertibleObsDiff_def (sde : PartiallyObservedSDE n m p k) :
    sde.IsInvertibleObsDiff = ∀ (t : ℝ) (x : Fin n → ℝ), IsUnit (sde.obsDiff t x) := rfl

@[simp, grind =]
theorem PartiallyObservedSDE.isInvertibleObsDiff_iff (sde : PartiallyObservedSDE n m p k) :
    sde.IsInvertibleObsDiff ↔ ∀ (t : ℝ) (x : Fin n → ℝ), IsUnit (sde.obsDiff t x) := Iff.rfl

/-- Non-homogeneous quadratic Bolza cost coefficients $(R, Q, q, r, Q_\psi, q_\psi)$ on state space
$\mathbb{R}^n$ and control space $\mathbb{R}^m$:
$$\ell(t, x, u) = u^\top R(t) u + x^\top Q(t) x + q(t)^\top x + r(t)^\top u, \qquad
  \psi(x) = x^\top Q_\psi x + q_\psi^\top x.$$ -/
@[ext]
structure QuadraticBolzaCost (n m : ℕ) where
  /-- Time-varying quadratic control weight $R : \mathbb{R} \to M_{m,m}(\mathbb{R})$. -/
  R : ℝ → Matrix (Fin m) (Fin m) ℝ
  /-- Time-varying quadratic state weight $Q : \mathbb{R} \to M_{n,n}(\mathbb{R})$. -/
  Q : ℝ → Matrix (Fin n) (Fin n) ℝ
  /-- Time-varying linear state weight $q : \mathbb{R} \to \mathbb{R}^n$. -/
  q : ℝ → (Fin n → ℝ)
  /-- Time-varying linear control weight $r : \mathbb{R} \to \mathbb{R}^m$. -/
  r : ℝ → (Fin m → ℝ)
  /-- Terminal quadratic state weight $Q_\psi \in M_{n,n}(\mathbb{R})$. -/
  Q_ψ : Matrix (Fin n) (Fin n) ℝ
  /-- Terminal linear state weight $q_\psi \in \mathbb{R}^n$. -/
  q_ψ : Fin n → ℝ

/-- Instantaneous running cost
$\ell(t, x, u) = u^\top R(t) u + x^\top Q(t) x + q(t)^\top x + r(t)^\top u$. -/
def QuadraticBolzaCost.runningCost (cost : QuadraticBolzaCost n m) (t : ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : ℝ :=
  u ⬝ᵥ (cost.R t *ᵥ u) + x ⬝ᵥ (cost.Q t *ᵥ x) + cost.q t ⬝ᵥ x + cost.r t ⬝ᵥ u

theorem QuadraticBolzaCost.runningCost_def (cost : QuadraticBolzaCost n m) (t : ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : cost.runningCost t x u =
      u ⬝ᵥ (cost.R t *ᵥ u) + x ⬝ᵥ (cost.Q t *ᵥ x) + cost.q t ⬝ᵥ x + cost.r t ⬝ᵥ u := rfl

@[simp, grind =]
theorem QuadraticBolzaCost.runningCost_apply (cost : QuadraticBolzaCost n m) (t : ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : cost.runningCost t x u =
      u ⬝ᵥ (cost.R t *ᵥ u) + x ⬝ᵥ (cost.Q t *ᵥ x) + cost.q t ⬝ᵥ x + cost.r t ⬝ᵥ u := rfl

/-- The instantaneous running cost vanishes at zero state and zero control. -/
theorem QuadraticBolzaCost.runningCost_zero (cost : QuadraticBolzaCost n m) (t : ℝ) :
    cost.runningCost t 0 0 = 0 := by simp [QuadraticBolzaCost.runningCost_apply]

/-- Terminal state cost $\psi(x) = x^\top Q_\psi x + q_\psi^\top x$. -/
def QuadraticBolzaCost.terminalCost (cost : QuadraticBolzaCost n m) (x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ (cost.Q_ψ *ᵥ x) + cost.q_ψ ⬝ᵥ x

theorem QuadraticBolzaCost.terminalCost_def (cost : QuadraticBolzaCost n m) (x : Fin n → ℝ) :
    cost.terminalCost x = x ⬝ᵥ (cost.Q_ψ *ᵥ x) + cost.q_ψ ⬝ᵥ x := rfl

@[simp, grind =]
theorem QuadraticBolzaCost.terminalCost_apply (cost : QuadraticBolzaCost n m) (x : Fin n → ℝ) :
    cost.terminalCost x = x ⬝ᵥ (cost.Q_ψ *ᵥ x) + cost.q_ψ ⬝ᵥ x := rfl

/-- The terminal state cost vanishes at the origin. -/
theorem QuadraticBolzaCost.terminalCost_zero (cost : QuadraticBolzaCost n m) :
    cost.terminalCost 0 = 0 := by simp [QuadraticBolzaCost.terminalCost_apply]

/-- Sample-path Bolza cost functional
$J(x, u) = \psi(x_T) + \int_0^T \ell(t, x_t, u_t)\,dt$ on horizon $[0, T]$. -/
def QuadraticBolzaCost.pathCost (cost : QuadraticBolzaCost n m) (T : ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) : ℝ :=
  cost.terminalCost (x T) + ∫ t in (0 : ℝ)..T, cost.runningCost t (x t) (u t)

theorem QuadraticBolzaCost.pathCost_def (cost : QuadraticBolzaCost n m) (T : ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) : cost.pathCost T x u =
      cost.terminalCost (x T) + ∫ t in (0 : ℝ)..T, cost.runningCost t (x t) (u t) := rfl

@[simp, grind =]
theorem QuadraticBolzaCost.pathCost_apply (cost : QuadraticBolzaCost n m) (T : ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) : cost.pathCost T x u =
      cost.terminalCost (x T) + ∫ t in (0 : ℝ)..T, cost.runningCost t (x t) (u t) := rfl

/-- Regularity hypothesis $(H)$ on $[0, T]$ for a quadratic Bolza cost: $(R, Q, q, r)$ are
continuous on $[0, T]$, $R(t)$ is positive definite for every $t \in [0, T]$, and $Q(t)$ and
$Q_\psi$ are positive semidefinite for every $t \in [0, T]$. -/
def QuadraticBolzaCost.IsRegularOn (cost : QuadraticBolzaCost n m) (T : ℝ) : Prop :=
  ContinuousOn cost.R (Set.Icc 0 T) ∧ ContinuousOn cost.Q (Set.Icc 0 T) ∧
    ContinuousOn cost.q (Set.Icc 0 T) ∧ ContinuousOn cost.r (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc 0 T, (cost.R t).PosDef) ∧ (∀ t ∈ Set.Icc 0 T, (cost.Q t).PosSemidef) ∧
    cost.Q_ψ.PosSemidef

theorem QuadraticBolzaCost.isRegularOn_def (cost : QuadraticBolzaCost n m) (T : ℝ) :
    cost.IsRegularOn T = (ContinuousOn cost.R (Set.Icc 0 T) ∧ ContinuousOn cost.Q (Set.Icc 0 T) ∧
      ContinuousOn cost.q (Set.Icc 0 T) ∧ ContinuousOn cost.r (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, (cost.R t).PosDef) ∧ (∀ t ∈ Set.Icc 0 T, (cost.Q t).PosSemidef) ∧
      cost.Q_ψ.PosSemidef) := rfl

@[simp, grind =]
theorem QuadraticBolzaCost.isRegularOn_iff (cost : QuadraticBolzaCost n m) (T : ℝ) :
    cost.IsRegularOn T ↔ ContinuousOn cost.R (Set.Icc 0 T) ∧ ContinuousOn cost.Q (Set.Icc 0 T) ∧
      ContinuousOn cost.q (Set.Icc 0 T) ∧ ContinuousOn cost.r (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, (cost.R t).PosDef) ∧ (∀ t ∈ Set.Icc 0 T, (cost.Q t).PosSemidef) ∧
      cost.Q_ψ.PosSemidef := Iff.rfl

/-- Symmetry of $R(t)$ on $[0, T]$ under `QuadraticBolzaCost.IsRegularOn`. -/
theorem QuadraticBolzaCost.IsRegularOn.isSymm_R {cost : QuadraticBolzaCost n m} {T : ℝ}
    (h : cost.IsRegularOn T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) : (cost.R t).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (h.2.2.2.2.1 t ht).isHermitian

/-- Invertibility of $R(t)$ on $[0, T]$ under `QuadraticBolzaCost.IsRegularOn`. -/
theorem QuadraticBolzaCost.IsRegularOn.isUnit_R {cost : QuadraticBolzaCost n m} {T : ℝ}
    (h : cost.IsRegularOn T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) : IsUnit (cost.R t) :=
  (h.2.2.2.2.1 t ht).isUnit

/-- Symmetry of $Q(t)$ on $[0, T]$ under `QuadraticBolzaCost.IsRegularOn`. -/
theorem QuadraticBolzaCost.IsRegularOn.isSymm_Q {cost : QuadraticBolzaCost n m} {T : ℝ}
    (h : cost.IsRegularOn T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) : (cost.Q t).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (h.2.2.2.2.2.1 t ht).isHermitian

/-- Symmetry of $Q_\psi$ under `QuadraticBolzaCost.IsRegularOn`. -/
theorem QuadraticBolzaCost.IsRegularOn.isSymm_Q_ψ {cost : QuadraticBolzaCost n m} {T : ℝ}
    (h : cost.IsRegularOn T) : cost.Q_ψ.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp h.2.2.2.2.2.2.isHermitian

/-- Running cost nonnegativity when the linear weights $q$ and $r$ vanish on $[0, T]$. -/
theorem QuadraticBolzaCost.IsRegularOn.runningCost_nonneg_of_homogeneous
    {cost : QuadraticBolzaCost n m} {T : ℝ} (h : cost.IsRegularOn T)
    (hq : ∀ t ∈ Set.Icc 0 T, cost.q t = 0) (hr : ∀ t ∈ Set.Icc 0 T, cost.r t = 0)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    0 ≤ cost.runningCost t x u := by
  rw [QuadraticBolzaCost.runningCost_apply, hq t ht, hr t ht, zero_dotProduct, zero_dotProduct,
    add_zero, add_zero]
  exact add_nonneg ((h.2.2.2.2.1 t ht).posSemidef.dotProduct_mulVec_nonneg u)
    ((h.2.2.2.2.2.1 t ht).dotProduct_mulVec_nonneg x)

end SDEAndCost

/-! ### 2. $\mathcal{L}^2$ Open-Loop Control and Feedback-Gain Spaces -/

section L2ControlSpaces

/-- Restricted Lebesgue measure on the compact control horizon $[0, T] \subseteq \mathbb{R}$. -/
def horizonMeasure (T : ℝ) : Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Icc 0 T)

theorem horizonMeasure_def (T : ℝ) :
    horizonMeasure T = MeasureTheory.volume.restrict (Set.Icc 0 T) := rfl

/-- For every real $T$, `horizonMeasure T` is a finite measure. -/
instance isFiniteMeasure_horizonMeasure (T : ℝ) : IsFiniteMeasure (horizonMeasure T) := by
  rw [horizonMeasure_def]
  exact Restrict.isFiniteMeasure volume (hs := ⟨isCompact_Icc.measure_lt_top⟩)

private lemma memLp_two_horizonMeasure_of_continuousOn {T : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) : MemLp f 2 (horizonMeasure T) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hmeas : AEStronglyMeasurable f (horizonMeasure T) := by
    rw [horizonMeasure_def]; exact hf.aestronglyMeasurable measurableSet_Icc
  refine MemLp.of_bound hmeas B ?_
  rw [horizonMeasure_def]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hB t ht

/-- Hilbert space $\mathcal{L}^2([0, T], \mathbb{R}^m)$ of open-loop feedforward controls. -/
abbrev OpenLoopControlL2 (T : ℝ) (m : ℕ) : Type :=
  MeasureTheory.Lp (EuclideanSpace ℝ (Fin m)) 2 (horizonMeasure T)

/-- Hilbert space $\mathcal{L}_M^2 = \mathcal{L}^2([0, T], M_{m,n}(\mathbb{R}))$ of open-loop
feedback gain matrices equipped with the Frobenius inner product. -/
abbrev FeedbackGainL2 (T : ℝ) (m n : ℕ) : Type :=
  MeasureTheory.Lp (Matrix (Fin m) (Fin n) ℝ) 2 (horizonMeasure T)

variable {n m : ℕ} {T : ℝ}

private lemma memLp_two_matrix_iff {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {M : α → Matrix (Fin m) (Fin n) ℝ} :
    MemLp M 2 μ ↔ ∀ i : Fin m, ∀ j : Fin n, MemLp (fun x ↦ M x i j) 2 μ := by
  constructor
  · intro hM i j
    have hcont : Continuous (fun A : Matrix (Fin m) (Fin n) ℝ ↦ A i j) :=
      continuous_id.matrix_elem i j
    have hm : AEStronglyMeasurable (fun x ↦ M x i j) μ :=
      hcont.comp_aestronglyMeasurable hM.aestronglyMeasurable
    refine hM.norm.mono hm (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact Matrix.norm_apply_le_frobenius_norm (M x) i j
  · intro hM
    have haesm : AEStronglyMeasurable M μ := by
      have hm : AEMeasurable M μ :=
        AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦
          (hM i j).aestronglyMeasurable.aemeasurable
      exact hm.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm haesm).mpr ?_
    have hrew : (fun x ↦ ‖M x‖ ^ 2) = fun x ↦ ∑ i : Fin m, ∑ j : Fin n, (M x i j) ^ 2 := by
      ext x
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hM i j).integrable_sq

/-- Coordinatewise $L^2([0, T])$ membership predicate for an open-loop feedforward control
$u^{\mathrm{ol}} : \mathbb{R} \to \mathbb{R}^m$. -/
def MemOpenLoopL2 (T : ℝ) (u_ol : ℝ → Fin m → ℝ) : Prop :=
  ∀ j : Fin m, MeasureTheory.MemLp (fun t ↦ u_ol t j) 2 (horizonMeasure T)

theorem memOpenLoopL2_def (T : ℝ) (u_ol : ℝ → Fin m → ℝ) :
    MemOpenLoopL2 T u_ol =
      ∀ j : Fin m, MeasureTheory.MemLp (fun t ↦ u_ol t j) 2 (horizonMeasure T) := rfl

@[simp, grind =]
theorem memOpenLoopL2_iff (T : ℝ) (u_ol : ℝ → Fin m → ℝ) :
    MemOpenLoopL2 T u_ol ↔
      ∀ j : Fin m, MeasureTheory.MemLp (fun t ↦ u_ol t j) 2 (horizonMeasure T) := Iff.rfl

/-- Equivalence between `MemOpenLoopL2` and `MemLp` in `EuclideanSpace ℝ (Fin m)`. -/
theorem memOpenLoopL2_iff_euclidean (T : ℝ) (u_ol : ℝ → Fin m → ℝ) :
    MemOpenLoopL2 T u_ol ↔
      MemLp (fun t ↦ WithLp.toLp 2 (u_ol t)) 2 (horizonMeasure T) :=
  (ProbabilityTheory.memLp_two_euclidean_iff (f := fun t ↦ WithLp.toLp 2 (u_ol t))).symm

/-- The zero open-loop control belongs to `MemOpenLoopL2 T`. -/
theorem memOpenLoopL2_zero (T : ℝ) (m : ℕ) : MemOpenLoopL2 T (0 : ℝ → Fin m → ℝ) :=
  fun _ ↦ MemLp.zero

/-- Closure of `MemOpenLoopL2` under vector addition. -/
theorem MemOpenLoopL2.add {u₁ u₂ : ℝ → Fin m → ℝ}
    (h₁ : MemOpenLoopL2 T u₁) (h₂ : MemOpenLoopL2 T u₂) : MemOpenLoopL2 T (u₁ + u₂) :=
  fun j ↦ (h₁ j).add (h₂ j)

/-- Closure of `MemOpenLoopL2` under vector subtraction. -/
theorem MemOpenLoopL2.sub {u₁ u₂ : ℝ → Fin m → ℝ}
    (h₁ : MemOpenLoopL2 T u₁) (h₂ : MemOpenLoopL2 T u₂) : MemOpenLoopL2 T (u₁ - u₂) :=
  fun j ↦ (h₁ j).sub (h₂ j)

/-- Closure of `MemOpenLoopL2` under scalar multiplication. -/
theorem MemOpenLoopL2.smul {u_ol : ℝ → Fin m → ℝ} (h : MemOpenLoopL2 T u_ol) (c : ℝ) :
    MemOpenLoopL2 T (c • u_ol) := fun j ↦ (h j).const_mul c

/-- Any feedforward control continuous on $[0, T]$ belongs to `MemOpenLoopL2 T`. -/
theorem ContinuousOn.memOpenLoopL2 {u_ol : ℝ → Fin m → ℝ}
    (hu : ContinuousOn u_ol (Set.Icc 0 T)) : MemOpenLoopL2 T u_ol :=
  fun j ↦ memLp_two_horizonMeasure_of_continuousOn ((continuous_apply j).comp_continuousOn hu)

/-- Every `MemOpenLoopL2 T` control is Bochner integrable on $[0, T]$. -/
theorem MemOpenLoopL2.integrableOn {u_ol : ℝ → Fin m → ℝ} (hu : MemOpenLoopL2 T u_ol) :
    IntegrableOn u_ol (Set.Icc 0 T) volume := by
  rw [IntegrableOn, ← horizonMeasure_def, integrable_pi_iff]
  exact fun j ↦ (hu j).integrable one_le_two

/-- Canonical lift of a `MemOpenLoopL2` function into `OpenLoopControlL2 T m`. -/
def MemOpenLoopL2.toLp {u_ol : ℝ → Fin m → ℝ} (hu : MemOpenLoopL2 T u_ol) :
    OpenLoopControlL2 T m :=
  ((memOpenLoopL2_iff_euclidean T u_ol).mp hu).toLp (fun t ↦ WithLp.toLp 2 (u_ol t))

/-- Pointwise function representative of an equivalence class in `OpenLoopControlL2 T m`. -/
def openLoopRep (u : OpenLoopControlL2 T m) (t : ℝ) : Fin m → ℝ := (u t).ofLp

theorem openLoopRep_def (u : OpenLoopControlL2 T m) (t : ℝ) : openLoopRep u t = (u t).ofLp := rfl

@[simp, grind =]
theorem openLoopRep_apply (u : OpenLoopControlL2 T m) (t : ℝ) (j : Fin m) :
    openLoopRep u t j = (u t).ofLp j := rfl

/-- The pointwise representative `openLoopRep u` satisfies `MemOpenLoopL2 T`. -/
theorem memOpenLoopL2_openLoopRep (u : OpenLoopControlL2 T m) :
    MemOpenLoopL2 T (openLoopRep u) :=
  ProbabilityTheory.memLp_two_euclidean_iff.mp (Lp.memLp u)

/-- Almost-everywhere round-trip identity `openLoopRep (hu.toLp) =ᵐ[horizonMeasure T] u_ol`. -/
theorem openLoopRep_toLp_ae_eq {u_ol : ℝ → Fin m → ℝ} (hu : MemOpenLoopL2 T u_ol) :
    openLoopRep hu.toLp =ᵐ[horizonMeasure T] u_ol := by
  filter_upwards [MemLp.coeFn_toLp ((memOpenLoopL2_iff_euclidean T u_ol).mp hu)] with t ht
  ext j
  change (hu.toLp t).ofLp j = u_ol t j
  exact congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp j) ht

/-- Entrywise $L^2([0, T])$ membership predicate for a time-varying feedback gain matrix
$L : \mathbb{R} \to M_{m,n}(\mathbb{R})$. -/
def MemGainL2 (T : ℝ) (L : ℝ → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i : Fin m, ∀ j : Fin n, MeasureTheory.MemLp (fun t ↦ L t i j) 2 (horizonMeasure T)

theorem memGainL2_def (T : ℝ) (L : ℝ → Matrix (Fin m) (Fin n) ℝ) :
    MemGainL2 T L =
      ∀ i : Fin m, ∀ j : Fin n, MeasureTheory.MemLp (fun t ↦ L t i j) 2 (horizonMeasure T) := rfl

@[simp, grind =]
theorem memGainL2_iff (T : ℝ) (L : ℝ → Matrix (Fin m) (Fin n) ℝ) :
    MemGainL2 T L ↔
      ∀ i : Fin m, ∀ j : Fin n, MeasureTheory.MemLp (fun t ↦ L t i j) 2 (horizonMeasure T) :=
  Iff.rfl

/-- Equivalence between `MemGainL2` and Frobenius-norm `MemLp` of `L`. -/
theorem memGainL2_iff_matrix (T : ℝ) (L : ℝ → Matrix (Fin m) (Fin n) ℝ) :
    MemGainL2 T L ↔ MemLp L 2 (horizonMeasure T) := memLp_two_matrix_iff.symm

/-- The zero feedback gain matrix function belongs to `MemGainL2 T`. -/
theorem memGainL2_zero (T : ℝ) (m n : ℕ) : MemGainL2 T (0 : ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  fun _ _ ↦ MemLp.zero

/-- Closure of `MemGainL2` under matrix addition. -/
theorem MemGainL2.add {L₁ L₂ : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (h₁ : MemGainL2 T L₁) (h₂ : MemGainL2 T L₂) : MemGainL2 T (L₁ + L₂) :=
  fun i j ↦ (h₁ i j).add (h₂ i j)

/-- Closure of `MemGainL2` under matrix subtraction. -/
theorem MemGainL2.sub {L₁ L₂ : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (h₁ : MemGainL2 T L₁) (h₂ : MemGainL2 T L₂) : MemGainL2 T (L₁ - L₂) :=
  fun i j ↦ (h₁ i j).sub (h₂ i j)

/-- Closure of `MemGainL2` under scalar multiplication. -/
theorem MemGainL2.smul {L : ℝ → Matrix (Fin m) (Fin n) ℝ} (h : MemGainL2 T L) (c : ℝ) :
    MemGainL2 T (c • L) := fun i j ↦ (h i j).const_mul c

/-- Any feedback gain continuous on $[0, T]$ belongs to `MemGainL2 T`. -/
theorem ContinuousOn.memGainL2 {L : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hL : ContinuousOn L (Set.Icc 0 T)) : MemGainL2 T L :=
  fun i j ↦ memLp_two_horizonMeasure_of_continuousOn
    ((continuous_id.matrix_elem i j).comp_continuousOn hL)

/-- Every `MemGainL2 T` feedback gain is Frobenius-norm Bochner integrable on $[0, T]$. -/
theorem MemGainL2.integrableOn {L : ℝ → Matrix (Fin m) (Fin n) ℝ} (hL : MemGainL2 T L) :
    IntegrableOn L (Set.Icc 0 T) volume := by
  change Integrable L (volume.restrict (Set.Icc 0 T))
  rw [← horizonMeasure_def]
  exact ((memGainL2_iff_matrix T L).mp hL).integrable one_le_two

/-- Canonical lift of a `MemGainL2` matrix function into `FeedbackGainL2 T m n`. -/
def MemGainL2.toLp {L : ℝ → Matrix (Fin m) (Fin n) ℝ} (hL : MemGainL2 T L) :
    FeedbackGainL2 T m n :=
  ((memGainL2_iff_matrix T L).mp hL).toLp L

/-- Pointwise matrix function representative of an equivalence class in `FeedbackGainL2 T m n`. -/
def gainRep (L : FeedbackGainL2 T m n) (t : ℝ) : Matrix (Fin m) (Fin n) ℝ := L t

theorem gainRep_def (L : FeedbackGainL2 T m n) (t : ℝ) : gainRep L t = L t := rfl

@[simp, grind =]
theorem gainRep_apply (L : FeedbackGainL2 T m n) (t : ℝ) (i : Fin m) (j : Fin n) :
    gainRep L t i j = L t i j := rfl

/-- The pointwise representative `gainRep L` satisfies `MemGainL2 T`. -/
theorem memGainL2_gainRep (L : FeedbackGainL2 T m n) : MemGainL2 T (gainRep L) :=
  (memGainL2_iff_matrix T (gainRep L)).mpr (Lp.memLp L)

/-- Almost-everywhere round-trip identity `gainRep (hL.toLp) =ᵐ[horizonMeasure T] L`. -/
theorem gainRep_toLp_ae_eq {L : ℝ → Matrix (Fin m) (Fin n) ℝ} (hL : MemGainL2 T L) :
    gainRep hL.toLp =ᵐ[horizonMeasure T] L :=
  MemLp.coeFn_toLp ((memGainL2_iff_matrix T L).mp hL)

end L2ControlSpaces

/-! ### 3. Controlled Itô SDEs, Observation Filtration, and Nominal Mean ODE -/

section ControlledSDEAndNominalMean

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m p k : ℕ}

/-- Channel-wise state diffusion vector for `Fin k ⊕ Fin p`: column `j` of $G(t, x_t, u_t)$ on
`Sum.inl j` and zero on `Sum.inr _`. -/
def stateNoiseDiffCol (sde : PartiallyObservedSDE n m p k)
    (x : ℝ≥0 → Ω → Fin n → ℝ) (u : ℝ≥0 → Ω → Fin m → ℝ) :
    (Fin k ⊕ Fin p) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)
  | Sum.inl j, t, ω => WithLp.toLp 2 fun i ↦ sde.diff (t : ℝ) (x t ω) (u t ω) i j
  | Sum.inr _, _, _ => 0

@[simp, grind =]
theorem stateNoiseDiffCol_inl (sde : PartiallyObservedSDE n m p k)
    (x : ℝ≥0 → Ω → Fin n → ℝ) (u : ℝ≥0 → Ω → Fin m → ℝ) (j : Fin k) (t : ℝ≥0) (ω : Ω) :
    stateNoiseDiffCol sde x u (Sum.inl j) t ω =
      WithLp.toLp 2 fun i ↦ sde.diff (t : ℝ) (x t ω) (u t ω) i j := rfl

@[simp, grind =]
theorem stateNoiseDiffCol_inr (sde : PartiallyObservedSDE n m p k)
    (x : ℝ≥0 → Ω → Fin n → ℝ) (u : ℝ≥0 → Ω → Fin m → ℝ) (l : Fin p) (t : ℝ≥0) (ω : Ω) :
    stateNoiseDiffCol sde x u (Sum.inr l) t ω = 0 := rfl

/-- Channel-wise observation diffusion vector for `Fin k ⊕ Fin p`: zero on `Sum.inl _` and column
`l` of $H(t, x_t)$ on `Sum.inr l`. -/
def obsNoiseDiffCol (sde : PartiallyObservedSDE n m p k) (x : ℝ≥0 → Ω → Fin n → ℝ) :
    (Fin k ⊕ Fin p) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin p)
  | Sum.inl _, _, _ => 0
  | Sum.inr l, t, ω => WithLp.toLp 2 fun r ↦ sde.obsDiff (t : ℝ) (x t ω) r l

@[simp, grind =]
theorem obsNoiseDiffCol_inl (sde : PartiallyObservedSDE n m p k)
    (x : ℝ≥0 → Ω → Fin n → ℝ) (j : Fin k) (t : ℝ≥0) (ω : Ω) :
    obsNoiseDiffCol sde x (Sum.inl j) t ω = 0 := rfl

@[simp, grind =]
theorem obsNoiseDiffCol_inr (sde : PartiallyObservedSDE n m p k)
    (x : ℝ≥0 → Ω → Fin n → ℝ) (l : Fin p) (t : ℝ≥0) (ω : Ω) :
    obsNoiseDiffCol sde x (Sum.inr l) t ω =
      WithLp.toLp 2 fun r ↦ sde.obsDiff (t : ℝ) (x t ω) r l := rfl

/-- Strong $L^2$ multi-Brownian Itô solution predicate for the coupled controlled state and
observation stochastic differential equations
$$dx_t = f(t, x_t, u_t)\,dt + G(t, x_t, u_t)\,dw_t \quad (x_0 = \xi), \qquad
  dy_t = g(t, x_t)\,dt + H(t, x_t)\,dv_t \quad (y_0 = 0).$$ -/
def IsControlledPartiallyObservedSol (sde : PartiallyObservedSDE n m p k)
    (ℱ : Filtration ℝ≥0 mΩ) (W : (Fin k ⊕ Fin p) → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ c : Fin k ⊕ Fin p, IsFilteredPreBrownianReal ℱ (W c) P)
    (ξ : Ω → Fin n → ℝ) (x : ℝ≥0 → Ω → Fin n → ℝ)
    (y : ℝ≥0 → Ω → Fin p → ℝ) (u : ℝ≥0 → Ω → Fin m → ℝ) : Prop :=
  IsCrossOrthogonalBrownian ℱ W P hW ∧
    IsVectorMultiItoProcess ℱ W P hW (fun t ω ↦ WithLp.toLp 2 (x t ω))
      (fun ω ↦ WithLp.toLp 2 (ξ ω))
      (fun t ω ↦ WithLp.toLp 2 (sde.drift (t : ℝ) (x t ω) (u t ω))) (stateNoiseDiffCol sde x u) ∧
    IsVectorMultiItoProcess ℱ W P hW (fun t ω ↦ WithLp.toLp 2 (y t ω)) 0
      (fun t ω ↦ WithLp.toLp 2 (sde.obsDrift (t : ℝ) (x t ω))) (obsNoiseDiffCol sde x)

theorem isControlledPartiallyObservedSol_def (sde : PartiallyObservedSDE n m p k)
    (ℱ : Filtration ℝ≥0 mΩ) (W : (Fin k ⊕ Fin p) → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ c : Fin k ⊕ Fin p, IsFilteredPreBrownianReal ℱ (W c) P)
    (ξ : Ω → Fin n → ℝ) (x : ℝ≥0 → Ω → Fin n → ℝ)
    (y : ℝ≥0 → Ω → Fin p → ℝ) (u : ℝ≥0 → Ω → Fin m → ℝ) :
    IsControlledPartiallyObservedSol sde ℱ W P hW ξ x y u =
      (IsCrossOrthogonalBrownian ℱ W P hW ∧
        IsVectorMultiItoProcess ℱ W P hW (fun t ω ↦ WithLp.toLp 2 (x t ω))
          (fun ω ↦ WithLp.toLp 2 (ξ ω))
          (fun t ω ↦ WithLp.toLp 2 (sde.drift (t : ℝ) (x t ω) (u t ω)))
          (stateNoiseDiffCol sde x u) ∧
        IsVectorMultiItoProcess ℱ W P hW (fun t ω ↦ WithLp.toLp 2 (y t ω)) 0
          (fun t ω ↦ WithLp.toLp 2 (sde.obsDrift (t : ℝ) (x t ω)))
          (obsNoiseDiffCol sde x)) := rfl

@[simp, grind =]
theorem isControlledPartiallyObservedSol_iff (sde : PartiallyObservedSDE n m p k)
    (ℱ : Filtration ℝ≥0 mΩ) (W : (Fin k ⊕ Fin p) → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ c : Fin k ⊕ Fin p, IsFilteredPreBrownianReal ℱ (W c) P)
    (ξ : Ω → Fin n → ℝ) (x : ℝ≥0 → Ω → Fin n → ℝ)
    (y : ℝ≥0 → Ω → Fin p → ℝ) (u : ℝ≥0 → Ω → Fin m → ℝ) :
    IsControlledPartiallyObservedSol sde ℱ W P hW ξ x y u ↔
      IsCrossOrthogonalBrownian ℱ W P hW ∧
        IsVectorMultiItoProcess ℱ W P hW (fun t ω ↦ WithLp.toLp 2 (x t ω))
          (fun ω ↦ WithLp.toLp 2 (ξ ω))
          (fun t ω ↦ WithLp.toLp 2 (sde.drift (t : ℝ) (x t ω) (u t ω)))
          (stateNoiseDiffCol sde x u) ∧
        IsVectorMultiItoProcess ℱ W P hW (fun t ω ↦ WithLp.toLp 2 (y t ω)) 0
          (fun t ω ↦ WithLp.toLp 2 (sde.obsDrift (t : ℝ) (x t ω)))
          (obsNoiseDiffCol sde x) := Iff.rfl

/-- Observation-generated natural filtration $\mathcal{Y}_t = \sigma(y_s : 0 \le s \le t)$ of a
strongly measurable observation process $y : \mathbb{R}_{\ge 0} \to \Omega \to \mathbb{R}^p$. -/
def obsNaturalFiltration (y : ℝ≥0 → Ω → Fin p → ℝ)
    (hy : ∀ t : ℝ≥0, StronglyMeasurable[mΩ] (y t)) : Filtration ℝ≥0 mΩ := Filtration.natural y hy

theorem obsNaturalFiltration_def (y : ℝ≥0 → Ω → Fin p → ℝ)
    (hy : ∀ t : ℝ≥0, StronglyMeasurable[mΩ] (y t)) :
    obsNaturalFiltration y hy = Filtration.natural y hy := rfl

/-- The observation process $y$ is strongly adapted to `obsNaturalFiltration y hy`. -/
theorem stronglyAdapted_obsNaturalFiltration (y : ℝ≥0 → Ω → Fin p → ℝ)
    (hy : ∀ t : ℝ≥0, StronglyMeasurable[mΩ] (y t)) :
    StronglyAdapted (obsNaturalFiltration y hy) y := Filtration.stronglyAdapted_natural hy

/-- Admissibility (observation-adaptedness) of a control process $u$ with respect to the natural
filtration $\{\mathcal{Y}_t\}_{t \ge 0}$ generated by $y$. -/
def IsObsAdapted (y : ℝ≥0 → Ω → Fin p → ℝ) (hy : ∀ t : ℝ≥0, StronglyMeasurable[mΩ] (y t))
    (u : ℝ≥0 → Ω → Fin m → ℝ) : Prop := StronglyAdapted (obsNaturalFiltration y hy) u

theorem isObsAdapted_def (y : ℝ≥0 → Ω → Fin p → ℝ) (hy : ∀ t : ℝ≥0, StronglyMeasurable[mΩ] (y t))
    (u : ℝ≥0 → Ω → Fin m → ℝ) :
    IsObsAdapted y hy u = StronglyAdapted (obsNaturalFiltration y hy) u := rfl

@[simp, grind =]
theorem isObsAdapted_iff (y : ℝ≥0 → Ω → Fin p → ℝ) (hy : ∀ t : ℝ≥0, StronglyMeasurable[mΩ] (y t))
    (u : ℝ≥0 → Ω → Fin m → ℝ) :
    IsObsAdapted y hy u ↔ StronglyAdapted (obsNaturalFiltration y hy) u := Iff.rfl

/-- Every deterministic open-loop control is adapted to $\{\mathcal{Y}_t\}_{t \ge 0}$. -/
theorem isObsAdapted_openLoop (y : ℝ≥0 → Ω → Fin p → ℝ)
    (hy : ∀ t : ℝ≥0, StronglyMeasurable[mΩ] (y t)) (u_ol : ℝ → Fin m → ℝ) :
    IsObsAdapted y hy (fun t _ ↦ u_ol (t : ℝ)) :=
  stronglyAdapted_const' (obsNaturalFiltration y hy) fun t ↦ u_ol (t : ℝ)

/-- Carathéodory solution predicate on $[0, T]$ for the deterministic nominal mean trajectory
$\dot{m}^{\mathrm{ol}}(t) = f(t, m^{\mathrm{ol}}(t), u^{\mathrm{ol}}(t))$,
$m^{\mathrm{ol}}(0) = m_0$. -/
def IsNominalMeanTrajOn (sde : PartiallyObservedSDE n m p k) (m₀ : Fin n → ℝ)
    (u_ol : ℝ → Fin m → ℝ) (T : ℝ) (m_ol : ℝ → Fin n → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval m_ol 0 T ∧ m_ol 0 = m₀ ∧
    ∀ t ∈ Set.Icc 0 T, m_ol t = m₀ + ∫ s in (0 : ℝ)..t, sde.drift s (m_ol s) (u_ol s)

theorem isNominalMeanTrajOn_def (sde : PartiallyObservedSDE n m p k) (m₀ : Fin n → ℝ)
    (u_ol : ℝ → Fin m → ℝ) (T : ℝ) (m_ol : ℝ → Fin n → ℝ) :
    IsNominalMeanTrajOn sde m₀ u_ol T m_ol =
      (AbsolutelyContinuousOnInterval m_ol 0 T ∧ m_ol 0 = m₀ ∧
        ∀ t ∈ Set.Icc 0 T, m_ol t = m₀ + ∫ s in (0 : ℝ)..t, sde.drift s (m_ol s) (u_ol s)) := rfl

@[simp, grind =]
theorem isNominalMeanTrajOn_iff (sde : PartiallyObservedSDE n m p k) (m₀ : Fin n → ℝ)
    (u_ol : ℝ → Fin m → ℝ) (T : ℝ) (m_ol : ℝ → Fin n → ℝ) :
    IsNominalMeanTrajOn sde m₀ u_ol T m_ol ↔
      AbsolutelyContinuousOnInterval m_ol 0 T ∧ m_ol 0 = m₀ ∧
        ∀ t ∈ Set.Icc 0 T, m_ol t = m₀ + ∫ s in (0 : ℝ)..t, sde.drift s (m_ol s) (u_ol s) :=
  Iff.rfl

/-- Every nominal mean trajectory on $[0, T]$ with $0 \le T$ is continuous on $[0, T]$. -/
theorem IsNominalMeanTrajOn.continuousOn {sde : PartiallyObservedSDE n m p k} {m₀ : Fin n → ℝ}
    {u_ol : ℝ → Fin m → ℝ} {T : ℝ} {m_ol : ℝ → Fin n → ℝ} (hT : 0 ≤ T)
    (hm : IsNominalMeanTrajOn sde m₀ u_ol T m_ol) : ContinuousOn m_ol (Set.Icc 0 T) := by
  simpa only [uIcc_of_le hT] using hm.1.continuousOn

/-- Almost-everywhere differentiability of a nominal mean trajectory when the composite drift is
integrable on $[0, T]$. -/
theorem IsNominalMeanTrajOn.ae_hasDerivAt {sde : PartiallyObservedSDE n m p k} {m₀ : Fin n → ℝ}
    {u_ol : ℝ → Fin m → ℝ} {T : ℝ} {m_ol : ℝ → Fin n → ℝ} (hT : 0 ≤ T)
    (hm : IsNominalMeanTrajOn sde m₀ u_ol T m_ol)
    (hint : IntegrableOn (fun s ↦ sde.drift s (m_ol s) (u_ol s)) (Set.Icc 0 T) volume) :
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), HasDerivAt m_ol (sde.drift t (m_ol t) (u_ol t)) t :=
  ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT hint).mpr
    fun t ht ↦ by rw [hm.2.1]; exact hm.2.2 t ht).2

/-- Invariance of `IsNominalMeanTrajOn` under `horizonMeasure T`-a.e. equality of controls. -/
theorem IsNominalMeanTrajOn.congr_ae {sde : PartiallyObservedSDE n m p k} {m₀ : Fin n → ℝ}
    {u₁ u₂ : ℝ → Fin m → ℝ} {T : ℝ} {m_ol : ℝ → Fin n → ℝ}
    (hm : IsNominalMeanTrajOn sde m₀ u₁ T m_ol) (hu : u₁ =ᵐ[horizonMeasure T] u₂) :
    IsNominalMeanTrajOn sde m₀ u₂ T m_ol := by
  refine ⟨hm.1, hm.2.1, fun t ht ↦ ?_⟩
  rw [hm.2.2 t ht]
  congr 1
  have hu' : ∀ᵐ s ∂volume, s ∈ Set.Icc 0 T → u₁ s = u₂ s := by
    rw [← ae_restrict_iff' measurableSet_Icc, ← horizonMeasure_def]; exact hu
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hu'] with s hs hst
  rw [uIoc_of_le ht.1] at hst
  rw [hs ⟨hst.1.le, hst.2.trans ht.2⟩]

end ControlledSDEAndNominalMean

/-! ### 4. Fréchet Linearizations, Kalman/LQR Gains, Affine Policy, and LKF -/

section LinearizationsAndFilter

variable {n m p k : ℕ}

/-- Linearized state matrix $A(t) = \frac{\partial f}{\partial x}(t, m^{\mathrm{ol}}(t),
u^{\mathrm{ol}}(t)) \in M_{n,n}(\mathbb{R})$. -/
def linStateMat (sde : PartiallyObservedSDE n m p k)
    (m_ol : ℝ → Fin n → ℝ) (u_ol : ℝ → Fin m → ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (fderiv ℝ (fun x ↦ sde.drift t x (u_ol t)) (m_ol t)).toLinearMap.toMatrix'

theorem linStateMat_def (sde : PartiallyObservedSDE n m p k)
    (m_ol : ℝ → Fin n → ℝ) (u_ol : ℝ → Fin m → ℝ) (t : ℝ) :
    linStateMat sde m_ol u_ol t =
      (fderiv ℝ (fun x ↦ sde.drift t x (u_ol t)) (m_ol t)).toLinearMap.toMatrix' := rfl

/-- Evaluation of `linStateMat` when the partial Fréchet derivative with respect to $x$ exists. -/
theorem linStateMat_mulVec_of_hasFDerivAt (sde : PartiallyObservedSDE n m p k)
    (m_ol : ℝ → Fin n → ℝ) (u_ol : ℝ → Fin m → ℝ) (t : ℝ) {Lx : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hLx : HasFDerivAt (fun x ↦ sde.drift t x (u_ol t)) Lx (m_ol t)) (v : Fin n → ℝ) :
    linStateMat sde m_ol u_ol t *ᵥ v = Lx v := by
  rw [linStateMat_def, hLx.fderiv, LinearMap.toMatrix'_mulVec]; rfl

/-- Linearized control matrix $B(t) = \frac{\partial f}{\partial u}(t, m^{\mathrm{ol}}(t),
u^{\mathrm{ol}}(t)) \in M_{n,m}(\mathbb{R})$. -/
def linControlMat (sde : PartiallyObservedSDE n m p k)
    (m_ol : ℝ → Fin n → ℝ) (u_ol : ℝ → Fin m → ℝ) (t : ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  (fderiv ℝ (fun u ↦ sde.drift t (m_ol t) u) (u_ol t)).toLinearMap.toMatrix'

theorem linControlMat_def (sde : PartiallyObservedSDE n m p k)
    (m_ol : ℝ → Fin n → ℝ) (u_ol : ℝ → Fin m → ℝ) (t : ℝ) :
    linControlMat sde m_ol u_ol t =
      (fderiv ℝ (fun u ↦ sde.drift t (m_ol t) u) (u_ol t)).toLinearMap.toMatrix' := rfl

/-- Evaluation of `linControlMat` when the partial Fréchet derivative with respect to $u$ exists. -/
theorem linControlMat_mulVec_of_hasFDerivAt (sde : PartiallyObservedSDE n m p k)
    (m_ol : ℝ → Fin n → ℝ) (u_ol : ℝ → Fin m → ℝ) (t : ℝ) {Lu : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hLu : HasFDerivAt (fun u ↦ sde.drift t (m_ol t) u) Lu (u_ol t)) (w : Fin m → ℝ) :
    linControlMat sde m_ol u_ol t *ᵥ w = Lu w := by
  rw [linControlMat_def, hLu.fderiv, LinearMap.toMatrix'_mulVec]; rfl

/-- Linearized observation matrix $C(t) = \frac{\partial g}{\partial x}(t, m^{\mathrm{ol}}(t))
\in M_{p,n}(\mathbb{R})$. -/
def linObsMat (sde : PartiallyObservedSDE n m p k)
    (m_ol : ℝ → Fin n → ℝ) (t : ℝ) : Matrix (Fin p) (Fin n) ℝ :=
  (fderiv ℝ (fun x ↦ sde.obsDrift t x) (m_ol t)).toLinearMap.toMatrix'

theorem linObsMat_def (sde : PartiallyObservedSDE n m p k)
    (m_ol : ℝ → Fin n → ℝ) (t : ℝ) :
    linObsMat sde m_ol t =
      (fderiv ℝ (fun x ↦ sde.obsDrift t x) (m_ol t)).toLinearMap.toMatrix' := rfl

/-- Evaluation of `linObsMat` when the partial Fréchet derivative of $g(t, \cdot)$ exists. -/
theorem linObsMat_mulVec_of_hasFDerivAt (sde : PartiallyObservedSDE n m p k)
    (m_ol : ℝ → Fin n → ℝ) (t : ℝ) {Cx : (Fin n → ℝ) →L[ℝ] (Fin p → ℝ)}
    (hCx : HasFDerivAt (fun x ↦ sde.obsDrift t x) Cx (m_ol t)) (v : Fin n → ℝ) :
    linObsMat sde m_ol t *ᵥ v = Cx v := by
  rw [linObsMat_def, hCx.fderiv, LinearMap.toMatrix'_mulVec]; rfl

/-- Nominal state diffusion matrix $G(t) = G(t, m^{\mathrm{ol}}(t), u^{\mathrm{ol}}(t)) \in
M_{n,k}(\mathbb{R})$. -/
def linStateDiff (sde : PartiallyObservedSDE n m p k)
    (m_ol : ℝ → Fin n → ℝ) (u_ol : ℝ → Fin m → ℝ) (t : ℝ) : Matrix (Fin n) (Fin k) ℝ :=
  sde.diff t (m_ol t) (u_ol t)

theorem linStateDiff_def (sde : PartiallyObservedSDE n m p k)
    (m_ol : ℝ → Fin n → ℝ) (u_ol : ℝ → Fin m → ℝ) (t : ℝ) :
    linStateDiff sde m_ol u_ol t = sde.diff t (m_ol t) (u_ol t) := rfl

@[simp, grind =]
theorem linStateDiff_apply (sde : PartiallyObservedSDE n m p k)
    (m_ol : ℝ → Fin n → ℝ) (u_ol : ℝ → Fin m → ℝ) (t : ℝ) (i : Fin n) (j : Fin k) :
    linStateDiff sde m_ol u_ol t i j = sde.diff t (m_ol t) (u_ol t) i j := rfl

/-- Nominal observation diffusion matrix $H(t) = H(t, m^{\mathrm{ol}}(t)) \in
M_{p,p}(\mathbb{R})$. -/
def linObsDiff (sde : PartiallyObservedSDE n m p k)
    (m_ol : ℝ → Fin n → ℝ) (t : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  sde.obsDiff t (m_ol t)

theorem linObsDiff_def (sde : PartiallyObservedSDE n m p k) (m_ol : ℝ → Fin n → ℝ) (t : ℝ) :
    linObsDiff sde m_ol t = sde.obsDiff t (m_ol t) := rfl

@[simp, grind =]
theorem linObsDiff_apply (sde : PartiallyObservedSDE n m p k)
    (m_ol : ℝ → Fin n → ℝ) (t : ℝ) (i j : Fin p) :
    linObsDiff sde m_ol t i j = sde.obsDiff t (m_ol t) i j := rfl

/-- Continuous-time Kalman-Bucy filter gain
$K = P C^\top (H H^\top)^{-1} \in M_{n,p}(\mathbb{R})$. -/
def kalmanGain (P : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (H : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  P * Cᵀ * (H * Hᵀ)⁻¹

theorem kalmanGain_def (P : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (H : Matrix (Fin p) (Fin p) ℝ) : kalmanGain P C H = P * Cᵀ * (H * Hᵀ)⁻¹ := rfl

@[simp, grind =]
theorem kalmanGain_apply (P : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (H : Matrix (Fin p) (Fin p) ℝ) (i : Fin n) (j : Fin p) :
    kalmanGain P C H i j = (P * Cᵀ * (H * Hᵀ)⁻¹) i j := rfl

private lemma isSymm_inv_mul_transpose_self (H : Matrix (Fin p) (Fin p) ℝ) :
    ((H * Hᵀ)⁻¹).IsSymm := by
  have hsymm : (H * Hᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hsymm.eq]

/-- Right-inverse cancellation $K (H H^\top) = P C^\top$ when $H$ is invertible. -/
theorem kalmanGain_mul_obsCov {P : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {H : Matrix (Fin p) (Fin p) ℝ} (hH : IsUnit H) :
    kalmanGain P C H * (H * Hᵀ) = P * Cᵀ := by
  have hdetH : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH
  have hHH : IsUnit (H * Hᵀ).det := by
    rw [Matrix.det_mul, Matrix.det_transpose]; exact hdetH.mul hdetH
  rw [kalmanGain_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hHH, Matrix.mul_one]

/-- Cross-term identity $P C^\top K^\top = P C^\top (H H^\top)^{-1} C P$ when $P$ is symmetric. -/
theorem mul_transpose_kalmanGain {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (C : Matrix (Fin p) (Fin n) ℝ) (H : Matrix (Fin p) (Fin p) ℝ) :
    P * Cᵀ * (kalmanGain P C H)ᵀ = P * Cᵀ * (H * Hᵀ)⁻¹ * C * P := by
  rw [kalmanGain_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hP.eq, (isSymm_inv_mul_transpose_self H).eq]; simp only [Matrix.mul_assoc]

/-- Quadratic Kalman gain identity $K (H H^\top) K^\top = P C^\top (H H^\top)^{-1} C P$ when $P$
is symmetric and $H$ is invertible. -/
theorem kalmanGain_mul_obsCov_mul_transpose {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (C : Matrix (Fin p) (Fin n) ℝ) {H : Matrix (Fin p) (Fin p) ℝ} (hH : IsUnit H) :
    kalmanGain P C H * (H * Hᵀ) * (kalmanGain P C H)ᵀ = P * Cᵀ * (H * Hᵀ)⁻¹ * C * P := by
  rw [kalmanGain_mul_obsCov hH, mul_transpose_kalmanGain hP]

/-- Continuous-time optimal linear-quadratic feedback gain
$L^{\mathrm{ol}} = R^{-1} B^\top S \in M_{m,n}(\mathbb{R})$. -/
def optimalControlGain (R : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ := R⁻¹ * Bᵀ * S

theorem optimalControlGain_def (R : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) : optimalControlGain R B S = R⁻¹ * Bᵀ * S := rfl

@[simp, grind =]
theorem optimalControlGain_apply (R : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    optimalControlGain R B S i j = (R⁻¹ * Bᵀ * S) i j := rfl

/-- Left multiplication by $R$ cancels $R^{-1}$ in `optimalControlGain` when $R$ is positive
definite: $R L^{\mathrm{ol}} = B^\top S$. -/
theorem mul_optimalControlGain {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    (B : Matrix (Fin n) (Fin m) ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    R * optimalControlGain R B S = Bᵀ * S := by
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  rw [optimalControlGain_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- Quadratic LQR gain identity $(L^{\mathrm{ol}})^\top R L^{\mathrm{ol}} = S B R^{-1} B^\top S$
when $S$ is symmetric and $R$ is positive definite. -/
theorem transpose_optimalControlGain_mul_mul {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    (B : Matrix (Fin n) (Fin m) ℝ) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) :
    (optimalControlGain R B S)ᵀ * R * optimalControlGain R B S = S * B * R⁻¹ * Bᵀ * S := by
  have hR_symm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR.isHermitian
  have hRinv_symm : (R⁻¹).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hR_symm.eq]
  rw [Matrix.mul_assoc, mul_optimalControlGain hR, optimalControlGain_def,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS.eq, hRinv_symm.eq]
  simp only [Matrix.mul_assoc]

/-- Affine feedforward-feedback control policy
$\pi(u^{\mathrm{ol}}, L)_t(\omega) = u^{\mathrm{ol}}(t) + L(t)(\hat{x}_t(\omega) -
m^{\mathrm{ol}}(t))$. -/
def affineControlLaw {Ω : Type*} (u_ol : ℝ → Fin m → ℝ) (L : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (m_ol : ℝ → Fin n → ℝ) (xhat : ℝ → Ω → Fin n → ℝ) (t : ℝ) (ω : Ω) : Fin m → ℝ :=
  u_ol t + L t *ᵥ (xhat t ω - m_ol t)

theorem affineControlLaw_def {Ω : Type*} (u_ol : ℝ → Fin m → ℝ)
    (L : ℝ → Matrix (Fin m) (Fin n) ℝ) (m_ol : ℝ → Fin n → ℝ)
    (xhat : ℝ → Ω → Fin n → ℝ) (t : ℝ) (ω : Ω) :
    affineControlLaw u_ol L m_ol xhat t ω = u_ol t + L t *ᵥ (xhat t ω - m_ol t) := rfl

@[simp, grind =]
theorem affineControlLaw_apply {Ω : Type*} (u_ol : ℝ → Fin m → ℝ)
    (L : ℝ → Matrix (Fin m) (Fin n) ℝ) (m_ol : ℝ → Fin n → ℝ)
    (xhat : ℝ → Ω → Fin n → ℝ) (t : ℝ) (ω : Ω) (j : Fin m) :
    affineControlLaw u_ol L m_ol xhat t ω j = u_ol t j + (L t *ᵥ (xhat t ω - m_ol t)) j := rfl

@[simp]
theorem affineControlLaw_at_nominal {Ω : Type*} (u_ol : ℝ → Fin m → ℝ)
    (L : ℝ → Matrix (Fin m) (Fin n) ℝ) (m_ol : ℝ → Fin n → ℝ) (t : ℝ) (ω : Ω) :
    affineControlLaw u_ol L m_ol (fun s _ ↦ m_ol s) t ω = u_ol t := by simp [affineControlLaw_def]

/-- Channel-wise diffusion vector of the linearized Kalman filter: zero on `Sum.inl _` and column
`l` of $K(t) H(t, x_t)$ on `Sum.inr l`. -/
def lkfNoiseDiffCol {Ω : Type*} (sde : PartiallyObservedSDE n m p k)
    (K : ℝ → Matrix (Fin n) (Fin p) ℝ) (x : ℝ≥0 → Ω → Fin n → ℝ) :
    (Fin k ⊕ Fin p) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)
  | Sum.inl _, _, _ => 0
  | Sum.inr l, t, ω => WithLp.toLp 2 fun i ↦ (K (t : ℝ) * sde.obsDiff (t : ℝ) (x t ω)) i l

@[simp, grind =]
theorem lkfNoiseDiffCol_inl {Ω : Type*} (sde : PartiallyObservedSDE n m p k)
    (K : ℝ → Matrix (Fin n) (Fin p) ℝ) (x : ℝ≥0 → Ω → Fin n → ℝ) (j : Fin k) (t : ℝ≥0) (ω : Ω) :
    lkfNoiseDiffCol sde K x (Sum.inl j) t ω = 0 := rfl

@[simp, grind =]
theorem lkfNoiseDiffCol_inr {Ω : Type*} (sde : PartiallyObservedSDE n m p k)
    (K : ℝ → Matrix (Fin n) (Fin p) ℝ) (x : ℝ≥0 → Ω → Fin n → ℝ) (l : Fin p) (t : ℝ≥0) (ω : Ω) :
    lkfNoiseDiffCol sde K x (Sum.inr l) t ω =
      WithLp.toLp 2 fun i ↦ (K (t : ℝ) * sde.obsDiff (t : ℝ) (x t ω)) i l := rfl

/-- Strong $L^2$ multi-Brownian Itô solution predicate for the linearized Kalman filter
$$d\hat{x}_t = \bigl(f(t, \hat{x}_t, u_t) + K(t)(g(t, x_t) - g(t, \hat{x}_t))\bigr)\,dt
  + K(t)\,H(t, x_t)\,dv_t, \qquad \hat{x}_0 = \mathbb{E}[\xi].$$ -/
def IsLinearizedKalmanFilter {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (sde : PartiallyObservedSDE n m p k)
    (ℱ : Filtration ℝ≥0 mΩ) (W : (Fin k ⊕ Fin p) → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ c : Fin k ⊕ Fin p, IsFilteredPreBrownianReal ℱ (W c) P)
    (K : ℝ → Matrix (Fin n) (Fin p) ℝ) (ξ : Ω → Fin n → ℝ) (x : ℝ≥0 → Ω → Fin n → ℝ)
    (u : ℝ≥0 → Ω → Fin m → ℝ) (xhat : ℝ≥0 → Ω → Fin n → ℝ) : Prop :=
  IsVectorMultiItoProcess ℱ W P hW (fun t ω ↦ WithLp.toLp 2 (xhat t ω))
    (fun _ ↦ WithLp.toLp 2 (ProbabilityTheory.vecMean P ξ))
    (fun t ω ↦ WithLp.toLp 2 (sde.drift (t : ℝ) (xhat t ω) (u t ω) +
      K (t : ℝ) *ᵥ (sde.obsDrift (t : ℝ) (x t ω) - sde.obsDrift (t : ℝ) (xhat t ω))))
    (lkfNoiseDiffCol sde K x)

theorem isLinearizedKalmanFilter_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (sde : PartiallyObservedSDE n m p k)
    (ℱ : Filtration ℝ≥0 mΩ) (W : (Fin k ⊕ Fin p) → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ c : Fin k ⊕ Fin p, IsFilteredPreBrownianReal ℱ (W c) P)
    (K : ℝ → Matrix (Fin n) (Fin p) ℝ) (ξ : Ω → Fin n → ℝ) (x : ℝ≥0 → Ω → Fin n → ℝ)
    (u : ℝ≥0 → Ω → Fin m → ℝ) (xhat : ℝ≥0 → Ω → Fin n → ℝ) :
    IsLinearizedKalmanFilter sde ℱ W P hW K ξ x u xhat =
      IsVectorMultiItoProcess ℱ W P hW (fun t ω ↦ WithLp.toLp 2 (xhat t ω))
        (fun _ ↦ WithLp.toLp 2 (ProbabilityTheory.vecMean P ξ))
        (fun t ω ↦ WithLp.toLp 2 (sde.drift (t : ℝ) (xhat t ω) (u t ω) +
          K (t : ℝ) *ᵥ (sde.obsDrift (t : ℝ) (x t ω) - sde.obsDrift (t : ℝ) (xhat t ω))))
        (lkfNoiseDiffCol sde K x) := rfl

@[simp, grind =]
theorem isLinearizedKalmanFilter_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (sde : PartiallyObservedSDE n m p k)
    (ℱ : Filtration ℝ≥0 mΩ) (W : (Fin k ⊕ Fin p) → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ c : Fin k ⊕ Fin p, IsFilteredPreBrownianReal ℱ (W c) P)
    (K : ℝ → Matrix (Fin n) (Fin p) ℝ) (ξ : Ω → Fin n → ℝ) (x : ℝ≥0 → Ω → Fin n → ℝ)
    (u : ℝ≥0 → Ω → Fin m → ℝ) (xhat : ℝ≥0 → Ω → Fin n → ℝ) :
    IsLinearizedKalmanFilter sde ℱ W P hW K ξ x u xhat ↔
      IsVectorMultiItoProcess ℱ W P hW (fun t ω ↦ WithLp.toLp 2 (xhat t ω))
        (fun _ ↦ WithLp.toLp 2 (ProbabilityTheory.vecMean P ξ))
        (fun t ω ↦ WithLp.toLp 2 (sde.drift (t : ℝ) (xhat t ω) (u t ω) +
          K (t : ℝ) *ᵥ (sde.obsDrift (t : ℝ) (x t ω) - sde.obsDrift (t : ℝ) (xhat t ω))))
        (lkfNoiseDiffCol sde K x) := Iff.rfl

/-- Restricted class $\mathcal{U} = \{\pi(u^{\mathrm{ol}}, L) : u^{\mathrm{ol}} \in \mathcal{L}^2,\;
L \in \mathcal{L}_M^2\}$ of stochastic controls parameterized by $(\mathcal{L}^2,
\mathcal{L}_M^2)$. -/
def restrictedControlSet {ControlProc : Type*} (T : ℝ) (m n : ℕ)
    (π : OpenLoopControlL2 T m → FeedbackGainL2 T m n → ControlProc) : Set ControlProc :=
  {u | ∃ (u_ol : OpenLoopControlL2 T m) (L : FeedbackGainL2 T m n), u = π u_ol L}

theorem restrictedControlSet_def {ControlProc : Type*} (T : ℝ) (m n : ℕ)
    (π : OpenLoopControlL2 T m → FeedbackGainL2 T m n → ControlProc) :
    restrictedControlSet T m n π =
      {u | ∃ (u_ol : OpenLoopControlL2 T m) (L : FeedbackGainL2 T m n), u = π u_ol L} := rfl

@[simp, grind =]
theorem mem_restrictedControlSet_iff {ControlProc : Type*} (T : ℝ) (m n : ℕ)
    (π : OpenLoopControlL2 T m → FeedbackGainL2 T m n → ControlProc) (u : ControlProc) :
    u ∈ restrictedControlSet T m n π ↔
      ∃ (u_ol : OpenLoopControlL2 T m) (L : FeedbackGainL2 T m n), u = π u_ol L := Iff.rfl

/-- Nonemptiness of `restrictedControlSet T m n π` (witnessed by $(0, 0)$). -/
theorem restrictedControlSet_nonempty {ControlProc : Type*} (T : ℝ) (m n : ℕ)
    (π : OpenLoopControlL2 T m → FeedbackGainL2 T m n → ControlProc) :
    (restrictedControlSet T m n π).Nonempty := ⟨π 0 0, 0, 0, rfl⟩

/-- Image identity $J_{\mathrm{stoch}}(\mathcal{U}) = \mathrm{range}((u^{\mathrm{ol}}, L) \mapsto
J_{\mathrm{stoch}}(\pi(u^{\mathrm{ol}}, L)))$. -/
theorem image_restrictedControlSet_eq_range {ControlProc β : Type*} (T : ℝ) (m n : ℕ)
    (π : OpenLoopControlL2 T m → FeedbackGainL2 T m n → ControlProc)
    (J_stoch : ControlProc → β) :
    J_stoch '' restrictedControlSet T m n π =
      Set.range (fun p : OpenLoopControlL2 T m × FeedbackGainL2 T m n ↦ J_stoch (π p.1 p.2)) := by
  ext y; simp only [Set.mem_image, mem_restrictedControlSet_iff, Set.mem_range, Prod.exists]
  exact ⟨by rintro ⟨_, ⟨u_ol, L, rfl⟩, rfl⟩; exact ⟨u_ol, L, rfl⟩,
    by rintro ⟨u_ol, L, rfl⟩; exact ⟨π u_ol L, ⟨u_ol, L, rfl⟩, rfl⟩⟩

/-- Restricted stochastic optimal control identity in `sInf` form:
$\inf_{u \in \mathcal{U}} \mathbb{J}(u) = \inf_{(u^{\mathrm{ol}}, L) \in \mathcal{L}^2 \times
\mathcal{L}_M^2} \mathbb{J}(\pi(u^{\mathrm{ol}}, L))$. -/
theorem sInf_image_restrictedControlSet_eq {ControlProc : Type*} (T : ℝ) (m n : ℕ)
    (π : OpenLoopControlL2 T m → FeedbackGainL2 T m n → ControlProc)
    (J_stoch : ControlProc → ℝ) :
    sInf (J_stoch '' restrictedControlSet T m n π) =
      sInf (Set.range fun p : OpenLoopControlL2 T m × FeedbackGainL2 T m n ↦
        J_stoch (π p.1 p.2)) := by rw [image_restrictedControlSet_eq_range]

/-- Restricted stochastic optimal control identity in subtype `iInf` form:
$\inf_{u : \mathcal{U}} \mathbb{J}(u) = \inf_{p \in \mathcal{L}^2 \times \mathcal{L}_M^2}
\mathbb{J}(\pi(p_1, p_2))$. -/
theorem iInf_restrictedControlSet_eq {ControlProc : Type*} (T : ℝ) (m n : ℕ)
    (π : OpenLoopControlL2 T m → FeedbackGainL2 T m n → ControlProc)
    (J_stoch : ControlProc → ℝ) :
    (⨅ u : restrictedControlSet T m n π, J_stoch u.1) =
      ⨅ p : OpenLoopControlL2 T m × FeedbackGainL2 T m n, J_stoch (π p.1 p.2) := by
  rw [← sInf_range, ← sInf_range]; congr 1; rw [← image_restrictedControlSet_eq_range]
  ext y; simp only [Set.mem_range, Subtype.exists, Set.mem_image, exists_prop]

end LinearizationsAndFilter

/-! ### 5. Exact Quadratic Moment Representation of $\mathcal{J}(u^{\mathrm{ol}}, L)$ -/

section QuadraticMomentRepresentation

variable {n m : ℕ}

/-- Exact mean-covariance representation of the expected Bolza cost
$\mathcal{J}(u^{\mathrm{ol}}, L) = \mathbb{E}[J(\pi(u^{\mathrm{ol}}, L))]$ under Hypothesis
$(H)$. -/
def quadraticMomentCost (cost : QuadraticBolzaCost n m) (T : ℝ)
    (u_ol : ℝ → Fin m → ℝ) (L : ℝ → Matrix (Fin m) (Fin n) ℝ) (m_ol : ℝ → Fin n → ℝ)
    (m_x m_xhat : ℝ → Fin n → ℝ)
    (cov_x cov_xhat : ℝ → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  m_x T ⬝ᵥ (cost.Q_ψ *ᵥ m_x T) + cost.q_ψ ⬝ᵥ m_x T + (cost.Q_ψ * cov_x T).trace +
    ∫ t in (0 : ℝ)..T,
      ((u_ol t + L t *ᵥ (m_xhat t - m_ol t)) ⬝ᵥ
          (cost.R t *ᵥ (u_ol t + L t *ᵥ (m_xhat t - m_ol t))) +
        ((L t)ᵀ * cost.R t * L t * cov_xhat t).trace +
        m_x t ⬝ᵥ (cost.Q t *ᵥ m_x t) + (cost.Q t * cov_x t).trace +
        cost.q t ⬝ᵥ m_x t + cost.r t ⬝ᵥ u_ol t +
        cost.r t ⬝ᵥ (L t *ᵥ (m_xhat t - m_ol t)))

theorem quadraticMomentCost_def (cost : QuadraticBolzaCost n m) (T : ℝ)
    (u_ol : ℝ → Fin m → ℝ) (L : ℝ → Matrix (Fin m) (Fin n) ℝ) (m_ol : ℝ → Fin n → ℝ)
    (m_x m_xhat : ℝ → Fin n → ℝ)
    (cov_x cov_xhat : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    quadraticMomentCost cost T u_ol L m_ol m_x m_xhat cov_x cov_xhat =
      m_x T ⬝ᵥ (cost.Q_ψ *ᵥ m_x T) + cost.q_ψ ⬝ᵥ m_x T + (cost.Q_ψ * cov_x T).trace +
        ∫ t in (0 : ℝ)..T,
          ((u_ol t + L t *ᵥ (m_xhat t - m_ol t)) ⬝ᵥ
              (cost.R t *ᵥ (u_ol t + L t *ᵥ (m_xhat t - m_ol t))) +
            ((L t)ᵀ * cost.R t * L t * cov_xhat t).trace +
            m_x t ⬝ᵥ (cost.Q t *ᵥ m_x t) + (cost.Q t * cov_x t).trace +
            cost.q t ⬝ᵥ m_x t + cost.r t ⬝ᵥ u_ol t +
            cost.r t ⬝ᵥ (L t *ᵥ (m_xhat t - m_ol t))) := rfl

section MomentProofHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma integral_dotProduct_const_left {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {X : Ω → ι → ℝ} (hX : ∀ i, Integrable (fun ω ↦ X ω i) P) :
    ∫ ω, c ⬝ᵥ X ω ∂P = c ⬝ᵥ ProbabilityTheory.vecMean P X := by
  have hpt : (fun ω ↦ c ⬝ᵥ X ω) = fun ω ↦ ∑ i : ι, c i * X ω i := funext fun _ ↦ rfl
  rw [hpt, integral_finsetSum Finset.univ fun i _ ↦ (hX i).const_mul (c i)]
  simp only [dotProduct, ProbabilityTheory.vecMean_apply]
  exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul (c i) _

private lemma pointwise_affineControlLaw_moment [IsProbabilityMeasure P]
    (R : Matrix (Fin m) (Fin m) ℝ) (r : Fin m → ℝ)
    (u_ol_t : Fin m → ℝ) (L_t : Matrix (Fin m) (Fin n) ℝ) (m_ol_t : Fin n → ℝ)
    {Xhat : Ω → Fin n → ℝ} (hXhat : ∀ i, MemLp (fun ω ↦ Xhat ω i) 2 P) :
    (∫ ω, ((u_ol_t + L_t *ᵥ (Xhat ω - m_ol_t)) ⬝ᵥ
        (R *ᵥ (u_ol_t + L_t *ᵥ (Xhat ω - m_ol_t)))) ∂P =
      (u_ol_t + L_t *ᵥ (ProbabilityTheory.vecMean P Xhat - m_ol_t)) ⬝ᵥ
        (R *ᵥ (u_ol_t + L_t *ᵥ (ProbabilityTheory.vecMean P Xhat - m_ol_t))) +
      (L_tᵀ * R * L_t * ProbabilityTheory.vecCov P Xhat).trace) ∧
    (∫ ω, r ⬝ᵥ (u_ol_t + L_t *ᵥ (Xhat ω - m_ol_t)) ∂P =
      r ⬝ᵥ u_ol_t + r ⬝ᵥ (L_t *ᵥ (ProbabilityTheory.vecMean P Xhat - m_ol_t))) := by
  have hXhat_int : ∀ i, Integrable (fun ω ↦ Xhat ω i) P := fun i ↦ (hXhat i).integrable one_le_two
  let U : Ω → Fin m → ℝ := fun ω ↦ u_ol_t + L_t *ᵥ (Xhat ω - m_ol_t)
  have hsub_lp : ∀ i, MemLp (fun ω ↦ (Xhat ω - m_ol_t) i) 2 P :=
    fun i ↦ (hXhat i).sub (memLp_const (m_ol_t i))
  have hmul_lp : ∀ j, MemLp (fun ω ↦ (L_t *ᵥ (Xhat ω - m_ol_t)) j) 2 P :=
    ProbabilityTheory.memLp_mulVec L_t hsub_lp
  have hU_lp : ∀ j, MemLp (fun ω ↦ U ω j) 2 P := fun j ↦ (memLp_const (u_ol_t j)).add (hmul_lp j)
  have hU_mean : ProbabilityTheory.vecMean P U =
      u_ol_t + L_t *ᵥ (ProbabilityTheory.vecMean P Xhat - m_ol_t) := by
    have hm1 : ProbabilityTheory.vecMean P (fun ω ↦ Xhat ω - m_ol_t) =
        ProbabilityTheory.vecMean P Xhat - m_ol_t := by
      rw [ProbabilityTheory.vecMean_sub hXhat_int (fun i ↦ integrable_const (m_ol_t i)),
        ProbabilityTheory.vecMean_const]
    have hm2 : ProbabilityTheory.vecMean P (fun ω ↦ L_t *ᵥ (Xhat ω - m_ol_t)) =
        L_t *ᵥ (ProbabilityTheory.vecMean P Xhat - m_ol_t) := by
      rw [ProbabilityTheory.vecMean_mulVec L_t fun i ↦ (hsub_lp i).integrable one_le_two, hm1]
    rw [ProbabilityTheory.vecMean_add (fun j ↦ integrable_const (u_ol_t j))
      (fun j ↦ (hmul_lp j).integrable one_le_two), ProbabilityTheory.vecMean_const, hm2]
  have hU_cov : ProbabilityTheory.vecCov P U =
      L_t * ProbabilityTheory.vecCov P Xhat * L_tᵀ := by
    have hcomm : U = fun ω ↦ (L_t *ᵥ (Xhat ω - m_ol_t)) + u_ol_t := funext fun _ ↦ add_comm _ _
    rw [hcomm, ProbabilityTheory.vecCov_add_const (fun j ↦ (hmul_lp j).integrable one_le_two),
      ProbabilityTheory.vecCov_mulVec L_t hsub_lp, ProbabilityTheory.vecCov_sub_const hXhat_int]
  refine ⟨?_, ?_⟩
  · rw [ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_add R hU_lp, hU_mean, hU_cov]
    have htr : (R * (L_t * ProbabilityTheory.vecCov P Xhat * L_tᵀ)).trace =
        (L_tᵀ * R * L_t * ProbabilityTheory.vecCov P Xhat).trace := by
      calc (R * (L_t * ProbabilityTheory.vecCov P Xhat * L_tᵀ)).trace
          = (R * (L_t * ProbabilityTheory.vecCov P Xhat) * L_tᵀ).trace := by
              simp only [Matrix.mul_assoc]
        _ = (L_tᵀ * R * (L_t * ProbabilityTheory.vecCov P Xhat)).trace :=
              Matrix.trace_mul_cycle R (L_t * ProbabilityTheory.vecCov P Xhat) L_tᵀ
        _ = (L_tᵀ * R * L_t * ProbabilityTheory.vecCov P Xhat).trace := by
              simp only [Matrix.mul_assoc]
    rw [htr, add_comm]
  · rw [integral_dotProduct_const_left r fun j ↦ (hU_lp j).integrable one_le_two,
      hU_mean, dotProduct_add]

private lemma integrable_quadForm_prod {ι : Type*} [Fintype ι] {T : ℝ}
    {M : ℝ → Matrix ι ι ℝ} (hM : ContinuousOn M (Set.Icc 0 T)) {Z : ℝ → Ω → ι → ℝ}
    (hZ : ∀ i, MemLp (fun p : ℝ × Ω ↦ Z p.1 p.2 i) 2 ((horizonMeasure T).prod P)) :
    Integrable (fun p : ℝ × Ω ↦ Z p.1 p.2 ⬝ᵥ (M p.1 *ᵥ Z p.1 p.2))
      ((horizonMeasure T).prod P) := by
  have hpt : (fun p : ℝ × Ω ↦ Z p.1 p.2 ⬝ᵥ (M p.1 *ᵥ Z p.1 p.2)) =
      fun p ↦ ∑ i : ι, ∑ j : ι, M p.1 i j * (Z p.1 p.2 i * Z p.1 p.2 j) := by
    ext p; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt]
  refine integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ ?_
  have hZZ : Integrable (fun p : ℝ × Ω ↦ Z p.1 p.2 i * Z p.1 p.2 j) ((horizonMeasure T).prod P) :=
    (hZ i).integrable_mul (hZ j)
  have hMij_cont : ContinuousOn (fun t ↦ M t i j) (Set.Icc 0 T) :=
    (continuous_id.matrix_elem i j).comp_continuousOn hM
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hMij_cont
  have hMij_meas : AEStronglyMeasurable (fun p : ℝ × Ω ↦ M p.1 i j)
      ((horizonMeasure T).prod P) := by
    have hm1 : AEStronglyMeasurable (fun t ↦ M t i j) (horizonMeasure T) := by
      rw [horizonMeasure_def]; exact hMij_cont.aestronglyMeasurable measurableSet_Icc
    exact hm1.comp_fst
  have hfst_mem : ∀ᵐ p : ℝ × Ω ∂((horizonMeasure T).prod P), p.1 ∈ Set.Icc 0 T := by
    have ht_mem : ∀ᵐ t ∂(horizonMeasure T), t ∈ Set.Icc 0 T := by
      rw [horizonMeasure_def]; exact ae_restrict_mem measurableSet_Icc
    exact Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually ht_mem
  refine (hZZ.norm.const_mul (max B 0)).mono' (hMij_meas.mul hZZ.aestronglyMeasurable) ?_
  filter_upwards [hfst_mem] with p hp
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hB p.1 hp).trans (le_max_left B 0)) (norm_nonneg _)

private lemma integrable_linearForm_prod {ι : Type*} [Fintype ι] {T : ℝ} [IsFiniteMeasure P]
    {v : ℝ → ι → ℝ} (hv : ContinuousOn v (Set.Icc 0 T)) {Z : ℝ → Ω → ι → ℝ}
    (hZ : ∀ i, MemLp (fun p : ℝ × Ω ↦ Z p.1 p.2 i) 2 ((horizonMeasure T).prod P)) :
    Integrable (fun p : ℝ × Ω ↦ v p.1 ⬝ᵥ Z p.1 p.2) ((horizonMeasure T).prod P) := by
  have hpt : (fun p : ℝ × Ω ↦ v p.1 ⬝ᵥ Z p.1 p.2) = fun p ↦ ∑ i : ι, v p.1 i * Z p.1 p.2 i :=
    funext fun _ ↦ rfl
  rw [hpt]
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  exact ((memLp_two_horizonMeasure_of_continuousOn
    ((continuous_apply i).comp_continuousOn hv)).comp_fst P).integrable_mul (hZ i)

end MomentProofHelpers

/-- Sufficient condition for product-measure $L^2([0, T] \times \Omega)$ integrability of
`affineControlLaw u_ol L m_ol xhat`: when $u^{\mathrm{ol}} \in \mathcal{L}^2([0, T])$,
$L \in \mathcal{L}_M^2([0, T])$, $m^{\mathrm{ol}}$ is continuous on $[0, T]$, $\hat{x}$ is
a.e. strongly measurable on $[0, T] \times \Omega$, and its coordinatewise second moments are
uniformly bounded on $[0, T]$, the affine control process belongs coordinatewise to
$L^2(\text{`horizonMeasure` } T \times P)$. -/
theorem memLp_affineControlLaw_of_bddSecondMoment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℝ}
    {u_ol : ℝ → Fin m → ℝ} (hu : MemOpenLoopL2 T u_ol)
    {L : ℝ → Matrix (Fin m) (Fin n) ℝ} (hL : MemGainL2 T L)
    {m_ol : ℝ → Fin n → ℝ} (hm_ol : ContinuousOn m_ol (Set.Icc 0 T))
    {xhat : ℝ → Ω → Fin n → ℝ}
    (hxhat_meas : ∀ i : Fin n,
      AEStronglyMeasurable (fun p : ℝ × Ω ↦ xhat p.1 p.2 i) ((horizonMeasure T).prod P))
    (C : ℝ) (hxhat_bdd : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin n,
      Integrable (fun ω ↦ (xhat t ω i) ^ 2) P ∧ ∫ ω, (xhat t ω i) ^ 2 ∂P ≤ C) :
    ∀ j : Fin m, MemLp (fun p : ℝ × Ω ↦ affineControlLaw u_ol L m_ol xhat p.1 p.2 j) 2
      ((horizonMeasure T).prod P) := by
  intro j
  have hu_j : MemLp (fun p : ℝ × Ω ↦ u_ol p.1 j) 2 ((horizonMeasure T).prod P) :=
    (hu j).comp_fst P
  suffices hfb : MemLp (fun p : ℝ × Ω ↦ (L p.1 *ᵥ (xhat p.1 p.2 - m_ol p.1)) j) 2
      ((horizonMeasure T).prod P) from hu_j.add hfb
  have hrew : (fun p : ℝ × Ω ↦ (L p.1 *ᵥ (xhat p.1 p.2 - m_ol p.1)) j) =
      fun p ↦ ∑ i : Fin n, (L p.1 j i * xhat p.1 p.2 i - L p.1 j i * m_ol p.1 i) := by
    ext p; simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [hrew]
  refine memLp_finsetSum Finset.univ fun i _ ↦ ?_
  have hLm : MemLp (fun p : ℝ × Ω ↦ L p.1 j i * m_ol p.1 i) 2 ((horizonMeasure T).prod P) := by
    obtain ⟨Bm, hBm⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuous_apply i).comp_continuousOn hm_ol)
    have hm_meas : AEStronglyMeasurable (fun t ↦ m_ol t i) (horizonMeasure T) := by
      rw [horizonMeasure_def]
      exact ((continuous_apply i).comp_continuousOn hm_ol).aestronglyMeasurable measurableSet_Icc
    have h1 : MemLp (fun t ↦ L t j i * m_ol t i) 2 (horizonMeasure T) := by
      refine ((hL j i).const_mul (max Bm 0)).mono ((hL j i).aestronglyMeasurable.mul hm_meas) ?_
      rw [horizonMeasure_def]
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [norm_mul, norm_mul, mul_comm (‖max Bm 0‖)]
      exact mul_le_mul_of_nonneg_left ((hBm t ht).trans ((le_max_left Bm 0).trans (le_abs_self _)))
        (norm_nonneg _)
    exact h1.comp_fst P
  suffices hLx : MemLp (fun p : ℝ × Ω ↦ L p.1 j i * xhat p.1 p.2 i) 2
      ((horizonMeasure T).prod P) from hLx.sub hLm
  have haesm : AEStronglyMeasurable (fun p : ℝ × Ω ↦ L p.1 j i * xhat p.1 p.2 i)
      ((horizonMeasure T).prod P) := (hL j i).aestronglyMeasurable.comp_fst.mul (hxhat_meas i)
  have haesm_sq : AEStronglyMeasurable (fun p : ℝ × Ω ↦ (L p.1 j i * xhat p.1 p.2 i) ^ 2)
      ((horizonMeasure T).prod P) := (continuous_pow 2).comp_aestronglyMeasurable haesm
  refine (memLp_two_iff_integrable_sq haesm).mpr ?_
  rw [integrable_prod_iff haesm_sq]
  have ht_mem : ∀ᵐ t ∂(horizonMeasure T), t ∈ Set.Icc 0 T := by
    rw [horizonMeasure_def]; exact ae_restrict_mem measurableSet_Icc
  refine ⟨?_, ?_⟩
  · filter_upwards [ht_mem] with t ht
    have hpt : (fun ω ↦ (L t j i * xhat t ω i) ^ 2) = fun ω ↦ (L t j i) ^ 2 * (xhat t ω i) ^ 2 :=
      funext fun _ ↦ by ring
    rw [hpt]; exact (hxhat_bdd t ht i).1.const_mul ((L t j i) ^ 2)
  · refine ((hL j i).integrable_sq.mul_const (max C 0)).mono'
      haesm_sq.norm.integral_prod_right' ?_
    filter_upwards [ht_mem] with t ht
    have hpt : (fun ω ↦ ‖(L t j i * xhat t ω i) ^ 2‖) =
        fun ω ↦ (L t j i) ^ 2 * (xhat t ω i) ^ 2 := funext fun _ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; ring
    rw [hpt, integral_const_mul, Real.norm_of_nonneg
      (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left ((hxhat_bdd t ht i).2.trans (le_max_left C 0)) (sq_nonneg _)

/-- **Exact quadratic moment decomposition of the expected Bolza cost.**
Under Hypothesis $(H)$ (`cost.IsRegularOn T`) on a probability space $(\Omega, \mathcal{F}, P)$
with $0 \le T$, for any functions $(u^{\mathrm{ol}}, L, m^{\mathrm{ol}})$ and state/estimator
processes $(x, \hat{x})$ satisfying $x_T \in L^2(\Omega)$, $x, \hat{x} \in L^2([0, T] \times
\Omega)$, and $\pi(u^{\mathrm{ol}}, L) \in L^2([0, T] \times \Omega)$, the expected path cost
equals `quadraticMomentCost` evaluated on the pointwise means and covariances of $x_t$ and
$\hat{x}_t$. -/
theorem expected_pathCost_affineControlLaw_eq_quadraticMomentCost
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {cost : QuadraticBolzaCost n m} {T : ℝ} (hT : 0 ≤ T) (hcost : cost.IsRegularOn T)
    {u_ol : ℝ → Fin m → ℝ} {L : ℝ → Matrix (Fin m) (Fin n) ℝ} {m_ol : ℝ → Fin n → ℝ}
    {x xhat : ℝ → Ω → Fin n → ℝ}
    (hxT : ∀ i : Fin n, MemLp (fun ω ↦ x T ω i) 2 P)
    (hx : ∀ i : Fin n, MemLp (fun p : ℝ × Ω ↦ x p.1 p.2 i) 2 ((horizonMeasure T).prod P))
    (hxhat : ∀ i : Fin n, MemLp (fun p : ℝ × Ω ↦ xhat p.1 p.2 i) 2 ((horizonMeasure T).prod P))
    (hu_law : ∀ j : Fin m,
      MemLp (fun p : ℝ × Ω ↦ affineControlLaw u_ol L m_ol xhat p.1 p.2 j) 2
        ((horizonMeasure T).prod P)) :
    ∫ ω, cost.pathCost T (fun t ↦ x t ω)
        (fun t ↦ affineControlLaw u_ol L m_ol xhat t ω) ∂P =
      quadraticMomentCost cost T u_ol L m_ol
        (fun t ↦ ProbabilityTheory.vecMean P (x t))
        (fun t ↦ ProbabilityTheory.vecMean P (xhat t))
        (fun t ↦ ProbabilityTheory.vecCov P (x t))
        (fun t ↦ ProbabilityTheory.vecCov P (xhat t)) := by
  let uProc : ℝ → Ω → Fin m → ℝ := affineControlLaw u_ol L m_ol xhat
  have hxT_int : ∀ i, Integrable (fun ω ↦ x T ω i) P := fun i ↦ (hxT i).integrable one_le_two
  have hterm_quad_int : Integrable (fun ω ↦ x T ω ⬝ᵥ (cost.Q_ψ *ᵥ x T ω)) P := by
    have hpt : (fun ω ↦ x T ω ⬝ᵥ (cost.Q_ψ *ᵥ x T ω)) =
        fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, cost.Q_ψ i j * (x T ω j * x T ω i) := by
      ext ω; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpt]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ ((hxT j).integrable_mul (hxT i)).const_mul _
  have hterm_lin_int : Integrable (fun ω ↦ cost.q_ψ ⬝ᵥ x T ω) P := by
    have hpt : (fun ω ↦ cost.q_ψ ⬝ᵥ x T ω) = fun ω ↦ ∑ i : Fin n, cost.q_ψ i * x T ω i :=
      funext fun _ ↦ rfl
    rw [hpt]; exact integrable_finsetSum Finset.univ fun i _ ↦ (hxT_int i).const_mul _
  have hterm_eq : ∫ ω, cost.terminalCost (x T ω) ∂P =
      ProbabilityTheory.vecMean P (x T) ⬝ᵥ (cost.Q_ψ *ᵥ ProbabilityTheory.vecMean P (x T)) +
        cost.q_ψ ⬝ᵥ ProbabilityTheory.vecMean P (x T) +
        (cost.Q_ψ * ProbabilityTheory.vecCov P (x T)).trace := by
    simp only [QuadraticBolzaCost.terminalCost_apply]
    rw [integral_add hterm_quad_int hterm_lin_int,
      ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_add cost.Q_ψ hxT,
      integral_dotProduct_const_left cost.q_ψ hxT_int]; ring
  have hI1 : Integrable (fun p : ℝ × Ω ↦ uProc p.1 p.2 ⬝ᵥ (cost.R p.1 *ᵥ uProc p.1 p.2))
      ((horizonMeasure T).prod P) := integrable_quadForm_prod hcost.1 hu_law
  have hI2 : Integrable (fun p : ℝ × Ω ↦ x p.1 p.2 ⬝ᵥ (cost.Q p.1 *ᵥ x p.1 p.2))
      ((horizonMeasure T).prod P) := integrable_quadForm_prod hcost.2.1 hx
  have hI3 : Integrable (fun p : ℝ × Ω ↦ cost.q p.1 ⬝ᵥ x p.1 p.2)
      ((horizonMeasure T).prod P) := integrable_linearForm_prod hcost.2.2.1 hx
  have hI4 : Integrable (fun p : ℝ × Ω ↦ cost.r p.1 ⬝ᵥ uProc p.1 p.2)
      ((horizonMeasure T).prod P) := integrable_linearForm_prod hcost.2.2.2.1 hu_law
  have hRun_prod : Integrable (fun p : ℝ × Ω ↦ cost.runningCost p.1 (x p.1 p.2) (uProc p.1 p.2))
      ((horizonMeasure T).prod P) := ((hI1.add hI2).add hI3).add hI4
  have hpath_int_eq : ∀ ω : Ω, (∫ t in (0 : ℝ)..T, cost.runningCost t (x t ω) (uProc t ω)) =
      ∫ t, cost.runningCost t (x t ω) (uProc t ω) ∂(horizonMeasure T) := fun ω ↦ by
    rw [intervalIntegral.integral_of_le hT, restrict_Ioc_eq_restrict_Icc, ← horizonMeasure_def]
  have hRun_omega_int :
      Integrable (fun ω ↦ ∫ t in (0 : ℝ)..T, cost.runningCost t (x t ω) (uProc t ω)) P := by
    simp_rw [hpath_int_eq]; exact hRun_prod.integral_prod_right
  have hfubini : (∫ ω, (∫ t in (0 : ℝ)..T, cost.runningCost t (x t ω) (uProc t ω)) ∂P) =
      ∫ t, (∫ ω, cost.runningCost t (x t ω) (uProc t ω) ∂P) ∂(horizonMeasure T) := by
    simp_rw [hpath_int_eq]; rw [← integral_prod_symm _ hRun_prod, integral_prod _ hRun_prod]
  have hx_ae : ∀ᵐ t ∂(horizonMeasure T), ∀ i : Fin n, MemLp (fun ω ↦ x t ω i) 2 P := by
    refine ae_all_iff.mpr fun i ↦ ?_
    filter_upwards [(hx i).aestronglyMeasurable.prodMk_left, (hx i).integrable_sq.prod_right_ae]
      with t hmeas hsq using (memLp_two_iff_integrable_sq hmeas).mpr hsq
  have hxhat_ae : ∀ᵐ t ∂(horizonMeasure T), ∀ i : Fin n, MemLp (fun ω ↦ xhat t ω i) 2 P := by
    refine ae_all_iff.mpr fun i ↦ ?_
    filter_upwards [(hxhat i).aestronglyMeasurable.prodMk_left,
      (hxhat i).integrable_sq.prod_right_ae]
      with t hmeas hsq using (memLp_two_iff_integrable_sq hmeas).mpr hsq
  have hslice_eq : ∀ᵐ t ∂(horizonMeasure T),
      (∫ ω, cost.runningCost t (x t ω) (uProc t ω) ∂P) =
        (u_ol t + L t *ᵥ (ProbabilityTheory.vecMean P (xhat t) - m_ol t)) ⬝ᵥ
            (cost.R t *ᵥ (u_ol t + L t *ᵥ (ProbabilityTheory.vecMean P (xhat t) - m_ol t))) +
          ((L t)ᵀ * cost.R t * L t * ProbabilityTheory.vecCov P (xhat t)).trace +
          ProbabilityTheory.vecMean P (x t) ⬝ᵥ (cost.Q t *ᵥ ProbabilityTheory.vecMean P (x t)) +
          (cost.Q t * ProbabilityTheory.vecCov P (x t)).trace +
          cost.q t ⬝ᵥ ProbabilityTheory.vecMean P (x t) + cost.r t ⬝ᵥ u_ol t +
          cost.r t ⬝ᵥ (L t *ᵥ (ProbabilityTheory.vecMean P (xhat t) - m_ol t)) := by
    filter_upwards [hx_ae, hxhat_ae, hI1.prod_right_ae, hI2.prod_right_ae,
      hI3.prod_right_ae, hI4.prod_right_ae] with t hxt hxhatt hi1 hi2 hi3 hi4
    simp only [QuadraticBolzaCost.runningCost_apply]
    have h12 : Integrable
        (fun ω ↦ uProc t ω ⬝ᵥ (cost.R t *ᵥ uProc t ω) + x t ω ⬝ᵥ (cost.Q t *ᵥ x t ω)) P :=
      Integrable.add hi1 hi2
    have h123 : Integrable
        (fun ω ↦ (uProc t ω ⬝ᵥ (cost.R t *ᵥ uProc t ω) + x t ω ⬝ᵥ (cost.Q t *ᵥ x t ω)) +
          cost.q t ⬝ᵥ x t ω) P :=
      Integrable.add h12 hi3
    rw [integral_add h123 hi4, integral_add h12 hi3, integral_add hi1 hi2]
    obtain ⟨hm_quad, hm_lin⟩ :=
      pointwise_affineControlLaw_moment (cost.R t) (cost.r t) (u_ol t) (L t) (m_ol t) hxhatt
    dsimp only [uProc, affineControlLaw]
    rw [hm_quad, hm_lin,
      ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_add (cost.Q t) hxt,
      integral_dotProduct_const_left (cost.q t) fun i ↦ (hxt i).integrable one_le_two]
    ring
  have hpath_split : (∫ ω, cost.pathCost T (fun t ↦ x t ω) (fun t ↦ uProc t ω) ∂P) =
      (∫ ω, cost.terminalCost (x T ω) ∂P) +
        ∫ ω, (∫ t in (0 : ℝ)..T, cost.runningCost t (x t ω) (uProc t ω)) ∂P := by
    simp only [QuadraticBolzaCost.pathCost_apply]
    exact integral_add (hterm_quad_int.add hterm_lin_int) hRun_omega_int
  rw [hpath_split, hterm_eq, hfubini, integral_congr_ae hslice_eq,
    horizonMeasure_def, ← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le hT,
    quadraticMomentCost_def]

/-- Specialization of `expected_pathCost_affineControlLaw_eq_quadraticMomentCost` to any
open-loop control $u^{\mathrm{ol}} \in \mathcal{L}^2([0, T], \mathbb{R}^m)$, feedback gain
$L \in \mathcal{L}_M^2([0, T], M_{m,n}(\mathbb{R}))$, continuous nominal trajectory
$m^{\mathrm{ol}}$ on $[0, T]$, and estimator $\hat{x}$ with uniformly bounded second moments on
$[0, T]$. -/
theorem expected_pathCost_affineControlLaw_eq_of_bddSecondMoment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {cost : QuadraticBolzaCost n m} {T : ℝ} (hT : 0 ≤ T) (hcost : cost.IsRegularOn T)
    {u_ol : ℝ → Fin m → ℝ} (hu : MemOpenLoopL2 T u_ol)
    {L : ℝ → Matrix (Fin m) (Fin n) ℝ} (hL : MemGainL2 T L)
    {m_ol : ℝ → Fin n → ℝ} (hm_ol : ContinuousOn m_ol (Set.Icc 0 T))
    {x xhat : ℝ → Ω → Fin n → ℝ}
    (hxT : ∀ i : Fin n, MemLp (fun ω ↦ x T ω i) 2 P)
    (hx : ∀ i : Fin n, MemLp (fun p : ℝ × Ω ↦ x p.1 p.2 i) 2 ((horizonMeasure T).prod P))
    (hxhat : ∀ i : Fin n, MemLp (fun p : ℝ × Ω ↦ xhat p.1 p.2 i) 2 ((horizonMeasure T).prod P))
    (C : ℝ) (hxhat_bdd : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin n,
      Integrable (fun ω ↦ (xhat t ω i) ^ 2) P ∧ ∫ ω, (xhat t ω i) ^ 2 ∂P ≤ C) :
    ∫ ω, cost.pathCost T (fun t ↦ x t ω)
        (fun t ↦ affineControlLaw u_ol L m_ol xhat t ω) ∂P =
      quadraticMomentCost cost T u_ol L m_ol
        (fun t ↦ ProbabilityTheory.vecMean P (x t))
        (fun t ↦ ProbabilityTheory.vecMean P (xhat t))
        (fun t ↦ ProbabilityTheory.vecCov P (x t))
        (fun t ↦ ProbabilityTheory.vecCov P (xhat t)) :=
  expected_pathCost_affineControlLaw_eq_quadraticMomentCost hT hcost hxT hx hxhat
    (memLp_affineControlLaw_of_bddSecondMoment hu hL hm_ol
      (fun i ↦ (hxhat i).aestronglyMeasurable) C hxhat_bdd)

end QuadraticMomentRepresentation

/-! ### 6. General Statistical Linearization Operator -/

section StatisticalLinearizationOperator

variable {N K : ℕ} {U : Type*}

/-- Partial Fréchet Jacobian $\frac{\partial \mathbf{f}}{\partial \mathbf{x}}(t, \mathbf{m}(t),
\mathbf{u}(t)) \in M_{N,N}(\mathbb{R})$ of a general state drift
$\mathbf{f} : \mathbb{R} \times \mathbb{R}^N \times U \to \mathbb{R}^N$ along $(\mathbf{m},
\mathbf{u})$. -/
def statLinJacobian (bf_f : ℝ → (Fin N → ℝ) → U → (Fin N → ℝ))
    (bf_m : ℝ → Fin N → ℝ) (bf_u : ℝ → U) (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (fderiv ℝ (fun z ↦ bf_f t z (bf_u t)) (bf_m t)).toLinearMap.toMatrix'

theorem statLinJacobian_def (bf_f : ℝ → (Fin N → ℝ) → U → (Fin N → ℝ))
    (bf_m : ℝ → Fin N → ℝ) (bf_u : ℝ → U) (t : ℝ) :
    statLinJacobian bf_f bf_m bf_u t =
      (fderiv ℝ (fun z ↦ bf_f t z (bf_u t)) (bf_m t)).toLinearMap.toMatrix' := rfl

/-- Evaluation of `statLinJacobian` when the partial Fréchet derivative exists. -/
theorem statLinJacobian_mulVec_of_hasFDerivAt (bf_f : ℝ → (Fin N → ℝ) → U → (Fin N → ℝ))
    (bf_m : ℝ → Fin N → ℝ) (bf_u : ℝ → U) (t : ℝ) {J : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)}
    (hJ : HasFDerivAt (fun z ↦ bf_f t z (bf_u t)) J (bf_m t)) (v : Fin N → ℝ) :
    statLinJacobian bf_f bf_m bf_u t *ᵥ v = J v := by
  rw [statLinJacobian_def, hJ.fderiv, LinearMap.toMatrix'_mulVec]; rfl

/-- Instantaneous covariance velocity
$J(t) \mathbf{P}(t) + \mathbf{P}(t) J(t)^\top + \mathbf{G}(t, \mathbf{m}(t), \mathbf{u}(t))
\mathbf{G}(t, \mathbf{m}(t), \mathbf{u}(t))^\top$ of the statistical linearization system. -/
def statLinCovRHS (bf_f : ℝ → (Fin N → ℝ) → U → (Fin N → ℝ))
    (bf_G : ℝ → (Fin N → ℝ) → U → Matrix (Fin N) (Fin K) ℝ)
    (bf_u : ℝ → U) (bf_m : ℝ → Fin N → ℝ) (bf_P : ℝ → Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  let J := statLinJacobian bf_f bf_m bf_u t
  let Gt := bf_G t (bf_m t) (bf_u t)
  J * bf_P t + bf_P t * Jᵀ + Gt * Gtᵀ

theorem statLinCovRHS_def (bf_f : ℝ → (Fin N → ℝ) → U → (Fin N → ℝ))
    (bf_G : ℝ → (Fin N → ℝ) → U → Matrix (Fin N) (Fin K) ℝ)
    (bf_u : ℝ → U) (bf_m : ℝ → Fin N → ℝ) (bf_P : ℝ → Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    statLinCovRHS bf_f bf_G bf_u bf_m bf_P t =
      statLinJacobian bf_f bf_m bf_u t * bf_P t +
        bf_P t * (statLinJacobian bf_f bf_m bf_u t)ᵀ +
        bf_G t (bf_m t) (bf_u t) * (bf_G t (bf_m t) (bf_u t))ᵀ := rfl

/-- Symmetry of `statLinCovRHS` whenever $\mathbf{P}(t)$ is symmetric. -/
theorem isSymm_statLinCovRHS (bf_f : ℝ → (Fin N → ℝ) → U → (Fin N → ℝ))
    (bf_G : ℝ → (Fin N → ℝ) → U → Matrix (Fin N) (Fin K) ℝ)
    (bf_u : ℝ → U) (bf_m : ℝ → Fin N → ℝ) {bf_P : ℝ → Matrix (Fin N) (Fin N) ℝ} {t : ℝ}
    (hP : (bf_P t).IsSymm) :
    (statLinCovRHS bf_f bf_G bf_u bf_m bf_P t).IsSymm := by
  rw [statLinCovRHS_def, Matrix.IsSymm]
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq]
  abel

/-- Carathéodory solution predicate on $[0, T]$ for the general statistical linearization system
$\dot{\mathbf{m}} = \mathbf{f}(t, \mathbf{m}, \mathbf{u})$ ($\mathbf{m}(0) = m_0$) and
$\dot{\mathbf{P}} = J \mathbf{P} + \mathbf{P} J^\top + \mathbf{G} \mathbf{G}^\top$
($\mathbf{P}(0) = P_0$). -/
def IsStatLinTrajectoryOn (bf_f : ℝ → (Fin N → ℝ) → U → (Fin N → ℝ))
    (bf_G : ℝ → (Fin N → ℝ) → U → Matrix (Fin N) (Fin K) ℝ)
    (m₀ : Fin N → ℝ) (P₀ : Matrix (Fin N) (Fin N) ℝ) (bf_u : ℝ → U) (T : ℝ)
    (bf_m : ℝ → Fin N → ℝ) (bf_P : ℝ → Matrix (Fin N) (Fin N) ℝ) : Prop :=
  AbsolutelyContinuousOnInterval bf_m 0 T ∧ bf_m 0 = m₀ ∧
    (∀ t ∈ Set.Icc 0 T, bf_m t = m₀ + ∫ s in (0 : ℝ)..t, bf_f s (bf_m s) (bf_u s)) ∧
    AbsolutelyContinuousOnInterval bf_P 0 T ∧ bf_P 0 = P₀ ∧
    (∀ t ∈ Set.Icc 0 T, bf_P t = P₀ + ∫ s in (0 : ℝ)..t, statLinCovRHS bf_f bf_G bf_u bf_m bf_P s)

theorem isStatLinTrajectoryOn_def (bf_f : ℝ → (Fin N → ℝ) → U → (Fin N → ℝ))
    (bf_G : ℝ → (Fin N → ℝ) → U → Matrix (Fin N) (Fin K) ℝ)
    (m₀ : Fin N → ℝ) (P₀ : Matrix (Fin N) (Fin N) ℝ) (bf_u : ℝ → U) (T : ℝ)
    (bf_m : ℝ → Fin N → ℝ) (bf_P : ℝ → Matrix (Fin N) (Fin N) ℝ) :
    IsStatLinTrajectoryOn bf_f bf_G m₀ P₀ bf_u T bf_m bf_P =
      (AbsolutelyContinuousOnInterval bf_m 0 T ∧ bf_m 0 = m₀ ∧
        (∀ t ∈ Set.Icc 0 T, bf_m t = m₀ + ∫ s in (0 : ℝ)..t, bf_f s (bf_m s) (bf_u s)) ∧
        AbsolutelyContinuousOnInterval bf_P 0 T ∧ bf_P 0 = P₀ ∧
        (∀ t ∈ Set.Icc 0 T,
          bf_P t = P₀ + ∫ s in (0 : ℝ)..t, statLinCovRHS bf_f bf_G bf_u bf_m bf_P s)) := rfl

@[simp, grind =]
theorem isStatLinTrajectoryOn_iff (bf_f : ℝ → (Fin N → ℝ) → U → (Fin N → ℝ))
    (bf_G : ℝ → (Fin N → ℝ) → U → Matrix (Fin N) (Fin K) ℝ)
    (m₀ : Fin N → ℝ) (P₀ : Matrix (Fin N) (Fin N) ℝ) (bf_u : ℝ → U) (T : ℝ)
    (bf_m : ℝ → Fin N → ℝ) (bf_P : ℝ → Matrix (Fin N) (Fin N) ℝ) :
    IsStatLinTrajectoryOn bf_f bf_G m₀ P₀ bf_u T bf_m bf_P ↔
      AbsolutelyContinuousOnInterval bf_m 0 T ∧ bf_m 0 = m₀ ∧
        (∀ t ∈ Set.Icc 0 T, bf_m t = m₀ + ∫ s in (0 : ℝ)..t, bf_f s (bf_m s) (bf_u s)) ∧
        AbsolutelyContinuousOnInterval bf_P 0 T ∧ bf_P 0 = P₀ ∧
        (∀ t ∈ Set.Icc 0 T,
          bf_P t = P₀ + ∫ s in (0 : ℝ)..t, statLinCovRHS bf_f bf_G bf_u bf_m bf_P s) := Iff.rfl

/-- For a `PartiallyObservedSDE`, the mean component of `IsStatLinTrajectoryOn` along `u_ol`
coincides with `IsNominalMeanTrajOn`. -/
theorem IsStatLinTrajectoryOn.isNominalMeanTrajOn {n m p k : ℕ}
    {sde : PartiallyObservedSDE n m p k} {m₀ : Fin n → ℝ} {P₀ : Matrix (Fin n) (Fin n) ℝ}
    {u_ol : ℝ → Fin m → ℝ} {T : ℝ} {bf_m : ℝ → Fin n → ℝ} {bf_P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h : IsStatLinTrajectoryOn sde.drift sde.diff m₀ P₀ u_ol T bf_m bf_P) :
    IsNominalMeanTrajOn sde m₀ u_ol T bf_m := ⟨h.1, h.2.1, h.2.2.1⟩

end StatisticalLinearizationOperator

/-! ### 7. Non-Degenerate Intended-Domain Benchmark Instantiation -/

section BenchmarkInstantiation

/-- Non-degenerate 2D partially observed stochastic system and quadratic Bolza cost satisfying
both `IsInvertibleObsDiff` and Hypothesis $(H)$ (`IsRegularOn`) on $[0, 1]$, together with a
controlled multi-Brownian Itô realization on `MultiWienerSpace (Fin 2 ⊕ Fin 2)`. -/
theorem exists_partiallyObservedSDE_and_regularCost_fin_two :
    ∃ (sde : PartiallyObservedSDE 2 2 2 2) (cost : QuadraticBolzaCost 2 2),
      sde.IsInvertibleObsDiff ∧ cost.IsRegularOn 1 ∧
        IsControlledPartiallyObservedSol sde
          (multiWienerFiltration (Fin 2 ⊕ Fin 2)) (multiWienerCoord (κ := Fin 2 ⊕ Fin 2))
          (multiWienerMeasure (Fin 2 ⊕ Fin 2))
          (fun c ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 2 ⊕ Fin 2) c)
          0 0 (fun t ω r ↦ multiWienerCoord (κ := Fin 2 ⊕ Fin 2) (Sum.inr r) t ω) 0 := by
  let P := multiWienerMeasure (Fin 2 ⊕ Fin 2)
  let ℱ := multiWienerFiltration (Fin 2 ⊕ Fin 2)
  let hW := fun c : Fin 2 ⊕ Fin 2 ↦ isFilteredPreBrownianReal_multiWienerCoord c
  have hbi_c (v : ℝ) : BrownianIntegrable ℱ P (fun _ _ ↦ v) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const v⟩
  have hW_cont (c : Fin 2 ⊕ Fin 2) : ∀ᵐ ω ∂P,
      Continuous (fun t ↦ multiWienerCoord (κ := Fin 2 ⊕ Fin 2) c t ω) :=
    .of_forall (continuous_multiWienerCoord c)
  let sde : PartiallyObservedSDE 2 2 2 2 :=
    { drift := fun _ x u ↦ x + u, diff := fun _ _ _ ↦ 0,
      obsDrift := fun _ x ↦ x, obsDiff := fun _ _ ↦ 1 }
  let cost : QuadraticBolzaCost 2 2 :=
    { R := fun _ ↦ 1, Q := fun _ ↦ 1, q := fun _ ↦ 0, r := fun _ ↦ 0, Q_ψ := 1, q_ψ := 0 }
  refine ⟨sde, cost, fun _ _ ↦ isUnit_one,
    ⟨continuousOn_const, continuousOn_const, continuousOn_const, continuousOn_const,
      fun _ _ ↦ Matrix.PosDef.one, fun _ _ ↦ Matrix.PosSemidef.one, Matrix.PosSemidef.one⟩,
    isCrossOrthogonalBrownian_multiWienerCoord, ?_, ?_⟩
  · rw [isVectorMultiItoProcess_iff]; intro i
    let Ω₀ := MultiWienerSpace (Fin 2 ⊕ Fin 2)
    have hcol : (fun c (t : ℝ≥0) (ω : Ω₀) ↦ (stateNoiseDiffCol sde 0 0 c t ω).ofLp i) = 0 := by
      ext c t ω; cases c <;> simp [sde]
    have hdr : (fun (s : ℝ≥0) (ω : Ω₀) ↦
        (WithLp.toLp 2 (sde.drift (s : ℝ) ((0 : ℝ≥0 → Ω₀ → Fin 2 → ℝ) s ω)
          ((0 : ℝ≥0 → Ω₀ → Fin 2 → ℝ) s ω))).ofLp i) = 0 := by ext s ω; simp [sde]
    rw [hcol, hdr, isMultiItoProcess_iff]
    refine ⟨stronglyMeasurable_zero, MemLp.zero, stronglyMeasurable_zero,
      .of_forall fun _ ↦ continuous_const, fun _ ↦ MemLp.zero, hbi_c 0, fun _ ↦ hbi_c 0,
      fun t ↦ ?_⟩
    filter_upwards [ae_all_iff.mpr fun c : Fin 2 ⊕ Fin 2 ↦
      ((hW c).itoIntegral_zero_indist (hW_cont c)).ae_eq_eval t] with ω hω
    have hsum : ∑ c : Fin 2 ⊕ Fin 2, (hW c).itoIntegral (0 : ℝ≥0 → Ω₀ → ℝ) t ω = 0 :=
      Finset.sum_eq_zero fun c _ ↦ hω c
    simpa only [Pi.zero_apply, integral_zero, add_zero, zero_add] using hsum.symm
  · rw [isVectorMultiItoProcess_iff]; intro r
    let Ω₀ := MultiWienerSpace (Fin 2 ⊕ Fin 2)
    have hcol (c : Fin 2 ⊕ Fin 2) : (fun (s : ℝ≥0) (ω : Ω₀) ↦
        (obsNoiseDiffCol sde 0 c s ω).ofLp r) = if c = Sum.inr r then 1 else 0 := by
      ext s ω; cases c with
      | inl _ => simp
      | inr l =>
        simp only [obsNoiseDiffCol_inr, sde, Matrix.one_apply, Sum.inr.injEq]
        by_cases hrl : r = l <;> simp [hrl, eq_comm]
    have hdr : (fun (s : ℝ≥0) (ω : Ω₀) ↦
        (WithLp.toLp 2 (sde.obsDrift (s : ℝ) ((0 : ℝ≥0 → Ω₀ → Fin 2 → ℝ) s ω))).ofLp r) = 0 := by
      ext s ω; simp [sde]
    have hW_lp (t : ℝ≥0) : MemLp (multiWienerCoord (κ := Fin 2 ⊕ Fin 2) (Sum.inr r) t) 2 P := by
      simpa only [ENNReal.coe_ofNat, multiWienerCoord_zero, sub_zero] using
        memLp_sub_multiWienerCoord (κ := Fin 2 ⊕ Fin 2) (Sum.inr r) (zero_le : (0 : ℝ≥0) ≤ t) 2
    rw [hdr, isMultiItoProcess_iff]
    refine ⟨stronglyMeasurable_zero, MemLp.zero,
      StronglyAdapted.isStronglyPredictable_of_continuous
        (fun t ↦ (adapted_multiWienerCoord (Sum.inr r) t).stronglyMeasurable)
        (continuous_multiWienerCoord (Sum.inr r)),
      hW_cont (Sum.inr r), hW_lp, hbi_c 0,
      fun c ↦ by rw [hcol c]; split_ifs <;> [exact hbi_c 1; exact hbi_c 0], fun t ↦ ?_⟩
    filter_upwards [((hW (Sum.inr r)).itoIntegral_one_indist (hW_cont (Sum.inr r))).ae_eq_eval t,
      ae_all_iff.mpr fun c : {c : Fin 2 ⊕ Fin 2 // c ≠ Sum.inr r} ↦
        ((hW c.1).itoIntegral_zero_indist (hW_cont c.1)).ae_eq_eval t] with ω hω1 hωz
    simp only [WithLp.ofLp_zero, Pi.zero_apply, integral_zero, add_zero, zero_add]
    rw [Finset.sum_eq_single (Sum.inr r)]
    · rw [hcol (Sum.inr r), ite_eq_left rfl]; exact hω1.symm
    · intro c _ hne; rw [hcol c, ite_eq_right hne]; exact hωz ⟨c, hne⟩
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

end BenchmarkInstantiation

end Papers.arxiv_2603_04994
