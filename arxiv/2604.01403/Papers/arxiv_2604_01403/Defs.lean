module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishun Liu, Liqian Ma, Hongzhe Yu, Yongxin
   Chen, "Concentration of Stochastic System Trajectories with Time-varying Contraction
   Conditions", arXiv:2604.01403, https://arxiv.org/abs/2604.01403. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.AveragedMGF.Basic
public import PaperLib.Probability.Concentration.AveragedMGF.Barrier
public import PaperLib.Probability.StochasticCalculus.ItoFormula.FilteredMultiItoProcess.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Problem Formulation, Contraction Conditions, and Weighted AMGF Properties

This module formalizes Section II and the weighted Averaged Moment Generating Function (AMGF)
properties in Section III of Zishun Liu, Liqian Ma, Hongzhe Yu, and Yongxin Chen,
*Concentration of Stochastic System Trajectories with Time-varying Contraction Conditions*
(`arXiv:2604.01403v1`):

1. **Controlled Itô SDEs and associated trajectories (`ControlledItoSDE`, `stateAt`,
   `AssociatedTrajectories`)**: continuous-time Itô stochastic differential equation
   `dX_t = f(t, X_t, u_t) dt + g_t(X_t) dW_t` in `EuclideanSpace ℝ (Fin n)` driven by an
   `m`-dimensional filtered independent pre-Brownian motion `B`, paired with its noise-free
   deterministic trajectory `x_t` satisfying `dx_t/dt = f(t, x_t, u_t)` and `x_0 = X_0`.
2. **Uniform diffusion bound and time-varying contraction (`HasUniformDiffusionBound`,
   `IsTimeVaryingContracting`, `IsStronglyContracting`)**: Loewner matrix inequality
   `g_t(y) g_t(y)ᵀ ≤ σ² I` and differential contraction metric condition
   `(∂f/∂x)ᵀ M_t + M_t (∂f/∂x) + dM_t/dt ≤ 2 c_t M_t` with `M_t ≻ 0`.
3. **Single-time and trajectory-level concentration predicates
   (`IsSingleTimeConcentrationBound`, `IsTrajectoryConcentrationBound`)** and explicit rate/energy
   integrals (`cumulativeContractionRate`, `scaledDiffusionEnergy`, `singleTimeRadius`,
   `trajectoryTubeRadius`).
4. **Weighted AMGF properties (`amgf_eq_of_weightedNorm_eq`, `amgf_le_of_weightedNorm_le`,
   `amgf_lower_bound`, `amgf_subgaussian_concentration`)**.

## Main declarations

* `Papers.arxiv_2604_01403.ControlledItoSDE`,
  `Papers.arxiv_2604_01403.stateAt`,
  `Papers.arxiv_2604_01403.AssociatedTrajectories`,
  `Papers.arxiv_2604_01403.HasUniformDiffusionBound`,
  `Papers.arxiv_2604_01403.IsTimeVaryingContracting`,
  `Papers.arxiv_2604_01403.IsStronglyContracting`,
  `Papers.arxiv_2604_01403.IsSingleTimeConcentrationBound`,
  `Papers.arxiv_2604_01403.IsTrajectoryConcentrationBound`.
* `Papers.arxiv_2604_01403.epsOne`, `Papers.arxiv_2604_01403.epsTwo`,
  `Papers.arxiv_2604_01403.maxMetricEig`,
  `Papers.arxiv_2604_01403.effectiveDiffusionBound`,
  `Papers.arxiv_2604_01403.cumulativeContractionRate`,
  `Papers.arxiv_2604_01403.scaledDiffusionEnergy`,
  `Papers.arxiv_2604_01403.singleTimeRadius`,
  `Papers.arxiv_2604_01403.trajectoryTubeRadius`.
* `Papers.arxiv_2604_01403.amgf_eq_of_weightedNorm_eq`,
  `Papers.arxiv_2604_01403.amgf_le_of_weightedNorm_le`,
  `Papers.arxiv_2604_01403.amgf_lower_bound`,
  `Papers.arxiv_2604_01403.amgf_subgaussian_concentration`.

## Source correspondence

* `main.tex` (`arXiv:2604.01403v1`):
  Eqs. (1)–(3), Assumptions 1–2, Definition 1, Problems 1–2, Definition 2, Lemma 1, Eq. (6).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2604_01403

/-! ### 1. Controlled Itô SDEs, Contraction Conditions, and Concentration Predicates -/

/-- Continuous-time nonlinear controlled Itô stochastic differential equation
`dX_t = f(t, X_t, u_t) dt + g_t(X_t) dW_t` with state dimension `n`, input dimension `p`, and
Wiener noise dimension `m`. -/
@[ext]
structure ControlledItoSDE (n p m : ℕ) where
  /-- Drift vector field `f(t, x, u)`. -/
  f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)
  /-- Diffusion matrix field `g_t(x)`. -/
  g : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ
  /-- Open-loop control input trajectory `u_t`. -/
  u : ℝ → EuclideanSpace ℝ (Fin p)

/-- Reassemble coordinate processes `X : Fin n → ℝ≥0 → Ω → ℝ` into a state vector in
`EuclideanSpace ℝ (Fin n)` at time `t` and sample `ω`. -/
def stateAt {n : ℕ} {Ω : Type*} (X : Fin n → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ X i t ω

/-- Definitional unfolding of `stateAt`. -/
lemma stateAt_def {n : ℕ} {Ω : Type*} (X : Fin n → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    stateAt X t ω = WithLp.toLp 2 fun i : Fin n ↦ X i t ω := by
  rfl

/-- Coordinate evaluation of `stateAt`. -/
@[simp, grind =]
lemma stateAt_apply {n : ℕ} {Ω : Type*} (X : Fin n → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω)
    (i : Fin n) :
    stateAt X t ω i = X i t ω := by
  rfl

/-- Associated stochastic and deterministic trajectories on `[0, T]` sharing initial state `X₀`
and open-loop input `sde.u`: `X` solves the multi-Brownian Itô SDE driven by `(ℱ, B, P)` while
`x` solves the noise-free ODE `dx_t/dt = f(t, x_t, u_t)` on `[0, T]`. -/
structure AssociatedTrajectories {n p m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (sde : ControlledItoSDE n p m) (ℱ : Filtration ℝ≥0 mΩ)
    (B : Fin m → ℝ≥0 → Ω → ℝ) (P : Measure Ω) (T : ℝ≥0)
    (X₀ : EuclideanSpace ℝ (Fin n)) (X : Fin n → ℝ≥0 → Ω → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop where
  /-- Each coordinate `X i` is a filtered multi-Brownian Itô process with drift `f_i` and
  diffusions `g_{i, j}`. -/
  ito_coord : ∀ i : Fin n,
    IsFilteredMultiItoProcess ℱ B P (X i) (fun _ ↦ X₀ i)
      (fun t ω ↦ sde.f (t : ℝ) (stateAt X t ω) (sde.u (t : ℝ)) i)
      (fun j t ω ↦ sde.g (t : ℝ) (stateAt X t ω) i j)
  /-- Deterministic trajectory starts at `X₀`. -/
  det_init : x 0 = X₀
  /-- Deterministic trajectory satisfies `dx_t/dt = f(t, x_t, u_t)` on `[0, T]`. -/
  det_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ),
    HasDerivAt x (sde.f t (x t) (sde.u t)) t
  /-- Continuous derivative of the deterministic trajectory along `[0, T]`. -/
  det_deriv_cont : ContinuousOn (fun t : ℝ ↦ sde.f t (x t) (sde.u t)) (Set.Icc 0 (T : ℝ))

/-- Uniform Loewner upper bound `g_t(y) g_t(y)ᵀ ≤ σ² I` with `σ > 0` for all `t ∈ [0, T]` and
`y ∈ ℝ^n`. -/
structure HasUniformDiffusionBound {n p m : ℕ} (sde : ControlledItoSDE n p m)
    (T : ℝ≥0) (σ : ℝ) : Prop where
  /-- Strictly positive diffusion bound constant `σ > 0`. -/
  sigma_pos : 0 < σ
  /-- Loewner matrix inequality `g_t(y) g_t(y)ᵀ ≤ σ² I` on `[0, T]`. -/
  diffusion_le : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ y : EuclideanSpace ℝ (Fin n),
    sde.g t y * (sde.g t y)ᵀ ≤ (σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Time-varying differential contraction condition on `[0, T]` with contraction rate
`c : ℝ → ℝ`, positive-definite metric `M : ℝ → Matrix (Fin n) (Fin n) ℝ`, metric derivative
`Mdot`, and continuous spatial Jacobian `Jf`:
`(Jf(t, y, u_t))ᵀ M_t + M_t Jf(t, y, u_t) + Mdot_t ≤ 2 c_t M_t`. -/
structure IsTimeVaryingContracting {n p m : ℕ} (sde : ControlledItoSDE n p m)
    (T : ℝ≥0) (c : ℝ → ℝ) (M Mdot : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Jf : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → Matrix (Fin n) (Fin n) ℝ) :
    Prop where
  /-- Contraction metric `M_t` is positive definite for all `t ∈ [0, T]`. -/
  metric_posDef : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), (M t).PosDef
  /-- Metric `t ↦ M_t` is differentiable on `[0, T]` with derivative `Mdot_t`. -/
  metric_hasDerivAt : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), HasDerivAt M (Mdot t) t
  /-- Metric derivative `t ↦ Mdot_t` is continuous on `[0, T]`. -/
  metric_deriv_cont : ContinuousOn Mdot (Set.Icc 0 (T : ℝ))
  /-- Contraction rate `t ↦ c_t` is continuous on `[0, T]`. -/
  rate_cont : ContinuousOn c (Set.Icc 0 (T : ℝ))
  /-- Joint continuity of the closed-loop drift `(t, y) ↦ f(t, y, u_t)` on `[0, T] × ℝ^n`. -/
  drift_cont : ContinuousOn
    (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ sde.f p.1 p.2 (sde.u p.1))
    (Set.Icc 0 (T : ℝ) ×ˢ Set.univ)
  /-- Spatial differentiability of `y ↦ f(t, y, u_t)` with Jacobian matrix `Jf`. -/
  drift_hasFDerivAt : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ y : EuclideanSpace ℝ (Fin n),
    HasFDerivAt (fun z ↦ sde.f t z (sde.u t))
      (Jf t y (sde.u t)).toEuclideanLin.toContinuousLinearMap y
  /-- Joint continuity of the spatial Jacobian `(t, y) ↦ Jf(t, y, u_t)` on `[0, T] × ℝ^n`. -/
  jacobian_cont : ContinuousOn
    (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ Jf p.1 p.2 (sde.u p.1))
    (Set.Icc 0 (T : ℝ) ×ˢ Set.univ)
  /-- Time-varying differential contraction LMI `(Jf)ᵀ M_t + M_t Jf + Mdot_t ≤ 2 c_t M_t`. -/
  contraction_lmi : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ y : EuclideanSpace ℝ (Fin n),
    (Jf t y (sde.u t))ᵀ * M t + M t * Jf t y (sde.u t) + Mdot t ≤ (2 * c t) • M t

/-- Strong differential contraction condition on `[0, T]`: `IsTimeVaryingContracting` together
with strictly negative contraction rate `c_t < 0` for all `t ∈ [0, T]`. -/
def IsStronglyContracting {n p m : ℕ} (sde : ControlledItoSDE n p m)
    (T : ℝ≥0) (c : ℝ → ℝ) (M Mdot : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Jf : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → Matrix (Fin n) (Fin n) ℝ) :
    Prop :=
  IsTimeVaryingContracting sde T c M Mdot Jf ∧ ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), c t < 0

/-- Definitional unfolding of `IsStronglyContracting`. -/
lemma isStronglyContracting_def {n p m : ℕ} (sde : ControlledItoSDE n p m)
    (T : ℝ≥0) (c : ℝ → ℝ) (M Mdot : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Jf : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → Matrix (Fin n) (Fin n) ℝ) :
    IsStronglyContracting sde T c M Mdot Jf =
      (IsTimeVaryingContracting sde T c M Mdot Jf ∧ ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), c t < 0) := by
  rfl

@[simp, grind =]
lemma isStronglyContracting_iff {n p m : ℕ} {sde : ControlledItoSDE n p m}
    {T : ℝ≥0} {c : ℝ → ℝ} {M Mdot : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Jf : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → Matrix (Fin n) (Fin n) ℝ} :
    IsStronglyContracting sde T c M Mdot Jf ↔
      IsTimeVaryingContracting sde T c M Mdot Jf ∧ ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), c t < 0 := by
  rfl

/-- Single-time high-probability concentration bound `P(‖X_t - x_t‖_{M_t} ≤ r) ≥ 1 - δ` at time
`t`. -/
def IsSingleTimeConcentrationBound {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (X : Fin n → ℝ≥0 → Ω → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ≥0) (δ r : ℝ) : Prop :=
  1 - δ ≤ P.real {ω | (M (t : ℝ)).weightedNorm (stateAt X t ω - x (t : ℝ)) ≤ r}

/-- Definitional unfolding of `IsSingleTimeConcentrationBound`. -/
lemma isSingleTimeConcentrationBound_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (X : Fin n → ℝ≥0 → Ω → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ≥0) (δ r : ℝ) :
    IsSingleTimeConcentrationBound P M X x t δ r =
      (1 - δ ≤ P.real {ω | (M (t : ℝ)).weightedNorm (stateAt X t ω - x (t : ℝ)) ≤ r}) := by
  rfl

@[simp, grind =]
lemma isSingleTimeConcentrationBound_iff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {X : Fin n → ℝ≥0 → Ω → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ≥0} {δ r : ℝ} :
    IsSingleTimeConcentrationBound P M X x t δ r ↔
      1 - δ ≤ P.real {ω | (M (t : ℝ)).weightedNorm (stateAt X t ω - x (t : ℝ)) ≤ r} := by
  rfl

/-- Uniform trajectory-level high-probability tube bound
`P(∀ t ≤ T, ‖X_t - x_t‖_{M_t} ≤ rBar t) ≥ 1 - δ`. -/
def IsTrajectoryConcentrationBound {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ≥0) (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (X : Fin n → ℝ≥0 → Ω → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ) (rBar : ℝ≥0 → ℝ) : Prop :=
  1 - δ ≤ P.real {ω | ∀ t ≤ T, (M (t : ℝ)).weightedNorm (stateAt X t ω - x (t : ℝ)) ≤ rBar t}

/-- Definitional unfolding of `IsTrajectoryConcentrationBound`. -/
lemma isTrajectoryConcentrationBound_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ≥0) (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (X : Fin n → ℝ≥0 → Ω → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ) (rBar : ℝ≥0 → ℝ) :
    IsTrajectoryConcentrationBound P T M X x δ rBar =
      (1 - δ ≤
        P.real {ω | ∀ t ≤ T, (M (t : ℝ)).weightedNorm (stateAt X t ω - x (t : ℝ)) ≤ rBar t}) := by
  rfl

@[simp, grind =]
lemma isTrajectoryConcentrationBound_iff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℝ≥0} {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {X : Fin n → ℝ≥0 → Ω → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {δ : ℝ} {rBar : ℝ≥0 → ℝ} :
    IsTrajectoryConcentrationBound P T M X x δ rBar ↔
      1 - δ ≤
        P.real {ω | ∀ t ≤ T, (M (t : ℝ)).weightedNorm (stateAt X t ω - x (t : ℝ)) ≤ rBar t} := by
  rfl

/-! ### 2. Rate Integrals and Probabilistic Tube Radii -/

/-- First AMGF concentration constant `ε₁ = log(1 / (1 - ε²)) / ε²`. -/
def epsOne (ε : ℝ) : ℝ := amgfEpsOne ε

/-- Definitional unfolding of `epsOne`. -/
lemma epsOne_def (ε : ℝ) : epsOne ε = Real.log (1 / (1 - ε ^ 2)) / ε ^ 2 := by
  exact amgfEpsOne_def ε

/-- Positivity of `epsOne ε` for `ε ∈ (0, 1)`. -/
lemma epsOne_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) : 0 < epsOne ε :=
  amgfEpsOne_pos hε0 hε1

/-- Second AMGF concentration constant `ε₂ = 2 / ε²`. -/
def epsTwo (ε : ℝ) : ℝ := amgfEpsTwo ε

/-- Definitional unfolding of `epsTwo`. -/
lemma epsTwo_def (ε : ℝ) : epsTwo ε = 2 / ε ^ 2 := by
  exact amgfEpsTwo_def ε

/-- Positivity of `epsTwo ε` for `ε > 0`. -/
lemma epsTwo_pos {ε : ℝ} (hε0 : 0 < ε) : 0 < epsTwo ε :=
  amgfEpsTwo_pos hε0

/-- Maximal eigenvalue `m̄_t = λ_max(M_t)` of the contraction metric `M_t`. -/
def maxMetricEig {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : ℝ :=
  (M t).lambdaMax

/-- Definitional unfolding of `maxMetricEig`. -/
lemma maxMetricEig_def {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    maxMetricEig M t = (M t).lambdaMax := by
  rfl

/-- Effective metric-scaled diffusion bound `σ̄_t = √(m̄_t) σ`. -/
def effectiveDiffusionBound {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (σ t : ℝ) : ℝ :=
  Real.sqrt (maxMetricEig M t) * σ

/-- Definitional unfolding of `effectiveDiffusionBound`. -/
lemma effectiveDiffusionBound_def {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (σ t : ℝ) :
    effectiveDiffusionBound M σ t = Real.sqrt ((M t).lambdaMax) * σ := by
  rfl

/-- Cumulative contraction rate integral `ψ_t = ∫_0^t c_τ dτ`. -/
def cumulativeContractionRate (c : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, c τ

/-- Definitional unfolding of `cumulativeContractionRate`. -/
lemma cumulativeContractionRate_def (c : ℝ → ℝ) (t : ℝ) :
    cumulativeContractionRate c t = ∫ τ in (0 : ℝ)..t, c τ := by
  rfl

/-- At `t = 0`, `cumulativeContractionRate c 0 = 0`. -/
@[simp, grind =]
lemma cumulativeContractionRate_zero (c : ℝ → ℝ) :
    cumulativeContractionRate c 0 = 0 := by
  simp [cumulativeContractionRate_def]

/-- Cumulative scaled diffusion energy `Ψ_t = ∫_0^t σ̄_τ² exp(-2 ψ_τ) dτ`. -/
def scaledDiffusionEnergy {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (c : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, effectiveDiffusionBound M σ τ ^ 2 *
    Real.exp (-2 * cumulativeContractionRate c τ)

/-- Definitional unfolding of `scaledDiffusionEnergy`. -/
lemma scaledDiffusionEnergy_def {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (c : ℝ → ℝ) (t : ℝ) :
    scaledDiffusionEnergy M σ c t =
      ∫ τ in (0 : ℝ)..t, effectiveDiffusionBound M σ τ ^ 2 *
        Real.exp (-2 * cumulativeContractionRate c τ) := by
  rfl

/-- At `t = 0`, `scaledDiffusionEnergy M σ c 0 = 0`. -/
@[simp, grind =]
lemma scaledDiffusionEnergy_zero {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (c : ℝ → ℝ) :
    scaledDiffusionEnergy M σ c 0 = 0 := by
  simp [scaledDiffusionEnergy_def]

/-- Single-time concentration radius `r_{δ, t} = √(exp(2 ψ_t) Ψ_t (ε₁ n + ε₂ log(1/δ)))`. -/
def singleTimeRadius {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (c : ℝ → ℝ) (δ ε t : ℝ) : ℝ :=
  Real.sqrt (Real.exp (2 * cumulativeContractionRate c t) * scaledDiffusionEnergy M σ c t *
    (epsOne ε * (n : ℝ) + epsTwo ε * Real.log (1 / δ)))

/-- Definitional unfolding of `singleTimeRadius`. -/
lemma singleTimeRadius_def {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (c : ℝ → ℝ) (δ ε t : ℝ) :
    singleTimeRadius (n := n) M σ c δ ε t =
      Real.sqrt (Real.exp (2 * cumulativeContractionRate c t) * scaledDiffusionEnergy M σ c t *
        (epsOne ε * (n : ℝ) + epsTwo ε * Real.log (1 / δ))) := by
  rfl

/-- Trajectory-level probabilistic tube radius
`r̄_{δ, t} = √(exp(2 ψ_t) Ψ_T (ε₁ n + ε₂ log(1/δ)))`. -/
def trajectoryTubeRadius {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (c : ℝ → ℝ) (δ ε T t : ℝ) : ℝ :=
  Real.sqrt (Real.exp (2 * cumulativeContractionRate c t) * scaledDiffusionEnergy M σ c T *
    (epsOne ε * (n : ℝ) + epsTwo ε * Real.log (1 / δ)))

/-- Definitional unfolding of `trajectoryTubeRadius`. -/
lemma trajectoryTubeRadius_def {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (c : ℝ → ℝ) (δ ε T t : ℝ) :
    trajectoryTubeRadius (n := n) M σ c δ ε T t =
      Real.sqrt (Real.exp (2 * cumulativeContractionRate c t) * scaledDiffusionEnergy M σ c T *
        (epsOne ε * (n : ℝ) + epsTwo ε * Real.log (1 / δ))) := by
  rfl

/-! ### 3. Weighted Averaged Moment Generating Function Properties (Lemma 1) -/

/-- For positive semidefinite matrices `M₁, M₂`, the weighted spherical AMGF `Φ_M(λ, X)` depends
only on the weighted Euclidean norm `‖X‖_M`. -/
theorem amgf_eq_of_weightedNorm_eq {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ}
    (hM₁ : M₁.PosSemidef) (hM₂ : M₂.PosSemidef) (lam : ℝ)
    {X₁ X₂ : EuclideanSpace ℝ (Fin n)}
    (heq : M₁.weightedNorm X₁ = M₂.weightedNorm X₂) :
    weightedSphericalAMGF M₁ lam X₁ = weightedSphericalAMGF M₂ lam X₂ :=
  weightedSphericalAMGF_eq_of_weightedNorm_eq hM₁ hM₂ lam heq

/-- Monotonicity of the weighted spherical AMGF: `Φ_{M₁}(λ, X₁) ≤ Φ_{M₂}(λ, X₂)` whenever
`‖X₁‖_{M₁} ≤ ‖X₂‖_{M₂}` for positive semidefinite `M₁, M₂`. -/
theorem amgf_le_of_weightedNorm_le {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ}
    (hM₁ : M₁.PosSemidef) (hM₂ : M₂.PosSemidef) (lam : ℝ)
    {X₁ X₂ : EuclideanSpace ℝ (Fin n)}
    (hle : M₁.weightedNorm X₁ ≤ M₂.weightedNorm X₂) :
    weightedSphericalAMGF M₁ lam X₁ ≤ weightedSphericalAMGF M₂ lam X₂ :=
  weightedSphericalAMGF_le_of_weightedNorm_le hM₁ hM₂ lam hle

/-- Exponential lower bound on the weighted spherical AMGF: for `n ≥ 1`, `ε ∈ (0, 1)`, and
positive semidefinite `M`, `(1 - ε²)^{n/2} exp(ε |λ| ‖X‖_M) ≤ Φ_M(λ, X)`. -/
theorem amgf_lower_bound {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (lam : ℝ) (X : EuclideanSpace ℝ (Fin n)) :
    (1 - ε ^ 2) ^ ((n : ℝ) / 2) * Real.exp (ε * |lam| * M.weightedNorm X) ≤
      weightedSphericalAMGF M lam X := by
  simpa only [Fintype.card_fin] using weightedSphericalAMGF_ge hM hε0 hε1 lam X

/-- Sub-Gaussian AMGF expectation bound `E[Φ_M(λ, X)] ≤ exp(λ² ϑ² / 2)` for all `λ ∈ ℝ` implies
high-probability tail concentration `P(‖X‖_M ≤ ϑ √(ε₁ n + ε₂ log(1/δ))) ≥ 1 - δ`. -/
theorem amgf_subgaussian_concentration {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    {X : Ω → EuclideanSpace ℝ (Fin n)}
    (hX_int : ∀ lam : ℝ, Integrable (fun ω ↦ weightedSphericalAMGF M lam (X ω)) P)
    {ϑ δ ε : ℝ} (hϑ : 0 ≤ ϑ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hmgf : ∀ lam : ℝ,
      ∫ ω, weightedSphericalAMGF M lam (X ω) ∂P ≤ Real.exp (lam ^ 2 * ϑ ^ 2 / 2)) :
    1 - δ ≤ P.real {ω | M.weightedNorm (X ω) ≤
      ϑ * Real.sqrt (epsOne ε * (n : ℝ) + epsTwo ε * Real.log (1 / δ))} := by
  simpa only [Fintype.card_fin, epsOne, epsTwo] using
    weightedSphericalAMGF_concentration hM hX_int hϑ hδ0 hδ1 hε0 hε1 hmgf

end Papers.arxiv_2604_01403
