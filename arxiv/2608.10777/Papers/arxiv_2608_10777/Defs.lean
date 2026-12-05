module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bangyan Liao, Chenglei Yu, Yuchen Yang,
   Chuanrui Wang, Zhisheng Song, Peidong Liu, Tailin Wu, "Path Integral Value Matching for
   Linear Quadratic Stochastic Optimal Control", arXiv:2608.10777 (v1),
   https://arxiv.org/abs/2608.10777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.SpaceTimeIto
public import PaperLib.Probability.StochasticCalculus.MultiIto
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Notation

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Definitions, HJB Verification, and PI-VM Objectives for LQ-SOC

This module defines the Linear Quadratic Stochastic Optimal Control (LQ-SOC) problem,
path-integral value functions, Hamilton–Jacobi–Bellman (HJB) PDE and Cole–Hopf linearization,
controlled diffusion realizations and HJB verification, and the on-policy and off-policy Path
Integral Value Matching (PI-VM) temporal-difference objectives for `arXiv:2608.10777v1`.

## Main declarations

* `Papers.arxiv_2608_10777.LQOptimalControl`, `diffusionAction`, `diffusionAdjointAction`,
  `controlledDrift`, `workFunctional`, `controlEffort`, `condCostFunctional`, `costFunctional`.
* `Papers.arxiv_2608_10777.pathBoltzmannWeight`, `condPathIntegralValue`, `pathIntegralValue`.
* `Papers.arxiv_2608_10777.timeDeriv`, `spaceGrad`, `diffusionHessianTrace`, `optimalControl`,
  `IsHJBSolution`, `coleHopfTransform`, `isHJBSolution_iff_linearPDE_coleHopfTransform`.
* `Papers.arxiv_2608_10777.IsControlledDiffusion`, `condCostFunctional_ge_of_isHJBSolution`,
  `condCostFunctional_optimalControl_eq_of_isHJBSolution`.
* `Papers.arxiv_2608_10777.pinnedValue`, `segmentWork`, `clampedHorizon`,
  `girsanovActionFunctional`, `mcTargetBase`, `piTdLoss`, `mcTargetOffPolicy`,
  `offPolicyPiTdLoss`, `offPolicyPathEstimator`, `emaUpdate`, `controlL2Error`.

## Source correspondence

* `chapters/2_preliminaries.tex`: LQ-SOC problem, cost, HJB PDE, and Cole–Hopf transform.
* `chapters/3_method.tex`: PI-VM objectives.
* `chapters/4_experiments.tex` (Section 4): control `L²` error.
* `chapters/5_appendix.tex`: Feynman–Kac expectation and HJB reference PDE.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Matrix

namespace Papers.arxiv_2608_10777

/-! ### Section 1: LQ-SOC Problem, Actions, Work, and Cost Functionals -/

section ProblemAndCost

/-- Linear Quadratic Stochastic Optimal Control problem on `ℝ^d × [0, 1]` with `m`-dimensional
Brownian noise: base drift `b(x, t)`, diffusion coefficient `σ(t)`, running state cost `f(x, t)`,
and terminal cost `g(x)`. -/
@[ext] structure LQOptimalControl (d m : ℕ) where
  /-- Base uncontrolled drift `b(x, t) ∈ ℝ^d`. -/
  b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)
  /-- Diffusion coefficient matrix `σ(t) ∈ ℝ^{d × m}`. -/
  σ : ℝ → Matrix (Fin d) (Fin m) ℝ
  /-- Running state cost `f(x, t) ∈ ℝ`. -/
  f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ
  /-- Terminal state cost `g(x) ∈ ℝ`. -/
  g : EuclideanSpace ℝ (Fin d) → ℝ

section MatrixActions

variable {d m : ℕ}

/-- Action of a `d × m` matrix `M` on a Euclidean control vector `u ∈ ℝ^m`. -/
def diffusionAction (M : Matrix (Fin d) (Fin m) ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (M *ᵥ u.ofLp)

/-- Function-level unfolding of `diffusionAction`. -/
theorem diffusionAction_def (M : Matrix (Fin d) (Fin m) ℝ) :
    diffusionAction M = fun u ↦ WithLp.toLp 2 (M *ᵥ u.ofLp) := by rfl

/-- Coordinate evaluation of `diffusionAction`. -/
@[simp, grind =] theorem diffusionAction_apply (M : Matrix (Fin d) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (i : Fin d) :
    diffusionAction M u i = ∑ r : Fin m, M i r * u r := by
  simp [diffusionAction, Matrix.mulVec, dotProduct]

/-- Action of `M` on the zero control vector is zero. -/
@[simp] theorem diffusionAction_zero (M : Matrix (Fin d) (Fin m) ℝ) : diffusionAction M 0 = 0 := by
  ext i; simp

/-- Action of `M` commutes with negation. -/
@[simp] theorem diffusionAction_neg (M : Matrix (Fin d) (Fin m) ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    diffusionAction M (-u) = -diffusionAction M u := by ext i; simp [Finset.sum_neg_distrib]

/-- Adjoint action of a `d × m` matrix `M` on a Euclidean vector `v ∈ ℝ^d`, given by `Mᵀ v`. -/
def diffusionAdjointAction (M : Matrix (Fin d) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Mᵀ *ᵥ v.ofLp)

/-- Function-level unfolding of `diffusionAdjointAction`. -/
theorem diffusionAdjointAction_def (M : Matrix (Fin d) (Fin m) ℝ) :
    diffusionAdjointAction M = fun v ↦ WithLp.toLp 2 (Mᵀ *ᵥ v.ofLp) := by rfl

/-- Coordinate evaluation of `diffusionAdjointAction`. -/
@[simp, grind =] theorem diffusionAdjointAction_apply (M : Matrix (Fin d) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (r : Fin m) :
    diffusionAdjointAction M v r = ∑ i : Fin d, M i r * v i := by
  simp [diffusionAdjointAction, Matrix.mulVec, dotProduct]

/-- Adjoint action of `M` on the zero vector is zero. -/
@[simp] theorem diffusionAdjointAction_zero (M : Matrix (Fin d) (Fin m) ℝ) :
    diffusionAdjointAction M 0 = 0 := by ext r; simp

/-- Adjoint action of `M` commutes with negation. -/
@[simp] theorem diffusionAdjointAction_neg (M : Matrix (Fin d) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : diffusionAdjointAction M (-v) = -diffusionAdjointAction M v :=
  by ext r; simp [Finset.sum_neg_distrib]

/-- Inner-product adjoint identity `⟪v, M u⟫ = ⟪Mᵀ v, u⟫` on Euclidean spaces. -/
theorem inner_diffusionAction_eq (M : Matrix (Fin d) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin m)) :
    ⟪v, diffusionAction M u⟫_ℝ = ⟪diffusionAdjointAction M v, u⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, diffusionAction_apply,
    diffusionAdjointAction_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Controlled drift `b(x, t) + σ(t) u(x, t)` under feedback control `u`. -/
def controlledDrift (prob : LQOptimalControl d m)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  prob.b x t + diffusionAction (prob.σ t) (u x t)

/-- Function-level unfolding of `controlledDrift`. -/
theorem controlledDrift_def (prob : LQOptimalControl d m)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)) :
    controlledDrift prob u = fun x t ↦ prob.b x t + diffusionAction (prob.σ t) (u x t) := by rfl

/-- Pointwise evaluation of `controlledDrift`. -/
@[simp, grind =] theorem controlledDrift_apply (prob : LQOptimalControl d m)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    controlledDrift prob u x t = prob.b x t + diffusionAction (prob.σ t) (u x t) := by rfl

/-- Controlled drift under `u = 0` reduces to `prob.b`. -/
@[simp] theorem controlledDrift_zero (prob : LQOptimalControl d m) :
    controlledDrift prob 0 = prob.b := by ext x t i; simp

/-- Coordinate expansion of `controlledDrift`. -/
theorem controlledDrift_coord (prob : LQOptimalControl d m)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (i : Fin d) :
    controlledDrift prob u x t i = prob.b x t i + ∑ r : Fin m, prob.σ t i r * u x t r := by simp

end MatrixActions

/-- Bridge between Bochner integrals over `Set.Ioc t s` with respect to `TauCeti.nnvolume` and
real interval integrals `∫ r in (t : ℝ)..(s : ℝ), h r` when `t ≤ s`. -/
theorem setIntegral_Ioc_nnvolume_eq_intervalIntegral {t s : ℝ≥0} (hts : t ≤ s) (h : ℝ → ℝ) :
    ∫ r in Set.Ioc t s, h (r : ℝ) ∂nnvolume = ∫ r in (t : ℝ)..(s : ℝ), h r := by
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  have hsub : Set.Ioc (t : ℝ) (s : ℝ) ⊆ Set.Ici 0 := fun _ hr ↦ t.coe_nonneg.trans hr.1.le
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (t : ℝ) (s : ℝ) = Set.Ioc t s := by ext r; simp
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hts),
    ← inter_eq_self_of_subset_left hsub, ← Measure.restrict_restrict measurableSet_Ioc,
    ← map_coe_nnvolume, he.setIntegral_map, hpre]

section PathCosts

variable {d m : ℕ} {Ω : Type*}

/-- Pathwise work functional `𝒲(X, t) = ∫_t^1 f(X_s, s) ds + g(X_1)` on `[t, 1]`. -/
def workFunctional (prob : LQOptimalControl d m) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℝ≥0) (ω : Ω) : ℝ := (∫ s in Set.Ioc t 1, prob.f (X s ω) (s : ℝ) ∂nnvolume) + prob.g (X 1 ω)

/-- Function-level unfolding of `workFunctional`. -/
theorem workFunctional_def (prob : LQOptimalControl d m) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℝ≥0) : workFunctional prob X t = fun ω ↦
      (∫ s in Set.Ioc t 1, prob.f (X s ω) (s : ℝ) ∂nnvolume) + prob.g (X 1 ω) := by rfl

/-- Pointwise evaluation of `workFunctional`. -/
@[simp, grind =] theorem workFunctional_apply (prob : LQOptimalControl d m)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) : workFunctional prob X t ω =
      (∫ s in Set.Ioc t 1, prob.f (X s ω) (s : ℝ) ∂nnvolume) + prob.g (X 1 ω) := by rfl

/-- Quadratic running control effort `(1 / 2) ∫_t^s ‖u(X_r, r)‖² dr` over `(t, s]`. -/
def controlEffort (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) (ω : Ω) : ℝ :=
  (1 / 2) * ∫ r in Set.Ioc t s, ‖u (X r ω) (r : ℝ)‖ ^ 2 ∂nnvolume

/-- Function-level unfolding of `controlEffort`. -/
theorem controlEffort_def (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) : controlEffort u X t s = fun ω ↦
      (1 / 2) * ∫ r in Set.Ioc t s, ‖u (X r ω) (r : ℝ)‖ ^ 2 ∂nnvolume := by rfl

/-- Pointwise evaluation of `controlEffort`. -/
@[simp, grind =] theorem controlEffort_apply
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) (ω : Ω) : controlEffort u X t s ω =
      (1 / 2) * ∫ r in Set.Ioc t s, ‖u (X r ω) (r : ℝ)‖ ^ 2 ∂nnvolume := by rfl

/-- Control effort vanishes identically for `u = 0`. -/
theorem controlEffort_zero (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) (ω : Ω) :
    controlEffort (0 : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)) X t s ω = 0 := by
  simp

/-- Control effort is always nonnegative. -/
theorem controlEffort_nonneg (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) (ω : Ω) :
    0 ≤ controlEffort u X t s ω := by
  rw [controlEffort_apply]; exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Conditional future cost functional `𝔼_{ℙ^u}[∫_t^1 (1/2)‖u(X_s, s)‖² ds + 𝒲(X, t) | ℱ_t]`. -/
def condCostFunctional {mΩ : MeasurableSpace Ω} (prob : LQOptimalControl d m) (P_u : Measure Ω)
    (ℱ : Filtration ℝ≥0 mΩ) (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) : Ω → ℝ :=
  P_u[fun ω ↦ controlEffort u X t 1 ω + workFunctional prob X t ω | ℱ t]

/-- Function-level unfolding of `condCostFunctional`. -/
theorem condCostFunctional_def {mΩ : MeasurableSpace Ω} (prob : LQOptimalControl d m)
    (P_u : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) : condCostFunctional prob P_u ℱ u X t =
      P_u[fun ω ↦ controlEffort u X t 1 ω + workFunctional prob X t ω | ℱ t] := by rfl

/-- Pointwise evaluation of `condCostFunctional`. -/
@[simp, grind =] theorem condCostFunctional_apply {mΩ : MeasurableSpace Ω}
    (prob : LQOptimalControl d m) (P_u : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) :
    condCostFunctional prob P_u ℱ u X t ω =
      P_u[fun ω' ↦ controlEffort u X t 1 ω' + workFunctional prob X t ω' | ℱ t] ω := by rfl

/-- Markovian future cost functional `J(u; x, t) = 𝔼_{ℙ^u_{x,t}}[∫_t^1 (1/2)‖u‖² ds + 𝒲(X, t)]`. -/
def costFunctional {mΩ : MeasurableSpace Ω} (prob : LQOptimalControl d m)
    (P_u_xt : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Measure Ω)
    (X_xt : EuclideanSpace ℝ (Fin d) → ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) : ℝ :=
  ∫ ω, (controlEffort u (X_xt x t) t 1 ω + workFunctional prob (X_xt x t) t ω) ∂(P_u_xt x t)

/-- Function-level unfolding of `costFunctional`. -/
theorem costFunctional_def {mΩ : MeasurableSpace Ω} (prob : LQOptimalControl d m)
    (P_u_xt : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Measure Ω)
    (X_xt : EuclideanSpace ℝ (Fin d) → ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)) :
    costFunctional prob P_u_xt X_xt u = fun x t ↦ ∫ ω,
      (controlEffort u (X_xt x t) t 1 ω + workFunctional prob (X_xt x t) t ω) ∂(P_u_xt x t) := by
  rfl

/-- Pointwise evaluation of `costFunctional`. -/
@[simp, grind =] theorem costFunctional_apply {mΩ : MeasurableSpace Ω} (prob : LQOptimalControl d m)
    (P_u_xt : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Measure Ω)
    (X_xt : EuclideanSpace ℝ (Fin d) → ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) : costFunctional prob P_u_xt X_xt u x t = ∫ ω,
      (controlEffort u (X_xt x t) t 1 ω + workFunctional prob (X_xt x t) t ω) ∂(P_u_xt x t) := by
  rfl

end PathCosts
end ProblemAndCost

/-! ### Section 2: Path-Integral Boltzmann Weight and Value Functions -/

section PathIntegralValues

variable {d m : ℕ} {Ω : Type*}

/-- Pathwise Boltzmann weight `Z_t = exp(-𝒲(X, t))`. -/
def pathBoltzmannWeight (prob : LQOptimalControl d m)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-workFunctional prob X t ω)

/-- Function-level unfolding of `pathBoltzmannWeight`. -/
theorem pathBoltzmannWeight_def (prob : LQOptimalControl d m)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    pathBoltzmannWeight prob X t = fun ω ↦ Real.exp (-workFunctional prob X t ω) := by rfl

/-- Pointwise evaluation of `pathBoltzmannWeight`. -/
@[simp, grind =] theorem pathBoltzmannWeight_apply (prob : LQOptimalControl d m)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) :
    pathBoltzmannWeight prob X t ω = Real.exp (-workFunctional prob X t ω) := by rfl

/-- `pathBoltzmannWeight` is strictly positive everywhere. -/
theorem pathBoltzmannWeight_pos (prob : LQOptimalControl d m)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) :
    0 < pathBoltzmannWeight prob X t ω := Real.exp_pos _

/-- At terminal time `t = 1`, `Z_1 = exp(-g(X_1))`. -/
theorem pathBoltzmannWeight_one (prob : LQOptimalControl d m)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    pathBoltzmannWeight prob X 1 ω = Real.exp (-prob.g (X 1 ω)) := by simp [workFunctional]

/-- Filtered conditional path-integral value function `-log 𝔼_{ℙ^0}[exp(-𝒲(X, t)) | ℱ_t]`. -/
def condPathIntegralValue {mΩ : MeasurableSpace Ω} (prob : LQOptimalControl d m) (P0 : Measure Ω)
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  -Real.log (P0[pathBoltzmannWeight prob X t | ℱ t] ω)

/-- Function-level unfolding of `condPathIntegralValue`. -/
theorem condPathIntegralValue_def {mΩ : MeasurableSpace Ω} (prob : LQOptimalControl d m)
    (P0 : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) : condPathIntegralValue prob P0 ℱ X t =
      fun ω ↦ -Real.log (P0[pathBoltzmannWeight prob X t | ℱ t] ω) := by rfl

/-- Pointwise evaluation of `condPathIntegralValue`. -/
@[simp, grind =] theorem condPathIntegralValue_apply {mΩ : MeasurableSpace Ω}
    (prob : LQOptimalControl d m) (P0 : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) :
    condPathIntegralValue prob P0 ℱ X t ω =
      -Real.log (P0[pathBoltzmannWeight prob X t | ℱ t] ω) := by rfl

/-- Markovian path-integral value function `V(x, t) = -log 𝔼_{ℙ^0_{x,t}}[exp(-𝒲(X, t))]`. -/
def pathIntegralValue {mΩ : MeasurableSpace Ω} (prob : LQOptimalControl d m)
    (P0_xt : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Measure Ω)
    (X_xt : EuclideanSpace ℝ (Fin d) → ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) : ℝ :=
  -Real.log (∫ ω, pathBoltzmannWeight prob (X_xt x t) t ω ∂(P0_xt x t))

/-- Function-level unfolding of `pathIntegralValue`. -/
theorem pathIntegralValue_def {mΩ : MeasurableSpace Ω} (prob : LQOptimalControl d m)
    (P0_xt : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Measure Ω)
    (X_xt : EuclideanSpace ℝ (Fin d) → ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    pathIntegralValue prob P0_xt X_xt = fun x t ↦
      -Real.log (∫ ω, pathBoltzmannWeight prob (X_xt x t) t ω ∂(P0_xt x t)) := by rfl

/-- Pointwise evaluation of `pathIntegralValue`. -/
@[simp, grind =] theorem pathIntegralValue_apply {mΩ : MeasurableSpace Ω}
    (prob : LQOptimalControl d m) (P0_xt : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Measure Ω)
    (X_xt : EuclideanSpace ℝ (Fin d) → ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) : pathIntegralValue prob P0_xt X_xt x t =
      -Real.log (∫ ω, pathBoltzmannWeight prob (X_xt x t) t ω ∂(P0_xt x t)) := by rfl

end PathIntegralValues

/-! ### Section 3: Space-Time Derivatives, HJB Equation, and Cole–Hopf Transform -/

section HJBAndColeHopf

variable {d m : ℕ}

/-- Time partial derivative `∂_t V(x, t)` of a state-time function `V : ℝ^d → ℝ → ℝ`. -/
def timeDeriv (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  spaceTimeTimeDeriv (fun s y ↦ V y s) t x

/-- Function-level unfolding of `timeDeriv`. -/
theorem timeDeriv_def (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    timeDeriv V = fun x t ↦ deriv (fun s ↦ V x s) t := by rfl

/-- Pointwise evaluation of `timeDeriv`. -/
@[simp, grind =] theorem timeDeriv_apply (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : timeDeriv V x t = deriv (fun s ↦ V x s) t := by rfl

/-- Equivalence between `timeDeriv V x t` and `spaceTimeTimeDeriv (fun s y ↦ V y s) t x`. -/
theorem timeDeriv_eq_spaceTimeTimeDeriv (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    timeDeriv V x t = spaceTimeTimeDeriv (fun s y ↦ V y s) t x := by rfl

/-- Spatial gradient `∇_x V(x, t) ∈ ℝ^d` of `V : ℝ^d → ℝ → ℝ`. -/
def spaceGrad (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ spaceTimeGradCoord (fun s y ↦ V y s) i t x)

/-- Function-level unfolding of `spaceGrad`. -/
theorem spaceGrad_def (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : spaceGrad V = fun x t ↦
    WithLp.toLp 2 (fun i ↦ fderiv ℝ (fun y ↦ V y t) x (EuclideanSpace.single i 1)) := by rfl

/-- Coordinate evaluation of `spaceGrad`. -/
@[simp, grind =] theorem spaceGrad_apply (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (i : Fin d) :
    spaceGrad V x t i = fderiv ℝ (fun y ↦ V y t) x (EuclideanSpace.single i 1) := by rfl

/-- Inner product `⟪∇_x V(x, t), w⟫` expanded in standard basis coordinates. -/
theorem inner_spaceGrad_eq_sum (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x w : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ⟪spaceGrad V x t, w⟫_ℝ = ∑ i : Fin d, spaceTimeGradCoord (fun s y ↦ V y s) i t x * w i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, spaceGrad_apply,
    spaceTimeGradCoord_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Directional Fréchet derivative `fderiv ℝ (fun y ↦ V y t) x w` as `⟪∇_x V(x, t), w⟫`. -/
theorem inner_spaceGrad_eq_fderiv (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x w : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ⟪spaceGrad V x t, w⟫_ℝ = fderiv ℝ (fun y ↦ V y t) x w := by
  have hw : w = ∑ i : Fin d, w i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [inner_spaceGrad_eq_sum]; conv_rhs => rw [hw, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, spaceTimeGradCoord_apply]

/-- Second-order diffusion trace `tr(σ(t) σ(t)ᵀ ∇²_x V(x, t))`. -/
def diffusionHessianTrace (σ : ℝ → Matrix (Fin d) (Fin m) ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d,
    spaceTimeHessCoord (fun s y ↦ V y s) i j t x * (∑ r : Fin m, σ t i r * σ t j r)

/-- Function-level unfolding of `diffusionHessianTrace`. -/
theorem diffusionHessianTrace_def (σ : ℝ → Matrix (Fin d) (Fin m) ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : diffusionHessianTrace σ V = fun x t ↦
      ∑ i : Fin d, ∑ j : Fin d,
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ V z t) y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single j 1) * (∑ r : Fin m, σ t i r * σ t j r) := by rfl

/-- Pointwise evaluation of `diffusionHessianTrace`. -/
@[simp, grind =] theorem diffusionHessianTrace_apply (σ : ℝ → Matrix (Fin d) (Fin m) ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    diffusionHessianTrace σ V x t = ∑ i : Fin d, ∑ j : Fin d,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ V z t) y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1) * (∑ r : Fin m, σ t i r * σ t j r) := by rfl

/-- Equivalence between `diffusionHessianTrace` and the `spaceTimeHessCoord` sum. -/
theorem diffusionHessianTrace_eq_sum_hessCoord (σ : ℝ → Matrix (Fin d) (Fin m) ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    diffusionHessianTrace σ V x t = ∑ i : Fin d, ∑ j : Fin d,
      spaceTimeHessCoord (fun s y ↦ V y s) i j t x * (∑ r : Fin m, σ t i r * σ t j r) := by rfl

/-- Closed-form optimal feedback control `u*(x, t) = -σ(t)ᵀ ∇_x V(x, t)` induced by `V`. -/
def optimalControl (σ : ℝ → Matrix (Fin d) (Fin m) ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  -diffusionAdjointAction (σ t) (spaceGrad V x t)

/-- Function-level unfolding of `optimalControl`. -/
theorem optimalControl_def (σ : ℝ → Matrix (Fin d) (Fin m) ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    optimalControl σ V = fun x t ↦ -diffusionAdjointAction (σ t) (spaceGrad V x t) := by rfl

/-- Coordinate evaluation of `optimalControl`. -/
@[simp, grind =] theorem optimalControl_apply (σ : ℝ → Matrix (Fin d) (Fin m) ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (r : Fin m) : optimalControl σ V x t r =
      -∑ i : Fin d, σ t i r * fderiv ℝ (fun y ↦ V y t) x (EuclideanSpace.single i 1) := by
  simp [optimalControl]

/-- Coordinate evaluation of `optimalControl` in terms of `spaceTimeGradCoord`. -/
theorem optimalControl_coord (σ : ℝ → Matrix (Fin d) (Fin m) ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (r : Fin m) : optimalControl σ V x t r =
      -∑ i : Fin d, σ t i r * spaceTimeGradCoord (fun s y ↦ V y s) i t x := by
  simp [optimalControl]

/-- Coupling identity `⟪∇_x V(x, t), σ(t) v⟫ = -⟪u*(x, t), v⟫`. -/
theorem inner_spaceGrad_diffusionAction_eq (σ : ℝ → Matrix (Fin d) (Fin m) ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    ⟪spaceGrad V x t, diffusionAction (σ t) v⟫_ℝ = -⟪optimalControl σ V x t, v⟫_ℝ := by
  rw [inner_diffusionAction_eq, optimalControl, inner_neg_left, neg_neg]

/-- Completing-the-square identity `(1/2)‖u‖² + ⟪∇_x V, σ u⟫ = -(1/2)‖u*‖² + (1/2)‖u - u*‖²`. -/
theorem half_norm_sq_add_inner_spaceGrad_diffusionAction
    (σ : ℝ → Matrix (Fin d) (Fin m) ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    (1 / 2) * ‖u‖ ^ 2 + ⟪spaceGrad V x t, diffusionAction (σ t) u⟫_ℝ =
      -(1 / 2) * ‖optimalControl σ V x t‖ ^ 2 + (1 / 2) * ‖u - optimalControl σ V x t‖ ^ 2 := by
  have hsq := norm_sub_sq_real u (optimalControl σ V x t)
  rw [inner_spaceGrad_diffusionAction_eq, real_inner_comm u (optimalControl σ V x t), hsq]; ring

/-- Classical `C^{1,2}` solution predicate for the LQ-SOC Hamilton–Jacobi–Bellman PDE on
`ℝ^d × [0, 1]`. -/
def IsHJBSolution (prob : LQOptimalControl d m) (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  IsSpaceTimeC12 (fun t x ↦ V x t) ∧ (∀ x, V x 1 = prob.g x) ∧ ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    timeDeriv V x t + ⟪spaceGrad V x t, prob.b x t⟫_ℝ +
      (1 / 2) * diffusionHessianTrace prob.σ V x t + prob.f x t -
      (1 / 2) * ‖optimalControl prob.σ V x t‖ ^ 2 = 0

/-- Definitional unfolding of `IsHJBSolution`. -/
@[simp, grind =] theorem isHJBSolution_iff (prob : LQOptimalControl d m)
    (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : IsHJBSolution prob V ↔
      IsSpaceTimeC12 (fun t x ↦ V x t) ∧ (∀ x, V x 1 = prob.g x) ∧
      ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, timeDeriv V x t + ⟪spaceGrad V x t, prob.b x t⟫_ℝ +
        (1 / 2) * diffusionHessianTrace prob.σ V x t + prob.f x t -
        (1 / 2) * ‖optimalControl prob.σ V x t‖ ^ 2 = 0 := by rfl

/-- Space-time `C^{1,2}` regularity of an HJB solution. -/
theorem IsHJBSolution.isSpaceTimeC12 {prob : LQOptimalControl d m}
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V) :
    IsSpaceTimeC12 (fun t x ↦ V x t) := hV.1

/-- Terminal boundary condition `V(x, 1) = g(x)` of an HJB solution. -/
theorem IsHJBSolution.terminal {prob : LQOptimalControl d m}
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    (x : EuclideanSpace ℝ (Fin d)) : V x 1 = prob.g x := hV.2.1 x

/-- HJB PDE residual vanishes everywhere on `ℝ^d × [0, 1]`. -/
theorem IsHJBSolution.pde {prob : LQOptimalControl d m}
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    timeDeriv V x t + ⟪spaceGrad V x t, prob.b x t⟫_ℝ +
      (1 / 2) * diffusionHessianTrace prob.σ V x t + prob.f x t -
      (1 / 2) * ‖optimalControl prob.σ V x t‖ ^ 2 = 0 := hV.2.2 x t ht

/-- Controlled-drift form of the HJB PDE under `u* = optimalControl prob.σ V`. -/
theorem IsHJBSolution.pde_optimalControl {prob : LQOptimalControl d m}
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    timeDeriv V x t + ⟪spaceGrad V x t, controlledDrift prob (optimalControl prob.σ V) x t⟫_ℝ +
      (1 / 2) * diffusionHessianTrace prob.σ V x t + prob.f x t +
      (1 / 2) * ‖optimalControl prob.σ V x t‖ ^ 2 = 0 := by
  have hpde := hV.pde x ht
  rw [controlledDrift_apply, inner_add_right, inner_spaceGrad_diffusionAction_eq,
    real_inner_self_eq_norm_sq]; linarith

/-- Cole–Hopf exponential transformation `ψ(x, t) = exp(-V(x, t))`. -/
def coleHopfTransform (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ := Real.exp (-V x t)

/-- Function-level unfolding of `coleHopfTransform`. -/
theorem coleHopfTransform_def (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    coleHopfTransform V = fun x t ↦ Real.exp (-V x t) := by rfl

/-- Pointwise evaluation of `coleHopfTransform`. -/
@[simp, grind =] theorem coleHopfTransform_apply (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : coleHopfTransform V x t = Real.exp (-V x t) := by rfl

/-- `coleHopfTransform V x t` is strictly positive everywhere. -/
theorem coleHopfTransform_pos (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : 0 < coleHopfTransform V x t := Real.exp_pos _

/-- `coleHopfTransform V x t` is nonzero everywhere. -/
theorem coleHopfTransform_ne_zero (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : coleHopfTransform V x t ≠ 0 := Real.exp_ne_zero _

/-- Space-time `C^{1,2}` regularity is preserved under the Cole–Hopf transformation. -/
theorem isSpaceTimeC12_coleHopfTransform {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hV : IsSpaceTimeC12 (fun t x ↦ V x t)) :
    IsSpaceTimeC12 (fun t x ↦ coleHopfTransform V x t) := by
  have hcexp : Continuous (Function.uncurry fun t x ↦ Real.exp (-V x t)) :=
    Real.continuous_exp.comp (continuous_neg.comp hV.continuous)
  have hV_diff : ∀ t x, DifferentiableAt ℝ (fun y ↦ V y t) x :=
    fun t x ↦ ((hV.2.2.1 t).differentiable (by norm_num)) x
  have hf1 : ∀ t y, fderiv ℝ (fun z ↦ coleHopfTransform V z t) y =
      (-Real.exp (-V y t)) • fderiv ℝ (fun z ↦ V z t) y := by
    intro t y
    have hd : HasFDerivAt (fun z ↦ Real.exp (-V z t))
        (Real.exp (-V y t) • -fderiv ℝ (fun z ↦ V z t) y) y :=
      (hV_diff t y).hasFDerivAt.neg.exp
    simp only [coleHopfTransform_apply]
    rw [hd.fderiv, smul_neg, neg_smul]
  refine ⟨fun x ↦ ((hV.1 x).neg).exp, ?_, fun t ↦ ((hV.2.2.1 t).neg).exp, ?_, ?_⟩
  · have heq : (Function.uncurry fun t x ↦ deriv (fun s ↦ coleHopfTransform V x s) t) =
        fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          -Real.exp (-V p.2 p.1) * deriv (fun s ↦ V p.2 s) p.1 := by
      ext ⟨t, x⟩
      have hd : HasDerivAt (fun s ↦ Real.exp (-V x s))
          (Real.exp (-V x t) * -deriv (fun s ↦ V x s) t) t :=
        ((hV.1 x t).hasDerivAt.neg).exp
      simp only [Function.uncurry_apply_pair, coleHopfTransform_apply]
      rw [hd.deriv]; ring
    rw [heq]; exact (continuous_neg.comp hcexp).mul hV.2.1
  · have heq : (Function.uncurry fun t x ↦ fderiv ℝ (fun y ↦ coleHopfTransform V y t) x) =
        fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          (-Real.exp (-V p.2 p.1)) • fderiv ℝ (fun y ↦ V y p.1) p.2 := by
      funext ⟨t, x⟩; exact hf1 t x
    rw [heq]; exact (continuous_neg.comp hcexp).smul hV.2.2.2.1
  · have hDF_diff : ∀ t x, DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun z ↦ V z t) y) x := by
      intro t x
      have hc2 : ContDiff ℝ ((1 : ℕ) + 1) (fun z ↦ V z t) := hV.2.2.1 t
      exact ((hc2.fderiv_right (m := (1 : ℕ)) le_rfl).differentiable (by norm_num)) x
    have heq : (Function.uncurry fun t x ↦
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ coleHopfTransform V z t) y) x) =
        fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          (-Real.exp (-V p.2 p.1)) • fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ V z p.1) y) p.2 +
          (Real.exp (-V p.2 p.1)) •
            (fderiv ℝ (fun y ↦ V y p.1) p.2).smulRight
              (fderiv ℝ (fun y ↦ V y p.1) p.2) := by
      funext ⟨t, x⟩
      have h2 : HasFDerivAt (fun y ↦ -Real.exp (-V y t))
          (-(Real.exp (-V x t) • -fderiv ℝ (fun y ↦ V y t) x)) x :=
        ((hV_diff t x).hasFDerivAt.neg.exp).neg
      have hprod := h2.smul (hDF_diff t x).hasFDerivAt
      simp only [Function.uncurry_apply_pair]
      rw [show (fun y ↦ fderiv ℝ (fun z ↦ coleHopfTransform V z t) y) =
          (fun y ↦ -Real.exp (-V y t)) • (fun y ↦ fderiv ℝ (fun z ↦ V z t) y) from funext (hf1 t),
        hprod.fderiv]
      ext v; simp [smul_eq_mul, mul_assoc]
    rw [heq]
    refine ((continuous_neg.comp hcexp).smul hV.2.2.2.2).add (hcexp.smul ?_)
    exact (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)).continuous₂.comp₂ hV.2.2.2.1 hV.2.2.2.1

/-- Time partial derivative of `ψ = coleHopfTransform V` under space-time `C^{1,2}` regularity. -/
theorem timeDeriv_coleHopfTransform {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hV : IsSpaceTimeC12 (fun t x ↦ V x t)) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    timeDeriv (coleHopfTransform V) x t = -coleHopfTransform V x t * timeDeriv V x t := by
  have hd : HasDerivAt (fun s ↦ Real.exp (-V x s))
      (Real.exp (-V x t) * -deriv (fun s ↦ V x s) t) t := ((hV.1 x t).hasDerivAt.neg).exp
  simp only [timeDeriv_apply, coleHopfTransform_apply]; rw [hd.deriv]; ring

/-- Spatial gradient of `ψ = coleHopfTransform V` under space-time `C^{1,2}` regularity. -/
theorem spaceGrad_coleHopfTransform {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hV : IsSpaceTimeC12 (fun t x ↦ V x t)) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    spaceGrad (coleHopfTransform V) x t = (-coleHopfTransform V x t) • spaceGrad V x t := by
  ext i
  have hd : HasFDerivAt (fun y ↦ Real.exp (-V y t))
      (Real.exp (-V x t) • -fderiv ℝ (fun y ↦ V y t) x) x :=
    ((hV.2.2.1 t).differentiable (by norm_num) x).hasFDerivAt.neg.exp
  simp only [PiLp.smul_apply, spaceGrad_apply, coleHopfTransform_apply, smul_eq_mul]
  rw [hd.fderiv]; simp [smul_eq_mul]

/-- Coordinate Hessian of `ψ = coleHopfTransform V` under space-time `C^{1,2}` regularity. -/
theorem spaceTimeHessCoord_coleHopfTransform {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hV : IsSpaceTimeC12 (fun t x ↦ V x t)) (i j : Fin d)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spaceTimeHessCoord (fun s y ↦ coleHopfTransform V y s) i j t x =
      coleHopfTransform V x t *
        (spaceTimeGradCoord (fun s y ↦ V y s) j t x *
          spaceTimeGradCoord (fun s y ↦ V y s) i t x -
         spaceTimeHessCoord (fun s y ↦ V y s) i j t x) := by
  have hV_diff : ∀ y, DifferentiableAt ℝ (fun z ↦ V z t) y :=
    fun y ↦ ((hV.2.2.1 t).differentiable (by norm_num)) y
  have hc2 : ContDiff ℝ ((1 : ℕ) + 1) (fun z ↦ V z t) := hV.2.2.1 t
  have hDF := (hc2.fderiv_right (m := (1 : ℕ)) le_rfl).differentiable (by norm_num)
  have hDF_diff : DifferentiableAt ℝ
      (fun y ↦ fderiv ℝ (fun z ↦ V z t) y (EuclideanSpace.single i 1)) x :=
    (hDF x).clm_apply (differentiableAt_const _)
  have h1 : ∀ y, fderiv ℝ (fun z ↦ coleHopfTransform V z t) y (EuclideanSpace.single i 1) =
      (-Real.exp (-V y t)) * fderiv ℝ (fun z ↦ V z t) y (EuclideanSpace.single i 1) := by
    intro y
    have hd : HasFDerivAt (fun z ↦ Real.exp (-V z t))
        (Real.exp (-V y t) • -fderiv ℝ (fun z ↦ V z t) y) y := (hV_diff y).hasFDerivAt.neg.exp
    simp only [coleHopfTransform_apply]; rw [hd.fderiv]; simp [smul_eq_mul]
  have h2 : HasFDerivAt (fun y ↦ -Real.exp (-V y t))
      (-(Real.exp (-V x t) • -fderiv ℝ (fun y ↦ V y t) x)) x :=
    ((hV_diff x).hasFDerivAt.neg.exp).neg
  rw [spaceTimeHessCoord_apply,
    show (fun y ↦ fderiv ℝ (fun z ↦ coleHopfTransform V z t) y (EuclideanSpace.single i 1)) =
      (fun y ↦ -Real.exp (-V y t)) *
        (fun y ↦ fderiv ℝ (fun z ↦ V z t) y (EuclideanSpace.single i 1)) from funext h1,
    (h2.mul hDF_diff.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, neg_apply, smul_eq_mul,
    coleHopfTransform_apply, spaceTimeGradCoord_apply, spaceTimeHessCoord_apply]
  ring

/-- Diffusion Hessian trace of `ψ = coleHopfTransform V`:
`tr(σ σᵀ ∇²ψ) = ψ · (‖σᵀ ∇V‖² - tr(σ σᵀ ∇²V))`. -/
theorem diffusionHessianTrace_coleHopfTransform
    (σ : ℝ → Matrix (Fin d) (Fin m) ℝ) {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hV : IsSpaceTimeC12 (fun t x ↦ V x t)) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    diffusionHessianTrace σ (coleHopfTransform V) x t =
      coleHopfTransform V x t *
        (‖optimalControl σ V x t‖ ^ 2 - diffusionHessianTrace σ V x t) := by
  rw [diffusionHessianTrace_eq_sum_hessCoord, diffusionHessianTrace_eq_sum_hessCoord]
  have hterm (i j : Fin d) :
      spaceTimeHessCoord (fun s y ↦ coleHopfTransform V y s) i j t x *
          (∑ r : Fin m, σ t i r * σ t j r) =
        coleHopfTransform V x t *
          ((spaceTimeGradCoord (fun s y ↦ V y s) j t x *
            spaceTimeGradCoord (fun s y ↦ V y s) i t x) * (∑ r : Fin m, σ t i r * σ t j r) -
           spaceTimeHessCoord (fun s y ↦ V y s) i j t x * (∑ r : Fin m, σ t i r * σ t j r)) := by
    rw [spaceTimeHessCoord_coleHopfTransform hV]; ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  apply congr_arg (fun a ↦ coleHopfTransform V x t *
    (a - ∑ x_1 : Fin d, ∑ x_2 : Fin d,
      spaceTimeHessCoord (fun s y ↦ V y s) x_1 x_2 t x * ∑ r : Fin m, σ t x_1 r * σ t x_2 r))
  rw [PiLp.norm_sq_eq_of_L2]
  have hnorm (r : Fin m) :
      ‖optimalControl σ V x t r‖ ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d,
          (σ t i r * spaceTimeGradCoord (fun s y ↦ V y s) i t x) *
            (σ t j r * spaceTimeGradCoord (fun s y ↦ V y s) j t x) := by
    rw [Real.norm_eq_abs, sq_abs, optimalControl_coord, neg_sq, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp_rw [hnorm]
  exact (calc ∑ r : Fin m, ∑ i : Fin d, ∑ j : Fin d,
        (σ t i r * spaceTimeGradCoord (fun s y ↦ V y s) i t x) *
          (σ t j r * spaceTimeGradCoord (fun s y ↦ V y s) j t x)
      = ∑ i : Fin d, ∑ r : Fin m, ∑ j : Fin d,
          (σ t i r * spaceTimeGradCoord (fun s y ↦ V y s) i t x) *
            (σ t j r * spaceTimeGradCoord (fun s y ↦ V y s) j t x) := Finset.sum_comm
    _ = ∑ i : Fin d, ∑ j : Fin d, ∑ r : Fin m,
          (σ t i r * spaceTimeGradCoord (fun s y ↦ V y s) i t x) *
            (σ t j r * spaceTimeGradCoord (fun s y ↦ V y s) j t x) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i : Fin d, ∑ j : Fin d,
          (spaceTimeGradCoord (fun s y ↦ V y s) j t x *
            spaceTimeGradCoord (fun s y ↦ V y s) i t x) *
            ∑ r : Fin m, σ t i r * σ t j r :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring).symm

/-- **Cole–Hopf PDE Linearization (forward direction)**: if `V` solves the nonlinear HJB PDE,
then `ψ(x, t) = exp(-V(x, t))` solves the linear backward Kolmogorov / Feynman–Kac PDE
`∂_t ψ + ⟪∇_x ψ, b⟫ + (1/2) tr(σ σᵀ ∇²_x ψ) - f ψ = 0` with `ψ(x, 1) = exp(-g(x))`. -/
theorem coleHopfTransform_linearPDE_of_isHJBSolution
    {prob : LQOptimalControl d m} {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hV : IsHJBSolution prob V) :
    IsSpaceTimeC12 (fun t x ↦ coleHopfTransform V x t) ∧
    (∀ x, coleHopfTransform V x 1 = Real.exp (-prob.g x)) ∧
    ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      timeDeriv (coleHopfTransform V) x t +
        ⟪spaceGrad (coleHopfTransform V) x t, prob.b x t⟫_ℝ +
        (1 / 2) * diffusionHessianTrace prob.σ (coleHopfTransform V) x t -
        prob.f x t * coleHopfTransform V x t = 0 := by
  refine ⟨isSpaceTimeC12_coleHopfTransform hV.isSpaceTimeC12,
    fun x ↦ by simp [hV.terminal x], fun x t ht ↦ ?_⟩
  rw [timeDeriv_coleHopfTransform hV.isSpaceTimeC12, spaceGrad_coleHopfTransform hV.isSpaceTimeC12,
    inner_smul_left, conj_trivial, diffusionHessianTrace_coleHopfTransform prob.σ hV.isSpaceTimeC12]
  have hpde := hV.pde x ht; linear_combination -coleHopfTransform V x t * hpde

/-- **Cole–Hopf Equivalence Theorem**: a space-time `C^{1,2}` function `V` solves the nonlinear
HJB PDE if and only if `ψ(x, t) = exp(-V(x, t))` solves the linear backward Kolmogorov /
Feynman–Kac PDE `∂_t ψ + ⟪∇_x ψ, b⟫ + (1/2) tr(σ σᵀ ∇²_x ψ) - f ψ = 0` with
`ψ(x, 1) = exp(-g(x))`. -/
theorem isHJBSolution_iff_linearPDE_coleHopfTransform
    (prob : LQOptimalControl d m) (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (hC12 : IsSpaceTimeC12 (fun t x ↦ V x t)) :
    IsHJBSolution prob V ↔
      (∀ x, coleHopfTransform V x 1 = Real.exp (-prob.g x)) ∧
      ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        timeDeriv (coleHopfTransform V) x t +
          ⟪spaceGrad (coleHopfTransform V) x t, prob.b x t⟫_ℝ +
          (1 / 2) * diffusionHessianTrace prob.σ (coleHopfTransform V) x t -
          prob.f x t * coleHopfTransform V x t = 0 := by
  refine ⟨fun hV ↦ ⟨(coleHopfTransform_linearPDE_of_isHJBSolution hV).2.1,
      (coleHopfTransform_linearPDE_of_isHJBSolution hV).2.2⟩, fun ⟨hterm, hpde⟩ ↦ ?_⟩
  refine ⟨hC12, fun x ↦ ?_, fun x t ht ↦ ?_⟩
  · simpa [coleHopfTransform_apply] using hterm x
  · have hlin := hpde x t ht
    rw [timeDeriv_coleHopfTransform hC12, spaceGrad_coleHopfTransform hC12,
      inner_smul_left, conj_trivial, diffusionHessianTrace_coleHopfTransform prob.σ hC12] at hlin
    have hfac : -coleHopfTransform V x t *
        (timeDeriv V x t + ⟪spaceGrad V x t, prob.b x t⟫_ℝ +
          (1 / 2) * diffusionHessianTrace prob.σ V x t + prob.f x t -
          (1 / 2) * ‖optimalControl prob.σ V x t‖ ^ 2) = 0 := by linarith
    rw [mul_eq_zero, neg_eq_zero] at hfac
    exact hfac.resolve_left (coleHopfTransform_ne_zero V x t)

end HJBAndColeHopf

/-! ### Section 4: Controlled Diffusion Realizations and HJB Verification -/

section ControlledDiffusionAndVerification

variable {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P_u : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ}

/-- Strong solution realization of the controlled LQ-SOC SDE
`dX_t = (b(X_t, t) + σ(t) u(X_t, t)) dt + σ(t) dB_t` on `[0, 1]` driven by `hB`. -/
def IsControlledDiffusion (prob : LQOptimalControl d m)
    (hB : IsFilteredIndepPreBrownian ℱ B P_u)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ r : Fin m, ∀ᵐ ω ∂P_u, Continuous (fun t ↦ B r t ω)) ∧ IsStronglyPredictable ℱ X ∧
  (∀ᵐ ω ∂P_u, Continuous (fun t ↦ X t ω)) ∧
  (∀ (i : Fin d) (r : Fin m), LocallyBrownianIntegrable ℱ P_u (fun s _ ↦ prob.σ (s : ℝ) i r)) ∧
  (∀ i : Fin d, ∀ᵐ ω ∂P_u,
    IntegrableOn (fun s ↦ controlledDrift prob u (X s ω) (s : ℝ) i) (Set.Iic 1) nnvolume) ∧
  (∀ᵐ ω ∂P_u, ∀ t ≤ (1 : ℝ≥0), ∀ i : Fin d,
    X t ω i = X 0 ω i + multiLocalItoIntegral hB (fun r s _ ↦ prob.σ (s : ℝ) i r) t ω +
      ∫ s in Set.Iic t, controlledDrift prob u (X s ω) (s : ℝ) i ∂nnvolume)

/-- Definitional unfolding of `IsControlledDiffusion`. -/
@[simp, grind =] theorem isControlledDiffusion_iff (prob : LQOptimalControl d m)
    (hB : IsFilteredIndepPreBrownian ℱ B P_u)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : IsControlledDiffusion prob hB u X ↔
      (∀ r : Fin m, ∀ᵐ ω ∂P_u, Continuous (fun t ↦ B r t ω)) ∧ IsStronglyPredictable ℱ X ∧
      (∀ᵐ ω ∂P_u, Continuous (fun t ↦ X t ω)) ∧
      (∀ (i : Fin d) (r : Fin m),
        LocallyBrownianIntegrable ℱ P_u (fun s _ ↦ prob.σ (s : ℝ) i r)) ∧
      (∀ i : Fin d, ∀ᵐ ω ∂P_u,
        IntegrableOn (fun s ↦ controlledDrift prob u (X s ω) (s : ℝ) i) (Set.Iic 1) nnvolume) ∧
      (∀ᵐ ω ∂P_u, ∀ t ≤ (1 : ℝ≥0), ∀ i : Fin d,
        X t ω i = X 0 ω i + multiLocalItoIntegral hB (fun r s _ ↦ prob.σ (s : ℝ) i r) t ω +
          ∫ s in Set.Iic t, controlledDrift prob u (X s ω) (s : ℝ) i ∂nnvolume) := by rfl

/-- Increment space-time Itô formula on `Ioc t s` (`t ≤ s ≤ 1`) along a controlled diffusion. -/
theorem IsControlledDiffusion.ito_formula_sub {prob : LQOptimalControl d m}
    {hB : IsFilteredIndepPreBrownian ℱ B P_u}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsControlledDiffusion prob hB u X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsSpaceTimeC12 (fun r y ↦ V y r))
    {t s : ℝ≥0} (hts : t ≤ s) (hs1 : s ≤ 1) :
    ∀ᵐ ω ∂P_u, V (X s ω) (s : ℝ) - V (X t ω) (t : ℝ) =
      multiLocalItoIntegral hB (fun r τ ω' ↦ (Set.Ioc t s).indicator (fun _ ↦
        ∑ i : Fin d, spaceTimeGradCoord (fun r' y ↦ V y r') i (τ : ℝ) (X τ ω') *
          prob.σ (τ : ℝ) i r) τ) s ω +
      ∫ τ in Set.Ioc t s, (timeDeriv V (X τ ω) (τ : ℝ) +
        ⟪spaceGrad V (X τ ω) (τ : ℝ), controlledDrift prob u (X τ ω) (τ : ℝ)⟫_ℝ +
        (1 / 2) * diffusionHessianTrace prob.σ V (X τ ω) (τ : ℝ)) ∂nnvolume := by
  obtain ⟨hcB, hX_pred, hcX, hσ, hb, hsde⟩ := hX
  filter_upwards [hB.ito_formula_spacetime_multidim_sub hcB hV hts hs1 hX_pred hcX hσ hb hsde]
    with ω hito
  rw [hito]; congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
  rw [timeDeriv_eq_spaceTimeTimeDeriv, inner_spaceGrad_eq_sum,
    diffusionHessianTrace_eq_sum_hessCoord]

/-- Private helper: finite sums of `IntegrableOn` functions are `IntegrableOn`. -/
private lemma integrableOn_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (I : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ I, IntegrableOn (f i) s μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ I, f i x) s μ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a I)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Private helper: pathwise `nnvolume`-integrability on `Set.Ioc t s` (`s ≤ 1`) of the
space-time Itô drift generator along a controlled diffusion. -/
private lemma ae_integrableOn_itoDrift_Ioc {prob : LQOptimalControl d m}
    {hB : IsFilteredIndepPreBrownian ℱ B P_u}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsControlledDiffusion prob hB u X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsSpaceTimeC12 (fun r y ↦ V y r))
    {t s : ℝ≥0} (hs1 : s ≤ 1) :
    ∀ᵐ ω ∂P_u, IntegrableOn (fun τ : ℝ≥0 ↦ timeDeriv V (X τ ω) (τ : ℝ) +
      ⟪spaceGrad V (X τ ω) (τ : ℝ), controlledDrift prob u (X τ ω) (τ : ℝ)⟫_ℝ +
      (1 / 2) * diffusionHessianTrace prob.σ V (X τ ω) (τ : ℝ)) (Set.Ioc t s) nnvolume := by
  obtain ⟨_, _, hcX, hσ, hb, _⟩ := hX
  filter_upwards [hcX, ae_all_iff.mpr hb,
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun r ↦ (hσ i r).ae_integrableOn_sq]
    with ω hcXω hbω hσsqω
  have hpath : Continuous (fun τ : ℝ≥0 ↦ ((τ : ℝ), X τ ω)) := NNReal.continuous_coe.prodMk hcXω
  have ht_int : IntegrableOn (fun τ : ℝ≥0 ↦ timeDeriv V (X τ ω) (τ : ℝ))
      (Set.Ioc t s) nnvolume :=
    ((hV.continuous_spaceTimeTimeDeriv.comp hpath).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hgrad_int : IntegrableOn (fun τ : ℝ≥0 ↦
      ⟪spaceGrad V (X τ ω) (τ : ℝ), controlledDrift prob u (X τ ω) (τ : ℝ)⟫_ℝ)
      (Set.Ioc t s) nnvolume := by
    simp_rw [inner_spaceGrad_eq_sum]
    refine integrableOn_finset_sum Finset.univ fun i _ ↦ ?_
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hV.continuous_spaceTimeGradCoord i).comp hpath).continuousOn (s := Set.Icc t s)
    have hbi := (hbω i).mono_set (s := Set.Ioc t s)
      (Set.Ioc_subset_Iic_self.trans (Set.Iic_subset_Iic.mpr hs1))
    exact (hbi.norm.const_mul C).mono'
      (((hV.continuous_spaceTimeGradCoord i).comp hpath).aestronglyMeasurable.mul
        hbi.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using hC τ (Set.Ioc_subset_Icc_self hτ)) (abs_nonneg _))
  have hhess_int : IntegrableOn (fun τ : ℝ≥0 ↦
      (1 / 2) * diffusionHessianTrace prob.σ V (X τ ω) (τ : ℝ)) (Set.Ioc t s) nnvolume := by
    simp_rw [diffusionHessianTrace_eq_sum_hessCoord]
    refine Integrable.const_mul (integrableOn_finset_sum Finset.univ fun i _ ↦
      integrableOn_finset_sum Finset.univ fun j _ ↦ ?_) (1 / 2)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hV.continuous_spaceTimeHessCoord i j).comp hpath).continuousOn (s := Set.Icc t s)
    have hcross_int : IntegrableOn
        (fun τ : ℝ≥0 ↦ ∑ r : Fin m, prob.σ (τ : ℝ) i r * prob.σ (τ : ℝ) j r)
        (Set.Ioc t s) nnvolume := by
      refine integrableOn_finset_sum Finset.univ fun r _ ↦ ?_
      have hsub : Set.Ioc t s ⊆ Set.Ioc 0 1 := Set.Ioc_subset_Ioc bot_le hs1
      have hmeas_r : AEStronglyMeasurable (fun τ : ℝ≥0 ↦ prob.σ (τ : ℝ) i r * prob.σ (τ : ℝ) j r)
          (nnvolume.restrict (Set.Ioc t s)) :=
        (((hσ i r).isStronglyPredictable.mul (hσ j r).isStronglyPredictable).mono
          ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk (measurable_const (a := ω))) |>.aestronglyMeasurable
      exact (((hσsqω i r 1).mono_set hsub).add ((hσsqω j r 1).mono_set hsub)).mono' hmeas_r
        (.of_forall fun τ ↦ by
          rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
          nlinarith [sq_nonneg (|prob.σ (τ : ℝ) i r| - |prob.σ (τ : ℝ) j r|),
            sq_abs (prob.σ (τ : ℝ) i r), sq_abs (prob.σ (τ : ℝ) j r)])
    exact (hcross_int.norm.const_mul C).mono'
      (((hV.continuous_spaceTimeHessCoord i j).comp hpath).aestronglyMeasurable.mul
        hcross_int.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using hC τ (Set.Ioc_subset_Icc_self hτ)) (abs_nonneg _))
  exact (ht_int.add hgrad_int).add hhess_int

/-- Private helper: a `BrownianIntegrable` integrand supported on `Set.Ioc t s` (`t ≤ s`) yields
a `multiLocalItoIntegral` at time `s` with zero `ℱ t`-conditional expectation and integrability. -/
private lemma condExp_multiLocalItoIntegral_Ioc_eq_zero
    (hB : IsFilteredIndepPreBrownian ℱ B P_u)
    (hcB : ∀ r : Fin m, ∀ᵐ ω ∂P_u, Continuous (fun τ ↦ B r τ ω))
    {H : Fin m → ℝ≥0 → Ω → ℝ} (hH : ∀ r : Fin m, BrownianIntegrable ℱ P_u (H r))
    {t s : ℝ≥0} (hts : t ≤ s) :
    Integrable (multiLocalItoIntegral hB
        (fun r τ ω' ↦ (Set.Ioc t s).indicator (fun _ ↦ H r τ ω') τ) s) P_u ∧
    P_u[multiLocalItoIntegral hB
        (fun r τ ω' ↦ (Set.Ioc t s).indicator (fun _ ↦ H r τ ω') τ) s | ℱ t] =ᵐ[P_u] 0 := by
  classical
  have := hB.isProbabilityMeasure
  let H_ind : Fin m → ℝ≥0 → Ω → ℝ := fun r τ ω' ↦ (Set.Ioc t s).indicator (fun _ ↦ H r τ ω') τ
  have heq_ind (r : Fin m) : H_ind r =
      (fun (τ : ℝ≥0) ω' ↦ if (τ : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0) then H r τ ω' else 0) -
      (fun (τ : ℝ≥0) ω' ↦ if (τ : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) then H r τ ω' else 0) := by
    ext τ ω'; dsimp only [H_ind, Pi.sub_apply]; simp only [WithTop.coe_le_coe]
    split_ifs with h1 h2 h3
    · rw [Set.indicator_of_notMem (fun h ↦ h2.not_gt (Set.mem_Ioc.mp h).1), sub_self]
    · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨lt_of_not_ge h2, h1⟩), sub_zero]
    · exact absurd (h3.trans hts) h1
    · rw [Set.indicator_of_notMem (fun h ↦ h1 (Set.mem_Ioc.mp h).2), sub_self]
  have hH_ind (r : Fin m) : BrownianIntegrable ℱ P_u (H_ind r) := by
    rw [heq_ind r]
    have hsp_s := ((hH r).ite_le (isStoppingTime_const ℱ s)).isStronglyPredictable
    have hsp_t := ((hH r).ite_le (isStoppingTime_const ℱ t)).isStronglyPredictable
    exact ((hH r).ite_le (isStoppingTime_const ℱ s)).add
      (((hH r).ite_le (isStoppingTime_const ℱ t)).const_mul (-1)) |>.congr (hsp_s.sub hsp_t)
      (fun _ ↦ .of_forall fun ⟨_, _⟩ ↦ by simp [sub_eq_add_neg])
  have hmart := hB.martingale_indepMultiIto hcB hH_ind
  have hindist := hB.multiLocalItoIntegral_eq_indepMultiIto_indist hcB hH_ind
  have hs_ae := hindist.ae_eq_eval s
  have ht_local : multiLocalItoIntegral hB H_ind t =ᵐ[P_u] 0 := by
    have hcoord (r : Fin m) :
        (hB.coord_isFilteredPreBrownianReal r).localItoIntegral (H_ind r) t =ᵐ[P_u] 0 := by
      let hHr := (hH r).locallyBrownianIntegrable
      let hsStop := isStoppingTime_const ℱ s
      let htStop := isStoppingTime_const ℱ t
      have h1 := ((hB.coord_isFilteredPreBrownianReal r).localItoIntegral_sub_indist (hcB r)
        (hHr.ite_le hsStop) (hHr.ite_le htStop)).ae_eq_eval t
      have h2 := ((hB.coord_isFilteredPreBrownianReal r).localItoIntegral_ite_le_indist (hcB r)
        hHr hsStop).ae_eq_eval t
      have h3 := ((hB.coord_isFilteredPreBrownianReal r).localItoIntegral_ite_le_indist (hcB r)
        hHr htStop).ae_eq_eval t
      filter_upwards [h1, h2, h3] with ω e1 e2 e3
      rw [heq_ind r]; dsimp only [Pi.sub_apply] at e1 ⊢
      rw [e1, e2, e3, stoppedProcess_eq_of_le (τ := fun _ : Ω ↦ (s : WithTop ℝ≥0))
        (WithTop.coe_le_coe.mpr hts), stoppedProcess_eq_of_le (τ := fun _ : Ω ↦ (t : WithTop ℝ≥0))
        (WithTop.coe_le_coe.mpr le_rfl), sub_self]; rfl
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω
    simp [multiLocalItoIntegral_apply, Finset.sum_eq_zero fun r _ ↦ hω r]
  have ht_zero := (hindist.ae_eq_eval t).symm.trans ht_local
  refine ⟨(hmart.integrable s).congr hs_ae.symm, ?_⟩
  filter_upwards [condExp_congr_ae hs_ae, hmart.condExp_ae_eq hts, ht_zero] with ω h1 h2 h3
  rw [h1, h2, h3]

/-- Private helper: pathwise cost decomposition into `V(X_t, t)`, the zero-mean stochastic
integral, and the quadratic control optimality gap `(1/2) ∫_t^1 ‖u - u*‖² ds`. -/
private lemma ae_cost_eq_add_gap {prob : LQOptimalControl d m}
    {hB : IsFilteredIndepPreBrownian ℱ B P_u}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsControlledDiffusion prob hB u X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    {t : ℝ≥0} (ht1 : t ≤ 1)
    (hu_path : ∀ᵐ ω ∂P_u, IntegrableOn (fun τ ↦ ‖u (X τ ω) (τ : ℝ)‖ ^ 2) (Set.Ioc t 1) nnvolume)
    (hf_path : ∀ᵐ ω ∂P_u, IntegrableOn (fun τ ↦ prob.f (X τ ω) (τ : ℝ)) (Set.Ioc t 1) nnvolume) :
    (fun ω ↦ controlEffort u X t 1 ω + workFunctional prob X t ω) =ᵐ[P_u] fun ω ↦
      (V (X t ω) (t : ℝ) +
        multiLocalItoIntegral hB (fun r τ ω' ↦ (Set.Ioc t 1).indicator (fun _ ↦
          ∑ i : Fin d, spaceTimeGradCoord (fun r' y ↦ V y r') i (τ : ℝ) (X τ ω') *
            prob.σ (τ : ℝ) i r) τ) 1 ω) +
      (1 / 2) * ∫ τ in Set.Ioc t 1,
        ‖u (X τ ω) (τ : ℝ) - optimalControl prob.σ V (X τ ω) (τ : ℝ)‖ ^ 2 ∂nnvolume := by
  filter_upwards [hX.ito_formula_sub hV.isSpaceTimeC12 ht1 le_rfl,
    ae_integrableOn_itoDrift_Ioc (t := t) (s := 1) hX hV.isSpaceTimeC12 le_rfl,
    hu_path, hf_path] with ω hito hDω huω hfω
  have hsplit :
      ∫ τ in Set.Ioc t 1, ((1 / 2) * ‖u (X τ ω) (τ : ℝ)‖ ^ 2 + prob.f (X τ ω) (τ : ℝ) +
        (timeDeriv V (X τ ω) (τ : ℝ) +
          ⟪spaceGrad V (X τ ω) (τ : ℝ), controlledDrift prob u (X τ ω) (τ : ℝ)⟫_ℝ +
          (1 / 2) * diffusionHessianTrace prob.σ V (X τ ω) (τ : ℝ))) ∂nnvolume =
      ∫ τ in Set.Ioc t 1,
        ((1 / 2) * ‖u (X τ ω) (τ : ℝ) - optimalControl prob.σ V (X τ ω) (τ : ℝ)‖ ^ 2)
        ∂nnvolume := by
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    have hpde := hV.pde (X τ ω) ⟨τ.coe_nonneg, NNReal.coe_le_coe.mpr hτ.2⟩
    have hsq := half_norm_sq_add_inner_spaceGrad_diffusionAction prob.σ V (X τ ω) (τ : ℝ)
      (u (X τ ω) (τ : ℝ))
    rw [controlledDrift_apply, inner_add_right]; linarith
  have hint_lhs :
      ((1 / 2) * ∫ τ in Set.Ioc t 1, ‖u (X τ ω) (τ : ℝ)‖ ^ 2 ∂nnvolume +
       ∫ τ in Set.Ioc t 1, prob.f (X τ ω) (τ : ℝ) ∂nnvolume) +
      (∫ τ in Set.Ioc t 1, (timeDeriv V (X τ ω) (τ : ℝ) +
        ⟪spaceGrad V (X τ ω) (τ : ℝ), controlledDrift prob u (X τ ω) (τ : ℝ)⟫_ℝ +
        (1 / 2) * diffusionHessianTrace prob.σ V (X τ ω) (τ : ℝ)) ∂nnvolume) =
      ∫ τ in Set.Ioc t 1, ((1 / 2) * ‖u (X τ ω) (τ : ℝ)‖ ^ 2 + prob.f (X τ ω) (τ : ℝ) +
        (timeDeriv V (X τ ω) (τ : ℝ) +
          ⟪spaceGrad V (X τ ω) (τ : ℝ), controlledDrift prob u (X τ ω) (τ : ℝ)⟫_ℝ +
          (1 / 2) * diffusionHessianTrace prob.σ V (X τ ω) (τ : ℝ))) ∂nnvolume := by
    rw [← integral_const_mul, ← integral_add (huω.const_mul (1 / 2)) hfω]
    exact (integral_add ((huω.const_mul (1 / 2)).add hfω) hDω).symm
  dsimp only [controlEffort, workFunctional] at hito ⊢
  rw [NNReal.coe_one, hV.terminal (X 1 ω)] at hito; rw [integral_const_mul] at hsplit; linarith

/-- Private helper: `ℱ t`-conditional expectation of `V(X_t, t)` along an adapted path `X`. -/
private lemma condExp_value_eq {prob : LQOptimalControl d m}
    {hB : IsFilteredIndepPreBrownian ℱ B P_u}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsControlledDiffusion prob hB u X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    (t : ℝ≥0) (hV_int : Integrable (fun ω ↦ V (X t ω) (t : ℝ)) P_u) :
    P_u[fun ω ↦ V (X t ω) (t : ℝ) | ℱ t] = fun ω ↦ V (X t ω) (t : ℝ) := by
  have := hB.isProbabilityMeasure
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ V y (t : ℝ)) :=
    hV.isSpaceTimeC12.continuous.comp ((continuous_const (y := (t : ℝ))).prodMk continuous_id)
  exact condExp_of_stronglyMeasurable (ℱ.le t)
    (hcont.comp_stronglyMeasurable (hX.2.1.stronglyAdapted t)) hV_int

/-- **HJB Verification Theorem (Suboptimality Inequality)**: if `V` is a classical `C^{1,2}`
solution to the HJB PDE (`IsHJBSolution prob V`), then along any controlled diffusion `X` under
control `u`, the conditional future cost satisfies `V(X_t, t) ≤ J(u; ℱ_t)` almost surely. -/
theorem condCostFunctional_ge_of_isHJBSolution {prob : LQOptimalControl d m}
    {hB : IsFilteredIndepPreBrownian ℱ B P_u}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsControlledDiffusion prob hB u X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V) {t : ℝ≥0} (ht1 : t ≤ 1)
    (hV_int : Integrable (fun ω ↦ V (X t ω) (t : ℝ)) P_u)
    (hCost_int : Integrable (fun ω ↦ controlEffort u X t 1 ω + workFunctional prob X t ω) P_u)
    (hu_path : ∀ᵐ ω ∂P_u, IntegrableOn (fun τ ↦ ‖u (X τ ω) (τ : ℝ)‖ ^ 2) (Set.Ioc t 1) nnvolume)
    (hf_path : ∀ᵐ ω ∂P_u, IntegrableOn (fun τ ↦ prob.f (X τ ω) (τ : ℝ)) (Set.Ioc t 1) nnvolume)
    (hStoch : ∀ r : Fin m, BrownianIntegrable ℱ P_u (fun τ ω' ↦
      ∑ i : Fin d, spaceTimeGradCoord (fun r' y ↦ V y r') i (τ : ℝ) (X τ ω') *
        prob.σ (τ : ℝ) i r)) :
    (fun ω ↦ V (X t ω) (t : ℝ)) ≤ᵐ[P_u] condCostFunctional prob P_u ℱ u X t := by
  have := hB.isProbabilityMeasure
  let M : Ω → ℝ := multiLocalItoIntegral hB (fun r τ ω' ↦ (Set.Ioc t 1).indicator (fun _ ↦
    ∑ i : Fin d, spaceTimeGradCoord (fun r' y ↦ V y r') i (τ : ℝ) (X τ ω') *
      prob.σ (τ : ℝ) i r) τ) 1
  let Gap : Ω → ℝ := fun ω ↦ (1 / 2) * ∫ τ in Set.Ioc t 1,
    ‖u (X τ ω) (τ : ℝ) - optimalControl prob.σ V (X τ ω) (τ : ℝ)‖ ^ 2 ∂nnvolume
  obtain ⟨hM_int, hM_ce⟩ := condExp_multiLocalItoIntegral_Ioc_eq_zero hB hX.1 hStoch ht1
  have hcost_eq := ae_cost_eq_add_gap hX hV ht1 hu_path hf_path
  have hGap_int : Integrable Gap P_u :=
    (hCost_int.sub (hV_int.add hM_int)).congr (hcost_eq.mono fun ω hω ↦ by
      dsimp only [Gap, M, Pi.sub_apply, Pi.add_apply] at hω ⊢; linarith)
  have hGap_nn : 0 ≤ᵐ[P_u] Gap := .of_forall fun ω ↦
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hce_V := condExp_value_eq hX hV t hV_int
  filter_upwards [condExp_congr_ae hcost_eq, condExp_add (hV_int.add hM_int) hGap_int (ℱ t),
    condExp_add hV_int hM_int (ℱ t), hM_ce, condExp_nonneg (m := ℱ t) hGap_nn]
    with ω h1 h2 h3 h4 h5
  rw [condCostFunctional_apply]
  change P_u[fun ω' ↦ controlEffort u X t 1 ω' + workFunctional prob X t ω' | ℱ t] ω ≥
    V (X t ω) (t : ℝ)
  rw [h1]; change P_u[(fun ω' ↦ V (X t ω') (t : ℝ)) + M + Gap | ℱ t] ω ≥ V (X t ω) (t : ℝ)
  rw [h2]; dsimp only [Pi.add_apply]; rw [h3, hce_V]; dsimp only [M, Pi.add_apply] at h4 ⊢
  rw [h4]; dsimp only [Pi.zero_apply] at h5 ⊢; linarith

/-- **HJB Verification Theorem (Attainment by `u*`)**: under `u* = optimalControl prob.σ V`,
equality holds: `condCostFunctional prob P_u ℱ u* X t =ᵐ[P_u] fun ω ↦ V (X t ω) (t : ℝ)`. -/
theorem condCostFunctional_optimalControl_eq_of_isHJBSolution {prob : LQOptimalControl d m}
    {hB : IsFilteredIndepPreBrownian ℱ B P_u} {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsControlledDiffusion prob hB (optimalControl prob.σ V) X)
    (hV : IsHJBSolution prob V) {t : ℝ≥0} (ht1 : t ≤ 1)
    (hV_int : Integrable (fun ω ↦ V (X t ω) (t : ℝ)) P_u)
    (hCost_int : Integrable (fun ω ↦
      controlEffort (optimalControl prob.σ V) X t 1 ω + workFunctional prob X t ω) P_u)
    (hf_path : ∀ᵐ ω ∂P_u, IntegrableOn (fun τ ↦ prob.f (X τ ω) (τ : ℝ)) (Set.Ioc t 1) nnvolume)
    (hStoch : ∀ r : Fin m, BrownianIntegrable ℱ P_u (fun τ ω' ↦
      ∑ i : Fin d, spaceTimeGradCoord (fun r' y ↦ V y r') i (τ : ℝ) (X τ ω') *
        prob.σ (τ : ℝ) i r)) :
    condCostFunctional prob P_u ℱ (optimalControl prob.σ V) X t =ᵐ[P_u]
      fun ω ↦ V (X t ω) (t : ℝ) := by
  have := hB.isProbabilityMeasure
  let M : Ω → ℝ := multiLocalItoIntegral hB (fun r τ ω' ↦ (Set.Ioc t 1).indicator (fun _ ↦
    ∑ i : Fin d, spaceTimeGradCoord (fun r' y ↦ V y r') i (τ : ℝ) (X τ ω') *
      prob.σ (τ : ℝ) i r) τ) 1
  obtain ⟨_, hM_ce⟩ := condExp_multiLocalItoIntegral_Ioc_eq_zero hB hX.1 hStoch ht1
  have hu_path : ∀ᵐ ω ∂P_u, IntegrableOn (fun τ : ℝ≥0 ↦
      ‖optimalControl prob.σ V (X τ ω) (τ : ℝ)‖ ^ 2) (Set.Ioc t 1) nnvolume := by
    filter_upwards [hX.2.2.1, ae_all_iff.mpr fun i ↦
      ae_all_iff.mpr fun r ↦ (hX.2.2.2.1 i r).ae_integrableOn_sq] with ω hcXω hσsqω
    have hpath : Continuous (fun τ : ℝ≥0 ↦ ((τ : ℝ), X τ ω)) := NNReal.continuous_coe.prodMk hcXω
    simp_rw [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    refine integrableOn_finset_sum Finset.univ fun r _ ↦ ?_
    simp_rw [optimalControl_coord, neg_sq]
    have hterm_meas (i : Fin d) : AEStronglyMeasurable (fun τ : ℝ≥0 ↦
        prob.σ (τ : ℝ) i r * spaceTimeGradCoord (fun s y ↦ V y s) i (τ : ℝ) (X τ ω))
        (nnvolume.restrict (Set.Ioc t 1)) :=
      (((hX.2.2.2.1 i r).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable.mul
        ((hV.isSpaceTimeC12.continuous_spaceTimeGradCoord i).comp hpath).aestronglyMeasurable
    have hsum_int : IntegrableOn (fun τ : ℝ≥0 ↦ (d : ℝ) * ∑ i : Fin d,
        (prob.σ (τ : ℝ) i r * spaceTimeGradCoord (fun s y ↦ V y s) i (τ : ℝ) (X τ ω)) ^ 2)
        (Set.Ioc t 1) nnvolume := by
      refine Integrable.const_mul (integrableOn_finset_sum Finset.univ fun i _ ↦ ?_) (d : ℝ)
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hV.isSpaceTimeC12.continuous_spaceTimeGradCoord i).comp hpath).continuousOn
        (s := Set.Icc t 1)
      have hsi : IntegrableOn (fun s : ℝ≥0 ↦ prob.σ (s : ℝ) i r ^ 2) (Set.Ioc t 1) nnvolume :=
        (hσsqω i r 1).mono_set (Set.Ioc_subset_Ioc bot_le le_rfl)
      exact (hsi.const_mul (C ^ 2)).mono' ((hterm_meas i).pow 2)
        ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, mul_comm]
          have hCi : |spaceTimeGradCoord (fun s y ↦ V y s) i (τ : ℝ) (X τ ω)| ≤ C := by
            simpa [Real.norm_eq_abs] using hC τ (Set.Ioc_subset_Icc_self hτ)
          exact mul_le_mul_of_nonneg_right
            (sq_le_sq.mpr (by rwa [abs_of_nonneg ((abs_nonneg _).trans hCi)])) (sq_nonneg _))
    exact hsum_int.mono'
      ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ hterm_meas i).pow 2)
      (.of_forall fun τ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hcs : ∀ (s : Finset (Fin d)) (g : Fin d → ℝ),
            (∑ i ∈ s, g i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, g i ^ 2 := by
          intro s g; induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,
              Finset.sum_insert ha]
            have hcross : 2 * (g a * ∑ i ∈ s, g i) ≤ (s.card : ℝ) * g a ^ 2 + ∑ i ∈ s, g i ^ 2 := by
              have hsum_le : 2 * (g a * ∑ i ∈ s, g i) = ∑ i ∈ s, (2 * (g a * g i)) := by
                rw [← mul_assoc, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
              have hsq_sum : ∑ i ∈ s, (2 * (g a * g i)) ≤ ∑ i ∈ s, (g a ^ 2 + g i ^ 2) :=
                Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (g a - g i)]
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsq_sum; linarith
            nlinarith
        simpa using hcs Finset.univ fun i : Fin d ↦
          prob.σ (τ : ℝ) i r * spaceTimeGradCoord (fun s y ↦ V y s) i (τ : ℝ) (X τ ω))
  have hcost_eq :
      (fun ω ↦ controlEffort (optimalControl prob.σ V) X t 1 ω + workFunctional prob X t ω) =ᵐ[P_u]
        fun ω ↦ V (X t ω) (t : ℝ) + M ω := by
    filter_upwards [ae_cost_eq_add_gap hX hV ht1 hu_path hf_path] with ω hω
    simpa [M] using hω
  have hce_V := condExp_value_eq hX hV t hV_int
  have hM_int : Integrable M P_u := (hCost_int.sub hV_int).congr
    (hcost_eq.mono fun ω hω ↦ by dsimp only [Pi.sub_apply] at hω ⊢; linarith)
  filter_upwards [condExp_congr_ae hcost_eq, condExp_add hV_int hM_int (ℱ t), hM_ce]
    with ω h1 h2 h3
  rw [condCostFunctional_apply, h1]
  change P_u[(fun ω' ↦ V (X t ω') (t : ℝ)) + M | ℱ t] ω = V (X t ω) (t : ℝ)
  rw [h2]; dsimp only [Pi.add_apply]; rw [h3, hce_V]; dsimp only [Pi.zero_apply]; ring

end ControlledDiffusionAndVerification

/-! ### Section 5: PI-VM Bootstrapping Functionals, Losses, and Evaluation Metrics -/

section PIVMDefinitions

section PinnedAndHorizon

variable {d m : ℕ} {Ω : Type*}

/-- Terminal-pinned value function `Ṽ(x, s) = V(x, s)` if `s < 1` and `g(x)` otherwise. -/
def pinnedValue (g : EuclideanSpace ℝ (Fin d) → ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℝ := if s < 1 then V x s else g x

/-- Function-level unfolding of `pinnedValue`. -/
theorem pinnedValue_def (g : EuclideanSpace ℝ (Fin d) → ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    pinnedValue g V = fun x s ↦ if s < 1 then V x s else g x := by rfl

/-- Pointwise evaluation of `pinnedValue`. -/
@[simp, grind =] theorem pinnedValue_apply (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    pinnedValue g V x s = if s < 1 then V x s else g x := by rfl

/-- If `V x 1 = g x`, then `pinnedValue g V x s = V x s` for all `s ≤ 1`. -/
theorem pinnedValue_eq_of_terminal {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hterm : ∀ y, V y 1 = g y)
    (x : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : s ≤ 1) : pinnedValue g V x s = V x s := by
  by_cases hlt : s < 1
  · simp [pinnedValue, hlt]
  · obtain rfl : s = 1 := le_antisymm hs (not_lt.mp hlt); simp [pinnedValue, hterm]

/-- Short-horizon pathwise running cost `Ŵ(X_{[t, s]}) = ∫_t^s f(X_r, r) dr` on `(t, s]`. -/
def segmentWork (prob : LQOptimalControl d m) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (t s : ℝ≥0) (ω : Ω) : ℝ := ∫ r in Set.Ioc t s, prob.f (X r ω) (r : ℝ) ∂nnvolume

/-- Function-level unfolding of `segmentWork`. -/
theorem segmentWork_def (prob : LQOptimalControl d m) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (t s : ℝ≥0) : segmentWork prob X t s =
      fun ω ↦ ∫ r in Set.Ioc t s, prob.f (X r ω) (r : ℝ) ∂nnvolume := by rfl

/-- Pointwise evaluation of `segmentWork`. -/
@[simp, grind =] theorem segmentWork_apply (prob : LQOptimalControl d m)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) (ω : Ω) :
    segmentWork prob X t s ω = ∫ r in Set.Ioc t s, prob.f (X r ω) (r : ℝ) ∂nnvolume := by rfl

/-- Zero-length segment work `Ŵ(X_{[t, t]}) = 0`. -/
theorem segmentWork_self (prob : LQOptimalControl d m) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℝ≥0) (ω : Ω) : segmentWork prob X t t ω = 0 := by simp

/-- Work decomposition `𝒲(X, t) = Ŵ(X_{[t, s]}) + 𝒲(X, s)` for `t ≤ s ≤ 1`. -/
theorem segmentWork_add_workFunctional (prob : LQOptimalControl d m)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) {t s : ℝ≥0} (hts : t ≤ s) (hs1 : s ≤ 1) (ω : Ω)
    (hint : IntegrableOn (fun r ↦ prob.f (X r ω) (r : ℝ)) (Set.Ioc t 1) nnvolume) :
    segmentWork prob X t s ω + workFunctional prob X s ω = workFunctional prob X t ω := by
  rw [segmentWork_apply, workFunctional_apply, workFunctional_apply, ← add_assoc]; congr 1
  have hunion : Set.Ioc t s ∪ Set.Ioc s 1 = Set.Ioc t 1 := Set.Ioc_union_Ioc_eq_Ioc hts hs1
  rw [← hunion] at hint
  rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hint.mono_set Set.subset_union_left) (hint.mono_set Set.subset_union_right), hunion]

/-- Multiplicative splitting of the pathwise Boltzmann weight `Z_t = Z_s exp(-Ŵ(X_{[t, s]}))`. -/
theorem pathBoltzmannWeight_eq_mul_exp_neg_segmentWork (prob : LQOptimalControl d m)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) {t s : ℝ≥0} (hts : t ≤ s) (hs1 : s ≤ 1) (ω : Ω)
    (hint : IntegrableOn (fun r ↦ prob.f (X r ω) (r : ℝ)) (Set.Ioc t 1) nnvolume) :
    pathBoltzmannWeight prob X t ω =
      pathBoltzmannWeight prob X s ω * Real.exp (-segmentWork prob X t s ω) := by
  rw [pathBoltzmannWeight_apply, pathBoltzmannWeight_apply, ← Real.exp_add,
    ← segmentWork_add_workFunctional prob X hts hs1 ω hint]; ring_nf

end PinnedAndHorizon

/-- Clamped lookahead horizon `s = min 1 (t + ε)` in `[0, 1]`. -/
def clampedHorizon (t ε : ℝ≥0) : ℝ≥0 := min 1 (t + ε)

/-- Function-level unfolding of `clampedHorizon`. -/
theorem clampedHorizon_def : clampedHorizon = fun t ε ↦ min 1 (t + ε) := by rfl

/-- Pointwise evaluation of `clampedHorizon`. -/
@[simp, grind =] theorem clampedHorizon_apply (t ε : ℝ≥0) :
    clampedHorizon t ε = min 1 (t + ε) := by rfl

/-- The clamped horizon never exceeds `1`. -/
theorem clampedHorizon_le_one (t ε : ℝ≥0) : clampedHorizon t ε ≤ 1 := min_le_left 1 (t + ε)

section GirsanovAndEstimator

variable {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ}

/-- Girsanov conditional log-likelihood action functional `Ŝ(X_{[t, s]}, u)` (`eq:functional_2`). -/
def girsanovActionFunctional (hB : IsFilteredIndepPreBrownian ℱ B P)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) (ω : Ω) : ℝ :=
  multiLocalItoIntegral hB
      (fun r τ ω' ↦ (Set.Ioc t s).indicator (fun _ ↦ (u (X τ ω') (τ : ℝ)) r) τ) s ω +
    (1 / 2) * ∫ r in Set.Ioc t s, ‖u (X r ω) (r : ℝ)‖ ^ 2 ∂nnvolume

/-- Function-level unfolding of `girsanovActionFunctional`. -/
theorem girsanovActionFunctional_def (hB : IsFilteredIndepPreBrownian ℱ B P)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) : girsanovActionFunctional hB u X t s =
      fun ω ↦ multiLocalItoIntegral hB
          (fun r τ ω' ↦ (Set.Ioc t s).indicator (fun _ ↦ (u (X τ ω') (τ : ℝ)) r) τ) s ω +
        (1 / 2) * ∫ r in Set.Ioc t s, ‖u (X r ω) (r : ℝ)‖ ^ 2 ∂nnvolume := by rfl

/-- Pointwise evaluation of `girsanovActionFunctional`. -/
@[simp, grind =] theorem girsanovActionFunctional_apply (hB : IsFilteredIndepPreBrownian ℱ B P)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) (ω : Ω) :
    girsanovActionFunctional hB u X t s ω = multiLocalItoIntegral hB
        (fun r τ ω' ↦ (Set.Ioc t s).indicator (fun _ ↦ (u (X τ ω') (τ : ℝ)) r) τ) s ω +
      (1 / 2) * ∫ r in Set.Ioc t s, ‖u (X r ω) (r : ℝ)‖ ^ 2 ∂nnvolume := by rfl

/-- Under `u = 0`, `girsanovActionFunctional` vanishes `P`-almost surely. -/
theorem girsanovActionFunctional_zero (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ r : Fin m, ∀ᵐ ω ∂P, Continuous (fun τ ↦ B r τ ω))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) :
    girsanovActionFunctional hB 0 X t s =ᵐ[P] 0 := by
  have := hB.isProbabilityMeasure
  have hbi0 : BrownianIntegrable ℱ P 0 := ⟨stronglyMeasurable_const, fun _ ↦ MemLp.zero⟩
  have hzero : (fun (r : Fin m) (τ : ℝ≥0) (ω' : Ω) ↦ (Set.Ioc t s).indicator
      (fun _ ↦ ((0 : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
        (X τ ω') (τ : ℝ)) r) τ) = 0 := by ext r τ ω'; simp
  have hindist := hB.multiLocalItoIntegral_eq_indepMultiIto_indist hcB (fun _ ↦ hbi0)
  have hcoord (r : Fin m) : (hB.coord_isFilteredPreBrownianReal r).itoIntegral 0 s =ᵐ[P] 0 := by
    filter_upwards [((hB.coord_isFilteredPreBrownianReal r).itoIntegral_sub_indist (hcB r)
      hbi0 hbi0).ae_eq_eval s] with ω e1
    have hsub0 : (0 : ℝ≥0 → Ω → ℝ) - (0 : ℝ≥0 → Ω → ℝ) = 0 := sub_zero 0
    rw [← hsub0]; dsimp only [Pi.sub_apply, Pi.zero_apply] at e1 ⊢; rw [e1, sub_self]
  filter_upwards [hindist.ae_eq_eval s, ae_all_iff.mpr hcoord] with ω hs h0
  have hs' : multiLocalItoIntegral hB 0 s ω = indepMultiIto hB 0 s ω := hs
  rw [girsanovActionFunctional_apply, hzero, hs', indepMultiIto_apply]
  simp [Finset.sum_eq_zero fun r _ ↦ h0 r]

/-- Off-policy path estimator `ℳ(X_{[t, s]})` (`eq:M_definition`). -/
def offPolicyPathEstimator (prob : LQOptimalControl d m) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-V (X s ω) (s : ℝ) - girsanovActionFunctional hB u X t s ω - segmentWork prob X t s ω)

/-- Function-level unfolding of `offPolicyPathEstimator`. -/
theorem offPolicyPathEstimator_def (prob : LQOptimalControl d m)
    (hB : IsFilteredIndepPreBrownian ℱ B P) (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) :
    offPolicyPathEstimator prob hB V u X t s = fun ω ↦ Real.exp (-V (X s ω) (s : ℝ) -
      girsanovActionFunctional hB u X t s ω - segmentWork prob X t s ω) := by rfl

/-- Pointwise evaluation of `offPolicyPathEstimator`. -/
@[simp, grind =] theorem offPolicyPathEstimator_apply (prob : LQOptimalControl d m)
    (hB : IsFilteredIndepPreBrownian ℱ B P) (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) (ω : Ω) :
    offPolicyPathEstimator prob hB V u X t s ω = Real.exp (-V (X s ω) (s : ℝ) -
      girsanovActionFunctional hB u X t s ω - segmentWork prob X t s ω) := by rfl

/-- `offPolicyPathEstimator` is strictly positive everywhere. -/
theorem offPolicyPathEstimator_pos (prob : LQOptimalControl d m)
    (hB : IsFilteredIndepPreBrownian ℱ B P) (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) (ω : Ω) :
    0 < offPolicyPathEstimator prob hB V u X t s ω := Real.exp_pos _

/-- Logarithm of `offPolicyPathEstimator`. -/
theorem log_offPolicyPathEstimator (prob : LQOptimalControl d m)
    (hB : IsFilteredIndepPreBrownian ℱ B P) (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) (ω : Ω) :
    Real.log (offPolicyPathEstimator prob hB V u X t s ω) = -V (X s ω) (s : ℝ) -
      girsanovActionFunctional hB u X t s ω - segmentWork prob X t s ω := by
  rw [offPolicyPathEstimator_apply, Real.log_exp]

end GirsanovAndEstimator

section MonteCarloTargets

variable {d m N : ℕ} {Ω : Type*}

/-- On-policy Monte Carlo path-integral TD regression target (`eq:target_value`). -/
def mcTargetBase (prob : LQOptimalControl d m) (V_target : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (X_branches : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) (ω : Ω) : ℝ :=
  -Real.log ((1 / (N : ℝ)) * ∑ j : Fin N, Real.exp (-segmentWork prob (X_branches j) t s ω -
    pinnedValue prob.g V_target (X_branches j s ω) (s : ℝ)))

/-- Function-level unfolding of `mcTargetBase`. -/
theorem mcTargetBase_def (prob : LQOptimalControl d m) (V_target : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (X_branches : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) :
    mcTargetBase prob V_target X_branches t s = fun ω ↦ -Real.log ((1 / (N : ℝ)) * ∑ j : Fin N,
      Real.exp (-segmentWork prob (X_branches j) t s ω -
        pinnedValue prob.g V_target (X_branches j s ω) (s : ℝ))) := by rfl

/-- Pointwise evaluation of `mcTargetBase`. -/
@[simp, grind =] theorem mcTargetBase_apply (prob : LQOptimalControl d m)
    (V_target : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (X_branches : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) (ω : Ω) :
    mcTargetBase prob V_target X_branches t s ω = -Real.log ((1 / (N : ℝ)) * ∑ j : Fin N,
      Real.exp (-segmentWork prob (X_branches j) t s ω -
        pinnedValue prob.g V_target (X_branches j s ω) (s : ℝ))) := by rfl

/-- On-policy PI-VM TD loss `ℓ(θ) = (V_θ(x, t) - V̂(x, t, s))²` (`def:pi_td_loss`). -/
def piTdLoss (prob : LQOptimalControl d m) (V V_target : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (X_branches : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) (ω : Ω) : ℝ :=
  (V x (t : ℝ) - mcTargetBase prob V_target X_branches t s ω) ^ 2

/-- Function-level unfolding of `piTdLoss`. -/
theorem piTdLoss_def (prob : LQOptimalControl d m) (V V_target : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (X_branches : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) : piTdLoss prob V V_target X_branches x t s =
      fun ω ↦ (V x (t : ℝ) - mcTargetBase prob V_target X_branches t s ω) ^ 2 := by rfl

/-- Pointwise evaluation of `piTdLoss`. -/
@[simp, grind =] theorem piTdLoss_apply (prob : LQOptimalControl d m)
    (V V_target : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (X_branches : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) (ω : Ω) :
    piTdLoss prob V V_target X_branches x t s ω =
      (V x (t : ℝ) - mcTargetBase prob V_target X_branches t s ω) ^ 2 := by rfl

section OffPolicy

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Fin N → Filtration ℝ≥0 mΩ} {B : Fin N → Fin m → ℝ≥0 → Ω → ℝ}

/-- Off-policy Monte Carlo path-integral TD target (`eq:target_value_controlled`). -/
def mcTargetOffPolicy (prob : LQOptimalControl d m)
    (hB : ∀ j : Fin N, IsFilteredIndepPreBrownian (ℱ j) (B j) P)
    (V_target : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X_branches : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) (ω : Ω) : ℝ :=
  -Real.log ((1 / (N : ℝ)) * ∑ j : Fin N, Real.exp (-segmentWork prob (X_branches j) t s ω -
    girsanovActionFunctional (hB j) u (X_branches j) t s ω -
    pinnedValue prob.g V_target (X_branches j s ω) (s : ℝ)))

/-- Function-level unfolding of `mcTargetOffPolicy`. -/
theorem mcTargetOffPolicy_def (prob : LQOptimalControl d m)
    (hB : ∀ j : Fin N, IsFilteredIndepPreBrownian (ℱ j) (B j) P)
    (V_target : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X_branches : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) :
    mcTargetOffPolicy prob hB V_target u X_branches t s = fun ω ↦ -Real.log ((1 / (N : ℝ)) *
      ∑ j : Fin N, Real.exp (-segmentWork prob (X_branches j) t s ω -
        girsanovActionFunctional (hB j) u (X_branches j) t s ω -
        pinnedValue prob.g V_target (X_branches j s ω) (s : ℝ))) := by rfl

/-- Pointwise evaluation of `mcTargetOffPolicy`. -/
@[simp, grind =] theorem mcTargetOffPolicy_apply (prob : LQOptimalControl d m)
    (hB : ∀ j : Fin N, IsFilteredIndepPreBrownian (ℱ j) (B j) P)
    (V_target : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X_branches : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) (ω : Ω) :
    mcTargetOffPolicy prob hB V_target u X_branches t s ω = -Real.log ((1 / (N : ℝ)) *
      ∑ j : Fin N, Real.exp (-segmentWork prob (X_branches j) t s ω -
        girsanovActionFunctional (hB j) u (X_branches j) t s ω -
        pinnedValue prob.g V_target (X_branches j s ω) (s : ℝ))) := by rfl

/-- Under `u = 0`, `mcTargetOffPolicy` reduces `P`-a.s. to `mcTargetBase`. -/
theorem mcTargetOffPolicy_zero (prob : LQOptimalControl d m)
    (hB : ∀ j : Fin N, IsFilteredIndepPreBrownian (ℱ j) (B j) P)
    (hcB : ∀ (j : Fin N) (r : Fin m), ∀ᵐ ω ∂P, Continuous (fun τ ↦ B j r τ ω))
    (V_target : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (X_branches : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) :
    mcTargetOffPolicy prob hB V_target 0 X_branches t s =ᵐ[P]
      mcTargetBase prob V_target X_branches t s := by
  filter_upwards [ae_all_iff.mpr fun j ↦
    girsanovActionFunctional_zero (hB j) (hcB j) (X_branches j) t s] with ω hω
  simp only [mcTargetOffPolicy_apply, mcTargetBase_apply]
  apply congr_arg (fun sumVal ↦ -Real.log ((1 / (N : ℝ)) * sumVal))
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hω j]; simp

/-- Off-policy PI-VM TD loss `ℓ^u(θ) = (V_θ(x, t) - V̂_u(x, t, s))²` (`def:pi_td_loss_u`). -/
def offPolicyPiTdLoss (prob : LQOptimalControl d m)
    (hB : ∀ j : Fin N, IsFilteredIndepPreBrownian (ℱ j) (B j) P)
    (V V_target : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X_branches : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) (ω : Ω) : ℝ :=
  (V x (t : ℝ) - mcTargetOffPolicy prob hB V_target u X_branches t s ω) ^ 2

/-- Function-level unfolding of `offPolicyPiTdLoss`. -/
theorem offPolicyPiTdLoss_def (prob : LQOptimalControl d m)
    (hB : ∀ j : Fin N, IsFilteredIndepPreBrownian (ℱ j) (B j) P)
    (V V_target : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X_branches : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) :
    offPolicyPiTdLoss prob hB V V_target u X_branches x t s = fun ω ↦
      (V x (t : ℝ) - mcTargetOffPolicy prob hB V_target u X_branches t s ω) ^ 2 := by rfl

/-- Pointwise evaluation of `offPolicyPiTdLoss`. -/
@[simp, grind =] theorem offPolicyPiTdLoss_apply (prob : LQOptimalControl d m)
    (hB : ∀ j : Fin N, IsFilteredIndepPreBrownian (ℱ j) (B j) P)
    (V V_target : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X_branches : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) (ω : Ω) :
    offPolicyPiTdLoss prob hB V V_target u X_branches x t s ω =
      (V x (t : ℝ) - mcTargetOffPolicy prob hB V_target u X_branches t s ω) ^ 2 := by rfl

/-- Under `u = 0`, `offPolicyPiTdLoss` reduces `P`-a.s. to `piTdLoss`. -/
theorem offPolicyPiTdLoss_zero (prob : LQOptimalControl d m)
    (hB : ∀ j : Fin N, IsFilteredIndepPreBrownian (ℱ j) (B j) P)
    (hcB : ∀ (j : Fin N) (r : Fin m), ∀ᵐ ω ∂P, Continuous (fun τ ↦ B j r τ ω))
    (V V_target : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (X_branches : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) :
    offPolicyPiTdLoss prob hB V V_target 0 X_branches x t s =ᵐ[P]
      piTdLoss prob V V_target X_branches x t s := by
  filter_upwards [mcTargetOffPolicy_zero prob hB hcB V_target X_branches t s] with ω hω
  simp only [offPolicyPiTdLoss_apply, piTdLoss_apply, hω]

end OffPolicy
end MonteCarloTargets

/-- Exponential moving average target parameter update `θ̂ ← τ θ + (1 - τ) θ̂` (`alg:pi_td`). -/
def emaUpdate {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ] (τ : ℝ) (θ θ_target : Θ) : Θ :=
  τ • θ + (1 - τ) • θ_target

/-- Function-level unfolding of `emaUpdate`. -/
theorem emaUpdate_def {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ] (τ : ℝ) :
    emaUpdate (Θ := Θ) τ = fun θ θ_target ↦ τ • θ + (1 - τ) • θ_target := by rfl

/-- Pointwise evaluation of `emaUpdate`. -/
@[simp, grind =] theorem emaUpdate_apply {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ] (τ : ℝ)
    (θ θ_target : Θ) : emaUpdate τ θ θ_target = τ • θ + (1 - τ) • θ_target := by rfl

/-- Control `L²` evaluation error (`chapters/4_experiments.tex` Section 4). -/
def controlL2Error {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} (P_opt : Measure Ω)
    (X_opt : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (u u_opt : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / (d : ℝ)) * ∫ ω,
    (∫ s in Set.Ioc (0 : ℝ≥0) 1, ‖u_opt (X_opt s ω) (s : ℝ) - u (X_opt s ω) (s : ℝ)‖ ^ 2 ∂nnvolume)
    ∂P_opt

/-- Function-level unfolding of `controlL2Error`. -/
theorem controlL2Error_def {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} (P_opt : Measure Ω)
    (X_opt : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    controlL2Error (m := m) P_opt X_opt = fun u u_opt ↦ (1 / (d : ℝ)) * ∫ ω,
      (∫ s in Set.Ioc (0 : ℝ≥0) 1,
        ‖u_opt (X_opt s ω) (s : ℝ) - u (X_opt s ω) (s : ℝ)‖ ^ 2 ∂nnvolume) ∂P_opt := by rfl

/-- Pointwise evaluation of `controlL2Error`. -/
@[simp, grind =] theorem controlL2Error_apply {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P_opt : Measure Ω) (X_opt : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (u u_opt : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)) :
    controlL2Error P_opt X_opt u u_opt = (1 / (d : ℝ)) * ∫ ω,
      (∫ s in Set.Ioc (0 : ℝ≥0) 1,
        ‖u_opt (X_opt s ω) (s : ℝ) - u (X_opt s ω) (s : ℝ)‖ ^ 2 ∂nnvolume) ∂P_opt := by rfl

/-- Control `L²` error is always nonnegative. -/
theorem controlL2Error_nonneg {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} (P_opt : Measure Ω)
    (X_opt : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (u u_opt : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)) :
    0 ≤ controlL2Error P_opt X_opt u u_opt := by
  rw [controlL2Error_apply]
  exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

end PIVMDefinitions
end Papers.arxiv_2608_10777
end
