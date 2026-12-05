module

/-
Source paper attribution (adapted work):
- Title: Goal-oriented learning of stochastic dynamical systems using error bounds on path-space
  observables
- Authors: Joanna Zou, Han Cheng Lie, Youssef Marzouk
- Copyright: Copyright (c) 2026 Joanna Zou, Han Cheng Lie, Youssef Marzouk (retained under
  CC BY 4.0)
- Source: https://arxiv.org/abs/2603.20467 (arXiv:2603.20467v2)
- License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- Disclaimer of Warranties: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0).
- Adaptation Notice: AI-generated Lean 4 formalization adapted from the source preprint.
  No endorsement by or affiliation with the original authors or copyright holders is implied.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Probability.StochasticCalculus.IndepGirsanov.Exponential
public import PaperLib.Probability.StochasticCalculus.MultiIto
public import PaperLib.Probability.StochasticDifferentialEquation.LipschitzPicard
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Definitions and Conditions for Goal-Oriented Learning of Stochastic Dynamical Systems

This module defines the shared mathematical objects, standing conditions, information-theoretic
quantities, goal-oriented loss functions, Jacobians, and empirical estimators from
J. Zou, H. C. Lie, and Y. Marzouk, *Goal-oriented learning of stochastic dynamical systems using
error bounds on path-space observables* (`arXiv:2603.20467v2`).

All declarations live strictly in `namespace Papers.arxiv_2603_20467` and build directly on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace`, `ContinuousMap`,
`InformationTheory.klDiv`, `Matrix.pinv`, `ProbabilityTheory.IsStrongSDESolution`,
`ProbabilityTheory.multiLocalItoIntegral`, `ProbabilityTheory.multiItoQuadVar`, and
`ProbabilityTheory.indepStochasticExp`).
-/

public section

namespace Papers.arxiv_2603_20467

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix

/-- State space `ℝ^m` equipped with the Euclidean inner product and Borel σ-algebra. -/
abbrev StateSpace (m : ℕ) : Type := EuclideanSpace ℝ (Fin m)

/-- Infinite-horizon continuous path space `C([0, ∞), ℝ^m)` equipped with the Borel/cylindrical
σ-algebra (`ContinuousMap.measurableSpace_eq_iSup_comap_eval`). -/
abbrev InfinitePathSpace (m : ℕ) : Type := C(ℝ≥0, StateSpace m)

/-- Finite-horizon continuous path space `C([0, T], ℝ^m)` for `T : ℝ≥0`. -/
abbrev FinitePathSpace (m : ℕ) (T : ℝ≥0) : Type := C(Set.Icc (0 : ℝ≥0) T, StateSpace m)

/-- Diffusion covariance matrix `Σ(y) = σ(y) σ(y)ᵀ` (`02_SDEs.tex`, Condition 2.2). -/
def diffusionCov {m n : ℕ} (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    (y : StateSpace m) : Matrix (Fin m) (Fin m) ℝ :=
  σ y * (σ y)ᵀ

@[simp]
theorem diffusionCov_apply {m n : ℕ} (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    (y : StateSpace m) : diffusionCov σ y = σ y * (σ y)ᵀ := by rfl

/-- Infinitesimal generator `(L_{b,σ} ψ)(y) = b(y) · ∇ψ(y) + ½ ∑_{i,j} Σ_{ij}(y) ∂_i ∂_j ψ(y)`
associated with the Itô SDE `dX_t = b(X_t) dt + σ(X_t) dW_t` (`02_SDEs.tex:15-19`). -/
noncomputable def sdeGenerator {m n : ℕ}
    (b : StateSpace m → StateSpace m)
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    (ψ : StateSpace m → ℝ) (y : StateSpace m) : ℝ :=
  fderiv ℝ ψ y (b y) +
    (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m,
      diffusionCov σ y i j *
        fderiv ℝ (fun z ↦ fderiv ℝ ψ z (EuclideanSpace.single j 1)) y (EuclideanSpace.single i 1)

@[simp]
theorem sdeGenerator_apply {m n : ℕ}
    (b : StateSpace m → StateSpace m)
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    (ψ : StateSpace m → ℝ) (y : StateSpace m) :
    sdeGenerator b σ ψ y =
      fderiv ℝ ψ y (b y) +
        (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m,
          diffusionCov σ y i j *
            fderiv ℝ (fun z ↦ fderiv ℝ ψ z (EuclideanSpace.single j 1)) y
              (EuclideanSpace.single i 1) := by
  rfl

/-- Weak stationary Fokker–Planck condition (`02_SDEs.tex:16-25`, eq. `eq:fpk`): `piDensity` is a
nonnegative Lebesgue probability density satisfying `∫ (L_{b,σ} ψ)(y) π(y) dy = 0` for every
`ψ ∈ C_c²(ℝ^m)`. -/
def IsStationaryFokkerPlanck {m n : ℕ}
    (b : StateSpace m → StateSpace m)
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    (piDensity : StateSpace m → ℝ) : Prop :=
  (∀ y, 0 ≤ piDensity y) ∧
  Integrable piDensity volume ∧
  ∫ y, piDensity y ∂volume = 1 ∧
  ∀ ψ : StateSpace m → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
    ∫ y, sdeGenerator b σ ψ y * piDensity y ∂volume = 0

theorem isStationaryFokkerPlanck_def {m n : ℕ}
    (b : StateSpace m → StateSpace m)
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    (piDensity : StateSpace m → ℝ) :
    IsStationaryFokkerPlanck b σ piDensity ↔
      (∀ y, 0 ≤ piDensity y) ∧
      Integrable piDensity volume ∧
      ∫ y, piDensity y ∂volume = 1 ∧
      ∀ ψ : StateSpace m → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
        ∫ y, sdeGenerator b σ ψ y * piDensity y ∂volume = 0 := by
  rfl

/-- **Condition 2.1** (`cond:driftdiff`, `02_SDEs.tex:22-25`): the Itô SDE
`dX_t = b(X_t) dt + σ(X_t) dW_t`, `X_0 = x`, admits a unique `(ℱ_t)_{t ≥ 0}`-adapted strong
solution on `(Ω, ℱ, P)` together with a unique invariant Lebesgue probability density `π ∈ L¹(ℝ^m)`
solving the stationary Fokker–Planck equation (`eq:fpk`). -/
structure UniqueStrongSolutionAndInvariantDensity {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {m n : ℕ}
    {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (b : StateSpace m → StateSpace m)
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    (x : StateSpace m)
    (X : ℝ≥0 → Ω → StateSpace m)
    (piDensity : StateSpace m → ℝ) : Prop where
  strongSol :
    IsStrongSDESolution hB b
      (fun k y ↦ WithLp.toLp 2 (fun i ↦ σ y i k)) (fun _ ↦ x) X
  unique_strongSol :
    ∀ Y, IsStrongSDESolution hB b
      (fun k y ↦ WithLp.toLp 2 (fun i ↦ σ y i k)) (fun _ ↦ x) Y → Y ≡ᵐ[P] X
  stationary_fokkerPlanck : IsStationaryFokkerPlanck b σ piDensity
  unique_invariantDensity :
    ∀ ρ, IsStationaryFokkerPlanck b σ ρ → ρ =ᵐ[volume] piDensity

/-- **Condition 2.2** (`cond:elliptic`, `02_SDEs.tex:27-30`): there exists `α > 0` such that
`0 ≤ zᵀ Σ(y)⁺ z ≤ α⁻² ‖z‖²` for all `y, z ∈ ℝ^m`, where `Σ(y) = σ(y) σ(y)ᵀ`. -/
def EllipticityCondition {m n : ℕ} (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    (α : ℝ) : Prop :=
  0 < α ∧ ∀ y z : StateSpace m,
    0 ≤ dotProduct z.ofLp ((diffusionCov σ y).pinv *ᵥ z.ofLp) ∧
    dotProduct z.ofLp ((diffusionCov σ y).pinv *ᵥ z.ofLp) ≤ α⁻¹ ^ 2 * ‖z‖ ^ 2

@[simp]
theorem ellipticityCondition_iff {m n : ℕ} (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    (α : ℝ) :
    EllipticityCondition σ α ↔
      0 < α ∧ ∀ y z : StateSpace m,
        0 ≤ dotProduct z.ofLp ((diffusionCov σ y).pinv *ᵥ z.ofLp) ∧
        dotProduct z.ofLp ((diffusionCov σ y).pinv *ᵥ z.ofLp) ≤ α⁻¹ ^ 2 * ‖z‖ ^ 2 := by
  rfl

/-- Drift difference `u = b - b̃` (`02_SDEs.tex:48`, eq. `eq:scaleddiff`). -/
def driftDiff {m : ℕ} (b bTilde : StateSpace m → StateSpace m) (y : StateSpace m) :
    StateSpace m :=
  b y - bTilde y

@[simp]
theorem driftDiff_apply {m : ℕ} (b bTilde : StateSpace m → StateSpace m) (y : StateSpace m) :
    driftDiff b bTilde y = b y - bTilde y := by rfl

/-- Coordinate integrand `(σ⁺ u)(Y_s)` for the Girsanov stochastic integral (`02_SDEs.tex:54`). -/
noncomputable def girsanovIntegrand {Ω : Type*} {m n : ℕ}
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    (u : StateSpace m → StateSpace m)
    (Y : ℝ≥0 → Ω → StateSpace m)
    (j : Fin n) (s : ℝ≥0) (ω : Ω) : ℝ :=
  ((σ (Y s ω)).pinv *ᵥ (u (Y s ω)).ofLp) j

@[simp]
theorem girsanovIntegrand_apply {Ω : Type*} {m n : ℕ}
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    (u : StateSpace m → StateSpace m)
    (Y : ℝ≥0 → Ω → StateSpace m)
    (j : Fin n) (s : ℝ≥0) (ω : Ω) :
    girsanovIntegrand σ u Y j s ω = ((σ (Y s ω)).pinv *ᵥ (u (Y s ω)).ofLp) j := by rfl

/-- Local martingale `M^u_t(Y) = ∫_0^t (σ⁺ u)(Y_s)ᵀ dW_s` (`02_SDEs.tex:54`,
eq. `eq:martingale`). -/
noncomputable def girsanovMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {m n : ℕ}
    {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    (u : StateSpace m → StateSpace m)
    (Y : ℝ≥0 → Ω → StateSpace m)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  multiLocalItoIntegral hB (girsanovIntegrand σ u Y) t ω

theorem girsanovMartingale_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {m n : ℕ}
    {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    (u : StateSpace m → StateSpace m)
    (Y : ℝ≥0 → Ω → StateSpace m) :
    girsanovMartingale hB σ u Y = multiLocalItoIntegral hB (girsanovIntegrand σ u Y) := by rfl

@[simp]
theorem girsanovMartingale_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {m n : ℕ}
    {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    (u : StateSpace m → StateSpace m)
    (Y : ℝ≥0 → Ω → StateSpace m) (t : ℝ≥0) (ω : Ω) :
    girsanovMartingale hB σ u Y t ω = multiLocalItoIntegral hB (girsanovIntegrand σ u Y) t ω := by
  rfl

/-- Quadratic variation `⟨M^u, M^u⟩_t(Y) = ∫_0^t ‖(σ⁺ u)(Y_s)‖₂² ds` (`02_SDEs.tex:60`,
eq. `eq:quadvariation`). -/
noncomputable def girsanovQuadVar {Ω : Type*} {m n : ℕ}
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    (u : StateSpace m → StateSpace m)
    (Y : ℝ≥0 → Ω → StateSpace m)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  multiItoQuadVar (girsanovIntegrand σ u Y) t ω

theorem girsanovQuadVar_def {Ω : Type*} {m n : ℕ}
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    (u : StateSpace m → StateSpace m)
    (Y : ℝ≥0 → Ω → StateSpace m) :
    girsanovQuadVar σ u Y = multiItoQuadVar (girsanovIntegrand σ u Y) := by rfl

@[simp]
theorem girsanovQuadVar_apply {Ω : Type*} {m n : ℕ}
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    (u : StateSpace m → StateSpace m)
    (Y : ℝ≥0 → Ω → StateSpace m) (t : ℝ≥0) (ω : Ω) :
    girsanovQuadVar σ u Y t ω = multiItoQuadVar (girsanovIntegrand σ u Y) t ω := by rfl

/-- Doléans–Dade Girsanov exponential `ℰ_t(Y) = exp(-M^u_t(Y) - ½ ⟨M^u, M^u⟩_t(Y))`
(`02_SDEs.tex:65`, eq. `eq:rn_f`). -/
noncomputable def girsanovExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {m n : ℕ}
    {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    (u : StateSpace m → StateSpace m)
    (Y : ℝ≥0 → Ω → StateSpace m)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  indepStochasticExp hB (fun j s ω ↦ -girsanovIntegrand σ u Y j s ω) t ω

theorem girsanovExp_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {m n : ℕ}
    {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    (u : StateSpace m → StateSpace m)
    (Y : ℝ≥0 → Ω → StateSpace m) :
    girsanovExp hB σ u Y =
      indepStochasticExp hB (fun j s ω ↦ -girsanovIntegrand σ u Y j s ω) := by rfl

@[simp]
theorem girsanovExp_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {m n : ℕ}
    {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    (u : StateSpace m → StateSpace m)
    (Y : ℝ≥0 → Ω → StateSpace m) (t : ℝ≥0) (ω : Ω) :
    girsanovExp hB σ u Y t ω =
      indepStochasticExp hB (fun j s ω ↦ -girsanovIntegrand σ u Y j s ω) t ω := by rfl

/-- **Definition 2.3** (`def:pathobs`, `02_SDEs.tex:107-114`): path-space observable
`μ = E^x[φ_τ]` for a measurable path functional `φ_τ : C([0, ∞), ℝ^m) → ℝ`. -/
noncomputable def pathSpaceObservable {m : ℕ}
    (P : Measure (InfinitePathSpace m)) (φ : InfinitePathSpace m → ℝ) : ℝ :=
  ∫ Y, φ Y ∂P

@[simp]
theorem pathSpaceObservable_apply {m : ℕ}
    (P : Measure (InfinitePathSpace m)) (φ : InfinitePathSpace m → ℝ) :
    pathSpaceObservable P φ = ∫ Y, φ Y ∂P := by rfl

/-- Finite-horizon path-space observable `μ = E^x_{[0,T]}[φ_T]`. -/
noncomputable def finitePathObservable {m : ℕ} {T : ℝ≥0}
    (P : Measure (FinitePathSpace m T)) (φ : FinitePathSpace m T → ℝ) : ℝ :=
  ∫ Y, φ Y ∂P

@[simp]
theorem finitePathObservable_apply {m : ℕ} {T : ℝ≥0}
    (P : Measure (FinitePathSpace m T)) (φ : FinitePathSpace m T → ℝ) :
    finitePathObservable P φ = ∫ Y, φ Y ∂P := by rfl

/-- Time-integral path functional `φ_τ(Y) = ∫_0^τ f(Y_s) ds` for an `ℝ≥0∞`-valued stopping time
`τ` (`02_SDEs.tex:113`). When `τ Y` is finite (`(t : ℝ≥0∞)`), the integration domain coincides with
`Set.Ioc (0 : ℝ≥0) t`; when `τ Y = ∞`, it integrates over `Set.Ioi (0 : ℝ≥0)` without totalizing
`∞ ↦ 0`. -/
noncomputable def pathTimeIntegralFunctional {m : ℕ}
    (f : StateSpace m → ℝ) (τ : InfinitePathSpace m → ℝ≥0∞)
    (Y : InfinitePathSpace m) : ℝ :=
  ∫ s in {s : ℝ≥0 | (0 : ℝ≥0) < s ∧ (s : ℝ≥0∞) ≤ τ Y}, f (Y s) ∂TauCeti.nnvolume

@[simp]
theorem pathTimeIntegralFunctional_apply {m : ℕ}
    (f : StateSpace m → ℝ) (τ : InfinitePathSpace m → ℝ≥0∞)
    (Y : InfinitePathSpace m) :
    pathTimeIntegralFunctional f τ Y =
      ∫ s in {s : ℝ≥0 | (0 : ℝ≥0) < s ∧ (s : ℝ≥0∞) ≤ τ Y}, f (Y s) ∂TauCeti.nnvolume := by rfl

/-- For a deterministic finite horizon `T : ℝ≥0`, `pathTimeIntegralFunctional` reduces to the
integral over `Set.Ioc (0 : ℝ≥0) T`. -/
theorem pathTimeIntegralFunctional_coe {m : ℕ}
    (f : StateSpace m → ℝ) (T : ℝ≥0) (Y : InfinitePathSpace m) :
    pathTimeIntegralFunctional f (fun _ ↦ (T : ℝ≥0∞)) Y =
      ∫ s in Set.Ioc (0 : ℝ≥0) T, f (Y s) ∂TauCeti.nnvolume := by
  have hset : {s : ℝ≥0 | (0 : ℝ≥0) < s ∧ (s : ℝ≥0∞) ≤ (T : ℝ≥0∞)} = Set.Ioc (0 : ℝ≥0) T := by
    ext s; simp [Set.mem_Ioc]
  rw [pathTimeIntegralFunctional_apply, hset]

/-- First exit time `τ(Y) = inf {t ≥ 0 : Y_t ∉ B}` from a domain `B ⊆ ℝ^m`
(`02_SDEs.tex:120-122`, eq. `eq:firstexittime`). -/
noncomputable def firstExitTime {m : ℕ} (B : Set (StateSpace m))
    (Y : InfinitePathSpace m) : ℝ≥0∞ :=
  sInf {t : ℝ≥0∞ | ∃ s : ℝ≥0, (s : ℝ≥0∞) = t ∧ Y s ∉ B}

theorem firstExitTime_apply {m : ℕ} (B : Set (StateSpace m))
    (Y : InfinitePathSpace m) :
    firstExitTime B Y = sInf {t : ℝ≥0∞ | ∃ s : ℝ≥0, (s : ℝ≥0∞) = t ∧ Y s ∉ B} := by rfl

/-- Taking `f = 1` in Definition 2.3 recovers `φ_τ(Y) = τ(Y)` whenever `τ(Y) < ∞`
(`02_SDEs.tex:124`). -/
theorem pathTimeIntegralFunctional_const_one {m : ℕ}
    (τ : InfinitePathSpace m → ℝ≥0∞) (Y : InfinitePathSpace m) (hτ : τ Y ≠ ⊤) :
    pathTimeIntegralFunctional (fun _ ↦ (1 : ℝ)) τ Y = (τ Y).toReal := by
  have hset : {s : ℝ≥0 | (0 : ℝ≥0) < s ∧ (s : ℝ≥0∞) ≤ τ Y} =
      Set.Ioc (0 : ℝ≥0) (τ Y).toNNReal := by
    ext s
    simp [Set.mem_Ioc, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hτ]
  rw [pathTimeIntegralFunctional_apply, hset, MeasureTheory.setIntegral_const, smul_eq_mul,
    mul_one, Measure.real_def, TauCeti.nnvolume_Ioc, tsub_zero, ENNReal.coe_toNNReal hτ]

/-- Instantiating `pathTimeIntegralFunctional` with `f = 1` on `firstExitTime B` recovers the first
exit time (`02_SDEs.tex:124`). -/
theorem pathTimeIntegralFunctional_firstExitTime_const_one {m : ℕ}
    (B : Set (StateSpace m)) (Y : InfinitePathSpace m) (hτ : firstExitTime B Y ≠ ⊤) :
    pathTimeIntegralFunctional (fun _ ↦ (1 : ℝ)) (firstExitTime B) Y =
      (firstExitTime B Y).toReal :=
  pathTimeIntegralFunctional_const_one (firstExitTime B) Y hτ

/-- **Definition 2.4** (`def:path_kl`, `02_SDEs.tex:156-163`): Kullback–Leibler divergence between
probability measures on a measurable space (canonical `InformationTheory.klDiv`). -/
noncomputable abbrev pathKLDivergence {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) : ℝ≥0∞ :=
  InformationTheory.klDiv P Q

/-- **Definition 2.5** (`def:rer`, `02_SDEs.tex:167-173`): invariant-measure formula for the
relative entropy rate `ℋ(P^x || P̃^x) = ½ E_π[‖b - b̃‖²_{Σ⁺}] = ½ E_π[‖σ⁺(b - b̃)‖₂²]`. -/
noncomputable def relativeEntropyRate {m n : ℕ}
    (b bTilde : StateSpace m → StateSpace m)
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    (piMeas : Measure (StateSpace m)) : ℝ :=
  (1 / 2 : ℝ) * ∫ y, ∑ j : Fin n, ((σ y).pinv *ᵥ (b y - bTilde y).ofLp) j ^ 2 ∂piMeas

theorem relativeEntropyRate_def {m n : ℕ}
    (b bTilde : StateSpace m → StateSpace m)
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    (piMeas : Measure (StateSpace m)) :
    relativeEntropyRate b bTilde σ piMeas =
      (1 / 2 : ℝ) * ∫ y, ∑ j : Fin n, ((σ y).pinv *ᵥ (b y - bTilde y).ofLp) j ^ 2 ∂piMeas := by
  rfl

/-- **Definition 3.4** (`def:goloss`, eq. `eq:golossf`, `03_GoalOrientedLearning.tex:79-86`):
forward goal-oriented loss
`ℒ^GO(θ) = (T / 2) (M_φ + Ẽ^x_{θ,[0,T]}[φ_T²]) E_π[‖σ⁺(b - b̃_θ)‖₂²]`. -/
noncomputable def forwardGOLoss {d m n : ℕ}
    (T Mφ : ℝ)
    (secondMoment : EuclideanSpace ℝ (Fin d) → ℝ)
    (b : StateSpace m → StateSpace m)
    (bTilde : EuclideanSpace ℝ (Fin d) → StateSpace m → StateSpace m)
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    (piMeas : Measure (StateSpace m))
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (T / 2) * (Mφ + secondMoment θ) *
    ∫ y, ∑ j : Fin n, ((σ y).pinv *ᵥ (b y - bTilde θ y).ofLp) j ^ 2 ∂piMeas

theorem forwardGOLoss_def {d m n : ℕ}
    (T Mφ : ℝ)
    (secondMoment : EuclideanSpace ℝ (Fin d) → ℝ)
    (b : StateSpace m → StateSpace m)
    (bTilde : EuclideanSpace ℝ (Fin d) → StateSpace m → StateSpace m)
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    (piMeas : Measure (StateSpace m))
    (θ : EuclideanSpace ℝ (Fin d)) :
    forwardGOLoss T Mφ secondMoment b bTilde σ piMeas θ =
      (T / 2) * (Mφ + secondMoment θ) *
        ∫ y, ∑ j : Fin n, ((σ y).pinv *ᵥ (b y - bTilde θ y).ofLp) j ^ 2 ∂piMeas := by rfl

/-- **Definition 3.4** (`def:goloss`, eq. `eq:golossr`, `03_GoalOrientedLearning.tex:79-90`):
reverse goal-oriented loss
`ℒ←^GO(θ) = (T / 2) (M_φ + Ẽ^x_{θ,[0,T]}[φ_T²]) E_{π̃_θ}[‖σ⁺(b - b̃_θ)‖₂²]`. -/
noncomputable def reverseGOLoss {d m n : ℕ}
    (T Mφ : ℝ)
    (secondMoment : EuclideanSpace ℝ (Fin d) → ℝ)
    (b : StateSpace m → StateSpace m)
    (bTilde : EuclideanSpace ℝ (Fin d) → StateSpace m → StateSpace m)
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    (piTilde : EuclideanSpace ℝ (Fin d) → Measure (StateSpace m))
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (T / 2) * (Mφ + secondMoment θ) *
    ∫ y, ∑ j : Fin n, ((σ y).pinv *ᵥ (b y - bTilde θ y).ofLp) j ^ 2 ∂(piTilde θ)

theorem reverseGOLoss_def {d m n : ℕ}
    (T Mφ : ℝ)
    (secondMoment : EuclideanSpace ℝ (Fin d) → ℝ)
    (b : StateSpace m → StateSpace m)
    (bTilde : EuclideanSpace ℝ (Fin d) → StateSpace m → StateSpace m)
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    (piTilde : EuclideanSpace ℝ (Fin d) → Measure (StateSpace m))
    (θ : EuclideanSpace ℝ (Fin d)) :
    reverseGOLoss T Mφ secondMoment b bTilde σ piTilde θ =
      (T / 2) * (Mφ + secondMoment θ) *
        ∫ y, ∑ j : Fin n, ((σ y).pinv *ᵥ (b y - bTilde θ y).ofLp) j ^ 2 ∂(piTilde θ) := by rfl

theorem forwardGOLoss_eq_mul_relativeEntropyRate {d m n : ℕ}
    (T Mφ : ℝ)
    (secondMoment : EuclideanSpace ℝ (Fin d) → ℝ)
    (b : StateSpace m → StateSpace m)
    (bTilde : EuclideanSpace ℝ (Fin d) → StateSpace m → StateSpace m)
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    (piMeas : Measure (StateSpace m))
    (θ : EuclideanSpace ℝ (Fin d)) :
    forwardGOLoss T Mφ secondMoment b bTilde σ piMeas θ =
      T * (Mφ + secondMoment θ) * relativeEntropyRate b (bTilde θ) σ piMeas := by
  unfold forwardGOLoss relativeEntropyRate
  ring

theorem reverseGOLoss_eq_mul_relativeEntropyRate {d m n : ℕ}
    (T Mφ : ℝ)
    (secondMoment : EuclideanSpace ℝ (Fin d) → ℝ)
    (b : StateSpace m → StateSpace m)
    (bTilde : EuclideanSpace ℝ (Fin d) → StateSpace m → StateSpace m)
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    (piTilde : EuclideanSpace ℝ (Fin d) → Measure (StateSpace m))
    (θ : EuclideanSpace ℝ (Fin d)) :
    reverseGOLoss T Mφ secondMoment b bTilde σ piTilde θ =
      T * (Mφ + secondMoment θ) * relativeEntropyRate b (bTilde θ) σ (piTilde θ) := by
  unfold reverseGOLoss relativeEntropyRate
  ring

/-- Jacobian matrix `J_θ(y) = ∇_θ b̃_θ(y) ∈ ℝ^{m × d}` (`03_GoalOrientedLearning.tex:169-175`,
eq. `eq:jacobian`). -/
noncomputable def driftJacobian {d m : ℕ}
    (bTilde : EuclideanSpace ℝ (Fin d) → StateSpace m → StateSpace m)
    (θ : EuclideanSpace ℝ (Fin d)) (y : StateSpace m) : Matrix (Fin m) (Fin d) ℝ :=
  fun i k ↦ (fderiv ℝ (fun θ' ↦ bTilde θ' y) θ (EuclideanSpace.single k 1)).ofLp i

@[simp]
theorem driftJacobian_apply {d m : ℕ}
    (bTilde : EuclideanSpace ℝ (Fin d) → StateSpace m → StateSpace m)
    (θ : EuclideanSpace ℝ (Fin d)) (y : StateSpace m) (i : Fin m) (k : Fin d) :
    driftJacobian bTilde θ y i k =
      (fderiv ℝ (fun θ' ↦ bTilde θ' y) θ (EuclideanSpace.single k 1)).ofLp i := by rfl

/-- `d`-dimensional Jacobian martingale `M^{J_θ}_t(Y) = ∫_0^t (σ⁺ J_θ)(Y_s)ᵀ dW_s`
(`03_GoalOrientedLearning.tex:210-214`, eq. `eq:dmartingale`). -/
noncomputable def jacobianMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d m n : ℕ}
    {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    (bTilde : EuclideanSpace ℝ (Fin d) → StateSpace m → StateSpace m)
    (θ : EuclideanSpace ℝ (Fin d))
    (Y : ℝ≥0 → Ω → StateSpace m)
    (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k ↦
    girsanovMartingale hB σ
      (fun y ↦ fderiv ℝ (fun θ' ↦ bTilde θ' y) θ (EuclideanSpace.single k 1)) Y t ω

@[simp]
theorem jacobianMartingale_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d m n : ℕ}
    {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    (bTilde : EuclideanSpace ℝ (Fin d) → StateSpace m → StateSpace m)
    (θ : EuclideanSpace ℝ (Fin d))
    (Y : ℝ≥0 → Ω → StateSpace m)
    (t : ℝ≥0) (ω : Ω) (k : Fin d) :
    (jacobianMartingale hB σ bTilde θ Y t ω).ofLp k =
      girsanovMartingale hB σ
        (fun y ↦ fderiv ℝ (fun θ' ↦ bTilde θ' y) θ (EuclideanSpace.single k 1)) Y t ω := by rfl

/-- **Section 3.4** (`eq:golossf_discrete`, `03_GoalOrientedLearning.tex:238-245`): empirical
goal-oriented loss estimator from `N_path` simulated path squares and `N_samp` state samples. -/
noncomputable def empiricalGOLoss {m n Npath Nsamp : ℕ}
    (T Mφ : ℝ)
    (φSqSamples : Fin Npath → ℝ)
    (stateSamples : Fin Nsamp → StateSpace m)
    (b bTilde : StateSpace m → StateSpace m)
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (T / 2) * (Mφ + (1 / (Npath : ℝ)) * ∑ i : Fin Npath, φSqSamples i) *
    ((1 / (Nsamp : ℝ)) *
      ∑ j : Fin Nsamp, ∑ k : Fin n,
        ((σ (stateSamples j)).pinv *ᵥ (b (stateSamples j) - bTilde (stateSamples j)).ofLp) k ^ 2)

theorem empiricalGOLoss_def {m n Npath Nsamp : ℕ}
    (T Mφ : ℝ)
    (φSqSamples : Fin Npath → ℝ)
    (stateSamples : Fin Nsamp → StateSpace m)
    (b bTilde : StateSpace m → StateSpace m)
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ) :
    empiricalGOLoss T Mφ φSqSamples stateSamples b bTilde σ =
      (T / 2) * (Mφ + (1 / (Npath : ℝ)) * ∑ i : Fin Npath, φSqSamples i) *
        ((1 / (Nsamp : ℝ)) *
          ∑ j : Fin Nsamp, ∑ k : Fin n,
            ((σ (stateSamples j)).pinv *ᵥ
              (b (stateSamples j) - bTilde (stateSamples j)).ofLp) k ^ 2) := by rfl

end Papers.arxiv_2603_20467
