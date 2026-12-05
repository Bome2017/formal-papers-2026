/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc Toan Nguyen, César A. Uribe,
   "Intrinsic Decentralized Stochastic Riemannian Optimization on Manifolds with Bounded
   Sectional Curvature", arXiv:2603.17096, https://arxiv.org/abs/2603.17096v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.ConjugateIndex
public import PaperLib.Geometry.Riemannian.FrechetStationarity
public import PaperLib.Geometry.Riemannian.HingedCosineLaw
public import PaperLib.LinearAlgebra.Matrix.MixingSpectralGap
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration

/-!
# Core Definitions and Assumptions for Decentralized Stochastic Riemannian Optimization

This module formalizes the geometric domain, geodesic convexity, constrained Fréchet mean and
variance, doubly stochastic network topology, bounded-gradient regularity, stochastic gradient
estimator assumptions, and the diminishing-step-size Decentralized Riemannian Diffusion (DRD)
algorithm from Duc Toan Nguyen and César A. Uribe, *Intrinsic Decentralized Stochastic Riemannian
Optimization on Manifolds with Bounded Sectional Curvature* (`arXiv:2603.17096v1`, Section 2).

All geometric comparison constants (`C₁`, `C₂`, `C₃`, `C₄`), the normal-ball radius, and the
network spectral mixing factor (`σ₂(W) = W.singularValue 1`) are canonically determined from the
domain curvature/diameter bounds and the mixing matrix `W` via
`PaperLib.Geometry.Riemannian.HingedCosineLaw` and
`PaperLib.LinearAlgebra.Matrix.MixingSpectralGap`.

## Main declarations

* `Papers.arxiv_2603_17096.injRadiusOn`, `Papers.arxiv_2603_17096.normalRadius`,
  `Papers.arxiv_2603_17096.normalBall`, and `Papers.arxiv_2603_17096.logMap`: injectivity
  radius `inj(X) := inf_{x ∈ X} inj_M(x)`, canonical normal radius between `D` and `inj(X)`,
  normal ball, and Riemannian logarithm on `X`.
* `Papers.arxiv_2603_17096.IsGeodesicallyConvexSet` and
  `Papers.arxiv_2603_17096.IsGeodesicallyConvexOn`: geodesic convexity of `X ⊆ M` and
  first-order geodesic convexity of `F : M → ℝ` on `X` (`Definition 1`).
* `Papers.arxiv_2603_17096.frechetObjective`,
  `Papers.arxiv_2603_17096.IsConstrainedFrechetMean`, and
  `Papers.arxiv_2603_17096.frechetVariance`: empirical Fréchet objective, constrained Fréchet
  mean, and Fréchet variance (`Definition 2`).
* `Papers.arxiv_2603_17096.IsConnectedDoublyStochasticNetwork`: Assumption 1
  (`assum:Network-topology`).
* `Papers.arxiv_2603_17096.BoundedCurvatureDomain`: Assumption 2 (`assum:manifold`).
* `Papers.arxiv_2603_17096.HasBoundedRiemannianGradient`: Assumption 3 (`assum:bounded-grad`).
* `Papers.arxiv_2603_17096.DRDStochasticRun`: Assumption 4 (`assum:unbiased-estimator`) and the
  coupled DRD stochastic trajectory (`eqn:gradient-step`, `eqn:consensus-step`).
* `Papers.arxiv_2603_17096.gradientStep`, `Papers.arxiv_2603_17096.consensusStep`, and
  algorithm parameters `initialStepSize`, `stepSize`, `consensusStepSize`, `xiParam`, `cXiParam`,
  `bParam`, `rho1Param`, `rho2Param`, `globalObjective`.

## Source correspondence

* `main.tex`:
  * Equation (1a)–(1b) (`\label{eqn:gradient-step}`, lines 254–260):
    `gradientStep`, `consensusStep`.
  * Definition 1 (lines 263–265): `IsGeodesicallyConvexOn`.
  * Definition 2 (lines 268–271): `frechetObjective`, `IsConstrainedFrechetMean`,
    `frechetVariance`.
  * Assumption 1 (`\label{assum:Network-topology}`, lines 273–278):
    `IsConnectedDoublyStochasticNetwork`.
  * Assumption 2 (`\label{assum:manifold}`, lines 280–288): `BoundedCurvatureDomain`.
  * Assumption 3 (`\label{assum:bounded-grad}`, lines 294–297): `HasBoundedRiemannianGradient`.
  * Assumption 4 (`\label{assum:unbiased-estimator}`, lines 299–306): `DRDStochasticRun`.

## Formalization Notes

None.
-/

public section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2603_17096

section NormalDomainDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Injectivity radius of a subset `X ⊆ M`, defined in Assumption 2 (`main.tex:285`) as
`inj(X) := inf_{x ∈ X} inj_M(x)`. -/
noncomputable def injRadiusOn (X : Set M) : ℝ≥0∞ :=
  ⨅ x ∈ X, TauCeti.Manifold.injectivityRadiusAt I M x

theorem injRadiusOn_def (X : Set M) :
    injRadiusOn I M X = ⨅ x ∈ X, TauCeti.Manifold.injectivityRadiusAt I M x := by
  rw [injRadiusOn]

/-- Canonical normal-ball radius strictly between `D` and `inj(X)` whenever
`ENNReal.ofReal D < injRadiusOn I M X`: equals `D + 1` when `inj(X) = ∞`, and the midpoint
`(D + (inj(X)).toReal) / 2` when `inj(X) < ∞`. -/
noncomputable def normalRadius (X : Set M) (D : ℝ) : ℝ :=
  if injRadiusOn I M X = ⊤ then D + 1 else (D + (injRadiusOn I M X).toReal) / 2

theorem normalRadius_def (X : Set M) (D : ℝ) :
    normalRadius I M X D =
      if injRadiusOn I M X = ⊤ then D + 1 else (D + (injRadiusOn I M X).toReal) / 2 := by
  rw [normalRadius]

/-- Canonical normal ball `Metric.ball 0 (normalRadius I M X D)` in `TangentSpace I x`. -/
noncomputable def normalBall (X : Set M) (D : ℝ) (x : M) : Set (TangentSpace I x) :=
  Metric.ball (0 : TangentSpace I x) (normalRadius I M X D)

theorem normalBall_def (X : Set M) (D : ℝ) (x : M) :
    normalBall I M X D x = Metric.ball (0 : TangentSpace I x) (normalRadius I M X D) := by
  rw [normalBall]

@[simp]
theorem mem_normalBall_iff {X : Set M} {D : ℝ} {x : M} {v : TangentSpace I x} :
    v ∈ normalBall I M X D x ↔ ‖v‖ < normalRadius I M X D := by
  simp [normalBall]

/-- The Riemannian logarithm map `log_x(y)` on the canonical normal ball at `x` for `(X, D)`. -/
noncomputable def logMap (X : Set M) (D : ℝ) (x y : M) : TangentSpace I x :=
  TauCeti.Manifold.riemannianLog I M x (normalBall I M X D x) y

theorem logMap_def (X : Set M) (D : ℝ) (x y : M) :
    logMap I M X D x y = TauCeti.Manifold.riemannianLog I M x (normalBall I M X D x) y := by
  rw [logMap]

/-- A subset `X ⊆ M` is geodesically convex (with diameter bound `D < inj(X)`) if for every
`x, y ∈ X`, the minimizing geodesic segment `t ↦ exp_x(t • log_x(y))` (`t ∈ [0, 1]`) stays
inside `X`. -/
def IsGeodesicallyConvexSet (D : ℝ) (X : Set M) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ t ∈ Icc (0 : ℝ) 1,
    TauCeti.Manifold.riemannianExp I M x (t • logMap I M X D x y) ∈ X

theorem isGeodesicallyConvexSet_iff {D : ℝ} {X : Set M} :
    IsGeodesicallyConvexSet I M D X ↔
      ∀ x ∈ X, ∀ y ∈ X, ∀ t ∈ Icc (0 : ℝ) 1,
        TauCeti.Manifold.riemannianExp I M x (t • logMap I M X D x y) ∈ X := Iff.rfl

/-- **Definition 1 (`main.tex:263`).** A function `F : M → ℝ` is geodesically convex on `X` if
`F(y) ≥ F(x) + ⟪grad F(x), log_x(y)⟫` for all `x, y ∈ X`. -/
def IsGeodesicallyConvexOn (D : ℝ) (X : Set M) (F : M → ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X,
    F x + inner ℝ (TauCeti.Manifold.mgradient I F x) (logMap I M X D x y) ≤ F y

theorem isGeodesicallyConvexOn_iff {D : ℝ} {X : Set M} {F : M → ℝ} :
    IsGeodesicallyConvexOn I M D X F ↔
      ∀ x ∈ X, ∀ y ∈ X,
        F x + inner ℝ (TauCeti.Manifold.mgradient I F x) (logMap I M X D x y) ≤ F y := Iff.rfl

end NormalDomainDefs

section FrechetDefs

variable (M : Type*) [PseudoMetricSpace M]

/-- **Definition 2 (`main.tex:268`).** The empirical Fréchet objective
`φ(x) = (1 / n) ∑_{i=1}^n d^2(x_i, x)` for a tuple `xs : Fin n → M`. -/
noncomputable def frechetObjective {n : ℕ} (xs : Fin n → M) (x : M) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, dist (xs i) x ^ 2

theorem frechetObjective_def {n : ℕ} (xs : Fin n → M) (x : M) :
    frechetObjective M xs x = (1 / (n : ℝ)) * ∑ i : Fin n, dist (xs i) x ^ 2 := by
  rw [frechetObjective]

/-- **Definition 2 (`main.tex:268`).** A point `x_bar ∈ X` is a constrained Fréchet mean of
`xs : Fin n → M` on `X` if it minimizes `frechetObjective M xs` over `X`. -/
def IsConstrainedFrechetMean {n : ℕ} (X : Set M) (xs : Fin n → M) (x_bar : M) : Prop :=
  x_bar ∈ X ∧ ∀ x ∈ X, frechetObjective M xs x_bar ≤ frechetObjective M xs x

theorem isConstrainedFrechetMean_iff {n : ℕ} {X : Set M} {xs : Fin n → M} {x_bar : M} :
    IsConstrainedFrechetMean M X xs x_bar ↔
      x_bar ∈ X ∧ ∀ x ∈ X, frechetObjective M xs x_bar ≤ frechetObjective M xs x := Iff.rfl

/-- **Definition 2 (`main.tex:270`).** The Fréchet variance `Var({x_i}_{i=1}^n) := φ(x_bar)`
evaluated at a Fréchet mean `x_bar`. -/
noncomputable def frechetVariance {n : ℕ} (xs : Fin n → M) (x_bar : M) : ℝ :=
  frechetObjective M xs x_bar

theorem frechetVariance_def {n : ℕ} (xs : Fin n → M) (x_bar : M) :
    frechetVariance M xs x_bar = (1 / (n : ℝ)) * ∑ i : Fin n, dist (xs i) x_bar ^ 2 := by
  rw [frechetVariance, frechetObjective]

end FrechetDefs

section NetworkAssumption

/-- **Assumption 1 (`assum:Network-topology`, `main.tex:273–278`).** The communication network of
`n ≥ 1` agents is connected, and the mixing matrix `W ∈ ℝ^{n × n}` is symmetric, doubly
stochastic (hence entrywise nonnegative), and has strictly positive diagonal entries. The second
largest singular value `σ₂(W) = W.singularValue 1 ∈ [0, 1)` and the mean-zero quadratic-form
spectral gap are proved directly from these hypotheses via
`PaperLib.LinearAlgebra.Matrix.MixingSpectralGap`. -/
structure IsConnectedDoublyStochasticNetwork {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Prop where
  n_pos : 0 < n
  isSymm : W.IsSymm
  doublyStochastic : W ∈ doublyStochastic ℝ (Fin n)
  diag_pos : ∀ i : Fin n, 0 < W i i
  connected : W.supportSimpleGraph.Connected

end NetworkAssumption

section ManifoldAndGradientAssumptions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- **Assumption 2 (`assum:manifold`, `main.tex:280–288`).** `X ⊆ M` is a nonempty geodesically
convex subset of `(M, g)` with sectional curvature bounded by `K_min ≤ K ≤ K_max` and diameter
bounded by `D < inj(X)` (and `D < π / (2 √K_max)` when `K_max > 0`). The comparison constants
`C₁`, `C₂`, `C₃`, `C₄` are canonically determined from `(K_min, K_max, D)` by
`Riemannian.hingedCosineUpperConst`, `Riemannian.hingedCosineLowerConst`,
`Riemannian.logDistortionLowerConst`, and `Riemannian.logDistortionUpperConst`. -/
structure BoundedCurvatureDomain (X : Set M) (K_min K_max D : ℝ) : Prop where
  nonempty : X.Nonempty
  geodConvex : IsGeodesicallyConvexSet I M D X
  curvature_bounds :
    K_min ≤ K_max ∧
      ∀ x ∈ X, ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
        K_min ≤ (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x u v ∧
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x u v ≤ K_max
  diam_pos : 0 < D
  diam_lt_injOn : ENNReal.ofReal D < injRadiusOn I M X
  diam_lt_pi_div_two_sqrt : 0 < K_max → D < Real.pi / (2 * Real.sqrt K_max)
  dist_le_diam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D

/-- **Assumption 3 (`assum:bounded-grad`, `main.tex:294–297`).** Each local objective `f_i : M → ℝ`
is continuously differentiable at every point of `X` and has Riemannian gradient bounded in norm by
`δ > 0`. The `δ`-Lipschitz property on `X` is proved directly from this assumption in
`Papers.arxiv_2603_17096.Deterministic`. -/
structure HasBoundedRiemannianGradient {n : ℕ} (X : Set M) (f : Fin n → M → ℝ)
    (δ : ℝ) : Prop where
  delta_pos : 0 < δ
  contMDiffAt : ∀ i : Fin n, ∀ x ∈ X, ContMDiffAt I 𝓘(ℝ) 1 (f i) x
  grad_norm_le : ∀ i : Fin n, ∀ x ∈ X, ‖TauCeti.Manifold.mgradient I (f i) x‖ ≤ δ

end ManifoldAndGradientAssumptions

section ScalarParameters

/-- Initial gradient step size `η₀ := min {1, D / G}` (`thm:stochastic-consensus`, line 312). -/
noncomputable def initialStepSize (D G : ℝ) : ℝ :=
  min 1 (D / G)

theorem initialStepSize_def (D G : ℝ) : initialStepSize D G = min 1 (D / G) := by
  rw [initialStepSize]

/-- Diminishing gradient step size `η_t := η₀ / √t` (`thm:stochastic-consensus`, line 312). -/
noncomputable def stepSize (η₀ : ℝ) (t : ℕ) : ℝ :=
  η₀ / Real.sqrt (t : ℝ)

theorem stepSize_def (η₀ : ℝ) (t : ℕ) : stepSize η₀ t = η₀ / Real.sqrt (t : ℝ) := by
  rw [stepSize]

/-- Consensus step size `s := C₂ / (2 C₁)` (`thm:stochastic-consensus`, line 312). -/
noncomputable def consensusStepSize (C₁ C₂ : ℝ) : ℝ :=
  C₂ / (2 * C₁)

theorem consensusStepSize_def (C₁ C₂ : ℝ) : consensusStepSize C₁ C₂ = C₂ / (2 * C₁) := by
  rw [consensusStepSize]

/-- Contraction parameter `ξ := C₂^3 (1 - σ₂) / (4 C₁ (1 + C₄ D^2)^2)`
(`thm:stochastic-consensus`, line 318). -/
noncomputable def xiParam (C₁ C₂ C₄ D σ₂ : ℝ) : ℝ :=
  (C₂ ^ 3 * (1 - σ₂)) / (4 * C₁ * (1 + C₄ * D ^ 2) ^ 2)

theorem xiParam_def (C₁ C₂ C₄ D σ₂ : ℝ) :
    xiParam C₁ C₂ C₄ D σ₂ = (C₂ ^ 3 * (1 - σ₂)) / (4 * C₁ * (1 + C₄ * D ^ 2) ^ 2) := by
  rw [xiParam]

/-- Series constant `C(ξ) := (1 + ξ^2) / ξ^4` (`thm:stochastic-consensus`, line 318). -/
noncomputable def cXiParam (ξ : ℝ) : ℝ :=
  (1 + ξ ^ 2) / ξ ^ 4

theorem cXiParam_def (ξ : ℝ) : cXiParam ξ = (1 + ξ ^ 2) / ξ ^ 4 := by
  rw [cXiParam]

/-- Variance constant `B := (1 - ξ) (2 C₁ (σ^2 + δ^2) + ξ⁻¹ δ^2)`
(`thm:stochastic-consensus`, line 318). -/
noncomputable def bParam (C₁ ξ σ δ : ℝ) : ℝ :=
  (1 - ξ) * (2 * C₁ * (σ ^ 2 + δ ^ 2) + ξ⁻¹ * δ ^ 2)

theorem bParam_def (C₁ ξ σ δ : ℝ) :
    bParam C₁ ξ σ δ = (1 - ξ) * (2 * C₁ * (σ ^ 2 + δ ^ 2) + ξ⁻¹ * δ ^ 2) := by
  rw [bParam]

/-- Consensus contraction factor `ρ₁ := 1 - ξ` (`prop:var_x_var_y_alg_1`, line 446). -/
noncomputable def rho1Param (ξ : ℝ) : ℝ :=
  1 - ξ

theorem rho1Param_def (ξ : ℝ) : rho1Param ξ = 1 - ξ := by
  rw [rho1Param]

/-- Combined recurrence contraction factor `ρ₂ := 1 - ξ^2` (line 509). -/
noncomputable def rho2Param (ξ : ℝ) : ℝ :=
  1 - ξ ^ 2

theorem rho2Param_def (ξ : ℝ) : rho2Param ξ = 1 - ξ ^ 2 := by
  rw [rho2Param]

/-- Global empirical objective `f(x) := (1 / n) ∑_{i=1}^n f_i(x_i)` on product iterates
`x : Fin n → M` (`main.tex:224`). -/
noncomputable def globalObjective {M : Type*} {n : ℕ} (f : Fin n → M → ℝ) (x : Fin n → M) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, f i (x i)

theorem globalObjective_def {M : Type*} {n : ℕ} (f : Fin n → M → ℝ) (x : Fin n → M) :
    globalObjective f x = (1 / (n : ℝ)) * ∑ i : Fin n, f i (x i) := by
  rw [globalObjective]

end ScalarParameters

section ManifoldStepsAndRun

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Local stochastic Riemannian gradient update (Equation (1a)):
`y_i^{t+1} = exp_{x_i^t}(-η_t \widehat{grad} f_i(x_i^t))`. -/
noncomputable def gradientStep (x : M) (η : ℝ) (g_hat : TangentSpace I x) : M :=
  TauCeti.Manifold.riemannianExp I M x (-η • g_hat)

theorem gradientStep_def (x : M) (η : ℝ) (g_hat : TangentSpace I x) :
    gradientStep I M x η g_hat = TauCeti.Manifold.riemannianExp I M x (-η • g_hat) := by
  rw [gradientStep]

/-- Intrinsic manifold-valued consensus update (Equation (1b)):
`x_i^{t+1} = exp_{y_i^{t+1}}(s ∑_{j=1}^n w_{ij} log_{y_i^{t+1}}(y_j^{t+1}))`. -/
noncomputable def consensusStep {n : ℕ} (X : Set M) (D : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (s : ℝ) (y : Fin n → M) (i : Fin n) : M :=
  TauCeti.Manifold.riemannianExp I M (y i)
    (s • ∑ j : Fin n, W i j • logMap I M X D (y i) (y j))

theorem consensusStep_def {n : ℕ} (X : Set M) (D : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (s : ℝ) (y : Fin n → M) (i : Fin n) :
    consensusStep I M X D W s y i =
      TauCeti.Manifold.riemannianExp I M (y i)
        (s • ∑ j : Fin n, W i j • logMap I M X D (y i) (y j)) := by
  rw [consensusStep]

/-- **Assumption 4 (`assum:unbiased-estimator`, `main.tex:299–306`) and DRD trajectory.**
Bundles a filtered probability space `(Ω, m0, μ)` with filtration `ℱ : Filtration ℕ m0`, iterates
`x_i^t`, intermediate iterates `y_i^t`, measurable Fréchet-mean selections `\bar{x}^t`,
`\bar{y}^t`, and stochastic gradient estimators `\widehat{grad} f_i(x_i^t)` satisfying
Equations (1a)–(1b) and Assumption 4. All integrability properties follow automatically from
boundedness on `X` together with the measurability fields below. -/
structure DRDStochasticRun {n : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0)
    (X : Set M) (f : Fin n → M → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (K_min K_max D G σ : ℝ) where
  g_pos : 0 < G
  sigma_nonneg : 0 ≤ σ
  /-- Local agent iterates `x_i^t ∈ X` at iteration `t ≥ 1` and node `i : Fin n`. -/
  x : ℕ → Fin n → Ω → M
  /-- Intermediate local Riemannian gradient iterates `y_i^{t+1} ∈ X`. -/
  y : ℕ → Fin n → Ω → M
  /-- Constrained Fréchet mean `\bar{x}^t ∈ X` of `{x_i^t}_{i=1}^n`. -/
  x_bar : ℕ → Ω → M
  /-- Constrained Fréchet mean `\bar{y}^{t+1} ∈ X` of `{y_i^{t+1}}_{i=1}^n`. -/
  y_bar : ℕ → Ω → M
  /-- Common initial point `x^1 ∈ X` shared by all nodes at `t = 1`. -/
  x_init : Ω → M
  /-- Stochastic Riemannian gradient estimator `\widehat{\mathrm{grad}} f_i(x_i^t)`. -/
  g_hat : ∀ (t : ℕ) (i : Fin n) (ω₀ : Ω), TangentSpace I (x t i ω₀)
  init_consensus : ∀ i : Fin n, ∀ ω₀ : Ω, x 1 i ω₀ = x_init ω₀
  x_init_mem : ∀ ω₀ : Ω, x_init ω₀ ∈ X
  x_mem : ∀ t : ℕ, 1 ≤ t → ∀ i : Fin n, ∀ ω₀ : Ω, x t i ω₀ ∈ X
  y_mem : ∀ t : ℕ, 1 ≤ t → ∀ i : Fin n, ∀ ω₀ : Ω, y (t + 1) i ω₀ ∈ X
  y_eq : ∀ t : ℕ, 1 ≤ t → ∀ i : Fin n, ∀ ω₀ : Ω,
    y (t + 1) i ω₀ = gradientStep I M (x t i ω₀) (stepSize (initialStepSize D G) t) (g_hat t i ω₀)
  x_eq : ∀ t : ℕ, 1 ≤ t → ∀ i : Fin n, ∀ ω₀ : Ω,
    x (t + 1) i ω₀ =
      consensusStep I M X D W
        (consensusStepSize (Riemannian.hingedCosineUpperConst K_min D)
          (Riemannian.hingedCosineLowerConst K_max D))
        (fun j ↦ y (t + 1) j ω₀) i
  x_measurable : ∀ t : ℕ, 1 ≤ t → ∀ i : Fin n, StronglyMeasurable[ℱ t] (x t i)
  x_bar_measurable : ∀ t : ℕ, 1 ≤ t → StronglyMeasurable[ℱ t] (x_bar t)
  y_measurable : ∀ t : ℕ, 1 ≤ t → ∀ i : Fin n, StronglyMeasurable (y (t + 1) i)
  x_bar_mean : ∀ t : ℕ, 1 ≤ t → ∀ ω₀ : Ω,
    IsConstrainedFrechetMean M X (fun i ↦ x t i ω₀) (x_bar t ω₀)
  y_bar_mean : ∀ t : ℕ, 1 ≤ t → ∀ ω₀ : Ω,
    IsConstrainedFrechetMean M X (fun i ↦ y (t + 1) i ω₀) (y_bar (t + 1) ω₀)
  condExp_inner_eq : ∀ t : ℕ, 1 ≤ t → ∀ i : Fin n, ∀ z : Ω → M,
    StronglyMeasurable[ℱ t] z → (∀ ω₀ : Ω, z ω₀ ∈ X) →
      μ[fun ω₀ ↦ inner ℝ (logMap I M X D (x t i ω₀) (z ω₀)) (g_hat t i ω₀) | ℱ t] =ᵐ[μ]
        fun ω₀ ↦ inner ℝ (logMap I M X D (x t i ω₀) (z ω₀))
          (TauCeti.Manifold.mgradient I (f i) (x t i ω₀))
  condExp_var_le : ∀ t : ℕ, 1 ≤ t → ∀ i : Fin n,
    ∀ᵐ ω₀ ∂μ,
      μ[fun ω₀' ↦
        ‖g_hat t i ω₀' - TauCeti.Manifold.mgradient I (f i) (x t i ω₀')‖ ^ 2 | ℱ t] ω₀ ≤ σ ^ 2
  grad_norm_ae_le : ∀ t : ℕ, 1 ≤ t → ∀ i : Fin n, ∀ᵐ ω₀ ∂μ, ‖g_hat t i ω₀‖ ≤ G
  aestronglyMeasurable_var_err : ∀ t : ℕ, 1 ≤ t → ∀ i : Fin n,
    AEStronglyMeasurable
      (fun ω₀ ↦ ‖g_hat t i ω₀ - TauCeti.Manifold.mgradient I (f i) (x t i ω₀)‖ ^ 2) μ
  aestronglyMeasurable_grad_sq : ∀ t : ℕ, 1 ≤ t → ∀ i : Fin n,
    AEStronglyMeasurable (fun ω₀ ↦ ‖TauCeti.Manifold.mgradient I (f i) (x t i ω₀)‖ ^ 2) μ
  aestronglyMeasurable_inner_hat : ∀ t : ℕ, 1 ≤ t → ∀ i : Fin n, ∀ z : Ω → M,
    StronglyMeasurable[ℱ t] z → (∀ ω₀ : Ω, z ω₀ ∈ X) →
      AEStronglyMeasurable
        (fun ω₀ ↦ inner ℝ (logMap I M X D (x t i ω₀) (z ω₀)) (g_hat t i ω₀)) μ
  aestronglyMeasurable_inner_true : ∀ t : ℕ, 1 ≤ t → ∀ i : Fin n, ∀ z : Ω → M,
    StronglyMeasurable[ℱ t] z → (∀ ω₀ : Ω, z ω₀ ∈ X) →
      AEStronglyMeasurable
        (fun ω₀ ↦ inner ℝ (logMap I M X D (x t i ω₀) (z ω₀))
          (TauCeti.Manifold.mgradient I (f i) (x t i ω₀))) μ

end ManifoldStepsAndRun

end Papers.arxiv_2603_17096

end
