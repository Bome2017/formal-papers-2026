module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubert Villuendas, Mathieu Besançon, Jérôme
   Malick, "First-Order Methods for Wasserstein Distributionally Robust Constrained
   Optimization", arXiv:2607.11460 (v2), https://arxiv.org/abs/2607.11460. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Distributions.Gaussian.CharFun

/-!
# Core Definitions for Smooth Wasserstein Distributionally Robust Optimization

Canonical carriers, objectives, tilted sampling measures, Monte Carlo gradient estimators, and
standing assumptions from Villuendas, Besançon, and Malick (`arXiv:2607.11460v2`).

## Main declarations

* `Papers.arxiv_2607_11460.gaussianCenterMeasure`: isotropic multivariate Gaussian
  `𝓝(m, σ² I)` on `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2607_11460.empiricalMeasure`: empirical probability measure
  `(1 / N) ∑ k, δ_{ξHat k}`.
* `Papers.arxiv_2607_11460.wdroTransportDist`: Wasserstein transport cost `W_c(Q₁, Q₂)` via
  `TauCeti.transportCost`.
* `Papers.arxiv_2607_11460.wdroInnerSmooth`, `Papers.arxiv_2607_11460.smoothedWDROObj`:
  log-sum-exp inner surrogate `φ_ε(x, λ, ξ)` and smoothed dual WDRO objective `F(x, λ)`.
* `Papers.arxiv_2607_11460.tiltedSamplingMeasure`: Gibbs-tilted Gaussian distribution
  `π_{x,λ}(· | ξ)`.
* `Papers.arxiv_2607_11460.smoothedWDROGradX`, `Papers.arxiv_2607_11460.smoothedWDROGradLam`:
  closed-form `x`-gradient and `λ`-partial derivative of `F`.
* `Papers.arxiv_2607_11460.mcLocalGradX`, `Papers.arxiv_2607_11460.mcLocalCostAvg`,
  `Papers.arxiv_2607_11460.mcMiniBatchGradX`, `Papers.arxiv_2607_11460.mcMiniBatchGradLam`:
  self-normalized importance-sampling mini-batch Monte Carlo gradient estimators.
* `Papers.arxiv_2607_11460.IsSmoothConvexObjective`,
  `Papers.arxiv_2607_11460.IsCompactScenarioDecision`,
  `Papers.arxiv_2607_11460.HasQuadraticCostBounds`: standing assumptions (Assumptions 1–3) plus
  ambient regularity predicates on `ℝ^d`.

## Source correspondence

* `wdro.tex:279` (`\widehat{\mathbb{P}}_N`): `empiricalMeasure`.
* `wdro.tex:286-292` (`eq: wasserstein distance`): `wdroTransportDist`.
* `wdro.tex:343-362` (`eq: regularized WDRO with duality`): `smoothedWDROObj`.
* `wdro.tex:381-387` (`assump: f is sufficiently smooth`): `IsSmoothConvexObjective`.
* `wdro.tex:426-432` (`assump: Xi is compact`): `IsCompactScenarioDecision`.
* `wdro.tex:435` (`\|f\|_\infty`): `unifLossNorm`.
* `wdro.tex:439-446` (`assump: continuity of the cost function for Wasserstein`):
  `HasQuadraticCostBounds`.
* `wdro.tex:459-462` (`eq: definition of the distribution defining the robust gradient`):
  `tiltedSamplingMeasure`.
* `wdro.tex:492-496` (`eq: gradient estimate`): `mcMiniBatchGradX`, `mcMiniBatchGradLam`.
* `wdro.tex:636-642` (`m_c`, `λ_max`, `φ_ε`): `expectedCenterCost`, `lambdaMaxOf`,
  `wdroInnerSmooth`.
* `wdro.tex:677` (`λ_max` explicit): `lambdaMaxExplicit`.

## Formalization notes

Ambient `ℝ^d` regularity extensions are factored explicitly alongside the compact-support `Xi`
assumptions for Gaussian integrals.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_11460

/-! ### 1. Gaussian center measure, empirical measure, and transport cost -/

section MeasuresAndCost

/-- Isotropic multivariate Gaussian measure `𝓝(m, σ² I)` on `EuclideanSpace ℝ (Fin d)`. -/
def gaussianCenterMeasure {d : ℕ} (m : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.multivariateGaussian m ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Definitional unfolding of `gaussianCenterMeasure`. -/
theorem gaussianCenterMeasure_def {d : ℕ} (m : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    gaussianCenterMeasure m σ =
      ProbabilityTheory.multivariateGaussian m
        ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rfl

/-- `gaussianCenterMeasure m σ` is a probability measure. -/
instance instIsProbabilityMeasureGaussianCenterMeasure {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    IsProbabilityMeasure (gaussianCenterMeasure m σ) := by
  rw [gaussianCenterMeasure_def]
  infer_instance

/-- `gaussianCenterMeasure m σ` is an isotropic affine pushforward `z ↦ m + σ • z` of the
standard Gaussian measure on `EuclideanSpace ℝ (Fin d)`. -/
theorem gaussianCenterMeasure_eq_map_stdGaussian {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    gaussianCenterMeasure m σ =
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun z ↦ m + σ • z) := by
  have hS : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  refine Measure.ext_of_charFun ?_
  ext t
  rw [gaussianCenterMeasure_def, ProbabilityTheory.charFun_multivariateGaussian hS]
  have hmul : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec t.ofLp = σ ^ 2 • t.ofLp := by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hdot : t.ofLp ⬝ᵥ ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec t.ofLp =
      σ ^ 2 * ‖t‖ ^ 2 := by
    rw [hmul, dotProduct_smul, smul_eq_mul, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [hdot, MeasureTheory.charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have hexp : (fun z : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (⟪m + σ • z, t⟫ * Complex.I)) =
      fun z ↦ Complex.exp (⟪t, m⟫ * Complex.I) * Complex.exp (⟪z, σ • t⟫ * Complex.I) := by
    ext z
    rw [← Complex.exp_add, inner_add_left, real_inner_smul_left, ← real_inner_smul_right,
      real_inner_comm t m]
    push_cast
    ring_nf
  rw [hexp, integral_const_mul]
  have hstd := ProbabilityTheory.charFun_stdGaussian (σ • t)
  rw [MeasureTheory.charFun_apply] at hstd
  rw [hstd, ← Complex.exp_add]
  congr 1
  simp only [norm_smul, Real.norm_eq_abs]
  rw [← Complex.ofReal_pow, mul_pow, sq_abs]
  push_cast
  ring

/-- `gaussianCenterMeasure m σ` equals the pushforward of `Measure.pi (fun _ => gaussianReal 0 1)`
under `z ↦ m + σ • WithLp.toLp 2 z`. -/
theorem gaussianCenterMeasure_eq_map_pi {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    gaussianCenterMeasure m σ =
      (Measure.pi (fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1)).map
        (fun z ↦ m + σ • WithLp.toLp 2 z) := by
  rw [gaussianCenterMeasure_eq_map_stdGaussian, ← ProbabilityTheory.map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Expectation under `gaussianCenterMeasure m σ` equals expectation under `stdGaussian` composed
with `z ↦ m + σ • z`. -/
theorem integral_gaussianCenterMeasure {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (m : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → F)
    (hg : AEStronglyMeasurable g (gaussianCenterMeasure m σ)) :
    ∫ ζ, g ζ ∂gaussianCenterMeasure m σ =
      ∫ z, g (m + σ • z) ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  rw [gaussianCenterMeasure_eq_map_stdGaussian]
  rw [integral_map (by fun_prop)]
  rwa [← gaussianCenterMeasure_eq_map_stdGaussian]

/-- Empirical probability distribution `N⁻¹ • ∑ k, δ_{ξHat k}` on a measurable space. -/
def empiricalMeasure {α : Type*} [MeasurableSpace α] {N : ℕ} (ξHat : Fin N → α) : Measure α :=
  (N : ℝ≥0∞)⁻¹ • ∑ k : Fin N, Measure.dirac (ξHat k)

/-- Definitional unfolding of `empiricalMeasure`. -/
theorem empiricalMeasure_def {α : Type*} [MeasurableSpace α] {N : ℕ} (ξHat : Fin N → α) :
    empiricalMeasure ξHat = (N : ℝ≥0∞)⁻¹ • ∑ k : Fin N, Measure.dirac (ξHat k) := by
  rfl

/-- `empiricalMeasure ξHat` is a probability measure whenever `0 < N`. -/
theorem isProbabilityMeasure_empiricalMeasure {α : Type*} [MeasurableSpace α] {N : ℕ}
    (hN : 0 < N) (ξHat : Fin N → α) : IsProbabilityMeasure (empiricalMeasure ξHat) := by
  constructor
  rw [empiricalMeasure_def, smul_apply, smul_eq_mul]
  have hsum : ∀ s : Finset (Fin N), (∑ k ∈ s, Measure.dirac (ξHat k)) Set.univ = s.card := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, add_apply, ih, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, Finset.card_insert_of_notMem ha, Nat.cast_add,
        Nat.cast_one, add_comm]
  rw [hsum Finset.univ, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N)

/-- Wasserstein optimal transport cost `W_c(Q₁, Q₂)` via `TauCeti.transportCost`. -/
def wdroTransportDist {α : Type*} [MeasurableSpace α] (c : α → α → ℝ)
    (Q₁ Q₂ : Measure α) : ℝ≥0∞ :=
  TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z.1 z.2)) Q₁ Q₂

/-- Definitional unfolding of `wdroTransportDist`. -/
theorem wdroTransportDist_def {α : Type*} [MeasurableSpace α] (c : α → α → ℝ)
    (Q₁ Q₂ : Measure α) :
    wdroTransportDist c Q₁ Q₂ =
      TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z.1 z.2)) Q₁ Q₂ := by
  rfl

end MeasuresAndCost

/-! ### 2. Smoothed WDRO objective, tilted measure, gradients, and MC estimators -/

section ObjectiveScalar

variable {E : Type*} {d : ℕ}

/-- Log-tilting exponent `(f(x, ζ) - λ c(ξ, ζ)) / ε`. -/
def wdroLogTilt (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (x : E) (lam : ℝ) (ξ ζ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (f x ζ - lam * c ξ ζ) / ε

/-- Evaluation formula for `wdroLogTilt`. -/
@[simp]
theorem wdroLogTilt_apply (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (x : E) (lam : ℝ) (ξ ζ : EuclideanSpace ℝ (Fin d)) :
    wdroLogTilt f c ε x lam ξ ζ = (f x ζ - lam * c ξ ζ) / ε := by
  rfl

/-- Gibbs-tilted Gaussian distribution `π_{x,λ}(· | ξ)` with density proportional to
`exp ((f(x, ζ) - λ c(ξ, ζ)) / ε)` against `𝓝(ξ, σ² I)`. -/
def tiltedSamplingMeasure (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε σ : ℝ) (x : E) (lam : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (gaussianCenterMeasure ξ σ).tilted (wdroLogTilt f c ε x lam ξ)

/-- Definitional unfolding of `tiltedSamplingMeasure`. -/
theorem tiltedSamplingMeasure_def (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε σ : ℝ) (x : E) (lam : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    tiltedSamplingMeasure f c ε σ x lam ξ =
      (gaussianCenterMeasure ξ σ).tilted (wdroLogTilt f c ε x lam ξ) := by
  rfl

/-- Entropic inner smoothed surrogate `φ_ε(x, λ, ξ)`. -/
def wdroInnerSmooth (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε σ : ℝ) (x : E) (lam : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ε * Real.log (∫ ζ, Real.exp (wdroLogTilt f c ε x lam ξ ζ) ∂gaussianCenterMeasure ξ σ)

/-- Definitional unfolding of `wdroInnerSmooth`. -/
theorem wdroInnerSmooth_def (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε σ : ℝ) (x : E) (lam : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    wdroInnerSmooth f c ε σ x lam ξ =
      ε * Real.log (∫ ζ, Real.exp (wdroLogTilt f c ε x lam ξ ζ) ∂gaussianCenterMeasure ξ σ) := by
  rfl

/-- Smoothed dual WDRO objective `F(x, λ) = λ ϱ + N⁻¹ ∑ k, φ_ε(x, λ, ξHat_k)`. -/
def smoothedWDROObj {N : ℕ} (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    (ε σ ϱ : ℝ) (x : E) (lam : ℝ) : ℝ :=
  lam * ϱ + (N : ℝ)⁻¹ * ∑ k : Fin N, wdroInnerSmooth f c ε σ x lam (ξHat k)

/-- Definitional unfolding of `smoothedWDROObj`. -/
theorem smoothedWDROObj_def {N : ℕ} (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    (ε σ ϱ : ℝ) (x : E) (lam : ℝ) :
    smoothedWDROObj f c ξHat ε σ ϱ x lam =
      lam * ϱ + (N : ℝ)⁻¹ * ∑ k : Fin N, wdroInnerSmooth f c ε σ x lam (ξHat k) := by
  rfl

/-- Closed-form `λ`-partial derivative `∂_λ F(x, λ)`. -/
def smoothedWDROGradLam {N : ℕ} (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    (ε σ ϱ : ℝ) (x : E) (lam : ℝ) : ℝ :=
  ϱ - (N : ℝ)⁻¹ * ∑ k : Fin N,
    ∫ ζ, c (ξHat k) ζ ∂tiltedSamplingMeasure f c ε σ x lam (ξHat k)

/-- Definitional unfolding of `smoothedWDROGradLam`. -/
theorem smoothedWDROGradLam_def {N : ℕ} (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    (ε σ ϱ : ℝ) (x : E) (lam : ℝ) :
    smoothedWDROGradLam f c ξHat ε σ ϱ x lam =
      ϱ - (N : ℝ)⁻¹ * ∑ k : Fin N,
        ∫ ζ, c (ξHat k) ζ ∂tiltedSamplingMeasure f c ε σ x lam (ξHat k) := by
  rfl

/-- Importance weight `w(ζ) = exp ((f(x, ζ) - λ c(ξ, ζ)) / ε)`. -/
def mcWeight (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (x : E) (lam : ℝ) (ξ ζ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (wdroLogTilt f c ε x lam ξ ζ)

/-- Evaluation formula for `mcWeight`. -/
@[simp]
theorem mcWeight_apply (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (x : E) (lam : ℝ) (ξ ζ : EuclideanSpace ℝ (Fin d)) :
    mcWeight f c ε x lam ξ ζ = Real.exp ((f x ζ - lam * c ξ ζ) / ε) := by
  rfl

/-- Positivity of `mcWeight`. -/
theorem mcWeight_pos (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (x : E) (lam : ℝ) (ξ ζ : EuclideanSpace ℝ (Fin d)) :
    0 < mcWeight f c ε x lam ξ ζ := by
  rw [mcWeight_apply]
  exact Real.exp_pos _

/-- Local self-normalized Monte Carlo cost average for `λ`-gradient estimation. -/
def mcLocalCostAvg {S : ℕ} (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (x : E) (lam : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    (ζ : Fin S → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ s : Fin S, mcWeight f c ε x lam ξ (ζ s))⁻¹ *
    ∑ s : Fin S, mcWeight f c ε x lam ξ (ζ s) * c ξ (ζ s)

/-- Definitional unfolding of `mcLocalCostAvg`. -/
theorem mcLocalCostAvg_def {S : ℕ} (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (x : E) (lam : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    (ζ : Fin S → EuclideanSpace ℝ (Fin d)) :
    mcLocalCostAvg f c ε x lam ξ ζ =
      (∑ s : Fin S, mcWeight f c ε x lam ξ (ζ s))⁻¹ *
        ∑ s : Fin S, mcWeight f c ε x lam ξ (ζ s) * c ξ (ζ s) := by
  rfl

/-- Mini-batch Monte Carlo `λ`-gradient estimator `G_λ^J(x, λ)`. -/
def mcMiniBatchGradLam {N S : ℕ} (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    (ε ϱ : ℝ) (x : E) (lam : ℝ) (J : Finset (Fin N))
    (ζ : Fin N → Fin S → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ϱ - (J.card : ℝ)⁻¹ * ∑ k ∈ J, mcLocalCostAvg f c ε x lam (ξHat k) (ζ k)

/-- Definitional unfolding of `mcMiniBatchGradLam`. -/
theorem mcMiniBatchGradLam_def {N S : ℕ} (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    (ε ϱ : ℝ) (x : E) (lam : ℝ) (J : Finset (Fin N))
    (ζ : Fin N → Fin S → EuclideanSpace ℝ (Fin d)) :
    mcMiniBatchGradLam f c ξHat ε ϱ x lam J ζ =
      ϱ - (J.card : ℝ)⁻¹ * ∑ k ∈ J, mcLocalCostAvg f c ε x lam (ξHat k) (ζ k) := by
  rfl

end ObjectiveScalar

section ObjectiveVector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {d : ℕ}

/-- Closed-form `x`-gradient `∇_x F(x, λ)` averaged over tilted sampling measures. -/
def smoothedWDROGradX {N : ℕ} (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    (ε σ : ℝ) (x : E) (lam : ℝ) : E :=
  (N : ℝ)⁻¹ • ∑ k : Fin N,
    ∫ ζ, gradient (fun y ↦ f y ζ) x ∂tiltedSamplingMeasure f c ε σ x lam (ξHat k)

/-- Definitional unfolding of `smoothedWDROGradX`. -/
theorem smoothedWDROGradX_def {N : ℕ} (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    (ε σ : ℝ) (x : E) (lam : ℝ) :
    smoothedWDROGradX f c ξHat ε σ x lam =
      (N : ℝ)⁻¹ • ∑ k : Fin N,
        ∫ ζ, gradient (fun y ↦ f y ζ) x ∂tiltedSamplingMeasure f c ε σ x lam (ξHat k) := by
  rfl

/-- Local self-normalized Monte Carlo `x`-gradient estimator for center `ξ` using `S` draws. -/
def mcLocalGradX {S : ℕ} (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (x : E) (lam : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    (ζ : Fin S → EuclideanSpace ℝ (Fin d)) : E :=
  (∑ s : Fin S, mcWeight f c ε x lam ξ (ζ s))⁻¹ •
    ∑ s : Fin S, mcWeight f c ε x lam ξ (ζ s) • gradient (fun y ↦ f y (ζ s)) x

/-- Definitional unfolding of `mcLocalGradX`. -/
theorem mcLocalGradX_def {S : ℕ} (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (x : E) (lam : ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    (ζ : Fin S → EuclideanSpace ℝ (Fin d)) :
    mcLocalGradX f c ε x lam ξ ζ =
      (∑ s : Fin S, mcWeight f c ε x lam ξ (ζ s))⁻¹ •
        ∑ s : Fin S, mcWeight f c ε x lam ξ (ζ s) • gradient (fun y ↦ f y (ζ s)) x := by
  rfl

/-- Mini-batch Monte Carlo `x`-gradient estimator `G_x^J(x, λ)`. -/
def mcMiniBatchGradX {N S : ℕ} (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (x : E) (lam : ℝ) (J : Finset (Fin N))
    (ζ : Fin N → Fin S → EuclideanSpace ℝ (Fin d)) : E :=
  (J.card : ℝ)⁻¹ • ∑ k ∈ J, mcLocalGradX f c ε x lam (ξHat k) (ζ k)

/-- Definitional unfolding of `mcMiniBatchGradX`. -/
theorem mcMiniBatchGradX_def {N S : ℕ} (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (x : E) (lam : ℝ) (J : Finset (Fin N))
    (ζ : Fin N → Fin S → EuclideanSpace ℝ (Fin d)) :
    mcMiniBatchGradX f c ξHat ε x lam J ζ =
      (J.card : ℝ)⁻¹ • ∑ k ∈ J, mcLocalGradX f c ε x lam (ξHat k) (ζ k) := by
  rfl

end ObjectiveVector

/-! ### 3. Standing assumptions and dual upper-bound constants -/

section AssumptionsAndConstants

variable {d : ℕ}

/-- **Assumption 1**: for every scenario `ξ ∈ Xi`, `x ↦ f x ξ` is `C²` and convex on an open
convex neighborhood `U` of `conv(X)`, and for every `x ∈ U`, `ξ ↦ gradient (f · ξ) x` is
continuous on `Xi`. -/
def IsSmoothConvexObjective {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (X : Set E) (Xi : Set (EuclideanSpace ℝ (Fin d)))
    (f : E → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ U : Set E, IsOpen U ∧ Convex ℝ U ∧ convexHull ℝ X ⊆ U ∧
    (∀ ξ ∈ Xi, ContDiffOn ℝ 2 (fun x ↦ f x ξ) U) ∧
    (∀ ξ ∈ Xi, ConvexOn ℝ U (fun x ↦ f x ξ)) ∧
    (∀ x ∈ U, ContinuousOn (fun ξ ↦ gradient (fun y ↦ f y ξ) x) Xi)

/-- **Assumption 2**: `Xi ⊂ ℝ^d` and `X ⊂ E` are compact and nonempty. -/
structure IsCompactScenarioDecision {E : Type*} [TopologicalSpace E]
    (X : Set E) (Xi : Set (EuclideanSpace ℝ (Fin d))) : Prop where
  isCompact_Xi : IsCompact Xi
  nonempty_Xi : Xi.Nonempty
  isCompact_X : IsCompact X
  nonempty_X : X.Nonempty

/-- **Assumption 3**: ground cost `c` is comparable to the squared Euclidean distance on `Xi` with
constants `μ, Lc > 0` and vanishes on the diagonal. -/
structure HasQuadraticCostBounds (Xi : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (μ Lc : ℝ) : Prop where
  mu_pos : 0 < μ
  Lc_pos : 0 < Lc
  nonneg_cost : ∀ ξ ∈ Xi, ∀ ζ ∈ Xi, 0 ≤ c ξ ζ
  lower_quad : ∀ ξ ∈ Xi, ∀ ζ ∈ Xi, μ * ‖ξ - ζ‖ ^ 2 ≤ c ξ ζ
  upper_quad : ∀ ξ ∈ Xi, ∀ ζ ∈ Xi, c ξ ζ ≤ Lc * ‖ξ - ζ‖ ^ 2
  diag_zero : ∀ ξ ∈ Xi, c ξ ξ = 0

/-- Ambient `ℝ^d` measurability and boundedness companion hypotheses used when integrating `f` and
`c` against the full-space Gaussian `𝓝(ξHat_k, σ² I)`. -/
def HasAmbientGaussianBounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (X : Set E)
    (f : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (M C μ Lc : ℝ) : Prop :=
  ∃ U : Set E, IsOpen U ∧ Convex ℝ U ∧ convexHull ℝ X ⊆ U ∧
    (∀ ζ, ContDiffOn ℝ 2 (fun x ↦ f x ζ) U) ∧
    (∀ ζ, ConvexOn ℝ U (fun x ↦ f x ζ)) ∧
    (∀ x, Measurable (fun ζ ↦ f x ζ)) ∧
    (∀ x, Continuous (fun ζ ↦ gradient (fun y ↦ f y ζ) x)) ∧
    (∀ x, Continuous (fun ζ ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ f z ζ) y) x)) ∧
    0 ≤ M ∧ 0 ≤ C ∧
    (∀ x ∈ U, ∀ ζ, |f x ζ| ≤ M) ∧
    (∀ x ∈ U, ∀ ζ, ‖gradient (fun y ↦ f y ζ) x‖ ≤ C) ∧
    (∀ K : Set E, IsCompact K → K ⊆ U →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ∀ ζ, ‖fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ f z ζ) y) x‖ ≤ B) ∧
    (∀ ξ, Measurable (fun ζ ↦ c ξ ζ)) ∧
    0 < μ ∧ 0 < Lc ∧
    (∀ ξ ζ, μ * ‖ξ - ζ‖ ^ 2 ≤ c ξ ζ) ∧
    (∀ ξ ζ, c ξ ζ ≤ Lc * ‖ξ - ζ‖ ^ 2)

/-- Uniform supremum norm `‖f‖_∞ := sSup {|f(x, ξ)| | x ∈ conv(X), ξ ∈ Xi}`. -/
def unifLossNorm {E : Type*} [AddCommGroup E] [Module ℝ E] (X : Set E)
    (Xi : Set (EuclideanSpace ℝ (Fin d))) (f : E → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ convexHull ℝ X, ∃ ξ ∈ Xi, r = |f x ξ|}

/-- Definitional unfolding of `unifLossNorm`. -/
theorem unifLossNorm_def {E : Type*} [AddCommGroup E] [Module ℝ E] (X : Set E)
    (Xi : Set (EuclideanSpace ℝ (Fin d))) (f : E → EuclideanSpace ℝ (Fin d) → ℝ) :
    unifLossNorm X Xi f = sSup {r : ℝ | ∃ x ∈ convexHull ℝ X, ∃ ξ ∈ Xi, r = |f x ξ|} := by
  rfl

/-- For a convex feasible set `X`, `unifLossNorm X Xi f` coincides with the supremum over
`x ∈ X` and `ξ ∈ Xi` (`wdro.tex:435`). -/
theorem unifLossNorm_eq_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}
    (hX : Convex ℝ X) (Xi : Set (EuclideanSpace ℝ (Fin d)))
    (f : E → EuclideanSpace ℝ (Fin d) → ℝ) :
    unifLossNorm X Xi f = sSup {r : ℝ | ∃ x ∈ X, ∃ ξ ∈ Xi, r = |f x ξ|} := by
  rw [unifLossNorm_def, hX.convexHull_eq]

/-- Diameter of the ground cost on `Xi`: `C_c := sSup {c ξ ζ | ξ ∈ Xi, ζ ∈ Xi}`. -/
def maxCostOnXi (Xi : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ ξ ∈ Xi, ∃ ζ ∈ Xi, r = c ξ ζ}

/-- Definitional unfolding of `maxCostOnXi`. -/
theorem maxCostOnXi_def (Xi : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    maxCostOnXi Xi c = sSup {r : ℝ | ∃ ξ ∈ Xi, ∃ ζ ∈ Xi, r = c ξ ζ} := by
  rfl

/-- Maximal expected center cost `m_c := sup_{k} E_{ζ ∼ 𝓝(ξHat_k, σ² I)}[c(ξHat_k, ζ)]`. -/
def expectedCenterCost {N : ℕ} (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ) : ℝ :=
  ⨆ k : Fin N, ∫ ζ, c (ξHat k) ζ ∂gaussianCenterMeasure (ξHat k) σ

/-- Definitional unfolding of `expectedCenterCost`. -/
theorem expectedCenterCost_def {N : ℕ} (ξHat : Fin N → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ) :
    expectedCenterCost ξHat c σ =
      ⨆ k : Fin N, ∫ ζ, c (ξHat k) ζ ∂gaussianCenterMeasure (ξHat k) σ := by
  rfl

/-- Dual variable upper bound `λ_max := 2 * M / (ϱ - m_c)`. -/
def lambdaMaxOf (M ϱ mc : ℝ) : ℝ := 2 * M / (ϱ - mc)

/-- Definitional unfolding of `lambdaMaxOf`. -/
theorem lambdaMaxOf_def (M ϱ mc : ℝ) : lambdaMaxOf M ϱ mc = 2 * M / (ϱ - mc) := by
  rfl

/-- Explicit dual variable upper bound `λ_max := 2 * M / (ϱ - L_c * σ² * d)`. -/
def lambdaMaxExplicit (M ϱ Lc σ : ℝ) (d : ℕ) : ℝ :=
  2 * M / (ϱ - Lc * σ ^ 2 * d)

/-- Definitional unfolding of `lambdaMaxExplicit`. -/
theorem lambdaMaxExplicit_def (M ϱ Lc σ : ℝ) (d : ℕ) :
    lambdaMaxExplicit M ϱ Lc σ d = 2 * M / (ϱ - Lc * σ ^ 2 * d) := by
  rfl

end AssumptionsAndConstants

end Papers.arxiv_2607_11460

end
