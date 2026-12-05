module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Qing He, Wei Cai, "Weak Adversarial
   Neural Pushforward Method for the McKean-Vlasov / Mean-Field Fokker-Planck Equation",
   arXiv:2603.16186, https://arxiv.org/abs/2603.16186. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.VectorCalculus.Operators
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Tactic.NormNum

/-!
# Core Definitions for McKean-Vlasov WANPM (`arXiv:2603.16186`)

Shared paper-specific operators, potentials, kernels, test functions, pushforward maps, and
benchmark parameter configurations built on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`EuclideanSpace.coordPartialDeriv`, `EuclideanSpace.divergence`, and
`TauCeti.Probability.empiricalFiniteMeasure`).
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ENNReal Laplacian

namespace Papers.arxiv_2603_16186

/-- Harmonic confinement potential `V(x) = (θ / 2) ‖x‖²`. -/
def quadPotential {n : ℕ} (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (θ / 2) * ‖x‖ ^ 2

/-- Unfolding lemma for `quadPotential`. -/
theorem quadPotential_def {n : ℕ} (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadPotential θ x = (θ / 2) * ‖x‖ ^ 2 := by rfl

/-- Quadratic (granular media) interaction kernel `W(z) = (1 / 2) ‖z‖²`. -/
def quadKernel {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖z‖ ^ 2

/-- Unfolding lemma for `quadKernel`. -/
theorem quadKernel_def {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    quadKernel z = (1 / 2 : ℝ) * ‖z‖ ^ 2 := by rfl

/-- Nonlocal interaction force `(∇W * μ)(x) = ∫ y, ∇W(x - y) dμ(y)`. -/
def interactionForce {n : ℕ} (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  ∫ y, gradient W (x - y) ∂μ

/-- Unfolding lemma for `interactionForce`. -/
theorem interactionForce_def {n : ℕ} (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    interactionForce W μ x = ∫ y, gradient W (x - y) ∂μ := by rfl

/-- Total McKean-Vlasov drift `b(x, μ) = -∇V(x) - (∇W * μ)(x)`. -/
def mckeanVlasovDrift {n : ℕ} (V W : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  -gradient V x - interactionForce W μ x

/-- Unfolding lemma for `mckeanVlasovDrift`. -/
theorem mckeanVlasovDrift_def {n : ℕ} (V W : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    mckeanVlasovDrift V W μ x = -gradient V x - interactionForce W μ x := by rfl

/-- Measure on `EuclideanSpace ℝ (Fin n)` with Lebesgue density `max (ρ x) 0`. -/
def densityMeasure {n : ℕ} (ρ : EuclideanSpace ℝ (Fin n) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  volume.withDensity (fun x => ENNReal.ofReal (ρ x))

/-- Unfolding lemma for `densityMeasure`. -/
theorem densityMeasure_def {n : ℕ} (ρ : EuclideanSpace ℝ (Fin n) → ℝ) :
    densityMeasure ρ = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) := by rfl

/-- Right-hand side of the McKean-Vlasov Fokker-Planck equation in conservative form:
`-∇ · (ρ b(·, ρ)) + (σ² / 2) Δρ`. -/
def fokkerPlanckRhs {n : ℕ} (V W : EuclideanSpace ℝ (Fin n) → ℝ) (σ : ℝ)
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -EuclideanSpace.divergence (fun y => ρ y • mckeanVlasovDrift V W (densityMeasure ρ) y) x +
    (σ ^ 2 / 2) * Δ ρ x

/-- Unfolding lemma for `fokkerPlanckRhs`. -/
theorem fokkerPlanckRhs_def {n : ℕ} (V W : EuclideanSpace ℝ (Fin n) → ℝ) (σ : ℝ)
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    fokkerPlanckRhs V W σ ρ x =
      -EuclideanSpace.divergence (fun y => ρ y • mckeanVlasovDrift V W (densityMeasure ρ) y) x +
        (σ ^ 2 / 2) * Δ ρ x := by rfl

/-- Right-hand side of the aggregation-diffusion equation:
`∇ · (ρ ∇V) + ∇ · (ρ (∇W * ρ)) + (σ² / 2) Δρ`. -/
def aggregationDiffusionRhs {n : ℕ} (V W : EuclideanSpace ℝ (Fin n) → ℝ) (σ : ℝ)
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  EuclideanSpace.divergence (fun y => ρ y • gradient V y) x +
    EuclideanSpace.divergence (fun y => ρ y • interactionForce W (densityMeasure ρ) y) x +
    (σ ^ 2 / 2) * Δ ρ x

/-- Unfolding lemma for `aggregationDiffusionRhs`. -/
theorem aggregationDiffusionRhs_def {n : ℕ} (V W : EuclideanSpace ℝ (Fin n) → ℝ) (σ : ℝ)
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    aggregationDiffusionRhs V W σ ρ x =
      EuclideanSpace.divergence (fun y => ρ y • gradient V y) x +
        EuclideanSpace.divergence (fun y => ρ y • interactionForce W (densityMeasure ρ) y) x +
        (σ ^ 2 / 2) * Δ ρ x := by rfl

/-- Effective mean-reversion rate `λ = θ + 1` for harmonic confinement with quadratic kernel. -/
def effectiveRate (θ : ℝ) : ℝ := θ + 1

/-- Unfolding lemma for `effectiveRate`. -/
theorem effectiveRate_def (θ : ℝ) : effectiveRate θ = θ + 1 := by rfl

/-- Mean position `m = ∫ y, y dμ` of a measure on `EuclideanSpace ℝ (Fin n)`. -/
def meanPosition {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    EuclideanSpace ℝ (Fin n) :=
  ∫ y, y ∂μ

/-- Unfolding lemma for `meanPosition`. -/
theorem meanPosition_def {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    meanPosition μ = ∫ y, y ∂μ := by rfl

/-- Stationary plane-wave test function `f(x) = sin(⟨w, x⟩ + b)`. -/
def planeWave {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sin (⟪w, x⟫_ℝ + b)

/-- Unfolding lemma for `planeWave`. -/
theorem planeWave_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    planeWave w b x = Real.sin (⟪w, x⟫_ℝ + b) := by rfl

/-- Space-time plane-wave test function `ψ(t, x) = sin(⟨w, x⟩ + κ t + b)`. -/
def spaceTimePlaneWave {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (κ b t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sin (⟪w, x⟫_ℝ + κ * t + b)

/-- Unfolding lemma for `spaceTimePlaneWave`. -/
theorem spaceTimePlaneWave_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (κ b t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    spaceTimePlaneWave w κ b t x = Real.sin (⟪w, x⟫_ℝ + κ * t + b) := by rfl

/-- Time-parameterized neural pushforward map `F(t, x₀, r) = x₀ + √t · Ftilde(t, x₀, r)`. -/
def timePushforward {n d : ℕ}
    (Ftilde : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (r : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin n) :=
  x₀ + Real.sqrt t • Ftilde t x₀ r

/-- Unfolding lemma for `timePushforward`. -/
theorem timePushforward_def {n d : ℕ}
    (Ftilde : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (r : EuclideanSpace ℝ (Fin d)) :
    timePushforward Ftilde t x₀ r = x₀ + Real.sqrt t • Ftilde t x₀ r := by rfl

/-- Time-parameterized pushforward law `ρ_t = (ρ₀ ⊗ π_base).map (F(t, ·, ·))` (§4.2). -/
def timePushforwardMeasure {n d : ℕ}
    (Ftilde : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin n))
    (t : ℝ) (ρ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (πBase : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (ρ₀.prod πBase).map (fun p => timePushforward Ftilde t p.1 p.2)

/-- Unfolding lemma for `timePushforwardMeasure`. -/
theorem timePushforwardMeasure_def {n d : ℕ}
    (Ftilde : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin n))
    (t : ℝ) (ρ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (πBase : Measure (EuclideanSpace ℝ (Fin d))) :
    timePushforwardMeasure Ftilde t ρ₀ πBase =
      (ρ₀.prod πBase).map (fun p => timePushforward Ftilde t p.1 p.2) := by rfl

/-- Symmetric two-point probability measure `(1 / 2) δ_a + (1 / 2) δ_{-a}` on `ℝ`. -/
def twoPointMeasure (a : ℝ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac (-a)

/-- Unfolding lemma for `twoPointMeasure`. -/
theorem twoPointMeasure_def (a : ℝ) :
    twoPointMeasure a =
      (1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac (-a) := by rfl

/-- Parameter configuration for a linear McKean-Vlasov benchmark with harmonic confinement
`V(x) = (θ / 2) ‖x‖²`, quadratic interaction `W(z) = (1 / 2) ‖z‖²`, and diffusivity `σ`. -/
@[ext]
structure BenchmarkConfig where
  /-- Harmonic confinement stiffness `θ`. -/
  θ : ℝ
  /-- Diffusion coefficient `σ`. -/
  σ : ℝ
  /-- Positivity of the effective mean-reversion rate `λ = θ + 1`. -/
  hlam : 0 < effectiveRate θ
  /-- Nondegeneracy of the diffusion coefficient. -/
  hσ : σ ≠ 0

/-- Stationary isotropic variance `Σ* = σ² / (2 λ)` of a benchmark configuration. -/
def BenchmarkConfig.stationaryVar (cfg : BenchmarkConfig) : ℝ :=
  cfg.σ ^ 2 / (2 * effectiveRate cfg.θ)

/-- Unfolding lemma for `BenchmarkConfig.stationaryVar`. -/
theorem BenchmarkConfig.stationaryVar_def (cfg : BenchmarkConfig) :
    cfg.stationaryVar = cfg.σ ^ 2 / (2 * effectiveRate cfg.θ) := by rfl

/-- The canonical benchmark configuration `θ = 1, σ = 1` studied across all four numerical
experiments in Section 5 of He and Cai (`arXiv:2603.16186`). -/
def paperBenchmark : BenchmarkConfig where
  θ := 1
  σ := 1
  hlam := by norm_num [effectiveRate_def]
  hσ := one_ne_zero

/-- Unfolding lemma for `paperBenchmark`. -/
theorem paperBenchmark_def :
    paperBenchmark =
      { θ := 1, σ := 1, hlam := by norm_num [effectiveRate_def], hσ := one_ne_zero } := by rfl

/-- Confinement stiffness of `paperBenchmark` is `1`. -/
@[simp]
theorem paperBenchmark_theta : paperBenchmark.θ = 1 := by rfl

/-- Diffusivity of `paperBenchmark` is `1`. -/
@[simp]
theorem paperBenchmark_sigma : paperBenchmark.σ = 1 := by rfl

end Papers.arxiv_2603_16186
