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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2603_16186.Basic
public import Papers.arxiv_2603_16186.MultivariateIBP
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Stationary McKean-Vlasov Weak Formulation, WANPM Objective, and Gaussian Equilibrium

Stationary weak formulation of the McKean-Vlasov / mean-field Fokker-Planck equation, strong-to-weak
equivalence via global multivariable integration by parts, plane-wave and quadratic-kernel weak
residuals, neural pushforward parametrization and empirical batch loss for the Weak Adversarial
Neural Pushforward Method (WANPM), and verification that the centered isotropic Gaussian
`N(0, (σ² / (2λ)) I)` solves both the strong PDE and the plane-wave weak formulation under standard
Lean axioms.

## Main declarations

* `statEnergyV`, `statEnergyW`, `statEnergyD`, `statWeakResidual`: stationary confinement,
  pairwise interaction, and diffusion weak-form terms and their combined residual.
* `stationary_weak_eq_zero_of_strong`, `stationary_weak_eq_zero_of_strong_witness`: every
  sufficiently regular strong stationary solution satisfies the stationary weak formulation for
  all `C²` integrable test functions, witnessed on the `n = 2` stationary Gaussian.
* `planeWave_statWeakResidual`, `quad_statEnergyV_add_statEnergyW`,
  `neg_quad_statEnergyV_add_statEnergyW`, `quad_planeWave_statWeakResidual`: closed-form
  plane-wave weak residuals and mean-field reduction of the quadratic interaction energy.
* `pushforwardMeasure`, `isProbabilityMeasure_pushforwardMeasure`,
  `meanPosition_pushforwardMeasure`, `batchMean`, `batchMean_eq_meanPosition_empiricalMeasure`,
  `quadBatchResidual`, `stationaryWanpmLoss`, `stationaryWanpmLoss_nonneg`,
  `stationaryWanpmLoss_eq_zero_iff`, `quadBatchResidual_eq_statWeakResidual_empiricalMeasure`,
  `stationaryWanpmLoss_eq_empiricalMeasure`,
  `stationaryWanpmLoss_le_of_forall_quadBatchResidual_eq_zero`, `stationaryWanpmLossGen`,
  `stationaryWanpmLossGen_nonneg`, `stationaryWanpmLossGen_eq_empiricalMeasure`,
  `stationaryWanpmLossGen_quad_eq_stationaryWanpmLoss`: neural pushforward law, batch mean
  reduction, and general/quadratic adversarial squared weak residual objectives.
* `stationaryVariance`, `stationaryGaussianMeasure`, `stationaryGaussianPDF`,
  `meanPosition_stationaryGaussianMeasure`, `covMatrix_stationaryGaussianMeasure`,
  `stationaryGaussianPDF_zero_flux`, `stationaryGaussianPDF_solves_strong_pde`,
  `stationaryGaussianMeasure_eq_densityMeasure`, `integral_stationaryGaussianPDF`,
  `stationaryGaussianPDF_solves_fokkerPlanckRhs`,
  `stationaryGaussianMeasure_solves_weak_planeWave`,
  `stationaryGaussianMeasure_unique_of_weak_planeWave`,
  `shiftedStationaryGaussian_solves_weak_planeWave`: exact stationary Gaussian equilibrium
  `N(0, (σ² / (2λ)) I)`, its uniqueness for `θ ≠ 0`, and its shift invariance for `θ = 0`.

## Source correspondence

* Section 3.1 (`eq:stationary`): `stationaryVariance`, `stationaryGaussianMeasure`,
  `stationaryGaussianPDF`, `meanPosition_stationaryGaussianMeasure`,
  `covMatrix_stationaryGaussianMeasure`, `stationaryGaussianPDF_zero_flux`,
  `stationaryGaussianPDF_solves_strong_pde`, `stationaryGaussianMeasure_eq_densityMeasure`,
  `integral_stationaryGaussianPDF`, `stationaryGaussianPDF_solves_fokkerPlanckRhs`,
  `stationaryGaussianMeasure_unique_of_weak_planeWave`,
  `shiftedStationaryGaussian_solves_weak_planeWave`.
* Section 3.2 (`eq:weakstat`, `eq:EV_stat`, `eq:EW_stat`, `eq:ED_stat`, `eq:residual_stat`):
  `statEnergyV`, `statEnergyW`, `statEnergyD`, `statWeakResidual`,
  `stationary_weak_eq_zero_of_strong`, `stationary_weak_eq_zero_of_strong_witness`,
  `planeWave_statWeakResidual`, `quad_statEnergyV_add_statEnergyW`,
  `neg_quad_statEnergyV_add_statEnergyW`, `quad_planeWave_statWeakResidual`.
* Section 3.3–3.5 (`eq:loss_stat`, `eq:batchmean`, `eq:minmax`): `pushforwardMeasure`,
  `isProbabilityMeasure_pushforwardMeasure`, `meanPosition_pushforwardMeasure`, `batchMean`,
  `batchMean_eq_meanPosition_empiricalMeasure`, `quadBatchResidual`, `stationaryWanpmLoss`,
  `stationaryWanpmLoss_nonneg`, `stationaryWanpmLoss_eq_zero_iff`,
  `quadBatchResidual_eq_statWeakResidual_empiricalMeasure`,
  `stationaryWanpmLoss_eq_empiricalMeasure`,
  `stationaryWanpmLoss_le_of_forall_quadBatchResidual_eq_zero`, `stationaryWanpmLossGen`,
  `stationaryWanpmLossGen_eq_empiricalMeasure`,
  `stationaryWanpmLossGen_quad_eq_stationaryWanpmLoss`.
* Section 4.5 (`sec:freqinit` discussion): `stationaryGaussianMeasure_solves_weak_planeWave`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal NNReal Laplacian Topology

namespace Papers.arxiv_2603_16186

/-! ### Stationary weak formulation (`eq:EV_stat`, `eq:EW_stat`, `eq:ED_stat`, `eq:weakstat`) -/

/-- Stationary confinement weak-form energy `E_V(f, μ) = ∫ ⟨∇f(x), ∇V(x)⟩ dμ(x)`. -/
def statEnergyV {n : ℕ} (V f : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∫ x, ⟪gradient f x, gradient V x⟫_ℝ ∂μ

/-- Unfolding lemma for `statEnergyV`. -/
theorem statEnergyV_def {n : ℕ} (V f : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    statEnergyV V f μ = ∫ x, ⟪gradient f x, gradient V x⟫_ℝ ∂μ := rfl

/-- Stationary confinement weak-form energy vanishes on the zero measure. -/
@[simp]
theorem statEnergyV_zero_measure {n : ℕ} (V f : EuclideanSpace ℝ (Fin n) → ℝ) :
    statEnergyV V f (0 : Measure (EuclideanSpace ℝ (Fin n))) = 0 := by
  simp [statEnergyV_def]

/-- Stationary pairwise interaction weak-form energy
`E_W(f, μ) = ∫ ∫ ⟨∇f(x), ∇W(x - y)⟩ dμ(y) dμ(x)`. -/
def statEnergyW {n : ℕ} (W f : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∫ x, ∫ y, ⟪gradient f x, gradient W (x - y)⟫_ℝ ∂μ ∂μ

/-- Unfolding lemma for `statEnergyW`. -/
theorem statEnergyW_def {n : ℕ} (W f : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    statEnergyW W f μ = ∫ x, ∫ y, ⟪gradient f x, gradient W (x - y)⟫_ℝ ∂μ ∂μ := rfl

/-- Stationary pairwise interaction weak-form energy vanishes on the zero measure. -/
@[simp]
theorem statEnergyW_zero_measure {n : ℕ} (W f : EuclideanSpace ℝ (Fin n) → ℝ) :
    statEnergyW W f (0 : Measure (EuclideanSpace ℝ (Fin n))) = 0 := by
  simp [statEnergyW_def]

/-- Expression of `statEnergyW` via the nonlocal interaction force `(∇W * μ)(x)` when
`y ↦ ∇W(x - y)` is `μ`-integrable for every `x`. -/
theorem statEnergyW_eq_integral_interactionForce {n : ℕ}
    {W f : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hW : ∀ x, Integrable (fun y => gradient W (x - y)) μ) :
    statEnergyW W f μ = ∫ x, ⟪gradient f x, interactionForce W μ x⟫_ℝ ∂μ := by
  rw [statEnergyW_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hcomm := (innerSL ℝ (gradient f x)).integral_comp_comm (hW x)
  simpa [interactionForce_def] using hcomm

/-- Stationary diffusion weak-form energy `E_D(f, μ) = (σ² / 2) ∫ Δf(x) dμ(x)`. -/
def statEnergyD {n : ℕ} (σ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (σ ^ 2 / 2) * ∫ x, Δ f x ∂μ

/-- Unfolding lemma for `statEnergyD`. -/
theorem statEnergyD_def {n : ℕ} (σ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    statEnergyD σ f μ = (σ ^ 2 / 2) * ∫ x, Δ f x ∂μ := rfl

/-- Stationary diffusion weak-form energy vanishes on the zero measure. -/
@[simp]
theorem statEnergyD_zero_measure {n : ℕ} (σ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    statEnergyD σ f (0 : Measure (EuclideanSpace ℝ (Fin n))) = 0 := by
  simp [statEnergyD_def]

/-- Stationary McKean-Vlasov weak residual `-E_V - E_W + E_D`. -/
def statWeakResidual {n : ℕ} (σ : ℝ) (V W f : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  -statEnergyV V f μ - statEnergyW W f μ + statEnergyD σ f μ

/-- Unfolding lemma for `statWeakResidual`. -/
theorem statWeakResidual_def {n : ℕ} (σ : ℝ) (V W f : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    statWeakResidual σ V W f μ = -statEnergyV V f μ - statEnergyW W f μ + statEnergyD σ f μ := rfl

/-- Stationary weak residual vanishes on the zero measure. -/
@[simp]
theorem statWeakResidual_zero_measure {n : ℕ} (σ : ℝ)
    (V W f : EuclideanSpace ℝ (Fin n) → ℝ) :
    statWeakResidual σ V W f (0 : Measure (EuclideanSpace ℝ (Fin n))) = 0 := by
  simp [statWeakResidual_def]

/-- Strong-to-weak implication for the stationary McKean-Vlasov Fokker-Planck equation via
global first-order and second-order integration by parts. -/
theorem stationary_weak_eq_zero_of_strong {n : ℕ}
    (V W : EuclideanSpace ℝ (Fin n) → ℝ) (σ : ℝ)
    (ρ f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ContDiff ℝ 2 f) (hρ : ContDiff ℝ 2 ρ)
    (hρ_nonneg : ∀ x, 0 ≤ ρ x)
    (hb : ∀ x, DifferentiableAt ℝ (mckeanVlasovDrift V W (densityMeasure ρ)) x)
    (hW_int : ∀ x, Integrable (fun y => gradient W (x - y)) (densityMeasure ρ))
    (hfJ' : ∀ i : Fin n, Integrable (fun x =>
      f x * ⟪fderiv ℝ (fun y => ρ y • mckeanVlasovDrift V W (densityMeasure ρ) y) x
        (EuclideanSpace.single i (1 : ℝ)), EuclideanSpace.single i (1 : ℝ)⟫_ℝ))
    (hf'J : ∀ i : Fin n, Integrable (fun x =>
      EuclideanSpace.coordPartialDeriv i f x *
        ⟪ρ x • mckeanVlasovDrift V W (densityMeasure ρ) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ))
    (hfJ : ∀ i : Fin n, Integrable (fun x =>
      f x * ⟪ρ x • mckeanVlasovDrift V W (densityMeasure ρ) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ))
    (hf'ρ' : ∀ i : Fin n, Integrable (fun x =>
      EuclideanSpace.coordPartialDeriv i f x * EuclideanSpace.coordPartialDeriv i ρ x))
    (hfρ' : ∀ i : Fin n, Integrable (fun x => f x * EuclideanSpace.coordPartialDeriv i ρ x))
    (hρf' : ∀ i : Fin n, Integrable (fun x => ρ x * EuclideanSpace.coordPartialDeriv i f x))
    (hfρ'' : ∀ i : Fin n, Integrable (fun x =>
      f x * EuclideanSpace.coordPartialDeriv i (EuclideanSpace.coordPartialDeriv i ρ) x))
    (hρf'' : ∀ i : Fin n, Integrable (fun x =>
      ρ x * EuclideanSpace.coordPartialDeriv i (EuclideanSpace.coordPartialDeriv i f) x))
    (hρfV : Integrable (fun x => ρ x * ⟪gradient f x, gradient V x⟫_ℝ))
    (h_pde : ∀ x, fokkerPlanckRhs V W σ ρ x = 0) :
    statWeakResidual σ V W f (densityMeasure ρ) = 0 := by
  let μ := densityMeasure ρ
  let J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y => ρ y • mckeanVlasovDrift V W μ y
  change statWeakResidual σ V W f μ = 0
  have hf_diff : ∀ x, DifferentiableAt ℝ f x := hf.differentiable (by norm_num)
  have hρ_diff : ∀ x, DifferentiableAt ℝ ρ x := hρ.differentiable (by norm_num)
  have hf_fderiv : ∀ x, DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hρ_fderiv : ∀ x, DifferentiableAt ℝ (fderiv ℝ ρ) x :=
    (hρ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hJ_diff : ∀ x, DifferentiableAt ℝ J x := fun x => (hρ_diff x).smul (hb x)
  have hcd_fun : ∀ (i : Fin n) (g : EuclideanSpace ℝ (Fin n) → ℝ),
      EuclideanSpace.coordPartialDeriv i g = fun y => fderiv ℝ g y (EuclideanSpace.single i 1) :=
    fun i g => funext (EuclideanSpace.coordPartialDeriv_def i g)
  have hibp1 : ∫ x, f x * EuclideanSpace.divergence J x =
      - ∫ x, ∑ i : Fin n,
        EuclideanSpace.coordPartialDeriv i f x * ⟪J x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
    simp_rw [EuclideanSpace.divergence_eq_sum_inner_fderiv,
      EuclideanSpace.coordPartialDeriv_def]
    exact integral_mul_sum_coordDeriv_eq_neg hf_diff hJ_diff hfJ'
      (by simpa only [EuclideanSpace.coordPartialDeriv_def] using hf'J) hfJ
  have hinner_J : ∀ x, (∑ i : Fin n,
      EuclideanSpace.coordPartialDeriv i f x * ⟪J x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ) =
      -(ρ x * ⟪gradient f x, gradient V x⟫_ℝ) -
        ρ x * ⟪gradient f x, interactionForce W μ x⟫_ℝ := by
    intro x
    have hsum : (∑ i : Fin n,
        EuclideanSpace.coordPartialDeriv i f x * ⟪J x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ) =
        ⟪gradient f x, J x⟫_ℝ := by
      rw [← sum_inner_basis_mul_eq_inner (gradient f x) (J x)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [EuclideanSpace.coordPartialDeriv_eq_inner_gradient,
        real_inner_comm (EuclideanSpace.single i (1 : ℝ))]
    rw [hsum]; dsimp only [J]
    rw [mckeanVlasovDrift_def, real_inner_smul_right, inner_sub_right, inner_neg_right]; ring
  have hibp2 : ∫ x, f x * Δ ρ x = ∫ x, ρ x * Δ f x := by
    have h1 : (fun x => f x * Δ ρ x) = fun x => f x * ∑ i : Fin n,
        EuclideanSpace.coordPartialDeriv i (EuclideanSpace.coordPartialDeriv i ρ) x := by
      ext x; rw [laplacian_eq_sum_secondPartialDeriv (hρ_fderiv x)]
    have h2 : (fun x => ρ x * Δ f x) = fun x => ρ x * ∑ i : Fin n,
        EuclideanSpace.coordPartialDeriv i (EuclideanSpace.coordPartialDeriv i f) x := by
      ext x; rw [laplacian_eq_sum_secondPartialDeriv (hf_fderiv x)]
    rw [h1, h2]
    simp_rw [hcd_fun]
    exact integral_mul_sum_secondCoordDeriv_eq hf hρ
      (by simpa only [EuclideanSpace.coordPartialDeriv_def] using hf'ρ')
      (by simpa only [EuclideanSpace.coordPartialDeriv_def] using hfρ')
      (by simpa only [EuclideanSpace.coordPartialDeriv_def] using hρf')
      (by simpa only [hcd_fun] using hfρ'')
      (by simpa only [hcd_fun] using hρf'')
  have hρ_meas : AEMeasurable ρ volume := hρ.continuous.aemeasurable
  have hEV : statEnergyV V f μ = ∫ x, ρ x * ⟪gradient f x, gradient V x⟫_ℝ := by
    rw [statEnergyV_def, integral_densityMeasure hρ_meas hρ_nonneg]; simp only [smul_eq_mul]
  have hEW : statEnergyW W f μ = ∫ x, ρ x * ⟪gradient f x, interactionForce W μ x⟫_ℝ := by
    have hW_μ : ∀ x, Integrable (fun y => gradient W (x - y)) μ := hW_int
    rw [statEnergyW_eq_integral_interactionForce hW_μ, integral_densityMeasure hρ_meas hρ_nonneg]
    simp only [smul_eq_mul]
  have hED : statEnergyD σ f μ = (σ ^ 2 / 2) * ∫ x, ρ x * Δ f x := by
    rw [statEnergyD_def, integral_densityMeasure hρ_meas hρ_nonneg]; simp only [smul_eq_mul]
  have hdiv_int : Integrable (fun x => f x * EuclideanSpace.divergence J x) := by
    simp_rw [EuclideanSpace.divergence_eq_sum_inner_fderiv, Finset.mul_sum]
    exact integrable_finsetSum Finset.univ fun i _ => hfJ' i
  have hlap_int : Integrable (fun x => f x * Δ ρ x) := by
    have h1 : (fun x => f x * Δ ρ x) = fun x => ∑ i : Fin n,
        f x * EuclideanSpace.coordPartialDeriv i (EuclideanSpace.coordPartialDeriv i ρ) x := by
      ext x; rw [laplacian_eq_sum_secondPartialDeriv (hρ_fderiv x), Finset.mul_sum]
    rw [h1]; exact integrable_finsetSum Finset.univ fun i _ => hfρ'' i
  have hρfW : Integrable (fun x => ρ x * ⟪gradient f x, interactionForce W μ x⟫_ℝ) := by
    refine ((integrable_finsetSum Finset.univ fun i _ => hf'J i).neg.sub hρfV).congr
      (Filter.Eventually.of_forall fun x => ?_)
    change -(∑ i : Fin n, EuclideanSpace.coordPartialDeriv i f x *
        ⟪J x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ) -
        ρ x * ⟪gradient f x, gradient V x⟫_ℝ =
      ρ x * ⟪gradient f x, interactionForce W μ x⟫_ℝ
    rw [hinner_J x]; ring
  have hzero : ∫ x, f x * fokkerPlanckRhs V W σ ρ x = 0 := by simp [h_pde]
  have hdiv_neg : Integrable (fun x => -(f x * EuclideanSpace.divergence J x)) := hdiv_int.neg
  have hlap_mul : Integrable (fun x => (σ ^ 2 / 2) * (f x * Δ ρ x)) := hlap_int.const_mul _
  have hint_neg : ∫ x, -(f x * EuclideanSpace.divergence J x) =
      - ∫ x, f x * EuclideanSpace.divergence J x := integral_neg _
  have hint_mul : ∫ x, (σ ^ 2 / 2) * (f x * Δ ρ x) = (σ ^ 2 / 2) * ∫ x, f x * Δ ρ x :=
    integral_const_mul _ _
  have hsplit : ∫ x, f x * fokkerPlanckRhs V W σ ρ x =
      -(∫ x, f x * EuclideanSpace.divergence J x) + (σ ^ 2 / 2) * ∫ x, f x * Δ ρ x := by
    have hfun : (fun x => f x * fokkerPlanckRhs V W σ ρ x) =
        fun x => -(f x * EuclideanSpace.divergence J x) + (σ ^ 2 / 2) * (f x * Δ ρ x) := by
      ext x; rw [fokkerPlanckRhs_def]; ring
    rw [hfun, integral_add hdiv_neg hlap_mul, hint_neg, hint_mul]
  rw [hibp1, hibp2] at hsplit
  simp_rw [hinner_J] at hsplit
  have hsub_int : ∫ x, -(ρ x * ⟪gradient f x, gradient V x⟫_ℝ) -
      ρ x * ⟪gradient f x, interactionForce W μ x⟫_ℝ =
      -(∫ x, ρ x * ⟪gradient f x, gradient V x⟫_ℝ) -
        ∫ x, ρ x * ⟪gradient f x, interactionForce W μ x⟫_ℝ := by
    have hneg_V : Integrable (fun x => -(ρ x * ⟪gradient f x, gradient V x⟫_ℝ)) := hρfV.neg
    have h1 : ∫ x, -(ρ x * ⟪gradient f x, gradient V x⟫_ℝ) =
        -(∫ x, ρ x * ⟪gradient f x, gradient V x⟫_ℝ) := integral_neg _
    rw [integral_sub hneg_V hρfW, h1]
  rw [hsub_int] at hsplit
  rw [statWeakResidual_def, hEV, hEW, hED]; linarith

/-! ### Plane-wave test functions and quadratic kernel weak residual -/

/-- Stationary confinement energy `E_V` evaluated on the plane-wave test function
`x ↦ sin(⟨w, x⟩ + b)`. -/
theorem statEnergyV_planeWave {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    statEnergyV V (planeWave w b) μ =
      ∫ x, Real.cos (⟪w, x⟫_ℝ + b) * ⟪w, gradient V x⟫_ℝ ∂μ := by
  rw [statEnergyV_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [gradient_planeWave, real_inner_smul_left]

/-- Stationary interaction energy `E_W` evaluated on the plane-wave test function
`x ↦ sin(⟨w, x⟩ + b)`. -/
theorem statEnergyW_planeWave {n : ℕ} (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    statEnergyW W (planeWave w b) μ =
      ∫ x, ∫ y, Real.cos (⟪w, x⟫_ℝ + b) * ⟪w, gradient W (x - y)⟫_ℝ ∂μ ∂μ := by
  rw [statEnergyW_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [gradient_planeWave, real_inner_smul_left]

/-- Stationary diffusion energy `E_D` evaluated on the plane-wave test function
`x ↦ sin(⟨w, x⟩ + b)`. -/
theorem statEnergyD_planeWave {n : ℕ} (σ : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    statEnergyD σ (planeWave w b) μ =
      -(σ ^ 2 * ‖w‖ ^ 2 / 2) * ∫ x, Real.sin (⟪w, x⟫_ℝ + b) ∂μ := by
  rw [statEnergyD_def]
  simp_rw [laplacian_planeWave]
  rw [integral_const_mul]
  ring

/-- Closed-form stationary weak residual for a plane-wave test function
`f(x) = sin(⟨w, x⟩ + b)`. -/
theorem planeWave_statWeakResidual {n : ℕ} (σ : ℝ)
    (V W : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    statWeakResidual σ V W (planeWave w b) μ =
      -(∫ x, Real.cos (⟪w, x⟫_ℝ + b) * ⟪w, gradient V x⟫_ℝ ∂μ) -
        (∫ x, ∫ y, Real.cos (⟪w, x⟫_ℝ + b) * ⟪w, gradient W (x - y)⟫_ℝ ∂μ ∂μ) -
        (σ ^ 2 * ‖w‖ ^ 2 / 2) * ∫ x, Real.sin (⟪w, x⟫_ℝ + b) ∂μ := by
  rw [statWeakResidual_def, statEnergyV_planeWave, statEnergyW_planeWave,
    statEnergyD_planeWave]
  ring

/-- Mean-field reduction of the combined confinement and quadratic interaction energies:
`E_V(f, μ) + E_W(f, μ) = ∫ ⟨∇f(x), λ x - m⟩ dμ(x)` where `λ = θ + 1` and `m = ∫ y dμ(y)`. -/
theorem quad_statEnergyV_add_statEnergyW {n : ℕ} (θ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ)
    (hV_int : Integrable (fun x => ⟪gradient f x, θ • x⟫_ℝ) μ)
    (hW_int : Integrable (fun x => ⟪gradient f x, x - meanPosition μ⟫_ℝ) μ) :
    statEnergyV (quadPotential θ) f μ + statEnergyW quadKernel f μ =
      ∫ x, ⟪gradient f x, effectiveRate θ • x - meanPosition μ⟫_ℝ ∂μ := by
  have hEV : statEnergyV (quadPotential θ) f μ = ∫ x, ⟪gradient f x, θ • x⟫_ℝ ∂μ := by
    rw [statEnergyV_def]
    simp_rw [gradient_quadPotential]
  have hEW : statEnergyW quadKernel f μ =
      ∫ x, ⟪gradient f x, x - meanPosition μ⟫_ℝ ∂μ := by
    have hW : ∀ x : EuclideanSpace ℝ (Fin n),
        Integrable (fun y => gradient quadKernel (x - y)) μ := by
      intro x
      simp_rw [gradient_quadKernel]
      exact (integrable_const x).sub hμ
    rw [statEnergyW_eq_integral_interactionForce hW]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [quadratic_interaction_integral μ hμ x]
  rw [hEV, hEW, ← integral_add hV_int hW_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← inner_add_right, effectiveRate_def]
  congr 1
  module

/-- Net weak drift identity for harmonic confinement and quadratic interaction:
`-(E_V(f, μ) + E_W(f, μ)) = ∫ ⟨∇f(x), -λ x + m⟩ dμ(x)`. -/
theorem neg_quad_statEnergyV_add_statEnergyW {n : ℕ} (θ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ)
    (hV_int : Integrable (fun x => ⟪gradient f x, θ • x⟫_ℝ) μ)
    (hW_int : Integrable (fun x => ⟪gradient f x, x - meanPosition μ⟫_ℝ) μ) :
    -(statEnergyV (quadPotential θ) f μ + statEnergyW quadKernel f μ) =
      ∫ x, ⟪gradient f x, -(effectiveRate θ) • x + meanPosition μ⟫_ℝ ∂μ := by
  rw [quad_statEnergyV_add_statEnergyW θ f μ hμ hV_int hW_int, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← inner_neg_right]
  congr 1
  module

/-- Exact plane-wave stationary weak residual for harmonic confinement `V(x) = (θ / 2) ‖x‖²`
and quadratic interaction kernel `W(z) = (1 / 2) ‖z‖²` (`eq:residual_stat`). -/
theorem quad_planeWave_statWeakResidual {n : ℕ} (σ θ : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) :
    statWeakResidual σ (quadPotential θ) quadKernel (planeWave w b) μ =
      ∫ x, (-(effectiveRate θ) * ⟪w, x⟫_ℝ + ⟪w, meanPosition μ⟫_ℝ) *
          Real.cos (⟪w, x⟫_ℝ + b) ∂μ -
        (σ ^ 2 * ‖w‖ ^ 2 / 2) * ∫ x, Real.sin (⟪w, x⟫_ℝ + b) ∂μ := by
  have hV_int : Integrable (fun x => ⟪gradient (planeWave w b) x, θ • x⟫_ℝ) μ := by
    have hdom : Integrable (fun x => |θ| * |⟪w, x⟫_ℝ|) μ :=
      ((innerSL ℝ w).integrable_comp hμ).abs.const_mul |θ|
    refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [gradient_planeWave, real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs,
      abs_mul, abs_mul]
    exact mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)
  have hW_int :
      Integrable (fun x => ⟪gradient (planeWave w b) x, x - meanPosition μ⟫_ℝ) μ := by
    have hdom : Integrable (fun x => |⟪w, x - meanPosition μ⟫_ℝ|) μ :=
      ((innerSL ℝ w).integrable_comp (hμ.sub (integrable_const _))).abs
    refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [gradient_planeWave, real_inner_smul_left, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  have hdrift := neg_quad_statEnergyV_add_statEnergyW θ (planeWave w b) μ hμ hV_int hW_int
  have hres : statWeakResidual σ (quadPotential θ) quadKernel (planeWave w b) μ =
      -(statEnergyV (quadPotential θ) (planeWave w b) μ +
        statEnergyW quadKernel (planeWave w b) μ) +
      statEnergyD σ (planeWave w b) μ := by
    rw [statWeakResidual_def]
    ring
  rw [hres, hdrift, statEnergyD_planeWave]
  have hint : ∫ x, ⟪gradient (planeWave w b) x, -(effectiveRate θ) • x + meanPosition μ⟫_ℝ ∂μ =
      ∫ x, (-(effectiveRate θ) * ⟪w, x⟫_ℝ + ⟪w, meanPosition μ⟫_ℝ) *
        Real.cos (⟪w, x⟫_ℝ + b) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [gradient_planeWave, real_inner_smul_left, inner_add_right, real_inner_smul_right]
    ring
  rw [hint]
  ring

/-! ### Neural pushforward parametrization, batch mean & stationary WANPM objective -/

/-- Pushforward distribution `ρ_ϑ = F_# π_base` induced by a neural map `F : ℝ^d → ℝ^n`. -/
def pushforwardMeasure {d n : ℕ}
    (πBase : Measure (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  πBase.map F

/-- Unfolding lemma for `pushforwardMeasure`. -/
theorem pushforwardMeasure_def {d n : ℕ}
    (πBase : Measure (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    pushforwardMeasure πBase F = πBase.map F := rfl

/-- Pushforward of the zero measure is the zero measure. -/
@[simp]
theorem pushforwardMeasure_zero_measure {d n : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    pushforwardMeasure (0 : Measure (EuclideanSpace ℝ (Fin d))) F = 0 := by
  simp [pushforwardMeasure_def]

/-- Pushing forward a probability base measure by an `AEMeasurable` map automatically yields a
normalized probability distribution. -/
theorem isProbabilityMeasure_pushforwardMeasure {d n : ℕ}
    (πBase : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure πBase]
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hF : AEMeasurable F πBase) :
    IsProbabilityMeasure (pushforwardMeasure πBase F) := by
  rw [pushforwardMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff hF).mpr inferInstance

/-- Mean position of a pushforward distribution expressed as a base-measure expectation. -/
theorem meanPosition_pushforwardMeasure {d n : ℕ}
    (πBase : Measure (EuclideanSpace ℝ (Fin d)))
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hF : AEStronglyMeasurable F πBase) :
    meanPosition (pushforwardMeasure πBase F) = ∫ r, F r ∂πBase := by
  rw [pushforwardMeasure_def, meanPosition_def]
  exact integral_map hF.aemeasurable aestronglyMeasurable_id

/-- Batch sample mean `m̂ = (1 / M) ∑_{m=1}^M x^{(m)}` (`eq:batchmean`). -/
def batchMean {n M : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (1 / (M : ℝ)) • ∑ m : Fin M, x m

/-- Unfolding lemma for `batchMean`. -/
theorem batchMean_def {n M : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin n)) :
    batchMean x = (1 / (M : ℝ)) • ∑ m : Fin M, x m := rfl

/-- The batch sample mean equals the mean position of the empirical particle measure. -/
theorem batchMean_eq_meanPosition_empiricalMeasure {n M : ℕ}
    (x : Fin M → EuclideanSpace ℝ (Fin n)) :
    batchMean x = meanPosition
      (TauCeti.Probability.empiricalFiniteMeasure x : Measure (EuclideanSpace ℝ (Fin n))) := by
  rw [batchMean_def, meanPosition_def, integral_empiricalMeasure]

/-- Single-test-function batch weak residual for the quadratic McKean-Vlasov problem using the
self-consistent batch sample mean `batchMean x`. -/
def quadBatchResidual {n M : ℕ} (σ θ : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (M : ℝ)) • ∑ m : Fin M,
    ((-(effectiveRate θ) * ⟪w, x m⟫_ℝ + ⟪w, batchMean x⟫_ℝ) *
        Real.cos (⟪w, x m⟫_ℝ + b) -
      (σ ^ 2 * ‖w‖ ^ 2 / 2) * Real.sin (⟪w, x m⟫_ℝ + b))

/-- Unfolding lemma for `quadBatchResidual`. -/
theorem quadBatchResidual_def {n M : ℕ} (σ θ : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin n)) :
    quadBatchResidual σ θ w b x =
      (1 / (M : ℝ)) • ∑ m : Fin M,
        ((-(effectiveRate θ) * ⟪w, x m⟫_ℝ + ⟪w, batchMean x⟫_ℝ) *
            Real.cos (⟪w, x m⟫_ℝ + b) -
          (σ ^ 2 * ‖w‖ ^ 2 / 2) * Real.sin (⟪w, x m⟫_ℝ + b)) := rfl

/-- The quadratic batch residual equals the exact stationary weak residual evaluated at the
empirical measure of the sample batch. -/
theorem quadBatchResidual_eq_statWeakResidual_empiricalMeasure {n M : ℕ} (σ θ : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin n)) :
    quadBatchResidual σ θ w b x =
      statWeakResidual σ (quadPotential θ) quadKernel (planeWave w b)
        (TauCeti.Probability.empiricalFiniteMeasure x : Measure (EuclideanSpace ℝ (Fin n))) := by
  cases M with
  | zero =>
    have hemp : (TauCeti.Probability.empiricalFiniteMeasure x :
        Measure (EuclideanSpace ℝ (Fin n))) = 0 := by
      rw [TauCeti.Probability.empiricalFiniteMeasure_of_isEmpty, FiniteMeasure.toMeasure_zero]
    rw [hemp, statWeakResidual_zero_measure]
    simp [quadBatchResidual_def]
  | succ m =>
    have hint : Integrable (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (TauCeti.Probability.empiricalFiniteMeasure x : Measure (EuclideanSpace ℝ (Fin n))) := by
      rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure, Fintype.card_fin,
        ← Finset.smul_sum]
      refine Integrable.smul_measure ?_ (by simp)
      refine integrable_finsetSum_measure.mpr fun j _ => ?_
      exact (integrable_const (x j)).congr (ae_eq_dirac id).symm
    rw [quad_planeWave_statWeakResidual σ θ w b
        (TauCeti.Probability.empiricalFiniteMeasure x : Measure (EuclideanSpace ℝ (Fin n))) hint,
      ← batchMean_eq_meanPosition_empiricalMeasure x]
    rw [integral_empiricalMeasure, integral_empiricalMeasure, quadBatchResidual_def]
    simp only [smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring

/-- Stationary WANPM adversarial squared weak residual loss `L[ϑ, η]` (`eq:loss_stat`) over `K`
plane-wave test functions and a batch of `M` pushed samples. -/
def stationaryWanpmLoss {n M K : ℕ} (σ θ : ℝ)
    (w : Fin K → EuclideanSpace ℝ (Fin n)) (b : Fin K → ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, (quadBatchResidual σ θ (w k) (b k) x) ^ 2

/-- Unfolding lemma for `stationaryWanpmLoss`. -/
theorem stationaryWanpmLoss_def {n M K : ℕ} (σ θ : ℝ)
    (w : Fin K → EuclideanSpace ℝ (Fin n)) (b : Fin K → ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin n)) :
    stationaryWanpmLoss σ θ w b x =
      (1 / (K : ℝ)) * ∑ k : Fin K, (quadBatchResidual σ θ (w k) (b k) x) ^ 2 := rfl

/-- The stationary WANPM loss is always nonnegative. -/
theorem stationaryWanpmLoss_nonneg {n M K : ℕ} (σ θ : ℝ)
    (w : Fin K → EuclideanSpace ℝ (Fin n)) (b : Fin K → ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin n)) :
    0 ≤ stationaryWanpmLoss σ θ w b x := by
  rw [stationaryWanpmLoss_def]
  positivity

/-- For `K ≥ 1`, the stationary WANPM loss vanishes if and only if the batch weak residual
vanishes for every plane-wave test function `k ∈ Fin K`. -/
theorem stationaryWanpmLoss_eq_zero_iff {n M K : ℕ} [NeZero K] (σ θ : ℝ)
    (w : Fin K → EuclideanSpace ℝ (Fin n)) (b : Fin K → ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin n)) :
    stationaryWanpmLoss σ θ w b x = 0 ↔
      ∀ k : Fin K, quadBatchResidual σ θ (w k) (b k) x = 0 := by
  have hK : (1 / (K : ℝ)) ≠ 0 := by
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
    positivity
  rw [stationaryWanpmLoss_def, mul_eq_zero, or_iff_right hK,
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)]
  simp

/-- Expression of the stationary WANPM loss as the mean squared plane-wave weak residual at
the empirical measure of the pushed batch. -/
theorem stationaryWanpmLoss_eq_empiricalMeasure {n M K : ℕ} (σ θ : ℝ)
    (w : Fin K → EuclideanSpace ℝ (Fin n)) (b : Fin K → ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin n)) :
    stationaryWanpmLoss σ θ w b x =
      (1 / (K : ℝ)) * ∑ k : Fin K,
        (statWeakResidual σ (quadPotential θ) quadKernel (planeWave (w k) (b k))
          (TauCeti.Probability.empiricalFiniteMeasure x :
            Measure (EuclideanSpace ℝ (Fin n)))) ^ 2 := by
  rw [stationaryWanpmLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [quadBatchResidual_eq_statWeakResidual_empiricalMeasure]

/-- Global minimax optimality of zero-residual configurations: any batch and test-function
parameters whose batch weak residuals vanish achieve the global minimum `0` of
`stationaryWanpmLoss` over all adversarial parameters `(w', b')` and sample batches `x'`. -/
theorem stationaryWanpmLoss_le_of_forall_quadBatchResidual_eq_zero {n M K : ℕ}
    (σ θ : ℝ) (w : Fin K → EuclideanSpace ℝ (Fin n)) (b : Fin K → ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin n))
    (hres : ∀ k : Fin K, quadBatchResidual σ θ (w k) (b k) x = 0)
    (w' : Fin K → EuclideanSpace ℝ (Fin n)) (b' : Fin K → ℝ)
    (x' : Fin M → EuclideanSpace ℝ (Fin n)) :
    stationaryWanpmLoss σ θ w b x ≤ stationaryWanpmLoss σ θ w' b' x' := by
  have hzero : stationaryWanpmLoss σ θ w b x = 0 := by
    rw [stationaryWanpmLoss_def]
    simp [hres]
  rw [hzero]
  exact stationaryWanpmLoss_nonneg σ θ w' b' x'

/-- General stationary WANPM adversarial squared weak residual loss `L[ϑ, η]` (`eq:loss_stat`)
for arbitrary confinement `V` and interaction kernel `W`, evaluated on pushed samples
`x m = F (r m)`. -/
def stationaryWanpmLossGen {d n M K : ℕ} (σ : ℝ) (V W : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : Fin K → EuclideanSpace ℝ (Fin n)) (b : Fin K → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (r : Fin M → EuclideanSpace ℝ (Fin d)) : ℝ :=
  let x := fun m => F (r m)
  (1 / (K : ℝ)) * ∑ k : Fin K, ((1 / (M : ℝ)) * ∑ m : Fin M,
    (-⟪gradient (planeWave (w k) (b k)) (x m), gradient V (x m)⟫_ℝ -
      ⟪gradient (planeWave (w k) (b k)) (x m), interactionForce W
        (TauCeti.Probability.empiricalFiniteMeasure x :
          Measure (EuclideanSpace ℝ (Fin n))) (x m)⟫_ℝ +
      (σ ^ 2 / 2) * Δ (planeWave (w k) (b k)) (x m))) ^ 2

/-- Unfolding lemma for `stationaryWanpmLossGen`. -/
theorem stationaryWanpmLossGen_def {d n M K : ℕ} (σ : ℝ) (V W : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : Fin K → EuclideanSpace ℝ (Fin n)) (b : Fin K → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (r : Fin M → EuclideanSpace ℝ (Fin d)) :
    stationaryWanpmLossGen σ V W w b F r =
      (1 / (K : ℝ)) * ∑ k : Fin K, ((1 / (M : ℝ)) * ∑ m : Fin M,
        (-⟪gradient (planeWave (w k) (b k)) (F (r m)), gradient V (F (r m))⟫_ℝ -
          ⟪gradient (planeWave (w k) (b k)) (F (r m)),
            interactionForce W
              (TauCeti.Probability.empiricalFiniteMeasure (fun m => F (r m)) :
                Measure (EuclideanSpace ℝ (Fin n))) (F (r m))⟫_ℝ +
          (σ ^ 2 / 2) * Δ (planeWave (w k) (b k)) (F (r m)))) ^ 2 := rfl

/-- The general stationary WANPM loss is always nonnegative. -/
theorem stationaryWanpmLossGen_nonneg {d n M K : ℕ} (σ : ℝ) (V W : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : Fin K → EuclideanSpace ℝ (Fin n)) (b : Fin K → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (r : Fin M → EuclideanSpace ℝ (Fin d)) :
    0 ≤ stationaryWanpmLossGen σ V W w b F r := by
  rw [stationaryWanpmLossGen_def]; positivity

private lemma integrable_empiricalMeasure {n M : ℕ} {E : Type*} [NormedAddCommGroup E]
    (x : Fin M → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → E) :
    Integrable f
      (TauCeti.Probability.empiricalFiniteMeasure x : Measure (EuclideanSpace ℝ (Fin n))) := by
  by_cases hM : M = 0
  · subst hM
    rw [TauCeti.Probability.empiricalFiniteMeasure_of_isEmpty, FiniteMeasure.toMeasure_zero]
    exact integrable_zero_measure
  · rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure, Fintype.card_fin, ← Finset.smul_sum]
    refine Integrable.smul_measure ?_ (by simp [hM])
    exact integrable_finsetSum_measure.mpr fun j _ =>
      (integrable_const (f (x j))).congr (ae_eq_dirac f).symm

/-- Expression of the general stationary WANPM loss as the mean squared plane-wave weak
residual at the empirical measure of the pushed batch `x m = F (r m)`. -/
theorem stationaryWanpmLossGen_eq_empiricalMeasure {d n M K : ℕ} (σ : ℝ)
    (V W : EuclideanSpace ℝ (Fin n) → ℝ) (w : Fin K → EuclideanSpace ℝ (Fin n)) (b : Fin K → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (r : Fin M → EuclideanSpace ℝ (Fin d)) :
    stationaryWanpmLossGen σ V W w b F r =
      (1 / (K : ℝ)) * ∑ k : Fin K,
        (statWeakResidual σ V W (planeWave (w k) (b k))
          (TauCeti.Probability.empiricalFiniteMeasure (fun m => F (r m)) :
            Measure (EuclideanSpace ℝ (Fin n)))) ^ 2 := by
  cases M with
  | zero =>
    have hemp : (TauCeti.Probability.empiricalFiniteMeasure (fun m : Fin 0 => F (r m)) :
        Measure (EuclideanSpace ℝ (Fin n))) = 0 := by
      rw [TauCeti.Probability.empiricalFiniteMeasure_of_isEmpty, FiniteMeasure.toMeasure_zero]
    simp only [stationaryWanpmLossGen_def, hemp, statWeakResidual_zero_measure, Nat.cast_zero,
      div_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero]
  | succ m =>
    have hW_int : ∀ z, Integrable (fun y => gradient W (z - y))
        (TauCeti.Probability.empiricalFiniteMeasure (fun j => F (r j)) :
          Measure (EuclideanSpace ℝ (Fin n))) :=
      fun z => integrable_empiricalMeasure _ _
    rw [stationaryWanpmLossGen_def]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [statWeakResidual_def, statEnergyV_def, statEnergyW_eq_integral_interactionForce hW_int,
      statEnergyD_def, integral_empiricalMeasure, integral_empiricalMeasure,
      integral_empiricalMeasure]
    simp only [smul_eq_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum]
    ring

/-- For harmonic confinement `V = quadPotential θ` and quadratic kernel `W = quadKernel`, the
general stationary WANPM loss on pushed samples `x m = F (r m)` reduces to
`stationaryWanpmLoss`. -/
theorem stationaryWanpmLossGen_quad_eq_stationaryWanpmLoss {d n M K : ℕ} (σ θ : ℝ)
    (w : Fin K → EuclideanSpace ℝ (Fin n)) (b : Fin K → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (r : Fin M → EuclideanSpace ℝ (Fin d)) :
    stationaryWanpmLossGen σ (quadPotential θ) quadKernel w b F r =
      stationaryWanpmLoss σ θ w b (fun m => F (r m)) := by
  rw [stationaryWanpmLossGen_eq_empiricalMeasure, stationaryWanpmLoss_eq_empiricalMeasure]

/-! ### Exact stationary Gaussian solution `N(0, (σ² / (2λ)) I)` (`sec:stationary`) -/

/-- Stationary isotropic variance `v = σ² / (2λ)` for effective mean-reversion rate
`λ = θ + 1 ≥ 0`. -/
def stationaryVariance (σ : ℝ) {θ : ℝ} (hlam : 0 ≤ effectiveRate θ) : ℝ≥0 :=
  ⟨σ ^ 2 / (2 * effectiveRate θ), by positivity⟩

/-- Unfolding lemma for `stationaryVariance`. -/
theorem stationaryVariance_def (σ : ℝ) {θ : ℝ} (hlam : 0 ≤ effectiveRate θ) :
    stationaryVariance σ hlam = ⟨σ ^ 2 / (2 * effectiveRate θ), by positivity⟩ := rfl

/-- Real value of `stationaryVariance`. -/
@[simp]
theorem coe_stationaryVariance (σ : ℝ) {θ : ℝ} (hlam : 0 ≤ effectiveRate θ) :
    (stationaryVariance σ hlam : ℝ) = σ ^ 2 / (2 * effectiveRate θ) := rfl

/-- Exact stationary Gaussian probability measure `N(0, (σ² / (2λ)) I)` on
`EuclideanSpace ℝ (Fin n)`. -/
def stationaryGaussianMeasure (n : ℕ) (σ : ℝ) {θ : ℝ} (hlam : 0 ≤ effectiveRate θ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian 0 ((stationaryVariance σ hlam : ℝ) • 1)

/-- Unfolding lemma for `stationaryGaussianMeasure`. -/
theorem stationaryGaussianMeasure_def (n : ℕ) (σ : ℝ) {θ : ℝ} (hlam : 0 ≤ effectiveRate θ) :
    stationaryGaussianMeasure n σ hlam =
      multivariateGaussian 0 ((stationaryVariance σ hlam : ℝ) • 1) := rfl

/-- Lebesgue probability density function `ρ*(x)` of the stationary Gaussian `N(0, (σ² / (2λ)) I)`
on `EuclideanSpace ℝ (Fin n)`. -/
def stationaryGaussianPDF (n : ℕ) (σ θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 * Real.pi * (σ ^ 2 / (2 * effectiveRate θ))) ^ (-(n : ℝ) / 2) *
    Real.exp (-effectiveRate θ * ‖x‖ ^ 2 / σ ^ 2)

/-- Unfolding lemma for `stationaryGaussianPDF`. -/
theorem stationaryGaussianPDF_def (n : ℕ) (σ θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    stationaryGaussianPDF n σ θ x =
      (2 * Real.pi * (σ ^ 2 / (2 * effectiveRate θ))) ^ (-(n : ℝ) / 2) *
        Real.exp (-effectiveRate θ * ‖x‖ ^ 2 / σ ^ 2) := rfl

/-- The stationary Gaussian density is nonnegative everywhere when `0 ≤ effectiveRate θ`. -/
theorem stationaryGaussianPDF_nonneg (n : ℕ) (σ : ℝ) {θ : ℝ}
    (hlam : 0 ≤ effectiveRate θ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ stationaryGaussianPDF n σ θ x := by
  rw [stationaryGaussianPDF_def]
  positivity

/-- The stationary Gaussian density is strictly positive everywhere when `σ ≠ 0` and
`0 < effectiveRate θ`. -/
theorem stationaryGaussianPDF_pos (n : ℕ) (σ : ℝ) {θ : ℝ}
    (hσ : σ ≠ 0) (hlam : 0 < effectiveRate θ) (x : EuclideanSpace ℝ (Fin n)) :
    0 < stationaryGaussianPDF n σ θ x := by
  rw [stationaryGaussianPDF_def]
  positivity

/-- The stationary Gaussian measure `N(0, (σ² / (2λ)) I)` has mean position `0`. -/
theorem meanPosition_stationaryGaussianMeasure (n : ℕ) (σ : ℝ) {θ : ℝ}
    (hlam : 0 ≤ effectiveRate θ) :
    meanPosition (stationaryGaussianMeasure n σ hlam) = 0 := by
  rw [stationaryGaussianMeasure_def, meanPosition_def, integral_id_multivariateGaussian]

/-- The stationary Gaussian measure `N(0, (σ² / (2λ)) I)` has covariance matrix
`(σ² / (2λ)) I`. -/
theorem covMatrix_stationaryGaussianMeasure (n : ℕ) (σ : ℝ) {θ : ℝ}
    (hlam : 0 ≤ effectiveRate θ) :
    TauCeti.covMatrix (stationaryGaussianMeasure n σ hlam) =
      (stationaryVariance σ hlam : ℝ) • 1 := by
  rw [stationaryGaussianMeasure_def]
  exact TauCeti.Probability.covMatrix_multivariateGaussian 0
    (Matrix.PosSemidef.one.smul (stationaryVariance σ hlam).coe_nonneg)

/-- Spatial gradient of the stationary Gaussian density `ρ*(x)`. -/
theorem gradient_stationaryGaussianPDF (n : ℕ) (σ θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (stationaryGaussianPDF n σ θ) x =
      ((-2 * effectiveRate θ / σ ^ 2) * stationaryGaussianPDF n σ θ x) • x := by
  let c : ℝ := (2 * Real.pi * (σ ^ 2 / (2 * effectiveRate θ))) ^ (-(n : ℝ) / 2)
  let a : ℝ := -2 * effectiveRate θ / σ ^ 2
  have hg : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) =>
      -effectiveRate θ * ‖y‖ ^ 2 / σ ^ 2) (a • x) x := by
    rw [show (fun y : EuclideanSpace ℝ (Fin n) => -effectiveRate θ * ‖y‖ ^ 2 / σ ^ 2) =
        fun y => a / 2 * ‖y‖ ^ 2 + 0 by ext y; simp only [a]; ring]
    exact TauCeti.hasGradientAt_mul_norm_sq_add a 0 x
  have hexp : HasGradientAt
      (Real.exp ∘ fun y : EuclideanSpace ℝ (Fin n) => -effectiveRate θ * ‖y‖ ^ 2 / σ ^ 2)
      (Real.exp (-effectiveRate θ * ‖x‖ ^ 2 / σ ^ 2) • (a • x)) x :=
    HasDerivAt.comp_hasGradientAt
      (g := fun y : EuclideanSpace ℝ (Fin n) => -effectiveRate θ * ‖y‖ ^ 2 / σ ^ 2)
      (Real.hasDerivAt_exp (-effectiveRate θ * ‖x‖ ^ 2 / σ ^ 2)) hg
  have hpdf : stationaryGaussianPDF n σ θ =
      c • (Real.exp ∘ fun y : EuclideanSpace ℝ (Fin n) => -effectiveRate θ * ‖y‖ ^ 2 / σ ^ 2) :=
    funext fun y => by simp [stationaryGaussianPDF_def, c, smul_eq_mul]
  rw [hpdf, TauCeti.gradient_const_smul, hexp.gradient]
  simp only [starRingEnd_apply, star_trivial, smul_smul]
  change (c * (Real.exp (-effectiveRate θ * ‖x‖ ^ 2 / σ ^ 2) * a)) • x =
    (a * stationaryGaussianPDF n σ θ x) • x
  rw [stationaryGaussianPDF_def]; congr 1; simp only [c, a]; ring

/-- Zero-flux balance for the stationary Gaussian density: the drift flux `ρ*(x) (-λ x)` and
diffusive flux `(σ² / 2) ∇ρ*(x)` cancel identically at every `x ∈ ℝⁿ`. -/
theorem stationaryGaussianPDF_zero_flux {n : ℕ} (σ θ : ℝ)
    (hσ : σ ≠ 0) (hlam : 0 < effectiveRate θ) (x : EuclideanSpace ℝ (Fin n)) :
    stationaryGaussianPDF n σ θ x • (-(effectiveRate θ) • x) -
      (σ ^ 2 / 2) • gradient (stationaryGaussianPDF n σ θ) x = 0 := by
  have hlam0 : effectiveRate θ ≠ 0 := hlam.ne'
  rw [gradient_stationaryGaussianPDF, smul_smul, smul_smul]
  rw [show stationaryGaussianPDF n σ θ x * -(effectiveRate θ) =
      (σ ^ 2 / 2) * ((-2 * effectiveRate θ / σ ^ 2) * stationaryGaussianPDF n σ θ x) by
    field_simp, sub_self]

/-- Pointwise strong stationary Fokker-Planck PDE solution: `ρ*` satisfies
`-∇ · (ρ*(x) (-λ x)) + (σ² / 2) Δρ*(x) = 0` at every `x ∈ ℝⁿ`. -/
theorem stationaryGaussianPDF_solves_strong_pde {n : ℕ} (σ θ : ℝ)
    (hσ : σ ≠ 0) (hlam : 0 < effectiveRate θ) (x : EuclideanSpace ℝ (Fin n)) :
    -EuclideanSpace.divergence
        (fun y => stationaryGaussianPDF n σ θ y • (-(effectiveRate θ) • y)) x +
      (σ ^ 2 / 2) * Δ (stationaryGaussianPDF n σ θ) x = 0 := by
  have hflux : (fun y : EuclideanSpace ℝ (Fin n) =>
      stationaryGaussianPDF n σ θ y • (-(effectiveRate θ) • y)) =
      fun y => (σ ^ 2 / 2) • gradient (stationaryGaussianPDF n σ θ) y :=
    funext fun y => sub_eq_zero.mp (stationaryGaussianPDF_zero_flux σ θ hσ hlam y)
  have hdiff_pdf : Differentiable ℝ (stationaryGaussianPDF n σ θ) := fun y => by
    have h1 : DifferentiableAt ℝ
        (fun z : EuclideanSpace ℝ (Fin n) => -effectiveRate θ * ‖z‖ ^ 2 / σ ^ 2) y := by
      rw [show (fun z : EuclideanSpace ℝ (Fin n) => -effectiveRate θ * ‖z‖ ^ 2 / σ ^ 2) =
          fun z => (-2 * effectiveRate θ / σ ^ 2) / 2 * ‖z‖ ^ 2 + 0 by ext z; ring]
      exact (TauCeti.hasGradientAt_mul_norm_sq_add
        (-2 * effectiveRate θ / σ ^ 2) 0 y).differentiableAt
    exact (h1.exp).const_mul _
  have hdiff_grad : DifferentiableAt ℝ (gradient (stationaryGaussianPDF n σ θ)) x := by
    rw [show gradient (stationaryGaussianPDF n σ θ) = fun y : EuclideanSpace ℝ (Fin n) =>
        ((-2 * effectiveRate θ / σ ^ 2) * stationaryGaussianPDF n σ θ y) • y from
      funext (gradient_stationaryGaussianPDF n σ θ)]
    exact ((hdiff_pdf x).const_mul _).smul differentiableAt_id
  rw [hflux, EuclideanSpace.divergence_const_smul, divergence_gradient_eq_laplacian hdiff_grad]
  ring

/-- Identification of the stationary Gaussian measure `N(0, (σ² / (2λ)) I)` with the Lebesgue
density measure induced by `stationaryGaussianPDF` in the nondegenerate regime `σ ≠ 0`,
`λ > 0`. -/
theorem stationaryGaussianMeasure_eq_densityMeasure {n : ℕ} (σ θ : ℝ)
    (hσ : σ ≠ 0) (hlam : 0 < effectiveRate θ) :
    stationaryGaussianMeasure n σ hlam.le = densityMeasure (stationaryGaussianPDF n σ θ) := by
  let v := stationaryVariance σ hlam.le
  have hv : 0 < (v : ℝ) := by
    rw [coe_stationaryVariance]
    positivity
  let S : Matrix (Fin n) (Fin n) ℝ := (v : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hS : S.PosDef := Matrix.PosDef.one.smul hv
  rw [stationaryGaussianMeasure_def,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0, densityMeasure_def]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def, stationaryGaussianPDF_def]
  dsimp only
  have hdet : S.det = (v : ℝ) ^ n := by
    simp [S]
  have hdet_rpow : S.det ^ (-(1 : ℝ) / 2) = (v : ℝ) ^ (-(n : ℝ) / 2) := by
    rw [hdet, ← Real.rpow_natCast, ← Real.rpow_mul hv.le]
    congr 1
    ring
  have hpref : (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) =
      (2 * Real.pi * (σ ^ 2 / (2 * effectiveRate θ))) ^ (-(n : ℝ) / 2) := by
    rw [Fintype.card_fin, hdet_rpow, ← Real.mul_rpow (by positivity) hv.le,
      coe_stationaryVariance]
  have hS_inv : S⁻¹ = (v : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    simp [S, smul_smul, inv_mul_cancel₀ hv.ne']
  have hS_lin : S⁻¹.toEuclideanLin (x - 0) = (v : ℝ)⁻¹ • x := by
    rw [sub_zero, hS_inv, map_smul, Matrix.toLpLin_one, LinearMap.smul_apply,
      LinearMap.id_apply]
  have hexp : -⟪x - 0, S⁻¹.toEuclideanLin (x - 0)⟫_ℝ / 2 =
      -effectiveRate θ * ‖x‖ ^ 2 / σ ^ 2 := by
    rw [hS_lin, sub_zero, real_inner_smul_right, real_inner_self_eq_norm_sq,
      coe_stationaryVariance]
    field_simp
  rw [hpref, hexp]

/-- The stationary Gaussian PDF integrates to `1` over `ℝⁿ` when `σ ≠ 0` and `λ > 0`. -/
theorem integral_stationaryGaussianPDF {n : ℕ} (σ θ : ℝ)
    (hσ : σ ≠ 0) (hlam : 0 < effectiveRate θ) :
    ∫ x, stationaryGaussianPDF n σ θ x = 1 := by
  have hmeas : AEMeasurable (stationaryGaussianPDF n σ θ) volume := by
    have hcont : Continuous (fun x => stationaryGaussianPDF n σ θ x) := by
      simp_rw [stationaryGaussianPDF_def]
      fun_prop
    exact hcont.aemeasurable
  have hnonneg : ∀ x, 0 ≤ stationaryGaussianPDF n σ θ x :=
    stationaryGaussianPDF_nonneg n σ hlam.le
  calc ∫ x, stationaryGaussianPDF n σ θ x
      = ∫ x, (1 : ℝ) ∂(densityMeasure (stationaryGaussianPDF n σ θ)) := by
        rw [integral_densityMeasure hmeas hnonneg]
        simp
    _ = ∫ x, (1 : ℝ) ∂(stationaryGaussianMeasure n σ hlam.le) := by
        rw [stationaryGaussianMeasure_eq_densityMeasure σ θ hσ hlam]
    _ = 1 := by
        simp [stationaryGaussianMeasure_def]

/-- `stationaryGaussianPDF` solves the nonlinear McKean-Vlasov Fokker-Planck equation
`fokkerPlanckRhs (quadPotential θ) quadKernel σ ρ x = 0` pointwise everywhere. -/
theorem stationaryGaussianPDF_solves_fokkerPlanckRhs {n : ℕ} (σ θ : ℝ)
    (hσ : σ ≠ 0) (hlam : 0 < effectiveRate θ) (x : EuclideanSpace ℝ (Fin n)) :
    fokkerPlanckRhs (quadPotential θ) quadKernel σ (stationaryGaussianPDF n σ θ) x = 0 := by
  rw [fokkerPlanckRhs_def, ← stationaryGaussianMeasure_eq_densityMeasure σ θ hσ hlam]
  have hdrift : ∀ y, mckeanVlasovDrift (quadPotential θ) quadKernel
      (stationaryGaussianMeasure n σ hlam.le) y = -(effectiveRate θ) • y := by
    intro y
    have hmean : meanPosition (stationaryGaussianMeasure n σ hlam.le) = 0 :=
      meanPosition_stationaryGaussianMeasure n σ hlam.le
    rw [stationaryGaussianMeasure_def] at hmean ⊢
    have hlin := linear_mckeanVlasov_drift θ
      (multivariateGaussian 0 ((stationaryVariance σ hlam.le : ℝ) • 1))
      IsGaussian.integrable_id y
    rw [hlin, hmean, add_zero]
  simp_rw [hdrift]
  exact stationaryGaussianPDF_solves_strong_pde σ θ hσ hlam x

/-- Exact stationary Gaussian weak solution: for all dimensions `n : ℕ`, diffusion coefficients
`σ : ℝ`, confinement parameters `θ : ℝ` with `0 < effectiveRate θ`, and all plane-wave test
parameters `(w, b)`, `N(0, (σ² / (2λ)) I)` has zero stationary weak residual. -/
theorem stationaryGaussianMeasure_solves_weak_planeWave (n : ℕ) (σ : ℝ) {θ : ℝ}
    (hlam : 0 < effectiveRate θ) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    statWeakResidual σ (quadPotential θ) quadKernel (planeWave w b)
      (stationaryGaussianMeasure n σ hlam.le) = 0 := by
  let v := stationaryVariance σ hlam.le
  have hmean : meanPosition (stationaryGaussianMeasure n σ hlam.le) = 0 :=
    meanPosition_stationaryGaussianMeasure n σ hlam.le
  rw [stationaryGaussianMeasure_def] at hmean ⊢
  rw [quad_planeWave_statWeakResidual σ θ w b
    (multivariateGaussian 0 ((v : ℝ) • 1)) IsGaussian.integrable_id,
    hmean, inner_zero_right]
  have hcos_int : (∫ x, (-(effectiveRate θ) * ⟪w, x⟫_ℝ + 0) * Real.cos (⟪w, x⟫_ℝ + b)
      ∂(multivariateGaussian 0 ((v : ℝ) • 1))) =
      -(effectiveRate θ) * ∫ x, ⟪w, x⟫_ℝ * Real.cos (⟪w, x⟫_ℝ + b)
        ∂(multivariateGaussian 0 ((v : ℝ) • 1)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    ring
  rw [hcos_int, integral_inner_mul_cos_inner_add_multivariateGaussian 0 w w b v,
    integral_sin_inner_add_multivariateGaussian 0 w b v]
  simp only [inner_zero_right, real_inner_self_eq_norm_sq, zero_mul, zero_sub, zero_add,
    coe_stationaryVariance, v]
  have hlam0 : effectiveRate θ ≠ 0 := hlam.ne'
  field_simp
  ring

private lemma complex_eq_const_of_continuous_hasDerivAt_zero {f : ℝ → ℂ}
    (hcont : Continuous f) (hderiv : ∀ x : ℝ, x ≠ 0 → HasDerivAt f 0 x) (s : ℝ) : f s = f 0 := by
  have hreal : ∀ (g : ℝ → ℝ), Continuous g → (∀ x : ℝ, x ≠ 0 → HasDerivAt g 0 x) →
      g s = g 0 := fun g hg hgd => by
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · obtain ⟨_, _, h⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hs hg.continuousOn
        fun x hx => hgd x hx.2.ne
      rcases div_eq_zero_iff.mp h.symm with h0 | h0
      · linarith
      · exact absurd h0 (sub_ne_zero.mpr hs.ne')
    · rfl
    · obtain ⟨_, _, h⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hs hg.continuousOn
        fun x hx => hgd x hx.1.ne'
      rcases div_eq_zero_iff.mp h.symm with h0 | h0
      · linarith
      · exact absurd h0 (sub_ne_zero.mpr hs.ne')
  exact Complex.ext
    (hreal _ (Complex.reCLM.continuous.comp hcont) fun x hx => by
      simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hderiv x hx))
    (hreal _ (Complex.imCLM.continuous.comp hcont) fun x hx => by
      simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hderiv x hx))

private lemma hasDerivAt_charFun_ray {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (w : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    HasDerivAt (fun t : ℝ => charFun μ (t • w))
      (Complex.I * ∫ x, (⟪w, x⟫_ℝ : ℂ) *
        Complex.exp ((⟪x, s • w⟫_ℝ : ℂ) * Complex.I) ∂μ) s := by
  let F : ℝ → EuclideanSpace ℝ (Fin n) → ℂ :=
    fun t x => Complex.exp ((⟪x, t • w⟫_ℝ : ℂ) * Complex.I)
  let F' : ℝ → EuclideanSpace ℝ (Fin n) → ℂ :=
    fun t x => Complex.I * (⟪w, x⟫_ℝ : ℂ) * Complex.exp ((⟪x, t • w⟫_ℝ : ℂ) * Complex.I)
  have hF_int : Integrable (F s) μ := (integrable_const (1 : ℝ)).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun x => by dsimp [F]; rw [Complex.norm_exp_ofReal_mul_I])
  have h_bound : ∀ᵐ x ∂μ, ∀ t ∈ (Set.univ : Set ℝ), ‖F' t x‖ ≤ |⟪w, x⟫_ℝ| :=
    Filter.Eventually.of_forall fun x t _ => by
      dsimp only [F']; rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h_diff : ∀ᵐ x ∂μ, ∀ t ∈ (Set.univ : Set ℝ), HasDerivAt (fun u => F u x) (F' t x) t := by
    refine Filter.Eventually.of_forall fun x t _ => ?_
    have hlin : (fun u : ℝ => (⟪x, u • w⟫_ℝ : ℂ) * Complex.I) =
        fun u : ℝ => (u : ℂ) * ((⟪w, x⟫_ℝ : ℂ) * Complex.I) := by
      ext u; rw [real_inner_smul_right, real_inner_comm x w]; push_cast; ring
    have harg : HasDerivAt (fun u : ℝ => (⟪x, u • w⟫_ℝ : ℂ) * Complex.I)
        ((⟪w, x⟫_ℝ : ℂ) * Complex.I) t := by
      rw [hlin]; simpa using (hasDerivAt_id t).ofReal_comp.mul_const ((⟪w, x⟫_ℝ : ℂ) * Complex.I)
    simpa [F, F', mul_assoc, mul_left_comm, mul_comm] using harg.cexp
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun t => by fun_prop) hF_int (by fun_prop)
    h_bound ((innerSL ℝ w).integrable_comp hμ).abs h_diff).2
  have hmul : ∫ x, F' s x ∂μ =
      Complex.I * ∫ x, (⟪w, x⟫_ℝ : ℂ) * Complex.exp ((⟪x, s • w⟫_ℝ : ℂ) * Complex.I) ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp [F']; ring)
  rw [show (fun t : ℝ => charFun μ (t • w)) = fun t => ∫ x, F t x ∂μ from
    funext fun t => charFun_apply (μ := μ) (t • w), ← hmul]
  exact hderiv

private lemma complex_weak_residual_eq_zero {n : ℕ} (σ θ : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    (hweak : ∀ w b, statWeakResidual σ (quadPotential θ) quadKernel (planeWave w b) μ = 0)
    (u : EuclideanSpace ℝ (Fin n)) :
    ∫ x, ((-(effectiveRate θ) * ⟪u, x⟫_ℝ + ⟪u, meanPosition μ⟫_ℝ : ℝ) : ℂ) *
        Complex.exp ((⟪x, u⟫_ℝ : ℂ) * Complex.I) ∂μ +
      ((σ ^ 2 * ‖u‖ ^ 2 / 2 : ℝ) : ℂ) * Complex.I * charFun μ u = 0 := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => -(effectiveRate θ) * ⟪u, x⟫_ℝ + ⟪u, meanPosition μ⟫_ℝ
  have hg_int : Integrable g μ :=
    (((innerSL ℝ u).integrable_comp hμ).const_mul (-(effectiveRate θ))).add (integrable_const _)
  have htrig : ∀ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (φ : ℝ → ℝ), Integrable ψ μ → Continuous φ →
      (∀ t, |φ t| ≤ 1) → Integrable (fun x => ψ x * φ ⟪u, x⟫_ℝ) μ := fun ψ φ hψ hφc hφb =>
    hψ.norm.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hφb _))
  have hsplitC : ∀ (ψ : EuclideanSpace ℝ (Fin n) → ℝ),
      Integrable (fun x => ψ x * Real.cos ⟪u, x⟫_ℝ) μ →
      Integrable (fun x => ψ x * Real.sin ⟪u, x⟫_ℝ) μ →
      ∫ x, (ψ x : ℂ) * Complex.exp ((⟪x, u⟫_ℝ : ℂ) * Complex.I) ∂μ =
        ((∫ x, ψ x * Real.cos ⟪u, x⟫_ℝ ∂μ : ℝ) : ℂ) +
          Complex.I * ((∫ x, ψ x * Real.sin ⟪u, x⟫_ℝ ∂μ : ℝ) : ℂ) := fun ψ hc hs => by
    have hexp : (fun x => (ψ x : ℂ) * Complex.exp ((⟪x, u⟫_ℝ : ℂ) * Complex.I)) =
        fun x => Complex.ofRealCLM (ψ x * Real.cos ⟪u, x⟫_ℝ) +
          Complex.I * Complex.ofRealCLM (ψ x * Real.sin ⟪u, x⟫_ℝ) := by
      ext x; rw [real_inner_comm x u, Complex.exp_ofReal_mul_I]
      simp only [Complex.ofRealCLM_apply]; push_cast; ring
    rw [hexp, integral_add (Complex.ofRealCLM.integrable_comp hc)
        ((Complex.ofRealCLM.integrable_comp hs).const_mul Complex.I),
      integral_const_mul, Complex.ofRealCLM.integral_comp_comm hc,
      Complex.ofRealCLM.integral_comp_comm hs]; rfl
  have h0 : ∫ x, g x * Real.cos ⟪u, x⟫_ℝ ∂μ -
      (σ ^ 2 * ‖u‖ ^ 2 / 2) * ∫ x, Real.sin ⟪u, x⟫_ℝ ∂μ = 0 := by
    simpa [g, add_zero, quad_planeWave_statWeakResidual σ θ u 0 μ hμ] using hweak u 0
  have hpi : ∫ x, g x * Real.sin ⟪u, x⟫_ℝ ∂μ +
      (σ ^ 2 * ‖u‖ ^ 2 / 2) * ∫ x, Real.cos ⟪u, x⟫_ℝ ∂μ = 0 := by
    have hraw := hweak u (Real.pi / 2)
    rw [quad_planeWave_statWeakResidual σ θ u (Real.pi / 2) μ hμ] at hraw
    simp_rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, mul_neg, integral_neg] at hraw
    linarith
  have hLHS1 := hsplitC g (htrig g Real.cos hg_int Real.continuous_cos Real.abs_cos_le_one)
    (htrig g Real.sin hg_int Real.continuous_sin Real.abs_sin_le_one)
  have hLHS2 : charFun μ u = ((∫ x, Real.cos ⟪u, x⟫_ℝ ∂μ : ℝ) : ℂ) +
      Complex.I * ((∫ x, Real.sin ⟪u, x⟫_ℝ ∂μ : ℝ) : ℂ) := by
    have h1c := htrig (fun _ => 1) Real.cos (integrable_const 1)
      Real.continuous_cos Real.abs_cos_le_one
    have h1s := htrig (fun _ => 1) Real.sin (integrable_const 1)
      Real.continuous_sin Real.abs_sin_le_one
    simpa only [charFun_apply, Complex.ofReal_one, one_mul] using
      hsplitC (fun _ => 1) (by simpa using h1c) (by simpa using h1s)
  rw [show (fun x => ((-(effectiveRate θ) * ⟪u, x⟫_ℝ + ⟪u, meanPosition μ⟫_ℝ : ℝ) : ℂ) *
      Complex.exp ((⟪x, u⟫_ℝ : ℂ) * Complex.I)) =
      fun x => (g x : ℂ) * Complex.exp ((⟪x, u⟫_ℝ : ℂ) * Complex.I) from rfl, hLHS1, hLHS2]
  rw [show (((∫ x, g x * Real.cos ⟪u, x⟫_ℝ ∂μ : ℝ) : ℂ) +
      Complex.I * ((∫ x, g x * Real.sin ⟪u, x⟫_ℝ ∂μ : ℝ) : ℂ)) +
      ((σ ^ 2 * ‖u‖ ^ 2 / 2 : ℝ) : ℂ) * Complex.I *
        (((∫ x, Real.cos ⟪u, x⟫_ℝ ∂μ : ℝ) : ℂ) +
          Complex.I * ((∫ x, Real.sin ⟪u, x⟫_ℝ ∂μ : ℝ) : ℂ)) =
      ((∫ x, g x * Real.cos ⟪u, x⟫_ℝ ∂μ -
          (σ ^ 2 * ‖u‖ ^ 2 / 2) * ∫ x, Real.sin ⟪u, x⟫_ℝ ∂μ : ℝ) : ℂ) +
        Complex.I * ((∫ x, g x * Real.sin ⟪u, x⟫_ℝ ∂μ +
          (σ ^ 2 * ‖u‖ ^ 2 / 2) * ∫ x, Real.cos ⟪u, x⟫_ℝ ∂μ : ℝ) : ℂ) by
    push_cast; linear_combination (σ ^ 2 * ‖u‖ ^ 2 / 2 : ℂ) *
      ((∫ x, Real.sin ⟪u, x⟫_ℝ ∂μ : ℝ) : ℂ) * Complex.I_sq, h0, hpi]
  simp

/-- Uniqueness of the stationary Gaussian measure `N(0, (σ² / (2λ)) I)` among finite-first-moment
probability measures solving the quadratic-kernel plane-wave weak formulation when `θ ≠ 0` (§3.1).
-/
theorem stationaryGaussianMeasure_unique_of_weak_planeWave (n : ℕ) (σ : ℝ) {θ : ℝ}
    (hlam : 0 < effectiveRate θ) (hθ : θ ≠ 0)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    (hweak : ∀ w b, statWeakResidual σ (quadPotential θ) quadKernel (planeWave w b) μ = 0) :
    meanPosition μ = 0 ∧ μ = stationaryGaussianMeasure n σ hlam.le := by
  have hlam0 : (effectiveRate θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hchar_eq : ∀ w : EuclideanSpace ℝ (Fin n), ⟪w, meanPosition μ⟫_ℝ = 0 ∧
      charFun μ w = Complex.exp (-((σ ^ 2 * ‖w‖ ^ 2 / (4 * effectiveRate θ) : ℝ) : ℂ)) := by
    intro w
    let φ : ℝ → ℂ := fun s => charFun μ (s • w)
    let a : ℂ := Complex.I * (⟪w, meanPosition μ⟫_ℝ : ℂ) / (effectiveRate θ : ℂ)
    let b₀ : ℂ := ((σ ^ 2 * ‖w‖ ^ 2 / (4 * effectiveRate θ) : ℝ) : ℂ)
    let E : ℝ → ℂ := fun s => -(a * (s : ℂ) - b₀ * ((s : ℂ) * (s : ℂ)))
    let ψ : ℝ → ℂ := fun s => φ s * Complex.exp (E s)
    have hφ_deriv := hasDerivAt_charFun_ray μ hμ w
    have hφ_cont : Continuous φ :=
      continuous_iff_continuousAt.mpr fun s => (hφ_deriv s).continuousAt
    have hE_deriv : ∀ s : ℝ, HasDerivAt E (-(a - 2 * b₀ * (s : ℂ))) s := fun s => by
      have hs1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s := (hasDerivAt_id s).ofReal_comp
      refine ((hs1.const_mul a).sub ((hs1.mul hs1).const_mul b₀)).neg.congr_deriv ?_; ring
    have hode : ∀ s : ℝ, -(effectiveRate θ : ℂ) * (s : ℂ) *
        (Complex.I * ∫ x, (⟪w, x⟫_ℝ : ℂ) *
          Complex.exp ((⟪x, s • w⟫_ℝ : ℂ) * Complex.I) ∂μ) +
        (Complex.I * (s : ℂ) * (⟪w, meanPosition μ⟫_ℝ : ℂ) -
          ((σ ^ 2 * ‖w‖ ^ 2 / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2) * φ s = 0 := by
      intro s
      have hres := complex_weak_residual_eq_zero σ θ μ hμ hweak (s • w)
      have hint1 : Integrable
          (fun x => (⟪w, x⟫_ℝ : ℂ) * Complex.exp ((⟪x, s • w⟫_ℝ : ℂ) * Complex.I)) μ :=
        (((innerSL ℝ w).integrable_comp hμ).abs).mono' (by fun_prop)
          (Filter.Eventually.of_forall fun x => by simp [Complex.norm_exp_ofReal_mul_I])
      have hint2 : Integrable (fun x => Complex.exp ((⟪x, s • w⟫_ℝ : ℂ) * Complex.I)) μ :=
        (integrable_const (1 : ℝ)).mono' (by fun_prop)
          (Filter.Eventually.of_forall fun x => by rw [Complex.norm_exp_ofReal_mul_I])
      have hint_split :
          ∫ x, ((-(effectiveRate θ) * ⟪s • w, x⟫_ℝ + ⟪s • w, meanPosition μ⟫_ℝ : ℝ) : ℂ) *
            Complex.exp ((⟪x, s • w⟫_ℝ : ℂ) * Complex.I) ∂μ =
          -(effectiveRate θ : ℂ) * (s : ℂ) *
              ∫ x, (⟪w, x⟫_ℝ : ℂ) * Complex.exp ((⟪x, s • w⟫_ℝ : ℂ) * Complex.I) ∂μ +
            (s : ℂ) * (⟪w, meanPosition μ⟫_ℝ : ℂ) * φ s := by
        have hfun : (fun x => ((-(effectiveRate θ) * ⟪s • w, x⟫_ℝ +
            ⟪s • w, meanPosition μ⟫_ℝ : ℝ) : ℂ) *
            Complex.exp ((⟪x, s • w⟫_ℝ : ℂ) * Complex.I)) =
            fun x => (-(effectiveRate θ : ℂ) * (s : ℂ)) *
              ((⟪w, x⟫_ℝ : ℂ) * Complex.exp ((⟪x, s • w⟫_ℝ : ℂ) * Complex.I)) +
              ((s : ℂ) * (⟪w, meanPosition μ⟫_ℝ : ℂ)) *
                Complex.exp ((⟪x, s • w⟫_ℝ : ℂ) * Complex.I) := by
          ext x; rw [real_inner_smul_left, real_inner_smul_left]; push_cast; ring
        rw [hfun, integral_add (hint1.const_mul _) (hint2.const_mul _),
          integral_const_mul, integral_const_mul, ← charFun_apply]
      have hnorm : ((σ ^ 2 * ‖s • w‖ ^ 2 / 2 : ℝ) : ℂ) =
          ((σ ^ 2 * ‖w‖ ^ 2 / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; push_cast; ring
      rw [hint_split, hnorm] at hres
      have hI := congrArg (Complex.I * ·) hres; simp only [mul_zero] at hI
      linear_combination hI - ((σ ^ 2 * ‖w‖ ^ 2 / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 * φ s * Complex.I_sq
    have hψ_deriv : ∀ s : ℝ, s ≠ 0 → HasDerivAt ψ 0 s := fun s hs => by
      have ha_def : (effectiveRate θ : ℂ) * a = Complex.I * (⟪w, meanPosition μ⟫_ℝ : ℂ) := by
        simp only [a]; field_simp
      have hb_def : (effectiveRate θ : ℂ) * (2 * b₀) = ((σ ^ 2 * ‖w‖ ^ 2 / 2 : ℝ) : ℂ) := by
        simp only [b₀]; push_cast; field_simp; ring
      have hstep : -(effectiveRate θ : ℂ) * (s : ℂ) *
          ((Complex.I * ∫ x, (⟪w, x⟫_ℝ : ℂ) *
              Complex.exp ((⟪x, s • w⟫_ℝ : ℂ) * Complex.I) ∂μ) +
            φ s * -(a - 2 * b₀ * (s : ℂ))) = 0 := by
        linear_combination hode s + (s : ℂ) * φ s * ha_def - (s : ℂ) ^ 2 * φ s * hb_def
      have hzero := (mul_eq_zero.mp hstep).resolve_left
        (mul_ne_zero (neg_ne_zero.mpr hlam0) (Complex.ofReal_ne_zero.mpr hs))
      have hcoeff : (Complex.I * ∫ x, (⟪w, x⟫_ℝ : ℂ) *
            Complex.exp ((⟪x, s • w⟫_ℝ : ℂ) * Complex.I) ∂μ) * Complex.exp (E s) +
          φ s * (Complex.exp (E s) * -(a - 2 * b₀ * (s : ℂ))) = 0 := by
        linear_combination Complex.exp (E s) * hzero
      have hmul := (hφ_deriv s).mul (hE_deriv s).cexp
      change HasDerivAt ψ _ s at hmul; rwa [hcoeff] at hmul
    have hψ_const : ∀ s : ℝ, ψ s = 1 := fun s => by
      have hψ_cont : Continuous ψ := hφ_cont.mul (Complex.continuous_exp.comp (by fun_prop))
      have h0 := complex_eq_const_of_continuous_hasDerivAt_zero hψ_cont hψ_deriv s
      have hψ0 : ψ 0 = 1 := by simp [ψ, φ, E]
      rwa [hψ0] at h0
    have hφ_eq : ∀ s : ℝ, φ s = Complex.exp (a * (s : ℂ) - b₀ * ((s : ℂ) * (s : ℂ))) := fun s => by
      have hs := congrArg (· * Complex.exp (a * (s : ℂ) - b₀ * ((s : ℂ) * (s : ℂ)))) (hψ_const s)
      dsimp only [ψ, E] at hs
      rwa [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one, one_mul] at hs
    have hRHS_deriv0 :
        HasDerivAt (fun s : ℝ => Complex.exp (a * (s : ℂ) - b₀ * ((s : ℂ) * (s : ℂ)))) a 0 := by
      have hs1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) 0 := (hasDerivAt_id 0).ofReal_comp
      simpa using ((hs1.const_mul a).sub ((hs1.mul hs1).const_mul b₀)).cexp
    have hLHS_deriv0 : HasDerivAt φ (Complex.I * (⟪w, meanPosition μ⟫_ℝ : ℂ)) 0 := by
      have hd := hφ_deriv 0; change HasDerivAt φ _ 0 at hd
      rwa [show ∫ x, (⟪w, x⟫_ℝ : ℂ) *
          Complex.exp ((⟪x, (0 : ℝ) • w⟫_ℝ : ℂ) * Complex.I) ∂μ = (⟪w, meanPosition μ⟫_ℝ : ℂ) by
        simp only [zero_smul, inner_zero_right, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
          mul_one]
        rw [show (⟪w, meanPosition μ⟫_ℝ : ℝ) = ∫ x, ⟪w, x⟫_ℝ ∂μ from Eq.symm
          (by simpa [meanPosition_def] using (innerSL ℝ w).integral_comp_id_comm hμ)]
        exact Complex.ofRealCLM.integral_comp_comm ((innerSL ℝ w).integrable_comp hμ)] at hd
    have hderiv0_eq : Complex.I * (⟪w, meanPosition μ⟫_ℝ : ℂ) = a :=
      (funext hφ_eq ▸ hLHS_deriv0).unique hRHS_deriv0
    have hwm0 : ⟪w, meanPosition μ⟫_ℝ = 0 := by
      have hlam1 : (effectiveRate θ : ℂ) - 1 ≠ 0 := by
        rw [effectiveRate_def]; push_cast; simpa using Complex.ofReal_ne_zero.mpr hθ
      have ha_def : (effectiveRate θ : ℂ) * a = Complex.I * (⟪w, meanPosition μ⟫_ℝ : ℂ) := by
        simp only [a]; field_simp
      have hsub : Complex.I * ((effectiveRate θ : ℂ) - 1) * (⟪w, meanPosition μ⟫_ℝ : ℂ) = 0 := by
        linear_combination congrArg ((effectiveRate θ : ℂ) * ·) hderiv0_eq + ha_def
      exact Complex.ofReal_eq_zero.mp
        ((mul_eq_zero.mp hsub).resolve_left (mul_ne_zero Complex.I_ne_zero hlam1))
    exact ⟨hwm0, by simpa [φ, a, b₀, hwm0] using hφ_eq 1⟩
  refine ⟨inner_self_eq_zero.mp (hchar_eq (meanPosition μ)).1, ?_⟩
  rw [stationaryGaussianMeasure_def]; refine Measure.ext_of_charFun (funext fun w => ?_)
  rw [(hchar_eq w).2, ProbabilityTheory.charFun_multivariateGaussian
      (Matrix.PosSemidef.one.smul (stationaryVariance σ hlam.le).coe_nonneg)]
  rw [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, show w.ofLp ⬝ᵥ
      ((stationaryVariance σ hlam.le : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec w.ofLp =
      (stationaryVariance σ hlam.le : ℝ) * ‖w‖ ^ 2 by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial],
    coe_stationaryVariance]
  congr 1; push_cast; ring

/-- Sharpness witness for `θ = 0` (`λ = 1`): every shifted isotropic Gaussian
`N(m, (σ² / 2) I)` solves the stationary plane-wave weak formulation when `θ = 0`, so `θ ≠ 0`
is necessary for uniqueness in `stationaryGaussianMeasure_unique_of_weak_planeWave`. -/
theorem shiftedStationaryGaussian_solves_weak_planeWave (n : ℕ) (σ : ℝ)
    (m w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    statWeakResidual σ (quadPotential 0) quadKernel (planeWave w b)
      (multivariateGaussian m
        ((stationaryVariance σ (by norm_num [effectiveRate_def] : 0 ≤ effectiveRate 0) : ℝ) • 1)) =
      0 := by
  let hlam0 : 0 ≤ effectiveRate 0 := by norm_num [effectiveRate_def]
  let v := stationaryVariance σ hlam0
  let μ := multivariateGaussian m ((v : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
  have hmean : meanPosition μ = m := by rw [meanPosition_def, integral_id_multivariateGaussian]
  rw [quad_planeWave_statWeakResidual σ 0 w b μ IsGaussian.integrable_id, hmean]
  have hlin_int : Integrable (fun x => ⟪w, x⟫_ℝ * Real.cos (⟪w, x⟫_ℝ + b)) μ :=
    (((innerSL ℝ w).integrable_comp IsGaussian.integrable_id).abs).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _)
          (Real.abs_cos_le_one _))
  have hconst_int : Integrable (fun x => Real.cos (⟪w, x⟫_ℝ + b)) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun x => by simpa using Real.abs_cos_le_one _)
  rw [show (∫ x, (-(effectiveRate 0) * ⟪w, x⟫_ℝ + ⟪w, m⟫_ℝ) * Real.cos (⟪w, x⟫_ℝ + b) ∂μ) =
      -(effectiveRate 0) * ∫ x, ⟪w, x⟫_ℝ * Real.cos (⟪w, x⟫_ℝ + b) ∂μ +
        ⟪w, m⟫_ℝ * ∫ x, Real.cos (⟪w, x⟫_ℝ + b) ∂μ by
    rw [show (fun x => (-(effectiveRate 0) * ⟪w, x⟫_ℝ + ⟪w, m⟫_ℝ) * Real.cos (⟪w, x⟫_ℝ + b)) =
        fun x => -(effectiveRate 0) * (⟪w, x⟫_ℝ * Real.cos (⟪w, x⟫_ℝ + b)) +
          ⟪w, m⟫_ℝ * Real.cos (⟪w, x⟫_ℝ + b) by ext x; ring,
      integral_add (hlin_int.const_mul _) (hconst_int.const_mul _), integral_const_mul,
      integral_const_mul]]
  dsimp only [μ]
  rw [integral_inner_mul_cos_inner_add_multivariateGaussian m w w b v,
    integral_cos_inner_add_multivariateGaussian m w b v,
    integral_sin_inner_add_multivariateGaussian m w b v]
  simp only [effectiveRate_def, zero_add, real_inner_self_eq_norm_sq, coe_stationaryVariance, v]
  ring

/-- Non-vacuity witness for `stationary_weak_eq_zero_of_strong`: instantiates all hypotheses on
`n = 2`, `V = quadPotential 1`, `W = quadKernel`, `σ = 1`, `ρ = stationaryGaussianPDF 2 1 1`, and
`f = planeWave w b`. -/
theorem stationary_weak_eq_zero_of_strong_witness (w : EuclideanSpace ℝ (Fin 2)) (b : ℝ) :
    statWeakResidual (1 : ℝ) (quadPotential 1) quadKernel (planeWave w b)
      (densityMeasure (stationaryGaussianPDF 2 1 1)) = 0 := by
  let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := stationaryGaussianPDF 2 1 1
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := planeWave w b
  have hlam : 0 < effectiveRate 1 := by norm_num [effectiveRate_def]
  have hρ_nonneg : ∀ x, 0 ≤ ρ x := stationaryGaussianPDF_nonneg 2 1 hlam.le
  have hμ_eq : stationaryGaussianMeasure 2 1 hlam.le = densityMeasure ρ :=
    stationaryGaussianMeasure_eq_densityMeasure 1 1 one_ne_zero hlam
  have : IsProbabilityMeasure (densityMeasure ρ) := by
    rw [← hμ_eq, stationaryGaussianMeasure_def]; infer_instance
  have hf_cont : ContDiff ℝ 2 f := by
    rw [show f = Real.sin ∘ fun x => ⟪w, x⟫_ℝ + b from funext fun x => planeWave_def w b x]
    exact (Real.contDiff_sin.comp ((innerSL ℝ w).contDiff.add contDiff_const)).of_le le_top
  have hρ_cont : ContDiff ℝ 2 ρ := by
    rw [show ρ = fun x => (2 * Real.pi * ((1 : ℝ) ^ 2 / (2 * effectiveRate 1))) ^ (-(2 : ℝ) / 2) *
        Real.exp ((-effectiveRate 1 / (1 : ℝ) ^ 2) * ⟪x, x⟫_ℝ) from
      funext fun x => by simp [ρ, stationaryGaussianPDF_def]]
    exact contDiff_const.mul
      (contDiff_const.mul ((contDiff_id.inner ℝ contDiff_id).of_le le_top)).exp
  have hρ_meas : AEMeasurable ρ volume := hρ_cont.continuous.aemeasurable
  have hdom_fn : ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      Integrable φ (densityMeasure ρ) → Integrable (fun x => ρ x * φ x) := fun φ hφ => by
    simpa only [smul_eq_mul] using (integrable_densityMeasure_iff hρ_meas hρ_nonneg φ).mp hφ
  have hdom0 : Integrable ρ := by
    simpa only [mul_one] using hdom_fn (fun _ => 1) (integrable_const 1)
  have hdom1 := hdom_fn (fun x => ‖x‖) (by
    rw [← hμ_eq, stationaryGaussianMeasure_def]; exact IsGaussian.integrable_id.norm)
  have hdom2 := hdom_fn (fun x => ‖x‖ ^ 2) (by
    rw [← hμ_eq, stationaryGaussianMeasure_def]; exact IsGaussian.memLp_two_id.norm.integrable_sq)
  have hint : ∀ {g : EuclideanSpace ℝ (Fin 2) → ℝ} (C0 C1 C2 : ℝ), AEStronglyMeasurable g volume →
      (∀ x, |g x| ≤ C0 * ρ x + C1 * (ρ x * ‖x‖) + C2 * (ρ x * ‖x‖ ^ 2)) → Integrable g :=
    fun C0 C1 C2 hg hle => (((hdom0.const_mul C0).add (hdom1.const_mul C1)).add
      (hdom2.const_mul C2)).mono' hg (Filter.Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs, Pi.add_apply] using hle x)
  have hid_μ : Integrable id (densityMeasure ρ) := by
    rw [← hμ_eq, stationaryGaussianMeasure_def]; exact IsGaussian.integrable_id
  have hdrift : ∀ y, mckeanVlasovDrift (quadPotential 1) quadKernel (densityMeasure ρ) y =
      (-2 : ℝ) • y := fun y => by
    have hmean : meanPosition (densityMeasure ρ) = 0 := by
      rw [← hμ_eq]; exact meanPosition_stationaryGaussianMeasure 2 1 hlam.le
    rw [linear_mckeanVlasov_drift 1 (densityMeasure ρ) hid_μ y, hmean, add_zero, effectiveRate_def]
    norm_num
  have hgradρ : ∀ x, gradient ρ x = (-4 * ρ x) • x := fun x => by
    have h := gradient_stationaryGaussianPDF 2 1 1 x
    norm_num [effectiveRate_def] at h; rw [h]; module
  have hinner_r : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
      ⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = x i := fun i x => by
    rw [EuclideanSpace.inner_single_right]; simp only [one_mul, starRingEnd_apply, star_trivial]
  have hinner_l : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
      ⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ = x i := fun i x => by rw [real_inner_comm, hinner_r]
  have hpρ : ∀ i x, EuclideanSpace.coordPartialDeriv i ρ x = -4 * ρ x * x i := fun i x => by
    rw [EuclideanSpace.coordPartialDeriv_eq_inner_gradient, hgradρ, real_inner_smul_left,
      hinner_r]
  have hpf : ∀ i x,
      EuclideanSpace.coordPartialDeriv i f x = Real.cos (⟪w, x⟫_ℝ + b) * w i := fun i x => by
    rw [EuclideanSpace.coordPartialDeriv_eq_inner_gradient, gradient_planeWave,
      real_inner_smul_left, hinner_r]
  have hJ_eq : ∀ y, ρ y • mckeanVlasovDrift (quadPotential 1) quadKernel (densityMeasure ρ) y =
      (-2 * ρ y) • y := fun y => by rw [hdrift y, smul_smul, mul_comm]
  have hρ_cont_c : Continuous ρ := hρ_cont.continuous
  have hf_cont_c : Continuous f := hf_cont.continuous
  have hp2ρ : ∀ i x,
      EuclideanSpace.coordPartialDeriv i (EuclideanSpace.coordPartialDeriv i ρ) x =
        16 * ρ x * x i ^ 2 - 4 * ρ x := by
    intro i x
    have hfeq : EuclideanSpace.coordPartialDeriv i ρ =
        fun y => (-4 * ρ y) * (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) y :=
      funext fun y => by rw [hpρ, innerSL_apply_apply, hinner_l]
    have h1 : EuclideanSpace.coordPartialDeriv i (fun y => -4 * ρ y) x =
        -4 * EuclideanSpace.coordPartialDeriv i ρ x :=
      EuclideanSpace.coordPartialDeriv_const_smul i (-4) ρ x
    rw [hfeq, EuclideanSpace.coordPartialDeriv_mul
        (((hρ_cont.differentiable (by norm_num)) x).const_mul (-4))
        (innerSL ℝ _).differentiableAt,
      h1, hpρ i x, EuclideanSpace.coordPartialDeriv_def, ContinuousLinearMap.fderiv,
      innerSL_apply_apply, innerSL_apply_apply, hinner_l, hinner_l, PiLp.single_apply,
      ite_eq_left_iff.mpr (fun h => absurd rfl h)]; ring
  have hp2f : ∀ i x,
      EuclideanSpace.coordPartialDeriv i (EuclideanSpace.coordPartialDeriv i f) x =
        -(w i ^ 2) * Real.sin (⟪w, x⟫_ℝ + b) := fun i x => by
    have hfeq : EuclideanSpace.coordPartialDeriv i f =
        fun y => w i • Real.cos (⟪w, y⟫_ℝ + b) :=
      funext fun y => by rw [hpf, mul_comm]; rfl
    have hcos_grad : gradient (fun y => Real.cos (⟪w, y⟫_ℝ + b)) x =
        (-Real.sin (⟪w, x⟫_ℝ + b)) • w :=
      (HasDerivAt.comp_hasGradientAt (Real.hasDerivAt_cos _) (hasGradientAt_iff_hasFDerivAt.mpr
        (((innerSL ℝ w).hasFDerivAt.add_const b).congr_fderiv (by ext v; simp)))).gradient
    rw [hfeq, EuclideanSpace.coordPartialDeriv_const_smul,
      EuclideanSpace.coordPartialDeriv_eq_inner_gradient, hcos_grad,
      real_inner_smul_left, hinner_r]; ring
  have hcoord : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)), |x i| ≤ ‖x‖ :=
    fun i x => PiLp.norm_apply_le x i
  have hbd_c : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
      |Real.cos (⟪w, x⟫_ℝ + b) * w i| ≤ ‖w‖ := fun i x => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hcoord i w)
  have hbd_lin : ∀ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (M C : ℝ), 0 ≤ M → 0 ≤ C →
      (∀ x, |φ x| ≤ M) → ∀ i x,
      |φ x * (-(C * ρ x) * x i)| ≤ 0 * ρ x + (C * M) * (ρ x * ‖x‖) + 0 * (ρ x * ‖x‖ ^ 2) :=
    fun φ M C hM hC hφ i x => by
      have hρx := hρ_nonneg x
      have hx := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcoord i x) hρx) hC
      rw [show |φ x * (-(C * ρ x) * x i)| = |φ x| * (C * (ρ x * |x i|)) by
        rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_of_nonneg hC, abs_of_nonneg hρx]; ring]
      linarith [mul_le_mul (hφ x) hx (by positivity) hM]
  have hbd_f : ∀ x, |f x| ≤ 1 := fun x => by
    rw [show f x = Real.sin (⟪w, x⟫_ℝ + b) from planeWave_def w b x]
    exact Real.abs_sin_le_one _
  have hbd_q : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → ∀ i x,
      |f x * (A * ρ x * x i ^ 2 - B * ρ x)| ≤ B * ρ x + 0 * (ρ x * ‖x‖) + A * (ρ x * ‖x‖ ^ 2) :=
    fun A B hA hB i x => by
      have hsq : x i ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [← sq_abs (x i)]; nlinarith [hcoord i x, abs_nonneg (x i), norm_nonneg x]
      rw [abs_mul, show f x = Real.sin (⟪w, x⟫_ℝ + b) from planeWave_def w b x]
      refine (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans ?_
      have habs : |A * ρ x * x i ^ 2 - B * ρ x| ≤ A * ρ x * x i ^ 2 + B * ρ x :=
        (abs_sub _ _).trans_eq (by
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg hA (hρ_nonneg x)) (sq_nonneg _)),
            abs_of_nonneg (mul_nonneg hB (hρ_nonneg x))])
      linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (hρ_nonneg x)) hA]
  refine stationary_weak_eq_zero_of_strong (quadPotential 1) quadKernel 1 ρ f hf_cont hρ_cont
    hρ_nonneg
    (fun x => by
      rw [show mckeanVlasovDrift (quadPotential 1) quadKernel (densityMeasure ρ) =
        fun y => (-2 : ℝ) • y from funext hdrift]
      exact differentiableAt_id.const_smul (-2 : ℝ))
    (fun x => by
      rw [show (fun y => gradient quadKernel (x - y)) = fun y => x - y from
        funext fun y => gradient_quadKernel (x - y)]
      exact (integrable_const x).sub hid_μ)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (fun x => stationaryGaussianPDF_solves_fokkerPlanckRhs 1 1 one_ne_zero hlam x)
  · intro i
    have hdiff_ρ := hρ_cont.differentiable (by norm_num)
    have hfd_val : ∀ x, ⟪fderiv ℝ (fun y => ρ y • mckeanVlasovDrift (quadPotential 1) quadKernel
        (densityMeasure ρ) y) x (EuclideanSpace.single i (1 : ℝ)),
        EuclideanSpace.single i (1 : ℝ)⟫_ℝ = 8 * ρ x * x i ^ 2 - 2 * ρ x := fun x => by
      rw [show (fun y => ρ y • mckeanVlasovDrift (quadPotential 1) quadKernel
          (densityMeasure ρ) y) = (fun y => -2 * ρ y) • id from funext hJ_eq]
      have hfd2ρ : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) => -2 * ρ y) x
          (EuclideanSpace.single i (1 : ℝ)) = -2 * EuclideanSpace.coordPartialDeriv i ρ x := by
        change fderiv ℝ ((-2 : ℝ) • ρ) x (EuclideanSpace.single i (1 : ℝ)) = _
        rw [fderiv_const_smul (hdiff_ρ x), smul_apply, smul_eq_mul,
          EuclideanSpace.coordPartialDeriv_def]
      rw [fderiv_smul ((hdiff_ρ x).const_mul (-2)) differentiableAt_id, add_apply,
        ContinuousLinearMap.smulRight_apply, smul_apply, fderiv_id, ContinuousLinearMap.id_apply,
        id_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left, hfd2ρ, hpρ i x, hinner_r,
        hinner_r, PiLp.single_apply, ite_eq_left_iff.mpr (fun h => absurd rfl h)]; ring
    simp_rw [hfd_val]; exact hint 2 0 8 (by fun_prop) (hbd_q 8 2 (by norm_num) (by norm_num) i)
  · intro i
    rw [show (fun x => EuclideanSpace.coordPartialDeriv i f x * ⟪ρ x • mckeanVlasovDrift
        (quadPotential 1) quadKernel (densityMeasure ρ) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ) =
        fun x => (Real.cos (⟪w, x⟫_ℝ + b) * w i) * (-(2 * ρ x) * x i) from
        funext fun x => by rw [hJ_eq x, hpf, real_inner_smul_left, hinner_r]; ring]
    exact hint 0 (2 * ‖w‖) 0 (by fun_prop)
      (hbd_lin _ ‖w‖ 2 (norm_nonneg w) (by norm_num) (hbd_c i) i)
  · intro i
    rw [show (fun x => f x * ⟪ρ x • mckeanVlasovDrift (quadPotential 1) quadKernel
        (densityMeasure ρ) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ) =
        fun x => f x * (-(2 * ρ x) * x i) from
        funext fun x => by rw [hJ_eq x, real_inner_smul_left, hinner_r]; ring]
    simpa only [mul_one] using hint 0 (2 * 1) 0 (by fun_prop)
      (hbd_lin f 1 2 zero_le_one (by norm_num) hbd_f i)
  · intro i
    rw [show (fun x =>
          EuclideanSpace.coordPartialDeriv i f x * EuclideanSpace.coordPartialDeriv i ρ x) =
        fun x => (Real.cos (⟪w, x⟫_ℝ + b) * w i) * (-(4 * ρ x) * x i) from
        funext fun x => by rw [hpf, hpρ]; ring]
    exact hint 0 (4 * ‖w‖) 0 (by fun_prop)
      (hbd_lin _ ‖w‖ 4 (norm_nonneg w) (by norm_num) (hbd_c i) i)
  · intro i
    rw [show (fun x => f x * EuclideanSpace.coordPartialDeriv i ρ x) =
        fun x => f x * (-(4 * ρ x) * x i) from
        funext fun x => by rw [hpρ]; ring]
    simpa only [mul_one] using hint 0 (4 * 1) 0 (by fun_prop)
      (hbd_lin f 1 4 zero_le_one (by norm_num) hbd_f i)
  · intro i; simp_rw [hpf]; refine hint ‖w‖ 0 0 (by fun_prop) fun x => ?_
    rw [abs_mul, abs_of_nonneg (hρ_nonneg x), abs_mul]
    nlinarith [hρ_nonneg x, (mul_le_of_le_one_left (abs_nonneg _)
      (Real.abs_cos_le_one (⟪w, x⟫_ℝ + b))).trans (hcoord i w)]
  · intro i; simp_rw [hp2ρ]
    exact hint 4 0 16 (by fun_prop) (hbd_q 16 4 (by norm_num) (by norm_num) i)
  · intro i; simp_rw [hp2f]; refine hint (‖w‖ ^ 2) 0 0 (by fun_prop) fun x => ?_
    rw [abs_mul, abs_of_nonneg (hρ_nonneg x), abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
    have hsq : w i ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [← sq_abs (w i)]; nlinarith [hcoord i w, abs_nonneg (w i), norm_nonneg w]
    nlinarith [hρ_nonneg x, (mul_le_of_le_one_right (sq_nonneg _)
      (Real.abs_sin_le_one (⟪w, x⟫_ℝ + b))).trans hsq]
  · dsimp only [f]
    simp_rw [gradient_planeWave, gradient_quadPotential, one_smul, real_inner_smul_left]
    refine hint 0 ‖w‖ 0 (by fun_prop) fun x => ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hρ_nonneg x)]
    linarith [mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _)
      (Real.abs_cos_le_one (⟪w, x⟫_ℝ + b))).trans (abs_real_inner_le_norm w x)) (hρ_nonneg x)]

end Papers.arxiv_2603_16186
