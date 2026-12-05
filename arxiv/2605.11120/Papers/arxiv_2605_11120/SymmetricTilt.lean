module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raktim Bhattacharya, "Sensor Design for
   Accuracy-Bounded Estimation via Maximum-Entropy Likelihood Synthesis", arXiv:2605.11120 (v1),
   https://arxiv.org/abs/2605.11120. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2605_11120.Framework

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Special Symmetric Case: Exponential Tilt, Particle Weights, and Gaussian Kalman Update

This module formalizes the special symmetric case of maximum-entropy likelihood synthesis under
standard Lean axioms.

When the desired posterior is a Dirac mass at the origin and the distributional accuracy metric
is the second-moment bound $\mathbb{E}_{\pi}[\|e\|^2] \le \varepsilon^2$, the Kullback–Leibler
minimization problem admits a closed-form exponential-tilt posterior
$$
\frac{d\pi^{\mathrm{opt}}}{d\pi^-}(e) = \frac{\exp(-\lambda \|e\|^2)}{Z(\lambda)},
\qquad Z(\lambda) = \int \exp(-\lambda \|e\|^2)\, d\pi^-(e),
$$
with Lagrange multiplier $\lambda \ge 0$ satisfying complementary slackness. Specializing to
weighted particle ensembles yields normalized exponential weights $w_i^+(\lambda)$, whose
Lagrange multiplier is obtained by monotone scalar root-finding via the intermediate value
theorem. Specializing to centered univariate and multivariate Gaussian priors
$\mathcal{N}(0, v)$ and $\mathcal{N}(0, P)$ recovers the Kalman-like precision updates
$v_{\mathrm{post}} = v / (1 + 2\lambda v)$ and $P_{\mathrm{post}} = (P^{-1} + 2\lambda I)^{-1}$.

## Main declarations

- Measure-level quadratic exponential tilt: `quadTiltPartition`, `quadTiltPartition_def`,
  `quadTiltPosterior`, `quadTiltPosterior_def`, `quadTiltPosterior_apply`,
  `secondMomentDiscrepancy`, `secondMomentDiscrepancy_def`, `secondMomentDiscrepancy_apply`,
  `integrable_exp_neg_mul_norm_sq`, `quadTiltPartition_pos`, `quadTiltPartition_le_one`,
  `isProbabilityMeasure_quadTiltPosterior`, `quadTiltPosterior_absolutelyContinuous`,
  `rnDeriv_quadTiltPosterior`, `optimalLikelihood_quadTiltPosterior`,
  `quadTiltPosterior_eq_bayesUpdateMeasure`.
- Optimality and uniqueness under second-moment bounds: `klDiv_quadTiltPosterior_identity`,
  `klDiv_quadTiltPosterior_ne_top`, `klDiv_quadTiltPosterior_le_and_eq_iff`,
  `prop_exp_tilt_optimal`, `prop_exp_tilt_optimal_of_pos`, `prop_exp_tilt_optimal_zero`.
- Particle exponential tilt and root-finding: `particleTiltWeights`, `particleTiltWeights_def`,
  `particleTiltWeights_apply`, `particleTiltSecondMoment`, `particleTiltSecondMoment_def`,
  `isWeightVec_particleTiltWeights`, `quadTiltPosterior_finiteProbMeasure`,
  `particleTiltWeights_eq_particleBayesUpdate`, `continuous_particleTiltSecondMoment`,
  `antitone_particleTiltSecondMoment`, `particleKL_eq_particleKL_tilt_add`,
  `particleTiltWeights_isParticleMaxEntWeights`,
  `eq_particleTiltWeights_of_isParticleMaxEntWeights`,
  `exists_particleTilt_multiplier_inactive`, `existsUnique_particleTilt_multiplier_active`,
  `exists_particleTilt_multiplier`.
- Gaussian prior Kalman-like updates: `quadTiltPosterior_gaussianReal`,
  `quadTiltPartition_gaussianReal`, `integral_norm_sq_quadTiltPosterior_gaussianReal`,
  `klDiv_quadTiltPosterior_gaussianReal`, `posDef_inv_add_smul_one`, `posDef_kalmanTiltCov`,
  `quadTiltPosterior_multivariateGaussian`, `quadTiltPartition_multivariateGaussian`,
  `integral_norm_sq_multivariateGaussian`,
  `integral_norm_sq_quadTiltPosterior_multivariateGaussian`,
  `klDiv_quadTiltPosterior_multivariateGaussian`.

## Source correspondence

- `main_v2.tex` (`arXiv:2605.11120v1`, Section 4
  `\label{sec:symmetric}`):
  - Proposition `\ref{prop:exp_tilt}` and Eq. `\eqref{eq:symmetric_tilt}`: `quadTiltPartition`,
    `quadTiltPosterior`, `rnDeriv_quadTiltPosterior`, `optimalLikelihood_quadTiltPosterior`,
    `quadTiltPosterior_eq_bayesUpdateMeasure`, `prop_exp_tilt_optimal`,
    `prop_exp_tilt_optimal_of_pos`, `prop_exp_tilt_optimal_zero`.
  - Eq. `\eqref{eq:closed_form_weights}` and scalar root-finding (lines 280–286):
    `particleTiltWeights`, `particleTiltSecondMoment`, `isWeightVec_particleTiltWeights`,
    `quadTiltPosterior_finiteProbMeasure`, `particleTiltWeights_eq_particleBayesUpdate`,
    `continuous_particleTiltSecondMoment`, `antitone_particleTiltSecondMoment`,
    `particleTiltWeights_isParticleMaxEntWeights`, `existsUnique_particleTilt_multiplier_active`,
    `exists_particleTilt_multiplier`.
  - Gaussian prior Kalman-like update (line 287): `quadTiltPosterior_gaussianReal`,
    `posDef_inv_add_smul_one`, `quadTiltPosterior_multivariateGaussian`,
    `klDiv_quadTiltPosterior_gaussianReal`, `klDiv_quadTiltPosterior_multivariateGaussian`.

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2605_11120

/-! ### 1. Measure-level quadratic exponential tilt -/

section MeasureTilt

/-- For `0 ≤ lam`, `Real.exp (-lam * ‖e‖ ^ 2) ≤ 1` everywhere on a normed additive group. -/
theorem exp_neg_mul_norm_sq_le_one {E : Type*} [NormedAddCommGroup E] {lam : ℝ}
    (hlam : 0 ≤ lam) (e : E) :
    Real.exp (-lam * ‖e‖ ^ 2) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  have hsq : 0 ≤ ‖e‖ ^ 2 := sq_nonneg ‖e‖
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Partition function `Z(λ) = ∫ exp(-λ ‖e‖²) dπ_prior(e)` for the quadratic exponential tilt. -/
def quadTiltPartition (π_prior : Measure E) (lam : ℝ) : ℝ :=
  ∫ e, Real.exp (-lam * ‖e‖ ^ 2) ∂π_prior

/-- Definitional equation for `quadTiltPartition`. -/
theorem quadTiltPartition_def (π_prior : Measure E) (lam : ℝ) :
    quadTiltPartition π_prior lam = ∫ e, Real.exp (-lam * ‖e‖ ^ 2) ∂π_prior :=
  rfl

/-- Nonnegativity of `quadTiltPartition π_prior lam` for any prior measure and multiplier. -/
theorem quadTiltPartition_nonneg (π_prior : Measure E) (lam : ℝ) :
    0 ≤ quadTiltPartition π_prior lam :=
  integral_nonneg fun e ↦ (Real.exp_pos (-lam * ‖e‖ ^ 2)).le

/-- Measure-level quadratic exponential tilt posterior
`π_prior.tilted (fun e ↦ -lam * ‖e‖ ^ 2)`. -/
def quadTiltPosterior (π_prior : Measure E) (lam : ℝ) : Measure E :=
  π_prior.tilted (fun e ↦ -lam * ‖e‖ ^ 2)

/-- Definitional equation for `quadTiltPosterior`. -/
theorem quadTiltPosterior_def (π_prior : Measure E) (lam : ℝ) :
    quadTiltPosterior π_prior lam = π_prior.tilted (fun e ↦ -lam * ‖e‖ ^ 2) :=
  rfl

/-- Evaluation of `quadTiltPosterior` on a measurable set. -/
@[simp, grind =]
theorem quadTiltPosterior_apply (π_prior : Measure E) (lam : ℝ) {s : Set E}
    (hs : MeasurableSet s) :
    quadTiltPosterior π_prior lam s =
      ∫⁻ e in s, ENNReal.ofReal (Real.exp (-lam * ‖e‖ ^ 2) / quadTiltPartition π_prior lam)
        ∂π_prior := by
  rw [quadTiltPosterior_def, tilted_apply' _ _ hs, quadTiltPartition_def]

/-- At `lam = 0`, the quadratic tilt partition function of a probability measure equals `1`. -/
@[simp, grind =]
theorem quadTiltPartition_zero (π_prior : Measure E) [IsProbabilityMeasure π_prior] :
    quadTiltPartition π_prior 0 = 1 := by
  simp [quadTiltPartition_def]

/-- At `lam = 0`, `quadTiltPosterior π_prior 0` recovers the prior `π_prior`. -/
@[simp, grind =]
theorem quadTiltPosterior_zero (π_prior : Measure E) [IsProbabilityMeasure π_prior] :
    quadTiltPosterior π_prior 0 = π_prior := by
  have h0 : (fun e : E ↦ -(0 : ℝ) * ‖e‖ ^ 2) = fun _ ↦ 0 := by ext e; simp
  rw [quadTiltPosterior_def, h0]
  exact tilted_const π_prior 0

/-- `quadTiltPosterior π_prior lam` is always absolutely continuous with respect to `π_prior`. -/
theorem quadTiltPosterior_absolutelyContinuous (π_prior : Measure E) (lam : ℝ) :
    quadTiltPosterior π_prior lam ≪ π_prior :=
  tilted_absolutelyContinuous π_prior _

/-- `quadTiltPosterior π_prior lam` coincides with `bayesUpdateMeasure` under the unnormalized
exponential likelihood `e ↦ Real.exp (-lam * ‖e‖ ^ 2)`. -/
theorem quadTiltPosterior_eq_bayesUpdateMeasure (π_prior : Measure E) (lam : ℝ) :
    quadTiltPosterior π_prior lam =
      bayesUpdateMeasure π_prior (fun e ↦ Real.exp (-lam * ‖e‖ ^ 2)) := by
  rw [quadTiltPosterior_def, Measure.tilted, bayesUpdateMeasure_def]
  congr 1 with e
  rw [div_eq_inv_mul]

/-- Extended-nonnegative second-moment discrepancy `∫⁻ e, ENNReal.ofReal (‖e‖ ^ 2) ∂μ` around the
origin (encoding `𝔼_μ[‖e‖²] ∈ [0, ∞]`, taking value `⊤` when `‖·‖²` is not `μ`-integrable). -/
def secondMomentDiscrepancy (μ _ν : Measure E) : ℝ≥0∞ :=
  ∫⁻ e, ENNReal.ofReal (‖e‖ ^ 2) ∂μ

/-- Definitional equation for `secondMomentDiscrepancy`. -/
theorem secondMomentDiscrepancy_def (μ ν : Measure E) :
    secondMomentDiscrepancy μ ν = ∫⁻ e, ENNReal.ofReal (‖e‖ ^ 2) ∂μ :=
  rfl

/-- Evaluation of `secondMomentDiscrepancy`. -/
@[simp, grind =]
theorem secondMomentDiscrepancy_apply (μ ν : Measure E) :
    secondMomentDiscrepancy μ ν = ∫⁻ e, ENNReal.ofReal (‖e‖ ^ 2) ∂μ :=
  rfl

/-- When `e ↦ ‖e‖ ^ 2` is `μ`-integrable, `secondMomentDiscrepancy μ ν` agrees with
`ENNReal.ofReal (∫ e, ‖e‖ ^ 2 ∂μ)`. -/
theorem secondMomentDiscrepancy_eq_ofReal_integral {μ : Measure E} (ν : Measure E)
    (hint : Integrable (fun e : E ↦ ‖e‖ ^ 2) μ) :
    secondMomentDiscrepancy μ ν = ENNReal.ofReal (∫ e, ‖e‖ ^ 2 ∂μ) := by
  rw [secondMomentDiscrepancy_def,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun e ↦ sq_nonneg ‖e‖)]

/-- `secondMomentDiscrepancy μ ν ≤ ENNReal.ofReal (ε ^ 2)` holds if and only if
`e ↦ ‖e‖ ^ 2` is `μ`-integrable and `∫ e, ‖e‖ ^ 2 ∂μ ≤ ε ^ 2`. -/
theorem secondMomentDiscrepancy_le_ofReal_iff [OpensMeasurableSpace E] {μ : Measure E}
    (ν : Measure E) (ε : ℝ) :
    secondMomentDiscrepancy μ ν ≤ ENNReal.ofReal (ε ^ 2) ↔
      Integrable (fun e : E ↦ ‖e‖ ^ 2) μ ∧ ∫ e, ‖e‖ ^ 2 ∂μ ≤ ε ^ 2 := by
  have haesm : AEStronglyMeasurable (fun e : E ↦ ‖e‖ ^ 2) μ :=
    ((continuous_norm.pow 2).measurable).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[μ] fun e : E ↦ ‖e‖ ^ 2 := ae_of_all _ fun e ↦ sq_nonneg ‖e‖
  refine ⟨fun hle ↦ ?_, fun ⟨hint, hbound⟩ ↦ ?_⟩
  · have hlt : ∫⁻ e, ENNReal.ofReal (‖e‖ ^ 2) ∂μ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    have hint : Integrable (fun e : E ↦ ‖e‖ ^ 2) μ :=
      (lintegral_ofReal_ne_top_iff_integrable haesm hnn).mp hlt
    rw [secondMomentDiscrepancy_eq_ofReal_integral ν hint] at hle
    exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff (sq_nonneg ε)).mp hle⟩
  · rw [secondMomentDiscrepancy_eq_ofReal_integral ν hint]
    exact ENNReal.ofReal_le_ofReal hbound

/-- The second-moment constraint set around `Measure.dirac 0` is `ℝ≥0`-convex. -/
theorem convex_synthesisConstraintSet_secondMoment (ε : ℝ≥0∞) :
    Convex ℝ≥0 (synthesisConstraintSet (secondMomentDiscrepancy (E := E)) (Measure.dirac 0) ε) := by
  refine convex_synthesisConstraintSet_of_convex fun {π₁ π₂} _ _ {a b} _ ↦ ?_
  simp only [secondMomentDiscrepancy_apply, lintegral_add_measure, lintegral_smul_measure]
  exact le_rfl

section OpensMeasurable

variable [OpensMeasurableSpace E]

/-- Measurability of `e ↦ ‖e‖ ^ 2` on a normed additive group with open sets measurable. -/
@[fun_prop]
theorem measurable_quad_norm_sq : Measurable (fun e : E ↦ ‖e‖ ^ 2) :=
  (continuous_norm.pow 2).measurable

/-- Measurability of the Gaussian-like quadratic kernel `e ↦ Real.exp (-lam * ‖e‖ ^ 2)`. -/
@[fun_prop]
theorem measurable_exp_neg_mul_norm_sq (lam : ℝ) :
    Measurable (fun e : E ↦ Real.exp (-lam * ‖e‖ ^ 2)) :=
  (measurable_quad_norm_sq.const_mul (-lam)).exp

/-- Integrability of `e ↦ Real.exp (-lam * ‖e‖ ^ 2)` against any finite measure when `0 ≤ lam`. -/
theorem integrable_exp_neg_mul_norm_sq (π_prior : Measure E) [IsFiniteMeasure π_prior]
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Integrable (fun e : E ↦ Real.exp (-lam * ‖e‖ ^ 2)) π_prior := by
  refine (integrable_const (1 : ℝ)).mono' (measurable_exp_neg_mul_norm_sq lam).aestronglyMeasurable
    (ae_of_all _ fun e ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_neg_mul_norm_sq_le_one hlam e

/-- Positivity of the quadratic tilt partition function `quadTiltPartition π_prior lam` for a
probability prior and `0 ≤ lam`. -/
theorem quadTiltPartition_pos (π_prior : Measure E) [IsProbabilityMeasure π_prior]
    {lam : ℝ} (hlam : 0 ≤ lam) :
    0 < quadTiltPartition π_prior lam := by
  rw [quadTiltPartition_def]
  exact integral_exp_pos (integrable_exp_neg_mul_norm_sq π_prior hlam)

/-- Upper bound `quadTiltPartition π_prior lam ≤ 1` for a probability prior and `0 ≤ lam`. -/
theorem quadTiltPartition_le_one (π_prior : Measure E) [IsProbabilityMeasure π_prior]
    {lam : ℝ} (hlam : 0 ≤ lam) :
    quadTiltPartition π_prior lam ≤ 1 := by
  rw [quadTiltPartition_def]
  calc
    ∫ e, Real.exp (-lam * ‖e‖ ^ 2) ∂π_prior
        ≤ ∫ _ : E, (1 : ℝ) ∂π_prior :=
          integral_mono_ae (integrable_exp_neg_mul_norm_sq π_prior hlam) (integrable_const 1)
            (ae_of_all _ (exp_neg_mul_norm_sq_le_one hlam))
    _ = 1 := by simp

/-- `quadTiltPosterior π_prior lam` is a probability measure whenever `π_prior` is a probability
measure and `0 ≤ lam`. -/
theorem isProbabilityMeasure_quadTiltPosterior (π_prior : Measure E)
    [IsProbabilityMeasure π_prior] {lam : ℝ} (hlam : 0 ≤ lam) :
    IsProbabilityMeasure (quadTiltPosterior π_prior lam) :=
  isProbabilityMeasure_tilted (integrable_exp_neg_mul_norm_sq π_prior hlam)

/-- Conversely, for a finite prior `π_prior` and `0 ≤ lam`, `π_prior` is absolutely continuous
with respect to `quadTiltPosterior π_prior lam`. -/
theorem absolutelyContinuous_quadTiltPosterior (π_prior : Measure E) [IsFiniteMeasure π_prior]
    {lam : ℝ} (hlam : 0 ≤ lam) :
    π_prior ≪ quadTiltPosterior π_prior lam :=
  absolutelyContinuous_tilted (integrable_exp_neg_mul_norm_sq π_prior hlam)

/-- Radon–Nikodym derivative of `quadTiltPosterior π_prior lam` with respect to a `σ`-finite
prior `π_prior`. -/
theorem rnDeriv_quadTiltPosterior (π_prior : Measure E) [SigmaFinite π_prior] (lam : ℝ) :
    (quadTiltPosterior π_prior lam).rnDeriv π_prior =ᵐ[π_prior]
      fun e ↦ ENNReal.ofReal (Real.exp (-lam * ‖e‖ ^ 2) / quadTiltPartition π_prior lam) := by
  rw [quadTiltPosterior_def, quadTiltPartition_def]
  exact rnDeriv_tilted_left_self (measurable_quad_norm_sq.const_mul (-lam)).aemeasurable

/-- The canonical likelihood `optimalLikelihood π_prior (quadTiltPosterior π_prior lam)` agrees
`π_prior`-almost everywhere with `e ↦ Real.exp (-lam * ‖e‖ ^ 2) / quadTiltPartition π_prior lam`. -/
theorem optimalLikelihood_quadTiltPosterior (π_prior : Measure E) [SigmaFinite π_prior]
    (lam : ℝ) :
    optimalLikelihood π_prior (quadTiltPosterior π_prior lam) =ᵐ[π_prior]
      fun e ↦ Real.exp (-lam * ‖e‖ ^ 2) / quadTiltPartition π_prior lam := by
  filter_upwards [rnDeriv_quadTiltPosterior π_prior lam] with e he
  rw [optimalLikelihood_apply, he,
    ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (quadTiltPartition_nonneg π_prior lam))]

/-- For strictly positive `lam > 0` and any finite prior `π_prior`, `e ↦ ‖e‖ ^ 2` is
automatically integrable under `quadTiltPosterior π_prior lam`. -/
theorem integrable_norm_sq_quadTiltPosterior_of_pos (π_prior : Measure E)
    [IsFiniteMeasure π_prior] {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun e : E ↦ ‖e‖ ^ 2) (quadTiltPosterior π_prior lam) := by
  rw [quadTiltPosterior_def,
    integrable_tilted_iff (integrable_exp_neg_mul_norm_sq π_prior hlam.le)]
  have haesm : AEStronglyMeasurable (fun e : E ↦ Real.exp (-lam * ‖e‖ ^ 2) • ‖e‖ ^ 2) π_prior :=
    ((measurable_exp_neg_mul_norm_sq lam).mul measurable_quad_norm_sq).aestronglyMeasurable
  refine (integrable_const (lam⁻¹)).mono' haesm (ae_of_all _ fun e ↦ ?_)
  rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg ‖e‖))]
  set u : ℝ := lam * ‖e‖ ^ 2
  have hu_le : u ≤ Real.exp u := le_trans (by linarith [sq_nonneg ‖e‖]) (Real.add_one_le_exp u)
  have hprod : u * Real.exp (-u) ≤ 1 := by
    calc
      u * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right hu_le (Real.exp_pos _).le
      _ = Real.exp (u + -u) := (Real.exp_add u (-u)).symm
      _ = 1 := by simp
  have hneg : -lam * ‖e‖ ^ 2 = -u := by dsimp only [u]; ring
  rw [hneg]
  calc
    Real.exp (-u) * ‖e‖ ^ 2 = (u * Real.exp (-u)) / lam := by
      dsimp only [u]; field_simp [hlam.ne']
    _ ≤ 1 / lam := div_le_div_of_nonneg_right hprod hlam.le
    _ = lam⁻¹ := one_div lam

/-- If `e ↦ ‖e‖ ^ 2` is integrable under `π_prior` and `0 ≤ lam`, then it is also integrable
under `quadTiltPosterior π_prior lam`. -/
theorem integrable_norm_sq_quadTiltPosterior_of_integrable (π_prior : Measure E)
    [IsFiniteMeasure π_prior] {lam : ℝ} (hlam : 0 ≤ lam)
    (hint : Integrable (fun e : E ↦ ‖e‖ ^ 2) π_prior) :
    Integrable (fun e : E ↦ ‖e‖ ^ 2) (quadTiltPosterior π_prior lam) := by
  rw [quadTiltPosterior_def, integrable_tilted_iff (integrable_exp_neg_mul_norm_sq π_prior hlam)]
  have haesm : AEStronglyMeasurable (fun e : E ↦ Real.exp (-lam * ‖e‖ ^ 2) • ‖e‖ ^ 2) π_prior :=
    ((measurable_exp_neg_mul_norm_sq lam).mul measurable_quad_norm_sq).aestronglyMeasurable
  refine hint.mono' haesm (ae_of_all _ fun e ↦ ?_)
  rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg ‖e‖))]
  calc
    Real.exp (-lam * ‖e‖ ^ 2) * ‖e‖ ^ 2 ≤ 1 * ‖e‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (exp_neg_mul_norm_sq_le_one hlam e) (sq_nonneg ‖e‖)
    _ = ‖e‖ ^ 2 := one_mul _

end OpensMeasurable

end MeasureTilt

/-! ### 2. Optimality and uniqueness under second-moment bounds -/

section Optimality

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- Change-of-reference relative entropy identity for `quadTiltPosterior π_prior lam` against any
square-integrable probability measure `π`. -/
theorem klDiv_quadTiltPosterior_identity {π_prior π : Measure E}
    [IsProbabilityMeasure π_prior] [IsProbabilityMeasure π] {lam : ℝ} (hlam : 0 ≤ lam)
    (h_int_opt : Integrable (fun e : E ↦ ‖e‖ ^ 2) (quadTiltPosterior π_prior lam))
    (h_int_π : Integrable (fun e : E ↦ ‖e‖ ^ 2) π) :
    InformationTheory.klDiv π (quadTiltPosterior π_prior lam) +
        ENNReal.ofReal (lam * ∫ e, ‖e‖ ^ 2 ∂(quadTiltPosterior π_prior lam)) +
        InformationTheory.klDiv (quadTiltPosterior π_prior lam) π_prior =
      ENNReal.ofReal (lam * ∫ e, ‖e‖ ^ 2 ∂π) + InformationTheory.klDiv π π_prior := by
  have _ : IsProbabilityMeasure (quadTiltPosterior π_prior lam) :=
    isProbabilityMeasure_quadTiltPosterior π_prior hlam
  have hf_meas : AEMeasurable (fun e : E ↦ lam * ‖e‖ ^ 2) π_prior :=
    (measurable_quad_norm_sq.const_mul lam).aemeasurable
  have hf_nn : 0 ≤ᵐ[π_prior] fun e : E ↦ lam * ‖e‖ ^ 2 :=
    ae_of_all _ fun e ↦ mul_nonneg hlam (sq_nonneg ‖e‖)
  have hneg_fn : (fun e : E ↦ -(lam * ‖e‖ ^ 2)) = fun e : E ↦ -lam * ‖e‖ ^ 2 := by
    ext e; ring
  have h_ref_π := TauCeti.klDiv_tilted_neg_add_ofReal_neg_log (μ := π) hf_meas hf_nn
  have h_ref_opt :=
    TauCeti.klDiv_tilted_neg_add_ofReal_neg_log (μ := quadTiltPosterior π_prior lam) hf_meas hf_nn
  rw [hneg_fn, ← quadTiltPosterior_def] at h_ref_π h_ref_opt
  rw [InformationTheory.klDiv_self] at h_ref_opt
  have h_lint_π : ∫⁻ e, ENNReal.ofReal (lam * ‖e‖ ^ 2) ∂π =
      ENNReal.ofReal (lam * ∫ e, ‖e‖ ^ 2 ∂π) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (h_int_π.const_mul lam)
      (ae_of_all _ fun e ↦ mul_nonneg hlam (sq_nonneg ‖e‖)), integral_const_mul]
  have h_lint_opt : ∫⁻ e, ENNReal.ofReal (lam * ‖e‖ ^ 2) ∂(quadTiltPosterior π_prior lam) =
      ENNReal.ofReal (lam * ∫ e, ‖e‖ ^ 2 ∂(quadTiltPosterior π_prior lam)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (h_int_opt.const_mul lam)
      (ae_of_all _ fun e ↦ mul_nonneg hlam (sq_nonneg ‖e‖)), integral_const_mul]
  rw [h_lint_π] at h_ref_π
  rw [h_lint_opt, zero_add] at h_ref_opt
  calc
    InformationTheory.klDiv π (quadTiltPosterior π_prior lam) +
        ENNReal.ofReal (lam * ∫ e, ‖e‖ ^ 2 ∂(quadTiltPosterior π_prior lam)) +
        InformationTheory.klDiv (quadTiltPosterior π_prior lam) π_prior
      = InformationTheory.klDiv π (quadTiltPosterior π_prior lam) +
          (ENNReal.ofReal (lam * ∫ e, ‖e‖ ^ 2 ∂(quadTiltPosterior π_prior lam)) +
            InformationTheory.klDiv (quadTiltPosterior π_prior lam) π_prior) := add_assoc _ _ _
    _ = InformationTheory.klDiv π (quadTiltPosterior π_prior lam) +
          ENNReal.ofReal (-Real.log (∫ e, Real.exp (-(lam * ‖e‖ ^ 2)) ∂π_prior)) := by
        rw [← h_ref_opt]
    _ = ENNReal.ofReal (lam * ∫ e, ‖e‖ ^ 2 ∂π) + InformationTheory.klDiv π π_prior := h_ref_π

/-- The relative entropy `InformationTheory.klDiv (quadTiltPosterior π_prior lam) π_prior` is
always finite for any probability prior and `0 ≤ lam`. -/
theorem klDiv_quadTiltPosterior_ne_top {π_prior : Measure E}
    [IsProbabilityMeasure π_prior] {lam : ℝ} (hlam : 0 ≤ lam) :
    InformationTheory.klDiv (quadTiltPosterior π_prior lam) π_prior ≠ ⊤ := by
  have _ : IsProbabilityMeasure (quadTiltPosterior π_prior lam) :=
    isProbabilityMeasure_quadTiltPosterior π_prior hlam
  have hf_meas : AEMeasurable (fun e : E ↦ lam * ‖e‖ ^ 2) π_prior :=
    (measurable_quad_norm_sq.const_mul lam).aemeasurable
  have hf_nn : 0 ≤ᵐ[π_prior] fun e : E ↦ lam * ‖e‖ ^ 2 :=
    ae_of_all _ fun e ↦ mul_nonneg hlam (sq_nonneg ‖e‖)
  have hneg_fn : (fun e : E ↦ -(lam * ‖e‖ ^ 2)) = fun e : E ↦ -lam * ‖e‖ ^ 2 := by
    ext e; ring
  have h_ref :=
    TauCeti.klDiv_tilted_neg_add_ofReal_neg_log (μ := quadTiltPosterior π_prior lam) hf_meas hf_nn
  rw [hneg_fn, ← quadTiltPosterior_def, InformationTheory.klDiv_self, zero_add] at h_ref
  intro htop
  rw [htop, add_top] at h_ref
  exact ENNReal.ofReal_ne_top h_ref

/-- Direct KL optimality and equality characterization of `quadTiltPosterior π_prior lam` against
every square-integrable probability measure satisfying `∫ e, ‖e‖ ^ 2 ∂π ≤ ε ^ 2`. -/
theorem klDiv_quadTiltPosterior_le_and_eq_iff {π_prior π : Measure E}
    [IsProbabilityMeasure π_prior] [IsProbabilityMeasure π] {lam ε : ℝ} (hlam : 0 ≤ lam)
    (h_int_opt : Integrable (fun e : E ↦ ‖e‖ ^ 2) (quadTiltPosterior π_prior lam))
    (h_comp : lam * (∫ e, ‖e‖ ^ 2 ∂(quadTiltPosterior π_prior lam) - ε ^ 2) = 0)
    (h_int_π : Integrable (fun e : E ↦ ‖e‖ ^ 2) π)
    (h_feas_π : ∫ e, ‖e‖ ^ 2 ∂π ≤ ε ^ 2) :
    InformationTheory.klDiv (quadTiltPosterior π_prior lam) π_prior ≤
        InformationTheory.klDiv π π_prior ∧
      (InformationTheory.klDiv (quadTiltPosterior π_prior lam) π_prior =
          InformationTheory.klDiv π π_prior ↔
        π = quadTiltPosterior π_prior lam) := by
  have _ : IsProbabilityMeasure (quadTiltPosterior π_prior lam) :=
    isProbabilityMeasure_quadTiltPosterior π_prior hlam
  have h_moment_le : lam * ∫ e, ‖e‖ ^ 2 ∂π ≤
      lam * ∫ e, ‖e‖ ^ 2 ∂(quadTiltPosterior π_prior lam) := by
    have hmul : lam * ∫ e, ‖e‖ ^ 2 ∂π ≤ lam * ε ^ 2 :=
      mul_le_mul_of_nonneg_left h_feas_π hlam
    linarith [h_comp]
  set A : ℝ≥0∞ := ENNReal.ofReal (lam * ∫ e, ‖e‖ ^ 2 ∂π)
  set B : ℝ≥0∞ := ENNReal.ofReal (lam * ∫ e, ‖e‖ ^ 2 ∂(quadTiltPosterior π_prior lam))
  have hAB : A ≤ B := ENNReal.ofReal_le_ofReal h_moment_le
  have hid := klDiv_quadTiltPosterior_identity hlam h_int_opt h_int_π
  change InformationTheory.klDiv π (quadTiltPosterior π_prior lam) + B +
      InformationTheory.klDiv (quadTiltPosterior π_prior lam) π_prior =
    A + InformationTheory.klDiv π π_prior at hid
  have hle : InformationTheory.klDiv (quadTiltPosterior π_prior lam) π_prior ≤
      InformationTheory.klDiv π π_prior := by
    have h1 : A + InformationTheory.klDiv (quadTiltPosterior π_prior lam) π_prior ≤
        A + InformationTheory.klDiv π π_prior := by
      calc
        A + InformationTheory.klDiv (quadTiltPosterior π_prior lam) π_prior
            ≤ B + InformationTheory.klDiv (quadTiltPosterior π_prior lam) π_prior :=
              add_le_add hAB le_rfl
        _ ≤ (InformationTheory.klDiv π (quadTiltPosterior π_prior lam) + B) +
              InformationTheory.klDiv (quadTiltPosterior π_prior lam) π_prior :=
              add_le_add le_add_self le_rfl
        _ = A + InformationTheory.klDiv π π_prior := hid
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp h1
  refine ⟨hle, ⟨fun heq ↦ ?_, fun hπ ↦ by rw [hπ]⟩⟩
  have hfin_opt : InformationTheory.klDiv (quadTiltPosterior π_prior lam) π_prior ≠ ⊤ :=
    klDiv_quadTiltPosterior_ne_top hlam
  rw [← heq] at hid
  have hBA : InformationTheory.klDiv π (quadTiltPosterior π_prior lam) + B = A :=
    (ENNReal.add_left_inj hfin_opt).mp hid
  have hBB : InformationTheory.klDiv π (quadTiltPosterior π_prior lam) + B = B :=
    le_antisymm (hBA ▸ hAB) le_add_self
  have hkl0 : InformationTheory.klDiv π (quadTiltPosterior π_prior lam) = 0 := by
    nth_rw 2 [← zero_add B] at hBB
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp hBB
  exact InformationTheory.klDiv_eq_zero_iff.mp hkl0

/-- **Optimality and uniqueness of the quadratic exponential tilt.** Under a second-moment
constraint `𝔼_π[‖e‖²] ≤ ε²` around `Measure.dirac 0`, any feasible `quadTiltPosterior π_prior lam`
(`0 ≤ lam`) satisfying complementary slackness `lam * (𝔼[‖e‖²] - ε²) = 0` solves the
maximum-entropy likelihood synthesis problem `IsMaxEntPosterior` and is its unique minimizer. -/
theorem prop_exp_tilt_optimal {π_prior : Measure E} [IsProbabilityMeasure π_prior]
    {lam ε : ℝ} (hlam : 0 ≤ lam)
    (h_int_opt : Integrable (fun e : E ↦ ‖e‖ ^ 2) (quadTiltPosterior π_prior lam))
    (h_feas : ∫ e, ‖e‖ ^ 2 ∂(quadTiltPosterior π_prior lam) ≤ ε ^ 2)
    (h_comp : lam * (∫ e, ‖e‖ ^ 2 ∂(quadTiltPosterior π_prior lam) - ε ^ 2) = 0) :
    IsMaxEntPosterior secondMomentDiscrepancy π_prior (Measure.dirac 0)
        (ENNReal.ofReal (ε ^ 2)) (quadTiltPosterior π_prior lam) ∧
      (∀ π : Measure E, IsProbabilityMeasure π →
        Integrable (fun e : E ↦ ‖e‖ ^ 2) π → ∫ e, ‖e‖ ^ 2 ∂π ≤ ε ^ 2 →
        InformationTheory.klDiv (quadTiltPosterior π_prior lam) π_prior ≤
            InformationTheory.klDiv π π_prior ∧
          (InformationTheory.klDiv (quadTiltPosterior π_prior lam) π_prior =
              InformationTheory.klDiv π π_prior ↔
            π = quadTiltPosterior π_prior lam)) ∧
      (∀ π_opt : Measure E,
        IsMaxEntPosterior secondMomentDiscrepancy π_prior (Measure.dirac 0)
          (ENNReal.ofReal (ε ^ 2)) π_opt →
        π_opt = quadTiltPosterior π_prior lam) := by
  have h_prob_opt : IsProbabilityMeasure (quadTiltPosterior π_prior lam) :=
    isProbabilityMeasure_quadTiltPosterior π_prior hlam
  have h_mem_opt : quadTiltPosterior π_prior lam ∈
      synthesisConstraintSet secondMomentDiscrepancy (Measure.dirac 0) (ENNReal.ofReal (ε ^ 2)) :=
    ⟨h_prob_opt, (secondMomentDiscrepancy_le_ofReal_iff (Measure.dirac 0) ε).mpr
      ⟨h_int_opt, h_feas⟩⟩
  have h_ac_opt : quadTiltPosterior π_prior lam ≪ π_prior :=
    quadTiltPosterior_absolutelyContinuous π_prior lam
  have h_direct : ∀ π : Measure E, IsProbabilityMeasure π →
      Integrable (fun e : E ↦ ‖e‖ ^ 2) π → ∫ e, ‖e‖ ^ 2 ∂π ≤ ε ^ 2 →
      InformationTheory.klDiv (quadTiltPosterior π_prior lam) π_prior ≤
          InformationTheory.klDiv π π_prior ∧
        (InformationTheory.klDiv (quadTiltPosterior π_prior lam) π_prior =
            InformationTheory.klDiv π π_prior ↔
          π = quadTiltPosterior π_prior lam) :=
    fun π hπ h_int_π h_feas_π ↦
      klDiv_quadTiltPosterior_le_and_eq_iff hlam h_int_opt h_comp h_int_π h_feas_π
  have h_maxent : IsMaxEntPosterior secondMomentDiscrepancy π_prior (Measure.dirac 0)
      (ENNReal.ofReal (ε ^ 2)) (quadTiltPosterior π_prior lam) := by
    refine ⟨h_mem_opt, h_ac_opt, fun π hπ_mem _ ↦ ?_⟩
    obtain ⟨h_int_π, h_feas_π⟩ :=
      (secondMomentDiscrepancy_le_ofReal_iff (Measure.dirac 0) ε).mp hπ_mem.2
    exact (h_direct π hπ_mem.1 h_int_π h_feas_π).1
  refine ⟨h_maxent, h_direct, fun π_opt h_opt ↦ ?_⟩
  exact unique_isMaxEntPosterior (convex_synthesisConstraintSet_secondMoment _)
    h_opt h_maxent (by
      have h_eq := le_antisymm (h_opt.2.2 _ h_mem_opt h_ac_opt) (h_maxent.2.2 _ h_opt.1 h_opt.2.1)
      rw [h_eq]
      exact klDiv_quadTiltPosterior_ne_top hlam)

/-- Active-constraint specialization of `prop_exp_tilt_optimal`: when `0 < lam` and the tilted
posterior meets the second-moment bound with equality `∫ e, ‖e‖ ^ 2 ∂π_opt = ε ^ 2`, both
integrability and complementary slackness hold automatically. -/
theorem prop_exp_tilt_optimal_of_pos {π_prior : Measure E} [IsProbabilityMeasure π_prior]
    {lam ε : ℝ} (hlam : 0 < lam)
    (h_eq : ∫ e, ‖e‖ ^ 2 ∂(quadTiltPosterior π_prior lam) = ε ^ 2) :
    IsMaxEntPosterior secondMomentDiscrepancy π_prior (Measure.dirac 0)
        (ENNReal.ofReal (ε ^ 2)) (quadTiltPosterior π_prior lam) ∧
      (∀ π : Measure E, IsProbabilityMeasure π →
        Integrable (fun e : E ↦ ‖e‖ ^ 2) π → ∫ e, ‖e‖ ^ 2 ∂π ≤ ε ^ 2 →
        InformationTheory.klDiv (quadTiltPosterior π_prior lam) π_prior ≤
            InformationTheory.klDiv π π_prior ∧
          (InformationTheory.klDiv (quadTiltPosterior π_prior lam) π_prior =
              InformationTheory.klDiv π π_prior ↔
            π = quadTiltPosterior π_prior lam)) ∧
      (∀ π_opt : Measure E,
        IsMaxEntPosterior secondMomentDiscrepancy π_prior (Measure.dirac 0)
          (ENNReal.ofReal (ε ^ 2)) π_opt →
        π_opt = quadTiltPosterior π_prior lam) :=
  prop_exp_tilt_optimal hlam.le
    (integrable_norm_sq_quadTiltPosterior_of_pos π_prior hlam) h_eq.le (by simp [h_eq])

/-- Inactive-constraint specialization of `prop_exp_tilt_optimal`: when the prior itself satisfies
`∫ e, ‖e‖ ^ 2 ∂π_prior ≤ ε ^ 2`, `lam = 0` yields `quadTiltPosterior π_prior 0 = π_prior` as
the unique maximum-entropy posterior. -/
theorem prop_exp_tilt_optimal_zero {π_prior : Measure E} [IsProbabilityMeasure π_prior]
    {ε : ℝ} (h_int : Integrable (fun e : E ↦ ‖e‖ ^ 2) π_prior)
    (h_feas : ∫ e, ‖e‖ ^ 2 ∂π_prior ≤ ε ^ 2) :
    IsMaxEntPosterior secondMomentDiscrepancy π_prior (Measure.dirac 0)
        (ENNReal.ofReal (ε ^ 2)) (quadTiltPosterior π_prior 0) ∧
      (∀ π_opt : Measure E,
        IsMaxEntPosterior secondMomentDiscrepancy π_prior (Measure.dirac 0)
          (ENNReal.ofReal (ε ^ 2)) π_opt →
        π_opt = π_prior) := by
  have h_int_opt : Integrable (fun e : E ↦ ‖e‖ ^ 2) (quadTiltPosterior π_prior 0) := by
    rwa [quadTiltPosterior_zero]
  have h_feas_opt : ∫ e, ‖e‖ ^ 2 ∂(quadTiltPosterior π_prior 0) ≤ ε ^ 2 := by
    rwa [quadTiltPosterior_zero]
  obtain ⟨hmax, _, hunique⟩ :=
    prop_exp_tilt_optimal le_rfl h_int_opt h_feas_opt (by simp)
  exact ⟨hmax, fun π_opt hopt ↦ (hunique π_opt hopt).trans (quadTiltPosterior_zero π_prior)⟩

end Optimality

/-! ### 3. Particle exponential tilt and Lagrange multiplier root-finding -/

section ParticleTilt

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Closed-form exponential-tilt particle posterior weights
`w_i^+(λ) = w_i^- exp(-λ ‖e_i‖²) / ∑_ℓ w_ℓ^- exp(-λ ‖e_ℓ‖²)`. -/
def particleTiltWeights (w_prior : Fin N → ℝ) (e : Fin N → E) (lam : ℝ) (i : Fin N) : ℝ :=
  (w_prior i * Real.exp (-lam * ‖e i‖ ^ 2)) / ∑ ℓ, w_prior ℓ * Real.exp (-lam * ‖e ℓ‖ ^ 2)

/-- Definitional equation for `particleTiltWeights`. -/
theorem particleTiltWeights_def (w_prior : Fin N → ℝ) (e : Fin N → E) (lam : ℝ) :
    particleTiltWeights w_prior e lam =
      fun i ↦ (w_prior i * Real.exp (-lam * ‖e i‖ ^ 2)) /
        ∑ ℓ, w_prior ℓ * Real.exp (-lam * ‖e ℓ‖ ^ 2) :=
  rfl

/-- Pointwise evaluation of `particleTiltWeights`. -/
@[simp, grind =]
theorem particleTiltWeights_apply (w_prior : Fin N → ℝ) (e : Fin N → E) (lam : ℝ) (i : Fin N) :
    particleTiltWeights w_prior e lam i =
      (w_prior i * Real.exp (-lam * ‖e i‖ ^ 2)) /
        ∑ ℓ, w_prior ℓ * Real.exp (-lam * ‖e ℓ‖ ^ 2) :=
  rfl

/-- Second moment `∑ i, w_i^+(λ) ‖e_i‖²` under the tilted particle weights. -/
def particleTiltSecondMoment (w_prior : Fin N → ℝ) (e : Fin N → E) (lam : ℝ) : ℝ :=
  ∑ i, particleTiltWeights w_prior e lam i * ‖e i‖ ^ 2

/-- Definitional equation for `particleTiltSecondMoment`. -/
theorem particleTiltSecondMoment_def (w_prior : Fin N → ℝ) (e : Fin N → E) (lam : ℝ) :
    particleTiltSecondMoment w_prior e lam =
      ∑ i, particleTiltWeights w_prior e lam i * ‖e i‖ ^ 2 :=
  rfl

/-- For any probability weight vector `w_prior`, the particle partition sum
`∑ ℓ, w_prior ℓ * Real.exp (-lam * ‖e ℓ‖ ^ 2)` is strictly positive for every `lam : ℝ`. -/
theorem sum_mul_exp_neg_mul_norm_sq_pos {w_prior : Fin N → ℝ}
    (hw_prior : MeasureTheory.IsWeightVec w_prior) (e : Fin N → E) (lam : ℝ) :
    0 < ∑ ℓ, w_prior ℓ * Real.exp (-lam * ‖e ℓ‖ ^ 2) := by
  have hex : ∃ i₀ : Fin N, 0 < w_prior i₀ := by
    by_contra h
    push Not at h
    have h0 : ∀ i : Fin N, w_prior i = 0 := fun i ↦ le_antisymm (h i) (hw_prior.nonneg i)
    have hsum : ∑ i : Fin N, w_prior i = 0 := Finset.sum_eq_zero fun i _ ↦ h0 i
    linarith [hw_prior.sum_eq_one]
  obtain ⟨i₀, hi₀⟩ := hex
  exact lt_of_lt_of_le (mul_pos hi₀ (Real.exp_pos _))
    (Finset.single_le_sum (fun ℓ _ ↦ mul_nonneg (hw_prior.nonneg ℓ) (Real.exp_pos _).le)
      (Finset.mem_univ i₀))

/-- `particleTiltWeights` equals `particleBayesUpdate` with the exponential likelihood
`i ↦ Real.exp (-lam * ‖e i‖ ^ 2)`. -/
theorem particleTiltWeights_eq_particleBayesUpdate (w_prior : Fin N → ℝ) (e : Fin N → E)
    (lam : ℝ) :
    particleTiltWeights w_prior e lam =
      particleBayesUpdate w_prior (fun i ↦ Real.exp (-lam * ‖e i‖ ^ 2)) :=
  rfl

/-- For any probability weight vector `w_prior`, `particleTiltWeights w_prior e lam` is a
probability weight vector. -/
theorem isWeightVec_particleTiltWeights {w_prior : Fin N → ℝ}
    (hw_prior : MeasureTheory.IsWeightVec w_prior) (e : Fin N → E) (lam : ℝ) :
    MeasureTheory.IsWeightVec (particleTiltWeights w_prior e lam) := by
  rw [particleTiltWeights_eq_particleBayesUpdate]
  exact isWeightVec_particleBayesUpdate hw_prior (fun i ↦ (Real.exp_pos _).le)
    (sum_mul_exp_neg_mul_norm_sq_pos hw_prior e lam)

/-- Zero prior weights remain zero under `particleTiltWeights`. -/
theorem particleTiltWeights_eq_zero_of_prior_eq_zero (w_prior : Fin N → ℝ) (e : Fin N → E)
    (lam : ℝ) {i : Fin N} (hi : w_prior i = 0) :
    particleTiltWeights w_prior e lam i = 0 := by
  simp [particleTiltWeights_apply, hi]

private lemma particleTiltWeights_eq_zero_imp {w_prior w : Fin N → ℝ}
    (hw_prior : MeasureTheory.IsWeightVec w_prior) (e : Fin N → E) (lam : ℝ)
    (hac : ∀ i, w_prior i = 0 → w i = 0) (i : Fin N)
    (hi : particleTiltWeights w_prior e lam i = 0) : w i = 0 := by
  simp only [particleTiltWeights_apply] at hi
  rcases div_eq_zero_iff.mp hi with hnum | hden
  · rcases mul_eq_zero.mp hnum with hwi | hexp
    · exact hac i hwi
    · exact absurd hexp (Real.exp_pos _).ne'
  · exact absurd hden (sum_mul_exp_neg_mul_norm_sq_pos hw_prior e lam).ne'

/-- At `lam = 0`, `particleTiltWeights w_prior e 0` coincides with `w_prior`. -/
theorem particleTiltWeights_zero {w_prior : Fin N → ℝ}
    (hw_prior : MeasureTheory.IsWeightVec w_prior) (e : Fin N → E) :
    particleTiltWeights w_prior e 0 = w_prior := by
  ext i
  simp [particleTiltWeights_apply, hw_prior.sum_eq_one]

/-- At `lam = 0`, `particleTiltSecondMoment w_prior e 0` equals the prior second moment. -/
theorem particleTiltSecondMoment_zero {w_prior : Fin N → ℝ}
    (hw_prior : MeasureTheory.IsWeightVec w_prior) (e : Fin N → E) :
    particleTiltSecondMoment w_prior e 0 = ∑ i, w_prior i * ‖e i‖ ^ 2 := by
  rw [particleTiltSecondMoment_def, particleTiltWeights_zero hw_prior]

/-- Nonnegativity of `particleTiltSecondMoment` for any probability weight vector. -/
theorem particleTiltSecondMoment_nonneg {w_prior : Fin N → ℝ}
    (hw_prior : MeasureTheory.IsWeightVec w_prior) (e : Fin N → E) (lam : ℝ) :
    0 ≤ particleTiltSecondMoment w_prior e lam := by
  rw [particleTiltSecondMoment_def]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg ((isWeightVec_particleTiltWeights hw_prior e lam).nonneg i) (sq_nonneg ‖e i‖)

/-- Compatibility of `quadTiltPosterior` with `MeasureTheory.finiteProbMeasure` and
`particleTiltWeights`. -/
theorem quadTiltPosterior_finiteProbMeasure [MeasurableSpace E] [OpensMeasurableSpace E]
    {w_prior : Fin N → ℝ} (hw_prior : MeasureTheory.IsWeightVec w_prior) (e : Fin N → E)
    (lam : ℝ) :
    quadTiltPosterior (MeasureTheory.finiteProbMeasure e w_prior) lam =
      MeasureTheory.finiteProbMeasure e (particleTiltWeights w_prior e lam) := by
  have _ : MeasurableSingletonClass E := OpensMeasurableSpace.toMeasurableSingletonClass
  rw [quadTiltPosterior_eq_bayesUpdateMeasure,
    bayesUpdateMeasure_finiteProbMeasure e hw_prior.nonneg]
  rfl

/-- Continuity of `lam ↦ particleTiltSecondMoment w_prior e lam` on `ℝ`. -/
theorem continuous_particleTiltSecondMoment {w_prior : Fin N → ℝ}
    (hw_prior : MeasureTheory.IsWeightVec w_prior) (e : Fin N → E) :
    Continuous (particleTiltSecondMoment w_prior e) := by
  change Continuous fun lam : ℝ ↦ ∑ i, particleTiltWeights w_prior e lam i * ‖e i‖ ^ 2
  simp only [particleTiltWeights_apply]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  refine Continuous.mul ?_ continuous_const
  refine Continuous.div ?_ ?_ fun lam ↦ (sum_mul_exp_neg_mul_norm_sq_pos hw_prior e lam).ne'
  · exact continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))
  · refine continuous_finsetSum Finset.univ fun ℓ _ ↦ ?_
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))

private lemma particleTilt_cross_term_nonneg {w_prior : Fin N → ℝ}
    (hw_prior : MeasureTheory.IsWeightVec w_prior) (e : Fin N → E)
    {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) (i j : Fin N) :
    0 ≤ (‖e i‖ ^ 2 - ‖e j‖ ^ 2) *
      (particleTiltWeights w_prior e lam₁ i * particleTiltWeights w_prior e lam₂ j -
        particleTiltWeights w_prior e lam₂ i * particleTiltWeights w_prior e lam₁ j) := by
  set Z₁ := ∑ ℓ, w_prior ℓ * Real.exp (-lam₁ * ‖e ℓ‖ ^ 2)
  set Z₂ := ∑ ℓ, w_prior ℓ * Real.exp (-lam₂ * ‖e ℓ‖ ^ 2)
  have hZ₁ : 0 < Z₁ := sum_mul_exp_neg_mul_norm_sq_pos hw_prior e lam₁
  have hZ₂ : 0 < Z₂ := sum_mul_exp_neg_mul_norm_sq_pos hw_prior e lam₂
  have hdiff : particleTiltWeights w_prior e lam₁ i * particleTiltWeights w_prior e lam₂ j -
      particleTiltWeights w_prior e lam₂ i * particleTiltWeights w_prior e lam₁ j =
    (w_prior i * w_prior j / (Z₁ * Z₂)) *
      (Real.exp (-lam₁ * ‖e i‖ ^ 2 + -lam₂ * ‖e j‖ ^ 2) -
        Real.exp (-lam₂ * ‖e i‖ ^ 2 + -lam₁ * ‖e j‖ ^ 2)) := by
    simp only [particleTiltWeights_apply, Z₁, Z₂, Real.exp_add]
    field_simp [hZ₁.ne', hZ₂.ne']
  rw [hdiff, ← mul_assoc]
  have hc_nn : 0 ≤ (w_prior i * w_prior j / (Z₁ * Z₂)) :=
    div_nonneg (mul_nonneg (hw_prior.nonneg i) (hw_prior.nonneg j)) (mul_pos hZ₁ hZ₂).le
  rcases le_or_gt (‖e j‖ ^ 2) (‖e i‖ ^ 2) with h_ij | h_ij
  · have h1 : 0 ≤ ‖e i‖ ^ 2 - ‖e j‖ ^ 2 := sub_nonneg.mpr h_ij
    have h2 : -lam₂ * ‖e i‖ ^ 2 + -lam₁ * ‖e j‖ ^ 2 ≤
        -lam₁ * ‖e i‖ ^ 2 + -lam₂ * ‖e j‖ ^ 2 := by nlinarith [sub_nonneg.mpr hlam]
    exact mul_nonneg (mul_nonneg h1 hc_nn) (sub_nonneg.mpr (Real.exp_le_exp.mpr h2))
  · have h1 : ‖e i‖ ^ 2 - ‖e j‖ ^ 2 ≤ 0 := sub_nonpos.mpr h_ij.le
    have h2 : -lam₁ * ‖e i‖ ^ 2 + -lam₂ * ‖e j‖ ^ 2 ≤
        -lam₂ * ‖e i‖ ^ 2 + -lam₁ * ‖e j‖ ^ 2 := by nlinarith [sub_nonneg.mpr hlam]
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h1 hc_nn)
      (sub_nonpos.mpr (Real.exp_le_exp.mpr h2))

private lemma particleTilt_double_sum_identity {w_prior : Fin N → ℝ}
    (hw_prior : MeasureTheory.IsWeightVec w_prior) (e : Fin N → E) (lam₁ lam₂ : ℝ) :
    ∑ i, ∑ j, (‖e i‖ ^ 2 - ‖e j‖ ^ 2) *
        (particleTiltWeights w_prior e lam₁ i * particleTiltWeights w_prior e lam₂ j -
          particleTiltWeights w_prior e lam₂ i * particleTiltWeights w_prior e lam₁ j) =
      2 * (particleTiltSecondMoment w_prior e lam₁ - particleTiltSecondMoment w_prior e lam₂) := by
  set w₁ := particleTiltWeights w_prior e lam₁
  set w₂ := particleTiltWeights w_prior e lam₂
  have hw₁_sum : ∑ j, w₁ j = 1 := (isWeightVec_particleTiltWeights hw_prior e lam₁).sum_eq_one
  have hw₂_sum : ∑ j, w₂ j = 1 := (isWeightVec_particleTiltWeights hw_prior e lam₂).sum_eq_one
  have hterm : ∀ i j : Fin N,
      (‖e i‖ ^ 2 - ‖e j‖ ^ 2) * (w₁ i * w₂ j - w₂ i * w₁ j) =
        ((w₁ i * ‖e i‖ ^ 2) * w₂ j - (w₂ i * ‖e i‖ ^ 2) * w₁ j) -
          (w₁ i * (w₂ j * ‖e j‖ ^ 2) - w₂ i * (w₁ j * ‖e j‖ ^ 2)) := fun i j ↦ by ring
  have hinner : ∀ i : Fin N,
      ∑ j : Fin N, (‖e i‖ ^ 2 - ‖e j‖ ^ 2) * (w₁ i * w₂ j - w₂ i * w₁ j) =
        (w₁ i * ‖e i‖ ^ 2 - w₂ i * ‖e i‖ ^ 2) -
          (w₁ i * (∑ j, w₂ j * ‖e j‖ ^ 2) - w₂ i * (∑ j, w₁ j * ‖e j‖ ^ 2)) := by
    intro i
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hw₁_sum, hw₂_sum, mul_one]
  change ∑ i, ∑ j, (‖e i‖ ^ 2 - ‖e j‖ ^ 2) * (w₁ i * w₂ j - w₂ i * w₁ j) =
    2 * ((∑ i, w₁ i * ‖e i‖ ^ 2) - (∑ i, w₂ i * ‖e i‖ ^ 2))
  simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.sum_mul, hw₁_sum, hw₂_sum, one_mul]
  ring

/-- Antitonicity (monotone decrease) of `lam ↦ particleTiltSecondMoment w_prior e lam`:
larger tilt multipliers `lam` concentrate mass closer to the origin and reduce the second moment.
-/
theorem antitone_particleTiltSecondMoment {w_prior : Fin N → ℝ}
    (hw_prior : MeasureTheory.IsWeightVec w_prior) (e : Fin N → E) :
    Antitone (particleTiltSecondMoment w_prior e) := by
  intro lam₁ lam₂ hlam
  have hnn : 0 ≤ ∑ i, ∑ j, (‖e i‖ ^ 2 - ‖e j‖ ^ 2) *
      (particleTiltWeights w_prior e lam₁ i * particleTiltWeights w_prior e lam₂ j -
        particleTiltWeights w_prior e lam₂ i * particleTiltWeights w_prior e lam₁ j) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      particleTilt_cross_term_nonneg hw_prior e hlam i j
  rw [particleTilt_double_sum_identity hw_prior e lam₁ lam₂] at hnn
  linarith

/-- Exact discrete KL Pythagorean identity for `particleTiltWeights w_prior e lam`. -/
theorem particleKL_eq_particleKL_tilt_add {w_prior w : Fin N → ℝ}
    (hw_prior : MeasureTheory.IsWeightVec w_prior) (hw : MeasureTheory.IsWeightVec w)
    (hac : ∀ i, w_prior i = 0 → w i = 0) (e : Fin N → E) (lam : ℝ) :
    particleKL w w_prior =
      particleKL (particleTiltWeights w_prior e lam) w_prior +
        particleKL w (particleTiltWeights w_prior e lam) +
        lam * (particleTiltSecondMoment w_prior e lam - ∑ i, w i * ‖e i‖ ^ 2) := by
  set w_opt := particleTiltWeights w_prior e lam
  set Z := ∑ ℓ, w_prior ℓ * Real.exp (-lam * ‖e ℓ‖ ^ 2)
  have hZ : 0 < Z := sum_mul_exp_neg_mul_norm_sq_pos hw_prior e lam
  have hZ_sum : ∑ ℓ, w_prior ℓ * Real.exp (-lam * ‖e ℓ‖ ^ 2) = Z := rfl
  have hw_opt_vec : MeasureTheory.IsWeightVec w_opt :=
    isWeightVec_particleTiltWeights hw_prior e lam
  have hac_opt : ∀ i, w_prior i = 0 → w_opt i = 0 :=
    fun i hi ↦ particleTiltWeights_eq_zero_of_prior_eq_zero w_prior e lam hi
  have h_gen : ∀ u : Fin N → ℝ, MeasureTheory.IsWeightVec u →
      (∀ i, w_prior i = 0 → u i = 0) →
      particleKL u w_prior =
        particleKL u w_opt - lam * (∑ i, u i * ‖e i‖ ^ 2) - Real.log Z := by
    intro u hu hu_ac
    rw [particleKL_def, particleKL_def]
    have hterm : ∀ i : Fin N,
        u i * Real.log (u i / w_prior i) =
          u i * Real.log (u i / w_opt i) - lam * (u i * ‖e i‖ ^ 2) - u i * Real.log Z := by
      intro i
      rcases eq_or_lt_of_le (hw_prior.nonneg i) with hwi | hwi
      · simp [hu_ac i hwi.symm]
      · rcases eq_or_lt_of_le (hu.nonneg i) with hui | hui
        · simp [← hui]
        · have hwopt_pos : 0 < w_opt i := by
            simp only [w_opt, particleTiltWeights_apply]
            exact div_pos (mul_pos hwi (Real.exp_pos _)) hZ
          have hdiv_eq : u i / w_prior i =
              (u i / w_opt i) * (Real.exp (-lam * ‖e i‖ ^ 2) / Z) := by
            change u i / w_prior i =
              (u i / particleTiltWeights w_prior e lam i) * (Real.exp (-lam * ‖e i‖ ^ 2) / Z)
            rw [particleTiltWeights_apply, hZ_sum]
            field_simp [hwi.ne', hZ.ne']
          rw [hdiv_eq, Real.log_mul (div_pos hui hwopt_pos).ne' (div_pos (Real.exp_pos _) hZ).ne',
            Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
          ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hu.sum_eq_one,
      one_mul]
  have h1 := h_gen w hw hac
  have h2 := h_gen w_opt hw_opt_vec hac_opt
  rw [(particleKL_eq_zero_iff hw_opt_vec hw_opt_vec (fun _ h ↦ h)).mpr rfl] at h2
  rw [h1, h2, particleTiltSecondMoment_def]
  ring

/-- **Optimality of closed-form exponential-tilt particle weights.** For any probability weight
vector `w_prior`, `lam ≥ 0`, and `ε : ℝ`, if `particleTiltWeights w_prior e lam` is feasible
(`particleTiltSecondMoment w_prior e lam ≤ ε ^ 2`) and satisfies complementary slackness
(`lam * (particleTiltSecondMoment w_prior e lam - ε ^ 2) = 0`), then it solves
`IsParticleMaxEntWeights` for the second-moment discrepancy around `0`. -/
theorem particleTiltWeights_isParticleMaxEntWeights {w_prior : Fin N → ℝ}
    (hw_prior : MeasureTheory.IsWeightVec w_prior) (e : Fin N → E) {lam ε : ℝ}
    (hlam : 0 ≤ lam) (h_feas : particleTiltSecondMoment w_prior e lam ≤ ε ^ 2)
    (h_comp : lam * (particleTiltSecondMoment w_prior e lam - ε ^ 2) = 0) :
    IsParticleMaxEntWeights (fun w _ ↦ ∑ i, w i * ‖e i‖ ^ 2) w_prior
      (fun _ : Fin 1 ↦ (1 : ℝ)) (ε ^ 2) (particleTiltWeights w_prior e lam) := by
  have hw_opt := isWeightVec_particleTiltWeights hw_prior e lam
  have hac_opt : ∀ i, w_prior i = 0 → particleTiltWeights w_prior e lam i = 0 :=
    fun i hi ↦ particleTiltWeights_eq_zero_of_prior_eq_zero w_prior e lam hi
  refine ⟨hw_opt, hac_opt, h_feas, fun w hw hac h_feas_w ↦ ?_⟩
  have hid := particleKL_eq_particleKL_tilt_add hw_prior hw hac e lam
  have hkl_nn : 0 ≤ particleKL w (particleTiltWeights w_prior e lam) :=
    particleKL_nonneg hw hw_opt (particleTiltWeights_eq_zero_imp hw_prior e lam hac)
  have hslack : 0 ≤ lam * (particleTiltSecondMoment w_prior e lam - ∑ i, w i * ‖e i‖ ^ 2) := by
    have hmul : lam * ∑ i, w i * ‖e i‖ ^ 2 ≤ lam * ε ^ 2 :=
      mul_le_mul_of_nonneg_left h_feas_w hlam
    linarith [h_comp]
  linarith

/-- Uniqueness of the discrete maximum-entropy weight vector under second-moment constraints:
under the hypotheses of `particleTiltWeights_isParticleMaxEntWeights`, any solution `w` equals
`particleTiltWeights w_prior e lam`. -/
theorem eq_particleTiltWeights_of_isParticleMaxEntWeights {w_prior w : Fin N → ℝ}
    (hw_prior : MeasureTheory.IsWeightVec w_prior) (e : Fin N → E) {lam ε : ℝ}
    (hlam : 0 ≤ lam) (h_feas : particleTiltSecondMoment w_prior e lam ≤ ε ^ 2)
    (h_comp : lam * (particleTiltSecondMoment w_prior e lam - ε ^ 2) = 0)
    (hw_sol : IsParticleMaxEntWeights (fun w _ ↦ ∑ i, w i * ‖e i‖ ^ 2) w_prior
      (fun _ : Fin 1 ↦ (1 : ℝ)) (ε ^ 2) w) :
    w = particleTiltWeights w_prior e lam := by
  have h_opt := particleTiltWeights_isParticleMaxEntWeights hw_prior e hlam h_feas h_comp
  obtain ⟨hw_vec, hac, h_feas_w, h_min_w⟩ := hw_sol
  obtain ⟨hw_opt, hac_opt, h_feas_opt, h_min_opt⟩ := h_opt
  have h_eq : particleKL w w_prior = particleKL (particleTiltWeights w_prior e lam) w_prior :=
    le_antisymm (h_min_w _ hw_opt hac_opt h_feas_opt) (h_min_opt _ hw_vec hac h_feas_w)
  have hid := particleKL_eq_particleKL_tilt_add hw_prior hw_vec hac e lam
  have hac_to_opt := particleTiltWeights_eq_zero_imp hw_prior e lam hac
  have hkl_nn : 0 ≤ particleKL w (particleTiltWeights w_prior e lam) :=
    particleKL_nonneg hw_vec hw_opt hac_to_opt
  have hslack : 0 ≤ lam * (particleTiltSecondMoment w_prior e lam - ∑ i, w i * ‖e i‖ ^ 2) := by
    have hmul : lam * ∑ i, w i * ‖e i‖ ^ 2 ≤ lam * ε ^ 2 :=
      mul_le_mul_of_nonneg_left h_feas_w hlam
    linarith [h_comp]
  have hkl0 : particleKL w (particleTiltWeights w_prior e lam) = 0 := by linarith
  exact (particleKL_eq_zero_iff hw_vec hw_opt hac_to_opt).mp hkl0

/-- Inactive regime for particle multiplier selection: when the prior second moment already
satisfies `∑ i, w_prior i * ‖e i‖ ^ 2 ≤ ε ^ 2`, `lam = 0` yields `particleTiltWeights w_prior e 0 =
w_prior` as the unique solution to `IsParticleMaxEntWeights`. -/
theorem exists_particleTilt_multiplier_inactive {w_prior : Fin N → ℝ}
    (hw_prior : MeasureTheory.IsWeightVec w_prior) (e : Fin N → E) {ε : ℝ}
    (h_prior_feas : ∑ i, w_prior i * ‖e i‖ ^ 2 ≤ ε ^ 2) :
    particleTiltWeights w_prior e 0 = w_prior ∧
      IsParticleMaxEntWeights (fun w _ ↦ ∑ i, w i * ‖e i‖ ^ 2) w_prior
        (fun _ : Fin 1 ↦ (1 : ℝ)) (ε ^ 2) (particleTiltWeights w_prior e 0) ∧
      (∀ w, IsParticleMaxEntWeights (fun w _ ↦ ∑ i, w i * ‖e i‖ ^ 2) w_prior
        (fun _ : Fin 1 ↦ (1 : ℝ)) (ε ^ 2) w → w = particleTiltWeights w_prior e 0) := by
  have h_feas : particleTiltSecondMoment w_prior e 0 ≤ ε ^ 2 := by
    simpa [particleTiltSecondMoment_zero hw_prior] using h_prior_feas
  exact ⟨particleTiltWeights_zero hw_prior e,
    particleTiltWeights_isParticleMaxEntWeights hw_prior e le_rfl h_feas (by simp),
    fun w hw ↦ eq_particleTiltWeights_of_isParticleMaxEntWeights hw_prior e le_rfl h_feas
      (by simp) hw⟩

private lemma particleTiltSecondMoment_upper_bound {w_prior : Fin N → ℝ}
    (hw_prior : MeasureTheory.IsWeightVec w_prior) (e : Fin N → E) {i₀ : Fin N}
    (hi₀ : 0 < w_prior i₀) {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 ≤ lam) :
    particleTiltSecondMoment w_prior e lam ≤
      ‖e i₀‖ ^ 2 + δ / 2 + ((∑ j, ‖e j‖ ^ 2) / w_prior i₀) * Real.exp (-lam * (δ / 2)) := by
  classical
  set w_lam := particleTiltWeights w_prior e lam
  have hw_lam : MeasureTheory.IsWeightVec w_lam := isWeightVec_particleTiltWeights hw_prior e lam
  set M : ℝ := ∑ j, ‖e j‖ ^ 2
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ sq_nonneg ‖e j‖
  have h_norm_le_M : ∀ i : Fin N, ‖e i‖ ^ 2 ≤ M :=
    fun i ↦ Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖e j‖) (Finset.mem_univ i)
  have h_shift : particleTiltSecondMoment w_prior e lam =
      ‖e i₀‖ ^ 2 + ∑ i, w_lam i * (‖e i‖ ^ 2 - ‖e i₀‖ ^ 2) := by
    rw [particleTiltSecondMoment_def]
    have hsplit : ∑ i, w_lam i * ‖e i‖ ^ 2 =
        (∑ i, w_lam i) * ‖e i₀‖ ^ 2 + ∑ i, w_lam i * (‖e i‖ ^ 2 - ‖e i₀‖ ^ 2) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsplit, hw_lam.sum_eq_one, one_mul]
  let S₁ : Finset (Fin N) := Finset.univ.filter (fun i ↦ ‖e i‖ ^ 2 - ‖e i₀‖ ^ 2 ≤ δ / 2)
  let S₂ : Finset (Fin N) := Finset.univ.filter (fun i ↦ ¬ (‖e i‖ ^ 2 - ‖e i₀‖ ^ 2 ≤ δ / 2))
  have hsum_split : ∑ i, w_lam i * (‖e i‖ ^ 2 - ‖e i₀‖ ^ 2) =
      (∑ i ∈ S₁, w_lam i * (‖e i‖ ^ 2 - ‖e i₀‖ ^ 2)) +
        (∑ i ∈ S₂, w_lam i * (‖e i‖ ^ 2 - ‖e i₀‖ ^ 2)) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i ↦ ‖e i‖ ^ 2 - ‖e i₀‖ ^ 2 ≤ δ / 2) _).symm
  have h_sub_bound : ∀ {u_lhs u_rhs : Fin N → ℝ}, MeasureTheory.IsWeightVec u_rhs →
      ∀ {S : Finset (Fin N)} {c : ℝ}, 0 ≤ c →
      (∀ i ∈ S, u_lhs i * (‖e i‖ ^ 2 - ‖e i₀‖ ^ 2) ≤ u_rhs i * c) →
      ∑ i ∈ S, u_lhs i * (‖e i‖ ^ 2 - ‖e i₀‖ ^ 2) ≤ c := by
    intro u_lhs u_rhs hu S c hc hpt
    calc
      ∑ i ∈ S, u_lhs i * (‖e i‖ ^ 2 - ‖e i₀‖ ^ 2) ≤ ∑ i ∈ S, u_rhs i * c := Finset.sum_le_sum hpt
      _ ≤ ∑ i : Fin N, u_rhs i * c := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ S) fun i _ _ ↦ mul_nonneg (hu.nonneg i) hc
      _ = (∑ i, u_rhs i) * c := (Finset.sum_mul _ _ _).symm
      _ = c := by rw [hu.sum_eq_one, one_mul]
  have hS₁ : ∑ i ∈ S₁, w_lam i * (‖e i‖ ^ 2 - ‖e i₀‖ ^ 2) ≤ δ / 2 :=
    h_sub_bound hw_lam (by linarith) fun i hi ↦
      mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hi).2 (hw_lam.nonneg i)
  have hZ_lower : w_prior i₀ * Real.exp (-lam * ‖e i₀‖ ^ 2) ≤
      ∑ ℓ, w_prior ℓ * Real.exp (-lam * ‖e ℓ‖ ^ 2) :=
    Finset.single_le_sum (f := fun ℓ ↦ w_prior ℓ * Real.exp (-lam * ‖e ℓ‖ ^ 2))
      (fun ℓ _ ↦ mul_nonneg (hw_prior.nonneg ℓ) (Real.exp_pos _).le) (Finset.mem_univ i₀)
  have hden₀_pos : 0 < w_prior i₀ * Real.exp (-lam * ‖e i₀‖ ^ 2) := mul_pos hi₀ (Real.exp_pos _)
  have hS₂ : ∑ i ∈ S₂, w_lam i * (‖e i‖ ^ 2 - ‖e i₀‖ ^ 2) ≤
      (M / w_prior i₀) * Real.exp (-lam * (δ / 2)) := by
    refine h_sub_bound hw_prior (c := (M / w_prior i₀) * Real.exp (-lam * (δ / 2)))
      (mul_nonneg (div_nonneg hM_nn hi₀.le) (Real.exp_pos _).le) fun i hi ↦ ?_
    have hgt : δ / 2 < ‖e i‖ ^ 2 - ‖e i₀‖ ^ 2 := not_le.mp (Finset.mem_filter.mp hi).2
    have hdiff_nn : 0 ≤ ‖e i‖ ^ 2 - ‖e i₀‖ ^ 2 := by linarith
    have hdiff_le : ‖e i‖ ^ 2 - ‖e i₀‖ ^ 2 ≤ M := by linarith [h_norm_le_M i, sq_nonneg ‖e i₀‖]
    have hw_le : w_lam i ≤ (w_prior i / w_prior i₀) * Real.exp (-lam * (δ / 2)) := by
      calc
        w_lam i ≤ (w_prior i * Real.exp (-lam * ‖e i‖ ^ 2)) /
            (w_prior i₀ * Real.exp (-lam * ‖e i₀‖ ^ 2)) :=
          div_le_div_of_nonneg_left (mul_nonneg (hw_prior.nonneg i) (Real.exp_pos _).le)
            hden₀_pos hZ_lower
        _ = (w_prior i / w_prior i₀) * Real.exp (-lam * (‖e i‖ ^ 2 - ‖e i₀‖ ^ 2)) := by
          have hexp_eq : Real.exp (-lam * ‖e i‖ ^ 2) / Real.exp (-lam * ‖e i₀‖ ^ 2) =
              Real.exp (-lam * (‖e i‖ ^ 2 - ‖e i₀‖ ^ 2)) := by
            rw [← Real.exp_sub]; congr 1; ring
          rw [← hexp_eq]; ring
        _ ≤ (w_prior i / w_prior i₀) * Real.exp (-lam * (δ / 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
            (div_nonneg (hw_prior.nonneg i) hi₀.le)
    calc
      w_lam i * (‖e i‖ ^ 2 - ‖e i₀‖ ^ 2)
          ≤ ((w_prior i / w_prior i₀) * Real.exp (-lam * (δ / 2))) * M :=
            mul_le_mul hw_le hdiff_le hdiff_nn
              (mul_nonneg (div_nonneg (hw_prior.nonneg i) hi₀.le) (Real.exp_pos _).le)
      _ = w_prior i * ((M / w_prior i₀) * Real.exp (-lam * (δ / 2))) := by ring
  linarith

/-- **Existence and uniqueness of the positive Lagrange multiplier via Intermediate Value Theorem.**
When the prior second moment exceeds `ε ^ 2` (`ε ^ 2 < ∑ i, w_prior i * ‖e i‖ ^ 2`) and at least
one positively-weighted particle lies strictly inside the accuracy ball (`0 < w_prior i₀` and
`‖e i₀‖ ^ 2 < ε ^ 2`), there exists a unique `lam > 0` satisfying
`particleTiltSecondMoment w_prior e lam = ε ^ 2`. -/
theorem existsUnique_particleTilt_multiplier_active {w_prior : Fin N → ℝ}
    (hw_prior : MeasureTheory.IsWeightVec w_prior) (e : Fin N → E) {ε : ℝ}
    {i₀ : Fin N} (hi₀ : 0 < w_prior i₀) (he₀ : ‖e i₀‖ ^ 2 < ε ^ 2)
    (h_exceed : ε ^ 2 < ∑ i, w_prior i * ‖e i‖ ^ 2) :
    ∃! lam : ℝ, 0 < lam ∧ particleTiltSecondMoment w_prior e lam = ε ^ 2 := by
  set δ : ℝ := ε ^ 2 - ‖e i₀‖ ^ 2
  have hδ : 0 < δ := sub_pos.mpr he₀
  set M : ℝ := ∑ j, ‖e j‖ ^ 2
  have hM_pos : 0 < M := by
    have hle : ∑ i, w_prior i * ‖e i‖ ^ 2 ≤ M := Finset.sum_le_sum fun i _ ↦ by
      simpa using mul_le_mul_of_nonneg_right (hw_prior.le_one i) (sq_nonneg ‖e i‖)
    linarith [sq_nonneg ε]
  set C : ℝ := 2 * M / (w_prior i₀ * δ)
  have hC_pos : 0 < C := by positivity
  set B : ℝ := (2 / δ) * Real.log (C + 1) + 1
  have hlog_nn : 0 ≤ Real.log (C + 1) := Real.log_nonneg (by linarith)
  have hB_pos : 0 < B := by positivity
  have hB_bound : particleTiltSecondMoment w_prior e B ≤ ε ^ 2 := by
    have hub := particleTiltSecondMoment_upper_bound hw_prior e hi₀ hδ hB_pos.le
    have harg : -B * (δ / 2) ≤ -Real.log (C + 1) := by
      have hid : B * (δ / 2) = Real.log (C + 1) + δ / 2 := by
        dsimp only [B]; field_simp [hδ.ne']
      linarith
    have hexp_le : Real.exp (-B * (δ / 2)) ≤ C⁻¹ := by
      calc
        Real.exp (-B * (δ / 2)) ≤ Real.exp (-Real.log (C + 1)) := Real.exp_le_exp.mpr harg
        _ = (C + 1)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by linarith)]
        _ ≤ C⁻¹ := inv_anti₀ hC_pos (by linarith)
    have hC_inv : (M / w_prior i₀) * C⁻¹ = δ / 2 := by
      dsimp only [C]; field_simp [hi₀.ne', hδ.ne', hM_pos.ne']
    have hsecond : (M / w_prior i₀) * Real.exp (-B * (δ / 2)) ≤ δ / 2 :=
      (mul_le_mul_of_nonneg_left hexp_le (div_nonneg hM_pos.le hi₀.le)).trans_eq hC_inv
    have htarget : ‖e i₀‖ ^ 2 + δ / 2 + δ / 2 = ε ^ 2 := by dsimp only [δ]; ring
    linarith
  have h0_val : particleTiltSecondMoment w_prior e 0 = ∑ i, w_prior i * ‖e i‖ ^ 2 :=
    particleTiltSecondMoment_zero hw_prior e
  obtain ⟨lam, hlam_mem, hlam_eq⟩ := intermediate_value_Icc' hB_pos.le
    (continuous_particleTiltSecondMoment hw_prior e).continuousOn ⟨hB_bound, h0_val ▸ h_exceed.le⟩
  have hlam_pos : 0 < lam := by
    rcases eq_or_lt_of_le hlam_mem.1 with h0 | hpos
    · exfalso; rw [← h0, h0_val] at hlam_eq; linarith
    · exact hpos
  refine ⟨lam, ⟨hlam_pos, hlam_eq⟩, fun lam' ⟨_, hlam'_eq⟩ ↦ ?_⟩
  have hj₀_ex : ∃ j₀ : Fin N, 0 < w_prior j₀ ∧ ε ^ 2 < ‖e j₀‖ ^ 2 := by
    by_contra hall
    push Not at hall
    have hsum_le : ∑ i, w_prior i * ‖e i‖ ^ 2 ≤ ε ^ 2 := by
      calc
        ∑ i, w_prior i * ‖e i‖ ^ 2 ≤ ∑ i, w_prior i * ε ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rcases eq_or_lt_of_le (hw_prior.nonneg i) with hwi | hwi
          · simp [← hwi]
          · exact mul_le_mul_of_nonneg_left (hall i hwi) hwi.le
        _ = (∑ i, w_prior i) * ε ^ 2 := (Finset.sum_mul _ _ _).symm
        _ = ε ^ 2 := by rw [hw_prior.sum_eq_one, one_mul]
    linarith
  obtain ⟨j₀, hj₀, hej₀⟩ := hj₀_ex
  have h_strict : ∀ a b : ℝ, a < b →
      particleTiltSecondMoment w_prior e b < particleTiltSecondMoment w_prior e a := by
    intro a b hab
    have hsingle : 0 < (‖e i₀‖ ^ 2 - ‖e j₀‖ ^ 2) *
        (particleTiltWeights w_prior e a i₀ * particleTiltWeights w_prior e b j₀ -
          particleTiltWeights w_prior e b i₀ * particleTiltWeights w_prior e a j₀) := by
      set Za := ∑ ℓ, w_prior ℓ * Real.exp (-a * ‖e ℓ‖ ^ 2)
      set Zb := ∑ ℓ, w_prior ℓ * Real.exp (-b * ‖e ℓ‖ ^ 2)
      have hZa : 0 < Za := sum_mul_exp_neg_mul_norm_sq_pos hw_prior e a
      have hZb : 0 < Zb := sum_mul_exp_neg_mul_norm_sq_pos hw_prior e b
      have hdiff : particleTiltWeights w_prior e a i₀ * particleTiltWeights w_prior e b j₀ -
          particleTiltWeights w_prior e b i₀ * particleTiltWeights w_prior e a j₀ =
        (w_prior i₀ * w_prior j₀ / (Za * Zb)) *
          (Real.exp (-a * ‖e i₀‖ ^ 2 + -b * ‖e j₀‖ ^ 2) -
            Real.exp (-b * ‖e i₀‖ ^ 2 + -a * ‖e j₀‖ ^ 2)) := by
        simp only [particleTiltWeights_apply, Za, Zb, Real.exp_add]
        field_simp [hZa.ne', hZb.ne']
      rw [hdiff]
      have h1 : ‖e i₀‖ ^ 2 - ‖e j₀‖ ^ 2 < 0 := by linarith
      have hc : 0 < w_prior i₀ * w_prior j₀ / (Za * Zb) :=
        div_pos (mul_pos hi₀ hj₀) (mul_pos hZa hZb)
      have hexp_lt : -a * ‖e i₀‖ ^ 2 + -b * ‖e j₀‖ ^ 2 <
          -b * ‖e i₀‖ ^ 2 + -a * ‖e j₀‖ ^ 2 := by nlinarith [sub_pos.mpr hab, h1]
      exact mul_pos_of_neg_of_neg h1
        (mul_neg_of_pos_of_neg hc (sub_neg.mpr (Real.exp_lt_exp.mpr hexp_lt)))
    have hinner : 0 < ∑ j, (‖e i₀‖ ^ 2 - ‖e j‖ ^ 2) *
        (particleTiltWeights w_prior e a i₀ * particleTiltWeights w_prior e b j -
          particleTiltWeights w_prior e b i₀ * particleTiltWeights w_prior e a j) :=
      lt_of_lt_of_le hsingle (Finset.single_le_sum
        (fun j _ ↦ particleTilt_cross_term_nonneg hw_prior e hab.le i₀ j) (Finset.mem_univ j₀))
    have hdouble : 0 < ∑ i, ∑ j, (‖e i‖ ^ 2 - ‖e j‖ ^ 2) *
        (particleTiltWeights w_prior e a i * particleTiltWeights w_prior e b j -
          particleTiltWeights w_prior e b i * particleTiltWeights w_prior e a j) :=
      lt_of_lt_of_le hinner (Finset.single_le_sum
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          particleTilt_cross_term_nonneg hw_prior e hab.le i j) (Finset.mem_univ i₀))
    rw [particleTilt_double_sum_identity hw_prior e a b] at hdouble
    linarith
  rcases lt_trichotomy lam' lam with hlt | rfl | hgt
  · linarith [h_strict lam' lam hlt]
  · rfl
  · linarith [h_strict lam lam' hgt]

/-- **Lagrange multiplier existence and particle synthesis theorem.** Given `IsWeightVec w_prior`
and `0 ≤ ε`:
1. If `∑ i, w_prior i * ‖e i‖ ^ 2 ≤ ε ^ 2`, then `lam = 0` yields `particleTiltWeights w_prior e 0 =
   w_prior` and uniquely solves `IsParticleMaxEntWeights`.
2. If `ε ^ 2 < ∑ i, w_prior i * ‖e i‖ ^ 2` and there exists `i₀` with `0 < w_prior i₀` and
   `‖e i₀‖ ^ 2 < ε ^ 2`, then there exists a unique `lam > 0` with
   `particleTiltSecondMoment w_prior e lam = ε ^ 2`, and `particleTiltWeights w_prior e lam` is
   the unique solution to `IsParticleMaxEntWeights`. -/
theorem exists_particleTilt_multiplier {w_prior : Fin N → ℝ}
    (hw_prior : MeasureTheory.IsWeightVec w_prior) (e : Fin N → E) {ε : ℝ} (hε : 0 ≤ ε) :
    (∑ i, w_prior i * ‖e i‖ ^ 2 ≤ ε ^ 2 →
      particleTiltWeights w_prior e 0 = w_prior ∧
        IsParticleMaxEntWeights (fun w _ ↦ ∑ i, w i * ‖e i‖ ^ 2) w_prior
          (fun _ : Fin 1 ↦ (1 : ℝ)) (ε ^ 2) (particleTiltWeights w_prior e 0) ∧
        (∀ w, IsParticleMaxEntWeights (fun w _ ↦ ∑ i, w i * ‖e i‖ ^ 2) w_prior
          (fun _ : Fin 1 ↦ (1 : ℝ)) (ε ^ 2) w → w = particleTiltWeights w_prior e 0)) ∧
      ((∃ i₀, 0 < w_prior i₀ ∧ ‖e i₀‖ ^ 2 < ε ^ 2) →
        ε ^ 2 < ∑ i, w_prior i * ‖e i‖ ^ 2 →
        ∃ lam > 0, particleTiltSecondMoment w_prior e lam = ε ^ 2 ∧
          IsParticleMaxEntWeights (fun w _ ↦ ∑ i, w i * ‖e i‖ ^ 2) w_prior
            (fun _ : Fin 1 ↦ (1 : ℝ)) (ε ^ 2) (particleTiltWeights w_prior e lam) ∧
          (∀ w, IsParticleMaxEntWeights (fun w _ ↦ ∑ i, w i * ‖e i‖ ^ 2) w_prior
            (fun _ : Fin 1 ↦ (1 : ℝ)) (ε ^ 2) w → w = particleTiltWeights w_prior e lam)) := by
  have _ := hε
  refine ⟨fun h_inact ↦ exists_particleTilt_multiplier_inactive hw_prior e h_inact, ?_⟩
  rintro ⟨i₀, hi₀, he₀⟩ h_act
  obtain ⟨lam, ⟨hlam_pos, hlam_eq⟩, _⟩ :=
    existsUnique_particleTilt_multiplier_active hw_prior e hi₀ he₀ h_act
  exact ⟨lam, hlam_pos, hlam_eq,
    particleTiltWeights_isParticleMaxEntWeights hw_prior e hlam_pos.le hlam_eq.le
      (by simp [hlam_eq]),
    fun w hw ↦ eq_particleTiltWeights_of_isParticleMaxEntWeights hw_prior e hlam_pos.le
      hlam_eq.le (by simp [hlam_eq]) hw⟩

end ParticleTilt

/-! ### 4. Gaussian prior Kalman-like update -/

section GaussianKalmanUpdate

private lemma withDensity_const_mul_eq_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : α → ℝ≥0∞) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hp₁ : IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal c₁ * g x)))
    (hp₂ : IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal c₂ * g x))) :
    ENNReal.ofReal c₁ = ENNReal.ofReal c₂ ∧
      μ.withDensity (fun x ↦ ENNReal.ofReal c₁ * g x) =
        μ.withDensity (fun x ↦ ENNReal.ofReal c₂ * g x) := by
  set I : ℝ≥0∞ := ∫⁻ x, g x ∂μ
  have h1 : ENNReal.ofReal c₁ * I = 1 := by
    have hu := hp₁.measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hu
    exact hu
  have h2 : ENNReal.ofReal c₂ * I = 1 := by
    have hu := hp₂.measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hu
    exact hu
  have hc₁_ne_zero : ENNReal.ofReal c₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hc₁).ne'
  have hI_ne_top : I ≠ ⊤ := by
    intro htop; rw [htop, ENNReal.mul_top hc₁_ne_zero] at h1; exact ENNReal.top_ne_one h1
  have hI_ne_zero : I ≠ 0 := by
    intro hzero; rw [hzero, mul_zero] at h1; exact zero_ne_one h1
  have hc_eq : ENNReal.ofReal c₁ = ENNReal.ofReal c₂ :=
    (ENNReal.mul_left_inj hI_ne_zero hI_ne_top).mp (h1.trans h2.symm)
  exact ⟨hc_eq, by rw [hc_eq]⟩

private lemma gaussianReal_quadTilt_densities {v : ℝ≥0} (hv : v ≠ 0) {lam : ℝ} (hlam : 0 ≤ lam) :
    let v_post : ℝ≥0 := ⟨(v : ℝ) / (1 + 2 * lam * (v : ℝ)), by positivity⟩
    let c₁ : ℝ := (√(2 * Real.pi * (v : ℝ)))⁻¹ /
      quadTiltPartition (ProbabilityTheory.gaussianReal 0 v) lam
    let c₂ : ℝ := (√(2 * Real.pi * (v_post : ℝ)))⁻¹
    ENNReal.ofReal c₁ = ENNReal.ofReal c₂ ∧
      quadTiltPosterior (ProbabilityTheory.gaussianReal 0 v) lam =
        ProbabilityTheory.gaussianReal 0 v_post := by
  intro v_post c₁ c₂
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hdenom_pos : 0 < 1 + 2 * lam * (v : ℝ) := by positivity
  have hv_post_pos : (0 : ℝ) < v_post := by
    change 0 < (v : ℝ) / (1 + 2 * lam * (v : ℝ)); positivity
  have hv_post : v_post ≠ 0 := NNReal.coe_ne_zero.mp hv_post_pos.ne'
  have hZ : 0 < quadTiltPartition (ProbabilityTheory.gaussianReal 0 v) lam :=
    quadTiltPartition_pos (ProbabilityTheory.gaussianReal 0 v) hlam
  set g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-(x - 0) ^ 2 / (2 * (v_post : ℝ))))
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; positivity
  have hc₂ : 0 < c₂ := by dsimp only [c₂]; positivity
  have h_tilt_eq : quadTiltPosterior (ProbabilityTheory.gaussianReal 0 v) lam =
      volume.withDensity (fun x ↦ ENNReal.ofReal c₁ * g x) := by
    rw [quadTiltPosterior_def, gaussianReal_of_var_ne_zero 0 hv,
      TauCeti.tilted_withDensity (measurable_gaussianPDF 0 v).aemeasurable
        (measurable_quad_norm_sq.const_mul (-lam)).aemeasurable,
      ← gaussianReal_of_var_ne_zero 0 hv]
    change volume.withDensity _ = volume.withDensity (fun x ↦ ENNReal.ofReal c₁ * g x)
    congr 1 with x
    rw [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 v x),
      ← ENNReal.ofReal_mul hc₁.le]
    congr 1
    rw [gaussianPDFReal_def, ← quadTiltPartition_def]
    dsimp only [c₁, g]
    have hnorm : ‖x‖ ^ 2 = x ^ 2 := by simp
    have hv_post_coe : (v_post : ℝ) = (v : ℝ) / (1 + 2 * lam * (v : ℝ)) := rfl
    have hexp_eq : -(x - 0) ^ 2 / (2 * (v : ℝ)) + -lam * x ^ 2 =
        -(x - 0) ^ 2 / (2 * (v_post : ℝ)) := by
      rw [hv_post_coe]; field_simp [hv_pos.ne', hdenom_pos.ne']; ring
    rw [hnorm, ← hexp_eq, Real.exp_add]
    ring
  have h_post_eq : ProbabilityTheory.gaussianReal 0 v_post =
      volume.withDensity (fun x ↦ ENNReal.ofReal c₂ * g x) := by
    rw [gaussianReal_of_var_ne_zero 0 hv_post]
    congr 1 with x
    rw [gaussianPDF, gaussianPDFReal_def, ← ENNReal.ofReal_mul hc₂.le]
  have hp₁ : IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal c₁ * g x)) := by
    rw [← h_tilt_eq]
    exact isProbabilityMeasure_quadTiltPosterior (ProbabilityTheory.gaussianReal 0 v) hlam
  have hp₂ : IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal c₂ * g x)) := by
    rw [← h_post_eq]; infer_instance
  obtain ⟨hc_eq, hmeas_eq⟩ :=
    withDensity_const_mul_eq_of_isProbabilityMeasure volume g hc₁ hp₁ hp₂
  exact ⟨hc_eq, h_tilt_eq.trans (hmeas_eq.trans h_post_eq.symm)⟩

/-- **Univariate Gaussian Kalman-like update.** Tilting a centered Gaussian prior
`gaussianReal 0 v` by `-lam * ‖x‖ ^ 2` (`0 ≤ lam`) produces the centered Gaussian posterior
`gaussianReal 0 ⟨v / (1 + 2 * lam * v), _⟩`, including the degenerate point-mass case `v = 0`. -/
theorem quadTiltPosterior_gaussianReal (v : ℝ≥0) {lam : ℝ} (hlam : 0 ≤ lam) :
    quadTiltPosterior (ProbabilityTheory.gaussianReal 0 v) lam =
      ProbabilityTheory.gaussianReal 0
        ⟨(v : ℝ) / (1 + 2 * lam * (v : ℝ)), by positivity⟩ := by
  rcases eq_or_ne v 0 with rfl | hv
  · have hv0 : (⟨(0 : ℝ) / (1 + 2 * lam * (0 : ℝ)), by positivity⟩ : ℝ≥0) = 0 := by
      ext; simp
    refine (congrArg (fun u : ℝ≥0 ↦
      quadTiltPosterior (ProbabilityTheory.gaussianReal 0 0) lam =
        ProbabilityTheory.gaussianReal 0 u) hv0).mpr ?_
    rw [gaussianReal_zero_var, quadTiltPosterior_def, TauCeti.tilted_dirac]
    exact (gaussianReal_zero_var 0).symm
  · exact (gaussianReal_quadTilt_densities hv hlam).2

/-- Closed-form partition function for the quadratic exponential tilt of a nondegenerate
univariate Gaussian `gaussianReal 0 v`: `Z(λ) = (1 + 2λv)^(-1/2)`. -/
theorem quadTiltPartition_gaussianReal {v : ℝ≥0} (hv : v ≠ 0) {lam : ℝ} (hlam : 0 ≤ lam) :
    quadTiltPartition (ProbabilityTheory.gaussianReal 0 v) lam =
      (1 + 2 * lam * (v : ℝ)) ^ (-(1 : ℝ) / 2) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hdenom_pos : 0 < 1 + 2 * lam * (v : ℝ) := by positivity
  let v_post : ℝ≥0 := ⟨(v : ℝ) / (1 + 2 * lam * (v : ℝ)), by positivity⟩
  have hv_post_pos : (0 : ℝ) < v_post := by
    change 0 < (v : ℝ) / (1 + 2 * lam * (v : ℝ)); positivity
  set Z : ℝ := quadTiltPartition (ProbabilityTheory.gaussianReal 0 v) lam
  have hZ : 0 < Z := quadTiltPartition_pos (ProbabilityTheory.gaussianReal 0 v) hlam
  have hc₁ : 0 < (√(2 * Real.pi * (v : ℝ)))⁻¹ / Z := by positivity
  have hc₂ : 0 < (√(2 * Real.pi * (v_post : ℝ)))⁻¹ := by positivity
  have hc_eq : (√(2 * Real.pi * (v : ℝ)))⁻¹ / Z = (√(2 * Real.pi * (v_post : ℝ)))⁻¹ :=
    (ENNReal.ofReal_eq_ofReal_iff hc₁.le hc₂.le).mp
      (gaussianReal_quadTilt_densities hv hlam).1
  have hsqrt1 : 0 < √(2 * Real.pi * (v : ℝ)) := by positivity
  have hsqrt2 : 0 < √(2 * Real.pi * (v_post : ℝ)) := by positivity
  have hZ_sqrt : Z = √(2 * Real.pi * (v_post : ℝ)) / √(2 * Real.pi * (v : ℝ)) := by
    have hmul := (div_eq_iff hZ.ne').mp hc_eq
    have hmul' : √(2 * Real.pi * (v_post : ℝ)) * (√(2 * Real.pi * (v : ℝ)))⁻¹ = Z := by
      rw [hmul, ← mul_assoc, mul_inv_cancel₀ hsqrt2.ne', one_mul]
    rw [← hmul', div_eq_mul_inv]
  have hratio : (2 * Real.pi * (v_post : ℝ)) / (2 * Real.pi * (v : ℝ)) =
      (1 + 2 * lam * (v : ℝ))⁻¹ := by
    have hv_post_coe : (v_post : ℝ) = (v : ℝ) / (1 + 2 * lam * (v : ℝ)) := rfl
    rw [hv_post_coe]; field_simp [hv_pos.ne', hdenom_pos.ne']
  rw [hZ_sqrt, ← Real.sqrt_div (by positivity), hratio, Real.sqrt_eq_rpow,
    Real.inv_rpow hdenom_pos.le, ← Real.rpow_neg hdenom_pos.le]
  congr 1; ring

/-- Expected squared norm under the tilted univariate Gaussian posterior equals
`v / (1 + 2 * lam * v)`. -/
theorem integral_norm_sq_quadTiltPosterior_gaussianReal (v : ℝ≥0) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ x, ‖x‖ ^ 2 ∂(quadTiltPosterior (ProbabilityTheory.gaussianReal 0 v) lam) =
      (v : ℝ) / (1 + 2 * lam * (v : ℝ)) := by
  have hnonneg : 0 ≤ (v : ℝ) / (1 + 2 * lam * (v : ℝ)) := by positivity
  let v_post : ℝ≥0 := ⟨(v : ℝ) / (1 + 2 * lam * (v : ℝ)), hnonneg⟩
  have hpost : quadTiltPosterior (ProbabilityTheory.gaussianReal 0 v) lam =
      ProbabilityTheory.gaussianReal 0 v_post := quadTiltPosterior_gaussianReal v hlam
  have hnorm : (fun x : ℝ ↦ ‖x‖ ^ 2) = fun x : ℝ ↦ (x - 0) ^ 2 := by ext x; simp
  have hvar := InformationTheory.integral_sub_sq_eq_variance_add_sq
    (memLp_id_gaussianReal (μ := 0) (v := v_post) 2) 0
  rw [hpost, hnorm, hvar, variance_id_gaussianReal, integral_id_gaussianReal]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rfl

/-- Closed-form KL injection from `gaussianReal 0 v` to `quadTiltPosterior (gaussianReal 0 v) lam`.
-/
theorem klDiv_quadTiltPosterior_gaussianReal {v : ℝ≥0} (hv : v ≠ 0) {lam : ℝ} (hlam : 0 ≤ lam) :
    InformationTheory.klDiv (quadTiltPosterior (ProbabilityTheory.gaussianReal 0 v) lam)
        (ProbabilityTheory.gaussianReal 0 v) =
      ENNReal.ofReal (2⁻¹ * (Real.log (1 + 2 * lam * (v : ℝ)) -
        2 * lam * (v : ℝ) / (1 + 2 * lam * (v : ℝ)))) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hdenom_pos : 0 < 1 + 2 * lam * (v : ℝ) := by positivity
  let v_post : ℝ≥0 := ⟨(v : ℝ) / (1 + 2 * lam * (v : ℝ)), by positivity⟩
  have hv_post : v_post ≠ 0 := by
    apply NNReal.coe_ne_zero.mp
    change (v : ℝ) / (1 + 2 * lam * (v : ℝ)) ≠ 0; positivity
  have hpost : quadTiltPosterior (ProbabilityTheory.gaussianReal 0 v) lam =
      ProbabilityTheory.gaussianReal 0 v_post := quadTiltPosterior_gaussianReal v hlam
  rw [hpost, InformationTheory.klDiv_gaussianReal 0 0 hv_post hv]
  congr 2
  have hv_post_coe : (v_post : ℝ) = (v : ℝ) / (1 + 2 * lam * (v : ℝ)) := rfl
  have hdiv1 : (v : ℝ) / (v_post : ℝ) = 1 + 2 * lam * (v : ℝ) := by
    rw [hv_post_coe]; field_simp [hv_pos.ne', hdenom_pos.ne']
  have hdiv2 : ((v_post : ℝ) + (0 - 0) ^ 2) / (v : ℝ) = 1 / (1 + 2 * lam * (v : ℝ)) := by
    rw [hv_post_coe]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    field_simp [hv_pos.ne', hdenom_pos.ne']
  rw [hdiv1, add_sub_assoc, hdiv2]
  have hsub : 1 / (1 + 2 * lam * (v : ℝ)) - 1 = -(2 * lam * (v : ℝ) / (1 + 2 * lam * (v : ℝ))) := by
    field_simp [hdenom_pos.ne']; ring
  rw [hsub, ← sub_eq_add_neg]

/-- Positive definiteness of the Kalman-like precision matrix `P⁻¹ + (2 * lam) • 1` when
`P.PosDef` and `0 ≤ lam`. -/
theorem posDef_inv_add_smul_one {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosDef) {lam : ℝ} (hlam : 0 ≤ lam) :
    (P⁻¹ + (2 * lam) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  hP.inv.add_posSemidef (Matrix.PosSemidef.one.smul (by positivity))

/-- Positive definiteness of the Kalman-like posterior covariance matrix
`P_post = (P⁻¹ + (2 * lam) • 1)⁻¹`. -/
theorem posDef_kalmanTiltCov {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosDef) {lam : ℝ} (hlam : 0 ≤ lam) :
    (P⁻¹ + (2 * lam) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.PosDef :=
  (posDef_inv_add_smul_one hP hlam).inv

private lemma toEuclideanLin_one_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x = x := by
  ext i
  have hmul : ((1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x).ofLp =
      (1 : Matrix (Fin d) (Fin d) ℝ).mulVec x.ofLp := by
    simpa only [Matrix.toLin'_apply] using
      Matrix.ofLp_toLpLin (p := 2) (q := 2) (1 : Matrix (Fin d) (Fin d) ℝ) x
  change ((1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x).ofLp i = x.ofLp i
  rw [hmul, Matrix.one_mulVec]

private lemma multivariateGaussian_quadTilt_densities {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosDef) {lam : ℝ} (hlam : 0 ≤ lam) :
    let P_post : Matrix (Fin d) (Fin d) ℝ :=
      (P⁻¹ + (2 * lam) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹
    let c₁ : ℝ :=
      ((2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * P.det ^ (-(1 : ℝ) / 2)) /
        quadTiltPartition
          (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) P) lam
    let c₂ : ℝ :=
      (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * P_post.det ^ (-(1 : ℝ) / 2)
    ENNReal.ofReal c₁ = ENNReal.ofReal c₂ ∧
      quadTiltPosterior
          (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) P) lam =
        ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) P_post := by
  intro P_post c₁ c₂
  set Q : Matrix (Fin d) (Fin d) ℝ := P⁻¹ + (2 * lam) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hQ : Q.PosDef := posDef_inv_add_smul_one hP hlam
  have hP_post : P_post.PosDef := hQ.inv
  have hP_post_inv : P_post⁻¹ = Q :=
    Matrix.nonsing_inv_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQ.det_pos.ne')
  have hZ : 0 < quadTiltPartition
      (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) P) lam :=
    quadTiltPartition_pos _ hlam
  have hdetP : 0 < P.det := hP.det_pos
  have hdetPost : 0 < P_post.det := hP_post.det_pos
  set g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (Real.exp (-⟪x - 0, P_post⁻¹.toEuclideanLin (x - 0)⟫ / 2))
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; positivity
  have hc₂ : 0 < c₂ := by dsimp only [c₂]; positivity
  have hquad_eq : ∀ x : EuclideanSpace ℝ (Fin d),
      -⟪x - 0, P⁻¹.toEuclideanLin (x - 0)⟫ / 2 + -lam * ‖x‖ ^ 2 =
        -⟪x - 0, P_post⁻¹.toEuclideanLin (x - 0)⟫ / 2 := by
    intro x
    rw [sub_zero, hP_post_inv]
    dsimp only [Q]
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      toEuclideanLin_one_apply, inner_add_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  have h_tilt_eq : quadTiltPosterior
        (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) P) lam =
      volume.withDensity (fun x ↦ ENNReal.ofReal c₁ * g x) := by
    rw [quadTiltPosterior_def, TauCeti.Probability.multivariateGaussian_eq_withDensity hP 0,
      TauCeti.tilted_withDensity
        (TauCeti.Probability.measurable_multivariateGaussianPDF 0 P).aemeasurable
        (measurable_quad_norm_sq.const_mul (-lam)).aemeasurable,
      ← TauCeti.Probability.multivariateGaussian_eq_withDensity hP 0]
    change volume.withDensity _ = volume.withDensity (fun x ↦ ENNReal.ofReal c₁ * g x)
    congr 1 with x
    rw [TauCeti.Probability.multivariateGaussianPDF_def,
      ← ENNReal.ofReal_mul (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 P x),
      ← ENNReal.ofReal_mul hc₁.le]
    congr 1
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def, ← quadTiltPartition_def]
    dsimp only [c₁, g]
    rw [← hquad_eq x, Real.exp_add]
    ring
  have h_post_eq : ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) P_post =
      volume.withDensity (fun x ↦ ENNReal.ofReal c₂ * g x) := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hP_post 0]
    congr 1 with x
    rw [TauCeti.Probability.multivariateGaussianPDF_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def, ← ENNReal.ofReal_mul hc₂.le]
  have hp₁ : IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal c₁ * g x)) := by
    rw [← h_tilt_eq]; exact isProbabilityMeasure_quadTiltPosterior _ hlam
  have hp₂ : IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal c₂ * g x)) := by
    rw [← h_post_eq]; infer_instance
  obtain ⟨hc_eq, hmeas_eq⟩ :=
    withDensity_const_mul_eq_of_isProbabilityMeasure volume g hc₁ hp₁ hp₂
  exact ⟨hc_eq, h_tilt_eq.trans (hmeas_eq.trans h_post_eq.symm)⟩

/-- **Multivariate Gaussian Kalman-like update.** Tilting a centered multivariate Gaussian prior
`multivariateGaussian 0 P` (`P.PosDef`) on `EuclideanSpace ℝ (Fin d)` by `-lam * ‖x‖ ^ 2`
(`0 ≤ lam`) yields `multivariateGaussian 0 (P⁻¹ + (2 * lam) • 1)⁻¹`. -/
theorem quadTiltPosterior_multivariateGaussian {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosDef) {lam : ℝ} (hlam : 0 ≤ lam) :
    quadTiltPosterior
        (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) P) lam =
      ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        (P⁻¹ + (2 * lam) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ :=
  (multivariateGaussian_quadTilt_densities hP hlam).2

/-- Closed-form partition function for the quadratic exponential tilt of a centered multivariate
Gaussian `multivariateGaussian 0 P` (`P.PosDef`):
`Z(λ) = (det P_post / det P) ^ (1/2)` where `P_post = (P⁻¹ + 2λ I)⁻¹`. -/
theorem quadTiltPartition_multivariateGaussian {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosDef) {lam : ℝ} (hlam : 0 ≤ lam) :
    quadTiltPartition
        (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) P) lam =
      ((P⁻¹ + (2 * lam) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.det / P.det) ^ ((1 : ℝ) / 2) := by
  set P_post : Matrix (Fin d) (Fin d) ℝ :=
    (P⁻¹ + (2 * lam) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹
  have hP_post : P_post.PosDef := posDef_kalmanTiltCov hP hlam
  set Z : ℝ := quadTiltPartition
    (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) P) lam
  have hZ : 0 < Z := quadTiltPartition_pos
    (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) P) hlam
  have hdetP : 0 < P.det := hP.det_pos
  have hdetPost : 0 < P_post.det := hP_post.det_pos
  set K : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2)
  have hK : 0 < K := by positivity
  have hc₁ : 0 < (K * P.det ^ (-(1 : ℝ) / 2)) / Z := by positivity
  have hc₂ : 0 < K * P_post.det ^ (-(1 : ℝ) / 2) := by positivity
  have hc_eq : (K * P.det ^ (-(1 : ℝ) / 2)) / Z = K * P_post.det ^ (-(1 : ℝ) / 2) :=
    (ENNReal.ofReal_eq_ofReal_iff hc₁.le hc₂.le).mp
      (multivariateGaussian_quadTilt_densities hP hlam).1
  have hrp2 : 0 < P_post.det ^ ((1 : ℝ) / 2) := by positivity
  have hmul : P.det ^ (-(1 : ℝ) / 2) = P_post.det ^ (-(1 : ℝ) / 2) * Z := by
    apply mul_left_cancel₀ hK.ne'
    calc
      K * P.det ^ (-(1 : ℝ) / 2) = (K * P_post.det ^ (-(1 : ℝ) / 2)) * Z :=
        (div_eq_iff hZ.ne').mp hc_eq
      _ = K * (P_post.det ^ (-(1 : ℝ) / 2) * Z) := by ring
  rw [neg_div, Real.rpow_neg hdetP.le, Real.rpow_neg hdetPost.le] at hmul
  have hmul' : P_post.det ^ ((1 : ℝ) / 2) * (P.det ^ ((1 : ℝ) / 2))⁻¹ = Z := by
    rw [hmul, ← mul_assoc, mul_inv_cancel₀ hrp2.ne', one_mul]
  rw [Real.div_rpow hdetPost.le hdetP.le, ← hmul']
  exact div_eq_mul_inv _ _

/-- Expected squared Euclidean norm under a centered multivariate Gaussian
`multivariateGaussian 0 P` (`P.PosDef`) equals the covariance trace `P.trace`. -/
theorem integral_norm_sq_multivariateGaussian {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosDef) :
    ∫ x, ‖x‖ ^ 2 ∂(ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) P) =
      P.trace := by
  have hpt : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) =
      fun x ↦ ⟪x - 0, (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (x - 0)⟫ := by
    ext x
    rw [sub_zero, toEuclideanLin_one_apply, real_inner_self_eq_norm_sq]
  rw [hpt, InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add
    IsGaussian.memLp_two_id Matrix.isHermitian_one 0,
    TauCeti.Probability.covMatrix_multivariateGaussian 0 hP.posSemidef,
    integral_id_multivariateGaussian]
  simp

/-- Expected squared Euclidean norm under the tilted multivariate Gaussian posterior equals
`((P⁻¹ + (2 * lam) • 1)⁻¹).trace`. -/
theorem integral_norm_sq_quadTiltPosterior_multivariateGaussian {d : ℕ}
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ x, ‖x‖ ^ 2 ∂(quadTiltPosterior
        (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) P) lam) =
      (P⁻¹ + (2 * lam) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.trace := by
  rw [quadTiltPosterior_multivariateGaussian hP hlam,
    integral_norm_sq_multivariateGaussian (posDef_kalmanTiltCov hP hlam)]

/-- Closed-form KL injection from `multivariateGaussian 0 P` to
`quadTiltPosterior (multivariateGaussian 0 P) lam`. -/
theorem klDiv_quadTiltPosterior_multivariateGaussian {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosDef) {lam : ℝ} (hlam : 0 ≤ lam) :
    InformationTheory.klDiv
        (quadTiltPosterior
          (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) P) lam)
        (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) P) =
      ENNReal.ofReal (2⁻¹ * (Real.log (P.det /
          (P⁻¹ + (2 * lam) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.det) -
        (d : ℝ) +
        (P⁻¹ * (P⁻¹ + (2 * lam) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹).trace)) := by
  rw [quadTiltPosterior_multivariateGaussian hP hlam,
    InformationTheory.klDiv_multivariateGaussian_same_mean 0 (posDef_kalmanTiltCov hP hlam) hP,
    Fintype.card_fin]

end GaussianKalmanUpdate

end Papers.arxiv_2605_11120
