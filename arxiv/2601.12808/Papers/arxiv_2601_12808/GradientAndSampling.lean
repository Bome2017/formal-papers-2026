module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Wu, Zhiyong Chen, Guo Lu, Li Song,
   Feng Yang, Meixia Tao, Wenjun Zhang, "Joint Source-Channel-Generation Coding: From
   Distortion-oriented Reconstruction to Semantic-consistent Generation", arXiv:2601.12808 (v1),
   https://arxiv.org/abs/2601.12808. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Papers.arxiv_2601_12808.SystemModel
public import Papers.arxiv_2601_12808.VariationalTraining
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Encoder Gradient Chain Rule and Guided ODE Sampling for JSCGC

This module formalizes the end of Section III.A (Eq. 11) and all of Section III.B (Eqs. 12–14,
reverse Euler discretization, and posterior-approximation perceptual constraint satisfaction) of
Wu et al., *Joint Source-Channel-Generation Coding: From Distortion-oriented Reconstruction to
Semantic-consistent Generation* (`arXiv:2601.12808v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Four-factor encoder gradient chain rule** (Section III.A, Eq. 11): pointwise Fréchet
   derivative of $\|(\mathbf{x}_T - \mathbf{x}_0) - \boldsymbol{\nu}_\theta(\mathbf{x}_t, t,
   W(E_\phi(\mathbf{x}_0)))\|^2$, differentiation under the expectation
   $\mathbb{E}_{t, \mathbf{x}_0, \mathbf{x}_T}$ via
   `hasFDerivAt_integral_of_dominated_of_fderiv_le`, directional evaluation via
   `ContinuousLinearMap.integral_apply`, and Hilbert-space adjoint gradient characterization.
2. **Forward/reverse flow ODE and guided neural ODE sampler** (Section III.B, Eqs. 12–14):
   forward ODE `hasDerivAt_flowTrajectory`, reverse integral `reverse_ode_flowTrajectory`,
   guided neural ODE sampler `odeSample`, Fundamental Theorem of Calculus characterization
   `ode_solution_eq_odeSample`, exact source recovery, and $L^1$ velocity-error stability bound.
3. **State-dependent reverse Euler discretization** (Section III.B): time grid `eulerTimeGrid`,
   recursive state-dependent reverse Euler trajectory `eulerTrajectory` and `eulerSample`,
   telescoping sum identity, exact constant-velocity recovery, and $L^1$ error bound.
4. **Perceptual constraint satisfaction from posterior approximation** (Section III.B):
   KL data-processing inequality bounding generated marginal KL divergence by expected posterior
   KL divergence, membership in `perceptualFeasibleSet`, and exact marginal recovery under
   `Measure.condKernel`.
5. **Non-vacuity witness**: a concrete `EuclideanSpace ℝ (Fin 2)` model simultaneously realizing
   the nonzero Eq. (11) expected encoder gradient, Eq. (14) ODE solution recovery, and reverse
   Euler recovery.

## Source correspondence

- `JSCGC-arxiv.tex`, Section III.A, lines 164–171 (Eq. 11):
  `hasFDerivAt_encoder_velocityLoss`, `fderiv_encoder_velocityLoss_apply`,
  `hasFDerivAt_expectedVelocityLoss_encoder`, `fderiv_expectedVelocityLoss_encoder_apply`,
  `hasGradientAt_expectedVelocityLoss_encoder`.
- `JSCGC-arxiv.tex`, Section III.B, lines 176–197 (Eqs. 12–14):
  `hasDerivAt_flowTrajectory`, `reverse_ode_flowTrajectory`, `odeSample`,
  `ode_solution_eq_odeSample`, `odeSample_eq_source_of_eq_flowVelocity`,
  `norm_odeSample_sub_source_le`, `eulerTimeGrid`, `eulerTrajectory`, `eulerSample`,
  `eulerSample_eq_sub_sum`, `eulerSample_const_eq_source`, `norm_eulerSample_sub_source_le`,
  `klDiv_generatedLaw_le_posterior_klDiv`, `mem_perceptualFeasibleSet_of_posterior_klDiv_le`,
  `generatedLaw_eq_source_of_condKernel`, `mem_perceptualFeasibleSet_of_condKernel`,
  `exists_gradient_and_sampling_witness`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology
open InformationTheory MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2601_12808

/-! ### 1. Four-factor encoder gradient chain rule (Section III.A, Eq. 11) -/

section EncoderGradient

variable {m : ℕ}
variable {Φ Y YHat : Type*}
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup YHat] [NormedSpace ℝ YHat]

/-- **Pointwise four-factor encoder Fréchet derivative** (Section III.A, Eq. 11):
differentiating $\phi \mapsto \|(\mathbf{x}_T - \mathbf{x}_0) - \boldsymbol{\nu}(W(E(\phi)))\|^2$
via the chain rule yields the four-factor product of estimation error, generator Jacobian,
channel Jacobian, and source-encoder Jacobian. -/
theorem hasFDerivAt_encoder_velocityLoss {x₀ x_T : EuclideanSpace ℝ (Fin m)}
    {E : Φ → Y} {W : Y → YHat} {ν : YHat → EuclideanSpace ℝ (Fin m)} {ϕ : Φ}
    {E' : Φ →L[ℝ] Y} {W' : Y →L[ℝ] YHat} {ν' : YHat →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hE : HasFDerivAt E E' ϕ) (hW : HasFDerivAt W W' (E ϕ))
    (hν : HasFDerivAt ν ν' (W (E ϕ))) :
    HasFDerivAt (fun p : Φ ↦ ‖(x_T - x₀) - ν (W (E p))‖ ^ 2)
      (-((2 : ℕ) •
        (innerSL ℝ ((x_T - x₀) - ν (W (E ϕ)))).comp ((ν'.comp W').comp E'))) ϕ := by
  have hcomp : HasFDerivAt (fun p : Φ ↦ ν (W (E p))) ((ν'.comp W').comp E') ϕ :=
    (hν.comp (E ϕ) hW).comp ϕ hE
  have hsub : HasFDerivAt (fun p : Φ ↦ (x_T - x₀) - ν (W (E p))) (-((ν'.comp W').comp E')) ϕ :=
    hcomp.const_sub (x_T - x₀)
  have hsq := hsub.norm_sq
  convert hsq using 1
  ext δϕ
  simp [ContinuousLinearMap.comp_apply]
  ring

/-- **Pointwise four-factor directional derivative** (Eq. 11): evaluating the Fréchet derivative
along $\delta\phi \in \Phi$ gives
$-2 \langle (\mathbf{x}_T - \mathbf{x}_0) - \boldsymbol{\nu}(W(E(\phi))),\,
\boldsymbol{\nu}'(W'(E'(\delta\phi))) \rangle$. -/
theorem fderiv_encoder_velocityLoss_apply {x₀ x_T : EuclideanSpace ℝ (Fin m)}
    {E : Φ → Y} {W : Y → YHat} {ν : YHat → EuclideanSpace ℝ (Fin m)} {ϕ : Φ}
    {E' : Φ →L[ℝ] Y} {W' : Y →L[ℝ] YHat} {ν' : YHat →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hE : HasFDerivAt E E' ϕ) (hW : HasFDerivAt W W' (E ϕ))
    (hν : HasFDerivAt ν ν' (W (E ϕ))) (δϕ : Φ) :
    fderiv ℝ (fun p : Φ ↦ ‖(x_T - x₀) - ν (W (E p))‖ ^ 2) ϕ δϕ =
      -2 * ⟪(x_T - x₀) - ν (W (E ϕ)), ν' (W' (E' δϕ))⟫ := by
  rw [(hasFDerivAt_encoder_velocityLoss hE hW hν).fderiv]
  simp only [neg_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    nsmul_eq_mul, Nat.cast_ofNat]
  ring

private lemma encoder_velocityLoss_deriv_congr_comp
    (r : EuclideanSpace ℝ (Fin m))
    (ν' : YHat →L[ℝ] EuclideanSpace ℝ (Fin m)) (W' : Y →L[ℝ] YHat) (E' : Φ →L[ℝ] Y) :
    -((2 : ℕ) • (innerSL ℝ r).comp ((ν'.comp W').comp E')) =
      -((2 : ℕ) • (innerSL ℝ r).comp (ν'.comp (W'.comp E'))) := by
  ext δϕ
  simp [ContinuousLinearMap.comp_apply]

/-- **Differentiation under the expectation for the encoder gradient** (Section III.A, Eq. 11):
under local dominated differentiability of the four-factor integrand on a neighborhood
$s \in \mathcal{N}(\phi_0)$, the Fréchet derivative of $\phi \mapsto \mathcal{L}(\theta, \phi)$
at $\phi_0$ equals the expectation of the four-factor chain-rule derivative. -/
theorem hasFDerivAt_expectedVelocityLoss_encoder {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℝ}
    {ν_θ : EuclideanSpace ℝ (Fin m) → ℝ → YHat → EuclideanSpace ℝ (Fin m)}
    {X₀ X_T : Ω → EuclideanSpace ℝ (Fin m)} {tStep : Ω → ℝ}
    {E : Φ → EuclideanSpace ℝ (Fin m) → Y} {W : Y → YHat}
    {E' : Φ → Ω → Φ →L[ℝ] Y} {W' : Φ → Ω → Y →L[ℝ] YHat}
    {ν' : Φ → Ω → YHat →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {ϕ₀ : Φ} {s : Set Φ} {bound : Ω → ℝ}
    (hs : s ∈ 𝓝 ϕ₀)
    (hF_meas : ∀ᶠ p in 𝓝 ϕ₀, AEStronglyMeasurable
      (fun ω ↦ pointwiseVelocityLoss T ν_θ (X₀ ω) (X_T ω) (tStep ω) (W (E p (X₀ ω)))) P)
    (hF_int : Integrable
      (fun ω ↦ pointwiseVelocityLoss T ν_θ (X₀ ω) (X_T ω) (tStep ω) (W (E ϕ₀ (X₀ ω)))) P)
    (hF'_meas : AEStronglyMeasurable
      (fun ω ↦ -((2 : ℕ) •
        (innerSL ℝ ((X_T ω - X₀ ω) -
          ν_θ (flowTrajectory T (X₀ ω) (X_T ω) (tStep ω)) (tStep ω) (W (E ϕ₀ (X₀ ω))))).comp
          ((ν' ϕ₀ ω).comp ((W' ϕ₀ ω).comp (E' ϕ₀ ω))))) P)
    (h_bound : ∀ᵐ ω ∂P, ∀ p ∈ s,
      ‖-((2 : ℕ) •
        (innerSL ℝ ((X_T ω - X₀ ω) -
          ν_θ (flowTrajectory T (X₀ ω) (X_T ω) (tStep ω)) (tStep ω) (W (E p (X₀ ω))))).comp
          ((ν' p ω).comp ((W' p ω).comp (E' p ω))))‖ ≤ bound ω)
    (hbound_int : Integrable bound P)
    (hE : ∀ᵐ ω ∂P, ∀ p ∈ s, HasFDerivAt (fun q ↦ E q (X₀ ω)) (E' p ω) p)
    (hW : ∀ᵐ ω ∂P, ∀ p ∈ s, HasFDerivAt W (W' p ω) (E p (X₀ ω)))
    (hν : ∀ᵐ ω ∂P, ∀ p ∈ s,
      HasFDerivAt (fun yHat ↦ ν_θ (flowTrajectory T (X₀ ω) (X_T ω) (tStep ω)) (tStep ω) yHat)
        (ν' p ω) (W (E p (X₀ ω)))) :
    HasFDerivAt
      (fun p : Φ ↦ expectedVelocityLoss P T ν_θ X₀ X_T tStep (fun ω ↦ W (E p (X₀ ω))))
      (∫ ω, -((2 : ℕ) •
        (innerSL ℝ ((X_T ω - X₀ ω) -
          ν_θ (flowTrajectory T (X₀ ω) (X_T ω) (tStep ω)) (tStep ω) (W (E ϕ₀ (X₀ ω))))).comp
          ((ν' ϕ₀ ω).comp ((W' ϕ₀ ω).comp (E' ϕ₀ ω)))) ∂P) ϕ₀ := by
  have hdiff : ∀ᵐ ω ∂P, ∀ p ∈ s,
      HasFDerivAt
        (fun q ↦ pointwiseVelocityLoss T ν_θ (X₀ ω) (X_T ω) (tStep ω) (W (E q (X₀ ω))))
        (-((2 : ℕ) •
          (innerSL ℝ ((X_T ω - X₀ ω) -
            ν_θ (flowTrajectory T (X₀ ω) (X_T ω) (tStep ω)) (tStep ω) (W (E p (X₀ ω))))).comp
            ((ν' p ω).comp ((W' p ω).comp (E' p ω))))) p := by
    filter_upwards [hE, hW, hν] with ω hEω hWω hνω p hp
    have hpt := hasFDerivAt_encoder_velocityLoss (x₀ := X₀ ω) (x_T := X_T ω)
      (hEω p hp) (hWω p hp) (hνω p hp)
    rw [encoder_velocityLoss_deriv_congr_comp] at hpt
    simpa only [pointwiseVelocityLoss_def] using hpt
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le hs hF_meas hF_int hF'_meas
    h_bound hbound_int hdiff
  simpa only [expectedVelocityLoss_def] using hres

/-- **Directional evaluation of the expected encoder gradient** (Section III.A, Eq. 11):
$\mathrm{D}_\phi \mathcal{L}(\theta, \phi_0)[\delta\phi] =
-2\,\mathbb{E}_{t, \mathbf{x}_0, \mathbf{x}_T}\big[\langle (\mathbf{x}_T - \mathbf{x}_0) -
\boldsymbol{\nu}_\theta(\mathbf{x}_t, t, \hat{\mathbf{y}}),\,
\nabla_{\hat{\mathbf{y}}}\boldsymbol{\nu}_\theta \cdot \nabla_{\mathbf{y}} W \cdot
\nabla_\phi E_\phi[\delta\phi]\rangle\big]$. -/
theorem fderiv_expectedVelocityLoss_encoder_apply {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℝ}
    {ν_θ : EuclideanSpace ℝ (Fin m) → ℝ → YHat → EuclideanSpace ℝ (Fin m)}
    {X₀ X_T : Ω → EuclideanSpace ℝ (Fin m)} {tStep : Ω → ℝ}
    {E : Φ → EuclideanSpace ℝ (Fin m) → Y} {W : Y → YHat}
    {E' : Φ → Ω → Φ →L[ℝ] Y} {W' : Φ → Ω → Y →L[ℝ] YHat}
    {ν' : Φ → Ω → YHat →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {ϕ₀ : Φ} {s : Set Φ} {bound : Ω → ℝ}
    (hs : s ∈ 𝓝 ϕ₀)
    (hF_meas : ∀ᶠ p in 𝓝 ϕ₀, AEStronglyMeasurable
      (fun ω ↦ pointwiseVelocityLoss T ν_θ (X₀ ω) (X_T ω) (tStep ω) (W (E p (X₀ ω)))) P)
    (hF_int : Integrable
      (fun ω ↦ pointwiseVelocityLoss T ν_θ (X₀ ω) (X_T ω) (tStep ω) (W (E ϕ₀ (X₀ ω)))) P)
    (hF'_meas : AEStronglyMeasurable
      (fun ω ↦ -((2 : ℕ) •
        (innerSL ℝ ((X_T ω - X₀ ω) -
          ν_θ (flowTrajectory T (X₀ ω) (X_T ω) (tStep ω)) (tStep ω) (W (E ϕ₀ (X₀ ω))))).comp
          ((ν' ϕ₀ ω).comp ((W' ϕ₀ ω).comp (E' ϕ₀ ω))))) P)
    (h_bound : ∀ᵐ ω ∂P, ∀ p ∈ s,
      ‖-((2 : ℕ) •
        (innerSL ℝ ((X_T ω - X₀ ω) -
          ν_θ (flowTrajectory T (X₀ ω) (X_T ω) (tStep ω)) (tStep ω) (W (E p (X₀ ω))))).comp
          ((ν' p ω).comp ((W' p ω).comp (E' p ω))))‖ ≤ bound ω)
    (hbound_int : Integrable bound P)
    (hE : ∀ᵐ ω ∂P, ∀ p ∈ s, HasFDerivAt (fun q ↦ E q (X₀ ω)) (E' p ω) p)
    (hW : ∀ᵐ ω ∂P, ∀ p ∈ s, HasFDerivAt W (W' p ω) (E p (X₀ ω)))
    (hν : ∀ᵐ ω ∂P, ∀ p ∈ s,
      HasFDerivAt (fun yHat ↦ ν_θ (flowTrajectory T (X₀ ω) (X_T ω) (tStep ω)) (tStep ω) yHat)
        (ν' p ω) (W (E p (X₀ ω))))
    (δϕ : Φ) :
    fderiv ℝ
        (fun p : Φ ↦ expectedVelocityLoss P T ν_θ X₀ X_T tStep (fun ω ↦ W (E p (X₀ ω))))
        ϕ₀ δϕ =
      -2 * ∫ ω, ⟪(X_T ω - X₀ ω) -
        ν_θ (flowTrajectory T (X₀ ω) (X_T ω) (tStep ω)) (tStep ω) (W (E ϕ₀ (X₀ ω))),
        ν' ϕ₀ ω (W' ϕ₀ ω (E' ϕ₀ ω δϕ))⟫ ∂P := by
  have hfderiv := hasFDerivAt_expectedVelocityLoss_encoder hs hF_meas hF_int hF'_meas
    h_bound hbound_int hE hW hν
  have hF'_int : Integrable
      (fun ω ↦ -((2 : ℕ) •
        (innerSL ℝ ((X_T ω - X₀ ω) -
          ν_θ (flowTrajectory T (X₀ ω) (X_T ω) (tStep ω)) (tStep ω) (W (E ϕ₀ (X₀ ω))))).comp
          ((ν' ϕ₀ ω).comp ((W' ϕ₀ ω).comp (E' ϕ₀ ω))))) P :=
    hbound_int.mono' hF'_meas (h_bound.mono fun ω hω ↦ hω ϕ₀ (mem_of_mem_nhds hs))
  rw [hfderiv.fderiv, ContinuousLinearMap.integral_apply hF'_int δϕ, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [neg_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    nsmul_eq_mul, Nat.cast_ofNat]
  ring

end EncoderGradient

section EncoderHilbertGradient

variable {m : ℕ}
variable {Φ Y YHat : Type*}
  [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup YHat] [InnerProductSpace ℝ YHat] [CompleteSpace YHat]

/-- **Hilbert-space adjoint gradient form of Eq. (11)**: when $\Phi, Y, \hat{Y}$ are real Hilbert
spaces, the gradient $\nabla_\phi \mathcal{L}(\theta, \phi_0) \in \Phi$ is given by applying the
adjoint chain $E_\phi'^* \circ W'^* \circ \boldsymbol{\nu}_\theta'^*$ to the estimation residual
under the expectation. -/
theorem hasGradientAt_expectedVelocityLoss_encoder {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℝ}
    {ν_θ : EuclideanSpace ℝ (Fin m) → ℝ → YHat → EuclideanSpace ℝ (Fin m)}
    {X₀ X_T : Ω → EuclideanSpace ℝ (Fin m)} {tStep : Ω → ℝ}
    {E : Φ → EuclideanSpace ℝ (Fin m) → Y} {W : Y → YHat}
    {E' : Φ → Ω → Φ →L[ℝ] Y} {W' : Φ → Ω → Y →L[ℝ] YHat}
    {ν' : Φ → Ω → YHat →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {ϕ₀ : Φ} {s : Set Φ} {bound : Ω → ℝ}
    (hs : s ∈ 𝓝 ϕ₀)
    (hF_meas : ∀ᶠ p in 𝓝 ϕ₀, AEStronglyMeasurable
      (fun ω ↦ pointwiseVelocityLoss T ν_θ (X₀ ω) (X_T ω) (tStep ω) (W (E p (X₀ ω)))) P)
    (hF_int : Integrable
      (fun ω ↦ pointwiseVelocityLoss T ν_θ (X₀ ω) (X_T ω) (tStep ω) (W (E ϕ₀ (X₀ ω)))) P)
    (hF'_meas : AEStronglyMeasurable
      (fun ω ↦ -((2 : ℕ) •
        (innerSL ℝ ((X_T ω - X₀ ω) -
          ν_θ (flowTrajectory T (X₀ ω) (X_T ω) (tStep ω)) (tStep ω) (W (E ϕ₀ (X₀ ω))))).comp
          ((ν' ϕ₀ ω).comp ((W' ϕ₀ ω).comp (E' ϕ₀ ω))))) P)
    (h_bound : ∀ᵐ ω ∂P, ∀ p ∈ s,
      ‖-((2 : ℕ) •
        (innerSL ℝ ((X_T ω - X₀ ω) -
          ν_θ (flowTrajectory T (X₀ ω) (X_T ω) (tStep ω)) (tStep ω) (W (E p (X₀ ω))))).comp
          ((ν' p ω).comp ((W' p ω).comp (E' p ω))))‖ ≤ bound ω)
    (hbound_int : Integrable bound P)
    (hE : ∀ᵐ ω ∂P, ∀ p ∈ s, HasFDerivAt (fun q ↦ E q (X₀ ω)) (E' p ω) p)
    (hW : ∀ᵐ ω ∂P, ∀ p ∈ s, HasFDerivAt W (W' p ω) (E p (X₀ ω)))
    (hν : ∀ᵐ ω ∂P, ∀ p ∈ s,
      HasFDerivAt (fun yHat ↦ ν_θ (flowTrajectory T (X₀ ω) (X_T ω) (tStep ω)) (tStep ω) yHat)
        (ν' p ω) (W (E p (X₀ ω))))
    (hgrad_int : Integrable
      (fun ω ↦ (E' ϕ₀ ω).adjoint ((W' ϕ₀ ω).adjoint ((ν' ϕ₀ ω).adjoint
        ((X_T ω - X₀ ω) -
          ν_θ (flowTrajectory T (X₀ ω) (X_T ω) (tStep ω)) (tStep ω) (W (E ϕ₀ (X₀ ω))))))) P) :
    HasGradientAt
      (fun p : Φ ↦ expectedVelocityLoss P T ν_θ X₀ X_T tStep (fun ω ↦ W (E p (X₀ ω))))
      ((-2 : ℝ) • ∫ ω, (E' ϕ₀ ω).adjoint ((W' ϕ₀ ω).adjoint ((ν' ϕ₀ ω).adjoint
        ((X_T ω - X₀ ω) -
          ν_θ (flowTrajectory T (X₀ ω) (X_T ω) (tStep ω)) (tStep ω) (W (E ϕ₀ (X₀ ω)))))) ∂P)
      ϕ₀ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfderiv := hasFDerivAt_expectedVelocityLoss_encoder hs hF_meas hF_int hF'_meas
    h_bound hbound_int hE hW hν
  have hF'_int : Integrable
      (fun ω ↦ -((2 : ℕ) •
        (innerSL ℝ ((X_T ω - X₀ ω) -
          ν_θ (flowTrajectory T (X₀ ω) (X_T ω) (tStep ω)) (tStep ω) (W (E ϕ₀ (X₀ ω))))).comp
          ((ν' ϕ₀ ω).comp ((W' ϕ₀ ω).comp (E' ϕ₀ ω))))) P :=
    hbound_int.mono' hF'_meas (h_bound.mono fun ω hω ↦ hω ϕ₀ (mem_of_mem_nhds hs))
  convert hfderiv using 1
  ext δϕ
  rw [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.integral_apply hF'_int δϕ,
    real_inner_smul_left]
  have hcomm : ⟪∫ ω, (E' ϕ₀ ω).adjoint ((W' ϕ₀ ω).adjoint ((ν' ϕ₀ ω).adjoint
      ((X_T ω - X₀ ω) -
        ν_θ (flowTrajectory T (X₀ ω) (X_T ω) (tStep ω)) (tStep ω) (W (E ϕ₀ (X₀ ω)))))) ∂P, δϕ⟫ =
      ∫ ω, ⟪(E' ϕ₀ ω).adjoint ((W' ϕ₀ ω).adjoint ((ν' ϕ₀ ω).adjoint
        ((X_T ω - X₀ ω) -
          ν_θ (flowTrajectory T (X₀ ω) (X_T ω) (tStep ω)) (tStep ω) (W (E ϕ₀ (X₀ ω)))))),
        δϕ⟫ ∂P := by
    have h := (innerSL ℝ δϕ).integral_comp_comm hgrad_int
    simpa only [innerSL_apply_apply, real_inner_comm] using h.symm
  rw [hcomm, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left]
  simp only [neg_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    nsmul_eq_mul, Nat.cast_ofNat]
  ring

end EncoderHilbertGradient

/-! ### 2. Forward/reverse flow ODE and guided neural ODE sampler (Section III.B, Eqs. 12–14) -/

section FlowODESampling

variable {m : ℕ}

/-- **Forward flow-matching ODE** (Section III.B, Eq. 12): along the linear trajectory
$\mathbf{x}_t = \mathbf{x}_0 + \frac{t}{T}\mathbf{v}$, the time derivative is
$\frac{d\mathbf{x}_t}{dt} = \frac{1}{T}\mathbf{v}$. -/
theorem hasDerivAt_flowTrajectory (T : ℝ) (x₀ x_T : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    HasDerivAt (flowTrajectory T x₀ x_T) ((1 / T) • flowVelocity x₀ x_T) t := by
  have hfun : flowTrajectory T x₀ x_T = fun s ↦ x₀ + (s / T) • flowVelocity x₀ x_T :=
    funext (flowTrajectory_eq_add_smul_flowVelocity T x₀ x_T)
  rw [hfun]
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / T) (1 / T) t := (hasDerivAt_id t).div_const T
  exact (hdiv.smul_const (flowVelocity x₀ x_T)).const_add x₀

/-- **Reverse flow-matching ODE integral** (Section III.B, Eq. 13): for $T \neq 0$,
$\mathbf{x}_0 = \mathbf{x}_T + \frac{1}{T} \int_T^0 \mathbf{v}\,dt$. -/
theorem reverse_ode_flowTrajectory {T : ℝ} (hT : T ≠ 0) (x₀ x_T : EuclideanSpace ℝ (Fin m)) :
    x₀ = x_T + (1 / T) • ∫ _ in T..0, flowVelocity x₀ x_T := by
  rw [intervalIntegral.integral_const, zero_sub, neg_smul, smul_neg, smul_smul,
    one_div_mul_cancel hT, one_smul, flowVelocity_def]
  abel

/-- **Guided neural ODE sampler** (Section III.B, Eq. 14):
$\hat{\mathbf{x}} = \mathbf{x}_T + \frac{1}{T}\int_T^0 \boldsymbol{\nu}_{\mathrm{path}}(t)\,dt$. -/
def odeSample (T : ℝ) (x_T : EuclideanSpace ℝ (Fin m))
    (ν_path : ℝ → EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  x_T + (1 / T) • ∫ t in T..0, ν_path t

/-- Definitional unfolding of `odeSample`. -/
lemma odeSample_def (T : ℝ) (x_T : EuclideanSpace ℝ (Fin m))
    (ν_path : ℝ → EuclideanSpace ℝ (Fin m)) :
    odeSample T x_T ν_path = x_T + (1 / T) • ∫ t in T..0, ν_path t := by
  rfl

/-- **ODE solution characterization of the guided sampler** (Eq. 14): any curve $\gamma$ with
terminal state $\gamma(T) = \mathbf{x}_T$ satisfying the guided neural ODE
$\gamma'(t) = \frac{1}{T}\boldsymbol{\nu}_\theta(\gamma(t), t, \hat{\mathbf{y}})$ on
$[0, T]$ (with interval-integrable velocity) satisfies
$\gamma(0) = \mathrm{odeSample}(T, \mathbf{x}_T, t \mapsto
\boldsymbol{\nu}_\theta(\gamma(t), t, \hat{\mathbf{y}}))$. -/
theorem ode_solution_eq_odeSample {YHat : Type*} {T : ℝ} {x_T : EuclideanSpace ℝ (Fin m)}
    {ν_θ : EuclideanSpace ℝ (Fin m) → ℝ → YHat → EuclideanSpace ℝ (Fin m)} {yHat : YHat}
    {γ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hγT : γ T = x_T)
    (hderiv : ∀ t ∈ Set.uIcc 0 T, HasDerivAt γ ((1 / T) • ν_θ (γ t) t yHat) t)
    (hint : IntervalIntegrable (fun t ↦ ν_θ (γ t) t yHat) volume 0 T) :
    γ 0 = odeSample T x_T (fun t ↦ ν_θ (γ t) t yHat) := by
  have hderiv' : ∀ t ∈ Set.uIcc T 0, HasDerivAt γ ((1 / T) • ν_θ (γ t) t yHat) t := by
    rwa [Set.uIcc_comm]
  have hint' : IntervalIntegrable (fun t ↦ (1 / T) • ν_θ (γ t) t yHat) volume T 0 :=
    (hint.smul (1 / T)).symm
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv' hint'
  rw [intervalIntegral.integral_smul, hγT] at hftc
  rw [odeSample_def, hftc]
  abel

/-- **Exact source recovery under exact velocity field** (Eqs. 13–14): if $T \neq 0$ and the
velocity path equals $\mathbf{v} = \mathbf{x}_T - \mathbf{x}_0$ on $[0, T]$, then `odeSample`
recovers $\mathbf{x}_0$ exactly. -/
theorem odeSample_eq_source_of_eq_flowVelocity {T : ℝ} (hT : T ≠ 0)
    (x₀ x_T : EuclideanSpace ℝ (Fin m)) {ν_path : ℝ → EuclideanSpace ℝ (Fin m)}
    (hν : ∀ t ∈ Set.uIcc 0 T, ν_path t = flowVelocity x₀ x_T) :
    odeSample T x_T ν_path = x₀ := by
  rw [odeSample_def]
  have hcongr : ∫ t in T..0, ν_path t = ∫ _ in T..0, flowVelocity x₀ x_T := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_comm] at ht
    exact hν t ht
  rw [hcongr, ← reverse_ode_flowTrajectory hT x₀ x_T]

/-- **$L^1$ velocity-error stability bound for the guided neural ODE sampler** (Eq. 14):
for $T > 0$ and any interval-integrable velocity path $\boldsymbol{\nu}_{\mathrm{path}}$,
$\|\mathrm{odeSample}(T, \mathbf{x}_T, \boldsymbol{\nu}_{\mathrm{path}}) - \mathbf{x}_0\| \le
\frac{1}{T} \int_0^T \|\boldsymbol{\nu}_{\mathrm{path}}(t) - (\mathbf{x}_T - \mathbf{x}_0)\|\,dt$.
-/
theorem norm_odeSample_sub_source_le {T : ℝ} (hT : 0 < T)
    (x₀ x_T : EuclideanSpace ℝ (Fin m)) {ν_path : ℝ → EuclideanSpace ℝ (Fin m)}
    (hint : IntervalIntegrable ν_path volume 0 T) :
    ‖odeSample T x_T ν_path - x₀‖ ≤
      (1 / T) * ∫ t in (0 : ℝ)..T, ‖ν_path t - flowVelocity x₀ x_T‖ := by
  have hsub : odeSample T x_T ν_path - x₀ =
      -((1 / T) • ∫ t in (0 : ℝ)..T, (ν_path t - flowVelocity x₀ x_T)) := by
    calc odeSample T x_T ν_path - x₀
        = (x_T + (1 / T) • ∫ t in T..0, ν_path t) -
            (x_T + (1 / T) • ∫ _ in T..0, flowVelocity x₀ x_T) := by
          rw [odeSample_def, ← reverse_ode_flowTrajectory hT.ne' x₀ x_T]
      _ = (1 / T) • ∫ t in T..0, (ν_path t - flowVelocity x₀ x_T) := by
          rw [add_sub_add_left_eq_sub, ← smul_sub,
            ← intervalIntegral.integral_sub hint.symm intervalIntegrable_const]
      _ = -((1 / T) • ∫ t in (0 : ℝ)..T, (ν_path t - flowVelocity x₀ x_T)) := by
          rw [intervalIntegral.integral_symm 0 T, smul_neg]
  rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hT.le)]
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_integral_norm hT.le) (one_div_nonneg.mpr hT.le)

end FlowODESampling

/-! ### 3. State-dependent reverse Euler discretization (Section III.B) -/

section ReverseEuler

variable {m : ℕ}

/-- Uniform reverse-time grid $t_k = T \left(1 - \frac{k}{N}\right)$ for $N$-step Euler sampling
from $t_0 = T$ down to $t_N = 0$. -/
def eulerTimeGrid (T : ℝ) (N k : ℕ) : ℝ :=
  T * (1 - (k : ℝ) / (N : ℝ))

/-- Definitional unfolding of `eulerTimeGrid`. -/
lemma eulerTimeGrid_def (T : ℝ) (N k : ℕ) :
    eulerTimeGrid T N k = T * (1 - (k : ℝ) / (N : ℝ)) := by
  rfl

/-- At step $k = 0$, the reverse Euler time grid starts at $t_0 = T$. -/
@[simp, grind =]
theorem eulerTimeGrid_zero (T : ℝ) (N : ℕ) : eulerTimeGrid T N 0 = T := by
  simp [eulerTimeGrid_def]

/-- At step $k = N$ (for $N \neq 0$), the reverse Euler time grid reaches $t_N = 0$. -/
@[simp, grind =]
theorem eulerTimeGrid_self (T : ℝ) {N : ℕ} (hN : N ≠ 0) : eulerTimeGrid T N N = 0 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp [eulerTimeGrid_def, div_self hN']

/-- **State-dependent reverse Euler trajectory**: starting from $\tilde{\mathbf{x}}_0 =
\mathbf{x}_T$, iteratively updates
$\tilde{\mathbf{x}}_{k+1} = \tilde{\mathbf{x}}_k -
\frac{1}{N} \boldsymbol{\nu}_\theta(\tilde{\mathbf{x}}_k, t_k, \hat{\mathbf{y}})$ with
$t_k = T(1 - k/N)$ (matching step size $\Delta t = -T/N$ scaled by $1/T$). -/
def eulerTrajectory {YHat : Type*} (T : ℝ) (N : ℕ)
    (ν_θ : EuclideanSpace ℝ (Fin m) → ℝ → YHat → EuclideanSpace ℝ (Fin m))
    (yHat : YHat) (x_T : EuclideanSpace ℝ (Fin m)) : ℕ → EuclideanSpace ℝ (Fin m)
  | 0 => x_T
  | k + 1 =>
    let x_k := eulerTrajectory T N ν_θ yHat x_T k
    x_k - (1 / (N : ℝ)) • ν_θ x_k (eulerTimeGrid T N k) yHat

/-- At $k = 0$, `eulerTrajectory` equals the terminal noise state $\mathbf{x}_T$. -/
@[simp, grind =]
theorem eulerTrajectory_zero {YHat : Type*} (T : ℝ) (N : ℕ)
    (ν_θ : EuclideanSpace ℝ (Fin m) → ℝ → YHat → EuclideanSpace ℝ (Fin m))
    (yHat : YHat) (x_T : EuclideanSpace ℝ (Fin m)) :
    eulerTrajectory T N ν_θ yHat x_T 0 = x_T := by
  rfl

/-- One-step state-dependent reverse Euler update rule. -/
@[simp, grind =]
theorem eulerTrajectory_succ {YHat : Type*} (T : ℝ) (N : ℕ)
    (ν_θ : EuclideanSpace ℝ (Fin m) → ℝ → YHat → EuclideanSpace ℝ (Fin m))
    (yHat : YHat) (x_T : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    eulerTrajectory T N ν_θ yHat x_T (k + 1) =
      eulerTrajectory T N ν_θ yHat x_T k -
        (1 / (N : ℝ)) •
          ν_θ (eulerTrajectory T N ν_θ yHat x_T k) (eulerTimeGrid T N k) yHat := by
  rfl

/-- **$N$-step reverse Euler sample** $\hat{\mathbf{x}}_{\mathrm{Euler}} =
\tilde{\mathbf{x}}_N$ approximating Eq. (14). -/
def eulerSample {YHat : Type*} (T : ℝ) (N : ℕ)
    (ν_θ : EuclideanSpace ℝ (Fin m) → ℝ → YHat → EuclideanSpace ℝ (Fin m))
    (yHat : YHat) (x_T : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  eulerTrajectory T N ν_θ yHat x_T N

/-- Definitional unfolding of `eulerSample`. -/
lemma eulerSample_def {YHat : Type*} (T : ℝ) (N : ℕ)
    (ν_θ : EuclideanSpace ℝ (Fin m) → ℝ → YHat → EuclideanSpace ℝ (Fin m))
    (yHat : YHat) (x_T : EuclideanSpace ℝ (Fin m)) :
    eulerSample T N ν_θ yHat x_T = eulerTrajectory T N ν_θ yHat x_T N := by
  rfl

private lemma eulerTrajectory_eq_sub_sum {YHat : Type*} (T : ℝ) (N : ℕ)
    (ν_θ : EuclideanSpace ℝ (Fin m) → ℝ → YHat → EuclideanSpace ℝ (Fin m))
    (yHat : YHat) (x_T : EuclideanSpace ℝ (Fin m)) (n : ℕ) :
    eulerTrajectory T N ν_θ yHat x_T n =
      x_T - (1 / (N : ℝ)) • ∑ k ∈ Finset.range n,
        ν_θ (eulerTrajectory T N ν_θ yHat x_T k) (eulerTimeGrid T N k) yHat := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [eulerTrajectory_succ]
    nth_rw 1 [ih]
    rw [Finset.sum_range_succ, smul_add, sub_sub]

/-- **Telescoping sum formula for the $N$-step reverse Euler sample**:
$\hat{\mathbf{x}}_{\mathrm{Euler}} = \mathbf{x}_T - \frac{1}{N} \sum_{k=0}^{N-1}
\boldsymbol{\nu}_\theta(\tilde{\mathbf{x}}_k, t_k, \hat{\mathbf{y}})$. -/
theorem eulerSample_eq_sub_sum {YHat : Type*} (T : ℝ) (N : ℕ)
    (ν_θ : EuclideanSpace ℝ (Fin m) → ℝ → YHat → EuclideanSpace ℝ (Fin m))
    (yHat : YHat) (x_T : EuclideanSpace ℝ (Fin m)) :
    eulerSample T N ν_θ yHat x_T =
      x_T - (1 / (N : ℝ)) • ∑ k : Fin N,
        ν_θ (eulerTrajectory T N ν_θ yHat x_T k) (eulerTimeGrid T N k) yHat := by
  rw [eulerSample_def, eulerTrajectory_eq_sub_sum, ← Fin.sum_univ_eq_sum_range]

/-- **Exact source recovery for reverse Euler sampling under constant true velocity**: for
$N > 0$, if $\boldsymbol{\nu}_\theta(\mathbf{x}, t, \hat{\mathbf{y}}) = \mathbf{x}_T -
\mathbf{x}_0$ identically, then the $N$-step reverse Euler sampler recovers $\mathbf{x}_0$
with zero discretization error. -/
theorem eulerSample_const_eq_source {YHat : Type*} (T : ℝ) {N : ℕ} (hN : 0 < N)
    (ν_θ : EuclideanSpace ℝ (Fin m) → ℝ → YHat → EuclideanSpace ℝ (Fin m))
    (yHat : YHat) (x₀ x_T : EuclideanSpace ℝ (Fin m))
    (hν : ∀ x t, ν_θ x t yHat = flowVelocity x₀ x_T) :
    eulerSample T N ν_θ yHat x_T = x₀ := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [eulerSample_eq_sub_sum]
  simp_rw [hν]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, one_div_mul_cancel hN_ne, one_smul, flowVelocity_def]
  abel

/-- **$L^1$ velocity-error stability bound for the $N$-step reverse Euler sampler**: for $N > 0$,
$\|\hat{\mathbf{x}}_{\mathrm{Euler}} - \mathbf{x}_0\| \le \frac{1}{N} \sum_{k=0}^{N-1}
\|\boldsymbol{\nu}_\theta(\tilde{\mathbf{x}}_k, t_k, \hat{\mathbf{y}}) -
(\mathbf{x}_T - \mathbf{x}_0)\|$. -/
theorem norm_eulerSample_sub_source_le {YHat : Type*} (T : ℝ) {N : ℕ} (hN : 0 < N)
    (ν_θ : EuclideanSpace ℝ (Fin m) → ℝ → YHat → EuclideanSpace ℝ (Fin m))
    (yHat : YHat) (x₀ x_T : EuclideanSpace ℝ (Fin m)) :
    ‖eulerSample T N ν_θ yHat x_T - x₀‖ ≤
      (1 / (N : ℝ)) * ∑ k : Fin N,
        ‖ν_θ (eulerTrajectory T N ν_θ yHat x_T k) (eulerTimeGrid T N k) yHat -
          flowVelocity x₀ x_T‖ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hflow_sum : (1 / (N : ℝ)) • ∑ _ : Fin N, flowVelocity x₀ x_T = x_T - x₀ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, one_div_mul_cancel hN_pos.ne', one_smul, flowVelocity_def]
  have hdiff : eulerSample T N ν_θ yHat x_T - x₀ =
      -((1 / (N : ℝ)) • ∑ k : Fin N,
        (ν_θ (eulerTrajectory T N ν_θ yHat x_T k) (eulerTimeGrid T N k) yHat -
          flowVelocity x₀ x_T)) := by
    rw [eulerSample_eq_sub_sum, Finset.sum_sub_distrib, smul_sub, hflow_sum]
    abel
  rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hN_pos.le)]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (one_div_nonneg.mpr hN_pos.le)

end ReverseEuler

/-! ### 4. Perceptual constraint satisfaction from posterior approximation (Section III.B) -/

section PerceptualSatisfaction

variable {Θ Φ Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]

/-- **Perceptual KL data-processing inequality** (Section III.B): pushing the joint source/received
distribution and the learned conditional-generator composition product forward along `Prod.snd`
shows that the generated marginal KL divergence is bounded above by the expected posterior KL
divergence,
$D_{\mathrm{KL}}(p(\mathbf{x}) \Vert p(G_\theta(\hat{\mathbf{y}}_\phi))) \le
D_{\mathrm{KL}}\big(p(\hat{\mathbf{y}}_\phi, \mathbf{x}) \Vert
p(\hat{\mathbf{y}}_\phi) \otimes q_\theta(\cdot \mid \hat{\mathbf{y}}_\phi)\big)$. -/
theorem klDiv_generatedLaw_le_posterior_klDiv {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {YHat : Φ → Ω → β} {G : Θ → Kernel β α} [∀ θ, IsMarkovKernel (G θ)]
    (θ : Θ) (ϕ : Φ) (hX : AEMeasurable X P) (hYHat : AEMeasurable (YHat ϕ) P) :
    klDiv (P.map X) (generatedLaw G YHat P θ ϕ) ≤
      klDiv (P.map (fun ω ↦ (YHat ϕ ω, X ω))) ((P.map (YHat ϕ)) ⊗ₘ G θ) := by
  have hpair : AEMeasurable (fun ω ↦ (YHat ϕ ω, X ω)) P := hYHat.prodMk hX
  have hfst_prob : IsProbabilityMeasure (P.map (YHat ϕ)) :=
    ⟨by simp [Measure.map_apply_of_aemeasurable hYHat MeasurableSet.univ]⟩
  have hmap_src : (P.map (fun ω ↦ (YHat ϕ ω, X ω))).map Prod.snd = P.map X := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hpair]
    rfl
  have hmap_gen : ((P.map (YHat ϕ)) ⊗ₘ G θ).map Prod.snd = generatedLaw G YHat P θ ϕ := by
    rw [generatedLaw_def, ← Measure.snd_compProd (P.map (YHat ϕ)) (G θ), Measure.snd]
  rw [← hmap_src, ← hmap_gen]
  exact klDiv_map_le _ _ measurable_snd

/-- **Posterior KL approximation guarantees perceptual feasibility**: if the expected posterior KL
divergence is at most `ENNReal.ofReal ζ` (for $0 \le \zeta$), then $(\theta, \phi)$ belongs to
`perceptualFeasibleSet` under real-valued KL divergence. -/
theorem mem_perceptualFeasibleSet_of_posterior_klDiv_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {YHat : Φ → Ω → β} {G : Θ → Kernel β α} [∀ θ, IsMarkovKernel (G θ)]
    (θ : Θ) (ϕ : Φ) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hX : AEMeasurable X P) (hYHat : AEMeasurable (YHat ϕ) P)
    (hkl : klDiv (P.map (fun ω ↦ (YHat ϕ ω, X ω))) ((P.map (YHat ϕ)) ⊗ₘ G θ) ≤
      ENNReal.ofReal ζ) :
    (θ, ϕ) ∈ perceptualFeasibleSet (fun μ ν ↦ (klDiv μ ν).toReal) X YHat G P ζ := by
  rw [mem_perceptualFeasibleSet_iff]
  have hle : klDiv (P.map X) (generatedLaw G YHat P θ ϕ) ≤ ENNReal.ofReal ζ :=
    (klDiv_generatedLaw_le_posterior_klDiv θ ϕ hX hYHat).trans hkl
  calc (klDiv (P.map X) (generatedLaw G YHat P θ ϕ)).toReal
      ≤ (ENNReal.ofReal ζ).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = ζ := ENNReal.toReal_ofReal hζ

/-- **Exact posterior sampling reproduces the source distribution identically** (Section III.B):
on a nonempty standard Borel space $\alpha$, if the generator Markov kernel $G_\theta$ equals the
true regular conditional distribution $p(\mathbf{x} \mid \hat{\mathbf{y}}_\phi)$ (given by
`Measure.condKernel`), then `generatedLaw G YHat P θ ϕ = P.map X`. -/
theorem generatedLaw_eq_source_of_condKernel [StandardBorelSpace α] [Nonempty α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {YHat : Φ → Ω → β} {G : Θ → Kernel β α}
    (θ : Θ) (ϕ : Φ) (hX : AEMeasurable X P) (hYHat : AEMeasurable (YHat ϕ) P)
    (hG : G θ = (P.map (fun ω ↦ (YHat ϕ ω, X ω))).condKernel) :
    generatedLaw G YHat P θ ϕ = P.map X := by
  set ρ : Measure (β × α) := P.map (fun ω ↦ (YHat ϕ ω, X ω))
  have hpair : AEMeasurable (fun ω ↦ (YHat ϕ ω, X ω)) P := hYHat.prodMk hX
  have hρ_prob : IsProbabilityMeasure ρ :=
    ⟨by simp [ρ, Measure.map_apply_of_aemeasurable hpair MeasurableSet.univ]⟩
  have hfst : ρ.fst = P.map (YHat ϕ) := by
    rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpair]
    rfl
  have hsnd : ρ.snd = P.map X := by
    rw [Measure.snd, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hpair]
    rfl
  rw [generatedLaw_def, hG, ← hfst, ← Measure.snd_compProd ρ.fst ρ.condKernel,
    Measure.disintegrate, hsnd]

/-- **Exact posterior sampling satisfies every zero-self-divergence perceptual constraint**:
under exact posterior sampling `G θ = (P.map (fun ω ↦ (YHat ϕ ω, X ω))).condKernel`, any
divergence satisfying $d_p(\mu, \mu) = 0$ places $(\theta, \phi)$ in `perceptualFeasibleSet`
for every tolerance $\zeta \ge 0$. -/
theorem mem_perceptualFeasibleSet_of_condKernel [StandardBorelSpace α] [Nonempty α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {d_p : Measure α → Measure α → ℝ}
    {X : Ω → α} {YHat : Φ → Ω → β} {G : Θ → Kernel β α}
    (θ : Θ) (ϕ : Φ) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hX : AEMeasurable X P) (hYHat : AEMeasurable (YHat ϕ) P)
    (hG : G θ = (P.map (fun ω ↦ (YHat ϕ ω, X ω))).condKernel)
    (hd : d_p (P.map X) (P.map X) = 0) :
    (θ, ϕ) ∈ perceptualFeasibleSet d_p X YHat G P ζ := by
  rw [mem_perceptualFeasibleSet_iff, generatedLaw_eq_source_of_condKernel θ ϕ hX hYHat hG, hd]
  exact hζ

end PerceptualSatisfaction

/-! ### 5. Non-vacuity witness for gradient chain rule and guided sampling -/

section NonVacuityWitness

/-- **Simultaneous non-vacuity witness for Eq. (11) expected gradient, Eq. (14) guided ODE
recovery, and state-dependent reverse Euler recovery** on `EuclideanSpace ℝ (Fin 2)`: with a
non-degenerate uniform distribution on `Bool`, linear encoder $E_\phi(\mathbf{x}_0) =
\phi \mathbf{x}_0$, additive-bias channel $W(\mathbf{y}) = \mathbf{y} + e_1$, and linear velocity
network $\boldsymbol{\nu}_\theta(\mathbf{x}, t, \hat{\mathbf{y}}) = \hat{\mathbf{y}}$, the
expected Fréchet derivative of Eq. (11) is strictly nonzero ($4 \neq 0$) while the guided ODE
solution and $4$-step reverse Euler sampler both recover the source vector $\mathbf{x}_0$
exactly. -/
theorem exists_gradient_and_sampling_witness :
    ∃ (P : Measure Bool) (T : ℝ) (N : ℕ)
      (X₀ X_T : Bool → EuclideanSpace ℝ (Fin 2)) (tStep : Bool → ℝ)
      (E : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ν_θ : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2))
      (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (x₀ x_T yHat_exact : EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧ 0 < T ∧ 0 < N ∧
      fderiv ℝ
        (fun p : ℝ ↦ expectedVelocityLoss P T ν_θ X₀ X_T tStep (fun ω ↦ W (E p (X₀ ω))))
        1 1 = 4 ∧
      γ T = x_T ∧
      (∀ t ∈ Set.uIcc 0 T, HasDerivAt γ ((1 / T) • ν_θ (γ t) t yHat_exact) t) ∧
      γ 0 = odeSample T x_T (fun t ↦ ν_θ (γ t) t yHat_exact) ∧
      odeSample T x_T (fun t ↦ ν_θ (γ t) t yHat_exact) = x₀ ∧
      eulerSample T N ν_θ yHat_exact x_T = x₀ := by
  let P : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  let T : ℝ := 2
  let N : ℕ := 4
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let X₀ : Bool → EuclideanSpace ℝ (Fin 2) := fun ω ↦ if ω then e₀ else -e₀
  let X_T : Bool → EuclideanSpace ℝ (Fin 2) := fun ω ↦ if ω then (2 : ℝ) • e₁ else e₁
  let tStep : Bool → ℝ := fun ω ↦ if ω then 1 else 2
  let E : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p x ↦ p • x
  let W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ y + e₁
  let ν_θ : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) := fun _ _ yHat ↦ yHat
  let x₀ : EuclideanSpace ℝ (Fin 2) := e₀
  let x_T : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e₁
  let yHat_exact : EuclideanSpace ℝ (Fin 2) := flowVelocity x₀ x_T
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := flowTrajectory T x₀ x_T
  let E' : ℝ → Bool → ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun _ ω ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (X₀ ω)
  let W' : ℝ → Bool → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let ν' : ℝ → Bool → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hE : ∀ᵐ ω ∂P, ∀ p ∈ Set.Ioo (0 : ℝ) 2, HasFDerivAt (fun q ↦ E q (X₀ ω)) (E' p ω) p :=
    Filter.Eventually.of_forall fun ω p _ ↦ (hasFDerivAt_id p).smul_const (X₀ ω)
  have hW : ∀ᵐ ω ∂P, ∀ p ∈ Set.Ioo (0 : ℝ) 2, HasFDerivAt W (W' p ω) (E p (X₀ ω)) :=
    Filter.Eventually.of_forall fun ω p _ ↦ (hasFDerivAt_id (E p (X₀ ω))).add_const e₁
  have hν : ∀ᵐ ω ∂P, ∀ p ∈ Set.Ioo (0 : ℝ) 2,
      HasFDerivAt (fun yHat ↦ ν_θ (flowTrajectory T (X₀ ω) (X_T ω) (tStep ω)) (tStep ω) yHat)
        (ν' p ω) (W (E p (X₀ ω))) :=
    Filter.Eventually.of_forall fun ω p _ ↦ hasFDerivAt_id (W (E p (X₀ ω)))
  have hbound : ∀ᵐ ω ∂P, ∀ p ∈ Set.Ioo (0 : ℝ) 2,
      ‖-((2 : ℕ) •
        (innerSL ℝ ((X_T ω - X₀ ω) -
          ν_θ (flowTrajectory T (X₀ ω) (X_T ω) (tStep ω)) (tStep ω) (W (E p (X₀ ω))))).comp
          ((ν' p ω).comp ((W' p ω).comp (E' p ω))))‖ ≤ 20 := by
    refine Filter.Eventually.of_forall fun ω p hp ↦ ?_
    have hnorm_e₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hnorm_e₁ : ‖e₁‖ = 1 := by simp [e₁]
    have hnorm_X₀ : ‖X₀ ω‖ = 1 := by cases ω <;> simp [X₀, hnorm_e₀]
    have hnorm_X_T : ‖X_T ω‖ ≤ 2 := by
      cases ω <;> simp [X_T, norm_smul, hnorm_e₁]
    have hnorm_E' : ‖E' p ω‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ ?_
      simp [E', norm_smul, hnorm_X₀]
    have hp_norm : ‖p‖ ≤ 2 := by
      rw [Real.norm_eq_abs, abs_of_pos hp.1]
      exact hp.2.le
    have hnorm_res : ‖(X_T ω - X₀ ω) - W (E p (X₀ ω))‖ ≤ 6 := by
      calc ‖(X_T ω - X₀ ω) - (p • X₀ ω + e₁)‖
          ≤ ‖X_T ω - X₀ ω‖ + ‖p • X₀ ω + e₁‖ := norm_sub_le _ _
        _ ≤ (‖X_T ω‖ + ‖X₀ ω‖) + (‖p • X₀ ω‖ + ‖e₁‖) :=
            add_le_add (norm_sub_le _ _) (norm_add_le _ _)
        _ = (‖X_T ω‖ + 1) + (‖p‖ * 1 + 1) := by rw [hnorm_X₀, norm_smul, hnorm_X₀, hnorm_e₁]
        _ ≤ (2 + 1) + (2 * 1 + 1) := by linarith
        _ = 6 := by norm_num
    have hcomp_op : ‖(ν' p ω).comp ((W' p ω).comp (E' p ω))‖ ≤ 1 := by
      simpa only [ν', W', ContinuousLinearMap.id_comp] using hnorm_E'
    have hinner_op : ‖innerSL ℝ ((X_T ω - X₀ ω) - W (E p (X₀ ω)))‖ ≤
        ‖(X_T ω - X₀ ω) - W (E p (X₀ ω))‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      simpa only [innerSL_apply_apply, Real.norm_eq_abs] using abs_real_inner_le_norm _ v
    calc ‖-((2 : ℕ) •
          (innerSL ℝ ((X_T ω - X₀ ω) - W (E p (X₀ ω)))).comp
            ((ν' p ω).comp ((W' p ω).comp (E' p ω))))‖
        = (2 : ℝ) * ‖(innerSL ℝ ((X_T ω - X₀ ω) - W (E p (X₀ ω)))).comp
            ((ν' p ω).comp ((W' p ω).comp (E' p ω)))‖ := by
          rw [norm_neg, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, norm_smul,
            Real.norm_of_nonneg (by norm_num)]
      _ ≤ 2 * (‖innerSL ℝ ((X_T ω - X₀ ω) - W (E p (X₀ ω)))‖ *
            ‖(ν' p ω).comp ((W' p ω).comp (E' p ω))‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by norm_num)
      _ ≤ 2 * (6 * 1) := by
          have h6 : ‖innerSL ℝ ((X_T ω - X₀ ω) - W (E p (X₀ ω)))‖ ≤ 6 := hinner_op.trans hnorm_res
          gcongr
      _ ≤ 20 := by norm_num
  have hfderiv_eq := fderiv_expectedVelocityLoss_encoder_apply
    (ϕ₀ := (1 : ℝ)) (s := Set.Ioo (0 : ℝ) 2) (bound := fun _ ↦ (20 : ℝ))
    (Ioo_mem_nhds (by norm_num) (by norm_num))
    (Filter.Eventually.of_forall fun _ ↦ (Measurable.of_discrete).aestronglyMeasurable)
    Integrable.of_finite
    (Measurable.of_discrete).aestronglyMeasurable
    hbound (integrable_const (20 : ℝ)) hE hW hν 1
  have hinner_val : ∀ ω : Bool,
      ⟪(X_T ω - X₀ ω) -
        ν_θ (flowTrajectory T (X₀ ω) (X_T ω) (tStep ω)) (tStep ω) (W (E 1 (X₀ ω))),
        ν' 1 ω (W' 1 ω (E' 1 ω 1))⟫ = -2 := by
    intro ω
    have he₀₀ : ⟪e₀, e₀⟫ = 1 := by simp [e₀]
    have he₁₀ : ⟪e₁, e₀⟫ = 0 := by simp [e₀, e₁, PiLp.inner_apply]
    cases ω
    · simp only [X_T, X₀, ν_θ, W, E, ν', W', E', Bool.false_eq_true, ↓reduceIte, one_smul,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self]
      rw [sub_neg_eq_add, sub_add_eq_sub_sub, inner_neg_right, inner_sub_left, inner_sub_left,
        inner_add_left, inner_neg_left, he₁₀, he₀₀]
      ring
    · simp only [X_T, X₀, ν_θ, W, E, ν', W', E', ↓reduceIte, one_smul,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self]
      rw [sub_add_eq_sub_sub, inner_sub_left, inner_sub_left, inner_sub_left, real_inner_smul_left,
        he₁₀, he₀₀]
      ring
  have hgrad4 : fderiv ℝ
      (fun p : ℝ ↦ expectedVelocityLoss P T ν_θ X₀ X_T tStep (fun ω ↦ W (E p (X₀ ω))))
      1 1 = 4 := by
    rw [hfderiv_eq]
    simp_rw [hinner_val]
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    norm_num
  have hγT : γ T = x_T := flowTrajectory_self (by norm_num : T ≠ 0) x₀ x_T
  have hγderiv : ∀ t ∈ Set.uIcc 0 T, HasDerivAt γ ((1 / T) • ν_θ (γ t) t yHat_exact) t :=
    fun t _ ↦ hasDerivAt_flowTrajectory T x₀ x_T t
  have hγode : γ 0 = odeSample T x_T (fun t ↦ ν_θ (γ t) t yHat_exact) :=
    ode_solution_eq_odeSample hγT hγderiv intervalIntegrable_const
  have hode_rec : odeSample T x_T (fun t ↦ ν_θ (γ t) t yHat_exact) = x₀ :=
    odeSample_eq_source_of_eq_flowVelocity (by norm_num : T ≠ 0) x₀ x_T fun _ _ ↦ rfl
  have heuler_rec : eulerSample T N ν_θ yHat_exact x_T = x₀ :=
    eulerSample_const_eq_source T (by norm_num : 0 < N) ν_θ yHat_exact x₀ x_T fun _ _ ↦ rfl
  exact ⟨P, T, N, X₀, X_T, tStep, E, W, ν_θ, γ, x₀, x_T, yHat_exact,
    inferInstance, by norm_num, by norm_num, hgrad4, hγT, hγderiv, hγode, hode_rec, heuler_rec⟩

end NonVacuityWitness

end Papers.arxiv_2601_12808

end
