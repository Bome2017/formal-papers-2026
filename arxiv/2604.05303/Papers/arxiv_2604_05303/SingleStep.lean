module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Lin, Christian Moya, Di Qi, Xuda Ye,
   "Jeffreys Flow: Robust Boltzmann Generators for Rare Event Sampling via Parallel Tempering
   Distillation", arXiv:2604.05303 (v1), https://arxiv.org/abs/2604.05303. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Single-Step Jeffreys Flow: Boltzmann Transport, Diffeomorphisms, and Distillation

This module formalizes Section III.A and the measure-level formulation of Section III.B of
*Jeffreys Flow: Robust Boltzmann Generators for Rare Event Sampling via Parallel Tempering
Distillation* (`arXiv:2604.05303v1`), covering Boltzmann distributions, pushforward densities and
exact reverse/forward Kullback–Leibler objectives under Euclidean diffeomorphisms, empirical
training objectives, the weighted Jeffreys divergence, and the Jeffreys distillation functional.

## Main declarations

- `Papers.«arxiv-2604.05303».boltzmannPartition`,
  `Papers.«arxiv-2604.05303».boltzmannMeasure`,
  `Papers.«arxiv-2604.05303».isProbabilityMeasure_boltzmannMeasure`,
  `Papers.«arxiv-2604.05303».boltzmannMeasure_eq_withDensity`,
  `Papers.«arxiv-2604.05303».llr_boltzmannMeasure_ae`: Boltzmann partition function
  $Z = \int e^{-U}\,\mathrm{d}\nu$, Boltzmann probability measure $\pi = \nu.\mathrm{tilted}(-U)$,
  density representation, and log-likelihood ratio between two Boltzmann distributions.
- `Papers.«arxiv-2604.05303».pushforwardDensity`,
  `Papers.«arxiv-2604.05303».reverseKLLossIntegrand`,
  `Papers.«arxiv-2604.05303».forwardKLLossIntegrand`,
  `Papers.«arxiv-2604.05303».log_pushforwardDensity_div_exp_eq_reverseKLLossIntegrand`,
  `Papers.«arxiv-2604.05303».log_exp_div_pushforwardDensity_eq_forwardKLLossIntegrand`,
  `Papers.«arxiv-2604.05303».empiricalReverseKLLoss`,
  `Papers.«arxiv-2604.05303».empiricalForwardKLLoss`,
  `Papers.«arxiv-2604.05303».empiricalJeffreysLoss`: pushforward change-of-variables density,
  pointwise log-ratio identities, and empirical reverse, forward, and weighted Jeffreys training
  objectives.
- `Papers.«arxiv-2604.05303».weightedJeffreysDiv`,
  `Papers.«arxiv-2604.05303».jeffreysDistillDiv`,
  `Papers.«arxiv-2604.05303».jeffreysDistillLoss`,
  `Papers.«arxiv-2604.05303».crossEntropy_eq_jeffreysDistillLoss_sub`,
  `Papers.«arxiv-2604.05303».jeffreysDistillDiv_zero_left_eq_zero_iff`: weighted Jeffreys
  divergence, distillation functional $\mathcal{L}_J[P] = \lambda_0 D_{\mathrm{KL}}(P \Vert \pi_1)
  + \lambda_1 D_{\mathrm{KL}}(\mu_1 \Vert P)$, cross-entropy decomposition, and the pure forward-KL
  minimizer $P_* = \mu_1$ when $\lambda_0 = 0$.
- `Papers.«arxiv-2604.05303».map_withDensity_eq_withDensity_pushforwardDensity`,
  `Papers.«arxiv-2604.05303».boltzmannMeasure_map_eq_withDensity_pushforwardDensity`,
  `Papers.«arxiv-2604.05303».det_fderiv_mul_det_fderiv_symm`,
  `Papers.«arxiv-2604.05303».abs_det_fderiv_symm_eq_inv`,
  `Papers.«arxiv-2604.05303».llr_boltzmannMeasure_map_boltzmannMeasure_ae_base`,
  `Papers.«arxiv-2604.05303».llr_boltzmannMeasure_map_boltzmannMeasure_ae`,
  `Papers.«arxiv-2604.05303».toReal_klDiv_boltzmannMeasure_map_eq_reverseKLLoss`,
  `Papers.«arxiv-2604.05303».toReal_klDiv_boltzmannMeasure_map_eq_forwardKLLoss`: measure-theoretic
  change-of-variables theorems on finite-dimensional real normed spaces with Haar measure, linking
  the pushforward Boltzmann measure and its reverse and forward KL divergences to the Fréchet
  Jacobian determinant $|\det F'(x)|$ and inverse Jacobian determinant $|\det (F^{-1})'(y)|$.

## Source correspondence

- Section III (`\label{section: single step}`), Subsection III.A:
  - Eq. (1) (`\label{eq: Fpi density}`): `pushforwardDensity`,
    `map_withDensity_eq_withDensity_pushforwardDensity`,
    `boltzmannMeasure_map_eq_withDensity_pushforwardDensity`.
  - Eq. (2) (`\label{eq: rKL}`): `reverseKLLossIntegrand`, `empiricalReverseKLLoss`,
    `log_pushforwardDensity_div_exp_eq_reverseKLLossIntegrand`,
    `log_normalized_pushforwardDensity_div_eq`,
    `llr_boltzmannMeasure_map_boltzmannMeasure_ae`,
    `toReal_klDiv_boltzmannMeasure_map_eq_reverseKLLoss`.
  - Eq. (3) (`\label{eq: fKL}`): `forwardKLLossIntegrand`, `empiricalForwardKLLoss`,
    `log_exp_div_pushforwardDensity_eq_forwardKLLossIntegrand`,
    `log_normalized_div_pushforwardDensity_eq`,
    `abs_det_fderiv_symm_eq_inv`,
    `toReal_klDiv_boltzmannMeasure_map_eq_forwardKLLoss`.
  - Eq. (4) (`\label{eq: Jdiv}`): `weightedJeffreysDiv`, `empiricalJeffreysLoss`.
- Section III.B:
  - Eq. (5) (`\label{eq: LJP}`): `jeffreysDistillDiv`, `jeffreysDistillLoss`,
    `crossEntropy_eq_jeffreysDistillLoss_sub`, `jeffreysDistillDiv_zero_left_eq_zero_iff`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2604_05303

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}

/-! ### Section III.A: Boltzmann Distributions and Pushforward Density Objectives -/

/-- The **Boltzmann partition function** $Z(U) = \int e^{-U(x)}\,\mathrm{d}\nu(x)$ of a potential
$U : \alpha \to \mathbb{R}$ with respect to a reference measure $\nu$. -/
noncomputable def boltzmannPartition (ν : Measure α) (U : α → ℝ) : ℝ :=
  ∫ x, Real.exp (-U x) ∂ν

/-- Definitional unfolding of `boltzmannPartition`. -/
theorem boltzmannPartition_def (ν : Measure α) (U : α → ℝ) :
    boltzmannPartition ν U = ∫ x, Real.exp (-U x) ∂ν := by
  rfl

/-- The **Boltzmann measure** $\pi(U) = \nu.\mathrm{tilted}(-U)$ with density
$e^{-U(x)} / \int e^{-U(z)}\,\mathrm{d}\nu(z)$ with respect to $\nu$. -/
noncomputable def boltzmannMeasure (ν : Measure α) (U : α → ℝ) : Measure α :=
  ν.tilted (-U)

/-- Definitional unfolding of `boltzmannMeasure`. -/
theorem boltzmannMeasure_def (ν : Measure α) (U : α → ℝ) :
    boltzmannMeasure ν U = ν.tilted (-U) := by
  rfl

/-- The Boltzmann partition function is strictly positive when $\nu$ is nonzero and $e^{-U}$ is
$\nu$-integrable. -/
theorem boltzmannPartition_pos {ν : Measure α} [NeZero ν] {U : α → ℝ}
    (hU : Integrable (fun x ↦ Real.exp (-U x)) ν) :
    0 < boltzmannPartition ν U :=
  integral_exp_pos (f := -U) hU

/-- The Boltzmann measure is a probability measure whenever $\nu$ is nonzero and $e^{-U}$ is
$\nu$-integrable. -/
theorem isProbabilityMeasure_boltzmannMeasure {ν : Measure α} [NeZero ν] {U : α → ℝ}
    (hU : Integrable (fun x ↦ Real.exp (-U x)) ν) :
    IsProbabilityMeasure (boltzmannMeasure ν U) :=
  isProbabilityMeasure_tilted (f := -U) hU

/-- The Boltzmann measure is a probability measure whenever its partition function is strictly
positive and $e^{-U}$ is $\nu$-integrable. -/
theorem isProbabilityMeasure_boltzmannMeasure_of_pos {ν : Measure α} {U : α → ℝ}
    (hZ : 0 < boltzmannPartition ν U) (hU : Integrable (fun x ↦ Real.exp (-U x)) ν) :
    IsProbabilityMeasure (boltzmannMeasure ν U) := by
  have : NeZero ν := ⟨by
    rintro rfl
    simp [boltzmannPartition] at hZ⟩
  exact isProbabilityMeasure_boltzmannMeasure hU

/-- Any Boltzmann measure is absolutely continuous with respect to its base measure $\nu$. -/
theorem boltzmannMeasure_absolutelyContinuous (ν : Measure α) (U : α → ℝ) :
    boltzmannMeasure ν U ≪ ν :=
  tilted_absolutelyContinuous ν (-U)

/-- The base measure $\nu$ is absolutely continuous with respect to `boltzmannMeasure ν U`
whenever $e^{-U}$ is $\nu$-integrable. -/
theorem absolutelyContinuous_boltzmannMeasure {ν : Measure α} {U : α → ℝ}
    (hU : Integrable (fun x ↦ Real.exp (-U x)) ν) :
    ν ≪ boltzmannMeasure ν U :=
  absolutelyContinuous_tilted (f := -U) hU

/-- Two Boltzmann measures with $\nu$-integrable Boltzmann factors are mutually absolutely
continuous. -/
theorem boltzmannMeasure_absolutelyContinuous_boltzmannMeasure {ν : Measure α} {U₀ U₁ : α → ℝ}
    (hU₁ : Integrable (fun x ↦ Real.exp (-U₁ x)) ν) :
    boltzmannMeasure ν U₀ ≪ boltzmannMeasure ν U₁ :=
  (boltzmannMeasure_absolutelyContinuous ν U₀).trans (absolutelyContinuous_boltzmannMeasure hU₁)

/-- The log-likelihood ratio between two Boltzmann distributions $\pi_0 = \nu.\mathrm{tilted}(-U_0)$
and $\pi_1 = \nu.\mathrm{tilted}(-U_1)$ satisfies
$\mathrm{llr}(\pi_0, \pi_1)(x) = U_1(x) - U_0(x) + \log Z(U_1) - \log Z(U_0)$ almost everywhere
with respect to $\nu$. -/
theorem llr_boltzmannMeasure_ae {ν : Measure α} [SigmaFinite ν] {U₀ U₁ : α → ℝ}
    (hU₀ : Integrable (fun x ↦ Real.exp (-U₀ x)) ν)
    (hU₁ : Integrable (fun x ↦ Real.exp (-U₁ x)) ν) :
    llr (boltzmannMeasure ν U₀) (boltzmannMeasure ν U₁) =ᵐ[ν]
      fun x ↦ U₁ x - U₀ x + Real.log (boltzmannPartition ν U₁) -
        Real.log (boltzmannPartition ν U₀) := by
  have h_ac₁ : ν ≪ ν.tilted (-U₁) := absolutelyContinuous_tilted (f := -U₁) hU₁
  have h_meas₀ : AEMeasurable (-U₀) (ν.tilted (-U₁)) :=
    (aemeasurable_of_aemeasurable_exp hU₀.1.aemeasurable).mono_ac
      (tilted_absolutelyContinuous ν (-U₁))
  have : SigmaFinite (ν.tilted (-U₁)) := by
    have := isZeroOrProbabilityMeasure_tilted (μ := ν) (f := -U₁)
    infer_instance
  have h_left := llr_tilted_left (μ := ν) (ν := ν.tilted (-U₁)) (f := -U₀) h_ac₁ hU₀ h_meas₀
  have h_right := llr_tilted_right (μ := ν) (ν := ν) (f := -U₁)
    Measure.AbsolutelyContinuous.rfl hU₁
  filter_upwards [h_left, h_right, llr_self ν] with x hx_left hx_right hx_self
  simp only [Pi.neg_apply] at hx_left hx_right
  simp only [Pi.zero_apply] at hx_self
  change llr (ν.tilted (-U₀)) (ν.tilted (-U₁)) x =
    U₁ x - U₀ x + Real.log (∫ z, Real.exp (-U₁ z) ∂ν) - Real.log (∫ z, Real.exp (-U₀ z) ∂ν)
  rw [hx_left, hx_right, hx_self]
  ring

/-- The **change-of-variables pushforward density**
$(F_\# \pi_0)(y) = \pi_0(F^{-1}(y)) / |\det \nabla F(F^{-1}(y))|$ of a base density $\pi_0$ along
an invertible transport map $F$ with inverse $F^{-1}$ and Jacobian determinant `jacDet`. -/
noncomputable def pushforwardDensity (π₀ : α → ℝ) (FInv : β → α) (jacDet : α → ℝ) (y : β) : ℝ :=
  π₀ (FInv y) / |jacDet (FInv y)|

/-- Definitional unfolding of `pushforwardDensity`. -/
@[simp, grind =]
theorem pushforwardDensity_apply (π₀ : α → ℝ) (FInv : β → α) (jacDet : α → ℝ) (y : β) :
    pushforwardDensity π₀ FInv jacDet y = π₀ (FInv y) / |jacDet (FInv y)| := by
  rfl

/-- The **single-sample reverse KL integrand**
$U_1(F(x)) - U_0(x) - \log |\det \nabla F(x)|$ for training a normalizing flow $F$ from potential
$U_0$ to potential $U_1$. -/
noncomputable def reverseKLLossIntegrand (U₀ : α → ℝ) (U₁ : β → ℝ) (F : α → β)
    (jacDet : α → ℝ) (x : α) : ℝ :=
  U₁ (F x) - U₀ x - Real.log |jacDet x|

/-- Definitional unfolding of `reverseKLLossIntegrand`. -/
@[simp, grind =]
theorem reverseKLLossIntegrand_apply (U₀ : α → ℝ) (U₁ : β → ℝ) (F : α → β)
    (jacDet : α → ℝ) (x : α) :
    reverseKLLossIntegrand U₀ U₁ F jacDet x = U₁ (F x) - U₀ x - Real.log |jacDet x| := by
  rfl

/-- The **single-sample forward KL integrand**
$U_0(F^{-1}(y)) - U_1(y) - \log |\det \nabla F^{-1}(y)|$ evaluated at target samples $y$. -/
noncomputable def forwardKLLossIntegrand (U₀ : α → ℝ) (U₁ : β → ℝ) (FInv : β → α)
    (jacDetInv : β → ℝ) (y : β) : ℝ :=
  U₀ (FInv y) - U₁ y - Real.log |jacDetInv y|

/-- Definitional unfolding of `forwardKLLossIntegrand`. -/
@[simp, grind =]
theorem forwardKLLossIntegrand_apply (U₀ : α → ℝ) (U₁ : β → ℝ) (FInv : β → α)
    (jacDetInv : β → ℝ) (y : β) :
    forwardKLLossIntegrand U₀ U₁ FInv jacDetInv y =
      U₀ (FInv y) - U₁ y - Real.log |jacDetInv y| := by
  rfl

/-- Pointwise identity relating the log-density ratio of the unnormalized pushforward density
$(F_\# e^{-U_0})(F(x)) / e^{-U_1(F(x))}$ to `reverseKLLossIntegrand`. -/
theorem log_pushforwardDensity_div_exp_eq_reverseKLLossIntegrand
    (U₀ : α → ℝ) (U₁ : β → ℝ) (F : α → β) (FInv : β → α) (jacDet : α → ℝ) (x : α)
    (hInv : FInv (F x) = x) (hDet : jacDet x ≠ 0) :
    Real.log (pushforwardDensity (fun z ↦ Real.exp (-U₀ z)) FInv jacDet (F x) /
        Real.exp (-U₁ (F x))) =
      reverseKLLossIntegrand U₀ U₁ F jacDet x := by
  have hAbs : |jacDet x| ≠ 0 := abs_ne_zero.mpr hDet
  rw [pushforwardDensity_apply, hInv, reverseKLLossIntegrand_apply,
    Real.log_div (div_ne_zero (Real.exp_ne_zero _) hAbs) (Real.exp_ne_zero _),
    Real.log_div (Real.exp_ne_zero _) hAbs, Real.log_exp, Real.log_exp]
  ring

/-- Pointwise identity relating the log-density ratio of the normalized Boltzmann pushforward
density $(F_\# \pi_0)(F(x)) / \pi_1(F(x))$ (with partition constants $Z_0, Z_1 > 0$) to
`reverseKLLossIntegrand` plus the constant $\log Z_1 - \log Z_0$. -/
theorem log_normalized_pushforwardDensity_div_eq
    (U₀ : α → ℝ) (U₁ : β → ℝ) (F : α → β) (FInv : β → α) (jacDet : α → ℝ)
    {Z₀ Z₁ : ℝ} (hZ₀ : 0 < Z₀) (hZ₁ : 0 < Z₁) (x : α)
    (hInv : FInv (F x) = x) (hDet : jacDet x ≠ 0) :
    Real.log (pushforwardDensity (fun z ↦ Real.exp (-U₀ z) / Z₀) FInv jacDet (F x) /
        (Real.exp (-U₁ (F x)) / Z₁)) =
      reverseKLLossIntegrand U₀ U₁ F jacDet x + Real.log Z₁ - Real.log Z₀ := by
  have hAbs : |jacDet x| ≠ 0 := abs_ne_zero.mpr hDet
  rw [pushforwardDensity_apply, hInv, reverseKLLossIntegrand_apply,
    Real.log_div (div_ne_zero (div_ne_zero (Real.exp_ne_zero _) hZ₀.ne') hAbs)
      (div_ne_zero (Real.exp_ne_zero _) hZ₁.ne'),
    Real.log_div (div_ne_zero (Real.exp_ne_zero _) hZ₀.ne') hAbs,
    Real.log_div (Real.exp_ne_zero _) hZ₀.ne',
    Real.log_div (Real.exp_ne_zero _) hZ₁.ne', Real.log_exp, Real.log_exp]
  ring

/-- Pointwise identity relating the log-density ratio of the unnormalized target density
$e^{-U_1(y)} / (F_\# e^{-U_0})(y)$ to `forwardKLLossIntegrand` when
$|\det \nabla F^{-1}(y)| = |\det \nabla F(F^{-1}(y))|^{-1}$. -/
theorem log_exp_div_pushforwardDensity_eq_forwardKLLossIntegrand
    (U₀ : α → ℝ) (U₁ : β → ℝ) (FInv : β → α) (jacDet : α → ℝ) (jacDetInv : β → ℝ) (y : β)
    (hDet : jacDet (FInv y) ≠ 0) (hInvDet : |jacDetInv y| = |jacDet (FInv y)|⁻¹) :
    Real.log (Real.exp (-U₁ y) /
        pushforwardDensity (fun z ↦ Real.exp (-U₀ z)) FInv jacDet y) =
      forwardKLLossIntegrand U₀ U₁ FInv jacDetInv y := by
  have hAbs : |jacDet (FInv y)| ≠ 0 := abs_ne_zero.mpr hDet
  rw [pushforwardDensity_apply, forwardKLLossIntegrand_apply, hInvDet, Real.log_inv,
    Real.log_div (Real.exp_ne_zero _) (div_ne_zero (Real.exp_ne_zero _) hAbs),
    Real.log_div (Real.exp_ne_zero _) hAbs, Real.log_exp, Real.log_exp]
  ring

/-- Pointwise identity relating the log-density ratio of the normalized target density
$\pi_1(y) / (F_\# \pi_0)(y)$ (with partition constants $Z_0, Z_1 > 0$) to
`forwardKLLossIntegrand` plus the constant $\log Z_0 - \log Z_1$. -/
theorem log_normalized_div_pushforwardDensity_eq
    (U₀ : α → ℝ) (U₁ : β → ℝ) (FInv : β → α) (jacDet : α → ℝ) (jacDetInv : β → ℝ)
    {Z₀ Z₁ : ℝ} (hZ₀ : 0 < Z₀) (hZ₁ : 0 < Z₁) (y : β)
    (hDet : jacDet (FInv y) ≠ 0) (hInvDet : |jacDetInv y| = |jacDet (FInv y)|⁻¹) :
    Real.log ((Real.exp (-U₁ y) / Z₁) /
        pushforwardDensity (fun z ↦ Real.exp (-U₀ z) / Z₀) FInv jacDet y) =
      forwardKLLossIntegrand U₀ U₁ FInv jacDetInv y + Real.log Z₀ - Real.log Z₁ := by
  have hAbs : |jacDet (FInv y)| ≠ 0 := abs_ne_zero.mpr hDet
  rw [pushforwardDensity_apply, forwardKLLossIntegrand_apply, hInvDet, Real.log_inv,
    Real.log_div (div_ne_zero (Real.exp_ne_zero _) hZ₁.ne')
      (div_ne_zero (div_ne_zero (Real.exp_ne_zero _) hZ₀.ne') hAbs),
    Real.log_div (div_ne_zero (Real.exp_ne_zero _) hZ₀.ne') hAbs,
    Real.log_div (Real.exp_ne_zero _) hZ₀.ne',
    Real.log_div (Real.exp_ne_zero _) hZ₁.ne', Real.log_exp, Real.log_exp]
  ring

/-- The **empirical reverse KL loss**
$\mathbb{E}_{X_0 \sim \mu_0}[U_1(F(X_0)) - U_0(X_0) - \log |\det \nabla F(X_0)|]$. -/
noncomputable def empiricalReverseKLLoss (μ₀ : Measure α) (U₀ : α → ℝ) (U₁ : β → ℝ)
    (F : α → β) (jacDet : α → ℝ) : ℝ :=
  ∫ x, reverseKLLossIntegrand U₀ U₁ F jacDet x ∂μ₀

/-- Definitional unfolding of `empiricalReverseKLLoss`. -/
theorem empiricalReverseKLLoss_def (μ₀ : Measure α) (U₀ : α → ℝ) (U₁ : β → ℝ)
    (F : α → β) (jacDet : α → ℝ) :
    empiricalReverseKLLoss μ₀ U₀ U₁ F jacDet =
      ∫ x, reverseKLLossIntegrand U₀ U₁ F jacDet x ∂μ₀ := by
  rfl

/-- The **empirical forward KL loss**
$\mathbb{E}_{X_1 \sim \mu_1}[U_0(F^{-1}(X_1)) - U_1(X_1) - \log |\det \nabla F^{-1}(X_1)|]$. -/
noncomputable def empiricalForwardKLLoss (μ₁ : Measure β) (U₀ : α → ℝ) (U₁ : β → ℝ)
    (FInv : β → α) (jacDetInv : β → ℝ) : ℝ :=
  ∫ y, forwardKLLossIntegrand U₀ U₁ FInv jacDetInv y ∂μ₁

/-- Definitional unfolding of `empiricalForwardKLLoss`. -/
theorem empiricalForwardKLLoss_def (μ₁ : Measure β) (U₀ : α → ℝ) (U₁ : β → ℝ)
    (FInv : β → α) (jacDetInv : β → ℝ) :
    empiricalForwardKLLoss μ₁ U₀ U₁ FInv jacDetInv =
      ∫ y, forwardKLLossIntegrand U₀ U₁ FInv jacDetInv y ∂μ₁ := by
  rfl

/-- The **empirical weighted Jeffreys loss** combining the empirical reverse and forward KL losses
with weights $\lambda_0, \lambda_1 \in \mathbb{R}$. -/
noncomputable def empiricalJeffreysLoss (lam₀ lam₁ : ℝ) (μ₀ : Measure α) (μ₁ : Measure β)
    (U₀ : α → ℝ) (U₁ : β → ℝ) (F : α → β) (FInv : β → α)
    (jacDet : α → ℝ) (jacDetInv : β → ℝ) : ℝ :=
  lam₀ * empiricalReverseKLLoss μ₀ U₀ U₁ F jacDet +
    lam₁ * empiricalForwardKLLoss μ₁ U₀ U₁ FInv jacDetInv

/-- Definitional unfolding of `empiricalJeffreysLoss`. -/
theorem empiricalJeffreysLoss_def (lam₀ lam₁ : ℝ) (μ₀ : Measure α) (μ₁ : Measure β)
    (U₀ : α → ℝ) (U₁ : β → ℝ) (F : α → β) (FInv : β → α)
    (jacDet : α → ℝ) (jacDetInv : β → ℝ) :
    empiricalJeffreysLoss lam₀ lam₁ μ₀ μ₁ U₀ U₁ F FInv jacDet jacDetInv =
      lam₀ * empiricalReverseKLLoss μ₀ U₀ U₁ F jacDet +
        lam₁ * empiricalForwardKLLoss μ₁ U₀ U₁ FInv jacDetInv := by
  rfl

/-! ### Section III.A & III.B: Weighted Jeffreys Divergence and Distillation Objective -/

/-- The **weighted Jeffreys divergence**
$\lambda_0 D_{\mathrm{KL}}(P \Vert Q) + \lambda_1 D_{\mathrm{KL}}(Q \Vert P)$ in $[0, \infty]$
between two measures $P$ and $Q$. -/
noncomputable def weightedJeffreysDiv (lam₀ lam₁ : ℝ≥0) (P Q : Measure α) : ℝ≥0∞ :=
  lam₀ * klDiv P Q + lam₁ * klDiv Q P

/-- Definitional unfolding of `weightedJeffreysDiv`. -/
theorem weightedJeffreysDiv_def (lam₀ lam₁ : ℝ≥0) (P Q : Measure α) :
    weightedJeffreysDiv lam₀ lam₁ P Q = lam₀ * klDiv P Q + lam₁ * klDiv Q P := by
  rfl

/-- At unit weights $\lambda_0 = \lambda_1 = 1$, `weightedJeffreysDiv` recovers
`InformationTheory.jeffreysDiv`. -/
@[simp, grind =]
theorem weightedJeffreysDiv_one_one (P Q : Measure α) :
    weightedJeffreysDiv 1 1 P Q = jeffreysDiv P Q := by
  simp [weightedJeffreysDiv, jeffreysDiv_def]

/-- Swapping the measures $P$ and $Q$ in `weightedJeffreysDiv` swaps the weights $\lambda_0$ and
$\lambda_1$. -/
theorem weightedJeffreysDiv_comm (lam₀ lam₁ : ℝ≥0) (P Q : Measure α) :
    weightedJeffreysDiv lam₀ lam₁ P Q = weightedJeffreysDiv lam₁ lam₀ Q P := by
  rw [weightedJeffreysDiv_def, weightedJeffreysDiv_def, add_comm]

/-- The weighted Jeffreys divergence from any $\sigma$-finite measure to itself is zero. -/
@[simp, grind =]
theorem weightedJeffreysDiv_self (lam₀ lam₁ : ℝ≥0) (P : Measure α) [SigmaFinite P] :
    weightedJeffreysDiv lam₀ lam₁ P P = 0 := by
  simp [weightedJeffreysDiv_def]

/-- For finite measures $P$ and $Q$ and weights $\lambda_0, \lambda_1$ not both zero,
`weightedJeffreysDiv lam₀ lam₁ P Q = 0` if and only if $P = Q$. -/
theorem weightedJeffreysDiv_eq_zero_iff {lam₀ lam₁ : ℝ≥0} {P Q : Measure α}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (hlam : 0 < lam₀ ∨ 0 < lam₁) :
    weightedJeffreysDiv lam₀ lam₁ P Q = 0 ↔ P = Q := by
  rw [weightedJeffreysDiv_def, add_eq_zero, mul_eq_zero, mul_eq_zero,
    ENNReal.coe_eq_zero, ENNReal.coe_eq_zero, klDiv_eq_zero_iff, klDiv_eq_zero_iff]
  rcases hlam with h₀ | h₁
  · exact ⟨fun h ↦ h.1.resolve_left h₀.ne', fun h ↦ ⟨Or.inr h, Or.inr h.symm⟩⟩
  · exact ⟨fun h ↦ (h.2.resolve_left h₁.ne').symm, fun h ↦ ⟨Or.inr h, Or.inr h.symm⟩⟩

/-- **Joint convexity of weighted Jeffreys divergence** on finite measures. -/
theorem weightedJeffreysDiv_smul_add_smul_le_add (lam₀ lam₁ : ℝ≥0)
    {P₁ P₂ Q₁ Q₂ : Measure α} [IsFiniteMeasure P₁] [IsFiniteMeasure P₂]
    [IsFiniteMeasure Q₁] [IsFiniteMeasure Q₂] {a b : ℝ≥0} (hab : a + b = 1) :
    weightedJeffreysDiv lam₀ lam₁ (a • P₁ + b • P₂) (a • Q₁ + b • Q₂) ≤
      a * weightedJeffreysDiv lam₀ lam₁ P₁ Q₁ + b * weightedJeffreysDiv lam₀ lam₁ P₂ Q₂ := by
  calc weightedJeffreysDiv lam₀ lam₁ (a • P₁ + b • P₂) (a • Q₁ + b • Q₂)
      ≤ lam₀ * (a * klDiv P₁ Q₁ + b * klDiv P₂ Q₂) +
          lam₁ * (a * klDiv Q₁ P₁ + b * klDiv Q₂ P₂) :=
        add_le_add (mul_le_mul_right (klDiv_smul_add_smul_le_add hab) _)
          (mul_le_mul_right (klDiv_smul_add_smul_le_add hab) _)
    _ = a * weightedJeffreysDiv lam₀ lam₁ P₁ Q₁ + b * weightedJeffreysDiv lam₀ lam₁ P₂ Q₂ := by
        simp only [weightedJeffreysDiv_def]; ring

/-- **Data-processing inequality for weighted Jeffreys divergence** along measurable maps. -/
theorem weightedJeffreysDiv_map_le (lam₀ lam₁ : ℝ≥0) {P Q : Measure α}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {g : α → β} (hg : Measurable g) :
    weightedJeffreysDiv lam₀ lam₁ (P.map g) (Q.map g) ≤ weightedJeffreysDiv lam₀ lam₁ P Q :=
  add_le_add (mul_le_mul_right (klDiv_map_le P Q hg) _)
    (mul_le_mul_right (klDiv_map_le Q P hg) _)

/-- The **Jeffreys distillation functional** in $[0, \infty]$:
$\mathcal{L}_J[P] = \lambda_0 D_{\mathrm{KL}}(P \Vert \pi_1) +
\lambda_1 D_{\mathrm{KL}}(\mu_1 \Vert P)$, where $\pi_1$ is the target distribution, $\mu_1$ is
the empirical reference distribution, and $P$ is the candidate pushforward distribution. -/
noncomputable def jeffreysDistillDiv (lam₀ lam₁ : ℝ≥0) (π₁ μ₁ P : Measure α) : ℝ≥0∞ :=
  lam₀ * klDiv P π₁ + lam₁ * klDiv μ₁ P

/-- Definitional unfolding of `jeffreysDistillDiv`. -/
theorem jeffreysDistillDiv_def (lam₀ lam₁ : ℝ≥0) (π₁ μ₁ P : Measure α) :
    jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ P = lam₀ * klDiv P π₁ + lam₁ * klDiv μ₁ P := by
  rfl

/-- When the empirical distribution equals the target ($\mu_1 = \pi_1$), `jeffreysDistillDiv`
coincides with `weightedJeffreysDiv lam₀ lam₁ P π₁`. -/
@[simp, grind =]
theorem jeffreysDistillDiv_same (lam₀ lam₁ : ℝ≥0) (π₁ P : Measure α) :
    jeffreysDistillDiv lam₀ lam₁ π₁ π₁ P = weightedJeffreysDiv lam₀ lam₁ P π₁ := by
  rfl

/-- Evaluated at $P = \mu_1$, the forward KL term in `jeffreysDistillDiv` vanishes and
$\mathcal{L}_J[\mu_1] = \lambda_0 D_{\mathrm{KL}}(\mu_1 \Vert \pi_1)$. -/
@[simp, grind =]
theorem jeffreysDistillDiv_self_right (lam₀ lam₁ : ℝ≥0) (π₁ μ₁ : Measure α) [SigmaFinite μ₁] :
    jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ μ₁ = lam₀ * klDiv μ₁ π₁ := by
  simp [jeffreysDistillDiv_def]

/-- The real-valued **Jeffreys distillation loss**
$\mathcal{L}_J[P] = \lambda_0 D_{\mathrm{KL}}(P \Vert \pi_1) +
\lambda_1 D_{\mathrm{KL}}(\mu_1 \Vert P)$ in $\mathbb{R}$. -/
noncomputable def jeffreysDistillLoss (lam₀ lam₁ : ℝ) (π₁ μ₁ P : Measure α) : ℝ :=
  lam₀ * (klDiv P π₁).toReal + lam₁ * (klDiv μ₁ P).toReal

/-- Definitional unfolding of `jeffreysDistillLoss`. -/
theorem jeffreysDistillLoss_def (lam₀ lam₁ : ℝ) (π₁ μ₁ P : Measure α) :
    jeffreysDistillLoss lam₀ lam₁ π₁ μ₁ P =
      lam₀ * (klDiv P π₁).toReal + lam₁ * (klDiv μ₁ P).toReal := by
  rfl

/-- Evaluated at $P = \mu_1$, the real-valued distillation loss satisfies
$\mathcal{L}_J[\mu_1] = \lambda_0 D_{\mathrm{KL}}(\mu_1 \Vert \pi_1)$. -/
@[simp, grind =]
theorem jeffreysDistillLoss_self_right (lam₀ lam₁ : ℝ) (π₁ μ₁ : Measure α) [SigmaFinite μ₁] :
    jeffreysDistillLoss lam₀ lam₁ π₁ μ₁ μ₁ = lam₀ * (klDiv μ₁ π₁).toReal := by
  simp [jeffreysDistillLoss_def]

/-- Conversion from `jeffreysDistillDiv` to `jeffreysDistillLoss` when both KL divergences are
finite. -/
theorem toReal_jeffreysDistillDiv (lam₀ lam₁ : ℝ≥0) {π₁ μ₁ P : Measure α}
    (h₁ : klDiv P π₁ ≠ ∞) (h₂ : klDiv μ₁ P ≠ ∞) :
    (jeffreysDistillDiv lam₀ lam₁ π₁ μ₁ P).toReal =
      jeffreysDistillLoss (lam₀ : ℝ) (lam₁ : ℝ) π₁ μ₁ P := by
  rw [jeffreysDistillDiv_def, jeffreysDistillLoss_def,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top h₁)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top h₂),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]

/-- **Chain rule for log-likelihood ratios**: for $\sigma$-finite measures $\mu \ll \nu$ and
$\nu \ll \rho$, $\mathrm{llr}(\mu, \rho) = \mathrm{llr}(\mu, \nu) + \mathrm{llr}(\nu, \rho)$
holds $\mu$-almost everywhere. -/
theorem llr_add_llr_ae {μ ν ρ : Measure α} [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]
    (hμν : μ ≪ ν) (hνρ : ν ≪ ρ) :
    (fun x ↦ llr μ ν x + llr ν ρ x) =ᵐ[μ] llr μ ρ := by
  have hμρ : μ ≪ ρ := hμν.trans hνρ
  filter_upwards [hμρ.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := ρ) hμν),
    Measure.rnDeriv_pos hμν, hμν.ae_le (Measure.rnDeriv_lt_top μ ν),
    hμν.ae_le (Measure.rnDeriv_pos hνρ), hμρ.ae_le (Measure.rnDeriv_lt_top ν ρ)] with
    x hmul hpos₁ hlt₁ hpos₂ hlt₂
  simp only [Pi.mul_apply] at hmul
  rw [llr, llr, llr, ← hmul, ENNReal.toReal_mul,
    Real.log_mul (ENNReal.toReal_pos hpos₁.ne' hlt₁.ne).ne'
      (ENNReal.toReal_pos hpos₂.ne' hlt₂.ne).ne']

/-- **Cross-entropy decomposition of the Jeffreys distillation functional**: for probability
measures $P, \pi_1, \mu_1$ with $\mu_1 \ll P$, $P \ll \pi_1$, and integrable log-likelihood ratios,
$\lambda_0 \int \mathrm{llr}(P, \pi_1)\,\mathrm{d}P +
\lambda_1 \int (-\mathrm{llr}(P, \pi_1))\,\mathrm{d}\mu_1 =
\mathcal{L}_J[P] - \lambda_1 D_{\mathrm{KL}}(\mu_1 \Vert \pi_1)$, so the two functionals differ by
the $P$-independent constant $-\lambda_1 D_{\mathrm{KL}}(\mu_1 \Vert \pi_1)$. -/
theorem crossEntropy_neg_llr_eq_jeffreysDistillLoss_sub (lam₀ lam₁ : ℝ)
    {π₁ μ₁ P : Measure α} [IsProbabilityMeasure π₁] [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure P] (hμP : μ₁ ≪ P) (hPπ : P ≪ π₁)
    (hint_μP : Integrable (llr μ₁ P) μ₁) (hint_μπ : Integrable (llr μ₁ π₁) μ₁) :
    lam₀ * ∫ x, llr P π₁ x ∂P + lam₁ * ∫ x, (-llr P π₁ x) ∂μ₁ =
      jeffreysDistillLoss lam₀ lam₁ π₁ μ₁ P - lam₁ * (klDiv μ₁ π₁).toReal := by
  have hμπ : μ₁ ≪ π₁ := hμP.trans hPπ
  have h_chain : (fun x ↦ -llr P π₁ x) =ᵐ[μ₁] fun x ↦ llr μ₁ P x - llr μ₁ π₁ x := by
    filter_upwards [llr_add_llr_ae hμP hPπ] with x hx
    linarith
  rw [integral_congr_ae h_chain, integral_sub hint_μP hint_μπ, jeffreysDistillLoss_def,
    toReal_klDiv_of_measure_eq hPπ (by simp), toReal_klDiv_of_measure_eq hμP (by simp),
    toReal_klDiv_of_measure_eq hμπ (by simp)]
  ring

/-- **Cross-entropy decomposition with $\mathrm{llr}(\pi_1, P)$**: for probability measures
$P, \pi_1, \mu_1$ with $\mu_1 \ll P$, $P \ll \pi_1$, and integrable log-likelihood ratios,
$\lambda_0 \int \mathrm{llr}(P, \pi_1)\,\mathrm{d}P +
\lambda_1 \int \mathrm{llr}(\pi_1, P)\,\mathrm{d}\mu_1 =
\mathcal{L}_J[P] - \lambda_1 D_{\mathrm{KL}}(\mu_1 \Vert \pi_1)$. -/
theorem crossEntropy_eq_jeffreysDistillLoss_sub (lam₀ lam₁ : ℝ)
    {π₁ μ₁ P : Measure α} [IsProbabilityMeasure π₁] [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure P] (hμP : μ₁ ≪ P) (hPπ : P ≪ π₁)
    (hint_μP : Integrable (llr μ₁ P) μ₁) (hint_μπ : Integrable (llr μ₁ π₁) μ₁) :
    lam₀ * ∫ x, llr P π₁ x ∂P + lam₁ * ∫ x, llr π₁ P x ∂μ₁ =
      jeffreysDistillLoss lam₀ lam₁ π₁ μ₁ P - lam₁ * (klDiv μ₁ π₁).toReal := by
  have h_neg : llr π₁ P =ᵐ[μ₁] fun x ↦ -llr P π₁ x := by
    filter_upwards [hμP.ae_le (neg_llr hPπ)] with x hx
    exact hx.symm
  rw [integral_congr_ae h_neg]
  exact crossEntropy_neg_llr_eq_jeffreysDistillLoss_sub lam₀ lam₁ hμP hPπ hint_μP hint_μπ

/-- **Pure forward-KL minimizer ($\lambda_0 = 0$)**: when $\lambda_0 = 0$ and $\lambda_1 > 0$,
$\mathcal{L}_J[P] = 0$ if and only if $P = \mu_1$, so a flow trained exclusively with the forward
KL divergence has unique global minimizer $P_* = \mu_1$. -/
theorem jeffreysDistillDiv_zero_left_eq_zero_iff {lam₁ : ℝ≥0} (hlam₁ : 0 < lam₁)
    {π₁ μ₁ P : Measure α} [IsFiniteMeasure μ₁] [IsFiniteMeasure P] :
    jeffreysDistillDiv 0 lam₁ π₁ μ₁ P = 0 ↔ P = μ₁ := by
  rw [jeffreysDistillDiv_def, ENNReal.coe_zero, zero_mul, zero_add, mul_eq_zero,
    ENNReal.coe_eq_zero, or_iff_right hlam₁.ne', klDiv_eq_zero_iff, eq_comm]

/-- Any Boltzmann measure `boltzmannMeasure ν U` equals `ν.withDensity` for the normalized
Boltzmann density `x ↦ ENNReal.ofReal (Real.exp (-U x) / boltzmannPartition ν U)`. -/
theorem boltzmannMeasure_eq_withDensity (ν : Measure α) (U : α → ℝ) :
    boltzmannMeasure ν U =
      ν.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-U x) / boltzmannPartition ν U)) := by
  rw [boltzmannMeasure_def, tilted_eq_withDensity_nnreal]
  congr 1
  ext x
  have hnonneg : 0 ≤ Real.exp (-U x) / boltzmannPartition ν U :=
    div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  rw [ENNReal.ofReal_eq_coe_nnreal hnonneg]
  rfl

/-! ### Section III.A: Euclidean Diffeomorphism Change of Variables (Eqs. 1–3) -/

section DiffeomorphismChangeOfVariables

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Chain rule for inverse Jacobian determinants**: for a bijection $F : E \simeq E$ whose
forward and inverse maps have Fréchet derivatives $F'$ and $(F^{-1})'$,
$\det F'(F^{-1}(y)) \cdot \det (F^{-1})'(y) = 1$. -/
theorem det_fderiv_mul_det_fderiv_symm {F : E ≃ E} {F' FInv' : E → E →L[ℝ] E}
    (hF' : ∀ x, HasFDerivAt F (F' x) x)
    (hFInv' : ∀ y, HasFDerivAt F.symm (FInv' y) y) (y : E) :
    (F' (F.symm y)).det * (FInv' y).det = 1 := by
  have hcomp : HasFDerivAt (F ∘ F.symm) ((F' (F.symm y)).comp (FInv' y)) y :=
    (hF' (F.symm y)).comp y (hFInv' y)
  have hid : F ∘ F.symm = id := funext F.apply_symm_apply
  rw [hid] at hcomp
  have heq : (F' (F.symm y)).comp (FInv' y) = ContinuousLinearMap.id ℝ E :=
    hcomp.unique (hasFDerivAt_id y)
  have h := congrArg ContinuousLinearMap.det heq
  simpa [ContinuousLinearMap.det, LinearMap.det_comp] using h

/-- **Inverse Jacobian determinant identity**: for a bijection $F : E \simeq E$ whose forward and
inverse maps have Fréchet derivatives $F'$ and $(F^{-1})'$,
$|\det (F^{-1})'(y)| = |\det F'(F^{-1}(y))|^{-1}$. -/
theorem abs_det_fderiv_symm_eq_inv {F : E ≃ E} {F' FInv' : E → E →L[ℝ] E}
    (hF' : ∀ x, HasFDerivAt F (F' x) x)
    (hFInv' : ∀ y, HasFDerivAt F.symm (FInv' y) y) (y : E) :
    |(FInv' y).det| = |(F' (F.symm y)).det|⁻¹ := by
  have habs : |(F' (F.symm y)).det| * |(FInv' y).det| = 1 := by
    rw [← abs_mul, det_fderiv_mul_det_fderiv_symm hF' hFInv' y, abs_one]
  exact eq_inv_of_mul_eq_one_right habs

variable [MeasurableSpace E] [BorelSpace E]

private lemma measurable_of_hasFDerivAt {F : E → E} {F' : E → E →L[ℝ] E}
    (hF' : ∀ x, HasFDerivAt F (F' x) x) : Measurable F :=
  (continuous_iff_continuousAt.mpr fun x ↦ (hF' x).continuousAt).measurable

variable [FiniteDimensional ℝ E]

private lemma measurable_symm_of_hasFDerivAt {F : E ≃ E} {F' : E → E →L[ℝ] E}
    (hF' : ∀ x, HasFDerivAt F (F' x) x) : Measurable F.symm := by
  intro s hs
  rw [← F.image_eq_preimage_symm]
  exact measurable_image_of_fderivWithin hs (fun x _ ↦ (hF' x).hasFDerivWithinAt)
    F.injective.injOn

private lemma quasiMeasurePreserving_symm_of_hasFDerivAt {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : E ≃ E} {F' : E → E →L[ℝ] E} (hF' : ∀ x, HasFDerivAt F (F' x) x) :
    QuasiMeasurePreserving F.symm μ μ := by
  refine ⟨(measurable_symm_of_hasFDerivAt hF').aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_⟩
  rw [Measure.map_apply (measurable_symm_of_hasFDerivAt hF') hs, ← F.image_eq_preimage_symm]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
    (fun x _ ↦ (hF' x).differentiableAt.differentiableWithinAt) hμs

private lemma quasiMeasurePreserving_of_hasFDerivAt {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : E ≃ E} {F' : E → E →L[ℝ] E}
    (hF' : ∀ x, HasFDerivAt F (F' x) x) (hdet : ∀ x, (F' x).det ≠ 0) :
    QuasiMeasurePreserving F μ μ := by
  have hF_meas : Measurable F := measurable_of_hasFDerivAt hF'
  refine ⟨hF_meas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_⟩
  rw [Measure.map_apply hF_meas hs]
  have hlin : ∫⁻ x in F ⁻¹' s, ENNReal.ofReal |(F' x).det| ∂μ = 0 := by
    rw [lintegral_abs_det_fderiv_eq_addHaar_image μ (hF_meas hs)
      (fun x _ ↦ (hF' x).hasFDerivWithinAt) F.injective.injOn,
      F.surjective.image_preimage, hμs]
  have hae_zero : (fun x ↦ ENNReal.ofReal |(F' x).det|) =ᵐ[μ.restrict (F ⁻¹' s)] 0 :=
    (lintegral_eq_zero_iff' (aemeasurable_ofReal_abs_det_fderivWithin μ (hF_meas hs)
      (fun x _ ↦ (hF' x).hasFDerivWithinAt))).mp hlin
  have h_empty : ∀ᵐ x ∂μ.restrict (F ⁻¹' s), False := by
    filter_upwards [hae_zero] with x hx
    exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (hdet x))).ne' hx
  rw [ae_iff] at h_empty
  simpa [Measure.restrict_apply_univ] using h_empty

private lemma aemeasurable_ofReal_pushforward_boltzmann {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : E ≃ E} {F' : E → E →L[ℝ] E}
    (hF' : ∀ x, HasFDerivAt F (F' x) x) (hdet : ∀ x, (F' x).det ≠ 0)
    {U₀ : E → ℝ} (hU₀ : Integrable (fun x ↦ Real.exp (-U₀ x)) μ) :
    AEMeasurable (fun y ↦ ENNReal.ofReal
      (pushforwardDensity (fun x ↦ Real.exp (-U₀ x) / boltzmannPartition μ U₀)
        F.symm (fun x ↦ (F' x).det) y)) μ := by
  have hqmp := quasiMeasurePreserving_symm_of_hasFDerivAt (μ := μ) hF'
  have hnum : AEMeasurable
      (fun y ↦ ENNReal.ofReal (Real.exp (-U₀ (F.symm y)) / boltzmannPartition μ U₀)) μ :=
    ((hU₀.aemeasurable.comp_quasiMeasurePreserving hqmp).div_const
      (boltzmannPartition μ U₀)).ennreal_ofReal
  have hdet_ae : AEMeasurable (fun x ↦ ENNReal.ofReal |(F' x).det|) μ := by
    simpa [Measure.restrict_univ] using
      aemeasurable_ofReal_abs_det_fderivWithin μ MeasurableSet.univ
        (fun x _ ↦ (hF' x).hasFDerivWithinAt)
  have hdiv := hnum.div (hdet_ae.comp_quasiMeasurePreserving hqmp)
  refine hdiv.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [pushforwardDensity_apply, ENNReal.ofReal_div_of_pos (abs_pos.mpr (hdet (F.symm y)))]
  rfl

private lemma absolutelyContinuous_boltzmannMeasure_map {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : E ≃ E} {F' : E → E →L[ℝ] E} (hF' : ∀ x, HasFDerivAt F (F' x) x)
    {U₀ : E → ℝ} (hU₀ : Integrable (fun x ↦ Real.exp (-U₀ x)) μ) :
    μ ≪ (boltzmannMeasure μ U₀).map F := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_
  have hF_meas : Measurable F := measurable_of_hasFDerivAt hF'
  rw [Measure.map_apply hF_meas hs] at hzero
  have hpre : μ (F ⁻¹' s) = 0 := absolutelyContinuous_boltzmannMeasure hU₀ hzero
  have h1 : (μ.map F.symm) (F ⁻¹' s) = 0 :=
    (quasiMeasurePreserving_symm_of_hasFDerivAt (μ := μ) hF').absolutelyContinuous hpre
  rw [Measure.map_apply (measurable_symm_of_hasFDerivAt hF') (hF_meas hs)] at h1
  have hset : F.symm ⁻¹' (F ⁻¹' s) = s := by ext y; simp
  rwa [hset] at h1

/-- **Pushforward density under a differentiable bijection (change of variables)**:
for a Haar measure $\mu$ on a finite-dimensional real normed space $E$ and a bijection
$F : E \simeq E$ with Fréchet derivative $F'(x)$ satisfying $\det F'(x) \ne 0$ everywhere,
the pushforward of `μ.withDensity (fun x ↦ ENNReal.ofReal (π₀ x))` along $F$ has density
`pushforwardDensity π₀ F.symm (fun x ↦ (F' x).det)` with respect to $\mu$. -/
theorem map_withDensity_eq_withDensity_pushforwardDensity {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : E ≃ E} {F' : E → E →L[ℝ] E}
    (hF' : ∀ x, HasFDerivAt F (F' x) x) (hdet : ∀ x, (F' x).det ≠ 0)
    (π₀ : E → ℝ) :
    (μ.withDensity (fun x ↦ ENNReal.ofReal (π₀ x))).map F =
      μ.withDensity (fun y ↦ ENNReal.ofReal
        (pushforwardDensity π₀ F.symm (fun x ↦ (F' x).det) y)) := by
  have hF_meas : Measurable F := measurable_of_hasFDerivAt hF'
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hF_meas hs, withDensity_apply _ (hF_meas hs), withDensity_apply _ hs]
  have hs_eq : F '' (F ⁻¹' s) = s := F.surjective.image_preimage s
  conv_rhs => rw [← hs_eq]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μ (hF_meas hs)
    (fun x _ ↦ (hF' x).hasFDerivWithinAt) F.injective.injOn]
  refine setLIntegral_congr_fun (hF_meas hs) fun x _ ↦ ?_
  rw [pushforwardDensity_apply, F.symm_apply_apply, ← ENNReal.ofReal_mul (abs_nonneg _),
    mul_div_cancel₀ _ (abs_ne_zero.mpr (hdet x))]

/-- **Boltzmann pushforward density under a diffeomorphism**:
pushing forward `boltzmannMeasure μ U₀` along a differentiable bijection $F : E \simeq E$ with
nonvanishing Jacobian determinant yields the measure with density
$(F_\# \pi_0)(y) = \frac{e^{-U_0(F^{-1}(y))}}{Z(U_0)\,|\det \nabla F(F^{-1}(y))|}$
with respect to the Haar measure $\mu$. -/
theorem boltzmannMeasure_map_eq_withDensity_pushforwardDensity {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : E ≃ E} {F' : E → E →L[ℝ] E}
    (hF' : ∀ x, HasFDerivAt F (F' x) x) (hdet : ∀ x, (F' x).det ≠ 0)
    (U₀ : E → ℝ) :
    (boltzmannMeasure μ U₀).map F =
      μ.withDensity (fun y ↦ ENNReal.ofReal
        (pushforwardDensity (fun x ↦ Real.exp (-U₀ x) / boltzmannPartition μ U₀)
          F.symm (fun x ↦ (F' x).det) y)) := by
  rw [boltzmannMeasure_eq_withDensity]
  exact map_withDensity_eq_withDensity_pushforwardDensity hF' hdet _

/-- **Log-likelihood ratio of a pushed-forward Boltzmann measure (in target coordinates)**:
for Haar measure $\mu$ and a differentiable bijection $F : E \simeq E$ with nonvanishing Jacobian
determinant, $\mathrm{llr}(F_\# \pi_0, \pi_1)(y) =
U_1(y) - U_0(F^{-1}(y)) - \log |\det F'(F^{-1}(y))| + \log Z(U_1) - \log Z(U_0)$
holds $\mu$-almost everywhere. -/
theorem llr_boltzmannMeasure_map_boltzmannMeasure_ae_base {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : E ≃ E} {F' : E → E →L[ℝ] E}
    (hF' : ∀ x, HasFDerivAt F (F' x) x) (hdet : ∀ x, (F' x).det ≠ 0)
    {U₀ U₁ : E → ℝ}
    (hU₀ : Integrable (fun x ↦ Real.exp (-U₀ x)) μ)
    (hU₁ : Integrable (fun x ↦ Real.exp (-U₁ x)) μ) :
    llr ((boltzmannMeasure μ U₀).map F) (boltzmannMeasure μ U₁) =ᵐ[μ]
      fun y ↦ reverseKLLossIntegrand U₀ U₁ F (fun z ↦ (F' z).det) (F.symm y) +
        Real.log (boltzmannPartition μ U₁) - Real.log (boltzmannPartition μ U₀) := by
  have hZ₀ : 0 < boltzmannPartition μ U₀ := boltzmannPartition_pos hU₀
  have hZ₁ : 0 < boltzmannPartition μ U₁ := boltzmannPartition_pos hU₁
  have hF_meas : Measurable F := measurable_of_hasFDerivAt hF'
  have : IsProbabilityMeasure (boltzmannMeasure μ U₀) := isProbabilityMeasure_boltzmannMeasure hU₀
  have : IsProbabilityMeasure ((boltzmannMeasure μ U₀).map F) :=
    ⟨by rw [Measure.map_apply hF_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let g₀ : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal
    (pushforwardDensity (fun x ↦ Real.exp (-U₀ x) / boltzmannPartition μ U₀)
      F.symm (fun x ↦ (F' x).det) y)
  let g₁ : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (-U₁ y) / boltzmannPartition μ U₁)
  have hmap : (boltzmannMeasure μ U₀).map F = μ.withDensity g₀ :=
    boltzmannMeasure_map_eq_withDensity_pushforwardDensity hF' hdet U₀
  have hboltz₁ : boltzmannMeasure μ U₁ = μ.withDensity g₁ := boltzmannMeasure_eq_withDensity μ U₁
  have hg₀_meas : AEMeasurable g₀ μ := aemeasurable_ofReal_pushforward_boltzmann hF' hdet hU₀
  have hg₁_meas : AEMeasurable g₁ μ :=
    (hU₁.aemeasurable.div_const (boltzmannPartition μ U₁)).ennreal_ofReal
  have hg₁_ne_zero : ∀ᵐ y ∂μ, g₁ y ≠ 0 := Filter.Eventually.of_forall fun _ ↦
    (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) hZ₁)).ne'
  have hg₁_ne_top : ∀ᵐ y ∂μ, g₁ y ≠ ∞ := Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top
  have : SigmaFinite (μ.withDensity g₀) := by rw [← hmap]; infer_instance
  filter_upwards [Measure.rnDeriv_withDensity_right (μ.withDensity g₀) μ hg₁_meas hg₁_ne_zero
    hg₁_ne_top, Measure.rnDeriv_withDensity₀ μ hg₀_meas] with y hy_right hy_left
  rw [llr, hmap, hboltz₁, hy_right, hy_left]
  have hp₀ : 0 ≤ pushforwardDensity (fun x ↦ Real.exp (-U₀ x) / boltzmannPartition μ U₀)
      F.symm (fun x ↦ (F' x).det) y :=
    div_nonneg (div_nonneg (Real.exp_pos _).le hZ₀.le) (abs_nonneg _)
  have hp₁ : 0 ≤ Real.exp (-U₁ y) / boltzmannPartition μ U₁ :=
    div_nonneg (Real.exp_pos _).le hZ₁.le
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp₁,
    ENNReal.toReal_ofReal hp₀, inv_mul_eq_div]
  have hlog := log_normalized_pushforwardDensity_div_eq U₀ U₁ F F.symm (fun z ↦ (F' z).det)
    hZ₀ hZ₁ (F.symm y) (F.symm_apply_apply _) (hdet (F.symm y))
  simpa [F.apply_symm_apply] using hlog

/-- **Log-likelihood ratio of a pushed-forward Boltzmann measure (in base coordinates)**:
$\mathrm{llr}(F_\# \pi_0, \pi_1)(F(x)) =
U_1(F(x)) - U_0(x) - \log |\det F'(x)| + \log Z(U_1) - \log Z(U_0)$
holds $\pi_0$-almost everywhere. -/
theorem llr_boltzmannMeasure_map_boltzmannMeasure_ae {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : E ≃ E} {F' : E → E →L[ℝ] E}
    (hF' : ∀ x, HasFDerivAt F (F' x) x) (hdet : ∀ x, (F' x).det ≠ 0)
    {U₀ U₁ : E → ℝ}
    (hU₀ : Integrable (fun x ↦ Real.exp (-U₀ x)) μ)
    (hU₁ : Integrable (fun x ↦ Real.exp (-U₁ x)) μ) :
    ∀ᵐ x ∂(boltzmannMeasure μ U₀),
      llr ((boltzmannMeasure μ U₀).map F) (boltzmannMeasure μ U₁) (F x) =
        reverseKLLossIntegrand U₀ U₁ F (fun z ↦ (F' z).det) x +
          Real.log (boltzmannPartition μ U₁) - Real.log (boltzmannPartition μ U₀) := by
  have hqmp := quasiMeasurePreserving_of_hasFDerivAt (μ := μ) hF' hdet
  have hbase := hqmp.ae (llr_boltzmannMeasure_map_boltzmannMeasure_ae_base hF' hdet hU₀ hU₁)
  filter_upwards [(boltzmannMeasure_absolutelyContinuous μ U₀).ae_le hbase] with x hx
  simpa [F.symm_apply_apply] using hx

/-- **Exact reverse KL divergence formula under a Euclidean diffeomorphism**:
for a Haar measure $\mu$ on a finite-dimensional real normed space $E$ and a differentiable
bijection $F : E \simeq E$ with nonvanishing Jacobian determinant,
$D_{\mathrm{KL}}(F_\# \pi_0 \Vert \pi_1) =
\mathbb{E}_{X_0 \sim \pi_0}[U_1(F(X_0)) - U_0(X_0) - \log |\det F'(X_0)|] +
\log Z(U_1) - \log Z(U_0)$. -/
theorem toReal_klDiv_boltzmannMeasure_map_eq_reverseKLLoss {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : E ≃ E} {F' : E → E →L[ℝ] E}
    (hF' : ∀ x, HasFDerivAt F (F' x) x) (hdet : ∀ x, (F' x).det ≠ 0)
    {U₀ U₁ : E → ℝ}
    (hU₀ : Integrable (fun x ↦ Real.exp (-U₀ x)) μ)
    (hU₁ : Integrable (fun x ↦ Real.exp (-U₁ x)) μ)
    (hInt : Integrable (reverseKLLossIntegrand U₀ U₁ F (fun x ↦ (F' x).det))
      (boltzmannMeasure μ U₀)) :
    (klDiv ((boltzmannMeasure μ U₀).map F) (boltzmannMeasure μ U₁)).toReal =
      empiricalReverseKLLoss (boltzmannMeasure μ U₀) U₀ U₁ F (fun x ↦ (F' x).det) +
        Real.log (boltzmannPartition μ U₁) - Real.log (boltzmannPartition μ U₀) := by
  have hF_meas : Measurable F := measurable_of_hasFDerivAt hF'
  have : IsProbabilityMeasure (boltzmannMeasure μ U₀) := isProbabilityMeasure_boltzmannMeasure hU₀
  have : IsProbabilityMeasure (boltzmannMeasure μ U₁) := isProbabilityMeasure_boltzmannMeasure hU₁
  have : IsProbabilityMeasure ((boltzmannMeasure μ U₀).map F) :=
    ⟨by rw [Measure.map_apply hF_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hac : (boltzmannMeasure μ U₀).map F ≪ boltzmannMeasure μ U₁ := by
    rw [boltzmannMeasure_map_eq_withDensity_pushforwardDensity hF' hdet U₀]
    exact (withDensity_absolutelyContinuous _ _).trans (absolutelyContinuous_boltzmannMeasure hU₁)
  rw [toReal_klDiv_of_measure_eq hac (by simp),
    integral_map hF_meas.aemeasurable (measurable_llr _ _).aestronglyMeasurable,
    integral_congr_ae (llr_boltzmannMeasure_map_boltzmannMeasure_ae hF' hdet hU₀ hU₁)]
  have h1 : Integrable (fun x ↦ reverseKLLossIntegrand U₀ U₁ F (fun z ↦ (F' z).det) x +
      Real.log (boltzmannPartition μ U₁)) (boltzmannMeasure μ U₀) :=
    hInt.add (integrable_const _)
  rw [integral_sub h1 (integrable_const _), integral_add hInt (integrable_const _),
    integral_const, integral_const]
  simp [empiricalReverseKLLoss_def]

/-- **Exact forward KL divergence formula under a Euclidean diffeomorphism**:
for a Haar measure $\mu$ on a finite-dimensional real normed space $E$ and a differentiable
bijection $F : E \simeq E$ whose forward and inverse maps have Fréchet derivatives $F'$ and
$(F^{-1})'$,
$D_{\mathrm{KL}}(\pi_1 \Vert F_\# \pi_0) =
\mathbb{E}_{X_1 \sim \pi_1}[U_0(F^{-1}(X_1)) - U_1(X_1) - \log |\det (F^{-1})'(X_1)|] +
\log Z(U_0) - \log Z(U_1)$. -/
theorem toReal_klDiv_boltzmannMeasure_map_eq_forwardKLLoss {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : E ≃ E} {F' FInv' : E → E →L[ℝ] E}
    (hF' : ∀ x, HasFDerivAt F (F' x) x)
    (hFInv' : ∀ y, HasFDerivAt F.symm (FInv' y) y)
    {U₀ U₁ : E → ℝ}
    (hU₀ : Integrable (fun x ↦ Real.exp (-U₀ x)) μ)
    (hU₁ : Integrable (fun x ↦ Real.exp (-U₁ x)) μ)
    (hInt : Integrable (forwardKLLossIntegrand U₀ U₁ F.symm (fun y ↦ (FInv' y).det))
      (boltzmannMeasure μ U₁)) :
    (klDiv (boltzmannMeasure μ U₁) ((boltzmannMeasure μ U₀).map F)).toReal =
      empiricalForwardKLLoss (boltzmannMeasure μ U₁) U₀ U₁ F.symm (fun y ↦ (FInv' y).det) +
        Real.log (boltzmannPartition μ U₀) - Real.log (boltzmannPartition μ U₁) := by
  have hdet : ∀ x, (F' x).det ≠ 0 := fun x hx ↦ by
    have hmul := det_fderiv_mul_det_fderiv_symm hF' hFInv' (F x)
    rw [F.symm_apply_apply, hx, zero_mul] at hmul
    exact zero_ne_one hmul
  have hF_meas : Measurable F := measurable_of_hasFDerivAt hF'
  have : IsProbabilityMeasure (boltzmannMeasure μ U₀) := isProbabilityMeasure_boltzmannMeasure hU₀
  have : IsProbabilityMeasure (boltzmannMeasure μ U₁) := isProbabilityMeasure_boltzmannMeasure hU₁
  have : IsProbabilityMeasure ((boltzmannMeasure μ U₀).map F) :=
    ⟨by rw [Measure.map_apply hF_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hac_rev : (boltzmannMeasure μ U₀).map F ≪ boltzmannMeasure μ U₁ := by
    rw [boltzmannMeasure_map_eq_withDensity_pushforwardDensity hF' hdet U₀]
    exact (withDensity_absolutelyContinuous _ _).trans (absolutelyContinuous_boltzmannMeasure hU₁)
  have hac_fwd : boltzmannMeasure μ U₁ ≪ (boltzmannMeasure μ U₀).map F :=
    (boltzmannMeasure_absolutelyContinuous μ U₁).trans
      (absolutelyContinuous_boltzmannMeasure_map hF' hU₀)
  have hllr_fwd : llr (boltzmannMeasure μ U₁) ((boltzmannMeasure μ U₀).map F) =ᵐ[
      boltzmannMeasure μ U₁]
      fun y ↦ forwardKLLossIntegrand U₀ U₁ F.symm (fun z ↦ (FInv' z).det) y +
        Real.log (boltzmannPartition μ U₀) - Real.log (boltzmannPartition μ U₁) := by
    filter_upwards [hac_fwd.ae_le (neg_llr hac_rev),
      (boltzmannMeasure_absolutelyContinuous μ U₁).ae_le
        (llr_boltzmannMeasure_map_boltzmannMeasure_ae_base hF' hdet hU₀ hU₁)] with y hy_neg hy_base
    simp only [Pi.neg_apply] at hy_neg
    have hinv_log : Real.log |(FInv' y).det| = -Real.log |(F' (F.symm y)).det| := by
      rw [abs_det_fderiv_symm_eq_inv hF' hFInv' y, Real.log_inv]
    rw [← hy_neg, hy_base, reverseKLLossIntegrand_apply, forwardKLLossIntegrand_apply,
      F.apply_symm_apply, hinv_log]
    ring
  rw [toReal_klDiv_of_measure_eq hac_fwd (by simp), integral_congr_ae hllr_fwd]
  have h1 : Integrable (fun y ↦ forwardKLLossIntegrand U₀ U₁ F.symm (fun z ↦ (FInv' z).det) y +
      Real.log (boltzmannPartition μ U₀)) (boltzmannMeasure μ U₁) :=
    hInt.add (integrable_const _)
  rw [integral_sub h1 (integrable_const _), integral_add hInt (integrable_const _),
    integral_const, integral_const]
  simp [empiricalForwardKLLoss_def]

end DiffeomorphismChangeOfVariables

end Papers.arxiv_2604_05303
