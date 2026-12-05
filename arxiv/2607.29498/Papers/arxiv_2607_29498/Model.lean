module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rhitankar Bandyopadhyay and Malay Ghosh,
"Asymptotic Minimax Estimation under Global--Local Priors", arXiv:2607.29498 (v1),
https://arxiv.org/abs/2607.29498. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Posterior
public import Papers.arxiv_2607_29498.Defs

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# 3-Stage Hierarchical Bayes Model, Posterior Conjugacy, and Bayes Estimator

This module formalizes the 3-stage hierarchical normal--normal model, explicit Bayes posterior
kernel and its disintegration equivalence with `ProbabilityTheory.posterior`, and exact posterior
conjugacy and Bayes estimator formula of `arXiv:2607.29498v1`.

## Main declarations

- **3-stage hierarchical model & posterior**:
  `thetaPriorKernel`, `globalLocalParamPrior`, `globalLocalObsKernel`, `globalLocalPartitionZ`,
  `globalLocalPosterior`, `globalLocalPosterior_ae_eq_posterior`, `globalLocalBayesEstimator`,
  `globalLocalBayesEstimator_eq_mul_shrinkage`, `abs_globalLocalBayesEstimator_le`.

## Source correspondence

Read against `main.tex` (`arXiv:2607.29498v1`):

- Section 2 (i)–(ii) & Eq. (2): `thetaPriorKernel`, `globalLocalParamPrior`,
  `globalLocalObsKernel`, `globalLocalPartitionZ`, `globalLocalPosterior`,
  `globalLocalPosterior_ae_eq_posterior`, `globalLocalBayesEstimator`,
  `globalLocalBayesEstimator_eq_mul_shrinkage`, `abs_globalLocalBayesEstimator_le`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2607_29498

/-! ### 1. 3-Stage Hierarchical Bayesian Model and Posterior Kernel -/

section HierarchicalModel

/-- First-stage conditional prior kernel on `θ` given `(lamSq, sigSq) : ℝ × ℝ`:
`θ | (lamSq, sigSq) ~ N(0, sigSq * lamSq * τ ^ 2)`. -/
def thetaPriorKernel (τ : ℝ) : Kernel (ℝ × ℝ) ℝ where
  toFun p := gaussianReal 0 (Real.toNNReal (p.2 * p.1 * τ ^ 2))
  measurable' := by
    have hpar : Measurable fun p : ℝ × ℝ ↦ ((0 : ℝ), Real.toNNReal (p.2 * p.1 * τ ^ 2)) :=
      measurable_const.prodMk
        (((measurable_snd.mul measurable_fst).mul_const (τ ^ 2)).real_toNNReal)
    change Measurable (Function.uncurry gaussianReal ∘ fun p : ℝ × ℝ ↦
      ((0 : ℝ), Real.toNNReal (p.2 * p.1 * τ ^ 2)))
    exact measurable_gaussianReal.comp hpar

/-- Evaluation of `thetaPriorKernel`. -/
@[simp, grind =]
lemma thetaPriorKernel_apply (τ : ℝ) (p : ℝ × ℝ) :
    thetaPriorKernel τ p = gaussianReal 0 (Real.toNNReal (p.2 * p.1 * τ ^ 2)) := rfl

instance instIsMarkovKernelThetaPriorKernel (τ : ℝ) : IsMarkovKernel (thetaPriorKernel τ) where
  isProbabilityMeasure p := by
    rw [thetaPriorKernel_apply]
    infer_instance

/-- Joint prior measure on the full parameter space `((lamSq, sigSq), θ) : (ℝ × ℝ) × ℝ`,
constructed as `(πLam.prod πSig) ⊗ₘ thetaPriorKernel τ`. -/
def globalLocalParamPrior (πLam πSig : Measure ℝ) (τ : ℝ) : Measure ((ℝ × ℝ) × ℝ) :=
  (πLam.prod πSig) ⊗ₘ thetaPriorKernel τ

/-- Definitional unfolding of `globalLocalParamPrior`. -/
lemma globalLocalParamPrior_def (πLam πSig : Measure ℝ) (τ : ℝ) :
    globalLocalParamPrior πLam πSig τ = (πLam.prod πSig) ⊗ₘ thetaPriorKernel τ := rfl

instance instIsProbabilityMeasureGlobalLocalParamPrior (πLam πSig : Measure ℝ) (τ : ℝ)
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig] :
    IsProbabilityMeasure (globalLocalParamPrior πLam πSig τ) := by
  rw [globalLocalParamPrior_def]
  infer_instance

/-- Likelihood kernel mapping parameter `((lamSq, sigSq), θ)` to observation `X ~ N(θ, sigSq)`. -/
def globalLocalObsKernel : Kernel ((ℝ × ℝ) × ℝ) ℝ where
  toFun q := gaussianReal q.2 (Real.toNNReal q.1.2)
  measurable' := by
    have hpar : Measurable fun q : (ℝ × ℝ) × ℝ ↦ (q.2, Real.toNNReal q.1.2) :=
      measurable_snd.prodMk (measurable_fst.snd.real_toNNReal)
    change Measurable (Function.uncurry gaussianReal ∘ fun q : (ℝ × ℝ) × ℝ ↦
      (q.2, Real.toNNReal q.1.2))
    exact measurable_gaussianReal.comp hpar

/-- Evaluation of `globalLocalObsKernel`. -/
@[simp, grind =]
lemma globalLocalObsKernel_apply (q : (ℝ × ℝ) × ℝ) :
    globalLocalObsKernel q = gaussianReal q.2 (Real.toNNReal q.1.2) := rfl

instance instIsMarkovKernelGlobalLocalObsKernel : IsMarkovKernel globalLocalObsKernel where
  isProbabilityMeasure q := by
    rw [globalLocalObsKernel_apply]
    infer_instance

/-- Marginal likelihood normalizing constant `Z(x) = ∫ gaussianPDFReal q.2 (toNNReal q.1.2) x`
under the parameter prior `globalLocalParamPrior πLam πSig τ`. -/
def globalLocalPartitionZ (πLam πSig : Measure ℝ) (τ x : ℝ) : ℝ :=
  ∫ q, gaussianPDFReal q.2 (Real.toNNReal q.1.2) x ∂(globalLocalParamPrior πLam πSig τ)

/-- Definitional unfolding of `globalLocalPartitionZ`. -/
lemma globalLocalPartitionZ_def (πLam πSig : Measure ℝ) (τ x : ℝ) :
    globalLocalPartitionZ πLam πSig τ x =
      ∫ q, gaussianPDFReal q.2 (Real.toNNReal q.1.2) x ∂(globalLocalParamPrior πLam πSig τ) := rfl

/-- Measurability of `x ↦ globalLocalPartitionZ πLam πSig τ x` via kernel integration. -/
@[fun_prop]
lemma measurable_globalLocalPartitionZ (πLam πSig : Measure ℝ) (τ : ℝ)
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig] :
    Measurable (globalLocalPartitionZ πLam πSig τ) := by
  let f : ℝ × ((ℝ × ℝ) × ℝ) → ℝ := fun p ↦ gaussianPDFReal p.2.2 (Real.toNNReal p.2.1.2) p.1
  have hf : StronglyMeasurable f :=
    (measurable_uncurry_gaussianPDFReal.comp
      (measurable_snd.snd.prodMk (measurable_snd.fst.snd.real_toNNReal.prodMk measurable_fst)))
      |>.stronglyMeasurable
  change Measurable fun x : ℝ ↦
    ∫ q, f (x, q) ∂(Kernel.const ℝ (globalLocalParamPrior πLam πSig τ) x)
  exact (StronglyMeasurable.integral_kernel_prod_right' (κ := Kernel.const ℝ _) hf).measurable

/-- Nonnegativity of `globalLocalPartitionZ`. -/
lemma globalLocalPartitionZ_nonneg (πLam πSig : Measure ℝ) (τ x : ℝ) :
    0 ≤ globalLocalPartitionZ πLam πSig τ x :=
  integral_nonneg fun q ↦ gaussianPDFReal_nonneg q.2 (Real.toNNReal q.1.2) x

/-- Pointwise density ratio used to construct `globalLocalPosterior`. -/
def globalLocalPosteriorWeight (πLam πSig : Measure ℝ) (τ x : ℝ)
    (q : (ℝ × ℝ) × ℝ) : ℝ≥0∞ :=
  if 0 < globalLocalPartitionZ πLam πSig τ x then
    ENNReal.ofReal (gaussianPDFReal q.2 (Real.toNNReal q.1.2) x /
      globalLocalPartitionZ πLam πSig τ x)
  else 1

/-- Definitional unfolding of `globalLocalPosteriorWeight`. -/
lemma globalLocalPosteriorWeight_def (πLam πSig : Measure ℝ) (τ x : ℝ) (q : (ℝ × ℝ) × ℝ) :
    globalLocalPosteriorWeight πLam πSig τ x q =
      if 0 < globalLocalPartitionZ πLam πSig τ x then
        ENNReal.ofReal (gaussianPDFReal q.2 (Real.toNNReal q.1.2) x /
          globalLocalPartitionZ πLam πSig τ x)
      else 1 := rfl

private lemma measurable_uncurry_globalLocalPosteriorWeight (πLam πSig : Measure ℝ) (τ : ℝ)
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig] :
    Measurable (Function.uncurry (globalLocalPosteriorWeight πLam πSig τ)) := by
  have hZ : Measurable fun p : ℝ × ((ℝ × ℝ) × ℝ) ↦ globalLocalPartitionZ πLam πSig τ p.1 :=
    (measurable_globalLocalPartitionZ πLam πSig τ).comp measurable_fst
  have hlik : Measurable fun p : ℝ × ((ℝ × ℝ) × ℝ) ↦
      gaussianPDFReal p.2.2 (Real.toNNReal p.2.1.2) p.1 :=
    measurable_uncurry_gaussianPDFReal.comp
      (measurable_snd.snd.prodMk (measurable_snd.fst.snd.real_toNNReal.prodMk measurable_fst))
  refine Measurable.ite (measurableSet_lt measurable_const hZ) ?_ measurable_const
  exact (hlik.div hZ).ennreal_ofReal

/-- Explicit posterior kernel `x ↦ Π(lamSq, sigSq, θ | X = x)` over `((ℝ × ℝ) × ℝ)` given by
Bayes' rule via `withDensity` when `0 < globalLocalPartitionZ πLam πSig τ x` (falling back to
the prior `globalLocalParamPrior` otherwise so `IsMarkovKernel` holds unconditionally for
probability priors). -/
def globalLocalPosterior (πLam πSig : Measure ℝ) (τ : ℝ)
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig] :
    Kernel ℝ ((ℝ × ℝ) × ℝ) :=
  Kernel.withDensity (Kernel.const ℝ (globalLocalParamPrior πLam πSig τ))
    (globalLocalPosteriorWeight πLam πSig τ)

/-- Evaluation of `globalLocalPosterior` at `x` when
`0 < globalLocalPartitionZ πLam πSig τ x`. -/
lemma globalLocalPosterior_apply_of_pos {πLam πSig : Measure ℝ} {τ x : ℝ}
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig]
    (hZ : 0 < globalLocalPartitionZ πLam πSig τ x) :
    globalLocalPosterior πLam πSig τ x =
      (globalLocalParamPrior πLam πSig τ).withDensity
        (fun q ↦ ENNReal.ofReal (gaussianPDFReal q.2 (Real.toNNReal q.1.2) x /
          globalLocalPartitionZ πLam πSig τ x)) := by
  rw [globalLocalPosterior,
    Kernel.withDensity_apply _ (measurable_uncurry_globalLocalPosteriorWeight πLam πSig τ),
    Kernel.const_apply]
  congr 1
  ext q
  simp [globalLocalPosteriorWeight_def, hZ]

/-- Evaluation of `globalLocalPosterior` at `x` when
`globalLocalPartitionZ πLam πSig τ x ≤ 0` (fallback to prior). -/
lemma globalLocalPosterior_apply_of_nonpos {πLam πSig : Measure ℝ} {τ x : ℝ}
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig]
    (hZ : globalLocalPartitionZ πLam πSig τ x ≤ 0) :
    globalLocalPosterior πLam πSig τ x = globalLocalParamPrior πLam πSig τ := by
  rw [globalLocalPosterior,
    Kernel.withDensity_apply _ (measurable_uncurry_globalLocalPosteriorWeight πLam πSig τ),
    Kernel.const_apply]
  have h1 : globalLocalPosteriorWeight πLam πSig τ x = 1 := by
    ext q
    simp [globalLocalPosteriorWeight_def, hZ.not_gt]
  rw [h1, withDensity_one]

end HierarchicalModel

/-! ### 2. Normal--Normal Conjugacy and Posterior Disintegration -/

section PosteriorConjugacy

/-- Exact conjugacy calculation on `ℝ` for `θ | sigSq, lamSq, τ ~ N(0, sigSq * lamSq * τ ^ 2)`
and `X | θ, sigSq ~ N(θ, sigSq)`. -/
private lemma gaussian_conjugate_density_factor {s v τ x θ : ℝ}
    (hs : 0 < s) (hv : 0 < v) (hτ : 0 < τ) :
    let w := v * τ ^ 2
    let m := (w / (1 + w)) * x
    let vpost := s * w / (1 + w)
    gaussianPDFReal 0 (Real.toNNReal (s * v * τ ^ 2)) θ *
      gaussianPDFReal θ (Real.toNNReal s) x =
      gaussianPDFReal 0 (Real.toNNReal (s * (1 + v * τ ^ 2))) x *
        gaussianPDFReal m (Real.toNNReal vpost) θ := by
  intro w m vpost
  have hw : 0 < w := mul_pos hv (sq_pos_of_pos hτ)
  have h1w : 0 < 1 + w := by positivity
  have hsvτ : 0 < s * v * τ ^ 2 := by positivity
  have hs1w : 0 < s * (1 + v * τ ^ 2) := by positivity
  have hvpost : 0 < vpost := by positivity
  simp only [gaussianPDFReal, Real.coe_toNNReal _ hsvτ.le, Real.coe_toNNReal _ hs.le,
    Real.coe_toNNReal _ hs1w.le, Real.coe_toNNReal _ hvpost.le, sub_zero]
  have hpre : (√(2 * π * (s * v * τ ^ 2)))⁻¹ * (√(2 * π * s))⁻¹ =
      (√(2 * π * (s * (1 + v * τ ^ 2))))⁻¹ * (√(2 * π * vpost))⁻¹ := by
    have hprod1 : (2 * π * (s * v * τ ^ 2)) * (2 * π * s) =
        (2 * π * (s * (1 + v * τ ^ 2))) * (2 * π * vpost) := by
      dsimp only [vpost, w]
      field_simp [h1w.ne']
    rw [← mul_inv, ← Real.sqrt_mul (by positivity), hprod1,
      Real.sqrt_mul (by positivity), mul_inv]
  have hexp : -(θ ^ 2) / (2 * (s * v * τ ^ 2)) + -(x - θ) ^ 2 / (2 * s) =
      -(x ^ 2) / (2 * (s * (1 + v * τ ^ 2))) + -(θ - m) ^ 2 / (2 * vpost) := by
    dsimp only [m, vpost, w]
    field_simp [hs.ne', hv.ne', hτ.ne', h1w.ne']
    ring
  calc (√(2 * π * (s * v * τ ^ 2)))⁻¹ * rexp (-(θ ^ 2) / (2 * (s * v * τ ^ 2))) *
        ((√(2 * π * s))⁻¹ * rexp (-(x - θ) ^ 2 / (2 * s)))
      = ((√(2 * π * (s * v * τ ^ 2)))⁻¹ * (√(2 * π * s))⁻¹) *
          (rexp (-(θ ^ 2) / (2 * (s * v * τ ^ 2))) * rexp (-(x - θ) ^ 2 / (2 * s))) := by ring
    _ = ((√(2 * π * (s * (1 + v * τ ^ 2))))⁻¹ * (√(2 * π * vpost))⁻¹) *
          rexp (-(θ ^ 2) / (2 * (s * v * τ ^ 2)) + -(x - θ) ^ 2 / (2 * s)) := by
        rw [hpre, ← Real.exp_add]
    _ = ((√(2 * π * (s * (1 + v * τ ^ 2))))⁻¹ * (√(2 * π * vpost))⁻¹) *
          rexp (-(x ^ 2) / (2 * (s * (1 + v * τ ^ 2))) + -(θ - m) ^ 2 / (2 * vpost)) := by
        rw [hexp]
    _ = (√(2 * π * (s * (1 + v * τ ^ 2))))⁻¹ * rexp (-(x ^ 2) / (2 * (s * (1 + v * τ ^ 2)))) *
          ((√(2 * π * vpost))⁻¹ * rexp (-(θ - m) ^ 2 / (2 * vpost))) := by
        rw [Real.exp_add]; ring

/-- Marginal likelihood over `θ` for fixed `(v, s)` (`0 < s`, `0 < v`, `0 < τ`):
`∫ θ, gaussianPDFReal θ (toNNReal s) x ∂(gaussianReal 0 (toNNReal (s * v * τ ^ 2))) =
  gaussianPDFReal 0 (toNNReal (s * (1 + v * τ ^ 2))) x`. -/
theorem integral_gaussianPDFReal_gaussianReal {s v τ : ℝ} (hs : 0 < s) (hv : 0 < v)
    (hτ : 0 < τ) (x : ℝ) :
    ∫ θ, gaussianPDFReal θ (Real.toNNReal s) x
        ∂(gaussianReal 0 (Real.toNNReal (s * v * τ ^ 2))) =
      gaussianPDFReal 0 (Real.toNNReal (s * (1 + v * τ ^ 2))) x := by
  have hsvτ_ne : Real.toNNReal (s * v * τ ^ 2) ≠ 0 :=
    ne_of_gt (Real.toNNReal_pos.mpr (by positivity))
  have hvpost : 0 < s * (v * τ ^ 2) / (1 + v * τ ^ 2) := by positivity
  have hvpost_ne : Real.toNNReal (s * (v * τ ^ 2) / (1 + v * τ ^ 2)) ≠ 0 :=
    ne_of_gt (Real.toNNReal_pos.mpr hvpost)
  rw [integral_gaussianReal_eq_integral_smul hsvτ_ne]
  simp_rw [smul_eq_mul, gaussian_conjugate_density_factor hs hv hτ, integral_const_mul,
    integral_gaussianPDFReal_eq_one _ hvpost_ne, mul_one]

/-- Posterior first moment of `θ` given `(v, s, x)` (`0 < s`, `0 < v`, `0 < τ`):
`∫ θ, θ * gaussianPDFReal θ (toNNReal s) x ∂(gaussianReal 0 (toNNReal (s * v * τ ^ 2))) =
  (1 - shrinkageKappa τ v) * x * gaussianPDFReal 0 (toNNReal (s * (1 + v * τ ^ 2))) x`. -/
theorem integral_mul_gaussianPDFReal_gaussianReal {s v τ : ℝ} (hs : 0 < s) (hv : 0 < v)
    (hτ : 0 < τ) (x : ℝ) :
    ∫ θ, θ * gaussianPDFReal θ (Real.toNNReal s) x
        ∂(gaussianReal 0 (Real.toNNReal (s * v * τ ^ 2))) =
      (1 - shrinkageKappa τ v) * x * gaussianPDFReal 0 (Real.toNNReal (s * (1 + v * τ ^ 2))) x := by
  have hsvτ_ne : Real.toNNReal (s * v * τ ^ 2) ≠ 0 :=
    ne_of_gt (Real.toNNReal_pos.mpr (by positivity))
  let w := v * τ ^ 2
  let m := (w / (1 + w)) * x
  let vpost := s * w / (1 + w)
  have hvpost : 0 < vpost := by positivity
  have hvpost_ne : Real.toNNReal vpost ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hvpost)
  have hm_eq : m = (1 - shrinkageKappa τ v) * x := by
    rw [one_sub_shrinkageKappa (by positivity)]
  rw [integral_gaussianReal_eq_integral_smul hsvτ_ne]
  have h1 : (fun θ ↦ gaussianPDFReal 0 (Real.toNNReal (s * v * τ ^ 2)) θ •
      (θ * gaussianPDFReal θ (Real.toNNReal s) x)) =
      fun θ ↦ gaussianPDFReal 0 (Real.toNNReal (s * (1 + v * τ ^ 2))) x *
        (gaussianPDFReal m (Real.toNNReal vpost) θ * θ) := by
    ext θ
    have hf := gaussian_conjugate_density_factor (s := s) (v := v) (τ := τ) (x := x) (θ := θ)
      hs hv hτ
    dsimp only [smul_eq_mul]
    calc gaussianPDFReal 0 (Real.toNNReal (s * v * τ ^ 2)) θ *
          (θ * gaussianPDFReal θ (Real.toNNReal s) x)
        = (gaussianPDFReal 0 (Real.toNNReal (s * v * τ ^ 2)) θ *
            gaussianPDFReal θ (Real.toNNReal s) x) * θ := by ring
      _ = gaussianPDFReal 0 (Real.toNNReal (s * (1 + v * τ ^ 2))) x *
            (gaussianPDFReal m (Real.toNNReal vpost) θ * θ) := by rw [hf]; ring
  rw [h1, integral_const_mul]
  have hmean : ∫ θ, gaussianPDFReal m (Real.toNNReal vpost) θ • θ = m := by
    rw [← integral_gaussianReal_eq_integral_smul hvpost_ne, integral_id_gaussianReal]
  have hmean' : ∫ θ, gaussianPDFReal m (Real.toNNReal vpost) θ * θ = m := by
    simpa only [smul_eq_mul] using hmean
  rw [hmean', hm_eq, mul_comm]

/-- Posterior second central moment of `θ` given `(v, s, x)` (`0 < s`, `0 < v`, `0 < τ`):
`∫ θ, (θ - (1 - shrinkageKappa τ v) * x) ^ 2 * gaussianPDFReal θ (toNNReal s) x
    ∂(gaussianReal 0 (toNNReal (s * v * τ ^ 2))) =
  s * (1 - shrinkageKappa τ v) * gaussianPDFReal 0 (toNNReal (s * (1 + v * τ ^ 2))) x`. -/
theorem integral_sub_sq_mul_gaussianPDFReal_gaussianReal {s v τ : ℝ} (hs : 0 < s) (hv : 0 < v)
    (hτ : 0 < τ) (x : ℝ) :
    ∫ θ, (θ - (1 - shrinkageKappa τ v) * x) ^ 2 * gaussianPDFReal θ (Real.toNNReal s) x
        ∂(gaussianReal 0 (Real.toNNReal (s * v * τ ^ 2))) =
      s * (1 - shrinkageKappa τ v) * gaussianPDFReal 0 (Real.toNNReal (s * (1 + v * τ ^ 2))) x := by
  have hsvτ_ne : Real.toNNReal (s * v * τ ^ 2) ≠ 0 :=
    ne_of_gt (Real.toNNReal_pos.mpr (by positivity))
  let w := v * τ ^ 2
  let m := (w / (1 + w)) * x
  let vpost := s * w / (1 + w)
  have hvpost : 0 < vpost := by positivity
  have hvpost_ne : Real.toNNReal vpost ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hvpost)
  have hm_eq : m = (1 - shrinkageKappa τ v) * x := by
    rw [one_sub_shrinkageKappa (by positivity)]
  have hvpost_eq : vpost = s * (1 - shrinkageKappa τ v) := by
    rw [one_sub_shrinkageKappa (by positivity)]
    dsimp only [vpost, w]
    ring
  rw [integral_gaussianReal_eq_integral_smul hsvτ_ne]
  have h1 : (fun θ ↦ gaussianPDFReal 0 (Real.toNNReal (s * v * τ ^ 2)) θ •
      ((θ - (1 - shrinkageKappa τ v) * x) ^ 2 * gaussianPDFReal θ (Real.toNNReal s) x)) =
      fun θ ↦ gaussianPDFReal 0 (Real.toNNReal (s * (1 + v * τ ^ 2))) x *
        (gaussianPDFReal m (Real.toNNReal vpost) θ * (θ - m) ^ 2) := by
    ext θ
    have hf := gaussian_conjugate_density_factor (s := s) (v := v) (τ := τ) (x := x) (θ := θ)
      hs hv hτ
    dsimp only [smul_eq_mul]
    calc gaussianPDFReal 0 (Real.toNNReal (s * v * τ ^ 2)) θ *
          ((θ - (1 - shrinkageKappa τ v) * x) ^ 2 * gaussianPDFReal θ (Real.toNNReal s) x)
        = (gaussianPDFReal 0 (Real.toNNReal (s * v * τ ^ 2)) θ *
            gaussianPDFReal θ (Real.toNNReal s) x) * (θ - (1 - shrinkageKappa τ v) * x) ^ 2 := by
          ring
      _ = gaussianPDFReal 0 (Real.toNNReal (s * (1 + v * τ ^ 2))) x *
            (gaussianPDFReal m (Real.toNNReal vpost) θ * (θ - m) ^ 2) := by
          rw [hf, ← hm_eq]; ring
  rw [h1, integral_const_mul]
  have hvar : ∫ θ, gaussianPDFReal m (Real.toNNReal vpost) θ * (θ - m) ^ 2 = vpost := by
    have hvar' : ∫ θ, (θ - m) ^ 2 ∂(gaussianReal m (Real.toNNReal vpost)) = vpost := by
      have h := integral_sub_pow_two_mul_gaussianReal m (Real.toNNReal vpost) 1
      simp only [mul_one] at h
      rw [h]
      simp [Real.coe_toNNReal _ hvpost.le, Nat.doubleFactorial]
    have hvar'' : ∫ θ, gaussianPDFReal m (Real.toNNReal vpost) θ • (θ - m) ^ 2 = vpost := by
      rw [← integral_gaussianReal_eq_integral_smul hvpost_ne]
      exact hvar'
    simpa only [smul_eq_mul] using hvar''
  rw [hvar, hvpost_eq, mul_comm]

/-- Almost every pair `(lamSq, sigSq)` under `πLam.prod πSig` has positive coordinates. -/
lemma ae_pos_prod {πLam πSig : Measure ℝ}
    (hLam : ∀ᵐ v ∂πLam, 0 < v) (hSig : ∀ᵐ s ∂πSig, 0 < s) :
    ∀ᵐ p ∂(πLam.prod πSig), 0 < p.1 ∧ 0 < p.2 :=
  (Measure.quasiMeasurePreserving_fst.ae hLam).and
    (Measure.quasiMeasurePreserving_snd.ae hSig)

/-- Almost every `(lamSq, sigSq, θ)` under `globalLocalParamPrior πLam πSig τ` has positive
variance parameters. -/
lemma ae_pos_globalLocalParamPrior {πLam πSig : Measure ℝ}
    (hLam : ∀ᵐ v ∂πLam, 0 < v) (hSig : ∀ᵐ s ∂πSig, 0 < s) (τ : ℝ) :
    ∀ᵐ q ∂(globalLocalParamPrior πLam πSig τ), 0 < q.1.1 ∧ 0 < q.1.2 := by
  rw [globalLocalParamPrior_def]
  exact Measure.ae_compProd_of_ae_fst (thetaPriorKernel τ)
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd))
    (ae_pos_prod hLam hSig)

private lemma ae_ne_zero_volume : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
  rw [ae_iff, show {x : ℝ | ¬x ≠ 0} = {(0 : ℝ)} by ext; simp]
  exact measure_singleton 0

/-- Integrability of `θ ↦ gaussianPDFReal θ (toNNReal s) x` under `thetaPriorKernel τ (v, s)`
when `0 < s`. -/
lemma integrable_gaussianPDFReal_thetaPriorKernel {s : ℝ} (hs : 0 < s) (v τ x : ℝ) :
    Integrable (fun θ ↦ gaussianPDFReal θ (Real.toNNReal s) x)
      (thetaPriorKernel τ (v, s)) := by
  refine Integrable.of_bound ?_ ((√(2 * π * s))⁻¹) ?_
  · exact (measurable_uncurry_gaussianPDFReal.comp
      (measurable_id.prodMk (measurable_const.prodMk measurable_const))).aestronglyMeasurable
  · filter_upwards with θ
    have hnn : 0 ≤ gaussianPDFReal θ (Real.toNNReal s) x :=
      gaussianPDFReal_nonneg θ (Real.toNNReal s) x
    rw [Real.norm_of_nonneg hnn, gaussianPDFReal, Real.coe_toNNReal _ hs.le]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity)))

private lemma lintegral_globalLocalParamPrior_gaussianPDF {πLam πSig : Measure ℝ}
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig]
    (hLam : ∀ᵐ v ∂πLam, 0 < v) (hSig : ∀ᵐ s ∂πSig, 0 < s) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    ∫⁻ q, ENNReal.ofReal (gaussianPDFReal q.2 (Real.toNNReal q.1.2) x)
        ∂(globalLocalParamPrior πLam πSig τ) =
      ∫⁻ p, ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal (p.2 * (1 + p.1 * τ ^ 2))) x)
        ∂(πLam.prod πSig) := by
  have hm : Measurable fun q : (ℝ × ℝ) × ℝ ↦
      ENNReal.ofReal (gaussianPDFReal q.2 (Real.toNNReal q.1.2) x) :=
    (measurable_uncurry_gaussianPDFReal.comp
      (measurable_snd.prodMk (measurable_fst.snd.real_toNNReal.prodMk measurable_const)))
      |>.ennreal_ofReal
  rw [globalLocalParamPrior_def, Measure.lintegral_compProd hm]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pos_prod hLam hSig] with p ⟨hp1, hp2⟩
  change ∫⁻ θ, ENNReal.ofReal (gaussianPDFReal θ (Real.toNNReal p.2) x)
      ∂(thetaPriorKernel τ p) = _
  rw [thetaPriorKernel_apply,
    ← ofReal_integral_eq_lintegral_ofReal
      (by simpa only [thetaPriorKernel_apply] using
        integrable_gaussianPDFReal_thetaPriorKernel hp2 p.1 τ x)
      (ae_of_all _ fun θ ↦ gaussianPDFReal_nonneg θ (Real.toNNReal p.2) x),
    integral_gaussianPDFReal_gaussianReal hp2 hp1 hτ x]

private lemma ae_pos_sig_globalLocalParamPrior {πLam πSig : Measure ℝ}
    (hSig : ∀ᵐ s ∂πSig, 0 < s) (τ : ℝ) :
    ∀ᵐ q ∂(globalLocalParamPrior πLam πSig τ), 0 < q.1.2 := by
  rw [globalLocalParamPrior_def]
  exact Measure.ae_compProd_of_ae_fst (thetaPriorKernel τ)
    (measurableSet_lt measurable_const measurable_snd)
    (Measure.quasiMeasurePreserving_snd.ae hSig)

private lemma obsKernel_comp_paramPrior_apply {πLam πSig : Measure ℝ}
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig]
    (hSig : ∀ᵐ s ∂πSig, 0 < s) (τ : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (globalLocalObsKernel ∘ₘ globalLocalParamPrior πLam πSig τ) s =
      ∫⁻ x in s, ∫⁻ q, ENNReal.ofReal (gaussianPDFReal q.2 (Real.toNNReal q.1.2) x)
        ∂(globalLocalParamPrior πLam πSig τ) := by
  rw [Measure.bind_apply hs globalLocalObsKernel.aemeasurable]
  have h_ae : ∀ᵐ q ∂(globalLocalParamPrior πLam πSig τ),
      globalLocalObsKernel q s =
        ∫⁻ x in s, ENNReal.ofReal (gaussianPDFReal q.2 (Real.toNNReal q.1.2) x) := by
    filter_upwards [ae_pos_sig_globalLocalParamPrior hSig τ] with q hq
    have hne : Real.toNNReal q.1.2 ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hq)
    rw [globalLocalObsKernel_apply, gaussianReal_apply _ hne s]
    rfl
  rw [lintegral_congr_ae h_ae]
  have hm : Measurable (Function.uncurry fun q : (ℝ × ℝ) × ℝ ↦ fun x : ℝ ↦
      ENNReal.ofReal (gaussianPDFReal q.2 (Real.toNNReal q.1.2) x)) :=
    (measurable_uncurry_gaussianPDFReal.comp
      (measurable_fst.snd.prodMk
        (measurable_fst.fst.snd.real_toNNReal.prodMk measurable_snd))).ennreal_ofReal
  exact lintegral_lintegral_swap hm.aemeasurable

/-- Marginal observation law `(globalLocalObsKernel ∘ₘ globalLocalParamPrior πLam πSig τ)`
represented as a Lebesgue density against `volume` via the marginal `lintegral`. -/
lemma obsKernel_comp_paramPrior_eq_withDensity_lintegral {πLam πSig : Measure ℝ}
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig]
    (hSig : ∀ᵐ s ∂πSig, 0 < s) (τ : ℝ) :
    globalLocalObsKernel ∘ₘ globalLocalParamPrior πLam πSig τ =
      volume.withDensity (fun x ↦
        ∫⁻ q, ENNReal.ofReal (gaussianPDFReal q.2 (Real.toNNReal q.1.2) x)
          ∂(globalLocalParamPrior πLam πSig τ)) := by
  ext s hs
  rw [obsKernel_comp_paramPrior_apply hSig τ hs, withDensity_apply _ hs]

/-- Clean uniform bound on `gaussianPDFReal 0 (toNNReal s) x` for `s > 0` and `x ≠ 0`:
`gaussianPDFReal 0 (Real.toNNReal s) x ≤ |x|⁻¹`. -/
lemma gaussianPDFReal_zero_le_inv_abs_of_ne_zero {s : ℝ} (hs : 0 < s) {x : ℝ} (hx : x ≠ 0) :
    gaussianPDFReal 0 (Real.toNNReal s) x ≤ |x|⁻¹ := by
  rw [gaussianPDFReal, Real.coe_toNNReal _ hs.le, sub_zero]
  set t := |x| / √(2 * s)
  have ht_nonneg : 0 ≤ t := by positivity
  have ht_sq : t ^ 2 = x ^ 2 / (2 * s) := by
    dsimp only [t]; rw [div_pow, sq_abs, Real.sq_sqrt (by positivity)]
  have hexp : rexp (-(x ^ 2) / (2 * s)) ≤ (1 + t ^ 2)⁻¹ := by
    rw [show -(x ^ 2) / (2 * s) = -(t ^ 2) by rw [ht_sq]; ring, Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (t ^ 2)])
  have ht_half : t / (1 + t ^ 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith [sq_nonneg (t - 1)]
  have hpi : 1 ≤ √π := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
  have hpi_pos : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have h2s_pos : 0 < √(2 * s) := Real.sqrt_pos.mpr (by positivity)
  have hx_abs_pos : 0 < |x| := abs_pos.mpr hx
  calc (√(2 * π * s))⁻¹ * rexp (-(x ^ 2) / (2 * s))
      ≤ (√(2 * π * s))⁻¹ * (1 + t ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (√π * |x|)⁻¹ * (t / (1 + t ^ 2)) := by
        have hsqrt_split : √(2 * π * s) = √π * √(2 * s) := by
          rw [show 2 * π * s = π * (2 * s) by ring, Real.sqrt_mul Real.pi_pos.le]
        dsimp only [t]; rw [hsqrt_split]; field_simp [hpi_pos.ne', h2s_pos.ne', hx_abs_pos.ne']
    _ ≤ (1 * |x|)⁻¹ * (1 / 2) := by
        refine mul_le_mul
          (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hpi (abs_nonneg x)))
          ht_half (div_nonneg ht_nonneg (by positivity)) (by positivity)
    _ ≤ |x|⁻¹ := by rw [one_mul]; nlinarith [inv_nonneg.mpr (abs_nonneg x)]

/-- Integrability of the likelihood under `globalLocalParamPrior πLam πSig τ` for `x ≠ 0`. -/
lemma integrable_gaussianPDFReal_globalLocalParamPrior_of_ne_zero {πLam πSig : Measure ℝ}
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig]
    (hLam : ∀ᵐ v ∂πLam, 0 < v) (hSig : ∀ᵐ s ∂πSig, 0 < s) {τ : ℝ} (hτ : 0 < τ)
    {x : ℝ} (hx : x ≠ 0) :
    Integrable (fun q : (ℝ × ℝ) × ℝ ↦ gaussianPDFReal q.2 (Real.toNNReal q.1.2) x)
      (globalLocalParamPrior πLam πSig τ) := by
  have hm : Measurable fun q : (ℝ × ℝ) × ℝ ↦ gaussianPDFReal q.2 (Real.toNNReal q.1.2) x :=
    measurable_uncurry_gaussianPDFReal.comp
      (measurable_snd.prodMk (measurable_fst.snd.real_toNNReal.prodMk measurable_const))
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have h1 : (∫⁻ q, ‖gaussianPDFReal q.2 (Real.toNNReal q.1.2) x‖ₑ
      ∂(globalLocalParamPrior πLam πSig τ)) =
      ∫⁻ q, ENNReal.ofReal (gaussianPDFReal q.2 (Real.toNNReal q.1.2) x)
        ∂(globalLocalParamPrior πLam πSig τ) := by
    refine lintegral_congr fun q ↦ ?_
    rw [Real.eNorm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  rw [h1, lintegral_globalLocalParamPrior_gaussianPDF hLam hSig hτ x]
  have hle : ∫⁻ p, ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal (p.2 * (1 + p.1 * τ ^ 2))) x)
      ∂(πLam.prod πSig) ≤ ENNReal.ofReal |x|⁻¹ := by
    calc ∫⁻ p, ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal (p.2 * (1 + p.1 * τ ^ 2))) x)
        ∂(πLam.prod πSig)
        ≤ ∫⁻ _, ENNReal.ofReal |x|⁻¹ ∂(πLam.prod πSig) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_pos_prod hLam hSig] with p ⟨hp1, hp2⟩
          exact ENNReal.ofReal_le_ofReal
            (gaussianPDFReal_zero_le_inv_abs_of_ne_zero (by positivity) hx)
      _ = ENNReal.ofReal |x|⁻¹ := by simp
  exact hle.trans_lt ENNReal.ofReal_lt_top

/-- Marginal representation of `globalLocalPartitionZ` over `πLam.prod πSig` when the likelihood
is integrable under `globalLocalParamPrior`. -/
theorem globalLocalPartitionZ_eq_integral_prod {πLam πSig : Measure ℝ}
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig]
    (hLam : ∀ᵐ v ∂πLam, 0 < v) (hSig : ∀ᵐ s ∂πSig, 0 < s) {τ : ℝ} (hτ : 0 < τ) {x : ℝ}
    (hint : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ gaussianPDFReal q.2 (Real.toNNReal q.1.2) x)
      (globalLocalParamPrior πLam πSig τ)) :
    globalLocalPartitionZ πLam πSig τ x =
      ∫ p, gaussianPDFReal 0 (Real.toNNReal (p.2 * (1 + p.1 * τ ^ 2))) x ∂(πLam.prod πSig) := by
  rw [globalLocalPartitionZ_def, globalLocalParamPrior_def, Measure.integral_compProd hint]
  refine integral_congr_ae ?_
  filter_upwards [ae_pos_prod hLam hSig] with p ⟨hp1, hp2⟩
  rw [thetaPriorKernel_apply, integral_gaussianPDFReal_gaussianReal hp2 hp1 hτ x]

/-- Positivity of `globalLocalPartitionZ πLam πSig τ x` whenever the likelihood is integrable under
`globalLocalParamPrior`. -/
theorem globalLocalPartitionZ_pos_of_integrable {πLam πSig : Measure ℝ}
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig]
    (hLam : ∀ᵐ v ∂πLam, 0 < v) (hSig : ∀ᵐ s ∂πSig, 0 < s) {τ x : ℝ}
    (hint : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ gaussianPDFReal q.2 (Real.toNNReal q.1.2) x)
      (globalLocalParamPrior πLam πSig τ)) :
    0 < globalLocalPartitionZ πLam πSig τ x := by
  rw [globalLocalPartitionZ_def,
    integral_pos_iff_support_of_nonneg (fun q ↦ gaussianPDFReal_nonneg _ _ _) hint]
  have h_ae : ∀ᵐ q ∂(globalLocalParamPrior πLam πSig τ),
      q ∈ Function.support (fun q : (ℝ × ℝ) × ℝ ↦
        gaussianPDFReal q.2 (Real.toNNReal q.1.2) x) := by
    filter_upwards [ae_pos_globalLocalParamPrior hLam hSig τ] with q ⟨_, hq2⟩
    have hne : Real.toNNReal q.1.2 ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hq2)
    exact (gaussianPDFReal_pos q.2 (Real.toNNReal q.1.2) x hne).ne'
  have hm_lik : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
      gaussianPDFReal q.2 (Real.toNNReal q.1.2) x) :=
    measurable_uncurry_gaussianPDFReal.comp
      (measurable_snd.prodMk (measurable_fst.snd.real_toNNReal.prodMk measurable_const))
  have hm1 : globalLocalParamPrior πLam πSig τ
      (Function.support fun q : (ℝ × ℝ) × ℝ ↦
        gaussianPDFReal q.2 (Real.toNNReal q.1.2) x) = 1 := by
    rw [← prob_compl_eq_zero_iff (measurableSet_support hm_lik)]
    exact ae_iff.mp h_ae
  rw [hm1]
  exact zero_lt_one

/-- Unconditional positivity of `globalLocalPartitionZ πLam πSig τ x` at every nonzero `x ≠ 0`
when `πLam, πSig` are probability measures supported on `(0, ∞)` and `0 < τ`. -/
theorem globalLocalPartitionZ_pos_of_ne_zero {πLam πSig : Measure ℝ}
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig]
    (hLam : ∀ᵐ v ∂πLam, 0 < v) (hSig : ∀ᵐ s ∂πSig, 0 < s) {τ : ℝ} (hτ : 0 < τ)
    {x : ℝ} (hx : x ≠ 0) :
    0 < globalLocalPartitionZ πLam πSig τ x :=
  globalLocalPartitionZ_pos_of_integrable hLam hSig
    (integrable_gaussianPDFReal_globalLocalParamPrior_of_ne_zero hLam hSig hτ hx)

/-- Marginal observation law `(globalLocalObsKernel ∘ₘ globalLocalParamPrior πLam πSig τ)`
has Lebesgue density `x ↦ ENNReal.ofReal (globalLocalPartitionZ πLam πSig τ x)` whenever
`πLam, πSig` are probability measures supported on `(0, ∞)` and `0 < τ`. -/
theorem obsKernel_comp_paramPrior_eq_withDensity {πLam πSig : Measure ℝ}
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig]
    (hLam : ∀ᵐ v ∂πLam, 0 < v) (hSig : ∀ᵐ s ∂πSig, 0 < s) {τ : ℝ} (hτ : 0 < τ) :
    globalLocalObsKernel ∘ₘ globalLocalParamPrior πLam πSig τ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (globalLocalPartitionZ πLam πSig τ x)) := by
  rw [obsKernel_comp_paramPrior_eq_withDensity_lintegral hSig τ]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_ne_zero_volume] with x hx
  have hint := integrable_gaussianPDFReal_globalLocalParamPrior_of_ne_zero hLam hSig hτ hx
  rw [globalLocalPartitionZ_def,
    ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun q ↦ gaussianPDFReal_nonneg _ _ _)]

instance instIsMarkovKernelGlobalLocalPosterior (πLam πSig : Measure ℝ) (τ : ℝ)
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig] :
    IsMarkovKernel (globalLocalPosterior πLam πSig τ) where
  isProbabilityMeasure x := by
    by_cases hZ : 0 < globalLocalPartitionZ πLam πSig τ x
    · have hint : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ gaussianPDFReal q.2 (Real.toNNReal q.1.2) x)
          (globalLocalParamPrior πLam πSig τ) :=
        Integrable.of_integral_ne_zero (by rw [← globalLocalPartitionZ_def]; exact hZ.ne')
      refine ⟨?_⟩
      rw [globalLocalPosterior_apply_of_pos hZ, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (hint.div_const _)
          (ae_of_all _ fun q ↦ div_nonneg (gaussianPDFReal_nonneg _ _ _) hZ.le),
        integral_div, ← globalLocalPartitionZ_def, div_self hZ.ne', ENNReal.ofReal_one]
    · rw [globalLocalPosterior_apply_of_nonpos (not_lt.mp hZ)]
      infer_instance

/-- **Posterior Disintegration Bridge**:
`globalLocalPosterior πLam πSig τ` agrees `(globalLocalObsKernel ∘ₘ globalLocalParamPrior πLam
πSig τ)`-almost everywhere with Mathlib's abstract disintegration posterior
`globalLocalObsKernel†(globalLocalParamPrior πLam πSig τ)`. -/
theorem globalLocalPosterior_ae_eq_posterior {πLam πSig : Measure ℝ}
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig]
    (hLam : ∀ᵐ v ∂πLam, 0 < v) (hSig : ∀ᵐ s ∂πSig, 0 < s) {τ : ℝ} (hτ : 0 < τ) :
    globalLocalPosterior πLam πSig τ =ᵐ[globalLocalObsKernel ∘ₘ globalLocalParamPrior πLam πSig τ]
      globalLocalObsKernel†(globalLocalParamPrior πLam πSig τ) := by
  refine ae_eq_posterior_of_compProd_eq_swap_comp _ ?_
  ext s hs
  rw [Measure.compProd_apply hs, obsKernel_comp_paramPrior_eq_withDensity hLam hSig hτ,
    Measure.swap_comp, Measure.map_apply measurable_swap hs,
    Measure.compProd_apply (measurable_swap hs)]
  have hlhs : ∫⁻ x, globalLocalPosterior πLam πSig τ x (Prod.mk x ⁻¹' s)
      ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (globalLocalPartitionZ πLam πSig τ x))) =
      ∫⁻ x, ENNReal.ofReal (globalLocalPartitionZ πLam πSig τ x) *
        globalLocalPosterior πLam πSig τ x (Prod.mk x ⁻¹' s) ∂volume := by
    refine lintegral_withDensity_eq_lintegral_mul _
      (measurable_globalLocalPartitionZ πLam πSig τ).ennreal_ofReal ?_
    exact Kernel.measurable_kernel_prodMk_left hs
  rw [hlhs]
  have hlhs_ae : ∀ᵐ x ∂volume,
      ENNReal.ofReal (globalLocalPartitionZ πLam πSig τ x) *
        globalLocalPosterior πLam πSig τ x (Prod.mk x ⁻¹' s) =
      ∫⁻ q, ENNReal.ofReal (gaussianPDFReal q.2 (Real.toNNReal q.1.2) x) *
        (Prod.mk x ⁻¹' s).indicator 1 q ∂(globalLocalParamPrior πLam πSig τ) := by
    filter_upwards [ae_ne_zero_volume] with x hx
    have hZ_pos : 0 < globalLocalPartitionZ πLam πSig τ x :=
      globalLocalPartitionZ_pos_of_ne_zero hLam hSig hτ hx
    rw [globalLocalPosterior_apply_of_pos hZ_pos,
      withDensity_apply _ (measurable_prodMk_left hs),
      ← lintegral_indicator (measurable_prodMk_left hs),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun q ↦ ?_
    by_cases hq : q ∈ Prod.mk x ⁻¹' s
    · simp only [Set.indicator_of_mem hq, Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_mul hZ_pos.le, mul_div_cancel₀ _ hZ_pos.ne']
    · simp [hq]
  rw [lintegral_congr_ae hlhs_ae]
  have hm_swap : Measurable (Function.uncurry fun x : ℝ ↦ fun q : (ℝ × ℝ) × ℝ ↦
      ENNReal.ofReal (gaussianPDFReal q.2 (Real.toNNReal q.1.2) x) *
        (Prod.mk x ⁻¹' s).indicator 1 q) := by
    have h_eq : Function.uncurry (fun x : ℝ ↦ fun q : (ℝ × ℝ) × ℝ ↦
        ENNReal.ofReal (gaussianPDFReal q.2 (Real.toNNReal q.1.2) x) *
          (Prod.mk x ⁻¹' s).indicator 1 q) =
        fun p : ℝ × ((ℝ × ℝ) × ℝ) ↦
          ENNReal.ofReal (gaussianPDFReal p.2.2 (Real.toNNReal p.2.1.2) p.1) *
            s.indicator 1 p := by
      ext ⟨x, q⟩
      by_cases hxq : (x, q) ∈ s <;> simp [hxq]
    rw [h_eq]
    exact ((measurable_uncurry_gaussianPDFReal.comp
      (measurable_snd.snd.prodMk (measurable_snd.fst.snd.real_toNNReal.prodMk measurable_fst)))
      |>.ennreal_ofReal).mul (measurable_const.indicator hs)
  rw [lintegral_lintegral_swap hm_swap.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pos_sig_globalLocalParamPrior hSig τ] with q hq
  have hne : Real.toNNReal q.1.2 ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hq)
  rw [globalLocalObsKernel_apply, gaussianReal_apply _ hne]
  have hpre : Prod.mk q ⁻¹' (Prod.swap ⁻¹' s) = {x : ℝ | (x, q) ∈ s} := by
    ext x; simp
  have hpre_meas : MeasurableSet {x : ℝ | (x, q) ∈ s} := measurable_prodMk_right hs
  rw [hpre, ← lintegral_indicator hpre_meas]
  refine lintegral_congr fun x ↦ ?_
  by_cases hxq : (x, q) ∈ s
  · simp [hxq, gaussianPDF]
  · simp [hxq]

/-- `volume`-almost everywhere equivalence of `globalLocalPosterior` and
`globalLocalObsKernel†(globalLocalParamPrior πLam πSig τ)`. -/
theorem globalLocalPosterior_ae_eq_posterior_volume {πLam πSig : Measure ℝ}
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig]
    (hLam : ∀ᵐ v ∂πLam, 0 < v) (hSig : ∀ᵐ s ∂πSig, 0 < s) {τ : ℝ} (hτ : 0 < τ) :
    globalLocalPosterior πLam πSig τ =ᵐ[volume]
      globalLocalObsKernel†(globalLocalParamPrior πLam πSig τ) := by
  have h1 := globalLocalPosterior_ae_eq_posterior hLam hSig hτ
  rw [obsKernel_comp_paramPrior_eq_withDensity hLam hSig hτ] at h1
  refine withDensity_absolutelyContinuous'
    (measurable_globalLocalPartitionZ πLam πSig τ).ennreal_ofReal.aemeasurable ?_ h1
  filter_upwards [ae_ne_zero_volume] with x hx
  exact (ENNReal.ofReal_pos.mpr (globalLocalPartitionZ_pos_of_ne_zero hLam hSig hτ hx)).ne'

/-- **Posterior expectation formula for functions of `(lamSq, sigSq)` alone**:
whenever `0 < Z(x)` and `q ↦ g q.1 * gaussianPDFReal q.2 (toNNReal q.1.2) x` is integrable under
`globalLocalParamPrior πLam πSig τ`,
`∫ q, g q.1 ∂(globalLocalPosterior πLam πSig τ x) =
  (∫ p, g p * gaussianPDFReal 0 (toNNReal (p.2 * (1 + p.1 * τ ^ 2))) x ∂(πLam.prod πSig)) /
    globalLocalPartitionZ πLam πSig τ x`. -/
theorem integral_fst_globalLocalPosterior {πLam πSig : Measure ℝ}
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig]
    (hLam : ∀ᵐ v ∂πLam, 0 < v) (hSig : ∀ᵐ s ∂πSig, 0 < s) {τ : ℝ} (hτ : 0 < τ) {x : ℝ}
    (hZ : 0 < globalLocalPartitionZ πLam πSig τ x)
    {g : ℝ × ℝ → ℝ}
    (hg : Integrable (fun q : (ℝ × ℝ) × ℝ ↦
      g q.1 * gaussianPDFReal q.2 (Real.toNNReal q.1.2) x) (globalLocalParamPrior πLam πSig τ)) :
    ∫ q, g q.1 ∂(globalLocalPosterior πLam πSig τ x) =
      (∫ p, g p * gaussianPDFReal 0 (Real.toNNReal (p.2 * (1 + p.1 * τ ^ 2))) x
        ∂(πLam.prod πSig)) / globalLocalPartitionZ πLam πSig τ x := by
  have hm_lik : Measurable fun q : (ℝ × ℝ) × ℝ ↦
      ENNReal.ofReal (gaussianPDFReal q.2 (Real.toNNReal q.1.2) x /
        globalLocalPartitionZ πLam πSig τ x) :=
    ((measurable_uncurry_gaussianPDFReal.comp
      (measurable_snd.prodMk (measurable_fst.snd.real_toNNReal.prodMk measurable_const))).div_const
      _).ennreal_ofReal
  rw [globalLocalPosterior_apply_of_pos hZ,
    integral_withDensity_eq_integral_toReal_smul hm_lik (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hsmul : (fun q : (ℝ × ℝ) × ℝ ↦
      (ENNReal.ofReal (gaussianPDFReal q.2 (Real.toNNReal q.1.2) x /
        globalLocalPartitionZ πLam πSig τ x)).toReal • g q.1) =
      fun q ↦ (globalLocalPartitionZ πLam πSig τ x)⁻¹ *
        (g q.1 * gaussianPDFReal q.2 (Real.toNNReal q.1.2) x) := by
    ext q
    rw [ENNReal.toReal_ofReal (div_nonneg (gaussianPDFReal_nonneg _ _ _) hZ.le), smul_eq_mul]
    ring
  rw [hsmul, integral_const_mul, globalLocalParamPrior_def, Measure.integral_compProd hg,
    div_eq_inv_mul]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_pos_prod hLam hSig] with p ⟨hp1, hp2⟩
  rw [thetaPriorKernel_apply, integral_const_mul,
    integral_gaussianPDFReal_gaussianReal hp2 hp1 hτ x]

/-- Integrability of `q ↦ g q.1 * gaussianPDFReal q.2 (toNNReal q.1.2) x` under
`globalLocalParamPrior πLam πSig τ` when `g` is measurable and almost surely bounded under
`πLam.prod πSig`. -/
lemma integrable_fst_mul_gaussianPDFReal_of_ae_bounded {πLam πSig : Measure ℝ}
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) {C : ℝ}
    (hg_bd : ∀ᵐ p ∂(πLam.prod πSig), |g p| ≤ C) {τ x : ℝ}
    (hint : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ gaussianPDFReal q.2 (Real.toNNReal q.1.2) x)
      (globalLocalParamPrior πLam πSig τ)) :
    Integrable (fun q : (ℝ × ℝ) × ℝ ↦ g q.1 * gaussianPDFReal q.2 (Real.toNNReal q.1.2) x)
      (globalLocalParamPrior πLam πSig τ) := by
  have hg_ae : ∀ᵐ q ∂(globalLocalParamPrior πLam πSig τ), |g q.1| ≤ C := by
    rw [globalLocalParamPrior_def]
    exact Measure.ae_compProd_of_ae_fst (thetaPriorKernel τ)
      (measurableSet_le (hg_meas.norm) measurable_const) hg_bd
  refine (hint.const_mul C).mono' ?_ ?_
  · exact ((hg_meas.comp measurable_fst).mul
      (measurable_uncurry_gaussianPDFReal.comp
        (measurable_snd.prodMk (measurable_fst.snd.real_toNNReal.prodMk measurable_const))))
      |>.aestronglyMeasurable
  · filter_upwards [hg_ae] with q hq
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_right hq (gaussianPDFReal_nonneg _ _ _)

end PosteriorConjugacy

/-! ### 3. Bayes Estimator and Shrinkage Formula -/

section BayesEstimator

/-- **Bayes Estimator** under squared error loss: the posterior mean
`θ̂(x) = E[θ | X = x] = ∫ q, q.2 ∂(globalLocalPosterior πLam πSig τ x)`. -/
def globalLocalBayesEstimator (πLam πSig : Measure ℝ) (τ : ℝ)
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig] (x : ℝ) : ℝ :=
  ∫ q, q.2 ∂(globalLocalPosterior πLam πSig τ x)

/-- Definitional unfolding of `globalLocalBayesEstimator`. -/
lemma globalLocalBayesEstimator_def (πLam πSig : Measure ℝ) (τ x : ℝ)
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig] :
    globalLocalBayesEstimator πLam πSig τ x =
      ∫ q, q.2 ∂(globalLocalPosterior πLam πSig τ x) := rfl

/-- Measurability of `x ↦ globalLocalBayesEstimator πLam πSig τ x`. -/
lemma measurable_globalLocalBayesEstimator (πLam πSig : Measure ℝ) (τ : ℝ)
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig] :
    Measurable (globalLocalBayesEstimator πLam πSig τ) :=
  (measurable_snd.stronglyMeasurable.integral_kernel
    (κ := globalLocalPosterior πLam πSig τ)).measurable

lemma abs_mul_gaussianPDFReal_le {s : ℝ} (hs : 0 < s) (x θ : ℝ) :
    |θ| * gaussianPDFReal θ (Real.toNNReal s) x ≤
      |x| * gaussianPDFReal θ (Real.toNNReal s) x + 1 := by
  have htri : |θ| ≤ |x| + |θ - x| := by
    calc |θ| = |x + (θ - x)| := by ring_nf
      _ ≤ |x| + |θ - x| := abs_add_le _ _
  have hpdf_nn : 0 ≤ gaussianPDFReal θ (Real.toNNReal s) x := gaussianPDFReal_nonneg _ _ _
  have htail : |θ - x| * gaussianPDFReal θ (Real.toNNReal s) x ≤ 1 := by
    rw [gaussianPDFReal, Real.coe_toNNReal _ hs.le]
    set u := |θ - x| / √(2 * s)
    have hu_sq : u ^ 2 = (x - θ) ^ 2 / (2 * s) := by
      dsimp only [u]; rw [div_pow, sq_abs, Real.sq_sqrt (by positivity), sub_sq, sub_sq]; ring
    have hexp : rexp (-(x - θ) ^ 2 / (2 * s)) ≤ (1 + u ^ 2)⁻¹ := by
      rw [show -(x - θ) ^ 2 / (2 * s) = -(u ^ 2) by rw [hu_sq]; ring, Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (u ^ 2)])
    have hu_half : u / (1 + u ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith [sq_nonneg (u - 1)]
    have hsqrt_split : √(2 * π * s) = √π * √(2 * s) := by
      rw [show 2 * π * s = π * (2 * s) by ring, Real.sqrt_mul Real.pi_pos.le]
    have hpi : 1 ≤ √π := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
    have hpi_pos : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
    have h2s_pos : 0 < √(2 * s) := Real.sqrt_pos.mpr (by positivity)
    calc |θ - x| * ((√(2 * π * s))⁻¹ * rexp (-(x - θ) ^ 2 / (2 * s)))
        ≤ |θ - x| * ((√(2 * π * s))⁻¹ * (1 + u ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity))
            (abs_nonneg _)
      _ = (√π)⁻¹ * (u / (1 + u ^ 2)) := by
          dsimp only [u]; rw [hsqrt_split]; field_simp [hpi_pos.ne', h2s_pos.ne']
      _ ≤ 1 * (1 / 2) := by
          refine mul_le_mul (inv_le_one_of_one_le₀ hpi) hu_half
            (div_nonneg (by positivity) (by positivity)) zero_le_one
      _ ≤ 1 := by norm_num
  calc |θ| * gaussianPDFReal θ (Real.toNNReal s) x
      ≤ (|x| + |θ - x|) * gaussianPDFReal θ (Real.toNNReal s) x :=
        mul_le_mul_of_nonneg_right htri hpdf_nn
    _ = |x| * gaussianPDFReal θ (Real.toNNReal s) x +
          |θ - x| * gaussianPDFReal θ (Real.toNNReal s) x := add_mul _ _ _
    _ ≤ |x| * gaussianPDFReal θ (Real.toNNReal s) x + 1 := by linarith

private lemma integrable_snd_mul_gaussianPDFReal {πLam πSig : Measure ℝ}
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig]
    (hSig : ∀ᵐ s ∂πSig, 0 < s) {τ x : ℝ}
    (hint : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ gaussianPDFReal q.2 (Real.toNNReal q.1.2) x)
      (globalLocalParamPrior πLam πSig τ)) :
    Integrable (fun q : (ℝ × ℝ) × ℝ ↦ q.2 * gaussianPDFReal q.2 (Real.toNNReal q.1.2) x)
      (globalLocalParamPrior πLam πSig τ) := by
  refine ((hint.const_mul |x|).add (integrable_const (1 : ℝ))).mono' ?_ ?_
  · exact (measurable_snd.mul (measurable_uncurry_gaussianPDFReal.comp
      (measurable_snd.prodMk (measurable_fst.snd.real_toNNReal.prodMk measurable_const))))
      |>.aestronglyMeasurable
  · filter_upwards [ae_pos_sig_globalLocalParamPrior hSig τ] with q hq
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    exact abs_mul_gaussianPDFReal_le hq x q.2

/-- Integrability of `q ↦ q.2` under `globalLocalPosterior πLam πSig τ x` whenever `0 < Z(x)`
and `hSig : ∀ᵐ s ∂πSig, 0 < s`. -/
lemma integrable_snd_globalLocalPosterior {πLam πSig : Measure ℝ}
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig]
    (hSig : ∀ᵐ s ∂πSig, 0 < s) {τ x : ℝ} (hZ : 0 < globalLocalPartitionZ πLam πSig τ x) :
    Integrable (fun q : (ℝ × ℝ) × ℝ ↦ q.2) (globalLocalPosterior πLam πSig τ x) := by
  have hint : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ gaussianPDFReal q.2 (Real.toNNReal q.1.2) x)
      (globalLocalParamPrior πLam πSig τ) :=
    Integrable.of_integral_ne_zero (by rw [← globalLocalPartitionZ_def]; exact hZ.ne')
  have hm_lik : Measurable fun q : (ℝ × ℝ) × ℝ ↦
      ENNReal.ofReal (gaussianPDFReal q.2 (Real.toNNReal q.1.2) x /
        globalLocalPartitionZ πLam πSig τ x) :=
    ((measurable_uncurry_gaussianPDFReal.comp
      (measurable_snd.prodMk (measurable_fst.snd.real_toNNReal.prodMk measurable_const))).div_const
      _).ennreal_ofReal
  rw [globalLocalPosterior_apply_of_pos hZ,
    integrable_withDensity_iff hm_lik (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have h_eq : (fun q : (ℝ × ℝ) × ℝ ↦ q.2 *
      (ENNReal.ofReal (gaussianPDFReal q.2 (Real.toNNReal q.1.2) x /
        globalLocalPartitionZ πLam πSig τ x)).toReal) =
      fun q ↦ (globalLocalPartitionZ πLam πSig τ x)⁻¹ *
        (q.2 * gaussianPDFReal q.2 (Real.toNNReal q.1.2) x) := by
    ext q
    rw [ENNReal.toReal_ofReal (div_nonneg (gaussianPDFReal_nonneg _ _ _) hZ.le)]
    ring
  rw [h_eq]
  exact (integrable_snd_mul_gaussianPDFReal hSig hint).const_mul _

/-- **Equation (2) of `arXiv:2607.29498v1`**:
for probability measures `πLam, πSig` supported on `(0, ∞)` and `0 < τ`, the Bayes estimator
equals `globalLocalBayesEstimator πLam πSig τ x =
  (∫ q, (1 - shrinkageKappa τ q.1.1) ∂(globalLocalPosterior πLam πSig τ x)) * x` for all `x : ℝ`. -/
theorem globalLocalBayesEstimator_eq_mul_shrinkage {πLam πSig : Measure ℝ}
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig]
    (hLam : ∀ᵐ v ∂πLam, 0 < v) (hSig : ∀ᵐ s ∂πSig, 0 < s) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    globalLocalBayesEstimator πLam πSig τ x =
      (∫ q, (1 - shrinkageKappa τ q.1.1) ∂(globalLocalPosterior πLam πSig τ x)) * x := by
  by_cases hx : x = 0
  · subst hx
    rw [mul_zero, globalLocalBayesEstimator_def]
    by_cases hZ : 0 < globalLocalPartitionZ πLam πSig τ 0
    · have hint : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ gaussianPDFReal q.2 (Real.toNNReal q.1.2) 0)
          (globalLocalParamPrior πLam πSig τ) :=
        Integrable.of_integral_ne_zero (by rw [← globalLocalPartitionZ_def]; exact hZ.ne')
      have hint2 := integrable_snd_mul_gaussianPDFReal hSig hint
      have hm_lik : Measurable fun q : (ℝ × ℝ) × ℝ ↦
          ENNReal.ofReal (gaussianPDFReal q.2 (Real.toNNReal q.1.2) 0 /
            globalLocalPartitionZ πLam πSig τ 0) :=
        ((measurable_uncurry_gaussianPDFReal.comp
          (measurable_snd.prodMk
            (measurable_fst.snd.real_toNNReal.prodMk measurable_const))).div_const
          _).ennreal_ofReal
      rw [globalLocalPosterior_apply_of_pos hZ,
        integral_withDensity_eq_integral_toReal_smul hm_lik
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      have hsmul : (fun q : (ℝ × ℝ) × ℝ ↦
          (ENNReal.ofReal (gaussianPDFReal q.2 (Real.toNNReal q.1.2) 0 /
            globalLocalPartitionZ πLam πSig τ 0)).toReal • q.2) =
          fun q ↦ (globalLocalPartitionZ πLam πSig τ 0)⁻¹ *
            (q.2 * gaussianPDFReal q.2 (Real.toNNReal q.1.2) 0) := by
        ext q
        rw [ENNReal.toReal_ofReal (div_nonneg (gaussianPDFReal_nonneg _ _ _) hZ.le), smul_eq_mul]
        ring
      rw [hsmul, integral_const_mul, globalLocalParamPrior_def, Measure.integral_compProd hint2]
      have h0 : ∫ p, ∫ θ, θ * gaussianPDFReal θ (Real.toNNReal p.2) 0 ∂thetaPriorKernel τ p
          ∂(πLam.prod πSig) = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_pos_prod hLam hSig] with p ⟨hp1, hp2⟩
        change ∫ θ, θ * gaussianPDFReal θ (Real.toNNReal p.2) 0 ∂(thetaPriorKernel τ p) = 0
        rw [thetaPriorKernel_apply, integral_mul_gaussianPDFReal_gaussianReal hp2 hp1 hτ 0,
          mul_zero, zero_mul]
      rw [h0, mul_zero]
    · rw [globalLocalPosterior_apply_of_nonpos (not_lt.mp hZ), globalLocalParamPrior_def]
      by_cases hint_snd : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ q.2)
          ((πLam.prod πSig) ⊗ₘ thetaPriorKernel τ)
      · rw [Measure.integral_compProd hint_snd]
        refine integral_eq_zero_of_ae ?_
        filter_upwards with p
        change ∫ θ, θ ∂(thetaPriorKernel τ p) = 0
        rw [thetaPriorKernel_apply, integral_id_gaussianReal]
      · exact integral_undef hint_snd
  · have hZ : 0 < globalLocalPartitionZ πLam πSig τ x :=
      globalLocalPartitionZ_pos_of_ne_zero hLam hSig hτ hx
    have hint := integrable_gaussianPDFReal_globalLocalParamPrior_of_ne_zero hLam hSig hτ hx
    have hint2 := integrable_snd_mul_gaussianPDFReal hSig hint
    have hm_lik : Measurable fun q : (ℝ × ℝ) × ℝ ↦
        ENNReal.ofReal (gaussianPDFReal q.2 (Real.toNNReal q.1.2) x /
          globalLocalPartitionZ πLam πSig τ x) :=
      ((measurable_uncurry_gaussianPDFReal.comp
        (measurable_snd.prodMk
          (measurable_fst.snd.real_toNNReal.prodMk measurable_const))).div_const
        _).ennreal_ofReal
    have hlhs : globalLocalBayesEstimator πLam πSig τ x =
        (globalLocalPartitionZ πLam πSig τ x)⁻¹ *
          ∫ p, (1 - shrinkageKappa τ p.1) * x *
            gaussianPDFReal 0 (Real.toNNReal (p.2 * (1 + p.1 * τ ^ 2))) x ∂(πLam.prod πSig) := by
      rw [globalLocalBayesEstimator_def, globalLocalPosterior_apply_of_pos hZ,
        integral_withDensity_eq_integral_toReal_smul hm_lik
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      have hsmul : (fun q : (ℝ × ℝ) × ℝ ↦
          (ENNReal.ofReal (gaussianPDFReal q.2 (Real.toNNReal q.1.2) x /
            globalLocalPartitionZ πLam πSig τ x)).toReal • q.2) =
          fun q ↦ (globalLocalPartitionZ πLam πSig τ x)⁻¹ *
            (q.2 * gaussianPDFReal q.2 (Real.toNNReal q.1.2) x) := by
        ext q
        rw [ENNReal.toReal_ofReal (div_nonneg (gaussianPDFReal_nonneg _ _ _) hZ.le), smul_eq_mul]
        ring
      rw [hsmul, integral_const_mul, globalLocalParamPrior_def, Measure.integral_compProd hint2]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [ae_pos_prod hLam hSig] with p ⟨hp1, hp2⟩
      rw [thetaPriorKernel_apply, integral_mul_gaussianPDFReal_gaussianReal hp2 hp1 hτ x]
    let g₁ : ℝ × ℝ → ℝ := fun p ↦ 1 - shrinkageKappa τ p.1
    have hg_meas : Measurable g₁ :=
      measurable_const.sub ((measurable_const.add (measurable_fst.mul_const (τ ^ 2))).inv)
    have hg_bd : ∀ᵐ p ∂(πLam.prod πSig), |g₁ p| ≤ 1 := by
      filter_upwards [ae_pos_prod hLam hSig] with p ⟨hp1, _⟩
      dsimp only [g₁]
      rw [abs_of_nonneg (one_sub_shrinkageKappa_nonneg τ hp1.le)]
      exact one_sub_shrinkageKappa_le_one τ hp1.le
    have hg_int := integrable_fst_mul_gaussianPDFReal_of_ae_bounded hg_meas hg_bd hint
    have hrhs := integral_fst_globalLocalPosterior hLam hSig hτ hZ hg_int
    rw [hlhs, hrhs, div_eq_inv_mul, mul_assoc, ← integral_mul_const]
    congr 2
    ext p
    dsimp only [g₁]
    ring

/-- Almost-sure bounds `0 ≤ shrinkageKappa τ q.1.1 ≤ 1` under
`globalLocalPosterior πLam πSig τ x`. -/
lemma ae_shrinkageKappa_mem_Icc_globalLocalPosterior {πLam πSig : Measure ℝ}
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig]
    (hLam : ∀ᵐ v ∂πLam, 0 < v) (τ x : ℝ) :
    ∀ᵐ q ∂(globalLocalPosterior πLam πSig τ x),
      0 ≤ shrinkageKappa τ q.1.1 ∧ shrinkageKappa τ q.1.1 ≤ 1 := by
  have hprior : ∀ᵐ q ∂(globalLocalParamPrior πLam πSig τ), 0 < q.1.1 := by
    rw [globalLocalParamPrior_def]
    exact Measure.ae_compProd_of_ae_fst (thetaPriorKernel τ)
      (measurableSet_lt measurable_const measurable_fst)
      (Measure.quasiMeasurePreserving_fst.ae hLam)
  have hac : globalLocalPosterior πLam πSig τ x ≪ globalLocalParamPrior πLam πSig τ := by
    by_cases hZ : 0 < globalLocalPartitionZ πLam πSig τ x
    · rw [globalLocalPosterior_apply_of_pos hZ]
      exact withDensity_absolutelyContinuous _ _
    · rw [globalLocalPosterior_apply_of_nonpos (not_lt.mp hZ)]
  filter_upwards [hac hprior] with q hq
  exact ⟨shrinkageKappa_nonneg τ hq.le, shrinkageKappa_le_one τ hq.le⟩

/-- `globalLocalBayesEstimator πLam πSig τ x` is bounded in absolute value by `|x|` when
`πLam, πSig` are probability measures supported on `(0, ∞)` and `0 < τ`. -/
theorem abs_globalLocalBayesEstimator_le {πLam πSig : Measure ℝ}
    [IsProbabilityMeasure πLam] [IsProbabilityMeasure πSig]
    (hLam : ∀ᵐ v ∂πLam, 0 < v) (hSig : ∀ᵐ s ∂πSig, 0 < s) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    |globalLocalBayesEstimator πLam πSig τ x| ≤ |x| := by
  rw [globalLocalBayesEstimator_eq_mul_shrinkage hLam hSig hτ x, abs_mul]
  have hmem : ∀ᵐ q ∂(globalLocalPosterior πLam πSig τ x),
      1 - shrinkageKappa τ q.1.1 ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [ae_shrinkageKappa_mem_Icc_globalLocalPosterior hLam τ x] with q ⟨hq0, hq1⟩
    exact ⟨by linarith, by linarith⟩
  have hge : 0 ≤ ∫ q, (1 - shrinkageKappa τ q.1.1) ∂(globalLocalPosterior πLam πSig τ x) :=
    integral_nonneg_of_ae (hmem.mono fun _ h ↦ h.1)
  have hle : ∫ q, (1 - shrinkageKappa τ q.1.1) ∂(globalLocalPosterior πLam πSig τ x) ≤ 1 := by
    calc ∫ q, (1 - shrinkageKappa τ q.1.1) ∂(globalLocalPosterior πLam πSig τ x)
        ≤ ∫ _, (1 : ℝ) ∂(globalLocalPosterior πLam πSig τ x) :=
          integral_mono_of_nonneg (hmem.mono fun _ h ↦ h.1) (integrable_const 1)
            (hmem.mono fun _ h ↦ h.2)
      _ = 1 := by simp
  rw [abs_of_nonneg hge]
  exact mul_le_of_le_one_left (abs_nonneg x) hle

end BayesEstimator

end Papers.arxiv_2607_29498
