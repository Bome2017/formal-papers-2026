module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sie Hendrata Dharmawan (Hendrata Dharmawan) and Peter Chin, "When Is Membership Graded?
Identifiability and Resolution Limits of a Graded Gaussian Mixture Model", arXiv:2611.21863 (v1),
https://arxiv.org/abs/2611.21863. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Topology.Order.AtTopBotIxx
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Measurability
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Continuity
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Mixture.Basic
import TauCeti.Probability.Moments.Mixture

/-!
# The Graded Two-Component Gaussian Mixture Model

This module formalizes Section 2 (the two-type model and its symmetric specialization), the
corresponding density and conditional representation, the hard-membership limit as concentration
`c → 0⁺`, and the basic moment-generating function, exponential integrability, mean, and variance
identities from Dharmawan and Chin, *When Is Membership Graded? Identifiability and Resolution
Limits of a Graded Gaussian Mixture Model* (`arXiv:2611.21863v1`).

## Main definitions

- `Papers.arxiv_2611_21863.condVar`: conditional variance `u² σ₁² + (1 - u)² σ₂²` as an `ℝ≥0`.
- `Papers.arxiv_2611_21863.g2m2Measure`: law of the two-type graded Gaussian mixture
  `X = U Y₁ + (1 - U) Y₂`, presented as a Beta mixture of Gaussian laws.
- `Papers.arxiv_2611_21863.g2m2Density`: marginal Lebesgue density `f(x)` of the two-type model.
- `symG2M2Measure`: symmetric specialization `s = (μ₁ - μ₂)/2`, `t = σ₁ = σ₂`,
  `r = a = b` with `μ₁ = s`, `μ₂ = -s`.
- `symG2M2Density`: marginal Lebesgue density `f_θ(x)` of the symmetric model.

## Main results

- `Papers.arxiv_2611_21863.hasLaw_g2m2Measure`: equivalence between the conditional mixture
  `g2m2Measure` and `U * Y₁ + (1 - U) * Y₂` for mutually independent `U ~ Beta(a, b)`,
  `Y₁ ~ N(μ₁, σ₁²)`, `Y₂ ~ N(μ₂, σ₂²)`.
- `g2m2Measure_eq_withDensity`, `hasPDF_g2m2Measure`,
  `Papers.arxiv_2611_21863.g2m2Density_pos`, `Papers.arxiv_2611_21863.continuous_g2m2Density`:
  absolute continuity, positivity, continuity, and `HasPDF` for positive shapes and standard
  deviations.
- `Papers.arxiv_2611_21863.g2m2Measure_swap`, `Papers.arxiv_2611_21863.g2m2Density_swap`: label-swap
  invariance `(μ₁, μ₂, σ₁, σ₂, a, b) ↦ (μ₂, μ₁, σ₂, σ₁, b, a)`.
- `Papers.arxiv_2611_21863.tendsto_g2m2Measure_concentration_nhdsGT_zero`: weak convergence as
  `c → 0⁺` to the two-point Gaussian mixture `p N(μ₁, σ₁²) + (1 - p) N(μ₂, σ₂²)`.
- `Papers.arxiv_2611_21863.hasLaw_symG2M2Measure`,
  `Papers.arxiv_2611_21863.isNegInvariant_symG2M2Measure`,
  `Papers.arxiv_2611_21863.symG2M2Measure_scale`, `Papers.arxiv_2611_21863.symG2M2Density_scale`:
  latent-representation equivalence, negation invariance, `s ↦ -s` invariance, and scale
  equivariance of the symmetric model.
- `Papers.arxiv_2611_21863.integrableExpSet_g2m2Measure`, `Papers.arxiv_2611_21863.mgf_g2m2Measure`,
  `Papers.arxiv_2611_21863.mgf_symG2M2Measure`, `Papers.arxiv_2611_21863.integral_id_g2m2Measure`,
  `Papers.arxiv_2611_21863.variance_id_g2m2Measure`,
  `Papers.arxiv_2611_21863.variance_id_symG2M2Measure`:
  all exponential moments exist, integral formulas for the MGF, and exact mean and variance.

## Source correspondence

- `sections/model.tex` (`\label{sec:model}`, equations
  `\eqref{eq:model}`, `\eqref{eq:conditional}`, `\eqref{eq:symmetric}`, hard-membership limit,
  and scale equivariance).
- `sections/identifiability.tex` (`\label{sec:ident}`, MGF
  integral representation).
- `sections/graded_vs_hard.tex` (`\label{sec:hard}`, Lemma
  `\label{lem:cumulants}`, variance `v` of `f_θ`).
- `sections/appendix.tex` (`\label{app:sweep}`, variance of
  the two-type model).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2611_21863

/-! ### Conditional variance and basic bounds -/

/-- Conditional variance `u² σ₁² + (1 - u)² σ₂²` as an `ℝ≥0`. -/
def condVar (σ₁ σ₂ u : ℝ) : ℝ≥0 :=
  NNReal.mk (u ^ 2 * σ₁ ^ 2 + (1 - u) ^ 2 * σ₂ ^ 2) (by positivity)

/-- Unfolding lemma for `condVar`. -/
theorem condVar_def (σ₁ σ₂ u : ℝ) :
    condVar σ₁ σ₂ u = NNReal.mk (u ^ 2 * σ₁ ^ 2 + (1 - u) ^ 2 * σ₂ ^ 2) (by positivity) := (rfl)

/-- Coercion of `condVar` to `ℝ`. -/
@[simp]
theorem coe_condVar (σ₁ σ₂ u : ℝ) :
    (condVar σ₁ σ₂ u : ℝ) = u ^ 2 * σ₁ ^ 2 + (1 - u) ^ 2 * σ₂ ^ 2 := (rfl)

/-- At `u = 0`, the conditional variance reduces to `σ₂²`. -/
@[simp]
theorem condVar_zero (σ₁ σ₂ : ℝ) :
    condVar σ₁ σ₂ 0 = NNReal.mk (σ₂ ^ 2) (sq_nonneg σ₂) :=
  NNReal.eq (by simp)

/-- At `u = 1`, the conditional variance reduces to `σ₁²`. -/
@[simp]
theorem condVar_one (σ₁ σ₂ : ℝ) :
    condVar σ₁ σ₂ 1 = NNReal.mk (σ₁ ^ 2) (sq_nonneg σ₁) :=
  NNReal.eq (by simp)

/-- Reflecting `u ↦ 1 - u` swaps the two standard deviation parameters in `condVar`. -/
theorem condVar_one_sub (σ₁ σ₂ u : ℝ) :
    condVar σ₁ σ₂ (1 - u) = condVar σ₂ σ₁ u := by
  refine NNReal.eq ?_
  simp only [coe_condVar, sub_sub_cancel]
  ring

/-- In the equal-variance case `σ₁ = σ₂ = t`, `condVar t t u` equals `t² (1 + (2u - 1)²) / 2`. -/
theorem coe_condVar_sym (t u : ℝ) :
    (condVar t t u : ℝ) = t ^ 2 * (1 + (2 * u - 1) ^ 2) / 2 := by
  simp only [coe_condVar]
  ring

/-- Scaling both standard deviations by `t` scales `condVar` by `t²`. -/
theorem condVar_scale (t σ₁ σ₂ u : ℝ) :
    condVar (t * σ₁) (t * σ₂) u = NNReal.mk (t ^ 2) (sq_nonneg t) * condVar σ₁ σ₂ u := by
  refine NNReal.eq ?_
  simp only [coe_condVar, NNReal.coe_mul, NNReal.coe_mk]
  ring

/-- `condVar σ₁ σ₂` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_condVar (σ₁ σ₂ : ℝ) : Continuous (condVar σ₁ σ₂) := by
  have h : condVar σ₁ σ₂ = fun u ↦ Real.toNNReal (u ^ 2 * σ₁ ^ 2 + (1 - u) ^ 2 * σ₂ ^ 2) := by
    ext u
    have hnn : 0 ≤ u ^ 2 * σ₁ ^ 2 + (1 - u) ^ 2 * σ₂ ^ 2 := by positivity
    simp [coe_condVar, Real.coe_toNNReal _ hnn]
  rw [h]
  fun_prop

/-- `condVar σ₁ σ₂` is measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_condVar (σ₁ σ₂ : ℝ) : Measurable (condVar σ₁ σ₂) :=
  (continuous_condVar σ₁ σ₂).measurable

/-- Global quadratic lower bound on the conditional variance:
`σ₁² σ₂² / (σ₁² + σ₂²) ≤ u² σ₁² + (1 - u)² σ₂²` for every `u : ℝ`. -/
theorem condVar_ge (σ₁ σ₂ u : ℝ) :
    σ₁ ^ 2 * σ₂ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2) ≤ (condVar σ₁ σ₂ u : ℝ) := by
  by_cases hsum : σ₁ ^ 2 + σ₂ ^ 2 = 0
  · simp only [hsum, div_zero, coe_condVar]
    positivity
  · have hpos : 0 < σ₁ ^ 2 + σ₂ ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hsum)
    rw [div_le_iff₀ hpos, coe_condVar]
    have hid :
        (u ^ 2 * σ₁ ^ 2 + (1 - u) ^ 2 * σ₂ ^ 2) * (σ₁ ^ 2 + σ₂ ^ 2) - σ₁ ^ 2 * σ₂ ^ 2 =
          (u * σ₁ ^ 2 - (1 - u) * σ₂ ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg (u * σ₁ ^ 2 - (1 - u) * σ₂ ^ 2)]

/-- When `σ₁ ≠ 0` and `σ₂ ≠ 0`, `condVar σ₁ σ₂ u` is strictly positive (hence nonzero)
for all `u`. -/
theorem condVar_ne_zero {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) (u : ℝ) :
    condVar σ₁ σ₂ u ≠ 0 := by
  have hpos : 0 < (condVar σ₁ σ₂ u : ℝ) := by
    refine lt_of_lt_of_le ?_ (condVar_ge σ₁ σ₂ u)
    positivity
  exact NNReal.coe_ne_zero.mp hpos.ne'

/-- On `[0, 1]`, `condVar σ₁ σ₂ u` is bounded above by `σ₁² + σ₂²`. -/
theorem condVar_le_add {σ₁ σ₂ u : ℝ} (hu : u ∈ Icc 0 1) :
    (condVar σ₁ σ₂ u : ℝ) ≤ σ₁ ^ 2 + σ₂ ^ 2 := by
  simp only [coe_condVar]
  have hu1 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
  have hu2 : (1 - u) ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
  nlinarith [sq_nonneg σ₁, sq_nonneg σ₂]

/-- On `[0, 1]`, `condVar σ₁ σ₂ u` is bounded above by `max (σ₁²) (σ₂²)`. -/
theorem condVar_le_max {σ₁ σ₂ u : ℝ} (hu : u ∈ Icc 0 1) :
    (condVar σ₁ σ₂ u : ℝ) ≤ max (σ₁ ^ 2) (σ₂ ^ 2) := by
  simp only [coe_condVar]
  have hu1 : u ^ 2 ≤ u := by nlinarith [hu.1, hu.2]
  have hu2 : (1 - u) ^ 2 ≤ 1 - u := by nlinarith [hu.1, hu.2]
  calc
    u ^ 2 * σ₁ ^ 2 + (1 - u) ^ 2 * σ₂ ^ 2
        ≤ u * σ₁ ^ 2 + (1 - u) * σ₂ ^ 2 := by
          gcongr
    _ ≤ u * max (σ₁ ^ 2) (σ₂ ^ 2) + (1 - u) * max (σ₁ ^ 2) (σ₂ ^ 2) := by
          gcongr
          · exact hu.1
          · exact le_max_left _ _
          · exact sub_nonneg.mpr hu.2
          · exact le_max_right _ _
    _ = max (σ₁ ^ 2) (σ₂ ^ 2) := by ring

/-! ### Two-type graded Gaussian mixture measure and density -/

/-- The conditional Gaussian mixture kernel `u ↦ N(u μ₁ + (1 - u) μ₂, u² σ₁² + (1 - u)² σ₂²)`. -/
private def g2m2Kernel (μ₁ μ₂ σ₁ σ₂ : ℝ) (u : ℝ) : Measure ℝ :=
  gaussianReal (u * μ₁ + (1 - u) * μ₂) (condVar σ₁ σ₂ u)

private instance isProbabilityMeasure_g2m2Kernel (μ₁ μ₂ σ₁ σ₂ u : ℝ) :
    IsProbabilityMeasure (g2m2Kernel μ₁ μ₂ σ₁ σ₂ u) := by
  unfold g2m2Kernel; infer_instance

@[fun_prop]
private lemma measurable_g2m2Kernel (μ₁ μ₂ σ₁ σ₂ : ℝ) : Measurable (g2m2Kernel μ₁ μ₂ σ₁ σ₂) := by
  unfold g2m2Kernel
  refine measurable_gaussianReal.comp (Measurable.prodMk ?_ (measurable_condVar σ₁ σ₂))
  fun_prop

@[fun_prop]
private lemma measurable_gaussianPDFReal_cond (μ₁ μ₂ σ₁ σ₂ x : ℝ) :
    Measurable fun u ↦ gaussianPDFReal (u * μ₁ + (1 - u) * μ₂) (condVar σ₁ σ₂ u) x := by
  unfold gaussianPDFReal
  fun_prop

@[fun_prop]
private lemma measurable_uncurry_gaussianPDF_cond (μ₁ μ₂ σ₁ σ₂ : ℝ) :
    Measurable fun p : ℝ × ℝ ↦
      gaussianPDF (p.1 * μ₁ + (1 - p.1) * μ₂) (condVar σ₁ σ₂ p.1) p.2 := by
  unfold gaussianPDF gaussianPDFReal
  fun_prop

/-- The law of the two-type graded Gaussian mixture model:
`U ~ Beta(a, b)`, `X | U = u ~ N(u μ₁ + (1 - u) μ₂, u² σ₁² + (1 - u)² σ₂²)`. -/
def g2m2Measure (μ₁ μ₂ σ₁ σ₂ a b : ℝ) : Measure ℝ :=
  (betaMeasure a b).bind fun u ↦ gaussianReal (u * μ₁ + (1 - u) * μ₂) (condVar σ₁ σ₂ u)

/-- Unfolding lemma for `g2m2Measure`. -/
theorem g2m2Measure_def (μ₁ μ₂ σ₁ σ₂ a b : ℝ) :
    g2m2Measure μ₁ μ₂ σ₁ σ₂ a b =
      (betaMeasure a b).bind fun u ↦ gaussianReal (u * μ₁ + (1 - u) * μ₂) (condVar σ₁ σ₂ u) :=
  (rfl)

private lemma g2m2Measure_eq_bind_kernel (μ₁ μ₂ σ₁ σ₂ a b : ℝ) :
    g2m2Measure μ₁ μ₂ σ₁ σ₂ a b = (betaMeasure a b).bind (g2m2Kernel μ₁ μ₂ σ₁ σ₂) :=
  (rfl)

/-- For positive shape parameters `a, b > 0`, `g2m2Measure` is a probability measure. -/
theorem isProbabilityMeasure_g2m2Measure {μ₁ μ₂ σ₁ σ₂ a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (g2m2Measure μ₁ μ₂ σ₁ σ₂ a b) := by
  rw [g2m2Measure_eq_bind_kernel]
  let _ := isProbabilityMeasureBeta ha hb
  exact MeasureTheory.isProbabilityMeasure_bind (measurable_g2m2Kernel μ₁ μ₂ σ₁ σ₂).aemeasurable
    (ae_of_all _ fun _ ↦ by unfold g2m2Kernel; infer_instance)

/-- Label-swap symmetry of `g2m2Measure`: swapping `(μ₁, σ₁, a)` and `(μ₂, σ₂, b)` preserves
the marginal law because `1 - U ~ Beta(b, a)`. -/
theorem g2m2Measure_swap (μ₁ μ₂ σ₁ σ₂ a b : ℝ) :
    g2m2Measure μ₁ μ₂ σ₁ σ₂ a b = g2m2Measure μ₂ μ₁ σ₂ σ₁ b a := by
  rw [g2m2Measure_eq_bind_kernel, g2m2Measure_eq_bind_kernel,
    ← TauCeti.Probability.betaMeasure_map_one_sub a b,
    Measure.bind_map (by fun_prop) (measurable_g2m2Kernel μ₂ μ₁ σ₂ σ₁).aemeasurable]
  congr 1
  funext u
  have hm : (1 - u) * μ₂ + (1 - (1 - u)) * μ₁ = u * μ₁ + (1 - u) * μ₂ := by ring
  simp only [g2m2Kernel, hm, condVar_one_sub]

/-- **Latent representation (`eq:model`):** For mutually independent `U ~ Beta(a, b)`,
`Y₁ ~ N(μ₁, σ₁²)`, and `Y₂ ~ N(μ₂, σ₂²)`, the convex combination `U Y₁ + (1 - U) Y₂` has law
`g2m2Measure μ₁ μ₂ σ₁ σ₂ a b`. -/
theorem hasLaw_g2m2Measure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U Y₁ Y₂ : Ω → ℝ} {μ₁ μ₂ σ₁ σ₂ a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hindep : iIndepFun ![U, Y₁, Y₂] P)
    (hU : HasLaw U (betaMeasure a b) P)
    (hY₁ : HasLaw Y₁ (gaussianReal μ₁ (NNReal.mk (σ₁ ^ 2) (sq_nonneg σ₁))) P)
    (hY₂ : HasLaw Y₂ (gaussianReal μ₂ (NNReal.mk (σ₂ ^ 2) (sq_nonneg σ₂))) P) :
    HasLaw (fun ω ↦ U ω * Y₁ ω + (1 - U ω) * Y₂ ω) (g2m2Measure μ₁ μ₂ σ₁ σ₂ a b) P := by
  let _ := isProbabilityMeasureBeta ha hb
  let _ := hU.isProbabilityMeasure
  let γ₁ : Measure ℝ := gaussianReal μ₁ (NNReal.mk (σ₁ ^ 2) (sq_nonneg σ₁))
  let γ₂ : Measure ℝ := gaussianReal μ₂ (NNReal.mk (σ₂ ^ 2) (sq_nonneg σ₂))
  let μvec : Fin 3 → Measure ℝ := ![betaMeasure a b, γ₁, γ₂]
  have hprob_vec : ∀ i : Fin 3, IsProbabilityMeasure (μvec i) := fun i ↦ by
    fin_cases i
    · exact isProbabilityMeasureBeta ha hb
    · exact inferInstanceAs (IsProbabilityMeasure γ₁)
    · exact inferInstanceAs (IsProbabilityMeasure γ₂)
  have hsf_vec : ∀ i : Fin 3, SigmaFinite (μvec i) := fun i ↦ by
    let _ := hprob_vec i
    infer_instance
  have hlaw_vec : ∀ i : Fin 3, HasLaw (![U, Y₁, Y₂] i) (μvec i) P := by
    intro i
    fin_cases i
    · exact hU
    · exact hY₁
    · exact hY₂
  have hpi : HasLaw (fun ω (i : Fin 3) ↦ ![U, Y₁, Y₂] i ω) (Measure.pi μvec) P :=
    hindep.hasLaw_pi hlaw_vec
  -- Decompose `Measure.pi μvec` on `Fin 3` into `(betaMeasure a b).prod (γ₁.prod γ₂)`.
  let e12 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)))
  have hmp12 : MeasurePreserving e12
      (Measure.pi fun i : Fin 2 ↦ μvec (Fin.succ i))
      ((μvec 1).prod (μvec 2)) := by
    have h1 := measurePreserving_piFinSuccAbove (fun i : Fin 2 ↦ μvec (Fin.succ i)) 0
    have h2 : MeasurePreserving (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ))
        (Measure.pi fun j : Fin 1 ↦ μvec (Fin.succ (Fin.succ j))) (μvec 2) :=
      measurePreserving_piUnique (fun j : Fin 1 ↦ μvec (Fin.succ (Fin.succ j)))
    exact ((MeasurePreserving.id (μvec 1)).prod h2).comp h1
  let ψ : (Fin 3 → ℝ) → ℝ × (ℝ × ℝ) := fun x ↦ (x 0, (x 1, x 2))
  have hψ_meas : Measurable ψ := by fun_prop
  have hψ_eq : ψ = (Prod.map id e12) ∘
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0) := by
    ext x <;> rfl
  have hmp_all : MeasurePreserving ψ (Measure.pi μvec)
      ((μvec 0).prod ((μvec 1).prod (μvec 2))) := by
    rw [hψ_eq]
    exact ((MeasurePreserving.id (μvec 0)).prod hmp12).comp
      (measurePreserving_piFinSuccAbove μvec 0)
  have htriple :
      HasLaw (fun ω ↦ (U ω, (Y₁ ω, Y₂ ω))) ((betaMeasure a b).prod (γ₁.prod γ₂)) P := by
    have hcomp : HasLaw (ψ ∘ fun ω (i : Fin 3) ↦ ![U, Y₁, Y₂] i ω)
        ((μvec 0).prod ((μvec 1).prod (μvec 2))) P :=
      HasLaw.comp ⟨hψ_meas.aemeasurable, hmp_all.map_eq⟩ hpi
    exact hcomp
  -- Push forward along `(u, y₁, y₂) ↦ u * y₁ + (1 - u) * y₂` and rewrite as a Beta bind.
  let Φ : ℝ × (ℝ × ℝ) → ℝ := fun p ↦ p.1 * p.2.1 + (1 - p.1) * p.2.2
  have hΦ_meas : Measurable Φ := by fun_prop
  have hΦ : HasLaw (fun ω ↦ U ω * Y₁ ω + (1 - U ω) * Y₂ ω)
      (((betaMeasure a b).prod (γ₁.prod γ₂)).map Φ) P :=
    HasLaw.comp ⟨hΦ_meas.aemeasurable, rfl⟩ htriple
  have hmap_eq :
      ((betaMeasure a b).prod (γ₁.prod γ₂)).map Φ = g2m2Measure μ₁ μ₂ σ₁ σ₂ a b := by
    have hprob12 : IsProbabilityMeasure (γ₁.prod γ₂) := by
      dsimp [γ₁, γ₂]; infer_instance
    rw [Measure.prod_eq_of_sfinite (betaMeasure a b) (γ₁.prod γ₂),
      Measure.map_bind (Measurable.map_prodMk_left.aemeasurable) hΦ_meas.aemeasurable]
    rw [g2m2Measure_def]
    congr 1
    funext u
    rw [Measure.map_map hΦ_meas (by fun_prop)]
    have hconv :
        (γ₁.prod γ₂).map (fun p : ℝ × ℝ ↦ u * p.1 + (1 - u) * p.2) =
        (γ₁.map (fun y₁ ↦ u * y₁)) ∗ (γ₂.map (fun y₂ ↦ (1 - u) * y₂)) := by
      rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
        Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    change (γ₁.prod γ₂).map (fun p : ℝ × ℝ ↦ u * p.1 + (1 - u) * p.2) =
      gaussianReal (u * μ₁ + (1 - u) * μ₂) (condVar σ₁ σ₂ u)
    rw [hconv]
    dsimp [γ₁, γ₂]
    rw [gaussianReal_map_const_mul, gaussianReal_map_const_mul,
      gaussianReal_conv_gaussianReal]
    congr 1
  rwa [hmap_eq] at hΦ

/-- The marginal Lebesgue density of the two-type graded Gaussian mixture model. -/
def g2m2Density (μ₁ μ₂ σ₁ σ₂ a b x : ℝ) : ℝ :=
  ∫ u, gaussianPDFReal (u * μ₁ + (1 - u) * μ₂) (condVar σ₁ σ₂ u) x ∂(betaMeasure a b)

/-- Unfolding lemma for `g2m2Density`. -/
theorem g2m2Density_def (μ₁ μ₂ σ₁ σ₂ a b x : ℝ) :
    g2m2Density μ₁ μ₂ σ₁ σ₂ a b x =
      ∫ u, gaussianPDFReal (u * μ₁ + (1 - u) * μ₂) (condVar σ₁ σ₂ u) x ∂(betaMeasure a b) :=
  (rfl)

/-- The marginal density `g2m2Density` is everywhere nonnegative. -/
theorem g2m2Density_nonneg (μ₁ μ₂ σ₁ σ₂ a b x : ℝ) :
    0 ≤ g2m2Density μ₁ μ₂ σ₁ σ₂ a b x :=
  integral_nonneg fun _ ↦ gaussianPDFReal_nonneg _ _ _

/-- Label-swap symmetry of `g2m2Density`. -/
theorem g2m2Density_swap (μ₁ μ₂ σ₁ σ₂ a b x : ℝ) :
    g2m2Density μ₁ μ₂ σ₁ σ₂ a b x = g2m2Density μ₂ μ₁ σ₂ σ₁ b a x := by
  rw [g2m2Density_def, g2m2Density_def, ← TauCeti.Probability.betaMeasure_map_one_sub a b,
    integral_map (by fun_prop) (measurable_gaussianPDFReal_cond μ₂ μ₁ σ₂ σ₁ x).aestronglyMeasurable]
  congr 1
  funext u
  have hm : (1 - u) * μ₂ + (1 - (1 - u)) * μ₁ = u * μ₁ + (1 - u) * μ₂ := by ring
  rw [hm, condVar_one_sub]

/-- For `σ₁, σ₂ > 0`, the conditional Gaussian density at `x` is bounded uniformly in `u : ℝ`
and hence integrable against `Beta(a, b)` for `a, b > 0`. -/
theorem integrable_gaussianPDFReal_cond_betaMeasure {μ₁ μ₂ σ₁ σ₂ a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (x : ℝ) :
    Integrable (fun u ↦ gaussianPDFReal (u * μ₁ + (1 - u) * μ₂) (condVar σ₁ σ₂ u) x)
      (betaMeasure a b) := by
  let _ := isProbabilityMeasureBeta ha hb
  let v₀ : ℝ := σ₁ ^ 2 * σ₂ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2)
  have hv₀ : 0 < v₀ := by positivity
  refine Integrable.of_bound
    (measurable_gaussianPDFReal_cond μ₁ μ₂ σ₁ σ₂ x).aestronglyMeasurable
    (Real.sqrt (2 * π * v₀))⁻¹ (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal]
  have hle : Real.exp (-(x - (u * μ₁ + (1 - u) * μ₂)) ^ 2 /
      (2 * (condVar σ₁ σ₂ u : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hsqrt : Real.sqrt (2 * π * v₀) ≤ Real.sqrt (2 * π * (condVar σ₁ σ₂ u : ℝ)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (condVar_ge σ₁ σ₂ u) (by positivity))
  have hinv : (Real.sqrt (2 * π * (condVar σ₁ σ₂ u : ℝ)))⁻¹ ≤ (Real.sqrt (2 * π * v₀))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt
  calc
    (Real.sqrt (2 * π * (condVar σ₁ σ₂ u : ℝ)))⁻¹ *
        Real.exp (-(x - (u * μ₁ + (1 - u) * μ₂)) ^ 2 / (2 * (condVar σ₁ σ₂ u : ℝ)))
      ≤ (Real.sqrt (2 * π * (condVar σ₁ σ₂ u : ℝ)))⁻¹ * 1 := by
          gcongr
    _ ≤ (Real.sqrt (2 * π * v₀))⁻¹ := by simpa using hinv

/-- For `a, b, σ₁, σ₂ > 0`, the marginal density `g2m2Density` is strictly positive everywhere. -/
theorem g2m2Density_pos {μ₁ μ₂ σ₁ σ₂ a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (x : ℝ) :
    0 < g2m2Density μ₁ μ₂ σ₁ σ₂ a b x := by
  let _ := isProbabilityMeasureBeta ha hb
  let v₀ : ℝ := σ₁ ^ 2 * σ₂ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2)
  have hv₀ : 0 < v₀ := by positivity
  let c : ℝ := (Real.sqrt (2 * π * (σ₁ ^ 2 + σ₂ ^ 2)))⁻¹ *
    Real.exp (-((|x| + |μ₁| + |μ₂|) ^ 2 / (2 * v₀)))
  have hc_pos : 0 < c :=
    mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)
  have hae : ∀ᵐ u ∂betaMeasure a b,
      c ≤ gaussianPDFReal (u * μ₁ + (1 - u) * μ₂) (condVar σ₁ σ₂ u) x := by
    filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure a b] with u hu
    have hmean : |x - (u * μ₁ + (1 - u) * μ₂)| ≤ |x| + |μ₁| + |μ₂| := by
      have huabs : |u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
      have h1uabs : |1 - u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
      calc
        |x - (u * μ₁ + (1 - u) * μ₂)|
          ≤ |x| + |u * μ₁ + (1 - u) * μ₂| := abs_sub _ _
        _ ≤ |x| + (|u| * |μ₁| + |1 - u| * |μ₂|) := by
            gcongr
            simpa [abs_mul] using abs_add_le (u * μ₁) ((1 - u) * μ₂)
        _ ≤ |x| + (1 * |μ₁| + 1 * |μ₂|) := by gcongr
        _ = |x| + |μ₁| + |μ₂| := by ring
    have hsq : (x - (u * μ₁ + (1 - u) * μ₂)) ^ 2 ≤ (|x| + |μ₁| + |μ₂|) ^ 2 := by
      rw [← sq_abs (x - (u * μ₁ + (1 - u) * μ₂))]
      gcongr
    have hexp : Real.exp (-((|x| + |μ₁| + |μ₂|) ^ 2 / (2 * v₀))) ≤
        Real.exp (-(x - (u * μ₁ + (1 - u) * μ₂)) ^ 2 / (2 * (condVar σ₁ σ₂ u : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, neg_le_neg_iff]
      exact div_le_div₀ (by positivity) hsq (by positivity)
        (mul_le_mul_of_nonneg_left (condVar_ge σ₁ σ₂ u) two_pos.le)
    have hcv_pos : 0 < (condVar σ₁ σ₂ u : ℝ) := lt_of_lt_of_le hv₀ (condVar_ge σ₁ σ₂ u)
    have hinv : (Real.sqrt (2 * π * (σ₁ ^ 2 + σ₂ ^ 2)))⁻¹ ≤
        (Real.sqrt (2 * π * (condVar σ₁ σ₂ u : ℝ)))⁻¹ := by
      refine inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt ?_)
      exact mul_le_mul_of_nonneg_left (condVar_le_add hu) (by positivity)
    rw [gaussianPDFReal]
    exact mul_le_mul hinv hexp (Real.exp_nonneg _) (by positivity)
  have hint := integral_mono_ae (integrable_const c)
    (integrable_gaussianPDFReal_cond_betaMeasure ha hb hσ₁ hσ₂ x) hae
  have hle : c ≤ g2m2Density μ₁ μ₂ σ₁ σ₂ a b x := by
    simpa [integral_const, probReal_univ, g2m2Density_def] using hint
  exact lt_of_lt_of_le hc_pos hle

/-- For `a, b, σ₁, σ₂ > 0`, the marginal density `g2m2Density` is continuous on `ℝ`. -/
theorem continuous_g2m2Density {μ₁ μ₂ σ₁ σ₂ a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    Continuous (g2m2Density μ₁ μ₂ σ₁ σ₂ a b) := by
  let _ := isProbabilityMeasureBeta ha hb
  let v₀ : ℝ := σ₁ ^ 2 * σ₂ ^ 2 / (σ₁ ^ 2 + σ₂ ^ 2)
  have hv₀ : 0 < v₀ := by positivity
  refine continuous_of_dominated (bound := fun _ ↦ (Real.sqrt (2 * π * v₀))⁻¹) ?_ ?_
    (integrable_const _) ?_
  · intro x
    exact (measurable_gaussianPDFReal_cond μ₁ μ₂ σ₁ σ₂ x).aestronglyMeasurable
  · intro x
    filter_upwards with u
    rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal]
    have hle : Real.exp (-(x - (u * μ₁ + (1 - u) * μ₂)) ^ 2 /
        (2 * (condVar σ₁ σ₂ u : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hinv : (Real.sqrt (2 * π * (condVar σ₁ σ₂ u : ℝ)))⁻¹ ≤ (Real.sqrt (2 * π * v₀))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (condVar_ge σ₁ σ₂ u) (by positivity)))
    calc
      (Real.sqrt (2 * π * (condVar σ₁ σ₂ u : ℝ)))⁻¹ *
          Real.exp (-(x - (u * μ₁ + (1 - u) * μ₂)) ^ 2 / (2 * (condVar σ₁ σ₂ u : ℝ)))
        ≤ (Real.sqrt (2 * π * (condVar σ₁ σ₂ u : ℝ)))⁻¹ * 1 := by gcongr
      _ ≤ (Real.sqrt (2 * π * v₀))⁻¹ := by simpa using hinv
  · filter_upwards with u
    unfold gaussianPDFReal
    fun_prop

/-- For `a, b, σ₁, σ₂ > 0`, `g2m2Measure` is Lebesgue measure weighted by `g2m2Density`. -/
theorem g2m2Measure_eq_withDensity {μ₁ μ₂ σ₁ σ₂ a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    g2m2Measure μ₁ μ₂ σ₁ σ₂ a b =
      volume.withDensity (fun x ↦ ENNReal.ofReal (g2m2Density μ₁ μ₂ σ₁ σ₂ a b x)) := by
  let _ := isProbabilityMeasureBeta ha hb
  rw [g2m2Measure_def]
  have hker :
      (fun u ↦ gaussianReal (u * μ₁ + (1 - u) * μ₂) (condVar σ₁ σ₂ u)) =
      fun u ↦ volume.withDensity
        (fun x ↦ gaussianPDF (u * μ₁ + (1 - u) * μ₂) (condVar σ₁ σ₂ u) x) := by
    funext u
    exact gaussianReal_of_var_ne_zero _ (condVar_ne_zero hσ₁.ne' hσ₂.ne' u)
  rw [hker, Measure.bind_withDensity (betaMeasure a b) volume
    (measurable_uncurry_gaussianPDF_cond μ₁ μ₂ σ₁ σ₂)]
  congr 1
  funext x
  rw [g2m2Density_def, ofReal_integral_eq_lintegral_ofReal
    (integrable_gaussianPDFReal_cond_betaMeasure ha hb hσ₁ hσ₂ x)
    (ae_of_all _ fun _ ↦ gaussianPDFReal_nonneg _ _ _)]
  rfl

/-- Any random variable with law `g2m2Measure` (`a, b, σ₁, σ₂ > 0`) admits a Lebesgue PDF. -/
theorem hasPDF_g2m2Measure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {μ₁ μ₂ σ₁ σ₂ a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hX : HasLaw X (g2m2Measure μ₁ μ₂ σ₁ σ₂ a b) P) :
    HasPDF X P volume := by
  refine TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (f := fun x ↦ ENNReal.ofReal (g2m2Density μ₁ μ₂ σ₁ σ₂ a b x))
    (continuous_g2m2Density ha hb hσ₁ hσ₂).measurable.ennreal_ofReal.aemeasurable ?_
  rwa [← g2m2Measure_eq_withDensity ha hb hσ₁ hσ₂]

/-- For `a, b, σ₁, σ₂ > 0`, `g2m2Density` is Lebesgue integrable. -/
theorem integrable_g2m2Density {μ₁ μ₂ σ₁ σ₂ a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    Integrable (g2m2Density μ₁ μ₂ σ₁ σ₂ a b) := by
  let _ := isProbabilityMeasure_g2m2Measure (μ₁ := μ₁) (μ₂ := μ₂) (σ₁ := σ₁) (σ₂ := σ₂) ha hb
  exact TauCeti.Probability.integrable_of_eq_withDensity
    (g2m2Measure_eq_withDensity ha hb hσ₁ hσ₂)
    (continuous_g2m2Density ha hb hσ₁ hσ₂).aemeasurable
    (ae_of_all _ (g2m2Density_nonneg μ₁ μ₂ σ₁ σ₂ a b))

/-- For `a, b, σ₁, σ₂ > 0`, `g2m2Density` integrates to `1` over `ℝ`. -/
theorem integral_g2m2Density {μ₁ μ₂ σ₁ σ₂ a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    ∫ x, g2m2Density μ₁ μ₂ σ₁ σ₂ a b x = 1 := by
  let _ := isProbabilityMeasure_g2m2Measure (μ₁ := μ₁) (μ₂ := μ₂) (σ₁ := σ₁) (σ₂ := σ₂) ha hb
  have huniv :
      (volume.withDensity (fun x ↦ ENNReal.ofReal (g2m2Density μ₁ μ₂ σ₁ σ₂ a b x))) univ = 1 := by
    rw [← g2m2Measure_eq_withDensity ha hb hσ₁ hσ₂, measure_univ]
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_g2m2Density ha hb hσ₁ hσ₂)
      (ae_of_all _ (g2m2Density_nonneg μ₁ μ₂ σ₁ σ₂ a b))] at huniv
  simpa [ENNReal.ofReal_eq_one] using huniv

/-! ### Hard-membership limit (`c → 0⁺`) -/

/-- A two-point convex combination of Gaussian laws with weight `p ∈ (0, 1)` is a probability
measure. -/
theorem isProbabilityMeasure_twoPointGaussianMixture {p : ℝ} (hp : p ∈ Ioo 0 1)
    (μ₁ μ₂ σ₁ σ₂ : ℝ) :
    IsProbabilityMeasure
      (ENNReal.ofReal p • gaussianReal μ₁ (NNReal.mk (σ₁ ^ 2) (sq_nonneg σ₁)) +
        ENNReal.ofReal (1 - p) • gaussianReal μ₂ (NNReal.mk (σ₂ ^ 2) (sq_nonneg σ₂))) := by
  constructor
  have hp0 : 0 ≤ p := (mem_Ioo.mp hp).1.le
  have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr (mem_Ioo.mp hp).2.le
  have h1 : (gaussianReal μ₁ (NNReal.mk (σ₁ ^ 2) (sq_nonneg σ₁))) univ = 1 := measure_univ
  have h2 : (gaussianReal μ₂ (NNReal.mk (σ₂ ^ 2) (sq_nonneg σ₂))) univ = 1 := measure_univ
  simp only [add_apply, smul_apply, smul_eq_mul, h1, h2, mul_one]
  rw [← ENNReal.ofReal_add hp0 hp1]
  norm_num

/-- Beta laws with decreasing total concentration `c → 0⁺` and fixed interior mean `p ∈ (0, 1)`
converge weakly to `Ber(1, 0, p)`. -/
private theorem tendsto_betaMeasure_concentration_nhdsGT_zero {p : ℝ} (hp : p ∈ Ioo 0 1) :
    Tendsto (fun c : ℝ ↦
      if hc : 0 < c then
        let _ := isProbabilityMeasureBeta (mul_pos hc (mem_Ioo.mp hp).1)
          (mul_pos hc (sub_pos.mpr (mem_Ioo.mp hp).2))
        (betaMeasure (c * p) (c * (1 - p))).toProbabilityMeasure
      else (Measure.dirac (0 : ℝ)).toProbabilityMeasure) (𝓝[>] 0)
      (𝓝 (bernoulliMeasure (1 : ℝ) 0
        ⟨p, (mem_Ioo.mp hp).1.le, (mem_Ioo.mp hp).2.le⟩).toProbabilityMeasure) := by
  have hp0 : 0 < p := (mem_Ioo.mp hp).1
  have hp1 : p < 1 := (mem_Ioo.mp hp).2
  rw [MeasureTheory.tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro f ⟨C, hbound⟩ ⟨K, hK⟩
  have hber_eq :
      ∫ u, f u ∂(bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0.le, hp1.le⟩) = p * f 1 + (1 - p) * f 0 := by
    simp [integral_bernoulliMeasure, smul_eq_mul]
  let h : ℝ → ℝ := fun u ↦ u * f 1 + (1 - u) * f 0
  have hbound_c :
      (fun c : ℝ ↦
        dist (∫ u, f u ∂((if hc : 0 < c then
            let _ := isProbabilityMeasureBeta (mul_pos hc hp0) (mul_pos hc (sub_pos.mpr hp1))
            (betaMeasure (c * p) (c * (1 - p))).toProbabilityMeasure
          else (Measure.dirac (0 : ℝ)).toProbabilityMeasure) : ProbabilityMeasure ℝ))
          (∫ u, f u ∂(bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0.le, hp1.le⟩).toProbabilityMeasure))
        ≤ᶠ[𝓝[>] 0] fun c ↦ 2 * (K : ℝ) * (p * (1 - p) * c / (c + 1)) := by
    filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
    let μ := betaMeasure (c * p) (c * (1 - p))
    let _ := isProbabilityMeasureBeta (mul_pos hc hp0) (mul_pos hc (sub_pos.mpr hp1))
    split_ifs
    simp only [Measure.coe_toProbabilityMeasure]
    have hf_mem : Integrable f μ := by
      have hconst : Integrable (fun _ : ℝ ↦ |f 0| + C) μ := integrable_const _
      refine hconst.mono' hK.continuous.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_eq_abs]
      calc
        |f u| ≤ |f 0| + |f u - f 0| := by
            simpa [sub_add_cancel] using abs_add_le (f 0) (f u - f 0)
        _ = |f 0| + dist (f u) (f 0) := by rw [Real.dist_eq]
        _ ≤ |f 0| + C := by gcongr; exact hbound u 0
    have hU1 : Integrable (fun u : ℝ ↦ u) μ :=
      (TauCeti.Probability.integrable_pow_betaMeasure (mul_pos hc hp0)
        (mul_pos hc (sub_pos.mpr hp1)) 1).congr (by simp)
    have hU2 : Integrable (fun u : ℝ ↦ u ^ 2) μ :=
      TauCeti.Probability.integrable_pow_betaMeasure (mul_pos hc hp0)
        (mul_pos hc (sub_pos.mpr hp1)) 2
    have h1U : Integrable (fun u : ℝ ↦ 1 - u) μ := (integrable_const 1).sub hU1
    have hh_int : Integrable h μ :=
      (hU1.mul_const (f 1)).add (h1U.mul_const (f 0))
    have hEU : ∫ u, u ∂μ = p := by
      rw [TauCeti.Probability.integral_id_betaMeasure (mul_pos hc hp0)
        (mul_pos hc (sub_pos.mpr hp1))]
      have hc0 : c ≠ 0 := hc.ne'
      field_simp
      ring
    have hh_eq : ∫ u, h u ∂μ = p * f 1 + (1 - p) * f 0 := by
      simp only [h]
      rw [integral_add (hU1.mul_const (f 1)) (h1U.mul_const (f 0)),
        integral_mul_const, integral_mul_const]
      have h1U_eq : ∫ u, (1 - u) ∂μ = 1 - p := by
        rw [integral_sub (integrable_const 1) hU1, integral_const, probReal_univ, one_smul, hEU]
      rw [hEU, h1U_eq]
    have hE_prod : ∫ u, u * (1 - u) ∂μ = p * (1 - p) * c / (c + 1) := by
      have hvar : Var[id; μ] = p * (1 - p) / (c + 1) := by
        rw [TauCeti.Probability.variance_id_betaMeasure (mul_pos hc hp0)
          (mul_pos hc (sub_pos.mpr hp1))]
        have hc0 : c ≠ 0 := hc.ne'
        have hc1 : c + 1 ≠ 0 := by positivity
        field_simp
        ring
      have hmemU : MemLp id 2 μ :=
        memLp_of_bounded (TauCeti.Probability.ae_mem_Icc_betaMeasure _ _)
          measurable_id.aestronglyMeasurable 2
      have hv := variance_eq_sub hmemU
      simp only [id_eq, Pi.pow_apply] at hv
      rw [hvar, hEU] at hv
      have hsub : (fun u : ℝ ↦ u * (1 - u)) = fun u ↦ u - u ^ 2 := by ext u; ring
      rw [hsub, integral_sub hU1 hU2, hEU]
      have hEU2 : ∫ u, u ^ 2 ∂μ = p ^ 2 + p * (1 - p) / (c + 1) := by linarith
      rw [hEU2]
      have hc1 : c + 1 ≠ 0 := by positivity
      field_simp
      ring
    have hprod_int : Integrable (fun u : ℝ ↦ 2 * (K : ℝ) * (u * (1 - u))) μ :=
      ((hU1.sub hU2).congr (ae_of_all _ fun u ↦ by dsimp; ring)).const_mul _
    have hae_le : ∀ᵐ u ∂μ, ‖f u - h u‖ ≤ 2 * (K : ℝ) * (u * (1 - u)) := by
      filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure (c * p) (c * (1 - p))] with u hu
      rw [Real.norm_eq_abs]
      have h1 : |f u - f 1| ≤ (K : ℝ) * (1 - u) := by
        have hlip := hK.dist_le_mul u 1
        rw [Real.dist_eq, Real.dist_eq, abs_sub_comm u 1,
          abs_of_nonneg (sub_nonneg.mpr hu.2)] at hlip
        exact hlip
      have h0 : |f u - f 0| ≤ (K : ℝ) * u := by
        have hlip := hK.dist_le_mul u 0
        rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hu.1] at hlip
        exact hlip
      calc
        |f u - h u| = |u * (f u - f 1) + (1 - u) * (f u - f 0)| := by
            congr 1; simp only [h]; ring
        _ ≤ |u * (f u - f 1)| + |(1 - u) * (f u - f 0)| := abs_add_le _ _
        _ = u * |f u - f 1| + (1 - u) * |f u - f 0| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hu.1, abs_of_nonneg (sub_nonneg.mpr hu.2)]
        _ ≤ u * ((K : ℝ) * (1 - u)) + (1 - u) * ((K : ℝ) * u) := by
            gcongr
            · exact hu.1
            · exact sub_nonneg.mpr hu.2
        _ = 2 * (K : ℝ) * (u * (1 - u)) := by ring
    calc
      dist (∫ u, f u ∂μ) (∫ u, f u ∂(bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0.le, hp1.le⟩))
        = ‖∫ u, (f u - h u) ∂μ‖ := by
            rw [hber_eq, ← hh_eq, Real.dist_eq, ← integral_sub hf_mem hh_int, Real.norm_eq_abs]
      _ ≤ ∫ u, 2 * (K : ℝ) * (u * (1 - u)) ∂μ :=
            norm_integral_le_of_norm_le hprod_int hae_le
      _ = 2 * (K : ℝ) * (p * (1 - p) * c / (c + 1)) := by
            rw [integral_const_mul, hE_prod]
  have hlim0 : Tendsto (fun c : ℝ ↦ 2 * (K : ℝ) * (p * (1 - p) * c / (c + 1))) (𝓝[>] 0) (𝓝 0) := by
    have hbase : Tendsto (fun c : ℝ ↦ 2 * (K : ℝ) * (p * (1 - p) * c / (c + 1))) (𝓝 (0 : ℝ))
        (𝓝 (2 * (K : ℝ) * (p * (1 - p) * 0 / (0 + 1)))) := by
      refine ContinuousAt.tendsto ?_
      fun_prop (disch := norm_num)
    simpa using hbase.mono_left nhdsWithin_le_nhds
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) hbound_c hlim0)

/-- As concentration `c → 0⁺` (`𝓝[>] 0`), `g2m2Measure μ₁ μ₂ σ₁ σ₂ (c * p) (c * (1 - p))`
converges weakly to `p N(μ₁, σ₁²) + (1 - p) N(μ₂, σ₂²)`. -/
theorem tendsto_g2m2Measure_concentration_nhdsGT_zero {p : ℝ} (hp : p ∈ Ioo 0 1)
    (μ₁ μ₂ σ₁ σ₂ : ℝ) :
    Tendsto (fun c : ℝ ↦
      if hc : 0 < c then
        let _ := isProbabilityMeasure_g2m2Measure (μ₁ := μ₁) (μ₂ := μ₂) (σ₁ := σ₁) (σ₂ := σ₂)
          (mul_pos hc (mem_Ioo.mp hp).1) (mul_pos hc (sub_pos.mpr (mem_Ioo.mp hp).2))
        (g2m2Measure μ₁ μ₂ σ₁ σ₂ (c * p) (c * (1 - p))).toProbabilityMeasure
      else (Measure.dirac (0 : ℝ)).toProbabilityMeasure) (𝓝[>] 0)
      (𝓝 (let _ := isProbabilityMeasure_twoPointGaussianMixture hp μ₁ μ₂ σ₁ σ₂
        (ENNReal.ofReal p • gaussianReal μ₁ (NNReal.mk (σ₁ ^ 2) (sq_nonneg σ₁)) +
          ENNReal.ofReal (1 - p) •
            gaussianReal μ₂ (NNReal.mk (σ₂ ^ 2) (sq_nonneg σ₂))).toProbabilityMeasure)) := by
  have hp0 : 0 < p := (mem_Ioo.mp hp).1
  have hp1 : p < 1 := (mem_Ioo.mp hp).2
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  let gFun : ℝ → ℝ := fun u ↦ ∫ x, f x ∂(g2m2Kernel μ₁ μ₂ σ₁ σ₂ u)
  have hg_cont : Continuous gFun := by
    have hlaw : Continuous fun u : ℝ ↦ (g2m2Kernel μ₁ μ₂ σ₁ σ₂ u).toProbabilityMeasure := by
      unfold g2m2Kernel
      fun_prop
    exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp hlaw
  have hg_bound : ∀ u v : ℝ, dist (gFun u) (gFun v) ≤ 2 * ‖f‖ := fun u v ↦ by
    have hnorm (w : ℝ) : ‖gFun w‖ ≤ ‖f‖ := by
      calc
        ‖∫ x, f x ∂(g2m2Kernel μ₁ μ₂ σ₁ σ₂ w)‖
          ≤ ∫ x, ‖f x‖ ∂(g2m2Kernel μ₁ μ₂ σ₁ σ₂ w) := norm_integral_le_integral_norm _
        _ ≤ ∫ _x, ‖f‖ ∂(g2m2Kernel μ₁ μ₂ σ₁ σ₂ w) :=
            integral_mono (f.integrable _).norm (integrable_const _) (fun x ↦ f.norm_coe_le_norm x)
        _ = ‖f‖ := by simp
    calc
      dist (gFun u) (gFun v) ≤ ‖gFun u‖ + ‖gFun v‖ := dist_le_norm_add_norm _ _
      _ ≤ ‖f‖ + ‖f‖ := add_le_add (hnorm u) (hnorm v)
      _ = 2 * ‖f‖ := by ring
  let g : BoundedContinuousFunction ℝ ℝ := ⟨⟨gFun, hg_cont⟩, ⟨2 * ‖f‖, hg_bound⟩⟩
  have hbeta := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
    (tendsto_betaMeasure_concentration_nhdsGT_zero hp)) g
  have hlim_eq :
      ∫ u, g u ∂(bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0.le, hp1.le⟩) =
        ∫ x, f x ∂(ENNReal.ofReal p • gaussianReal μ₁ (NNReal.mk (σ₁ ^ 2) (sq_nonneg σ₁)) +
          ENNReal.ofReal (1 - p) • gaussianReal μ₂ (NNReal.mk (σ₂ ^ 2) (sq_nonneg σ₂))) := by
    rw [integral_bernoulliMeasure]
    have hint1 : Integrable (fun x ↦ f x)
        (ENNReal.ofReal p • gaussianReal μ₁ (NNReal.mk (σ₁ ^ 2) (sq_nonneg σ₁))) :=
      (f.integrable _).smul_measure ENNReal.ofReal_ne_top
    have hint2 : Integrable (fun x ↦ f x)
        (ENNReal.ofReal (1 - p) • gaussianReal μ₂ (NNReal.mk (σ₂ ^ 2) (sq_nonneg σ₂))) :=
      (f.integrable _).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1.le)]
    simp [g, gFun, g2m2Kernel, smul_eq_mul]
  simp only [Measure.coe_toProbabilityMeasure] at hbeta ⊢
  rw [hlim_eq] at hbeta
  refine hbeta.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
  let _ := isProbabilityMeasureBeta (mul_pos hc hp0) (mul_pos hc (sub_pos.mpr hp1))
  let _ := isProbabilityMeasure_g2m2Measure
    (μ₁ := μ₁) (μ₂ := μ₂) (σ₁ := σ₁) (σ₂ := σ₂)
    (mul_pos hc hp0) (mul_pos hc (sub_pos.mpr hp1))
  split_ifs
  simp only [Measure.coe_toProbabilityMeasure]
  change ∫ u, gFun u ∂betaMeasure (c * p) (c * (1 - p)) =
    ∫ x, f x ∂g2m2Measure μ₁ μ₂ σ₁ σ₂ (c * p) (c * (1 - p))
  have hint_f : Integrable (fun x ↦ f x) ((betaMeasure (c * p) (c * (1 - p))).bind
      (g2m2Kernel μ₁ μ₂ σ₁ σ₂)) := by
    rw [← g2m2Measure_eq_bind_kernel]
    exact f.integrable _
  rw [g2m2Measure_eq_bind_kernel]
  exact (Measure.integral_bind (measurable_g2m2Kernel μ₁ μ₂ σ₁ σ₂).aemeasurable hint_f).symm

/-- As total concentration `c → 0⁺` along `Ioi 0`, `g2m2Measure μ₁ μ₂ σ₁ σ₂ (c * p) (c * (1 - p))`
converges weakly to `p N(μ₁, σ₁²) + (1 - p) N(μ₂, σ₂²)`. -/
theorem tendsto_g2m2Measure_concentration_atBot {p : ℝ} (hp : p ∈ Ioo 0 1)
    (μ₁ μ₂ σ₁ σ₂ : ℝ) :
    Tendsto (fun c : Ioi (0 : ℝ) ↦
      let _ := isProbabilityMeasure_g2m2Measure (μ₁ := μ₁) (μ₂ := μ₂) (σ₁ := σ₁) (σ₂ := σ₂)
        (mul_pos c.2 (mem_Ioo.mp hp).1) (mul_pos c.2 (sub_pos.mpr (mem_Ioo.mp hp).2))
      (g2m2Measure μ₁ μ₂ σ₁ σ₂ ((c : ℝ) * p) ((c : ℝ) * (1 - p))).toProbabilityMeasure) atBot
      (𝓝 (let _ := isProbabilityMeasure_twoPointGaussianMixture hp μ₁ μ₂ σ₁ σ₂
        (ENNReal.ofReal p • gaussianReal μ₁ (NNReal.mk (σ₁ ^ 2) (sq_nonneg σ₁)) +
          ENNReal.ofReal (1 - p) •
            gaussianReal μ₂ (NNReal.mk (σ₂ ^ 2) (sq_nonneg σ₂))).toProbabilityMeasure)) := by
  have ht := (tendsto_comp_coe_Ioi_atBot (a := (0 : ℝ))).mpr
    (tendsto_g2m2Measure_concentration_nhdsGT_zero hp μ₁ μ₂ σ₁ σ₂)
  refine ht.congr fun c ↦ ?_
  dsimp only [Function.comp_def]
  split_ifs with h
  · rfl
  · exact absurd c.2 h

/-! ### Symmetric model (`eq:symmetric`) -/

/-- The symmetric two-type graded Gaussian mixture law `symG2M2Measure s r t`:
`U ~ Beta(r, r)`, `W = 2U - 1`, `X | W = w ~ N(s w, t² (1 + w²) / 2)`, i.e.
`g2m2Measure s (-s) t t r r`. -/
def symG2M2Measure (s r t : ℝ) : Measure ℝ :=
  g2m2Measure s (-s) t t r r

/-- Unfolding lemma for `symG2M2Measure`. -/
theorem symG2M2Measure_def (s r t : ℝ) :
    symG2M2Measure s r t = g2m2Measure s (-s) t t r r := (rfl)

/-- The marginal Lebesgue density `f_θ(x)` of the symmetric model. -/
def symG2M2Density (s r t x : ℝ) : ℝ :=
  g2m2Density s (-s) t t r r x

/-- Unfolding lemma for `symG2M2Density`. -/
theorem symG2M2Density_def (s r t x : ℝ) :
    symG2M2Density s r t x = g2m2Density s (-s) t t r r x := (rfl)

/-- For `r > 0`, `symG2M2Measure s r t` is a probability measure. -/
theorem isProbabilityMeasure_symG2M2Measure {s r t : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (symG2M2Measure s r t) :=
  isProbabilityMeasure_g2m2Measure hr hr

/-- The symmetric density `symG2M2Density` is everywhere nonnegative. -/
theorem symG2M2Density_nonneg (s r t x : ℝ) : 0 ≤ symG2M2Density s r t x :=
  g2m2Density_nonneg s (-s) t t r r x

/-- For `r, t > 0`, `symG2M2Density s r t` is strictly positive everywhere. -/
theorem symG2M2Density_pos {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) (x : ℝ) :
    0 < symG2M2Density s r t x :=
  g2m2Density_pos hr hr ht ht x

/-- For `r, t > 0`, `symG2M2Density s r t` is continuous on `ℝ`. -/
theorem continuous_symG2M2Density {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    Continuous (symG2M2Density s r t) :=
  continuous_g2m2Density hr hr ht ht

/-- For `r, t > 0`, `symG2M2Measure s r t` is Lebesgue measure weighted by
`symG2M2Density s r t`. -/
theorem symG2M2Measure_eq_withDensity {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    symG2M2Measure s r t =
      volume.withDensity (fun x ↦ ENNReal.ofReal (symG2M2Density s r t x)) :=
  g2m2Measure_eq_withDensity hr hr ht ht

/-- Any random variable with law `symG2M2Measure s r t` (`r, t > 0`) admits a Lebesgue PDF. -/
theorem hasPDF_symG2M2Measure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) (hX : HasLaw X (symG2M2Measure s r t) P) :
    HasPDF X P volume :=
  hasPDF_g2m2Measure hr hr ht ht hX

/-- For `r, t > 0`, `symG2M2Density s r t` integrates to `1` over `ℝ`. -/
theorem integral_symG2M2Density {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ∫ x, symG2M2Density s r t x = 1 :=
  integral_g2m2Density hr hr ht ht

/-- **Symmetric latent representation (`eq:symmetric`):** If `U ~ Beta(r, r)` and `Z ~ N(0, 1)`
are independent with `r > 0`, and `W = 2U - 1`, then `s W + t √((1 + W²) / 2) Z` has law
`symG2M2Measure s r t`. -/
theorem hasLaw_symG2M2Measure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U Z : Ω → ℝ} {s r t : ℝ} (hr : 0 < r) (hUZ : IndepFun U Z P)
    (hU : HasLaw U (betaMeasure r r) P) (hZ : HasLaw Z (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ s * (2 * U ω - 1) + t * √((1 + (2 * U ω - 1) ^ 2) / 2) * Z ω)
      (symG2M2Measure s r t) P := by
  let _ := isProbabilityMeasureBeta hr hr
  let _ := hU.isProbabilityMeasure
  have hprod := hUZ.hasLaw_prod hU hZ
  let Φ : ℝ × ℝ → ℝ := fun p ↦ s * (2 * p.1 - 1) + t * √((1 + (2 * p.1 - 1) ^ 2) / 2) * p.2
  have hΦ_meas : Measurable Φ := by fun_prop
  have hΦ : HasLaw (fun ω ↦ s * (2 * U ω - 1) + t * √((1 + (2 * U ω - 1) ^ 2) / 2) * Z ω)
      (((betaMeasure r r).prod (gaussianReal 0 1)).map Φ) P :=
    HasLaw.comp ⟨hΦ_meas.aemeasurable, rfl⟩ hprod
  have hmap : ((betaMeasure r r).prod (gaussianReal 0 1)).map Φ = symG2M2Measure s r t := by
    rw [Measure.prod_eq_of_sfinite (betaMeasure r r) (gaussianReal 0 1),
      Measure.map_bind Measurable.map_prodMk_left.aemeasurable hΦ_meas.aemeasurable,
      symG2M2Measure_def, g2m2Measure_def]
    congr 1
    funext u
    rw [Measure.map_map hΦ_meas (by fun_prop)]
    change (gaussianReal 0 1).map
        (fun z ↦ s * (2 * u - 1) + (t * √((1 + (2 * u - 1) ^ 2) / 2)) * z) =
      gaussianReal (u * s + (1 - u) * (-s)) (condVar t t u)
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    congr 1
    · ring
    · refine NNReal.eq ?_
      have hnonneg : 0 ≤ (1 + (2 * u - 1) ^ 2) / 2 := by positivity
      simp only [NNReal.coe_mk, mul_one, mul_pow, Real.sq_sqrt hnonneg, coe_condVar_sym]
      ring
  rwa [hmap] at hΦ

/-- Negating the mean separation `s ↦ -s` preserves `symG2M2Measure`. -/
theorem symG2M2Measure_neg_s (s r t : ℝ) :
    symG2M2Measure (-s) r t = symG2M2Measure s r t := by
  rw [symG2M2Measure_def, symG2M2Measure_def, neg_neg, g2m2Measure_swap]

/-- Negating the mean separation `s ↦ -s` preserves `symG2M2Density`. -/
theorem symG2M2Density_neg_s (s r t x : ℝ) :
    symG2M2Density (-s) r t x = symG2M2Density s r t x := by
  rw [symG2M2Density_def, symG2M2Density_def, neg_neg, g2m2Density_swap]

/-- `symG2M2Measure s r t` is invariant under negation `x ↦ -x` for all parameters. -/
instance isNegInvariant_symG2M2Measure (s r t : ℝ) :
    (symG2M2Measure s r t).IsNegInvariant where
  neg_eq_self := by
    change (symG2M2Measure s r t).map (fun x : ℝ ↦ -x) = symG2M2Measure s r t
    rw [symG2M2Measure_def, g2m2Measure_eq_bind_kernel,
      Measure.map_bind (measurable_g2m2Kernel s (-s) t t).aemeasurable
        measurable_neg.aemeasurable]
    have hker :
        (fun u ↦ (g2m2Kernel s (-s) t t u).map (fun x : ℝ ↦ -x)) =
        fun u ↦ g2m2Kernel (-s) s t t u := by
      funext u
      simp only [g2m2Kernel, gaussianReal_map_neg]
      congr 1
      ring
    rw [hker]
    simpa [symG2M2Measure_def, g2m2Measure_eq_bind_kernel] using symG2M2Measure_neg_s s r t

/-- The symmetric marginal density `symG2M2Density s r t` is an even function of `x`. -/
theorem symG2M2Density_neg_x (s r t x : ℝ) :
    symG2M2Density s r t (-x) = symG2M2Density s r t x := by
  rw [← symG2M2Density_neg_s s r t x, symG2M2Density_def, symG2M2Density_def,
    g2m2Density_def, g2m2Density_def]
  congr 1
  funext u
  rw [TauCeti.Probability.gaussianPDFReal_neg]
  congr 1
  ring

/-- **Scale equivariance (measure form):** For `t > 0`, `symG2M2Measure s r t` is the pushforward
of `symG2M2Measure (s / t) r 1` under `y ↦ t * y`. -/
theorem symG2M2Measure_scale {s r t : ℝ} (ht : 0 < t) :
    symG2M2Measure s r t = (symG2M2Measure (s / t) r 1).map (fun y ↦ t * y) := by
  symm
  rw [symG2M2Measure_def, symG2M2Measure_def, g2m2Measure_eq_bind_kernel,
    g2m2Measure_eq_bind_kernel,
    Measure.map_bind (measurable_g2m2Kernel (s / t) (-(s / t)) 1 1).aemeasurable (by fun_prop)]
  congr 1
  funext u
  simp only [g2m2Kernel, gaussianReal_map_const_mul]
  congr 1
  · field_simp
  · refine NNReal.eq ?_
    simp only [coe_condVar, NNReal.coe_mul, NNReal.coe_mk, one_pow, mul_one]
    ring

/-- **Scale equivariance (density form):** For `t > 0`,
`symG2M2Density s r t x = t⁻¹ * symG2M2Density (s / t) r 1 (x / t)`. -/
theorem symG2M2Density_scale {s r t : ℝ} (ht : 0 < t) (x : ℝ) :
    symG2M2Density s r t x = t⁻¹ * symG2M2Density (s / t) r 1 (x / t) := by
  rw [symG2M2Density_def, symG2M2Density_def, g2m2Density_def, g2m2Density_def,
    ← integral_const_mul]
  congr 1
  funext u
  have hpdf := gaussianPDFReal_inv_mul (μ := u * (s / t) + (1 - u) * (-(s / t)))
    (v := condVar 1 1 u) ht.ne' x
  rw [abs_of_pos ht] at hpdf
  have hmean : t * (u * (s / t) + (1 - u) * -(s / t)) = u * s + (1 - u) * -s := by
    field_simp
  have hvar : NNReal.mk (t ^ 2) (sq_nonneg t) * condVar 1 1 u = condVar t t u := by
    refine NNReal.eq ?_
    simp only [coe_condVar, NNReal.coe_mul, NNReal.coe_mk, one_pow, mul_one]
    ring
  rw [← div_eq_inv_mul] at hpdf
  rw [hpdf, hmean, hvar, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]

/-! ### Moment generating function, exponential integrability, and moments -/

/-- Every real exponential moment of `g2m2Measure` is finite when `a, b > 0`. -/
@[simp]
theorem integrableExpSet_g2m2Measure {μ₁ μ₂ σ₁ σ₂ a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    integrableExpSet id (g2m2Measure μ₁ μ₂ σ₁ σ₂ a b) = Set.univ := by
  ext z
  simp only [mem_univ, iff_true]
  let _ := isProbabilityMeasureBeta ha hb
  rw [g2m2Measure_eq_bind_kernel, Measure.mem_integrableExpSet_bind_iff _
    (measurable_g2m2Kernel μ₁ μ₂ σ₁ σ₂).aemeasurable measurable_id]
  let M : ℝ := |z| * (|μ₁| + |μ₂|) + z ^ 2 * (σ₁ ^ 2 + σ₂ ^ 2) / 2
  have hle :
      (fun u ↦ ∫⁻ x, ENNReal.ofReal (Real.exp (z * x)) ∂g2m2Kernel μ₁ μ₂ σ₁ σ₂ u) ≤ᵐ[
        betaMeasure a b] fun _ ↦ ENNReal.ofReal (Real.exp M) := by
    filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure a b] with u hu
    unfold g2m2Kernel
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal z)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    have hmgf :
        ∫ x, Real.exp (z * x) ∂gaussianReal (u * μ₁ + (1 - u) * μ₂) (condVar σ₁ σ₂ u) =
          Real.exp ((u * μ₁ + (1 - u) * μ₂) * z + (condVar σ₁ σ₂ u : ℝ) * z ^ 2 / 2) := by
      have hm := congrFun (mgf_id_gaussianReal (μ := u * μ₁ + (1 - u) * μ₂)
        (v := condVar σ₁ σ₂ u)) z
      simpa [mgf] using hm
    rw [hmgf]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hu1 : |u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
    have hu2 : |1 - u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hmean : (u * μ₁ + (1 - u) * μ₂) * z ≤ |z| * (|μ₁| + |μ₂|) := by
      calc
        (u * μ₁ + (1 - u) * μ₂) * z
          ≤ |(u * μ₁ + (1 - u) * μ₂) * z| := le_abs_self _
        _ = |z| * |u * μ₁ + (1 - u) * μ₂| := by rw [abs_mul, mul_comm]
        _ ≤ |z| * (|u| * |μ₁| + |1 - u| * |μ₂|) := by
            gcongr
            simpa [abs_mul] using abs_add_le (u * μ₁) ((1 - u) * μ₂)
        _ ≤ |z| * (1 * |μ₁| + 1 * |μ₂|) := by gcongr
        _ = |z| * (|μ₁| + |μ₂|) := by ring
    have hvar : (condVar σ₁ σ₂ u : ℝ) * z ^ 2 / 2 ≤ z ^ 2 * (σ₁ ^ 2 + σ₂ ^ 2) / 2 := by
      rw [mul_comm (condVar σ₁ σ₂ u : ℝ) (z ^ 2)]
      gcongr
      exact condVar_le_add hu
    dsimp only [M]
    linarith
  calc
    ∫⁻ u, ∫⁻ x, ENNReal.ofReal (Real.exp (z * x)) ∂g2m2Kernel μ₁ μ₂ σ₁ σ₂ u ∂betaMeasure a b
      ≤ ∫⁻ _, ENNReal.ofReal (Real.exp M) ∂betaMeasure a b := lintegral_mono_ae hle
    _ = ENNReal.ofReal (Real.exp M) := by simp
    _ < ∞ := ENNReal.ofReal_lt_top

/-- Every real exponential moment of `symG2M2Measure` is finite when `r > 0`. -/
@[simp]
theorem integrableExpSet_symG2M2Measure {s r t : ℝ} (hr : 0 < r) :
    integrableExpSet id (symG2M2Measure s r t) = Set.univ :=
  integrableExpSet_g2m2Measure hr hr

/-- Integral representation of the moment generating function of `g2m2Measure` (`sec:ident:3`):
`M(z) = ∫ exp(z (u μ₁ + (1 - u) μ₂) + z² (u² σ₁² + (1 - u)² σ₂²) / 2) d Beta(a, b)(u)`. -/
theorem mgf_g2m2Measure {μ₁ μ₂ σ₁ σ₂ a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℝ) :
    mgf id (g2m2Measure μ₁ μ₂ σ₁ σ₂ a b) z =
      ∫ u, Real.exp (z * (u * μ₁ + (1 - u) * μ₂) + z ^ 2 * (condVar σ₁ σ₂ u : ℝ) / 2)
        ∂(betaMeasure a b) := by
  have hz : z ∈ integrableExpSet id (g2m2Measure μ₁ μ₂ σ₁ σ₂ a b) := by
    simp [integrableExpSet_g2m2Measure ha hb]
  rw [g2m2Measure_eq_bind_kernel, Measure.mgf_bind (betaMeasure a b)
    (measurable_g2m2Kernel μ₁ μ₂ σ₁ σ₂).aemeasurable id z hz]
  congr 1
  funext u
  have hm := congrFun (mgf_id_gaussianReal (μ := u * μ₁ + (1 - u) * μ₂) (v := condVar σ₁ σ₂ u)) z
  simpa [g2m2Kernel, mul_comm z, mul_comm (z ^ 2)] using hm

/-- Integral representation of the moment generating function of `symG2M2Measure` in terms of
`W = 2U - 1` (`app:ident`):
`M_θ(z) = E[exp(s z W + t² z² (1 + W²) / 4)]`. -/
theorem mgf_symG2M2Measure {s r t : ℝ} (hr : 0 < r) (z : ℝ) :
    mgf id (symG2M2Measure s r t) z =
      ∫ w, Real.exp (s * z * w + t ^ 2 * z ^ 2 * (1 + w ^ 2) / 4)
        ∂((betaMeasure r r).map (fun u ↦ -1 + 2 * u)) := by
  rw [symG2M2Measure_def, mgf_g2m2Measure hr hr,
    integral_map (by fun_prop) (by fun_prop)]
  congr 1
  funext u
  congr 1
  rw [coe_condVar_sym]
  ring

/-- Every natural power is in `Lⁿ` under `g2m2Measure` (`a, b > 0`). -/
theorem memLp_id_g2m2Measure {μ₁ μ₂ σ₁ σ₂ a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    MemLp id n (g2m2Measure μ₁ μ₂ σ₁ σ₂ a b) := by
  let _ := isProbabilityMeasure_g2m2Measure (μ₁ := μ₁) (μ₂ := μ₂) (σ₁ := σ₁) (σ₂ := σ₂) ha hb
  exact memLp_of_mem_interior_integrableExpSet
    (by rw [integrableExpSet_g2m2Measure ha hb]; simp) (n : ℝ≥0)

/-- Every natural power `x ↦ xⁿ` is integrable under `g2m2Measure` (`a, b > 0`). -/
theorem integrable_pow_g2m2Measure {μ₁ μ₂ σ₁ σ₂ a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) (g2m2Measure μ₁ μ₂ σ₁ σ₂ a b) := by
  let _ := isProbabilityMeasure_g2m2Measure (μ₁ := μ₁) (μ₂ := μ₂) (σ₁ := σ₁) (σ₂ := σ₂) ha hb
  have hint :
      (0 : ℝ) ∈ interior (integrableExpSet (fun x : ℝ ↦ x) (g2m2Measure μ₁ μ₂ σ₁ σ₂ a b)) := by
    rw [show (fun x : ℝ ↦ x) = id from rfl, integrableExpSet_g2m2Measure ha hb]
    simp
  exact integrable_pow_of_mem_interior_integrableExpSet hint n

/-- The mean of `g2m2Measure μ₁ μ₂ σ₁ σ₂ a b` is `π μ₁ + (1 - π) μ₂` where `π = a / (a + b)`. -/
theorem integral_id_g2m2Measure {μ₁ μ₂ σ₁ σ₂ a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x, x ∂(g2m2Measure μ₁ μ₂ σ₁ σ₂ a b) =
      (a / (a + b)) * μ₁ + (1 - a / (a + b)) * μ₂ := by
  let _ := isProbabilityMeasureBeta ha hb
  have hid : Integrable (fun x : ℝ ↦ x) (g2m2Measure μ₁ μ₂ σ₁ σ₂ a b) :=
    (integrable_pow_g2m2Measure (μ₁ := μ₁) (μ₂ := μ₂) (σ₁ := σ₁) (σ₂ := σ₂) ha hb 1).congr
      (by simp)
  rw [g2m2Measure_eq_bind_kernel,
    Measure.integral_bind (measurable_g2m2Kernel μ₁ μ₂ σ₁ σ₂).aemeasurable hid]
  simp only [g2m2Kernel, integral_id_gaussianReal]
  have hintU : Integrable (fun u : ℝ ↦ u) (betaMeasure a b) :=
    TauCeti.Probability.integrable_pow_betaMeasure ha hb 1 |>.congr (by simp)
  have hint :
      (∫ u, u * μ₁ + (1 - u) * μ₂ ∂betaMeasure a b) =
        (∫ u, u * μ₁ ∂betaMeasure a b) + ∫ u, (1 - u) * μ₂ ∂betaMeasure a b :=
    integral_add (hintU.mul_const μ₁) (((integrable_const 1).sub hintU).mul_const μ₂)
  rw [hint, integral_mul_const, integral_mul_const,
    integral_sub (integrable_const 1) hintU, integral_const, probReal_univ, one_smul,
    TauCeti.Probability.integral_id_betaMeasure ha hb]

/-- The variance of `g2m2Measure μ₁ μ₂ σ₁ σ₂ a b` (`app:sweep`), written in terms of
`π = a / (a + b)` and `c = a + b`:
`σ₁² (π² + π(1 - π)/(c + 1)) + σ₂² ((1 - π)² + π(1 - π)/(c + 1)) + π(1 - π)(μ₁ - μ₂)² / (c + 1)`. -/
theorem variance_id_g2m2Measure {μ₁ μ₂ σ₁ σ₂ a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    variance id (g2m2Measure μ₁ μ₂ σ₁ σ₂ a b) =
      σ₁ ^ 2 * ((a / (a + b)) ^ 2 + (a / (a + b)) * (1 - a / (a + b)) / (a + b + 1)) +
        σ₂ ^ 2 * ((1 - a / (a + b)) ^ 2 + (a / (a + b)) * (1 - a / (a + b)) / (a + b + 1)) +
        (a / (a + b)) * (1 - a / (a + b)) * (μ₁ - μ₂) ^ 2 / (a + b + 1) := by
  let _ := isProbabilityMeasureBeta ha hb
  have hmem : MemLp id 2 (g2m2Measure μ₁ μ₂ σ₁ σ₂ a b) := by
    simpa using memLp_id_g2m2Measure (μ₁ := μ₁) (μ₂ := μ₂) (σ₁ := σ₁) (σ₂ := σ₂) ha hb 2
  have hprob_ker : ∀ᵐ u ∂betaMeasure a b, IsProbabilityMeasure (g2m2Kernel μ₁ μ₂ σ₁ σ₂ u) :=
    ae_of_all _ fun u ↦ by unfold g2m2Kernel; infer_instance
  rw [g2m2Measure_eq_bind_kernel,
    TauCeti.Probability.variance_bind (measurable_g2m2Kernel μ₁ μ₂ σ₁ σ₂) hprob_ker hmem]
  simp only [g2m2Kernel, variance_id_gaussianReal, coe_condVar]
  have hu2 : Integrable (fun u : ℝ ↦ u ^ 2) (betaMeasure a b) :=
    TauCeti.Probability.integrable_pow_betaMeasure ha hb 2
  have h1u2 : Integrable (fun u : ℝ ↦ (1 - u) ^ 2) (betaMeasure a b) := by
    have : (fun u : ℝ ↦ (1 - u) ^ 2) = fun u ↦ 1 - 2 * u + u ^ 2 := by ext u; ring
    rw [this]
    exact ((integrable_const 1).sub
      ((TauCeti.Probability.integrable_pow_betaMeasure ha hb 1).congr (by simp) |>.const_mul 2)).add
      hu2
  rw [integral_add (hu2.mul_const _) (h1u2.mul_const _), integral_mul_const, integral_mul_const]
  have hEU2 : ∫ u, u ^ 2 ∂betaMeasure a b =
      (a / (a + b)) ^ 2 + (a / (a + b)) * (1 - a / (a + b)) / (a + b + 1) := by
    have hmemU : MemLp id 2 (betaMeasure a b) :=
      memLp_of_bounded (TauCeti.Probability.ae_mem_Icc_betaMeasure a b)
        measurable_id.aestronglyMeasurable 2
    have hv := variance_eq_sub hmemU
    simp only [id_eq, Pi.pow_apply] at hv
    rw [TauCeti.Probability.variance_id_betaMeasure ha hb,
      TauCeti.Probability.integral_id_betaMeasure ha hb] at hv
    have hab : a + b ≠ 0 := (add_pos ha hb).ne'
    have hab1 : a + b + 1 ≠ 0 := by positivity
    field_simp at hv ⊢
    linarith
  have hE1U2 : ∫ u, (1 - u) ^ 2 ∂betaMeasure a b =
      (1 - a / (a + b)) ^ 2 + (a / (a + b)) * (1 - a / (a + b)) / (a + b + 1) := by
    have hmap : ∫ u, (1 - u) ^ 2 ∂betaMeasure a b = ∫ u, u ^ 2 ∂betaMeasure b a := by
      rw [← TauCeti.Probability.betaMeasure_map_one_sub a b,
        integral_map (by fun_prop) (by fun_prop)]
    let _ := isProbabilityMeasureBeta hb ha
    have hmemU' : MemLp id 2 (betaMeasure b a) :=
      memLp_of_bounded (TauCeti.Probability.ae_mem_Icc_betaMeasure b a)
        measurable_id.aestronglyMeasurable 2
    have hv' := variance_eq_sub hmemU'
    simp only [id_eq, Pi.pow_apply] at hv'
    rw [TauCeti.Probability.variance_id_betaMeasure hb ha,
      TauCeti.Probability.integral_id_betaMeasure hb ha] at hv'
    rw [hmap]
    have hab : a + b ≠ 0 := (add_pos ha hb).ne'
    have hba : b + a ≠ 0 := (add_pos hb ha).ne'
    have hab1 : a + b + 1 ≠ 0 := by positivity
    have hba1 : b + a + 1 ≠ 0 := by positivity
    field_simp at hv' ⊢
    linarith
  have hvar_mean :
      variance (fun u ↦ ∫ x, id x ∂gaussianReal (u * μ₁ + (1 - u) * μ₂) (condVar σ₁ σ₂ u))
        (betaMeasure a b) =
        (a / (a + b)) * (1 - a / (a + b)) * (μ₁ - μ₂) ^ 2 / (a + b + 1) := by
    simp_rw [id_eq, integral_id_gaussianReal]
    have hfn : (fun u : ℝ ↦ u * μ₁ + (1 - u) * μ₂) = fun u ↦ μ₂ + (μ₁ - μ₂) * u := by
      ext u; ring
    rw [hfn, variance_const_add (by fun_prop), variance_const_mul,
      show (fun ω : ℝ ↦ ω) = id from rfl, TauCeti.Probability.variance_id_betaMeasure ha hb]
    have hab : a + b ≠ 0 := (add_pos ha hb).ne'
    have hab1 : a + b + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [hEU2, hE1U2, hvar_mean]
  ring

/-- The mean of the symmetric model `symG2M2Measure s r t` is `0` (`r > 0`). -/
@[simp]
theorem integral_id_symG2M2Measure {s r t : ℝ} (hr : 0 < r) :
    ∫ x, x ∂(symG2M2Measure s r t) = 0 := by
  rw [symG2M2Measure_def, integral_id_g2m2Measure hr hr]
  have hr2 : r + r ≠ 0 := (add_pos hr hr).ne'
  field_simp
  ring

/-- The variance of the symmetric model `symG2M2Measure s r t` is `(s² + (r + 1) t²) / (2r + 1)`
(`lem:cumulants`). -/
theorem variance_id_symG2M2Measure {s r t : ℝ} (hr : 0 < r) :
    variance id (symG2M2Measure s r t) = (s ^ 2 + (r + 1) * t ^ 2) / (2 * r + 1) := by
  rw [symG2M2Measure_def, variance_id_g2m2Measure hr hr]
  have hr2 : r + r ≠ 0 := (add_pos hr hr).ne'
  have hr21 : 2 * r + 1 ≠ 0 := by positivity
  have hrr1 : r + r + 1 ≠ 0 := by positivity
  field_simp
  ring

end Papers.arxiv_2611_21863

end
