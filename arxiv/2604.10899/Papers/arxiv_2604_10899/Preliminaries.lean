module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hien Duy Nguyen, "Characterisations of
   Kullback--Leibler approximation by finite Gaussian mixtures", arXiv:2604.10899,
   https://arxiv.org/abs/2604.10899. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import TauCeti.Probability.Distributions.Gaussian.Density
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Notation, Preliminary Definitions, and Auxiliary Inequalities

This module develops the foundational notation, probability-density infrastructure, finite
Gaussian mixture class, axis-aligned cube geometry, nonnegative uniform integrability, and
auxiliary inequalities for the Kullback–Leibler approximation theory of finite Gaussian mixture
models on Euclidean space $\mathbb{R}^d$, formalized under standard Lean axioms.

## Main declarations

- **Probability densities and induced measures**: `IsProbDensity`, `densityMeasure`, `posSupport`,
  `HasFiniteSecondMoment`, together with density-measure integration, support mass, and finite
  second-moment characterizations.
- **Kullback–Leibler divergence between densities**: `densityKL`, `densityKL_self`,
  `absolutelyContinuous_densityMeasure_of_ae_pos`, `llr_densityMeasure_ae`,
  `densityKL_eq_ofReal_integral`, `densityKL_eq_ofReal_integral_mul`, and
  `densityKL_le_ofReal_integral_posLog`.
- **Finite Gaussian mixture class**: `gmmClass`, `multivariateGaussianPDFReal_mem_gmmClass`,
  `stdGaussianPDF_mem_gmmClass`, `gmmClass_nonempty`, `pos_of_mem_gmmClass`,
  `continuous_of_mem_gmmClass`, `measurable_of_mem_gmmClass`, `isProbDensity_of_mem_gmmClass`,
  `convex_comb_mem_gmmClass`, and `finset_sum_mem_gmmClass`.
- **Axis-aligned cube geometry**: `closedCube`, `IsClosedCube`, `IsAnchoredCube`,
  `IsPartitionCube`, and `IsAdjacentCubeFamily`, with compactness, volume, interior, closure, and
  connectedness properties.
- **Uniform integrability and external auxiliary results**: `IsUniformlyIntegrableNonneg`,
  `isUniformlyIntegrableNonneg_iff_uniformIntegrable`, `vitali_convergence_nonneg`,
  `log_sum_inequality`, `ennrealExp`, `variational_entropy_inequality`, and
  `variational_entropy_inequality_real`.

## Source correspondence

- Section (`\label{sec:notation}` in `arXiv:2604.10899v1`): `IsProbDensity`, `densityMeasure`,
  `posSupport`, `HasFiniteSecondMoment`, `densityKL`, `gmmClass`, `closedCube`, `IsClosedCube`,
  `IsAnchoredCube`, `IsPartitionCube`, `IsAdjacentCubeFamily`.
- Uniform integrability definition (Section `\label{sec:meta}` in `arXiv:2604.10899v1`):
  `IsUniformlyIntegrableNonneg`, `isUniformlyIntegrableNonneg_iff_uniformIntegrable`,
  `isUniformlyIntegrableNonneg_of_tendsto_integral_zero`,
  `isUniformlyIntegrableNonneg_of_dominated`.
- Vitali convergence theorem (`\label{thm:vitali}` in `arXiv:2604.10899v1`):
  `vitali_convergence_nonneg`.
- Log-sum inequality (`\label{lem:logsum}` in `arXiv:2604.10899v1`): `log_sum_inequality`.
- Variational entropy inequality (`\label{lem:variational}` in `arXiv:2604.10899v1`):
  `ennrealExp`, `variational_entropy_inequality`, `variational_entropy_inequality_real`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2604_10899

/-! ### Probability densities and induced measures on Euclidean space -/

/-- A function $f : \mathbb{R}^d \to \mathbb{R}$ is a probability density with respect to Lebesgue
measure if it is measurable, pointwise nonnegative, and has Lebesgue integral equal to $1$. -/
def IsProbDensity {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Measurable f ∧ (∀ x, 0 ≤ f x) ∧ ∫ x, f x = 1

theorem isProbDensity_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsProbDensity f ↔ Measurable f ∧ (∀ x, 0 ≤ f x) ∧ ∫ x, f x = 1 := by rfl

/-- A probability density is measurable. -/
theorem IsProbDensity.measurable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsProbDensity f) : Measurable f := hf.1

/-- A probability density is pointwise nonnegative. -/
theorem IsProbDensity.nonneg {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsProbDensity f) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ f x := hf.2.1 x

/-- A probability density integrates to $1$ against Lebesgue measure. -/
theorem IsProbDensity.integral_eq_one {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsProbDensity f) : ∫ x, f x = 1 := hf.2.2

/-- Every probability density is Bochner integrable with respect to Lebesgue measure. -/
theorem IsProbDensity.integrable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsProbDensity f) : Integrable f volume := by
  by_contra h
  linarith [hf.integral_eq_one, integral_undef h]

/-- The lower Lebesgue integral of `ENNReal.ofReal ∘ f` for a probability density `f` equals `1`. -/
theorem IsProbDensity.lintegral_ofReal_eq_one {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsProbDensity f) : ∫⁻ x, ENNReal.ofReal (f x) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal hf.integrable (ae_of_all _ hf.nonneg),
    hf.integral_eq_one, ENNReal.ofReal_one]

/-- The measure on $\mathbb{R}^d$ with density $f$ with respect to Lebesgue measure. -/
noncomputable def densityMeasure {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (f x)

theorem densityMeasure_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    densityMeasure f = volume.withDensity fun x ↦ ENNReal.ofReal (f x) := by rfl

@[simp, grind =]
theorem densityMeasure_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    densityMeasure f A = ∫⁻ x in A, ENNReal.ofReal (f x) :=
  withDensity_apply _ hA

/-- `densityMeasure f` is `σ`-finite for any real-valued function `f`. -/
instance instSigmaFiniteDensityMeasure {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    SigmaFinite (densityMeasure f) := by
  rw [densityMeasure_def]
  infer_instance

/-- If `f` is a probability density, then `densityMeasure f` is a probability measure. -/
theorem IsProbDensity.isProbabilityMeasure_densityMeasure {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsProbDensity f) :
    IsProbabilityMeasure (densityMeasure f) :=
  ⟨by rw [densityMeasure_apply f .univ, Measure.restrict_univ, hf.lintegral_ofReal_eq_one]⟩

/-- Bochner integral with respect to `densityMeasure f` for a measurable nonnegative `f`. -/
theorem integral_densityMeasure {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : EuclideanSpace ℝ (Fin d) → E) :
    ∫ x, g x ∂densityMeasure f = ∫ x, f x • g x := by
  rw [densityMeasure_def, integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change (ENNReal.ofReal (f x)).toReal • g x = f x • g x
  rw [ENNReal.toReal_ofReal (hf_nonneg x)]

/-- Set Bochner integral with respect to `densityMeasure f` for a measurable nonnegative `f`. -/
theorem setIntegral_densityMeasure {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : EuclideanSpace ℝ (Fin d) → E) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) :
    ∫ x in A, g x ∂densityMeasure f = ∫ x in A, f x • g x := by
  rw [densityMeasure_def, setIntegral_withDensity_eq_setIntegral_toReal_smul
    hf_meas.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) g hA]
  refine setIntegral_congr_fun hA fun x _ ↦ ?_
  rw [ENNReal.toReal_ofReal (hf_nonneg x)]

/-- Lower Lebesgue integral with respect to `densityMeasure f` for a measurable `f`. -/
theorem lintegral_densityMeasure {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∫⁻ x, g x ∂densityMeasure f = ∫⁻ x, ENNReal.ofReal (f x) * g x := by
  rw [densityMeasure_def, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    hf_meas.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  rfl

/-- Set lower Lebesgue integral with respect to `densityMeasure f` for a measurable `f`. -/
theorem setLIntegral_densityMeasure {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    ∫⁻ x in A, g x ∂densityMeasure f = ∫⁻ x in A, ENNReal.ofReal (f x) * g x := by
  rw [densityMeasure_def, setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _
    hf_meas.ennreal_ofReal g hA (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  rfl

/-- Almost-everywhere characterization for `densityMeasure f` when `f` is measurable and
nonnegative: a property holds `densityMeasure f`-almost everywhere iff it holds Lebesgue-almost
everywhere on `{x | 0 < f x}`. -/
theorem ae_densityMeasure_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (_hf_nonneg : ∀ x, 0 ≤ f x)
    {P : EuclideanSpace ℝ (Fin d) → Prop} :
    (∀ᵐ x ∂densityMeasure f, P x) ↔ ∀ᵐ x ∂volume, 0 < f x → P x := by
  rw [densityMeasure_def, ae_withDensity_iff hf_meas.ennreal_ofReal]
  refine eventually_congr (ae_of_all _ fun x ↦ ?_)
  rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]

/-- Integrability of a real-valued function against `densityMeasure f` in terms of Lebesgue
integrability of `x ↦ g x * f x`. -/
theorem integrable_densityMeasure_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} :
    Integrable g (densityMeasure f) ↔ Integrable (fun x ↦ g x * f x) volume := by
  rw [densityMeasure_def, integrable_withDensity_iff hf_meas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun x ↦ ?_)
  change g x * (ENNReal.ofReal (f x)).toReal = g x * f x
  rw [ENNReal.toReal_ofReal (hf_nonneg x)]

/-- The strict positivity support $\{x : f(x) > 0\}$ of a real-valued function $f$. -/
def posSupport {α : Type*} (f : α → ℝ) : Set α :=
  {x | 0 < f x}

theorem posSupport_def {α : Type*} (f : α → ℝ) :
    posSupport f = {x | 0 < f x} := by rfl

@[simp, grind =]
theorem mem_posSupport_iff {α : Type*} {f : α → ℝ} {x : α} :
    x ∈ posSupport f ↔ 0 < f x := by rfl

/-- For a probability density `f`, its positive support is measurable. -/
theorem IsProbDensity.measurableSet_posSupport {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsProbDensity f) : MeasurableSet (posSupport f) :=
  measurableSet_lt measurable_const hf.measurable

/-- The complement of `posSupport f` has measure zero under `densityMeasure f`. -/
theorem IsProbDensity.densityMeasure_compl_posSupport {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsProbDensity f) :
    densityMeasure f (posSupport f)ᶜ = 0 := by
  rw [densityMeasure_apply f hf.measurableSet_posSupport.compl]
  refine (lintegral_eq_zero_iff hf.measurable.ennreal_ofReal).2 ?_
  filter_upwards [ae_restrict_mem hf.measurableSet_posSupport.compl] with x hx
  simp only [mem_compl_iff, mem_posSupport_iff, not_lt] at hx
  exact ENNReal.ofReal_eq_zero.2 hx

/-- The positive support of a probability density `f` has full mass `1` under `densityMeasure f`. -/
theorem IsProbDensity.densityMeasure_posSupport {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsProbDensity f) :
    densityMeasure f (posSupport f) = 1 := by
  have hprob := hf.isProbabilityMeasure_densityMeasure
  have hadd := measure_add_measure_compl (μ := densityMeasure f) hf.measurableSet_posSupport
  rwa [hf.densityMeasure_compl_posSupport, add_zero, measure_univ] at hadd

/-- Almost every point under `densityMeasure f` lies in `posSupport f`. -/
theorem IsProbDensity.ae_mem_posSupport {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsProbDensity f) : ∀ᵐ x ∂densityMeasure f, x ∈ posSupport f := by
  rw [Filter.eventually_mem_set, mem_ae_iff]
  exact hf.densityMeasure_compl_posSupport

/-- A function $f : \mathbb{R}^d \to \mathbb{R}$ has finite second moment if
$x \mapsto \lVert x \rVert^2 f(x)$ is Lebesgue integrable. -/
def HasFiniteSecondMoment {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Integrable (fun x ↦ ‖x‖ ^ 2 * f x) volume

theorem hasFiniteSecondMoment_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasFiniteSecondMoment f ↔ Integrable (fun x ↦ ‖x‖ ^ 2 * f x) volume := by rfl

/-- For a measurable nonnegative function `f`, finite second moment is equivalent to finiteness of
the lower Lebesgue integral $\int^- \lVert x \rVert^2 f(x)\,\mathrm{d}x$. -/
theorem hasFiniteSecondMoment_iff_lintegral_lt_top {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x) :
    HasFiniteSecondMoment f ↔ ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2 * f x) < ⊤ := by
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 * f x) volume :=
    ((continuous_norm.pow 2).measurable.mul hf_meas).aestronglyMeasurable
  have hnn : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, 0 ≤ ‖x‖ ^ 2 * f x :=
    ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (hf_nonneg x)
  rw [hasFiniteSecondMoment_def, ← lintegral_ofReal_ne_top_iff_integrable hmeas hnn,
    lt_top_iff_ne_top]

/-- For a measurable nonnegative function `f`, finite second moment is equivalent to integrability
of $x \mapsto \lVert x \rVert^2$ with respect to `densityMeasure f`. -/
theorem hasFiniteSecondMoment_iff_integrable_densityMeasure {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x) :
    HasFiniteSecondMoment f ↔ Integrable (fun x ↦ ‖x‖ ^ 2) (densityMeasure f) :=
  (integrable_densityMeasure_iff hf_meas hf_nonneg).symm

/-! ### Kullback–Leibler divergence between probability densities -/

/-- Kullback–Leibler divergence $\mathrm{KL}(f \Vert g)$ between two density functions on
$\mathbb{R}^d$, defined as the relative entropy between `densityMeasure f` and `densityMeasure g`
with values in $[0, \infty]$. -/
noncomputable def densityKL {d : ℕ}
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  klDiv (densityMeasure f) (densityMeasure g)

theorem densityKL_def {d : ℕ} (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    densityKL f g = klDiv (densityMeasure f) (densityMeasure g) := by rfl

/-- The Kullback–Leibler divergence from any density to itself is zero. -/
@[simp, grind =]
theorem densityKL_self {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    densityKL f f = 0 := by
  rw [densityKL_def, klDiv_self]

/-- If $f$ and $g$ are probability densities and $g > 0$ almost everywhere under `densityMeasure f`,
then `densityMeasure f` is absolutely continuous with respect to `densityMeasure g`. -/
theorem absolutelyContinuous_densityMeasure_of_ae_pos {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsProbDensity f) (hg : IsProbDensity g)
    (hpos : ∀ᵐ x ∂densityMeasure f, 0 < g x) :
    densityMeasure f ≪ densityMeasure g := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hgs ↦ ?_
  rw [densityMeasure_def, withDensity_apply_eq_zero hg.measurable.ennreal_ofReal] at hgs
  rw [densityMeasure_def, withDensity_apply_eq_zero hf.measurable.ennreal_ofReal]
  have hpos_vol : ∀ᵐ x ∂volume, 0 < f x → 0 < g x :=
    (ae_densityMeasure_iff hf.measurable hf.nonneg).1 hpos
  refine measure_mono_null (fun x ⟨hfx, hxs⟩ ↦ ?_) (measure_union_null hgs (ae_iff.1 hpos_vol))
  by_cases hgx : 0 < g x
  · exact Or.inl ⟨(ENNReal.ofReal_pos.2 hgx).ne', hxs⟩
  · exact Or.inr fun himp ↦ hgx (himp (not_le.1 (ENNReal.ofReal_eq_zero.not.1 hfx)))

private lemma rnDeriv_densityMeasure_toReal_ae {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsProbDensity f) (hg : IsProbDensity g)
    (hpos : ∀ᵐ x ∂densityMeasure f, 0 < g x) :
    ∀ᵐ x ∂densityMeasure g,
      ((densityMeasure f).rnDeriv (densityMeasure g) x).toReal = f x / g x := by
  let h : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x / g x)
  have hh : Measurable h := (hf.measurable.div hg.measurable).ennreal_ofReal
  have hpos_vol : ∀ᵐ x ∂volume, 0 < f x → 0 < g x :=
    (ae_densityMeasure_iff hf.measurable hf.nonneg).1 hpos
  have hprod : (densityMeasure g).withDensity h = densityMeasure f := by
    rw [densityMeasure_def, densityMeasure_def,
      ← withDensity_mul volume hg.measurable.ennreal_ofReal hh]
    refine withDensity_congr_ae (hpos_vol.mono fun x hx ↦ ?_)
    simp only [Pi.mul_apply, h]
    rcases (hf.nonneg x).eq_or_lt with hfx0 | hfx_pos
    · simp [← hfx0]
    · rw [← ENNReal.ofReal_mul (hg.nonneg x), mul_div_cancel₀ _ (hx hfx_pos).ne']
  have hrn : (densityMeasure f).rnDeriv (densityMeasure g) =ᵐ[densityMeasure g] h :=
    hprod ▸ Measure.rnDeriv_withDensity (densityMeasure g) hh
  have hg_pos_ae : ∀ᵐ x ∂densityMeasure g, 0 < g x :=
    (ae_densityMeasure_iff hg.measurable hg.nonneg).2 (ae_of_all _ fun _ hx ↦ hx)
  filter_upwards [hrn, hg_pos_ae] with x hxr hgx
  exact hxr.symm ▸ ENNReal.toReal_ofReal (div_nonneg (hf.nonneg x) hgx.le)

/-- Under `IsProbDensity f`, `IsProbDensity g`, and `0 < g x` almost everywhere under
`densityMeasure f`, the log-likelihood ratio between `densityMeasure f` and `densityMeasure g`
agrees `densityMeasure f`-almost everywhere with `x ↦ log (f x / g x)`. -/
theorem llr_densityMeasure_ae {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsProbDensity f) (hg : IsProbDensity g)
    (hpos : ∀ᵐ x ∂densityMeasure f, 0 < g x) :
    ∀ᵐ x ∂densityMeasure f,
      llr (densityMeasure f) (densityMeasure g) x = Real.log (f x / g x) := by
  have hac := absolutelyContinuous_densityMeasure_of_ae_pos hf hg hpos
  filter_upwards [hac.ae_le (rnDeriv_densityMeasure_toReal_ae hf hg hpos)] with x hx
  change Real.log ((densityMeasure f).rnDeriv (densityMeasure g) x).toReal = Real.log (f x / g x)
  rw [hx]

/-- Integral representation of `densityKL f g` against `densityMeasure f` when `log (f / g)` is
integrable under `densityMeasure f` and `g > 0` almost everywhere under `densityMeasure f`. -/
theorem densityKL_eq_ofReal_integral {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsProbDensity f) (hg : IsProbDensity g)
    (hpos : ∀ᵐ x ∂densityMeasure f, 0 < g x)
    (hint : Integrable (fun x ↦ Real.log (f x / g x)) (densityMeasure f)) :
    densityKL f g = ENNReal.ofReal (∫ x, Real.log (f x / g x) ∂densityMeasure f) := by
  have hprob_f := hf.isProbabilityMeasure_densityMeasure
  have hprob_g := hg.isProbabilityMeasure_densityMeasure
  have hac := absolutelyContinuous_densityMeasure_of_ae_pos hf hg hpos
  have hllr_ae : llr (densityMeasure f) (densityMeasure g) =ᵐ[densityMeasure f]
      fun x ↦ Real.log (f x / g x) := llr_densityMeasure_ae hf hg hpos
  rw [densityKL_def, klDiv_of_ac_of_integrable hac (hint.congr hllr_ae.symm),
    probReal_univ, probReal_univ, add_sub_cancel_right, integral_congr_ae hllr_ae]

/-- Lebesgue integral representation of `densityKL f g` as
$\int f(x) \log(f(x) / g(x))\,\mathrm{d}x$. -/
theorem densityKL_eq_ofReal_integral_mul {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsProbDensity f) (hg : IsProbDensity g)
    (hpos : ∀ᵐ x ∂densityMeasure f, 0 < g x)
    (hint : Integrable (fun x ↦ Real.log (f x / g x)) (densityMeasure f)) :
    densityKL f g = ENNReal.ofReal (∫ x, f x * Real.log (f x / g x)) := by
  rw [densityKL_eq_ofReal_integral hf hg hpos hint, integral_densityMeasure hf.measurable hf.nonneg]
  rfl

/-- If $f$ and $g$ are probability densities with $g > 0$ almost everywhere under `densityMeasure f`
and $\log_+(f / g)$ is integrable under `densityMeasure f`, then $\mathrm{KL}(f \Vert g) < \infty$
and $\mathrm{KL}(f \Vert g) \le \int \log_+(f / g)\,\mathrm{d}F$. -/
theorem densityKL_le_ofReal_integral_posLog {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsProbDensity f) (hg : IsProbDensity g)
    (hpos : ∀ᵐ x ∂densityMeasure f, 0 < g x)
    (hL : Integrable (fun x ↦ Real.posLog (f x / g x)) (densityMeasure f)) :
    densityKL f g < ⊤ ∧
      densityKL f g ≤ ENNReal.ofReal (∫ x, Real.posLog (f x / g x) ∂densityMeasure f) := by
  have hprob_f := hf.isProbabilityMeasure_densityMeasure
  have hprob_g := hg.isProbabilityMeasure_densityMeasure
  have hac := absolutelyContinuous_densityMeasure_of_ae_pos hf hg hpos
  have hae_le : ∀ᵐ x ∂densityMeasure g,
      ENNReal.ofReal (klFun ((densityMeasure f).rnDeriv (densityMeasure g) x).toReal) ≤
        (densityMeasure f).rnDeriv (densityMeasure g) x *
          ENNReal.ofReal (Real.posLog (f x / g x)) + 1 := by
    filter_upwards [rnDeriv_densityMeasure_toReal_ae hf hg hpos,
      Measure.rnDeriv_lt_top (densityMeasure f) (densityMeasure g)] with x hxr hrlt
    set r := ((densityMeasure f).rnDeriv (densityMeasure g) x).toReal
    have hr_nn : 0 ≤ r := ENNReal.toReal_nonneg
    have h1 : klFun r ≤ r * Real.posLog (f x / g x) + 1 := by
      rw [klFun_apply, Real.posLog_apply, ← hxr]
      linarith [mul_le_mul_of_nonneg_left (le_max_right 0 (Real.log r)) hr_nn]
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_add (mul_nonneg hr_nn Real.posLog_nonneg) zero_le_one, ENNReal.ofReal_one,
      ENNReal.ofReal_mul hr_nn, ENNReal.ofReal_toReal hrlt.ne]
  have hmeas_posLog : Measurable fun x ↦ ENNReal.ofReal (Real.posLog (f x / g x)) :=
    (Real.continuous_posLog.measurable.comp (hf.measurable.div hg.measurable)).ennreal_ofReal
  have hkl_lt_top : densityKL f g < ⊤ := by
    rw [densityKL_def, klDiv_eq_lintegral_klFun_of_ac hac]
    refine (lintegral_mono_ae hae_le).trans_lt ?_
    rw [lintegral_add_right _ measurable_const,
      lintegral_rnDeriv_mul hac hmeas_posLog.aemeasurable, lintegral_const, one_mul, measure_univ,
      ← ofReal_integral_eq_lintegral_ofReal hL (ae_of_all _ fun _ ↦ Real.posLog_nonneg)]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.one_lt_top⟩
  refine ⟨hkl_lt_top, ?_⟩
  obtain ⟨_, hllr_int⟩ := klDiv_ne_top_iff.1 hkl_lt_top.ne
  have hllr_ae : llr (densityMeasure f) (densityMeasure g) =ᵐ[densityMeasure f]
      fun x ↦ Real.log (f x / g x) := llr_densityMeasure_ae hf hg hpos
  have hlog_int : Integrable (fun x ↦ Real.log (f x / g x)) (densityMeasure f) :=
    hllr_int.congr hllr_ae
  rw [densityKL_eq_ofReal_integral hf hg hpos hlog_int]
  exact ENNReal.ofReal_le_ofReal (integral_mono hlog_int hL fun x ↦ le_max_right 0 _)

/-! ### Finite Gaussian mixture class -/

/-- The class $\mathcal{M}$ of finite Gaussian mixture probability densities on $\mathbb{R}^d$,
consisting of functions $g(x) = \sum_{j=1}^m w_j \varphi(x; \mu_j, \Sigma_j)$ with weights
$w_j \ge 0$ summing to $1$ and positive-definite covariance matrices $\Sigma_j \succ 0$. -/
def gmmClass (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {g | ∃ (m : ℕ) (w : Fin m → ℝ) (μ : Fin m → EuclideanSpace ℝ (Fin d))
    (S : Fin m → Matrix (Fin d) (Fin d) ℝ),
    (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, (S j).PosDef) ∧
    ∀ x, g x = ∑ j, w j * TauCeti.Probability.multivariateGaussianPDFReal (μ j) (S j) x}

theorem gmmClass_def (d : ℕ) :
    gmmClass d = {g | ∃ (m : ℕ) (w : Fin m → ℝ) (μ : Fin m → EuclideanSpace ℝ (Fin d))
      (S : Fin m → Matrix (Fin d) (Fin d) ℝ),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, (S j).PosDef) ∧
      ∀ x, g x = ∑ j, w j * TauCeti.Probability.multivariateGaussianPDFReal (μ j) (S j) x} := by
  rfl

@[simp, grind =]
theorem mem_gmmClass_iff {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ} :
    g ∈ gmmClass d ↔
      ∃ (m : ℕ) (w : Fin m → ℝ) (μ : Fin m → EuclideanSpace ℝ (Fin d))
        (S : Fin m → Matrix (Fin d) (Fin d) ℝ),
        (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, (S j).PosDef) ∧
        ∀ x, g x = ∑ j, w j * TauCeti.Probability.multivariateGaussianPDFReal (μ j) (S j) x := by
  rfl

/-- Every single multivariate Gaussian density with positive-definite covariance belongs to
`gmmClass d`. -/
theorem multivariateGaussianPDFReal_mem_gmmClass {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    TauCeti.Probability.multivariateGaussianPDFReal μ S ∈ gmmClass d :=
  ⟨1, fun _ ↦ 1, fun _ ↦ μ, fun _ ↦ S, fun _ ↦ zero_le_one, by simp, fun _ ↦ hS,
    fun _ ↦ by simp⟩

/-- The standard multivariate Gaussian density $\varphi(\cdot; 0, I_d)$ belongs to `gmmClass d`. -/
theorem stdGaussianPDF_mem_gmmClass (d : ℕ) :
    TauCeti.Probability.multivariateGaussianPDFReal
      (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ) ∈ gmmClass d :=
  multivariateGaussianPDFReal_mem_gmmClass 0 Matrix.PosDef.one

/-- The finite Gaussian mixture class `gmmClass d` is nonempty for every dimension `d`. -/
theorem gmmClass_nonempty (d : ℕ) : (gmmClass d).Nonempty :=
  ⟨_, stdGaussianPDF_mem_gmmClass d⟩

private lemma continuous_multivariateGaussianPDFReal {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (TauCeti.Probability.multivariateGaussianPDFReal μ S) := by
  have heq : TauCeti.Probability.multivariateGaussianPDFReal μ S = fun x ↦
      (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪x - μ, S⁻¹.toEuclideanLin.toContinuousLinearMap (x - μ)⟫ / 2) := by
    ext x
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    rfl
  rw [heq]
  fun_prop

private lemma isProbDensity_multivariateGaussianPDFReal {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    IsProbDensity (TauCeti.Probability.multivariateGaussianPDFReal μ S) := by
  have hmeas := TauCeti.Probability.measurable_multivariateGaussianPDFReal μ S
  have hnn := TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ S
  have huniv : (ProbabilityTheory.multivariateGaussian μ S) univ = 1 := measure_univ
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ,
    withDensity_apply _ .univ, Measure.restrict_univ] at huniv
  have hlin : ∫⁻ x, ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal μ S x) = 1 := by
    simpa [TauCeti.Probability.multivariateGaussianPDF_def] using huniv
  have hint : Integrable (TauCeti.Probability.multivariateGaussianPDFReal μ S) volume :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable (ae_of_all _ hnn)).1
      (hlin.symm ▸ ENNReal.one_ne_top)
  have h1 := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)
  rw [hlin] at h1
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_ofReal (integral_nonneg hnn), ENNReal.toReal_one] at h2
  exact ⟨hmeas, hnn, h2⟩

/-- Every density in `gmmClass d` is strictly positive everywhere on $\mathbb{R}^d$. -/
theorem pos_of_mem_gmmClass {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : g ∈ gmmClass d) (x : EuclideanSpace ℝ (Fin d)) : 0 < g x := by
  obtain ⟨m, w, μ, S, hw_nn, hw_sum, hS, hg_eq⟩ := hg
  rw [hg_eq x]
  have hex : ∃ j : Fin m, 0 < w j := by
    by_contra! hle
    have hzero : ∑ j, w j = 0 := Finset.sum_eq_zero fun j _ ↦ le_antisymm (hle j) (hw_nn j)
    linarith
  obtain ⟨j₀, hj₀⟩ := hex
  refine lt_of_lt_of_le (mul_pos hj₀
    (TauCeti.Probability.multivariateGaussianPDFReal_pos (hS j₀).det_pos (μ j₀) x)) ?_
  exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw_nn j)
    (TauCeti.Probability.multivariateGaussianPDFReal_nonneg (μ j) (S j) x)) (Finset.mem_univ j₀)

/-- Every density in `gmmClass d` is continuous on $\mathbb{R}^d$. -/
theorem continuous_of_mem_gmmClass {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : g ∈ gmmClass d) : Continuous g := by
  obtain ⟨m, w, μ, S, -, -, -, hg_eq⟩ := hg
  have hcont : ∀ j : Fin m,
      Continuous fun x ↦ w j * TauCeti.Probability.multivariateGaussianPDFReal (μ j) (S j) x :=
    fun j ↦ continuous_const.mul (continuous_multivariateGaussianPDFReal (μ j) (S j))
  rw [funext hg_eq]
  fun_prop

/-- Every density in `gmmClass d` is measurable on $\mathbb{R}^d$. -/
theorem measurable_of_mem_gmmClass {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : g ∈ gmmClass d) : Measurable g :=
  (continuous_of_mem_gmmClass hg).measurable

/-- Every element of `gmmClass d` is a valid probability density (`IsProbDensity`). -/
theorem isProbDensity_of_mem_gmmClass {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : g ∈ gmmClass d) : IsProbDensity g := by
  refine ⟨measurable_of_mem_gmmClass hg, fun x ↦ (pos_of_mem_gmmClass hg x).le, ?_⟩
  obtain ⟨m, w, μ, S, -, hw_sum, hS, hg_eq⟩ := hg
  rw [funext hg_eq, integral_finsetSum Finset.univ
    (fun j _ ↦ (isProbDensity_multivariateGaussianPDFReal (μ j) (hS j)).integrable.const_mul _)]
  simp_rw [integral_const_mul,
    (isProbDensity_multivariateGaussianPDFReal _ (hS _)).integral_eq_one, mul_one, hw_sum]

/-- Convex combinations of two finite Gaussian mixtures belong to `gmmClass d`. -/
theorem convex_comb_mem_gmmClass {d : ℕ} {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg₁ : g₁ ∈ gmmClass d) (hg₂ : g₂ ∈ gmmClass d)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (fun x ↦ a * g₁ x + b * g₂ x) ∈ gmmClass d := by
  obtain ⟨m₁, w₁, μ₁, S₁, hw₁_nn, hw₁_sum, hS₁, hg₁_eq⟩ := hg₁
  obtain ⟨m₂, w₂, μ₂, S₂, hw₂_nn, hw₂_sum, hS₂, hg₂_eq⟩ := hg₂
  let e : Fin m₁ ⊕ Fin m₂ ≃ Fin (m₁ + m₂) := finSumFinEquiv
  refine ⟨m₁ + m₂,
    fun k ↦ Sum.elim (fun j ↦ a * w₁ j) (fun j ↦ b * w₂ j) (e.symm k),
    fun k ↦ Sum.elim μ₁ μ₂ (e.symm k),
    fun k ↦ Sum.elim S₁ S₂ (e.symm k),
    fun k ↦ ?_, ?_, fun k ↦ ?_, fun x ↦ ?_⟩
  · change 0 ≤ Sum.elim (fun j ↦ a * w₁ j) (fun j ↦ b * w₂ j) (e.symm k)
    rcases e.symm k with j | j
    · exact mul_nonneg ha (hw₁_nn j)
    · exact mul_nonneg hb (hw₂_nn j)
  · rw [← Equiv.sum_comp e]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      ← Finset.mul_sum, hw₁_sum, hw₂_sum, mul_one, hab]
  · change (Sum.elim S₁ S₂ (e.symm k)).PosDef
    rcases e.symm k with j | j
    · exact hS₁ j
    · exact hS₂ j
  · rw [← Equiv.sum_comp e]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hg₁_eq x, hg₂_eq x]

/-- Finite convex combinations of elements of `gmmClass d` belong to `gmmClass d`. -/
theorem finset_sum_mem_gmmClass {d : ℕ} {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    {g : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (ha_nn : ∀ i ∈ s, 0 ≤ a i) (ha_sum : ∑ i ∈ s, a i = 1)
    (hg : ∀ i ∈ s, g i ∈ gmmClass d) :
    (fun x ↦ ∑ i ∈ s, a i * g i x) ∈ gmmClass d := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => simp at ha_sum
  | insert i₀ J hi₀ ih =>
    rw [Finset.sum_insert hi₀] at ha_sum
    have ha₀ : 0 ≤ a i₀ := ha_nn i₀ (Finset.mem_insert_self i₀ J)
    have hg₀ : g i₀ ∈ gmmClass d := hg i₀ (Finset.mem_insert_self i₀ J)
    set t : ℝ := ∑ j ∈ J, a j
    have ht_nn : 0 ≤ t := Finset.sum_nonneg fun j hj ↦ ha_nn j (Finset.mem_insert_of_mem hj)
    rcases ht_nn.eq_or_lt with ht0 | ht_pos
    · have haJ : ∀ j ∈ J, a j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ ha_nn j (Finset.mem_insert_of_mem hj)).1
          ht0.symm
      have heq : (fun x ↦ ∑ i ∈ insert i₀ J, a i * g i x) = g i₀ := by
        ext x
        rw [Finset.sum_insert hi₀, show a i₀ = 1 by linarith, one_mul,
          Finset.sum_eq_zero fun j hj ↦ by simp [haJ j hj], add_zero]
      rwa [heq]
    · let a' : ι → ℝ := fun j ↦ a j / t
      have hJ_mem := ih (fun j hj ↦ div_nonneg (ha_nn j (Finset.mem_insert_of_mem hj)) ht_pos.le)
        (by rw [← Finset.sum_div, div_self ht_pos.ne'])
        (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
      have hcomb := convex_comb_mem_gmmClass hg₀ hJ_mem ha₀ ht_pos.le ha_sum
      have heq : (fun x ↦ a i₀ * g i₀ x + t * ∑ j ∈ J, a' j * g j x) =
          fun x ↦ ∑ i ∈ insert i₀ J, a i * g i x := by
        ext x
        rw [Finset.sum_insert hi₀, Finset.mul_sum]
        exact congrArg (a i₀ * g i₀ x + ·) (Finset.sum_congr rfl fun j _ ↦ by
          rw [← mul_assoc, mul_div_cancel₀ _ ht_pos.ne'])
      rwa [← heq]

/-! ### Axis-aligned cube geometry on Euclidean space -/

/-- The closed axis-aligned cube $\prod_{i=1}^d [a_i, a_i + r]$ in $\mathbb{R}^d$ with lower
corner $a$ and side length $r$. -/
def closedCube {d : ℕ} (a : Fin d → ℝ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Icc (a i) (a i + r)}

theorem closedCube_def {d : ℕ} (a : Fin d → ℝ) (r : ℝ) :
    closedCube a r = {x | ∀ i, x i ∈ Set.Icc (a i) (a i + r)} := by rfl

@[simp, grind =]
theorem mem_closedCube_iff {d : ℕ} {a : Fin d → ℝ} {r : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedCube a r ↔ ∀ i, x i ∈ Set.Icc (a i) (a i + r) := by rfl

private lemma closedCube_eq_preimage_pi {d : ℕ} (a : Fin d → ℝ) (r : ℝ) :
    closedCube a r =
      (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)) ⁻¹'
        (Set.univ.pi fun i : Fin d ↦ Set.Icc (a i) (a i + r)) := by
  ext x; simp only [closedCube_def, mem_preimage, mem_univ_pi, mem_ofPred_eq]; rfl

/-- Every closed axis-aligned cube `closedCube a r` is compact. -/
theorem isCompact_closedCube {d : ℕ} (a : Fin d → ℝ) (r : ℝ) :
    IsCompact (closedCube a r) := by
  rw [closedCube_eq_preimage_pi, ← Homeomorph.image_symm]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).symm.continuous

/-- Every closed axis-aligned cube `closedCube a r` is closed. -/
theorem isClosed_closedCube {d : ℕ} (a : Fin d → ℝ) (r : ℝ) :
    IsClosed (closedCube a r) := (isCompact_closedCube a r).isClosed

/-- Every closed axis-aligned cube `closedCube a r` is Borel measurable. -/
theorem measurableSet_closedCube {d : ℕ} (a : Fin d → ℝ) (r : ℝ) :
    MeasurableSet (closedCube a r) := (isClosed_closedCube a r).measurableSet

/-- For $r \ge 0$, `closedCube a r` is nonempty. -/
theorem nonempty_closedCube {d : ℕ} (a : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (closedCube a r).Nonempty :=
  ⟨WithLp.toLp 2 a, fun _ ↦ ⟨le_rfl, le_add_of_nonneg_right hr⟩⟩

/-- Every closed axis-aligned cube `closedCube a r` is convex. -/
theorem convex_closedCube {d : ℕ} (a : Fin d → ℝ) (r : ℝ) :
    Convex ℝ (closedCube a r) := by
  intro x hx y hy u v hu hv huv i
  rcases mem_closedCube_iff.1 hx i with ⟨hx1, hx2⟩
  rcases mem_closedCube_iff.1 hy i with ⟨hy1, hy2⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Icc]
  have h1 : (u + v) * a i ≤ u * x i + v * y i := by
    linarith [mul_le_mul_of_nonneg_left hx1 hu, mul_le_mul_of_nonneg_left hy1 hv]
  have h2 : u * x i + v * y i ≤ (u + v) * (a i + r) := by
    linarith [mul_le_mul_of_nonneg_left hx2 hu, mul_le_mul_of_nonneg_left hy2 hv]
  rw [huv, one_mul] at h1 h2
  exact ⟨h1, h2⟩

/-- Lebesgue volume of a closed cube of side length $r \ge 0$ in $\mathbb{R}^d$ equals $r^d$. -/
theorem volume_closedCube {d : ℕ} (a : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedCube a r) = ENNReal.ofReal (r ^ d) := by
  have hpre : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' closedCube a r =
      Set.univ.pi fun i : Fin d ↦ Set.Icc (a i) (a i + r) := by
    ext x; simp only [closedCube_def, mem_preimage, mem_univ_pi, mem_ofPred_eq]
  rw [← (PiLp.volume_preserving_toLp (Fin d)).map_eq,
    Measure.map_apply (PiLp.volume_preserving_toLp (Fin d)).measurable
      (measurableSet_closedCube a r), hpre, volume_pi_pi]
  simp only [Real.volume_Icc, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.ofReal_pow hr]

/-- The interior of `closedCube a r` is the open cube $\prod_{i=1}^d (a_i, a_i + r)$. -/
theorem interior_closedCube {d : ℕ} (a : Fin d → ℝ) (r : ℝ) :
    interior (closedCube a r) = {x | ∀ i, x i ∈ Set.Ioo (a i) (a i + r)} := by
  rw [closedCube_eq_preimage_pi, ← (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).preimage_interior,
    interior_pi_set Set.finite_univ]
  ext x; simp only [mem_preimage, mem_univ_pi, mem_ofPred_eq, interior_Icc]; rfl

/-- For $r > 0$, the closure of the open cube $\prod_{i=1}^d (a_i, a_i + r)$ is `closedCube a r`. -/
theorem closure_openCube {d : ℕ} (a : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    closure {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ioo (a i) (a i + r)} =
      closedCube a r := by
  have hopen : {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ioo (a i) (a i + r)} =
      (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)) ⁻¹'
        (Set.univ.pi fun i : Fin d ↦ Set.Ioo (a i) (a i + r)) := by
    ext x; simp only [mem_preimage, mem_univ_pi, mem_ofPred_eq]; rfl
  rw [hopen, ← (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).preimage_closure,
    closure_pi_set, closedCube_eq_preimage_pi]
  congr 1; ext y; simp only [mem_univ_pi]
  exact forall_congr' fun i ↦ by rw [closure_Ioo (ne_of_lt (lt_add_of_pos_right (a i) hr))]

/-- A set $C \subseteq \mathbb{R}^d$ is a closed axis-aligned cube of side length $r$ if $r > 0$
and $C = \mathrm{closedCube}(a, r)$ for some lower corner $a \in \mathbb{R}^d$. -/
def IsClosedCube {d : ℕ} (r : ℝ) (C : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  0 < r ∧ ∃ a : Fin d → ℝ, C = closedCube a r

theorem isClosedCube_def {d : ℕ} (r : ℝ) (C : Set (EuclideanSpace ℝ (Fin d))) :
    IsClosedCube r C ↔ 0 < r ∧ ∃ a : Fin d → ℝ, C = closedCube a r := by rfl

/-- The side length of a closed cube is strictly positive. -/
theorem IsClosedCube.pos {d : ℕ} {r : ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : IsClosedCube r C) : 0 < r := hC.1

/-- Every `IsClosedCube` is compact. -/
theorem IsClosedCube.isCompact {d : ℕ} {r : ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : IsClosedCube r C) : IsCompact C := by
  obtain ⟨_, a, rfl⟩ := hC
  exact isCompact_closedCube a r

/-- Every `IsClosedCube` is closed. -/
theorem IsClosedCube.isClosed {d : ℕ} {r : ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : IsClosedCube r C) : IsClosed C := hC.isCompact.isClosed

/-- Every `IsClosedCube` is Borel measurable. -/
theorem IsClosedCube.measurableSet {d : ℕ} {r : ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : IsClosedCube r C) : MeasurableSet C := hC.isClosed.measurableSet

/-- Lebesgue volume of an `IsClosedCube r C` in $\mathbb{R}^d$ equals $r^d$. -/
theorem IsClosedCube.volume_eq {d : ℕ} {r : ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : IsClosedCube r C) : volume C = ENNReal.ofReal (r ^ d) := by
  obtain ⟨hr, a, rfl⟩ := hC
  exact volume_closedCube a hr.le

/-- Every `IsClosedCube` is connected. -/
theorem IsClosedCube.isConnected {d : ℕ} {r : ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : IsClosedCube r C) : IsConnected C := by
  obtain ⟨hr, a, rfl⟩ := hC
  exact (convex_closedCube a r).isConnected (nonempty_closedCube a hr.le)

/-- A set $Q \subseteq \mathbb{R}^d$ is a closed axis-aligned cube of side length $r > 0$ having
$y$ as one of its vertices. -/
def IsAnchoredCube {d : ℕ} (r : ℝ) (y : EuclideanSpace ℝ (Fin d))
    (Q : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  0 < r ∧ ∃ s : Fin d → Bool, Q = closedCube (fun i ↦ if s i then y i else y i - r) r

theorem isAnchoredCube_def {d : ℕ} (r : ℝ) (y : EuclideanSpace ℝ (Fin d))
    (Q : Set (EuclideanSpace ℝ (Fin d))) :
    IsAnchoredCube r y Q ↔
      0 < r ∧ ∃ s : Fin d → Bool, Q = closedCube (fun i ↦ if s i then y i else y i - r) r := by
  rfl

/-- Every anchored cube of side length $r$ is a closed cube of side length $r$. -/
theorem IsAnchoredCube.isClosedCube {d : ℕ} {r : ℝ} {y : EuclideanSpace ℝ (Fin d)}
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsAnchoredCube r y Q) :
    IsClosedCube r Q := by
  obtain ⟨hr, s, rfl⟩ := hQ
  exact ⟨hr, _, rfl⟩

/-- The anchor vertex $y$ belongs to any cube $Q$ anchored at $y$. -/
theorem IsAnchoredCube.mem_self {d : ℕ} {r : ℝ} {y : EuclideanSpace ℝ (Fin d)}
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsAnchoredCube r y Q) :
    y ∈ Q := by
  obtain ⟨hr, s, rfl⟩ := hQ
  intro i
  change (if s i then y i else y i - r) ≤ y i ∧ y i ≤ (if s i then y i else y i - r) + r
  split_ifs <;> exact ⟨by linarith, by linarith⟩

/-- Lebesgue volume of an anchored cube of side length $r$ equals $r^d$. -/
theorem IsAnchoredCube.volume_eq {d : ℕ} {r : ℝ} {y : EuclideanSpace ℝ (Fin d)}
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsAnchoredCube r y Q) :
    volume Q = ENNReal.ofReal (r ^ d) :=
  hQ.isClosedCube.volume_eq

/-- A set $A \subseteq \mathbb{R}^d$ is a partition cube of side length $h > 0$ if it lies between
an open axis-aligned cube $\prod_i (a_i, a_i + h)$ and its closure $\prod_i [a_i, a_i + h]$,
allowing arbitrary boundary endpoint conventions for disjoint partitions. -/
def IsPartitionCube {d : ℕ} (h : ℝ) (A : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  0 < h ∧ ∃ a : Fin d → ℝ,
    {x | ∀ i, x i ∈ Set.Ioo (a i) (a i + h)} ⊆ A ∧ A ⊆ closedCube a h

theorem isPartitionCube_def {d : ℕ} (h : ℝ) (A : Set (EuclideanSpace ℝ (Fin d))) :
    IsPartitionCube h A ↔
      0 < h ∧ ∃ a : Fin d → ℝ,
        {x | ∀ i, x i ∈ Set.Ioo (a i) (a i + h)} ⊆ A ∧ A ⊆ closedCube a h := by
  rfl

/-- For a partition cube $A$ of side length $h$, there exists a lower corner $a$ such that the
interior of $A$ is the open cube $\prod_i (a_i, a_i + h)$ and its closure is `closedCube a h`. -/
theorem IsPartitionCube.interior_eq {d : ℕ} {h : ℝ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsPartitionCube h A) :
    ∃ a : Fin d → ℝ, interior A = {x | ∀ i, x i ∈ Set.Ioo (a i) (a i + h)} ∧
      closure A = closedCube a h := by
  obtain ⟨hh, a, hsub1, hsub2⟩ := hA
  refine ⟨a, Subset.antisymm ((interior_mono hsub2).trans_eq (interior_closedCube a h)) ?_,
    Subset.antisymm ((closure_mono hsub2).trans_eq (isClosed_closedCube a h).closure_eq)
      ((closure_openCube a hh).symm.trans_subset (closure_mono hsub1))⟩
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ioo (a i) (a i + h)} :=
    interior_closedCube a h ▸ isOpen_interior
  exact hopen.subset_interior_iff.2 hsub1

/-- The closure of a partition cube of side length $h$ is a closed cube of side length $h$. -/
theorem IsPartitionCube.closure_eq {d : ℕ} {h : ℝ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsPartitionCube h A) : IsClosedCube h (closure A) := by
  obtain ⟨a, -, hcl⟩ := hA.interior_eq
  exact ⟨hA.1, a, hcl⟩

/-- A finite family $(A_j)_{j=1}^m$ of partition cubes of common side length $h > 0$ is adjacent if
their interiors are pairwise disjoint and, whenever $m > 0$, the union of their closures is
connected. -/
def IsAdjacentCubeFamily {d : ℕ} (h : ℝ) {m : ℕ}
    (A : Fin m → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ j, IsPartitionCube h (A j)) ∧
    Pairwise (fun i j ↦ Disjoint (interior (A i)) (interior (A j))) ∧
    (0 < m → IsConnected (⋃ j, closure (A j)))

theorem isAdjacentCubeFamily_def {d : ℕ} (h : ℝ) {m : ℕ}
    (A : Fin m → Set (EuclideanSpace ℝ (Fin d))) :
    IsAdjacentCubeFamily h A ↔
      (∀ j, IsPartitionCube h (A j)) ∧
        Pairwise (fun i j ↦ Disjoint (interior (A i)) (interior (A j))) ∧
        (0 < m → IsConnected (⋃ j, closure (A j))) := by
  rfl

/-! ### Nonnegative uniform integrability and auxiliary inequalities -/

/-- Uniform integrability of a sequence $(X_m)_{m \in \mathbb{N}}$ of measurable nonnegative random
variables on $(\Omega, \mathcal{F}, \mu)$:
$\lim_{M \to \infty} \sup_{m \in \mathbb{N}} \int_{\{X_m > M\}} X_m\,\mathrm{d}\mu = 0$. -/
def IsUniformlyIntegrableNonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → ℝ) : Prop :=
  (∀ m, Measurable (X m)) ∧ (∀ m ω, 0 ≤ X m ω) ∧
    Filter.Tendsto
      (fun M : ℝ ↦ ⨆ m : ℕ, ∫⁻ ω in {ω | M < X m ω}, ENNReal.ofReal (X m ω) ∂μ)
      Filter.atTop (nhds 0)

theorem isUniformlyIntegrableNonneg_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → ℝ) :
    IsUniformlyIntegrableNonneg μ X ↔
      (∀ m, Measurable (X m)) ∧ (∀ m ω, 0 ≤ X m ω) ∧
        Filter.Tendsto
          (fun M : ℝ ↦ ⨆ m : ℕ, ∫⁻ ω in {ω | M < X m ω}, ENNReal.ofReal (X m ω) ∂μ)
          Filter.atTop (nhds 0) := by
  rfl

private lemma eLpNorm_one_indicator_eq_setLIntegral_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → ℝ} (hY_meas : Measurable Y) (hY_nn : ∀ ω, 0 ≤ Y ω)
    {s : Set Ω} (hs : MeasurableSet s) :
    eLpNorm (s.indicator Y) 1 μ = ∫⁻ ω in s, ENNReal.ofReal (Y ω) ∂μ := by
  rw [eLpNorm_one_eq_lintegral_eNorm (hY_meas.indicator hs).aestronglyMeasurable,
    ← lintegral_indicator hs]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : ω ∈ s <;> simp [hω, Real.eNorm_of_nonneg (hY_nn ω)]

/-- On a finite measure space, a sequence of measurable nonnegative functions satisfies
`IsUniformlyIntegrableNonneg μ X` iff it satisfies Mathlib's `UniformIntegrable X 1 μ`. -/
theorem isUniformlyIntegrableNonneg_iff_uniformIntegrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ m, Measurable (X m)) (hnn : ∀ m ω, 0 ≤ X m ω) :
    IsUniformlyIntegrableNonneg μ X ↔ UniformIntegrable X 1 μ := by
  rw [isUniformlyIntegrableNonneg_def, uniformIntegrable_iff le_rfl ENNReal.one_ne_top]
  refine ⟨fun ⟨_, _, htend⟩ ↦ ⟨fun m ↦ (hmeas m).aestronglyMeasurable, fun ε hε ↦ ?_⟩,
    fun ⟨_, hspec⟩ ↦ ⟨hmeas, hnn, ?_⟩⟩
  · rw [ENNReal.tendsto_nhds_zero] at htend
    obtain ⟨M, hM⟩ := eventually_atTop.1 (htend ε hε)
    let C : ℝ≥0 := ⟨max M 0 + 1, by positivity⟩
    refine ⟨C, fun m ↦ ?_⟩
    have hset : MeasurableSet {ω | C ≤ ‖X m ω‖₊} :=
      measurableSet_le measurable_const (hmeas m).nnNorm
    rw [eLpNorm_one_indicator_eq_setLIntegral_of_nonneg (hmeas m) (hnn m) hset]
    have hsub : {ω | C ≤ ‖X m ω‖₊} ⊆ {ω | max M 0 < X m ω} := fun ω hω ↦ by
      rw [mem_ofPred_eq, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg (hnn m ω)] at hω
      change max M 0 + 1 ≤ X m ω at hω
      rw [mem_ofPred_eq]
      linarith
    exact (lintegral_mono_set hsub).trans ((le_iSup _ m).trans (hM (max M 0) (le_max_left M 0)))
  · rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨C, hC⟩ := hspec ε hε
    refine eventually_atTop.2 ⟨(C : ℝ), fun M hM ↦ iSup_le fun m ↦ ?_⟩
    have hset : MeasurableSet {ω | C ≤ ‖X m ω‖₊} :=
      measurableSet_le measurable_const (hmeas m).nnNorm
    have hsub : {ω | M < X m ω} ⊆ {ω | C ≤ ‖X m ω‖₊} := fun ω hω ↦ by
      rw [mem_ofPred_eq, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg (hnn m ω)]
      rw [mem_ofPred_eq] at hω
      linarith
    refine (lintegral_mono_set hsub).trans ?_
    rw [← eLpNorm_one_indicator_eq_setLIntegral_of_nonneg (hmeas m) (hnn m) hset]
    exact hC m

/-- Every member of a uniformly integrable nonnegative family on a finite measure space is Bochner
integrable. -/
theorem IsUniformlyIntegrableNonneg.integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ}
    (hUI : IsUniformlyIntegrableNonneg μ X) (m : ℕ) :
    Integrable (X m) μ :=
  memLp_one_iff_integrable.1
    (((isUniformlyIntegrableNonneg_iff_uniformIntegrable hUI.1 hUI.2.1).1 hUI).memLp m)

/-- If a sequence of measurable nonnegative integrable functions on a finite measure space has
integrals converging to $0$, then it is uniformly integrable. -/
theorem isUniformlyIntegrableNonneg_of_tendsto_integral_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ m, Measurable (X m)) (hnn : ∀ m ω, 0 ≤ X m ω)
    (hint : ∀ m, Integrable (X m) μ)
    (htend : Tendsto (fun m ↦ ∫ ω, X m ω ∂μ) atTop (nhds 0)) :
    IsUniformlyIntegrableNonneg μ X := by
  rw [isUniformlyIntegrableNonneg_iff_uniformIntegrable hmeas hnn]
  have hmem : ∀ m, MemLp (X m) 1 μ := fun m ↦ memLp_one_iff_integrable.2 (hint m)
  have heLp : Tendsto (fun m ↦ eLpNorm (X m) 1 μ) atTop (nhds 0) := by
    have heq : (fun m ↦ eLpNorm (X m) 1 μ) = fun m ↦ ENNReal.ofReal (∫ ω, X m ω ∂μ) := by
      ext m
      rw [eLpNorm_one_eq_lintegral_eNorm (hmeas m).aestronglyMeasurable,
        ofReal_integral_eq_lintegral_ofReal (hint m) (ae_of_all _ (hnn m))]
      exact lintegral_congr fun ω ↦ Real.eNorm_of_nonneg (hnn m ω)
    rw [heq, ← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp htend
  have hunif : UnifIntegrable X 1 μ :=
    unifIntegrable_of_tendsto_Lp_zero le_rfl ENNReal.one_ne_top hmem heLp
  rw [ENNReal.tendsto_atTop_zero] at heLp
  obtain ⟨N, hN⟩ := heLp 1 zero_lt_one
  obtain ⟨_, hfin_bdd⟩ := uniformIntegrable_finite (f := fun j : Fin N ↦ X j)
    le_rfl ENNReal.one_ne_top (fun j ↦ hmem j)
  refine ⟨hunif, (iSup_le fun m ↦ ?_).trans_lt (max_lt hfin_bdd ENNReal.one_lt_top)⟩
  by_cases hm : m < N
  · exact (le_iSup (fun j : Fin N ↦ eLpNorm (X ↑j) 1 μ) ⟨m, hm⟩).trans (le_max_left _ _)
  · exact (hN m (not_lt.1 hm)).trans (le_max_right _ _)

/-- Dominated uniform integrability: if $0 \le X_m \le G$ almost everywhere for an integrable
envelope $G$ on a finite measure space, then $(X_m)$ is uniformly integrable. -/
theorem isUniformlyIntegrableNonneg_of_dominated {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ} {G : Ω → ℝ}
    (hmeas : ∀ m, Measurable (X m)) (hnn : ∀ m ω, 0 ≤ X m ω)
    (hG : Integrable G μ) (hdom : ∀ m, ∀ᵐ ω ∂μ, X m ω ≤ G ω) :
    IsUniformlyIntegrableNonneg μ X := by
  rw [isUniformlyIntegrableNonneg_iff_uniformIntegrable hmeas hnn]
  obtain ⟨hunifG, hG_bdd⟩ :=
    uniformIntegrable_const (ι := ℕ) le_rfl ENNReal.one_ne_top (memLp_one_iff_integrable.2 hG)
  have hnorm_le : ∀ m, (fun ω ↦ ‖X m ω‖ₑ) ≤ᵐ[μ] fun ω ↦ ‖G ω‖ₑ := fun m ↦ by
    filter_upwards [hdom m] with ω hω
    rw [Real.eNorm_of_nonneg (hnn m ω), Real.eNorm_of_nonneg ((hnn m ω).trans hω)]
    exact ENNReal.ofReal_le_ofReal hω
  exact ⟨hunifG.ae_mono (fun m ↦ (hmeas m).aestronglyMeasurable) hnorm_le,
    (iSup_le fun m ↦ (eLpNorm_mono_eNorm_ae (hmeas m).aestronglyMeasurable (hnorm_le m)).trans
      (le_iSup (fun _ : ℕ ↦ eLpNorm G 1 μ) m)).trans_lt hG_bdd⟩

/-- **Vitali convergence theorem** for nonnegative random variables on a probability space: if
$(X_n)_{n \in \mathbb{N}}$ is uniformly integrable and converges almost surely to $0$, then
$\int_\Omega X_n\,\mathrm{d}P \to 0$. -/
theorem vitali_convergence_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hUI : IsUniformlyIntegrableNonneg P X)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (nhds 0)) :
    Tendsto (fun n ↦ ∫ ω, X n ω ∂P) atTop (nhds 0) := by
  have hui := (isUniformlyIntegrableNonneg_iff_uniformIntegrable hUI.1 hUI.2.1).1 hUI
  have hlp := tendsto_Lp_finite_of_tendsto_ae (p := 1) le_rfl ENNReal.one_ne_top
    (fun n ↦ (hUI.1 n).aestronglyMeasurable) MemLp.zero hui.unifIntegrable hae
  have heq : (fun n ↦ ∫ ω, X n ω ∂P) = fun n ↦ (eLpNorm (X n - 0) 1 P).toReal := funext fun n ↦ by
    rw [sub_zero, eLpNorm_one_eq_lintegral_eNorm (hUI.1 n).aestronglyMeasurable,
      show ∫⁻ ω, ‖X n ω‖ₑ ∂P = ENNReal.ofReal (∫ ω, X n ω ∂P) from
        (lintegral_congr fun ω ↦ Real.eNorm_of_nonneg (hUI.2.1 n ω)).trans
          (ofReal_integral_eq_lintegral_ofReal (hUI.integrable n) (ae_of_all _ (hUI.2.1 n))).symm,
      ENNReal.toReal_ofReal (integral_nonneg (hUI.2.1 n))]
  rw [heq, ← ENNReal.toReal_zero]
  exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlp

/-- **Log-sum inequality**: for $L > 0$, $a_i \ge 0$, and $b_i > 0$ ($1 \le i \le L$),
$\bigl(\sum_{i=1}^L a_i\bigr) \log\bigl((\sum_{i=1}^L a_i) / \sum_{i=1}^L b_i\bigr) \le
\sum_{i=1}^L a_i \log(a_i / b_i)$, with $0 \log 0 = 0$. -/
theorem log_sum_inequality {L : ℕ} (hL : 0 < L) {a b : Fin L → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) :
    (∑ i, a i) * Real.log ((∑ i, a i) / ∑ i, b i) ≤ ∑ i, a i * Real.log (a i / b i) :=
  InformationTheory.sum_mul_log_div_le ⟨⟨0, hL⟩, Finset.mem_univ _⟩
    (fun i _ ↦ ha i) (fun i _ ↦ hb i)

/-- Extended-real exponential $e^t \in [0, \infty]$ for $t \in [0, \infty]$, mapping $\infty \mapsto
\infty$ and finite $t \mapsto e^t$. -/
noncomputable def ennrealExp (t : ℝ≥0∞) : ℝ≥0∞ :=
  if t = ⊤ then ⊤ else ENNReal.ofReal (Real.exp t.toReal)

theorem ennrealExp_def (t : ℝ≥0∞) :
    ennrealExp t = if t = ⊤ then ⊤ else ENNReal.ofReal (Real.exp t.toReal) := by rfl

@[simp, grind =]
theorem ennrealExp_top : ennrealExp ⊤ = ⊤ := by simp [ennrealExp_def]

@[simp]
theorem ennrealExp_ofReal {r : ℝ} (hr : 0 ≤ r) :
    ennrealExp (ENNReal.ofReal r) = ENNReal.ofReal (Real.exp r) := by
  rw [ennrealExp_def, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr]

/-- For every $t \in [0, \infty]$, $1 \le \mathrm{ennrealExp}(t)$. -/
theorem one_le_ennrealExp (t : ℝ≥0∞) : 1 ≤ ennrealExp t := by
  rw [ennrealExp_def]; split_ifs
  exacts [le_top,
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (Real.one_le_exp ENNReal.toReal_nonneg)]

/-- Measurability of `ennrealExp`. -/
@[fun_prop]
theorem measurable_ennrealExp : Measurable ennrealExp :=
  Measurable.ite (measurableSet_singleton ⊤) measurable_const
    (Real.continuous_exp.measurable.comp ENNReal.measurable_toReal).ennreal_ofReal

/-- **Variational entropy inequality** for extended-nonnegative measurable functions: if $f$ and $g$
are probability densities on $\mathbb{R}^d$, $\varphi : \mathbb{R}^d \to [0, \infty]$ is
measurable, and $Z_\varphi = \int e^{\varphi(x)} g(x)\,\mathrm{d}x < \infty$, then
$\int \varphi\,\mathrm{d}F \le \mathrm{KL}(f \Vert g) + \log Z_\varphi$. -/
theorem variational_entropy_inequality {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsProbDensity f) (hg : IsProbDensity g)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hφ : Measurable φ)
    (hZ : ∫⁻ x, ennrealExp (φ x) * ENNReal.ofReal (g x) < ⊤) :
    ∫⁻ x, φ x ∂densityMeasure f ≤
      densityKL f g +
        ENNReal.ofReal (Real.log (∫⁻ x, ennrealExp (φ x) * ENNReal.ofReal (g x)).toReal) := by
  have hprob_f := hf.isProbabilityMeasure_densityMeasure
  have hprob_g := hg.isProbabilityMeasure_densityMeasure
  by_cases hkl : densityKL f g = ⊤
  · simp [hkl]
  have hac : densityMeasure f ≪ densityMeasure g :=
    (klDiv_ne_top_iff.1 (by rwa [← densityKL_def])).1
  set Z : ℝ≥0∞ := ∫⁻ x, ennrealExp (φ x) * ENNReal.ofReal (g x)
  have hZg_eq : Z = ∫⁻ x, ennrealExp (φ x) ∂densityMeasure g :=
    (lintegral_congr fun _ ↦ mul_comm _ _).trans (lintegral_densityMeasure hg.measurable _).symm
  have hZ_ge_one : 1 ≤ Z := by
    rw [hZg_eq, ← measure_univ (μ := densityMeasure g), ← lintegral_one]
    exact lintegral_mono fun x ↦ one_le_ennrealExp (φ x)
  have hlogZ_nn : 0 ≤ Real.log Z.toReal :=
    Real.log_nonneg (ENNReal.toReal_one ▸ ENNReal.toReal_mono hZ.ne hZ_ge_one)
  have hφ_ne_top_f : ∀ᵐ x ∂densityMeasure f, φ x ≠ ⊤ :=
    hac.ae_le <| (ae_lt_top (measurable_ennrealExp.comp hφ) (hZg_eq ▸ hZ).ne).mono
      fun _ hx htop ↦ hx.ne (by simp [htop])
  let φn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦
    if φ x = ⊤ then 0 else min (φ x).toReal n
  have hφn_meas : ∀ n, Measurable (φn n) := fun n ↦
    Measurable.ite (hφ (measurableSet_singleton ⊤)) measurable_const
      (hφ.ennreal_toReal.min measurable_const)
  have hφn_nn : ∀ n x, 0 ≤ φn n x := fun n x ↦ by
    dsimp [φn]; split_ifs; exacts [le_rfl, le_min ENNReal.toReal_nonneg (Nat.cast_nonneg n)]
  have hφn_bdd : ∀ n x, ‖φn n x‖ ≤ n := fun n x ↦ by
    rw [Real.norm_of_nonneg (hφn_nn n x)]; dsimp [φn]; split_ifs
    exacts [Nat.cast_nonneg n, min_le_right _ _]
  have hstep : ∀ n, ∫⁻ x, ENNReal.ofReal (φn n x) ∂densityMeasure f ≤
      densityKL f g + ENNReal.ofReal (Real.log Z.toReal) := fun n ↦ by
    have hint_f : Integrable (φn n) (densityMeasure f) :=
      .of_bound (hφn_meas n).aestronglyMeasurable n (ae_of_all _ (hφn_bdd n))
    have hint_exp_g : Integrable (fun x ↦ Real.exp (φn n x)) (densityMeasure g) :=
      .of_bound (hφn_meas n).exp.aestronglyMeasurable (Real.exp n) <| ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2 ((le_abs_self _).trans (by simpa using hφn_bdd n x))
    have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
      (μ := densityMeasure f) (ν := densityMeasure g) hint_f hint_exp_g
    have hZn_le_Z : ∫ x, Real.exp (φn n x) ∂densityMeasure g ≤ Z.toReal := by
      refine (ENNReal.ofReal_le_iff_le_toReal hZ.ne).1 ?_
      rw [ofReal_integral_eq_lintegral_ofReal hint_exp_g (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
        hZg_eq]
      refine lintegral_mono fun x ↦ ?_
      dsimp [φn]; split_ifs with htop
      · simp [htop]
      · rw [ennrealExp_def, ite_eq_right htop]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (min_le_left _ _))
    have hlog_le := Real.log_le_log (integral_exp_pos hint_exp_g) hZn_le_Z
    have h1 := (ENNReal.ofReal_le_iff_le_toReal hkl).1 hdv
    rw [← ofReal_integral_eq_lintegral_ofReal hint_f (ae_of_all _ (hφn_nn n)),
      ← ENNReal.ofReal_toReal hkl, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hlogZ_nn]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hmono : Monotone fun n x ↦ ENNReal.ofReal (φn n x) := fun m n hmn x ↦ by
    dsimp [φn]; split_ifs
    exacts [le_rfl, ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 hmn))]
  have hiSup_ae : (fun x ↦ ⨆ n, ENNReal.ofReal (φn n x)) =ᵐ[densityMeasure f] φ := by
    filter_upwards [hφ_ne_top_f] with x hx
    refine le_antisymm (iSup_le fun n ↦ ?_) ?_
    · dsimp [φn]; rw [ite_eq_right hx]
      exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (by rw [ENNReal.ofReal_toReal hx])
    · obtain ⟨N, hN⟩ := exists_nat_ge (φ x).toReal
      refine le_trans ?_ (le_iSup (fun n ↦ ENNReal.ofReal (φn n x)) N)
      dsimp [φn]; rw [ite_eq_right hx, min_eq_left hN, ENNReal.ofReal_toReal hx]
  rw [lintegral_congr_ae hiSup_ae.symm,
    lintegral_iSup (fun n ↦ (hφn_meas n).ennreal_ofReal) hmono]
  exact iSup_le hstep

/-- Real-valued corollary of the variational entropy inequality: if $f$ and $g$ are probability
densities on $\mathbb{R}^d$ with $\mathrm{KL}(f \Vert g) < \infty$, and
$\varphi : \mathbb{R}^d \to \mathbb{R}$ is measurable, nonnegative, and satisfies
$\int e^{\varphi(x)} g(x)\,\mathrm{d}x < \infty$, then $\varphi$ is integrable under
`densityMeasure f` and
$\int \varphi\,\mathrm{d}F \le \mathrm{KL}(f \Vert g) + \log \int e^{\varphi(x)} g(x)\,\mathrm{d}x$.
-/
theorem variational_entropy_inequality_real {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsProbDensity f) (hg : IsProbDensity g) (hkl : densityKL f g < ⊤)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hZ_int : Integrable (fun x ↦ Real.exp (φ x) * g x) volume) :
    Integrable φ (densityMeasure f) ∧
      ∫ x, φ x ∂densityMeasure f ≤
        (densityKL f g).toReal + Real.log (∫ x, Real.exp (φ x) * g x) := by
  let φE : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (φ x)
  have hZ_eq : ∫⁻ x, ennrealExp (φE x) * ENNReal.ofReal (g x) =
      ENNReal.ofReal (∫ x, Real.exp (φ x) * g x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hZ_int
      (ae_of_all _ fun x ↦ mul_nonneg (Real.exp_pos _).le (hg.nonneg x))]
    exact lintegral_congr fun x ↦ by
      rw [ennrealExp_ofReal (hφ_nn x), ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hvar := variational_entropy_inequality hf hg hφ_meas.ennreal_ofReal
    (hZ_eq ▸ ENNReal.ofReal_lt_top)
  have hφ_lt : ∫⁻ x, ENNReal.ofReal (φ x) ∂densityMeasure f < ⊤ :=
    hvar.trans_lt (ENNReal.add_lt_top.2 ⟨hkl, ENNReal.ofReal_lt_top⟩)
  have hφ_int : Integrable φ (densityMeasure f) :=
    (lintegral_ofReal_ne_top_iff_integrable hφ_meas.aestronglyMeasurable
      (ae_of_all _ hφ_nn)).1 hφ_lt.ne
  refine ⟨hφ_int, ?_⟩
  have hZ_ge_one : 1 ≤ ∫ x, Real.exp (φ x) * g x := by
    rw [← hg.integral_eq_one]
    exact integral_mono hg.integrable hZ_int fun x ↦ by
      nlinarith [Real.one_le_exp (hφ_nn x), hg.nonneg x]
  rw [← ofReal_integral_eq_lintegral_ofReal hφ_int (ae_of_all _ hφ_nn), hZ_eq,
    ENNReal.toReal_ofReal (zero_le_one.trans hZ_ge_one)] at hvar
  have hrhs_ne_top : densityKL f g + ENNReal.ofReal (Real.log (∫ x, Real.exp (φ x) * g x)) ≠ ⊤ :=
    (ENNReal.add_lt_top.2 ⟨hkl, ENNReal.ofReal_lt_top⟩).ne
  have hle := (ENNReal.ofReal_le_iff_le_toReal hrhs_ne_top).1 hvar
  rwa [ENNReal.toReal_add hkl.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.log_nonneg hZ_ge_one)] at hle

end Papers.arxiv_2604_10899
