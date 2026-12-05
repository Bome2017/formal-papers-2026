module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
  Rayan Chouity, Charbel Hannoun, Jihad Fahs, Ibrahim Abou-Faycal,
  "On Linear Estimators for some Stable Vectors",
  arXiv:2601.09554 (v1), https://arxiv.org/abs/2601.09554.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2601_09554/README.md for full attribution and scope. -/

public import Papers.arxiv_2601_09554.SubGaussianDefs
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Stable.Smooth

/-!
# Conditional Distributions and Residual Integrability for Sub-Gaussian Stable Vectors

This module formalizes the conditional representation (`\label{lem:condrep}`) and residual
integrability (`\label{lem:integrability}`) for sub-Gaussian symmetric `α`-stable (`SαS`) vectors
from Section IV-A of Chouity, Hannoun, Fahs, and Abou-Faycal, *On Linear Estimators for some
Stable Vectors* (`arXiv:2601.09554v1`), using standard Lean axioms.

Given a positive `(α / 2)`-stable subordinator `A ~ subordinatorMeasure α s` independent of a
bivariate centered Gaussian vector `G = (G₁, G₂) ~ multivariateGaussian 0 Σ`, we construct the
observation density `p_Y(y)` and posterior subordinator Markov kernel `subordinatorCondKernel`,
identify `condDistrib A Y P` and `condDistrib X Y P`, and prove integrability of the residual
term `√A_y * Z` and of `X` under `condDistrib X Y P y`.

## Main declarations

* `Papers.arxiv_2601_09554.integrableOn_inv_mul_subordinatorPDFReal`,
  `Papers.arxiv_2601_09554.integrableOn_inv_sqrt_mul_subordinatorPDFReal`:
  negative first and half moments of the positive `(α / 2)`-stable subordinator.
* `Papers.arxiv_2601_09554.subGaussianObsPDFReal`,
  `Papers.arxiv_2601_09554.subordinatorCondPDFReal`,
  `Papers.arxiv_2601_09554.subGaussian_bayes_subordinator_likelihood_ne_sigma1`,
  `Papers.arxiv_2601_09554.subordinatorCondMeasure`,
  `Papers.arxiv_2601_09554.subordinatorCondKernel`:
  observation marginal density, posterior density, measure, and Markov kernel.
* `Papers.arxiv_2601_09554.hasLaw_subGaussianY_withDensity`,
  `Papers.arxiv_2601_09554.map_subGaussianYA_eq_compProd`,
  `Papers.arxiv_2601_09554.condDistrib_subGaussianA_ae_eq`:
  marginal law of `Y` and regular conditional distribution `condDistrib A Y P`.
* `Papers.arxiv_2601_09554.subGaussianCondMeasure`,
  `Papers.arxiv_2601_09554.subGaussianCondKernel`,
  `Papers.arxiv_2601_09554.subGaussianCondRep`,
  `Papers.arxiv_2601_09554.map_subGaussianCondYA`,
  `Papers.arxiv_2601_09554.map_subGaussianCondYA_stdNormal`,
  `Papers.arxiv_2601_09554.charFun_subGaussianCondRep`,
  `Papers.arxiv_2601_09554.condDistrib_subGaussianX_ae_eq`,
  `Papers.arxiv_2601_09554.condDistrib_subGaussianX_ae_eq_condRep`,
  `Papers.arxiv_2601_09554.condDistrib_subGaussianX_ae_eq_condRep_cosScale`:
  conditional representation of `condDistrib X Y P` in terms of `condDistrib A Y P`.
* `Papers.arxiv_2601_09554.integrable_sqrt_subordinatorCondMeasure`,
  `Papers.arxiv_2601_09554.integral_abs_gaussianReal_zero`,
  `Papers.arxiv_2601_09554.integrable_subGaussian_residual_condDistrib`,
  `Papers.arxiv_2601_09554.integral_abs_subGaussian_residual_condDistrib`,
  `Papers.arxiv_2601_09554.integrable_subGaussian_centered_condDistrib`,
  `Papers.arxiv_2601_09554.integrable_id_subGaussian_condDistrib`:
  integrability and absolute first moment of the conditional residual term.

## Source correspondence

* Lemma `\label{lem:condrep}` and `\eqref{eq:condYA}` ->
  `Papers.arxiv_2601_09554.map_subGaussianCondYA`,
  `Papers.arxiv_2601_09554.map_subGaussianCondYA_stdNormal`,
  `Papers.arxiv_2601_09554.subGaussianCondRep`,
  `Papers.arxiv_2601_09554.charFun_subGaussianCondRep`,
  `Papers.arxiv_2601_09554.condDistrib_subGaussianX_ae_eq`,
  `Papers.arxiv_2601_09554.condDistrib_subGaussianX_ae_eq_condRep`,
  `Papers.arxiv_2601_09554.condDistrib_subGaussianX_ae_eq_condRep_cosScale`
* Lemma `\label{lem:integrability}` ->
  `Papers.arxiv_2601_09554.subGaussian_bayes_subordinator_likelihood_ne_sigma1`,
  `Papers.arxiv_2601_09554.integrable_sqrt_subordinatorCondMeasure`,
  `Papers.arxiv_2601_09554.integral_abs_gaussianReal_zero`,
  `Papers.arxiv_2601_09554.integrable_subGaussian_residual_condDistrib`,
  `Papers.arxiv_2601_09554.integral_abs_subGaussian_residual_condDistrib`,
  `Papers.arxiv_2601_09554.integrable_subGaussian_centered_condDistrib`,
  `Papers.arxiv_2601_09554.integrable_id_subGaussian_condDistrib`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped NNReal ENNReal Real Topology ProbabilityTheory

namespace Papers.arxiv_2601_09554

private theorem isProbabilityMeasure_map_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

section ObservationDensity

private theorem exists_subordinatorPDFReal_le_mul_on_Icc {α : ℝ} (hα : α ∈ Ioo 0 2)
    {s : ℝ≥0} (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Icc (0 : ℝ) 1, subordinatorPDFReal α s a ≤ C * a := by
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (subordinatorPDFReal α s) := by
    rw [subordinatorPDFReal_def]
    exact contDiff_stablePDFReal (α / 2) 1 s ((s : ℝ) * Real.tan (Real.pi * α / 4))
  have hdiff : Differentiable ℝ (subordinatorPDFReal α s) := hsmooth.differentiable (by decide)
  have hcont_deriv : Continuous (deriv (subordinatorPDFReal α s)) :=
    hsmooth.continuous_deriv (by decide)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hcont_deriv.continuousOn
  refine ⟨max C 0, le_max_right C 0, fun a ha ↦ ?_⟩
  have hbound : ∀ x ∈ Icc (0 : ℝ) 1, ‖deriv (subordinatorPDFReal α s) x‖ ≤ max C 0 :=
    fun x hx ↦ (hC x hx).trans (le_max_left C 0)
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ hdiff.differentiableAt) hbound (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) ha
  have hf0 : subordinatorPDFReal α s 0 = 0 := subordinatorPDFReal_eq_zero_of_nonpos hα hs le_rfl
  rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (subordinatorPDFReal_nonneg α s a), abs_of_nonneg ha.1] at hmvt
  exact hmvt

/-- For `α ∈ (0, 2)` and `0 < s`, `a ↦ a⁻¹ * subordinatorPDFReal α s a` is integrable on
`(0, ∞)`. -/
theorem integrableOn_inv_mul_subordinatorPDFReal {α : ℝ} (hα : α ∈ Ioo 0 2)
    {s : ℝ≥0} (hs : 0 < s) :
    IntegrableOn (fun a : ℝ ↦ a⁻¹ * subordinatorPDFReal α s a) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · obtain ⟨C, _, hC⟩ := exists_subordinatorPDFReal_le_mul_on_Icc hα hs
    refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (inv_nonneg.mpr ha.1.le) (subordinatorPDFReal_nonneg α s a))]
    calc a⁻¹ * subordinatorPDFReal α s a
        ≤ a⁻¹ * (C * a) :=
          mul_le_mul_of_nonneg_left (hC a ⟨ha.1.le, ha.2⟩) (inv_nonneg.mpr ha.1.le)
      _ = C := by field_simp [ha.1.ne']
  · refine (integrable_subordinatorPDFReal α s).integrableOn.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    rw [mem_Ioi] at ha
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (inv_nonneg.mpr (zero_lt_one.trans ha).le) (subordinatorPDFReal_nonneg α s a))]
    calc a⁻¹ * subordinatorPDFReal α s a
        ≤ 1 * subordinatorPDFReal α s a :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ ha.le)
            (subordinatorPDFReal_nonneg α s a)
      _ = subordinatorPDFReal α s a := one_mul _

/-- For `α ∈ (0, 2)` and `0 < s`, `a ↦ (√a)⁻¹ * subordinatorPDFReal α s a` is integrable on
`(0, ∞)`. -/
theorem integrableOn_inv_sqrt_mul_subordinatorPDFReal {α : ℝ} (hα : α ∈ Ioo 0 2)
    {s : ℝ≥0} (hs : 0 < s) :
    IntegrableOn (fun a : ℝ ↦ (Real.sqrt a)⁻¹ * subordinatorPDFReal α s a) (Ioi 0) := by
  have hsum := (integrableOn_inv_mul_subordinatorPDFReal hα hs).add
    (integrable_subordinatorPDFReal α s).integrableOn
  refine hsum.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  rw [mem_Ioi] at ha
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg a)) (subordinatorPDFReal_nonneg α s a))]
  have hinv : (Real.sqrt a)⁻¹ ≤ a⁻¹ + 1 := by
    rcases le_or_gt a 1 with ha1 | ha1
    · have hle : a ≤ Real.sqrt a := by
        calc a = Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt ha.le).symm
          _ ≤ Real.sqrt a * 1 :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr ha1) (Real.sqrt_nonneg a)
          _ = Real.sqrt a := mul_one _
      linarith [inv_anti₀ ha hle]
    · linarith [inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr ha1.le), inv_nonneg.mpr ha.le]
  calc (Real.sqrt a)⁻¹ * subordinatorPDFReal α s a
      ≤ (a⁻¹ + 1) * subordinatorPDFReal α s a :=
        mul_le_mul_of_nonneg_right hinv (subordinatorPDFReal_nonneg α s a)
    _ = a⁻¹ * subordinatorPDFReal α s a + subordinatorPDFReal α s a := by ring

private theorem gaussianPDFReal_zero_le_inv_sqrt {σ₂ y a : ℝ} (hσ₂ : 0 < σ₂) (ha : 0 < a) :
    gaussianPDFReal 0 (a * σ₂ ^ 2).toNNReal y ≤
      (Real.sqrt (2 * Real.pi) * σ₂)⁻¹ * (Real.sqrt a)⁻¹ := by
  have hva : 0 < a * σ₂ ^ 2 := mul_pos ha (sq_pos_of_pos hσ₂)
  rw [gaussianPDFReal_def]
  simp only [sub_zero, Real.coe_toNNReal _ hva.le]
  have hexp : Real.exp (-y ^ 2 / (2 * (a * σ₂ ^ 2))) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg y)) (by positivity))
  have hsqrt : Real.sqrt (2 * Real.pi * (a * σ₂ ^ 2)) =
      (Real.sqrt (2 * Real.pi) * σ₂) * Real.sqrt a := by
    have h1 : 2 * Real.pi * (a * σ₂ ^ 2) = (2 * Real.pi) * σ₂ ^ 2 * a := by ring
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hσ₂.le]
  calc (Real.sqrt (2 * Real.pi * (a * σ₂ ^ 2)))⁻¹ * Real.exp (-y ^ 2 / (2 * (a * σ₂ ^ 2)))
      ≤ (Real.sqrt (2 * Real.pi * (a * σ₂ ^ 2)))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (Real.sqrt (2 * Real.pi) * σ₂)⁻¹ * (Real.sqrt a)⁻¹ := by rw [mul_one, hsqrt, mul_inv]

private theorem sqrt_mul_gaussianPDFReal_zero_le {σ₂ y a : ℝ} (hσ₂ : 0 < σ₂) (ha : 0 < a) :
    Real.sqrt a * gaussianPDFReal 0 (a * σ₂ ^ 2).toNNReal y ≤
      (Real.sqrt (2 * Real.pi) * σ₂)⁻¹ := by
  have hsqrt_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  calc Real.sqrt a * gaussianPDFReal 0 (a * σ₂ ^ 2).toNNReal y
      ≤ Real.sqrt a * ((Real.sqrt (2 * Real.pi) * σ₂)⁻¹ * (Real.sqrt a)⁻¹) :=
        mul_le_mul_of_nonneg_left (gaussianPDFReal_zero_le_inv_sqrt hσ₂ ha) hsqrt_pos.le
    _ = (Real.sqrt (2 * Real.pi) * σ₂)⁻¹ := by field_simp [hsqrt_pos.ne']

/-- The marginal density `p_Y(y) = ∫_{a > 0} p_{Y|A=a}(y) p_A(a) da` of the sub-Gaussian
observation `Y = √A G₂`. -/
def subGaussianObsPDFReal (α : ℝ) (s : ℝ≥0) (σ₂ y : ℝ) : ℝ :=
  ∫ a in Ioi (0 : ℝ), gaussianPDFReal 0 (a * σ₂ ^ 2).toNNReal y * subordinatorPDFReal α s a

theorem subGaussianObsPDFReal_def (α : ℝ) (s : ℝ≥0) (σ₂ : ℝ) :
    subGaussianObsPDFReal α s σ₂ = fun y ↦
      ∫ a in Ioi (0 : ℝ),
        gaussianPDFReal 0 (a * σ₂ ^ 2).toNNReal y * subordinatorPDFReal α s a := by rfl

@[simp, grind =]
theorem subGaussianObsPDFReal_apply (α : ℝ) (s : ℝ≥0) (σ₂ y : ℝ) :
    subGaussianObsPDFReal α s σ₂ y =
      ∫ a in Ioi (0 : ℝ),
        gaussianPDFReal 0 (a * σ₂ ^ 2).toNNReal y * subordinatorPDFReal α s a := by rfl

/-- The integrand of `subGaussianObsPDFReal` is integrable on `(0, ∞)` for `α ∈ (0, 2)`,
`0 < s`, and `0 < σ₂`. -/
theorem integrableOn_subGaussianObs_integrand {α : ℝ} (hα : α ∈ Ioo 0 2) {s : ℝ≥0} (hs : 0 < s)
    {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (y : ℝ) :
    IntegrableOn
      (fun a : ℝ ↦ gaussianPDFReal 0 (a * σ₂ ^ 2).toNNReal y * subordinatorPDFReal α s a)
      (Ioi 0) := by
  have hbound := (integrableOn_inv_sqrt_mul_subordinatorPDFReal hα hs).const_mul
    (Real.sqrt (2 * Real.pi) * σ₂)⁻¹
  have hmeas : Measurable
      (fun a : ℝ ↦ gaussianPDFReal 0 (a * σ₂ ^ 2).toNNReal y * subordinatorPDFReal α s a) :=
    (measurable_uncurry_gaussianPDFReal.comp
      (measurable_const.prodMk ((measurable_id.mul_const (σ₂ ^ 2)).real_toNNReal.prodMk
        measurable_const))).mul (measurable_subordinatorPDFReal α s)
  refine hbound.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  rw [mem_Ioi] at ha
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (subordinatorPDFReal_nonneg α s a)), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (gaussianPDFReal_zero_le_inv_sqrt hσ₂ ha)
    (subordinatorPDFReal_nonneg α s a)

/-- For `α ∈ (0, 2)`, `0 < s`, and `0 < σ₂`, `subGaussianObsPDFReal α s σ₂ y` is strictly
positive at every `y : ℝ`. -/
theorem subGaussianObsPDFReal_pos {α : ℝ} (hα : α ∈ Ioo 0 2) {s : ℝ≥0} (hs : 0 < s)
    {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (y : ℝ) : 0 < subGaussianObsPDFReal α s σ₂ y := by
  rw [subGaussianObsPDFReal_apply]
  have hint := integrableOn_subGaussianObs_integrand hα hs hσ₂ y
  have hnn : ∀ᵐ a ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ gaussianPDFReal 0 (a * σ₂ ^ 2).toNNReal y * subordinatorPDFReal α s a :=
    ae_of_all _ fun a ↦
      mul_nonneg (gaussianPDFReal_nonneg _ _ _) (subordinatorPDFReal_nonneg α s a)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsupp : Ioi (0 : ℝ) ⊆ Function.support
      (fun a : ℝ ↦ gaussianPDFReal 0 (a * σ₂ ^ 2).toNNReal y * subordinatorPDFReal α s a) := by
    intro a ha
    rw [mem_Ioi] at ha; rw [Function.mem_support]
    have hv : (a * σ₂ ^ 2).toNNReal ≠ 0 :=
      (Real.toNNReal_pos.mpr (mul_pos ha (sq_pos_of_pos hσ₂))).ne'
    exact (mul_pos (gaussianPDFReal_pos 0 _ y hv)
      ((subordinatorPDFReal_pos_iff hα hs a).mpr ha)).ne'
  rw [inter_eq_self_of_subset_right hsupp, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- The observation marginal density `subGaussianObsPDFReal α s σ₂` is measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_subGaussianObsPDFReal (α : ℝ) (s : ℝ≥0) (σ₂ : ℝ) :
    Measurable (subGaussianObsPDFReal α s σ₂) := by
  rw [subGaussianObsPDFReal_def]
  have hjoint : Measurable (fun p : ℝ × ℝ ↦
      gaussianPDFReal 0 (p.2 * σ₂ ^ 2).toNNReal p.1 * subordinatorPDFReal α s p.2) :=
    (measurable_uncurry_gaussianPDFReal.comp
      (measurable_const.prodMk ((measurable_snd.mul_const (σ₂ ^ 2)).real_toNNReal.prodMk
        measurable_fst))).mul ((measurable_subordinatorPDFReal α s).comp measurable_snd)
  exact hjoint.stronglyMeasurable.integral_prod_right.measurable

/-- The posterior density `p_{A | Y = y}(a)` of the subordinator `A` conditioned on observing
`Y = y`. -/
def subordinatorCondPDFReal (α : ℝ) (s : ℝ≥0) (σ₂ y a : ℝ) : ℝ :=
  if 0 < a then
    (gaussianPDFReal 0 (a * σ₂ ^ 2).toNNReal y * subordinatorPDFReal α s a) /
      subGaussianObsPDFReal α s σ₂ y
  else 0

theorem subordinatorCondPDFReal_def (α : ℝ) (s : ℝ≥0) (σ₂ y : ℝ) :
    subordinatorCondPDFReal α s σ₂ y = fun a ↦
      if 0 < a then
        (gaussianPDFReal 0 (a * σ₂ ^ 2).toNNReal y * subordinatorPDFReal α s a) /
          subGaussianObsPDFReal α s σ₂ y
      else 0 := by rfl

@[simp, grind =]
theorem subordinatorCondPDFReal_apply (α : ℝ) (s : ℝ≥0) (σ₂ y a : ℝ) :
    subordinatorCondPDFReal α s σ₂ y a =
      if 0 < a then
        (gaussianPDFReal 0 (a * σ₂ ^ 2).toNNReal y * subordinatorPDFReal α s a) /
          subGaussianObsPDFReal α s σ₂ y
      else 0 := by rfl

/-- The conditional density `subordinatorCondPDFReal` is everywhere nonnegative. -/
theorem subordinatorCondPDFReal_nonneg {α : ℝ} (hα : α ∈ Ioo 0 2) {s : ℝ≥0} (hs : 0 < s)
    {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (y a : ℝ) : 0 ≤ subordinatorCondPDFReal α s σ₂ y a := by
  rw [subordinatorCondPDFReal_apply]
  split_ifs with ha
  · exact div_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (subordinatorPDFReal_nonneg α s a))
      (subGaussianObsPDFReal_pos hα hs hσ₂ y).le
  · exact le_rfl

/-- For `a > 0`, `subordinatorCondPDFReal α s σ₂ y a` is strictly positive. -/
theorem subordinatorCondPDFReal_pos_of_pos {α : ℝ} (hα : α ∈ Ioo 0 2) {s : ℝ≥0} (hs : 0 < s)
    {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (y : ℝ) {a : ℝ} (ha : 0 < a) :
    0 < subordinatorCondPDFReal α s σ₂ y a := by
  rw [subordinatorCondPDFReal_apply]
  simp only [ha, ↓reduceIte]
  have hv : (a * σ₂ ^ 2).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (mul_pos ha (sq_pos_of_pos hσ₂))).ne'
  exact div_pos
    (mul_pos (gaussianPDFReal_pos 0 _ y hv) ((subordinatorPDFReal_pos_iff hα hs a).mpr ha))
    (subGaussianObsPDFReal_pos hα hs hσ₂ y)

/-- Witness for the conditional likelihood typo in the proof of Lemma 2
(`\label{lem:integrability}`): since `Y = √A G₂` has conditional variance `a σ₂²` given `A = a`,
replacing `σ₂²` by `σ₁²` in the unnormalized posterior integrand
`gaussianPDFReal 0 (a * σ₂²) y * subordinatorPDFReal α s a` produces a strictly different function
of `a > 0` whenever `σ₁ ≠ σ₂` and `y ≠ 0`. -/
theorem subGaussian_bayes_subordinator_likelihood_ne_sigma1 {α : ℝ} (hα : α ∈ Ioo 0 2)
    {s : ℝ≥0} (hs : 0 < s) {σ₁ σ₂ y : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hne : σ₁ ≠ σ₂) (hy : y ≠ 0) :
    ∃ a : ℝ, 0 < a ∧
      gaussianPDFReal 0 (a * σ₁ ^ 2).toNNReal y * subordinatorPDFReal α s a ≠
        gaussianPDFReal 0 (a * σ₂ ^ 2).toNNReal y * subordinatorPDFReal α s a := by
  by_contra! h
  have h1 := mul_right_cancel₀ ((subordinatorPDFReal_pos_iff hα hs 1).mpr one_pos).ne'
    (h 1 one_pos)
  have h2 := mul_right_cancel₀ ((subordinatorPDFReal_pos_iff hα hs 2).mpr two_pos).ne'
    (h 2 two_pos)
  rw [gaussianPDFReal_def, gaussianPDFReal_def] at h1 h2
  simp only [sub_zero, one_mul, Real.coe_toNNReal _ (sq_nonneg _),
    Real.coe_toNNReal _ (mul_nonneg zero_le_two (sq_nonneg _))] at h1 h2
  have hsqrt1 : ∀ σ : ℝ,
      (Real.sqrt (2 * Real.pi * (2 * σ ^ 2)))⁻¹ =
        (Real.sqrt 2)⁻¹ * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ := fun σ ↦ by
    have heq : 2 * Real.pi * (2 * σ ^ 2) = 2 * (2 * Real.pi * σ ^ 2) := by ring
    rw [heq, Real.sqrt_mul zero_le_two, mul_inv]
  have h2' : (Real.sqrt (2 * Real.pi * σ₁ ^ 2))⁻¹ * Real.exp (-y ^ 2 / (2 * (2 * σ₁ ^ 2))) =
      (Real.sqrt (2 * Real.pi * σ₂ ^ 2))⁻¹ * Real.exp (-y ^ 2 / (2 * (2 * σ₂ ^ 2))) := by
    refine mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.mpr two_pos).ne') ?_
    calc (Real.sqrt 2)⁻¹ *
          ((Real.sqrt (2 * Real.pi * σ₁ ^ 2))⁻¹ * Real.exp (-y ^ 2 / (2 * (2 * σ₁ ^ 2))))
        = (Real.sqrt (2 * Real.pi * (2 * σ₁ ^ 2)))⁻¹ *
            Real.exp (-y ^ 2 / (2 * (2 * σ₁ ^ 2))) := by rw [hsqrt1 σ₁]; ring
      _ = (Real.sqrt (2 * Real.pi * (2 * σ₂ ^ 2)))⁻¹ *
            Real.exp (-y ^ 2 / (2 * (2 * σ₂ ^ 2))) := h2
      _ = (Real.sqrt 2)⁻¹ *
          ((Real.sqrt (2 * Real.pi * σ₂ ^ 2))⁻¹ *
            Real.exp (-y ^ 2 / (2 * (2 * σ₂ ^ 2)))) := by rw [hsqrt1 σ₂]; ring
  have hpref1 : (Real.sqrt (2 * Real.pi * σ₁ ^ 2))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  have hpref2 : (Real.sqrt (2 * Real.pi * σ₂ ^ 2))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  have hdiv := congrArg₂ (· / ·) h2' h1
  rw [mul_div_mul_left _ _ hpref1, mul_div_mul_left _ _ hpref2, ← Real.exp_sub,
    ← Real.exp_sub] at hdiv
  have hexp := Real.exp_strictMono.injective hdiv
  have halg : y ^ 2 / (4 * σ₁ ^ 2) = y ^ 2 / (4 * σ₂ ^ 2) := by
    linarith [show -y ^ 2 / (2 * (2 * σ₁ ^ 2)) - -y ^ 2 / (2 * σ₁ ^ 2) = y ^ 2 / (4 * σ₁ ^ 2) by
        ring,
      show -y ^ 2 / (2 * (2 * σ₂ ^ 2)) - -y ^ 2 / (2 * σ₂ ^ 2) = y ^ 2 / (4 * σ₂ ^ 2) by ring]
  have hsq : σ₁ ^ 2 = σ₂ ^ 2 := by
    field_simp [hy, hσ₁.ne', hσ₂.ne'] at halg
    exact halg.symm
  exact hne ((sq_eq_sq₀ hσ₁.le hσ₂.le).mp hsq)

/-- The conditional density `(y, a) ↦ subordinatorCondPDFReal α s σ₂ y a` is jointly
measurable. -/
theorem measurable_subordinatorCondPDFReal_uncurry (α : ℝ) (s : ℝ≥0) (σ₂ : ℝ) :
    Measurable (Function.uncurry (subordinatorCondPDFReal α s σ₂)) := by
  classical
  have heq : Function.uncurry (subordinatorCondPDFReal α s σ₂) =
      fun p : ℝ × ℝ ↦ if p ∈ Prod.snd ⁻¹' Ioi (0 : ℝ) then
        (gaussianPDFReal 0 (p.2 * σ₂ ^ 2).toNNReal p.1 * subordinatorPDFReal α s p.2) /
          subGaussianObsPDFReal α s σ₂ p.1
      else 0 := by
    ext ⟨y, a⟩
    simp [subordinatorCondPDFReal_apply]
  rw [heq]
  refine Measurable.ite (measurableSet_Ioi.preimage measurable_snd) ?_ measurable_const
  refine Measurable.div ?_ ((measurable_subGaussianObsPDFReal α s σ₂).comp measurable_fst)
  exact (measurable_uncurry_gaussianPDFReal.comp
    (measurable_const.prodMk ((measurable_snd.mul_const (σ₂ ^ 2)).real_toNNReal.prodMk
      measurable_fst))).mul ((measurable_subordinatorPDFReal α s).comp measurable_snd)

/-- For fixed `y : ℝ`, `subordinatorCondPDFReal α s σ₂ y` is measurable. -/
@[fun_prop]
theorem measurable_subordinatorCondPDFReal (α : ℝ) (s : ℝ≥0) (σ₂ y : ℝ) :
    Measurable (subordinatorCondPDFReal α s σ₂ y) :=
  (measurable_subordinatorCondPDFReal_uncurry α s σ₂).comp (measurable_const.prodMk measurable_id)

/-- The conditional probability measure `P(A ∈ · | Y = y)` with Lebesgue density
`subordinatorCondPDFReal α s σ₂ y`. -/
def subordinatorCondMeasure (α : ℝ) (s : ℝ≥0) (σ₂ y : ℝ) : Measure ℝ :=
  volume.withDensity (fun a ↦ ENNReal.ofReal (subordinatorCondPDFReal α s σ₂ y a))

theorem subordinatorCondMeasure_def (α : ℝ) (s : ℝ≥0) (σ₂ : ℝ) :
    subordinatorCondMeasure α s σ₂ =
      fun y ↦ volume.withDensity (fun a ↦ ENNReal.ofReal (subordinatorCondPDFReal α s σ₂ y a)) := by
  rfl

@[simp, grind =]
theorem subordinatorCondMeasure_apply (α : ℝ) (s : ℝ≥0) (σ₂ y : ℝ) :
    subordinatorCondMeasure α s σ₂ y =
      volume.withDensity (fun a ↦ ENNReal.ofReal (subordinatorCondPDFReal α s σ₂ y a)) := by rfl

/-- For `α ∈ (0, 2)`, `0 < s`, and `0 < σ₂`, `subordinatorCondMeasure α s σ₂ y` is a probability
measure. -/
theorem isProbabilityMeasure_subordinatorCondMeasure {α : ℝ} (hα : α ∈ Ioo 0 2)
    {s : ℝ≥0} (hs : 0 < s) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (y : ℝ) :
    IsProbabilityMeasure (subordinatorCondMeasure α s σ₂ y) := by
  refine ⟨?_⟩
  rw [subordinatorCondMeasure_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have heq : subordinatorCondPDFReal α s σ₂ y = (Ioi (0 : ℝ)).indicator
      (fun a ↦ (gaussianPDFReal 0 (a * σ₂ ^ 2).toNNReal y * subordinatorPDFReal α s a) /
        subGaussianObsPDFReal α s σ₂ y) := by
    ext a; simp [subordinatorCondPDFReal_apply, Set.indicator_apply, mem_Ioi]
  have hint : Integrable (subordinatorCondPDFReal α s σ₂ y) := by
    rw [heq, integrable_indicator_iff measurableSet_Ioi]
    exact (integrableOn_subGaussianObs_integrand hα hs hσ₂ y).div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ (subordinatorCondPDFReal_nonneg hα hs hσ₂ y))]
  have hint_eq : ∫ a, subordinatorCondPDFReal α s σ₂ y a = 1 := by
    rw [heq, integral_indicator measurableSet_Ioi, integral_div, ← subGaussianObsPDFReal_apply,
      div_self (subGaussianObsPDFReal_pos hα hs hσ₂ y).ne']
  rw [hint_eq, ENNReal.ofReal_one]

/-- Under `subordinatorCondMeasure α s σ₂ y`, the sample value is almost everywhere nonnegative. -/
theorem ae_nonneg_subordinatorCondMeasure (α : ℝ) (s : ℝ≥0) (σ₂ y : ℝ) :
    ∀ᵐ a ∂(subordinatorCondMeasure α s σ₂ y), 0 ≤ a := by
  have hset : {a : ℝ | ¬0 ≤ a} = Iio (0 : ℝ) := by ext a; simp
  rw [ae_iff, hset, subordinatorCondMeasure_apply, withDensity_apply _ measurableSet_Iio]
  have hzero : ∀ a ∈ Iio (0 : ℝ), ENNReal.ofReal (subordinatorCondPDFReal α s σ₂ y a) = 0 := by
    intro a ha; simp [subordinatorCondPDFReal_apply, not_lt.mpr (mem_Iio.mp ha).le]
  rw [setLIntegral_congr_fun measurableSet_Iio (g := fun _ ↦ 0) hzero, lintegral_zero]

/-- The Markov kernel `y ↦ subordinatorCondMeasure α s σ₂ y` giving the posterior distribution
of the subordinator `A` conditioned on observing `Y = y`. -/
def subordinatorCondKernel (α : ℝ) (s : ℝ≥0) (σ₂ : ℝ) : Kernel ℝ ℝ :=
  (Kernel.const ℝ volume).withDensity
    (fun y a ↦ ENNReal.ofReal (subordinatorCondPDFReal α s σ₂ y a))

theorem subordinatorCondKernel_def (α : ℝ) (s : ℝ≥0) (σ₂ : ℝ) :
    subordinatorCondKernel α s σ₂ =
      (Kernel.const ℝ volume).withDensity
        (fun y a ↦ ENNReal.ofReal (subordinatorCondPDFReal α s σ₂ y a)) := by rfl

@[simp, grind =]
theorem subordinatorCondKernel_apply (α : ℝ) (s : ℝ≥0) (σ₂ y : ℝ) :
    subordinatorCondKernel α s σ₂ y = subordinatorCondMeasure α s σ₂ y := by
  rw [subordinatorCondKernel_def, Kernel.withDensity_apply, Kernel.const_apply,
    subordinatorCondMeasure_apply]
  exact ENNReal.measurable_ofReal.comp (measurable_subordinatorCondPDFReal_uncurry α s σ₂)

/-- The posterior subordinator kernel `subordinatorCondKernel α s σ₂` is always `s`-finite. -/
instance isSFiniteKernel_subordinatorCondKernel (α : ℝ) (s : ℝ≥0) (σ₂ : ℝ) :
    IsSFiniteKernel (subordinatorCondKernel α s σ₂) := by
  rw [subordinatorCondKernel_def]
  change IsSFiniteKernel
    ((Kernel.const ℝ volume).withDensity
      (fun y a ↦ ((subordinatorCondPDFReal α s σ₂ y a).toNNReal : ℝ≥0∞)))
  infer_instance

/-- For `α ∈ (0, 2)`, `0 < s`, and `0 < σ₂`, `subordinatorCondKernel α s σ₂` is a Markov
kernel. -/
theorem isMarkovKernel_subordinatorCondKernel {α : ℝ} (hα : α ∈ Ioo 0 2)
    {s : ℝ≥0} (hs : 0 < s) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) :
    IsMarkovKernel (subordinatorCondKernel α s σ₂) :=
  ⟨fun y ↦ by rw [subordinatorCondKernel_apply]; exact
    isProbabilityMeasure_subordinatorCondMeasure hα hs hσ₂ y⟩

end ObservationDensity

section SubordinatorCondDistrib

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem map_subGaussianYA_apply {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)}
    {α : ℝ} (hα : α ∈ Ioo 0 2) {s : ℝ≥0} (hs : 0 < s) {ρ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1)
    (hA : HasLaw A (subordinatorMeasure α s) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P) {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    P.map (fun ω ↦ (subGaussianY A (fun ω ↦ G ω 1) ω, A ω)) E =
      ∫⁻ y, ∫⁻ a, E.indicator (fun p : ℝ × ℝ ↦ if 0 < p.2 then
          ENNReal.ofReal
            (gaussianPDFReal 0 (p.2 * σ₂ ^ 2).toNNReal p.1 * subordinatorPDFReal α s p.2)
        else 0) (y, a) ∂volume ∂volume := by
  let _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  let _ : IsProbabilityMeasure (subordinatorMeasure α s) :=
    isProbabilityMeasure_subordinatorMeasure hα s
  have hG₂ := hasLaw_subGaussian_G2_coord hρ hG
  have hindAG₂ : IndepFun A (fun ω ↦ G ω 1) P :=
    hind.comp (φ := id) (ψ := fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) measurable_id (by fun_prop)
  have hAG₂ := (indepFun_iff_hasLaw_prodMk_prod hA hG₂).mp hindAG₂
  let ψ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (Real.sqrt p.1 * p.2, p.1)
  have hψ_meas : Measurable ψ := by fun_prop
  have hcomp : (fun ω ↦ (subGaussianY A (fun ω ↦ G ω 1) ω, A ω)) =
      ψ ∘ (fun ω ↦ (A ω, G ω 1)) := by ext ω <;> simp [ψ, subGaussianY_apply]
  have hmap_eq : P.map (fun ω ↦ (subGaussianY A (fun ω ↦ G ω 1) ω, A ω)) =
      ((subordinatorMeasure α s).prod (gaussianReal 0 (σ₂ ^ 2).toNNReal)).map ψ := by
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hψ_meas.aemeasurable hAG₂.aemeasurable,
      hAG₂.map_eq]
  rw [hmap_eq, Measure.map_apply hψ_meas hE, Measure.prod_apply (hψ_meas hE),
    subordinatorMeasure_eq_withDensity_ofReal α hs,
    lintegral_withDensity_eq_lintegral_mul _
      (f := fun a ↦ ENNReal.ofReal (subordinatorPDFReal α s a))
      (ENNReal.measurable_ofReal.comp (measurable_subordinatorPDFReal α s))
      (measurable_measure_prodMk_left (hψ_meas hE))]
  let f : ℝ × ℝ → ℝ≥0∞ := fun p ↦ if 0 < p.2 then
      ENNReal.ofReal (gaussianPDFReal 0 (p.2 * σ₂ ^ 2).toNNReal p.1 * subordinatorPDFReal α s p.2)
    else 0
  have hf_meas : Measurable f := by
    classical
    have hf' : f = fun p : ℝ × ℝ ↦ if p ∈ Prod.snd ⁻¹' Ioi (0 : ℝ) then
        ENNReal.ofReal (gaussianPDFReal 0 (p.2 * σ₂ ^ 2).toNNReal p.1 * subordinatorPDFReal α s p.2)
      else 0 := by ext ⟨y, a⟩; simp [f]
    rw [hf']
    refine Measurable.ite (measurableSet_Ioi.preimage measurable_snd) ?_ measurable_const
    exact ENNReal.measurable_ofReal.comp <|
      (measurable_uncurry_gaussianPDFReal.comp
        (measurable_const.prodMk ((measurable_snd.mul_const (σ₂ ^ 2)).real_toNNReal.prodMk
          measurable_fst))).mul ((measurable_subordinatorPDFReal α s).comp measurable_snd)
  have hslice : ∀ a : ℝ,
      ENNReal.ofReal (subordinatorPDFReal α s a) *
        (gaussianReal 0 (σ₂ ^ 2).toNNReal) (Prod.mk a ⁻¹' (ψ ⁻¹' E)) =
      ∫⁻ y, E.indicator f (y, a) ∂volume := by
    intro a
    by_cases ha : 0 < a
    · have hE_a : MeasurableSet {y : ℝ | (y, a) ∈ E} :=
        hE.preimage (measurable_id.prodMk measurable_const)
      have hpre : Prod.mk a ⁻¹' (ψ ⁻¹' E) =
          (fun g : ℝ ↦ Real.sqrt a * g) ⁻¹' {y : ℝ | (y, a) ∈ E} := rfl
      have hscale : (gaussianReal 0 (σ₂ ^ 2).toNNReal).map (fun g : ℝ ↦ Real.sqrt a * g) =
          gaussianReal 0 (a * σ₂ ^ 2).toNNReal := by
        rw [gaussianReal_map_const_mul, mul_zero]; congr 1; ext
        simp [Real.sq_sqrt ha.le, Real.coe_toNNReal _ (sq_nonneg σ₂),
          Real.coe_toNNReal _ (mul_nonneg ha.le (sq_nonneg σ₂))]
      have hv_ne : (a * σ₂ ^ 2).toNNReal ≠ 0 :=
        (Real.toNNReal_pos.mpr (mul_pos ha (sq_pos_of_pos hσ₂))).ne'
      rw [hpre, ← Measure.map_apply (by fun_prop) hE_a, hscale,
        gaussianReal_of_var_ne_zero 0 hv_ne, withDensity_apply _ hE_a, gaussianPDF_def,
        ← lintegral_indicator hE_a, ← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : (y, a) ∈ E
      · have hy' : y ∈ {y : ℝ | (y, a) ∈ E} := hy
        simp only [Set.indicator_of_mem hy, Set.indicator_of_mem hy', f, ha, ↓reduceIte]
        rw [← ENNReal.ofReal_mul (subordinatorPDFReal_nonneg α s a), mul_comm]
      · have hy' : y ∉ {y : ℝ | (y, a) ∈ E} := hy
        simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
    · rw [subordinatorPDFReal_eq_zero_of_nonpos hα hs (not_lt.mp ha), ENNReal.ofReal_zero,
        zero_mul]
      symm
      have hzero : (fun y : ℝ ↦ E.indicator f (y, a)) = fun _ ↦ 0 := by
        ext y; by_cases hy : (y, a) ∈ E <;> simp [hy, f, ha]
      rw [hzero, lintegral_zero]
  simp only [Pi.mul_apply]
  simp_rw [hslice]
  exact lintegral_lintegral_swap ((hf_meas.indicator hE).comp measurable_swap).aemeasurable

/-- The observation `Y = √A G₂` has Lebesgue density `subGaussianObsPDFReal α s σ₂`. -/
theorem hasLaw_subGaussianY_withDensity {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)}
    {α : ℝ} (hα : α ∈ Ioo 0 2) {s : ℝ≥0} (hs : 0 < s) {ρ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1)
    (hA : HasLaw A (subordinatorMeasure α s) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P) :
    HasLaw (subGaussianY A (fun ω ↦ G ω 1))
      (volume.withDensity (fun y ↦ ENNReal.ofReal (subGaussianObsPDFReal α s σ₂ y))) P := by
  have hG₂ := hasLaw_subGaussian_G2_coord hρ hG
  have hY_ae : AEMeasurable (subGaussianY A (fun ω ↦ G ω 1)) P := by
    rw [subGaussianY_def]
    exact (Real.continuous_sqrt.measurable.comp_aemeasurable hA.aemeasurable).mul hG₂.aemeasurable
  refine ⟨hY_ae, ?_⟩
  ext S hS
  have hfst : P.map (subGaussianY A (fun ω ↦ G ω 1)) S =
      P.map (fun ω ↦ (subGaussianY A (fun ω ↦ G ω 1) ω, A ω)) (S ×ˢ univ) := by
    rw [Measure.map_apply_of_aemeasurable hY_ae hS,
      Measure.map_apply_of_aemeasurable (hY_ae.prodMk hA.aemeasurable) (hS.prod MeasurableSet.univ)]
    congr 1; ext ω; simp
  rw [hfst, map_subGaussianYA_apply hα hs hσ₂ hρ hA hG hind (hS.prod MeasurableSet.univ),
    withDensity_apply _ hS, ← lintegral_indicator hS]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ S
  · rw [Set.indicator_of_mem hy, subGaussianObsPDFReal_apply]
    have hinner :
        (fun a : ℝ ↦ (S ×ˢ (univ : Set ℝ)).indicator
          (fun p : ℝ × ℝ ↦ if 0 < p.2 then
              ENNReal.ofReal
                (gaussianPDFReal 0 (p.2 * σ₂ ^ 2).toNNReal p.1 * subordinatorPDFReal α s p.2)
            else 0) (y, a)) =
        (Ioi (0 : ℝ)).indicator (fun a ↦ ENNReal.ofReal
          (gaussianPDFReal 0 (a * σ₂ ^ 2).toNNReal y * subordinatorPDFReal α s a)) := by
      ext a; by_cases ha : 0 < a <;> simp [hy, ha]
    rw [hinner, lintegral_indicator measurableSet_Ioi,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_subGaussianObs_integrand hα hs hσ₂ y)
        (ae_of_all _ fun a ↦
          mul_nonneg (gaussianPDFReal_nonneg _ _ _) (subordinatorPDFReal_nonneg α s a))]
  · rw [Set.indicator_of_notMem hy]
    have hzero :
        (fun a : ℝ ↦ (S ×ˢ (univ : Set ℝ)).indicator
          (fun p : ℝ × ℝ ↦ if 0 < p.2 then
              ENNReal.ofReal
                (gaussianPDFReal 0 (p.2 * σ₂ ^ 2).toNNReal p.1 * subordinatorPDFReal α s p.2)
            else 0) (y, a)) = fun _ ↦ 0 := by ext a; simp [hy]
    rw [hzero, lintegral_zero]

/-- Explicit equality form of `hasLaw_subGaussianY_withDensity`: the pushforward law `P.map Y`
equals `volume.withDensity (fun y ↦ ENNReal.ofReal (subGaussianObsPDFReal α s σ₂ y))`. -/
theorem map_subGaussianY_eq_withDensity {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)}
    {α : ℝ} (hα : α ∈ Ioo 0 2) {s : ℝ≥0} (hs : 0 < s) {ρ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1)
    (hA : HasLaw A (subordinatorMeasure α s) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P) :
    P.map (subGaussianY A (fun ω ↦ G ω 1)) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (subGaussianObsPDFReal α s σ₂ y)) :=
  (hasLaw_subGaussianY_withDensity hα hs hσ₂ hρ hA hG hind).map_eq

/-- Disintegration of the joint law of `(Y, A)` into `P.map Y` and `subordinatorCondKernel`. -/
theorem map_subGaussianYA_eq_compProd {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)}
    {α : ℝ} (hα : α ∈ Ioo 0 2) {s : ℝ≥0} (hs : 0 < s) {ρ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1)
    (hA : HasLaw A (subordinatorMeasure α s) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P) :
    P.map (fun ω ↦ (subGaussianY A (fun ω ↦ G ω 1) ω, A ω)) =
      (P.map (subGaussianY A (fun ω ↦ G ω 1))) ⊗ₘ subordinatorCondKernel α s σ₂ := by
  let _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hY := hasLaw_subGaussianY_withDensity hα hs hσ₂ hρ hA hG hind
  let _ : IsProbabilityMeasure (P.map (subGaussianY A (fun ω ↦ G ω 1))) :=
    isProbabilityMeasure_map_ae hY.aemeasurable
  ext E hE
  rw [map_subGaussianYA_apply hα hs hσ₂ hρ hA hG hind hE,
    Measure.compProd_apply hE, hY.map_eq,
    lintegral_withDensity_eq_lintegral_mul _
      (f := fun y ↦ ENNReal.ofReal (subGaussianObsPDFReal α s σ₂ y))
      (ENNReal.measurable_ofReal.comp (measurable_subGaussianObsPDFReal α s σ₂))
      (Kernel.measurable_kernel_prodMk_left hE)]
  refine lintegral_congr fun y ↦ ?_
  have hEy : MeasurableSet (Prod.mk y ⁻¹' E) :=
    hE.preimage (measurable_const.prodMk measurable_id)
  rw [Pi.mul_apply, subordinatorCondKernel_apply, subordinatorCondMeasure_apply,
    withDensity_apply _ hEy, ← lintegral_indicator hEy,
    ← lintegral_const_mul _
      (f := (Prod.mk y ⁻¹' E).indicator
        (fun a ↦ ENNReal.ofReal (subordinatorCondPDFReal α s σ₂ y a)))
      ((ENNReal.measurable_ofReal.comp (measurable_subordinatorCondPDFReal α s σ₂ y)).indicator
        hEy)]
  refine lintegral_congr fun a ↦ ?_
  by_cases hya : (y, a) ∈ E
  · have hya' : a ∈ Prod.mk y ⁻¹' E := hya
    simp only [Set.indicator_of_mem hya, Set.indicator_of_mem hya', subordinatorCondPDFReal_apply]
    by_cases ha : 0 < a
    · simp only [ha, ↓reduceIte]
      have hobs := subGaussianObsPDFReal_pos hα hs hσ₂ y
      rw [← ENNReal.ofReal_mul hobs.le, mul_div_cancel₀ _ hobs.ne']
    · simp [ha]
  · have hya' : a ∉ Prod.mk y ⁻¹' E := hya
    simp [Set.indicator_of_notMem hya, Set.indicator_of_notMem hya']

/-- The regular conditional distribution `condDistrib A Y P` of `A` given `Y = √A G₂` agrees
almost everywhere under `P.map Y` with `subordinatorCondKernel α s σ₂`. -/
theorem condDistrib_subGaussianA_ae_eq [IsFiniteMeasure P]
    {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)}
    {α : ℝ} (hα : α ∈ Ioo 0 2) {s : ℝ≥0} (hs : 0 < s) {ρ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1)
    (hA : HasLaw A (subordinatorMeasure α s) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P) :
    condDistrib A (subGaussianY A (fun ω ↦ G ω 1)) P =ᵐ[P.map (subGaussianY A (fun ω ↦ G ω 1))]
      subordinatorCondKernel α s σ₂ := by
  let _ : IsMarkovKernel (subordinatorCondKernel α s σ₂) :=
    isMarkovKernel_subordinatorCondKernel hα hs hσ₂
  have hY := hasLaw_subGaussianY_withDensity hα hs hσ₂ hρ hA hG hind
  exact condDistrib_ae_eq_of_measure_eq_compProd hY.aemeasurable hA.aemeasurable
    (map_subGaussianYA_eq_compProd hα hs hσ₂ hρ hA hG hind)

end SubordinatorCondDistrib

section ConditionalRepresentation

variable {Ω : Type*}

/-- Pointwise stochastic representation of `X = √A G₁` via the orthogonal residual
`Z = G₁ - β G₂`: `X ω = β Y ω + √(A ω) Z ω`. -/
theorem subGaussianX_eq_condRep (ρ σ₁ σ₂ : ℝ) (A : Ω → ℝ)
    (G : Ω → EuclideanSpace ℝ (Fin 2)) (ω : Ω) :
    subGaussianX A (fun ω ↦ G ω 0) ω =
      subGaussianSlope ρ σ₁ σ₂ * subGaussianY A (fun ω ↦ G ω 1) ω +
        Real.sqrt (A ω) * subGaussianOrthogResidual ρ σ₁ σ₂ G ω := by
  simp only [subGaussianX_apply, subGaussianY_apply, subGaussianOrthogResidual_apply]; ring

/-- Conditioned on `(Y = y, A = a)` with `0 ≤ a`, the affine map `z ↦ β y + √a * z` pushes the
residual Gaussian law `N(0, τ²)` forward to `N(β y, a τ²)`. -/
theorem map_subGaussianCondYA (ρ σ₁ σ₂ y : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 (subGaussianCondVar ρ σ₁)).map
      (fun z ↦ subGaussianSlope ρ σ₁ σ₂ * y + Real.sqrt a * z) =
      gaussianReal (subGaussianSlope ρ σ₁ σ₂ * y)
        (a * (subGaussianCondVar ρ σ₁ : ℝ)).toNNReal := by
  have hcomp : (fun z : ℝ ↦ subGaussianSlope ρ σ₁ σ₂ * y + Real.sqrt a * z) =
      (fun w ↦ subGaussianSlope ρ σ₁ σ₂ * y + w) ∘ (fun z ↦ Real.sqrt a * z) := by
    ext z; simp
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, gaussianReal_map_const_add]
  congr 1
  · ring
  · ext; simp [Real.sq_sqrt ha, Real.coe_toNNReal _ (mul_nonneg ha (NNReal.coe_nonneg _))]

/-- Standardized normal form of `\eqref{eq:condYA}`: for `0 ≤ σ₁`, `|ρ| ≤ 1`, and `0 ≤ a`,
pushing `N(0, 1)` forward by `z ↦ β y + √a σ₁ √(1 - ρ²) z` yields
`N(β y, a σ₁² (1 - ρ²))`. -/
theorem map_subGaussianCondYA_stdNormal {ρ σ₁ : ℝ} (hσ₁ : 0 ≤ σ₁) (hρ : |ρ| ≤ 1)
    (σ₂ y : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 1).map
      (fun z ↦ subGaussianSlope ρ σ₁ σ₂ * y +
        Real.sqrt a * σ₁ * Real.sqrt (1 - ρ ^ 2) * z) =
      gaussianReal (subGaussianSlope ρ σ₁ σ₂ * y)
        (a * (subGaussianCondVar ρ σ₁ : ℝ)).toNNReal := by
  have hcomp : (fun z : ℝ ↦ subGaussianSlope ρ σ₁ σ₂ * y +
        Real.sqrt a * σ₁ * Real.sqrt (1 - ρ ^ 2) * z) =
      (fun w ↦ subGaussianSlope ρ σ₁ σ₂ * y + w) ∘
        (fun z ↦ Real.sqrt a * σ₁ * Real.sqrt (1 - ρ ^ 2) * z) := by
    ext z; simp
  have h1mρ : 0 ≤ 1 - ρ ^ 2 := by
    rw [← sq_abs ρ]
    nlinarith [abs_nonneg ρ]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, gaussianReal_map_const_add]
  congr 1
  · ring
  · ext
    simp [coe_subGaussianCondVar hρ, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt h1mρ,
      mul_nonneg ha (mul_nonneg (pow_nonneg hσ₁ 2) h1mρ)]
    ring

/-- Slicewise conditional stochastic representation `β y + √(A_y ω) * Z ω` of `X` given
`Y = y`. -/
def subGaussianCondRep (ρ σ₁ σ₂ y : ℝ) (A_y Z : Ω → ℝ) (ω : Ω) : ℝ :=
  subGaussianSlope ρ σ₁ σ₂ * y + Real.sqrt (A_y ω) * Z ω

theorem subGaussianCondRep_def (ρ σ₁ σ₂ y : ℝ) (A_y Z : Ω → ℝ) :
    subGaussianCondRep ρ σ₁ σ₂ y A_y Z =
      fun ω ↦ subGaussianSlope ρ σ₁ σ₂ * y + Real.sqrt (A_y ω) * Z ω := by rfl

@[simp, grind =]
theorem subGaussianCondRep_apply (ρ σ₁ σ₂ y : ℝ) (A_y Z : Ω → ℝ) (ω : Ω) :
    subGaussianCondRep ρ σ₁ σ₂ y A_y Z ω =
      subGaussianSlope ρ σ₁ σ₂ * y + Real.sqrt (A_y ω) * Z ω := by rfl

/-- For independent `A_y ~ μ_y` (almost surely nonnegative) and `Z ~ N(0, τ²)`, the
characteristic function of `subGaussianCondRep ρ σ₁ σ₂ y A_y Z` equals the average over `a ~ μ_y`
of the conditional Gaussian characteristic functions `charFun N(β y, a τ²)`. -/
theorem charFun_subGaussianCondRep [MeasurableSpace Ω] {P : Measure Ω} {A_y Z : Ω → ℝ}
    {μ_y : Measure ℝ} (ρ σ₁ σ₂ y : ℝ) (hA : HasLaw A_y μ_y P)
    (hZ : HasLaw Z (gaussianReal 0 (subGaussianCondVar ρ σ₁)) P)
    (hind : IndepFun A_y Z P) (hnonneg : ∀ᵐ a ∂μ_y, 0 ≤ a) (t : ℝ) :
    charFun (P.map (subGaussianCondRep ρ σ₁ σ₂ y A_y Z)) t =
      ∫ a, charFun (gaussianReal (subGaussianSlope ρ σ₁ σ₂ * y)
        (a * (subGaussianCondVar ρ σ₁ : ℝ)).toNNReal) t ∂μ_y := by
  let _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let _ : IsProbabilityMeasure μ_y := by
    rw [← hA.map_eq]; exact isProbabilityMeasure_map_ae hA.aemeasurable
  have hprod := (indepFun_iff_hasLaw_prodMk_prod hA hZ).mp hind
  have hcomp : subGaussianCondRep ρ σ₁ σ₂ y A_y Z =
      (fun p : ℝ × ℝ ↦ subGaussianSlope ρ σ₁ σ₂ * y + Real.sqrt p.1 * p.2) ∘
        (fun ω ↦ (A_y ω, Z ω)) := rfl
  have hmap : P.map (subGaussianCondRep ρ σ₁ σ₂ y A_y Z) =
      (μ_y.prod (gaussianReal 0 (subGaussianCondVar ρ σ₁))).map
        (fun p : ℝ × ℝ ↦ subGaussianSlope ρ σ₁ σ₂ * y + Real.sqrt p.1 * p.2) := by
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hprod.aemeasurable,
      hprod.map_eq]
  have hint : Integrable
      (fun p : ℝ × ℝ ↦ Complex.exp
        ((t : ℂ) * ((subGaussianSlope ρ σ₁ σ₂ * y + Real.sqrt p.1 * p.2 : ℝ) : ℂ) * Complex.I))
      (μ_y.prod (gaussianReal 0 (subGaussianCondVar ρ σ₁))) := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun p ↦ ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [hmap, charFun_apply_real, integral_map (by fun_prop) (by fun_prop), integral_prod _ hint]
  refine integral_congr_ae ?_
  filter_upwards [hnonneg] with a ha
  rw [← map_subGaussianCondYA ρ σ₁ σ₂ y ha, charFun_apply_real,
    integral_map (by fun_prop) (by fun_prop)]

/-- The conditional distribution of `X` given `Y = y` as the pushforward of
`(subordinatorCondMeasure α s σ₂ y).prod (gaussianReal 0 (subGaussianCondVar ρ σ₁))`
under `(a, z) ↦ β y + √a * z`. -/
def subGaussianCondMeasure (α : ℝ) (s : ℝ≥0) (ρ σ₁ σ₂ y : ℝ) : Measure ℝ :=
  ((subordinatorCondMeasure α s σ₂ y).prod (gaussianReal 0 (subGaussianCondVar ρ σ₁))).map
    (fun p : ℝ × ℝ ↦ subGaussianSlope ρ σ₁ σ₂ * y + Real.sqrt p.1 * p.2)

theorem subGaussianCondMeasure_def (α : ℝ) (s : ℝ≥0) (ρ σ₁ σ₂ : ℝ) :
    subGaussianCondMeasure α s ρ σ₁ σ₂ = fun y ↦
      ((subordinatorCondMeasure α s σ₂ y).prod (gaussianReal 0 (subGaussianCondVar ρ σ₁))).map
        (fun p : ℝ × ℝ ↦ subGaussianSlope ρ σ₁ σ₂ * y + Real.sqrt p.1 * p.2) := by rfl

@[simp, grind =]
theorem subGaussianCondMeasure_apply (α : ℝ) (s : ℝ≥0) (ρ σ₁ σ₂ y : ℝ) :
    subGaussianCondMeasure α s ρ σ₁ σ₂ y =
      ((subordinatorCondMeasure α s σ₂ y).prod (gaussianReal 0 (subGaussianCondVar ρ σ₁))).map
        (fun p : ℝ × ℝ ↦ subGaussianSlope ρ σ₁ σ₂ * y + Real.sqrt p.1 * p.2) := by rfl

/-- The Markov kernel `y ↦ subGaussianCondMeasure α s ρ σ₁ σ₂ y` giving the conditional
distribution of `X` given `Y = y`. -/
def subGaussianCondKernel (α : ℝ) (s : ℝ≥0) (ρ σ₁ σ₂ : ℝ) : Kernel ℝ ℝ :=
  ((Kernel.id ×ₖ subordinatorCondKernel α s σ₂) ×ₖ
      Kernel.const ℝ (gaussianReal 0 (subGaussianCondVar ρ σ₁))).map
    (fun p : (ℝ × ℝ) × ℝ ↦ subGaussianSlope ρ σ₁ σ₂ * p.1.1 + Real.sqrt p.1.2 * p.2)

theorem subGaussianCondKernel_def (α : ℝ) (s : ℝ≥0) (ρ σ₁ σ₂ : ℝ) :
    subGaussianCondKernel α s ρ σ₁ σ₂ =
      ((Kernel.id ×ₖ subordinatorCondKernel α s σ₂) ×ₖ
          Kernel.const ℝ (gaussianReal 0 (subGaussianCondVar ρ σ₁))).map
        (fun p : (ℝ × ℝ) × ℝ ↦ subGaussianSlope ρ σ₁ σ₂ * p.1.1 + Real.sqrt p.1.2 * p.2) := by rfl

@[simp, grind =]
theorem subGaussianCondKernel_apply (α : ℝ) (s : ℝ≥0) (ρ σ₁ σ₂ y : ℝ) :
    subGaussianCondKernel α s ρ σ₁ σ₂ y = subGaussianCondMeasure α s ρ σ₁ σ₂ y := by
  let Φ : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ subGaussianSlope ρ σ₁ σ₂ * p.1.1 + Real.sqrt p.1.2 * p.2
  have hΦ_meas : Measurable Φ := by fun_prop
  have hϕ_meas : Measurable
      (fun p : ℝ × ℝ ↦ subGaussianSlope ρ σ₁ σ₂ * y + Real.sqrt p.1 * p.2) := by fun_prop
  rw [subGaussianCondKernel_def, Kernel.map_apply _ hΦ_meas, Kernel.prod_apply, Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, subGaussianCondMeasure_apply]
  have hsf : SFinite (subordinatorCondMeasure α s σ₂ y) := by
    rw [← subordinatorCondKernel_apply]; infer_instance
  rw [subordinatorCondKernel_apply]
  ext S hS
  rw [Measure.map_apply hΦ_meas hS, Measure.map_apply hϕ_meas hS,
    Measure.prod_apply (hΦ_meas hS), Measure.prod_apply (hϕ_meas hS),
    lintegral_prod _ (measurable_measure_prodMk_left (hΦ_meas hS)).aemeasurable,
    lintegral_dirac' _ ((measurable_measure_prodMk_left (hΦ_meas hS)).lintegral_prod_right')]
  rfl

/-- For `α ∈ (0, 2)`, `0 < s`, and `0 < σ₂`, `subGaussianCondKernel α s ρ σ₁ σ₂` is a Markov
kernel. -/
theorem isMarkovKernel_subGaussianCondKernel {α : ℝ} (hα : α ∈ Ioo 0 2)
    {s : ℝ≥0} (hs : 0 < s) (ρ σ₁ : ℝ) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) :
    IsMarkovKernel (subGaussianCondKernel α s ρ σ₁ σ₂) := by
  refine ⟨fun y ↦ ?_⟩
  rw [subGaussianCondKernel_apply, subGaussianCondMeasure_apply]
  let _ : IsProbabilityMeasure (subordinatorCondMeasure α s σ₂ y) :=
    isProbabilityMeasure_subordinatorCondMeasure hα hs hσ₂ y
  exact isProbabilityMeasure_map_ae (by fun_prop)

/-- Disintegration of the joint law of `(Y, X)` into `P.map Y` and `subGaussianCondKernel`. -/
theorem map_subGaussianYX_eq_compProd [MeasurableSpace Ω] {P : Measure Ω}
    {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)}
    {α : ℝ} (hα : α ∈ Ioo 0 2) {s : ℝ≥0} (hs : 0 < s) {ρ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1)
    (hA : HasLaw A (subordinatorMeasure α s) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P) :
    P.map (fun ω ↦ (subGaussianY A (fun ω ↦ G ω 1) ω, subGaussianX A (fun ω ↦ G ω 0) ω)) =
      (P.map (subGaussianY A (fun ω ↦ G ω 1))) ⊗ₘ subGaussianCondKernel α s ρ σ₁ σ₂ := by
  let _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  let _ : IsProbabilityMeasure (subordinatorMeasure α s) :=
    isProbabilityMeasure_subordinatorMeasure hα s
  let _ : IsMarkovKernel (subordinatorCondKernel α s σ₂) :=
    isMarkovKernel_subordinatorCondKernel hα hs hσ₂
  let _ : IsMarkovKernel (subGaussianCondKernel α s ρ σ₁ σ₂) :=
    isMarkovKernel_subGaussianCondKernel hα hs ρ σ₁ hσ₂
  have hY := hasLaw_subGaussianY_withDensity hα hs hσ₂ hρ hA hG hind
  let _ : IsProbabilityMeasure (P.map (subGaussianY A (fun ω ↦ G ω 1))) :=
    isProbabilityMeasure_map_ae hY.aemeasurable
  have hZ := hasLaw_subGaussian_orthogResidual hσ₂ hρ hG
  have hindAG₂_Z := indepFun_subGaussian_AG2_orthogResidual hσ₂ hρ hA hG hind
  have hindYA_Z : IndepFun (fun ω ↦ (subGaussianY A (fun ω ↦ G ω 1) ω, A ω))
      (subGaussianOrthogResidual ρ σ₁ σ₂ G) P := by
    let ψ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (Real.sqrt p.1 * p.2, p.1)
    have hψ : Measurable ψ := by fun_prop
    have hcomp_ψ : (fun ω ↦ (subGaussianY A (fun ω ↦ G ω 1) ω, A ω)) =
        ψ ∘ (fun ω ↦ (A ω, G ω 1)) := by ext ω <;> simp [ψ, subGaussianY_apply]
    rw [hcomp_ψ]
    exact hindAG₂_Z.comp hψ measurable_id
  have hYA_law : HasLaw (fun ω ↦ (subGaussianY A (fun ω ↦ G ω 1) ω, A ω))
      ((P.map (subGaussianY A (fun ω ↦ G ω 1))) ⊗ₘ subordinatorCondKernel α s σ₂) P :=
    ⟨hY.aemeasurable.prodMk hA.aemeasurable, map_subGaussianYA_eq_compProd hα hs hσ₂ hρ hA hG hind⟩
  have hYAZ := (indepFun_iff_hasLaw_prodMk_prod hYA_law hZ).mp hindYA_Z
  let Ψ : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun p ↦
    (p.1.1, subGaussianSlope ρ σ₁ σ₂ * p.1.1 + Real.sqrt p.1.2 * p.2)
  have hΨ_meas : Measurable Ψ := by fun_prop
  have hcomp :
      (fun ω ↦ (subGaussianY A (fun ω ↦ G ω 1) ω, subGaussianX A (fun ω ↦ G ω 0) ω)) =
        Ψ ∘ (fun ω ↦ ((subGaussianY A (fun ω ↦ G ω 1) ω, A ω),
          subGaussianOrthogResidual ρ σ₁ σ₂ G ω)) := by
    ext ω
    · rfl
    · exact subGaussianX_eq_condRep ρ σ₁ σ₂ A G ω
  have hmap_eq :
      P.map (fun ω ↦ (subGaussianY A (fun ω ↦ G ω 1) ω, subGaussianX A (fun ω ↦ G ω 0) ω)) =
        (((P.map (subGaussianY A (fun ω ↦ G ω 1))) ⊗ₘ subordinatorCondKernel α s σ₂).prod
          (gaussianReal 0 (subGaussianCondVar ρ σ₁))).map Ψ := by
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hΨ_meas.aemeasurable hYAZ.aemeasurable,
      hYAZ.map_eq]
  ext E hE
  rw [hmap_eq, Measure.map_apply hΨ_meas hE, Measure.prod_apply (hΨ_meas hE),
    Measure.lintegral_compProd (measurable_measure_prodMk_left (hΨ_meas hE)),
    Measure.compProd_apply hE]
  refine lintegral_congr fun y ↦ ?_
  have hEy : MeasurableSet (Prod.mk y ⁻¹' E) :=
    hE.preimage (measurable_const.prodMk measurable_id)
  have hϕ_meas : Measurable
      (fun p : ℝ × ℝ ↦ subGaussianSlope ρ σ₁ σ₂ * y + Real.sqrt p.1 * p.2) := by fun_prop
  rw [subGaussianCondKernel_apply, subGaussianCondMeasure_apply, Measure.map_apply hϕ_meas hEy,
    Measure.prod_apply (hϕ_meas hEy), subordinatorCondKernel_apply]
  rfl

/-- Conditional distribution of `X` given `Y`: `condDistrib X Y P` agrees almost everywhere under
`P.map Y` with `subGaussianCondKernel α s ρ σ₁ σ₂`. -/
theorem condDistrib_subGaussianX_ae_eq [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)}
    {α : ℝ} (hα : α ∈ Ioo 0 2) {s : ℝ≥0} (hs : 0 < s) {ρ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1)
    (hA : HasLaw A (subordinatorMeasure α s) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P) :
    condDistrib (subGaussianX A (fun ω ↦ G ω 0)) (subGaussianY A (fun ω ↦ G ω 1)) P
      =ᵐ[P.map (subGaussianY A (fun ω ↦ G ω 1))] subGaussianCondKernel α s ρ σ₁ σ₂ := by
  let _ : IsMarkovKernel (subGaussianCondKernel α s ρ σ₁ σ₂) :=
    isMarkovKernel_subGaussianCondKernel hα hs ρ σ₁ hσ₂
  have hY := hasLaw_subGaussianY_withDensity hα hs hσ₂ hρ hA hG hind
  have hG₁ := hasLaw_subGaussian_G1_coord hρ hG
  have hX_ae : AEMeasurable (subGaussianX A (fun ω ↦ G ω 0)) P := by
    rw [subGaussianX_def]
    exact (Real.continuous_sqrt.measurable.comp_aemeasurable hA.aemeasurable).mul hG₁.aemeasurable
  exact condDistrib_ae_eq_of_measure_eq_compProd hY.aemeasurable hX_ae
    (map_subGaussianYX_eq_compProd hα hs hσ₂ hρ hA hG hind)

/-- Conditional representation of `X` given `Y` directly in terms of `condDistrib A Y P`: for
`P.map Y`-almost every `y`,
`condDistrib X Y P y = ((condDistrib A Y P y) × N(0, σ₁² (1 - ρ²))).map ((a, z) ↦ β y + √a z)`. -/
theorem condDistrib_subGaussianX_ae_eq_condRep [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)}
    {α : ℝ} (hα : α ∈ Ioo 0 2) {s : ℝ≥0} (hs : 0 < s) {ρ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1)
    (hA : HasLaw A (subordinatorMeasure α s) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P) :
    ∀ᵐ y ∂(P.map (subGaussianY A (fun ω ↦ G ω 1))),
      condDistrib (subGaussianX A (fun ω ↦ G ω 0)) (subGaussianY A (fun ω ↦ G ω 1)) P y =
        ((condDistrib A (subGaussianY A (fun ω ↦ G ω 1)) P y).prod
          (gaussianReal 0 (subGaussianCondVar ρ σ₁))).map
          (fun p : ℝ × ℝ ↦ subGaussianSlope ρ σ₁ σ₂ * y + Real.sqrt p.1 * p.2) := by
  filter_upwards [condDistrib_subGaussianX_ae_eq hα hs hσ₂ hρ hA hG hind,
    condDistrib_subGaussianA_ae_eq hα hs hσ₂ hρ hA hG hind] with y hyX hyA
  rw [hyX, hyA, subGaussianCondKernel_apply, subGaussianCondMeasure_apply,
    subordinatorCondKernel_apply]

/-- Lemma 1 (`\label{lem:condrep}`) instantiated at the canonical subordinator scale
`s = subordinatorCosScale α = cos(π α / 4) ^ (2 / α)`. -/
theorem condDistrib_subGaussianX_ae_eq_condRep_cosScale {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)}
    {α : ℝ} (hα : α ∈ Ioo 0 2) {ρ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1)
    (hA : HasLaw A (subordinatorMeasure α (subordinatorCosScale α)) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P) :
    ∀ᵐ y ∂(P.map (subGaussianY A (fun ω ↦ G ω 1))),
      condDistrib (subGaussianX A (fun ω ↦ G ω 0)) (subGaussianY A (fun ω ↦ G ω 1)) P y =
        ((condDistrib A (subGaussianY A (fun ω ↦ G ω 1)) P y).prod
          (gaussianReal 0 (subGaussianCondVar ρ σ₁))).map
          (fun p : ℝ × ℝ ↦ subGaussianSlope ρ σ₁ σ₂ * y + Real.sqrt p.1 * p.2) :=
  condDistrib_subGaussianX_ae_eq_condRep hα (subordinatorCosScale_pos hα) hσ₂ hρ hA hG hind

end ConditionalRepresentation

section ResidualIntegrability

/-- For `α ∈ (0, 2)`, `0 < s`, and `0 < σ₂`, `a ↦ √a * subordinatorCondPDFReal α s σ₂ y a` is
integrable on `ℝ`. -/
theorem integrable_sqrt_mul_subordinatorCondPDFReal {α : ℝ} (hα : α ∈ Ioo 0 2)
    {s : ℝ≥0} (hs : 0 < s) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (y : ℝ) :
    Integrable (fun a : ℝ ↦ Real.sqrt a * subordinatorCondPDFReal α s σ₂ y a) := by
  have hbound := (integrable_subordinatorPDFReal α s).const_mul
    ((Real.sqrt (2 * Real.pi) * σ₂)⁻¹ / subGaussianObsPDFReal α s σ₂ y)
  have hmeas : Measurable (fun a : ℝ ↦ Real.sqrt a * subordinatorCondPDFReal α s σ₂ y a) :=
    Real.continuous_sqrt.measurable.mul (measurable_subordinatorCondPDFReal α s σ₂ y)
  refine hbound.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun a ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (Real.sqrt_nonneg a) (subordinatorCondPDFReal_nonneg hα hs hσ₂ y a))]
  have hobs_pos := subGaussianObsPDFReal_pos hα hs hσ₂ y
  rw [subordinatorCondPDFReal_apply]
  split_ifs with ha
  · calc Real.sqrt a *
          ((gaussianPDFReal 0 (a * σ₂ ^ 2).toNNReal y * subordinatorPDFReal α s a) /
            subGaussianObsPDFReal α s σ₂ y)
        = (Real.sqrt a * gaussianPDFReal 0 (a * σ₂ ^ 2).toNNReal y) *
            subordinatorPDFReal α s a / subGaussianObsPDFReal α s σ₂ y := by ring
      _ ≤ (Real.sqrt (2 * Real.pi) * σ₂)⁻¹ * subordinatorPDFReal α s a /
            subGaussianObsPDFReal α s σ₂ y :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (sqrt_mul_gaussianPDFReal_zero_le hσ₂ ha)
              (subordinatorPDFReal_nonneg α s a)) hobs_pos.le
      _ = ((Real.sqrt (2 * Real.pi) * σ₂)⁻¹ / subGaussianObsPDFReal α s σ₂ y) *
            subordinatorPDFReal α s a := by ring
  · rw [mul_zero]
    exact mul_nonneg (div_nonneg (by positivity) hobs_pos.le) (subordinatorPDFReal_nonneg α s a)

/-- For `α ∈ (0, 2)`, `0 < s`, and `0 < σ₂`, `a ↦ √a` is integrable with respect to
`subordinatorCondMeasure α s σ₂ y`. -/
theorem integrable_sqrt_subordinatorCondMeasure {α : ℝ} (hα : α ∈ Ioo 0 2)
    {s : ℝ≥0} (hs : 0 < s) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (y : ℝ) :
    Integrable Real.sqrt (subordinatorCondMeasure α s σ₂ y) := by
  rw [subordinatorCondMeasure_apply,
    integrable_withDensity_ofReal_iff (measurable_subordinatorCondPDFReal α s σ₂ y).aemeasurable
      (ae_of_all _ (subordinatorCondPDFReal_nonneg hα hs hσ₂ y))]
  simpa only [smul_eq_mul, mul_comm] using integrable_sqrt_mul_subordinatorCondPDFReal hα hs hσ₂ y

/-- Absolute first moment of a centered one-dimensional Gaussian `N(0, v)`:
`∫ z, |z| ∂(gaussianReal 0 v) = √v * √(2 / π)`. -/
theorem integral_abs_gaussianReal_zero (v : ℝ≥0) :
    ∫ z, |z| ∂(gaussianReal 0 v) = Real.sqrt (v : ℝ) * Real.sqrt (2 / Real.pi) := by
  rw [integral_abs_gaussianReal v]
  have h1 : 2 * (v : ℝ) / Real.pi = (v : ℝ) * (2 / Real.pi) := by ring
  rw [h1, Real.sqrt_mul v.coe_nonneg]

/-- Absolute first moment of the centered Gaussian residual `Z ~ N(0, σ₁² (1 - ρ²))`:
`E[|Z|] = σ₁ * √(2 (1 - ρ²) / π)`. -/
theorem integral_abs_subGaussian_Z {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {ρ σ₁ : ℝ} (hσ₁ : 0 ≤ σ₁) (hρ : |ρ| ≤ 1)
    (hZ : HasLaw Z (gaussianReal 0 (subGaussianCondVar ρ σ₁)) P) :
    ∫ ω, |Z ω| ∂P = σ₁ * Real.sqrt (2 * (1 - ρ ^ 2) / Real.pi) := by
  rw [← integral_map hZ.aemeasurable (by fun_prop), hZ.map_eq,
    integral_abs_gaussianReal, coe_subGaussianCondVar hρ]
  have h1 : 2 * (σ₁ ^ 2 * (1 - ρ ^ 2)) / Real.pi = σ₁ ^ 2 * (2 * (1 - ρ ^ 2) / Real.pi) := by ring
  rw [h1, Real.sqrt_mul (sq_nonneg σ₁), Real.sqrt_sq hσ₁]

/-- Integrability of `(a, z) ↦ √a * z` on
`(subordinatorCondMeasure α s σ₂ y).prod (gaussianReal 0 (subGaussianCondVar ρ σ₁))`. -/
theorem integrable_subGaussian_residual_prod {α : ℝ} (hα : α ∈ Ioo 0 2) {s : ℝ≥0} (hs : 0 < s)
    {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (ρ σ₁ y : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ Real.sqrt p.1 * p.2)
      ((subordinatorCondMeasure α s σ₂ y).prod (gaussianReal 0 (subGaussianCondVar ρ σ₁))) := by
  let _ : IsProbabilityMeasure (subordinatorCondMeasure α s σ₂ y) :=
    isProbabilityMeasure_subordinatorCondMeasure hα hs hσ₂ y
  exact (integrable_sqrt_subordinatorCondMeasure hα hs hσ₂ y).mul_prod
    ((memLp_id_gaussianReal 1).integrable le_rfl)

/-- Factored absolute first moment of `(a, z) ↦ √a * z` on
`(subordinatorCondMeasure α s σ₂ y).prod (gaussianReal 0 (subGaussianCondVar ρ σ₁))`. -/
theorem integral_abs_subGaussian_residual_prod {α : ℝ} (hα : α ∈ Ioo 0 2) {s : ℝ≥0} (hs : 0 < s)
    {ρ σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1) (y : ℝ) :
    ∫ p : ℝ × ℝ, |Real.sqrt p.1 * p.2|
        ∂((subordinatorCondMeasure α s σ₂ y).prod (gaussianReal 0 (subGaussianCondVar ρ σ₁))) =
      (∫ a, Real.sqrt a ∂(subordinatorCondMeasure α s σ₂ y)) *
        (σ₁ * Real.sqrt (2 * (1 - ρ ^ 2) / Real.pi)) := by
  let _ : IsProbabilityMeasure (subordinatorCondMeasure α s σ₂ y) :=
    isProbabilityMeasure_subordinatorCondMeasure hα hs hσ₂ y
  have hcongr : (fun p : ℝ × ℝ ↦ |Real.sqrt p.1 * p.2|) =
      fun p : ℝ × ℝ ↦ Real.sqrt p.1 * |p.2| := by
    ext p; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg p.1)]
  rw [hcongr, integral_prod_mul (f := Real.sqrt) (g := fun z : ℝ ↦ |z|),
    integral_abs_gaussianReal, coe_subGaussianCondVar hρ]
  have h1 : 2 * (σ₁ ^ 2 * (1 - ρ ^ 2)) / Real.pi = σ₁ ^ 2 * (2 * (1 - ρ ^ 2) / Real.pi) := by ring
  rw [h1, Real.sqrt_mul (sq_nonneg σ₁), Real.sqrt_sq hσ₁]

/-- For `P.map Y`-almost every `y`, `(a, z) ↦ √a * z` is integrable under
`(condDistrib A Y P y).prod (gaussianReal 0 (subGaussianCondVar ρ σ₁))`. -/
theorem integrable_subGaussian_residual_condDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)}
    {α : ℝ} (hα : α ∈ Ioo 0 2) {s : ℝ≥0} (hs : 0 < s) {ρ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1)
    (hA : HasLaw A (subordinatorMeasure α s) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P) :
    ∀ᵐ y ∂(P.map (subGaussianY A (fun ω ↦ G ω 1))),
      Integrable (fun p : ℝ × ℝ ↦ Real.sqrt p.1 * p.2)
        ((condDistrib A (subGaussianY A (fun ω ↦ G ω 1)) P y).prod
          (gaussianReal 0 (subGaussianCondVar ρ σ₁))) := by
  filter_upwards [condDistrib_subGaussianA_ae_eq hα hs hσ₂ hρ hA hG hind] with y hy
  rw [hy, subordinatorCondKernel_apply]
  exact integrable_subGaussian_residual_prod hα hs hσ₂ ρ σ₁ y

/-- For `P.map Y`-almost every `y`, the absolute first moment of `(a, z) ↦ √a * z` under
`(condDistrib A Y P y).prod (gaussianReal 0 (subGaussianCondVar ρ σ₁))` factors as
`(∫ a, √a ∂(condDistrib A Y P y)) * (σ₁ * √(2 (1 - ρ²) / π))`. -/
theorem integral_abs_subGaussian_residual_condDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)}
    {α : ℝ} (hα : α ∈ Ioo 0 2) {s : ℝ≥0} (hs : 0 < s) {ρ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1)
    (hA : HasLaw A (subordinatorMeasure α s) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P) :
    ∀ᵐ y ∂(P.map (subGaussianY A (fun ω ↦ G ω 1))),
      ∫ p : ℝ × ℝ, |Real.sqrt p.1 * p.2|
          ∂((condDistrib A (subGaussianY A (fun ω ↦ G ω 1)) P y).prod
            (gaussianReal 0 (subGaussianCondVar ρ σ₁))) =
        (∫ a, Real.sqrt a ∂(condDistrib A (subGaussianY A (fun ω ↦ G ω 1)) P y)) *
          (σ₁ * Real.sqrt (2 * (1 - ρ ^ 2) / Real.pi)) := by
  filter_upwards [condDistrib_subGaussianA_ae_eq hα hs hσ₂ hρ hA hG hind] with y hy
  rw [hy, subordinatorCondKernel_apply]
  exact integral_abs_subGaussian_residual_prod hα hs hσ₁ hσ₂ hρ y

/-- For `P.map Y`-almost every `y`, `x ↦ x - β y` is integrable under `condDistrib X Y P y`. -/
theorem integrable_subGaussian_centered_condDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)}
    {α : ℝ} (hα : α ∈ Ioo 0 2) {s : ℝ≥0} (hs : 0 < s) {ρ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1)
    (hA : HasLaw A (subordinatorMeasure α s) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P) :
    ∀ᵐ y ∂(P.map (subGaussianY A (fun ω ↦ G ω 1))),
      Integrable (fun x : ℝ ↦ x - subGaussianSlope ρ σ₁ σ₂ * y)
        (condDistrib (subGaussianX A (fun ω ↦ G ω 0)) (subGaussianY A (fun ω ↦ G ω 1)) P y) := by
  filter_upwards [condDistrib_subGaussianX_ae_eq hα hs hσ₂ hρ hA hG hind] with y hy
  rw [hy, subGaussianCondKernel_apply, subGaussianCondMeasure_apply,
    integrable_map_measure (by fun_prop) (by fun_prop)]
  have hcomp :
      ((fun x : ℝ ↦ x - subGaussianSlope ρ σ₁ σ₂ * y) ∘
        fun p : ℝ × ℝ ↦ subGaussianSlope ρ σ₁ σ₂ * y + Real.sqrt p.1 * p.2) =
      fun p : ℝ × ℝ ↦ Real.sqrt p.1 * p.2 := by ext p; simp
  rw [hcomp]
  exact integrable_subGaussian_residual_prod hα hs hσ₂ ρ σ₁ y

/-- For `P.map Y`-almost every `y`, `id` is integrable under `condDistrib X Y P y`. -/
theorem integrable_id_subGaussian_condDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)}
    {α : ℝ} (hα : α ∈ Ioo 0 2) {s : ℝ≥0} (hs : 0 < s) {ρ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1)
    (hA : HasLaw A (subordinatorMeasure α s) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P) :
    ∀ᵐ y ∂(P.map (subGaussianY A (fun ω ↦ G ω 1))),
      Integrable id
        (condDistrib (subGaussianX A (fun ω ↦ G ω 0)) (subGaussianY A (fun ω ↦ G ω 1)) P y) := by
  let _ : IsMarkovKernel (subGaussianCondKernel α s ρ σ₁ σ₂) :=
    isMarkovKernel_subGaussianCondKernel hα hs ρ σ₁ hσ₂
  filter_upwards [condDistrib_subGaussianX_ae_eq hα hs hσ₂ hρ hA hG hind,
    integrable_subGaussian_centered_condDistrib hα hs hσ₂ hρ hA hG hind] with y hy hcy
  have hprob : IsProbabilityMeasure
      (condDistrib (subGaussianX A (fun ω ↦ G ω 0)) (subGaussianY A (fun ω ↦ G ω 1)) P y) := by
    rw [hy]; infer_instance
  have hid : (id : ℝ → ℝ) =
      fun x ↦ (x - subGaussianSlope ρ σ₁ σ₂ * y) + subGaussianSlope ρ σ₁ σ₂ * y := by ext x; simp
  rw [hid]
  exact hcy.add (integrable_const _)

end ResidualIntegrability

end Papers.arxiv_2601_09554
