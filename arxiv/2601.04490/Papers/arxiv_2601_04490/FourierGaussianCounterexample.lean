module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armen Petrosyan, "A Weighted Kolmogorov
   Metric under Sub-Cubic Moments: Admissible Parameters and an Obstruction", arXiv:2601.04490
   (v2), https://arxiv.org/abs/2601.04490. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04490.Defs
public import Papers.arxiv_2601_04490.MetricAndWeights
public import Papers.arxiv_2601_04490.RegularVariationTail
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Gaussian + Symmetric Pareto Obstruction Witness and Fourier Lower Bound

Constructs the symmetric $\mathrm{Pareto}(1, 5/2)$ law and its convolution with $\mathcal{N}(0,1)$,
proving an $n^{-1/4}$ lower bound on `weightedKolmogorovMeasureDist h q` between the standardized
partial sums and $\mathcal{N}(0, 1)$ for every regular locally bounded exhaustion `h` and `q ≥ 0`.

## Main declarations

* `symParetoMeasure`, `isProbabilityMeasure_symParetoMeasure`, `symParetoMeasure_map_neg`,
  `integral_id_symParetoMeasure`, `integral_sq_symParetoMeasure`,
  `integrable_rpow_nine_quarters_symParetoMeasure`, `not_integrable_cube_symParetoMeasure`,
  `charFun_symParetoMeasure_im`, `charFun_symParetoMeasure_lower`.
* `gaussSymParetoMeasure`, `gaussSymParetoProb`, `gaussSymParetoRV`,
  `hasSubCubicMoment_gaussSymParetoRV`, `not_integrable_cube_gaussSymParetoRV`,
  `tail_gaussSymParetoMeasure_le`, `gaussSymParetoRV_tailRemainder_le`.
* `integral_charFun_re_gaussianReal_eq`, `integral_exp_neg_half_sq_eq_integral_cdf`,
  `charFun_stdPartialSum_gaussSymPareto_re`, `exists_lower_bound_integral_charFun_gaussSymPareto`,
  `exists_weightedKolmogorovMeasureDist_abs_gaussSymPareto_lower_bound`,
  `exists_weightedKolmogorovMeasureDist_gaussSymPareto_lower_bound`.

## Source correspondence

Staged source: `esson_born.tex` (`arXiv:2601.04490v2`), Appendix A
Items 1–2 (`esson_born.tex:573-583`), providing the obstruction witness for the retracted
`arXiv:2601.04490v1` claims (`thm:global-nhalf`, `cor:global`, and `prop:opt-beta-q`) at
$\delta = \eta = 1/4$.

## Formalization notes

Supports the verification of the retracted `arXiv:2601.04490v1` rate claims showing
`HasSubCubicMoment X P (1 / 4)` and $O(R^{-1/4})$ tail remainder decay do not yield
$O(n^{-1/2})$ convergence for any $q \ge 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_04490

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Topology ENNReal NNReal

/-! ### 1. Symmetric Pareto(1, 5/2) Distribution and Characteristic Function Lower Bound -/

/-- Symmetric $\mathrm{Pareto}(1, 5/2)$ probability measure on $\mathbb{R}$:
$\frac{1}{2} \mathrm{Pareto}(1, 5/2) + \frac{1}{2} (-\mathrm{Pareto}(1, 5/2))$. -/
def symParetoMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • paretoMeasure 1 (5 / 2) +
    (1 / 2 : ℝ≥0∞) • (paretoMeasure 1 (5 / 2)).map (fun x ↦ -x)

/-- Unfolding identity for `symParetoMeasure`. -/
lemma symParetoMeasure_def :
    symParetoMeasure = (1 / 2 : ℝ≥0∞) • paretoMeasure 1 (5 / 2) +
      (1 / 2 : ℝ≥0∞) • (paretoMeasure 1 (5 / 2)).map (fun x ↦ -x) := by rfl

/-- `symParetoMeasure` is a probability measure. -/
instance isProbabilityMeasure_symParetoMeasure : IsProbabilityMeasure symParetoMeasure := by
  have hprob := isProbabilityMeasure_paretoMeasure one_pos (by norm_num : (0 : ℝ) < 5 / 2)
  have _ : IsProbabilityMeasure ((paretoMeasure 1 (5 / 2)).map (fun x ↦ -x)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr hprob
  refine isProbabilityMeasure_iff.mpr ?_
  simp only [symParetoMeasure_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, measure_univ, mul_one, ENNReal.add_halves]

/-- `symParetoMeasure` is invariant under negation `x ↦ -x`. -/
theorem symParetoMeasure_map_neg : symParetoMeasure.map (fun x ↦ -x) = symParetoMeasure := by
  ext s hs
  simp only [symParetoMeasure_def, Measure.map_apply measurable_neg hs,
    Measure.map_apply measurable_neg (hs.preimage measurable_neg), Set.preimage_preimage, neg_neg,
    Set.preimage_id', FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [add_comm]

private lemma half_ennreal_ne_zero : (1 / 2 : ℝ≥0∞) ≠ 0 := by norm_num
private lemma half_ennreal_ne_top : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by norm_num
private lemma half_ennreal_toReal : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num

private lemma integrable_symParetoMeasure_iff {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf_sm : StronglyMeasurable f) :
    Integrable f symParetoMeasure ↔ Integrable f (paretoMeasure 1 (5 / 2)) ∧
      Integrable (fun x ↦ f (-x)) (paretoMeasure 1 (5 / 2)) := by
  rw [symParetoMeasure_def, integrable_add_measure,
    integrable_smul_measure half_ennreal_ne_zero half_ennreal_ne_top,
    integrable_smul_measure half_ennreal_ne_zero half_ennreal_ne_top]
  exact and_congr_right fun _ ↦
    integrable_map_measure hf_sm.aestronglyMeasurable measurable_neg.aemeasurable

private lemma integral_symParetoMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf_sm : StronglyMeasurable f) (hf : Integrable f (paretoMeasure 1 (5 / 2)))
    (hf_neg : Integrable (fun x ↦ f (-x)) (paretoMeasure 1 (5 / 2))) :
    ∫ x, f x ∂symParetoMeasure = (1 / 2 : ℝ) •
      (∫ x, f x ∂(paretoMeasure 1 (5 / 2)) + ∫ x, f (-x) ∂(paretoMeasure 1 (5 / 2))) := by
  have h1 := (integrable_smul_measure half_ennreal_ne_zero half_ennreal_ne_top).mpr hf
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • (paretoMeasure 1 (5 / 2)).map (fun x ↦ -x)) :=
    (integrable_smul_measure half_ennreal_ne_zero half_ennreal_ne_top).mpr
      ((integrable_map_measure hf_sm.aestronglyMeasurable measurable_neg.aemeasurable).mpr hf_neg)
  rw [symParetoMeasure_def, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, half_ennreal_toReal,
    integral_map measurable_neg.aemeasurable hf_sm.aestronglyMeasurable, smul_add]

/-- The symmetric $\mathrm{Pareto}(1, 5/2)$ distribution has mean zero. -/
theorem integral_id_symParetoMeasure : ∫ x, x ∂symParetoMeasure = 0 := by
  have hf : Integrable (fun x : ℝ ↦ x) (paretoMeasure 1 (5 / 2)) :=
    (integrable_id_paretoMeasure_iff one_pos (by norm_num)).mpr (by norm_num)
  rw [integral_symParetoMeasure_eq (f := fun x : ℝ ↦ x) continuous_id.stronglyMeasurable hf hf.neg,
    integral_neg, add_neg_cancel, smul_zero]

/-- The symmetric $\mathrm{Pareto}(1, 5/2)$ distribution has second moment equal to `5`. -/
theorem integral_sq_symParetoMeasure : ∫ x, x ^ 2 ∂symParetoMeasure = 5 := by
  have hf : Integrable (fun x : ℝ ↦ x ^ 2) (paretoMeasure 1 (5 / 2)) :=
    (integrable_sq_paretoMeasure_iff one_pos (by norm_num)).mpr (by norm_num)
  rw [integral_symParetoMeasure_eq (f := fun x : ℝ ↦ x ^ 2)
    (continuous_pow 2).stronglyMeasurable hf (by simpa only [neg_sq] using hf)]
  simp only [neg_sq]
  rw [integral_sq_paretoMeasure one_pos (by norm_num : (2 : ℝ) < 5 / 2)]; norm_num

/-- `|x| ^ (9 / 4 : ℝ)` is integrable with respect to `symParetoMeasure`. -/
theorem integrable_rpow_nine_quarters_symParetoMeasure :
    Integrable (fun x : ℝ ↦ |x| ^ (9 / 4 : ℝ)) symParetoMeasure := by
  have hp : Integrable (fun x : ℝ ↦ x ^ (9 / 4 : ℝ)) (paretoMeasure 1 (5 / 2)) :=
    (integrable_rpow_paretoMeasure_iff one_pos (by norm_num) (9 / 4)).mpr (by norm_num)
  have hsm : StronglyMeasurable (fun x : ℝ ↦ |x| ^ (9 / 4 : ℝ)) :=
    (continuous_abs.rpow_const (fun _ ↦ Or.inr (by norm_num))).stronglyMeasurable
  have hpos : Integrable (fun x : ℝ ↦ |x| ^ (9 / 4 : ℝ)) (paretoMeasure 1 (5 / 2)) := by
    refine hp.congr ?_
    filter_upwards [ae_paretoMeasure_mem_Ici 1 (5 / 2)] with x hx
    rw [abs_of_nonneg (zero_le_one.trans hx)]
  exact (integrable_symParetoMeasure_iff hsm).mpr ⟨hpos, by simpa only [abs_neg] using hpos⟩

/-- `|x| ^ 3` is not integrable with respect to `symParetoMeasure`. -/
theorem not_integrable_cube_symParetoMeasure :
    ¬ Integrable (fun x : ℝ ↦ |x| ^ 3) symParetoMeasure := by
  intro hint
  have hsm : StronglyMeasurable (fun x : ℝ ↦ |x| ^ 3) := (continuous_abs.pow 3).stronglyMeasurable
  have hpos := ((integrable_symParetoMeasure_iff hsm).mp hint).1
  have hrpow : Integrable (fun x : ℝ ↦ x ^ (3 : ℝ)) (paretoMeasure 1 (5 / 2)) := by
    refine hpos.congr ?_
    filter_upwards [ae_paretoMeasure_mem_Ici 1 (5 / 2)] with x hx
    rw [abs_of_nonneg (zero_le_one.trans hx), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hlt : (3 : ℝ) < 5 / 2 := (integrable_rpow_paretoMeasure_iff one_pos (by norm_num) 3).mp hrpow
  norm_num at hlt

private lemma integrable_cos_mul_pareto (t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.cos (t * x)) (paretoMeasure 1 (5 / 2)) := by
  have := isProbabilityMeasure_paretoMeasure one_pos (by norm_num : (0 : ℝ) < 5 / 2)
  exact Integrable.of_bound
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

/-- Exact cosine integral formula for `charFun symParetoMeasure t`. -/
theorem charFun_symParetoMeasure_eq_integral_cos (t : ℝ) :
    charFun symParetoMeasure t =
      ((∫ x, Real.cos (t * x) ∂(paretoMeasure 1 (5 / 2)) : ℝ) : ℂ) := by
  have := isProbabilityMeasure_paretoMeasure one_pos (by norm_num : (0 : ℝ) < 5 / 2)
  have hf0 (s : ℝ) : Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * ((s * x : ℝ) : ℂ) *
      Complex.I)) (paretoMeasure 1 (5 / 2)) := by
    refine Integrable.of_bound (Complex.continuous_exp.comp ((continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).mul
      continuous_const)).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
    rw [show (t : ℂ) * ((s * x : ℝ) : ℂ) * Complex.I = ((t * (s * x) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hf_sm : StronglyMeasurable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) :=
    (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).stronglyMeasurable
  have hf := by simpa only [one_mul] using hf0 1
  have hf_neg := by simpa only [neg_one_mul] using hf0 (-1)
  rw [charFun_apply_real, integral_symParetoMeasure_eq hf_sm hf hf_neg, ← integral_add hf hf_neg]
  have hsum : (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) +
      Complex.exp ((t : ℂ) * ((-x : ℝ) : ℂ) * Complex.I)) =
      fun x : ℝ ↦ (2 : ℝ) • ((Real.cos (t * x) : ℝ) : ℂ) := by
    ext x
    rw [show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show (t : ℂ) * ((-x : ℝ) : ℂ) * Complex.I = ((-(t * x) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    simp only [Complex.ofReal_neg, Complex.real_smul]; push_cast; ring
  rw [hsum, integral_smul, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  exact integral_ofReal

/-- The imaginary part of `charFun symParetoMeasure t` vanishes for every `t : ℝ`. -/
@[simp]
theorem charFun_symParetoMeasure_im (t : ℝ) : (charFun symParetoMeasure t).im = 0 := by
  rw [charFun_symParetoMeasure_eq_integral_cos, Complex.ofReal_im]

private lemma monotoneOn_cos_sub_one_add_sq_div_two :
    MonotoneOn (fun u : ℝ ↦ Real.cos u - 1 + u ^ 2 / 2) (Set.Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    ((Real.continuous_cos.sub continuous_const).add ((continuous_pow 2).div_const 2)).continuousOn
    ((Real.differentiable_cos.sub_const _).add
      ((differentiable_pow 2).div_const 2)).differentiableOn fun x hx ↦ ?_
  have hd : HasDerivAt (fun u : ℝ ↦ Real.cos u - 1 + u ^ 2 / 2)
      (-Real.sin x - 0 + (2 : ℕ) * x ^ (2 - 1) / 2) x :=
    ((Real.hasDerivAt_cos x).sub (hasDerivAt_const x (1 : ℝ))).add
      ((hasDerivAt_pow 2 x).div_const 2)
  rw [hd.deriv]; rw [interior_Ici] at hx
  have h1 : -Real.sin x - 0 + (2 : ℕ) * x ^ (2 - 1) / 2 = -Real.sin x + x := by norm_num
  linarith [Real.sin_le hx.le]

private lemma half_lt_cos_one : (1 / 2 : ℝ) < Real.cos 1 := by
  have hcos := Real.strictAntiOn_cos
    (show (1 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨zero_le_one, by linarith [Real.pi_gt_three]⟩)
    (show Real.pi / 3 ∈ Set.Icc 0 Real.pi from
      ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩)
    (by linarith [Real.pi_gt_three] : (1 : ℝ) < Real.pi / 3)
  rwa [Real.cos_pi_div_three] at hcos

/-- Quadratic-plus-$|t|^{5/2}$ lower bound on the characteristic function of `symParetoMeasure`
for all `|t| ≤ 1`. -/
theorem charFun_symParetoMeasure_lower :
    ∃ c₁ > 0, ∀ t : ℝ, |t| ≤ 1 →
      1 - 5 / 2 * t ^ 2 + c₁ * |t| ^ (5 / 2 : ℝ) ≤ (charFun symParetoMeasure t).re := by
  have hprob := isProbabilityMeasure_paretoMeasure one_pos (by norm_num : (0 : ℝ) < 5 / 2)
  let c₀ : ℝ := Real.cos 1 - 1 / 2
  have hc₀ : 0 < c₀ := sub_pos.mpr half_lt_cos_one
  have h2pow : (2 : ℝ) ^ (-5 / 2 : ℝ) < 1 := by
    rw [show (-5 / 2 : ℝ) = -(5 / 2 : ℝ) by norm_num, Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two (by norm_num))
  let c₁ : ℝ := c₀ * (1 - (2 : ℝ) ^ (-5 / 2 : ℝ))
  refine ⟨c₁, mul_pos hc₀ (sub_pos.mpr h2pow), fun t ht ↦ ?_⟩
  rw [charFun_symParetoMeasure_eq_integral_cos, Complex.ofReal_re]
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [integral_const, probReal_univ]
  · have habs_pos : 0 < |t| := abs_pos.mpr ht0
    let g : ℝ → ℝ := fun x ↦ Real.cos (t * x) - 1 + t ^ 2 * x ^ 2 / 2
    have hg_nn (x : ℝ) : 0 ≤ g x := by
      dsimp only [g]; linarith [Real.one_sub_sq_div_two_le_cos (x := t * x),
        show (t * x) ^ 2 / 2 = t ^ 2 * x ^ 2 / 2 by ring]
    have h1_int : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (paretoMeasure 1 (5 / 2)) := integrable_const 1
    have h2_int : Integrable (fun x : ℝ ↦ t ^ 2 * x ^ 2 / 2) (paretoMeasure 1 (5 / 2)) :=
      (((integrable_sq_paretoMeasure_iff one_pos (by norm_num)).mpr (by norm_num)).const_mul
        (t ^ 2)).div_const 2
    have hcos_sub : Integrable (fun x : ℝ ↦ Real.cos (t * x) - 1) (paretoMeasure 1 (5 / 2)) :=
      (integrable_cos_mul_pareto t).sub h1_int
    have hg_int : Integrable g (paretoMeasure 1 (5 / 2)) := hcos_sub.add h2_int
    have hg_eq : ∫ x, g x ∂(paretoMeasure 1 (5 / 2)) =
        (∫ x, Real.cos (t * x) ∂(paretoMeasure 1 (5 / 2))) - (1 - 5 / 2 * t ^ 2) := by
      change ∫ x, ((Real.cos (t * x) - 1) + t ^ 2 * x ^ 2 / 2) ∂(paretoMeasure 1 (5 / 2)) = _
      rw [integral_add hcos_sub h2_int, integral_sub (integrable_cos_mul_pareto t) h1_int,
        integral_const, probReal_univ, smul_eq_mul, mul_one, integral_div, integral_const_mul,
        integral_sq_paretoMeasure one_pos (by norm_num : (2 : ℝ) < 5 / 2)]; ring
    let a : ℝ := |t|⁻¹
    have ha_ge : 1 ≤ a := (one_le_inv₀ habs_pos).mpr ht
    have hlow (x : ℝ) (hx : x ∈ Set.Icc a (2 * a)) : c₀ ≤ g x := by
      have hu_ge : 1 ≤ |t| * x := by
        simpa only [a, mul_inv_cancel₀ habs_pos.ne'] using
          mul_le_mul_of_nonneg_left hx.1 habs_pos.le
      have hcos_abs : Real.cos (t * x) = Real.cos (|t| * x) := by
        rcases le_total 0 t with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, neg_mul, Real.cos_neg]
      have hmono := monotoneOn_cos_sub_one_add_sq_div_two (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)
        (show |t| * x ∈ Set.Ici 0 from zero_le_one.trans hu_ge) hu_ge
      dsimp only [g]
      rw [hcos_abs, show t ^ 2 * x ^ 2 / 2 = (|t| * x) ^ 2 / 2 by rw [mul_pow, sq_abs]]
      linarith [show c₀ = Real.cos 1 - 1 + 1 ^ 2 / 2 by dsimp only [c₀]; ring]
    have hIcc_le := setIntegral_mono_on (integrable_const c₀).integrableOn
      hg_int.integrableOn measurableSet_Icc hlow
    have hcdf_ge (u : ℝ) (hu : 1 ≤ u) :
        cdf (paretoMeasure 1 (5 / 2)) u = 1 - (1 / u) ^ (5 / 2 : ℝ) := by
      rw [cdf_paretoMeasure_eq one_pos (by norm_num),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)]
    have hmeas_Ioc : (paretoMeasure 1 (5 / 2)).real (Set.Ioc a (2 * a)) =
        (1 - (2 : ℝ) ^ (-5 / 2 : ℝ)) * |t| ^ (5 / 2 : ℝ) := by
      rw [Measure.measureReal_Ioc_eq_cdf_sub _ (by linarith), hcdf_ge a ha_ge,
        hcdf_ge (2 * a) (by linarith), show 1 / a = |t| from by simp only [a, one_div, inv_inv],
        show 1 / (2 * a) = 2⁻¹ * |t| from by simp only [a, one_div, mul_inv, inv_inv],
        Real.mul_rpow (by norm_num) habs_pos.le, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num)]
      ring_nf
    have hfinal : c₁ * |t| ^ (5 / 2 : ℝ) ≤ ∫ x, g x ∂(paretoMeasure 1 (5 / 2)) := by
      have h1 : c₁ * |t| ^ (5 / 2 : ℝ) ≤
          ∫ x in Set.Icc a (2 * a), c₀ ∂(paretoMeasure 1 (5 / 2)) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm _ c₀, show c₁ * |t| ^ (5 / 2 : ℝ) =
          c₀ * (paretoMeasure 1 (5 / 2)).real (Set.Ioc a (2 * a)) by
            rw [hmeas_Ioc]; dsimp only [c₁]; ring]
        exact mul_le_mul_of_nonneg_left (measureReal_mono Set.Ioc_subset_Icc_self) hc₀.le
      exact h1.trans (hIcc_le.trans (setIntegral_le_integral hg_int (ae_of_all _ hg_nn)))
    linarith [hg_eq]

/-! ### 2. Gaussian + Symmetric Pareto Obstruction Measure and i.i.d. Sequence -/

/-- The convolution law $\mathcal{N}(0, 1) * \mathrm{SymPareto}(1, 5/2)$. -/
def gaussSymParetoMeasure : Measure ℝ := (gaussianReal 0 1) ∗ symParetoMeasure

/-- Unfolding identity for `gaussSymParetoMeasure`. -/
lemma gaussSymParetoMeasure_def :
    gaussSymParetoMeasure = (gaussianReal 0 1) ∗ symParetoMeasure := by rfl

/-- Product probability space $(\mathbb{R}^{\mathbb{N}}, \mathbb{P})$ with marginals
`gaussSymParetoMeasure`. -/
def gaussSymParetoProb : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussSymParetoMeasure

/-- Unfolding identity for `gaussSymParetoProb`. -/
lemma gaussSymParetoProb_def :
    gaussSymParetoProb = Measure.infinitePi fun _ : ℕ ↦ gaussSymParetoMeasure := by rfl

/-- Coordinate i.i.d. random variables $X_j(\omega) := \omega(j)$ on `gaussSymParetoProb`. -/
def gaussSymParetoRV (j : ℕ) (ω : ℕ → ℝ) : ℝ := ω j

/-- Unfolding identity for `gaussSymParetoRV`. -/
lemma gaussSymParetoRV_def (j : ℕ) : gaussSymParetoRV j = fun ω ↦ ω j := by rfl

/-- Evaluation lemma for `gaussSymParetoRV`. -/
@[simp]
lemma gaussSymParetoRV_apply (j : ℕ) (ω : ℕ → ℝ) : gaussSymParetoRV j ω = ω j := by rfl

/-- `gaussSymParetoMeasure` is a probability measure. -/
instance isProbabilityMeasure_gaussSymParetoMeasure :
    IsProbabilityMeasure gaussSymParetoMeasure := by rw [gaussSymParetoMeasure_def]; infer_instance

/-- `gaussSymParetoProb` is a probability measure. -/
instance isProbabilityMeasure_gaussSymParetoProb :
    IsProbabilityMeasure gaussSymParetoProb := by rw [gaussSymParetoProb_def]; infer_instance

/-- Each coordinate `gaussSymParetoRV j` is measurable. -/
theorem measurable_gaussSymParetoRV (j : ℕ) : Measurable (gaussSymParetoRV j) :=
  measurable_pi_apply j

/-- Pushforward of `gaussSymParetoProb` along `gaussSymParetoRV j` is `gaussSymParetoMeasure`. -/
theorem map_gaussSymParetoRV (j : ℕ) :
    gaussSymParetoProb.map (gaussSymParetoRV j) = gaussSymParetoMeasure := by
  rw [gaussSymParetoProb_def, gaussSymParetoRV_def]
  exact Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ gaussSymParetoMeasure) j

/-- Each `gaussSymParetoRV j` has law `gaussSymParetoMeasure`. -/
theorem hasLaw_gaussSymParetoRV (j : ℕ) :
    HasLaw (gaussSymParetoRV j) gaussSymParetoMeasure gaussSymParetoProb :=
  ⟨(measurable_gaussSymParetoRV j).aemeasurable, map_gaussSymParetoRV j⟩

/-- The sequence `gaussSymParetoRV` is mutually independent under `gaussSymParetoProb`. -/
theorem iIndepFun_gaussSymParetoRV : iIndepFun gaussSymParetoRV gaussSymParetoProb := by
  rw [gaussSymParetoProb_def]
  exact iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ x) fun _ ↦ measurable_id

/-- All coordinates `gaussSymParetoRV j` are identically distributed. -/
theorem identDistrib_gaussSymParetoRV (j : ℕ) :
    IdentDistrib (gaussSymParetoRV j) (gaussSymParetoRV 0) gaussSymParetoProb gaussSymParetoProb :=
  ⟨(measurable_gaussSymParetoRV j).aemeasurable, (measurable_gaussSymParetoRV 0).aemeasurable, by
    rw [map_gaussSymParetoRV, map_gaussSymParetoRV]⟩

private lemma abs_add_rpow_le {r : ℝ} (hr : 0 ≤ r) (a b : ℝ) :
    |a + b| ^ r ≤ (2 : ℝ) ^ r * (|a| ^ r + |b| ^ r) := by
  have h1 := (Real.rpow_le_rpow (abs_nonneg _) (show |a + b| ≤ 2 * max |a| |b| by
    linarith [abs_add_le a b, le_max_left |a| |b|, le_max_right |a| |b|]) hr).trans_eq
    (Real.mul_rpow zero_le_two (le_max_of_le_left (abs_nonneg a)))
  have h2 : (max |a| |b|) ^ r ≤ |a| ^ r + |b| ^ r := by
    rcases le_total |a| |b| with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg a) r]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg b) r]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg zero_le_two r))

private lemma integrable_abs_pow_three_gaussianReal :
    Integrable (fun x : ℝ ↦ |x| ^ 3) (gaussianReal 0 1) := by
  have hmem : MemLp id (3 : ℕ) (gaussianReal 0 1) := by simpa using memLp_id_gaussianReal (3 : ℝ≥0)
  simpa only [Real.norm_eq_abs, id_eq] using hmem.integrable_norm_pow (by norm_num)

private lemma integrable_abs_rpow_of_le {μ : Measure ℝ} [IsFiniteMeasure μ] (p q : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p ≤ q) (h : Integrable (fun x : ℝ ↦ |x| ^ q) μ) :
    Integrable (fun x : ℝ ↦ |x| ^ p) μ :=
  (integrable_norm_rpow_of_le (f := fun x : ℝ ↦ x) continuous_id.aestronglyMeasurable hp hq hpq
    (by simpa only [Real.norm_eq_abs] using h)).congr
    (ae_of_all _ fun _ ↦ by simp only [Real.norm_eq_abs])

private lemma integrable_rpow_nine_quarters_gaussianReal :
    Integrable (fun x : ℝ ↦ |x| ^ (9 / 4 : ℝ)) (gaussianReal 0 1) :=
  integrable_abs_rpow_of_le (9 / 4) 3 (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [← Real.rpow_natCast, Nat.cast_ofNat] using
      integrable_abs_pow_three_gaussianReal)

/-- `|x| ^ (9 / 4 : ℝ)` is integrable with respect to `gaussSymParetoMeasure`. -/
theorem integrable_rpow_nine_quarters_gaussSymParetoMeasure :
    Integrable (fun x : ℝ ↦ |x| ^ (9 / 4 : ℝ)) gaussSymParetoMeasure := by
  rw [gaussSymParetoMeasure_def, integrable_conv_iff
    (continuous_abs.rpow_const (fun _ ↦ Or.inr (by norm_num))).aestronglyMeasurable]
  have h_ae (x : ℝ) : Integrable (fun y : ℝ ↦ |x + y| ^ (9 / 4 : ℝ)) symParetoMeasure := by
    refine (((integrable_const (|x| ^ (9 / 4 : ℝ))).add
      integrable_rpow_nine_quarters_symParetoMeasure).const_mul ((2 : ℝ) ^ (9 / 4 : ℝ))).mono'
      ((continuous_abs.comp (continuous_const.add continuous_id)).rpow_const
        (fun _ ↦ Or.inr (by norm_num))).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]; exact abs_add_rpow_le (by norm_num) x y
  refine ⟨ae_of_all _ h_ae, ?_⟩
  let I_sp : ℝ := ∫ y : ℝ, |y| ^ (9 / 4 : ℝ) ∂symParetoMeasure
  have hsm_int : AEStronglyMeasurable
      (fun x : ℝ ↦ ∫ y : ℝ, ‖|x + y| ^ (9 / 4 : ℝ)‖ ∂symParetoMeasure) (gaussianReal 0 1) :=
    (((continuous_abs.comp (continuous_fst.add continuous_snd)).rpow_const
      (fun _ ↦ Or.inr (by norm_num))).norm.stronglyMeasurable).integral_prod_right
      |>.aestronglyMeasurable
  refine ((integrable_rpow_nine_quarters_gaussianReal.add (integrable_const I_sp)).const_mul
    ((2 : ℝ) ^ (9 / 4 : ℝ))).mono' hsm_int (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact (integral_mono (h_ae x).norm
    (((integrable_const _).add integrable_rpow_nine_quarters_symParetoMeasure).const_mul _)
    fun y ↦ (Real.norm_of_nonneg (by positivity)).trans_le
      (abs_add_rpow_le (by norm_num) x y)).trans_eq
    (by
      simp only [Pi.add_apply]
      rw [integral_const_mul, integral_add (integrable_const _)
        integrable_rpow_nine_quarters_symParetoMeasure, integral_const, probReal_univ,
        smul_eq_mul, one_mul])

/-- `id : ℝ → ℝ` is integrable with respect to `gaussSymParetoMeasure`. -/
theorem integrable_id_gaussSymParetoMeasure : Integrable id gaussSymParetoMeasure :=
  (integrable_abs_rpow_of_le 1 (9 / 4) zero_le_one (by norm_num) (by norm_num)
    integrable_rpow_nine_quarters_gaussSymParetoMeasure).mono' continuous_id.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs])

private lemma integrable_sq_gaussSymParetoMeasure :
    Integrable (fun x : ℝ ↦ x ^ 2) gaussSymParetoMeasure := by
  simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs] using
    integrable_abs_rpow_of_le 2 (9 / 4) (by norm_num) (by norm_num) (by norm_num)
      integrable_rpow_nine_quarters_gaussSymParetoMeasure

private lemma integrable_id_symParetoMeasure : Integrable (fun y : ℝ ↦ y) symParetoMeasure :=
  (integrable_symParetoMeasure_iff continuous_id.stronglyMeasurable).mpr
    ⟨(integrable_id_paretoMeasure_iff one_pos (by norm_num)).mpr (by norm_num),
      ((integrable_id_paretoMeasure_iff one_pos (by norm_num)).mpr (by norm_num)).neg⟩

/-- `gaussSymParetoMeasure` has mean zero. -/
theorem integral_id_gaussSymParetoMeasure : ∫ x, x ∂gaussSymParetoMeasure = 0 := by
  rw [gaussSymParetoMeasure_def, integral_conv]
  · have hinner (x : ℝ) : ∫ y : ℝ, (x + y) ∂symParetoMeasure = x := by
      rw [integral_add (integrable_const x) integrable_id_symParetoMeasure, integral_const,
        probReal_univ, smul_eq_mul, one_mul, integral_id_symParetoMeasure, add_zero]
    simp_rw [hinner]; exact integral_id_gaussianReal
  · rw [← gaussSymParetoMeasure_def]; exact integrable_id_gaussSymParetoMeasure

/-- `gaussSymParetoMeasure` has variance equal to `6`. -/
theorem variance_id_gaussSymParetoMeasure : Var[id; gaussSymParetoMeasure] = 6 := by
  rw [variance_of_integral_eq_zero aemeasurable_id integral_id_gaussSymParetoMeasure]
  change ∫ x, x ^ 2 ∂gaussSymParetoMeasure = 6
  rw [gaussSymParetoMeasure_def, integral_conv]
  · have hsq_sp : Integrable (fun y : ℝ ↦ y ^ 2) symParetoMeasure :=
      (integrable_symParetoMeasure_iff (continuous_pow 2).stronglyMeasurable).mpr
        ⟨(integrable_sq_paretoMeasure_iff one_pos (by norm_num)).mpr (by norm_num), by
          simpa only [neg_sq] using (integrable_sq_paretoMeasure_iff one_pos (by norm_num)).mpr
            (by norm_num)⟩
    have hinner (x : ℝ) : ∫ y : ℝ, (x + y) ^ 2 ∂symParetoMeasure = x ^ 2 + 5 := by
      have hxy : Integrable (fun y : ℝ ↦ x ^ 2 + 2 * x * y) symParetoMeasure :=
        (integrable_const _).add (integrable_id_symParetoMeasure.const_mul _)
      rw [show (fun y : ℝ ↦ (x + y) ^ 2) = fun y : ℝ ↦ (x ^ 2 + 2 * x * y) + y ^ 2 by ext y; ring,
        integral_add hxy hsq_sp,
        integral_add (integrable_const _) (integrable_id_symParetoMeasure.const_mul _),
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
        integral_id_symParetoMeasure, mul_zero, add_zero, integral_sq_symParetoMeasure]
    have hsq_g : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
      simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs] using
        integrable_abs_rpow_of_le 2 3 (by norm_num) (by norm_num) (by norm_num)
          (by simpa only [← Real.rpow_natCast, Nat.cast_ofNat] using
            integrable_abs_pow_three_gaussianReal)
    have hvar_g : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
      have h := variance_of_integral_eq_zero (μ := gaussianReal 0 1) aemeasurable_id
        integral_id_gaussianReal
      rw [variance_id_gaussianReal] at h; simpa only [id_eq, NNReal.coe_one] using h.symm
    simp_rw [hinner]
    rw [integral_add hsq_g (integrable_const 5), hvar_g, integral_const, probReal_univ,
      smul_eq_mul, one_mul]; norm_num
  · rw [← gaussSymParetoMeasure_def]; exact integrable_sq_gaussSymParetoMeasure

/-- Each `gaussSymParetoRV j` has mean zero under `gaussSymParetoProb`. -/
theorem integral_gaussSymParetoRV (j : ℕ) : gaussSymParetoProb[gaussSymParetoRV j] = 0 := by
  calc gaussSymParetoProb[gaussSymParetoRV j]
      = ∫ x, id x ∂(gaussSymParetoProb.map (gaussSymParetoRV j)) :=
        (integral_map (measurable_gaussSymParetoRV j).aemeasurable
          continuous_id.aestronglyMeasurable).symm
    _ = ∫ x, x ∂gaussSymParetoMeasure := by rw [map_gaussSymParetoRV]; rfl
    _ = 0 := integral_id_gaussSymParetoMeasure

/-- Each `gaussSymParetoRV j` has variance `6` under `gaussSymParetoProb`. -/
theorem variance_gaussSymParetoRV (j : ℕ) : Var[gaussSymParetoRV j; gaussSymParetoProb] = 6 := by
  rw [← variance_id_map (measurable_gaussSymParetoRV j).aemeasurable, map_gaussSymParetoRV,
    variance_id_gaussSymParetoMeasure]

/-- The witness `gaussSymParetoRV 0` satisfies `HasSubCubicMoment` with `δ = 1 / 4`. -/
theorem hasSubCubicMoment_gaussSymParetoRV :
    HasSubCubicMoment (gaussSymParetoRV 0) gaussSymParetoProb (1 / 4) := by
  refine hasSubCubicMoment_iff.mpr ⟨by norm_num, by norm_num,
    (measurable_gaussSymParetoRV 0).aemeasurable, ?_, by rw [variance_gaussSymParetoRV]; norm_num⟩
  rw [integral_gaussSymParetoRV 0]; simp only [sub_zero]
  have hpow : Integrable (fun x : ℝ ↦ |x| ^ (2 + (1 / 4 : ℝ)))
      (gaussSymParetoProb.map (gaussSymParetoRV 0)) := by
    rw [map_gaussSymParetoRV, show (2 + (1 / 4 : ℝ)) = 9 / 4 by norm_num]
    exact integrable_rpow_nine_quarters_gaussSymParetoMeasure
  exact (integrable_map_measure
    (continuous_abs.rpow_const (fun _ ↦ Or.inr (by norm_num))).aestronglyMeasurable
    (measurable_gaussSymParetoRV 0).aemeasurable).mp hpow

/-- `|gaussSymParetoRV 0| ^ 3` is not integrable under `gaussSymParetoProb`. -/
theorem not_integrable_cube_gaussSymParetoRV :
    ¬ Integrable (fun ω ↦ |gaussSymParetoRV 0 ω| ^ 3) gaussSymParetoProb := by
  intro h
  have hmap : Integrable (fun x : ℝ ↦ |x| ^ 3) gaussSymParetoMeasure := by
    rw [← map_gaussSymParetoRV 0]
    exact (integrable_map_measure (continuous_abs.pow 3).aestronglyMeasurable
      (measurable_gaussSymParetoRV 0).aemeasurable).mpr h
  rw [gaussSymParetoMeasure_def, integrable_conv_iff (f := fun x : ℝ ↦ |x| ^ 3)
    (continuous_abs.pow 3).aestronglyMeasurable] at hmap
  obtain ⟨x₀, hx₀⟩ := hmap.1.exists
  apply not_integrable_cube_symParetoMeasure
  refine (((hx₀.add (integrable_const (|x₀| ^ 3))).const_mul (8 : ℝ))).mono'
    (continuous_abs.pow 3).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Pi.add_apply, Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
  have hbd := abs_add_rpow_le (r := (3 : ℝ)) (by norm_num) (x₀ + y) (-x₀)
  simp only [add_neg_cancel_comm, abs_neg] at hbd
  simpa only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show (2 : ℝ) ^ 3 = 8 by norm_num] using hbd

/-- Two-sided power tail bound `gaussSymParetoMeasure.real {y | x < |y|} ≤ C₀ * x ^ (-5 / 2)`
for sufficiently large `x`. -/
theorem tail_gaussSymParetoMeasure_le :
    ∃ C₀ > 0, ∀ᶠ x in atTop,
      gaussSymParetoMeasure.real {y : ℝ | x < |y|} ≤ C₀ * x ^ (-5 / 2 : ℝ) := by
  let M₃ : ℝ := ∫ u : ℝ, |u| ^ 3 ∂(gaussianReal 0 1)
  have hM₃_nn : 0 ≤ M₃ := integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3
  let C₀ : ℝ := (2 : ℝ) ^ (5 / 2 : ℝ) * (M₃ + 1)
  refine ⟨C₀, by positivity, (eventually_ge_atTop (2 : ℝ)).mono fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hx2_ge : 1 ≤ x / 2 := by linarith
  have hx2_pos : 0 < x / 2 := zero_lt_one.trans_le hx2_ge
  have hm (c : ℝ) : MeasurableSet {w : ℝ | c < |w|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hmeas_union : gaussSymParetoMeasure.real {z : ℝ | x < |z|} ≤
      (gaussianReal 0 1).real {u : ℝ | x / 2 < |u|} +
        symParetoMeasure.real {v : ℝ | x / 2 < |v|} := by
    let S : Set ℝ := {z : ℝ | x < |z|}
    let A : Set ℝ := {u : ℝ | x / 2 < |u|}
    let B : Set ℝ := {v : ℝ | x / 2 < |v|}
    have hpt (u v : ℝ) : S.indicator (1 : ℝ → ℝ≥0∞) (u + v) ≤
        A.indicator (1 : ℝ → ℝ≥0∞) u + B.indicator (1 : ℝ → ℝ≥0∞) v := by
      by_cases huv : u + v ∈ S
      · rw [Set.indicator_of_mem huv, Pi.one_apply]
        have htri : x < |u| + |v| := (show x < |u + v| from huv).trans_le (abs_add_le u v)
        rcases lt_or_ge (x / 2) |u| with hu | hu
        · rw [Set.indicator_of_mem hu, Pi.one_apply]; exact le_add_right le_rfl
        · rw [Set.indicator_of_mem (show v ∈ B by change x / 2 < |v|; linarith), Pi.one_apply]
          exact le_add_left le_rfl
      · rw [Set.indicator_of_notMem huv]; exact bot_le
    have hlin : gaussSymParetoMeasure S ≤ (gaussianReal 0 1) A + symParetoMeasure B := by
      rw [gaussSymParetoMeasure_def, ← lintegral_indicator_one (hm x),
        Measure.lintegral_conv (f := S.indicator (1 : ℝ → ℝ≥0∞)) (measurable_one.indicator (hm x))]
      calc ∫⁻ u, ∫⁻ v, S.indicator (1 : ℝ → ℝ≥0∞) (u + v) ∂symParetoMeasure ∂(gaussianReal 0 1)
          ≤ ∫⁻ u, ∫⁻ v, (A.indicator (1 : ℝ → ℝ≥0∞) u + B.indicator (1 : ℝ → ℝ≥0∞) v)
              ∂symParetoMeasure ∂(gaussianReal 0 1) :=
            lintegral_mono fun u ↦ lintegral_mono fun v ↦ hpt u v
        _ = ∫⁻ u, (A.indicator (1 : ℝ → ℝ≥0∞) u + symParetoMeasure B) ∂(gaussianReal 0 1) :=
            lintegral_congr fun u ↦ by
              rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
                lintegral_indicator_one (hm (x / 2))]
        _ = (gaussianReal 0 1) A + symParetoMeasure B := by
            rw [lintegral_add_right (A.indicator (1 : ℝ → ℝ≥0∞)) measurable_const,
              lintegral_indicator_one (hm (x / 2)), lintegral_const, measure_univ, mul_one]
    simpa only [measureReal_def, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      using ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hlin
  have hgauss_tail : (gaussianReal 0 1).real {u : ℝ | x / 2 < |u|} ≤
      M₃ * (x / 2) ^ (-5 / 2 : ℝ) := by
    have hsub : {u : ℝ | x / 2 < |u|} ⊆ {u : ℝ | (x / 2) ^ 3 ≤ |u| ^ 3} := fun u hu ↦
      pow_le_pow_left₀ hx2_pos.le (le_of_lt hu) 3
    have h1 := (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (pow_nonneg hx2_pos.le 3)).trans
      (mul_meas_ge_le_integral_of_nonneg (μ := gaussianReal 0 1)
        (ae_of_all _ fun u ↦ pow_nonneg (abs_nonneg u) 3)
        integrable_abs_pow_three_gaussianReal ((x / 2) ^ 3))
    have h2 : (gaussianReal 0 1).real {u : ℝ | x / 2 < |u|} ≤ M₃ * (x / 2) ^ (-3 : ℝ) := by
      rw [show (-3 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg hx2_pos.le, Real.rpow_natCast,
        ← div_eq_mul_inv]
      exact (le_div_iff₀' (pow_pos hx2_pos 3)).mpr h1
    exact h2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx2_ge (by norm_num)) hM₃_nn)
  have hsp_tail : symParetoMeasure.real {v : ℝ | x / 2 < |v|} = (x / 2) ^ (-5 / 2 : ℝ) := by
    have := isProbabilityMeasure_paretoMeasure one_pos (by norm_num : (0 : ℝ) < 5 / 2)
    have hmap : ((paretoMeasure 1 (5 / 2)).map (fun v ↦ -v)) {v : ℝ | x / 2 < |v|} =
        (paretoMeasure 1 (5 / 2)) {v : ℝ | x / 2 < |v|} := by
      rw [Measure.map_apply measurable_neg (hm (x / 2))]; congr 1; ext v; simp [abs_neg]
    have hsp_eq : symParetoMeasure {v : ℝ | x / 2 < |v|} =
        (paretoMeasure 1 (5 / 2)) {v : ℝ | x / 2 < |v|} := by
      rw [symParetoMeasure_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hmap, ← add_mul,
        ENNReal.add_halves, one_mul]
    have hcompl : (paretoMeasure 1 (5 / 2)).real {v : ℝ | x / 2 < |v|} =
        (paretoMeasure 1 (5 / 2)).real (Set.Ioi (x / 2)) := by
      refine measureReal_congr ?_
      filter_upwards [ae_paretoMeasure_mem_Ici 1 (5 / 2)] with v hv
      simp only [Set.mem_Ioi, abs_of_nonneg (zero_le_one.trans hv)]
    rw [measureReal_def, hsp_eq, ← measureReal_def, hcompl, ← Set.compl_Iic,
      measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
      cdf_paretoMeasure_eq one_pos (by norm_num),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith), sub_sub_cancel, one_div,
      Real.inv_rpow hx2_pos.le, show (-5 / 2 : ℝ) = -(5 / 2 : ℝ) by norm_num,
      Real.rpow_neg hx2_pos.le]
  have hrpow_x2 : (x / 2) ^ (-5 / 2 : ℝ) = (2 : ℝ) ^ (5 / 2 : ℝ) * x ^ (-5 / 2 : ℝ) := by
    rw [Real.div_rpow hx_pos.le zero_le_two, show (-5 / 2 : ℝ) = -(5 / 2 : ℝ) by norm_num,
      Real.rpow_neg hx_pos.le, Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
  exact (hmeas_union.trans (add_le_add hgauss_tail hsp_tail.le)).trans_eq
    (by rw [hrpow_x2]; dsimp only [C₀]; ring)

/-- For every regular locally bounded exhaustion `h`, `tailRemainder h (gaussSymParetoRV 0)` decays
at rate $O(R^{-1/4})$. -/
theorem gaussSymParetoRV_tailRemainder_le {h : ℝ → ℝ} {c₁ c₂ t₀ : ℝ}
    (hh : IsRegularExhaustion h c₁ c₂ t₀) (hlb : IsLocallyBoundedExhaustion h) :
    ∃ K > 0, ∃ R₀ > 0, ∀ R ≥ R₀,
      tailRemainder h (gaussSymParetoRV 0) gaussSymParetoProb (1 / 4) R ≤ K * R ^ (-1 / 4 : ℝ) := by
  obtain ⟨C₀, hC₀, htail⟩ := tail_gaussSymParetoMeasure_le
  have htail' : ∀ᶠ x in atTop, (gaussSymParetoProb.map (gaussSymParetoRV 0)).real
      {y : ℝ | x < |y|} ≤ C₀ * x ^ (-(5 / 2 : ℝ)) := by
    simpa only [map_gaussSymParetoRV, neg_div] using htail
  have hint0 : Integrable (gaussSymParetoRV 0) gaussSymParetoProb :=
    (integrable_map_measure continuous_id.aestronglyMeasurable
      (measurable_gaussSymParetoRV 0).aemeasurable).mp
      (by simpa only [map_gaussSymParetoRV] using integrable_id_gaussSymParetoMeasure)
  simpa only [show -(5 / 2 - (2 + 1 / 4) : ℝ) = -1 / 4 by norm_num] using
    tailRemainder_le_of_tail_rpow_le hC₀ (by norm_num : (2 + 1 / 4 : ℝ) < 5 / 2)
      (by norm_num) hh hlb hint0 htail'

/-! ### 3. Fubini--Gaussian Fourier Bridge and `n ^ (-1 / 4)` Lower Bound -/

private lemma charFun_gaussianReal_zero_one (t : ℝ) :
    charFun (gaussianReal 0 1) t = ((Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) := by
  rw [charFun_gaussianReal, Complex.ofReal_exp]
  congr 1; simp only [NNReal.coe_one, Complex.ofReal_one, one_mul]; push_cast; ring

/-- Fubini--Gaussian Fourier identity: for any Borel probability measure `ν` on `ℝ`,
`∫ u, (charFun ν u).re ∂(gaussianReal 0 1) = ∫ y, Real.exp (-y ^ 2 / 2) ∂ν`. -/
theorem integral_charFun_re_gaussianReal_eq (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∫ u, (charFun ν u).re ∂(gaussianReal 0 1) = ∫ y, Real.exp (-y ^ 2 / 2) ∂ν := by
  let f : ℝ → ℝ → ℂ := fun u y ↦ Complex.exp ((u : ℂ) * (y : ℂ) * Complex.I)
  have hf_int : Integrable (Function.uncurry f) ((gaussianReal 0 1).prod ν) := by
    refine Integrable.of_bound (Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp
      continuous_fst).mul (Complex.continuous_ofReal.comp continuous_snd)).mul
      continuous_const)).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.uncurry, f]
    rw [show (p.1 : ℂ) * (p.2 : ℂ) * Complex.I = ((p.1 * p.2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hc_int : Integrable (charFun ν) (gaussianReal 0 1) := Integrable.of_bound
    stronglyMeasurable_charFun.aestronglyMeasurable 1 (ae_of_all _ fun u ↦ norm_charFun_le_one u)
  have hswap : ∫ u, charFun ν u ∂(gaussianReal 0 1) = ∫ y, (Real.exp (-y ^ 2 / 2) : ℂ) ∂ν := by
    calc ∫ u, charFun ν u ∂(gaussianReal 0 1)
        = ∫ u, (∫ y, f u y ∂ν) ∂(gaussianReal 0 1) :=
          integral_congr_ae (ae_of_all _ fun u ↦ charFun_apply_real u)
      _ = ∫ y, (∫ u, f u y ∂(gaussianReal 0 1)) ∂ν := integral_integral_swap hf_int
      _ = ∫ y, charFun (gaussianReal 0 1) y ∂ν := integral_congr_ae (ae_of_all _ fun y ↦ by
          rw [charFun_apply_real]
          exact integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only [f]; rw [mul_comm (y : ℂ)]))
      _ = ∫ y, (Real.exp (-y ^ 2 / 2) : ℂ) ∂ν :=
          integral_congr_ae (ae_of_all _ fun y ↦ charFun_gaussianReal_zero_one y)
  have hre : (fun u : ℝ ↦ (charFun ν u).re) = fun u ↦ Complex.reCLM (charFun ν u) := rfl
  rw [hre, Complex.reCLM.integral_comp_comm hc_int, hswap]
  change (∫ y, ((Real.exp (-y ^ 2 / 2) : ℝ) : ℂ) ∂ν).re = _
  rw [integral_complex_ofReal (μ := ν) (f := fun y : ℝ ↦ Real.exp (-y ^ 2 / 2)),
    Complex.ofReal_re]

private lemma integrable_mul_exp_neg_half_sq :
    Integrable (fun x : ℝ ↦ x * Real.exp (-x ^ 2 / 2)) volume := by
  simpa only [show ∀ x : ℝ, -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 from fun x ↦ by ring] using
    integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)

private lemma integral_Ioi_mul_exp_neg_half_sq (y : ℝ) :
    ∫ x in Set.Ioi y, x * Real.exp (-x ^ 2 / 2) = Real.exp (-y ^ 2 / 2) := by
  have hderiv : ∀ x ∈ Set.Ici y,
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 2)) (x * Real.exp (-x ^ 2 / 2)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
      have hd1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-(↑(2 : ℕ) * x ^ (2 - 1)) / 2) x :=
        ((hasDerivAt_pow 2 x).neg).div_const (2 : ℝ)
      rwa [show -(↑(2 : ℕ) * x ^ (2 - 1)) / 2 = -x by norm_num; ring] at hd1
    have hd := ((Real.hasDerivAt_exp (-x ^ 2 / 2)).comp x h1).neg
    dsimp only [Function.comp_def, Pi.neg_apply] at hd; rwa [mul_neg, neg_neg, mul_comm] at hd
  have htend : Tendsto (fun x : ℝ ↦ -Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
    have hbot : Tendsto (fun x : ℝ ↦ -x ^ 2 / 2) atTop atBot := by
      simpa only [Function.comp_def, neg_div] using tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2))
    simpa only [Function.comp_def, neg_zero] using (Real.tendsto_exp_atBot.comp hbot).neg
  simpa only [zero_sub, neg_neg] using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    integrable_mul_exp_neg_half_sq.integrableOn htend

/-- Tail integration identity linking $\mathbb{E}[e^{-Y^2/2}]$ to `cdf ν`:
`∫ y, Real.exp (-y ^ 2 / 2) ∂ν = ∫ x, x * Real.exp (-x ^ 2 / 2) * cdf ν x`. -/
theorem integral_exp_neg_half_sq_eq_integral_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∫ y, Real.exp (-y ^ 2 / 2) ∂ν = ∫ x, x * Real.exp (-x ^ 2 / 2) * cdf ν x := by
  let F' : ℝ → ℝ := fun x ↦ x * Real.exp (-x ^ 2 / 2)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
  let g : ℝ → ℝ → ℝ := fun y x ↦ S.indicator (fun p ↦ F' p.2) (y, x)
  have hg_int : Integrable (Function.uncurry g) (ν.prod volume) :=
    (integrable_mul_exp_neg_half_sq.comp_snd ν).indicator
      (measurableSet_le measurable_fst measurable_snd)
  have hswap := integral_integral_swap hg_int
  have hL (y : ℝ) : ∫ x : ℝ, g y x = Real.exp (-y ^ 2 / 2) := by
    have heq : (fun x : ℝ ↦ g y x) = (Set.Ici y).indicator F' := by
      ext x; simp only [g, S, Set.indicator, Set.mem_ofPred_eq, Set.mem_Ici]
    rw [heq, integral_indicator measurableSet_Ici, setIntegral_congr_set Ioi_ae_eq_Ici.symm]
    exact integral_Ioi_mul_exp_neg_half_sq y
  have hR (x : ℝ) : ∫ y : ℝ, g y x ∂ν = F' x * cdf ν x := by
    have heq : (fun y : ℝ ↦ g y x) = (Set.Iic x).indicator (fun _ ↦ F' x) := by
      ext y; simp only [g, S, Set.indicator, Set.mem_ofPred_eq, Set.mem_Iic]
    rw [heq, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, cdf_eq_real,
      mul_comm]
  simp only [hL, hR] at hswap; exact hswap

/-- Imaginary part of `charFun gaussSymParetoMeasure t` vanishes for every `t : ℝ`. -/
@[simp]
theorem charFun_gaussSymParetoMeasure_im (t : ℝ) :
    (charFun gaussSymParetoMeasure t).im = 0 := by
  rw [gaussSymParetoMeasure_def, charFun_conv, charFun_gaussianReal_zero_one, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, charFun_symParetoMeasure_im, zero_mul, mul_zero,
    add_zero]

/-- Real part of `charFun gaussSymParetoMeasure t` equals
`Real.exp (-t ^ 2 / 2) * (charFun symParetoMeasure t).re`. -/
theorem charFun_gaussSymParetoMeasure_re (t : ℝ) :
    (charFun gaussSymParetoMeasure t).re =
      Real.exp (-t ^ 2 / 2) * (charFun symParetoMeasure t).re := by
  rw [gaussSymParetoMeasure_def, charFun_conv, charFun_gaussianReal_zero_one, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, charFun_symParetoMeasure_im, zero_mul, sub_zero]

private lemma charFun_stdPartialSum_gaussSymPareto_eq (n : ℕ) (u : ℝ) :
    charFun (gaussSymParetoProb.map (stdPartialSum gaussSymParetoRV gaussSymParetoProb n)) u =
      (charFun gaussSymParetoMeasure (u / (√6 * √(n : ℝ)))) ^ n := by
  have hstd : stdPartialSum gaussSymParetoRV gaussSymParetoProb n =
      fun ω ↦ (√6 * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, gaussSymParetoRV j ω := by
    ext ω; rw [stdPartialSum_apply, variance_gaussSymParetoRV 0, integral_gaussSymParetoRV 0]
    simp only [sub_zero]
  have hsum_aem : AEMeasurable
      (fun ω ↦ ∑ j ∈ Finset.range n, gaussSymParetoRV j ω) gaussSymParetoProb :=
    (Finset.measurable_sum (Finset.range n) fun j _ ↦ measurable_gaussSymParetoRV j).aemeasurable
  rw [hstd, charFun_map_mul_comp hsum_aem]
  let s : Set ℕ := Finset.range n
  have hind : iIndepFun (fun i : s ↦ gaussSymParetoRV i.1) gaussSymParetoProb :=
    iIndepFun_gaussSymParetoRV.precomp (g := (Subtype.val : s → ℕ)) Subtype.coe_injective
  have hprod_u := congrFun (iIndepFun.charFun_map_fun_finsetSum_eq_prod
    (fun j _ ↦ (measurable_gaussSymParetoRV j).aemeasurable) hind) ((√6 * √(n : ℝ))⁻¹ * u)
  simp only [Finset.prod_apply, map_gaussSymParetoRV, Finset.prod_const, Finset.card_range]
    at hprod_u
  rw [hprod_u, inv_mul_eq_div]

private lemma charFun_gaussSymParetoMeasure_eq_ofReal_re (t : ℝ) :
    charFun gaussSymParetoMeasure t = ((charFun gaussSymParetoMeasure t).re : ℂ) :=
  Complex.ext rfl (by simp only [Complex.ofReal_im, charFun_gaussSymParetoMeasure_im])

/-- Imaginary part of `charFun (gaussSymParetoProb.map (stdPartialSum ... n)) u` vanishes. -/
@[simp]
theorem charFun_stdPartialSum_gaussSymPareto_im (n : ℕ) (u : ℝ) :
    (charFun (gaussSymParetoProb.map
      (stdPartialSum gaussSymParetoRV gaussSymParetoProb n)) u).im = 0 := by
  rw [charFun_stdPartialSum_gaussSymPareto_eq, charFun_gaussSymParetoMeasure_eq_ofReal_re,
    ← Complex.ofReal_pow, Complex.ofReal_im]

/-- Exact characteristic function formula for `stdPartialSum gaussSymParetoRV ... n`. -/
theorem charFun_stdPartialSum_gaussSymPareto_re (n : ℕ) (u : ℝ) :
    (charFun (gaussSymParetoProb.map
      (stdPartialSum gaussSymParetoRV gaussSymParetoProb n)) u).re =
      ((charFun gaussSymParetoMeasure (u / (√6 * √(n : ℝ)))).re) ^ n := by
  rw [charFun_stdPartialSum_gaussSymPareto_eq, charFun_gaussSymParetoMeasure_eq_ofReal_re,
    ← Complex.ofReal_pow]
  exact Complex.ofReal_re _

private lemma exp_neg_le_one_sub_add_sq_div_two {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (-s) ≤ 1 - s + s ^ 2 / 2 := by
  have hmono : Monotone (fun t : ℝ ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)) := by
    refine monotone_of_deriv_nonneg ((((differentiable_const _).sub differentiable_id).add
      ((differentiable_pow 2).div_const 2)).sub (Real.differentiable_exp.comp differentiable_neg))
      fun t ↦ ?_
    have hd : HasDerivAt (fun t : ℝ ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t))
        (0 - 1 + ↑(2 : ℕ) * t ^ (2 - 1) / 2 - Real.exp (-t) * -1) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
        ((hasDerivAt_pow 2 t).div_const (2 : ℝ))).sub
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg)
    rw [hd.deriv]
    have heq : 0 - 1 + ↑(2 : ℕ) * t ^ (2 - 1) / 2 - Real.exp (-t) * -1 =
        -1 + t + Real.exp (-t) := by norm_num
    linarith [Real.add_one_le_exp (-t)]
  have h0 := hmono hs; norm_num at h0; linarith

private lemma pow_sub_pow_ge_mul_pow_mul_sub {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (ha1 : a ≤ 1)
    (n : ℕ) : (n : ℝ) * b ^ n * (a - b) ≤ a ^ n - b ^ n := by
  have hb1 : b ≤ 1 := hba.trans ha1
  have hab : 0 ≤ a - b := sub_nonneg.mpr hba
  induction n with
  | zero => simp
  | succ k ih =>
      have h1 := mul_le_mul_of_nonneg_right hba (sub_nonneg.mpr (pow_le_pow_left₀ hb0 hba k))
      have h2 : (k : ℝ) * b ^ (k + 1) * (a - b) ≤ b * (a ^ k - b ^ k) :=
        (show (k : ℝ) * b ^ (k + 1) * (a - b) = b * ((k : ℝ) * b ^ k * (a - b)) by
          rw [pow_succ']; ring).trans_le (mul_le_mul_of_nonneg_left ih hb0)
      have h3 : (a - b) * b ^ (k + 1) ≤ (a - b) * b ^ k := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (pow_nonneg hb0 k) hb1) hab
      calc ((k + 1 : ℕ) : ℝ) * b ^ (k + 1) * (a - b)
          = (k : ℝ) * b ^ (k + 1) * (a - b) + (a - b) * b ^ (k + 1) := by push_cast; ring
        _ ≤ a * (a ^ k - b ^ k) + (a - b) * b ^ k := add_le_add (h2.trans h1) h3
        _ = a ^ (k + 1) - b ^ (k + 1) := by ring

private lemma abs_charFun_gaussSymParetoMeasure_re_le_exp (t : ℝ) :
    |(charFun gaussSymParetoMeasure t).re| ≤ Real.exp (-t ^ 2 / 2) := by
  rw [charFun_gaussSymParetoMeasure_re, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le
    ((Complex.abs_re_le_norm _).trans (norm_charFun_le_one t))

/-- Fourier lower bound on the integrated characteristic-function discrepancy:
there exist `c > 0` and `N₀ ≥ 1` such that for all `n ≥ N₀`,
`c * n ^ (-1 / 4 : ℝ) ≤ ∫ u, ((charFun P_n u).re - exp (-u ^ 2 / 2)) ∂(gaussianReal 0 1)`. -/
theorem exists_lower_bound_integral_charFun_gaussSymPareto :
    ∃ c > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀,
      c * (n : ℝ) ^ (-1 / 4 : ℝ) ≤
        ∫ u, ((charFun (gaussSymParetoProb.map
          (stdPartialSum gaussSymParetoRV gaussSymParetoProb n)) u).re -
          Real.exp (-u ^ 2 / 2)) ∂(gaussianReal 0 1) := by
  obtain ⟨c₁, hc₁, hsp_low⟩ := charFun_symParetoMeasure_lower
  let t₁ : ℝ := min 1 (4 * c₁ / 25)
  have ht₁_pos : 0 < t₁ := lt_min one_pos (by positivity)
  let c₂ : ℝ := Real.exp (-1) * (c₁ / 2)
  have hc₂ : 0 < c₂ := by positivity
  have hphi_lower (t : ℝ) (ht : |t| ≤ t₁) :
      Real.exp (-3 * t ^ 2) + c₂ * |t| ^ (5 / 2 : ℝ) ≤ (charFun gaussSymParetoMeasure t).re := by
    have ht_one : |t| ≤ 1 := ht.trans (min_le_left _ _)
    have hexp_52 := exp_neg_le_one_sub_add_sq_div_two (show 0 ≤ 5 / 2 * t ^ 2 by positivity)
    have hr_le : |t| ^ (3 / 2 : ℝ) ≤ 4 * c₁ / 25 := by
      have ht₁_32 := Real.rpow_le_rpow_of_exponent_ge ht₁_pos (min_le_left _ _)
        (by norm_num : (1 : ℝ) ≤ 3 / 2)
      rw [Real.rpow_one] at ht₁_32
      exact ((Real.rpow_le_rpow (abs_nonneg _) ht (by norm_num)).trans ht₁_32).trans
        (min_le_right _ _)
    have ht_pow4 : 25 / 8 * t ^ 4 ≤ c₁ / 2 * |t| ^ (5 / 2 : ℝ) := by
      have ht4 : t ^ 4 = |t| ^ (3 / 2 : ℝ) * |t| ^ (5 / 2 : ℝ) := by
        rw [← Real.rpow_add' (abs_nonneg _) (by norm_num),
          show (3 / 2 + 5 / 2 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      rw [ht4, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le (by norm_num))
        (Real.rpow_nonneg (abs_nonneg _) _)).trans_eq (by ring)
    have hpsi : Real.exp (-(5 / 2) * t ^ 2) + c₁ / 2 * |t| ^ (5 / 2 : ℝ) ≤
        (charFun symParetoMeasure t).re := by
      rw [show -(5 / 2 * t ^ 2) = -(5 / 2) * t ^ 2 by ring,
        show (5 / 2 * t ^ 2) ^ 2 / 2 = 25 / 8 * t ^ 4 by ring] at hexp_52
      linarith [hsp_low t ht_one]
    have hexp_ge : Real.exp (-1) ≤ Real.exp (-t ^ 2 / 2) := Real.exp_le_exp.mpr (by
      linarith [show t ^ 2 ≤ 1 by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) ht_one])
    have hmul1 : Real.exp (-3 * t ^ 2) ≤ Real.exp (-t ^ 2 / 2) * Real.exp (-(5 / 2) * t ^ 2) := by
      rw [← Real.exp_add, show -t ^ 2 / 2 + -(5 / 2) * t ^ 2 = -3 * t ^ 2 by ring]
    have hmul2 : c₂ * |t| ^ (5 / 2 : ℝ) ≤ Real.exp (-t ^ 2 / 2) * (c₁ / 2 * |t| ^ (5 / 2 : ℝ)) := by
      dsimp only [c₂]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hexp_ge (by positivity)
    rw [charFun_gaussSymParetoMeasure_re]
    exact (add_le_add hmul1 hmul2).trans
      ((mul_add _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left hpsi (Real.exp_pos _).le))
  let G : Measure ℝ := gaussianReal 0 1
  have hG_Icc : 0 < G.real (Set.Icc (1 : ℝ) 2) :=
    measureReal_gaussianReal_pos 0 one_ne_zero (l := ((1 : ℝ) : EReal)) (r := ((2 : ℝ) : EReal))
      (EReal.coe_lt_coe_iff.mpr (by norm_num)) fun x hx ↦
        ⟨le_of_lt (EReal.coe_lt_coe_iff.mp hx.1), le_of_lt (EReal.coe_lt_coe_iff.mp hx.2)⟩
  let C₀ : ℝ := c₂ * (6 : ℝ) ^ (-5 / 4 : ℝ)
  let C₁ : ℝ := C₀ * Real.exp (-2) * G.real (Set.Icc (1 : ℝ) 2)
  have hC₁ : 0 < C₁ := by positivity
  let a_exp : ℝ := t₁ ^ 2 / 2
  obtain ⟨N_a, hN_a⟩ := exists_nat_ge (4 / (6 * t₁ ^ 2))
  obtain ⟨N_b, hN_b⟩ := exists_nat_ge (16 / (a_exp ^ 2 * C₁))
  let N₀ : ℕ := max 1 (max N_a N_b)
  refine ⟨C₁ / 2, by linarith, N₀, le_max_left _ _, fun n hn ↦ ?_⟩
  have h1n : 1 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h1n
  have hn_ge_one : (1 : ℝ) ≤ n := by exact_mod_cast h1n
  have hNa_n : 4 / (6 * t₁ ^ 2) ≤ (n : ℝ) :=
    hN_a.trans (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hn)
  have hNb_n : 16 / (a_exp ^ 2 * C₁) ≤ (n : ℝ) :=
    hN_b.trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hn)
  let L : ℝ := √6 * √(n : ℝ)
  have hL_pos : 0 < L := by positivity
  have hLsq : L ^ 2 = 6 * (n : ℝ) := by
    dsimp only [L]; rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hn_pos.le]
  have h2_le : 2 ≤ t₁ * L := by
    have h4 := (div_le_iff₀ (by positivity : (0 : ℝ) < 6 * t₁ ^ 2)).mp hNa_n
    exact le_of_sq_le_sq (by rw [mul_pow, hLsq]; linarith) (by positivity)
  let hfun : ℝ → ℝ := fun u ↦
    (charFun (gaussSymParetoProb.map
      (stdPartialSum gaussSymParetoRV gaussSymParetoProb n)) u).re - Real.exp (-u ^ 2 / 2)
  have hh_eq (u : ℝ) : hfun u =
      ((charFun gaussSymParetoMeasure (u / L)).re) ^ n - Real.exp (-u ^ 2 / 2) := by
    dsimp only [hfun, L]; rw [charFun_stdPartialSum_gaussSymPareto_re]
  have hh_int : Integrable hfun G := Integrable.of_bound
    ((Complex.continuous_re.measurable.comp measurable_charFun).sub (Real.continuous_exp.comp
      (((continuous_pow 2).neg).div_const 2)).measurable).aestronglyMeasurable 2
    (ae_of_all _ fun u ↦ by
      have h1 : |(charFun (gaussSymParetoProb.map
          (stdPartialSum gaussSymParetoRV gaussSymParetoProb n)) u).re| ≤ 1 :=
        (Complex.abs_re_le_norm _).trans (norm_charFun_le_one u)
      have h2 : |Real.exp (-u ^ 2 / 2)| ≤ 1 := (abs_of_pos (Real.exp_pos _)).trans_le
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u]))
      rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (by linarith))
  let A : Set ℝ := {u : ℝ | |u| ≤ t₁ * L}
  have hA : MeasurableSet A := measurableSet_le continuous_abs.measurable measurable_const
  have hA_low (u : ℝ) (hu : u ∈ A) :
      C₀ * (n : ℝ) ^ (-1 / 4 : ℝ) * (|u| ^ (5 / 2 : ℝ) * Real.exp (-u ^ 2 / 2)) ≤ hfun u := by
    have hu_le : |u / L| ≤ t₁ := by
      rw [abs_div, abs_of_pos hL_pos]; exact (div_le_iff₀ hL_pos).mpr hu
    let a : ℝ := (charFun gaussSymParetoMeasure (u / L)).re
    let b : ℝ := Real.exp (-3 * (u / L) ^ 2)
    have hphi := hphi_lower (u / L) hu_le
    have hbn : b ^ n = Real.exp (-u ^ 2 / 2) := by
      dsimp only [b]; rw [← Real.exp_nat_mul]; congr 1
      rw [div_pow, hLsq]; field_simp [hn_pos.ne']; ring
    have hpow_ge := pow_sub_pow_ge_mul_pow_mul_sub (Real.exp_pos _).le
      (hphi.trans' (le_add_of_nonneg_right (by positivity)))
      ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_charFun_le_one _))) n
    rw [hbn] at hpow_ge
    have hmul_ge := (mul_le_mul_of_nonneg_left (show c₂ * |u / L| ^ (5 / 2 : ℝ) ≤ a - b by linarith)
      (mul_nonneg hn_pos.le (Real.exp_pos _).le)).trans hpow_ge
    have hL_pow : L ^ (5 / 2 : ℝ) = (6 : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (5 / 4 : ℝ) := by
      dsimp only [L]; rw [Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
        Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul hn_pos.le]; norm_num
    have huL_pow : |u / L| ^ (5 / 2 : ℝ) =
        |u| ^ (5 / 2 : ℝ) * ((6 : ℝ) ^ (-5 / 4 : ℝ) * (n : ℝ) ^ (-5 / 4 : ℝ)) := by
      rw [abs_div, abs_of_pos hL_pos, Real.div_rpow (abs_nonneg _) hL_pos.le, hL_pow,
        div_eq_mul_inv, mul_inv, ← Real.rpow_neg (by norm_num), ← Real.rpow_neg hn_pos.le]
      congr 2 <;> norm_num
    have hn_rpow : (n : ℝ) * (n : ℝ) ^ (-5 / 4 : ℝ) = (n : ℝ) ^ (-1 / 4 : ℝ) := by
      simpa only [Real.rpow_one, show (1 : ℝ) + (-5 / 4 : ℝ) = -1 / 4 by norm_num] using
        (Real.rpow_add hn_pos 1 (-5 / 4)).symm
    rw [hh_eq u]
    exact (le_of_eq (by dsimp only [C₀]; rw [← hn_rpow, huL_pow]; ring)).trans hmul_ge
  have hIcc_sub : Set.Icc (1 : ℝ) 2 ⊆ A := fun u hu ↦ by
    change |u| ≤ t₁ * L; rw [abs_of_nonneg (zero_le_one.trans hu.1)]; exact hu.2.trans h2_le
  have hA_int : C₁ * (n : ℝ) ^ (-1 / 4 : ℝ) ≤ ∫ u in A, hfun u ∂G := by
    have hnn_A : 0 ≤ᵐ[G.restrict A] hfun := (ae_restrict_mem hA).mono fun u hu ↦
      le_trans (by positivity) (hA_low u hu)
    let c_Icc : ℝ := C₀ * (n : ℝ) ^ (-1 / 4 : ℝ) * Real.exp (-2)
    have hconst : C₁ * (n : ℝ) ^ (-1 / 4 : ℝ) ≤ ∫ u in Set.Icc (1 : ℝ) 2, hfun u ∂G := by
      rw [show C₁ * (n : ℝ) ^ (-1 / 4 : ℝ) = G.real (Set.Icc (1 : ℝ) 2) * c_Icc by
        dsimp only [C₁, c_Icc]; ring, ← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_mono_on (integrable_const c_Icc).integrableOn hh_int.integrableOn
        measurableSet_Icc fun u hu ↦ ?_
      have hu1 : (1 : ℝ) ≤ |u| ^ (5 / 2 : ℝ) := by
        rw [abs_of_nonneg (zero_le_one.trans hu.1)]; exact Real.one_le_rpow hu.1 (by norm_num)
      have hmul1 : Real.exp (-2) ≤ |u| ^ (5 / 2 : ℝ) * Real.exp (-u ^ 2 / 2) := by
        simpa only [one_mul] using mul_le_mul hu1
          (Real.exp_le_exp.mpr (by nlinarith [hu.1, hu.2])) (Real.exp_pos _).le (by positivity)
      exact (mul_le_mul_of_nonneg_left hmul1 (by positivity)).trans (hA_low u (hIcc_sub hu))
    exact hconst.trans (setIntegral_mono_set hh_int.integrableOn hnn_A (ae_of_all _ hIcc_sub))
  have hAc_low : -(2 * Real.exp (-(n : ℝ) * a_exp)) ≤ ∫ u in Aᶜ, hfun u ∂G := by
    let c_tail : ℝ := -(2 * Real.exp (-(n : ℝ) * a_exp))
    have hconst_int : G.real Aᶜ * c_tail ≤ ∫ u in Aᶜ, hfun u ∂G := by
      rw [← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_mono_on (integrable_const c_tail).integrableOn hh_int.integrableOn
        hA.compl fun u hu ↦ ?_
      have hu_gt : t₁ * L < |u| := lt_of_not_ge hu
      have ht_gt : t₁ < |u / L| := by
        rw [abs_div, abs_of_pos hL_pos]; exact (lt_div_iff₀ hL_pos).mpr hu_gt
      have ht_sq : a_exp ≤ (u / L) ^ 2 / 2 := by
        have hsq : t₁ ^ 2 ≤ (u / L) ^ 2 := by
          rw [← sq_abs (u / L)]; exact pow_le_pow_left₀ ht₁_pos.le ht_gt.le 2
        dsimp only [a_exp]; linarith
      have hphin_bd : |((charFun gaussSymParetoMeasure (u / L)).re) ^ n| ≤
          Real.exp (-(n : ℝ) * a_exp) := by
        rw [abs_pow, show -(n : ℝ) * a_exp = (n : ℝ) * (-a_exp) by ring, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_charFun_gaussSymParetoMeasure_re_le_exp (u / L)).trans
            (Real.exp_le_exp.mpr (by linarith))) n
      have hexpu_bd : Real.exp (-u ^ 2 / 2) ≤ Real.exp (-(n : ℝ) * a_exp) := by
        refine Real.exp_le_exp.mpr ?_
        have hu_sq : (t₁ * L) ^ 2 ≤ u ^ 2 := by
          rw [← sq_abs u]; exact pow_le_pow_left₀ (by positivity) hu_gt.le 2
        rw [mul_pow, hLsq] at hu_sq; dsimp only [a_exp]; nlinarith
      rw [hh_eq u]; linarith [neg_abs_le (((charFun gaussSymParetoMeasure (u / L)).re) ^ n)]
    have hmeas_le_one : G.real Aᶜ ≤ 1 := by
      simpa only [probReal_univ] using measureReal_mono (μ := G) (Set.subset_univ Aᶜ)
    exact ((one_mul _).symm.trans_le (mul_le_mul_of_nonpos_right hmeas_le_one
      (by linarith [Real.exp_pos (-(n : ℝ) * a_exp)]))).trans hconst_int
  have hexp_tail_le : 2 * Real.exp (-(n : ℝ) * a_exp) ≤ (C₁ / 2) * (n : ℝ) ^ (-1 / 4 : ℝ) := by
    have hlin : (n : ℝ) * a_exp / 2 ≤ Real.exp ((n : ℝ) * a_exp / 2) := by
      linarith [Real.add_one_le_exp ((n : ℝ) * a_exp / 2)]
    have hsq : ((n : ℝ) * a_exp / 2) ^ 2 ≤ Real.exp ((n : ℝ) * a_exp) := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ) * a_exp / 2) hlin 2
      rwa [sq (Real.exp _), ← Real.exp_add, add_halves] at h
    have hexp_inv : Real.exp (-(n : ℝ) * a_exp) ≤ 4 / ((n : ℝ) ^ 2 * a_exp ^ 2) := by
      rw [show -(n : ℝ) * a_exp = -((n : ℝ) * a_exp) by ring, Real.exp_neg]
      exact (inv_anti₀ (by positivity) hsq).trans_eq (by field_simp; ring)
    have hn_inv_le : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-1 / 4 : ℝ) := by
      have h := Real.rpow_le_rpow_of_exponent_le hn_ge_one (by norm_num : (-1 : ℝ) ≤ -1 / 4)
      rwa [show (-1 : ℝ) = -(1 : ℝ) by norm_num, Real.rpow_neg hn_pos.le, Real.rpow_one] at h
    have hcoeff : 8 / (a_exp ^ 2 * (n : ℝ)) ≤ C₁ / 2 := by
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < a_exp ^ 2 * C₁)).mp hNb_n
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < a_exp ^ 2 * (n : ℝ))]; nlinarith
    calc 2 * Real.exp (-(n : ℝ) * a_exp)
        ≤ 2 * (4 / ((n : ℝ) ^ 2 * a_exp ^ 2)) := mul_le_mul_of_nonneg_left hexp_inv zero_le_two
      _ = (8 / (a_exp ^ 2 * (n : ℝ))) * (n : ℝ)⁻¹ := by
          have ha_pos : 0 < a_exp := by positivity
          field_simp [hn_pos.ne', ha_pos.ne']; ring
      _ ≤ (C₁ / 2) * (n : ℝ) ^ (-1 / 4 : ℝ) :=
          mul_le_mul hcoeff hn_inv_le (inv_nonneg.mpr hn_pos.le) (by positivity)
  rw [(integral_add_compl hA hh_int).symm]; linarith

private lemma integrable_abs_mul_one_add_abs_rpow_mul_exp {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun x : ℝ ↦ |x| * (1 + |x|) ^ q * Real.exp (-x ^ 2 / 2)) volume := by
  let k : ℝ → ℝ := fun x ↦ |x| * (1 + |x|) ^ q * Real.exp (-x ^ 2 / 2)
  have hk_meas : Measurable k := ((continuous_abs.mul ((continuous_const.add
    continuous_abs).rpow_const (fun x ↦ Or.inl (show 1 + |x| ≠ 0 by positivity)))).mul
    (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const 2))).measurable
  have hIoi_1 : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-(1 / 2 : ℝ) * x ^ 2))
      (Set.Ioi 0) volume :=
    (integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := 1)
      (by norm_num)).congr_fun (fun x _ ↦ by simp only [Real.rpow_one]) measurableSet_Ioi
  have hIoi_q : IntegrableOn (fun x : ℝ ↦ x ^ (1 + q) * Real.exp (-(1 / 2 : ℝ) * x ^ 2))
      (Set.Ioi 0) volume :=
    integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num) (by linarith : (-1 : ℝ) < 1 + q)
  have hIoi_k : IntegrableOn k (Set.Ioi 0) volume := by
    refine ((hIoi_1.add hIoi_q).const_mul ((2 : ℝ) ^ q)).mono' hk_meas.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_)
    have hx0 : 0 ≤ x := le_of_lt hx
    rw [Pi.add_apply, Real.norm_of_nonneg (by positivity)]
    have hpow : (1 + x) ^ q ≤ (2 : ℝ) ^ q * (1 + x ^ q) := by
      simpa only [abs_of_nonneg (by linarith : 0 ≤ 1 + x), abs_one, Real.one_rpow,
        abs_of_nonneg hx0] using abs_add_rpow_le hq 1 x
    have hxq : x * x ^ q = x ^ (1 + q) := by
      simpa only [Real.rpow_one] using (Real.rpow_add hx 1 q).symm
    dsimp only [k]; rw [abs_of_nonneg hx0, show -x ^ 2 / 2 = -(1 / 2 : ℝ) * x ^ 2 by ring]
    calc x * (1 + x) ^ q * Real.exp (-(1 / 2) * x ^ 2)
        ≤ x * ((2 : ℝ) ^ q * (1 + x ^ q)) * Real.exp (-(1 / 2) * x ^ 2) := by gcongr
      _ = (2 : ℝ) ^ q * (x * Real.exp (-(1 / 2) * x ^ 2) +
            x ^ (1 + q) * Real.exp (-(1 / 2) * x ^ 2)) := by rw [← hxq]; ring
  have hIio_k : IntegrableOn k (Set.Iio 0) volume := by
    have hcomp : IntegrableOn (fun x : ℝ ↦ k (-x)) (Set.Ioi 0) volume := by
      simpa only [show ∀ x : ℝ, k (-x) = k x from fun x ↦ by simp only [k, abs_neg, neg_sq]]
        using hIoi_k
    have hmap_res : (volume.restrict (Set.Ioi 0)).map (fun x : ℝ ↦ -x) =
        volume.restrict (Set.Iio 0) := by
      have hpre : (fun x : ℝ ↦ -x) ⁻¹' (Set.Iio 0) = Set.Ioi 0 := by ext x; simp
      rw [← hpre, ← Measure.restrict_map measurable_neg measurableSet_Iio,
        (Measure.measurePreserving_neg (volume : Measure ℝ)).map_eq]
    rw [IntegrableOn, ← hmap_res]
    exact (integrable_map_measure hk_meas.aestronglyMeasurable
      measurable_neg.aemeasurable).mpr hcomp
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ))]
  exact hIio_k.union ((integrableOn_congr_set_ae Ioi_ae_eq_Ici).mp hIoi_k)

/-- For every `q ≥ 0`, the weighted Kolmogorov distance with exhaustion `abs` between the
standardized partial sums of `gaussSymParetoRV` and `gaussianReal 0 1` is bounded below by
`c * n ^ (-1 / 4 : ℝ)` for large `n`. -/
theorem exists_weightedKolmogorovMeasureDist_abs_gaussSymPareto_lower_bound {q : ℝ} (hq : 0 ≤ q) :
    ∃ c > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀,
      c * (n : ℝ) ^ (-1 / 4 : ℝ) ≤
        weightedKolmogorovMeasureDist abs q
          (gaussSymParetoProb.map (stdPartialSum gaussSymParetoRV gaussSymParetoProb n))
          (gaussianReal 0 1) := by
  obtain ⟨c, hc, N₀, hN₀, hcf_low⟩ := exists_lower_bound_integral_charFun_gaussSymPareto
  have hk_int := integrable_abs_mul_one_add_abs_rpow_mul_exp hq
  let Mq : ℝ := ∫ x : ℝ, |x| * (1 + |x|) ^ q * Real.exp (-x ^ 2 / 2)
  have hMq_nn : 0 ≤ Mq := integral_nonneg fun x ↦ by positivity
  refine ⟨c / (Mq + 1), div_pos hc (by linarith), N₀, hN₀, fun n hn ↦ ?_⟩
  let Pn : Measure ℝ :=
    gaussSymParetoProb.map (stdPartialSum gaussSymParetoRV gaussSymParetoProb n)
  have hPn_meas : Measurable (stdPartialSum gaussSymParetoRV gaussSymParetoProb n) := by
    rw [stdPartialSum_def]
    exact (Finset.measurable_sum (Finset.range n) fun j _ ↦
      (measurable_gaussSymParetoRV j).sub_const _).const_mul _
  have hPn_prob : IsProbabilityMeasure Pn :=
    (Measure.isProbabilityMeasure_map_iff hPn_meas.aemeasurable).mpr
      isProbabilityMeasure_gaussSymParetoProb
  let G : Measure ℝ := gaussianReal 0 1
  have hI_Pn := (integral_charFun_re_gaussianReal_eq Pn).trans
    (integral_exp_neg_half_sq_eq_integral_cdf Pn)
  have hI_G := (integral_charFun_re_gaussianReal_eq G).trans
    (integral_exp_neg_half_sq_eq_integral_cdf G)
  have hc_int_Pn : Integrable (fun u : ℝ ↦ (charFun Pn u).re) G := Integrable.of_bound
    (Complex.continuous_re.measurable.comp measurable_charFun).aestronglyMeasurable 1
    (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans (norm_charFun_le_one u))
  have hc_int_G : Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) G := Integrable.of_bound
    (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const 2)).aestronglyMeasurable 1
    (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u]))
  have hG_re : ∀ u : ℝ, (charFun G u).re = Real.exp (-u ^ 2 / 2) := fun u ↦ by
    dsimp only [G]; rw [charFun_gaussianReal_zero_one, Complex.ofReal_re]
  have hcdf_int (ν : Measure ℝ) [IsProbabilityMeasure ν] :
      Integrable (fun x : ℝ ↦ x * Real.exp (-x ^ 2 / 2) * cdf ν x) volume :=
    integrable_mul_exp_neg_half_sq.norm.mono' ((continuous_id.mul (Real.continuous_exp.comp
      (((continuous_pow 2).neg).div_const 2))).measurable.mul
      (cdf ν).mono.measurable).aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [norm_mul, Real.norm_of_nonneg (cdf_nonneg ν x)]
        exact mul_le_of_le_one_right (norm_nonneg _) (cdf_le_one ν x))
  have hdiff_eq : (fun x : ℝ ↦ x * Real.exp (-x ^ 2 / 2) * (cdf Pn x - cdf G x)) =
      fun x ↦ x * Real.exp (-x ^ 2 / 2) * cdf Pn x - x * Real.exp (-x ^ 2 / 2) * cdf G x :=
    funext fun x ↦ by ring
  have hbridge : ∫ u, ((charFun Pn u).re - Real.exp (-u ^ 2 / 2)) ∂G =
      ∫ x, x * Real.exp (-x ^ 2 / 2) * (cdf Pn x - cdf G x) := by
    simp_rw [hG_re] at hI_G
    rw [integral_sub hc_int_Pn hc_int_G, hI_Pn, hI_G, hdiff_eq,
      integral_sub (hcdf_int Pn) (hcdf_int G)]
  have hpt_le (x : ℝ) : x * Real.exp (-x ^ 2 / 2) * (cdf Pn x - cdf G x) ≤
      (|x| * (1 + |x|) ^ q * Real.exp (-x ^ 2 / 2)) *
        weightedKolmogorovMeasureDist abs q Pn G := by
    have hdom := mul_abs_cdf_sub_le_weightedKolmogorovMeasureDist (h := abs) (fun t ↦ abs_nonneg t)
      hq Pn G x
    rw [exhaustionWeight_apply] at hdom
    have hcancel : (1 + |x|) ^ q * (1 + |x|) ^ (-q) = 1 := by
      rw [← Real.rpow_add (by positivity : 0 < 1 + |x|), add_neg_cancel, Real.rpow_zero]
    have hmul : |x| * Real.exp (-x ^ 2 / 2) * |cdf Pn x - cdf G x| =
        (|x| * (1 + |x|) ^ q * Real.exp (-x ^ 2 / 2)) *
          ((1 + |x|) ^ (-q) * |cdf Pn x - cdf G x|) := by
      conv_lhs => rw [← mul_one (|x| * Real.exp (-x ^ 2 / 2) * |cdf Pn x - cdf G x|), ← hcancel]
      ring
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), hmul]
    exact mul_le_mul_of_nonneg_left hdom (by positivity)
  have hint_le : ∫ x, x * Real.exp (-x ^ 2 / 2) * (cdf Pn x - cdf G x) ≤
      Mq * weightedKolmogorovMeasureDist abs q Pn G :=
    (integral_mono (hdiff_eq ▸ (hcdf_int Pn).sub (hcdf_int G))
      (hk_int.mul_const _) hpt_le).trans_eq (integral_mul_const _ _)
  have hMq1 := mul_le_mul_of_nonneg_right (by linarith : Mq ≤ Mq + 1)
    (weightedKolmogorovMeasureDist_nonneg (h := abs) (fun t ↦ abs_nonneg t) q Pn G)
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀' (by linarith : 0 < Mq + 1)).mpr (((hcf_low n hn).trans
    (hbridge.symm ▸ hint_le)).trans hMq1)

/-- Main obstruction theorem: for EVERY regular locally bounded exhaustion `h` and EVERY
weight exponent `q ≥ 0`, there exist `c > 0` and `N₀ ≥ 1` such that for all `n ≥ N₀`,
`c * n ^ (-1 / 4 : ℝ) ≤ weightedKolmogorovMeasureDist h q (P.map (stdPartialSum X P n)) Φ`. -/
theorem exists_weightedKolmogorovMeasureDist_gaussSymPareto_lower_bound {h : ℝ → ℝ}
    {c₁ c₂ t₀ q : ℝ} (hh : IsRegularExhaustion h c₁ c₂ t₀)
    (hlb : IsLocallyBoundedExhaustion h) (hq : 0 ≤ q) :
    ∃ c > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀,
      c * (n : ℝ) ^ (-1 / 4 : ℝ) ≤
        weightedKolmogorovMeasureDist h q
          (gaussSymParetoProb.map (stdPartialSum gaussSymParetoRV gaussSymParetoProb n))
          (gaussianReal 0 1) := by
  obtain ⟨C₁, hC₁, _, _, heq⟩ :=
    weightedKolmogorovMeasureDist_equiv_abs_of_isRegularExhaustion hh hlb hq
  obtain ⟨c, hc, N₀, hN₀, hlow⟩ :=
    exists_weightedKolmogorovMeasureDist_abs_gaussSymPareto_lower_bound hq
  refine ⟨C₁ * c, mul_pos hC₁ hc, N₀, hN₀, fun n hn ↦ ?_⟩
  simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left (hlow n hn) hC₁.le).trans (heq _ _).1

end Papers.arxiv_2601_04490
