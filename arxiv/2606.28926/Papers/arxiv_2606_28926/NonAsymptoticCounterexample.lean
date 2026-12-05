module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Liu, Huaze Tang, Shao-Lun Huang, "A
   Theoretical Interpretation of In-Context Learning via Probabilistic Modeling",
   arXiv:2606.28926 (v1), https://arxiv.org/abs/2606.28926. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28926.Defs
public import Papers.arxiv_2606_28926.NonAsymptoticCoeffs
public import Papers.arxiv_2606_28926.ScoreMoments

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2606_28926.ExpFamilyCalc

/-!
# Genuine Counterexample to the Verbatim Theorem 2 Bound and Non-Gaussian Witness

Constructs a one-parameter family of genuine one-dimensional non-Gaussian conditional exponential
families `mixExpFamily t ht` ($K = 1$, $n = 1$, $\mathcal{X} = \mathrm{Unit}$, $\mathcal{Y} =
\mathbb{R}$, $\mathcal{A} = \mathbb{R}$, reference measure Lebesgue `volume`, strictly
$x$-independent symmetric Gaussian-mixture base density
$P_Y(y) = \frac{1}{2}\phi(y - 30) + \frac{1}{2}\phi(y + 30)$, and sufficient statistic
$f_t(x, y) = t y$ for $t > 0$) to establish two results for Section IV of *A Theoretical
Interpretation of In-Context Learning via Probabilistic Modeling* (Zhenyu Liu, Huaze Tang, Shao-Lun
Huang, `arXiv:2606.28926v1`):

1. **Counterexample to the verbatim Theorem 2 inequality (`theorem2_verbatim_counterexample`)**:
   all five standing regularity assumptions, Bartlett's second identity, convexity of $\mathcal{A}$,
   and exact global MLE optimality (`IsMLE`) hold simultaneously with $c_1 = 901 t^2$,
   $c_2 = t^2$, $c_3 = 54000 t^3 > 0$, and $c_4 = 815403 t^4$, while the expected excessive risk
   satisfies the scale-invariant lower bound $\ell \ge 29 / 48 > 1 / 2 = r$, and the paper's
   unscaled displayed remainder constants `nonAsympCoeffA1`, `nonAsympCoeffA2`, `nonAsympCoeffA3`
   scale as $t^4, t^6, t^8 \to 0$ as $t \to 0^+$. Choosing $t > 0$ sufficiently small yields a
   strict violation of the paper's verbatim Eq. `\label{eq:non_asymp_ub}` bound.
2. **Non-Gaussian non-vacuity witness (`theorem2_nonvacuity_witness_c3_pos`)**: at $t = 1$, all
   standing hypotheses of Theorem 2 hold jointly with $c_2 = 1 \ge 1$ and strictly positive
   third-derivative bound $c_3 = 54000 > 0$.

## Main declarations

* `mixBaseDensity`, `mixLogPart`, `mixExpFamily`, `mixMLE`: symmetric bimodal Gaussian-mixture
  conditional exponential family, its closed-form log-partition function, and its unique global MLE.
* `mixExpFamily_logPartition_eq`, `mixExpFamily_isMLE`, `mixExpFamily_joint_assumptions`,
  `mixExpFamily_eerCoeff_eq`, `mixExpFamily_eer_ge`: exact log-partition formula, global MLE
  optimality, simultaneous verification of all standing assumptions, exact EER decay coefficient
  $r = 1 / 2$, and scale-invariant lower bound $\ell \ge 29 / 48$.
* `theorem2_verbatim_counterexample`: strict counterexample to the paper's verbatim Theorem 2
  inequality under all standing assumptions with $c_3 > 0$.
* `theorem2_nonvacuity_witness_c3_pos`: simultaneous non-vacuity witness for Theorem 2 with
  $c_2 = 1 \ge 1$ and $c_3 = 54000 > 0$.

## Source correspondence

* Section IV, lines 342–353, Eq. `\label{eq:non_asymp_ub}` (`ICL-ISIT-2026-V2.tex`).

## Formalization notes

* Confirms on a genuine coupled `ConditionalExponentialFamily` satisfying all five standing
  assumptions and `IsMLE` with $c_3 > 0$ that the omission of the $c_2^{-2}, c_2^{-3}, c_2^{-4}$
  factors from $a_1, a_2, a_3$ in Section IV (lines 349–351 of `ICL-ISIT-2026-V2.tex`,
  `arXiv:2606.28926v1`) causes the verbatim Eq. `\label{eq:non_asymp_ub}` inequality to fail when
  $0 < c_2 < 1$. All declarations in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_28926

open Matrix MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace MatrixOrder NNReal Topology

/-! ### Part 1: Symmetric Gaussian-Mixture Base Density and Exact Moments -/

/-- Strictly positive symmetric bimodal Gaussian-mixture base density
$P_Y(y) = \frac{1}{2}\phi(y - 30) + \frac{1}{2}\phi(y + 30)$, where $\phi = \mathcal{N}(0, 1)$. -/
noncomputable def mixBaseDensity (y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * gaussianPDFReal 30 1 y + (1 / 2 : ℝ) * gaussianPDFReal (-30) 1 y

/-- Definitional expansion of `mixBaseDensity`. -/
theorem mixBaseDensity_def (y : ℝ) :
    mixBaseDensity y =
      (1 / 2 : ℝ) * gaussianPDFReal 30 1 y + (1 / 2 : ℝ) * gaussianPDFReal (-30) 1 y := by rfl

private lemma mixBaseDensity_pos (y : ℝ) : 0 < mixBaseDensity y := by
  rw [mixBaseDensity_def]
  exact add_pos (mul_pos (by norm_num) (gaussianPDFReal_pos 30 1 y one_ne_zero))
    (mul_pos (by norm_num) (gaussianPDFReal_pos (-30) 1 y one_ne_zero))

private lemma measurable_mixBaseDensity : Measurable mixBaseDensity := by
  have h : mixBaseDensity = fun y ↦
      (1 / 2 : ℝ) * gaussianPDFReal 30 1 y + (1 / 2 : ℝ) * gaussianPDFReal (-30) 1 y :=
    funext mixBaseDensity_def
  rw [h]
  exact (measurable_const.mul (measurable_gaussianPDFReal 30 1)).add
    (measurable_const.mul (measurable_gaussianPDFReal (-30) 1))

private lemma gaussianPDFReal_mul_exp (μ u y : ℝ) :
    gaussianPDFReal μ 1 y * Real.exp (u * y) =
      Real.exp (μ * u + u ^ 2 / 2) * gaussianPDFReal (μ + u) 1 y := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]
  rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
  congr 2
  ring

private lemma integrable_gaussianPDFReal_mul_exp (μ u : ℝ) :
    Integrable (fun y ↦ gaussianPDFReal μ 1 y * Real.exp (u * y)) volume := by
  simp_rw [gaussianPDFReal_mul_exp]
  exact (integrable_gaussianPDFReal (μ + u) 1).const_mul _

private lemma integral_gaussianPDFReal_mul_exp (μ u : ℝ) :
    ∫ y, gaussianPDFReal μ 1 y * Real.exp (u * y) = Real.exp (μ * u + u ^ 2 / 2) := by
  simp_rw [gaussianPDFReal_mul_exp]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one (μ + u) one_ne_zero, mul_one]

private lemma integrable_mixBaseDensity_mul_exp (u : ℝ) :
    Integrable (fun y ↦ mixBaseDensity y * Real.exp (u * y)) volume := by
  have h : (fun y ↦ mixBaseDensity y * Real.exp (u * y)) = fun y ↦
      (1 / 2 : ℝ) * (gaussianPDFReal 30 1 y * Real.exp (u * y)) +
      (1 / 2 : ℝ) * (gaussianPDFReal (-30) 1 y * Real.exp (u * y)) := by
    ext y; rw [mixBaseDensity_def]; ring
  rw [h]
  exact ((integrable_gaussianPDFReal_mul_exp 30 u).const_mul _).add
    ((integrable_gaussianPDFReal_mul_exp (-30) u).const_mul _)

private lemma integral_mixBaseDensity_mul_exp (u : ℝ) :
    ∫ y, mixBaseDensity y * Real.exp (u * y) = Real.exp (u ^ 2 / 2) * Real.cosh (30 * u) := by
  have h : (fun y ↦ mixBaseDensity y * Real.exp (u * y)) = fun y ↦
      (1 / 2 : ℝ) * (gaussianPDFReal 30 1 y * Real.exp (u * y)) +
      (1 / 2 : ℝ) * (gaussianPDFReal (-30) 1 y * Real.exp (u * y)) := by
    ext y; rw [mixBaseDensity_def]; ring
  rw [h, integral_add ((integrable_gaussianPDFReal_mul_exp 30 u).const_mul _)
      ((integrable_gaussianPDFReal_mul_exp (-30) u).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_gaussianPDFReal_mul_exp 30 u, integral_gaussianPDFReal_mul_exp (-30) u,
    Real.cosh_eq, Real.exp_add, Real.exp_add]
  have hneg : (-30 : ℝ) * u = -(30 * u) := by ring
  rw [hneg]
  ring

private lemma integrable_pow_mul_gaussian (μ : ℝ) (p : ℕ) (hp : p ≤ 4) :
    Integrable (fun z : ℝ ↦ z ^ p * gaussianPDFReal μ 1 z) volume := by
  have hdom : Integrable (fun z : ℝ ↦
      24 * (gaussianPDFReal μ 1 z * Real.exp (1 * z) +
        gaussianPDFReal μ 1 z * Real.exp ((-1) * z))) volume :=
    ((integrable_gaussianPDFReal_mul_exp μ 1).add
      (integrable_gaussianPDFReal_mul_exp μ (-1))).const_mul 24
  have hmeas : Measurable (fun z : ℝ ↦ z ^ p * gaussianPDFReal μ 1 z) :=
    (measurable_id.pow_const p).mul (measurable_gaussianPDFReal μ 1)
  refine Integrable.mono' hdom hmeas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_pos (gaussianPDFReal_pos μ 1 z one_ne_zero)]
  have hexp_abs : |z| ^ p ≤ 24 * (Real.exp (1 * z) + Real.exp ((-1) * z)) := by
    have hfac : |z| ^ p / (p.factorial : ℝ) ≤ Real.exp |z| :=
      Real.pow_div_factorial_le_exp |z| (abs_nonneg z) p
    have hfac_le : (p.factorial : ℝ) ≤ 24 := by
      have : p.factorial ≤ 24 := by
        interval_cases p <;> decide
      exact_mod_cast this
    have hfac_pos : (0 : ℝ) < (p.factorial : ℝ) := by positivity
    have h1 : |z| ^ p ≤ Real.exp |z| * (p.factorial : ℝ) :=
      (div_le_iff₀ hfac_pos).mp hfac
    have h2 : Real.exp |z| ≤ Real.exp (1 * z) + Real.exp ((-1) * z) := by
      rcases le_total 0 z with hz | hz
      · rw [abs_of_nonneg hz, one_mul]; linarith [Real.exp_pos ((-1 : ℝ) * z)]
      · rw [abs_of_nonpos hz, neg_one_mul]; linarith [Real.exp_pos ((1 : ℝ) * z)]
    nlinarith [Real.exp_pos |z|]
  have hpos := (gaussianPDFReal_pos μ 1 z one_ne_zero).le
  nlinarith

private lemma hasDerivAt_stdGaussian (z : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-z * gaussianPDFReal 0 1 z) z := by
  have hfun : gaussianPDFReal 0 1 =
      fun x ↦ (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) := by
    ext x; simp [gaussianPDFReal_def]
  rw [hfun]
  have hinner : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-z) z := by
    convert (((hasDerivAt_pow 2 z).neg).div_const 2) using 1; ring
  convert (hinner.exp.const_mul (√(2 * π))⁻¹) using 1; ring

private lemma tendsto_neg_pow_mul_stdGaussian_atTop (k : ℕ) (hk : k ≤ 3) :
    Tendsto (fun z : ℝ ↦ -(z ^ k) * gaussianPDFReal 0 1 z) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun z : ℝ ↦ (√(2 * π))⁻¹ * (8 / z)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    have hz_pos : 0 < z := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_pow, abs_of_pos hz_pos,
      abs_of_pos (gaussianPDFReal_pos 0 1 z one_ne_zero)]
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    have hzk : z ^ k ≤ z ^ 3 := pow_le_pow_right₀ hz hk
    have hexp_ge : z ^ 4 / 8 ≤ Real.exp (z ^ 2 / 2) := by
      have h2 := Real.pow_div_factorial_le_exp (z ^ 2 / 2) (by positivity) 2
      have : (z ^ 2 / 2) ^ 2 / ((2 : ℕ).factorial : ℝ) = z ^ 4 / 8 := by norm_num; ring
      linarith
    have hexp_inv : Real.exp (-z ^ 2 / 2) ≤ 8 / z ^ 4 := by
      have hneg : -z ^ 2 / 2 = -(z ^ 2 / 2) := by ring
      rw [hneg, Real.exp_neg, ← one_div]
      rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      linarith
    have hmul : z ^ k * Real.exp (-z ^ 2 / 2) ≤ 8 / z := by
      calc z ^ k * Real.exp (-z ^ 2 / 2)
          ≤ z ^ 3 * (8 / z ^ 4) :=
            mul_le_mul hzk hexp_inv (Real.exp_pos _).le (by positivity)
        _ = 8 / z := by field_simp [hz_pos.ne']
    have hc : 0 ≤ (√(2 * π))⁻¹ := by positivity
    nlinarith
  · simpa only [mul_zero, id_eq] using
      (tendsto_const_nhds.div_atTop tendsto_id).const_mul (√(2 * π))⁻¹

private lemma tendsto_neg_pow_mul_stdGaussian_atBot (k : ℕ) (hk : k ≤ 3) :
    Tendsto (fun z : ℝ ↦ -(z ^ k) * gaussianPDFReal 0 1 z) atBot (𝓝 0) := by
  have hcomp := (tendsto_neg_pow_mul_stdGaussian_atTop k hk).comp tendsto_neg_atBot_atTop
  have heq : (fun z : ℝ ↦ -(z ^ k) * gaussianPDFReal 0 1 z) =
      fun z ↦ (-1 : ℝ) ^ k * (-((-z) ^ k) * gaussianPDFReal 0 1 (-z)) := by
    ext z
    have hpdf : gaussianPDFReal 0 1 (-z) = gaussianPDFReal 0 1 z := by
      simp [gaussianPDFReal_def]
    rw [hpdf, neg_eq_neg_one_mul z, mul_pow]
    have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    calc -(z ^ k) * gaussianPDFReal 0 1 z
        = -(((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * z ^ k) * gaussianPDFReal 0 1 z := by rw [hsq, one_mul]
      _ = (-1 : ℝ) ^ k * (-((-1 : ℝ) ^ k * z ^ k) * gaussianPDFReal 0 1 z) := by ring
  rw [heq]
  simpa only [mul_zero, Function.comp_apply] using hcomp.const_mul ((-1 : ℝ) ^ k)

private lemma integral_sq_mul_stdGaussian :
    ∫ z : ℝ, z ^ 2 * gaussianPDFReal 0 1 z = 1 := by
  have hderiv : ∀ z : ℝ, HasDerivAt (fun x ↦ -x * gaussianPDFReal 0 1 x)
      ((z ^ 2 - 1) * gaussianPDFReal 0 1 z) z := fun z ↦ by
    have hfn : (fun x : ℝ ↦ -x * gaussianPDFReal 0 1 x) =
        fun x ↦ -(id x * gaussianPDFReal 0 1 x) := by ext x; simp
    rw [hfn]
    convert ((hasDerivAt_id z).mul (hasDerivAt_stdGaussian z)).neg using 1
    simp only [id_eq]; ring
  have hint : Integrable (fun z : ℝ ↦ (z ^ 2 - 1) * gaussianPDFReal 0 1 z) volume := by
    have h : (fun z : ℝ ↦ (z ^ 2 - 1) * gaussianPDFReal 0 1 z) =
        fun z ↦ z ^ 2 * gaussianPDFReal 0 1 z - gaussianPDFReal 0 1 z := by ext z; ring
    rw [h]
    exact (integrable_pow_mul_gaussian 0 2 (by decide)).sub (integrable_gaussianPDFReal 0 1)
  have htop : Tendsto (fun z : ℝ ↦ -z * gaussianPDFReal 0 1 z) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_neg_pow_mul_stdGaussian_atTop 1 (by decide)
  have hbot : Tendsto (fun z : ℝ ↦ -z * gaussianPDFReal 0 1 z) atBot (𝓝 0) := by
    simpa only [pow_one] using tendsto_neg_pow_mul_stdGaussian_atBot 1 (by decide)
  have hzero : ∫ z : ℝ, (z ^ 2 - 1) * gaussianPDFReal 0 1 z = 0 := by
    simpa only [sub_self] using integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
  have hsplit : (fun z : ℝ ↦ (z ^ 2 - 1) * gaussianPDFReal 0 1 z) =
      fun z ↦ z ^ 2 * gaussianPDFReal 0 1 z - gaussianPDFReal 0 1 z := by ext z; ring
  rw [hsplit, integral_sub (integrable_pow_mul_gaussian 0 2 (by decide))
    (integrable_gaussianPDFReal 0 1), integral_gaussianPDFReal_eq_one 0 one_ne_zero] at hzero
  linarith

private lemma integral_pow_four_mul_stdGaussian :
    ∫ z : ℝ, z ^ 4 * gaussianPDFReal 0 1 z = 3 := by
  have hderiv : ∀ z : ℝ, HasDerivAt (fun x ↦ -(x ^ 3) * gaussianPDFReal 0 1 x)
      ((z ^ 4 - 3 * z ^ 2) * gaussianPDFReal 0 1 z) z := fun z ↦ by
    have hfn : (fun x : ℝ ↦ -(x ^ 3) * gaussianPDFReal 0 1 x) =
        fun x ↦ -(x ^ 3 * gaussianPDFReal 0 1 x) := by ext x; ring
    rw [hfn]
    convert ((hasDerivAt_pow 3 z).mul (hasDerivAt_stdGaussian z)).neg using 1
    ring
  have hint : Integrable (fun z : ℝ ↦ (z ^ 4 - 3 * z ^ 2) * gaussianPDFReal 0 1 z) volume := by
    have h : (fun z : ℝ ↦ (z ^ 4 - 3 * z ^ 2) * gaussianPDFReal 0 1 z) =
        fun z ↦ z ^ 4 * gaussianPDFReal 0 1 z - 3 * (z ^ 2 * gaussianPDFReal 0 1 z) := by
      ext z; ring
    rw [h]
    exact (integrable_pow_mul_gaussian 0 4 (by decide)).sub
      ((integrable_pow_mul_gaussian 0 2 (by decide)).const_mul 3)
  have hzero : ∫ z : ℝ, (z ^ 4 - 3 * z ^ 2) * gaussianPDFReal 0 1 z = 0 := by
    simpa only [sub_self] using integral_of_hasDerivAt_of_tendsto hderiv hint
      (tendsto_neg_pow_mul_stdGaussian_atBot 3 (by decide))
      (tendsto_neg_pow_mul_stdGaussian_atTop 3 (by decide))
  have hsplit : (fun z : ℝ ↦ (z ^ 4 - 3 * z ^ 2) * gaussianPDFReal 0 1 z) =
      fun z ↦ z ^ 4 * gaussianPDFReal 0 1 z - 3 * (z ^ 2 * gaussianPDFReal 0 1 z) := by
    ext z; ring
  rw [hsplit, integral_sub (integrable_pow_mul_gaussian 0 4 (by decide))
      ((integrable_pow_mul_gaussian 0 2 (by decide)).const_mul 3),
    integral_const_mul, integral_sq_mul_stdGaussian] at hzero
  linarith

private lemma integral_pow_four_mul_mixBaseDensity :
    ∫ y : ℝ, y ^ 4 * mixBaseDensity y = 815403 := by
  have hshift : ∀ μ : ℝ,
      ∫ y : ℝ, y ^ 4 * gaussianPDFReal μ 1 y =
        ∫ z : ℝ, (z + μ) ^ 4 * gaussianPDFReal 0 1 z := fun μ ↦ by
    rw [← integral_add_right_eq_self (fun y : ℝ ↦ y ^ 4 * gaussianPDFReal μ 1 y) μ]
    congr 1; ext z
    rw [gaussianPDFReal_add, sub_self]
  have hcomp : ∀ μ : ℝ,
      Integrable (fun z : ℝ ↦ (z + μ) ^ 4 * gaussianPDFReal 0 1 z) volume := fun μ ↦ by
    have hexp : (fun z : ℝ ↦ (z + μ) ^ 4 * gaussianPDFReal 0 1 z) =
        fun z ↦ z ^ 4 * gaussianPDFReal 0 1 z +
          (4 * μ) * (z ^ 3 * gaussianPDFReal 0 1 z) +
          (6 * μ ^ 2) * (z ^ 2 * gaussianPDFReal 0 1 z) +
          (4 * μ ^ 3) * (z ^ 1 * gaussianPDFReal 0 1 z) +
          μ ^ 4 * gaussianPDFReal 0 1 z := by ext z; ring
    rw [hexp]
    exact ((((integrable_pow_mul_gaussian 0 4 (by decide)).add
      ((integrable_pow_mul_gaussian 0 3 (by decide)).const_mul _)).add
      ((integrable_pow_mul_gaussian 0 2 (by decide)).const_mul _)).add
      ((integrable_pow_mul_gaussian 0 1 (by decide)).const_mul _)).add
      ((integrable_gaussianPDFReal 0 1).const_mul _)
  have hint_shift : ∀ μ : ℝ,
      Integrable (fun y : ℝ ↦ y ^ 4 * gaussianPDFReal μ 1 y) volume := fun μ ↦
    integrable_pow_mul_gaussian μ 4 (by decide)
  have hrew : (fun y : ℝ ↦ y ^ 4 * mixBaseDensity y) = fun y ↦
      (1 / 2 : ℝ) * (y ^ 4 * gaussianPDFReal 30 1 y) +
      (1 / 2 : ℝ) * (y ^ 4 * gaussianPDFReal (-30) 1 y) := by
    ext y; rw [mixBaseDensity_def]; ring
  rw [hrew, integral_add ((hint_shift 30).const_mul _) ((hint_shift (-30)).const_mul _),
    integral_const_mul, integral_const_mul, hshift 30, hshift (-30)]
  have hi1 : Integrable (fun z : ℝ ↦ (1 / 2 : ℝ) * ((z + 30) ^ 4 * gaussianPDFReal 0 1 z))
      volume := (hcomp 30).const_mul _
  have hi2 : Integrable (fun z : ℝ ↦ (1 / 2 : ℝ) * ((z + (-30)) ^ 4 * gaussianPDFReal 0 1 z))
      volume := (hcomp (-30)).const_mul _
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2]
  have hcancel : (fun z : ℝ ↦ (1 / 2 : ℝ) * ((z + 30) ^ 4 * gaussianPDFReal 0 1 z) +
        (1 / 2 : ℝ) * ((z + (-30)) ^ 4 * gaussianPDFReal 0 1 z)) =
      fun z ↦ (z ^ 4 * gaussianPDFReal 0 1 z +
        5400 * (z ^ 2 * gaussianPDFReal 0 1 z)) + 810000 * gaussianPDFReal 0 1 z := by
    ext z; ring
  have hi42 : Integrable (fun z : ℝ ↦
      z ^ 4 * gaussianPDFReal 0 1 z + 5400 * (z ^ 2 * gaussianPDFReal 0 1 z)) volume :=
    (integrable_pow_mul_gaussian 0 4 (by decide)).add
      ((integrable_pow_mul_gaussian 0 2 (by decide)).const_mul 5400)
  rw [hcancel, integral_add hi42 ((integrable_gaussianPDFReal 0 1).const_mul 810000),
    integral_add (integrable_pow_mul_gaussian 0 4 (by decide))
      ((integrable_pow_mul_gaussian 0 2 (by decide)).const_mul 5400),
    integral_const_mul, integral_const_mul, integral_pow_four_mul_stdGaussian,
    integral_sq_mul_stdGaussian, integral_gaussianPDFReal_eq_one 0 one_ne_zero]
  norm_num

/-! ### Part 2: Closed-Form Log-Partition Function and Its Derivatives -/

/-- Closed-form unit-scale log-partition function
$b_1(u) = \frac{1}{2} u^2 + \log \cosh(30 u)$ of the symmetric Gaussian-mixture family. -/
noncomputable def mixLogPart (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * u ^ 2 + Real.log (Real.cosh (30 * u))

/-- Definitional expansion of `mixLogPart`. -/
theorem mixLogPart_def (u : ℝ) :
    mixLogPart u = (1 / 2 : ℝ) * u ^ 2 + Real.log (Real.cosh (30 * u)) := by rfl

private noncomputable def mixLogPart' (u : ℝ) : ℝ :=
  u + 30 * Real.tanh (30 * u)

private lemma mixLogPart'_def (u : ℝ) : mixLogPart' u = u + 30 * Real.tanh (30 * u) := by rfl

private noncomputable def mixLogPart'' (u : ℝ) : ℝ :=
  1 + 900 / Real.cosh (30 * u) ^ 2

private noncomputable def mixLogPart''' (u : ℝ) : ℝ :=
  -54000 * Real.tanh (30 * u) / Real.cosh (30 * u) ^ 2

private lemma abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
    div_le_one (Real.cosh_pos x)]
  have hsq : Real.sinh x ^ 2 ≤ Real.cosh x ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq x]
  have h := (sq_le_sq.mp hsq)
  rwa [abs_of_pos (Real.cosh_pos x)] at h

private lemma tanh_lt_one (x : ℝ) : Real.tanh x < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos x), Real.sinh_eq, Real.cosh_eq]
  linarith [Real.exp_pos (-x)]

private lemma hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have hfun : Real.tanh = fun y ↦ Real.sinh y / Real.cosh y :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  have hd := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  convert hd using 1
  have h := Real.cosh_sq_sub_sinh_sq x
  rw [sq, sq] at h
  rw [h]

private lemma hasDerivAt_mixLogPart (u : ℝ) : HasDerivAt mixLogPart (mixLogPart' u) u := by
  have hfun : mixLogPart = fun x ↦ (1 / 2 : ℝ) * x ^ 2 + Real.log (Real.cosh (30 * x)) :=
    funext mixLogPart_def
  rw [hfun]
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) u u := by
    convert (hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ) using 1; ring
  have hmul : HasDerivAt (fun x : ℝ ↦ 30 * x) 30 u := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id u).const_mul (30 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.cosh (30 * x)) (Real.sinh (30 * u) * 30) u :=
    (Real.hasDerivAt_cosh (30 * u)).comp u hmul
  have h3 : HasDerivAt (fun x : ℝ ↦ Real.log (Real.cosh (30 * x)))
      (30 * Real.tanh (30 * u)) u := by
    convert h2.log (Real.cosh_pos (30 * u)).ne' using 1
    rw [Real.tanh_eq_sinh_div_cosh]; ring
  exact h1.add h3

private lemma hasDerivAt_mixLogPart' (u : ℝ) : HasDerivAt mixLogPart' (mixLogPart'' u) u := by
  have hfun : mixLogPart' = fun x : ℝ ↦ x + 30 * Real.tanh (30 * x) :=
    funext mixLogPart'_def
  rw [hfun]
  have hmul : HasDerivAt (fun x : ℝ ↦ 30 * x) 30 u := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id u).const_mul (30 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.tanh (30 * x))
      ((1 / Real.cosh (30 * u) ^ 2) * 30) u :=
    (hasDerivAt_tanh (30 * u)).comp u hmul
  have hadd : HasDerivAt (fun x : ℝ ↦ x + 30 * Real.tanh (30 * x))
      (1 + 30 * ((1 / Real.cosh (30 * u) ^ 2) * 30)) u :=
    (hasDerivAt_id u).add (h2.const_mul 30)
  convert hadd using 1
  dsimp [mixLogPart'']
  ring

private lemma hasDerivAt_mixLogPart'' (u : ℝ) : HasDerivAt mixLogPart'' (mixLogPart''' u) u := by
  have hmul : HasDerivAt (fun x : ℝ ↦ 30 * x) 30 u := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id u).const_mul (30 : ℝ)
  have hc : HasDerivAt (fun x : ℝ ↦ Real.cosh (30 * x)) (Real.sinh (30 * u) * 30) u :=
    (Real.hasDerivAt_cosh (30 * u)).comp u hmul
  have hc2 : HasDerivAt (fun x : ℝ ↦ Real.cosh (30 * x) ^ 2)
      (2 * Real.cosh (30 * u) * (Real.sinh (30 * u) * 30)) u := by
    have hpow := hc.pow 2
    convert hpow using 1
    ring
  have hdiv : HasDerivAt (fun x : ℝ ↦ 900 / Real.cosh (30 * x) ^ 2)
      (mixLogPart''' u) u := by
    have hq := (hasDerivAt_const u (900 : ℝ)).div hc2 (pow_ne_zero 2 (Real.cosh_pos (30 * u)).ne')
    convert hq using 1
    dsimp [mixLogPart''']
    rw [Real.tanh_eq_sinh_div_cosh]
    have hne : Real.cosh (30 * u) ≠ 0 := (Real.cosh_pos (30 * u)).ne'
    field_simp [hne]; ring
  have hadd : HasDerivAt mixLogPart'' (0 + mixLogPart''' u) u :=
    (hasDerivAt_const u (1 : ℝ)).add hdiv
  simpa only [zero_add] using hadd

private lemma one_le_mixLogPart'' (u : ℝ) : 1 ≤ mixLogPart'' u := by
  dsimp [mixLogPart'']
  have h : 0 ≤ 900 / Real.cosh (30 * u) ^ 2 := by positivity
  linarith

private lemma mixLogPart''_le (u : ℝ) : mixLogPart'' u ≤ 901 := by
  dsimp [mixLogPart'']
  have h1 : 1 ≤ Real.cosh (30 * u) ^ 2 := one_le_pow₀ (Real.one_le_cosh (30 * u))
  have h2 : 900 / Real.cosh (30 * u) ^ 2 ≤ 900 := div_le_self (by norm_num) h1
  linarith

private lemma abs_mixLogPart'''_le (u : ℝ) : |mixLogPart''' u| ≤ 54000 := by
  dsimp [mixLogPart''']
  rw [abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 54000),
    abs_of_pos (pow_pos (Real.cosh_pos (30 * u)) 2)]
  have h1 : 1 ≤ Real.cosh (30 * u) ^ 2 := one_le_pow₀ (Real.one_le_cosh (30 * u))
  have h2 : 54000 * |Real.tanh (30 * u)| ≤ 54000 := by
    nlinarith [abs_tanh_le_one (30 * u)]
  exact (div_le_self (by positivity) h1).trans h2

private lemma strictMono_mixLogPart' : StrictMono mixLogPart' :=
  strictMono_of_deriv_pos fun u ↦ by
    rw [(hasDerivAt_mixLogPart' u).deriv]
    linarith [one_le_mixLogPart'' u]

private lemma exists_mixLogPart'_eq (s : ℝ) : ∃ u : ℝ, mixLogPart' u = s := by
  have hdiff : Differentiable ℝ mixLogPart' := fun u ↦ (hasDerivAt_mixLogPart' u).differentiableAt
  have hcont : ContinuousOn mixLogPart' (Set.Icc (s - 31) (s + 31)) :=
    hdiff.continuous.continuousOn
  have hlo : mixLogPart' (s - 31) ≤ s := by
    dsimp [mixLogPart']
    have := (abs_le.mp (abs_tanh_le_one (30 * (s - 31)))).2
    linarith
  have hhi : s ≤ mixLogPart' (s + 31) := by
    dsimp [mixLogPart']
    have := (abs_le.mp (abs_tanh_le_one (30 * (s + 31)))).1
    linarith
  obtain ⟨u, _, hu⟩ := intermediate_value_Icc (by linarith : s - 31 ≤ s + 31) hcont ⟨hlo, hhi⟩
  exact ⟨u, hu⟩

/-- Unique unit-scale MLE solution $u \in \mathbb{R}$ solving $b_1'(u) = u + 30 \tanh(30 u) = s$. -/
noncomputable def mixMLEUnit (s : ℝ) : ℝ :=
  (exists_mixLogPart'_eq s).choose

private lemma mixLogPart'_mixMLEUnit (s : ℝ) : mixLogPart' (mixMLEUnit s) = s :=
  (exists_mixLogPart'_eq s).choose_spec

private lemma strictMono_mixMLEUnit : StrictMono mixMLEUnit := by
  intro a b hab
  by_contra h
  have hle : mixMLEUnit b ≤ mixMLEUnit a := not_lt.mp h
  have h' := strictMono_mixLogPart'.monotone hle
  rw [mixLogPart'_mixMLEUnit, mixLogPart'_mixMLEUnit] at h'
  linarith

/-! ### Part 3: The Conditional Exponential Family `mixExpFamily` and Its Exact MLE `mixMLE` -/

/-- One-dimensional non-Gaussian conditional exponential family with strictly $x$-independent
symmetric Gaussian-mixture base density `mixBaseDensity`, reference measure `volume`, open convex
parameter domain $\mathcal{A} = \mathbb{R}$, and rescaled sufficient statistic $f_t(x, y) = t y$
($t > 0$). -/
noncomputable def mixExpFamily (t : ℝ) (_ : 0 < t) : ConditionalExponentialFamily 1 Unit ℝ where
  paramDomain := Set.univ
  isOpen_paramDomain := isOpen_univ
  refMeasure := volume
  baseDensity := fun _ y ↦ mixBaseDensity y
  embedding := fun _ y _ ↦ t * y
  baseDensity_pos := fun _ y ↦ mixBaseDensity_pos y
  measurable_baseDensity := fun _ ↦ measurable_mixBaseDensity
  measurable_embedding := fun _ ↦
    measurable_pi_iff.mpr fun _ ↦ measurable_const.mul measurable_id
  paramDomain_subset_naturalParamDomain := fun _ α _ ↦ by
    rw [mem_naturalParamDomain_iff, partitionFn_def]
    have hfun : expFamilyIntegrand mixBaseDensity (fun y _ ↦ t * y) α =
        fun y ↦ mixBaseDensity y * Real.exp ((α 0 * t) * y) := by
      ext y; simp [expFamilyIntegrand_apply, mul_assoc]
    rw [hfun]
    refine ⟨integrable_mixBaseDensity_mul_exp (α 0 * t), ?_⟩
    rw [integral_mixBaseDensity_mul_exp]
    exact mul_pos (Real.exp_pos _) (Real.cosh_pos _)

/-- Parameter domain of `mixExpFamily`. -/
@[simp, grind =] theorem mixExpFamily_paramDomain (t : ℝ) (ht : 0 < t) :
    (mixExpFamily t ht).paramDomain = Set.univ := by rfl

/-- Base density of `mixExpFamily` (strictly independent of $x$). -/
@[simp, grind =] theorem mixExpFamily_baseDensity (t : ℝ) (ht : 0 < t) (x : Unit) (y : ℝ) :
    (mixExpFamily t ht).baseDensity x y = mixBaseDensity y := by rfl

/-- Sufficient-statistic embedding of `mixExpFamily`. -/
@[simp, grind =] theorem mixExpFamily_embedding (t : ℝ) (ht : 0 < t) (x : Unit) (y : ℝ)
    (k : Fin 1) : (mixExpFamily t ht).embedding x y k = t * y := by rfl

/-- Closed-form log-partition function of `mixExpFamily`:
$b_t(\alpha, x) = \frac{1}{2}(t \alpha_0)^2 + \log \cosh(30 t \alpha_0)$. -/
theorem mixExpFamily_logPartition_eq (t : ℝ) (ht : 0 < t) (α : Fin 1 → ℝ) (x : Unit) :
    (mixExpFamily t ht).logPartition α x = mixLogPart (t * α 0) := by
  rw [ConditionalExponentialFamily.logPartition_def, ProbabilityTheory.logPartition_def,
    ProbabilityTheory.partitionFn_def]
  have hint : (fun y ↦ expFamilyIntegrand ((mixExpFamily t ht).baseDensity x)
      ((mixExpFamily t ht).embedding x) α y) =
      fun y ↦ mixBaseDensity y * Real.exp ((t * α 0) * y) := by
    ext y
    simp only [expFamilyIntegrand_apply, mixExpFamily_baseDensity, mixExpFamily_embedding,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    ring_nf
  have href : (mixExpFamily t ht).refMeasure = volume := by rfl
  rw [href, hint, integral_mixBaseDensity_mul_exp,
    Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp, mixLogPart_def]
  ring

/-- Unique global maximum likelihood estimator $\alpha^*_t(y) = t^{-1} \alpha^*_1(y_0)$ for
`mixExpFamily t ht` with $n = 1$ demonstration. -/
noncomputable def mixMLE (t : ℝ) (_ : 0 < t) (y : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ t⁻¹ * mixMLEUnit (y 0)

/-- Coordinate evaluation of `mixMLE`. -/
@[simp, grind =] theorem mixMLE_apply (t : ℝ) (ht : 0 < t) (y : Fin 1 → ℝ) (k : Fin 1) :
    mixMLE t ht y k = t⁻¹ * mixMLEUnit (y 0) := by rfl

/-- Global optimality (`IsMLE`) of `mixMLE t ht` for every observation $y \in \mathbb{R}^1$. -/
theorem mixExpFamily_isMLE (t : ℝ) (ht : 0 < t) (x : Fin 1 → Unit) (y : Fin 1 → ℝ) :
    (mixExpFamily t ht).toConditionalDensityFamily.IsMLE x y (mixMLE t ht y) := by
  rw [ConditionalDensityFamily.isMLE_iff,
    ConditionalExponentialFamily.toConditionalDensityFamily_paramDomain, mixExpFamily_paramDomain]
  refine ⟨Set.mem_univ _, fun α _ ↦ ?_⟩
  simp only [ConditionalDensityFamily.jointLogLikelihood_def, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton,
    ConditionalExponentialFamily.toConditionalDensityFamily_logDensity,
    mixExpFamily_baseDensity, mixExpFamily_logPartition_eq, dotProduct, mixExpFamily_embedding,
    mixMLE_apply]
  set uStar : ℝ := mixMLEUnit (y 0)
  set u : ℝ := t * α 0
  have htu : t * (t⁻¹ * uStar) = uStar := by field_simp [ht.ne']
  have htu' : t⁻¹ * uStar * (t * y 0) = uStar * y 0 := by field_simp [ht.ne']
  rw [htu, htu']
  suffices hφ : mixLogPart uStar - uStar * y 0 ≤ mixLogPart u - u * y 0 by
    have hmul : α 0 * (t * y 0) = u * y 0 := by dsimp [u]; ring
    linarith
  let φ : ℝ → ℝ := fun w ↦ mixLogPart w - w * y 0
  have hφ_deriv : ∀ w : ℝ, HasDerivAt φ (mixLogPart' w - y 0) w := fun w ↦ by
    have h1 := hasDerivAt_mixLogPart w
    have h2 : HasDerivAt (fun s : ℝ ↦ s * y 0) (y 0) w := by
      simpa only [one_mul, id_eq] using (hasDerivAt_id w).mul_const (y 0)
    exact h1.sub h2
  have hφ_diff : Differentiable ℝ φ := fun w ↦ (hφ_deriv w).differentiableAt
  rcases le_total uStar u with hle | hle
  · have hmono : MonotoneOn φ (Set.Ici uStar) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici uStar) hφ_diff.continuous.continuousOn
        hφ_diff.differentiableOn fun w hw ↦ ?_
      rw [(hφ_deriv w).deriv, ← mixLogPart'_mixMLEUnit (y 0)]
      have hw' : uStar ≤ w := le_of_lt (by simpa [interior_Ici] using hw)
      linarith [strictMono_mixLogPart'.monotone hw']
    exact hmono (by simp) hle hle
  · have hanti : AntitoneOn φ (Set.Iic uStar) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic uStar) hφ_diff.continuous.continuousOn
        hφ_diff.differentiableOn fun w hw ↦ ?_
      rw [(hφ_deriv w).deriv, ← mixLogPart'_mixMLEUnit (y 0)]
      have hw' : w ≤ uStar := le_of_lt (by simpa [interior_Iic] using hw)
      linarith [strictMono_mixLogPart'.monotone hw']
    exact hanti hle (by simp) hle

private lemma partialDeriv_mixLogPart_scaled (t : ℝ) (ht : 0 < t) (x : Unit) (α : Fin 1 → ℝ)
    (k : Fin 1) :
    partialDeriv k (fun α' ↦ (mixExpFamily t ht).logPartition α' x) α =
      t * mixLogPart' (t * α 0) := by
  have hk : k = 0 := Subsingleton.elim k 0
  subst hk
  rw [partialDeriv_def]
  have hfun : (fun s : ℝ ↦ (mixExpFamily t ht).logPartition (Function.update α 0 s) x) =
      fun s ↦ mixLogPart (t * s) := by
    ext s; rw [mixExpFamily_logPartition_eq]; simp
  rw [hfun]
  have hmul : HasDerivAt (fun s : ℝ ↦ t * s) t (α 0) := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id (α 0)).const_mul t
  have hd : HasDerivAt (fun s : ℝ ↦ mixLogPart (t * s)) (mixLogPart' (t * α 0) * t) (α 0) :=
    (hasDerivAt_mixLogPart (t * α 0)).comp (α 0) hmul
  rw [hd.deriv]; ring

private lemma hessian_mixLogPart_scaled (t : ℝ) (ht : 0 < t) (x : Unit) (α : Fin 1 → ℝ)
    (j k : Fin 1) :
    hessian (fun α' ↦ (mixExpFamily t ht).logPartition α' x) α j k =
      t ^ 2 * mixLogPart'' (t * α 0) := by
  have hj : j = 0 := Subsingleton.elim j 0
  have hk : k = 0 := Subsingleton.elim k 0
  subst hj; subst hk
  rw [hessian_apply, partialDeriv_def]
  have hfun : (fun s : ℝ ↦ partialDeriv 0 (fun α' ↦ (mixExpFamily t ht).logPartition α' x)
      (Function.update α 0 s)) = fun s ↦ t * mixLogPart' (t * s) := by
    ext s; rw [partialDeriv_mixLogPart_scaled]; simp
  rw [hfun]
  have hmul : HasDerivAt (fun s : ℝ ↦ t * s) t (α 0) := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id (α 0)).const_mul t
  have hd : HasDerivAt (fun s : ℝ ↦ t * mixLogPart' (t * s))
      (t * (mixLogPart'' (t * α 0) * t)) (α 0) :=
    ((hasDerivAt_mixLogPart' (t * α 0)).comp (α 0) hmul).const_mul t
  rw [hd.deriv]; ring

private lemma partialDeriv3_mixLogPart_scaled (t : ℝ) (ht : 0 < t) (x : Unit) (α : Fin 1 → ℝ)
    (j k l : Fin 1) :
    partialDeriv3 j k l (fun α' ↦ (mixExpFamily t ht).logPartition α' x) α =
      t ^ 3 * mixLogPart''' (t * α 0) := by
  have hj : j = 0 := Subsingleton.elim j 0
  have hk : k = 0 := Subsingleton.elim k 0
  have hl : l = 0 := Subsingleton.elim l 0
  subst hj; subst hk; subst hl
  rw [partialDeriv3_def, partialDeriv_def]
  have hfun : (fun s : ℝ ↦ partialDeriv 0 (partialDeriv 0
      (fun α' ↦ (mixExpFamily t ht).logPartition α' x)) (Function.update α 0 s)) =
      fun s ↦ t ^ 2 * mixLogPart'' (t * s) := by
    ext s
    simpa [hessian_apply] using hessian_mixLogPart_scaled t ht x (Function.update α 0 s) 0 0
  rw [hfun]
  have hmul : HasDerivAt (fun s : ℝ ↦ t * s) t (α 0) := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id (α 0)).const_mul t
  have hd : HasDerivAt (fun s : ℝ ↦ t ^ 2 * mixLogPart'' (t * s))
      (t ^ 2 * (mixLogPart''' (t * α 0) * t)) (α 0) :=
    ((hasDerivAt_mixLogPart'' (t * α 0)).comp (α 0) hmul).const_mul (t ^ 2)
  rw [hd.deriv]; ring

private lemma le_minSingularValue_fin1 {H : Matrix (Fin 1) (Fin 1) ℝ} {c₂ : ℝ}
    (_hc₂ : 0 ≤ c₂) (habs : c₂ ≤ |H 0 0|) : c₂ ≤ H.minSingularValue := by
  let A := Matrix.toEuclideanLin H
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) := ⟨0, by rw [hfin]; norm_num⟩
  let u : Fin 1 → ℝ := WithLp.ofLp (A.rightSingularBasis idx)
  have hnorm_u : vecNorm u = 1 := by
    rw [vecNorm_eq_norm_toLp]; exact A.rightSingularBasis.norm_eq_one idx
  have hnorm_Hu : vecNorm (H *ᵥ u) = H.minSingularValue := by
    rw [vecNorm_eq_norm_toLp, Matrix.minSingularValue_def, Fintype.card_fin]
    have hAu : WithLp.toLp 2 (H *ᵥ u) = A (A.rightSingularBasis idx) := rfl
    rw [hAu, A.norm_apply_rightSingularBasis idx]
  have hstretch : c₂ * vecNorm u ≤ vecNorm (H *ᵥ u) := by
    rw [vecNorm_def, vecNorm_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.mulVec,
      dotProduct, Real.sqrt_sq_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)
  rwa [hnorm_u, mul_one, hnorm_Hu] at hstretch

private lemma mixExpFamily_condMeasure_zero (t : ℝ) (ht : 0 < t) (x : Unit) :
    (mixExpFamily t ht).condMeasure 0 x =
      volume.withDensity (fun y ↦ ENNReal.ofReal (mixBaseDensity y)) := by
  rw [ConditionalExponentialFamily.condMeasure_def, ProbabilityTheory.expFamilyMeasure_def]
  have href : (mixExpFamily t ht).refMeasure = volume := by rfl
  rw [href]
  congr 1; ext y
  have hlp : ProbabilityTheory.logPartition volume ((mixExpFamily t ht).baseDensity x)
      ((mixExpFamily t ht).embedding x) 0 = 0 := by
    have h := mixExpFamily_logPartition_eq t ht 0 x
    rw [ConditionalExponentialFamily.logPartition_def] at h
    rw [href] at h
    rw [h, Pi.zero_apply, mul_zero, mixLogPart_def]
    simp
  rw [ProbabilityTheory.expFamilyPDFReal_apply, hlp]
  simp [mixExpFamily_baseDensity]

private lemma mixExpFamily_score_zero (t : ℝ) (ht : 0 < t) (x : Unit) (y : ℝ) (k : Fin 1) :
    (mixExpFamily t ht).toConditionalDensityFamily.score 0 x y k = t * y := by
  rw [(mixExpFamily t ht).score_toConditionalDensityFamily (Set.mem_univ 0) x y,
    Pi.sub_apply, mixExpFamily_embedding, grad_apply, partialDeriv_mixLogPart_scaled]
  simp [mixLogPart']

/-! ### Part 4: Joint Regularity Assumptions, EER Bounds, Counterexample, and Witness -/

/-- Simultaneous verification of convexity of $\mathcal{A}$, global MLE optimality (`IsMLE`), all
five standing regularity assumptions (with $c_1 = 901 t^2$, $c_2 = t^2$, $c_3 = 54000 t^3 > 0$,
$c_4 = 815403 t^4$), and Bartlett's second identity for `mixExpFamily t ht` ($t > 0$). -/
theorem mixExpFamily_joint_assumptions (t : ℝ) (ht : 0 < t) :
    let E := mixExpFamily t ht
    let P := E.toConditionalDensityFamily
    let xQ : Unit := ()
    let x : Fin 1 → Unit := fun _ ↦ ()
    Convex ℝ E.paramDomain ∧
      (0 : Fin 1 → ℝ) ∈ E.paramDomain ∧
      (∀ y : Fin 1 → ℝ, P.IsMLE x y (mixMLE t ht y)) ∧
      P.HasZeroMeanScore ∧
      P.HasScoreCovarianceFIM 0 x ∧
      P.HasBoundedFIM xQ x (901 * t ^ 2) ∧
      P.HasHessianSingularValueLowerBound x (t ^ 2) ∧
      P.HasBoundedThirdPartialDeriv xQ x (54000 * t ^ 3) ∧
      (0 : ℝ) < 54000 * t ^ 3 ∧
      P.HasBoundedScoreFourthMoment 0 x (815403 * t ^ 4) := by
  dsimp only
  set E := mixExpFamily t ht
  set P := E.toConditionalDensityFamily
  set xQ : Unit := ()
  set x : Fin 1 → Unit := fun _ ↦ ()
  have hReg : P.HasZeroMeanScore := E.hasZeroMeanScore_toConditionalDensityFamily
  have hCov : P.HasScoreCovarianceFIM 0 x := by
    rw [ConditionalDensityFamily.hasScoreCovarianceFIM_iff]
    have hReg' := (ConditionalDensityFamily.hasZeroMeanScore_iff P).mp hReg
    have hmem0 : (0 : Fin 1 → ℝ) ∈ P.paramDomain := by
      dsimp only [P]
      rw [ConditionalExponentialFamily.toConditionalDensityFamily_paramDomain]
      exact Set.mem_univ 0
    refine ⟨fun i k ↦ (hReg' (x i) 0 hmem0 k).1, fun i j k ↦ ?_, fun i j k ↦ ?_⟩
    · dsimp only [P]
      rw [ConditionalExponentialFamily.toConditionalDensityFamily_condMeasure]
      exact E.integrable_score_mul_score_condMeasure (Set.mem_univ 0) (x i) j k
    · dsimp only [P]
      rw [ConditionalExponentialFamily.toConditionalDensityFamily_condMeasure]
      exact E.integral_score_mul_score_eq_fim (Set.mem_univ 0) (x i) j k
  have hFIM : P.HasBoundedFIM xQ x (901 * t ^ 2) := by
    rw [ConditionalDensityFamily.hasBoundedFIM_iff]
    have hpsd : ∀ α : Fin 1 → ℝ, ∀ u : Unit,
        ((901 * t ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - P.fim α u).PosSemidef := fun α u ↦ by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext j k; rw [Subsingleton.elim j k]; simp, fun v ↦ ?_⟩
      dsimp only [P]
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, E.fim_toConditionalDensityFamily (Set.mem_univ α) u]
      rw [hessian_mixLogPart_scaled]
      have hle : t ^ 2 * mixLogPart'' (t * α 0) ≤ 901 * t ^ 2 := by
        nlinarith [mixLogPart''_le (t * α 0), sq_nonneg t]
      nlinarith [sq_nonneg (v 0)]
    exact ⟨by positivity, fun α _ ↦ hpsd α xQ, fun α _ i ↦ hpsd α (x i)⟩
  have hH : P.HasHessianSingularValueLowerBound x (t ^ 2) := by
    rw [ConditionalDensityFamily.hasHessianSingularValueLowerBound_iff]
    refine ⟨by positivity, fun α _ y ↦ ?_⟩
    apply le_minSingularValue_fin1 (sq_nonneg t)
    dsimp only [P]
    simp only [ConditionalDensityFamily.avgHessian_apply, Nat.cast_one, inv_one, one_mul,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      E.logDensityHessian_toConditionalDensityFamily (Set.mem_univ α), Matrix.neg_apply,
      abs_neg]
    rw [hessian_mixLogPart_scaled]
    have hge : t ^ 2 ≤ t ^ 2 * mixLogPart'' (t * α 0) := by
      nlinarith [one_le_mixLogPart'' (t * α 0), sq_nonneg t]
    rw [abs_of_nonneg (le_trans (sq_nonneg t) hge)]
    exact hge
  have hThird : P.HasBoundedThirdPartialDeriv xQ x (54000 * t ^ 3) := by
    rw [ConditionalDensityFamily.hasBoundedThirdPartialDeriv_iff]
    have hbd : ∀ α : Fin 1 → ℝ, ∀ u : Unit, ∀ y : ℝ, ∀ j k l : Fin 1,
        |partialDeriv3 j k l (fun α' ↦ P.logDensity α' u y) α| ≤ 54000 * t ^ 3 :=
      fun α u y j k l ↦ by
        rw [E.partialDeriv3_toConditionalDensityFamily (Set.mem_univ α) u y j k l, abs_neg,
          partialDeriv3_mixLogPart_scaled, abs_mul, abs_of_pos (pow_pos ht 3)]
        nlinarith [abs_mixLogPart'''_le (t * α 0), pow_pos ht 3]
    exact ⟨by positivity, fun α _ y j k l ↦ hbd α xQ y j k l,
      fun α _ y i j k l ↦ hbd α (x i) y j k l⟩
  have hFourth : P.HasBoundedScoreFourthMoment 0 x (815403 * t ^ 4) := by
    rw [ConditionalDensityFamily.hasBoundedScoreFourthMoment_iff]
    intro i
    dsimp only [P]
    rw [ConditionalExponentialFamily.toConditionalDensityFamily_condMeasure]
    refine ⟨E.integrable_pow_four_vecNorm_score (Set.mem_univ 0) (x i), ?_⟩
    have hrew : (fun y : ℝ ↦ vecNorm (E.toConditionalDensityFamily.score 0 (x i) y) ^ 4) =
        fun y : ℝ ↦ t ^ 4 * y ^ 4 := by
      ext y
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_vecNorm, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, mixExpFamily_score_zero]
      ring
    have hmeas_ofReal : Measurable (fun y : ℝ ↦ ENNReal.ofReal (mixBaseDensity y)) :=
      ENNReal.measurable_ofReal.comp measurable_mixBaseDensity
    rw [mixExpFamily_condMeasure_zero, hrew,
      integral_withDensity_eq_integral_toReal_smul hmeas_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : (fun y : ℝ ↦ (ENNReal.ofReal (mixBaseDensity y)).toReal • (t ^ 4 * y ^ 4)) =
        fun y : ℝ ↦ t ^ 4 * (y ^ 4 * mixBaseDensity y) := by
      ext y
      rw [ENNReal.toReal_ofReal (mixBaseDensity_pos y).le, smul_eq_mul]; ring
    rw [hcongr, integral_const_mul, integral_pow_four_mul_mixBaseDensity]
    linarith
  exact ⟨convex_univ, Set.mem_univ 0, fun y ↦ mixExpFamily_isMLE t ht x y, hReg, hCov,
    hFIM, hH, hThird, by positivity, hFourth⟩

/-- Exact leading $1/n$ EER decay coefficient for `mixExpFamily t ht` at $\alpha_{\mathrm{true}} =
0$, $n = 1$: $r(x_{\mathrm{Q}}; x^1) = 1 / 2$ (independent of $t > 0$). -/
theorem mixExpFamily_eerCoeff_eq (t : ℝ) (ht : 0 < t) :
    (mixExpFamily t ht).toConditionalDensityFamily.eerCoeff 0 () (fun _ : Fin 1 ↦ ()) = 1 / 2 := by
  set E := mixExpFamily t ht
  set P := E.toConditionalDensityFamily
  set x : Fin 1 → Unit := fun _ ↦ ()
  have hjoint := mixExpFamily_joint_assumptions t ht
  have hReg : P.HasZeroMeanScore := hjoint.2.2.2.1
  have hCov : P.HasScoreCovarianceFIM 0 x := hjoint.2.2.2.2.1
  have hfim_val : ∀ u : Unit, P.fim 0 u 0 0 = 901 * t ^ 2 := fun u ↦ by
    rw [E.fim_toConditionalDensityFamily (Set.mem_univ 0) u, hessian_mixLogPart_scaled]
    simp [mixLogPart'']; ring
  have hA_eq : ∀ y : Fin 1 → ℝ, P.sampleNegHessian 0 x y = P.fim 0 () := fun y ↦ by
    ext j k
    have hj : j = 0 := Subsingleton.elim j 0
    have hk : k = 0 := Subsingleton.elim k 0
    subst hj; subst hk
    dsimp only [P]
    simp only [ConditionalDensityFamily.sampleNegHessian_apply,
      ConditionalDensityFamily.avgHessian_apply, Nat.cast_one, inv_one, one_mul,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      E.logDensityHessian_toConditionalDensityFamily (Set.mem_univ 0),
      E.fim_toConditionalDensityFamily (Set.mem_univ 0), Matrix.neg_apply, neg_neg]
  have hJ_pos : 0 < P.fim 0 () 0 0 := by rw [hfim_val]; positivity
  have hinv_val : (P.fim 0 ())⁻¹ 0 0 = (P.fim 0 () 0 0)⁻¹ := by
    have hdet : IsUnit (P.fim 0 ()).det := by
      rw [Matrix.det_fin_one]; exact isUnit_iff_ne_zero.mpr hJ_pos.ne'
    have hmul := congrFun (congrFun (Matrix.nonsing_inv_mul (P.fim 0 ()) hdet) 0) 0
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.one_apply_eq] at hmul
    exact eq_inv_of_mul_eq_one_left hmul
  rw [ConditionalDensityFamily.eerCoeff_def]
  have hentry : ∀ y : Fin 1 → ℝ,
      ((P.sampleNegHessian 0 x y)⁻¹ * P.sampleScoreGram 0 x y *
        (P.sampleNegHessian 0 x y)⁻¹) 0 0 =
      ((P.fim 0 () 0 0)⁻¹ * (P.fim 0 () 0 0)⁻¹) * P.sampleScoreGram 0 x y 0 0 := fun y ↦ by
    rw [hA_eq y]
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      hinv_val]
    ring
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have hcongr : (∫ y : Fin 1 → ℝ,
      (P.sampleNegHessian 0 x y)⁻¹ 0 0 * P.sampleScoreGram 0 x y 0 0 *
        (P.sampleNegHessian 0 x y)⁻¹ 0 0 ∂(P.jointCondMeasure 0 x)) =
      ∫ y : Fin 1 → ℝ,
        ((P.fim 0 () 0 0)⁻¹ * (P.fim 0 () 0 0)⁻¹) * P.sampleScoreGram 0 x y 0 0
          ∂(P.jointCondMeasure 0 x) :=
    integral_congr_ae (ae_of_all _ fun y ↦ by
      have hy := hentry y
      simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton] at hy
      exact hy)
  rw [hcongr, integral_const_mul,
    P.integral_sampleScoreGram_apply hReg
      (by dsimp only [P]; rw [ConditionalExponentialFamily.toConditionalDensityFamily_paramDomain];
          exact Set.mem_univ 0) hCov 0 0]
  have havg : P.avgDemFIM 0 x 0 0 = P.fim 0 () 0 0 := by
    simp [ConditionalDensityFamily.avgDemFIM_apply, x]
  rw [havg]
  field_simp [hJ_pos.ne']

/-- Scale-invariant lower bound on the expected excessive risk of `mixExpFamily t ht` at
$\alpha_{\mathrm{true}} = 0$ and $n = 1$: $\ell(x_{\mathrm{Q}}; x^1) \ge 29 / 48 > 1 / 2$ for every
$t > 0$. -/
theorem mixExpFamily_eer_ge (t : ℝ) (ht : 0 < t) :
    (29 / 48 : ℝ) ≤
      (mixExpFamily t ht).toConditionalDensityFamily.eer 0 (mixMLE t ht) ()
        (fun _ : Fin 1 ↦ ()) := by
  set E := mixExpFamily t ht
  set P := E.toConditionalDensityFamily
  set x : Fin 1 → Unit := fun _ ↦ ()
  have hprob : IsProbabilityMeasure (E.condMeasure 0 ()) :=
    E.isProbabilityMeasure_condMeasure (Set.mem_univ 0) ()
  have hkl : ∀ y : Fin 1 → ℝ, P.condKLDiv 0 (mixMLE t ht y) () = mixLogPart (mixMLEUnit (y 0)) :=
    fun y ↦ by
      rw [E.condKLDiv_toConditionalDensityFamily (Set.mem_univ 0) (Set.mem_univ _) (),
        mixExpFamily_logPartition_eq, mixExpFamily_logPartition_eq]
      simp only [mixMLE_apply, Pi.zero_apply, mul_zero, mixLogPart_def, Real.cosh_zero,
        Real.log_one, add_zero, sub_zero, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, grad_apply]
      rw [partialDeriv_mixLogPart_scaled]
      have htu : t * (t⁻¹ * mixMLEUnit (y 0)) = mixMLEUnit (y 0) := by field_simp [ht.ne']
      rw [htu, Pi.zero_apply, mul_zero]
      have h0 : mixLogPart' 0 = 0 := by dsimp [mixLogPart']; simp
      rw [h0, mul_zero, zero_mul, sub_zero]
      ring
  have hdiff_lp : Differentiable ℝ mixLogPart := fun u ↦ (hasDerivAt_mixLogPart u).differentiableAt
  have hmeas_g : Measurable (fun z : ℝ ↦ mixLogPart (mixMLEUnit z)) :=
    hdiff_lp.continuous.measurable.comp strictMono_mixMLEUnit.monotone.measurable
  have hnonneg_lp : ∀ u : ℝ, 0 ≤ mixLogPart u := fun u ↦ by
    rw [mixLogPart_def]
    exact add_nonneg (by positivity) (Real.log_nonneg (Real.one_le_cosh (30 * u)))
  have hle_lp : ∀ u : ℝ, mixLogPart u ≤ (1 / 2 : ℝ) * u ^ 2 + 30 * |u| := fun u ↦ by
    rw [mixLogPart_def]
    have hcosh : Real.cosh (30 * u) ≤ Real.exp (30 * |u|) := by
      rw [Real.cosh_eq]
      have h1 : Real.exp (30 * u) ≤ Real.exp (30 * |u|) :=
        Real.exp_le_exp.mpr (by nlinarith [le_abs_self u])
      have h2 : Real.exp (-(30 * u)) ≤ Real.exp (30 * |u|) :=
        Real.exp_le_exp.mpr (by nlinarith [neg_le_abs u])
      linarith
    linarith [Real.log_le_log (Real.cosh_pos (30 * u)) hcosh, Real.log_exp (30 * |u|)]
  have hint_g : Integrable (fun z : ℝ ↦ mixLogPart (mixMLEUnit z)) (E.condMeasure 0 ()) := by
    have hcoord2 : Integrable (fun z : ℝ ↦ |E.embedding () z 0| ^ 2) (E.condMeasure 0 ()) :=
      E.integrable_pow_coord_condMeasure (Set.mem_univ 0) () 0 2
    have hsq : Integrable (fun z : ℝ ↦ z ^ 2) (E.condMeasure 0 ()) := by
      have hrew : (fun z : ℝ ↦ z ^ 2) = fun z ↦ (t ^ 2)⁻¹ * |E.embedding () z 0| ^ 2 := by
        ext z
        rw [mixExpFamily_embedding, abs_mul, abs_of_pos ht, mul_pow, sq_abs]
        field_simp [ht.ne']
      rw [hrew]; exact hcoord2.const_mul _
    refine Integrable.mono' ((hsq.const_mul 2).add (integrable_const (2700 : ℝ)))
      hmeas_g.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hnonneg_lp (mixMLEUnit z))]
    set u := mixMLEUnit z
    have hu_eq : u + 30 * Real.tanh (30 * u) = z := mixLogPart'_mixMLEUnit z
    have habs_u : |u| ≤ |z| + 30 := by
      have h1 : u = z - 30 * Real.tanh (30 * u) := by linarith
      calc |u| = |z - 30 * Real.tanh (30 * u)| := congrArg abs h1
        _ ≤ |z| + |30 * Real.tanh (30 * u)| := abs_sub _ _
        _ ≤ |z| + 30 := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 30)]
            nlinarith [abs_tanh_le_one (30 * u)]
    have hsq_u : u ^ 2 ≤ 2 * z ^ 2 + 1800 := by
      have : |u| ^ 2 ≤ (|z| + 30) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs_u 2
      rw [sq_abs] at this
      nlinarith [sq_abs z, sq_nonneg (|z| - 30)]
    have hlp := hle_lp u
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (|u| - 30), sq_abs u]
  have heer_eq : P.eer 0 (mixMLE t ht) () x =
      ∫ z : ℝ, mixLogPart (mixMLEUnit z) ∂(E.condMeasure 0 ()) := by
    rw [ConditionalDensityFamily.eer_def, ConditionalDensityFamily.jointCondMeasure_def]
    have hcongr : (fun y : Fin 1 → ℝ ↦ P.condKLDiv 0 (mixMLE t ht y) ()) =
        fun y ↦ mixLogPart (mixMLEUnit (y 0)) := funext hkl
    rw [hcongr]
    dsimp only [P]
    simp_rw [ConditionalExponentialFamily.toConditionalDensityFamily_condMeasure]
    have hpi : ∀ i : Fin 1, IsProbabilityMeasure (E.condMeasure 0 (x i)) := fun _ ↦ hprob
    exact MeasureTheory.integral_comp_eval (μ := fun i : Fin 1 ↦ E.condMeasure 0 (x i))
      (i := 0) hmeas_g.aestronglyMeasurable
  rw [heer_eq]
  have hset_le : ∫ z in Set.Icc (31 : ℝ) 32, mixLogPart (mixMLEUnit z) ∂(E.condMeasure 0 ()) ≤
      ∫ z : ℝ, mixLogPart (mixMLEUnit z) ∂(E.condMeasure 0 ()) :=
    setIntegral_le_integral hint_g (ae_of_all _ fun z ↦ hnonneg_lp (mixMLEUnit z))
  refine le_trans ?_ hset_le
  have hmeas_ofReal : Measurable (fun y : ℝ ↦ ENNReal.ofReal (mixBaseDensity y)) :=
    ENNReal.measurable_ofReal.comp measurable_mixBaseDensity
  rw [mixExpFamily_condMeasure_zero, MeasureTheory.restrict_withDensity measurableSet_Icc,
    integral_withDensity_eq_integral_toReal_smul hmeas_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hpt : ∀ z ∈ Set.Icc (31 : ℝ) 32,
      (29 / 48 : ℝ) ≤
        (ENNReal.ofReal (mixBaseDensity z)).toReal • mixLogPart (mixMLEUnit z) := by
    intro z hz
    rw [ENNReal.toReal_ofReal (mixBaseDensity_pos z).le, smul_eq_mul]
    have h1_lt : (1 : ℝ) < mixMLEUnit z := by
      have hlt : mixLogPart' 1 < mixLogPart' (mixMLEUnit z) := by
        rw [mixLogPart'_mixMLEUnit]
        dsimp [mixLogPart']
        have := tanh_lt_one (30 * 1)
        linarith [hz.1]
      exact strictMono_mixLogPart'.lt_iff_lt.mp hlt
    have hmono_lp : MonotoneOn mixLogPart (Set.Ici (0 : ℝ)) := by
      have hdiff : Differentiable ℝ mixLogPart := fun u ↦ (hasDerivAt_mixLogPart u).differentiableAt
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
        hdiff.differentiableOn fun u hu ↦ ?_
      rw [(hasDerivAt_mixLogPart u).deriv]
      dsimp [mixLogPart']
      have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
      have htanh : 0 ≤ Real.tanh (30 * u) := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith)) (Real.cosh_pos _).le
      linarith
    have hlp_ge : (29 : ℝ) ≤ mixLogPart (mixMLEUnit z) := by
      have hge1 : mixLogPart 1 ≤ mixLogPart (mixMLEUnit z) :=
        hmono_lp (by simp) (by simp; linarith) h1_lt.le
      have hcosh : Real.exp 30 / 2 < Real.cosh 30 := by
        rw [Real.cosh_eq]; linarith [Real.exp_pos (-30 : ℝ)]
      have hlog_ge : 30 - Real.log 2 < Real.log (Real.cosh 30) := by
        have h := Real.log_lt_log (by positivity) hcosh
        rwa [Real.log_div (Real.exp_pos 30).ne' (by norm_num), Real.log_exp] at h
      have hlog2 : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      have hlp1 : (29 : ℝ) ≤ mixLogPart 1 := by
        rw [mixLogPart_def]; norm_num at hlog_ge ⊢; linarith
      linarith
    have hdens_ge : (1 / 48 : ℝ) ≤ mixBaseDensity z := by
      rw [mixBaseDensity_def]
      have hneg_pos := mul_pos (by norm_num : (0 : ℝ) < 1 / 2)
        (gaussianPDFReal_pos (-30) 1 z one_ne_zero)
      have hsqrt : √(2 * π) < 3 := by
        rw [Real.sqrt_lt' (by norm_num)]
        linarith [Real.pi_le_four]
      have hinv_sqrt : (1 / 3 : ℝ) < (√(2 * π))⁻¹ := by
        rw [one_div, inv_lt_inv₀ (by norm_num) (Real.sqrt_pos.mpr (by positivity))]
        exact hsqrt
      have hexp_ge : (1 / 8 : ℝ) < Real.exp (-(z - 30) ^ 2 / 2) := by
        have hsq : (z - 30) ^ 2 ≤ 4 := by nlinarith [hz.1, hz.2]
        have h1 : Real.exp (-2 : ℝ) ≤ Real.exp (-(z - 30) ^ 2 / 2) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp 1 ^ 2 < 8 := by
          have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
          nlinarith [Real.exp_pos 1]
        have h3 : (1 / 8 : ℝ) < Real.exp (-2 : ℝ) := by
          have hrew : Real.exp (-2 : ℝ) = (Real.exp 1 ^ 2)⁻¹ := by
            rw [show (-2 : ℝ) = -((2 : ℕ) * (1 : ℝ)) by norm_num, Real.exp_neg, Real.exp_nat_mul]
          rw [hrew, one_div, inv_lt_inv₀ (by norm_num) (pow_pos (Real.exp_pos 1) 2)]
          exact h2
        linarith
      have hpdf : (1 / 24 : ℝ) ≤ gaussianPDFReal 30 1 z := by
        simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]
        nlinarith [Real.exp_pos (-(z - 30) ^ 2 / 2)]
      linarith
    nlinarith
  have hint_rhs : IntegrableOn
      (fun z : ℝ ↦ (ENNReal.ofReal (mixBaseDensity z)).toReal • mixLogPart (mixMLEUnit z))
      (Set.Icc (31 : ℝ) 32) volume := by
    have hfull : Integrable
        (fun z : ℝ ↦ (ENNReal.ofReal (mixBaseDensity z)).toReal • mixLogPart (mixMLEUnit z))
        volume := by
      rw [mixExpFamily_condMeasure_zero,
        integrable_withDensity_iff hmeas_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint_g
      exact hint_g.congr (ae_of_all _ fun z ↦ by simp [smul_eq_mul, mul_comm])
    exact hfull.integrableOn
  have hconst : ∫ _ in Set.Icc (31 : ℝ) 32, (29 / 48 : ℝ) = 29 / 48 := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc]
    norm_num
  rw [← hconst]
  exact setIntegral_mono_on
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    hint_rhs measurableSet_Icc hpt

/-- **Counterexample to the verbatim Theorem 2 inequality (`ICL-ISIT-2026-V2.tex`, Section IV,
Eq. `\label{eq:non_asymp_ub}`)**: there exist a genuine one-dimensional conditional exponential
family $E$ with strictly $x$-independent base density, true parameter $\alpha_{\mathrm{true}} \in
\mathcal{A}$, global MLE $\alpha^*$, query $x_{\mathrm{Q}}$, demonstration $x$, and regularity
constants $c_1, c_2, c_3, c_4 > 0$ satisfying convexity of $\mathcal{A}$, `IsMLE`, all five
standing regularity assumptions (with $c_3 > 0$), and Bartlett's second identity, for which the
paper's verbatim upper bound using `nonAsympCoeffA1`, `nonAsympCoeffA2`, `nonAsympCoeffA3` fails
strictly. -/
theorem theorem2_verbatim_counterexample :
    ∃ (E : ConditionalExponentialFamily 1 Unit ℝ)
      (αTrue : Fin 1 → ℝ) (αMLE : (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (xQ : Unit) (x : Fin 1 → Unit) (c₁ c₂ c₃ c₄ : ℝ),
      (∀ x₁ x₂ y, E.baseDensity x₁ y = E.baseDensity x₂ y) ∧
      Convex ℝ E.paramDomain ∧
      αTrue ∈ E.paramDomain ∧
      (∀ y : Fin 1 → ℝ, E.toConditionalDensityFamily.IsMLE x y (αMLE y)) ∧
      E.toConditionalDensityFamily.HasZeroMeanScore ∧
      E.toConditionalDensityFamily.HasScoreCovarianceFIM αTrue x ∧
      E.toConditionalDensityFamily.HasBoundedFIM xQ x c₁ ∧
      E.toConditionalDensityFamily.HasHessianSingularValueLowerBound x c₂ ∧
      E.toConditionalDensityFamily.HasBoundedThirdPartialDeriv xQ x c₃ ∧
      0 < c₃ ∧
      E.toConditionalDensityFamily.HasBoundedScoreFourthMoment αTrue x c₄ ∧
      0 < c₄ ∧
      E.toConditionalDensityFamily.eerCoeff αTrue xQ x / (1 : ℝ) +
        (nonAsympCoeffA1 1 1 c₁ c₂ c₃ c₄ + nonAsympCoeffA2 1 1 c₁ c₃ c₄) /
          (1 : ℝ) ^ (1.5 : ℝ) +
        nonAsympCoeffA3 1 1 c₁ c₂ c₃ c₄ / (1 : ℝ) ^ 2 <
        E.toConditionalDensityFamily.eer αTrue αMLE xQ x := by
  let A1 : ℝ := nonAsympCoeffA1 1 1 901 1 54000 815403
  let A2 : ℝ := nonAsympCoeffA2 1 1 901 54000 815403
  let A3 : ℝ := nonAsympCoeffA3 1 1 901 1 54000 815403
  have hA1 : 0 ≤ A1 := nonAsympCoeffA1_nonneg 1 1 (by norm_num) (by norm_num) (by norm_num)
  have hA2 : 0 ≤ A2 := nonAsympCoeffA2_nonneg 1 1 901 (by norm_num) (by norm_num)
  have hA3 : 0 ≤ A3 := nonAsympCoeffA3_nonneg 1 1 (by norm_num) (by norm_num)
  let B : ℝ := A1 + A2 + A3 + 1
  have hB : 1 ≤ B := by dsimp [B]; linarith
  let t : ℝ := 1 / (10 * B)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht_le : t ≤ 1 := by
    dsimp [t]; rw [div_le_one (by positivity)]; linarith
  have hjoint := mixExpFamily_joint_assumptions t ht
  refine ⟨mixExpFamily t ht, 0, mixMLE t ht, (), fun _ ↦ (),
    901 * t ^ 2, t ^ 2, 54000 * t ^ 3, 815403 * t ^ 4,
    fun _ _ _ ↦ rfl, hjoint.1, hjoint.2.1, hjoint.2.2.1, hjoint.2.2.2.1,
    hjoint.2.2.2.2.1, hjoint.2.2.2.2.2.1, hjoint.2.2.2.2.2.2.1,
    hjoint.2.2.2.2.2.2.2.1, hjoint.2.2.2.2.2.2.2.2.1, hjoint.2.2.2.2.2.2.2.2.2,
    by positivity, ?_⟩
  have hsc1 : nonAsympCoeffA1 1 1 (901 * t ^ 2) (t ^ 2) (54000 * t ^ 3) (815403 * t ^ 4) =
      t ^ 4 * A1 := by
    have h := nonAsympCoeffA1_rescale 1 1 (s := t⁻¹) (c₁ := 901) (c₂ := 1) (c₃ := 54000)
      (c₄ := 815403) (inv_pos.mpr ht) (by norm_num) (by norm_num)
    rw [inv_inv] at h
    convert h using 2 <;> ring
  have hsc2 : nonAsympCoeffA2 1 1 (901 * t ^ 2) (54000 * t ^ 3) (815403 * t ^ 4) =
      t ^ 6 * A2 := by
    have h := nonAsympCoeffA2_rescale 1 1 (s := t⁻¹) (c₁ := 901) (c₃ := 54000)
      (c₄ := 815403) (inv_pos.mpr ht) (by norm_num)
    rw [inv_inv] at h
    convert h using 2 <;> ring
  have hsc3 : nonAsympCoeffA3 1 1 (901 * t ^ 2) (t ^ 2) (54000 * t ^ 3) (815403 * t ^ 4) =
      t ^ 8 * A3 := by
    have h := nonAsympCoeffA3_rescale 1 1 (s := t⁻¹) (c₁ := 901) (c₂ := 1) (c₃ := 54000)
      (c₄ := 815403) (inv_pos.mpr ht)
    rw [inv_inv] at h
    convert h using 2 <;> ring
  have ht4 : t ^ 4 ≤ t := by
    calc t ^ 4 = t * t ^ 3 := by ring
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht.le ht_le) ht.le
      _ = t := mul_one t
  have ht6 : t ^ 6 ≤ t := by
    calc t ^ 6 = t * t ^ 5 := by ring
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht.le ht_le) ht.le
      _ = t := mul_one t
  have ht8 : t ^ 8 ≤ t := by
    calc t ^ 8 = t * t ^ 7 := by ring
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht.le ht_le) ht.le
      _ = t := mul_one t
  have hrem_lt : t ^ 4 * A1 + t ^ 6 * A2 + t ^ 8 * A3 < 5 / 48 := by
    have h1 : t ^ 4 * A1 + t ^ 6 * A2 + t ^ 8 * A3 ≤ t * (A1 + A2 + A3) := by
      nlinarith
    have h2 : t * (A1 + A2 + A3) < t * B := by
      apply mul_lt_mul_of_pos_left _ ht; dsimp [B]; linarith
    have h3 : t * B = 1 / 10 := by
      dsimp [t]; field_simp [(by linarith : (0 : ℝ) < B).ne']
    linarith
  rw [mixExpFamily_eerCoeff_eq t ht, hsc1, hsc2, hsc3, Real.one_rpow]
  have heer := mixExpFamily_eer_ge t ht
  norm_num at hrem_lt ⊢
  linarith

/-- **Non-Gaussian non-vacuity witness for Theorem 2 (`c₂ ≥ 1`, `c₃ > 0`)**: at $t = 1$,
`mixExpFamily 1 one_pos` simultaneously satisfies convexity of $\mathcal{A}$, global MLE
optimality (`IsMLE`), all five standing regularity assumptions with $c_1 = 901$, $c_2 = 1 \ge 1$,
strictly positive third-derivative bound $c_3 = 54000 > 0$, and $c_4 = 815403 > 0$, together with
Bartlett's second identity. -/
theorem theorem2_nonvacuity_witness_c3_pos :
    let E := mixExpFamily 1 one_pos
    let P := E.toConditionalDensityFamily
    let xQ : Unit := ()
    let x : Fin 1 → Unit := fun _ ↦ ()
    (∀ x₁ x₂ y, E.baseDensity x₁ y = E.baseDensity x₂ y) ∧
      Convex ℝ E.paramDomain ∧
      (0 : Fin 1 → ℝ) ∈ E.paramDomain ∧
      (∀ y : Fin 1 → ℝ, P.IsMLE x y (mixMLE 1 one_pos y)) ∧
      P.HasZeroMeanScore ∧
      P.HasScoreCovarianceFIM 0 x ∧
      P.HasBoundedFIM xQ x 901 ∧
      P.HasHessianSingularValueLowerBound x 1 ∧
      (1 : ℝ) ≤ 1 ∧
      P.HasBoundedThirdPartialDeriv xQ x 54000 ∧
      (0 : ℝ) < 54000 ∧
      P.HasBoundedScoreFourthMoment 0 x 815403 ∧
      (0 : ℝ) < 815403 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := mixExpFamily_joint_assumptions 1 one_pos
  norm_num at h6 h7 h8 h9 h10
  exact ⟨fun _ _ _ ↦ rfl, h1, h2, h3, h4, h5, h6, h7, le_rfl, h8, by norm_num, h10, by norm_num⟩

end Papers.arxiv_2606_28926

end
