module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "RDT based upper bounds on
the largest average submatrix values", arXiv:2609.18312 (v1), https://arxiv.org/abs/2609.18312.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Probability.GaussianTail.MillsRatio

import PaperLib.Probability.GaussianTail.LogConcavity
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Plain RDT Dual Integral Calculus, Closed-Form Optimization, and Small-$\beta$ Asymptotics

Real-analytic and Gaussian-expectation calculus for the plain Random Duality Theory (RDT) upper
bound on the largest average submatrix problem in arXiv:2609.18312v1 (Section 3.3).

## Main declarations

- `plainDualIntegral`, `plainDualIntegral_def`,
  `plainDualIntegral_eq_mul_gaussianQ_sub_gaussianPDFReal`,
  `plainDualIntegral_neg`, `integral_min_add_zero_gaussianReal`,
  `integral_neg_min_add_zero_gaussianReal`,
  `hasDerivAt_plainDualIntegral`, `deriv_plainDualIntegral`,
  `deriv_sq_plainDualIntegral`.
- `plainDualOmega`, `plainDualOmega_def`,
  `plainOptNu₁`, `plainOptNu₂`,
  `plainRdtBound`, `plainRdtBound_def`,
  `plainRdtBound_pos`, `plainDualIntegral_plainOptNu₁`,
  `plainDualIntegral_plainOptNu₂`, `plainDualOmega_plainOptNu`,
  `plainDualOmega_plainOptNu_le`,
  `plainDualOmega_plainOptNu_lt_of_ne`,
  `plainDualOmega_eq_plainOptNu_iff`,
  `bddBelow_range_plainDualOmega`, `sInf_range_plainDualOmega`,
  `mul_sInf_range_plainDualOmega`.
- `plainRdtSquareBound`, `plainRdtSquareBound_def`,
  `plainRdtBound_one_self`, `plainRdtSquareBound_half`,
  `plainRdtSquareBound_lt_two_mul_sqrt`,
  `tendsto_plainRdtSquareBound_div_atZero`.

## Source correspondence

`submatub.tex` (`arXiv:2609.18312v1`, Section 3.3):
- `\label{eq:hrd8}`–`\label{eq:hrd9}`: `plainDualIntegral`, `plainDualIntegral_def`,
  `plainDualIntegral_eq_mul_gaussianQ_sub_gaussianPDFReal`, `plainDualIntegral_neg`,
  `integrable_min_add_zero_gaussianReal`, `integral_min_add_zero_gaussianReal`,
  `integral_neg_min_add_zero_gaussianReal`.
- `\label{eq:hrd12}`–`\label{eq:hrd12a0}`: `hasDerivAt_plainDualIntegral_gaussianQ`,
  `hasDerivAt_plainDualIntegral`, `deriv_plainDualIntegral`, `deriv_plainDualIntegral_eq_gaussianQ`,
  `deriv_plainDualIntegral_pos`, `strictMono_plainDualIntegral`,
  `hasDerivAt_deriv_plainDualIntegral`, `deriv_sq_plainDualIntegral`,
  `deriv_sq_plainDualIntegral_eq_neg_gaussianPDFReal`, `deriv_sq_plainDualIntegral_neg`.
- `\label{eq:hrd10}`–`\label{eq:hrd11}`, `\label{eq:hrd13}`–`\label{eq:hrd16}`: `plainDualOmega`,
  `plainDualOmega_def`, `plainDualOmega_eq_integral_neg_min`, `hasDerivAt_plainDualOmega_left`,
  `deriv_plainDualOmega_left`, `hasDerivAt_deriv_plainDualOmega_left`,
  `deriv_sq_plainDualOmega_left`, `deriv_sq_plainDualOmega_left_pos`,
  `hasDerivAt_plainDualOmega_right`, `deriv_plainDualOmega_right`, `plainOptNu₁`, `plainOptNu₁_def`,
  `plainOptNu₂`, `plainOptNu₂_def`, `deriv_plainDualOmega_left_eq_zero_iff`,
  `deriv_plainDualOmega_right_eq_zero_iff`.
- `\label{thm:thm2}`,
  `\label{eq:pr2eqe}`: `plainRdtBound`, `plainRdtBound_def`, `plainRdtBound_pos`,
  `plainDualIntegral_plainOptNu₁`, `plainDualIntegral_plainOptNu₂`, `plainDualOmega_plainOptNu`,
  `plainDualOmega_plainOptNu_le`, `plainRdtBound_le_mul_plainDualOmega`,
  `plainDualOmega_plainOptNu_lt_of_ne`, `plainDualOmega_eq_plainOptNu_iff`,
  `bddBelow_range_plainDualOmega`, `sInf_range_plainDualOmega`, `mul_sInf_range_plainDualOmega`.
- `\label{cor:cor1}`, `\label{eq:rseq1}`–`\label{eq:rseq3}`:
  `plainRdtSquareBound`, `plainRdtSquareBound_def`, `plainRdtSquareBound_pos`,
  `plainRdtBound_one_self`, `plainRdtSquareBound_half`, `erfc_erfInv_one_sub_two_mul`,
  `gaussianQ_plainOptNu₂`, `plainRdtSquareBound_lt_two_mul_sqrt`,
  `tendsto_erfInv_one_sub_two_mul_atZero`, `tendsto_erfInv_one_sub_two_mul_div_sqrt_log_atZero`,
  `tendsto_plainRdtSquareBound_div_atZero`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal

namespace Papers.arxiv_2609_18312

open ProbabilityTheory

/-! ### 1. Plain dual integral $I(\nu)$ -/

/-- Plain RDT dual integral
$I(\nu) = \frac{1}{2}\,\nu\,\mathrm{erfc}(\nu / \sqrt{2}) - (2\pi)^{-1/2} e^{-\nu^2 / 2}$. -/
def plainDualIntegral (ν : ℝ) : ℝ :=
  (1 / 2) * ν * TauCeti.Real.erfc (ν / √2) - Real.exp (-ν ^ 2 / 2) / √(2 * Real.pi)
/-- Defining formula for `plainDualIntegral`. -/
theorem plainDualIntegral_def (ν : ℝ) :
    plainDualIntegral ν =
      (1 / 2) * ν * TauCeti.Real.erfc (ν / √2) - Real.exp (-ν ^ 2 / 2) / √(2 * Real.pi) := by rfl
private lemma gaussianPDFReal_zero_one_eq_div (ν : ℝ) :
    gaussianPDFReal 0 1 ν = Real.exp (-ν ^ 2 / 2) / √(2 * Real.pi) := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, show -(ν ^ 2 / 2) = -ν ^ 2 / 2 by ring,
    inv_mul_eq_div]
/-- Bridge $I(\nu) = \nu\,Q(\nu) - \phi(\nu)$ relating `plainDualIntegral`, `gaussianQ`, and
`gaussianPDFReal 0 1`. -/
theorem plainDualIntegral_eq_mul_gaussianQ_sub_gaussianPDFReal (ν : ℝ) :
    plainDualIntegral ν = ν * gaussianQ ν - gaussianPDFReal 0 1 ν := by
  rw [plainDualIntegral_def, gaussianQ_eq_erfc_div_two, gaussianPDFReal_zero_one_eq_div]; ring
@[simp, grind =] theorem plainDualIntegral_zero : plainDualIntegral 0 = -(√(2 * Real.pi))⁻¹ := by
  rw [plainDualIntegral_eq_mul_gaussianQ_sub_gaussianPDFReal, zero_mul, zero_sub,
    gaussianPDFReal_zero_one_zero]
/-- Strict negativity $I(\nu) < 0$ of `plainDualIntegral` on $\mathbb{R}$. -/
theorem plainDualIntegral_neg (ν : ℝ) : plainDualIntegral ν < 0 := by
  rw [plainDualIntegral_eq_mul_gaussianQ_sub_gaussianPDFReal]
  exact sub_neg.mpr (mul_gaussianQ_lt_gaussianPDFReal ν)

private lemma tendsto_gaussianPDFReal_atBot : Tendsto (gaussianPDFReal 0 1) atBot (𝓝 0) := by
  have hsq : Tendsto (fun x : ℝ ↦ x ^ 2 / 2) atBot atTop :=
    (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop).atTop_div_const
      two_pos).congr fun x ↦ by simp only [Function.comp_apply, neg_sq]
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) atBot (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)).congr fun x ↦ by
      simp only [Function.comp_apply]; ring_nf
  simpa only [zero_div, funext gaussianPDFReal_zero_one_eq_div] using hexp.div_const √(2 * Real.pi)
private lemma integral_Iic_mul_gaussianPDFReal (b : ℝ) :
    ∫ z in Set.Iic b, z * gaussianPDFReal 0 1 z = -gaussianPDFReal 0 1 b := by
  have hint : Integrable (fun z : ℝ ↦ z * gaussianPDFReal 0 1 z) :=
    ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero).mp ((memLp_id_gaussianReal 1).integrable le_rfl)).congr
      (ae_of_all _ fun _ ↦ mul_comm _ _)
  have hd : ∀ z ∈ Set.Iic b,
      HasDerivAt (fun t : ℝ ↦ -gaussianPDFReal 0 1 t) (z * gaussianPDFReal 0 1 z) z :=
    fun z _ ↦ (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 z).neg.congr_deriv (by simp)
  have h := integral_Iic_of_hasDerivAt_of_tendsto' hd hint.integrableOn
    (by simpa using tendsto_gaussianPDFReal_atBot.neg)
  rwa [sub_zero] at h

/-- Integrability of $z \mapsto \min(z + \nu, 0)$ under `ProbabilityTheory.gaussianReal 0 1`. -/
theorem integrable_min_add_zero_gaussianReal (ν : ℝ) :
    Integrable (fun z : ℝ ↦ min (z + ν) 0) (gaussianReal 0 1) := by
  refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).add (integrable_const |ν|)).mono'
    ((continuous_id.add continuous_const).min continuous_const).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rcases min_cases (z + ν) 0 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · exact abs_add_le z ν
  · rw [abs_zero]; positivity

/-- Exact Gaussian expectation identity $\int \min(z + \nu, 0)\,d\mathcal{N}(0, 1)(z) = I(\nu)$. -/
theorem integral_min_add_zero_gaussianReal (ν : ℝ) :
    ∫ z, min (z + ν) 0 ∂(gaussianReal 0 1) = plainDualIntegral ν := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]; simp only [smul_eq_mul]
  have hrew : (fun z : ℝ ↦ gaussianPDFReal 0 1 z * min (z + ν) 0) =
      (Set.Iic (-ν)).indicator (fun z ↦ z * gaussianPDFReal 0 1 z + ν * gaussianPDFReal 0 1 z) := by
    ext z; by_cases hz : z ≤ -ν
    · rw [Set.indicator_of_mem hz, min_eq_left (by linarith)]; ring
    · rw [Set.indicator_of_notMem hz, min_eq_right (by linarith), mul_zero]
  have hint_z : IntegrableOn (fun z : ℝ ↦ z * gaussianPDFReal 0 1 z) (Set.Iic (-ν)) :=
    (((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero).mp ((memLp_id_gaussianReal 1).integrable le_rfl)).congr
      (ae_of_all _ fun _ ↦ mul_comm _ _)).integrableOn
  have hint_c : IntegrableOn (fun z : ℝ ↦ ν * gaussianPDFReal 0 1 z) (Set.Iic (-ν)) :=
    ((integrable_gaussianPDFReal 0 1).const_mul ν).integrableOn
  have hiic_pdf : ∫ z in Set.Iic (-ν), gaussianPDFReal 0 1 z = gaussianQ ν := by
    rw [TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero (-ν),
      gaussianQ_eq_erfc_div_two]
    simp only [sub_zero, NNReal.coe_one, mul_one, neg_div, TauCeti.Real.erf_neg,
      TauCeti.Real.erfc_def]; ring
  rw [hrew, integral_indicator measurableSet_Iic, integral_add hint_z hint_c,
    integral_Iic_mul_gaussianPDFReal (-ν), TauCeti.Probability.gaussianPDFReal_zero_neg,
    integral_const_mul, hiic_pdf, plainDualIntegral_eq_mul_gaussianQ_sub_gaussianPDFReal]; ring

/-- Negated Gaussian expectation identity
$\int -\min(z + \nu, 0)\,d\mathcal{N}(0, 1)(z) = -I(\nu)$. -/
theorem integral_neg_min_add_zero_gaussianReal (ν : ℝ) :
    ∫ z, -min (z + ν) 0 ∂(gaussianReal 0 1) = -plainDualIntegral ν := by
  rw [integral_neg, integral_min_add_zero_gaussianReal]

/-- `plainDualIntegral` has derivative `gaussianQ ν` at every $\nu \in \mathbb{R}$. -/
theorem hasDerivAt_plainDualIntegral_gaussianQ (ν : ℝ) :
    HasDerivAt plainDualIntegral (gaussianQ ν) ν := by
  rw [funext plainDualIntegral_eq_mul_gaussianQ_sub_gaussianPDFReal]
  refine (((hasDerivAt_id ν).mul (hasDerivAt_gaussianQ ν)).sub
    (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 ν)).congr_deriv ?_
  simp only [id_eq, one_mul, sub_zero, NNReal.coe_one, div_one]; ring
/-- `plainDualIntegral` has derivative $\frac{1}{2}\,\mathrm{erfc}(\nu / \sqrt{2})$ on
$\mathbb{R}$. -/
theorem hasDerivAt_plainDualIntegral (ν : ℝ) :
    HasDerivAt plainDualIntegral (TauCeti.Real.erfc (ν / √2) / 2) ν := by
  rw [← gaussianQ_eq_erfc_div_two]; exact hasDerivAt_plainDualIntegral_gaussianQ ν
/-- First derivative of `plainDualIntegral` in `erfc` form. -/
@[simp] theorem deriv_plainDualIntegral (ν : ℝ) :
    deriv plainDualIntegral ν = TauCeti.Real.erfc (ν / √2) / 2 :=
  (hasDerivAt_plainDualIntegral ν).deriv
/-- First derivative of `plainDualIntegral` in Gaussian-tail form. -/
theorem deriv_plainDualIntegral_eq_gaussianQ (ν : ℝ) : deriv plainDualIntegral ν = gaussianQ ν :=
  (hasDerivAt_plainDualIntegral_gaussianQ ν).deriv
/-- Strict positivity $I'(\nu) > 0$ of the derivative of `plainDualIntegral`. -/
theorem deriv_plainDualIntegral_pos (ν : ℝ) : 0 < deriv plainDualIntegral ν := by
  rw [deriv_plainDualIntegral_eq_gaussianQ]; exact gaussianQ_pos ν
/-- `plainDualIntegral` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_plainDualIntegral : StrictMono plainDualIntegral :=
  strictMono_of_hasDerivAt_pos hasDerivAt_plainDualIntegral_gaussianQ gaussianQ_pos
/-- Derivative of `deriv plainDualIntegral` at $\nu \in \mathbb{R}$:
$I''(\nu) = -(2\pi)^{-1/2} e^{-\nu^2 / 2}$. -/
theorem hasDerivAt_deriv_plainDualIntegral (ν : ℝ) :
    HasDerivAt (deriv plainDualIntegral) (-(Real.exp (-ν ^ 2 / 2) / √(2 * Real.pi))) ν := by
  rw [funext deriv_plainDualIntegral_eq_gaussianQ, ← gaussianPDFReal_zero_one_eq_div]
  exact hasDerivAt_gaussianQ ν
/-- Iterated second derivative $I''(\nu) = -(2\pi)^{-1/2} e^{-\nu^2 / 2}$. -/
@[simp] theorem deriv_sq_plainDualIntegral (ν : ℝ) :
    deriv^[2] plainDualIntegral ν = -(Real.exp (-ν ^ 2 / 2) / √(2 * Real.pi)) := by
  rw [Function.iterate_succ_apply', Function.iterate_one]
  exact (hasDerivAt_deriv_plainDualIntegral ν).deriv
/-- Iterated second derivative $I''(\nu) = -\phi(\nu)$ in Gaussian-density form. -/
theorem deriv_sq_plainDualIntegral_eq_neg_gaussianPDFReal (ν : ℝ) :
    deriv^[2] plainDualIntegral ν = -gaussianPDFReal 0 1 ν := by
  rw [deriv_sq_plainDualIntegral, gaussianPDFReal_zero_one_eq_div]
/-- Strict negativity $I''(\nu) < 0$ of the second derivative of `plainDualIntegral`. -/
theorem deriv_sq_plainDualIntegral_neg (ν : ℝ) : deriv^[2] plainDualIntegral ν < 0 := by
  rw [deriv_sq_plainDualIntegral_eq_neg_gaussianPDFReal, neg_lt_zero]
  exact gaussianPDFReal_pos 0 1 ν one_ne_zero

/-! ### 2. Plain dual objective $\omega(\nu_1, \nu_2)$ and closed-form optimization -/

/-- Plain RDT dual objective
$\omega(\nu_1, \nu_2) = -(\alpha / \sqrt{\beta_1})\,I(\nu_1) + \nu_1 \sqrt{\beta_1}
  - (1 / \sqrt{\beta_2})\,I(\nu_2) + \nu_2 \sqrt{\beta_2}$. -/
def plainDualOmega (α β₁ β₂ ν₁ ν₂ : ℝ) : ℝ :=
  -(α / √β₁) * plainDualIntegral ν₁ + ν₁ * √β₁ - (1 / √β₂) * plainDualIntegral ν₂ + ν₂ * √β₂
/-- Defining formula for `plainDualOmega`. -/
theorem plainDualOmega_def (α β₁ β₂ ν₁ ν₂ : ℝ) :
    plainDualOmega α β₁ β₂ ν₁ ν₂ =
      -(α / √β₁) * plainDualIntegral ν₁ + ν₁ * √β₁ -
        (1 / √β₂) * plainDualIntegral ν₂ + ν₂ * √β₂ := by rfl
/-- Representation of `plainDualOmega` via Gaussian expectations of $-\min(Z + \nu_i, 0)$. -/
theorem plainDualOmega_eq_integral_neg_min (α β₁ β₂ ν₁ ν₂ : ℝ) :
    plainDualOmega α β₁ β₂ ν₁ ν₂ =
      (α / √β₁) * (∫ z, -min (z + ν₁) 0 ∂(gaussianReal 0 1)) + ν₁ * √β₁ +
        (1 / √β₂) * (∫ z, -min (z + ν₂) 0 ∂(gaussianReal 0 1)) + ν₂ * √β₂ := by
  rw [integral_neg_min_add_zero_gaussianReal, integral_neg_min_add_zero_gaussianReal,
    plainDualOmega_def]; ring
/-- Optimal first threshold $\hat{\nu}_1 = \sqrt{2}\,\mathrm{erfInv}(1 - 2\beta_1 / \alpha)$. -/
def plainOptNu₁ (α β₁ : ℝ) : ℝ := √2 * Real.erfInv (1 - 2 * β₁ / α)
/-- Defining formula for `plainOptNu₁`. -/
theorem plainOptNu₁_def (α β₁ : ℝ) : plainOptNu₁ α β₁ = √2 * Real.erfInv (1 - 2 * β₁ / α) := by rfl
/-- Optimal second threshold $\hat{\nu}_2 = \sqrt{2}\,\mathrm{erfInv}(1 - 2\beta_2)$. -/
def plainOptNu₂ (β₂ : ℝ) : ℝ := √2 * Real.erfInv (1 - 2 * β₂)
/-- Defining formula for `plainOptNu₂`. -/
theorem plainOptNu₂_def (β₂ : ℝ) : plainOptNu₂ β₂ = √2 * Real.erfInv (1 - 2 * β₂) := by rfl
@[simp, grind =] theorem plainOptNu₁_one (β : ℝ) : plainOptNu₁ 1 β = plainOptNu₂ β := by
  rw [plainOptNu₁_def, plainOptNu₂_def, div_one]
/-- At the midpoint $\beta_2 = 2^{-1}$, the optimal plain threshold vanishes. -/
@[simp, grind =] theorem plainOptNu₂_half : plainOptNu₂ 2⁻¹ = 0 := by
  rw [plainOptNu₂_def, show (1 : ℝ) - 2 * 2⁻¹ = 0 by ring, Real.erfInv_zero, mul_zero]
/-- Closed-form plain RDT upper bound
$\frac{1}{\sqrt{\beta_1 \beta_2}} \left(
  \frac{\alpha}{\sqrt{\beta_1}} \frac{e^{-(\mathrm{erfInv}(1 - 2\beta_1 / \alpha))^2}}{\sqrt{2\pi}}
  + \frac{1}{\sqrt{\beta_2}} \frac{e^{-(\mathrm{erfInv}(1 - 2\beta_2))^2}}{\sqrt{2\pi}}
\right)$. -/
def plainRdtBound (α β₁ β₂ : ℝ) : ℝ :=
  (1 / √(β₁ * β₂)) *
    ((α / √β₁) * (Real.exp (-(Real.erfInv (1 - 2 * β₁ / α)) ^ 2) / √(2 * Real.pi)) +
      (1 / √β₂) * (Real.exp (-(Real.erfInv (1 - 2 * β₂)) ^ 2) / √(2 * Real.pi)))
/-- Defining formula for `plainRdtBound`. -/
theorem plainRdtBound_def (α β₁ β₂ : ℝ) :
    plainRdtBound α β₁ β₂ =
      (1 / √(β₁ * β₂)) *
        ((α / √β₁) * (Real.exp (-(Real.erfInv (1 - 2 * β₁ / α)) ^ 2) / √(2 * Real.pi)) +
          (1 / √β₂) * (Real.exp (-(Real.erfInv (1 - 2 * β₂)) ^ 2) / √(2 * Real.pi))) := by rfl
/-- Strict positivity of `plainRdtBound` for $\alpha, \beta_1, \beta_2 > 0$. -/
theorem plainRdtBound_pos {α β₁ β₂ : ℝ} (hα : 0 < α) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    0 < plainRdtBound α β₁ β₂ := by rw [plainRdtBound_def]; positivity

private def plainDualTerm (a b ν : ℝ) : ℝ := -(a / √b) * plainDualIntegral ν + ν * √b
private lemma plainDualOmega_eq_add_plainDualTerm (α β₁ β₂ ν₁ ν₂ : ℝ) :
    plainDualOmega α β₁ β₂ ν₁ ν₂ = plainDualTerm α β₁ ν₁ + plainDualTerm 1 β₂ ν₂ := by
  rw [plainDualOmega_def, plainDualTerm, plainDualTerm]; ring
private lemma hasDerivAt_plainDualTerm (a b ν : ℝ) :
    HasDerivAt (plainDualTerm a b) (-(a / √b) * (TauCeti.Real.erfc (ν / √2) / 2) + √b) ν := by
  unfold plainDualTerm
  exact (((hasDerivAt_plainDualIntegral ν).const_mul (-(a / √b))).add
    ((hasDerivAt_id ν).mul_const √b)).congr_deriv (by ring)
private lemma mul_div_cancel_sqrt {a b : ℝ} (ha : a ≠ 0) (hb : 0 < b) :
    (a / √b) * (b / a) = √b := by
  have hsb : √b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  field_simp [ha, hsb]; exact (Real.sq_sqrt hb.le).symm
private lemma one_sub_two_mul_div_mem_Ioo {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    1 - 2 * b / a ∈ Set.Ioo (-1 : ℝ) 1 := by
  have ha : 0 < a := hb.trans hba
  have hpos : 0 < 2 * b / a := by positivity
  have hlt : 2 * b / a < 2 := (div_lt_iff₀ ha).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩
private lemma gaussianQ_plainOptNu₁_aux {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    gaussianQ (plainOptNu₁ a b) = b / a := by
  rw [gaussianQ_eq_erfc_div_two, plainOptNu₁_def,
    mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr two_pos),
    TauCeti.Real.erfc_def, Real.erf_erfInv (one_sub_two_mul_div_mem_Ioo hb hba)]; ring
private lemma plainDualIntegral_plainOptNu₁_aux {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    plainDualIntegral (plainOptNu₁ a b) =
      (b / a) * plainOptNu₁ a b - Real.exp (-(plainOptNu₁ a b) ^ 2 / 2) / √(2 * Real.pi) := by
  rw [plainDualIntegral_eq_mul_gaussianQ_sub_gaussianPDFReal, gaussianQ_plainOptNu₁_aux hb hba,
    gaussianPDFReal_zero_one_eq_div]; ring
private lemma exp_neg_plainOptNu₁_sq_div_two (a b : ℝ) :
    Real.exp (-(plainOptNu₁ a b) ^ 2 / 2) = Real.exp (-(Real.erfInv (1 - 2 * b / a)) ^ 2) := by
  congr 1; rw [plainOptNu₁_def, mul_pow, Real.sq_sqrt zero_le_two]; ring
private lemma plainDualTerm_plainOptNu₁ {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    plainDualTerm a b (plainOptNu₁ a b) =
      (a / √b) * (Real.exp (-(Real.erfInv (1 - 2 * b / a)) ^ 2) / √(2 * Real.pi)) := by
  rw [plainDualTerm, plainDualIntegral_plainOptNu₁_aux hb hba, exp_neg_plainOptNu₁_sq_div_two]
  linear_combination -plainOptNu₁ a b * mul_div_cancel_sqrt (hb.trans hba).ne' hb
private lemma deriv_plainDualTerm_eq_mul_sub {a b : ℝ} (hb : 0 < b) (hba : b < a) (ν : ℝ) :
    deriv (plainDualTerm a b) ν = (a / √b) * (gaussianQ (plainOptNu₁ a b) - gaussianQ ν) := by
  rw [(hasDerivAt_plainDualTerm a b ν).deriv, ← gaussianQ_eq_erfc_div_two,
    gaussianQ_plainOptNu₁_aux hb hba]
  linear_combination -mul_div_cancel_sqrt (hb.trans hba).ne' hb
private lemma plainDualTerm_plainOptNu₁_lt_of_ne {a b : ℝ} (hb : 0 < b) (hba : b < a)
    {ν : ℝ} (hν : ν ≠ plainOptNu₁ a b) :
    plainDualTerm a b (plainOptNu₁ a b) < plainDualTerm a b ν := by
  have hasb : 0 < a / √b := div_pos (hb.trans hba) (Real.sqrt_pos.mpr hb)
  have hcont : Continuous (plainDualTerm a b) :=
    Differentiable.continuous fun x ↦ (hasDerivAt_plainDualTerm a b x).differentiableAt
  rcases lt_or_gt_of_ne hν with hlt | hgt
  · refine strictAntiOn_of_deriv_neg (convex_Iic _) hcont.continuousOn (fun x hx ↦ ?_)
      hlt.le le_rfl hlt
    rw [interior_Iic, Set.mem_Iio] at hx; rw [deriv_plainDualTerm_eq_mul_sub hb hba x]
    exact mul_neg_of_pos_of_neg hasb (sub_neg.mpr (strictAnti_gaussianQ hx))
  · refine strictMonoOn_of_deriv_pos (convex_Ici _) hcont.continuousOn (fun x hx ↦ ?_)
      le_rfl hgt.le hgt
    rw [interior_Ici, Set.mem_Ioi] at hx; rw [deriv_plainDualTerm_eq_mul_sub hb hba x]
    exact mul_pos hasb (sub_pos.mpr (strictAnti_gaussianQ hx))
private lemma plainDualTerm_plainOptNu₁_le {a b : ℝ} (hb : 0 < b) (hba : b < a) (ν : ℝ) :
    plainDualTerm a b (plainOptNu₁ a b) ≤ plainDualTerm a b ν := by
  rcases eq_or_ne ν (plainOptNu₁ a b) with rfl | hne
  · exact le_rfl
  · exact (plainDualTerm_plainOptNu₁_lt_of_ne hb hba hne).le

/-- Partial derivative of `plainDualOmega` with respect to $\nu_1$. -/
theorem hasDerivAt_plainDualOmega_left (α β₁ β₂ ν₁ ν₂ : ℝ) :
    HasDerivAt (fun x ↦ plainDualOmega α β₁ β₂ x ν₂)
      (-(α / √β₁) * (TauCeti.Real.erfc (ν₁ / √2) / 2) + √β₁) ν₁ := by
  rw [show (fun x ↦ plainDualOmega α β₁ β₂ x ν₂) =
      fun x ↦ plainDualTerm α β₁ x + plainDualTerm 1 β₂ ν₂ from
    funext fun x ↦ plainDualOmega_eq_add_plainDualTerm α β₁ β₂ x ν₂]
  simpa using (hasDerivAt_plainDualTerm α β₁ ν₁).add_const (plainDualTerm 1 β₂ ν₂)
/-- Pointwise `deriv` formula for $\nu_1 \mapsto \omega(\nu_1, \nu_2)$. -/
@[simp] theorem deriv_plainDualOmega_left (α β₁ β₂ ν₁ ν₂ : ℝ) :
    deriv (fun x ↦ plainDualOmega α β₁ β₂ x ν₂) ν₁ =
      -(α / √β₁) * (TauCeti.Real.erfc (ν₁ / √2) / 2) + √β₁ :=
  (hasDerivAt_plainDualOmega_left α β₁ β₂ ν₁ ν₂).deriv
/-- Second partial derivative of `plainDualOmega` with respect to $\nu_1$. -/
theorem hasDerivAt_deriv_plainDualOmega_left (α β₁ β₂ ν₁ ν₂ : ℝ) :
    HasDerivAt (deriv (fun x ↦ plainDualOmega α β₁ β₂ x ν₂))
      ((α / √β₁) * (Real.exp (-ν₁ ^ 2 / 2) / √(2 * Real.pi))) ν₁ := by
  rw [funext fun x ↦ deriv_plainDualOmega_left α β₁ β₂ x ν₂,
    show (fun x ↦ -(α / √β₁) * (TauCeti.Real.erfc (x / √2) / 2) + √β₁) =
      fun x ↦ -(α / √β₁) * deriv plainDualIntegral x + √β₁ from
    funext fun x ↦ by rw [deriv_plainDualIntegral]]
  exact (((hasDerivAt_deriv_plainDualIntegral ν₁).const_mul (-(α / √β₁))).add_const
    √β₁).congr_deriv (by ring)
/-- Iterated second partial derivative formula for $\nu_1 \mapsto \omega(\nu_1, \nu_2)$. -/
@[simp] theorem deriv_sq_plainDualOmega_left (α β₁ β₂ ν₁ ν₂ : ℝ) :
    deriv^[2] (fun x ↦ plainDualOmega α β₁ β₂ x ν₂) ν₁ =
      (α / √β₁) * (Real.exp (-ν₁ ^ 2 / 2) / √(2 * Real.pi)) := by
  rw [Function.iterate_succ_apply', Function.iterate_one]
  exact (hasDerivAt_deriv_plainDualOmega_left α β₁ β₂ ν₁ ν₂).deriv
/-- Strict positivity $\partial_{\nu_1}^2 \omega(\nu_1, \nu_2) > 0$ for $\alpha, \beta_1 > 0$. -/
theorem deriv_sq_plainDualOmega_left_pos {α β₁ : ℝ} (hα : 0 < α) (hβ₁ : 0 < β₁) (β₂ ν₁ ν₂ : ℝ) :
    0 < deriv^[2] (fun x ↦ plainDualOmega α β₁ β₂ x ν₂) ν₁ := by
  rw [deriv_sq_plainDualOmega_left]; positivity
/-- Partial derivative of `plainDualOmega` with respect to $\nu_2$. -/
theorem hasDerivAt_plainDualOmega_right (α β₁ β₂ ν₁ ν₂ : ℝ) :
    HasDerivAt (fun y ↦ plainDualOmega α β₁ β₂ ν₁ y)
      (-(1 / √β₂) * (TauCeti.Real.erfc (ν₂ / √2) / 2) + √β₂) ν₂ := by
  rw [show (fun y ↦ plainDualOmega α β₁ β₂ ν₁ y) =
      fun y ↦ plainDualTerm α β₁ ν₁ + plainDualTerm 1 β₂ y from
    funext fun y ↦ plainDualOmega_eq_add_plainDualTerm α β₁ β₂ ν₁ y]
  simpa using (hasDerivAt_plainDualTerm 1 β₂ ν₂).const_add (plainDualTerm α β₁ ν₁)
/-- Pointwise `deriv` formula for $\nu_2 \mapsto \omega(\nu_1, \nu_2)$. -/
@[simp] theorem deriv_plainDualOmega_right (α β₁ β₂ ν₁ ν₂ : ℝ) :
    deriv (fun y ↦ plainDualOmega α β₁ β₂ ν₁ y) ν₂ =
      -(1 / √β₂) * (TauCeti.Real.erfc (ν₂ / √2) / 2) + √β₂ :=
  (hasDerivAt_plainDualOmega_right α β₁ β₂ ν₁ ν₂).deriv
/-- Unique stationary-point characterization for $\nu_1 \mapsto \omega(\nu_1, \nu_2)$ when
$0 < \beta_1 < \alpha$. -/
theorem deriv_plainDualOmega_left_eq_zero_iff {α β₁ : ℝ} (hβ₁ : 0 < β₁) (hβ₁α : β₁ < α)
    (β₂ ν₁ ν₂ : ℝ) :
    deriv (fun x ↦ plainDualOmega α β₁ β₂ x ν₂) ν₁ = 0 ↔ ν₁ = plainOptNu₁ α β₁ := by
  have hrew : deriv (fun x ↦ plainDualOmega α β₁ β₂ x ν₂) ν₁ =
      (α / √β₁) * (gaussianQ (plainOptNu₁ α β₁) - gaussianQ ν₁) := by
    rw [deriv_plainDualOmega_left, ← gaussianQ_eq_erfc_div_two, gaussianQ_plainOptNu₁_aux hβ₁ hβ₁α]
    linear_combination -mul_div_cancel_sqrt (hβ₁.trans hβ₁α).ne' hβ₁
  rw [hrew, mul_eq_zero, or_iff_right (div_pos (hβ₁.trans hβ₁α) (Real.sqrt_pos.mpr hβ₁)).ne',
    sub_eq_zero, strictAnti_gaussianQ.injective.eq_iff, eq_comm]
/-- Unique stationary-point characterization for $\nu_2 \mapsto \omega(\nu_1, \nu_2)$ when
$0 < \beta_2 < 1$. -/
theorem deriv_plainDualOmega_right_eq_zero_iff {β₂ : ℝ} (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (α β₁ ν₁ ν₂ : ℝ) :
    deriv (fun y ↦ plainDualOmega α β₁ β₂ ν₁ y) ν₂ = 0 ↔ ν₂ = plainOptNu₂ β₂ := by
  have hrew : deriv (fun y ↦ plainDualOmega α β₁ β₂ ν₁ y) ν₂ =
      (1 / √β₂) * (gaussianQ (plainOptNu₁ 1 β₂) - gaussianQ ν₂) := by
    rw [deriv_plainDualOmega_right, ← gaussianQ_eq_erfc_div_two, gaussianQ_plainOptNu₁_aux hβ₂ hβ₂1]
    linear_combination -mul_div_cancel_sqrt one_ne_zero hβ₂
  have hc : (1 : ℝ) / √β₂ ≠ 0 := (div_pos one_pos (Real.sqrt_pos.mpr hβ₂)).ne'
  rw [hrew, plainOptNu₁_one, mul_eq_zero, or_iff_right hc, sub_eq_zero,
    strictAnti_gaussianQ.injective.eq_iff, eq_comm]
/-- Evaluation of `plainDualIntegral` at `plainOptNu₁` for $0 < \beta_1 < \alpha$. -/
theorem plainDualIntegral_plainOptNu₁ {α β₁ : ℝ} (hβ₁ : 0 < β₁) (hβ₁α : β₁ < α) :
    plainDualIntegral (plainOptNu₁ α β₁) =
      (β₁ / α) * plainOptNu₁ α β₁ - Real.exp (-(plainOptNu₁ α β₁) ^ 2 / 2) / √(2 * Real.pi) :=
  plainDualIntegral_plainOptNu₁_aux hβ₁ hβ₁α
/-- Evaluation of `plainDualIntegral` at `plainOptNu₂` for $0 < \beta_2 < 1$. -/
theorem plainDualIntegral_plainOptNu₂ {β₂ : ℝ} (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1) :
    plainDualIntegral (plainOptNu₂ β₂) =
      β₂ * plainOptNu₂ β₂ - Real.exp (-(plainOptNu₂ β₂) ^ 2 / 2) / √(2 * Real.pi) := by
  simpa only [plainOptNu₁_one, div_one] using plainDualIntegral_plainOptNu₁_aux hβ₂ hβ₂1
/-- Closed-form evaluation of the scaled plain dual objective at $(\hat{\nu}_1, \hat{\nu}_2)$. -/
theorem plainDualOmega_plainOptNu {α β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₁α : β₁ < α)
    (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1) :
    (1 / √(β₁ * β₂)) * plainDualOmega α β₁ β₂ (plainOptNu₁ α β₁) (plainOptNu₂ β₂) =
      plainRdtBound α β₁ β₂ := by
  rw [plainDualOmega_eq_add_plainDualTerm, ← plainOptNu₁_one β₂,
    plainDualTerm_plainOptNu₁ hβ₁ hβ₁α, plainDualTerm_plainOptNu₁ hβ₂ hβ₂1,
    div_one, plainRdtBound_def]
/-- Global minimization inequality $\omega(\hat{\nu}_1, \hat{\nu}_2) \le \omega(\nu_1, \nu_2)$. -/
theorem plainDualOmega_plainOptNu_le {α β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₁α : β₁ < α)
    (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1) (ν₁ ν₂ : ℝ) :
    plainDualOmega α β₁ β₂ (plainOptNu₁ α β₁) (plainOptNu₂ β₂) ≤
      plainDualOmega α β₁ β₂ ν₁ ν₂ := by
  rw [plainDualOmega_eq_add_plainDualTerm, plainDualOmega_eq_add_plainDualTerm, ← plainOptNu₁_one]
  exact add_le_add (plainDualTerm_plainOptNu₁_le hβ₁ hβ₁α ν₁)
    (plainDualTerm_plainOptNu₁_le hβ₂ hβ₂1 ν₂)
/-- Scaled global lower bound against `plainRdtBound` on $\mathbb{R} \times \mathbb{R}$. -/
theorem plainRdtBound_le_mul_plainDualOmega {α β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₁α : β₁ < α)
    (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1) (ν₁ ν₂ : ℝ) :
    plainRdtBound α β₁ β₂ ≤ (1 / √(β₁ * β₂)) * plainDualOmega α β₁ β₂ ν₁ ν₂ := by
  rw [← plainDualOmega_plainOptNu hβ₁ hβ₁α hβ₂ hβ₂1]
  exact mul_le_mul_of_nonneg_left (plainDualOmega_plainOptNu_le hβ₁ hβ₁α hβ₂ hβ₂1 ν₁ ν₂)
    (by positivity)
/-- Strict global optimality of $(\hat{\nu}_1, \hat{\nu}_2)$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem plainDualOmega_plainOptNu_lt_of_ne {α β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₁α : β₁ < α)
    (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1) {p : ℝ × ℝ} (hp : p ≠ (plainOptNu₁ α β₁, plainOptNu₂ β₂)) :
    plainDualOmega α β₁ β₂ (plainOptNu₁ α β₁) (plainOptNu₂ β₂) <
      plainDualOmega α β₁ β₂ p.1 p.2 := by
  rw [plainDualOmega_eq_add_plainDualTerm, plainDualOmega_eq_add_plainDualTerm, ← plainOptNu₁_one]
  by_cases h1 : p.1 = plainOptNu₁ α β₁
  · have h2 : p.2 ≠ plainOptNu₁ 1 β₂ := by
      rw [plainOptNu₁_one]; exact fun h2 ↦ hp (Prod.ext h1 h2)
    exact add_lt_add_of_le_of_lt (h1 ▸ le_rfl) (plainDualTerm_plainOptNu₁_lt_of_ne hβ₂ hβ₂1 h2)
  · exact add_lt_add_of_lt_of_le (plainDualTerm_plainOptNu₁_lt_of_ne hβ₁ hβ₁α h1)
      (plainDualTerm_plainOptNu₁_le hβ₂ hβ₂1 p.2)
/-- Uniqueness of the global minimizer of `plainDualOmega` on $\mathbb{R} \times \mathbb{R}$. -/
theorem plainDualOmega_eq_plainOptNu_iff {α β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₁α : β₁ < α)
    (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1) (ν₁ ν₂ : ℝ) :
    plainDualOmega α β₁ β₂ ν₁ ν₂ =
        plainDualOmega α β₁ β₂ (plainOptNu₁ α β₁) (plainOptNu₂ β₂) ↔
      ν₁ = plainOptNu₁ α β₁ ∧ ν₂ = plainOptNu₂ β₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  by_contra hne
  have hp : (ν₁, ν₂) ≠ (plainOptNu₁ α β₁, plainOptNu₂ β₂) := fun h ↦
    hne ⟨Prod.ext_iff.mp h |>.1, Prod.ext_iff.mp h |>.2⟩
  exact (plainDualOmega_plainOptNu_lt_of_ne hβ₁ hβ₁α hβ₂ hβ₂1 hp).ne' heq
/-- Boundedness below of the range of `plainDualOmega` on $\mathbb{R} \times \mathbb{R}$. -/
theorem bddBelow_range_plainDualOmega {α β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₁α : β₁ < α)
    (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1) :
    BddBelow (Set.range fun p : ℝ × ℝ ↦ plainDualOmega α β₁ β₂ p.1 p.2) :=
  ⟨plainDualOmega α β₁ β₂ (plainOptNu₁ α β₁) (plainOptNu₂ β₂), by
    rintro _ ⟨p, rfl⟩; exact plainDualOmega_plainOptNu_le hβ₁ hβ₁α hβ₂ hβ₂1 p.1 p.2⟩
/-- Exact infimum identity
$\inf_{\nu_1, \nu_2} \omega(\nu_1, \nu_2) = \omega(\hat{\nu}_1, \hat{\nu}_2)$. -/
theorem sInf_range_plainDualOmega {α β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₁α : β₁ < α)
    (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1) :
    sInf (Set.range fun p : ℝ × ℝ ↦ plainDualOmega α β₁ β₂ p.1 p.2) =
      plainDualOmega α β₁ β₂ (plainOptNu₁ α β₁) (plainOptNu₂ β₂) := by
  refine le_antisymm
    (csInf_le (bddBelow_range_plainDualOmega hβ₁ hβ₁α hβ₂ hβ₂1)
      ⟨(plainOptNu₁ α β₁, plainOptNu₂ β₂), rfl⟩)
    (le_csInf (Set.range_nonempty _) ?_)
  rintro _ ⟨p, rfl⟩; exact plainDualOmega_plainOptNu_le hβ₁ hβ₁α hβ₂ hβ₂1 p.1 p.2
/-- Scaled infimum identity matching `plainRdtBound`. -/
theorem mul_sInf_range_plainDualOmega {α β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₁α : β₁ < α)
    (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1) :
    (1 / √(β₁ * β₂)) * sInf (Set.range fun p : ℝ × ℝ ↦ plainDualOmega α β₁ β₂ p.1 p.2) =
      plainRdtBound α β₁ β₂ := by
  rw [sInf_range_plainDualOmega hβ₁ hβ₁α hβ₂ hβ₂1, plainDualOmega_plainOptNu hβ₁ hβ₁α hβ₂ hβ₂1]

/-! ### 3. Square scenario and small-$\beta$ asymptotics -/

/-- Closed-form plain RDT upper bound in the square scenario
($\alpha = 1$, $\beta_1 = \beta_2 = \beta$):
$\sqrt{2 / (\pi \beta^3)}\,\exp\bigl(-(\mathrm{erfInv}(1 - 2\beta))^2\bigr)$. -/
def plainRdtSquareBound (β : ℝ) : ℝ :=
  √(2 / (Real.pi * β ^ 3)) * Real.exp (-(Real.erfInv (1 - 2 * β)) ^ 2)
/-- Defining formula for `plainRdtSquareBound`. -/
theorem plainRdtSquareBound_def (β : ℝ) :
    plainRdtSquareBound β =
      √(2 / (Real.pi * β ^ 3)) * Real.exp (-(Real.erfInv (1 - 2 * β)) ^ 2) := by rfl
/-- Strict positivity of `plainRdtSquareBound` for $\beta > 0$. -/
theorem plainRdtSquareBound_pos {β : ℝ} (hβ : 0 < β) : 0 < plainRdtSquareBound β := by
  rw [plainRdtSquareBound_def]; positivity
private lemma two_div_sqrt_two_pi_mul_pow_eq {β : ℝ} (hβ : 0 < β) :
    2 / (β * √β * √(2 * Real.pi)) = √(2 / (Real.pi * β ^ 3)) := by
  symm
  refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr ?_
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hβ.le, Real.sq_sqrt (by positivity)]
  field_simp [hβ.ne', Real.pi_pos.ne']
/-- Specialization of `plainRdtBound` to $\alpha = 1$ and $\beta_1 = \beta_2 = \beta > 0$. -/
theorem plainRdtBound_one_self {β : ℝ} (hβ : 0 < β) :
    plainRdtBound 1 β β = plainRdtSquareBound β := by
  rw [plainRdtBound_def, plainRdtSquareBound_def, div_one, Real.sqrt_mul_self hβ.le,
    ← two_div_sqrt_two_pi_mul_pow_eq hβ]; ring
/-- Midpoint evaluation $\mathrm{plainRdtSquareBound}(2^{-1}) = 4 / \sqrt{\pi}$. -/
@[simp, grind =] theorem plainRdtSquareBound_half : plainRdtSquareBound 2⁻¹ = 4 / √Real.pi := by
  rw [plainRdtSquareBound_def, show (1 : ℝ) - 2 * 2⁻¹ = 0 by ring, Real.erfInv_zero,
    zero_pow two_ne_zero, neg_zero, Real.exp_zero, mul_one,
    show (2 : ℝ) / (Real.pi * (2⁻¹) ^ 3) = (4 : ℝ) ^ 2 / Real.pi by ring,
    Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
/-- Inverse complementary error identity
$\frac{1}{2}\,\mathrm{erfc}(\mathrm{erfInv}(1 - 2\beta)) = \beta$ for $\beta \in (0, 1)$. -/
theorem erfc_erfInv_one_sub_two_mul {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    (1 / 2) * TauCeti.Real.erfc (Real.erfInv (1 - 2 * β)) = β := by
  have hmem : 1 - 2 * β ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
  rw [TauCeti.Real.erfc_def, Real.erf_erfInv hmem]; ring
/-- Standard Gaussian upper tail at `plainOptNu₂`: $Q(\hat{\nu}_2(\beta)) = \beta$ on $(0, 1)$. -/
theorem gaussianQ_plainOptNu₂ {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    gaussianQ (plainOptNu₂ β) = β := by
  simpa only [plainOptNu₁_one, div_one] using gaussianQ_plainOptNu₁_aux hβ.1 hβ.2

private lemma plainRdtSquareBound_eq_mul_neg_logGaussianQDeriv {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    plainRdtSquareBound β = (2 / √β) * (-logGaussianQDeriv (plainOptNu₂ β)) := by
  have hβ_pos : 0 < β := hβ.1
  rw [logGaussianQDeriv_def, gaussianQ_plainOptNu₂ hβ, neg_div, neg_neg,
    gaussianPDFReal_zero_one_eq_div, ← plainOptNu₁_one, exp_neg_plainOptNu₁_sq_div_two, div_one,
    plainRdtSquareBound_def, ← two_div_sqrt_two_pi_mul_pow_eq hβ_pos]
  field_simp [hβ_pos.ne', (Real.sqrt_pos.mpr hβ_pos).ne',
    (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne']
private lemma two_mul_sqrt_log_eq_mul_sqrt_neg_two_logGaussianQ {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    2 * √((2 / β) * Real.log (1 / β)) =
      (2 / √β) * √(-2 * logGaussianQ (plainOptNu₂ β)) := by
  have hlog : Real.log (1 / β) = -logGaussianQ (plainOptNu₂ β) := by
    rw [one_div, Real.log_inv, logGaussianQ_def, gaussianQ_plainOptNu₂ hβ]
  rw [hlog, show (2 / β) * -logGaussianQ (plainOptNu₂ β) =
      (-2 * logGaussianQ (plainOptNu₂ β)) / β by ring,
    Real.sqrt_div (by
      have hneg : Real.log β < 0 := Real.log_neg hβ.1 hβ.2
      rw [logGaussianQ_def, gaussianQ_plainOptNu₂ hβ]; linarith)]; ring
private lemma sq_logGaussianQDeriv_lt_neg_two_mul_logGaussianQ (u : ℝ) :
    (logGaussianQDeriv u) ^ 2 < -2 * logGaussianQ u := by
  let g : ℝ → ℝ := fun x ↦ -2 * logGaussianQ x - (logGaussianQDeriv x) ^ 2
  have hg_deriv : ∀ x : ℝ,
      HasDerivAt g (-2 * logGaussianQDeriv x * (1 + logGaussianQSecondDeriv x)) x := fun x ↦
    (((hasDerivAt_logGaussianQ x).const_mul (-2)).sub
      ((hasDerivAt_logGaussianQDeriv x).pow 2)).congr_deriv (by ring)
  have hg_mono : StrictMono g :=
    strictMono_of_hasDerivAt_pos hg_deriv fun x ↦
      mul_pos (by linarith [logGaussianQDeriv_neg x])
        (by linarith [neg_one_lt_logGaussianQSecondDeriv x])
  have hlog_bot : Tendsto logGaussianQ atBot (𝓝 0) := by
    rw [funext logGaussianQ_def, ← Real.log_one]; exact tendsto_gaussianQ_atBot.log one_ne_zero
  have hderiv_bot : Tendsto logGaussianQDeriv atBot (𝓝 0) := by
    have h := tendsto_gaussianPDFReal_atBot.neg.div tendsto_gaussianQ_atBot one_ne_zero
    rw [neg_zero, zero_div] at h
    exact h.congr fun x ↦ (logGaussianQDeriv_def x).symm
  have hg_bot : Tendsto g atBot (𝓝 0) := by
    simpa [g] using (hlog_bot.const_mul (-2)).sub (hderiv_bot.pow 2)
  have h0_le : 0 ≤ g (u - 1) :=
    le_of_tendsto hg_bot (eventually_atBot.mpr ⟨u - 1, fun v hv ↦ hg_mono.monotone hv⟩)
  have hlt : g (u - 1) < g u := hg_mono (sub_one_lt u)
  dsimp [g] at h0_le hlt; linarith

/-- Global strict upper bound
$\mathrm{plainRdtSquareBound}(\beta) < 2 \sqrt{(2 / \beta)\,\log(1 / \beta)}$
for every $\beta \in (0, 1)$. -/
theorem plainRdtSquareBound_lt_two_mul_sqrt {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    plainRdtSquareBound β < 2 * √((2 / β) * Real.log (1 / β)) := by
  rw [plainRdtSquareBound_eq_mul_neg_logGaussianQDeriv hβ,
    two_mul_sqrt_log_eq_mul_sqrt_neg_two_logGaussianQ hβ]
  refine mul_lt_mul_of_pos_left ?_ (div_pos two_pos (Real.sqrt_pos.mpr hβ.1))
  have hpos : 0 < -logGaussianQDeriv (plainOptNu₂ β) := neg_pos.mpr (logGaussianQDeriv_neg _)
  rw [Real.lt_sqrt hpos.le, neg_sq]
  exact sq_logGaussianQDeriv_lt_neg_two_mul_logGaussianQ (plainOptNu₂ β)

private lemma tendsto_neg_two_mul_logGaussianQ_div_sq_atTop :
    Tendsto (fun u : ℝ ↦ -2 * logGaussianQ u / u ^ 2) atTop (𝓝 1) := by
  let c : ℝ := 2 * √(2 * Real.pi)
  have hc_pos : 0 < c := by positivity
  have hupper : Tendsto (fun u : ℝ ↦ 1 + (2 * |Real.log c| + 4) / u) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_const_nhds (x := 2 * |Real.log c| + 4)).div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hq_lt : gaussianQ u < Real.exp (-u ^ 2 / 2) :=
      (gaussianQ_lt_half_mul_exp_neg_sq_div_two hu).trans (by linarith [Real.exp_pos (-u ^ 2 / 2)])
    have hlog_lt : logGaussianQ u < -u ^ 2 / 2 := by
      rw [logGaussianQ_def]
      exact (Real.log_lt_log (gaussianQ_pos u) hq_lt).trans_eq (Real.log_exp _)
    exact (le_div_iff₀ (sq_pos_of_pos hu)).mpr (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hu_pos : 0 < u := zero_lt_one.trans_le hu
    have hr_lb : 1 / (2 * u ^ 2) ≤ millsRatio u :=
      ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)).trans
        (div_add_one_lt_millsRatio u).le
    have hq_lb : Real.exp (-u ^ 2 / 2) / (c * u ^ 2) ≤ gaussianQ u := by
      rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal, gaussianPDFReal_zero_one_eq_div]
      calc Real.exp (-u ^ 2 / 2) / (c * u ^ 2)
          = (1 / (2 * u ^ 2)) * (Real.exp (-u ^ 2 / 2) / √(2 * Real.pi)) := by dsimp [c]; ring
        _ ≤ millsRatio u * (Real.exp (-u ^ 2 / 2) / √(2 * Real.pi)) :=
          mul_le_mul_of_nonneg_right hr_lb (by positivity)
    have hlog_lb : -u ^ 2 / 2 - Real.log c - Real.log (u ^ 2) ≤ logGaussianQ u := by
      rw [logGaussianQ_def]
      have hl := Real.log_le_log (by positivity) hq_lb
      rwa [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp,
        Real.log_mul hc_pos.ne' (sq_pos_of_pos hu_pos).ne', sub_add_eq_sub_sub] at hl
    have hlog_u2 : Real.log (u ^ 2) ≤ 2 * u := by
      rw [Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos hu_pos]
    have hlogc_le : Real.log c ≤ |Real.log c| * u :=
      (le_abs_self (Real.log c)).trans (le_mul_of_one_le_right (abs_nonneg _) hu)
    rw [show 1 + (2 * |Real.log c| + 4) / u =
        (u ^ 2 + (2 * |Real.log c| + 4) * u) / u ^ 2 by field_simp [hu_pos.ne'],
      div_le_div_iff_of_pos_right (sq_pos_of_pos hu_pos)]; linarith
private lemma tendsto_neg_logGaussianQDeriv_div_sqrt_atTop :
    Tendsto (fun u : ℝ ↦ -logGaussianQDeriv u / √(-2 * logGaussianQ u)) atTop (𝓝 1) := by
  have hden : Tendsto (fun u : ℝ ↦ √(-2 * logGaussianQ u) / u) atTop (𝓝 1) := by
    have hs := tendsto_neg_two_mul_logGaussianQ_div_sq_atTop.sqrt
    rw [Real.sqrt_one] at hs
    refine hs.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hnn : 0 ≤ -2 * logGaussianQ u := by
      rw [logGaussianQ_def]; linarith [Real.log_neg (gaussianQ_pos u) (gaussianQ_lt_one u)]
    rw [Real.sqrt_div hnn, Real.sqrt_sq hu.le]
  have hnum : Tendsto (fun u : ℝ ↦ -logGaussianQDeriv u / u) atTop (𝓝 1) := by
    have hi := tendsto_mul_millsRatio_atTop.inv₀ one_ne_zero
    rw [inv_one] at hi
    refine hi.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u _
    rw [logGaussianQDeriv_eq_neg_inv_millsRatio, neg_neg, mul_inv, mul_comm, div_eq_mul_inv]
  have hquot := hnum.div hden one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  exact div_div_div_cancel_right₀ hu.ne' _ _

/-- As $\beta \to 0^+$, $A(\beta) = \mathrm{erfInv}(1 - 2\beta)$ diverges to $+\infty$. -/
theorem tendsto_erfInv_one_sub_two_mul_atZero :
    Filter.Tendsto (fun β : ℝ ↦ Real.erfInv (1 - 2 * β)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have haff : Tendsto (fun β : ℝ ↦ 1 - 2 * β) (𝓝[>] (0 : ℝ)) (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun β : ℝ ↦ 1 - 2 * β) (𝓝 0) (𝓝 (1 - 2 * (0 : ℝ))) :=
        tendsto_const_nhds.sub (tendsto_id.const_mul 2)
      simpa using h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
      rw [Set.mem_Iio]; linarith
  exact Real.tendsto_erfInv_nhdsLT_one.comp haff

/-- Exact small-$\beta$ quantile asymptotics:
$\mathrm{erfInv}(1 - 2\beta) / \sqrt{\log(1 / \beta)} \to 1$ as $\beta \to 0^+$. -/
theorem tendsto_erfInv_one_sub_two_mul_div_sqrt_log_atZero :
    Filter.Tendsto (fun β : ℝ ↦ Real.erfInv (1 - 2 * β) / √(Real.log (1 / β)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hu_top : Tendsto plainOptNu₂ (𝓝[>] 0) atTop :=
    tendsto_erfInv_one_sub_two_mul_atZero.const_mul_atTop (Real.sqrt_pos.mpr two_pos)
  have hs := (tendsto_neg_two_mul_logGaussianQ_div_sq_atTop.comp hu_top).sqrt
  rw [Real.sqrt_one] at hs
  have hcomp := hs.inv₀ one_ne_zero
  rw [inv_one] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with β hβ
  have hβ_Ioo : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨hβ.1, by linarith [hβ.2]⟩
  have hA_pos : 0 < Real.erfInv (1 - 2 * β) :=
    Real.erfInv_pos_iff.mpr ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
  have hlog_pos : 0 < Real.log (1 / β) := by
    rw [one_div, Real.log_inv]; exact neg_pos.mpr (Real.log_neg hβ_Ioo.1 hβ_Ioo.2)
  simp only [Function.comp_apply]
  rw [logGaussianQ_def, gaussianQ_plainOptNu₂ hβ_Ioo,
    show -2 * Real.log β = 2 * Real.log (1 / β) by rw [one_div, Real.log_inv]; ring,
    plainOptNu₂_def, mul_pow, Real.sq_sqrt zero_le_two,
    mul_div_mul_left _ _ two_ne_zero, Real.sqrt_div hlog_pos.le, Real.sqrt_sq hA_pos.le, inv_div]

/-- Exact $\beta \to 0^+$ asymptotic equivalence of `plainRdtSquareBound` with
$2 \sqrt{(2 / \beta)\,\log(1 / \beta)}$. -/
theorem tendsto_plainRdtSquareBound_div_atZero :
    Filter.Tendsto
      (fun β : ℝ ↦ plainRdtSquareBound β / (2 * √((2 / β) * Real.log (1 / β))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hu_top : Tendsto plainOptNu₂ (𝓝[>] 0) atTop :=
    tendsto_erfInv_one_sub_two_mul_atZero.const_mul_atTop (Real.sqrt_pos.mpr two_pos)
  refine (tendsto_neg_logGaussianQDeriv_div_sqrt_atTop.comp hu_top).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with β hβ
  simp only [Function.comp_apply]
  rw [plainRdtSquareBound_eq_mul_neg_logGaussianQDeriv hβ,
    two_mul_sqrt_log_eq_mul_sqrt_neg_two_logGaussianQ hβ,
    mul_div_mul_left _ _ (div_pos two_pos (Real.sqrt_pos.mpr hβ.1)).ne']

end Papers.arxiv_2609_18312

end
