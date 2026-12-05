module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, "Stacked
   Intelligent Metasurface-Assisted Fluid Antenna Systems: Outage Probability", arXiv:2605.22053
   (v1), https://arxiv.org/abs/2605.22053. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import Papers.arxiv_2605_22053.OutageProbability

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Appendix A Inner Derivative Calculus and Block Outage Integrand Derivatives

Formalizes the inner derivative identities of Appendix A (`\label{Prop1proof}`), the partial
derivatives and joint differentiability of the first-order Marcum $Q$-function $Q_1(a, b)$, and
the closed-form partial derivatives of the marginal block Rician density
$f_b(r_b; \tilde{\sigma}^2, |\delta|)$ and single-block outage integrand with respect to
$\tilde{\sigma}^2$ and $|\delta|$:

1. **Appendix A inner derivative identities and Marcum $Q_1$ partial derivatives**:
   proves $I_0'(x) = I_1(x)$, $\frac{\mathrm{d}}{\mathrm{d}\tilde{\sigma}^2}(1/\tilde{\sigma}^2) =
   -1/(\tilde{\sigma}^2)^2$, $\frac{\mathrm{d}}{\mathrm{d}\tilde{\sigma}^2}
   \mathrm{e}^{-c/\tilde{\sigma}^2} = \frac{c}{(\tilde{\sigma}^2)^2}
   \mathrm{e}^{-c/\tilde{\sigma}^2}$, $\frac{\mathrm{d}}{\mathrm{d}\tilde{\sigma}^2}
   I_0(\kappa/\tilde{\sigma}^2) = -\frac{\kappa}{(\tilde{\sigma}^2)^2}
   I_1(\kappa/\tilde{\sigma}^2)$, $\frac{\mathrm{d}}{\mathrm{d}\tilde{\sigma}^2}
   \sqrt{\kappa/\tilde{\sigma}^2} = -\frac{\sqrt{\kappa/\tilde{\sigma}^2}}{2\tilde{\sigma}^2}$,
   $\frac{\partial Q_1(a, b)}{\partial b} = -b \exp(-(a^2 + b^2)/2) I_0(a b)$,
   $\frac{\partial Q_1(a, b)}{\partial a} = b \exp(-(a^2 + b^2)/2) I_1(a b)$, and joint
   differentiability of $(a, b) \mapsto Q_1(a, b)$ on $\mathbb{R} \times (0, \infty)$.
2. **Integrand partial derivatives**:
   combines the inner derivative identities to prove the closed-form partial derivatives of
   $f_b(r_b; \tilde{\sigma}^2, |\delta|)$, $Q_1(\kappa_b(\tilde{\sigma}^2) r_b,
   \kappa_b(\tilde{\sigma}^2)\sqrt{\gamma_{\mathrm{th}}})$, and the block outage integrand with
   respect to $\tilde{\sigma}^2$ (Eq. (31)) and $|\delta|$ (Eq. (32), `\label{eq:A_dPout_ddelta}`).

## Main declarations

* `Papers.«arxiv-2605.22053».hasDerivAt_besselI_zero`,
  `Papers.«arxiv-2605.22053».hasDerivAt_inv_sigmaTildeSq`,
  `Papers.«arxiv-2605.22053».hasDerivAt_exp_neg_div_sigmaTildeSq`,
  `Papers.«arxiv-2605.22053».hasDerivAt_besselI_zero_div_sigmaTildeSq`,
  `Papers.«arxiv-2605.22053».hasDerivAt_marcumArg_sigmaTildeSq`,
  `Papers.«arxiv-2605.22053».hasDerivAt_marcumQ1_right`,
  `Papers.«arxiv-2605.22053».hasDerivAt_marcumQ1_left`,
  `Papers.«arxiv-2605.22053».continuous_marcumQ1_left`,
  `Papers.«arxiv-2605.22053».differentiableAt_marcumQ1`,
  `Papers.«arxiv-2605.22053».hasDerivAt_bivariate_chainRule`.
* `Papers.«arxiv-2605.22053».hasDerivAt_blockCommonEnvelopePDF_absDelta`,
  `Papers.«arxiv-2605.22053».blockCommonEnvelopePDF_absDelta_plus_sign_counterexample`,
  `Papers.«arxiv-2605.22053».blockCommonEnvelopePDFDerivSigma`,
  `Papers.«arxiv-2605.22053».hasDerivAt_blockCommonEnvelopePDF_sigmaTildeSq`,
  `Papers.«arxiv-2605.22053».marcumQ1BlockDerivSigma`,
  `Papers.«arxiv-2605.22053».hasDerivAt_marcumQ1_block_sigmaTildeSq`,
  `Papers.«arxiv-2605.22053».blockOutageIntegrandDerivSigma`,
  `Papers.«arxiv-2605.22053».hasDerivAt_blockOutageIntegrand_sigmaTildeSq`,
  `Papers.«arxiv-2605.22053».blockOutageIntegrandDerivDelta`,
  `Papers.«arxiv-2605.22053».hasDerivAt_blockOutageIntegrand_absDelta`.

## Source correspondence

* `FAS_SIM_SPL.tex` (`arXiv:2605.22053v1`, Appendix A):
  - `\label{Prop1proof}`, Eq. (20) (`\label{eq:Jb_sigma}`), Eq. (21) (`\label{eq3}`),
    Eq. (22) (`\label{eq:dPout_dsigma}`), and Eq. (31):
    `hasDerivAt_besselI_zero`, `hasDerivAt_inv_sigmaTildeSq`,
    `hasDerivAt_exp_neg_div_sigmaTildeSq`, `hasDerivAt_besselI_zero_div_sigmaTildeSq`,
    `hasDerivAt_marcumArg_sigmaTildeSq`, `hasDerivAt_marcumQ1_right`,
    `hasDerivAt_marcumQ1_left`, `differentiableAt_marcumQ1`, `hasDerivAt_bivariate_chainRule`,
    `blockCommonEnvelopePDFDerivSigma`, `hasDerivAt_blockCommonEnvelopePDF_sigmaTildeSq`,
    `marcumQ1BlockDerivSigma`, `hasDerivAt_marcumQ1_block_sigmaTildeSq`,
    `blockOutageIntegrandDerivSigma`, `hasDerivAt_blockOutageIntegrand_sigmaTildeSq`.
  - Eq. (32) (`\label{eq:A_dPout_ddelta}`):
    `hasDerivAt_blockCommonEnvelopePDF_absDelta`,
    `blockCommonEnvelopePDF_absDelta_plus_sign_counterexample`,
    `blockOutageIntegrandDerivDelta`, `hasDerivAt_blockOutageIntegrand_absDelta`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_22053

open MeasureTheory ProbabilityTheory Filter Set Complex Matrix TauCeti.Probability
open scoped BigOperators Matrix ComplexOrder Real Topology ENNReal NNReal

/-! ### 1. Appendix A inner derivative identities and Marcum $Q_1$ partial derivatives -/

section AppendixAInnerDerivatives

/-- Derivative of the zeroth-order modified Bessel function of the first kind:
$I_0'(x) = I_1(x)$ for all $x \in \mathbb{R}$. -/
theorem hasDerivAt_besselI_zero (x : ℝ) :
    HasDerivAt (Real.besselI 0) (Real.besselI 1 x) x := by
  have h := Real.hasDerivAt_besselI_int 0 x
  have hneg : Real.besselI (-1) x = Real.besselI 1 x := by
    have h1 := Real.besselI_neg_int 1 x
    norm_num at h1
    exact h1
  norm_num at h
  refine h.congr_deriv ?_
  rw [hneg]
  ring

/-- Reciprocal derivative identity $\frac{\mathrm{d}}{\mathrm{d}\tilde{\sigma}^2}
\bigl(\frac{1}{\tilde{\sigma}^2}\bigr) = -\frac{1}{(\tilde{\sigma}^2)^2}$ for
$\tilde{\sigma}^2 \ne 0$. -/
theorem hasDerivAt_inv_sigmaTildeSq {σTildeSq : ℝ} (hσ : σTildeSq ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ 1 / s) (-1 / σTildeSq ^ 2) σTildeSq := by
  refine ((hasDerivAt_const σTildeSq (1 : ℝ)).div (hasDerivAt_id' σTildeSq) hσ).congr_deriv ?_
  ring

/-- Exponential reciprocal derivative identity
$\frac{\mathrm{d}}{\mathrm{d}\tilde{\sigma}^2}\mathrm{e}^{-c / \tilde{\sigma}^2} =
\frac{c}{(\tilde{\sigma}^2)^2}\mathrm{e}^{-c / \tilde{\sigma}^2}$ for $\tilde{\sigma}^2 \ne 0$. -/
theorem hasDerivAt_exp_neg_div_sigmaTildeSq (c : ℝ) {σTildeSq : ℝ} (hσ : σTildeSq ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-c / s))
      (c / σTildeSq ^ 2 * Real.exp (-c / σTildeSq)) σTildeSq := by
  have hdiv : HasDerivAt (fun s : ℝ ↦ -c / s) (c / σTildeSq ^ 2) σTildeSq := by
    refine ((hasDerivAt_const σTildeSq (-c)).div (hasDerivAt_id' σTildeSq) hσ).congr_deriv ?_
    ring
  refine hdiv.exp.congr_deriv ?_
  ring

/-- Modified Bessel composition derivative identity
$\frac{\mathrm{d}}{\mathrm{d}\tilde{\sigma}^2} I_0\bigl(\frac{\kappa}{\tilde{\sigma}^2}\bigr) =
-\frac{\kappa}{(\tilde{\sigma}^2)^2} I_1\bigl(\frac{\kappa}{\tilde{\sigma}^2}\bigr)$ for
$\tilde{\sigma}^2 \ne 0$. -/
theorem hasDerivAt_besselI_zero_div_sigmaTildeSq (κ : ℝ) {σTildeSq : ℝ} (hσ : σTildeSq ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ Real.besselI 0 (κ / s))
      (-(κ / σTildeSq ^ 2) * Real.besselI 1 (κ / σTildeSq)) σTildeSq := by
  have hdiv : HasDerivAt (fun s : ℝ ↦ κ / s) (-(κ / σTildeSq ^ 2)) σTildeSq := by
    refine ((hasDerivAt_const σTildeSq κ).div (hasDerivAt_id' σTildeSq) hσ).congr_deriv ?_
    ring
  refine ((hasDerivAt_besselI_zero (κ / σTildeSq)).comp σTildeSq hdiv).congr_deriv ?_
  ring

/-- Marcum argument derivative identity
$\frac{\mathrm{d}}{\mathrm{d}\tilde{\sigma}^2}\sqrt{\frac{\kappa}{\tilde{\sigma}^2}} =
-\frac{\sqrt{\kappa / \tilde{\sigma}^2}}{2\tilde{\sigma}^2}$ for $\kappa \ge 0$ and
$\tilde{\sigma}^2 > 0$. -/
theorem hasDerivAt_marcumArg_sigmaTildeSq {κ σTildeSq : ℝ} (hκ : 0 ≤ κ) (hσ : 0 < σTildeSq) :
    HasDerivAt (fun s : ℝ ↦ Real.sqrt (κ / s))
      (-Real.sqrt (κ / σTildeSq) / (2 * σTildeSq)) σTildeSq := by
  rcases hκ.eq_or_lt with rfl | hκ_pos
  · simp [hasDerivAt_const]
  · have hdiv : HasDerivAt (fun s : ℝ ↦ κ / s) (-(κ / σTildeSq ^ 2)) σTildeSq := by
      refine ((hasDerivAt_const σTildeSq κ).div (hasDerivAt_id' σTildeSq) hσ.ne').congr_deriv ?_
      ring
    have hpos : κ / σTildeSq ≠ 0 := (div_pos hκ_pos hσ).ne'
    refine (hdiv.sqrt hpos).congr_deriv ?_
    have hsq : Real.sqrt (κ / σTildeSq) ^ 2 = κ / σTildeSq :=
      Real.sq_sqrt (div_pos hκ_pos hσ).le
    have hsqrt_ne : Real.sqrt (κ / σTildeSq) ≠ 0 :=
      (Real.sqrt_pos.mpr (div_pos hκ_pos hσ)).ne'
    field_simp [hσ.ne', hsqrt_ne]
    rw [hsq]
    field_simp [hσ.ne']

/-- Exact $x$-derivative identity
$$\frac{\mathrm{d}}{\mathrm{d}x}\Bigl[x \exp\bigl(-\tfrac{x^2 + a^2}{2}\bigr) I_1(a x)\Bigr] =
\exp\bigl(-\tfrac{x^2 + a^2}{2}\bigr)\bigl(a x I_0(a x) - x^2 I_1(a x)\bigr)$$
for all $a, x \in \mathbb{R}$. -/
theorem hasDerivAt_marcumIntegrand_antideriv (a x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * Real.exp (-(t ^ 2 + a ^ 2) / 2) * Real.besselI 1 (a * t))
      (Real.exp (-(x ^ 2 + a ^ 2) / 2) *
        (a * x * Real.besselI 0 (a * x) - x ^ 2 * Real.besselI 1 (a * x)))
      x := by
  have hquad : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 + a ^ 2) / 2) (-x) x := by
    refine ((((hasDerivAt_pow 2 x).add_const (a ^ 2)).neg).div_const 2).congr_deriv ?_
    ring
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2 + a ^ 2) / 2))
      (Real.exp (-(x ^ 2 + a ^ 2) / 2) * (-x)) x :=
    hquad.exp
  have htexp : HasDerivAt (fun t : ℝ ↦ t * Real.exp (-(t ^ 2 + a ^ 2) / 2))
      ((1 - x ^ 2) * Real.exp (-(x ^ 2 + a ^ 2) / 2)) x := by
    refine ((hasDerivAt_id' x).mul hexp).congr_deriv ?_
    ring
  have hb1 : HasDerivAt (fun t : ℝ ↦ Real.besselI 1 (a * t))
      (((Real.besselI 0 (a * x) + Real.besselI 2 (a * x)) / 2) * a) x := by
    have h := (Real.hasDerivAt_besselI_int 1 (a * x)).comp x
      ((hasDerivAt_id' x).const_mul a |>.congr_deriv (mul_one a))
    norm_num at h
    exact h
  have hrec := Real.two_mul_self_mul_besselI 1 (a * x)
  norm_num at hrec
  refine (htexp.mul hb1).congr_deriv ?_
  linear_combination (Real.exp (-(x ^ 2 + a ^ 2) / 2) / 2) * hrec

/-- Partial derivative of the Marcum $Q_1$ integrand
$x \exp\bigl(-\frac{x^2 + a^2}{2}\bigr) I_0(a x)$ with respect to the noncentrality parameter
$a$:
$$\frac{\partial}{\partial a}\Bigl[x \exp\bigl(-\tfrac{x^2 + a^2}{2}\bigr) I_0(a x)\Bigr] =
\exp\bigl(-\tfrac{x^2 + a^2}{2}\bigr)\bigl(-a x I_0(a x) + x ^ 2 I_1(a x)\bigr).$$ -/
theorem hasDerivAt_marcumIntegrand_param (a x : ℝ) :
    HasDerivAt (fun α : ℝ ↦ x * Real.exp (-(x ^ 2 + α ^ 2) / 2) * Real.besselI 0 (α * x))
      (Real.exp (-(x ^ 2 + a ^ 2) / 2) *
        (-a * x * Real.besselI 0 (a * x) + x ^ 2 * Real.besselI 1 (a * x)))
      a := by
  have hquad : HasDerivAt (fun α : ℝ ↦ -(x ^ 2 + α ^ 2) / 2) (-a) a := by
    refine ((((hasDerivAt_pow 2 a).const_add (x ^ 2)).neg).div_const 2).congr_deriv ?_
    ring
  have hexp : HasDerivAt (fun α : ℝ ↦ x * Real.exp (-(x ^ 2 + α ^ 2) / 2))
      (x * (Real.exp (-(x ^ 2 + a ^ 2) / 2) * (-a))) a :=
    hquad.exp.const_mul x
  have hb0 : HasDerivAt (fun α : ℝ ↦ Real.besselI 0 (α * x))
      (Real.besselI 1 (a * x) * x) a :=
    (hasDerivAt_besselI_zero (a * x)).comp a
      ((hasDerivAt_id' a).mul_const x |>.congr_deriv (one_mul x))
  refine (hexp.mul hb0).congr_deriv ?_
  ring

/-- Partial derivative of the complementary Marcum integral
$\int_0^b x \exp\bigl(-\frac{x^2 + a^2}{2}\bigr) I_0(a x)\,\mathrm{d}x$ with respect to the upper
limit $b$:
$$\frac{\partial}{\partial b}\int_0^b x \exp\bigl(-\tfrac{x^2 + a^2}{2}\bigr) I_0(a x)\,
\mathrm{d}x = b \exp\bigl(-\tfrac{a^2 + b^2}{2}\bigr) I_0(a b).$$ -/
theorem hasDerivAt_intervalIntegral_marcumIntegrand_right (a b : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ ∫ x in (0 : ℝ)..y, x * Real.exp (-(x ^ 2 + a ^ 2) / 2) * Real.besselI 0 (a * x))
      (b * Real.exp (-(a ^ 2 + b ^ 2) / 2) * Real.besselI 0 (a * b))
      b := by
  let f : ℝ → ℝ := fun x ↦ x * Real.exp (-(x ^ 2 + a ^ 2) / 2) * Real.besselI (0 : ℤ) (a * x)
  have hf_cont : Continuous f := by
    dsimp only [f]
    fun_prop
  have h := intervalIntegral.integral_hasDerivAt_right
    (hf_cont.intervalIntegrable 0 b)
    (hf_cont.stronglyMeasurableAtFilter volume (𝓝 b))
    hf_cont.continuousAt
  refine (by simpa [f] using h :
    HasDerivAt
      (fun y : ℝ ↦ ∫ x in (0 : ℝ)..y, x * Real.exp (-(x ^ 2 + a ^ 2) / 2) * Real.besselI 0 (a * x))
      (b * Real.exp (-(b ^ 2 + a ^ 2) / 2) * Real.besselI 0 (a * b))
      b).congr_deriv ?_
  rw [add_comm (b ^ 2) (a ^ 2)]

/-- Partial derivative of the complementary Marcum integral
$\int_0^b x \exp\bigl(-\frac{x^2 + a^2}{2}\bigr) I_0(a x)\,\mathrm{d}x$ with respect to the
noncentrality parameter $a$:
$$\frac{\partial}{\partial a}\int_0^b x \exp\bigl(-\tfrac{x^2 + a^2}{2}\bigr) I_0(a x)\,
\mathrm{d}x = -b \exp\bigl(-\tfrac{a^2 + b^2}{2}\bigr) I_1(a b).$$ -/
theorem hasDerivAt_intervalIntegral_marcumIntegrand_left (a b : ℝ) :
    HasDerivAt
      (fun α : ℝ ↦ ∫ x in (0 : ℝ)..b, x * Real.exp (-(x ^ 2 + α ^ 2) / 2) * Real.besselI 0 (α * x))
      (-b * Real.exp (-(a ^ 2 + b ^ 2) / 2) * Real.besselI 1 (a * b))
      a := by
  let F : ℝ → ℝ → ℝ :=
    fun α x ↦ x * Real.exp (-(x ^ 2 + α ^ 2) / 2) * Real.besselI (0 : ℤ) (α * x)
  have hF_smooth : ContDiff ℝ 1 F.uncurry := by
    have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.2 * Real.exp (-(p.2 ^ 2 + p.1 ^ 2) / 2)) := by
      fun_prop
    have h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ Real.besselI (0 : ℤ) (p.1 * p.2)) :=
      ((Real.contDiff_besselI_int 0).comp (contDiff_fst.mul contDiff_snd)).of_le (by simp)
    exact h1.mul h2
  have hfderiv :
      HasFDerivAt (fun α : ℝ ↦ ∫ x in (0 : ℝ)..b, F α x)
        (∫ x in (0 : ℝ)..b, fderiv ℝ (fun α : ℝ ↦ F α x) a) a :=
    intervalIntegral.hasFDerivAt_integral_of_contDiffOn univ_mem hF_smooth.contDiffOn
  have hderiv :
      HasDerivAt (fun α : ℝ ↦ ∫ x in (0 : ℝ)..b, F α x)
        ((∫ x in (0 : ℝ)..b, fderiv ℝ (fun α : ℝ ↦ F α x) a) 1) a :=
    hfderiv.hasDerivAt
  have hderiv_eq :
      (fun x : ℝ ↦ deriv (fun α : ℝ ↦ F α x) a) =
        fun x : ℝ ↦
          Real.exp (-(x ^ 2 + a ^ 2) / 2) *
            (-a * x * Real.besselI (0 : ℤ) (a * x) +
              x ^ 2 * Real.besselI (1 : ℤ) (a * x)) := by
    ext x
    simpa [F] using (hasDerivAt_marcumIntegrand_param a x).deriv
  have hint_fderiv :
      IntervalIntegrable (fun x : ℝ ↦ fderiv ℝ (fun α : ℝ ↦ F α x) a) volume 0 b := by
    have hcont : Continuous (fun x : ℝ ↦ fderiv ℝ (fun α : ℝ ↦ F α x) a) := by
      have heq :
          (fun x : ℝ ↦ fderiv ℝ (fun α : ℝ ↦ F α x) a) =
            fun x : ℝ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
              (Real.exp (-(x ^ 2 + a ^ 2) / 2) *
                (-a * x * Real.besselI (0 : ℤ) (a * x) +
                  x ^ 2 * Real.besselI (1 : ℤ) (a * x))) := by
        ext x
        simpa [F] using (hasDerivAt_marcumIntegrand_param a x).deriv
      rw [heq]
      fun_prop
    exact hcont.intervalIntegrable 0 b
  have happly :
      (∫ x in (0 : ℝ)..b, fderiv ℝ (fun α : ℝ ↦ F α x) a) 1 =
        ∫ x in (0 : ℝ)..b, deriv (fun α : ℝ ↦ F α x) a := by
    simpa using ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm
      hint_fderiv).symm
  have hftc :
      ∫ x in (0 : ℝ)..b, deriv (fun α : ℝ ↦ F α x) a =
        -b * Real.exp (-(a ^ 2 + b ^ 2) / 2) * Real.besselI 1 (a * b) := by
    have hanti : ∀ x ∈ uIcc (0 : ℝ) b,
        HasDerivAt (fun t : ℝ ↦ -(t * Real.exp (-(t ^ 2 + a ^ 2) / 2) * Real.besselI 1 (a * t)))
          (deriv (fun α : ℝ ↦ F α x) a) x := by
      intro x _
      have hd : deriv (fun α : ℝ ↦ F α x) a =
          -(Real.exp (-(x ^ 2 + a ^ 2) / 2) *
            (a * x * Real.besselI 0 (a * x) - x ^ 2 * Real.besselI 1 (a * x))) := by
        have h1 := congrFun hderiv_eq x
        push_cast at h1
        rw [h1]
        ring
      rw [hd]
      exact (hasDerivAt_marcumIntegrand_antideriv a x).neg
    have hint : IntervalIntegrable (fun x : ℝ ↦ deriv (fun α : ℝ ↦ F α x) a) volume 0 b := by
      have hcont : Continuous (fun x : ℝ ↦ deriv (fun α : ℝ ↦ F α x) a) := by
        rw [hderiv_eq]
        fun_prop
      exact hcont.intervalIntegrable 0 b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti hint, add_comm (b ^ 2) (a ^ 2)]
    ring
  rw [happly, hftc] at hderiv
  simpa [F] using hderiv

private theorem marcumQ1_eq_one_sub_intervalIntegral (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    marcumQ1 a b =
      1 - ∫ x in (0 : ℝ)..b, x * Real.exp (-(x ^ 2 + a ^ 2) / 2) * Real.besselI 0 (a * x) := by
  have hQ_abs : marcumQ1 a b = marcumQ1 |a| b := by
    rcases abs_choice a with h | h
    · rw [h]
    · rw [h, marcumQ1_neg_left]
  have h1 := one_sub_marcumQ1_eq_integral_Ioc (abs_nonneg a) hb
  rw [← hQ_abs, ← intervalIntegral.integral_of_le hb] at h1
  have hfun :
      (fun x : ℝ ↦ x * Real.exp (-(x ^ 2 + |a| ^ 2) / 2) * Real.besselI 0 (|a| * x)) =
        fun x : ℝ ↦ x * Real.exp (-(x ^ 2 + a ^ 2) / 2) * Real.besselI 0 (a * x) := by
    ext x
    rw [sq_abs]
    congr 1
    rcases abs_choice a with h | h
    · rw [h]
    · rw [h, neg_mul]
      have hneg := Real.besselI_int_neg 0 (a * x)
      norm_num at hneg
      exact hneg
  rw [hfun] at h1
  linarith

/-- Partial derivative of the first-order Marcum $Q$-function $Q_1(a, b)$ with respect to its
second argument $b > 0$:
$$\frac{\partial Q_1(a, b)}{\partial b} =
-b \exp\bigl(-\tfrac{a^2 + b^2}{2}\bigr) I_0(a b).$$ -/
theorem hasDerivAt_marcumQ1_right (a : ℝ) {b : ℝ} (hb : 0 < b) :
    HasDerivAt (fun y : ℝ ↦ marcumQ1 a y)
      (-b * Real.exp (-(a ^ 2 + b ^ 2) / 2) * Real.besselI 0 (a * b))
      b := by
  have hev : (fun y : ℝ ↦ marcumQ1 a y) =ᶠ[𝓝 b]
      fun y : ℝ ↦
        1 - ∫ x in (0 : ℝ)..y, x * Real.exp (-(x ^ 2 + a ^ 2) / 2) * Real.besselI 0 (a * x) := by
    filter_upwards [Ioi_mem_nhds hb] with y hy
    exact marcumQ1_eq_one_sub_intervalIntegral a (le_of_lt hy)
  refine
    (((hasDerivAt_intervalIntegral_marcumIntegrand_right a b).const_sub 1).congr_of_eventuallyEq
      hev).congr_deriv ?_
  ring

/-- Partial derivative of the first-order Marcum $Q$-function $Q_1(a, b)$ with respect to its
first argument $a \in \mathbb{R}$ for $b \ge 0$:
$$\frac{\partial Q_1(a, b)}{\partial a} =
b \exp\bigl(-\tfrac{a^2 + b^2}{2}\bigr) I_1(a b).$$ -/
theorem hasDerivAt_marcumQ1_left (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    HasDerivAt (fun α : ℝ ↦ marcumQ1 α b)
      (b * Real.exp (-(a ^ 2 + b ^ 2) / 2) * Real.besselI 1 (a * b))
      a := by
  have hfun : (fun α : ℝ ↦ marcumQ1 α b) =
      fun α : ℝ ↦
        1 - ∫ x in (0 : ℝ)..b, x * Real.exp (-(x ^ 2 + α ^ 2) / 2) * Real.besselI 0 (α * x) :=
    funext fun α ↦ marcumQ1_eq_one_sub_intervalIntegral α hb
  rw [hfun]
  refine ((hasDerivAt_intervalIntegral_marcumIntegrand_left a b).const_sub 1).congr_deriv ?_
  ring

/-- For any $b \ge 0$, the first-order Marcum $Q$-function $a \mapsto Q_1(a, b)$ is continuous on
$\mathbb{R}$. -/
theorem continuous_marcumQ1_left {b : ℝ} (hb : 0 ≤ b) :
    Continuous (fun a : ℝ ↦ marcumQ1 a b) :=
  continuous_iff_continuousAt.mpr fun a ↦ (hasDerivAt_marcumQ1_left a hb).continuousAt

/-- Bivariate chain rule decomposing the derivative of a differentiable function
$P(\tilde{\sigma}^2, |\delta|)$ along a one-parameter curve $\vartheta \mapsto (\sigma(\vartheta),
d(\vartheta))$ into its partial derivatives:
$$\frac{\mathrm{d}}{\mathrm{d}\vartheta} P(\sigma(\vartheta), d(\vartheta)) =
\frac{\partial P}{\partial \tilde{\sigma}^2}\,\frac{\mathrm{d}\sigma}{\mathrm{d}\vartheta} +
\frac{\partial P}{\partial |\delta|}\,\frac{\mathrm{d}d}{\mathrm{d}\vartheta}.$$ -/
theorem hasDerivAt_bivariate_chainRule {P : ℝ × ℝ → ℝ} {σ d : ℝ → ℝ} {σ' d' ϑ₀ : ℝ}
    (hP : DifferentiableAt ℝ P (σ ϑ₀, d ϑ₀))
    (hσ : HasDerivAt σ σ' ϑ₀) (hd : HasDerivAt d d' ϑ₀) :
    HasDerivAt (fun ϑ : ℝ ↦ P (σ ϑ, d ϑ))
      (deriv (fun s : ℝ ↦ P (s, d ϑ₀)) (σ ϑ₀) * σ' +
        deriv (fun y : ℝ ↦ P (σ ϑ₀, y)) (d ϑ₀) * d')
      ϑ₀ := by
  let L := fderiv ℝ P (σ ϑ₀, d ϑ₀)
  have hPL : HasFDerivAt P L (σ ϑ₀, d ϑ₀) := hP.hasFDerivAt
  have h1 : HasDerivAt (fun s : ℝ ↦ P (s, d ϑ₀)) (L (1, 0)) (σ ϑ₀) :=
    hPL.comp_hasDerivAt (σ ϑ₀)
      ((hasDerivAt_id' (σ ϑ₀)).prodMk (hasDerivAt_const (σ ϑ₀) (d ϑ₀)))
  have h2 : HasDerivAt (fun y : ℝ ↦ P (σ ϑ₀, y)) (L (0, 1)) (d ϑ₀) :=
    hPL.comp_hasDerivAt (d ϑ₀)
      ((hasDerivAt_const (d ϑ₀) (σ ϑ₀)).prodMk (hasDerivAt_id' (d ϑ₀)))
  have hcomp : HasDerivAt (fun ϑ : ℝ ↦ P (σ ϑ, d ϑ)) (L (σ', d')) ϑ₀ :=
    hPL.comp_hasDerivAt ϑ₀ (hσ.prodMk hd)
  refine hcomp.congr_deriv ?_
  have hdecomp : ((σ', d') : ℝ × ℝ) = σ' • ((1 : ℝ), (0 : ℝ)) + d' • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [h1.deriv, h2.deriv, hdecomp, map_add, map_smul, map_smul]
  simp [mul_comm]

end AppendixAInnerDerivatives

/-! ### 2. Integrand partial derivatives and Leibniz differentiation under the integral sign -/

section IntegrandDerivativesAndLeibniz

/-- Partial derivative of the common intra-block Rician density
$f_b(r_b; \tilde{\sigma}^2, |\delta|)$ with respect to $|\delta|$:
$$\frac{\partial f_b(r_b; \tilde{\sigma}^2, |\delta|)}{\partial |\delta|} =
f_b(r_b; \tilde{\sigma}^2, |\delta|)\left[-\frac{2|\delta|}{\tilde{\sigma}^2\mu_b^2} +
\frac{2 r_b}{\tilde{\sigma}^2\mu_b^2}\,\frac{I_1(u)}{I_0(u)}\right],$$
where $u = \frac{2 r_b |\delta|}{\tilde{\sigma}^2\mu_b^2}$. -/
theorem hasDerivAt_blockCommonEnvelopePDF_absDelta {σTildeSq μb : ℝ}
    (hσ : σTildeSq ≠ 0) (hμ : μb ≠ 0) (absDelta rb : ℝ) :
    let u := 2 * rb * absDelta / (σTildeSq * μb ^ 2)
    HasDerivAt (fun d : ℝ ↦ blockCommonEnvelopePDF σTildeSq μb d rb)
      (blockCommonEnvelopePDF σTildeSq μb absDelta rb *
        (-(2 * absDelta / (σTildeSq * μb ^ 2)) +
          2 * rb / (σTildeSq * μb ^ 2) * (Real.besselI 1 u / Real.besselI 0 u)))
      absDelta := by
  intro u
  have hc : σTildeSq * μb ^ 2 ≠ 0 := mul_ne_zero hσ (pow_ne_zero 2 hμ)
  have hfun :
      (fun d : ℝ ↦ blockCommonEnvelopePDF σTildeSq μb d rb) =
        fun d : ℝ ↦
          2 * rb / (σTildeSq * μb ^ 2) *
            Real.exp (-(rb ^ 2 + d ^ 2) / (σTildeSq * μb ^ 2)) *
            Real.besselI 0 (2 * rb * d / (σTildeSq * μb ^ 2)) :=
    funext fun d ↦ blockCommonEnvelopePDF_def σTildeSq μb d rb
  rw [hfun, blockCommonEnvelopePDF_def]
  have hquad : HasDerivAt (fun d : ℝ ↦ -(rb ^ 2 + d ^ 2) / (σTildeSq * μb ^ 2))
      (-(2 * absDelta / (σTildeSq * μb ^ 2))) absDelta := by
    refine ((((hasDerivAt_pow 2 absDelta).const_add (rb ^ 2)).neg).div_const
      (σTildeSq * μb ^ 2)).congr_deriv ?_
    ring
  have hexp :
      HasDerivAt
        (fun d : ℝ ↦
          2 * rb / (σTildeSq * μb ^ 2) * Real.exp (-(rb ^ 2 + d ^ 2) / (σTildeSq * μb ^ 2)))
        (2 * rb / (σTildeSq * μb ^ 2) *
          (Real.exp (-(rb ^ 2 + absDelta ^ 2) / (σTildeSq * μb ^ 2)) *
            (-(2 * absDelta / (σTildeSq * μb ^ 2)))))
        absDelta :=
    hquad.exp.const_mul (2 * rb / (σTildeSq * μb ^ 2))
  have hlin : HasDerivAt (fun d : ℝ ↦ 2 * rb * d / (σTildeSq * μb ^ 2))
      (2 * rb / (σTildeSq * μb ^ 2)) absDelta := by
    refine (((hasDerivAt_id' absDelta).const_mul (2 * rb)).div_const
      (σTildeSq * μb ^ 2)).congr_deriv ?_
    ring
  have hb0 : HasDerivAt (fun d : ℝ ↦ Real.besselI 0 (2 * rb * d / (σTildeSq * μb ^ 2)))
      (Real.besselI 1 u * (2 * rb / (σTildeSq * μb ^ 2))) absDelta :=
    (hasDerivAt_besselI_zero u).comp absDelta hlin
  have hI0 : Real.besselI 0 u ≠ 0 := (Real.besselI_zero_left_pos u).ne'
  refine (hexp.mul hb0).congr_deriv ?_
  change _ =
    2 * rb / (σTildeSq * μb ^ 2) *
        Real.exp (-(rb ^ 2 + absDelta ^ 2) / (σTildeSq * μb ^ 2)) *
        Real.besselI 0 u *
      (-(2 * absDelta / (σTildeSq * μb ^ 2)) +
        2 * rb / (σTildeSq * μb ^ 2) * (Real.besselI 1 u / Real.besselI 0 u))
  change
    2 * rb / (σTildeSq * μb ^ 2) *
        (Real.exp (-(rb ^ 2 + absDelta ^ 2) / (σTildeSq * μb ^ 2)) *
          -(2 * absDelta / (σTildeSq * μb ^ 2))) *
        Real.besselI 0 u +
      2 * rb / (σTildeSq * μb ^ 2) *
        Real.exp (-(rb ^ 2 + absDelta ^ 2) / (σTildeSq * μb ^ 2)) *
        (Real.besselI 1 u * (2 * rb / (σTildeSq * μb ^ 2))) = _
  field_simp [hc, hI0]

/-- Counterexample confirming that replacing $-\frac{2|\delta|}{\tilde{\sigma}^2\mu_b^2}$ by
$+\frac{2|\delta|}{\tilde{\sigma}^2\mu_b^2}$ in the partial derivative of
$f_b(r_b; \tilde{\sigma}^2, |\delta|)$ with respect to $|\delta|$ yields a false derivative on the
physical BDMA domain $\tilde{\sigma}^2 = 1 > 0, \mu_b = 1/2 \in (0, 1), r_b = 1 > 0,
|\delta| = 1 > 0$. -/
theorem blockCommonEnvelopePDF_absDelta_plus_sign_counterexample :
    ¬ HasDerivAt (fun d : ℝ ↦ blockCommonEnvelopePDF 1 (1 / 2) d 1)
      (blockCommonEnvelopePDF 1 (1 / 2) 1 1 *
        (2 * (1 : ℝ) / (1 * (1 / 2 : ℝ) ^ 2) +
          2 * (1 : ℝ) / (1 * (1 / 2 : ℝ) ^ 2) *
            (Real.besselI 1 (2 * 1 * 1 / (1 * (1 / 2 : ℝ) ^ 2)) /
              Real.besselI 0 (2 * 1 * 1 / (1 * (1 / 2 : ℝ) ^ 2)))))
      1 := by
  intro hplus
  have htrue :=
    hasDerivAt_blockCommonEnvelopePDF_absDelta one_ne_zero (by norm_num : (1 / 2 : ℝ) ≠ 0) 1 1
  have heq := htrue.unique hplus
  have hpdf_pos : 0 < blockCommonEnvelopePDF 1 (1 / 2) 1 1 := by
    rw [blockCommonEnvelopePDF_def]
    have hI0 : 0 < Real.besselI 0 (2 * 1 * 1 / (1 * (1 / 2 : ℝ) ^ 2)) :=
      Real.besselI_zero_left_pos _
    positivity
  have hfactor := mul_left_cancel₀ hpdf_pos.ne' heq
  linarith

/-- Closed-form partial derivative of the common intra-block Rician density
$f_b(r_b; \tilde{\sigma}^2, |\delta|)$ with respect to $\tilde{\sigma}^2$:
$$\frac{\partial f_b(r_b; \tilde{\sigma}^2, |\delta|)}{\partial \tilde{\sigma}^2} =
f_b(r_b; \tilde{\sigma}^2, |\delta|)\left[-\frac{1}{\tilde{\sigma}^2} +
\frac{r_b^2 + |\delta|^2}{(\tilde{\sigma}^2)^2\mu_b^2} -
\frac{2 r_b |\delta|}{(\tilde{\sigma}^2)^2\mu_b^2}\,\frac{I_1(u)}{I_0(u)}\right],$$
where $u = \frac{2 r_b |\delta|}{\tilde{\sigma}^2\mu_b^2}$. -/
def blockCommonEnvelopePDFDerivSigma (σTildeSq μb absDelta rb : ℝ) : ℝ :=
  let u := 2 * rb * absDelta / (σTildeSq * μb ^ 2)
  blockCommonEnvelopePDF σTildeSq μb absDelta rb *
    (-1 / σTildeSq + (rb ^ 2 + absDelta ^ 2) / (σTildeSq ^ 2 * μb ^ 2) -
      2 * rb * absDelta / (σTildeSq ^ 2 * μb ^ 2) * (Real.besselI 1 u / Real.besselI 0 u))

/-- Unfolds `blockCommonEnvelopePDFDerivSigma` to its closed-form expression. -/
theorem blockCommonEnvelopePDFDerivSigma_def (σTildeSq μb absDelta rb : ℝ) :
    blockCommonEnvelopePDFDerivSigma σTildeSq μb absDelta rb =
      let u := 2 * rb * absDelta / (σTildeSq * μb ^ 2)
      blockCommonEnvelopePDF σTildeSq μb absDelta rb *
        (-1 / σTildeSq + (rb ^ 2 + absDelta ^ 2) / (σTildeSq ^ 2 * μb ^ 2) -
          2 * rb * absDelta / (σTildeSq ^ 2 * μb ^ 2) *
            (Real.besselI 1 u / Real.besselI 0 u)) := by rfl

/-- Combines the Appendix A inner derivative identities `hasDerivAt_inv_sigmaTildeSq`,
`hasDerivAt_exp_neg_div_sigmaTildeSq`, and `hasDerivAt_besselI_zero_div_sigmaTildeSq` to prove the
partial derivative of $f_b(r_b; \tilde{\sigma}^2, |\delta|)$ with respect to
$\tilde{\sigma}^2 \ne 0$. -/
theorem hasDerivAt_blockCommonEnvelopePDF_sigmaTildeSq {σTildeSq μb : ℝ}
    (hσ : σTildeSq ≠ 0) (hμ : μb ≠ 0) (absDelta rb : ℝ) :
    HasDerivAt (fun s : ℝ ↦ blockCommonEnvelopePDF s μb absDelta rb)
      (blockCommonEnvelopePDFDerivSigma σTildeSq μb absDelta rb) σTildeSq := by
  have hμ2 : μb ^ 2 ≠ 0 := pow_ne_zero 2 hμ
  have hfun : (fun s : ℝ ↦ blockCommonEnvelopePDF s μb absDelta rb) =
      fun s : ℝ ↦
        (2 * rb / μb ^ 2 * (1 / s)) *
          Real.exp (-((rb ^ 2 + absDelta ^ 2) / μb ^ 2) / s) *
          Real.besselI 0 ((2 * rb * absDelta / μb ^ 2) / s) := by
    ext s
    rw [blockCommonEnvelopePDF_def]
    ring_nf
  rw [hfun, blockCommonEnvelopePDFDerivSigma_def, blockCommonEnvelopePDF_def]
  have h1 := (hasDerivAt_inv_sigmaTildeSq hσ).const_mul (2 * rb / μb ^ 2)
  have h2 := hasDerivAt_exp_neg_div_sigmaTildeSq ((rb ^ 2 + absDelta ^ 2) / μb ^ 2) hσ
  have h3 := hasDerivAt_besselI_zero_div_sigmaTildeSq (2 * rb * absDelta / μb ^ 2) hσ
  set u := 2 * rb * absDelta / (σTildeSq * μb ^ 2)
  have hu : (2 * rb * absDelta / μb ^ 2) / σTildeSq = u := by
    dsimp only [u]; ring
  have hexp_arg : -((rb ^ 2 + absDelta ^ 2) / μb ^ 2) / σTildeSq =
      -(rb ^ 2 + absDelta ^ 2) / (σTildeSq * μb ^ 2) := by
    ring
  have hI0 : Real.besselI 0 u ≠ 0 := (Real.besselI_zero_left_pos u).ne'
  refine ((h1.mul h2).mul h3).congr_deriv ?_
  dsimp only [Pi.mul_apply]
  rw [hu, hexp_arg]
  field_simp [hσ, hμ2, hI0]
  ring

/-- Closed-form partial derivative of the block Marcum $Q_1$ term
$Q_1\bigl(\kappa_b(\tilde{\sigma}^2) r_b,\, \kappa_b(\tilde{\sigma}^2)\sqrt{\gamma_{\mathrm{th}}}
\bigr)$ with respect to $\tilde{\sigma}^2$:
$$\frac{\partial}{\partial \tilde{\sigma}^2} Q_1(a(\tilde{\sigma}^2), b(\tilde{\sigma}^2)) =
\frac{b}{2\tilde{\sigma}^2}\exp\bigl(-\tfrac{a^2 + b^2}{2}\bigr)
\bigl(b I_0(a b) - a I_1(a b)\bigr).$$ -/
def marcumQ1BlockDerivSigma (σTildeSq μb γth rb : ℝ) : ℝ :=
  let a := marcumScale σTildeSq μb * rb
  let b := Real.sqrt (2 * γth / (σTildeSq * (1 - μb ^ 2)))
  b / (2 * σTildeSq) * Real.exp (-(a ^ 2 + b ^ 2) / 2) *
    (b * Real.besselI 0 (a * b) - a * Real.besselI 1 (a * b))

/-- Unfolds `marcumQ1BlockDerivSigma` to its closed-form expression. -/
theorem marcumQ1BlockDerivSigma_def (σTildeSq μb γth rb : ℝ) :
    marcumQ1BlockDerivSigma σTildeSq μb γth rb =
      let a := marcumScale σTildeSq μb * rb
      let b := Real.sqrt (2 * γth / (σTildeSq * (1 - μb ^ 2)))
      b / (2 * σTildeSq) * Real.exp (-(a ^ 2 + b ^ 2) / 2) *
        (b * Real.besselI 0 (a * b) - a * Real.besselI 1 (a * b)) := by rfl

/-- The first-order Marcum $Q$-function $(a, b) \mapsto Q_1(a, b)$ is jointly differentiable on
$\mathbb{R} \times (0, \infty)$. -/
theorem differentiableAt_marcumQ1 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ marcumQ1 p.1 p.2) (a, b) := by
  let H : ℝ × ℝ → ℝ → ℝ :=
    fun p t ↦ (p.2 * t) * Real.exp (-((p.2 * t) ^ 2 + p.1 ^ 2) / 2) *
      Real.besselI (0 : ℤ) (p.1 * (p.2 * t))
  have hH_smooth : ContDiff ℝ 1 H.uncurry := by
    have h1 : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦
        (q.1.2 * q.2) * Real.exp (-((q.1.2 * q.2) ^ 2 + q.1.1 ^ 2) / 2)) := by
      fun_prop
    have h2 : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦
        Real.besselI (0 : ℤ) (q.1.1 * (q.1.2 * q.2))) :=
      ((Real.contDiff_besselI_int 0).comp
        (contDiff_fst.fst.mul (contDiff_fst.snd.mul contDiff_snd))).of_le (by simp)
    exact h1.mul h2
  have hInt_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..1, H p t) (a, b) :=
    (intervalIntegral.hasFDerivAt_integral_of_contDiffOn univ_mem
      hH_smooth.contDiffOn).differentiableAt
  have hG_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ 1 - p.2 * ∫ t in (0 : ℝ)..1, H p t) (a, b) :=
    (differentiableAt_const (1 : ℝ)).sub (differentiableAt_snd.mul hInt_diff)
  refine hG_diff.congr_of_eventuallyEq ?_
  filter_upwards [prod_mem_nhds univ_mem (Ioi_mem_nhds hb)] with ⟨α, β⟩ hβ
  have hβ0 : 0 ≤ β := (mem_Ioi.mp hβ.2).le
  rw [marcumQ1_eq_one_sub_intervalIntegral α hβ0]
  dsimp only [H]
  simp only [Int.cast_zero]
  have hcomp := intervalIntegral.smul_integral_comp_mul_left
    (fun x : ℝ ↦ x * Real.exp (-(x ^ 2 + α ^ 2) / 2) * Real.besselI 0 (α * x)) β
    (a := 0) (b := 1)
  rw [mul_zero, mul_one, smul_eq_mul] at hcomp
  exact congrArg (1 - ·) hcomp.symm

/-- Combines `hasDerivAt_marcumArg_sigmaTildeSq`, `hasDerivAt_marcumQ1_left`, and
`hasDerivAt_marcumQ1_right` to prove the partial derivative of
$Q_1\bigl(\kappa_b(\tilde{\sigma}^2) r_b, \sqrt{2\gamma_{\mathrm{th}} / (\tilde{\sigma}^2(1 -
\mu_b^2))}\bigr)$ with respect to $\tilde{\sigma}^2 > 0$. -/
theorem hasDerivAt_marcumQ1_block_sigmaTildeSq {σTildeSq μb γth rb : ℝ}
    (hσ : 0 < σTildeSq) (hμ : |μb| < 1) (hγ : 0 < γth) :
    HasDerivAt
      (fun s : ℝ ↦
        marcumQ1 (marcumScale s μb * rb) (Real.sqrt (2 * γth / (s * (1 - μb ^ 2)))))
      (marcumQ1BlockDerivSigma σTildeSq μb γth rb) σTildeSq := by
  have h1μ : 0 < 1 - μb ^ 2 := by
    rw [sub_pos, ← sq_abs]
    nlinarith [abs_nonneg μb]
  let a : ℝ → ℝ := fun s ↦ marcumScale s μb * rb
  let b : ℝ → ℝ := fun s ↦ Real.sqrt (2 * γth / (s * (1 - μb ^ 2)))
  have ha_eq : ∀ s, a s = Real.sqrt ((2 / (1 - μb ^ 2)) / s) * rb := by
    intro s; dsimp only [a]; rw [marcumScale_def, div_div, mul_comm s (1 - μb ^ 2)]
  have hb_eq : ∀ s, b s = Real.sqrt ((2 * γth / (1 - μb ^ 2)) / s) := by
    intro s; dsimp only [b]; rw [div_div, mul_comm s (1 - μb ^ 2)]
  have ha_deriv : HasDerivAt a (-a σTildeSq / (2 * σTildeSq)) σTildeSq := by
    have h := (hasDerivAt_marcumArg_sigmaTildeSq (div_pos two_pos h1μ).le hσ).mul_const rb
    rw [← funext ha_eq] at h
    refine h.congr_deriv ?_
    rw [ha_eq σTildeSq]
    ring
  have hb_deriv : HasDerivAt b (-b σTildeSq / (2 * σTildeSq)) σTildeSq := by
    have h := hasDerivAt_marcumArg_sigmaTildeSq (div_pos (mul_pos two_pos hγ) h1μ).le hσ
    rw [← funext hb_eq] at h
    refine h.congr_deriv ?_
    rw [hb_eq σTildeSq]
  have hb_pos : 0 < b σTildeSq :=
    Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hγ) (mul_pos hσ h1μ))
  have hchain := hasDerivAt_bivariate_chainRule
    (differentiableAt_marcumQ1 (a σTildeSq) hb_pos) ha_deriv hb_deriv
  rw [(hasDerivAt_marcumQ1_left (a σTildeSq) hb_pos.le).deriv,
    (hasDerivAt_marcumQ1_right (a σTildeSq) hb_pos).deriv] at hchain
  refine hchain.congr_deriv ?_
  rw [marcumQ1BlockDerivSigma_def]
  dsimp only [a, b]
  ring

/-- Closed-form partial derivative of the single-block outage integrand
$f_b(r_b; \tilde{\sigma}^2, |\delta|)\bigl[1 - Q_1(a(\tilde{\sigma}^2), b(\tilde{\sigma}^2))
\bigr]^{L_b}$ with respect to $\tilde{\sigma}^2$ (Appendix A, Eq. (31)). -/
def blockOutageIntegrandDerivSigma (Lb : ℕ) (σTildeSq μb absDelta γth rb : ℝ) : ℝ :=
  let a := marcumScale σTildeSq μb * rb
  let b := Real.sqrt (2 * γth / (σTildeSq * (1 - μb ^ 2)))
  blockCommonEnvelopePDFDerivSigma σTildeSq μb absDelta rb * (1 - marcumQ1 a b) ^ Lb -
    blockCommonEnvelopePDF σTildeSq μb absDelta rb *
      ((Lb : ℝ) * (1 - marcumQ1 a b) ^ (Lb - 1) *
        marcumQ1BlockDerivSigma σTildeSq μb γth rb)

/-- Unfolds `blockOutageIntegrandDerivSigma` to its two-term product-rule formula. -/
theorem blockOutageIntegrandDerivSigma_def (Lb : ℕ) (σTildeSq μb absDelta γth rb : ℝ) :
    blockOutageIntegrandDerivSigma Lb σTildeSq μb absDelta γth rb =
      let a := marcumScale σTildeSq μb * rb
      let b := Real.sqrt (2 * γth / (σTildeSq * (1 - μb ^ 2)))
      blockCommonEnvelopePDFDerivSigma σTildeSq μb absDelta rb * (1 - marcumQ1 a b) ^ Lb -
        blockCommonEnvelopePDF σTildeSq μb absDelta rb *
          ((Lb : ℝ) * (1 - marcumQ1 a b) ^ (Lb - 1) *
            marcumQ1BlockDerivSigma σTildeSq μb γth rb) := by rfl

/-- Partial derivative of the single-block outage integrand with respect to $\tilde{\sigma}^2 > 0$
(Appendix A, Eq. (31)). -/
theorem hasDerivAt_blockOutageIntegrand_sigmaTildeSq (Lb : ℕ) {σTildeSq μb absDelta γth rb : ℝ}
    (hσ : 0 < σTildeSq) (hμ₀ : μb ≠ 0) (hμ : |μb| < 1) (hγ : 0 < γth) :
    HasDerivAt
      (fun s : ℝ ↦
        blockCommonEnvelopePDF s μb absDelta rb *
          (1 - marcumQ1 (marcumScale s μb * rb)
            (Real.sqrt (2 * γth / (s * (1 - μb ^ 2))))) ^ Lb)
      (blockOutageIntegrandDerivSigma Lb σTildeSq μb absDelta γth rb) σTildeSq := by
  have hpdf := hasDerivAt_blockCommonEnvelopePDF_sigmaTildeSq hσ.ne' hμ₀ absDelta rb
  have hQ := ((hasDerivAt_marcumQ1_block_sigmaTildeSq (rb := rb) hσ hμ hγ).const_sub 1).pow Lb
  refine (hpdf.mul hQ).congr_deriv ?_
  dsimp only [Pi.pow_apply]
  rw [blockOutageIntegrandDerivSigma_def]
  ring

/-- Closed-form partial derivative of the single-block outage integrand
$f_b(r_b; \tilde{\sigma}^2, |\delta|)\bigl[1 - Q_1(a, b)\bigr]^{L_b}$ with respect to $|\delta|$
(Appendix A, Eq. (32), `\label{eq:A_dPout_ddelta}`). -/
def blockOutageIntegrandDerivDelta (Lb : ℕ) (σTildeSq μb absDelta γth rb : ℝ) : ℝ :=
  let u := 2 * rb * absDelta / (σTildeSq * μb ^ 2)
  let a := marcumScale σTildeSq μb * rb
  let b := Real.sqrt (2 * γth / (σTildeSq * (1 - μb ^ 2)))
  blockCommonEnvelopePDF σTildeSq μb absDelta rb *
    (-(2 * absDelta / (σTildeSq * μb ^ 2)) +
      2 * rb / (σTildeSq * μb ^ 2) * (Real.besselI 1 u / Real.besselI 0 u)) *
    (1 - marcumQ1 a b) ^ Lb

/-- Unfolds `blockOutageIntegrandDerivDelta` to its closed-form expression. -/
theorem blockOutageIntegrandDerivDelta_def (Lb : ℕ) (σTildeSq μb absDelta γth rb : ℝ) :
    blockOutageIntegrandDerivDelta Lb σTildeSq μb absDelta γth rb =
      let u := 2 * rb * absDelta / (σTildeSq * μb ^ 2)
      let a := marcumScale σTildeSq μb * rb
      let b := Real.sqrt (2 * γth / (σTildeSq * (1 - μb ^ 2)))
      blockCommonEnvelopePDF σTildeSq μb absDelta rb *
        (-(2 * absDelta / (σTildeSq * μb ^ 2)) +
          2 * rb / (σTildeSq * μb ^ 2) * (Real.besselI 1 u / Real.besselI 0 u)) *
        (1 - marcumQ1 a b) ^ Lb := by rfl

/-- Partial derivative of the single-block outage integrand with respect to $|\delta|$ (Appendix A,
Eq. (32), `\label{eq:A_dPout_ddelta}`). -/
theorem hasDerivAt_blockOutageIntegrand_absDelta (Lb : ℕ) {σTildeSq μb : ℝ}
    (hσ : σTildeSq ≠ 0) (hμ₀ : μb ≠ 0) (absDelta γth rb : ℝ) :
    HasDerivAt
      (fun d : ℝ ↦
        blockCommonEnvelopePDF σTildeSq μb d rb *
          (1 - marcumQ1 (marcumScale σTildeSq μb * rb)
            (Real.sqrt (2 * γth / (σTildeSq * (1 - μb ^ 2))))) ^ Lb)
      (blockOutageIntegrandDerivDelta Lb σTildeSq μb absDelta γth rb) absDelta := by
  rw [blockOutageIntegrandDerivDelta_def]
  exact (hasDerivAt_blockCommonEnvelopePDF_absDelta hσ hμ₀ absDelta rb).mul_const _

end IntegrandDerivativesAndLeibniz

end Papers.arxiv_2605_22053
