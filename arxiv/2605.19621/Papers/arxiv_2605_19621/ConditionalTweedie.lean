module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni S. Alberti, Damiana Lazzaro,
   Serena Morigi, Matteo Santacesaria, Shibo Wang, "Diffusion Graph Posterior Sampling for
   Nonlinear Inverse Problems with Application to Electrical Impedance Tomography",
   arXiv:2605.19621 (v1), https://arxiv.org/abs/2605.19621v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PaperLib.Statistics.Bayesian.NaiveBayes
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.Gradient

/-!
# Isotropic Gaussian Kernel Calculus, Conditional Tweedie Formula, and Regularized Posterior Mean

This module formalizes the isotropic Gaussian transition density calculus, Appendix Lemma 1
(Conditional Tweedie's formula), the regularized diffusion-space posterior score decomposition,
and Section 4 Proposition 1 (Regularized Conditional Posterior Mean) from Alberti, Lazzaro,
Morigi, Santacesaria, and Wang (`arXiv:2605.19621v1`).

## Main declarations

- `Papers.arxiv_2605_19621.isoGaussianPDF`: isotropic $N$-dimensional Gaussian transition
  density $\mathcal{N}(x \mid \mu, \sigma^2 I_N)$ built on
  `ProbabilityTheory.diagonalGaussianPDFReal`.
- `Papers.arxiv_2605_19621.isoGaussianPDF_pos`,
  `Papers.arxiv_2605_19621.isoGaussianPDF_eq_exp`,
  `Papers.arxiv_2605_19621.integral_isoGaussianPDF_eq_one`,
  `Papers.arxiv_2605_19621.gradient_isoGaussianPDF`,
  `Papers.arxiv_2605_19621.gradient_log_isoGaussianPDF`: positivity, closed-form exponential
  formula, unit Lebesgue integral, and exact Fréchet/gradient score calculus for
  `isoGaussianPDF`.
- `Papers.arxiv_2605_19621.condMarginalPDF`, `Papers.arxiv_2605_19621.condPosteriorMean`,
  `Papers.arxiv_2605_19621.conditional_tweedie_formula`: forward Gaussian channel marginal
  density $p_t(x_t \mid y)$, conditional posterior expectation $\mathbb{E}[x_0 \mid x_t, y]$, and
  Appendix Lemma 1 proved via dominated differentiation under the Bochner integral.
- `Papers.arxiv_2605_19621.regPosteriorPDF`,
  `Papers.arxiv_2605_19621.gradient_log_regPosteriorPDF`,
  `Papers.arxiv_2605_19621.regularized_conditional_posterior_mean`: regularized diffusion-space
  posterior factorization `\eqref{eq:preg}`, additive posterior score decomposition
  `\eqref{eq:posterior_scoredps1}`, and Proposition 1 (`\label{pro:cpm}`, `\eqref{eq:Ec}`).

## Source correspondence

From `arxiv.tex`:

- Appendix Lemma 1 (`arxiv.tex:1425-1452`): `isoGaussianPDF`, `condMarginalPDF`,
  `condPosteriorMean`, `gradient_log_isoGaussianPDF`, `conditional_tweedie_formula`.
- `\label{eq:preg}` (`arxiv.tex:405`): `regPosteriorPDF`.
- `\label{eq:posterior_scoredps1}` (`arxiv.tex:411`): `gradient_log_regPosteriorPDF`.
- Proposition 1 (`\label{pro:cpm}`, `arxiv.tex:441-448`, proof `1455-1470`):
  `regularized_conditional_posterior_mean`,
  `regularized_conditional_posterior_mean_of_prior_marginal`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory InnerProductSpace
open scoped NNReal Topology

namespace Papers.arxiv_2605_19621

/-! ### 1. Isotropic Multivariate Gaussian Transition Density -/

section IsotropicGaussian

variable {N : ℕ}

/-- Isotropic $N$-dimensional Gaussian transition density
$\mathcal{N}(x \mid \mu, \sigma^2 I_N) = (2\pi\sigma^2)^{-N/2}
\exp(-\|x - \mu\|_2^2 / (2\sigma^2))$ built on
`ProbabilityTheory.diagonalGaussianPDFReal`. -/
noncomputable def isoGaussianPDF (μ : EuclideanSpace ℝ (Fin N)) (σSq : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ProbabilityTheory.diagonalGaussianPDFReal (fun i ↦ μ i) (fun _ ↦ Real.toNNReal σSq)
    (fun i ↦ x i)

lemma isoGaussianPDF_def (μ : EuclideanSpace ℝ (Fin N)) (σSq : ℝ) :
    isoGaussianPDF μ σSq =
      fun x ↦ ProbabilityTheory.diagonalGaussianPDFReal (fun i ↦ μ i)
        (fun _ ↦ Real.toNNReal σSq) (fun i ↦ x i) := rfl

@[simp, grind =]
lemma isoGaussianPDF_apply (μ : EuclideanSpace ℝ (Fin N)) (σSq : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    isoGaussianPDF μ σSq x =
      ProbabilityTheory.diagonalGaussianPDFReal (fun i ↦ μ i) (fun _ ↦ Real.toNNReal σSq)
        (fun i ↦ x i) := rfl

/-- The isotropic Gaussian density is everywhere nonnegative. -/
lemma isoGaussianPDF_nonneg (μ : EuclideanSpace ℝ (Fin N)) (σSq : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    0 ≤ isoGaussianPDF μ σSq x :=
  ProbabilityTheory.diagonalGaussianPDFReal_nonneg _ _ _

/-- When $\sigma^2 > 0$, the isotropic Gaussian density is strictly positive everywhere. -/
lemma isoGaussianPDF_pos {σSq : ℝ} (hσ : 0 < σSq) (μ x : EuclideanSpace ℝ (Fin N)) :
    0 < isoGaussianPDF μ σSq x :=
  ProbabilityTheory.diagonalGaussianPDFReal_pos _
    (fun _ ↦ (Real.toNNReal_pos.mpr hσ).ne') _

/-- Closed-form exponential representation of `isoGaussianPDF` when $\sigma^2 > 0$:
$\mathcal{N}(x \mid \mu, \sigma^2 I_N) = (2\pi\sigma^2)^{-N/2}
\exp(-\|x - \mu\|_2^2 / (2\sigma^2))$. -/
theorem isoGaussianPDF_eq_exp {σSq : ℝ} (hσ : 0 < σSq) (μ x : EuclideanSpace ℝ (Fin N)) :
    isoGaussianPDF μ σSq x =
      ((√(2 * Real.pi * σSq))⁻¹) ^ N * Real.exp (-‖x - μ‖ ^ 2 / (2 * σSq)) := by
  rw [isoGaussianPDF_apply, ProbabilityTheory.diagonalGaussianPDFReal_eq_prod_exp]
  simp only [Real.coe_toNNReal σSq hσ.le, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 2
  rw [neg_div, ← Finset.sum_div, neg_inj]
  congr 1
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  rfl

/-- Uniform upper bound $\mathcal{N}(x \mid \mu, \sigma^2 I_N) \le (2\pi\sigma^2)^{-N/2}$ when
$\sigma^2 > 0$. -/
lemma isoGaussianPDF_le_const {σSq : ℝ} (hσ : 0 < σSq) (μ x : EuclideanSpace ℝ (Fin N)) :
    isoGaussianPDF μ σSq x ≤ ((√(2 * Real.pi * σSq))⁻¹) ^ N := by
  rw [isoGaussianPDF_eq_exp hσ]
  have hexp : Real.exp (-‖x - μ‖ ^ 2 / (2 * σSq)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hc : 0 ≤ ((√(2 * Real.pi * σSq))⁻¹) ^ N := by positivity
  nlinarith

/-- Unit Lebesgue integral $\int_{\mathbb{R}^N} \mathcal{N}(x \mid \mu, \sigma^2 I_N)\,dx = 1$
when $\sigma^2 > 0$. -/
theorem integral_isoGaussianPDF_eq_one {σSq : ℝ} (hσ : 0 < σSq) (μ : EuclideanSpace ℝ (Fin N)) :
    ∫ x : EuclideanSpace ℝ (Fin N), isoGaussianPDF μ σSq x = 1 := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin N → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin N)
  exact (hmp.integral_comp'
    (ProbabilityTheory.diagonalGaussianPDFReal (fun i ↦ μ i) (fun _ ↦ Real.toNNReal σSq))).trans
    (ProbabilityTheory.integral_diagonalGaussianPDFReal_fin_eq_one _
      fun _ ↦ (Real.toNNReal_pos.mpr hσ).ne')

/-- Continuity of `isoGaussianPDF μ σSq` in the mean $\mu$ when $\sigma^2 > 0$. -/
private lemma continuous_isoGaussianPDF_mean {σSq : ℝ} (hσ : 0 < σSq)
    (x : EuclideanSpace ℝ (Fin N)) :
    Continuous (fun μ : EuclideanSpace ℝ (Fin N) ↦ isoGaussianPDF μ σSq x) := by
  have heq : (fun μ : EuclideanSpace ℝ (Fin N) ↦ isoGaussianPDF μ σSq x) =
      fun μ ↦ ((√(2 * Real.pi * σSq))⁻¹) ^ N * Real.exp (-‖x - μ‖ ^ 2 / (2 * σSq)) :=
    funext fun μ ↦ isoGaussianPDF_eq_exp hσ μ x
  rw [heq]
  fun_prop

/-! ### 2. Fréchet Derivative, Gradient, and Score of `isoGaussianPDF` -/

/-- Exact Fréchet derivative of $x \mapsto \mathcal{N}(x \mid \mu, \sigma^2 I_N)$ for
$\sigma^2 > 0$:
$D_x \mathcal{N}(x \mid \mu, \sigma^2 I_N) =
\sigma^{-2}\mathcal{N}(x \mid \mu, \sigma^2 I_N)\,\langle \mu - x, \cdot \rangle$. -/
theorem hasFDerivAt_isoGaussianPDF {σSq : ℝ} (hσ : 0 < σSq)
    (μ x : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (fun z ↦ isoGaussianPDF μ σSq z)
      ((isoGaussianPDF μ σSq x * σSq⁻¹) • innerSL ℝ (μ - x)) x := by
  set cN : ℝ := ((√(2 * Real.pi * σSq))⁻¹) ^ N
  have heq : (fun z ↦ isoGaussianPDF μ σSq z) =
      fun z ↦ cN * Real.exp (-‖z - μ‖ ^ 2 / (2 * σSq)) :=
    funext fun z ↦ isoGaussianPDF_eq_exp hσ μ z
  rw [heq]
  have hnorm : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z - μ‖ ^ 2)
      (2 • innerSL ℝ (x - μ)) x :=
    TauCeti.hasFDerivAt_norm_sq_sub μ x
  have hquad : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) ↦ -‖z - μ‖ ^ 2 / (2 * σSq))
      ((-(2 * σSq)⁻¹) • (2 • innerSL ℝ (x - μ))) x := by
    have h1 := hnorm.const_mul (-(2 * σSq)⁻¹)
    convert h1 using 1
    ext z
    ring
  have hexp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) ↦
      Real.exp (-‖z - μ‖ ^ 2 / (2 * σSq)))
      (Real.exp (-‖x - μ‖ ^ 2 / (2 * σSq)) •
        ((-(2 * σSq)⁻¹) • (2 • innerSL ℝ (x - μ)))) x :=
    hquad.exp
  have hfull := hexp.const_mul cN
  convert hfull using 1
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
    isoGaussianPDF_eq_exp hσ μ x, cN]
  have hinner : inner ℝ (μ - x) v = -inner ℝ (x - μ) v := by
    rw [← neg_sub, inner_neg_left]
  rw [hinner]
  field_simp [hσ.ne']
  ring

/-- Differentiability of $x \mapsto \mathcal{N}(x \mid \mu, \sigma^2 I_N)$ when $\sigma^2 > 0$. -/
lemma differentiableAt_isoGaussianPDF {σSq : ℝ} (hσ : 0 < σSq)
    (μ x : EuclideanSpace ℝ (Fin N)) :
    DifferentiableAt ℝ (fun z ↦ isoGaussianPDF μ σSq z) x :=
  (hasFDerivAt_isoGaussianPDF hσ μ x).differentiableAt

/-- Exact gradient of $x \mapsto \mathcal{N}(x \mid \mu, \sigma^2 I_N)$ when $\sigma^2 > 0$:
$\nabla_x \mathcal{N}(x \mid \mu, \sigma^2 I_N) =
\sigma^{-2}\mathcal{N}(x \mid \mu, \sigma^2 I_N)(\mu - x)$. -/
theorem gradient_isoGaussianPDF {σSq : ℝ} (hσ : 0 < σSq)
    (μ x : EuclideanSpace ℝ (Fin N)) :
    gradient (fun z ↦ isoGaussianPDF μ σSq z) x =
      (isoGaussianPDF μ σSq x * σSq⁻¹) • (μ - x) := by
  have hgrad : HasGradientAt (fun z ↦ isoGaussianPDF μ σSq z)
      ((isoGaussianPDF μ σSq x * σSq⁻¹) • (μ - x)) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact hasFDerivAt_isoGaussianPDF hσ μ x
  exact hgrad.gradient

/-- Exact log-density score of the isotropic Gaussian kernel when $\sigma^2 > 0$
(Appendix eq. `\eqref{eq:posterior_scoredps1}` / `(1449)` of `arXiv:2605.19621v1`):
$\nabla_x \log \mathcal{N}(x \mid \mu, \sigma^2 I_N) = \sigma^{-2}(\mu - x)$. -/
theorem gradient_log_isoGaussianPDF {σSq : ℝ} (hσ : 0 < σSq)
    (μ x : EuclideanSpace ℝ (Fin N)) :
    gradient (fun z ↦ Real.log (isoGaussianPDF μ σSq z)) x = σSq⁻¹ • (μ - x) := by
  have hpos : 0 < isoGaussianPDF μ σSq x := isoGaussianPDF_pos hσ μ x
  have hlog : HasFDerivAt (fun z ↦ Real.log (isoGaussianPDF μ σSq z))
      ((isoGaussianPDF μ σSq x)⁻¹ •
        ((isoGaussianPDF μ σSq x * σSq⁻¹) • innerSL ℝ (μ - x))) x :=
    (Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt x (hasFDerivAt_isoGaussianPDF hσ μ x)
  have hsimp : ((isoGaussianPDF μ σSq x)⁻¹ •
      ((isoGaussianPDF μ σSq x * σSq⁻¹) • innerSL ℝ (μ - x))) =
      σSq⁻¹ • innerSL ℝ (μ - x) := by
    rw [smul_smul, inv_mul_cancel_left₀ hpos.ne']
  rw [hsimp] at hlog
  have hgrad : HasGradientAt (fun z ↦ Real.log (isoGaussianPDF μ σSq z))
      (σSq⁻¹ • (μ - x)) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact hlog
  exact hgrad.gradient

/-- Elementary uniform Gaussian tail bound $r \exp(-r^2 / (2\sigma^2)) \le \sqrt{2\sigma^2} / 2$
for all $r \in \mathbb{R}$ and $\sigma^2 > 0$. -/
private lemma mul_exp_neg_sq_div_le {σSq : ℝ} (hσ : 0 < σSq) (r : ℝ) :
    r * Real.exp (-r ^ 2 / (2 * σSq)) ≤ √(2 * σSq) / 2 := by
  set s : ℝ := √(2 * σSq)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 2 * σSq := Real.sq_sqrt (by positivity)
  have hquad : 2 * r * s ≤ (2 * σSq) * (1 + r ^ 2 / (2 * σSq)) := by
    have h0 : 0 ≤ (r - s) ^ 2 := sq_nonneg _
    have hring : (2 * σSq) * (1 + r ^ 2 / (2 * σSq)) = r ^ 2 + 2 * σSq := by
      field_simp [hσ.ne']
      ring
    linarith
  have hexp1 : 1 + r ^ 2 / (2 * σSq) ≤ Real.exp (r ^ 2 / (2 * σSq)) := by
    linarith [Real.add_one_le_exp (r ^ 2 / (2 * σSq))]
  have hexp_pos : 0 < Real.exp (r ^ 2 / (2 * σSq)) := Real.exp_pos _
  have hmul : 2 * r * s ≤ (2 * σSq) * Real.exp (r ^ 2 / (2 * σSq)) := by
    nlinarith
  have hdiv : 2 * r * s * Real.exp (-r ^ 2 / (2 * σSq)) ≤ 2 * σSq := by
    have hneg : -r ^ 2 / (2 * σSq) = -(r ^ 2 / (2 * σSq)) := by ring
    rw [hneg, Real.exp_neg]
    calc
      2 * r * s * (Real.exp (r ^ 2 / (2 * σSq)))⁻¹
        ≤ (2 * σSq) * Real.exp (r ^ 2 / (2 * σSq)) * (Real.exp (r ^ 2 / (2 * σSq)))⁻¹ := by
          gcongr
      _ = 2 * σSq := by rw [mul_assoc, mul_inv_cancel₀ hexp_pos.ne', mul_one]
  have hfinal : r * Real.exp (-r ^ 2 / (2 * σSq)) * (2 * s) ≤ s * s := by
    nlinarith
  nlinarith

/-- Uniform operator-norm bound on the spatial Fréchet derivative of `isoGaussianPDF`,
independent of both the mean $\mu$ and evaluation point $x$. -/
private lemma norm_fderiv_isoGaussianPDF_le {σSq : ℝ} (hσ : 0 < σSq)
    (μ x : EuclideanSpace ℝ (Fin N)) :
    ‖(isoGaussianPDF μ σSq x * σSq⁻¹) • innerSL ℝ (μ - x)‖ ≤
      ((√(2 * Real.pi * σSq))⁻¹) ^ N * σSq⁻¹ * (√(2 * σSq) / 2) := by
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (isoGaussianPDF_nonneg μ σSq x) (inv_nonneg.mpr hσ.le))]
  have hinner_norm : ‖innerSL ℝ (μ - x)‖ ≤ ‖x - μ‖ := by
    rw [← norm_neg (x - μ), neg_sub]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    rw [innerSL_apply_apply]
    exact abs_real_inner_le_norm (μ - x) v
  set cN : ℝ := ((√(2 * Real.pi * σSq))⁻¹) ^ N
  have hcN : 0 ≤ cN := by positivity
  calc
    isoGaussianPDF μ σSq x * σSq⁻¹ * ‖innerSL ℝ (μ - x)‖
      ≤ (cN * Real.exp (-‖x - μ‖ ^ 2 / (2 * σSq))) * σSq⁻¹ * ‖x - μ‖ := by
        rw [isoGaussianPDF_eq_exp hσ μ x]
        gcongr
    _ = cN * σSq⁻¹ * (‖x - μ‖ * Real.exp (-‖x - μ‖ ^ 2 / (2 * σSq))) := by ring
    _ ≤ cN * σSq⁻¹ * (√(2 * σSq) / 2) := by
        gcongr
        exact mul_exp_neg_sq_div_le hσ ‖x - μ‖

end IsotropicGaussian

/-! ### 3. Forward Channel Marginal, Conditional Posterior Mean, and Appendix Lemma 1 -/

section ConditionalTweedie

variable {N : ℕ}

/-- Forward Gaussian channel marginal density
$p_t(x_t) = \int \mathcal{N}(x_t \mid \alpha_t x_0, \sigma_t^2 I_N)\,dP_0(x_0)$
induced by a clean-signal distribution $P_0$ on $\mathbb{R}^N$. -/
noncomputable def condMarginalPDF (P₀ : Measure (EuclideanSpace ℝ (Fin N)))
    (αt σSq : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∫ x₀, isoGaussianPDF (αt • x₀) σSq x ∂P₀

lemma condMarginalPDF_def (P₀ : Measure (EuclideanSpace ℝ (Fin N))) (αt σSq : ℝ) :
    condMarginalPDF P₀ αt σSq = fun x ↦ ∫ x₀, isoGaussianPDF (αt • x₀) σSq x ∂P₀ := rfl

@[simp, grind =]
lemma condMarginalPDF_apply (P₀ : Measure (EuclideanSpace ℝ (Fin N)))
    (αt σSq : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    condMarginalPDF P₀ αt σSq x = ∫ x₀, isoGaussianPDF (αt • x₀) σSq x ∂P₀ := rfl

/-- Bayes conditional posterior expectation
$\mathbb{E}[x_0 \mid x_t] = p_t(x_t)^{-1}
\int x_0\,\mathcal{N}(x_t \mid \alpha_t x_0, \sigma_t^2 I_N)\,dP_0(x_0)$. -/
noncomputable def condPosteriorMean (P₀ : Measure (EuclideanSpace ℝ (Fin N)))
    (αt σSq : ℝ) (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (condMarginalPDF P₀ αt σSq x)⁻¹ • ∫ x₀, isoGaussianPDF (αt • x₀) σSq x • x₀ ∂P₀

lemma condPosteriorMean_def (P₀ : Measure (EuclideanSpace ℝ (Fin N))) (αt σSq : ℝ) :
    condPosteriorMean P₀ αt σSq =
      fun x ↦ (condMarginalPDF P₀ αt σSq x)⁻¹ •
        ∫ x₀, isoGaussianPDF (αt • x₀) σSq x • x₀ ∂P₀ := rfl

@[simp, grind =]
lemma condPosteriorMean_apply (P₀ : Measure (EuclideanSpace ℝ (Fin N)))
    (αt σSq : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    condPosteriorMean P₀ αt σSq x =
      (condMarginalPDF P₀ αt σSq x)⁻¹ • ∫ x₀, isoGaussianPDF (αt • x₀) σSq x • x₀ ∂P₀ := rfl

/-- Integrability of $x_0 \mapsto \mathcal{N}(x \mid \alpha_t x_0, \sigma^2 I_N)$ under any
probability measure $P_0$ when $\sigma^2 > 0$. -/
lemma integrable_isoGaussianPDF_prior (P₀ : Measure (EuclideanSpace ℝ (Fin N)))
    [IsProbabilityMeasure P₀] (αt : ℝ) {σSq : ℝ} (hσ : 0 < σSq)
    (x : EuclideanSpace ℝ (Fin N)) :
    Integrable (fun x₀ ↦ isoGaussianPDF (αt • x₀) σSq x) P₀ := by
  have hcont : Continuous (fun x₀ ↦ isoGaussianPDF (αt • x₀) σSq x) := by
    have hc := continuous_isoGaussianPDF_mean hσ x
    fun_prop
  set cN : ℝ := ((√(2 * Real.pi * σSq))⁻¹) ^ N
  refine Integrable.of_bound hcont.aestronglyMeasurable cN ?_
  refine Filter.Eventually.of_forall fun x₀ ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (isoGaussianPDF_nonneg _ _ _)]
  exact isoGaussianPDF_le_const hσ _ _

/-- Strict positivity of the Gaussian channel marginal density $p_t(x) > 0$ under any
probability measure $P_0$ when $\sigma^2 > 0$. -/
theorem condMarginalPDF_pos (P₀ : Measure (EuclideanSpace ℝ (Fin N)))
    [IsProbabilityMeasure P₀] (αt : ℝ) {σSq : ℝ} (hσ : 0 < σSq)
    (x : EuclideanSpace ℝ (Fin N)) :
    0 < condMarginalPDF P₀ αt σSq x := by
  rw [condMarginalPDF_apply,
    integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun x₀ ↦ isoGaussianPDF_nonneg _ _ _)
      (integrable_isoGaussianPDF_prior P₀ αt hσ x)]
  have hsupp : Function.support (fun x₀ ↦ isoGaussianPDF (αt • x₀) σSq x) = Set.univ := by
    ext x₀
    simp only [Function.mem_support, Set.mem_univ, ne_eq,
      (isoGaussianPDF_pos hσ (αt • x₀) x).ne', not_false_eq_true]
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- Integrability of the weighted clean-signal integrand
$x_0 \mapsto \mathcal{N}(x \mid \alpha_t x_0, \sigma^2 I_N) x_0$ when $P_0$ has finite first
moment (`Integrable id P₀`) and $\sigma^2 > 0$. -/
lemma integrable_isoGaussianPDF_smul_prior (P₀ : Measure (EuclideanSpace ℝ (Fin N)))
    (h_int : Integrable id P₀) (αt : ℝ) {σSq : ℝ} (hσ : 0 < σSq)
    (x : EuclideanSpace ℝ (Fin N)) :
    Integrable (fun x₀ ↦ isoGaussianPDF (αt • x₀) σSq x • x₀) P₀ := by
  have hcont : Continuous (fun x₀ ↦ isoGaussianPDF (αt • x₀) σSq x • x₀) := by
    have hc := continuous_isoGaussianPDF_mean hσ x
    fun_prop
  set cN : ℝ := ((√(2 * Real.pi * σSq))⁻¹) ^ N
  refine (h_int.norm.const_mul cN).mono' hcont.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x₀ ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (isoGaussianPDF_nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_right (isoGaussianPDF_le_const hσ _ _) (norm_nonneg _)

/-- Differentiation under the integral sign for `condMarginalPDF`:
$D_x p_t(x) = \int \sigma^{-2} \mathcal{N}(x \mid \alpha_t x_0, \sigma^2 I_N)
\langle \alpha_t x_0 - x, \cdot \rangle\,dP_0(x_0)$. -/
theorem hasFDerivAt_condMarginalPDF (P₀ : Measure (EuclideanSpace ℝ (Fin N)))
    [IsProbabilityMeasure P₀] (αt : ℝ) {σSq : ℝ} (hσ : 0 < σSq)
    (x : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (condMarginalPDF P₀ αt σSq)
      (∫ x₀, (isoGaussianPDF (αt • x₀) σSq x * σSq⁻¹) • innerSL ℝ (αt • x₀ - x) ∂P₀) x := by
  set B : ℝ := ((√(2 * Real.pi * σSq))⁻¹) ^ N * σSq⁻¹ * (√(2 * σSq) / 2)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem
    (Filter.Eventually.of_forall fun z ↦
      (integrable_isoGaussianPDF_prior P₀ αt hσ z).aestronglyMeasurable)
    (integrable_isoGaussianPDF_prior P₀ αt hσ x) ?_
    (Filter.Eventually.of_forall fun x₀ z _ ↦ norm_fderiv_isoGaussianPDF_le hσ (αt • x₀) z)
    (integrable_const B)
    (Filter.Eventually.of_forall fun x₀ z _ ↦ hasFDerivAt_isoGaussianPDF hσ (αt • x₀) z)
  have hcont : Continuous (fun x₀ ↦
      (isoGaussianPDF (αt • x₀) σSq x * σSq⁻¹) • innerSL ℝ (αt • x₀ - x)) := by
    have hc := continuous_isoGaussianPDF_mean hσ x
    have hinner : Continuous (innerSL ℝ :
        EuclideanSpace ℝ (Fin N) → StrongDual ℝ (EuclideanSpace ℝ (Fin N))) :=
      (innerSL ℝ).continuous
    fun_prop
  exact hcont.aestronglyMeasurable

/-- Helper over an abstract Banach space $E$ pulling $\sigma^{-2}$ and $\alpha_t$ through the
Bochner integral $\int (w(a)\sigma^{-2})(\alpha_t y(a) - x)\,d\mu(a)$. -/
private lemma integral_gaussian_score_vec {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (w : α → ℝ) (y : α → E) (x : E) (αt σSq : ℝ)
    (hw : Integrable w μ) (hwy : Integrable (fun a ↦ w a • y a) μ) :
    ∫ a, (w a * σSq⁻¹) • (αt • y a - x) ∂μ =
      σSq⁻¹ • (αt • (∫ a, w a • y a ∂μ) - (∫ a, w a ∂μ) • x) := by
  have hint1 : Integrable (fun a ↦ αt • (w a • y a)) μ := hwy.smul αt
  have hint2 : Integrable (fun a ↦ w a • x) μ := hw.smul_const x
  have hsplit : (fun a ↦ (w a * σSq⁻¹) • (αt • y a - x)) =
      fun a ↦ σSq⁻¹ • (αt • (w a • y a) - w a • x) := by
    funext a
    calc
      (w a * σSq⁻¹) • (αt • y a - x)
        = (σSq⁻¹ * αt * w a) • y a - (σSq⁻¹ * w a) • x := by
          rw [smul_sub, smul_smul]
          congr 1
          · congr 1; ring
          · congr 1; ring
      _ = σSq⁻¹ • (αt • (w a • y a) - w a • x) := by
          rw [smul_sub, smul_smul, smul_smul, smul_smul]
  rw [hsplit, integral_smul σSq⁻¹, integral_sub hint1 hint2, integral_smul αt,
    integral_smul_const w x]

/-- Helper over an abstract real Hilbert space $H$ commuting Bochner integration with
`innerSL ℝ` / `toDual ℝ H`. -/
private lemma integral_innerSL_smul {α H : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (c : α → ℝ) (v : α → H) :
    ∫ a, c a • innerSL ℝ (v a) ∂μ = toDual ℝ H (∫ a, c a • v a ∂μ) := by
  have h1 : (fun a ↦ c a • innerSL ℝ (v a)) =
      fun a ↦ (toDual ℝ H).toContinuousLinearEquiv (c a • v a) := by
    ext a
    rw [map_smul]
    rfl
  rw [h1]
  exact (toDual ℝ H).toContinuousLinearEquiv.integral_comp_comm (fun a ↦ c a • v a)

/-- Exact spatial gradient of the Gaussian channel marginal density:
$\nabla_x p_t(x) = \sigma^{-2}(\alpha_t \int x_0 \mathcal{N}(x \mid \alpha_t x_0, \sigma^2 I_N)
  \,dP_0(x_0) - p_t(x) x)$. -/
theorem gradient_condMarginalPDF (P₀ : Measure (EuclideanSpace ℝ (Fin N)))
    [IsProbabilityMeasure P₀] (h_int : Integrable id P₀) (αt : ℝ) {σSq : ℝ} (hσ : 0 < σSq)
    (x : EuclideanSpace ℝ (Fin N)) :
    gradient (condMarginalPDF P₀ αt σSq) x =
      σSq⁻¹ • (αt • (∫ x₀, isoGaussianPDF (αt • x₀) σSq x • x₀ ∂P₀) -
        condMarginalPDF P₀ αt σSq x • x) := by
  have hfderiv := hasFDerivAt_condMarginalPDF P₀ αt hσ x
  rw [integral_innerSL_smul, hasFDerivAt_iff_hasGradientAt] at hfderiv
  rw [hfderiv.gradient, LinearIsometryEquiv.symm_apply_apply]
  exact integral_gaussian_score_vec (fun x₀ ↦ isoGaussianPDF (αt • x₀) σSq x) id x αt σSq
    (integrable_isoGaussianPDF_prior P₀ αt hσ x)
    (integrable_isoGaussianPDF_smul_prior P₀ h_int αt hσ x)

/-- Helper over an abstract real Hilbert space $H$ giving $\nabla (\log \circ f)(x) =
f(x)^{-1} \nabla f(x)$ whenever $f(x) > 0$ and $f$ is differentiable at $x$. -/
private lemma gradient_log_comp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {x : H} (hf_pos : 0 < f x)
    (hf_diff : DifferentiableAt ℝ f x) :
    gradient (fun z ↦ Real.log (f z)) x = (f x)⁻¹ • gradient f x := by
  have hf0 : HasFDerivAt f (toDual ℝ H (gradient f x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp hf_diff.hasGradientAt
  have hlog : HasFDerivAt (fun z ↦ Real.log (f z))
      ((f x)⁻¹ • toDual ℝ H (gradient f x)) x :=
    (Real.hasDerivAt_log hf_pos.ne').comp_hasFDerivAt x hf0
  have hgrad : HasGradientAt (fun z ↦ Real.log (f z)) ((f x)⁻¹ • gradient f x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact hlog
  exact hgrad.gradient

/-- **Appendix Lemma 1 (`Conditional Tweedie's formula`, `arxiv.tex:1425-1432`)**:
For any clean-signal probability distribution $P_0$ with finite first moment and any
$\sigma_t^2 > 0$,
$$\nabla_{x_t} \log p_t(x_t \mid y) =
  \frac{1}{\sigma_t^2}\big(\alpha_t \mathbb{E}[x_0 \mid x_t, y] - x_t\big).$$ -/
theorem conditional_tweedie_formula (P₀ : Measure (EuclideanSpace ℝ (Fin N)))
    [IsProbabilityMeasure P₀] (h_int : Integrable id P₀) (αt : ℝ) {σSq : ℝ} (hσ : 0 < σSq)
    (x : EuclideanSpace ℝ (Fin N)) :
    gradient (fun z ↦ Real.log (condMarginalPDF P₀ αt σSq z)) x =
      σSq⁻¹ • (αt • condPosteriorMean P₀ αt σSq x - x) := by
  have hpos : 0 < condMarginalPDF P₀ αt σSq x := condMarginalPDF_pos P₀ αt hσ x
  rw [gradient_log_comp hpos (hasFDerivAt_condMarginalPDF P₀ αt hσ x).differentiableAt,
    gradient_condMarginalPDF P₀ h_int αt hσ x, condPosteriorMean_apply]
  set I : EuclideanSpace ℝ (Fin N) := ∫ x₀, isoGaussianPDF (αt • x₀) σSq x • x₀ ∂P₀
  set Z : ℝ := condMarginalPDF P₀ αt σSq x
  calc
    Z⁻¹ • (σSq⁻¹ • (αt • I - Z • x))
      = σSq⁻¹ • (Z⁻¹ • (αt • I - Z • x)) := by
          rw [smul_smul, smul_smul, mul_comm Z⁻¹ σSq⁻¹]
    _ = σSq⁻¹ • (αt • (Z⁻¹ • I) - (Z⁻¹ * Z) • x) := by
          rw [smul_sub, smul_smul, smul_smul, mul_comm Z⁻¹ αt, ← smul_smul]
    _ = σSq⁻¹ • (αt • (Z⁻¹ • I) - x) := by
          rw [inv_mul_cancel₀ hpos.ne', one_smul]

end ConditionalTweedie

/-! ### 4. Regularized Diffusion-Space Posterior and Proposition 1 -/

section RegularizedPosterior

variable {N : ℕ}

/-- Regularized diffusion-space posterior density
$p_t(x_t \mid y) = Z^{-1} p_t(y \mid x_t) p_t(x_t) p_R(x_t)$ from eq. `\eqref{eq:preg}` of
`arXiv:2605.19621v1`, with normalizing constant $Z > 0$. -/
noncomputable def regPosteriorPDF (Z : ℝ)
    (pLik pPrior pReg : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Z⁻¹ * pLik x * pPrior x * pReg x

lemma regPosteriorPDF_def (Z : ℝ) (pLik pPrior pReg : EuclideanSpace ℝ (Fin N) → ℝ) :
    regPosteriorPDF Z pLik pPrior pReg = fun x ↦ Z⁻¹ * pLik x * pPrior x * pReg x := rfl

@[simp, grind =]
lemma regPosteriorPDF_apply (Z : ℝ) (pLik pPrior pReg : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    regPosteriorPDF Z pLik pPrior pReg x = Z⁻¹ * pLik x * pPrior x * pReg x := rfl

/-- Pointwise log-density decomposition of `regPosteriorPDF` when $Z > 0$ and all three density
factors are strictly positive at $x$. -/
lemma log_regPosteriorPDF {Z : ℝ} (hZ : 0 < Z)
    {pLik pPrior pReg : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hLik : 0 < pLik x) (hPrior : 0 < pPrior x) (hReg : 0 < pReg x) :
    Real.log (regPosteriorPDF Z pLik pPrior pReg x) =
      -Real.log Z + Real.log (pPrior x) + Real.log (pLik x) + Real.log (pReg x) := by
  rw [regPosteriorPDF_apply,
    Real.log_mul (by positivity) hReg.ne',
    Real.log_mul (by positivity) hPrior.ne',
    Real.log_mul (inv_ne_zero hZ.ne') hLik.ne',
    Real.log_inv]
  ring

/-- **Regularized posterior score decomposition (`\eqref{eq:posterior_scoredps1}`,
`arxiv.tex:411`)**:
$$\nabla_{x_t} \log p_t(x_t \mid y) = \nabla_{x_t} \log p_t(x_t) +
\nabla_{x_t} \log p_t(y \mid x_t) + \nabla_{x_t} \log p_R(x_t).$$ -/
theorem gradient_log_regPosteriorPDF {Z : ℝ} (hZ : 0 < Z)
    {pLik pPrior pReg : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hLik_pos : 0 < pLik x) (hPrior_pos : 0 < pPrior x) (hReg_pos : 0 < pReg x)
    (hLik_diff : DifferentiableAt ℝ pLik x) (hPrior_diff : DifferentiableAt ℝ pPrior x)
    (hReg_diff : DifferentiableAt ℝ pReg x) :
    gradient (fun z ↦ Real.log (regPosteriorPDF Z pLik pPrior pReg z)) x =
      gradient (fun z ↦ Real.log (pPrior z)) x +
        gradient (fun z ↦ Real.log (pLik z)) x +
        gradient (fun z ↦ Real.log (pReg z)) x := by
  have hev_lik : ∀ᶠ z in 𝓝 x, 0 < pLik z :=
    continuousAt_const.eventually_lt hLik_diff.continuousAt hLik_pos
  have hev_prior : ∀ᶠ z in 𝓝 x, 0 < pPrior z :=
    continuousAt_const.eventually_lt hPrior_diff.continuousAt hPrior_pos
  have hev_reg : ∀ᶠ z in 𝓝 x, 0 < pReg z :=
    continuousAt_const.eventually_lt hReg_diff.continuousAt hReg_pos
  have hev_eq :
      (fun z ↦ Real.log (regPosteriorPDF Z pLik pPrior pReg z)) =ᶠ[𝓝 x]
        fun z ↦ -Real.log Z + (Real.log (pPrior z) + (Real.log (pLik z) + Real.log (pReg z))) := by
    filter_upwards [hev_lik, hev_prior, hev_reg] with z hzL hzP hzR
    rw [log_regPosteriorPDF hZ hzL hzP hzR]
    ring
  have hd_prior : DifferentiableAt ℝ (fun z ↦ Real.log (pPrior z)) x :=
    (Real.differentiableAt_log hPrior_pos.ne').comp x hPrior_diff
  have hd_lik : DifferentiableAt ℝ (fun z ↦ Real.log (pLik z)) x :=
    (Real.differentiableAt_log hLik_pos.ne').comp x hLik_diff
  have hd_reg : DifferentiableAt ℝ (fun z ↦ Real.log (pReg z)) x :=
    (Real.differentiableAt_log hReg_pos.ne').comp x hReg_diff
  have hpi :
      (fun z ↦ -Real.log Z + (Real.log (pPrior z) + (Real.log (pLik z) + Real.log (pReg z)))) =
        (fun _ ↦ -Real.log Z) +
          ((fun z ↦ Real.log (pPrior z)) +
            ((fun z ↦ Real.log (pLik z)) + (fun z ↦ Real.log (pReg z)))) := rfl
  rw [hev_eq.gradient_eq, hpi,
    TauCeti.gradient_add (differentiableAt_const _) (hd_prior.add (hd_lik.add hd_reg)),
    (hasGradientAt_const (c := -Real.log Z) (x := x)).gradient, zero_add,
    TauCeti.gradient_add hd_prior (hd_lik.add hd_reg),
    TauCeti.gradient_add hd_lik hd_reg,
    add_assoc]

/-- **Section 4, Proposition 1 (`Regularized Conditional Posterior Mean`,
`\eqref{eq:Ec}`, `arxiv.tex:441-448`, proof `arxiv.tex:1455-1470`)**:
Under the forward transition $p_t(x_t \mid x_0) = \mathcal{N}(x_t \mid \sqrt{\bar{\alpha}_t} x_0,
(1 - \bar{\alpha}_t) I_N)$ with $\bar{\alpha}_t \in (0, 1)$, the regularized posterior density
factorization `\eqref{eq:preg}`, and the unconditional Tweedie identity `\eqref{eq:twed_diff}`,
$$\mathbb{E}[x_0 \mid x_t, y] = \mathbb{E}[x_0 \mid x_t] +
\frac{1 - \bar{\alpha}_t}{\sqrt{\bar{\alpha}_t}}
\Big(\nabla_{x_t} \log p_t(y \mid x_t) + \nabla_{x_t} \log p_R(x_t)\Big).$$ -/
theorem regularized_conditional_posterior_mean
    (P_cond : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure P_cond]
    (h_int : Integrable id P_cond)
    {alphaBar : ℝ} (h_alphaBar_pos : 0 < alphaBar) (h_alphaBar_lt_one : alphaBar < 1)
    {Z : ℝ} (hZ : 0 < Z)
    {pLik pPrior pReg : EuclideanSpace ℝ (Fin N) → ℝ}
    {x uncondTweedie : EuclideanSpace ℝ (Fin N)}
    (hLik_pos : 0 < pLik x) (hPrior_pos : 0 < pPrior x) (hReg_pos : 0 < pReg x)
    (hLik_diff : DifferentiableAt ℝ pLik x) (hPrior_diff : DifferentiableAt ℝ pPrior x)
    (hReg_diff : DifferentiableAt ℝ pReg x)
    (h_marginal :
      condMarginalPDF P_cond (Real.sqrt alphaBar) (1 - alphaBar) =
        regPosteriorPDF Z pLik pPrior pReg)
    (h_uncond :
      uncondTweedie = (Real.sqrt alphaBar)⁻¹ •
        (x + (1 - alphaBar) • gradient (fun z ↦ Real.log (pPrior z)) x)) :
    condPosteriorMean P_cond (Real.sqrt alphaBar) (1 - alphaBar) x =
      uncondTweedie + ((1 - alphaBar) / Real.sqrt alphaBar) •
        (gradient (fun z ↦ Real.log (pLik z)) x + gradient (fun z ↦ Real.log (pReg z)) x) := by
  have hσ_pos : 0 < 1 - alphaBar := by linarith
  have hα_pos : 0 < Real.sqrt alphaBar := Real.sqrt_pos.mpr h_alphaBar_pos
  have hlem1 := conditional_tweedie_formula P_cond h_int (Real.sqrt alphaBar) hσ_pos x
  have hscore := gradient_log_regPosteriorPDF hZ hLik_pos hPrior_pos hReg_pos
    hLik_diff hPrior_diff hReg_diff
  rw [h_marginal, hscore] at hlem1
  set sPrior : EuclideanSpace ℝ (Fin N) := gradient (fun z ↦ Real.log (pPrior z)) x
  set sLik : EuclideanSpace ℝ (Fin N) := gradient (fun z ↦ Real.log (pLik z)) x
  set sReg : EuclideanSpace ℝ (Fin N) := gradient (fun z ↦ Real.log (pReg z)) x
  set mCond : EuclideanSpace ℝ (Fin N) :=
    condPosteriorMean P_cond (Real.sqrt alphaBar) (1 - alphaBar) x
  have hstep1 : Real.sqrt alphaBar • mCond - x =
      (1 - alphaBar) • (sPrior + sLik + sReg) := by
    calc
      Real.sqrt alphaBar • mCond - x
        = ((1 - alphaBar) * (1 - alphaBar)⁻¹) • (Real.sqrt alphaBar • mCond - x) := by
            rw [mul_inv_cancel₀ hσ_pos.ne', one_smul]
      _ = (1 - alphaBar) • ((1 - alphaBar)⁻¹ • (Real.sqrt alphaBar • mCond - x)) := by
            rw [smul_smul]
      _ = (1 - alphaBar) • (sPrior + sLik + sReg) := by rw [← hlem1]
  have hstep2 : Real.sqrt alphaBar • mCond =
      x + (1 - alphaBar) • (sPrior + sLik + sReg) :=
    sub_eq_iff_eq_add'.mp hstep1
  have hstep3 : mCond = (Real.sqrt alphaBar)⁻¹ •
      (x + (1 - alphaBar) • (sPrior + sLik + sReg)) := by
    calc
      mCond = ((Real.sqrt alphaBar)⁻¹ * Real.sqrt alphaBar) • mCond := by
            rw [inv_mul_cancel₀ hα_pos.ne', one_smul]
      _ = (Real.sqrt alphaBar)⁻¹ • (Real.sqrt alphaBar • mCond) := by rw [smul_smul]
      _ = (Real.sqrt alphaBar)⁻¹ • (x + (1 - alphaBar) • (sPrior + sLik + sReg)) := by
            rw [hstep2]
  rw [hstep3, h_uncond, div_eq_mul_inv, add_assoc sPrior sLik sReg, smul_add, smul_add,
    smul_add, smul_smul, smul_smul, mul_comm (1 - alphaBar) (Real.sqrt alphaBar)⁻¹,
    ← add_assoc, ← smul_smul, ← smul_add]

/-- Corollary of Proposition 1 when the unconditional diffusion prior density
$p_t(x_t) = \int \mathcal{N}(x_t \mid \sqrt{\bar{\alpha}_t} x_0, (1 - \bar{\alpha}_t) I_N)
  \,dP_0(x_0)$
is explicitly generated by an unconditional prior probability distribution $P_0$: applying
Appendix Lemma 1 to both $P_{\mathrm{cond}}$ and $P_0$ expresses $\mathbb{E}[x_0 \mid x_t, y]$
directly in terms of `condPosteriorMean P₀`. -/
theorem regularized_conditional_posterior_mean_of_prior_marginal
    (P₀ P_cond : Measure (EuclideanSpace ℝ (Fin N)))
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P_cond]
    (h_int₀ : Integrable id P₀) (h_int_cond : Integrable id P_cond)
    {alphaBar : ℝ} (h_alphaBar_pos : 0 < alphaBar) (h_alphaBar_lt_one : alphaBar < 1)
    {Z : ℝ} (hZ : 0 < Z)
    {pLik pReg : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)}
    (hLik_pos : 0 < pLik x) (hReg_pos : 0 < pReg x)
    (hLik_diff : DifferentiableAt ℝ pLik x) (hReg_diff : DifferentiableAt ℝ pReg x)
    (h_marginal :
      condMarginalPDF P_cond (Real.sqrt alphaBar) (1 - alphaBar) =
        regPosteriorPDF Z pLik (condMarginalPDF P₀ (Real.sqrt alphaBar) (1 - alphaBar)) pReg) :
    condPosteriorMean P_cond (Real.sqrt alphaBar) (1 - alphaBar) x =
      condPosteriorMean P₀ (Real.sqrt alphaBar) (1 - alphaBar) x +
        ((1 - alphaBar) / Real.sqrt alphaBar) •
          (gradient (fun z ↦ Real.log (pLik z)) x + gradient (fun z ↦ Real.log (pReg z)) x) := by
  have hσ_pos : 0 < 1 - alphaBar := by linarith
  have hα_pos : 0 < Real.sqrt alphaBar := Real.sqrt_pos.mpr h_alphaBar_pos
  have hPrior_pos : 0 < condMarginalPDF P₀ (Real.sqrt alphaBar) (1 - alphaBar) x :=
    condMarginalPDF_pos P₀ (Real.sqrt alphaBar) hσ_pos x
  have hPrior_diff :
      DifferentiableAt ℝ (condMarginalPDF P₀ (Real.sqrt alphaBar) (1 - alphaBar)) x :=
    (hasFDerivAt_condMarginalPDF P₀ (Real.sqrt alphaBar) hσ_pos x).differentiableAt
  have h_uncond :
      condPosteriorMean P₀ (Real.sqrt alphaBar) (1 - alphaBar) x =
        (Real.sqrt alphaBar)⁻¹ • (x + (1 - alphaBar) •
          gradient (fun z ↦
            Real.log (condMarginalPDF P₀ (Real.sqrt alphaBar) (1 - alphaBar) z)) x) := by
    rw [conditional_tweedie_formula P₀ h_int₀ (Real.sqrt alphaBar) hσ_pos x]
    set m₀ : EuclideanSpace ℝ (Fin N) :=
      condPosteriorMean P₀ (Real.sqrt alphaBar) (1 - alphaBar) x
    calc
      m₀ = ((Real.sqrt alphaBar)⁻¹ * Real.sqrt alphaBar) • m₀ := by
            rw [inv_mul_cancel₀ hα_pos.ne', one_smul]
      _ = (Real.sqrt alphaBar)⁻¹ • (x + ((1 - alphaBar) * (1 - alphaBar)⁻¹) •
            (Real.sqrt alphaBar • m₀ - x)) := by
            rw [mul_inv_cancel₀ hσ_pos.ne', one_smul, add_sub_cancel, smul_smul]
      _ = (Real.sqrt alphaBar)⁻¹ • (x + (1 - alphaBar) • ((1 - alphaBar)⁻¹ •
            (Real.sqrt alphaBar • m₀ - x))) := by
            rw [smul_smul]
  exact regularized_conditional_posterior_mean P_cond h_int_cond h_alphaBar_pos h_alphaBar_lt_one
    hZ hLik_pos hPrior_pos hReg_pos hLik_diff hPrior_diff hReg_diff h_marginal h_uncond

end RegularizedPosterior

end Papers.arxiv_2605_19621
