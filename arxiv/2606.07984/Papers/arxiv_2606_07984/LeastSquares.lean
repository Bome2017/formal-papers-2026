module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takeshi Fukasawa, "Lagrange multipliers in
   Maximum likelihood estimations and Least squares problems with Constraints", arXiv:2606.07984
   (v1), https://arxiv.org/abs/2606.07984. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07984.MLE
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Least Squares Gaussian Equivalence, Deep Learning Bounds, and Mean Squared Residual

Main theorems of Sections 2.1.2, 2.2, and 2.3 (`\label{subsec:LS}`,
`Application in Deep learning`, `\label{subsec:Mean-Squared-Residual}`) of `arXiv:2606.07984v1`:

1. **Least Squares Gaussian reformulation & multiplier $O_p(N^{-1/2})$ theorem** (`subsec:LS`):
   - Exact algebraic equivalence between LS loss $\frac{1}{2N} \sum_{i=1}^N r(w_i, \theta)^2$ and
     Gaussian negative log-likelihood via $-\sigma^2$ scaling and constant
     $\sigma^2 \ln(1 / (\sqrt{2\pi}\sigma))$ (`lsSampleObj_eq_gaussianLogLik`), using
     `ProbabilityTheory.gaussianPDFReal`.
   - Fubini/Gaussian score normalization
     $\int_x \int_y \nabla_\theta \ln h_\sigma((x, y); \theta^*) h_\sigma((x, y); \theta^*)
     \, dy \, dx = 0$ (`gaussianResidual_score_integral_eq_zero_of_x`,
     `gaussianResidual_score_prod_integral_eq_zero`).
   - Exact three-term decomposition of $\nabla Q_{\mathrm{LS}}(\widehat\theta)$ and
     $O_p(N^{-1/2})$ rate for KKT multipliers when residuals are Gaussian
     (`ls_fderiv_three_term_decomposition`, `isBigOInProbability_kktMultipliers_ls`), plus
     unconstrained population identification footnote 1
     (`isBigOInProbability_kktMultipliers_ls_unconstrained_id`).
2. **High-dimensional / Deep learning & PDE Mean-Squared-Residual bounds**
   (`Application in Deep learning`, `\label{subsec:Mean-Squared-Residual}`):
   - Non-asymptotic pathwise bound on $\|\widehat\mu\|$, $\|\widehat\lambda\|$ in terms of
     Hessian bound times $\|\widehat\theta - \theta^*\|$, empirical-expectation deviation, and
     Gaussian residual mismatch (`multiplier_norm_le_of_good_generalization_ls`).
   - Continuous-domain Mean Squared Residual formulation, nonnegativity, exact-fit vanishing, and
     Gaussian conditional residual vanishing (`meanSquaredResidualObj`,
     `kktMultipliers_eq_zero_of_meanSquaredResidual_ae_eq`,
     `kktMultipliers_eq_zero_of_meanSquaredResidual_fderiv_zero`).

## Main declarations

- `gaussianResidualLik`, `gaussianResidualLik_def`, `gaussianResidualLik_apply`,
  `lsSampleObj`, `lsSampleObj_def`, `lsSampleObj_apply`, `lsSampleObj_eq_gaussianLogLik`,
  `gaussianResidual_score_integral_eq_zero_of_x`, `gaussianResidual_score_prod_integral_eq_zero`,
  `ls_fderiv_three_term_decomposition`, `isBigOInProbability_kktMultipliers_ls`,
  `isBigOInProbability_kktMultipliers_ls_unconstrained_id`.
- `multiplier_norm_le_of_good_generalization_ls`, `meanSquaredResidualObj`,
  `meanSquaredResidualObj_def`, `meanSquaredResidualObj_apply`, `meanSquaredResidualObj_nonneg`,
  `kktMultipliers_eq_zero_of_meanSquaredResidual_ae_eq`,
  `kktMultipliers_eq_zero_of_meanSquaredResidual_fderiv_zero`.

## Source correspondence

Anchored to `Lagrangian_letters.tex` (`arXiv:2606.07984v1`):
- `\label{subsec:LS}` (lines 208–245 & footnote 1): LS Gaussian log-likelihood reformulation,
  Fubini identity, 3-term formal $O_p(N^{-1/2})$ proof, and unconstrained identification rate.
- Section 2.2 & `\label{subsec:Mean-Squared-Residual}` (lines 246–266): Deep learning
  non-asymptotic bound and integral PDE mean-squared-residual formulation.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators Gradient InnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2606_07984

/-! ### 1. Least Squares (LS) Problem: Gaussian Equivalence and $O_p(N^{-1/2})$ -/

section LeastSquares

variable {X Y E : Type*}

/-- Gaussian residual likelihood density
$h_\sigma((x, y); \theta) = \phi_\sigma(y - \psi(x, \theta))$
using Mathlib's canonical `ProbabilityTheory.gaussianPDFReal`. -/
@[expose] noncomputable def gaussianResidualLik (ψ : X → E → ℝ) (σ : ℝ≥0)
    (w : X × Y) (projY : Y → ℝ) (θ : E) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (projY w.2 - ψ w.1 θ)

/-- Definitional unfolding of `gaussianResidualLik`. -/
theorem gaussianResidualLik_def (ψ : X → E → ℝ) (σ : ℝ≥0) (w : X × Y) (projY : Y → ℝ) :
    gaussianResidualLik ψ σ w projY =
      fun θ ↦ ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (projY w.2 - ψ w.1 θ) := rfl

@[simp, grind =]
theorem gaussianResidualLik_apply (ψ : X → E → ℝ) (σ : ℝ≥0) (w : X × Y)
    (projY : Y → ℝ) (θ : E) :
    gaussianResidualLik ψ σ w projY θ =
      ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (projY w.2 - ψ w.1 θ) := rfl

/-- Empirical Least Squares objective
$Q_{\mathrm{LS}}(\theta) = \frac{1}{2N} \sum_{i=1}^N (y_i - \psi(x_i; \theta))^2$. -/
@[expose] noncomputable def lsSampleObj (r : (X × ℝ) → E → ℝ) (N : ℕ) (w : Fin N → X × ℝ)
    (θ : E) : ℝ :=
  sampleAvgObj (fun z θ' ↦ (1 / 2 : ℝ) * (r z θ') ^ 2) N w θ

/-- Definitional unfolding of `lsSampleObj`. -/
theorem lsSampleObj_def (r : (X × ℝ) → E → ℝ) (N : ℕ) (w : Fin N → X × ℝ) :
    lsSampleObj r N w = fun θ ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, (1 / 2 : ℝ) * (r (w i) θ) ^ 2 := rfl

@[simp, grind =]
theorem lsSampleObj_apply (r : (X × ℝ) → E → ℝ) (N : ℕ) (w : Fin N → X × ℝ) (θ : E) :
    lsSampleObj r N w θ = (N : ℝ)⁻¹ * ∑ i : Fin N, (1 / 2 : ℝ) * (r (w i) θ) ^ 2 := rfl

/-- Exact algebraic equivalence between the Least Squares objective and the Gaussian negative
log-likelihood (`\label{subsec:LS}`, lines 218–221):
$$\frac{1}{2N} \sum_{i=1}^N r(w_i, \theta)^2
  = -\sigma^2 \frac{1}{N} \sum_{i=1}^N \ln \phi_\sigma(r(w_i, \theta))
    + \sigma^2 \ln\left(\frac{1}{\sqrt{2\pi}\sigma}\right),$$
for any $\sigma > 0$, where $\phi_\sigma(r) = \frac{1}{\sqrt{2\pi}\sigma} \exp(-r^2 / (2\sigma^2))$
is `ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) r`. -/
theorem lsSampleObj_eq_gaussianLogLik (r : (X × ℝ) → E → ℝ) (N : ℕ) (hN : 0 < N)
    (w : Fin N → X × ℝ) {σ : ℝ≥0} (hσ : 0 < σ) (θ : E) :
    lsSampleObj r N w θ =
      -((σ : ℝ) ^ 2) * ((N : ℝ)⁻¹ * ∑ i : Fin N,
        Real.log (ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (r (w i) θ))) +
      (σ : ℝ) ^ 2 * Real.log (1 / (Real.sqrt (2 * Real.pi) * (σ : ℝ))) := by
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := hσ
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hN).ne'
  have hconst_pos : 0 < Real.sqrt (2 * Real.pi * ((σ : ℝ) ^ 2)) := by
    positivity
  have hsqrt_eq : Real.sqrt (2 * Real.pi * (σ : ℝ) ^ 2) =
      Real.sqrt (2 * Real.pi) * (σ : ℝ) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ_pos.le]
  have hlog_term : ∀ i : Fin N,
      Real.log (ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (r (w i) θ)) =
        Real.log (1 / (Real.sqrt (2 * Real.pi) * (σ : ℝ))) -
          (r (w i) θ) ^ 2 / (2 * (σ : ℝ) ^ 2) := fun i ↦ by
    rw [ProbabilityTheory.gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_pow]
    rw [Real.log_mul (inv_ne_zero hconst_pos.ne') (Real.exp_pos _).ne',
      Real.log_inv, Real.log_exp, hsqrt_eq, one_div, Real.log_inv]
    ring
  simp_rw [hlog_term, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, lsSampleObj_apply]
  have hσ2_ne : (σ : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hσ_pos.ne'
  rw [← Finset.sum_div]
  have hconst_mul :
      -((σ : ℝ) ^ 2) * ((N : ℝ)⁻¹ * ((N : ℝ) * Real.log (1 / (Real.sqrt (2 * Real.pi) * (σ : ℝ))) -
        (∑ i : Fin N, (r (w i) θ) ^ 2) / (2 * (σ : ℝ) ^ 2))) +
        (σ : ℝ) ^ 2 * Real.log (1 / (Real.sqrt (2 * Real.pi) * (σ : ℝ))) =
      (N : ℝ)⁻¹ * (∑ i : Fin N, (1 / 2 : ℝ) * (r (w i) θ) ^ 2) := by
    rw [← Finset.mul_sum]
    field_simp [hN_ne, hσ2_ne]
    ring
  exact hconst_mul.symm

private lemma differentiableAt_gaussianPDFReal_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (σ : ℝ≥0) {u : E → ℝ} {θ : E} (hu : DifferentiableAt ℝ u θ) :
    DifferentiableAt ℝ (fun θ' ↦ ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (u θ')) θ := by
  have hfn : (fun θ' ↦ ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (u θ')) =
      fun θ' ↦ (Real.sqrt (2 * Real.pi * ((σ ^ 2 : ℝ≥0) : ℝ)))⁻¹ *
        Real.exp (-(u θ' - 0) ^ 2 / (2 * ((σ ^ 2 : ℝ≥0) : ℝ))) := by
    ext θ'
    rw [ProbabilityTheory.gaussianPDFReal_def]
  rw [hfn]
  have h1 : DifferentiableAt ℝ (fun θ' ↦ u θ' - 0) θ := hu.sub_const 0
  have h2 : DifferentiableAt ℝ (fun θ' ↦ -((u θ' - 0) * (u θ' - 0))) θ :=
    (h1.fun_mul h1).neg
  have hsub : DifferentiableAt ℝ (fun θ' ↦ -(u θ' - 0) ^ 2 / (2 * ((σ ^ 2 : ℝ≥0) : ℝ))) θ := by
    have hmul := h2.mul_const (2 * ((σ ^ 2 : ℝ≥0) : ℝ))⁻¹
    convert hmul using 1
    ext θ'
    ring
  exact (Real.differentiable_exp.differentiableAt.comp θ hsub).const_mul _

/-- Inner score normalization for Gaussian residual density (`\label{subsec:LS}`, lines 225–230):
for any fixed $x \in X$ and $\sigma > 0$,
$\int_{-\infty}^{\infty} \phi_\sigma(y - \psi(x, \theta^*)) \, dy = 1$ for all $\theta$,
and differentiating under the integral sign gives
$\int_{-\infty}^{\infty} h_\sigma((x, y); \theta^*) \nabla_\theta \ln h_\sigma((x, y); \theta^*)
\, dy = 0$. -/
theorem gaussianResidual_score_integral_eq_zero_of_x {d : ℕ}
    (ψ : X → EuclideanSpace ℝ (Fin d) → ℝ) {σ : ℝ≥0} (hσ : 0 < σ) (x : X)
    {θStar : EuclideanSpace ℝ (Fin d)}
    (hdiff_int : HasFDerivAt
      (fun θ ↦ ∫ y : ℝ, ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (y - ψ x θ))
      (∫ y : ℝ, fderiv ℝ (fun θ' ↦ ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (y - ψ x θ')) θStar)
      θStar)
    (hdiff_ψ : DifferentiableAt ℝ (ψ x) θStar) :
    ∫ y : ℝ, ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (y - ψ x θStar) •
      fderiv ℝ (fun θ ↦ Real.log (ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (y - ψ x θ)))
        θStar = 0 := by
  have hσsq : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hunit : ∀ θ : EuclideanSpace ℝ (Fin d),
      ∫ y : ℝ, ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (y - ψ x θ) = 1 := fun θ ↦ by
    simp_rw [ProbabilityTheory.gaussianPDFReal_sub, zero_add]
    exact ProbabilityTheory.integral_gaussianPDFReal_eq_one (ψ x θ) hσsq
  have hdiff_pt : ∀ y : ℝ,
      DifferentiableAt ℝ (fun θ ↦ ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (y - ψ x θ)) θStar :=
    fun y ↦ differentiableAt_gaussianPDFReal_comp σ ((differentiableAt_const y).sub hdiff_ψ)
  have hne : ∀ y : ℝ, ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (y - ψ x θStar) ≠ 0 :=
    fun y ↦ (ProbabilityTheory.gaussianPDFReal_pos 0 (σ ^ 2) (y - ψ x θStar) hσsq).ne'
  exact score_integral_eq_zero_of_integral_density_eq_one
    (Eventually.of_forall hunit) hdiff_int (ae_of_all _ hdiff_pt) (ae_of_all _ hne)

/-- Fubini double-integral score identity (`\label{subsec:LS}`, line 233):
if the `y`-integral of the score vanishes for each `x`, then the product-measure integral over
`x` and `y` vanishes:
$\int h_\sigma(w; \theta^*) \nabla_\theta \ln h_\sigma(w; \theta^*) \,
d(\mu_X \otimes \text{vol}) = 0$. -/
theorem gaussianResidual_score_prod_integral_eq_zero {d : ℕ} [MeasurableSpace X]
    {μX : Measure X} [SFinite μX]
    (ψ : X → EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ≥0)
    (θStar : EuclideanSpace ℝ (Fin d))
    (hint : Integrable
      (fun w : X × ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (w.2 - ψ w.1 θStar) •
        fderiv ℝ (fun θ ↦ Real.log (ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (w.2 - ψ w.1 θ)))
          θStar)
      (μX.prod volume))
    (hinner : ∀ x : X,
      ∫ y : ℝ, ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (y - ψ x θStar) •
        fderiv ℝ (fun θ ↦ Real.log (ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (y - ψ x θ)))
          θStar = 0) :
    ∫ w : X × ℝ, ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (w.2 - ψ w.1 θStar) •
      fderiv ℝ (fun θ ↦ Real.log (ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (w.2 - ψ w.1 θ)))
        θStar ∂(μX.prod volume) = 0 := by
  rw [integral_prod _ hint]
  simp [hinner]

/-- Three-term decomposition of `fderiv ℝ (lsSampleObj r N w) θHat` (`\label{subsec:LS}`,
lines 239–242) via Gaussian log-likelihood scaling by `(σ : ℝ) ^ 2`. -/
theorem ls_fderiv_three_term_decomposition {d : ℕ} [MeasurableSpace X]
    {μ : Measure (X × ℝ)} {fStar : (X × ℝ) → ℝ}
    (ψ : X → EuclideanSpace ℝ (Fin d) → ℝ)
    (N : ℕ) (hN : 0 < N) (w : Fin N → X × ℝ) {σ : ℝ≥0} (hσ : 0 < σ)
    {θHat θStar : EuclideanSpace ℝ (Fin d)}
    (hdiff_ψ_hat : ∀ i : Fin N, DifferentiableAt ℝ (ψ (w i).1) θHat)
    (hscore0 : ∫ z, ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (z.2 - ψ z.1 θStar) •
      fderiv ℝ (fun θ ↦ Real.log (ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (z.2 - ψ z.1 θ)))
        θStar ∂μ = 0)
    (hint₁ : Integrable (fun z ↦ ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (z.2 - ψ z.1 θStar) •
      fderiv ℝ (fun θ ↦ Real.log (ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (z.2 - ψ z.1 θ)))
        θStar) μ)
    (hint₂ : Integrable (fun z ↦ fStar z •
      fderiv ℝ (fun θ ↦ Real.log (ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (z.2 - ψ z.1 θ)))
        θStar) μ) :
    let h := fun (θ : EuclideanSpace ℝ (Fin d)) (z : X × ℝ) ↦
      ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (z.2 - ψ z.1 θ)
    fderiv ℝ (lsSampleObj (fun z θ ↦ z.2 - ψ z.1 θ) N w) θHat =
      ((σ : ℝ) ^ 2) •
        (((N : ℝ)⁻¹ • ∑ i : Fin N,
          (fderiv ℝ (fun θ ↦ Real.log (h θ (w i))) θStar -
            fderiv ℝ (fun θ ↦ Real.log (h θ (w i))) θHat)) +
        ((∫ z, fStar z • fderiv ℝ (fun θ ↦ Real.log (h θ z)) θStar ∂μ) -
          (N : ℝ)⁻¹ • ∑ i : Fin N, fderiv ℝ (fun θ ↦ Real.log (h θ (w i))) θStar) +
        (∫ z, (h θStar z - fStar z) • fderiv ℝ (fun θ ↦ Real.log (h θ z)) θStar ∂μ)) := by
  intro h
  have hσsq : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hobj_eq : lsSampleObj (fun z θ ↦ z.2 - ψ z.1 θ) N w =
      fun θ ↦ ((σ : ℝ) ^ 2) * mleSampleObj h N w θ +
        (σ : ℝ) ^ 2 * Real.log (1 / (Real.sqrt (2 * Real.pi) * (σ : ℝ))) := by
    ext θ
    have heq := lsSampleObj_eq_gaussianLogLik (fun z θ' ↦ z.2 - ψ z.1 θ') N hN w hσ θ
    rw [mleSampleObj_apply]
    simpa only [h, Finset.sum_neg_distrib, mul_neg, neg_mul] using heq
  have hdiff_h_hat : ∀ i : Fin N, DifferentiableAt ℝ (fun θ ↦ h θ (w i)) θHat := fun i ↦
    differentiableAt_gaussianPDFReal_comp σ ((differentiableAt_const (w i).2).sub (hdiff_ψ_hat i))
  have hne_h_hat : ∀ i : Fin N, h θHat (w i) ≠ 0 := fun i ↦
    (ProbabilityTheory.gaussianPDFReal_pos 0 (σ ^ 2) ((w i).2 - ψ (w i).1 θHat) hσsq).ne'
  have hdiff_mle : DifferentiableAt ℝ (mleSampleObj h N w) θHat := by
    change DifferentiableAt ℝ (fun θ ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, -Real.log (h θ (w i))) θHat
    exact (DifferentiableAt.fun_sum fun i _ ↦
      ((hdiff_h_hat i).log (hne_h_hat i)).neg).const_mul (N : ℝ)⁻¹
  have hderiv_ls : fderiv ℝ (lsSampleObj (fun z θ ↦ z.2 - ψ z.1 θ) N w) θHat =
      ((σ : ℝ) ^ 2) • fderiv ℝ (mleSampleObj h N w) θHat := by
    rw [hobj_eq]
    exact (((hdiff_mle.hasFDerivAt.const_smul ((σ : ℝ) ^ 2)).add_const _)).fderiv
  rw [hderiv_ls]
  congr 1
  exact mle_fderiv_three_term_decomposition (μ := μ) (fStar := fStar) (f := h) w
    hdiff_h_hat hne_h_hat hscore0 hint₁ hint₂

/-- Least Squares Lagrange multiplier $O_p(N^{-1/2})$ theorem (`\label{subsec:LS}`, lines 216–245):
when residuals $r(w, \theta^*) = y - \psi(x, \theta^*)$ follow a centered normal distribution
$N(0, \sigma^2)$ ($\sigma > 0$, so $f^* = h_\sigma(\cdot; \theta^*)$ $\mu$-a.e.), and the remaining
MLE conditions hold for $h_\sigma$, both $\nabla Q_{\mathrm{LS}}(\widehat\theta)$ and the KKT
multipliers $(\widehat\mu, \widehat\lambda)$ are $O_p(N^{-1/2})$. -/
theorem isBigOInProbability_kktMultipliers_ls {d : ℕ} {ιEq ιIneq Ω : Type*}
    [MeasurableSpace X] [MeasurableSpace Ω] [Fintype ιEq] [Fintype ιIneq]
    {μ : Measure (X × ℝ)} {P : Measure Ω} [IsProbabilityMeasure P]
    {fStar : (X × ℝ) → ℝ} (ψ : X → EuclideanSpace ℝ (Fin d) → ℝ)
    {σ : ℝ≥0} (hσ : 0 < σ)
    {w : ℕ → Ω → (X × ℝ)} {θHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {θStar : EuclideanSpace ℝ (Fin d)}
    {μHat : ℕ → Ω → (ιEq → ℝ)} {lamHat : ℕ → Ω → (ιIneq → ℝ)}
    (hspec : ∀ᵐ z ∂μ,
      ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (z.2 - ψ z.1 θStar) = fStar z)
    (hscore0 : ∫ z, ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (z.2 - ψ z.1 θStar) •
      fderiv ℝ (fun θ ↦ Real.log (ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (z.2 - ψ z.1 θ)))
        θStar ∂μ = 0)
    (hint₁ : Integrable (fun z ↦ ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (z.2 - ψ z.1 θStar) •
      fderiv ℝ (fun θ ↦ Real.log (ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (z.2 - ψ z.1 θ)))
        θStar) μ)
    (hint₂ : Integrable (fun z ↦ fStar z •
      fderiv ℝ (fun θ ↦ Real.log (ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (z.2 - ψ z.1 θ)))
        θStar) μ)
    (hcons : IsBigOInProbability (fun N ω ↦ θHat N ω - θStar)
      (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) P)
    {M : ℝ} (hM : 0 < M)
    (hdiff_ψ_hat : ∀ N ω (i : Fin N), DifferentiableAt ℝ (ψ (w i.1 ω).1) (θHat N ω))
    (hdiff_seg : ∀ N ω (i : Fin N), ∀ θ ∈ segment ℝ θStar (θHat N ω),
      DifferentiableAt ℝ (fderiv ℝ (fun θ' ↦
        Real.log (ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) ((w i.1 ω).2 - ψ (w i.1 ω).1 θ')))) θ)
    (hhess_bound : ∀ N ω (i : Fin N), ∀ θ ∈ segment ℝ θStar (θHat N ω),
      ‖fderiv ℝ (fderiv ℝ (fun θ' ↦
        Real.log (ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) ((w i.1 ω).2 - ψ (w i.1 ω).1 θ'))))
        θ‖ ≤ M)
    (hscore_mem : ∀ i (k : Fin d),
      MemLp (fun ω ↦ ∇ (fun θ ↦
        Real.log (ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) ((w i ω).2 - ψ (w i ω).1 θ)))
        θStar k) 2 P)
    (hscore_mean : ∀ i (k : Fin d),
      P[fun ω ↦ ∇ (fun θ ↦
        Real.log (ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) ((w i ω).2 - ψ (w i ω).1 θ)))
        θStar k] =
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
          (∫ z, fStar z • fderiv ℝ (fun θ ↦
            Real.log (ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (z.2 - ψ z.1 θ)))
            θStar ∂μ)) k)
    (hscore_uncorr : ∀ i j (k : Fin d), i ≠ j →
      cov[fun ω ↦ ∇ (fun θ ↦
          Real.log (ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) ((w i ω).2 - ψ (w i ω).1 θ)))
          θStar k,
        fun ω ↦ ∇ (fun θ ↦
          Real.log (ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) ((w j ω).2 - ψ (w j ω).1 θ)))
          θStar k; P] = 0)
    {σSq : Fin d → ℝ}
    (hscore_var : ∀ i (k : Fin d),
      Var[fun ω ↦ ∇ (fun θ ↦
        Real.log (ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) ((w i ω).2 - ψ (w i ω).1 θ)))
        θStar k; P] ≤ σSq k)
    {C : ℝ} (hC : 0 < C)
    (hkkt_bound : ∀ᶠ N in atTop, ∀ ω,
      ‖μHat N ω‖ ≤ C * ‖fderiv ℝ (lsSampleObj (fun z θ ↦ z.2 - ψ z.1 θ) N (fun i ↦ w i.1 ω))
        (θHat N ω)‖ ∧
      ‖lamHat N ω‖ ≤ C * ‖fderiv ℝ (lsSampleObj (fun z θ ↦ z.2 - ψ z.1 θ) N (fun i ↦ w i.1 ω))
        (θHat N ω)‖) :
    IsBigOInProbability (fun N ω ↦
      fderiv ℝ (lsSampleObj (fun z θ ↦ z.2 - ψ z.1 θ) N (fun i ↦ w i.1 ω)) (θHat N ω))
      (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) P ∧
    IsBigOInProbability μHat (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) P ∧
    IsBigOInProbability lamHat (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) P := by
  let h : EuclideanSpace ℝ (Fin d) → (X × ℝ) → ℝ :=
    fun θ z ↦ ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (z.2 - ψ z.1 θ)
  have hσsq : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := hσ
  have hσ2_pos : 0 < (σ : ℝ) ^ 2 := pow_pos hσ_pos 2
  have hdiff_hat : ∀ N ω (i : Fin N), DifferentiableAt ℝ (fun θ ↦ h θ (w i.1 ω)) (θHat N ω) :=
    fun N ω i ↦ differentiableAt_gaussianPDFReal_comp σ
      ((differentiableAt_const (w i.1 ω).2).sub (hdiff_ψ_hat N ω i))
  have hne_hat : ∀ N ω (i : Fin N), h (θHat N ω) (w i.1 ω) ≠ 0 := fun N ω i ↦
    (ProbabilityTheory.gaussianPDFReal_pos 0 (σ ^ 2) ((w i.1 ω).2 - ψ (w i.1 ω).1 (θHat N ω))
      hσsq).ne'
  have hmle := (isBigOInProbability_kktMultipliers_mle (μ := μ) (P := P) (fStar := fStar)
    (f := h) (μHat := fun N ω ↦ (fun (_ : ιEq) ↦ (0 : ℝ)))
    (lamHat := fun N ω ↦ (fun (_ : ιIneq) ↦ (0 : ℝ)))
    hspec hscore0 hint₁ hint₂ hcons hM hdiff_hat hne_hat
    hdiff_seg hhess_bound hscore_mem hscore_mean hscore_uncorr hscore_var hC
    (Eventually.of_forall fun N ω ↦
      ⟨by change ‖(0 : ιEq → ℝ)‖ ≤ _; rw [norm_zero]; exact mul_nonneg hC.le (norm_nonneg _),
       by change ‖(0 : ιIneq → ℝ)‖ ≤ _; rw [norm_zero]; exact mul_nonneg hC.le (norm_nonneg _)⟩)).1
  have hls_grad : IsBigOInProbability (fun N ω ↦
      fderiv ℝ (lsSampleObj (fun z θ ↦ z.2 - ψ z.1 θ) N (fun i ↦ w i.1 ω)) (θHat N ω))
      (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) P := by
    refine hmle.of_norm_le_mul hσ2_pos ?_
    filter_upwards [eventually_gt_atTop 0] with N hN ω
    have hobj_eq : lsSampleObj (fun z θ ↦ z.2 - ψ z.1 θ) N (fun i ↦ w i.1 ω) =
        fun θ ↦ ((σ : ℝ) ^ 2) * mleSampleObj h N (fun i ↦ w i.1 ω) θ +
          (σ : ℝ) ^ 2 * Real.log (1 / (Real.sqrt (2 * Real.pi) * (σ : ℝ))) := by
      ext θ
      have heq := lsSampleObj_eq_gaussianLogLik (fun z θ' ↦ z.2 - ψ z.1 θ') N hN
        (fun i ↦ w i.1 ω) hσ θ
      rw [mleSampleObj_apply]
      simpa only [h, Finset.sum_neg_distrib, mul_neg, neg_mul] using heq
    have hdiff_mle : DifferentiableAt ℝ (mleSampleObj h N (fun i ↦ w i.1 ω)) (θHat N ω) := by
      change DifferentiableAt ℝ
        (fun θ ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, -Real.log (h θ (w i.1 ω))) (θHat N ω)
      exact (DifferentiableAt.fun_sum fun i _ ↦
        ((hdiff_hat N ω i).log (hne_hat N ω i)).neg).const_mul (N : ℝ)⁻¹
    have hderiv_eq : fderiv ℝ (lsSampleObj (fun z θ ↦ z.2 - ψ z.1 θ) N (fun i ↦ w i.1 ω))
        (θHat N ω) =
        ((σ : ℝ) ^ 2) • fderiv ℝ (mleSampleObj h N (fun i ↦ w i.1 ω)) (θHat N ω) := by
      rw [hobj_eq]
      exact (((hdiff_mle.hasFDerivAt.const_smul ((σ : ℝ) ^ 2)).add_const _)).fderiv
    rw [hderiv_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hσ2_pos]
  exact ⟨hls_grad,
    hls_grad.of_norm_le_mul hC (hkkt_bound.mono fun _ h ω ↦ (h ω).1),
    hls_grad.of_norm_le_mul hC (hkkt_bound.mono fun _ h ω ↦ (h ω).2)⟩

/-- Footnote 1 of Section 2.1.2 (`\label{subsec:LS}`, line 214):
when $\theta^*$ is identified as an unconstrained local minimizer of the infinite-sample loss
(so the population score $\mathbb{E}[\nabla_\theta q(w; \theta^*)] = 0$ vanishes without assuming
Gaussian residuals), $\widehat\lambda = O_p(N^{-1/2})$ still holds under $\sqrt{N}$-consistency
and finite second moments. -/
theorem isBigOInProbability_kktMultipliers_ls_unconstrained_id {d : ℕ} {ιEq ιIneq Ω : Type*}
    [MeasurableSpace Ω] [Fintype ιEq] [Fintype ιIneq]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {q : (X × ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {w : ℕ → Ω → (X × ℝ)} {θHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {θStar : EuclideanSpace ℝ (Fin d)}
    {μHat : ℕ → Ω → (ιEq → ℝ)} {lamHat : ℕ → Ω → (ιIneq → ℝ)}
    (hcons : IsBigOInProbability (fun N ω ↦ θHat N ω - θStar)
      (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) P)
    {M : ℝ} (hM : 0 < M)
    (hdiff_hat : ∀ N ω (i : Fin N), DifferentiableAt ℝ (q (w i.1 ω)) (θHat N ω))
    (hdiff_seg : ∀ N ω (i : Fin N), ∀ θ ∈ segment ℝ θStar (θHat N ω),
      DifferentiableAt ℝ (fderiv ℝ (q (w i.1 ω))) θ)
    (hhess_bound : ∀ N ω (i : Fin N), ∀ θ ∈ segment ℝ θStar (θHat N ω),
      ‖fderiv ℝ (fderiv ℝ (q (w i.1 ω))) θ‖ ≤ M)
    (hgrad_mem : ∀ i (k : Fin d), MemLp (fun ω ↦ ∇ (q (w i ω)) θStar k) 2 P)
    (hgrad_mean_zero : ∀ i (k : Fin d), P[fun ω ↦ ∇ (q (w i ω)) θStar k] = 0)
    (hgrad_uncorr : ∀ i j (k : Fin d), i ≠ j →
      cov[fun ω ↦ ∇ (q (w i ω)) θStar k, fun ω ↦ ∇ (q (w j ω)) θStar k; P] = 0)
    {σSq : Fin d → ℝ}
    (hgrad_var : ∀ i (k : Fin d), Var[fun ω ↦ ∇ (q (w i ω)) θStar k; P] ≤ σSq k)
    {C : ℝ} (hC : 0 < C)
    (hkkt_bound : ∀ᶠ N in atTop, ∀ ω,
      ‖μHat N ω‖ ≤ C * ‖fderiv ℝ (sampleAvgObj q N (fun i ↦ w i.1 ω)) (θHat N ω)‖ ∧
      ‖lamHat N ω‖ ≤ C * ‖fderiv ℝ (sampleAvgObj q N (fun i ↦ w i.1 ω)) (θHat N ω)‖) :
    IsBigOInProbability μHat (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) P ∧
    IsBigOInProbability lamHat (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) P := by
  let Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun i ω ↦ ∇ (q (w i ω)) θStar
  have hZ_rate : IsBigOInProbability (fun N ω ↦ (N : ℝ)⁻¹ • (∑ i : Fin N, Z i.1 ω) - 0)
      (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) P :=
    isBigOInProbability_sampleAvg_sub_of_uncorrelated (μ := 0)
      hgrad_mem (fun i k ↦ by simpa using hgrad_mean_zero i k) hgrad_uncorr hgrad_var
  have hZ_dual : IsBigOInProbability
      (fun N ω ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, fderiv ℝ (q (w i.1 ω)) θStar)
      (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) P := by
    refine hZ_rate.of_norm_le_mul zero_lt_one (Eventually.of_forall fun N ω ↦ ?_)
    have hmap : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        ((N : ℝ)⁻¹ • (∑ i : Fin N, Z i.1 ω)) =
        (N : ℝ)⁻¹ • ∑ i : Fin N, fderiv ℝ (q (w i.1 ω)) θStar := by
      simp only [map_smul, map_sum, Z, toDual_gradient]
    rw [sub_zero, ← hmap, LinearIsometryEquiv.norm_map, one_mul]
  have hmv_rate : IsBigOInProbability
      (fun N ω ↦ (N : ℝ)⁻¹ • ∑ i : Fin N,
        (fderiv ℝ (q (w i.1 ω)) (θHat N ω) - fderiv ℝ (q (w i.1 ω)) θStar))
      (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) P := by
    refine hcons.of_norm_le_mul hM ?_
    filter_upwards [eventually_gt_atTop 0] with N hN ω
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
    have hseg : Convex ℝ (segment ℝ θStar (θHat N ω)) := convex_segment θStar (θHat N ω)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hNpos)]
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N,
          (fderiv ℝ (q (w i.1 ω)) (θHat N ω) - fderiv ℝ (q (w i.1 ω)) θStar)‖
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N,
          ‖fderiv ℝ (q (w i.1 ω)) (θHat N ω) - fderiv ℝ (q (w i.1 ω)) θStar‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, M * ‖θHat N ω - θStar‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            hseg.norm_image_sub_le_of_norm_fderiv_le (hdiff_seg N ω i) (hhess_bound N ω i)
              (left_mem_segment ℝ θStar (θHat N ω)) (right_mem_segment ℝ θStar (θHat N ω)))
            (inv_nonneg.2 hNpos.le)
      _ = M * ‖θHat N ω - θStar‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hNpos.ne']
  have hgrad_rate : IsBigOInProbability
      (fun N ω ↦ fderiv ℝ (sampleAvgObj q N (fun i ↦ w i.1 ω)) (θHat N ω))
      (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) P := by
    refine (hmv_rate.add hZ_dual).of_norm_le_mul zero_lt_one (Eventually.of_forall fun N ω ↦ ?_)
    rw [fderiv_sampleAvgObj (hdiff_hat N ω), one_mul]
    have hsum_eq : (N : ℝ)⁻¹ • ∑ i : Fin N, fderiv ℝ (q (w i.1 ω)) (θHat N ω) =
        ((N : ℝ)⁻¹ • ∑ i : Fin N,
          (fderiv ℝ (q (w i.1 ω)) (θHat N ω) - fderiv ℝ (q (w i.1 ω)) θStar)) +
        ((N : ℝ)⁻¹ • ∑ i : Fin N, fderiv ℝ (q (w i.1 ω)) θStar) := by
      rw [← smul_add, ← Finset.sum_add_distrib]
      congr 1
      exact (Finset.sum_congr rfl fun i _ ↦ sub_add_cancel _ _).symm
    rw [hsum_eq]
  exact ⟨hgrad_rate.of_norm_le_mul hC (hkkt_bound.mono fun _ h ω ↦ (h ω).1),
    hgrad_rate.of_norm_le_mul hC (hkkt_bound.mono fun _ h ω ↦ (h ω).2)⟩

end LeastSquares

/-! ### 2. Deep Learning Non-Asymptotic Bound & Mean Squared Residual on $\Omega$ -/

section DeepLearningAndMSR

variable {X Ω : Type*}

/-- Non-asymptotic Least Squares multiplier bound for overparameterized / deep learning models
(`\label{subsec:LS}` + `Application in Deep learning`, lines 246–254):
without asymptotic normality or $d < N$, for any sample `(w_i)_{i=1}^N`, reference parameter
`θStar`, and candidate KKT point `θHat` with LICQ constant `C ≥ 0`:
$$\max(\|\widehat\mu\|, \|\widehat\lambda\|)
  \le C \sigma^2 \Big(M \|\widehat\theta - \theta^*\|
    + \Big\| \mathbb{E}_{f^*}[\nabla \ln h_\sigma(\cdot; \theta^*)]
      - \frac{1}{N} \sum_{i=1}^N \nabla \ln h_\sigma(w_i; \theta^*) \Big\|
    + \Big\| \int (h_\sigma(w; \theta^*) - f^*(w)) \nabla \ln h_\sigma(w; \theta^*) \,
      d\mu \Big\|\Big).$$
Hence good generalization ($\widehat\theta \approx \theta^*$), large sample size (small empirical
score fluctuation), and nearly Gaussian residuals imply small Lagrange multipliers. -/
theorem multiplier_norm_le_of_good_generalization_ls {E ιEq ιIneq : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
    [MeasurableSpace X]
    {μ : Measure (X × ℝ)} {fStar : (X × ℝ) → ℝ}
    (ψ : X → E → ℝ) {σ : ℝ≥0} (hσ : 0 < σ)
    {N : ℕ} (hN : 0 < N) (w : Fin N → X × ℝ)
    {eqCon : ιEq → E → ℝ} {ineqCon : ιIneq → E → ℝ}
    {θHat θStar : E} {μHat : ιEq → ℝ} {lamHat : ιIneq → ℝ}
    (hkkt : Optimization.NonlinearProgram.IsKKTPoint
      ⟨lsSampleObj (fun z θ ↦ z.2 - ψ z.1 θ) N w, eqCon, ineqCon⟩ θHat μHat lamHat)
    (hlicq : Optimization.NonlinearProgram.HasLICQ
      ⟨lsSampleObj (fun z θ ↦ z.2 - ψ z.1 θ) N w, eqCon, ineqCon⟩ θHat)
    (hscore0 : ∫ z, ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (z.2 - ψ z.1 θStar) •
      fderiv ℝ (fun θ ↦ Real.log (ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (z.2 - ψ z.1 θ)))
        θStar ∂μ = 0)
    (hint₁ : Integrable (fun z ↦ ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (z.2 - ψ z.1 θStar) •
      fderiv ℝ (fun θ ↦ Real.log (ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (z.2 - ψ z.1 θ)))
        θStar) μ)
    (hint₂ : Integrable (fun z ↦ fStar z •
      fderiv ℝ (fun θ ↦ Real.log (ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (z.2 - ψ z.1 θ)))
        θStar) μ)
    {M : ℝ}
    (hdiff_ψ_hat : ∀ i : Fin N, DifferentiableAt ℝ (ψ (w i).1) θHat)
    (hdiff_seg : ∀ i : Fin N, ∀ θ ∈ segment ℝ θStar θHat,
      DifferentiableAt ℝ (fderiv ℝ (fun θ' ↦
        Real.log (ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) ((w i).2 - ψ (w i).1 θ')))) θ)
    (hhess_bound : ∀ i : Fin N, ∀ θ ∈ segment ℝ θStar θHat,
      ‖fderiv ℝ (fderiv ℝ (fun θ' ↦
        Real.log (ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) ((w i).2 - ψ (w i).1 θ')))) θ‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧
      let h := fun (θ : E) (z : X × ℝ) ↦
        ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (z.2 - ψ z.1 θ)
      let B := C * (σ : ℝ) ^ 2 * (M * ‖θHat - θStar‖ +
        ‖(∫ z, fStar z • fderiv ℝ (fun θ ↦ Real.log (h θ z)) θStar ∂μ) -
          (N : ℝ)⁻¹ • ∑ i : Fin N, fderiv ℝ (fun θ ↦ Real.log (h θ (w i))) θStar‖ +
        ‖∫ z, (h θStar z - fStar z) • fderiv ℝ (fun θ ↦ Real.log (h θ z)) θStar ∂μ‖)
      ‖μHat‖ ≤ B ∧ ‖lamHat‖ ≤ B := by
  obtain ⟨C, hC, hbound⟩ := exists_multiplier_norm_le_opNorm_fderiv_of_hasLICQ
    ⟨lsSampleObj (fun z θ ↦ z.2 - ψ z.1 θ) N w, eqCon, ineqCon⟩ hlicq
  obtain ⟨hμ, hlam⟩ := hbound μHat lamHat hkkt
  refine ⟨C, hC, ?_⟩
  let h : E → (X × ℝ) → ℝ :=
    fun θ z ↦ ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2) (z.2 - ψ z.1 θ)
  have hσsq : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := hσ
  have hσ2_pos : 0 < (σ : ℝ) ^ 2 := pow_pos hσ_pos 2
  have hdiff_h_hat : ∀ i : Fin N, DifferentiableAt ℝ (fun θ ↦ h θ (w i)) θHat := fun i ↦
    differentiableAt_gaussianPDFReal_comp σ ((differentiableAt_const (w i).2).sub (hdiff_ψ_hat i))
  have hne_hat : ∀ i : Fin N, h θHat (w i) ≠ 0 := fun i ↦
    (ProbabilityTheory.gaussianPDFReal_pos 0 (σ ^ 2) ((w i).2 - ψ (w i).1 θHat) hσsq).ne'
  have hobj_eq : lsSampleObj (fun z θ ↦ z.2 - ψ z.1 θ) N w =
      fun θ ↦ ((σ : ℝ) ^ 2) * mleSampleObj h N w θ +
        (σ : ℝ) ^ 2 * Real.log (1 / (Real.sqrt (2 * Real.pi) * (σ : ℝ))) := by
    ext θ
    have heq := lsSampleObj_eq_gaussianLogLik (fun z θ' ↦ z.2 - ψ z.1 θ') N hN w hσ θ
    rw [mleSampleObj_apply]
    simpa only [h, Finset.sum_neg_distrib, mul_neg, neg_mul] using heq
  have hdiff_mle : DifferentiableAt ℝ (mleSampleObj h N w) θHat := by
    change DifferentiableAt ℝ (fun θ ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, -Real.log (h θ (w i))) θHat
    exact (DifferentiableAt.fun_sum fun i _ ↦
      ((hdiff_h_hat i).log (hne_hat i)).neg).const_mul (N : ℝ)⁻¹
  have hderiv_ls : fderiv ℝ (lsSampleObj (fun z θ ↦ z.2 - ψ z.1 θ) N w) θHat =
      ((σ : ℝ) ^ 2) • fderiv ℝ (mleSampleObj h N w) θHat := by
    rw [hobj_eq]
    exact (((hdiff_mle.hasFDerivAt.const_smul ((σ : ℝ) ^ 2)).add_const _)).fderiv
  let T1 := (N : ℝ)⁻¹ • ∑ i : Fin N,
    (fderiv ℝ (fun θ ↦ Real.log (h θ (w i))) θStar - fderiv ℝ (fun θ ↦ Real.log (h θ (w i))) θHat)
  let T2 := (∫ z, fStar z • fderiv ℝ (fun θ ↦ Real.log (h θ z)) θStar ∂μ) -
    (N : ℝ)⁻¹ • ∑ i : Fin N, fderiv ℝ (fun θ ↦ Real.log (h θ (w i))) θStar
  let T3 := ∫ z, (h θStar z - fStar z) • fderiv ℝ (fun θ ↦ Real.log (h θ z)) θStar ∂μ
  have hlog_hat : ∀ i : Fin N, DifferentiableAt ℝ (fun θ ↦ -Real.log (h θ (w i))) θHat :=
    fun i ↦ ((hdiff_h_hat i).log (hne_hat i)).neg
  have hq : fderiv ℝ (mleSampleObj h N w) θHat =
      -((N : ℝ)⁻¹ • ∑ i : Fin N, fderiv ℝ (fun θ ↦ Real.log (h θ (w i))) θHat) := by
    change fderiv ℝ (sampleAvgObj (fun x θ' ↦ -Real.log (h θ' x)) N w) θHat = _
    rw [fderiv_sampleAvgObj hlog_hat]
    have hneg : ∑ i : Fin N, fderiv ℝ (fun θ ↦ -Real.log (h θ (w i))) θHat =
        -∑ i : Fin N, fderiv ℝ (fun θ ↦ Real.log (h θ (w i))) θHat := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (((hdiff_h_hat i).log (hne_hat i)).hasFDerivAt.neg).fderiv
    rw [hneg, smul_neg]
  have hint_sub : T3 = (∫ z, h θStar z • fderiv ℝ (fun θ ↦ Real.log (h θ z)) θStar ∂μ) -
      (∫ z, fStar z • fderiv ℝ (fun θ ↦ Real.log (h θ z)) θStar ∂μ) := by
    have hfun : (fun z ↦ (h θStar z - fStar z) • fderiv ℝ (fun θ ↦ Real.log (h θ z)) θStar) =
        fun z ↦ h θStar z • fderiv ℝ (fun θ ↦ Real.log (h θ z)) θStar -
          fStar z • fderiv ℝ (fun θ ↦ Real.log (h θ z)) θStar := by
      ext z; rw [sub_smul]
    dsimp only [T3]
    rw [hfun, integral_sub hint₁ hint₂]
  have hdec : fderiv ℝ (mleSampleObj h N w) θHat = T1 + T2 + T3 := by
    dsimp only [T1, T2]
    rw [hq, hint_sub, hscore0, zero_sub]
    simp only [Finset.sum_sub_distrib, smul_sub]
    abel
  have hmv : ‖T1‖ ≤ M * ‖θHat - θStar‖ :=
    norm_avg_score_sub_le_of_second_fderiv_bound hN w
      (fun i θ hθ ↦ hdiff_seg i θ hθ) (fun i θ hθ ↦ hhess_bound i θ hθ)
  have hnorm_mle : ‖fderiv ℝ (mleSampleObj h N w) θHat‖ ≤
      M * ‖θHat - θStar‖ + ‖T2‖ + ‖T3‖ := by
    rw [hdec]
    calc ‖T1 + T2 + T3‖ ≤ ‖T1 + T2‖ + ‖T3‖ := norm_add_le _ _
      _ ≤ (‖T1‖ + ‖T2‖) + ‖T3‖ := add_le_add (norm_add_le T1 T2) le_rfl
      _ ≤ M * ‖θHat - θStar‖ + ‖T2‖ + ‖T3‖ := by linarith
  have hnorm_ls : ‖fderiv ℝ (lsSampleObj (fun z θ ↦ z.2 - ψ z.1 θ) N w) θHat‖ ≤
      (σ : ℝ) ^ 2 * (M * ‖θHat - θStar‖ + ‖T2‖ + ‖T3‖) := by
    rw [hderiv_ls, norm_smul, Real.norm_eq_abs, abs_of_pos hσ2_pos]
    exact mul_le_mul_of_nonneg_left hnorm_mle hσ2_pos.le
  have hmul : C * ‖fderiv ℝ (lsSampleObj (fun z θ ↦ z.2 - ψ z.1 θ) N w) θHat‖ ≤
      C * ((σ : ℝ) ^ 2 * (M * ‖θHat - θStar‖ + ‖T2‖ + ‖T3‖)) :=
    mul_le_mul_of_nonneg_left hnorm_ls hC
  exact ⟨le_trans hμ (by simpa [T2, T3, mul_assoc] using hmul),
    le_trans hlam (by simpa [T2, T3, mul_assoc] using hmul)⟩

/-- Continuous-domain Mean Squared Residual objective (`\label{subsec:Mean-Squared-Residual}`,
line 261):
$$Q(\theta) = \frac{1}{\mathrm{Area}(\Omega)}
\int_\Omega (y(x) - \psi(x; \theta))^2 \, d\mu(x).$$ -/
@[expose] noncomputable def meanSquaredResidualObj {E : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D : Set Ω) (y : Ω → ℝ) (ψ : Ω → E → ℝ) (θ : E) : ℝ :=
  (μ.real D)⁻¹ * ∫ x in D, (y x - ψ x θ) ^ 2 ∂μ

/-- Definitional unfolding of `meanSquaredResidualObj`. -/
theorem meanSquaredResidualObj_def {E : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D : Set Ω) (y : Ω → ℝ) (ψ : Ω → E → ℝ) :
    meanSquaredResidualObj μ D y ψ =
      fun θ ↦ (μ.real D)⁻¹ * ∫ x in D, (y x - ψ x θ) ^ 2 ∂μ := rfl

@[simp, grind =]
theorem meanSquaredResidualObj_apply {E : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D : Set Ω) (y : Ω → ℝ) (ψ : Ω → E → ℝ) (θ : E) :
    meanSquaredResidualObj μ D y ψ θ = (μ.real D)⁻¹ * ∫ x in D, (y x - ψ x θ) ^ 2 ∂μ := rfl

/-- The Mean Squared Residual objective is nonnegative (`0 ≤ meanSquaredResidualObj μ D y ψ θ`). -/
theorem meanSquaredResidualObj_nonneg {E : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D : Set Ω) (y : Ω → ℝ) (ψ : Ω → E → ℝ) (θ : E) :
    0 ≤ meanSquaredResidualObj μ D y ψ θ :=
  mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Exact-fit zero-residual vanishing for Mean Squared Residual
(`\label{subsec:Mean-Squared-Residual}`): if $y(x) = \psi(x; \widehat\theta)$ $\mu$-a.e. on $D$
and LICQ holds at `θHat`, then the KKT multipliers vanish (`μKkt = 0` and `lamKkt = 0`). -/
theorem kktMultipliers_eq_zero_of_meanSquaredResidual_ae_eq {E ιEq ιIneq : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
    [MeasurableSpace Ω] {μ : Measure Ω} {D : Set Ω} {y : Ω → ℝ} {ψ : Ω → E → ℝ}
    {eqCon : ιEq → E → ℝ} {ineqCon : ιIneq → E → ℝ}
    {θHat : E} {μKkt : ιEq → ℝ} {lamKkt : ιIneq → ℝ}
    (hfit : ∀ᵐ x ∂(μ.restrict D), y x = ψ x θHat)
    (hlicq : Optimization.NonlinearProgram.HasLICQ
      ⟨meanSquaredResidualObj μ D y ψ, eqCon, ineqCon⟩ θHat)
    (hkkt : Optimization.NonlinearProgram.IsKKTPoint
      ⟨meanSquaredResidualObj μ D y ψ, eqCon, ineqCon⟩ θHat μKkt lamKkt) :
    μKkt = 0 ∧ lamKkt = 0 := by
  have hae : ∀ᵐ x ∂(μ.restrict D), (y x - ψ x θHat) ^ 2 = 0 :=
    hfit.mono fun x hx ↦ by simp [hx]
  have hzero : meanSquaredResidualObj μ D y ψ θHat = 0 := by
    rw [meanSquaredResidualObj_apply, integral_congr_ae hae, integral_zero, mul_zero]
  exact kktMultipliers_eq_zero_of_nonneg_eq_zero isOpen_univ (mem_univ θHat)
    (fun θ _ ↦ meanSquaredResidualObj_nonneg μ D y ψ θ) hzero hlicq hkkt

/-- Stationary-residual vanishing for Mean Squared Residual (`\label{subsec:Mean-Squared-Residual}`,
line 265): when the spatial residual orthogonality condition
$\int_D (y(x) - \psi(x; \widehat\theta)) \mathrm{D}_\theta \psi(x; \widehat\theta) \, d\mu(x) = 0$
holds (as in the continuum/infinite-sample limit of centered Gaussian residuals on $D$) and
differentiation under the integral is justified, all KKT multipliers vanish under LICQ. -/
theorem kktMultipliers_eq_zero_of_meanSquaredResidual_fderiv_zero {E ιEq ιIneq : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
    [MeasurableSpace Ω] {μ : Measure Ω} {D : Set Ω} {y : Ω → ℝ} {ψ : Ω → E → ℝ}
    {eqCon : ιEq → E → ℝ} {ineqCon : ιIneq → E → ℝ}
    {θHat : E} {μKkt : ιEq → ℝ} {lamKkt : ιIneq → ℝ}
    (hdiff_int : HasFDerivAt (fun θ ↦ ∫ x in D, (y x - ψ x θ) ^ 2 ∂μ)
      (∫ x in D, (-2 * (y x - ψ x θHat)) • fderiv ℝ (ψ x) θHat ∂μ) θHat)
    (horth : ∫ x in D, (y x - ψ x θHat) • fderiv ℝ (ψ x) θHat ∂μ = 0)
    (hlicq : Optimization.NonlinearProgram.HasLICQ
      ⟨meanSquaredResidualObj μ D y ψ, eqCon, ineqCon⟩ θHat)
    (hkkt : Optimization.NonlinearProgram.IsKKTPoint
      ⟨meanSquaredResidualObj μ D y ψ, eqCon, ineqCon⟩ θHat μKkt lamKkt) :
    μKkt = 0 ∧ lamKkt = 0 := by
  obtain ⟨C, _, hbound⟩ := exists_multiplier_norm_le_opNorm_fderiv_of_hasLICQ
    ⟨meanSquaredResidualObj μ D y ψ, eqCon, ineqCon⟩ hlicq
  have hint0 : ∫ x in D, (-2 * (y x - ψ x θHat)) • fderiv ℝ (ψ x) θHat ∂μ = 0 := by
    have hsmul : (fun x ↦ (-2 * (y x - ψ x θHat)) • fderiv ℝ (ψ x) θHat) =
        fun x ↦ (-2 : ℝ) • ((y x - ψ x θHat) • fderiv ℝ (ψ x) θHat) := by
      ext x v; simp [smul_smul]
    rw [hsmul, integral_smul, horth, smul_zero]
  have hf0 : fderiv ℝ (meanSquaredResidualObj μ D y ψ) θHat = 0 := by
    rw [meanSquaredResidualObj_def]
    have hd := hdiff_int.const_mul (μ.real D)⁻¹
    rw [hint0, smul_zero] at hd
    exact hd.fderiv
  obtain ⟨hμ, hlam⟩ := hbound μKkt lamKkt hkkt
  rw [hf0, norm_zero, mul_zero, norm_le_zero_iff] at hμ hlam
  exact ⟨hμ, hlam⟩

end DeepLearningAndMSR

end Papers.arxiv_2606_07984
