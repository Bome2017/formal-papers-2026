module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando E. Betancourt, Richard Clare,
   Luis R. Pericchi, "Bounds on Intrinsic Bayes Factors and Least Favorable Intrinsic Priors for
   General Statistical Hypothesis Testing", arXiv:2607.10035, https://arxiv.org/abs/2607.10035.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.InverseGamma.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Nested Normal-Linear Models and One-Way ANOVA: Intrinsic Bounds and LF Priors

Formalization under standard Lean axioms of general nested normal-linear model comparison,
one-way ANOVA intrinsic Bayes factor bounds, and ANOVA least favorable (LF) intrinsic priors from
Fernando E. Betancourt, Richard Clare, and Luis R. Pericchi (`arXiv:2607.10035`).

## Main declarations

* `linearModelLik`, `integral_linearModelLik_eq`, `linearModelMarginal`, `linearModelMarginal_eq`,
  `linearModelB01N`, `linearModelB01N_eq`, `linearModelFStat`, `linearModelB01N_fullJeffreys_eq`,
  `det_ratio_mul_training_eq_rpow`: general nested normal-linear likelihood, Gaussian/Inverse-Gamma
  integration, general $(q_0, q_1)$ Bayes factor, Spiegelhalter--Smith form, and replication
  cancellation (`Papers.arxiv_2607_10035`).
* `gamma_one_div_gamma_one_half_ne_one`, `linearModelB01N_refPrior_fin_three_counterexample`:
  erratum counterexample demonstrating the $\Gamma((n+q_0-p_0)/2)/\Gamma((n+q_1-p_1)/2)$ factor.
* `anovaDesign0`, `anovaDesign1`, `det_gramMatrix_anovaDesign0`, `det_gramMatrix_anovaDesign1`,
  `anovaTrainingSizes`, `spiegelhalterSmith_anova_constant_ratio`,
  `anovaR0_eq_anovaR1_add_betweenSS`, `iSup_anovaR1_div_anovaR0_rpow`, `anovaUBT`,
  `anovaUBT_fullJeffreys_eq`, `anovaUBT_modifiedJeffreys_eq`, `anovaRefPrior_bound_unbounded`:
  one-way ANOVA design matrices, determinants, OLS decomposition, minimal training samples,
  Full/Modified Jeffreys upper bounds, and reference-prior divergence ($q_0 = q_1 = 0$).
* `anovaSigmaMarginalLF`, `anovaPriorLF0`, `anovaPriorLF1`, `anovaPriorLF0_eq_posterior`,
  `anovaPriorLF1_eq_posterior`, `integral_anovaPriorLF0_eq_one`, `integral_anovaPriorLF1_eq_one`:
  ANOVA least favorable joint priors, conditional Gaussian/Normal-Inverse-Gamma factorizations,
  and unit-mass normalization.

## Source correspondence

`sn-article.tex` (`arXiv:2607.10035`): Sec. 2.4.1 (lines 644–733),
Secs. 2.4.2–2.4.5 (lines 735–819), Sec. 3.6 (lines 1374–1403).

## Formalization notes

* `sn-article.tex` lines 692, 698 (and 689–690, 696): the general Bayes factor omits
  $2^{(q_0 - q_1)/2} \Gamma((n + q_0 - p_0)/2) / \Gamma((n + q_1 - p_1)/2)$ and prints
  $[4\pi]^{(p_0 - p_1)}$ inside the square root instead of $\pi^{(p_0 - p_1)}$ (or
  $(2\pi)^{(p_0 - p_1)}$ when $q_0 - p_0 = q_1 - p_1$); line 698 prints $n + q_0 + p_0$ instead of
  $n + q_0 - p_0$. For $q_0 = q_1 = 0$, $p_0 = 1$, $p_1 = 2$, $n = 3$, the true ratio has
  $\Gamma(1)/\Gamma(1/2) = 1/\sqrt{\pi} \neq 1$, giving a strict discrepancy
  (`linearModelB01N_refPrior_fin_three_counterexample`).
* `sn-article.tex` line 752: $|A_1^T A_1| / |A_0^T A_0|$ is printed as $(\prod_{i=1}^n n_i) / n$
  instead of $(\prod_{i=1}^m n_i) / n$ (`det_anovaDesign1_div_det_anovaDesign0`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_10035

/-! ### Private integration, product, and extremum helpers -/
private lemma integrable_multivariateGaussianPDFReal' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable (multivariateGaussianPDFReal m S) volume :=
  integrable_of_eq_withDensity (ν := multivariateGaussian m S)
    (by rw [multivariateGaussian_eq_withDensity hS m, multivariateGaussianPDF_def])
    (measurable_multivariateGaussianPDFReal m S).aemeasurable
    (.of_forall (multivariateGaussianPDFReal_nonneg m S))
private lemma integral_multivariateGaussianPDFReal_eq_one' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∫ x : EuclideanSpace ℝ ι, multivariateGaussianPDFReal m S x = 1 := by
  have h1 : (volume.withDensity (multivariateGaussianPDF m S)) Set.univ = 1 := by
    rw [← multivariateGaussian_eq_withDensity hS m, measure_univ]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    funext fun x ↦ congrFun (multivariateGaussianPDF_def m S) x,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_multivariateGaussianPDFReal' m hS)
      (.of_forall (multivariateGaussianPDFReal_nonneg m S)), ← ENNReal.ofReal_one] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg (multivariateGaussianPDFReal_nonneg m S)) zero_le_one).mp h1
private lemma setIntegral_rpow_exp_neg_div_sq_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ σ : ℝ in Ioi 0, σ ^ (-(2 * a + 1)) * exp (-r / σ ^ 2)) = 2⁻¹ * ((1 / r) ^ a * Gamma a) := by
  have hsub := integral_comp_rpow_Ioi
    (fun y : ℝ ↦ y ^ (a - 1) * exp (-(r * y))) (p := -2) (by norm_num)
  have hcongr : (∫ σ : ℝ in Ioi 0, (|(-2 : ℝ)| * σ ^ ((-2 : ℝ) - 1)) •
      ((σ ^ (-2 : ℝ)) ^ (a - 1) * exp (-(r * σ ^ (-2 : ℝ))))) =
      ∫ σ : ℝ in Ioi 0, 2 * (σ ^ (-(2 * a + 1)) * exp (-r / σ ^ 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ ↦ ?_; rw [mem_Ioi] at hσ
    rw [abs_neg, abs_two, smul_eq_mul,
      show (σ ^ (-2 : ℝ)) ^ (a - 1) = σ ^ (-2 * a + 2) by rw [← rpow_mul hσ.le]; congr 1; ring,
      show σ ^ (-2 : ℝ) = (σ ^ 2)⁻¹ by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg hσ.le, rpow_natCast],
      show -(r * (σ ^ 2)⁻¹) = -r / σ ^ 2 by ring, mul_assoc, ← mul_assoc (σ ^ _),
      show σ ^ ((-2 : ℝ) - 1) * σ ^ (-2 * a + 2) = σ ^ (-(2 * a + 1)) by
        rw [← rpow_add hσ]; congr 1; ring]
  rw [hcongr, integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi ha hr] at hsub; linarith
private lemma ciSup_eq_of_attained {α : Type*} {f : α → ℝ} {M : ℝ}
    (x₀ : α) (hx₀ : f x₀ = M) (hle : ∀ x, f x ≤ M) : (⨆ x : α, f x) = M := by
  let _ : Nonempty α := ⟨x₀⟩
  exact ciSup_eq_of_forall_le_of_forall_lt_exists_gt hle fun w hw ↦ ⟨x₀, hx₀.symm ▸ hw⟩
private lemma prod_rpow_fin {m : ℕ} (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) (r : ℝ) :
    (∏ i : Fin m, f i) ^ r = ∏ i : Fin m, f i ^ r := by
  induction m with
  | zero => simp
  | succ k ih => rw [Fin.prod_univ_succ, Fin.prod_univ_succ,
      mul_rpow (hf 0) (Finset.prod_nonneg fun i _ ↦ hf i.succ), ih _ fun i ↦ hf i.succ]

/-! ### Part 1: General Nested Normal-Linear Models (Section 2.4.1) -/

section GeneralLinearModel
/-- Gaussian linear-model likelihood
$p(\mathbf{y} \mid A, \theta, \sigma) = (2\pi)^{-n/2} \sigma^{-n}
\exp\left(-\frac{1}{2\sigma^2} \sum_i (y_i - (A\theta)_i)^2\right)$. -/
def linearModelLik {ι : Type*} [Fintype ι] {p : ℕ} (A : Matrix ι (Fin p) ℝ)
    (θ : Fin p → ℝ) (σ : ℝ) (y : ι → ℝ) : ℝ :=
  (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * σ ^ (-(Fintype.card ι : ℝ)) *
    exp (-(∑ i : ι, (y i - (A *ᵥ θ) i) ^ 2) / (2 * σ ^ 2))
lemma linearModelLik_def {ι : Type*} [Fintype ι] {p : ℕ} (A : Matrix ι (Fin p) ℝ)
    (θ : Fin p → ℝ) (σ : ℝ) (y : ι → ℝ) :
    linearModelLik A θ σ y = (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * σ ^ (-(Fintype.card ι : ℝ)) *
      exp (-(∑ i : ι, (y i - (A *ᵥ θ) i) ^ 2) / (2 * σ ^ 2)) := rfl
lemma linearModelLik_nonneg {ι : Type*} [Fintype ι] {p : ℕ} (A : Matrix ι (Fin p) ℝ)
    (θ : Fin p → ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (y : ι → ℝ) : 0 ≤ linearModelLik A θ σ y :=
  mul_nonneg (mul_nonneg (rpow_nonneg (by positivity) _) (rpow_nonneg hσ _)) (exp_nonneg _)
/-- Factorization of `linearModelLik` into the residual prefactor and the OLS multivariate
Gaussian density with mean `multipleOlsEstimate A y` and covariance `σ² (Aᵀ A)⁻¹`. -/
theorem linearModelLik_eq_mul_multivariateGaussianPDFReal {ι : Type*} [Fintype ι] {p : ℕ}
    {A : Matrix ι (Fin p) ℝ} (hA : (gramMatrix A).PosDef)
    (θ : EuclideanSpace ℝ (Fin p)) {σ : ℝ} (hσ : 0 < σ) (y : ι → ℝ) :
    linearModelLik A θ.ofLp σ y =
      ((2 * π) ^ (-((Fintype.card ι : ℝ) - p) / 2) * σ ^ (-((Fintype.card ι : ℝ) - p)) *
        (gramMatrix A).det ^ (-(1 : ℝ) / 2) *
        exp (-olsObjective A y (multipleOlsEstimate A y) / (2 * σ ^ 2))) *
        multivariateGaussianPDFReal (WithLp.toLp 2 (multipleOlsEstimate A y))
          (σ ^ 2 • (gramMatrix A)⁻¹) θ := by
  set θhat := multipleOlsEstimate A y; set R := olsObjective A y θhat
  set S := σ ^ 2 • (gramMatrix A)⁻¹
  have hunit := hA.det_pos.ne'.isUnit; have hdet := hA.det_pos; have hσ2 := sq_pos_of_pos hσ
  have hquad : (∑ i : ι, (y i - (A *ᵥ θ.ofLp) i) ^ 2) =
      R + (θ.ofLp - θhat) ⬝ᵥ (gramMatrix A *ᵥ (θ.ofLp - θhat)) := by
    change olsObjective A y θ.ofLp = R + _
    rw [olsObjective_eq_add_of_normalEq (gramMatrix_mulVec_multipleOlsEstimate hunit y) θ.ofLp,
      dotProduct_gramMatrix_mulVec]
  have hS_inv : S⁻¹ = (σ ^ 2)⁻¹ • gramMatrix A := Matrix.inv_eq_right_inv (by
    simp only [S, Matrix.mul_smul, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hunit, smul_smul,
      inv_mul_cancel₀ hσ2.ne', one_smul])
  have hS_det : S.det ^ (-(1 : ℝ) / 2) = σ ^ (-(p : ℝ)) * (gramMatrix A).det ^ ((1 : ℝ) / 2) := by
    rw [show S.det = (σ ^ 2) ^ p * (gramMatrix A).det⁻¹ by
        rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv, Ring.inverse_eq_inv],
      mul_rpow (pow_nonneg hσ2.le p) (inv_nonneg.mpr hdet.le), ← rpow_natCast (σ ^ 2) p,
      ← rpow_mul hσ2.le, ← rpow_natCast σ 2, ← rpow_mul hσ.le, inv_rpow hdet.le, ← rpow_neg hdet.le]
    congr 1 <;> congr 1 <;> ring
  have hinner : ⟪θ - WithLp.toLp 2 θhat, S⁻¹.toEuclideanLin (θ - WithLp.toLp 2 θhat)⟫ =
      (σ ^ 2)⁻¹ * ((θ.ofLp - θhat) ⬝ᵥ (gramMatrix A *ᵥ (θ.ofLp - θhat))) := by
    rw [hS_inv, map_smul, LinearMap.smul_apply, inner_smul_right,
      EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
      star_trivial]; simp only [WithLp.ofLp_sub, dotProduct_comm]
  have hdet_c : (gramMatrix A).det ^ (-(1 : ℝ) / 2) * (gramMatrix A).det ^ ((1 : ℝ) / 2) = 1 := by
    rw [← rpow_add hdet, show (-(1 : ℝ) / 2) + 1 / 2 = 0 by ring, rpow_zero]
  rw [linearModelLik_def, multivariateGaussianPDFReal_def]; dsimp only
  rw [hS_det, ← (by rw [Fintype.card_fin, ← rpow_add (by positivity)]; congr 1; ring :
      (2 * π) ^ (-((Fintype.card ι : ℝ) - p) / 2) *
        (2 * π) ^ (-(Fintype.card (Fin p) : ℝ) / 2) = (2 * π) ^ (-(Fintype.card ι : ℝ) / 2)),
    ← (by rw [← rpow_add hσ]; congr 1; ring :
      σ ^ (-((Fintype.card ι : ℝ) - p)) * σ ^ (-(p : ℝ)) = σ ^ (-(Fintype.card ι : ℝ))),
    ← (by rw [← exp_add, hinner, hquad]; congr 1; field_simp [hσ.ne']; ring :
      exp (-R / (2 * σ ^ 2)) *
        exp (-⟪θ - WithLp.toLp 2 θhat, S⁻¹.toEuclideanLin (θ - WithLp.toLp 2 θhat)⟫ / 2) =
        exp (-(∑ i : ι, (y i - (A *ᵥ θ.ofLp) i) ^ 2) / (2 * σ ^ 2)))]
  have hsplit : ∀ a₁ a₂ b₁ b₂ d₁ d₂ e₁ e₂ : ℝ, d₁ * d₂ = 1 →
      (a₁ * a₂) * (b₁ * b₂) * (e₁ * e₂) = (a₁ * b₁ * d₁ * e₁) * (a₂ * (b₂ * d₂) * e₂) :=
    fun a₁ a₂ b₁ b₂ d₁ d₂ e₁ e₂ hd ↦ by linear_combination -a₁ * a₂ * b₁ * b₂ * e₁ * e₂ * hd
  exact hsplit _ _ _ _ ((gramMatrix A).det ^ (-(1 : ℝ) / 2)) ((gramMatrix A).det ^ ((1 : ℝ) / 2))
    _ _ hdet_c
/-- For `(gramMatrix A).PosDef` and `0 < σ`, `θ ↦ linearModelLik A θ.ofLp σ y` is integrable. -/
theorem integrable_linearModelLik {ι : Type*} [Fintype ι] {p : ℕ}
    {A : Matrix ι (Fin p) ℝ} (hA : (gramMatrix A).PosDef) {σ : ℝ} (hσ : 0 < σ) (y : ι → ℝ) :
    Integrable (fun θ : EuclideanSpace ℝ (Fin p) ↦ linearModelLik A θ.ofLp σ y) volume := by
  simp_rw [linearModelLik_eq_mul_multivariateGaussianPDFReal hA _ hσ y]
  exact (integrable_multivariateGaussianPDFReal' _ (hA.inv.smul (sq_pos_of_pos hσ))).const_mul _
/-- Exact Gaussian integral over `θ : EuclideanSpace ℝ (Fin p)` of the linear-model likelihood. -/
theorem integral_linearModelLik_eq {ι : Type*} [Fintype ι] {p : ℕ}
    {A : Matrix ι (Fin p) ℝ} (hA : (gramMatrix A).PosDef) {σ : ℝ} (hσ : 0 < σ) (y : ι → ℝ) :
    (∫ θ : EuclideanSpace ℝ (Fin p), linearModelLik A θ.ofLp σ y) =
      (2 * π) ^ (-((Fintype.card ι : ℝ) - p) / 2) * σ ^ (-((Fintype.card ι : ℝ) - p)) *
        (gramMatrix A).det ^ (-(1 : ℝ) / 2) *
        exp (-olsObjective A y (multipleOlsEstimate A y) / (2 * σ ^ 2)) := by
  simp_rw [linearModelLik_eq_mul_multivariateGaussianPDFReal hA _ hσ y]
  rw [integral_const_mul,
    integral_multivariateGaussianPDFReal_eq_one' _ (hA.inv.smul (sq_pos_of_pos hσ)), mul_one]
/-- Exact Gaussian integral over `θ : Fin p → ℝ` via volume preservation of `WithLp.toLp 2`. -/
theorem integral_linearModelLik_pi_eq {ι : Type*} [Fintype ι] {p : ℕ}
    {A : Matrix ι (Fin p) ℝ} (hA : (gramMatrix A).PosDef) {σ : ℝ} (hσ : 0 < σ) (y : ι → ℝ) :
    (∫ θ : Fin p → ℝ, linearModelLik A θ σ y) =
      (2 * π) ^ (-((Fintype.card ι : ℝ) - p) / 2) * σ ^ (-((Fintype.card ι : ℝ) - p)) *
        (gramMatrix A).det ^ (-(1 : ℝ) / 2) *
        exp (-olsObjective A y (multipleOlsEstimate A y) / (2 * σ ^ 2)) := by
  rw [← integral_linearModelLik_eq hA hσ y, ← (PiLp.volume_preserving_toLp (Fin p)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin p → ℝ)).measurableEmbedding]
/-- Marginal likelihood $m(y) = \int_0^\infty \int_{\mathbb{R}^p} p(y \mid A, \theta, \sigma)\,
\frac{c}{\sigma^{1 + q}}\, d\theta\, d\sigma$ under generalized prior `c * σ ^ (-(1 + q))`. -/
def linearModelMarginal {ι : Type*} [Fintype ι] {p : ℕ}
    (c q : ℝ) (A : Matrix ι (Fin p) ℝ) (y : ι → ℝ) : ℝ :=
  ∫ σ : ℝ in Ioi 0,
    ∫ θ : EuclideanSpace ℝ (Fin p), linearModelLik A θ.ofLp σ y * (c * σ ^ (-(1 + q)))
lemma linearModelMarginal_def {ι : Type*} [Fintype ι] {p : ℕ}
    (c q : ℝ) (A : Matrix ι (Fin p) ℝ) (y : ι → ℝ) :
    linearModelMarginal c q A y = ∫ σ : ℝ in Ioi 0,
      ∫ θ : EuclideanSpace ℝ (Fin p), linearModelLik A θ.ofLp σ y * (c * σ ^ (-(1 + q))) := rfl
/-- Closed-form evaluation of `linearModelMarginal c q A y`. -/
theorem linearModelMarginal_eq {ι : Type*} [Fintype ι] {p : ℕ} (c q : ℝ)
    {A : Matrix ι (Fin p) ℝ} (hA : (gramMatrix A).PosDef) {y : ι → ℝ}
    (hq : (p : ℝ) < (Fintype.card ι : ℝ) + q)
    (hR : 0 < olsObjective A y (multipleOlsEstimate A y)) :
    linearModelMarginal c q A y =
      c * 2⁻¹ * π ^ (-((Fintype.card ι : ℝ) - p) / 2) * (2 : ℝ) ^ (q / 2) *
        Gamma (((Fintype.card ι : ℝ) + q - p) / 2) * (gramMatrix A).det ^ (-(1 : ℝ) / 2) *
        olsObjective A y (multipleOlsEstimate A y) ^ (-(((Fintype.card ι : ℝ) + q - p) / 2)) := by
  set n := (Fintype.card ι : ℝ); set R := olsObjective A y (multipleOlsEstimate A y)
  set a := (n + q - p) / 2; have ha : 0 < a := by simp only [a]; linarith
  have hcongr : ∀ σ ∈ Ioi (0 : ℝ),
      (∫ θ : EuclideanSpace ℝ (Fin p), linearModelLik A θ.ofLp σ y * (c * σ ^ (-(1 + q)))) =
        (c * (2 * π) ^ (-(n - p) / 2) * (gramMatrix A).det ^ (-(1 : ℝ) / 2)) *
          (σ ^ (-(2 * a + 1)) * exp (-(R / 2) / σ ^ 2)) := fun σ hσ ↦ by
    rw [mem_Ioi] at hσ; rw [integral_mul_const, integral_linearModelLik_eq hA hσ y]
    rw [show -R / (2 * σ ^ 2) = -(R / 2) / σ ^ 2 by ring,
      ← (by rw [← rpow_add hσ]; congr 1; simp only [a]; ring :
        σ ^ (-(n - p)) * σ ^ (-(1 + q)) = σ ^ (-(2 * a + 1)))]; ring
  rw [linearModelMarginal_def, setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    setIntegral_rpow_exp_neg_div_sq_Ioi ha (by positivity),
    show (1 / (R / 2)) ^ a = (2 : ℝ) ^ a * R ^ (-a) by
      rw [show (1 : ℝ) / (R / 2) = 2 * R⁻¹ by field_simp [hR.ne'],
        mul_rpow zero_le_two (inv_nonneg.mpr hR.le), inv_rpow hR.le, ← rpow_neg hR.le],
    mul_rpow zero_le_two pi_pos.le,
    ← (by rw [← rpow_add zero_lt_two]; congr 1; simp only [a]; ring :
      (2 : ℝ) ^ (-(n - p) / 2) * (2 : ℝ) ^ a = (2 : ℝ) ^ (q / 2))]; ring
/-- Bayes factor $B_{01}^N(y) = m_0(y) / m_1(y)$ between two normal-linear models. -/
def linearModelB01N {ι : Type*} [Fintype ι] {p₀ p₁ : ℕ} (c₀ q₀ : ℝ) (A₀ : Matrix ι (Fin p₀) ℝ)
    (c₁ q₁ : ℝ) (A₁ : Matrix ι (Fin p₁) ℝ) (y : ι → ℝ) : ℝ :=
  linearModelMarginal c₀ q₀ A₀ y / linearModelMarginal c₁ q₁ A₁ y
/-- Reciprocal Bayes factor $B_{10}^N(y) = m_1(y) / m_0(y)$ between two normal-linear models. -/
def linearModelB10N {ι : Type*} [Fintype ι] {p₁ p₀ : ℕ} (c₁ q₁ : ℝ) (A₁ : Matrix ι (Fin p₁) ℝ)
    (c₀ q₀ : ℝ) (A₀ : Matrix ι (Fin p₀) ℝ) (y : ι → ℝ) : ℝ :=
  linearModelMarginal c₁ q₁ A₁ y / linearModelMarginal c₀ q₀ A₀ y
lemma linearModelB10N_eq_B01N_swap {ι : Type*} [Fintype ι] {p₁ p₀ : ℕ} (c₁ q₁ : ℝ)
    (A₁ : Matrix ι (Fin p₁) ℝ) (c₀ q₀ : ℝ) (A₀ : Matrix ι (Fin p₀) ℝ) (y : ι → ℝ) :
    linearModelB10N c₁ q₁ A₁ c₀ q₀ A₀ y = linearModelB01N c₁ q₁ A₁ c₀ q₀ A₀ y := rfl
/-- Exact closed-form Bayes factor $B_{01}^N(y)$ under general priors $c_i / \sigma^{1 + q_i}$. -/
theorem linearModelB01N_eq {ι : Type*} [Fintype ι] {p₀ p₁ : ℕ}
    (c₀ q₀ : ℝ) {A₀ : Matrix ι (Fin p₀) ℝ} (hA₀ : (gramMatrix A₀).PosDef)
    {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (q₁ : ℝ) {A₁ : Matrix ι (Fin p₁) ℝ} (hA₁ : (gramMatrix A₁).PosDef)
    {y : ι → ℝ} (hq₀ : (p₀ : ℝ) < (Fintype.card ι : ℝ) + q₀)
    (hq₁ : (p₁ : ℝ) < (Fintype.card ι : ℝ) + q₁)
    (hR₀ : 0 < olsObjective A₀ y (multipleOlsEstimate A₀ y))
    (hR₁ : 0 < olsObjective A₁ y (multipleOlsEstimate A₁ y)) :
    linearModelB01N c₀ q₀ A₀ c₁ q₁ A₁ y =
      (c₀ / c₁) * π ^ (((p₀ : ℝ) - p₁) / 2) * (2 : ℝ) ^ ((q₀ - q₁) / 2) *
        (Gamma (((Fintype.card ι : ℝ) + q₀ - p₀) / 2) /
          Gamma (((Fintype.card ι : ℝ) + q₁ - p₁) / 2)) *
        ((gramMatrix A₁).det / (gramMatrix A₀).det) ^ ((1 : ℝ) / 2) *
        (olsObjective A₁ y (multipleOlsEstimate A₁ y) ^ (((Fintype.card ι : ℝ) + q₁ - p₁) / 2) /
          olsObjective A₀ y (multipleOlsEstimate A₀ y) ^
            (((Fintype.card ι : ℝ) + q₀ - p₀) / 2)) := by
  set n := (Fintype.card ι : ℝ); set R₀ := olsObjective A₀ y (multipleOlsEstimate A₀ y)
  set R₁ := olsObjective A₁ y (multipleOlsEstimate A₁ y)
  have hpi : π ^ (-(n - p₀) / 2) / π ^ (-(n - p₁) / 2) = π ^ (((p₀ : ℝ) - p₁) / 2) := by
    rw [← rpow_sub pi_pos]; congr 1; ring
  have h2 : (2 : ℝ) ^ (q₀ / 2) / (2 : ℝ) ^ (q₁ / 2) = (2 : ℝ) ^ ((q₀ - q₁) / 2) := by
    rw [← rpow_sub zero_lt_two]; congr 1; ring
  have hD : (gramMatrix A₀).det ^ (-(1 : ℝ) / 2) / (gramMatrix A₁).det ^ (-(1 : ℝ) / 2) =
      ((gramMatrix A₁).det / (gramMatrix A₀).det) ^ ((1 : ℝ) / 2) := by
    rw [div_rpow hA₁.det_pos.le hA₀.det_pos.le, show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring,
      rpow_neg hA₀.det_pos.le, rpow_neg hA₁.det_pos.le, inv_div_inv]
  have hR : R₀ ^ (-((n + q₀ - p₀) / 2)) / R₁ ^ (-((n + q₁ - p₁) / 2)) =
      R₁ ^ ((n + q₁ - p₁) / 2) / R₀ ^ ((n + q₀ - p₀) / 2) := by
    rw [rpow_neg hR₀.le, rpow_neg hR₁.le, inv_div_inv]
  rw [linearModelB01N, linearModelMarginal_eq c₀ q₀ hA₀ hq₀ hR₀,
    linearModelMarginal_eq c₁ q₁ hA₁ hq₁ hR₁]
  dsimp only [n, R₀, R₁] at hpi h2 hD hR ⊢; rw [← hpi, ← h2, ← hD, ← hR]
  field_simp [hc₁, (Gamma_pos_of_pos (by linarith : 0 < ((Fintype.card ι : ℝ) + q₁ - p₁) / 2)).ne']
/-- When `q₀ - p₀ = q₁ - p₁`, the Gamma ratio equals `1` and the prefactor becomes
$(2\pi)^{(p_0 - p_1)/2}$. -/
theorem linearModelB01N_eq_of_sub_eq {ι : Type*} [Fintype ι] {p₀ p₁ : ℕ}
    (c₀ q₀ : ℝ) {A₀ : Matrix ι (Fin p₀) ℝ} (hA₀ : (gramMatrix A₀).PosDef)
    {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (q₁ : ℝ) {A₁ : Matrix ι (Fin p₁) ℝ} (hA₁ : (gramMatrix A₁).PosDef)
    {y : ι → ℝ} (hsub : q₀ - p₀ = q₁ - p₁) (hq₀ : (p₀ : ℝ) < (Fintype.card ι : ℝ) + q₀)
    (hR₀ : 0 < olsObjective A₀ y (multipleOlsEstimate A₀ y))
    (hR₁ : 0 < olsObjective A₁ y (multipleOlsEstimate A₁ y)) :
    linearModelB01N c₀ q₀ A₀ c₁ q₁ A₁ y =
      (c₀ / c₁) * (2 * π) ^ (((p₀ : ℝ) - p₁) / 2) *
        ((gramMatrix A₁).det / (gramMatrix A₀).det) ^ ((1 : ℝ) / 2) *
        (olsObjective A₁ y (multipleOlsEstimate A₁ y) ^ (((Fintype.card ι : ℝ) + q₁ - p₁) / 2) /
          olsObjective A₀ y (multipleOlsEstimate A₀ y) ^
            (((Fintype.card ι : ℝ) + q₀ - p₀) / 2)) := by
  have hG := Gamma_pos_of_pos (by linarith : 0 < ((Fintype.card ι : ℝ) + q₁ - p₁) / 2)
  rw [linearModelB01N_eq c₀ q₀ hA₀ hc₁ q₁ hA₁ hq₀ (by linarith) hR₀ hR₁,
    show ((Fintype.card ι : ℝ) + q₀ - p₀) / 2 = ((Fintype.card ι : ℝ) + q₁ - p₁) / 2 by linarith,
    div_self hG.ne', mul_one, show q₀ - q₁ = (p₀ : ℝ) - p₁ by linarith,
    mul_assoc _ (π ^ (((p₀ : ℝ) - p₁) / 2)), ← mul_rpow pi_pos.le zero_le_two, mul_comm π 2]
/-- Nested model inequality: if `A₀ = A₁ * C`, then `R₁ ≤ R₀`. -/
theorem olsObjective_le_of_eq_mul {ι : Type*} [Fintype ι] {p₀ p₁ : ℕ}
    {A₀ : Matrix ι (Fin p₀) ℝ} {A₁ : Matrix ι (Fin p₁) ℝ} {C : Matrix (Fin p₁) (Fin p₀) ℝ}
    (hnest : A₀ = A₁ * C) (hA₁ : (gramMatrix A₁).PosDef) (y : ι → ℝ) :
    olsObjective A₁ y (multipleOlsEstimate A₁ y) ≤
      olsObjective A₀ y (multipleOlsEstimate A₀ y) := by
  refine (olsObjective_multipleOlsEstimate_le hA₁.det_pos.ne'.isUnit y
    (C *ᵥ multipleOlsEstimate A₀ y)).trans_eq ?_
  simp only [olsObjective_def, Matrix.mulVec_mulVec, ← hnest]
/-- $F$-statistic comparing nested normal-linear models `A₀` and `A₁`. -/
def linearModelFStat {ι : Type*} [Fintype ι] {p₀ p₁ : ℕ}
    (A₀ : Matrix ι (Fin p₀) ℝ) (A₁ : Matrix ι (Fin p₁) ℝ) (y : ι → ℝ) : ℝ :=
  ((olsObjective A₀ y (multipleOlsEstimate A₀ y) -
      olsObjective A₁ y (multipleOlsEstimate A₁ y)) / ((p₁ : ℝ) - p₀)) /
    (olsObjective A₁ y (multipleOlsEstimate A₁ y) / ((Fintype.card ι : ℝ) - p₁))
theorem linearModelFStat_nonneg {ι : Type*} [Fintype ι] {p₀ p₁ : ℕ}
    {A₀ : Matrix ι (Fin p₀) ℝ} {A₁ : Matrix ι (Fin p₁) ℝ} {C : Matrix (Fin p₁) (Fin p₀) ℝ}
    (hnest : A₀ = A₁ * C) (hA₁ : (gramMatrix A₁).PosDef) (hp : p₀ ≤ p₁) (hn : p₁ ≤ Fintype.card ι)
    (y : ι → ℝ) : 0 ≤ linearModelFStat A₀ A₁ y :=
  div_nonneg (div_nonneg (sub_nonneg.mpr (olsObjective_le_of_eq_mul hnest hA₁ y))
    (sub_nonneg.mpr (Nat.cast_le.mpr hp)))
    (div_nonneg (olsObjective_nonneg _ _ _) (sub_nonneg.mpr (Nat.cast_le.mpr hn)))
/-- Exact residual-ratio identity $R_0 / R_1 = 1 + \frac{p_1 - p_0}{n - p_1} F$. -/
theorem div_eq_one_add_mul_linearModelFStat {ι : Type*} [Fintype ι] {p₀ p₁ : ℕ}
    (A₀ : Matrix ι (Fin p₀) ℝ) (A₁ : Matrix ι (Fin p₁) ℝ) {y : ι → ℝ} (hp : p₀ < p₁)
    (hn : p₁ < Fintype.card ι) (hR₁ : 0 < olsObjective A₁ y (multipleOlsEstimate A₁ y)) :
    olsObjective A₀ y (multipleOlsEstimate A₀ y) / olsObjective A₁ y (multipleOlsEstimate A₁ y) =
      1 + ((p₁ : ℝ) - p₀) / ((Fintype.card ι : ℝ) - p₁) * linearModelFStat A₀ A₁ y := by
  have hp_ne : (p₁ : ℝ) - p₀ ≠ 0 := by have : (p₀ : ℝ) < p₁ := Nat.cast_lt.mpr hp; linarith
  have hn_ne : (Fintype.card ι : ℝ) - p₁ ≠ 0 := by
    have : (p₁ : ℝ) < Fintype.card ι := Nat.cast_lt.mpr hn; linarith
  rw [linearModelFStat]; field_simp [hR₁.ne', hp_ne, hn_ne]; ring
private lemma linearModelB01N_sub_eq_F {ι : Type*} [Fintype ι] {p₀ p₁ : ℕ}
    (c₀ q₀ : ℝ) {A₀ : Matrix ι (Fin p₀) ℝ} (hA₀ : (gramMatrix A₀).PosDef)
    {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (q₁ : ℝ) {A₁ : Matrix ι (Fin p₁) ℝ} (hA₁ : (gramMatrix A₁).PosDef)
    {y : ι → ℝ} (hp : p₀ < p₁) (hn : p₁ < Fintype.card ι) (hsub : q₀ - p₀ = q₁ - p₁)
    (hq₀ : (p₀ : ℝ) < (Fintype.card ι : ℝ) + q₀)
    (hR₀ : 0 < olsObjective A₀ y (multipleOlsEstimate A₀ y))
    (hR₁ : 0 < olsObjective A₁ y (multipleOlsEstimate A₁ y)) :
    linearModelB01N c₀ q₀ A₀ c₁ q₁ A₁ y =
      (c₀ / c₁) * (2 * π) ^ (((p₀ : ℝ) - p₁) / 2) *
        ((gramMatrix A₁).det / (gramMatrix A₀).det) ^ ((1 : ℝ) / 2) *
        (1 + ((p₁ : ℝ) - p₀) / ((Fintype.card ι : ℝ) - p₁) * linearModelFStat A₀ A₁ y) ^
          (-(((Fintype.card ι : ℝ) + q₀ - p₀) / 2)) := by
  rw [linearModelB01N_eq_of_sub_eq c₀ q₀ hA₀ hc₁ q₁ hA₁ hsub hq₀ hR₀ hR₁,
    show ((Fintype.card ι : ℝ) + q₁ - p₁) / 2 = ((Fintype.card ι : ℝ) + q₀ - p₀) / 2 by linarith,
    ← div_eq_one_add_mul_linearModelFStat A₀ A₁ hp hn hR₁, ← div_rpow hR₁.le hR₀.le,
    rpow_neg (div_nonneg hR₀.le hR₁.le), ← inv_rpow (div_nonneg hR₀.le hR₁.le), inv_div]
/-- Full Jeffreys specialization (`q₀ = p₀, q₁ = p₁`) of `linearModelB01N` in terms of $F$. -/
theorem linearModelB01N_fullJeffreys_eq {ι : Type*} [Fintype ι] {p₀ p₁ : ℕ}
    (c₀ : ℝ) {A₀ : Matrix ι (Fin p₀) ℝ} (hA₀ : (gramMatrix A₀).PosDef)
    {c₁ : ℝ} (hc₁ : c₁ ≠ 0) {A₁ : Matrix ι (Fin p₁) ℝ} (hA₁ : (gramMatrix A₁).PosDef)
    {y : ι → ℝ} (hp : p₀ < p₁) (hn : p₁ < Fintype.card ι)
    (hR₀ : 0 < olsObjective A₀ y (multipleOlsEstimate A₀ y))
    (hR₁ : 0 < olsObjective A₁ y (multipleOlsEstimate A₁ y)) :
    linearModelB01N c₀ p₀ A₀ c₁ p₁ A₁ y =
      (c₀ / c₁) * (2 * π) ^ (((p₀ : ℝ) - p₁) / 2) *
        ((gramMatrix A₁).det / (gramMatrix A₀).det) ^ ((1 : ℝ) / 2) *
        (1 + ((p₁ : ℝ) - p₀) / ((Fintype.card ι : ℝ) - p₁) * linearModelFStat A₀ A₁ y) ^
          (-(Fintype.card ι : ℝ) / 2) := by
  have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  rw [linearModelB01N_sub_eq_F c₀ p₀ hA₀ hc₁ p₁ hA₁ hp hn (by ring) (by linarith) hR₀ hR₁]
  congr 2; ring
/-- Spiegelhalter--Smith prior normalization $c_i = c_i^{\mathrm{SS}} (2\pi)^{-p_i/2}$ under Full
Jeffreys (`qᵢ = pᵢ`) cancels every residual $2\pi$ factor from the Bayes factor. -/
theorem linearModelB01N_spiegelhalterSmith_eq {ι : Type*} [Fintype ι] {p₀ p₁ : ℕ}
    (c₀SS : ℝ) {A₀ : Matrix ι (Fin p₀) ℝ} (hA₀ : (gramMatrix A₀).PosDef)
    {c₁SS : ℝ} (hc₁ : c₁SS ≠ 0) {A₁ : Matrix ι (Fin p₁) ℝ} (hA₁ : (gramMatrix A₁).PosDef)
    {y : ι → ℝ} (hp : p₀ < p₁) (hn : p₁ < Fintype.card ι)
    (hR₀ : 0 < olsObjective A₀ y (multipleOlsEstimate A₀ y))
    (hR₁ : 0 < olsObjective A₁ y (multipleOlsEstimate A₁ y)) :
    linearModelB01N (c₀SS * (2 * π) ^ (-(p₀ : ℝ) / 2)) p₀ A₀
        (c₁SS * (2 * π) ^ (-(p₁ : ℝ) / 2)) p₁ A₁ y =
      (c₀SS / c₁SS) * ((gramMatrix A₁).det / (gramMatrix A₀).det) ^ ((1 : ℝ) / 2) *
        (1 + ((p₁ : ℝ) - p₀) / ((Fintype.card ι : ℝ) - p₁) * linearModelFStat A₀ A₁ y) ^
          (-(Fintype.card ι : ℝ) / 2) := by
  rw [linearModelB01N_fullJeffreys_eq _ hA₀ (mul_ne_zero hc₁ (by positivity)) hA₁ hp hn hR₀ hR₁]
  have hpow : (2 * π) ^ (-(p₀ : ℝ) / 2) / (2 * π) ^ (-(p₁ : ℝ) / 2) *
      (2 * π) ^ (((p₀ : ℝ) - p₁) / 2) = 1 := by
    rw [← rpow_sub (by positivity), ← rpow_add (by positivity),
      show -(p₀ : ℝ) / 2 - -(p₁ : ℝ) / 2 + ((p₀ : ℝ) - p₁) / 2 = 0 by ring, rpow_zero]
  rw [show (c₀SS * (2 * π) ^ (-(p₀ : ℝ) / 2)) / (c₁SS * (2 * π) ^ (-(p₁ : ℝ) / 2)) *
      (2 * π) ^ (((p₀ : ℝ) - p₁) / 2) = c₀SS / c₁SS by linear_combination (c₀SS / c₁SS) * hpow]
/-- Modified Jeffreys specialization (`q₀ = 0, q₁ = p₁ - p₀`) of `linearModelB01N`. -/
theorem linearModelB01N_modifiedJeffreys_eq {ι : Type*} [Fintype ι] {p₀ p₁ : ℕ}
    (c₀ : ℝ) {A₀ : Matrix ι (Fin p₀) ℝ} (hA₀ : (gramMatrix A₀).PosDef)
    {c₁ : ℝ} (hc₁ : c₁ ≠ 0) {A₁ : Matrix ι (Fin p₁) ℝ} (hA₁ : (gramMatrix A₁).PosDef)
    {y : ι → ℝ} (hp : p₀ < p₁) (hn : p₁ < Fintype.card ι) (hp₀ : p₀ < Fintype.card ι)
    (hR₀ : 0 < olsObjective A₀ y (multipleOlsEstimate A₀ y))
    (hR₁ : 0 < olsObjective A₁ y (multipleOlsEstimate A₁ y)) :
    linearModelB01N c₀ 0 A₀ c₁ ((p₁ : ℝ) - p₀) A₁ y =
      (c₀ / c₁) * (2 * π) ^ (((p₀ : ℝ) - p₁) / 2) *
        ((gramMatrix A₁).det / (gramMatrix A₀).det) ^ ((1 : ℝ) / 2) *
        (1 + ((p₁ : ℝ) - p₀) / ((Fintype.card ι : ℝ) - p₁) * linearModelFStat A₀ A₁ y) ^
          (-((Fintype.card ι : ℝ) - p₀) / 2) := by
  rw [linearModelB01N_sub_eq_F c₀ 0 hA₀ hc₁ ((p₁ : ℝ) - p₀) hA₁ hp hn (by ring)
    (by have : (p₀ : ℝ) < Fintype.card ι := Nat.cast_lt.mpr hp₀; linarith) hR₀ hR₁]
  congr 2; ring
private lemma mul_b01n_cancel {a b p₁ p₂ d₁ d₂ r₁ r₂ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hp : p₁ * p₂ = 1) : (b / a * p₁ * d₁ * r₁) * (a / b * p₂ * d₂ * r₂) = (d₁ * d₂) * r₁ * r₂ := by
  calc _ = ((b / a) * (a / b)) * (p₁ * p₂) * (d₁ * d₂) * r₁ * r₂ := by ring
    _ = _ := by rw [div_mul_div_cancel₀ ha, div_self hb, one_mul, hp, one_mul]
/-- In `B₁₀^N(y) * B₀₁^N(y_ts)` with `q₀ - p₀ = q₁ - p₁`, both `c₀, c₁` and `(2 * π)` cancel. -/
theorem linearModelB10N_mul_linearModelB01N_eq {ι ι_ts : Type*} [Fintype ι] [Fintype ι_ts]
    {p₀ p₁ : ℕ} {c₀ c₁ : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (q₀ q₁ : ℝ)
    {A₀ : Matrix ι (Fin p₀) ℝ} (hA₀ : (gramMatrix A₀).PosDef)
    {A₁ : Matrix ι (Fin p₁) ℝ} (hA₁ : (gramMatrix A₁).PosDef)
    {A₀_ts : Matrix ι_ts (Fin p₀) ℝ} (hA₀_ts : (gramMatrix A₀_ts).PosDef)
    {A₁_ts : Matrix ι_ts (Fin p₁) ℝ} (hA₁_ts : (gramMatrix A₁_ts).PosDef)
    {y : ι → ℝ} {y_ts : ι_ts → ℝ} (hsub : q₀ - p₀ = q₁ - p₁)
    (hq : (p₀ : ℝ) < (Fintype.card ι : ℝ) + q₀)
    (hq_ts : (p₀ : ℝ) < (Fintype.card ι_ts : ℝ) + q₀)
    (hR₀ : 0 < olsObjective A₀ y (multipleOlsEstimate A₀ y))
    (hR₁ : 0 < olsObjective A₁ y (multipleOlsEstimate A₁ y))
    (hR₀_ts : 0 < olsObjective A₀_ts y_ts (multipleOlsEstimate A₀_ts y_ts))
    (hR₁_ts : 0 < olsObjective A₁_ts y_ts (multipleOlsEstimate A₁_ts y_ts)) :
    linearModelB10N c₁ q₁ A₁ c₀ q₀ A₀ y * linearModelB01N c₀ q₀ A₀_ts c₁ q₁ A₁_ts y_ts =
      (((gramMatrix A₀).det / (gramMatrix A₁).det) *
          ((gramMatrix A₁_ts).det / (gramMatrix A₀_ts).det)) ^ ((1 : ℝ) / 2) *
        (olsObjective A₀ y (multipleOlsEstimate A₀ y) ^ (((Fintype.card ι : ℝ) + q₀ - p₀) / 2) /
          olsObjective A₁ y (multipleOlsEstimate A₁ y) ^
            (((Fintype.card ι : ℝ) + q₁ - p₁) / 2)) *
        (olsObjective A₁_ts y_ts (multipleOlsEstimate A₁_ts y_ts) ^
            (((Fintype.card ι_ts : ℝ) + q₁ - p₁) / 2) /
          olsObjective A₀_ts y_ts (multipleOlsEstimate A₀_ts y_ts) ^
            (((Fintype.card ι_ts : ℝ) + q₀ - p₀) / 2)) := by
  rw [linearModelB10N_eq_B01N_swap,
    linearModelB01N_eq_of_sub_eq c₁ q₁ hA₁ hc₀ q₀ hA₀ hsub.symm (by linarith) hR₁ hR₀,
    linearModelB01N_eq_of_sub_eq c₀ q₀ hA₀_ts hc₁ q₁ hA₁_ts hsub hq_ts hR₀_ts hR₁_ts,
    mul_b01n_cancel hc₀ hc₁ (by rw [← rpow_add (by positivity),
      show ((p₁ : ℝ) - p₀) / 2 + ((p₀ : ℝ) - p₁) / 2 = 0 by ring, rpow_zero]),
    ← mul_rpow (div_nonneg hA₀.det_pos.le hA₁.det_pos.le)
      (div_nonneg hA₁_ts.det_pos.le hA₀_ts.det_pos.le)]
/-- For the Reference prior (`q₀ = q₁ = 0`) with `p₀ = 1`, `p₁ = 2`, `n = 3`,
$\Gamma(1) / \Gamma(1/2) = 1 / \sqrt{\pi} \neq 1$. -/
theorem gamma_one_div_gamma_one_half_ne_one :
    Gamma 1 / Gamma (1 / 2) = 1 / √π ∧ Gamma 1 / Gamma (1 / 2) ≠ 1 := by
  rw [Gamma_one, Gamma_one_half_eq]; refine ⟨rfl, fun h ↦ ?_⟩
  have hsq : √π = 1 := by field_simp [(by positivity : √π ≠ 0)] at h; exact h.symm
  have := congrArg (fun x : ℝ ↦ x ^ 2) hsq; rw [sq_sqrt pi_pos.le, one_pow] at this
  linarith [pi_gt_three]
/-- Reference-prior counterexample (`q₀ = q₁ = 0`, `c₀ = c₁ = 1`, `y = ![1, -1, 0]`) for nested
full-rank matrices `A₀ : Matrix (Fin 3) (Fin 1) ℝ`, `A₁ : Matrix (Fin 3) (Fin 2) ℝ`:
`linearModelB01N 1 0 A₀ 1 0 A₁ y = 1 / (π * √3)`, differing from the `[4π]` formula. -/
theorem linearModelB01N_refPrior_fin_three_counterexample :
    let A₀ : Matrix (Fin 3) (Fin 1) ℝ := ![![1], ![1], ![1]]
    let A₁ : Matrix (Fin 3) (Fin 2) ℝ := ![![1, 0], ![1, 0], ![0, 1]]
    let y : Fin 3 → ℝ := ![1, -1, 0]
    let R₀ := olsObjective A₀ y (multipleOlsEstimate A₀ y)
    let R₁ := olsObjective A₁ y (multipleOlsEstimate A₁ y)
    (gramMatrix A₀).PosDef ∧ (gramMatrix A₁).PosDef ∧ 0 < R₀ ∧ 0 < R₁ ∧
      linearModelB01N 1 0 A₀ 1 0 A₁ y = 1 / (π * √3) ∧
      linearModelB01N 1 0 A₀ 1 0 A₁ y ≠
        √((4 * π) ^ ((1 : ℝ) - 2) * ((gramMatrix A₁).det / (gramMatrix A₀).det) *
          (R₁ ^ ((3 : ℝ) + 0 - 2) / R₀ ^ ((3 : ℝ) + 0 - 1))) := by
  intro A₀ A₁ y R₀ R₁
  have hA₀ : (gramMatrix A₀).PosDef := by
    rw [posDef_gramMatrix_iff_injective]; intro u v huv; ext j; fin_cases j
    simpa [Matrix.mulVec, dotProduct, A₀] using congrFun huv 0
  have hA₁ : (gramMatrix A₁).PosDef := by
    rw [posDef_gramMatrix_iff_injective]; intro u v huv; ext j; fin_cases j
    · simpa [Matrix.mulVec, dotProduct, A₁] using congrFun huv 0
    · simpa [Matrix.mulVec, dotProduct, A₁] using congrFun huv 2
  have hdet₀ : (gramMatrix A₀).det = 3 := by
    rw [Matrix.det_fin_one, gramMatrix_apply, Fin.sum_univ_three]; norm_num [A₀]
  have hdet₁ : (gramMatrix A₁).det = 2 := by
    rw [Matrix.det_fin_two]; simp only [gramMatrix_apply, Fin.sum_univ_three]; norm_num [A₁]
  have hest₀ : multipleOlsEstimate A₀ y = 0 := by
    symm; rw [← isMinOn_olsObjective_iff_eq_multipleOlsEstimate (by rw [hdet₀]; norm_num),
      isMinOn_olsObjective_iff_normalEq, Matrix.mulVec_zero]
    ext j; fin_cases j; simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]
    norm_num [A₀, y]
  have hest₁ : multipleOlsEstimate A₁ y = 0 := by
    symm; rw [← isMinOn_olsObjective_iff_eq_multipleOlsEstimate (by rw [hdet₁]; norm_num),
      isMinOn_olsObjective_iff_normalEq, Matrix.mulVec_zero]
    ext j; fin_cases j <;>
      (simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]
       norm_num [A₁, y])
  have hR₀_eq : R₀ = 2 := by simp [R₀, hest₀, Fin.sum_univ_three, y]; norm_num
  have hR₁_eq : R₁ = 2 := by simp [R₁, hest₁, Fin.sum_univ_three, y]; norm_num
  have hR₀_pos : 0 < R₀ := by rw [hR₀_eq]; norm_num
  have hR₁_pos : 0 < R₁ := by rw [hR₁_eq]; norm_num
  have hB : linearModelB01N 1 0 A₀ 1 0 A₁ y = 1 / (π * √3) := by
    rw [linearModelB01N_eq 1 0 hA₀ one_ne_zero 0 hA₁ (by norm_num) (by norm_num) hR₀_pos hR₁_pos]
    simp only [Fintype.card_fin, Nat.cast_ofNat, Nat.cast_one]
    rw [hdet₀, hdet₁, show olsObjective A₀ y (multipleOlsEstimate A₀ y) = 2 from hR₀_eq,
      show olsObjective A₁ y (multipleOlsEstimate A₁ y) = 2 from hR₁_eq]
    norm_num [Gamma_one, Gamma_one_half_eq]
    rw [show π ^ (-(1 / 2 : ℝ)) = (√π)⁻¹ by rw [rpow_neg pi_pos.le, ← sqrt_eq_rpow],
      show ((2 : ℝ) / 3) ^ (1 / 2 : ℝ) = √2 / √3 by rw [← sqrt_eq_rpow, sqrt_div zero_le_two],
      show (2 : ℝ) ^ (1 / 2 : ℝ) = √2 by rw [← sqrt_eq_rpow]]
    field_simp [(by positivity : √π ≠ 0), (by positivity : √2 ≠ 0), (by positivity : √3 ≠ 0)]
    rw [sq_sqrt zero_le_two, sq_sqrt pi_pos.le]; ring
  refine ⟨hA₀, hA₁, hR₀_pos, hR₁_pos, hB, fun heq ↦ ?_⟩
  rw [hB, hdet₀, hdet₁, hR₀_eq, hR₁_eq] at heq; norm_num at heq
  rw [show √((4 * π) ^ (-1 : ℝ)) * (√2 / √3) * (√2)⁻¹ = 1 / (2 * √π * √3) by
    rw [rpow_neg_one, sqrt_inv, sqrt_mul (by positivity), show √(4 : ℝ) = √((2 : ℝ) ^ 2) by
      norm_num, sqrt_sq zero_le_two]
    field_simp [(by positivity : √π ≠ 0), (by positivity : √2 ≠ 0),
      (by positivity : √3 ≠ 0)]] at heq
  have hpi_sq := congrArg (fun x : ℝ ↦ x ^ 2) (by
    field_simp [pi_ne_zero, (by positivity : √π ≠ 0), (by positivity : √3 ≠ 0)] at heq; linarith :
    π = 2 * √π)
  rw [mul_pow, sq_sqrt pi_pos.le] at hpi_sq; have : π = 4 := by nlinarith [pi_gt_three]
  linarith [pi_lt_four]
/-- Dimensional replication determinant cancellation between full-sample and training-sample Gram
matrices. -/
theorem det_ratio_mul_training_eq_rpow {ι ι_ts : Type*} {p₀ p₁ : ℕ}
    {A₀ : Matrix ι (Fin p₀) ℝ} {A₁ : Matrix ι (Fin p₁) ℝ}
    {A₀_ts : Matrix ι_ts (Fin p₀) ℝ} {A₁_ts : Matrix ι_ts (Fin p₁) ℝ}
    [Fintype ι] [Fintype ι_ts] {n n01 : ℝ} (hn : 0 < n) (hn01 : 0 < n01)
    (hA₀_ts : (gramMatrix A₀_ts).det ≠ 0) (hA₁_ts : (gramMatrix A₁_ts).det ≠ 0)
    (hrep₀ : gramMatrix A₀ = (n / n01) • gramMatrix A₀_ts)
    (hrep₁ : gramMatrix A₁ = (n / n01) • gramMatrix A₁_ts) (hp : p₀ ≤ p₁) :
    ((gramMatrix A₁).det / (gramMatrix A₀).det) *
        ((gramMatrix A₀_ts).det / (gramMatrix A₁_ts).det) = (n / n01) ^ (p₁ - p₀) := by
  have hc_pos := div_pos hn hn01
  rw [hrep₀, hrep₁, Matrix.det_smul, Matrix.det_smul, Fintype.card_fin, Fintype.card_fin]
  field_simp [hA₀_ts, hA₁_ts, (pow_ne_zero p₀ hc_pos.ne')]; rw [← pow_add, Nat.add_sub_of_le hp]
/-- Square-root dimensional replication determinant identity `(n / n01) ^ ((p₁ - p₀) / 2)`. -/
theorem linearModel_det_sqrt_replication {ι ι_ts : Type*} {p₀ p₁ : ℕ}
    {A₀ : Matrix ι (Fin p₀) ℝ} {A₁ : Matrix ι (Fin p₁) ℝ}
    {A₀_ts : Matrix ι_ts (Fin p₀) ℝ} {A₁_ts : Matrix ι_ts (Fin p₁) ℝ}
    [Fintype ι] [Fintype ι_ts] {n n01 : ℝ} (hn : 0 < n) (hn01 : 0 < n01)
    (hA₀_ts : 0 < (gramMatrix A₀_ts).det) (hA₁_ts : 0 < (gramMatrix A₁_ts).det)
    (hrep₀ : gramMatrix A₀ = (n / n01) • gramMatrix A₀_ts)
    (hrep₁ : gramMatrix A₁ = (n / n01) • gramMatrix A₁_ts) (hp : p₀ ≤ p₁) :
    (((gramMatrix A₁).det / (gramMatrix A₀).det) *
        ((gramMatrix A₀_ts).det / (gramMatrix A₁_ts).det)) ^ ((1 : ℝ) / 2) =
      (n / n01) ^ (((p₁ : ℝ) - p₀) / 2) := by
  rw [det_ratio_mul_training_eq_rpow hn hn01 hA₀_ts.ne' hA₁_ts.ne' hrep₀ hrep₁ hp,
    ← rpow_natCast (n / n01) (p₁ - p₀), ← rpow_mul (div_nonneg hn.le hn01.le), Nat.cast_sub hp]
  congr 1; ring

end GeneralLinearModel

/-! ### Part 2: The One-Way Layout (ANOVA, Sections 2.4.2–2.4.5) -/

section OneWayANOVA
/-- Observation index type `Σ i : Fin m, Fin (sizes i)` for `m` groups of sizes `sizes i`. -/
abbrev AnovaObs {m : ℕ} (sizes : Fin m → ℕ) : Type := Σ i : Fin m, Fin (sizes i)
/-- Total sample size $n = \sum_{i=1}^m n_i$ in a one-way ANOVA layout. -/
def anovaTotalSize {m : ℕ} (sizes : Fin m → ℕ) : ℕ := ∑ i : Fin m, sizes i
lemma anovaTotalSize_def {m : ℕ} (sizes : Fin m → ℕ) :
    anovaTotalSize sizes = ∑ i : Fin m, sizes i := rfl
lemma card_anovaObs {m : ℕ} (sizes : Fin m → ℕ) :
    Fintype.card (AnovaObs sizes) = anovaTotalSize sizes := by simp [AnovaObs, anovaTotalSize]
/-- Reduced-model ($M_0$) $n \times 1$ all-ones design matrix for one-way ANOVA. -/
def anovaDesign0 {m : ℕ} (sizes : Fin m → ℕ) : Matrix (AnovaObs sizes) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1
lemma anovaDesign0_apply {m : ℕ} (sizes : Fin m → ℕ) (p : AnovaObs sizes) (j : Fin 1) :
    anovaDesign0 sizes p j = 1 := rfl
/-- Full-model ($M_1$) $n \times m$ group-indicator design matrix for one-way ANOVA. -/
def anovaDesign1 {m : ℕ} (sizes : Fin m → ℕ) : Matrix (AnovaObs sizes) (Fin m) ℝ :=
  Matrix.of fun p j ↦ if p.1 = j then 1 else 0
lemma anovaDesign1_apply {m : ℕ} (sizes : Fin m → ℕ) (p : AnovaObs sizes) (j : Fin m) :
    anovaDesign1 sizes p j = if p.1 = j then 1 else 0 := rfl
/-- Nesting relation `anovaDesign0 sizes = anovaDesign1 sizes * allOnes` ($M_0 \subset M_1$). -/
theorem anovaDesign0_eq_anovaDesign1_mul {m : ℕ} (sizes : Fin m → ℕ) :
    anovaDesign0 sizes = anovaDesign1 sizes * Matrix.of fun (_ : Fin m) (_ : Fin 1) ↦ (1 : ℝ) := by
  ext p j; rw [Matrix.mul_apply, anovaDesign0_apply]; simp [anovaDesign1_apply]
/-- Gram matrix of `anovaDesign0 sizes` is the $1 \times 1$ matrix with entry $n = \sum_i n_i$. -/
theorem gramMatrix_anovaDesign0 {m : ℕ} (sizes : Fin m → ℕ) :
    gramMatrix (anovaDesign0 sizes) = Matrix.of fun _ _ ↦ (anovaTotalSize sizes : ℝ) := by
  ext i j; rw [gramMatrix_apply]; simp [anovaDesign0_apply, anovaTotalSize]
/-- Determinant $\det(A_0^T A_0) = n$ for the reduced one-way ANOVA model. -/
theorem det_gramMatrix_anovaDesign0 {m : ℕ} (sizes : Fin m → ℕ) :
    (gramMatrix (anovaDesign0 sizes)).det = (anovaTotalSize sizes : ℝ) := by
  rw [Matrix.det_fin_one, gramMatrix_anovaDesign0]; rfl
/-- Positive definiteness of `gramMatrix (anovaDesign0 sizes)` when `0 < anovaTotalSize sizes`. -/
theorem posDef_gramMatrix_anovaDesign0 {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < anovaTotalSize sizes) : (gramMatrix (anovaDesign0 sizes)).PosDef := by
  rw [posDef_gramMatrix_iff_injective]
  obtain ⟨p₀⟩ := Fintype.card_pos_iff.mp (by rwa [card_anovaObs])
  intro u v huv; ext j; fin_cases j
  simpa [Matrix.mulVec, dotProduct, anovaDesign0_apply] using congrFun huv p₀
/-- Gram matrix of `anovaDesign1 sizes` is $\mathrm{diag}(n_1, \dots, n_m)$. -/
theorem gramMatrix_anovaDesign1 {m : ℕ} (sizes : Fin m → ℕ) :
    gramMatrix (anovaDesign1 sizes) = Matrix.diagonal fun i : Fin m ↦ (sizes i : ℝ) := by
  ext j k; rw [gramMatrix_apply, Matrix.diagonal_apply, Fintype.sum_sigma]
  simp only [anovaDesign1_apply]; by_cases hjk : j = k
  · subst hjk; simp
  · rw [ite_eq_right hjk]; refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl, ite_eq_right hjk, mul_zero]
    · rw [ite_eq_right hij, zero_mul]
/-- Determinant $\det(A_1^T A_1) = \prod_{i=1}^m n_i$ for the full one-way ANOVA model. -/
theorem det_gramMatrix_anovaDesign1 {m : ℕ} (sizes : Fin m → ℕ) :
    (gramMatrix (anovaDesign1 sizes)).det = ∏ i : Fin m, (sizes i : ℝ) := by
  rw [gramMatrix_anovaDesign1, Matrix.det_diagonal]
/-- Positive definiteness of `gramMatrix (anovaDesign1 sizes)` when every group size is positive. -/
theorem posDef_gramMatrix_anovaDesign1 {m : ℕ} {sizes : Fin m → ℕ}
    (hsizes : ∀ i, 0 < sizes i) : (gramMatrix (anovaDesign1 sizes)).PosDef := by
  rw [posDef_gramMatrix_iff_injective]; intro u v huv; ext j
  simpa [Matrix.mulVec, dotProduct, anovaDesign1_apply] using congrFun huv ⟨j, ⟨0, hsizes j⟩⟩
/-- Exact determinant ratio $|A_1^T A_1| / |A_0^T A_0| = (\prod_{i=1}^m n_i) / n$ across the
`m` groups. -/
theorem det_anovaDesign1_div_det_anovaDesign0 {m : ℕ} (sizes : Fin m → ℕ) :
    (gramMatrix (anovaDesign1 sizes)).det / (gramMatrix (anovaDesign0 sizes)).det =
      (∏ i : Fin m, (sizes i : ℝ)) / (anovaTotalSize sizes : ℝ) := by
  rw [det_gramMatrix_anovaDesign1, det_gramMatrix_anovaDesign0]
/-- Grand sample mean $\bar{y} = n^{-1} \sum_{i,k} y_{ik}$. -/
def anovaGrandMean {m : ℕ} (sizes : Fin m → ℕ) (y : AnovaObs sizes → ℝ) : ℝ :=
  (∑ p : AnovaObs sizes, y p) / (anovaTotalSize sizes : ℝ)
/-- Group sample mean $\bar{y}_i = n_i^{-1} \sum_{k=1}^{n_i} y_{ik}$. -/
def anovaGroupMean {m : ℕ} (sizes : Fin m → ℕ) (y : AnovaObs sizes → ℝ) (i : Fin m) : ℝ :=
  (∑ k : Fin (sizes i), y ⟨i, k⟩) / (sizes i : ℝ)
/-- Null-model residual sum of squares $R_0(y) = \sum_{i,k} (y_{ik} - \bar{y})^2$. -/
def anovaR0 {m : ℕ} (sizes : Fin m → ℕ) (y : AnovaObs sizes → ℝ) : ℝ :=
  ∑ p : AnovaObs sizes, (y p - anovaGrandMean sizes y) ^ 2
/-- Alternative-model residual sum of squares $R_1(y) = \sum_{i,k} (y_{ik} - \bar{y}_i)^2$. -/
def anovaR1 {m : ℕ} (sizes : Fin m → ℕ) (y : AnovaObs sizes → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ k : Fin (sizes i), (y ⟨i, k⟩ - anovaGroupMean sizes y i) ^ 2
/-- Between-group sum of squares $\sum_{i=1}^m n_i (\bar{y}_i - \bar{y})^2$. -/
def anovaBetweenSS {m : ℕ} (sizes : Fin m → ℕ) (y : AnovaObs sizes → ℝ) : ℝ :=
  ∑ i : Fin m, (sizes i : ℝ) * (anovaGroupMean sizes y i - anovaGrandMean sizes y) ^ 2
lemma anovaR0_nonneg {m : ℕ} (sizes : Fin m → ℕ) (y : AnovaObs sizes → ℝ) :
    0 ≤ anovaR0 sizes y := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
lemma anovaR1_nonneg {m : ℕ} (sizes : Fin m → ℕ) (y : AnovaObs sizes → ℝ) :
    0 ≤ anovaR1 sizes y := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
lemma anovaBetweenSS_nonneg {m : ℕ} (sizes : Fin m → ℕ) (y : AnovaObs sizes → ℝ) :
    0 ≤ anovaBetweenSS sizes y :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
/-- OLS estimator for `anovaDesign0 sizes` is the constant grand mean vector. -/
theorem multipleOlsEstimate_anovaDesign0 {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < anovaTotalSize sizes) (y : AnovaObs sizes → ℝ) :
    multipleOlsEstimate (anovaDesign0 sizes) y = fun _ ↦ anovaGrandMean sizes y := by
  symm; rw [← isMinOn_olsObjective_iff_eq_multipleOlsEstimate (by
    rw [det_gramMatrix_anovaDesign0, isUnit_iff_ne_zero]; exact Nat.cast_ne_zero.mpr hn.ne'),
    isMinOn_olsObjective_iff_normalEq]
  ext j; fin_cases j; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, gramMatrix_anovaDesign0]
  simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, anovaDesign0_apply,
    one_mul, anovaGrandMean]; exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')
/-- OLS objective at `multipleOlsEstimate (anovaDesign0 sizes) y` equals `anovaR0 sizes y`. -/
theorem olsObjective_anovaDesign0_eq_anovaR0 {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < anovaTotalSize sizes) (y : AnovaObs sizes → ℝ) :
    olsObjective (anovaDesign0 sizes) y (multipleOlsEstimate (anovaDesign0 sizes) y) =
      anovaR0 sizes y := by
  rw [olsObjective_def, multipleOlsEstimate_anovaDesign0 hn y, anovaR0]
  exact Finset.sum_congr rfl fun p _ ↦ by simp [Matrix.mulVec, dotProduct, anovaDesign0_apply]
/-- OLS estimator for `anovaDesign1 sizes` is the vector of group means. -/
theorem multipleOlsEstimate_anovaDesign1 {m : ℕ} {sizes : Fin m → ℕ}
    (hsizes : ∀ i, 0 < sizes i) (y : AnovaObs sizes → ℝ) :
    multipleOlsEstimate (anovaDesign1 sizes) y = anovaGroupMean sizes y := by
  symm; rw [← isMinOn_olsObjective_iff_eq_multipleOlsEstimate
    (posDef_gramMatrix_anovaDesign1 hsizes).det_pos.ne'.isUnit, isMinOn_olsObjective_iff_normalEq]
  ext i; rw [gramMatrix_anovaDesign1, Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct,
    Fintype.sum_sigma]
  simp only [Matrix.transpose_apply, anovaDesign1_apply, ite_mul, one_mul, zero_mul, anovaGroupMean]
  rw [Finset.sum_eq_single i (fun x _ hxi ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right hxi)
    (fun h ↦ (h (Finset.mem_univ i)).elim), Finset.sum_congr rfl fun _ _ ↦ ite_eq_left rfl]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hsizes i).ne')
/-- OLS objective at `multipleOlsEstimate (anovaDesign1 sizes) y` equals `anovaR1 sizes y`. -/
theorem olsObjective_anovaDesign1_eq_anovaR1 {m : ℕ} {sizes : Fin m → ℕ}
    (hsizes : ∀ i, 0 < sizes i) (y : AnovaObs sizes → ℝ) :
    olsObjective (anovaDesign1 sizes) y (multipleOlsEstimate (anovaDesign1 sizes) y) =
      anovaR1 sizes y := by
  rw [olsObjective_def, multipleOlsEstimate_anovaDesign1 hsizes y, anovaR1, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by
    simp [Matrix.mulVec, dotProduct, anovaDesign1_apply]
private lemma sum_sub_anovaGroupMean {m : ℕ} {sizes : Fin m → ℕ}
    (hsizes : ∀ i, 0 < sizes i) (y : AnovaObs sizes → ℝ) (i : Fin m) :
    (∑ k : Fin (sizes i), (y ⟨i, k⟩ - anovaGroupMean sizes y i)) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    anovaGroupMean, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hsizes i).ne'), sub_self]
/-- Exact one-way ANOVA orthogonal decomposition
$R_0(y) = R_1(y) + \sum_{i=1}^m n_i (\bar{y}_i - \bar{y})^2$. -/
theorem anovaR0_eq_anovaR1_add_betweenSS {m : ℕ} {sizes : Fin m → ℕ}
    (hsizes : ∀ i, 0 < sizes i) (y : AnovaObs sizes → ℝ) :
    anovaR0 sizes y = anovaR1 sizes y + anovaBetweenSS sizes y := by
  rw [anovaR0, Fintype.sum_sigma]
  have hgroup : ∀ i : Fin m, (∑ k : Fin (sizes i), (y ⟨i, k⟩ - anovaGrandMean sizes y) ^ 2) =
      (∑ k : Fin (sizes i), (y ⟨i, k⟩ - anovaGroupMean sizes y i) ^ 2) +
        (sizes i : ℝ) * (anovaGroupMean sizes y i - anovaGrandMean sizes y) ^ 2 := fun i ↦ by
    have hpt : ∀ k : Fin (sizes i), (y ⟨i, k⟩ - anovaGrandMean sizes y) ^ 2 =
        (y ⟨i, k⟩ - anovaGroupMean sizes y i) ^ 2 + 2 * (anovaGroupMean sizes y i -
          anovaGrandMean sizes y) * (y ⟨i, k⟩ - anovaGroupMean sizes y i) +
          (anovaGroupMean sizes y i - anovaGrandMean sizes y) ^ 2 := fun k ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, sum_sub_anovaGroupMean hsizes y i,
      mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hgroup, Finset.sum_add_distrib]; rfl
/-- Residual sum of squares monotonicity $R_1(y) \le R_0(y)$ in one-way ANOVA. -/
theorem anovaR1_le_anovaR0 {m : ℕ} {sizes : Fin m → ℕ}
    (hsizes : ∀ i, 0 < sizes i) (y : AnovaObs sizes → ℝ) : anovaR1 sizes y ≤ anovaR0 sizes y := by
  rw [anovaR0_eq_anovaR1_add_betweenSS hsizes y]
  exact le_add_of_nonneg_right (anovaBetweenSS_nonneg sizes y)
/-- Positivity of $R_1(y)$ forces at least one group to have size $\ge 2$, hence $m < n$. -/
theorem anovaTotalSize_gt_of_anovaR1_pos {m : ℕ} {sizes : Fin m → ℕ}
    (hsizes : ∀ i, 0 < sizes i) {y : AnovaObs sizes → ℝ} (hR₁ : 0 < anovaR1 sizes y) :
    m < anovaTotalSize sizes := by
  by_contra hle; push Not at hle
  have hall : ∀ i : Fin m, sizes i = 1 := fun i ↦ by
    by_contra hne; have hlt := Finset.sum_lt_sum (f := fun _ ↦ 1) (g := sizes)
      (fun j _ ↦ hsizes j) ⟨i, Finset.mem_univ i, by have := hsizes i; omega⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hlt
    rw [← anovaTotalSize_def] at hlt; omega
  have hzero : anovaR1 sizes y = 0 := Finset.sum_eq_zero fun i _ ↦ by
    let he : Fin (sizes i) ≃ Fin 1 := finCongr (hall i)
    rw [← Equiv.sum_comp he.symm (fun k ↦ (y ⟨i, k⟩ - anovaGroupMean sizes y i) ^ 2),
      Fin.sum_univ_one, show anovaGroupMean sizes y i = y ⟨i, he.symm 0⟩ by
        rw [anovaGroupMean, ← Equiv.sum_comp he.symm (fun k ↦ y ⟨i, k⟩), Fin.sum_univ_one,
          show (sizes i : ℝ) = 1 by rw [hall i, Nat.cast_one], div_one], sub_self, sq, mul_zero]
  linarith
/-- One-way ANOVA $F$-statistic $F_y = \frac{(R_0 - R_1) / (m - 1)}{R_1 / (n - m)}$. -/
def anovaFStat {m : ℕ} (sizes : Fin m → ℕ) (y : AnovaObs sizes → ℝ) : ℝ :=
  ((anovaR0 sizes y - anovaR1 sizes y) / ((m : ℝ) - 1)) /
    (anovaR1 sizes y / ((anovaTotalSize sizes : ℝ) - m))
lemma anovaFStat_nonneg {m : ℕ} {sizes : Fin m → ℕ} (hm : 2 ≤ m)
    (hsizes : ∀ i, 0 < sizes i) (hn : m ≤ anovaTotalSize sizes) (y : AnovaObs sizes → ℝ) :
    0 ≤ anovaFStat sizes y := by
  have : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  exact div_nonneg (div_nonneg (sub_nonneg.mpr (anovaR1_le_anovaR0 hsizes y)) (by linarith))
    (div_nonneg (anovaR1_nonneg sizes y) (sub_nonneg.mpr (Nat.cast_le.mpr hn)))
/-- Equivalence of `anovaFStat sizes y` and
`linearModelFStat (anovaDesign0 sizes) (anovaDesign1 sizes) y`. -/
theorem anovaFStat_eq_linearModelFStat {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 1 ≤ m) (hsizes : ∀ i, 0 < sizes i) (y : AnovaObs sizes → ℝ) :
    anovaFStat sizes y = linearModelFStat (anovaDesign0 sizes) (anovaDesign1 sizes) y := by
  have hn_pos : 0 < anovaTotalSize sizes :=
    Finset.sum_pos (fun i _ ↦ hsizes i) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  rw [anovaFStat, linearModelFStat, olsObjective_anovaDesign0_eq_anovaR0 hn_pos,
    olsObjective_anovaDesign1_eq_anovaR1 hsizes, card_anovaObs]; simp only [Nat.cast_one]
/-- Exact ANOVA residual-ratio identity $R_0(y) / R_1(y) = 1 + \frac{m - 1}{n - m} F_y$. -/
theorem anovaR0_div_anovaR1_eq_one_add_mul_anovaFStat {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 2 ≤ m) (hsizes : ∀ i, 0 < sizes i) {y : AnovaObs sizes → ℝ} (hR₁ : 0 < anovaR1 sizes y) :
    anovaR0 sizes y / anovaR1 sizes y =
      1 + ((m : ℝ) - 1) / ((anovaTotalSize sizes : ℝ) - m) * anovaFStat sizes y := by
  have hmn : (m : ℝ) < anovaTotalSize sizes :=
    Nat.cast_lt.mpr (anovaTotalSize_gt_of_anovaR1_pos hsizes hR₁)
  have hm2 : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  rw [anovaFStat]; field_simp [hR₁.ne', (by linarith : (m : ℝ) - 1 ≠ 0),
    (by linarith : (anovaTotalSize sizes : ℝ) - m ≠ 0)]; ring
/-- Minimal training sample group sizes for one-way ANOVA: `2` in group `j` and `1` elsewhere. -/
def anovaTrainingSizes {m : ℕ} (j : Fin m) : Fin m → ℕ := fun i ↦ if i = j then 2 else 1
lemma anovaTrainingSizes_pos {m : ℕ} (j i : Fin m) : 0 < anovaTrainingSizes j i := by
  rw [anovaTrainingSizes]; split_ifs <;> omega
lemma anovaTotalSize_anovaTrainingSizes {m : ℕ} (j : Fin m) :
    anovaTotalSize (anovaTrainingSizes j) = m + 1 := by
  rw [anovaTotalSize]
  have hsplit : ∀ i : Fin m, anovaTrainingSizes j i = 1 + if i = j then 1 else 0 := fun i ↦ by
    rw [anovaTrainingSizes]; split_ifs <;> omega
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ]; simp
/-- Minimal training sample Gram determinant $\det(A_0(\ell)^T A_0(\ell)) = m + 1$. -/
theorem det_gramMatrix_anovaDesign0_training {m : ℕ} (j : Fin m) :
    (gramMatrix (anovaDesign0 (anovaTrainingSizes j))).det = (m : ℝ) + 1 := by
  rw [det_gramMatrix_anovaDesign0, anovaTotalSize_anovaTrainingSizes, Nat.cast_add, Nat.cast_one]
/-- Minimal training sample Gram determinant $\det(A_1(\ell)^T A_1(\ell)) = 2$. -/
theorem det_gramMatrix_anovaDesign1_training {m : ℕ} (j : Fin m) :
    (gramMatrix (anovaDesign1 (anovaTrainingSizes j))).det = 2 := by
  rw [det_gramMatrix_anovaDesign1, Finset.prod_eq_single j
    (fun i _ hij ↦ by simp [anovaTrainingSizes, hij]) (fun h ↦ (h (Finset.mem_univ j)).elim)]
  simp [anovaTrainingSizes]
/-- Spiegelhalter--Smith minimal-training constant ratio
$(\det(A_0(\ell)^T A_0(\ell)) / \det(A_1(\ell)^T A_1(\ell)))^{1/2} = ((m + 1) / 2)^{1/2}$. -/
theorem spiegelhalterSmith_anova_constant_ratio {m : ℕ} (j : Fin m) :
    ((gramMatrix (anovaDesign0 (anovaTrainingSizes j))).det /
        (gramMatrix (anovaDesign1 (anovaTrainingSizes j))).det) ^ ((1 : ℝ) / 2) =
      (((m : ℝ) + 1) / 2) ^ ((1 : ℝ) / 2) := by
  rw [det_gramMatrix_anovaDesign0_training, det_gramMatrix_anovaDesign1_training]
/-- Canonical equal-group-mean minimal training sample with group mean `ybarS` in every group
and symmetric spread `± d` in the size-two group `j`. -/
def anovaEqualMeanWitness {m : ℕ} (j : Fin m) (ybarS d : ℝ) :
    AnovaObs (anovaTrainingSizes j) → ℝ :=
  fun p ↦ ybarS + if p.1 = j then (if p.2.1 = 0 then d else -d) else 0
private lemma sum_anovaTrainingSizes {m : ℕ} (j i : Fin m) (f : Fin (anovaTrainingSizes j i) → ℝ) :
    (∑ k : Fin (anovaTrainingSizes j i), f k) =
      if h : i = j then
        f ⟨0, by simp [anovaTrainingSizes, h]⟩ + f ⟨1, by simp [anovaTrainingSizes, h]⟩
      else f ⟨0, anovaTrainingSizes_pos j i⟩ := by
  split_ifs with h
  · subst h
    let he : Fin (anovaTrainingSizes i i) ≃ Fin 2 := finCongr (by simp [anovaTrainingSizes])
    rw [← Equiv.sum_comp he.symm f, Fin.sum_univ_two]; rfl
  · let he : Fin (anovaTrainingSizes j i) ≃ Fin 1 := finCongr (by simp [anovaTrainingSizes, h])
    rw [← Equiv.sum_comp he.symm f, Fin.sum_univ_one]; rfl
theorem anovaGroupMean_anovaEqualMeanWitness {m : ℕ} (j : Fin m) (ybarS d : ℝ) (i : Fin m) :
    anovaGroupMean (anovaTrainingSizes j) (anovaEqualMeanWitness j ybarS d) i = ybarS := by
  rw [anovaGroupMean, sum_anovaTrainingSizes]; split_ifs with h
  · subst h; simp [anovaEqualMeanWitness, anovaTrainingSizes]; ring
  · simp [anovaEqualMeanWitness, h, show (anovaTrainingSizes j i : ℝ) = 1 by
      simp [anovaTrainingSizes, h]]
theorem anovaGrandMean_anovaEqualMeanWitness {m : ℕ} (hm : 0 < m) (j : Fin m) (ybarS d : ℝ) :
    anovaGrandMean (anovaTrainingSizes j) (anovaEqualMeanWitness j ybarS d) = ybarS := by
  have hgrp : ∀ i : Fin m,
      (∑ k : Fin (anovaTrainingSizes j i), anovaEqualMeanWitness j ybarS d ⟨i, k⟩) =
        (anovaTrainingSizes j i : ℝ) * ybarS := fun i ↦ by
    have hm_eq := anovaGroupMean_anovaEqualMeanWitness j ybarS d i
    rw [anovaGroupMean, div_eq_iff (Nat.cast_ne_zero.mpr (anovaTrainingSizes_pos j i).ne')] at hm_eq
    linarith [mul_comm ybarS (anovaTrainingSizes j i : ℝ)]
  rw [anovaGrandMean, Fintype.sum_sigma]; simp_rw [hgrp, ← Finset.sum_mul, ← Nat.cast_sum,
    ← anovaTotalSize_def, anovaTotalSize_anovaTrainingSizes, Nat.cast_add, Nat.cast_one]
  exact mul_div_cancel_left₀ ybarS (by positivity)
theorem anovaR1_anovaEqualMeanWitness {m : ℕ} (j : Fin m) (ybarS d : ℝ) :
    anovaR1 (anovaTrainingSizes j) (anovaEqualMeanWitness j ybarS d) = 2 * d ^ 2 := by
  rw [anovaR1]
  have hterm : ∀ i : Fin m,
      (∑ k : Fin (anovaTrainingSizes j i), (anovaEqualMeanWitness j ybarS d ⟨i, k⟩ -
          anovaGroupMean (anovaTrainingSizes j) (anovaEqualMeanWitness j ybarS d) i) ^ 2) =
        if i = j then 2 * d ^ 2 else 0 := fun i ↦ by
    rw [anovaGroupMean_anovaEqualMeanWitness, sum_anovaTrainingSizes]
    split_ifs with h <;> simp [anovaEqualMeanWitness, h]; ring
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]; simp
theorem anovaR0_anovaEqualMeanWitness {m : ℕ} (hm : 0 < m) (j : Fin m) (ybarS d : ℝ) :
    anovaR0 (anovaTrainingSizes j) (anovaEqualMeanWitness j ybarS d) = 2 * d ^ 2 := by
  rw [anovaR0_eq_anovaR1_add_betweenSS (anovaTrainingSizes_pos j), anovaR1_anovaEqualMeanWitness,
    anovaBetweenSS, Finset.sum_eq_zero fun i _ ↦ by rw [anovaGroupMean_anovaEqualMeanWitness,
      anovaGrandMean_anovaEqualMeanWitness hm, sub_self, sq, mul_zero, mul_zero], add_zero]
/-- Supremum of `(R₁(y_ts) / R₀(y_ts)) ^ k` over minimal training samples with `0 < R₁(y_ts)`
equals `1` for every `k ≥ 0`, attained whenever all group means coincide (`F = 0`). -/
theorem iSup_anovaR1_div_anovaR0_rpow {m : ℕ} (hm : 0 < m) (j : Fin m) {k : ℝ} (hk : 0 ≤ k) :
    (⨆ y_ts : {y_ts : AnovaObs (anovaTrainingSizes j) → ℝ //
          0 < anovaR1 (anovaTrainingSizes j) y_ts},
        (anovaR1 (anovaTrainingSizes j) y_ts.1 / anovaR0 (anovaTrainingSizes j) y_ts.1) ^ k) =
      1 := by
  refine ciSup_eq_of_attained ⟨anovaEqualMeanWitness j 0 1, by
    rw [anovaR1_anovaEqualMeanWitness]; norm_num⟩ (by
    simp [anovaR1_anovaEqualMeanWitness, anovaR0_anovaEqualMeanWitness hm]) fun y_ts ↦ ?_
  have hle := anovaR1_le_anovaR0 (anovaTrainingSizes_pos j) y_ts.1
  have hR₀ := lt_of_lt_of_le y_ts.2 hle
  exact rpow_le_one (div_nonneg y_ts.2.le hR₀.le) ((div_le_one hR₀).mpr hle) hk
/-- General theoretical ANOVA upper bound $UB_T = \sup_{\ell} B_{10}^N(y) B_{01}^N(y(\ell))$. -/
def anovaUBT {m : ℕ} (c₀ c₁ : ℝ) (sizes : Fin m → ℕ) (j : Fin m) (q₀ q₁ : ℝ)
    (y : AnovaObs sizes → ℝ) : ℝ :=
  ⨆ y_ts : {y_ts : AnovaObs (anovaTrainingSizes j) → ℝ //
        0 < anovaR1 (anovaTrainingSizes j) y_ts},
    linearModelB10N c₁ q₁ (anovaDesign1 sizes) c₀ q₀ (anovaDesign0 sizes) y *
      linearModelB01N c₀ q₀ (anovaDesign0 (anovaTrainingSizes j))
        c₁ q₁ (anovaDesign1 (anovaTrainingSizes j)) y_ts.1
private lemma anovaMain_ols_pos {m : ℕ} (hm : 0 < m) {sizes : Fin m → ℕ}
    (hsizes : ∀ i, 0 < sizes i) {y : AnovaObs sizes → ℝ} (hR₁ : 0 < anovaR1 sizes y) :
    m < anovaTotalSize sizes ∧ 0 < anovaTotalSize sizes ∧
      0 < olsObjective (anovaDesign0 sizes) y (multipleOlsEstimate (anovaDesign0 sizes) y) ∧
      0 < olsObjective (anovaDesign1 sizes) y (multipleOlsEstimate (anovaDesign1 sizes) y) := by
  have hm_lt := anovaTotalSize_gt_of_anovaR1_pos hsizes hR₁
  have hn_pos : 0 < anovaTotalSize sizes := lt_trans hm hm_lt
  refine ⟨hm_lt, hn_pos, ?_, by rwa [olsObjective_anovaDesign1_eq_anovaR1 hsizes]⟩
  rw [olsObjective_anovaDesign0_eq_anovaR0 hn_pos]
  exact lt_of_lt_of_le hR₁ (anovaR1_le_anovaR0 hsizes y)
private lemma anovaTraining_ols_pos {m : ℕ} (j : Fin m)
    {y_ts : AnovaObs (anovaTrainingSizes j) → ℝ} (hy : 0 < anovaR1 (anovaTrainingSizes j) y_ts) :
    0 < anovaTotalSize (anovaTrainingSizes j) ∧
      0 < olsObjective (anovaDesign0 (anovaTrainingSizes j)) y_ts
        (multipleOlsEstimate (anovaDesign0 (anovaTrainingSizes j)) y_ts) ∧
      0 < olsObjective (anovaDesign1 (anovaTrainingSizes j)) y_ts
        (multipleOlsEstimate (anovaDesign1 (anovaTrainingSizes j)) y_ts) := by
  have hn : 0 < anovaTotalSize (anovaTrainingSizes j) := by
    rw [anovaTotalSize_anovaTrainingSizes]; omega
  refine ⟨hn, ?_, by rwa [olsObjective_anovaDesign1_eq_anovaR1 (anovaTrainingSizes_pos j)]⟩
  rw [olsObjective_anovaDesign0_eq_anovaR0 hn]
  exact lt_of_lt_of_le hy (anovaR1_le_anovaR0 (anovaTrainingSizes_pos j) y_ts)
private lemma anovaUBT_common_eq {m : ℕ} {c₀ c₁ : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0)
    (hm : 2 ≤ m) {sizes : Fin m → ℕ} (hsizes : ∀ i, 0 < sizes i) (j : Fin m)
    {q₀ q₁ : ℝ} (hsub : q₀ - 1 = q₁ - m) (hq : (1 : ℝ) < (anovaTotalSize sizes : ℝ) + q₀)
    (hq_ts : (1 : ℝ) < ((m : ℝ) + 1) + q₀) {y : AnovaObs sizes → ℝ} (hR₁ : 0 < anovaR1 sizes y) :
    anovaUBT c₀ c₁ sizes j q₀ q₁ y =
      ((2 / ((m : ℝ) + 1)) * ((anovaTotalSize sizes : ℝ) / ∏ i : Fin m, (sizes i : ℝ))) ^
          ((1 : ℝ) / 2) *
        (anovaR0 sizes y ^ (((anovaTotalSize sizes : ℝ) + q₀ - 1) / 2) /
          anovaR1 sizes y ^ (((anovaTotalSize sizes : ℝ) + q₁ - m) / 2)) := by
  obtain ⟨_, hn_pos, hR₀, hR₁_ols⟩ := anovaMain_ols_pos (by omega) hsizes hR₁
  set C := ((2 / ((m : ℝ) + 1)) * ((anovaTotalSize sizes : ℝ) / ∏ i : Fin m, (sizes i : ℝ))) ^
      ((1 : ℝ) / 2) * (anovaR0 sizes y ^ (((anovaTotalSize sizes : ℝ) + q₀ - 1) / 2) /
        anovaR1 sizes y ^ (((anovaTotalSize sizes : ℝ) + q₁ - m) / 2))
  have hprod_eq : ∀ y_ts : {y_ts : AnovaObs (anovaTrainingSizes j) → ℝ //
        0 < anovaR1 (anovaTrainingSizes j) y_ts},
      linearModelB10N c₁ q₁ (anovaDesign1 sizes) c₀ q₀ (anovaDesign0 sizes) y *
          linearModelB01N c₀ q₀ (anovaDesign0 (anovaTrainingSizes j))
            c₁ q₁ (anovaDesign1 (anovaTrainingSizes j)) y_ts.1 =
        C * (anovaR1 (anovaTrainingSizes j) y_ts.1 /
            anovaR0 (anovaTrainingSizes j) y_ts.1) ^ ((((m : ℝ) + 1) + q₀ - 1) / 2) := fun y_ts ↦ by
    obtain ⟨hn_ts, hR₀_ts_ols, hR₁_ts_ols⟩ := anovaTraining_ols_pos j y_ts.2
    have hR₀_ts_pos := lt_of_lt_of_le y_ts.2 (anovaR1_le_anovaR0 (anovaTrainingSizes_pos j) y_ts.1)
    rw [linearModelB10N_mul_linearModelB01N_eq hc₀ hc₁ q₀ q₁ (posDef_gramMatrix_anovaDesign0 hn_pos)
        (posDef_gramMatrix_anovaDesign1 hsizes) (posDef_gramMatrix_anovaDesign0 hn_ts)
        (posDef_gramMatrix_anovaDesign1 (anovaTrainingSizes_pos j)) (by simpa using hsub)
        (by rw [Nat.cast_one, card_anovaObs]; exact hq)
        (by rw [Nat.cast_one, card_anovaObs, anovaTotalSize_anovaTrainingSizes, Nat.cast_add,
          Nat.cast_one]; exact hq_ts) hR₀ hR₁_ols hR₀_ts_ols hR₁_ts_ols,
      det_gramMatrix_anovaDesign0, det_gramMatrix_anovaDesign1,
      det_gramMatrix_anovaDesign0_training, det_gramMatrix_anovaDesign1_training,
      olsObjective_anovaDesign0_eq_anovaR0 hn_pos, olsObjective_anovaDesign1_eq_anovaR1 hsizes,
      olsObjective_anovaDesign0_eq_anovaR0 hn_ts,
      olsObjective_anovaDesign1_eq_anovaR1 (anovaTrainingSizes_pos j),
      card_anovaObs, card_anovaObs, anovaTotalSize_anovaTrainingSizes]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [show (((m : ℝ) + 1) + q₁ - m) / 2 = (((m : ℝ) + 1) + q₀ - 1) / 2 by linarith,
      ← div_rpow y_ts.2.le hR₀_ts_pos.le,
      show (anovaTotalSize sizes : ℝ) / (∏ i : Fin m, (sizes i : ℝ)) * (2 / ((m : ℝ) + 1)) =
        2 / ((m : ℝ) + 1) * ((anovaTotalSize sizes : ℝ) / ∏ i : Fin m, (sizes i : ℝ)) by ring]
  simp_rw [anovaUBT, hprod_eq]
  refine ciSup_eq_of_attained ⟨anovaEqualMeanWitness j 0 1, by
    rw [anovaR1_anovaEqualMeanWitness]; norm_num⟩ (by
    dsimp only; rw [anovaR1_anovaEqualMeanWitness, anovaR0_anovaEqualMeanWitness (by omega)]
    norm_num) fun y_ts ↦ ?_
  have hle := anovaR1_le_anovaR0 (anovaTrainingSizes_pos j) y_ts.1
  have hR₀_ts_pos := lt_of_lt_of_le y_ts.2 hle
  exact mul_le_of_le_one_right (by have := anovaR0_nonneg sizes y; positivity)
    (rpow_le_one (div_nonneg y_ts.2.le hR₀_ts_pos.le) ((div_le_one hR₀_ts_pos).mpr hle)
      (by linarith))
private lemma anovaUBT_sub_eq {m : ℕ} {c₀ c₁ : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0)
    (hm : 2 ≤ m) {sizes : Fin m → ℕ} (hsizes : ∀ i, 0 < sizes i) (j : Fin m)
    {q₀ q₁ : ℝ} (k : ℕ) (hsub : q₀ - 1 = q₁ - m) (hq : (1 : ℝ) < (anovaTotalSize sizes : ℝ) + q₀)
    (hq_ts : (1 : ℝ) < ((m : ℝ) + 1) + q₀)
    (hk0 : ((anovaTotalSize sizes : ℝ) + q₀ - 1) / 2 = (k : ℝ) / 2)
    (hk1 : ((anovaTotalSize sizes : ℝ) + q₁ - m) / 2 = (k : ℝ) / 2)
    {y : AnovaObs sizes → ℝ} (hR₁ : 0 < anovaR1 sizes y) :
    anovaUBT c₀ c₁ sizes j q₀ q₁ y =
        √((2 / ((m : ℝ) + 1)) * ((anovaTotalSize sizes : ℝ) / ∏ i : Fin m, (sizes i : ℝ)) *
          (anovaR0 sizes y / anovaR1 sizes y) ^ k) ∧
      anovaUBT c₀ c₁ sizes j q₀ q₁ y =
        √((2 / ((m : ℝ) + 1)) * ((anovaTotalSize sizes : ℝ) / ∏ i : Fin m, (sizes i : ℝ)) *
          (1 + ((m : ℝ) - 1) / ((anovaTotalSize sizes : ℝ) - m) * anovaFStat sizes y) ^ k) := by
  have hmain := anovaUBT_common_eq hc₀ hc₁ hm hsizes j hsub hq hq_ts hR₁
  have hR₀ := anovaR0_nonneg sizes y
  rw [hk0, hk1, ← div_rpow hR₀ hR₁.le, show (k : ℝ) / 2 = (k : ℝ) * ((1 : ℝ) / 2) by ring,
    rpow_mul (div_nonneg hR₀ hR₁.le), rpow_natCast,
    ← mul_rpow (by positivity) (pow_nonneg (div_nonneg hR₀ hR₁.le) k), ← sqrt_eq_rpow] at hmain
  exact ⟨hmain, by rw [hmain, anovaR0_div_anovaR1_eq_one_add_mul_anovaFStat hm hsizes hR₁]⟩
/-- Full Jeffreys ANOVA theoretical upper bound (`q₀ = 1, q₁ = m`) in $R_0/R_1$ and $F$ forms. -/
theorem anovaUBT_fullJeffreys_eq {m : ℕ} {c₀ c₁ : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0)
    (hm : 2 ≤ m) {sizes : Fin m → ℕ} (hsizes : ∀ i, 0 < sizes i) (j : Fin m)
    {y : AnovaObs sizes → ℝ} (hR₁ : 0 < anovaR1 sizes y) :
    anovaUBT c₀ c₁ sizes j 1 m y =
        √((2 / ((m : ℝ) + 1)) * ((anovaTotalSize sizes : ℝ) / ∏ i : Fin m, (sizes i : ℝ)) *
          (anovaR0 sizes y / anovaR1 sizes y) ^ anovaTotalSize sizes) ∧
      anovaUBT c₀ c₁ sizes j 1 m y =
        √((2 / ((m : ℝ) + 1)) * ((anovaTotalSize sizes : ℝ) / ∏ i : Fin m, (sizes i : ℝ)) *
          (1 + ((m : ℝ) - 1) / ((anovaTotalSize sizes : ℝ) - m) * anovaFStat sizes y) ^
            anovaTotalSize sizes) := by
  have hn2 : (2 : ℝ) < anovaTotalSize sizes :=
    Nat.ofNat_lt_cast.mpr (lt_of_le_of_lt hm (anovaTotalSize_gt_of_anovaR1_pos hsizes hR₁))
  have hm2 : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  exact anovaUBT_sub_eq hc₀ hc₁ hm hsizes j (anovaTotalSize sizes) (by ring) (by linarith)
    (by linarith) (by ring) (by ring) hR₁
/-- Modified Jeffreys ANOVA theoretical upper bound (`q₀ = 0, q₁ = m - 1`) in $R_0/R_1$ and $F$
forms. -/
theorem anovaUBT_modifiedJeffreys_eq {m : ℕ} {c₀ c₁ : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0)
    (hm : 2 ≤ m) {sizes : Fin m → ℕ} (hsizes : ∀ i, 0 < sizes i) (j : Fin m)
    {y : AnovaObs sizes → ℝ} (hR₁ : 0 < anovaR1 sizes y) :
    anovaUBT c₀ c₁ sizes j 0 ((m : ℝ) - 1) y =
        √((2 / ((m : ℝ) + 1)) * ((anovaTotalSize sizes : ℝ) / ∏ i : Fin m, (sizes i : ℝ)) *
          (anovaR0 sizes y / anovaR1 sizes y) ^ (anovaTotalSize sizes - 1)) ∧
      anovaUBT c₀ c₁ sizes j 0 ((m : ℝ) - 1) y =
        √((2 / ((m : ℝ) + 1)) * ((anovaTotalSize sizes : ℝ) / ∏ i : Fin m, (sizes i : ℝ)) *
          (1 + ((m : ℝ) - 1) / ((anovaTotalSize sizes : ℝ) - m) * anovaFStat sizes y) ^
            (anovaTotalSize sizes - 1)) := by
  have h1n : 1 ≤ anovaTotalSize sizes := by
    have := lt_of_le_of_lt hm (anovaTotalSize_gt_of_anovaR1_pos hsizes hR₁); omega
  have hn2 : (2 : ℝ) < anovaTotalSize sizes :=
    Nat.ofNat_lt_cast.mpr (lt_of_le_of_lt hm (anovaTotalSize_gt_of_anovaR1_pos hsizes hR₁))
  have hm2 : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  exact anovaUBT_sub_eq hc₀ hc₁ hm hsizes j (anovaTotalSize sizes - 1) (by ring) (by linarith)
    (by linarith) (by rw [Nat.cast_sub h1n, Nat.cast_one]; ring)
    (by rw [Nat.cast_sub h1n, Nat.cast_one]; ring) hR₁
/-- Under the Reference prior (`q₀ = q₁ = 0`), on `anovaEqualMeanWitness j 0 d` ($d > 0$),
$(R_1(y_{\mathrm{ts}}) / R_0(y_{\mathrm{ts}})^m)^{1/2} = (2 d^2)^{(1 - m) / 2}$. -/
theorem anovaRefPrior_ratio_witness_eq {m : ℕ} (hm : 0 < m) (j : Fin m) {d : ℝ} (hd : 0 < d) :
    (anovaR1 (anovaTrainingSizes j) (anovaEqualMeanWitness j 0 d) /
        anovaR0 (anovaTrainingSizes j) (anovaEqualMeanWitness j 0 d) ^ m) ^ ((1 : ℝ) / 2) =
      (2 * d ^ 2) ^ ((1 - (m : ℝ)) / 2) := by
  have h2d : 0 < 2 * d ^ 2 := by positivity
  rw [anovaR1_anovaEqualMeanWitness, anovaR0_anovaEqualMeanWitness hm,
    ← rpow_natCast (2 * d ^ 2) m]
  nth_rw 1 [← rpow_one (2 * d ^ 2)]; rw [← rpow_sub h2d, ← rpow_mul h2d.le]; congr 1; ring
/-- Reference prior failure: for $m \ge 2$, $(R_1(y_{\mathrm{ts}}) / R_0(y_{\mathrm{ts}})^m)^{1/2}$
is unbounded above as $d \to 0^+$. -/
theorem anovaRefPrior_ratio_unbounded {m : ℕ} (hm : 2 ≤ m) (j : Fin m) (M : ℝ) :
    ∃ y_ts : AnovaObs (anovaTrainingSizes j) → ℝ,
      0 < anovaR1 (anovaTrainingSizes j) y_ts ∧
        M < (anovaR1 (anovaTrainingSizes j) y_ts /
          anovaR0 (anovaTrainingSizes j) y_ts ^ m) ^ ((1 : ℝ) / 2) := by
  set K := max M 1; set d := 1 / (2 * K); have hd : 0 < d := by positivity
  have h2d : 0 < 2 * d ^ 2 := by positivity
  have hpow_ge := rpow_le_rpow_of_exponent_ge h2d (by
    rw [show 2 * d ^ 2 = 1 / (2 * K ^ 2) by simp only [d]; ring]
    exact div_le_one_of_le₀ (by nlinarith [le_max_right M 1]) (by positivity) : 2 * d ^ 2 ≤ 1)
    (by have : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm; linarith : (1 - (m : ℝ)) / 2 ≤ -(1 : ℝ) / 2)
  have hval : (2 * d ^ 2) ^ (-(1 : ℝ) / 2) = √2 * K := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, rpow_neg h2d.le, ← sqrt_eq_rpow,
      show 2 * d ^ 2 = (1 / (√2 * K)) ^ 2 by
        rw [eq_comm, div_pow, one_pow, mul_pow, sq_sqrt zero_le_two]; simp only [d]; ring,
      sqrt_sq (by have := le_max_right M 1; positivity), one_div, inv_inv]
  refine ⟨anovaEqualMeanWitness j 0 d, by rw [anovaR1_anovaEqualMeanWitness]; exact h2d, ?_⟩
  rw [anovaRefPrior_ratio_witness_eq (by omega) j hd]
  have h12 : (1 : ℝ) < √2 := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one one_lt_two
  nlinarith [le_max_left M 1, le_max_right M 1]
/-- Unboundedness of the full theoretical reference-prior product
$B_{10}^N(y) \cdot B_{01}^N(y_{\mathrm{ts}})$ under $q_0 = q_1 = 0$ for any $m \ge 2$,
$c_0, c_1 > 0$, and $0 < R_1(y)$. -/
theorem anovaRefPrior_bound_unbounded {m : ℕ} {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hm : 2 ≤ m) {sizes : Fin m → ℕ} (hsizes : ∀ i, 0 < sizes i) (j : Fin m)
    {y : AnovaObs sizes → ℝ} (hR₁ : 0 < anovaR1 sizes y) (M : ℝ) :
    ∃ y_ts : AnovaObs (anovaTrainingSizes j) → ℝ,
      0 < anovaR1 (anovaTrainingSizes j) y_ts ∧
        M < linearModelB10N c₁ 0 (anovaDesign1 sizes) c₀ 0 (anovaDesign0 sizes) y *
          linearModelB01N c₀ 0 (anovaDesign0 (anovaTrainingSizes j))
            c₁ 0 (anovaDesign1 (anovaTrainingSizes j)) y_ts := by
  obtain ⟨hm_lt, hn_pos, hR₀_ols, hR₁_ols⟩ := anovaMain_ols_pos (by omega) hsizes hR₁
  have hA₀ := posDef_gramMatrix_anovaDesign0 hn_pos
  have hA₁ := posDef_gramMatrix_anovaDesign1 hsizes
  have hm_r : (m : ℝ) < anovaTotalSize sizes := Nat.cast_lt.mpr hm_lt
  have hm2 : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  have hB10_pos : 0 < linearModelB10N c₁ 0 (anovaDesign1 sizes) c₀ 0 (anovaDesign0 sizes) y := by
    rw [linearModelB10N_eq_B01N_swap, linearModelB01N_eq c₁ 0 hA₁ hc₀.ne' 0 hA₀
      (by rw [card_anovaObs]; linarith) (by rw [Nat.cast_one, card_anovaObs]; linarith)
      hR₁_ols hR₀_ols]
    have := Gamma_pos_of_pos (by rw [card_anovaObs]; linarith :
      0 < ((Fintype.card (AnovaObs sizes) : ℝ) + 0 - m) / 2)
    have := Gamma_pos_of_pos (by rw [card_anovaObs]; linarith :
      0 < ((Fintype.card (AnovaObs sizes) : ℝ) + 0 - (1 : ℕ)) / 2)
    have := hA₀.det_pos; have := hA₁.det_pos
    have := rpow_pos_of_pos pi_pos (((m : ℝ) - (1 : ℕ)) / 2); positivity
  have hA₀_ts := posDef_gramMatrix_anovaDesign0 (sizes := anovaTrainingSizes j)
    (by rw [anovaTotalSize_anovaTrainingSizes]; omega)
  have hA₁_ts := posDef_gramMatrix_anovaDesign1 (anovaTrainingSizes_pos j)
  set C_ts := (c₀ / c₁) * π ^ (((1 : ℝ) - m) / 2) * (Gamma ((m : ℝ) / 2) / Gamma (1 / 2)) *
      ((gramMatrix (anovaDesign1 (anovaTrainingSizes j))).det /
        (gramMatrix (anovaDesign0 (anovaTrainingSizes j))).det) ^ ((1 : ℝ) / 2)
  have hC_ts_pos : 0 < C_ts := by
    have := Gamma_pos_of_pos (by positivity : 0 < (m : ℝ) / 2)
    have := Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    have := hA₀_ts.det_pos; have := hA₁_ts.det_pos
    have := rpow_pos_of_pos pi_pos (((1 : ℝ) - m) / 2); positivity
  set B := linearModelB10N c₁ 0 (anovaDesign1 sizes) c₀ 0 (anovaDesign0 sizes) y * C_ts
  have hB_pos := mul_pos hB10_pos hC_ts_pos
  obtain ⟨y_ts, hy_pos, hy_gt⟩ := anovaRefPrior_ratio_unbounded hm j (M / B)
  refine ⟨y_ts, hy_pos, ?_⟩
  obtain ⟨hn_ts_pos, hR₀_ts_ols, hR₁_ts_ols⟩ := anovaTraining_ols_pos j hy_pos
  have hR₀_ts_pos := lt_of_lt_of_le hy_pos (anovaR1_le_anovaR0 (anovaTrainingSizes_pos j) y_ts)
  rw [show linearModelB01N c₀ 0 (anovaDesign0 (anovaTrainingSizes j))
        c₁ 0 (anovaDesign1 (anovaTrainingSizes j)) y_ts =
      C_ts * (anovaR1 (anovaTrainingSizes j) y_ts / anovaR0 (anovaTrainingSizes j) y_ts ^ m) ^
        ((1 : ℝ) / 2) by
    rw [linearModelB01N_eq c₀ 0 hA₀_ts hc₁.ne' 0 hA₁_ts (by
        rw [Nat.cast_one, card_anovaObs, anovaTotalSize_anovaTrainingSizes, Nat.cast_add,
          Nat.cast_one]; linarith) (by
        rw [card_anovaObs, anovaTotalSize_anovaTrainingSizes, Nat.cast_add, Nat.cast_one]; linarith)
      hR₀_ts_ols hR₁_ts_ols, card_anovaObs, anovaTotalSize_anovaTrainingSizes,
      olsObjective_anovaDesign0_eq_anovaR0 hn_ts_pos,
      olsObjective_anovaDesign1_eq_anovaR1 (anovaTrainingSizes_pos j),
      show (2 : ℝ) ^ ((0 - 0 : ℝ) / 2) = 1 by norm_num, mul_one, Nat.cast_add, Nat.cast_one,
      show anovaR0 (anovaTrainingSizes j) y_ts ^ (((m : ℝ) + 1 + 0 - 1) / 2) =
          (anovaR0 (anovaTrainingSizes j) y_ts ^ m) ^ ((1 : ℝ) / 2) by
        rw [show ((m : ℝ) + 1 + 0 - 1) / 2 = (m : ℝ) * ((1 : ℝ) / 2) by ring,
          rpow_mul hR₀_ts_pos.le, rpow_natCast],
      show ((m : ℝ) + 1 + 0 - 1) / 2 = (m : ℝ) / 2 by ring,
      show ((m : ℝ) + 1 + 0 - m) / 2 = (1 : ℝ) / 2 by ring,
      div_rpow hy_pos.le (pow_nonneg hR₀_ts_pos.le m)], ← mul_assoc]
  exact (mul_div_cancel₀ M hB_pos.ne').symm.trans_lt (mul_lt_mul_of_pos_left hy_gt hB_pos)

end OneWayANOVA

/-! ### Part 3: ANOVA Least Favorable Priors (Section 3.6) -/

section ANOVALeastFavorablePriors
/-- Marginal least favorable density on $\sigma > 0$ with shape $a > 0$ and scale $R^* > 0$,
corresponding to $\sigma^2 \sim \mathrm{InvGamma}(a, R^*/2)$. -/
def anovaSigmaMarginalLF (a RStar σ : ℝ) : ℝ :=
  if 0 < σ then 2 * (RStar / 2) ^ a / Gamma a * σ ^ (-(2 * a + 1)) * exp (-RStar / (2 * σ ^ 2))
  else 0
lemma anovaSigmaMarginalLF_of_pos {a RStar σ : ℝ} (hσ : 0 < σ) :
    anovaSigmaMarginalLF a RStar σ =
      2 * (RStar / 2) ^ a / Gamma a * σ ^ (-(2 * a + 1)) * exp (-RStar / (2 * σ ^ 2)) := by
  rw [anovaSigmaMarginalLF, ite_eq_left hσ]
lemma anovaSigmaMarginalLF_nonneg {a RStar : ℝ} (ha : 0 < a) (hR : 0 ≤ RStar) (σ : ℝ) :
    0 ≤ anovaSigmaMarginalLF a RStar σ := by
  rw [anovaSigmaMarginalLF]; split_ifs
  · have := Gamma_pos_of_pos ha; positivity
  · exact le_rfl
@[fun_prop]
lemma measurable_anovaSigmaMarginalLF (a RStar : ℝ) : Measurable (anovaSigmaMarginalLF a RStar) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) measurable_const
/-- Jacobian relation linking `anovaSigmaMarginalLF` to `TauCeti.Probability.inverseGammaPDFReal`:
$\pi^{\mathrm{LF}}(\sigma) = 2\sigma \cdot \mathrm{InvGamma}(a, R^*/2)(\sigma^2)$. -/
theorem anovaSigmaMarginalLF_eq_jacobian_inverseGammaPDFReal {a RStar σ : ℝ}
    (ha : 0 < a) (hR : 0 < RStar) (hσ : 0 < σ) :
    anovaSigmaMarginalLF a RStar σ = 2 * σ * inverseGammaPDFReal a (RStar / 2) (σ ^ 2) := by
  rw [anovaSigmaMarginalLF_of_pos hσ,
    inverseGammaPDFReal_of_pos ha (by positivity) (sq_pos_of_pos hσ)]
  have hpow : σ * (σ ^ 2) ^ (-a - 1) = σ ^ (-(2 * a + 1)) := by
    rw [← rpow_natCast σ 2, ← rpow_mul hσ.le]; nth_rw 1 [← rpow_one σ]
    rw [← rpow_add hσ]; congr 1; ring
  rw [show -(RStar / 2) / σ ^ 2 = -RStar / (2 * σ ^ 2) by ring, ← hpow]; ring
/-- The marginal LF density on $\sigma$ integrates to `1` over `(0, ∞)`. -/
theorem integral_anovaSigmaMarginalLF_Ioi_eq_one {a RStar : ℝ} (ha : 0 < a) (hR : 0 < RStar) :
    (∫ σ : ℝ in Ioi 0, anovaSigmaMarginalLF a RStar σ) = 1 := by
  have hcongr : ∀ σ ∈ Ioi (0 : ℝ), anovaSigmaMarginalLF a RStar σ =
      (2 * (RStar / 2) ^ a / Gamma a) * (σ ^ (-(2 * a + 1)) * exp (-(RStar / 2) / σ ^ 2)) :=
    fun σ hσ ↦ by rw [anovaSigmaMarginalLF_of_pos (mem_Ioi.mp hσ),
      show -RStar / (2 * σ ^ 2) = -(RStar / 2) / σ ^ 2 by ring]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    setIntegral_rpow_exp_neg_div_sq_Ioi ha (by positivity : 0 < RStar / 2)]
  calc _ = (2 * 2⁻¹) * ((RStar / 2) ^ a * (1 / (RStar / 2)) ^ a) * (Gamma a / Gamma a) := by ring
    _ = 1 := by rw [← mul_rpow (by positivity) (by positivity), mul_one_div_cancel (by positivity),
        one_rpow, div_self (Gamma_pos_of_pos ha).ne']; norm_num
private lemma integrableOn_and_integral_prod_Ioi_eq_one {E : Type*} [MeasureSpace E]
    [SigmaFinite (volume : Measure E)] {g : ℝ → ℝ} (hg_nn : ∀ σ, 0 ≤ g σ)
    (hg_int1 : (∫ σ : ℝ in Ioi 0, g σ) = 1) {F : E × ℝ → ℝ} (hF_meas : Measurable F)
    (hF_nn : ∀ p, 0 ≤ F p) (hmu_int : ∀ σ ∈ Ioi (0 : ℝ), Integrable (fun x : E ↦ F (x, σ)))
    (hmu_eq : ∀ σ ∈ Ioi (0 : ℝ), (∫ x : E, F (x, σ)) = g σ) :
    IntegrableOn F (Set.univ ×ˢ Ioi 0) ∧ (∫ p : E × ℝ in Set.univ ×ˢ Ioi 0, F p) = 1 := by
  have hlint : (∫⁻ p : E × ℝ in Set.univ ×ˢ Ioi 0, ENNReal.ofReal (F p)) = 1 := by
    rw [show (volume : Measure (E × ℝ)).restrict (Set.univ ×ˢ Ioi 0) =
        volume.prod (volume.restrict (Ioi 0)) by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ],
      lintegral_prod_symm _ hF_meas.ennreal_ofReal.aemeasurable,
      setLIntegral_congr_fun measurableSet_Ioi fun σ hσ ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (hmu_int σ hσ)
          (.of_forall fun x ↦ hF_nn (x, σ)), hmu_eq σ hσ],
      ← ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero
        (by rw [hg_int1]; norm_num)) (.of_forall hg_nn), hg_int1, ENNReal.ofReal_one]
  have hF_ae : 0 ≤ᵐ[(volume : Measure (E × ℝ)).restrict (Set.univ ×ˢ Ioi 0)] F := ae_of_all _ hF_nn
  have hF_int : IntegrableOn F (Set.univ ×ˢ Ioi 0) := ⟨hF_meas.aestronglyMeasurable, by
    rw [HasFiniteIntegral, show (fun p ↦ (‖F p‖ₑ : ℝ≥0∞)) = fun p ↦ ENNReal.ofReal (F p) by
      ext p; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hF_nn p)], hlint]
    exact ENNReal.one_lt_top⟩
  exact ⟨hF_int, by rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hF_ae) zero_le_one,
    ofReal_integral_eq_lintegral_ofReal hF_int hF_ae, hlint, ENNReal.ofReal_one]⟩
private lemma linearModelPosterior_eq_anovaSigmaMarginalLF_mul_gaussian {ι : Type*} [Fintype ι]
    {p : ℕ} {c : ℝ} (hc : c ≠ 0) (q : ℝ) {A : Matrix ι (Fin p) ℝ} (hA : (gramMatrix A).PosDef)
    {y : ι → ℝ} (hq : (p : ℝ) < (Fintype.card ι : ℝ) + q)
    (hR : 0 < olsObjective A y (multipleOlsEstimate A y))
    (θ : EuclideanSpace ℝ (Fin p)) {σ : ℝ} (hσ : 0 < σ) :
    linearModelLik A θ.ofLp σ y * (c * σ ^ (-(1 + q))) / linearModelMarginal c q A y =
      anovaSigmaMarginalLF (((Fintype.card ι : ℝ) + q - p) / 2)
          (olsObjective A y (multipleOlsEstimate A y)) σ *
        multivariateGaussianPDFReal (WithLp.toLp 2 (multipleOlsEstimate A y))
          (σ ^ 2 • (gramMatrix A)⁻¹) θ := by
  set n := (Fintype.card ι : ℝ); set R := olsObjective A y (multipleOlsEstimate A y)
  set a := (n + q - p) / 2; have ha : 0 < a := by simp only [a]; linarith
  rw [linearModelLik_eq_mul_multivariateGaussianPDFReal hA θ hσ y,
    linearModelMarginal_eq c q hA hq hR, anovaSigmaMarginalLF_of_pos hσ,
    mul_rpow zero_le_two pi_pos.le]
  set D := (gramMatrix A).det ^ (-(1 : ℝ) / 2); set E := exp (-R / (2 * σ ^ 2))
  set G := multivariateGaussianPDFReal (WithLp.toLp 2 (multipleOlsEstimate A y))
    (σ ^ 2 • (gramMatrix A)⁻¹) θ
  have hpi_ne : π ^ (-(n - p) / 2) ≠ 0 := by positivity
  have hD_ne : D ≠ 0 := by have := hA.det_pos; positivity
  calc ((2 : ℝ) ^ (-(n - p) / 2) * π ^ (-(n - p) / 2) * σ ^ (-(n - p)) * D * E * G) *
          (c * σ ^ (-(1 + q))) /
          (c * 2⁻¹ * π ^ (-(n - p) / 2) * (2 : ℝ) ^ (q / 2) * Gamma a * D * R ^ (-a))
      = ((2 : ℝ) ^ (-(n - p) / 2) / (2⁻¹ * 2 ^ (q / 2))) * (R ^ (-a))⁻¹ / Gamma a *
          (σ ^ (-(n - p)) * σ ^ (-(1 + q))) * E * G * (c / c) *
          (π ^ (-(n - p) / 2) / π ^ (-(n - p) / 2)) * (D / D) := by
        field_simp [hc, hpi_ne, hD_ne, (Gamma_pos_of_pos ha).ne', (rpow_pos_of_pos hR (-a)).ne']
    _ = 2 * (R ^ a * (2 : ℝ) ^ (-a)) / Gamma a * σ ^ (-(2 * a + 1)) * E * G := by
        rw [div_self hc, div_self hpi_ne, div_self hD_ne, mul_one, mul_one, mul_one,
          show (2 : ℝ) ^ (-(n - p) / 2) / (2⁻¹ * (2 : ℝ) ^ (q / 2)) = 2 * (2 : ℝ) ^ (-a) by
            rw [show (2⁻¹ : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← rpow_add zero_lt_two,
              ← rpow_sub zero_lt_two, show -(n - p) / 2 - (-1 + q / 2) = 1 - a by
                simp only [a]; ring, sub_eq_add_neg, rpow_add zero_lt_two, rpow_one],
          rpow_neg hR.le, inv_inv, show σ ^ (-(n - p)) * σ ^ (-(1 + q)) = σ ^ (-(2 * a + 1)) by
            rw [← rpow_add hσ]; congr 1; simp only [a]; ring]; ring
    _ = _ := by rw [div_rpow hR.le zero_le_two, rpow_neg zero_le_two, div_eq_mul_inv]; ring
private lemma prod_gaussianPDFReal_eq_multivariate {p : ℕ} (v : Fin p → ℝ) (hv : ∀ i, 0 < v i)
    (m₀ μ : Fin p → ℝ) :
    (∏ i : Fin p, gaussianPDFReal (m₀ i) (Real.toNNReal (v i)) (μ i)) =
      multivariateGaussianPDFReal (WithLp.toLp 2 m₀) (Matrix.diagonal v) (WithLp.toLp 2 μ) := by
  have hS_inv : (Matrix.diagonal v)⁻¹ = Matrix.diagonal fun i ↦ (v i)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
    ext a b; by_cases hab : a = b <;> simp [hab, Matrix.one_apply, mul_inv_cancel₀ (hv _).ne']
  rw [multivariateGaussianPDFReal_def]; dsimp only
  rw [Matrix.det_diagonal, hS_inv, Fintype.card_fin]
  let x₀ : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 m₀
  let x : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 μ
  change _ = (2 * π) ^ (-(p : ℝ) / 2) * (∏ i, v i) ^ (-(1 : ℝ) / 2) *
    exp (-⟪x - x₀, (Matrix.diagonal fun i ↦ (v i)⁻¹).toEuclideanLin (x - x₀)⟫ / 2)
  rw [show (2 * π) ^ (-(p : ℝ) / 2) = ∏ _i : Fin p, (2 * π) ^ (-(1 : ℝ) / 2) by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← rpow_natCast,
        ← rpow_mul (by positivity)]; congr 1; ring,
    prod_rpow_fin v (fun i ↦ (hv i).le) _,
    show -⟪x - x₀, (Matrix.diagonal fun i ↦ (v i)⁻¹).toEuclideanLin (x - x₀)⟫ / 2 =
        -∑ i : Fin p, (μ i - m₀ i) ^ 2 / (2 * v i) by
      rw [neg_div, EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin,
        Matrix.toLin'_apply, star_trivial, dotProduct_comm, dotProduct, Finset.sum_div]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ((x - x₀).ofLp i * ((Matrix.diagonal fun i ↦ (v i)⁻¹) *ᵥ (x - x₀).ofLp) i) / 2 = _
      rw [Matrix.mulVec_diagonal]; change ((μ i - m₀ i) * ((v i)⁻¹ * (μ i - m₀ i))) / 2 = _
      field_simp [(hv i).ne'], ← Finset.sum_neg_distrib, exp_sum,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [gaussianPDFReal_def]; dsimp only; rw [Real.coe_toNNReal _ (hv i).le,
    show (2 * π) ^ (-(1 : ℝ) / 2) * (v i) ^ (-(1 : ℝ) / 2) = (√(2 * π * v i))⁻¹ by
      rw [← mul_rpow (by positivity) (hv i).le, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring,
        rpow_neg (mul_nonneg (by positivity) (hv i).le), ← sqrt_eq_rpow],
    show -(μ i - m₀ i) ^ 2 / (2 * v i) = -((μ i - m₀ i) ^ 2 / (2 * v i)) by ring]
/-- Null-model joint least favorable prior $\pi_0^{\mathrm{LF}}(\mu, \sigma)$ for one-way ANOVA:
$\sigma^2 \sim \mathrm{InvGamma}((m+q_0)/2, R^*/2)$ and
$\mu \mid \sigma \sim \mathcal{N}(\bar{y}^*, \sigma^2 / (m + 1))$. -/
def anovaPriorLF0 (q₀ : ℝ) (m : ℕ) (ybarS RStar μ σ : ℝ) : ℝ :=
  if 0 < σ then anovaSigmaMarginalLF (((m : ℝ) + q₀) / 2) RStar σ *
    gaussianPDFReal ybarS (Real.toNNReal (σ ^ 2 / ((m : ℝ) + 1))) μ
  else 0
lemma anovaPriorLF0_of_pos {q₀ : ℝ} {m : ℕ} {ybarS RStar μ σ : ℝ} (hσ : 0 < σ) :
    anovaPriorLF0 q₀ m ybarS RStar μ σ = anovaSigmaMarginalLF (((m : ℝ) + q₀) / 2) RStar σ *
      gaussianPDFReal ybarS (Real.toNNReal (σ ^ 2 / ((m : ℝ) + 1))) μ := by
  rw [anovaPriorLF0, ite_eq_left hσ]
lemma anovaPriorLF0_nonneg {q₀ : ℝ} {m : ℕ} (hq₀ : 0 < (m : ℝ) + q₀) {RStar : ℝ}
    (hR : 0 ≤ RStar) (ybarS μ σ : ℝ) : 0 ≤ anovaPriorLF0 q₀ m ybarS RStar μ σ := by
  rw [anovaPriorLF0]; split_ifs
  · exact mul_nonneg (anovaSigmaMarginalLF_nonneg (by positivity) hR σ)
      (gaussianPDFReal_nonneg _ _ _)
  · exact le_rfl
@[fun_prop]
lemma measurable_anovaPriorLF0_uncurry (q₀ : ℝ) (m : ℕ) (ybarS RStar : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ anovaPriorLF0 q₀ m ybarS RStar p.1 p.2 := by
  unfold anovaPriorLF0
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  exact ((measurable_anovaSigmaMarginalLF _ _).comp measurable_snd).mul
    (measurable_uncurry_gaussianPDFReal.comp (measurable_const.prodMk
      (((measurable_snd.pow_const 2).div_const _).real_toNNReal.prodMk measurable_fst)))
/-- Explicit Normal-Inverse-Gamma kernel formula for `anovaPriorLF0`. -/
theorem anovaPriorLF0_eq_kernel {q₀ : ℝ} {m : ℕ} {ybarS RStar μ σ : ℝ} (hσ : 0 < σ) :
    anovaPriorLF0 q₀ m ybarS RStar μ σ =
      (2 * (RStar / 2) ^ (((m : ℝ) + q₀) / 2) / Gamma (((m : ℝ) + q₀) / 2) *
          √(((m : ℝ) + 1) / (2 * π))) * σ ^ (-((m : ℝ) + q₀ + 2)) *
        exp (-(RStar + ((m : ℝ) + 1) * (μ - ybarS) ^ 2) / (2 * σ ^ 2)) := by
  rw [anovaPriorLF0_of_pos hσ, anovaSigmaMarginalLF_of_pos hσ, gaussianPDFReal_def]; dsimp only
  rw [Real.coe_toNNReal _ (by positivity),
    show (√(2 * π * (σ ^ 2 / ((m : ℝ) + 1))))⁻¹ = √(((m : ℝ) + 1) / (2 * π)) * σ⁻¹ by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [inv_pow, mul_pow, inv_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
      field_simp [pi_ne_zero, hσ.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]]
  calc _ = (2 * (RStar / 2) ^ (((m : ℝ) + q₀) / 2) / Gamma (((m : ℝ) + q₀) / 2) *
          √(((m : ℝ) + 1) / (2 * π))) * (σ ^ (-(2 * (((m : ℝ) + q₀) / 2) + 1)) * σ⁻¹) *
        (exp (-RStar / (2 * σ ^ 2)) * exp (-(μ - ybarS) ^ 2 / (2 * (σ ^ 2 / ((m : ℝ) + 1))))) := by
        ring
    _ = _ := by
        rw [← rpow_neg_one σ, ← rpow_add hσ, show -(2 * (((m : ℝ) + q₀) / 2) + 1) + -1 =
          -((m : ℝ) + q₀ + 2) by ring, ← exp_add, show -RStar / (2 * σ ^ 2) +
          -(μ - ybarS) ^ 2 / (2 * (σ ^ 2 / ((m : ℝ) + 1))) =
          -(RStar + ((m : ℝ) + 1) * (μ - ybarS) ^ 2) / (2 * σ ^ 2) by
          field_simp [hσ.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]; ring]
/-- Under $M_0$ on an extreme minimal training sample `y_ts` with grand mean `ybarS` and
residual `RStar > 0`, the normalized posterior equals `anovaPriorLF0 q₀ m ybarS RStar μ σ`. -/
theorem anovaPriorLF0_eq_posterior {m : ℕ} (j : Fin m) {c₀ q₀ ybarS RStar μ σ : ℝ}
    (hc₀ : c₀ ≠ 0) (hq₀ : 0 < (m : ℝ) + q₀) (hσ : 0 < σ) (hR : 0 < RStar)
    {y_ts : AnovaObs (anovaTrainingSizes j) → ℝ}
    (hmean : anovaGrandMean (anovaTrainingSizes j) y_ts = ybarS)
    (hres : anovaR0 (anovaTrainingSizes j) y_ts = RStar) :
    linearModelLik (anovaDesign0 (anovaTrainingSizes j)) (fun _ ↦ μ) σ y_ts *
        (c₀ * σ ^ (-(1 + q₀))) /
        linearModelMarginal c₀ q₀ (anovaDesign0 (anovaTrainingSizes j)) y_ts =
      anovaPriorLF0 q₀ m ybarS RStar μ σ := by
  have hn_pos : 0 < anovaTotalSize (anovaTrainingSizes j) := by
    rw [anovaTotalSize_anovaTrainingSizes]; omega
  have hR_ols : olsObjective (anovaDesign0 (anovaTrainingSizes j)) y_ts
      (multipleOlsEstimate (anovaDesign0 (anovaTrainingSizes j)) y_ts) = RStar := by
    rwa [olsObjective_anovaDesign0_eq_anovaR0 hn_pos]
  have hpost := linearModelPosterior_eq_anovaSigmaMarginalLF_mul_gaussian hc₀ q₀
    (posDef_gramMatrix_anovaDesign0 hn_pos) (by
      rw [Nat.cast_one, card_anovaObs, anovaTotalSize_anovaTrainingSizes, Nat.cast_add,
        Nat.cast_one]; linarith) (by rw [hR_ols]; exact hR) (WithLp.toLp 2 fun _ ↦ μ) hσ
  rw [show (WithLp.toLp 2 fun _ : Fin 1 ↦ μ).ofLp = fun _ ↦ μ from rfl, card_anovaObs,
    anovaTotalSize_anovaTrainingSizes, Nat.cast_add, Nat.cast_one, hR_ols,
    show ((m : ℝ) + 1 + q₀ - 1) / 2 = ((m : ℝ) + q₀) / 2 by ring,
    multipleOlsEstimate_anovaDesign0 hn_pos, hmean] at hpost
  have hinv : (gramMatrix (anovaDesign0 (anovaTrainingSizes j)))⁻¹ =
      Matrix.diagonal (fun _ : Fin 1 ↦ ((m : ℝ) + 1)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_; ext a b; fin_cases a; fin_cases b
    rw [Matrix.mul_apply, Fin.sum_univ_one, gramMatrix_anovaDesign0,
      anovaTotalSize_anovaTrainingSizes]
    simp [Nat.cast_add, Nat.cast_one, mul_inv_cancel₀ (by positivity : (m : ℝ) + 1 ≠ 0)]
  rw [hpost, show σ ^ 2 • (gramMatrix (anovaDesign0 (anovaTrainingSizes j)))⁻¹ =
      Matrix.diagonal (fun _ : Fin 1 ↦ σ ^ 2 / ((m : ℝ) + 1)) by
      ext a b; fin_cases a; fin_cases b; simp [hinv, div_eq_mul_inv],
    ← prod_gaussianPDFReal_eq_multivariate _ (fun _ ↦ by positivity), Fin.prod_univ_one,
    anovaPriorLF0_of_pos hσ]
/-- Integrating out `μ` from `anovaPriorLF0` recovers `anovaSigmaMarginalLF`. -/
theorem integral_mu_anovaPriorLF0 (q₀ : ℝ) (m : ℕ) (ybarS RStar σ : ℝ) :
    (∫ μ : ℝ, anovaPriorLF0 q₀ m ybarS RStar μ σ) =
      anovaSigmaMarginalLF (((m : ℝ) + q₀) / 2) RStar σ := by
  by_cases hσ : 0 < σ
  · simp_rw [anovaPriorLF0_of_pos hσ]; rw [integral_const_mul,
      integral_gaussianPDFReal_eq_one ybarS (Real.toNNReal_pos.mpr (by positivity)).ne', mul_one]
  · rw [anovaSigmaMarginalLF, ite_eq_right hσ]; simp [anovaPriorLF0, hσ]
/-- Conditional density factorization for `anovaPriorLF0`. -/
theorem anovaPriorLF0_cond_factorization {q₀ : ℝ} {m : ℕ} (hq₀ : 0 < (m : ℝ) + q₀)
    {ybarS RStar μ σ : ℝ} (hR : 0 < RStar) (hσ : 0 < σ) :
    anovaPriorLF0 q₀ m ybarS RStar μ σ / (∫ μ' : ℝ, anovaPriorLF0 q₀ m ybarS RStar μ' σ) =
      gaussianPDFReal ybarS (Real.toNNReal (σ ^ 2 / ((m : ℝ) + 1))) μ := by
  rw [integral_mu_anovaPriorLF0, anovaPriorLF0_of_pos hσ]
  have hpos : 0 < anovaSigmaMarginalLF (((m : ℝ) + q₀) / 2) RStar σ := by
    rw [anovaSigmaMarginalLF_of_pos hσ]
    have := Gamma_pos_of_pos (by positivity : 0 < ((m : ℝ) + q₀) / 2); positivity
  exact mul_div_cancel_left₀ _ hpos.ne'
/-- Iterated and joint product-measure unit-mass normalization of `anovaPriorLF0`. -/
theorem integral_anovaPriorLF0_eq_one {q₀ : ℝ} {m : ℕ} (hq₀ : 0 < (m : ℝ) + q₀)
    (ybarS : ℝ) {RStar : ℝ} (hR : 0 < RStar) :
    (∫ σ : ℝ in Ioi 0, ∫ μ : ℝ, anovaPriorLF0 q₀ m ybarS RStar μ σ) = 1 ∧
      IntegrableOn (fun p : ℝ × ℝ ↦ anovaPriorLF0 q₀ m ybarS RStar p.1 p.2)
        (Set.univ ×ˢ Ioi 0) ∧
      (∫ p : ℝ × ℝ in Set.univ ×ˢ Ioi 0, anovaPriorLF0 q₀ m ybarS RStar p.1 p.2) = 1 := by
  have ha : 0 < ((m : ℝ) + q₀) / 2 := by positivity
  have hprod := integrableOn_and_integral_prod_Ioi_eq_one
    (fun σ ↦ anovaSigmaMarginalLF_nonneg ha hR.le σ)
    (integral_anovaSigmaMarginalLF_Ioi_eq_one ha hR)
    (measurable_anovaPriorLF0_uncurry q₀ m ybarS RStar)
    (fun p ↦ anovaPriorLF0_nonneg hq₀ hR.le ybarS p.1 p.2) (fun σ hσ ↦ by
      dsimp only; simp_rw [anovaPriorLF0_of_pos (mem_Ioi.mp hσ)]
      exact (integrable_gaussianPDFReal _ _).const_mul _)
    (fun σ _ ↦ integral_mu_anovaPriorLF0 q₀ m ybarS RStar σ)
  refine ⟨?_, hprod.1, hprod.2⟩
  simp_rw [integral_mu_anovaPriorLF0]; exact integral_anovaSigmaMarginalLF_Ioi_eq_one ha hR
/-- Alternative-model joint least favorable prior $\pi_1^{\mathrm{LF}}(\boldsymbol{\mu}, \sigma)$
for one-way ANOVA. -/
def anovaPriorLF1 {m : ℕ} (q₁ : ℝ) (j : Fin m) (ybarS RStar : ℝ) (μ : Fin m → ℝ) (σ : ℝ) : ℝ :=
  if 0 < σ then anovaSigmaMarginalLF ((1 + q₁) / 2) RStar σ *
    ∏ i : Fin m, gaussianPDFReal ybarS (Real.toNNReal (σ ^ 2 / (anovaTrainingSizes j i : ℝ))) (μ i)
  else 0
lemma anovaPriorLF1_of_pos {m : ℕ} {q₁ : ℝ} {j : Fin m} {ybarS RStar : ℝ} {μ : Fin m → ℝ}
    {σ : ℝ} (hσ : 0 < σ) :
    anovaPriorLF1 q₁ j ybarS RStar μ σ = anovaSigmaMarginalLF ((1 + q₁) / 2) RStar σ *
      ∏ i : Fin m, gaussianPDFReal ybarS
        (Real.toNNReal (σ ^ 2 / (anovaTrainingSizes j i : ℝ))) (μ i) := by
  rw [anovaPriorLF1, ite_eq_left hσ]
lemma anovaPriorLF1_nonneg {m : ℕ} {q₁ : ℝ} (hq₁ : 0 < 1 + q₁) (j : Fin m) (ybarS : ℝ)
    {RStar : ℝ} (hR : 0 ≤ RStar) (μ : Fin m → ℝ) (σ : ℝ) :
    0 ≤ anovaPriorLF1 q₁ j ybarS RStar μ σ := by
  rw [anovaPriorLF1]; split_ifs
  · exact mul_nonneg (anovaSigmaMarginalLF_nonneg (by positivity) hR σ)
      (Finset.prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _)
  · exact le_rfl
@[fun_prop]
lemma measurable_anovaPriorLF1_uncurry {m : ℕ} (q₁ : ℝ) (j : Fin m) (ybarS RStar : ℝ) :
    Measurable fun p : (Fin m → ℝ) × ℝ ↦ anovaPriorLF1 q₁ j ybarS RStar p.1 p.2 := by
  unfold anovaPriorLF1
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  refine ((measurable_anovaSigmaMarginalLF _ _).comp measurable_snd).mul
    (Finset.measurable_prod Finset.univ fun i _ ↦ measurable_uncurry_gaussianPDFReal.comp
      (measurable_const.prodMk (((measurable_snd.pow_const 2).div_const _).real_toNNReal.prodMk
        ((measurable_pi_apply i).comp measurable_fst))))
private lemma smul_inv_gramMatrix_anovaDesign1_training {m : ℕ} (j : Fin m) (σ : ℝ) :
    σ ^ 2 • (gramMatrix (anovaDesign1 (anovaTrainingSizes j)))⁻¹ =
      Matrix.diagonal fun i : Fin m ↦ σ ^ 2 / (anovaTrainingSizes j i : ℝ) := by
  have hinv : (gramMatrix (anovaDesign1 (anovaTrainingSizes j)))⁻¹ =
      Matrix.diagonal fun i : Fin m ↦ (anovaTrainingSizes j i : ℝ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_; rw [gramMatrix_anovaDesign1, Matrix.diagonal_mul_diagonal]
    ext a b; by_cases hab : a = b
    · subst hab; simp [mul_inv_cancel₀
        (Nat.cast_ne_zero.mpr (anovaTrainingSizes_pos j a).ne' : (anovaTrainingSizes j a : ℝ) ≠ 0)]
    · simp [hab]
  ext a b; by_cases hab : a = b <;> simp [hinv, hab, div_eq_mul_inv]
/-- Explicit multivariate-Gaussian factorization of `anovaPriorLF1`. -/
theorem anovaPriorLF1_eq_mul_multivariateGaussianPDFReal {m : ℕ} {q₁ : ℝ} (j : Fin m)
    (ybarS RStar : ℝ) (μ : Fin m → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    anovaPriorLF1 q₁ j ybarS RStar μ σ =
      anovaSigmaMarginalLF ((1 + q₁) / 2) RStar σ *
        multivariateGaussianPDFReal (WithLp.toLp 2 fun _ ↦ ybarS)
          (σ ^ 2 • (gramMatrix (anovaDesign1 (anovaTrainingSizes j)))⁻¹) (WithLp.toLp 2 μ) := by
  rw [anovaPriorLF1_of_pos hσ, smul_inv_gramMatrix_anovaDesign1_training,
    prod_gaussianPDFReal_eq_multivariate _
      (fun i ↦ div_pos (sq_pos_of_pos hσ) (Nat.cast_pos.mpr (anovaTrainingSizes_pos j i)))]
/-- Explicit product Normal-Inverse-Gamma kernel formula for `anovaPriorLF1`. -/
theorem anovaPriorLF1_eq_kernel {m : ℕ} {q₁ : ℝ} (j : Fin m) (ybarS RStar : ℝ) (μ : Fin m → ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    anovaPriorLF1 q₁ j ybarS RStar μ σ =
      (2 * (RStar / 2) ^ ((1 + q₁) / 2) / Gamma ((1 + q₁) / 2) * √2 *
          (2 * π) ^ (-(m : ℝ) / 2)) * σ ^ (-((m : ℝ) + q₁ + 2)) *
        exp (-(RStar + ∑ i : Fin m, (anovaTrainingSizes j i : ℝ) * (μ i - ybarS) ^ 2) /
          (2 * σ ^ 2)) := by
  rw [anovaPriorLF1_of_pos hσ, anovaSigmaMarginalLF_of_pos hσ]
  have hfac : ∀ i : Fin m, gaussianPDFReal ybarS
      (Real.toNNReal (σ ^ 2 / (anovaTrainingSizes j i : ℝ))) (μ i) =
      ((2 * π) ^ (-(1 : ℝ) / 2) * σ⁻¹ * √(anovaTrainingSizes j i : ℝ)) *
        exp (-((anovaTrainingSizes j i : ℝ) * (μ i - ybarS) ^ 2) / (2 * σ ^ 2)) := fun i ↦ by
    have hni : (0 : ℝ) < anovaTrainingSizes j i := Nat.cast_pos.mpr (anovaTrainingSizes_pos j i)
    rw [gaussianPDFReal_def]; dsimp only; rw [Real.coe_toNNReal _ (by positivity)]
    congr 1
    · refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [inv_pow, mul_pow, mul_pow, sq_sqrt (by positivity), ← rpow_natCast ((2 * π) ^ _) 2,
        ← rpow_mul (by positivity), show (-(1 : ℝ) / 2) * (2 : ℕ) = -1 by norm_num, rpow_neg_one,
        sq_sqrt hni.le]; field_simp [pi_ne_zero, hσ.ne', hni.ne']
    · congr 1; field_simp [hσ.ne', hni.ne']
  simp_rw [hfac, Finset.prod_mul_distrib]
  rw [← exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib,
    show (∏ _i : Fin m, (2 * π) ^ (-(1 : ℝ) / 2)) = (2 * π) ^ (-(m : ℝ) / 2) by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← rpow_natCast,
        ← rpow_mul (by positivity)]; congr 1; ring,
    show (∏ _i : Fin m, σ⁻¹) = σ ^ (-(m : ℝ)) by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, ← rpow_natCast,
        ← rpow_neg hσ.le],
    show (∏ i : Fin m, √(anovaTrainingSizes j i : ℝ)) = √2 by
      rw [Finset.prod_eq_single j (fun i _ hij ↦ by simp [anovaTrainingSizes, hij])
        (fun h ↦ (h (Finset.mem_univ j)).elim)]; simp [anovaTrainingSizes]]
  calc _ = (2 * (RStar / 2) ^ ((1 + q₁) / 2) / Gamma ((1 + q₁) / 2) * √2 *
          (2 * π) ^ (-(m : ℝ) / 2)) * (σ ^ (-(2 * ((1 + q₁) / 2) + 1)) * σ ^ (-(m : ℝ))) *
          (exp (-RStar / (2 * σ ^ 2)) * exp ((-∑ i : Fin m,
            (anovaTrainingSizes j i : ℝ) * (μ i - ybarS) ^ 2) / (2 * σ ^ 2))) := by ring
    _ = _ := by
        rw [← rpow_add hσ, show -(2 * ((1 + q₁) / 2) + 1) + -(m : ℝ) = -((m : ℝ) + q₁ + 2) by ring,
          ← exp_add, ← add_div]; congr 3; ring
/-- Under $M_1$ on an extreme minimal training sample `y_ts` with all group means equal to `ybarS`
and residual `RStar > 0`, the normalized posterior equals `anovaPriorLF1 q₁ j ybarS RStar μ σ`. -/
theorem anovaPriorLF1_eq_posterior {m : ℕ} (j : Fin m) {c₁ q₁ ybarS RStar σ : ℝ}
    (hc₁ : c₁ ≠ 0) (hq₁ : 0 < 1 + q₁) (hσ : 0 < σ) (hR : 0 < RStar) (μ : Fin m → ℝ)
    {y_ts : AnovaObs (anovaTrainingSizes j) → ℝ}
    (hmean : ∀ i, anovaGroupMean (anovaTrainingSizes j) y_ts i = ybarS)
    (hres : anovaR1 (anovaTrainingSizes j) y_ts = RStar) :
    linearModelLik (anovaDesign1 (anovaTrainingSizes j)) μ σ y_ts * (c₁ * σ ^ (-(1 + q₁))) /
        linearModelMarginal c₁ q₁ (anovaDesign1 (anovaTrainingSizes j)) y_ts =
      anovaPriorLF1 q₁ j ybarS RStar μ σ := by
  have hR_ols : olsObjective (anovaDesign1 (anovaTrainingSizes j)) y_ts
      (multipleOlsEstimate (anovaDesign1 (anovaTrainingSizes j)) y_ts) = RStar := by
    rwa [olsObjective_anovaDesign1_eq_anovaR1 (anovaTrainingSizes_pos j)]
  have hpost := linearModelPosterior_eq_anovaSigmaMarginalLF_mul_gaussian hc₁ q₁
    (posDef_gramMatrix_anovaDesign1 (anovaTrainingSizes_pos j)) (by
      rw [card_anovaObs, anovaTotalSize_anovaTrainingSizes, Nat.cast_add, Nat.cast_one]; linarith)
    (by rw [hR_ols]; exact hR) (WithLp.toLp 2 μ) hσ
  rw [card_anovaObs, anovaTotalSize_anovaTrainingSizes, Nat.cast_add, Nat.cast_one, hR_ols,
    multipleOlsEstimate_anovaDesign1 (anovaTrainingSizes_pos j), show anovaGroupMean
      (anovaTrainingSizes j) y_ts = fun _ ↦ ybarS from funext hmean,
    show (((m : ℝ) + 1) + q₁ - m) / 2 = (1 + q₁) / 2 by ring,
    show (WithLp.toLp 2 μ).ofLp = μ from rfl] at hpost
  rw [hpost, anovaPriorLF1_eq_mul_multivariateGaussianPDFReal j ybarS RStar μ hσ]
/-- Integrating out `μ : Fin m → ℝ` from `anovaPriorLF1` recovers `anovaSigmaMarginalLF`. -/
theorem integral_mu_anovaPriorLF1 {m : ℕ} (q₁ : ℝ) (j : Fin m) (ybarS RStar σ : ℝ) :
    (∫ μ : Fin m → ℝ, anovaPriorLF1 q₁ j ybarS RStar μ σ) =
      anovaSigmaMarginalLF ((1 + q₁) / 2) RStar σ := by
  by_cases hσ : 0 < σ
  · simp_rw [anovaPriorLF1_of_pos hσ]; rw [integral_const_mul,
      integral_fintype_prod_volume_eq_prod fun i x ↦
        gaussianPDFReal ybarS (Real.toNNReal (σ ^ 2 / (anovaTrainingSizes j i : ℝ))) x,
      Finset.prod_eq_one fun i _ ↦ integral_gaussianPDFReal_eq_one ybarS
        (Real.toNNReal_pos.mpr (div_pos (sq_pos_of_pos hσ)
          (Nat.cast_pos.mpr (anovaTrainingSizes_pos j i)))).ne', mul_one]
  · rw [anovaSigmaMarginalLF, ite_eq_right hσ]; simp [anovaPriorLF1, hσ]
/-- Conditional density factorization for `anovaPriorLF1`. -/
theorem anovaPriorLF1_cond_factorization {m : ℕ} {q₁ : ℝ} (hq₁ : 0 < 1 + q₁) (j : Fin m)
    {ybarS RStar : ℝ} (hR : 0 < RStar) (μ : Fin m → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    anovaPriorLF1 q₁ j ybarS RStar μ σ / (∫ μ' : Fin m → ℝ, anovaPriorLF1 q₁ j ybarS RStar μ' σ) =
      ∏ i : Fin m, gaussianPDFReal ybarS (Real.toNNReal (σ ^ 2 / (anovaTrainingSizes j i : ℝ)))
        (μ i) := by
  rw [integral_mu_anovaPriorLF1, anovaPriorLF1_of_pos hσ]
  have := Gamma_pos_of_pos (by positivity : 0 < (1 + q₁) / 2)
  exact mul_div_cancel_left₀ _ (by rw [anovaSigmaMarginalLF_of_pos hσ]; positivity)
/-- Iterated (over `Fin m → ℝ` and `EuclideanSpace ℝ (Fin m)`) and joint product-measure unit-mass
normalization of `anovaPriorLF1`. -/
theorem integral_anovaPriorLF1_eq_one {m : ℕ} {q₁ : ℝ} (hq₁ : 0 < 1 + q₁) (j : Fin m)
    (ybarS : ℝ) {RStar : ℝ} (hR : 0 < RStar) :
    (∫ σ : ℝ in Ioi 0, ∫ μ : Fin m → ℝ, anovaPriorLF1 q₁ j ybarS RStar μ σ) = 1 ∧
      (∫ σ : ℝ in Ioi 0,
        ∫ μ : EuclideanSpace ℝ (Fin m), anovaPriorLF1 q₁ j ybarS RStar μ.ofLp σ) = 1 ∧
      IntegrableOn (fun p : (Fin m → ℝ) × ℝ ↦ anovaPriorLF1 q₁ j ybarS RStar p.1 p.2)
        (Set.univ ×ˢ Ioi 0) ∧
      (∫ p : (Fin m → ℝ) × ℝ in Set.univ ×ˢ Ioi 0,
        anovaPriorLF1 q₁ j ybarS RStar p.1 p.2) = 1 := by
  have ha : 0 < (1 + q₁) / 2 := by positivity
  have hiter : (∫ σ : ℝ in Ioi 0, ∫ μ : Fin m → ℝ, anovaPriorLF1 q₁ j ybarS RStar μ σ) = 1 := by
    simp_rw [integral_mu_anovaPriorLF1]; exact integral_anovaSigmaMarginalLF_Ioi_eq_one ha hR
  have hprod := integrableOn_and_integral_prod_Ioi_eq_one
    (fun σ ↦ anovaSigmaMarginalLF_nonneg ha hR.le σ)
    (integral_anovaSigmaMarginalLF_Ioi_eq_one ha hR)
    (measurable_anovaPriorLF1_uncurry q₁ j ybarS RStar)
    (fun p ↦ anovaPriorLF1_nonneg hq₁ j ybarS hR.le p.1 p.2) (fun σ hσ ↦ by
      dsimp only; simp_rw [anovaPriorLF1_of_pos (mem_Ioi.mp hσ)]
      exact (Integrable.fintype_prod fun i ↦ integrable_gaussianPDFReal ybarS _).const_mul _)
    (fun σ _ ↦ integral_mu_anovaPriorLF1 q₁ j ybarS RStar σ)
  refine ⟨hiter, ?_, hprod.1, hprod.2⟩
  simp_rw [fun σ ↦ ((PiLp.volume_preserving_toLp (Fin m)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurableEmbedding
    (g := fun μ : EuclideanSpace ℝ (Fin m) ↦ anovaPriorLF1 q₁ j ybarS RStar μ.ofLp σ)).symm]
  exact hiter
end ANOVALeastFavorablePriors
end Papers.arxiv_2607_10035
