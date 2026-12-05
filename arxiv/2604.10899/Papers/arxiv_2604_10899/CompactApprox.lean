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

public import Papers.arxiv_2604_10899.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Moment Necessity, Abstract Meta Criterion, and Uniform Ball Approximation

This module formalizes the universal second-moment necessity theorem, the abstract
uniform-integrability Kullback–Leibler approximation criterion, isotropic Gaussian mollification,
and uniform approximation of continuous probability densities on compact balls by finite Gaussian
mixtures on $\mathbb{R}^d$, under standard Lean axioms.

## Main declarations

- **Uniform integrability and Kullback–Leibler convergence**: `tendsto_densityKL_zero_of_ui`.
- **Quadratic exponential moments and second-moment necessity**:
  `exists_integrable_exp_norm_sq_of_mem_gmmClass`, `hasFiniteSecondMoment_of_densityKL_lt_top`,
  and `hasFiniteSecondMoment_of_iInf_densityKL_eq_zero`.
- **Abstract meta equivalence criterion**: `iInf_densityKL_eq_zero_iff_of_class`.
- **Isotropic Gaussian kernel and convolution mollifier**: `isotropicGaussianPDF`,
  `posDef_sq_smul_one`, `isotropicGaussianPDF_eq`, `isotropicGaussianPDF_mem_gmmClass`,
  `translate_isotropicGaussianPDF_eq`, `translate_isotropicGaussianPDF_mem_gmmClass`,
  `gaussianMollify`, `continuous_gaussianMollify`, `pos_gaussianMollify`,
  `isProbDensity_gaussianMollify`, `tendsto_gaussianMollify_of_continuousAt`, and
  `exists_mem_gmmClass_sub_gaussianMollify_lt_on_closedBall`.
- **Uniform approximation on closed balls by finite Gaussian mixtures**:
  `exists_mem_gmmClass_abs_sub_lt_on_closedBall` and `exists_mem_gmmClass_sup_sub_lt`.

## Source correspondence

- Section (`\label{sec:meta}` in `arXiv:2604.10899v1`):
  - Sufficiency via uniform integrability (`\label{prop:UIKL}`): `tendsto_densityKL_zero_of_ui`.
  - Quadratic exponential moment of finite Gaussian mixtures (`\label{lem:gauss-exp}`):
    `exists_integrable_exp_norm_sq_of_mem_gmmClass`.
  - Universal necessity of finite second moment (`\label{thm:necessity}`):
    `hasFiniteSecondMoment_of_densityKL_lt_top`, `hasFiniteSecondMoment_of_iInf_densityKL_eq_zero`.
  - Abstract meta equivalence (`\label{thm:metaiff}`): `iInf_densityKL_eq_zero_iff_of_class`.
- Appendix (`\label{lem:compactapprox}` in `arXiv:2604.10899v1`):
  `exists_mem_gmmClass_sup_sub_lt`, `exists_mem_gmmClass_abs_sub_lt_on_closedBall`, and the
  supporting isotropic Gaussian mollification API.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2604_10899

/-! ### Uniform integrability and Kullback–Leibler convergence -/

/-- If a sequence $(g_m)_{m \in \mathbb{N}}$ of probability densities on $\mathbb{R}^d$ is strictly
positive $F$-almost everywhere, satisfies $f / g_m \to 1$ $F$-almost everywhere, and has uniformly
integrable positive log-ratios $\log_+(f / g_m)$ under $F = \mathrm{densityMeasure}(f)$, then
$\mathrm{KL}(f \Vert g_m) \to 0$. -/
theorem tendsto_densityKL_zero_of_ui {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsProbDensity f) (hg : ∀ m, IsProbDensity (g m))
    (hpos : ∀ m, ∀ᵐ x ∂densityMeasure f, 0 < g m x)
    (hratio : ∀ᵐ x ∂densityMeasure f,
      Filter.Tendsto (fun m ↦ f x / g m x) Filter.atTop (nhds 1))
    (hUI : IsUniformlyIntegrableNonneg (densityMeasure f)
      (fun m x ↦ Real.posLog (f x / g m x))) :
    Filter.Tendsto (fun m ↦ densityKL f (g m)) Filter.atTop (nhds 0) := by
  have hprob : IsProbabilityMeasure (densityMeasure f) := hf.isProbabilityMeasure_densityMeasure
  have hposLog_one : Real.posLog 1 = 0 := by
    rw [Real.posLog_def]
    simp
  have hae_zero : ∀ᵐ x ∂densityMeasure f,
      Tendsto (fun m ↦ Real.posLog (f x / g m x)) atTop (nhds 0) := by
    filter_upwards [hratio] with x hx
    exact hposLog_one ▸ (Real.continuous_posLog.tendsto 1).comp hx
  have hint_zero :
      Tendsto (fun m ↦ ∫ x, Real.posLog (f x / g m x) ∂densityMeasure f) atTop (nhds 0) :=
    vitali_convergence_nonneg hUI hae_zero
  have hofReal_zero :
      Tendsto (fun m ↦ ENNReal.ofReal (∫ x, Real.posLog (f x / g m x) ∂densityMeasure f))
        atTop (nhds 0) :=
    ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp hint_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hofReal_zero
    (fun _ ↦ zero_le)
    (fun m ↦ (densityKL_le_ofReal_integral_posLog hf (hg m) (hpos m) (hUI.integrable m)).2)

/-! ### Quadratic exponential moments and universal second-moment necessity -/

private lemma exists_integrable_exp_norm_sq_multivariateGaussianPDFReal {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    ∃ C > 0, Integrable
      (fun x ↦ Real.exp (C * ‖x‖ ^ 2) * TauCeti.Probability.multivariateGaussianPDFReal μ S x)
      volume := by
  obtain ⟨C, hC_pos, hint⟩ :=
    ProbabilityTheory.IsGaussian.exists_integrable_exp_sq
      (ProbabilityTheory.multivariateGaussian μ S)
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ,
    TauCeti.Probability.multivariateGaussianPDF_def, ← densityMeasure_def,
    integrable_densityMeasure_iff (TauCeti.Probability.measurable_multivariateGaussianPDFReal μ S)
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ S)] at hint
  exact ⟨C, hC_pos, hint⟩

private lemma integrable_exp_norm_sq_mono {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x) {t₀ C : ℝ} (ht₀ : t₀ ≤ C)
    (hint : Integrable (fun x ↦ Real.exp (C * ‖x‖ ^ 2) * φ x) volume) :
    Integrable (fun x ↦ Real.exp (t₀ * ‖x‖ ^ 2) * φ x) volume := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (t₀ * ‖x‖ ^ 2) * φ x) := by
    fun_prop
  refine hint.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hφ_nn x))]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hφ_nn x)
  exact mul_le_mul_of_nonneg_right ht₀ (sq_nonneg ‖x‖)

/-- Every finite Gaussian mixture density $g \in \mathcal{M}$ admits some $t_0 > 0$ such that
$x \mapsto e^{t_0 \lVert x \rVert^2} g(x)$ is Lebesgue integrable on $\mathbb{R}^d$. -/
theorem exists_integrable_exp_norm_sq_of_mem_gmmClass {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : g ∈ gmmClass d) :
    ∃ t₀ > 0, Integrable (fun x ↦ Real.exp (t₀ * ‖x‖ ^ 2) * g x) volume := by
  obtain ⟨m, w, μ, S, -, hw_sum, hS, hg_eq⟩ := mem_gmmClass_iff.1 hg
  have hm : Nonempty (Fin m) := by
    by_contra! hemp
    have hzero : ∑ j : Fin m, w j = 0 := Finset.sum_eq_zero fun j _ ↦ hemp.elim j
    linarith
  choose C hC_pos hC_int using
    fun j : Fin m ↦ exists_integrable_exp_norm_sq_multivariateGaussianPDFReal (μ j) (hS j)
  let t₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty C
  have ht₀_pos : 0 < t₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun j _ ↦ hC_pos j
  refine ⟨t₀, ht₀_pos, ?_⟩
  have hterm : ∀ j : Fin m, Integrable (fun x ↦ Real.exp (t₀ * ‖x‖ ^ 2) *
      (w j * TauCeti.Probability.multivariateGaussianPDFReal (μ j) (S j) x)) volume := fun j ↦ by
    have hj := integrable_exp_norm_sq_mono
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal (μ j) (S j))
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg (μ j) (S j))
      (Finset.inf'_le C (Finset.mem_univ j)) (hC_int j)
    refine (hj.const_mul (w j)).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    ring
  refine (integrable_finsetSum Finset.univ fun j _ ↦ hterm j).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [← Finset.mul_sum, ← hg_eq x]

/-- Universal second-moment necessity: if a probability density $f$ on $\mathbb{R}^d$ has finite
Kullback–Leibler divergence $\mathrm{KL}(f \Vert g) < \infty$ to some finite Gaussian mixture
$g \in \mathcal{M}$, then $f$ has finite second moment. -/
theorem hasFiniteSecondMoment_of_densityKL_lt_top {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsProbDensity f) (hg : g ∈ gmmClass d) (hkl : densityKL f g < ⊤) :
    HasFiniteSecondMoment f := by
  obtain ⟨t₀, ht₀_pos, hint_exp⟩ := exists_integrable_exp_norm_sq_of_mem_gmmClass hg
  have hg_dens : IsProbDensity g := isProbDensity_of_mem_gmmClass hg
  have hmeas_φ : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ t₀ * ‖x‖ ^ 2) :=
    (continuous_const.mul (continuous_norm.pow 2)).measurable
  have hnn_φ : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ t₀ * ‖x‖ ^ 2 :=
    fun x ↦ mul_nonneg ht₀_pos.le (sq_nonneg ‖x‖)
  have hint_φ : Integrable (fun x ↦ t₀ * ‖x‖ ^ 2) (densityMeasure f) :=
    (variational_entropy_inequality_real hf hg_dens hkl hmeas_φ hnn_φ hint_exp).1
  have hint_sq : Integrable (fun x ↦ ‖x‖ ^ 2) (densityMeasure f) := by
    refine (hint_φ.const_mul t₀⁻¹).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ ht₀_pos.ne', one_mul]
  exact (hasFiniteSecondMoment_iff_integrable_densityMeasure hf.measurable hf.nonneg).2 hint_sq

/-- If a probability density $f$ on $\mathbb{R}^d$ satisfies
$\inf_{g \in \mathcal{M}} \mathrm{KL}(f \Vert g) = 0$, then $f$ has finite second moment. -/
theorem hasFiniteSecondMoment_of_iInf_densityKL_eq_zero {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsProbDensity f) (hinf : (⨅ g ∈ gmmClass d, densityKL f g) = 0) :
    HasFiniteSecondMoment f := by
  have hlt : (⨅ g ∈ gmmClass d, densityKL f g) < ⊤ := hinf.trans_lt ENNReal.zero_lt_top
  obtain ⟨g, hg_lt⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hg_mem, hkl⟩ := iInf_lt_iff.1 hg_lt
  exact hasFiniteSecondMoment_of_densityKL_lt_top hf hg_mem hkl

/-! ### Abstract meta equivalence criterion -/

/-- Abstract meta equivalence for Kullback–Leibler approximation by finite Gaussian mixtures: on any
class $\mathcal{F}$ of probability densities for which finite second moment implies the existence of
finite Gaussian mixtures $(g_m)_{m \in \mathbb{N}}$ with $f / g_m \to 1$ $F$-almost everywhere and
uniformly integrable positive log-ratios $\log_+(f / g_m)$ under $F$, one has
$\inf_{g \in \mathcal{M}} \mathrm{KL}(f \Vert g) = 0$ if and only if $f$ has finite second moment.
-/
theorem iInf_densityKL_eq_zero_iff_of_class {d : ℕ}
    {ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hℱ : ∀ f ∈ ℱ, IsProbDensity f)
    (happrox : ∀ f ∈ ℱ, HasFiniteSecondMoment f →
      ∃ g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ m, g m ∈ gmmClass d) ∧
        (∀ᵐ x ∂densityMeasure f, Filter.Tendsto (fun m ↦ f x / g m x) Filter.atTop (nhds 1)) ∧
        IsUniformlyIntegrableNonneg (densityMeasure f) (fun m x ↦ Real.posLog (f x / g m x)))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ ℱ) :
    (⨅ g ∈ gmmClass d, densityKL f g) = 0 ↔ HasFiniteSecondMoment f := by
  refine ⟨hasFiniteSecondMoment_of_iInf_densityKL_eq_zero (hℱ f hf), fun hmom ↦ ?_⟩
  obtain ⟨g, hg_mem, hratio, hUI⟩ := happrox f hf hmom
  have htend : Tendsto (fun m ↦ densityKL f (g m)) atTop (nhds 0) :=
    tendsto_densityKL_zero_of_ui (hℱ f hf)
      (fun m ↦ isProbDensity_of_mem_gmmClass (hg_mem m))
      (fun m ↦ ae_of_all _ (pos_of_mem_gmmClass (hg_mem m)))
      hratio hUI
  exact nonpos_iff_eq_zero.1
    (ge_of_tendsto' htend fun m ↦ biInf_le (fun g' ↦ densityKL f g') (hg_mem m))

/-! ### Isotropic Gaussian kernel and Gaussian convolution mollifier -/

/-- The centered isotropic Gaussian density $\varphi(x; 0, \sigma^2 I_d)$ on $\mathbb{R}^d$. -/
noncomputable def isotropicGaussianPDF {d : ℕ} (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal 0
    ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) x

theorem isotropicGaussianPDF_def {d : ℕ} (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianPDF σ x =
      TauCeti.Probability.multivariateGaussianPDFReal 0
        ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) x := by
  rfl

/-- For $\sigma \ne 0$, the isotropic covariance matrix $\sigma^2 I_d$ is positive definite. -/
theorem posDef_sq_smul_one {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0) :
    ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)

/-- Explicit radial formula for the centered isotropic Gaussian density on $\mathbb{R}^d$ when
$\sigma > 0$:
$\varphi(x; 0, \sigma^2 I_d) = (2 \pi \sigma^2)^{-d / 2} \exp(-\lVert x \rVert^2 / (2 \sigma^2))$.
-/
theorem isotropicGaussianPDF_eq {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianPDF σ x =
      (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2)) := by
  rw [isotropicGaussianPDF_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  have hdet : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det = (σ ^ 2) ^ d := by simp
  have hdet_rpow : (((σ ^ 2) ^ d : ℝ)) ^ (-(1 : ℝ) / 2) = (σ ^ 2) ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_natCast (σ ^ 2) d, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hpref :
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * (σ ^ 2) ^ (-(d : ℝ) / 2) =
        (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) :=
    (Real.mul_rpow (by positivity) (by positivity)).symm
  have hinv :
      ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
        (σ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ (pow_ne_zero 2 hσ.ne'), one_smul]
  have hlin :
      (((σ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin x) = (σ ^ 2)⁻¹ • x := by
    simp
  rw [Fintype.card_fin, hdet, hdet_rpow, hpref, sub_zero, hinv, hlin,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  congr 2
  ring

/-- The centered isotropic Gaussian density is even on $\mathbb{R}^d$. -/
@[simp, grind =]
theorem isotropicGaussianPDF_neg {d : ℕ} (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianPDF σ (-x) = isotropicGaussianPDF σ x := by
  rw [isotropicGaussianPDF_def, isotropicGaussianPDF_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [sub_zero, map_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- For $\sigma > 0$, the centered isotropic Gaussian density belongs to `gmmClass d`. -/
theorem isotropicGaussianPDF_mem_gmmClass {d : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    (isotropicGaussianPDF σ : EuclideanSpace ℝ (Fin d) → ℝ) ∈ gmmClass d :=
  multivariateGaussianPDFReal_mem_gmmClass 0 (posDef_sq_smul_one hσ.ne')

/-- Translating `isotropicGaussianPDF σ` by $\mu \in \mathbb{R}^d$ yields the multivariate Gaussian
density with mean $\mu$ and covariance $\sigma^2 I_d$. -/
theorem translate_isotropicGaussianPDF_eq {d : ℕ} (σ : ℝ)
    (μ x : EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianPDF σ (x - μ) =
      TauCeti.Probability.multivariateGaussianPDFReal μ
        ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) x := by
  rw [isotropicGaussianPDF_def, TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [sub_zero]

/-- For $\sigma > 0$ and $\mu \in \mathbb{R}^d$, the translated isotropic Gaussian density
$x \mapsto \varphi(x - \mu; 0, \sigma^2 I_d)$ belongs to `gmmClass d`. -/
theorem translate_isotropicGaussianPDF_mem_gmmClass {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ (Fin d)) :
    (fun x ↦ isotropicGaussianPDF σ (x - μ)) ∈ gmmClass d := by
  have heq : (fun x ↦ isotropicGaussianPDF σ (x - μ)) =
      TauCeti.Probability.multivariateGaussianPDFReal μ
        ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    funext (translate_isotropicGaussianPDF_eq σ μ)
  rw [heq]
  exact multivariateGaussianPDFReal_mem_gmmClass μ (posDef_sq_smul_one hσ.ne')

/-- For $\sigma > 0$, the Lebesgue integral of `isotropicGaussianPDF σ` over $\mathbb{R}^d$ is $1$.
-/
@[simp]
theorem integral_isotropicGaussianPDF {d : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : EuclideanSpace ℝ (Fin d), isotropicGaussianPDF σ x = 1 :=
  (isProbDensity_of_mem_gmmClass (isotropicGaussianPDF_mem_gmmClass hσ)).integral_eq_one

private lemma isotropicGaussianPDF_sub_comm {d : ℕ} (σ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianPDF σ (x - y) = isotropicGaussianPDF σ (y - x) := by
  rw [← neg_sub y x, isotropicGaussianPDF_neg]

private lemma isProbDensity_isotropicGaussianPDF_sub_left {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    IsProbDensity (fun y ↦ isotropicGaussianPDF σ (x - y)) := by
  have heq : (fun y ↦ isotropicGaussianPDF σ (x - y)) =
      fun y ↦ isotropicGaussianPDF σ (y - x) :=
    funext fun y ↦ isotropicGaussianPDF_sub_comm σ x y
  rw [heq]
  exact isProbDensity_of_mem_gmmClass (translate_isotropicGaussianPDF_mem_gmmClass hσ x)

private lemma isotropicGaussianPDF_nonneg {d : ℕ} (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ isotropicGaussianPDF σ x :=
  TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 _ x

private lemma isotropicGaussianPDF_pos {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < isotropicGaussianPDF σ x :=
  pos_of_mem_gmmClass (isotropicGaussianPDF_mem_gmmClass hσ) x

private lemma isotropicGaussianPDF_le_peak {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianPDF σ x ≤ (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) := by
  rw [isotropicGaussianPDF_eq hσ x]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg ‖x‖)) (by positivity)

private lemma continuous_isotropicGaussianPDF {d : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    Continuous (isotropicGaussianPDF σ : EuclideanSpace ℝ (Fin d) → ℝ) :=
  continuous_of_mem_gmmClass (isotropicGaussianPDF_mem_gmmClass hσ)

/-- Gaussian convolution mollifier $(f * \varphi_\sigma)(x) = \int_{\mathbb{R}^d} f(y)
\varphi(x - y; 0, \sigma^2 I_d)\,\mathrm{d}y$ of a real-valued function $f$ on $\mathbb{R}^d$. -/
noncomputable def gaussianMollify {d : ℕ} (σ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, f y * isotropicGaussianPDF σ (x - y)

theorem gaussianMollify_def {d : ℕ} (σ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianMollify σ f x = ∫ y, f y * isotropicGaussianPDF σ (x - y) := by
  rfl

/-- Mollifying the zero function yields zero everywhere. -/
@[simp, grind =]
theorem gaussianMollify_zero {d : ℕ} (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianMollify σ (0 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
  simp [gaussianMollify_def]

private lemma integrable_mul_isotropicGaussianPDF {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsProbDensity f)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ f y * isotropicGaussianPDF σ (x - y)) volume := by
  set M : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2)
  have hmeas : Measurable (fun y ↦ f y * isotropicGaussianPDF σ (x - y)) :=
    hf.measurable.mul
      ((continuous_isotropicGaussianPDF hσ).comp (continuous_const.sub continuous_id)).measurable
  refine (hf.integrable.const_mul M).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hf.nonneg y) (isotropicGaussianPDF_nonneg σ (x - y))),
    mul_comm]
  exact mul_le_mul_of_nonneg_right (isotropicGaussianPDF_le_peak hσ (x - y)) (hf.nonneg y)

/-- For $\sigma > 0$ and any probability density $f$ on $\mathbb{R}^d$, the Gaussian mollification
`gaussianMollify σ f` is continuous on $\mathbb{R}^d$. -/
theorem continuous_gaussianMollify {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsProbDensity f) :
    Continuous (gaussianMollify σ f) := by
  set M : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2)
  rw [continuous_iff_continuousAt]
  intro x₀
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ M * f y)
    (Eventually.of_forall fun x ↦
      (integrable_mul_isotropicGaussianPDF hσ hf x).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ae_of_all _ fun y ↦ ?_)
    (hf.integrable.const_mul M)
    (ae_of_all _ fun y ↦ ?_)
  · rw [Real.norm_of_nonneg (mul_nonneg (hf.nonneg y) (isotropicGaussianPDF_nonneg σ (x - y))),
      mul_comm]
    exact mul_le_mul_of_nonneg_right (isotropicGaussianPDF_le_peak hσ (x - y)) (hf.nonneg y)
  · exact (continuous_const.mul
      ((continuous_isotropicGaussianPDF hσ).comp (continuous_id.sub continuous_const))).continuousAt

/-- For $\sigma > 0$ and any probability density $f$ on $\mathbb{R}^d$, `gaussianMollify σ f` is
strictly positive everywhere on $\mathbb{R}^d$. -/
theorem pos_gaussianMollify {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsProbDensity f)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < gaussianMollify σ f x := by
  have hnn : ∀ y, 0 ≤ f y * isotropicGaussianPDF σ (x - y) :=
    fun y ↦ mul_nonneg (hf.nonneg y) (isotropicGaussianPDF_nonneg σ (x - y))
  have hint := integrable_mul_isotropicGaussianPDF hσ hf x
  have hge : 0 ≤ gaussianMollify σ f x := integral_nonneg hnn
  rcases hge.eq_or_lt with hzero | hpos
  · exfalso
    have hae : (fun y ↦ f y * isotropicGaussianPDF σ (x - y)) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg hnn hint).1 hzero.symm
    have hf_ae : ∀ᵐ y ∂volume, f y = (0 : ℝ) := by
      filter_upwards [hae] with y hy
      exact (mul_eq_zero.1 hy).resolve_right (isotropicGaussianPDF_pos hσ (x - y)).ne'
    have hint1 : ∫ y, f y = 0 := by rw [integral_congr_ae hf_ae, integral_zero]
    linarith [hf.integral_eq_one]
  · exact hpos

/-- For $\sigma > 0$ and any probability density $f$ on $\mathbb{R}^d$, `gaussianMollify σ f` is
itself a probability density on $\mathbb{R}^d$. -/
theorem isProbDensity_gaussianMollify {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsProbDensity f) :
    IsProbDensity (gaussianMollify σ f) := by
  refine isProbDensity_def _ |>.2 ⟨(continuous_gaussianMollify hσ hf).measurable,
    fun x ↦ (pos_gaussianMollify hσ hf x).le, ?_⟩
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ f p.2 * isotropicGaussianPDF σ (p.1 - p.2)
  have hF_meas : Measurable F :=
    (hf.measurable.comp measurable_snd).mul
      ((continuous_isotropicGaussianPDF hσ).measurable.comp (measurable_fst.sub measurable_snd))
  have hF_int : Integrable F (volume.prod volume) := by
    refine (integrable_prod_iff' hF_meas.aestronglyMeasurable).2 ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
    · exact ((isProbDensity_of_mem_gmmClass
        (translate_isotropicGaussianPDF_mem_gmmClass hσ y)).integrable.const_mul (f y))
    · refine hf.integrable.congr (ae_of_all _ fun y ↦ ?_)
      dsimp only
      have hnorm : (fun x ↦ ‖F (x, y)‖) = fun x ↦ f y * isotropicGaussianPDF σ (x - y) :=
        funext fun x ↦ Real.norm_of_nonneg
          (mul_nonneg (hf.nonneg y) (isotropicGaussianPDF_nonneg σ (x - y)))
      rw [hnorm, integral_const_mul,
        (isProbDensity_of_mem_gmmClass
          (translate_isotropicGaussianPDF_mem_gmmClass hσ y)).integral_eq_one,
        mul_one]
  calc
    ∫ x, gaussianMollify σ f x
      = ∫ x, ∫ y, F (x, y) := rfl
    _ = ∫ y, ∫ x, F (x, y) := integral_integral_swap hF_int
    _ = ∫ y, f y * ∫ x, isotropicGaussianPDF σ (x - y) :=
        integral_congr_ae (ae_of_all _ fun y ↦ integral_const_mul (f y) _)
    _ = ∫ y, f y := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [(isProbDensity_of_mem_gmmClass
          (translate_isotropicGaussianPDF_mem_gmmClass hσ y)).integral_eq_one, mul_one]
    _ = 1 := hf.integral_eq_one

private lemma tendsto_rpow_sq_mul_exp_neg_div_sq (s : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun σ : ℝ ↦ (σ ^ 2) ^ (-s) * Real.exp (-c / σ ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hsq : Tendsto (fun σ : ℝ ↦ σ ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.2
      ⟨by simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
       eventually_nhdsWithin_of_forall fun σ hσ ↦ sq_pos_of_pos hσ⟩
  have hinv : Tendsto (fun σ : ℝ ↦ (σ ^ 2)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsq
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s c hc).comp hinv
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun σ (_ : 0 < σ) ↦ ?_)
  dsimp only [Function.comp_apply]
  have hsq_nn : 0 ≤ σ ^ 2 := sq_nonneg σ
  rw [Real.inv_rpow hsq_nn, ← Real.rpow_neg hsq_nn]
  congr 2

private lemma isotropicGaussianPDF_le_tail_sqrt_two {d : ℕ} {σ δ : ℝ}
    (hσ : 0 < σ) (hδ : 0 < δ) {z : EuclideanSpace ℝ (Fin d)} (hz : δ ≤ ‖z‖) :
    isotropicGaussianPDF σ z ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-δ ^ 2 / (4 * σ ^ 2)) *
        isotropicGaussianPDF (Real.sqrt 2 * σ) z := by
  have hσ2 : 0 < Real.sqrt 2 * σ := by positivity
  have hsq2 : (Real.sqrt 2 * σ) ^ 2 = 2 * σ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]
  rw [isotropicGaussianPDF_eq hσ z, isotropicGaussianPDF_eq hσ2 z, hsq2]
  have hpref :
      (2 : ℝ) ^ ((d : ℝ) / 2) * (2 * Real.pi * (2 * σ ^ 2)) ^ (-(d : ℝ) / 2) =
        (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) := by
    have hsplit : 2 * Real.pi * (2 * σ ^ 2) = 2 * (2 * Real.pi * σ ^ 2) := by ring
    have hzero : (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 := by ring
    rw [hsplit, Real.mul_rpow zero_le_two (by positivity), ← mul_assoc,
      ← Real.rpow_add two_pos, hzero, Real.rpow_zero, one_mul]
  have hexp :
      Real.exp (-‖z‖ ^ 2 / (2 * σ ^ 2)) ≤
        Real.exp (-δ ^ 2 / (4 * σ ^ 2)) * Real.exp (-‖z‖ ^ 2 / (2 * (2 * σ ^ 2))) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hδz : δ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hδ.le hz 2
    have h4 : 0 < 4 * σ ^ 2 := by positivity
    calc
      -‖z‖ ^ 2 / (2 * σ ^ 2)
        = -‖z‖ ^ 2 / (4 * σ ^ 2) + -‖z‖ ^ 2 / (2 * (2 * σ ^ 2)) := by ring
      _ ≤ -δ ^ 2 / (4 * σ ^ 2) + -‖z‖ ^ 2 / (2 * (2 * σ ^ 2)) := by gcongr
  calc
    (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * σ ^ 2))
      ≤ (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
          (Real.exp (-δ ^ 2 / (4 * σ ^ 2)) * Real.exp (-‖z‖ ^ 2 / (2 * (2 * σ ^ 2)))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-δ ^ 2 / (4 * σ ^ 2)) *
          ((2 * Real.pi * (2 * σ ^ 2)) ^ (-(d : ℝ) / 2) *
            Real.exp (-‖z‖ ^ 2 / (2 * (2 * σ ^ 2)))) := by
        rw [← hpref]
        ring

private lemma abs_gaussianMollify_sub_le {d : ℕ} {σ δ ε₁ : ℝ}
    (hσ : 0 < σ) (hδ : 0 < δ) (hε₁ : 0 ≤ ε₁)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsProbDensity f)
    {x : EuclideanSpace ℝ (Fin d)}
    (hloc : ∀ y ∈ Metric.ball x δ, |f y - f x| ≤ ε₁) :
    |gaussianMollify σ f x - f x| ≤
      ε₁ + (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-δ ^ 2 / (2 * σ ^ 2)) +
        f x * ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-δ ^ 2 / (4 * σ ^ 2))) := by
  have hK : IsProbDensity (fun y ↦ isotropicGaussianPDF σ (x - y)) :=
    isProbDensity_isotropicGaussianPDF_sub_left hσ x
  have hint_fK : Integrable (fun y ↦ f y * isotropicGaussianPDF σ (x - y)) volume :=
    integrable_mul_isotropicGaussianPDF hσ hf x
  have hint_cK : Integrable (fun y ↦ f x * isotropicGaussianPDF σ (x - y)) volume :=
    hK.integrable.const_mul (f x)
  have hcK_eq : ∫ y, f x * isotropicGaussianPDF σ (x - y) = f x := by
    rw [integral_const_mul, hK.integral_eq_one, mul_one]
  have hsub_eq :
      gaussianMollify σ f x - f x =
        ∫ y, (f y - f x) * isotropicGaussianPDF σ (x - y) := by
    symm
    calc
      ∫ y, (f y - f x) * isotropicGaussianPDF σ (x - y)
        = ∫ y, (f y * isotropicGaussianPDF σ (x - y) - f x * isotropicGaussianPDF σ (x - y)) :=
          integral_congr_ae (ae_of_all _ fun y ↦ sub_mul (f y) (f x) _)
      _ = gaussianMollify σ f x - ∫ y, f x * isotropicGaussianPDF σ (x - y) :=
          integral_sub hint_fK hint_cK
      _ = gaussianMollify σ f x - f x := by rw [hcK_eq]
  have hint_diff : Integrable (fun y ↦ |f y - f x| * isotropicGaussianPDF σ (x - y)) volume := by
    refine (hint_fK.sub' hint_cK).norm.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg y)]
  have habs_le :
      |gaussianMollify σ f x - f x| ≤ ∫ y, |f y - f x| * isotropicGaussianPDF σ (x - y) := by
    rw [hsub_eq, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg y)]
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x δ
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hsplit :
      ∫ y, |f y - f x| * isotropicGaussianPDF σ (x - y) =
        (∫ y in B, |f y - f x| * isotropicGaussianPDF σ (x - y)) +
          ∫ y in Bᶜ, |f y - f x| * isotropicGaussianPDF σ (x - y) :=
    (integral_add_compl hB hint_diff).symm
  have hnear : ∫ y in B, |f y - f x| * isotropicGaussianPDF σ (x - y) ≤ ε₁ := by
    calc
      ∫ y in B, |f y - f x| * isotropicGaussianPDF σ (x - y)
        ≤ ∫ y in B, ε₁ * isotropicGaussianPDF σ (x - y) := by
          refine setIntegral_mono_on hint_diff.integrableOn
            (hK.integrable.const_mul ε₁).integrableOn hB fun y hy ↦
            mul_le_mul_of_nonneg_right (hloc y hy) (hK.nonneg y)
      _ ≤ ∫ y, ε₁ * isotropicGaussianPDF σ (x - y) :=
          setIntegral_le_integral (hK.integrable.const_mul ε₁)
            (ae_of_all _ fun y ↦ mul_nonneg hε₁ (hK.nonneg y))
      _ = ε₁ := by rw [integral_const_mul, hK.integral_eq_one, mul_one]
  set T₁ : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-δ ^ 2 / (2 * σ ^ 2))
  set T₂ : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-δ ^ 2 / (4 * σ ^ 2))
  have hK2 : IsProbDensity (fun y ↦ isotropicGaussianPDF (Real.sqrt 2 * σ) (x - y)) :=
    isProbDensity_isotropicGaussianPDF_sub_left (by positivity) x
  have hfar :
      ∫ y in Bᶜ, |f y - f x| * isotropicGaussianPDF σ (x - y) ≤ T₁ + f x * T₂ := by
    have hdom_int : Integrable
        (fun y ↦ T₁ * f y + f x * T₂ * isotropicGaussianPDF (Real.sqrt 2 * σ) (x - y)) volume :=
      (hf.integrable.const_mul T₁).add (hK2.integrable.const_mul (f x * T₂))
    calc
      ∫ y in Bᶜ, |f y - f x| * isotropicGaussianPDF σ (x - y)
        ≤ ∫ y in Bᶜ,
            (T₁ * f y + f x * T₂ * isotropicGaussianPDF (Real.sqrt 2 * σ) (x - y)) := by
          refine setIntegral_mono_on hint_diff.integrableOn hdom_int.integrableOn hB.compl
            fun y hy ↦ ?_
          have hdist : δ ≤ ‖x - y‖ := by
            rw [norm_sub_rev, ← dist_eq_norm]
            exact not_lt.1 (by simpa [B, Metric.mem_ball] using hy)
          have habs_fx : |f y - f x| ≤ f y + f x := by
            refine (abs_sub _ _).trans ?_
            rw [abs_of_nonneg (hf.nonneg y), abs_of_nonneg (hf.nonneg x)]
          have hk1 : isotropicGaussianPDF σ (x - y) ≤ T₁ := by
            rw [isotropicGaussianPDF_eq hσ (x - y)]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
            have hδz : δ ^ 2 ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ hδ.le hdist 2
            have h2σ : 0 < 2 * σ ^ 2 := by positivity
            exact div_le_div_of_nonneg_right (neg_le_neg hδz) h2σ.le
          have hk2 : isotropicGaussianPDF σ (x - y) ≤
              T₂ * isotropicGaussianPDF (Real.sqrt 2 * σ) (x - y) :=
            isotropicGaussianPDF_le_tail_sqrt_two hσ hδ hdist
          calc
            |f y - f x| * isotropicGaussianPDF σ (x - y)
              ≤ (f y + f x) * isotropicGaussianPDF σ (x - y) :=
                mul_le_mul_of_nonneg_right habs_fx (hK.nonneg y)
            _ = f y * isotropicGaussianPDF σ (x - y) + f x * isotropicGaussianPDF σ (x - y) :=
                add_mul _ _ _
            _ ≤ T₁ * f y + f x * T₂ * isotropicGaussianPDF (Real.sqrt 2 * σ) (x - y) := by
                have h1 : f y * isotropicGaussianPDF σ (x - y) ≤ T₁ * f y := by
                  rw [mul_comm T₁ (f y)]
                  exact mul_le_mul_of_nonneg_left hk1 (hf.nonneg y)
                have h2 : f x * isotropicGaussianPDF σ (x - y) ≤
                    f x * T₂ * isotropicGaussianPDF (Real.sqrt 2 * σ) (x - y) := by
                  rw [mul_assoc]
                  exact mul_le_mul_of_nonneg_left hk2 (hf.nonneg x)
                linarith
      _ ≤ ∫ y, (T₁ * f y + f x * T₂ * isotropicGaussianPDF (Real.sqrt 2 * σ) (x - y)) :=
          setIntegral_le_integral hdom_int (ae_of_all _ fun y ↦
            add_nonneg (mul_nonneg (by positivity) (hf.nonneg y))
              (mul_nonneg (mul_nonneg (hf.nonneg x) (by positivity)) (hK2.nonneg y)))
      _ = T₁ + f x * T₂ := by
          rw [integral_add (hf.integrable.const_mul T₁) (hK2.integrable.const_mul (f x * T₂)),
            integral_const_mul, hf.integral_eq_one, mul_one,
            integral_const_mul, hK2.integral_eq_one, mul_one]
  linarith [habs_le, hsplit, hnear, hfar]

private lemma tendsto_gaussian_tail_combo (d : ℕ) {δ M : ℝ} (hδ : 0 < δ) :
    Tendsto
      (fun σ : ℝ ↦
        (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-δ ^ 2 / (2 * σ ^ 2)) +
          M * ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-δ ^ 2 / (4 * σ ^ 2))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h1 :
      Tendsto
        (fun σ : ℝ ↦
          (2 * Real.pi) ^ (-(d : ℝ) / 2) *
            ((σ ^ 2) ^ (-((d : ℝ) / 2)) * Real.exp (-(δ ^ 2 / 2) / σ ^ 2)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_rpow_sq_mul_exp_neg_div_sq ((d : ℝ) / 2) (by positivity : 0 < δ ^ 2 / 2))
  have h1' :
      Tendsto
        (fun σ : ℝ ↦ (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-δ ^ 2 / (2 * σ ^ 2)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine h1.congr' (eventually_nhdsWithin_of_forall fun σ (_ : 0 < σ) ↦ ?_)
    dsimp only
    rw [Real.mul_rpow (by positivity) (sq_nonneg σ), mul_assoc]
    congr 2
    · congr 1
      ring
    · congr 1
      ring
  have h2 :
      Tendsto
        (fun σ : ℝ ↦ M * ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-δ ^ 2 / (4 * σ ^ 2))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hexp :
        Tendsto (fun σ : ℝ ↦ (σ ^ 2) ^ (-(0 : ℝ)) * Real.exp (-(δ ^ 2 / 4) / σ ^ 2))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_rpow_sq_mul_exp_neg_div_sq 0 (by positivity : 0 < δ ^ 2 / 4)
    have hexp' :
        Tendsto (fun σ : ℝ ↦ Real.exp (-δ ^ 2 / (4 * σ ^ 2)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      refine hexp.congr' (eventually_nhdsWithin_of_forall fun σ _ ↦ ?_)
      simp only [neg_zero, Real.rpow_zero, one_mul]
      congr 1
      ring
    simpa using tendsto_const_nhds.mul (tendsto_const_nhds.mul hexp')
  simpa using h1'.add h2

/-- Pointwise convergence of the Gaussian convolution mollifier at any continuity point: if $f$ is
a probability density on $\mathbb{R}^d$ that is continuous at $x$, then
$(f * \varphi_\sigma)(x) \to f(x)$ as $\sigma \to 0^+$. -/
theorem tendsto_gaussianMollify_of_continuousAt {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsProbDensity f)
    {x : EuclideanSpace ℝ (Fin d)} (hcont : ContinuousAt f x) :
    Filter.Tendsto (fun σ ↦ gaussianMollify σ f x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 hcont (ε / 2) (half_pos hε)
  have htail := tendsto_gaussian_tail_combo d (M := f x) hδ_pos
  have hev := (Metric.tendsto_nhds.1 htail (ε / 2) (half_pos hε)).and self_mem_nhdsWithin
  filter_upwards [hev] with σ ⟨hσ_tail, hσ_pos⟩
  rw [Real.dist_eq, sub_zero] at hσ_tail
  rw [Real.dist_eq]
  have hloc : ∀ y ∈ Metric.ball x δ, |f y - f x| ≤ ε / 2 :=
    fun y hy ↦ (Real.dist_eq (f y) (f x) ▸ hδ hy).le
  have hbound := abs_gaussianMollify_sub_le hσ_pos hδ_pos (half_pos hε).le hf hloc
  have htail_lt :
      (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-δ ^ 2 / (2 * σ ^ 2)) +
          f x * ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-δ ^ 2 / (4 * σ ^ 2))) < ε / 2 :=
    (le_abs_self _).trans_lt hσ_tail
  linarith

/-! ### Uniform approximation on closed balls by finite Gaussian mixtures -/

private def halfOpenBox {d : ℕ} (K : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i : Fin d, y i ∈ Set.Ico (-K) K}

private lemma measurableSet_halfOpenBox {d : ℕ} (K : ℝ) :
    MeasurableSet (halfOpenBox K : Set (EuclideanSpace ℝ (Fin d))) := by
  have heq : (halfOpenBox K : Set (EuclideanSpace ℝ (Fin d))) =
      ⋂ i : Fin d, (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) ⁻¹' Set.Ico (-K) K := by
    ext y
    simp [halfOpenBox]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ i).measurable

private def gridCell {d : ℕ} (K : ℝ) (N : ℕ) (α : Fin d → Fin N) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i : Fin d, y i ∈ Set.Ico
    (-K + (α i : ℝ) * (2 * K / N))
    (-K + ((α i : ℝ) + 1) * (2 * K / N))}

private lemma measurableSet_gridCell {d : ℕ} (K : ℝ) (N : ℕ) (α : Fin d → Fin N) :
    MeasurableSet (gridCell K N α) := by
  have heq : gridCell K N α =
      ⋂ i : Fin d, (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) ⁻¹'
        Set.Ico (-K + (α i : ℝ) * (2 * K / N)) (-K + ((α i : ℝ) + 1) * (2 * K / N)) := by
    ext y
    simp [gridCell]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ i).measurable

private lemma pairwise_disjoint_gridCell {d : ℕ} {K : ℝ} (hK : 0 < K) {N : ℕ} (hN : 0 < N) :
    Pairwise (fun α β : Fin d → Fin N ↦ Disjoint (gridCell K N α) (gridCell K N β)) := by
  intro α β hne
  rw [Set.disjoint_left]
  intro y hyα hyβ
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have hstep : 0 < 2 * K / (N : ℝ) := by positivity
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
  · have hle : ((α i : ℕ) : ℝ) + 1 ≤ ((β i : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have h1 := (hyα i).2
    have h2 := (hyβ i).1
    have h3 : -K + (((α i : ℕ) : ℝ) + 1) * (2 * K / N) ≤ -K + ((β i : ℕ) : ℝ) * (2 * K / N) := by
      linarith [mul_le_mul_of_nonneg_right hle hstep.le]
    linarith
  · have hle : ((β i : ℕ) : ℝ) + 1 ≤ ((α i : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have h1 := (hyβ i).2
    have h2 := (hyα i).1
    have h3 : -K + (((β i : ℕ) : ℝ) + 1) * (2 * K / N) ≤ -K + ((α i : ℕ) : ℝ) * (2 * K / N) := by
      linarith [mul_le_mul_of_nonneg_right hle hstep.le]
    linarith

private lemma iUnion_gridCell_eq_halfOpenBox {d : ℕ} {K : ℝ} (hK : 0 < K) {N : ℕ} (hN : 0 < N) :
    (⋃ α : Fin d → Fin N, gridCell K N α) = halfOpenBox K := by
  have hstep : 0 < 2 * K / (N : ℝ) := by positivity
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  ext y
  simp only [mem_iUnion]
  constructor
  · rintro ⟨α, hyα⟩ i
    rcases hyα i with ⟨h1, h2⟩
    have hα_nn : 0 ≤ ((α i : ℕ) : ℝ) * (2 * K / N) := by positivity
    have hα_le : ((α i : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (α i).isLt
    have htop : -K + (((α i : ℕ) : ℝ) + 1) * (2 * K / N) ≤ K := by
      calc
        -K + (((α i : ℕ) : ℝ) + 1) * (2 * K / N)
          ≤ -K + (N : ℝ) * (2 * K / N) := by gcongr
        _ = K := by field_simp; ring
    exact ⟨by linarith, h2.trans_le htop⟩
  · intro hy
    let α : Fin d → Fin N := fun i ↦
      ⟨⌊(y i + K) / (2 * K / N)⌋₊, by
        have hy1 : 0 ≤ (y i + K) / (2 * K / N) :=
          div_nonneg (by linarith [(hy i).1]) hstep.le
        refine (Nat.floor_lt hy1).2 ?_
        rw [div_lt_iff₀ hstep]
        have hmul : (N : ℝ) * (2 * K / N) = 2 * K := by field_simp
        linarith [(hy i).2]⟩
    refine ⟨α, fun i ↦ ?_⟩
    set t : ℝ := (y i + K) / (2 * K / N)
    have ht_nn : 0 ≤ t := div_nonneg (by linarith [(hy i).1]) hstep.le
    have hfl_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht_nn
    have hlt_fl : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
    have hprod : t * (2 * K / N) = y i + K := div_mul_cancel₀ _ hstep.ne'
    exact ⟨by linarith [mul_le_mul_of_nonneg_right hfl_le hstep.le],
      by linarith [mul_lt_mul_of_pos_right hlt_fl hstep]⟩

private lemma norm_le_sqrt_dim_mul_of_forall_abs_le {d : ℕ} {z : EuclideanSpace ℝ (Fin d)}
    {c : ℝ} (hc : 0 ≤ c) (hz : ∀ i : Fin d, |z i| ≤ c) :
    ‖z‖ ≤ Real.sqrt d * c := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin d, ‖z i‖ ^ 2 ≤ (d : ℝ) * c ^ 2 := by
    calc
      ∑ i : Fin d, ‖z i‖ ^ 2
        ≤ ∑ _i : Fin d, c ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (Real.norm_eq_abs _ ▸ hz i) 2
      _ = (d : ℝ) * c ^ 2 := by simp
  calc
    Real.sqrt (∑ i : Fin d, ‖z i‖ ^ 2)
      ≤ Real.sqrt ((d : ℝ) * c ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * c := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hc]

/-- For every $\sigma > 0$, probability density $f$ on $\mathbb{R}^d$, radius $R > 0$, and tolerance
$\eta > 0$, the Gaussian mollification `gaussianMollify σ f` can be uniformly approximated on the
closed ball $B_R$ within $\eta$ by a finite Gaussian mixture $h \in \mathcal{M}$. -/
theorem exists_mem_gmmClass_sub_gaussianMollify_lt_on_closedBall {d : ℕ}
    {σ : ℝ} (hσ : 0 < σ) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsProbDensity f)
    {R η : ℝ} (hR : 0 < R) (hη : 0 < η) :
    ∃ h ∈ gmmClass d, ∀ x ∈ Metric.closedBall 0 R, |h x - gaussianMollify σ f x| < η := by
  set Mσ : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2)
  have hMσ_pos : 0 < Mσ := by positivity
  -- Step 1: Truncate ℝ^d to a half-open box [-K, K)^d with negligible tail integral w₀.
  have hanti : Antitone (fun k : ℕ ↦ (halfOpenBox (k : ℝ) : Set (EuclideanSpace ℝ (Fin d)))ᶜ) := by
    intro j k hjk y hy hyj
    apply hy
    intro i
    have hle : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hjk
    exact ⟨by linarith [(hyj i).1], by linarith [(hyj i).2]⟩
  have hinter_empty :
      (⋂ k : ℕ, (halfOpenBox (k : ℝ) : Set (EuclideanSpace ℝ (Fin d)))ᶜ) = ∅ := by
    ext y
    simp only [mem_iInter, mem_compl_iff, mem_empty_iff_false, iff_false, not_forall, not_not]
    obtain ⟨k, hk⟩ := exists_nat_gt ‖y‖
    refine ⟨k, fun i ↦ ?_⟩
    have hi : |y i| ≤ ‖y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
    exact ⟨by linarith [(neg_abs_le (y i)), hi], (le_abs_self (y i)).trans_lt (hi.trans_lt hk)⟩
  have htail_lim :
      Tendsto (fun k : ℕ ↦ ∫ y in (halfOpenBox (k : ℝ))ᶜ, f y) atTop (nhds 0) := by
    have h := hanti.tendsto_setIntegral (fun k ↦ (measurableSet_halfOpenBox (k : ℝ)).compl)
      hf.integrable.integrableOn
    rwa [hinter_empty, setIntegral_empty] at h
  obtain ⟨k₀, hk₀⟩ :=
    (Metric.tendsto_atTop.1 htail_lim (η / (4 * Mσ)) (by positivity))
  let k₁ : ℕ := max k₀ 1
  set K : ℝ := (k₁ : ℝ)
  have hK_pos : 0 < K := Nat.cast_pos.2 (lt_of_lt_of_le zero_lt_one (le_max_right k₀ 1))
  set w₀ : ℝ := ∫ y in (halfOpenBox K)ᶜ, f y
  have hw₀_nn : 0 ≤ w₀ :=
    setIntegral_nonneg (measurableSet_halfOpenBox K).compl fun y _ ↦ hf.nonneg y
  have hw₀_lt : w₀ * (2 * Mσ) < η / 2 := by
    have hk₁ := hk₀ k₁ (le_max_left k₀ 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hw₀_nn] at hk₁
    have hmul := mul_lt_mul_of_pos_right hk₁ (by positivity : 0 < 2 * Mσ)
    refine hmul.trans_eq ?_
    field_simp
    ring
  -- Step 2: Uniform continuity of isotropicGaussianPDF σ on a compact ball gives grid size N.
  set B_big : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.closedBall 0 (R + Real.sqrt d * K)
  have hR_big : 0 < R + Real.sqrt d * K := by positivity
  have hcomp_big : IsCompact B_big :=
    isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + Real.sqrt d * K)
  have huc : UniformContinuousOn (isotropicGaussianPDF σ) B_big :=
    hcomp_big.uniformContinuousOn_of_continuous (continuous_isotropicGaussianPDF hσ).continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc (η / 2) (half_pos hη)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((Real.sqrt d * (2 * K) + 1) / δ)
  let N : ℕ := max N₀ 1
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_right N₀ 1)
  have hmesh_lt : Real.sqrt d * (2 * K / N) < δ := by
    have hN_gt : (Real.sqrt d * (2 * K) + 1) / δ < (N : ℝ) :=
      hN₀.trans_le (Nat.cast_le.2 (le_max_left N₀ 1))
    have h1 : Real.sqrt d * (2 * K) + 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).1 hN_gt
    rw [← mul_div_assoc, div_lt_iff₀ (Nat.cast_pos.2 hN_pos)]
    linarith
  -- Step 3: Define grid representative points, quadrature weights, and the finite GMM h.
  let μ : (Fin d → Fin N) → EuclideanSpace ℝ (Fin d) :=
    fun α ↦ WithLp.toLp 2 (fun i : Fin d ↦ -K + (α i : ℝ) * (2 * K / N))
  let w : (Fin d → Fin N) → ℝ := fun α ↦ ∫ y in gridCell K N α, f y
  have hw_nn : ∀ α, 0 ≤ w α :=
    fun α ↦ setIntegral_nonneg (measurableSet_gridCell K N α) fun y _ ↦ hf.nonneg y
  have hpart_sum : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, Integrable g volume →
      ∫ y, g y = (∫ y in (halfOpenBox K)ᶜ, g y) +
        ∑ α : Fin d → Fin N, ∫ y in gridCell K N α, g y := by
    intro g hg
    rw [← integral_add_compl (measurableSet_halfOpenBox K) hg, add_comm,
      ← iUnion_gridCell_eq_halfOpenBox hK_pos hN_pos,
      integral_iUnion_fintype (fun α ↦ measurableSet_gridCell K N α)
        (pairwise_disjoint_gridCell hK_pos hN_pos)
        (fun α ↦ hg.integrableOn)]
  have hw_sum : w₀ + ∑ α : Fin d → Fin N, w α = 1 := by
    rw [← hpart_sum hf.integrable, hf.integral_eq_one]
  let a : Option (Fin d → Fin N) → ℝ := Option.elim' w₀ w
  let G : Option (Fin d → Fin N) → EuclideanSpace ℝ (Fin d) → ℝ :=
    Option.elim' (isotropicGaussianPDF σ) (fun α x ↦ isotropicGaussianPDF σ (x - μ α))
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ idx : Option (Fin d → Fin N), a idx * G idx x
  have hh_mem : h ∈ gmmClass d := by
    refine finset_sum_mem_gmmClass Finset.univ (fun idx _ ↦ ?_) ?_ (fun idx _ ↦ ?_)
    · cases idx with
      | none => exact hw₀_nn
      | some α => exact hw_nn α
    · simpa [a, Fintype.sum_option] using hw_sum
    · cases idx with
      | none => exact isotropicGaussianPDF_mem_gmmClass hσ
      | some α => exact translate_isotropicGaussianPDF_mem_gmmClass hσ (μ α)
  -- Step 4: Bound |h x - gaussianMollify σ f x| < η uniformly for x ∈ closedBall 0 R.
  refine ⟨h, hh_mem, fun x hx ↦ ?_⟩
  have hx_norm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hsub_set : ∀ {S : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet S → ∀ c : ℝ,
      (∫ y in S, f y) * c - (∫ y in S, f y * isotropicGaussianPDF σ (x - y)) =
        ∫ y in S, f y * (c - isotropicGaussianPDF σ (x - y)) := by
    intro S hS c
    symm
    calc
      ∫ y in S, f y * (c - isotropicGaussianPDF σ (x - y))
        = ∫ y in S, (f y * c - f y * isotropicGaussianPDF σ (x - y)) :=
          setIntegral_congr_fun hS fun y _ ↦ mul_sub (f y) c _
      _ = (∫ y in S, f y * c) - ∫ y in S, f y * isotropicGaussianPDF σ (x - y) :=
          integral_sub (hf.integrable.mul_const c).integrableOn
            (integrable_mul_isotropicGaussianPDF hσ hf x).integrableOn
      _ = (∫ y in S, f y) * c - ∫ y in S, f y * isotropicGaussianPDF σ (x - y) := by
          rw [integral_mul_const]
  have herr_set : ∀ {S : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet S → ∀ (c B : ℝ),
      (∀ y ∈ S, |c - isotropicGaussianPDF σ (x - y)| ≤ B) →
      |∫ y in S, f y * (c - isotropicGaussianPDF σ (x - y))| ≤ (∫ y in S, f y) * B := by
    intro S hS c B hB
    have hint_norm : Integrable (fun y ↦ ‖f y * (c - isotropicGaussianPDF σ (x - y))‖) volume := by
      refine ((hf.integrable.mul_const c).sub'
        (integrable_mul_isotropicGaussianPDF hσ hf x)).norm.congr (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [← mul_sub]
    rw [← Real.norm_eq_abs,
      show (∫ y in S, f y) * B = ∫ y in S, f y * B from (integral_mul_const _ _).symm]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on hint_norm.integrableOn (hf.integrable.mul_const B).integrableOn hS
      fun y hy ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.nonneg y)]
    exact mul_le_mul_of_nonneg_left (hB y hy) (hf.nonneg y)
  have hh_apply :
      h x = w₀ * isotropicGaussianPDF σ x +
        ∑ α : Fin d → Fin N, w α * isotropicGaussianPDF σ (x - μ α) := by
    simp [h, a, G, Fintype.sum_option]
  have hmoll_split :
      gaussianMollify σ f x =
        (∫ y in (halfOpenBox K)ᶜ, f y * isotropicGaussianPDF σ (x - y)) +
          ∑ α : Fin d → Fin N, ∫ y in gridCell K N α, f y * isotropicGaussianPDF σ (x - y) :=
    hpart_sum (integrable_mul_isotropicGaussianPDF hσ hf x)
  have herr_eq :
      h x - gaussianMollify σ f x =
        (∫ y in (halfOpenBox K)ᶜ,
          f y * (isotropicGaussianPDF σ x - isotropicGaussianPDF σ (x - y))) +
        ∑ α : Fin d → Fin N, ∫ y in gridCell K N α,
          f y * (isotropicGaussianPDF σ (x - μ α) - isotropicGaussianPDF σ (x - y)) := by
    have h0 := hsub_set (measurableSet_halfOpenBox K).compl (isotropicGaussianPDF σ x)
    have hsum :
        (∑ α : Fin d → Fin N, w α * isotropicGaussianPDF σ (x - μ α)) -
            (∑ α : Fin d → Fin N, ∫ y in gridCell K N α, f y * isotropicGaussianPDF σ (x - y)) =
          ∑ α : Fin d → Fin N, ∫ y in gridCell K N α,
            f y * (isotropicGaussianPDF σ (x - μ α) - isotropicGaussianPDF σ (x - y)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun α _ ↦
        hsub_set (measurableSet_gridCell K N α) (isotropicGaussianPDF σ (x - μ α))
    linarith [hh_apply, hmoll_split]
  have htail_err :
      |∫ y in (halfOpenBox K)ᶜ,
        f y * (isotropicGaussianPDF σ x - isotropicGaussianPDF σ (x - y))| < η / 2 := by
    refine (herr_set (measurableSet_halfOpenBox K).compl _ (2 * Mσ) fun y _ ↦ ?_).trans_lt hw₀_lt
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (isotropicGaussianPDF_nonneg σ x),
      abs_of_nonneg (isotropicGaussianPDF_nonneg σ (x - y))]
    linarith [isotropicGaussianPDF_le_peak hσ x, isotropicGaussianPDF_le_peak hσ (x - y)]
  have hbox_err :
      |∑ α : Fin d → Fin N, ∫ y in gridCell K N α,
        f y * (isotropicGaussianPDF σ (x - μ α) - isotropicGaussianPDF σ (x - y))| ≤ η / 2 := by
    have hμ_mem : ∀ α : Fin d → Fin N, μ α ∈ gridCell K N α := fun α i ↦ by
      have hstep : 0 < 2 * K / (N : ℝ) := by positivity
      change -K + (α i : ℝ) * (2 * K / N) ∈ Set.Ico
        (-K + (α i : ℝ) * (2 * K / N)) (-K + ((α i : ℝ) + 1) * (2 * K / N))
      exact ⟨le_rfl, by linarith⟩
    have hin_Bbig : ∀ z ∈ halfOpenBox K, x - z ∈ B_big := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hz_norm : ‖z‖ ≤ Real.sqrt d * K :=
        norm_le_sqrt_dim_mul_of_forall_abs_le hK_pos.le fun i ↦ abs_le.2 ⟨(hz i).1, (hz i).2.le⟩
      exact (norm_sub_le x z).trans (add_le_add hx_norm hz_norm)
    have hcell_sub : ∀ α : Fin d → Fin N, gridCell K N α ⊆ halfOpenBox K := fun α y hy ↦ by
      rw [← iUnion_gridCell_eq_halfOpenBox hK_pos hN_pos]
      exact Set.mem_iUnion.2 ⟨α, hy⟩
    have hcell_err : ∀ α : Fin d → Fin N,
        |∫ y in gridCell K N α,
          f y * (isotropicGaussianPDF σ (x - μ α) - isotropicGaussianPDF σ (x - y))| ≤
            w α * (η / 2) := fun α ↦ by
      refine herr_set (measurableSet_gridCell K N α) _ (η / 2) fun y hy ↦ ?_
      have hxμ : x - μ α ∈ B_big := hin_Bbig (μ α) (hcell_sub α (hμ_mem α))
      have hxy : x - y ∈ B_big := hin_Bbig y (hcell_sub α hy)
      have hdist_lt : dist (x - μ α) (x - y) < δ := by
        have hdiff_le : ‖y - μ α‖ ≤ Real.sqrt d * (2 * K / N) := by
          refine norm_le_sqrt_dim_mul_of_forall_abs_le (by positivity) fun i ↦ ?_
          rcases hy i with ⟨hy1, hy2⟩
          have hμi : (μ α) i = -K + (α i : ℝ) * (2 * K / N) := rfl
          rw [PiLp.sub_apply, hμi, abs_le]
          exact ⟨by linarith, by linarith⟩
        rw [dist_eq_norm, show (x - μ α) - (x - y) = y - μ α by abel]
        exact hdiff_le.trans_lt hmesh_lt
      exact (Real.dist_eq _ _ ▸ hδ (x - μ α) hxμ (x - y) hxy hdist_lt).le
    calc
      |∑ α : Fin d → Fin N, ∫ y in gridCell K N α,
          f y * (isotropicGaussianPDF σ (x - μ α) - isotropicGaussianPDF σ (x - y))|
        ≤ ∑ α : Fin d → Fin N, |∫ y in gridCell K N α,
            f y * (isotropicGaussianPDF σ (x - μ α) - isotropicGaussianPDF σ (x - y))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ α : Fin d → Fin N, w α * (η / 2) := Finset.sum_le_sum fun α _ ↦ hcell_err α
      _ = (∑ α : Fin d → Fin N, w α) * (η / 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (η / 2) := mul_le_mul_of_nonneg_right (by linarith) (half_pos hη).le
      _ = η / 2 := one_mul _
  have habs :
      |h x - gaussianMollify σ f x| ≤
        |∫ y in (halfOpenBox K)ᶜ,
          f y * (isotropicGaussianPDF σ x - isotropicGaussianPDF σ (x - y))| +
        |∑ α : Fin d → Fin N, ∫ y in gridCell K N α,
          f y * (isotropicGaussianPDF σ (x - μ α) - isotropicGaussianPDF σ (x - y))| := by
    rw [herr_eq]
    exact abs_add_le _ _
  linarith [hR_big]

/-- Uniform approximation of a continuous probability density on a closed ball by a finite Gaussian
mixture, giving both strict supremum control and pointwise control on $B_R$. -/
theorem exists_mem_gmmClass_abs_sub_lt_on_closedBall {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsProbDensity f) (hcont : Continuous f)
    {R η : ℝ} (hR : 0 < R) (hη : 0 < η) :
    ∃ h ∈ gmmClass d,
      sSup ((fun x ↦ |h x - f x|) '' Metric.closedBall 0 R) < η ∧
      ∀ x ∈ Metric.closedBall 0 R, |h x - f x| < η := by
  -- Step 1: Uniformly approximate f on closedBall 0 R by gaussianMollify σ f within η / 4.
  have hcomp1 : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1)) :=
    isCompact_closedBall 0 (R + 1)
  have huc : UniformContinuousOn f (Metric.closedBall 0 (R + 1)) :=
    hcomp1.uniformContinuousOn_of_continuous hcont.continuousOn
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.1 huc (η / 8) (by positivity)
  set δ : ℝ := min δ₀ 1
  have hδ_pos : 0 < δ := lt_min hδ₀_pos zero_lt_one
  have hcompR : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
    isCompact_closedBall 0 R
  obtain ⟨Mf, hMf⟩ := hcompR.exists_bound_of_continuousOn hcont.continuousOn
  have hMf_nn : 0 ≤ Mf :=
    (norm_nonneg (f 0)).trans (hMf 0 (Metric.mem_closedBall_self hR.le))
  have htail := tendsto_gaussian_tail_combo d (M := Mf) hδ_pos
  obtain ⟨σ, hσ_tail, hσ_pos⟩ :=
    ((Metric.tendsto_nhds.1 htail (η / 8) (by positivity)).and self_mem_nhdsWithin).exists
  rw [Real.dist_eq, sub_zero] at hσ_tail
  have hmoll_close : ∀ x ∈ Metric.closedBall 0 R, |gaussianMollify σ f x - f x| < η / 4 := by
    intro x hx
    have hx_norm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hx_R1 : x ∈ Metric.closedBall 0 (R + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith
    have hloc : ∀ y ∈ Metric.ball x δ, |f y - f x| ≤ η / 8 := by
      intro y hy
      have hy_dist : dist y x < δ := hy
      have hy_R1 : y ∈ Metric.closedBall 0 (R + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hyx : ‖y - x‖ < 1 :=
          (dist_eq_norm y x ▸ hy_dist).trans_le (min_le_right δ₀ 1)
        have htri : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
          simpa using norm_add_le x (y - x)
        linarith
      exact (Real.dist_eq (f y) (f x) ▸
        hδ₀ y hy_R1 x hx_R1 (hy_dist.trans_le (min_le_left δ₀ 1))).le
    have hfx_le : f x ≤ Mf :=
      (le_abs_self (f x)).trans (Real.norm_eq_abs (f x) ▸ hMf x hx)
    have hbound := abs_gaussianMollify_sub_le hσ_pos hδ_pos (by positivity) hf hloc
    have hmono :
        f x * ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-δ ^ 2 / (4 * σ ^ 2))) ≤
          Mf * ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-δ ^ 2 / (4 * σ ^ 2))) :=
      mul_le_mul_of_nonneg_right hfx_le (by positivity)
    have htail_lt :
        (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-δ ^ 2 / (2 * σ ^ 2)) +
          Mf * ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-δ ^ 2 / (4 * σ ^ 2))) < η / 8 :=
      (le_abs_self _).trans_lt hσ_tail
    linarith
  -- Step 2: Approximate gaussianMollify σ f on closedBall 0 R by h ∈ gmmClass d within η / 4.
  obtain ⟨h, hh_mem, hh_moll⟩ :=
    exists_mem_gmmClass_sub_gaussianMollify_lt_on_closedBall hσ_pos hf hR
      (by positivity : 0 < η / 4)
  have hpt : ∀ x ∈ Metric.closedBall 0 R, |h x - f x| ≤ η / 2 := by
    intro x hx
    have htri : |h x - f x| ≤ |h x - gaussianMollify σ f x| + |gaussianMollify σ f x - f x| := by
      simpa using abs_add_le (h x - gaussianMollify σ f x) (gaussianMollify σ f x - f x)
    linarith [hh_moll x hx, hmoll_close x hx]
  refine ⟨h, hh_mem, ?_, fun x hx ↦ (hpt x hx).trans_lt (half_lt_self hη)⟩
  have hne : ((fun x ↦ |h x - f x|) '' Metric.closedBall 0 R).Nonempty :=
    ⟨|h 0 - f 0|, 0, Metric.mem_closedBall_self hR.le, rfl⟩
  refine (csSup_le hne ?_).trans_lt (half_lt_self hη)
  rintro _ ⟨x, hx, rfl⟩
  exact hpt x hx

/-- Uniform approximation on a closed ball: for every continuous probability density $f$ on
$\mathbb{R}^d$, radius $R > 0$, and tolerance $\eta > 0$, there exists a finite Gaussian mixture
$h \in \mathcal{M}$ such that $\sup_{x \in B_R} |h(x) - f(x)| < \eta$. -/
theorem exists_mem_gmmClass_sup_sub_lt {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsProbDensity f) (hcont : Continuous f)
    {R η : ℝ} (hR : 0 < R) (hη : 0 < η) :
    ∃ h ∈ gmmClass d, sSup ((fun x ↦ |h x - f x|) '' Metric.closedBall 0 R) < η := by
  obtain ⟨h, hh_mem, hsup, -⟩ := exists_mem_gmmClass_abs_sub_lt_on_closedBall hf hcont hR hη
  exact ⟨h, hh_mem, hsup⟩

end Papers.arxiv_2604_10899
