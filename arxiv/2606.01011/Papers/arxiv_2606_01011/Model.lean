module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yin Tang, Yanyuan Ma, Bing Li,
   "Semiparametric Efficiency of Residual Correlation Testing under Gaussian Additive Noise
   Models", arXiv:2606.01011, https://arxiv.org/abs/2606.01011. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.HermiteCovariance
public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Probability.Independence.Conditional

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Gaussian Additive Noise Model, Conditional Independence, Moments, and Scores

This module formalizes Section 2.1 and Section 3.1 of Tang, Ma, and Li (`arXiv:2606.01011`):

- `GANMModel`: the Gaussian additive noise model $X = m_x(\mathbf{Z}) + \epsilon_x$,
  $Y = m_y(\mathbf{Z}) + \epsilon_y$ with $(\epsilon_x, \epsilon_y)^\top \perp \mathbf{Z}$ and
  standardized errors $(\tilde\epsilon_x, \tilde\epsilon_y) = (\epsilon_x/\sigma_x,
  \epsilon_y/\sigma_y)$ following `ProbabilityTheory.bivariateStdGaussian ρ` for
  $\sigma_x, \sigma_y > 0$ and $\rho \in (-1, 1)$.
- Conditional independence equivalence (`GANMModel.condIndep_iff_err_indep` and
  `GANMModel.condIndep_iff_corr_eq_zero`): under `GANMModel`,
  $X \perp\!\!\!\perp Y \mid \mathbf{Z} \iff \epsilon_x \perp\!\!\!\perp \epsilon_y \iff
  \mathrm{corr}(\epsilon_x, \epsilon_y) = 0 \iff \rho = 0$.
- Exact moments up to order four of `ProbabilityTheory.bivariateStdGaussian ρ` and conditional
  expectation decoupling lemmas given $\mathbf{Z}$.
- Joint density `ganmDensity`, log-likelihood `ganmLogLikelihood`, and score functions
  `scoreRho`, `scoreSigmaX`, `scoreSigmaY`, `scoreMxDir`, `scoreMyDir`, `scoreFZDir`, derived via
  `HasDerivAt` along parametric submodels.

## Main declarations

- `Papers.arxiv_2606_01011.GANMModel`: Gaussian additive noise model structure.
- `Papers.arxiv_2606_01011.GANMModel.pearsonCorr_err`:
  $\mathrm{corr}(\epsilon_x, \epsilon_y) = \rho$.
- `Papers.arxiv_2606_01011.GANMModel.condIndep_iff_err_indep`,
  `Papers.arxiv_2606_01011.GANMModel.condIndep_iff_corr_eq_zero`:
  $X \perp\!\!\!\perp Y \mid \mathbf{Z} \iff \epsilon_x \perp\!\!\!\perp \epsilon_y \iff \rho = 0$.
- `Papers.arxiv_2606_01011.ganmDensity`, `Papers.arxiv_2606_01011.ganmLogLikelihood`:
  joint density \eqref{eq:likelihood} and log-likelihood.
- `Papers.arxiv_2606_01011.hasDerivAt_ganmLogLikelihood_rho`,
  `Papers.arxiv_2606_01011.hasDerivAt_ganmLogLikelihood_sigmaX`,
  `Papers.arxiv_2606_01011.hasDerivAt_ganmLogLikelihood_sigmaY`,
  `Papers.arxiv_2606_01011.hasDerivAt_ganmLogLikelihood_mx`,
  `Papers.arxiv_2606_01011.hasDerivAt_ganmLogLikelihood_my`,
  `Papers.arxiv_2606_01011.hasDerivAt_ganmLogLikelihood_fZ`: score derivatives.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_01011

section ModelDefinition

/-- The Gaussian additive noise model (GANM) of equations \eqref{eq:anm} and \eqref{eq:likelihood}:
$X = m_x(\mathbf{Z}) + \epsilon_x$, $Y = m_y(\mathbf{Z}) + \epsilon_y$, where
$(\epsilon_x, \epsilon_y) \perp \mathbf{Z}$ and the standardized errors
$(\epsilon_x/\sigma_x, \epsilon_y/\sigma_y)$ follow `bivariateStdGaussian ρ` with
$\sigma_x, \sigma_y > 0$ and $\rho \in (-1, 1)$. -/
structure GANMModel (Ω 𝒵 : Type*) [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    (P : Measure Ω) [IsProbabilityMeasure P] where
  /-- Response variable $X$. -/
  X : Ω → ℝ
  /-- Response variable $Y$. -/
  Y : Ω → ℝ
  /-- Conditioning covariate vector $\mathbf{Z}$. -/
  Z : Ω → 𝒵
  /-- Conditional mean function $m_x(\mathbf{z})$. -/
  mx : 𝒵 → ℝ
  /-- Conditional mean function $m_y(\mathbf{z})$. -/
  my : 𝒵 → ℝ
  /-- Error standard deviation $\sigma_x > 0$. -/
  σx : ℝ
  /-- Error standard deviation $\sigma_y > 0$. -/
  σy : ℝ
  /-- Error correlation coefficient $\rho \in (-1, 1)$. -/
  ρ : ℝ
  measurable_X : Measurable X
  measurable_Y : Measurable Y
  measurable_Z : Measurable Z
  measurable_mx : Measurable mx
  measurable_my : Measurable my
  σx_pos : 0 < σx
  σy_pos : 0 < σy
  ρ_mem_Ioo : ρ ∈ Set.Ioo (-1 : ℝ) 1
  indep_err_Z :
    IndepFun (fun ω ↦ (X ω - mx (Z ω), Y ω - my (Z ω))) Z P
  hasLaw_stdErr :
    HasLaw (fun ω ↦ ((X ω - mx (Z ω)) / σx, (Y ω - my (Z ω)) / σy))
      (bivariateStdGaussian ρ) P

namespace GANMModel

variable {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
  {P : Measure Ω} [IsProbabilityMeasure P] (M : GANMModel Ω 𝒵 P)

/-- Unstandardized regression error $\epsilon_x = X - m_x(\mathbf{Z})$. -/
@[expose] noncomputable def epsX (ω : Ω) : ℝ := M.X ω - M.mx (M.Z ω)

/-- Unstandardized regression error $\epsilon_y = Y - m_y(\mathbf{Z})$. -/
@[expose] noncomputable def epsY (ω : Ω) : ℝ := M.Y ω - M.my (M.Z ω)

/-- Standardized regression error $\tilde\epsilon_x = \epsilon_x / \sigma_x$. -/
@[expose] noncomputable def stdEpsX (ω : Ω) : ℝ := M.epsX ω / M.σx

/-- Standardized regression error $\tilde\epsilon_y = \epsilon_y / \sigma_y$. -/
@[expose] noncomputable def stdEpsY (ω : Ω) : ℝ := M.epsY ω / M.σy

lemma epsX_def : M.epsX = fun ω ↦ M.X ω - M.mx (M.Z ω) := rfl

lemma epsY_def : M.epsY = fun ω ↦ M.Y ω - M.my (M.Z ω) := rfl

lemma stdEpsX_def : M.stdEpsX = fun ω ↦ M.epsX ω / M.σx := rfl

lemma stdEpsY_def : M.stdEpsY = fun ω ↦ M.epsY ω / M.σy := rfl

@[simp]
lemma epsX_apply (ω : Ω) : M.epsX ω = M.X ω - M.mx (M.Z ω) := rfl

@[simp]
lemma epsY_apply (ω : Ω) : M.epsY ω = M.Y ω - M.my (M.Z ω) := rfl

@[simp]
lemma stdEpsX_apply (ω : Ω) : M.stdEpsX ω = M.epsX ω / M.σx := rfl

@[simp]
lemma stdEpsY_apply (ω : Ω) : M.stdEpsY ω = M.epsY ω / M.σy := rfl

lemma σx_ne_zero : M.σx ≠ 0 := M.σx_pos.ne'

lemma σy_ne_zero : M.σy ≠ 0 := M.σy_pos.ne'

lemma one_sub_ρ_sq_pos : 0 < 1 - M.ρ ^ 2 := by
  have h1 : -1 < M.ρ := M.ρ_mem_Ioo.1
  have h2 : M.ρ < 1 := M.ρ_mem_Ioo.2
  nlinarith

lemma one_sub_ρ_sq_ne_zero : 1 - M.ρ ^ 2 ≠ 0 := M.one_sub_ρ_sq_pos.ne'

lemma ρ_mem_Icc : M.ρ ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self M.ρ_mem_Ioo

lemma measurable_epsX : Measurable M.epsX :=
  M.measurable_X.sub (M.measurable_mx.comp M.measurable_Z)

lemma measurable_epsY : Measurable M.epsY :=
  M.measurable_Y.sub (M.measurable_my.comp M.measurable_Z)

lemma measurable_stdEpsX : Measurable M.stdEpsX :=
  M.measurable_epsX.div_const M.σx

lemma measurable_stdEpsY : Measurable M.stdEpsY :=
  M.measurable_epsY.div_const M.σy

lemma σx_mul_stdEpsX (ω : Ω) : M.σx * M.stdEpsX ω = M.epsX ω :=
  mul_div_cancel₀ _ M.σx_ne_zero

lemma σy_mul_stdEpsY (ω : Ω) : M.σy * M.stdEpsY ω = M.epsY ω :=
  mul_div_cancel₀ _ M.σy_ne_zero

lemma X_eq_add_epsX (ω : Ω) : M.X ω = M.mx (M.Z ω) + M.epsX ω := by
  simp [epsX]

lemma Y_eq_add_epsY (ω : Ω) : M.Y ω = M.my (M.Z ω) + M.epsY ω := by
  simp [epsY]

lemma indepFun_stdErr_Z :
    IndepFun (fun ω ↦ (M.stdEpsX ω, M.stdEpsY ω)) M.Z P := by
  have hφ : Measurable (fun p : ℝ × ℝ ↦ (p.1 / M.σx, p.2 / M.σy)) :=
    (measurable_fst.div_const _).prodMk (measurable_snd.div_const _)
  exact M.indep_err_Z.comp hφ measurable_id

end GANMModel

end ModelDefinition

section GaussianMoments

private lemma integrable_pow_gaussianReal_std (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal 0 1) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hmem : MemLp (id : ℝ → ℝ) k (gaussianReal 0 1) :=
      IsGaussian.memLp_id (gaussianReal 0 1) k (ENNReal.natCast_ne_top k)
    have hp0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk
    have hint := hmem.integrable_norm_rpow hp0 (ENNReal.natCast_ne_top k)
    refine hint.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    simp [Real.norm_eq_abs, Real.rpow_natCast]

/-- First moment of the standard normal distribution `gaussianReal 0 1` vanishes. -/
private theorem integral_id_gaussianReal_std : ∫ x : ℝ, x ∂(gaussianReal 0 1) = 0 := by
  simp

/-- Second moment of `gaussianReal 0 1` equals `1`. -/
theorem integral_sq_gaussianReal_std : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at hvar
  simpa using hvar

/-- Third moment of `gaussianReal 0 1` vanishes by odd symmetry. -/
theorem integral_cube_gaussianReal_std : ∫ x : ℝ, x ^ 3 ∂(gaussianReal 0 1) = 0 := by
  have hodd : Function.Odd (fun x : ℝ ↦ x ^ 3) := fun x ↦ by ring
  have h := IsGaussian.integral_comp_sub_eq_zero_of_odd (gaussianReal 0 1) hodd
  simpa using h

/-- Fourth moment of `gaussianReal 0 1` equals `3`. -/
theorem integral_pow_four_gaussianReal_std : ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  have hvar := variance_hermite_two_gaussianReal
  rw [variance_eq_integral (by fun_prop)] at hvar
  have hmean : ∫ x : ℝ, (x ^ 2 - 1) ∂(gaussianReal 0 1) = 0 := by
    rw [integral_sub (integrable_pow_gaussianReal_std 2) (integrable_const 1),
      integral_sq_gaussianReal_std]
    simp
  rw [hmean] at hvar
  have hexp : ∫ x : ℝ, (x ^ 2 - 1 - 0) ^ 2 ∂(gaussianReal 0 1) =
      ∫ x : ℝ, (x ^ 4 - 2 * x ^ 2 + 1) ∂(gaussianReal 0 1) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    ring
  rw [hexp,
    integral_add
      (f := fun x : ℝ ↦ x ^ 4 - 2 * x ^ 2) (g := fun _ : ℝ ↦ (1 : ℝ))
      ((integrable_pow_gaussianReal_std 4).sub ((integrable_pow_gaussianReal_std 2).const_mul 2))
      (integrable_const 1),
    integral_sub
      (f := fun x : ℝ ↦ x ^ 4) (g := fun x : ℝ ↦ 2 * x ^ 2)
      (integrable_pow_gaussianReal_std 4)
      ((integrable_pow_gaussianReal_std 2).const_mul 2),
    integral_const_mul, integral_sq_gaussianReal_std] at hvar
  simp only [integral_const, probReal_univ, one_smul] at hvar
  linarith

private lemma integral_prod_pow_gaussianReal_std (a b : ℕ) :
    ∫ p : ℝ × ℝ, p.1 ^ a * p.2 ^ b ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      (∫ x : ℝ, x ^ a ∂(gaussianReal 0 1)) * (∫ y : ℝ, y ^ b ∂(gaussianReal 0 1)) :=
  integral_prod_mul (fun x : ℝ ↦ x ^ a) (fun y : ℝ ↦ y ^ b)

private lemma integrable_bivariateStdGaussian_poly (ρ : ℝ) {f : ℝ × ℝ → ℝ}
    (hf : Measurable f)
    (hbound : ∃ C : ℝ, ∀ u v : ℝ, |f (u, ρ * u + Real.sqrt (1 - ρ ^ 2) * v)| ≤
      C * (1 + u ^ 4 + v ^ 4)) :
    Integrable f (bivariateStdGaussian ρ) := by
  rw [bivariateStdGaussian_def]
  have hmap : Measurable (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)) :=
    measurable_fst.prodMk ((measurable_const.mul measurable_fst).add
      (measurable_const.mul measurable_snd))
  rw [integrable_map_measure hf.aestronglyMeasurable hmap.aemeasurable]
  obtain ⟨C, hC⟩ := hbound
  have h1 : Integrable (fun _ : ℝ × ℝ ↦ (1 : ℝ))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := integrable_const 1
  have h2 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 4)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_pow_gaussianReal_std 4).comp_fst (gaussianReal 0 1)
  have h3 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 4)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_pow_gaussianReal_std 4).comp_snd (gaussianReal 0 1)
  have hdom : Integrable (fun p : ℝ × ℝ ↦ |C| * (1 + p.1 ^ 4 + p.2 ^ 4))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ((h1.add h2).add h3).const_mul |C|
  refine hdom.mono' (hf.comp hmap).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |f (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)|
      ≤ C * (1 + p.1 ^ 4 + p.2 ^ 4) := hC p.1 p.2
    _ ≤ |C| * (1 + p.1 ^ 4 + p.2 ^ 4) := by
        gcongr
        exact le_abs_self C

private lemma fourth_bound_2 (u v : ℝ) : u ^ 2 ≤ 1 + u ^ 4 + v ^ 4 := by
  have h1 : 0 ≤ (u ^ 2 - 1) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ u ^ 4 := by positivity
  have h3 : 0 ≤ v ^ 4 := by positivity
  linarith [show (u ^ 2 - 1) ^ 2 = u ^ 4 - 2 * u ^ 2 + 1 by ring]

private lemma fourth_bound_abs (u : ℝ) : |u| ≤ 1 + u ^ 4 := by
  have h1 : 0 ≤ (|u| - 1) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (u ^ 2 - 1) ^ 2 := sq_nonneg _
  have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
  nlinarith

private lemma fourth_bound_cube (u : ℝ) : |u| ^ 3 ≤ 5 * (1 + u ^ 4) := by
  have h : 0 ≤ (|u| - 1) ^ 2 * (|u| ^ 2 + |u| + 1) := by positivity
  have h1 : |u| ^ 4 = u ^ 4 := by
    calc |u| ^ 4 = (|u| ^ 2) ^ 2 := by ring
      _ = (u ^ 2) ^ 2 := by rw [sq_abs]
      _ = u ^ 4 := by ring
  have h2 : 0 ≤ u ^ 4 := by positivity
  linarith [show (|u| - 1) ^ 2 * (|u| ^ 2 + |u| + 1) =
    |u| ^ 4 - |u| ^ 3 - |u| + 1 by ring, abs_nonneg u]

private lemma fourth_bound_ab (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 2 * b ≤ a ^ 3 * b + a * b ^ 3 + 2 * a ^ 4 + 2 := by
  have h1 : a ^ 2 ≤ a ^ 3 + a := by nlinarith [sq_nonneg (a - 1)]
  have h2 : a ^ 2 * b ≤ a ^ 3 * b + a * b := by nlinarith
  have h3 : 3 * b ≤ b ^ 3 + 2 := by
    have : 0 ≤ (b - 1) ^ 2 * (b + 2) := by positivity
    linarith [show (b - 1) ^ 2 * (b + 2) = b ^ 3 - 3 * b + 2 by ring]
  have h4 : a * b ≤ a * b ^ 3 + 2 * a := by nlinarith
  have h5 : a ≤ a ^ 4 + 1 := by
    have hsq : a ^ 2 ≤ a ^ 4 + 1 := by nlinarith [sq_nonneg (a ^ 2 - 1)]
    nlinarith [sq_nonneg (a - 1)]
  linarith

private lemma integral_bivariateStdGaussian_eq {ρ : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : Measurable f)
    (hbound : ∃ C : ℝ, ∀ u v : ℝ, |f (u, ρ * u + Real.sqrt (1 - ρ ^ 2) * v)| ≤
      C * (1 + u ^ 4 + v ^ 4)) :
    ∫ p : ℝ × ℝ, f p ∂(bivariateStdGaussian ρ) =
      ∫ p : ℝ × ℝ, f (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hmap : Measurable (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)) :=
    measurable_fst.prodMk ((measurable_const.mul measurable_fst).add
      (measurable_const.mul measurable_snd))
  have hint := integrable_bivariateStdGaussian_poly ρ hf hbound
  rw [bivariateStdGaussian_def]
  exact integral_map hmap.aemeasurable hf.aestronglyMeasurable

/-- First coordinate mean of `bivariateStdGaussian ρ` is `0`. -/
theorem integral_fst_bivariateStdGaussian (ρ : ℝ) :
    ∫ p : ℝ × ℝ, p.1 ∂(bivariateStdGaussian ρ) = 0 := by
  rw [integral_bivariateStdGaussian_eq measurable_fst
    ⟨1, fun u v ↦ by simpa using (fourth_bound_abs u).trans (by linarith [sq_nonneg (v ^ 2)])⟩]
  have h : (fun p : ℝ × ℝ ↦ p.1) = (fun p : ℝ × ℝ ↦ p.1 ^ 1 * p.2 ^ 0) := by
    ext p; simp
  rw [h, integral_prod_pow_gaussianReal_std 1 0]
  simp

/-- Second coordinate mean of `bivariateStdGaussian ρ` is `0`. -/
theorem integral_snd_bivariateStdGaussian {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ p : ℝ × ℝ, p.2 ∂(bivariateStdGaussian ρ) = 0 := by
  change ∫ p : ℝ × ℝ, id p.2 ∂(bivariateStdGaussian ρ) = 0
  rw [← integral_map measurable_snd.aemeasurable aestronglyMeasurable_id,
    map_snd_bivariateStdGaussian hρ]
  exact integral_id_gaussianReal_std

/-- Second moment of first coordinate of `bivariateStdGaussian ρ` is `1`. -/
theorem integral_fst_sq_bivariateStdGaussian (ρ : ℝ) :
    ∫ p : ℝ × ℝ, p.1 ^ 2 ∂(bivariateStdGaussian ρ) = 1 := by
  rw [integral_bivariateStdGaussian_eq (by fun_prop)
    ⟨1, fun u v ↦ by
      rw [abs_of_nonneg (sq_nonneg u), one_mul]
      exact fourth_bound_2 u v⟩]
  have h : (fun p : ℝ × ℝ ↦ p.1 ^ 2) = (fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2 ^ 0) := by
    ext p; simp
  rw [h, integral_prod_pow_gaussianReal_std 2 0]
  simp [integral_sq_gaussianReal_std]

/-- Second moment of second coordinate of `bivariateStdGaussian ρ` is `1`. -/
theorem integral_snd_sq_bivariateStdGaussian {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ p : ℝ × ℝ, p.2 ^ 2 ∂(bivariateStdGaussian ρ) = 1 := by
  have hasm : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) ((bivariateStdGaussian ρ).map Prod.snd) := by
    fun_prop
  change ∫ p : ℝ × ℝ, (fun x : ℝ ↦ x ^ 2) p.2 ∂(bivariateStdGaussian ρ) = 1
  rw [← integral_map measurable_snd.aemeasurable hasm,
    map_snd_bivariateStdGaussian hρ]
  exact integral_sq_gaussianReal_std

/-- Cross moment $E[\tilde\epsilon_x \tilde\epsilon_y] = \rho$ under `bivariateStdGaussian ρ`. -/
theorem integral_fst_mul_snd_bivariateStdGaussian (ρ : ℝ) :
    ∫ p : ℝ × ℝ, p.1 * p.2 ∂(bivariateStdGaussian ρ) = ρ := by
  let s := Real.sqrt (1 - ρ ^ 2)
  rw [integral_bivariateStdGaussian_eq (by fun_prop)
    ⟨|ρ| + |s|, fun u v ↦ by
      have hpos : 0 ≤ 1 + u ^ 4 + v ^ 4 := by positivity
      calc |u * (ρ * u + s * v)|
          = |u| * |ρ * u + s * v| := abs_mul _ _
        _ ≤ |u| * (|ρ| * |u| + |s| * |v|) := by
            gcongr
            exact (abs_add_le _ _).trans (by simp [abs_mul])
        _ = |ρ| * u ^ 2 + |s| * (|u| * |v|) := by
            rw [← sq_abs u]; ring
        _ ≤ |ρ| * (1 + u ^ 4 + v ^ 4) + |s| * (1 + u ^ 4 + v ^ 4) := by
            have h1 : u ^ 2 ≤ 1 + u ^ 4 + v ^ 4 := fourth_bound_2 u v
            have h2 : |u| * |v| ≤ 1 + u ^ 4 + v ^ 4 := by
              have huv : |u| * |v| ≤ (u ^ 2 + v ^ 2) / 2 := by
                nlinarith [sq_abs u, sq_abs v, sq_nonneg (|u| - |v|)]
              linarith [fourth_bound_2 u v, fourth_bound_2 v u]
            nlinarith [abs_nonneg ρ, abs_nonneg s]
        _ = (|ρ| + |s|) * (1 + u ^ 4 + v ^ 4) := by ring⟩]
  have h1 : Integrable (fun p : ℝ × ℝ ↦ ρ * (p.1 ^ 2 * p.2 ^ 0))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    have h1' : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2)
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      (integrable_pow_gaussianReal_std 2).comp_fst (gaussianReal 0 1)
    simpa using h1'.const_mul ρ
  have h2 : Integrable (fun p : ℝ × ℝ ↦ s * (p.1 ^ 1 * p.2 ^ 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ((integrable_pow_gaussianReal_std 1).mul_prod (integrable_pow_gaussianReal_std 1)).const_mul s
  have heq : (fun p : ℝ × ℝ ↦ p.1 * (ρ * p.1 + s * p.2)) =
      fun p : ℝ × ℝ ↦ ρ * (p.1 ^ 2 * p.2 ^ 0) + s * (p.1 ^ 1 * p.2 ^ 1) := by
    ext p; ring
  rw [heq,
    integral_add (f := fun p : ℝ × ℝ ↦ ρ * (p.1 ^ 2 * p.2 ^ 0))
      (g := fun p : ℝ × ℝ ↦ s * (p.1 ^ 1 * p.2 ^ 1)) h1 h2,
    integral_const_mul, integral_const_mul,
    integral_prod_pow_gaussianReal_std 2 0, integral_prod_pow_gaussianReal_std 1 1]
  simp [integral_sq_gaussianReal_std]

private lemma integrable_monomial_prod_std (a b : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 ^ a * p.2 ^ b)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  (integrable_pow_gaussianReal_std a).mul_prod (integrable_pow_gaussianReal_std b)

private lemma fourth_bound_deg4 (ρ : ℝ) :
    ∃ C : ℝ, ∀ u v : ℝ,
      |u| ^ 4 + |u| ^ 3 * |ρ * u + Real.sqrt (1 - ρ ^ 2) * v| +
        u ^ 2 * (ρ * u + Real.sqrt (1 - ρ ^ 2) * v) ^ 2 +
        |u| * |ρ * u + Real.sqrt (1 - ρ ^ 2) * v| ^ 3 +
        |ρ * u + Real.sqrt (1 - ρ ^ 2) * v| ^ 4 ≤
      C * (1 + u ^ 4 + v ^ 4) := by
  let s := Real.sqrt (1 - ρ ^ 2)
  let M := max 1 (|ρ| + |s|)
  refine ⟨100 * M ^ 4, fun u v ↦ ?_⟩
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : |ρ| + |s| ≤ M := le_max_right _ _
  have hM_nonneg : 0 ≤ M := by positivity
  have hy : |ρ * u + s * v| ≤ M * (|u| + |v|) := by
    calc |ρ * u + s * v| ≤ |ρ| * |u| + |s| * |v| :=
          (abs_add_le _ _).trans (by simp [abs_mul])
      _ ≤ (|ρ| + |s|) * (|u| + |v|) := by
          nlinarith [abs_nonneg ρ, abs_nonneg s, abs_nonneg u, abs_nonneg v]
      _ ≤ M * (|u| + |v|) := by gcongr
  have h1 : |u| ≤ M * (|u| + |v|) := by
    nlinarith [abs_nonneg u, abs_nonneg v]
  have hsum4 : (|u| + |v|) ^ 4 ≤ 8 * (u ^ 4 + v ^ 4) := by
    have ha : (|u| + |v|) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
      nlinarith [sq_abs u, sq_abs v, sq_nonneg (|u| - |v|)]
    have hb : (u ^ 2 + v ^ 2) ^ 2 ≤ 2 * (u ^ 4 + v ^ 4) := by
      nlinarith [sq_nonneg (u ^ 2 - v ^ 2)]
    calc (|u| + |v|) ^ 4 = ((|u| + |v|) ^ 2) ^ 2 := by ring
      _ ≤ (2 * (u ^ 2 + v ^ 2)) ^ 2 := by gcongr
      _ = 4 * (u ^ 2 + v ^ 2) ^ 2 := by ring
      _ ≤ 8 * (u ^ 4 + v ^ 4) := by linarith
  have t1 : |u| ^ 4 ≤ M ^ 4 * (|u| + |v|) ^ 4 := by
    calc |u| ^ 4 ≤ (M * (|u| + |v|)) ^ 4 := by gcongr
      _ = M ^ 4 * (|u| + |v|) ^ 4 := by ring
  have t2 : |u| ^ 3 * |ρ * u + s * v| ≤ M ^ 4 * (|u| + |v|) ^ 4 := by
    calc |u| ^ 3 * |ρ * u + s * v|
        ≤ (M * (|u| + |v|)) ^ 3 * (M * (|u| + |v|)) := by gcongr
      _ = M ^ 4 * (|u| + |v|) ^ 4 := by ring
  have t3 : u ^ 2 * (ρ * u + s * v) ^ 2 ≤ M ^ 4 * (|u| + |v|) ^ 4 := by
    have hu2 : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    have hy2 : (ρ * u + s * v) ^ 2 = |ρ * u + s * v| ^ 2 := (sq_abs _).symm
    rw [hu2, hy2]
    calc |u| ^ 2 * |ρ * u + s * v| ^ 2
        ≤ (M * (|u| + |v|)) ^ 2 * (M * (|u| + |v|)) ^ 2 := by gcongr
      _ = M ^ 4 * (|u| + |v|) ^ 4 := by ring
  have t4 : |u| * |ρ * u + s * v| ^ 3 ≤ M ^ 4 * (|u| + |v|) ^ 4 := by
    calc |u| * |ρ * u + s * v| ^ 3
        ≤ (M * (|u| + |v|)) * (M * (|u| + |v|)) ^ 3 := by gcongr
      _ = M ^ 4 * (|u| + |v|) ^ 4 := by ring
  have t5 : |ρ * u + s * v| ^ 4 ≤ M ^ 4 * (|u| + |v|) ^ 4 := by
    calc |ρ * u + s * v| ^ 4 ≤ (M * (|u| + |v|)) ^ 4 := by gcongr
      _ = M ^ 4 * (|u| + |v|) ^ 4 := by ring
  have htot : |u| ^ 4 + |u| ^ 3 * |ρ * u + s * v| +
      u ^ 2 * (ρ * u + s * v) ^ 2 + |u| * |ρ * u + s * v| ^ 3 + |ρ * u + s * v| ^ 4 ≤
      40 * M ^ 4 * (u ^ 4 + v ^ 4) := by
    nlinarith [sq_nonneg M, sq_nonneg (M ^ 2)]
  nlinarith [sq_nonneg M, sq_nonneg (M ^ 2)]

/-- Third moment $E[\tilde\epsilon_x^3] = 0$ under `bivariateStdGaussian ρ`. -/
theorem integral_fst_cube_bivariateStdGaussian (ρ : ℝ) :
    ∫ p : ℝ × ℝ, p.1 ^ 3 ∂(bivariateStdGaussian ρ) = 0 := by
  rw [integral_bivariateStdGaussian_eq (by fun_prop)
    ⟨5, fun u v ↦ by
      rw [abs_pow]
      have hv : 0 ≤ v ^ 4 := by positivity
      linarith [fourth_bound_cube u]⟩]
  have h : (fun p : ℝ × ℝ ↦ p.1 ^ 3) = (fun p : ℝ × ℝ ↦ p.1 ^ 3 * p.2 ^ 0) := by
    ext p; simp
  rw [h, integral_prod_pow_gaussianReal_std 3 0]
  simp [integral_cube_gaussianReal_std]

/-- Third moment $E[\tilde\epsilon_y^3] = 0$ under `bivariateStdGaussian ρ`. -/
theorem integral_snd_cube_bivariateStdGaussian {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ p : ℝ × ℝ, p.2 ^ 3 ∂(bivariateStdGaussian ρ) = 0 := by
  have hasm : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 3) ((bivariateStdGaussian ρ).map Prod.snd) := by
    fun_prop
  change ∫ p : ℝ × ℝ, (fun x : ℝ ↦ x ^ 3) p.2 ∂(bivariateStdGaussian ρ) = 0
  rw [← integral_map measurable_snd.aemeasurable hasm,
    map_snd_bivariateStdGaussian hρ]
  exact integral_cube_gaussianReal_std

/-- Mixed third moment $E[\tilde\epsilon_x^2 \tilde\epsilon_y] = 0$ under
`bivariateStdGaussian ρ`. -/
theorem integral_fst_sq_mul_snd_bivariateStdGaussian (ρ : ℝ) :
    ∫ p : ℝ × ℝ, p.1 ^ 2 * p.2 ∂(bivariateStdGaussian ρ) = 0 := by
  let s := Real.sqrt (1 - ρ ^ 2)
  obtain ⟨C, hC⟩ := fourth_bound_deg4 ρ
  rw [integral_bivariateStdGaussian_eq (by fun_prop)
    ⟨2 * C + 2, fun u v ↦ by
      dsimp only
      rw [abs_mul, abs_pow]
      set b := ρ * u + Real.sqrt (1 - ρ ^ 2) * v
      have hab := fourth_bound_ab |u| |b| (abs_nonneg _) (abs_nonneg _)
      have hC' : |u| ^ 4 + |u| ^ 3 * |b| + u ^ 2 * b ^ 2 + |u| * |b| ^ 3 + |b| ^ 4 ≤
          C * (1 + u ^ 4 + v ^ 4) := hC u v
      have hsq : 0 ≤ u ^ 2 * b ^ 2 := by positivity
      have ha4 : 0 ≤ |u| ^ 4 := by positivity
      have hb4 : 0 ≤ |b| ^ 4 := by positivity
      have ha3b : 0 ≤ |u| ^ 3 * |b| := by positivity
      have hab3 : 0 ≤ |u| * |b| ^ 3 := by positivity
      have hstep : |u| ^ 2 * |b| ≤ 2 * (C * (1 + u ^ 4 + v ^ 4)) + 2 := by linarith
      nlinarith [sq_nonneg (u ^ 2), sq_nonneg (v ^ 2)]⟩]
  have h1 : Integrable (fun p : ℝ × ℝ ↦ ρ * (p.1 ^ 3 * p.2 ^ 0))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_monomial_prod_std 3 0).const_mul ρ
  have h2 : Integrable (fun p : ℝ × ℝ ↦ s * (p.1 ^ 2 * p.2 ^ 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_monomial_prod_std 2 1).const_mul s
  have heq : (fun p : ℝ × ℝ ↦ p.1 ^ 2 * (ρ * p.1 + s * p.2)) =
      fun p : ℝ × ℝ ↦ ρ * (p.1 ^ 3 * p.2 ^ 0) + s * (p.1 ^ 2 * p.2 ^ 1) := by ext p; ring
  rw [heq, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_prod_pow_gaussianReal_std 3 0, integral_prod_pow_gaussianReal_std 2 1]
  simp [integral_cube_gaussianReal_std]

/-- Mixed third moment $E[\tilde\epsilon_x \tilde\epsilon_y^2] = 0$ under
`bivariateStdGaussian ρ`. -/
theorem integral_fst_mul_snd_sq_bivariateStdGaussian (ρ : ℝ) :
    ∫ p : ℝ × ℝ, p.1 * p.2 ^ 2 ∂(bivariateStdGaussian ρ) = 0 := by
  let s := Real.sqrt (1 - ρ ^ 2)
  obtain ⟨C, hC⟩ := fourth_bound_deg4 ρ
  rw [integral_bivariateStdGaussian_eq (by fun_prop)
    ⟨2 * C + 2, fun u v ↦ by
      dsimp only
      rw [abs_mul, abs_pow, mul_comm |u|]
      set b := ρ * u + Real.sqrt (1 - ρ ^ 2) * v
      have hab := fourth_bound_ab |b| |u| (abs_nonneg _) (abs_nonneg _)
      rw [mul_comm (|b| ^ 3) |u|, mul_comm |b| (|u| ^ 3)] at hab
      have hC' : |u| ^ 4 + |u| ^ 3 * |b| + u ^ 2 * b ^ 2 + |u| * |b| ^ 3 + |b| ^ 4 ≤
          C * (1 + u ^ 4 + v ^ 4) := hC u v
      have hsq : 0 ≤ u ^ 2 * b ^ 2 := by positivity
      have ha4 : 0 ≤ |u| ^ 4 := by positivity
      have hb4 : 0 ≤ |b| ^ 4 := by positivity
      have ha3b : 0 ≤ |u| ^ 3 * |b| := by positivity
      have hab3 : 0 ≤ |u| * |b| ^ 3 := by positivity
      have hstep : |b| ^ 2 * |u| ≤ 2 * (C * (1 + u ^ 4 + v ^ 4)) + 2 := by linarith
      nlinarith [sq_nonneg (u ^ 2), sq_nonneg (v ^ 2)]⟩]
  have h1 : Integrable (fun p : ℝ × ℝ ↦ ρ ^ 2 * (p.1 ^ 3 * p.2 ^ 0))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_monomial_prod_std 3 0).const_mul (ρ ^ 2)
  have h2 : Integrable (fun p : ℝ × ℝ ↦ (2 * ρ * s) * (p.1 ^ 2 * p.2 ^ 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_monomial_prod_std 2 1).const_mul (2 * ρ * s)
  have h3 : Integrable (fun p : ℝ × ℝ ↦ s ^ 2 * (p.1 ^ 1 * p.2 ^ 2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_monomial_prod_std 1 2).const_mul (s ^ 2)
  have heq : (fun p : ℝ × ℝ ↦ p.1 * (ρ * p.1 + s * p.2) ^ 2) =
      fun p : ℝ × ℝ ↦ (ρ ^ 2 * (p.1 ^ 3 * p.2 ^ 0) +
        (2 * ρ * s) * (p.1 ^ 2 * p.2 ^ 1)) + s ^ 2 * (p.1 ^ 1 * p.2 ^ 2) := by
    ext p; ring
  rw [heq,
    integral_add (f := fun p : ℝ × ℝ ↦ ρ ^ 2 * (p.1 ^ 3 * p.2 ^ 0) +
      (2 * ρ * s) * (p.1 ^ 2 * p.2 ^ 1))
      (g := fun p : ℝ × ℝ ↦ s ^ 2 * (p.1 ^ 1 * p.2 ^ 2)) (h1.add h2) h3,
    integral_add (f := fun p : ℝ × ℝ ↦ ρ ^ 2 * (p.1 ^ 3 * p.2 ^ 0))
      (g := fun p : ℝ × ℝ ↦ (2 * ρ * s) * (p.1 ^ 2 * p.2 ^ 1)) h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_prod_pow_gaussianReal_std 3 0, integral_prod_pow_gaussianReal_std 2 1,
    integral_prod_pow_gaussianReal_std 1 2]
  simp [integral_cube_gaussianReal_std]

/-- Fourth moment $E[\tilde\epsilon_x^4] = 3$ under `bivariateStdGaussian ρ`. -/
theorem integral_fst_pow_four_bivariateStdGaussian (ρ : ℝ) :
    ∫ p : ℝ × ℝ, p.1 ^ 4 ∂(bivariateStdGaussian ρ) = 3 := by
  rw [integral_bivariateStdGaussian_eq (by fun_prop)
    ⟨1, fun u v ↦ by
      rw [abs_of_nonneg (by positivity : 0 ≤ u ^ 4), one_mul]
      have hv : 0 ≤ v ^ 4 := by positivity
      linarith⟩]
  have h : (fun p : ℝ × ℝ ↦ p.1 ^ 4) = (fun p : ℝ × ℝ ↦ p.1 ^ 4 * p.2 ^ 0) := by
    ext p; simp
  rw [h, integral_prod_pow_gaussianReal_std 4 0]
  simp [integral_pow_four_gaussianReal_std]

/-- Fourth moment $E[\tilde\epsilon_y^4] = 3$ under `bivariateStdGaussian ρ`. -/
theorem integral_snd_pow_four_bivariateStdGaussian {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ p : ℝ × ℝ, p.2 ^ 4 ∂(bivariateStdGaussian ρ) = 3 := by
  have hasm : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 4) ((bivariateStdGaussian ρ).map Prod.snd) := by
    fun_prop
  change ∫ p : ℝ × ℝ, (fun x : ℝ ↦ x ^ 4) p.2 ∂(bivariateStdGaussian ρ) = 3
  rw [← integral_map measurable_snd.aemeasurable hasm,
    map_snd_bivariateStdGaussian hρ]
  exact integral_pow_four_gaussianReal_std

/-- Mixed fourth moment $E[\tilde\epsilon_x^3 \tilde\epsilon_y] = 3\rho$ under
`bivariateStdGaussian ρ`. -/
theorem integral_fst_cube_mul_snd_bivariateStdGaussian (ρ : ℝ) :
    ∫ p : ℝ × ℝ, p.1 ^ 3 * p.2 ∂(bivariateStdGaussian ρ) = 3 * ρ := by
  let s := Real.sqrt (1 - ρ ^ 2)
  obtain ⟨C, hC⟩ := fourth_bound_deg4 ρ
  rw [integral_bivariateStdGaussian_eq (by fun_prop)
    ⟨C, fun u v ↦ by
      dsimp only
      rw [abs_mul, abs_pow]
      have hC' := hC u v
      have h1 : 0 ≤ |u| ^ 4 := by positivity
      have h2 : 0 ≤ u ^ 2 * (ρ * u + s * v) ^ 2 := by positivity
      have h3 : 0 ≤ |u| * |ρ * u + s * v| ^ 3 := by positivity
      have h4 : 0 ≤ |ρ * u + s * v| ^ 4 := by positivity
      linarith⟩]
  have h1 : Integrable (fun p : ℝ × ℝ ↦ ρ * (p.1 ^ 4 * p.2 ^ 0))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_monomial_prod_std 4 0).const_mul ρ
  have h2 : Integrable (fun p : ℝ × ℝ ↦ s * (p.1 ^ 3 * p.2 ^ 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_monomial_prod_std 3 1).const_mul s
  have heq : (fun p : ℝ × ℝ ↦ p.1 ^ 3 * (ρ * p.1 + s * p.2)) =
      fun p : ℝ × ℝ ↦ ρ * (p.1 ^ 4 * p.2 ^ 0) + s * (p.1 ^ 3 * p.2 ^ 1) := by
    ext p; ring
  rw [heq,
    integral_add (f := fun p : ℝ × ℝ ↦ ρ * (p.1 ^ 4 * p.2 ^ 0))
      (g := fun p : ℝ × ℝ ↦ s * (p.1 ^ 3 * p.2 ^ 1)) h1 h2,
    integral_const_mul, integral_const_mul,
    integral_prod_pow_gaussianReal_std 4 0, integral_prod_pow_gaussianReal_std 3 1]
  simp [integral_pow_four_gaussianReal_std, mul_comm]

/-- Mixed fourth moment $E[\tilde\epsilon_x^2 \tilde\epsilon_y^2] = 1 + 2\rho^2$ under
`bivariateStdGaussian ρ`. -/
theorem integral_fst_sq_mul_snd_sq_bivariateStdGaussian {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ p : ℝ × ℝ, p.1 ^ 2 * p.2 ^ 2 ∂(bivariateStdGaussian ρ) = 1 + 2 * ρ ^ 2 := by
  let s := Real.sqrt (1 - ρ ^ 2)
  have hs2 : s ^ 2 = 1 - ρ ^ 2 := by
    refine Real.sq_sqrt ?_
    have := hρ.1; have := hρ.2; nlinarith
  obtain ⟨C, hC⟩ := fourth_bound_deg4 ρ
  rw [integral_bivariateStdGaussian_eq (by fun_prop)
    ⟨C, fun u v ↦ by
      dsimp only
      rw [abs_of_nonneg (by positivity : 0 ≤ u ^ 2 * (ρ * u + s * v) ^ 2)]
      have hC' := hC u v
      have h1 : 0 ≤ |u| ^ 4 := by positivity
      have h2 : 0 ≤ |u| ^ 3 * |ρ * u + s * v| := by positivity
      have h3 : 0 ≤ |u| * |ρ * u + s * v| ^ 3 := by positivity
      have h4 : 0 ≤ |ρ * u + s * v| ^ 4 := by positivity
      linarith⟩]
  have h1 : Integrable (fun p : ℝ × ℝ ↦ ρ ^ 2 * (p.1 ^ 4 * p.2 ^ 0))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_monomial_prod_std 4 0).const_mul (ρ ^ 2)
  have h2 : Integrable (fun p : ℝ × ℝ ↦ (2 * ρ * s) * (p.1 ^ 3 * p.2 ^ 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_monomial_prod_std 3 1).const_mul (2 * ρ * s)
  have h3 : Integrable (fun p : ℝ × ℝ ↦ s ^ 2 * (p.1 ^ 2 * p.2 ^ 2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_monomial_prod_std 2 2).const_mul (s ^ 2)
  have heq : (fun p : ℝ × ℝ ↦ p.1 ^ 2 * (ρ * p.1 + s * p.2) ^ 2) =
      fun p : ℝ × ℝ ↦ (ρ ^ 2 * (p.1 ^ 4 * p.2 ^ 0) +
        (2 * ρ * s) * (p.1 ^ 3 * p.2 ^ 1)) + s ^ 2 * (p.1 ^ 2 * p.2 ^ 2) := by
    ext p; ring
  rw [heq,
    integral_add (f := fun p : ℝ × ℝ ↦ ρ ^ 2 * (p.1 ^ 4 * p.2 ^ 0) +
      (2 * ρ * s) * (p.1 ^ 3 * p.2 ^ 1))
      (g := fun p : ℝ × ℝ ↦ s ^ 2 * (p.1 ^ 2 * p.2 ^ 2)) (h1.add h2) h3,
    integral_add (f := fun p : ℝ × ℝ ↦ ρ ^ 2 * (p.1 ^ 4 * p.2 ^ 0))
      (g := fun p : ℝ × ℝ ↦ (2 * ρ * s) * (p.1 ^ 3 * p.2 ^ 1)) h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_prod_pow_gaussianReal_std 4 0, integral_prod_pow_gaussianReal_std 3 1,
    integral_prod_pow_gaussianReal_std 2 2]
  simp only [integral_pow_four_gaussianReal_std, integral_cube_gaussianReal_std,
    integral_sq_gaussianReal_std, pow_zero, integral_const, probReal_univ, one_smul, mul_one]
  rw [hs2]
  ring

/-- Mixed fourth moment $E[\tilde\epsilon_x \tilde\epsilon_y^3] = 3\rho$ under
`bivariateStdGaussian ρ`. -/
theorem integral_fst_mul_snd_cube_bivariateStdGaussian {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ p : ℝ × ℝ, p.1 * p.2 ^ 3 ∂(bivariateStdGaussian ρ) = 3 * ρ := by
  let s := Real.sqrt (1 - ρ ^ 2)
  have hs2 : s ^ 2 = 1 - ρ ^ 2 := by
    refine Real.sq_sqrt ?_
    have := hρ.1; have := hρ.2; nlinarith
  obtain ⟨C, hC⟩ := fourth_bound_deg4 ρ
  rw [integral_bivariateStdGaussian_eq (by fun_prop)
    ⟨C, fun u v ↦ by
      dsimp only
      rw [abs_mul, abs_pow]
      have hC' := hC u v
      have h1 : 0 ≤ |u| ^ 4 := by positivity
      have h2 : 0 ≤ |u| ^ 3 * |ρ * u + s * v| := by positivity
      have h3 : 0 ≤ u ^ 2 * (ρ * u + s * v) ^ 2 := by positivity
      have h4 : 0 ≤ |ρ * u + s * v| ^ 4 := by positivity
      linarith⟩]
  have h1 : Integrable (fun p : ℝ × ℝ ↦ ρ ^ 3 * (p.1 ^ 4 * p.2 ^ 0))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_monomial_prod_std 4 0).const_mul (ρ ^ 3)
  have h2 : Integrable (fun p : ℝ × ℝ ↦ (3 * ρ ^ 2 * s) * (p.1 ^ 3 * p.2 ^ 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_monomial_prod_std 3 1).const_mul (3 * ρ ^ 2 * s)
  have h3 : Integrable (fun p : ℝ × ℝ ↦ (3 * ρ * s ^ 2) * (p.1 ^ 2 * p.2 ^ 2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_monomial_prod_std 2 2).const_mul (3 * ρ * s ^ 2)
  have h4 : Integrable (fun p : ℝ × ℝ ↦ s ^ 3 * (p.1 ^ 1 * p.2 ^ 3))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_monomial_prod_std 1 3).const_mul (s ^ 3)
  have heq : (fun p : ℝ × ℝ ↦ p.1 * (ρ * p.1 + s * p.2) ^ 3) =
      fun p : ℝ × ℝ ↦ ((ρ ^ 3 * (p.1 ^ 4 * p.2 ^ 0) +
        (3 * ρ ^ 2 * s) * (p.1 ^ 3 * p.2 ^ 1)) +
        (3 * ρ * s ^ 2) * (p.1 ^ 2 * p.2 ^ 2)) +
        s ^ 3 * (p.1 ^ 1 * p.2 ^ 3) := by
    ext p; ring
  rw [heq,
    integral_add (f := fun p : ℝ × ℝ ↦ (ρ ^ 3 * (p.1 ^ 4 * p.2 ^ 0) +
      (3 * ρ ^ 2 * s) * (p.1 ^ 3 * p.2 ^ 1)) +
      (3 * ρ * s ^ 2) * (p.1 ^ 2 * p.2 ^ 2))
      (g := fun p : ℝ × ℝ ↦ s ^ 3 * (p.1 ^ 1 * p.2 ^ 3)) ((h1.add h2).add h3) h4,
    integral_add (f := fun p : ℝ × ℝ ↦ ρ ^ 3 * (p.1 ^ 4 * p.2 ^ 0) +
      (3 * ρ ^ 2 * s) * (p.1 ^ 3 * p.2 ^ 1))
      (g := fun p : ℝ × ℝ ↦ (3 * ρ * s ^ 2) * (p.1 ^ 2 * p.2 ^ 2)) (h1.add h2) h3,
    integral_add (f := fun p : ℝ × ℝ ↦ ρ ^ 3 * (p.1 ^ 4 * p.2 ^ 0))
      (g := fun p : ℝ × ℝ ↦ (3 * ρ ^ 2 * s) * (p.1 ^ 3 * p.2 ^ 1)) h1 h2,
    integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul,
    integral_prod_pow_gaussianReal_std 4 0, integral_prod_pow_gaussianReal_std 3 1,
    integral_prod_pow_gaussianReal_std 2 2, integral_prod_pow_gaussianReal_std 1 3]
  simp only [integral_pow_four_gaussianReal_std, integral_sq_gaussianReal_std,
    integral_cube_gaussianReal_std, pow_zero, integral_const, probReal_univ, one_smul, mul_one,
    mul_zero, add_zero]
  rw [hs2]
  ring

end GaussianMoments

section ConditionalIndependence

namespace GANMModel

variable {Ω 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
  {P : Measure Ω} [IsProbabilityMeasure P] (M : GANMModel Ω 𝒵 P)

private lemma hasLaw_stdErr_pair :
    HasLaw (fun ω ↦ (M.stdEpsX ω, M.stdEpsY ω)) (bivariateStdGaussian M.ρ) P :=
  M.hasLaw_stdErr

/-- The standardized error $\tilde\epsilon_x$ has standard normal law $N(0, 1)$. -/
theorem hasLaw_stdEpsX : HasLaw M.stdEpsX (gaussianReal 0 1) P where
  aemeasurable := M.measurable_stdEpsX.aemeasurable
  map_eq := by
    have hcomp : M.stdEpsX = Prod.fst ∘ fun ω ↦ (M.stdEpsX ω, M.stdEpsY ω) := rfl
    rw [hcomp, ← Measure.map_map measurable_fst (M.measurable_stdEpsX.prodMk M.measurable_stdEpsY),
      M.hasLaw_stdErr_pair.map_eq, map_fst_bivariateStdGaussian]

/-- The standardized error $\tilde\epsilon_y$ has standard normal law $N(0, 1)$. -/
theorem hasLaw_stdEpsY : HasLaw M.stdEpsY (gaussianReal 0 1) P where
  aemeasurable := M.measurable_stdEpsY.aemeasurable
  map_eq := by
    have hcomp : M.stdEpsY = Prod.snd ∘ fun ω ↦ (M.stdEpsX ω, M.stdEpsY ω) := rfl
    rw [hcomp, ← Measure.map_map measurable_snd (M.measurable_stdEpsX.prodMk M.measurable_stdEpsY),
      M.hasLaw_stdErr_pair.map_eq, map_snd_bivariateStdGaussian M.ρ_mem_Icc]

/-- Under GANM, $\tilde\epsilon_x$ has finite second moment in $L^2(P)$. -/
theorem memLp_stdEpsX : MemLp M.stdEpsX 2 P := by
  have h1 : MemLp (id : ℝ → ℝ) 2 (P.map M.stdEpsX) := by
    rw [M.hasLaw_stdEpsX.map_eq]
    exact memLp_id_gaussianReal 2
  exact (memLp_map_measure_iff aestronglyMeasurable_id M.measurable_stdEpsX.aemeasurable).mp h1

/-- Under GANM, $\tilde\epsilon_y$ has finite second moment in $L^2(P)$. -/
theorem memLp_stdEpsY : MemLp M.stdEpsY 2 P := by
  have h1 : MemLp (id : ℝ → ℝ) 2 (P.map M.stdEpsY) := by
    rw [M.hasLaw_stdEpsY.map_eq]
    exact memLp_id_gaussianReal 2
  exact (memLp_map_measure_iff aestronglyMeasurable_id M.measurable_stdEpsY.aemeasurable).mp h1

/-- Under GANM, $\epsilon_x$ has finite second moment in $L^2(P)$. -/
theorem memLp_epsX : MemLp M.epsX 2 P := by
  have heq : M.epsX = fun ω ↦ M.σx * M.stdEpsX ω :=
    funext fun ω ↦ (M.σx_mul_stdEpsX ω).symm
  rw [heq]
  exact M.memLp_stdEpsX.const_mul M.σx

/-- Under GANM, $\epsilon_y$ has finite second moment in $L^2(P)$. -/
theorem memLp_epsY : MemLp M.epsY 2 P := by
  have heq : M.epsY = fun ω ↦ M.σy * M.stdEpsY ω :=
    funext fun ω ↦ (M.σy_mul_stdEpsY ω).symm
  rw [heq]
  exact M.memLp_stdEpsY.const_mul M.σy

/-- Under GANM, the Pearson correlation coefficient of the regression errors equals $\rho$:
$\mathrm{corr}(\epsilon_x, \epsilon_y) = \rho$ (Section 2.1). -/
theorem pearsonCorr_err : pearsonCorr M.epsX M.epsY P = M.ρ := by
  have heqX : M.epsX = fun ω ↦ M.σx * M.stdEpsX ω + 0 := by
    ext ω; rw [← M.σx_mul_stdEpsX ω, add_zero]
  have heqY : M.epsY = fun ω ↦ M.σy * M.stdEpsY ω + 0 := by
    ext ω; rw [← M.σy_mul_stdEpsY ω, add_zero]
  rw [heqX, heqY, pearsonCorr_affine_pos M.memLp_stdEpsX M.memLp_stdEpsY M.σx_pos M.σy_pos 0 0,
    pearsonCorr_def]
  have hvarX : Var[M.stdEpsX; P] = 1 := by
    rw [M.hasLaw_stdEpsX.variance_eq]
    simp
  have hvarY : Var[M.stdEpsY; P] = 1 := by
    rw [M.hasLaw_stdEpsY.variance_eq]
    simp
  have hcov : cov[M.stdEpsX, M.stdEpsY; P] = M.ρ := by
    rw [covariance_eq_sub M.memLp_stdEpsX M.memLp_stdEpsY]
    have hmX : ∫ ω, M.stdEpsX ω ∂P = 0 := by
      rw [M.hasLaw_stdEpsX.integral_eq]
      exact integral_id_gaussianReal_std
    have hmY : ∫ ω, M.stdEpsY ω ∂P = 0 := by
      rw [M.hasLaw_stdEpsY.integral_eq]
      exact integral_id_gaussianReal_std
    rw [hmX, hmY, zero_mul, sub_zero]
    have hasm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.1 * p.2)
        (P.map (fun ω ↦ (M.stdEpsX ω, M.stdEpsY ω))) := by fun_prop
    change ∫ ω, (fun p : ℝ × ℝ ↦ p.1 * p.2) (M.stdEpsX ω, M.stdEpsY ω) ∂P = M.ρ
    rw [← integral_map (M.measurable_stdEpsX.prodMk M.measurable_stdEpsY).aemeasurable hasm,
      M.hasLaw_stdErr_pair.map_eq]
    exact integral_fst_mul_snd_bivariateStdGaussian M.ρ
  rw [hcov, hvarX, hvarY]
  simp

/-- Equivalence between error independence and $\rho = 0$ under GANM (Section 2.1):
$\epsilon_x \perp\!\!\!\perp \epsilon_y \iff \rho = 0$. -/
theorem err_indep_iff_rho_eq_zero : IndepFun M.epsX M.epsY P ↔ M.ρ = 0 := by
  constructor
  · intro hind
    have h0 := hind.pearsonCorr_eq_zero M.memLp_epsX M.memLp_epsY
    rwa [M.pearsonCorr_err] at h0
  · intro hρ
    have hlaw : HasLaw (fun ω ↦ (M.stdEpsX ω, M.stdEpsY ω))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) P := by
      have h := M.hasLaw_stdErr_pair
      rw [hρ, bivariateStdGaussian_zero] at h
      exact h
    have hindStd : IndepFun M.stdEpsX M.stdEpsY P :=
      (indepFun_iff_map_prod_eq_prod_map_map M.measurable_stdEpsX.aemeasurable
        M.measurable_stdEpsY.aemeasurable).mpr <| by
        rw [hlaw.map_eq, M.hasLaw_stdEpsX.map_eq, M.hasLaw_stdEpsY.map_eq]
    have hφ : Measurable (fun x : ℝ ↦ M.σx * x) := measurable_const.mul measurable_id
    have hψ : Measurable (fun y : ℝ ↦ M.σy * y) := measurable_const.mul measurable_id
    have heqX : M.epsX = (fun x : ℝ ↦ M.σx * x) ∘ M.stdEpsX :=
      funext fun ω ↦ (M.σx_mul_stdEpsX ω).symm
    have heqY : M.epsY = (fun y : ℝ ↦ M.σy * y) ∘ M.stdEpsY :=
      funext fun ω ↦ (M.σy_mul_stdEpsY ω).symm
    rw [heqX, heqY]
    exact hindStd.comp hφ hψ

private lemma condExp_indicator_joint_eq {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    P⟦(fun ω ↦ (M.X ω, M.Y ω)) ⁻¹' E | MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›⟧ =ᵐ[P]
      fun ω ↦ (P.map (fun ω' ↦ (M.epsX ω', M.epsY ω'))).real
        {p : ℝ × ℝ | (M.mx (M.Z ω) + p.1, M.my (M.Z ω) + p.2) ∈ E} := by
  have hmZ : MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵› ≤ ‹MeasurableSpace Ω› :=
    M.measurable_Z.comap_le
  have : SigmaFinite (P.trim hmZ) := inferInstance
  let με := P.map (fun ω' ↦ (M.epsX ω', M.epsY ω'))
  have : IsProbabilityMeasure με :=
    (Measure.isProbabilityMeasure_map_iff
      (M.measurable_epsX.prodMk M.measurable_epsY).aemeasurable).mpr inferInstance
  let g : 𝒵 → ℝ := fun z ↦ με.real {p : ℝ × ℝ | (M.mx z + p.1, M.my z + p.2) ∈ E}
  have hg_meas : Measurable g := by
    have hset : MeasurableSet {q : 𝒵 × ℝ × ℝ | (M.mx q.1 + q.2.1, M.my q.1 + q.2.2) ∈ E} := by
      have hφ : Measurable (fun q : 𝒵 × ℝ × ℝ ↦ (M.mx q.1 + q.2.1, M.my q.1 + q.2.2)) :=
        ((M.measurable_mx.comp measurable_fst).add (measurable_fst.comp measurable_snd)).prodMk
          ((M.measurable_my.comp measurable_fst).add (measurable_snd.comp measurable_snd))
      exact hφ hE
    have h1 := Measurable.lintegral_prod_right' (ν := με) (f := Set.indicator
      {q : 𝒵 × ℝ × ℝ | (M.mx q.1 + q.2.1, M.my q.1 + q.2.2) ∈ E}
      (1 : 𝒵 × ℝ × ℝ → ℝ≥0∞))
      (measurable_const.indicator hset)
    have heq : g = fun z ↦ (∫⁻ p, Set.indicator
        {q : 𝒵 × ℝ × ℝ | (M.mx q.1 + q.2.1, M.my q.1 + q.2.2) ∈ E}
        (1 : 𝒵 × ℝ × ℝ → ℝ≥0∞) (z, p) ∂με).toReal := by
      ext z
      simp only [g, measureReal_def]
      congr 1
      have hsec : MeasurableSet {p : ℝ × ℝ | (M.mx z + p.1, M.my z + p.2) ∈ E} :=
        ((measurable_const.add measurable_fst).prodMk
          (measurable_const.add measurable_snd)) hE
      have hind_sec : (fun p : ℝ × ℝ ↦ Set.indicator
          {q : 𝒵 × ℝ × ℝ | (M.mx q.1 + q.2.1, M.my q.1 + q.2.2) ∈ E}
          (1 : 𝒵 × ℝ × ℝ → ℝ≥0∞) (z, p)) =
          Set.indicator {p : ℝ × ℝ | (M.mx z + p.1, M.my z + p.2) ∈ E} 1 := by
        ext p
        by_cases hp : (M.mx z + p.1, M.my z + p.2) ∈ E <;> simp [hp]
      rw [hind_sec, lintegral_indicator hsec]
      simp
    rw [heq]
    exact h1.ennreal_toReal
  have hg_bdd : ∀ z, ‖g z‖ ≤ 1 := fun z ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hgZ_int : Integrable (fun ω ↦ g (M.Z ω)) P :=
    Integrable.of_bound (hg_meas.comp M.measurable_Z).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ hg_bdd (M.Z ω))
  have hind_int : Integrable (((fun ω ↦ (M.X ω, M.Y ω)) ⁻¹' E).indicator fun _ ↦ (1 : ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator ((M.measurable_X.prodMk M.measurable_Y) hE)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmZ hind_int
    (fun s _ _ ↦ hgZ_int.integrableOn) ?_
    (hg_meas.comp (comap_measurable M.Z)).aestronglyMeasurable).symm
  rintro _ ⟨A, hA, rfl⟩ _
  rw [← integral_indicator (M.measurable_Z hA),
    setIntegral_indicator ((M.measurable_X.prodMk M.measurable_Y) hE), Set.inter_comm]
  have hinter : ((fun ω ↦ (M.X ω, M.Y ω)) ⁻¹' E) ∩ (M.Z ⁻¹' A) =
      (fun ω ↦ ((M.epsX ω, M.epsY ω), M.Z ω)) ⁻¹'
        {q : (ℝ × ℝ) × 𝒵 | (M.mx q.2 + q.1.1, M.my q.2 + q.1.2) ∈ E ∧ q.2 ∈ A} := by
    ext ω
    simp [GANMModel.epsX, GANMModel.epsY]
  have hS : MeasurableSet
      {q : (ℝ × ℝ) × 𝒵 | (M.mx q.2 + q.1.1, M.my q.2 + q.1.2) ∈ E ∧ q.2 ∈ A} := by
    have hφ : Measurable (fun q : (ℝ × ℝ) × 𝒵 ↦ (M.mx q.2 + q.1.1, M.my q.2 + q.1.2)) :=
      ((M.measurable_mx.comp measurable_snd).add (measurable_fst.comp measurable_fst)).prodMk
        ((M.measurable_my.comp measurable_snd).add (measurable_snd.comp measurable_fst))
    exact (hφ hE).inter (measurable_snd hA)
  have hmap_indep : P.map (fun ω ↦ ((M.epsX ω, M.epsY ω), M.Z ω)) =
      με.prod (P.map M.Z) :=
    (indepFun_iff_map_prod_eq_prod_map_map
      (M.measurable_epsX.prodMk M.measurable_epsY).aemeasurable
      M.measurable_Z.aemeasurable).mp M.indep_err_Z
  rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, hinter,
    ← Measure.map_apply_of_aemeasurable
      ((M.measurable_epsX.prodMk M.measurable_epsY).prodMk M.measurable_Z).aemeasurable hS,
    hmap_indep]
  have hcomp_eq : (fun ω ↦ (M.Z ⁻¹' A).indicator (fun ω' ↦ g (M.Z ω')) ω) =
      fun ω ↦ A.indicator g (M.Z ω) := by
    ext ω; by_cases hω : M.Z ω ∈ A <;> simp [hω]
  rw [hcomp_eq, ← integral_map M.measurable_Z.aemeasurable
    ((hg_meas.indicator hA).aestronglyMeasurable), integral_indicator hA]
  rw [Measure.prod_apply_symm hS,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ measureReal_nonneg)
      hg_meas.aestronglyMeasurable.restrict]
  congr 1
  rw [← lintegral_indicator hA]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : z ∈ A
  · have hpre : (fun p : ℝ × ℝ ↦ (p, z)) ⁻¹'
        {q : (ℝ × ℝ) × 𝒵 | (M.mx q.2 + q.1.1, M.my q.2 + q.1.2) ∈ E ∧ q.2 ∈ A} =
        {p : ℝ × ℝ | (M.mx z + p.1, M.my z + p.2) ∈ E} := by ext p; simp [hz]
    rw [Set.indicator_of_mem hz, hpre, MeasureTheory.ofReal_measureReal]
  · have hpre : (fun p : ℝ × ℝ ↦ (p, z)) ⁻¹'
        {q : (ℝ × ℝ) × 𝒵 | (M.mx q.2 + q.1.1, M.my q.2 + q.1.2) ∈ E ∧ q.2 ∈ A} = ∅ := by
      ext p; simp [hz]
    rw [Set.indicator_of_notMem hz, hpre, measure_empty]

/-- Equivalence between conditional independence $X \perp\!\!\!\perp Y \mid \mathbf{Z}$ and
unconditional error independence $\epsilon_x \perp\!\!\!\perp \epsilon_y$ under GANM
(Section 2.1, equation \eqref{eq:h0-ci}). -/
theorem condIndep_iff_err_indep [StandardBorelSpace Ω] :
    CondIndepFun (MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›) M.measurable_Z.comap_le
      M.X M.Y P ↔ IndepFun M.epsX M.epsY P := by
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul M.measurable_X M.measurable_Y]
  let με := P.map (fun ω' ↦ (M.epsX ω', M.epsY ω'))
  have : IsProbabilityMeasure με :=
    (Measure.isProbabilityMeasure_map_iff
      (M.measurable_epsX.prodMk M.measurable_epsY).aemeasurable).mpr inferInstance
  have h_one (B₁ B₂ : Set ℝ) (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) :
      P⟦M.X ⁻¹' B₁ ∩ M.Y ⁻¹' B₂ | MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›⟧ =ᵐ[P]
        fun ω ↦ με.real {p : ℝ × ℝ | M.mx (M.Z ω) + p.1 ∈ B₁ ∧ M.my (M.Z ω) + p.2 ∈ B₂} := by
    have hpre : M.X ⁻¹' B₁ ∩ M.Y ⁻¹' B₂ = (fun ω ↦ (M.X ω, M.Y ω)) ⁻¹' (B₁ ×ˢ B₂) := rfl
    rw [hpre]
    exact M.condExp_indicator_joint_eq (hB₁.prod hB₂)
  have h_left (B₁ : Set ℝ) (hB₁ : MeasurableSet B₁) :
      P⟦M.X ⁻¹' B₁ | MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›⟧ =ᵐ[P] fun ω ↦
        P.real (M.epsX ⁻¹' {u : ℝ | M.mx (M.Z ω) + u ∈ B₁}) := by
    have h1 := h_one B₁ Set.univ hB₁ MeasurableSet.univ
    rw [Set.preimage_univ, Set.inter_univ] at h1
    filter_upwards [h1] with ω hω
    rw [hω]
    simp only [με, measureReal_def, Set.mem_univ, and_true]
    have hS1 : MeasurableSet {p : ℝ × ℝ | M.mx (M.Z ω) + p.1 ∈ B₁} :=
      (measurable_const.add measurable_fst) hB₁
    rw [Measure.map_apply (M.measurable_epsX.prodMk M.measurable_epsY) hS1]
    rfl
  have h_right (B₂ : Set ℝ) (hB₂ : MeasurableSet B₂) :
      P⟦M.Y ⁻¹' B₂ | MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›⟧ =ᵐ[P] fun ω ↦
        P.real (M.epsY ⁻¹' {v : ℝ | M.my (M.Z ω) + v ∈ B₂}) := by
    have h2 := h_one Set.univ B₂ MeasurableSet.univ hB₂
    rw [Set.preimage_univ, Set.univ_inter] at h2
    filter_upwards [h2] with ω hω
    rw [hω]
    simp only [με, measureReal_def, Set.mem_univ, true_and]
    have hS2 : MeasurableSet {p : ℝ × ℝ | M.my (M.Z ω) + p.2 ∈ B₂} :=
      (measurable_const.add measurable_snd) hB₂
    rw [Measure.map_apply (M.measurable_epsX.prodMk M.measurable_epsY) hS2]
    rfl
  constructor
  · intro hci
    have hae_rat : ∀ᵐ ω ∂P, ∀ (q₁ q₂ : ℚ),
        P.real (M.epsX ⁻¹' Set.Iic ((q₁ : ℝ) - M.mx (M.Z ω)) ∩
          M.epsY ⁻¹' Set.Iic ((q₂ : ℝ) - M.my (M.Z ω))) =
        P.real (M.epsX ⁻¹' Set.Iic ((q₁ : ℝ) - M.mx (M.Z ω))) *
          P.real (M.epsY ⁻¹' Set.Iic ((q₂ : ℝ) - M.my (M.Z ω))) := by
      rw [ae_all_iff]; intro q₁; rw [ae_all_iff]; intro q₂
      filter_upwards [hci (Set.Iic (q₁ : ℝ)) (Set.Iic (q₂ : ℝ)) measurableSet_Iic measurableSet_Iic,
        h_one (Set.Iic (q₁ : ℝ)) (Set.Iic (q₂ : ℝ)) measurableSet_Iic measurableSet_Iic,
        h_left (Set.Iic (q₁ : ℝ)) measurableSet_Iic,
        h_right (Set.Iic (q₂ : ℝ)) measurableSet_Iic] with ω h1 h2 h3 h4
      have hset1 : {u : ℝ | M.mx (M.Z ω) + u ∈ Set.Iic (q₁ : ℝ)} =
          Set.Iic ((q₁ : ℝ) - M.mx (M.Z ω)) := by ext u; simp [le_sub_iff_add_le']
      have hset2 : {v : ℝ | M.my (M.Z ω) + v ∈ Set.Iic (q₂ : ℝ)} =
          Set.Iic ((q₂ : ℝ) - M.my (M.Z ω)) := by ext v; simp [le_sub_iff_add_le']
      have hmap : με.real {p : ℝ × ℝ | M.mx (M.Z ω) + p.1 ∈ Set.Iic (q₁ : ℝ) ∧
          M.my (M.Z ω) + p.2 ∈ Set.Iic (q₂ : ℝ)} =
          P.real (M.epsX ⁻¹' Set.Iic ((q₁ : ℝ) - M.mx (M.Z ω)) ∩
            M.epsY ⁻¹' Set.Iic ((q₂ : ℝ) - M.my (M.Z ω))) := by
        simp only [με, measureReal_def]
        have hS12 : MeasurableSet {p : ℝ × ℝ | M.mx (M.Z ω) + p.1 ∈ Set.Iic (q₁ : ℝ) ∧
            M.my (M.Z ω) + p.2 ∈ Set.Iic (q₂ : ℝ)} :=
          ((measurable_const.add measurable_fst) measurableSet_Iic).inter
            ((measurable_const.add measurable_snd) measurableSet_Iic)
        rw [Measure.map_apply (M.measurable_epsX.prodMk M.measurable_epsY) hS12]
        congr 2; ext ω'; simp [le_sub_iff_add_le']
      rw [← hmap, ← h2, h1, h3, h4, hset1, hset2]
    obtain ⟨ω₀, hω₀⟩ := hae_rat.exists
    refine IndepSets.indep (M.measurable_epsX.comap_le) (M.measurable_epsY.comap_le)
      (isPiSystem_Iic.comap M.epsX) (isPiSystem_Iic.comap M.epsY)
      (by
        change MeasurableSpace.comap M.epsX (borel ℝ) = _
        rw [borel_eq_generateFrom_Iic, MeasurableSpace.comap_generateFrom]; rfl)
      (by
        change MeasurableSpace.comap M.epsY (borel ℝ) = _
        rw [borel_eq_generateFrom_Iic, MeasurableSpace.comap_generateFrom]; rfl) ?_
    rintro _ _ ⟨_, ⟨t₁, rfl⟩, rfl⟩ ⟨_, ⟨t₂, rfl⟩, rfl⟩
    have happrox (c t : ℝ) : ∃ r : ℕ → ℝ, (∀ n, ∃ q : ℚ, r n = (q : ℝ) - c) ∧
        Antitone r ∧ (⋂ n : ℕ, Set.Iic (r n)) = Set.Iic t := by
      have hex : ∀ n : ℕ, ∃ q : ℚ, t + c < (q : ℝ) ∧ (q : ℝ) < t + c + 1 / ((n : ℝ) + 1) :=
        fun n ↦ exists_rat_btwn (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      choose q hq1 hq2 using hex
      let r : ℕ → ℝ := Nat.rec ((q 0 : ℝ) - c) (fun n acc ↦ min acc ((q (n + 1) : ℝ) - c))
      have hr_rat : ∀ n, ∃ q' : ℚ, r n = (q' : ℝ) - c := by
        intro n; induction n with
        | zero => exact ⟨q 0, rfl⟩
        | succ n ih =>
          rcases ih with ⟨q', hq'⟩; dsimp only [r]
          rcases le_total (r n) ((q (n + 1) : ℝ) - c) with hle | hle
          · rw [min_eq_left hle]; exact ⟨q', hq'⟩
          · rw [min_eq_right hle]; exact ⟨q (n + 1), rfl⟩
      have hr_anti : Antitone r := antitone_nat_of_succ_le fun n ↦ min_le_left _ _
      have hr_gt : ∀ n, t < r n := by
        intro n; induction n with
        | zero => change t < (q 0 : ℝ) - c; linarith [hq1 0]
        | succ n ih =>
          change t < min (r n) ((q (n + 1) : ℝ) - c)
          exact lt_min ih (by linarith [hq1 (n + 1)])
      have hr_le : ∀ n, r n ≤ (q n : ℝ) - c := by
        intro n; cases n with | zero => exact le_rfl | succ n => exact min_le_right _ _
      have hinter_eq : (⋂ n : ℕ, Set.Iic (r n)) = Set.Iic t := by
        ext x; simp only [Set.mem_iInter, Set.mem_Iic]
        constructor
        · intro hx; by_contra hxt; push Not at hxt
          obtain ⟨n, hn⟩ := exists_nat_gt (1 / (x - t))
          have h1 : 1 / ((n : ℝ) + 1) < x - t := by
            rw [div_lt_iff₀ (by positivity)]
            have hpos : 0 < x - t := sub_pos.mpr hxt
            have h2 := (div_lt_iff₀ hpos).mp hn
            nlinarith
          have hxn := hx n; have hrn := hr_le n; linarith [hq2 n]
        · intro hxt n; exact hxt.trans (hr_gt n).le
      exact ⟨r, hr_rat, hr_anti, hinter_eq⟩
    obtain ⟨r₁, hr₁_rat, hr₁_anti, hr₁_inter⟩ := happrox (M.mx (M.Z ω₀)) t₁
    obtain ⟨r₂, hr₂_rat, hr₂_anti, hr₂_inter⟩ := happrox (M.my (M.Z ω₀)) t₂
    have h_lim_L : Tendsto (fun n : ℕ ↦ P.real (M.epsX ⁻¹' Set.Iic (r₁ n) ∩
        M.epsY ⁻¹' Set.Iic (r₂ n))) atTop
        (𝓝 (P.real (M.epsX ⁻¹' Set.Iic t₁ ∩ M.epsY ⁻¹' Set.Iic t₂))) := by
      have h_eq : (M.epsX ⁻¹' Set.Iic t₁ ∩ M.epsY ⁻¹' Set.Iic t₂) =
          ⋂ n : ℕ, (M.epsX ⁻¹' Set.Iic (r₁ n) ∩ M.epsY ⁻¹' Set.Iic (r₂ n)) := by
        rw [← hr₁_inter, ← hr₂_inter, Set.preimage_iInter, Set.preimage_iInter,
          Set.iInter_inter_distrib]
      have ht := tendsto_measure_iInter_atTop
        (fun n ↦ ((M.measurable_epsX measurableSet_Iic).inter
          (M.measurable_epsY measurableSet_Iic)).nullMeasurableSet)
        (fun i j hij ↦ Set.inter_subset_inter
          (Set.preimage_mono (Set.Iic_subset_Iic.mpr (hr₁_anti hij)))
          (Set.preimage_mono (Set.Iic_subset_Iic.mpr (hr₂_anti hij))))
        ⟨0, measure_ne_top P _⟩
      rw [← h_eq] at ht
      exact (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp ht
    have h_lim_X : Tendsto (fun n : ℕ ↦ P.real (M.epsX ⁻¹' Set.Iic (r₁ n))) atTop
        (𝓝 (P.real (M.epsX ⁻¹' Set.Iic t₁))) := by
      have ht := tendsto_measure_iInter_atTop
        (fun n ↦ (M.measurable_epsX measurableSet_Iic).nullMeasurableSet)
        (fun i j hij ↦ Set.preimage_mono (Set.Iic_subset_Iic.mpr (hr₁_anti hij)))
        ⟨0, measure_ne_top P _⟩
      rw [← Set.preimage_iInter, hr₁_inter] at ht
      exact (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp ht
    have h_lim_Y : Tendsto (fun n : ℕ ↦ P.real (M.epsY ⁻¹' Set.Iic (r₂ n))) atTop
        (𝓝 (P.real (M.epsY ⁻¹' Set.Iic t₂))) := by
      have ht := tendsto_measure_iInter_atTop
        (fun n ↦ (M.measurable_epsY measurableSet_Iic).nullMeasurableSet)
        (fun i j hij ↦ Set.preimage_mono (Set.Iic_subset_Iic.mpr (hr₂_anti hij)))
        ⟨0, measure_ne_top P _⟩
      rw [← Set.preimage_iInter, hr₂_inter] at ht
      exact (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp ht
    have h_eq_seq : ∀ n : ℕ, P.real (M.epsX ⁻¹' Set.Iic (r₁ n) ∩ M.epsY ⁻¹' Set.Iic (r₂ n)) =
        P.real (M.epsX ⁻¹' Set.Iic (r₁ n)) * P.real (M.epsY ⁻¹' Set.Iic (r₂ n)) := by
      intro n; obtain ⟨q₁, hq₁⟩ := hr₁_rat n; obtain ⟨q₂, hq₂⟩ := hr₂_rat n
      rw [hq₁, hq₂]; exact hω₀ q₁ q₂
    have h_lim_prod : Tendsto
        (fun n : ℕ ↦ P.real (M.epsX ⁻¹' Set.Iic (r₁ n)) * P.real (M.epsY ⁻¹' Set.Iic (r₂ n)))
        atTop (𝓝 (P.real (M.epsX ⁻¹' Set.Iic t₁ ∩ M.epsY ⁻¹' Set.Iic t₂))) :=
      h_lim_L.congr h_eq_seq
    have hreal_eq : P.real (M.epsX ⁻¹' Set.Iic t₁ ∩ M.epsY ⁻¹' Set.Iic t₂) =
        P.real (M.epsX ⁻¹' Set.Iic t₁) * P.real (M.epsY ⁻¹' Set.Iic t₂) :=
      tendsto_nhds_unique h_lim_prod (h_lim_X.mul h_lim_Y)
    simp only [measureReal_def, ← ENNReal.toReal_mul] at hreal_eq
    refine ae_of_all _ fun _ ↦ ?_
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _)
      (ENNReal.mul_ne_top (measure_ne_top P _) (measure_ne_top P _))).mp hreal_eq
  · intro hind B₁ B₂ hB₁ hB₂
    have hind_meas := indepFun_iff_measure_inter_preimage_eq_mul.mp hind
    filter_upwards [h_one B₁ B₂ hB₁ hB₂, h_left B₁ hB₁, h_right B₂ hB₂] with ω h1 h2 h3
    rw [h1, h2, h3]
    have hS₁ : MeasurableSet {u : ℝ | M.mx (M.Z ω) + u ∈ B₁} :=
      (measurable_const.add measurable_id) hB₁
    have hS₂ : MeasurableSet {v : ℝ | M.my (M.Z ω) + v ∈ B₂} :=
      (measurable_const.add measurable_id) hB₂
    have hmap : με.real {p : ℝ × ℝ | M.mx (M.Z ω) + p.1 ∈ B₁ ∧ M.my (M.Z ω) + p.2 ∈ B₂} =
        P.real (M.epsX ⁻¹' {u : ℝ | M.mx (M.Z ω) + u ∈ B₁} ∩
          M.epsY ⁻¹' {v : ℝ | M.my (M.Z ω) + v ∈ B₂}) := by
      simp only [με, measureReal_def]
      have hprod : {p : ℝ × ℝ | M.mx (M.Z ω) + p.1 ∈ B₁ ∧ M.my (M.Z ω) + p.2 ∈ B₂} =
          {u : ℝ | M.mx (M.Z ω) + u ∈ B₁} ×ˢ {v : ℝ | M.my (M.Z ω) + v ∈ B₂} := rfl
      rw [hprod, Measure.map_apply (M.measurable_epsX.prodMk M.measurable_epsY) (hS₁.prod hS₂)]
      rfl
    rw [hmap]
    simp only [measureReal_def, ← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal (hind_meas _ _ hS₁ hS₂)

/-- Main conditional independence characterization under GANM (Section 2.1, equations
\eqref{eq:h0-ci} and \eqref{eq:hypothesis}):
$X \perp\!\!\!\perp Y \mid \mathbf{Z} \iff \rho = 0$. -/
theorem condIndep_iff_corr_eq_zero [StandardBorelSpace Ω] :
    CondIndepFun (MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›) M.measurable_Z.comap_le
      M.X M.Y P ↔ M.ρ = 0 :=
  M.condIndep_iff_err_indep.trans M.err_indep_iff_rho_eq_zero

/-- Conditional expectation of any integrable function of the standardized errors given $\mathbf{Z}$
is a.s. constant and equal to its expectation under `bivariateStdGaussian M.ρ`. -/
theorem condExp_comp_stdErr_ae_eq {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hg_int : Integrable g (bivariateStdGaussian M.ρ)) :
    P[fun ω ↦ g (M.stdEpsX ω, M.stdEpsY ω) | MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›] =ᵐ[P]
      fun _ ↦ ∫ p : ℝ × ℝ, g p ∂(bivariateStdGaussian M.ρ) := by
  have hmZ : MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵› ≤ ‹MeasurableSpace Ω› :=
    M.measurable_Z.comap_le
  have : SigmaFinite (P.trim hmZ) := inferInstance
  have hcomp_int : Integrable (fun ω ↦ g (M.stdEpsX ω, M.stdEpsY ω)) P :=
    M.hasLaw_stdErr_pair.integrable_comp hg_int
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmZ hcomp_int
    (fun s _ _ ↦ (integrable_const _).integrableOn) ?_
    aestronglyMeasurable_const).symm
  rintro _ ⟨A, hA, rfl⟩ _
  rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hind := M.indepFun_stdErr_Z
  have hmap : P.map (fun ω ↦ ((M.stdEpsX ω, M.stdEpsY ω), M.Z ω)) =
      (bivariateStdGaussian M.ρ).prod (P.map M.Z) := by
    have hprod := (indepFun_iff_map_prod_eq_prod_map_map
      (M.measurable_stdEpsX.prodMk M.measurable_stdEpsY).aemeasurable
      M.measurable_Z.aemeasurable).mp hind
    rw [hprod, M.hasLaw_stdErr_pair.map_eq]
  rw [← integral_indicator (M.measurable_Z hA)]
  have heq : (fun ω ↦ (M.Z ⁻¹' A).indicator (fun ω' ↦ g (M.stdEpsX ω', M.stdEpsY ω')) ω) =
      fun ω ↦ g ((M.stdEpsX ω, M.stdEpsY ω), M.Z ω).1 *
        A.indicator (fun _ ↦ (1 : ℝ)) ((M.stdEpsX ω, M.stdEpsY ω), M.Z ω).2 := by
    ext ω; by_cases hω : M.Z ω ∈ A <;> simp [hω]
  have hmeas_prod : Measurable (fun q : (ℝ × ℝ) × 𝒵 ↦ g q.1 * A.indicator (fun _ ↦ (1 : ℝ)) q.2) :=
    (hg.comp measurable_fst).mul ((measurable_const.indicator hA).comp measurable_snd)
  rw [heq, ← integral_map
    ((M.measurable_stdEpsX.prodMk M.measurable_stdEpsY).prodMk M.measurable_Z).aemeasurable
    hmeas_prod.aestronglyMeasurable,
    hmap, integral_prod_mul, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  simp only [measureReal_def, Measure.map_apply M.measurable_Z hA]

/-- Conditional expectation decoupling for products
$g(\tilde\epsilon_x, \tilde\epsilon_y) h(\mathbf{Z})$ given $\mathbf{Z}$. -/
theorem condExp_comp_stdErr_mul_comp_Z_ae_eq {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hg_int : Integrable g (bivariateStdGaussian M.ρ)) {h : 𝒵 → ℝ} (hh : Measurable h)
    (hh_int : Integrable (fun ω ↦ h (M.Z ω)) P) :
    P[fun ω ↦ g (M.stdEpsX ω, M.stdEpsY ω) * h (M.Z ω) |
        MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›] =ᵐ[P]
      fun ω ↦ (∫ p : ℝ × ℝ, g p ∂(bivariateStdGaussian M.ρ)) * h (M.Z ω) := by
  have hh_mZ : StronglyMeasurable[MeasurableSpace.comap M.Z ‹MeasurableSpace 𝒵›]
      (fun ω ↦ h (M.Z ω)) :=
    hh.stronglyMeasurable.comp_measurable (comap_measurable M.Z)
  have hg_comp_int : Integrable (fun ω ↦ g (M.stdEpsX ω, M.stdEpsY ω)) P :=
    M.hasLaw_stdErr_pair.integrable_comp hg_int
  have hind' : IndepFun (fun ω ↦ h (M.Z ω)) (fun ω ↦ g (M.stdEpsX ω, M.stdEpsY ω)) P :=
    (M.indepFun_stdErr_Z.comp hg hh).symm
  have hprod_int : Integrable ((fun ω ↦ h (M.Z ω)) * (fun ω ↦ g (M.stdEpsX ω, M.stdEpsY ω))) P :=
    IndepFun.integrable_mul hind' hh_int hg_comp_int
  have hpull := condExp_mul_of_stronglyMeasurable_left hh_mZ hprod_int hg_comp_int
  have hcomm : (fun ω ↦ g (M.stdEpsX ω, M.stdEpsY ω) * h (M.Z ω)) =
      (fun ω ↦ h (M.Z ω)) * (fun ω ↦ g (M.stdEpsX ω, M.stdEpsY ω)) := by
    ext ω; simp [mul_comm]
  rw [hcomm]
  filter_upwards [hpull, M.condExp_comp_stdErr_ae_eq hg hg_int] with ω h1 h2
  rw [h1, Pi.mul_apply, h2, mul_comm]

/-- Unconditional expectation factorization
$E[g(\tilde\epsilon_x, \tilde\epsilon_y) h(\mathbf{Z})] = E[g] E[h(\mathbf{Z})]$. -/
theorem integral_comp_stdErr_mul_comp_Z {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    {h : 𝒵 → ℝ} (hh : Measurable h) :
    ∫ ω, g (M.stdEpsX ω, M.stdEpsY ω) * h (M.Z ω) ∂P =
      (∫ p : ℝ × ℝ, g p ∂(bivariateStdGaussian M.ρ)) * ∫ ω, h (M.Z ω) ∂P := by
  have hind : IndepFun (fun ω ↦ g (M.stdEpsX ω, M.stdEpsY ω)) (fun ω ↦ h (M.Z ω)) P :=
    M.indepFun_stdErr_Z.comp hg hh
  rw [IndepFun.integral_fun_mul_eq_mul_integral hind
      (hg.comp (M.measurable_stdEpsX.prodMk M.measurable_stdEpsY)).aestronglyMeasurable
      (hh.comp M.measurable_Z).aestronglyMeasurable]
  change (∫ ω, (g ∘ fun ω' ↦ (M.stdEpsX ω', M.stdEpsY ω')) ω ∂P) * ∫ ω, h (M.Z ω) ∂P = _
  rw [M.hasLaw_stdErr_pair.integral_comp hg.aestronglyMeasurable]

end GANMModel

end ConditionalIndependence

section LikelihoodAndScores

variable {𝒵 : Type*}

/-- Joint likelihood density $f(x, y, \mathbf{z})$ of equation \eqref{eq:likelihood}:
$$f(x, y, \mathbf{z}) = \frac{1}{2\pi\sigma_x\sigma_y\sqrt{1-\rho^2}}
\exp\!\left\{-\frac{1}{2(1-\rho^2)}\left(\frac{\epsilon_x^2}{\sigma_x^2}
- 2\rho\frac{\epsilon_x\epsilon_y}{\sigma_x\sigma_y}
+ \frac{\epsilon_y^2}{\sigma_y^2}\right)\right\} f_{\mathbf{Z}}(\mathbf{z}).$$ -/
@[expose] noncomputable def ganmDensity (ρ σx σy : ℝ) (mx my fZ : 𝒵 → ℝ)
    (x y : ℝ) (z : 𝒵) : ℝ :=
  (2 * Real.pi * σx * σy * Real.sqrt (1 - ρ ^ 2))⁻¹ *
    Real.exp (-(2 * (1 - ρ ^ 2))⁻¹ *
      ((x - mx z) ^ 2 / σx ^ 2 - 2 * ρ * ((x - mx z) * (y - my z)) / (σx * σy) +
        (y - my z) ^ 2 / σy ^ 2)) *
    fZ z

/-- Exact log-likelihood $\log f(x, y, \mathbf{z})$ under \eqref{eq:likelihood}. -/
@[expose] noncomputable def ganmLogLikelihood (ρ σx σy : ℝ) (mx my fZ : 𝒵 → ℝ)
    (x y : ℝ) (z : 𝒵) : ℝ :=
  -Real.log (2 * Real.pi) - Real.log σx - Real.log σy - (2 : ℝ)⁻¹ * Real.log (1 - ρ ^ 2) -
    (2 * (1 - ρ ^ 2))⁻¹ *
      ((x - mx z) ^ 2 / σx ^ 2 - 2 * ρ * ((x - mx z) * (y - my z)) / (σx * σy) +
        (y - my z) ^ 2 / σy ^ 2) +
    Real.log (fZ z)

/-- Identity $\log f(x, y, \mathbf{z}) = \text{ganmLogLikelihood}$ for $\sigma_x, \sigma_y > 0$,
$\rho \in (-1, 1)$, and $f_{\mathbf{Z}}(\mathbf{z}) > 0$. -/
theorem ganmLogLikelihood_eq_log_ganmDensity {ρ σx σy : ℝ} {mx my fZ : 𝒵 → ℝ}
    {x y : ℝ} {z : 𝒵} (hσx : 0 < σx) (hσy : 0 < σy) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (hfZ : 0 < fZ z) :
    Real.log (ganmDensity ρ σx σy mx my fZ x y z) =
      ganmLogLikelihood ρ σx σy mx my fZ x y z := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by
    have := hρ.1; have := hρ.2; nlinarith
  have hsqrt : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr h1ρ
  have hpi : 0 < 2 * Real.pi := by positivity
  have hprod : 0 < 2 * Real.pi * σx * σy * Real.sqrt (1 - ρ ^ 2) := by positivity
  have hpos1 : 0 < (2 * Real.pi * σx * σy * Real.sqrt (1 - ρ ^ 2))⁻¹ *
      Real.exp (-(2 * (1 - ρ ^ 2))⁻¹ *
        ((x - mx z) ^ 2 / σx ^ 2 - 2 * ρ * ((x - mx z) * (y - my z)) / (σx * σy) +
          (y - my z) ^ 2 / σy ^ 2)) :=
    mul_pos (inv_pos.mpr hprod) (Real.exp_pos _)
  simp only [ganmDensity, ganmLogLikelihood]
  rw [Real.log_mul hpos1.ne' hfZ.ne',
    Real.log_mul (inv_ne_zero hprod.ne') (Real.exp_ne_zero _),
    Real.log_inv, Real.log_exp,
    Real.log_mul (by positivity) hsqrt.ne',
    Real.log_mul (by positivity) hσy.ne',
    Real.log_mul hpi.ne' hσx.ne',
    Real.log_sqrt h1ρ.le]
  ring

/-- Score function $S_\rho(x, y, \mathbf{z}) = \partial_\rho \log f(x, y, \mathbf{z})$
(Section S.1, proof of Proposition 3). -/
@[expose] noncomputable def scoreRho (ρ σx σy : ℝ) (mx my : 𝒵 → ℝ)
    (x y : ℝ) (z : 𝒵) : ℝ :=
  ρ / (1 - ρ ^ 2) -
    ρ / (1 - ρ ^ 2) ^ 2 *
      (((x - mx z) / σx) ^ 2 - 2 * ρ * ((x - mx z) / σx) * ((y - my z) / σy) +
        ((y - my z) / σy) ^ 2) +
    (1 - ρ ^ 2)⁻¹ * (((x - mx z) / σx) * ((y - my z) / σy))

/-- Score function $S_{\sigma_x}(x, y, \mathbf{z}) = \partial_{\sigma_x} \log f(x, y, \mathbf{z})$
(equation \eqref{eq:likelihood} and Proposition 1). -/
@[expose] noncomputable def scoreSigmaX (ρ σx σy : ℝ) (mx my : 𝒵 → ℝ)
    (x y : ℝ) (z : 𝒵) : ℝ :=
  -σx⁻¹ + (1 - ρ ^ 2)⁻¹ * ((x - mx z) ^ 2 / σx ^ 3) -
    ρ / (1 - ρ ^ 2) * ((x - mx z) * (y - my z) / (σx ^ 2 * σy))

/-- Score function $S_{\sigma_y}(x, y, \mathbf{z}) = \partial_{\sigma_y} \log f(x, y, \mathbf{z})$
(equation \eqref{eq:likelihood} and Proposition 1). -/
@[expose] noncomputable def scoreSigmaY (ρ σx σy : ℝ) (mx my : 𝒵 → ℝ)
    (x y : ℝ) (z : 𝒵) : ℝ :=
  -σy⁻¹ + (1 - ρ ^ 2)⁻¹ * ((y - my z) ^ 2 / σy ^ 3) -
    ρ / (1 - ρ ^ 2) * ((x - mx z) * (y - my z) / (σx * σy ^ 2))

/-- Directional score for $m_x$ along $B_1(\mathbf{z})$ (Proposition 1):
$\left.\frac{\partial}{\partial \gamma}\right|_{\gamma=0}
\log f(x, y, \mathbf{z}; m_x + \gamma B_1)$. -/
@[expose] noncomputable def scoreMxDir (ρ σx σy : ℝ) (mx my B1 : 𝒵 → ℝ)
    (x y : ℝ) (z : 𝒵) : ℝ :=
  (1 - ρ ^ 2)⁻¹ * ((x - mx z) / σx ^ 2 - ρ * ((y - my z) / (σx * σy))) * B1 z

/-- Directional score for $m_y$ along $B_2(\mathbf{z})$ (Proposition 1):
$\left.\frac{\partial}{\partial \gamma}\right|_{\gamma=0}
\log f(x, y, \mathbf{z}; m_y + \gamma B_2)$. -/
@[expose] noncomputable def scoreMyDir (ρ σx σy : ℝ) (mx my B2 : 𝒵 → ℝ)
    (x y : ℝ) (z : 𝒵) : ℝ :=
  (1 - ρ ^ 2)⁻¹ * ((y - my z) / σy ^ 2 - ρ * ((x - mx z) / (σx * σy))) * B2 z

/-- Directional score for $f_{\mathbf{Z}}$ along $a(\mathbf{z})$ (Proposition 1):
$\left.\frac{\partial}{\partial \gamma}\right|_{\gamma=0}
\log f(x, y, \mathbf{z}; f_{\mathbf{Z}}(1 + \gamma a))$. -/
@[expose] def scoreFZDir (a : 𝒵 → ℝ) (z : 𝒵) : ℝ := a z

/-- Derivative of log-likelihood with respect to $\rho$ equals `scoreRho`. -/
theorem hasDerivAt_ganmLogLikelihood_rho {ρ σx σy : ℝ} {mx my fZ : 𝒵 → ℝ}
    {x y : ℝ} {z : 𝒵} (hσx : σx ≠ 0) (hσy : σy ≠ 0) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun r : ℝ ↦ ganmLogLikelihood r σx σy mx my fZ x y z)
      (scoreRho ρ σx σy mx my x y z) ρ := by
  have h1ρ : 1 - ρ ^ 2 ≠ 0 := by
    have := hρ.1; have := hρ.2; nlinarith
  let εx := x - mx z
  let εy := y - my z
  have h_one_sub : HasDerivAt (fun r : ℝ ↦ 1 - r ^ 2) (0 - 2 * ρ ^ 1) ρ :=
    (hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_pow 2 ρ)
  have h_log : HasDerivAt (fun r : ℝ ↦ (2 : ℝ)⁻¹ * Real.log (1 - r ^ 2))
      ((2 : ℝ)⁻¹ * ((0 - 2 * ρ ^ 1) / (1 - ρ ^ 2))) ρ :=
    (h_one_sub.log h1ρ).const_mul _
  have h_inv : HasDerivAt (fun r : ℝ ↦ (2 * (1 - r ^ 2))⁻¹)
      (-(2 * (0 - 2 * ρ ^ 1)) / (2 * (1 - ρ ^ 2)) ^ 2) ρ :=
    (h_one_sub.const_mul 2).inv (mul_ne_zero two_ne_zero h1ρ)
  have h_quad : HasDerivAt
      (fun r : ℝ ↦ εx ^ 2 / σx ^ 2 - 2 * r * (εx * εy) / (σx * σy) + εy ^ 2 / σy ^ 2)
      (0 - 2 * 1 * (εx * εy) / (σx * σy) + 0) ρ := by
    have hmid : HasDerivAt (fun r : ℝ ↦ 2 * r * (εx * εy) / (σx * σy))
        (2 * 1 * (εx * εy) / (σx * σy)) ρ :=
      (((hasDerivAt_id ρ).const_mul 2).mul_const _).div_const _
    exact ((hasDerivAt_const ρ (εx ^ 2 / σx ^ 2)).sub hmid).add
      (hasDerivAt_const ρ (εy ^ 2 / σy ^ 2))
  have h_prod := h_inv.mul h_quad
  have h_tot := (((hasDerivAt_const ρ (-Real.log (2 * Real.pi) - Real.log σx - Real.log σy)).sub
    h_log).sub h_prod).add (hasDerivAt_const ρ (Real.log (fZ z)))
  refine (h_tot.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
  · simp [ganmLogLikelihood, εx, εy]
  · dsimp only [scoreRho, εx, εy]
    field_simp [h1ρ, hσx, hσy]
    ring

/-- Derivative of log-likelihood with respect to $\sigma_x$ equals `scoreSigmaX`. -/
theorem hasDerivAt_ganmLogLikelihood_sigmaX {ρ σx σy : ℝ} {mx my fZ : 𝒵 → ℝ}
    {x y : ℝ} {z : 𝒵} (hσx : σx ≠ 0) (hσy : σy ≠ 0) (h1ρ : 1 - ρ ^ 2 ≠ 0) :
    HasDerivAt (fun sx : ℝ ↦ ganmLogLikelihood ρ sx σy mx my fZ x y z)
      (scoreSigmaX ρ σx σy mx my x y z) σx := by
  let εx := x - mx z
  let εy := y - my z
  have hlog : HasDerivAt (fun sx : ℝ ↦ Real.log sx) σx⁻¹ σx := Real.hasDerivAt_log hσx
  have h1 : HasDerivAt (fun sx : ℝ ↦ εx ^ 2 / sx ^ 2)
      ((0 * σx ^ 2 - εx ^ 2 * (2 * σx ^ 1)) / (σx ^ 2) ^ 2) σx :=
    (hasDerivAt_const σx (εx ^ 2)).div (hasDerivAt_pow 2 σx) (pow_ne_zero 2 hσx)
  have h2 : HasDerivAt (fun sx : ℝ ↦ 2 * ρ * (εx * εy) / (sx * σy))
      ((0 * (σx * σy) - 2 * ρ * (εx * εy) * (1 * σy)) / (σx * σy) ^ 2) σx :=
    (hasDerivAt_const σx (2 * ρ * (εx * εy))).div
      ((hasDerivAt_id σx).mul_const σy) (mul_ne_zero hσx hσy)
  have hquad := (h1.sub h2).add (hasDerivAt_const σx (εy ^ 2 / σy ^ 2))
  have htot := (((((hasDerivAt_const σx (-Real.log (2 * Real.pi))).sub hlog).sub
    (hasDerivAt_const σx (Real.log σy))).sub
    (hasDerivAt_const σx ((2 : ℝ)⁻¹ * Real.log (1 - ρ ^ 2)))).sub
    (hquad.const_mul ((2 * (1 - ρ ^ 2))⁻¹))).add (hasDerivAt_const σx (Real.log (fZ z)))
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun sx ↦ ?_)).congr_deriv ?_
  · simp [ganmLogLikelihood, εx, εy]
  · dsimp only [scoreSigmaX, εx, εy]
    field_simp [h1ρ, hσx, hσy]
    ring

/-- Derivative of log-likelihood with respect to $\sigma_y$ equals `scoreSigmaY`. -/
theorem hasDerivAt_ganmLogLikelihood_sigmaY {ρ σx σy : ℝ} {mx my fZ : 𝒵 → ℝ}
    {x y : ℝ} {z : 𝒵} (hσx : σx ≠ 0) (hσy : σy ≠ 0) (h1ρ : 1 - ρ ^ 2 ≠ 0) :
    HasDerivAt (fun sy : ℝ ↦ ganmLogLikelihood ρ σx sy mx my fZ x y z)
      (scoreSigmaY ρ σx σy mx my x y z) σy := by
  let εx := x - mx z
  let εy := y - my z
  have hlog : HasDerivAt (fun sy : ℝ ↦ Real.log sy) σy⁻¹ σy := Real.hasDerivAt_log hσy
  have h2 : HasDerivAt (fun sy : ℝ ↦ 2 * ρ * (εx * εy) / (σx * sy))
      ((0 * (σx * σy) - 2 * ρ * (εx * εy) * (σx * 1)) / (σx * σy) ^ 2) σy :=
    (hasDerivAt_const σy (2 * ρ * (εx * εy))).div
      ((hasDerivAt_id σy).const_mul σx) (mul_ne_zero hσx hσy)
  have h3 : HasDerivAt (fun sy : ℝ ↦ εy ^ 2 / sy ^ 2)
      ((0 * σy ^ 2 - εy ^ 2 * (2 * σy ^ 1)) / (σy ^ 2) ^ 2) σy :=
    (hasDerivAt_const σy (εy ^ 2)).div (hasDerivAt_pow 2 σy) (pow_ne_zero 2 hσy)
  have hquad := ((hasDerivAt_const σy (εx ^ 2 / σx ^ 2)).sub h2).add h3
  have htot := (((((hasDerivAt_const σy (-Real.log (2 * Real.pi))).sub
    (hasDerivAt_const σy (Real.log σx))).sub hlog).sub
    (hasDerivAt_const σy ((2 : ℝ)⁻¹ * Real.log (1 - ρ ^ 2)))).sub
    (hquad.const_mul ((2 * (1 - ρ ^ 2))⁻¹))).add (hasDerivAt_const σy (Real.log (fZ z)))
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun sy ↦ ?_)).congr_deriv ?_
  · simp [ganmLogLikelihood, εx, εy]
  · dsimp only [scoreSigmaY, εx, εy]
    field_simp [h1ρ, hσx, hσy]
    ring

/-- Directional derivative of log-likelihood along $m_x + \gamma B_1$ at $\gamma = 0$ equals
`scoreMxDir` (Proposition 1). -/
theorem hasDerivAt_ganmLogLikelihood_mx {ρ σx σy : ℝ} {mx my B1 fZ : 𝒵 → ℝ}
    {x y : ℝ} {z : 𝒵} (hσx : σx ≠ 0) (hσy : σy ≠ 0) (h1ρ : 1 - ρ ^ 2 ≠ 0) :
    HasDerivAt (fun γ : ℝ ↦ ganmLogLikelihood ρ σx σy (fun w ↦ mx w + γ * B1 w) my fZ x y z)
      (scoreMxDir ρ σx σy mx my B1 x y z) 0 := by
  let εx := x - mx z
  let εy := y - my z
  have hεx : HasDerivAt (fun γ : ℝ ↦ x - (mx z + γ * B1 z)) (0 - (0 + 1 * B1 z)) 0 :=
    (hasDerivAt_const 0 x).sub
      ((hasDerivAt_const 0 (mx z)).add ((hasDerivAt_id 0).mul_const (B1 z)))
  have h1 : HasDerivAt (fun γ : ℝ ↦ (x - (mx z + γ * B1 z)) ^ 2 / σx ^ 2)
      ((2 * (x - (mx z + 0 * B1 z)) ^ 1 * (0 - (0 + 1 * B1 z))) / σx ^ 2) 0 :=
    (hεx.pow 2).div_const (σx ^ 2)
  have h2 : HasDerivAt (fun γ : ℝ ↦ 2 * ρ * ((x - (mx z + γ * B1 z)) * εy) / (σx * σy))
      ((2 * ρ * ((0 - (0 + 1 * B1 z)) * εy)) / (σx * σy)) 0 :=
    ((hεx.mul_const εy).const_mul (2 * ρ)).div_const (σx * σy)
  have hquad := (h1.sub h2).add (hasDerivAt_const 0 (εy ^ 2 / σy ^ 2))
  have htot := ((hasDerivAt_const 0
    (-Real.log (2 * Real.pi) - Real.log σx - Real.log σy -
      (2 : ℝ)⁻¹ * Real.log (1 - ρ ^ 2))).sub
    (hquad.const_mul ((2 * (1 - ρ ^ 2))⁻¹))).add (hasDerivAt_const 0 (Real.log (fZ z)))
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun γ ↦ ?_)).congr_deriv ?_
  · simp [ganmLogLikelihood, εy]
  · dsimp only [scoreMxDir, εx, εy]
    field_simp [h1ρ, hσx, hσy]
    ring

/-- Directional derivative of log-likelihood along $m_y + \gamma B_2$ at $\gamma = 0$ equals
`scoreMyDir` (Proposition 1). -/
theorem hasDerivAt_ganmLogLikelihood_my {ρ σx σy : ℝ} {mx my B2 fZ : 𝒵 → ℝ}
    {x y : ℝ} {z : 𝒵} (hσx : σx ≠ 0) (hσy : σy ≠ 0) (h1ρ : 1 - ρ ^ 2 ≠ 0) :
    HasDerivAt (fun γ : ℝ ↦ ganmLogLikelihood ρ σx σy mx (fun w ↦ my w + γ * B2 w) fZ x y z)
      (scoreMyDir ρ σx σy mx my B2 x y z) 0 := by
  let εx := x - mx z
  let εy := y - my z
  have hεy : HasDerivAt (fun γ : ℝ ↦ y - (my z + γ * B2 z)) (0 - (0 + 1 * B2 z)) 0 :=
    (hasDerivAt_const 0 y).sub
      ((hasDerivAt_const 0 (my z)).add ((hasDerivAt_id 0).mul_const (B2 z)))
  have h2 : HasDerivAt (fun γ : ℝ ↦ 2 * ρ * (εx * (y - (my z + γ * B2 z))) / (σx * σy))
      ((2 * ρ * (εx * (0 - (0 + 1 * B2 z)))) / (σx * σy)) 0 :=
    ((hεy.const_mul εx).const_mul (2 * ρ)).div_const (σx * σy)
  have h3 : HasDerivAt (fun γ : ℝ ↦ (y - (my z + γ * B2 z)) ^ 2 / σy ^ 2)
      ((2 * (y - (my z + 0 * B2 z)) ^ 1 * (0 - (0 + 1 * B2 z))) / σy ^ 2) 0 :=
    (hεy.pow 2).div_const (σy ^ 2)
  have hquad := ((hasDerivAt_const 0 (εx ^ 2 / σx ^ 2)).sub h2).add h3
  have htot := ((hasDerivAt_const 0
    (-Real.log (2 * Real.pi) - Real.log σx - Real.log σy -
      (2 : ℝ)⁻¹ * Real.log (1 - ρ ^ 2))).sub
    (hquad.const_mul ((2 * (1 - ρ ^ 2))⁻¹))).add (hasDerivAt_const 0 (Real.log (fZ z)))
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun γ ↦ ?_)).congr_deriv ?_
  · simp [ganmLogLikelihood, εx]
  · dsimp only [scoreMyDir, εx, εy]
    field_simp [h1ρ, hσx, hσy]
    ring

/-- Directional derivative of log-likelihood along $f_{\mathbf{Z}}(1 + \gamma a)$ at $\gamma = 0$
equals $a(\mathbf{z})$ (Proposition 1). -/
theorem hasDerivAt_ganmLogLikelihood_fZ {ρ σx σy : ℝ} {mx my fZ a : 𝒵 → ℝ}
    {x y : ℝ} {z : 𝒵} (hfZ : fZ z ≠ 0) :
    HasDerivAt (fun γ : ℝ ↦ ganmLogLikelihood ρ σx σy mx my (fun w ↦ fZ w * (1 + γ * a w)) x y z)
      (scoreFZDir a z) 0 := by
  have h1 : HasDerivAt (fun γ : ℝ ↦ fZ z * (1 + γ * a z)) (fZ z * (0 + 1 * a z)) 0 :=
    ((hasDerivAt_const 0 (1 : ℝ)).add ((hasDerivAt_id 0).mul_const (a z))).const_mul (fZ z)
  have hlog : HasDerivAt (fun γ : ℝ ↦ Real.log (fZ z * (1 + γ * a z)))
      ((fZ z * (0 + 1 * a z)) / (fZ z * (1 + 0 * a z))) 0 :=
    h1.log (by simpa using hfZ)
  have htot := (hasDerivAt_const 0
    (-Real.log (2 * Real.pi) - Real.log σx - Real.log σy -
      (2 : ℝ)⁻¹ * Real.log (1 - ρ ^ 2) -
      (2 * (1 - ρ ^ 2))⁻¹ *
        ((x - mx z) ^ 2 / σx ^ 2 - 2 * ρ * ((x - mx z) * (y - my z)) / (σx * σy) +
          (y - my z) ^ 2 / σy ^ 2))).add hlog
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun γ ↦ ?_)).congr_deriv ?_
  · simp [ganmLogLikelihood]
  · dsimp only [scoreFZDir]
    field_simp [hfZ]
    ring

end LikelihoodAndScores

end Papers.arxiv_2606_01011
