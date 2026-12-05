module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Federico Umbricht, Diana Rubio,
   "Regularization operators for identifying the unknown source in the time-fractional
   convection-diffusion-reaction equation", arXiv:2604.03055 (v1),
   https://arxiv.org/abs/2604.03055, DOI: https://doi.org/10.1016/j.jco.2025.102013. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2604_03055.Defs
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Numerical Benchmark Source Examples and Fractional Sobolev Threshold

This module formalizes the analytical source functions, parameter configurations, and a priori
noise-tolerance calibration rule from Section 4 of `arXiv:2604.03055v1`, together with the exact
Fourier transform and sharp fractional Sobolev $H^p(\mathbb{R})$ regularity threshold of the
discontinuous piecewise-constant benchmark source in Example 1.

## Main declarations

* `Papers.«arxiv-2604.03055».aprioriMu_pos_of_one_add`,
  `Papers.«arxiv-2604.03055».aprioriMu_lt_one_of_one_add`: positivity and strict upper bound
  $\mu(\delta) < 1$ under the practical tolerance choice $\delta_M = 1 + \delta$.
* `Papers.«arxiv-2604.03055».example1Source`, `Papers.«arxiv-2604.03055».example1SourceL2`,
  `Papers.«arxiv-2604.03055».norm_example1SourceL2`,
  `Papers.«arxiv-2604.03055».fourierIntegral_example1Source`,
  `Papers.«arxiv-2604.03055».norm_fourierIntegral_example1Source`: the discontinuous square-wave
  source of Example 1, its $L^2(\mathbb{R})$ norm $\sqrt{10}$, and its closed-form Fourier
  transform.
* `Papers.«arxiv-2604.03055».memSobolevHp_example1Source_of_lt_half`,
  `Papers.«arxiv-2604.03055».not_memSobolevHp_example1Source_of_half_le`,
  `Papers.«arxiv-2604.03055».not_memSobolevHp_one_example1Source`,
  `Papers.«arxiv-2604.03055».memSobolevHp_example1Source_iff`: sharp $H^p(\mathbb{R})$ threshold
  proving that Example 1's source belongs to $H^p(\mathbb{R})$ if and only if $p < 1/2$.
* `Papers.«arxiv-2604.03055».example2Source`, `Papers.«arxiv-2604.03055».example2SourceL2`,
  `Papers.«arxiv-2604.03055».continuousOn_example2Source`,
  `Papers.«arxiv-2604.03055».example2SourceL2_ne_zero`: the truncated exponential source of
  Example 2, its continuity on $[0, 10]$, and its nontriviality in $L^2(\mathbb{R})$.

## Source correspondence

* `Paper_GU_DR_17DIC2025.tex` (`arXiv:2604.03055v1`, Section 4.1):
  * Practical calibration $\delta_M = 1 + \delta$ (lines 1140--1144):
    `aprioriMu_pos_of_one_add`, `aprioriMu_lt_one_of_one_add`.
  * Fractional Sobolev discussion preceding Example 1 (line 1161):
    `memSobolevHp_example1Source_of_lt_half`, `not_memSobolevHp_example1Source_of_half_le`,
    `not_memSobolevHp_one_example1Source`, `memSobolevHp_example1Source_iff`.
  * `\label{example1}` and `\label{fuente_ex1}` (lines 1163--1180): `example1Omega`,
    `example1Beta`, `example1Nu`, `example1Alpha`, `example1X0`, `example1Source`,
    `example1SourceL2`, `norm_example1SourceL2`, `fourierIntegral_example1Source`,
    `norm_fourierIntegral_example1Source`.
  * `\label{example2}` and `\label{fuente_ex2}` (lines 1223--1237): `example2Omega`,
    `example2Beta`, `example2Nu`, `example2Alpha`, `example2X0`, `example2Source`,
    `continuousOn_example2Source`, `example2SourceL2`, `example2SourceL2_ne_zero`.
-/

public section
noncomputable section

namespace Papers.arxiv_2604_03055

open MeasureTheory Real Set Filter Complex
open scoped ENNReal Topology

/-! ### Practical Tolerance Calibration $\delta_M = 1 + \delta$ -/

/-- Under the practical maximum-tolerance calibration $\delta_M = 1 + \delta$ with $\delta > 0$,
the a priori regularization parameter $\mu(\delta)$ is strictly positive. -/
theorem aprioriMu_pos_of_one_add {p δ : ℝ} (hδ : 0 < δ) : 0 < aprioriMu p δ (1 + δ) :=
  aprioriMu_pos hδ (by linarith)

/-- Under the practical maximum-tolerance calibration $\delta_M = 1 + \delta$ with $p > 0$ and
$\delta > 0$, the a priori regularization parameter satisfies $\mu(\delta) < 1$. -/
theorem aprioriMu_lt_one_of_one_add {p δ : ℝ} (hp : 0 < p) (hδ : 0 < δ) :
    aprioriMu p δ (1 + δ) < 1 :=
  aprioriMu_lt_one hp hδ (by linarith)

/-! ### Example 1: Discontinuous Square-Wave Source and Sharp $H^p(\mathbb{R})$ Threshold -/

/-- Benchmark diffusion coefficient $\omega = 1/10$ for the discontinuous square-wave test case. -/
def example1Omega : ℝ := 1 / 10

theorem example1Omega_def : example1Omega = 1 / 10 := by unfold example1Omega; rfl

/-- Benchmark advection coefficient $\beta = 9/10$ for the discontinuous square-wave test case. -/
def example1Beta : ℝ := 9 / 10

theorem example1Beta_def : example1Beta = 9 / 10 := by unfold example1Beta; rfl

/-- Benchmark reaction coefficient $\nu = 1$ for the discontinuous square-wave test case. -/
def example1Nu : ℝ := 1

theorem example1Nu_def : example1Nu = 1 := by unfold example1Nu; rfl

/-- Benchmark Caputo derivative order $\alpha = 9/10$ for the discontinuous square-wave test case.
-/
def example1Alpha : ℝ := 9 / 10

theorem example1Alpha_def : example1Alpha = 9 / 10 := by unfold example1Alpha; rfl

/-- Benchmark interior observation point $x_0 = 1/2$ for the discontinuous square-wave test case.
-/
def example1X0 : ℝ := 1 / 2

theorem example1X0_def : example1X0 = 1 / 2 := by unfold example1X0; rfl

/-- Discontinuous piecewise-constant square-wave source $f(t)$, taking values $-1$ on
$[0, 5/2) \cup [5, 15/2)$, $1$ on $[5/2, 5) \cup [15/2, 10]$, and $0$ outside $[0, 10]$. -/
def example1Source (t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t < 5 / 2 then -1
  else if 5 / 2 ≤ t ∧ t < 5 then 1
  else if 5 ≤ t ∧ t < 15 / 2 then -1
  else if 15 / 2 ≤ t ∧ t ≤ 10 then 1
  else 0

theorem example1Source_def (t : ℝ) :
    example1Source t =
      if 0 ≤ t ∧ t < 5 / 2 then -1
      else if 5 / 2 ≤ t ∧ t < 5 then 1
      else if 5 ≤ t ∧ t < 15 / 2 then -1
      else if 15 / 2 ≤ t ∧ t ≤ 10 then 1
      else 0 := by
  unfold example1Source; rfl

/-- Causal vanishing of `example1Source` on $(-\infty, 0)$. -/
theorem example1Source_of_lt_zero {t : ℝ} (ht : t < 0) : example1Source t = 0 := by
  rw [example1Source_def]; split_ifs <;> linarith

/-- Vanishing of `example1Source` for $t > 10$. -/
theorem example1Source_of_gt_ten {t : ℝ} (ht : 10 < t) : example1Source t = 0 := by
  rw [example1Source_def]; split_ifs <;> linarith

private lemma example1Source_eq_indicators :
    example1Source =
      (Ico (0 : ℝ) (5 / 2)).indicator (fun _ ↦ (-1 : ℝ)) +
      (Ico (5 / 2 : ℝ) 5).indicator (fun _ ↦ (1 : ℝ)) +
      (Ico (5 : ℝ) (15 / 2)).indicator (fun _ ↦ (-1 : ℝ)) +
      (Icc (15 / 2 : ℝ) 10).indicator (fun _ ↦ (1 : ℝ)) := by
  ext t; rw [example1Source_def]
  simp only [Pi.add_apply, indicator_apply, mem_Ico, mem_Icc]
  split_ifs <;> linarith

private lemma example1Source_norm_le_indicator (t : ℝ) :
    ‖example1Source t‖ ≤ (Icc (0 : ℝ) 10).indicator (fun _ ↦ (1 : ℝ)) t := by
  rw [example1Source_def, Real.norm_eq_abs]
  simp only [indicator_apply, mem_Icc]
  split_ifs <;> norm_num <;> grind

private lemma example1Source_sq_eq_indicator (t : ℝ) :
    ‖(example1Source t : ℂ)‖ ^ 2 = (Icc (0 : ℝ) 10).indicator (fun _ ↦ (1 : ℝ)) t := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, example1Source_def]
  simp only [indicator_apply, mem_Icc]
  split_ifs <;> norm_num <;> grind

/-- Global $L^1(\mathbb{R})$ integrability of `example1Source`. -/
theorem integrable_example1Source : Integrable example1Source volume := by
  rw [example1Source_eq_indicators]
  have h1 : Integrable ((Ico (0 : ℝ) (5 / 2)).indicator fun _ ↦ (-1 : ℝ)) volume :=
    (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const measure_Ico_lt_top.ne)
  have h2 : Integrable ((Ico (5 / 2 : ℝ) 5).indicator fun _ ↦ (1 : ℝ)) volume :=
    (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const measure_Ico_lt_top.ne)
  have h3 : Integrable ((Ico (5 : ℝ) (15 / 2)).indicator fun _ ↦ (-1 : ℝ)) volume :=
    (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const measure_Ico_lt_top.ne)
  have h4 : Integrable ((Icc (15 / 2 : ℝ) 10).indicator fun _ ↦ (1 : ℝ)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  exact ((h1.add h2).add h3).add h4

/-- Global $L^2(\mathbb{R})$ membership of `example1Source`. -/
theorem memLp_example1Source : MemLp example1Source 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm integrable_example1Source.aestronglyMeasurable]
  have hsq : (fun t : ℝ ↦ ‖example1Source t‖ ^ 2) =
      (Icc (0 : ℝ) 10).indicator (fun _ ↦ (1 : ℝ)) := by
    ext t
    rw [← Complex.norm_real, example1Source_sq_eq_indicator]
  rw [hsq]
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const measure_Icc_lt_top.ne)

/-- Equivalence class of `example1Source` in $L^2(\mathbb{R}; \mathbb{R})$. -/
def example1SourceL2 : Lp (α := ℝ) ℝ 2 volume :=
  memLp_example1Source.toLp example1Source

theorem example1SourceL2_def : example1SourceL2 = memLp_example1Source.toLp example1Source := by
  unfold example1SourceL2; rfl

/-- The $L^2(\mathbb{R})$ norm of `example1SourceL2` equals $\sqrt{10}$. -/
theorem norm_example1SourceL2 : ‖example1SourceL2‖ = √10 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [← norm_realToComplexL2, norm_sq_Lp_two_eq_integral, Real.sq_sqrt (by norm_num)]
  have hae : (fun t : ℝ ↦ ‖(realToComplexL2 example1SourceL2 : ℝ → ℂ) t‖ ^ 2) =ᵐ[volume]
      (Icc (0 : ℝ) 10).indicator (fun _ ↦ (1 : ℝ)) := by
    rw [example1SourceL2_def]
    filter_upwards [coeFn_realToComplexL2 (memLp_example1Source.toLp example1Source),
      memLp_example1Source.coeFn_toLp] with t ht1 ht2
    rw [ht1, ht2, example1Source_sq_eq_indicator]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc_of_le (by norm_num : (0 : ℝ) ≤ 10)]
  norm_num

/-- The complexified $L^2(\mathbb{R})$ norm of `example1SourceL2` equals $\sqrt{10}$. -/
theorem norm_realToComplexL2_example1SourceL2 : ‖realToComplexL2 example1SourceL2‖ = √10 := by
  rw [norm_realToComplexL2, norm_example1SourceL2]

/-- The $L^2(\mathbb{R})$ source `example1SourceL2` is nonzero. -/
theorem example1SourceL2_ne_zero : example1SourceL2 ≠ 0 := by
  intro h
  have hnorm : ‖example1SourceL2‖ = √10 := norm_example1SourceL2
  rw [h, norm_zero] at hnorm
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 10)]

/-- The complexified $L^2(\mathbb{R})$ source `realToComplexL2 example1SourceL2` is nonzero. -/
theorem realToComplexL2_example1SourceL2_ne_zero : realToComplexL2 example1SourceL2 ≠ 0 := by
  simpa using realToComplexL2.injective.ne example1SourceL2_ne_zero

private lemma setIntegral_Ico_exp_neg_I_mul {ξ a b : ℝ} (hξ : ξ ≠ 0) (hab : a ≤ b) :
    ∫ t in Ico a b, Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) =
      (Complex.exp (-Complex.I * (ξ : ℂ) * (a : ℂ)) -
        Complex.exp (-Complex.I * (ξ : ℂ) * (b : ℂ))) / (Complex.I * (ξ : ℂ)) := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hc : -Complex.I * (ξ : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hξ)
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * (ξ : ℂ) * (s : ℂ)) /
        (-Complex.I * (ξ : ℂ))) (Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ -Complex.I * (ξ : ℂ) * (s : ℂ))
        (-Complex.I * (ξ : ℂ)) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (-Complex.I * (ξ : ℂ))
    have h2 := (h1.cexp).div_const (-Complex.I * (ξ : ℂ))
    rwa [mul_div_cancel_right₀ _ hc] at h2
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ Complex.exp (-Complex.I * (ξ : ℂ) * (s : ℂ))) volume a b :=
    (by fun_prop : Continuous fun s : ℝ ↦
      Complex.exp (-Complex.I * (ξ : ℂ) * (s : ℂ))).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma setIntegral_Icc_exp_neg_I_mul {ξ a b : ℝ} (hξ : ξ ≠ 0) (hab : a ≤ b) :
    ∫ t in Icc a b, Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) =
      (Complex.exp (-Complex.I * (ξ : ℂ) * (a : ℂ)) -
        Complex.exp (-Complex.I * (ξ : ℂ) * (b : ℂ))) / (Complex.I * (ξ : ℂ)) := by
  rw [integral_Icc_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  exact setIntegral_Ico_exp_neg_I_mul hξ hab

/-- Closed-form angular-frequency Fourier integral of `example1Source` for $\xi \ne 0$:
$\widehat{f}(\xi) = -\frac{(1 - e^{-i 5\xi / 2})^2 (1 + e^{-i 5\xi})}{\sqrt{2\pi} \, i \xi}$. -/
theorem fourierIntegral_example1Source {ξ : ℝ} (hξ : ξ ≠ 0) :
    fourierIntegral (fun t ↦ (example1Source t : ℂ)) ξ =
      (1 / √(2 * Real.pi) : ℂ) *
        (-(1 - Complex.exp (-Complex.I * (5 * (ξ : ℂ) / 2))) ^ 2 *
          (1 + Complex.exp (-Complex.I * (5 * (ξ : ℂ)))) / (Complex.I * (ξ : ℂ))) := by
  rw [fourierIntegral_eq]
  congr 1
  let e : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))
  have he_cont : Continuous e := by dsimp [e]; fun_prop
  have hi1 : Integrable ((Ico (0 : ℝ) (5 / 2)).indicator fun t ↦ -e t) volume :=
    (integrable_indicator_iff measurableSet_Ico).mpr
      (he_cont.neg.integrableOn_Icc.mono_set Ico_subset_Icc_self)
  have hi2 : Integrable ((Ico (5 / 2 : ℝ) 5).indicator e) volume :=
    (integrable_indicator_iff measurableSet_Ico).mpr
      (he_cont.integrableOn_Icc.mono_set Ico_subset_Icc_self)
  have hi3 : Integrable ((Ico (5 : ℝ) (15 / 2)).indicator fun t ↦ -e t) volume :=
    (integrable_indicator_iff measurableSet_Ico).mpr
      (he_cont.neg.integrableOn_Icc.mono_set Ico_subset_Icc_self)
  have hi4 : Integrable ((Icc (15 / 2 : ℝ) 10).indicator e) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr he_cont.integrableOn_Icc
  have hfun : ∀ t : ℝ, Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) * (example1Source t : ℂ) =
      ((((Ico (0 : ℝ) (5 / 2)).indicator fun s ↦ -e s) t +
        (Ico (5 / 2 : ℝ) 5).indicator e t) +
        ((Ico (5 : ℝ) (15 / 2)).indicator fun s ↦ -e s) t) +
        (Icc (15 / 2 : ℝ) 10).indicator e t := by
    intro t
    have hsplit := congr_fun example1Source_eq_indicators t
    simp only [Pi.add_apply, indicator_apply, mem_Ico, mem_Icc] at hsplit ⊢
    rw [hsplit]; split_ifs <;> push_cast <;> ring
  have h12 : Integrable (fun t ↦ ((Ico (0 : ℝ) (5 / 2)).indicator fun s ↦ -e s) t +
      (Ico (5 / 2 : ℝ) 5).indicator e t) volume := hi1.add hi2
  have h123 : Integrable (fun t ↦ (((Ico (0 : ℝ) (5 / 2)).indicator fun s ↦ -e s) t +
      (Ico (5 / 2 : ℝ) 5).indicator e t) +
      ((Ico (5 : ℝ) (15 / 2)).indicator fun s ↦ -e s) t) volume := h12.add hi3
  rw [integral_congr_ae (.of_forall hfun), integral_add h123 hi4,
    integral_add h12 hi3, integral_add hi1 hi2, integral_indicator measurableSet_Ico,
    integral_indicator measurableSet_Ico, integral_indicator measurableSet_Ico,
    integral_indicator measurableSet_Icc, integral_neg, integral_neg]
  dsimp [e]
  rw [setIntegral_Ico_exp_neg_I_mul hξ (by norm_num),
    setIntegral_Ico_exp_neg_I_mul hξ (by norm_num),
    setIntegral_Ico_exp_neg_I_mul hξ (by norm_num),
    setIntegral_Icc_exp_neg_I_mul hξ (by norm_num)]
  let w : ℂ := Complex.exp (-Complex.I * (5 * (ξ : ℂ) / 2))
  have hw0 : Complex.exp (-Complex.I * (ξ : ℂ) * ((0 : ℝ) : ℂ)) = 1 := by simp
  have hw1 : Complex.exp (-Complex.I * (ξ : ℂ) * ((5 / 2 : ℝ) : ℂ)) = w := by
    dsimp [w]; congr 1; push_cast; ring
  have hw2 : Complex.exp (-Complex.I * (ξ : ℂ) * ((5 : ℝ) : ℂ)) = w ^ 2 := by
    dsimp [w]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hw3 : Complex.exp (-Complex.I * (ξ : ℂ) * ((15 / 2 : ℝ) : ℂ)) = w ^ 3 := by
    dsimp [w]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hw4 : Complex.exp (-Complex.I * (ξ : ℂ) * ((10 : ℝ) : ℂ)) = w ^ 4 := by
    dsimp [w]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hw2' : Complex.exp (-Complex.I * (5 * (ξ : ℂ))) = w ^ 2 := by
    dsimp [w]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hw0, hw1, hw2, hw3, hw4, hw2']; ring

private lemma exp_neg_ofReal_mul_I (θ : ℝ) :
    Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg]
  ring

private lemma norm_one_sub_exp_neg_two_mul_I (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (-Complex.I * (2 * (θ : ℂ)))‖ = 2 * |Real.sin θ| := by
  have hfac : (1 : ℂ) - Complex.exp (-Complex.I * (2 * (θ : ℂ))) =
      Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * (2 * (Real.sin θ : ℂ) * Complex.I) := by
    have he1 : Complex.exp ((θ : ℂ) * Complex.I) =
        (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hdiff : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
        2 * (Real.sin θ : ℂ) * Complex.I := by
      rw [he1, exp_neg_ofReal_mul_I]; ring
    rw [← hdiff, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · rw [show ((-θ : ℝ) : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 by push_cast; ring,
        Complex.exp_zero]
    · congr 1; push_cast; ring
  rw [hfac, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_I]
  ring

private lemma norm_one_add_exp_neg_two_mul_I (θ : ℝ) :
    ‖(1 : ℂ) + Complex.exp (-Complex.I * (2 * (θ : ℂ)))‖ = 2 * |Real.cos θ| := by
  have hfac : (1 : ℂ) + Complex.exp (-Complex.I * (2 * (θ : ℂ))) =
      Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * (2 * (Real.cos θ : ℂ)) := by
    have he1 : Complex.exp ((θ : ℂ) * Complex.I) =
        (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hsum : Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
        2 * (Real.cos θ : ℂ) := by
      rw [he1, exp_neg_ofReal_mul_I]; ring
    rw [← hsum, mul_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · rw [show ((-θ : ℝ) : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 by push_cast; ring,
        Complex.exp_zero]
    · congr 1; push_cast; ring
  rw [hfac, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs]
  ring

/-- Exact modulus of the Fourier integral of `example1Source` for $\xi \ne 0$:
$\|\widehat{f}(\xi)\| =
\frac{8}{\sqrt{2\pi}} \frac{|\sin(5\xi / 4)|^2 |\cos(5\xi / 2)|}{|\xi|}$. -/
theorem norm_fourierIntegral_example1Source {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖fourierIntegral (fun t ↦ (example1Source t : ℂ)) ξ‖ =
      8 / √(2 * Real.pi) * (|Real.sin (5 * ξ / 4)| ^ 2 * |Real.cos (5 * ξ / 2)| / |ξ|) := by
  have hpre : ‖(1 / √(2 * Real.pi) : ℂ)‖ = 1 / √(2 * Real.pi) := by
    rw [one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), one_div]
  have hs : ‖(1 : ℂ) - Complex.exp (-Complex.I * (5 * (ξ : ℂ) / 2))‖ =
      2 * |Real.sin (5 * ξ / 4)| := by
    rw [show -Complex.I * (5 * (ξ : ℂ) / 2) = -Complex.I * (2 * ((5 * ξ / 4 : ℝ) : ℂ)) by
      push_cast; ring]
    exact norm_one_sub_exp_neg_two_mul_I (5 * ξ / 4)
  have hc : ‖(1 : ℂ) + Complex.exp (-Complex.I * (5 * (ξ : ℂ)))‖ =
      2 * |Real.cos (5 * ξ / 2)| := by
    rw [show -Complex.I * (5 * (ξ : ℂ)) = -Complex.I * (2 * ((5 * ξ / 2 : ℝ) : ℂ)) by
      push_cast; ring]
    exact norm_one_add_exp_neg_two_mul_I (5 * ξ / 2)
  have hden : ‖Complex.I * (ξ : ℂ)‖ = |ξ| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [fourierIntegral_example1Source hξ, norm_mul, hpre, norm_div, norm_mul, norm_neg, norm_pow,
    hs, hc, hden]
  ring

private lemma coeFn_fourierL2_example1Source :
    (fourierL2 (realToComplexL2 example1SourceL2) : ℝ → ℂ) =ᵐ[volume]
      fourierIntegral (fun t ↦ (example1Source t : ℂ)) := by
  have hmemC : MemLp (fun t : ℝ ↦ (example1Source t : ℂ)) 2 volume :=
    memLp_example1Source.ofReal
  rw [example1SourceL2_def, realToComplexL2_toLp memLp_example1Source hmemC]
  exact coeFn_fourierL2_toLp integrable_example1Source.ofReal hmemC

private lemma norm_fourierIntegral_example1Source_le_const (ξ : ℝ) :
    ‖fourierIntegral (fun t ↦ (example1Source t : ℂ)) ξ‖ ≤ 10 / √(2 * Real.pi) := by
  rw [fourierIntegral_eq, norm_mul]
  have hpre : ‖(1 / √(2 * Real.pi) : ℂ)‖ = 1 / √(2 * Real.pi) := by
    rw [one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), one_div]
  have hint_ind : Integrable ((Icc (0 : ℝ) 10).indicator fun _ ↦ (1 : ℝ)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  have hbound : ∀ t : ℝ,
      ‖Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) * (example1Source t : ℂ)‖ ≤
        (Icc (0 : ℝ) 10).indicator (fun _ ↦ (1 : ℝ)) t := by
    intro t
    rw [norm_mul, show -Complex.I * (ξ : ℂ) * (t : ℂ) = ((-(ξ * t) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
    exact example1Source_norm_le_indicator t
  have hint_le : ‖∫ t : ℝ, Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) *
      (example1Source t : ℂ)‖ ≤ 10 := by
    calc ‖∫ t : ℝ, Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) * (example1Source t : ℂ)‖
      _ ≤ ∫ t : ℝ, (Icc (0 : ℝ) 10).indicator (fun _ ↦ (1 : ℝ)) t :=
          norm_integral_le_of_norm_le hint_ind (.of_forall hbound)
      _ = 10 := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
            Real.volume_real_Icc_of_le (by norm_num : (0 : ℝ) ≤ 10)]
          norm_num
  rw [hpre]
  calc 1 / √(2 * Real.pi) *
        ‖∫ t : ℝ, Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) * (example1Source t : ℂ)‖
    _ ≤ 1 / √(2 * Real.pi) * 10 := mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = 10 / √(2 * Real.pi) := by ring

private lemma norm_sq_fourierIntegral_example1Source_le (ξ : ℝ) :
    ‖fourierIntegral (fun t ↦ (example1Source t : ℂ)) ξ‖ ^ 2 ≤
      100 / Real.pi * (1 + ξ ^ 2) ^ (-(1 : ℝ)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : 0 < 1 + ξ ^ 2 := by positivity
  rw [Real.rpow_neg_one]
  rcases le_or_gt |ξ| 1 with hξ | hξ
  · have hsq : ξ ^ 2 ≤ 1 := by
      have := sq_le_sq.mpr (by rwa [abs_one] : |ξ| ≤ |1|); linarith
    have hinv : (1 : ℝ) / 2 ≤ (1 + ξ ^ 2)⁻¹ := by
      rw [one_div]; exact inv_anti₀ h1 (by linarith)
    have hcsq := pow_le_pow_left₀ (norm_nonneg _)
      (norm_fourierIntegral_example1Source_le_const ξ) 2
    rw [div_pow, Real.sq_sqrt (by positivity)] at hcsq
    calc ‖fourierIntegral (fun t ↦ (example1Source t : ℂ)) ξ‖ ^ 2
      _ ≤ 10 ^ 2 / (2 * Real.pi) := hcsq
      _ = 100 / Real.pi * (1 / 2) := by ring
      _ ≤ 100 / Real.pi * (1 + ξ ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv (by positivity)
  · have hξ0 : ξ ≠ 0 := fun h0 ↦ by simp [h0] at hξ; linarith
    have hsq1 : 1 < ξ ^ 2 := by
      have := sq_lt_sq.mpr (by rwa [abs_one] : |(1 : ℝ)| < |ξ|); linarith
    have htrig : |Real.sin (5 * ξ / 4)| ^ 2 * |Real.cos (5 * ξ / 2)| ≤ 1 := by
      have hs := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one (5 * ξ / 4)) 2
      nlinarith [sq_nonneg |Real.sin (5 * ξ / 4)|, abs_nonneg (Real.cos (5 * ξ / 2)),
        Real.abs_cos_le_one (5 * ξ / 2)]
    have hnorm : ‖fourierIntegral (fun t ↦ (example1Source t : ℂ)) ξ‖ ≤
        8 / √(2 * Real.pi) * (1 / |ξ|) := by
      rw [norm_fourierIntegral_example1Source hξ0]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htrig (abs_nonneg ξ))
        (by positivity)
    have hnsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by positivity), sq_abs] at hnsq
    have hinv : (ξ ^ 2)⁻¹ ≤ 2 * (1 + ξ ^ 2)⁻¹ := by
      rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) h1]; linarith
    calc ‖fourierIntegral (fun t ↦ (example1Source t : ℂ)) ξ‖ ^ 2
      _ ≤ 8 ^ 2 / (2 * Real.pi) * (1 ^ 2 / ξ ^ 2) := hnsq
      _ = 32 / Real.pi * (ξ ^ 2)⁻¹ := by ring
      _ ≤ 32 / Real.pi * (2 * (1 + ξ ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ ≤ 100 / Real.pi * (1 + ξ ^ 2)⁻¹ := by
          rw [show (32 : ℝ) / Real.pi * (2 * (1 + ξ ^ 2)⁻¹) =
            64 / Real.pi * (1 + ξ ^ 2)⁻¹ by ring]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hpi.le)
            (by positivity)

/-- For every $p < 1/2$ (and in particular every $0 < p < 1/2$), the discontinuous square-wave
source `example1Source` belongs to the fractional Sobolev space $H^p(\mathbb{R})$. -/
theorem memSobolevHp_example1Source_of_lt_half {p : ℝ} (hp : p < 1 / 2) :
    MemSobolevHp p (realToComplexL2 example1SourceL2) := by
  rw [memSobolevHp_iff]
  have hdom : Integrable
      (fun ξ : ℝ ↦ 100 / Real.pi * ((1 : ℝ) + ‖ξ‖ ^ 2) ^ (-(2 - 2 * p) / 2)) volume := by
    refine (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume)
      (r := 2 - 2 * p) ?_).const_mul (100 / Real.pi)
    rw [Module.finrank_self, Nat.cast_one]; linarith
  have hmeas : AEStronglyMeasurable
      (fun ξ : ℝ ↦ ‖(fourierL2 (realToComplexL2 example1SourceL2) : ℝ → ℂ) ξ‖ ^ 2 *
        (1 + ξ ^ 2) ^ p) volume :=
    ((Lp.aestronglyMeasurable _).norm.pow 2).mul
      ((Continuous.rpow_const (by fun_prop : Continuous fun ξ : ℝ ↦ 1 + ξ ^ 2)
        fun _ ↦ Or.inl (by positivity))).aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [coeFn_fourierL2_example1Source] with ξ hξ
  rw [Real.norm_of_nonneg (by positivity), hξ, Real.norm_eq_abs, sq_abs]
  calc ‖fourierIntegral (fun t ↦ (example1Source t : ℂ)) ξ‖ ^ 2 * (1 + ξ ^ 2) ^ p
    _ ≤ (100 / Real.pi * (1 + ξ ^ 2) ^ (-(1 : ℝ))) * (1 + ξ ^ 2) ^ p :=
        mul_le_mul_of_nonneg_right (norm_sq_fourierIntegral_example1Source_le ξ) (by positivity)
    _ = 100 / Real.pi * ((1 + ξ ^ 2) ^ (-(1 : ℝ)) * (1 + ξ ^ 2) ^ p) := by ring
    _ = 100 / Real.pi * (1 + ξ ^ 2) ^ (-(2 - 2 * p) / 2) := by
        rw [← Real.rpow_add (by positivity)]; congr 2; ring

private def example1PeakSet (k : ℕ) : Set ℝ :=
  Ico (2 * Real.pi / 5 + 8 * Real.pi / 5 * (k : ℝ) - Real.pi / 15)
    (2 * Real.pi / 5 + 8 * Real.pi / 5 * (k : ℝ) + Real.pi / 15)

private lemma pairwise_disjoint_example1PeakSet :
    Pairwise fun j k ↦ Disjoint (example1PeakSet j) (example1PeakSet k) := by
  intro j k hjk
  simp only [example1PeakSet, Set.disjoint_left, mem_Ico]
  intro ξ hj hk
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hle : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    nlinarith
  · have hle : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    nlinarith

private lemma cos_ge_half_of_abs_le {δ : ℝ} (hδ : |δ| ≤ Real.pi / 3) :
    (1 / 2 : ℝ) ≤ Real.cos δ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [← Real.cos_abs, ← Real.cos_pi_div_three]
  exact Real.strictAntiOn_cos.antitoneOn
    ⟨abs_nonneg δ, by linarith⟩ ⟨by positivity, by linarith⟩ hδ

private lemma example1PeakSet_integrand_lower_bound {p : ℝ} (hp : 1 / 2 ≤ p) {k : ℕ} (hk : 1 ≤ k)
    {ξ : ℝ} (hξ : ξ ∈ example1PeakSet k) :
    (1 / (6 * Real.pi ^ 2) : ℝ) * (k : ℝ)⁻¹ ≤
      ‖fourierIntegral (fun t ↦ (example1Source t : ℂ)) ξ‖ ^ 2 * (1 + ξ ^ 2) ^ p := by
  simp only [example1PeakSet, mem_Ico] at hξ
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hξ_pos : 0 < ξ := by nlinarith
  have hξ_le : ξ ≤ 3 * Real.pi * (k : ℝ) := by nlinarith
  let δ : ℝ := 5 * ξ / 4 - (Real.pi / 2 + 2 * Real.pi * (k : ℝ))
  have hδ_abs : |δ| ≤ Real.pi / 12 := by
    rw [abs_le]; dsimp [δ]; constructor <;> linarith [hξ.1, hξ.2]
  have hsin : (1 / 2 : ℝ) ≤ |Real.sin (5 * ξ / 4)| := by
    have harg : 5 * ξ / 4 = (δ + Real.pi / 2) + (k : ℝ) * (2 * Real.pi) := by dsimp [δ]; ring
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi_div_two]
    exact (cos_ge_half_of_abs_le (by linarith)).trans (le_abs_self _)
  have hcos : (1 / 2 : ℝ) ≤ |Real.cos (5 * ξ / 2)| := by
    have harg : 5 * ξ / 2 = (2 * δ + Real.pi) + ((2 * k : ℕ) : ℝ) * (2 * Real.pi) := by
      push_cast; dsimp [δ]; ring
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi, abs_neg]
    have h2δ : |2 * δ| ≤ Real.pi / 3 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    exact (cos_ge_half_of_abs_le h2δ).trans (le_abs_self _)
  have htrig : (1 / 8 : ℝ) ≤ |Real.sin (5 * ξ / 4)| ^ 2 * |Real.cos (5 * ξ / 2)| := by
    have hs2 := pow_le_pow_left₀ (by positivity) hsin 2; nlinarith
  have hnorm_ge : 1 / (√(2 * Real.pi) * ξ) ≤
      ‖fourierIntegral (fun t ↦ (example1Source t : ℂ)) ξ‖ := by
    rw [norm_fourierIntegral_example1Source hξ_pos.ne', abs_of_pos hξ_pos]
    calc 1 / (√(2 * Real.pi) * ξ)
      _ = 8 / √(2 * Real.pi) * ((1 / 8 : ℝ) / ξ) := by ring
      _ ≤ 8 / √(2 * Real.pi) * (|Real.sin (5 * ξ / 4)| ^ 2 * |Real.cos (5 * ξ / 2)| / ξ) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htrig hξ_pos.le) (by positivity)
  have hnsq := pow_le_pow_left₀ (by positivity) hnorm_ge 2
  rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)] at hnsq
  have hrpow : ξ ≤ (1 + ξ ^ 2) ^ p := by
    calc ξ = √(ξ ^ 2) := (Real.sqrt_sq hξ_pos.le).symm
      _ = (ξ ^ 2) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      _ ≤ (1 + ξ ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      _ ≤ (1 + ξ ^ 2) ^ p :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ξ]) hp
  have hinv_le : (1 / (6 * Real.pi ^ 2) : ℝ) * (k : ℝ)⁻¹ ≤ 1 / (2 * Real.pi * ξ) := by
    rw [← div_eq_mul_inv, div_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  calc (1 / (6 * Real.pi ^ 2) : ℝ) * (k : ℝ)⁻¹
    _ ≤ 1 / (2 * Real.pi * ξ) := hinv_le
    _ = 1 / (2 * Real.pi * ξ ^ 2) * ξ := by field_simp
    _ ≤ ‖fourierIntegral (fun t ↦ (example1Source t : ℂ)) ξ‖ ^ 2 * (1 + ξ ^ 2) ^ p :=
        mul_le_mul hnsq hrpow hξ_pos.le (sq_nonneg _)

/-- For every $p \ge 1/2$, the discontinuous square-wave source `example1Source` does not belong to
the fractional Sobolev space $H^p(\mathbb{R})$. -/
theorem not_memSobolevHp_example1Source_of_half_le {p : ℝ} (hp : 1 / 2 ≤ p) :
    ¬ MemSobolevHp p (realToComplexL2 example1SourceL2) := by
  rw [memSobolevHp_iff]
  intro hint
  let F : ℝ → ℝ := fun ξ ↦
    ‖(fourierL2 (realToComplexL2 example1SourceL2) : ℝ → ℂ) ξ‖ ^ 2 * (1 + ξ ^ 2) ^ p
  have hF_nonneg : ∀ ξ : ℝ, 0 ≤ F ξ := fun ξ ↦ by dsimp [F]; positivity
  have hF_ae : F =ᵐ[volume] fun ξ ↦
      ‖fourierIntegral (fun t ↦ (example1Source t : ℂ)) ξ‖ ^ 2 * (1 + ξ ^ 2) ^ p := by
    filter_upwards [coeFn_fourierL2_example1Source] with ξ hξ; dsimp [F]; rw [hξ]
  have hset_ge : ∀ k : ℕ,
      (1 / (45 * Real.pi) : ℝ) * (k : ℝ)⁻¹ ≤ ∫ ξ in example1PeakSet k, F ξ := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Nat.cast_zero, inv_zero, mul_zero]
      dsimp only [example1PeakSet]
      exact setIntegral_nonneg measurableSet_Ico fun ξ _ ↦ hF_nonneg ξ
    · have hmeas_k : MeasurableSet (example1PeakSet k) := measurableSet_Ico
      rw [setIntegral_congr_ae hmeas_k (hF_ae.mono fun ξ hξ _ ↦ hξ)]
      have hint_on : IntegrableOn
          (fun ξ ↦ ‖fourierIntegral (fun t ↦ (example1Source t : ℂ)) ξ‖ ^ 2 * (1 + ξ ^ 2) ^ p)
          (example1PeakSet k) volume :=
        hint.integrableOn.congr_fun_ae (ae_restrict_of_ae hF_ae)
      have hconst_on : IntegrableOn
          (fun _ : ℝ ↦ (1 / (6 * Real.pi ^ 2) : ℝ) * (k : ℝ)⁻¹) (example1PeakSet k) volume := by
        dsimp only [example1PeakSet]; exact integrableOn_const measure_Ico_lt_top.ne
      have hle_int := setIntegral_mono_on hconst_on hint_on hmeas_k fun ξ hξ ↦
        example1PeakSet_integrand_lower_bound hp hk hξ
      have ha_le_b :
          2 * Real.pi / 5 + 8 * Real.pi / 5 * (k : ℝ) - Real.pi / 15 ≤
            2 * Real.pi / 5 + 8 * Real.pi / 5 * (k : ℝ) + Real.pi / 15 := by
        linarith [Real.pi_pos]
      rw [setIntegral_const, smul_eq_mul, example1PeakSet,
        Real.volume_real_Ico_of_le ha_le_b] at hle_int
      have hcalc : (2 * Real.pi / 5 + 8 * Real.pi / 5 * (k : ℝ) + Real.pi / 15 -
          (2 * Real.pi / 5 + 8 * Real.pi / 5 * (k : ℝ) - Real.pi / 15)) *
          ((1 / (6 * Real.pi ^ 2) : ℝ) * (k : ℝ)⁻¹) = (1 / (45 * Real.pi) : ℝ) * (k : ℝ)⁻¹ := by
        have hpi_ne : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
        field_simp; ring
      dsimp only [example1PeakSet]
      linarith
  have hsum : Summable (fun k : ℕ ↦ (1 / (45 * Real.pi) : ℝ) * (k : ℝ)⁻¹) := by
    refine summable_of_sum_le (c := ∫ ξ : ℝ, F ξ) (fun _ ↦ by positivity) fun s ↦ ?_
    calc ∑ k ∈ s, (1 / (45 * Real.pi) : ℝ) * (k : ℝ)⁻¹
      _ ≤ ∑ k ∈ s, ∫ ξ in example1PeakSet k, F ξ := Finset.sum_le_sum fun k _ ↦ hset_ge k
      _ = ∫ ξ in ⋃ k ∈ s, example1PeakSet k, F ξ :=
          (integral_biUnion_finset s
            (fun k _ ↦ (measurableSet_Ico : MeasurableSet (example1PeakSet k)))
            (pairwise_disjoint_example1PeakSet.set_pairwise _) fun _ _ ↦ hint.integrableOn).symm
      _ ≤ ∫ ξ in univ, F ξ :=
          setIntegral_mono_set hint.integrableOn
            (.of_forall fun ξ ↦ show (0 : ℝ) ≤ F ξ from hF_nonneg ξ) (.of_forall (subset_univ _))
      _ = ∫ ξ : ℝ, F ξ := setIntegral_univ
  have hinv_sum : Summable (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
    have hmul := hsum.mul_left (45 * Real.pi)
    have hpi_ne : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    refine hmul.congr fun k ↦ ?_
    field_simp
  exact Real.not_summable_natCast_inv hinv_sum

/-- At the Sobolev regularity index $p = 1$, the discontinuous square-wave source `example1Source`
does not belong to $H^1(\mathbb{R})$. -/
theorem not_memSobolevHp_one_example1Source :
    ¬ MemSobolevHp 1 (realToComplexL2 example1SourceL2) :=
  not_memSobolevHp_example1Source_of_half_le (by norm_num)

/-- Sharp fractional Sobolev regularity characterization: the discontinuous square-wave source
`example1Source` belongs to $H^p(\mathbb{R})$ if and only if $p < 1/2$. -/
theorem memSobolevHp_example1Source_iff {p : ℝ} :
    MemSobolevHp p (realToComplexL2 example1SourceL2) ↔ p < 1 / 2 :=
  ⟨fun h ↦ lt_of_not_ge fun hp ↦ not_memSobolevHp_example1Source_of_half_le hp h,
    memSobolevHp_example1Source_of_lt_half⟩

/-! ### Example 2: Truncated Exponential Source on $[0, 10]$ -/

/-- Benchmark diffusion coefficient $\omega = 1/100$ for the truncated exponential test case. -/
def example2Omega : ℝ := 1 / 100

theorem example2Omega_def : example2Omega = 1 / 100 := by unfold example2Omega; rfl

/-- Benchmark advection coefficient $\beta = 1/2$ for the truncated exponential test case. -/
def example2Beta : ℝ := 1 / 2

theorem example2Beta_def : example2Beta = 1 / 2 := by unfold example2Beta; rfl

/-- Benchmark reaction coefficient $\nu = 151/100$ for the truncated exponential test case. -/
def example2Nu : ℝ := 151 / 100

theorem example2Nu_def : example2Nu = 151 / 100 := by unfold example2Nu; rfl

/-- Benchmark Caputo derivative order $\alpha = 3/10$ for the truncated exponential test case. -/
def example2Alpha : ℝ := 3 / 10

theorem example2Alpha_def : example2Alpha = 3 / 10 := by unfold example2Alpha; rfl

/-- Benchmark interior observation point $x_0 = 10$ for the truncated exponential test case. -/
def example2X0 : ℝ := 10

theorem example2X0_def : example2X0 = 10 := by unfold example2X0; rfl

/-- Truncated exponential benchmark source $f(t) = 6.51 e^{-t} \mathbf{1}_{[0, 10]}(t)$. -/
def example2Source (t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t ≤ 10 then (651 / 100 : ℝ) * Real.exp (-t) else 0

theorem example2Source_def (t : ℝ) :
    example2Source t = if 0 ≤ t ∧ t ≤ 10 then (651 / 100 : ℝ) * Real.exp (-t) else 0 := by
  unfold example2Source; rfl

private lemma example2Source_eq_indicator :
    example2Source =
      (Icc (0 : ℝ) 10).indicator (fun t ↦ (651 / 100 : ℝ) * Real.exp (-t)) := by
  ext t; rw [example2Source_def]; simp only [indicator_apply, mem_Icc]

/-- Continuity of `example2Source` on its support interval $[0, 10]$. -/
theorem continuousOn_example2Source : ContinuousOn example2Source (Icc 0 10) := by
  have hcont : Continuous fun t : ℝ ↦ (651 / 100 : ℝ) * Real.exp (-t) := by fun_prop
  refine hcont.continuousOn.congr fun t ht ↦ ?_
  rw [example2Source_def]; split_ifs with h
  · rfl
  · exact False.elim (h ⟨ht.1, ht.2⟩)

/-- Causal vanishing of `example2Source` on $(-\infty, 0)$. -/
theorem example2Source_of_lt_zero {t : ℝ} (ht : t < 0) : example2Source t = 0 := by
  rw [example2Source_def]; split_ifs with h
  · linarith [h.1]
  · rfl

/-- Vanishing of `example2Source` for $t > 10$. -/
theorem example2Source_of_gt_ten {t : ℝ} (ht : 10 < t) : example2Source t = 0 := by
  rw [example2Source_def]; split_ifs with h
  · linarith [h.2]
  · rfl

/-- Global $L^1(\mathbb{R})$ integrability of `example2Source`. -/
theorem integrable_example2Source : Integrable example2Source volume := by
  rw [example2Source_eq_indicator]
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    ((by fun_prop : Continuous fun t : ℝ ↦ (651 / 100 : ℝ) * Real.exp (-t)).integrableOn_Icc)

/-- Global $L^2(\mathbb{R})$ membership of `example2Source`. -/
theorem memLp_example2Source : MemLp example2Source 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm integrable_example2Source.aestronglyMeasurable]
  have hdom : Integrable ((Icc (0 : ℝ) 10).indicator fun _ ↦ ((651 / 100 : ℝ) ^ 2)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  refine hdom.mono' (integrable_example2Source.aestronglyMeasurable.norm.pow 2)
    (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), example2Source_def]
  simp only [indicator_apply, mem_Icc]
  split_ifs with ht
  · rw [Real.norm_of_nonneg (by positivity)]
    have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    have hle : (651 / 100 : ℝ) * Real.exp (-t) ≤ 651 / 100 := by linarith
    exact pow_le_pow_left₀ (by positivity) hle 2
  · simp

/-- Equivalence class of `example2Source` in $L^2(\mathbb{R}; \mathbb{R})$. -/
def example2SourceL2 : Lp (α := ℝ) ℝ 2 volume :=
  memLp_example2Source.toLp example2Source

theorem example2SourceL2_def : example2SourceL2 = memLp_example2Source.toLp example2Source := by
  unfold example2SourceL2; rfl

/-- The $L^2(\mathbb{R})$ source `example2SourceL2` is nonzero. -/
theorem example2SourceL2_ne_zero : example2SourceL2 ≠ 0 := by
  intro h
  have hsq : ‖realToComplexL2 example2SourceL2‖ ^ 2 = 0 := by
    rw [h, map_zero, norm_zero, zero_pow two_ne_zero]
  rw [norm_sq_Lp_two_eq_integral] at hsq
  have hae : (fun t : ℝ ↦ ‖(realToComplexL2 example2SourceL2 : ℝ → ℂ) t‖ ^ 2) =ᵐ[volume]
      fun t : ℝ ↦ ‖example2Source t‖ ^ 2 := by
    rw [example2SourceL2_def]
    filter_upwards [coeFn_realToComplexL2 (memLp_example2Source.toLp example2Source),
      memLp_example2Source.coeFn_toLp] with t ht1 ht2
    rw [ht1, ht2, Complex.norm_real]
  rw [integral_congr_ae hae] at hsq
  have hint : Integrable (fun t : ℝ ↦ ‖example2Source t‖ ^ 2) volume :=
    memLp_example2Source.integrable_norm_pow two_ne_zero
  have hsub : (1 / 2 : ℝ) ≤ ∫ t in Icc (0 : ℝ) (1 / 2), ‖example2Source t‖ ^ 2 := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc (0 : ℝ) (1 / 2)) volume :=
      integrableOn_const measure_Icc_lt_top.ne
    have hle := setIntegral_mono_on hconst hint.integrableOn measurableSet_Icc fun t ht ↦ by
      have hexp : (1 / 2 : ℝ) ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t), ht.2]
      have hf : 1 ≤ example2Source t := by
        rw [example2Source_def]
        split_ifs with hcond
        · linarith
        · exact False.elim (hcond ⟨ht.1, by linarith [ht.2]⟩)
      rw [Real.norm_of_nonneg (by linarith)]
      nlinarith
    rw [setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hle
    linarith
  have htot : ∫ t in Icc (0 : ℝ) (1 / 2), ‖example2Source t‖ ^ 2 ≤
      ∫ t : ℝ, ‖example2Source t‖ ^ 2 :=
    calc ∫ t in Icc (0 : ℝ) (1 / 2), ‖example2Source t‖ ^ 2
      _ ≤ ∫ t in univ, ‖example2Source t‖ ^ 2 :=
          setIntegral_mono_set hint.integrableOn
            (.of_forall fun _ ↦ show (0 : ℝ) ≤ _ from sq_nonneg _) (.of_forall (subset_univ _))
      _ = ∫ t : ℝ, ‖example2Source t‖ ^ 2 := setIntegral_univ
  linarith

/-- The complexified $L^2(\mathbb{R})$ source `realToComplexL2 example2SourceL2` is nonzero. -/
theorem realToComplexL2_example2SourceL2_ne_zero : realToComplexL2 example2SourceL2 ≠ 0 := by
  simpa using realToComplexL2.injective.ne example2SourceL2_ne_zero

end Papers.arxiv_2604_03055
