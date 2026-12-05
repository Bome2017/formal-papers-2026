module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sie Hendrata Dharmawan (Hendrata Dharmawan) and Peter Chin, "When Is Membership Graded?
Identifiability and Resolution Limits of a Graded Gaussian Mixture Model", arXiv:2611.21863 (v1),
https://arxiv.org/abs/2611.21863. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Papers.arxiv_2611_21863.CumulantsLookalike

import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Integral.Scheffe
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Beta.Symmetric
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# The Gaussian End, Effective Sample Size, and Kurtosis Regimes

This module formalizes Section 5 (`\label{sec:gauss}`) and the corresponding proofs in Appendix B
(`\label{app:hard}`) of Dharmawan and Chin, *When Is Membership Graded? Identifiability and
Resolution Limits of a Graded Gaussian Mixture Model* (`arXiv:2611.21863v1`).

## Main definitions

- `Papers.arxiv_2611_21863.nGauss`: the effective sample size against the variance-matched Gaussian,
  `n_Gauss(θ) = (2 KL(f_θ ‖ N(0, v)))⁻¹` where `v = symVar s r t`.
- `Papers.arxiv_2611_21863.fixedVarSeparation`: the separation `s_r = √(r (2v - t²) + (v - t²))`
  that holds the marginal variance fixed at `v` as concentration `r` varies.

## Main results

- `Papers.arxiv_2611_21863.klDiv_symG2M2_gaussian_pos`,
  `Papers.arxiv_2611_21863.klDiv_symG2M2_gaussian_ne_top`, `Papers.arxiv_2611_21863.nGauss_pos`:
  strict positivity and finiteness of `KL(f_θ ‖ N(0, v))` and positivity of `nGauss s r t`
  for all `r > 0`, `t > 0`.
- `Papers.arxiv_2611_21863.tendsto_tvDist_centered_betaMeasure_gaussianReal_atTop`: total-variation
  central limit theorem `√(2r + 1) (2U_r - 1) → N(0, 1)` as `r → ∞`.
- `Papers.arxiv_2611_21863.tendsto_tvDist_symG2M2Measure_gaussianReal_of_tendsto`,
  `liminf_test_symG2M2Measure_gaussianEnd` (`prop:gauss-end`): convergence in
  total variation along the fixed-variance curve `(s_{r_k}, r_k, t)` to `N(0, v)` and the
  asymptotic testing lower bound `1 - (1/2) √(n / n_Gauss(θ))`.
- `Papers.arxiv_2611_21863.excessKurtosis_fixedVar_sub_isBigO_atTop`,
  `Papers.arxiv_2611_21863.excessKurtosis_fixedSep_sub_isBigO_atTop` (`prop:scaling`): the
  `O(r⁻¹)` fixed-variance kurtosis expansion `3(2 - ρ)(3ρ - 2)/(4r) + O(r⁻²)` and the `O(r⁻²)`
  fixed-separation expansion `(6 d² + 3/2) / r² + O(r⁻³)`.

## Source correspondence

- `sections/gaussian_end.tex` (`\label{sec:gauss}`,
  `\label{prop:gauss-end}`, `\label{prop:scaling}`).
- `sections/appendix_proofs.tex` (`\label{app:hard}`).
-/

public section

noncomputable section

open Asymptotics Filter InformationTheory MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2611_21863

/-! ### Effective Gaussian sample size `nGauss` and fixed-variance curve `fixedVarSeparation` -/

/-- Effective sample size for distinguishing `symG2M2Measure s r t` from the variance-matched
Gaussian `N(0, symVar s r t)`: `n_Gauss(θ) = (2 KL(f_θ ‖ N(0, v)))⁻¹`. -/
def nGauss (s r t : ℝ) : ℝ :=
  1 / (2 * (klDiv (symG2M2Measure s r t) (gaussianReal 0 (Real.toNNReal (symVar s r t)))).toReal)

/-- Unfolding lemma for `nGauss`. -/
theorem nGauss_def (s r t : ℝ) :
    nGauss s r t =
      1 / (2 *
        (klDiv (symG2M2Measure s r t) (gaussianReal 0 (Real.toNNReal (symVar s r t)))).toReal) :=
  (rfl)

/-- Half-separation `s_r = √(r (2v - t²) + (v - t²))` along the fixed-variance curve at variance
`v` and noise standard deviation `t`. -/
def fixedVarSeparation (v t r : ℝ) : ℝ :=
  √(r * (2 * v - t ^ 2) + (v - t ^ 2))

/-- Unfolding lemma for `fixedVarSeparation`. -/
theorem fixedVarSeparation_def (v t r : ℝ) :
    fixedVarSeparation v t r = √(r * (2 * v - t ^ 2) + (v - t ^ 2)) :=
  (rfl)

/-- When the radicand `r (2v - t²) + (v - t²)` is nonnegative, `fixedVarSeparation v t r` squares
to it. -/
theorem fixedVarSeparation_sq_of_nonneg {v t r : ℝ}
    (h : 0 ≤ r * (2 * v - t ^ 2) + (v - t ^ 2)) :
    (fixedVarSeparation v t r) ^ 2 = r * (2 * v - t ^ 2) + (v - t ^ 2) :=
  Real.sq_sqrt h

/-- When `t² < 2v` and `(t² - v) / (2v - t²) ≤ r`, the radicand is nonnegative and
`fixedVarSeparation v t r` squares to `r (2v - t²) + (v - t²)`. -/
theorem fixedVarSeparation_sq {v t r : ℝ} (hvt : t ^ 2 < 2 * v)
    (hr : (t ^ 2 - v) / (2 * v - t ^ 2) ≤ r) :
    (fixedVarSeparation v t r) ^ 2 = r * (2 * v - t ^ 2) + (v - t ^ 2) := by
  apply fixedVarSeparation_sq_of_nonneg
  have hden : 0 < 2 * v - t ^ 2 := sub_pos.mpr hvt
  have hmul : t ^ 2 - v ≤ r * (2 * v - t ^ 2) := (div_le_iff₀ hden).mp hr
  linarith

/-- Along the fixed-variance curve, `symVar (fixedVarSeparation v t r) r t = v` whenever
`r > 0` and the radicand is nonnegative. -/
theorem symVar_fixedVarSeparation {v t r : ℝ} (hr : 0 < r)
    (h : 0 ≤ r * (2 * v - t ^ 2) + (v - t ^ 2)) :
    symVar (fixedVarSeparation v t r) r t = v := by
  rw [symVar_def, fixedVarSeparation_sq_of_nonneg h]
  have hr21 : 2 * r + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- For `r > 0` and nondegenerate `(s, t)`, the variance satisfies `t² < 2 symVar s r t`. -/
theorem sq_lt_two_mul_symVar {s r t : ℝ} (hr : 0 < r) (hst : t ≠ 0 ∨ s ≠ 0) :
    t ^ 2 < 2 * symVar s r t := by
  rw [symVar_def]
  have hr21 : 0 < 2 * r + 1 := by positivity
  rw [← mul_div_assoc, lt_div_iff₀ hr21]
  have hpos : 0 < 2 * s ^ 2 + t ^ 2 := by
    rcases hst with ht | hs
    · exact add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero ht)
    · exact add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg t)
  nlinarith

/-! ### Positivity and finiteness of `KL(f_θ ‖ N(0, v))` and `nGauss` -/

private lemma cumulant_gaussianReal_four (v : ℝ≥0) :
    cumulant (gaussianReal 0 v) 4 = 0 := by
  have hcgf : cgf id (gaussianReal 0 v) = fun z : ℝ ↦ ((v : ℝ) / 2) * z ^ 2 := by
    ext z
    have hm := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) z
    simp only [cgf, hm, zero_mul, zero_add, Real.log_exp]
    ring
  rw [cumulant_def, hcgf]
  have hd1 : deriv (fun z : ℝ ↦ ((v : ℝ) / 2) * z ^ 2) = fun z : ℝ ↦ (v : ℝ) * z := by
    ext z
    have h := ((hasDerivAt_pow 2 z).const_mul ((v : ℝ) / 2)).deriv
    simpa [mul_assoc] using h.trans (by ring)
  have hd2 : deriv (fun z : ℝ ↦ (v : ℝ) * z) = fun _ : ℝ ↦ (v : ℝ) := by ext z; simp
  have hd3 : deriv (fun _ : ℝ ↦ (v : ℝ)) = (0 : ℝ → ℝ) := by
    ext z; exact deriv_const z (v : ℝ)
  rw [iteratedDeriv_succ', hd1, iteratedDeriv_succ', hd2, iteratedDeriv_succ', hd3,
    iteratedDeriv_succ', deriv_zero, iteratedDeriv_zero]
  rfl

/-- For `r > 0` and `t > 0`, `symG2M2Measure s r t` is never equal to the variance-matched Gaussian
`N(0, symVar s r t)`: equality would force `κ₄ = 0`, hence `t² < v`, while the MGF of the mixture
is bounded by `exp(|s| z + t² z² / 2) < exp(v z² / 2)` for large `z`. -/
theorem symG2M2Measure_ne_gaussianReal {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    symG2M2Measure s r t ≠ gaussianReal 0 (Real.toNNReal (symVar s r t)) := by
  intro heq
  let v := symVar s r t
  have hv_pos : 0 < v := symVar_pos hr (Or.inl ht.ne')
  have hκ4 : symKappa4 s r t = 0 := by
    have hc := congrArg (fun μ : Measure ℝ ↦ cumulant μ 4) heq
    rw [cumulant_symG2M2Measure_four hr, cumulant_gaussianReal_four] at hc
    exact hc
  have hnum : -6 * s ^ 4 + 12 * r * s ^ 2 * t ^ 2 + 3 * r * t ^ 4 = 0 := by
    rw [symKappa4_def, div_eq_zero_iff] at hκ4
    exact hκ4.resolve_right (by positivity)
  have hs_gt : 2 * r * t ^ 2 < s ^ 2 := by
    have hfact : 6 * s ^ 2 * (s ^ 2 - 2 * r * t ^ 2) = 3 * r * t ^ 4 := by linarith
    have hrhs : 0 < 3 * r * t ^ 4 := by positivity
    have hdiff_pos : 0 < s ^ 2 - 2 * r * t ^ 2 :=
      pos_of_mul_pos_right (by linarith : 0 < 6 * s ^ 2 * (s ^ 2 - 2 * r * t ^ 2)) (by positivity)
    linarith
  have hvt : t ^ 2 < v := by
    have hr21 : 0 < 2 * r + 1 := by positivity
    rw [show v = (s ^ 2 + (r + 1) * t ^ 2) / (2 * r + 1) from symVar_def s r t,
      lt_div_iff₀ hr21]
    nlinarith
  have hδ : 0 < (v - t ^ 2) / 2 := by linarith
  let z : ℝ := (2 * |s| + 1) / ((v - t ^ 2) / 2)
  have hz_pos : 0 < z := by positivity
  have hmgf_eq : mgf id (symG2M2Measure s r t) z =
      mgf id (gaussianReal 0 (Real.toNNReal v)) z := by rw [heq]
  have hgauss : mgf id (gaussianReal 0 (Real.toNNReal v)) z = Real.exp (v * z ^ 2 / 2) := by
    simpa [Real.coe_toNNReal _ hv_pos.le] using
      congrFun (mgf_id_gaussianReal (μ := 0) (v := Real.toNNReal v)) z
  have hmix : mgf id (symG2M2Measure s r t) z ≤ Real.exp (|s| * z + t ^ 2 * z ^ 2 / 2) := by
    let _ := isProbabilityMeasureBeta hr hr
    let βW : Measure ℝ := (betaMeasure r r).map (fun u ↦ -1 + 2 * u)
    have hprobW : IsProbabilityMeasure βW :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
    rw [mgf_symG2M2Measure hr z]
    have hle : (fun w : ℝ ↦ Real.exp (s * z * w + t ^ 2 * z ^ 2 * (1 + w ^ 2) / 4)) ≤ᵐ[βW]
        fun _ ↦ Real.exp (|s| * z + t ^ 2 * z ^ 2 / 2) := by
      refine (ae_map_iff (by fun_prop) (by measurability)).2 ?_
      filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure r r] with u hu
      have hw : |-1 + 2 * u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hw2 : (-1 + 2 * u) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hw]
      have h1 : s * z * (-1 + 2 * u) ≤ |s| * z := by
        calc
          s * z * (-1 + 2 * u) ≤ |s * z * (-1 + 2 * u)| := le_abs_self _
          _ = |s| * |z| * |-1 + 2 * u| := by rw [abs_mul, abs_mul]
          _ ≤ |s| * z * 1 := by rw [abs_of_pos hz_pos]; gcongr
          _ = |s| * z := mul_one _
      have h2 : t ^ 2 * z ^ 2 * (1 + (-1 + 2 * u) ^ 2) / 4 ≤ t ^ 2 * z ^ 2 / 2 := by
        have hnn : 0 ≤ t ^ 2 * z ^ 2 := by positivity
        nlinarith
      exact Real.exp_le_exp.mpr (by linarith)
    have hint1 : Integrable (fun w : ℝ ↦ Real.exp (s * z * w + t ^ 2 * z ^ 2 * (1 + w ^ 2) / 4))
        βW := by
      refine (integrable_const (Real.exp (|s| * z + t ^ 2 * z ^ 2 / 2))).mono' (by fun_prop) ?_
      filter_upwards [hle] with w hw
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hw
    calc
      ∫ w, Real.exp (s * z * w + t ^ 2 * z ^ 2 * (1 + w ^ 2) / 4) ∂βW
        ≤ ∫ _, Real.exp (|s| * z + t ^ 2 * z ^ 2 / 2) ∂βW :=
          integral_mono_ae hint1 (integrable_const _) hle
      _ = Real.exp (|s| * z + t ^ 2 * z ^ 2 / 2) := by simp [integral_const, probReal_univ]
  have hlt : |s| * z + t ^ 2 * z ^ 2 / 2 < v * z ^ 2 / 2 := by
    have hmul : (v - t ^ 2) / 2 * z = 2 * |s| + 1 := by
      dsimp [z]; rw [mul_div_cancel₀ _ hδ.ne']
    have hmul2 : (v - t ^ 2) / 2 * z ^ 2 = (2 * |s| + 1) * z := by
      calc (v - t ^ 2) / 2 * z ^ 2 = ((v - t ^ 2) / 2 * z) * z := by ring
        _ = (2 * |s| + 1) * z := by rw [hmul]
    have hlt2 : |s| * z < (2 * |s| + 1) * z := by nlinarith [abs_nonneg s, hz_pos]
    have hdiff : v * z ^ 2 / 2 - t ^ 2 * z ^ 2 / 2 = (v - t ^ 2) / 2 * z ^ 2 := by ring
    linarith
  have hexp_lt := Real.exp_lt_exp.mpr hlt
  linarith [hmgf_eq, hgauss, hmix, hexp_lt]

/-- For `r > 0` and `t > 0`, the Kullback–Leibler divergence
`KL(symG2M2Measure s r t ‖ N(0, symVar s r t))` is strictly positive. -/
theorem klDiv_symG2M2_gaussian_pos {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    0 < klDiv (symG2M2Measure s r t) (gaussianReal 0 (Real.toNNReal (symVar s r t))) := by
  let _ := isProbabilityMeasure_symG2M2Measure (s := s) (r := r) (t := t) hr
  refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
  rw [klDiv_eq_zero_iff] at h0
  exact symG2M2Measure_ne_gaussianReal hr ht h0

private lemma llr_withDensity_ofReal_ae {f g : ℝ → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_pos : ∀ x, 0 < f x) (hg_pos : ∀ x, 0 < g x) :
    llr (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) =ᵐ[
      volume.withDensity fun x ↦ ENNReal.ofReal (f x)]
      fun x ↦ Real.log (f x) - Real.log (g x) := by
  let μ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  let ν := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
  have hμv : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hvν : volume ≪ ν :=
    absolutelyContinuous_withDensity_ofReal hg_meas.aemeasurable (ae_of_all _ hg_pos)
  have hμν : μ ≪ ν := hμv.trans hvν
  have hrn_prod := Measure.rnDeriv_mul_rnDeriv (κ := ν) hμv
  have hrn_μ := Measure.rnDeriv_withDensity volume hf_meas.ennreal_ofReal
  have hrn_ν := Measure.rnDeriv_withDensity volume hg_meas.ennreal_ofReal
  have hinv_ν : (ν.rnDeriv volume)⁻¹ =ᵐ[volume] volume.rnDeriv ν := by
    filter_upwards [Measure.inv_rnDeriv hvν] with x hx
    simp only [Pi.inv_apply] at hx ⊢
    rw [← hx, inv_inv]
  filter_upwards [hμν.ae_le hrn_prod, hμv.ae_le hrn_μ, hμv.ae_le hrn_ν,
    hμv.ae_le hinv_ν] with x hprod hfx hgx hinv
  have hfx' : μ.rnDeriv ν x = ENNReal.ofReal (f x) * (ENNReal.ofReal (g x))⁻¹ := by
    rw [← hprod, Pi.mul_apply, hfx, ← hinv, Pi.inv_apply, hgx]
  rw [llr, hfx', ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (hf_pos x).le, ENNReal.toReal_ofReal (hg_pos x).le,
    Real.log_mul (hf_pos x).ne' (inv_ne_zero (hg_pos x).ne'), Real.log_inv, sub_eq_add_neg]

private lemma symG2M2Density_le_const {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) (x : ℝ) :
    symG2M2Density s r t x ≤ (√(2 * π * (t ^ 2 / 2)))⁻¹ := by
  let _ := isProbabilityMeasureBeta hr hr
  rw [symG2M2Density_def, g2m2Density_def]
  have hle :
      (fun u ↦ gaussianPDFReal (u * s + (1 - u) * -s) (condVar t t u) x) ≤ᵐ[betaMeasure r r]
        fun _ ↦ (√(2 * π * (t ^ 2 / 2)))⁻¹ := by
    filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure r r] with u hu
    have hcv : t ^ 2 / 2 ≤ (condVar t t u : ℝ) := by
      rw [coe_condVar_sym]; nlinarith [sq_nonneg (2 * u - 1), sq_nonneg t]
    have hinv : (√(2 * π * (condVar t t u : ℝ)))⁻¹ ≤ (√(2 * π * (t ^ 2 / 2)))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hcv (by positivity)))
    have hexp : Real.exp (-(x - (u * s + (1 - u) * -s)) ^ 2 / (2 * (condVar t t u : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    rw [gaussianPDFReal_def]
    exact (mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) hexp).trans hinv
  calc
    ∫ u, gaussianPDFReal (u * s + (1 - u) * -s) (condVar t t u) x ∂(betaMeasure r r)
      ≤ ∫ _, (√(2 * π * (t ^ 2 / 2)))⁻¹ ∂(betaMeasure r r) :=
        integral_mono_ae (integrable_gaussianPDFReal_cond_betaMeasure hr hr ht ht x)
          (integrable_const _) hle
    _ = (√(2 * π * (t ^ 2 / 2)))⁻¹ := by simp [integral_const, probReal_univ]

private lemma symG2M2Density_ge_exp_neg_sq {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) (x : ℝ) :
    (√(2 * π * t ^ 2))⁻¹ * Real.exp (-((2 * x ^ 2 + 2 * s ^ 2) / t ^ 2)) ≤
      symG2M2Density s r t x := by
  let _ := isProbabilityMeasureBeta hr hr
  rw [symG2M2Density_def, g2m2Density_def]
  have hge :
      (fun _ ↦ (√(2 * π * t ^ 2))⁻¹ * Real.exp (-((2 * x ^ 2 + 2 * s ^ 2) / t ^ 2))) ≤ᵐ[
        betaMeasure r r]
        fun u ↦ gaussianPDFReal (u * s + (1 - u) * -s) (condVar t t u) x := by
    filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure r r] with u hu
    have hcv_ge : t ^ 2 / 2 ≤ (condVar t t u : ℝ) := by
      rw [coe_condVar_sym]; nlinarith [sq_nonneg (2 * u - 1), sq_nonneg t]
    have hcv_pos : 0 < (condVar t t u : ℝ) := lt_of_lt_of_le (by positivity) hcv_ge
    have hcv_le : (condVar t t u : ℝ) ≤ t ^ 2 := by
      simpa [max_self] using condVar_le_max (σ₁ := t) (σ₂ := t) hu
    have hinv : (√(2 * π * t ^ 2))⁻¹ ≤ (√(2 * π * (condVar t t u : ℝ)))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (mul_pos (by positivity) hcv_pos))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hcv_le (by positivity)))
    have hmean_sq : (x - (u * s + (1 - u) * -s)) ^ 2 ≤ 2 * x ^ 2 + 2 * s ^ 2 := by
      have hw : (-1 + 2 * u) ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
      have h1 : (u * s + (1 - u) * -s) ^ 2 ≤ s ^ 2 := by
        have heq : u * s + (1 - u) * -s = s * (-1 + 2 * u) := by ring
        rw [heq, mul_pow]; nlinarith [sq_nonneg s]
      nlinarith [sq_nonneg (x + (u * s + (1 - u) * -s))]
    have hexp_arg : -((2 * x ^ 2 + 2 * s ^ 2) / t ^ 2) ≤
        -(x - (u * s + (1 - u) * -s)) ^ 2 / (2 * (condVar t t u : ℝ)) := by
      rw [neg_div, neg_le_neg_iff]
      exact div_le_div₀ (by positivity) hmean_sq (by positivity) (by linarith)
    rw [gaussianPDFReal_def]
    exact mul_le_mul hinv (Real.exp_le_exp.mpr hexp_arg) (Real.exp_nonneg _)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  calc
    (√(2 * π * t ^ 2))⁻¹ * Real.exp (-((2 * x ^ 2 + 2 * s ^ 2) / t ^ 2))
      = ∫ _, (√(2 * π * t ^ 2))⁻¹ * Real.exp (-((2 * x ^ 2 + 2 * s ^ 2) / t ^ 2))
          ∂(betaMeasure r r) := by
          simp [integral_const, probReal_univ]
    _ ≤ ∫ u, gaussianPDFReal (u * s + (1 - u) * -s) (condVar t t u) x ∂(betaMeasure r r) :=
          integral_mono_ae (integrable_const _)
            (integrable_gaussianPDFReal_cond_betaMeasure hr hr ht ht x) hge

/-- For `r > 0` and `t > 0`, the Kullback–Leibler divergence
`KL(symG2M2Measure s r t ‖ N(0, symVar s r t))` is finite. -/
theorem klDiv_symG2M2_gaussian_ne_top {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    klDiv (symG2M2Measure s r t) (gaussianReal 0 (Real.toNNReal (symVar s r t))) ≠ ∞ := by
  let _ := isProbabilityMeasure_symG2M2Measure (s := s) (r := r) (t := t) hr
  let v := symVar s r t
  have hv_pos : 0 < v := symVar_pos hr (Or.inl ht.ne')
  let v₀ : ℝ≥0 := Real.toNNReal v
  have hv₀_ne : v₀ ≠ 0 := (Real.toNNReal_pos.mpr hv_pos).ne'
  have hv₀_coe : (v₀ : ℝ) = v := Real.coe_toNNReal v hv_pos.le
  let f : ℝ → ℝ := symG2M2Density s r t
  let g : ℝ → ℝ := gaussianPDFReal 0 v₀
  have hf_meas : Measurable f := (continuous_symG2M2Density hr ht).measurable
  have hg_meas : Measurable g := measurable_gaussianPDFReal 0 v₀
  have hf_pos : ∀ x, 0 < f x := symG2M2Density_pos hr ht
  have hg_pos : ∀ x, 0 < g x := fun x ↦ gaussianPDFReal_pos 0 v₀ x hv₀_ne
  have hμ_eq : symG2M2Measure s r t = volume.withDensity fun x ↦ ENNReal.ofReal (f x) :=
    symG2M2Measure_eq_withDensity hr ht
  have hν_eq : gaussianReal 0 v₀ = volume.withDensity fun x ↦ ENNReal.ofReal (g x) := by
    rw [gaussianReal_of_var_ne_zero 0 hv₀_ne]; rfl
  let _ : IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
    rw [← hμ_eq]; infer_instance
  let _ : IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) := by
    rw [← hν_eq]; infer_instance
  have hμν : symG2M2Measure s r t ≪ gaussianReal 0 v₀ := by
    rw [hμ_eq, hν_eq]
    exact (withDensity_absolutelyContinuous _ _).trans
      (absolutelyContinuous_withDensity_ofReal hg_meas.aemeasurable (ae_of_all _ hg_pos))
  refine klDiv_ne_top hμν ?_
  have hllr : llr (symG2M2Measure s r t) (gaussianReal 0 v₀) =ᵐ[symG2M2Measure s r t]
      fun x ↦ Real.log (f x) - Real.log (g x) := by
    rw [hμ_eq, hν_eq]; exact llr_withDensity_ofReal_ae hf_meas hg_meas hf_pos hg_pos
  rw [integrable_congr hllr]
  have hx2 : Integrable (fun x : ℝ ↦ x ^ 2) (symG2M2Measure s r t) := by
    rw [symG2M2Measure_def]; exact integrable_pow_g2m2Measure hr hr 2
  have hlog_g : Integrable (fun x ↦ Real.log (g x)) (symG2M2Measure s r t) := by
    have hg_eq : (fun x ↦ Real.log (g x)) =
        fun x ↦ Real.log ((√(2 * π * v))⁻¹) - (2 * v)⁻¹ * x ^ 2 := by
      ext x
      simp only [g, gaussianPDFReal, sub_zero, hv₀_coe]
      rw [Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')
        (Real.exp_ne_zero _), Real.log_exp]
      ring
    rw [hg_eq]
    exact (integrable_const _).sub (hx2.const_mul _)
  have hlog_f : Integrable (fun x ↦ Real.log (f x)) (symG2M2Measure s r t) := by
    let C₁ : ℝ := Real.log ((√(2 * π * (t ^ 2 / 2)))⁻¹)
    let C₂ : ℝ := Real.log ((√(2 * π * t ^ 2))⁻¹) - 2 * s ^ 2 / t ^ 2
    let D : ℝ := 2 / t ^ 2
    refine ((integrable_const (|C₁| + |C₂|)).add (hx2.const_mul D)).mono' ?_ ?_
    · exact ((continuous_symG2M2Density hr ht).log fun x ↦ (hf_pos x).ne').aestronglyMeasurable
    · filter_upwards with x
      have hup : Real.log (f x) ≤ C₁ :=
        Real.log_le_log (hf_pos x) (symG2M2Density_le_const hr ht x)
      have hlo : C₂ - D * x ^ 2 ≤ Real.log (f x) := by
        have h1 := Real.log_le_log (by positivity) (symG2M2Density_ge_exp_neg_sq (s := s) hr ht x)
        rw [Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')
          (Real.exp_ne_zero _), Real.log_exp] at h1
        have heq : Real.log (√(2 * π * t ^ 2))⁻¹ + -((2 * x ^ 2 + 2 * s ^ 2) / t ^ 2) =
            C₂ - D * x ^ 2 := by dsimp [C₂, D]; ring
        linarith
      rw [Real.norm_eq_abs, abs_le]
      dsimp only [Pi.add_apply]
      have hD : 0 ≤ D * x ^ 2 := mul_nonneg (by positivity) (sq_nonneg x)
      constructor <;> linarith [abs_nonneg C₁, neg_abs_le C₂, le_abs_self C₁, abs_nonneg C₂]
  exact hlog_f.sub hlog_g

/-- For `r > 0` and `t > 0`, the effective Gaussian sample size `nGauss s r t` is strictly
positive. -/
theorem nGauss_pos {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) : 0 < nGauss s r t := by
  rw [nGauss_def]
  have hpos : 0 <
      (klDiv (symG2M2Measure s r t) (gaussianReal 0 (Real.toNNReal (symVar s r t)))).toReal :=
    ENNReal.toReal_pos (klDiv_symG2M2_gaussian_pos hr ht).ne'
      (klDiv_symG2M2_gaussian_ne_top hr ht)
  positivity

/-! ### Total-variation central limit theorem for symmetric Beta laws -/

/-- Lebesgue density of the standardized symmetric Beta law `√(2r + 1) (2U_r - 1)`. -/
def stdBetaDensity (r y : ℝ) : ℝ :=
  if |y| < √(2 * r + 1) then
    (√(2 * r + 1) * beta (1 / 2) r)⁻¹ * (1 - y ^ 2 / (2 * r + 1)) ^ (r - 1)
  else 0

/-- Unfolding lemma for `stdBetaDensity`. -/
theorem stdBetaDensity_def (r y : ℝ) :
    stdBetaDensity r y =
      if |y| < √(2 * r + 1) then
        (√(2 * r + 1) * beta (1 / 2) r)⁻¹ * (1 - y ^ 2 / (2 * r + 1)) ^ (r - 1)
      else 0 :=
  (rfl)

theorem stdBetaDensity_nonneg {r : ℝ} (hr : 0 < r) (y : ℝ) : 0 ≤ stdBetaDensity r y := by
  rw [stdBetaDensity_def]
  split_ifs with hy
  · have h2r1 : 0 < 2 * r + 1 := by positivity
    have hb : 0 < beta (1 / 2) r := beta_pos (by norm_num) hr
    have hbase : 0 ≤ 1 - y ^ 2 / (2 * r + 1) := by
      have hsq : y ^ 2 < 2 * r + 1 := by
        simpa [Real.sq_sqrt h2r1.le] using sq_lt_sq' (abs_lt.mp hy).1 (abs_lt.mp hy).2
      rw [sub_nonneg, div_le_one h2r1]
      exact hsq.le
    exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) hb.le))
      (Real.rpow_nonneg hbase _)
  · exact le_rfl

private lemma measurable_stdBetaDensity (r : ℝ) : Measurable (stdBetaDensity r) := by
  unfold stdBetaDensity
  refine Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const) ?_
    measurable_const
  exact Measurable.mul measurable_const
    ((measurable_const.sub (measurable_id.pow_const 2 |>.div_const _)).pow_const _)

/-- Law of `√(2r + 1) (2U - 1)` for `U ~ Beta(r, r)` as a density-weighted Lebesgue measure. -/
theorem map_centered_sqrt_betaMeasure_eq_withDensity {r : ℝ} (hr : 0 < r) :
    (betaMeasure r r).map (fun u ↦ √(2 * r + 1) * (-1 + 2 * u)) =
      volume.withDensity fun y ↦ ENNReal.ofReal (stdBetaDensity r y) := by
  have h2r1 : 0 < 2 * r + 1 := by positivity
  let c := √(2 * r + 1)
  have hc : 0 < c := Real.sqrt_pos.mpr h2r1
  have hcomp :
      (betaMeasure r r).map (fun u ↦ c * (-1 + 2 * u)) =
        ((betaMeasure r r).map (fun u ↦ -1 + 2 * u)).map (fun z ↦ 0 + c * z) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; ext u; simp
  rw [hcomp, TauCeti.Probability.betaMeasure_map_centered_eq_withDensity r,
    TauCeti.Probability.map_affine_withDensity_volume _ hc.ne']
  congr 1
  ext y
  rw [TauCeti.Probability.affineDensity_apply, sub_zero, abs_of_pos hc]
  by_cases hy : |y| < c
  · have hyc : y / c ∈ Ioo (-1 : ℝ) 1 := by
      rw [abs_lt] at hy
      exact ⟨(lt_div_iff₀ hc).mpr (by linarith), (div_lt_iff₀ hc).mpr (by linarith)⟩
    rw [Set.indicator_of_mem hyc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
      stdBetaDensity_def, ite_eq_left hy]
    congr 1
    rw [div_pow, Real.sq_sqrt h2r1.le]
    ring
  · have hyc : y / c ∉ Ioo (-1 : ℝ) 1 := fun ⟨h1, h2⟩ ↦ hy (abs_lt.mpr
      ⟨by linarith [(lt_div_iff₀ hc).mp h1], by linarith [(div_lt_iff₀ hc).mp h2]⟩)
    rw [Set.indicator_of_notMem hyc, mul_zero, stdBetaDensity_def, ite_eq_right hy,
      ENNReal.ofReal_zero]

private lemma integrable_and_integral_of_withDensity_prob {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hprob : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) :
    Integrable f ∧ ∫ x, f x = 1 := by
  have hmass : ∫⁻ x, ENNReal.ofReal (f x) = 1 := by
    have h := measure_univ (μ := volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  have hint := (integrable_toReal_of_lintegral_ne_top hf_meas.ennreal_ofReal.aemeasurable
    (by rw [hmass]; exact ENNReal.one_ne_top)).congr
    (ae_of_all _ fun x ↦ ENNReal.toReal_ofReal (hf_nn x))
  have hof : ENNReal.ofReal (∫ x, f x) = ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf_nn), hmass, ENNReal.ofReal_one]
  exact ⟨hint, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf_nn) zero_le_one).mp hof⟩

private lemma integrable_stdBetaDensity {r : ℝ} (hr : 0 < r) :
    Integrable (stdBetaDensity r) := by
  let _ := isProbabilityMeasureBeta hr hr
  have hprob :
      IsProbabilityMeasure ((betaMeasure r r).map (fun u ↦ √(2 * r + 1) * (-1 + 2 * u))) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  rw [map_centered_sqrt_betaMeasure_eq_withDensity hr] at hprob
  exact (integrable_and_integral_of_withDensity_prob (measurable_stdBetaDensity r)
    (stdBetaDensity_nonneg hr) hprob).1

private lemma integral_stdBetaDensity {r : ℝ} (hr : 0 < r) :
    ∫ y, stdBetaDensity r y = 1 := by
  let _ := isProbabilityMeasureBeta hr hr
  have hprob :
      IsProbabilityMeasure ((betaMeasure r r).map (fun u ↦ √(2 * r + 1) * (-1 + 2 * u))) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  rw [map_centered_sqrt_betaMeasure_eq_withDensity hr] at hprob
  exact (integrable_and_integral_of_withDensity_prob (measurable_stdBetaDensity r)
    (stdBetaDensity_nonneg hr) hprob).2

private lemma abs_log_Gamma_sub_stirling_le {x : ℝ} (hx : 0 < x) :
    |Real.log (Real.Gamma x) - ((x - 1 / 2) * Real.log x - x + Real.log (2 * π) / 2)| ≤
      2 / x := by
  have h := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := (x : ℂ)) (δ := π / 2)
    (by positivity) (by linarith [Real.pi_pos])
    (by rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]; linarith [Real.pi_pos])
    (Complex.ofReal_ne_zero.mpr hx.ne')
  have hΓ : ‖Complex.Gamma (x : ℂ)‖ = Real.Gamma x := by
    rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.Gamma_pos_of_pos hx)]
  have hnorm : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  simpa [hΓ, hnorm, Real.cos_pi_div_two, abs_of_pos hx] using h

private lemma tendsto_sqrt_two_mul_add_one_mul_beta_atTop :
    Tendsto (fun r : ℝ ↦ √(2 * r + 1) * beta (1 / 2) r) atTop (𝓝 √(2 * π)) := by
  have hlog_ratio :
      Tendsto (fun r : ℝ ↦
        Real.log (√(2 * r + 1) * Real.Gamma r / Real.Gamma (r + 1 / 2)))
        atTop (𝓝 (Real.log √2)) := by
    let E : ℝ → ℝ := fun x ↦
      Real.log (Real.Gamma x) - ((x - 1 / 2) * Real.log x - x + Real.log (2 * π) / 2)
    have hE : Tendsto E atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have h2div : Tendsto (fun x : ℝ ↦ 2 / x) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h2div
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      dsimp only [E]
      simpa [Real.norm_eq_abs] using abs_log_Gamma_sub_stirling_le hx
    have hE' : Tendsto (fun r : ℝ ↦ E (r + 1 / 2)) atTop (𝓝 0) :=
      hE.comp (tendsto_id.atTop_add tendsto_const_nhds)
    have h12 : Tendsto (fun r : ℝ ↦ (1 / 2 : ℝ) * Real.log (2 + 1 / r)) atTop
        (𝓝 ((1 / 2 : ℝ) * Real.log 2)) := by
      refine Tendsto.const_mul _ ((continuousAt_log (by norm_num)).tendsto.comp ?_)
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    have hlog1 : Tendsto (fun r : ℝ ↦ r * Real.log (1 + (1 / 2) / r)) atTop (𝓝 (1 / 2)) :=
      tendsto_mul_log_one_add_div_atTop (1 / 2)
    have hsum := (h12.add ((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hlog1)).add (hE.sub hE')
    rw [show (1 / 2 : ℝ) * Real.log 2 + (1 / 2 - 1 / 2) + (0 - 0) = Real.log √2 by
      rw [Real.log_sqrt (by norm_num)]; ring] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have h2r1 : 0 < 2 * r + 1 := by positivity
    have hΓr : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
    have hΓr12 : 0 < Real.Gamma (r + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
    rw [Real.log_div (mul_pos (Real.sqrt_pos.mpr h2r1) hΓr).ne' hΓr12.ne',
      Real.log_mul (Real.sqrt_pos.mpr h2r1).ne' hΓr.ne', Real.log_sqrt h2r1.le]
    have h1 : Real.log (2 * r + 1) = Real.log r + Real.log (2 + 1 / r) := by
      rw [← Real.log_mul hr.ne' (by positivity)]; congr 1; field_simp
    have h2 : Real.log (r + 1 / 2) = Real.log r + Real.log (1 + (1 / 2) / r) := by
      rw [← Real.log_mul hr.ne' (by positivity)]; congr 1; field_simp
    dsimp only [E]
    rw [h1, h2]; ring
  have hexp := (Real.continuous_exp.tendsto _).comp hlog_ratio
  have hratio :
      Tendsto (fun r : ℝ ↦ √(2 * r + 1) * Real.Gamma r / Real.Gamma (r + 1 / 2))
        atTop (𝓝 √2) := by
    rw [Function.comp_def, Real.exp_log (by positivity)] at hexp
    refine hexp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact Real.exp_log (div_pos (mul_pos (Real.sqrt_pos.mpr (by positivity))
      (Real.Gamma_pos_of_pos hr)) (Real.Gamma_pos_of_pos (by positivity)))
  have hmul := hratio.const_mul √π
  rw [← Real.sqrt_mul Real.pi_pos.le, mul_comm π 2] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r _
  rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq, add_comm r (1 / 2)]; ring

/-- Pointwise convergence of the standardized symmetric Beta density to the standard Gaussian
density (`gaussianPDFReal 0 1`). -/
theorem tendsto_stdBetaDensity_atTop (y : ℝ) :
    Tendsto (fun r : ℝ ↦ stdBetaDensity r y) atTop (𝓝 (gaussianPDFReal 0 1 y)) := by
  have hc_inv :
      Tendsto (fun r : ℝ ↦ (√(2 * r + 1) * beta (1 / 2) r)⁻¹) atTop (𝓝 (√(2 * π))⁻¹) :=
    tendsto_sqrt_two_mul_add_one_mul_beta_atTop.inv₀ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hexp_arg :
      Tendsto (fun r : ℝ ↦ (r - 1) * Real.log (1 + (-y ^ 2) / (2 * r + 1))) atTop
        (𝓝 (-(y ^ 2 / 2))) := by
    have hhalf : Tendsto (fun r : ℝ ↦ (r - 1) / (2 * r + 1)) atTop (𝓝 (1 / 2 : ℝ)) := by
      have h : Tendsto (fun r : ℝ ↦ (1 - 1 / r) / (2 + 1 / r)) atTop (𝓝 ((1 - 0) / (2 + 0))) :=
        (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)).div
          ((tendsto_const_nhds (x := (2 : ℝ))).add (tendsto_const_nhds.div_atTop tendsto_id))
          (by norm_num)
      norm_num at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      field_simp
    have hlog :
        Tendsto (fun r : ℝ ↦ (2 * r + 1) * Real.log (1 + (-y ^ 2) / (2 * r + 1))) atTop
          (𝓝 (-y ^ 2)) :=
      (tendsto_mul_log_one_add_div_atTop (-y ^ 2)).comp
        ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds)
    have hprod := hhalf.mul hlog
    rw [show (1 / 2 : ℝ) * (-y ^ 2) = -(y ^ 2 / 2) by ring] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have h2r1 : 2 * r + 1 ≠ 0 := by positivity
    field_simp
  have hpow :
      Tendsto (fun r : ℝ ↦ (1 - y ^ 2 / (2 * r + 1)) ^ (r - 1)) atTop
        (𝓝 (Real.exp (-(y ^ 2 / 2)))) := by
    refine ((Real.continuous_exp.tendsto _).comp hexp_arg).congr' ?_
    filter_upwards [eventually_gt_atTop (y ^ 2)] with r hr
    have h2r1 : 0 < 2 * r + 1 := by linarith [sq_nonneg y]
    have hpos : 0 < 1 - y ^ 2 / (2 * r + 1) := by rw [sub_pos, div_lt_one h2r1]; linarith
    dsimp only [Function.comp_apply]
    rw [Real.rpow_def_of_pos hpos,
      show 1 - y ^ 2 / (2 * r + 1) = 1 + (-y ^ 2) / (2 * r + 1) by ring, mul_comm]
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  refine (hc_inv.mul hpow).congr' ?_
  filter_upwards [eventually_gt_atTop (y ^ 2)] with r hr
  have hy : |y| < √(2 * r + 1) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg y) (by linarith [sq_nonneg y])
  rw [stdBetaDensity_def, ite_eq_left hy]

/-- Total variation distance between two measures given by nonnegative integrable Lebesgue densities
is at most twice the `L¹` distance of their densities. -/
theorem tvDist_withDensity_ofReal_le {f g : ℝ → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f) (hg_int : Integrable g) :
    tvDist (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
      (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) ≤ 2 * ∫ x, |f x - g x| := by
  let μ₁ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  let μ₂ := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
  have hfin1 : ∫⁻ x, ENNReal.ofReal (f x) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn)]
    exact ENNReal.ofReal_ne_top
  have hfin2 : ∫⁻ x, ENNReal.ofReal (g x) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)]
    exact ENNReal.ofReal_ne_top
  let _ : IsFiniteMeasure μ₁ := isFiniteMeasure_withDensity hfin1
  let _ : IsFiniteMeasure μ₂ := isFiniteMeasure_withDensity hfin2
  let c : ℝ≥0∞ := ENNReal.ofReal (∫ x, |f x - g x|)
  have hle_side : ∀ {p q : ℝ → ℝ}, Measurable p → Measurable q → (∀ x, 0 ≤ p x) →
      (∀ x, 0 ≤ q x) → Integrable p → Integrable q → ∀ A, MeasurableSet A →
      volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) A ≤
        volume.withDensity (fun x ↦ ENNReal.ofReal (q x)) A +
          ENNReal.ofReal (∫ x, |p x - q x|) := by
    intro p q hp hq hp0 hq0 hp_int hq_int A hA
    rw [withDensity_apply _ hA, withDensity_apply _ hA]
    have hpt : ∀ x, ENNReal.ofReal (p x) ≤ ENNReal.ofReal (q x) + ENNReal.ofReal |p x - q x| := by
      intro x
      rw [← ENNReal.ofReal_add (hq0 x) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (p x - q x)])
    have hof : ∫⁻ x, ENNReal.ofReal |p x - q x| = ENNReal.ofReal (∫ x, |p x - q x|) := by
      simpa only [Pi.sub_apply] using (ofReal_integral_eq_lintegral_ofReal (hp_int.sub hq_int).abs
        (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
    calc
      ∫⁻ x in A, ENNReal.ofReal (p x)
        ≤ ∫⁻ x in A, (ENNReal.ofReal (q x) + ENNReal.ofReal |p x - q x|) :=
          setLIntegral_mono' hA fun x _ ↦ hpt x
      _ = (∫⁻ x in A, ENNReal.ofReal (q x)) + ∫⁻ x in A, ENNReal.ofReal |p x - q x| :=
          lintegral_add_left hq.ennreal_ofReal _
      _ ≤ (∫⁻ x in A, ENNReal.ofReal (q x)) + ∫⁻ x, ENNReal.ofReal |p x - q x| :=
          add_le_add le_rfl (setLIntegral_le_lintegral _ _)
      _ = (∫⁻ x in A, ENNReal.ofReal (q x)) + ENNReal.ofReal (∫ x, |p x - q x|) := by rw [hof]
  have h1 : ∀ A, MeasurableSet A → μ₁ A ≤ μ₂ A + c :=
    hle_side hf_meas hg_meas hf_nn hg_nn hf_int hg_int
  have h2 : ∀ A, MeasurableSet A → μ₂ A ≤ μ₁ A + c := by
    intro A hA
    have h := hle_side hg_meas hf_meas hg_nn hf_nn hg_int hf_int A hA
    rwa [show (fun x ↦ |g x - f x|) = fun x ↦ |f x - g x| from funext fun x ↦ abs_sub_comm _ _]
      at h
  have hetv : etvDist μ₁ μ₂ ≤ c + c := etvDist_le_of_forall_le_add h1 h2
  rw [← two_mul] at hetv
  have htv := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hetv
  simpa [tvDist, c, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)] using htv

private lemma tendsto_L1_of_tendsto_density_ae {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → ℝ → ℝ} {g : ℝ → ℝ}
    (hf_nn : ∀ i, 0 ≤ᵐ[volume] f i) (hf_int : ∀ i, Integrable (f i))
    (hf_one : ∀ i, ∫ x, f i x = 1)
    (hg_int : Integrable g) (hg_one : ∫ x, g x = 1)
    (hlim : ∀ᵐ x ∂volume, Tendsto (fun i ↦ f i x) l (𝓝 (g x))) :
    Tendsto (fun i ↦ ∫ x, |f i x - g x|) l (𝓝 0) := by
  have hint_lim : Tendsto (fun i ↦ ∫ x, f i x) l (𝓝 (∫ x, g x)) := by
    simp_rw [hf_one, hg_one]; exact tendsto_const_nhds
  simpa [Real.norm_eq_abs] using
    tendsto_integral_norm_sub_of_tendsto_integral hf_int hg_int hf_nn hlim hint_lim

private lemma tendsto_L1_stdBetaDensity_atTop :
    Tendsto (fun r : ℝ ↦ ∫ y, |stdBetaDensity r y - gaussianPDFReal 0 1 y|) atTop (𝓝 0) := by
  let f : ℝ → ℝ → ℝ := fun r y ↦ if 0 < r then stdBetaDensity r y else gaussianPDFReal 0 1 y
  have hL1 : Tendsto (fun r : ℝ ↦ ∫ y, |f r y - gaussianPDFReal 0 1 y|) atTop (𝓝 0) := by
    refine tendsto_L1_of_tendsto_density_ae ?_ ?_ ?_ (integrable_gaussianPDFReal 0 1)
      (integral_gaussianPDFReal_eq_one 0 one_ne_zero) ?_
    · exact fun r ↦ ae_of_all _ fun y ↦ by
        dsimp only [f]; split_ifs with hr
        · exact stdBetaDensity_nonneg hr y
        · exact gaussianPDFReal_nonneg 0 1 y
    · exact fun r ↦ by
        dsimp only [f]; split_ifs with hr
        · exact integrable_stdBetaDensity hr
        · exact integrable_gaussianPDFReal 0 1
    · exact fun r ↦ by
        dsimp only [f]; split_ifs with hr
        · exact integral_stdBetaDensity hr
        · exact integral_gaussianPDFReal_eq_one 0 one_ne_zero
    · exact ae_of_all _ fun y ↦ (tendsto_stdBetaDensity_atTop y).congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr; simp [f, ite_eq_left hr])
  refine hL1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp [f, hr]

/-- **Symmetric Beta total-variation CLT:** As `r → ∞`, the standardized symmetric Beta law
`√(2r + 1) (2U_r - 1)` converges in total variation to `N(0, 1)`. -/
theorem tendsto_tvDist_centered_betaMeasure_gaussianReal_atTop :
    Tendsto (fun r : ℝ ↦
      tvDist ((betaMeasure r r).map (fun u ↦ √(2 * r + 1) * (-1 + 2 * u)))
        (gaussianReal 0 1))
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ tvDist_nonneg) ?_
    (by simpa using tendsto_L1_stdBetaDensity_atTop.const_mul 2)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hgauss :
      gaussianReal 0 1 = volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]; rfl
  rw [map_centered_sqrt_betaMeasure_eq_withDensity hr, hgauss]
  exact tvDist_withDensity_ofReal_le (measurable_stdBetaDensity r) (measurable_gaussianPDFReal 0 1)
    (stdBetaDensity_nonneg hr) (gaussianPDFReal_nonneg 0 1)
    (integrable_stdBetaDensity hr) (integrable_gaussianPDFReal 0 1)

/-! ### The Gaussian end (`prop:gauss-end`) -/

private def condVarScaled (t c y : ℝ) : ℝ≥0 :=
  Real.toNNReal (t ^ 2 * (1 + (y / c) ^ 2) / 2)

private lemma coe_condVarScaled (t c y : ℝ) :
    (condVarScaled t c y : ℝ) = t ^ 2 * (1 + (y / c) ^ 2) / 2 :=
  Real.coe_toNNReal _ (by positivity)

private lemma continuous_condVarScaled (t c : ℝ) : Continuous (condVarScaled t c) := by
  unfold condVarScaled; fun_prop

private lemma continuous_gaussianPDFReal_condVarScaled (m t c x : ℝ) (ht : 0 < t) :
    Continuous fun y : ℝ ↦ gaussianPDFReal (m * y) (condVarScaled t c y) x := by
  unfold gaussianPDFReal
  simp_rw [coe_condVarScaled]
  refine Continuous.mul ?_ (Real.continuous_exp.comp ?_)
  · exact (Continuous.sqrt (by fun_prop)).inv₀ fun y ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  · exact (by fun_prop : Continuous fun y : ℝ ↦ -(x - m * y) ^ 2).div (by fun_prop)
      fun y ↦ by positivity

private lemma symG2M2Density_fixedVar_eq_integral {v t r : ℝ} (hr : 0 < r) (ht : 0 < t)
    (x : ℝ) :
    symG2M2Density (fixedVarSeparation v t r) r t x =
      ∫ y, gaussianPDFReal (fixedVarSeparation v t r / √(2 * r + 1) * y)
          (condVarScaled t (√(2 * r + 1)) y) x
        ∂((betaMeasure r r).map (fun u ↦ √(2 * r + 1) * (-1 + 2 * u))) := by
  let _ := isProbabilityMeasureBeta hr hr
  have hc : √(2 * r + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [symG2M2Density_def, g2m2Density_def,
    integral_map (by fun_prop)
      (continuous_gaussianPDFReal_condVarScaled _ t _ x ht).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  have hmean :
      u * fixedVarSeparation v t r + (1 - u) * -fixedVarSeparation v t r =
        fixedVarSeparation v t r / √(2 * r + 1) * (√(2 * r + 1) * (-1 + 2 * u)) := by
    field_simp; ring
  have hvar : condVar t t u = condVarScaled t (√(2 * r + 1)) (√(2 * r + 1) * (-1 + 2 * u)) := by
    refine NNReal.eq ?_
    rw [coe_condVar_sym, coe_condVarScaled]
    have hdiv : √(2 * r + 1) * (-1 + 2 * u) / √(2 * r + 1) = -1 + 2 * u := by field_simp
    rw [hdiv]; ring
  rw [hmean, hvar]

private lemma gaussianPDFReal_eq_integral_gaussianReal {v t : ℝ} (hv : 0 < v) (ht : 0 < t)
    (hvt : t ^ 2 < 2 * v) (x : ℝ) :
    gaussianPDFReal 0 (Real.toNNReal v) x =
      ∫ y, gaussianPDFReal (√(v - t ^ 2 / 2) * y) (NNReal.mk (t ^ 2 / 2) (by positivity)) x
        ∂(gaussianReal 0 1) := by
  let a : ℝ := √(v - t ^ 2 / 2)
  let v₂ : ℝ := t ^ 2 / 2
  have hv₂ : 0 < v₂ := by positivity
  have ha2 : a ^ 2 = v - v₂ := Real.sq_sqrt (by linarith)
  have hgauss :
      gaussianReal 0 1 = volume.withDensity fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 1 y) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]; rfl
  rw [hgauss, integral_withDensity_eq_integral_toReal_smul
    ((measurable_gaussianPDFReal 0 1).ennreal_ofReal)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hquad : ∀ y : ℝ,
      -(x - a * y) ^ 2 / (2 * v₂) - y ^ 2 / 2 =
        -(x ^ 2 / (2 * v)) - (v / (2 * v₂)) * (y - a * x / v) ^ 2 := by
    intro y
    have hv0 : v ≠ 0 := hv.ne'
    have hv₂0 : v₂ ≠ 0 := hv₂.ne'
    have hv_eq : v = a ^ 2 + v₂ := by linarith
    field_simp
    rw [hv_eq]
    ring
  have hint_eq :
      (fun y : ℝ ↦ (ENNReal.ofReal (gaussianPDFReal 0 1 y)).toReal •
          gaussianPDFReal (a * y) (NNReal.mk v₂ (by positivity)) x) =
        fun y : ℝ ↦
          ((√(2 * π) * √(2 * π * v₂))⁻¹ * Real.exp (-(x ^ 2 / (2 * v)))) *
            Real.exp (-(v / (2 * v₂)) * (y - a * x / v) ^ 2) := by
    ext y
    rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 y), smul_eq_mul,
      TauCeti.Probability.gaussianPDFReal_zero_one, gaussianPDFReal_def, NNReal.coe_mk]
    calc
      (√(2 * π))⁻¹ * Real.exp (-(y ^ 2 / 2)) *
          ((√(2 * π * v₂))⁻¹ * Real.exp (-(x - a * y) ^ 2 / (2 * v₂)))
        = (√(2 * π) * √(2 * π * v₂))⁻¹ *
            (Real.exp (-(x - a * y) ^ 2 / (2 * v₂)) * Real.exp (-(y ^ 2 / 2))) := by
          rw [mul_inv]; ring
      _ = ((√(2 * π) * √(2 * π * v₂))⁻¹ * Real.exp (-(x ^ 2 / (2 * v)))) *
            Real.exp (-(v / (2 * v₂)) * (y - a * x / v) ^ 2) := by
          rw [← Real.exp_add, show -(x - a * y) ^ 2 / (2 * v₂) + -(y ^ 2 / 2) =
            -(x ^ 2 / (2 * v)) + -(v / (2 * v₂)) * (y - a * x / v) ^ 2 by
              have := hquad y; linarith,
            Real.exp_add]
          ring
  rw [hint_eq, integral_const_mul, integral_sub_right_eq_self
    (fun y : ℝ ↦ Real.exp (-(v / (2 * v₂)) * y ^ 2)) (a * x / v), integral_gaussian]
  have hcoef :
      (√(2 * π) * √(2 * π * v₂))⁻¹ * √(π / (v / (2 * v₂))) = (√(2 * π * v))⁻¹ := by
    have h2pi_sq : √(2 * π * (2 * π * v₂)) = 2 * π * √v₂ := by
      rw [show 2 * π * (2 * π * v₂) = (2 * π) ^ 2 * v₂ by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have h1 : √(2 * π) * √(2 * π * v₂) = 2 * π * √v₂ := by
      rw [← Real.sqrt_mul (by positivity), h2pi_sq]
    have h2 : √(π / (v / (2 * v₂))) = √(2 * π) * √v₂ / √v := by
      rw [show π / (v / (2 * v₂)) = (2 * π) * v₂ / v by field_simp,
        Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
    have h3 : √(2 * π * v) = √(2 * π) * √v := Real.sqrt_mul (by positivity) _
    have h2pi_sq' : √(2 * π) * √(2 * π) = 2 * π := Real.mul_self_sqrt (by positivity)
    have hv₂_pos : √v₂ ≠ 0 := (Real.sqrt_pos.mpr hv₂).ne'
    have h2pi_pos : √(2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hv_pos : √v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    rw [h1, h2, h3]
    calc
      (2 * π * √v₂)⁻¹ * (√(2 * π) * √v₂ / √v)
        = (√(2 * π) * √(2 * π) * √v₂)⁻¹ * (√(2 * π) * √v₂ / √v) := by rw [h2pi_sq']
      _ = (√(2 * π) * √v)⁻¹ := by field_simp
  calc
    gaussianPDFReal 0 (Real.toNNReal v) x
      = (√(2 * π * v))⁻¹ * Real.exp (-(x ^ 2 / (2 * v))) := by
          simp only [gaussianPDFReal_def, sub_zero, Real.coe_toNNReal v hv.le]; ring_nf
    _ = ((√(2 * π) * √(2 * π * v₂))⁻¹ * Real.exp (-(x ^ 2 / (2 * v)))) *
          √(π / (v / (2 * v₂))) := by
          rw [← hcoef]; ring

private lemma abs_integral_sub_withDensity_le {p q g : ℝ → ℝ} {B : ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q) (hg_meas : Measurable g)
    (hp_nn : ∀ y, 0 ≤ p y) (hq_nn : ∀ y, 0 ≤ q y)
    (hp_int : Integrable p) (hq_int : Integrable q)
    (hg_bound : ∀ y, 0 ≤ g y ∧ g y ≤ B) :
    |∫ y, g y ∂(volume.withDensity fun y ↦ ENNReal.ofReal (p y)) -
      ∫ y, g y ∂(volume.withDensity fun y ↦ ENNReal.ofReal (q y))| ≤ B * ∫ y, |p y - q y| := by
  have h1_int : Integrable (fun y ↦ p y * g y) := by
    refine (hp_int.const_mul B).mono' (hp_meas.mul hg_meas).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn y), abs_of_nonneg (hg_bound y).1,
      mul_comm B]
    exact mul_le_mul_of_nonneg_left (hg_bound y).2 (hp_nn y)
  have h2_int : Integrable (fun y ↦ q y * g y) := by
    refine (hq_int.const_mul B).mono' (hq_meas.mul hg_meas).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_nn y), abs_of_nonneg (hg_bound y).1,
      mul_comm B]
    exact mul_le_mul_of_nonneg_left (hg_bound y).2 (hq_nn y)
  have hint1 :
      ∫ y, g y ∂(volume.withDensity fun y ↦ ENNReal.ofReal (p y)) = ∫ y, p y * g y := by
    rw [integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (hp_nn y), smul_eq_mul]
  have hint2 :
      ∫ y, g y ∂(volume.withDensity fun y ↦ ENNReal.ofReal (q y)) = ∫ y, q y * g y := by
    rw [integral_withDensity_eq_integral_toReal_smul hq_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (hq_nn y), smul_eq_mul]
  rw [hint1, hint2, ← integral_sub h1_int h2_int]
  calc
    |∫ y, (p y * g y - q y * g y)|
      ≤ ∫ y, |p y * g y - q y * g y| := abs_integral_le_integral_abs
    _ ≤ ∫ y, B * |p y - q y| := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          ((hp_int.sub hq_int).abs.const_mul B) ?_
        filter_upwards with y
        rw [← sub_mul, abs_mul, abs_of_nonneg (hg_bound y).1, mul_comm]
        exact mul_le_mul_of_nonneg_right (hg_bound y).2 (abs_nonneg _)
    _ = B * ∫ y, |p y - q y| := integral_const_mul _ _

/-- Pointwise convergence of the marginal density along the fixed-variance curve `(s_{r_k}, r_k, t)`
to the variance-matched Gaussian density `N(0, v)` (`prop:gauss-end`). -/
theorem tendsto_symG2M2Density_fixedVar_atTop {v t : ℝ} (hv : 0 < v) (ht : 0 < t)
    (hvt : t ^ 2 < 2 * v) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) (x : ℝ) :
    Tendsto (fun k ↦ symG2M2Density (fixedVarSeparation v t (r k)) (r k) t x) atTop
      (𝓝 (gaussianPDFReal 0 (Real.toNNReal v) x)) := by
  let a_inf : ℝ := √(v - t ^ 2 / 2)
  let B : ℝ := (√(2 * π * (t ^ 2 / 2)))⁻¹
  let g_k : ℕ → ℝ → ℝ := fun k y ↦
    gaussianPDFReal (fixedVarSeparation v t (r k) / √(2 * r k + 1) * y)
      (condVarScaled t (√(2 * r k + 1)) y) x
  let g_inf : ℝ → ℝ := fun y ↦
    gaussianPDFReal (a_inf * y) (NNReal.mk (t ^ 2 / 2) (by positivity)) x
  have hg_bound : ∀ k y, 0 ≤ g_k k y ∧ g_k k y ≤ B := by
    intro k y
    refine ⟨gaussianPDFReal_nonneg _ _ _, ?_⟩
    dsimp only [g_k, B, gaussianPDFReal]
    rw [coe_condVarScaled]
    have hv_ge : t ^ 2 / 2 ≤ t ^ 2 * (1 + (y / √(2 * r k + 1)) ^ 2) / 2 := by
      have hsq : 0 ≤ (y / √(2 * r k + 1)) ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg t]
    have hinv : (√(2 * π * (t ^ 2 * (1 + (y / √(2 * r k + 1)) ^ 2) / 2)))⁻¹ ≤
        (√(2 * π * (t ^ 2 / 2)))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hv_ge (by positivity)))
    have hexp :
        Real.exp (-(x - fixedVarSeparation v t (r k) / √(2 * r k + 1) * y) ^ 2 /
          (2 * (t ^ 2 * (1 + (y / √(2 * r k + 1)) ^ 2) / 2))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    exact (mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) hexp).trans hinv
  have ha_lim :
      Tendsto (fun k ↦ fixedVarSeparation v t (r k) / √(2 * r k + 1)) atTop (𝓝 a_inf) := by
    have hsq :
        Tendsto (fun k ↦ (fixedVarSeparation v t (r k) / √(2 * r k + 1)) ^ 2) atTop
          (𝓝 (v - t ^ 2 / 2)) := by
      have hrat :
          Tendsto (fun k ↦ ((2 * v - t ^ 2) + (v - t ^ 2) / r k) / (2 + 1 / r k))
            atTop (𝓝 (((2 * v - t ^ 2) + 0) / (2 + 0))) :=
        (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hr)).div
          ((tendsto_const_nhds (x := (2 : ℝ))).add (tendsto_const_nhds.div_atTop hr)) (by norm_num)
      rw [show ((2 * v - t ^ 2) + 0) / (2 + 0) = v - t ^ 2 / 2 by ring] at hrat
      refine hrat.congr' ?_
      filter_upwards [hr.eventually_ge_atTop (max 1 ((t ^ 2 - v) / (2 * v - t ^ 2)))] with k hk
      have hk1 : 1 ≤ r k := le_trans (le_max_left _ _) hk
      have hkr : (t ^ 2 - v) / (2 * v - t ^ 2) ≤ r k := le_trans (le_max_right _ _) hk
      have h2r1 : 0 < 2 * r k + 1 := by linarith
      rw [div_pow, fixedVarSeparation_sq hvt hkr, Real.sq_sqrt h2r1.le]
      field_simp
    refine hsq.sqrt.congr' ?_
    filter_upwards [hr.eventually_gt_atTop 0] with k _
    exact Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hg_pt : ∀ y, Tendsto (fun k ↦ g_k k y) atTop (𝓝 (g_inf y)) := by
    intro y
    have hmean := ha_lim.mul_const y
    have hvar :
        Tendsto (fun k ↦ t ^ 2 * (1 + (y / √(2 * r k + 1)) ^ 2) / 2) atTop (𝓝 (t ^ 2 / 2)) := by
      have hdiv : Tendsto (fun k ↦ y / √(2 * r k + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp
          ((hr.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds))
      simpa using ((tendsto_const_nhds (x := t ^ 2)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add (hdiv.pow 2))).div_const 2
    have harg :
        Tendsto (fun k ↦
            -(x - fixedVarSeparation v t (r k) / √(2 * r k + 1) * y) ^ 2 /
              (2 * (t ^ 2 * (1 + (y / √(2 * r k + 1)) ^ 2) / 2))) atTop
          (𝓝 (-(x - a_inf * y) ^ 2 / (2 * (t ^ 2 / 2)))) :=
      ((tendsto_const_nhds.sub hmean).pow 2).neg.div (hvar.const_mul 2) (by positivity)
    have hnum := (Real.continuous_exp.tendsto _).comp harg
    have hden :
        Tendsto (fun k ↦ (√(2 * π * (t ^ 2 * (1 + (y / √(2 * r k + 1)) ^ 2) / 2)))⁻¹) atTop
          (𝓝 (√(2 * π * (t ^ 2 / 2)))⁻¹) :=
      ((hvar.const_mul (2 * π)).sqrt).inv₀ (Real.sqrt_pos.mpr (by positivity)).ne'
    refine (hden.mul hnum).congr fun k ↦ ?_
    simp only [g_k, gaussianPDFReal, coe_condVarScaled, Function.comp_apply]
  have hterm1 :
      Tendsto (fun k ↦ ∫ y, g_k k y ∂((betaMeasure (r k) (r k)).map
          (fun u ↦ √(2 * r k + 1) * (-1 + 2 * u))) -
        ∫ y, g_k k y ∂(gaussianReal 0 1)) atTop (𝓝 0) := by
    have hL1 := tendsto_L1_stdBetaDensity_atTop.comp hr
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using hL1.const_mul B)
    filter_upwards [hr.eventually_gt_atTop 0] with k hk
    have hgauss :
        gaussianReal 0 1 = volume.withDensity fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 1 y) := by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]; rfl
    rw [map_centered_sqrt_betaMeasure_eq_withDensity hk, hgauss, Real.norm_eq_abs]
    exact abs_integral_sub_withDensity_le (measurable_stdBetaDensity (r k))
      (measurable_gaussianPDFReal 0 1)
      (continuous_gaussianPDFReal_condVarScaled _ t _ x ht).measurable
      (stdBetaDensity_nonneg hk) (gaussianPDFReal_nonneg 0 1)
      (integrable_stdBetaDensity hk) (integrable_gaussianPDFReal 0 1) (hg_bound k)
  have hterm2 :
      Tendsto (fun k ↦ ∫ y, g_k k y ∂(gaussianReal 0 1)) atTop
        (𝓝 (∫ y, g_inf y ∂(gaussianReal 0 1))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B) ?_ (integrable_const B) ?_ ?_
    · exact fun k ↦ (continuous_gaussianPDFReal_condVarScaled _ t _ x ht).aestronglyMeasurable
    · exact fun k ↦ Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (hg_bound k y).1]; exact (hg_bound k y).2
    · exact ae_of_all _ hg_pt
  have hsum := hterm1.add hterm2
  rw [zero_add, ← gaussianPDFReal_eq_integral_gaussianReal hv ht hvt x] at hsum
  refine hsum.congr' ?_
  filter_upwards [hr.eventually_gt_atTop 0] with k hk
  rw [symG2M2Density_fixedVar_eq_integral hk ht x]
  dsimp only [g_k]; ring

/-- **Gaussian-end convergence in total variation (`prop:gauss-end`):** Fix `v > 0`, `t > 0` with
`t² < 2v`, and `r_k → ∞`. Along the fixed-variance curve `(fixedVarSeparation v t (r k), r k, t)`,
`symG2M2Measure` converges in total variation to `N(0, v)`. -/
theorem tendsto_tvDist_symG2M2Measure_gaussianReal_of_tendsto {v t : ℝ} (hv : 0 < v) (ht : 0 < t)
    (hvt : t ^ 2 < 2 * v) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    Tendsto (fun k ↦
      tvDist (symG2M2Measure (fixedVarSeparation v t (r k)) (r k) t)
        (gaussianReal 0 (Real.toNNReal v)))
      atTop (𝓝 0) := by
  have hv_ne : Real.toNNReal v ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  let f : ℕ → ℝ → ℝ := fun k x ↦
    if 0 < r k then symG2M2Density (fixedVarSeparation v t (r k)) (r k) t x
    else gaussianPDFReal 0 (Real.toNNReal v) x
  have hf_meas (k : ℕ) : Measurable (f k) := by
    dsimp only [f]; split_ifs with hk
    · exact (continuous_symG2M2Density hk ht).measurable
    · exact measurable_gaussianPDFReal 0 (Real.toNNReal v)
  have hf_nn (k : ℕ) : ∀ x, 0 ≤ f k x := fun x ↦ by
    dsimp only [f]; split_ifs with hk
    · exact symG2M2Density_nonneg _ _ _ _
    · exact gaussianPDFReal_nonneg _ _ _
  have hf_int_one (k : ℕ) : Integrable (f k) ∧ ∫ x, f k x = 1 := by
    dsimp only [f]; split_ifs with hk
    · let _ := isProbabilityMeasure_symG2M2Measure
        (s := fixedVarSeparation v t (r k)) (r := r k) (t := t) hk
      have hprob : IsProbabilityMeasure
          (volume.withDensity fun x ↦ ENNReal.ofReal
            (symG2M2Density (fixedVarSeparation v t (r k)) (r k) t x)) := by
        rw [← symG2M2Measure_eq_withDensity hk ht]; infer_instance
      exact integrable_and_integral_of_withDensity_prob
        (continuous_symG2M2Density hk ht).measurable (symG2M2Density_nonneg _ _ _) hprob
    · exact ⟨integrable_gaussianPDFReal 0 (Real.toNNReal v),
        integral_gaussianPDFReal_eq_one 0 hv_ne⟩
  have hL1 := tendsto_L1_of_tendsto_density_ae (fun k ↦ ae_of_all _ (hf_nn k))
    (fun k ↦ (hf_int_one k).1) (fun k ↦ (hf_int_one k).2)
    (integrable_gaussianPDFReal 0 (Real.toNNReal v))
    (integral_gaussianPDFReal_eq_one 0 hv_ne)
    (ae_of_all _ fun x ↦ (tendsto_symG2M2Density_fixedVar_atTop hv ht hvt hr x).congr' (by
      filter_upwards [hr.eventually_gt_atTop 0] with k hk; simp [f, hk]))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ tvDist_nonneg) ?_
    (by simpa using hL1.const_mul 2)
  filter_upwards [hr.eventually_gt_atTop 0] with k hk
  have hgauss :
      gaussianReal 0 (Real.toNNReal v) =
        volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 (Real.toNNReal v) x) := by
    rw [gaussianReal_of_var_ne_zero 0 hv_ne]; rfl
  rw [symG2M2Measure_eq_withDensity (s := fixedVarSeparation v t (r k)) hk ht, hgauss]
  have hle := tvDist_withDensity_ofReal_le
    (by simpa [f, hk] using hf_meas k) (measurable_gaussianPDFReal 0 (Real.toNNReal v))
    (symG2M2Density_nonneg _ _ _) (gaussianPDFReal_nonneg _ _)
    (by simpa [f, hk] using (hf_int_one k).1) (integrable_gaussianPDFReal 0 (Real.toNNReal v))
  refine hle.trans_eq ?_
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [f, hk, ↓reduceIte]

/-- Continuous-parameter version of `tendsto_tvDist_symG2M2Measure_gaussianReal_of_tendsto`:
as `r → ∞` in `ℝ`, `symG2M2Measure (fixedVarSeparation v t r) r t → N(0, v)` in total
variation (`prop:gauss-end`). -/
theorem tendsto_tvDist_symG2M2Measure_gaussianReal_atTop {v t : ℝ} (hv : 0 < v) (ht : 0 < t)
    (hvt : t ^ 2 < 2 * v) :
    Tendsto (fun r : ℝ ↦
      tvDist (symG2M2Measure (fixedVarSeparation v t r) r t)
        (gaussianReal 0 (Real.toNNReal v)))
      atTop (𝓝 0) :=
  Filter.tendsto_iff_seq_tendsto.mpr fun _ hr ↦
    tendsto_tvDist_symG2M2Measure_gaussianReal_of_tendsto hv ht hvt hr

private lemma measure_pi_fin_zero_eq {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Measure.pi (fun _ : Fin 0 ↦ μ) = Measure.pi (fun _ : Fin 0 ↦ ν) := by
  ext s _
  by_cases h0 : (Fin.elim0 : Fin 0 → α) ∈ s
  · have hs_univ : s = Set.univ := by
      ext f
      simp only [Set.mem_univ, iff_true]
      convert h0 using 1
    subst hs_univ; simp
  · have hs_empty : s = ∅ := by
      ext f
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hf; apply h0
      convert hf using 1
    subst hs_empty; simp

private lemma klDiv_map_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  let _ : IsFiniteMeasure (μ.map e) := Measure.isFiniteMeasure_map μ e
  let _ : IsFiniteMeasure (ν.map e) := Measure.isFiniteMeasure_map ν e
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rw [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable] at h
  simpa using h

private lemma klDiv_pi_const {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    klDiv (Measure.pi (fun _ : Fin n ↦ μ)) (Measure.pi (fun _ : Fin n ↦ ν)) = n * klDiv μ ν := by
  induction n with
  | zero => rw [measure_pi_fin_zero_eq μ ν, klDiv_self, Nat.cast_zero, zero_mul]
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0)
    have hmp1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).map_eq
    have hmp2 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0).map_eq
    rw [← klDiv_map_equiv e, hmp1, hmp2, TauCeti.klDiv_prod_prod, ih]
    push_cast; ring

private lemma etvDist_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → β} (hf : Measurable f) :
    etvDist (μ.map f) (ν.map f) ≤ etvDist μ ν := by
  let c : ℝ≥0∞ := (etvDist μ ν) / 2
  have h2c : 2 * c = etvDist μ ν := by
    dsimp only [c]; rw [mul_comm, ENNReal.div_mul_cancel two_ne_zero (by norm_num)]
  have hev := (etvDist_le_two_mul_iff (μ := μ) (ν := ν) (by simp)).mp h2c.symm.le
  rw [← h2c]
  refine (etvDist_le_two_mul_iff (μ := μ.map f) (ν := ν.map f) (by simp)).mpr fun A hA ↦ ?_
  rw [Measure.map_apply hf hA, Measure.map_apply hf hA]
  exact hev (f ⁻¹' A) (hf hA)

private lemma etvDist_map_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    etvDist (μ.map e) (ν.map e) = etvDist μ ν := by
  refine le_antisymm (etvDist_map_le e.measurable) ?_
  have h := etvDist_map_le (μ := μ.map e) (ν := ν.map e) e.symm.measurable
  rw [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable] at h
  simpa using h

private lemma etvDist_prod_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ ν₁ : Measure α) (μ₂ ν₂ : Measure β)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    etvDist (μ₁.prod μ₂) (ν₁.prod ν₂) ≤ etvDist μ₁ ν₁ + etvDist μ₂ ν₂ := by
  have h1 : etvDist (μ₁.prod μ₂) (ν₁.prod μ₂) ≤ etvDist μ₁ ν₁ := by
    let c : ℝ≥0∞ := etvDist μ₁ ν₁ / 2
    have h2c : 2 * c = etvDist μ₁ ν₁ := by
      dsimp only [c]; rw [mul_comm, ENNReal.div_mul_cancel two_ne_zero (by norm_num)]
    have hev := (etvDist_le_two_mul_iff (μ := μ₁) (ν := ν₁) (by simp)).mp h2c.symm.le
    rw [← h2c]
    refine (etvDist_le_two_mul_iff (μ := μ₁.prod μ₂) (ν := ν₁.prod μ₂) (by simp)).mpr fun A hA ↦ ?_
    rw [Measure.prod_apply_symm hA, Measure.prod_apply_symm hA]
    calc
      ∫⁻ y, μ₁ ((fun x ↦ (x, y)) ⁻¹' A) ∂μ₂
        ≤ ∫⁻ y, (ν₁ ((fun x ↦ (x, y)) ⁻¹' A) + c) ∂μ₂ :=
          lintegral_mono fun y ↦ hev _ (measurable_prodMk_right hA)
      _ = (∫⁻ y, ν₁ ((fun x ↦ (x, y)) ⁻¹' A) ∂μ₂) + c := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have h2 : etvDist (ν₁.prod μ₂) (ν₁.prod ν₂) ≤ etvDist μ₂ ν₂ := by
    let c : ℝ≥0∞ := etvDist μ₂ ν₂ / 2
    have h2c : 2 * c = etvDist μ₂ ν₂ := by
      dsimp only [c]; rw [mul_comm, ENNReal.div_mul_cancel two_ne_zero (by norm_num)]
    have hev := (etvDist_le_two_mul_iff (μ := μ₂) (ν := ν₂) (by simp)).mp h2c.symm.le
    rw [← h2c]
    refine (etvDist_le_two_mul_iff (μ := ν₁.prod μ₂) (ν := ν₁.prod ν₂) (by simp)).mpr fun A hA ↦ ?_
    rw [Measure.prod_apply hA, Measure.prod_apply hA]
    calc
      ∫⁻ x, μ₂ (Prod.mk x ⁻¹' A) ∂ν₁
        ≤ ∫⁻ x, (ν₂ (Prod.mk x ⁻¹' A) + c) ∂ν₁ :=
          lintegral_mono fun x ↦ hev _ (measurable_prodMk_left hA)
      _ = (∫⁻ x, ν₂ (Prod.mk x ⁻¹' A) ∂ν₁) + c := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  exact (etvDist_triangle (μ₁.prod μ₂) (ν₁.prod μ₂) (ν₁.prod ν₂)).trans (add_le_add h1 h2)

private lemma etvDist_pi_const_le {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    etvDist (Measure.pi (fun _ : Fin n ↦ μ)) (Measure.pi (fun _ : Fin n ↦ ν)) ≤
      n * etvDist μ ν := by
  induction n with
  | zero => rw [measure_pi_fin_zero_eq μ ν, etvDist_self, Nat.cast_zero, zero_mul]
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0)
    have hmp1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).map_eq
    have hmp2 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0).map_eq
    rw [← etvDist_map_equiv e, hmp1, hmp2]
    refine (etvDist_prod_le μ ν (Measure.pi (fun _ : Fin n ↦ μ))
      (Measure.pi (fun _ : Fin n ↦ ν))).trans ?_
    refine (add_le_add le_rfl ih).trans_eq ?_
    push_cast; ring

private lemma abs_measureReal_sub_le_half_tvDist {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A : Set α} (hA : MeasurableSet A) :
    |P.real A - Q.real A| ≤ (1 / 2 : ℝ) * tvDist P Q := by
  have hle_side : ∀ (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      μ.real A - ν.real A ≤ (1 / 2 : ℝ) * tvDist μ ν := by
    intro μ ν _ _
    have h2c : etvDist μ ν ≤ 2 * ENNReal.ofReal ((1 / 2 : ℝ) * tvDist μ ν) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
        show (2 : ℝ) * (1 / 2 * tvDist μ ν) = tvDist μ ν by ring, ofReal_tvDist]
    have h := (etvDist_le_two_mul_iff (μ := μ) (ν := ν) (by simp)).mp h2c A hA
    have hr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν A, ENNReal.ofReal_ne_top⟩) h
    rw [ENNReal.toReal_add (measure_ne_top ν A) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg (by norm_num) tvDist_nonneg)] at hr
    simpa [Measure.real] using sub_le_iff_le_add'.mpr hr
  rw [abs_le]
  exact ⟨by have h := hle_side Q P; rw [tvDist_comm] at h; linarith, hle_side P Q⟩

/-- **Asymptotic testing lower bound at the Gaussian end (`prop:gauss-end`):** Fix `θ = (s, r₀, t)`
with `r₀ > 0`, `t > 0` and variance `v = symVar s r₀ t`, and let `θ_k = (s_{r_k}, r_k, t')` with
`t' > 0`, `(t')² < 2v`, and `r_k → ∞`. For every sample size `n` and every measurable rejection
region `A : Set (Fin n → ℝ)`,
`liminf_{k → ∞} [f_θ^{⊗ n}(A) + f_{θ_k}^{⊗ n}(Aᶜ)] ≥ 1 - (1/2) √(n / nGauss s r₀ t)`. -/
theorem liminf_test_symG2M2Measure_gaussianEnd_of_var {s r₀ t t' : ℝ}
    (hr₀ : 0 < r₀) (ht : 0 < t) (ht' : 0 < t')
    (hvt' : (t') ^ 2 < 2 * symVar s r₀ t) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (n : ℕ) {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    1 - (1 / 2 : ℝ) * √((n : ℝ) / nGauss s r₀ t) ≤
      liminf (fun k ↦
        (Measure.pi fun _ : Fin n ↦ symG2M2Measure s r₀ t).real A +
          (Measure.pi fun _ : Fin n ↦
            symG2M2Measure (fixedVarSeparation (symVar s r₀ t) t' (r k)) (r k) t').real Aᶜ)
        atTop := by
  let v := symVar s r₀ t
  have hv_pos : 0 < v := symVar_pos hr₀ (Or.inl ht.ne')
  let μ := symG2M2Measure s r₀ t
  let ν := gaussianReal 0 (Real.toNNReal v)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_symG2M2Measure hr₀
  let P := Measure.pi fun _ : Fin n ↦ μ
  let G := Measure.pi fun _ : Fin n ↦ ν
  have hPG_tv : (1 / 2 : ℝ) * tvDist P G ≤ (1 / 2 : ℝ) * √((n : ℝ) / nGauss s r₀ t) := by
    have hpinsk := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := P) (ν := G)
    rw [klDiv_pi_const μ ν n] at hpinsk
    have hkl_prod_ne := ENNReal.mul_ne_top (ENNReal.natCast_ne_top n)
      (klDiv_symG2M2_gaussian_ne_top (s := s) hr₀ ht)
    have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hkl_prod_ne) hpinsk
    rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofNat, ENNReal.toReal_natCast] at htoReal
    have htv_sq : tvDist P G ^ 2 ≤ 2 * ((n : ℝ) * (klDiv μ ν).toReal) := by
      simpa [tvDist] using htoReal
    have hng : (n : ℝ) / nGauss s r₀ t = 2 * ((n : ℝ) * (klDiv μ ν).toReal) := by
      rw [nGauss_def, one_div, div_inv_eq_mul]; ring
    rw [hng]
    exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le htv_sq) (by norm_num)
  have htv_lim :
      Tendsto (fun k ↦ (n : ℝ) * tvDist ν
          (symG2M2Measure (fixedVarSeparation v t' (r k)) (r k) t'))
        atTop (𝓝 0) := by
    have h := (tendsto_tvDist_symG2M2Measure_gaussianReal_of_tendsto hv_pos ht' hvt' hr).const_mul
      (n : ℝ)
    rw [mul_zero] at h
    exact h.congr fun k ↦ by rw [tvDist_comm]
  have hev_lb :
      ∀ b < 1 - (1 / 2 : ℝ) * √((n : ℝ) / nGauss s r₀ t),
        ∀ᶠ k in atTop,
          b ≤ P.real A +
            (Measure.pi fun _ : Fin n ↦
              symG2M2Measure (fixedVarSeparation v t' (r k)) (r k) t').real Aᶜ := by
    intro b hb
    let ε : ℝ := 1 - (1 / 2 : ℝ) * √((n : ℝ) / nGauss s r₀ t) - b
    have hε : 0 < ε := sub_pos.mpr hb
    filter_upwards [hr.eventually_gt_atTop 0,
      htv_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 2 * ε))] with k hk htv_k
    let μ_k := symG2M2Measure (fixedVarSeparation v t' (r k)) (r k) t'
    let _ : IsProbabilityMeasure μ_k := isProbabilityMeasure_symG2M2Measure hk
    let Q_k := Measure.pi fun _ : Fin n ↦ μ_k
    have hGQ_tv : tvDist G Q_k ≤ (n : ℝ) * tvDist ν μ_k := by
      have hetv := etvDist_pi_const_le ν μ_k n
      have htoR := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (etvDist_ne_top _ _)) hetv
      simpa [tvDist, ENNReal.toReal_mul, ENNReal.toReal_natCast] using htoR
    have hPQ_tv := (tvDist_triangle P G Q_k).trans (add_le_add le_rfl hGQ_tv)
    have hdiff := abs_measureReal_sub_le_half_tvDist P Q_k hA
    have hcompl : Q_k.real Aᶜ = 1 - Q_k.real A := by rw [measureReal_compl hA, probReal_univ]
    have hPQ_bound : 1 - (1 / 2 : ℝ) * tvDist P Q_k ≤ P.real A + Q_k.real Aᶜ := by
      rw [hcompl]; linarith [(abs_le.mp hdiff).1]
    have hhalf_k : (1 / 2 : ℝ) * ((n : ℝ) * tvDist ν μ_k) < ε := by
      change (n : ℝ) * tvDist ν μ_k < 2 * ε at htv_k; linarith
    have hmain : 1 - (1 / 2 : ℝ) * tvDist P G - (1 / 2 : ℝ) * ((n : ℝ) * tvDist ν μ_k) ≤
        P.real A + Q_k.real Aᶜ := by
      linarith [mul_le_mul_of_nonneg_left hPQ_tv (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    dsimp only [ε] at hhalf_k
    linarith
  have hbdd_le :
      IsBoundedUnder (· ≤ ·) atTop (fun k ↦
        P.real A +
          (Measure.pi fun _ : Fin n ↦
            symG2M2Measure (fixedVarSeparation v t' (r k)) (r k) t').real Aᶜ) := by
    refine ⟨2, eventually_map.2 ?_⟩
    filter_upwards [hr.eventually_gt_atTop 0] with k hk
    let _ : IsProbabilityMeasure (symG2M2Measure (fixedVarSeparation v t' (r k)) (r k) t') :=
      isProbabilityMeasure_symG2M2Measure hk
    have h1 : P.real A ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have h2 :
        (Measure.pi fun _ : Fin n ↦
          symG2M2Measure (fixedVarSeparation v t' (r k)) (r k) t').real Aᶜ ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    linarith
  have hbdd_ge :
      IsBoundedUnder (· ≥ ·) atTop (fun k ↦
        P.real A +
          (Measure.pi fun _ : Fin n ↦
            symG2M2Measure (fixedVarSeparation v t' (r k)) (r k) t').real Aᶜ) :=
    ⟨0, eventually_map.2 (Eventually.of_forall fun _ ↦
      le_of_eq_of_le rfl (add_nonneg measureReal_nonneg measureReal_nonneg))⟩
  exact (le_liminf_iff' hbdd_le.isCoboundedUnder_ge hbdd_ge).mpr hev_lb

/-- Specialization of `liminf_test_symG2M2Measure_gaussianEnd_of_var` with the same noise
standard deviation `t' = t` (`prop:gauss-end`). -/
theorem liminf_test_symG2M2Measure_gaussianEnd {s r₀ t : ℝ} (hr₀ : 0 < r₀) (ht : 0 < t)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) (n : ℕ) {A : Set (Fin n → ℝ)}
    (hA : MeasurableSet A) :
    1 - (1 / 2 : ℝ) * √((n : ℝ) / nGauss s r₀ t) ≤
      liminf (fun k ↦
        (Measure.pi fun _ : Fin n ↦ symG2M2Measure s r₀ t).real A +
          (Measure.pi fun _ : Fin n ↦
            symG2M2Measure (fixedVarSeparation (symVar s r₀ t) t (r k)) (r k) t).real Aᶜ)
        atTop :=
  liminf_test_symG2M2Measure_gaussianEnd_of_var hr₀ ht ht
    (sq_lt_two_mul_symVar hr₀ (Or.inl ht.ne')) hr n hA

/-! ### Two regimes for the excess kurtosis (`prop:scaling`) -/

private lemma abs_quadratic_le {C2 C1 C0 r : ℝ} (hr1 : 1 ≤ r) :
    |C2 * r ^ 2 + C1 * r + C0| ≤ (|C2| + |C1| + |C0|) * r ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hr_le : r ≤ r ^ 2 := by nlinarith
  have h1_le : 1 ≤ r ^ 2 := by nlinarith
  calc
    |C2 * r ^ 2 + C1 * r + C0|
      ≤ |C2 * r ^ 2 + C1 * r| + |C0| := abs_add_le _ _
    _ ≤ (|C2 * r ^ 2| + |C1 * r|) + |C0| := by gcongr; exact abs_add_le _ _
    _ = |C2| * r ^ 2 + |C1| * r + |C0| * 1 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg r), abs_of_pos hr0, mul_one]
    _ ≤ |C2| * r ^ 2 + |C1| * r ^ 2 + |C0| * r ^ 2 := by gcongr
    _ = (|C2| + |C1| + |C0|) * r ^ 2 := by ring

/-- **Fixed-variance kurtosis expansion (`prop:scaling` (a)):** With `ρ = t² / v ∈ (0, 2)` fixed,
along the fixed-variance curve `s_r = fixedVarSeparation v t r`,
`γ₂(s_r, r, t) = 3(2 - ρ)(3ρ - 2) / (4r) + O(r⁻²)`. -/
theorem excessKurtosis_fixedVar_sub_isBigO_atTop {v t : ℝ} (hv : 0 < v) (ht : 0 < t)
    (hvt : t ^ 2 < 2 * v) :
    (fun r : ℝ ↦
      excessKurtosis (symG2M2Measure (fixedVarSeparation v t r) r t) -
        3 * (2 - t ^ 2 / v) * (3 * (t ^ 2 / v) - 2) / (4 * r))
      =O[atTop] (fun r : ℝ ↦ r ^ (-2 : ℝ)) := by
  let ρ : ℝ := t ^ 2 / v
  let A : ℝ := 3 * (2 - ρ) * (3 * ρ - 2)
  let P1 : ℝ := -12 * (2 - ρ) * (1 - ρ) + 12 * ρ * (1 - ρ) + 3 * ρ ^ 2
  let P0 : ℝ := -6 * (1 - ρ) ^ 2
  let C2 : ℝ := 4 * P1 - 20 * A
  let C1 : ℝ := 4 * P0 - 14 * A
  let C0 : ℝ := -3 * A
  let M : ℝ := (|C2| + |C1| + |C0|) / 32
  refine IsBigO.of_bound M ?_
  filter_upwards [eventually_ge_atTop (max 1 ((t ^ 2 - v) / (2 * v - t ^ 2)))] with r hr
  have hr1 : 1 ≤ r := le_trans (le_max_left _ _) hr
  have hr0 : 0 < r := by linarith
  have hkr : (t ^ 2 - v) / (2 * v - t ^ 2) ≤ r := le_trans (le_max_right _ _) hr
  have hnonneg : 0 ≤ r * (2 * v - t ^ 2) + (v - t ^ 2) := by
    have hmul : t ^ 2 - v ≤ r * (2 * v - t ^ 2) := (div_le_iff₀ (sub_pos.mpr hvt)).mp hkr
    linarith
  rw [excessKurtosis_symG2M2Measure hr0 (Or.inl ht.ne'), symKurtosis_def,
    symVar_fixedVarSeparation hr0 hnonneg, symKappa4_def,
    show fixedVarSeparation v t r ^ 4 = ((fixedVarSeparation v t r) ^ 2) ^ 2 by ring,
    fixedVarSeparation_sq hvt hkr]
  have ht2 : t ^ 2 = v * ρ := by dsimp [ρ]; field_simp [hv.ne']
  have hs2 : r * (2 * v - t ^ 2) + (v - t ^ 2) = v * (r * (2 - ρ) + (1 - ρ)) := by
    rw [ht2]; ring
  have hnum_id :
      4 * r * (-6 * (v * (r * (2 - ρ) + (1 - ρ))) ^ 2 +
          12 * r * (v * (r * (2 - ρ) + (1 - ρ))) * (v * ρ) + 3 * r * (v * ρ) ^ 2) -
        A * v ^ 2 * ((2 * r + 1) ^ 2 * (2 * r + 3)) =
      v ^ 2 * (C2 * r ^ 2 + C1 * r + C0) := by
    dsimp only [C2, C1, C0, P1, P0, A]; ring
  have hdiff :
      (-6 * (r * (2 * v - t ^ 2) + (v - t ^ 2)) ^ 2 +
            12 * r * (r * (2 * v - t ^ 2) + (v - t ^ 2)) * t ^ 2 + 3 * r * t ^ 4) /
          ((2 * r + 1) ^ 2 * (2 * r + 3)) / v ^ 2 -
        A / (4 * r) =
      (C2 * r ^ 2 + C1 * r + C0) / (4 * r * ((2 * r + 1) ^ 2 * (2 * r + 3))) := by
    have ht4 : t ^ 4 = (v * ρ) ^ 2 := by rw [← ht2]; ring
    rw [hs2, ht2, ht4, div_div]
    have hv2 : v ^ 2 ≠ 0 := (sq_pos_of_pos hv).ne'
    have hden1 : (2 * r + 1) ^ 2 * (2 * r + 3) * v ^ 2 ≠ 0 := by positivity
    have h4r : 4 * r ≠ 0 := by positivity
    have hden2 : 4 * r * ((2 * r + 1) ^ 2 * (2 * r + 3)) ≠ 0 := by positivity
    rw [div_sub_div _ _ hden1 h4r, div_eq_div_iff (mul_ne_zero hden1 h4r) hden2]
    linear_combination (4 * r * ((2 * r + 1) ^ 2 * (2 * r + 3))) * hnum_id
  change ‖(-6 * (r * (2 * v - t ^ 2) + (v - t ^ 2)) ^ 2 +
          12 * r * (r * (2 * v - t ^ 2) + (v - t ^ 2)) * t ^ 2 + 3 * r * t ^ 4) /
        ((2 * r + 1) ^ 2 * (2 * r + 3)) / v ^ 2 -
      A / (4 * r)‖ ≤ M * ‖r ^ (-2 : ℝ)‖
  rw [hdiff, Real.norm_eq_abs, abs_div, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hr0 (-2 : ℝ)),
    abs_of_pos (by positivity : 0 < 4 * r * ((2 * r + 1) ^ 2 * (2 * r + 3)))]
  have hden_ge : 32 * r ^ 4 ≤ 4 * r * ((2 * r + 1) ^ 2 * (2 * r + 3)) := by
    have h1 : 4 * r ^ 2 ≤ (2 * r + 1) ^ 2 := by nlinarith
    have h2 : 2 * r ≤ 2 * r + 3 := by linarith
    nlinarith
  have hrpow : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr0.le, Real.rpow_natCast]
  rw [hrpow]
  calc
    |C2 * r ^ 2 + C1 * r + C0| / (4 * r * ((2 * r + 1) ^ 2 * (2 * r + 3)))
      ≤ ((|C2| + |C1| + |C0|) * r ^ 2) / (32 * r ^ 4) :=
        div_le_div₀ (by positivity) (abs_quadratic_le hr1) (by positivity) hden_ge
    _ = M * (r ^ 2)⁻¹ := by
        dsimp only [M]; have hr0' : r ≠ 0 := hr0.ne'; field_simp

/-- **Fixed-separation kurtosis expansion (`prop:scaling` (b)):** With `(s, t)` fixed (`t > 0`)
and `d = s / t`, as `r → ∞`,
`γ₂(s, r, t) = (6 d² + 3/2) / r² + O(r⁻³)`. -/
theorem excessKurtosis_fixedSep_sub_isBigO_atTop (s : ℝ) {t : ℝ} (ht : 0 < t) :
    (fun r : ℝ ↦ excessKurtosis (symG2M2Measure s r t) - (6 * (s / t) ^ 2 + 3 / 2) / r ^ 2)
      =O[atTop] (fun r : ℝ ↦ r ^ (-3 : ℝ)) := by
  let d : ℝ := s / t
  let A : ℝ := 12 * d ^ 2 + 3
  let Q2 : ℝ := -12 * d ^ 4 - A * (4 * d ^ 2 + 7)
  let Q1 : ℝ := -A * (2 * d ^ 4 + 10 * d ^ 2 + 8)
  let Q0 : ℝ := -3 * A * (d ^ 2 + 1) ^ 2
  let M : ℝ := (|Q2| + |Q1| + |Q0|) / 4
  refine IsBigO.of_bound M ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
  have hr0 : 0 < r := by linarith
  rw [excessKurtosis_symG2M2Measure hr0 (Or.inl ht.ne'), symKurtosis_def, symKappa4_def, symVar_def]
  have hs_eq : s = t * d := by dsimp only [d]; field_simp [ht.ne']
  have hdiff :
      (-6 * s ^ 4 + 12 * r * s ^ 2 * t ^ 2 + 3 * r * t ^ 4) / ((2 * r + 1) ^ 2 * (2 * r + 3)) /
          ((s ^ 2 + (r + 1) * t ^ 2) / (2 * r + 1)) ^ 2 -
        (6 * d ^ 2 + 3 / 2) / r ^ 2 =
      (Q2 * r ^ 2 + Q1 * r + Q0) / (2 * r ^ 2 * ((2 * r + 3) * (d ^ 2 + r + 1) ^ 2)) := by
    have hr21 : 2 * r + 1 ≠ 0 := by positivity
    have hr23 : 2 * r + 3 ≠ 0 := by positivity
    have hdr : d ^ 2 + r + 1 ≠ 0 := by positivity
    have hr2 : r ^ 2 ≠ 0 := (sq_pos_of_pos hr0).ne'
    have ht0 : t ≠ 0 := ht.ne'
    have hred :
        (-6 * s ^ 4 + 12 * r * s ^ 2 * t ^ 2 + 3 * r * t ^ 4) / ((2 * r + 1) ^ 2 * (2 * r + 3)) /
            ((s ^ 2 + (r + 1) * t ^ 2) / (2 * r + 1)) ^ 2 =
          (-6 * d ^ 4 + A * r) / ((2 * r + 3) * (d ^ 2 + r + 1) ^ 2) := by
      rw [hs_eq]; dsimp only [A]; field_simp; ring
    rw [hred]
    have h6 : 6 * d ^ 2 + 3 / 2 = A / 2 := by dsimp only [A]; ring
    rw [h6, div_div]
    have hnum_id :
        (-6 * d ^ 4 + A * r) * (2 * r ^ 2) - A * ((2 * r + 3) * (d ^ 2 + r + 1) ^ 2) =
        Q2 * r ^ 2 + Q1 * r + Q0 := by dsimp only [Q2, Q1, Q0, A]; ring
    have hden1 : (2 * r + 3) * (d ^ 2 + r + 1) ^ 2 ≠ 0 := by positivity
    have hden2 : 2 * r ^ 2 ≠ 0 := by positivity
    rw [div_sub_div _ _ hden1 hden2, mul_comm ((2 * r + 3) * (d ^ 2 + r + 1) ^ 2) A, hnum_id]
    ring
  change ‖(-6 * s ^ 4 + 12 * r * s ^ 2 * t ^ 2 + 3 * r * t ^ 4) / ((2 * r + 1) ^ 2 * (2 * r + 3)) /
        ((s ^ 2 + (r + 1) * t ^ 2) / (2 * r + 1)) ^ 2 -
      (6 * d ^ 2 + 3 / 2) / r ^ 2‖ ≤ M * ‖r ^ (-3 : ℝ)‖
  rw [hdiff, Real.norm_eq_abs, abs_div, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hr0 (-3 : ℝ)),
    abs_of_pos (by positivity : 0 < 2 * r ^ 2 * ((2 * r + 3) * (d ^ 2 + r + 1) ^ 2))]
  have hden_ge : 4 * r ^ 5 ≤ 2 * r ^ 2 * ((2 * r + 3) * (d ^ 2 + r + 1) ^ 2) := by
    have h1 : 2 * r ≤ 2 * r + 3 := by linarith
    have h2 : r ^ 2 ≤ (d ^ 2 + r + 1) ^ 2 := by nlinarith [sq_nonneg d]
    calc
      4 * r ^ 5 = 2 * r ^ 2 * ((2 * r) * r ^ 2) := by ring
      _ ≤ 2 * r ^ 2 * ((2 * r + 3) * (d ^ 2 + r + 1) ^ 2) := by gcongr
  have hrpow : r ^ (-3 : ℝ) = (r ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr0.le, Real.rpow_natCast]
  rw [hrpow]
  calc
    |Q2 * r ^ 2 + Q1 * r + Q0| / (2 * r ^ 2 * ((2 * r + 3) * (d ^ 2 + r + 1) ^ 2))
      ≤ ((|Q2| + |Q1| + |Q0|) * r ^ 2) / (4 * r ^ 5) :=
        div_le_div₀ (by positivity) (abs_quadratic_le hr1) (by positivity) hden_ge
    _ = M * (r ^ 3)⁻¹ := by
        dsimp only [M]; have hr0' : r ≠ 0 := hr0.ne'; field_simp

end Papers.arxiv_2611_21863

end
