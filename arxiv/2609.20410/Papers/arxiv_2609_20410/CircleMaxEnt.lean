module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Jacimovic, "Maximum Entropy
   Probability Distributions on Spheres with Fixed Mean Busemann Function and
   Holomorphic-Information-Geometric Model of Cognition", arXiv:2609.20410 (v1),
   https://arxiv.org/abs/2609.20410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Maximum Entropy Distributions on the Circle with Fixed Mean Busemann Distance

This module formalizes Section 1 (the von Mises baseline density on the circle) and Section 2.1
(maximum entropy probability distributions on the circle with fixed expected Busemann distance to
an interior point of the Poincaré disc) of Vladimir Jaćimović,
*Maximum entropy probability distributions on spheres with fixed mean Busemann function and
holomorphic-information-geometric model of cognition* (`arXiv:2609.20410v1`).

## Main declarations

* `Papers.arxiv_2609_20410.modifiedBesselI`, `Papers.arxiv_2609_20410.vonMisesDensity`:
  modified Bessel function of the first kind $I_\nu$ and the von Mises circular density.
* `Papers.arxiv_2609_20410.circleBusemann`: Busemann function on the Poincaré disc boundary
  circle $\mathbb{S}^1$ relative to an interior point $w = r e^{i \Phi}$ ($0 \le r < 1$).
* `Papers.arxiv_2609_20410.integral_circle_kernel_eq_twoF1`: normalizing integral
  $\int_0^{2\pi} (1 + r^2 - 2 r \cos(t - \Phi))^{-\lambda}\,dt =
  2\pi\,{}_2F_1(\lambda, \lambda; 1; r^2)$.
* `Papers.arxiv_2609_20410.jonesPewseyDensity`,
  `Papers.arxiv_2609_20410.jonesPewsey_maximizes_circleEntropy`,
  `Papers.arxiv_2609_20410.jonesPewsey_maximizes_circleEntropy_eq_iff`:
  the Jones–Pewsey circular density and its maximum-entropy characterization with strict
  inequality away from equality almost everywhere (Proposition 1).
* `Papers.arxiv_2609_20410.wrappedCauchyDensity`,
  `Papers.arxiv_2609_20410.jonesPewseyDensity_one_eq_wrappedCauchy`,
  `Papers.arxiv_2609_20410.wrappedCauchy_expected_busemann`,
  `Papers.arxiv_2609_20410.wrappedCauchy_conformal_barycenter`:
  specialization $\lambda = 1$ to the wrapped Cauchy / Poisson kernel family, its expected
  Busemann energy $-\log(1 - r^2)$, and the conformal barycenter identity (Corollary 1).
* `Papers.arxiv_2609_20410.cardioidDensity`,
  `Papers.arxiv_2609_20410.jonesPewseyDensity_neg_one_eq_cardioid`:
  specialization $\lambda = -1$ to the cardioid distribution family (Remark 1).

## Source correspondence

* Section 1 (`arXiv:2609.20410v1`, line 111): `vonMisesDensity`.
* Section 2.1 (`arXiv:2609.20410v1`, line 178):
  `circleBusemann`.
* Section 2.1 (`arXiv:2609.20410v1`, line 200; Proposition 1,
  line 205): `integral_circle_kernel_eq_twoF1`, `jonesPewseyDensity`,
  `jonesPewsey_maximizes_circleEntropy`.
* Section 2.1.1 (`arXiv:2609.20410v1`, Corollary 1, lines 213–231):
  `wrappedCauchyDensity`, `jonesPewseyDensity_one_eq_wrappedCauchy`,
  `wrappedCauchy_expected_busemann`, `wrappedCauchy_conformal_barycenter`.
* Section 2.1.1 (`arXiv:2609.20410v1`, Remark 1, lines 233–239):
  `cardioidDensity`, `jonesPewseyDensity_neg_one_eq_cardioid`.

## Formalization Notes

* Section 2.1.1 (`arXiv:2609.20410v1`, lines 215 and 228) correctly records the canonical Busemann
  energy level for the wrapped Cauchy distribution ($\lambda = 1$) as $-\log(1 - r^2) \ge 0$,
  whereas the remarks in Section 2.2.2 (line 407) and Section 2.3.3 (line 564) omit the minus sign
  and write $\log(1 - r^2) \le 0$ due to differentiating $+\log Z$ with an extra minus sign in
  eq. (556).
-/

@[expose] public section

open Nat Real Complex MeasureTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2609_20410

/-! ### Modified Bessel Function $I_0$ and von Mises Density -/

/-- Modified Bessel function of the first kind $I_\nu(x)$, defined via the regularized confluent
hypergeometric limit function $\widetilde{{}_0F_1}(; \nu + 1; (x / 2)^2)$. -/
noncomputable def modifiedBesselI (ν x : ℝ) : ℝ :=
  (x / 2) ^ ν * (Complex.regularizedHGFun 0 {(ν + 1 : ℂ)} (((x / 2) ^ 2 : ℝ) : ℂ)).re

/-- Unfolding lemma for `modifiedBesselI`. -/
theorem modifiedBesselI_def (ν x : ℝ) :
    modifiedBesselI ν x =
      (x / 2) ^ ν * (Complex.regularizedHGFun 0 {(ν + 1 : ℂ)} (((x / 2) ^ 2 : ℝ) : ℂ)).re :=
  rfl

private lemma regularizedHGFun_zero_one_term (x : ℝ) (n : ℕ) :
    Complex.regularizedHGFunSeries 0 {(1 : ℂ)} n (fun _ ↦ (((x / 2) ^ 2 : ℝ) : ℂ)) =
      ((((x / 2) ^ n / (n ! : ℝ)) ^ 2 : ℝ) : ℂ) := by
  have hgam : Complex.Gamma ((1 : ℂ) + n) = (n ! : ℂ) := by
    rw [add_comm, Complex.Gamma_nat_eq_factorial]
  simp only [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    Complex.regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
    Multiset.map_singleton, Multiset.prod_singleton, hgam, smul_eq_mul,
    ofReal_pow, ofReal_div, ofReal_natCast]
  rw [← pow_mul, mul_comm 2 n, pow_mul]
  have hfac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

/-- Power series expansion $I_0(x) = \sum_{n=0}^\infty \bigl((x/2)^n / n!\bigr)^2$. -/
theorem modifiedBesselI_zero_eq_tsum (x : ℝ) :
    modifiedBesselI 0 x = ∑' n : ℕ, ((x / 2) ^ n / (n ! : ℝ)) ^ 2 := by
  have hsum := (Complex.regularizedHGFunSeries 0 {(1 : ℂ)}).hasSum
    (x := (((x / 2) ^ 2 : ℝ) : ℂ)) (by simp)
  have hre := Complex.reCLM.hasSum hsum
  have hzero : ((0 : ℝ) : ℂ) + 1 = 1 := by simp
  rw [modifiedBesselI_def, Real.rpow_zero, one_mul, hzero,
    Complex.regularizedHGFun, ← Complex.reCLM_apply, ← hre.tsum_eq]
  simp only [Complex.reCLM_apply, regularizedHGFun_zero_one_term, Complex.ofReal_re]

/-- Strict positivity $I_0(x) > 0$ for every real parameter $x \in \mathbb{R}$. -/
theorem modifiedBesselI_zero_pos (x : ℝ) : 0 < modifiedBesselI 0 x := by
  rw [modifiedBesselI_zero_eq_tsum]
  have hsum_c := (Complex.regularizedHGFunSeries 0 {(1 : ℂ)}).hasSum
    (x := (((x / 2) ^ 2 : ℝ) : ℂ)) (by simp)
  have hsum : Summable (fun n : ℕ ↦ ((x / 2) ^ n / (n ! : ℝ)) ^ 2) := by
    have h1 := Complex.reCLM.summable hsum_c.summable
    simpa only [Complex.reCLM_apply, regularizedHGFun_zero_one_term, Complex.ofReal_re] using h1
  exact hsum.tsum_pos (fun n ↦ sq_nonneg _) 0 (by simp)

/-- Value at the origin $I_0(0) = 1$. -/
@[simp]
theorem modifiedBesselI_zero_at_zero : modifiedBesselI 0 0 = 1 := by
  rw [modifiedBesselI_zero_eq_tsum, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

/-- The von Mises density on the circle $\mathbb{S}^1 \cong [0, 2\pi)$ with mean direction $\mu$
and concentration $\kappa$:
$$p_{\mathrm{vM}}(t; \mu, \kappa) = \frac{1}{2\pi I_0(\kappa)} \exp(\kappa \cos(t - \mu)).$$ -/
noncomputable def vonMisesDensity (μ κ t : ℝ) : ℝ :=
  (2 * Real.pi * modifiedBesselI 0 κ)⁻¹ * Real.exp (κ * Real.cos (t - μ))

/-- Unfolding lemma for `vonMisesDensity`. -/
theorem vonMisesDensity_def (μ κ t : ℝ) :
    vonMisesDensity μ κ t =
      (2 * Real.pi * modifiedBesselI 0 κ)⁻¹ * Real.exp (κ * Real.cos (t - μ)) :=
  rfl

/-- Strict positivity of the von Mises density for all parameters $\mu, \kappa, t$. -/
theorem vonMisesDensity_pos (μ κ t : ℝ) : 0 < vonMisesDensity μ κ t := by
  rw [vonMisesDensity_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hb : 0 < modifiedBesselI 0 κ := modifiedBesselI_zero_pos κ
  positivity

/-- At $\kappa = 0$, the von Mises density reduces to the uniform density $(2\pi)^{-1}$. -/
@[simp]
theorem vonMisesDensity_zero_kappa (μ t : ℝ) : vonMisesDensity μ 0 t = (2 * Real.pi)⁻¹ := by
  simp [vonMisesDensity_def]

/-! ### Busemann Function on the Circle and Normalizing Integral -/

/-- Busemann function on the boundary circle $\mathbb{S}^1$ of the Poincaré disc relative to an
interior reference point $w = r e^{i \Phi}$ ($0 \le r < 1$):
$$\beta_{e^{i t}}(r e^{i\Phi}) =
  \log \frac{1 - r^2}{1 + r^2 - 2 r \cos(t - \Phi)}.$$ -/
noncomputable def circleBusemann (r Φ t : ℝ) : ℝ :=
  Real.log ((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos (t - Φ)))

/-- Unfolding lemma for `circleBusemann`. -/
theorem circleBusemann_def (r Φ t : ℝ) :
    circleBusemann r Φ t =
      Real.log ((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos (t - Φ))) :=
  rfl

/-- Strict positivity of the Poisson kernel denominator $1 + r^2 - 2 r \cos \theta > 0$ for
$0 \le r < 1$. -/
theorem circlePoissonDenom_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    0 < 1 + r ^ 2 - 2 * r * Real.cos θ := by
  have h1 : 0 < (1 - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr1)
  have h2 : 0 ≤ 2 * r * (1 - Real.cos θ) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one θ))
  linarith [show 1 + r ^ 2 - 2 * r * Real.cos θ = (1 - r) ^ 2 + 2 * r * (1 - Real.cos θ) by ring]

/-- Non-vanishing of the Poisson kernel denominator for $0 \le r < 1$. -/
theorem circlePoissonDenom_ne_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    1 + r ^ 2 - 2 * r * Real.cos θ ≠ 0 :=
  (circlePoissonDenom_pos hr0 hr1 θ).ne'

/-- Additive decomposition of `circleBusemann` for $0 \le r < 1$. -/
theorem circleBusemann_eq_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (Φ t : ℝ) :
    circleBusemann r Φ t =
      Real.log (1 - r ^ 2) - Real.log (1 + r ^ 2 - 2 * r * Real.cos (t - Φ)) := by
  rw [circleBusemann_def, Real.log_div]
  · exact (sub_pos.mpr (by nlinarith)).ne'
  · exact circlePoissonDenom_ne_zero hr0 hr1 (t - Φ)

private lemma circlePoissonDenom_complex_factor (r θ : ℝ) :
    ((1 + r ^ 2 - 2 * r * Real.cos θ : ℝ) : ℂ) =
      (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) *
        (1 - (r : ℂ) * Complex.exp (-Complex.I * θ)) := by
  have hcos : ((Real.cos θ : ℝ) : ℂ) =
      (Complex.exp (Complex.I * θ) + Complex.exp (-Complex.I * θ)) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    congr 1
    congr 1
    · congr 1; ring
    · congr 1; ring
  have hexp : Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ) = 1 := by
    rw [← Complex.exp_add]
    have h0 : Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  rw [ofReal_sub, ofReal_add, ofReal_one, ofReal_pow, ofReal_mul, ofReal_mul, ofReal_ofNat, hcos]
  calc
    1 + (r : ℂ) ^ 2 - 2 * (r : ℂ) *
        ((Complex.exp (Complex.I * θ) + Complex.exp (-Complex.I * θ)) / 2)
      = 1 - (r : ℂ) * Complex.exp (Complex.I * θ) - (r : ℂ) * Complex.exp (-Complex.I * θ) +
          (r : ℂ) ^ 2 * (Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ)) := by
        rw [hexp]; ring
    _ = (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) *
          (1 - (r : ℂ) * Complex.exp (-Complex.I * θ)) := by ring

private lemma mul_star_cpow_of_re_pos {w : ℂ} (hw : 0 < w.re) (c : ℂ) :
    (w * star w) ^ c = w ^ c * (star w) ^ c := by
  have hw0 : w ≠ 0 := by
    intro h
    simp [h] at hw
  have hsw0 : star w ≠ 0 := star_ne_zero.mpr hw0
  have harg : w.arg + (star w).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    have hnot : w.arg ≠ Real.pi := by
      intro hpi
      have hre := Complex.cos_arg hw0
      rw [hpi, Real.cos_pi] at hre
      have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hre' : w.re = -‖w‖ := by
        have hmul := (div_eq_iff hnorm.ne').mp hre.symm
        linarith
      linarith
    have hconj : (star w).arg = -w.arg := by
      change (starRingEnd ℂ w).arg = -w.arg
      rw [Complex.arg_conj]
      by_cases h : w.arg = Real.pi
      · exact absurd h hnot
      · simp [h]
    rw [hconj, add_neg_cancel]
    exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hw0 hsw0),
    Complex.cpow_def_of_ne_zero hw0, Complex.cpow_def_of_ne_zero hsw0,
    Complex.log_mul hw0 hsw0 harg, add_mul, Complex.exp_add]

private lemma ring_choose_eq_ascPochhammer_div (lam : ℝ) (n : ℕ) :
    Ring.choose (lam + n - 1) n = (n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval lam := by
  simp only [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_cast, Polynomial.ascPochhammer_smeval_eq_eval, smul_eq_mul]
  congr 2
  ring

private lemma norm_lt_one_mem_eball {z : ℂ} (hz : ‖z‖ < 1) : z ∈ Metric.eball (0 : ℂ) 1 := by
  rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hz

private lemma circleKernel_hasSum_cauchyProduct {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (lam θ : ℝ) :
    HasSum
      (fun k : ℕ ↦ ∑ nm ∈ Finset.antidiagonal k,
        ((Ring.choose (lam + nm.1 - 1) nm.1 *
          Ring.choose (lam + nm.2 - 1) nm.2 * r ^ k : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((nm.1 : ℤ) - (nm.2 : ℤ)) * θ))
      (((1 + r ^ 2 - 2 * r * Real.cos θ) ^ (-lam) : ℝ) : ℂ) := by
  let z : ℂ := (r : ℂ) * Complex.exp (Complex.I * θ)
  have hz_norm : ‖z‖ < 1 := by
    simp [z, abs_of_nonneg hr0, Complex.norm_exp_I_mul_ofReal, hr1]
  have hsz_eq : star z = (r : ℂ) * Complex.exp (-Complex.I * θ) := by
    change (starRingEnd ℂ) ((r : ℂ) * Complex.exp (Complex.I * θ)) =
      (r : ℂ) * Complex.exp (-Complex.I * θ)
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp [neg_mul]
  have h1z_re : 0 < (1 - z).re := by
    have hre : (1 - z).re = 1 - r * Real.cos θ := by
      simp only [z, sub_re, one_re, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    nlinarith [Real.cos_le_one θ]
  have hfps := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (lam : ℂ)
  have hz_ball : z ∈ Metric.eball (0 : ℂ) 1 := norm_lt_one_mem_eball hz_norm
  have hsz_ball : star z ∈ Metric.eball (0 : ℂ) 1 :=
    norm_lt_one_mem_eball (by simpa [norm_star] using hz_norm)
  have hsum1 : HasSum (fun n : ℕ ↦ ((Ring.choose (lam + n - 1) n : ℝ) : ℂ) * z ^ n)
      ((1 - z) ^ (-(lam : ℂ))) := by
    convert hfps.hasSum hz_ball using 2 with n
    · simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
      norm_cast
    · simp [one_div, Complex.cpow_neg]
  have hsum2 : HasSum (fun n : ℕ ↦ ((Ring.choose (lam + n - 1) n : ℝ) : ℂ) * (star z) ^ n)
      ((1 - star z) ^ (-(lam : ℂ))) := by
    convert hfps.hasSum hsz_ball using 2 with n
    · simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
      norm_cast
    · simp [one_div, Complex.cpow_neg]
  have hr_ball : (r : ℂ) ∈ Metric.eball (0 : ℂ) 1 :=
    norm_lt_one_mem_eball (by simpa [abs_of_nonneg hr0] using hr1)
  have habs1 : Summable (fun n : ℕ ↦ ‖((Ring.choose (lam + n - 1) n : ℝ) : ℂ) * z ^ n‖) := by
    have hser := (FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦
      Ring.choose ((lam : ℂ) + n - 1) n).summable_norm_apply
      (hfps.r_le.trans_lt' (by simpa using hr_ball))
    convert hser using 2 with n
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, z, norm_mul, norm_pow,
      Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr0]
    norm_cast
  have habs2 : Summable (fun n : ℕ ↦
      ‖((Ring.choose (lam + n - 1) n : ℝ) : ℂ) * (star z) ^ n‖) := by
    simpa [norm_star] using habs1
  have hsum_anti : Summable (fun k : ℕ ↦ ∑ nm ∈ Finset.antidiagonal k,
      (((Ring.choose (lam + nm.1 - 1) nm.1 : ℝ) : ℂ) * z ^ nm.1) *
        (((Ring.choose (lam + nm.2 - 1) nm.2 : ℝ) : ℂ) * (star z) ^ nm.2)) :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm habs1 habs2).of_norm
  have htsum_eq :
      (∑' n : ℕ, ((Ring.choose (lam + n - 1) n : ℝ) : ℂ) * z ^ n) *
        (∑' n : ℕ, ((Ring.choose (lam + n - 1) n : ℝ) : ℂ) * (star z) ^ n) =
      ∑' k : ℕ, ∑ nm ∈ Finset.antidiagonal k,
        (((Ring.choose (lam + nm.1 - 1) nm.1 : ℝ) : ℂ) * z ^ nm.1) *
          (((Ring.choose (lam + nm.2 - 1) nm.2 : ℝ) : ℂ) * (star z) ^ nm.2) :=
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm habs1 habs2
  have hprod : HasSum (fun k : ℕ ↦ ∑ nm ∈ Finset.antidiagonal k,
      (((Ring.choose (lam + nm.1 - 1) nm.1 : ℝ) : ℂ) * z ^ nm.1) *
        (((Ring.choose (lam + nm.2 - 1) nm.2 : ℝ) : ℂ) * (star z) ^ nm.2))
      ((1 - z) ^ (-(lam : ℂ)) * (1 - star z) ^ (-(lam : ℂ))) := by
    rw [← hsum1.tsum_eq, ← hsum2.tsum_eq, htsum_eq]
    exact hsum_anti.hasSum
  have htarget : (1 - z) ^ (-(lam : ℂ)) * (1 - star z) ^ (-(lam : ℂ)) =
      (((1 + r ^ 2 - 2 * r * Real.cos θ) ^ (-lam) : ℝ) : ℂ) := by
    have hstar1 : star (1 - z) = 1 - star z := by simp
    rw [← hstar1, ← mul_star_cpow_of_re_pos h1z_re (-(lam : ℂ)), hstar1, hsz_eq,
      ← circlePoissonDenom_complex_factor r θ,
      Complex.ofReal_cpow (le_of_lt (circlePoissonDenom_pos hr0 hr1 θ))]
    simp
  rw [htarget] at hprod
  convert hprod using 2 with k
  refine Finset.sum_congr rfl fun nm hnm ↦ ?_
  have hk : nm.1 + nm.2 = k := Finset.mem_antidiagonal.mp hnm
  have hexp_pow : Complex.exp (Complex.I * θ) ^ nm.1 * Complex.exp (-Complex.I * θ) ^ nm.2 =
      Complex.exp (Complex.I * ((nm.1 : ℤ) - (nm.2 : ℤ)) * θ) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [z, hsz_eq, mul_pow, ofReal_mul, ofReal_pow]
  calc
    ((Ring.choose (lam + nm.1 - 1) nm.1 : ℝ) : ℂ) *
        ((Ring.choose (lam + nm.2 - 1) nm.2 : ℝ) : ℂ) *
        ((r : ℂ) ^ k) * Complex.exp (Complex.I * ((nm.1 : ℤ) - (nm.2 : ℤ)) * θ)
      = ((Ring.choose (lam + nm.1 - 1) nm.1 : ℝ) : ℂ) *
          ((Ring.choose (lam + nm.2 - 1) nm.2 : ℝ) : ℂ) *
          ((r : ℂ) ^ (nm.1 + nm.2)) *
          (Complex.exp (Complex.I * θ) ^ nm.1 * Complex.exp (-Complex.I * θ) ^ nm.2) := by
        rw [hk, hexp_pow]
    _ = (((Ring.choose (lam + nm.1 - 1) nm.1 : ℝ) : ℂ) *
          ((r : ℂ) ^ nm.1 * Complex.exp (Complex.I * θ) ^ nm.1)) *
        (((Ring.choose (lam + nm.2 - 1) nm.2 : ℝ) : ℂ) *
          ((r : ℂ) ^ nm.2 * Complex.exp (-Complex.I * θ) ^ nm.2)) := by
        rw [pow_add]; ring

private lemma integral_cexp_int_mul (d : ℤ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp (Complex.I * d * θ) =
      if d = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hd
  · subst hd
    simp
  · have hd0 : (Complex.I * (d : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hd)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * d * t) / (Complex.I * d))
          (Complex.exp (Complex.I * d * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (d : ℂ) * (t : ℂ))
          (Complex.I * (d : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (d : ℂ))
      simpa [mul_div_cancel_right₀ _ hd0] using (h1.cexp).div_const (Complex.I * (d : ℂ))
    have hint_cexp : IntervalIntegrable
        (fun θ : ℝ ↦ Complex.exp (Complex.I * (d : ℂ) * (θ : ℂ))) volume 0 (2 * Real.pi) :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_cexp]
    have h2pi : Complex.exp (Complex.I * (d : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have : Complex.I * (d : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp only [h2pi, ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

/-- Normalizing integral on the circle (Section 2.1, eq. `\label{MaxEnt_Busemann_circle}`):
$$\int_0^{2\pi} (1 + r^2 - 2 r \cos(t - \Phi))^{-\lambda}\,dt =
  2\pi\,{}_2F_1(\lambda, \lambda; 1; r^2)$$
for every $0 \le r < 1$ and $\lambda, \Phi \in \mathbb{R}$. -/
theorem integral_circle_kernel_eq_twoF1 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (lam Φ : ℝ) :
    ∫ t in (0 : ℝ)..2 * Real.pi, (1 + r ^ 2 - 2 * r * Real.cos (t - Φ)) ^ (-lam) =
      2 * Real.pi * ₂F₁ lam lam 1 (r ^ 2) := by
  let g : ℝ → ℝ := fun θ ↦ (1 + r ^ 2 - 2 * r * Real.cos θ) ^ (-lam)
  have hper : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    simp [g, Real.cos_add_two_pi]
  have hshift : ∫ t in (0 : ℝ)..2 * Real.pi, g (t - Φ) = ∫ θ in (0 : ℝ)..2 * Real.pi, g θ := by
    rw [intervalIntegral.integral_comp_sub_right g Φ, zero_sub, sub_eq_add_neg]
    have hper_eq := hper.intervalIntegral_add_eq (-Φ) 0
    rw [add_comm (-Φ) (2 * Real.pi), zero_add] at hper_eq
    exact hper_eq
  change ∫ t in (0 : ℝ)..2 * Real.pi, g (t - Φ) = _
  rw [hshift]
  let c : ℕ → ℝ := fun n ↦ Ring.choose (lam + n - 1) n
  let F : ℕ → ℝ → ℂ := fun k θ ↦ ∑ nm ∈ Finset.antidiagonal k,
    ((c nm.1 * c nm.2 * r ^ k : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((nm.1 : ℤ) - (nm.2 : ℤ)) * θ)
  let M : ℕ → ℝ → ℝ := fun k _ ↦ ∑ nm ∈ Finset.antidiagonal k,
    |c nm.1 * c nm.2 * r ^ k|
  have hfps := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (lam : ℂ)
  have hr_ball : (r : ℂ) ∈ Metric.eball (0 : ℂ) 1 :=
    norm_lt_one_mem_eball (by simpa [abs_of_nonneg hr0] using hr1)
  have hsum_abs : Summable (fun n : ℕ ↦ |c n| * r ^ n) := by
    have hser := (FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦
      Ring.choose ((lam : ℂ) + n - 1) n).summable_norm_apply
      (hfps.r_le.trans_lt' (by simpa using hr_ball))
    convert hser using 2 with n
    simp only [c, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    norm_cast
  have hsum_M0 : Summable (fun k : ℕ ↦ M k 0) := by
    have hprod := summable_sum_mul_antidiagonal_of_summable_mul
      (Summable.mul_of_nonneg hsum_abs hsum_abs
        (fun n ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr0 n))
        (fun n ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr0 n)))
    convert hprod using 1
    ext k
    refine Finset.sum_congr rfl fun nm hnm ↦ ?_
    have hk : nm.1 + nm.2 = k := Finset.mem_antidiagonal.mp hnm
    simp only [abs_mul, abs_pow, abs_of_nonneg hr0]
    rw [← hk, pow_add]
    ring
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
    (F := F) (f := fun θ ↦ ((g θ : ℝ) : ℂ)) M
    (fun k ↦ by fun_prop)
    (fun k ↦ Eventually.of_forall fun θ _ ↦ by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun nm _ ↦ ?_)
      have hexp_norm : ‖Complex.exp (Complex.I * ((nm.1 : ℤ) - (nm.2 : ℤ)) * θ)‖ = 1 := by
        have harg : Complex.I * ((nm.1 : ℤ) - (nm.2 : ℤ)) * (θ : ℂ) =
            Complex.I * ((((nm.1 : ℝ) - (nm.2 : ℝ)) * θ : ℝ) : ℂ) := by
          push_cast; ring
        rw [harg, Complex.norm_exp_I_mul_ofReal]
      rw [norm_mul, hexp_norm, mul_one, Complex.norm_real, Real.norm_eq_abs])
    (Eventually.of_forall fun _ _ ↦ hsum_M0)
    (intervalIntegrable_const (c := ∑' k : ℕ, M k 0))
    (Eventually.of_forall fun θ _ ↦ circleKernel_hasSum_cauchyProduct hr0 hr1 lam θ)
  have hint_c : HasSum (fun k : ℕ ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, F k θ)
      (∫ θ in (0 : ℝ)..2 * Real.pi, ((g θ : ℝ) : ℂ)) := hdom
  have hint_re : ∫ θ in (0 : ℝ)..2 * Real.pi, g θ =
      (∫ θ in (0 : ℝ)..2 * Real.pi, ((g θ : ℝ) : ℂ)).re := by
    have hg_cont : Continuous g :=
      Continuous.rpow_const (by fun_prop) (fun θ ↦ Or.inl (circlePoissonDenom_ne_zero hr0 hr1 θ))
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm
      ((Complex.continuous_ofReal.comp hg_cont).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    simpa only [Function.comp_apply, Complex.reCLM_apply, Complex.ofReal_re] using hcomm
  rw [hint_re, ← Complex.reCLM_apply, ← (Complex.reCLM.hasSum hint_c).tsum_eq]
  have hterm_eval : ∀ k : ℕ,
      (∫ θ in (0 : ℝ)..2 * Real.pi, F k θ).re =
        if Even k then 2 * Real.pi * (c (k / 2)) ^ 2 * (r ^ 2) ^ (k / 2) else 0 := by
    intro k
    have hint_sum : ∫ θ in (0 : ℝ)..2 * Real.pi, F k θ =
        ∑ nm ∈ Finset.antidiagonal k,
          ((c nm.1 * c nm.2 * r ^ k : ℝ) : ℂ) *
            ∫ θ in (0 : ℝ)..2 * Real.pi,
              Complex.exp (Complex.I * ((nm.1 : ℤ) - (nm.2 : ℤ)) * θ) := by
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun nm _ ↦ ?_
        rw [intervalIntegral.integral_const_mul]
      · intro nm _
        exact Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
    rw [hint_sum]
    have hsum_cexp :
        (∑ nm ∈ Finset.antidiagonal k,
          ((c nm.1 * c nm.2 * r ^ k : ℝ) : ℂ) *
            ∫ θ in (0 : ℝ)..2 * Real.pi,
              Complex.exp (Complex.I * ((nm.1 : ℤ) - (nm.2 : ℤ)) * θ)) =
        ∑ nm ∈ Finset.antidiagonal k,
          ((c nm.1 * c nm.2 * r ^ k : ℝ) : ℂ) *
            if nm.1 = nm.2 then (2 * Real.pi : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun nm _ ↦ ?_
      rw [← Int.cast_sub, integral_cexp_int_mul]
      simp only [sub_eq_zero, Int.ofNat_inj]
    rw [hsum_cexp, Complex.re_sum]
    by_cases hk : Even k
    · obtain ⟨n, rfl⟩ := hk
      have hk_even : Even (n + n) := ⟨n, rfl⟩
      have hk_div : (n + n) / 2 = n := by omega
      simp only [hk_even, ↓reduceIte, hk_div]
      rw [Finset.sum_eq_single (n, n)]
      · simp [-ofReal_pow, sq, pow_add]
        ring
      · intro nm hnm hne
        have hsum_nm : nm.1 + nm.2 = n + n := Finset.mem_antidiagonal.mp hnm
        have hneq : nm.1 ≠ nm.2 := fun heq ↦ hne (Prod.ext (by omega) (by omega))
        simp [hneq]
      · intro hnot
        exfalso
        apply hnot
        simp
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun nm hnm ↦ ?_
      have hsum_nm : nm.1 + nm.2 = k := Finset.mem_antidiagonal.mp hnm
      have hneq : nm.1 ≠ nm.2 := fun heq ↦ hk ⟨nm.1, by omega⟩
      simp [hneq]
  simp_rw [Complex.reCLM_apply, hterm_eval]
  have htsum_even : (∑' k : ℕ,
      if Even k then 2 * Real.pi * (c (k / 2)) ^ 2 * (r ^ 2) ^ (k / 2) else 0) =
      ∑' n : ℕ, 2 * Real.pi * (c n) ^ 2 * (r ^ 2) ^ n := by
    have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun a b h ↦ by dsimp at h; omega
    rw [← hinj.tsum_eq]
    · congr 1 with n
      have hev : Even (2 * n) := ⟨n, two_mul n⟩
      have hdiv : (2 * n) / 2 = n := Nat.mul_div_right n zero_lt_two
      simp [hev, hdiv]
    · intro k hk
      by_cases hev : Even k
      · obtain ⟨n, rfl⟩ := hev
        exact ⟨n, two_mul n⟩
      · simp [hev] at hk
  rw [htsum_even]
  simp_rw [mul_assoc (2 * Real.pi)]
  rw [tsum_mul_left, ordinaryHypergeometric_eq_tsum]
  congr 2 with n
  simp only [c, ring_choose_eq_ascPochhammer_div, ascPochhammer_eval_one, smul_eq_mul]
  ring

/-- Positivity of ${}_2F_1(\lambda, \lambda; 1; r^2) > 0$ for all $0 \le r < 1$ and
$\lambda \in \mathbb{R}$. -/
theorem twoF1_diag_one_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (lam : ℝ) :
    0 < ₂F₁ lam lam 1 (r ^ 2) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hbase : Continuous (fun t : ℝ ↦ 1 + r ^ 2 - 2 * r * Real.cos (t - 0)) := by fun_prop
  have hcont : Continuous (fun t : ℝ ↦ (1 + r ^ 2 - 2 * r * Real.cos (t - 0)) ^ (-lam)) :=
    hbase.rpow continuous_const fun t ↦ Or.inl (circlePoissonDenom_ne_zero hr0 hr1 (t - 0))
  have hint : 0 < ∫ t in (0 : ℝ)..2 * Real.pi,
      (1 + r ^ 2 - 2 * r * Real.cos (t - 0)) ^ (-lam) := by
    refine intervalIntegral.integral_pos (by positivity) hcont.continuousOn ?_
      ⟨0, ⟨le_rfl, by positivity⟩, Real.rpow_pos_of_pos (circlePoissonDenom_pos hr0 hr1 _) _⟩
    intro t _
    exact le_of_lt (Real.rpow_pos_of_pos (circlePoissonDenom_pos hr0 hr1 _) _)
  rw [integral_circle_kernel_eq_twoF1 hr0 hr1 lam 0] at hint
  exact pos_of_mul_pos_right hint (le_of_lt h2pi)

/-! ### Jones–Pewsey Density and Maximum Entropy Principle (Proposition 1) -/

/-- The Jones–Pewsey circular probability density with shape parameter $\lambda \in \mathbb{R}$,
radial parameter $0 \le r < 1$, and location $\Phi \in \mathbb{R}$:
$$p(t) = \frac{1}{2\pi\,{}_2F_1(\lambda, \lambda; 1; r^2)}
  \frac{1}{(1 + r^2 - 2 r \cos(t - \Phi))^\lambda}.$$ -/
noncomputable def jonesPewseyDensity (lam r Φ t : ℝ) : ℝ :=
  (2 * Real.pi * ₂F₁ lam lam 1 (r ^ 2))⁻¹ *
    (1 + r ^ 2 - 2 * r * Real.cos (t - Φ)) ^ (-lam)

/-- Unfolding lemma for `jonesPewseyDensity`. -/
theorem jonesPewseyDensity_def (lam r Φ t : ℝ) :
    jonesPewseyDensity lam r Φ t =
      (2 * Real.pi * ₂F₁ lam lam 1 (r ^ 2))⁻¹ *
        (1 + r ^ 2 - 2 * r * Real.cos (t - Φ)) ^ (-lam) :=
  rfl

/-- Strict positivity of the Jones–Pewsey density for $0 \le r < 1$. -/
theorem jonesPewseyDensity_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (lam Φ t : ℝ) :
    0 < jonesPewseyDensity lam r Φ t := by
  rw [jonesPewseyDensity_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hf : 0 < ₂F₁ lam lam 1 (r ^ 2) := twoF1_diag_one_pos hr0 hr1 lam
  have hd : 0 < (1 + r ^ 2 - 2 * r * Real.cos (t - Φ)) ^ (-lam) :=
    Real.rpow_pos_of_pos (circlePoissonDenom_pos hr0 hr1 (t - Φ)) (-lam)
  positivity

/-- Normalization $\int_0^{2\pi} p(t)\,dt = 1$ for the Jones–Pewsey density. -/
theorem integral_jonesPewseyDensity {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (lam Φ : ℝ) :
    ∫ t in (0 : ℝ)..2 * Real.pi, jonesPewseyDensity lam r Φ t = 1 := by
  simp only [jonesPewseyDensity_def, intervalIntegral.integral_const_mul,
    integral_circle_kernel_eq_twoF1 hr0 hr1 lam Φ]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hf : ₂F₁ lam lam 1 (r ^ 2) ≠ 0 := (twoF1_diag_one_pos hr0 hr1 lam).ne'
  field_simp

/-- Exponential-family log-density identity relating $\log p(t)$ to the Busemann function
`circleBusemann r Φ t`. -/
theorem log_jonesPewseyDensity_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (lam Φ t : ℝ) :
    Real.log (jonesPewseyDensity lam r Φ t) =
      -Real.log (2 * Real.pi * ₂F₁ lam lam 1 (r ^ 2)) -
        lam * Real.log (1 - r ^ 2) + lam * circleBusemann r Φ t := by
  have hz : 0 < 2 * Real.pi * ₂F₁ lam lam 1 (r ^ 2) :=
    mul_pos (by positivity) (twoF1_diag_one_pos hr0 hr1 lam)
  have hd : 0 < 1 + r ^ 2 - 2 * r * Real.cos (t - Φ) :=
    circlePoissonDenom_pos hr0 hr1 (t - Φ)
  rw [jonesPewseyDensity_def, Real.log_mul (inv_ne_zero hz.ne') (Real.rpow_pos_of_pos hd _).ne',
    Real.log_inv, Real.log_rpow hd, circleBusemann_eq_sub hr0 hr1 Φ t]
  ring

private lemma jonesPewsey_continuous {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (lam Φ : ℝ) :
    Continuous (jonesPewseyDensity lam r Φ) := by
  unfold jonesPewseyDensity
  have hbase : Continuous (fun t : ℝ ↦ 1 + r ^ 2 - 2 * r * Real.cos (t - Φ)) := by fun_prop
  exact continuous_const.mul (hbase.rpow continuous_const fun t ↦
    Or.inl (circlePoissonDenom_ne_zero hr0 hr1 (t - Φ)))

private lemma circleBusemann_continuous {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (Φ : ℝ) :
    Continuous (circleBusemann r Φ) := by
  unfold circleBusemann
  have hnum : Continuous (fun _ : ℝ ↦ 1 - r ^ 2) := continuous_const
  have hden : Continuous (fun t : ℝ ↦ 1 + r ^ 2 - 2 * r * Real.cos (t - Φ)) := by fun_prop
  refine (hnum.div hden fun t ↦ circlePoissonDenom_ne_zero hr0 hr1 (t - Φ)).log fun t ↦ ?_
  exact div_ne_zero (sub_pos.mpr (by nlinarith)).ne' (circlePoissonDenom_ne_zero hr0 hr1 (t - Φ))

/-- **Proposition 1** (Maximum Entropy on the Circle with Fixed Mean Busemann Distance):
among all integrable non-negative densities $p$ on $(0, 2\pi]$ normalized by
$\int_0^{2\pi} p(t)\,dt = 1$ and sharing the expected Busemann distance of the
Jones–Pewsey distribution $q = \mathrm{jonesPewseyDensity}\ \lambda\ r\ \Phi$, the Jones–Pewsey
density maximizes Shannon differential entropy
$H(p) = -\int_0^{2\pi} p(t) \log p(t)\,dt$. -/
theorem jonesPewsey_maximizes_circleEntropy {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (lam Φ : ℝ) {p : ℝ → ℝ}
    (hp_nonneg : ∀ t ∈ Set.Ioc 0 (2 * Real.pi), 0 ≤ p t)
    (hp_int : IntervalIntegrable p volume 0 (2 * Real.pi))
    (hp_log_int : IntervalIntegrable (fun t ↦ p t * Real.log (p t)) volume 0 (2 * Real.pi))
    (hp_bus_int : IntervalIntegrable (fun t ↦ p t * circleBusemann r Φ t) volume 0 (2 * Real.pi))
    (hp_norm : ∫ t in (0 : ℝ)..2 * Real.pi, p t = 1)
    (hp_busemann : ∫ t in (0 : ℝ)..2 * Real.pi, p t * circleBusemann r Φ t =
      ∫ t in (0 : ℝ)..2 * Real.pi, jonesPewseyDensity lam r Φ t * circleBusemann r Φ t) :
    (-∫ t in (0 : ℝ)..2 * Real.pi, p t * Real.log (p t)) ≤
      (-∫ t in (0 : ℝ)..2 * Real.pi,
        jonesPewseyDensity lam r Φ t * Real.log (jonesPewseyDensity lam r Φ t)) := by
  let q := jonesPewseyDensity lam r Φ
  let a := -Real.log (2 * Real.pi * ₂F₁ lam lam 1 (r ^ 2)) - lam * Real.log (1 - r ^ 2)
  have hq_cont : Continuous q := jonesPewsey_continuous hr0 hr1 lam Φ
  have hb_cont : Continuous (circleBusemann r Φ) := circleBusemann_continuous hr0 hr1 Φ
  have hq_int : IntervalIntegrable q volume 0 (2 * Real.pi) := hq_cont.intervalIntegrable _ _
  have hq_log_int : IntervalIntegrable (fun t ↦ q t * Real.log (q t)) volume 0 (2 * Real.pi) :=
    (hq_cont.mul (hq_cont.log fun t ↦
      (jonesPewseyDensity_pos hr0 hr1 lam Φ t).ne')).intervalIntegrable _ _
  have hq_bus_int : IntervalIntegrable (fun t ↦ q t * circleBusemann r Φ t)
      volume 0 (2 * Real.pi) := (hq_cont.mul hb_cont).intervalIntegrable _ _
  have hp_logq : ∫ t in (0 : ℝ)..2 * Real.pi, p t * Real.log (q t) =
      ∫ t in (0 : ℝ)..2 * Real.pi, q t * Real.log (q t) := by
    have h1 : (fun t ↦ p t * Real.log (q t)) =
        fun t ↦ a * p t + lam * (p t * circleBusemann r Φ t) := by
      ext t
      rw [log_jonesPewseyDensity_eq hr0 hr1 lam Φ t]
      ring
    have h2 : (fun t ↦ q t * Real.log (q t)) =
        fun t ↦ a * q t + lam * (q t * circleBusemann r Φ t) := by
      ext t
      rw [log_jonesPewseyDensity_eq hr0 hr1 lam Φ t]
      ring
    rw [h1, h2,
      intervalIntegral.integral_add (hp_int.const_mul a) (hp_bus_int.const_mul lam),
      intervalIntegral.integral_add (hq_int.const_mul a) (hq_bus_int.const_mul lam),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hp_norm, integral_jonesPewseyDensity hr0 hr1 lam Φ, hp_busemann]
  have hkl_nonneg : 0 ≤ ∫ t in (0 : ℝ)..2 * Real.pi,
      q t * InformationTheory.klFun (p t / q t) := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    refine integral_nonneg_of_ae ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun t ht ↦ ?_
    exact mul_nonneg (le_of_lt (jonesPewseyDensity_pos hr0 hr1 lam Φ t))
      (InformationTheory.klFun_nonneg (div_nonneg (hp_nonneg t ht)
        (le_of_lt (jonesPewseyDensity_pos hr0 hr1 lam Φ t))))
  have hkl_eq : ∫ t in (0 : ℝ)..2 * Real.pi, q t * InformationTheory.klFun (p t / q t) =
      (∫ t in (0 : ℝ)..2 * Real.pi, p t * Real.log (p t)) -
        (∫ t in (0 : ℝ)..2 * Real.pi, q t * Real.log (q t)) := by
    have hfun : (fun t ↦ q t * InformationTheory.klFun (p t / q t)) =
        fun t ↦ (p t * Real.log (p t) - p t * Real.log (q t)) + (q t - p t) := by
      ext t
      rw [InformationTheory.klFun_apply]
      by_cases hp0 : p t = 0
      · simp [hp0]
      · have hq_pos := jonesPewseyDensity_pos hr0 hr1 lam Φ t
        have hcancel : q t * (p t / q t) = p t := mul_div_cancel₀ _ hq_pos.ne'
        rw [Real.log_div hp0 hq_pos.ne']
        calc
          q t * (p t / q t * (Real.log (p t) - Real.log (q t)) + 1 - p t / q t)
            = (q t * (p t / q t)) * (Real.log (p t) - Real.log (q t)) + q t -
                (q t * (p t / q t)) := by ring
          _ = (p t * Real.log (p t) - p t * Real.log (q t)) + (q t - p t) := by
              rw [hcancel]; ring
    have hp_logq_int : IntervalIntegrable (fun t ↦ p t * Real.log (q t))
        volume 0 (2 * Real.pi) := by
      have : (fun t ↦ p t * Real.log (q t)) =
          fun t ↦ a * p t + lam * (p t * circleBusemann r Φ t) := by
        ext t
        rw [log_jonesPewseyDensity_eq hr0 hr1 lam Φ t]
        ring
      rw [this]
      exact (hp_int.const_mul a).add (hp_bus_int.const_mul lam)
    rw [hfun, intervalIntegral.integral_add (hp_log_int.sub hp_logq_int) (hq_int.sub hp_int),
      intervalIntegral.integral_sub hp_log_int hp_logq_int,
      intervalIntegral.integral_sub hq_int hp_int,
      hp_logq, hp_norm, integral_jonesPewseyDensity hr0 hr1 lam Φ]
    ring
  linarith

/-- Strict inequality / equality characterization for Proposition 1: equality of Shannon entropy
holds if and only if $p = q$ almost everywhere on $(0, 2\pi]$. -/
theorem jonesPewsey_maximizes_circleEntropy_eq_iff {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (lam Φ : ℝ) {p : ℝ → ℝ}
    (hp_nonneg : ∀ t ∈ Set.Ioc 0 (2 * Real.pi), 0 ≤ p t)
    (hp_int : IntervalIntegrable p volume 0 (2 * Real.pi))
    (hp_log_int : IntervalIntegrable (fun t ↦ p t * Real.log (p t)) volume 0 (2 * Real.pi))
    (hp_bus_int : IntervalIntegrable (fun t ↦ p t * circleBusemann r Φ t) volume 0 (2 * Real.pi))
    (hp_norm : ∫ t in (0 : ℝ)..2 * Real.pi, p t = 1)
    (hp_busemann : ∫ t in (0 : ℝ)..2 * Real.pi, p t * circleBusemann r Φ t =
      ∫ t in (0 : ℝ)..2 * Real.pi, jonesPewseyDensity lam r Φ t * circleBusemann r Φ t) :
    (-∫ t in (0 : ℝ)..2 * Real.pi, p t * Real.log (p t)) =
      (-∫ t in (0 : ℝ)..2 * Real.pi,
        jonesPewseyDensity lam r Φ t * Real.log (jonesPewseyDensity lam r Φ t)) ↔
    p =ᵐ[volume.restrict (Set.Ioc 0 (2 * Real.pi))] jonesPewseyDensity lam r Φ := by
  let q := jonesPewseyDensity lam r Φ
  let a := -Real.log (2 * Real.pi * ₂F₁ lam lam 1 (r ^ 2)) - lam * Real.log (1 - r ^ 2)
  have hq_cont : Continuous q := jonesPewsey_continuous hr0 hr1 lam Φ
  have hb_cont : Continuous (circleBusemann r Φ) := circleBusemann_continuous hr0 hr1 Φ
  have hq_int : IntervalIntegrable q volume 0 (2 * Real.pi) := hq_cont.intervalIntegrable _ _
  have hq_log_int : IntervalIntegrable (fun t ↦ q t * Real.log (q t)) volume 0 (2 * Real.pi) :=
    (hq_cont.mul (hq_cont.log fun t ↦
      (jonesPewseyDensity_pos hr0 hr1 lam Φ t).ne')).intervalIntegrable _ _
  have hq_bus_int : IntervalIntegrable (fun t ↦ q t * circleBusemann r Φ t)
      volume 0 (2 * Real.pi) := (hq_cont.mul hb_cont).intervalIntegrable _ _
  have hp_logq_int : IntervalIntegrable (fun t ↦ p t * Real.log (q t))
      volume 0 (2 * Real.pi) := by
    have : (fun t ↦ p t * Real.log (q t)) =
        fun t ↦ a * p t + lam * (p t * circleBusemann r Φ t) := by
      ext t
      rw [log_jonesPewseyDensity_eq hr0 hr1 lam Φ t]
      ring
    rw [this]
    exact (hp_int.const_mul a).add (hp_bus_int.const_mul lam)
  have hp_logq : ∫ t in (0 : ℝ)..2 * Real.pi, p t * Real.log (q t) =
      ∫ t in (0 : ℝ)..2 * Real.pi, q t * Real.log (q t) := by
    have h1 : (fun t ↦ p t * Real.log (q t)) =
        fun t ↦ a * p t + lam * (p t * circleBusemann r Φ t) := by
      ext t
      rw [log_jonesPewseyDensity_eq hr0 hr1 lam Φ t]
      ring
    have h2 : (fun t ↦ q t * Real.log (q t)) =
        fun t ↦ a * q t + lam * (q t * circleBusemann r Φ t) := by
      ext t
      rw [log_jonesPewseyDensity_eq hr0 hr1 lam Φ t]
      ring
    rw [h1, h2,
      intervalIntegral.integral_add (hp_int.const_mul a) (hp_bus_int.const_mul lam),
      intervalIntegral.integral_add (hq_int.const_mul a) (hq_bus_int.const_mul lam),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hp_norm, integral_jonesPewseyDensity hr0 hr1 lam Φ, hp_busemann]
  let g : ℝ → ℝ := fun t ↦ q t * InformationTheory.klFun (p t / q t)
  have hg_fun : g = fun t ↦ (p t * Real.log (p t) - p t * Real.log (q t)) + (q t - p t) := by
    ext t
    simp only [g, InformationTheory.klFun_apply]
    by_cases hp0 : p t = 0
    · simp [hp0]
    · have hq_pos := jonesPewseyDensity_pos hr0 hr1 lam Φ t
      have hcancel : q t * (p t / q t) = p t := mul_div_cancel₀ _ hq_pos.ne'
      rw [Real.log_div hp0 hq_pos.ne']
      calc
        q t * (p t / q t * (Real.log (p t) - Real.log (q t)) + 1 - p t / q t)
          = (q t * (p t / q t)) * (Real.log (p t) - Real.log (q t)) + q t -
              (q t * (p t / q t)) := by ring
        _ = (p t * Real.log (p t) - p t * Real.log (q t)) + (q t - p t) := by
            rw [hcancel]; ring
  have hg_int : IntegrableOn g (Set.Ioc 0 (2 * Real.pi)) volume := by
    have hi : IntervalIntegrable g volume 0 (2 * Real.pi) := by
      rw [hg_fun]
      exact (hp_log_int.sub hp_logq_int).add (hq_int.sub hp_int)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp hi
  have hg_eq : ∫ t in (0 : ℝ)..2 * Real.pi, g t =
      (∫ t in (0 : ℝ)..2 * Real.pi, p t * Real.log (p t)) -
        (∫ t in (0 : ℝ)..2 * Real.pi, q t * Real.log (q t)) := by
    rw [hg_fun, intervalIntegral.integral_add (hp_log_int.sub hp_logq_int) (hq_int.sub hp_int),
      intervalIntegral.integral_sub hp_log_int hp_logq_int,
      intervalIntegral.integral_sub hq_int hp_int,
      hp_logq, hp_norm, integral_jonesPewseyDensity hr0 hr1 lam Φ]
    ring
  rw [intervalIntegral.integral_of_le (by positivity)] at hg_eq
  have hg_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 (2 * Real.pi))] g := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun t ht ↦ ?_
    exact mul_nonneg (le_of_lt (jonesPewseyDensity_pos hr0 hr1 lam Φ t))
      (InformationTheory.klFun_nonneg (div_nonneg (hp_nonneg t ht)
        (le_of_lt (jonesPewseyDensity_pos hr0 hr1 lam Φ t))))
  constructor
  · intro heq
    have hzero : ∫ t in Set.Ioc 0 (2 * Real.pi), g t = 0 := by linarith
    have hae := (integral_eq_zero_iff_of_nonneg_ae hg_nonneg hg_int).mp hzero
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioc] with t ht0 ht
    have hq_pos := jonesPewseyDensity_pos hr0 hr1 lam Φ t
    have hkl0 : InformationTheory.klFun (p t / q t) = 0 :=
      (mul_eq_zero.mp ht0).resolve_left hq_pos.ne'
    have hdiv1 : p t / q t = 1 :=
      (InformationTheory.klFun_eq_zero_iff (div_nonneg (hp_nonneg t ht) hq_pos.le)).mp hkl0
    exact (div_eq_one_iff_eq hq_pos.ne').mp hdiv1
  · intro hae
    have hae_g : g =ᵐ[volume.restrict (Set.Ioc 0 (2 * Real.pi))] 0 := by
      filter_upwards [hae] with t ht
      dsimp only [g, Pi.zero_apply]
      rw [ht, div_self (jonesPewseyDensity_pos hr0 hr1 lam Φ t).ne',
        InformationTheory.klFun_one, mul_zero]
    have hzero : ∫ t in Set.Ioc 0 (2 * Real.pi), g t = 0 := by
      rw [integral_congr_ae hae_g]
      simp
    linarith

/-! ### Corollary 1 — Wrapped Cauchy Distribution and Conformal Barycenter -/

/-- The wrapped Cauchy (Poisson kernel) density on the circle $\mathbb{S}^1$ parameterized by
$w = r e^{i \Phi}$ ($0 \le r < 1$):
$$p_{\mathrm{wC}}(t) = \frac{1}{2\pi} \frac{1 - r^2}{1 - 2 r \cos(t - \Phi) + r^2}.$$ -/
noncomputable def wrappedCauchyDensity (r Φ t : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ((1 - r ^ 2) / (1 - 2 * r * Real.cos (t - Φ) + r ^ 2))

/-- Unfolding lemma for `wrappedCauchyDensity`. -/
theorem wrappedCauchyDensity_def (r Φ t : ℝ) :
    wrappedCauchyDensity r Φ t =
      (2 * Real.pi)⁻¹ * ((1 - r ^ 2) / (1 - 2 * r * Real.cos (t - Φ) + r ^ 2)) :=
  rfl

/-- Evaluation ${}_2F_1(1, 1; 1; x) = (1 - x)^{-1}$ for $0 \le x < 1$. -/
private theorem twoF1_one_one_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ₂F₁ (1 : ℝ) 1 1 x = (1 - x)⁻¹ := by
  rw [ordinaryHypergeometric_eq_tsum]
  dsimp only
  rw [← tsum_geometric_of_lt_one hx0 hx1]
  congr 1 with n
  simp only [ascPochhammer_eval_one, smul_eq_mul]
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

/-- At $\lambda = 1$, the Jones–Pewsey density coincides with the wrapped Cauchy density. -/
theorem jonesPewseyDensity_one_eq_wrappedCauchy {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (Φ t : ℝ) :
    jonesPewseyDensity 1 r Φ t = wrappedCauchyDensity r Φ t := by
  have hr2_0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_1 : r ^ 2 < 1 := by nlinarith
  have hd : 1 + r ^ 2 - 2 * r * Real.cos (t - Φ) ≠ 0 :=
    circlePoissonDenom_ne_zero hr0 hr1 (t - Φ)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1r : 1 - r ^ 2 ≠ 0 := (sub_pos.mpr hr2_1).ne'
  rw [jonesPewseyDensity_def, wrappedCauchyDensity_def, twoF1_one_one_one hr2_0 hr2_1,
    Real.rpow_neg_one]
  have hden : 1 - 2 * r * Real.cos (t - Φ) + r ^ 2 = 1 + r ^ 2 - 2 * r * Real.cos (t - Φ) := by
    ring
  rw [hden]
  field_simp

private lemma one_sub_mul_circleMap_ne_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, 1 - (r : ℂ) * z ≠ 0 := by
  intro z hz hzero
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hnorm : ‖(r : ℂ) * z‖ ≤ r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    nlinarith
  have h1 : (r : ℂ) * z = 1 := (sub_eq_zero.mp hzero).symm
  rw [h1, norm_one] at hnorm
  linarith

private lemma clog_one_sub_mul_differentiableOn {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    DifferentiableOn ℂ (fun z : ℂ ↦ Complex.log (1 - (r : ℂ) * z))
      (Metric.closedBall (0 : ℂ) 1) := by
  have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ {z : ℂ | 1 - (r : ℂ) * z ∈ Complex.slitPlane} := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    apply Complex.mem_slitPlane_iff.mpr
    left
    have hre_le : ((r : ℂ) * z).re ≤ r := by
      calc ((r : ℂ) * z).re = r * z.re := by simp
        _ ≤ r * ‖z‖ := mul_le_mul_of_nonneg_left (Complex.re_le_norm z) hr0
        _ ≤ r * 1 := mul_le_mul_of_nonneg_left hz hr0
        _ = r := mul_one r
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  exact DifferentiableOn.clog (by fun_prop) hsub

private lemma clog_one_sub_mul_diffContOnCl {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    DiffContOnCl ℂ (fun z : ℂ ↦ Complex.log (1 - (r : ℂ) * z)) (Metric.ball (0 : ℂ) 1) :=
  ((clog_one_sub_mul_differentiableOn hr0 hr1).mono
    Metric.closure_ball_subset_closedBall).diffContOnCl

private lemma circleMap_mem_closedBall_one (θ : ℝ) :
    circleMap 0 1 θ ∈ Metric.closedBall (0 : ℂ) 1 := by
  simp [Metric.mem_closedBall, norm_circleMap_zero]

private lemma continuous_deriv_circleMap_zero_one : Continuous (deriv (circleMap 0 1)) := by
  have h : deriv (circleMap 0 1) = fun θ : ℝ ↦ Complex.I * Complex.exp (Complex.I * θ) := by
    ext θ
    rw [deriv_circleMap, circleMap]
    simp [mul_comm]
  rw [h]
  fun_prop

private lemma integral_poisson_log_denom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ θ in (0 : ℝ)..2 * Real.pi,
      ((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ)) *
        Real.log (1 + r ^ 2 - 2 * r * Real.cos θ) =
      4 * Real.pi * Real.log (1 - r ^ 2) := by
  let h : ℂ → ℂ := fun z ↦ Complex.log (1 - (r : ℂ) * z)
  have hh_dc : DiffContOnCl ℂ h (Metric.ball (0 : ℂ) 1) := clog_one_sub_mul_diffContOnCl hr0 hr1
  have h1rz_dc : DiffContOnCl ℂ (fun z : ℂ ↦ (r : ℂ) * h z / (1 - (r : ℂ) * z))
      (Metric.ball (0 : ℂ) 1) := by
    have hnum : DifferentiableOn ℂ (fun z : ℂ ↦ (r : ℂ) * h z) (Metric.closedBall 0 1) :=
      (clog_one_sub_mul_differentiableOn hr0 hr1).const_mul (r : ℂ)
    have hden : DifferentiableOn ℂ (fun z : ℂ ↦ 1 - (r : ℂ) * z) (Metric.closedBall 0 1) := by
      fun_prop
    exact ((hnum.div hden (one_sub_mul_circleMap_ne_zero hr0 hr1)).mono
      Metric.closure_ball_subset_closedBall).diffContOnCl
  have hc1 : (∮ z in C((0 : ℂ), 1), (r : ℂ) * h z / (1 - (r : ℂ) * z)) = 0 :=
    h1rz_dc.circleIntegral_eq_zero zero_le_one
  have hr_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    exact hr1
  have hc2 : (∮ z in C((0 : ℂ), 1), (z - (r : ℂ))⁻¹ • h z) =
      (2 * Real.pi * Complex.I : ℂ) • h (r : ℂ) :=
    hh_dc.circleIntegral_sub_inv_smul hr_mem
  have hsum_ci : (∮ z in C((0 : ℂ), 1),
      ((r : ℂ) * h z / (1 - (r : ℂ) * z) + (z - (r : ℂ))⁻¹ • h z)) =
      (2 * Real.pi * Complex.I : ℂ) * h (r : ℂ) := by
    rw [circleIntegral.integral_add, hc1, hc2, zero_add, smul_eq_mul]
    · rw [circleIntegrable_iff]
      have hcomp : ContinuousOn (fun θ : ℝ ↦
          (r : ℂ) * h (circleMap 0 1 θ) / (1 - (r : ℂ) * circleMap 0 1 θ)) Set.univ :=
        h1rz_dc.continuousOn_ball.comp (continuous_circleMap 0 1).continuousOn
          (fun θ _ ↦ circleMap_mem_closedBall_one θ)
      have hcont : Continuous (fun θ : ℝ ↦
          deriv (circleMap 0 1) θ •
            ((r : ℂ) * h (circleMap 0 1 θ) / (1 - (r : ℂ) * circleMap 0 1 θ))) := by
        rw [← continuousOn_univ]
        exact continuous_deriv_circleMap_zero_one.continuousOn.smul hcomp
      exact hcont.intervalIntegrable _ _
    · rw [circleIntegrable_iff]
      have hne : ∀ θ : ℝ, circleMap 0 1 θ - (r : ℂ) ≠ 0 := by
        intro θ h0
        have hnorm := congr_arg norm (sub_eq_zero.mp h0)
        simp [norm_circleMap_zero, abs_of_nonneg hr0] at hnorm
        linarith
      have hh_circ : Continuous (fun θ : ℝ ↦ h (circleMap 0 1 θ)) := by
        rw [← continuousOn_univ]
        exact hh_dc.continuousOn_ball.comp (continuous_circleMap 0 1).continuousOn
          (fun θ _ ↦ circleMap_mem_closedBall_one θ)
      have hcont : Continuous (fun θ : ℝ ↦
          deriv (circleMap 0 1) θ • ((circleMap 0 1 θ - (r : ℂ))⁻¹ • h (circleMap 0 1 θ))) :=
        continuous_deriv_circleMap_zero_one.smul
          (((continuous_circleMap 0 1).sub continuous_const).inv₀ hne |>.smul hh_circ)
      exact hcont.intervalIntegrable _ _
  have hpt : ∀ θ : ℝ,
      deriv (circleMap 0 1) θ •
        ((r : ℂ) * h (circleMap 0 1 θ) / (1 - (r : ℂ) * circleMap 0 1 θ) +
          (circleMap 0 1 θ - (r : ℂ))⁻¹ • h (circleMap 0 1 θ)) =
      Complex.I * (((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ) : ℝ) : ℂ) *
        h (Complex.exp (Complex.I * θ)) := by
    intro θ
    have hcm : circleMap 0 1 θ = Complex.exp (Complex.I * θ) := by
      simp [circleMap, mul_comm (θ : ℂ) Complex.I]
    have hdcm : deriv (circleMap 0 1) θ = Complex.I * Complex.exp (Complex.I * θ) := by
      rw [deriv_circleMap, hcm, mul_comm]
    have h1rz : 1 - (r : ℂ) * Complex.exp (Complex.I * θ) ≠ 0 :=
      one_sub_mul_circleMap_ne_zero hr0 hr1 (Complex.exp (Complex.I * θ))
        (by simp [Metric.mem_closedBall, Complex.norm_exp_I_mul_ofReal])
    have h1rz' : 1 - Complex.exp (Complex.I * θ) * (r : ℂ) ≠ 0 := by
      simpa [mul_comm] using h1rz
    have hzr : Complex.exp (Complex.I * θ) - (r : ℂ) ≠ 0 := by
      intro h0
      have hnorm := congr_arg norm (sub_eq_zero.mp h0)
      simp [Complex.norm_exp_I_mul_ofReal, abs_of_nonneg hr0] at hnorm
      linarith
    have hexp_inv : Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ) = 1 := by
      rw [← Complex.exp_add]
      have h0 : Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero]
    have hexp_inv' : Complex.exp (Complex.I * θ) * Complex.exp (-(Complex.I * θ)) = 1 := by
      simpa only [neg_mul] using hexp_inv
    have hfac : ((1 + r ^ 2 - 2 * r * Real.cos θ : ℝ) : ℂ) =
        (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) *
          (Complex.exp (Complex.I * θ) - (r : ℂ)) * Complex.exp (-Complex.I * θ) := by
      rw [circlePoissonDenom_complex_factor r θ]
      calc
        (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) *
            (1 - (r : ℂ) * Complex.exp (-Complex.I * θ))
          = (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) *
              (Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ) -
                (r : ℂ) * Complex.exp (-Complex.I * θ)) := by rw [hexp_inv]
        _ = (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) *
              (Complex.exp (Complex.I * θ) - (r : ℂ)) * Complex.exp (-Complex.I * θ) := by ring
    have hexp_ne : Complex.exp (-Complex.I * θ) ≠ 0 := Complex.exp_ne_zero _
    rw [hdcm, hcm, smul_eq_mul, smul_eq_mul, ofReal_div, ofReal_sub, ofReal_one, ofReal_pow, hfac]
    field_simp
    calc
      Complex.exp (Complex.I * θ) * h (Complex.exp (Complex.I * θ)) *
          ((r : ℂ) * (Complex.exp (Complex.I * θ) - (r : ℂ)) +
            (1 - Complex.exp (Complex.I * θ) * (r : ℂ))) *
          Complex.exp (-(Complex.I * θ))
        = h (Complex.exp (Complex.I * θ)) * (1 - (r : ℂ) ^ 2) *
            (Complex.exp (Complex.I * θ) * Complex.exp (-(Complex.I * θ))) := by ring
      _ = h (Complex.exp (Complex.I * θ)) * (1 - (r : ℂ) ^ 2) := by
          rw [hexp_inv', mul_one]
  change ∫ θ in (0 : ℝ)..2 * Real.pi, deriv (circleMap 0 1) θ •
    ((r : ℂ) * h (circleMap 0 1 θ) / (1 - (r : ℂ) * circleMap 0 1 θ) +
      (circleMap 0 1 θ - (r : ℂ))⁻¹ • h (circleMap 0 1 θ)) = _ at hsum_ci
  simp_rw [hpt] at hsum_ci
  have hre_eq : (∫ θ in (0 : ℝ)..2 * Real.pi,
      (((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ) : ℝ) : ℂ) *
        h (Complex.exp (Complex.I * θ))).re =
      2 * Real.pi * (h (r : ℂ)).re := by
    have hmul : Complex.I * ∫ θ in (0 : ℝ)..2 * Real.pi,
        (((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ) : ℝ) : ℂ) *
          h (Complex.exp (Complex.I * θ)) =
        (2 * Real.pi * Complex.I : ℂ) * h (r : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      simpa only [mul_assoc] using hsum_ci
    have hdiv : ∫ θ in (0 : ℝ)..2 * Real.pi,
        (((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ) : ℝ) : ℂ) *
          h (Complex.exp (Complex.I * θ)) =
        (2 * Real.pi : ℂ) * h (r : ℂ) := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      calc
        Complex.I * ∫ θ in (0 : ℝ)..2 * Real.pi,
            (((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ) : ℝ) : ℂ) *
              h (Complex.exp (Complex.I * θ))
          = (2 * Real.pi * Complex.I : ℂ) * h (r : ℂ) := hmul
        _ = Complex.I * ((2 * Real.pi : ℂ) * h (r : ℂ)) := by ring
    rw [hdiv]
    simp
  have hlog_re : ∀ θ : ℝ,
      2 * (h (Complex.exp (Complex.I * θ))).re =
        Real.log (1 + r ^ 2 - 2 * r * Real.cos θ) := by
    intro θ
    simp only [h, Complex.log_re]
    have hnorm_sq : ‖1 - (r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ 2 =
        1 + r ^ 2 - 2 * r * Real.cos θ := by
      rw [Complex.sq_norm, Complex.normSq_apply, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, Complex.cos_ofReal_re,
        Complex.sin_ofReal_re, Complex.I_re, mul_zero, add_zero, Complex.sub_im, Complex.one_im,
        Complex.mul_im, Complex.add_im, Complex.cos_ofReal_im, Complex.sin_ofReal_im,
        Complex.I_im, mul_one, zero_add]
      calc
        (1 - r * Real.cos θ) * (1 - r * Real.cos θ) +
            (0 - r * Real.sin θ) * (0 - r * Real.sin θ)
          = 1 - 2 * r * Real.cos θ + r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        _ = 1 + r ^ 2 - 2 * r * Real.cos θ := by rw [Real.sin_sq_add_cos_sq]; ring
    rw [← hnorm_sq, Real.log_pow]
    norm_num
  have hhr_re : (h (r : ℂ)).re = Real.log (1 - r ^ 2) := by
    simp only [h, Complex.log_re]
    have hpos : 0 < 1 - r ^ 2 := sub_pos.mpr (by nlinarith)
    have heq : 1 - (r : ℂ) * (r : ℂ) = ((1 - r ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  have hint_real : ∫ θ in (0 : ℝ)..2 * Real.pi,
      ((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ)) *
        (h (Complex.exp (Complex.I * θ))).re =
      (∫ θ in (0 : ℝ)..2 * Real.pi,
        (((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ) : ℝ) : ℂ) *
          h (Complex.exp (Complex.I * θ))).re := by
    have hh_circ : Continuous (fun θ : ℝ ↦ h (Complex.exp (Complex.I * θ))) := by
      rw [← continuousOn_univ]
      exact hh_dc.continuousOn_ball.comp
        (by fun_prop : Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * θ))).continuousOn
        (fun θ _ ↦ by
          simp [Metric.mem_closedBall, Complex.norm_exp_I_mul_ofReal])
    have hcont : Continuous (fun θ : ℝ ↦
        (((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ) : ℝ) : ℂ) *
          h (Complex.exp (Complex.I * θ))) :=
      (Complex.continuous_ofReal.comp (continuous_const.div
        (continuous_const.sub (continuous_const.mul Real.continuous_cos))
        (circlePoissonDenom_ne_zero hr0 hr1))).mul hh_circ
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm
      (hcont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    simpa only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using hcomm
  calc
    ∫ θ in (0 : ℝ)..2 * Real.pi,
        ((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ)) *
          Real.log (1 + r ^ 2 - 2 * r * Real.cos θ)
      = ∫ θ in (0 : ℝ)..2 * Real.pi,
          2 * (((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ)) *
            (h (Complex.exp (Complex.I * θ))).re) := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [← hlog_re θ]
        ring
    _ = 2 * ∫ θ in (0 : ℝ)..2 * Real.pi,
          ((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ)) *
            (h (Complex.exp (Complex.I * θ))).re := by
        rw [intervalIntegral.integral_const_mul]
    _ = 2 * (2 * Real.pi * Real.log (1 - r ^ 2)) := by
        rw [hint_real, hre_eq, hhr_re]
    _ = 4 * Real.pi * Real.log (1 - r ^ 2) := by ring

/-- Expected Busemann distance under the wrapped Cauchy distribution ($\lambda = 1$):
$$\int_0^{2\pi} p_{\mathrm{wC}}(t) \, \beta_{e^{i t}}(r e^{i\Phi})\,dt =
  -\log(1 - r^2).$$ -/
theorem wrappedCauchy_expected_busemann {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (Φ : ℝ) :
    ∫ t in (0 : ℝ)..2 * Real.pi,
      wrappedCauchyDensity r Φ t * circleBusemann r Φ t = -Real.log (1 - r ^ 2) := by
  let g : ℝ → ℝ := fun θ ↦
    (2 * Real.pi)⁻¹ * ((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ)) *
      (Real.log (1 - r ^ 2) - Real.log (1 + r ^ 2 - 2 * r * Real.cos θ))
  have hper : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    simp [g, Real.cos_add_two_pi]
  have heq : (fun t ↦ wrappedCauchyDensity r Φ t * circleBusemann r Φ t) =
      fun t ↦ g (t - Φ) := by
    ext t
    rw [wrappedCauchyDensity_def, circleBusemann_eq_sub hr0 hr1 Φ t]
    simp only [g]
    have hden : 1 - 2 * r * Real.cos (t - Φ) + r ^ 2 = 1 + r ^ 2 - 2 * r * Real.cos (t - Φ) := by
      ring
    rw [hden]
  rw [heq, intervalIntegral.integral_comp_sub_right g Φ, zero_sub, sub_eq_add_neg]
  have hper_eq := hper.intervalIntegral_add_eq (-Φ) 0
  rw [add_comm (-Φ) (2 * Real.pi), zero_add] at hper_eq
  rw [hper_eq]
  have hsplit : g = fun θ ↦
      Real.log (1 - r ^ 2) * wrappedCauchyDensity r 0 θ -
        (2 * Real.pi)⁻¹ * (((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ)) *
          Real.log (1 + r ^ 2 - 2 * r * Real.cos θ)) := by
    ext θ
    simp only [g, wrappedCauchyDensity_def, sub_zero]
    have hden : 1 - 2 * r * Real.cos θ + r ^ 2 = 1 + r ^ 2 - 2 * r * Real.cos θ := by ring
    rw [hden]
    ring
  have hwc_cont : Continuous (wrappedCauchyDensity r 0) := by
    have : wrappedCauchyDensity r 0 = jonesPewseyDensity 1 r 0 := by
      ext θ
      exact (jonesPewseyDensity_one_eq_wrappedCauchy hr0 hr1 0 θ).symm
    rw [this]
    exact jonesPewsey_continuous hr0 hr1 1 0
  have hlog_cont : Continuous (fun θ ↦
      ((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ)) *
        Real.log (1 + r ^ 2 - 2 * r * Real.cos θ)) := by
    refine Continuous.mul ?_ ?_
    · exact continuous_const.div
        (continuous_const.sub (continuous_const.mul Real.continuous_cos))
        (circlePoissonDenom_ne_zero hr0 hr1)
    · exact (continuous_const.sub (continuous_const.mul Real.continuous_cos)).log
        (circlePoissonDenom_ne_zero hr0 hr1)
  have hwc_int : ∫ θ in (0 : ℝ)..2 * Real.pi, wrappedCauchyDensity r 0 θ = 1 := by
    simp_rw [← jonesPewseyDensity_one_eq_wrappedCauchy hr0 hr1 0]
    exact integral_jonesPewseyDensity hr0 hr1 1 0
  rw [hsplit, intervalIntegral.integral_sub
      ((hwc_cont.const_mul _).intervalIntegrable _ _)
      ((hlog_cont.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hwc_int, integral_poisson_log_denom hr0 hr1]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- **Corollary 1** (Conformal Barycenter of the Wrapped Cauchy Distribution):
for $w = r e^{i \Phi}$ with $0 \le r < 1$, the conformal barycenter condition
$$\int_0^{2\pi} p_{\mathrm{wC}}(t) \frac{e^{i t} - w}{1 - \overline{w} e^{i t}}
  \,dt = 0$$
holds on the unit circle. -/
theorem wrappedCauchy_conformal_barycenter {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (Φ : ℝ) :
    let w : ℂ := (r : ℂ) * Complex.exp (Complex.I * Φ)
    ∫ t in (0 : ℝ)..2 * Real.pi,
      (wrappedCauchyDensity r Φ t : ℂ) *
        ((Complex.exp (Complex.I * t) - w) / (1 - star w * Complex.exp (Complex.I * t))) = 0 := by
  intro w
  have hw_norm : ‖w‖ = r := by
    simp [w, abs_of_nonneg hr0, Complex.norm_exp_I_mul_ofReal]
  have hstar_w : star w = (r : ℂ) * Complex.exp (-Complex.I * Φ) := by
    have hconj : star (Complex.exp (Complex.I * Φ)) = Complex.exp (-Complex.I * Φ) := by
      change (starRingEnd ℂ) (Complex.exp (Complex.I * Φ)) = Complex.exp (-Complex.I * Φ)
      rw [← Complex.exp_conj]
      simp [neg_mul]
    simp [w, hconj]
  have h1sw_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, 1 - star w * z ≠ 0 := by
    intro z hz h0
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hnorm : ‖star w * z‖ ≤ r := by
      rw [norm_mul, norm_star, hw_norm]
      nlinarith
    have h1 : star w * z = 1 := (sub_eq_zero.mp h0).symm
    rw [h1, norm_one] at hnorm
    linarith
  let g : ℂ → ℂ := fun z ↦ ((1 - r ^ 2 : ℝ) : ℂ) / (1 - star w * z) ^ 2
  have hg_dc : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) 1) := by
    have hden : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - star w * z) ^ 2)
        (Metric.closedBall 0 1) := by
      fun_prop
    exact (((differentiableOn_const _).div hden
      (fun z hz ↦ pow_ne_zero 2 (h1sw_ne z hz))).mono
      Metric.closure_ball_subset_closedBall).diffContOnCl
  have hci : (∮ z in C((0 : ℂ), 1), g z) = 0 := hg_dc.circleIntegral_eq_zero zero_le_one
  have hpt : ∀ t : ℝ,
      (wrappedCauchyDensity r Φ t : ℂ) *
        ((Complex.exp (Complex.I * t) - w) / (1 - star w * Complex.exp (Complex.I * t))) =
      ((2 * Real.pi * Complex.I : ℂ)⁻¹) * (deriv (circleMap 0 1) t • g (circleMap 0 1 t)) := by
    intro t
    have hcm : circleMap 0 1 t = Complex.exp (Complex.I * t) := by
      simp [circleMap, mul_comm (t : ℂ) Complex.I]
    have hdcm : deriv (circleMap 0 1) t = Complex.I * Complex.exp (Complex.I * t) := by
      rw [deriv_circleMap, hcm, mul_comm]
    have hzw_ne : Complex.exp (Complex.I * t) - w ≠ 0 := by
      intro h0
      have hnorm := congr_arg norm (sub_eq_zero.mp h0)
      rw [Complex.norm_exp_I_mul_ofReal, hw_norm] at hnorm
      linarith
    have h1sw_t : 1 - star w * Complex.exp (Complex.I * t) ≠ 0 :=
      h1sw_ne (Complex.exp (Complex.I * t))
        (by simp [Metric.mem_closedBall, Complex.norm_exp_I_mul_ofReal])
    have hfac : ((1 - 2 * r * Real.cos (t - Φ) + r ^ 2 : ℝ) : ℂ) =
        (1 - star w * Complex.exp (Complex.I * t)) *
          (Complex.exp (Complex.I * t) - w) * Complex.exp (-Complex.I * t) := by
      have hcomm : ((1 - 2 * r * Real.cos (t - Φ) + r ^ 2 : ℝ) : ℂ) =
          ((1 + r ^ 2 - 2 * r * Real.cos (t - Φ) : ℝ) : ℂ) := by
        congr 1; ring
      rw [hcomm, circlePoissonDenom_complex_factor r (t - Φ)]
      have h1 : (r : ℂ) * Complex.exp (Complex.I * ((t - Φ : ℝ) : ℂ)) =
          star w * Complex.exp (Complex.I * t) := by
        rw [hstar_w, mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      have h2 : 1 - (r : ℂ) * Complex.exp (-Complex.I * ((t - Φ : ℝ) : ℂ)) =
          (Complex.exp (Complex.I * t) - w) * Complex.exp (-Complex.I * t) := by
        have hexp1 : Complex.exp (Complex.I * t) * Complex.exp (-Complex.I * t) = 1 := by
          rw [← Complex.exp_add]
          have h0 : Complex.I * (t : ℂ) + -Complex.I * (t : ℂ) = 0 := by ring
          rw [h0, Complex.exp_zero]
        have hexp2 : w * Complex.exp (-Complex.I * t) =
            (r : ℂ) * Complex.exp (-Complex.I * ((t - Φ : ℝ) : ℂ)) := by
          rw [mul_assoc, ← Complex.exp_add]
          congr 2
          push_cast
          ring
        rw [sub_mul, hexp1, hexp2]
      rw [h1, h2]
      ring
    have hexp_inv : Complex.exp (Complex.I * t) * Complex.exp (-(Complex.I * t)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [wrappedCauchyDensity_def, hdcm, hcm, smul_eq_mul]
    simp only [g, ofReal_mul, ofReal_inv, ofReal_ofNat, ofReal_div, hfac]
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have heneg : Complex.exp (-Complex.I * t) ≠ 0 := Complex.exp_ne_zero _
    field_simp
    rw [mul_assoc, hexp_inv, mul_one]
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul]
  change ((2 * Real.pi * Complex.I : ℂ)⁻¹) * (∮ z in C((0 : ℂ), 1), g z) = 0
  rw [hci, mul_zero]

/-! ### Remark 1 — Cardioid Distribution ($\lambda = -1$) -/

/-- The cardioid density on the circle $\mathbb{S}^1$ parameterized by location $\mu$ and
shape parameter $\rho \in [0, 1/2]$:
$$p_{\mathrm{cardio}}(t; \mu, \rho) = \frac{1}{2\pi} (1 + 2\rho \cos(t - \mu)).$$ -/
noncomputable def cardioidDensity (μ ρ t : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * (1 + 2 * ρ * Real.cos (t - μ))

/-- Unfolding lemma for `cardioidDensity`. -/
theorem cardioidDensity_def (μ ρ t : ℝ) :
    cardioidDensity μ ρ t = (2 * Real.pi)⁻¹ * (1 + 2 * ρ * Real.cos (t - μ)) :=
  rfl

/-- Polynomial evaluation ${}_2F_1(-1, -1; 1; x) = 1 + x$. -/
private theorem twoF1_neg_one_neg_one_one (x : ℝ) : ₂F₁ (-1 : ℝ) (-1 : ℝ) 1 x = 1 + x := by
  rw [ordinaryHypergeometric_eq_tsum]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have hzero : (ascPochhammer ℝ n).eval (-1 : ℝ) = 0 :=
      (ascPochhammer_eval_eq_zero_iff n (-1 : ℝ)).mpr ⟨1, by omega, by simp⟩
    simp [hzero]

/-- **Remark 1** (Cardioid Specialization $\lambda = -1$):
setting $\lambda = -1$ in the Jones–Pewsey family yields the cardioid density with location
$\mu = \Phi + \pi$ and parameter $\rho = r / (1 + r^2)$. -/
theorem jonesPewseyDensity_neg_one_eq_cardioid (r Φ t : ℝ) :
    jonesPewseyDensity (-1) r Φ t = cardioidDensity (Φ + Real.pi) (r / (1 + r ^ 2)) t := by
  have h1r2 : 0 < 1 + r ^ 2 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hcos : Real.cos (t - (Φ + Real.pi)) = -Real.cos (t - Φ) := by
    rw [show t - (Φ + Real.pi) = (t - Φ) - Real.pi by ring, Real.cos_sub_pi]
  rw [jonesPewseyDensity_def, cardioidDensity_def, twoF1_neg_one_neg_one_one, neg_neg,
    Real.rpow_one, hcos]
  field_simp
  ring

/-- For $0 \le r < 1$, the cardioid shape parameter $\rho = r / (1 + r^2)$ lies in $[0, 1/2)$. -/
theorem cardioid_param_mem {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 ≤ r / (1 + r ^ 2) ∧ r / (1 + r ^ 2) < 1 / 2 := by
  have h1r2 : 0 < 1 + r ^ 2 := by positivity
  refine ⟨div_nonneg hr0 h1r2.le, ?_⟩
  rw [div_lt_div_iff₀ h1r2 zero_lt_two]
  nlinarith [sq_pos_of_pos (sub_pos.mpr hr1)]

/-- Non-negativity of the cardioid density for $0 \le \rho \le 1/2$. -/
theorem cardioidDensity_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 2) (μ t : ℝ) :
    0 ≤ cardioidDensity μ ρ t := by
  rw [cardioidDensity_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos : -1 ≤ Real.cos (t - μ) := Real.neg_one_le_cos (t - μ)
  have hinner : 0 ≤ 1 + 2 * ρ * Real.cos (t - μ) := by nlinarith
  positivity

/-- Normalization $\int_0^{2\pi} p_{\mathrm{cardio}}(t; \mu, \rho)\,dt = 1$. -/
theorem integral_cardioidDensity (μ ρ : ℝ) :
    ∫ t in (0 : ℝ)..2 * Real.pi, cardioidDensity μ ρ t = 1 := by
  simp only [cardioidDensity_def, intervalIntegral.integral_const_mul]
  have hcos : ∫ t in (0 : ℝ)..2 * Real.pi, Real.cos (t - μ) = 0 := by
    rw [intervalIntegral.integral_comp_sub_right Real.cos μ]
    simp [integral_cos]
  have hcos_cont : Continuous (fun t : ℝ ↦ 2 * ρ * Real.cos (t - μ)) := by fun_prop
  rw [intervalIntegral.integral_add intervalIntegrable_const (hcos_cont.intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hcos]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [sub_zero, smul_eq_mul, mul_zero, add_zero]
  field_simp

end Papers.arxiv_2609_20410
