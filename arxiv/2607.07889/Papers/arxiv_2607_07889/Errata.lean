/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Pirjol, "The logistic-normal integral
   and the moments of the logistic-normal distribution", arXiv:2607.07889 (v2),
   https://arxiv.org/abs/2607.07889. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2607_07889.NumericalAlgorithm
public import «Papers».arxiv_2607_07889.AppellLerchZwegers
public import «Papers».arxiv_2607_07889.LogDerivativePoisson
public import «Papers».arxiv_2607_07889.GridEvaluations
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Source Discrepancy Counterexamples

This module provides formally verified counterexamples for the mathematical
discrepancies in `arXiv:2607.07889v2` (`paperR1.tex`) documented
in `Papers/arxiv_2607_07889/README.md` (`## Formalization Notes`).

## Main declarations

- `Papers.arxiv_2607_07889.erratum_prop2_counterexample`: Counterexample at $(k, t) = (2, 1)$ to
  the printed second-term exponent $-(k - 1)^2 t$ in Section 2, Proposition 2.1 (Eq. (7),
  `paperR1.tex`, line 203).
- `Papers.arxiv_2607_07889.erratum_A1mod_counterexample`: Counterexample at
  $(u, v, \tau) = (\frac{1}{2}, \frac{1}{2}, i)$ to the printed $-\frac{i}{2}$ sign in Section 3,
  Eq. (13) (`paperR1.tex`, lines 356–360).
- `Papers.arxiv_2607_07889.erratum_choice2_pi_counterexample`: Counterexample at
  $(z, t) = (0, 2\pi)$ to Section 3, Eq. (17) (`paperR1.tex`, lines 399–406, Remark 3.1(ii)
  specialization at $C = i\pi$, $v = 1/2$).
- `Papers.arxiv_2607_07889.erratum_R2def_counterexample` and
  `Papers.arxiv_2607_07889.erratum_g1Poisson_counterexample`: Counterexamples at $(z, t) = (1, 1)$
  to the printed leading term $\frac{1}{2}\tanh z$ in Section 4, Proposition 4.2 (`paperR1.tex`,
  lines 584–598).
- `Papers.arxiv_2607_07889.erratum_prop_phi2_sum_counterexample` and
  `Papers.arxiv_2607_07889.erratum_prop_phi2_neg_counterexample`: Counterexamples at
  $(k, t) = (1, 1)$ to the spurious factor $\frac{1}{2}$ before the sum (`paperR1.tex`, line 630)
  and the leading minus sign in the negative-$k$ relation (`paperR1.tex`, line 638) in Section 4,
  Proposition 4.3.
- `Papers.arxiv_2607_07889.erratum_phi3_example_counterexample`: Counterexample at $t = 1$ to
  the printed second term $3 t^2 (12 + 9t) e^{-t}$ in the Section 4 inline evaluation remark
  following Proposition 4.4 (`paperR1.tex`, line 661).
- `Papers.arxiv_2607_07889.erratum_trunc_S2_counterexample`: Counterexample at
  $(z, t, N) = (0, 1, 1)$ to the printed $q^{n^2 + n}$ numerator in Section 6, Definition 6.1(i)
  (`paperR1.tex`, lines 783–787).
- `Papers.arxiv_2607_07889.erratum_Trapez_denom_counterexample` and
  `Papers.arxiv_2607_07889.erratum_Trapez_finite_counterexample`: Counterexamples to Section 6,
  trapezoidal quadrature formula (`paperR1.tex`, lines 849–856), refuting both the printed
  $\cosh(h k z / 2)$ denominator at $(z, t, h, N_q) = (0, 2, 1/10, 100)$ and the universal
  $|E(h)| \le 10^{-42}$ ($t > 1$) claim at fixed $N_q = 100$, $h = 1/10$ at $(z, t) = (0, 100)$.

## Source correspondence

- `paperR1.tex` (`arXiv:2607.07889v2`), Section 2 (lines 199–208),
  Section 3 (lines 356–360, 399–406), Section 4 (lines 584–598, 626–662), and Section 6
  (lines 773–788, 849–856).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_07889

open MeasureTheory ProbabilityTheory Real Complex Set Filter
open scoped ENNReal NNReal BigOperators Topology

/-! ### Source Discrepancy Counterexamples (`Papers/arxiv_2607_07889/README.md`) -/

/-- Counterexample to Section 2, Proposition 2.1 (`\label{prop:2}`, `paperR1.tex`, line 203;
`arXiv:2607.07889v2`) at $(k, t) = (2, 1)$: the printed second term
$\frac{1}{2}(-1)^{k-1} e^{-(k-1)^2 t}$ uses exponent $-(k - 1)^2 t$ instead of the true
$-\frac{1}{2} k^2 t$ (`logisticNormalIntegral_grid`). -/
theorem erratum_prop2_counterexample :
    let k : ℕ := 2
    let t : ℝ := 1
    logisticNormalIntegral ((k : ℂ) * t) t ≠
      Complex.exp (-(1 / 2 : ℂ) * (k : ℂ) ^ 2 * t) *
        (∑ j ∈ Finset.range (k - 1),
          (-1 : ℂ) ^ j * Complex.exp ((1 / 2 : ℂ) * ((j : ℂ) - k + 1) ^ 2 * t)) +
        (1 / 2 : ℂ) * (-1 : ℂ) ^ (k - 1) * Complex.exp (-(((k : ℂ) - 1) ^ 2) * t) := by
  intro k t
  rw [logisticNormalIntegral_grid (show (0 : ℝ) < t by norm_num [t])
    (show 2 ≤ k by norm_num [k])]
  intro heq
  have hsub :
      (1 / 2 : ℂ) * (-1 : ℂ) ^ (k - 1) * Complex.exp (-(1 / 2 : ℂ) * (k : ℂ) ^ 2 * t) =
      (1 / 2 : ℂ) * (-1 : ℂ) ^ (k - 1) * Complex.exp (-(((k : ℂ) - 1) ^ 2) * t) := by
    linear_combination heq
  have hexp : Complex.exp (-2 : ℂ) = Complex.exp (-1 : ℂ) := by
    dsimp only [k, t] at hsub
    have h1 : -(1 / 2 : ℂ) * ((2 : ℕ) : ℂ) ^ 2 * ((1 : ℝ) : ℂ) = -2 := by norm_num
    have h2 : -((((2 : ℕ) : ℂ) - 1) ^ 2) * ((1 : ℝ) : ℂ) = -1 := by norm_num
    rw [h1, h2] at hsub
    linear_combination -2 * hsub
  have hre := congrArg Complex.re hexp
  have hc1 : Complex.exp (-2 : ℂ) = (Real.exp (-2) : ℂ) := by
    rw [Complex.ofReal_exp]; norm_num
  have hc2 : Complex.exp (-1 : ℂ) = (Real.exp (-1) : ℂ) := by
    rw [Complex.ofReal_exp]; norm_num
  rw [hc1, hc2, Complex.ofReal_re, Complex.ofReal_re] at hre
  exact (Real.exp_lt_exp.mpr (by norm_num : (-2 : ℝ) < -1)).ne hre

/-- Counterexample to Section 4, Proposition 4.2 (definition of $R_2(z, t)$, `paperR1.tex`,
lines 593–596; `arXiv:2607.07889v2`) at $(z, t) = (1, 1)$: the printed formula replaces the leading
$\frac{1}{2}\tanh(z/2)$ by $\frac{1}{2}\tanh z$. -/
theorem erratum_R2def_counterexample :
    (I / 2) * (jacobiTheta2Deriv (I * 1 / 2) (I * 1 / (2 * Real.pi)) /
      jacobiTheta2 (I * 1 / 2) (I * 1 / (2 * Real.pi))) ≠
    (1 / 2 : ℂ) * Complex.tanh 1 +
      Complex.sinh 1 * ∑' k : ℕ,
        (Complex.cosh (((k + 1 : ℕ) : ℂ) * 1) + Complex.cosh 1)⁻¹ := by
  have htrue := theta2LogDerivR2_eq_div_ofReal zero_lt_one 1
  simp only [Complex.ofReal_one] at htrue
  rw [htrue]
  unfold theta2LogDerivR2
  intro heq
  have hsub : (1 / 2 : ℂ) * Complex.tanh ((1 : ℂ) / 2) = (1 / 2 : ℂ) * Complex.tanh 1 := by
    linear_combination heq
  have htanh_eq : Complex.tanh ((1 : ℂ) / 2) = Complex.tanh 1 := by linear_combination 2 * hsub
  have hre := congrArg Complex.re htanh_eq
  have hcast1 : Complex.tanh ((1 : ℂ) / 2) = (Real.tanh (1 / 2) : ℂ) := by
    have : ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, ← Complex.ofReal_tanh]
  have hcast2 : Complex.tanh 1 = (Real.tanh 1 : ℂ) := by
    have : (1 : ℂ) = ((1 : ℝ) : ℂ) := rfl
    rw [this, ← Complex.ofReal_tanh]
  rw [hcast1, hcast2, Complex.ofReal_re, Complex.ofReal_re] at hre
  have hlt : Real.tanh (1 / 2) < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      div_lt_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)]
    rw [Real.sinh_eq, Real.sinh_eq, Real.cosh_eq, Real.cosh_eq]
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hexp_lt : Real.exp (-(1 / 2 : ℝ)) < Real.exp (1 / 2 : ℝ) :=
      Real.exp_lt_exp.mpr (by norm_num)
    have hhalf_sq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have hneg_half_sq : Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) = Real.exp (-1) := by
      rw [← Real.exp_add]; norm_num
    have hprod_half : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    have hprod_one : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_pos (-(1 / 2 : ℝ)), Real.exp_pos (-1)]
  exact hlt.ne hre

private lemma coshGaussianIntegralReal_pos (x : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < coshGaussianIntegralReal x t := by
  unfold coshGaussianIntegralReal
  have hnn : ((Real.toNNReal t : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht.le
  have hcont : Continuous (fun y : ℝ ↦
      ProbabilityTheory.gaussianPDFReal x (Real.toNNReal t) y * (Real.cosh (y / 2))⁻¹) := by
    have hfun : (fun y : ℝ ↦
        ProbabilityTheory.gaussianPDFReal x (Real.toNNReal t) y * (Real.cosh (y / 2))⁻¹) =
        fun y : ℝ ↦ (Real.sqrt (2 * Real.pi * t))⁻¹ *
          Real.exp (-(y - x) ^ 2 / (2 * t)) * (Real.cosh (y / 2))⁻¹ := by
      ext y; rw [ProbabilityTheory.gaussianPDFReal_def, hnn]
    rw [hfun]
    exact Continuous.mul (Continuous.mul continuous_const (Real.continuous_exp.comp (by fun_prop)))
      ((Real.continuous_cosh.comp (by fun_prop)).inv₀ fun u ↦ (Real.cosh_pos _).ne')
  have hint : Integrable (fun y : ℝ ↦
      ProbabilityTheory.gaussianPDFReal x (Real.toNNReal t) y * (Real.cosh (y / 2))⁻¹) := by
    have hc := (integrable_coshGaussianIntegrand ht (x : ℂ)).re
    refine hc.congr (ae_of_all _ fun y ↦ ?_)
    have hexp : Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (x : ℂ)) ^ 2) =
        ((Real.exp (-(y - x) ^ 2 / (2 * t)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have hcosh : Complex.cosh ((y : ℂ) / 2) = ((Real.cosh (y / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cosh]; push_cast; rfl
    have hcast :
        ((Real.sqrt (2 * Real.pi * t))⁻¹ : ℂ) *
          Complex.exp (-(1 / (2 * (t : ℂ))) * ((y : ℂ) - (x : ℂ)) ^ 2) *
          (Complex.cosh ((y : ℂ) / 2))⁻¹ =
        ((ProbabilityTheory.gaussianPDFReal x (Real.toNNReal t) y *
          (Real.cosh (y / 2))⁻¹ : ℝ) : ℂ) := by
      rw [hexp, hcosh, ProbabilityTheory.gaussianPDFReal_def, hnn]; push_cast; rfl
    have hre := congrArg Complex.re hcast
    rw [Complex.ofReal_re] at hre
    exact hre
  have hv : (Real.toNNReal t : ℝ≥0) ≠ 0 := by
    intro h0
    have h1 : ((Real.toNNReal t : ℝ≥0) : ℝ) = 0 := congrArg NNReal.toReal h0
    rw [hnn] at h1; linarith
  refine integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ)) hcont hint
    (fun y ↦ mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
      (inv_nonneg.mpr (Real.cosh_pos _).le)) ?_
  exact (mul_pos (ProbabilityTheory.gaussianPDFReal_pos x _ 0 hv)
    (inv_pos.mpr (Real.cosh_pos _))).ne'

/-- Counterexample to Section 4, Proposition 4.2 (series expansion for $g_1(z, t)$, `paperR1.tex`,
lines 584–598; `arXiv:2607.07889v2`) at $(z, t) = (1, 1)$ when evaluated with the printed $R_2$
on lines 593–596. -/
theorem erratum_g1Poisson_counterexample :
    let R2_printed : ℂ := (1 / 2 : ℂ) * Complex.tanh 1 +
      Complex.sinh 1 * ∑' k : ℕ,
        (Complex.cosh (((k + 1 : ℕ) : ℂ) * 1) + Complex.cosh 1)⁻¹
    jacobiTheta2 (I * 1 / 2) (I * 1 / (2 * Real.pi)) * genCoshGaussianIntegral 1 1 1 ≠
      4 * Real.pi * (theta2SeriesS1Deriv 1 1 - R2_printed * theta2SeriesS1 1 1 +
        1 * theta2SeriesS1 1 1) +
      2 * 1 * (theta2SeriesS2Deriv 1 1 - R2_printed * theta2SeriesS2 1 1 +
        1 * theta2SeriesS2 1 1) := by
  intro R2_printed
  have htrue := genCoshGaussianIntegral_one_theta2_series_ofReal zero_lt_one 1
  simp only [Complex.ofReal_one, div_one] at htrue
  rw [htrue]
  intro heq
  have hdiff : (theta2LogDerivR2 1 1 - R2_printed) *
      ((4 * Real.pi / 1) * theta2SeriesS1 1 1 + 2 * theta2SeriesS2 1 1) = 0 := by
    linear_combination -heq
  have hprod := coshGaussianIntegral_theta2_series zero_lt_one 1
  simp only [Complex.ofReal_one] at hprod
  have hprod_s : jacobiTheta2 (I * 1 / 2) (I * 1 / (2 * Real.pi)) * coshGaussianIntegral 1 1 =
      (4 * Real.pi / 1) * theta2SeriesS1 1 1 + 2 * theta2SeriesS2 1 1 := by
    unfold theta2SeriesS1 theta2SeriesS2
    simpa only [Complex.ofReal_one, div_one, mul_one] using hprod
  rw [← hprod_s] at hdiff
  rcases mul_eq_zero.mp hdiff with hR | hfac
  · apply erratum_R2def_counterexample
    have h1 := theta2LogDerivR2_eq_div_ofReal zero_lt_one 1
    simp only [Complex.ofReal_one] at h1
    rw [h1]
    exact sub_eq_zero.mp hR
  · rcases mul_eq_zero.mp hfac with hth | hg
    · have hne := jacobiTheta2_imag_half_ne_zero zero_lt_one 1
      simp only [Complex.ofReal_one] at hne
      exact hne hth
    · have hg_real := coshGaussianIntegral_ofReal 1 zero_lt_one
      simp only [Complex.ofReal_one] at hg_real
      rw [hg_real, Complex.ofReal_eq_zero] at hg
      exact (coshGaussianIntegralReal_pos 1 zero_lt_one).ne' hg

/-- Counterexample to Section 4, Proposition 4.3 (`\label{prop:phi2}`, `paperR1.tex`, line 630;
`arXiv:2607.07889v2`) at $(k, t) = (1, 1)$: the printed spurious factor $\frac{1}{2}$ before
the sum evaluates to $0$, whereas `genLogisticNormalIntegral_two_one_mul` gives
$\varphi_2(1, 1) = \frac{1}{2} e^{-\frac{1}{2}} \ne 0$. -/
theorem erratum_prop_phi2_sum_counterexample :
    let k : ℕ := 1
    let t : ℝ := 1
    genLogisticNormalIntegral 2 ((k : ℂ) * t) t ≠
      (-1 : ℂ) ^ k * Complex.exp (-(1 / 2 : ℂ) * (k : ℂ) ^ 2 * t) *
        ((1 / 2 : ℂ) * t - (1 / 2 : ℂ) *
          ∑ j ∈ Finset.range k,
            (-1 : ℂ) ^ j * t * (1 + (j : ℂ) ^ 2 * t) *
              Complex.exp ((1 / 2 : ℂ) * (j : ℂ) ^ 2 * t)) := by
  intro k t
  have hlhs : genLogisticNormalIntegral 2 ((k : ℂ) * t) t =
      (1 / 2 : ℂ) * Complex.exp (-(1 / 2 : ℂ)) := by
    dsimp only [k, t]
    simpa only [Nat.cast_one, Complex.ofReal_one, one_mul, mul_one] using
      genLogisticNormalIntegral_two_one_mul zero_lt_one
  have hrhs :
      (-1 : ℂ) ^ k * Complex.exp (-(1 / 2 : ℂ) * (k : ℂ) ^ 2 * t) *
        ((1 / 2 : ℂ) * t - (1 / 2 : ℂ) *
          ∑ j ∈ Finset.range k,
            (-1 : ℂ) ^ j * t * (1 + (j : ℂ) ^ 2 * t) *
              Complex.exp ((1 / 2 : ℂ) * (j : ℂ) ^ 2 * t)) = 0 := by
    dsimp only [k, t]
    rw [Finset.sum_range_one]
    simp only [Nat.cast_zero, pow_zero, Complex.ofReal_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, mul_one, mul_zero, Complex.exp_zero,
      sub_self]
  rw [hlhs, hrhs]
  exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)

/-- Counterexample to Section 4, Proposition 4.3 (`\label{prop:phi2}`, `paperR1.tex`, line 638;
`arXiv:2607.07889v2`) at $(k, t) = (1, 1)$ (negative index $-k = -1 < 0$): the printed formula
$-e^{(k + \frac{1}{2})t} \varphi_2((k + 1)t, t)$ is strictly negative, whereas the true parity
relation (`genLogisticNormalIntegral_two_neg_grid` and `genLogisticNormalIntegral_two_two_mul`)
gives $\varphi_2(-t, t) = +e^{\frac{3}{2}t} \varphi_2(2t, t) > 0$. -/
theorem erratum_prop_phi2_neg_counterexample :
    let k : ℤ := 1
    let t : ℝ := 1
    genLogisticNormalIntegral 2 (-(k : ℂ) * t) t ≠
      -Complex.exp (((k : ℂ) + 1 / 2) * t) *
        genLogisticNormalIntegral 2 (((k : ℂ) + 1) * t) t := by
  intro k t
  rw [genLogisticNormalIntegral_two_neg_grid (show (0 : ℝ) < t by norm_num [t]) k]
  intro heq
  have hmul :
      (2 : ℂ) * Complex.exp (((k : ℂ) + 1 / 2) * t) *
        genLogisticNormalIntegral 2 (((k : ℂ) + 1) * t) t = 0 := by
    linear_combination heq
  have hphi2 : genLogisticNormalIntegral 2 (((k : ℂ) + 1) * t) t = 0 :=
    (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _))
  have harg : ((k : ℂ) + 1) * (t : ℂ) = 2 * ((1 : ℝ) : ℂ) := by dsimp only [k, t]; norm_num
  have hval := genLogisticNormalIntegral_two_two_mul zero_lt_one
  rw [harg] at hphi2
  dsimp only [t] at hphi2
  rw [hval] at hphi2
  have hre := congrArg Complex.re hphi2
  have hc1 : Complex.exp (-(3 / 2 : ℂ) * ((1 : ℝ) : ℂ)) = (Real.exp (-(3 / 2)) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; norm_num
  have hc2 : Complex.exp (-2 * ((1 : ℝ) : ℂ)) = (Real.exp (-2) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; norm_num
  rw [hc1, hc2] at hre
  have hcast :
      (((1 : ℝ) : ℂ) * (1 + ((1 : ℝ) : ℂ)) * (Real.exp (-(3 / 2)) : ℂ) -
        (1 / 2 : ℂ) * ((1 : ℝ) : ℂ) * (Real.exp (-2) : ℂ)).re =
      2 * Real.exp (-(3 / 2)) - (1 / 2) * Real.exp (-2) := by
    have : (((1 : ℝ) : ℂ) * (1 + ((1 : ℝ) : ℂ)) * (Real.exp (-(3 / 2)) : ℂ) -
        (1 / 2 : ℂ) * ((1 : ℝ) : ℂ) * (Real.exp (-2) : ℂ)) =
        ((2 * Real.exp (-(3 / 2)) - (1 / 2) * Real.exp (-2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.ofReal_re]
  rw [hcast, Complex.zero_re] at hre
  have hlt : Real.exp (-2) < Real.exp (-(3 / 2)) := Real.exp_lt_exp.mpr (by norm_num)
  linarith [Real.exp_pos (-2)]

/-- Counterexample to the Section 4 inline evaluation remark following Proposition 4.4
(`paperR1.tex`, line 661; `arXiv:2607.07889v2`) at $t = 1$: the printed second term
$3 t^2 (12 + 9t) e^{-t}$ disagrees with the exact term $\frac{3}{8} t^2 (12 + 9t) e^{-2t}$
(`genLogisticNormalIntegral_three_five_halves`). -/
theorem erratum_phi3_example_counterexample :
    let t : ℝ := 1
    genLogisticNormalIntegral 3 ((5 / 2 : ℂ) * t) t ≠
      -(1 / 8 : ℂ) * (t : ℂ) ^ 2 * (12 + (t : ℂ)) * Complex.exp (-3 * (t : ℂ)) +
        3 * (t : ℂ) ^ 2 * (12 + 9 * (t : ℂ)) * Complex.exp (-(t : ℂ)) := by
  intro t
  rw [genLogisticNormalIntegral_three_five_halves (show (0 : ℝ) < t by norm_num [t])]
  intro heq
  have hsub :
      (3 / 8 : ℂ) * (t : ℂ) ^ 2 * (12 + 9 * (t : ℂ)) * Complex.exp (-2 * (t : ℂ)) =
      3 * (t : ℂ) ^ 2 * (12 + 9 * (t : ℂ)) * Complex.exp (-(t : ℂ)) := by
    linear_combination heq
  dsimp only [t] at hsub
  have hc1 : Complex.exp (-2 * ((1 : ℝ) : ℂ)) = (Real.exp (-2) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; norm_num
  have hc2 : Complex.exp (-((1 : ℝ) : ℂ)) = (Real.exp (-1) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; norm_num
  rw [hc1, hc2] at hsub
  have hre := congrArg Complex.re hsub
  have hl : ((3 / 8 : ℂ) * ((1 : ℝ) : ℂ) ^ 2 * (12 + 9 * ((1 : ℝ) : ℂ)) *
      (Real.exp (-2) : ℂ)).re = (63 / 8 : ℝ) * Real.exp (-2) := by
    have : (3 / 8 : ℂ) * ((1 : ℝ) : ℂ) ^ 2 * (12 + 9 * ((1 : ℝ) : ℂ)) * (Real.exp (-2) : ℂ) =
        (((63 / 8 : ℝ) * Real.exp (-2) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  have hr : (3 * ((1 : ℝ) : ℂ) ^ 2 * (12 + 9 * ((1 : ℝ) : ℂ)) * (Real.exp (-1) : ℂ)).re =
      63 * Real.exp (-1) := by
    have : 3 * ((1 : ℝ) : ℂ) ^ 2 * (12 + 9 * ((1 : ℝ) : ℂ)) * (Real.exp (-1) : ℂ) =
        ((63 * Real.exp (-1) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  rw [hl, hr] at hre
  have hlt : Real.exp (-2) < Real.exp (-1) := Real.exp_lt_exp.mpr (by norm_num)
  linarith [Real.exp_pos (-2)]

/-- Counterexample to Section 3, Eq. (17) (`paperR1.tex`, lines 399–406; `arXiv:2607.07889v2`,
Remark 3.1(ii) specialization at $C = i\pi$, $v = 1/2$) at $(z, t) = (0, 2\pi)$: the
printed second sum omits $(-1)^k$ and uses $+$ instead of $-$ in the denominator
$1 + q_1^{2k - 1} e^{\frac{2\pi i}{t}z}$. -/
theorem erratum_choice2_pi_counterexample :
    let t : ℝ := 2 * Real.pi
    let q : ℂ := Complex.exp (-(1 / 2 : ℂ) * (t : ℂ))
    let q1 : ℂ := Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)))
    jacobiTheta2 0 (I * (t : ℂ) / (2 * Real.pi)) * coshGaussianIntegral 0 t ≠
      2 * Complex.exp (-(1 / 2 : ℂ) * 0) *
        (∑' k : ℤ, q ^ ((k : ℂ) ^ 2 + (k : ℂ)) / (1 + q ^ (2 * (k : ℂ)) * Complex.exp (-0))) +
      (4 * Real.pi / (t : ℂ)) * Complex.exp (Real.pi * I * 0 / (t : ℂ) - 0 ^ 2 / (2 * (t : ℂ))) *
        (∑' k : ℤ, q1 ^ ((k : ℂ) ^ 2 - 1 / 4) /
          (1 + q1 ^ (2 * (k : ℂ) - 1) * Complex.exp (2 * Real.pi * I / (t : ℂ) * 0))) := by
  intro t q q1
  have ht : 0 < t := by dsimp only [t]; positivity
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hq_eq : q = ((Real.exp (-Real.pi) : ℝ) : ℂ) := by
    dsimp only [q, t]
    rw [Complex.ofReal_exp]
    congr 1; push_cast; ring
  have hq1_eq : q1 = ((Real.exp (-Real.pi) : ℝ) : ℂ) := by
    dsimp only [q1, t]
    rw [Complex.ofReal_exp]
    congr 1; push_cast; field_simp [hpi0]
  have hz₁ : ∀ k : ℤ,
      Complex.exp (2 * Real.pi * I *
        ((k : ℂ) * (I * (t : ℂ) / (2 * Real.pi)) + (1 / 2 + I * 0 / (2 * Real.pi)))) ≠ 1 := by
    intro k hk
    have hsplit : 2 * Real.pi * I *
        ((k : ℂ) * (I * (t : ℂ) / (2 * Real.pi)) + (1 / 2 + I * 0 / (2 * Real.pi))) =
        ((-(k : ℝ) * t : ℝ) : ℂ) + Real.pi * I := by
      dsimp only [t]; push_cast; field_simp [hpi0]; ring_nf; simp [Complex.I_sq]; ring
    rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I] at hk
    have hre := congrArg Complex.re hk
    rw [mul_neg_one, Complex.neg_re, Complex.exp_ofReal_re, Complex.one_re] at hre
    linarith [Real.exp_pos (-(k : ℝ) * t)]
  have htrue := appellLerch_choice2_pi ht 0 hz₁
  have hterm_true_real : ∀ k : ℤ,
      (-1 : ℂ) ^ k *
        (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((k : ℂ) ^ 2 - 1 / 4)) /
          (1 - Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (k : ℂ) - 1)) *
            Complex.exp (2 * Real.pi * I / (t : ℂ) * 0))) =
      (((-1 : ℝ) ^ k *
        (Real.exp (-Real.pi * ((k : ℝ) ^ 2 - 1 / 4)) /
          (1 - Real.exp (-Real.pi * (2 * (k : ℝ) - 1)))) : ℝ) : ℂ) := by
    intro k
    dsimp only [t]
    have hnum : Complex.exp (-(2 * Real.pi ^ 2 / ((2 * Real.pi : ℝ) : ℂ)) * ((k : ℂ) ^ 2 - 1 / 4)) =
        ((Real.exp (-Real.pi * ((k : ℝ) ^ 2 - 1 / 4)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; field_simp [hpi0]
    have hden : Complex.exp (-(2 * Real.pi ^ 2 / ((2 * Real.pi : ℝ) : ℂ)) * (2 * (k : ℂ) - 1)) =
        ((Real.exp (-Real.pi * (2 * (k : ℝ) - 1)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; field_simp [hpi0]
    simp only [mul_zero, Complex.exp_zero, mul_one]
    rw [hnum, hden]
    push_cast; rfl
  let a : ℤ → ℝ := fun k ↦
    (-1 : ℝ) ^ k *
      (Real.exp (-Real.pi * ((k : ℝ) ^ 2 - 1 / 4)) /
        (1 - Real.exp (-Real.pi * (2 * (k : ℝ) - 1))))
  have ha_symm : ∀ k : ℤ, a (1 - k) = a k := by
    intro k
    dsimp only [a]
    have hpow : (-1 : ℝ) ^ (1 - k) = -(-1 : ℝ) ^ k := by
      rw [zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one, div_eq_mul_inv,
        ← inv_zpow, inv_neg, inv_one]
      ring
    have hsq : -Real.pi * (((1 - k : ℤ) : ℝ) ^ 2 - 1 / 4) =
        -Real.pi * ((k : ℝ) ^ 2 - 1 / 4) + Real.pi * (2 * (k : ℝ) - 1) := by
      push_cast; ring
    have hlin : -Real.pi * (2 * ((1 - k : ℤ) : ℝ) - 1) =
        -(-Real.pi * (2 * (k : ℝ) - 1)) := by
      push_cast; ring
    have he_neg_inv : Real.exp (Real.pi * (2 * (k : ℝ) - 1)) =
        (Real.exp (-Real.pi * (2 * (k : ℝ) - 1)))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hpow, hsq, hlin, Real.exp_add, Real.exp_neg, he_neg_inv]
    have he_pos : 0 < Real.exp (-Real.pi * (2 * (k : ℝ) - 1)) := Real.exp_pos _
    have hden_ne : 1 - Real.exp (-Real.pi * (2 * (k : ℝ) - 1)) ≠ 0 := by
      intro h0
      have harg : -Real.pi * (2 * (k : ℝ) - 1) = 0 := by
        rw [← Real.exp_eq_one_iff]
        linarith
      have hne0 : (2 * (k : ℝ) - 1) ≠ 0 := by
        intro hz
        have : (2 * k - 1 : ℤ) = 0 := by exact_mod_cast hz
        omega
      exact hne0 ((mul_eq_zero.mp harg).resolve_left (neg_ne_zero.mpr Real.pi_ne_zero))
    have hinv_den : 1 - (Real.exp (-Real.pi * (2 * (k : ℝ) - 1)))⁻¹ ≠ 0 := by
      rw [inv_eq_one_div, one_sub_div he_pos.ne']
      exact div_ne_zero (fun h0 ↦ hden_ne (by linarith)) he_pos.ne'
    have hfrac :
        (Real.exp (-Real.pi * ((k : ℝ) ^ 2 - 1 / 4)) *
            (Real.exp (-Real.pi * (2 * (k : ℝ) - 1)))⁻¹) /
          (1 - (Real.exp (-Real.pi * (2 * (k : ℝ) - 1)))⁻¹) =
        -(Real.exp (-Real.pi * ((k : ℝ) ^ 2 - 1 / 4)) /
          (1 - Real.exp (-Real.pi * (2 * (k : ℝ) - 1)))) := by
      rw [← neg_div, div_eq_div_iff hinv_den hden_ne]
      have hsub : (Real.exp (-Real.pi * (2 * (k : ℝ) - 1)))⁻¹ *
          (1 - Real.exp (-Real.pi * (2 * (k : ℝ) - 1))) =
          (Real.exp (-Real.pi * (2 * (k : ℝ) - 1)))⁻¹ - 1 := by
        rw [mul_sub, mul_one, inv_mul_cancel₀ he_pos.ne']
      rw [mul_assoc, hsub]
      ring
    calc (-(-1 : ℝ) ^ k) *
          ((Real.exp (-Real.pi * ((k : ℝ) ^ 2 - 1 / 4)) *
              (Real.exp (-Real.pi * (2 * (k : ℝ) - 1)))⁻¹) /
            (1 - (Real.exp (-Real.pi * (2 * (k : ℝ) - 1)))⁻¹))
        = (-(-1 : ℝ) ^ k) * (-(Real.exp (-Real.pi * ((k : ℝ) ^ 2 - 1 / 4)) /
            (1 - Real.exp (-Real.pi * (2 * (k : ℝ) - 1))))) := by rw [hfrac]
      _ = _ := by ring
  have ha_summ : Summable a := by
    have hden_pos : 0 < 1 - Real.exp (-Real.pi) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos))
    let C : ℝ := Real.exp (Real.pi / 4) / (1 - Real.exp (-Real.pi))
    have hs := (summable_pow_mul_jacobiTheta₂_term_bound 0 zero_lt_one 0).mul_left C
    refine hs.of_norm_bounded fun k ↦ ?_
    simp only [Int.cast_abs, pow_zero, one_mul, mul_zero, zero_mul, sub_zero]
    have hden_ge : 1 - Real.exp (-Real.pi) ≤ |1 - Real.exp (-Real.pi * (2 * (k : ℝ) - 1))| := by
      rcases le_or_gt (1 : ℤ) k with hk | hk
      · have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hle : Real.exp (-Real.pi * (2 * (k : ℝ) - 1)) ≤ Real.exp (-Real.pi) :=
          Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
        have hpos1 : Real.exp (-Real.pi) < 1 :=
          Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos)
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
        have hge : Real.exp Real.pi ≤ Real.exp (-Real.pi * (2 * (k : ℝ) - 1)) :=
          Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
        have h1 : 1 < Real.exp Real.pi := Real.one_lt_exp_iff.mpr Real.pi_pos
        rw [abs_of_nonpos (by linarith)]
        have hsum2 : 2 ≤ Real.exp Real.pi + Real.exp (-Real.pi) := by
          linarith [Real.add_one_le_exp Real.pi, Real.add_one_le_exp (-Real.pi)]
        linarith
    have h1 : ‖a k‖ = Real.exp (-Real.pi * ((k : ℝ) ^ 2 - 1 / 4)) /
        |1 - Real.exp (-Real.pi * (2 * (k : ℝ) - 1))| := by
      dsimp only [a]
      rw [Real.norm_eq_abs, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, abs_div,
        abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (-Real.pi * ((k : ℝ) ^ 2 - 1 / 4)) ≤
        Real.exp (Real.pi / 4) * Real.exp (-Real.pi * (k : ℝ) ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    rw [h1]
    calc Real.exp (-Real.pi * ((k : ℝ) ^ 2 - 1 / 4)) /
          |1 - Real.exp (-Real.pi * (2 * (k : ℝ) - 1))|
        ≤ Real.exp (-Real.pi * ((k : ℝ) ^ 2 - 1 / 4)) / (1 - Real.exp (-Real.pi)) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hden_ge
      _ ≤ (Real.exp (Real.pi / 4) * Real.exp (-Real.pi * (k : ℝ) ^ 2)) /
            (1 - Real.exp (-Real.pi)) :=
          div_le_div_of_nonneg_right hexp_le hden_pos.le
      _ = C * Real.exp (-Real.pi * (k : ℝ) ^ 2) := by dsimp only [C]; ring
  let b : ℕ → ℝ := fun m ↦ a ((m : ℤ) + 1)
  have hb_summ : Summable b :=
    ha_summ.comp_injective (fun m n h ↦ by omega)
  have hsum_split : (∑' k : ℤ, a k) = 2 * ∑' m : ℕ, b m := by
    have hsplit : (∑' k : ℤ, a k) =
        (∑' k : ↑({k : ℤ | 1 ≤ k}), a k) + ∑' k : ↑({k : ℤ | 1 ≤ k}ᶜ), a k :=
      (ha_summ.tsum_subtype_add_tsum_subtype_compl ({k : ℤ | 1 ≤ k})).symm
    have h1 : (∑' k : ↑({k : ℤ | 1 ≤ k}), a k) = ∑' m : ℕ, b m := by
      let e₁ : ℕ ≃ ↑({k : ℤ | 1 ≤ k}) :=
        { toFun := fun m ↦ ⟨(m : ℤ) + 1, by simp only [Set.mem_ofPred_eq]; omega⟩
          invFun := fun k ↦ (k.1 - 1).toNat
          left_inv := fun m ↦ by simp
          right_inv := fun ⟨k, hk⟩ ↦ by
            have hk1 : (1 : ℤ) ≤ k := hk
            ext; simp; omega }
      rw [← e₁.tsum_eq]; rfl
    have h2 : (∑' k : ↑({k : ℤ | 1 ≤ k}ᶜ), a k) = ∑' m : ℕ, b m := by
      let e₂ : ℕ ≃ ↑({k : ℤ | 1 ≤ k}ᶜ) :=
        { toFun := fun m ↦ ⟨-(m : ℤ), by simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]; omega⟩
          invFun := fun k ↦ (-k.1).toNat
          left_inv := fun m ↦ by simp
          right_inv := fun ⟨k, hk⟩ ↦ by
            have hk0 : k ≤ 0 := by simp at hk; omega
            ext; simp; omega }
      rw [← e₂.tsum_eq]
      refine tsum_congr fun m ↦ ?_
      dsimp only [e₂, Equiv.coe_fn_mk, b]
      rw [← ha_symm (-(m : ℤ))]
      congr 1; ring
    rw [hsplit, h1, h2, two_mul]
  have hb_neg : (∑' m : ℕ, b m) < 0 := by
    have hb_split : (∑' m : ℕ, b m) = b 0 + ∑' m : ℕ, b (m + 1) :=
      hb_summ.tsum_eq_zero_add
    have hb_tail_le : ∑' m : ℕ, b (m + 1) ≤ ∑' m : ℕ, |b (m + 1)| :=
      Summable.tsum_le_tsum (fun m ↦ le_abs_self _)
        (hb_summ.comp_injective (fun m n h ↦ by omega))
        (hb_summ.abs.comp_injective (fun m n h ↦ by omega))
    have hb0 : b 0 = -(Real.exp (-Real.pi * (3 / 4)) / (1 - Real.exp (-Real.pi))) := by
      dsimp only [b, a]
      norm_num
    have hden_pos : 0 < 1 - Real.exp (-Real.pi) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos))
    have hq_lt : Real.exp (-Real.pi) < 1 / 2 := by
      have hexp3 : (2 : ℝ) < Real.exp Real.pi := by
        have h1 : (4 : ℝ) ≤ Real.exp Real.pi := by
          linarith [Real.pi_gt_three, Real.add_one_le_exp Real.pi]
        linarith
      rw [Real.exp_neg]; exact inv_lt_of_inv_lt₀ (by norm_num) (by norm_num; linarith)
    have hq_pos : 0 < Real.exp (-Real.pi) := Real.exp_pos _
    have htail_bound : ∀ m : ℕ,
        |b (m + 1)| ≤
          (Real.exp (-Real.pi * (3 / 4)) / (1 - Real.exp (-Real.pi))) *
            (Real.exp (-Real.pi)) ^ (m + 3) := by
      intro m
      dsimp only [b, a]
      have hden_ge : 1 - Real.exp (-Real.pi) ≤
          |1 - Real.exp (-Real.pi * (2 * ((((m + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) - 1))| := by
        have harg : -Real.pi * (2 * ((((m + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) - 1) ≤ -Real.pi := by
          push_cast; nlinarith [Real.pi_pos]
        have hle : Real.exp (-Real.pi * (2 * ((((m + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) - 1)) ≤
            Real.exp (-Real.pi) := Real.exp_le_exp.mpr harg
        rw [abs_of_nonneg (by linarith)]
        linarith
      have hexp_split :
          Real.exp (-Real.pi * (((((m + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) ^ 2 - 1 / 4)) =
          Real.exp (-Real.pi * (3 / 4)) *
            Real.exp (-Real.pi * ((((m + 1 : ℕ) : ℝ) + 1) ^ 2 - 1)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have hpow_le : Real.exp (-Real.pi * ((((m + 1 : ℕ) : ℝ) + 1) ^ 2 - 1)) ≤
          (Real.exp (-Real.pi)) ^ (m + 3) := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        push_cast
        nlinarith [Real.pi_pos, sq_nonneg (m : ℝ)]
      rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, abs_div,
        abs_of_pos (Real.exp_pos _)]
      have hsub_le :
          Real.exp (-Real.pi * (((((m + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) ^ 2 - 1 / 4)) /
            |1 - Real.exp (-Real.pi * (2 * ((((m + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) - 1))| ≤
          Real.exp (-Real.pi * (((((m + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) ^ 2 - 1 / 4)) /
            (1 - Real.exp (-Real.pi)) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hden_ge
      refine hsub_le.trans ?_
      have hnum_le :
          Real.exp (-Real.pi * (((((m + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) ^ 2 - 1 / 4)) ≤
          Real.exp (-Real.pi * (3 / 4)) * (Real.exp (-Real.pi)) ^ (m + 3) := by
        have heq_cast :
            Real.exp (-Real.pi * (((((m + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) ^ 2 - 1 / 4)) =
            Real.exp (-Real.pi * (3 / 4)) *
              Real.exp (-Real.pi * ((((m + 1 : ℕ) : ℝ) + 1) ^ 2 - 1)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        rw [heq_cast]
        exact mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
      calc Real.exp (-Real.pi * (((((m + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) ^ 2 - 1 / 4)) /
            (1 - Real.exp (-Real.pi))
          ≤ (Real.exp (-Real.pi * (3 / 4)) * (Real.exp (-Real.pi)) ^ (m + 3)) /
              (1 - Real.exp (-Real.pi)) := div_le_div_of_nonneg_right hnum_le hden_pos.le
        _ = (Real.exp (-Real.pi * (3 / 4)) / (1 - Real.exp (-Real.pi))) *
              (Real.exp (-Real.pi)) ^ (m + 3) := by ring
    have hgeom : Summable (fun m : ℕ ↦
        (Real.exp (-Real.pi * (3 / 4)) / (1 - Real.exp (-Real.pi))) *
          ((Real.exp (-Real.pi)) ^ 3 * (Real.exp (-Real.pi)) ^ m)) :=
      ((summable_geometric_of_lt_one hq_pos.le (by linarith)).mul_left _).mul_left _
    have htail_tsum_le : ∑' m : ℕ, |b (m + 1)| ≤
        (Real.exp (-Real.pi * (3 / 4)) / (1 - Real.exp (-Real.pi))) *
          ((Real.exp (-Real.pi)) ^ 3 * (1 - Real.exp (-Real.pi))⁻¹) := by
      calc ∑' m : ℕ, |b (m + 1)|
          ≤ ∑' m : ℕ, (Real.exp (-Real.pi * (3 / 4)) / (1 - Real.exp (-Real.pi))) *
              ((Real.exp (-Real.pi)) ^ 3 * (Real.exp (-Real.pi)) ^ m) := by
            refine Summable.tsum_le_tsum (fun m ↦ ?_)
              (hb_summ.abs.comp_injective (fun m n h ↦ by omega)) hgeom
            exact (htail_bound m).trans_eq (by rw [add_comm m 3, pow_add])
        _ = (Real.exp (-Real.pi * (3 / 4)) / (1 - Real.exp (-Real.pi))) *
              ((Real.exp (-Real.pi)) ^ 3 * ∑' m : ℕ, (Real.exp (-Real.pi)) ^ m) := by
            simp_rw [tsum_mul_left]
        _ = (Real.exp (-Real.pi * (3 / 4)) / (1 - Real.exp (-Real.pi))) *
              ((Real.exp (-Real.pi)) ^ 3 * (1 - Real.exp (-Real.pi))⁻¹) := by
            rw [tsum_geometric_of_lt_one hq_pos.le (by linarith)]
    have hgeom_small :
        (Real.exp (-Real.pi)) ^ 3 * (1 - Real.exp (-Real.pi))⁻¹ < 1 := by
      have h1 : (Real.exp (-Real.pi)) ^ 3 < (1 / 2 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ hq_lt hq_pos.le (by norm_num)
      have h2 : (1 - Real.exp (-Real.pi))⁻¹ < 2 := by
        rw [inv_lt_comm₀ hden_pos (by norm_num)]; linarith
      nlinarith [pow_pos hq_pos 3]
    have hfac_pos : 0 < Real.exp (-Real.pi * (3 / 4)) / (1 - Real.exp (-Real.pi)) :=
      div_pos (Real.exp_pos _) hden_pos
    have htail_strict : ∑' m : ℕ, b (m + 1) <
        Real.exp (-Real.pi * (3 / 4)) / (1 - Real.exp (-Real.pi)) := by
      calc ∑' m : ℕ, b (m + 1)
          ≤ ∑' m : ℕ, |b (m + 1)| := hb_tail_le
        _ ≤ (Real.exp (-Real.pi * (3 / 4)) / (1 - Real.exp (-Real.pi))) *
              ((Real.exp (-Real.pi)) ^ 3 * (1 - Real.exp (-Real.pi))⁻¹) := htail_tsum_le
        _ < (Real.exp (-Real.pi * (3 / 4)) / (1 - Real.exp (-Real.pi))) * 1 :=
            mul_lt_mul_of_pos_left hgeom_small hfac_pos
        _ = Real.exp (-Real.pi * (3 / 4)) / (1 - Real.exp (-Real.pi)) := mul_one _
    rw [hb_split, hb0]
    linarith
  have hsum2_re_neg :
      (∑' k : ℤ, (-1 : ℂ) ^ k *
        (Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * ((k : ℂ) ^ 2 - 1 / 4)) /
          (1 - Complex.exp (-(2 * Real.pi ^ 2 / (t : ℂ)) * (2 * (k : ℂ) - 1)) *
            Complex.exp (2 * Real.pi * I / (t : ℂ) * 0)))) =
      (((∑' k : ℤ, a k) : ℝ) : ℂ) := by
    simp_rw [hterm_true_real]
    rw [Complex.ofReal_tsum]
  rw [htrue, hsum2_re_neg]
  intro heq
  have hsum1_eq :
      (∑' k : ℤ, Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((k : ℂ) ^ 2 + (k : ℂ))) /
        (1 + Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (k : ℂ))) * Complex.exp (-0))) =
      ∑' k : ℤ, q ^ ((k : ℂ) ^ 2 + (k : ℂ)) / (1 + q ^ (2 * (k : ℂ)) * Complex.exp (-0)) := by
    refine tsum_congr fun k ↦ ?_
    dsimp only [q]
    have h1 : Complex.exp (-(1 / 2 : ℂ) * (t : ℂ)) ^ ((k : ℂ) ^ 2 + (k : ℂ)) =
        Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * ((k : ℂ) ^ 2 + (k : ℂ))) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _)]
      dsimp only [t]
      have harg : Complex.exp (-(1 / 2 : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) =
          ((Real.exp (-Real.pi) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [harg, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
      congr 1; push_cast; ring
    have h2 : Complex.exp (-(1 / 2 : ℂ) * (t : ℂ)) ^ (2 * (k : ℂ)) =
        Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) * (2 * (k : ℂ))) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _)]
      dsimp only [t]
      have harg : Complex.exp (-(1 / 2 : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) =
          ((Real.exp (-Real.pi) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [harg, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
      congr 1; push_cast; ring
    rw [h1, h2]
  rw [hsum1_eq] at heq
  have hterm_bad_real : ∀ k : ℤ,
      q1 ^ ((k : ℂ) ^ 2 - 1 / 4) /
        (1 + q1 ^ (2 * (k : ℂ) - 1) * Complex.exp (2 * Real.pi * I / (t : ℂ) * 0)) =
      ((Real.exp (-Real.pi * ((k : ℝ) ^ 2 - 1 / 4)) /
        (1 + Real.exp (-Real.pi * (2 * (k : ℝ) - 1))) : ℝ) : ℂ) := by
    intro k
    rw [hq1_eq]
    simp only [mul_zero, Complex.exp_zero, mul_one]
    have h1 : ((Real.exp (-Real.pi) : ℝ) : ℂ) ^ ((k : ℂ) ^ 2 - 1 / 4) =
        ((Real.exp (-Real.pi * ((k : ℝ) ^ 2 - 1 / 4)) : ℝ) : ℂ) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
        ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, Complex.ofReal_exp]
      congr 1; push_cast; ring
    have h2 : ((Real.exp (-Real.pi) : ℝ) : ℂ) ^ (2 * (k : ℂ) - 1) =
        ((Real.exp (-Real.pi * (2 * (k : ℝ) - 1)) : ℝ) : ℂ) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
        ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, Complex.ofReal_exp]
      congr 1; push_cast; ring
    rw [h1, h2]
    push_cast; rfl
  have hpref_eq :
      (4 * Real.pi / (t : ℂ)) * Complex.exp (Real.pi * I * 0 / (t : ℂ) - 0 ^ 2 / (2 * (t : ℂ))) =
      2 := by
    dsimp only [t]
    simp only [mul_zero, zero_div, zero_pow two_ne_zero, sub_zero, Complex.exp_zero, mul_one]
    push_cast; field_simp [hpi0]; ring
  rw [hpref_eq] at heq
  have hbad_eq :
      (((∑' k : ℤ, a k) : ℝ) : ℂ) =
      ∑' k : ℤ, q1 ^ ((k : ℂ) ^ 2 - 1 / 4) /
        (1 + q1 ^ (2 * (k : ℂ) - 1) * Complex.exp (2 * Real.pi * I / (t : ℂ) * 0)) := by
    have hdiff : (2 : ℂ) * ((((∑' k : ℤ, a k) : ℝ) : ℂ) -
        ∑' k : ℤ, q1 ^ ((k : ℂ) ^ 2 - 1 / 4) /
          (1 + q1 ^ (2 * (k : ℂ) - 1) * Complex.exp (2 * Real.pi * I / (t : ℂ) * 0))) = 0 := by
      linear_combination heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left two_ne_zero)
  simp_rw [hterm_bad_real] at hbad_eq
  have hsumm_r : Summable (fun k : ℤ ↦
      Real.exp (-Real.pi * ((k : ℝ) ^ 2 - 1 / 4)) /
        (1 + Real.exp (-Real.pi * (2 * (k : ℝ) - 1)))) := by
    have hs := (summable_pow_mul_jacobiTheta₂_term_bound 0 zero_lt_one 0).mul_left
      (Real.exp (Real.pi / 4))
    refine hs.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    simp only [Int.cast_abs, pow_zero, one_mul, mul_zero, zero_mul, sub_zero]
    have hden_ge : (1 : ℝ) ≤ 1 + Real.exp (-Real.pi * (2 * (k : ℝ) - 1)) := by
      linarith [Real.exp_pos (-Real.pi * (2 * (k : ℝ) - 1))]
    calc Real.exp (-Real.pi * ((k : ℝ) ^ 2 - 1 / 4)) /
          (1 + Real.exp (-Real.pi * (2 * (k : ℝ) - 1)))
        ≤ Real.exp (-Real.pi * ((k : ℝ) ^ 2 - 1 / 4)) := div_le_self (by positivity) hden_ge
      _ ≤ Real.exp (Real.pi / 4) * Real.exp (-Real.pi * (k : ℝ) ^ 2) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          linarith
  have hpos := hsumm_r.tsum_pos (fun k ↦ by positivity) 0 (by positivity)
  have hre := congrArg Complex.re hbad_eq
  rw [← Complex.ofReal_tsum, Complex.ofReal_re, Complex.ofReal_re, hsum_split] at hre
  linarith

/-- Counterexample to Section 6, Definition 6.1(i) (`\label{def:trunc}`, `paperR1.tex`,
lines 783–787; `arXiv:2607.07889v2`) at $(z, t, N) = (0, 1, 1)$: using $q^{n^2 + n}$ (with
$q = e^{-t/2}$) instead of $q_1^{n^2 + n}$ (with $q_1 = e^{-2\pi^2/t}$) in the numerator of $S_2$
disagrees with `truncatedTheta4Sum2`. -/
theorem erratum_trunc_S2_counterexample :
    let q : ℂ := Complex.exp (-(1 / 2 : ℂ) * 1)
    let q1 : ℂ := Complex.exp (-(2 * Real.pi ^ 2 / 1))
    truncatedTheta4Sum2 0 1 1 ≠
      ∑ n ∈ Finset.Icc (-1 : ℤ) 1,
        Complex.exp (2 * Real.pi * I * (n : ℂ) * 0 / 1) *
          (q ^ ((n : ℂ) ^ 2 + (n : ℂ)) / (1 + q1 ^ (2 * (n : ℂ)))) := by
  intro q q1
  unfold truncatedTheta4Sum2
  simp only [Complex.ofReal_one, div_one, mul_zero, Complex.exp_zero, one_mul]
  have hIcc : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
  change ∑ n ∈ Finset.Icc (-1 : ℤ) 1,
      Complex.exp (-(2 * Real.pi ^ 2) * ((n : ℂ) ^ 2 + (n : ℂ))) /
        (1 + Complex.exp (-(2 * Real.pi ^ 2) * (2 * (n : ℂ)))) ≠
    ∑ n ∈ Finset.Icc (-1 : ℤ) 1,
      q ^ ((n : ℂ) ^ 2 + (n : ℂ)) / (1 + q1 ^ (2 * (n : ℂ)))
  rw [hIcc]
  have hq_real : q = ((Real.exp (-1 / 2) : ℝ) : ℂ) := by
    dsimp only [q]; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have hq1_real : q1 = ((Real.exp (-2 * Real.pi ^ 2) : ℝ) : ℂ) := by
    dsimp only [q1]; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have hsum_lhs :
      ∑ n ∈ ({-1, 0, 1} : Finset ℤ),
        Complex.exp (-(2 * Real.pi ^ 2) * ((n : ℂ) ^ 2 + (n : ℂ))) /
          (1 + Complex.exp (-(2 * Real.pi ^ 2) * (2 * (n : ℂ)))) =
      ((1 / (1 + Real.exp (4 * Real.pi ^ 2)) + 1 / 2 +
        Real.exp (-4 * Real.pi ^ 2) / (1 + Real.exp (-4 * Real.pi ^ 2)) : ℝ) : ℂ) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    push_cast
    have hm1_num : Complex.exp (-(2 * (Real.pi : ℂ) ^ 2) * ((-1 : ℂ) ^ 2 + (-1 : ℂ))) = 1 := by
      have : -(2 * (Real.pi : ℂ) ^ 2) * ((-1 : ℂ) ^ 2 + (-1 : ℂ)) = 0 := by ring
      rw [this, Complex.exp_zero]
    have h0_num : Complex.exp (-(2 * (Real.pi : ℂ) ^ 2) * ((0 : ℂ) ^ 2 + 0)) = 1 := by
      have : -(2 * (Real.pi : ℂ) ^ 2) * ((0 : ℂ) ^ 2 + 0) = 0 := by ring
      rw [this, Complex.exp_zero]
    have h0_den : Complex.exp (-(2 * (Real.pi : ℂ) ^ 2) * (2 * (0 : ℂ))) = 1 := by
      have : -(2 * (Real.pi : ℂ) ^ 2) * (2 * (0 : ℂ)) = 0 := by ring
      rw [this, Complex.exp_zero]
    have hm1_den : Complex.exp (-(2 * (Real.pi : ℂ) ^ 2) * (2 * (-1 : ℂ))) =
        ((Real.exp (4 * Real.pi ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have h1_num : Complex.exp (-(2 * (Real.pi : ℂ) ^ 2) * ((1 : ℂ) ^ 2 + 1)) =
        ((Real.exp (-4 * Real.pi ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have h1_den : Complex.exp (-(2 * (Real.pi : ℂ) ^ 2) * (2 * (1 : ℂ))) =
        ((Real.exp (-4 * Real.pi ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hm1_num, h0_num, h0_den, hm1_den, h1_num, h1_den]
    push_cast; norm_num; ring
  have hsum_rhs :
      ∑ n ∈ ({-1, 0, 1} : Finset ℤ),
        q ^ ((n : ℂ) ^ 2 + (n : ℂ)) / (1 + q1 ^ (2 * (n : ℂ))) =
      ((1 / (1 + Real.exp (4 * Real.pi ^ 2)) + 1 / 2 +
        Real.exp (-1) / (1 + Real.exp (-4 * Real.pi ^ 2)) : ℝ) : ℂ) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hq_real, hq1_real]
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, neg_sq, one_pow]
    have hm1_num : ((Real.exp (-1 / 2) : ℝ) : ℂ) ^ ((1 : ℂ) + (-1 : ℂ)) = 1 := by
      have : (1 : ℂ) + (-1 : ℂ) = 0 := by ring
      rw [this, Complex.cpow_zero]
    have h0_num : ((Real.exp (-1 / 2) : ℝ) : ℂ) ^ ((0 : ℂ) ^ 2 + 0) = 1 := by
      have : (0 : ℂ) ^ 2 + 0 = 0 := by ring
      rw [this, Complex.cpow_zero]
    have h0_den : ((Real.exp (-2 * Real.pi ^ 2) : ℝ) : ℂ) ^ (2 * (0 : ℂ)) = 1 := by
      have : 2 * (0 : ℂ) = 0 := by ring
      rw [this, Complex.cpow_zero]
    have hm1_den : ((Real.exp (-2 * Real.pi ^ 2) : ℝ) : ℂ) ^ (2 * (-1 : ℂ)) =
        ((Real.exp (4 * Real.pi ^ 2) : ℝ) : ℂ) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
        ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, Complex.ofReal_exp]
      congr 1; push_cast; ring
    have h1_num : ((Real.exp (-1 / 2) : ℝ) : ℂ) ^ ((1 : ℂ) + 1) =
        ((Real.exp (-1) : ℝ) : ℂ) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
        ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, Complex.ofReal_exp]
      congr 1; push_cast; ring
    have h1_den : ((Real.exp (-2 * Real.pi ^ 2) : ℝ) : ℂ) ^ (2 * (1 : ℂ)) =
        ((Real.exp (-4 * Real.pi ^ 2) : ℝ) : ℂ) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
        ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, Complex.ofReal_exp]
      congr 1; push_cast; ring
    rw [hm1_num, h0_num, h0_den, hm1_den, h1_num, h1_den]
    push_cast; norm_num; ring
  rw [hsum_lhs, hsum_rhs]
  intro heq
  have hre := congrArg Complex.re heq
  simp only [Complex.ofReal_re] at hre
  have hlt_exp : Real.exp (-4 * Real.pi ^ 2) < Real.exp (-1) := by
    apply Real.exp_lt_exp.mpr
    nlinarith [Real.pi_gt_three]
  have hlt : Real.exp (-4 * Real.pi ^ 2) / (1 + Real.exp (-4 * Real.pi ^ 2)) <
      Real.exp (-1) / (1 + Real.exp (-4 * Real.pi ^ 2)) :=
    div_lt_div_of_pos_right hlt_exp (by positivity)
  linarith

/-- Counterexample to Section 3, Eq. (13) (`\label{A1mod}`, `paperR1.tex`, lines 356–360;
`arXiv:2607.07889v2`) at $(u, v, \tau) = (\frac{1}{2}, \frac{1}{2}, i)$: the printed right-hand
side carries $-\frac{i}{2}\vartheta_1(v\pi; \tau) h(u - v; \tau)$, whereas the true modular
identity carries $+\frac{i}{2}\vartheta_1(v\pi; \tau) h(u - v; \tau)$ (see
`appellLerch_mordell_identity`). -/
theorem erratum_A1mod_counterexample :
    let u : ℂ := 1 / 2
    let v : ℂ := 1 / 2
    let τ : ℂ := I
    appellLerchA1 u v τ -
      (1 / τ) * Complex.exp (Real.pi * I / τ * (u ^ 2 - 2 * u * v)) *
        appellLerchA1 (u / τ) (v / τ) (-1 / τ) ≠
      -(I / 2) * jacobiTheta1 (v * Real.pi) τ *
        ModularForm.mordellIntegral (u - v) ⟨τ, by simp [τ]⟩ := by
  intro u v τ
  have hτ : 0 < τ.im := by simp [τ]
  have hu : ∀ k : ℤ, Complex.exp (2 * Real.pi * I * ((k : ℂ) * τ + u)) ≠ 1 := by
    intro k hk
    have hsplit : 2 * Real.pi * I * ((k : ℂ) * τ + u) =
        ((-2 * Real.pi * (k : ℝ) : ℝ) : ℂ) + Real.pi * I := by
      dsimp only [τ, u]; push_cast; ring_nf; simp [Complex.I_sq]; ring
    rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I] at hk
    have hre := congrArg Complex.re hk
    rw [mul_neg_one, Complex.neg_re, Complex.exp_ofReal_re, Complex.one_re] at hre
    linarith [Real.exp_pos (-2 * Real.pi * (k : ℝ))]
  rw [appellLerch_mordell_identity hτ hu]
  intro heq
  have hmul0 :
      jacobiTheta1 (v * Real.pi) τ * ModularForm.mordellIntegral (u - v) ⟨τ, hτ⟩ = 0 := by
    set P := jacobiTheta1 (v * Real.pi) τ * ModularForm.mordellIntegral (u - v) ⟨τ, hτ⟩
    have h1 : (I / 2) * P = -((I / 2) * P) := by
      calc (I / 2) * P
          = (I / 2) * jacobiTheta1 (v * Real.pi) τ *
              ModularForm.mordellIntegral (u - v) ⟨τ, hτ⟩ := (mul_assoc _ _ _).symm
        _ = -(I / 2) * jacobiTheta1 (v * Real.pi) τ *
              ModularForm.mordellIntegral (u - v) ⟨τ, hτ⟩ := heq
        _ = -((I / 2) * P) := by dsimp only [P]; rw [neg_mul, neg_mul, mul_assoc]
    have hI : I * P = 0 := by
      calc I * P = (I / 2 + I / 2) * P := by congr 1; ring
        _ = (I / 2) * P + (I / 2) * P := add_mul _ _ _
        _ = 0 := add_eq_zero_iff_eq_neg.mpr h1
    exact (mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ht : 0 < 2 * Real.pi := by positivity
  have hτ_eq : I * ((2 * Real.pi : ℝ) : ℂ) / (2 * Real.pi) = I := by
    push_cast; field_simp [hpi0]
  rcases mul_eq_zero.mp hmul0 with hth | hm
  · have hth2 : jacobiTheta1 (v * Real.pi) τ = jacobiTheta2 (I * (0 : ℝ) / 2) τ := by
      dsimp only [v, τ]
      rw [show (1 / 2 : ℂ) * Real.pi = 0 + Real.pi / 2 by ring, jacobiTheta1_add_pi_div_two]
      simp
    have hne := jacobiTheta2_imag_half_ne_zero ht 0
    rw [hτ_eq] at hne
    exact hne (hth2.symm.trans hth)
  · have hm_eq :
        ModularForm.mordellIntegral (u - v) ⟨τ, hτ⟩ =
          (coshGaussianIntegralReal 0 (2 * Real.pi) : ℂ) := by
      have hgm := coshGaussianIntegral_eq_mordellIntegral_imag_half ht 0
      have hval :
          ModularForm.mordellIntegral (u - v) ⟨τ, hτ⟩ = coshGaussianIntegral 0 (2 * Real.pi) := by
        rw [hgm]
        congr 1
        · dsimp only [u, v]; ring
        · exact UpperHalfPlane.ext hτ_eq.symm
      rw [hval, ← Complex.ofReal_zero, coshGaussianIntegral_ofReal 0 ht]
    rw [hm_eq, Complex.ofReal_eq_zero] at hm
    exact (coshGaussianIntegralReal_pos 0 ht).ne' hm

private lemma one_le_cosh_real (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]

/-- Counterexample to Section 6 (`\label{Trapez}`, `paperR1.tex`, lines 849–856;
`arXiv:2607.07889v2`) at $(z, t, h, N_q) = (0, 2, 1/10, 100)$: the printed denominator
$\cosh(h k z / 2)$ degenerates to $\cosh 0 = 1$ at $z = 0$ (instead of $\cosh(h k / 2)$), causing
the approximation error to exceed $10^{-42}$. -/
theorem erratum_Trapez_denom_counterexample :
    let t : ℝ := 2
    let h : ℝ := 1 / 10
    let Nq : ℕ := 100
    let approxPrinted : ℝ :=
      ∑ k ∈ Finset.Icc (-(Nq : ℤ)) (Nq : ℤ),
        h * (Real.sqrt (2 * Real.pi * t))⁻¹ *
          Real.exp (-(1 / (2 * t)) * (0 - h * (k : ℝ)) ^ 2) *
          (Real.cosh (h * (k : ℝ) * 0 / 2))⁻¹
    ¬ (|coshGaussianIntegralReal 0 t - approxPrinted| ≤ (10 : ℝ) ^ (-42 : ℤ)) := by
  intro t h Nq approxPrinted
  let S : Finset ℤ := Finset.Icc (-(Nq : ℤ)) (Nq : ℤ)
  let rep := coshGaussianIntegralRealTrapezoidal 0 t h Nq
  let inf := coshGaussianIntegralRealTrapezoidalInf 0 t h
  have hprinted_sub_rep : (1 / 1000 : ℝ) < approxPrinted - rep := by
    have hdiff_sum : approxPrinted - rep =
        ∑ k ∈ S, (h * (Real.sqrt (2 * Real.pi * t))⁻¹ *
          Real.exp (-(1 / (2 * t)) * (0 - h * (k : ℝ)) ^ 2) *
          (Real.cosh (h * (k : ℝ) * 0 / 2))⁻¹ -
          coshGaussianIntegralRealTrapezoidalTerm 0 t h k) := by
      dsimp only [approxPrinted, rep, coshGaussianIntegralRealTrapezoidal, S]
      rw [← Finset.sum_sub_distrib]
    have hterm_nonneg : ∀ k ∈ S, 0 ≤ h * (Real.sqrt (2 * Real.pi * t))⁻¹ *
        Real.exp (-(1 / (2 * t)) * (0 - h * (k : ℝ)) ^ 2) *
        (Real.cosh (h * (k : ℝ) * 0 / 2))⁻¹ -
        coshGaussianIntegralRealTrapezoidalTerm 0 t h k := by
      intro k _
      unfold coshGaussianIntegralRealTrapezoidalTerm
      have hpref : 0 ≤ h * (Real.sqrt (2 * Real.pi * t))⁻¹ *
          Real.exp (-(1 / (2 * t)) * (0 - h * (k : ℝ)) ^ 2) := by
        dsimp only [h, t]; positivity
      have h0 : (Real.cosh (h * (k : ℝ) * 0 / 2))⁻¹ = 1 := by simp
      have h1 : (Real.cosh (h * (k : ℝ) / 2))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_cosh_real _)
      rw [h0, mul_one]
      nlinarith
    have h10_mem : (10 : ℤ) ∈ S := by
      dsimp only [S, Nq]; rw [Finset.mem_Icc]; omega
    have hsingle := Finset.single_le_sum hterm_nonneg h10_mem
    have h10_lb : (1 / 1000 : ℝ) < h * (Real.sqrt (2 * Real.pi * t))⁻¹ *
        Real.exp (-(1 / (2 * t)) * (0 - h * ((10 : ℤ) : ℝ)) ^ 2) *
        (Real.cosh (h * ((10 : ℤ) : ℝ) * 0 / 2))⁻¹ -
        coshGaussianIntegralRealTrapezoidalTerm 0 t h 10 := by
      unfold coshGaussianIntegralRealTrapezoidalTerm
      have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * t) := by dsimp only [t]; positivity
      have hsqrt_lt : Real.sqrt (2 * Real.pi * t) < 4 := by
        have hlt : 2 * Real.pi * t < 4 ^ 2 := by dsimp only [t]; nlinarith [Real.pi_lt_four]
        calc Real.sqrt (2 * Real.pi * t) < Real.sqrt (4 ^ 2) :=
              Real.sqrt_lt_sqrt (by dsimp only [t]; positivity) hlt
          _ = 4 := Real.sqrt_sq (by norm_num)
      have hsqrt_inv : (1 / 4 : ℝ) < (Real.sqrt (2 * Real.pi * t))⁻¹ := by
        rw [inv_eq_one_div, lt_div_iff₀ hsqrt_pos]; linarith
      have hexp_ge : (3 / 4 : ℝ) ≤ Real.exp (-(1 / (2 * t)) * (0 - h * ((10 : ℤ) : ℝ)) ^ 2) := by
        have harg : -(1 / (2 * t)) * (0 - h * ((10 : ℤ) : ℝ)) ^ 2 = -(1 / 4 : ℝ) := by
          dsimp only [t, h]; norm_num
        rw [harg]; linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
      have hcosh_ge : (17 / 16 : ℝ) ≤ Real.cosh (h * ((10 : ℤ) : ℝ) / 2) := by
        have harg : h * ((10 : ℤ) : ℝ) / 2 = (1 / 2 : ℝ) := by dsimp only [h]; norm_num
        rw [harg, Real.cosh_eq]
        have h1 : (13 / 8 : ℝ) ≤ Real.exp (1 / 2) := by
          have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 3
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs
          linarith
        have h2 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        linarith
      have hcosh_inv : (Real.cosh (h * ((10 : ℤ) : ℝ) / 2))⁻¹ ≤ 16 / 17 := by
        rw [inv_eq_one_div, div_le_iff₀ (Real.cosh_pos _)]; linarith
      have h0 : (Real.cosh (h * ((10 : ℤ) : ℝ) * 0 / 2))⁻¹ = 1 := by simp
      rw [h0, mul_one]
      have hfac_eq :
          h * (Real.sqrt (2 * Real.pi * t))⁻¹ *
              Real.exp (-(1 / (2 * t)) * (0 - h * ((10 : ℤ) : ℝ)) ^ 2) -
            h * (Real.sqrt (2 * Real.pi * t))⁻¹ *
              Real.exp (-(1 / (2 * t)) * (0 - h * ((10 : ℤ) : ℝ)) ^ 2) *
              (Real.cosh (h * ((10 : ℤ) : ℝ) / 2))⁻¹ =
          h * ((Real.sqrt (2 * Real.pi * t))⁻¹ *
            Real.exp (-(1 / (2 * t)) * (0 - h * ((10 : ℤ) : ℝ)) ^ 2) *
            (1 - (Real.cosh (h * ((10 : ℤ) : ℝ) / 2))⁻¹)) := by ring
      rw [hfac_eq]
      have h1 : (1 / 17 : ℝ) ≤ 1 - (Real.cosh (h * ((10 : ℤ) : ℝ) / 2))⁻¹ := by linarith
      have hprod : (1 / 4 : ℝ) * (3 / 4) * (1 / 17) <
          (Real.sqrt (2 * Real.pi * t))⁻¹ *
            Real.exp (-(1 / (2 * t)) * (0 - h * ((10 : ℤ) : ℝ)) ^ 2) *
            (1 - (Real.cosh (h * ((10 : ℤ) : ℝ) / 2))⁻¹) := by
        calc (1 / 4 : ℝ) * (3 / 4) * (1 / 17)
            < (Real.sqrt (2 * Real.pi * t))⁻¹ * (3 / 4) * (1 / 17) := by nlinarith
          _ ≤ (Real.sqrt (2 * Real.pi * t))⁻¹ *
                Real.exp (-(1 / (2 * t)) * (0 - h * ((10 : ℤ) : ℝ)) ^ 2) * (1 / 17) := by
              have hsp : 0 < (Real.sqrt (2 * Real.pi * t))⁻¹ := by dsimp only [t]; positivity
              nlinarith
          _ ≤ _ := by
              have hsp : 0 < (Real.sqrt (2 * Real.pi * t))⁻¹ *
                  Real.exp (-(1 / (2 * t)) * (0 - h * ((10 : ℤ) : ℝ)) ^ 2) := by
                dsimp only [t]; positivity
              nlinarith
      dsimp only [h] at hprod ⊢
      linarith
    linarith [hdiff_sum]
  have htail_le : inf - rep ≤ (10 : ℝ) ^ (-6 : ℤ) := by
    rw [show inf - rep =
        ∑' k : {k : ℤ // (Nq : ℤ) < |k|}, coshGaussianIntegralRealTrapezoidalTerm 0 t h k.1 from
      coshGaussianIntegralReal_trapezoidalInf_sub_trapezoidal 0 t h Nq]
    let f : {k : ℤ // (Nq : ℤ) < |k|} → ℝ :=
      fun k ↦ coshGaussianIntegralRealTrapezoidalTerm 0 t h k.1
    have hf_summ : Summable f :=
      (summable_coshGaussianIntegralRealTrapezoidalTerm 0 t h).subtype _
    let e : ℕ ⊕ ℕ ≃ {k : ℤ // (Nq : ℤ) < |k|} :=
      { toFun := Sum.elim
          (fun m : ℕ ↦ ⟨(m : ℤ) + 101, by dsimp only [Nq]; rw [abs_of_nonneg] <;> omega⟩)
          (fun m : ℕ ↦ ⟨-((m : ℤ) + 101), by dsimp only [Nq]; rw [abs_of_nonpos] <;> omega⟩)
        invFun := fun k ↦
          if (0 : ℤ) ≤ k.1 then Sum.inl (k.1 - 101).toNat else Sum.inr (-k.1 - 101).toNat
        left_inv := by
          rintro (m | m) <;> dsimp only [Sum.elim]
          · simp only [show (0 : ℤ) ≤ (m : ℤ) + 101 by omega, ↓reduceIte]
            congr 1; omega
          · simp only [show ¬ ((0 : ℤ) ≤ -((m : ℤ) + 101)) by omega, ↓reduceIte]
            congr 1; omega
        right_inv := by
          rintro ⟨k, hk⟩; dsimp only [Nq] at hk
          by_cases h0 : (0 : ℤ) ≤ k
          · simp only [h0, ↓reduceIte, Sum.elim]
            ext; dsimp only; rcases lt_abs.mp hk with h1 | h2 <;> omega
          · simp only [h0, ↓reduceIte, Sum.elim]
            ext; dsimp only; rcases lt_abs.mp hk with h1 | h2 <;> omega }
    have hcomp_summ : Summable (f ∘ e) := hf_summ.comp_injective e.injective
    have hs1 : Summable (fun m : ℕ ↦ f (e (Sum.inl m))) :=
      hcomp_summ.comp_injective Sum.inl_injective
    have hs2 : Summable (fun m : ℕ ↦ f (e (Sum.inr m))) :=
      hcomp_summ.comp_injective Sum.inr_injective
    have hsplit : (∑' k : {k : ℤ // (Nq : ℤ) < |k|}, f k) =
        (∑' m : ℕ, f (e (Sum.inl m))) + ∑' m : ℕ, f (e (Sum.inr m)) := by
      rw [← e.tsum_eq]
      exact hs1.tsum_sum hs2
    let r : ℝ := Real.exp (-(1 / 2 : ℝ))
    have hr0 : 0 < r := Real.exp_pos _
    have hr_le : r ≤ 2 / 3 := by
      have hexp : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
        linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
      dsimp only [r]
      rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
      linarith
    have hgeom : Summable (fun m : ℕ ↦ (1 / 10 : ℝ) * Real.exp (-25) * r ^ m) :=
      (summable_geometric_of_lt_one hr0.le (by linarith)).mul_left _
    have hterm_bd : ∀ k : ℤ, (100 : ℤ) < |k| →
        coshGaussianIntegralRealTrapezoidalTerm 0 t h k ≤
          (1 / 10 : ℝ) * Real.exp (-25) * r ^ (k.natAbs - 101) := by
      intro k hk
      have hk_ge : (101 : ℕ) ≤ k.natAbs := by rcases lt_abs.mp hk with h1 | h2 <;> omega
      have hsqrt_ge : 1 ≤ Real.sqrt (2 * Real.pi * t) := by
        rw [Real.one_le_sqrt]; dsimp only [t]; linarith [Real.pi_gt_three]
      have hsqrt_inv : (Real.sqrt (2 * Real.pi * t))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt_ge
      have hcosh_inv : (Real.cosh (h * (k : ℝ) / 2))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_cosh_real _)
      have hnat_eq : ((k.natAbs : ℝ)) ^ 2 = (k : ℝ) ^ 2 := by
        rcases k with n | n <;> simp; ring
      have hm_eq : (k.natAbs : ℝ) = ((k.natAbs - 101 : ℕ) : ℝ) + 101 := by
        norm_cast; omega
      have hexp_arg : -(1 / (2 * t)) * (0 - h * (k : ℝ)) ^ 2 ≤
          -25 + -(1 / 2 : ℝ) * ((k.natAbs - 101 : ℕ) : ℝ) := by
        have hid : -(1 / (2 * t)) * (0 - h * (k : ℝ)) ^ 2 = -(k : ℝ) ^ 2 / 400 := by
          dsimp only [t, h]; ring
        rw [hid, ← hnat_eq, hm_eq]
        have hm0 : (0 : ℝ) ≤ ((k.natAbs - 101 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hexp_bd : Real.exp (-(1 / (2 * t)) * (0 - h * (k : ℝ)) ^ 2) ≤
          Real.exp (-25) * r ^ (k.natAbs - 101) := by
        calc Real.exp (-(1 / (2 * t)) * (0 - h * (k : ℝ)) ^ 2)
            ≤ Real.exp (-25 + -(1 / 2 : ℝ) * ((k.natAbs - 101 : ℕ) : ℝ)) :=
              Real.exp_le_exp.mpr hexp_arg
          _ = Real.exp (-25) * r ^ (k.natAbs - 101) := by
              rw [Real.exp_add]; dsimp only [r]; rw [← Real.exp_nat_mul]; congr 2; ring
      unfold coshGaussianIntegralRealTrapezoidalTerm
      have h1 : h * (Real.sqrt (2 * Real.pi * t))⁻¹ *
          Real.exp (-(1 / (2 * t)) * (0 - h * (k : ℝ)) ^ 2) *
          (Real.cosh (h * (k : ℝ) / 2))⁻¹ ≤
          h * 1 * (Real.exp (-25) * r ^ (k.natAbs - 101)) * 1 := by
        have hh0 : 0 ≤ h := by dsimp only [h]; norm_num
        have hsr0 : 0 ≤ (Real.sqrt (2 * Real.pi * t))⁻¹ := by dsimp only [t]; positivity
        have hex0 : 0 ≤ Real.exp (-(1 / (2 * t)) * (0 - h * (k : ℝ)) ^ 2) := (Real.exp_pos _).le
        have hco0 : 0 ≤ (Real.cosh (h * (k : ℝ) / 2))⁻¹ := inv_nonneg.mpr (Real.cosh_pos _).le
        calc h * (Real.sqrt (2 * Real.pi * t))⁻¹ *
                Real.exp (-(1 / (2 * t)) * (0 - h * (k : ℝ)) ^ 2) *
                (Real.cosh (h * (k : ℝ) / 2))⁻¹
            ≤ h * (Real.sqrt (2 * Real.pi * t))⁻¹ *
                Real.exp (-(1 / (2 * t)) * (0 - h * (k : ℝ)) ^ 2) * 1 :=
              mul_le_mul_of_nonneg_left hcosh_inv (by positivity)
          _ ≤ h * 1 * (Real.exp (-25) * r ^ (k.natAbs - 101)) * 1 := by
              gcongr
      calc coshGaussianIntegralRealTrapezoidalTerm 0 t h k
          ≤ h * 1 * (Real.exp (-25) * r ^ (k.natAbs - 101)) * 1 := h1
        _ = (1 / 10 : ℝ) * Real.exp (-25) * r ^ (k.natAbs - 101) := by dsimp only [h]; ring
    have hbranch1 : (∑' m : ℕ, f (e (Sum.inl m))) ≤
        (1 / 10 : ℝ) * Real.exp (-25) * (1 - r)⁻¹ := by
      have hle : (∑' m : ℕ, f (e (Sum.inl m))) ≤
          ∑' m : ℕ, (1 / 10 : ℝ) * Real.exp (-25) * r ^ m := by
        refine Summable.tsum_le_tsum (fun m ↦ ?_) hs1 hgeom
        dsimp only [f, e, Sum.elim]
        have hna : ((m : ℤ) + 101).natAbs - 101 = m := by omega
        rw [← hna]
        exact hterm_bd ((m : ℤ) + 101) (by rw [abs_of_nonneg] <;> omega)
      refine hle.trans_eq ?_
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr0.le (by linarith)]
    have hbranch2 : (∑' m : ℕ, f (e (Sum.inr m))) ≤
        (1 / 10 : ℝ) * Real.exp (-25) * (1 - r)⁻¹ := by
      have hle : (∑' m : ℕ, f (e (Sum.inr m))) ≤
          ∑' m : ℕ, (1 / 10 : ℝ) * Real.exp (-25) * r ^ m := by
        refine Summable.tsum_le_tsum (fun m ↦ ?_) hs2 hgeom
        dsimp only [f, e, Sum.elim]
        have hna : (-((m : ℤ) + 101)).natAbs - 101 = m := by omega
        rw [← hna]
        exact hterm_bd (-((m : ℤ) + 101)) (by rw [abs_of_nonpos] <;> omega)
      refine hle.trans_eq ?_
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr0.le (by linarith)]
    have hinv_r : (1 - r)⁻¹ ≤ 3 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
    have hexp25 : Real.exp (-25) ≤ (2 ^ 25 : ℝ)⁻¹ := by
      have h1 : (2 : ℝ) ^ 25 ≤ Real.exp 25 := by
        calc (2 : ℝ) ^ 25 ≤ (Real.exp 1) ^ 25 :=
              pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 25
          _ = Real.exp 25 := by rw [← Real.exp_nat_mul]; norm_num
      rw [Real.exp_neg]; exact inv_anti₀ (by positivity) h1
    have hinv_nonneg : 0 ≤ (1 - r)⁻¹ := inv_nonneg.mpr (by linarith)
    calc (∑' k : {k : ℤ // (Nq : ℤ) < |k|}, f k)
        = (∑' m : ℕ, f (e (Sum.inl m))) + ∑' m : ℕ, f (e (Sum.inr m)) := hsplit
      _ ≤ 2 * ((1 / 10 : ℝ) * Real.exp (-25) * (1 - r)⁻¹) := by linarith
      _ ≤ 2 * ((1 / 10 : ℝ) * (2 ^ 25 : ℝ)⁻¹ * 3) := by gcongr
      _ ≤ (10 : ℝ) ^ (-6 : ℤ) := by norm_num
  have hinf := coshGaussianIntegralReal_trapezoidalInf_error_bound_tenth_tight (t := t) 0
    (by dsimp only [t]; norm_num)
  have hinf_lb : coshGaussianIntegralReal 0 t - inf ≤ (10 : ℝ) ^ (-50 : ℤ) :=
    (le_abs_self _).trans hinf
  have hid : approxPrinted - coshGaussianIntegralReal 0 t =
      (approxPrinted - rep) + -(inf - rep) + -(coshGaussianIntegralReal 0 t - inf) := by ring
  have hgt : (10 : ℝ) ^ (-42 : ℤ) < approxPrinted - coshGaussianIntegralReal 0 t := by
    have h1 := add_lt_add_of_lt_of_le
      (add_lt_add_of_lt_of_le hprinted_sub_rep (neg_le_neg htail_le)) (neg_le_neg hinf_lb)
    have hnum : (10 : ℝ) ^ (-42 : ℤ) <
        (1 / 1000 : ℝ) + -(10 : ℝ) ^ (-6 : ℤ) + -(10 : ℝ) ^ (-50 : ℤ) := by norm_num
    exact hnum.trans (h1.trans_eq hid.symm)
  rw [abs_sub_comm]
  exact not_le.mpr (hgt.trans_le (le_abs_self _))

/-- Counterexample to the finite-truncation reading of Section 6 (`\label{Trapez}`,
`paperR1.tex`, lines 849–856; `arXiv:2607.07889v2`) at fixed $N_q = 100$, $h = 1/10$: even with
the repaired denominator $\cosh(h k / 2)$, the universal bound $|E(h)| \le 10^{-42}$ for all
$t > 1$ fails for finite $N_q = 100$ at $(z, t) = (0, 100)$, where the omitted $k = 101$ term
alone exceeds $10^{-8}$. -/
theorem erratum_Trapez_finite_counterexample :
    ¬ (|coshGaussianIntegralReal 0 100 -
        coshGaussianIntegralRealTrapezoidal 0 100 (1 / 10) 100| ≤ (10 : ℝ) ^ (-42 : ℤ)) := by
  let inf := coshGaussianIntegralRealTrapezoidalInf 0 100 (1 / 10)
  let fin := coshGaussianIntegralRealTrapezoidal 0 100 (1 / 10) 100
  have hinf_tight := coshGaussianIntegralReal_trapezoidalInf_error_bound_tenth_tight 0
    (by norm_num : (1 : ℝ) < 100)
  have hinf_bd : -(10 : ℝ) ^ (-50 : ℤ) ≤ coshGaussianIntegralReal 0 100 - inf :=
    (abs_le.mp hinf_tight).1
  have htail := coshGaussianIntegralReal_trapezoidalInf_sub_trapezoidal 0 100 (1 / 10) 100
  have htail_summ : Summable (fun k : {k : ℤ // (100 : ℤ) < |k|} ↦
      coshGaussianIntegralRealTrapezoidalTerm 0 100 (1 / 10) k.1) :=
    (summable_coshGaussianIntegralRealTrapezoidalTerm 0 100 (1 / 10)).subtype _
  have h101_le := htail_summ.le_tsum ⟨101, by norm_num⟩ fun k _ ↦
    coshGaussianIntegralRealTrapezoidalTerm_nonneg 0 100 (by norm_num) k.1
  have h101_lb : (10 : ℝ) ^ (-8 : ℤ) <
      coshGaussianIntegralRealTrapezoidalTerm 0 100 (1 / 10) 101 := by
    unfold coshGaussianIntegralRealTrapezoidalTerm
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * 100) := by positivity
    have hsqrt_lt : Real.sqrt (2 * Real.pi * 100) < 30 := by
      have hlt : 2 * Real.pi * 100 < 30 ^ 2 := by nlinarith [Real.pi_lt_four]
      calc Real.sqrt (2 * Real.pi * 100) < Real.sqrt (30 ^ 2) :=
            Real.sqrt_lt_sqrt (by positivity) hlt
        _ = 30 := Real.sqrt_sq (by norm_num)
    have hsqrt_inv : (1 / 30 : ℝ) < (Real.sqrt (2 * Real.pi * 100))⁻¹ := by
      rw [inv_eq_one_div, lt_div_iff₀ hsqrt_pos]; linarith
    have hexp_ge : (9799 / 20000 : ℝ) ≤
        Real.exp (-(1 / (2 * 100)) * (0 - (1 / 10) * ((101 : ℤ) : ℝ)) ^ 2) := by
      have harg : -(1 / (2 * (100 : ℝ))) * (0 - (1 / 10 : ℝ) * ((101 : ℤ) : ℝ)) ^ 2 =
          -(10201 / 20000 : ℝ) := by norm_num
      rw [harg]; linarith [Real.add_one_le_exp (-(10201 / 20000 : ℝ))]
    have hcosh_le : Real.cosh ((1 / 10 : ℝ) * ((101 : ℤ) : ℝ) / 2) ≤ 4096 := by
      have hc_le : Real.cosh ((1 / 10 : ℝ) * ((101 : ℤ) : ℝ) / 2) ≤
          Real.exp ((1 / 10 : ℝ) * ((101 : ℤ) : ℝ) / 2) := by
        rw [Real.cosh_eq]
        have hneg_le : Real.exp (-((1 / 10 : ℝ) * ((101 : ℤ) : ℝ) / 2)) ≤
            Real.exp ((1 / 10 : ℝ) * ((101 : ℤ) : ℝ) / 2) := Real.exp_le_exp.mpr (by norm_num)
        linarith
      have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)] at h1
        linarith
      calc Real.cosh ((1 / 10 : ℝ) * ((101 : ℤ) : ℝ) / 2)
          ≤ Real.exp ((1 / 10 : ℝ) * ((101 : ℤ) : ℝ) / 2) := hc_le
        _ ≤ Real.exp (6 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
        _ = (Real.exp (1 / 2 : ℝ)) ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 2 ^ 12 := pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 12
        _ = 4096 := by norm_num
    have hcosh_inv : (1 / 4096 : ℝ) ≤ (Real.cosh ((1 / 10 : ℝ) * ((101 : ℤ) : ℝ) / 2))⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ (Real.cosh_pos _)]; linarith
    have hprod : (1 / 10 : ℝ) * (1 / 30) * (9799 / 20000) * (1 / 4096) <
        (1 / 10 : ℝ) * (Real.sqrt (2 * Real.pi * 100))⁻¹ *
          Real.exp (-(1 / (2 * 100)) * (0 - (1 / 10) * ((101 : ℤ) : ℝ)) ^ 2) *
          (Real.cosh ((1 / 10 : ℝ) * ((101 : ℤ) : ℝ) / 2))⁻¹ := by
      have h1 : (1 / 30 : ℝ) * (9799 / 20000) * (1 / 4096) <
          (Real.sqrt (2 * Real.pi * 100))⁻¹ *
            Real.exp (-(1 / (2 * 100)) * (0 - (1 / 10) * ((101 : ℤ) : ℝ)) ^ 2) *
            (Real.cosh ((1 / 10 : ℝ) * ((101 : ℤ) : ℝ) / 2))⁻¹ := by
        have hsr0 : 0 < (Real.sqrt (2 * Real.pi * 100))⁻¹ := by positivity
        have hex0 : 0 < Real.exp (-(1 / (2 * 100)) * (0 - (1 / 10) * ((101 : ℤ) : ℝ)) ^ 2) :=
          Real.exp_pos _
        calc (1 / 30 : ℝ) * (9799 / 20000) * (1 / 4096)
            < (Real.sqrt (2 * Real.pi * 100))⁻¹ * (9799 / 20000) * (1 / 4096) := by nlinarith
          _ ≤ (Real.sqrt (2 * Real.pi * 100))⁻¹ *
                Real.exp (-(1 / (2 * 100)) * (0 - (1 / 10) * ((101 : ℤ) : ℝ)) ^ 2) *
                (1 / 4096) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp_ge hsr0.le) (by norm_num)
          _ ≤ _ :=
              mul_le_mul_of_nonneg_left hcosh_inv (mul_pos hsr0 hex0).le
      linarith
    have hnum : (10 : ℝ) ^ (-8 : ℤ) < (1 / 10 : ℝ) * (1 / 30) * (9799 / 20000) * (1 / 4096) := by
      norm_num
    exact hnum.trans hprod
  have hdiff_gt : (10 : ℝ) ^ (-42 : ℤ) < coshGaussianIntegralReal 0 100 - fin := by
    have htail_gt : (10 : ℝ) ^ (-8 : ℤ) < inf - fin := by
      rw [htail]; exact h101_lb.trans_le h101_le
    have hsum := add_lt_add_of_le_of_lt hinf_bd htail_gt
    have hid : coshGaussianIntegralReal 0 100 - fin =
        (coshGaussianIntegralReal 0 100 - inf) + (inf - fin) := by ring
    have hnum : (10 : ℝ) ^ (-42 : ℤ) < -(10 : ℝ) ^ (-50 : ℤ) + (10 : ℝ) ^ (-8 : ℤ) := by norm_num
    exact hnum.trans (hsum.trans_eq hid.symm)
  exact not_le.mpr (hdiff_gt.trans_le (le_abs_self _))

end Papers.arxiv_2607_07889
