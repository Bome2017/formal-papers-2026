module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Aamir Mahmood, "Average Finite-Blocklength
Packet Error Rate over Nakagami-$m$ Fading via a Logistic--Lerch Approximation", arXiv:2608.21564
(v1), https://arxiv.org/abs/2608.21564v1. Original paper copyright (c) 2026 Aamir Mahmood, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2608_21564/README.md. -/

public import Papers.arxiv_2608_21564.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Closed-Form Norming Constants and Logistic--Gumbel Regime Selection

This module formalizes the probit-sigmoid connection of Section II (`sec:model`) and Section IV
(`sec:constants`) of Aamir Mahmood, *"Average Finite-Blocklength Packet Error Rate over
Nakagami-$m$ Fading via a Logistic--Lerch Approximation"*, `arXiv:2608.21564v1`:

## Main declarations

* `Papers.arxiv_2608_21564.logisticLoc`, `Papers.arxiv_2608_21564.logisticScale`, and
  `Papers.arxiv_2608_21564.hasDerivAt_logisticScale`: closed-form location $a(R) = 2^R - 1$,
  scale
  $b(R, N) = \sqrt{\frac{\pi}{2}} \frac{1}{2 C'(\gamma^\star)} \sqrt{\frac{V(\gamma^\star)}{N}}
  = \sqrt{\frac{\pi (2^{2R} - 1)}{8 N}}$, $1/\sqrt{N}$ scaling law, and rate derivative.
* `Papers.arxiv_2608_21564.condPerLogistic_norming_at_threshold`,
  `Papers.arxiv_2608_21564.hasDerivAt_condPerNA_at_threshold`, and
  `Papers.arxiv_2608_21564.deriv_condPerLogistic_eq_deriv_condPerNA`: value and slope matching
  between the logistic surrogate and the normal-approximation FBL curve at
  $\gamma^\star = 2^R - 1$.
* `Papers.arxiv_2608_21564.logisticScale_probit_relation`,
  `Papers.arxiv_2608_21564.hasDerivAt_probit_logistic_zero`,
  `Papers.arxiv_2608_21564.two_mul_sqrt_two_div_pi_bounds`, and
  `Papers.arxiv_2608_21564.tendsto_condPerNA_rescaled_atTop`: probit-logistic scaling relation,
  slope matching to the standard normal density at zero, numerical bounds
  $1.59 < 2\sqrt{2/\pi} < 1.60$, and local asymptotic probit convergence of the rescaled FBL
  waterfall as $N \to \infty$.
* `Papers.arxiv_2608_21564.fblThresholdSlope`, `Papers.arxiv_2608_21564.gumbelLoc`, and
  `Papers.arxiv_2608_21564.gumbelScale`: analytical Gumbel norming constants
  $b_g = \ln 2 / (2 s_0)$ and $a_g = \gamma^\star + b_g \ln(\ln 2)$ matching value and slope at
  $\gamma^\star$, together with `Papers.arxiv_2608_21564.condPerLogistic_symm` vs
  `Papers.arxiv_2608_21564.one_lt_condPerGumbel_symm_sum` establishing logistic reflection
  symmetry vs Gumbel right-skewness at the waterfall shoulders.
* `Papers.arxiv_2608_21564.waterfallInterval` and `Papers.arxiv_2608_21564.waterfallRmsError`:
  waterfall interval $[\max(0, a - 6b), a + 6b]$ and root-mean-square fit error metric.

## Source correspondence

Formalizes the probit connection of Section II (`sec:model`) and Section IV (`sec:constants`,
Eq. (9)) of `arXiv:2608.21564v1`, proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology

namespace Papers.arxiv_2608_21564

/-! ### Logistic norming constants `(a(R), b(R, N))` -/

/-- Logistic waterfall center (location parameter) `a(R) = 2 ^ R - 1`, where `C(a(R)) = R`. -/
def logisticLoc (R : ℝ) : ℝ :=
  2 ^ R - 1

/-- Unfolding lemma for `logisticLoc`. -/
theorem logisticLoc_def (R : ℝ) : logisticLoc R = 2 ^ R - 1 := by
  rfl

/-- `logisticLoc R` is strictly positive whenever `0 < R`. -/
theorem logisticLoc_pos {R : ℝ} (hR : 0 < R) : 0 < logisticLoc R := by
  rw [logisticLoc_def]
  linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hR]

/-- `logisticLoc R` is nonnegative whenever `0 ≤ R`. -/
theorem logisticLoc_nonneg {R : ℝ} (hR : 0 ≤ R) : 0 ≤ logisticLoc R := by
  rw [logisticLoc_def]
  linarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hR]

/-- Derivative of `R ↦ logisticLoc R`: `a'(R) = ln 2 * 2 ^ R`. -/
theorem hasDerivAt_logisticLoc (R : ℝ) :
    HasDerivAt logisticLoc (Real.log 2 * 2 ^ R) R := by
  have h1 : (fun r : ℝ ↦ 2 ^ r - 1) = logisticLoc := funext fun r ↦ (logisticLoc_def r).symm
  rw [← h1]
  simpa [mul_comm] using ((hasDerivAt_id R).const_rpow (by norm_num : (0 : ℝ) < 2)).sub_const 1

/-- Closed-form logistic scale parameter:
`b(R, N) = √(π / 2) * (1 / (2 * (log₂(e) / (1 + γ^\star)))) * √(V(γ^\star) / N)`
where `γ^\star = 2 ^ R - 1`. -/
def logisticScale (R N : ℝ) : ℝ :=
  √(π / 2) * (1 / (2 * (Real.logb 2 (Real.exp 1) / (1 + logisticLoc R)))) *
    √(awgnDispersion (logisticLoc R) / N)

/-- Unfolding lemma for `logisticScale`. -/
theorem logisticScale_def (R N : ℝ) :
    logisticScale R N =
      √(π / 2) * (1 / (2 * (Real.logb 2 (Real.exp 1) / (1 + logisticLoc R)))) *
        √(awgnDispersion (logisticLoc R) / N) := by
  rfl

/-- Algebraic simplification of the logistic scale parameter for `0 ≤ R` and `0 < N`:
`b(R, N) = √(π * (2 ^ (2 * R) - 1) / (8 * N))`. -/
theorem logisticScale_eq_sqrt {R N : ℝ} (hR : 0 ≤ R) (hN : 0 < N) :
    logisticScale R N = √(π * (2 ^ (2 * R) - 1) / (8 * N)) := by
  rw [logisticScale_def, logisticLoc_def, awgnDispersion_def]
  have h1g : 1 + ((2 : ℝ) ^ R - 1) = 2 ^ R := by ring
  have h2R_pos : (0 : ℝ) < 2 ^ R := Real.rpow_pos_of_pos zero_lt_two R
  have h22R_ge : (1 : ℝ) ≤ 2 ^ (2 * R) := Real.one_le_rpow (by norm_num) (by linarith)
  have hlog_pos : 0 < Real.logb 2 (Real.exp 1) :=
    Real.logb_pos (by norm_num) (Real.one_lt_exp_iff.mpr zero_lt_one)
  have hpow : ((2 : ℝ) ^ R) ^ 2 = 2 ^ (2 * R) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ R) 2, ← Real.rpow_mul zero_le_two]
    ring_nf
  have h2R_ne : (2 : ℝ) ^ R ≠ 0 := h2R_pos.ne'
  have hdisp_eq : (1 - ((2 : ℝ) ^ R)⁻¹ ^ 2) * (Real.logb 2 (Real.exp 1)) ^ 2 =
      (2 ^ (2 * R) - 1) * (Real.logb 2 (Real.exp 1) / 2 ^ R) ^ 2 := by
    rw [← hpow]
    field_simp
  rw [h1g, hdisp_eq]
  have hfactor : (2 ^ (2 * R) - 1) * (Real.logb 2 (Real.exp 1) / 2 ^ R) ^ 2 / N =
      ((2 ^ (2 * R) - 1) / N) * (Real.logb 2 (Real.exp 1) / 2 ^ R) ^ 2 := by ring
  rw [hfactor, Real.sqrt_mul (div_nonneg (sub_nonneg.mpr h22R_ge) hN.le),
    Real.sqrt_sq (div_nonneg hlog_pos.le h2R_pos.le)]
  have hcancel : √(π / 2) * (1 / (2 * (Real.logb 2 (Real.exp 1) / 2 ^ R))) *
      (√((2 ^ (2 * R) - 1) / N) * (Real.logb 2 (Real.exp 1) / 2 ^ R)) =
      (√(π / 2) * √((2 ^ (2 * R) - 1) / N)) / 2 := by
    have hlog_ne : Real.logb 2 (Real.exp 1) ≠ 0 := hlog_pos.ne'
    field_simp
  have hdiv2 : √(π / 2) * √((2 ^ (2 * R) - 1) / N) / 2 =
      √(π * (2 ^ (2 * R) - 1) / (8 * N)) := by
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_div (sub_nonneg.mpr h22R_ge),
      Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_pos.le,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
    have h8 : √(8 : ℝ) = 2 * √2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq zero_le_two]
    rw [h8]
    have h2_ne : √2 ≠ 0 := Real.sqrt_pos.mpr zero_lt_two |>.ne'
    have hN_ne : √N ≠ 0 := Real.sqrt_pos.mpr hN |>.ne'
    field_simp
  rw [hcancel, hdiv2]

/-- `logisticScale R N` is strictly positive for all `0 < R` and `0 < N`. -/
theorem logisticScale_pos {R N : ℝ} (hR : 0 < R) (hN : 0 < N) :
    0 < logisticScale R N := by
  rw [logisticScale_eq_sqrt hR.le hN]
  have h1 : (1 : ℝ) < 2 ^ (2 * R) := Real.one_lt_rpow (by norm_num) (by linarith)
  exact Real.sqrt_pos.mpr (by positivity)

/-- Explicit `1 / √N` scaling of `logisticScale R N` in blocklength `N`:
`b(R, N) = √(π * (2 ^ (2 * R) - 1) / 8) * N ^ (-(1 / 2 : ℝ))`. -/
theorem logisticScale_eq_mul_rpow_neg_half {R N : ℝ} (hR : 0 ≤ R) (hN : 0 < N) :
    logisticScale R N =
      √(π * (2 ^ (2 * R) - 1) / 8) * N ^ (-(1 / 2 : ℝ)) := by
  have h22R_ge : (1 : ℝ) ≤ 2 ^ (2 * R) := Real.one_le_rpow (by norm_num) (by linarith)
  have hnonneg : 0 ≤ π * (2 ^ (2 * R) - 1) / 8 :=
    div_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr h22R_ge)) (by norm_num)
  rw [logisticScale_eq_sqrt hR hN, Real.rpow_neg hN.le, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_inv, ← Real.sqrt_mul hnonneg]
  congr 1
  ring

/-- Ratio `a(R) / b(R, N)` as a function of rate `R` and blocklength `N`:
`a(R) / b(R, N) = √(8 * N / π * ((2 ^ R - 1) / (2 ^ R + 1)))`. -/
theorem logisticLoc_div_logisticScale {R N : ℝ} (hR : 0 < R) (hN : 0 < N) :
    logisticLoc R / logisticScale R N =
      √(8 * N / π * ((2 ^ R - 1) / (2 ^ R + 1))) := by
  have h2R : (1 : ℝ) < 2 ^ R := Real.one_lt_rpow (by norm_num) hR
  have hsub_pos : 0 < (2 : ℝ) ^ R - 1 := sub_pos.mpr h2R
  rw [logisticScale_eq_sqrt hR.le hN, logisticLoc_def]
  conv_lhs =>
    arg 1
    rw [← Real.sqrt_sq hsub_pos.le]
  rw [← Real.sqrt_div (sq_nonneg _)]
  have hfac : (2 : ℝ) ^ (2 * R) - 1 = (2 ^ R - 1) * (2 ^ R + 1) := by
    have hsq : (2 : ℝ) ^ (2 * R) = (2 ^ R) ^ 2 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ R) 2, ← Real.rpow_mul zero_le_two]
      ring_nf
    rw [hsq]
    ring
  rw [hfac]
  congr 1
  have hsub_ne : (2 : ℝ) ^ R - 1 ≠ 0 := hsub_pos.ne'
  have hadd_ne : (2 : ℝ) ^ R + 1 ≠ 0 := by positivity
  have hpi_ne : π ≠ 0 := Real.pi_pos.ne'
  field_simp

/-- Rate derivative of `r ↦ logisticScale r N` for `0 < R` and `0 < N`:
`∂_R b(R, N) = (ln 2 * 2 ^ (2 * R) / (2 ^ (2 * R) - 1)) * b(R, N)`. -/
theorem hasDerivAt_logisticScale {R N : ℝ} (hR : 0 < R) (hN : 0 < N) :
    HasDerivAt (fun r : ℝ ↦ logisticScale r N)
      (Real.log 2 * 2 ^ (2 * R) / (2 ^ (2 * R) - 1) * logisticScale R N) R := by
  have h1 : (1 : ℝ) < 2 ^ (2 * R) := Real.one_lt_rpow (by norm_num) (by linarith)
  have hsub_pos : 0 < (2 : ℝ) ^ (2 * R) - 1 := sub_pos.mpr h1
  have hg_pos : 0 < π * (2 ^ (2 * R) - 1) / (8 * N) := by positivity
  have hpow_d : HasDerivAt (fun r : ℝ ↦ (2 : ℝ) ^ (2 * r))
      (2 * Real.log 2 * 2 ^ (2 * R)) R :=
    (((hasDerivAt_id R).const_mul (2 : ℝ)).const_rpow zero_lt_two).congr_deriv
      (by simp only [id_eq]; ring)
  have hg_d : HasDerivAt (fun r : ℝ ↦ π * (2 ^ (2 * r) - 1) / (8 * N))
      (π * (2 * Real.log 2 * 2 ^ (2 * R)) / (8 * N)) R :=
    ((hpow_d.sub_const 1).const_mul π).div_const (8 * N)
  have hsqrt_d : HasDerivAt (fun r : ℝ ↦ √(π * (2 ^ (2 * r) - 1) / (8 * N)))
      ((π * (2 * Real.log 2 * 2 ^ (2 * R)) / (8 * N)) /
        (2 * √(π * (2 ^ (2 * R) - 1) / (8 * N)))) R :=
    hg_d.sqrt hg_pos.ne'
  have hev : (fun r : ℝ ↦ logisticScale r N) =ᶠ[𝓝 R]
      fun r : ℝ ↦ √(π * (2 ^ (2 * r) - 1) / (8 * N)) := by
    filter_upwards [Ioi_mem_nhds hR] with r hr
    exact logisticScale_eq_sqrt hr.le hN
  refine (hsqrt_d.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [logisticScale_eq_sqrt hR.le hN]
  set s := √(π * (2 ^ (2 * R) - 1) / (8 * N))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hg_pos
  have hs_sq : s ^ 2 = π * (2 ^ (2 * R) - 1) / (8 * N) := Real.sq_sqrt hg_pos.le
  have hsub_ne : (2 : ℝ) ^ (2 * R) - 1 ≠ 0 := hsub_pos.ne'
  have hs_ne : s ≠ 0 := hs_pos.ne'
  calc
    (π * (2 * Real.log 2 * 2 ^ (2 * R)) / (8 * N)) / (2 * s)
      = Real.log 2 * 2 ^ (2 * R) / (2 ^ (2 * R) - 1) *
          ((π * (2 ^ (2 * R) - 1) / (8 * N)) / s) := by
        field_simp
    _ = Real.log 2 * 2 ^ (2 * R) / (2 ^ (2 * R) - 1) * (s ^ 2 / s) := by
        rw [hs_sq]
    _ = Real.log 2 * 2 ^ (2 * R) / (2 ^ (2 * R) - 1) * s := by
        rw [sq, mul_div_cancel_right₀ s hs_ne]

/-- As blocklength `N → ∞`, the logistic scale `b(R, N)` converges to `0`. -/
theorem tendsto_logisticScale_atTop {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun N : ℕ ↦ logisticScale R N) atTop (𝓝 0) := by
  have hcongr : (fun N : ℕ ↦ logisticScale R N) =ᶠ[atTop]
      fun N : ℕ ↦ √(π * (2 ^ (2 * R) - 1) / 8) * ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [logisticScale_eq_mul_rpow_neg_half hR hNpos, Real.rpow_neg hNpos.le]
  have hlim : Tendsto (fun N : ℕ ↦ √(π * (2 ^ (2 * R) - 1) / 8) * ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹)
      atTop (𝓝 (√(π * (2 ^ (2 * R) - 1) / 8) * 0)) :=
    tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop))
  rw [mul_zero] at hlim
  exact hlim.congr' hcongr.symm

/-! ### Value and slope matching, probit connection, and local waterfall limit -/

/-- Value matching at the Shannon rate threshold `γ^\star = 2 ^ R - 1`:
`condPerLogistic (logisticLoc R) (logisticScale R N) (2 ^ R - 1) = 1 / 2`. -/
theorem condPerLogistic_norming_at_threshold {R N : ℝ} (hR : 0 < R) (hN : 0 < N) :
    condPerLogistic (logisticLoc R) (logisticScale R N) (2 ^ R - 1) =
      condPerNA N R (2 ^ R - 1) := by
  rw [logisticLoc_def, condPerLogistic_self, condPerNA_at_threshold hN hR]

/-- Slope of the normal-approximation curve `γ ↦ condPerNA N R γ` at `γ^\star = 2 ^ R - 1`:
`-(C'(γ^\star) / √(2 * π)) * √(N / V(γ^\star))`. -/
theorem hasDerivAt_condPerNA_at_threshold {R N : ℝ} (hR : 0 < R) (hN : 0 < N) :
    HasDerivAt (condPerNA N R)
      (-(Real.logb 2 (Real.exp 1) / (1 + logisticLoc R) / √(2 * π) *
        √(N / awgnDispersion (logisticLoc R)))) (logisticLoc R) := by
  set γStar := logisticLoc R
  have hγ : 0 < γStar := logisticLoc_pos hR
  have hV : 0 < awgnDispersion γStar := awgnDispersion_pos hγ
  have hden : 0 < √(awgnDispersion γStar / N) := Real.sqrt_pos.mpr (div_pos hV hN)
  have hV_diff : DifferentiableAt ℝ awgnDispersion γStar :=
    (hasDerivAt_awgnDispersion (by linarith)).differentiableAt
  have hnum_d : HasDerivAt (fun γ : ℝ ↦ awgnCapacity γ - R)
      (Real.logb 2 (Real.exp 1) / (1 + γStar)) γStar :=
    (hasDerivAt_awgnCapacity (by linarith)).sub_const R
  have hden_d : HasDerivAt (fun γ : ℝ ↦ √(awgnDispersion γ / N))
      ((deriv awgnDispersion γStar / N) / (2 * √(awgnDispersion γStar / N))) γStar :=
    HasDerivAt.sqrt (hV_diff.hasDerivAt.div_const N) (div_pos hV hN).ne'
  have hquot_d : HasDerivAt (fun γ : ℝ ↦ (awgnCapacity γ - R) / √(awgnDispersion γ / N))
      ((Real.logb 2 (Real.exp 1) / (1 + γStar)) / √(awgnDispersion γStar / N)) γStar := by
    have hq := hnum_d.div hden_d hden.ne'
    have hzero : awgnCapacity γStar - R = 0 := by
      simp [γStar, logisticLoc_def]
    rw [hzero, zero_mul, sub_zero] at hq
    refine hq.congr_deriv ?_
    have hden_ne : √(awgnDispersion γStar / N) ≠ 0 := hden.ne'
    rw [sq]
    field_simp
  have hQ : HasDerivAt ProbabilityTheory.gaussianQ (-(√(2 * π))⁻¹) 0 := by
    simpa only [ProbabilityTheory.gaussianPDFReal_zero_one_zero] using
      ProbabilityTheory.hasDerivAt_gaussianQ 0
  have harg0 : (awgnCapacity γStar - R) / √(awgnDispersion γStar / N) = 0 := by
    simp [γStar, logisticLoc_def]
  rw [← harg0] at hQ
  have hcomp : HasDerivAt (condPerNA N R)
      (-(√(2 * π))⁻¹ *
        ((Real.logb 2 (Real.exp 1) / (1 + γStar)) / √(awgnDispersion γStar / N))) γStar :=
    (hQ.comp γStar hquot_d).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hγ) fun γ hγ0 ↦ condPerNA_of_pos hγ0 N R)
  refine hcomp.congr_deriv ?_
  rw [Real.sqrt_div hV.le, Real.sqrt_div hN.le, Real.sqrt_mul zero_le_two]
  have hpi_ne : √π ≠ 0 := Real.sqrt_pos.mpr Real.pi_pos |>.ne'
  have h2_ne : √2 ≠ 0 := Real.sqrt_pos.mpr zero_lt_two |>.ne'
  have hV_ne : √(awgnDispersion γStar) ≠ 0 := Real.sqrt_pos.mpr hV |>.ne'
  have hN_ne : √N ≠ 0 := Real.sqrt_pos.mpr hN |>.ne'
  field_simp

/-- **Slope Matching:**
At `γ^\star = 2 ^ R - 1`, the derivative of `condPerLogistic (logisticLoc R) (logisticScale R N)`
equals the derivative of the normal-approximation curve `condPerNA N R`. -/
theorem deriv_condPerLogistic_eq_deriv_condPerNA {R N : ℝ} (hR : 0 < R) (hN : 0 < N) :
    deriv (condPerLogistic (logisticLoc R) (logisticScale R N)) (2 ^ R - 1) =
      deriv (condPerNA N R) (2 ^ R - 1) := by
  have hb : 0 < logisticScale R N := logisticScale_pos hR hN
  have hV : 0 < awgnDispersion (logisticLoc R) := awgnDispersion_pos (logisticLoc_pos hR)
  have hlog : 0 < Real.logb 2 (Real.exp 1) :=
    Real.logb_pos (by norm_num) (Real.one_lt_exp_iff.mpr zero_lt_one)
  rw [← logisticLoc_def R, deriv_condPerLogistic_self hb (logisticLoc R),
    (hasDerivAt_condPerNA_at_threshold hR hN).deriv, logisticScale_def]
  rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_div hV.le, Real.sqrt_div hN.le,
    Real.sqrt_mul zero_le_two]
  have hpi_ne : √π ≠ 0 := Real.sqrt_pos.mpr Real.pi_pos |>.ne'
  have h2_ne : √2 ≠ 0 := Real.sqrt_pos.mpr zero_lt_two |>.ne'
  have hV_ne : √(awgnDispersion (logisticLoc R)) ≠ 0 := Real.sqrt_pos.mpr hV |>.ne'
  have hN_ne : √N ≠ 0 := Real.sqrt_pos.mpr hN |>.ne'
  have hC_ne : Real.logb 2 (Real.exp 1) / (1 + logisticLoc R) ≠ 0 :=
    div_ne_zero hlog.ne' (by linarith [logisticLoc_pos hR])
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  field_simp
  rw [hsq2]
  ring

/-- Probit-rescaling identity: the normalized logistic argument `(γ - a(R)) / b(R, N)` equals
`2 * √(2 / π)` times the linearized normal-approximation argument around `a(R)`. -/
theorem logisticScale_probit_relation {R N : ℝ} (hR : 0 < R) (hN : 0 < N) (γ : ℝ) :
    (γ - logisticLoc R) / logisticScale R N =
      2 * √(2 / π) *
        ((Real.logb 2 (Real.exp 1) / (1 + logisticLoc R)) /
          √(awgnDispersion (logisticLoc R) / N) * (γ - logisticLoc R)) := by
  have ha : 0 < logisticLoc R := logisticLoc_pos hR
  have hV : 0 < awgnDispersion (logisticLoc R) := awgnDispersion_pos ha
  have hlog : 0 < Real.logb 2 (Real.exp 1) :=
    Real.logb_pos (by norm_num) (Real.one_lt_exp_iff.mpr zero_lt_one)
  have hC_ne : Real.logb 2 (Real.exp 1) / (1 + logisticLoc R) ≠ 0 :=
    div_ne_zero hlog.ne' (by linarith)
  have hrad_ne : √(awgnDispersion (logisticLoc R) / N) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos hV hN)).ne'
  have hpi_ne : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2_ne : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [logisticScale_def, Real.sqrt_div Real.pi_pos.le, Real.sqrt_div zero_le_two]
  field_simp

/-- The slope-matched probit-logistic surrogate `x ↦ (1 + exp(-(2 * √(2 / π) * x)))⁻¹` has
derivative `gaussianPDFReal 0 1 0` at `x = 0`, matching the standard normal cumulative
distribution slope at the origin. -/
theorem hasDerivAt_probit_logistic_zero :
    HasDerivAt (fun x : ℝ ↦ (1 + Real.exp (-(2 * √(2 / π) * x)))⁻¹)
      (gaussianPDFReal 0 1 0) 0 := by
  set k : ℝ := 2 * √(2 / π)
  have h0 : HasDerivAt (fun x : ℝ ↦ k * x) (k * 1) 0 :=
    (hasDerivAt_id (0 : ℝ)).const_mul k
  have h1 : HasDerivAt (fun x : ℝ ↦ -(k * x)) (-(k * 1)) 0 :=
    h0.neg
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-(k * x)))
      (Real.exp (-(k * 0)) * (-(k * 1))) 0 :=
    h1.exp.const_add 1
  have hpos : 1 + Real.exp (-(k * (0 : ℝ))) ≠ 0 := by positivity
  refine (h2.inv hpos).congr_deriv ?_
  simp only [mul_one, mul_zero, neg_zero, Real.exp_zero,
    ProbabilityTheory.gaussianPDFReal_zero_one_zero, k]
  rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
  have hpi_ne : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2_ne : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  field_simp
  rw [hsq2]
  ring

/-- Numerical enclosure `1.59 < 2 * √(2 / π) < 1.60` for the slope-matched probit-logistic scaling
constant `2 * √(2 / π) ≈ 1.596`. -/
theorem two_mul_sqrt_two_div_pi_bounds :
    (1.59 : ℝ) < 2 * √(2 / π) ∧ 2 * √(2 / π) < 1.60 := by
  set s : ℝ := √(2 / π)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 2 / π := Real.sq_sqrt (div_nonneg zero_le_two Real.pi_pos.le)
  have hpi_pos : 0 < π := Real.pi_pos
  have hpi_gt : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi_lt : π < 3.1416 := Real.pi_lt_d4
  have hlow_sq : (1.59 : ℝ) ^ 2 < (2 * s) ^ 2 := by
    have h4 : (2 * s) ^ 2 = 8 / π := by linear_combination 4 * hs_sq
    rw [h4, lt_div_iff₀ hpi_pos]
    nlinarith
  have hhigh_sq : (2 * s) ^ 2 < (1.60 : ℝ) ^ 2 := by
    have h4 : (2 * s) ^ 2 = 8 / π := by linear_combination 4 * hs_sq
    rw [h4, div_lt_iff₀ hpi_pos]
    nlinarith
  constructor <;> nlinarith

/-- Local asymptotic probit limit of the normal-approximation FBL waterfall: under the local
rescaling `γ = a(R) + b(R, N) * u` around `a(R) = 2 ^ R - 1`, `condPerNA N R γ` converges as
`N → +∞` to `gaussianQ (√(π / 2) / 2 * u)`. -/
theorem tendsto_condPerNA_rescaled_atTop {R : ℝ} (hR : 0 < R) (u : ℝ) :
    Tendsto (fun N : ℝ ↦ condPerNA N R (logisticLoc R + logisticScale R N * u))
      atTop (𝓝 (ProbabilityTheory.gaussianQ (√(π / 2) / 2 * u))) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp only [mul_zero, add_zero, ProbabilityTheory.gaussianQ_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    rw [logisticLoc_def, condPerNA_at_threshold hN hR]
  · set a : ℝ := logisticLoc R
    have ha : 0 < a := logisticLoc_pos hR
    have ha_cap : awgnCapacity a = R := by
      simp [a, logisticLoc_def]
    set C' : ℝ := Real.logb 2 (Real.exp 1) / (1 + a)
    have hlog : 0 < Real.logb 2 (Real.exp 1) :=
      Real.logb_pos (by norm_num) (Real.one_lt_exp_iff.mpr zero_lt_one)
    have hC' : 0 < C' := div_pos hlog (by linarith)
    set V0 : ℝ := awgnDispersion a
    have hV0 : 0 < V0 := awgnDispersion_pos ha
    set B0 : ℝ := √(π / 2) * (1 / (2 * C')) * √V0
    have hB0 : 0 < B0 := by positivity
    let t : ℝ → ℝ := fun N ↦ B0 * u / √N
    have ht0 : Tendsto t atTop (𝓝 0) := by
      simpa [t, div_eq_mul_inv] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)
    have ht_ne : Tendsto t atTop (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t ht0 ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
      exact div_ne_zero (mul_ne_zero hB0.ne' hu) (Real.sqrt_pos.mpr hN).ne'
    have hslope : Tendsto (fun δ : ℝ ↦ δ⁻¹ * (awgnCapacity (a + δ) - awgnCapacity a))
        (𝓝[≠] (0 : ℝ)) (𝓝 C') := by
      simpa only [smul_eq_mul] using
        hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_awgnCapacity (by linarith : -1 < a))
    have hnum_lim : Tendsto
        (fun N : ℝ ↦ B0 * u * ((t N)⁻¹ * (awgnCapacity (a + t N) - awgnCapacity a)))
        atTop (𝓝 (B0 * u * C')) :=
      tendsto_const_nhds.mul (hslope.comp ht_ne)
    have hga : Tendsto (fun N : ℝ ↦ a + t N) atTop (𝓝 a) := by
      simpa using tendsto_const_nhds.add ht0
    have hV_lim : Tendsto (fun N : ℝ ↦ √(awgnDispersion (a + t N))) atTop (𝓝 (√V0)) :=
      ((hasDerivAt_awgnDispersion (by linarith : -1 < a)).continuousAt.tendsto.comp hga).sqrt
    have hquot_lim : Tendsto
        (fun N : ℝ ↦ B0 * u * ((t N)⁻¹ * (awgnCapacity (a + t N) - awgnCapacity a)) /
          √(awgnDispersion (a + t N)))
        atTop (𝓝 (B0 * u * C' / √V0)) :=
      hnum_lim.div hV_lim (Real.sqrt_pos.mpr hV0).ne'
    have hval : B0 * u * C' / √V0 = √(π / 2) / 2 * u := by
      dsimp only [B0]
      have hC_ne : C' ≠ 0 := hC'.ne'
      have hV0_ne : √V0 ≠ 0 := (Real.sqrt_pos.mpr hV0).ne'
      field_simp
    rw [hval] at hquot_lim
    have harg_lim : Tendsto
        (fun N : ℝ ↦ (awgnCapacity (a + logisticScale R N * u) - R) /
          √(awgnDispersion (a + logisticScale R N * u) / N))
        atTop (𝓝 (√(π / 2) / 2 * u)) := by
      refine hquot_lim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ), hga.eventually (Ioi_mem_nhds ha)] with N hN hat
      have hscale : logisticScale R N * u = t N := by
        dsimp only [t, B0, C', V0, a]
        rw [logisticScale_def, Real.sqrt_div hV0.le]
        ring
      have hVat : 0 < awgnDispersion (a + t N) := awgnDispersion_pos hat
      have hB0u_ne : B0 * u ≠ 0 := mul_ne_zero hB0.ne' hu
      have hsqrtN_ne : √N ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
      have hsqrtV_ne : √(awgnDispersion (a + t N)) ≠ 0 := (Real.sqrt_pos.mpr hVat).ne'
      rw [hscale, ha_cap, Real.sqrt_div hVat.le]
      dsimp only [t]
      field_simp
    have hfinal := ProbabilityTheory.continuous_gaussianQ.continuousAt.tendsto.comp harg_lim
    refine hfinal.congr' ?_
    filter_upwards [hga.eventually (Ioi_mem_nhds ha)] with N hat
    have hscale : logisticScale R N * u = t N := by
      dsimp only [t, B0, C', V0, a]
      rw [logisticScale_def, Real.sqrt_div hV0.le]
      ring
    simp only [Function.comp_apply, hscale]
    exact (condPerNA_of_pos hat N R).symm

/-! ### Gumbel norming constants, symmetry vs skewness, and waterfall RMS error -/

/-- Magnitude of the normal-approximation waterfall slope at `γ^\star = 2 ^ R - 1`:
`s₀(R, N) = C'(γ^\star) * √(N / V(γ^\star)) / √(2 * π)`. -/
def fblThresholdSlope (R N : ℝ) : ℝ :=
  (Real.logb 2 (Real.exp 1) / (1 + logisticLoc R)) * √(N / awgnDispersion (logisticLoc R)) /
    √(2 * π)

/-- Unfolding lemma for `fblThresholdSlope`. -/
theorem fblThresholdSlope_def (R N : ℝ) :
    fblThresholdSlope R N =
      (Real.logb 2 (Real.exp 1) / (1 + logisticLoc R)) * √(N / awgnDispersion (logisticLoc R)) /
        √(2 * π) := by
  rfl

/-- `fblThresholdSlope R N` is strictly positive for `0 < R` and `0 < N`. -/
theorem fblThresholdSlope_pos {R N : ℝ} (hR : 0 < R) (hN : 0 < N) :
    0 < fblThresholdSlope R N := by
  rw [fblThresholdSlope_def]
  have hlog : 0 < Real.logb 2 (Real.exp 1) :=
    Real.logb_pos (by norm_num) (Real.one_lt_exp_iff.mpr zero_lt_one)
  have h1g : 0 < 1 + logisticLoc R := by linarith [logisticLoc_pos hR]
  have hV : 0 < awgnDispersion (logisticLoc R) := awgnDispersion_pos (logisticLoc_pos hR)
  positivity

/-- Gumbel scale parameter matched at the half-power point `γ^\star`:
`b_g(R, N) = ln 2 / (2 * s₀(R, N))`. -/
def gumbelScale (R N : ℝ) : ℝ :=
  Real.log 2 / (2 * fblThresholdSlope R N)

/-- Unfolding lemma for `gumbelScale`. -/
theorem gumbelScale_def (R N : ℝ) :
    gumbelScale R N = Real.log 2 / (2 * fblThresholdSlope R N) := by
  rfl

/-- Gumbel location parameter matched at the half-power point `γ^\star`:
`a_g(R, N) = γ^\star + b_g(R, N) * ln(ln 2)`. -/
def gumbelLoc (R N : ℝ) : ℝ :=
  logisticLoc R + gumbelScale R N * Real.log (Real.log 2)

/-- Unfolding lemma for `gumbelLoc`. -/
theorem gumbelLoc_def (R N : ℝ) :
    gumbelLoc R N = logisticLoc R + gumbelScale R N * Real.log (Real.log 2) := by
  rfl

/-- `gumbelScale R N` is strictly positive for `0 < R` and `0 < N`. -/
theorem gumbelScale_pos {R N : ℝ} (hR : 0 < R) (hN : 0 < N) :
    0 < gumbelScale R N := by
  rw [gumbelScale_def]
  exact div_pos (Real.log_pos one_lt_two) (by linarith [fblThresholdSlope_pos hR hN])

/-- Relation between the matched Gumbel scale and the matched logistic scale:
`b_g(R, N) = 2 * ln 2 * b(R, N)`. -/
theorem gumbelScale_eq_two_mul_log_two_mul_logisticScale {R N : ℝ} (hR : 0 < R) (hN : 0 < N) :
    gumbelScale R N = 2 * Real.log 2 * logisticScale R N := by
  rw [gumbelScale_def, fblThresholdSlope_def, logisticScale_def]
  have hV : 0 < awgnDispersion (logisticLoc R) := awgnDispersion_pos (logisticLoc_pos hR)
  have hlog : 0 < Real.logb 2 (Real.exp 1) :=
    Real.logb_pos (by norm_num) (Real.one_lt_exp_iff.mpr zero_lt_one)
  rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_div hV.le, Real.sqrt_div hN.le,
    Real.sqrt_mul zero_le_two]
  have hpi_ne : √π ≠ 0 := Real.sqrt_pos.mpr Real.pi_pos |>.ne'
  have h2_ne : √2 ≠ 0 := Real.sqrt_pos.mpr zero_lt_two |>.ne'
  have hV_ne : √(awgnDispersion (logisticLoc R)) ≠ 0 := Real.sqrt_pos.mpr hV |>.ne'
  have hN_ne : √N ≠ 0 := Real.sqrt_pos.mpr hN |>.ne'
  have hC_ne : Real.logb 2 (Real.exp 1) / (1 + logisticLoc R) ≠ 0 :=
    div_ne_zero hlog.ne' (by linarith [logisticLoc_pos hR])
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  field_simp
  rw [hsq2]
  ring

/-- The matched logistic scale is strictly smaller than the matched Gumbel scale
(`1 < 2 * ln 2`). -/
theorem logisticScale_lt_gumbelScale {R N : ℝ} (hR : 0 < R) (hN : 0 < N) :
    logisticScale R N < gumbelScale R N := by
  rw [gumbelScale_eq_two_mul_log_two_mul_logisticScale hR hN]
  have hln2 : 1 < 2 * Real.log 2 := by
    have h2 : Real.log (2 ^ 2 : ℝ) = 2 * Real.log 2 := by
      rw [Real.log_pow]
      norm_num
    rw [← h2, Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  exact lt_mul_of_one_lt_left (logisticScale_pos hR hN) hln2

/-- Value matching of the Gumbel surrogate at `γ^\star = 2 ^ R - 1`:
`condPerGumbel (gumbelLoc R N) (gumbelScale R N) (2 ^ R - 1) = 1 / 2`. -/
theorem condPerGumbel_norming_at_threshold {R N : ℝ} (hR : 0 < R) (hN : 0 < N) :
    condPerGumbel (gumbelLoc R N) (gumbelScale R N) (2 ^ R - 1) = 1 / 2 := by
  have hbg : 0 < gumbelScale R N := gumbelScale_pos hR hN
  have hln2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [condPerGumbel_def, gumbelLoc_def, ← logisticLoc_def R]
  have hexp1 : -(((logisticLoc R - (logisticLoc R + gumbelScale R N * Real.log (Real.log 2))) /
      gumbelScale R N)) = Real.log (Real.log 2) := by
    field_simp
    ring
  rw [hexp1, Real.exp_log hln2, Real.exp_neg, Real.exp_log zero_lt_two]
  norm_num

/-- Slope matching of the Gumbel surrogate at `γ^\star = 2 ^ R - 1`:
`deriv (condPerGumbel (gumbelLoc R N) (gumbelScale R N)) (2 ^ R - 1)` equals
`deriv (condPerNA N R) (2 ^ R - 1)`. -/
theorem deriv_condPerGumbel_eq_deriv_condPerNA {R N : ℝ} (hR : 0 < R) (hN : 0 < N) :
    deriv (condPerGumbel (gumbelLoc R N) (gumbelScale R N)) (2 ^ R - 1) =
      deriv (condPerNA N R) (2 ^ R - 1) := by
  have hbg : 0 < gumbelScale R N := gumbelScale_pos hR hN
  have hs0 : 0 < fblThresholdSlope R N := fblThresholdSlope_pos hR hN
  have hln2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [← logisticLoc_def R, (hasDerivAt_condPerGumbel (gumbelLoc R N) (gumbelScale R N)
    (logisticLoc R)).deriv, (hasDerivAt_condPerNA_at_threshold hR hN).deriv]
  have hslope_eq : -(Real.logb 2 (Real.exp 1) / (1 + logisticLoc R) / √(2 * π) *
      √(N / awgnDispersion (logisticLoc R))) = -fblThresholdSlope R N := by
    rw [fblThresholdSlope_def]
    ring
  rw [hslope_eq]
  have hexp1 : -(((logisticLoc R - gumbelLoc R N) / gumbelScale R N)) =
      Real.log (Real.log 2) := by
    rw [gumbelLoc_def]
    field_simp
    ring
  rw [hexp1, Real.exp_log hln2, Real.exp_neg, Real.exp_log zero_lt_two, gumbelScale_def]
  field_simp

/-- **Logistic Center Symmetry:**
The logistic conditional PER is odd-symmetric around `1 / 2` about its center `a`:
`condPerLogistic a b (a + δ) + condPerLogistic a b (a - δ) = 1`. -/
theorem condPerLogistic_symm (a b δ : ℝ) :
    condPerLogistic a b (a + δ) + condPerLogistic a b (a - δ) = 1 := by
  rw [condPerLogistic_def, condPerLogistic_def]
  have h1 : (a + δ - a) / b = δ / b := by ring
  have h2 : (a - δ - a) / b = -(δ / b) := by ring
  rw [h1, h2, Real.exp_neg]
  have hpos : 0 < Real.exp (δ / b) := Real.exp_pos _
  field_simp
  ring

private lemma one_sub_mul_log_sub_mul_log_neg {w : ℝ} (hw1 : 1 / 2 < w) (hw2 : w < 1) :
    (1 - w) * Real.log (1 - w) - w * Real.log w < 0 := by
  let η : ℝ → ℝ := fun u ↦ (1 - u) * Real.log (1 - u) - u * Real.log u
  have hcont : ContinuousOn η (Icc (1 / 2) 1) := by
    have h1 : Continuous fun u : ℝ ↦ (1 - u) * Real.log (1 - u) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    have h2 : Continuous fun u : ℝ ↦ u * Real.log u := Real.continuous_mul_log
    exact (h1.sub h2).continuousOn
  have hderiv : ∀ u ∈ Ioo (1 / 2 : ℝ) 1,
      HasDerivAt η (-Real.log (1 - u) - Real.log u - 2) u := by
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    have h1u : 0 < 1 - u := by linarith [hu.2]
    have hd1 : HasDerivAt (fun v : ℝ ↦ (1 - v) * Real.log (1 - v))
        ((-1) * Real.log (1 - u) + (1 - u) * (-(1 - u)⁻¹)) u := by
      have hlin : HasDerivAt (fun v : ℝ ↦ 1 - v) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub 1
      exact hlin.mul ((hlin.log h1u.ne').congr_deriv (by ring))
    have hd2 : HasDerivAt (fun v : ℝ ↦ v * Real.log v)
        (1 * Real.log u + u * u⁻¹) u :=
      (hasDerivAt_id u).mul (hasDerivAt_log hu0.ne')
    refine (hd1.sub hd2).congr_deriv ?_
    have h1u_ne : 1 - u ≠ 0 := h1u.ne'
    have hu_ne : u ≠ 0 := hu0.ne'
    field_simp
    ring
  have hη_half : η (1 / 2) = 0 := by
    dsimp only [η]
    norm_num
  have hη_one : η 1 = 0 := by
    dsimp only [η]
    simp
  by_contra hge
  push Not at hge
  have hcont1 : ContinuousOn η (Icc (1 / 2) w) :=
    hcont.mono (Icc_subset_Icc_right hw2.le)
  have hcont2 : ContinuousOn η (Icc w 1) :=
    hcont.mono (Icc_subset_Icc_left hw1.le)
  obtain ⟨c1, hc1, hdc1_eq⟩ := exists_hasDerivAt_eq_slope η _ hw1 hcont1
    (fun u hu ↦ hderiv u ⟨hu.1, hu.2.trans hw2⟩)
  obtain ⟨c2, hc2, hdc2_eq⟩ := exists_hasDerivAt_eq_slope η _ hw2 hcont2
    (fun u hu ↦ hderiv u ⟨hw1.trans hu.1, hu.2⟩)
  have hdc1_nonneg : 0 ≤ -Real.log (1 - c1) - Real.log c1 - 2 := by
    rw [hdc1_eq, hη_half, sub_zero]
    exact div_nonneg hge (by linarith)
  have hdc2_nonpos : -Real.log (1 - c2) - Real.log c2 - 2 ≤ 0 := by
    rw [hdc2_eq, hη_one, zero_sub]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hge) (by linarith)
  have hc1_lt_c2 : c1 < c2 := hc1.2.trans hc2.1
  have hc1_gt_half : 1 / 2 < c1 := hc1.1
  have hc2_lt_one : c2 < 1 := hc2.2
  have hprod : c2 * (1 - c2) < c1 * (1 - c1) := by
    have hdiff : c1 * (1 - c1) - c2 * (1 - c2) = (c2 - c1) * (c1 + c2 - 1) := by ring
    have hpos1 : 0 < c2 - c1 := sub_pos.mpr hc1_lt_c2
    have hpos2 : 0 < c1 + c2 - 1 := by linarith
    linarith [mul_pos hpos1 hpos2]
  have hprod1_pos : 0 < c1 * (1 - c1) := mul_pos (by linarith) (by linarith)
  have hprod2_pos : 0 < c2 * (1 - c2) := mul_pos (by linarith) (by linarith)
  have hlog_lt : Real.log (c2 * (1 - c2)) < Real.log (c1 * (1 - c1)) :=
    Real.log_lt_log hprod2_pos hprod
  rw [Real.log_mul (by linarith) (by linarith),
    Real.log_mul (by linarith) (by linarith)] at hlog_lt
  linarith

private lemma log_mul_log_one_sub_lt {y : ℝ} (hy1 : 1 / 2 < y) (hy2 : y < 1) :
    Real.log y * Real.log (1 - y) < (Real.log 2) ^ 2 := by
  let F : ℝ → ℝ := fun w ↦ Real.log w * Real.log (1 - w)
  have hcont : ContinuousOn F (Icc (1 / 2) y) := by
    refine ContinuousOn.mul ?_ ?_
    · exact continuousOn_id.log fun w hw ↦ (by linarith [hw.1] : (w : ℝ) ≠ 0)
    · exact (continuousOn_const.sub continuousOn_id).log
        fun w hw ↦ (by linarith [hw.2, hy2] : (1 - w : ℝ) ≠ 0)
  have hderiv : ∀ w ∈ Ioo (1 / 2 : ℝ) y,
      HasDerivAt F (((1 - w) * Real.log (1 - w) - w * Real.log w) / (w * (1 - w))) w := by
    intro w hw
    have hw0 : 0 < w := by linarith [hw.1]
    have h1w : 0 < 1 - w := by linarith [hw.2, hy2]
    have hd1 : HasDerivAt Real.log w⁻¹ w := hasDerivAt_log hw0.ne'
    have hd2 : HasDerivAt (fun v : ℝ ↦ Real.log (1 - v)) (-(1 - w)⁻¹) w := by
      have hlin : HasDerivAt (fun v : ℝ ↦ 1 - v) (-1) w := by
        simpa using (hasDerivAt_id w).const_sub 1
      exact (hlin.log h1w.ne').congr_deriv (by ring)
    refine (hd1.mul hd2).congr_deriv ?_
    have hw_ne : w ≠ 0 := hw0.ne'
    have h1w_ne : 1 - w ≠ 0 := h1w.ne'
    field_simp
    ring
  obtain ⟨c, hc, hslope_eq⟩ := exists_hasDerivAt_eq_slope F _ hy1 hcont hderiv
  have hnum_neg : (1 - c) * Real.log (1 - c) - c * Real.log c < 0 :=
    one_sub_mul_log_sub_mul_log_neg hc.1 (hc.2.trans hy2)
  have hden_pos : 0 < c * (1 - c) := mul_pos (by linarith [hc.1]) (by linarith [hc.2, hy2])
  have hslope_neg : (F y - F (1 / 2)) / (y - 1 / 2) < 0 := by
    rw [← hslope_eq]
    exact div_neg_of_neg_of_pos hnum_neg hden_pos
  have hFy_lt : F y < F (1 / 2) := by
    have hsub_neg : F y - F (1 / 2) < 0 := by
      by_contra hge
      push Not at hge
      have hdiv_nonneg : 0 ≤ (F y - F (1 / 2)) / (y - 1 / 2) :=
        div_nonneg hge (by linarith)
      linarith
    linarith
  have hF_half : F (1 / 2) = (Real.log 2) ^ 2 := by
    dsimp only [F]
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, one_div, Real.log_inv]
    ring
  rwa [hF_half] at hFy_lt

/-- **Gumbel Shoulder Skewness:**
Because `2 ^ (-t) + 2 ^ (-1 / t) < 1` for all `t ∈ (0, 1)`, the slope-matched Gumbel surrogate
strictly exceeds the symmetric sum `1` across symmetric offsets `γ^\star ± δ` (`δ > 0`),
deviating upward at the waterfall shoulders. -/
theorem one_lt_condPerGumbel_symm_sum {R N δ : ℝ} (hR : 0 < R) (hN : 0 < N) (hδ : 0 < δ) :
    1 < condPerGumbel (gumbelLoc R N) (gumbelScale R N) ((2 ^ R - 1) + δ) +
      condPerGumbel (gumbelLoc R N) (gumbelScale R N) ((2 ^ R - 1) - δ) := by
  have hbg : 0 < gumbelScale R N := gumbelScale_pos hR hN
  have hln2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [condPerGumbel_def, condPerGumbel_def, gumbelLoc_def, ← logisticLoc_def R]
  set bg := gumbelScale R N
  set t := Real.exp (-δ / bg)
  have ht_pos : 0 < t := Real.exp_pos _
  have ht_lt_one : t < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hδ) hbg)
  set y := Real.exp (-(Real.log 2 * t))
  have hy_gt_half : 1 / 2 < y := by
    rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
      rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div]]
    exact Real.exp_lt_exp.mpr (by nlinarith)
  have hy_lt_one : y < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hln2 ht_pos))
  have hlog_y : Real.log y = -(Real.log 2 * t) := Real.log_exp _
  have hprod_lt := log_mul_log_one_sub_lt hy_gt_half hy_lt_one
  rw [hlog_y] at hprod_lt
  have hv_lt : -(Real.log 2 * t⁻¹) < Real.log (1 - y) := by
    have hmul : -(Real.log 2 * t⁻¹) * (Real.log 2 * t) = -(Real.log 2) ^ 2 := by
      field_simp [ht_pos.ne']
    have hlt2 : -(Real.log 2 * t⁻¹) * (Real.log 2 * t) <
        Real.log (1 - y) * (Real.log 2 * t) := by
      rw [hmul]
      linarith
    exact lt_of_mul_lt_mul_right hlt2 (mul_pos hln2 ht_pos).le
  have hexp_v_lt : Real.exp (-(Real.log 2 * t⁻¹)) < 1 - y :=
    (Real.lt_log_iff_exp_lt (sub_pos.mpr hy_lt_one)).mp hv_lt
  have harg_plus : -(((logisticLoc R + δ - (logisticLoc R + bg * Real.log (Real.log 2))) / bg)) =
      Real.log (Real.log 2 * t) := by
    rw [Real.log_mul hln2.ne' ht_pos.ne', Real.log_exp]
    field_simp
    ring
  have harg_minus : -(((logisticLoc R - δ - (logisticLoc R + bg * Real.log (Real.log 2))) / bg)) =
      Real.log (Real.log 2 * t⁻¹) := by
    rw [Real.log_mul hln2.ne' (inv_pos.mpr ht_pos).ne', Real.log_inv, Real.log_exp]
    field_simp
    ring
  rw [harg_plus, Real.exp_log (mul_pos hln2 ht_pos),
    harg_minus, Real.exp_log (mul_pos hln2 (inv_pos.mpr ht_pos))]
  change 1 < (1 - y) + (1 - Real.exp (-(Real.log 2 * t⁻¹)))
  linarith

/-- Waterfall fitting interval `[max 0 (a - 6 * b), a + 6 * b]` used for regime selection. -/
def waterfallInterval (a b : ℝ) : Set ℝ :=
  Icc (max 0 (a - 6 * b)) (a + 6 * b)

/-- Unfolding lemma for `waterfallInterval`. -/
theorem waterfallInterval_def (a b : ℝ) :
    waterfallInterval a b = Icc (max 0 (a - 6 * b)) (a + 6 * b) := by
  rfl

/-- Root-mean-square error between two conditional PER curves over the waterfall interval
`[max 0 (a - 6 * b), a + 6 * b]`. -/
def waterfallRmsError (pe1 pe2 : ℝ → ℝ) (a b : ℝ) : ℝ :=
  √((∫ γ in max 0 (a - 6 * b)..(a + 6 * b), (pe1 γ - pe2 γ) ^ 2) /
    (a + 6 * b - max 0 (a - 6 * b)))

/-- Unfolding lemma for `waterfallRmsError`. -/
theorem waterfallRmsError_def (pe1 pe2 : ℝ → ℝ) (a b : ℝ) :
    waterfallRmsError pe1 pe2 a b =
      √((∫ γ in max 0 (a - 6 * b)..(a + 6 * b), (pe1 γ - pe2 γ) ^ 2) /
        (a + 6 * b - max 0 (a - 6 * b))) := by
  rfl

/-- `waterfallRmsError` is everywhere nonnegative. -/
theorem waterfallRmsError_nonneg (pe1 pe2 : ℝ → ℝ) (a b : ℝ) :
    0 ≤ waterfallRmsError pe1 pe2 a b := by
  rw [waterfallRmsError_def]
  exact Real.sqrt_nonneg _

/-- `waterfallRmsError` is symmetric in `(pe1, pe2)`. -/
theorem waterfallRmsError_symm (pe1 pe2 : ℝ → ℝ) (a b : ℝ) :
    waterfallRmsError pe1 pe2 a b = waterfallRmsError pe2 pe1 a b := by
  rw [waterfallRmsError_def, waterfallRmsError_def]
  congr 2
  refine intervalIntegral.integral_congr fun γ _ ↦ ?_
  ring

end Papers.arxiv_2608_21564
