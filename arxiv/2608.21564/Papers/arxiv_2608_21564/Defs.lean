module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Aamir Mahmood, "Average Finite-Blocklength
Packet Error Rate over Nakagami-$m$ Fading via a Logistic--Lerch Approximation", arXiv:2608.21564
(v1), https://arxiv.org/abs/2608.21564v1. Original paper copyright (c) 2026 Aamir Mahmood, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2608_21564/README.md. -/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.Probability.Distributions.Gumbel.Basic
public import TauCeti.Probability.Distributions.Logistic.Basic
public import TauCeti.Probability.Distributions.Nakagami.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# System Model, Conditional PER Curves, and Nakagami-$m$ Fading Average

This module formalizes Section II (`sec:model`) of Aamir Mahmood, *"Average Finite-Blocklength
Packet Error Rate over Nakagami-$m$ Fading via a Logistic--Lerch Approximation"*,
`arXiv:2608.21564v1`, using canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`
(including `ProbabilityTheory.gaussianQ`, `ProbabilityTheory.gammaPDFReal`, `gammaMeasure`,
`TauCeti.Probability.nakagamiMeasure`, `TauCeti.Probability.logisticMeasure`, and
`TauCeti.Probability.gumbelMeasure`):

* `Papers.arxiv_2608_21564.awgnCapacity`: complex AWGN Shannon capacity
  $C(\gamma) = \log_2(1 + \gamma)$ in bits per channel use.
* `Papers.arxiv_2608_21564.awgnDispersion`: complex AWGN channel dispersion
  $V(\gamma) = \bigl(1 - (1 + \gamma)^{-2}\bigr)(\log_2 e)^2$.
* `Papers.arxiv_2608_21564.condPerNA`: Polyanskiy--Poor--Verdú normal-approximation
  conditional block-error probability $Q\bigl((C(\gamma) - R)/\sqrt{V(\gamma)/N}\bigr)$.
* `Papers.arxiv_2608_21564.nakagamiSnrPDF`: instantaneous SNR gamma density
  $p(\gamma; \bar\gamma)$ under Nakagami-$m$ fading.
* `Papers.arxiv_2608_21564.condPerLogistic` and `Papers.arxiv_2608_21564.condPerGumbel`:
  logistic and Gumbel conditional PER surrogates, identified with upper-tail survival functions of
  canonical location-scale laws and complementary / hyperbolic-tangent forms.
* `Papers.arxiv_2608_21564.avgPer`: fading-averaged packet error rate
  $\bar P_e(\bar\gamma) = \int_0^\infty \acute P_e(\gamma)\,p(\gamma; \bar\gamma)\,d\gamma$,
  bridged to expectations under the Gamma SNR law, the squared Nakagami-$m$ envelope law, and the
  unit-SNR Gamma rescaling.

## Source correspondence

Formalizes Section II (`sec:model`, Eqs. (1)--(4)) of `arXiv:2608.21564v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal

namespace Papers.arxiv_2608_21564

/-! ### AWGN capacity and channel dispersion -/

/-- Complex AWGN capacity `C(γ) = log₂(1 + γ)` in bits per channel use. -/
def awgnCapacity (γ : ℝ) : ℝ :=
  Real.logb 2 (1 + γ)

/-- Unfolding lemma for `awgnCapacity`. -/
theorem awgnCapacity_def (γ : ℝ) :
    awgnCapacity γ = Real.logb 2 (1 + γ) := by
  rfl

private lemma logb_two_exp_one : Real.logb 2 (Real.exp 1) = (Real.log 2)⁻¹ := by
  rw [Real.logb, Real.log_exp, one_div]

/-- Complex AWGN capacity at the rate threshold `γ^\star = 2 ^ R - 1` equals `R`. -/
@[simp]
theorem awgnCapacity_two_pow_sub_one (R : ℝ) :
    awgnCapacity (2 ^ R - 1) = R := by
  rw [awgnCapacity_def, add_sub_cancel, Real.logb_rpow zero_lt_two (by norm_num)]

/-- Complex AWGN capacity vanishes at zero SNR. -/
@[simp]
theorem awgnCapacity_zero : awgnCapacity 0 = 0 := by
  simp [awgnCapacity_def]

/-- Complex AWGN capacity is strictly positive for positive SNR. -/
theorem awgnCapacity_pos {γ : ℝ} (hγ : 0 < γ) : 0 < awgnCapacity γ := by
  rw [awgnCapacity_def]
  exact Real.logb_pos (by norm_num) (by linarith)

/-- Complex AWGN capacity is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_awgnCapacity : StrictMonoOn awgnCapacity (Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  rw [awgnCapacity_def, awgnCapacity_def, Real.logb_lt_logb_iff (by norm_num)
    (by linarith [mem_Ici.mp hx]) (by linarith [mem_Ici.mp hy])]
  linarith

/-- Complex AWGN capacity tends to `0` as `γ → 0⁺`. -/
theorem tendsto_awgnCapacity_nhdsGT_zero :
    Tendsto awgnCapacity (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hcont : ContinuousAt awgnCapacity 0 := by
    rw [show awgnCapacity = fun γ : ℝ ↦ Real.log (1 + γ) / Real.log 2 from
      funext awgnCapacity_def]
    refine ContinuousAt.div_const (ContinuousAt.log (by fun_prop) (by norm_num)) _
  simpa [awgnCapacity_zero] using hcont.continuousWithinAt.tendsto

/-- Complex AWGN capacity diverges to `+∞` as `γ → +∞`. -/
theorem tendsto_awgnCapacity_atTop :
    Tendsto awgnCapacity atTop atTop := by
  rw [show awgnCapacity = fun γ : ℝ ↦ Real.log (1 + γ) / Real.log 2 from
    funext awgnCapacity_def]
  have hlog : Tendsto (fun γ : ℝ ↦ Real.log (1 + γ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_const_nhds.add_atTop tendsto_id)
  exact hlog.atTop_div_const (Real.log_pos one_lt_two)

/-- Complex AWGN channel dispersion `V(γ) = (1 - (1 + γ)⁻²) * (log₂ e)²`. -/
def awgnDispersion (γ : ℝ) : ℝ :=
  (1 - (1 + γ)⁻¹ ^ 2) * (Real.logb 2 (Real.exp 1)) ^ 2

/-- Unfolding lemma for `awgnDispersion`. -/
theorem awgnDispersion_def (γ : ℝ) :
    awgnDispersion γ = (1 - (1 + γ)⁻¹ ^ 2) * (Real.logb 2 (Real.exp 1)) ^ 2 := by
  rfl

/-- Algebraic form of `awgnDispersion` using `log₂ e = (ln 2)⁻¹`. -/
theorem awgnDispersion_eq_inv_log_two_sq (γ : ℝ) :
    awgnDispersion γ = (1 - (1 + γ)⁻¹ ^ 2) * (Real.log 2)⁻¹ ^ 2 := by
  rw [awgnDispersion_def, logb_two_exp_one]

/-- Complex AWGN dispersion vanishes at zero SNR. -/
@[simp]
theorem awgnDispersion_zero : awgnDispersion 0 = 0 := by
  simp [awgnDispersion_def]

/-- Complex AWGN dispersion is strictly positive for every positive SNR `γ > 0`. -/
theorem awgnDispersion_pos {γ : ℝ} (hγ : 0 < γ) : 0 < awgnDispersion γ := by
  rw [awgnDispersion_def]
  have h1 : (1 + γ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h2 : (1 + γ)⁻¹ ^ 2 < 1 := by
    nlinarith [inv_nonneg.mpr (by linarith : 0 ≤ 1 + γ)]
  have hlog : Real.logb 2 (Real.exp 1) ≠ 0 :=
    (Real.logb_pos (by norm_num) (Real.one_lt_exp_iff.mpr zero_lt_one)).ne'
  exact mul_pos (sub_pos.mpr h2) (sq_pos_of_ne_zero hlog)

/-- Complex AWGN dispersion is strictly bounded above by `(log₂ e)²` on `(-1, ∞)`. -/
theorem awgnDispersion_lt_logb_sq {γ : ℝ} (hγ : -1 < γ) :
    awgnDispersion γ < (Real.logb 2 (Real.exp 1)) ^ 2 := by
  rw [awgnDispersion_def]
  have hinv : 0 < (1 + γ)⁻¹ ^ 2 := sq_pos_of_ne_zero (inv_ne_zero (by linarith))
  have hlog : 0 < (Real.logb 2 (Real.exp 1)) ^ 2 :=
    sq_pos_of_ne_zero (Real.logb_pos (by norm_num) (Real.one_lt_exp_iff.mpr zero_lt_one)).ne'
  nlinarith

/-- Derivative of `awgnCapacity` at any `γ > -1`: `C'(γ) = log₂(e) / (1 + γ)`. -/
theorem hasDerivAt_awgnCapacity {γ : ℝ} (hγ : -1 < γ) :
    HasDerivAt awgnCapacity (Real.logb 2 (Real.exp 1) / (1 + γ)) γ := by
  have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) (0 + 1) γ :=
    (hasDerivAt_const γ (1 : ℝ)).add (hasDerivAt_id γ)
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t) / Real.log 2)
      (((0 + 1) / (1 + γ)) / Real.log 2) γ :=
    (hadd.log (by linarith)).div_const (Real.log 2)
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦
    (awgnCapacity_def t).symm)).congr_deriv ?_
  rw [logb_two_exp_one]
  ring

/-- Derivative of `awgnDispersion` at any `γ > -1`:
`V'(γ) = 2 * (1 + γ)⁻³ * (log₂ e)²`. -/
theorem hasDerivAt_awgnDispersion {γ : ℝ} (hγ : -1 < γ) :
    HasDerivAt awgnDispersion (2 * (1 + γ)⁻¹ ^ 3 * (Real.logb 2 (Real.exp 1)) ^ 2) γ := by
  have h1g : 1 + γ ≠ 0 := by linarith
  have hinv : HasDerivAt (fun t : ℝ ↦ (1 + t)⁻¹) (-1 / (1 + γ) ^ 2) γ :=
    (((hasDerivAt_id γ).const_add (1 : ℝ)).inv h1g).congr_deriv (by simp)
  have hsq : HasDerivAt (fun t : ℝ ↦ (1 + t)⁻¹ ^ 2) (2 * (1 + γ)⁻¹ * (-1 / (1 + γ) ^ 2)) γ :=
    hinv.pow 2 |>.congr_deriv (by simp)
  have hsub : HasDerivAt (fun t : ℝ ↦ (1 - (1 + t)⁻¹ ^ 2) * (Real.logb 2 (Real.exp 1)) ^ 2)
      ((-(2 * (1 + γ)⁻¹ * (-1 / (1 + γ) ^ 2))) * (Real.logb 2 (Real.exp 1)) ^ 2) γ :=
    (hsq.const_sub 1).mul_const ((Real.logb 2 (Real.exp 1)) ^ 2)
  refine (hsub.congr_of_eventuallyEq (Eventually.of_forall fun t ↦
    (awgnDispersion_def t).symm)).congr_deriv ?_
  field_simp

/-- Complex AWGN dispersion tends to `0` as `γ → 0⁺`. -/
theorem tendsto_awgnDispersion_nhdsGT_zero :
    Tendsto awgnDispersion (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hcont : ContinuousAt awgnDispersion 0 := by
    rw [show awgnDispersion =
        fun γ : ℝ ↦ (1 - (1 + γ)⁻¹ ^ 2) * (Real.logb 2 (Real.exp 1)) ^ 2 from
      funext awgnDispersion_def]
    fun_prop (disch := norm_num)
  simpa [awgnDispersion_zero] using hcont.continuousWithinAt.tendsto

/-! ### Normal-approximation conditional PER -/

/-- Normal-approximation conditional block-error probability in the finite-blocklength regime:
`P_e^NA(N, R, γ) = Q((C(γ) - R) / √(V(γ) / N))` for `γ > 0`, extended continuously to `γ ≤ 0`
by `1` when `R > 0`, `0` when `R < 0`, and `1 / 2` when `R = 0`. -/
def condPerNA (N R γ : ℝ) : ℝ :=
  if γ ≤ 0 then
    if 0 < R then 1 else if R < 0 then 0 else 1 / 2
  else
    ProbabilityTheory.gaussianQ ((awgnCapacity γ - R) / √(awgnDispersion γ / N))

/-- Unfolding lemma for `condPerNA`. -/
theorem condPerNA_def (N R γ : ℝ) :
    condPerNA N R γ =
      if γ ≤ 0 then
        if 0 < R then 1 else if R < 0 then 0 else 1 / 2
      else
        ProbabilityTheory.gaussianQ ((awgnCapacity γ - R) / √(awgnDispersion γ / N)) := by
  rfl

/-- Evaluation of `condPerNA` on positive SNR `γ > 0`. -/
theorem condPerNA_of_pos {γ : ℝ} (hγ : 0 < γ) (N R : ℝ) :
    condPerNA N R γ =
      ProbabilityTheory.gaussianQ ((awgnCapacity γ - R) / √(awgnDispersion γ / N)) := by
  rw [condPerNA_def, ite_eq_right (not_le.mpr hγ)]

/-- Evaluation of `condPerNA` for nonpositive SNR `γ ≤ 0`. -/
theorem condPerNA_of_nonpos {γ : ℝ} (hγ : γ ≤ 0) (N R : ℝ) :
    condPerNA N R γ = if 0 < R then 1 else if R < 0 then 0 else 1 / 2 := by
  rw [condPerNA_def, ite_eq_left hγ]

/-- At zero SNR `γ = 0` and positive rate `R > 0`, `condPerNA N R 0 = 1`. -/
@[simp]
theorem condPerNA_zero_of_pos {R : ℝ} (hR : 0 < R) (N : ℝ) :
    condPerNA N R 0 = 1 := by
  rw [condPerNA_of_nonpos le_rfl, ite_eq_left hR]

/-- The normal-approximation conditional PER is nonnegative everywhere. -/
theorem condPerNA_nonneg (N R γ : ℝ) : 0 ≤ condPerNA N R γ := by
  rw [condPerNA_def]
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · norm_num
  · exact (ProbabilityTheory.gaussianQ_pos _).le

/-- The normal-approximation conditional PER is bounded above by `1` everywhere. -/
theorem condPerNA_le_one (N R γ : ℝ) : condPerNA N R γ ≤ 1 := by
  rw [condPerNA_def]
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · norm_num
  · exact (ProbabilityTheory.gaussianQ_lt_one _).le

/-- For positive SNR `γ > 0`, `condPerNA N R γ` is strictly positive. -/
theorem condPerNA_pos {γ : ℝ} (hγ : 0 < γ) (N R : ℝ) : 0 < condPerNA N R γ := by
  rw [condPerNA_of_pos hγ]
  exact ProbabilityTheory.gaussianQ_pos _

/-- For positive SNR `γ > 0`, `condPerNA N R γ` is strictly less than `1`. -/
theorem condPerNA_lt_one {γ : ℝ} (hγ : 0 < γ) (N R : ℝ) : condPerNA N R γ < 1 := by
  rw [condPerNA_of_pos hγ]
  exact ProbabilityTheory.gaussianQ_lt_one _

/-- At positive rate `R > 0` and blocklength `N > 0`, the normal-approximation conditional PER
equals `1 / 2` at the Shannon rate threshold `γ^\star = 2 ^ R - 1`. -/
theorem condPerNA_at_threshold {N R : ℝ} (hN : 0 < N) (hR : 0 < R) :
    condPerNA N R (2 ^ R - 1) = 1 / 2 := by
  have hγ : 0 < (2 : ℝ) ^ R - 1 := by
    linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hR]
  have hden : 0 < √(awgnDispersion (2 ^ R - 1) / N) :=
    Real.sqrt_pos.mpr (div_pos (awgnDispersion_pos hγ) hN)
  rw [condPerNA_of_pos hγ, awgnCapacity_two_pow_sub_one, sub_self, zero_div,
    ProbabilityTheory.gaussianQ_zero]

/-- As `γ → 0⁺` for positive `N > 0` and `R > 0`, the normal-approximation conditional PER
converges to `1`. -/
theorem tendsto_condPerNA_nhdsGT_zero {N R : ℝ} (hN : 0 < N) (hR : 0 < R) :
    Tendsto (condPerNA N R) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hnum : Tendsto (fun γ : ℝ ↦ awgnCapacity γ - R) (𝓝[>] (0 : ℝ)) (𝓝 (-R)) := by
    simpa using tendsto_awgnCapacity_nhdsGT_zero.sub_const R
  have hden_val : Tendsto (fun γ : ℝ ↦ √(awgnDispersion γ / N)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_awgnDispersion_nhdsGT_zero.div_const N).sqrt
  have hden_gt : Tendsto (fun γ : ℝ ↦ √(awgnDispersion γ / N)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden_val ?_
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    exact Real.sqrt_pos.mpr (div_pos (awgnDispersion_pos (mem_Ioi.mp hγ)) hN)
  have hinv : Tendsto (fun γ : ℝ ↦ (√(awgnDispersion γ / N))⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hden_gt
  have harg : Tendsto (fun γ : ℝ ↦ (awgnCapacity γ - R) / √(awgnDispersion γ / N))
      (𝓝[>] (0 : ℝ)) atBot := by
    simp only [div_eq_mul_inv]
    exact Tendsto.neg_mul_atTop (by linarith) hnum hinv
  refine (ProbabilityTheory.tendsto_gaussianQ_atBot.comp harg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  exact (condPerNA_of_pos (mem_Ioi.mp hγ) N R).symm

/-- For positive blocklength `N > 0` and rate `R > 0`, `condPerNA N R` is continuous on the
entire nonnegative half-line `[0, ∞)`. -/
theorem continuousOn_condPerNA_Ici {N R : ℝ} (hN : 0 < N) (hR : 0 < R) :
    ContinuousOn (condPerNA N R) (Ici (0 : ℝ)) := by
  intro γ hγ
  rcases (mem_Ici.mp hγ).eq_or_lt with rfl | hγ_pos
  · rw [ContinuousWithinAt, condPerNA_zero_of_pos hR]
    have h1 : Tendsto (condPerNA N R) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
      tendsto_condPerNA_nhdsGT_zero hN hR
    have h0 : Tendsto (condPerNA N R) (𝓝[≤] (0 : ℝ)) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [condPerNA_of_nonpos (mem_Iic.mp hx), ite_eq_left hR]
    have hunion := h0.sup h1
    rw [← nhdsWithin_union, Iic_union_Ioi, nhdsWithin_univ] at hunion
    exact hunion.mono_left nhdsWithin_le_nhds
  · have hcont_pos : ContinuousOn
        (fun x : ℝ ↦ ProbabilityTheory.gaussianQ ((awgnCapacity x - R) / √(awgnDispersion x / N)))
        (Ioi (0 : ℝ)) := by
      intro x hx
      have hx0 : 0 < x := mem_Ioi.mp hx
      have hcap : ContinuousAt awgnCapacity x :=
        (hasDerivAt_awgnCapacity (by linarith)).continuousAt
      have hdisp : ContinuousAt awgnDispersion x :=
        (hasDerivAt_awgnDispersion (by linarith)).continuousAt
      have hden_ne : √(awgnDispersion x / N) ≠ 0 :=
        (Real.sqrt_pos.mpr (div_pos (awgnDispersion_pos hx0) hN)).ne'
      have hq : ContinuousAt
          (fun t : ℝ ↦ ProbabilityTheory.gaussianQ ((awgnCapacity t - R) / √(awgnDispersion t / N)))
          x :=
        ProbabilityTheory.continuous_gaussianQ.continuousAt.comp
          ((hcap.sub continuousAt_const).div ((hdisp.div_const N).sqrt) hden_ne)
      exact hq.continuousWithinAt
    have h_eq : EqOn (condPerNA N R)
        (fun x : ℝ ↦ ProbabilityTheory.gaussianQ ((awgnCapacity x - R) / √(awgnDispersion x / N)))
        (Ioi (0 : ℝ)) := fun x hx ↦ condPerNA_of_pos (mem_Ioi.mp hx) N R
    exact ((hcont_pos.congr h_eq).continuousAt (Ioi_mem_nhds hγ_pos)).continuousWithinAt

/-- As `γ → +∞` for positive blocklength `N > 0`, the normal-approximation conditional PER
converges to `0`. -/
theorem tendsto_condPerNA_atTop {N : ℝ} (hN : 0 < N) (R : ℝ) :
    Tendsto (condPerNA N R) atTop (𝓝 0) := by
  have hnum : Tendsto (fun γ : ℝ ↦ awgnCapacity γ - R) atTop atTop :=
    tendsto_awgnCapacity_atTop.atTop_add tendsto_const_nhds
  have hden_pos : ∀ᶠ γ : ℝ in atTop, 0 < √(awgnDispersion γ / N) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    exact Real.sqrt_pos.mpr (div_pos (awgnDispersion_pos hγ) hN)
  have hden_le : ∀ᶠ γ : ℝ in atTop,
      √(awgnDispersion γ / N) ≤ Real.logb 2 (Real.exp 1) / √N := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    have hV_le : awgnDispersion γ / N ≤ (Real.logb 2 (Real.exp 1)) ^ 2 / N :=
      div_le_div_of_nonneg_right (awgnDispersion_lt_logb_sq (by linarith)).le hN.le
    have hlog_nonneg : 0 ≤ Real.logb 2 (Real.exp 1) :=
      (Real.logb_pos (by norm_num) (Real.one_lt_exp_iff.mpr zero_lt_one)).le
    calc
      √(awgnDispersion γ / N) ≤ √((Real.logb 2 (Real.exp 1)) ^ 2 / N) :=
        Real.sqrt_le_sqrt hV_le
      _ = Real.logb 2 (Real.exp 1) / √N := by
          rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hlog_nonneg]
  have hC : 0 < Real.logb 2 (Real.exp 1) / √N :=
    div_pos (Real.logb_pos (by norm_num) (Real.one_lt_exp_iff.mpr zero_lt_one))
      (Real.sqrt_pos.mpr hN)
  have harg : Tendsto (fun γ : ℝ ↦ (awgnCapacity γ - R) / √(awgnDispersion γ / N)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hnum.atTop_div_const hC)
    filter_upwards [hden_pos, hden_le, hnum.eventually_ge_atTop 0] with γ hp hle hnn
    exact div_le_div_of_nonneg_left hnn hp hle
  refine (ProbabilityTheory.tendsto_gaussianQ_atTop.comp harg).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
  exact (condPerNA_of_pos hγ N R).symm

/-! ### Nakagami-m SNR density and logistic / Gumbel surrogates -/

/-- Instantaneous SNR probability density under Nakagami-`m` block fading with shape `m` and
average SNR `γBar`: a gamma density with shape `m` and rate `m / γBar`. -/
def nakagamiSnrPDF (m γBar γ : ℝ) : ℝ :=
  ProbabilityTheory.gammaPDFReal m (m / γBar) γ

/-- Unfolding lemma for `nakagamiSnrPDF`. -/
theorem nakagamiSnrPDF_def (m γBar γ : ℝ) :
    nakagamiSnrPDF m γBar γ = ProbabilityTheory.gammaPDFReal m (m / γBar) γ := by
  rfl

/-- Closed-form algebraic expression for `nakagamiSnrPDF` on `γ > 0` for `m > 0` and `γBar > 0`:
`(m^m * γ^(m - 1)) / (γBar^m * Γ(m)) * exp(-(m * γ / γBar))`. -/
theorem nakagamiSnrPDF_of_pos {m γBar γ : ℝ} (hm : 0 < m) (hγBar : 0 < γBar) (hγ : 0 < γ) :
    nakagamiSnrPDF m γBar γ =
      m ^ m * γ ^ (m - 1) / (γBar ^ m * Real.Gamma m) * Real.exp (-(m * γ / γBar)) := by
  rw [nakagamiSnrPDF_def, ProbabilityTheory.gammaPDFReal, ite_eq_left hγ.le,
    Real.div_rpow hm.le hγBar.le, div_mul_eq_mul_div m γBar γ]
  ring

/-- The Nakagami-`m` SNR density is everywhere nonnegative for `m > 0` and `γBar > 0`. -/
theorem nakagamiSnrPDF_nonneg {m γBar : ℝ} (hm : 0 < m) (hγBar : 0 < γBar) (γ : ℝ) :
    0 ≤ nakagamiSnrPDF m γBar γ :=
  ProbabilityTheory.gammaPDFReal_nonneg hm (div_pos hm hγBar) γ

/-- The Nakagami-`m` SNR density is Lebesgue integrable over `ℝ`. -/
theorem integrable_nakagamiSnrPDF {m γBar : ℝ} (hm : 0 < m) (hγBar : 0 < γBar) :
    Integrable (nakagamiSnrPDF m γBar) :=
  TauCeti.Probability.integrable_gammaPDFReal hm (div_pos hm hγBar)

/-- Logistic conditional PER surrogate `1 / (1 + exp((γ - a) / b))`. -/
def condPerLogistic (a b γ : ℝ) : ℝ :=
  (1 + Real.exp ((γ - a) / b))⁻¹

/-- Unfolding lemma for `condPerLogistic`. -/
theorem condPerLogistic_def (a b γ : ℝ) :
    condPerLogistic a b γ = (1 + Real.exp ((γ - a) / b))⁻¹ := by
  rfl

/-- Complementary sigmoid representation of `condPerLogistic`. -/
theorem condPerLogistic_eq_one_sub_sigmoid (a b γ : ℝ) :
    condPerLogistic a b γ = 1 - Real.sigmoid ((γ - a) / b) := by
  rw [condPerLogistic_def, Real.sigmoid_def, Real.exp_neg]
  have hpos : 0 < Real.exp ((γ - a) / b) := Real.exp_pos _
  field_simp
  ring

/-- Complementary ratio form `z / (1 + z)` with `z = exp(-((γ - a) / b))`. -/
theorem condPerLogistic_eq_z_div_one_add (a b γ : ℝ) :
    condPerLogistic a b γ =
      Real.exp (-((γ - a) / b)) / (1 + Real.exp (-((γ - a) / b))) := by
  rw [condPerLogistic_def, Real.exp_neg]
  have hpos : 0 < Real.exp ((γ - a) / b) := Real.exp_pos _
  field_simp
  ring

/-- Equivalence between `condPerLogistic` and the hyperbolic-tangent sigmoid
`(1 - tanh((γ - a) / (2 * b))) / 2`. -/
theorem condPerLogistic_eq_half_one_sub_tanh (a b γ : ℝ) :
    condPerLogistic a b γ = (1 - Real.tanh ((γ - a) / (2 * b))) / 2 := by
  rw [condPerLogistic_def, Real.tanh_eq]
  set u : ℝ := (γ - a) / (2 * b)
  have hu2 : (γ - a) / b = 2 * u := by
    dsimp only [u]
    ring
  have hexp2 : Real.exp (2 * u) = Real.exp u / Real.exp (-u) := by
    rw [Real.exp_neg, div_inv_eq_mul, ← Real.exp_add]
    ring_nf
  have hpos1 : 0 < Real.exp u := Real.exp_pos u
  have hpos2 : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have hsum : Real.exp u + Real.exp (-u) ≠ 0 := (add_pos hpos1 hpos2).ne'
  rw [hu2, hexp2]
  field_simp
  ring

/-- `condPerLogistic a b γ` equals the upper-tail survival probability
`1 - cdf (logisticMeasure a b) γ` for positive scale `b > 0`. -/
theorem condPerLogistic_eq_one_sub_cdf {b : ℝ} (hb : 0 < b) (a γ : ℝ) :
    condPerLogistic a b γ = 1 - cdf (TauCeti.Probability.logisticMeasure a b) γ := by
  rw [condPerLogistic_eq_one_sub_sigmoid, TauCeti.Probability.cdf_logisticMeasure_eq hb a γ]

/-- At the waterfall center `γ = a`, the logistic conditional PER equals `1 / 2`. -/
@[simp]
theorem condPerLogistic_self (a b : ℝ) : condPerLogistic a b a = 1 / 2 := by
  simp [condPerLogistic_def]
  norm_num

/-- `condPerLogistic` is strictly positive everywhere. -/
theorem condPerLogistic_pos (a b γ : ℝ) : 0 < condPerLogistic a b γ := by
  rw [condPerLogistic_def]
  positivity

/-- `condPerLogistic` is strictly less than `1` everywhere. -/
theorem condPerLogistic_lt_one (a b γ : ℝ) : condPerLogistic a b γ < 1 := by
  rw [condPerLogistic_def]
  exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos ((γ - a) / b)])

/-- `condPerLogistic` is continuous on `ℝ`. -/
theorem continuous_condPerLogistic (a b : ℝ) : Continuous (condPerLogistic a b) := by
  rw [show condPerLogistic a b = fun γ : ℝ ↦ (1 + Real.exp ((γ - a) / b))⁻¹ from
    funext (condPerLogistic_def a b)]
  exact Continuous.inv₀ (by fun_prop) fun x ↦ by positivity

/-- `condPerLogistic` is strictly decreasing in `γ` for `b > 0`. -/
theorem strictAnti_condPerLogistic {b : ℝ} (hb : 0 < b) (a : ℝ) :
    StrictAnti (condPerLogistic a b) := by
  intro x y hxy
  rw [condPerLogistic_def, condPerLogistic_def]
  exact inv_strictAnti₀ (by positivity) (by gcongr)

/-- Derivative of `γ ↦ condPerLogistic a b γ` for `b > 0`. -/
theorem hasDerivAt_condPerLogistic {b : ℝ} (hb : 0 < b) (a γ : ℝ) :
    HasDerivAt (condPerLogistic a b)
      (-Real.exp ((γ - a) / b) / (b * (1 + Real.exp ((γ - a) / b)) ^ 2)) γ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t - a) / b) b⁻¹ γ := by
    simpa using ((hasDerivAt_id γ).sub_const a).div_const b
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp ((t - a) / b))
      (Real.exp ((γ - a) / b) * b⁻¹) γ :=
    (h1.exp).const_add 1
  have hpos : 1 + Real.exp ((γ - a) / b) ≠ 0 := by positivity
  refine ((h2.inv hpos).congr_of_eventuallyEq (Eventually.of_forall fun t ↦
    (condPerLogistic_def a b t).symm)).congr_deriv ?_
  field_simp

/-- Slope of `condPerLogistic a b` at its center `γ = a` equals `-(4 * b)⁻¹` for `b > 0`. -/
@[simp]
theorem deriv_condPerLogistic_self {b : ℝ} (hb : 0 < b) (a : ℝ) :
    deriv (condPerLogistic a b) a = -(4 * b)⁻¹ := by
  rw [(hasDerivAt_condPerLogistic hb a a).deriv]
  simp only [sub_self, zero_div, Real.exp_zero]
  field_simp
  norm_num

/-- For fixed `a : ℝ` and `b > 0`, `condPerLogistic a b γ → 0` as `γ → +∞`. -/
theorem tendsto_condPerLogistic_atTop {b : ℝ} (hb : 0 < b) (a : ℝ) :
    Tendsto (condPerLogistic a b) atTop (𝓝 0) := by
  rw [show condPerLogistic a b = fun γ : ℝ ↦ (1 + Real.exp ((γ - a) / b))⁻¹ from
    funext (condPerLogistic_def a b)]
  have hlin : Tendsto (fun γ : ℝ ↦ (γ - a) / b) atTop atTop :=
    (tendsto_id.atTop_add (tendsto_const_nhds (x := -a))).atTop_div_const hb
  have hsum : Tendsto (fun γ : ℝ ↦ 1 + Real.exp ((γ - a) / b)) atTop atTop :=
    tendsto_const_nhds.add_atTop (Real.tendsto_exp_atTop.comp hlin)
  exact tendsto_inv_atTop_zero.comp hsum

/-- As the scale `b → 0⁺`, `condPerLogistic a b γ` converges to the outage indicator
`1` for `γ < a` and `0` for `γ > a`. -/
theorem tendsto_condPerLogistic_nhdsGT_zero_scale {a γ : ℝ} (hne : γ ≠ a) :
    Tendsto (fun b : ℝ ↦ condPerLogistic a b γ) (𝓝[>] (0 : ℝ))
      (𝓝 (if γ < a then 1 else 0)) := by
  rw [show (fun b : ℝ ↦ condPerLogistic a b γ) =
      fun b : ℝ ↦ (1 + Real.exp ((γ - a) / b))⁻¹ from funext fun b ↦ condPerLogistic_def a b γ]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [ite_eq_left hlt]
    have harg : Tendsto (fun b : ℝ ↦ (γ - a) / b) (𝓝[>] (0 : ℝ)) atBot := by
      have h1 : Tendsto (fun b : ℝ ↦ b⁻¹ * (γ - a)) (𝓝[>] (0 : ℝ)) atBot :=
        Tendsto.atTop_mul_const_of_neg (by linarith : γ - a < 0) tendsto_inv_nhdsGT_zero
      simpa [div_eq_mul_inv, mul_comm] using h1
    have hsum : Tendsto (fun b : ℝ ↦ 1 + Real.exp ((γ - a) / b)) (𝓝[>] (0 : ℝ)) (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp harg)
    simpa using hsum.inv₀ (by norm_num)
  · rw [ite_eq_right (not_lt.mpr hgt.le)]
    have harg : Tendsto (fun b : ℝ ↦ (γ - a) / b) (𝓝[>] (0 : ℝ)) atTop := by
      have h1 : Tendsto (fun b : ℝ ↦ b⁻¹ * (γ - a)) (𝓝[>] (0 : ℝ)) atTop :=
        Tendsto.atTop_mul_const (by linarith : 0 < γ - a) tendsto_inv_nhdsGT_zero
      simpa [div_eq_mul_inv, mul_comm] using h1
    have hsum : Tendsto (fun b : ℝ ↦ 1 + Real.exp ((γ - a) / b)) (𝓝[>] (0 : ℝ)) atTop :=
      tendsto_const_nhds.add_atTop (Real.tendsto_exp_atTop.comp harg)
    exact tendsto_inv_atTop_zero.comp hsum

/-- Gumbel conditional PER surrogate `1 - exp(-exp(-(γ - a_g) / b_g))`. -/
def condPerGumbel (ag bg γ : ℝ) : ℝ :=
  1 - Real.exp (-Real.exp (-((γ - ag) / bg)))

/-- Unfolding lemma for `condPerGumbel`. -/
theorem condPerGumbel_def (ag bg γ : ℝ) :
    condPerGumbel ag bg γ = 1 - Real.exp (-Real.exp (-((γ - ag) / bg))) := by
  rfl

/-- `condPerGumbel ag bg γ` equals the upper-tail survival probability
`1 - cdf (gumbelMeasure ag bg) γ` for positive scale `bg > 0`. -/
theorem condPerGumbel_eq_one_sub_cdf {bg : ℝ} (hbg : 0 < bg) (ag γ : ℝ) :
    condPerGumbel ag bg γ = 1 - cdf (TauCeti.Probability.gumbelMeasure ag bg) γ := by
  rw [condPerGumbel_def, TauCeti.Probability.cdf_gumbelMeasure_eq hbg ag γ]

/-- `condPerGumbel` is strictly positive everywhere. -/
theorem condPerGumbel_pos (ag bg γ : ℝ) : 0 < condPerGumbel ag bg γ := by
  rw [condPerGumbel_def, sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
  exact Real.exp_pos _

/-- `condPerGumbel` is strictly less than `1` everywhere. -/
theorem condPerGumbel_lt_one (ag bg γ : ℝ) : condPerGumbel ag bg γ < 1 := by
  rw [condPerGumbel_def, sub_lt_self_iff]
  exact Real.exp_pos _

/-- Derivative of `γ ↦ condPerGumbel ag bg γ`. -/
theorem hasDerivAt_condPerGumbel (ag bg γ : ℝ) :
    HasDerivAt (condPerGumbel ag bg)
      (-(bg⁻¹ * Real.exp (-((γ - ag) / bg)) *
        Real.exp (-Real.exp (-((γ - ag) / bg))))) γ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (t - ag) / bg) bg⁻¹ γ := by
    simpa using ((hasDerivAt_id γ).sub_const ag).div_const bg
  have h1 : HasDerivAt (fun t : ℝ ↦ -((t - ag) / bg)) (-bg⁻¹) γ :=
    hlin.neg
  have h2 : HasDerivAt (fun t : ℝ ↦ -Real.exp (-((t - ag) / bg)))
      (-(Real.exp (-((γ - ag) / bg)) * (-bg⁻¹))) γ :=
    (h1.exp).neg
  refine (((h2.exp).const_sub 1).congr_of_eventuallyEq (Eventually.of_forall fun t ↦
    (condPerGumbel_def ag bg t).symm)).congr_deriv ?_
  ring

/-! ### Average packet error rate over Nakagami-m fading -/

/-- Average packet error rate `P̄_e(γBar) = ∫ γ in Ioi 0, P_e(γ) * p(γ; γBar) dγ`
over Nakagami-`m` block fading. -/
def avgPer (pe : ℝ → ℝ) (m γBar : ℝ) : ℝ :=
  ∫ γ in Ioi (0 : ℝ), pe γ * nakagamiSnrPDF m γBar γ

/-- Unfolding lemma for `avgPer`. -/
theorem avgPer_def (pe : ℝ → ℝ) (m γBar : ℝ) :
    avgPer pe m γBar = ∫ γ in Ioi (0 : ℝ), pe γ * nakagamiSnrPDF m γBar γ := by
  rfl

/-- Equivalence between `avgPer pe m γBar` and the full-line expectation against the Gamma SNR
measure `gammaMeasure m (m / γBar)`. -/
theorem avgPer_eq_integral_gammaMeasure {m γBar : ℝ} (hm : 0 < m) (hγBar : 0 < γBar)
    (pe : ℝ → ℝ) :
    avgPer pe m γBar = ∫ γ, pe γ ∂(gammaMeasure m (m / γBar)) := by
  have hr : 0 < m / γBar := div_pos hm hγBar
  rw [avgPer_def, TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hm hr pe]
  refine setIntegral_congr_fun measurableSet_Ioi fun γ hγ ↦ ?_
  rw [nakagamiSnrPDF_def, ProbabilityTheory.gammaPDFReal, ite_eq_left hγ.le, smul_eq_mul,
    mul_comm]

/-- Rescaling identity to unit average SNR (`γBar = 1`):
`avgPer pe m γBar = avgPer (fun u ↦ pe (γBar * u)) m 1`. -/
theorem avgPer_eq_avgPer_unit_snr {m γBar : ℝ} (hm : 0 < m) (hγBar : 0 < γBar)
    {pe : ℝ → ℝ} (hpe : Measurable pe) :
    avgPer pe m γBar = avgPer (fun u : ℝ ↦ pe (γBar * u)) m 1 := by
  rw [avgPer_eq_integral_gammaMeasure hm hγBar, avgPer_eq_integral_gammaMeasure hm one_pos,
    div_one, ← TauCeti.Probability.gammaMeasure_map_const_mul (a := m) (r := m) hγBar,
    integral_map (by fun_prop) hpe.aestronglyMeasurable]

/-- The Nakagami-`m` SNR density integrates to `1` over `(0, ∞)`. -/
theorem integral_Ioi_nakagamiSnrPDF {m γBar : ℝ} (hm : 0 < m) (hγBar : 0 < γBar) :
    ∫ γ in Ioi (0 : ℝ), nakagamiSnrPDF m γBar γ = 1 := by
  have hr : 0 < m / γBar := div_pos hm hγBar
  have hp : IsProbabilityMeasure (gammaMeasure m (m / γBar)) :=
    isProbabilityMeasure_gammaMeasure hm hr
  have h := avgPer_eq_integral_gammaMeasure hm hγBar (fun _ ↦ (1 : ℝ))
  simp only [avgPer_def, one_mul, integral_const, Measure.real_def, measure_univ,
    ENNReal.toReal_one, smul_eq_mul, mul_one] at h
  exact h

/-- Equivalence between `avgPer pe m γBar` and the expectation of `h ↦ pe (h ^ 2)` over the
Nakagami-`m` fading envelope measure `nakagamiMeasure m γBar`. -/
theorem avgPer_eq_integral_nakagamiMeasure {m γBar : ℝ} (hm : 0 < m) (hγBar : 0 < γBar)
    {pe : ℝ → ℝ} (hpe : Measurable pe) :
    avgPer pe m γBar = ∫ h, pe (h ^ 2) ∂(TauCeti.Probability.nakagamiMeasure m γBar) := by
  rw [avgPer_eq_integral_gammaMeasure hm hγBar,
    ← TauCeti.Probability.nakagamiMeasure_map_sq hm hγBar,
    integral_map (by fun_prop) hpe.aestronglyMeasurable]

/-- If a conditional PER function `pe` is nonnegative on `(0, ∞)`, then its Nakagami-`m` average
`avgPer pe m γBar` is nonnegative. -/
theorem avgPer_nonneg {m γBar : ℝ} (hm : 0 < m) (hγBar : 0 < γBar) {pe : ℝ → ℝ}
    (hpe : ∀ γ ∈ Ioi (0 : ℝ), 0 ≤ pe γ) :
    0 ≤ avgPer pe m γBar := by
  rw [avgPer_def]
  exact setIntegral_nonneg measurableSet_Ioi fun γ hγ ↦
    mul_nonneg (hpe γ hγ) (nakagamiSnrPDF_nonneg hm hγBar γ)

/-- Any measurable conditional PER bounded on `(0, ∞)` is integrable against `nakagamiSnrPDF`. -/
theorem integrableOn_mul_nakagamiSnrPDF_of_bdd {m γBar M : ℝ} (hm : 0 < m) (hγBar : 0 < γBar)
    {pe : ℝ → ℝ} (hmeas : AEStronglyMeasurable pe (volume.restrict (Ioi (0 : ℝ))))
    (hbdd : ∀ᵐ γ ∂volume.restrict (Ioi (0 : ℝ)), ‖pe γ‖ ≤ M) :
    IntegrableOn (fun γ ↦ pe γ * nakagamiSnrPDF m γBar γ) (Ioi (0 : ℝ)) := by
  refine ((integrable_nakagamiSnrPDF hm hγBar).integrableOn.const_mul M).mono'
    (hmeas.mul (ProbabilityTheory.measurable_gammaPDFReal m (m / γBar)).aestronglyMeasurable) ?_
  filter_upwards [hbdd] with γ hγ
  rw [norm_mul, Real.norm_of_nonneg (nakagamiSnrPDF_nonneg hm hγBar γ)]
  exact mul_le_mul_of_nonneg_right hγ (nakagamiSnrPDF_nonneg hm hγBar γ)

/-- If a measurable conditional PER function `pe` satisfies `0 ≤ pe γ ≤ 1` on `(0, ∞)`, then its
Nakagami-`m` average satisfies `avgPer pe m γBar ≤ 1`. -/
theorem avgPer_le_one {m γBar : ℝ} (hm : 0 < m) (hγBar : 0 < γBar) {pe : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable pe (volume.restrict (Ioi (0 : ℝ))))
    (hpe_nonneg : ∀ γ ∈ Ioi (0 : ℝ), 0 ≤ pe γ)
    (hpe_le : ∀ γ ∈ Ioi (0 : ℝ), pe γ ≤ 1) :
    avgPer pe m γBar ≤ 1 := by
  rw [avgPer_def, ← integral_Ioi_nakagamiSnrPDF hm hγBar]
  have hint : IntegrableOn (fun γ ↦ pe γ * nakagamiSnrPDF m γBar γ) (Ioi (0 : ℝ)) := by
    refine integrableOn_mul_nakagamiSnrPDF_of_bdd (M := 1) hm hγBar hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ hγ
    rw [Real.norm_of_nonneg (hpe_nonneg γ hγ)]
    exact hpe_le γ hγ
  exact setIntegral_mono_on hint (integrable_nakagamiSnrPDF hm hγBar).integrableOn
    measurableSet_Ioi fun γ hγ ↦
      mul_le_of_le_one_left (nakagamiSnrPDF_nonneg hm hγBar γ) (hpe_le γ hγ)

end Papers.arxiv_2608_21564
