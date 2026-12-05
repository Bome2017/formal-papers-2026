module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingze Ding, Zijian Zhou, Bingli Jiao, Rui
   Zhang, "Two-Timescale Antenna Positioning for Pinching-Antenna System Based on Statistical
   Channel Information", arXiv:2610.30670 (v1), https://arxiv.org/abs/2610.30670, DOI:
   https://doi.org/10.1109/TCOMM.2026.3745140. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30670.StatisticalChannel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-User Ergodic Rate vs. Ergodic Channel Gain Counterexamples (Eq. 14)

Proves two general counterexamples demonstrating that Section III Eq. (14) (`\label{max2}`), which
replaces the outer expectation of `log₂(1 + P * max_x ‖h(x)‖₂² / σ²)` in Problem (12) with
`max_{x^∘} E[max_x ‖h(x)‖₂²]` in Problem (14), fails outside the deterministic one-path
(`L_n = 1`) regime under standard Lean axioms:

1. `exists_eq14_strict_jensen_counterexample`: on a valid `N = 1, K = 1, L = 2, D = 0` PASS
   configuration, strict concavity of `log₂(1 + ·)` yields both pointwise strict Jensen
   inequality at `singleUserLargeOpt g` and the strict global gap
   `problem12Opt p g P σsq < Real.logb 2 (1 + P * problem14Opt p g / σsq)`.
2. `exists_eq14_argmax_reversal_counterexample`: on a valid `N = 2, K = 1, L = 2, D = 0` PASS
   configuration, there exist `x₁, x₂ ∈ feasibleLargeX g` satisfying
   `ergodicSingleUserMaxGain ... x₂ < ergodicSingleUserMaxGain ... x₁` yet
   `ergodicMaxMinRate ... x₁ < ergodicMaxMinRate ... x₂`, showing Problems (12) and (14) are
   non-equivalent optimization problems even when small-scale movement is absent (`D_n = 0`).

(For the Eq. (15) counterexample to `singleUserLargeOpt` when `D_n > 0` and `2 ≤ L_n`, see
`SingleUserLargeOptCounterexample`.)

## Source correspondence

Corresponds to `PASS_two_timescale.tex` (`arXiv:2610.30670v1`),
Section II Eq. (12) (`\label{max1}`) and Section III Eq. (14) (`\label{max2}`).

## Formalization notes

Documents and proves `exists_eq14_strict_jensen_counterexample` and
`exists_eq14_argmax_reversal_counterexample` showing that Eq. (14) does not agree with
Problem (12) in multi-path (`2 ≤ L_{k,n}`) Rician fading.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_30670

open Real Complex MeasureTheory ProbabilityTheory Matrix

/-! ### 1. Shared Analytic and Gaussian Tail Bounds -/

private lemma log_two_lt_seven_tenths : Real.log 2 < 7 / 10 := by
  have hexp : (2 : ℝ) ^ (10 : ℕ) < Real.exp 7 := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have h2 : (2 : ℝ) ^ (10 : ℕ) < (2.7 : ℝ) ^ (7 : ℕ) := by norm_num
    have h3 : (2.7 : ℝ) ^ (7 : ℕ) < (Real.exp 1) ^ (7 : ℕ) :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    simpa [← Real.exp_nat_mul] using h2.trans h3
  have hlog := Real.log_lt_log (by positivity) hexp
  rw [Real.log_pow, Real.log_exp] at hlog
  norm_num at hlog
  linarith only [hlog]

private lemma log_one_add_le_tangent {t t₀ : ℝ} (ht : 0 ≤ t) (ht₀ : 0 ≤ t₀) :
    Real.log (1 + t) ≤ Real.log (1 + t₀) + (t - t₀) / (1 + t₀) := by
  have h1 : 0 < 1 + t₀ := by linarith only [ht₀]
  have h2 : 0 < (1 + t) / (1 + t₀) := div_pos (by linarith only [ht]) h1
  have hlog := Real.log_le_sub_one_of_pos h2
  rw [Real.log_div (by linarith only [ht]) h1.ne'] at hlog
  have heq : (1 + t) / (1 + t₀) - 1 = (t - t₀) / (1 + t₀) := by field_simp [h1.ne']; ring
  linarith only [hlog, heq]

private lemma log_one_sub_le_neg_sub_half_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log (1 - u) ≤ -u - u ^ 2 / 2 := by
  let h : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t + t ^ 2 / 2
  have hcont : ContinuousOn h (Set.Icc 0 u) := by
    refine (((ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun t ht ↦ ?_).add
      continuousOn_id).add ((continuousOn_id.pow 2).div_const 2))
    dsimp only [Pi.sub_apply, id_eq]
    linarith only [ht.2, hu1]
  have hderiv : ∀ t ∈ Set.Ioo 0 u, HasDerivAt h (-(t ^ 2 / (1 - t))) t := fun t ht ↦ by
    have ht1 : 1 - t ≠ 0 := by linarith only [ht.2, hu1]
    have hd1 : HasDerivAt (fun s ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
    have hdlog := hd1.log ht1
    have hdsum := (hdlog.add (hasDerivAt_id t)).add (((hasDerivAt_pow 2 t).div_const 2))
    refine hdsum.congr_deriv ?_
    field_simp [ht1]
    ring
  have hdiff : DifferentiableOn ℝ h (interior (Set.Icc 0 u)) := fun t ht ↦ by
    rw [interior_Icc] at ht
    exact (hderiv t ht).differentiableAt.differentiableWithinAt
  have hnonpos : ∀ t ∈ interior (Set.Icc 0 u), deriv h t ≤ 0 := fun t ht ↦ by
    rw [interior_Icc] at ht
    rw [(hderiv t ht).deriv]
    have hpos : 0 < 1 - t := by linarith only [ht.2, hu1]
    have hsq : 0 ≤ t ^ 2 := sq_nonneg t
    linarith only [div_nonneg hsq hpos.le]
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 u) hcont hdiff hnonpos
  have hle := hanti (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
  dsimp only [h] at hle
  have h0 : Real.log (1 - 0) + 0 + 0 ^ 2 / 2 = 0 := by simp
  linarith only [hle, h0]

private lemma gaussianReal_Icc_quarter_ge {v : NNReal} (hv_lo : 1 / 4 ≤ (v : ℝ))
    (hv_hi : (v : ℝ) ≤ 1 / 2) :
    ENNReal.ofReal (7 / 32) ≤ gaussianReal 0 v (Set.Icc (-1 / 4) (1 / 4)) := by
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv_lo; norm_num at hv_lo
  rw [gaussianReal_apply_eq_integral 0 hv_ne (Set.Icc (-1 / 4) (1 / 4))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hs_meas : MeasurableSet (Set.Icc (-1 / 4 : ℝ) (1 / 4)) := measurableSet_Icc
  have hint_c : IntegrableOn (fun _ : ℝ ↦ (7 / 16 : ℝ)) (Set.Icc (-1 / 4) (1 / 4)) volume :=
    integrableOn_const (by simp)
  have hint_pdf : IntegrableOn (gaussianPDFReal 0 v) (Set.Icc (-1 / 4) (1 / 4)) volume :=
    (integrable_gaussianPDFReal 0 v).integrableOn
  have hpt : ∀ x ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4), (7 / 16 : ℝ) ≤ gaussianPDFReal 0 v x := by
    intro x hx
    rw [gaussianPDFReal_def]
    have hpi : 2 * Real.pi * (v : ℝ) ≤ 4 := by
      calc 2 * Real.pi * (v : ℝ) ≤ 2 * 4 * (1 / 2) := by
            gcongr; exact Real.pi_lt_four.le
        _ = 4 := by norm_num
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * (v : ℝ)) := by
      have := Real.pi_pos; have hv_pos : (0 : ℝ) < v := by linarith only [hv_lo]
      positivity
    have hsqrt_le : Real.sqrt (2 * Real.pi * (v : ℝ)) ≤ 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hpi]⟩
    have hinv_ge : (1 / 2 : ℝ) ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
      have := one_div_le_one_div_of_le hsqrt_pos hsqrt_le
      simpa [one_div] using this
    have hx_sq : x ^ 2 ≤ 1 / 16 := by nlinarith only [hx.1, hx.2]
    have hden_ge : (1 / 2 : ℝ) ≤ 2 * (v : ℝ) := by linarith only [hv_lo]
    have harg_ge : -(1 / 8 : ℝ) ≤ -(x - 0) ^ 2 / (2 * (v : ℝ)) := by
      have h1 : x ^ 2 / (2 * (v : ℝ)) ≤ (1 / 16) / (1 / 2) :=
        div_le_div₀ (by norm_num) hx_sq (by norm_num) hden_ge
      rw [sub_zero, neg_div]
      linarith only [h1]
    have hexp_ge : (7 / 8 : ℝ) ≤ Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ))) :=
      (by linarith only [Real.add_one_le_exp (-(1 / 8 : ℝ))] :
        (7 / 8 : ℝ) ≤ Real.exp (-1 / 8)).trans (Real.exp_le_exp.mpr (by linarith only [harg_ge]))
    have hmul := mul_le_mul hinv_ge hexp_ge (by norm_num) (by positivity)
    linarith only [hmul]
  have hint_mono := setIntegral_mono_on hint_c hint_pdf hs_meas hpt
  have hconst_val : ∫ _ in Set.Icc (-1 / 4 : ℝ) (1 / 4), (7 / 16 : ℝ) = (7 / 32 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal]
    · norm_num
    · norm_num
  linarith only [hint_mono, hconst_val]

private lemma sum_eq_two {M : Type*} [AddCommMonoid M] {L : ℕ} (hL : L = 2)
    {l₀ l₁ : Fin L} (hl₀ : l₀.val = 0) (hl₁ : l₁.val = 1) (f : Fin L → M) :
    (∑ l : Fin L, f l) = f l₀ + f l₁ := by
  subst hL
  rw [show l₀ = 0 from Fin.ext hl₀, show l₁ = 1 from Fin.ext hl₁, Fin.sum_univ_two]

/-! ### 2. Eq. (14) Strict Jensen Counterexample (`N = 1, K = 1, L = 2, D = 0`) -/

private def eq14JGeom : PassGeometry 1 1 where
  sx := 100
  sy := 10
  height := 1
  yCoord := ![0]
  smallLength := ![0]
  userPos := ![WithLp.toLp 2 ![50, 0, 0]]

private theorem eq14JGeom_isValid : eq14JGeom.IsValid := by
  rw [PassGeometry.isValid_def, eq14JGeom]
  exact ⟨by norm_num, by norm_num, fun n ↦ by fin_cases n; norm_num,
    fun n ↦ by fin_cases n; norm_num, fun k ↦ by fin_cases k; simp; norm_num⟩

private def eq14JParams : ChannelParams 1 1 where
  wavelength := 1
  waveIndex := 7 / 5
  refGain := 1
  pathLossExp := 2
  powerScale := ![1]
  ricianFactor := fun _ _ ↦ 0
  numPaths := fun _ _ ↦ 2

private theorem eq14JParams_isValid : eq14JParams.IsValid := by
  rw [ChannelParams.isValid_def, eq14JParams]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    fun n ↦ by fin_cases n; norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num⟩

private lemma eq14J_dist_ge (x₀ : Fin 1 → ℝ) : 1 ≤ distToUser eq14JGeom x₀ 0 0 := by
  have hsq : 1 ≤ distToUser eq14JGeom x₀ 0 0 ^ 2 := by
    rw [distToUser_sq, eq14JGeom]
    have hy : (![0] : Fin 1 → ℝ) 0 = 0 := rfl
    have h0 : ((![WithLp.toLp 2 ![50, 0, 0]] : Fin 1 → EuclideanSpace ℝ (Fin 3)) 0) 0 = 50 := rfl
    have h1 : ((![WithLp.toLp 2 ![50, 0, 0]] : Fin 1 → EuclideanSpace ℝ (Fin 3)) 0) 1 = 0 := rfl
    have h2 : ((![WithLp.toLp 2 ![50, 0, 0]] : Fin 1 → EuclideanSpace ℝ (Fin 3)) 0) 2 = 0 := rfl
    dsimp only
    rw [hy, h0, h1, h2]
    linarith only [sq_nonneg (x₀ 0 - 50)]
  nlinarith only [hsq, distToUser_nonneg eq14JGeom x₀ 0 0]

private lemma eq14J_dist_le {x₀ : Fin 1 → ℝ} (hx₀ : x₀ ∈ feasibleLargeX eq14JGeom) :
    distToUser eq14JGeom x₀ 0 0 ≤ Real.sqrt 2501 := by
  have hx := (mem_feasibleLargeX_iff eq14JGeom x₀).mp hx₀ 0
  rw [mem_largeRegion_iff, eq14JGeom] at hx; dsimp only at hx
  have hy0 : (![0] : Fin 1 → ℝ) 0 = 0 := rfl
  rw [hy0] at hx
  have hsq : distToUser eq14JGeom x₀ 0 0 ^ 2 ≤ 2501 := by
    rw [distToUser_sq, eq14JGeom]
    have h0 : ((![WithLp.toLp 2 ![50, 0, 0]] : Fin 1 → EuclideanSpace ℝ (Fin 3)) 0) 0 = 50 := rfl
    have h1 : ((![WithLp.toLp 2 ![50, 0, 0]] : Fin 1 → EuclideanSpace ℝ (Fin 3)) 0) 1 = 0 := rfl
    have h2 : ((![WithLp.toLp 2 ![50, 0, 0]] : Fin 1 → EuclideanSpace ℝ (Fin 3)) 0) 2 = 0 := rfl
    dsimp only
    rw [hy0, h0, h1, h2]
    nlinarith only [hx.1, hx.2]
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by norm_num)]
  exact hsq

private lemma eq14J_halfVar_eq (x₀ : Fin 1 → ℝ) :
    (nlosHalfVar eq14JGeom eq14JParams x₀ 0 0 : ℝ) =
      distToUser eq14JGeom x₀ 0 0 ^ (-(2 : ℝ)) / 2 := by
  rw [nlosHalfVar_def, eq14JParams]; dsimp only
  rw [one_mul, zero_add, mul_one, show ((2 : ℕ) : ℝ) - 1 = 1 from by norm_num, mul_one,
    Real.coe_toNNReal]
  exact div_nonneg (Real.rpow_nonneg (distToUser_nonneg _ _ _ _) _) (by norm_num)

private lemma eq14J_gain_eq (x₀ : Fin 1 → ℝ) (ω : ricianSampleSpace eq14JParams.numPaths) :
    let l₁ : Fin (eq14JParams.numPaths 0 0) := ⟨1, by simp [eq14JParams]⟩
    let U := ((ricianChannelRV eq14JGeom eq14JParams x₀ ω).pathResp 0 0 l₁).re
    let V := ((ricianChannelRV eq14JGeom eq14JParams x₀ ω).pathResp 0 0 l₁).im
    instantSingleUserMaxGain eq14JParams eq14JGeom x₀ (ricianChannelRV eq14JGeom eq14JParams x₀ ω) =
      U ^ 2 + V ^ 2 := by
  intro l₁ U V
  let X := ricianChannelRV eq14JGeom eq14JParams x₀ ω
  have huniq : ∀ x : feasibleSmallX eq14JGeom x₀,
      (∑ n : Fin 1, ‖channelMatrix eq14JParams X x₀ x.1 n 0‖ ^ 2) = U ^ 2 + V ^ 2 := fun x ↦ by
    have hx_eq : x.1 0 = x₀ 0 := by
      have hm := (mem_smallRegion_iff eq14JGeom x₀ 0 (x.1 0)).mp
        ((mem_feasibleSmallX_iff eq14JGeom x₀ x.1).mp x.2 0)
      rw [show eq14JGeom.smallLength 0 = 0 from rfl, zero_div, sub_zero, add_zero] at hm
      exact le_antisymm hm.2 hm.1
    rw [Fin.sum_univ_one, channelMatrix_apply, userChannel_apply, hx_eq, norm_mul, mul_pow,
      norm_waveguideResp, show eq14JParams.powerScale 0 = 1 from rfl, abs_one, one_pow, one_mul]
    let l₀ : Fin (eq14JParams.numPaths 0 0) := ⟨0, by simp [eq14JParams]⟩
    rw [sum_eq_two (show eq14JParams.numPaths 0 0 = 2 from rfl) (l₀ := l₀) (l₁ := l₁) rfl rfl]
    rw [show phaseVec eq14JParams X x₀ 0 0 (x₀ 0) l₀ = 1 from by rw [phaseVec_apply]; simp,
      show phaseVec eq14JParams X x₀ 0 0 (x₀ 0) l₁ = 1 from by rw [phaseVec_apply]; simp,
      mul_one, mul_one]
    have hlos0 : X.pathResp 0 0 l₀ = 0 := by
      rw [show X.pathResp 0 0 l₀ = losPathResp eq14JGeom eq14JParams x₀ 0 0 from
        ricianChannelRV_pathResp_zero _ _ _ _ _ _ _, losPathResp_def,
        show eq14JParams.ricianFactor 0 0 = 0 from rfl]
      simp
    rw [hlos0, star_zero, zero_add, norm_star, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [instantSingleUserMaxGain_def]
  have : Nonempty (feasibleSmallX eq14JGeom x₀) :=
    (feasibleSmallX_nonempty eq14JGeom_isValid x₀).to_subtype
  have hconst : (fun x : feasibleSmallX eq14JGeom x₀ ↦
      ∑ n : Fin 1, ‖channelMatrix eq14JParams X x₀ x.1 n 0‖ ^ 2) = fun _ ↦ U ^ 2 + V ^ 2 :=
    funext huniq
  dsimp only [X] at hconst
  rw [hconst]; exact ciSup_const

private lemma eq14J_rate_le_uniform (x₀ : Fin 1 → ℝ) (_hx₀ : x₀ ∈ feasibleLargeX eq14JGeom) :
    ergodicMaxMinRate (ricianMeasure eq14JGeom eq14JParams x₀) eq14JParams eq14JGeom x₀
      (ricianChannelRV eq14JGeom eq14JParams x₀) 1 1 ≤ 1 - (49 / 32768) / Real.log 2 := by
  let μ := ricianMeasure eq14JGeom eq14JParams x₀
  let X := ricianChannelRV eq14JGeom eq14JParams x₀
  let M := fun ω ↦ instantSingleUserMaxGain eq14JParams eq14JGeom x₀ (X ω)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [ergodicMaxMinRate_singleUser_eq μ eq14JParams eq14JGeom eq14JGeom_isValid x₀ X zero_le_one
    one_pos]
  simp_rw [one_mul, div_one, Real.logb]
  rw [integral_div]
  refine div_le_iff₀ hlog2_pos |>.mpr ?_
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hlog2_pos.ne']
  have hm_eq : ∫ ω, M ω ∂μ = distToUser eq14JGeom x₀ 0 0 ^ (-(2 : ℝ)) := by
    have h := ergodicSingleUserMaxGain_of_zeroSmallLength eq14JGeom_isValid eq14JParams_isValid x₀
      (fun n ↦ by fin_cases n; rfl) (fun n ↦ by fin_cases n; simp [eq14JParams])
      (fun n ↦ by rw [Fin.eq_zero n]; linarith only [eq14J_dist_ge x₀])
    rw [ergodicSingleUserMaxGain_def] at h
    rw [h, Fin.sum_univ_one, nlosAndLosBasePower_def,
      show eq14JParams.powerScale 0 = 1 from rfl, show eq14JParams.refGain = 1 from rfl,
      show eq14JParams.pathLossExp = 2 from rfl]
    ring
  set m : ℝ := distToUser eq14JGeom x₀ 0 0 ^ (-(2 : ℝ))
  have hm_le_one : m ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (eq14J_dist_ge x₀) (by norm_num)
  have hm_pos : 0 < m := Real.rpow_pos_of_pos (by linarith only [eq14J_dist_ge x₀]) _
  have hlog_int : Integrable (fun ω ↦ Real.log (1 + M ω)) μ := by
    have h := (integrable_logb_instantSingleUserMaxGain eq14JParams eq14JGeom eq14JGeom_isValid x₀
      (P := 1) (σsq := 1) zero_le_one one_pos).mul_const (Real.log 2)
    simpa [Real.logb, one_mul, div_one, div_mul_cancel₀ _ hlog2_pos.ne'] using h
  have hM_int : Integrable M μ := integrable_instantSingleUserMaxGain eq14JParams eq14JGeom
    eq14JGeom_isValid x₀
  rcases le_or_gt m (1 / 2) with hm_half | hm_gt_half
  · have hpt : ∀ ω, Real.log (1 + M ω) ≤ Real.log (3 / 2) + (M ω - 1 / 2) / (3 / 2) := fun ω ↦ by
      have hM_nn : 0 ≤ M ω := instantSingleUserMaxGain_nonneg _ _ eq14JGeom_isValid _ _
      have h1 := log_one_add_le_tangent hM_nn (by norm_num : (0 : ℝ) ≤ 1 / 2)
      norm_num at h1
      exact h1
    have hM_sub_int : Integrable (fun ω ↦ M ω - 1 / 2) μ := hM_int.sub (integrable_const _)
    have hM_div_int : Integrable (fun ω ↦ (M ω - 1 / 2) / (3 / 2)) μ := hM_sub_int.div_const _
    have hupper_int : Integrable (fun ω ↦ Real.log (3 / 2) + (M ω - 1 / 2) / (3 / 2)) μ :=
      (integrable_const _).add hM_div_int
    have hint := integral_mono hlog_int hupper_int hpt
    have hrhs : ∫ ω, Real.log (3 / 2) + (M ω - 1 / 2) / (3 / 2) ∂μ =
        Real.log (3 / 2) + (m - 1 / 2) / (3 / 2) := by
      rw [integral_add (integrable_const _) hM_div_int,
        integral_div, integral_sub hM_int (integrable_const _), integral_const, integral_const,
        Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, smul_eq_mul, one_mul, hm_eq]
    rw [hrhs] at hint
    have hslack : Real.log (3 / 2) ≤ Real.log 2 - 1 / 4 := by
      have hdiv : Real.log (3 / 2) - Real.log 2 = Real.log (3 / 4) := by
        rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
      have hlog34 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
      linarith only [hdiv, hlog34]
    have hm_sub : (m - 1 / 2) / (3 / 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
    linarith only [hint, hslack, hm_sub]
  · let l₁ : Fin (eq14JParams.numPaths 0 0) := ⟨1, by simp [eq14JParams]⟩
    let U : ricianSampleSpace eq14JParams.numPaths → ℝ := fun ω ↦ ((X ω).pathResp 0 0 l₁).re
    let V : ricianSampleSpace eq14JParams.numPaths → ℝ := fun ω ↦ ((X ω).pathResp 0 0 l₁).im
    let A : Set (ricianSampleSpace eq14JParams.numPaths) :=
      {ω | U ω ∈ Set.Icc (-1 / 4) (1 / 4) ∧ V ω ∈ Set.Icc (-1 / 4) (1 / 4)}
    have hLaw := ricianChannelRV_hasLaw eq14JGeom eq14JParams x₀
    have hU_meas : Measurable U := by
      have : U = fun ω ↦ ω (0, ⟨0, ⟨0, l₁⟩⟩) := funext fun ω ↦ by
        dsimp only [U, X]; rw [ricianChannelRV_pathResp_nlos _ _ _ _ _ _ (by decide)]
      rw [this]; exact measurable_pi_apply _
    have hV_meas : Measurable V := by
      have : V = fun ω ↦ ω (1, ⟨0, ⟨0, l₁⟩⟩) := funext fun ω ↦ by
        dsimp only [V, X]; rw [ricianChannelRV_pathResp_nlos _ _ _ _ _ _ (by decide)]
      rw [this]; exact measurable_pi_apply _
    have hAU_meas : MeasurableSet (U ⁻¹' Set.Icc (-1 / 4) (1 / 4)) :=
      measurableSet_Icc.preimage hU_meas
    have hAV_meas : MeasurableSet (V ⁻¹' Set.Icc (-1 / 4) (1 / 4)) :=
      measurableSet_Icc.preimage hV_meas
    have hA_meas : MeasurableSet A := hAU_meas.inter hAV_meas
    have hIndep := hLaw.nlosReImIndep 0 0 l₁ (by decide)
    have hA_prob : ENNReal.ofReal (49 / 1024) ≤ μ A := by
      change ENNReal.ofReal (49 / 1024) ≤ μ (U ⁻¹' Set.Icc (-1 / 4) (1 / 4) ∩
        V ⁻¹' Set.Icc (-1 / 4) (1 / 4))
      rw [hIndep.measure_inter_preimage_eq_mul _ _ measurableSet_Icc measurableSet_Icc]
      have hU_eq : μ (U ⁻¹' Set.Icc (-1 / 4) (1 / 4)) =
          gaussianReal 0 (nlosHalfVar eq14JGeom eq14JParams x₀ 0 0) (Set.Icc (-1 / 4) (1 / 4)) := by
        rw [← (hLaw.nlosReLaw 0 0 l₁ (by decide)).map_eq,
          Measure.map_apply hU_meas measurableSet_Icc]
      have hV_eq : μ (V ⁻¹' Set.Icc (-1 / 4) (1 / 4)) =
          gaussianReal 0 (nlosHalfVar eq14JGeom eq14JParams x₀ 0 0) (Set.Icc (-1 / 4) (1 / 4)) := by
        rw [← (hLaw.nlosImLaw 0 0 l₁ (by decide)).map_eq,
          Measure.map_apply hV_meas measurableSet_Icc]
      rw [hU_eq, hV_eq]
      have hv_eq := eq14J_halfVar_eq x₀
      have hv_lo : 1 / 4 ≤ (nlosHalfVar eq14JGeom eq14JParams x₀ 0 0 : ℝ) := by
        rw [hv_eq]; change 1 / 4 ≤ m / 2; linarith only [hm_gt_half]
      have hv_hi : (nlosHalfVar eq14JGeom eq14JParams x₀ 0 0 : ℝ) ≤ 1 / 2 := by
        rw [hv_eq]; change m / 2 ≤ 1 / 2; linarith only [hm_le_one]
      have hge := gaussianReal_Icc_quarter_ge (v := nlosHalfVar eq14JGeom eq14JParams x₀ 0 0)
        hv_lo hv_hi
      calc ENNReal.ofReal (49 / 1024)
          = ENNReal.ofReal (7 / 32) * ENNReal.ofReal (7 / 32) := by
            rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
        _ ≤ _ := mul_le_mul' hge hge
    have hA_real : (49 / 1024 : ℝ) ≤ μ.real A := by
      rw [Measure.real_def]
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ A)).mp hA_prob
    let u := (m - 1 / 8) / (1 + m)
    have hu0 : 0 ≤ u := div_nonneg (by linarith only [hm_gt_half]) (by linarith only [hm_pos])
    have hu1 : u < 1 := by
      rw [div_lt_one (by linarith only [hm_pos])]; linarith only [hm_pos]
    have hu_ge : (1 / 4 : ℝ) ≤ u := by
      dsimp only [u]; rw [le_div_iff₀ (by linarith only [hm_pos])]; linarith only [hm_gt_half]
    have hu_sq : (1 / 32 : ℝ) ≤ u ^ 2 / 2 := by nlinarith only [hu_ge]
    have hslack_u : (1 / 32 : ℝ) ≤ Real.log ((1 + m) / (9 / 8)) - (m - 1 / 8) / (1 + m) := by
      have h1mu : 1 - u = (9 / 8) / (1 + m) := by
        dsimp only [u]; field_simp [(by linarith only [hm_pos] : 1 + m ≠ 0)]; ring
      have hinv : (1 + m) / (9 / 8) = (1 - u)⁻¹ := by
        rw [h1mu]; field_simp [(by linarith only [hm_pos] : 1 + m ≠ 0)]
      have hlog_eq : Real.log ((1 + m) / (9 / 8)) = -Real.log (1 - u) := by
        rw [hinv, Real.log_inv]
      linarith only [log_one_sub_le_neg_sub_half_sq hu0 hu1, hlog_eq, hu_sq]
    have hpt : ∀ ω, Real.log (1 + M ω) ≤ Real.log (1 + m) + (M ω - m) / (1 + m) -
        Set.indicator A (fun _ ↦ (1 / 32 : ℝ)) ω := fun ω ↦ by
      have hM_nn : 0 ≤ M ω := instantSingleUserMaxGain_nonneg _ _ eq14JGeom_isValid _ _
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω]
        have hM_eq := eq14J_gain_eq x₀ ω
        dsimp only at hM_eq
        have hU_sq : U ω ^ 2 ≤ 1 / 16 := by nlinarith only [hω.1.1, hω.1.2]
        have hV_sq : V ω ^ 2 ≤ 1 / 16 := by nlinarith only [hω.2.1, hω.2.2]
        have hM_le : M ω ≤ 1 / 8 := by dsimp only [M]; rw [hM_eq]; linarith only [hU_sq, hV_sq]
        have htan98 := log_one_add_le_tangent hM_nn (by norm_num : (0 : ℝ) ≤ 1 / 8)
        rw [show (1 : ℝ) + 1 / 8 = 9 / 8 by norm_num] at htan98
        have hslope_le : (M ω - 1 / 8) / (9 / 8) ≤ (M ω - 1 / 8) / (1 + m) := by
          have hsub_nonpos : M ω - 1 / 8 ≤ 0 := by linarith only [hM_le]
          have hdiv_le : (1 + m)⁻¹ ≤ (9 / 8 : ℝ)⁻¹ :=
            inv_anti₀ (by norm_num) (by linarith only [hm_gt_half])
          rw [div_eq_mul_inv (M ω - 1 / 8) (9 / 8), div_eq_mul_inv (M ω - 1 / 8) (1 + m)]
          exact mul_le_mul_of_nonpos_left hdiv_le hsub_nonpos
        have hlog_split : Real.log (1 + m) - Real.log (9 / 8) = Real.log ((1 + m) / (9 / 8)) :=
          (Real.log_div (by linarith only [hm_pos]) (by norm_num)).symm
        have hlin : (M ω - 1 / 8) / (1 + m) = (M ω - m) / (1 + m) + (m - 1 / 8) / (1 + m) := by
          field_simp [(by linarith only [hm_pos] : 1 + m ≠ 0)]; ring
        linarith only [htan98, hslope_le, hlog_split, hlin, hslack_u]
      · rw [Set.indicator_of_notMem hω, sub_zero]
        exact log_one_add_le_tangent hM_nn hm_pos.le
    have hM_sub_int : Integrable (fun ω ↦ M ω - m) μ := hM_int.sub (integrable_const _)
    have hM_div_int : Integrable (fun ω ↦ (M ω - m) / (1 + m)) μ := hM_sub_int.div_const _
    have hint1 : Integrable (fun ω ↦ Real.log (1 + m) + (M ω - m) / (1 + m)) μ :=
      (integrable_const _).add hM_div_int
    have hint2 : Integrable (fun ω ↦ Set.indicator A (fun _ ↦ (1 / 32 : ℝ)) ω) μ :=
      (integrable_const _).indicator hA_meas
    have hint_sub : Integrable (fun ω ↦ (Real.log (1 + m) + (M ω - m) / (1 + m)) -
        Set.indicator A (fun _ ↦ (1 / 32 : ℝ)) ω) μ := hint1.sub hint2
    have hint := integral_mono hlog_int hint_sub hpt
    have hrhs1 : ∫ ω, Real.log (1 + m) + (M ω - m) / (1 + m) ∂μ = Real.log (1 + m) := by
      rw [integral_add (integrable_const _) hM_div_int,
        integral_div, integral_sub hM_int (integrable_const _), integral_const, integral_const,
        Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, smul_eq_mul, one_mul,
        hm_eq, sub_self, zero_div, add_zero]
    have hrhs2 : ∫ ω, Set.indicator A (fun _ ↦ (1 / 32 : ℝ)) ω ∂μ = μ.real A * (1 / 32) := by
      rw [integral_indicator hA_meas, setIntegral_const, smul_eq_mul]
    rw [integral_sub hint1 hint2, hrhs1, hrhs2] at hint
    have hlog_le : Real.log (1 + m) ≤ Real.log 2 :=
      Real.log_le_log (by positivity) (by linarith only [hm_le_one])
    have hprod_ge : (49 / 32768 : ℝ) ≤ μ.real A * (1 / 32) := by linarith only [hA_real]
    linarith only [hint, hlog_le, hprod_ge]

/-- **Counterexample to Eq. (14) (strict Jensen gap)**: on a valid `N = 1, K = 1, L = 2, D = 0`
PASS configuration with `P = σ² = 1`, both the pointwise objective at `singleUserLargeOpt g`
and the global optimum `problem12Opt` are strictly smaller than `log₂(1 + P * problem14Opt / σ²)`.
-/
theorem exists_eq14_strict_jensen_counterexample :
    ∃ (g : PassGeometry 1 1) (p : ChannelParams 1 1) (P σsq : ℝ),
      g.IsValid ∧ p.IsValid ∧ (∀ n, 2 ≤ p.numPaths 0 n) ∧ 0 < P ∧ 0 < σsq ∧
      (∀ n, g.smallLength n = 0) ∧
      (let xOpt := singleUserLargeOpt g
      ergodicMaxMinRate (ricianMeasure g p xOpt) p g xOpt (ricianChannelRV g p xOpt) P σsq <
        Real.logb 2 (1 + P * ergodicSingleUserMaxGain (ricianMeasure g p xOpt) p g xOpt
          (ricianChannelRV g p xOpt) / σsq)) ∧
      problem12Opt p g P σsq < Real.logb 2 (1 + P * problem14Opt p g / σsq) := by
  have hc : ∀ n : Fin 1, 0 < (eq14JGeom.yCoord n - eq14JGeom.userPos 0 1) ^ 2 +
      (eq14JGeom.height - eq14JGeom.userPos 0 2) ^ 2 := fun n ↦ by
    fin_cases n; simp [eq14JGeom]
  have hp14 : problem14Opt eq14JParams eq14JGeom = 1 := by
    rw [problem14Opt_eq_of_zeroSmallLength eq14JGeom_isValid eq14JParams_isValid
      (fun n ↦ by fin_cases n; rfl) (fun n ↦ by fin_cases n; simp [eq14JParams]) hc]
    rw [ergodicSingleUserMaxGain_of_zeroSmallLength eq14JGeom_isValid eq14JParams_isValid _
      (fun n ↦ by fin_cases n; rfl) (fun n ↦ by fin_cases n; simp [eq14JParams])
      (fun n ↦ by rw [Fin.eq_zero n]; linarith only [eq14J_dist_ge (singleUserLargeOpt eq14JGeom)])]
    rw [Fin.sum_univ_one, nlosAndLosBasePower_def]
    have hd1 : distToUser eq14JGeom (singleUserLargeOpt eq14JGeom) 0 0 = 1 := by
      refine (sq_eq_sq₀ (distToUser_nonneg _ _ _ _) zero_le_one).mp ?_
      rw [distToUser_sq, singleUserLargeOpt_def, eq14JGeom]
      simp; norm_num
    rw [hd1, show eq14JParams.powerScale 0 = 1 from rfl,
      show eq14JParams.refGain = 1 from rfl]
    simp
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hp12_le : problem12Opt eq14JParams eq14JGeom 1 1 ≤ 1 - (49 / 32768) / Real.log 2 := by
    have : Nonempty (feasibleLargeX eq14JGeom) :=
      (feasibleLargeX_nonempty eq14JGeom_isValid).to_subtype
    rw [problem12Opt_def]
    exact ciSup_le fun x₀ ↦ eq14J_rate_le_uniform x₀.1 x₀.2
  have hgap : (0 : ℝ) < (49 / 32768) / Real.log 2 := div_pos (by norm_num) hlog2_pos
  have hxOpt_mem : singleUserLargeOpt eq14JGeom ∈ feasibleLargeX eq14JGeom :=
    (mem_feasibleLargeX_iff _ _).mpr fun n ↦
      singleUserLargeOpt_mem_largeRegion eq14JGeom_isValid n
  have hxOpt_gain : ergodicSingleUserMaxGain (ricianMeasure eq14JGeom eq14JParams
      (singleUserLargeOpt eq14JGeom)) eq14JParams eq14JGeom (singleUserLargeOpt eq14JGeom)
      (ricianChannelRV eq14JGeom eq14JParams (singleUserLargeOpt eq14JGeom)) = 1 := by
    rw [← problem14Opt_eq_of_zeroSmallLength eq14JGeom_isValid eq14JParams_isValid
      (fun n ↦ by fin_cases n; rfl) (fun n ↦ by fin_cases n; simp [eq14JParams]) hc, hp14]
  have hxOpt_rate : ergodicMaxMinRate (ricianMeasure eq14JGeom eq14JParams
      (singleUserLargeOpt eq14JGeom)) eq14JParams eq14JGeom (singleUserLargeOpt eq14JGeom)
      (ricianChannelRV eq14JGeom eq14JParams (singleUserLargeOpt eq14JGeom)) 1 1 <
      Real.logb 2 (1 + 1 * ergodicSingleUserMaxGain (ricianMeasure eq14JGeom eq14JParams
        (singleUserLargeOpt eq14JGeom)) eq14JParams eq14JGeom (singleUserLargeOpt eq14JGeom)
        (ricianChannelRV eq14JGeom eq14JParams (singleUserLargeOpt eq14JGeom)) / 1) := by
    rw [hxOpt_gain, one_mul, div_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.logb_self_eq_one
      one_lt_two]
    linarith only [eq14J_rate_le_uniform (singleUserLargeOpt eq14JGeom) hxOpt_mem, hgap]
  refine ⟨eq14JGeom, eq14JParams, 1, 1, eq14JGeom_isValid, eq14JParams_isValid,
    fun n ↦ by fin_cases n; simp [eq14JParams], one_pos, one_pos, fun n ↦ by fin_cases n; rfl,
    hxOpt_rate, ?_⟩
  rw [hp14, one_mul, div_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.logb_self_eq_one one_lt_two]
  linarith only [hp12_le, hgap]

/-! ### 3. Eq. (14) Argmax Reversal Counterexample (`N = 2, K = 1, L = 2, D = 0`) -/

private def eq14AGeom : PassGeometry 2 1 where
  sx := 100
  sy := 10
  height := 1
  yCoord := ![0, 0]
  smallLength := ![0, 0]
  userPos := ![WithLp.toLp 2 ![50, 0, 0]]

private theorem eq14AGeom_isValid : eq14AGeom.IsValid := by
  rw [PassGeometry.isValid_def, eq14AGeom]
  exact ⟨by norm_num, by norm_num, fun n ↦ by fin_cases n <;> norm_num,
    fun n ↦ by fin_cases n <;> norm_num, fun k ↦ by fin_cases k; simp; norm_num⟩

private def eq14AParams : ChannelParams 2 1 where
  wavelength := 1
  waveIndex := 7 / 5
  refGain := 1
  pathLossExp := 2
  powerScale := ![101 / 100, 1]
  ricianFactor := fun _ n ↦ if n = 0 then 0 else 10 ^ 10
  numPaths := fun _ _ ↦ 2

private theorem eq14AParams_isValid : eq14AParams.IsValid := by
  rw [ChannelParams.isValid_def, eq14AParams]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    fun n ↦ by fin_cases n <;> norm_num, fun k n ↦ ?_, fun _ _ ↦ by norm_num⟩
  fin_cases n <;> simp

private def eq14AX₁ : Fin 2 → ℝ := ![50, 0]

private def eq14AX₂ : Fin 2 → ℝ := ![0, 50]

private lemma eq14A_mem_X₁ : eq14AX₁ ∈ feasibleLargeX eq14AGeom :=
  (mem_feasibleLargeX_iff _ _).mpr fun n ↦ by
    rw [mem_largeRegion_iff, eq14AGeom, eq14AX₁]; fin_cases n <;> norm_num

private lemma eq14A_mem_X₂ : eq14AX₂ ∈ feasibleLargeX eq14AGeom :=
  (mem_feasibleLargeX_iff _ _).mpr fun n ↦ by
    rw [mem_largeRegion_iff, eq14AGeom, eq14AX₂]; fin_cases n <;> norm_num

private lemma eq14A_dists :
    distToUser eq14AGeom eq14AX₁ 0 0 = 1 ∧
      distToUser eq14AGeom eq14AX₁ 0 1 = Real.sqrt 2501 ∧
      distToUser eq14AGeom eq14AX₂ 0 0 = Real.sqrt 2501 ∧
      distToUser eq14AGeom eq14AX₂ 0 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (sq_eq_sq₀ (distToUser_nonneg _ _ _ _) zero_le_one).mp ?_
    rw [distToUser_sq, eq14AGeom, eq14AX₁]; simp
  · refine (sq_eq_sq₀ (distToUser_nonneg _ _ _ _) (Real.sqrt_nonneg _)).mp ?_
    rw [distToUser_sq, Real.sq_sqrt (by norm_num), eq14AGeom, eq14AX₁]; simp; norm_num
  · refine (sq_eq_sq₀ (distToUser_nonneg _ _ _ _) (Real.sqrt_nonneg _)).mp ?_
    rw [distToUser_sq, Real.sq_sqrt (by norm_num), eq14AGeom, eq14AX₂]; simp; norm_num
  · refine (sq_eq_sq₀ (distToUser_nonneg _ _ _ _) zero_le_one).mp ?_
    rw [distToUser_sq, eq14AGeom, eq14AX₂]; simp

private lemma eq14A_dist_pos (x₀ : Fin 2 → ℝ) (n : Fin 2) :
    0 < distToUser eq14AGeom x₀ 0 n := by
  have hsq : 0 < distToUser eq14AGeom x₀ 0 n ^ 2 := by
    rw [distToUser_sq, eq14AGeom]
    have h2 : ((![WithLp.toLp 2 ![50, 0, 0]] : Fin 1 → EuclideanSpace ℝ (Fin 3)) 0) 2 = 0 := rfl
    dsimp only
    rw [h2]
    fin_cases n <;> positivity
  exact lt_of_pow_lt_pow_left₀ 2 (distToUser_nonneg _ _ _ _) (by simpa using hsq)

private lemma eq14A_gain_X₁_eq :
    ergodicSingleUserMaxGain (ricianMeasure eq14AGeom eq14AParams eq14AX₁) eq14AParams eq14AGeom
      eq14AX₁ (ricianChannelRV eq14AGeom eq14AParams eq14AX₁) =
      (101 / 100 : ℝ) ^ 2 + 1 / 2501 := by
  obtain ⟨h00, h01, _, _⟩ := eq14A_dists
  rw [ergodicSingleUserMaxGain_of_zeroSmallLength eq14AGeom_isValid eq14AParams_isValid _
      (fun n ↦ by fin_cases n <;> rfl) (fun n ↦ by fin_cases n <;> simp [eq14AParams])
      (fun n ↦ eq14A_dist_pos eq14AX₁ n),
    Fin.sum_univ_two, nlosAndLosBasePower_def, nlosAndLosBasePower_def, h00, h01]
  have h1 : (Real.sqrt 2501) ^ (-(2 : ℝ)) = 1 / 2501 := by
    rw [Real.rpow_neg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt (by norm_num), one_div]
  rw [show eq14AParams.pathLossExp = 2 from rfl, h1,
    show eq14AParams.powerScale 0 = 101 / 100 from rfl,
    show eq14AParams.powerScale 1 = 1 from rfl, show eq14AParams.refGain = 1 from rfl]
  norm_num

private lemma eq14A_gain_X₂_eq :
    ergodicSingleUserMaxGain (ricianMeasure eq14AGeom eq14AParams eq14AX₂) eq14AParams eq14AGeom
      eq14AX₂ (ricianChannelRV eq14AGeom eq14AParams eq14AX₂) =
      (101 / 100 : ℝ) ^ 2 / 2501 + 1 := by
  obtain ⟨_, _, h00, h01⟩ := eq14A_dists
  rw [ergodicSingleUserMaxGain_of_zeroSmallLength eq14AGeom_isValid eq14AParams_isValid _
      (fun n ↦ by fin_cases n <;> rfl) (fun n ↦ by fin_cases n <;> simp [eq14AParams])
      (fun n ↦ eq14A_dist_pos eq14AX₂ n),
    Fin.sum_univ_two, nlosAndLosBasePower_def, nlosAndLosBasePower_def, h00, h01]
  have h1 : (Real.sqrt 2501) ^ (-(2 : ℝ)) = 1 / 2501 := by
    rw [Real.rpow_neg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt (by norm_num), one_div]
  rw [show eq14AParams.pathLossExp = 2 from rfl, h1,
    show eq14AParams.powerScale 0 = 101 / 100 from rfl,
    show eq14AParams.powerScale 1 = 1 from rfl, show eq14AParams.refGain = 1 from rfl]
  norm_num

private lemma eq14A_instantGain_zeroSmall (x₀ : Fin 2 → ℝ)
    (r : PathRealization 2 1 eq14AParams.numPaths) :
    instantSingleUserMaxGain eq14AParams eq14AGeom x₀ r =
      channelGain eq14AParams r x₀ 0 0 (x₀ 0) + channelGain eq14AParams r x₀ 0 1 (x₀ 1) := by
  have huniq : ∀ x : feasibleSmallX eq14AGeom x₀,
      (∑ n : Fin 2, ‖channelMatrix eq14AParams r x₀ x.1 n 0‖ ^ 2) =
        channelGain eq14AParams r x₀ 0 0 (x₀ 0) +
          channelGain eq14AParams r x₀ 0 1 (x₀ 1) := fun x ↦ by
    have hx_eq : x.1 = x₀ := funext fun n ↦ by
      have hm := (mem_smallRegion_iff eq14AGeom x₀ n (x.1 n)).mp
        ((mem_feasibleSmallX_iff eq14AGeom x₀ x.1).mp x.2 n)
      have hD : eq14AGeom.smallLength n = 0 := by fin_cases n <;> rfl
      rw [hD, zero_div, sub_zero, add_zero] at hm
      exact le_antisymm hm.2 hm.1
    rw [hx_eq, Fin.sum_univ_two, channelMatrix_apply, channelMatrix_apply,
      ← channelGain_apply_eq, ← channelGain_apply_eq]
  rw [instantSingleUserMaxGain_def]
  have : Nonempty (feasibleSmallX eq14AGeom x₀) :=
    (feasibleSmallX_nonempty eq14AGeom_isValid x₀).to_subtype
  have hconst : (fun x : feasibleSmallX eq14AGeom x₀ ↦
      ∑ n : Fin 2, ‖channelMatrix eq14AParams r x₀ x.1 n 0‖ ^ 2) = fun _ ↦
        channelGain eq14AParams r x₀ 0 0 (x₀ 0) + channelGain eq14AParams r x₀ 0 1 (x₀ 1) :=
    funext huniq
  rw [hconst]; exact ciSup_const

private lemma eq14A_rate_X₁_ub :
    ergodicMaxMinRate (ricianMeasure eq14AGeom eq14AParams eq14AX₁) eq14AParams eq14AGeom
      eq14AX₁ (ricianChannelRV eq14AGeom eq14AParams eq14AX₁) 1000 1 ≤
      (Real.log 1021 - 28 / 1000) / Real.log 2 := by
  let μ := ricianMeasure eq14AGeom eq14AParams eq14AX₁
  let X := ricianChannelRV eq14AGeom eq14AParams eq14AX₁
  let M := fun ω ↦ instantSingleUserMaxGain eq14AParams eq14AGeom eq14AX₁ (X ω)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [ergodicMaxMinRate_singleUser_eq μ eq14AParams eq14AGeom eq14AGeom_isValid eq14AX₁ X
    (by norm_num) one_pos]
  simp_rw [div_one, Real.logb]
  rw [integral_div]
  refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
  let l₁0 : Fin (eq14AParams.numPaths 0 0) := ⟨1, by simp [eq14AParams]⟩
  let l₀1 : Fin (eq14AParams.numPaths 0 1) := ⟨0, by simp [eq14AParams]⟩
  let l₁1 : Fin (eq14AParams.numPaths 0 1) := ⟨1, by simp [eq14AParams]⟩
  let iU0 : ricianIndex eq14AParams.numPaths := (0, ⟨0, ⟨0, l₁0⟩⟩)
  let iV0 : ricianIndex eq14AParams.numPaths := (1, ⟨0, ⟨0, l₁0⟩⟩)
  let iG0 : ricianIndex eq14AParams.numPaths := (0, ⟨0, ⟨1, l₁1⟩⟩)
  let iG1 : ricianIndex eq14AParams.numPaths := (1, ⟨0, ⟨1, l₁1⟩⟩)
  let U₀ : ricianSampleSpace eq14AParams.numPaths → ℝ := fun ω ↦ ω iU0
  let V₀ : ricianSampleSpace eq14AParams.numPaths → ℝ := fun ω ↦ ω iV0
  let G₀ : ricianSampleSpace eq14AParams.numPaths → ℝ := fun ω ↦
    channelGain eq14AParams (X ω) eq14AX₁ 0 0 (eq14AX₁ 0)
  let G₁ : ricianSampleSpace eq14AParams.numPaths → ℝ := fun ω ↦
    channelGain eq14AParams (X ω) eq14AX₁ 0 1 (eq14AX₁ 1)
  have hG₀_eq : ∀ ω, G₀ ω = (101 / 100 : ℝ) ^ 2 * (U₀ ω ^ 2 + V₀ ω ^ 2) := fun ω ↦ by
    dsimp only [G₀]; rw [channelGain_eq_normSq_waveguide_sum, norm_mul, mul_pow,
      norm_waveguideResp, show eq14AParams.powerScale 0 = 101 / 100 from rfl,
      abs_of_nonneg (by norm_num)]
    congr 1
    let l₀0 : Fin (eq14AParams.numPaths 0 0) := ⟨0, by simp [eq14AParams]⟩
    rw [sum_eq_two (show eq14AParams.numPaths 0 0 = 2 from rfl) (l₀ := l₀0) (l₁ := l₁0) rfl rfl]
    rw [show phaseVec eq14AParams (X ω) eq14AX₁ 0 0 (eq14AX₁ 0) l₀0 = 1 from by
          rw [phaseVec_apply]; simp,
      show phaseVec eq14AParams (X ω) eq14AX₁ 0 0 (eq14AX₁ 0) l₁0 = 1 from by
          rw [phaseVec_apply]; simp,
      mul_one, mul_one]
    have hlos0 : (X ω).pathResp 0 0 l₀0 = 0 := by
      rw [show (X ω).pathResp 0 0 l₀0 = losPathResp eq14AGeom eq14AParams eq14AX₁ 0 0 from
        ricianChannelRV_pathResp_zero _ _ _ _ _ _ _, losPathResp_def,
        show eq14AParams.ricianFactor 0 0 = 0 from rfl]
      simp
    have h1 : (X ω).pathResp 0 0 l₁0 = ⟨U₀ ω, V₀ ω⟩ :=
      ricianChannelRV_pathResp_nlos eq14AGeom eq14AParams eq14AX₁ ω 0 0 (by decide)
    rw [hlos0, h1, star_zero, zero_add, norm_star, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    ring
  let g1fun : ℝ × ℝ → ℝ := fun p ↦
    ‖star (losPathResp eq14AGeom eq14AParams eq14AX₁ 0 1) +
      star ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))‖ ^ 2
  have hg1_meas : Measurable g1fun := by
    refine Continuous.measurable ?_
    refine Continuous.pow (Continuous.norm (continuous_const.add (continuous_star.comp ?_))) 2
    exact (Complex.continuous_ofReal.comp continuous_fst).add
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
  have hG₁_eq : ∀ ω, G₁ ω = g1fun (ω iG0, ω iG1) := fun ω ↦ by
    dsimp only [G₁, g1fun]
    rw [channelGain_eq_normSq_waveguide_sum, norm_mul, mul_pow, norm_waveguideResp,
      show eq14AParams.powerScale 1 = 1 from rfl, abs_one, one_pow, one_mul]
    rw [sum_eq_two (show eq14AParams.numPaths 0 1 = 2 from rfl) (l₀ := l₀1) (l₁ := l₁1) rfl rfl]
    rw [show phaseVec eq14AParams (X ω) eq14AX₁ 0 1 (eq14AX₁ 1) l₀1 = 1 from by
          rw [phaseVec_apply]; simp,
      show phaseVec eq14AParams (X ω) eq14AX₁ 0 1 (eq14AX₁ 1) l₁1 = 1 from by
          rw [phaseVec_apply]; simp,
      mul_one, mul_one,
      show (X ω).pathResp 0 1 l₀1 = losPathResp eq14AGeom eq14AParams eq14AX₁ 0 1 from
        ricianChannelRV_pathResp_zero _ _ _ _ _ _ _]
    have h1 : (X ω).pathResp 0 1 l₁1 = ⟨ω iG0, ω iG1⟩ :=
      ricianChannelRV_pathResp_nlos eq14AGeom eq14AParams eq14AX₁ ω 0 1 (by decide)
    rw [h1, show (⟨ω iG0, ω iG1⟩ : ℂ) = (ω iG0 : ℂ) + Complex.I * (ω iG1 : ℂ) from
      Complex.ext (by simp) (by simp)]
  have hG₁_meas : Measurable G₁ := by
    rw [show G₁ = fun ω ↦ g1fun (ω iG0, ω iG1) from funext hG₁_eq]
    exact hg1_meas.comp ((measurable_pi_apply iG0).prodMk (measurable_pi_apply iG1))
  have hM_eq : ∀ ω, M ω = G₀ ω + G₁ ω := fun ω ↦ eq14A_instantGain_zeroSmall eq14AX₁ (X ω)
  have hIndep_all : iIndepFun (fun (idx : ricianIndex eq14AParams.numPaths)
      (ω : ricianSampleSpace eq14AParams.numPaths) ↦ ω idx) μ := by
    rw [show μ = Measure.pi (ricianCoordMeasure eq14AGeom eq14AParams eq14AX₁) from
      ricianMeasure_def _ _ _]
    exact iIndepFun_pi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ aemeasurable_id)
  have hne_UV : iU0 ≠ iV0 := fun h ↦ absurd (congrArg Prod.fst h) (by simp [iU0, iV0])
  have hne_UG0 : iU0 ≠ iG0 := fun h ↦ absurd (congrArg (fun x ↦ x.2.2.1) h) (by simp [iU0, iG0])
  have hne_UG1 : iU0 ≠ iG1 := fun h ↦ absurd (congrArg (fun x ↦ x.2.2.1) h) (by simp [iU0, iG1])
  have hne_VG0 : iV0 ≠ iG0 := fun h ↦ absurd (congrArg (fun x ↦ x.2.2.1) h) (by simp [iV0, iG0])
  have hne_VG1 : iV0 ≠ iG1 := fun h ↦ absurd (congrArg (fun x ↦ x.2.2.1) h) (by simp [iV0, iG1])
  let S_U : Finset (ricianIndex eq14AParams.numPaths) := {iU0}
  let S_VG : Finset (ricianIndex eq14AParams.numPaths) := {iV0, iG0, iG1}
  have hdisj1 : Disjoint S_U S_VG := by
    rw [Finset.disjoint_singleton_left]
    simp [S_VG, hne_UV, hne_UG0, hne_UG1]
  have hIndep1 : IndepFun U₀ (fun ω ↦ (V₀ ω, G₁ ω)) μ := by
    have h := hIndep_all.indepFun_finset S_U S_VG hdisj1 (fun i ↦ measurable_pi_apply i)
    let φ : (S_U → ℝ) → ℝ := fun f ↦ f ⟨iU0, Finset.mem_singleton_self _⟩
    let ψ : (S_VG → ℝ) → ℝ × ℝ := fun f ↦
      (f ⟨iV0, by simp [S_VG]⟩,
       g1fun (f ⟨iG0, by simp [S_VG]⟩, f ⟨iG1, by simp [S_VG]⟩))
    have hφ : Measurable φ := measurable_pi_apply _
    have hψ : Measurable ψ := (measurable_pi_apply _).prodMk
      (hg1_meas.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))
    have hcomp := h.comp hφ hψ
    refine hcomp.congr (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun ω ↦ ?_)
    exact Prod.ext rfl (hG₁_eq ω).symm
  let S_V : Finset (ricianIndex eq14AParams.numPaths) := {iV0}
  let S_G : Finset (ricianIndex eq14AParams.numPaths) := {iG0, iG1}
  have hdisj2 : Disjoint S_V S_G := by
    rw [Finset.disjoint_singleton_left]
    simp [S_G, hne_VG0, hne_VG1]
  have hIndep2 : IndepFun V₀ G₁ μ := by
    have h := hIndep_all.indepFun_finset S_V S_G hdisj2 (fun i ↦ measurable_pi_apply i)
    let φ : (S_V → ℝ) → ℝ := fun f ↦ f ⟨iV0, Finset.mem_singleton_self _⟩
    let ψ : (S_G → ℝ) → ℝ := fun f ↦ g1fun (f ⟨iG0, by simp [S_G]⟩, f ⟨iG1, by simp [S_G]⟩)
    have hφ : Measurable φ := measurable_pi_apply _
    have hψ : Measurable ψ := hg1_meas.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
    have hcomp := h.comp hφ hψ
    exact hcomp.congr (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun ω ↦ (hG₁_eq ω).symm)
  let I : Set ℝ := Set.Icc (-1 / 4) (1 / 4)
  let J : Set ℝ := Set.Iic (1 / 10)
  let A : Set (ricianSampleSpace eq14AParams.numPaths) :=
    U₀ ⁻¹' I ∩ (V₀ ⁻¹' I ∩ G₁ ⁻¹' J)
  have hA_meas : MeasurableSet A :=
    (measurableSet_Icc.preimage (measurable_pi_apply iU0)).inter
      ((measurableSet_Icc.preimage (measurable_pi_apply iV0)).inter
        (measurableSet_Iic.preimage hG₁_meas))
  have hLaw := ricianChannelRV_hasLaw eq14AGeom eq14AParams eq14AX₁
  have hU_prob : (7 / 32 : ℝ) ≤ μ.real (U₀ ⁻¹' I) := by
    have hUeq : U₀ = fun ω ↦ ((X ω).pathResp 0 0 l₁0).re := funext fun ω ↦ by
      dsimp only [U₀, X]; rw [ricianChannelRV_pathResp_nlos _ _ _ _ _ _ (by decide)]
    have hlawU : HasLaw U₀ (gaussianReal 0 (nlosHalfVar eq14AGeom eq14AParams eq14AX₁ 0 0)) μ := by
      rw [hUeq]; exact hLaw.nlosReLaw 0 0 l₁0 (by decide)
    have hμU : μ (U₀ ⁻¹' I) = gaussianReal 0 (nlosHalfVar eq14AGeom eq14AParams eq14AX₁ 0 0) I := by
      rw [← hlawU.map_eq, Measure.map_apply (measurable_pi_apply iU0) measurableSet_Icc]
    have hv_eq : (nlosHalfVar eq14AGeom eq14AParams eq14AX₁ 0 0 : ℝ) = 1 / 2 := by
      rw [nlosHalfVar_def, eq14A_dists.1, eq14AParams]; norm_num
    rw [Measure.real_def, hμU]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
      (gaussianReal_Icc_quarter_ge (v := nlosHalfVar eq14AGeom eq14AParams eq14AX₁ 0 0)
        (by linarith only [hv_eq]) (by linarith only [hv_eq]))
  have hV_prob : (7 / 32 : ℝ) ≤ μ.real (V₀ ⁻¹' I) := by
    have hVeq : V₀ = fun ω ↦ ((X ω).pathResp 0 0 l₁0).im := funext fun ω ↦ by
      dsimp only [V₀, X]; rw [ricianChannelRV_pathResp_nlos _ _ _ _ _ _ (by decide)]
    have hlawV : HasLaw V₀ (gaussianReal 0 (nlosHalfVar eq14AGeom eq14AParams eq14AX₁ 0 0)) μ := by
      rw [hVeq]; exact hLaw.nlosImLaw 0 0 l₁0 (by decide)
    have hμV : μ (V₀ ⁻¹' I) = gaussianReal 0 (nlosHalfVar eq14AGeom eq14AParams eq14AX₁ 0 0) I := by
      rw [← hlawV.map_eq, Measure.map_apply (measurable_pi_apply iV0) measurableSet_Icc]
    have hv_eq : (nlosHalfVar eq14AGeom eq14AParams eq14AX₁ 0 0 : ℝ) = 1 / 2 := by
      rw [nlosHalfVar_def, eq14A_dists.1, eq14AParams]; norm_num
    rw [Measure.real_def, hμV]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
      (gaussianReal_Icc_quarter_ge (v := nlosHalfVar eq14AGeom eq14AParams eq14AX₁ 0 0)
        (by linarith only [hv_eq]) (by linarith only [hv_eq]))
  have hG₁_int : Integrable G₁ μ := integrable_channelGain_at_largePos_ricianMeasure eq14AGeom
    eq14AParams eq14AX₁ 1 (by simp [eq14AParams])
  have hG₁_exp : ∫ ω, G₁ ω ∂μ = 1 / 2501 := by
    have h := integral_channelGain_at_largePos_ricianMeasure eq14AGeom eq14AParams_isValid eq14AX₁
      1 (by simp [eq14AParams]) (eq14A_dists.2.1.symm ▸ Real.sqrt_pos.mpr (by norm_num))
    rw [h, nlosAndLosBasePower_def, eq14A_dists.2.1, show eq14AParams.powerScale 1 = 1 from rfl,
      show eq14AParams.refGain = 1 from rfl, show eq14AParams.pathLossExp = 2 from rfl,
      Real.rpow_neg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt (by norm_num)]
    norm_num
  have hG_prob : (2491 / 2501 : ℝ) ≤ μ.real (G₁ ⁻¹' J) := by
    have hmark := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (ae_of_all _ fun ω ↦ channelGain_nonneg eq14AParams (X ω) eq14AX₁ 0 1 (eq14AX₁ 1))
      hG₁_int (1 / 10)
    rw [hG₁_exp] at hmark
    have hsub : (G₁ ⁻¹' J)ᶜ ⊆ {ω | (1 / 10 : ℝ) ≤ G₁ ω} := fun ω hω ↦ by
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Iic, not_le, J] at hω
      exact hω.le
    have hcomp_le : μ.real (G₁ ⁻¹' J)ᶜ ≤ 10 / 2501 := by
      have h1 := measureReal_mono (μ := μ) hsub (measure_ne_top μ _)
      linarith only [hmark, h1]
    have hsum := measureReal_add_measureReal_compl (μ := μ)
      (measurableSet_Iic.preimage hG₁_meas : MeasurableSet (G₁ ⁻¹' J))
    rw [show μ.real Set.univ = 1 from by rw [Measure.real_def, measure_univ, ENNReal.toReal_one]]
      at hsum
    linarith only [hcomp_le, hsum]
  have hA_meas_prod : μ A = μ (U₀ ⁻¹' I) * (μ (V₀ ⁻¹' I) * μ (G₁ ⁻¹' J)) := by
    have h1 := hIndep1.measure_inter_preimage_eq_mul I (I ×ˢ J) measurableSet_Icc
      (measurableSet_Icc.prod measurableSet_Iic)
    have h2 := hIndep2.measure_inter_preimage_eq_mul I J measurableSet_Icc measurableSet_Iic
    have hset : (fun ω ↦ (V₀ ω, G₁ ω)) ⁻¹' (I ×ˢ J) = V₀ ⁻¹' I ∩ G₁ ⁻¹' J := rfl
    rw [hset] at h1
    change μ (U₀ ⁻¹' I ∩ (V₀ ⁻¹' I ∩ G₁ ⁻¹' J)) = _
    rw [h1, h2]
  have hA_real : (7 / 32 : ℝ) * (7 / 32) * (2491 / 2501) ≤ μ.real A := by
    rw [Measure.real_def, hA_meas_prod, ENNReal.toReal_mul, ENNReal.toReal_mul]
    rw [← Measure.real_def, ← Measure.real_def, ← Measure.real_def]
    have hUV : (7 / 32 : ℝ) * (7 / 32) ≤ μ.real (U₀ ⁻¹' I) * μ.real (V₀ ⁻¹' I) :=
      mul_le_mul hU_prob hV_prob (by norm_num) measureReal_nonneg
    have hfull := mul_le_mul hUV hG_prob (by norm_num)
      (mul_nonneg measureReal_nonneg measureReal_nonneg)
    linarith only [hfull]
  let c₀ : ℝ := 2 * Real.log 2 - 770 / 1021
  have hc₀_ge : (63 / 100 : ℝ) ≤ c₀ := by
    dsimp only [c₀]; linarith only [Real.log_two_gt_d9]
  have hpt : ∀ ω, Real.log (1 + 1000 * M ω) ≤
      Real.log 1021 + (1000 * M ω - 1020) / 1021 - Set.indicator A (fun _ ↦ c₀) ω := fun ω ↦ by
    have hM_nn : 0 ≤ M ω := instantSingleUserMaxGain_nonneg _ _ eq14AGeom_isValid _ _
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      rcases hω with ⟨hU, hV, hG⟩
      have hU_sq : U₀ ω ^ 2 ≤ 1 / 16 := by nlinarith only [hU.1, hU.2]
      have hV_sq : V₀ ω ^ 2 ≤ 1 / 16 := by nlinarith only [hV.1, hV.2]
      have hM_le : M ω ≤ 1 / 4 := by
        have hsq : (101 / 100 : ℝ) ^ 2 * (U₀ ω ^ 2 + V₀ ω ^ 2) ≤ 10201 / 80000 := by
          nlinarith only [hU_sq, hV_sq]
        rw [hM_eq, hG₀_eq]; rw [Set.mem_preimage, Set.mem_Iic] at hG
        linarith only [hsq, hG]
      have htan251 :=
        log_one_add_le_tangent (t := 1000 * M ω) (t₀ := 250) (by positivity) (by norm_num)
      rw [show (1 : ℝ) + 250 = 251 by norm_num] at htan251
      have hslope : (1000 * M ω - 250) / 251 ≤ (1000 * M ω - 250) / 1021 := by
        have hnonpos : 1000 * M ω - 250 ≤ 0 := by linarith only [hM_le]
        have hinv : (1021 : ℝ)⁻¹ ≤ 251⁻¹ := inv_anti₀ (by norm_num) (by norm_num)
        rw [div_eq_mul_inv (1000 * M ω - 250) 251, div_eq_mul_inv (1000 * M ω - 250) 1021]
        exact mul_le_mul_of_nonpos_left hinv hnonpos
      have hlog4 : 2 * Real.log 2 ≤ Real.log 1021 - Real.log 251 := by
        have h4 : (4 : ℝ) ≤ 1021 / 251 := by norm_num
        have h1 := Real.log_le_log (by norm_num) h4
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow,
          Real.log_div (by norm_num) (by norm_num)] at h1
        simpa using h1
      have hlin : (1000 * M ω - 250) / 1021 = (1000 * M ω - 1020) / 1021 + 770 / 1021 := by ring
      dsimp only [c₀]
      linarith only [htan251, hslope, hlog4, hlin]
    · rw [Set.indicator_of_notMem hω, sub_zero]
      have htan :=
        log_one_add_le_tangent (t := 1000 * M ω) (t₀ := 1020) (by positivity) (by norm_num)
      norm_num at htan
      exact htan
  have hlog_int : Integrable (fun ω ↦ Real.log (1 + 1000 * M ω)) μ := by
    have h := (integrable_logb_instantSingleUserMaxGain eq14AParams eq14AGeom eq14AGeom_isValid
      eq14AX₁ (P := 1000) (σsq := 1) (by norm_num) one_pos).mul_const (Real.log 2)
    simpa [Real.logb, div_one, div_mul_cancel₀ _ hlog2_pos.ne'] using h
  have hM_int : Integrable M μ := integrable_instantSingleUserMaxGain eq14AParams eq14AGeom
    eq14AGeom_isValid eq14AX₁
  have hM_mul_int : Integrable (fun ω ↦ 1000 * M ω) μ := hM_int.const_mul _
  have hM_sub_int : Integrable (fun ω ↦ 1000 * M ω - 1020) μ := hM_mul_int.sub (integrable_const _)
  have hM_div_int : Integrable (fun ω ↦ (1000 * M ω - 1020) / 1021) μ := hM_sub_int.div_const _
  have hint1 : Integrable (fun ω ↦ Real.log 1021 + (1000 * M ω - 1020) / 1021) μ :=
    (integrable_const _).add hM_div_int
  have hint2 : Integrable (fun ω ↦ Set.indicator A (fun _ ↦ c₀) ω) μ :=
    (integrable_const _).indicator hA_meas
  have hM_exp : ∫ ω, M ω ∂μ = (101 / 100 : ℝ) ^ 2 + 1 / 2501 := by
    simpa [ergodicSingleUserMaxGain_def] using eq14A_gain_X₁_eq
  have hint_sub : Integrable (fun ω ↦ (Real.log 1021 + (1000 * M ω - 1020) / 1021) -
      Set.indicator A (fun _ ↦ c₀) ω) μ := hint1.sub hint2
  have hint := integral_mono hlog_int hint_sub hpt
  have hrhs1 : ∫ ω, Real.log 1021 + (1000 * M ω - 1020) / 1021 ∂μ =
      Real.log 1021 + (1000 * ((101 / 100 : ℝ) ^ 2 + 1 / 2501) - 1020) / 1021 := by
    rw [integral_add (integrable_const _) hM_div_int,
      integral_div, integral_sub hM_mul_int (integrable_const _), integral_const_mul,
      integral_const, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
      one_smul, smul_eq_mul, one_mul, hM_exp]
  have hrhs2 : ∫ ω, Set.indicator A (fun _ ↦ c₀) ω ∂μ = μ.real A * c₀ := by
    rw [integral_indicator hA_meas, setIntegral_const, smul_eq_mul]
  rw [integral_sub hint1 hint2, hrhs1, hrhs2] at hint
  have hprod_ge : (29 / 1000 : ℝ) ≤ μ.real A * c₀ := by
    have h1 := mul_le_mul hA_real hc₀_ge (by norm_num) measureReal_nonneg
    linarith only [h1]
  linarith only [hint, hprod_ge]

private lemma eq14A_rate_X₂_lb :
    (Real.log 1021 - 26 / 1000) / Real.log 2 ≤
      ergodicMaxMinRate (ricianMeasure eq14AGeom eq14AParams eq14AX₂) eq14AParams eq14AGeom
        eq14AX₂ (ricianChannelRV eq14AGeom eq14AParams eq14AX₂) 1000 1 := by
  let μ := ricianMeasure eq14AGeom eq14AParams eq14AX₂
  let X := ricianChannelRV eq14AGeom eq14AParams eq14AX₂
  let M := fun ω ↦ instantSingleUserMaxGain eq14AParams eq14AGeom eq14AX₂ (X ω)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [ergodicMaxMinRate_singleUser_eq μ eq14AParams eq14AGeom eq14AGeom_isValid eq14AX₂ X
    (by norm_num) one_pos]
  simp_rw [div_one, Real.logb]
  rw [integral_div]
  refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
  let l₀1 : Fin (eq14AParams.numPaths 0 1) := ⟨0, by simp [eq14AParams]⟩
  let l₁1 : Fin (eq14AParams.numPaths 0 1) := ⟨1, by simp [eq14AParams]⟩
  let i20 : ricianIndex eq14AParams.numPaths := (0, ⟨0, ⟨1, l₁1⟩⟩)
  let i21 : ricianIndex eq14AParams.numPaths := (1, ⟨0, ⟨1, l₁1⟩⟩)
  let S₁ : ricianSampleSpace eq14AParams.numPaths → ℝ := fun ω ↦ ‖(X ω).pathResp 0 1 l₁1‖ ^ 2
  have hLaw := ricianChannelRV_hasLaw eq14AGeom eq14AParams eq14AX₂
  have hS₁_meas : Measurable S₁ := by
    have hm : Measurable fun ω : ricianSampleSpace eq14AParams.numPaths ↦
        (ω i20 : ℂ) + Complex.I * (ω i21 : ℂ) :=
      (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply i20)).add
        ((Complex.continuous_ofReal.measurable.comp (measurable_pi_apply i21)).const_mul Complex.I)
    have hsq : S₁ = fun ω ↦ ‖(ω i20 : ℂ) + Complex.I * (ω i21 : ℂ)‖ ^ 2 := funext fun ω ↦ by
      dsimp only [S₁]
      rw [show (X ω).pathResp 0 1 l₁1 = ⟨ω i20, ω i21⟩ from
        ricianChannelRV_pathResp_nlos _ _ _ _ _ _ (by decide),
        show (⟨ω i20, ω i21⟩ : ℂ) = (ω i20 : ℂ) + Complex.I * (ω i21 : ℂ) from
          Complex.ext (by simp) (by simp)]
    rw [hsq]; exact hm.norm.pow_const 2
  have hS₁_int : Integrable S₁ μ := integrable_nlos_pathResp_normSq hLaw 0 1 l₁1 (by decide)
  have hS₁_exp : ∫ ω, S₁ ω ∂μ = 1 / (10 ^ 10 + 1) := by
    rw [integral_nlos_pathResp_normSq hLaw 0 1 l₁1 (by decide), nlosHalfVar_def,
      Real.coe_toNNReal, eq14A_dists.2.2.2, show eq14AParams.refGain = 1 from rfl,
      show eq14AParams.ricianFactor 0 1 = 10 ^ 10 from rfl,
      show eq14AParams.numPaths 0 1 = 2 from rfl]
    · norm_num
    · rw [eq14A_dists.2.2.2, show eq14AParams.refGain = 1 from rfl,
        show eq14AParams.ricianFactor 0 1 = 10 ^ 10 from rfl,
        show eq14AParams.numPaths 0 1 = 2 from rfl]
      norm_num
  let B : Set (ricianSampleSpace eq14AParams.numPaths) := {ω | 1 / 10 ^ 6 ≤ S₁ ω}
  have hB_meas : MeasurableSet B := measurableSet_Ici.preimage hS₁_meas
  have hB_prob : μ.real B ≤ 1 / 10 ^ 4 := by
    have hmark := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (ae_of_all _ fun ω ↦ sq_nonneg _) hS₁_int (1 / 10 ^ 6)
    rw [hS₁_exp] at hmark
    have hle : 1 / 10 ^ 6 * μ.real B ≤ 1 / 10 ^ 10 := hmark.trans (by norm_num)
    linarith only [hle]
  have hBc_prob : 1 - 1 / 10 ^ 4 ≤ μ.real Bᶜ := by
    have hsum := measureReal_add_measureReal_compl (μ := μ) hB_meas
    rw [show μ.real Set.univ = 1 from by
      rw [Measure.real_def, measure_univ, ENNReal.toReal_one]] at hsum
    linarith only [hB_prob, hsum]
  have hpt : ∀ ω, Bᶜ.indicator (fun _ ↦ Real.log 997) ω ≤ Real.log (1 + 1000 * M ω) := fun ω ↦ by
    have hM_nn : 0 ≤ M ω := instantSingleUserMaxGain_nonneg _ _ eq14AGeom_isValid _ _
    by_cases hω : ω ∈ Bᶜ
    · rw [Set.indicator_of_mem hω]
      have hS_lt : ‖(X ω).pathResp 0 1 l₁1‖ ^ 2 < 1 / 10 ^ 6 :=
        not_le.mp (by simpa [B] using hω)
      have hnlos_lt : ‖(X ω).pathResp 0 1 l₁1‖ < 1 / 1000 := by
        nlinarith only [hS_lt, norm_nonneg ((X ω).pathResp 0 1 l₁1)]
      have hlos_eq : (X ω).pathResp 0 1 l₀1 = losPathResp eq14AGeom eq14AParams eq14AX₂ 0 1 :=
        ricianChannelRV_pathResp_zero _ _ _ _ _ _ _
      have hlos_ge : (999 / 1000 : ℝ) ≤ ‖(X ω).pathResp 0 1 l₀1‖ := by
        rw [hlos_eq, losPathResp_def, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm Complex.I,
          Complex.norm_exp_ofReal_mul_I, mul_one, eq14A_dists.2.2.2,
          show eq14AParams.refGain = 1 from rfl, show eq14AParams.ricianFactor 0 1 = 10 ^ 10 from
          rfl]
        refine Real.le_sqrt_of_sq_le ?_
        norm_num [Real.rpow_neg]
      have hdiff_ge : (998 / 1000 : ℝ) ≤
          ‖(X ω).pathResp 0 1 l₀1 + (X ω).pathResp 0 1 l₁1‖ := by
        have htri := norm_sub_le ((X ω).pathResp 0 1 l₀1 + (X ω).pathResp 0 1 l₁1)
          ((X ω).pathResp 0 1 l₁1)
        rw [add_sub_cancel_right] at htri
        linarith only [htri, hlos_ge, hnlos_lt]
      have hG₁_eq : channelGain eq14AParams (X ω) eq14AX₂ 0 1 (eq14AX₂ 1) =
          ‖(X ω).pathResp 0 1 l₀1 + (X ω).pathResp 0 1 l₁1‖ ^ 2 := by
        rw [channelGain_eq_normSq_waveguide_sum, norm_mul, mul_pow, norm_waveguideResp,
          show eq14AParams.powerScale 1 = 1 from rfl, abs_one, one_pow, one_mul]
        rw [sum_eq_two (show eq14AParams.numPaths 0 1 = 2 from rfl) (l₀ := l₀1) (l₁ := l₁1) rfl rfl]
        rw [show phaseVec eq14AParams (X ω) eq14AX₂ 0 1 (eq14AX₂ 1) l₀1 = 1 from by
              rw [phaseVec_apply]; simp,
          show phaseVec eq14AParams (X ω) eq14AX₂ 0 1 (eq14AX₂ 1) l₁1 = 1 from by
              rw [phaseVec_apply]; simp,
          mul_one, mul_one, ← star_add, norm_star]
      have hM_ge : (996 / 1000 : ℝ) ≤ M ω := by
        have h1 : (996 / 1000 : ℝ) ≤ (998 / 1000 : ℝ) ^ 2 := by norm_num
        have h2 : (998 / 1000 : ℝ) ^ 2 ≤ channelGain eq14AParams (X ω) eq14AX₂ 0 1 (eq14AX₂ 1) := by
          rw [hG₁_eq]; nlinarith only [hdiff_ge]
        have h3 : channelGain eq14AParams (X ω) eq14AX₂ 0 1 (eq14AX₂ 1) ≤ M ω := by
          dsimp only [M]; rw [eq14A_instantGain_zeroSmall]
          linarith only [channelGain_nonneg eq14AParams (X ω) eq14AX₂ 0 0 (eq14AX₂ 0)]
        linarith only [h1, h2, h3]
      exact Real.log_le_log (by norm_num) (by linarith only [hM_ge])
    · rw [Set.indicator_of_notMem hω]
      exact Real.log_nonneg (by linarith only [hM_nn])
  have hlog_int : Integrable (fun ω ↦ Real.log (1 + 1000 * M ω)) μ := by
    have h := (integrable_logb_instantSingleUserMaxGain eq14AParams eq14AGeom eq14AGeom_isValid
      eq14AX₂ (P := 1000) (σsq := 1) (by norm_num) one_pos).mul_const (Real.log 2)
    simpa [Real.logb, div_one, div_mul_cancel₀ _ hlog2_pos.ne'] using h
  have hint := integral_mono ((integrable_const _).indicator hB_meas.compl) hlog_int hpt
  rw [integral_indicator hB_meas.compl, setIntegral_const, smul_eq_mul] at hint
  have hlog_ub : Real.log 997 < 7 := by
    have h1 := Real.log_lt_log (by norm_num) (by norm_num : (997 : ℝ) < (2 : ℝ) ^ (10 : ℕ))
    rw [Real.log_pow] at h1
    norm_num at h1
    linarith only [h1, log_two_lt_seven_tenths]
  have hlog_diff : Real.log 1021 - Real.log 997 ≤ 24 / 997 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1021 / 997)
    linarith only [h]
  have hlog_nn : 0 ≤ Real.log 997 := Real.log_nonneg (by norm_num)
  have hmul_lb : (1 - 1 / 10 ^ 4) * Real.log 997 ≤ μ.real Bᶜ * Real.log 997 :=
    mul_le_mul_of_nonneg_right hBc_prob hlog_nn
  linarith only [hint, hmul_lb, hlog_ub, hlog_diff]

/-- **Counterexample to Eq. (14) (argmax reversal between Problems (12) and (14))**: on a valid
`N = 2, K = 1, L = 2, D = 0` PASS configuration with `P = 1000, σ² = 1`, there exist feasible
large-timescale position vectors `x₁, x₂ ∈ feasibleLargeX g` such that `x₁` strictly beats `x₂`
under Problem (14)'s `ergodicSingleUserMaxGain`, while `x₂` strictly beats `x₁` under Problem (12)'s
`ergodicMaxMinRate`. -/
theorem exists_eq14_argmax_reversal_counterexample :
    ∃ (g : PassGeometry 2 1) (p : ChannelParams 2 1) (x₁ x₂ : Fin 2 → ℝ) (P σsq : ℝ),
      g.IsValid ∧ p.IsValid ∧ (∀ n, 2 ≤ p.numPaths 0 n) ∧ 0 < P ∧ 0 < σsq ∧
      (∀ n, g.smallLength n = 0) ∧
      x₁ ∈ feasibleLargeX g ∧ x₂ ∈ feasibleLargeX g ∧
      ergodicSingleUserMaxGain (ricianMeasure g p x₂) p g x₂ (ricianChannelRV g p x₂) <
        ergodicSingleUserMaxGain (ricianMeasure g p x₁) p g x₁ (ricianChannelRV g p x₁) ∧
      ergodicMaxMinRate (ricianMeasure g p x₁) p g x₁ (ricianChannelRV g p x₁) P σsq <
        ergodicMaxMinRate (ricianMeasure g p x₂) p g x₂ (ricianChannelRV g p x₂) P σsq := by
  refine ⟨eq14AGeom, eq14AParams, eq14AX₁, eq14AX₂, 1000, 1, eq14AGeom_isValid,
    eq14AParams_isValid, fun n ↦ by fin_cases n <;> simp [eq14AParams], by norm_num, one_pos,
    fun n ↦ by fin_cases n <;> rfl, eq14A_mem_X₁, eq14A_mem_X₂, ?_, ?_⟩
  · rw [eq14A_gain_X₁_eq, eq14A_gain_X₂_eq]; norm_num
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hsep : (Real.log 1021 - 28 / 1000) / Real.log 2 <
        (Real.log 1021 - 26 / 1000) / Real.log 2 :=
      div_lt_div_of_pos_right (by norm_num) hlog2_pos
    exact (eq14A_rate_X₁_ub.trans_lt hsep).trans_le eq14A_rate_X₂_lb

end Papers.arxiv_2610_30670

end
