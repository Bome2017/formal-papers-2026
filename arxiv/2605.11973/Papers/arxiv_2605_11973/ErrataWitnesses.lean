module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Derbazi, "Stochastic Ordering under
   Weaker Likelihood-Ratio Shape Conditions", arXiv:2605.11973,
   https://arxiv.org/abs/2605.11973. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11973.SignPatternExamples1
public import Papers.arxiv_2605_11973.SignPatternExamples2

/-!
# Boundary-Hypothesis Counterexample Witnesses (`arXiv:2605.11973`)

Formalizes concrete counterexamples documenting three boundary discrepancies in Zakaria Derbazi,
*"Stochastic Ordering under Weaker Likelihood-Ratio Shape Conditions"* (`arXiv:2605.11973`,
`stoch_order_lr_shape.tex`):

1. **Corollary 2.2 (lines 229–238)**:
   `cor_lc_endpoints_no_mode_witness` constructs `P = Exp(2)` and `Q = Exp(1)` on `[0, ∞)`
   (`Set.Ici 0`), where `P ≤_lc Q` holds (`log ℓ(x) = log 2 - x` is concave) yet `ℓ(x) = 2 exp(-x)`
   is strictly antitone and therefore attains no interior mode `m ∈ (0, ∞)` under Definition 1.1
   (`¬ IsUnimodalOn ℓ (Set.Ioi 0)`), while `P ≤_st Q` and `P ≤_hr Q` hold via
   `cor_lc_endpoints_real`.
2. **Lemma 2.6 (lines 311–318) & Proposition 2.8 (lines 337–345), forward direction when `φ(x₀)
= 0`**:
   `lem_tail_mean_sign_zero_flat_witness` constructs a zero-mean integrable score
   `flatZeroStepScore` under `U[0, 4]` with at most two sign changes
   (`HasTwoSignChangesNonposTail`), `φ(0) = 0`, and `φ ≥ 0` (identically `0`) on `(0, 1)`, yet
   `E[φ(X) | X ≥ 2] = 1/2 > 0`.
3. **Lemma 2.6 (line 330), converse direction on `ℝ`**:
   `lem_tail_mean_sign_converse_atom_witness` constructs a zero-mean integrable score
   `atomJumpLinearScore` under atomless `U[0, 1]` with at most two sign changes and
   `E[φ(X) | X ≥ x] ≤ 0` for all `x ∈ [0, 1]`, yet `φ(0) = -1 < 0`.
-/

@[expose] public section

open Filter Function MeasureTheory PaperLib.Order ProbabilityTheory Set Topology
open scoped ENNReal NNReal Interval

namespace Papers.arxiv_2605_11973

/-! ### 1. Corollary 2.2: Log-concave ratio with no interior mode on `(0, ∞)` -/

section CorLcEndpointsWitness

/-- **Exponential counterexample to interior mode attainment on `(0, ∞)`**: for `P = Exp(2)`
(`expMeasure 2`) and `Q = Exp(1)` (`expMeasure 1`), `RelativeLogConcaveRealLe` holds on `[0, ∞)`
(`log ℓ(x) = log 2 - x` is concave), `StochLe` and `HazardRateOrderLe` hold, yet `ℓ` attains no
interior mode in `(0, ∞)` (`¬ IsUnimodalOn ℓ (Set.Ioi 0)`). -/
theorem cor_lc_endpoints_no_mode_witness :
    RelativeLogConcaveRealLe (expDensityNNReal 2) (expDensityNNReal 1) (Set.Ici 0) ∧
      ¬ IsUnimodalOn (densityRatio (expDensityNNReal 2) (expDensityNNReal 1)) (Set.Ioi 0) ∧
      StochLe (expMeasure 2) (expMeasure 1) ∧
      HazardRateOrderLe (expMeasure 2) (expMeasure 1) := by
  let fP := expDensityNNReal 2
  let fQ := expDensityNNReal 1
  have hP_eq : (volume.withDensity fun x ↦ (fP x : ℝ≥0∞)) = expMeasure 2 :=
    withDensity_expDensityNNReal_eq two_pos
  have hQ_eq : (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)) = expMeasure 1 :=
    withDensity_expDensityNNReal_eq zero_lt_one
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ (fP x : ℝ≥0∞)) := by
    rw [hP_eq]
    exact isProbabilityMeasure_expMeasure two_pos
  have : IsProbabilityMeasure (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)) := by
    rw [hQ_eq]
    exact isProbabilityMeasure_expMeasure zero_lt_one
  have hratio_eq : ∀ x : ℝ, 0 ≤ x → (fP x : ℝ) / (fQ x : ℝ) = 2 * Real.exp (-x) := fun x hx ↦ by
    rw [expDensityNNReal_coe_of_nonneg two_pos hx, expDensityNNReal_coe_of_nonneg zero_lt_one hx,
      one_mul, mul_div_assoc]
    congr 1
    rw [← Real.exp_sub]
    congr 1
    ring
  have hlog_eq : ∀ x : ℝ, 0 ≤ x →
      Real.log ((fP x : ℝ) / (fQ x : ℝ)) = Real.log 2 - x := fun x hx ↦ by
    rw [hratio_eq x hx, Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hlc : RelativeLogConcaveRealLe fP fQ (Set.Ici 0) := by
    refine relativeLogConcaveRealLe_of_deriv2_log_nonpos (convex_Ici 0)
      (fun x hx ↦ ⟨expDensityNNReal_pos two_pos hx, expDensityNNReal_pos zero_lt_one hx⟩)
      (g' := fun _ ↦ -1) (g'' := fun _ ↦ 0)
      ((continuous_const.sub continuous_id).continuousOn.congr fun x hx ↦ hlog_eq x hx)
      (fun x hx ↦ ?_)
      (fun x _ ↦ hasDerivAt_const x (-1 : ℝ))
      (fun _ _ ↦ le_rfl)
    rw [interior_Ici] at hx
    refine (((hasDerivAt_const x (Real.log 2)).sub (hasDerivAt_id' x)).congr_deriv
      (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact hlog_eq t (Set.mem_Ioi.mp ht).le
  have hnot_unimodal : ¬ IsUnimodalOn (densityRatio fP fQ) (Set.Ioi 0) := by
    rw [isUnimodalOn_iff]
    rintro ⟨m, hm_mem, hm_mono, _⟩
    have hm_pos : 0 < m := hm_mem
    have hhalf_mem : m / 2 ∈ Set.Ioi (0 : ℝ) := half_pos hm_pos
    have hhalf_le : m / 2 ≤ m := half_le_self hm_pos.le
    have hle := hm_mono ⟨hhalf_mem, hhalf_le⟩ ⟨hm_mem, le_rfl⟩ hhalf_le
    rw [densityRatio_of_pos (expDensityNNReal_pos zero_lt_one hm_pos.le),
      densityRatio_of_pos (expDensityNNReal_pos zero_lt_one hhalf_mem.le),
      ENNReal.ofReal_le_ofReal_iff (by positivity),
      hratio_eq (m / 2) hhalf_mem.le, hratio_eq m hm_pos.le] at hle
    have hexp_le : Real.exp (-m / 2) ≤ Real.exp (-m) := by
      have hneg : -(m / 2) = -m / 2 := by ring
      rw [hneg] at hle
      linarith
    rw [Real.exp_le_exp] at hexp_le
    linarith
  have hlim_zero : Tendsto (densityRatio fP fQ) (𝓝[>] 0) (𝓝 (ENNReal.ofReal 2)) := by
    have hcont : Continuous (fun x : ℝ ↦ ENNReal.ofReal (2 * Real.exp (-x))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have hlim' : Tendsto (fun x : ℝ ↦ ENNReal.ofReal (2 * Real.exp (-x)))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal (2 * Real.exp (-0)))) :=
      hcont.continuousWithinAt
    have h0_eq : ENNReal.ofReal (2 * Real.exp (-(0 : ℝ))) = ENNReal.ofReal 2 := by norm_num
    rw [h0_eq] at hlim'
    refine hlim'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
    rw [densityRatio_of_pos (expDensityNNReal_pos zero_lt_one hx0), hratio_eq x hx0]
  obtain ⟨hsto_hr, hsto_lim⟩ := cor_lc_endpoints_real
    (measurable_expDensityNNReal 2) (measurable_expDensityNNReal 1)
    (J := Set.Ici 0)
    (fun _ hx ↦ ⟨expDensityNNReal_eq_zero_of_not_nonneg hx,
      expDensityNNReal_eq_zero_of_not_nonneg hx⟩)
    (x₀ := 0) (fun _ hx ↦ hx) zero_lt_one (fun _ hx ↦ hx.1.le) hlc hlim_zero
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_two]
    norm_num
  have hsto : StochLe (expMeasure 2) (expMeasure 1) := by
    rw [← hP_eq, ← hQ_eq]
    exact hsto_lim.mpr h1
  have hhr : HazardRateOrderLe (expMeasure 2) (expMeasure 1) := by
    rw [← hP_eq, ← hQ_eq]
    exact hsto_hr.mp (by rw [hP_eq, hQ_eq]; exact hsto)
  exact ⟨hlc, hnot_unimodal, hsto, hhr⟩

end CorLcEndpointsWitness

/-! ### Shared `ℝ≥0` Density Helper for `TauCeti.Probability.uniformMeasure a b` -/

section UniformIccHelper

private noncomputable def uniformIccNNReal (a b x : ℝ) : ℝ≥0 :=
  if a ≤ x ∧ x ≤ b then Real.toNNReal ((b - a)⁻¹) else 0

private lemma measurable_uniformIccNNReal (a b : ℝ) : Measurable (uniformIccNNReal a b) :=
  Measurable.ite (measurableSet_Ici.inter measurableSet_Iic)
    measurable_const measurable_const

private lemma withDensity_uniformIccNNReal_eq {a b : ℝ} (hab : a < b) :
    (volume.withDensity fun x ↦ (uniformIccNNReal a b x : ℝ≥0∞)) =
      TauCeti.Probability.uniformMeasure a b := by
  rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := a))] with x hx
  simp only [mem_compl_iff] at hx
  by_cases hx_mem : x ∈ Set.Ioc a b
  · have hcc : a ≤ x ∧ x ≤ b := ⟨hx_mem.1.le, hx_mem.2⟩
    have hpos : (b - a).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sub_pos.mpr hab)).ne'
    simp [uniformIccNNReal, hcc, pdf.uniformPDF, hx_mem, Real.volume_Ioc,
      Real.toNNReal_inv, ENNReal.coe_inv hpos, ENNReal.ofReal]
  · have hcc : ¬ (a ≤ x ∧ x ≤ b) := fun h ↦
      hx_mem ⟨lt_of_le_of_ne h.1 (Ne.symm hx), h.2⟩
    simp [uniformIccNNReal, hcc, pdf.uniformPDF, hx_mem]

end UniformIccHelper

/-! ### 2. Lemma 2.6 (Forward Direction): Non-strict `φ ≥ 0` near `x₀` when `φ(x₀) = 0` -/

section LemTailMeanZeroFlatWitness

/-- Step score on `[0, 4]`:
`0` on `[0, 1]`, `-1` on `(1, 2]`, `+2` on `(2, 3]`, and `-1` on `(3, 4]`. -/
noncomputable def flatZeroStepScore (x : ℝ) : ℝ :=
  if x ≤ 1 then 0
  else if x ≤ 2 then -1
  else if x ≤ 3 then 2
  else -1

private lemma measurable_flatZeroStepScore : Measurable flatZeroStepScore := by
  unfold flatZeroStepScore
  refine Measurable.ite measurableSet_Iic measurable_const ?_
  refine Measurable.ite measurableSet_Iic measurable_const ?_
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

private lemma setIntegral_uniform04_eq {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : s ⊆ Set.Icc (0 : ℝ) 4) (f : ℝ → ℝ) :
    ∫ x in s, f x ∂(TauCeti.Probability.uniformMeasure 0 4) =
      (1 / 4 : ℝ) * ∫ x in s, f x := by
  rw [← withDensity_uniformIccNNReal_eq (by norm_num : (0 : ℝ) < 4),
    setIntegral_withDensity_eq_setIntegral_smul (measurable_uniformIccNNReal 0 4) _ hs]
  have hcongr : Set.EqOn
      (fun x ↦ uniformIccNNReal 0 4 x • f x)
      (fun x ↦ (1 / 4 : ℝ) * f x) s := by
    intro x hx
    have hx_cc := hsub hx
    simp [uniformIccNNReal, hx_cc.1, hx_cc.2, NNReal.smul_def, smul_eq_mul]
  rw [setIntegral_congr_fun hs hcongr, integral_const_mul]

/-- **Flat-zero right-neighbourhood counterexample under `U[0, 4]`**: `flatZeroStepScore` is
integrable with mean `0`, satisfies `HasTwoSignChangesNonposTail`, has `φ(0) = 0` and `φ ≥ 0`
(identically `0`) on `(0, 1)`, yet has strictly positive conditional tail mean
`E_μ[φ(X) | X ≥ 2] = 1/2 > 0`. -/
theorem lem_tail_mean_sign_zero_flat_witness :
    let μ := TauCeti.Probability.uniformMeasure 0 4
    IntegrableOn flatZeroStepScore (Set.Icc 0 4) μ ∧
      ∫ x in Set.Icc (0 : ℝ) 4, flatZeroStepScore x ∂μ = 0 ∧
      HasTwoSignChangesNonposTail flatZeroStepScore (Set.Icc 0 4) ∧
      flatZeroStepScore 0 = 0 ∧
      (∃ δ > 0, ∀ z ∈ Set.Icc (0 : ℝ) 4, 0 < z → z < 0 + δ → 0 ≤ flatZeroStepScore z) ∧
      (2 : ℝ) ∈ Set.Icc (0 : ℝ) 4 ∧
      0 < upperTail μ 2 ∧
      0 < conditionalTailMean μ flatZeroStepScore 2 := by
  dsimp only
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (0 : ℝ) 4) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hint_all : Integrable flatZeroStepScore (TauCeti.Probability.uniformMeasure 0 4) := by
    refine Integrable.of_bound measurable_flatZeroStepScore.aestronglyMeasurable 2 ?_
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs]
    unfold flatZeroStepScore
    split_ifs <;> norm_num
  have hint_on : IntegrableOn flatZeroStepScore (Set.Icc 0 4)
      (TauCeti.Probability.uniformMeasure 0 4) :=
    hint_all.integrableOn
  have h01 : ∫ x in (0 : ℝ)..1, flatZeroStepScore x = 0 := by
    have hcongr : Set.EqOn flatZeroStepScore (fun _ ↦ (0 : ℝ)) (Set.uIcc 0 1) := by
      intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      unfold flatZeroStepScore
      split_ifs <;> linarith [hx.1, hx.2]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have h12 : ∫ x in (1 : ℝ)..2, flatZeroStepScore x = -1 := by
    have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (1 : ℝ) 2 → flatZeroStepScore x = -1 := by
      refine Eventually.of_forall fun x hx ↦ ?_
      rw [Set.uIoc_of_le (by norm_num)] at hx
      unfold flatZeroStepScore
      split_ifs <;> linarith [hx.1, hx.2]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const]
    norm_num
  have h23 : ∫ x in (2 : ℝ)..3, flatZeroStepScore x = 2 := by
    have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (2 : ℝ) 3 → flatZeroStepScore x = 2 := by
      refine Eventually.of_forall fun x hx ↦ ?_
      rw [Set.uIoc_of_le (by norm_num)] at hx
      unfold flatZeroStepScore
      split_ifs <;> linarith [hx.1, hx.2]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const]
    norm_num
  have h34 : ∫ x in (3 : ℝ)..4, flatZeroStepScore x = -1 := by
    have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (3 : ℝ) 4 → flatZeroStepScore x = -1 := by
      refine Eventually.of_forall fun x hx ↦ ?_
      rw [Set.uIoc_of_le (by norm_num)] at hx
      unfold flatZeroStepScore
      split_ifs <;> linarith [hx.1, hx.2]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const]
    norm_num
  have hint_vol : IntegrableOn flatZeroStepScore (Set.Icc (0 : ℝ) 4) volume := by
    refine IntegrableOn.of_bound measure_Icc_lt_top
      measurable_flatZeroStepScore.aestronglyMeasurable 2 ?_
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs]
    unfold flatZeroStepScore
    split_ifs <;> norm_num
  have hint_uIcc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 4 →
      IntervalIntegrable flatZeroStepScore volume a b := fun a b ha hab hb ↦
    (hint_vol.mono_set (by
      rw [Set.uIcc_of_le hab]
      exact Set.Icc_subset_Icc ha hb)).intervalIntegrable
  have hmean : ∫ x in Set.Icc (0 : ℝ) 4, flatZeroStepScore x
      ∂(TauCeti.Probability.uniformMeasure 0 4) = 0 := by
    rw [setIntegral_uniform04_eq measurableSet_Icc Set.Subset.rfl,
      ← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4),
      ← intervalIntegral.integral_add_adjacent_intervals (b := 1)
        (hint_uIcc 0 1 le_rfl zero_le_one (by norm_num))
        (hint_uIcc 1 4 zero_le_one (by norm_num) le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals (a := 1) (b := 2) (c := 4)
        (hint_uIcc 1 2 zero_le_one (by norm_num) (by norm_num))
        (hint_uIcc 2 4 (by norm_num) (by norm_num) le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals (a := 2) (b := 3) (c := 4)
        (hint_uIcc 2 3 (by norm_num) (by norm_num) (by norm_num))
        (hint_uIcc 3 4 (by norm_num) (by norm_num) le_rfl),
      h01, h12, h23, h34]
    norm_num
  have hsign : HasTwoSignChangesNonposTail flatZeroStepScore (Set.Icc 0 4) := by
    refine ⟨2, 3, by norm_num, ?_, ?_, ?_⟩
    · intro x _ hlt
      unfold flatZeroStepScore
      split_ifs <;> linarith
    · intro x _ hgt hlt
      unfold flatZeroStepScore
      split_ifs <;> linarith
    · intro x _ hgt
      unfold flatZeroStepScore
      split_ifs <;> linarith
  have h0 : flatZeroStepScore 0 = 0 := by
    unfold flatZeroStepScore
    split_ifs <;> linarith
  have hnhds :
      ∃ δ > 0, ∀ z ∈ Set.Icc (0 : ℝ) 4, 0 < z → z < 0 + δ → 0 ≤ flatZeroStepScore z := by
    refine ⟨1, zero_lt_one, fun z _ _ hz1 ↦ ?_⟩
    unfold flatZeroStepScore
    split_ifs <;> linarith
  have htail_eq : upperTail (TauCeti.Probability.uniformMeasure 0 4) 2 = 1 / 2 := by
    rw [upperTail_def, Measure.real,
      ← withDensity_uniformIccNNReal_eq (by norm_num : (0 : ℝ) < 4),
      withDensity_apply _ measurableSet_Ici]
    have hcongr : Set.EqOn (fun x ↦ (uniformIccNNReal 0 4 x : ℝ≥0∞))
        ((Set.Icc (2 : ℝ) 4).indicator fun _ ↦ ENNReal.ofReal (1 / 4)) (Set.Ici 2) := by
      intro x hx
      by_cases hx4 : x ≤ 4
      · have h04 : (0 : ℝ) ≤ x ∧ x ≤ 4 := ⟨by linarith [Set.mem_Ici.mp hx], hx4⟩
        have h24 : x ∈ Set.Icc (2 : ℝ) 4 := ⟨hx, hx4⟩
        simp [uniformIccNNReal, h04, h24, ENNReal.ofReal]
      · push Not at hx4
        have hnot04 : ¬ ((0 : ℝ) ≤ x ∧ x ≤ 4) := fun h ↦ not_lt_of_ge h.2 hx4
        have hnot24 : x ∉ Set.Icc (2 : ℝ) 4 := fun h ↦ not_lt_of_ge h.2 hx4
        simp [uniformIccNNReal, hnot04, hnot24]
    rw [setLIntegral_congr_fun measurableSet_Ici hcongr,
      lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc]
    have hinter : Set.Icc (2 : ℝ) 4 ∩ Set.Ici 2 = Set.Icc 2 4 :=
      Set.inter_eq_left.mpr Set.Icc_subset_Ici_self
    rw [hinter, setLIntegral_const, Real.volume_Icc]
    norm_num [← ENNReal.ofReal_mul]
  have htail_pos : 0 < upperTail (TauCeti.Probability.uniformMeasure 0 4) 2 := by
    rw [htail_eq]
    norm_num
  have htail_int : ∫ x in Set.Ici (2 : ℝ), flatZeroStepScore x
      ∂(TauCeti.Probability.uniformMeasure 0 4) = 1 / 4 := by
    have hsupp : Set.EqOn
        (fun x ↦ uniformIccNNReal 0 4 x • flatZeroStepScore x)
        ((Set.Icc (2 : ℝ) 4).indicator fun x ↦ (1 / 4 : ℝ) * flatZeroStepScore x)
        (Set.Ici 2) := by
      intro x hx
      by_cases hx4 : x ≤ 4
      · have h04 : (0 : ℝ) ≤ x ∧ x ≤ 4 := ⟨by linarith [Set.mem_Ici.mp hx], hx4⟩
        have h24 : x ∈ Set.Icc (2 : ℝ) 4 := ⟨hx, hx4⟩
        simp [uniformIccNNReal, h04, h24, NNReal.smul_def, smul_eq_mul]
      · push Not at hx4
        have hnot04 : ¬ ((0 : ℝ) ≤ x ∧ x ≤ 4) := fun h ↦ not_lt_of_ge h.2 hx4
        have hnot24 : x ∉ Set.Icc (2 : ℝ) 4 := fun h ↦ not_lt_of_ge h.2 hx4
        simp [uniformIccNNReal, hnot04, hnot24]
    rw [← withDensity_uniformIccNNReal_eq (by norm_num : (0 : ℝ) < 4),
      setIntegral_withDensity_eq_setIntegral_smul
        (measurable_uniformIccNNReal 0 4) _ measurableSet_Ici,
      setIntegral_congr_fun measurableSet_Ici hsupp,
      integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc]
    have hinter : Set.Icc (2 : ℝ) 4 ∩ Set.Ici 2 = Set.Icc 2 4 :=
      Set.inter_eq_left.mpr Set.Icc_subset_Ici_self
    rw [hinter, integral_const_mul, ← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by norm_num : (2 : ℝ) ≤ 4),
      ← intervalIntegral.integral_add_adjacent_intervals (b := 3)
        (hint_uIcc 2 3 (by norm_num) (by norm_num) (by norm_num))
        (hint_uIcc 3 4 (by norm_num) (by norm_num) le_rfl),
      h23, h34]
    norm_num
  have hcond_pos : 0 < conditionalTailMean (TauCeti.Probability.uniformMeasure 0 4)
      flatZeroStepScore 2 := by
    rw [conditionalTailMean_def, htail_int, htail_eq]
    norm_num
  exact ⟨hint_on, hmean, hsign, h0, hnhds, by norm_num, htail_pos, hcond_pos⟩

end LemTailMeanZeroFlatWitness

/-! ### 3. Lemma 2.6 (Converse Direction on `ℝ`): Atomless Left Endpoint `x₀` -/

section LemTailMeanConverseAtomWitness

/-- Score `φ(x) = if x = 0 then -1 else 1 - 2x` on `[0, 1]`. -/
noncomputable def atomJumpLinearScore (x : ℝ) : ℝ :=
  if x = 0 then -1 else 1 - 2 * x

private lemma measurable_atomJumpLinearScore : Measurable atomJumpLinearScore :=
  Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

private lemma atomJumpLinearScore_ae_eq :
    atomJumpLinearScore =ᵐ[volume] fun x : ℝ ↦ 1 - 2 * x := by
  filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := (0 : ℝ)))] with x hx
  simp only [mem_compl_iff] at hx
  exact ite_eq_right hx

/-- **Atomless left-endpoint jump counterexample under `U[0, 1]`**: `atomJumpLinearScore` is
integrable with mean `0`, satisfies `HasTwoSignChangesNonposTail`, and has
`E_μ[φ(X) | X ≥ x] ≤ 0` for every `x ∈ [0, 1]` with `F̄_μ(x) > 0`, yet `φ(0) = -1 < 0`. -/
theorem lem_tail_mean_sign_converse_atom_witness :
    let μ := TauCeti.Probability.uniformMeasure 0 1
    IntegrableOn atomJumpLinearScore (Set.Icc 0 1) μ ∧
      ∫ x in Set.Icc (0 : ℝ) 1, atomJumpLinearScore x ∂μ = 0 ∧
      HasTwoSignChangesNonposTail atomJumpLinearScore (Set.Icc 0 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < upperTail μ x →
        conditionalTailMean μ atomJumpLinearScore x ≤ 0) ∧
      atomJumpLinearScore 0 < 0 := by
  dsimp only
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have hint_all : Integrable atomJumpLinearScore (TauCeti.Probability.uniformMeasure 0 1) := by
    refine Integrable.of_bound measurable_atomJumpLinearScore.aestronglyMeasurable 2 ?_
    rw [← withDensity_uniformIccNNReal_eq zero_lt_one,
      ae_withDensity_iff (measurable_uniformIccNNReal 0 1).coe_nnreal_ennreal]
    filter_upwards [atomJumpLinearScore_ae_eq] with x hx hdens
    rw [hx, Real.norm_eq_abs]
    by_cases hx_cc : (0 : ℝ) ≤ x ∧ x ≤ 1
    · rw [abs_le]
      exact ⟨by linarith [hx_cc.2], by linarith [hx_cc.1]⟩
    · simp [uniformIccNNReal, hx_cc] at hdens
  have hint_on : IntegrableOn atomJumpLinearScore (Set.Icc 0 1)
      (TauCeti.Probability.uniformMeasure 0 1) :=
    hint_all.integrableOn
  have hanti_lin : ∀ a b : ℝ, ∫ x in a..b, (1 - 2 * x) = (b - b ^ 2) - (a - a ^ 2) := fun a b ↦ by
    have hanti : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t - t ^ 2) (1 - 2 * x) x := fun x ↦ by
      convert ((hasDerivAt_id' x).sub (hasDerivAt_pow 2 x)) using 1
      ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hanti x)
      ((by fun_prop : Continuous fun x : ℝ ↦ 1 - 2 * x).intervalIntegrable _ _)
  have hmean : ∫ x in Set.Icc (0 : ℝ) 1, atomJumpLinearScore x
      ∂(TauCeti.Probability.uniformMeasure 0 1) = 0 := by
    rw [← withDensity_uniformIccNNReal_eq zero_lt_one,
      setIntegral_withDensity_eq_setIntegral_smul
        (measurable_uniformIccNNReal 0 1) _ measurableSet_Icc]
    have hae : ∀ᵐ x ∂volume, x ∈ Set.Icc (0 : ℝ) 1 →
        uniformIccNNReal 0 1 x • atomJumpLinearScore x = 1 - 2 * x := by
      filter_upwards [atomJumpLinearScore_ae_eq] with x hx hx_cc
      simp [uniformIccNNReal, hx_cc.1, hx_cc.2, hx]
    rw [setIntegral_congr_ae measurableSet_Icc hae, ← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le zero_le_one, hanti_lin]
    norm_num
  have hsign : HasTwoSignChangesNonposTail atomJumpLinearScore (Set.Icc 0 1) := by
    refine ⟨0, 1 / 2, by norm_num, fun x hx hlt ↦ False.elim (not_lt_of_ge hx.1 hlt), ?_, ?_⟩
    · intro x _ hgt _
      unfold atomJumpLinearScore
      rw [ite_eq_right hgt.ne']
      linarith
    · intro x _ hgt
      unfold atomJumpLinearScore
      rw [ite_eq_right (by linarith)]
      linarith
  have hcond : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < upperTail (TauCeti.Probability.uniformMeasure 0 1) x →
      conditionalTailMean (TauCeti.Probability.uniformMeasure 0 1) atomJumpLinearScore x ≤ 0 := by
    intro x hx hpos
    have hx1 : x < 1 := by
      by_contra hge
      push Not at hge
      have hx_eq1 : x = 1 := le_antisymm hx.2 hge
      subst hx_eq1
      have hzero : upperTail (TauCeti.Probability.uniformMeasure 0 1) 1 = 0 := by
        rw [upperTail_def, Measure.real, ← withDensity_uniformIccNNReal_eq zero_lt_one,
          withDensity_apply _ measurableSet_Ici, ENNReal.toReal_eq_zero_iff]
        left
        rw [setLIntegral_eq_zero_iff' measurableSet_Ici
          (measurable_uniformIccNNReal 0 1).coe_nnreal_ennreal.aemeasurable]
        filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := (1 : ℝ)))] with y hy hy1
        simp only [mem_compl_iff] at hy
        have hnot_cc : ¬ ((0 : ℝ) ≤ y ∧ y ≤ 1) := fun h ↦ hy (le_antisymm h.2 hy1)
        simp [uniformIccNNReal, hnot_cc]
      rw [hzero] at hpos
      exact lt_irrefl 0 hpos
    refine (conditionalTailMean_nonpos_iff hpos).mpr ?_
    rw [← withDensity_uniformIccNNReal_eq zero_lt_one,
      setIntegral_withDensity_eq_setIntegral_smul
        (measurable_uniformIccNNReal 0 1) _ measurableSet_Ici]
    have hae : ∀ᵐ y ∂volume, y ∈ Set.Ici x →
        uniformIccNNReal 0 1 y • atomJumpLinearScore y =
          (Set.Icc x 1).indicator (fun z ↦ 1 - 2 * z) y := by
      filter_upwards [atomJumpLinearScore_ae_eq] with y hy hyx
      by_cases hy1 : y ≤ 1
      · have h01 : (0 : ℝ) ≤ y ∧ y ≤ 1 := ⟨hx.1.trans hyx, hy1⟩
        have hx1_mem : y ∈ Set.Icc x 1 := ⟨hyx, hy1⟩
        simp [uniformIccNNReal, h01, hx1_mem, hy]
      · push Not at hy1
        have hnot01 : ¬ ((0 : ℝ) ≤ y ∧ y ≤ 1) := fun h ↦ not_lt_of_ge h.2 hy1
        have hnotx1 : y ∉ Set.Icc x 1 := fun h ↦ not_lt_of_ge h.2 hy1
        simp [uniformIccNNReal, hnot01, hnotx1]
    rw [setIntegral_congr_ae measurableSet_Ici hae,
      integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc]
    have hinter : Set.Icc x 1 ∩ Set.Ici x = Set.Icc x 1 :=
      Set.inter_eq_left.mpr Set.Icc_subset_Ici_self
    rw [hinter, ← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le hx1.le, hanti_lin]
    nlinarith [hx.1, hx1]
  have h0_neg : atomJumpLinearScore 0 < 0 := by
    unfold atomJumpLinearScore
    simp
  exact ⟨hint_on, hmean, hsign, hcond, h0_neg⟩

end LemTailMeanConverseAtomWitness

end Papers.arxiv_2605_11973
