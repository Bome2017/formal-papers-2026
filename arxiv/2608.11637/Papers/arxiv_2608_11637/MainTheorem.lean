module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wu, Wei Xu, "Uniform Local Asymptotics
   for Lévy Processes with Subexponential Jumps", arXiv:2608.11637,
   https://arxiv.org/abs/2608.11637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11637.BigJumpCompoundPoisson
public import Papers.arxiv_2608_11637.SmallJumpMartingale

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Main Uniform Local Large-Deviation Theorem (`Main.Thm`)

Formalizes Theorem 1.3 (`\label{Main.Thm}`, `\label{main.eqn}`, lines 310–315 and proof
lines 696–957) of `arXiv:2608.11637` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2608.11637».main_theorem`

## Source correspondence

- `26LocalProbSub1001.tex` (`arXiv:2608.11637`), Section 1.1 (lines 310–315) and Section 3
  (lines 696–957): `\label{Main.Thm}`, `\label{main.eqn}`, `\label{main.eqn01}`,
  `\label{main.eqn02}`, `\label{main.eqn03}`.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_11637

open Filter MeasureTheory ProbabilityTheory Set Asymptotics TauCeti.Probability
open scoped ENNReal NNReal Topology Asymptotics

/-! ### 1. General Disintegration, Scale Comparison, and Limit Helpers -/

private lemma tendsto_enorm_zero_main {ι : Type*} {l : Filter ι} {g : ι → ℝ≥0∞}
    (h : ∀ ε > (0 : ℝ), ∀ᶠ x in l, g x ≤ ENNReal.ofReal ε) : Tendsto g l (𝓝 0) :=
  ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ by
    rcases eq_or_ne ε ∞ with rfl | ht; · exact Eventually.of_forall fun _ ↦ le_top
    simpa only [ENNReal.ofReal_toReal ht] using h ε.toReal (ENNReal.toReal_pos hε.ne' ht)

private lemma levy_Ioc_pos_main {ν : Measure ℝ} (hν : IsLevyMeasure ν) {x δ₀ δ : ℝ} (hx0 : 0 < x)
    (hνx : 0 < ν.real (Ioc x (x + δ₀))) (hδ : δ₀ ≤ δ) : 0 < ν.real (Ioc x (x + δ)) := by
  have hfin : ν (Ioc x (x + δ)) ≠ ∞ := by
    have hsub : Ioc x (x + δ) ⊆ {y : ℝ | x ≤ ‖y‖} := fun y hy ↦ by
      change x ≤ ‖y‖; rw [Real.norm_eq_abs, abs_of_pos (hx0.trans hy.1)]; exact hy.1.le
    exact ne_top_of_le_ne_top (hν.measure_norm_ge_lt_top hx0).ne (measure_mono hsub)
  exact hνx.trans_le (measureReal_mono (Ioc_subset_Ioc_right (add_le_add_right hδ x)) hfin)

private lemma levy_localWindow_pos_main {ν : Measure ℝ} (hν : IsLevyMeasure ν) {x δ₀ : ℝ}
    (hx0 : 0 < x) (hδ₀ : 0 ≤ δ₀) (hνx : 0 < ν.real (Ioc x (x + δ₀))) {δ : ℝ≥0∞}
    (hδ : ENNReal.ofReal δ₀ ≤ δ) : 0 < ν.real (localWindow x δ) := by
  have hfin : ν (localWindow x δ) ≠ ∞ := by
    have hsub : localWindow x δ ⊆ {y : ℝ | x ≤ ‖y‖} := fun y hy ↦ by
      have hyx : x < y := localWindow_subset_Ioi x δ hy
      change x ≤ ‖y‖; rw [Real.norm_eq_abs, abs_of_pos (hx0.trans hyx)]; exact hyx.le
    exact ne_top_of_le_ne_top (hν.measure_norm_ge_lt_top hx0).ne (measure_mono hsub)
  have hwin := localWindow_mono x hδ
  rw [localWindow_ofReal_of_nonneg x hδ₀] at hwin
  exact hνx.trans_le (measureReal_mono hwin hfin)

private lemma integrable_bigJumpLaw_real_Ioc {σ : ℝ} {ν : Measure ℝ} {s x d : ℝ} :
    Integrable (fun y : ℝ ↦ (bigJumpLaw ν s).real (Ioc (x - y) (x - y + d)))
      (smallJumpLaw σ ν s) := by
  set μM := smallJumpLaw σ ν s; set μZ := bigJumpLaw ν s
  have hmem : ∀ y z : ℝ, y + z ∈ Ioc x (x + d) ↔ z ∈ Ioc (x - y) (x - y + d) := fun y z ↦ by
    simp only [mem_Ioc]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hl_meas : Measurable (fun y : ℝ ↦ μZ (Ioc (x - y) (x - y + d))) := by
    have heq : (fun y : ℝ ↦ μZ (Ioc (x - y) (x - y + d))) =
        fun y ↦ ∫⁻ z, (Ioc x (x + d)).indicator (1 : ℝ → ℝ≥0∞) (y + z) ∂μZ := by
      ext y
      rw [show (fun z ↦ (Ioc x (x + d)).indicator (1 : ℝ → ℝ≥0∞) (y + z)) =
          (Ioc (x - y) (x - y + d)).indicator 1 from funext fun z ↦ by
        by_cases hz : z ∈ Ioc (x - y) (x - y + d)
        · rw [indicator_of_mem hz, indicator_of_mem ((hmem y z).mpr hz)]; rfl
        · rw [indicator_of_notMem hz, indicator_of_notMem (mt (hmem y z).mp hz)],
        lintegral_indicator_one measurableSet_Ioc]
    rw [heq]
    exact ((measurable_one.indicator measurableSet_Ioc).comp measurable_add).lintegral_prod_right'
  exact Integrable.of_bound hl_meas.ennreal_toReal.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
    rw [Real.norm_of_nonneg measureReal_nonneg, measureReal_def]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one)

private lemma bigJumpLaw_real_Ioc_le_one (ν : Measure ℝ) (s a b : ℝ) :
    (bigJumpLaw ν s).real (Ioc a b) ≤ 1 := by
  rw [measureReal_def]; exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

private lemma integral_split_three {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : Integrable f μ) {a : ℝ} (ha : 0 ≤ a) :
    ∫ y, f y ∂μ = (∫ y in Icc (-a) a, f y ∂μ) + (∫ y in Ioi a, f y ∂μ) +
      (∫ y in Iio (-a), f y ∂μ) := by
  have hdis : Disjoint (Iio (-a)) (Icc (-a) a) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 (mem_Iio.mp h1)
  have h1 : (∫ y in Iic a, f y ∂μ) = (∫ y in Iio (-a), f y ∂μ) + (∫ y in Icc (-a) a, f y ∂μ) := by
    rw [← Iio_union_Icc_eq_Iic (by linarith : -a ≤ a)]
    exact setIntegral_union hdis measurableSet_Icc hf.integrableOn hf.integrableOn
  have h2 : ∫ y, f y ∂μ = (∫ y in Iic a, f y ∂μ) + (∫ y in Ioi a, f y ∂μ) := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := a)]
    exact setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf.integrableOn
      hf.integrableOn
  linarith

private lemma integral_split_four {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : Integrable f μ) {a m : ℝ} (ha : 0 ≤ a) (ham : a ≤ m) :
    ∫ y, f y ∂μ = (∫ y in Icc (-a) a, f y ∂μ) + (∫ y in Ioc a m, f y ∂μ) +
      (∫ y in Ioi m, f y ∂μ) + (∫ y in Iio (-a), f y ∂μ) := by
  have h1 := integral_split_three hf ha
  have h2 : (∫ y in Ioi a, f y ∂μ) = (∫ y in Ioc a m, f y ∂μ) + (∫ y in Ioi m, f y ∂μ) := by
    rw [← Ioc_union_Ioi_eq_Ioi ham]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hf.integrableOn hf.integrableOn
  linarith

private lemma integral_Icc_div_sub_one_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ}
    (hg : Integrable g μ) {a D ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁)
    (hpt : ∀ y ∈ Icc (-a) a, |g y / D - 1| ≤ ε₁) (htail : μ.real (Icc (-a) a)ᶜ ≤ ε₂) :
    |(∫ y in Icc (-a) a, g y ∂μ) / D - 1| ≤ ε₁ + ε₂ := by
  have hm : MeasurableSet (Icc (-a) a) := measurableSet_Icc
  have hid : (∫ y in Icc (-a) a, g y ∂μ) / D - 1 =
      (∫ y in Icc (-a) a, (g y / D - 1) ∂μ) - μ.real (Icc (-a) a)ᶜ := by
    have hsub := integral_sub (μ := μ.restrict (Icc (-a) a))
      (hg.integrableOn.div_const D) (integrable_const (1 : ℝ))
    simp only [setIntegral_const, smul_eq_mul, mul_one, integral_div] at hsub
    have hcomp : μ.real (Icc (-a) a) + μ.real (Icc (-a) a)ᶜ = 1 := by
      rw [measureReal_add_measureReal_compl hm, probReal_univ]
    linarith
  have hint_bd : |∫ y in Icc (-a) a, (g y / D - 1) ∂μ| ≤ ε₁ := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
      ((hg.integrableOn.div_const D).sub
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top μ _))).norm
      (integrableOn_const (C := ε₁) (hs := measure_ne_top μ _)) hm
      fun y hy ↦ by rw [Real.norm_eq_abs]; exact hpt y hy).trans ?_)
    rw [setIntegral_const, smul_eq_mul]
    exact mul_le_of_le_one_left hε₁
      ((measureReal_mono (subset_univ _) (by simp)).trans_eq probReal_univ)
  rw [hid]
  exact (abs_sub _ _).trans
    (by rw [abs_of_nonneg measureReal_nonneg]; exact add_le_add hint_bd htail)

private lemma integral_Iio_div_le {μ : Measure ℝ} [IsFiniteMeasure μ] {g : ℝ → ℝ}
    (hg : Integrable g μ) {a D C ε₁ : ℝ} (hD : 0 < D) (hC : 0 ≤ C)
    (hpt : ∀ y ∈ Iio a, g y ≤ C * D) (htail : μ.real (Iio a) ≤ ε₁) :
    (∫ y in Iio a, g y ∂μ) / D ≤ C * ε₁ := by
  have hint_bd : ∫ y in Iio a, g y ∂μ ≤ C * D * μ.real (Iio a) := by
    refine (setIntegral_mono_on hg.integrableOn
      (integrableOn_const (C := C * D) (hs := measure_ne_top μ _)) measurableSet_Iio hpt).trans ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  calc (∫ y in Iio a, g y ∂μ) / D ≤ C * D * μ.real (Iio a) / D :=
        div_le_div_of_nonneg_right hint_bd hD.le
    _ = C * μ.real (Iio a) := by field_simp [hD.ne']
    _ ≤ C * ε₁ := mul_le_mul_of_nonneg_left htail hC

private lemma eventually_smallJumpLaw_abs_le {σ : ℝ} {ν : Measure ℝ} {T ε : ℝ}
    (h : Tendsto (fun u : ℝ ↦ ⨆ s ∈ Ioc (0 : ℝ) T, smallJumpLaw σ ν s {y | u ≤ |y|})
      atTop (𝓝 0)) (hε : 0 < ε) :
    ∀ᶠ u : ℝ in atTop, ∀ s ∈ Ioc (0 : ℝ) T, (smallJumpLaw σ ν s).real {y | u ≤ |y|} ≤ ε := by
  have h1 := (ENNReal.tendsto_nhds_zero.mp h) (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  filter_upwards [h1] with u hu s hs
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hε.le ((iSup₂_le_iff.mp hu) s hs)

private lemma exists_scale_ratio_of_Ioc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {α : ℝ} {b : ℝ → ℝ} (hα : α ∈ Ioc (1 : ℝ) 2)
    (hb : SatisfiesFluctuationScale P X α b) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C₀ ≥ (1 : ℝ), ∃ T₀ > (0 : ℝ), ∀ T ≥ T₀, ∀ t ≥ T, ∀ s ∈ Ioc T t, ∀ x ≥ θ * t,
      b s ≤ C₀ * b x := by
  obtain ⟨b', hbn, hev_b', hbs', _⟩ :=
    exists_isNormalizedScale_eventuallyEq (ν := Measure.dirac 0) (zero_lt_one.trans hα.1) hb
  obtain ⟨C₀, hC₀, X_b, _, h_orv⟩ :=
    prop_204 hbn hbs'.isORegularlyVarying (η := max 1 θ⁻¹) (le_max_left _ _)
  obtain ⟨T_b, hTb⟩ := eventually_atTop.mp hev_b'
  obtain ⟨T_m, hmono⟩ := hb.exists_monotoneOn
  let T₀ := max 1 (max T_b (max T_m (max X_b (max (T_b / θ) (X_b / θ)))))
  refine ⟨C₀, hC₀, T₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun T hT t ht s hs x hx ↦ ?_⟩
  have ht_T₀ : T₀ ≤ t := hT.trans ht
  have hs_Tm : T_m ≤ s := ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hT))).trans hs.1.le
  have hbst : b s ≤ b t := hmono hs_Tm (hs_Tm.trans hs.2) hs.2
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht_T₀
  have htTb : T_b ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht_T₀
  have hxTb : T_b ≤ x := ((div_le_iff₀' hθ).mp ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ht_T₀)))))).trans hx
  have hxXb : X_b ≤ x := ((div_le_iff₀' hθ).mp ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ht_T₀)))))).trans hx
  have ht_mem : t ∈ Ioc 0 (max 1 θ⁻¹ * x) := ⟨zero_lt_one.trans_le ht1, by
    calc t = θ⁻¹ * (θ * t) := by field_simp [hθ.ne']
      _ ≤ θ⁻¹ * x := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hθ.le)
      _ ≤ max 1 θ⁻¹ * x := mul_le_mul_of_nonneg_right (le_max_right _ _)
          ((mul_nonneg hθ.le (zero_le_one.trans ht1)).trans hx)⟩
  have hbt_bx : b' t ≤ C₀ * b' x := (div_le_iff₀ (hbs'.pos x)).mp ((h_orv x hxXb).1 t ht_mem)
  rw [hTb t htTb, hTb x hxTb] at hbt_bx
  exact hbst.trans hbt_bx

private lemma scale_mul_eventually_le_main {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {α : ℝ} {b : ℝ → ℝ} (hb : SatisfiesFluctuationScale P X α b) {K c : ℝ}
    (hc : 0 < c) : ∀ᶠ x : ℝ in atTop, K * b x ≤ c * x := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (hb.tendsto_div_id_zero.const_mul K).eventually (gt_mem_nhds (by simpa using hc))]
    with x hx0 hlt
  linarith [(div_lt_iff₀ hx0).mp (by simpa [mul_div_assoc] using hlt : K * b x / x < c)]

/-! ### 2. Step 1: Compact-Window Estimates on $[\delta_0, 2 \delta_0]$ -/

private lemma main_step1_short {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ}
    {σ α : ℝ} {b : ℝ → ℝ} {ν : Measure ℝ} (hX : IsCenteredLevyProcess P X σ ν)
    (hα : α ∈ Ioc (1 : ℝ) 2) (hmom : Integrable (fun ω ↦ (max (X 1 ω) 0) ^ α) P)
    (hb : SatisfiesFluctuationScale P X α b) (hloc : SatisfiesLocalHeavyTail ν α b)
    {θ δ₀ T ε : ℝ} (hθ : 0 < θ) (hδ₀ : 0 < δ₀) (hT : 0 < T) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ s ∈ Ioc (0 : ℝ) T, ∀ x ≥ θ * t, ∀ δ ∈ Icc δ₀ (2 * δ₀),
      |P.real {ω | X s ω ∈ Ioc x (x + δ)} / (s * ν.real (Ioc x (x + δ))) - 1| ≤ ε := by
  let δ₁ := 2 * δ₀
  have hδ₀₁ : δ₀ ≤ δ₁ := by dsimp [δ₁]; linarith
  have h301 := (ENNReal.tendsto_nhds_zero.mp (lemma_301_tendsto hX hα hb hloc hmom hθ
    (K := 1) zero_le_one hδ₀ hδ₀₁)) (ENNReal.ofReal (ε / 4))
    (ENNReal.ofReal_pos.mpr (by positivity))
  obtain ⟨C₃₀₁, hC₃₀₁, t₃₀₁, ht₃₀₁, h301_bd⟩ :=
    lemma_301_bound hX hα hb hloc hmom hθ (K := 0) le_rfl hδ₀ hδ₀₁
  obtain ⟨C₂₀₂, hC₂₀₂, x₂₀₂, _, h202⟩ := prop_202 hX.isLevyMeasure hα hb hloc hδ₀
  obtain ⟨c_b, hc_b, h_rpow⟩ := hb.exists_rpow_le
  obtain ⟨X_ν, hX_ν⟩ := eventually_atTop.mp (hloc.eventually_measureReal_pos hδ₀)
  obtain ⟨U₁, hU₁⟩ := eventually_atTop.mp (eventually_smallJumpLaw_abs_le
    (tendsto_smallJumpLaw_abs_ge_shortTime hX T hT) (ε := ε / 4) (by positivity))
  obtain ⟨U₂, hU₂⟩ := eventually_atTop.mp (eventually_smallJumpLaw_abs_le
    (tendsto_smallJumpLaw_abs_ge_shortTime hX T hT) (ε := ε / (4 * C₃₀₁)) (by positivity))
  obtain ⟨U_tail, hU_tail⟩ := eventually_atTop.mp
    (eventually_smallJumpLaw_Ioi_div_le hX hT (ε := 1 / 2) ⟨by norm_num, by norm_num⟩)
  have h_b_top := hb.tendsto_atTop (zero_lt_one.trans hα.1)
  have h_log_ev : ∀ᶠ x : ℝ in atTop,
      4 * C₂₀₂ * c_b⁻¹ + 4 ≤ Real.log (b x) ∧ Real.exp (-(b x / 4)) ≤ ε / 4 := by
    have hlog_top : Tendsto (fun x : ℝ ↦ Real.log (b x)) atTop atTop :=
      Real.tendsto_log_atTop.comp h_b_top
    have hexp_lim : Tendsto (fun x : ℝ ↦ Real.exp (-(b x / 4))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp (h_b_top.atTop_div_const
        (by norm_num)))
    exact (hlog_top.eventually_ge_atTop _).and (hexp_lim.eventually_le_const (by positivity))
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (max 1 (max x₂₀₂ X_ν))).and
    (h_log_ev.and ((h_b_top.eventually_ge_atTop (max 1 (max U₁ (max U₂ U_tail)))).and h_rpow)))
  filter_upwards [eventually_ge_atTop (max T (max t₃₀₁ (max (X₀ / θ) 1))), h301]
    with t ht h301t s hs x hx δ hδ
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have ht301 : t₃₀₁ ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have hxX₀ : X₀ ≤ x := ((div_le_iff₀' hθ).mp ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ht)))).trans hx
  obtain ⟨hx_lo, ⟨_, hexp_le⟩, ⟨hbx_max, hcb_le⟩⟩ := hX₀ x hxX₀
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx_lo
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hxx_202 : x₂₀₂ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx_lo
  have hxx_ν : X_ν ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx_lo
  have hν_pos : 0 < ν.real (Ioc x (x + δ)) :=
    levy_Ioc_pos_main hX.isLevyMeasure hx0 (hX_ν x hxx_ν) hδ.1
  have hD_pos : 0 < s * ν.real (Ioc x (x + δ)) := mul_pos hs.1 hν_pos
  have hs_t : s ∈ Ioc (0 : ℝ) t := ⟨hs.1, hs.2.trans htT⟩
  let μM := smallJumpLaw σ ν s
  let g (y : ℝ) : ℝ := (bigJumpLaw ν s).real (Ioc (x - y) (x - y + δ))
  have hg_int : Integrable g μM := integrable_bigJumpLaw_real_Ioc
  have hdis := prob_localWindow_eq_integral_smallJumpLaw hX hs.1.le x (ENNReal.ofReal δ)
  rw [localWindow_ofReal_of_nonneg x (hδ₀.trans_le hδ.1).le] at hdis
  simp_rw [localWindow_ofReal_of_nonneg _ (hδ₀.trans_le hδ.1).le] at hdis
  have hsplit := integral_split_three hg_int (hb.pos x).le
  have hS₁ : |((∫ y in Icc (-b x) (b x), g y ∂μM) / (s * ν.real (Ioc x (x + δ))) - 1)| ≤
      ε / 4 + ε / 4 := by
    refine integral_Icc_div_sub_one_le hg_int (by positivity) (fun y hy ↦ ?_) ?_
    · have hy' : y ∈ Icc (-1 * b x) (1 * b x) := by simpa using hy
      have hst := (iSup₂_le_iff.mp ((iSup₂_le_iff.mp ((iSup₂_le_iff.mp
        ((iSup₂_le_iff.mp h301t) s hs_t)) x hx)) y hy')) δ hδ
      rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hst
    · have hU₁b : U₁ ≤ b x := ((le_max_left _ _).trans (le_max_right _ _)).trans hbx_max
      have hsub : (Icc (-b x) (b x))ᶜ ⊆ {y : ℝ | b x ≤ |y|} := fun y hy ↦ by
        rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hy
        change b x ≤ |y|
        rcases hy with h1 | h2
        · linarith [abs_of_neg (by linarith [hb.pos x] : y < 0)]
        · exact h2.le.trans (le_abs_self y)
      exact (measureReal_mono hsub (by simp)).trans (hU₁ (b x) hU₁b s hs)
  have hS₂ : (∫ y in Ioi (b x), g y ∂μM) / (s * ν.real (Ioc x (x + δ))) ≤ ε / 4 := by
    have hbd_int : ∫ y in Ioi (b x), g y ∂μM ≤ μM.real (Ioi (b x)) := by
      refine (setIntegral_mono_on hg_int.integrableOn
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top μM _)) measurableSet_Ioi
        fun y _ ↦ bigJumpLaw_real_Ioc_le_one ν s (x - y) (x - y + δ)).trans ?_
      simp
    have h202_x := h202 x hxx_202 (ENNReal.ofReal δ) (ENNReal.ofReal_le_ofReal hδ.1)
    rw [localWindow_ofReal_of_nonneg x (hδ₀.trans_le hδ.1).le] at h202_x
    have hbx_Ut : U_tail ≤ b x := ((le_max_right _ _).trans (le_max_right _ _)).trans
      ((le_max_right _ _).trans hbx_max)
    have hsm_x := hU_tail (b x) hbx_Ut s hs
    have h1α : 1 - 1 / α ≤ 1 / α := by
      have : 1 / α ≥ 1 / 2 := one_div_le_one_div_of_le (zero_lt_one.trans hα.1) hα.2
      linarith
    have hx_rpow : x ^ (1 - 1 / α) ≤ c_b⁻¹ * b x := by
      calc x ^ (1 - 1 / α) ≤ x ^ (1 / α) := Real.rpow_le_rpow_of_exponent_le hx1 h1α
        _ = c_b⁻¹ * (c_b * x ^ (1 / α)) := by field_simp [hc_b.ne']
        _ ≤ c_b⁻¹ * b x := mul_le_mul_of_nonneg_left hcb_le (inv_nonneg.mpr hc_b.le)
    have hexp_comb : C₂₀₂ * x ^ (1 - 1 / α) - (1 / 2 * b x * Real.log (b x)) ≤ -(b x / 4) := by
      have h1 : C₂₀₂ * x ^ (1 - 1 / α) ≤ (C₂₀₂ * c_b⁻¹) * b x :=
        (mul_le_mul_of_nonneg_left hx_rpow hC₂₀₂.le).trans_eq (by ring)
      have h2 : b x * (4 * C₂₀₂ * c_b⁻¹ + 4) ≤ b x * Real.log (b x) :=
        mul_le_mul_of_nonneg_left (hX₀ x hxX₀).2.1.1 (hb.pos x).le
      have h3 : 0 ≤ C₂₀₂ * c_b⁻¹ * b x :=
        mul_nonneg (mul_nonneg hC₂₀₂.le (inv_nonneg.mpr hc_b.le)) (hb.pos x).le
      linarith only [h1, h2, h3, hb.pos x]
    have hdiv_le : μM.real (Ioi (b x)) / (s * ν.real (Ioc x (x + δ))) ≤
        (μM.real (Ioi (b x)) / s) * Real.exp (C₂₀₂ * x ^ (1 - 1 / α)) := by
      rw [show μM.real (Ioi (b x)) / (s * ν.real (Ioc x (x + δ))) =
          (μM.real (Ioi (b x)) / s) * (ν.real (Ioc x (x + δ)))⁻¹ by ring]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg measureReal_nonneg hs.1.le)
      rw [show C₂₀₂ * x ^ (1 - 1 / α) = -(-C₂₀₂ * x ^ (1 - 1 / α)) by ring, Real.exp_neg]
      exact (inv_le_inv₀ hν_pos (Real.exp_pos _)).mpr h202_x
    calc (∫ y in Ioi (b x), g y ∂μM) / (s * ν.real (Ioc x (x + δ)))
        ≤ μM.real (Ioi (b x)) / (s * ν.real (Ioc x (x + δ))) :=
          div_le_div_of_nonneg_right hbd_int hD_pos.le
      _ ≤ (μM.real (Ioi (b x)) / s) * Real.exp (C₂₀₂ * x ^ (1 - 1 / α)) := hdiv_le
      _ ≤ Real.exp (-(1 / 2 * b x * Real.log (b x))) * Real.exp (C₂₀₂ * x ^ (1 - 1 / α)) :=
          mul_le_mul_of_nonneg_right hsm_x (Real.exp_pos _).le
      _ = Real.exp (C₂₀₂ * x ^ (1 - 1 / α) - (1 / 2 * b x * Real.log (b x))) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(b x / 4)) := Real.exp_le_exp.mpr hexp_comb
      _ ≤ ε / 4 := hexp_le
  have hS₃ : (∫ y in Iio (-b x), g y ∂μM) / (s * ν.real (Ioc x (x + δ))) ≤ ε / 4 := by
    refine (integral_Iio_div_le hg_int hD_pos (C := C₃₀₁) (ε₁ := ε / (4 * C₃₀₁))
      hC₃₀₁.le (fun y hy ↦ ?_) ?_).trans_eq (by field_simp [hC₃₀₁.ne'])
    · have hy0 : y ≤ 0 * b x := by rw [zero_mul]; linarith [mem_Iio.mp hy, hb.pos x]
      exact (div_le_iff₀ hD_pos).mp (h301_bd t ht301 s hs_t x hx y hy0 δ hδ)
    · have hU₂b : U₂ ≤ b x := ((le_max_left _ _).trans (le_max_right _ _)).trans
        ((le_max_right _ _).trans hbx_max)
      have hsub : Iio (-b x) ⊆ {y : ℝ | b x ≤ |y|} := fun y (hy : y < -b x) ↦ by
        change b x ≤ |y|
        linarith [abs_of_neg (by linarith [hb.pos x] : y < 0)]
      exact (measureReal_mono hsub (by simp)).trans (hU₂ (b x) hU₂b s hs)
  have hI₂_nn : 0 ≤ (∫ y in Ioi (b x), g y ∂μM) / (s * ν.real (Ioc x (x + δ))) :=
    div_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ measureReal_nonneg) hD_pos.le
  have hI₃_nn : 0 ≤ (∫ y in Iio (-b x), g y ∂μM) / (s * ν.real (Ioc x (x + δ))) :=
    div_nonneg (setIntegral_nonneg measurableSet_Iio fun _ _ ↦ measureReal_nonneg) hD_pos.le
  rw [hdis, hsplit]
  have hid_tot : ((∫ y in Icc (-b x) (b x), g y ∂μM) + (∫ y in Ioi (b x), g y ∂μM) +
      (∫ y in Iio (-b x), g y ∂μM)) / (s * ν.real (Ioc x (x + δ))) - 1 =
      ((∫ y in Icc (-b x) (b x), g y ∂μM) / (s * ν.real (Ioc x (x + δ))) - 1) +
        (∫ y in Ioi (b x), g y ∂μM) / (s * ν.real (Ioc x (x + δ))) +
        (∫ y in Iio (-b x), g y ∂μM) / (s * ν.real (Ioc x (x + δ))) := by ring
  rw [hid_tot]
  have htri1 := abs_add_le
    (((∫ y in Icc (-b x) (b x), g y ∂μM) / (s * ν.real (Ioc x (x + δ))) - 1) +
      (∫ y in Ioi (b x), g y ∂μM) / (s * ν.real (Ioc x (x + δ))))
    ((∫ y in Iio (-b x), g y ∂μM) / (s * ν.real (Ioc x (x + δ))))
  have htri2 := abs_add_le
    ((∫ y in Icc (-b x) (b x), g y ∂μM) / (s * ν.real (Ioc x (x + δ))) - 1)
    ((∫ y in Ioi (b x), g y ∂μM) / (s * ν.real (Ioc x (x + δ))))
  rw [abs_of_nonneg hI₂_nn] at htri2
  rw [abs_of_nonneg hI₃_nn] at htri1
  linarith

private lemma main_step1_long {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ}
    {σ α : ℝ} {b : ℝ → ℝ} {ν : Measure ℝ} (hX : IsCenteredLevyProcess P X σ ν)
    (hα : α ∈ Ioc (1 : ℝ) 2) (hmom : Integrable (fun ω ↦ (max (X 1 ω) 0) ^ α) P)
    (hb : SatisfiesFluctuationScale P X α b) (hloc : SatisfiesLocalHeavyTail ν α b)
    {θ δ₀ ε : ℝ} (hθ : 0 < θ) (hδ₀ : 0 < δ₀) (hε : 0 < ε) :
    ∃ T > 0, ∀ᶠ t : ℝ in atTop, ∀ s ∈ Ioc T t, ∀ x ≥ θ * t, ∀ δ ∈ Icc δ₀ (2 * δ₀),
      |P.real {ω | X s ω ∈ Ioc x (x + δ)} / (s * ν.real (Ioc x (x + δ))) - 1| ≤ ε := by
  let δ₁ := 2 * δ₀
  have hδ₀₁ : δ₀ ≤ δ₁ := by dsimp [δ₁]; linarith
  obtain ⟨C₀, hC₀, T₀, hT₀, h_ratio⟩ := exists_scale_ratio_of_Ioc hα hb hθ
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hC₀
  obtain ⟨t_exp, ht_exp, C_exp, hC_exp, h_exp⟩ := lemma_302_part2 hX hα hmom hb
  obtain ⟨C₃₀₁, hC₃₀₁, t₃₀₁, ht₃₀₁, h301_bd⟩ :=
    lemma_301_bound hX hα hb hloc hmom hθ (K := 0) le_rfl hδ₀ hδ₀₁
  obtain ⟨c_θ, hc_θ, C_θ, hC_θ, h302_3⟩ := lemma_302_part3 hX (η := θ / 2) (half_pos hθ)
  obtain ⟨C₂₀₂, _, x₂₀₂, _, h202⟩ := prop_202 hX.isLevyMeasure hα hb hloc hδ₀
  let η : ℝ := (2 * C₀)⁻¹
  have hη_pos : 0 < η := by dsimp [η]; positivity
  obtain ⟨x₂₀₃, hx₂₀₃, h203⟩ := prop_203 hX.isLevyMeasure hα hb hloc hη_pos hδ₀ hδ₀₁
  have h_part1 := lemma_302_part1 hX hα hmom hb
  have h_ev1 : ∀ᶠ K : ℝ in atTop, limsup (fun s ↦ smallJumpLaw σ ν s {y | K * b s ≤ |y|}) atTop <
      ENNReal.ofReal (ε / 8) :=
    eventually_lt_of_limsup_lt (by rw [h_part1]; exact ENNReal.ofReal_pos.mpr (by positivity))
  have h_ev2 : ∀ᶠ K : ℝ in atTop, limsup (fun s ↦ smallJumpLaw σ ν s {y | K * b s ≤ |y|}) atTop <
      ENNReal.ofReal (ε / (4 * C₃₀₁)) :=
    eventually_lt_of_limsup_lt (by rw [h_part1]; exact ENNReal.ofReal_pos.mpr (by positivity))
  obtain ⟨K_tight, ⟨hK₁, hK₂⟩, hK_pos⟩ :=
    ((h_ev1.and h_ev2).and (eventually_ge_atTop (1 : ℝ))).exists
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hK₁)
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hK₂)
  let T : ℝ := max 1 (max T₀ (max t_exp (max T₁ T₂)))
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h_exp_R : Tendsto (fun R : ℝ ↦ 2 * C_exp * Real.exp (-(R / (2 * C₀)) + η)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun R : ℝ ↦ -(R / (2 * C₀)) + η) atTop atBot :=
      (Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by positivity))).atBot_add
        tendsto_const_nhds
    simpa using (Real.tendsto_exp_atBot.comp h0).const_mul (2 * C_exp)
  obtain ⟨R, hR_bd, hR1⟩ :=
    ((h_exp_R.eventually_le_const (by positivity : 0 < ε / 4)).and
      (eventually_ge_atTop (max 1 (C₀ * K_tight)))).exists
  have h301_main := (ENNReal.tendsto_nhds_zero.mp (lemma_301_tendsto hX hα hb hloc hmom hθ
    (K := R) (zero_le_one.trans ((le_max_left 1 _).trans hR1)) hδ₀ hδ₀₁))
    (ENNReal.ofReal (ε / 8)) (ENNReal.ofReal_pos.mpr (by positivity))
  have h301_half := (ENNReal.tendsto_nhds_zero.mp (lemma_301_tendsto hX hα hb hloc hmom
    (half_pos hθ) (K := 0) le_rfl hδ₀ hδ₀₁)) (ENNReal.ofReal 1) (ENNReal.ofReal_pos.mpr zero_lt_one)
  obtain ⟨X_ν, hX_ν⟩ := eventually_atTop.mp (hloc.eventually_measureReal_pos hδ₀)
  have h_half_ev : ∀ᶠ x : ℝ in atTop,
      C₂₀₂ * x ^ (-(1 / α)) ≤ c_θ / 4 ∧ C_θ * Real.exp (-(c_θ / 4) * x) ≤ ε / 4 := by
    have h1 : Tendsto (fun x : ℝ ↦ C₂₀₂ * x ^ (-(1 / α))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (one_div_pos.mpr (zero_lt_one.trans hα.1))).const_mul C₂₀₂
    have h2 : Tendsto (fun x : ℝ ↦ C_θ * Real.exp (-(c_θ / 4) * x)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop (by positivity : 0 < c_θ / 4)))).const_mul C_θ
    exact (h1.eventually_le_const (by positivity)).and (h2.eventually_le_const (by positivity))
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (max 1 (max x₂₀₂ (max x₂₀₃ (2 * X_ν))))).and
      ((scale_mul_eventually_le_main hb (K := R) (c := 1 / 2) (by norm_num)).and h_half_ev))
  refine ⟨T, hT_pos, ?_⟩
  filter_upwards [eventually_ge_atTop (max T (max t₃₀₁ (X₀ / θ))), h301_main, h301_half]
    with t ht h301m h301h s hs x hx δ hδ
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have ht301 : t₃₀₁ ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have hs_pos : 0 < s := hT_pos.trans hs.1
  have hs_t : s ∈ Ioc (0 : ℝ) t := ⟨hs_pos, hs.2⟩
  have hxX₀ : X₀ ≤ x := ((div_le_iff₀' hθ).mp ((le_max_right _ _).trans
    ((le_max_right _ _).trans ht))).trans hx
  obtain ⟨hx_lo, hRbx, hc_tail, hexp_I22⟩ := hX₀ x hxX₀
  have hx0 : 0 < x := zero_lt_one.trans_le ((le_max_left _ _).trans hx_lo)
  have hxx_202 : x₂₀₂ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx_lo
  have hxx_203 : x₂₀₃ ≤ x := ((le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))).trans hx_lo
  have hxx_ν : X_ν ≤ x / 2 := by
    have := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx_lo
    linarith
  have hν_pos : 0 < ν.real (Ioc x (x + δ)) := levy_Ioc_pos_main hX.isLevyMeasure hx0
    (hX_ν x (hxx_ν.trans (by linarith))) hδ.1
  have hD_pos : 0 < s * ν.real (Ioc x (x + δ)) := mul_pos hs_pos hν_pos
  have hbs_le : b s ≤ C₀ * b x :=
    h_ratio T ((le_max_left _ _).trans (le_max_right _ _)) t htT s hs x hx
  let μM := smallJumpLaw σ ν s
  let g (y : ℝ) : ℝ := (bigJumpLaw ν s).real (Ioc (x - y) (x - y + δ))
  have hg_int : Integrable g μM := integrable_bigJumpLaw_real_Ioc
  have hdis := prob_localWindow_eq_integral_smallJumpLaw hX hs_pos.le x (ENNReal.ofReal δ)
  rw [localWindow_ofReal_of_nonneg x (hδ₀.trans_le hδ.1).le] at hdis
  simp_rw [localWindow_ofReal_of_nonneg _ (hδ₀.trans_le hδ.1).le] at hdis
  have hR_ge1 : 1 ≤ R := (le_max_left _ _).trans hR1
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge1
  have hsplit := integral_split_four hg_int (mul_nonneg hR_pos.le (hb.pos x).le) hRbx
  rw [show -(R * b x) = -R * b x by ring, show (1 : ℝ) / 2 * x = x / 2 by ring] at hsplit
  have hsub_tight : ∀ K' : ℝ, K' ≤ K_tight →
      {y : ℝ | R * b x ≤ |y|} ⊆ {y : ℝ | K' * b s ≤ |y|} := fun K' hK' y hy ↦ by
    change K' * b s ≤ |y|
    have hKC : K' * b s ≤ K_tight * (C₀ * b x) :=
      mul_le_mul hK' hbs_le (hb.pos s).le (zero_le_one.trans hK_pos)
    have hCR : K_tight * C₀ ≤ R := by linarith [(le_max_right 1 _).trans hR1]
    exact (hKC.trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hCR (hb.pos x).le)).trans hy
  have hS₁ : |(∫ y in Icc (-R * b x) (R * b x), g y ∂μM) / (s * ν.real (Ioc x (x + δ))) - 1| ≤
      ε / 8 + ε / 8 := by
    refine (integral_Icc_div_sub_one_le hg_int (a := R * b x) (ε₁ := ε / 8) (ε₂ := ε / 8)
      (by positivity) (fun y hy ↦ ?_) ?_).trans' (by rw [neg_mul])
    · rw [← neg_mul] at hy
      have hst := (iSup₂_le_iff.mp ((iSup₂_le_iff.mp ((iSup₂_le_iff.mp
        ((iSup₂_le_iff.mp h301m) s hs_t)) x hx)) y hy)) δ hδ
      rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hst
    · have hsub1 : (Icc (-(R * b x)) (R * b x))ᶜ ⊆ {y : ℝ | R * b x ≤ |y|} := fun y hy ↦ by
        rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hy
        change R * b x ≤ |y|
        rcases hy with h1 | h2
        · linarith [abs_of_neg (by linarith [mul_pos hR_pos (hb.pos x)] : y < 0)]
        · exact h2.le.trans (le_abs_self y)
      have hs_T₁ : T₁ ≤ s :=
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          (le_max_right _ _)))).trans hs.1.le
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity)
        ((measure_mono (hsub1.trans (hsub_tight K_tight le_rfl))).trans (hT₁ s hs_T₁).le)
  have hS₂₁ : (∫ y in Ioc (R * b x) (x / 2), g y ∂μM) / (s * ν.real (Ioc x (x + δ))) ≤ ε / 4 := by
    have hbs_pos : 0 < b s := hb.pos s
    have hbx_pos : 0 < b x := hb.pos x
    have h_exp_int : Integrable (fun y : ℝ ↦ Real.exp (y / b s)) μM := by
      simpa only [inv_mul_eq_div] using
        integrable_exp_mul_smallJumpLaw hX hs_pos.le (inv_nonneg.mpr hbs_pos.le)
    have h_exp_bd : ∫ y, Real.exp (y / b s) ∂μM ≤ C_exp :=
      h_exp s (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
        hs.1.le)
    let K_e : ℝ := 2 * Real.exp (-(R / (2 * C₀)) + η)
    have hK_e_nn : 0 ≤ K_e := by positivity
    have hpt : ∀ y ∈ Ioc (R * b x) (x / 2),
        g y / (s * ν.real (Ioc x (x + δ))) ≤ K_e * Real.exp (y / b s) := fun y hy ↦ by
      have hy_pos : 0 < y := (mul_pos hR_pos hbx_pos).trans hy.1
      have hxy_ge : θ / 2 * t ≤ x - y := by linarith only [hy.2, hx]
      have hxy_ν : 0 < ν.real (Ioc (x - y) (x - y + δ)) := levy_Ioc_pos_main hX.isLevyMeasure
        (by linarith only [hy.2, hx0]) (hX_ν (x - y) (by linarith only [hy.2, hxx_ν])) hδ.1
      have h301_y := (iSup₂_le_iff.mp ((iSup₂_le_iff.mp ((iSup₂_le_iff.mp
        ((iSup₂_le_iff.mp h301h) s hs_t)) (x - y) hxy_ge)) 0 (by simp))) δ hδ
      rw [sub_zero, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff zero_le_one] at h301_y
      have hg_le2 : g y / (s * ν.real (Ioc (x - y) (x - y + δ))) ≤ 2 := by
        linarith only [(abs_le.mp h301_y).2]
      have h203_y := h203 x hxx_203 y ⟨hy_pos.le, hy.2⟩ δ hδ
      have hrat_eq : g y / (s * ν.real (Ioc x (x + δ))) =
          (g y / (s * ν.real (Ioc (x - y) (x - y + δ)))) *
            (ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ))) := by
        field_simp [hs_pos.ne', hν_pos.ne', hxy_ν.ne']
      have h_mul : g y / (s * ν.real (Ioc x (x + δ))) ≤ 2 * Real.exp (η * (y / b x + 1)) := by
        rw [hrat_eq]
        exact mul_le_mul hg_le2 h203_y (div_nonneg measureReal_nonneg measureReal_nonneg)
          (by norm_num)
      have hexp1 : y / (2 * C₀ * b x) ≤ y / (2 * b s) :=
        div_le_div_of_nonneg_left hy_pos.le (mul_pos two_pos hbs_pos)
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hbs_le zero_le_two)
      have hexp2 : R / (2 * C₀) ≤ y / (2 * b s) := by
        rw [div_le_div_iff₀ (mul_pos two_pos hC₀_pos) (mul_pos two_pos hbs_pos)]
        calc R * (2 * b s) ≤ R * (2 * (C₀ * b x)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbs_le zero_le_two) hR_pos.le
          _ = (R * b x) * (2 * C₀) := by ring
          _ ≤ y * (2 * C₀) :=
              mul_le_mul_of_nonneg_right hy.1.le (mul_nonneg zero_le_two hC₀_pos.le)
      have h_alg : η * (y / b x + 1) ≤ -(R / (2 * C₀)) + η + y / b s := by
        dsimp only [η]
        have hsum := add_le_add hexp1 hexp2
        have h1 : y / (2 * b s) + y / (2 * b s) = y / b s := by ring
        have h2 : (2 * C₀)⁻¹ * (y / b x + 1) = y / (2 * C₀ * b x) + (2 * C₀)⁻¹ := by ring
        linarith only [hsum, h1, h2]
      calc g y / (s * ν.real (Ioc x (x + δ)))
          ≤ 2 * Real.exp (η * (y / b x + 1)) := h_mul
        _ ≤ 2 * Real.exp (-(R / (2 * C₀)) + η + y / b s) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_alg) zero_le_two
        _ = K_e * Real.exp (y / b s) := by dsimp only [K_e]; rw [Real.exp_add]; ring
    rw [← integral_div]
    calc ∫ y in Ioc (R * b x) (x / 2), g y / (s * ν.real (Ioc x (x + δ))) ∂μM
        ≤ ∫ y in Ioc (R * b x) (x / 2), K_e * Real.exp (y / b s) ∂μM :=
          setIntegral_mono_on (hg_int.integrableOn.div_const _)
            (h_exp_int.const_mul K_e).integrableOn measurableSet_Ioc hpt
      _ = K_e * ∫ y in Ioc (R * b x) (x / 2), Real.exp (y / b s) ∂μM := integral_const_mul _ _
      _ ≤ K_e * ∫ y, Real.exp (y / b s) ∂μM :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral h_exp_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)) hK_e_nn
      _ ≤ K_e * C_exp := mul_le_mul_of_nonneg_left h_exp_bd hK_e_nn
      _ = 2 * C_exp * Real.exp (-(R / (2 * C₀)) + η) := by dsimp only [K_e]; ring
      _ ≤ ε / 4 := hR_bd
  have hS₂₂ : (∫ y in Ioi (x / 2), g y ∂μM) / (s * ν.real (Ioc x (x + δ))) ≤ ε / 4 := by
    have hbd_int : ∫ y in Ioi (x / 2), g y ∂μM ≤ μM.real (Ioi (x / 2)) := by
      refine (setIntegral_mono_on hg_int.integrableOn
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top μM _)) measurableSet_Ioi
        fun y _ ↦ bigJumpLaw_real_Ioc_le_one ν s (x - y) (x - y + δ)).trans ?_
      simp
    have hs_ge1 : 1 ≤ s := (le_max_left (1 : ℝ) _ : 1 ≤ T).trans hs.1.le
    have h302_x := h302_3 s hs_pos.le (x / 2) (by nlinarith [hs.2])
    have h202_x := h202 x hxx_202 (ENNReal.ofReal δ) (ENNReal.ofReal_le_ofReal hδ.1)
    rw [localWindow_ofReal_of_nonneg x (hδ₀.trans_le hδ.1).le] at h202_x
    have hx_exp_mul : C₂₀₂ * x ^ (1 - 1 / α) ≤ (c_θ / 4) * x := by
      have h1 : x ^ (1 - 1 / α) = x ^ (-(1 / α)) * x := by
        rw [show (1 : ℝ) - 1 / α = -(1 / α) + 1 by ring, Real.rpow_add hx0, Real.rpow_one]
      rw [h1, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hc_tail hx0.le
    have hinv_ν : (ν.real (Ioc x (x + δ)))⁻¹ ≤ Real.exp (C₂₀₂ * x ^ (1 - 1 / α)) := by
      rw [show C₂₀₂ * x ^ (1 - 1 / α) = -(-C₂₀₂ * x ^ (1 - 1 / α)) by ring, Real.exp_neg]
      exact (inv_le_inv₀ hν_pos (Real.exp_pos _)).mpr h202_x
    calc (∫ y in Ioi (x / 2), g y ∂μM) / (s * ν.real (Ioc x (x + δ)))
        ≤ μM.real (Ioi (x / 2)) / (s * ν.real (Ioc x (x + δ))) :=
          div_le_div_of_nonneg_right hbd_int hD_pos.le
      _ ≤ μM.real (Ioi (x / 2)) / (1 * ν.real (Ioc x (x + δ))) :=
          div_le_div_of_nonneg_left measureReal_nonneg (mul_pos zero_lt_one hν_pos) (by nlinarith)
      _ = μM.real (Ioi (x / 2)) * (ν.real (Ioc x (x + δ)))⁻¹ := by rw [one_mul, div_eq_mul_inv]
      _ ≤ (C_θ * Real.exp (-c_θ * (x / 2))) * Real.exp (C₂₀₂ * x ^ (1 - 1 / α)) :=
          mul_le_mul h302_x hinv_ν (inv_nonneg.mpr hν_pos.le) (by positivity)
      _ = C_θ * Real.exp (-c_θ * (x / 2) + C₂₀₂ * x ^ (1 - 1 / α)) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ C_θ * Real.exp (-(c_θ / 4) * x) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC_θ.le
      _ ≤ ε / 4 := hexp_I22
  have hS₃ : (∫ y in Iio (-R * b x), g y ∂μM) / (s * ν.real (Ioc x (x + δ))) ≤ ε / 4 := by
    refine (integral_Iio_div_le hg_int hD_pos (C := C₃₀₁) (ε₁ := ε / (4 * C₃₀₁))
      hC₃₀₁.le (fun y hy ↦ ?_) ?_).trans_eq (by field_simp [hC₃₀₁.ne'])
    · have hy0 : y ≤ 0 * b x := by
        rw [zero_mul]; linarith [mem_Iio.mp hy, mul_pos hR_pos (hb.pos x)]
      exact (div_le_iff₀ hD_pos).mp (h301_bd t ht301 s hs_t x hx y hy0 δ hδ)
    · have hsub1 : Iio (-R * b x) ⊆ {y : ℝ | R * b x ≤ |y|} := fun y (hy : y < -R * b x) ↦ by
        change R * b x ≤ |y|
        linarith [abs_of_neg (by linarith [mul_pos hR_pos (hb.pos x)] : y < 0)]
      have hs_T₂ : T₂ ≤ s :=
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          (le_max_right _ _)))).trans hs.1.le
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity)
        ((measure_mono (hsub1.trans (hsub_tight K_tight le_rfl))).trans (hT₂ s hs_T₂).le)
  have h21_nn : 0 ≤ (∫ y in Ioc (R * b x) (x / 2), g y ∂μM) / (s * ν.real (Ioc x (x + δ))) :=
    div_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ measureReal_nonneg) hD_pos.le
  have h22_nn : 0 ≤ (∫ y in Ioi (x / 2), g y ∂μM) / (s * ν.real (Ioc x (x + δ))) :=
    div_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ measureReal_nonneg) hD_pos.le
  have h3_nn : 0 ≤ (∫ y in Iio (-R * b x), g y ∂μM) / (s * ν.real (Ioc x (x + δ))) :=
    div_nonneg (setIntegral_nonneg measurableSet_Iio fun _ _ ↦ measureReal_nonneg) hD_pos.le
  rw [hdis, hsplit]
  have hid_tot : ((∫ y in Icc (-R * b x) (R * b x), g y ∂μM) +
      (∫ y in Ioc (R * b x) (x / 2), g y ∂μM) + (∫ y in Ioi (x / 2), g y ∂μM) +
      (∫ y in Iio (-R * b x), g y ∂μM)) / (s * ν.real (Ioc x (x + δ))) - 1 =
      ((∫ y in Icc (-R * b x) (R * b x), g y ∂μM) / (s * ν.real (Ioc x (x + δ))) - 1) +
        (∫ y in Ioc (R * b x) (x / 2), g y ∂μM) / (s * ν.real (Ioc x (x + δ))) +
        (∫ y in Ioi (x / 2), g y ∂μM) / (s * ν.real (Ioc x (x + δ))) +
        (∫ y in Iio (-R * b x), g y ∂μM) / (s * ν.real (Ioc x (x + δ))) := by ring
  rw [hid_tot]
  have htri1 := abs_add_le
    (((∫ y in Icc (-R * b x) (R * b x), g y ∂μM) / (s * ν.real (Ioc x (x + δ))) - 1) +
      (∫ y in Ioc (R * b x) (x / 2), g y ∂μM) / (s * ν.real (Ioc x (x + δ))) +
      (∫ y in Ioi (x / 2), g y ∂μM) / (s * ν.real (Ioc x (x + δ))))
    ((∫ y in Iio (-R * b x), g y ∂μM) / (s * ν.real (Ioc x (x + δ))))
  have htri2 := abs_add_le
    (((∫ y in Icc (-R * b x) (R * b x), g y ∂μM) / (s * ν.real (Ioc x (x + δ))) - 1) +
      (∫ y in Ioc (R * b x) (x / 2), g y ∂μM) / (s * ν.real (Ioc x (x + δ))))
    ((∫ y in Ioi (x / 2), g y ∂μM) / (s * ν.real (Ioc x (x + δ))))
  have htri3 := abs_add_le
    ((∫ y in Icc (-R * b x) (R * b x), g y ∂μM) / (s * ν.real (Ioc x (x + δ))) - 1)
    ((∫ y in Ioc (R * b x) (x / 2), g y ∂μM) / (s * ν.real (Ioc x (x + δ))))
  rw [abs_of_nonneg h3_nn] at htri1
  rw [abs_of_nonneg h22_nn] at htri2
  rw [abs_of_nonneg h21_nn] at htri3
  linarith

private lemma main_step1_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ}
    {σ α : ℝ} {b : ℝ → ℝ} {ν : Measure ℝ} (hX : IsCenteredLevyProcess P X σ ν)
    (hα : α ∈ Ioc (1 : ℝ) 2) (hmom : Integrable (fun ω ↦ (max (X 1 ω) 0) ^ α) P)
    (hb : SatisfiesFluctuationScale P X α b) (hloc : SatisfiesLocalHeavyTail ν α b)
    {θ δ₀ : ℝ} (hθ : 0 < θ) (hδ₀ : 0 < δ₀) :
    Tendsto (fun t : ℝ ↦ ⨆ x ∈ Ici (θ * t), ⨆ δ ∈ Icc δ₀ (2 * δ₀), ⨆ s ∈ Ioc (0 : ℝ) t,
      ‖P.real {ω | X s ω ∈ Ioc x (x + δ)} / (s * ν.real (Ioc x (x + δ))) - 1‖ₑ)
      atTop (𝓝 0) := by
  refine tendsto_enorm_zero_main fun ε hε ↦ ?_
  obtain ⟨T, hT, h_long⟩ := main_step1_long hX hα hmom hb hloc hθ hδ₀ hε
  have h_short := main_step1_short hX hα hmom hb hloc hθ hδ₀ hT hε
  filter_upwards [h_short, h_long] with t hs_bd hl_bd
  refine iSup₂_le fun x hx ↦ iSup₂_le fun δ hδ ↦ iSup₂_le fun s hs ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_or_gt s T with hsT | hTs
  · exact hs_bd s ⟨hs.1, hsT⟩ x hx δ hδ
  · exact hl_bd s ⟨hTs, hs.2⟩ x hx δ hδ

private lemma main_step1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ}
    {σ α : ℝ} {b : ℝ → ℝ} {ν : Measure ℝ} (hX : IsCenteredLevyProcess P X σ ν)
    (hmain : SatisfiesMainCondition P X α b ν) {θ K δ₀ : ℝ} (hθ : 0 < θ) (hK : 0 ≤ K)
    (hδ₀ : 0 < δ₀) :
    Tendsto (fun t : ℝ ↦ ⨆ x ∈ Ici (θ * t), ⨆ y ∈ Icc (-K * b x) (K * b x),
      ⨆ δ ∈ Icc δ₀ (2 * δ₀), ⨆ s ∈ Ioc (0 : ℝ) t,
        ‖P.real {ω | X s ω ∈ Ioc (x - y) (x - y + δ)} /
          (s * ν.real (Ioc x (x + δ))) - 1‖ₑ) atTop (𝓝 0) := by
  obtain ⟨hα, hmom, hb, hloc⟩ := satisfiesMainCondition_iff.mp hmain
  refine tendsto_enorm_zero_main fun ε hε ↦ ?_
  let η : ℝ := min (ε / 4) (1 / 2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have h0_lt := (ENNReal.tendsto_nhds_zero.mp
    (main_step1_zero hX hα hmom hb hloc (half_pos hθ) hδ₀))
    (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
  have hδ₀₁ : δ₀ ≤ 2 * δ₀ := by linarith
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp <|
    (eventually_gt_atTop (0 : ℝ)).and <|
    (scale_mul_eventually_le_main hb (K := K) (c := 1 / 2) (by norm_num)).and <|
    (hloc.eventually_measureReal_pos hδ₀).and <|
    prop_205_insensitivity_eventually_lt hX.isLevyMeasure hα hb hloc hK hδ₀ hδ₀₁ hη
  filter_upwards [eventually_ge_atTop (max (X₀ / θ) 1), h0_lt] with t ht h0t
  refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ iSup₂_le fun δ hδ ↦ iSup₂_le fun s hs ↦ ?_
  have hx_X₀ : X₀ ≤ x := ((div_le_iff₀' hθ).mp ((le_max_left _ _).trans ht)).trans hx
  obtain ⟨hx0, _, hνx_pos, hins⟩ := hX₀ x hx_X₀
  have hxy_mem : x - y ∈ Ici ((θ / 2) * t) := by
    change (θ / 2) * t ≤ x - y; linarith [hy.2, mem_Ici.mp hx]
  have hν_x_pos : 0 < ν.real (Ioc x (x + δ)) := levy_Ioc_pos_main hX.isLevyMeasure hx0 hνx_pos hδ.1
  have h0_xy := (iSup₂_le_iff.mp ((iSup₂_le_iff.mp
    ((iSup₂_le_iff.mp h0t) (x - y) hxy_mem)) δ hδ)) s hs
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hη.le] at h0_xy
  have h_ins := hins y hy δ hδ
  have hν_xy_pos : 0 < ν.real (Ioc (x - y) (x - y + δ)) := by
    have hlt := (abs_lt.mp h_ins).1
    have hη1 : η ≤ 1 / 2 := min_le_right _ _
    have hdiv : 1 / 2 < ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) := by linarith
    exact (mul_pos (by positivity) hν_x_pos).trans ((lt_div_iff₀ hν_x_pos).mp hdiv)
  have hid : P.real {ω | X s ω ∈ Ioc (x - y) (x - y + δ)} / (s * ν.real (Ioc x (x + δ))) - 1 =
      (P.real {ω | X s ω ∈ Ioc (x - y) (x - y + δ)} /
        (s * ν.real (Ioc (x - y) (x - y + δ))) - 1) *
        (ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ))) +
      (ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) - 1) := by
    field_simp [hs.1.ne', hν_x_pos.ne', hν_xy_pos.ne']; ring
  have hrat_nn : 0 ≤ ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) := by positivity
  have hrat_le : ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) ≤ 3 / 2 := by
    have := (abs_lt.mp h_ins).2; linarith [min_le_right (ε / 4) (1 / 2)]
  have htri : |P.real {ω | X s ω ∈ Ioc (x - y) (x - y + δ)} /
      (s * ν.real (Ioc x (x + δ))) - 1| ≤ ε := by
    rw [hid]
    calc |(_ : ℝ) * _ + _|
        ≤ |P.real {ω | X s ω ∈ Ioc (x - y) (x - y + δ)} /
            (s * ν.real (Ioc (x - y) (x - y + δ))) - 1| *
            |ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ))| +
          |ν.real (Ioc (x - y) (x - y + δ)) / ν.real (Ioc x (x + δ)) - 1| :=
          (abs_add_le _ _).trans (by rw [abs_mul])
      _ ≤ η * (3 / 2) + η := by
          rw [abs_of_nonneg hrat_nn]
          exact add_le_add (mul_le_mul h0_xy hrat_le hrat_nn hη.le) h_ins.le
      _ ≤ ε := by linarith [min_le_left (ε / 4) (1 / 2)]
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal htri

/-! ### 3. Step 2: Partition Extension to $\delta \in [\delta_0, \infty]$ and Main Theorem -/

private lemma measureReal_Ioc_add_split {μ : Measure ℝ} {z d δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀)
    (hm_fin : μ (Ioc z (z + d)) ≠ ∞) (m : ℕ) (hm : (m : ℝ) * δ₀ ≤ d) :
    μ.real (Ioc z (z + d)) =
      (∑ k ∈ Finset.range m, μ.real (Ioc (z + (k : ℝ) * δ₀) (z + (k : ℝ) * δ₀ + δ₀))) +
      μ.real (Ioc (z + (m : ℝ) * δ₀) (z + d)) := by
  have h_fin_sub : ∀ a b : ℝ, z ≤ a → b ≤ z + d → μ (Ioc a b) ≠ ∞ := fun a b ha hb ↦
    ne_top_of_le_ne_top hm_fin (measure_mono (Ioc_subset_Ioc ha hb))
  have h_pref : ∀ n : ℕ, (n : ℝ) * δ₀ ≤ d →
      μ.real (Ioc z (z + (n : ℝ) * δ₀)) =
        ∑ k ∈ Finset.range n, μ.real (Ioc (z + (k : ℝ) * δ₀) (z + (k : ℝ) * δ₀ + δ₀)) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hn_le : (n : ℝ) * δ₀ ≤ d :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hδ₀).trans hn
      have hunion : Ioc z (z + (n : ℝ) * δ₀) ∪ Ioc (z + (n : ℝ) * δ₀) (z + (n : ℝ) * δ₀ + δ₀) =
          Ioc z (z + ((n + 1 : ℕ) : ℝ) * δ₀) := by
        rw [Ioc_union_Ioc_eq_Ioc (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hδ₀))
          (by linarith)]
        push_cast; ring_nf
      have hbd : z + (n : ℝ) * δ₀ + δ₀ ≤ z + d := by push_cast at hn; linarith
      rw [← hunion, measureReal_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (h_fin_sub z (z + (n : ℝ) * δ₀) le_rfl (by linarith))
        (h_fin_sub (z + (n : ℝ) * δ₀) (z + (n : ℝ) * δ₀ + δ₀)
          (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hδ₀)) hbd),
        ih hn_le, Finset.sum_range_succ]
  have hunion_tot : Ioc z (z + (m : ℝ) * δ₀) ∪ Ioc (z + (m : ℝ) * δ₀) (z + d) = Ioc z (z + d) :=
    Ioc_union_Ioc_eq_Ioc (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg m) hδ₀))
      (by linarith)
  rw [← hunion_tot, measureReal_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (h_fin_sub z (z + (m : ℝ) * δ₀) le_rfl (by linarith))
    (h_fin_sub (z + (m : ℝ) * δ₀) (z + d)
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg m) hδ₀)) le_rfl),
    h_pref m hm]

private lemma measureReal_Ioi_tsum_Ioc {μ : Measure ℝ} {z δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hm_fin : μ (Ioi z) ≠ ∞) :
    μ.real (Ioi z) = ∑' k : ℕ, μ.real (Ioc (z + (k : ℝ) * δ₀) (z + (k : ℝ) * δ₀ + δ₀)) ∧
      Summable (fun k : ℕ ↦ μ.real (Ioc (z + (k : ℝ) * δ₀) (z + (k : ℝ) * δ₀ + δ₀))) := by
  let A (k : ℕ) : Set ℝ := Ioc (z + (k : ℝ) * δ₀) (z + (k : ℝ) * δ₀ + δ₀)
  have hu : Ioi z = ⋃ k : ℕ, A k := by
    ext y; simp only [mem_Ioi, mem_iUnion, mem_Ioc, A]
    refine ⟨fun hy ↦ ?_, fun ⟨k, hk⟩ ↦
      lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hk.1⟩
    have hq : 0 < (y - z) / δ₀ := div_pos (sub_pos.mpr hy) hδ₀
    have hcast : ((⌈(y - z) / δ₀⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈(y - z) / δ₀⌉₊ : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (Nat.ceil_pos.mpr hq)
    refine ⟨⌈(y - z) / δ₀⌉₊ - 1, ?_, ?_⟩
    · have h1 : ((⌈(y - z) / δ₀⌉₊ - 1 : ℕ) : ℝ) < (y - z) / δ₀ := by
        linarith [Nat.ceil_lt_add_one hq.le]
      linarith [(lt_div_iff₀ hδ₀).mp h1]
    · linarith [(div_le_iff₀ hδ₀).mp ((Nat.le_ceil _).trans_eq hcast.symm)]
  have hd : Pairwise fun j k ↦ Disjoint (A j) (A k) := fun j k hjk ↦ by
    rcases lt_or_gt_of_ne hjk with h | h
    · exact Ioc_disjoint_Ioc_of_le (by
        have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
        nlinarith)
    · exact (Ioc_disjoint_Ioc_of_le (by
        have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
        nlinarith)).symm
  have hm : μ (Ioi z) = ∑' k : ℕ, μ (A k) := by
    rw [hu, measure_iUnion hd fun _ ↦ measurableSet_Ioc]
  have hfin : ∑' k : ℕ, μ (A k) ≠ ∞ := hm ▸ hm_fin
  refine ⟨?_, ENNReal.summable_toReal hfin⟩
  simpa only [measureReal_def, hm] using ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hfin)

/-- **Theorem 1.3** (`\label{Main.Thm}`, `\label{main.eqn}`, L310–315 and L696–957):
uniform local large-deviation asymptotics for a centered Lévy process $X$ satisfying Condition 1.1,
uniformly over $x \ge \theta t$, $|y| \le K b(x)$, $\delta \in [\delta_0, \infty]$, and
$s \in (0, t]$ as $t \to \infty$. -/
theorem main_theorem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ}
    {σ α : ℝ} {b : ℝ → ℝ} {ν : Measure ℝ}
    (hX : IsCenteredLevyProcess P X σ ν) (hmain : SatisfiesMainCondition P X α b ν)
    {θ K δ₀ : ℝ} (hθ : 0 < θ) (hK : 0 ≤ K) (hδ₀ : 0 < δ₀) :
    Tendsto (fun t : ℝ ↦ ⨆ x ∈ Ici (θ * t), ⨆ y ∈ Icc (-K * b x) (K * b x),
      ⨆ δ ∈ Ici (ENNReal.ofReal δ₀), ⨆ s ∈ Ioc (0 : ℝ) t,
        ‖P.real {ω | X s ω ∈ localWindow (x - y) δ} /
          (s * ν.real (localWindow x δ)) - 1‖ₑ) atTop (𝓝 0) := by
  let := hX.isProbabilityMeasure
  obtain ⟨_, _, hb, hloc⟩ := satisfiesMainCondition_iff.mp hmain
  obtain ⟨t_m, hmono⟩ := hb.exists_monotoneOn
  obtain ⟨X_ν, hX_ν⟩ := eventually_atTop.mp (hloc.eventually_measureReal_pos hδ₀)
  refine tendsto_enorm_zero_main fun ε hε ↦ ?_
  have h1 := (ENNReal.tendsto_nhds_zero.mp (main_step1 hX hmain hθ hK hδ₀))
    (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  filter_upwards [eventually_ge_atTop (max 1 (max (t_m / θ) (X_ν / θ))), h1] with t ht h1t
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ iSup₂_le fun δ hδ ↦ iSup₂_le fun s hs ↦ ?_
  have hx0 : 0 < x := (mul_pos hθ ht_pos).trans_le hx
  have hx_tm : t_m ≤ x :=
    ((div_le_iff₀' hθ).mp ((le_max_left _ _).trans ((le_max_right _ _).trans ht))).trans hx
  have hx_ν : X_ν ≤ x :=
    ((div_le_iff₀' hθ).mp ((le_max_right _ _).trans ((le_max_right _ _).trans ht))).trans hx
  have hν_x_pos : 0 < ν.real (localWindow x δ) :=
    levy_localWindow_pos_main hX.isLevyMeasure hx0 hδ₀.le (hX_ν x hx_ν) hδ
  have hD_pos : 0 < s * ν.real (localWindow x δ) := mul_pos hs.1 hν_x_pos
  have hcell : ∀ (k : ℕ) (d : ℝ), d ∈ Icc δ₀ (2 * δ₀) →
      |P.real {ω | X s ω ∈ Ioc (x - y + (k : ℝ) * δ₀) (x - y + (k : ℝ) * δ₀ + d)} -
          s * ν.real (Ioc (x + (k : ℝ) * δ₀) (x + (k : ℝ) * δ₀ + d))| ≤
        ε * (s * ν.real (Ioc (x + (k : ℝ) * δ₀) (x + (k : ℝ) * δ₀ + d))) := fun k d hd ↦ by
    let x' := x + (k : ℝ) * δ₀
    have hx' : x ≤ x' := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hδ₀.le)
    have hbx_le : b x ≤ b x' := hmono hx_tm (hx_tm.trans hx') hx'
    have hy' : y ∈ Icc (-K * b x') (K * b x') :=
      ⟨by nlinarith [hy.1, hK], by nlinarith [hy.2, hK]⟩
    have hx'_θ : x' ∈ Ici (θ * t) := (mem_Ici.mp hx).trans hx'
    have hstep := (iSup₂_le_iff.mp ((iSup₂_le_iff.mp ((iSup₂_le_iff.mp
      ((iSup₂_le_iff.mp h1t) x' hx'_θ)) y hy')) d hd)) s hs
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hε.le] at hstep
    have hν'_pos : 0 < ν.real (Ioc x' (x' + d)) :=
      levy_Ioc_pos_main hX.isLevyMeasure (hx0.trans_le hx') (hX_ν x' ((hx_ν).trans hx')) hd.1
    have hD'_pos : 0 < s * ν.real (Ioc x' (x' + d)) := mul_pos hs.1 hν'_pos
    rw [show P.real {ω | X s ω ∈ Ioc (x' - y) (x' - y + d)} / (s * ν.real (Ioc x' (x' + d))) - 1 =
        (P.real {ω | X s ω ∈ Ioc (x' - y) (x' - y + d)} - s * ν.real (Ioc x' (x' + d))) /
          (s * ν.real (Ioc x' (x' + d))) by field_simp [hs.1.ne', hν'_pos.ne'],
      abs_div, abs_of_pos hD'_pos] at hstep
    have hmul := (div_le_iff₀ hD'_pos).mp hstep
    simpa only [x', show x + (k : ℝ) * δ₀ - y = x - y + (k : ℝ) * δ₀ by ring] using hmul
  have h_fin : |P.real {ω | X s ω ∈ localWindow (x - y) δ} - s * ν.real (localWindow x δ)| ≤
      ε * (s * ν.real (localWindow x δ)) := by
    by_cases hδ_top : δ = ∞
    · subst hδ_top
      rw [localWindow_top, localWindow_top]
      let μPs := P.map (X s)
      have hm_eval : Measurable (X s) := hX.isLevyProcess.measurable_eval hs.1.le
      have hP_tsum : ∀ (z : ℝ), P.real {ω | X s ω ∈ Ioi z} =
            ∑' k : ℕ, P.real {ω | X s ω ∈ Ioc (z + (k : ℝ) * δ₀) (z + (k : ℝ) * δ₀ + δ₀)} ∧
          Summable (fun k : ℕ ↦
            P.real {ω | X s ω ∈ Ioc (z + (k : ℝ) * δ₀) (z + (k : ℝ) * δ₀ + δ₀)}) := fun z ↦ by
        have h_eq : ∀ S : Set ℝ, MeasurableSet S → P.real {ω | X s ω ∈ S} = μPs.real S :=
          fun S hS ↦ by
            rw [measureReal_def, measureReal_def, show {ω | X s ω ∈ S} = X s ⁻¹' S from rfl,
              Measure.map_apply hm_eval hS]
        obtain ⟨h1, h2⟩ := measureReal_Ioi_tsum_Ioc (μ := μPs) (z := z) hδ₀ (measure_ne_top _ _)
        refine ⟨(h_eq _ measurableSet_Ioi).trans (h1.trans (tsum_congr fun k ↦
          (h_eq _ measurableSet_Ioc).symm)), h2.congr fun k ↦ (h_eq _ measurableSet_Ioc).symm⟩
      obtain ⟨hP_eq, hP_sum⟩ := hP_tsum (x - y)
      obtain ⟨hν_eq, hν_sum⟩ := measureReal_Ioi_tsum_Ioc (μ := ν) (z := x) hδ₀
        (hX.measure_Ioi_lt_top hx0).ne
      let diff (k : ℕ) : ℝ :=
        P.real {ω | X s ω ∈ Ioc (x - y + (k : ℝ) * δ₀) (x - y + (k : ℝ) * δ₀ + δ₀)} -
          s * ν.real (Ioc (x + (k : ℝ) * δ₀) (x + (k : ℝ) * δ₀ + δ₀))
      have h_rhs_sum : Summable (fun k : ℕ ↦
          ε * (s * ν.real (Ioc (x + (k : ℝ) * δ₀) (x + (k : ℝ) * δ₀ + δ₀)))) :=
        (hν_sum.mul_left s).mul_left ε
      have h_norm_sum : Summable (fun k : ℕ ↦ ‖diff k‖) :=
        h_rhs_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun k ↦ (Real.norm_eq_abs _).symm ▸ hcell k δ₀ ⟨le_rfl, by linarith⟩)
      have h_sub_eq : P.real {ω | X s ω ∈ Ioi (x - y)} - s * ν.real (Ioi x) = ∑' k : ℕ, diff k := by
        rw [hP_eq, hν_eq, ← tsum_mul_left, ← hP_sum.tsum_sub (hν_sum.mul_left s)]
      rw [h_sub_eq, ← Real.norm_eq_abs]
      calc ‖∑' k : ℕ, diff k‖
          ≤ ∑' k : ℕ, ‖diff k‖ := norm_tsum_le_tsum_norm h_norm_sum
        _ ≤ ∑' k : ℕ, (ε * (s * ν.real (Ioc (x + (k : ℝ) * δ₀) (x + (k : ℝ) * δ₀ + δ₀)))) :=
            h_norm_sum.tsum_le_tsum
              (fun k ↦ (Real.norm_eq_abs _).symm ▸ hcell k δ₀ ⟨le_rfl, by linarith⟩) h_rhs_sum
        _ = ε * (s * ν.real (Ioi x)) := by rw [tsum_mul_left, tsum_mul_left, hν_eq]
    · let d := δ.toReal
      have hd_lo : δ₀ ≤ d := by
        simpa [d, ENNReal.toReal_ofReal hδ₀.le] using ENNReal.toReal_mono hδ_top hδ
      rw [localWindow_of_ne_top _ hδ_top, localWindow_of_ne_top _ hδ_top]
      change |P.real {ω | X s ω ∈ Ioc (x - y) (x - y + d)} - s * ν.real (Ioc x (x + d))| ≤
        ε * (s * ν.real (Ioc x (x + d)))
      rcases le_or_gt d (2 * δ₀) with hd_hi | hd_gt
      · simpa using hcell 0 d ⟨hd_lo, hd_hi⟩
      · let m : ℕ := ⌊d / δ₀⌋₊ - 1
        have h2d : 2 ≤ ⌊d / δ₀⌋₊ := Nat.le_floor (by norm_num; rw [le_div_iff₀ hδ₀]; linarith)
        have hm1 : (m : ℝ) + 1 = (⌊d / δ₀⌋₊ : ℝ) := by
          dsimp only [m]; exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ ⌊d / δ₀⌋₊)
        have hmδ_le : (m : ℝ) * δ₀ + δ₀ ≤ d := by
          have := Nat.floor_le (div_nonneg (hδ₀.le.trans hd_lo) hδ₀.le)
          rw [← hm1, le_div_iff₀ hδ₀] at this; linarith
        have h_rem_mem : d - (m : ℝ) * δ₀ ∈ Icc δ₀ (2 * δ₀) := by
          refine ⟨by linarith, ?_⟩
          have hlt := Nat.lt_floor_add_one (d / δ₀)
          rw [← hm1, div_lt_iff₀ hδ₀] at hlt; linarith
        have hm_nn : (m : ℝ) * δ₀ ≤ d := by linarith
        let μPs := P.map (X s)
        have hm_eval : Measurable (X s) := hX.isLevyProcess.measurable_eval hs.1.le
        have hP_split : P.real {ω | X s ω ∈ Ioc (x - y) (x - y + d)} =
            (∑ k ∈ Finset.range m,
              P.real {ω | X s ω ∈ Ioc (x - y + (k : ℝ) * δ₀) (x - y + (k : ℝ) * δ₀ + δ₀)}) +
              P.real {ω | X s ω ∈ Ioc (x - y + (m : ℝ) * δ₀) (x - y + d)} := by
          have h_eq : ∀ S : Set ℝ, MeasurableSet S → P.real {ω | X s ω ∈ S} = μPs.real S :=
            fun S hS ↦ by
              rw [measureReal_def, measureReal_def, show {ω | X s ω ∈ S} = X s ⁻¹' S from rfl,
                Measure.map_apply hm_eval hS]
          rw [h_eq _ measurableSet_Ioc,
            measureReal_Ioc_add_split hδ₀.le (measure_ne_top _ _) m hm_nn]
          congr 1
          · exact Finset.sum_congr rfl fun k _ ↦ (h_eq _ measurableSet_Ioc).symm
          · exact (h_eq _ measurableSet_Ioc).symm
        have hν_fin : ν (Ioc x (x + d)) ≠ ∞ :=
          ne_top_of_le_ne_top (hX.measure_Ioi_lt_top hx0).ne (measure_mono Ioc_subset_Ioi_self)
        have hν_split := measureReal_Ioc_add_split (μ := ν) (z := x) hδ₀.le hν_fin m hm_nn
        have h_sub_eq : P.real {ω | X s ω ∈ Ioc (x - y) (x - y + d)} - s * ν.real (Ioc x (x + d)) =
            (∑ k ∈ Finset.range m,
              (P.real {ω | X s ω ∈ Ioc (x - y + (k : ℝ) * δ₀) (x - y + (k : ℝ) * δ₀ + δ₀)} -
                s * ν.real (Ioc (x + (k : ℝ) * δ₀) (x + (k : ℝ) * δ₀ + δ₀)))) +
              (P.real {ω | X s ω ∈ Ioc (x - y + (m : ℝ) * δ₀) (x - y + d)} -
                s * ν.real (Ioc (x + (m : ℝ) * δ₀) (x + d))) := by
          rw [hP_split, hν_split, mul_add, Finset.mul_sum, Finset.sum_sub_distrib]; ring
        have hrem_cell := hcell m (d - (m : ℝ) * δ₀) h_rem_mem
        rw [show x - y + (m : ℝ) * δ₀ + (d - (m : ℝ) * δ₀) = x - y + d by ring,
          show x + (m : ℝ) * δ₀ + (d - (m : ℝ) * δ₀) = x + d by ring] at hrem_cell
        rw [h_sub_eq]
        calc |(∑ k ∈ Finset.range m, _) + _|
            ≤ |∑ k ∈ Finset.range m,
                (P.real {ω | X s ω ∈ Ioc (x - y + (k : ℝ) * δ₀) (x - y + (k : ℝ) * δ₀ + δ₀)} -
                  s * ν.real (Ioc (x + (k : ℝ) * δ₀) (x + (k : ℝ) * δ₀ + δ₀)))| +
              |P.real {ω | X s ω ∈ Ioc (x - y + (m : ℝ) * δ₀) (x - y + d)} -
                s * ν.real (Ioc (x + (m : ℝ) * δ₀) (x + d))| := abs_add_le _ _
          _ ≤ (∑ k ∈ Finset.range m,
                |P.real {ω | X s ω ∈ Ioc (x - y + (k : ℝ) * δ₀) (x - y + (k : ℝ) * δ₀ + δ₀)} -
                  s * ν.real (Ioc (x + (k : ℝ) * δ₀) (x + (k : ℝ) * δ₀ + δ₀))|) +
              |P.real {ω | X s ω ∈ Ioc (x - y + (m : ℝ) * δ₀) (x - y + d)} -
                s * ν.real (Ioc (x + (m : ℝ) * δ₀) (x + d))| :=
              add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl
          _ ≤ (∑ k ∈ Finset.range m,
                ε * (s * ν.real (Ioc (x + (k : ℝ) * δ₀) (x + (k : ℝ) * δ₀ + δ₀)))) +
              ε * (s * ν.real (Ioc (x + (m : ℝ) * δ₀) (x + d))) :=
              add_le_add (Finset.sum_le_sum fun k _ ↦ hcell k δ₀ ⟨le_rfl, by linarith⟩) hrem_cell
          _ = ε * (s * ν.real (Ioc x (x + d))) := by
              simp_rw [hν_split, mul_add, Finset.mul_sum]
  rw [Real.eNorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show P.real {ω | X s ω ∈ localWindow (x - y) δ} / (s * ν.real (localWindow x δ)) - 1 =
      (P.real {ω | X s ω ∈ localWindow (x - y) δ} - s * ν.real (localWindow x δ)) /
        (s * ν.real (localWindow x δ)) by field_simp [hs.1.ne', hν_x_pos.ne'],
    abs_div, abs_of_pos hD_pos]
  exact (div_le_iff₀ hD_pos).mpr h_fin

end Papers.arxiv_2608_11637
