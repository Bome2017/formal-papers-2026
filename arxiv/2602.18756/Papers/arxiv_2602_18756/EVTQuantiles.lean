module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jieming Kong, Karthyek Murthy, "Multiunit
   I.I.D. Prophet Inequalities via Extreme Value Asymptotics", arXiv:2602.18756,
   https://arxiv.org/abs/2602.18756. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18756.Defs
public import PaperLib.Analysis.Asymptotics.DeHaan
public import PaperLib.Analysis.Asymptotics.RegularlyVaryingSeq
public import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.Basic

import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.Frechet
import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.ReversedWeibull
import PaperLib.Probability.ExtremeValue.GumbelScaling
import PaperLib.Probability.ExtremeValue.VonMises
import PaperLib.Probability.ExtremeValue.ThresholdExcess
import PaperLib.Analysis.Asymptotics.KaramataInverse
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Cdf

/-!
# Extreme-Value Quantile and Tail Asymptotics

Quantile regular variation, de Haan scaling, uniform tail convergence, tail-integral equivalences,
and Potter-type bounds across all three extreme-value regimes (`γ > 0`, `γ < 0`, and `γ = 0`)
for `arXiv:2602.18756`.
-/

public section

namespace Papers.arxiv_2602_18756

open MeasureTheory ProbabilityTheory Filter Topology Set TauCeti.Probability
open scoped Asymptotics

/-! ### 1. Basic Quantile Properties and GEV Case Split -/

theorem evtQuantile_eq_quantile_one_sub_inv (μ : Measure ℝ) (t : ℝ) :
    evtQuantile μ t = μ.quantile (1 - t⁻¹) := by
  rw [evtQuantile_def, one_div]

theorem measurable_evtQuantile (μ : Measure ℝ) : Measurable (evtQuantile μ) := by
  have h : evtQuantile μ = fun t ↦ μ.quantile (1 - 1 / t) := by ext t; exact evtQuantile_def μ t
  rw [h]
  exact (Measure.measurable_quantile μ).comp
    (measurable_const.sub (measurable_const.div measurable_id))

theorem measurable_gumbelScale (μ : Measure ℝ) : Measurable (gumbelScale μ) := by
  have h : gumbelScale μ = fun t ↦ evtQuantile μ (Real.exp 1 * t) - evtQuantile μ t := by
    ext t; exact gumbelScale_def μ t
  rw [h]
  exact ((measurable_evtQuantile μ).comp (measurable_const.mul measurable_id)).sub
    (measurable_evtQuantile μ)

theorem evtQuantile_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0)
    {t : ℝ} (ht : 1 ≤ t) : 0 ≤ evtQuantile μ t := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp [evtQuantile_def, Measure.quantile_of_nonpos]
  · have ht0 : 0 < t := zero_lt_one.trans hlt
    have hμs : ∀ᵐ x ∂μ, x ∈ Set.Ici (0 : ℝ) := by
      rw [ae_iff]; convert h0 using 2; ext x; simp
    exact evtQuantile_def μ t ▸ ordConnected_Ici.quantile_mem hμs
      (sub_pos.mpr ((div_lt_one ht0).mpr hlt)) (sub_lt_self 1 (one_div_pos.mpr ht0))

theorem monotoneOn_evtQuantile (μ : Measure ℝ) : MonotoneOn (evtQuantile μ) (Set.Ioi 1) := by
  intro t₁ ht₁ t₂ ht₂ hle
  have ht₁0 : 0 < t₁ := zero_lt_one.trans ht₁
  have ht₂0 : 0 < t₂ := zero_lt_one.trans ht₂
  rw [evtQuantile_def, evtQuantile_def]
  exact Measure.monotoneOn_quantile μ
    ⟨sub_pos.mpr ((div_lt_one ht₁0).mpr ht₁), sub_lt_self 1 (one_div_pos.mpr ht₁0)⟩
    ⟨sub_pos.mpr ((div_lt_one ht₂0).mpr ht₂), sub_lt_self 1 (one_div_pos.mpr ht₂0)⟩
    (sub_le_sub_left (one_div_le_one_div_of_le ht₁0 hle) 1)

theorem monotoneOn_evtQuantile_Ici (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) : MonotoneOn (evtQuantile μ) (Set.Ici 1) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁_gt
  · have h1 : evtQuantile μ 1 = 0 := by simp [evtQuantile_def, Measure.quantile_of_nonpos]
    rw [h1]; exact evtQuantile_nonneg μ h0 ht₂
  · exact monotoneOn_evtQuantile μ ht₁_gt (ht₁_gt.trans_le hle) hle

private lemma tendsto_one_sub_inv_nhdsLT_one :
    Tendsto (fun t : ℝ ↦ 1 - 1 / t) atTop (𝓝[<] 1) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨(by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero),
    (eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦
      mem_Iio.mpr (sub_lt_self 1 (one_div_pos.mpr ht))⟩

private lemma tendsto_evtQuantile_rightEndpoint (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun t : ℝ ↦ (evtQuantile μ t : EReal)) atTop (𝓝 (rightEndpoint μ)) :=
  ((tendsto_quantile_nhdsLT_one_rightEndpoint μ).comp tendsto_one_sub_inv_nhdsLT_one).congr
    fun t ↦ by simp [evtQuantile_def]

theorem integrable_id_of_measure_Iio_zero_of_rightEndpoint_coe (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0) {xStar : ℝ}
    (hx : rightEndpoint μ = (xStar : EReal)) : Integrable id μ := by
  have hcdf1 : cdf μ xStar = 1 := (rightEndpoint_le_coe_iff μ).mp hx.le
  have hle : ∀ᵐ x ∂μ, x ≤ xStar := by
    rw [ae_iff]
    have hIic : μ (Set.Iic xStar) = 1 := by
      have hreal : μ.real (Set.Iic xStar) = 1 := by rwa [← cdf_eq_real]
      rw [measureReal_def] at hreal
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), hreal, ENNReal.ofReal_one]
    have hc := measure_compl (measurableSet_Iic (a := xStar)) (measure_ne_top μ _)
    rw [hIic, measure_univ, tsub_self] at hc; convert hc using 2; ext x; simp
  have hnn : ∀ᵐ x ∂μ, 0 ≤ x := by rw [ae_iff]; convert h0 using 2; ext x; simp
  refine (integrable_const (max xStar 0)).mono' measurable_id.aestronglyMeasurable ?_
  filter_upwards [hnn, hle] with x hx0 hx1
  dsimp only [id_eq]; rw [Real.norm_eq_abs, abs_of_nonneg hx0]
  exact hx1.trans (le_max_left xStar 0)

theorem integrable_id_of_integrableOn_survivalFun_Ioi_zero (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0)
    (hint : IntegrableOn (survivalFun μ) (Set.Ioi 0)) : Integrable id μ := by
  have hnn : ∀ᵐ x ∂μ, 0 ≤ x := by rw [ae_iff]; convert h0 using 2; ext x; simp
  refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
  have hsup : (fun x : ℝ ↦ ‖x‖ₑ) ≤ᵐ[μ] fun x ↦ ⨆ n : ℕ, ENNReal.ofReal (min x n) := by
    filter_upwards [hnn] with x hx
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx]
    exact le_iSup_of_le ⌈x⌉₊ (by rw [min_eq_left (Nat.le_ceil x)])
  refine (lintegral_mono_ae hsup).trans_lt ?_
  let F : ℕ → ℝ → ENNReal := fun n x ↦ ENNReal.ofReal (min x n)
  change ∫⁻ a : ℝ, ⨆ n, F n a ∂μ < ⊤
  rw [lintegral_iSup (fun n ↦ by fun_prop) fun _ _ hmn x ↦
    ENNReal.ofReal_le_ofReal (min_le_min_left x (Nat.cast_le.mpr hmn))]
  refine iSup_lt_iff.mpr ⟨ENNReal.ofReal (∫ t in Set.Ioi 0, survivalFun μ t),
    ENNReal.ofReal_lt_top, fun n ↦ ?_⟩
  have hmin_nn : 0 ≤ᵐ[μ] fun x : ℝ ↦ min x (n : ℝ) :=
    hnn.mono fun x hx ↦ le_min hx (Nat.cast_nonneg n)
  have hint_min : Integrable (fun x : ℝ ↦ min x (n : ℝ)) μ :=
    integrable_min_const_of_measure_Iio_eq_zero h0 n
  have h1 := integral_eq_lintegral_of_nonneg_ae hmin_nn hint_min.aestronglyMeasurable
  rw [← rmst_eq_integral_min h0 (Nat.cast_nonneg n), rmst_def] at h1
  have heq : ∫⁻ x, F n x ∂μ = ENNReal.ofReal (∫ t in Set.Ioc (0 : ℝ) n, survivalFun μ t) := by
    dsimp [F]
    rw [h1, ENNReal.ofReal_toReal ((lintegral_ofReal_ne_top_iff_integrable
      hint_min.aestronglyMeasurable hmin_nn).mpr hint_min)]
  rw [heq]
  exact ENNReal.ofReal_le_ofReal (setIntegral_mono_set hint
    (Eventually.of_forall fun t ↦ survivalFun_nonneg μ t)
    (Eventually.of_forall Set.Ioc_subset_Ioi_self))

theorem inMaxDomainOfAttraction_gev_cases (μ : Measure ℝ) {γ : ℝ}
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ)) :
    (0 < γ → InMaxDomainOfAttraction μ (frechetMeasure (1 / γ))) ∧
      (γ = 0 → InMaxDomainOfAttraction μ (gumbelMeasure 0 1)) ∧
      (γ < 0 → InMaxDomainOfAttraction μ (reversedWeibullMeasure (-1 / γ))) := by
  refine ⟨fun hγ ↦ ?_, fun hγ ↦ ?_, fun hγ ↦ ?_⟩
  · have heq : (1 / γ)⁻¹ = γ := by simp
    rw [inMaxDomainOfAttraction_frechetMeasure_iff_generalizedExtremeValueMeasure μ
      (one_div_pos.mpr hγ) zero_lt_one 0, heq]
    exact hdoa
  · subst hγ; rwa [← generalizedExtremeValueMeasure_zero 0 1]
  · have hα : 0 < -1 / γ := div_pos_of_neg_of_neg (by norm_num) hγ
    have heq : -(-1 / γ)⁻¹ = γ := by field_simp [hγ.ne]
    rw [inMaxDomainOfAttraction_reversedWeibullMeasure_iff_generalizedExtremeValueMeasure μ
      hα zero_lt_one 0, heq]
    exact hdoa

private theorem isRegularlyVarying_div_le_of_bdd (f : ℝ → ℝ) {ρ δ : ℝ}
    (hrv : Asymptotics.IsRegularlyVarying f ρ) (hf_meas : Measurable f)
    (hnn : ∀ t, 1 ≤ t → 0 ≤ f t)
    (hbdd : ∀ T₁, 2 ≤ T₁ → ∃ M > 0, ∀ t, 1 ≤ t → t ≤ T₁ → f t ≤ M) (hδ : 0 < δ) :
    ∃ C > 0, ∃ N : ℕ, 2 ≤ N ∧ (∀ n ≥ N, 0 < f n) ∧
      ∀ n ≥ N, ∀ y ∈ Set.Ioo (0 : ℝ) n,
        0 ≤ f (n / y) / f n ∧ f (n / y) / f n ≤ C * max (y ^ (-ρ - δ)) (y ^ (-ρ + δ)) := by
  obtain ⟨A, hA_pos, T, _, hpos, hpot⟩ := hrv.hasPotterBound hf_meas δ hδ
  let T₀ : ℝ := max T 2
  have hT₀2 : 2 ≤ T₀ := le_max_right T 2
  have hT₀_pos : 0 < T₀ := by linarith
  have hT_le : T ≤ T₀ := le_max_left T 2
  obtain ⟨M, hM_pos, hM_bd⟩ := hbdd T₀ hT₀2
  have hfT₀_pos : 0 < f T₀ := hpos T₀ hT_le
  let K : ℝ := (M / f T₀) * max 1 (T₀ ^ (ρ - δ))
  let C : ℝ := A * max 1 K
  refine ⟨C, mul_pos hA_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), ⌈T₀⌉₊,
    by exact_mod_cast (hT₀2.trans (Nat.le_ceil T₀)),
    fun n hn ↦ hpos n (hT_le.trans ((Nat.le_ceil T₀).trans (by exact_mod_cast hn))),
    fun n hn y hy ↦ ?_⟩
  have hnR : T₀ ≤ n := (Nat.le_ceil T₀).trans (by exact_mod_cast hn)
  have hnT : T ≤ n := hT_le.trans hnR
  have hn_pos : 0 < (n : ℝ) := hT₀_pos.trans_le hnR
  have hfn_pos : 0 < f n := hpos n hnT
  have hny_ge1 : 1 ≤ (n : ℝ) / y := (one_le_div hy.1).mpr hy.2.le
  refine ⟨div_nonneg (hnn _ hny_ge1) hfn_pos.le, ?_⟩
  rcases le_or_gt T₀ ((n : ℝ) / y) with hgeT₀ | hltT₀
  · have hpot_ny := hpot n hnT ((n : ℝ) / y) (hT_le.trans hgeT₀)
    rw [show (n : ℝ) / y / n = y⁻¹ by field_simp [hn_pos.ne', hy.1.ne'],
      Real.inv_rpow hy.1.le, Real.inv_rpow hy.1.le, Real.inv_rpow hy.1.le,
      ← Real.rpow_neg hy.1.le, ← Real.rpow_neg hy.1.le, ← Real.rpow_neg hy.1.le, neg_neg,
      max_comm (y ^ (-δ)), mul_assoc, mul_max_of_nonneg _ _ (Real.rpow_nonneg hy.1.le (-ρ)),
      ← Real.rpow_add hy.1, ← Real.rpow_add hy.1, show -ρ + -δ = -ρ - δ by ring,
      max_comm (y ^ (-ρ + δ))] at hpot_ny
    exact hpot_ny.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hA_pos.le (le_max_left 1 K))
      (le_max_iff.mpr (Or.inl (Real.rpow_nonneg hy.1.le (-ρ - δ)))))
  · have hpot_T₀ := hpot n hnT T₀ hT_le
    rw [Asymptotics.max_rpow_eq_of_le_one (div_pos hT₀_pos hn_pos)
      ((div_le_one hn_pos).mpr hnR) hδ, mul_assoc, ← Real.rpow_add (div_pos hT₀_pos hn_pos),
      show ρ + -δ = ρ - δ by ring] at hpot_T₀
    have hy1 : 1 ≤ y := by
      by_contra! hy_lt
      have : (n : ℝ) / y > n := by rw [gt_iff_lt, lt_div_iff₀ hy.1]; nlinarith
      linarith
    have hpow_bd : (T₀ / n) ^ (ρ - δ) ≤ max 1 (T₀ ^ (ρ - δ)) * y ^ (-ρ + δ) := by
      rw [Real.div_rpow hT₀_pos.le hn_pos.le, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le,
        show -(ρ - δ) = -ρ + δ by ring]
      rcases le_total 0 (-ρ + δ) with hexp | hexp
      · have hny_lt : (n : ℝ) / T₀ < y :=
          (div_lt_iff₀ hT₀_pos).mpr (by have := (div_lt_iff₀ hy.1).mp hltT₀; linarith)
        calc T₀ ^ (ρ - δ) * (n : ℝ) ^ (-ρ + δ) = (n / T₀) ^ (-ρ + δ) := by
              rw [Real.div_rpow hn_pos.le hT₀_pos.le, div_eq_mul_inv,
                ← Real.rpow_neg hT₀_pos.le, show -(-ρ + δ) = ρ - δ by ring, mul_comm]
          _ ≤ y ^ (-ρ + δ) := Real.rpow_le_rpow (div_nonneg hn_pos.le hT₀_pos.le) hny_lt.le hexp
          _ ≤ max 1 (T₀ ^ (ρ - δ)) * y ^ (-ρ + δ) :=
              le_mul_of_one_le_left (Real.rpow_nonneg hy.1.le _) (le_max_left _ _)
      · exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hy.1 hy.2.le hexp)
          (Real.rpow_nonneg hT₀_pos.le _)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hy.1.le _))
    rw [max_eq_right (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith))]
    calc f (n / y) / f n ≤ M / f n :=
          div_le_div_of_nonneg_right (hM_bd _ hny_ge1 hltT₀.le) hfn_pos.le
      _ = (M / f T₀) * (f T₀ / f n) := by field_simp [hfT₀_pos.ne', hfn_pos.ne']
      _ ≤ (M / f T₀) * (A * (T₀ / n) ^ (ρ - δ)) :=
          mul_le_mul_of_nonneg_left hpot_T₀ (div_nonneg hM_pos.le hfT₀_pos.le)
      _ ≤ (M / f T₀) * (A * (max 1 (T₀ ^ (ρ - δ)) * y ^ (-ρ + δ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_bd hA_pos.le)
            (div_nonneg hM_pos.le hfT₀_pos.le)
      _ ≤ C * y ^ (-ρ + δ) := by
          rw [show (M / f T₀) * (A * (max 1 (T₀ ^ (ρ - δ)) * y ^ (-ρ + δ))) =
            (A * K) * y ^ (-ρ + δ) by dsimp [K]; ring]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right 1 K) hA_pos.le)
            (Real.rpow_nonneg hy.1.le _)

/-! ### 2. Fréchet Regime (`0 < γ`) -/

theorem rightEndpoint_eq_top_of_frechet (μ : Measure ℝ) [IsProbabilityMeasure μ] {γ : ℝ}
    (hγ : 0 < γ) (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ)) :
    rightEndpoint μ = ⊤ :=
  ((inMaxDomainOfAttraction_frechetMeasure_iff_isRegularlyVarying μ (one_div_pos.mpr hγ)).mp
    ((inMaxDomainOfAttraction_gev_cases μ hdoa).1 hγ)).1

theorem isRegularlyVarying_survivalFun_frechet (μ : Measure ℝ) [IsProbabilityMeasure μ] {γ : ℝ}
    (hγ : 0 < γ) (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ)) :
    Asymptotics.IsRegularlyVarying (survivalFun μ) (-1 / γ) := by
  simpa only [neg_div] using
    ((inMaxDomainOfAttraction_frechetMeasure_iff_isRegularlyVarying μ (one_div_pos.mpr hγ)).mp
      ((inMaxDomainOfAttraction_gev_cases μ hdoa).1 hγ)).2

theorem tendsto_evtQuantile_atTop_of_frechet (μ : Measure ℝ) [IsProbabilityMeasure μ] {γ : ℝ}
    (hγ : 0 < γ) (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ)) :
    Tendsto (evtQuantile μ) atTop atTop :=
  EReal.tendsto_coe_nhds_top_iff.mp
    (rightEndpoint_eq_top_of_frechet μ hγ hdoa ▸ tendsto_evtQuantile_rightEndpoint μ)

theorem isRegularlyVarying_evtQuantile_frechet (μ : Measure ℝ) [IsProbabilityMeasure μ] {γ : ℝ}
    (hγ : 0 < γ) (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ)) :
    Asymptotics.IsRegularlyVarying (evtQuantile μ) γ := by
  have htop := rightEndpoint_eq_top_of_frechet μ hγ hdoa
  have hrvS := isRegularlyVarying_survivalFun_frechet μ hγ hdoa
  let f : ℝ → ℝ := fun x ↦ (survivalFun μ x)⁻¹
  have hf_rv : Asymptotics.IsRegularlyVarying f (1 / γ) := by simpa [f, neg_div] using hrvS.inv
  have hS_pos (x : ℝ) : 0 < survivalFun μ x :=
    survivalFun_pos_iff_cdf_lt_one.mpr ((rightEndpoint_eq_top_iff μ).mp htop x)
  have hinv := hf_rv.isAsymptoticInverseAtTop_generalizedInverse (one_div_pos.mpr hγ)
    (fun _ _ _ _ hle ↦ inv_anti₀ (hS_pos _) (antitone_survivalFun μ hle))
  have hg_rv : Asymptotics.IsRegularlyVarying (Asymptotics.generalizedInverse f) γ := by
    simpa only [one_div_one_div] using hf_rv.isRegularlyVarying_of_comp_isEquivalent_id
      (measurable_survivalFun μ).inv (one_div_pos.mpr hγ) hinv
  refine hg_rv.congr ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_evtQuantile_atTop_of_frechet μ hγ hdoa).eventually (eventually_gt_atTop (0 : ℝ))]
    with t ht1 hq_pos
  have hp0 : 0 < 1 - 1 / t := sub_pos.mpr ((div_lt_one (zero_lt_one.trans ht1)).mpr ht1)
  have hp1 : 1 - 1 / t < 1 := sub_lt_self 1 (one_div_pos.mpr (zero_lt_one.trans ht1))
  rw [Asymptotics.generalizedInverse_def, evtQuantile_def, Measure.quantile_def]
  congr 1; ext x; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨_, hx⟩
    have hS_le : survivalFun μ x ≤ t⁻¹ := by
      rw [← inv_inv (survivalFun μ x)]; exact inv_anti₀ (zero_lt_one.trans ht1) hx
    rw [survivalFun_def] at hS_le; rw [one_div]; linarith
  · intro hx
    have hle : μ.quantile (1 - 1 / t) ≤ x := (Measure.quantile_le_iff μ hp0 hp1).mpr hx
    refine ⟨(evtQuantile_def μ t ▸ hq_pos).trans_le hle, ?_⟩
    have hS_le : survivalFun μ x ≤ t⁻¹ := by rw [survivalFun_def, ← one_div]; linarith
    rw [← inv_inv t]; exact inv_anti₀ (hS_pos x) hS_le

theorem isRegularlyVaryingSeq_evtQuantile_frechet (μ : Measure ℝ) [IsProbabilityMeasure μ] {γ : ℝ}
    (hγ : 0 < γ) (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ)) :
    Asymptotics.IsRegularlyVaryingSeq (fun n : ℕ ↦ evtQuantile μ n) γ :=
  Asymptotics.isRegularlyVaryingSeq_of_isRegularlyVarying (measurable_evtQuantile μ)
    (isRegularlyVarying_evtQuantile_frechet μ hγ hdoa) (Eventually.of_forall fun _ ↦ rfl)

theorem exists_smooth_equiv_evtQuantile_frechet (μ : Measure ℝ) [IsProbabilityMeasure μ] {γ : ℝ}
    (hγ : 0 < γ) (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ)) :
    ∃ v : ℕ → ℝ, (∀ᶠ n in atTop, 0 < v n) ∧ (fun n : ℕ ↦ evtQuantile μ n) ~[atTop] v ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - v (n - 1) / v n)) atTop (𝓝 γ) :=
  let hrvs := isRegularlyVaryingSeq_evtQuantile_frechet μ hγ hdoa
  (Asymptotics.isRegularlyVaryingSeq_iff_exists_isEquivalent_one_sub_div hrvs.eventually_pos).mp
    hrvs

theorem tendsto_mul_survivalFun_evtQuantile_frechet_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {γ : ℝ} (hγ : 0 < γ)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (evtQuantile μ n)) atTop (𝓝 1) := by
  have htop := rightEndpoint_eq_top_of_frechet μ hγ hdoa
  have hrvS := isRegularlyVarying_survivalFun_frechet μ hγ hdoa
  have hq_top : Tendsto (fun n : ℕ ↦ evtQuantile μ n) atTop atTop :=
    (tendsto_evtQuantile_atTop_of_frechet μ hγ hdoa).comp tendsto_natCast_atTop_atTop
  refine tendsto_mul_survivalFun_of_quantile_bounds
    (Eventually.of_forall fun n ↦ survivalFun_pos_iff_cdf_lt_one.mpr
      ((rightEndpoint_eq_top_iff μ).mp htop _))
    (Eventually.of_forall fun n ↦ evtQuantile_eq_quantile_one_sub_inv μ n)
    fun c hc_pos hc1 ↦ ?_
  have hcont : ContinuousAt (fun z : ℝ ↦ z ^ (-1 / γ)) 1 := by fun_prop (disch := norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hcont.eventually
    (Iio_mem_nhds (show (fun z : ℝ ↦ z ^ (-1 / γ)) 1 < c⁻¹ by
      dsimp only; rw [Real.one_rpow]; exact (one_lt_inv₀ hc_pos).mpr hc1)))
  let r : ℝ := 1 - min (δ / 2) (1 / 2)
  have hr_pos : 0 < r := by dsimp [r]; linarith [min_le_right (δ / 2) (1 / 2)]
  have hr_dist : |r - 1| < δ := by
    rw [show r - 1 = -min (δ / 2) (1 / 2) by dsimp [r]; ring, abs_neg,
      abs_of_pos (lt_min (half_pos hδ) (by norm_num))]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  refine ⟨fun n ↦ r * evtQuantile μ n,
    (hq_top.eventually (eventually_gt_atTop (0 : ℝ))).mono fun n hpos ↦ by
      rw [← evtQuantile_eq_quantile_one_sub_inv μ n]; dsimp [r]
      nlinarith [lt_min (half_pos hδ) (by norm_num : (0 : ℝ) < 1 / 2)],
    ((hrvS.tendsto_div hr_pos).comp hq_top).eventually (Iio_mem_nhds (hball hr_dist))⟩

theorem tendstoUniformlyOn_mul_survivalFun_evtQuantile_frechet (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {γ : ℝ} (hγ : 0 < γ)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    {a b : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn (fun (n : ℕ) (y : ℝ) ↦ (n : ℝ) * survivalFun μ (evtQuantile μ n * y))
      (fun y : ℝ ↦ y ^ (-1 / γ)) atTop (Set.Icc a b) := by
  have htop := rightEndpoint_eq_top_of_frechet μ hγ hdoa
  have hrvS := isRegularlyVarying_survivalFun_frechet μ hγ hdoa
  have hq_top : Tendsto (fun n : ℕ ↦ evtQuantile μ n) atTop atTop :=
    (tendsto_evtQuantile_atTop_of_frechet μ hγ hdoa).comp tendsto_natCast_atTop_atTop
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (hrvS.tendstoUniformlyOn_div (measurable_survivalFun μ) ha (b := b))
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  let M : ℝ := max (a ^ (-1 / γ)) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [(tendsto_mul_survivalFun_evtQuantile_frechet_one μ hγ hdoa).eventually
    (Metric.ball_mem_nhds 1 (lt_min (div_pos hε (mul_pos two_pos hM_pos)) zero_lt_one)),
    hq_top.eventually (hunif (ε / 4) (by positivity))] with n hn1 hn2 y hy
  have hS_pos : 0 < survivalFun μ (evtQuantile μ n) :=
    survivalFun_pos_iff_cdf_lt_one.mpr ((rightEndpoint_eq_top_iff μ).mp htop _)
  let a_n : ℝ := (n : ℝ) * survivalFun μ (evtQuantile μ n)
  let r_n : ℝ := survivalFun μ (evtQuantile μ n * y) / survivalFun μ (evtQuantile μ n)
  have hn1_abs : |a_n - 1| < min (ε / (2 * M)) 1 := by simpa [a_n, Real.dist_eq] using hn1
  have hn1_bd : |a_n| ≤ 2 := by
    have := abs_sub_lt_iff.mp (hn1_abs.trans_le (min_le_right _ _))
    rw [abs_le]; constructor <;> linarith
  have hn2_abs : |y ^ (-1 / γ) - r_n| < ε / 4 := by
    simpa [r_n, Real.dist_eq, mul_comm y (evtQuantile μ n)] using hn2 y hy
  have hy_bd : y ^ (-1 / γ) ≤ M := (Real.rpow_le_rpow_of_nonpos ha hy.1
    (by rw [neg_div]; exact neg_nonpos.mpr (one_div_pos.mpr hγ).le)).trans (le_max_left _ _)
  have ht1 : |(1 - a_n) * y ^ (-1 / γ)| < ε / 2 := by
    rw [abs_mul, abs_sub_comm, abs_of_nonneg (Real.rpow_nonneg (ha.trans_le hy.1).le _)]
    calc |a_n - 1| * y ^ (-1 / γ) ≤ |a_n - 1| * M := mul_le_mul_of_nonneg_left hy_bd (abs_nonneg _)
      _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right (hn1_abs.trans_le (min_le_left _ _)) hM_pos
      _ = ε / 2 := by field_simp [hM_pos.ne']
  have ht2 : |a_n * (y ^ (-1 / γ) - r_n)| ≤ 2 * (ε / 4) := by
    rw [abs_mul]; exact mul_le_mul hn1_bd hn2_abs.le (abs_nonneg _) (by positivity)
  rw [Real.dist_eq, show (n : ℝ) * survivalFun μ (evtQuantile μ n * y) = a_n * r_n by
    dsimp [a_n, r_n]; field_simp [hS_pos.ne'],
    show y ^ (-1 / γ) - a_n * r_n = (1 - a_n) * y ^ (-1 / γ) + a_n * (y ^ (-1 / γ) - r_n) by ring]
  linarith [abs_add_le ((1 - a_n) * y ^ (-1 / γ)) (a_n * (y ^ (-1 / γ) - r_n))]

theorem tendsto_mul_survivalFun_evtQuantile_frechet (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {γ : ℝ} (hγ : 0 < γ)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    {y : ℝ} (hy : 0 < y) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (evtQuantile μ n * y)) atTop
      (𝓝 (y ^ (-1 / γ))) :=
  (tendstoUniformlyOn_mul_survivalFun_evtQuantile_frechet μ hγ hdoa hy (b := y)).tendsto_at
    (Set.left_mem_Icc.mpr le_rfl)

theorem integrable_id_of_frechet_lt_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ)) :
    Integrable id μ := by
  have hrvS := isRegularlyVarying_survivalFun_frechet μ hγ0 hdoa
  have hα : -1 / γ < -1 := by rw [neg_div, neg_lt_neg_iff]; exact one_lt_one_div hγ0 hγ1
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (hrvS.isEquivalent_setIntegral_Ioi (measurable_survivalFun μ) hα).1
  exact integrable_id_of_integrableOn_survivalFun_Ioi_zero μ h0
    (((integrableOn_survivalFun_Ioc μ 0 (max T 0)).union (hT _ (le_max_left T 0))).mono_set
      fun _ hx ↦ by_cases (fun h : _ ≤ max T 0 ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr (not_le.mp h)))

theorem tailIntegral_equiv_frechet (μ : Measure ℝ) [IsProbabilityMeasure μ] {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ)) :
    (fun t : ℝ ↦ ∫ u in Set.Ioi t, survivalFun μ u) ~[atTop]
      (fun t ↦ (γ / (1 - γ)) * t * survivalFun μ t) := by
  have hrvS := isRegularlyVarying_survivalFun_frechet μ hγ0 hdoa
  have hα : -1 / γ < -1 := by rw [neg_div, neg_lt_neg_iff]; exact one_lt_one_div hγ0 hγ1
  refine (hrvS.isEquivalent_setIntegral_Ioi (measurable_survivalFun μ) hα).2.1.trans_eventuallyEq
    (Eventually.of_forall fun t ↦ ?_)
  have hcoeff : (-((-1 / γ) + 1))⁻¹ = γ / (1 - γ) := by
    rw [← one_div, show -((-1 / γ) + 1) = (1 - γ) / γ by field_simp [hγ0.ne']; ring, one_div_div]
  calc t * survivalFun μ t / -((-1 / γ) + 1)
      = (-((-1 / γ) + 1))⁻¹ * t * survivalFun μ t := by ring
    _ = (γ / (1 - γ)) * t * survivalFun μ t := by rw [hcoeff]

theorem evtQuantile_frechet_div_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ : ℝ} (hγ : 0 < γ)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∃ N : ℕ, 2 ≤ N ∧ (∀ n ≥ N, 0 < evtQuantile μ n) ∧
      ∀ n ≥ N, ∀ y ∈ Set.Ioo (0 : ℝ) n,
        0 ≤ evtQuantile μ (n / y) / evtQuantile μ n ∧
        evtQuantile μ (n / y) / evtQuantile μ n ≤ C * max (y ^ (-γ - δ)) (y ^ (-γ + δ)) :=
  isRegularlyVarying_div_le_of_bdd (evtQuantile μ)
    (isRegularlyVarying_evtQuantile_frechet μ hγ hdoa) (measurable_evtQuantile μ)
    (fun _ ht ↦ evtQuantile_nonneg μ h0 ht)
    (fun T₁ hT₁ ↦ ⟨max (evtQuantile μ T₁) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun _ ht1 ht2 ↦ (monotoneOn_evtQuantile_Ici μ h0 ht1 (one_le_two.trans hT₁) ht2).trans
        (le_max_left _ _)⟩) hδ

/-! ### 3. Reversed Weibull Regime (`γ < 0`) -/

theorem exists_rightEndpoint_weibull (μ : Measure ℝ) [IsProbabilityMeasure μ] {γ : ℝ}
    (hγ : γ < 0) (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ)) :
    ∃ xStar : ℝ, rightEndpoint μ = (xStar : EReal) ∧
      Asymptotics.IsRegularlyVaryingAtZero (fun u ↦ survivalFun μ (xStar - u)) (-1 / γ) :=
  (inMaxDomainOfAttraction_reversedWeibullMeasure_iff_isRegularlyVaryingAtZero μ
    (div_pos_of_neg_of_neg (by norm_num) hγ)).mp ((inMaxDomainOfAttraction_gev_cases μ hdoa).2.2 hγ)

theorem exists_rightEndpoint_pos_of_weibull (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ : ℝ} (hγ : γ < 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ)) :
    ∃ xStar : ℝ, 0 < xStar ∧ rightEndpoint μ = (xStar : EReal) := by
  obtain ⟨xStar, hxStar, hrv0⟩ := exists_rightEndpoint_weibull μ hγ hdoa
  refine ⟨xStar, ?_, hxStar⟩
  by_contra! hx_le
  have hS1 : ∀ u > 0, survivalFun μ (xStar - u) = 1 := fun u hu ↦ by
    rw [survivalFun_def, Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero μ h0 (by linarith),
      sub_zero]
  have hrat1 : Tendsto (fun u ↦ survivalFun μ (xStar - (1 / 2 : ℝ) * u) /
      survivalFun μ (xStar - u)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).mono
      fun u (hu : 0 < u) ↦ by simp only [hS1 (1 / 2 * u) (by positivity), hS1 u hu, div_one])
  have heq := tendsto_nhds_unique hrat1 (hrv0.tendsto_div (by norm_num : (0 : ℝ) < 1 / 2))
  have hrpow : (1 / 2 : ℝ) ^ (-1 / γ) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num)
    (div_pos_of_neg_of_neg (by norm_num : (-1 : ℝ) < 0) hγ)
  linarith

theorem integrable_id_of_weibull (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ : ℝ} (hγ : γ < 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ)) :
    Integrable id μ := by
  obtain ⟨xStar, _, hxStar⟩ := exists_rightEndpoint_pos_of_weibull μ h0 hγ hdoa
  exact integrable_id_of_measure_Iio_zero_of_rightEndpoint_coe μ h0 hxStar

theorem evtQuantile_lt_rightEndpoint_of_weibull (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {γ xStar : ℝ} (hγ : γ < 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    (hxStar : rightEndpoint μ = (xStar : EReal)) {t : ℝ} (ht : 1 < t) :
    evtQuantile μ t < xStar := by
  have hdoaW := (inMaxDomainOfAttraction_gev_cases μ hdoa).2.2 hγ
  obtain ⟨x₀, hx₀, hpos, _, _⟩ := (inMaxDomainOfAttraction_reversedWeibullMeasure_iff_quantile μ
    (div_pos_of_neg_of_neg (by norm_num) hγ)).mp hdoaW
  have hx_eq : xStar = x₀ := EReal.coe_eq_coe_iff.mp (hxStar.symm.trans hx₀)
  subst hx_eq
  let n : ℕ := ⌈t⌉₊ + 1
  have hn2 : 2 ≤ n := by have : 1 ≤ ⌈t⌉₊ := Nat.one_le_ceil_iff.mpr (zero_lt_one.trans ht); omega
  have htn : t ≤ n := (Nat.le_ceil t).trans (by exact_mod_cast Nat.le_succ ⌈t⌉₊)
  have hmono := monotoneOn_evtQuantile μ ht (ht.trans_le htn) htn
  have hpos_n := hpos n (by omega)
  rw [ite_eq_left hn2, ← evtQuantile_eq_quantile_one_sub_inv] at hpos_n
  linarith

theorem isRegularlyVarying_gap_weibull (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {γ xStar : ℝ} (hγ : γ < 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    (hxStar : rightEndpoint μ = (xStar : EReal)) :
    Asymptotics.IsRegularlyVarying (fun t ↦ xStar - evtQuantile μ t) γ := by
  obtain ⟨x₀, hx₀, hrv0⟩ := exists_rightEndpoint_weibull μ hγ hdoa
  have hx_eq : xStar = x₀ := EReal.coe_eq_coe_iff.mp (hxStar.symm.trans hx₀)
  subst hx_eq
  have hα : 0 < -1 / γ := div_pos_of_neg_of_neg (by norm_num) hγ
  have hrv_Sinv : Asymptotics.IsRegularlyVarying
      (fun z : ℝ ↦ survivalFun μ (xStar - z⁻¹)) (1 / γ) := by
    simpa [neg_div] using Asymptotics.isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mp hrv0
  let f : ℝ → ℝ := fun z ↦ (survivalFun μ (xStar - z⁻¹))⁻¹
  have hf_rv : Asymptotics.IsRegularlyVarying f (-1 / γ) := by simpa [f, neg_div] using hrv_Sinv.inv
  have hS_pos {z : ℝ} (hz : 0 < z) : 0 < survivalFun μ (xStar - z⁻¹) :=
    survivalFun_pos_iff_cdf_lt_one.mpr ((coe_lt_rightEndpoint_iff μ).mp
      (hxStar ▸ EReal.coe_lt_coe_iff.mpr (sub_lt_self xStar (inv_pos.mpr hz))))
  have hinv := hf_rv.isAsymptoticInverseAtTop_generalizedInverse hα fun z₁ hz₁ _ _ hle ↦
    inv_anti₀ (hS_pos (hz₁.trans_le hle)) (antitone_survivalFun μ
      (sub_le_sub_left (inv_anti₀ hz₁ hle) xStar))
  have hg_rv : Asymptotics.IsRegularlyVarying (Asymptotics.generalizedInverse f) (-γ) := by
    have h := hf_rv.isRegularlyVarying_of_comp_isEquivalent_id
      ((measurable_survivalFun μ).comp (measurable_const.sub measurable_inv)).inv hα hinv
    rwa [show 1 / (-1 / γ) = -γ by field_simp [hγ.ne]] at h
  have hgap_inv : Asymptotics.IsRegularlyVarying (fun t ↦ (xStar - evtQuantile μ t)⁻¹) (-γ) := by
    refine hg_rv.congr ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1
    have hgap_pos : 0 < xStar - evtQuantile μ t :=
      sub_pos.mpr (evtQuantile_lt_rightEndpoint_of_weibull μ hγ hdoa hxStar ht1)
    have hp0 : 0 < 1 - 1 / t := sub_pos.mpr ((div_lt_one (zero_lt_one.trans ht1)).mpr ht1)
    have hp1 : 1 - 1 / t < 1 := sub_lt_self 1 (one_div_pos.mpr (zero_lt_one.trans ht1))
    rw [Asymptotics.generalizedInverse_def]
    have hset : {z : ℝ | 0 < z ∧ t ≤ f z} = Set.Ici ((xStar - evtQuantile μ t)⁻¹) := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_Ici]; constructor
      · rintro ⟨hz, htz⟩
        have hS_le : survivalFun μ (xStar - z⁻¹) ≤ t⁻¹ := by
          rw [← inv_inv (survivalFun μ (xStar - z⁻¹))]; exact inv_anti₀ (zero_lt_one.trans ht1) htz
        rw [survivalFun_def] at hS_le
        have hq : evtQuantile μ t ≤ xStar - z⁻¹ := by
          rw [evtQuantile_def]
          exact (Measure.quantile_le_iff μ hp0 hp1).mpr (by rw [one_div]; linarith)
        exact (inv_le_comm₀ hz hgap_pos).mp (by linarith)
      · intro hz
        have hz_pos : 0 < z := (inv_pos.mpr hgap_pos).trans_le hz
        have hinv_le : z⁻¹ ≤ xStar - evtQuantile μ t := (inv_le_comm₀ hgap_pos hz_pos).mp hz
        have hq : 1 - 1 / t ≤ cdf μ (xStar - z⁻¹) := by
          rw [← Measure.quantile_le_iff μ hp0 hp1, ← evtQuantile_def]; linarith
        have hS_le : survivalFun μ (xStar - z⁻¹) ≤ t⁻¹ := by
          rw [survivalFun_def]; rw [one_div] at hq; linarith
        refine ⟨hz_pos, ?_⟩
        rw [← inv_inv t]; exact inv_anti₀ (hS_pos hz_pos) hS_le
    rw [hset, csInf_Ici]
  simpa using hgap_inv.inv

theorem isRegularlyVaryingSeq_gap_weibull (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {γ xStar : ℝ} (hγ : γ < 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    (hxStar : rightEndpoint μ = (xStar : EReal)) :
    Asymptotics.IsRegularlyVaryingSeq (fun n : ℕ ↦ xStar - evtQuantile μ n) γ :=
  Asymptotics.isRegularlyVaryingSeq_of_isRegularlyVarying
    (measurable_const.sub (measurable_evtQuantile μ))
    (isRegularlyVarying_gap_weibull μ hγ hdoa hxStar) (Eventually.of_forall fun _ ↦ rfl)

theorem exists_smooth_equiv_gap_weibull (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {γ xStar : ℝ} (hγ : γ < 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    (hxStar : rightEndpoint μ = (xStar : EReal)) :
    ∃ v : ℕ → ℝ, (∀ᶠ n in atTop, 0 < v n) ∧
      (fun n : ℕ ↦ xStar - evtQuantile μ n) ~[atTop] v ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - v (n - 1) / v n)) atTop (𝓝 γ) :=
  let hrvs := isRegularlyVaryingSeq_gap_weibull μ hγ hdoa hxStar
  (Asymptotics.isRegularlyVaryingSeq_iff_exists_isEquivalent_one_sub_div hrvs.eventually_pos).mp
    hrvs

private lemma tendsto_gap_nhdsGT_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {γ xStar : ℝ} (hγ : γ < 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    (hxStar : rightEndpoint μ = (xStar : EReal)) :
    Tendsto (fun n : ℕ ↦ xStar - evtQuantile μ n) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, (eventually_ge_atTop (2 : ℕ)).mono fun n (hn : 2 ≤ n) ↦
    sub_pos.mpr (evtQuantile_lt_rightEndpoint_of_weibull μ hγ hdoa hxStar
      (one_lt_two.trans_le (Nat.cast_le.mpr hn)))⟩
  have hlim : Tendsto (fun n : ℕ ↦ xStar - evtQuantile μ n) atTop (𝓝 (xStar - xStar)) :=
    (tendsto_const_nhds (x := xStar)).sub
      (EReal.tendsto_coe.mp (hxStar ▸ (tendsto_evtQuantile_rightEndpoint μ).comp
        tendsto_natCast_atTop_atTop))
  rwa [sub_self] at hlim

theorem tendsto_mul_survivalFun_weibull_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {γ xStar : ℝ} (hγ : γ < 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    (hxStar : rightEndpoint μ = (xStar : EReal)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (evtQuantile μ n)) atTop (𝓝 1) := by
  obtain ⟨x₀, hx₀, hrv0⟩ := exists_rightEndpoint_weibull μ hγ hdoa
  have hx_eq : xStar = x₀ := EReal.coe_eq_coe_iff.mp (hxStar.symm.trans hx₀)
  subst hx_eq
  refine tendsto_mul_survivalFun_of_quantile_bounds
    ((eventually_ge_atTop (2 : ℕ)).mono fun n (hn : 2 ≤ n) ↦
      survivalFun_pos_iff_cdf_lt_one.mpr ((coe_lt_rightEndpoint_iff μ).mp (hxStar ▸
        EReal.coe_lt_coe_iff.mpr (evtQuantile_lt_rightEndpoint_of_weibull μ hγ hdoa hxStar
          (one_lt_two.trans_le (Nat.cast_le.mpr hn))))))
    (Eventually.of_forall fun n ↦ evtQuantile_eq_quantile_one_sub_inv μ n)
    fun c hc_pos hc1 ↦ ?_
  have hcont : ContinuousAt (fun z : ℝ ↦ z ^ (-1 / γ)) 1 := by fun_prop (disch := norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hcont.eventually
    (Iio_mem_nhds (show (fun z : ℝ ↦ z ^ (-1 / γ)) 1 < c⁻¹ by
      dsimp only; rw [Real.one_rpow]; exact (one_lt_inv₀ hc_pos).mpr hc1)))
  let r : ℝ := 1 + δ / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  refine ⟨fun n ↦ xStar - r * (xStar - evtQuantile μ n), ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n (hn : 2 ≤ n)
    have hgap := sub_pos.mpr (evtQuantile_lt_rightEndpoint_of_weibull μ hγ hdoa hxStar
      (one_lt_two.trans_le (Nat.cast_le.mpr hn)))
    rw [← evtQuantile_eq_quantile_one_sub_inv μ n]; dsimp [r]; nlinarith
  · have hlim := ((hrv0.tendsto_div hr_pos).comp
      (tendsto_gap_nhdsGT_zero μ hγ hdoa hxStar)).eventually (Iio_mem_nhds (hball (by
        rw [Metric.mem_ball, Real.dist_eq, show r - 1 = δ / 2 by dsimp [r]; ring,
          abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ)))
    exact hlim.mono fun n hn ↦ by simpa [Function.comp_apply, sub_sub_cancel] using hn

theorem tendsto_mul_survivalFun_weibull (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {γ xStar : ℝ} (hγ : γ < 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    (hxStar : rightEndpoint μ = (xStar : EReal)) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (xStar - (xStar - evtQuantile μ n) * y))
      atTop (𝓝 (y ^ (-1 / γ))) := by
  obtain ⟨x₀, hx₀, hrv0⟩ := exists_rightEndpoint_weibull μ hγ hdoa
  have hx_eq : xStar = x₀ := EReal.coe_eq_coe_iff.mp (hxStar.symm.trans hx₀)
  subst hx_eq
  have hprod := (tendsto_mul_survivalFun_weibull_one μ hγ hdoa hxStar).mul
    ((hrv0.tendsto_div hy).comp (tendsto_gap_nhdsGT_zero μ hγ hdoa hxStar))
  rw [one_mul] at hprod
  refine hprod.congr' ((eventually_ge_atTop (2 : ℕ)).mono fun n (hn : 2 ≤ n) ↦ ?_)
  have hS_pos : 0 < survivalFun μ (evtQuantile μ n) :=
    survivalFun_pos_iff_cdf_lt_one.mpr ((coe_lt_rightEndpoint_iff μ).mp (hxStar ▸
      EReal.coe_lt_coe_iff.mpr (evtQuantile_lt_rightEndpoint_of_weibull μ hγ hdoa hxStar
        (one_lt_two.trans_le (Nat.cast_le.mpr hn)))))
  dsimp only [Function.comp_apply]; rw [sub_sub_cancel, mul_comm y (xStar - evtQuantile μ n)]
  field_simp [hS_pos.ne']

theorem tailIntegral_equiv_weibull (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {γ xStar : ℝ} (hγ : γ < 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    (hxStar : rightEndpoint μ = (xStar : EReal)) :
    (fun t : ℝ ↦ ∫ u in Set.Ioo (xStar - t) xStar, survivalFun μ u) ~[𝓝[>] 0]
      (fun t ↦ (-γ / (1 - γ)) * t * survivalFun μ (xStar - t)) := by
  obtain ⟨x₀, hx₀, hrv0⟩ := exists_rightEndpoint_weibull μ hγ hdoa
  have hx_eq : xStar = x₀ := EReal.coe_eq_coe_iff.mp (hxStar.symm.trans hx₀)
  subst hx_eq
  have hα : -1 < -1 / γ := by linarith [div_pos_of_neg_of_neg (by norm_num : (-1 : ℝ) < 0) hγ]
  have heq := hrv0.isEquivalent_integral_zero
    ((measurable_survivalFun μ).comp (measurable_const.sub measurable_id)) hα
  have heq_lhs : (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, survivalFun μ (xStar - u)) =ᶠ[𝓝[>] 0]
      fun t : ℝ ↦ ∫ u in Set.Ioo (xStar - t) xStar, survivalFun μ u := by
    filter_upwards [eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t (ht : 0 < t)
    rw [intervalIntegral.integral_comp_sub_left (survivalFun μ) xStar, sub_zero,
      intervalIntegral.integral_of_le (by linarith : xStar - t ≤ xStar),
      ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact (heq.congr_left heq_lhs).trans_eventuallyEq (Eventually.of_forall fun t ↦ by
    dsimp only
    have h1 : (-1 : ℝ) + γ ≠ 0 := by linarith
    have h2 : (1 : ℝ) - γ ≠ 0 := by linarith
    have hcoeff : (-1 / γ + 1)⁻¹ = -γ / (1 - γ) := by field_simp [hγ.ne, h1, h2]; ring
    rw [div_eq_mul_inv, hcoeff]; ring)

theorem setIntegral_Ioi_eq_Ioo_of_rightEndpoint_coe (μ : Measure ℝ) {xStar y : ℝ}
    (hxStar : rightEndpoint μ = (xStar : EReal)) :
    ∫ u in Set.Ioi y, survivalFun μ u = ∫ u in Set.Ioo y xStar, survivalFun μ u := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
  congr 1; ext u
  by_cases hu : u ∈ Set.Ioo y xStar
  · rw [Set.indicator_of_mem hu.1, Set.indicator_of_mem hu]
  · rw [Set.indicator_of_notMem hu]
    by_cases huy : u ∈ Set.Ioi y
    · have hS0 : survivalFun μ u = 0 := by
        rw [survivalFun_def, (rightEndpoint_le_coe_iff μ).mp (hxStar ▸
          EReal.coe_le_coe_iff.mpr (not_lt.mp fun hlt ↦ hu ⟨huy, hlt⟩)), sub_self]
      rw [Set.indicator_of_mem huy, hS0]
    · rw [Set.indicator_of_notMem huy]

theorem evtQuantile_weibull_gap_div_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {γ xStar : ℝ} (hγ : γ < 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 γ))
    (hxStar : rightEndpoint μ = (xStar : EReal)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∃ N : ℕ, 2 ≤ N ∧ (∀ n ≥ N, 0 < xStar - evtQuantile μ n) ∧
      ∀ n ≥ N, ∀ y ∈ Set.Ioo (0 : ℝ) n,
        0 ≤ (xStar - evtQuantile μ (n / y)) / (xStar - evtQuantile μ n) ∧
        (xStar - evtQuantile μ (n / y)) / (xStar - evtQuantile μ n) ≤
          C * max (y ^ (-γ - δ)) (y ^ (-γ + δ)) := by
  obtain ⟨xStar_pos, hxStar'⟩ := exists_rightEndpoint_pos_of_weibull μ h0 hγ hdoa
  have hx_pos : 0 < xStar := (EReal.coe_eq_coe_iff.mp (hxStar.symm.trans hxStar'.2)) ▸ hxStar'.1
  refine isRegularlyVarying_div_le_of_bdd (fun t ↦ xStar - evtQuantile μ t)
    (isRegularlyVarying_gap_weibull μ hγ hdoa hxStar)
    (measurable_const.sub (measurable_evtQuantile μ))
    (fun t ht ↦ ?_) (fun _ _ ↦ ⟨xStar, hx_pos, fun t ht _ ↦ sub_le_self _
      (evtQuantile_nonneg μ h0 ht)⟩) hδ
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp [evtQuantile_def, Measure.quantile_of_nonpos, hx_pos.le]
  · exact (sub_pos.mpr (evtQuantile_lt_rightEndpoint_of_weibull μ hγ hdoa hxStar hlt)).le

/-! ### 4. Gumbel Regime (`γ = 0`) -/

theorem integrable_id_of_gumbel (μ : Measure ℝ) [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0)) :
    Integrable id μ := by
  have hdoaG := (inMaxDomainOfAttraction_gev_cases μ hdoa).2.1 rfl
  cases h : rightEndpoint μ with
  | bot => exact absurd h (bot_lt_rightEndpoint μ).ne'
  | coe xStar => exact integrable_id_of_measure_Iio_zero_of_rightEndpoint_coe μ h0 h
  | top =>
      obtain ⟨g, hg⟩ :=
        (inMaxDomainOfAttraction_gumbelMeasure_iff_exists_hasDeHaanAuxiliaryTail μ).mp hdoaG
      exact integrable_id_of_integrableOn_survivalFun_Ioi_zero μ h0
        (integrableOn_survivalFun_Ioi_of_hasDeHaanAuxiliaryTail h hg 0)

private theorem gumbel_aux_tail_limits (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0)) :
    ∃ h : ℝ → ℝ, HasDeHaanAuxiliaryTail μ h ∧
      (∀ᶠ t : ℝ in atTop, 0 < h (evtQuantile μ t)) ∧
      Tendsto (fun t : ℝ ↦ t * survivalFun μ (evtQuantile μ t)) atTop (𝓝 1) ∧
      (∀ y : ℝ, Tendsto
        (fun t : ℝ ↦ t * survivalFun μ (evtQuantile μ t + y * h (evtQuantile μ t)))
        atTop (𝓝 (Real.exp (-y)))) ∧
      (∀ c : ℝ, 0 < c → Tendsto
        (fun t : ℝ ↦ (evtQuantile μ (c * t) - evtQuantile μ t) / h (evtQuantile μ t))
        atTop (𝓝 (Real.log c))) := by
  have hdoaG := (inMaxDomainOfAttraction_gev_cases μ hdoa).2.1 rfl
  obtain ⟨⟨h, hh⟩, hquant⟩ := (inMaxDomainOfAttraction_gumbelMeasure_iff_quantile μ).mp hdoaG
  obtain ⟨_, hlim_nat⟩ := hquant h hh
  have hcdf_nat : ∀ᶠ n : ℕ in atTop, cdf μ (evtQuantile μ n) < 1 := by
    have h0 := hlim_nat 0
    simp only [mul_zero, add_zero, neg_zero, Real.exp_zero] at h0
    filter_upwards [h0.eventually (Iio_mem_nhds (Real.exp_lt_one_iff.mpr (by norm_num))),
      eventually_gt_atTop (0 : ℕ)] with n hn _
    rw [← evtQuantile_eq_quantile_one_sub_inv μ n] at hn
    by_contra! hge
    rw [le_antisymm (cdf_le_one μ _) hge, one_pow] at hn; linarith
  have hcdf_lt1 : ∀ᶠ t : ℝ in atTop, cdf μ (evtQuantile μ t) < 1 := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hcdf_nat
    refine eventually_atTop.mpr ⟨max (N : ℝ) 2, fun t ht ↦ ?_⟩
    have ht2 : 2 ≤ t := (le_max_right _ _).trans ht
    have hmN : N ≤ ⌈t⌉₊ := by exact_mod_cast ((le_max_left _ _).trans ht).trans (Nat.le_ceil t)
    exact (monotone_cdf μ (monotoneOn_evtQuantile μ (one_lt_two.trans_le ht2)
      ((one_lt_two.trans_le ht2).trans_le (Nat.le_ceil t)) (Nat.le_ceil t))).trans_lt (hN ⌈t⌉₊ hmN)
  have hb_end := tendsto_rightEndpointLeftFilter_of_tendsto_lt
    (tendsto_evtQuantile_rightEndpoint μ) hcdf_lt1
  obtain ⟨hh_end_pos, haux⟩ := hasDeHaanAuxiliaryTail_iff.mp hh
  have hH_pos : ∀ᶠ t : ℝ in atTop, 0 < h (evtQuantile μ t) := hb_end.eventually hh_end_pos
  have ht_surv : Tendsto (fun t : ℝ ↦ t * survivalFun μ (evtQuantile μ t)) atTop (𝓝 1) := by
    refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun d hd ↦ ?_⟩
    · rcases le_or_gt c 0 with hc0 | hc_pos
      · filter_upwards [hcdf_lt1, eventually_gt_atTop (0 : ℝ)] with t hlt1 ht0
        exact hc0.trans_lt (mul_pos ht0 (survivalFun_pos_iff_cdf_lt_one.mpr hlt1))
      · let ε : ℝ := (-Real.log c) / 2
        have hε_pos : 0 < ε := half_pos (neg_pos.mpr (Real.log_neg hc_pos hc))
        have hexp_lt : Real.exp ε < c⁻¹ := by
          rw [← Real.exp_log hc_pos, ← Real.exp_neg]
          exact Real.exp_lt_exp.mpr (half_lt_self (neg_pos.mpr (Real.log_neg hc_pos hc)))
        have hrat_eps := (haux (-ε)).comp hb_end
        rw [neg_neg] at hrat_eps
        filter_upwards [eventually_gt_atTop (1 : ℝ), hcdf_lt1, hH_pos,
          hrat_eps.eventually (Iio_mem_nhds hexp_lt)] with t ht1 hlt1 hHt hrat
        have ht0 : 0 < t := zero_lt_one.trans ht1
        have hp0 : 0 < 1 - 1 / t := sub_pos.mpr ((div_lt_one ht0).mpr ht1)
        have hp1 : 1 - 1 / t < 1 := sub_lt_self 1 (one_div_pos.mpr ht0)
        have hSt_pos : 0 < survivalFun μ (evtQuantile μ t) :=
          survivalFun_pos_iff_cdf_lt_one.mpr hlt1
        have hcdf_lt : cdf μ (evtQuantile μ t + (-ε) * h (evtQuantile μ t)) < 1 - 1 / t :=
          (Measure.lt_quantile_iff μ hp0 hp1).mp (by rw [← evtQuantile_def]; nlinarith)
        have hsurv_step : t⁻¹ < survivalFun μ (evtQuantile μ t + (-ε) * h (evtQuantile μ t)) := by
          rw [survivalFun_def, ← one_div]; linarith
        have hinv : (t * survivalFun μ (evtQuantile μ t))⁻¹ < c⁻¹ := by
          simpa [Function.comp_apply, mul_inv_rev, div_eq_mul_inv, mul_comm] using
            ((div_lt_div_iff_of_pos_right hSt_pos).mpr hsurv_step).trans hrat
        exact (inv_lt_inv₀ (mul_pos ht0 hSt_pos) hc_pos).mp hinv
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1
      have ht0 : 0 < t := zero_lt_one.trans ht1
      have hS_le : survivalFun μ (evtQuantile μ t) ≤ t⁻¹ := by
        rw [evtQuantile_def, survivalFun_def, ← one_div]
        linarith [Measure.le_cdf_quantile μ (sub_lt_self 1 (one_div_pos.mpr ht0))]
      have h1 := (mul_le_mul_of_nonneg_left hS_le ht0.le).trans_eq (mul_inv_cancel₀ ht0.ne')
      exact h1.trans_lt hd
  have ht_shift : ∀ y : ℝ, Tendsto
      (fun t : ℝ ↦ t * survivalFun μ (evtQuantile μ t + y * h (evtQuantile μ t)))
      atTop (𝓝 (Real.exp (-y))) := fun y ↦ by
    have hprod := ht_surv.mul ((haux y).comp hb_end)
    rw [one_mul] at hprod
    refine hprod.congr' (hcdf_lt1.mono fun t hlt1 ↦ ?_)
    have hSt_ne := (survivalFun_pos_iff_cdf_lt_one.mpr hlt1).ne'
    dsimp only [Function.comp_apply]; field_simp [hSt_ne]
  refine ⟨h, hh, hH_pos, ht_surv, ht_shift, fun c hc ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have ht_c : Tendsto (fun t : ℝ ↦ t * survivalFun μ (evtQuantile μ (c * t))) atTop (𝓝 c⁻¹) := by
    have h1 := (ht_surv.comp (tendsto_id.const_mul_atTop hc)).div_const c
    rw [one_div] at h1
    exact h1.congr fun t ↦ by dsimp only [Function.comp_apply, id_eq]; field_simp [hc.ne']
  have hc_exp : Real.exp (-Real.log c) = c⁻¹ := by rw [Real.exp_neg, Real.exp_log hc]
  let m₁ : ℝ := (Real.exp (-(Real.log c + ε / 2)) + c⁻¹) / 2
  let m₂ : ℝ := (c⁻¹ + Real.exp (-(Real.log c - ε / 2))) / 2
  have hlo : Real.exp (-(Real.log c + ε / 2)) < m₁ := by
    have := Real.exp_lt_exp.mpr (by linarith : -(Real.log c + ε / 2) < -Real.log c)
    rw [hc_exp] at this; dsimp [m₁]; linarith
  have hm₁c : m₁ < c⁻¹ := by
    have := Real.exp_lt_exp.mpr (by linarith : -(Real.log c + ε / 2) < -Real.log c)
    rw [hc_exp] at this; dsimp [m₁]; linarith
  have hcm₂ : c⁻¹ < m₂ := by
    have := Real.exp_lt_exp.mpr (by linarith : -Real.log c < -(Real.log c - ε / 2))
    rw [hc_exp] at this; dsimp [m₂]; linarith
  have hhi : m₂ < Real.exp (-(Real.log c - ε / 2)) := by
    have := Real.exp_lt_exp.mpr (by linarith : -Real.log c < -(Real.log c - ε / 2))
    rw [hc_exp] at this; dsimp [m₂]; linarith
  filter_upwards [eventually_gt_atTop (0 : ℝ), hH_pos,
    (ht_shift (Real.log c + ε / 2)).eventually (Iio_mem_nhds hlo),
    ht_c.eventually (Ioo_mem_nhds hm₁c hcm₂),
    (ht_shift (Real.log c - ε / 2)).eventually (Ioi_mem_nhds hhi)]
    with t ht0 hHt hS_lo hS_c hS_hi
  have harg1 : evtQuantile μ (c * t) <
      evtQuantile μ t + (Real.log c + ε / 2) * h (evtQuantile μ t) := by
    by_contra! hle
    exact (lt_of_mul_lt_mul_left (hS_lo.trans hS_c.1) ht0.le).not_ge (antitone_survivalFun μ hle)
  have harg2 : evtQuantile μ t + (Real.log c - ε / 2) * h (evtQuantile μ t) <
      evtQuantile μ (c * t) := by
    by_contra! hle
    exact (lt_of_mul_lt_mul_left (hS_c.2.trans hS_hi) ht0.le).not_ge (antitone_survivalFun μ hle)
  have h1 : Real.log c - ε / 2 < (evtQuantile μ (c * t) - evtQuantile μ t) / h (evtQuantile μ t) :=
    (lt_div_iff₀ hHt).mpr (by linarith)
  have h2 : (evtQuantile μ (c * t) - evtQuantile μ t) / h (evtQuantile μ t) < Real.log c + ε / 2 :=
    (div_lt_iff₀ hHt).mpr (by linarith)
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

theorem tendsto_mul_survivalFun_evtQuantile_gumbel_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (evtQuantile μ n)) atTop (𝓝 1) :=
  let ⟨_, _, _, ht_surv, _, _⟩ := gumbel_aux_tail_limits μ hdoa
  ht_surv.comp tendsto_natCast_atTop_atTop

theorem isSlowlyVarying_gumbelScale (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0)) :
    Asymptotics.IsSlowlyVarying (gumbelScale μ) := by
  obtain ⟨h, _, hH_pos, _, _, hlog⟩ := gumbel_aux_tail_limits μ hdoa
  have ha_rat : Tendsto (fun t : ℝ ↦ gumbelScale μ t / h (evtQuantile μ t)) atTop (𝓝 1) := by
    simpa only [gumbelScale_def, Real.log_exp] using hlog (Real.exp 1) (Real.exp_pos 1)
  have ha_pos : ∀ᶠ t : ℝ in atTop, 0 < gumbelScale μ t := by
    filter_upwards [hH_pos, ha_rat.eventually (Ioi_mem_nhds zero_lt_one)] with t hHt hqt
    exact (mul_pos hqt hHt).trans_eq (div_mul_cancel₀ _ hHt.ne')
  refine Asymptotics.isSlowlyVarying_iff.mpr ⟨ha_pos, fun c hc ↦ ?_⟩
  have hshift_rat : Tendsto (fun t : ℝ ↦ gumbelScale μ (c * t) / h (evtQuantile μ t))
      atTop (𝓝 1) := by
    have hdiff := (hlog (Real.exp 1 * c) (mul_pos (Real.exp_pos 1) hc)).sub (hlog c hc)
    rw [Real.log_mul (Real.exp_ne_zero 1) hc.ne', Real.log_exp, add_sub_cancel_right] at hdiff
    exact hdiff.congr fun t ↦ by rw [gumbelScale_def, ← mul_assoc]; ring
  have hdiv := hshift_rat.div ha_rat one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' (hH_pos.mono fun t hHt ↦ ?_)
  dsimp only [Pi.div_apply]; field_simp [hHt.ne']

theorem gumbelScale_eventually_pos (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0)) :
    ∀ᶠ t in atTop, 0 < gumbelScale μ t :=
  (isSlowlyVarying_gumbelScale μ hdoa).eventually_pos

theorem isRegularlyVaryingSeq_gumbelScale (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0)) :
    Asymptotics.IsRegularlyVaryingSeq (fun n : ℕ ↦ gumbelScale μ n) 0 :=
  Asymptotics.isRegularlyVaryingSeq_of_isRegularlyVarying (measurable_gumbelScale μ)
    (isSlowlyVarying_gumbelScale μ hdoa).isRegularlyVarying (Eventually.of_forall fun _ ↦ rfl)

theorem exists_smooth_equiv_gumbelScale (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0)) :
    ∃ v : ℕ → ℝ, (∀ᶠ n in atTop, 0 < v n) ∧ (fun n : ℕ ↦ gumbelScale μ n) ~[atTop] v ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - v (n - 1) / v n)) atTop (𝓝 0) :=
  let hrvs := isRegularlyVaryingSeq_gumbelScale μ hdoa
  (Asymptotics.isRegularlyVaryingSeq_iff_exists_isEquivalent_one_sub_div hrvs.eventually_pos).mp
    hrvs

theorem isDeHaan_evtQuantile_gumbel (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0)) :
    Asymptotics.IsDeHaan (evtQuantile μ) (gumbelScale μ) 1 := by
  obtain ⟨h, _, hH_pos, _, _, hlog⟩ := gumbel_aux_tail_limits μ hdoa
  have ha_rat : Tendsto (fun t : ℝ ↦ gumbelScale μ t / h (evtQuantile μ t)) atTop (𝓝 1) := by
    simpa only [gumbelScale_def, Real.log_exp] using hlog (Real.exp 1) (Real.exp_pos 1)
  refine Asymptotics.isDeHaan_iff.mpr ⟨isSlowlyVarying_gumbelScale μ hdoa, fun c hc ↦ ?_⟩
  rw [one_mul]
  have hdiv := (hlog c hc).div ha_rat one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' (hH_pos.mono fun t hHt ↦ ?_)
  dsimp only [Pi.div_apply]; field_simp [hHt.ne']

theorem rightEndpoint_pos_of_gumbel (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0)) :
    (0 : EReal) < rightEndpoint μ := by
  by_contra! hle
  have hcdf0 : cdf μ 0 = 1 := (rightEndpoint_le_coe_iff μ).mp hle
  have hzero : ∀ t > 1, evtQuantile μ t = 0 := fun t ht ↦ by
    refine le_antisymm ?_ (evtQuantile_nonneg μ h0 ht.le)
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [evtQuantile_def, Measure.quantile_le_iff μ (sub_pos.mpr ((div_lt_one ht0).mpr ht))
      (sub_lt_self 1 (one_div_pos.mpr ht0)), hcdf0]
    linarith [one_div_pos.mpr ht0]
  obtain ⟨T, hT⟩ := eventually_atTop.mp (gumbelScale_eventually_pos μ hdoa)
  let t := max T 2
  have ht1 : 1 < t := one_lt_two.trans_le (le_max_right T 2)
  have het1 : 1 < Real.exp 1 * t := by nlinarith [Real.one_lt_exp_iff.mpr one_pos]
  have hpos := hT t (le_max_left T 2)
  rw [gumbelScale_def, hzero (Real.exp 1 * t) het1, hzero t ht1, sub_zero] at hpos
  exact lt_irrefl 0 hpos

theorem tendsto_gumbelScale_div_evtQuantile_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0)) :
    Tendsto (fun t : ℝ ↦ gumbelScale μ t / evtQuantile μ t) atTop (𝓝 0) := by
  cases h : rightEndpoint μ with
  | bot => exact absurd h (bot_lt_rightEndpoint μ).ne'
  | coe xStar =>
      have hx_pos : 0 < xStar := by simpa [h] using rightEndpoint_pos_of_gumbel μ h0 hdoa
      have hU_lim : Tendsto (evtQuantile μ) atTop (𝓝 xStar) :=
        EReal.tendsto_coe.mp (h ▸ tendsto_evtQuantile_rightEndpoint μ)
      have ha_lim : Tendsto (fun t ↦ gumbelScale μ t) atTop (𝓝 0) := by
        simpa [gumbelScale_def, sub_self] using
          (hU_lim.comp (tendsto_id.const_mul_atTop (Real.exp_pos 1))).sub hU_lim
      have hdiv : Tendsto (fun t ↦ gumbelScale μ t / evtQuantile μ t) atTop (𝓝 (0 / xStar)) :=
        ha_lim.div hU_lim hx_pos.ne'
      rwa [zero_div] at hdiv
  | top =>
      have hDH := isDeHaan_evtQuantile_gumbel μ hdoa
      have hSV := hDH.isSlowlyVarying
      have hU_top : Tendsto (evtQuantile μ) atTop atTop :=
        EReal.tendsto_coe_nhds_top_iff.mp (h ▸ tendsto_evtQuantile_rightEndpoint μ)
      have hstep : ∀ m : ℕ, Tendsto
          (fun t : ℝ ↦ (evtQuantile μ t - evtQuantile μ ((2 : ℝ) ^ (-(m : ℤ)) * t)) /
            gumbelScale μ t) atTop (𝓝 ((m : ℝ) * Real.log 2)) := by
        intro m; induction m with
        | zero => simp [sub_self]
        | succ m ih =>
            let c : ℝ := (2 : ℝ) ^ (-((m : ℤ) + 1))
            have hc : 0 < c := zpow_pos two_pos _
            have hct := tendsto_id.const_mul_atTop hc
            have h1 := ((hDH.tendsto_sub_div two_pos).comp hct).mul (hSV.tendsto_div hc)
            rw [one_mul, mul_one] at h1
            have h1' : Tendsto (fun t ↦ (evtQuantile μ ((2 : ℝ) ^ (-(m : ℤ)) * t) -
                evtQuantile μ (c * t)) / gumbelScale μ t) atTop (𝓝 (Real.log 2)) := by
              refine h1.congr' (((hct.eventually hSV.eventually_pos).and hSV.eventually_pos).mono
                fun t ⟨hact, hat⟩ ↦ ?_)
              dsimp only [Function.comp_apply, id_eq] at hact ⊢
              rw [show (2 : ℝ) ^ (-(m : ℤ)) = 2 * c by
                dsimp [c]; rw [← zpow_one_add₀ two_ne_zero]; congr 1; omega, mul_assoc]
              field_simp [hact.ne', hat.ne']
            simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, neg_add_rev] using
              (ih.add h1').congr fun t ↦ by
                have hpow : (2 : ℝ) ^ (-1 + -(m : ℤ)) = c := by dsimp [c]; ring_nf
                rw [hpow]; ring
      have hinv : Tendsto (fun t : ℝ ↦ evtQuantile μ t / gumbelScale μ t) atTop atTop := by
        refine tendsto_atTop.mpr fun B ↦ ?_
        have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        obtain ⟨m, hm⟩ := exists_nat_gt (2 * max B 1 / Real.log 2)
        have hm_pos : 0 < m := by
          have : (0 : ℝ) < m := lt_trans (by positivity) hm; exact_mod_cast this
        have hhalf : B < (m : ℝ) * Real.log 2 / 2 := by
          have := (div_lt_iff₀ hlog2).mp hm
          linarith [le_max_left B 1, le_max_right B 1]
        have hm_lt : (m : ℝ) * Real.log 2 / 2 < (m : ℝ) * Real.log 2 :=
          half_lt_self (mul_pos (Nat.cast_pos.mpr hm_pos) hlog2)
        have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := zpow_pos two_pos _
        filter_upwards [hSV.eventually_pos,
          (hU_top.comp (tendsto_id.const_mul_atTop h2m_pos)).eventually (eventually_gt_atTop 0),
          (hstep m).eventually (Ioi_mem_nhds hm_lt)] with t hat hU_neg hS
        have hle : evtQuantile μ t - evtQuantile μ ((2 : ℝ) ^ (-(m : ℤ)) * t) ≤
            evtQuantile μ t := by dsimp only [Function.comp_apply, id_eq] at hU_neg; linarith
        exact hhalf.le.trans (hS.le.trans (div_le_div_of_nonneg_right hle hat.le))
      exact (tendsto_inv_atTop_zero.comp hinv).congr fun t ↦ by
        dsimp only [Function.comp_apply]; rw [inv_div]

theorem tendsto_gumbelScale_div_evtQuantile_nat_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0)) :
    Tendsto (fun n : ℕ ↦ gumbelScale μ n / evtQuantile μ n) atTop (𝓝 0) :=
  (tendsto_gumbelScale_div_evtQuantile_zero μ h0 hdoa).comp tendsto_natCast_atTop_atTop

theorem isSlowlyVarying_evtQuantile_gumbel (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0)) :
    Asymptotics.IsSlowlyVarying (evtQuantile μ) := by
  have hpos : ∀ᶠ t in atTop, 0 < evtQuantile μ t :=
    ((tendsto_evtQuantile_rightEndpoint μ).eventually
      (Ioi_mem_nhds (rightEndpoint_pos_of_gumbel μ h0 hdoa))).mono fun _ ht ↦
      EReal.coe_lt_coe_iff.mp ht
  refine Asymptotics.isSlowlyVarying_iff.mpr ⟨hpos, fun c hc ↦ ?_⟩
  have hlim : Tendsto (fun t ↦ 1 + ((evtQuantile μ (c * t) - evtQuantile μ t) / gumbelScale μ t) *
      (gumbelScale μ t / evtQuantile μ t)) atTop (𝓝 (1 + (1 * Real.log c) * 0)) :=
    tendsto_const_nhds.add (((isDeHaan_evtQuantile_gumbel μ hdoa).tendsto_sub_div hc).mul
      (tendsto_gumbelScale_div_evtQuantile_zero μ h0 hdoa))
  rw [one_mul, mul_zero, add_zero] at hlim
  refine hlim.congr' ((hpos.and (gumbelScale_eventually_pos μ hdoa)).mono fun t ⟨hUt, hat⟩ ↦ ?_)
  field_simp [hUt.ne', hat.ne']; ring

theorem tendsto_evtQuantile_mul_div_one_gumbel (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0))
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ evtQuantile μ (c * n) / evtQuantile μ n) atTop (𝓝 1) :=
  ((isSlowlyVarying_evtQuantile_gumbel μ h0 hdoa).tendsto_div hc).comp tendsto_natCast_atTop_atTop

theorem tendsto_gumbel_survival (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0)) (y : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (evtQuantile μ n + gumbelScale μ n * y))
      atTop (𝓝 (Real.exp (-y))) := by
  obtain ⟨h, _, hH_pos, _, ht_shift, hlog⟩ := gumbel_aux_tail_limits μ hdoa
  have ha_rat : Tendsto (fun t : ℝ ↦ gumbelScale μ t / h (evtQuantile μ t)) atTop (𝓝 1) := by
    simpa only [gumbelScale_def, Real.log_exp] using hlog (Real.exp 1) (Real.exp_pos 1)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hcont : ContinuousAt (fun z : ℝ ↦ Real.exp (-z)) y := by fun_prop
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp
    (hcont.eventually (Metric.ball_mem_nhds _ (half_pos hε)))
  have hlo : Real.exp (-y) - ε / 2 < Real.exp (-(y + η / 2)) := by
    have := hball (Metric.mem_ball.mpr (show dist (y + η / 2) y < η by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hη)]; exact half_lt_self hη))
    simp only [Set.mem_ofPred_eq, Real.dist_eq, abs_lt] at this; linarith
  have hhi : Real.exp (-(y - η / 2)) < Real.exp (-y) + ε / 2 := by
    have := hball (Metric.mem_ball.mpr (show dist (y - η / 2) y < η by
      rw [Real.dist_eq, show y - η / 2 - y = -(η / 2) by ring, abs_neg,
        abs_of_pos (half_pos hη)]; exact half_lt_self hη))
    simp only [Set.mem_ofPred_eq, Real.dist_eq, abs_lt] at this; linarith
  have hya : Tendsto (fun n : ℕ ↦ y * (gumbelScale μ n / h (evtQuantile μ n))) atTop (𝓝 y) := by
    have h1 := (tendsto_const_nhds (x := y)).mul (ha_rat.comp tendsto_natCast_atTop_atTop)
    rw [mul_one] at h1; exact h1.congr fun _ ↦ rfl
  filter_upwards [eventually_gt_atTop (0 : ℕ), tendsto_natCast_atTop_atTop.eventually hH_pos,
    hya.eventually (Ioo_mem_nhds (by linarith : y - η / 2 < y) (by linarith : y < y + η / 2)),
    ((ht_shift (y + η / 2)).comp tendsto_natCast_atTop_atTop).eventually (Ioi_mem_nhds hlo),
    ((ht_shift (y - η / 2)).comp tendsto_natCast_atTop_atTop).eventually (Iio_mem_nhds hhi)]
    with n hn0 hHn ⟨hy1, hy2⟩ hS_lo hS_hi
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hHn' : 0 < h (evtQuantile μ n) := hHn
  have harg1 : evtQuantile μ n + gumbelScale μ n * y ≤
      evtQuantile μ n + (y + η / 2) * h (evtQuantile μ n) := by
    have := mul_lt_mul_of_pos_right hy2 hHn'
    rw [mul_assoc, div_mul_cancel₀ _ hHn'.ne', mul_comm y] at this; linarith
  have harg2 : evtQuantile μ n + (y - η / 2) * h (evtQuantile μ n) ≤
      evtQuantile μ n + gumbelScale μ n * y := by
    have := mul_lt_mul_of_pos_right hy1 hHn'
    rw [mul_assoc, div_mul_cancel₀ _ hHn'.ne', mul_comm y] at this; linarith
  have h1 := mul_le_mul_of_nonneg_left (antitone_survivalFun μ harg1) hn_nn
  have h2 := mul_le_mul_of_nonneg_left (antitone_survivalFun μ harg2) hn_nn
  have hlo' : Real.exp (-y) - ε / 2 <
      (n : ℝ) * survivalFun μ (evtQuantile μ n + (y + η / 2) * h (evtQuantile μ n)) := hS_lo
  have hhi' : (n : ℝ) * survivalFun μ (evtQuantile μ n + (y - η / 2) * h (evtQuantile μ n)) <
      Real.exp (-y) + ε / 2 := hS_hi
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

theorem tendstoUniformlyOn_gumbel_survival (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0)) (B : ℝ) :
    TendstoUniformlyOn
      (fun (n : ℕ) (y : ℝ) ↦ (n : ℝ) * survivalFun μ (evtQuantile μ n + gumbelScale μ n * y))
      (fun y ↦ Real.exp (-y)) atTop (Set.Icc (-B) B) := by
  by_cases hB : 0 ≤ B
  · rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (by fun_prop :
        ContinuousOn (fun y : ℝ ↦ Real.exp (-y)) (Set.Icc (-B) B))) (ε / 2) (half_pos hε)
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * B / δ)
    let M : ℕ := max m 1
    let step : ℝ := 2 * B / M
    have hM_pos : (0 : ℝ) < M := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right m 1))
    have hstep_lt : step < δ := by
      calc step ≤ 2 * B / m := by
            rcases eq_or_lt_of_le hB with rfl | hB_pos
            · simp [step]
            · rcases Nat.eq_zero_or_pos m with rfl | hm0
              · exfalso; have := (div_nonneg (by linarith) hδ.le).trans_lt hm; simp at this
              · exact div_le_div_of_nonneg_left (by linarith) (by positivity)
                  (by exact_mod_cast le_max_left m 1)
        _ < δ := by
            rcases eq_or_lt_of_le hB with rfl | hB_pos
            · simpa using hδ
            · have hm0 : (0 : ℝ) < m := (div_pos (by linarith) hδ).trans hm
              exact (div_lt_iff₀ hm0).mpr (by simpa [mul_comm] using (div_lt_iff₀ hδ).mp hm)
    let g : ℕ → ℝ := fun k ↦ -B + k * step
    have hg_mem : ∀ k ≤ M, g k ∈ Set.Icc (-B) B := fun k hk ↦ by
      have hkR : (k : ℝ) ≤ M := by exact_mod_cast hk
      have hstep_nn : 0 ≤ step := div_nonneg (by linarith) hM_pos.le
      refine ⟨by dsimp [g]; nlinarith, ?_⟩
      calc g k = -B + k * step := rfl
        _ ≤ -B + M * step := by gcongr
        _ = B := by dsimp [step]; field_simp [hM_pos.ne']; ring
    have hall : ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.range (M + 1),
        dist ((n : ℝ) * survivalFun μ (evtQuantile μ n + gumbelScale μ n * g k))
          (Real.exp (-g k)) < ε / 2 :=
      (Finset.finite_toSet (Finset.range (M + 1))).eventually_all.mpr fun k _ ↦
        (tendsto_gumbel_survival μ hdoa (g k)).eventually (Metric.ball_mem_nhds _ (half_pos hε))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (gumbelScale_eventually_pos μ hdoa),
      hall] with n han hgrid y hy
    have han' : 0 < gumbelScale μ n := han
    obtain ⟨k, hkM, hgk_le, hy_le⟩ : ∃ k < M, g k ≤ y ∧ y ≤ g (k + 1) := by
      rcases eq_or_lt_of_le hB with rfl | hB_pos
      · refine ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_max_right m 1), ?_, ?_⟩ <;>
          simp [g, step, show y = 0 by linarith [hy.1, hy.2]]
      · have hstep_pos : 0 < step := div_pos (by linarith) hM_pos
        let k0 : ℕ := ⌊(y + B) / step⌋₊
        have hq_nn : 0 ≤ (y + B) / step := div_nonneg (by linarith [hy.1]) hstep_pos.le
        have hq_le : (y + B) / step ≤ M := by
          rw [div_le_iff₀ hstep_pos]
          calc y + B ≤ 2 * B := by linarith [hy.2]
            _ = M * step := by dsimp [step]; field_simp [hM_pos.ne']
        rcases le_or_gt k0 (M - 1) with hk0 | hk0
        · refine ⟨k0, by omega, ?_, ?_⟩
          · dsimp [g]; nlinarith [Nat.floor_le hq_nn, mul_div_cancel₀ (y + B) hstep_pos.ne']
          · dsimp [g]; push_cast
            nlinarith [(Nat.lt_floor_add_one ((y + B) / step)).le,
              mul_div_cancel₀ (y + B) hstep_pos.ne']
        · have hk0_ge : M ≤ k0 := by omega
          have hk0_le : k0 ≤ M := by exact_mod_cast (Nat.floor_le hq_nn).trans hq_le
          have hyB : y = B := by
            have := hq_le.antisymm ((by exact_mod_cast hk0_ge : (M : ℝ) ≤ k0).trans
              (Nat.floor_le hq_nn))
            dsimp [step] at this; field_simp [hM_pos.ne'] at this; linarith
          have h1M : 1 ≤ M := le_max_right m 1
          refine ⟨M - 1, Nat.sub_lt h1M zero_lt_one, ?_, ?_⟩
          · rw [hyB]
            calc g (M - 1) ≤ g M := by dsimp [g]; gcongr; exact_mod_cast Nat.sub_le M 1
              _ = B := by dsimp [g, step]; field_simp [hM_pos.ne']; ring
          · rw [hyB, Nat.sub_add_cancel h1M]
            dsimp [g, step]; field_simp [hM_pos.ne']; linarith
    have hS_dn := mul_le_mul_of_nonneg_left (antitone_survivalFun μ
      (show evtQuantile μ n + gumbelScale μ n * y ≤
        evtQuantile μ n + gumbelScale μ n * g (k + 1) by nlinarith [han'.le]))
      (Nat.cast_nonneg n)
    have hS_up := mul_le_mul_of_nonneg_left (antitone_survivalFun μ
      (show evtQuantile μ n + gumbelScale μ n * g k ≤
        evtQuantile μ n + gumbelScale μ n * y by nlinarith [han'.le]))
      (Nat.cast_nonneg n)
    have hexp_dn : Real.exp (-g (k + 1)) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by linarith)
    have hexp_up : Real.exp (-y) ≤ Real.exp (-g k) := Real.exp_le_exp.mpr (by linarith)
    have hgrid_k := hgrid k (Finset.mem_range.mpr (by omega))
    have hgrid_k1 := hgrid (k + 1) (Finset.mem_range.mpr (by omega))
    rw [Real.dist_eq, abs_lt] at hgrid_k hgrid_k1
    have hstep_exp := huc (g k) (hg_mem k (by omega)) (g (k + 1)) (hg_mem (k + 1) (by omega)) (by
      rw [Real.dist_eq, show g k - g (k + 1) = -step by dsimp [g]; push_cast; ring,
        abs_neg, abs_of_nonneg (div_nonneg (by linarith) hM_pos.le)]; exact hstep_lt)
    rw [Real.dist_eq, abs_lt] at hstep_exp
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · have hemp : Set.Icc (-B) B = ∅ := Set.Icc_eq_empty (by linarith)
    rw [hemp]; exact tendstoUniformlyOn_empty

theorem integrableOn_survivalFun_Ioi_of_gumbel (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0)) (t : ℝ) :
    IntegrableOn (survivalFun μ) (Set.Ioi t) := by
  have hdoaG := (inMaxDomainOfAttraction_gev_cases μ hdoa).2.1 rfl
  cases h : rightEndpoint μ with
  | bot => exact absurd h (bot_lt_rightEndpoint μ).ne'
  | top =>
      obtain ⟨g, hg⟩ :=
        (inMaxDomainOfAttraction_gumbelMeasure_iff_exists_hasDeHaanAuxiliaryTail μ).mp hdoaG
      exact integrableOn_survivalFun_Ioi_of_hasDeHaanAuxiliaryTail h hg t
  | coe xStar =>
      rw [← Set.Ioc_union_Ioi_eq_Ioi (le_max_left t xStar)]
      refine (integrableOn_survivalFun_Ioc μ t (max t xStar)).union ?_
      refine (integrableOn_zero (μ := volume) (s := Set.Ioi (max t xStar))).congr_fun
        (fun u (hu : max t xStar < u) ↦ ?_) measurableSet_Ioi
      rw [survivalFun_def, (rightEndpoint_le_coe_iff μ).mp (h ▸ EReal.coe_le_coe_iff.mpr
        ((le_max_right t xStar).trans hu.le)), sub_self]

private lemma gumbel_tailIntegral_rescaled (μ : Measure ℝ) {U a y : ℝ} {n : ℕ} (ha : 0 < a) :
    ((n : ℝ) / a) * ∫ u in Set.Ioi (U + a * y), survivalFun μ u =
      ∫ s in Set.Ioi y, (n : ℝ) * survivalFun μ (U + a * s) := by
  have hshift : ∫ u in Set.Ioi (U + a * y), survivalFun μ u =
      ∫ v in Set.Ioi (a * y), survivalFun μ (U + v) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_left_eq_self _ U]
    congr 1; ext v
    by_cases hv : a * y < v
    · rw [Set.indicator_of_mem (show U + a * y < U + v by linarith), Set.indicator_of_mem hv]
    · rw [Set.indicator_of_notMem (show ¬ (U + a * y < U + v) by linarith),
        Set.indicator_of_notMem hv]
  have hscale := integral_comp_mul_left_Ioi (fun v ↦ survivalFun μ (U + v)) y ha
  calc ((n : ℝ) / a) * ∫ u in Set.Ioi (U + a * y), survivalFun μ u
      = (n : ℝ) * (a⁻¹ • ∫ v in Set.Ioi (a * y), survivalFun μ (U + v)) := by
          rw [hshift, smul_eq_mul]; ring
    _ = (n : ℝ) * ∫ s in Set.Ioi y, survivalFun μ (U + a * s) := by rw [← hscale]
    _ = ∫ s in Set.Ioi y, (n : ℝ) * survivalFun μ (U + a * s) := (integral_const_mul _ _).symm

theorem tendstoUniformlyOn_gumbel_tailIntegral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0)) (B : ℝ) :
    TendstoUniformlyOn
      (fun (n : ℕ) (y : ℝ) ↦
        ((n : ℝ) / gumbelScale μ n) *
          ∫ u in Set.Ioi (evtQuantile μ n + gumbelScale μ n * y), survivalFun μ u)
      (fun y ↦ Real.exp (-y)) atTop (Set.Icc (-B) B) := by
  have hmono : MonotoneOn (evtQuantile μ) (Set.Ici 2) :=
    (monotoneOn_evtQuantile μ).mono fun _ hx ↦ lt_of_lt_of_le (by norm_num) hx
  obtain ⟨C, hC_pos, X, hX_ge, ha_pos, hsub⟩ :=
    (isDeHaan_evtQuantile_gumbel μ hdoa).eventually_sub_div_le_rpow hmono
      (by norm_num : (0 : ℝ) < 1 / 4)
  have hX2 : 2 ≤ X := (le_max_right 1 2).trans hX_ge
  let M : ℝ := max C (max 1 (-B + 1))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans (le_max_right C _))
  have hMB : -B ≤ M := by linarith [le_max_right (1 : ℝ) (-B + 1), le_max_right C (max 1 (-B + 1))]
  let N₁ : ℕ := ⌈X⌉₊ + 1
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((tendsto_gumbel_survival μ hdoa (-B)).eventually
    (Iio_mem_nhds (lt_add_one (Real.exp (-(-B))))))
  let N : ℕ := max N₁ N₂
  let g_bd : ℝ → ℝ := fun s ↦ if s ≤ M then Real.exp B + 1 else (C / s) ^ (4 : ℕ)
  let bound : ℝ → ℝ := fun s ↦ g_bd s + Real.exp (-s)
  have hbound_int : IntegrableOn bound (Set.Ioi (-B)) := by
    refine IntegrableOn.add ?_ (integrableOn_exp_neg_Ioi (-B))
    rw [← Set.Ioc_union_Ioi_eq_Ioi hMB]
    refine IntegrableOn.union ?_ ?_
    · exact (integrableOn_const (C := Real.exp B + 1)
        (hs := measure_Ioc_lt_top.ne)).congr_fun (fun s hs ↦ by
          dsimp [g_bd]; split_ifs with h
          · rfl
          · exact absurd hs.2 h) measurableSet_Ioc
    · have hrp : IntegrableOn (fun s : ℝ ↦ C ^ 4 * s ^ (-4 : ℝ)) (Set.Ioi M) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) hM_pos).const_mul (C ^ 4)
      refine hrp.congr_fun (fun s (hs : M < s) ↦ ?_) measurableSet_Ioi
      dsimp [g_bd]; split_ifs with h
      · exact absurd hs (not_lt.mpr h)
      · rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast s 4, ← Real.rpow_neg (hM_pos.trans hs).le]
        norm_num
  have h_dom : ∀ k : ℕ, ∀ s ∈ Set.Ioi (-B),
      |(k + N : ℝ) * survivalFun μ (evtQuantile μ (k + N) + gumbelScale μ (k + N) * s)| ≤
        g_bd s := fun k s (hs : -B < s) ↦ by
    let n := k + N
    have hn_eq : (k + N : ℝ) = n := by dsimp [n]; push_cast; rfl
    have hn_ge : X ≤ n := (Nat.le_ceil X).trans (by
      exact_mod_cast (Nat.le_succ ⌈X⌉₊).trans ((le_max_left N₁ N₂).trans (Nat.le_add_left N k)))
    have han : 0 < gumbelScale μ n := ha_pos n hn_ge
    have hnn : 0 ≤ (n : ℝ) * survivalFun μ (evtQuantile μ n + gumbelScale μ n * s) :=
      mul_nonneg (Nat.cast_nonneg n) (survivalFun_nonneg μ _)
    rw [hn_eq, abs_of_nonneg hnn]
    dsimp [g_bd]; split_ifs with hsM
    · have hS_le := mul_le_mul_of_nonneg_left (antitone_survivalFun μ
        (show evtQuantile μ n + gumbelScale μ n * (-B) ≤
          evtQuantile μ n + gumbelScale μ n * s by nlinarith [han.le])) (Nat.cast_nonneg n)
      have hB_lt := hN₂ n ((le_max_right N₁ N₂).trans (Nat.le_add_left N k))
      rw [neg_neg] at hB_lt; exact hS_le.trans hB_lt.le
    · have hsC : C < s := (le_max_left C _).trans_lt (not_le.mp hsM)
      have hs_pos : 0 < s := hC_pos.trans hsC
      have hy1 : 1 ≤ (s / C) ^ (4 : ℕ) := one_le_pow₀ ((one_le_div hC_pos).mpr hsC.le)
      have hrp : ((s / C) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = s / C := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hs_pos.le hC_pos.le)]
        norm_num
      have hsub_bd := (hsub n hn_ge ((s / C) ^ (4 : ℕ)) hy1).2
      rw [hrp, mul_div_cancel₀ s hC_pos.ne', div_le_iff₀ han] at hsub_bd
      have harg :
          evtQuantile μ (n * (s / C) ^ (4 : ℕ)) ≤ evtQuantile μ n + gumbelScale μ n * s := by
        linarith
      have hn_ge2 : (2 : ℝ) ≤ n := hX2.trans hn_ge
      have hny_gt1 : 1 < (n : ℝ) * (s / C) ^ (4 : ℕ) := by nlinarith
      have hS_q : survivalFun μ (evtQuantile μ ((n : ℝ) * (s / C) ^ (4 : ℕ))) ≤
          ((n : ℝ) * (s / C) ^ (4 : ℕ))⁻¹ := by
        have hle := Measure.le_cdf_quantile μ (sub_lt_self 1 (one_div_pos.mpr (by positivity :
          (0 : ℝ) < (n : ℝ) * (s / C) ^ (4 : ℕ))))
        rw [evtQuantile_def, survivalFun_def, ← one_div ((n : ℝ) * (s / C) ^ (4 : ℕ))]; linarith
      have h1 := mul_le_mul_of_nonneg_left ((antitone_survivalFun μ harg).trans hS_q)
        (Nat.cast_nonneg n)
      refine h1.trans_eq ?_
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      field_simp [hn0, hC_pos.ne', hs_pos.ne']
  let F : ℕ → ℝ → ℝ := fun k s ↦
    |(k + N : ℝ) * survivalFun μ (evtQuantile μ (k + N) + gumbelScale μ (k + N) * s) -
      Real.exp (-s)|
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) (volume.restrict (Set.Ioi (-B))) := fun k ↦
    ((((measurable_const.mul ((measurable_survivalFun μ).comp
      (measurable_const.add (measurable_const.mul measurable_id)))).sub
      measurable_id.neg.exp).norm).aestronglyMeasurable).mono_measure Measure.restrict_le_self
  have hF_bd : ∀ k, ∀ᵐ s ∂(volume.restrict (Set.Ioi (-B))), ‖F k s‖ ≤ bound s := fun k ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have h0 : 0 ≤ F k s := abs_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact (abs_sub _ _).trans (add_le_add (h_dom k s hs)
      (by rw [abs_of_pos (Real.exp_pos _)]))
  have hF_lim : ∀ᵐ s ∂(volume.restrict (Set.Ioi (-B))),
      Tendsto (fun k ↦ F k s) atTop (𝓝 0) := by
    refine ae_of_all _ fun s ↦ ?_
    have hlim := ((tendsto_gumbel_survival μ hdoa s).comp (tendsto_add_atTop_nat N)).sub_const
      (Real.exp (-s))
    rw [sub_self] at hlim
    have hlim2 := hlim.abs
    rw [abs_zero] at hlim2
    exact hlim2.congr fun k ↦ by dsimp [F, Function.comp_apply]; push_cast; rfl
  have hI_lim : Tendsto (fun n : ℕ ↦
      ∫ s in Set.Ioi (-B),
        |(n : ℝ) * survivalFun μ (evtQuantile μ n + gumbelScale μ n * s) - Real.exp (-s)|)
      atTop (𝓝 0) := by
    have hdct := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bd hF_lim
    rw [integral_zero] at hdct
    have h1 : Tendsto (fun k : ℕ ↦ ∫ s in Set.Ioi (-B),
        |((k + N : ℕ) : ℝ) * survivalFun μ (evtQuantile μ (k + N : ℕ) +
          gumbelScale μ (k + N : ℕ) * s) - Real.exp (-s)|) atTop (𝓝 0) :=
      hdct.congr fun k ↦ by dsimp [F]; simp only [Nat.cast_add]
    exact (tendsto_add_atTop_iff_nat N).mp h1
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [eventually_ge_atTop N, hI_lim.eventually (Iio_mem_nhds hε)] with n hn hI y hy
  have hn_ge : X ≤ n := (Nat.le_ceil X).trans (by
    exact_mod_cast (Nat.le_succ ⌈X⌉₊).trans ((le_max_left N₁ N₂).trans hn))
  have han : 0 < gumbelScale μ n := ha_pos n hn_ge
  have hFn_int : IntegrableOn (fun s ↦
      |(n : ℝ) * survivalFun μ (evtQuantile μ n + gumbelScale μ n * s) - Real.exp (-s)|)
      (Set.Ioi (-B)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h_eq : (fun s ↦ |((k + N : ℕ) : ℝ) * survivalFun μ (evtQuantile μ (k + N : ℕ) +
        gumbelScale μ (k + N : ℕ) * s) - Real.exp (-s)|) = F k := by
      ext s; simp only [F, Nat.cast_add]
    rw [h_eq]; exact hbound_int.mono' (hF_meas k) (hF_bd k)
  have hg_int : IntegrableOn
      (fun s ↦ (n : ℝ) * survivalFun μ (evtQuantile μ n + gumbelScale μ n * s)) (Set.Ioi y) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hsub_set : Set.Ioi y ⊆ Set.Ioi (-B) := Set.Ioi_subset_Ioi hy.1
    refine (hbound_int.mono_set hsub_set).mono'
      ((measurable_const.mul ((measurable_survivalFun μ).comp
        (measurable_const.add (measurable_const.mul measurable_id)))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs, Nat.cast_add]
    exact (h_dom k s (hsub_set hs)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  have hdiff_eq : ((n : ℝ) / gumbelScale μ n) *
      (∫ u in Set.Ioi (evtQuantile μ n + gumbelScale μ n * y), survivalFun μ u) - Real.exp (-y) =
      ∫ s in Set.Ioi y,
        ((n : ℝ) * survivalFun μ (evtQuantile μ n + gumbelScale μ n * s) - Real.exp (-s)) := by
    rw [gumbel_tailIntegral_rescaled μ han, ← integral_exp_neg_Ioi y,
      ← integral_sub hg_int (integrableOn_exp_neg_Ioi y)]
  rw [Real.dist_eq, abs_sub_comm, hdiff_eq]
  have h_nrm := norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioi y))
    (fun s : ℝ ↦ (n : ℝ) * survivalFun μ (evtQuantile μ n + gumbelScale μ n * s) - Real.exp (-s))
  have h_nrm' : |∫ s in Set.Ioi y,
      ((n : ℝ) * survivalFun μ (evtQuantile μ n + gumbelScale μ n * s) - Real.exp (-s))| ≤
      ∫ s in Set.Ioi y,
        |(n : ℝ) * survivalFun μ (evtQuantile μ n + gumbelScale μ n * s) - Real.exp (-s)| := by
    simpa only [Real.norm_eq_abs] using h_nrm
  calc |∫ s in Set.Ioi y,
        ((n : ℝ) * survivalFun μ (evtQuantile μ n + gumbelScale μ n * s) - Real.exp (-s))|
      ≤ ∫ s in Set.Ioi y,
        |(n : ℝ) * survivalFun μ (evtQuantile μ n + gumbelScale μ n * s) - Real.exp (-s)| := h_nrm'
    _ ≤ ∫ s in Set.Ioi (-B),
        |(n : ℝ) * survivalFun μ (evtQuantile μ n + gumbelScale μ n * s) - Real.exp (-s)| :=
        setIntegral_mono_set hFn_int (ae_of_all _ fun _ ↦ abs_nonneg _)
          (Eventually.of_forall (Set.Ioi_subset_Ioi hy.1))
    _ < ε := hI

theorem evtQuantile_gumbel_abs_sub_div_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0)
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∃ N : ℕ, 2 ≤ N ∧ (∀ n ≥ N, 0 < gumbelScale μ n) ∧
      ∀ n ≥ N, ∀ y ∈ Set.Ioo (0 : ℝ) n,
        |evtQuantile μ (n / y) - evtQuantile μ n| / gumbelScale μ n ≤
          C * max (y ^ (-δ)) (y ^ δ) := by
  have hDH := isDeHaan_evtQuantile_gumbel μ hdoa
  have hSV := hDH.isSlowlyVarying
  have hmono : MonotoneOn (evtQuantile μ) (Set.Ici 2) :=
    (monotoneOn_evtQuantile μ).mono fun _ hx ↦ lt_of_lt_of_le (by norm_num) hx
  obtain ⟨C₁, hC₁_pos, X₁, hX₁_ge, ha_pos₁, hsub⟩ :=
    hDH.eventually_sub_div_le_rpow hmono (half_pos hδ)
  obtain ⟨X₂, hX₂_pos, ha_pos₂, hpot⟩ := hSV.exists_potter_bound (measurable_gumbelScale μ)
    (by norm_num : (1 : ℝ) < 2) (half_pos hδ)
  let X₀ : ℝ := max X₁ X₂
  have hX₀2 : 2 ≤ X₀ := (le_max_right 1 2).trans (hX₁_ge.trans (le_max_left _ _))
  have haX₀ : 0 < gumbelScale μ X₀ := ha_pos₁ X₀ (le_max_left _ _)
  have hUX₀ : 0 ≤ evtQuantile μ X₀ := evtQuantile_nonneg μ h0 (one_le_two.trans hX₀2)
  let C : ℝ := 2 * C₁ + 2 * evtQuantile μ X₀ / gumbelScale μ X₀
  have hC_pos : 0 < C := by positivity
  let N : ℕ := ⌈X₀⌉₊ + 1
  have hN2 : 2 ≤ N := by
    have : 2 ≤ ⌈X₀⌉₊ := by exact_mod_cast hX₀2.trans (Nat.le_ceil X₀)
    omega
  refine ⟨C, hC_pos, N, hN2, fun n hn ↦
    ha_pos₁ n ((le_max_left X₁ X₂).trans ((Nat.le_ceil X₀).trans
      (by exact_mod_cast (Nat.le_succ ⌈X₀⌉₊).trans hn))), fun n hn y hy ↦ ?_⟩
  have hnX₀ : X₀ ≤ n := (Nat.le_ceil X₀).trans (by exact_mod_cast (Nat.le_succ ⌈X₀⌉₊).trans hn)
  have hnX₁ : X₁ ≤ n := (le_max_left _ _).trans hnX₀
  have hnX₂ : X₂ ≤ n := (le_max_right _ _).trans hnX₀
  have hn_pos : (0 : ℝ) < n := (by linarith : (0 : ℝ) < 2).trans_le (hX₀2.trans hnX₀)
  have han : 0 < gumbelScale μ n := ha_pos₁ n hnX₁
  have hny1 : 1 < (n : ℝ) / y := (one_lt_div hy.1).mpr hy.2
  rcases le_or_gt y 1 with hy1 | hy1
  · have hU_le : evtQuantile μ n ≤ evtQuantile μ (n / y) :=
      monotoneOn_evtQuantile μ (by linarith : 1 < (n : ℝ)) hny1
        ((le_div_iff₀ hy.1).mpr (by nlinarith))
    rw [abs_of_nonneg (sub_nonneg.mpr hU_le)]
    have hbd := (hsub n hnX₁ y⁻¹ ((one_le_inv₀ hy.1).mpr hy1)).2
    rw [div_eq_mul_inv] at hbd ⊢
    have hrp : (y⁻¹) ^ (δ / 2) ≤ y ^ (-δ) := by
      rw [Real.inv_rpow hy.1.le, ← Real.rpow_neg hy.1.le]
      exact Real.rpow_le_rpow_of_exponent_ge hy.1 hy1 (by linarith)
    calc (evtQuantile μ (n * y⁻¹) - evtQuantile μ n) * (gumbelScale μ n)⁻¹
        ≤ C₁ * (y⁻¹) ^ (δ / 2) := hbd
      _ ≤ C * y ^ (-δ) := mul_le_mul (by linarith [div_nonneg (mul_nonneg two_pos.le hUX₀) haX₀.le])
          hrp (Real.rpow_nonneg (inv_nonneg.mpr hy.1.le) (δ / 2)) hC_pos.le
      _ ≤ C * max (y ^ (-δ)) (y ^ δ) := mul_le_mul_of_nonneg_left (le_max_left _ _) hC_pos.le
  · have hU_le : evtQuantile μ (n / y) ≤ evtQuantile μ n :=
      monotoneOn_evtQuantile μ hny1 (by linarith : 1 < (n : ℝ))
        ((div_le_iff₀ hy.1).mpr (by nlinarith))
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hU_le)]
    rcases le_or_gt X₀ ((n : ℝ) / y) with hgeX₀ | hltX₀
    · have ha_ny : 0 < gumbelScale μ (n / y) := ha_pos₁ _ ((le_max_left _ _).trans hgeX₀)
      have h1 := (hsub (n / y) ((le_max_left _ _).trans hgeX₀) y hy1.le).2
      rw [div_mul_cancel₀ _ hy.1.ne'] at h1
      have h2 := hpot n hnX₂ (n / y) ((le_max_right _ _).trans hgeX₀)
      rw [show (n : ℝ) / y / n = y⁻¹ by field_simp [hn_pos.ne', hy.1.ne'], Real.inv_rpow hy.1.le,
        Real.inv_rpow hy.1.le, ← Real.rpow_neg hy.1.le, ← Real.rpow_neg hy.1.le, neg_neg,
        max_comm, Asymptotics.max_rpow_eq_of_one_le hy1.le (half_pos hδ)] at h2
      calc (evtQuantile μ n - evtQuantile μ (n / y)) / gumbelScale μ n
          = ((evtQuantile μ n - evtQuantile μ (n / y)) / gumbelScale μ (n / y)) *
              (gumbelScale μ (n / y) / gumbelScale μ n) := by field_simp [ha_ny.ne', han.ne']
        _ ≤ (C₁ * y ^ (δ / 2)) * (2 * y ^ (δ / 2)) :=
            mul_le_mul h1 h2 (div_nonneg ha_ny.le han.le) (by positivity)
        _ = 2 * C₁ * y ^ δ := by
            rw [mul_mul_mul_comm, ← Real.rpow_add hy.1, add_halves]; ring
        _ ≤ C * max (y ^ (-δ)) (y ^ δ) :=
            mul_le_mul (by linarith [div_nonneg (mul_nonneg two_pos.le hUX₀) haX₀.le])
              (le_max_right _ _) (Real.rpow_nonneg hy.1.le _) hC_pos.le
    · have hU_ny : 0 ≤ evtQuantile μ (n / y) := evtQuantile_nonneg μ h0 hny1.le
      let z : ℝ := n / X₀
      have hz1 : 1 ≤ z := (one_le_div (by linarith : 0 < X₀)).mpr hnX₀
      have hzy : z < y := (div_lt_iff₀ (by linarith : 0 < X₀)).mpr
        (by have := (div_lt_iff₀ hy.1).mp hltX₀; linarith)
      have h1 := (hsub X₀ (le_max_left _ _) z hz1).2
      rw [show X₀ * z = n by dsimp [z]; field_simp [(by linarith : X₀ ≠ 0)]] at h1
      have h2 := hpot n hnX₂ X₀ (le_max_right _ _)
      rw [show X₀ / n = z⁻¹ by dsimp [z]; rw [inv_div], Real.inv_rpow (by linarith),
        Real.inv_rpow (by linarith), ← Real.rpow_neg (by linarith), ← Real.rpow_neg (by linarith),
        neg_neg, max_comm, Asymptotics.max_rpow_eq_of_one_le hz1 (half_pos hδ)] at h2
      have hterm1 : (evtQuantile μ n - evtQuantile μ X₀) / gumbelScale μ n ≤ 2 * C₁ * y ^ δ := by
        calc (evtQuantile μ n - evtQuantile μ X₀) / gumbelScale μ n
            = ((evtQuantile μ n - evtQuantile μ X₀) / gumbelScale μ X₀) *
                (gumbelScale μ X₀ / gumbelScale μ n) := by field_simp [haX₀.ne', han.ne']
          _ ≤ (C₁ * z ^ (δ / 2)) * (2 * z ^ (δ / 2)) :=
              mul_le_mul h1 h2 (div_nonneg haX₀.le han.le) (by positivity)
          _ = 2 * C₁ * z ^ δ := by
              rw [mul_mul_mul_comm, ← Real.rpow_add (by linarith : 0 < z), add_halves]; ring
          _ ≤ 2 * C₁ * y ^ δ := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by linarith) hzy.le hδ.le) (by positivity)
      have hterm2 : evtQuantile μ X₀ / gumbelScale μ n ≤
          (2 * evtQuantile μ X₀ / gumbelScale μ X₀) * y ^ δ := by
        calc evtQuantile μ X₀ / gumbelScale μ n
            = (evtQuantile μ X₀ / gumbelScale μ X₀) * (gumbelScale μ X₀ / gumbelScale μ n) := by
                field_simp [haX₀.ne', han.ne']
          _ ≤ (evtQuantile μ X₀ / gumbelScale μ X₀) * (2 * z ^ (δ / 2)) :=
              mul_le_mul_of_nonneg_left h2 (div_nonneg hUX₀ haX₀.le)
          _ ≤ (2 * evtQuantile μ X₀ / gumbelScale μ X₀) * y ^ δ := by
              rw [show (evtQuantile μ X₀ / gumbelScale μ X₀) * (2 * z ^ (δ / 2)) =
                (2 * evtQuantile μ X₀ / gumbelScale μ X₀) * z ^ (δ / 2) by ring]
              exact mul_le_mul_of_nonneg_left
                ((Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)).trans
                  (Real.rpow_le_rpow (by linarith) hzy.le hδ.le)) (by positivity)
      calc (evtQuantile μ n - evtQuantile μ (n / y)) / gumbelScale μ n
          ≤ evtQuantile μ n / gumbelScale μ n := div_le_div_of_nonneg_right (by linarith) han.le
        _ = (evtQuantile μ n - evtQuantile μ X₀) / gumbelScale μ n +
              evtQuantile μ X₀ / gumbelScale μ n := by ring
        _ ≤ C * y ^ δ := by dsimp [C]; linarith
        _ ≤ C * max (y ^ (-δ)) (y ^ δ) := mul_le_mul_of_nonneg_left (le_max_right _ _) hC_pos.le

end Papers.arxiv_2602_18756
