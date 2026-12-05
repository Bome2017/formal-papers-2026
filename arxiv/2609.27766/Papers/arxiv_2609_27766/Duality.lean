module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Forré, "Type-II Error Bounds for
   Test Supermartingales from Lower-Tail Hypotheses", arXiv:2609.27766 (v1),
   https://arxiv.org/abs/2609.27766. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27766.DualityHelpers
public import Papers.arxiv_2609_27766.DualityBoundary

import PaperLib.Probability.LargeDeviations.GibbsConditioning
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.InformationTheory.KullbackLeibler.Convex

/-!
# Variational Duality, Information Projection, and Steepness

This module formalizes Section 3.4 and Appendix A.4 (`prp:duality`, `rem:steep`) of Patrick Forré,
*Type-II Error Bounds for Test Supermartingales from Lower-Tail Hypotheses* (`arXiv:2609.27766v1`),
re-exporting `Papers.«arxiv-2609.27766».DualityHelpers` and
`Papers.«arxiv-2609.27766».DualityBoundary`:

1. **Positive maximal tilt `(e)` and global duality** (`prp:duality`(e), Steps 7–9, `eq:duality`,
   `eq:duality-attained`): `duality_of_mem_Ioo_sMax_pos` and `duality_eq` (`𝒥(c) = 𝒟(c)` for
   every `c : ℝ`).
2. **Steepness, non-steepness, and discrete boundary example** (`rem:steep`, `eq:nonsteep`):
   `steep_tilt_solvable`, `nonsteep_iff`, `nonsteep_not_attained_of_lt_tiltedMean`, and the
   discrete law `P₁(log E = -k) ∝ e^{-k} k^{-2}` (`steepBoundaryMeasure`, `steepBoundaryE`).

## Main declarations

* `Papers.«arxiv-2609.27766».duality_of_mem_Ioo_sMax_pos` (`prp:duality`(e)).
* `Papers.«arxiv-2609.27766».duality_eq` (`eq:duality`).
* `Papers.«arxiv-2609.27766».steep_tilt_solvable`,
  `Papers.«arxiv-2609.27766».nonsteep_iff`,
  `Papers.«arxiv-2609.27766».nonsteep_not_attained_of_lt_tiltedMean` (`rem:steep`, `eq:nonsteep`).
* `Papers.«arxiv-2609.27766».steepBoundaryWeight`,
  `Papers.«arxiv-2609.27766».steepBoundaryNorm`,
  `Papers.«arxiv-2609.27766».steepBoundaryMeasure`,
  `Papers.«arxiv-2609.27766».steepBoundaryE`,
  `Papers.«arxiv-2609.27766».isProbabilityMeasure_steepBoundaryMeasure`,
  `Papers.«arxiv-2609.27766».steepBoundary_dualitySMax`,
  `Papers.«arxiv-2609.27766».steepBoundary_negLogMGF_one_ne_top`,
  `Papers.«arxiv-2609.27766».steepBoundary_tiltedMean_one`,
  `Papers.«arxiv-2609.27766».steepBoundary_tilt_solvable`.

## Source correspondence

* `t2tsmg-ladder-arxiv-v1.tex` (`arXiv:2609.27766v1`):
  `\label{prp:duality}`, `\label{eq:duality}`, `\label{eq:duality-attained}`,
  `\label{rem:steep}`, `\label{eq:nonsteep}`, `\label{eq:noroot}`, `\label{eq:Jboundary}`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2609_27766

/-! ### Positive maximal tilt and global duality (Steps 7–9: part (e) and `eq:duality`) -/

section PositiveMaxTilt

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Strict positivity of `𝒥(c)` whenever `c < μ` and `s_max > 0` (`prp:duality`, Step 7). -/
private lemma dualityDual_pos_of_lt_mean_of_sMax_pos {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {E : Ω → ℝ≥0∞} (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤)
    (hX_neg : ∫⁻ ω, ENNReal.ofReal (-logVal E ω) ∂P₁ < ⊤) {c : ℝ}
    (hc_lt : (c : EReal) < extExpectation P₁ (logVal E))
    (hs_pos : 0 < dualitySMax P₁ E) :
    0 < dualityDual P₁ E c := by
  have hev_gt : ∀ᶠ s in 𝓝[>] (0 : ℝ), (c : EReal) < tiltedMean P₁ E s :=
    (tendsto_tiltedMean_zero_right hE hE_ae hX_neg hs_pos).eventually (lt_mem_nhds hc_lt)
  rw [eventually_nhdsWithin_iff] at hev_gt
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp hev_gt
  rw [dualitySMax_def, lt_iSup_iff] at hs_pos
  obtain ⟨u, hu⟩ := hs_pos
  rw [lt_iSup_iff] at hu
  obtain ⟨⟨_, hu_fin⟩, hu_pos⟩ := hu
  have huR : 0 < u := ENNReal.ofReal_pos.mp hu_pos
  set b : ℝ := min (r / 2) (u / 2)
  have hb_pos : 0 < b := lt_min (half_pos hr_pos) (half_pos huR)
  have hb_lt_r : b < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hb_lt_u : b < u := (min_le_right _ _).trans_lt (half_lt_self huR)
  let g : ℝ → ℝ := fun s ↦ -s * c - (negLogMGF P₁ E s).toReal
  have hs_lt_of_le_b : ∀ {s : ℝ}, s ≤ b → ENNReal.ofReal s < dualitySMax P₁ E := fun hsb ↦
    ((ENNReal.ofReal_lt_ofReal_iff huR).mpr (hsb.trans_lt hb_lt_u)).trans_le
      (ofReal_le_dualitySMax huR.le hu_fin)
  have hgt_all : ∀ s ∈ Ioc 0 b, c < (tiltedMean P₁ E s).toReal := fun s ⟨hs0, hsb⟩ ↦ by
    have hdist : dist s 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs0]; exact hsb.trans_lt hb_lt_r
    have hltE : (c : EReal) < tiltedMean P₁ E s := hr_sub hdist hs0
    have hint := integrable_logVal_tiltedLaw_of_interior hE hE_ae hs0 (hs_lt_of_le_b hsb)
    rw [tiltedMean_def, extExpectation_eq_coe_integral hint, EReal.coe_lt_coe_iff] at hltE
    rwa [tiltedMean_def, extExpectation_eq_coe_integral hint, EReal.toReal_coe]
  have hderiv : ∀ s ∈ Ioo 0 b, HasDerivAt g ((tiltedMean P₁ E s).toReal - c) s :=
    fun s ⟨hs0, hsb⟩ ↦ hasDerivAt_negLogMGF_gap hE hE_ae c hs0 (hs_lt_of_le_b hsb.le)
  have hg_cont : ContinuousOn g (Icc 0 b) := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl | hs0
    · exact continuousWithinAt_negLogMGF_gap_zero hE hE_ae
        ((ENNReal.ofReal_pos.mpr huR).trans_le (ofReal_le_dualitySMax huR.le hu_fin)) c b
    · exact (hasDerivAt_negLogMGF_gap hE hE_ae c hs0
        (hs_lt_of_le_b hs.2)).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hb_pos hg_cont
    (fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt)
  have hgb_pos : 0 < g b := by
    have hpos_slope : 0 < (g b - g 0) / (b - 0) := by
      rw [← hslope, (hderiv ξ hξ).deriv]
      exact sub_pos.mpr (hgt_all ξ ⟨hξ.1, hξ.2.le⟩)
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero, sub_zero, div_pos_iff_of_pos_right hb_pos] at hpos_slope
    exact hpos_slope
  rw [dualityDual_def]
  exact (ENNReal.ofReal_pos.mpr hgb_pos).trans_le
    (le_iSup₂_of_le b ⟨hb_pos.le, negLogMGF_ne_top_of_le hE hE_ae hb_pos.le hb_lt_u.le hu_fin⟩
      le_rfl)

/-- Step 7 boundary analysis: if `x₀ < c < μ`, `s_max > 0`, and `m(s) > c` on all of `(0, s_max)`
(`eq:noroot`), then `s_max < ⊤`, `Λ(s_max) < ∞`, `E_{P₁}[|log E| E^{-s_max}] < ∞`,
`log E ∈ L¹(Q_{s_max})`, `c ≤ m(s_max)`, and `𝒥(c) = -s_max * c - Λ(s_max)` (`eq:Jboundary`). -/
private lemma no_interior_root_properties {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {E : Ω → ℝ≥0∞} (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤)
    {c : ℝ} (hc_gt : essInfLog P₁ E < (c : EReal))
    (hs_pos : 0 < dualitySMax P₁ E)
    (hnoroot : ∀ s : ℝ, 0 < s → ENNReal.ofReal s < dualitySMax P₁ E →
      c < (tiltedMean P₁ E s).toReal) :
    dualitySMax P₁ E < ⊤ ∧
      negLogMGF P₁ E (dualitySMax P₁ E).toReal ≠ ⊤ ∧
      ∫⁻ ω, ENNReal.ofReal |logVal E ω| * E ω ^ (-(dualitySMax P₁ E).toReal) ∂P₁ < ⊤ ∧
      Integrable (logVal E) (tiltedLaw P₁ E (dualitySMax P₁ E).toReal) ∧
      c ≤ (tiltedMean P₁ E (dualitySMax P₁ E).toReal).toReal ∧
      dualityDual P₁ E c =
        ENNReal.ofReal (-(dualitySMax P₁ E).toReal * c -
          (negLogMGF P₁ E (dualitySMax P₁ E).toReal).toReal) := by
  let g : ℝ → ℝ := fun s ↦ -s * c - (negLogMGF P₁ E s).toReal
  have hg_mono : ∀ ⦃s₁ s₂ : ℝ⦄, 0 ≤ s₁ → s₁ ≤ s₂ → ENNReal.ofReal s₂ < dualitySMax P₁ E →
      g s₁ ≤ g s₂ := by
    intro s₁ s₂ hs₁ h12 hs₂
    rcases h12.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hg_cont : ContinuousOn g (Icc s₁ s₂) := by
      intro t ht
      rcases (hs₁.trans ht.1).eq_or_lt with ht0 | ht_pos
      · have hzero : t = 0 := ht0.symm
        have hs₁0 : s₁ = 0 := le_antisymm (ht.1.trans_eq ht0.symm) hs₁
        subst hzero hs₁0
        exact continuousWithinAt_negLogMGF_gap_zero hE hE_ae hs_pos c s₂
      · exact (hasDerivAt_negLogMGF_gap hE hE_ae c ht_pos
          ((ENNReal.ofReal_le_ofReal ht.2).trans_lt hs₂)).continuousAt.continuousWithinAt
    have hg_diff : ∀ t ∈ Ioo s₁ s₂, HasDerivAt g ((tiltedMean P₁ E t).toReal - c) t := fun t ht ↦
      hasDerivAt_negLogMGF_gap hE hE_ae c (hs₁.trans_lt ht.1)
        ((ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hs₂)
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hlt hg_cont
      (fun t ht ↦ (hg_diff t ht).differentiableAt.differentiableWithinAt)
    have hpos : 0 < (g s₂ - g s₁) / (s₂ - s₁) := by
      rw [← hslope, (hg_diff ξ hξ).deriv]
      exact sub_pos.mpr (hnoroot ξ (hs₁.trans_lt hξ.1)
        ((ENNReal.ofReal_le_ofReal hξ.2.le).trans_lt hs₂))
    rw [div_pos_iff_of_pos_right (sub_pos.mpr hlt)] at hpos
    linarith
  have hg_nonneg : ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < dualitySMax P₁ E → 0 ≤ g s := by
    intro s hs0 hs_lt
    have hg0 : g 0 = 0 := by simp [g]
    exact hg0 ▸ hg_mono le_rfl hs0 hs_lt
  have hsmax_lt_top : dualitySMax P₁ E < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    obtain ⟨c', hc'_gt, hc'_lt⟩ : ∃ c' : ℝ, essInfLog P₁ E < (c' : EReal) ∧ c' < c := by
      by_cases hbot : essInfLog P₁ E = ⊥
      · exact ⟨c - 1, hbot ▸ EReal.bot_lt_coe _, by linarith⟩
      · set x₀ : ℝ := (essInfLog P₁ E).toReal
        have hx₀ : (x₀ : EReal) = essInfLog P₁ E :=
          EReal.coe_toReal (essInfLog_lt_top hE_ae).ne hbot
        have hltR : x₀ < c := EReal.coe_lt_coe_iff.mp (hx₀.symm ▸ hc_gt)
        refine ⟨(x₀ + c) / 2, ?_, by linarith⟩
        rw [← hx₀, EReal.coe_lt_coe_iff]; linarith
    have hPc'_pos : 0 < P₁ {ω | logVal E ω ≤ c'} :=
      measure_logVal_le_pos_of_essInfLog_lt hE_ae hc'_gt
    have hPc'_real : 0 < P₁.real {ω | logVal E ω ≤ c'} :=
      ENNReal.toReal_pos hPc'_pos.ne' (measure_ne_top P₁ _)
    set s : ℝ := max 1 ((-Real.log (P₁.real {ω | logVal E ω ≤ c'}) + 1) / (c - c'))
    have hs_pos' : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hs_lt : ENNReal.ofReal s < dualitySMax P₁ E := htop ▸ ENNReal.ofReal_lt_top
    have hs_fin : negLogMGF P₁ E s ≠ ⊤ :=
      negLogMGF_ne_top_of_lt_dualitySMax hE hE_ae hs_pos'.le hs_lt
    have hint := (negLogMGF_ne_top_iff_integrable_exp hE hE_ae s).mp hs_fin
    have hΛ_ge : -s * c' + Real.log (P₁.real {ω | logVal E ω ≤ c'}) ≤
        (negLogMGF P₁ E s).toReal := by
      rw [negLogMGF_eq_coe_log_integral hE hE_ae hs_fin, EReal.toReal_coe]
      have hset : Real.exp (-s * c') * P₁.real {ω | logVal E ω ≤ c'} ≤
          ∫ ω, Real.exp (-s * logVal E ω) ∂P₁ := by
        have hA : MeasurableSet {ω | logVal E ω ≤ c'} :=
          measurableSet_le (measurable_logVal hE) measurable_const
        calc Real.exp (-s * c') * P₁.real {ω | logVal E ω ≤ c'}
            = ∫ _ω in {ω | logVal E ω ≤ c'}, Real.exp (-s * c') ∂P₁ := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ ω in {ω | logVal E ω ≤ c'}, Real.exp (-s * logVal E ω) ∂P₁ :=
              setIntegral_mono_on (integrableOn_const (measure_ne_top P₁ _)) hint.integrableOn hA
                fun ω (hω : logVal E ω ≤ c') ↦ Real.exp_le_exp.mpr (by nlinarith)
          _ ≤ ∫ ω, Real.exp (-s * logVal E ω) ∂P₁ :=
              setIntegral_le_integral hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hPc'_real) hset
      rwa [Real.log_mul (Real.exp_pos _).ne' hPc'_real.ne', Real.log_exp] at hlog
    have hgs_nn : 0 ≤ g s := hg_nonneg s hs_pos'.le hs_lt
    have hmul : -Real.log (P₁.real {ω | logVal E ω ≤ c'}) + 1 ≤ s * (c - c') :=
      (div_le_iff₀ (sub_pos.mpr hc'_lt)).mp (le_max_right _ _)
    dsimp only [g] at hgs_nn
    linarith
  set sm : ℝ := (dualitySMax P₁ E).toReal
  have hsm_pos : 0 < sm := ENNReal.toReal_pos hs_pos.ne' hsmax_lt_top.ne
  have hsm_coe : ENNReal.ofReal sm = dualitySMax P₁ E := ENNReal.ofReal_toReal hsmax_lt_top.ne
  let seq : ℕ → ℝ := fun n ↦ sm * ((n : ℝ) + 1) / ((n : ℝ) + 2)
  have hseq_pos : ∀ n, 0 < seq n := fun n ↦ by dsimp only [seq]; positivity
  have hseq_lt : ∀ n, seq n < sm := fun n ↦ by
    dsimp only [seq]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hseq_ge_half : ∀ n, sm / 2 ≤ seq n := fun n ↦ by
    dsimp only [seq]
    rw [div_le_div_iff₀ zero_lt_two (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hseq_lt_smax : ∀ n, ENNReal.ofReal (seq n) < dualitySMax P₁ E := fun n ↦ by
    rw [← hsm_coe]; exact (ENNReal.ofReal_lt_ofReal_iff hsm_pos).mpr (hseq_lt n)
  have hseq_tend : Tendsto seq atTop (𝓝 sm) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have hrew : ∀ n : ℕ, ((n : ℝ) + 1) / ((n : ℝ) + 2) = 1 - 1 / ((n : ℝ) + 2) := fun n ↦ by
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        field_simp [hpos.ne']; ring
      simp_rw [hrew]
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    simpa [seq, mul_div_assoc] using tendsto_const_nhds.mul h1
  have hZ_bd : ∀ n, ∫⁻ ω, ENNReal.ofReal (Real.exp (-seq n * logVal E ω)) ∂P₁ ≤
      ENNReal.ofReal (Real.exp (sm * |c|)) := fun n ↦ by
    have hfin := negLogMGF_ne_top_of_lt_dualitySMax hE hE_ae (hseq_pos n).le (hseq_lt_smax n)
    have hint := (negLogMGF_ne_top_iff_integrable_exp hE hE_ae (seq n)).mp hfin
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlog : (negLogMGF P₁ E (seq n)).toReal ≤ -seq n * c := by
      have h0 := hg_nonneg (seq n) (hseq_pos n).le (hseq_lt_smax n)
      dsimp only [g] at h0; linarith
    rw [negLogMGF_eq_coe_log_integral hE hE_ae hfin, EReal.toReal_coe] at hlog
    refine ((Real.log_le_iff_le_exp (integral_exp_pos hint)).mp hlog).trans
      (Real.exp_le_exp.mpr ?_)
    have : -c ≤ |c| := neg_le_abs c
    have : -seq n * c ≤ seq n * |c| := by nlinarith [hseq_pos n]
    have : seq n * |c| ≤ sm * |c| := mul_le_mul_of_nonneg_right (hseq_lt n).le (abs_nonneg c)
    linarith
  have hsm_fin : negLogMGF P₁ E sm ≠ ⊤ := by
    rw [negLogMGF_def, ne_eq, ENNReal.log_eq_top_iff, lintegral_rpow_neg_eq_lintegral_exp hE_ae]
    have hfatou : ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal (Real.exp (-seq n * logVal E ω))) atTop ∂P₁ ≤
        liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (Real.exp (-seq n * logVal E ω)) ∂P₁) atTop :=
      lintegral_liminf_le (fun n ↦ ENNReal.measurable_ofReal.comp
        (measurable_exp.comp ((measurable_logVal hE).const_mul (-seq n))))
    have hliminf : (fun ω ↦ liminf (fun n ↦ ENNReal.ofReal (Real.exp (-seq n * logVal E ω)))
        atTop) = fun ω ↦ ENNReal.ofReal (Real.exp (-sm * logVal E ω)) := by
      ext ω
      exact ((ENNReal.continuous_ofReal.tendsto _).comp
        ((Real.continuous_exp.tendsto _).comp (hseq_tend.neg.mul_const (logVal E ω)))).liminf_eq
    rw [hliminf] at hfatou
    exact ((hfatou.trans (liminf_le_of_frequently_le' (f := atTop)
      (Eventually.of_forall hZ_bd).frequently)).trans_lt ENNReal.ofReal_lt_top).ne
  have hZsm_int := (negLogMGF_ne_top_iff_integrable_exp hE hE_ae sm).mp hsm_fin
  have hZsm_pos : 0 < ∫ ω, Real.exp (-sm * logVal E ω) ∂P₁ := integral_exp_pos hZsm_int
  have hZ_tend := tendsto_integral_exp_left hE hE_ae hsm_fin hseq_pos hseq_lt hseq_tend
  have hΛ_tend : Tendsto (fun n : ℕ ↦ (negLogMGF P₁ E (seq n)).toReal)
      atTop (𝓝 (negLogMGF P₁ E sm).toReal) := by
    have heq_n : ∀ n, (negLogMGF P₁ E (seq n)).toReal =
        Real.log (∫ ω, Real.exp (-seq n * logVal E ω) ∂P₁) := fun n ↦ by
      rw [negLogMGF_eq_coe_log_integral hE hE_ae
        (negLogMGF_ne_top_of_lt_dualitySMax hE hE_ae (hseq_pos n).le (hseq_lt_smax n)),
        EReal.toReal_coe]
    simp_rw [heq_n]
    rw [negLogMGF_eq_coe_log_integral hE hE_ae hsm_fin, EReal.toReal_coe]
    exact (Real.continuousAt_log hZsm_pos.ne').tendsto.comp hZ_tend
  let Xp : Ω → ℝ := fun ω ↦ max (logVal E ω) 0
  let Xn : Ω → ℝ := fun ω ↦ max (-logVal E ω) 0
  have hXp_m : Measurable Xp := (measurable_logVal hE).max measurable_const
  have hXn_m : Measurable Xn := (measurable_logVal hE).neg.max measurable_const
  have hXp_sm_bd : ∀ s : ℝ, sm / 2 ≤ s → ∀ ω,
      Xp ω * Real.exp (-s * logVal E ω) ≤ (sm / 2)⁻¹ := fun s hs ω ↦ by
    dsimp only [Xp]
    rcases le_total (logVal E ω) 0 with hx | hx
    · rw [max_eq_right hx, zero_mul]; positivity
    · rw [max_eq_left hx]
      have h1 : (sm / 2) * logVal E ω ≤ Real.exp ((sm / 2) * logVal E ω) := by
        linarith [add_one_le_exp ((sm / 2) * logVal E ω)]
      have h2 : Real.exp (-s * logVal E ω) ≤ Real.exp (-(sm / 2) * logVal E ω) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h3 : logVal E ω * Real.exp (-(sm / 2) * logVal E ω) ≤ (sm / 2)⁻¹ := by
        rw [neg_mul, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
        have h4 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (half_pos hsm_pos).le)
        rwa [← mul_assoc, inv_mul_cancel₀ (half_pos hsm_pos).ne', one_mul] at h4
      exact (mul_le_mul_of_nonneg_left h2 hx).trans h3
  have hXp_sm_int : Integrable (fun ω ↦ Xp ω * Real.exp (-sm * logVal E ω)) P₁ :=
    Integrable.of_mem_Icc 0 (sm / 2)⁻¹
      (hXp_m.mul (measurable_exp.comp ((measurable_logVal hE).const_mul (-sm)))).aemeasurable
      (ae_of_all _ fun ω ↦ ⟨mul_nonneg (le_max_right _ _) (Real.exp_pos _).le,
        hXp_sm_bd sm (by linarith) ω⟩)
  have hXn_sm_fin : ∫⁻ ω, ENNReal.ofReal (Xn ω * Real.exp (-sm * logVal E ω)) ∂P₁ < ⊤ := by
    set B : ℝ := Real.exp (sm * |c|)
    have hB : ∀ n, ∫ ω, Real.exp (-seq n * logVal E ω) ∂P₁ ≤ B := fun n ↦ by
      have hfin := negLogMGF_ne_top_of_lt_dualitySMax hE hE_ae (hseq_pos n).le (hseq_lt_smax n)
      have hint := (negLogMGF_ne_top_iff_integrable_exp hE hE_ae (seq n)).mp hfin
      have h1 := hZ_bd n
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp h1
    set C : ℝ := (sm / 2)⁻¹ + |c| * B
    have hXn_bd : ∀ n, ∫⁻ ω, ENNReal.ofReal (Xn ω * Real.exp (-seq n * logVal E ω)) ∂P₁ ≤
        ENNReal.ofReal C := fun n ↦ by
      have hsn_lt := hseq_lt_smax n
      have hsn_pos := hseq_pos n
      have hX_int := integrable_logVal_tiltedLaw_of_interior hE hE_ae hsn_pos hsn_lt
      have hsn_fin := negLogMGF_ne_top_of_lt_dualitySMax hE hE_ae hsn_pos.le hsn_lt
      have hZ_int := (negLogMGF_ne_top_iff_integrable_exp hE hE_ae (seq n)).mp hsn_fin
      have hZ_pos : 0 < ∫ ω, Real.exp (-seq n * logVal E ω) ∂P₁ := integral_exp_pos hZ_int
      have hm_gt : c < (tiltedMean P₁ E (seq n)).toReal := hnoroot (seq n) hsn_pos hsn_lt
      rw [tiltedMean_toReal_eq_div hE hE_ae hsn_fin hX_int, lt_div_iff₀ hZ_pos] at hm_gt
      have hmul_int : Integrable (fun ω ↦ logVal E ω * Real.exp (-seq n * logVal E ω)) P₁ := by
        have hX_int' : Integrable (logVal E) (P₁.tilted (fun ω ↦ -seq n * logVal E ω)) := by
          simpa [tiltedLaw_def] using hX_int
        simpa [smul_eq_mul, mul_comm] using (integrable_tilted_iff hZ_int (logVal E)).mp hX_int'
      have hXp_n : Integrable (fun ω ↦ Xp ω * Real.exp (-seq n * logVal E ω)) P₁ :=
        Integrable.of_mem_Icc 0 (sm / 2)⁻¹
          (hXp_m.mul (measurable_exp.comp
            ((measurable_logVal hE).const_mul (-seq n)))).aemeasurable
          (ae_of_all _ fun ω ↦ ⟨mul_nonneg (le_max_right _ _) (Real.exp_pos _).le,
            hXp_sm_bd (seq n) (hseq_ge_half n) ω⟩)
      have hsub_fn : (fun ω ↦ Xn ω * Real.exp (-seq n * logVal E ω)) =
          fun ω ↦ Xp ω * Real.exp (-seq n * logVal E ω) -
            logVal E ω * Real.exp (-seq n * logVal E ω) := by
        ext ω
        calc Xn ω * Real.exp (-seq n * logVal E ω)
            = (Xp ω - logVal E ω) * Real.exp (-seq n * logVal E ω) := by
                congr 1; dsimp only [Xp, Xn]; linarith [real_eq_posPart_sub_negPart (logVal E ω)]
          _ = Xp ω * Real.exp (-seq n * logVal E ω) -
                logVal E ω * Real.exp (-seq n * logVal E ω) := by ring
      have hXn_n : Integrable (fun ω ↦ Xn ω * Real.exp (-seq n * logVal E ω)) P₁ := by
        rw [hsub_fn]; exact hXp_n.sub hmul_int
      have hXp_le : ∫ ω, Xp ω * Real.exp (-seq n * logVal E ω) ∂P₁ ≤ (sm / 2)⁻¹ := by
        simpa using integral_mono hXp_n (integrable_const (sm / 2)⁻¹)
          (hXp_sm_bd (seq n) (hseq_ge_half n))
      rw [← ofReal_integral_eq_lintegral_ofReal hXn_n
        (ae_of_all _ fun _ ↦ mul_nonneg (le_max_right _ _) (Real.exp_pos _).le),
        hsub_fn, integral_sub hXp_n hmul_int]
      refine ENNReal.ofReal_le_ofReal ?_
      have : -c ≤ |c| := neg_le_abs c
      have : -c * ∫ ω, Real.exp (-seq n * logVal E ω) ∂P₁ ≤ |c| * B := by
        nlinarith [hZ_pos, abs_nonneg c, hB n]
      dsimp only [C]; linarith
    have hfatou :
        ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal (Xn ω * Real.exp (-seq n * logVal E ω))) atTop ∂P₁ ≤
          liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (Xn ω * Real.exp (-seq n * logVal E ω)) ∂P₁) atTop :=
      lintegral_liminf_le (fun n ↦ ENNReal.measurable_ofReal.comp
        (hXn_m.mul (measurable_exp.comp ((measurable_logVal hE).const_mul (-seq n)))))
    have hliminf : (fun ω ↦ liminf (fun n ↦ ENNReal.ofReal (Xn ω * Real.exp (-seq n * logVal E ω)))
        atTop) = fun ω ↦ ENNReal.ofReal (Xn ω * Real.exp (-sm * logVal E ω)) := by
      ext ω
      exact ((ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.mul
        ((Real.continuous_exp.tendsto _).comp (hseq_tend.neg.mul_const (logVal E ω))))).liminf_eq
    rw [hliminf] at hfatou
    exact (hfatou.trans (liminf_le_of_frequently_le' (f := atTop)
      (Eventually.of_forall hXn_bd).frequently)).trans_lt ENNReal.ofReal_lt_top
  have hXn_sm_int : Integrable (fun ω ↦ Xn ω * Real.exp (-sm * logVal E ω)) P₁ :=
    (lintegral_ofReal_ne_top_iff_integrable
      (hXn_m.mul
        (measurable_exp.comp ((measurable_logVal hE).const_mul (-sm)))).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)).mp hXn_sm_fin.ne
  have habs_sm_int : Integrable (fun ω ↦ |logVal E ω| * Real.exp (-sm * logVal E ω)) P₁ := by
    have heq : (fun ω ↦ |logVal E ω| * Real.exp (-sm * logVal E ω)) =
        fun ω ↦ Xp ω * Real.exp (-sm * logVal E ω) + Xn ω * Real.exp (-sm * logVal E ω) := by
      ext ω
      calc |logVal E ω| * Real.exp (-sm * logVal E ω)
          = (Xp ω + Xn ω) * Real.exp (-sm * logVal E ω) := by
              congr 1; dsimp only [Xp, Xn]; linarith [abs_eq_posPart_add_negPart (logVal E ω)]
        _ = Xp ω * Real.exp (-sm * logVal E ω) + Xn ω * Real.exp (-sm * logVal E ω) := by ring
    rw [heq]; exact hXp_sm_int.add hXn_sm_int
  have habs_lint_lt : ∫⁻ ω, ENNReal.ofReal |logVal E ω| * E ω ^ (-sm) ∂P₁ < ⊤ := by
    have hcongr : ∫⁻ ω, ENNReal.ofReal |logVal E ω| * E ω ^ (-sm) ∂P₁ =
        ∫⁻ ω, ENNReal.ofReal (|logVal E ω| * Real.exp (-sm * logVal E ω)) ∂P₁ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hE_ae] with ω ⟨hpos, hlt⟩
      rw [rpow_neg_eq_ofReal_exp_logVal hpos hlt sm, ENNReal.ofReal_mul (abs_nonneg _)]
    rw [hcongr]
    exact lintegral_ofReal_lt_top_of_integrable habs_sm_int
  have hX_sm_int : Integrable (logVal E) (tiltedLaw P₁ E sm) := by
    rw [tiltedLaw_def, integrable_tilted_iff hZsm_int]
    refine habs_sm_int.mono'
      ((measurable_exp.comp ((measurable_logVal hE).const_mul (-sm))).mul
        (measurable_logVal hE)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  have hm_tend := tendsto_tiltedMean_left_to_endpoint hE hE_ae hsm_pos hsm_coe hsm_fin
    hX_sm_int hseq_pos hseq_lt ⟨sm / 2, half_pos hsm_pos, hseq_ge_half⟩ hseq_tend
  have hm_ge_c : c ≤ (tiltedMean P₁ E sm).toReal :=
    ge_of_tendsto' hm_tend fun n ↦ (hnoroot (seq n) (hseq_pos n) (hseq_lt_smax n)).le
  have hg_tend : Tendsto (fun n : ℕ ↦ g (seq n)) atTop (𝓝 (g sm)) :=
    (hseq_tend.neg.mul_const c).sub hΛ_tend
  have hJ_eq : dualityDual P₁ E c = ENNReal.ofReal (g sm) := by
    rw [dualityDual_def]
    refine le_antisymm ?_ (le_iSup₂_of_le sm ⟨hsm_pos.le, hsm_fin⟩ le_rfl)
    refine iSup₂_le fun s ⟨hs0, hs_fin⟩ ↦ ?_
    have hs_le_sm : s ≤ sm := (ENNReal.ofReal_le_ofReal_iff hsm_pos.le).mp
      (hsm_coe.symm ▸ ofReal_le_dualitySMax hs0 hs_fin)
    rcases hs_le_sm.eq_or_lt with rfl | hs_lt_sm
    · exact le_rfl
    refine ENNReal.ofReal_le_ofReal ?_
    rcases hs0.eq_or_lt with rfl | hs_gt
    · simp only [neg_zero, zero_mul, negLogMGF_zero, EReal.toReal_zero, sub_self]
      exact ge_of_tendsto' hg_tend fun n ↦ hg_nonneg (seq n) (hseq_pos n).le (hseq_lt_smax n)
    · exact ge_of_tendsto hg_tend ((hseq_tend.eventually (Ici_mem_nhds hs_lt_sm)).mono
        fun n hn ↦ hg_mono hs_gt.le hn (hseq_lt_smax n))
  exact ⟨hsmax_lt_top, hsm_fin, habs_lint_lt, hX_sm_int, hm_ge_c, hJ_eq⟩

/-- Step 8 mixing construction: under the boundary regime `0 < s_max < ⊤`, `Λ(s_max) < ∞`,
`log E ∈ L¹(Q_{s_max})`, and `c < m(s_max)`, we have `𝒟(c) ≤ -s_max * c - Λ(s_max)`. -/
private lemma infoProjection_le_dualityDual_of_boundary {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {E : Ω → ℝ≥0∞} (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤)
    {c : ℝ} (hs_pos : 0 < dualitySMax P₁ E) (hs_lt_top : dualitySMax P₁ E < ⊤)
    (hsm_fin : negLogMGF P₁ E (dualitySMax P₁ E).toReal ≠ ⊤)
    (hX_sm_int : Integrable (logVal E) (tiltedLaw P₁ E (dualitySMax P₁ E).toReal))
    (hc_lt : c < (tiltedMean P₁ E (dualitySMax P₁ E).toReal).toReal) :
    infoProjection P₁ E c ≤
      ENNReal.ofReal (-(dualitySMax P₁ E).toReal * c -
        (negLogMGF P₁ E (dualitySMax P₁ E).toReal).toReal) := by
  set sm : ℝ := (dualitySMax P₁ E).toReal
  have hsm_pos : 0 < sm := ENNReal.toReal_pos hs_pos.ne' hs_lt_top.ne
  have hsm_coe : ENNReal.ofReal sm = dualitySMax P₁ E := ENNReal.ofReal_toReal hs_lt_top.ne
  set Qsm : Measure Ω := tiltedLaw P₁ E sm
  have hprobQ : IsProbabilityMeasure Qsm := isProbabilityMeasure_tiltedLaw hE hE_ae hsm_fin
  set mstar : ℝ := ∫ ω, logVal E ω ∂Qsm
  have hmstar_eq : (tiltedMean P₁ E sm).toReal = mstar := by
    rw [tiltedMean_def, extExpectation_eq_coe_integral hX_sm_int, EReal.toReal_coe]
  rw [hmstar_eq] at hc_lt
  have hdiff : 0 < mstar - c := sub_pos.mpr hc_lt
  have hklQ : klDiv Qsm P₁ = ENNReal.ofReal (-sm * mstar - (negLogMGF P₁ E sm).toReal) := by
    rw [klDiv_tiltedLaw_eq hE hE_ae hsm_fin hX_sm_int, hmstar_eq]
  have hklQ_nonneg : 0 ≤ -sm * mstar - (negLogMGF P₁ E sm).toReal :=
    hmstar_eq ▸ neg_mul_tiltedMean_sub_negLogMGF_nonneg hE hE_ae hsm_fin hX_sm_int
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hεR : (0 : ℝ) < (ε : ℝ) := hε
  set δ : ℝ := (ε : ℝ) / (2 * (mstar - c))
  have hδ : 0 < δ := div_pos hεR (by linarith)
  have htop : negLogMGF P₁ E (sm + δ / 2) = ⊤ :=
    negLogMGF_eq_top_of_dualitySMax_lt (by linarith)
      (by rw [← hsm_coe]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  set B : ℝ := (mstar - c) * (sm + δ)
  have hB_pos : 0 < B := mul_pos hdiff (by linarith)
  obtain ⟨M, hM_ge, hPM_pos, htail⟩ := exists_tail_ge_of_negLogMGF_eq_top hE_ae hsm_pos.le hδ htop
    (max (max (2 * |mstar| + 1) (1 - c)) (2 * |mstar| * B / (ε : ℝ) + |mstar| + 1))
  have hM_ge1 : 2 * |mstar| + 1 ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans hM_ge
  have hM_ge2 : 1 - c ≤ M := ((le_max_right _ _).trans (le_max_left _ _)).trans hM_ge
  have hM_ge3 : 2 * |mstar| * B / (ε : ℝ) + |mstar| + 1 ≤ M := (le_max_right _ _).trans hM_ge
  have hden : 0 < mstar + M := by linarith [neg_abs_le mstar]
  have hac_Qsm : Qsm ≪ P₁ := by
    simpa [Qsm, tiltedLaw_def] using tilted_absolutelyContinuous P₁ (fun ω ↦ -sm * logVal E ω)
  have hmix := mix_mem_dualityAdmissibleSet hE hac_Qsm hX_sm_int hc_lt (by linarith) hPM_pos.ne'
  set R : Measure Ω := P₁[|{ω | logVal E ω ≤ -M}]
  have hprobR : IsProbabilityMeasure R := cond_isProbabilityMeasure hPM_pos.ne'
  set θ : ℝ≥0 := ⟨(mstar - c) / (mstar + M), div_nonneg hdiff.le hden.le⟩
  set a : ℝ≥0 := ⟨(c + M) / (mstar + M), div_nonneg (by linarith) hden.le⟩
  have ha_le1 : (a : ℝ≥0∞) ≤ 1 := by
    rw [← ENNReal.coe_one, ENNReal.coe_le_coe]
    exact le_trans (le_add_right le_rfl) hmix.1.le
  have hklR : klDiv R P₁ = ENNReal.ofReal (-Real.log (P₁.real {ω | logVal E ω ≤ -M})) :=
    klDiv_cond_self (measurableSet_le (measurable_logVal hE) measurable_const) hPM_pos.ne'
  have hfrac : M / (mstar + M) - 1 ≤ (ε : ℝ) / (2 * B) := by
    rw [show M / (mstar + M) - 1 = -mstar / (mstar + M) by field_simp [hden.ne']; ring,
      div_le_iff₀ hden]
    have h2 : 2 * |mstar| * B / (ε : ℝ) ≤ mstar + M := by linarith [neg_abs_le mstar]
    have hmul := mul_le_mul_of_nonneg_left h2 (div_nonneg hεR.le (by linarith : (0 : ℝ) ≤ 2 * B))
    have hcancel : (ε : ℝ) / (2 * B) * (2 * |mstar| * B / (ε : ℝ)) = |mstar| := by
      field_simp [hεR.ne', hB_pos.ne']
    linarith [neg_le_abs mstar]
  have hterm2_real : (θ : ℝ) * (-Real.log (P₁.real {ω | logVal E ω ≤ -M})) ≤
      (mstar - c) * sm + (ε : ℝ) := by
    have h1 : (θ : ℝ) * (-Real.log (P₁.real {ω | logVal E ω ≤ -M})) ≤
        (θ : ℝ) * ((sm + δ) * M) := mul_le_mul_of_nonneg_left htail θ.coe_nonneg
    have h2 : (θ : ℝ) * ((sm + δ) * M) = B * (M / (mstar + M)) := by
      change (mstar - c) / (mstar + M) * ((sm + δ) * M) = _; ring
    have h3 : B * (M / (mstar + M)) ≤ B + (ε : ℝ) / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hfrac hB_pos.le
      have hcancel : B * ((ε : ℝ) / (2 * B)) = (ε : ℝ) / 2 := by field_simp [hB_pos.ne']
      linarith
    have h4 : B = (mstar - c) * sm + (ε : ℝ) / 2 := by
      dsimp only [B, δ]; field_simp [hdiff.ne']
    linarith
  have hkl_le : klDiv (a • Qsm + θ • R) P₁ ≤
      ENNReal.ofReal (-sm * c - (negLogMGF P₁ E sm).toReal) + (ε : ℝ≥0∞) := by
    calc klDiv (a • Qsm + θ • R) P₁
        ≤ (a : ℝ≥0∞) * klDiv Qsm P₁ + (θ : ℝ≥0∞) * klDiv R P₁ :=
          TauCeti.klDiv_smul_add_smul_le (μ := Qsm) (ν := R) (ρ := P₁) hmix.1
      _ ≤ 1 * klDiv Qsm P₁ + (θ : ℝ≥0∞) * klDiv R P₁ :=
          add_le_add (mul_le_mul_left ha_le1 _) le_rfl
      _ = ENNReal.ofReal (-sm * mstar - (negLogMGF P₁ E sm).toReal) +
            ENNReal.ofReal ((θ : ℝ) * (-Real.log (P₁.real {ω | logVal E ω ≤ -M}))) := by
          rw [one_mul, hklQ, hklR, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul θ.coe_nonneg]
      _ ≤ ENNReal.ofReal (-sm * mstar - (negLogMGF P₁ E sm).toReal) +
            ENNReal.ofReal ((mstar - c) * sm + (ε : ℝ)) :=
          add_le_add le_rfl (ENNReal.ofReal_le_ofReal hterm2_real)
      _ = ENNReal.ofReal ((-sm * c - (negLogMGF P₁ E sm).toReal) + (ε : ℝ)) := by
          rw [← ENNReal.ofReal_add hklQ_nonneg (by nlinarith)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (-sm * c - (negLogMGF P₁ E sm).toReal) + (ε : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_add_le
  exact (infoProjection_le_klDiv hmix.2).trans hkl_le

/-- Step 9 non-attainment: when `0 < s_max < ⊤`, `Λ(s_max) < ∞`, `log E ∈ L¹(Q_{s_max})`,
`c < m(s_max)`, and `𝒟(c) = -s_max * c - Λ(s_max)`, no `Q ∈ 𝒜_c` attains `𝒟(c)`. -/
private lemma not_attained_of_boundary {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {E : Ω → ℝ≥0∞} (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤)
    {c : ℝ} (hs_pos : 0 < dualitySMax P₁ E) (hs_lt_top : dualitySMax P₁ E < ⊤)
    (hsm_fin : negLogMGF P₁ E (dualitySMax P₁ E).toReal ≠ ⊤)
    (hX_sm_int : Integrable (logVal E) (tiltedLaw P₁ E (dualitySMax P₁ E).toReal))
    (hc_lt : c < (tiltedMean P₁ E (dualitySMax P₁ E).toReal).toReal)
    (hDeq : infoProjection P₁ E c =
      ENNReal.ofReal (-(dualitySMax P₁ E).toReal * c -
        (negLogMGF P₁ E (dualitySMax P₁ E).toReal).toReal)) :
    ∀ Q ∈ dualityAdmissibleSet P₁ E c, klDiv Q P₁ ≠ infoProjection P₁ E c := by
  intro Q hQ hQmin
  set sm : ℝ := (dualitySMax P₁ E).toReal
  have hsm_pos : 0 < sm := ENNReal.toReal_pos hs_pos.ne' hs_lt_top.ne
  obtain ⟨hprobQ, _, _, _⟩ := mem_dualityAdmissibleSet_iff.mp hQ
  have hprobT : IsProbabilityMeasure (tiltedLaw P₁ E sm) :=
    isProbabilityMeasure_tiltedLaw hE hE_ae hsm_fin
  have hkl_fin : klDiv Q P₁ ≠ ⊤ := hQmin ▸ hDeq ▸ ENNReal.ofReal_ne_top
  obtain ⟨hXQ, hmeanQ⟩ := integrable_logVal_of_mem_admissible_of_klDiv_ne_top hE hE_ae hQ
    hsm_pos hsm_fin hkl_fin
  have hexpP := (negLogMGF_ne_top_iff_integrable_exp hE hE_ae sm).mp hsm_fin
  have hgap := TauCeti.Probability.klDiv_eq_klDiv_tilted_add_ereal
    (μ := P₁) (ν := Q) hexpP (hXQ.const_mul (-sm))
  have htilde : P₁.tilted (fun x ↦ -sm * logVal E x) = tiltedLaw P₁ E sm := by rw [tiltedLaw_def]
  rw [htilde, integral_const_mul, ← EReal.toReal_coe (Real.log _),
    ← negLogMGF_eq_coe_log_integral hE hE_ae hsm_fin] at hgap
  have hsm_nn := neg_mul_tiltedMean_sub_negLogMGF_nonneg hE hE_ae hsm_fin hX_sm_int
  have hkl_nonneg : 0 ≤ -sm * c - (negLogMGF P₁ E sm).toReal := by nlinarith
  have hkl_coe : (klDiv Q P₁ : EReal) = ((-sm * c - (negLogMGF P₁ E sm).toReal : ℝ) : EReal) := by
    rw [hQmin, hDeq, EReal.coe_ennreal_ofReal, max_eq_left hkl_nonneg]
  rw [hkl_coe] at hgap
  have h1 : ((-sm * c - (negLogMGF P₁ E sm).toReal : ℝ) : EReal) ≤
      ((-sm * ∫ ω, logVal E ω ∂Q - (negLogMGF P₁ E sm).toReal : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr (by nlinarith)
  have h2 : ((-sm * ∫ ω, logVal E ω ∂Q - (negLogMGF P₁ E sm).toReal : ℝ) : EReal) ≤
      (klDiv Q (tiltedLaw P₁ E sm) : EReal) +
        ((-sm * ∫ ω, logVal E ω ∂Q - (negLogMGF P₁ E sm).toReal : ℝ) : EReal) :=
    (zero_add _).symm.trans_le (add_le_add (EReal.coe_ennreal_nonneg _) le_rfl)
  have hklT_fin : klDiv Q (tiltedLaw P₁ E sm) ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.coe_ennreal_top, EReal.top_add_coe] at hgap
    exact EReal.coe_ne_top _ hgap
  have hklT_real : (klDiv Q (tiltedLaw P₁ E sm) : EReal) =
      ((klDiv Q (tiltedLaw P₁ E sm)).toReal : EReal) :=
    (EReal.coe_ennreal_toReal hklT_fin).symm
  rw [hklT_real, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hgap
  have hklT0 : (klDiv Q (tiltedLaw P₁ E sm)).toReal = 0 := by
    have hnn : 0 ≤ (klDiv Q (tiltedLaw P₁ E sm)).toReal := ENNReal.toReal_nonneg
    nlinarith
  have hQeq : Q = tiltedLaw P₁ E sm := klDiv_eq_zero_iff.mp
    ((ENNReal.toReal_eq_zero_iff _).mp hklT0 |>.resolve_right hklT_fin)
  subst hQeq
  rw [tiltedMean_def, extExpectation_eq_coe_integral hX_sm_int, EReal.toReal_coe] at hc_lt
  linarith

/-- **Duality, part (e)** (`prp:duality`(e), Steps 7–9, `eq:duality-attained`): if `x₀ < c < μ`
and `s_max > 0`, then `0 < 𝒥(c) = 𝒟(c)`, and the infimum defining `𝒟(c)` is attained if and only
if `m(s*) = c` for some `s* ≥ 0` with `Λ(s*) < ∞`, in which case `Q_{s*}` is the unique minimizer
and `𝒟(c) = KL(Q_{s*} ‖ P₁) = -s* c - Λ(s*)`. -/
theorem duality_of_mem_Ioo_sMax_pos {P₁ : Measure Ω} [IsProbabilityMeasure P₁] {E : Ω → ℝ≥0∞}
    (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤)
    (hX_neg : ∫⁻ ω, ENNReal.ofReal (-logVal E ω) ∂P₁ < ⊤) {c : ℝ}
    (hc_gt : essInfLog P₁ E < (c : EReal))
    (hc_lt : (c : EReal) < extExpectation P₁ (logVal E))
    (hs_pos : 0 < dualitySMax P₁ E) :
    0 < dualityDual P₁ E c ∧
      dualityDual P₁ E c = infoProjection P₁ E c ∧
      ((∃ Q ∈ dualityAdmissibleSet P₁ E c, klDiv Q P₁ = infoProjection P₁ E c) ↔
        ∃ sstar : ℝ, 0 ≤ sstar ∧ negLogMGF P₁ E sstar ≠ ⊤ ∧
          tiltedMean P₁ E sstar = (c : EReal)) ∧
      (∀ sstar : ℝ, 0 ≤ sstar → negLogMGF P₁ E sstar ≠ ⊤ →
        tiltedMean P₁ E sstar = (c : EReal) →
          tiltedLaw P₁ E sstar ∈ dualityAdmissibleSet P₁ E c ∧
          infoProjection P₁ E c = klDiv (tiltedLaw P₁ E sstar) P₁ ∧
          klDiv (tiltedLaw P₁ E sstar) P₁ =
            ENNReal.ofReal (-sstar * c - (negLogMGF P₁ E sstar).toReal) ∧
          ∀ Q ∈ dualityAdmissibleSet P₁ E c,
            klDiv Q P₁ = infoProjection P₁ E c → Q = tiltedLaw P₁ E sstar) := by
  have hJ_pos := dualityDual_pos_of_lt_mean_of_sMax_pos hE hE_ae hX_neg hc_lt hs_pos
  have huniq : ∀ sstar : ℝ, 0 ≤ sstar → negLogMGF P₁ E sstar ≠ ⊤ →
      tiltedMean P₁ E sstar = (c : EReal) →
        tiltedLaw P₁ E sstar ∈ dualityAdmissibleSet P₁ E c ∧
        infoProjection P₁ E c = klDiv (tiltedLaw P₁ E sstar) P₁ ∧
        klDiv (tiltedLaw P₁ E sstar) P₁ =
          ENNReal.ofReal (-sstar * c - (negLogMGF P₁ E sstar).toReal) ∧
        ∀ Q ∈ dualityAdmissibleSet P₁ E c,
          klDiv Q P₁ = infoProjection P₁ E c → Q = tiltedLaw P₁ E sstar := fun s hs0 hs hm ↦ by
    obtain ⟨hmem, _, hDeq, hkl, hu⟩ := duality_of_tiltedMean_eq hE hE_ae hX_neg hs0 hs hm
    exact ⟨hmem, hDeq, hkl, hu⟩
  by_cases hroot : ∃ s : ℝ, 0 < s ∧ ENNReal.ofReal s < dualitySMax P₁ E ∧
      (tiltedMean P₁ E s).toReal ≤ c
  · obtain ⟨s₂, hs₂_pos, hs₂_lt, hs₂_le⟩ := hroot
    obtain ⟨sstar, hsstar_pos, _, hsstar_fin, hsstar_mean⟩ :=
      exists_interior_tiltedMean_eq hE hE_ae hX_neg hs_pos hc_lt hs₂_pos hs₂_lt hs₂_le
    obtain ⟨hmem, hJeqD, hDeqK, _, _⟩ :=
      duality_of_tiltedMean_eq hE hE_ae hX_neg hsstar_pos.le hsstar_fin hsstar_mean
    refine ⟨hJ_pos, hJeqD, ⟨fun _ ↦ ⟨sstar, hsstar_pos.le, hsstar_fin, hsstar_mean⟩,
      fun _ ↦ ⟨tiltedLaw P₁ E sstar, hmem, hDeqK.symm⟩⟩, huniq⟩
  · push Not at hroot
    obtain ⟨hs_lt_top, hsm_fin, _, hX_sm_int, hm_ge, hJ_eq⟩ :=
      no_interior_root_properties hE hE_ae hc_gt hs_pos hroot
    set sm : ℝ := (dualitySMax P₁ E).toReal
    have hsm_pos : 0 < sm := ENNReal.toReal_pos hs_pos.ne' hs_lt_top.ne
    rcases hm_ge.eq_or_lt with hEq | hLt
    · have hmean_eq : tiltedMean P₁ E sm = (c : EReal) := by
        rw [tiltedMean_def, extExpectation_eq_coe_integral hX_sm_int] at hEq ⊢
        rw [EReal.toReal_coe] at hEq
        exact congrArg ((↑) : ℝ → EReal) hEq.symm
      obtain ⟨hmem, hJeqD, hDeqK, _, _⟩ :=
        duality_of_tiltedMean_eq hE hE_ae hX_neg hsm_pos.le hsm_fin hmean_eq
      refine ⟨hJ_pos, hJeqD, ⟨fun _ ↦ ⟨sm, hsm_pos.le, hsm_fin, hmean_eq⟩,
        fun _ ↦ ⟨tiltedLaw P₁ E sm, hmem, hDeqK.symm⟩⟩, huniq⟩
    · have hD_le := infoProjection_le_dualityDual_of_boundary hE hE_ae hs_pos hs_lt_top
        hsm_fin hX_sm_int hLt
      have hJeqD : dualityDual P₁ E c = infoProjection P₁ E c :=
        le_antisymm (dualityDual_le_infoProjection hE hE_ae c) (hD_le.trans_eq hJ_eq.symm)
      have hnoatt := not_attained_of_boundary hE hE_ae hs_pos hs_lt_top hsm_fin hX_sm_int hLt
        (hJeqD.symm.trans hJ_eq)
      refine ⟨hJ_pos, hJeqD, ?_, huniq⟩
      refine ⟨fun ⟨Q, hQ, hQmin⟩ ↦ absurd hQmin (hnoatt Q hQ), fun ⟨s, hs0, hs_fin, hs_mean⟩ ↦ ?_⟩
      obtain ⟨hmem, _, hDeqK, _, _⟩ := duality_of_tiltedMean_eq hE hE_ae hX_neg hs0 hs_fin hs_mean
      exact ⟨tiltedLaw P₁ E s, hmem, hDeqK.symm⟩

/-- **Global variational duality** (`prp:duality`, `eq:duality`): `𝒥(c) = 𝒟(c)` holds for every
`c : ℝ`. -/
theorem duality_eq {P₁ : Measure Ω} [IsProbabilityMeasure P₁] {E : Ω → ℝ≥0∞}
    (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤)
    (hX_neg : ∫⁻ ω, ENNReal.ofReal (-logVal E ω) ∂P₁ < ⊤) (c : ℝ) :
    dualityDual P₁ E c = infoProjection P₁ E c := by
  by_cases hle : extExpectation P₁ (logVal E) ≤ (c : EReal)
  · obtain ⟨_, hJ0, hD0, _, _⟩ := duality_of_le_mean hE hE_ae hX_neg hle
    exact hJ0.trans hD0.symm
  have hc_lt : (c : EReal) < extExpectation P₁ (logVal E) := lt_of_not_ge hle
  rcases lt_trichotomy (c : EReal) (essInfLog P₁ E) with hlt | heq | hgt
  · obtain ⟨_, hJ, hD⟩ := duality_of_lt_essInfLog hE hE_ae hlt
    exact hJ.trans hD.symm
  · obtain ⟨hJ, hD, _, _⟩ := duality_of_eq_essInfLog hE hE_ae heq.symm
    exact hJ.trans hD.symm
  · rcases eq_zero_or_pos (dualitySMax P₁ E) with hs0 | hs_pos
    · obtain ⟨hJ0, hD0, _⟩ := duality_of_sMax_eq_zero hE hE_ae hX_neg hc_lt hs0
      exact hJ0.trans hD0.symm
    · exact (duality_of_mem_Ioo_sMax_pos hE hE_ae hX_neg hgt hc_lt hs_pos).2.1

end PositiveMaxTilt

/-! ### Steepness, non-steepness characterization, and discrete boundary example (`rem:steep`) -/

section Steepness

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Essential smoothness / steepness criterion** (`rem:steep`): if `s_max > 0` and either
`s_max = ∞`, `Λ(s_max) = ∞`, or `E_{P₁}[|log E| E^{-s_max}] = ∞`, then the tilt equation
`m(s*) = c` has an interior solution `s* ∈ (0, s_max)` for every `c ∈ (x₀, μ)`. -/
theorem steep_tilt_solvable {P₁ : Measure Ω} [IsProbabilityMeasure P₁] {E : Ω → ℝ≥0∞}
    (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤)
    (hX_neg : ∫⁻ ω, ENNReal.ofReal (-logVal E ω) ∂P₁ < ⊤)
    (hs_pos : 0 < dualitySMax P₁ E)
    (hsteep : dualitySMax P₁ E = ⊤ ∨
      negLogMGF P₁ E (dualitySMax P₁ E).toReal = ⊤ ∨
      ∫⁻ ω, ENNReal.ofReal |logVal E ω| * E ω ^ (-(dualitySMax P₁ E).toReal) ∂P₁ = ⊤) :
    ∀ c : ℝ, essInfLog P₁ E < (c : EReal) → (c : EReal) < extExpectation P₁ (logVal E) →
      ∃ sstar : ℝ, 0 < sstar ∧ ENNReal.ofReal sstar < dualitySMax P₁ E ∧
        negLogMGF P₁ E sstar ≠ ⊤ ∧ tiltedMean P₁ E sstar = (c : EReal) := by
  intro c hc_gt hc_lt
  by_cases hroot : ∃ s : ℝ, 0 < s ∧ ENNReal.ofReal s < dualitySMax P₁ E ∧
      (tiltedMean P₁ E s).toReal ≤ c
  · obtain ⟨s₂, hs₂_pos, hs₂_lt, hs₂_le⟩ := hroot
    exact exists_interior_tiltedMean_eq hE hE_ae hX_neg hs_pos hc_lt hs₂_pos hs₂_lt hs₂_le
  · push Not at hroot
    obtain ⟨hs_lt_top, hsm_fin, habs_lt, _, _, _⟩ :=
      no_interior_root_properties hE hE_ae hc_gt hs_pos hroot
    rcases hsteep with h1 | h2 | h3
    · exact absurd h1 hs_lt_top.ne
    · exact absurd h2 hsm_fin
    · exact absurd h3 habs_lt.ne

/-- Finiteness of `∫⁻ |log E| E^{-s} dP₁` automatically implies `Λ(s) < ∞` and `log E ∈ L¹(Q_s)`
for any `s ≥ 0`. -/
private lemma negLogMGF_ne_top_and_integrable_of_abs_lintegral_lt_top {P₁ : Measure Ω}
    [IsProbabilityMeasure P₁] {E : Ω → ℝ≥0∞} (hE : Measurable E)
    (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤) {s : ℝ} (hs0 : 0 ≤ s)
    (habs : ∫⁻ ω, ENNReal.ofReal |logVal E ω| * E ω ^ (-s) ∂P₁ < ⊤) :
    negLogMGF P₁ E s ≠ ⊤ ∧ Integrable (logVal E) (tiltedLaw P₁ E s) := by
  have habs_exp : ∫⁻ ω, ENNReal.ofReal (|logVal E ω| * Real.exp (-s * logVal E ω)) ∂P₁ < ⊤ := by
    have hcongr : ∫⁻ ω, ENNReal.ofReal |logVal E ω| * E ω ^ (-s) ∂P₁ =
        ∫⁻ ω, ENNReal.ofReal (|logVal E ω| * Real.exp (-s * logVal E ω)) ∂P₁ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hE_ae] with ω ⟨hpos, hlt⟩
      rw [rpow_neg_eq_ofReal_exp_logVal hpos hlt s, ENNReal.ofReal_mul (abs_nonneg _)]
    rwa [← hcongr]
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (-s * logVal E ω)) ≤
      ENNReal.ofReal (|logVal E ω| * Real.exp (-s * logVal E ω)) +
        ENNReal.ofReal (Real.exp s) := fun ω ↦ by
    rw [← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases h1 : 1 ≤ |logVal E ω|
    · have : Real.exp (-s * logVal E ω) ≤ |logVal E ω| * Real.exp (-s * logVal E ω) :=
        le_mul_of_one_le_left (Real.exp_pos _).le h1
      linarith [Real.exp_pos s]
    · push Not at h1
      have hge : -1 ≤ logVal E ω := (abs_lt.mp h1).1.le
      have : Real.exp (-s * logVal E ω) ≤ Real.exp s := Real.exp_le_exp.mpr (by nlinarith)
      linarith [mul_nonneg (abs_nonneg (logVal E ω)) (Real.exp_pos (-s * logVal E ω)).le]
  have habs_meas : Measurable (fun ω ↦ |logVal E ω|) :=
    continuous_abs.measurable.comp (measurable_logVal hE)
  have hfin : negLogMGF P₁ E s ≠ ⊤ := by
    rw [negLogMGF_def, ne_eq, ENNReal.log_eq_top_iff, lintegral_rpow_neg_eq_lintegral_exp hE_ae]
    have hm : Measurable (fun ω ↦ ENNReal.ofReal (|logVal E ω| * Real.exp (-s * logVal E ω))) :=
      ENNReal.measurable_ofReal.comp
        (habs_meas.mul (measurable_exp.comp ((measurable_logVal hE).const_mul (-s))))
    have hlt := (lintegral_mono hpt).trans_lt <| by
      rw [lintegral_add_left hm]; exact ENNReal.add_lt_top.mpr ⟨habs_exp, by simp⟩
    exact hlt.ne
  have hexpP := (negLogMGF_ne_top_iff_integrable_exp hE hE_ae s).mp hfin
  have habs_int : Integrable (fun ω ↦ |logVal E ω| * Real.exp (-s * logVal E ω)) P₁ :=
    (lintegral_ofReal_ne_top_iff_integrable
      (habs_meas.mul
        (measurable_exp.comp ((measurable_logVal hE).const_mul (-s)))).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)).mp habs_exp.ne
  have hX_int : Integrable (logVal E) (tiltedLaw P₁ E s) := by
    rw [tiltedLaw_def, integrable_tilted_iff hexpP]
    refine habs_int.mono'
      ((measurable_exp.comp ((measurable_logVal hE).const_mul (-s))).mul
        (measurable_logVal hE)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact ⟨hfin, hX_int⟩

/-- **Non-steepness characterization** (`rem:steep`, `eq:nonsteep`): when `s_max > 0`, the tilt
equation fails to have a solution for some `c ∈ (x₀, μ)` if and only if `s_max < ∞` and
`E_{P₁}[|log E| E^{-s_max}] < ∞`. -/
theorem nonsteep_iff {P₁ : Measure Ω} [IsProbabilityMeasure P₁] {E : Ω → ℝ≥0∞}
    (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤)
    (hX_neg : ∫⁻ ω, ENNReal.ofReal (-logVal E ω) ∂P₁ < ⊤)
    (hs_pos : 0 < dualitySMax P₁ E) :
    (∃ c : ℝ, essInfLog P₁ E < (c : EReal) ∧ (c : EReal) < extExpectation P₁ (logVal E) ∧
      ¬ ∃ sstar : ℝ, 0 ≤ sstar ∧ negLogMGF P₁ E sstar ≠ ⊤ ∧
        tiltedMean P₁ E sstar = (c : EReal)) ↔
      dualitySMax P₁ E < ⊤ ∧
        ∫⁻ ω, ENNReal.ofReal |logVal E ω| * E ω ^ (-(dualitySMax P₁ E).toReal) ∂P₁ < ⊤ := by
  constructor
  · rintro ⟨c, hc_gt, hc_lt, hno⟩
    by_contra hsteep
    have hor : dualitySMax P₁ E = ⊤ ∨
        negLogMGF P₁ E (dualitySMax P₁ E).toReal = ⊤ ∨
        ∫⁻ ω, ENNReal.ofReal |logVal E ω| * E ω ^ (-(dualitySMax P₁ E).toReal) ∂P₁ = ⊤ := by
      by_cases h1 : dualitySMax P₁ E = ⊤
      · exact Or.inl h1
      · refine Or.inr (Or.inr ?_)
        by_contra h2
        exact hsteep ⟨lt_top_iff_ne_top.mpr h1, lt_top_iff_ne_top.mpr h2⟩
    obtain ⟨sstar, hs_pos', _, hs_fin, hs_mean⟩ :=
      steep_tilt_solvable hE hE_ae hX_neg hs_pos hor c hc_gt hc_lt
    exact hno ⟨sstar, hs_pos'.le, hs_fin, hs_mean⟩
  · rintro ⟨hs_lt_top, habs_lt⟩
    set sm : ℝ := (dualitySMax P₁ E).toReal
    have hsm_pos : 0 < sm := ENNReal.toReal_pos hs_pos.ne' hs_lt_top.ne
    have hsm_coe : ENNReal.ofReal sm = dualitySMax P₁ E := ENNReal.ofReal_toReal hs_lt_top.ne
    obtain ⟨hsm_fin, hX_sm_int⟩ :=
      negLogMGF_ne_top_and_integrable_of_abs_lintegral_lt_top hE hE_ae hsm_pos.le habs_lt
    have hx₀_bot : essInfLog P₁ E = ⊥ :=
      essInfLog_eq_bot_of_dualitySMax_lt_top hE hE_ae hs_lt_top
    set mstar : ℝ := (tiltedMean P₁ E sm).toReal
    have hmstar_eq : tiltedMean P₁ E sm = (mstar : EReal) := by
      dsimp only [mstar]
      rw [tiltedMean_def, extExpectation_eq_coe_integral hX_sm_int, EReal.toReal_coe]
    have hm_le_int : ∀ s : ℝ, 0 < s → ENNReal.ofReal s < dualitySMax P₁ E →
        mstar ≤ (tiltedMean P₁ E s).toReal := fun s hs0 hs_lt ↦ by
      have hs_lt_sm : s < sm :=
        (ENNReal.ofReal_lt_ofReal_iff hsm_pos).mp (hsm_coe.symm ▸ hs_lt)
      let seq : ℕ → ℝ := fun n ↦ s + (sm - s) * ((n : ℝ) / ((n : ℝ) + 1))
      have hseq_gt : ∀ n, s ≤ seq n := fun n ↦ by
        dsimp only [seq]; nlinarith [div_nonneg (Nat.cast_nonneg (α := ℝ) n)
          (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      have hseq_lt : ∀ n, seq n < sm := fun n ↦ by
        dsimp only [seq]
        have hlt1 : (n : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        nlinarith
      have hseq_tend : Tendsto seq atTop (𝓝 sm) := by
        have h1 := tendsto_aff_div_add_one s (sm - s)
        have hsub : s + (sm - s) = sm := by ring
        rwa [hsub] at h1
      have hm_tend_sm := tendsto_tiltedMean_left_to_endpoint hE hE_ae hsm_pos hsm_coe hsm_fin
        hX_sm_int (fun n ↦ hs0.trans_le (hseq_gt n)) hseq_lt ⟨s, hs0, hseq_gt⟩ hseq_tend
      refine le_of_tendsto' hm_tend_sm fun n ↦ ?_
      have hlt_n : ENNReal.ofReal (seq n) < dualitySMax P₁ E := by
        rw [← hsm_coe]; exact (ENNReal.ofReal_lt_ofReal_iff hsm_pos).mpr (hseq_lt n)
      exact antitoneOn_tiltedMean_toReal hE hE_ae ⟨hs0, hs_lt⟩
        ⟨hs0.trans_le (hseq_gt n), hlt_n⟩ (hseq_gt n)
    have hm_le_mu : (mstar : EReal) ≤ extExpectation P₁ (logVal E) := by
      refine ge_of_tendsto (tendsto_tiltedMean_zero_right hE hE_ae hX_neg hs_pos) ?_
      filter_upwards [Ioo_mem_nhdsGT hsm_pos] with s ⟨hs0, hs_lt⟩
      have hs_lt' : ENNReal.ofReal s < dualitySMax P₁ E := by
        rw [← hsm_coe]; exact (ENNReal.ofReal_lt_ofReal_iff hsm_pos).mpr hs_lt
      have hXi := integrable_logVal_tiltedLaw_of_interior hE hE_ae hs0 hs_lt'
      have hle := hm_le_int s hs0 hs_lt'
      rw [tiltedMean_def, extExpectation_eq_coe_integral hXi, EReal.toReal_coe] at hle
      rw [tiltedMean_def, extExpectation_eq_coe_integral hXi, EReal.coe_le_coe_iff]
      exact hle
    set c : ℝ := mstar - 1
    have hc_gt : essInfLog P₁ E < (c : EReal) := hx₀_bot ▸ EReal.bot_lt_coe c
    have hc_lt : (c : EReal) < extExpectation P₁ (logVal E) :=
      (EReal.coe_lt_coe_iff.mpr (by linarith : c < mstar)).trans_le hm_le_mu
    refine ⟨c, hc_gt, hc_lt, ?_⟩
    rintro ⟨s, hs0, hs_fin, hs_mean⟩
    have hs_le_sm : s ≤ sm := (ENNReal.ofReal_le_ofReal_iff hsm_pos.le).mp
      (hsm_coe.symm ▸ ofReal_le_dualitySMax hs0 hs_fin)
    rcases hs0.eq_or_lt with rfl | hs_gt
    · rw [tiltedMean_zero] at hs_mean
      exact hc_lt.ne' hs_mean
    · rcases hs_le_sm.eq_or_lt with rfl | hs_lt_sm
      · rw [hmstar_eq, EReal.coe_eq_coe_iff] at hs_mean; linarith
      · have hno_int : ∀ t : ℝ, 0 < t → ENNReal.ofReal t < dualitySMax P₁ E →
            c < (tiltedMean P₁ E t).toReal := fun t ht0 ht_lt ↦ by
          have := hm_le_int t ht0 ht_lt; linarith
        have hJ := (no_interior_root_properties hE hE_ae hc_gt hs_pos hno_int).2.2.2.2.2
        have hDeq_c : infoProjection P₁ E c =
            ENNReal.ofReal (-sm * c - (negLogMGF P₁ E sm).toReal) :=
          (duality_eq hE hE_ae hX_neg c).symm.trans hJ
        have hnoatt := not_attained_of_boundary hE hE_ae hs_pos hs_lt_top hsm_fin hX_sm_int
          (by linarith) hDeq_c
        obtain ⟨hmem, _, hDeqK, _, _⟩ := duality_of_tiltedMean_eq hE hE_ae hX_neg hs0 hs_fin hs_mean
        exact hnoatt (tiltedLaw P₁ E s) hmem hDeqK.symm

/-- **Non-attainment below the extreme tilted mean** (`rem:steep`, `eq:nonsteep`): whenever
`0 < s_max < ∞` and `E_{P₁}[|log E| E^{-s_max}] < ∞`, the extreme tilted law `Q_{s_max}` has
finite mean `m(s_max) ∈ ℝ` and for every `c < m(s_max)`, `𝒥(c) = 𝒟(c)` holds without attainment.
-/
theorem nonsteep_not_attained_of_lt_tiltedMean {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {E : Ω → ℝ≥0∞} (hE : Measurable E) (hE_ae : ∀ᵐ ω ∂P₁, 0 < E ω ∧ E ω < ⊤)
    (hX_neg : ∫⁻ ω, ENNReal.ofReal (-logVal E ω) ∂P₁ < ⊤)
    (hs_pos : 0 < dualitySMax P₁ E) (hs_lt_top : dualitySMax P₁ E < ⊤)
    (habs : ∫⁻ ω, ENNReal.ofReal |logVal E ω| * E ω ^ (-(dualitySMax P₁ E).toReal) ∂P₁ < ⊤)
    {c : ℝ} (hc_lt : c < (tiltedMean P₁ E (dualitySMax P₁ E).toReal).toReal) :
    negLogMGF P₁ E (dualitySMax P₁ E).toReal ≠ ⊤ ∧
      Integrable (logVal E) (tiltedLaw P₁ E (dualitySMax P₁ E).toReal) ∧
      dualityDual P₁ E c = infoProjection P₁ E c ∧
      ∀ Q ∈ dualityAdmissibleSet P₁ E c, klDiv Q P₁ ≠ infoProjection P₁ E c := by
  set sm : ℝ := (dualitySMax P₁ E).toReal
  have hsm_pos : 0 < sm := ENNReal.toReal_pos hs_pos.ne' hs_lt_top.ne
  obtain ⟨hsm_fin, hX_sm_int⟩ :=
    negLogMGF_ne_top_and_integrable_of_abs_lintegral_lt_top hE hE_ae hsm_pos.le habs
  have hJeqD := duality_eq hE hE_ae hX_neg c
  have hD_le := infoProjection_le_dualityDual_of_boundary hE hE_ae hs_pos hs_lt_top
    hsm_fin hX_sm_int hc_lt
  have hJ_ge : ENNReal.ofReal (-sm * c - (negLogMGF P₁ E sm).toReal) ≤ dualityDual P₁ E c := by
    rw [dualityDual_def]; exact le_iSup₂_of_le sm ⟨hsm_pos.le, hsm_fin⟩ le_rfl
  have hDeq : infoProjection P₁ E c = ENNReal.ofReal (-sm * c - (negLogMGF P₁ E sm).toReal) :=
    le_antisymm hD_le (hJ_ge.trans_eq hJeqD)
  exact ⟨hsm_fin, hX_sm_int, hJeqD,
    not_attained_of_boundary hE hE_ae hs_pos hs_lt_top hsm_fin hX_sm_int hc_lt hDeq⟩

end Steepness

/-! ### Discrete boundary example (`rem:steep`: `P₁(log E = -k) ∝ e^{-k} k^{-2}`) -/

section SteepBoundaryExample

/-- Unnormalized discrete weights `w(k) = e^{-(k+1)} / (k+1)^2` for `k : ℕ` (`rem:steep`). -/
noncomputable def steepBoundaryWeight (k : ℕ) : ℝ :=
  Real.exp (-((k : ℝ) + 1)) / ((k : ℝ) + 1) ^ 2

/-- Definitional unfolding of `steepBoundaryWeight`. -/
theorem steepBoundaryWeight_def (k : ℕ) :
    steepBoundaryWeight k = Real.exp (-((k : ℝ) + 1)) / ((k : ℝ) + 1) ^ 2 := by
  rfl

/-- Normalizing constant `Z = ∑_{k=0}^∞ e^{-(k+1)} / (k+1)^2` (`rem:steep`). -/
noncomputable def steepBoundaryNorm : ℝ :=
  ∑' k : ℕ, steepBoundaryWeight k

/-- Definitional unfolding of `steepBoundaryNorm`. -/
theorem steepBoundaryNorm_def :
    steepBoundaryNorm = ∑' k : ℕ, steepBoundaryWeight k := by
  rfl

/-- Discrete probability law on `ℕ` with `P₁({k}) = Z⁻¹ e^{-(k+1)} (k+1)^{-2}` (`rem:steep`). -/
noncomputable def steepBoundaryMeasure : Measure ℕ :=
  Measure.count.withDensity fun k ↦ ENNReal.ofReal (steepBoundaryWeight k / steepBoundaryNorm)

/-- Definitional unfolding of `steepBoundaryMeasure`. -/
theorem steepBoundaryMeasure_def :
    steepBoundaryMeasure =
      Measure.count.withDensity
        fun k ↦ ENNReal.ofReal (steepBoundaryWeight k / steepBoundaryNorm) := by
  rfl

/-- Positive random variable `E(k) = e^{-(k+1)}` on `ℕ` with `log E(k) = -(k+1)` (`rem:steep`). -/
noncomputable def steepBoundaryE (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-((k : ℝ) + 1)))

/-- Definitional unfolding of `steepBoundaryE`. -/
theorem steepBoundaryE_def (k : ℕ) :
    steepBoundaryE k = ENNReal.ofReal (Real.exp (-((k : ℝ) + 1))) := by
  rfl

private lemma summable_inv_add_one_sq : Summable (fun k : ℕ ↦ (((k : ℝ) + 1) ^ 2)⁻¹) := by
  have h := (Real.summable_nat_pow_inv (p := 2)).mpr (by decide : 1 < 2)
  simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h

private lemma lintegral_steepBoundary_mul (f : ℕ → ℝ≥0∞) :
    ∫⁻ k, f k ∂steepBoundaryMeasure =
      ∑' k : ℕ, ENNReal.ofReal (steepBoundaryWeight k / steepBoundaryNorm) * f k := by
  rw [steepBoundaryMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ Measurable.of_discrete Measurable.of_discrete,
    lintegral_count]
  rfl

private lemma steepBoundaryWeight_pos (k : ℕ) : 0 < steepBoundaryWeight k := by
  rw [steepBoundaryWeight_def]; positivity

private lemma summable_steepBoundaryWeight : Summable steepBoundaryWeight := by
  refine Summable.of_nonneg_of_le (fun k ↦ (steepBoundaryWeight_pos k).le) (fun k ↦ ?_)
    summable_inv_add_one_sq
  rw [steepBoundaryWeight_def, div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity)
    (Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]))

private lemma steepBoundaryNorm_pos : 0 < steepBoundaryNorm := by
  rw [steepBoundaryNorm_def]
  exact (steepBoundaryWeight_pos 0).trans_le
    (summable_steepBoundaryWeight.le_tsum 0 fun k _ ↦ (steepBoundaryWeight_pos k).le)

/-- `steepBoundaryMeasure` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_steepBoundaryMeasure :
    IsProbabilityMeasure steepBoundaryMeasure := by
  refine ⟨?_⟩
  rw [steepBoundaryMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_count]
  have hsum : Summable (fun k : ℕ ↦ steepBoundaryWeight k / steepBoundaryNorm) :=
    summable_steepBoundaryWeight.div_const steepBoundaryNorm
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun k ↦ div_nonneg (steepBoundaryWeight_pos k).le steepBoundaryNorm_pos.le) hsum,
    tsum_div_const, ← steepBoundaryNorm_def, div_self steepBoundaryNorm_pos.ne', ENNReal.ofReal_one]

private lemma logVal_steepBoundaryE (k : ℕ) :
    logVal steepBoundaryE k = -((k : ℝ) + 1) := by
  rw [logVal_def, steepBoundaryE_def, ENNReal.log_ofReal_of_pos (Real.exp_pos _),
    Real.log_exp, EReal.toReal_coe]

private lemma steepBoundaryE_ae :
    ∀ᵐ k ∂steepBoundaryMeasure, 0 < steepBoundaryE k ∧ steepBoundaryE k < ⊤ :=
  ae_of_all _ fun k ↦ by
    rw [steepBoundaryE_def]; exact ⟨ENNReal.ofReal_pos.mpr (Real.exp_pos _), ENNReal.ofReal_lt_top⟩

private lemma lintegral_steepBoundary_rpow (s : ℝ) :
    ∫⁻ k, steepBoundaryE k ^ (-s) ∂steepBoundaryMeasure =
      ∑' k : ℕ, ENNReal.ofReal
        (Real.exp ((s - 1) * ((k : ℝ) + 1)) / (steepBoundaryNorm * ((k : ℝ) + 1) ^ 2)) := by
  rw [lintegral_rpow_neg_eq_lintegral_exp steepBoundaryE_ae, lintegral_steepBoundary_mul]
  refine tsum_congr fun k ↦ ?_
  have hZ := steepBoundaryNorm_pos.ne'
  have hk : ((k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  simp only [logVal_steepBoundaryE, steepBoundaryWeight_def]
  rw [← ENNReal.ofReal_mul (div_nonneg (div_nonneg (Real.exp_pos _).le (by positivity))
    steepBoundaryNorm_pos.le)]
  congr 1
  have hexp : Real.exp (-((k : ℝ) + 1)) * Real.exp (-s * -((k : ℝ) + 1)) =
      Real.exp ((s - 1) * ((k : ℝ) + 1)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-((k : ℝ) + 1)) / ((k : ℝ) + 1) ^ 2 / steepBoundaryNorm *
        Real.exp (-s * -((k : ℝ) + 1))
      = (Real.exp (-((k : ℝ) + 1)) * Real.exp (-s * -((k : ℝ) + 1))) /
          (steepBoundaryNorm * ((k : ℝ) + 1) ^ 2) := by field_simp [hZ, hk]
    _ = Real.exp ((s - 1) * ((k : ℝ) + 1)) / (steepBoundaryNorm * ((k : ℝ) + 1) ^ 2) := by
        rw [hexp]

/-- In the `rem:steep` boundary example, `Λ(1) < ∞`. -/
theorem steepBoundary_negLogMGF_one_ne_top :
    negLogMGF steepBoundaryMeasure steepBoundaryE 1 ≠ ⊤ := by
  rw [negLogMGF_def, ne_eq, ENNReal.log_eq_top_iff, lintegral_steepBoundary_rpow]
  have hZ := steepBoundaryNorm_pos
  have hsum : Summable (fun k : ℕ ↦
      Real.exp ((1 - 1) * ((k : ℝ) + 1)) / (steepBoundaryNorm * ((k : ℝ) + 1) ^ 2)) := by
    refine (summable_inv_add_one_sq.mul_left steepBoundaryNorm⁻¹).congr fun k ↦ ?_
    simp [div_eq_mul_inv, mul_comm, mul_left_comm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum]
  exact ENNReal.ofReal_ne_top

/-- In the `rem:steep` boundary example, `s_max = 1`. -/
theorem steepBoundary_dualitySMax :
    dualitySMax steepBoundaryMeasure steepBoundaryE = 1 := by
  have := isProbabilityMeasure_steepBoundaryMeasure
  have hZ := steepBoundaryNorm_pos
  refine le_antisymm ?_
    (by simpa using ofReal_le_dualitySMax zero_le_one steepBoundary_negLogMGF_one_ne_top)
  rw [dualitySMax_def]
  refine iSup₂_le fun s ⟨_, hs_fin⟩ ↦ ?_
  by_contra hgt
  push Not at hgt
  have hs1 : 1 < s := by
    rw [← ENNReal.ofReal_one] at hgt
    exact (ENNReal.ofReal_lt_ofReal_iff (by
      by_contra hle; push Not at hle
      rw [ENNReal.ofReal_of_nonpos hle] at hgt
      exact not_lt_of_ge zero_le hgt)).mp hgt
  have hε : 0 < s - 1 := sub_pos.mpr hs1
  have hterm_ge : ∀ k : ℕ,
      ENNReal.ofReal ((s - 1) ^ 2 / (2 * steepBoundaryNorm)) ≤
        ENNReal.ofReal (Real.exp ((s - 1) * ((k : ℝ) + 1)) /
          (steepBoundaryNorm * ((k : ℝ) + 1) ^ 2)) := fun k ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    set x : ℝ := (s - 1) * ((k : ℝ) + 1)
    have hx : 0 ≤ x := mul_nonneg hε.le (by positivity)
    have hexp : x ^ 2 / 2 ≤ Real.exp x := by
      have hsum3 := Real.sum_le_exp_of_nonneg hx 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        pow_zero, pow_one, Nat.cast_one, Nat.cast_mul, div_one, zero_add] at hsum3
      linarith
    have hk : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
    rw [div_le_div_iff₀ (by positivity) (mul_pos hZ hk),
      show (s - 1) ^ 2 * (steepBoundaryNorm * ((k : ℝ) + 1) ^ 2) =
        (2 * steepBoundaryNorm) * (x ^ 2 / 2) by dsimp only [x]; ring,
      mul_comm (Real.exp x)]
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have htop : ∫⁻ k, steepBoundaryE k ^ (-s) ∂steepBoundaryMeasure = ⊤ := by
    rw [lintegral_steepBoundary_rpow]
    refine top_le_iff.mp ?_
    have hc_ne : ENNReal.ofReal ((s - 1) ^ 2 / (2 * steepBoundaryNorm)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    calc (⊤ : ℝ≥0∞)
        = ∑' _ : ℕ, ENNReal.ofReal ((s - 1) ^ 2 / (2 * steepBoundaryNorm)) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero hc_ne).symm
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (Real.exp ((s - 1) * ((k : ℝ) + 1)) /
            (steepBoundaryNorm * ((k : ℝ) + 1) ^ 2)) := tsum_le_tsum hterm_ge
  exact hs_fin (by rw [negLogMGF_def, htop, ENNReal.log_top])

/-- In the `rem:steep` boundary example, the extreme tilted mean equals `-∞` (`m(1) = ⊥`). -/
theorem steepBoundary_tiltedMean_one :
    tiltedMean steepBoundaryMeasure steepBoundaryE 1 = ⊥ := by
  have := isProbabilityMeasure_steepBoundaryMeasure
  have hZ := steepBoundaryNorm_pos
  rw [tiltedMean_def]
  refine extExpectation_eq_bot_of_lintegral_neg_eq_top ?_
  have hexp := (negLogMGF_ne_top_iff_integrable_exp Measurable.of_discrete steepBoundaryE_ae 1).mp
    steepBoundary_negLogMGF_one_ne_top
  have hZ_pos : 0 < ∫ k, Real.exp (-1 * logVal steepBoundaryE k) ∂steepBoundaryMeasure :=
    integral_exp_pos hexp
  set Z₁ : ℝ := ∫ k, Real.exp (-1 * logVal steepBoundaryE k) ∂steepBoundaryMeasure
  rw [tiltedLaw_def, lintegral_tilted, lintegral_steepBoundary_mul]
  have hterm : (fun k : ℕ ↦
      ENNReal.ofReal (steepBoundaryWeight k / steepBoundaryNorm) *
        (ENNReal.ofReal (Real.exp (-1 * logVal steepBoundaryE k) / Z₁) *
          ENNReal.ofReal (-logVal steepBoundaryE k))) =
      fun k : ℕ ↦
        ENNReal.ofReal ((steepBoundaryNorm * Z₁)⁻¹) * ENNReal.ofReal (((k : ℝ) + 1)⁻¹) := by
    ext k
    simp only [logVal_steepBoundaryE, steepBoundaryWeight_def, neg_neg]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hexp1 : Real.exp (-((k : ℝ) + 1)) * Real.exp (-1 * -((k : ℝ) + 1)) = 1 := by
      rw [← Real.exp_add]; simp
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    calc Real.exp (-((k : ℝ) + 1)) / ((k : ℝ) + 1) ^ 2 / steepBoundaryNorm *
          (Real.exp (-1 * -((k : ℝ) + 1)) / Z₁ * ((k : ℝ) + 1))
        = (Real.exp (-((k : ℝ) + 1)) * Real.exp (-1 * -((k : ℝ) + 1))) *
            ((k : ℝ) + 1) / (steepBoundaryNorm * Z₁ * ((k : ℝ) + 1) ^ 2) := by
          field_simp [hZ.ne', hZ_pos.ne', hk]
      _ = (steepBoundaryNorm * Z₁)⁻¹ * ((k : ℝ) + 1)⁻¹ := by
          rw [hexp1, one_mul]; field_simp [hZ.ne', hZ_pos.ne', hk]
  rw [hterm, ENNReal.tsum_mul_left]
  have hharm : ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) + 1)⁻¹) = ⊤ := by
    by_contra hne
    have hsum' : Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) :=
      (ENNReal.summable_toReal hne).congr fun k ↦ ENNReal.toReal_ofReal (by positivity)
    have hnat : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
      rw [← summable_nat_add_iff 1]; simpa [Nat.cast_add, Nat.cast_one] using hsum'
    exact Real.not_summable_natCast_inv hnat
  rw [hharm, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']

/-- Despite `s_max = 1 < ∞` and `Λ(1) < ∞`, the `rem:steep` boundary law is still steep: the tilt
equation `m(s*) = c` is solvable for every `c < μ`. -/
theorem steepBoundary_tilt_solvable :
    ∀ c : ℝ, (c : EReal) < extExpectation steepBoundaryMeasure (logVal steepBoundaryE) →
      ∃ sstar : ℝ, 0 < sstar ∧ sstar < 1 ∧
        negLogMGF steepBoundaryMeasure steepBoundaryE sstar ≠ ⊤ ∧
        tiltedMean steepBoundaryMeasure steepBoundaryE sstar = (c : EReal) := by
  have := isProbabilityMeasure_steepBoundaryMeasure
  have hZ := steepBoundaryNorm_pos
  have hX_neg : ∫⁻ k, ENNReal.ofReal (-logVal steepBoundaryE k) ∂steepBoundaryMeasure < ⊤ := by
    rw [lintegral_steepBoundary_mul]
    have hsum : Summable (fun k : ℕ ↦
        steepBoundaryWeight k / steepBoundaryNorm * ((k : ℝ) + 1)) := by
      refine Summable.of_nonneg_of_le
        (fun k ↦ by have := steepBoundaryWeight_pos k; positivity)
        (fun k ↦ ?_) (summable_inv_add_one_sq.mul_left steepBoundaryNorm⁻¹)
      rw [steepBoundaryWeight_def]
      have hexp : ((k : ℝ) + 1) * Real.exp (-((k : ℝ) + 1)) ≤ 1 := by
        rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
        linarith [add_one_le_exp ((k : ℝ) + 1)]
      have hk : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
      calc Real.exp (-((k : ℝ) + 1)) / ((k : ℝ) + 1) ^ 2 / steepBoundaryNorm * ((k : ℝ) + 1)
          = steepBoundaryNorm⁻¹ * (((k : ℝ) + 1) * Real.exp (-((k : ℝ) + 1))) *
              (((k : ℝ) + 1) ^ 2)⁻¹ := by field_simp [hZ.ne', hk.ne']
        _ ≤ steepBoundaryNorm⁻¹ * 1 * (((k : ℝ) + 1) ^ 2)⁻¹ := by gcongr
        _ = steepBoundaryNorm⁻¹ * (((k : ℝ) + 1) ^ 2)⁻¹ := by ring
    have heq : (fun k : ℕ ↦
        ENNReal.ofReal (steepBoundaryWeight k / steepBoundaryNorm) *
          ENNReal.ofReal (-logVal steepBoundaryE k)) =
        fun k ↦ ENNReal.ofReal (steepBoundaryWeight k / steepBoundaryNorm * ((k : ℝ) + 1)) := by
      ext k
      rw [logVal_steepBoundaryE, neg_neg,
        ← ENNReal.ofReal_mul (div_nonneg (steepBoundaryWeight_pos k).le hZ.le)]
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ by have := steepBoundaryWeight_pos k; positivity) hsum]
    exact ENNReal.ofReal_lt_top
  have hx₀ : essInfLog steepBoundaryMeasure steepBoundaryE = ⊥ :=
    essInfLog_eq_bot_of_dualitySMax_lt_top Measurable.of_discrete steepBoundaryE_ae
      (by rw [steepBoundary_dualitySMax]; exact ENNReal.one_lt_top)
  have habs_top : ∫⁻ k, ENNReal.ofReal |logVal steepBoundaryE k| *
      steepBoundaryE k ^ (-(dualitySMax steepBoundaryMeasure steepBoundaryE).toReal)
      ∂steepBoundaryMeasure = ⊤ := by
    by_contra hne
    have hlt : ∫⁻ k, ENNReal.ofReal |logVal steepBoundaryE k| *
        steepBoundaryE k ^ (-(dualitySMax steepBoundaryMeasure steepBoundaryE).toReal)
        ∂steepBoundaryMeasure < ⊤ := lt_top_iff_ne_top.mpr hne
    rw [steepBoundary_dualitySMax, ENNReal.toReal_one] at hlt
    obtain ⟨_, hX_int⟩ := negLogMGF_ne_top_and_integrable_of_abs_lintegral_lt_top
      Measurable.of_discrete steepBoundaryE_ae zero_le_one hlt
    have hmean := steepBoundary_tiltedMean_one
    rw [tiltedMean_def, extExpectation_eq_coe_integral hX_int] at hmean
    exact EReal.coe_ne_bot _ hmean
  intro c hc_lt
  obtain ⟨sstar, hs_pos, hs_lt, hs_fin, hs_mean⟩ :=
    steep_tilt_solvable Measurable.of_discrete steepBoundaryE_ae hX_neg
      (by rw [steepBoundary_dualitySMax]; exact zero_lt_one) (Or.inr (Or.inr habs_top)) c
      (hx₀ ▸ EReal.bot_lt_coe c) hc_lt
  rw [steepBoundary_dualitySMax, ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hs_lt
  exact ⟨sstar, hs_pos, hs_lt, hs_fin, hs_mean⟩

end SteepBoundaryExample

end Papers.arxiv_2609_27766
