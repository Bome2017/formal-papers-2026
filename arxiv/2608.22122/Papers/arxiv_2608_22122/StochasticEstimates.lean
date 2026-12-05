/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Izyumtseva, Wasiur R. KhudaBukhsh, M.
   Gabriela M. Gomes, Grzegorz A. Rempala, "From Individual-Based Stochastic Epidemics to
   Heterogeneous SIR Equations", arXiv:2608.22122v1, https://arxiv.org/abs/2608.22122v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2608_22122.MixedSellkeModel

import PaperLib.Probability.EmpiricalProcess.Shattering
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.Variance

/-!
# Stochastic Convergence Estimates: Random-Sample-Size Glivenko–Cantelli and Poisson FLLN

This module proves the two stochastic uniform-convergence lemmas of Appendix A
(`app:general-proof`) of Izyumtseva, KhudaBukhsh, Gomes, and Rempala (`arXiv:2608.22122`):

1. `tendstoInMeasure_empiricalThresholdSurvival_sup`: random-sample-size Glivenko–Cantelli
   convergence `sup_{a ≥ 0} |G_N(a) - G(a)| →^P 0` via an order-preserving measurable
   compactification `thresholdToNegUnit : [0, ∞] → [-1, 0]` and Vapnik–Chervonenkis
   concentration for left half-rays.
2. `tendstoInMeasure_recoveryMartingale_sup`: uniform-on-compact functional law of large
   numbers `sup_{0 ≤ t ≤ T} |M_N(t)| →^P 0` for the time-changed recovery Poisson process.

## Main declarations

- `Papers.«arxiv-2608.22122».tendstoInMeasure_empiricalThresholdSurvival_sup`:
  `sup_{a ≥ 0} |G_N(a) - G(a)| →^P 0`.
- `Papers.«arxiv-2608.22122».tendstoInMeasure_recoveryMartingale_sup`:
  `sup_{0 ≤ t ≤ T} |M_N(t)| →^P 0`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2608_22122

/-- Order-preserving measurable embedding `ψ : [0, ∞] → [-1, 0]` mapping `⊤ ↦ 0` and finite
`q ↦ -(1 + q.toReal)⁻¹` so that `ENNReal.ofReal a < q ↔ ψ q ∉ Set.Iic (-(1 + a)⁻¹)` for all
`a ≥ 0` and all `q ∈ [0, ∞]`, including the resistant atom `q = ⊤`. -/
private noncomputable def thresholdToNegUnit (q : ℝ≥0∞) : ℝ :=
  if q < ⊤ then -(1 + q.toReal)⁻¹ else 0

private lemma measurable_thresholdToNegUnit : Measurable thresholdToNegUnit :=
  Measurable.ite measurableSet_Iio
    ((measurable_const.add ENNReal.measurable_toReal).inv.neg) measurable_const

private lemma ofReal_lt_iff_not_mem_Iic_negUnit {q : ℝ≥0∞} {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal a < q ↔ thresholdToNegUnit q ∉ Set.Iic (-(1 + a)⁻¹) := by
  unfold thresholdToNegUnit
  rcases eq_top_or_lt_top q with rfl | hlt
  · simp only [lt_self_iff_false, ite_false, mem_Iic, not_le, neg_lt_zero, inv_pos]
    exact ⟨fun _ ↦ by linarith, fun _ ↦ ENNReal.ofReal_lt_top⟩
  · simp only [hlt, ite_true, mem_Iic, not_le]
    have hq_eq : ENNReal.ofReal q.toReal = q := ENNReal.ofReal_toReal hlt.ne
    have h1a : 0 < 1 + a := by linarith
    have h1q : 0 < 1 + q.toReal := by linarith [ENNReal.toReal_nonneg (a := q)]
    conv_lhs => rw [← hq_eq]
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha]
    constructor
    · intro hlt_r
      have hinv : (1 + q.toReal)⁻¹ < (1 + a)⁻¹ :=
        inv_strictAnti₀ h1a (by linarith)
      linarith
    · intro hneg_lt
      have hinv : (1 + q.toReal)⁻¹ < (1 + a)⁻¹ := by linarith
      have hlt_1 : 1 + a < 1 + q.toReal := (inv_lt_inv₀ h1q h1a).mp hinv
      linarith

/-- Countable class of rational closed left half-rays `Set.Iic (q : ℝ)` for `q ∈ ℚ`. -/
private def rationalLeftHalfRays : Set (Set ℝ) :=
  Set.range (fun q : ℚ ↦ Set.Iic (q : ℝ))

private lemma hasVCDimLe_rationalLeftHalfRays : HasVCDimLe rationalLeftHalfRays 1 := by
  refine hasVCDimLe_closedLeftHalfRays_one.mono_left ?_
  rintro _ ⟨q, rfl⟩
  exact mem_closedLeftHalfRays_iff.mpr ⟨(q : ℝ), rfl⟩

private lemma countable_rationalLeftHalfRays : rationalLeftHalfRays.Countable :=
  Set.countable_range _

private lemma measurableSet_rationalLeftHalfRays :
    ∀ C ∈ rationalLeftHalfRays, MeasurableSet C := by
  rintro _ ⟨q, rfl⟩
  exact measurableSet_Iic

private lemma abs_empiricalThresholdSurvival_sub_le_sup_rat
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    (S0 : ℕ) (Q : ℕ → ℝ≥0∞) {a : ℝ} (ha : 0 ≤ a) :
    |empiricalThresholdSurvival S0 Q a - susceptibilityLaplace μ a| ≤
      ⨆ q : ℚ, if 0 ≤ (q : ℝ) then
        |empiricalThresholdSurvival S0 Q q - susceptibilityLaplace μ q| else 0 := by
  let D : ℝ := ⨆ q : ℚ, if 0 ≤ (q : ℝ) then
    |empiricalThresholdSurvival S0 Q q - susceptibilityLaplace μ q| else 0
  have hbdd : BddAbove (Set.range fun q : ℚ ↦ if 0 ≤ (q : ℝ) then
      |empiricalThresholdSurvival S0 Q q - susceptibilityLaplace μ q| else 0) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨q, rfl⟩
    dsimp only
    split_ifs with hq
    · have h1 := empiricalThresholdSurvival_nonneg S0 Q q
      have h2 := empiricalThresholdSurvival_le_one S0 Q q
      have h3 := susceptibilityLaplace_nonneg μ (a := q)
      have h4 := susceptibilityLaplace_le_one hμ hq
      rw [abs_le]
      constructor <;> linarith
    · norm_num
  have hD_q : ∀ q : ℚ, 0 ≤ (q : ℝ) →
      |empiricalThresholdSurvival S0 Q q - susceptibilityLaplace μ q| ≤ D := by
    intro q hq
    have hle := le_ciSup hbdd q
    dsimp only [D]
    simpa [hq] using hle
  have hG_cont : ContinuousWithinAt (susceptibilityLaplace μ) (Ici 0) a :=
    continuousOn_susceptibilityLaplace hμ hm1 a ha
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hG_δ⟩ := Metric.continuousWithinAt_iff.mp hG_cont ε hε
    obtain ⟨q, hlt_q, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right a hδ)
    have hq0 : 0 ≤ (q : ℝ) := le_trans ha hlt_q.le
    have hdist : dist (q : ℝ) a < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hlt_q)]
      linarith
    have hG_diff := hG_δ hq0 hdist
    rw [Real.dist_eq, abs_lt] at hG_diff
    have hDq := (abs_le.mp (hD_q q hq0)).1
    have hGm := empiricalThresholdSurvival_antitone S0 Q hlt_q.le
    linarith
  · rw [sub_le_iff_le_add]
    by_cases ha0 : a = 0
    · subst ha0
      have hD0 := (abs_le.mp (hD_q 0 (by simp))).2
      dsimp only [D] at hD0
      simpa using hD0
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hG_δ⟩ := Metric.continuousWithinAt_iff.mp hG_cont ε hε
      let lo : ℝ := max 0 (a - δ / 2)
      have hlo_lt : lo < a := max_lt hapos (by linarith)
      obtain ⟨q, hlo_lt_q, hq_lt⟩ := exists_rat_btwn hlo_lt
      have hq0 : 0 ≤ (q : ℝ) := le_trans (le_max_left 0 _) hlo_lt_q.le
      have hdist : dist (q : ℝ) a < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hq_lt)]
        have h1 : a - δ / 2 ≤ q := le_trans (le_max_right 0 _) hlo_lt_q.le
        linarith
      have hG_diff := hG_δ hq0 hdist
      rw [Real.dist_eq, abs_lt] at hG_diff
      have hDq := (abs_le.mp (hD_q q hq0)).2
      have hGm := empiricalThresholdSurvival_antitone S0 Q hq_lt.le
      linarith

/-- Uniform-in-pressure Glivenko–Cantelli convergence with random sample size `S_N(0)`:
`sup_{a ≥ 0} |G_N(a) - G(a)| →^P 0` as `N → ∞` (Appendix A, line 1437). -/
theorem tendstoInMeasure_empiricalThresholdSurvival_sup
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (hm1 : Integrable id μ)
    {τ γ s₀ ι₀ r₀ : ℝ} (hs₀ : 0 < s₀)
    (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ P {ω | ε ≤
      sSup ((fun a ↦ |empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) a -
        susceptibilityLaplace μ a|) '' Ici 0)}) atTop (𝓝 0) := by
  let PX : Measure ℝ := (mixedSellkeThresholdLaw μ).map thresholdToNegUnit
  have : IsProbabilityMeasure PX :=
    ⟨by rw [Measure.map_apply measurable_thresholdToNegUnit MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  let X : ℕ → Ω → ℝ := fun j ω ↦ thresholdToNegUnit (E.Q j ω)
  have hX_meas : ∀ j, Measurable (X j) :=
    fun j ↦ measurable_thresholdToNegUnit.comp (E.measurable_Q j)
  have hX_law : ∀ j, HasLaw (X j) PX P := fun j ↦
    { aemeasurable := (hX_meas j).aemeasurable
      map_eq := by
        have hcomp : (X j) = thresholdToNegUnit ∘ (E.Q j) := rfl
        rw [hcomp, ← Measure.map_map measurable_thresholdToNegUnit (E.measurable_Q j),
          (E.law_Q j).map_eq] }
  have hX_indep : iIndepFun X P :=
    E.iIndep_Q.comp (fun _ ↦ thresholdToNegUnit) (fun _ ↦ measurable_thresholdToNegUnit)
  let DN : ℕ → Ω → ℝ := fun N ω ↦
    ⨆ q : ℚ, if 0 ≤ (q : ℝ) then
      |empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) q -
        susceptibilityLaplace μ q| else 0
  have hG_eq_PX : ∀ {a : ℝ}, 0 ≤ a →
      susceptibilityLaplace μ a = 1 - PX.real (Set.Iic (-(1 + a)⁻¹)) := by
    intro a ha
    have h1 := mixedSellkeThresholdLaw_Ioi_ofReal hμ ha
    have h2 : PX (Set.Iic (-(1 + a)⁻¹)) =
        (mixedSellkeThresholdLaw μ) (thresholdToNegUnit ⁻¹' Set.Iic (-(1 + a)⁻¹)) :=
      Measure.map_apply measurable_thresholdToNegUnit measurableSet_Iic
    have hcompl : (thresholdToNegUnit ⁻¹' Set.Iic (-(1 + a)⁻¹))ᶜ = Ioi (ENNReal.ofReal a) := by
      ext q
      simp [ofReal_lt_iff_not_mem_Iic_negUnit ha]
    have hsum := measure_add_measure_compl (μ := mixedSellkeThresholdLaw μ)
      (measurable_thresholdToNegUnit (measurableSet_Iic (a := -(1 + a)⁻¹)))
    rw [measure_univ, hcompl, h1] at hsum
    have hreal : PX.real (Set.Iic (-(1 + a)⁻¹)) =
        ((mixedSellkeThresholdLaw μ) (thresholdToNegUnit ⁻¹' Set.Iic (-(1 + a)⁻¹))).toReal := by
      rw [Measure.real, h2]
    rw [hreal]
    have htop1 : (mixedSellkeThresholdLaw μ) (thresholdToNegUnit ⁻¹' Set.Iic (-(1 + a)⁻¹)) ≠ ⊤ :=
      measure_ne_top _ _
    have htoReal := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add htop1 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (susceptibilityLaplace_nonneg μ a), ENNReal.toReal_one] at htoReal
    linarith
  have hDm_le : ∀ {m : ℕ} (hm : 1 ≤ m) (ω : Ω),
      (⨆ q : ℚ, if 0 ≤ (q : ℝ) then
        |empiricalThresholdSurvival m (fun j ↦ E.Q j ω) q -
          susceptibilityLaplace μ q| else 0) ≤
        empiricalSupDiscrepancy PX (indicatorClass rationalLeftHalfRays)
          (fun j : Fin m ↦ X j ω) := by
    intro m hm ω
    refine ciSup_le fun q ↦ ?_
    split_ifs with hq
    · let rq : ℚ := -(1 + q)⁻¹
      have hrq_cast : (rq : ℝ) = -(1 + (q : ℝ))⁻¹ := by
        simp [rq]
      have hmem_ind : (Set.Iic (-(1 + (q : ℝ))⁻¹)).indicator (1 : ℝ → ℝ) ∈
          indicatorClass rationalLeftHalfRays :=
        ⟨Set.Iic (-(1 + (q : ℝ))⁻¹), ⟨rq, congrArg Set.Iic hrq_cast⟩, rfl⟩
      have heq_term :
          |empiricalThresholdSurvival m (fun j ↦ E.Q j ω) q - susceptibilityLaplace μ q| =
            |empiricalExpectation (fun j : Fin m ↦ X j ω)
                ((Set.Iic (-(1 + (q : ℝ))⁻¹)).indicator (1 : ℝ → ℝ)) -
              ∫ x, (Set.Iic (-(1 + (q : ℝ))⁻¹)).indicator (1 : ℝ → ℝ) x ∂PX| := by
        rw [integral_indicator_one measurableSet_Iic, hG_eq_PX hq, empiricalExpectation_def,
          Fintype.card_fin]
        have hsum_eq :
            ((Finset.filter (fun j : ℕ ↦ ENNReal.ofReal (q : ℝ) < E.Q j ω)
                (Finset.range m)).card : ℝ) =
              (m : ℝ) - Finset.univ.sum fun j : Fin m ↦
                (Set.Iic (-(1 + (q : ℝ))⁻¹)).indicator (1 : ℝ → ℝ) (X j ω) := by
          have hfin_range :
              (Finset.filter (fun j : ℕ ↦ ENNReal.ofReal (q : ℝ) < E.Q j ω)
                (Finset.range m)).card =
              (Finset.univ.filter fun j : Fin m ↦ ENNReal.ofReal (q : ℝ) < E.Q j ω).card := by
            refine Finset.card_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).1 |>
                Finset.mem_range.mp⟩) ?_ ?_ ?_
            · intro j hj
              simp [(Finset.mem_filter.mp hj).2]
            · intro j₁ _ j₂ _ h
              exact congrArg Fin.val h
            · intro j hj
              exact ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2,
                (Finset.mem_filter.mp hj).2⟩, rfl⟩
          rw [hfin_range, Finset.card_filter, Nat.cast_sum]
          have hterm : ∀ j : Fin m,
              ((if ENNReal.ofReal (q : ℝ) < E.Q j ω then 1 else 0 : ℕ) : ℝ) =
                1 - (Set.Iic (-(1 + (q : ℝ))⁻¹)).indicator (1 : ℝ → ℝ) (X j ω) := by
            intro j
            by_cases hlt : ENNReal.ofReal (q : ℝ) < E.Q j ω
            · have hnot : X j ω ∉ Set.Iic (-(1 + (q : ℝ))⁻¹) :=
                (ofReal_lt_iff_not_mem_Iic_negUnit hq).mp hlt
              simp [hlt, Set.indicator_of_notMem hnot]
            · have hmem : X j ω ∈ Set.Iic (-(1 + (q : ℝ))⁻¹) := by
                by_contra hnot
                exact hlt ((ofReal_lt_iff_not_mem_Iic_negUnit hq).mpr hnot)
              simp [hlt, Set.indicator_of_mem hmem]
          simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
        rw [empiricalThresholdSurvival_def, hsum_eq]
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        have hcalc : (1 / (m : ℝ)) * ((m : ℝ) -
            ∑ j : Fin m, (Set.Iic (-(1 + (q : ℝ))⁻¹)).indicator (1 : ℝ → ℝ) (X j ω)) -
            (1 - PX.real (Set.Iic (-(1 + (q : ℝ))⁻¹))) =
            ((m : ℝ)⁻¹ * ∑ j : Fin m,
              (Set.Iic (-(1 + (q : ℝ))⁻¹)).indicator (1 : ℝ → ℝ) (X j ω) -
              PX.real (Set.Iic (-(1 + (q : ℝ))⁻¹))) * (-1) := by
          field_simp [hm_pos.ne']
          ring
        rw [hcalc, abs_mul, abs_neg, abs_one, mul_one]
      rw [heq_term]
      have hint_ind : ∀ f ∈ indicatorClass rationalLeftHalfRays, Integrable f PX := fun f hf ↦
        (integrable_const (1 : ℝ)).mono'
          (Measurable.aestronglyMeasurable
            (measurable_of_mem_indicatorClass measurableSet_rationalLeftHalfRays hf))
          (ae_of_all PX fun x ↦ (Real.norm_eq_abs _).trans_le
            (abs_le_one_of_mem_indicatorClass hf x))
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      exact abs_sub_le_empiricalSupDiscrepancy
        (bddAbove_empiricalSupDiscrepancy_of_osc PX hint_ind
          (fun _ hf a b ↦ abs_sub_le_one_of_mem_indicatorClass hf a b)
          (fun j : Fin m ↦ X j ω)) hmem_ind
    · exact empiricalSupDiscrepancy_nonneg _ _ _
  have hvc_lim : Tendsto (fun n : ℕ ↦ 2 * √(2 * ((1 : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) /
      (n : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / (((n : ℝ) + 1) - 1)) atTop (𝓝 0) := by
      have hlog := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
      simp only [pow_one, one_mul] at hlog
      exact hlog.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
      refine h1.congr fun n ↦ ?_
      ring_nf
    have h3 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hinside : Tendsto (fun n : ℕ ↦ 2 * ((1 : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) /
        (n : ℝ)) atTop (𝓝 0) := by
      have hcomb := (h2.const_mul 2).add (h3.const_mul (2 * Real.log 2))
      rw [mul_zero, mul_zero, add_zero] at hcomb
      exact hcomb.congr fun n ↦ by ring
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hinside).const_mul 2
  rw [ENNReal.tendsto_atTop_zero]
  intro η hη
  rcases eq_top_or_lt_top η with rfl | hη_lt
  · exact ⟨0, fun _ _ ↦ le_top⟩
  · have hη2 : 0 < η.toReal / 2 := half_pos (ENNReal.toReal_pos hη.ne' hη_lt.ne)
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp
      (hvc_lim.eventually (Iio_mem_nhds (half_pos hε)))
    obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp
      ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop (show 0 < 2 * (ε / 2) ^ 2 by positivity)))).comp
        tendsto_natCast_atTop_atTop |>.eventually (Iio_mem_nhds hη2))
    let M₀ : ℕ := max 1 (max M₁ M₂)
    have hS_lim := E.tendsto_measure_initial_susceptible_lt hs₀ M₀
    obtain ⟨N₀, hN₀⟩ :=
      (ENNReal.tendsto_atTop_zero.mp hS_lim) (ENNReal.ofReal (η.toReal / 2))
        (ENNReal.ofReal_pos.mpr hη2)
    refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
    have hN_ge1 : 1 ≤ N := le_trans (le_max_right N₀ 1) hN
    have hN_ge0 : N₀ ≤ N := le_trans (le_max_left N₀ 1) hN
    have hsub_union :
        {ω | ε ≤ sSup ((fun a ↦ |empiricalThresholdSurvival (E.S N 0 ω) (fun j ↦ E.Q j ω) a -
          susceptibilityLaplace μ a|) '' Ici 0)} ⊆
          {ω | E.S N 0 ω < M₀} ∪
            ⋃ m ∈ Ici M₀, {ω | E.S N 0 ω = m} ∩ {ω | ε ≤ DN N ω} := by
      intro ω hω
      simp only [mem_ofPred_eq] at hω
      by_cases hS : E.S N 0 ω < M₀
      · exact Or.inl hS
      · refine Or.inr (mem_iUnion₂.mpr ⟨E.S N 0 ω, not_lt.mp hS, rfl, ?_⟩)
        refine le_trans hω (csSup_le (Set.Nonempty.image _ ⟨0, mem_Ici.mpr le_rfl⟩) ?_)
        rintro _ ⟨a, ha, rfl⟩
        exact abs_empiricalThresholdSurvival_sub_le_sup_rat hμ hm1
          (E.S N 0 ω) (fun j ↦ E.Q j ω) ha
    have hmeas_union :
        P ({ω | E.S N 0 ω < M₀} ∪
          ⋃ m ∈ Ici M₀, {ω | E.S N 0 ω = m} ∩ {ω | ε ≤ DN N ω}) ≤
          P {ω | E.S N 0 ω < M₀} +
            ∑' m : ℕ, if M₀ ≤ m then P ({ω | E.S N 0 ω = m} ∩ {ω | ε ≤ DN N ω}) else 0 := by
      refine (measure_union_le _ _).trans (add_le_add_right ?_ _)
      have hbi : (⋃ m ∈ Ici M₀, {ω | E.S N 0 ω = m} ∩ {ω | ε ≤ DN N ω}) =
          ⋃ m : ℕ, if M₀ ≤ m then {ω | E.S N 0 ω = m} ∩ {ω | ε ≤ DN N ω} else ∅ := by
        ext ω
        simp
      rw [hbi]
      refine (measure_iUnion_le _).trans (le_of_eq ?_)
      congr 1
      ext m
      split_ifs <;> simp
    have hterm_le : ∀ m : ℕ, M₀ ≤ m →
        P ({ω | E.S N 0 ω = m} ∩ {ω | ε ≤ DN N ω}) ≤
          P {ω | E.S N 0 ω = m} * ENNReal.ofReal (η.toReal / 2) := by
      intro m hm
      have hm1 : 1 ≤ m := le_trans (le_max_left 1 _) hm
      have hm_M₁ : M₁ ≤ m := le_trans (le_trans (le_max_left M₁ M₂) (le_max_right 1 _)) hm
      have hm_M₂ : M₂ ≤ m := le_trans (le_trans (le_max_right M₁ M₂) (le_max_right 1 _)) hm
      let discrFin : (Fin m → ℝ) → ℝ :=
        empiricalSupDiscrepancy PX (indicatorClass rationalLeftHalfRays)
      have hdiscr_meas : Measurable discrFin :=
        measurable_empiricalSupDiscrepancy PX countable_rationalLeftHalfRays.indicatorClass
          (fun _ hf ↦ measurable_of_mem_indicatorClass measurableSet_rationalLeftHalfRays hf)
      let projFin : (ℕ → ℝ≥0∞) → (Fin m → ℝ) := fun q j ↦ thresholdToNegUnit (q j)
      have hproj_meas : Measurable projFin :=
        Measurable.of_eval fun j ↦ measurable_thresholdToNegUnit.comp (measurable_pi_apply j.1)
      let Bm : Set (ℕ → ℝ≥0∞) := {q | ε ≤ discrFin (projFin q)}
      have hBm_meas : MeasurableSet Bm :=
        measurableSet_Ici.preimage (hdiscr_meas.comp hproj_meas)
      have hsub_Em : {ω | E.S N 0 ω = m} ∩ {ω | ε ≤ DN N ω} ⊆
          {ω | E.S N 0 ω = m} ∩ ((fun ω (j : ℕ) ↦ E.Q j ω) ⁻¹' Bm) := by
        rintro ω ⟨hSm, hDN⟩
        simp only [mem_ofPred_eq] at hSm hDN
        refine ⟨hSm, ?_⟩
        dsimp only [Bm, discrFin, projFin, X, mem_preimage, mem_ofPred_eq]
        exact le_trans hDN (by simpa [DN, hSm] using hDm_le hm1 ω)
      have hind_inter :
          P ({ω | E.S N 0 ω = m} ∩ ((fun ω (j : ℕ) ↦ E.Q j ω) ⁻¹' Bm)) =
            P {ω | E.S N 0 ω = m} * P ((fun ω (j : ℕ) ↦ E.Q j ω) ⁻¹' Bm) := by
        rw [inter_comm, mul_comm]
        exact (E.indep_Q_S0 N hN_ge1).measure_inter_preimage_eq_mul Bm {m}
          hBm_meas (measurableSet_singleton m)
      have hX_fin_indep : iIndepFun (fun j : Fin m ↦ X j) P :=
        hX_indep.precomp Fin.val_injective
      have hX_fin_law : Measure.map (fun ω (j : Fin m) ↦ X j ω) P =
          Measure.pi (fun _ : Fin m ↦ PX) := by
        rw [hX_fin_indep.map_fun_eq_pi_map (fun j : Fin m ↦ (hX_meas j).aemeasurable)]
        congr 1
        funext j
        exact (hX_law j).map_eq
      have hBm_prob : P ((fun ω (j : ℕ) ↦ E.Q j ω) ⁻¹' Bm) ≤ ENNReal.ofReal (η.toReal / 2) := by
        have hmeas_discr : MeasurableSet {x : Fin m → ℝ | ε ≤ discrFin x} :=
          measurableSet_Ici.preimage hdiscr_meas
        have hX_fin_meas : Measurable (fun ω (j : Fin m) ↦ X j ω) :=
          Measurable.of_eval fun j ↦ hX_meas j
        have hmap_eq : P ((fun ω (j : ℕ) ↦ E.Q j ω) ⁻¹' Bm) =
            (Measure.pi (fun _ : Fin m ↦ PX)) {x : Fin m → ℝ | ε ≤ discrFin x} := by
          rw [← hX_fin_law, Measure.map_apply hX_fin_meas hmeas_discr]
          rfl
        rw [hmap_eq]
        have hvc_lt : 2 * √(2 * ((1 : ℝ) * Real.log ((m : ℝ) + 1) + Real.log 2) / (m : ℝ)) <
            ε / 2 := hM₁ m hm_M₁
        have hsub_vc : {x : Fin m → ℝ | ε ≤ discrFin x} ⊆
            {x : Fin m → ℝ |
              2 * √(2 * ((1 : ℝ) * Real.log ((m : ℝ) + 1) + Real.log 2) / (m : ℝ)) +
                ε / 2 ≤ discrFin x} := fun x hx ↦ by
          dsimp at hx ⊢
          linarith
        have hvc_bound' : (Measure.pi (fun _ : Fin m ↦ PX)).real
            {x : Fin m → ℝ |
              2 * √(2 * ((1 : ℝ) * Real.log ((m : ℝ) + 1) + Real.log 2) / (m : ℝ)) +
                ε / 2 ≤ discrFin x} ≤ Real.exp (-2 * (m : ℝ) * (ε / 2) ^ 2) := by
          dsimp only [discrFin]
          simpa using
            HasVCDimLe.measureReal_empiricalSupDiscrepancy_indicatorClass_fin_ge_le
              PX hm1 hasVCDimLe_rationalLeftHalfRays
              countable_rationalLeftHalfRays measurableSet_rationalLeftHalfRays
              (half_pos hε).le
        have hM₂_le : Real.exp (-2 * (m : ℝ) * (ε / 2) ^ 2) ≤ η.toReal / 2 := by
          have h1 := (hM₂ m hm_M₂).le
          dsimp [Function.comp_def] at h1
          convert h1 using 2
          ring
        have hreal_le : (Measure.pi (fun _ : Fin m ↦ PX)).real {x : Fin m → ℝ | ε ≤ discrFin x} ≤
            η.toReal / 2 :=
          (measureReal_mono hsub_vc (measure_ne_top _ _)).trans (hvc_bound'.trans hM₂_le)
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal hreal_le
      calc
        P ({ω | E.S N 0 ω = m} ∩ {ω | ε ≤ DN N ω}) ≤
            P ({ω | E.S N 0 ω = m} ∩ ((fun ω (j : ℕ) ↦ E.Q j ω) ⁻¹' Bm)) :=
          measure_mono hsub_Em
        _ = P {ω | E.S N 0 ω = m} * P ((fun ω (j : ℕ) ↦ E.Q j ω) ⁻¹' Bm) := hind_inter
        _ ≤ P {ω | E.S N 0 ω = m} * ENNReal.ofReal (η.toReal / 2) :=
          mul_le_mul_of_nonneg_left hBm_prob zero_le
    have htsum_le :
        (∑' m : ℕ, if M₀ ≤ m then P ({ω | E.S N 0 ω = m} ∩ {ω | ε ≤ DN N ω}) else 0) ≤
          ENNReal.ofReal (η.toReal / 2) := by
      have hpw : ∀ m : ℕ,
          (if M₀ ≤ m then P ({ω | E.S N 0 ω = m} ∩ {ω | ε ≤ DN N ω}) else 0) ≤
            (if M₀ ≤ m then P {ω | E.S N 0 ω = m} else 0) * ENNReal.ofReal (η.toReal / 2) := by
        intro m
        split_ifs with hm
        · exact hterm_le m hm
        · simp
      refine (tsum_le_tsum hpw).trans ?_
      rw [ENNReal.tsum_mul_right]
      have hdisj : Pairwise (Function.onFun Disjoint fun m : ℕ ↦
          if M₀ ≤ m then {ω | E.S N 0 ω = m} else ∅) := by
        intro m₁ m₂ hne
        dsimp only [Function.onFun]
        split_ifs
        · exact disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
        · exact disjoint_bot_right
        · exact disjoint_bot_left
        · exact disjoint_bot_left
      have hmeas_sets : ∀ m : ℕ, MeasurableSet
          (if M₀ ≤ m then {ω | E.S N 0 ω = m} else ∅) := by
        intro m
        split_ifs
        · exact (measurableSet_singleton m).preimage (E.measurable_S0 N)
        · exact MeasurableSet.empty
      have hsum_eq : (∑' m : ℕ, if M₀ ≤ m then P {ω | E.S N 0 ω = m} else 0) =
          P (⋃ m : ℕ, if M₀ ≤ m then {ω | E.S N 0 ω = m} else ∅) := by
        rw [measure_iUnion (μ := P) hdisj hmeas_sets]
        refine tsum_congr fun m ↦ ?_
        split_ifs <;> simp
      rw [hsum_eq]
      calc
        P (⋃ m : ℕ, if M₀ ≤ m then {ω | E.S N 0 ω = m} else ∅) *
            ENNReal.ofReal (η.toReal / 2) ≤
          P univ * ENNReal.ofReal (η.toReal / 2) :=
          mul_le_mul_of_nonneg_right (measure_mono (subset_univ _)) zero_le
        _ = ENNReal.ofReal (η.toReal / 2) := by rw [measure_univ, one_mul]
    have hS_le := hN₀ N hN_ge0
    have hadd_le : ENNReal.ofReal (η.toReal / 2) + ENNReal.ofReal (η.toReal / 2) ≤ η := by
      rw [← ENNReal.ofReal_add hη2.le hη2.le, add_halves, ENNReal.ofReal_toReal hη_lt.ne]
    calc
      P {ω | ε ≤ sSup ((fun a ↦ |empiricalThresholdSurvival (E.S N 0 ω)
          (fun j ↦ E.Q j ω) a - susceptibilityLaplace μ a|) '' Ici 0)} ≤
        P {ω | E.S N 0 ω < M₀} +
          ∑' m : ℕ, if M₀ ≤ m then P ({ω | E.S N 0 ω = m} ∩ {ω | ε ≤ DN N ω}) else 0 :=
        (measure_mono hsub_union).trans hmeas_union
      _ ≤ ENNReal.ofReal (η.toReal / 2) + ENNReal.ofReal (η.toReal / 2) :=
        add_le_add hS_le htsum_le
      _ ≤ η := hadd_le

/-- Uniform-on-compact functional law of large numbers for the compensated recovery Poisson
process: `sup_{0 ≤ t ≤ T} |M_N(t)| →^P 0` as `N → ∞` (Appendix A, line 1469). -/
theorem tendstoInMeasure_recoveryMartingale_sup
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} {τ γ s₀ ι₀ r₀ : ℝ} (hγ : 0 < γ)
    (E : MixedSellkeEpidemic P μ τ γ s₀ ι₀ r₀) {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ P {ω | ε ≤
      sSup ((fun t ↦ |recoveryMartingale E.YR γ N (fun u ↦ E.iProp N u ω) t ω|) ''
        Icc 0 T)}) atTop (𝓝 0) := by
  let B : ℝ := γ * T
  have hB_pos : 0 < B := mul_pos hγ hT
  let K : ℕ := ⌊3 * B / ε⌋₊ + 1
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.succ_pos _)
  let δ : ℝ := B / (K : ℝ)
  have hδ_pos : 0 < δ := div_pos hB_pos hK_pos
  have hδ_le : δ ≤ ε / 3 := by
    have hlt : 3 * B / ε < (K : ℝ) := by
      have := Nat.lt_floor_add_one (3 * B / ε)
      push_cast [K]
      linarith
    dsimp only [δ]
    rw [div_le_iff₀ hK_pos]
    have hprod : 3 * B < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hlt
    linarith
  let x : ℕ → ℝ := fun k ↦ (k : ℝ) * δ
  have hx_nonneg : ∀ k : ℕ, 0 ≤ x k := fun k ↦ mul_nonneg (Nat.cast_nonneg k) hδ_pos.le
  have hx_K : x K = B := by
    dsimp only [x, δ]
    exact mul_div_cancel₀ B hK_pos.ne'
  have hne_range : (Finset.range (K + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
  have hpw_le : ∀ {N : ℕ} (hN : 1 ≤ N) (ω : Ω) {t : ℝ} (ht : t ∈ Icc 0 T),
      |recoveryMartingale E.YR γ N (fun u ↦ E.iProp N u ω) t ω| ≤
        (Finset.range (K + 1)).sup' hne_range
          (fun k ↦ |(1 / (N : ℝ)) * (E.YR ((N : ℝ) * x k) ω - (N : ℝ) * x k)|) + δ := by
    intro N hN ω t ht
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let c : ℝ := γ * ∫ u in (0 : ℝ)..t, E.iProp N u ω
    have hc_nonneg : 0 ≤ c := mul_nonneg hγ.le
      (intervalIntegral.integral_nonneg ht.1 fun u _ ↦ E.iProp_nonneg N u ω)
    have hc_le_B : c ≤ B := by
      have hint_le : ∫ u in (0 : ℝ)..t, E.iProp N u ω ≤ t := by
        calc
          ∫ u in (0 : ℝ)..t, E.iProp N u ω ≤ ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
            intervalIntegral.integral_mono_on ht.1 (E.integrable_I N hN t ht.1 ω)
              intervalIntegrable_const fun u hu ↦ E.iProp_le_one hN hu.1 ω
          _ = t := by simp
      dsimp only [c, B]
      nlinarith [ht.2]
    let k : ℕ := min ⌊c / δ⌋₊ (K - 1)
    have hk_lt_K : k < K := by
      have hK1 : 1 ≤ K := Nat.succ_pos _
      exact lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hK1 zero_lt_one)
    have hk_mem : k ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
    have hk1_mem : k + 1 ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
    have hxk_le_c : x k ≤ c := by
      have hk_le1 : (k : ℝ) ≤ ⌊c / δ⌋₊ := Nat.cast_le.mpr (Nat.min_le_left _ _)
      have hk_le2 : (⌊c / δ⌋₊ : ℝ) ≤ c / δ :=
        Nat.floor_le (div_nonneg hc_nonneg hδ_pos.le)
      dsimp only [x]
      rw [← le_div_iff₀ hδ_pos]
      exact hk_le1.trans hk_le2
    have hc_le_xk1 : c ≤ x (k + 1) := by
      by_cases hmin : ⌊c / δ⌋₊ ≤ K - 1
      · have hk_eq : k = ⌊c / δ⌋₊ := Nat.min_eq_left hmin
        have hlt : c / δ < ((k + 1 : ℕ) : ℝ) := by
          rw [hk_eq]
          push_cast
          exact Nat.lt_floor_add_one (c / δ)
        dsimp only [x]
        rw [← div_le_iff₀ hδ_pos]
        exact hlt.le
      · push Not at hmin
        have hk_eq : k = K - 1 := Nat.min_eq_right hmin.le
        have hk1_eq : k + 1 = K := by omega
        rw [hk1_eq, hx_K]
        exact hc_le_B
    have hxk1_sub : x (k + 1) - x k = δ := by
      dsimp only [x]
      push_cast
      ring
    have hNc_mem : (N : ℝ) * c ∈ Ici (0 : ℝ) := mul_nonneg hN_pos.le hc_nonneg
    have hNxk_mem : (N : ℝ) * x k ∈ Ici (0 : ℝ) := mul_nonneg hN_pos.le (hx_nonneg k)
    have hNxk1_mem : (N : ℝ) * x (k + 1) ∈ Ici (0 : ℝ) :=
      mul_nonneg hN_pos.le (hx_nonneg (k + 1))
    have hY_lo : E.YR ((N : ℝ) * x k) ω ≤ E.YR ((N : ℝ) * c) ω :=
      E.mono_YR ω hNxk_mem hNc_mem (mul_le_mul_of_nonneg_left hxk_le_c hN_pos.le)
    have hY_hi : E.YR ((N : ℝ) * c) ω ≤ E.YR ((N : ℝ) * x (k + 1)) ω :=
      E.mono_YR ω hNc_mem hNxk1_mem (mul_le_mul_of_nonneg_left hc_le_xk1 hN_pos.le)
    have hM_eq : recoveryMartingale E.YR γ N (fun u ↦ E.iProp N u ω) t ω =
        (1 / (N : ℝ)) * (E.YR ((N : ℝ) * c) ω - (N : ℝ) * c) := by
      rw [recoveryMartingale_def]
      dsimp only [c]
      ring_nf
    rw [hM_eq]
    have hsup_ge : ∀ m ∈ Finset.range (K + 1),
        |(1 / (N : ℝ)) * (E.YR ((N : ℝ) * x m) ω - (N : ℝ) * x m)| ≤
          (Finset.range (K + 1)).sup' hne_range
            (fun j ↦ |(1 / (N : ℝ)) * (E.YR ((N : ℝ) * x j) ω - (N : ℝ) * x j)|) :=
      fun m hm ↦ Finset.le_sup'
        (fun j ↦ |(1 / (N : ℝ)) * (E.YR ((N : ℝ) * x j) ω - (N : ℝ) * x j)|) hm
    have hsup_k := (abs_le.mp (hsup_ge k hk_mem)).1
    have hsup_k1 := (abs_le.mp (hsup_ge (k + 1) hk1_mem)).2
    have hN_mul_inv : (1 / (N : ℝ)) * ((N : ℝ) * δ) = δ := by
      field_simp [hN_pos.ne']
    rw [abs_le]
    constructor
    · have h1 : (1 / (N : ℝ)) * (E.YR ((N : ℝ) * x k) ω - (N : ℝ) * x k) - δ ≤
          (1 / (N : ℝ)) * (E.YR ((N : ℝ) * c) ω - (N : ℝ) * c) := by
        have hdiff : (1 / (N : ℝ)) * (E.YR ((N : ℝ) * c) ω - (N : ℝ) * c) -
            ((1 / (N : ℝ)) * (E.YR ((N : ℝ) * x k) ω - (N : ℝ) * x k) - δ) =
            (1 / (N : ℝ)) * (E.YR ((N : ℝ) * c) ω - E.YR ((N : ℝ) * x k) ω) +
              (1 / (N : ℝ)) * ((N : ℝ) * (x (k + 1) - c)) := by
          rw [← hN_mul_inv, ← hxk1_sub]
          ring
        have hpos1 : 0 ≤ (1 / (N : ℝ)) * (E.YR ((N : ℝ) * c) ω - E.YR ((N : ℝ) * x k) ω) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr hY_lo)
        have hpos2 : 0 ≤ (1 / (N : ℝ)) * ((N : ℝ) * (x (k + 1) - c)) :=
          mul_nonneg (by positivity) (mul_nonneg hN_pos.le (sub_nonneg.mpr hc_le_xk1))
        linarith
      linarith
    · have h2 : (1 / (N : ℝ)) * (E.YR ((N : ℝ) * c) ω - (N : ℝ) * c) ≤
          (1 / (N : ℝ)) * (E.YR ((N : ℝ) * x (k + 1)) ω - (N : ℝ) * x (k + 1)) + δ := by
        have hdiff : ((1 / (N : ℝ)) * (E.YR ((N : ℝ) * x (k + 1)) ω - (N : ℝ) * x (k + 1)) + δ) -
            (1 / (N : ℝ)) * (E.YR ((N : ℝ) * c) ω - (N : ℝ) * c) =
            (1 / (N : ℝ)) * (E.YR ((N : ℝ) * x (k + 1)) ω - E.YR ((N : ℝ) * c) ω) +
              (1 / (N : ℝ)) * ((N : ℝ) * (c - x k)) := by
          rw [← hN_mul_inv, ← hxk1_sub]
          ring
        have hpos1 : 0 ≤ (1 / (N : ℝ)) * (E.YR ((N : ℝ) * x (k + 1)) ω - E.YR ((N : ℝ) * c) ω) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr hY_hi)
        have hpos2 : 0 ≤ (1 / (N : ℝ)) * ((N : ℝ) * (c - x k)) :=
          mul_nonneg (by positivity) (mul_nonneg hN_pos.le (sub_nonneg.mpr hxk_le_c))
        linarith
      linarith
  have hgrid_lim : ∀ k : ℕ,
      Tendsto (fun N : ℕ ↦ P {ω | ε / 3 ≤
        |(1 / (N : ℝ)) * (E.YR ((N : ℝ) * x k) ω - (N : ℝ) * x k)|}) atTop (𝓝 0) := by
    intro k
    have hbound : ∀ N : ℕ, 1 ≤ N →
        P {ω | ε / 3 ≤ |(1 / (N : ℝ)) * (E.YR ((N : ℝ) * x k) ω - (N : ℝ) * x k)|} ≤
          ENNReal.ofReal (x k / ((N : ℝ) * (ε / 3) ^ 2)) := by
      intro N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      let r : ℝ≥0 := ((N : ℝ) * x k).toNNReal
      have hr_val : (r : ℝ) = (N : ℝ) * x k :=
        Real.coe_toNNReal _ (mul_nonneg hN_pos.le (hx_nonneg k))
      have hlaw := E.law_YR ((N : ℝ) * x k) (mul_nonneg hN_pos.le (hx_nonneg k))
      have hmemLp : MemLp (E.YR ((N : ℝ) * x k)) 2 P := by
        have hbase := TauCeti.Probability.memLp_id_map_cast_poissonMeasure r 2
        rw [← hlaw.map_eq] at hbase
        exact (memLp_map_measure_iff hbase.aestronglyMeasurable hlaw.aemeasurable).mp hbase
      have hmean : ∫ ω, E.YR ((N : ℝ) * x k) ω ∂P = (N : ℝ) * x k := by
        rw [TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure hlaw, hr_val]
      have hvar : variance (E.YR ((N : ℝ) * x k)) P = (N : ℝ) * x k := by
        rw [TauCeti.Probability.variance_of_hasLaw_map_cast_poissonMeasure hlaw, hr_val]
      have hsub : {ω | ε / 3 ≤ |(1 / (N : ℝ)) * (E.YR ((N : ℝ) * x k) ω - (N : ℝ) * x k)|} ⊆
          {ω | (N : ℝ) * (ε / 3) ≤
            |E.YR ((N : ℝ) * x k) ω - ∫ ω', E.YR ((N : ℝ) * x k) ω' ∂P|} := by
        intro ω hω
        simp only [mem_ofPred_eq] at hω ⊢
        rw [one_div, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)] at hω
        rw [hmean]
        rwa [← le_inv_mul_iff₀ hN_pos]
      refine (measure_mono hsub).trans ?_
      refine (meas_ge_le_variance_div_sq hmemLp (mul_pos hN_pos (by positivity))).trans ?_
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hvar]
      have hsimp : (N : ℝ) * x k / ((N : ℝ) * (ε / 3)) ^ 2 =
          x k / ((N : ℝ) * (ε / 3) ^ 2) := by
        field_simp [hN_pos.ne']
      rw [hsimp]
    have hreal_lim : Tendsto (fun N : ℕ ↦ x k / ((N : ℝ) * (ε / 3) ^ 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ ↦ (x k / (ε / 3) ^ 2) * ((1 : ℝ) / (N : ℝ)))
          atTop (𝓝 ((x k / (ε / 3) ^ 2) * 0)) :=
        tendsto_one_div_atTop_nhds_zero_nat.const_mul (x k / (ε / 3) ^ 2)
      rw [mul_zero] at h0
      refine h0.congr fun N ↦ ?_
      ring
    have henn_lim : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (x k / ((N : ℝ) * (ε / 3) ^ 2)))
        atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal_lim
    have hzero_lim : Tendsto (fun _ : ℕ ↦ (0 : ℝ≥0∞)) atTop (𝓝 0) := tendsto_const_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero_lim henn_lim
      (Eventually.of_forall fun _ ↦ zero_le)
      (eventually_atTop.mpr ⟨(1 : ℕ), fun (N : ℕ) (hN : 1 ≤ N) ↦ hbound N hN⟩)
  have hunion_lim :
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (K + 1),
        P {ω | ε / 3 ≤ |(1 / (N : ℝ)) * (E.YR ((N : ℝ) * x k) ω - (N : ℝ) * x k)|})
        atTop (𝓝 0) := by
    induction Finset.range (K + 1) using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hadd := (hgrid_lim a).add ih
      rwa [add_zero] at hadd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hunion_lim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hsub : {ω | ε ≤
      sSup ((fun t ↦ |recoveryMartingale E.YR γ N (fun u ↦ E.iProp N u ω) t ω|) ''
        Icc 0 T)} ⊆
      ⋃ k ∈ Finset.range (K + 1),
        {ω | ε / 3 ≤ |(1 / (N : ℝ)) * (E.YR ((N : ℝ) * x k) ω - (N : ℝ) * x k)|} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω
    have hsSup_le : sSup ((fun t ↦ |recoveryMartingale E.YR γ N (fun u ↦ E.iProp N u ω) t ω|) ''
        Icc 0 T) ≤
        (Finset.range (K + 1)).sup' hne_range
          (fun k ↦ |(1 / (N : ℝ)) * (E.YR ((N : ℝ) * x k) ω - (N : ℝ) * x k)|) + δ := by
      refine csSup_le (Set.Nonempty.image _ ⟨0, mem_Icc.mpr ⟨le_rfl, hT.le⟩⟩) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact hpw_le hN ω ht
    have hsup_ge : ε / 3 ≤
        (Finset.range (K + 1)).sup' hne_range
          (fun k ↦ |(1 / (N : ℝ)) * (E.YR ((N : ℝ) * x k) ω - (N : ℝ) * x k)|) := by
      linarith
    obtain ⟨k, hk_mem, hk_ge⟩ :=
      (Finset.le_sup'_iff hne_range).mp hsup_ge
    exact mem_iUnion₂.mpr ⟨k, hk_mem, hk_ge⟩
  exact (measure_mono hsub).trans (measure_biUnion_finset_le _ _)

end Papers.arxiv_2608_22122
