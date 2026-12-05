module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Fraiman, Michael Nisenzon, "Exact
   recovery for seeded graph matching", arXiv:2602.06832, https://arxiv.org/abs/2602.06832.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.Bennett
public import Papers.arxiv_2602_06832.AlgorithmsRelaxed
public import Papers.arxiv_2602_06832.Model

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Overlap-Score Concentration for Seeded Correlated SBMs

Finite-sample and asymptotic concentration bounds for seed-neighborhood overlap scores and convex
LP row combinations in the Seeded Correlated Stochastic Block Model (`SCSBM`) from Nicolas Fraiman
and Michael Nisenzon, *Exact recovery for seeded graph matching* (`arXiv:2602.06832`).

## Main declarations

- `iIndepFun_falseScore_indicators`, `iIndepFun_overlapScore_pairs_of_disjoint`,
  `falseScore_sum_upper_tail_finite`, `falseScore_upper_tail_explicit`, `falseScore_upper_tail`,
  `falseScore_upper_tail_exp`: disjoint-block independence and superpolynomial upper-tail
  concentration for false overlap scores.
- `iIndepFun_trueScore_indicators`, `trueScore_sum_lower_tail_finite`,
  `trueScore_lower_tail_bennett`, `trueScore_lower_tail`: mutual independence and polynomial
  lower-tail concentration for true overlap scores over balanced seeds.
- `IsOffTargetProbVec`, `scoreGapLP_pointwise`, `scoreGapLP_all`: uniform score-gap concentration
  for off-target probability vectors in the bistochastic LP relaxation.
-/

@[expose] public section

namespace Papers.arxiv_2602_06832

open MeasureTheory ProbabilityTheory unitInterval Filter
open scoped ENNReal NNReal

/-! ### 1. General Chernoff, edge-probability, and sequence asymptotics helpers -/

section Helpers

private lemma clampUnit_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) : (clampUnit x : ℝ) ≤ x := by
  rcases le_or_gt x 1 with hx1 | hx1
  · rw [coe_clampUnit_of_mem hx hx1]
  · rw [clampUnit_of_one_le hx1.le]; exact hx1.le

/-- Upper bound `(edgeProb n a b lab e : ℝ) ≤ max a b * log n / n` for nonnegative `a, b`. -/
lemma edgeProb_coe_le_max {V : Type*} (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (lab : V → Bool) (e : EdgeIndex V) :
    (edgeProb n a b lab e : ℝ) ≤ max a b * Real.log n / n := by
  rcases e with ⟨⟨u, v⟩, h⟩; have hne : u ≠ v := by simpa using h
  change (edgeProb n a b lab (mkEdgeIndex hne) : ℝ) ≤ _; rw [edgeProb_mkEdgeIndex]
  have hlog : 0 ≤ Real.log (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
    · exact Real.log_nonneg (by exact_mod_cast hn)
  have hcoeff : 0 ≤ (if lab u = lab v then a else b) := by split_ifs <;> assumption
  have hle : (if lab u = lab v then a else b) ≤ max a b := by
    split_ifs <;> [exact le_max_left a b; exact le_max_right a b]
  exact (clampUnit_le_of_nonneg (by positivity)).trans (by gcongr)

private lemma edgeProb_coe_eq_of_le_one {V : Type*} {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : 0 < n) (hprob : max a b * Real.log n / n ≤ 1) (lab : V → Bool) {u v : V} (h : u ≠ v) :
    (edgeProb n a b lab (mkEdgeIndex h) : ℝ) =
      (if lab u = lab v then a else b) * Real.log n / n := by
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hcoeff : 0 ≤ (if lab u = lab v then a else b) := by split_ifs <;> assumption
  have hle : (if lab u = lab v then a else b) ≤ max a b := by
    split_ifs <;> [exact le_max_left a b; exact le_max_right a b]
  exact coe_edgeProb_mkEdgeIndex_of_mem h (by positivity)
    ((by gcongr : (if lab u = lab v then a else b) * Real.log n / n ≤
      max a b * Real.log n / n).trans hprob)

/-- Measurability of the adjacency event `{(graphA ω).Adj u v}` on `SCBMOmega V`. -/
lemma measurableSet_adj_graphA {V : Type*} (u v : V) :
    MeasurableSet {ω : SCBMOmega V | (graphA ω).Adj u v} := by
  rw [show {ω : SCBMOmega V | (graphA ω).Adj u v} =
      (fun ω : SCBMOmega V ↦ (graphA ω).Adj u v) ⁻¹' {True} by ext ω; simp]
  exact (SimpleGraph.measurable_iff_adj.1 measurable_graphA u v) (measurableSet_singleton True)

/-- Measurability of the adjacency event `{(graphB π ω).Adj u v}` on `SCBMOmega V`. -/
lemma measurableSet_adj_graphB {V : Type*} (π : Equiv.Perm V) (u v : V) :
    MeasurableSet {ω : SCBMOmega V | (graphB π ω).Adj u v} := by
  rw [show {ω : SCBMOmega V | (graphB π ω).Adj u v} =
      (fun ω : SCBMOmega V ↦ (graphB π ω).Adj u v) ⁻¹' {True} by ext ω; simp]
  exact (SimpleGraph.measurable_iff_adj.1 (measurable_graphB π) u v) (measurableSet_singleton True)

private lemma measurable_ite_one_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Ω → Prop}
    [DecidablePred P] (hP : MeasurableSet {ω | P ω}) :
    Measurable (fun ω : Ω ↦ if P ω then (1 : ℝ) else 0) :=
  Measurable.ite hP measurable_const measurable_const

/-- Expectation of a `0/1` indicator under a measure equals `μ.real {ω | P ω}`. -/
lemma integral_ite_one_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    {P : Ω → Prop} [DecidablePred P] (hP : MeasurableSet {ω | P ω}) :
    ∫ ω, (if P ω then (1 : ℝ) else 0) ∂μ = μ.real {ω | P ω} := by
  rw [show (fun ω : Ω ↦ if P ω then (1 : ℝ) else 0) = Set.indicator {ω | P ω} (1 : Ω → ℝ) by
    ext ω; simp [Set.indicator_apply], integral_indicator_one hP]

private lemma measurable_overlapScore {V : Type*} (R : Finset V) (π : Equiv.Perm V) (u v : V) :
    Measurable (fun ω : SCBMOmega V ↦ (overlapScore (graphA ω) (graphB π ω) R π u v : ℝ)) := by
  classical
  rw [show (fun ω : SCBMOmega V ↦ (overlapScore (graphA ω) (graphB π ω) R π u v : ℝ)) =
      fun ω ↦ ∑ r ∈ R, if (graphA ω).Adj u r ∧ (graphB π ω).Adj v (π r) then (1 : ℝ) else 0 by
    ext ω; exact overlapScore_eq_sum (graphA ω) (graphB π ω) R π u v]
  exact Finset.measurable_sum R fun r _ ↦ measurable_ite_one_zero
    ((measurableSet_adj_graphA u r).inter (measurableSet_adj_graphB π v (π r)))

/-- `m ↦ (2 * m + 2 : ℝ)` tends to `+∞`. -/
lemma tendsto_atTop_two_mul_add_two : Tendsto (fun m : ℕ ↦ (2 * m + 2 : ℝ)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun B ↦ ⟨Nat.ceil (max B 0), fun m hm ↦ by
    have h1 := le_trans (le_max_left B 0) (Nat.le_ceil (max B 0))
    have h2 : (Nat.ceil (max B 0) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    linarith⟩

private lemma tendsto_log_div_id_nat :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_div_log_even :
    Tendsto (fun m : ℕ ↦ Real.log (Real.log (2 * m + 2 : ℝ)) / Real.log (2 * m + 2 : ℝ))
      atTop (nhds 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (Real.tendsto_log_atTop.comp tendsto_atTop_two_mul_add_two)

/-- If `[0, 1]`-valued variables have zero expected sum, their upper tail at `t > 0` is zero. -/
lemma measureReal_sum_ge_eq_zero_of_sum_integral_eq_zero {Ω ι : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    {s : Finset ι} {t : ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hsum : ∑ i ∈ s, μ[X i] = 0) (ht : 0 < t) :
    μ.real {ω | t ≤ ∑ i ∈ s, X i ω} = 0 := by
  have heach := (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
    integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)).mp hsum
  have hae_sum : ∀ᵐ ω ∂μ, ∑ i ∈ s, X i ω = 0 := by
    filter_upwards [(Filter.eventually_all_finset s).2 fun i hi ↦
      (integral_eq_zero_iff_of_nonneg_ae ((h01 i hi).mono fun _ hω ↦ hω.1)
        (Integrable.of_mem_Icc 0 1 (hX i hi) (h01 i hi))).mp (heach i hi)] with ω hω
    exact Finset.sum_eq_zero hω
  rw [measureReal_eq_zero_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hae_sum)
  simp only [Set.mem_ofPred_eq] at hω ⊢; linarith

private lemma mul_bennettRate_upper_mono {t m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm : m₁ ≤ m₂)
    (hm₂ : m₂ ≤ t) :
    m₂ * bennettRate (t / m₂ - 1) ≤ m₁ * bennettRate (t / m₁ - 1) := by
  have hm₂_pos : 0 < m₂ := lt_of_lt_of_le hm₁ hm
  have ht_pos : 0 < t := lt_of_lt_of_le hm₂_pos hm₂
  rw [bennettRate_def, bennettRate_def,
    show 1 + (t / m₁ - 1) = t / m₁ by ring, show 1 + (t / m₂ - 1) = t / m₂ by ring,
    show m₁ * (t / m₁ * Real.log (t / m₁) - (t / m₁ - 1)) = t * Real.log (t / m₁) - t + m₁ by
      field_simp [hm₁.ne']; ring,
    show m₂ * (t / m₂ * Real.log (t / m₂) - (t / m₂ - 1)) = t * Real.log (t / m₂) - t + m₂ by
      field_simp [hm₂_pos.ne']; ring]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hm₁ hm₂_pos)
  have hlog_inv : (m₂ - m₁) / m₂ ≤ Real.log (m₂ / m₁) := by
    have heq : Real.log (m₂ / m₁) = -Real.log (m₁ / m₂) := by rw [← Real.log_inv, inv_div]
    have hdiv : 1 - m₁ / m₂ = (m₂ - m₁) / m₂ := by field_simp [hm₂_pos.ne']
    linarith
  have hmul : m₂ - m₁ ≤ t * Real.log (m₂ / m₁) := by
    calc m₂ - m₁ = m₂ * ((m₂ - m₁) / m₂) := by field_simp [hm₂_pos.ne']
      _ ≤ m₂ * Real.log (m₂ / m₁) := by gcongr
      _ ≤ t * Real.log (m₂ / m₁) := by gcongr; exact Real.log_nonneg ((one_le_div hm₁).mpr hm)
  have hlog_diff : Real.log (t / m₁) - Real.log (t / m₂) = Real.log (m₂ / m₁) := by
    rw [← Real.log_div (div_pos ht_pos hm₁).ne' (div_pos ht_pos hm₂_pos).ne']
    congr 1; field_simp [hm₁.ne', hm₂_pos.ne', ht_pos.ne']
  linarith [show t * Real.log (t / m₁) - t * Real.log (t / m₂) = t * Real.log (m₂ / m₁) by
    rw [← mul_sub, hlog_diff]]

/-- Bennett-rate upper-tail bound using an expectation majorant `M ≥ ∑ μ[X i]`. -/
lemma measureReal_sum_ge_le_exp_bennettRate_of_sum_integral_le {Ω ι : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ} {s : Finset ι}
    (h_indep : iIndepFun X μ) (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    {t M : ℝ} (ht : 0 < t) (hMt : M ≤ t) (hle : ∑ i ∈ s, μ[X i] ≤ M) :
    μ.real {ω | t ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (-M * bennettRate (t / M - 1)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set m : ℝ := ∑ i ∈ s, μ[X i]
  have hm_nn : 0 ≤ m := Finset.sum_nonneg fun i hi ↦
    integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)
  rcases hm_nn.eq_or_lt with hm0 | hm_pos
  · rw [measureReal_sum_ge_eq_zero_of_sum_integral_eq_zero hX h01 hm0.symm ht]; positivity
  · have hch := h_indep.measureReal_sum_ge_one_add_mul_le_exp_bennettRate hX h01
      (sub_nonneg.mpr ((one_le_div hm_pos).mpr (hle.trans hMt)))
    rw [show (1 + (t / m - 1)) * m = t by field_simp [hm_pos.ne']; ring] at hch
    exact hch.trans (Real.exp_le_exp.mpr (by linarith [mul_bennettRate_upper_mono hm_pos hle hMt]))

private lemma mul_bennettRate_lower_mono {t m₁ m₂ : ℝ} (ht : 0 ≤ t) (hm₁ : t ≤ m₁)
    (hm : m₁ ≤ m₂) (hm₁_pos : 0 < m₁) :
    m₁ * bennettRate (-(1 - t / m₁)) ≤ m₂ * bennettRate (-(1 - t / m₂)) := by
  have hm₂_pos : 0 < m₂ := lt_of_lt_of_le hm₁_pos hm
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [zero_div, sub_zero, bennettRate_neg_one, mul_one]; exact hm
  · rw [bennettRate_def, bennettRate_def,
      show 1 + -(1 - t / m₁) = t / m₁ by ring, show 1 + -(1 - t / m₂) = t / m₂ by ring,
      show m₁ * (t / m₁ * Real.log (t / m₁) - -(1 - t / m₁)) = m₁ - t + t * Real.log (t / m₁) by
        field_simp [hm₁_pos.ne']; ring,
      show m₂ * (t / m₂ * Real.log (t / m₂) - -(1 - t / m₂)) = m₂ - t + t * Real.log (t / m₂) by
        field_simp [hm₂_pos.ne']; ring]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm₂_pos hm₁_pos)
    have hlog_pos : 0 ≤ Real.log (m₂ / m₁) := Real.log_nonneg ((one_le_div hm₁_pos).mpr hm)
    have hmul : t * Real.log (m₂ / m₁) ≤ m₂ - m₁ := by
      calc t * Real.log (m₂ / m₁) ≤ m₁ * Real.log (m₂ / m₁) := by gcongr
        _ ≤ m₁ * (m₂ / m₁ - 1) := by gcongr
        _ = m₂ - m₁ := by field_simp [hm₁_pos.ne']
    have hlog_diff : Real.log (t / m₁) - Real.log (t / m₂) = Real.log (m₂ / m₁) := by
      rw [← Real.log_div (div_pos ht_pos hm₁_pos).ne' (div_pos ht_pos hm₂_pos).ne']
      congr 1; field_simp [hm₁_pos.ne', hm₂_pos.ne', ht_pos.ne']
    linarith [show t * Real.log (t / m₁) - t * Real.log (t / m₂) = t * Real.log (m₂ / m₁) by
      rw [← mul_sub, hlog_diff]]

private lemma measureReal_sum_le_le_exp_bennettRate_of_le_sum_integral {Ω ι : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ} {s : Finset ι}
    (h_indep : iIndepFun X μ) (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    {t m_low : ℝ} (ht : 0 ≤ t) (hm_pos : 0 < m_low) (htm : t ≤ m_low)
    (hle : m_low ≤ ∑ i ∈ s, μ[X i]) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ t} ≤ Real.exp (-m_low * bennettRate (-(1 - t / m_low))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set m : ℝ := ∑ i ∈ s, μ[X i]; have hm : 0 < m := lt_of_lt_of_le hm_pos hle
  rcases htm.eq_or_lt with rfl | htm_lt
  · simp [div_self hm_pos.ne', bennettRate_zero, measureReal_le_one]
  · rcases ht.eq_or_lt with rfl | ht_pos
    · have h0 := h_indep.measureReal_sum_le_zero_le_exp_neg hX h01
      simp only [zero_div, sub_zero, bennettRate_neg_one, mul_one]
      exact h0.trans (Real.exp_le_exp.mpr (by linarith))
    · have hδ0 : 0 ≤ 1 - t / m := sub_nonneg.mpr ((div_le_one hm).mpr (htm.trans hle))
      have hδ1 : 1 - t / m < 1 := by have : 0 < t / m := div_pos ht_pos hm; linarith
      have hch := h_indep.measureReal_sum_le_one_sub_mul_le_exp_bennettRate hX h01 hδ0 hδ1
      rw [show (1 - (1 - t / m)) * m = t by field_simp [hm.ne']; ring] at hch
      exact hch.trans (Real.exp_le_exp.mpr
        (by linarith [mul_bennettRate_lower_mono ht htm hle hm_pos]))

/-- For an admissible SCSBM sequence, `|U_n|` is eventually bounded above by `2 * n ^ (1 - α)`. -/
lemma admissible_card_unrevealedSet_eventually_le {α : ℝ}
    {Rseq : (n : ℕ) → Finset (Fin n)} {labSeq : (n : ℕ) → Fin n → Bool}
    (hadm : IsAdmissibleSCBMSeq α Rseq labSeq) :
    ∀ᶠ m : ℕ in atTop,
      ((unrevealedSet (Rseq (2 * m + 2))).card : ℝ) ≤ 2 * (2 * m + 2 : ℝ) ^ (1 - α) := by
  filter_upwards [hadm.unrevealed_asymp.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))]
    with m hm
  exact (div_lt_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mp hm |>.le

/-- For an admissible SCSBM sequence, the revealed fraction `|R_n| / n` converges to `1`. -/
lemma admissible_tendsto_card_seeds_div {α : ℝ}
    {Rseq : (n : ℕ) → Finset (Fin n)} {labSeq : (n : ℕ) → Fin n → Bool}
    (hadm : IsAdmissibleSCBMSeq α Rseq labSeq) :
    Tendsto (fun m : ℕ ↦ ((Rseq (2 * m + 2)).card : ℝ) / (2 * m + 2 : ℝ)) atTop (nhds 1) := by
  have hpow : Tendsto (fun m : ℕ ↦ (2 * m + 2 : ℝ) ^ (-α)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hadm.alpha_mem.1).comp tendsto_atTop_two_mul_add_two
  have hU_div : Tendsto (fun m : ℕ ↦
      ((unrevealedSet (Rseq (2 * m + 2))).card : ℝ) / (2 * m + 2 : ℝ)) atTop (nhds 0) := by
    rw [show (fun m : ℕ ↦ ((unrevealedSet (Rseq (2 * m + 2))).card : ℝ) / (2 * m + 2 : ℝ)) =
        fun m ↦ (((unrevealedSet (Rseq (2 * m + 2))).card : ℝ) /
          ((2 * m + 2 : ℝ) ^ (1 - α))) * (2 * m + 2 : ℝ) ^ (-α) by
      ext m; have hn : 0 < (2 * m + 2 : ℝ) := by positivity
      have hexp : (2 * m + 2 : ℝ) ^ (1 - α) * (2 * m + 2 : ℝ) ^ α = (2 * m + 2 : ℝ) := by
        rw [← Real.rpow_add hn, sub_add_cancel, Real.rpow_one]
      rw [Real.rpow_neg hn.le, ← one_div, div_mul_div_comm, mul_one, hexp]]
    simpa using hadm.unrevealed_asymp.mul hpow
  rw [show (fun m : ℕ ↦ ((Rseq (2 * m + 2)).card : ℝ) / (2 * m + 2 : ℝ)) =
      fun m ↦ 1 - ((unrevealedSet (Rseq (2 * m + 2))).card : ℝ) / (2 * m + 2 : ℝ) by
    ext m; have hcard := card_unrevealedSet (Rseq (2 * m + 2))
    have hle : (Rseq (2 * m + 2)).card ≤ Fintype.card (Fin (2 * m + 2)) := Finset.card_le_univ _
    have hn : (2 * m + 2 : ℝ) ≠ 0 := by positivity
    rw [Fintype.card_fin] at hcard hle
    have hcast : ((unrevealedSet (Rseq (2 * m + 2))).card : ℝ) =
        (2 * m + 2 : ℝ) - ((Rseq (2 * m + 2)).card : ℝ) := by
      rw [hcard, Nat.cast_sub hle]; push_cast; ring
    rw [hcast, sub_div, div_self hn]; ring]
  simpa using tendsto_const_nhds.sub hU_div

end Helpers

/-! ### 2. Disjoint-block independence and finite-`n` false-overlap tail -/

section FalseScoreConcentration

/-- Indicator `1_{(graphA ω).Adj u r ∧ (graphB π ω).Adj (π w) (π r)}` on `SCBMOmega V`. -/
noncomputable def falsePairInd {V : Type*} (π : Equiv.Perm V) (u w r : V) (ω : SCBMOmega V) :
    ℝ := by
  classical
  exact if (graphA ω).Adj u r ∧ (graphB π ω).Adj (π w) (π r) then 1 else 0

lemma falsePairInd_def {V : Type*} (π : Equiv.Perm V) (u w r : V) (ω : SCBMOmega V) :
    falsePairInd π u w r ω = by
      classical
      exact if (graphA ω).Adj u r ∧ (graphB π ω).Adj (π w) (π r) then 1 else 0 := rfl

private lemma falsePairInd_mem_Icc {V : Type*} (π : Equiv.Perm V) (u w r : V) (ω : SCBMOmega V) :
    falsePairInd π u w r ω ∈ Set.Icc (0 : ℝ) 1 := by
  rw [falsePairInd_def]; split_ifs <;> norm_num

private lemma measurable_falsePairInd {V : Type*} (π : Equiv.Perm V) (u w r : V) :
    Measurable (falsePairInd π u w r : SCBMOmega V → ℝ) := by
  classical
  exact measurable_ite_one_zero
    ((measurableSet_adj_graphA u r).inter (measurableSet_adj_graphB π (π w) (π r)))

private lemma ne_of_mem_unrevealed_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {R S : Finset V} (hS : S ⊆ unrevealedSet R) {u r : V} (hu : u ∈ S) (hr : r ∈ R) :
    u ≠ r := fun heq ↦ (mem_unrevealedSet R u).mp (hS hu) (heq ▸ hr)

private noncomputable def falseScoreBlock {V : Type*} [Fintype V] [DecidableEq V]
    {R S : Finset V} (hS : S ⊆ unrevealedSet R) (w : S → V) (x : S × R) :
    Finset (EdgeIndex V) := by
  classical
  exact if hwr : w x.1 ≠ x.2.1 then
    {mkEdgeIndex (ne_of_mem_unrevealed_of_mem hS x.1.2 x.2.2), mkEdgeIndex hwr}
  else {mkEdgeIndex (ne_of_mem_unrevealed_of_mem hS x.1.2 x.2.2)}

private lemma mem_falseScoreBlock_A {V : Type*} [Fintype V] [DecidableEq V]
    {R S : Finset V} (hS : S ⊆ unrevealedSet R) (w : S → V) (x : S × R) :
    mkEdgeIndex (ne_of_mem_unrevealed_of_mem hS x.1.2 x.2.2) ∈ falseScoreBlock hS w x := by
  unfold falseScoreBlock; split_ifs <;> simp

private lemma mem_falseScoreBlock_B {V : Type*} [Fintype V] [DecidableEq V]
    {R S : Finset V} (hS : S ⊆ unrevealedSet R) (w : S → V) (x : S × R) (hwr : w x.1 ≠ x.2.1) :
    mkEdgeIndex hwr ∈ falseScoreBlock hS w x := by
  unfold falseScoreBlock; rw [dite_eq_left hwr]; simp

private lemma mem_falseScoreBlock_iff {V : Type*} [Fintype V] [DecidableEq V]
    {R S : Finset V} (hS : S ⊆ unrevealedSet R) (w : S → V) (x : S × R) (e : EdgeIndex V) :
    e ∈ falseScoreBlock hS w x ↔
      e = mkEdgeIndex (ne_of_mem_unrevealed_of_mem hS x.1.2 x.2.2) ∨
        ∃ h : w x.1 ≠ x.2.1, e = mkEdgeIndex h := by
  unfold falseScoreBlock; by_cases hwr : w x.1 ≠ x.2.1
  · rw [dite_eq_left hwr]; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ h.elim Or.inl fun he ↦ Or.inr ⟨hwr, he⟩,
      fun h ↦ h.elim Or.inl fun ⟨_, he⟩ ↦ Or.inr he⟩
  · rw [dite_eq_right hwr, Finset.mem_singleton]
    exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨hw, _⟩ ↦ absurd hw hwr⟩

private lemma falseScoreBlock_pairwise_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {R S : Finset V} (hS : S ⊆ unrevealedSet R) {w : S → V}
    (hw_ne : ∀ u₁ u₂ : S, u₁.1 ≠ w u₂) (hw_inj : Function.Injective w)
    (hw_rest : (∀ u : S, w u ∈ unrevealedSet R) ∨ ∀ u₁ u₂ : S, u₁ = u₂) :
    Pairwise (fun x₁ x₂ : S × R ↦
      Disjoint (falseScoreBlock hS w x₁) (falseScoreBlock hS w x₂)) := by
  classical
  rintro ⟨u₁, r₁⟩ ⟨u₂, r₂⟩ hne
  have hu₁R := (mem_unrevealedSet R u₁.1).mp (hS u₁.2)
  have hu₂R := (mem_unrevealedSet R u₂.1).mp (hS u₂.2)
  refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
  rw [mem_falseScoreBlock_iff] at he₁ he₂
  rcases he₁ with rfl | ⟨hw1, rfl⟩
  · rcases he₂ with heq | ⟨_, heq⟩ <;> rw [mkEdgeIndex_eq_iff] at heq <;>
      rcases heq with ⟨hu, hr⟩ | ⟨hu, _⟩
    · exact hne (Prod.ext (Subtype.ext hu) (Subtype.ext hr))
    · exact hu₁R (hu ▸ r₂.2)
    · exact hw_ne u₁ u₂ hu
    · exact hu₁R (hu ▸ r₂.2)
  · rcases he₂ with heq | ⟨_, heq⟩ <;> rw [mkEdgeIndex_eq_iff] at heq
    · rcases heq with ⟨hwu, _⟩ | ⟨_, hr⟩
      · exact hw_ne u₂ u₁ hwu.symm
      · exact hu₂R (hr.symm ▸ r₁.2)
    · rcases heq with ⟨hwu, hr⟩ | ⟨hw1r2, hr1w2⟩
      · exact hne (Prod.ext (hw_inj hwu) (Subtype.ext hr))
      · rcases hw_rest with hw_unrev | hsub
        · exact ((mem_unrevealedSet R (w u₁)).mp (hw_unrev u₁)) (hw1r2 ▸ r₂.2)
        · have hu_eq : u₁ = u₂ := hsub u₁ u₂; subst hu_eq; exact hw1 hr1w2.symm

/-- Mutual independence of the false-overlap indicator family
`(u, r) ↦ 1_{A(u, r) ∧ B(π(w u), π r)}` under `scbmModelMeasure` whenever `{u, w u}` are
pairwise disjoint and either `w` maps into `U` or `S` is a subsingleton. -/
lemma iIndepFun_falseScore_indicators_general {V : Type*} [Fintype V] [DecidableEq V]
    (a b : ℝ) (s : unitInterval) (lab : V → Bool) (R : Finset V) (π : Equiv.Perm V)
    {S : Finset V} (hS : S ⊆ unrevealedSet R) (w : S → V)
    (hw_ne : ∀ u₁ u₂ : S, u₁.1 ≠ w u₂) (hw_inj : Function.Injective w)
    (hw_rest : (∀ u : S, w u ∈ unrevealedSet R) ∨ ∀ u₁ u₂ : S, u₁ = u₂) :
    iIndepFun (fun (x : S × R) (ω : SCBMOmega V) ↦ falsePairInd π x.1.1 (w x.1) x.2.1 ω)
      (scbmModelMeasure a b s lab) := by
  classical
  let B : S × R → Finset (EdgeIndex V) := falseScoreBlock hS w
  have hB := falseScoreBlock_pairwise_disjoint hS hw_ne hw_inj hw_rest
  let g : ∀ x : S × R, (B x → Bool × Bool × Bool) → ℝ := fun x f ↦
    let eA : B x := ⟨mkEdgeIndex (ne_of_mem_unrevealed_of_mem hS x.1.2 x.2.2),
      mem_falseScoreBlock_A hS w x⟩
    if hwr : w x.1 ≠ x.2.1 then
      let eB : B x := ⟨mkEdgeIndex hwr, mem_falseScoreBlock_B hS w x hwr⟩
      if (f eA).1 = true ∧ (f eA).2.1 = true ∧ (f eB).1 = true ∧ (f eB).2.2 = true then 1 else 0
    else 0
  have hind := iIndepFun_disjointBlocks_scbmBaseMeasure (edgeProb (Fintype.card V) a b lab) s hB g
    fun _ ↦ Measurable.of_discrete
  have heq : (fun (x : S × R) (ω : SCBMOmega V) ↦ g x (fun e : B x ↦ ω e.1)) =
      fun x ω ↦ falsePairInd π x.1.1 (w x.1) x.2.1 ω := by
    ext ⟨u, r⟩ ω
    have hur : u.1 ≠ r.1 := ne_of_mem_unrevealed_of_mem hS u.2 r.2
    dsimp [g, falsePairInd]; by_cases hwr : w u ≠ r.1
    · rw [dite_eq_left hwr]
      simp only [graphA_adj_of_ne ω hur, graphB_adj_perm, graphBPrime_adj_of_ne ω hwr, and_assoc]
    · rw [dite_eq_right hwr]
      have hnot : ¬ (graphBPrime ω).Adj (w u) r.1 := by
        rw [not_not.mp hwr]; exact (graphBPrime ω).loopless.irrefl r.1
      simp [hnot]
  rw [scbmModelMeasure_def, ← heq]; exact hind

/-- Mutual independence of the false-overlap indicator family
`(u, r) ↦ 1_{A(u, r) ∧ B(π(w u), π r)}` under `scbmModelMeasure` for disjoint pairs `{u, w u}`
inside `unrevealedSet R`. -/
lemma iIndepFun_falseScore_indicators {V : Type*} [Fintype V] [DecidableEq V]
    (a b : ℝ) (s : unitInterval) (lab : V → Bool) (R : Finset V) (π : Equiv.Perm V)
    {S : Finset V} (hS : S ⊆ unrevealedSet R) (w : S → V)
    (hw_mem : ∀ u : S, w u ∈ unrevealedSet R) (hw_ne : ∀ u : S, w u ≠ u.1)
    (hw_disj : ∀ u₁ u₂ : S, u₁ ≠ u₂ → Disjoint ({u₁.1, w u₁} : Finset V) {u₂.1, w u₂}) :
    iIndepFun (fun (x : S × R) (ω : SCBMOmega V) ↦ falsePairInd π x.1.1 (w x.1) x.2.1 ω)
      (scbmModelMeasure a b s lab) :=
  iIndepFun_falseScore_indicators_general a b s lab R π hS w
    (fun u₁ u₂ heq ↦ by
      by_cases hu : u₁ = u₂
      · subst hu; exact hw_ne u₁ heq.symm
      · exact Finset.disjoint_left.mp (hw_disj u₁ u₂ hu)
          (Finset.mem_insert_self _ _) (by simp [heq]))
    (fun u₁ u₂ heq ↦ by
      by_contra hu; exact Finset.disjoint_left.mp (hw_disj u₁ u₂ hu)
        (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))) (by simp [heq]))
    (Or.inl hw_mem)

/-- Mutual independence of the overlap-score pairs
`u ↦ (overlapScore A B R π u (π (w u)), overlapScore A B R π u (π u))` across disjoint vertex
pairs `{u, w u} ⊆ U`. -/
lemma iIndepFun_overlapScore_pairs_of_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (a b : ℝ) (s : unitInterval) (lab : V → Bool) (R : Finset V) (π : Equiv.Perm V)
    {S : Finset V} (hS : S ⊆ unrevealedSet R) (w : S → V)
    (hw_mem : ∀ u : S, w u ∈ unrevealedSet R) (_hw_ne : ∀ u : S, w u ≠ u.1)
    (hw_disj : ∀ u₁ u₂ : S, u₁ ≠ u₂ → Disjoint ({u₁.1, w u₁} : Finset V) {u₂.1, w u₂}) :
    iIndepFun (fun (u : S) (ω : SCBMOmega V) ↦
      (overlapScore (graphA ω) (graphB π ω) R π u.1 (π (w u)),
       overlapScore (graphA ω) (graphB π ω) R π u.1 (π u.1)))
      (scbmModelMeasure a b s lab) := by
  classical
  have hwr : ∀ u : S, ∀ r : R, w u ≠ r.1 := fun u r ↦
    ne_of_mem_unrevealed_of_mem (Finset.singleton_subset_iff.mpr (hw_mem u))
      (Finset.mem_singleton_self _) r.2
  let B : S → Finset (EdgeIndex V) := fun u ↦
    R.attach.biUnion fun r ↦
      {mkEdgeIndex (ne_of_mem_unrevealed_of_mem hS u.2 r.2), mkEdgeIndex (hwr u r)}
  have hB : Pairwise fun u₁ u₂ : S ↦ Disjoint (B u₁) (B u₂) := fun u₁ u₂ hne ↦ by
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    simp only [B, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_insert,
      Finset.mem_singleton] at he₁ he₂
    rcases he₁ with ⟨r₁, rfl | rfl⟩ <;> rcases he₂ with ⟨r₂, heq | heq⟩ <;>
      rw [mkEdgeIndex_eq_iff] at heq <;> rcases heq with ⟨hx, _⟩ | ⟨hx, _⟩
    · exact Finset.disjoint_left.mp (hw_disj u₁ u₂ hne)
        (Finset.mem_insert_self u₁.1 _) (by simp [hx])
    · exact ((mem_unrevealedSet R u₁.1).mp (hS u₁.2)) (hx ▸ r₂.2)
    · exact Finset.disjoint_left.mp (hw_disj u₁ u₂ hne)
        (Finset.mem_insert_self u₁.1 _)
        (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hx)))
    · exact ((mem_unrevealedSet R u₁.1).mp (hS u₁.2)) (hx ▸ r₂.2)
    · exact Finset.disjoint_left.mp (hw_disj u₁ u₂ hne)
        (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
        (Finset.mem_insert.mpr (Or.inl hx))
    · exact ((mem_unrevealedSet R (w u₁)).mp (hw_mem u₁)) (hx ▸ r₂.2)
    · exact Finset.disjoint_left.mp (hw_disj u₁ u₂ hne)
        (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
        (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hx)))
    · exact ((mem_unrevealedSet R (w u₁)).mp (hw_mem u₁)) (hx ▸ r₂.2)
  have hmemA : ∀ (u : S) (r : R),
      mkEdgeIndex (ne_of_mem_unrevealed_of_mem hS u.2 r.2) ∈ B u := fun u r ↦ by
    simp only [B, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_insert,
      Finset.mem_singleton]; exact ⟨r, Or.inl rfl⟩
  have hmemB : ∀ (u : S) (r : R), mkEdgeIndex (hwr u r) ∈ B u := fun u r ↦ by
    simp only [B, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_insert,
      Finset.mem_singleton]; exact ⟨r, Or.inr rfl⟩
  let g : ∀ u : S, (B u → Bool × Bool × Bool) → ℕ × ℕ := fun u f ↦
    (∑ r : R, if (f ⟨_, hmemA u r⟩).1 = true ∧ (f ⟨_, hmemA u r⟩).2.1 = true ∧
        (f ⟨_, hmemB u r⟩).1 = true ∧ (f ⟨_, hmemB u r⟩).2.2 = true then 1 else 0,
     ∑ r : R, if (f ⟨_, hmemA u r⟩).1 = true ∧ (f ⟨_, hmemA u r⟩).2.1 = true ∧
        (f ⟨_, hmemA u r⟩).2.2 = true then 1 else 0)
  have hind := iIndepFun_disjointBlocks_scbmBaseMeasure (edgeProb (Fintype.card V) a b lab) s hB g
    fun _ ↦ Measurable.of_discrete
  have heq : (fun (u : S) (ω : SCBMOmega V) ↦ g u (fun e : B u ↦ ω e.1)) =
      fun u ω ↦ (overlapScore (graphA ω) (graphB π ω) R π u.1 (π (w u)),
        overlapScore (graphA ω) (graphB π ω) R π u.1 (π u.1)) := by
    ext u ω <;> simp only [g, overlapScore_eq_card_filter, Finset.card_filter,
        ← Finset.sum_attach R]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [graphA_adj_of_ne ω (ne_of_mem_unrevealed_of_mem hS u.2 r.2), graphB_adj_perm,
        graphBPrime_adj_of_ne ω (hwr u r), and_assoc]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hur := ne_of_mem_unrevealed_of_mem hS u.2 r.2
      simp only [graphA_adj_of_ne ω hur, graphB_adj_perm, graphBPrime_adj_of_ne ω hur]
      have hiff : ((ω (mkEdgeIndex hur)).1 = true ∧ (ω (mkEdgeIndex hur)).2.1 = true ∧
          (ω (mkEdgeIndex hur)).2.2 = true) ↔
          (((ω (mkEdgeIndex hur)).1 = true ∧ (ω (mkEdgeIndex hur)).2.1 = true) ∧
            ((ω (mkEdgeIndex hur)).1 = true ∧ (ω (mkEdgeIndex hur)).2.2 = true)) := by tauto
      rw [if_congr hiff rfl rfl]
  rw [scbmModelMeasure_def, ← heq]; exact hind

private lemma integral_falsePairInd_le {V : Type*} [Fintype V] [DecidableEq V]
    (π : Equiv.Perm V) (lab : V → Bool) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (s : unitInterval) {u w r : V} (hur : u ≠ r) (hwu : w ≠ u) :
    ∫ ω, falsePairInd π u w r ω ∂(scbmModelMeasure a b s lab) ≤
      ((max a b * Real.log (Fintype.card V) / Fintype.card V) * (s : ℝ)) ^ 2 := by
  classical
  have hmeas : MeasurableSet
      {ω : SCBMOmega V | (graphA ω).Adj u r ∧ (graphB π ω).Adj (π w) (π r)} :=
    (measurableSet_adj_graphA u r).inter (measurableSet_adj_graphB π (π w) (π r))
  dsimp [falsePairInd]; rw [integral_ite_one_zero (scbmModelMeasure a b s lab) hmeas]
  by_cases hwr : w = r
  · subst hwr
    rw [show {ω : SCBMOmega V | (graphA ω).Adj u w ∧ (graphB π ω).Adj (π w) (π w)} = ∅ by
      ext ω; simp, measureReal_empty]; positivity
  · have hwr' : π.symm (π w) ≠ r := by simpa using hwr
    rw [scbmModelMeasure_def, scbmBaseMeasure_real_adj_graphA_and_graphB_of_ne _ s π hur
      hwr' (π.injective.ne hwu)]
    have hm1 := mul_le_mul_of_nonneg_right (edgeProb_coe_le_max (Fintype.card V) ha hb lab
      (mkEdgeIndex hur)) (unitInterval.nonneg s)
    have hm2 := mul_le_mul_of_nonneg_right (edgeProb_coe_le_max (Fintype.card V) ha hb lab
      (mkEdgeIndex hwr')) (unitInterval.nonneg s)
    have hq1 : 0 ≤ (edgeProb (Fintype.card V) a b lab (mkEdgeIndex hur) : ℝ) * (s : ℝ) :=
      mul_nonneg (unitInterval.nonneg _) (unitInterval.nonneg _)
    have hq2 : 0 ≤ (edgeProb (Fintype.card V) a b lab (mkEdgeIndex hwr') : ℝ) * (s : ℝ) :=
      mul_nonneg (unitInterval.nonneg _) (unitInterval.nonneg _)
    exact (mul_le_mul hm1 hm2 hq2 (hq1.trans hm1)).trans_eq (by ring)

private lemma sum_falsePairInd_eq_sum_overlapScore {V : Type*}
    (R : Finset V) (π : Equiv.Perm V) (S : Finset V) (w : S → V) (ω : SCBMOmega V) :
    (∑ x : S × R, falsePairInd π x.1.1 (w x.1) x.2.1 ω) =
      ∑ u : S, (overlapScore (graphA ω) (graphB π ω) R π u.1 (π (w u)) : ℝ) := by
  classical
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [overlapScore_eq_sum (graphA ω) (graphB π ω) R π u.1 (π (w u)), ← Finset.sum_attach R]
  exact Finset.sum_congr rfl fun r _ ↦ (falsePairInd_def π u.1 (w u) r.1 ω).trans rfl

private lemma falseScore_sum_upper_tail_general {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) (π : Equiv.Perm V) (lab : V → Bool) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (s : unitInterval) {S : Finset V} (hS : S ⊆ unrevealedSet R) (w : S → V)
    (hw_ne : ∀ u₁ u₂ : S, u₁.1 ≠ w u₂) (hw_inj : Function.Injective w)
    (hw_rest : (∀ u : S, w u ∈ unrevealedSet R) ∨ ∀ u₁ u₂ : S, u₁ = u₂)
    {t M : ℝ} (ht : 0 < t)
    (hM_bound : (S.card * R.card : ℝ) *
      ((max a b * Real.log (Fintype.card V) / Fintype.card V) * (s : ℝ)) ^ 2 ≤ M)
    (hMt : M ≤ t) :
    (scbmModelMeasure a b s lab).real
      {ω | t ≤ ∑ u : S, (overlapScore (graphA ω) (graphB π ω) R π u.1 (π (w u)) : ℝ)} ≤
      if M = 0 then 0 else Real.exp (-M * bennettRate (t / M - 1)) := by
  have hind := iIndepFun_falseScore_indicators_general a b s lab R π hS w hw_ne hw_inj hw_rest
  have hmeas : ∀ x ∈ (Finset.univ : Finset (S × R)),
      AEMeasurable (fun ω ↦ falsePairInd π x.1.1 (w x.1) x.2.1 ω) (scbmModelMeasure a b s lab) :=
    fun x _ ↦ (measurable_falsePairInd π x.1.1 (w x.1) x.2.1).aemeasurable
  have h01 : ∀ x ∈ (Finset.univ : Finset (S × R)), ∀ᵐ ω ∂(scbmModelMeasure a b s lab),
      falsePairInd π x.1.1 (w x.1) x.2.1 ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun x _ ↦ Filter.Eventually.of_forall fun ω ↦ falsePairInd_mem_Icc π x.1.1 (w x.1) x.2.1 ω
  have hle_sum : ∑ x ∈ (Finset.univ : Finset (S × R)),
      (scbmModelMeasure a b s lab)[fun ω ↦ falsePairInd π x.1.1 (w x.1) x.2.1 ω] ≤ M := by
    refine le_trans ?_ hM_bound
    calc ∑ x ∈ (Finset.univ : Finset (S × R)),
          (scbmModelMeasure a b s lab)[fun ω ↦ falsePairInd π x.1.1 (w x.1) x.2.1 ω]
        ≤ ∑ _x ∈ (Finset.univ : Finset (S × R)),
            ((max a b * Real.log (Fintype.card V) / Fintype.card V) * (s : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun x _ ↦ integral_falsePairInd_le π lab ha hb s
            (ne_of_mem_unrevealed_of_mem hS x.1.2 x.2.2) (hw_ne x.1 x.1).symm
      _ = (S.card * R.card : ℝ) *
            ((max a b * Real.log (Fintype.card V) / Fintype.card V) * (s : ℝ)) ^ 2 := by
          simp [Fintype.card_prod, Fintype.card_coe]
  rw [show {ω : SCBMOmega V |
      t ≤ ∑ u : S, (overlapScore (graphA ω) (graphB π ω) R π u.1 (π (w u)) : ℝ)} =
      {ω : SCBMOmega V | t ≤ ∑ x ∈ (Finset.univ : Finset (S × R)),
        falsePairInd π x.1.1 (w x.1) x.2.1 ω} by ext ω; simp [sum_falsePairInd_eq_sum_overlapScore]]
  rcases (le_trans (by positivity) hM_bound : 0 ≤ M).eq_or_lt with hM0 | hM_pos
  · rw [ite_eq_left_iff.mpr (fun hne ↦ absurd hM0.symm hne)]
    have hsum0 : ∑ x ∈ (Finset.univ : Finset (S × R)),
        (scbmModelMeasure a b s lab)[fun ω ↦ falsePairInd π x.1.1 (w x.1) x.2.1 ω] = 0 :=
      le_antisymm (hle_sum.trans hM0.symm.le) (Finset.sum_nonneg fun x _ ↦
        integral_nonneg_of_ae ((h01 x (Finset.mem_univ x)).mono fun _ hω ↦ hω.1))
    exact (measureReal_sum_ge_eq_zero_of_sum_integral_eq_zero hmeas h01 hsum0 ht).le
  · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hM_pos.ne')]
    exact measureReal_sum_ge_le_exp_bennettRate_of_sum_integral_le hind hmeas h01 ht hMt hle_sum

/-- **Finite-`n` Bennett-rate upper tail for false overlap sums**: for any disjoint-pair family
`{(u, w u) : u ∈ S}` inside `U = V \ R` and threshold `t ≥ M > 0`, the upper tail is bounded by
`exp (-M * bennettRate (t / M - 1))` (and vanishes when `M = 0`). -/
theorem falseScore_sum_upper_tail_finite {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) (π : Equiv.Perm V) (lab : V → Bool) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (s : unitInterval) {S : Finset V} (hS : S ⊆ unrevealedSet R) (w : S → V)
    (hw_mem : ∀ u : S, w u ∈ unrevealedSet R) (hw_ne : ∀ u : S, w u ≠ u.1)
    (hw_disj : ∀ u₁ u₂ : S, u₁ ≠ u₂ → Disjoint ({u₁.1, w u₁} : Finset V) {u₂.1, w u₂})
    {t : ℝ} (ht : 0 < t)
    (hM : (S.card * R.card : ℝ) *
      ((max a b * Real.log (Fintype.card V) / Fintype.card V) * (s : ℝ)) ^ 2 ≤ t) :
    (scbmModelMeasure a b s lab).real
      {ω | t ≤ ∑ u : S, (overlapScore (graphA ω) (graphB π ω) R π u.1 (π (w u)) : ℝ)} ≤
      let M := (S.card * R.card : ℝ) *
        ((max a b * Real.log (Fintype.card V) / Fintype.card V) * (s : ℝ)) ^ 2
      if M = 0 then 0 else Real.exp (-M * bennettRate (t / M - 1)) := by
  have hw_ne2 : ∀ u₁ u₂ : S, u₁.1 ≠ w u₂ := fun u₁ u₂ heq ↦ by
    by_cases hu : u₁ = u₂
    · subst hu; exact hw_ne u₁ heq.symm
    · exact Finset.disjoint_left.mp (hw_disj u₁ u₂ hu) (Finset.mem_insert_self _ _) (by simp [heq])
  have hw_inj : Function.Injective w := fun u₁ u₂ heq ↦ by
    by_contra hu
    exact Finset.disjoint_left.mp (hw_disj u₁ u₂ hu)
      (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))) (by simp [heq])
  exact falseScore_sum_upper_tail_general R π lab ha hb s hS w hw_ne2 hw_inj (Or.inl hw_mem) ht
    le_rfl hM

end FalseScoreConcentration

/-! ### 3. Single-pair false-overlap upper tail -/

section FalseScoreSingleton

/-- **Finite-`n` single-pair false-overlap upper tail**: holds for *every* `u ∈ U` and *every*
false candidate `v ≠ π u`, with expectation majorant `M = n * (max(a, b) (log n / n) s)^2`. -/
theorem falseScore_upper_tail_explicit {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) (π : Equiv.Perm V) (lab : V → Bool) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (s : unitInterval) {u v : V} (hu : u ∈ unrevealedSet R) (hv : v ≠ π u)
    {t : ℝ} (ht : 0 < t)
    (hM : (Fintype.card V : ℝ) *
      ((max a b * Real.log (Fintype.card V) / Fintype.card V) * (s : ℝ)) ^ 2 ≤ t) :
    (scbmModelMeasure a b s lab).real
      {ω | t ≤ (overlapScore (graphA ω) (graphB π ω) R π u v : ℝ)} ≤
      let M := (Fintype.card V : ℝ) *
        ((max a b * Real.log (Fintype.card V) / Fintype.card V) * (s : ℝ)) ^ 2
      if M = 0 then 0 else Real.exp (-M * bennettRate (t / M - 1)) := by
  let S : Finset V := {u}
  have hw_ne : ∀ u₁ u₂ : S, u₁.1 ≠ (fun _ : S ↦ π.symm v) u₂ := fun u₁ _ heq ↦
    hv (by rw [← Finset.mem_singleton.mp u₁.2, heq, π.apply_symm_apply])
  have hw_sub : ∀ u₁ u₂ : S, u₁ = u₂ := fun u₁ u₂ ↦
    Subtype.ext ((Finset.mem_singleton.mp u₁.2).trans (Finset.mem_singleton.mp u₂.2).symm)
  have hM_bound : (S.card * R.card : ℝ) *
      ((max a b * Real.log (Fintype.card V) / Fintype.card V) * (s : ℝ)) ^ 2 ≤
      (Fintype.card V : ℝ) *
        ((max a b * Real.log (Fintype.card V) / Fintype.card V) * (s : ℝ)) ^ 2 := by
    have hR : (R.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Finset.card_le_univ R
    simp only [S, Finset.card_singleton, Nat.cast_one, one_mul]; gcongr
  have heq_set : {ω : SCBMOmega V | t ≤ (overlapScore (graphA ω) (graphB π ω) R π u v : ℝ)} =
      {ω : SCBMOmega V |
        t ≤ ∑ x : S, (overlapScore (graphA ω) (graphB π ω) R π x.1 (π (π.symm v)) : ℝ)} := by
    ext ω
    have hsum : (∑ x : S, (overlapScore (graphA ω) (graphB π ω) R π x.1 (π (π.symm v)) : ℝ)) =
        (overlapScore (graphA ω) (graphB π ω) R π u v : ℝ) := by
      have huniv : (Finset.univ : Finset S) = {⟨u, Finset.mem_singleton_self u⟩} := by
        ext ⟨x, hx⟩
        simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        exact Finset.mem_singleton.mp hx
      rw [huniv, Finset.sum_singleton]; simp only [Equiv.apply_symm_apply]
    simp only [Set.mem_ofPred_eq, hsum]
  rw [heq_set]
  exact falseScore_sum_upper_tail_general R π lab ha hb s (Finset.singleton_subset_iff.mpr hu)
    (fun _ ↦ π.symm v) hw_ne (fun u₁ u₂ _ ↦ hw_sub u₁ u₂) (Or.inr hw_sub) ht hM_bound hM

/-- **Asymptotic false-overlap upper tail**: for any `a, b > 0`, `s ∈ [0, 1]`, `ε > 0`, and
`δ > 0`, eventually in `n` (uniformly over all permutations `π`, all `u ∈ U_n`, and all
`v ≠ π u`), `P(S(u, v) ≥ ε log n) ≤ n ^ (-(ε - δ) log n)`. -/
theorem falseScore_upper_tail
    (Rseq : (n : ℕ) → Finset (Fin n)) (labSeq : (n : ℕ) → Fin n → Bool)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : unitInterval)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (π : Equiv.Perm (Fin n)) (u : Fin n), u ∈ unrevealedSet (Rseq n) →
      ∀ (v : Fin n), v ≠ π u →
      (scbmModelMeasure a b s (labSeq n)).real
        {ω | ε * Real.log n ≤ (overlapScore (graphA ω) (graphB π ω) (Rseq n) π u v : ℝ)} ≤
        (n : ℝ) ^ (-(ε - δ) * Real.log n) := by
  let C : ℝ := (max a b * (s : ℝ)) ^ 2
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_div : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      atTop (nhds 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog_atTop
  have hM_ev : ∀ᶠ n : ℕ in atTop, C * (Real.log (n : ℝ) / (n : ℝ)) ≤ ε :=
    ((by simpa using tendsto_log_div_id_nat.const_mul C :
      Tendsto (fun n : ℕ ↦ C * (Real.log (n : ℝ) / (n : ℝ))) atTop (nhds 0)).eventually
      (gt_mem_nhds hε)).mono fun _ h ↦ h.le
  have hrate_ev : ∀ᶠ n : ℕ in atTop,
      ε * (1 + Real.log (Real.log (n : ℝ)) - Real.log (ε / C)) ≤ δ * Real.log (n : ℝ) := by
    have hdiv_tend : Tendsto (fun n : ℕ ↦
        (ε * (1 + Real.log (Real.log (n : ℝ)) - Real.log (ε / C))) / Real.log (n : ℝ))
        atTop (nhds 0) := by
      rw [show (fun n : ℕ ↦
          (ε * (1 + Real.log (Real.log (n : ℝ)) - Real.log (ε / C))) / Real.log (n : ℝ)) =
          fun n : ℕ ↦ ε * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) +
            (ε * (1 - Real.log (ε / C))) / Real.log (n : ℝ) by ext n; ring]
      simpa using (hloglog_div.const_mul ε).add
        (tendsto_const_nhds (x := ε * (1 - Real.log (ε / C))).div_atTop hlog_atTop)
    filter_upwards [hdiv_tend.eventually (gt_mem_nhds hδ),
      hlog_atTop.eventually_gt_atTop 0] with n hn hln
    exact (div_lt_iff₀ hln).mp hn |>.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hM_ev.and ((eventually_ge_atTop 2).and hrate_ev))
  refine ⟨N, fun n hn π u hu v hv ↦ ?_⟩
  rcases hN n hn with ⟨hMle, hn2, hrate⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hM_eq : (Fintype.card (Fin n) : ℝ) *
      ((max a b * Real.log (Fintype.card (Fin n)) / Fintype.card (Fin n)) * (s : ℝ)) ^ 2 =
      C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) := by
    rw [Fintype.card_fin]; dsimp [C]; field_simp [hn_pos.ne']
  have hMt : (Fintype.card (Fin n) : ℝ) *
      ((max a b * Real.log (Fintype.card (Fin n)) / Fintype.card (Fin n)) * (s : ℝ)) ^ 2 ≤
      ε * Real.log (n : ℝ) := by
    rw [hM_eq, show C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) =
      (C * (Real.log (n : ℝ) / (n : ℝ))) * Real.log (n : ℝ) by ring]
    exact mul_le_mul_of_nonneg_right hMle hln_pos.le
  have hexp := falseScore_upper_tail_explicit (Rseq n) π (labSeq n) ha.le hb.le s hu hv
    (mul_pos hε hln_pos) hMt
  rw [Fintype.card_fin] at hexp
  rw [show (n : ℝ) ^ (-(ε - δ) * Real.log (n : ℝ)) = Real.exp (-(ε - δ) * (Real.log (n : ℝ)) ^ 2) by
    rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring]
  set M : ℝ := (n : ℝ) * ((max a b * Real.log (n : ℝ) / (n : ℝ)) * (s : ℝ)) ^ 2
  by_cases hM0 : M = 0
  · simp only [hM0, ↓reduceIte] at hexp; exact hexp.trans (Real.exp_pos _).le
  · simp only [hM0, ↓reduceIte] at hexp
    refine hexp.trans (Real.exp_le_exp.mpr ?_)
    have hM_pos : 0 < M := lt_of_le_of_ne (by positivity) (Ne.symm hM0)
    have hM_eq' : M = C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) := by
      dsimp [M, C]; field_simp [hn_pos.ne']
    have hC_pos : 0 < C := by
      by_contra hCle; push Not at hCle
      have hC0 : C = 0 := le_antisymm hCle (sq_nonneg _)
      rw [hC0, zero_mul, zero_div] at hM_eq'; exact hM0 hM_eq'
    have hben : -M * bennettRate (ε * Real.log (n : ℝ) / M - 1) ≤
        ε * Real.log (n : ℝ) - ε * Real.log (n : ℝ) * Real.log (ε * Real.log (n : ℝ) / M) := by
      rw [bennettRate_def,
        show 1 + (ε * Real.log (n : ℝ) / M - 1) = ε * Real.log (n : ℝ) / M by ring,
        show -M * ((ε * Real.log (n : ℝ) / M) * Real.log (ε * Real.log (n : ℝ) / M) -
          (ε * Real.log (n : ℝ) / M - 1)) =
          ε * Real.log (n : ℝ) - ε * Real.log (n : ℝ) * Real.log (ε * Real.log (n : ℝ) / M) - M by
          field_simp [hM_pos.ne']; ring]
      linarith
    have hdiv_eq : ε * Real.log (n : ℝ) / M = (ε / C) * ((n : ℝ) / Real.log (n : ℝ)) := by
      rw [hM_eq']; field_simp [hC_pos.ne', hln_pos.ne', hn_pos.ne']
    have hlog_eq : Real.log (ε * Real.log (n : ℝ) / M) =
        Real.log (ε / C) + (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ))) := by
      rw [hdiv_eq, Real.log_mul (div_pos hε hC_pos).ne' (div_pos hn_pos hln_pos).ne',
        Real.log_div hn_pos.ne' hln_pos.ne']
    have hmul_le := mul_le_mul_of_nonneg_left hrate hln_pos.le
    rw [hlog_eq] at hben; linarith

/-- Exponential form of `falseScore_upper_tail`:
`P(S(u, v) ≥ ε log n) ≤ exp (-(ε - δ) (log n)^2)`. -/
theorem falseScore_upper_tail_exp
    (Rseq : (n : ℕ) → Finset (Fin n)) (labSeq : (n : ℕ) → Fin n → Bool)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : unitInterval)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (π : Equiv.Perm (Fin n)) (u : Fin n), u ∈ unrevealedSet (Rseq n) →
      ∀ (v : Fin n), v ≠ π u →
      (scbmModelMeasure a b s (labSeq n)).real
        {ω | ε * Real.log n ≤ (overlapScore (graphA ω) (graphB π ω) (Rseq n) π u v : ℝ)} ≤
        Real.exp (-(ε - δ) * (Real.log n) ^ 2) := by
  obtain ⟨N, hN⟩ := falseScore_upper_tail Rseq labSeq ha hb s hε hδ
  refine ⟨max N 1, fun n hn π u hu v hv ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by have : 1 ≤ n := le_trans (le_max_right _ _) hn; positivity
  have h := hN n (le_trans (le_max_left _ _) hn) π u hu v hv
  rwa [Real.rpow_def_of_pos hn_pos, show Real.log n * (-(ε - δ) * Real.log n) =
    -(ε - δ) * (Real.log n) ^ 2 by ring] at h

end FalseScoreSingleton

/-! ### 4. True overlap score lower tail -/

section TrueScoreConcentration

/-- Indicator `1_{(graphA ω).Adj u r ∧ (graphB π ω).Adj (π u) (π r)}` on `SCBMOmega V`. -/
noncomputable def truePairInd {V : Type*} (π : Equiv.Perm V) (u r : V) (ω : SCBMOmega V) : ℝ := by
  classical
  exact if (graphA ω).Adj u r ∧ (graphB π ω).Adj (π u) (π r) then 1 else 0

lemma truePairInd_def {V : Type*} (π : Equiv.Perm V) (u r : V) (ω : SCBMOmega V) :
    truePairInd π u r ω = by
      classical
      exact if (graphA ω).Adj u r ∧ (graphB π ω).Adj (π u) (π r) then 1 else 0 := rfl

private lemma truePairInd_mem_Icc {V : Type*} (π : Equiv.Perm V) (u r : V) (ω : SCBMOmega V) :
    truePairInd π u r ω ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  dsimp [truePairInd]; split_ifs <;> norm_num

private lemma measurable_truePairInd {V : Type*} (π : Equiv.Perm V) (u r : V) :
    Measurable (truePairInd π u r : SCBMOmega V → ℝ) := by
  classical
  exact measurable_ite_one_zero
    ((measurableSet_adj_graphA u r).inter (measurableSet_adj_graphB π (π u) (π r)))

/-- Mutual independence of the true-overlap indicator family `(u, r) ↦ 1_{A(u, r) ∧ B(π u, π r)}`
across `S × R` for any subset `S ⊆ unrevealedSet R`. -/
lemma iIndepFun_trueScore_indicators {V : Type*} [Fintype V] [DecidableEq V]
    (a b : ℝ) (s : unitInterval) (lab : V → Bool) (R : Finset V) (π : Equiv.Perm V)
    {S : Finset V} (hS : S ⊆ unrevealedSet R) :
    iIndepFun (fun (x : S × R) (ω : SCBMOmega V) ↦ truePairInd π x.1.1 x.2.1 ω)
      (scbmModelMeasure a b s lab) := by
  classical
  let B : S × R → Finset (EdgeIndex V) := fun x ↦
    {mkEdgeIndex (ne_of_mem_unrevealed_of_mem hS x.1.2 x.2.2)}
  have hB : Pairwise fun x₁ x₂ : S × R ↦ Disjoint (B x₁) (B x₂) := fun x₁ x₂ hne ↦ by
    refine Finset.disjoint_singleton.mpr fun heq ↦ ?_
    rw [mkEdgeIndex_eq_iff] at heq; rcases heq with ⟨hu, hr⟩ | ⟨hu, _⟩
    · exact hne (Prod.ext (Subtype.ext hu) (Subtype.ext hr))
    · exact ((mem_unrevealedSet R x₁.1.1).mp (hS x₁.1.2)) (hu ▸ x₂.2.2)
  let g : ∀ x : S × R, (B x → Bool × Bool × Bool) → ℝ := fun x f ↦
    let e : B x := ⟨mkEdgeIndex (ne_of_mem_unrevealed_of_mem hS x.1.2 x.2.2),
      Finset.mem_singleton_self _⟩
    if (f e).1 = true ∧ (f e).2.1 = true ∧ (f e).2.2 = true then 1 else 0
  have hind := iIndepFun_disjointBlocks_scbmBaseMeasure (edgeProb (Fintype.card V) a b lab) s hB g
    fun _ ↦ Measurable.of_discrete
  have heq : (fun (x : S × R) (ω : SCBMOmega V) ↦ g x (fun e : B x ↦ ω e.1)) =
      fun x ω ↦ truePairInd π x.1.1 x.2.1 ω := by
    ext x ω; rcases x with ⟨u, r⟩
    have hur : u.1 ≠ r.1 := ne_of_mem_unrevealed_of_mem hS u.2 r.2
    dsimp [g, truePairInd]
    simp only [graphA_adj_of_ne ω hur, graphB_adj_perm, graphBPrime_adj_of_ne ω hur]
    have hiff : ((ω (mkEdgeIndex hur)).1 = true ∧ (ω (mkEdgeIndex hur)).2.1 = true ∧
        (ω (mkEdgeIndex hur)).2.2 = true) ↔
        (((ω (mkEdgeIndex hur)).1 = true ∧ (ω (mkEdgeIndex hur)).2.1 = true) ∧
          ((ω (mkEdgeIndex hur)).1 = true ∧ (ω (mkEdgeIndex hur)).2.2 = true)) := by tauto
    rw [if_congr hiff rfl rfl]
  rw [scbmModelMeasure_def, ← heq]; exact hind

private lemma sum_truePairInd_eq_sum_overlapScore {V : Type*}
    (R : Finset V) (π : Equiv.Perm V) (S : Finset V) (ω : SCBMOmega V) :
    (∑ x : S × R, truePairInd π x.1.1 x.2.1 ω) =
      ∑ u : S, (overlapScore (graphA ω) (graphB π ω) R π u.1 (π u.1) : ℝ) := by
  classical
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  dsimp [truePairInd]
  rw [overlapScore_eq_sum (graphA ω) (graphB π ω) R π u.1 (π u.1), ← Finset.sum_attach R]

/-- Exact expected sum of true overlap scores over `S ⊆ unrevealedSet R` for balanced seeds `R`. -/
lemma sum_integral_trueScore_eq {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) (π : Equiv.Perm V) (lab : V → Bool) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (s : unitInterval) {S : Finset V} (hS : S ⊆ unrevealedSet R)
    (hR : IsBalancedSeeds V lab R) (hn : 0 < Fintype.card V)
    (hprob : max a b * Real.log (Fintype.card V) / Fintype.card V ≤ 1) :
    ∑ x : S × R, (scbmModelMeasure a b s lab)[fun ω ↦ truePairInd π x.1.1 x.2.1 ω] =
      (S.card : ℝ) * ((R.card : ℝ) / Fintype.card V) * ((a + b) / 2) * (s : ℝ) ^ 2 *
        Real.log (Fintype.card V) := by
  classical
  have hsingle : ∀ x : S × R,
      (scbmModelMeasure a b s lab)[fun ω ↦ truePairInd π x.1.1 x.2.1 ω] =
        ((if lab x.1.1 = lab x.2.1 then a else b) *
          Real.log (Fintype.card V) / Fintype.card V) * (s : ℝ) ^ 2 := fun x ↦ by
    have hur : x.1.1 ≠ x.2.1 := ne_of_mem_unrevealed_of_mem hS x.1.2 x.2.2
    have hmeas : MeasurableSet
        {ω : SCBMOmega V |
          (graphA ω).Adj x.1.1 x.2.1 ∧ (graphB π ω).Adj (π x.1.1) (π x.2.1)} :=
      (measurableSet_adj_graphA x.1.1 x.2.1).inter (measurableSet_adj_graphB π (π x.1.1) (π x.2.1))
    dsimp [truePairInd]
    rw [integral_ite_one_zero (scbmModelMeasure a b s lab) hmeas, scbmModelMeasure_def,
      scbmBaseMeasure_real_adj_graphA_and_graphB_of_eq _ s π hur,
      edgeProb_coe_eq_of_le_one ha hb hn hprob lab hur]
  simp_rw [hsingle]; rw [Fintype.sum_prod_type]
  have hrow : ∀ u : S, ∑ r : R, ((if lab u.1 = lab r.1 then a else b) *
        Real.log (Fintype.card V) / Fintype.card V) * (s : ℝ) ^ 2 =
      ((R.card : ℝ) / Fintype.card V) * ((a + b) / 2) * (s : ℝ) ^ 2 *
        Real.log (Fintype.card V) := fun u ↦ by
    have hhalf_same : ((R.filter fun r ↦ lab r = lab u.1).card : ℝ) = (R.card : ℝ) / 2 := by
      have h : 2 * ((R.filter fun r ↦ lab r = lab u.1).card : ℝ) = (R.card : ℝ) := by
        exact_mod_cast card_filter_seeds_eq_half hR (lab u.1)
      linarith
    have hhalf_diff : ((R.filter fun r ↦ lab r = !(lab u.1)).card : ℝ) = (R.card : ℝ) / 2 := by
      have h : 2 * ((R.filter fun r ↦ lab r = !(lab u.1)).card : ℝ) = (R.card : ℝ) := by
        exact_mod_cast card_filter_seeds_eq_half hR (!(lab u.1))
      linarith
    have hsplit : ∑ r : R, (if lab u.1 = lab r.1 then a else b) = (R.card : ℝ) * ((a + b) / 2) := by
      rw [show ∑ r : R, (if lab u.1 = lab r.1 then a else b) =
          ∑ r ∈ R, (if lab r = lab u.1 then a else 0) +
            ∑ r ∈ R, (if lab r = !(lab u.1) then b else 0) by
          rw [← Finset.sum_attach R, ← Finset.sum_attach R, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_; cases lab u.1 <;> cases lab r.1 <;> simp,
        show (∑ r ∈ R, if lab r = lab u.1 then a else 0) =
            ((R.filter fun r ↦ lab r = lab u.1).card : ℝ) * a by
          rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp,
        show (∑ r ∈ R, if lab r = !(lab u.1) then b else 0) =
            ((R.filter fun r ↦ lab r = !(lab u.1)).card : ℝ) * b by
          rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp, hhalf_same, hhalf_diff]; ring
    rw [show ∑ r : R, ((if lab u.1 = lab r.1 then a else b) *
          Real.log (Fintype.card V) / Fintype.card V) * (s : ℝ) ^ 2 =
        (∑ r : R, (if lab u.1 = lab r.1 then a else b)) *
          (Real.log (Fintype.card V) / Fintype.card V * (s : ℝ) ^ 2) by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by ring, hsplit]; ring
  simp_rw [hrow]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring

/-- **Finite-`n` Bennett-rate lower tail for true overlap sums**: for any `S ⊆ unrevealedSet R`
with balanced seeds `R` and any lower expectation bound `0 < m_low ≤ |S| (|R| / n) λ s² log n`
and threshold `0 ≤ t ≤ m_low`,
`P(∑_{u ∈ S} S(u, π u) ≤ t) ≤ exp (-m_low * bennettRate (-(1 - t / m_low)))`. -/
theorem trueScore_sum_lower_tail_finite {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) (π : Equiv.Perm V) (lab : V → Bool) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (s : unitInterval) {S : Finset V} (hS : S ⊆ unrevealedSet R)
    (hR : IsBalancedSeeds V lab R) (hn : 0 < Fintype.card V)
    (hprob : max a b * Real.log (Fintype.card V) / Fintype.card V ≤ 1)
    {t m_low : ℝ} (ht : 0 ≤ t) (hm_pos : 0 < m_low) (htm : t ≤ m_low)
    (hm_le : m_low ≤ (S.card : ℝ) * ((R.card : ℝ) / Fintype.card V) * ((a + b) / 2) *
      (s : ℝ) ^ 2 * Real.log (Fintype.card V)) :
    (scbmModelMeasure a b s lab).real
      {ω | ∑ u : S, (overlapScore (graphA ω) (graphB π ω) R π u.1 (π u.1) : ℝ) ≤ t} ≤
      Real.exp (-m_low * bennettRate (-(1 - t / m_low))) := by
  have hmean := sum_integral_trueScore_eq R π lab ha hb s hS hR hn hprob
  rw [show {ω : SCBMOmega V |
      ∑ u : S, (overlapScore (graphA ω) (graphB π ω) R π u.1 (π u.1) : ℝ) ≤ t} =
      {ω : SCBMOmega V | ∑ x ∈ (Finset.univ : Finset (S × R)),
        truePairInd π x.1.1 x.2.1 ω ≤ t} by ext ω; simp [sum_truePairInd_eq_sum_overlapScore]]
  exact measureReal_sum_le_le_exp_bennettRate_of_le_sum_integral
    (iIndepFun_trueScore_indicators a b s lab R π hS)
    (fun x _ ↦ (measurable_truePairInd π x.1.1 x.2.1).aemeasurable)
    (fun x _ ↦ Filter.Eventually.of_forall fun ω ↦ truePairInd_mem_Icc π x.1.1 x.2.1 ω)
    ht hm_pos htm (hm_le.trans_eq hmean.symm)

/-- **Asymptotic Bennett-rate lower tail for single true overlap scores**: for an admissible SCSBM
sequence, `0 < a, b`, `0 < s`, `η ∈ (0, 1)`, and `0 ≤ ε ≤ (1 - η) λ s²`, eventually in `m`
(`n = 2m + 2`), `P(S(u, π u) ≤ ε log n)` is at most
`exp (-(1 - η) λ s² log n * bennettRate (-(1 - ε / ((1 - η) λ s²))))`. -/
theorem trueScore_lower_tail_bennett {α : ℝ}
    {Rseq : (n : ℕ) → Finset (Fin n)} {labSeq : (n : ℕ) → Fin n → Bool}
    (hadm : IsAdmissibleSCBMSeq α Rseq labSeq)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {s : unitInterval} (_hs : 0 < (s : ℝ))
    {η ε : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ (1 - η) * ((a + b) / 2) * (s : ℝ) ^ 2) :
    ∀ᶠ m : ℕ in atTop,
      let n := 2 * m + 2
      ∀ (π : Equiv.Perm (Fin n)) (u : Fin n), u ∈ unrevealedSet (Rseq n) →
        (scbmModelMeasure a b s (labSeq n)).real
          {ω | (overlapScore (graphA ω) (graphB π ω) (Rseq n) π u (π u) : ℝ) ≤
            ε * Real.log n} ≤
          Real.exp (-((1 - η) * ((a + b) / 2) * (s : ℝ) ^ 2 * Real.log n) *
            bennettRate (-(1 - ε / ((1 - η) * ((a + b) / 2) * (s : ℝ) ^ 2)))) := by
  have hprob_ev : ∀ᶠ m : ℕ in atTop, max a b * Real.log (2 * m + 2 : ℝ) / (2 * m + 2 : ℝ) ≤ 1 := by
    have h1 : Tendsto (fun m : ℕ ↦
        max a b * (Real.log (2 * m + 2 : ℝ) / (2 * m + 2 : ℝ))) atTop (nhds 0) := by
      simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        tendsto_atTop_two_mul_add_two).const_mul (max a b)
    exact (h1.eventually (gt_mem_nhds zero_lt_one)).mono
      fun m hm ↦ by simpa [mul_div_assoc] using hm.le
  have hR_ev : ∀ᶠ m : ℕ in atTop, 1 - η ≤ ((Rseq (2 * m + 2)).card : ℝ) / (2 * m + 2 : ℝ) :=
    ((admissible_tendsto_card_seeds_div hadm).eventually
      (lt_mem_nhds (by linarith : 1 - η < 1))).mono fun _ h ↦ h.le
  filter_upwards [hprob_ev, hR_ev] with m hprob hR_ratio
  intro n π u hu
  have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by dsimp [n]; norm_cast; omega)
  have hm_pos : 0 < (1 - η) * ((a + b) / 2) * (s : ℝ) ^ 2 * Real.log (n : ℝ) := by
    have h1η : 0 < 1 - η := sub_pos.mpr hη1
    have hlam : 0 < (a + b) / 2 := by linarith
    have hs2 : 0 < (s : ℝ) ^ 2 := sq_pos_of_pos _hs
    positivity
  let S : Finset (Fin n) := {u}
  have hm_le : (1 - η) * ((a + b) / 2) * (s : ℝ) ^ 2 * Real.log (Fintype.card (Fin n)) ≤
      (S.card : ℝ) * (((Rseq n).card : ℝ) / Fintype.card (Fin n)) * ((a + b) / 2) * (s : ℝ) ^ 2 *
        Real.log (Fintype.card (Fin n)) := by
    rw [Fintype.card_fin, show (S.card : ℝ) = 1 by simp [S], one_mul]
    have hR' : 1 - η ≤ ((Rseq n).card : ℝ) / (n : ℝ) := by simpa [n] using hR_ratio
    gcongr
  have hfin := trueScore_sum_lower_tail_finite (Rseq n) π (labSeq n) ha.le hb.le s
    (Finset.singleton_subset_iff.mpr hu) (hadm.balanced_seeds n ⟨m + 1, by dsimp [n]; omega⟩)
    (by rw [Fintype.card_fin]; dsimp [n]; omega) (by rw [Fintype.card_fin]; exact_mod_cast hprob)
    (mul_nonneg hε0 hln_pos.le) (by rw [Fintype.card_fin]; exact hm_pos)
    (by rw [Fintype.card_fin]; exact mul_le_mul_of_nonneg_right hε1 hln_pos.le) hm_le
  have heq_set : {ω : SCBMOmega (Fin n) |
      (overlapScore (graphA ω) (graphB π ω) (Rseq n) π u (π u) : ℝ) ≤ ε * Real.log n} =
      {ω : SCBMOmega (Fin n) |
        ∑ x : S, (overlapScore (graphA ω) (graphB π ω) (Rseq n) π x.1 (π x.1) : ℝ) ≤
          ε * Real.log n} := by
    ext ω
    have hsum : (∑ x : S, (overlapScore (graphA ω) (graphB π ω) (Rseq n) π x.1 (π x.1) : ℝ)) =
        (overlapScore (graphA ω) (graphB π ω) (Rseq n) π u (π u) : ℝ) := by
      have huniv : (Finset.univ : Finset S) = {⟨u, Finset.mem_singleton_self u⟩} := by
        ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        exact Finset.mem_singleton.mp hx
      rw [huniv, Finset.sum_singleton]
    simp only [Set.mem_ofPred_eq, hsum]
  have hdiv' : (ε * Real.log (n : ℝ)) /
      ((1 - η) * ((a + b) / 2) * (s : ℝ) ^ 2 * Real.log (n : ℝ)) =
      ε / ((1 - η) * ((a + b) / 2) * (s : ℝ) ^ 2) := by field_simp [hln_pos.ne']
  rw [Fintype.card_fin, hdiv', neg_mul, ← heq_set] at hfin
  simpa [mul_assoc] using hfin

/-- **Asymptotic polynomial lower tail for single true overlap scores**: for any `δ > 0`, there
exists `ε₀ > 0` such that for all `ε ∈ (0, ε₀)`, eventually in `m` (`n = 2m + 2`),
`P(S(u, π u) ≤ ε log n) ≤ n ^ (-(λ s² - δ))`. -/
theorem trueScore_lower_tail {α : ℝ}
    {Rseq : (n : ℕ) → Finset (Fin n)} {labSeq : (n : ℕ) → Fin n → Bool}
    (hadm : IsAdmissibleSCBMSeq α Rseq labSeq)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : unitInterval) :
    ∀ δ > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ᶠ m : ℕ in atTop,
      let n := 2 * m + 2
      ∀ (π : Equiv.Perm (Fin n)) (u : Fin n), u ∈ unrevealedSet (Rseq n) →
        (scbmModelMeasure a b s (labSeq n)).real
          {ω | (overlapScore (graphA ω) (graphB π ω) (Rseq n) π u (π u) : ℝ) ≤
            ε * Real.log n} ≤
          (n : ℝ) ^ (-(((a + b) / 2) * (s : ℝ) ^ 2 - δ)) := by
  intro δ hδ
  rcases (unitInterval.nonneg s).eq_or_lt with hs0 | hs_pos
  · refine ⟨1, zero_lt_one, fun ε _ ↦ Filter.Eventually.of_forall fun m π u _ ↦ ?_⟩
    have hn_ge1 : (1 : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := by norm_cast; omega
    rw [← hs0, show -(((a + b) / 2) * (0 : ℝ) ^ 2 - δ) = δ by ring]
    exact measureReal_le_one.trans (Real.one_le_rpow hn_ge1 hδ.le)
  · set Λ : ℝ := ((a + b) / 2) * (s : ℝ) ^ 2; have hΛ_pos : 0 < Λ := by positivity
    set η : ℝ := min (1 / 2) (δ / (2 * Λ))
    have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
    have hη1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hηΛ : η * Λ ≤ δ / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _)
      hΛ_pos.le).trans_eq (by field_simp [hΛ_pos.ne'])
    set C : ℝ := (1 - η) * Λ; have hC_pos : 0 < C := mul_pos (sub_pos.mpr hη1) hΛ_pos
    set r : ℝ := min (1 / 2) (δ / (6 * C))
    have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
    set ε₀ : ℝ := C * r ^ 2
    refine ⟨ε₀, by positivity, fun ε hε ↦ ?_⟩
    have hε_lt_C : ε < (1 - η) * ((a + b) / 2) * (s : ℝ) ^ 2 := by
      have hr2 : r ^ 2 ≤ 1 / 4 := by nlinarith [min_le_left (1 / 2) (δ / (6 * C))]
      have : ε < C * (1 / 4) := hε.2.trans_le (mul_le_mul_of_nonneg_left hr2 hC_pos.le)
      have hC_eq : C = (1 - η) * ((a + b) / 2) * (s : ℝ) ^ 2 := by dsimp [C, Λ]; ring
      linarith
    filter_upwards [trueScore_lower_tail_bennett hadm ha hb hs_pos hη0 hη1 hε.1.le hε_lt_C.le]
      with m hm
    intro n π u hu
    have hprob_le := hm π u hu
    have hn_pos : (0 : ℝ) < n := by dsimp [n]; positivity
    have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by dsimp [n]; norm_cast; omega)
    set x : ℝ := ε / C
    have hx_pos : 0 < x := div_pos hε.1 hC_pos
    have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hsq_lt_r : Real.sqrt x < r := by
      rw [← Real.sqrt_sq hr_pos.le]
      exact Real.sqrt_lt_sqrt hx_pos.le
        ((div_lt_iff₀ hC_pos).mpr (by simpa [ε₀, mul_comm] using hε.2))
    have hx_lt_sq : x < Real.sqrt x := by
      have hsq_lt_1 : Real.sqrt x < 1 :=
        hsq_lt_r.trans_le ((min_le_left (1 / 2) (δ / (6 * C))).trans (by norm_num))
      nlinarith [(Real.mul_self_sqrt hx_pos.le).symm]
    have hlog_inv : -Real.log x ≤ 2 / Real.sqrt x := by
      have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hsq_pos)
      have h2 : Real.log (1 / Real.sqrt x) = -Real.log (Real.sqrt x) := by
        rw [one_div, Real.log_inv]
      have h3 : Real.log (Real.sqrt x) = (1 / 2) * Real.log x := by
        rw [Real.sqrt_eq_rpow, Real.log_rpow hx_pos]
      have h4 : 2 * (1 / Real.sqrt x) = 2 / Real.sqrt x := by ring
      linarith
    have hxlog : x * (-Real.log x) ≤ 2 * Real.sqrt x :=
      (mul_le_mul_of_nonneg_left hlog_inv hx_pos.le).trans_eq (by
        nth_rw 1 [(Real.mul_self_sqrt hx_pos.le).symm]; field_simp [hsq_pos.ne'])
    have hslack : ε - ε * Real.log (ε / C) ≤ δ / 2 := by
      rw [show ε - ε * Real.log (ε / C) = C * (x + x * (-Real.log x)) by
        dsimp [x]; field_simp [hC_pos.ne']; ring]
      calc C * (x + x * (-Real.log x)) ≤ C * (3 * Real.sqrt x) := by gcongr; linarith
        _ ≤ C * (3 * r) := by gcongr
        _ ≤ C * (3 * (δ / (6 * C))) := by gcongr; exact min_le_right _ _
        _ = δ / 2 := by field_simp [hC_pos.ne']; ring
    have hexp_ge : Λ - δ ≤ C - ε + ε * Real.log (ε / C) := by
      have hC_eq : C = Λ - η * Λ := by dsimp [C]; ring
      linarith
    rw [show (n : ℝ) ^ (-(Λ - δ)) = Real.exp (-(Λ - δ) * Real.log (n : ℝ)) by
      rw [Real.rpow_def_of_pos hn_pos, mul_comm]]
    refine hprob_le.trans (Real.exp_le_exp.mpr ?_)
    have halg : -(C * Real.log (n : ℝ)) * bennettRate (-(1 - ε / C)) =
        -(C - ε + ε * Real.log (ε / C)) * Real.log (n : ℝ) := by
      rw [bennettRate_def, show 1 + -(1 - ε / C) = ε / C by ring]; field_simp [hC_pos.ne']; ring
    rw [show -((1 - η) * ((a + b) / 2) * (s : ℝ) ^ 2 * Real.log (n : ℝ)) *
          bennettRate (-(1 - ε / ((1 - η) * ((a + b) / 2) * (s : ℝ) ^ 2))) =
        -(C * Real.log (n : ℝ)) * bennettRate (-(1 - ε / C)) by dsimp [C, Λ]; simp only [mul_assoc],
      halg]
    linarith [mul_le_mul_of_nonneg_right hexp_ge hln_pos.le]

end TrueScoreConcentration

/-! ### 5. Uniform LP score-gap concentration (`lem:score_gap_lp`) -/

section ScoreGapLP

/-- Predicate asserting that `d : V → ℝ` is a probability distribution supported on the
off-target unrevealed vertices `unrevealedTarget R π \ {π x}`. -/
def IsOffTargetProbVec {V : Type*} [Fintype V] [DecidableEq V] (R : Finset V)
    (π : Equiv.Perm V) (x : V) (d : V → ℝ) : Prop :=
  (∀ v, 0 ≤ d v) ∧ (∑ v, d v = 1) ∧ d (π x) = 0 ∧ ∀ v ∉ unrevealedTarget R π, d v = 0

lemma isOffTargetProbVec_def {V : Type*} [Fintype V] [DecidableEq V] (R : Finset V)
    (π : Equiv.Perm V) (x : V) (d : V → ℝ) :
    IsOffTargetProbVec R π x d ↔
      (∀ v, 0 ≤ d v) ∧ (∑ v, d v = 1) ∧ d (π x) = 0 ∧ ∀ v ∉ unrevealedTarget R π, d v = 0 :=
  Iff.rfl

@[simp, grind =]
lemma isOffTargetProbVec_iff {V : Type*} [Fintype V] [DecidableEq V] (R : Finset V)
    (π : Equiv.Perm V) (x : V) (d : V → ℝ) :
    IsOffTargetProbVec R π x d ↔
      (∀ v, 0 ≤ d v) ∧ (∑ v, d v = 1) ∧ d (π x) = 0 ∧ ∀ v ∉ unrevealedTarget R π, d v = 0 :=
  Iff.rfl

private lemma scoreGapLP_pointwise_aux {α : ℝ}
    {Rseq : (n : ℕ) → Finset (Fin n)} {labSeq : (n : ℕ) → Fin n → Bool}
    (hadm : IsAdmissibleSCBMSeq α Rseq labSeq)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {s : unitInterval} (_hs : 0 < (s : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c₀ > 0, ∀ᶠ m : ℕ in atTop,
      let n := 2 * m + 2
      ∀ (π : Equiv.Perm (Fin n)) (x : Fin n), x ∈ unrevealedSet (Rseq n) →
        ∃ E : Set (SCBMOmega (Fin n)),
          MeasurableSet E ∧
          (scbmModelMeasure a b s (labSeq n)).real E ≤
            (n : ℝ) ^ (-(((a + b) / 2) * (s : ℝ) ^ 2 - δ)) ∧
          ∀ ω ∉ E, ∀ d, IsOffTargetProbVec (Rseq n) π x d →
            ∑ v, d v * (overlapScore (graphA ω) (graphB π ω) (Rseq n) π x v : ℝ) ≤
              (overlapScore (graphA ω) (graphB π ω) (Rseq n) π x (π x) : ℝ) -
                c₀ * Real.log n := by
  obtain ⟨ε₀, hε₀_pos, htrue⟩ := trueScore_lower_tail hadm ha hb s (δ / 2) (by positivity)
  set ε₂ : ℝ := ε₀ / 2; set ε₁ : ℝ := ε₀ / 4; set c₀ : ℝ := ε₂ - ε₁
  have htrue_ev := htrue ε₂ ⟨by positivity, by dsimp [ε₂]; linarith⟩
  obtain ⟨N_false, hfalse⟩ :=
    falseScore_upper_tail Rseq labSeq ha hb s (by positivity : 0 < ε₁) (by positivity : 0 < ε₁ / 2)
  have hpow_ev : ∀ᶠ m : ℕ in atTop,
      ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 2 : ℕ) : ℝ) ^ (-(ε₁ / 2) * Real.log ((2 * m + 2 : ℕ) : ℝ)) ≤
        ((2 * m + 2 : ℕ) : ℝ) ^ (-(((a + b) / 2) * (s : ℝ) ^ 2 - δ / 2)) := by
    filter_upwards [((Real.tendsto_log_atTop.comp tendsto_atTop_two_mul_add_two).const_mul_atTop
      (by positivity : 0 < ε₁ / 2)).eventually_ge_atTop (1 + (((a + b) / 2) * (s : ℝ) ^ 2 - δ / 2))]
      with m hm
    have hn_pos : (0 : ℝ) < ((2 * m + 2 : ℕ) : ℝ) := by positivity
    have h1 : (1 : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := by norm_cast; omega
    have hm' : 1 + (((a + b) / 2) * (s : ℝ) ^ 2 - δ / 2) ≤
        (ε₁ / 2) * Real.log ((2 * m + 2 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hm
    rw [show ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 2 : ℕ) : ℝ) ^ (-(ε₁ / 2) * Real.log _) =
      ((2 * m + 2 : ℕ) : ℝ) ^ (1 + -(ε₁ / 2) * Real.log ((2 * m + 2 : ℕ) : ℝ)) by
      rw [Real.rpow_add hn_pos, Real.rpow_one]]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have htwo_ev : ∀ᶠ m : ℕ in atTop, (2 : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) ^ (δ / 2) := by
    filter_upwards [((tendsto_rpow_atTop (by positivity : 0 < δ / 2)).comp
      tendsto_atTop_two_mul_add_two).eventually_ge_atTop 2] with m hm
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hm
  refine ⟨c₀, by dsimp [c₀, ε₂, ε₁]; linarith, ?_⟩
  filter_upwards [htrue_ev, eventually_atTop.mpr ⟨N_false, fun m hm ↦ by omega⟩, hpow_ev, htwo_ev]
    with m htm _hNm hpowm htwom
  intro n π x hx
  let E_true : Set (SCBMOmega (Fin n)) :=
    {ω | (overlapScore (graphA ω) (graphB π ω) (Rseq n) π x (π x) : ℝ) ≤ ε₂ * Real.log n}
  let E_false : Fin n → Set (SCBMOmega (Fin n)) := fun v ↦
    {ω | ε₁ * Real.log n ≤ (overlapScore (graphA ω) (graphB π ω) (Rseq n) π x v : ℝ)}
  let E : Set (SCBMOmega (Fin n)) := E_true ∪ ⋃ v ∈ Finset.univ.erase (π x), E_false v
  have hE_true_meas : MeasurableSet E_true :=
    measurableSet_le (measurable_overlapScore (Rseq n) π x (π x)) measurable_const
  have hE_false_meas : ∀ v : Fin n, MeasurableSet (E_false v) := fun v ↦
    measurableSet_le measurable_const (measurable_overlapScore (Rseq n) π x v)
  refine ⟨E, hE_true_meas.union (Finset.measurableSet_biUnion _ fun v _ ↦ hE_false_meas v), ?_, ?_⟩
  · have hunion : (scbmModelMeasure a b s (labSeq n)).real E ≤
        (scbmModelMeasure a b s (labSeq n)).real E_true +
          ∑ v ∈ Finset.univ.erase (π x), (scbmModelMeasure a b s (labSeq n)).real (E_false v) :=
      (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_biUnion_finset_le _ _))
    have h2 : ∑ v ∈ Finset.univ.erase (π x), (scbmModelMeasure a b s (labSeq n)).real (E_false v) ≤
        (n : ℝ) * (n : ℝ) ^ (-(ε₁ / 2) * Real.log n) := by
      have hterm : ∀ v ∈ Finset.univ.erase (π x),
          (scbmModelMeasure a b s (labSeq n)).real (E_false v) ≤
            (n : ℝ) ^ (-(ε₁ / 2) * Real.log n) := fun v hv ↦ by
        simpa [E_false, show ε₁ - ε₁ / 2 = ε₁ / 2 by ring] using
          hfalse n (by dsimp [n]; omega) π x hx v (Finset.mem_erase.mp hv).1
      calc ∑ v ∈ Finset.univ.erase (π x), (scbmModelMeasure a b s (labSeq n)).real (E_false v)
          ≤ ∑ _v ∈ Finset.univ.erase (π x), (n : ℝ) ^ (-(ε₁ / 2) * Real.log n) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.univ.erase (π x)).card : ℝ) * (n : ℝ) ^ (-(ε₁ / 2) * Real.log n) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (n : ℝ) ^ (-(ε₁ / 2) * Real.log n) := by
            gcongr; exact_mod_cast (by
              have h := Finset.card_le_univ (Finset.univ.erase (π x))
              rwa [Fintype.card_fin] at h)
    have hn_pos : (0 : ℝ) < n := by dsimp [n]; positivity
    calc (scbmModelMeasure a b s (labSeq n)).real E
        ≤ (n : ℝ) ^ (-(((a + b) / 2) * (s : ℝ) ^ 2 - δ / 2)) +
            (n : ℝ) ^ (-(((a + b) / 2) * (s : ℝ) ^ 2 - δ / 2)) :=
          hunion.trans (add_le_add (htm π x hx) (h2.trans hpowm))
      _ = 2 * (n : ℝ) ^ (-(((a + b) / 2) * (s : ℝ) ^ 2 - δ / 2)) := by ring
      _ ≤ (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (-(((a + b) / 2) * (s : ℝ) ^ 2 - δ / 2)) := by gcongr
      _ = (n : ℝ) ^ (-(((a + b) / 2) * (s : ℝ) ^ 2 - δ)) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
  · intro ω hω d hd
    have hω_true : ε₂ * Real.log n <
        (overlapScore (graphA ω) (graphB π ω) (Rseq n) π x (π x) : ℝ) := by
      by_contra hle; push Not at hle; exact hω (Or.inl hle)
    have hω_false : ∀ v ≠ π x,
        (overlapScore (graphA ω) (graphB π ω) (Rseq n) π x v : ℝ) < ε₁ * Real.log n := by
      intro v hv; by_contra hle; push Not at hle
      exact hω (Or.inr (Set.mem_iUnion₂.mpr ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩, hle⟩))
    have hsum_d : ∑ v ∈ Finset.univ.erase (π x), d v = 1 := by
      have h := hd.2.1
      rw [← Finset.add_sum_erase Finset.univ d (Finset.mem_univ (π x)),
        hd.2.2.1, zero_add] at h; exact h
    calc ∑ v : Fin n, d v * (overlapScore (graphA ω) (graphB π ω) (Rseq n) π x v : ℝ)
        = ∑ v ∈ Finset.univ.erase (π x),
            d v * (overlapScore (graphA ω) (graphB π ω) (Rseq n) π x v : ℝ) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (π x)),
            hd.2.2.1, zero_mul, zero_add]
      _ ≤ ∑ v ∈ Finset.univ.erase (π x), d v * (ε₁ * Real.log n) :=
          Finset.sum_le_sum fun v hv ↦
            mul_le_mul_of_nonneg_left (hω_false v (Finset.mem_erase.mp hv).1).le (hd.1 v)
      _ = (∑ v ∈ Finset.univ.erase (π x), d v) * (ε₁ * Real.log n) := by rw [← Finset.sum_mul]
      _ = ε₁ * Real.log n := by rw [hsum_d, one_mul]
      _ ≤ (overlapScore (graphA ω) (graphB π ω) (Rseq n) π x (π x) : ℝ) - c₀ * Real.log n := by
          dsimp [c₀]; linarith

/-- **Pointwise uniform LP score-gap concentration**: for an admissible SCSBM sequence, `a, b > 0`,
`s > 0`, and `δ > 0`, there exists `c₀ > 0` such that eventually in `m` (`n = 2m + 2`), uniformly
over all `π` and `x ∈ U_n`, with probability at least `1 - n ^ (-(λ s² - δ))`, every off-target
probability vector `d` satisfies `∑ v, d v * S(x, v) ≤ S(x, π x) - c₀ log n`. -/
theorem scoreGapLP_pointwise {α : ℝ}
    {Rseq : (n : ℕ) → Finset (Fin n)} {labSeq : (n : ℕ) → Fin n → Bool}
    (hadm : IsAdmissibleSCBMSeq α Rseq labSeq)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {s : unitInterval} (hs : 0 < (s : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c₀ > 0, ∀ᶠ m : ℕ in atTop,
      let n := 2 * m + 2
      ∀ (π : Equiv.Perm (Fin n)) (x : Fin n), x ∈ unrevealedSet (Rseq n) →
        1 - (n : ℝ) ^ (-(((a + b) / 2) * (s : ℝ) ^ 2 - δ)) ≤
          (scbmModelMeasure a b s (labSeq n)).real
            {ω | ∀ d, IsOffTargetProbVec (Rseq n) π x d →
              ∑ v, d v * (overlapScore (graphA ω) (graphB π ω) (Rseq n) π x v : ℝ) ≤
                (overlapScore (graphA ω) (graphB π ω) (Rseq n) π x (π x) : ℝ) -
                  c₀ * Real.log n} := by
  obtain ⟨c₀, hc₀, hev⟩ := scoreGapLP_pointwise_aux hadm ha hb hs hδ
  refine ⟨c₀, hc₀, ?_⟩; filter_upwards [hev] with m hm; intro n π x hx
  obtain ⟨E, hE_meas, hE_prob, hE_good⟩ := hm π x hx
  calc 1 - (n : ℝ) ^ (-(((a + b) / 2) * (s : ℝ) ^ 2 - δ))
      ≤ 1 - (scbmModelMeasure a b s (labSeq n)).real E := by linarith
    _ = (scbmModelMeasure a b s (labSeq n)).real Eᶜ := (probReal_compl_eq_one_sub hE_meas).symm
    _ ≤ (scbmModelMeasure a b s (labSeq n)).real _ := measureReal_mono fun ω hω ↦ hE_good ω hω

/-- **Simultaneous LP score-gap concentration**: under `λ s² > 1 - α`, there exist `c₀ > 0` and
`err : ℕ → ℝ` tending to `0` such that for every `m` (`n = 2m + 2`) and every `π`, with
probability at least `1 - err m`, every `x ∈ U_n` and every off-target probability vector `d`
satisfies `∑ v, d v * S(x, v) ≤ S(x, π x) - c₀ log n`. -/
theorem scoreGapLP_all {α : ℝ}
    {Rseq : (n : ℕ) → Finset (Fin n)} {labSeq : (n : ℕ) → Fin n → Bool}
    (hadm : IsAdmissibleSCBMSeq α Rseq labSeq)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {s : unitInterval} (hs : 0 < (s : ℝ))
    (hgap : 1 - α < ((a + b) / 2) * (s : ℝ) ^ 2) :
    ∃ c₀ > 0, ∃ err : ℕ → ℝ, Tendsto err atTop (nhds 0) ∧
      ∀ m : ℕ, ∀ (π : Equiv.Perm (Fin (2 * m + 2))),
        let n := 2 * m + 2
        1 - err m ≤
          (scbmModelMeasure a b s (labSeq n)).real
            {ω | ∀ x ∈ unrevealedSet (Rseq n), ∀ d, IsOffTargetProbVec (Rseq n) π x d →
              ∑ v, d v * (overlapScore (graphA ω) (graphB π ω) (Rseq n) π x v : ℝ) ≤
                (overlapScore (graphA ω) (graphB π ω) (Rseq n) π x (π x) : ℝ) -
                  c₀ * Real.log n} := by
  set Λ : ℝ := ((a + b) / 2) * (s : ℝ) ^ 2; set η : ℝ := (Λ - (1 - α)) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨c₀, hc₀, hev⟩ := scoreGapLP_pointwise_aux hadm ha hb hs hη
  obtain ⟨M₁, hM₁⟩ :=
    eventually_atTop.mp (hev.and (admissible_card_unrevealedSet_eventually_le hadm))
  let err : ℕ → ℝ := fun m ↦ if m < M₁ then 1 else 2 * (2 * m + 2 : ℝ) ^ (-η)
  have herr_tend : Tendsto err atTop (nhds 0) :=
    (by simpa using ((tendsto_rpow_neg_atTop hη).comp
      tendsto_atTop_two_mul_add_two).const_mul 2 :
      Tendsto (fun m : ℕ ↦ 2 * (2 * m + 2 : ℝ) ^ (-η)) atTop (nhds 0)).congr'
      (eventually_atTop.mpr ⟨M₁, fun m hm ↦ by simp [err, Nat.not_lt.mpr hm]⟩)
  refine ⟨c₀, hc₀, err, herr_tend, fun m π ↦ ?_⟩; dsimp only
  by_cases hm : m < M₁
  · dsimp [err]; rw [ite_eq_left hm, sub_self]; exact measureReal_nonneg
  · rcases hM₁ m (Nat.not_lt.mp hm) with ⟨hpt, hU_le⟩; dsimp [err]; rw [ite_eq_right hm]
    choose E hE_meas hE_prob hE_good using
      fun (x : unrevealedSet (Rseq (2 * m + 2))) ↦ hpt π x.1 x.2
    let E_all : Set (SCBMOmega (Fin (2 * m + 2))) := ⋃ x : unrevealedSet (Rseq (2 * m + 2)), E x
    have hE_all_prob : (scbmModelMeasure a b s (labSeq (2 * m + 2))).real E_all ≤
        2 * (2 * m + 2 : ℝ) ^ (-η) := by
      have hunion : (scbmModelMeasure a b s (labSeq (2 * m + 2))).real E_all ≤
          ∑ x : unrevealedSet (Rseq (2 * m + 2)),
            (scbmModelMeasure a b s (labSeq (2 * m + 2))).real (E x) := by
        simpa [E_all] using measureReal_biUnion_finset_le
          (Finset.univ : Finset (unrevealedSet (Rseq (2 * m + 2)))) E
      have hsum_le : ∑ x : unrevealedSet (Rseq (2 * m + 2)),
            (scbmModelMeasure a b s (labSeq (2 * m + 2))).real (E x) ≤
          ((unrevealedSet (Rseq (2 * m + 2))).card : ℝ) * (2 * m + 2 : ℝ) ^ (-(Λ - η)) :=
        (Finset.sum_le_sum (fun x _ ↦ (hE_prob x).trans_eq (by push_cast; rfl)) :
          ∑ x : unrevealedSet (Rseq (2 * m + 2)),
              (scbmModelMeasure a b s (labSeq (2 * m + 2))).real (E x) ≤
            ∑ _x : unrevealedSet (Rseq (2 * m + 2)),
              (2 * m + 2 : ℝ) ^ (-(Λ - η))).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul])
      have hn_pos : (0 : ℝ) < (2 * m + 2 : ℝ) := by positivity
      calc (scbmModelMeasure a b s (labSeq (2 * m + 2))).real E_all
          ≤ ((unrevealedSet (Rseq (2 * m + 2))).card : ℝ) * (2 * m + 2 : ℝ) ^ (-(Λ - η)) :=
            hunion.trans hsum_le
        _ ≤ (2 * (2 * m + 2 : ℝ) ^ (1 - α)) * (2 * m + 2 : ℝ) ^ (-(Λ - η)) := by gcongr
        _ = 2 * ((2 * m + 2 : ℝ) ^ (1 - α) * (2 * m + 2 : ℝ) ^ (-(Λ - η))) := by ring
        _ = 2 * (2 * m + 2 : ℝ) ^ (-η) := by
            rw [← Real.rpow_add hn_pos, show 1 - α + -(Λ - η) = -η by dsimp [η]; ring]
    have hsub : E_allᶜ ⊆ {ω | ∀ x ∈ unrevealedSet (Rseq (2 * m + 2)), ∀ d,
        IsOffTargetProbVec (Rseq (2 * m + 2)) π x d →
        ∑ v, d v * (overlapScore (graphA ω) (graphB π ω) (Rseq (2 * m + 2)) π x v : ℝ) ≤
          (overlapScore (graphA ω) (graphB π ω) (Rseq (2 * m + 2)) π x (π x) : ℝ) -
            c₀ * Real.log ↑(2 * m + 2)} :=
      fun ω hω x hx d hd ↦ hE_good ⟨x, hx⟩ ω (fun hm ↦ hω (Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hm⟩)) d hd
    calc 1 - 2 * (2 * (m : ℝ) + 2) ^ (-η) = 1 - 2 * (2 * m + 2 : ℝ) ^ (-η) := rfl
      _ ≤ 1 - (scbmModelMeasure a b s (labSeq (2 * m + 2))).real E_all := by linarith
      _ = (scbmModelMeasure a b s (labSeq (2 * m + 2))).real E_allᶜ :=
          (probReal_compl_eq_one_sub (MeasurableSet.iUnion fun x ↦ hE_meas x)).symm
      _ ≤ (scbmModelMeasure a b s (labSeq (2 * m + 2))).real _ := measureReal_mono hsub

end ScoreGapLP

end Papers.arxiv_2602_06832
