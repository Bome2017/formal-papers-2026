module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amey Bhangale, Yezhou Zhang, "A
   4.509-Approximation Algorithm for Generalized Min Sum Set Cover", arXiv:2605.10031,
   https://arxiv.org/abs/2605.10031. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10031.Defs
public import Papers.arxiv_2605_10031.RoundingDefs
public import Papers.arxiv_2605_10031.TailBound

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.PoissonBinomial.Basic

/-!
# Rounding Expectation, Coordinate Independence, and Tail-Bound Bridges

This module establishes the measure-theoretic properties of Algorithm 1 (`kernelAlphaPointRounding`)
on `RoundingSpace V` with product probability measure `roundingMeasure V`:

## Main results

- `integrable_coverTime_rounding`, `integral_totalCoverTime_rounding`: measurability and
  integrability of `Cov_σ(e)` and `∑_e Cov_σ(e)` under `roundingMeasure V`.
- `uncoveredProb_eq_zero_of_card_saturated`: `p_t(e) = 0` once at least `k_e` vertices of `e`
  satisfy `z_{v,<t} ≥ 1`.
- `uncoveredProb_le_tailBoundSmooth`: connects `H.uncoveredProb z e t` (conditioned on a
  saturated subset `Q ⊆ e`) to `tailBoundSmooth (k_e - |Q|) x` via
  `TauCeti.Probability.poissonBinomialMeasure`.
- `expect_coverTime_le_mul_roundedEdgeCost`: unified kernel rounding expectation bound
  `E[Cov_σ(e)] ≤ C * c_z(e)` for any nonnegative kernel with row sums `≤ C` (yields both
  **Lemma 2.7** with `C = β` and **Lemma 3.2** with `C = α / 2`), plus `E[Cov_τ(e)] ≤ c_z(e)`.
- `exists_schedule_totalCoverTime_le_expect`: probabilistic-method extraction of a deterministic
  schedule achieving total cover time at most the expected value.
-/

public section

namespace Papers.arxiv_2605_10031

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

/-! ### Measurability of `tauSlot`, `kernelAlphaPointRounding`, and Cover Times -/

private lemma measurableSet_tauSlot_le {z : ℕ → ℝ} (hz : ∀ t, 0 ≤ z t) {t : ℕ} (ht : 1 ≤ t) :
    MeasurableSet {a : ℝ | tauSlot z a ≤ (t : WithTop ℕ)} := by
  have heq : {a : ℝ | tauSlot z a ≤ (t : WithTop ℕ)} = Set.Iic (prefixLe z t) := by
    ext a; exact tauSlot_le_coe_iff hz a ht
  rw [heq]; exact measurableSet_Iic

private lemma measurableSet_tauSlot_eq_coe {z : ℕ → ℝ} (hz : ∀ t, 0 ≤ z t) (t : ℕ) :
    MeasurableSet {a : ℝ | tauSlot z a = (t : WithTop ℕ)} := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have : {a : ℝ | tauSlot z a = ((0 : ℕ) : WithTop ℕ)} = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact tauSlot_ne_zero z a
    rw [this]; exact MeasurableSet.empty
  · have : {a : ℝ | tauSlot z a = (t : WithTop ℕ)} =
        {a : ℝ | tauSlot z a ≤ (t : WithTop ℕ)} \ {a : ℝ | tauSlot z a < (t : WithTop ℕ)} := by
      ext a
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨le_of_eq h, by rw [h]; exact lt_irrefl _⟩,
        fun ⟨hle, hnot⟩ ↦ le_antisymm hle (not_lt.mp hnot)⟩
    rw [this]
    exact (measurableSet_tauSlot_le hz ht).diff (measurableSet_tauSlot_lt hz ht)

private lemma measurableSet_tauSlot_lt_tauSlot {V : Type*} {z : V → ℕ → ℝ}
    (hz : ∀ v t, 0 ≤ z v t) (u v : V) :
    MeasurableSet {ω : RoundingSpace V | tauSlot (z u) (ω.1 u) < tauSlot (z v) (ω.1 v)} := by
  have hunion : {ω : RoundingSpace V | tauSlot (z u) (ω.1 u) < tauSlot (z v) (ω.1 v)} =
      ⋃ t : ℕ, ({ω : RoundingSpace V | tauSlot (z u) (ω.1 u) = (t : WithTop ℕ)} ∩
        {ω : RoundingSpace V | ¬ tauSlot (z v) (ω.1 v) ≤ (t : WithTop ℕ)}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    cases hu : tauSlot (z u) (ω.1 u) with
    | top =>
      simp only [not_lt_of_ge le_top, false_iff, not_exists, not_and]
      intro t h; exact absurd h WithTop.top_ne_coe
    | coe m =>
      constructor
      · intro hlt
        refine ⟨m, rfl, not_le_of_gt hlt⟩
      · rintro ⟨t, ht, hnot⟩
        have hmt : m = t := WithTop.coe_eq_coe.mp ht
        subst hmt
        exact lt_of_not_ge hnot
  rw [hunion]
  refine MeasurableSet.iUnion fun t ↦ MeasurableSet.inter ?_ ?_
  · exact (measurableSet_tauSlot_eq_coe (hz u) t).preimage
      ((measurable_pi_apply u).comp measurable_fst)
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · have : {ω : RoundingSpace V | ¬ tauSlot (z v) (ω.1 v) ≤ ((0 : ℕ) : WithTop ℕ)} =
          Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro hle
        cases hv : tauSlot (z v) (ω.1 v) with
        | top => rw [hv] at hle; exact absurd hle (not_le_of_gt (WithTop.coe_lt_top _))
        | coe m =>
          rw [hv] at hle
          have hm : m = 0 := Nat.le_zero.mp (WithTop.coe_le_coe.mp hle)
          exact tauSlot_ne_zero (z v) (ω.1 v) (hv.trans (congrArg Nat.cast hm))
      rw [this]; exact MeasurableSet.univ
    · exact ((measurableSet_tauSlot_le (hz v) ht).preimage
        ((measurable_pi_apply v).comp measurable_fst)).compl

private lemma measurableSet_kernelAlphaPointRounding_eq {V : Type*} [Fintype V]
    {z : V → ℕ → ℝ} (hz : ∀ v t, 0 ≤ z v t) (σ : Schedule V) :
    MeasurableSet {ω : RoundingSpace V | kernelAlphaPointRounding z ω = σ} := by
  let A_lt : V → V → Set (RoundingSpace V) :=
    fun u v ↦ {ω | tauSlot (z u) (ω.1 u) < tauSlot (z v) (ω.1 v)}
  let B_tie : V → V → Set (RoundingSpace V) := fun u v ↦
    {ω | ω.2 u < ω.2 v} ∪
      if (Fintype.equivFin V u : ℕ) < (Fintype.equivFin V v : ℕ) then
        {ω | ω.2 u = ω.2 v}
      else ∅
  have heq : {ω : RoundingSpace V | kernelAlphaPointRounding z ω = σ} =
      ⋂ u : V, ⋂ v : V, if σ u < σ v then
        A_lt u v ∪ ((A_lt u v)ᶜ ∩ ((A_lt v u)ᶜ ∩ B_tie u v))
      else Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    have hlt_iff : ∀ u v : V,
        ω ∈ A_lt u v ∪ ((A_lt u v)ᶜ ∩ ((A_lt v u)ᶜ ∩ B_tie u v)) ↔
        schedTime (kernelAlphaPointRounding z ω) u <
          schedTime (kernelAlphaPointRounding z ω) v := by
      intro u v
      rw [schedTime_kernelAlphaPointRounding_lt_iff z ω u v]
      have hB : ω ∈ B_tie u v ↔
          ω.2 u < ω.2 v ∨
            (ω.2 u = ω.2 v ∧ (Fintype.equivFin V u : ℕ) < (Fintype.equivFin V v : ℕ)) := by
        dsimp [B_tie]
        by_cases hidx : (Fintype.equivFin V u : ℕ) < (Fintype.equivFin V v : ℕ)
        · simp [hidx]
        · simp [hidx]
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, A_lt, Set.mem_ofPred_eq, hB]
      constructor
      · rintro (h | ⟨h1, h2, h3⟩)
        · exact Or.inl h
        · exact Or.inr ⟨le_antisymm (not_lt.mp h2) (not_lt.mp h1), h3⟩
      · rintro (h | ⟨heq', h3⟩)
        · exact Or.inl h
        · exact Or.inr ⟨by rw [heq']; exact lt_irrefl _, by rw [heq']; exact lt_irrefl _, h3⟩
    constructor
    · intro hσ u v
      split_ifs with huv
      · rw [hlt_iff u v, hσ]
        exact Nat.succ_lt_succ huv
      · trivial
    · intro hall
      have hmono : ∀ u v : V, σ u < σ v →
          (kernelAlphaPointRounding z ω) u < (kernelAlphaPointRounding z ω) v := by
        intro u v huv
        have h := hall u v
        simp only [huv, ↓reduceIte] at h
        exact Nat.lt_of_succ_lt_succ ((hlt_iff u v).mp h)
      let e : Fin (Fintype.card V) ≃ Fin (Fintype.card V) :=
        σ.symm.trans (kernelAlphaPointRounding z ω)
      have he_strict : StrictMono e := fun i j hij ↦
        hmono (σ.symm i) (σ.symm j) (by simpa using hij)
      have he_id : ∀ i : Fin (Fintype.card V), e i = i := fun i ↦ by
        have hle : ∀ k : Fin (Fintype.card V), k ≤ e k := fun k ↦ by
          have hind : ∀ n (hn : n < Fintype.card V), n ≤ (e ⟨n, hn⟩).val := by
            intro n
            induction n with
            | zero => intro _; exact Nat.zero_le _
            | succ m ih =>
              intro hm
              have hlt : e ⟨m, by omega⟩ < e ⟨m + 1, hm⟩ := he_strict (by simp [Fin.lt_def])
              have := ih (by omega)
              have hval : (e ⟨m, by omega⟩).val < (e ⟨m + 1, hm⟩).val := hlt
              omega
          exact hind k.val k.isLt
        have hge : ∀ k : Fin (Fintype.card V), e k ≤ k := fun k ↦ by
          by_contra hgt
          push Not at hgt
          have hsum : ∑ j : Fin (Fintype.card V), (e j).val =
              ∑ j : Fin (Fintype.card V), j.val :=
            Fintype.sum_equiv e (fun j ↦ (e j).val) (fun j ↦ j.val) fun _ ↦ rfl
          have hlt_sum : ∑ j : Fin (Fintype.card V), j.val <
              ∑ j : Fin (Fintype.card V), (e j).val :=
            Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨k, Finset.mem_univ k, hgt⟩
          omega
        exact le_antisymm (hge i) (hle i)
      exact Equiv.ext fun v ↦ by simpa [e] using he_id (σ v)
  rw [heq]
  refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦ ?_
  split_ifs
  · refine MeasurableSet.union (measurableSet_tauSlot_lt_tauSlot hz u v) ?_
    refine MeasurableSet.inter (measurableSet_tauSlot_lt_tauSlot hz u v).compl ?_
    refine MeasurableSet.inter (measurableSet_tauSlot_lt_tauSlot hz v u).compl ?_
    have hm_u : Measurable fun ω : RoundingSpace V ↦ ω.2 u :=
      (measurable_pi_apply u).comp measurable_snd
    have hm_v : Measurable fun ω : RoundingSpace V ↦ ω.2 v :=
      (measurable_pi_apply v).comp measurable_snd
    refine MeasurableSet.union (measurableSet_lt hm_u hm_v) ?_
    split_ifs
    · exact measurableSet_eq_fun hm_u hm_v
    · exact MeasurableSet.empty
  · exact MeasurableSet.univ

/-- `ω ↦ (H.coverTime (kernelAlphaPointRounding z ω) e : ℝ)` is measurable and integrable under
`roundingMeasure V`. -/
theorem integrable_coverTime_rounding {V E : Type*} [Fintype V]
    (H : GMSSCInstance V E) {z : V → ℕ → ℝ} (hz : ∀ v t, 0 ≤ z v t) (e : E) :
    Integrable (fun ω : RoundingSpace V ↦
        (H.coverTime (kernelAlphaPointRounding z ω) e : ℝ)) (roundingMeasure V) := by
  let _ : IsProbabilityMeasure (roundingMeasure V) := isProbabilityMeasure_roundingMeasure V
  have hmeas : Measurable (fun ω : RoundingSpace V ↦
      (H.coverTime (kernelAlphaPointRounding z ω) e : ℝ)) := by
    intro s _
    have heq : (fun ω : RoundingSpace V ↦
          (H.coverTime (kernelAlphaPointRounding z ω) e : ℝ)) ⁻¹' s =
        ⋃ σ ∈ {σ : Schedule V | (H.coverTime σ e : ℝ) ∈ s},
          {ω : RoundingSpace V | kernelAlphaPointRounding z ω = σ} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨kernelAlphaPointRounding z ω, h, rfl⟩, fun ⟨σ, hσ, he⟩ ↦ by rwa [he]⟩
    rw [heq]
    exact MeasurableSet.biUnion (Set.to_countable _) fun σ _ ↦
      measurableSet_kernelAlphaPointRounding_eq hz σ
  refine Integrable.of_bound hmeas.aestronglyMeasurable (Fintype.card V : ℝ) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast H.coverTime_le_card (kernelAlphaPointRounding z ω) e

/-- `ω ↦ (H.totalCoverTime (kernelAlphaPointRounding z ω) : ℝ)` is integrable under
`roundingMeasure V`, and its expectation equals the sum of edge expectations. -/
theorem integral_totalCoverTime_rounding {V E : Type*} [Fintype V] [Fintype E]
    (H : GMSSCInstance V E) {z : V → ℕ → ℝ} (hz : ∀ v t, 0 ≤ z v t) :
    Integrable (fun ω : RoundingSpace V ↦
        (H.totalCoverTime (kernelAlphaPointRounding z ω) : ℝ)) (roundingMeasure V) ∧
    ∫ ω : RoundingSpace V, (H.totalCoverTime (kernelAlphaPointRounding z ω) : ℝ)
        ∂(roundingMeasure V) =
      ∑ e : E, ∫ ω : RoundingSpace V,
        (H.coverTime (kernelAlphaPointRounding z ω) e : ℝ) ∂(roundingMeasure V) := by
  have heq : (fun ω : RoundingSpace V ↦ (H.totalCoverTime (kernelAlphaPointRounding z ω) : ℝ)) =
      fun ω ↦ ∑ e : E, (H.coverTime (kernelAlphaPointRounding z ω) e : ℝ) := by
    ext ω; rw [GMSSCInstance.totalCoverTime_eq_sum]; push_cast; rfl
  rw [heq]
  exact ⟨integrable_finsetSum Finset.univ fun e _ ↦ integrable_coverTime_rounding H hz e,
    integral_finsetSum Finset.univ fun e _ ↦ integrable_coverTime_rounding H hz e⟩

/-- Probabilistic method extraction: if the expected total cover time of Algorithm 1 is at most
`R`, then there exists an integral schedule `σ` with `totalCoverTime H σ ≤ R`. -/
theorem exists_schedule_totalCoverTime_le_expect {V E : Type*} [Fintype V] [Fintype E]
    (H : GMSSCInstance V E) {z : V → ℕ → ℝ} (hz : ∀ v t, 0 ≤ z v t) {R : ℝ}
    (hR : ∫ ω : RoundingSpace V, (H.totalCoverTime (kernelAlphaPointRounding z ω) : ℝ)
        ∂(roundingMeasure V) ≤ R) :
    ∃ σ : Schedule V, (H.totalCoverTime σ : ℝ) ≤ R := by
  classical
  let _ : IsProbabilityMeasure (roundingMeasure V) := isProbabilityMeasure_roundingMeasure V
  by_contra hnone
  push Not at hnone
  have hint := (integral_totalCoverTime_rounding H hz).1
  let hne : (Finset.univ : Finset (Schedule V)).Nonempty := ⟨Fintype.equivFin V, Finset.mem_univ _⟩
  let m : ℝ := Finset.univ.inf' hne fun σ : Schedule V ↦ (H.totalCoverTime σ : ℝ)
  have hRm : R < m := (Finset.lt_inf'_iff hne).mpr fun σ _ ↦ hnone σ
  have hle : ∫ _ : RoundingSpace V, m ∂(roundingMeasure V) ≤
      ∫ ω : RoundingSpace V, (H.totalCoverTime (kernelAlphaPointRounding z ω) : ℝ)
        ∂(roundingMeasure V) :=
    integral_mono (integrable_const m) hint fun ω ↦
      Finset.inf'_le (f := fun σ : Schedule V ↦ (H.totalCoverTime σ : ℝ)) (Finset.mem_univ _)
  simp only [integral_const, probReal_univ, one_smul] at hle
  linarith

/-! ### Coordinate Laws, `uncoveredProb` Bounds, and Tail-Bound Bridge -/

private lemma ae_mem_alphaMeasure (V : Type*) [Fintype V] :
    ∀ᵐ α : V → ℝ ∂(alphaMeasure V), ∀ v : V, α v ∈ Set.Ioc (0 : ℝ) 1 := by
  let _ : IsProbabilityMeasure unitUniform := isProbabilityMeasure_unitUniform
  have h1 : ∀ v : V, ∀ᵐ α : V → ℝ ∂(alphaMeasure V), α v ∈ Set.Ioc (0 : ℝ) 1 := fun v ↦
    (measurePreserving_eval (fun _ : V ↦ unitUniform) v).quasiMeasurePreserving.ae
      ae_mem_unitUniform
  exact ae_all_iff.mpr h1

private lemma measurable_tauScheduledBefore {z : ℕ → ℝ} (hz : ∀ t, 0 ≤ z t) {t : ℕ} (ht : 1 ≤ t) :
    Measurable (tauScheduledBefore z t) :=
  measurable_const.indicator (measurableSet_tauSlot_lt hz ht)

private lemma measurable_tauScheduledBy {z : ℕ → ℝ} (hz : ∀ t, 0 ≤ z t) {t : ℕ} (ht : 1 ≤ t) :
    Measurable (tauScheduledBy z t) :=
  measurable_const.indicator (measurableSet_tauSlot_le hz ht)

private lemma hasLaw_tauScheduledBefore_unitUniform {z : ℕ → ℝ} (hz : ∀ t, 0 ≤ z t)
    {t : ℕ} (ht : 1 ≤ t) :
    HasLaw (tauScheduledBefore z t)
      Ber((1 : ℕ), 0, ⟨min 1 (prefixLt z t),
        ⟨le_min zero_le_one (prefixLt_nonneg hz t), min_le_left _ _⟩⟩) unitUniform := by
  classical
  let _ : IsProbabilityMeasure unitUniform := isProbabilityMeasure_unitUniform
  let q : unitInterval := ⟨min 1 (prefixLt z t),
    ⟨le_min zero_le_one (prefixLt_nonneg hz t), min_le_left _ _⟩⟩
  refine ⟨(measurable_tauScheduledBefore hz ht).aemeasurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_tauScheduledBefore hz ht) hs,
    ProbabilityTheory.bernoulliMeasure_apply (x := (1 : ℕ)) (y := (0 : ℕ)) q hs]
  have hA : MeasurableSet {a : ℝ | tauSlot z a < (t : WithTop ℕ)} := measurableSet_tauSlot_lt hz ht
  have hμA : unitUniform {a : ℝ | tauSlot z a < (t : WithTop ℕ)} =
      (unitInterval.toNNReal q : ℝ≥0∞) := by
    have hr := unitUniform_real_tauSlot_lt hz ht
    rw [Measure.real] at hr
    have hfin : unitUniform {a : ℝ | tauSlot z a < (t : WithTop ℕ)} ≠ ⊤ := measure_ne_top _ _
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := q.2.1
    rw [← ENNReal.ofReal_toReal hfin, hr]
    change ENNReal.ofReal (q : ℝ) = (unitInterval.toNNReal q : ℝ≥0∞)
    rw [ENNReal.ofReal_eq_coe_nnreal hq_nn]
    rfl
  have hμAc : unitUniform {a : ℝ | tauSlot z a < (t : WithTop ℕ)}ᶜ =
      (unitInterval.toNNReal (unitInterval.symm q) : ℝ≥0∞) := by
    rw [prob_compl_eq_one_sub hA, hμA]
    have hsum : (unitInterval.toNNReal q : ℝ≥0∞) +
        (unitInterval.toNNReal (unitInterval.symm q) : ℝ≥0∞) = 1 := by
      rw [← ENNReal.coe_add, ← ENNReal.coe_one]
      congr 1
      ext
      simp [unitInterval.symm]
    exact (ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top (by rw [add_comm]; exact hsum)).symm
  by_cases h1 : (1 : ℕ) ∈ s <;> by_cases h0 : (0 : ℕ) ∈ s
  · have hpre : tauScheduledBefore z t ⁻¹' s = Set.univ := by
      ext a
      simp only [Set.mem_preimage, tauScheduledBefore_eq_indicator, Set.indicator_apply,
        Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      split_ifs <;> assumption
    simp [hpre, h1, h0]
  · have hpre : tauScheduledBefore z t ⁻¹' s = {a : ℝ | tauSlot z a < (t : WithTop ℕ)} := by
      ext a
      simp only [Set.mem_preimage, tauScheduledBefore_eq_indicator, Set.indicator_apply,
        Set.mem_ofPred_eq]
      split_ifs with hlt <;> simp [hlt, h1, h0]
    simp [hpre, h1, h0, hμA]
  · have hpre : tauScheduledBefore z t ⁻¹' s = {a : ℝ | tauSlot z a < (t : WithTop ℕ)}ᶜ := by
      ext a
      simp only [Set.mem_preimage, tauScheduledBefore_eq_indicator, Set.indicator_apply,
        Set.mem_compl_iff, Set.mem_ofPred_eq]
      split_ifs with hlt <;> simp [hlt, h1, h0]
    simp [hpre, h1, h0, hμAc]
  · have hpre : tauScheduledBefore z t ⁻¹' s = ∅ := by
      ext a
      simp only [Set.mem_preimage, tauScheduledBefore_eq_indicator, Set.indicator_apply,
        Set.mem_empty_iff_false, iff_false]
      split_ifs <;> assumption
    simp [hpre, h1, h0]

/-- If at least `k_e` vertices of edge `e` already have `z_{v,<t} ≥ 1`, then `p_t(e) = 0`. -/
theorem uncoveredProb_eq_zero_of_card_saturated {V E : Type*} [Fintype V]
    (H : GMSSCInstance V E) {z : V → ℕ → ℝ} (hz : ∀ v t, 0 ≤ z v t) (e : E) {t : ℕ} (ht : 1 ≤ t)
    (hsat : H.req e ≤ ((H.edge e).filter fun v ↦ 1 ≤ prefixLt (z v) t).card) :
    H.uncoveredProb z e t = 0 := by
  classical
  let _ : IsProbabilityMeasure (alphaMeasure V) := isProbabilityMeasure_alphaMeasure V
  rw [GMSSCInstance.uncoveredProb_eq_real]
  have hzero : alphaMeasure V
      {α | ∑ v ∈ H.edge e, tauScheduledBefore (z v) t (α v) < H.req e} = 0 := by
    have hrew : {α : V → ℝ | ∑ v ∈ H.edge e, tauScheduledBefore (z v) t (α v) < H.req e} =
        {α : V → ℝ | ¬ (H.req e ≤ ∑ v ∈ H.edge e, tauScheduledBefore (z v) t (α v))} := by
      ext α; simp
    rw [hrew, ← ae_iff]
    filter_upwards [ae_mem_alphaMeasure V] with α hα
    have hle : ((H.edge e).filter fun v ↦ 1 ≤ prefixLt (z v) t).card ≤
        ∑ v ∈ H.edge e, tauScheduledBefore (z v) t (α v) := by
      have h1 : ∀ v ∈ (H.edge e).filter fun v ↦ 1 ≤ prefixLt (z v) t,
          tauScheduledBefore (z v) t (α v) = 1 := by
        intro v hv
        have hv1 : 1 ≤ prefixLt (z v) t := (Finset.mem_filter.mp hv).2
        have hlt : tauSlot (z v) (α v) < (t : WithTop ℕ) :=
          (tauSlot_lt_coe_iff (hz v) (hα v).1 ht).mpr (le_trans (hα v).2 hv1)
        exact tauScheduledBefore_of_lt hlt
      calc ((H.edge e).filter fun v ↦ 1 ≤ prefixLt (z v) t).card
          = ∑ v ∈ (H.edge e).filter fun v ↦ 1 ≤ prefixLt (z v) t,
              tauScheduledBefore (z v) t (α v) := by
            rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ v ∈ H.edge e, tauScheduledBefore (z v) t (α v) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    exact le_trans hsat hle
  rw [Measure.real, hzero, ENNReal.toReal_zero]

/-- Conditional tail-bound bridge: if every vertex in `Q ⊆ e` (`|Q| < k_e`) is saturated before
time `t` (`z_{v,<t} ≥ 1`) and the remaining vertices satisfy
`(k_e - |Q|) * x ≤ ∑_{v ∈ e \ Q} min 1 z_{v,<t}` with `1 ≤ x`, then
`p_t(e) ≤ tailBoundSmooth (k_e - |Q|) x`. -/
theorem uncoveredProb_le_tailBoundSmooth {V E : Type*} [Fintype V] [DecidableEq V]
    (H : GMSSCInstance V E) {z : V → ℕ → ℝ} (hz : ∀ v t, 0 ≤ z v t) (e : E) {t : ℕ} (ht : 1 ≤ t)
    {Q : Finset V} (hQ : Q ⊆ H.edge e) (hQcard : Q.card < H.req e) {x : ℝ} (hx : 1 ≤ x)
    (hQsat : ∀ v ∈ Q, 1 ≤ prefixLt (z v) t)
    (hmean : ((H.req e - Q.card : ℕ) : ℝ) * x ≤
      ∑ v ∈ H.edge e \ Q, min 1 (prefixLt (z v) t)) :
    H.uncoveredProb z e t ≤ tailBoundSmooth (H.req e - Q.card) x := by
  let _ : IsProbabilityMeasure unitUniform := isProbabilityMeasure_unitUniform
  let _ : IsProbabilityMeasure (alphaMeasure V) := isProbabilityMeasure_alphaMeasure V
  let R : Finset V := H.edge e \ Q
  let Y : R → (V → ℝ) → ℕ := fun v α ↦ tauScheduledBefore (z v.1) t (α v.1)
  let q : R → unitInterval := fun v ↦
    ⟨min 1 (prefixLt (z v.1) t),
      ⟨le_min zero_le_one (prefixLt_nonneg (hz v.1) t), min_le_left _ _⟩⟩
  have hindep_all : iIndepFun (fun v (α : V → ℝ) ↦ tauScheduledBefore (z v) t (α v))
      (alphaMeasure V) :=
    iIndepFun_pi fun v ↦ (measurable_tauScheduledBefore (hz v) ht).aemeasurable
  have hindep_R : iIndepFun Y (alphaMeasure V) :=
    hindep_all.precomp Subtype.val_injective
  have hY_law : ∀ v : R, HasLaw (Y v) Ber((1 : ℕ), 0, q v) (alphaMeasure V) := fun v ↦ by
    have h1 := hasLaw_tauScheduledBefore_unitUniform (hz v.1) ht
    refine ⟨((measurable_tauScheduledBefore (hz v.1) ht).comp
      (measurable_pi_apply v.1)).aemeasurable, ?_⟩
    have hcomp : (alphaMeasure V).map (Y v) =
        ((alphaMeasure V).map (Function.eval v.1)).map (tauScheduledBefore (z v.1) t) := by
      rw [Measure.map_map (measurable_tauScheduledBefore (hz v.1) ht) (measurable_pi_apply v.1)]
      rfl
    rw [hcomp, alphaMeasure_map_eval v.1, h1.map_eq]
  have hlaw_sum := hindep_R.hasLaw_sum_poissonBinomialMeasure hY_law
  have hk_pos : 1 ≤ H.req e - Q.card := by omega
  have hset_le : (alphaMeasure V).real
      {α | ∑ v ∈ H.edge e, tauScheduledBefore (z v) t (α v) < H.req e} ≤
      (alphaMeasure V).real {α | ∑ v : R, Y v α ≤ H.req e - Q.card - 1} := by
    have hmono : alphaMeasure V
        {α | ∑ v ∈ H.edge e, tauScheduledBefore (z v) t (α v) < H.req e} ≤
        alphaMeasure V {α | ∑ v : R, Y v α ≤ H.req e - Q.card - 1} := by
      refine measure_mono_ae ?_
      filter_upwards [ae_mem_alphaMeasure V] with α hα hlt
      have hsplit : ∑ v ∈ H.edge e, tauScheduledBefore (z v) t (α v) =
          (∑ v ∈ Q, tauScheduledBefore (z v) t (α v)) +
            ∑ v ∈ R, tauScheduledBefore (z v) t (α v) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hQ]
      have hQsum : ∑ v ∈ Q, tauScheduledBefore (z v) t (α v) = Q.card := by
        have h1 : ∀ v ∈ Q, tauScheduledBefore (z v) t (α v) = 1 := fun v hv ↦ by
          have hlt' : tauSlot (z v) (α v) < (t : WithTop ℕ) :=
            (tauSlot_lt_coe_iff (hz v) (hα v).1 ht).mpr (le_trans (hα v).2 (hQsat v hv))
          exact tauScheduledBefore_of_lt hlt'
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
      have hRsum : ∑ v : R, Y v α = ∑ v ∈ R, tauScheduledBefore (z v) t (α v) :=
        Finset.sum_coe_sort R (fun v ↦ tauScheduledBefore (z v) t (α v))
      change ∑ v ∈ H.edge e, tauScheduledBefore (z v) t (α v) < H.req e at hlt
      change ∑ v : R, Y v α ≤ H.req e - Q.card - 1
      omega
    exact ENNReal.toReal_mono (measure_ne_top _ _) hmono
  have hprob_eq : (alphaMeasure V).real {α | ∑ v : R, Y v α ≤ H.req e - Q.card - 1} =
      (TauCeti.Probability.poissonBinomialMeasure q).real (Set.Iic (H.req e - Q.card - 1)) := by
    have hpre : {α | ∑ v : R, Y v α ≤ H.req e - Q.card - 1} =
        (fun α ↦ ∑ v : R, Y v α) ⁻¹' Set.Iic (H.req e - Q.card - 1) := rfl
    rw [hpre, ← hlaw_sum.map_eq, Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable hlaw_sum.aemeasurable measurableSet_Iic]
  have hmean' : ((H.req e - Q.card : ℕ) : ℝ) * x ≤ ∑ v : R, (q v : ℝ) := by
    have hR : ∑ v : R, (q v : ℝ) = ∑ v ∈ R, min 1 (prefixLt (z v) t) :=
      Finset.sum_coe_sort R (fun v ↦ min 1 (prefixLt (z v) t))
    rw [hR]; exact hmean
  exact le_trans hset_le
    (hprob_eq ▸ poissonBinomialMeasure_real_Iic_le_tailBoundSmooth q hk_pos hx hmean')

/-! ### Unified Kernel Rounding Expectation Bound (`E[Cov_σ(e)] ≤ C * c_z(e)`) -/

private lemma sum_Icc_mul_eq_add_tail (a b : ℕ) (p : ℕ → ℝ) :
    ∑ t ∈ Finset.Icc a b, (t : ℝ) * p t =
      (a : ℝ) * (∑ t ∈ Finset.Icc a b, p t) +
        ∑ s ∈ Finset.Icc (a + 1) b, ∑ t ∈ Finset.Icc s b, p t := by
  have h1 : ∀ t ∈ Finset.Icc a b,
      (t : ℝ) * p t = (a : ℝ) * p t + ∑ s ∈ Finset.Icc (a + 1) t, p t := by
    intro t ht
    have hta : a ≤ t := (Finset.mem_Icc.mp ht).1
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hsub : ((t + 1 - (a + 1) : ℕ) : ℝ) = (t : ℝ) - (a : ℝ) := by
      have : t + 1 - (a + 1) = t - a := by omega
      rw [this, Nat.cast_sub hta]
    rw [hsub]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  have hswap : ∑ t ∈ Finset.Icc a b, ∑ s ∈ Finset.Icc (a + 1) t, p t =
      ∑ t ∈ Finset.Icc a b, ∑ s ∈ Finset.Icc (a + 1) b, if s ≤ t then p t else 0 := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htb : t ≤ b := (Finset.mem_Icc.mp ht).2
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext s; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
  rw [hswap, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsa : a + 1 ≤ s := (Finset.mem_Icc.mp hs).1
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext t; simp only [Finset.mem_Icc, Finset.mem_filter]; omega

/-- **Unified kernel rounding expectation bound**: for any normalized LP solution `(x, u)`, any
nonnegative kernel `K` with row sums `∑_{s=1}^t K(t, s) ≤ C`, and any hyperedge `e` whose
threshold time `t_e` is attained and whose tentative cover time `Cov_τ(e)` is bounded by a finite
horizon `T ≥ t_e` on `(0, 1]^e`, Algorithm 1 satisfies
`E[Cov_σ(e)] ≤ C * c_z(e)` and `E[Cov_τ(e)] ≤ c_z(e)`. -/
theorem expect_coverTime_le_mul_roundedEdgeCost {V E : Type*} [Fintype V] [DecidableEq V]
    (H : GMSSCInstance V E) {x : V → ℕ → ℝ} {u : E → ℕ → ℝ} (hLP : IsNormalizedLP H x u)
    {K : ℕ → ℕ → ℝ} (hK_nn : ∀ t s, 0 ≤ K t s) {C : ℝ}
    (hK_row : ∀ t, 1 ≤ t → ∑ s ∈ Finset.Icc 1 t, K t s ≤ C)
    (e : E)
    (h_reach : ∃ t : ℕ, 1 ≤ t ∧ 1 ≤ prefixLe (zE K u e) t)
    (h_kc : ∀ t, 1 ≤ t → (H.req e : ℝ) * prefixLe (zE K u e) t ≤
      ∑ v ∈ H.edge e, prefixLe (zV K x v) t)
    (h_fin : ∃ T : ℕ, thresholdTime K u e ≤ T ∧
      ∀ α : V → ℝ, (∀ v ∈ H.edge e, α v ∈ Set.Ioc (0 : ℝ) 1) →
        H.tauCoverTime (zV K x) α e ≤ (T : WithTop ℕ)) :
    (∫ ω : RoundingSpace V,
        (H.coverTime (kernelAlphaPointRounding (zV K x) ω) e : ℝ) ∂(roundingMeasure V) ≤
      C * H.roundedEdgeCost K x u e) ∧
    (∫ α : V → ℝ,
        ((WithTop.untopD (0 : ℕ) (H.tauCoverTime (zV K x) α e) : ℕ) : ℝ) ∂(alphaMeasure V) ≤
      H.roundedEdgeCost K x u e) := by
  let _ : IsProbabilityMeasure unitUniform := isProbabilityMeasure_unitUniform
  let _ : IsProbabilityMeasure (alphaMeasure V) := isProbabilityMeasure_alphaMeasure V
  let _ : IsProbabilityMeasure (roundingMeasure V) := isProbabilityMeasure_roundingMeasure V
  have hzV_nn : ∀ v t, 0 ≤ zV K x v t := fun v t ↦ kernelApply_nonneg hK_nn (hLP.x_nonneg v) t
  have hzE_nn : ∀ t, 0 ≤ zE K u e t := fun t ↦ kernelApply_nonneg hK_nn (edgeIncr_nonneg hLP e) t
  set te : ℕ := thresholdTime K u e
  have hte1 : 1 ≤ te := one_le_thresholdTime h_reach
  have hte_z : 1 ≤ prefixLe (zE K u e) te := one_le_prefixLe_thresholdTime h_reach
  obtain ⟨T, hteT, hT_cov⟩ := h_fin
  -- Edge-coordinate restriction map `π_e : (V → ℝ) → (H.edge e → ℝ)`.
  let S : Finset V := H.edge e
  let πe : (V → ℝ) → (S → ℝ) := fun α v ↦ α v.1
  have hπe_meas : Measurable πe := Measurable.of_eval fun v ↦ measurable_pi_apply v.1
  let edgeCount : ℕ → (S → ℝ) → ℕ := fun s β ↦ ∑ v : S, tauScheduledBy (zV K x v.1) s (β v)
  have hedgeCount_meas : ∀ s, 1 ≤ s → Measurable (edgeCount s) := fun s hs ↦
    Finset.measurable_sum Finset.univ fun v _ ↦
      (measurable_tauScheduledBy (hzV_nn v.1) hs).comp (measurable_pi_apply v)
  have hedgeCount_eq : ∀ s (α : V → ℝ),
      edgeCount s (πe α) = ∑ v ∈ H.edge e, tauScheduledBy (zV K x v) s (α v) := fun s α ↦
    Finset.sum_coe_sort S (fun v ↦ tauScheduledBy (zV K x v) s (α v))
  let Ele : ℕ → Set (S → ℝ) := fun s ↦ {β | H.req e ≤ edgeCount s β}
  have hEle_meas : ∀ s, 1 ≤ s → MeasurableSet (Ele s) := fun s hs ↦
    (measurableSet_Ici (a := H.req e)).preimage (hedgeCount_meas s hs)
  have hEle_mono : ∀ {s₁ s₂ : ℕ}, s₁ ≤ s₂ → Ele s₁ ⊆ Ele s₂ := fun hle β hβ ↦
    le_trans hβ (Finset.sum_le_sum fun v _ ↦ tauScheduledBy_mono (zV K x v.1) (β v) hle)
  -- Partition of `Ele T` into disjoint measurable cells `B t` (`t ∈ Icc te T`).
  let B : ℕ → Set (S → ℝ) := fun t ↦ if t = te then Ele te else Ele t \ Ele (t - 1)
  have hB_meas : ∀ t ∈ Finset.Icc te T, MeasurableSet (B t) := fun t ht ↦ by
    have hte_le : te ≤ t := (Finset.mem_Icc.mp ht).1
    dsimp [B]
    split_ifs with heq
    · exact hEle_meas te hte1
    · exact (hEle_meas t (by omega)).diff (hEle_meas (t - 1) (by omega))
  let A : ℕ → Set (V → ℝ) := fun t ↦ πe ⁻¹' B t
  have hA_meas : ∀ t ∈ Finset.Icc te T, MeasurableSet (A t) := fun t ht ↦
    (hB_meas t ht).preimage hπe_meas
  have hB_disj : Set.PairwiseDisjoint (Finset.Icc te T : Set ℕ) B := by
    intro t₁ ht₁ t₂ ht₂ hne
    rw [Finset.mem_coe, Finset.mem_Icc] at ht₁ ht₂
    rw [Function.onFun, Set.disjoint_left]
    intro β h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1' : β ∈ Ele t₁ := by
        dsimp [B] at h1
        split_ifs at h1 with heq
        · exact heq ▸ h1
        · exact h1.1
      have h2' : β ∉ Ele (t₂ - 1) := by
        dsimp [B] at h2; rw [ite_eq_right (by omega)] at h2; exact h2.2
      exact h2' (hEle_mono (by omega : t₁ ≤ t₂ - 1) h1')
    · have h2' : β ∈ Ele t₂ := by
        dsimp [B] at h2
        split_ifs at h2 with heq
        · exact heq ▸ h2
        · exact h2.1
      have h1' : β ∉ Ele (t₁ - 1) := by
        dsimp [B] at h1; rw [ite_eq_right (by omega)] at h1; exact h1.2
      exact h1' (hEle_mono (by omega : t₂ ≤ t₁ - 1) h2')
  have hA_disj : Set.PairwiseDisjoint (Finset.Icc te T : Set ℕ) A :=
    fun t₁ ht₁ t₂ ht₂ hne ↦ (hB_disj ht₁ ht₂ hne).preimage πe
  -- Union of `B t` over `Icc s T` equals `Ele T \ Ele (s - 1)` for `te < s ≤ T`.
  have hB_union_all : ⋃ t ∈ Finset.Icc te T, B t = Ele T := by
    ext β
    simp only [Set.mem_iUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨t, ⟨_, htT⟩, hβ⟩
      have : β ∈ Ele t := by
        dsimp [B] at hβ
        split_ifs at hβ with heq
        · exact heq ▸ hβ
        · exact hβ.1
      exact hEle_mono htT this
    · intro hβ
      by_cases hte' : β ∈ Ele te
      · exact ⟨te, ⟨le_rfl, hteT⟩, by simp [B, hte']⟩
      · classical
        have hex : ∃ t : ℕ, te ≤ t ∧ β ∈ Ele t := ⟨T, hteT, hβ⟩
        let t₀ := Nat.find hex
        have ht₀_spec := Nat.find_spec hex
        have ht₀_le : t₀ ≤ T := Nat.find_min' hex ⟨hteT, hβ⟩
        have ht₀_ne : t₀ ≠ te := fun h ↦ hte' (h ▸ ht₀_spec.2)
        have hprev : β ∉ Ele (t₀ - 1) := fun h ↦ by
          have hlt : t₀ - 1 < t₀ := by omega
          exact Nat.find_min hex hlt ⟨by omega, h⟩
        refine ⟨t₀, ⟨ht₀_spec.1, ht₀_le⟩, ?_⟩
        dsimp [B]
        rw [ite_eq_right ht₀_ne]
        exact ⟨ht₀_spec.2, hprev⟩
  have hB_union_tail : ∀ s ∈ Finset.Icc (te + 1) T,
      ⋃ t ∈ Finset.Icc s T, B t = Ele T \ Ele (s - 1) := by
    intro s hs
    have hs1 : te + 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hsT : s ≤ T := (Finset.mem_Icc.mp hs).2
    ext β
    simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_sdiff]
    constructor
    · rintro ⟨t, ⟨hst, htT⟩, hβ⟩
      dsimp [B] at hβ
      rw [ite_eq_right (by omega : t ≠ te)] at hβ
      refine ⟨hEle_mono htT hβ.1, fun hsm1 ↦ hβ.2 (hEle_mono (by omega : s - 1 ≤ t - 1) hsm1)⟩
    · rintro ⟨hT', hnot⟩
      classical
      have hex : ∃ t : ℕ, s ≤ t ∧ β ∈ Ele t := ⟨T, hsT, hT'⟩
      let t₀ := Nat.find hex
      have ht₀_spec := Nat.find_spec hex
      have ht₀_le : t₀ ≤ T := Nat.find_min' hex ⟨hsT, hT'⟩
      have hprev : β ∉ Ele (t₀ - 1) := by
        by_cases heq : t₀ = s
        · rwa [heq]
        · intro h
          exact Nat.find_min hex (by omega : t₀ - 1 < t₀) ⟨by omega, h⟩
      refine ⟨t₀, ⟨ht₀_spec.1, ht₀_le⟩, ?_⟩
      dsimp [B]
      rw [ite_eq_right (show t₀ ≠ te by omega)]
      exact ⟨ht₀_spec.2, hprev⟩
  -- `πe ⁻¹' Ele T` has `alphaMeasure V`-measure `1`.
  have hae_EleT : ∀ᵐ α : V → ℝ ∂(alphaMeasure V), α ∈ πe ⁻¹' Ele T := by
    filter_upwards [ae_mem_alphaMeasure V] with α hα
    have hcov := hT_cov α fun v _ ↦ hα v
    have hiff := (H.tauCoverTime_le_coe_iff (zV K x) α e (by omega : 1 ≤ T)).mp hcov
    change H.req e ≤ edgeCount T (πe α)
    rwa [hedgeCount_eq T α]
  have hsum_A_one : ∑ t ∈ Finset.Icc te T, (alphaMeasure V).real (A t) = 1 := by
    have hunion_m : alphaMeasure V (⋃ t ∈ Finset.Icc te T, A t) =
        ∑ t ∈ Finset.Icc te T, alphaMeasure V (A t) :=
      measure_biUnion_finset hA_disj fun t ht ↦ hA_meas t ht
    have hfull : alphaMeasure V (⋃ t ∈ Finset.Icc te T, A t) = 1 := by
      have heq : ⋃ t ∈ Finset.Icc te T, A t = πe ⁻¹' Ele T := by
        rw [← Set.preimage_iUnion₂, hB_union_all]
      rw [heq]
      have hcompl : alphaMeasure V (πe ⁻¹' Ele T)ᶜ = 0 := ae_iff.mp hae_EleT
      have htot := measure_add_measure_compl ((hEle_meas T (by omega)).preimage hπe_meas)
        (μ := alphaMeasure V)
      rw [hcompl, add_zero, measure_univ] at htot
      exact htot
    have : ∑ t ∈ Finset.Icc te T, (alphaMeasure V).real (A t) =
        (∑ t ∈ Finset.Icc te T, alphaMeasure V (A t)).toReal := by
      rw [ENNReal.toReal_sum fun t _ ↦ measure_ne_top _ _]; rfl
    rw [this, ← hunion_m, hfull, ENNReal.toReal_one]
  -- Tail sum `∑_{t=s}^T μ.real (A t) = H.uncoveredProb (zV K x) e s` for `te + 1 ≤ s ≤ T`.
  have htail_A_eq : ∀ s ∈ Finset.Icc (te + 1) T,
      ∑ t ∈ Finset.Icc s T, (alphaMeasure V).real (A t) = H.uncoveredProb (zV K x) e s := by
    intro s hs
    have hs1 : te + 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hdisj_s : Set.PairwiseDisjoint (Finset.Icc s T : Set ℕ) A :=
      hA_disj.subset (Finset.coe_subset.mpr (Finset.Icc_subset_Icc (by omega) le_rfl))
    have hunion_m : alphaMeasure V (⋃ t ∈ Finset.Icc s T, A t) =
        ∑ t ∈ Finset.Icc s T, alphaMeasure V (A t) :=
      measure_biUnion_finset hdisj_s fun t ht ↦
        hA_meas t (Finset.Icc_subset_Icc (by omega) le_rfl ht)
    have hae_eq : (⋃ t ∈ Finset.Icc s T, A t : Set (V → ℝ)) =ᵐ[alphaMeasure V]
        {α | ∑ v ∈ H.edge e, tauScheduledBefore (zV K x v) s (α v) < H.req e} := by
      have heq_set : ⋃ t ∈ Finset.Icc s T, A t = πe ⁻¹' (Ele T \ Ele (s - 1)) := by
        rw [← Set.preimage_iUnion₂, hB_union_tail s hs]
      rw [heq_set]
      filter_upwards [hae_EleT] with α hαT
      simp only [Set.mem_preimage, Set.mem_sdiff]
      have h1 : α ∈ πe ⁻¹' Ele T := hαT
      have h2 : ¬ (πe α ∈ Ele (s - 1)) ↔
          ∑ v ∈ H.edge e, tauScheduledBefore (zV K x v) s (α v) < H.req e := by
        change ¬ (H.req e ≤ edgeCount (s - 1) (πe α)) ↔ _
        rw [hedgeCount_eq (s - 1) α, ← H.tauCoverTime_le_coe_iff (zV K x) α e (by omega),
          ← H.coe_le_tauCoverTime_iff (zV K x) α e (by omega)]
        cases H.tauCoverTime (zV K x) α e with
        | top => simp
        | coe m =>
          change ¬ (m : WithTop ℕ) ≤ ((s - 1 : ℕ) : WithTop ℕ) ↔ (s : WithTop ℕ) ≤ (m : WithTop ℕ)
          rw [Nat.cast_le, Nat.cast_le]
          omega
      exact ⟨fun h ↦ h2.mp h.2, fun h ↦ ⟨h1, h2.mpr h⟩⟩
    have hm_eq := measure_congr hae_eq
    have hsum_eq : ∑ t ∈ Finset.Icc s T, (alphaMeasure V).real (A t) =
        (alphaMeasure V (⋃ t ∈ Finset.Icc s T, A t)).toReal := by
      rw [hunion_m, ENNReal.toReal_sum fun t _ ↦ measure_ne_top _ _]; rfl
    rw [hsum_eq, hm_eq]
    rfl
  -- For `s > T`, `H.uncoveredProb (zV K x) e s = 0`.
  have huncov_gt_T : ∀ s : ℕ, T < s → H.uncoveredProb (zV K x) e s = 0 := by
    intro s hs
    rw [GMSSCInstance.uncoveredProb_eq_real]
    have hzero : alphaMeasure V
        {α | ∑ v ∈ H.edge e, tauScheduledBefore (zV K x v) s (α v) < H.req e} = 0 := by
      have hrew : {α : V → ℝ | ∑ v ∈ H.edge e, tauScheduledBefore (zV K x v) s (α v) < H.req e} =
          {α : V → ℝ | ¬ (H.req e ≤ ∑ v ∈ H.edge e, tauScheduledBefore (zV K x v) s (α v))} := by
        ext α; simp
      rw [hrew, ← ae_iff]
      filter_upwards [ae_mem_alphaMeasure V] with α hα
      have hcov := hT_cov α fun v _ ↦ hα v
      have hnot : ¬ ((s : WithTop ℕ) ≤ H.tauCoverTime (zV K x) α e) :=
        not_le_of_gt (lt_of_le_of_lt hcov (WithTop.coe_lt_coe.mpr hs))
      have hiff := H.coe_le_tauCoverTime_iff (zV K x) α e (by omega : 1 ≤ s)
      exact not_lt.mp (fun hlt ↦ hnot (hiff.mpr hlt))
    rw [Measure.real, hzero, ENNReal.toReal_zero]
  -- Identify `∑_{t = te}^T t * μ.real (A t) = H.roundedEdgeCost K x u e`.
  have hcost_eq : ∑ t ∈ Finset.Icc te T, (t : ℝ) * (alphaMeasure V).real (A t) =
      H.roundedEdgeCost K x u e := by
    rw [sum_Icc_mul_eq_add_tail te T, hsum_A_one, mul_one,
      GMSSCInstance.roundedEdgeCost_eq_add_tsum]
    change (te : ℝ) + ∑ s ∈ Finset.Icc (te + 1) T, ∑ t ∈ Finset.Icc s T,
        (alphaMeasure V).real (A t) =
      (te : ℝ) + ∑' s : ℕ, if te < s then H.uncoveredProb (zV K x) e s else 0
    congr 1
    rw [Finset.sum_congr rfl htail_A_eq]
    rw [tsum_eq_sum (s := Finset.Icc (te + 1) T)]
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs1 : te < s := by have := (Finset.mem_Icc.mp hs).1; omega
      simp [hs1]
    · intro s hs
      simp only [Finset.mem_Icc, not_and, not_le] at hs
      split_ifs with hlt
      · exact huncov_gt_T s (hs (by omega))
      · rfl
  -- Prove the second claim (`E[Cov_τ(e)] ≤ c_z(e)`).
  have htau_bound : ∫ α : V → ℝ,
      ((WithTop.untopD (0 : ℕ) (H.tauCoverTime (zV K x) α e) : ℕ) : ℝ)
      ∂(alphaMeasure V) ≤ H.roundedEdgeCost K x u e := by
    let g : (V → ℝ) → ℝ := fun α ↦
      ∑ t ∈ Finset.Icc te T, Set.indicator (A t) (fun _ ↦ (t : ℝ)) α
    have hg_int : Integrable g (alphaMeasure V) :=
      integrable_finsetSum _ fun t ht ↦ (integrable_const (t : ℝ)).indicator (hA_meas t ht)
    have hg_eq : ∫ α : V → ℝ, g α ∂(alphaMeasure V) = H.roundedEdgeCost K x u e := by
      rw [← hcost_eq]
      dsimp [g]
      rw [integral_finsetSum (Finset.Icc te T) fun t ht ↦
        (integrable_const (t : ℝ)).indicator (hA_meas t ht)]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [integral_indicator (hA_meas t ht), setIntegral_const, smul_eq_mul, mul_comm]
    have htau_int : Integrable
        (fun α : V → ℝ ↦ ((WithTop.untopD (0 : ℕ) (H.tauCoverTime (zV K x) α e) : ℕ) : ℝ))
        (alphaMeasure V) := by
      have hmeas : Measurable
          (fun α : V → ℝ ↦ ((WithTop.untopD (0 : ℕ) (H.tauCoverTime (zV K x) α e) : ℕ) : ℝ)) := by
        intro s _
        have heq : (fun α : V → ℝ ↦
              ((WithTop.untopD (0 : ℕ) (H.tauCoverTime (zV K x) α e) : ℕ) : ℝ)) ⁻¹' s =
            ⋃ k ∈ {k : ℕ | (k : ℝ) ∈ s},
              {α : V → ℝ | WithTop.untopD (0 : ℕ) (H.tauCoverTime (zV K x) α e) = k} := by
          ext α; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
          exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨k, hk, he⟩ ↦ by rwa [he]⟩
        rw [heq]
        refine MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦ ?_
        have hzero_before1 : ∀ α : V → ℝ,
            ∑ v ∈ H.edge e, tauScheduledBefore (zV K x v) 1 (α v) = 0 := fun α ↦
          Finset.sum_eq_zero fun v _ ↦ tauScheduledBefore_one (zV K x v) (α v)
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · have h0 : {α : V → ℝ | (H.tauCoverTime (zV K x) α e).untopD (0 : ℕ) = 0} =
              ⋂ t : ℕ, if 1 ≤ t then (πe ⁻¹' Ele t)ᶜ else Set.univ := by
            ext α
            simp only [Set.mem_ofPred_eq, Set.mem_iInter]
            cases hτ : H.tauCoverTime (zV K x) α e with
            | top =>
              simp only [WithTop.untopD_top, true_iff]
              intro t
              split_ifs with ht
              · change ¬ (H.req e ≤ edgeCount t (πe α))
                rw [hedgeCount_eq, ← H.tauCoverTime_le_coe_iff (zV K x) α e ht, hτ]
                exact not_le_of_gt (WithTop.coe_lt_top _)
              · trivial
            | coe m =>
              have hm1 : 1 ≤ m := by
                have := (H.coe_le_tauCoverTime_iff (zV K x) α e le_rfl).mpr
                  (by rw [hzero_before1 α]; exact H.req_pos e)
                rw [hτ] at this; exact WithTop.coe_le_coe.mp this
              simp only [WithTop.untopD_coe]
              constructor
              · intro h0; omega
              · intro hall
                have := hall m
                simp only [hm1, ↓reduceIte] at this
                change ¬ (H.req e ≤ edgeCount m (πe α)) at this
                rw [hedgeCount_eq, ← H.tauCoverTime_le_coe_iff (zV K x) α e hm1, hτ] at this
                exact absurd le_rfl this
          rw [h0]
          refine MeasurableSet.iInter fun t ↦ ?_
          split_ifs with ht
          · exact ((hEle_meas t ht).preimage hπe_meas).compl
          · exact MeasurableSet.univ
        · have hk_eq : {α : V → ℝ | (H.tauCoverTime (zV K x) α e).untopD (0 : ℕ) = k} =
              if k = 1 then πe ⁻¹' Ele 1 else (πe ⁻¹' Ele k) \ (πe ⁻¹' Ele (k - 1)) := by
            ext α
            simp only [Set.mem_ofPred_eq]
            cases hτ : H.tauCoverTime (zV K x) α e with
            | top =>
              simp only [WithTop.untopD_top, show (0 : ℕ) ≠ k by omega, false_iff]
              split_ifs with hk1
              · change ¬ (H.req e ≤ edgeCount 1 (πe α))
                rw [hedgeCount_eq, ← H.tauCoverTime_le_coe_iff (zV K x) α e le_rfl, hτ]
                exact not_le_of_gt (WithTop.coe_lt_top _)
              · rintro ⟨h1, _⟩
                change H.req e ≤ edgeCount k (πe α) at h1
                rw [hedgeCount_eq, ← H.tauCoverTime_le_coe_iff (zV K x) α e hk, hτ] at h1
                exact absurd h1 (not_le_of_gt (WithTop.coe_lt_top _))
            | coe m =>
              simp only [WithTop.untopD_coe]
              have hm1 : 1 ≤ m := by
                have := (H.coe_le_tauCoverTime_iff (zV K x) α e le_rfl).mpr
                  (by rw [hzero_before1 α]; exact H.req_pos e)
                rw [hτ] at this; exact WithTop.coe_le_coe.mp this
              split_ifs with hk1
              · subst hk1
                change m = 1 ↔ H.req e ≤ edgeCount 1 (πe α)
                rw [hedgeCount_eq, ← H.tauCoverTime_le_coe_iff (zV K x) α e le_rfl, hτ]
                change m = 1 ↔ (m : WithTop ℕ) ≤ ((1 : ℕ) : WithTop ℕ)
                rw [Nat.cast_le]; omega
              · change m = k ↔ H.req e ≤ edgeCount k (πe α) ∧
                  ¬ (H.req e ≤ edgeCount (k - 1) (πe α))
                rw [hedgeCount_eq, hedgeCount_eq,
                  ← H.tauCoverTime_le_coe_iff (zV K x) α e hk,
                  ← H.tauCoverTime_le_coe_iff (zV K x) α e (by omega), hτ]
                change m = k ↔ (m : WithTop ℕ) ≤ (k : WithTop ℕ) ∧
                  ¬ ((m : WithTop ℕ) ≤ ((k - 1 : ℕ) : WithTop ℕ))
                rw [Nat.cast_le, Nat.cast_le]; omega
          rw [hk_eq]
          split_ifs with hk1
          · exact (hEle_meas 1 le_rfl).preimage hπe_meas
          · exact ((hEle_meas k hk).preimage hπe_meas).diff
              ((hEle_meas (k - 1) (by omega)).preimage hπe_meas)
      refine Integrable.of_bound hmeas.aestronglyMeasurable (T : ℝ) ?_
      filter_upwards [ae_mem_alphaMeasure V] with α hα
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      have hcov := hT_cov α fun v _ ↦ hα v
      cases hτ : H.tauCoverTime (zV K x) α e with
      | top => rw [hτ] at hcov; exact absurd hcov (not_le_of_gt (WithTop.coe_lt_top _))
      | coe m =>
        rw [hτ] at hcov
        simp only [WithTop.untopD_coe]
        exact_mod_cast WithTop.coe_le_coe.mp hcov
    rw [← hg_eq]
    refine integral_mono_ae htau_int hg_int ?_
    filter_upwards [hae_EleT] with α hαT
    have hmem : α ∈ ⋃ t ∈ Finset.Icc te T, A t := by
      rw [← Set.preimage_iUnion₂, hB_union_all]; exact hαT
    obtain ⟨t, ht, hαt⟩ := Set.mem_iUnion₂.mp hmem
    have hte_le : te ≤ t := (Finset.mem_Icc.mp ht).1
    have hgs : g α = (t : ℝ) := by
      dsimp [g]
      rw [Finset.sum_eq_single t]
      · simp [Set.indicator_of_mem hαt]
      · intro s hs hne
        have hnot : α ∉ A s := fun hαs ↦ Set.disjoint_left.mp (hA_disj hs ht hne) hαs hαt
        simp [Set.indicator_of_notMem hnot]
      · intro hnot; exact absurd ht hnot
    rw [hgs]
    have hEle_t : πe α ∈ Ele t := by
      dsimp [A, B] at hαt
      split_ifs at hαt with heq
      · exact heq ▸ hαt
      · exact hαt.1
    have hcov_t : H.tauCoverTime (zV K x) α e ≤ (t : WithTop ℕ) :=
      (H.tauCoverTime_le_coe_iff (zV K x) α e (by omega)).mpr (by rwa [← hedgeCount_eq])
    cases hτ : H.tauCoverTime (zV K x) α e with
    | top => rw [hτ] at hcov_t; exact absurd hcov_t (not_le_of_gt (WithTop.coe_lt_top _))
    | coe m =>
      rw [hτ] at hcov_t
      simp only [WithTop.untopD_coe]
      exact_mod_cast WithTop.coe_le_coe.mp hcov_t
  -- Prove the main claim `E[Cov_σ(e)] ≤ C * c_z(e)`.
  refine ⟨?_, htau_bound⟩
  let cellBound : ℕ → (V → ℝ) → ℝ := fun t α ↦
    (H.req e : ℝ) + ∑ w ∈ Finset.univ \ H.edge e, (tauScheduledBy (zV K x w) t (α w) : ℝ)
  let upper : (V → ℝ) → ℝ := fun α ↦
    ∑ t ∈ Finset.Icc te T, Set.indicator (A t) (cellBound t) α
  have hcell_int : ∀ t ∈ Finset.Icc te T,
      Integrable (Set.indicator (A t) (cellBound t)) (alphaMeasure V) := by
    intro t ht
    have ht1 : 1 ≤ t := by have := (Finset.mem_Icc.mp ht).1; omega
    have hcb_int : Integrable (cellBound t) (alphaMeasure V) := by
      refine Integrable.add (integrable_const _) (integrable_finsetSum _ fun w _ ↦ ?_)
      have hm : Measurable fun α : V → ℝ ↦ (tauScheduledBy (zV K x w) t (α w) : ℝ) :=
        measurable_from_top.comp ((measurable_tauScheduledBy (hzV_nn w) ht1).comp
          (measurable_pi_apply w))
      refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
      filter_upwards with α
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast tauScheduledBy_le_one (zV K x w) t (α w)
    exact hcb_int.indicator (hA_meas t ht)
  have hupper_int : Integrable upper (alphaMeasure V) :=
    integrable_finsetSum _ hcell_int
  have hupper_prod_int : Integrable (fun ω : RoundingSpace V ↦ upper ω.1) (roundingMeasure V) := by
    rw [roundingMeasure_eq_prod]
    exact hupper_int.comp_fst (μ := alphaMeasure V) (ν := alphaMeasure V)
  have hdom : ∫ ω : RoundingSpace V,
        (H.coverTime (kernelAlphaPointRounding (zV K x) ω) e : ℝ) ∂(roundingMeasure V) ≤
      ∫ α : V → ℝ, upper α ∂(alphaMeasure V) := by
    have hfst : ∫ ω : RoundingSpace V, upper ω.1 ∂(roundingMeasure V) =
        ∫ α : V → ℝ, upper α ∂(alphaMeasure V) := by
      rw [roundingMeasure_eq_prod,
        MeasureTheory.integral_prod (fun ω : RoundingSpace V ↦ upper ω.1)
          (roundingMeasure_eq_prod V ▸ hupper_prod_int)]
      simp only [integral_const, probReal_univ, one_smul]
    rw [← hfst]
    refine integral_mono_ae (integrable_coverTime_rounding H hzV_nn e) hupper_prod_int ?_
    have hae_prod : ∀ᵐ ω : RoundingSpace V ∂(roundingMeasure V), ω.1 ∈ πe ⁻¹' Ele T :=
      (Measure.quasiMeasurePreserving_fst (μ := alphaMeasure V) (ν := alphaMeasure V)).ae hae_EleT
    filter_upwards [hae_prod] with ω hωT
    have hmem : ω.1 ∈ ⋃ t ∈ Finset.Icc te T, A t := by
      rw [← Set.preimage_iUnion₂, hB_union_all]; exact hωT
    obtain ⟨t, ht, hωt⟩ := Set.mem_iUnion₂.mp hmem
    have ht1 : 1 ≤ t := by have := (Finset.mem_Icc.mp ht).1; omega
    have hup_val : upper ω.1 = cellBound t ω.1 := by
      dsimp [upper]
      rw [Finset.sum_eq_single t]
      · simp [Set.indicator_of_mem hωt]
      · intro s hs hne
        have hnot : ω.1 ∉ A s := fun hωs ↦ Set.disjoint_left.mp (hA_disj hs ht hne) hωs hωt
        simp [Set.indicator_of_notMem hnot]
      · intro hnot; exact absurd ht hnot
    rw [hup_val]
    have hEle_t : πe ω.1 ∈ Ele t := by
      dsimp [A, B] at hωt
      split_ifs at hωt with heq
      · exact heq ▸ hωt
      · exact hωt.1
    have hcov_t : H.tauCoverTime (zV K x) ω.1 e ≤ (t : WithTop ℕ) :=
      (H.tauCoverTime_le_coe_iff (zV K x) ω.1 e ht1).mpr (by rwa [← hedgeCount_eq])
    have hpt := H.coverTime_rounding_le (zV K x) ω e ht1 hcov_t
    have hpt_real : (H.coverTime (kernelAlphaPointRounding (zV K x) ω) e : ℝ) ≤
        ((H.req e + ∑ w ∈ Finset.univ \ H.edge e,
          tauScheduledBy (zV K x w) t (ω.1 w) : ℕ) : ℝ) := by exact_mod_cast hpt
    simpa [cellBound] using hpt_real
  have hindep_coords : iIndepFun (fun v (α : V → ℝ) ↦ α v) (alphaMeasure V) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hcell_bound : ∀ t ∈ Finset.Icc te T,
      ∫ α : V → ℝ, Set.indicator (A t) (cellBound t) α ∂(alphaMeasure V) ≤
        C * (t : ℝ) * (alphaMeasure V).real (A t) := by
    intro t ht
    have hte_t : te ≤ t := (Finset.mem_Icc.mp ht).1
    have ht1 : 1 ≤ t := by omega
    rw [integral_indicator (hA_meas t ht)]
    have hsum_int : ∀ w ∈ Finset.univ \ H.edge e,
        IntegrableOn (fun α : V → ℝ ↦ (tauScheduledBy (zV K x w) t (α w) : ℝ))
          (A t) (alphaMeasure V) := by
      intro w _
      have hm : Measurable fun α : V → ℝ ↦ (tauScheduledBy (zV K x w) t (α w) : ℝ) :=
        measurable_from_top.comp ((measurable_tauScheduledBy (hzV_nn w) ht1).comp
          (measurable_pi_apply w))
      refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
      filter_upwards with α
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast tauScheduledBy_le_one (zV K x w) t (α w)
    have hsplit : ∫ α in A t, cellBound t α ∂(alphaMeasure V) =
        (H.req e : ℝ) * (alphaMeasure V).real (A t) +
          ∑ w ∈ Finset.univ \ H.edge e,
            ∫ α in A t, (tauScheduledBy (zV K x w) t (α w) : ℝ) ∂(alphaMeasure V) := by
      dsimp [cellBound]
      rw [integral_add (integrable_const _) (integrable_finsetSum _ hsum_int),
        setIntegral_const, smul_eq_mul, mul_comm,
        integral_finsetSum _ hsum_int]
    rw [hsplit]
    have hterm_le : ∀ w ∈ Finset.univ \ H.edge e,
        ∫ α in A t, (tauScheduledBy (zV K x w) t (α w) : ℝ) ∂(alphaMeasure V) ≤
          prefixLe (zV K x w) t * (alphaMeasure V).real (A t) := by
      intro w hw
      have hw_not : w ∉ H.edge e := (Finset.mem_sdiff.mp hw).2
      let Ew_raw : Set ℝ := {a : ℝ | tauSlot (zV K x w) a ≤ (t : WithTop ℕ)}
      have hEw_raw_meas : MeasurableSet Ew_raw := measurableSet_tauSlot_le (hzV_nn w) ht1
      let Ew : Set (V → ℝ) := (fun α : V → ℝ ↦ α w) ⁻¹' Ew_raw
      have hEw_meas : MeasurableSet Ew := hEw_raw_meas.preimage (measurable_pi_apply w)
      have hind_eq : (fun α : V → ℝ ↦ (tauScheduledBy (zV K x w) t (α w) : ℝ)) =
          Set.indicator Ew (fun _ ↦ (1 : ℝ)) := by
        ext α
        simp only [tauScheduledBy_eq_indicator, Ew, Ew_raw, Set.indicator_apply, Set.mem_ofPred_eq]
        by_cases hle : tauSlot (zV K x w) (α w) ≤ (t : WithTop ℕ) <;> simp [hle]
      rw [hind_eq, setIntegral_indicator hEw_meas, setIntegral_const, smul_eq_mul, mul_one]
      have hdisj_sw : Disjoint S {w} := Finset.disjoint_singleton_right.mpr hw_not
      have hindep_sw : IndepFun πe (fun α : V → ℝ ↦ α w) (alphaMeasure V) := by
        have h1 := hindep_coords.indepFun_finset S {w} hdisj_sw (fun v ↦ measurable_pi_apply v)
        exact h1.comp measurable_id (measurable_pi_apply ⟨w, Finset.mem_singleton_self w⟩)
      have hmul : alphaMeasure V (A t ∩ Ew) = alphaMeasure V (A t) * alphaMeasure V Ew := by
        simpa [A, Ew] using hindep_sw.measure_inter_preimage_eq_mul (B t) Ew_raw
          (hB_meas t ht) hEw_raw_meas
      have hreal_mul : (alphaMeasure V).real (A t ∩ Ew) =
          (alphaMeasure V).real (A t) * (alphaMeasure V).real Ew := by
        rw [Measure.real, Measure.real, Measure.real, hmul, ENNReal.toReal_mul]
      have hEw_val : (alphaMeasure V).real Ew = min 1 (prefixLe (zV K x w) t) := by
        have hmp := (measurePreserving_eval (fun _ : V ↦ unitUniform) w).measure_preimage
          hEw_raw_meas.nullMeasurableSet
        have hreal : (alphaMeasure V).real Ew = unitUniform.real Ew_raw := by
          rw [Measure.real, Measure.real]; exact congrArg ENNReal.toReal hmp
        rw [hreal]
        exact unitUniform_real_tauSlot_le (hzV_nn w) ht1
      rw [hreal_mul, hEw_val, mul_comm]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) ENNReal.toReal_nonneg
    have hsum_le : (H.req e : ℝ) * (alphaMeasure V).real (A t) +
        ∑ w ∈ Finset.univ \ H.edge e,
          ∫ α in A t, (tauScheduledBy (zV K x w) t (α w) : ℝ) ∂(alphaMeasure V) ≤
        ((H.req e : ℝ) + ∑ w ∈ Finset.univ \ H.edge e, prefixLe (zV K x w) t) *
          (alphaMeasure V).real (A t) := by
      have hs := Finset.sum_le_sum hterm_le
      rw [← Finset.sum_mul] at hs
      linarith
    have hreq_le : (H.req e : ℝ) ≤ ∑ v ∈ H.edge e, prefixLe (zV K x v) t := by
      have hz_ge1 : 1 ≤ prefixLe (zE K u e) t :=
        le_trans hte_z (prefixLe_mono hzE_nn hte_t)
      calc (H.req e : ℝ) = (H.req e : ℝ) * 1 := (mul_one _).symm
        _ ≤ (H.req e : ℝ) * prefixLe (zE K u e) t :=
            mul_le_mul_of_nonneg_left hz_ge1 (Nat.cast_nonneg _)
        _ ≤ ∑ v ∈ H.edge e, prefixLe (zV K x v) t := h_kc t ht1
    have htot_le : (H.req e : ℝ) + ∑ w ∈ Finset.univ \ H.edge e, prefixLe (zV K x w) t ≤
        C * (t : ℝ) := by
      have hpart : (∑ v ∈ H.edge e, prefixLe (zV K x v) t) +
          ∑ w ∈ Finset.univ \ H.edge e, prefixLe (zV K x w) t =
          ∑ v : V, prefixLe (zV K x v) t := by
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      have hcap_z : ∑ v : V, prefixLe (zV K x v) t ≤ C * (t : ℝ) := by
        simp_rw [prefixLe_eq_sum]
        rw [Finset.sum_comm]
        have hq_le : ∀ q ∈ Finset.Icc 1 t, ∑ v : V, zV K x v q ≤ C := by
          intro q hq
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
          simp_rw [zV_eq_kernelApply, kernelApply_of_pos hq1]
          rw [Finset.sum_comm]
          calc ∑ s ∈ Finset.Icc 1 q, ∑ v : V, K q s * x v s
              = ∑ s ∈ Finset.Icc 1 q, K q s * (∑ v : V, x v s) :=
                Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
            _ ≤ ∑ s ∈ Finset.Icc 1 q, K q s * 1 :=
                Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hLP.capacity s) (hK_nn q s)
            _ = ∑ s ∈ Finset.Icc 1 q, K q s := Finset.sum_congr rfl fun _ _ ↦ mul_one _
            _ ≤ C := hK_row q hq1
        calc ∑ q ∈ Finset.Icc 1 t, ∑ v : V, zV K x v q
            ≤ ∑ _q ∈ Finset.Icc 1 t, C := Finset.sum_le_sum hq_le
          _ = C * (t : ℝ) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
                show t + 1 - 1 = t by omega, mul_comm]
      linarith
    exact le_trans hsum_le (mul_le_mul_of_nonneg_right htot_le ENNReal.toReal_nonneg)
  calc ∫ ω : RoundingSpace V,
        (H.coverTime (kernelAlphaPointRounding (zV K x) ω) e : ℝ) ∂(roundingMeasure V)
      ≤ ∫ α : V → ℝ, upper α ∂(alphaMeasure V) := hdom
    _ = ∑ t ∈ Finset.Icc te T,
          ∫ α : V → ℝ, Set.indicator (A t) (cellBound t) α ∂(alphaMeasure V) :=
        integral_finsetSum _ hcell_int
    _ ≤ ∑ t ∈ Finset.Icc te T, C * (t : ℝ) * (alphaMeasure V).real (A t) :=
        Finset.sum_le_sum hcell_bound
    _ = C * ∑ t ∈ Finset.Icc te T, (t : ℝ) * (alphaMeasure V).real (A t) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = C * H.roundedEdgeCost K x u e := by rw [hcost_eq]

end Papers.arxiv_2605_10031
