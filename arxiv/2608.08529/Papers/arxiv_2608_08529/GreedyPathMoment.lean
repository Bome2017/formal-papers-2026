module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Maximum Spanning
   Trees of Random Geometric Graphs With Independent Edge Weights", arXiv:2608.08529 (v1),
   https://arxiv.org/abs/2608.08529v1. Original paper copyright (c) 2026 Ghurumuruhan Ganesan,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2608_08529/README.md.
-/

public import Papers.arxiv_2608_08529.GreedyWalk

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Exponential Moment Lower-Tail Bound for Greedy Cell Walks

This module establishes measurability of `greedyGoodCount` and the inductive exponential moment
lower-tail bound (`\eqref{wj_y_est}`–`\eqref{gizmo_two}`) from Section 2 of Ghurumuruhan Ganesan,
*Maximum Spanning Trees of Random Geometric Graphs With Independent Edge Weights*
(`arXiv:2608.08529v1`).

## Main declarations

* `Papers.arxiv_2608_08529.measurable_greedyGoodCount`: measurability of the greedy heavy-edge
  count `greedyGoodCount` on `EdgeSample n`.
* `Papers.arxiv_2608_08529.measureReal_greedyGoodCount_le_twelfth_le`: lower-tail bound
  `(edgeProdMeasure n p μW).real {zw | greedyGoodCount ... ≤ m / 12} ≤ exp (-m / 2)`
  (`\eqref{gizmo_two}`).

## Source correspondence

* Section 2 proof of Theorem 1(a) (eqs. `\eqref{wj_y_est}`–`\eqref{gizmo_two}`):
  `measurable_greedyGoodCount`, `measureReal_greedyGoodCount_le_twelfth_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set SimpleGraph
open scoped ENNReal Function Topology

namespace Papers.arxiv_2608_08529

section ExponentialMoment

private lemma measurable_greedyStepVertex {n : ℕ} (U S : Finset (Fin n)) (v : Fin n)
    (hvS : v ∈ S) (hrem : (U \ S).Nonempty) :
    Measurable fun zw : EdgeSample n ↦
      greedyStepVertex U S v (fun e ↦ (zw e).1) (fun e ↦ (zw e).2) := by
  classical
  intro s _
  have hs : s = ⋃ u₀ ∈ s, ({u₀} : Set (Fin n)) := (Set.biUnion_of_singleton s).symm
  rw [hs, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.toFinite s).countable fun u₀ _ ↦ ?_
  have hpre : (fun zw : EdgeSample n ↦
      greedyStepVertex U S v (fun e ↦ (zw e).1) (fun e ↦ (zw e).2)) ⁻¹' {u₀} =
      ⋃ C ∈ (U \ S).powerset,
        {zw : EdgeSample n | openCandidates U S v (fun e ↦ (zw e).1) = C ∧
          ((C.Nonempty ∧ u₀ ∈ C ∧
              (∀ u ∈ C, edgeWeight (fun e ↦ (zw e).2) s(v, u) ≤
                edgeWeight (fun e ↦ (zw e).2) s(v, u₀)) ∧
              (∀ u ∈ C, u < u₀ → edgeWeight (fun e ↦ (zw e).2) s(v, u) <
                edgeWeight (fun e ↦ (zw e).2) s(v, u₀))) ∨
            (¬ C.Nonempty ∧ (U \ S).min' hrem = u₀))} := by
    ext zw
    simp only [Set.mem_preimage, Set.mem_singleton_iff, greedyStepVertex_eq_iff hrem,
      Set.mem_iUnion, Finset.mem_powerset, Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨openCandidates U S v (fun e ↦ (zw e).1), Finset.filter_subset _ _, rfl, h⟩
    · rintro ⟨C, _, rfl, h⟩
      exact h
  rw [hpre]
  refine Finset.measurableSet_biUnion _ fun C hC ↦ ?_
  have hCU : C ⊆ U \ S := Finset.mem_powerset.mp hC
  have hcand_meas : MeasurableSet
      {zw : EdgeSample n | openCandidates U S v (fun e ↦ (zw e).1) = C} := by
    have heq : {zw : EdgeSample n | openCandidates U S v (fun e ↦ (zw e).1) = C} =
        ⋂ u ∈ U \ S,
          if u ∈ C then
            {zw : EdgeSample n | ∃ huv : v ≠ u, (zw (mkEdge huv)).1 = true}
          else
            {zw : EdgeSample n | ∃ huv : v ≠ u, (zw (mkEdge huv)).1 = true}ᶜ := by
      ext zw
      simp only [Set.mem_ofPred_eq, Finset.ext_iff, mem_openCandidates, Set.mem_iInter]
      constructor
      · intro h u hu
        split_ifs with huC
        · exact ((h u).mpr huC).2
        · intro hex
          exact huC ((h u).mp ⟨hu, hex⟩)
      · intro h u
        constructor
        · rintro ⟨hu, hex⟩
          by_contra huC
          have h' := h u hu
          rw [ite_eq_right huC] at h'
          exact h' hex
        · intro huC
          have hu := hCU huC
          have h' := h u hu
          rw [ite_eq_left huC] at h'
          exact ⟨hu, h'⟩
    rw [heq]
    refine Finset.measurableSet_biInter _ fun u hu ↦ ?_
    have huv : v ≠ u := fun h ↦ (Finset.mem_sdiff.mp hu).2 (h ▸ hvS)
    have h1 : MeasurableSet {zw : EdgeSample n | ∃ huv' : v ≠ u, (zw (mkEdge huv')).1 = true} := by
      have hset : {zw : EdgeSample n | ∃ huv' : v ≠ u, (zw (mkEdge huv')).1 = true} =
          (fun zw : EdgeSample n ↦ (zw (mkEdge huv)).1) ⁻¹' {true} := by
        ext zw
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨huv, h⟩⟩
      rw [hset]
      exact (measurable_fst.comp (measurable_pi_apply (mkEdge huv))) (measurableSet_singleton true)
    split_ifs
    · exact h1
    · exact h1.compl
  have hw_meas : ∀ u : Fin n, Measurable fun zw : EdgeSample n ↦
      edgeWeight (fun e ↦ (zw e).2) s(v, u) := by
    intro u
    by_cases huv : v = u
    · subst huv
      have h0 : (fun zw : EdgeSample n ↦ edgeWeight (fun e ↦ (zw e).2) s(v, v)) = fun _ ↦ 0 := by
        ext zw
        rw [edgeWeight_def]
        simp
      rw [h0]
      exact measurable_const
    · have hw_eq : (fun zw : EdgeSample n ↦ edgeWeight (fun e ↦ (zw e).2) s(v, u)) =
          fun zw ↦ (zw (mkEdge huv)).2 := by
        ext zw
        exact edgeWeight_mk _ huv
      rw [hw_eq]
      exact measurable_snd.comp (measurable_pi_apply (mkEdge huv))
  rw [Set.ofPred_and]
  refine hcand_meas.inter ?_
  by_cases hCne : C.Nonempty
  · by_cases hu0C : u₀ ∈ C
    · simp only [hCne, hu0C, true_and, not_true_eq_false, false_and, or_false,
        Set.ofPred_and, Set.ofPred_forall]
      refine (Finset.measurableSet_biInter C fun u _ ↦
        measurableSet_le (hw_meas u) (hw_meas u₀)).inter
        (Finset.measurableSet_biInter C fun u _ ↦ ?_)
      by_cases hlt : u < u₀ <;> simp [hlt, measurableSet_lt (hw_meas u) (hw_meas u₀)]
    · simp [hCne, hu0C]
  · by_cases hmin : (U \ S).min' hrem = u₀
    · simp [hCne, hmin]
    · simp [hCne, hmin]

private lemma measurable_greedyStepActive {n : ℕ} (U S : Finset (Fin n)) (v : Fin n)
    (hvS : v ∈ S) :
    Measurable fun zw : EdgeSample n ↦ greedyStepActive U S v (fun e ↦ (zw e).1) := by
  classical
  intro s _
  have hs : s = ⋃ b ∈ s, ({b} : Set Bool) := (Set.biUnion_of_singleton s).symm
  rw [hs, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.toFinite s).countable fun b _ ↦ ?_
  have htrue : MeasurableSet {zw : EdgeSample n |
      greedyStepActive U S v (fun e ↦ (zw e).1) = true} := by
    have heq : {zw : EdgeSample n | greedyStepActive U S v (fun e ↦ (zw e).1) = true} =
        ⋃ u ∈ U \ S,
          {zw : EdgeSample n | ∃ huv : v ≠ u, (zw (mkEdge huv)).1 = true} := by
      ext zw
      simp only [Set.mem_ofPred_eq, greedyStepActive_eq_true_iff, Set.mem_iUnion, exists_prop]
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun u hu ↦ ?_
    have huv : v ≠ u := fun h ↦ (Finset.mem_sdiff.mp hu).2 (h ▸ hvS)
    have hset : {zw : EdgeSample n | ∃ huv' : v ≠ u, (zw (mkEdge huv')).1 = true} =
        (fun zw : EdgeSample n ↦ (zw (mkEdge huv)).1) ⁻¹' {true} := by
      ext zw
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨huv, h⟩⟩
    rw [hset]
    exact (measurable_fst.comp (measurable_pi_apply (mkEdge huv))) (measurableSet_singleton true)
  cases b
  · have hfalse : (fun zw : EdgeSample n ↦ greedyStepActive U S v (fun e ↦ (zw e).1)) ⁻¹' {false} =
        {zw : EdgeSample n | greedyStepActive U S v (fun e ↦ (zw e).1) = true}ᶜ := by
      ext zw
      cases greedyStepActive U S v (fun e ↦ (zw e).1) <;> simp
    rw [hfalse]
    exact htrue.compl
  · exact htrue

private lemma measurable_greedyStepWeight {n : ℕ} (U S : Finset (Fin n)) (v : Fin n)
    (hvS : v ∈ S) (hrem : (U \ S).Nonempty) :
    Measurable fun zw : EdgeSample n ↦
      greedyStepWeight U S v (fun e ↦ (zw e).1) (fun e ↦ (zw e).2) := by
  classical
  have heq : (fun zw : EdgeSample n ↦
      greedyStepWeight U S v (fun e ↦ (zw e).1) (fun e ↦ (zw e).2)) =
      fun zw ↦ if greedyStepActive U S v (fun e ↦ (zw e).1) = true then
        ∑ u ∈ U \ S,
          if greedyStepVertex U S v (fun e ↦ (zw e).1) (fun e ↦ (zw e).2) = u then
            edgeWeight (fun e ↦ (zw e).2) s(v, u)
          else 0
      else 0 := by
    ext zw
    rw [greedyStepWeight_def]
    split_ifs with hact
    · have hmem := @greedyStepVertex_mem_sdiff n U S v hrem
        (fun e ↦ (zw e).1) (fun e ↦ (zw e).2)
      rw [Finset.sum_eq_single_of_mem _ hmem]
      · simp
      · intro u _ hne
        rw [ite_eq_right hne.symm]
    · rfl
  rw [heq]
  have hact_m := measurable_greedyStepActive U S v hvS (measurableSet_singleton true)
  have hvert_m := measurable_greedyStepVertex U S v hvS hrem
  refine Measurable.ite hact_m ?_ measurable_const
  refine Finset.measurable_sum _ fun u hu ↦ ?_
  have huv : v ≠ u := fun h ↦ (Finset.mem_sdiff.mp hu).2 (h ▸ hvS)
  have hw_m : Measurable fun zw : EdgeSample n ↦ edgeWeight (fun e ↦ (zw e).2) s(v, u) := by
    have hw_eq : (fun zw : EdgeSample n ↦ edgeWeight (fun e ↦ (zw e).2) s(v, u)) =
        fun zw ↦ (zw (mkEdge huv)).2 := by
      ext zw
      exact edgeWeight_mk _ huv
    rw [hw_eq]
    exact measurable_snd.comp (measurable_pi_apply (mkEdge huv))
  exact Measurable.ite (hvert_m (measurableSet_singleton u)) hw_m measurable_const

private lemma greedyGoodCount_succ_eq_sum {n : ℕ} {U S : Finset (Fin n)} {v : Fin n}
    (z : ℝ) (m : ℕ) (hrem : (U \ S).Nonempty) (zw : EdgeSample n) :
    greedyGoodCount U (fun e ↦ (zw e).1) (fun e ↦ (zw e).2) z (m + 1) S v =
      (if greedyStepActive U S v (fun e ↦ (zw e).1) = true ∧
          z ≤ greedyStepWeight U S v (fun e ↦ (zw e).1) (fun e ↦ (zw e).2) then 1 else 0) +
        ∑ u ∈ U \ S,
          if greedyStepVertex U S v (fun e ↦ (zw e).1) (fun e ↦ (zw e).2) = u then
            greedyGoodCount U (fun e ↦ (zw e).1) (fun e ↦ (zw e).2) z m (insert u S) u
          else 0 := by
  classical
  rw [greedyGoodCount_succ]
  congr 1
  have hmem := @greedyStepVertex_mem_sdiff n U S v hrem (fun e ↦ (zw e).1) (fun e ↦ (zw e).2)
  rw [Finset.sum_eq_single_of_mem _ hmem]
  · simp
  · intro u _ hne
    rw [ite_eq_right hne.symm]

/-- Measurability of `greedyGoodCount` as a function of `EdgeSample n`. -/
theorem measurable_greedyGoodCount {n : ℕ} (U : Finset (Fin n)) (z : ℝ) :
    ∀ (m : ℕ) {S : Finset (Fin n)} {v : Fin n},
      S ⊆ U → v ∈ S → S.card + m ≤ U.card →
      Measurable fun zw : EdgeSample n ↦
        greedyGoodCount U (fun e ↦ (zw e).1) (fun e ↦ (zw e).2) z m S v
  | 0, _, _, _, _, _ => by simp only [greedyGoodCount_zero]; exact measurable_const
  | m + 1, S, v, hSU, hvS, hcard => by
    classical
    have hrem : (U \ S).Nonempty := rem_nonempty_of_subset hSU hcard
    have hact_m := measurable_greedyStepActive U S v hvS (measurableSet_singleton true)
    have hwt_m := measurable_greedyStepWeight U S v hvS hrem
    have hvert_m := measurable_greedyStepVertex U S v hvS hrem
    have hhead : Measurable fun zw : EdgeSample n ↦
        if greedyStepActive U S v (fun e ↦ (zw e).1) = true ∧
          z ≤ greedyStepWeight U S v (fun e ↦ (zw e).1) (fun e ↦ (zw e).2) then 1 else 0 :=
      Measurable.ite (hact_m.inter (measurableSet_le measurable_const hwt_m))
        measurable_const measurable_const
    have htail : Measurable fun zw : EdgeSample n ↦ ∑ u ∈ U \ S,
        if greedyStepVertex U S v (fun e ↦ (zw e).1) (fun e ↦ (zw e).2) = u then
          greedyGoodCount U (fun e ↦ (zw e).1) (fun e ↦ (zw e).2) z m (insert u S) u
        else 0 := by
      refine Finset.measurable_sum _ fun u hu ↦ ?_
      have huU : u ∈ U := (Finset.mem_sdiff.mp hu).1
      have huS : u ∉ S := (Finset.mem_sdiff.mp hu).2
      have hSU' : insert u S ⊆ U := Finset.insert_subset huU hSU
      have huS' : u ∈ insert u S := Finset.mem_insert_self u S
      have hcard' : (insert u S).card + m ≤ U.card := by
        rw [Finset.card_insert_of_notMem huS]
        omega
      exact Measurable.ite (hvert_m (measurableSet_singleton u))
        (measurable_greedyGoodCount U z m hSU' huS' hcard') measurable_const
    have hsum := hhead.add htail
    change Measurable fun zw : EdgeSample n ↦
      (if greedyStepActive U S v (fun e ↦ (zw e).1) = true ∧
          z ≤ greedyStepWeight U S v (fun e ↦ (zw e).1) (fun e ↦ (zw e).2) then 1 else 0) +
        ∑ u ∈ U \ S,
          if greedyStepVertex U S v (fun e ↦ (zw e).1) (fun e ↦ (zw e).2) = u then
            greedyGoodCount U (fun e ↦ (zw e).1) (fun e ↦ (zw e).2) z m (insert u S) u
          else 0 at hsum
    simpa only [greedyGoodCount_succ_eq_sum z m hrem] using hsum

private lemma measureReal_greedyStep_not_good_le
    {n : ℕ} {μW : Measure ℝ} [IsProbabilityMeasure μW] (hpos : ∀ᵐ w ∂μW, 0 < w)
    {r p ε₁ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {U S : Finset (Fin n)} {v : Fin n} (hvS : v ∈ S)
    (hrem_lb : ε₁ * (n : ℝ) * r ^ 2 / 400 ≤ ((U \ S).card : ℝ))
    (hbig : 3200 < ε₁ * (n : ℝ) * r ^ 2 * p) :
    let z_n := weightQuantile μW (ε₁ * (n : ℝ) * r ^ 2 * p / 3200) / 2
    (edgeProdMeasure n p μW).real {zw : EdgeSample n |
      ¬ (greedyStepActive U S v (fun e ↦ (zw e).1) = true ∧
        z_n ≤ greedyStepWeight U S v (fun e ↦ (zw e).1) (fun e ↦ (zw e).2))} ≤
      Real.exp (-8) := by
  classical
  have hε₁ : 0 < ε₁ := by
    by_contra h
    push Not at h
    have hnr2p_nn : 0 ≤ (n : ℝ) * r ^ 2 * p := by positivity
    have hle : ε₁ * ((n : ℝ) * r ^ 2 * p) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hnr2p_nn
    linarith
  have hr0 : r ≠ 0 := by
    intro hr
    rw [hr] at hbig
    norm_num at hbig
  have hn0 : (n : ℝ) ≠ 0 := by
    intro hn
    rw [hn] at hbig
    norm_num at hbig
  let z_n := weightQuantile μW (ε₁ * (n : ℝ) * r ^ 2 * p / 3200) / 2
  let P_e := edgeProdMeasure n p μW
  let rem := {u : Fin n // u ∈ U \ S}
  let fedge : rem → EdgeIdx n := fun u ↦
    mkEdge (fun h : v = u.1 ↦ (Finset.mem_sdiff.mp u.2).2 (h ▸ hvS))
  have hfedge_inj : Function.Injective fedge := by
    rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ h
    have hsym : s(v, u₁) = s(v, u₂) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hsym with ⟨_, rfl⟩ | ⟨hvu, _⟩
    · rfl
    · exact False.elim ((Finset.mem_sdiff.mp hu₂).2 (hvu.symm ▸ hvS))
  let badSingle : Set (Bool × ℝ) := ({true} ×ˢ Set.Ioi z_n)ᶜ
  have hbadSingle_meas : MeasurableSet badSingle :=
    ((measurableSet_singleton true).prod measurableSet_Ioi).compl
  have hsub : {zw : EdgeSample n |
      ¬ (greedyStepActive U S v (fun e ↦ (zw e).1) = true ∧
        z_n ≤ greedyStepWeight U S v (fun e ↦ (zw e).1) (fun e ↦ (zw e).2))} ⊆
      ⋂ u : rem, {zw : EdgeSample n | zw (fedge u) ∈ badSingle} := by
    intro zw hzw
    rw [Set.mem_iInter]
    rintro ⟨u, hu⟩
    simp only [Set.mem_ofPred_eq, badSingle, Set.mem_compl_iff, Set.mem_prod,
      Set.mem_singleton_iff, Set.mem_Ioi]
    rintro ⟨hZ, hW⟩
    have huv : v ≠ u := fun h ↦ (Finset.mem_sdiff.mp hu).2 (h ▸ hvS)
    have hZ' : (fun e ↦ (zw e).1) (mkEdge huv) = true := hZ
    obtain ⟨hact, hwt⟩ := le_greedyStepWeight_of_cand (Z := fun e ↦ (zw e).1)
      (W := fun e ↦ (zw e).2) hu huv hZ'
    exact hzw ⟨hact, hW.le.trans hwt⟩
  have h_indep : iIndepFun (fun (u : rem) (zw : EdgeSample n) ↦ zw (fedge u)) P_e :=
    (iIndepFun_pi fun _ ↦ aemeasurable_id).precomp hfedge_inj
  have hmeas_comap : ∀ u : rem,
      MeasurableSet[(inferInstance : MeasurableSpace (Bool × ℝ)).comap
        (fun zw : EdgeSample n ↦ zw (fedge u))]
        {zw : EdgeSample n | zw (fedge u) ∈ badSingle} :=
    fun _ ↦ ⟨badSingle, hbadSingle_meas, rfl⟩
  have hprod_meas : P_e (⋂ u : rem, {zw : EdgeSample n | zw (fedge u) ∈ badSingle}) =
      ∏ u : rem, P_e {zw : EdgeSample n | zw (fedge u) ∈ badSingle} :=
    h_indep.meas_iInter hmeas_comap
  have hsingle_prob : ∀ u : rem,
      P_e.real {zw : EdgeSample n | zw (fedge u) ∈ badSingle} = 1 - p * ccdf μW z_n := by
    intro u
    have mp := MeasureTheory.measurePreserving_eval
      (fun _ : EdgeIdx n ↦ (bernoulliBoolMeasure p).prod μW) (fedge u)
    have hpre : {zw : EdgeSample n | zw (fedge u) ∈ badSingle} =
        Function.eval (fedge u) ⁻¹' badSingle := rfl
    rw [hpre, measureReal_def]
    dsimp [P_e]
    rw [edgeProdMeasure_def, mp.measure_preimage hbadSingle_meas.nullMeasurableSet,
      ← measureReal_def]
    dsimp [badSingle]
    rw [probReal_compl_eq_one_sub ((measurableSet_singleton true).prod measurableSet_Ioi),
      measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, bernoulliBoolMeasure_real_true hp0.le hp1, ← ccdf_def]
  have hccdf_lb : 3200 / (ε₁ * (n : ℝ) * r ^ 2 * p) ≤ ccdf μW z_n := by
    have hz_gt1 : 1 < ε₁ * (n : ℝ) * r ^ 2 * p / 3200 := by linarith
    have hinv := inv_le_ccdf_half_weightQuantile μW hpos hz_gt1
    have hinv_eq : (ε₁ * (n : ℝ) * r ^ 2 * p / 3200)⁻¹ =
        3200 / (ε₁ * (n : ℝ) * r ^ 2 * p) := by
      field_simp
    rwa [hinv_eq] at hinv
  have hprod_nonneg : 0 ≤ p * ccdf μW z_n := mul_nonneg hp0.le (ccdf_nonneg _ _)
  have hprod_le1 : p * ccdf μW z_n ≤ 1 := by
    nlinarith [ccdf_le_one μW z_n]
  have h1mp_le_exp : 1 - p * ccdf μW z_n ≤ Real.exp (-(p * ccdf μW z_n)) := by
    linarith [Real.add_one_le_exp (-(p * ccdf μW z_n))]
  have hcard_rem : Fintype.card rem = (U \ S).card := Fintype.card_coe _
  have hprod_eq : P_e.real (⋂ u : rem, {zw : EdgeSample n | zw (fedge u) ∈ badSingle}) =
      (1 - p * ccdf μW z_n) ^ (U \ S).card := by
    rw [measureReal_def, hprod_meas, ENNReal.toReal_prod]
    simp_rw [← measureReal_def, hsingle_prob, Finset.prod_const, Finset.card_univ, hcard_rem]
  have hexp_bound : ((U \ S).card : ℝ) * (p * ccdf μW z_n) ≥ 8 := by
    have h1 : ε₁ * (n : ℝ) * r ^ 2 * p / 400 ≤ ((U \ S).card : ℝ) * p := by
      have hm := mul_le_mul_of_nonneg_right hrem_lb hp0.le
      linarith [show (ε₁ * (n : ℝ) * r ^ 2 / 400) * p =
        ε₁ * (n : ℝ) * r ^ 2 * p / 400 by ring]
    have h2 : (ε₁ * (n : ℝ) * r ^ 2 * p / 400) * (3200 / (ε₁ * (n : ℝ) * r ^ 2 * p)) ≤
        (((U \ S).card : ℝ) * p) * ccdf μW z_n :=
      mul_le_mul h1 hccdf_lb (by positivity) (by positivity)
    have hcancel : (ε₁ * (n : ℝ) * r ^ 2 * p / 400) *
        (3200 / (ε₁ * (n : ℝ) * r ^ 2 * p)) = 8 := by
      field_simp [hε₁.ne', hn0, hr0, hp0.ne']
      norm_num
    linarith [show ((U \ S).card : ℝ) * (p * ccdf μW z_n) =
      (((U \ S).card : ℝ) * p) * ccdf μW z_n by ring]
  calc
    P_e.real {zw : EdgeSample n |
        ¬ (greedyStepActive U S v (fun e ↦ (zw e).1) = true ∧
          z_n ≤ greedyStepWeight U S v (fun e ↦ (zw e).1) (fun e ↦ (zw e).2))}
      ≤ P_e.real (⋂ u : rem, {zw : EdgeSample n | zw (fedge u) ∈ badSingle}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ = (1 - p * ccdf μW z_n) ^ (U \ S).card := hprod_eq
    _ ≤ (Real.exp (-(p * ccdf μW z_n))) ^ (U \ S).card :=
        pow_le_pow_left₀ (by linarith) h1mp_le_exp _
    _ = Real.exp (-(((U \ S).card : ℝ) * (p * ccdf μW z_n))) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
    _ ≤ Real.exp (-8) := Real.exp_le_exp.mpr (by linarith)

private lemma integral_exp_neg_three_greedyGoodCount_le
    {n : ℕ} {μW : Measure ℝ} [IsProbabilityMeasure μW] (hpos : ∀ᵐ w ∂μW, 0 < w)
    {r p ε₁ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {U : Finset (Fin n)} (hU_lb : ε₁ * (n : ℝ) * r ^ 2 / 100 ≤ (U.card : ℝ))
    (hbig : 3200 < ε₁ * (n : ℝ) * r ^ 2 * p) :
    let z_n := weightQuantile μW (ε₁ * (n : ℝ) * r ^ 2 * p / 3200) / 2
    ∀ (m : ℕ) {S : Finset (Fin n)} {v : Fin n},
      S ⊆ U → v ∈ S → S.card + m ≤ U.card →
      (S.card + m : ℝ) ≤ 1 + 3 * ε₁ * (n : ℝ) * r ^ 2 / 400 →
      ∫ zw : EdgeSample n,
        Real.exp (-3 * (greedyGoodCount U (fun e ↦ (zw e).1) (fun e ↦ (zw e).2) z_n m S v : ℝ))
          ∂edgeProdMeasure n p μW ≤ (3 * Real.exp (-2)) ^ m := by
  classical
  intro z_n m
  induction m with
  | zero =>
    intro S v _ _ _ _
    simp [greedyGoodCount_zero]
  | succ m ih =>
    intro S v hSU hvS hcard hlen
    let P_e := edgeProdMeasure n p μW
    have hrem_card : 1 ≤ (U \ S).card := by
      rw [Finset.card_sdiff_of_subset hSU]
      omega
    have hrem : (U \ S).Nonempty := Finset.card_pos.mp (by omega)
    have hrem_lb : ε₁ * (n : ℝ) * r ^ 2 / 400 ≤ ((U \ S).card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hSU, Nat.cast_sub (Finset.card_le_card hSU)]
      have hS_le : (S.card : ℝ) ≤ 3 * ε₁ * (n : ℝ) * r ^ 2 / 400 := by
        push_cast at hlen
        linarith
      linarith
    let stepG : EdgeSample n → Bool := fun zw ↦
      decide (greedyStepActive U S v (fun e ↦ (zw e).1) = true ∧
        z_n ≤ greedyStepWeight U S v (fun e ↦ (zw e).1) (fun e ↦ (zw e).2))
    let stepV : EdgeSample n → Fin n := fun zw ↦
      greedyStepVertex U S v (fun e ↦ (zw e).1) (fun e ↦ (zw e).2)
    let tailExp : Fin n → EdgeSample n → ℝ := fun u zw ↦
      Real.exp (-3 * (greedyGoodCount U (fun e ↦ (zw e).1) (fun e ↦ (zw e).2)
        z_n m (insert u S) u : ℝ))
    have hstepG_meas : Measurable stepG := by
      have hact := measurable_greedyStepActive U S v hvS (measurableSet_singleton true)
      have hwt := measurable_greedyStepWeight U S v hvS hrem
      have hset : {zw : EdgeSample n | stepG zw = true} =
          {zw | greedyStepActive U S v (fun e ↦ (zw e).1) = true} ∩
            {zw | z_n ≤ greedyStepWeight U S v (fun e ↦ (zw e).1) (fun e ↦ (zw e).2)} := by
        ext zw
        simp [stepG]
      intro s _
      have hs : s = ⋃ b ∈ s, ({b} : Set Bool) := (Set.biUnion_of_singleton s).symm
      rw [hs, Set.preimage_iUnion₂]
      refine MeasurableSet.biUnion (Set.toFinite s).countable fun b _ ↦ ?_
      have hm_true : MeasurableSet (stepG ⁻¹' {true}) := by
        change MeasurableSet {zw : EdgeSample n | stepG zw = true}
        rw [hset]
        exact hact.inter (measurableSet_le measurable_const hwt)
      cases b
      · have hm_false : stepG ⁻¹' {false} = (stepG ⁻¹' {true})ᶜ := by
          ext zw; cases stepG zw <;> simp
        rw [hm_false]
        exact hm_true.compl
      · exact hm_true
    have hstepV_meas : Measurable stepV := measurable_greedyStepVertex U S v hvS hrem
    have htailExp_meas : ∀ u ∈ U \ S, Measurable (tailExp u) := by
      intro u hu
      have huU : u ∈ U := (Finset.mem_sdiff.mp hu).1
      have huS : u ∉ S := (Finset.mem_sdiff.mp hu).2
      have hSU' : insert u S ⊆ U := Finset.insert_subset huU hSU
      have huS' : u ∈ insert u S := Finset.mem_insert_self u S
      have hcard' : (insert u S).card + m ≤ U.card := by
        rw [Finset.card_insert_of_notMem huS]; omega
      exact Real.measurable_exp.comp
        (measurable_const.mul (measurable_from_top.comp
          (measurable_greedyGoodCount U z_n m hSU' huS' hcard')))
    have hdecomp : ∀ zw : EdgeSample n,
        Real.exp (-3 * (greedyGoodCount U (fun e ↦ (zw e).1) (fun e ↦ (zw e).2)
          z_n (m + 1) S v : ℝ)) =
        ∑ u ∈ U \ S,
          ((Real.exp (-3) * Set.indicator {zw' | stepG zw' = true ∧ stepV zw' = u}
              (fun _ ↦ (1 : ℝ)) zw +
            Set.indicator {zw' | stepG zw' = false ∧ stepV zw' = u}
              (fun _ ↦ (1 : ℝ)) zw) * tailExp u zw) := by
      intro zw
      have hmem : stepV zw ∈ U \ S :=
        greedyStepVertex_mem_sdiff hrem (fun e ↦ (zw e).1) (fun e ↦ (zw e).2)
      rw [Finset.sum_eq_single_of_mem (stepV zw) hmem]
      · rw [greedyGoodCount_succ]
        dsimp [tailExp, stepV]
        push_cast
        rw [mul_add, Real.exp_add]
        congr 1
        cases hG : stepG zw
        · have hnot : ¬ (greedyStepActive U S v (fun e ↦ (zw e).1) = true ∧
              z_n ≤ greedyStepWeight U S v (fun e ↦ (zw e).1) (fun e ↦ (zw e).2)) := by
            simpa [stepG] using hG
          rw [ite_eq_right hnot]
          simp [hG]
        · have hyes : greedyStepActive U S v (fun e ↦ (zw e).1) = true ∧
              z_n ≤ greedyStepWeight U S v (fun e ↦ (zw e).1) (fun e ↦ (zw e).2) := by
            simpa [stepG] using hG
          rw [ite_eq_left hyes]
          simp [hG]
      · intro u _ hne
        simp [hne.symm]
    have h_indep_all : iIndepFun (fun (e : EdgeIdx n) (zw : EdgeSample n) ↦ zw e) P_e :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    have hterm_int : ∀ (b : Bool) (u : Fin n), u ∈ U \ S →
        Integrable (fun zw : EdgeSample n ↦
          Set.indicator {zw' | stepG zw' = b ∧ stepV zw' = u} (fun _ ↦ (1 : ℝ)) zw *
            tailExp u zw) P_e ∧
        ∫ zw : EdgeSample n,
          Set.indicator {zw' | stepG zw' = b ∧ stepV zw' = u} (fun _ ↦ (1 : ℝ)) zw *
            tailExp u zw ∂P_e =
          P_e.real {zw' | stepG zw' = b ∧ stepV zw' = u} *
            ∫ zw : EdgeSample n, tailExp u zw ∂P_e := by
      intro b u hu
      have hEb_meas : MeasurableSet {zw' : EdgeSample n | stepG zw' = b ∧ stepV zw' = u} :=
        (hstepG_meas (measurableSet_singleton b)).inter (hstepV_meas (measurableSet_singleton u))
      let indF : EdgeSample n → ℝ :=
        Set.indicator {zw' | stepG zw' = b ∧ stepV zw' = u} (fun _ ↦ (1 : ℝ))
      have hindF_meas : Measurable indF := measurable_const.indicator hEb_meas
      have htail_m := htailExp_meas u hu
      have hindF_bnd : ∀ zw, ‖indF zw‖ ≤ 1 := fun zw ↦ by
        dsimp [indF, Set.indicator]
        split_ifs <;> simp
      have htail_bnd : ∀ zw, ‖tailExp u zw‖ ≤ 1 := fun zw ↦ by
        dsimp [tailExp]
        rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _)
      have hint_prod : Integrable (fun zw ↦ indF zw * tailExp u zw) P_e :=
        Integrable.of_bound (hindF_meas.mul htail_m).aestronglyMeasurable 1
          (ae_of_all _ fun zw ↦ by
            rw [norm_mul]
            nlinarith [norm_nonneg (indF zw), norm_nonneg (tailExp u zw),
              hindF_bnd zw, htail_bnd zw])
      have hdisj := disjoint_starEdges_freeEdges_insert hvS hu
      have huU : u ∈ U := (Finset.mem_sdiff.mp hu).1
      have huS : u ∉ S := (Finset.mem_sdiff.mp hu).2
      have hSU' : insert u S ⊆ U := Finset.insert_subset huU hSU
      have huS' : u ∈ insert u S := Finset.mem_insert_self u S
      have hcard' : (insert u S).card + m ≤ U.card := by
        rw [Finset.card_insert_of_notMem huS]; omega
      have hloc_star : ∀ zw₁ zw₂ : EdgeSample n,
          (∀ e ∈ starEdges U S v, zw₁ e = zw₂ e) → indF zw₁ = indF zw₂ := by
        intro zw₁ zw₂ heq
        obtain ⟨hv_eq, ha_eq, hw_eq⟩ := greedyStep_congr_on_starEdges hvS heq
        have hG_eq : stepG zw₁ = stepG zw₂ := by
          dsimp [stepG]; rw [ha_eq, hw_eq]
        have hV_eq : stepV zw₁ = stepV zw₂ := hv_eq
        dsimp [indF]
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, hG_eq, hV_eq]
      have hloc_free : ∀ zw₁ zw₂ : EdgeSample n,
          (∀ e ∈ freeEdges U (insert u S) u, zw₁ e = zw₂ e) → tailExp u zw₁ = tailExp u zw₂ := by
        intro zw₁ zw₂ heq
        dsimp [tailExp]
        rw [greedyGoodCount_congr_on_freeEdges z_n m hSU' huS' hcard' heq]
      have h_indep_pair : IndepFun indF (tailExp u) P_e := by
        have hbase := h_indep_all.indepFun_finset
          (starEdges U S v) (freeEdges U (insert u S) u) hdisj (fun e ↦ measurable_pi_apply e)
        have hcomp := hbase.comp
          (hindF_meas.comp (measurable_extendSub (starEdges U S v)))
          (htail_m.comp (measurable_extendSub (freeEdges U (insert u S) u)))
        refine hcomp.congr (ae_of_all _ fun zw ↦ ?_) (ae_of_all _ fun zw ↦ ?_)
        · exact extendSub_restrict_eq_of_local (starEdges U S v) indF hloc_star zw
        · exact extendSub_restrict_eq_of_local (freeEdges U (insert u S) u) (tailExp u) hloc_free zw
      refine ⟨hint_prod, ?_⟩
      rw [h_indep_pair.integral_fun_mul_eq_mul_integral
        hindF_meas.aestronglyMeasurable htail_m.aestronglyMeasurable]
      have hind_int : ∫ zw, indF zw ∂P_e =
          P_e.real {zw' | stepG zw' = b ∧ stepV zw' = u} := by
        dsimp [indF]
        rw [integral_indicator_const (1 : ℝ) hEb_meas, smul_eq_mul, mul_one]
      rw [hind_int]
    have hsum_int : ∫ zw : EdgeSample n,
        Real.exp (-3 * (greedyGoodCount U (fun e ↦ (zw e).1) (fun e ↦ (zw e).2)
          z_n (m + 1) S v : ℝ)) ∂P_e =
        ∑ u ∈ U \ S,
          (Real.exp (-3) * P_e.real {zw' | stepG zw' = true ∧ stepV zw' = u} +
            P_e.real {zw' | stepG zw' = false ∧ stepV zw' = u}) *
            ∫ zw : EdgeSample n, tailExp u zw ∂P_e := by
      simp_rw [hdecomp]
      rw [MeasureTheory.integral_finsetSum]
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hrew : (fun zw : EdgeSample n ↦
            (Real.exp (-3) * Set.indicator {zw' | stepG zw' = true ∧ stepV zw' = u}
                (fun _ ↦ (1 : ℝ)) zw +
              Set.indicator {zw' | stepG zw' = false ∧ stepV zw' = u}
                (fun _ ↦ (1 : ℝ)) zw) * tailExp u zw) =
            fun zw ↦
              Real.exp (-3) * (Set.indicator {zw' | stepG zw' = true ∧ stepV zw' = u}
                (fun _ ↦ (1 : ℝ)) zw * tailExp u zw) +
              (Set.indicator {zw' | stepG zw' = false ∧ stepV zw' = u}
                (fun _ ↦ (1 : ℝ)) zw * tailExp u zw) := by
          ext zw; ring
        rw [hrew, integral_add ((hterm_int true u hu).1.const_mul _) (hterm_int false u hu).1,
          integral_const_mul, (hterm_int true u hu).2, (hterm_int false u hu).2]
        ring
      · intro u hu
        have hrew : (fun zw : EdgeSample n ↦
            (Real.exp (-3) * Set.indicator {zw' | stepG zw' = true ∧ stepV zw' = u}
                (fun _ ↦ (1 : ℝ)) zw +
              Set.indicator {zw' | stepG zw' = false ∧ stepV zw' = u}
                (fun _ ↦ (1 : ℝ)) zw) * tailExp u zw) =
            fun zw ↦
              Real.exp (-3) * (Set.indicator {zw' | stepG zw' = true ∧ stepV zw' = u}
                (fun _ ↦ (1 : ℝ)) zw * tailExp u zw) +
              (Set.indicator {zw' | stepG zw' = false ∧ stepV zw' = u}
                (fun _ ↦ (1 : ℝ)) zw * tailExp u zw) := by
          ext zw; ring
        rw [hrew]
        exact ((hterm_int true u hu).1.const_mul _).add (hterm_int false u hu).1
    have hih_u : ∀ u ∈ U \ S, ∫ zw : EdgeSample n, tailExp u zw ∂P_e ≤ (3 * Real.exp (-2)) ^ m := by
      intro u hu
      have huU : u ∈ U := (Finset.mem_sdiff.mp hu).1
      have huS : u ∉ S := (Finset.mem_sdiff.mp hu).2
      have hSU' : insert u S ⊆ U := Finset.insert_subset huU hSU
      have huS' : u ∈ insert u S := Finset.mem_insert_self u S
      have hcard' : (insert u S).card + m ≤ U.card := by
        rw [Finset.card_insert_of_notMem huS]; omega
      have hlen' : ((insert u S).card + m : ℝ) ≤ 1 + 3 * ε₁ * (n : ℝ) * r ^ 2 / 400 := by
        rw [Finset.card_insert_of_notMem huS]
        push_cast at hlen ⊢
        linarith
      exact ih hSU' huS' hcard' hlen'
    have hsum_part : ∀ b : Bool,
        ∑ u ∈ U \ S, P_e.real {zw' | stepG zw' = b ∧ stepV zw' = u} =
          P_e.real {zw' | stepG zw' = b} := by
      intro b
      have hunion : (⋃ u ∈ U \ S, {zw' : EdgeSample n | stepG zw' = b ∧ stepV zw' = u}) =
          {zw' : EdgeSample n | stepG zw' = b} := by
        ext zw
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨u, _, hb, _⟩; exact hb
        · intro hb
          exact ⟨stepV zw, greedyStepVertex_mem_sdiff hrem _ _, hb, rfl⟩
      rw [← hunion, measureReal_biUnion_finset]
      · intro u₁ _ u₂ _ hne
        dsimp only [Function.onFun]
        rw [Set.disjoint_left]
        intro zw h1 h2
        exact hne (h1.2.symm.trans h2.2)
      · intro u _
        exact (hstepG_meas (measurableSet_singleton b)).inter
          (hstepV_meas (measurableSet_singleton u))
    have hfail := measureReal_greedyStep_not_good_le (n := n) hpos hp0 hp1 hvS hrem_lb hbig
    have hfalse_eq : {zw' : EdgeSample n | stepG zw' = false} =
        {zw' : EdgeSample n |
          ¬ (greedyStepActive U S v (fun e ↦ (zw' e).1) = true ∧
            z_n ≤ greedyStepWeight U S v (fun e ↦ (zw' e).1) (fun e ↦ (zw' e).2))} := by
      ext zw
      simp [stepG]
    have htrue_le1 : P_e.real {zw' | stepG zw' = true} ≤ 1 := measureReal_le_one
    have hfalse_le : P_e.real {zw' | stepG zw' = false} ≤ Real.exp (-8) := by
      rw [hfalse_eq]
      exact hfail
    have h3exp : Real.exp (-3) + Real.exp (-8) ≤ 3 * Real.exp (-2) := by
      have h1 : Real.exp (-3) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by norm_num)
      have h2 : Real.exp (-8) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by norm_num)
      have hpos_e2 : 0 < Real.exp (-2) := Real.exp_pos (-2 : ℝ)
      linarith
    calc
      ∫ zw : EdgeSample n,
          Real.exp (-3 * (greedyGoodCount U (fun e ↦ (zw e).1) (fun e ↦ (zw e).2)
            z_n (m + 1) S v : ℝ)) ∂P_e
        = ∑ u ∈ U \ S,
            (Real.exp (-3) * P_e.real {zw' | stepG zw' = true ∧ stepV zw' = u} +
              P_e.real {zw' | stepG zw' = false ∧ stepV zw' = u}) *
              ∫ zw : EdgeSample n, tailExp u zw ∂P_e := hsum_int
      _ ≤ ∑ u ∈ U \ S,
            (Real.exp (-3) * P_e.real {zw' | stepG zw' = true ∧ stepV zw' = u} +
              P_e.real {zw' | stepG zw' = false ∧ stepV zw' = u}) *
              (3 * Real.exp (-2)) ^ m := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          exact mul_le_mul_of_nonneg_left (hih_u u hu) (by positivity)
      _ = (Real.exp (-3) * ∑ u ∈ U \ S, P_e.real {zw' | stepG zw' = true ∧ stepV zw' = u} +
            ∑ u ∈ U \ S, P_e.real {zw' | stepG zw' = false ∧ stepV zw' = u}) *
            (3 * Real.exp (-2)) ^ m := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (Real.exp (-3) * P_e.real {zw' | stepG zw' = true} +
            P_e.real {zw' | stepG zw' = false}) * (3 * Real.exp (-2)) ^ m := by
          rw [hsum_part true, hsum_part false]
      _ ≤ (Real.exp (-3) * 1 + Real.exp (-8)) * (3 * Real.exp (-2)) ^ m := by
          have h1 : Real.exp (-3) * P_e.real {zw' | stepG zw' = true} ≤ Real.exp (-3) * 1 :=
            mul_le_mul_of_nonneg_left htrue_le1 (Real.exp_nonneg _)
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (3 * Real.exp (-2)) * (3 * Real.exp (-2)) ^ m := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right h3exp (by positivity)
      _ = (3 * Real.exp (-2)) ^ (m + 1) := (pow_succ' _ m).symm

/-- Lower-tail bound (`\eqref{gizmo_two}`):
`P_e.real {zw | greedyGoodCount ... ≤ (1 / 12) * m} ≤ Real.exp (-m / 2)`. -/
theorem measureReal_greedyGoodCount_le_twelfth_le
    {n : ℕ} {μW : Measure ℝ} [IsProbabilityMeasure μW] (hpos : ∀ᵐ w ∂μW, 0 < w)
    {r p ε₁ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {U : Finset (Fin n)} (hU_lb : ε₁ * (n : ℝ) * r ^ 2 / 100 ≤ (U.card : ℝ))
    (hbig : 3200 < ε₁ * (n : ℝ) * r ^ 2 * p)
    {v₀ : Fin n} (hv₀ : v₀ ∈ U) :
    let m := Nat.floor (3 * ε₁ * (n : ℝ) * r ^ 2 / 400)
    let z_n := weightQuantile μW (ε₁ * (n : ℝ) * r ^ 2 * p / 3200) / 2
    (edgeProdMeasure n p μW).real {zw : EdgeSample n |
      (greedyGoodCount U (fun e ↦ (zw e).1) (fun e ↦ (zw e).2) z_n m {v₀} v₀ : ℝ) ≤
        (1 / 12 : ℝ) * (m : ℝ)} ≤
      Real.exp (-(m : ℝ) / 2) := by
  classical
  have hε₁ : 0 < ε₁ := by
    by_contra h
    push Not at h
    have hnr2p_nn : 0 ≤ (n : ℝ) * r ^ 2 * p := by positivity
    have hle : ε₁ * ((n : ℝ) * r ^ 2 * p) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hnr2p_nn
    linarith
  let m := Nat.floor (3 * ε₁ * (n : ℝ) * r ^ 2 / 400)
  let z_n := weightQuantile μW (ε₁ * (n : ℝ) * r ^ 2 * p / 3200) / 2
  let P_e := edgeProdMeasure n p μW
  have hm_le : (m : ℝ) ≤ 3 * ε₁ * (n : ℝ) * r ^ 2 / 400 :=
    Nat.floor_le (by positivity)
  have hS0U : ({v₀} : Finset (Fin n)) ⊆ U := Finset.singleton_subset_iff.mpr hv₀
  have hv0S0 : v₀ ∈ ({v₀} : Finset (Fin n)) := Finset.mem_singleton_self v₀
  have hlen0 : (({v₀} : Finset (Fin n)).card + m : ℝ) ≤
      1 + 3 * ε₁ * (n : ℝ) * r ^ 2 / 400 := by
    simp only [Finset.card_singleton, Nat.cast_one]
    linarith
  have hcard0 : ({v₀} : Finset (Fin n)).card + m ≤ U.card := by
    have hreal : ((({v₀} : Finset (Fin n)).card + m : ℕ) : ℝ) ≤ (U.card : ℝ) := by
      have hquarter : 1 + 3 * ε₁ * (n : ℝ) * r ^ 2 / 400 ≤ ε₁ * (n : ℝ) * r ^ 2 / 100 := by
        have hnr2_le : (n : ℝ) * r ^ 2 * p ≤ (n : ℝ) * r ^ 2 := by
          nlinarith [show 0 ≤ (n : ℝ) * r ^ 2 by positivity]
        have h800 : 800 ≤ ε₁ * (n : ℝ) * r ^ 2 := by nlinarith
        linarith
      push_cast
      exact hlen0.trans (hquarter.trans hU_lb)
    exact_mod_cast hreal
  have hmgf := integral_exp_neg_three_greedyGoodCount_le (n := n) hpos hp0 hp1 hU_lb hbig
    m hS0U hv0S0 hcard0 hlen0
  let f : EdgeSample n → ℝ := fun zw ↦
    Real.exp ((1 / 4 : ℝ) * (m : ℝ) -
      3 * (greedyGoodCount U (fun e ↦ (zw e).1) (fun e ↦ (zw e).2) z_n m {v₀} v₀ : ℝ))
  have hf_meas : Measurable f :=
    Real.measurable_exp.comp (measurable_const.sub
      (measurable_const.mul (measurable_from_top.comp
        (measurable_greedyGoodCount U z_n m hS0U hv0S0 hcard0))))
  have hf_int : Integrable f P_e :=
    Integrable.of_bound hf_meas.aestronglyMeasurable (Real.exp ((1 / 4 : ℝ) * (m : ℝ)))
      (ae_of_all _ fun zw ↦ by
        dsimp [f]
        rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
        exact sub_le_self _ (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
  have hset_eq : {zw : EdgeSample n |
      (greedyGoodCount U (fun e ↦ (zw e).1) (fun e ↦ (zw e).2) z_n m {v₀} v₀ : ℝ) ≤
        (1 / 12 : ℝ) * (m : ℝ)} =
      {zw : EdgeSample n | (1 : ℝ) ≤ f zw} := by
    ext zw
    simp only [Set.mem_ofPred_eq, f, Real.one_le_exp_iff]
    constructor <;> intro h <;> linarith
  have hmarkov : P_e.real {zw : EdgeSample n | (1 : ℝ) ≤ f zw} ≤ ∫ zw, f zw ∂P_e := by
    have hm := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hf_int (1 : ℝ)
    linarith
  have hint_eq : ∫ zw, f zw ∂P_e =
      Real.exp ((1 / 4 : ℝ) * (m : ℝ)) *
        ∫ zw : EdgeSample n,
          Real.exp (-3 * (greedyGoodCount U (fun e ↦ (zw e).1) (fun e ↦ (zw e).2)
            z_n m {v₀} v₀ : ℝ)) ∂P_e := by
    have hfun : f = fun zw ↦ Real.exp ((1 / 4 : ℝ) * (m : ℝ)) *
        Real.exp (-3 * (greedyGoodCount U (fun e ↦ (zw e).1) (fun e ↦ (zw e).2)
          z_n m {v₀} v₀ : ℝ)) := by
      ext zw
      dsimp [f]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hfun, integral_const_mul]
  have hbase_le : Real.exp (1 / 4 : ℝ) * (3 * Real.exp (-2)) ≤ Real.exp (-1 / 2 : ℝ) := by
    have hexp54 : (3 : ℝ) ≤ Real.exp (5 / 4 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (x := (5 / 4 : ℝ)) (by norm_num) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum
      linarith
    calc
      Real.exp (1 / 4 : ℝ) * (3 * Real.exp (-2))
        = 3 * (Real.exp (1 / 4 : ℝ) * Real.exp (-2)) := by ring
      _ = 3 * Real.exp (-7 / 4 : ℝ) := by
          rw [← Real.exp_add]
          congr 2
          norm_num
      _ ≤ Real.exp (5 / 4 : ℝ) * Real.exp (-7 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hexp54 (Real.exp_nonneg _)
      _ = Real.exp (-1 / 2 : ℝ) := by
          rw [← Real.exp_add]
          congr 1
          norm_num
  calc
    P_e.real {zw : EdgeSample n |
        (greedyGoodCount U (fun e ↦ (zw e).1) (fun e ↦ (zw e).2) z_n m {v₀} v₀ : ℝ) ≤
          (1 / 12 : ℝ) * (m : ℝ)}
      = P_e.real {zw : EdgeSample n | (1 : ℝ) ≤ f zw} := by rw [hset_eq]
    _ ≤ ∫ zw, f zw ∂P_e := hmarkov
    _ = Real.exp ((1 / 4 : ℝ) * (m : ℝ)) *
          ∫ zw : EdgeSample n,
            Real.exp (-3 * (greedyGoodCount U (fun e ↦ (zw e).1) (fun e ↦ (zw e).2)
              z_n m {v₀} v₀ : ℝ)) ∂P_e := hint_eq
    _ ≤ Real.exp ((1 / 4 : ℝ) * (m : ℝ)) * (3 * Real.exp (-2)) ^ m :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _)
    _ = (Real.exp (1 / 4 : ℝ)) ^ m * (3 * Real.exp (-2)) ^ m := by
        rw [← Real.exp_nat_mul]
        congr 2
        ring
    _ = (Real.exp (1 / 4 : ℝ) * (3 * Real.exp (-2))) ^ m := (mul_pow _ _ m).symm
    _ ≤ (Real.exp (-1 / 2 : ℝ)) ^ m :=
        pow_le_pow_left₀ (by positivity) hbase_le m
    _ = Real.exp (-(m : ℝ) / 2) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring

end ExponentialMoment

end Papers.arxiv_2608_08529

end
