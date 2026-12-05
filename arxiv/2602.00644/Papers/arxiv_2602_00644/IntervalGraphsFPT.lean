module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, Leeja R,
   "Hardness and Tractability of T_{h+1}-Free Edge Deletion", arXiv:2602.00644,
   https://arxiv.org/abs/2602.00644, DOI: https://doi.org/10.1016/j.tcs.2026.116312. Original
   paper copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00644.IntervalGraphsDP

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 8 (Part 2): Completeness and State-Space Bounds for Interval Graphs (Theorem 16)

This module completes Section 8 of Gaikwad, Maity, and Leeja R (`arXiv:2602.00644`) by proving:
1. Completeness of `IntervalDPFeasible` (`intervalDP_complete`),
2. Exact characterization (`theorem16_dp_iff_hasTFreeEdgeDeletion`),
3. Lemma 15 pruning soundness (`theorem16_pruning_sound`), and
4. FPT DP state-space cardinality bounds (`theorem16_pruned_card_large_bag`,
   `theorem16_pruned_card_small_bag`).
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2602_00644

section IntervalDP

variable {V : Type*} [Fintype V]

/-- Helper: **Completeness** of `IntervalDPFeasible` — every `HasTFreeEdgeDeletion G k h` induces
a feasible DP entry at the final node `m - 1` with `(∅, 0, k)`. -/
theorem intervalDP_complete {G : SimpleGraph V} {m : ℕ} {B : Fin m → Set V}
    (hB : IsNiceCliquePathDecomposition G B) {k h : ℕ}
    (hyes : HasTFreeEdgeDeletion G k h) :
    IntervalDPFeasible G B h (m - 1) (Nat.sub_lt hB.2.choose zero_lt_one) ∅ (fun _ ↦ 0) k := by
  classical
  obtain ⟨F₀, ⟨_, hFbnd⟩, hF₀card⟩ := hyes
  rw [hasBoundedComponents_iff_card_filter] at hFbnd
  set G₀ := G.deleteEdges (F₀ : Set (Sym2 V))
  -- Pass to the component-faithful subset `F ⊆ F₀` of edges crossing components of `G₀`.
  let F : Finset (Sym2 V) :=
    G.edgeFinset.filter fun e ↦
      Sym2.lift ⟨fun u v ↦ ¬ G₀.Reachable u v,
        fun _ _ ↦ propext ⟨fun h r ↦ h r.symm, fun h r ↦ h r.symm⟩⟩ e
  have hF_sub_F₀ : F ⊆ F₀ := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heG, hnotr⟩
    induction e using Sym2.ind with
    | _ u v =>
      by_contra hnotF₀
      exact hnotr (SimpleGraph.Adj.reachable (G.deleteEdges_adj.mpr
        ⟨G.mem_edgeFinset.mp heG, fun hm ↦ hnotF₀ (Finset.mem_coe.mp hm)⟩))
  have hFcard : F.card ≤ k := (Finset.card_le_card hF_sub_F₀).trans hF₀card
  set G' := G.deleteEdges (F : Set (Sym2 V))
  have hG'_reach_iff : ∀ u v : V, G'.Reachable u v ↔ G₀.Reachable u v := by
    intro u v
    constructor
    · intro hr
      obtain ⟨p⟩ := hr
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b _ hab _ ih =>
        obtain ⟨hadjG, hnotF⟩ := G.deleteEdges_adj.mp hab
        have hreach_ab : G₀.Reachable a b := by
          by_contra hnot
          exact hnotF
            (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadjG, hnot⟩))
        exact hreach_ab.trans ih
    · intro hr
      exact hr.mono fun a b hab ↦
        G.deleteEdges_adj.mpr ⟨(G.deleteEdges_adj.mp hab).1,
          fun hm ↦ (G.deleteEdges_adj.mp hab).2
            (Finset.mem_coe.mpr (hF_sub_F₀ (Finset.mem_coe.mp hm)))⟩
  have hfaith : ∀ u v : V, G.Adj u v → G'.Reachable u v → s(u, v) ∉ F := by
    intro u v _ hr hm
    exact (Finset.mem_filter.mp hm).2 ((hG'_reach_iff u v).mp hr)
  -- For each bag `i`, define `F_i`, `P_i`, `α_i` induced by `G'` on `prefixVertices B i`.
  let F_at (i : Fin m) : Finset (Sym2 V) :=
    F.filter fun e ↦ e ∈ (prefixGraph G B i).edgeSet
  let compAt (i : Fin m) (u : V) : Finset V :=
    (prefixVertices B i).filter fun w ↦ G'.Reachable u w
  let P_at (i : Fin m) : Finset (Finset V) :=
    (bagFinset B i).image fun u ↦ compAt i u ∩ bagFinset B i
  let α_at (i : Fin m) (q : Finset V) : ℕ :=
    if hq : ∃ u ∈ bagFinset B i, compAt i u ∩ bagFinset B i = q then
      (compAt i hq.choose).card
    else 0
  have hα_at_eq : ∀ (i : Fin m) (u : V), u ∈ bagFinset B i →
      α_at i (compAt i u ∩ bagFinset B i) = (compAt i u).card := by
    intro i u hu
    have hex : ∃ u' ∈ bagFinset B i, compAt i u' ∩ bagFinset B i = compAt i u ∩ bagFinset B i :=
      ⟨u, hu, rfl⟩
    dsimp only [α_at]
    simp only [hex, ↓reduceDIte]
    have hu' := hex.choose_spec.1
    have heq := hex.choose_spec.2
    have hmem : hex.choose ∈ compAt i hex.choose ∩ bagFinset B i :=
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
        ⟨bagFinset_subset_prefixVertices B i hu', SimpleGraph.Reachable.refl _⟩, hu'⟩
    rw [heq] at hmem
    have hr : G'.Reachable u hex.choose := (Finset.mem_filter.mp (Finset.mem_inter.mp hmem).1).2
    congr 1
    ext w
    simp only [compAt, Finset.mem_filter]
    exact ⟨fun ⟨hw, h1⟩ ↦ ⟨hw, hr.trans h1⟩, fun ⟨hw, h2⟩ ↦ ⟨hw, hr.symm.trans h2⟩⟩
  have hBag_at : ∀ i : Fin m, IsBagState (bagFinset B i) h (P_at i) (α_at i) := by
    intro i
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
        ⟨bagFinset_subset_prefixVertices B i hu, SimpleGraph.Reachable.refl u⟩, hu⟩⟩
    · intro p₁ hp₁ p₂ hp₂ hne
      change Disjoint p₁ p₂
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp hp₂
      have hr : G'.Reachable u₁ u₂ :=
        (Finset.mem_filter.mp (Finset.mem_inter.mp hx₁).1).2.trans
          (Finset.mem_filter.mp (Finset.mem_inter.mp hx₂).1).2.symm
      apply hne
      ext w
      simp only [Finset.mem_inter, compAt, Finset.mem_filter]
      exact ⟨fun ⟨⟨hw, h1⟩, hs⟩ ↦ ⟨⟨hw, hr.symm.trans h1⟩, hs⟩,
        fun ⟨⟨hw, h2⟩, hs⟩ ↦ ⟨⟨hw, hr.trans h2⟩, hs⟩⟩
    · ext x
      simp only [P_at, Finset.mem_biUnion, id_eq, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨_, _, rfl⟩, hx⟩; exact (Finset.mem_inter.mp hx).2
      · intro hxS
        exact ⟨compAt i x ∩ bagFinset B i, ⟨x, hxS, rfl⟩,
          Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
            ⟨bagFinset_subset_prefixVertices B i hxS, SimpleGraph.Reachable.refl x⟩, hxS⟩⟩
    · intro p hp
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      rw [hα_at_eq i u hu]
      refine ⟨Finset.card_le_card Finset.inter_subset_left, ?_⟩
      have hsub : compAt i u ⊆ Finset.univ.filter fun w ↦ G₀.Reachable u w := fun w hw ↦
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ w, (hG'_reach_iff u w).mp (Finset.mem_filter.mp hw).2⟩
      exact (Finset.card_le_card hsub).trans (hFbnd u)
    · intro p hp
      dsimp only [α_at]
      have hnot : ¬ ∃ u ∈ bagFinset B i, compAt i u ∩ bagFinset B i = p := by
        rintro ⟨u, hu, rfl⟩
        exact hp (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
      simp only [hnot, ↓reduceDIte]
  -- Main induction on `i`:
  -- `IntervalDPFeasible G B h i hi (P_at ⟨i, hi⟩) (α_at ⟨i, hi⟩) (F_at ⟨i, hi⟩).card`.
  have hmain : ∀ (i : ℕ) (hi : i < m),
      IntervalDPFeasible G B h i hi (P_at ⟨i, hi⟩) (α_at ⟨i, hi⟩) (F_at ⟨i, hi⟩).card := by
    intro i
    induction i with
    | zero =>
      intro hi
      rcases hB.2 with ⟨hm, hB0, _, _⟩
      have hS0 : bagFinset B ⟨0, hi⟩ = ∅ := by ext v; simp [mem_bagFinset, hB0]
      refine ⟨by simp [P_at, hS0], fun p ↦ ?_⟩
      dsimp only [α_at]
      have hnot : ¬ ∃ u ∈ bagFinset B ⟨0, hi⟩,
          compAt ⟨0, hi⟩ u ∩ bagFinset B ⟨0, hi⟩ = p := by
        rintro ⟨u, hu, _⟩; rw [hS0] at hu; simp at hu
      simp only [hnot, ↓reduceDIte]
    | succ i ih =>
      intro hi
      refine ⟨hBag_at ⟨i + 1, hi⟩, ?_⟩
      set S := bagFinset B ⟨i + 1, hi⟩
      set Sprev := bagFinset B ⟨i, by omega⟩
      have htr := hB.2.choose_spec.2.2 i hi
      by_cases hIntro : ∃ v ∉ B ⟨i, by omega⟩, B ⟨i + 1, hi⟩ = insert v (B ⟨i, by omega⟩)
      · -- Introduce step
        simp only [hIntro, ↓reduceDIte]
        set v := hIntro.choose
        have hvnot : v ∉ B ⟨i, by omega⟩ := hIntro.choose_spec.1
        have hBeq : B ⟨i + 1, hi⟩ = insert v (B ⟨i, by omega⟩) := hIntro.choose_spec.2
        have hSeq : S = insert v Sprev := by ext w; simp [S, Sprev, mem_bagFinset, hBeq]
        have hvS : v ∈ S := hSeq ▸ Finset.mem_insert_self v Sprev
        have hvnotSprev : v ∉ Sprev := by simp [Sprev, mem_bagFinset, hvnot]
        have hvnotPref : v ∉ prefixVertices B ⟨i, by omega⟩ :=
          introduce_not_mem_prefix hB.isPathDecomposition hi hvnot hBeq
        have hPrefEq : prefixVertices B ⟨i + 1, hi⟩ = insert v (prefixVertices B ⟨i, by omega⟩) :=
          prefixVertices_introduce hi hBeq
        set Pq := compAt ⟨i + 1, hi⟩ v ∩ S
        have hPqP : Pq ∈ P_at ⟨i + 1, hi⟩ := Finset.mem_image.mpr ⟨v, hvS, rfl⟩
        have hvPq : v ∈ Pq := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
          ⟨bagFinset_subset_prefixVertices B ⟨i + 1, hi⟩ hvS, SimpleGraph.Reachable.refl v⟩, hvS⟩
        -- Exact edge decomposition: `F_at (i + 1) = F_at i ∪ (S \ Pq).image (fun u ↦ s(v, u))`,
        -- disjoint union, with `((S \ Pq).image ...).card = S.card - Pq.card`!
        let Fnew : Finset (Sym2 V) := (S \ Pq).image fun u ↦ s(v, u)
        have hF_split : F_at ⟨i + 1, hi⟩ = F_at ⟨i, by omega⟩ ∪ Fnew := by
          ext e
          induction e using Sym2.ind with
          | _ a b =>
            simp only [F_at, Fnew, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
              SimpleGraph.mem_edgeSet]
            constructor
            · rintro ⟨heF, hadjG, haP, hbP⟩
              rw [hPrefEq] at haP hbP
              rcases Finset.mem_insert.mp haP with rfl | hap
              · rcases Finset.mem_insert.mp hbP with rfl | hbp
                · exact (G.loopless.irrefl v hadjG).elim
                · right
                  have hbB : b ∈ B ⟨i, by omega⟩ :=
                    (introduce_adj_iff hB.isCliquePathDecomposition hi hvnot hBeq hbp).mp hadjG
                  have hbS : b ∈ S := hSeq ▸ Finset.mem_insert_of_mem
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbB⟩)
                  have hbnotPq : b ∉ Pq := fun hm ↦
                    hfaith v b hadjG (Finset.mem_filter.mp (Finset.mem_inter.mp hm).1).2 heF
                  exact ⟨b, Finset.mem_sdiff.mpr ⟨hbS, hbnotPq⟩, rfl⟩
              · rcases Finset.mem_insert.mp hbP with rfl | hbp
                · right
                  have haB : a ∈ B ⟨i, by omega⟩ :=
                    (introduce_adj_iff hB.isCliquePathDecomposition hi hvnot hBeq hap).mp hadjG.symm
                  have haS : a ∈ S := hSeq ▸ Finset.mem_insert_of_mem
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ a, haB⟩)
                  have hanotPq : a ∉ Pq := fun hm ↦
                    hfaith v a hadjG.symm (Finset.mem_filter.mp (Finset.mem_inter.mp hm).1).2
                      (by rw [Sym2.eq_swap]; exact heF)
                  exact ⟨a, Finset.mem_sdiff.mpr ⟨haS, hanotPq⟩, Sym2.eq_swap⟩
                · left; exact ⟨heF, hadjG, hap, hbp⟩
            · rintro (⟨heF, hadjG, hap, hbp⟩ | ⟨u, hu, heq⟩)
              · exact ⟨heF, hadjG, hPrefEq ▸ Finset.mem_insert_of_mem hap,
                  hPrefEq ▸ Finset.mem_insert_of_mem hbp⟩
              · obtain ⟨huS, hunotPq⟩ := Finset.mem_sdiff.mp hu
                have huSprev : u ∈ Sprev := (Finset.mem_insert.mp (hSeq ▸ huS)).resolve_left
                  fun h ↦ hunotPq (h ▸ hvPq)
                have huPref := bagFinset_subset_prefixVertices B ⟨i, by omega⟩ huSprev
                have hadjG : G.Adj v u :=
                  (introduce_adj_iff hB.isCliquePathDecomposition hi hvnot hBeq huPref).mpr
                    (Finset.mem_filter.mp huSprev).2
                have hnotr : ¬ G₀.Reachable v u := fun hr ↦
                  hunotPq (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
                    ⟨hPrefEq ▸ Finset.mem_insert_of_mem huPref, (hG'_reach_iff v u).mpr hr⟩, huS⟩)
                have hvuF : s(v, u) ∈ F :=
                  Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadjG, hnotr⟩
                rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨hvuF, hadjG, hPrefEq ▸ Finset.mem_insert_self v _,
                    hPrefEq ▸ Finset.mem_insert_of_mem huPref⟩
                · exact ⟨by rw [Sym2.eq_swap]; exact hvuF, hadjG.symm,
                    hPrefEq ▸ Finset.mem_insert_of_mem huPref,
                    hPrefEq ▸ Finset.mem_insert_self v _⟩
        have hF_disj : Disjoint (F_at ⟨i, by omega⟩) Fnew := by
          rw [Finset.disjoint_left]
          intro e h1 h2
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h2
          exact hvnotPref
            ((prefixGraph G B ⟨i, by omega⟩).mem_edgeSet.mp (Finset.mem_filter.mp h1).2).2.1
        have hFnew_card : Fnew.card = S.card - Pq.card := by
          have hinj : Set.InjOn (fun u ↦ s(v, u)) (↑(S \ Pq) : Set V) := by
            intro u₁ hu₁ u₂ hu₂ heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, h⟩ | ⟨_, h2⟩
            · exact h
            · subst h2
              exact ((Finset.mem_sdiff.mp (Finset.mem_coe.mp hu₁)).2 hvPq).elim
          rw [Finset.card_image_of_injOn hinj, Finset.card_sdiff,
            Finset.inter_eq_left.mpr (show Pq ⊆ S from Finset.inter_subset_right)]
        have hcard_eq :
            (F_at ⟨i + 1, hi⟩).card = (F_at ⟨i, by omega⟩).card + (S.card - Pq.card) := by
          rw [hF_split, Finset.card_union_of_disjoint hF_disj, hFnew_card]
        have hsub_eq :
            (F_at ⟨i + 1, hi⟩).card - (S.card - Pq.card) = (F_at ⟨i, by omega⟩).card := by
          omega
        refine ⟨Pq, hPqP, hvPq, by omega, ?_⟩
        rw [hsub_eq]
        -- Helper: for any `u ∈ Sprev`, `compAt (i+1) u` is `insert v (compAt i u)` if
        -- `G'.Reachable v u`, else `compAt i u`.
        have hcomp_step : ∀ u ∈ Sprev,
            compAt ⟨i + 1, hi⟩ u =
              if G'.Reachable v u then insert v (compAt ⟨i, by omega⟩ u)
              else compAt ⟨i, by omega⟩ u := by
          intro u _
          split_ifs with hvu
          · ext w
            simp only [compAt, hPrefEq, Finset.mem_insert, Finset.mem_filter]
            constructor
            · rintro ⟨rfl | hwp, hr⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hwp, hr⟩
            · rintro (rfl | ⟨hwp, hr⟩)
              · exact ⟨Or.inl rfl, hvu.symm⟩
              · exact ⟨Or.inr hwp, hr⟩
          · ext w
            simp only [compAt, hPrefEq, Finset.mem_insert, Finset.mem_filter]
            constructor
            · rintro ⟨rfl | hwp, hr⟩
              · exact (hvu hr.symm).elim
              · exact ⟨hwp, hr⟩
            · rintro ⟨hwp, hr⟩
              exact ⟨Or.inr hwp, hr⟩
        split_ifs with hPq_gt
        · -- Case 1: `1 < Pq.card`
          have hPq'_ne : (Pq.erase v).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hvPq]; omega
          obtain ⟨u₀, hu₀⟩ := hPq'_ne
          have hu₀_Sprev : u₀ ∈ Sprev :=
            (Finset.mem_insert.mp
              (hSeq ▸ (Finset.mem_inter.mp (Finset.mem_erase.mp hu₀).2).2)).resolve_left
              (Finset.mem_erase.mp hu₀).1
          have hvu₀ : G'.Reachable v u₀ :=
            (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_erase.mp hu₀).2).1).2
          have hPq'_eq : Pq.erase v = compAt ⟨i, by omega⟩ u₀ ∩ Sprev := by
            ext w
            simp only [Pq, compAt, hPrefEq, hSeq, Finset.mem_erase, Finset.mem_inter,
              Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hwv, ⟨rfl | hwp, hr⟩, hwS⟩
              · exact (hwv rfl).elim
              · exact ⟨⟨hwp, hvu₀.symm.trans hr⟩, hwS.resolve_left hwv⟩
            · rintro ⟨⟨hwp, hr⟩, hwSp⟩
              exact ⟨fun h ↦ hvnotSprev (h ▸ hwSp), ⟨Or.inr hwp, hvu₀.trans hr⟩, Or.inr hwSp⟩
          have hP'_eq : insert (Pq.erase v) ((P_at ⟨i + 1, hi⟩).erase Pq) = P_at ⟨i, by omega⟩ := by
            ext q
            constructor
            · intro hq
              rcases Finset.mem_insert.mp hq with rfl | hqEr
              · rw [hPq'_eq]; exact Finset.mem_image.mpr ⟨u₀, hu₀_Sprev, rfl⟩
              · obtain ⟨hqne, hqP⟩ := Finset.mem_erase.mp hqEr
                obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hqP
                change u ∈ S at huS
                rcases Finset.mem_insert.mp (hSeq ▸ huS) with rfl | huSp
                · exact (hqne rfl).elim
                · have hnotvu : ¬ G'.Reachable v u := by
                    intro hr
                    apply hqne
                    ext w; simp only [Pq, compAt, Finset.mem_inter, Finset.mem_filter]
                    exact ⟨fun ⟨⟨hw, h1⟩, hs⟩ ↦ ⟨⟨hw, hr.trans h1⟩, hs⟩,
                      fun ⟨⟨hw, h2⟩, hs⟩ ↦ ⟨⟨hw, hr.symm.trans h2⟩, hs⟩⟩
                  refine Finset.mem_image.mpr ⟨u, huSp, ?_⟩
                  change compAt ⟨i, by omega⟩ u ∩ Sprev = compAt ⟨i + 1, hi⟩ u ∩ S
                  rw [hcomp_step u huSp, hSeq]
                  simp only [hnotvu, ↓reduceIte]
                  ext w; simp only [Finset.mem_inter, Finset.mem_insert]
                  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩, fun ⟨h1, h2⟩ ↦
                    ⟨h1, h2.resolve_left fun h ↦ hvnotPref (h ▸ (Finset.mem_filter.mp h1).1)⟩⟩
            · intro hq
              obtain ⟨u, huSp, rfl⟩ := Finset.mem_image.mp hq
              by_cases hvu : G'.Reachable v u
              · rw [Finset.mem_insert]; left; rw [hPq'_eq]
                ext w; simp only [compAt, Finset.mem_inter, Finset.mem_filter]
                exact ⟨fun ⟨⟨hw, h1⟩, hs⟩ ↦ ⟨⟨hw, hvu₀.symm.trans (hvu.trans h1)⟩, hs⟩,
                  fun ⟨⟨hw, h2⟩, hs⟩ ↦ ⟨⟨hw, hvu.symm.trans (hvu₀.trans h2)⟩, hs⟩⟩
              · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, ?_⟩)
                · intro heq; exact hvnotSprev (Finset.mem_inter.mp (heq ▸ hvPq)).2
                · refine Finset.mem_image.mpr
                    ⟨u, (by rw [hSeq]; exact Finset.mem_insert_of_mem huSp : u ∈ S), ?_⟩
                  change compAt ⟨i + 1, hi⟩ u ∩ S = compAt ⟨i, by omega⟩ u ∩ Sprev
                  rw [hcomp_step u huSp, hSeq]
                  simp only [hvu, ↓reduceIte]
                  ext w; simp only [Finset.mem_inter, Finset.mem_insert]
                  exact ⟨fun ⟨h1, h2⟩ ↦
                    ⟨h1, h2.resolve_left fun h ↦ hvnotPref (h ▸ (Finset.mem_filter.mp h1).1)⟩,
                    fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩⟩
          have hα'_eq : (fun q ↦ if q = Pq.erase v then α_at ⟨i + 1, hi⟩ Pq - 1
              else if q = Pq then 0 else α_at ⟨i + 1, hi⟩ q) = α_at ⟨i, by omega⟩ := by
            funext q
            by_cases hq1 : q = Pq.erase v
            · subst hq1
              simp only [↓reduceIte]
              rw [hPq'_eq, hα_at_eq ⟨i, by omega⟩ u₀ hu₀_Sprev, hα_at_eq ⟨i + 1, hi⟩ v hvS]
              have hcomp_v_eq : compAt ⟨i + 1, hi⟩ v = insert v (compAt ⟨i, by omega⟩ u₀) := by
                ext w; simp only [compAt, hPrefEq, Finset.mem_insert, Finset.mem_filter]
                constructor
                · rintro ⟨rfl | hwp, hr⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hwp, hvu₀.symm.trans hr⟩
                · rintro (rfl | ⟨hwp, hr⟩)
                  · exact ⟨Or.inl rfl, SimpleGraph.Reachable.refl v⟩
                  · exact ⟨Or.inr hwp, hvu₀.trans hr⟩
              have hvnotC : v ∉ compAt ⟨i, by omega⟩ u₀ := fun hm ↦
                hvnotPref (Finset.mem_filter.mp hm).1
              rw [hcomp_v_eq, Finset.card_insert_of_notMem hvnotC]
              omega
            · by_cases hq2 : q = Pq
              · subst hq2
                simp only [hq1, ↓reduceIte]
                symm
                exact (hBag_at ⟨i, by omega⟩).2.2.2.2 Pq fun hm ↦
                  hvnotSprev (by
                    change v ∈ bagFinset B ⟨i, by omega⟩
                    rw [← (hBag_at ⟨i, by omega⟩).2.2.1]
                    exact Finset.mem_biUnion.mpr ⟨Pq, hm, hvPq⟩)
              · simp only [hq1, hq2, ↓reduceIte]
                by_cases hqP' : q ∈ P_at ⟨i, by omega⟩
                · obtain ⟨u, huSp, rfl⟩ := Finset.mem_image.mp hqP'
                  have hnotvu : ¬ G'.Reachable v u := fun hr ↦ hq1 (by
                    rw [hPq'_eq]; ext w; simp only [compAt, Finset.mem_inter, Finset.mem_filter]
                    exact ⟨fun ⟨⟨hw, h1⟩, hs⟩ ↦ ⟨⟨hw, hvu₀.symm.trans (hr.trans h1)⟩, hs⟩,
                      fun ⟨⟨hw, h2⟩, hs⟩ ↦ ⟨⟨hw, hr.symm.trans (hvu₀.trans h2)⟩, hs⟩⟩)
                  have hsame : compAt ⟨i + 1, hi⟩ u ∩ S = compAt ⟨i, by omega⟩ u ∩ Sprev := by
                    rw [hcomp_step u huSp, hSeq]
                    simp only [hnotvu, ↓reduceIte]
                    ext w; simp only [Finset.mem_inter, Finset.mem_insert]
                    exact ⟨fun ⟨h1, h2⟩ ↦
                      ⟨h1, h2.resolve_left fun h ↦ hvnotPref (h ▸ (Finset.mem_filter.mp h1).1)⟩,
                      fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩⟩
                  have huS' : u ∈ S := by rw [hSeq]; exact Finset.mem_insert_of_mem huSp
                  change α_at ⟨i + 1, hi⟩ (compAt ⟨i, by omega⟩ u ∩ Sprev) =
                    α_at ⟨i, by omega⟩ (compAt ⟨i, by omega⟩ u ∩ Sprev)
                  rw [← hsame, hα_at_eq ⟨i + 1, hi⟩ u huS',
                    hsame, hα_at_eq ⟨i, by omega⟩ u huSp, hcomp_step u huSp]
                  simp only [hnotvu, ↓reduceIte]
                · have hqnotP : q ∉ P_at ⟨i + 1, hi⟩ := fun hqP ↦ hqP' (by
                    rw [← hP'_eq]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hq2, hqP⟩))
                  rw [(hBag_at ⟨i + 1, hi⟩).2.2.2.2 q hqnotP,
                    (hBag_at ⟨i, by omega⟩).2.2.2.2 q hqP']
          rw [hP'_eq, hα'_eq]
          exact ih (by omega)
        · -- Case 2: `Pq = {v}` (`¬ 1 < Pq.card`)
          have hPq_sing : Pq = {v} := by
            have h1 : Pq.card = 1 := by
              have hpos := Finset.card_pos.mpr ((hBag_at ⟨i + 1, hi⟩).1 Pq hPqP)
              omega
            obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
            rw [hw] at hvPq ⊢
            rw [Finset.mem_singleton.mp hvPq]
          -- No vertex of `prefixVertices B i` is reachable from `v` in `G'`, because any walk from
          -- `v` into `prefixVertices B i` must pass through `B i`, contradicting `Pq = {v}`!
          have hcomp_v_sing : compAt ⟨i + 1, hi⟩ v = {v} := by
            ext w
            simp only [compAt, hPrefEq, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | hwp, hr⟩
              · rfl
              · exfalso
                obtain ⟨j₁, hj₁i, hwj₁⟩ := (Finset.mem_filter.mp hwp).2
                have hv_next : v ∈ B ⟨i + 1, hi⟩ := hBeq ▸ Set.mem_insert v _
                have hle_G : G' ≤ G := fun a b h ↦ (G.deleteEdges_adj.mp h).1
                obtain ⟨p⟩ := hr.symm
                obtain ⟨u, hu_supp, huB⟩ := walk_hits_bag_of_le hB.isPathDecomposition
                  (p.mapLe hle_G) hj₁i (Fin.le_def.mpr (Nat.le_succ i)) hwj₁ hv_next
                have hu_p : u ∈ p.support := by simpa using hu_supp
                have hvu : G'.Reachable v u :=
                  hr.trans (p.reachable_of_mem_support (SimpleGraph.Walk.start_mem_support p) hu_p)
                have huS : u ∈ S := hSeq ▸ Finset.mem_insert_of_mem
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huB⟩)
                have huPq : u ∈ Pq := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
                  ⟨bagFinset_subset_prefixVertices B ⟨i + 1, hi⟩ huS, hvu⟩, huS⟩
                rw [hPq_sing, Finset.mem_singleton] at huPq
                exact hvnot (huPq ▸ huB)
            · rintro rfl; exact ⟨Or.inl rfl, SimpleGraph.Reachable.refl v⟩
          refine ⟨?_, ?_⟩
          · rw [hα_at_eq ⟨i + 1, hi⟩ v hvS, hcomp_v_sing, Finset.card_singleton]
          · have hno_vu : ∀ u ∈ Sprev, ¬ G'.Reachable v u := fun u huSp hr ↦ by
              have huPref := bagFinset_subset_prefixVertices B ⟨i, by omega⟩ huSp
              have : u ∈ compAt ⟨i + 1, hi⟩ v :=
                Finset.mem_filter.mpr ⟨hPrefEq ▸ Finset.mem_insert_of_mem huPref, hr⟩
              rw [hcomp_v_sing, Finset.mem_singleton] at this
              exact hvnotSprev (this ▸ huSp)
            have hP'_eq : (P_at ⟨i + 1, hi⟩).erase Pq = P_at ⟨i, by omega⟩ := by
              ext q
              constructor
              · intro hq
                obtain ⟨hqne, hqP⟩ := Finset.mem_erase.mp hq
                obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hqP
                change u ∈ S at huS
                rcases Finset.mem_insert.mp (hSeq ▸ huS) with rfl | huSp
                · exact (hqne rfl).elim
                · refine Finset.mem_image.mpr ⟨u, huSp, ?_⟩
                  change compAt ⟨i, by omega⟩ u ∩ Sprev = compAt ⟨i + 1, hi⟩ u ∩ S
                  rw [hcomp_step u huSp, hSeq]
                  simp only [hno_vu u huSp, ↓reduceIte]
                  ext w; simp only [Finset.mem_inter, Finset.mem_insert]
                  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩, fun ⟨h1, h2⟩ ↦
                    ⟨h1, h2.resolve_left fun h ↦ hvnotPref (h ▸ (Finset.mem_filter.mp h1).1)⟩⟩
              · intro hq
                obtain ⟨u, huSp, rfl⟩ := Finset.mem_image.mp hq
                refine Finset.mem_erase.mpr
                  ⟨fun heq ↦ hvnotSprev (Finset.mem_inter.mp (heq ▸ hvPq)).2, ?_⟩
                refine Finset.mem_image.mpr
                  ⟨u, (by rw [hSeq]; exact Finset.mem_insert_of_mem huSp : u ∈ S), ?_⟩
                change compAt ⟨i + 1, hi⟩ u ∩ S = compAt ⟨i, by omega⟩ u ∩ Sprev
                rw [hcomp_step u huSp, hSeq]
                simp only [hno_vu u huSp, ↓reduceIte]
                ext w; simp only [Finset.mem_inter, Finset.mem_insert]
                exact ⟨fun ⟨h1, h2⟩ ↦
                  ⟨h1, h2.resolve_left fun h ↦ hvnotPref (h ▸ (Finset.mem_filter.mp h1).1)⟩,
                  fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩⟩
            have hα'_eq :
                (fun q ↦ if q = Pq then 0 else α_at ⟨i + 1, hi⟩ q) = α_at ⟨i, by omega⟩ := by
              funext q
              by_cases hqPq : q = Pq
              · subst hqPq
                simp only [↓reduceIte]
                symm
                exact (hBag_at ⟨i, by omega⟩).2.2.2.2 Pq fun hm ↦
                  hvnotSprev (by
                    change v ∈ bagFinset B ⟨i, by omega⟩
                    rw [← (hBag_at ⟨i, by omega⟩).2.2.1]
                    exact Finset.mem_biUnion.mpr ⟨Pq, hm, hvPq⟩)
              · simp only [hqPq, ↓reduceIte]
                by_cases hqP' : q ∈ P_at ⟨i, by omega⟩
                · obtain ⟨u, huSp, rfl⟩ := Finset.mem_image.mp hqP'
                  have hsame : compAt ⟨i + 1, hi⟩ u ∩ S = compAt ⟨i, by omega⟩ u ∩ Sprev := by
                    rw [hcomp_step u huSp, hSeq]
                    simp only [hno_vu u huSp, ↓reduceIte]
                    ext w; simp only [Finset.mem_inter, Finset.mem_insert]
                    exact ⟨fun ⟨h1, h2⟩ ↦
                      ⟨h1, h2.resolve_left fun h ↦ hvnotPref (h ▸ (Finset.mem_filter.mp h1).1)⟩,
                      fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩⟩
                  have huS' : u ∈ S := by rw [hSeq]; exact Finset.mem_insert_of_mem huSp
                  change α_at ⟨i + 1, hi⟩ (compAt ⟨i, by omega⟩ u ∩ Sprev) =
                    α_at ⟨i, by omega⟩ (compAt ⟨i, by omega⟩ u ∩ Sprev)
                  rw [← hsame, hα_at_eq ⟨i + 1, hi⟩ u huS',
                    hsame, hα_at_eq ⟨i, by omega⟩ u huSp, hcomp_step u huSp]
                  simp only [hno_vu u huSp, ↓reduceIte]
                · have hqnotP : q ∉ P_at ⟨i + 1, hi⟩ := fun hqP ↦ hqP' (by
                    rw [← hP'_eq]; exact Finset.mem_erase.mpr ⟨hqPq, hqP⟩)
                  rw [(hBag_at ⟨i + 1, hi⟩).2.2.2.2 q hqnotP,
                    (hBag_at ⟨i, by omega⟩).2.2.2.2 q hqP']
            rw [hP'_eq, hα'_eq]
            exact ih (by omega)
      · -- Forget step
        have hForg : ∃ v ∈ B ⟨i, by omega⟩, B ⟨i + 1, hi⟩ = B ⟨i, by omega⟩ \ {v} :=
          htr.resolve_left hIntro
        simp only [hIntro, hForg, ↓reduceDIte]
        set v := hForg.choose
        have hvB : v ∈ B ⟨i, by omega⟩ := hForg.choose_spec.1
        have hBeq : B ⟨i + 1, hi⟩ = B ⟨i, by omega⟩ \ {v} := hForg.choose_spec.2
        have hPrefEq : prefixVertices B ⟨i + 1, hi⟩ = prefixVertices B ⟨i, by omega⟩ :=
          prefixVertices_forget hi hBeq
        have hF_eq : F_at ⟨i + 1, hi⟩ = F_at ⟨i, by omega⟩ := by
          ext e
          induction e using Sym2.ind with
          | _ a b => simp [F_at, SimpleGraph.mem_edgeSet, prefixGraph_adj, hPrefEq]
        have hcomp_eq : ∀ u, compAt ⟨i + 1, hi⟩ u = compAt ⟨i, by omega⟩ u := fun u ↦ by
          simp [compAt, hPrefEq]
        have hSeq : S = Sprev.erase v := by ext w; simp [S, Sprev, mem_bagFinset, hBeq, and_comm]
        have hinter_erase : ∀ A : Finset V, A ∩ Sprev.erase v = (A ∩ Sprev).erase v := fun A ↦ by
          ext w; simp [and_left_comm]
        have hvSprev : v ∈ Sprev := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvB⟩
        have hvnotS : v ∉ S := by rw [hSeq]; exact Finset.notMem_erase v Sprev
        rw [hF_eq]
        set Pv := compAt ⟨i, by omega⟩ v ∩ Sprev
        have hPv_in : Pv ∈ P_at ⟨i, by omega⟩ := Finset.mem_image.mpr ⟨v, hvSprev, rfl⟩
        by_cases hPv_sing : Pv = {v}
        · -- Forget Case 2: `{v}` is a singleton block in `P_at i`
          right
          refine ⟨(compAt ⟨i, by omega⟩ v).card,
            Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr
              ⟨bagFinset_subset_prefixVertices B ⟨i, by omega⟩ hvSprev,
                SimpleGraph.Reachable.refl v⟩⟩,
            ?_, ?_⟩
          · have hsub : compAt ⟨i, by omega⟩ v ⊆ Finset.univ.filter fun w ↦ G₀.Reachable v w :=
              fun w hw ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_univ w, (hG'_reach_iff v w).mp (Finset.mem_filter.mp hw).2⟩
            exact (Finset.card_le_card hsub).trans (hFbnd v)
          · have hP'_eq : insert {v} (P_at ⟨i + 1, hi⟩) = P_at ⟨i, by omega⟩ := by
              ext q
              constructor
              · intro hq
                rcases Finset.mem_insert.mp hq with rfl | hqP
                · exact hPv_sing ▸ hPv_in
                · obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hqP
                  change u ∈ S at huS
                  have huSp := (Finset.mem_erase.mp (hSeq ▸ huS)).2
                  have hune := (Finset.mem_erase.mp (hSeq ▸ huS)).1
                  have hnotvu : ¬ G'.Reachable v u := fun hr ↦ hune (by
                    have : u ∈ Pv := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
                      ⟨bagFinset_subset_prefixVertices B ⟨i, by omega⟩ huSp, hr⟩, huSp⟩
                    rw [hPv_sing, Finset.mem_singleton] at this; exact this)
                  refine Finset.mem_image.mpr ⟨u, huSp, ?_⟩
                  change compAt ⟨i, by omega⟩ u ∩ Sprev = compAt ⟨i + 1, hi⟩ u ∩ S
                  rw [hcomp_eq u, hSeq, hinter_erase, Finset.erase_eq_of_notMem]
                  intro hm; exact hnotvu (Finset.mem_filter.mp (Finset.mem_inter.mp hm).1).2.symm
              · intro hq
                obtain ⟨u, huSp, rfl⟩ := Finset.mem_image.mp hq
                by_cases hvu : G'.Reachable v u
                · rw [Finset.mem_insert]; left
                  rw [← hPv_sing]
                  ext w; simp only [Pv, compAt, Finset.mem_inter, Finset.mem_filter]
                  exact ⟨fun ⟨⟨hw, h1⟩, hs⟩ ↦ ⟨⟨hw, hvu.trans h1⟩, hs⟩,
                    fun ⟨⟨hw, h2⟩, hs⟩ ↦ ⟨⟨hw, hvu.symm.trans h2⟩, hs⟩⟩
                · rw [Finset.mem_insert]; right
                  have hune : u ≠ v := fun h ↦ hvu (by subst h; exact SimpleGraph.Reachable.refl _)
                  refine Finset.mem_image.mpr
                    ⟨u, (by rw [hSeq]; exact Finset.mem_erase.mpr ⟨hune, huSp⟩ : u ∈ S), ?_⟩
                  change compAt ⟨i + 1, hi⟩ u ∩ S = compAt ⟨i, by omega⟩ u ∩ Sprev
                  rw [hcomp_eq u, hSeq, hinter_erase, Finset.erase_eq_of_notMem]
                  intro hm; exact hvu (Finset.mem_filter.mp (Finset.mem_inter.mp hm).1).2.symm
            have hα'_eq : (fun q ↦ if q = {v} then (compAt ⟨i, by omega⟩ v).card
                else α_at ⟨i + 1, hi⟩ q) = α_at ⟨i, by omega⟩ := by
              funext q
              by_cases hqv : q = {v}
              · subst hqv; simp only [↓reduceIte]
                rw [← hPv_sing, hα_at_eq ⟨i, by omega⟩ v hvSprev]
              · simp only [hqv, ↓reduceIte]
                by_cases hqP' : q ∈ P_at ⟨i, by omega⟩
                · obtain ⟨u, huSp, rfl⟩ := Finset.mem_image.mp hqP'
                  have hnotvu : ¬ G'.Reachable v u := fun hr ↦ hqv (by
                    rw [← hPv_sing]
                    ext w; simp only [Pv, compAt, Finset.mem_inter, Finset.mem_filter]
                    exact ⟨fun ⟨⟨hw, h1⟩, hs⟩ ↦ ⟨⟨hw, hr.trans h1⟩, hs⟩,
                      fun ⟨⟨hw, h2⟩, hs⟩ ↦ ⟨⟨hw, hr.symm.trans h2⟩, hs⟩⟩)
                  have hune : u ≠ v :=
                    fun h ↦ hnotvu (by subst h; exact SimpleGraph.Reachable.refl _)
                  have hsame : compAt ⟨i + 1, hi⟩ u ∩ S = compAt ⟨i, by omega⟩ u ∩ Sprev := by
                    rw [hcomp_eq u, hSeq, hinter_erase, Finset.erase_eq_of_notMem]
                    intro hm; exact hnotvu (Finset.mem_filter.mp (Finset.mem_inter.mp hm).1).2.symm
                  have huS' : u ∈ S := by rw [hSeq]; exact Finset.mem_erase.mpr ⟨hune, huSp⟩
                  change α_at ⟨i + 1, hi⟩ (compAt ⟨i, by omega⟩ u ∩ Sprev) =
                    α_at ⟨i, by omega⟩ (compAt ⟨i, by omega⟩ u ∩ Sprev)
                  rw [← hsame, hα_at_eq ⟨i + 1, hi⟩ u huS',
                    hsame, hα_at_eq ⟨i, by omega⟩ u huSp, hcomp_eq u]
                · have hqnotP : q ∉ P_at ⟨i + 1, hi⟩ := fun hm ↦
                    hqP' (hP'_eq ▸ Finset.mem_insert_of_mem hm)
                  rw [(hBag_at ⟨i + 1, hi⟩).2.2.2.2 q hqnotP,
                    (hBag_at ⟨i, by omega⟩).2.2.2.2 q hqP']
            rw [hP'_eq, hα'_eq]
            exact ih (by omega)
        · -- Forget Case 1: `Pv` contains some vertex `u₀ ≠ v`
          left
          have hvPv : v ∈ Pv := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
            ⟨bagFinset_subset_prefixVertices B ⟨i, by omega⟩ hvSprev,
              SimpleGraph.Reachable.refl v⟩, hvSprev⟩
          have hPv_gt : (Pv.erase v).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            apply hPv_sing
            ext w; simp only [Finset.mem_singleton]
            constructor
            · intro hw
              by_contra hne
              have : w ∈ Pv.erase v := Finset.mem_erase.mpr ⟨hne, hw⟩
              rw [hemp] at this; simp at this
            · rintro rfl; exact hvPv
          obtain ⟨u₀, hu₀⟩ := hPv_gt
          have hu₀_ne : u₀ ≠ v := (Finset.mem_erase.mp hu₀).1
          have hu₀_Sprev : u₀ ∈ Sprev := (Finset.mem_inter.mp (Finset.mem_erase.mp hu₀).2).2
          have hu₀_S : u₀ ∈ S := hSeq ▸ Finset.mem_erase.mpr ⟨hu₀_ne, hu₀_Sprev⟩
          have hvu₀ : G'.Reachable v u₀ :=
            (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_erase.mp hu₀).2).1).2
          set Pq := Pv.erase v
          have hPq_eq : Pq = compAt ⟨i + 1, hi⟩ u₀ ∩ S := by
            dsimp only [Pq]
            rw [hcomp_eq u₀, hSeq, hinter_erase]
            congr 1
            ext w; simp only [Pv, compAt, Finset.mem_inter, Finset.mem_filter]
            exact ⟨fun ⟨⟨hw, h1⟩, hs⟩ ↦ ⟨⟨hw, hvu₀.symm.trans h1⟩, hs⟩,
              fun ⟨⟨hw, h2⟩, hs⟩ ↦ ⟨⟨hw, hvu₀.trans h2⟩, hs⟩⟩
          have hPq_in : Pq ∈ P_at ⟨i + 1, hi⟩ := hPq_eq ▸ Finset.mem_image.mpr ⟨u₀, hu₀_S, rfl⟩
          have hPq'_eq : insert v Pq = Pv := Finset.insert_erase hvPv
          have hP'_eq :
              insert (insert v Pq) ((P_at ⟨i + 1, hi⟩).erase Pq) = P_at ⟨i, by omega⟩ := by
            rw [hPq'_eq]
            ext q
            constructor
            · intro hq
              rcases Finset.mem_insert.mp hq with rfl | hqEr
              · exact hPv_in
              · obtain ⟨hqne, hqP⟩ := Finset.mem_erase.mp hqEr
                obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hqP
                change u ∈ S at huS
                have huSp := (Finset.mem_erase.mp (hSeq ▸ huS)).2
                have hnotvu : ¬ G'.Reachable v u := fun hr ↦ hqne (by
                  rw [hPq_eq]; ext w; simp only [compAt, Finset.mem_inter, Finset.mem_filter]
                  exact ⟨fun ⟨⟨hw, h1⟩, hs⟩ ↦ ⟨⟨hw, hvu₀.symm.trans (hr.trans h1)⟩, hs⟩,
                    fun ⟨⟨hw, h2⟩, hs⟩ ↦ ⟨⟨hw, hr.symm.trans (hvu₀.trans h2)⟩, hs⟩⟩)
                refine Finset.mem_image.mpr ⟨u, huSp, ?_⟩
                change compAt ⟨i, by omega⟩ u ∩ Sprev = compAt ⟨i + 1, hi⟩ u ∩ S
                rw [hcomp_eq u, hSeq, hinter_erase, Finset.erase_eq_of_notMem]
                intro hm; exact hnotvu (Finset.mem_filter.mp (Finset.mem_inter.mp hm).1).2.symm
            · intro hq
              obtain ⟨u, huSp, rfl⟩ := Finset.mem_image.mp hq
              by_cases hvu : G'.Reachable v u
              · rw [Finset.mem_insert]; left
                ext w; simp only [Pv, compAt, Finset.mem_inter, Finset.mem_filter]
                exact ⟨fun ⟨⟨hw, h1⟩, hs⟩ ↦ ⟨⟨hw, hvu.trans h1⟩, hs⟩,
                  fun ⟨⟨hw, h2⟩, hs⟩ ↦ ⟨⟨hw, hvu.symm.trans h2⟩, hs⟩⟩
              · rw [Finset.mem_insert]; right
                have hune : u ≠ v := fun h ↦ hvu (by subst h; exact SimpleGraph.Reachable.refl _)
                have hsame : compAt ⟨i + 1, hi⟩ u ∩ S = compAt ⟨i, by omega⟩ u ∩ Sprev := by
                  rw [hcomp_eq u, hSeq, hinter_erase, Finset.erase_eq_of_notMem]
                  intro hm; exact hvu (Finset.mem_filter.mp (Finset.mem_inter.mp hm).1).2.symm
                refine Finset.mem_erase.mpr ⟨fun heq ↦ hvu (by
                  have : u₀ ∈ compAt ⟨i, by omega⟩ u ∩ Sprev := heq ▸ hu₀
                  exact hvu₀.trans (Finset.mem_filter.mp (Finset.mem_inter.mp this).1).2.symm),
                  hsame ▸ Finset.mem_image.mpr
                    ⟨u, (by rw [hSeq]; exact Finset.mem_erase.mpr ⟨hune, huSp⟩ : u ∈ S), rfl⟩⟩
          have hα'_eq : (fun q ↦ if q = insert v Pq then α_at ⟨i + 1, hi⟩ Pq
              else if q = Pq then 0 else α_at ⟨i + 1, hi⟩ q) = α_at ⟨i, by omega⟩ := by
            rw [hPq'_eq]
            funext q
            by_cases hq1 : q = Pv
            · subst hq1; simp only [↓reduceIte]
              rw [hPq_eq, hα_at_eq ⟨i + 1, hi⟩ u₀ hu₀_S, hα_at_eq ⟨i, by omega⟩ v hvSprev,
                hcomp_eq u₀]
              congr 1; ext w; simp only [compAt, Finset.mem_filter]
              exact ⟨fun ⟨hw, h1⟩ ↦ ⟨hw, hvu₀.trans h1⟩, fun ⟨hw, h2⟩ ↦ ⟨hw, hvu₀.symm.trans h2⟩⟩
            · by_cases hq2 : q = Pq
              · subst hq2; simp only [hq1, ↓reduceIte]; symm
                exact (hBag_at ⟨i, by omega⟩).2.2.2.2 Pq fun hm ↦
                  hq1 (by
                    by_contra hne
                    exact Finset.disjoint_left.mp ((hBag_at ⟨i, by omega⟩).2.1 hm hPv_in hne)
                      hu₀ (Finset.mem_erase.mp hu₀).2)
              · simp only [hq1, hq2, ↓reduceIte]
                by_cases hqP' : q ∈ P_at ⟨i, by omega⟩
                · obtain ⟨u, huSp, rfl⟩ := Finset.mem_image.mp hqP'
                  have hnotvu : ¬ G'.Reachable v u := fun hr ↦ hq1 (by
                    ext w; simp only [Pv, compAt, Finset.mem_inter, Finset.mem_filter]
                    exact ⟨fun ⟨⟨hw, h1⟩, hs⟩ ↦ ⟨⟨hw, hr.trans h1⟩, hs⟩,
                      fun ⟨⟨hw, h2⟩, hs⟩ ↦ ⟨⟨hw, hr.symm.trans h2⟩, hs⟩⟩)
                  have hune : u ≠ v :=
                    fun h ↦ hnotvu (by subst h; exact SimpleGraph.Reachable.refl _)
                  have hsame : compAt ⟨i + 1, hi⟩ u ∩ S = compAt ⟨i, by omega⟩ u ∩ Sprev := by
                    rw [hcomp_eq u, hSeq, hinter_erase, Finset.erase_eq_of_notMem]
                    intro hm; exact hnotvu (Finset.mem_filter.mp (Finset.mem_inter.mp hm).1).2.symm
                  have huS' : u ∈ S := by rw [hSeq]; exact Finset.mem_erase.mpr ⟨hune, huSp⟩
                  change α_at ⟨i + 1, hi⟩ (compAt ⟨i, by omega⟩ u ∩ Sprev) =
                    α_at ⟨i, by omega⟩ (compAt ⟨i, by omega⟩ u ∩ Sprev)
                  rw [← hsame, hα_at_eq ⟨i + 1, hi⟩ u huS',
                    hsame, hα_at_eq ⟨i, by omega⟩ u huSp, hcomp_eq u]
                · have hqnotP : q ∉ P_at ⟨i + 1, hi⟩ := fun hm ↦ hqP' (by
                    rw [← hP'_eq, hPq'_eq]
                    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hq2, hm⟩))
                  rw [(hBag_at ⟨i + 1, hi⟩).2.2.2.2 q hqnotP,
                    (hBag_at ⟨i, by omega⟩).2.2.2.2 q hqP']
          refine ⟨Pq, hPq_in, ?_⟩
          rw [hP'_eq, hα'_eq]
          exact ih (by omega)
  -- Evaluate `hmain` at `m - 1`, where `B (m - 1) = ∅` and `F_at (m - 1) = F`.
  have hm := hB.2.choose
  have hBm1 := hB.2.choose_spec.2.1
  have hSm1 : bagFinset B ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = ∅ := by
    ext v; simp [mem_bagFinset, hBm1]
  have hPm1 : P_at ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = ∅ := by simp [P_at, hSm1]
  have hαm1 : α_at ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = fun _ ↦ 0 := by
    funext q; dsimp only [α_at]
    have hnot : ¬ ∃ u ∈ bagFinset B ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩,
        compAt ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ u ∩
          bagFinset B ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = q := by
      rintro ⟨u, hu, _⟩; rw [hSm1] at hu; simp at hu
    simp only [hnot, ↓reduceDIte]
  have hF_le_k : (F_at ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩).card ≤ k :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans hFcard
  -- Monotonicity of `IntervalDPFeasible` in `c`
  have hmono : ∀ (i : ℕ) (hi : i < m) (P : Finset (Finset V)) (α : Finset V → ℕ)
      {c₁ c₂ : ℕ}, c₁ ≤ c₂ → IntervalDPFeasible G B h i hi P α c₁ →
      IntervalDPFeasible G B h i hi P α c₂ := by
    intro i
    induction i with
    | zero => intro hi P α _ _ _ h1; exact h1
    | succ i ihi =>
      intro hi P α c₁ c₂ hle ⟨hBag, hStep⟩
      refine ⟨hBag, ?_⟩
      by_cases hIntro : ∃ v ∉ B ⟨i, by omega⟩, B ⟨i + 1, hi⟩ = insert v (B ⟨i, by omega⟩)
      · simp only [hIntro, ↓reduceDIte] at hStep ⊢
        obtain ⟨Pq, hPqP, hvPq, hc1, hbr⟩ := hStep
        refine ⟨Pq, hPqP, hvPq, hc1.trans hle, ?_⟩
        split_ifs at hbr ⊢ with hgt
        · exact ihi (by omega) _ _ (Nat.sub_le_sub_right hle _) hbr
        · exact ⟨hbr.1, ihi (by omega) _ _ (Nat.sub_le_sub_right hle _) hbr.2⟩
      · have hForg := (hB.2.choose_spec.2.2 i hi).resolve_left hIntro
        simp only [hIntro, hForg, ↓reduceDIte] at hStep ⊢
        rcases hStep with ⟨Pq, hPqP, h1⟩ | ⟨s, hs1, hs2, h2⟩
        · exact Or.inl ⟨Pq, hPqP, ihi (by omega) _ _ hle h1⟩
        · exact Or.inr ⟨s, hs1, hs2, ihi (by omega) _ _ hle h2⟩
  have hfinal := hmain (m - 1) (Nat.sub_lt hm zero_lt_one)
  rw [hPm1, hαm1] at hfinal
  exact hmono (m - 1) (Nat.sub_lt hm zero_lt_one) ∅ (fun _ ↦ 0) hF_le_k hfinal

/-- **Theorem 16 (Exact DP correctness on nice clique path decompositions)**:
For any nice clique path decomposition `B : Fin m → Set V` of `G`, the DP entry at the final bag
`m - 1` satisfies `IntervalDPFeasible G B h (m - 1) _ ∅ 0 k ↔ HasTFreeEdgeDeletion G k h`. -/
theorem theorem16_dp_iff_hasTFreeEdgeDeletion {G : SimpleGraph V} {m : ℕ} {B : Fin m → Set V}
    (hB : IsNiceCliquePathDecomposition G B) (k h : ℕ) :
    IntervalDPFeasible G B h (m - 1) (Nat.sub_lt hB.2.choose zero_lt_one) ∅ (fun _ ↦ 0) k ↔
      HasTFreeEdgeDeletion G k h := by
  classical
  constructor
  · intro hdp
    obtain ⟨F, hFcard, hFsub, hbnd, _, _, _⟩ :=
      intervalDP_sound hB h (m - 1) (Nat.sub_lt hB.2.choose zero_lt_one) ∅ (fun _ ↦ 0) k hdp
    rw [prefixGraph_last hB.isPathDecomposition hB.2.choose] at hFsub hbnd
    refine ⟨F, ⟨hFsub, ?_⟩, hFcard⟩
    rw [hasBoundedComponents_iff_card_filter]
    intro v
    exact hbnd v (by
      rw [prefixVertices_last hB.isPathDecomposition hB.2.choose]; exact Finset.mem_univ v)
  · exact intervalDP_complete hB

/-! ### Section 8.4: Lemma 15 Pruning Soundness and State-Space Bounds -/

/-- **Theorem 16 (Pruning soundness via Lemma 15)**: Every DP state `(P, α)` realized at bag `i`
by an edge deletion set `F` of size `≤ k` is automatically a pruned state (`IsPrunedBagState`). -/
theorem theorem16_pruning_sound {G : SimpleGraph V} {m : ℕ} {B : Fin m → Set V}
    (hB : IsCliquePathDecomposition G B) (k h : ℕ) (i : Fin m)
    {P : Finset (Finset V)} {α : Finset V → ℕ} {F : Finset (Sym2 V)}
    (hFcard : F.card ≤ k) (hR : RealizesBagState G B h i P α F) :
    IsPrunedBagState (bagFinset B i) k h P α := by
  classical
  have hBag := isBagState_of_realizes hR
  rcases hR with ⟨_, _, hPeq, hαeq, _⟩
  set H := (prefixGraph G B i).deleteEdges (F : Set (Sym2 V))
  set S := bagFinset B i
  refine ⟨hBag, ?_, ?_⟩
  · -- Large bag (`k + 1 < S.card`): clique `S` stays connected in `H`, so `P = {S}`
    intro hlarge
    have hK_clique : (prefixGraph G B i).IsClique (S : Set V) := by
      intro u hu v hv huv
      have huB : u ∈ B i := (Finset.mem_filter.mp hu).2
      have hvB : v ∈ B i := (Finset.mem_filter.mp hv).2
      exact ⟨hB.isClique i huB hvB huv,
        bagFinset_subset_prefixVertices B i hu, bagFinset_subset_prefixVertices B i hv⟩
    have hconn := split_clique_stays_connected (prefixGraph G B i) S k hK_clique hlarge F hFcard
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    rw [hPeq]
    ext q
    simp only [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨u, hu, rfl⟩
      ext w
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun hw ↦ ⟨hconn u hu w hw, hw⟩⟩
    · rintro rfl
      refine ⟨u₀, hu₀, ?_⟩
      ext w
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun hw ↦ ⟨hconn u₀ hu₀ w hw, hw⟩⟩
  · -- At most one block `p ∈ P` has `k + 1 < α p` (by Lemma 15)
    refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
    obtain ⟨hp₁P, hα₁⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨hp₂P, hα₂⟩ := Finset.mem_filter.mp hp₂
    rw [hPeq] at hp₁P hp₂P
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hp₁P
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hp₂P
    rw [hαeq u₁ hu₁] at hα₁
    rw [hαeq u₂ hu₂] at hα₂
    by_contra hne
    have hsep : ¬ H.Reachable u₁ u₂ := by
      intro hr
      apply hne
      ext w; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, hs⟩ ↦ ⟨hr.symm.trans h1, hs⟩, fun ⟨h2, hs⟩ ↦ ⟨hr.trans h2, hs⟩⟩
    exact lemma15_not_both_gt_k_add_one hB i F k hFcard
      (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2 hsep ⟨hα₁, hα₂⟩

omit [Fintype V] in
/-- **Theorem 16 (State-space bound for large bags `|S| > k + 1`)**:
The set of pruned states `(P, α)` at a bag `S` with `k + 1 < S.card` has cardinality at most `h`. -/
theorem theorem16_pruned_card_large_bag (S : Finset V) (k h : ℕ) (hlarge : k + 1 < S.card) :
    Nat.card {st : Finset (Finset V) × (Finset V → ℕ) // IsPrunedBagState S k h st.1 st.2} ≤ h := by
  classical
  let f : {st : Finset (Finset V) × (Finset V → ℕ) // IsPrunedBagState S k h st.1 st.2} → Fin h :=
    fun st ↦ ⟨st.1.2 S - 1, by
      have hP : st.1.1 = {S} := st.2.2.1 hlarge
      have hmem : S ∈ st.1.1 := hP ▸ Finset.mem_singleton_self S
      have hsz : S.card ≤ st.1.2 S ∧ st.1.2 S ≤ h := st.2.1.2.2.2.1 S hmem
      omega⟩
  have hf_inj : Function.Injective f := by
    intro ⟨⟨P₁, α₁⟩, h₁⟩ ⟨⟨P₂, α₂⟩, h₂⟩ heq
    have hP1 : P₁ = {S} := h₁.2.1 hlarge
    have hP2 : P₂ = {S} := h₂.2.1 hlarge
    have hval : α₁ S - 1 = α₂ S - 1 := congrArg Fin.val heq
    have h1_ge : 1 ≤ α₁ S := by
      have hle : S.card ≤ α₁ S := (h₁.1.2.2.2.1 S (hP1 ▸ Finset.mem_singleton_self S)).1; omega
    have h2_ge : 1 ≤ α₂ S := by
      have hle : S.card ≤ α₂ S := (h₂.1.2.2.2.1 S (hP2 ▸ Finset.mem_singleton_self S)).1; omega
    have hαS : α₁ S = α₂ S := by omega
    apply Subtype.ext
    apply Prod.ext (hP1.trans hP2.symm)
    funext q
    by_cases hq : q = S
    · subst hq; exact hαS
    · have hq1 : q ∉ P₁ := by rw [hP1]; simp [hq]
      have hq2 : q ∉ P₂ := by rw [hP2]; simp [hq]
      rw [h₁.1.2.2.2.2 q hq1, h₂.1.2.2.2.2 q hq2]
  have hfin :
      Finite {st : Finset (Finset V) × (Finset V → ℕ) // IsPrunedBagState S k h st.1 st.2} :=
    Finite.of_injective f hf_inj
  calc
    Nat.card {st : Finset (Finset V) × (Finset V → ℕ) // IsPrunedBagState S k h st.1 st.2}
      ≤ Nat.card (Fin h) := Nat.card_le_card_of_injective f hf_inj
    _ = h := Nat.card_fin h

omit [Fintype V] in
/-- **Theorem 16 (State-space bound for small bags `|S| ≤ k + 1`)**:
When `S.card ≤ k + 1` and `k + 1 < h`, the number of pruned states `(P, α)` at bag `S` is at most
`(k + 1) ^ (2 * k + 2) * h`. -/
theorem theorem16_pruned_card_small_bag (S : Finset V) (k h : ℕ)
    (hsmall : S.card ≤ k + 1) (hh : k + 1 < h) :
    Nat.card {st : Finset (Finset V) × (Finset V → ℕ) // IsPrunedBagState S k h st.1 st.2} ≤
      (k + 1) ^ (2 * k + 2) * h := by
  classical
  -- Step 1: Bound the number of valid partitions `P` of `S` by `(k + 1) ^ (k + 1)`.
  let ValidPart := {P : Finset (Finset V) //
    (∀ p ∈ P, p.Nonempty) ∧ (P : Set (Finset V)).PairwiseDisjoint id ∧ P.biUnion id = S}
  have hpart_card : Finite ValidPart ∧ Nat.card ValidPart ≤ (k + 1) ^ (k + 1) := by
    -- Assign each part `p ∈ P` the index of its canonical minimum element in `S` via
    -- `eS : S ≃ Fin S.card`.
    let eS : {u // u ∈ S} ≃ Fin S.card := Finset.equivFinOfCardEq rfl
    let canonColor : ValidPart → ({u // u ∈ S} → Fin (k + 1)) := fun ⟨P, _, _, hunion⟩ u ↦
      have hex : ∃ p ∈ P, u.1 ∈ p := Finset.mem_biUnion.mp (hunion.symm ▸ u.2)
      let p := hex.choose
      let hpS : p ⊆ S := hunion ▸ Finset.subset_biUnion_of_mem id hex.choose_spec.1
      let idxs : Finset (Fin S.card) := p.attach.image fun x ↦ eS ⟨x.1, hpS x.2⟩
      have hne_idx : idxs.Nonempty := ⟨eS u, Finset.mem_image.mpr
        ⟨⟨u.1, hex.choose_spec.2⟩, Finset.mem_attach _ _, rfl⟩⟩
      let m := idxs.min' hne_idx
      ⟨m.val, m.isLt.trans_le hsmall⟩
    have hcanon_inj : Function.Injective canonColor := by
      intro ⟨P₁, hne₁, hpd₁, hu₁⟩ ⟨P₂, hne₂, hpd₂, hu₂⟩ heq
      -- In `canonColor`, two elements of `S` get the same color iff they lie in the same part.
      have hsame_iff : ∀ (P : Finset (Finset V)) (hne : ∀ p ∈ P, p.Nonempty)
          (hpd : (P : Set (Finset V)).PairwiseDisjoint id) (hu : P.biUnion id = S)
          (u w : {x // x ∈ S}),
          canonColor ⟨P, hne, hpd, hu⟩ u = canonColor ⟨P, hne, hpd, hu⟩ w ↔
            ∃ p ∈ P, u.1 ∈ p ∧ w.1 ∈ p := by
        intro P hne hpd hu u w
        have huniq : ∀ p₁ ∈ P, ∀ p₂ ∈ P, ∀ x, x ∈ p₁ → x ∈ p₂ → p₁ = p₂ :=
          fun p₁ h1 p₂ h2 x hx1 hx2 ↦ by
            by_contra hne'; exact Finset.disjoint_left.mp (hpd h1 h2 hne') hx1 hx2
        have hcol_eq : ∀ (x : {x // x ∈ S}) (p : Finset V) (hp : p ∈ P), x.1 ∈ p →
            ∃ hne_i : (p.attach.image fun z ↦
              eS ⟨z.1, hu ▸ Finset.subset_biUnion_of_mem id hp z.2⟩).Nonempty,
              (canonColor ⟨P, hne, hpd, hu⟩ x).val =
                ((p.attach.image fun z ↦
                  eS ⟨z.1, hu ▸ Finset.subset_biUnion_of_mem id hp z.2⟩).min' hne_i).val := by
          intro x p hp hxp
          dsimp only [canonColor]
          have hex : ∃ q ∈ P, x.1 ∈ q := Finset.mem_biUnion.mp (hu.symm ▸ x.2)
          have hq_spec := hex.choose_spec
          have hpq : hex.choose = p := huniq _ hq_spec.1 p hp x.1 hq_spec.2 hxp
          have hmin_congr : ∀ {A B : Finset (Fin S.card)} (hA : A.Nonempty) (hB : B.Nonempty),
              A = B → A.min' hA = B.min' hB := by
            rintro A _ hA hB rfl; rfl
          refine ⟨⟨eS x, Finset.mem_image.mpr ⟨⟨x.1, hxp⟩, Finset.mem_attach _ _, rfl⟩⟩, ?_⟩
          apply congrArg Fin.val
          apply hmin_congr
          ext idx
          simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          constructor
          · rintro ⟨z, hz, rfl⟩; exact ⟨z, hpq ▸ hz, rfl⟩
          · rintro ⟨z, hz, rfl⟩; exact ⟨z, hpq.symm ▸ hz, rfl⟩
        constructor
        · intro hc
          have hu_bi : u.1 ∈ P.biUnion id := by rw [hu]; exact u.2
          have hw_bi : w.1 ∈ P.biUnion id := by rw [hu]; exact w.2
          obtain ⟨p₁, hp₁, hu₁p⟩ := Finset.mem_biUnion.mp hu_bi
          obtain ⟨p₂, hp₂, hw₂p⟩ := Finset.mem_biUnion.mp hw_bi
          obtain ⟨hne1, hval1⟩ := hcol_eq u p₁ hp₁ hu₁p
          obtain ⟨hne2, hval2⟩ := hcol_eq w p₂ hp₂ hw₂p
          have hmin_eq :
              (p₁.attach.image fun z ↦
                eS ⟨z.1, hu ▸ Finset.subset_biUnion_of_mem id hp₁ z.2⟩).min' hne1 =
              (p₂.attach.image fun z ↦
                eS ⟨z.1, hu ▸ Finset.subset_biUnion_of_mem id hp₂ z.2⟩).min' hne2 :=
            Fin.ext (hval1.symm.trans ((congrArg Fin.val hc).trans hval2))
          have hmem1 := Finset.min'_mem _ hne1
          have hmem2 := Finset.min'_mem _ hne2
          obtain ⟨z₁, _, hz₁⟩ := Finset.mem_image.mp hmem1
          obtain ⟨z₂, _, hz₂⟩ := Finset.mem_image.mp hmem2
          have hz_eq : z₁.1 = z₂.1 :=
            congrArg Subtype.val (eS.injective (hz₁.trans (hmin_eq.trans hz₂.symm)))
          have hp_eq : p₁ = p₂ := huniq p₁ hp₁ p₂ hp₂ z₁.1 z₁.2 (hz_eq ▸ z₂.2)
          exact ⟨p₁, hp₁, hu₁p, hp_eq ▸ hw₂p⟩
        · rintro ⟨p, hp, hup, hwp⟩
          obtain ⟨hne1, hval1⟩ := hcol_eq u p hp hup
          obtain ⟨hne2, hval2⟩ := hcol_eq w p hp hwp
          exact Fin.ext (hval1.trans hval2.symm)
      apply Subtype.ext
      ext p
      constructor
      · intro hp1
        obtain ⟨u, hup⟩ := hne₁ p hp1
        have huS : u ∈ S := hu₁ ▸ Finset.mem_biUnion.mpr ⟨p, hp1, hup⟩
        obtain ⟨q, hq2, huq⟩ := Finset.mem_biUnion.mp (hu₂.symm ▸ huS)
        suffices p = q by rwa [this]
        ext w
        constructor
        · intro hwp
          have hwS : w ∈ S := hu₁ ▸ Finset.mem_biUnion.mpr ⟨p, hp1, hwp⟩
          have hc : canonColor ⟨P₁, hne₁, hpd₁, hu₁⟩ ⟨u, huS⟩ =
              canonColor ⟨P₁, hne₁, hpd₁, hu₁⟩ ⟨w, hwS⟩ :=
            (hsame_iff P₁ hne₁ hpd₁ hu₁ ⟨u, huS⟩ ⟨w, hwS⟩).mpr ⟨p, hp1, hup, hwp⟩
          rw [heq] at hc
          obtain ⟨q', hq'2, huq', hwq'⟩ := (hsame_iff P₂ hne₂ hpd₂ hu₂ ⟨u, huS⟩ ⟨w, hwS⟩).mp hc
          have hqq' : q = q' := by
            by_contra hne'; exact Finset.disjoint_left.mp (hpd₂ hq2 hq'2 hne') huq huq'
          rwa [hqq']
        · intro hwq
          have hwS : w ∈ S := hu₂ ▸ Finset.mem_biUnion.mpr ⟨q, hq2, hwq⟩
          have hc : canonColor ⟨P₂, hne₂, hpd₂, hu₂⟩ ⟨u, huS⟩ =
              canonColor ⟨P₂, hne₂, hpd₂, hu₂⟩ ⟨w, hwS⟩ :=
            (hsame_iff P₂ hne₂ hpd₂ hu₂ ⟨u, huS⟩ ⟨w, hwS⟩).mpr ⟨q, hq2, huq, hwq⟩
          rw [← heq] at hc
          obtain ⟨p', hp'1, hup', hwp'⟩ := (hsame_iff P₁ hne₁ hpd₁ hu₁ ⟨u, huS⟩ ⟨w, hwS⟩).mp hc
          have hpp' : p = p' := by
            by_contra hne'; exact Finset.disjoint_left.mp (hpd₁ hp1 hp'1 hne') hup hup'
          rwa [hpp']
      · intro hp2
        obtain ⟨u, hup⟩ := hne₂ p hp2
        have huS : u ∈ S := hu₂ ▸ Finset.mem_biUnion.mpr ⟨p, hp2, hup⟩
        obtain ⟨q, hq1, huq⟩ := Finset.mem_biUnion.mp (hu₁.symm ▸ huS)
        suffices p = q by rwa [this]
        ext w
        constructor
        · intro hwp
          have hwS : w ∈ S := hu₂ ▸ Finset.mem_biUnion.mpr ⟨p, hp2, hwp⟩
          have hc : canonColor ⟨P₂, hne₂, hpd₂, hu₂⟩ ⟨u, huS⟩ =
              canonColor ⟨P₂, hne₂, hpd₂, hu₂⟩ ⟨w, hwS⟩ :=
            (hsame_iff P₂ hne₂ hpd₂ hu₂ ⟨u, huS⟩ ⟨w, hwS⟩).mpr ⟨p, hp2, hup, hwp⟩
          rw [← heq] at hc
          obtain ⟨q', hq'1, huq', hwq'⟩ := (hsame_iff P₁ hne₁ hpd₁ hu₁ ⟨u, huS⟩ ⟨w, hwS⟩).mp hc
          have hqq' : q = q' := by
            by_contra hne'; exact Finset.disjoint_left.mp (hpd₁ hq1 hq'1 hne') huq huq'
          rwa [hqq']
        · intro hwq
          have hwS : w ∈ S := hu₁ ▸ Finset.mem_biUnion.mpr ⟨q, hq1, hwq⟩
          have hc : canonColor ⟨P₁, hne₁, hpd₁, hu₁⟩ ⟨u, huS⟩ =
              canonColor ⟨P₁, hne₁, hpd₁, hu₁⟩ ⟨w, hwS⟩ :=
            (hsame_iff P₁ hne₁ hpd₁ hu₁ ⟨u, huS⟩ ⟨w, hwS⟩).mpr ⟨q, hq1, huq, hwq⟩
          rw [heq] at hc
          obtain ⟨p', hp'2, hup', hwp'⟩ := (hsame_iff P₂ hne₂ hpd₂ hu₂ ⟨u, huS⟩ ⟨w, hwS⟩).mp hc
          have hpp' : p = p' := by
            by_contra hne'; exact Finset.disjoint_left.mp (hpd₂ hp2 hp'2 hne') hup hup'
          rwa [hpp']
    refine ⟨Finite.of_injective canonColor hcanon_inj, ?_⟩
    calc
      Nat.card ValidPart ≤ Nat.card ({u // u ∈ S} → Fin (k + 1)) :=
        Nat.card_le_card_of_injective canonColor hcanon_inj
      _ = (k + 1) ^ S.card := by
          rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      _ ≤ (k + 1) ^ (k + 1) := Nat.pow_le_pow_right (by omega) hsmall
  -- Step 2: For each fixed `P : ValidPart`, bound the number of pruned `α` functions by
  -- `(k + 1) ^ (k + 1) * h`.
  let AlphaFor (P : ValidPart) :=
    {α : Finset V → ℕ // IsPrunedBagState S k h P.1 α}
  have halpha_all : ∀ P : ValidPart,
      Finite (AlphaFor P) ∧ Nat.card (AlphaFor P) ≤ (k + 1) ^ (k + 1) * h := by
    intro ⟨P, hne, hpd, hunion⟩
    have hP_le : P.card ≤ k + 1 := by
      have h1 : P.card ≤ S.card := by
        rw [← hunion, Finset.card_biUnion hpd]
        calc
          P.card = ∑ _p ∈ P, 1 := by simp
          _ ≤ ∑ p ∈ P, p.card := Finset.sum_le_sum fun p hp ↦ Finset.card_pos.mpr (hne p hp)
      exact h1.trans hsmall
    let BigCode := Σ p : {q // q ∈ P},
      Fin (h - (k + 1)) × ({q : {q // q ∈ P} // q ≠ p} → Fin (k + 1))
    let SmallCode := {q // q ∈ P} → Fin (k + 1)
    let enc : AlphaFor ⟨P, hne, hpd, hunion⟩ → SmallCode ⊕ BigCode := fun ⟨α, hα⟩ ↦
      if hbig : (P.filter fun p ↦ k + 1 < α p).Nonempty then
        let p0 := hbig.choose
        have hp0 : p0 ∈ P.filter fun p ↦ k + 1 < α p := hbig.choose_spec
        have hp0P : p0 ∈ P := (Finset.mem_filter.mp hp0).1
        have hp0gt : k + 1 < α p0 := (Finset.mem_filter.mp hp0).2
        have hp0le : α p0 ≤ h := (hα.1.2.2.2.1 p0 hp0P).2
        Sum.inr ⟨⟨p0, hp0P⟩, ⟨α p0 - (k + 2), by omega⟩, fun ⟨q, hqne⟩ ↦
          ⟨α q.1 - 1, by
            have hq1 : 1 ≤ α q.1 := by
              have := (hα.1.2.2.2.1 q.1 q.2).1
              have := Finset.card_pos.mpr (hne q.1 q.2); omega
            have hqle : α q.1 ≤ k + 1 := by
              by_contra hgt; push Not at hgt
              have hqmem : q.1 ∈ P.filter fun p ↦ k + 1 < α p :=
                Finset.mem_filter.mpr ⟨q.2, hgt⟩
              have heq := Finset.card_le_one.mp hα.2.2 q.1 hqmem p0 hp0
              exact hqne (Subtype.ext heq)
            omega⟩⟩
      else
        Sum.inl fun q ↦ ⟨α q.1 - 1, by
          have hq1 : 1 ≤ α q.1 := by
            have := (hα.1.2.2.2.1 q.1 q.2).1
            have := Finset.card_pos.mpr (hne q.1 q.2); omega
          have hqle : α q.1 ≤ k + 1 := by
            by_contra hgt; push Not at hgt
            exact hbig ⟨q.1, Finset.mem_filter.mpr ⟨q.2, hgt⟩⟩
          omega⟩
    have henc_inj : Function.Injective enc := by
      intro ⟨α₁, h₁⟩ ⟨α₂, h₂⟩ heq
      dsimp only [enc] at heq
      by_cases hb1 : (P.filter fun p ↦ k + 1 < α₁ p).Nonempty
      · by_cases hb2 : (P.filter fun p ↦ k + 1 < α₂ p).Nonempty
        · simp only [hb1, hb2, ↓reduceDIte] at heq
          have hsigma_eq : ∀ {a b : {q // q ∈ P}}
              {x : Fin (h - (k + 1)) × ({q : {q // q ∈ P} // q ≠ a} → Fin (k + 1))}
              {y : Fin (h - (k + 1)) × ({q : {q // q ∈ P} // q ≠ b} → Fin (k + 1))},
              (⟨a, x⟩ : BigCode) = ⟨b, y⟩ →
              a = b ∧ x.1 = y.1 ∧
                ∀ (q : {q // q ∈ P}) (ha : q ≠ a) (hb : q ≠ b), x.2 ⟨q, ha⟩ = y.2 ⟨q, hb⟩ := by
            rintro a _ x y hsig
            obtain ⟨rfl, hr⟩ := Sigma.mk.inj hsig
            cases eq_of_heq hr
            exact ⟨rfl, rfl, fun _ _ _ ↦ rfl⟩
          obtain ⟨hp_eq, hfst_eq, hsnd_eq⟩ := hsigma_eq (Sum.inr.inj heq)
          have hp_val : hb1.choose = hb2.choose := congrArg Subtype.val hp_eq
          apply Subtype.ext
          funext q
          change α₁ q = α₂ q
          by_cases hqP : q ∈ P
          · by_cases hq0 : q = hb1.choose
            · subst hq0
              have h1_gt := (Finset.mem_filter.mp hb1.choose_spec).2
              have h2_gt := (Finset.mem_filter.mp hb2.choose_spec).2
              have hval := congrArg Fin.val hfst_eq
              dsimp only at hval
              rw [← hp_val] at hval h2_gt
              omega
            · have h1_ge : 1 ≤ α₁ q := by
                have := (h₁.1.2.2.2.1 q hqP).1; have := Finset.card_pos.mpr (hne q hqP); omega
              have h2_ge : 1 ≤ α₂ q := by
                have := (h₂.1.2.2.2.1 q hqP).1; have := Finset.card_pos.mpr (hne q hqP); omega
              have hq_ne1 : (⟨q, hqP⟩ : {q // q ∈ P}) ≠
                  ⟨hb1.choose, (Finset.mem_filter.mp hb1.choose_spec).1⟩ :=
                fun h ↦ hq0 (congrArg Subtype.val h)
              have hq_ne2 : (⟨q, hqP⟩ : {q // q ∈ P}) ≠
                  ⟨hb2.choose, (Finset.mem_filter.mp hb2.choose_spec).1⟩ :=
                fun h ↦ hq0 ((congrArg Subtype.val h).trans hp_val.symm)
              have hfun := congrArg Fin.val (hsnd_eq ⟨q, hqP⟩ hq_ne1 hq_ne2)
              dsimp only at hfun
              omega
          · rw [h₁.1.2.2.2.2 q hqP, h₂.1.2.2.2.2 q hqP]
        · simp only [hb1, hb2, ↓reduceDIte] at heq
          simp at heq
      · by_cases hb2 : (P.filter fun p ↦ k + 1 < α₂ p).Nonempty
        · simp only [hb1, hb2, ↓reduceDIte] at heq
          simp at heq
        · simp only [hb1, hb2, ↓reduceDIte] at heq
          have hf := Sum.inl.inj heq
          apply Subtype.ext
          funext q
          change α₁ q = α₂ q
          by_cases hqP : q ∈ P
          · have hval : α₁ q - 1 = α₂ q - 1 := congrArg (fun g ↦ (g ⟨q, hqP⟩).val) hf
            have h1_ge : 1 ≤ α₁ q := by
              have := (h₁.1.2.2.2.1 q hqP).1; have := Finset.card_pos.mpr (hne q hqP); omega
            have h2_ge : 1 ≤ α₂ q := by
              have := (h₂.1.2.2.2.1 q hqP).1; have := Finset.card_pos.mpr (hne q hqP); omega
            omega
          · rw [h₁.1.2.2.2.2 q hqP, h₂.1.2.2.2.2 q hqP]
    have hBigCard : Fintype.card BigCode = P.card * ((h - (k + 1)) * (k + 1) ^ (P.card - 1)) := by
      dsimp only [BigCode]
      rw [Fintype.card_sigma]
      trans ∑ _p : {q // q ∈ P}, (h - (k + 1)) * (k + 1) ^ (P.card - 1)
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin]
        have hsub_card : Fintype.card {q : {q // q ∈ P} // q ≠ p} = P.card - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_coe]
        rw [hsub_card]
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
    have hSmallCard : Fintype.card SmallCode = (k + 1) ^ P.card := by
      dsimp only [SmallCode]
      rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    have hfinA : Finite (AlphaFor ⟨P, hne, hpd, hunion⟩) := Finite.of_injective enc henc_inj
    refine ⟨hfinA, ?_⟩
    have hle_sum : Nat.card (AlphaFor ⟨P, hne, hpd, hunion⟩) ≤
        (k + 1) ^ P.card + P.card * ((h - (k + 1)) * (k + 1) ^ (P.card - 1)) := by
      calc
        Nat.card (AlphaFor ⟨P, hne, hpd, hunion⟩) ≤ Nat.card (SmallCode ⊕ BigCode) :=
          Nat.card_le_card_of_injective enc henc_inj
        _ = Fintype.card SmallCode + Fintype.card BigCode := by
            rw [Nat.card_eq_fintype_card, Fintype.card_sum]
        _ = _ := by rw [hSmallCard, hBigCard]
    refine hle_sum.trans ?_
    cases hPc : P.card with
    | zero =>
      simp only [pow_zero, zero_mul, add_zero]
      have h1 : 1 ≤ (k + 1) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 ≤ h := by omega
      nlinarith
    | succ r =>
      have hr_le : r + 1 ≤ k + 1 := hPc ▸ hP_le
      have hsub1 : (r + 1) - 1 = r := by omega
      rw [hsub1, pow_succ]
      have hfact : (k + 1) ^ r * (k + 1) + (r + 1) * ((h - (k + 1)) * (k + 1) ^ r) =
          (k + 1) ^ r * ((k + 1) + (r + 1) * (h - (k + 1))) := by ring
      rw [hfact]
      have hinner : (k + 1) + (r + 1) * (h - (k + 1)) ≤ (k + 1) * h := by
        have hmul : (r + 1) * (h - (k + 1)) + (r + 1) * (k + 1) = (r + 1) * h := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        have hle1 : (r + 1) * h ≤ (k + 1) * h := Nat.mul_le_mul_right h hr_le
        have hle2 : k + 1 ≤ (r + 1) * (k + 1) := Nat.le_mul_of_pos_left (k + 1) (by omega)
        omega
      calc
        (k + 1) ^ r * ((k + 1) + (r + 1) * (h - (k + 1)))
          ≤ (k + 1) ^ r * ((k + 1) * h) := Nat.mul_le_mul_left _ hinner
        _ = (k + 1) ^ (r + 1) * h := by rw [pow_succ]; ring
        _ ≤ (k + 1) ^ (k + 1) * h :=
            Nat.mul_le_mul_right h (Nat.pow_le_pow_right (by omega) hr_le)
  -- Step 3: Combine via the sigma equivalence `st ↦ ⟨P, α⟩`.
  let proj : {st : Finset (Finset V) × (Finset V → ℕ) // IsPrunedBagState S k h st.1 st.2} →
      Σ P : ValidPart, AlphaFor P :=
    fun ⟨⟨P, α⟩, hst⟩ ↦ ⟨⟨P, hst.1.1, hst.1.2.1, hst.1.2.2.1⟩, ⟨α, hst⟩⟩
  have hproj_inj : Function.Injective proj := by
    intro ⟨⟨P₁, α₁⟩, h₁⟩ ⟨⟨P₂, α₂⟩, h₂⟩ heq
    obtain ⟨hP, hα⟩ := Sigma.mk.inj heq
    have hPeq : P₁ = P₂ := congrArg Subtype.val hP
    subst hPeq
    have hαeq : α₁ = α₂ := congrArg Subtype.val (eq_of_heq hα)
    subst hαeq
    rfl
  let _ : Fintype ValidPart := @Fintype.ofFinite ValidPart hpart_card.1
  let _ : ∀ P : ValidPart, Fintype (AlphaFor P) := fun P ↦ @Fintype.ofFinite _ (halpha_all P).1
  let _ : Fintype (Σ P : ValidPart, AlphaFor P) := Sigma.instFintype
  calc
    Nat.card {st : Finset (Finset V) × (Finset V → ℕ) // IsPrunedBagState S k h st.1 st.2}
      ≤ Nat.card (Σ P : ValidPart, AlphaFor P) := Nat.card_le_card_of_injective proj hproj_inj
    _ = ∑ P : ValidPart, Nat.card (AlphaFor P) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
        refine Finset.sum_congr rfl fun P _ ↦ (Nat.card_eq_fintype_card).symm
    _ ≤ ∑ _P : ValidPart, (k + 1) ^ (k + 1) * h :=
        Finset.sum_le_sum fun P _ ↦ (halpha_all P).2
    _ = Nat.card ValidPart * ((k + 1) ^ (k + 1) * h) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ (k + 1) ^ (k + 1) * ((k + 1) ^ (k + 1) * h) := Nat.mul_le_mul_right _ hpart_card.2
    _ = (k + 1) ^ (2 * k + 2) * h := by
        rw [← mul_assoc, ← pow_add]
        congr 2; omega

end IntervalDP

end Papers.arxiv_2602_00644
