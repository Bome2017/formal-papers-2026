module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang-Chao Wan, Yi Wang, "Perturbation of
   the largest matching root of hypergraphs", arXiv:2605.14882,
   https://arxiv.org/abs/2605.14882. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14882.CactusStructural
public import Papers.arxiv_2605_14882.SmallCacti

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card.Arithmetic
import Papers.arxiv_2605_14882.GraphPowerCycles

/-!
# Extremal Linear `k`-Cactus Theorems and Main Characterization

Formalization of Theorems 4.6, 4.9, and 1.1 of `arXiv:2605.14882v1` under standard Lean axioms:

- **Theorem 4.6 (`\label{MainresutCactus222}`, lines 1592–1599)**: unique maximization of the
  largest matching root on `LCa_2(m, t)` (`4 ≤ m`, `0 ≤ t`) by `extLinearCactus 2 m t`
  (`isMaxLinearKCactus_two_iso_extLinearCactus`,
  `largestMatchingRoot_le_extLinearCactus_two_of_four_le`,
  `largestMatchingRoot_eq_extLinearCactus_two_iff_of_four_le`).
- **Theorem 4.9 (`\label{MainresutCactus333}`, lines 1654–1689)**: unique maximization of the
  largest matching root on `LCa_k(m, t)` (`2 ≤ k`, `4 ≤ m`, `0 ≤ t`) by `extLinearCactus k m t`
  (`isMaxLinearKCactus_iso_extLinearCactus`,
  `largestMatchingRoot_le_extLinearCactus_of_four_le`,
  `largestMatchingRoot_eq_extLinearCactus_iff_of_four_le`).
- **Theorem 1.1 (`\label{MainresutCactus}`, lines 492–508 & 1695–1714)**: complete extremal
  characterization across all `m ≥ 1`, `t ≥ 0` for `Ca_k(m, t)` (`3 ≤ k`, parts (a)–(b)) and
  `LCa_k(m, t)` (`2 ≤ k`, part (c)): `largestMatchingRoot_le_extCactus`,
  `largestMatchingRoot_eq_extCactus_iff`, `isMaxKCactus_iff_iso_extCactus`,
  `largestMatchingRoot_le_extCactus_three_one`,
  `largestMatchingRoot_eq_extCactus_three_one_iff`, `isMaxKCactus_three_one_iff`,
  `isMaxKCactus_extCactus_three_one`, `isMaxKCactus_extLinearCactus_three_one`,
  `largestMatchingRoot_le_extLinearCactus`, `largestMatchingRoot_eq_extLinearCactus_iff`, and
  `isMaxLinearKCactus_iff_iso_extLinearCactus`.

## Source correspondence

- `arXiv:2605.14882v1`, Theorem 1.1 (`\label{MainresutCactus}`, lines 492–508, proof lines
  1695–1714), Theorem 4.6 (`\label{MainresutCactus222}`, lines 1592–1599), and Theorem 4.9
  (`\label{MainresutCactus333}`, lines 1654–1689).
-/

public section

open scoped Finset
open Hypergraph

namespace Papers.arxiv_2605_14882

section SharedHelpers

variable {V : Type*}

private lemma split_walk_at_edge {G : Hypergraph V} :
    ∀ {a b : V} (w : G.Walk a b) {e : Set V}, e ∈ w.edges →
      ∃ (x y : V) (he : e ∈ E(G)) (hx : x ∈ e) (hy : y ∈ e) (hxy : x ≠ y)
        (q₁ : G.Walk a x) (q₂ : G.Walk y b),
        w = q₁.append (.cons e he hx hy hxy q₂) ∧ e ∉ q₁.edges
  | _, _, .nil _, _, he => by simp at he
  | a, _, @Walk.cons _ _ _ c _ f hf ha hc hac r, e, he => by
    by_cases hfe : f = e
    · subst hfe
      exact ⟨a, c, hf, ha, hc, hac, .nil (G.mem_vertexSet_of_mem_edgeSet hf ha), r, rfl, by simp⟩
    · obtain ⟨x, y, heG, hx, hy, hxy, q₁, q₂, hr_eq, hnot⟩ :=
        split_walk_at_edge r ((List.mem_cons.mp he).resolve_left fun h ↦ hfe h.symm)
      exact ⟨x, y, heG, hx, hy, hxy, .cons f hf ha hc hac q₁, q₂, hr_eq ▸ rfl,
        by simp [Ne.symm hfe, hnot]⟩

private lemma walk_exists_last_edge {H : Hypergraph V} :
    ∀ {a b : V} (q : H.Walk a b), 1 ≤ q.length → ∃ f ∈ q.edges, b ∈ f
  | _, _, .nil _, h => by simp at h
  | _, _, .cons e _ _ hb _ (.nil _), _ => ⟨e, by simp, hb⟩
  | _, _, .cons _ _ _ _ _ (.cons f hf ha hb hab r), _ =>
    let ⟨g, hg, hbg⟩ := walk_exists_last_edge (.cons f hf ha hb hab r) (by simp)
    ⟨g, List.mem_cons_of_mem _ hg, hbg⟩

private lemma unique_cycle_of_cycleCount_eq_one {H : Hypergraph V} (hV : V(H).Finite)
    (hcyc : cycleCount H = 1) : ∃ C₀ : BergeCycle H, ∀ C : BergeCycle H, C = C₀ := by
  obtain ⟨C₀⟩ := (cycleCount_pos_iff_nonempty hV).mp (by omega)
  let _ : Finite (BergeCycle H) := BergeCycle.finite hV
  have hsub : Subsingleton (BergeCycle H) :=
    (Nat.card_eq_one_iff_unique.mp (cycleCount_def H ▸ hcyc)).1
  exact ⟨C₀, fun C ↦ Subsingleton.elim C C₀⟩

private lemma cycle_union_ncard_eq {k t len : ℕ} {H : Hypergraph V} (hK : IsKCactus k H)
    (hcyc : cycleCount H = t) (hlen : ∀ C : BergeCycle H, C.length = len) :
    (⋃ C : BergeCycle H, C.edgeSet).ncard = len * t := by
  classical
  have hEfin := H.finite_edgeSet_of_finite_vertexSet hK.finite_vertexSet
  let _ : Finite (BergeCycle H) := BergeCycle.finite hK.finite_vertexSet
  let _ : Fintype (BergeCycle H) := Fintype.ofFinite _
  let ECyc : Set (Set V) := ⋃ C : BergeCycle H, C.edgeSet
  let ef : BergeCycle H → Finset (Set V) := fun C ↦ C.finite_edgeSet.toFinset
  have hfin_ECyc : ECyc.Finite := hEfin.subset (Set.iUnion_subset fun C ↦ C.edgeSet_subset)
  have hdisj : ((Finset.univ : Finset (BergeCycle H)) : Set (BergeCycle H)).PairwiseDisjoint ef :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      Set.disjoint_left.mp (hK.disjoint_edgeSet_of_ne hne)
        ((Set.Finite.mem_toFinset _).mp h₁) ((Set.Finite.mem_toFinset _).mp h₂)
  have hbij : hfin_ECyc.toFinset = Finset.univ.biUnion ef := Finset.ext fun e ↦ by
    simp [ECyc, ef, Set.Finite.mem_toFinset]
  rw [Set.ncard_eq_toFinset_card ECyc hfin_ECyc, hbij, Finset.card_biUnion hdisj]
  have hconst : ∀ C : BergeCycle H, (ef C).card = len := fun C ↦ by
    rw [← Set.ncard_eq_toFinset_card _ C.finite_edgeSet, ← BergeCycle.length_def, hlen C]
  simp only [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    ← cycleCount_def, hcyc, mul_comm]

private lemma not_isPendantEdge_of_mem_cycle_two {H : Hypergraph V} (hK : IsKCactus 2 H)
    {C : BergeCycle H} {e : Set V} (heC : e ∈ C.edgeSet) : ¬ IsPendantEdge 2 H e := fun hpe ↦ by
  have hdeg1 : {v ∈ e | H.degree v = 1} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun v ⟨hve, hd⟩ ↦ by
      rcases C.exists_eq_ofWalk with ⟨_, w, hw, rfl⟩
      rw [BergeCycle.edgeSet_ofWalk] at heC
      obtain ⟨x, hxw, y, hyw, hxy, hxe, hye⟩ := w.exists_mem_vertices_of_mem_edges heC
      have hpair :=
        eq_pair_of_isUniform_two hK.isUniform (w.mem_edgeSet_of_mem_edges heC) hxe hye hxy
      have hvw : v ∈ w.vertices := by
        rw [hpair, Set.mem_insert_iff, Set.mem_singleton_iff] at hve
        exact hve.elim (· ▸ hxw) (· ▸ hyw)
      have hge2 := two_le_degree_of_mem_isCycle_vertices hK.finite_vertexSet hw hvw
      omega
  have hp := (isPendantEdge_iff.mp hpe).2
  rw [hdeg1, Set.ncard_empty] at hp; omega

private lemma cycle_adj_reflTransGen_of_isMaxLinearKCactus_two {m t : ℕ} (hm : 4 ≤ m) (ht : 1 ≤ t)
    {H : Hypergraph V} (hmax : IsMaxLinearKCactus 2 m t H) (C₁ C₂ : BergeCycle H) :
    Relation.ReflTransGen
      (fun A B : BergeCycle H ↦ A ≠ B ∧ (A.vertexSet ∩ B.vertexSet).Nonempty) C₁ C₂ := by
  obtain ⟨hL, _, _, _⟩ := isMaxLinearKCactus_iff.mp hmax
  let AdjCyc : BergeCycle H → BergeCycle H → Prop :=
    fun A B ↦ A ≠ B ∧ (A.vertexSet ∩ B.vertexSet).Nonempty
  have hstep : ∀ {a b : V} (p : H.Walk a b), (∀ e ∈ p.edges, EdgeInCycle H e) →
      ∀ A B : BergeCycle H, a ∈ A.vertexSet → b ∈ B.vertexSet →
        Relation.ReflTransGen AdjCyc A B := by
    intro a b p; induction p with
    | nil _ =>
      intro _ A B haA haB
      by_cases hAB : A = B
      · exact hAB ▸ Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨hAB, _, haA, haB⟩
    | @cons x y b e _ hx hy _ q ih =>
      intro hall A B hxA hbB
      obtain ⟨C, heC⟩ := edgeInCycle_iff.mp (hall e (.head _))
      have hxC : x ∈ C.vertexSet := Set.mem_sUnion_of_mem hx heC
      have hyC : y ∈ C.vertexSet := Set.mem_sUnion_of_mem hy heC
      have hAC : Relation.ReflTransGen AdjCyc A C := by
        by_cases h : A = C
        · exact h ▸ Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single ⟨h, x, hxA, hxC⟩
      exact hAC.trans (ih (fun f hf ↦ hall f (.tail _ hf)) C B hyC hbB)
  obtain ⟨a, _, _, hinc₁, _, _⟩ := C₁.exists_inc_edge_pair
  obtain ⟨b, _, _, hinc₂, _, _⟩ := C₂.exists_inc_edge_pair
  have haC₁ : a ∈ C₁.vertexSet := C₁.traceVerts_subset_vertexSet (C₁.mem_of_mem_inc hinc₁).2.1
  have hbC₂ : b ∈ C₂.vertexSet := C₂.traceVerts_subset_vertexSet (C₂.mem_of_mem_inc hinc₂).2.1
  obtain ⟨p, hp⟩ := (H.isConnected_iff_exists_isPath.mp hL.isKCactus.isConnected).2
    (C₁.vertexSet_subset haC₁) (C₂.vertexSet_subset hbC₂)
  refine hstep p (fun e hep ↦ by_contra fun hnc ↦ ?_) C₁ C₂ haC₁ hbC₂
  obtain ⟨_, w, _, hx_deg1, _⟩ :=
    isMaxLinearKCactus_pendantEdge_in_cycle_traceVert le_rfl (by omega) ht hmax
      (p.mem_edgeSet_of_mem_edges hep) hnc
  obtain ⟨x, y, _, hx, hy, hxy, q₁, q₂, hp_eq, he_not_q₁⟩ := split_walk_at_edge p hep
  have h_two_inc : ∀ {z : V} {e₁ e₂ : Set V},
      e₁ ∈ H.incEdges z → e₂ ∈ H.incEdges z → e₁ ≠ e₂ → H.degree z = 1 → False := by
    intro z e₁ e₂ h₁ h₂ hne hdz
    have hle := Set.ncard_le_ncard
      (fun g (hg : g ∈ ({e₁, e₂} : Set (Set V))) ↦ hg.elim (· ▸ h₁) (· ▸ h₂))
      (H.finite_incEdges hL.isKCactus.finite_vertexSet z)
    rw [Set.ncard_pair hne, ← degree_def, hdz] at hle; omega
  have hdeg_end : ∀ {z : V} {D : BergeCycle H},
      z ∈ D.vertexSet → H.degree z = 1 → e ∈ H.incEdges z → False := fun {z D} hzD hdz hze ↦ by
    obtain ⟨ec, hecD, hzec⟩ := BergeCycle.mem_vertexSet_iff.mp hzD
    exact h_two_inc ⟨D.edgeSet_subset hecD, hzec⟩ hze
      (fun h ↦ hnc (edgeInCycle_iff.mpr ⟨D, h ▸ hecD⟩)) hdz
  by_cases hxw : x = w
  · have hdy := hx_deg1 y hy (fun h ↦ hxy (hxw.trans h.symm))
    cases hq₂ : q₂ with
    | nil _ => exact hdeg_end hbC₂ hdy ⟨p.mem_edgeSet_of_mem_edges hep, hy⟩
    | cons f hf hy' _ _ r =>
      have hed := hp.2
      rw [hp_eq, Walk.edges_append, Walk.edges_cons, hq₂, Walk.edges_cons,
        List.nodup_append, List.nodup_cons] at hed
      exact h_two_inc ⟨p.mem_edgeSet_of_mem_edges hep, hy⟩ ⟨hf, hy'⟩
        (fun h ↦ hed.2.1.1 (by simp [h])) hdy
  · have hdx := hx_deg1 x hx hxw
    rcases Nat.eq_zero_or_pos q₁.length with hq0 | hqpos
    · cases q₁ with
      | nil _ => exact hdeg_end haC₁ hdx ⟨p.mem_edgeSet_of_mem_edges hep, hx⟩
      | cons _ _ _ _ _ _ => simp at hq0
    · obtain ⟨f, hfq₁, hxf⟩ := walk_exists_last_edge q₁ hqpos
      exact h_two_inc ⟨p.mem_edgeSet_of_mem_edges hep, hx⟩
        ⟨q₁.mem_edgeSet_of_mem_edges hfq₁, hxf⟩ (fun h ↦ he_not_q₁ (h ▸ hfq₁)) hdx

end SharedHelpers

/-! ### Section 1: Unique Extremal Linear `2`-Cactus in `LCa_2(m, t)` (`m ≥ 4`) -/

section ExtremalLinearTwoCactus

variable {V : Type*}

/-- Every maximizing linear `2`-cactus in `LCa_2(m, t)` (`4 ≤ m`, `0 ≤ t`) is isomorphic to
`extLinearCactus 2 m t`. -/
theorem isMaxLinearKCactus_two_iso_extLinearCactus {m t : ℕ} (hm : 4 ≤ m) {H : Hypergraph V}
    (hmax : IsMaxLinearKCactus 2 m t H) : Nonempty (H.Iso (extLinearCactus 2 m t)) := by
  classical
  obtain ⟨hL, hsz, hcyc, _⟩ := isMaxLinearKCactus_iff.mp hmax
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hT := isKTree_of_isKCactus_cycleCount_zero (by omega) hL.isKCactus hcyc
    let ψ := iso_kStar_extLinearCactus_zero 2 m
    have hle1 : largestMatchingRoot 2 (kStar 2 m) ≤ largestMatchingRoot 2 H := by
      rw [Iso.largestMatchingRoot_eq ψ]
      exact hmax.le_of_isLinearKCactus (by omega) (by omega)
        (isLinearKCactus_extLinearCactus le_rfl m 0)
        (extLinearCactus_size le_rfl (by simp)) (extLinearCactus_cycleCount le_rfl m 0)
    have hle2 := largestMatchingRoot_kTree_le_kStar le_rfl hT hsz
    obtain ⟨φ⟩ := (largestMatchingRoot_kTree_eq_kStar_iff le_rfl hT hsz).mp
      (le_antisymm hle2 hle1)
    exact ⟨φ.trans ψ⟩
  · have hA2 : ∀ C : BergeCycle H, C.length = 3 :=
      isMaxLinearKCactus_cycle_length_eq_three le_rfl (by omega) hmax
    have hnc_pe : ∀ {e : Set V}, IsPendantEdge 2 H e → ¬ EdgeInCycle H e := fun hpe h ↦
      let ⟨C, heC⟩ := edgeInCycle_iff.mp h
      not_isPendantEdge_of_mem_cycle_two hL.isKCactus heC hpe
    have h_ex_hub : ∃ u ∈ V(H), (∀ C : BergeCycle H, C.toHypergraph.degree u = 2) ∧
        ∀ e : Set V, IsPendantEdge 2 H e → u ∈ e := by
      rcases (by omega : t = 1 ∨ 2 ≤ t) with rfl | ht2
      · obtain ⟨C₀, hC₀⟩ :=
          unique_cycle_of_cycleCount_eq_one hL.isKCactus.finite_vertexSet hcyc
        have hEfin := H.finite_edgeSet_of_finite_vertexSet hL.isKCactus.finite_vertexSet
        have hlt_ncard : C₀.edgeSet.ncard < E(H).ncard := by
          rw [← BergeCycle.length_def, hA2 C₀, ← size_def, hsz]; omega
        have hdiff_ne : (E(H) \ C₀.edgeSet).Nonempty := (Set.ncard_pos hEfin.sdiff).mp <| by
          have := Set.ncard_sdiff_add_ncard_of_subset C₀.edgeSet_subset hEfin; omega
        obtain ⟨e₀, he₀, he₀C₀⟩ := hdiff_ne
        have hnc₀ : ¬ EdgeInCycle H e₀ := fun h ↦
          let ⟨C, hC⟩ := edgeInCycle_iff.mp h; he₀C₀ (hC₀ C ▸ hC)
        obtain ⟨_, u, hue₀, _, C₁, hu_tr₁, hu_deg₁⟩ :=
          isMaxLinearKCactus_pendantEdge_in_cycle_traceVert le_rfl (by omega) ht hmax he₀ hnc₀
        have hu_tr : u ∈ C₀.traceVerts := hC₀ C₁ ▸ hu_tr₁
        refine ⟨u, H.mem_vertexSet_of_mem_edgeSet he₀ hue₀, fun C ↦ hC₀ C ▸ hC₀ C₁ ▸ hu_deg₁,
          fun e hpe ↦ by_contra fun hue ↦ ?_⟩
        obtain ⟨_, w, hwe, _, C₂, hw_tr₂, _⟩ := isMaxLinearKCactus_pendantEdge_in_cycle_traceVert
          le_rfl (by omega) ht hmax (isPendantEdge_iff.mp hpe).1 (hnc_pe hpe)
        obtain ⟨hL', hsz', hcc', hlt⟩ := shiftHypergraph_threeCycle_two_isLinearKCactus_and_lt
          hL (hA2 C₀) hu_tr (hC₀ C₂ ▸ hw_tr₂) (fun h ↦ hue (h ▸ hwe)) ⟨he₀, hue₀⟩ he₀C₀
          ⟨(isPendantEdge_iff.mp hpe).1, hwe⟩ (fun h ↦ hnc_pe hpe (edgeInCycle_iff.mpr ⟨C₀, h⟩))
        exact hlt.not_ge (hmax.le_of_isLinearKCactus (by omega) (by omega) hL'
          (hsz'.trans hsz) (hcc'.trans hcyc))
      · have hfin : Finite (BergeCycle H) := BergeCycle.finite hL.isKCactus.finite_vertexSet
        let instF : Fintype (BergeCycle H) := Fintype.ofFinite _
        obtain ⟨C₁, C₂, hC12⟩ := (@Fintype.one_lt_card_iff (BergeCycle H) instF).mp (by
          rw [← @Nat.card_eq_fintype_card (BergeCycle H) instF, ← cycleCount_def, hcyc]
          omega)
        let AdjCyc : BergeCycle H → BergeCycle H → Prop :=
          fun A B ↦ A ≠ B ∧ (A.vertexSet ∩ B.vertexSet).Nonempty
        have h12 := cycle_adj_reflTransGen_of_isMaxLinearKCactus_two hm ht hmax C₁ C₂
        have ⟨C₂', hAdj⟩ : ∃ C₂', AdjCyc C₁ C₂' := by
          induction h12 with
          | refl => exact (hC12 rfl).elim
          | @tail A B _ hAB ih => exact if h1A : C₁ = A then ⟨B, h1A ▸ hAB⟩ else ih h1A
        obtain ⟨u, hu₁, hu₂⟩ := hAdj.2
        have hdeg_C₁₂ := isMaxLinearKCactus_common_cycle_vertex_degree_two le_rfl (by omega) hmax
          hAdj.1 hu₁ hu₂
        have hdeg_u : ∀ C : BergeCycle H, u ∈ C.vertexSet → C.toHypergraph.degree u = 2 :=
          fun C huC ↦ if h : C = C₁ then h ▸ hdeg_C₁₂.1 else
            (isMaxLinearKCactus_common_cycle_vertex_degree_two le_rfl (by omega) hmax h huC hu₁).1
        have hA3 : ∀ C : BergeCycle H, C.toHypergraph.degree u = 2 := fun C ↦ by
          by_cases huC : u ∈ C.vertexSet
          · exact hdeg_u C huC
          · exfalso
            have hex_step : ∀ {B : BergeCycle H}, Relation.ReflTransGen AdjCyc C₁ B →
                u ∉ B.vertexSet →
                ∃ C₃ C₄ : BergeCycle H, u ∈ C₃.vertexSet ∧ u ∉ C₄.vertexSet ∧ AdjCyc C₃ C₄ := by
              intro B hB hnotB
              induction hB with
              | refl => exact (hnotB hu₁).elim
              | @tail A D _ hAD ih =>
                exact if huA : u ∈ A.vertexSet then ⟨A, D, huA, hnotB, hAD⟩ else ih huA
            obtain ⟨C₃, C₄, hu₃, hu₄, hAdj34⟩ :=
              hex_step (cycle_adj_reflTransGen_of_isMaxLinearKCactus_two hm ht hmax C₁ C) huC
            obtain ⟨z, hz₃, hz₄⟩ := hAdj34.2
            have hz_deg3 := (isMaxLinearKCactus_common_cycle_vertex_degree_two le_rfl (by omega)
              hmax hAdj34.1 hz₃ hz₄).1
            obtain ⟨C_o, hu_Co, hCo3⟩ : ∃ C_o : BergeCycle H, u ∈ C_o.vertexSet ∧ C_o ≠ C₃ :=
              if h31 : C₃ = C₁ then ⟨C₂', hu₂, h31 ▸ hAdj.1.symm⟩ else ⟨C₁, hu₁, Ne.symm h31⟩
            obtain ⟨e, he_Co, hue⟩ := BergeCycle.mem_vertexSet_iff.mp hu_Co
            obtain ⟨f, hf_C₄, hzf⟩ := BergeCycle.mem_vertexSet_iff.mp hz₄
            obtain ⟨hL', hsz', hcc', hlt⟩ := shiftHypergraph_threeCycle_two_isLinearKCactus_and_lt
              hL (hA2 C₃)
              (mem_traceVerts_of_degree_toHypergraph_eq_two hL.isKCactus (hdeg_u C₃ hu₃))
              (mem_traceVerts_of_degree_toHypergraph_eq_two hL.isKCactus hz_deg3)
              (fun h ↦ hu₄ (h ▸ hz₄)) ⟨C_o.edgeSet_subset he_Co, hue⟩
              (Set.disjoint_left.mp (hL.isKCactus.disjoint_edgeSet_of_ne hCo3) he_Co)
              ⟨C₄.edgeSet_subset hf_C₄, hzf⟩
              (Set.disjoint_left.mp (hL.isKCactus.disjoint_edgeSet_of_ne hAdj34.1.symm) hf_C₄)
            exact hlt.not_ge (hmax.le_of_isLinearKCactus (by omega) (by omega) hL'
              (hsz'.trans hsz) (hcc'.trans hcyc))
        refine ⟨u, C₁.vertexSet_subset hu₁, hA3, fun e hpe ↦ by_contra fun hue ↦ ?_⟩
        obtain ⟨_, w, hwe, _, C, hw_tr, _⟩ := isMaxLinearKCactus_pendantEdge_in_cycle_traceVert
          le_rfl (by omega) ht hmax (isPendantEdge_iff.mp hpe).1 (hnc_pe hpe)
        obtain ⟨C', hC'C⟩ : ∃ C' : BergeCycle H, C' ≠ C :=
          if h : C = C₁ then ⟨C₂, h ▸ hC12.symm⟩ else ⟨C₁, Ne.symm h⟩
        have huC' : u ∈ C'.vertexSet := C'.traceVerts_subset_vertexSet
          (mem_traceVerts_of_degree_toHypergraph_eq_two hL.isKCactus (hA3 C'))
        obtain ⟨f, hfC', huf⟩ := BergeCycle.mem_vertexSet_iff.mp huC'
        obtain ⟨hL_sh, hsz_sh, hcc_sh, hlt⟩ := shiftHypergraph_threeCycle_two_isLinearKCactus_and_lt
          hL (hA2 C)
          (mem_traceVerts_of_degree_toHypergraph_eq_two hL.isKCactus (hA3 C)) hw_tr
          (fun h ↦ hue (h ▸ hwe)) ⟨C'.edgeSet_subset hfC', huf⟩
          (Set.disjoint_left.mp (hL.isKCactus.disjoint_edgeSet_of_ne hC'C) hfC')
          ⟨(isPendantEdge_iff.mp hpe).1, hwe⟩ (fun h ↦ hnc_pe hpe (edgeInCycle_iff.mpr ⟨C, h⟩))
        exact hlt.not_ge (hmax.le_of_isLinearKCactus (by omega) (by omega) hL_sh
          (hsz_sh.trans hsz) (hcc_sh.trans hcyc))
    obtain ⟨u, huV, hA3, hA4⟩ := h_ex_hub
    let P : Set (Set V) := {e ∈ E(H) | IsPendantEdge 2 H e ∧ u ∈ e}
    let ECyc : Set (Set V) := ⋃ C : BergeCycle H, C.edgeSet
    have hP_eq : P = E(H) \ ECyc := by
      ext e; simp only [P, ECyc, Set.mem_sep_iff, Set.mem_sdiff, Set.mem_iUnion]
      refine ⟨fun ⟨he, hpe, _⟩ ↦ ⟨he, fun ⟨C, heC⟩ ↦
          not_isPendantEdge_of_mem_cycle_two hL.isKCactus heC hpe⟩,
        fun ⟨he, hnc⟩ ↦ ?_⟩
      obtain ⟨hpe, _⟩ := isMaxLinearKCactus_pendantEdge_in_cycle_traceVert
        le_rfl (by omega) ht hmax he (by rwa [edgeInCycle_iff])
      exact ⟨he, hpe, hA4 e hpe⟩
    have hpend : P.ncard = m - 3 * t := by
      have hEfin := H.finite_edgeSet_of_finite_vertexSet hL.isKCactus.finite_vertexSet
      have hsub : ECyc ⊆ E(H) := Set.iUnion_subset fun C ↦ C.edgeSet_subset
      have hadd := Set.ncard_sdiff_add_ncard_of_subset hsub hEfin
      rw [← hP_eq, cycle_union_ncard_eq hL.isKCactus hcyc hA2, ← size_def, hsz] at hadd
      omega
    exact iso_extLinearCactus_two_of_prop hL hsz hcyc huV hpend
      fun C ↦ ⟨hA2 C, hA3 C⟩

/-- Every linear `2`-cactus `H` in `LCa_2(m, t)` (`4 ≤ m`, `0 ≤ t`) satisfies
`λ(H) ≤ λ(extLinearCactus 2 m t)`. -/
theorem largestMatchingRoot_le_extLinearCactus_two_of_four_le {m t : ℕ} (hm : 4 ≤ m)
    {H : Hypergraph V} (hL : IsLinearKCactus 2 H) (hsz : H.size = m) (hcyc : cycleCount H = t) :
    largestMatchingRoot 2 H ≤ largestMatchingRoot 2 (extLinearCactus 2 m t) := by
  obtain ⟨Hmax, hmax⟩ := exists_isMaxLinearKCactus (by omega) (by omega) ⟨H, hL, hsz, hcyc⟩
  obtain ⟨φ⟩ := isMaxLinearKCactus_two_iso_extLinearCactus hm hmax
  rw [← Iso.largestMatchingRoot_eq φ]
  exact hmax.le_of_isLinearKCactus (by omega) (by omega) hL hsz hcyc

/-- Equality holds in `λ(H) ≤ λ(extLinearCactus 2 m t)` for `H ∈ LCa_2(m, t)` (`4 ≤ m`, `0 ≤ t`)
if and only if `H` is isomorphic to `extLinearCactus 2 m t`. -/
theorem largestMatchingRoot_eq_extLinearCactus_two_iff_of_four_le {m t : ℕ} (hm : 4 ≤ m)
    {H : Hypergraph V} (hL : IsLinearKCactus 2 H) (hsz : H.size = m) (hcyc : cycleCount H = t) :
    largestMatchingRoot 2 H = largestMatchingRoot 2 (extLinearCactus 2 m t) ↔
      Nonempty (H.Iso (extLinearCactus 2 m t)) := by
  refine ⟨fun heq ↦ isMaxLinearKCactus_two_iso_extLinearCactus hm
      (isMaxLinearKCactus_iff.mpr ⟨hL, hsz, hcyc, fun G hGL hGsz hGcyc ↦ ?_⟩),
    fun ⟨φ⟩ ↦ Iso.largestMatchingRoot_eq φ⟩
  exact (largestMatchingRoot_le_extLinearCactus_two_of_four_le hm hGL hGsz hGcyc).trans_eq heq.symm

end ExtremalLinearTwoCactus

/-! ### Section 2: Unique Extremal Linear `k`-Cactus in `LCa_k(m, t)` (`k ≥ 2`, `m ≥ 4`) -/

section ExtremalLinearKCactus

variable {V : Type*}

/-- Every maximizing linear `k`-cactus in `LCa_k(m, t)` (`2 ≤ k`, `4 ≤ m`, `0 ≤ t`) is isomorphic
to `extLinearCactus k m t`. -/
theorem isMaxLinearKCactus_iso_extLinearCactus {k m t : ℕ} (hk : 2 ≤ k) (hm : 4 ≤ m)
    {H : Hypergraph V} (hmax : IsMaxLinearKCactus k m t H) :
    Nonempty (H.Iso (extLinearCactus k m t)) := by
  classical
  obtain ⟨hL, hsz, hcyc, _⟩ := isMaxLinearKCactus_iff.mp hmax
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hT := isKTree_of_isKCactus_cycleCount_zero (by omega) hL.isKCactus hcyc
    let ψ := iso_kStar_extLinearCactus_zero k m
    have hle1 : largestMatchingRoot k (kStar k m) ≤ largestMatchingRoot k H := by
      rw [Iso.largestMatchingRoot_eq ψ]
      exact hmax.le_of_isLinearKCactus (by omega) (by omega)
        (isLinearKCactus_extLinearCactus hk m 0)
        (extLinearCactus_size hk (by simp)) (extLinearCactus_cycleCount hk m 0)
    have hle2 := largestMatchingRoot_kTree_le_kStar hk hT hsz
    obtain ⟨φ⟩ := (largestMatchingRoot_kTree_eq_kStar_iff hk hT hsz).mp
      (le_antisymm hle2 hle1)
    exact ⟨φ.trans ψ⟩
  · rcases eq_or_lt_of_le hk with rfl | hk3
    · exact isMaxLinearKCactus_two_iso_extLinearCactus hm hmax
    · have hK := hL.isKCactus
      have hH : IsKGraph k H := isKGraph_iff.mpr ⟨hK.finite_vertexSet, hK.isUniform⟩
      have hne : E(H).Nonempty := (Set.ncard_pos
        (H.finite_edgeSet_of_finite_vertexSet hK.finite_vertexSet)).mp
        (by rw [← size_def, hsz]; omega)
      have hdeg : ∀ e ∈ E(H), k - 2 ≤ {v ∈ e | H.degree v = 1}.ncard := fun e he ↦ by
        by_cases hce : EdgeInCycle H e
        · obtain ⟨C, heC⟩ := edgeInCycle_iff.mp hce
          have hlen3 : C.length = 3 := isMaxLinearKCactus_cycle_length_eq_three hk (by omega) hmax C
          have hdiff_card : (C.edgeSet \ {e}).ncard = 2 := by
            have hadd := Set.ncard_sdiff_add_ncard_of_subset
              (Set.singleton_subset_iff.mpr heC) C.finite_edgeSet
            rw [Set.ncard_singleton, ← BergeCycle.length_def, hlen3] at hadd; omega
          obtain ⟨e₁, e₂, _, hdiff_eq⟩ := Set.ncard_eq_two.mp hdiff_card
          have he₁C : e₁ ∈ C.edgeSet ∧ e₁ ≠ e := by
            have : e₁ ∈ C.edgeSet \ {e} := hdiff_eq.symm ▸ Set.mem_insert e₁ {e₂}
            exact ⟨this.1, this.2⟩
          have he₂C : e₂ ∈ C.edgeSet ∧ e₂ ≠ e := by
            have : e₂ ∈ C.edgeSet \ {e} :=
              hdiff_eq.symm ▸ Set.mem_insert_of_mem e₁ (Set.mem_singleton e₂)
            exact ⟨this.1, this.2⟩
          let D₁ : Set V := {v ∈ e | C.toHypergraph.degree v = 1}
          let D₂ : Set V := {v ∈ e | C.toHypergraph.degree v ≠ 1}
          have hsub_ne1 : D₂ ⊆ (e ∩ e₁) ∪ (e ∩ e₂) := by
            rintro v ⟨hve, hdv⟩
            have he_inc : e ∈ C.toHypergraph.incEdges v := ⟨C.toHypergraph_edgeSet.symm ▸ heC, hve⟩
            obtain ⟨f, hf_inc, hfe⟩ : ∃ f ∈ C.toHypergraph.incEdges v, f ≠ e := by
              by_contra hall; push Not at hall
              have hsing : C.toHypergraph.incEdges v = {e} :=
                Set.eq_singleton_iff_unique_mem.mpr ⟨he_inc, hall⟩
              exact hdv (by rw [degree_def, hsing, Set.ncard_singleton])
            have hf_diff : f ∈ C.edgeSet \ {e} := ⟨C.toHypergraph_edgeSet ▸ hf_inc.1, hfe⟩
            rw [hdiff_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hf_diff
            exact hf_diff.elim (fun h ↦ Or.inl ⟨hve, h ▸ hf_inc.2⟩)
              (fun h ↦ Or.inr ⟨hve, h ▸ hf_inc.2⟩)
          have he_fin := hK.isUniform.finite_of_mem he
          have hfin_u : ((e ∩ e₁) ∪ (e ∩ e₂)).Finite :=
            (he_fin.subset Set.inter_subset_left).union (he_fin.subset Set.inter_subset_left)
          have h1_le : (e ∩ e₁).ncard ≤ 1 := by
            have := (he_fin.subset (Set.inter_subset_left (t := e₁))).to_subtype
            exact Set.ncard_le_one_iff_subsingleton.mpr
              ((isLinear_def.mp hL.isLinear) he (C.edgeSet_subset he₁C.1) he₁C.2.symm)
          have h2_le : (e ∩ e₂).ncard ≤ 1 := by
            have := (he_fin.subset (Set.inter_subset_left (t := e₂))).to_subtype
            exact Set.ncard_le_one_iff_subsingleton.mpr
              ((isLinear_def.mp hL.isLinear) he (C.edgeSet_subset he₂C.1) he₂C.2.symm)
          have hne1_le : D₂.ncard ≤ 2 :=
            (Set.ncard_le_ncard hsub_ne1 hfin_u).trans
              ((Set.ncard_union_le _ _).trans (by omega))
          have hunion : D₁ ∪ D₂ = e := Set.ext fun v ↦
            ⟨fun h ↦ h.elim And.left And.left,
              fun hv ↦ (em (C.toHypergraph.degree v = 1)).imp (⟨hv, ·⟩) (⟨hv, ·⟩)⟩
          have hdisj : Disjoint D₁ D₂ := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.2
          have hsum : D₁.ncard + D₂.ncard = k := by
            rw [← Set.ncard_union_eq hdisj (he_fin.subset fun _ h ↦ h.1)
              (he_fin.subset fun _ h ↦ h.1), hunion, hK.isUniform.ncard_eq he]
          have hsub_H : D₁ ⊆ {v ∈ e | H.degree v = 1} := fun v ⟨hve, hd1⟩ ↦
            ⟨hve, isMaxLinearKCactus_degree_eq_one_of_cycle_degree_eq_one hk (by omega) hmax
              (BergeCycle.mem_vertexSet_iff.mpr ⟨e, heC, hve⟩) hd1⟩
          have hD1_le := Set.ncard_le_ncard hsub_H (he_fin.subset fun _ h ↦ h.1)
          omega
        · obtain ⟨hpe, _⟩ :=
            isMaxLinearKCactus_pendantEdge_in_cycle_traceVert hk (by omega) ht hmax he hce
          have hp := (isPendantEdge_iff.mp hpe).2; omega
      obtain ⟨G, hG, _, hGsz, ⟨φ⟩⟩ :=
        exists_graphPower_iso_of_degree_one_ge hk hH hK.isConnected hL.isLinear hne hdeg
      have hGL : IsLinearKCactus 2 G :=
        (isLinearKCactus_graphPower_iff hk hG).mp ((Iso.isLinearKCactus_iff φ).mp hL)
      have hGsz' : G.size = m := hGsz.trans hsz
      have hGcyc : cycleCount G = t := by
        rw [← cycleCount_graphPower k hG.isUniform, ← Iso.cycleCount_eq φ, hcyc]
      have hmt : 3 * t ≤ m := by rw [← hGsz', ← hGcyc]; exact hGL.three_mul_cycleCount_le_size
      have hlamH : largestMatchingRoot k H =
          (largestMatchingRoot 2 G) ^ ((2 : ℝ) / (k : ℝ)) :=
        (Iso.largestMatchingRoot_eq φ).trans (largestMatchingRoot_graphPower hk hG)
      have hlamL : largestMatchingRoot k (extLinearCactus k m t) =
          (largestMatchingRoot 2 (extLinearCactus 2 m t)) ^ ((2 : ℝ) / (k : ℝ)) :=
        (Iso.largestMatchingRoot_eq (graphPower_extLinearCactus_two_iso hk m t).symm).trans
          (largestMatchingRoot_graphPower hk (isKGraph_extLinearCactus_two m t))
      have hleG : largestMatchingRoot 2 G ≤ largestMatchingRoot 2 (extLinearCactus 2 m t) :=
        largestMatchingRoot_le_extLinearCactus_two_of_four_le hm hGL hGsz' hGcyc
      have hle_pow : (largestMatchingRoot 2 (extLinearCactus 2 m t)) ^ ((2 : ℝ) / (k : ℝ)) ≤
          (largestMatchingRoot 2 G) ^ ((2 : ℝ) / (k : ℝ)) := by
        rw [← hlamL, ← hlamH]
        exact hmax.le_of_isLinearKCactus (by omega) (by omega)
          (isLinearKCactus_extLinearCactus hk m t) (extLinearCactus_size hk hmt)
          (extLinearCactus_cycleCount hk m t)
      have hEq : largestMatchingRoot 2 G = largestMatchingRoot 2 (extLinearCactus 2 m t) := by
        refine le_antisymm hleG (le_of_not_gt fun hlt ↦ hle_pow.not_gt ?_)
        exact Real.rpow_lt_rpow (largestMatchingRoot_nonneg 2 G) hlt (by positivity)
      obtain ⟨ψ⟩ :=
        (largestMatchingRoot_eq_extLinearCactus_two_iff_of_four_le hm hGL hGsz' hGcyc).mp hEq
      exact ⟨φ.trans ((Iso.graphPower_iso ψ).trans (graphPower_extLinearCactus_two_iso hk m t))⟩

/-- Every linear `k`-cactus `H` in `LCa_k(m, t)` (`2 ≤ k`, `4 ≤ m`, `0 ≤ t`) satisfies
`λ(H) ≤ λ(extLinearCactus k m t)`. -/
theorem largestMatchingRoot_le_extLinearCactus_of_four_le {k m t : ℕ} (hk : 2 ≤ k) (hm : 4 ≤ m)
    {H : Hypergraph V} (hL : IsLinearKCactus k H) (hsz : H.size = m) (hcyc : cycleCount H = t) :
    largestMatchingRoot k H ≤ largestMatchingRoot k (extLinearCactus k m t) := by
  obtain ⟨Hmax, hmax⟩ := exists_isMaxLinearKCactus (by omega) (by omega) ⟨H, hL, hsz, hcyc⟩
  obtain ⟨φ⟩ := isMaxLinearKCactus_iso_extLinearCactus hk hm hmax
  rw [← Iso.largestMatchingRoot_eq φ]
  exact hmax.le_of_isLinearKCactus (by omega) (by omega) hL hsz hcyc

/-- Equality holds in `λ(H) ≤ λ(extLinearCactus k m t)` for `H ∈ LCa_k(m, t)` (`2 ≤ k`, `4 ≤ m`,
`0 ≤ t`) if and only if `H` is isomorphic to `extLinearCactus k m t`. -/
theorem largestMatchingRoot_eq_extLinearCactus_iff_of_four_le {k m t : ℕ} (hk : 2 ≤ k)
    (hm : 4 ≤ m) {H : Hypergraph V} (hL : IsLinearKCactus k H) (hsz : H.size = m)
    (hcyc : cycleCount H = t) :
    largestMatchingRoot k H = largestMatchingRoot k (extLinearCactus k m t) ↔
      Nonempty (H.Iso (extLinearCactus k m t)) := by
  refine ⟨fun heq ↦ isMaxLinearKCactus_iso_extLinearCactus hk hm
      (isMaxLinearKCactus_iff.mpr ⟨hL, hsz, hcyc, fun G hGL hGsz hGcyc ↦ ?_⟩),
    fun ⟨φ⟩ ↦ Iso.largestMatchingRoot_eq φ⟩
  exact (largestMatchingRoot_le_extLinearCactus_of_four_le hk hm hGL hGsz hGcyc).trans_eq heq.symm

end ExtremalLinearKCactus

/-! ### Section 3: Complete Extremal Characterization for All `m ≥ 1`, `t ≥ 0` -/

section MainExtremalTheorem

variable {V : Type*}

/-- Every `k`-cactus `H` in `Ca_k(m, t)` (`3 ≤ k`, `1 ≤ m`, `(m, t) ≠ (3, 1)`) satisfies
`λ(H) ≤ λ(extCactus k m t)`. -/
theorem largestMatchingRoot_le_extCactus {k m t : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m)
    (hne : ¬ (m = 3 ∧ t = 1)) {H : Hypergraph V} (hK : IsKCactus k H) (hsz : H.size = m)
    (hcyc : cycleCount H = t) :
    largestMatchingRoot k H ≤ largestMatchingRoot k (extCactus k m t) := by
  have hmt : 2 * t ≤ m := by rw [← hsz, ← hcyc]; exact two_mul_cycleCount_le_size hK
  rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ 4 ≤ m) with rfl | rfl | rfl | hm4
  · obtain ⟨h0, ⟨φ⟩⟩ := iso_kStar_of_isKCactus_size_one (by omega) hK hsz
    obtain rfl : t = 0 := hcyc.symm.trans h0
    obtain ⟨ψ⟩ := extCactus_zero_iso_kStar (m := 1) hk
    exact (Iso.largestMatchingRoot_eq (φ.trans ψ.symm)).le
  · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · obtain ⟨φ⟩ := iso_kStar_of_size_two (by omega)
        (isKTree_of_isKCactus_cycleCount_zero (by omega) hK hcyc) hsz
      obtain ⟨ψ⟩ := extCactus_zero_iso_kStar (m := 2) hk
      exact (Iso.largestMatchingRoot_eq (φ.trans ψ.symm)).le
    · obtain ⟨φ⟩ := iso_extCactus_of_size_two_cycle_one hk hK hsz hcyc
      exact (Iso.largestMatchingRoot_eq φ).le
  · obtain rfl : t = 0 := by omega
    obtain ⟨ψ⟩ := extCactus_zero_iso_kStar (m := 3) hk
    rw [Iso.largestMatchingRoot_eq ψ]
    exact largestMatchingRoot_kTree_le_kStar (by omega)
      (isKTree_of_isKCactus_cycleCount_zero (by omega) hK hcyc) hsz
  · exact largestMatchingRoot_le_extCactus_of_four_le hk hm4 hK hsz hcyc

/-- Equality holds in `λ(H) ≤ λ(extCactus k m t)` for `H ∈ Ca_k(m, t)` (`3 ≤ k`, `1 ≤ m`,
`(m, t) ≠ (3, 1)`) if and only if `H` is isomorphic to `extCactus k m t`. -/
theorem largestMatchingRoot_eq_extCactus_iff {k m t : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m)
    (hne : ¬ (m = 3 ∧ t = 1)) {H : Hypergraph V} (hK : IsKCactus k H) (hsz : H.size = m)
    (hcyc : cycleCount H = t) :
    largestMatchingRoot k H = largestMatchingRoot k (extCactus k m t) ↔
      Nonempty (H.Iso (extCactus k m t)) := by
  have hmt : 2 * t ≤ m := by rw [← hsz, ← hcyc]; exact two_mul_cycleCount_le_size hK
  rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ 4 ≤ m) with rfl | rfl | rfl | hm4
  · obtain ⟨h0, ⟨φ⟩⟩ := iso_kStar_of_isKCactus_size_one (by omega) hK hsz
    obtain rfl : t = 0 := hcyc.symm.trans h0
    obtain ⟨ψ⟩ := extCactus_zero_iso_kStar (m := 1) hk
    exact ⟨fun _ ↦ ⟨φ.trans ψ.symm⟩, fun ⟨χ⟩ ↦ Iso.largestMatchingRoot_eq χ⟩
  · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · obtain ⟨φ⟩ := iso_kStar_of_size_two (by omega)
        (isKTree_of_isKCactus_cycleCount_zero (by omega) hK hcyc) hsz
      obtain ⟨ψ⟩ := extCactus_zero_iso_kStar (m := 2) hk
      exact ⟨fun _ ↦ ⟨φ.trans ψ.symm⟩, fun ⟨χ⟩ ↦ Iso.largestMatchingRoot_eq χ⟩
    · exact ⟨fun _ ↦ iso_extCactus_of_size_two_cycle_one hk hK hsz hcyc,
        fun ⟨χ⟩ ↦ Iso.largestMatchingRoot_eq χ⟩
  · obtain rfl : t = 0 := by omega
    obtain ⟨ψ⟩ := extCactus_zero_iso_kStar (m := 3) hk
    rw [Iso.largestMatchingRoot_eq ψ, largestMatchingRoot_kTree_eq_kStar_iff (by omega)
      (isKTree_of_isKCactus_cycleCount_zero (by omega) hK hcyc) hsz]
    exact ⟨fun ⟨φ⟩ ↦ ⟨φ.trans ψ.symm⟩, fun ⟨φ⟩ ↦ ⟨φ.trans ψ⟩⟩
  · exact largestMatchingRoot_eq_extCactus_iff_of_four_le hk hm4 hK hsz hcyc

/-- For `3 ≤ k`, `1 ≤ m`, and `(m, t) ≠ (3, 1)`, a `k`-cactus `H ∈ Ca_k(m, t)` is maximizing in
`Ca_k(m, t)` if and only if `H` is isomorphic to `extCactus k m t`. -/
theorem isMaxKCactus_iff_iso_extCactus {k m t : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m)
    (hne : ¬ (m = 3 ∧ t = 1)) {H : Hypergraph V} (hK : IsKCactus k H) (hsz : H.size = m)
    (hcyc : cycleCount H = t) :
    IsMaxKCactus k m t H ↔ Nonempty (H.Iso (extCactus k m t)) := by
  have hmt : 2 * t ≤ m := by rw [← hsz, ← hcyc]; exact two_mul_cycleCount_le_size hK
  refine ⟨fun hmax ↦ ?_, fun ⟨φ⟩ ↦ isMaxKCactus_iff.mpr ⟨hK, hsz, hcyc, fun G hGK hGsz hGcyc ↦ ?_⟩⟩
  · have hle1 : largestMatchingRoot k (extCactus k m t) ≤ largestMatchingRoot k H :=
      hmax.le_of_isKCactus (by omega) hm (isKCactus_extCactus hk m t) (extCactus_size hk hmt)
        (extCactus_cycleCount hk m t)
    have hle2 := largestMatchingRoot_le_extCactus hk hm hne hK hsz hcyc
    exact (largestMatchingRoot_eq_extCactus_iff hk hm hne hK hsz hcyc).mp (le_antisymm hle2 hle1)
  · rw [Iso.largestMatchingRoot_eq φ]
    exact largestMatchingRoot_le_extCactus hk hm hne hGK hGsz hGcyc

/-- Every `k`-cactus `H` in `Ca_k(3, 1)` (`3 ≤ k`) satisfies
`λ(H) ≤ λ(extCactus k 3 1)`. -/
theorem largestMatchingRoot_le_extCactus_three_one {k : ℕ} (hk : 3 ≤ k) {H : Hypergraph V}
    (hK : IsKCactus k H) (hsz : H.size = 3) (hcyc : cycleCount H = 1) :
    largestMatchingRoot k H ≤ largestMatchingRoot k (extCactus k 3 1) := by
  rcases classify_kCactus_size_three_cycle_one hk hK hsz hcyc with h | h | h
  · obtain ⟨φ⟩ := h; exact (Iso.largestMatchingRoot_eq φ).le
  · obtain ⟨φ⟩ := h
    rw [Iso.largestMatchingRoot_eq φ, ← largestMatchingRoot_extCactus_three_one_eq_linear hk]
  · obtain ⟨φ⟩ := h
    rw [Iso.largestMatchingRoot_eq φ]
    exact (largestMatchingRoot_pendantTwoCycle_lt_extCactus hk).le

/-- A `k`-cactus `H ∈ Ca_k(3, 1)` (`3 ≤ k`) attains `λ(extCactus k 3 1)` if and only if `H` is
isomorphic to `extCactus k 3 1` or `extLinearCactus k 3 1`. -/
theorem largestMatchingRoot_eq_extCactus_three_one_iff {k : ℕ} (hk : 3 ≤ k) {H : Hypergraph V}
    (hK : IsKCactus k H) (hsz : H.size = 3) (hcyc : cycleCount H = 1) :
    largestMatchingRoot k H = largestMatchingRoot k (extCactus k 3 1) ↔
      Nonempty (H.Iso (extCactus k 3 1)) ∨ Nonempty (H.Iso (extLinearCactus k 3 1)) := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rcases classify_kCactus_size_three_cycle_one hk hK hsz hcyc with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · obtain ⟨φ⟩ := h3
      rw [Iso.largestMatchingRoot_eq φ] at heq
      exact ((largestMatchingRoot_pendantTwoCycle_lt_extCactus hk).ne heq).elim
  · rintro (h | h)
    · obtain ⟨φ⟩ := h; exact Iso.largestMatchingRoot_eq φ
    · obtain ⟨φ⟩ := h
      exact (Iso.largestMatchingRoot_eq φ).trans
        (largestMatchingRoot_extCactus_three_one_eq_linear hk).symm

/-- A `k`-cactus `H ∈ Ca_k(3, 1)` (`3 ≤ k`) is maximizing in `Ca_k(3, 1)` if and only if `H` is
isomorphic to `extCactus k 3 1` or `extLinearCactus k 3 1`. -/
theorem isMaxKCactus_three_one_iff {k : ℕ} (hk : 3 ≤ k) {H : Hypergraph V} (hK : IsKCactus k H)
    (hsz : H.size = 3) (hcyc : cycleCount H = 1) :
    IsMaxKCactus k 3 1 H ↔
      Nonempty (H.Iso (extCactus k 3 1)) ∨ Nonempty (H.Iso (extLinearCactus k 3 1)) := by
  refine ⟨fun hmax ↦ ?_,
    fun hiso ↦ isMaxKCactus_iff.mpr ⟨hK, hsz, hcyc, fun G hGK hGsz hGcyc ↦ ?_⟩⟩
  · have hle1 : largestMatchingRoot k (extCactus k 3 1) ≤ largestMatchingRoot k H :=
      hmax.le_of_isKCactus (by omega) (by decide) (isKCactus_extCactus hk 3 1)
        (extCactus_size hk (by decide)) (extCactus_cycleCount hk 3 1)
    have hle2 := largestMatchingRoot_le_extCactus_three_one hk hK hsz hcyc
    exact (largestMatchingRoot_eq_extCactus_three_one_iff hk hK hsz hcyc).mp
      (le_antisymm hle2 hle1)
  · rw [(largestMatchingRoot_eq_extCactus_three_one_iff hk hK hsz hcyc).mpr hiso]
    exact largestMatchingRoot_le_extCactus_three_one hk hGK hGsz hGcyc

/-- For `3 ≤ k`, `extCactus k 3 1` is maximizing in `Ca_k(3, 1)`. -/
theorem isMaxKCactus_extCactus_three_one {k : ℕ} (hk : 3 ≤ k) :
    IsMaxKCactus k 3 1 (extCactus k 3 1) :=
  (isMaxKCactus_three_one_iff hk (isKCactus_extCactus hk 3 1) (extCactus_size hk (by decide))
    (extCactus_cycleCount hk 3 1)).mpr (Or.inl ⟨Iso.refl _⟩)

/-- For `3 ≤ k`, `extLinearCactus k 3 1` is maximizing in `Ca_k(3, 1)`. -/
theorem isMaxKCactus_extLinearCactus_three_one {k : ℕ} (hk : 3 ≤ k) :
    IsMaxKCactus k 3 1 (extLinearCactus k 3 1) :=
  (isMaxKCactus_three_one_iff hk (isKCactus_extLinearCactus (by omega) 3 1)
    (extLinearCactus_size (by omega) (by decide))
    (extLinearCactus_cycleCount (by omega) 3 1)).mpr (Or.inr ⟨Iso.refl _⟩)

/-- Every linear `k`-cactus `H` in `LCa_k(m, t)` (`2 ≤ k`, `1 ≤ m`, `0 ≤ t`) satisfies
`λ(H) ≤ λ(extLinearCactus k m t)`. -/
theorem largestMatchingRoot_le_extLinearCactus {k m t : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {H : Hypergraph V} (hL : IsLinearKCactus k H) (hsz : H.size = m) (hcyc : cycleCount H = t) :
    largestMatchingRoot k H ≤ largestMatchingRoot k (extLinearCactus k m t) := by
  have hmt : 3 * t ≤ m := by rw [← hsz, ← hcyc]; exact three_mul_cycleCount_le_size hL
  rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ 4 ≤ m) with rfl | rfl | rfl | hm4
  · obtain ⟨h0, ⟨φ⟩⟩ := iso_kStar_of_isKCactus_size_one hk hL.isKCactus hsz
    obtain rfl : t = 0 := hcyc.symm.trans h0
    exact (Iso.largestMatchingRoot_eq (φ.trans (iso_kStar_extLinearCactus_zero k 1))).le
  · obtain rfl : t = 0 := by omega
    obtain ⟨φ⟩ := iso_kStar_of_size_two hk
      (isKTree_of_isKCactus_cycleCount_zero (by omega) hL.isKCactus hcyc) hsz
    exact (Iso.largestMatchingRoot_eq (φ.trans (iso_kStar_extLinearCactus_zero k 2))).le
  · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · rw [← Iso.largestMatchingRoot_eq (iso_kStar_extLinearCactus_zero k 3)]
      exact largestMatchingRoot_kTree_le_kStar hk
        (isKTree_of_isKCactus_cycleCount_zero (by omega) hL.isKCactus hcyc) hsz
    · obtain ⟨φ⟩ := iso_extLinearCactus_of_size_three_cycle_one hk hL hsz hcyc
      exact (Iso.largestMatchingRoot_eq φ).le
  · exact largestMatchingRoot_le_extLinearCactus_of_four_le hk hm4 hL hsz hcyc

/-- Equality holds in `λ(H) ≤ λ(extLinearCactus k m t)` for `H ∈ LCa_k(m, t)` (`2 ≤ k`, `1 ≤ m`,
`0 ≤ t`) if and only if `H` is isomorphic to `extLinearCactus k m t`. -/
theorem largestMatchingRoot_eq_extLinearCactus_iff {k m t : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {H : Hypergraph V} (hL : IsLinearKCactus k H) (hsz : H.size = m) (hcyc : cycleCount H = t) :
    largestMatchingRoot k H = largestMatchingRoot k (extLinearCactus k m t) ↔
      Nonempty (H.Iso (extLinearCactus k m t)) := by
  have hmt : 3 * t ≤ m := by rw [← hsz, ← hcyc]; exact three_mul_cycleCount_le_size hL
  rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ 4 ≤ m) with rfl | rfl | rfl | hm4
  · obtain ⟨h0, ⟨φ⟩⟩ := iso_kStar_of_isKCactus_size_one hk hL.isKCactus hsz
    obtain rfl : t = 0 := hcyc.symm.trans h0
    exact ⟨fun _ ↦ ⟨φ.trans (iso_kStar_extLinearCactus_zero k 1)⟩,
      fun ⟨χ⟩ ↦ Iso.largestMatchingRoot_eq χ⟩
  · obtain rfl : t = 0 := by omega
    obtain ⟨φ⟩ := iso_kStar_of_size_two hk
      (isKTree_of_isKCactus_cycleCount_zero (by omega) hL.isKCactus hcyc) hsz
    exact ⟨fun _ ↦ ⟨φ.trans (iso_kStar_extLinearCactus_zero k 2)⟩,
      fun ⟨χ⟩ ↦ Iso.largestMatchingRoot_eq χ⟩
  · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · let ψ := iso_kStar_extLinearCactus_zero k 3
      rw [← Iso.largestMatchingRoot_eq ψ, largestMatchingRoot_kTree_eq_kStar_iff hk
        (isKTree_of_isKCactus_cycleCount_zero (by omega) hL.isKCactus hcyc) hsz]
      exact ⟨fun ⟨φ⟩ ↦ ⟨φ.trans ψ⟩, fun ⟨φ⟩ ↦ ⟨φ.trans ψ.symm⟩⟩
    · exact ⟨fun _ ↦ iso_extLinearCactus_of_size_three_cycle_one hk hL hsz hcyc,
        fun ⟨χ⟩ ↦ Iso.largestMatchingRoot_eq χ⟩
  · exact largestMatchingRoot_eq_extLinearCactus_iff_of_four_le hk hm4 hL hsz hcyc

/-- For `2 ≤ k`, `1 ≤ m`, and `0 ≤ t`, a linear `k`-cactus `H ∈ LCa_k(m, t)` is maximizing in
`LCa_k(m, t)` if and only if `H` is isomorphic to `extLinearCactus k m t`. -/
theorem isMaxLinearKCactus_iff_iso_extLinearCactus {k m t : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {H : Hypergraph V} (hL : IsLinearKCactus k H) (hsz : H.size = m) (hcyc : cycleCount H = t) :
    IsMaxLinearKCactus k m t H ↔ Nonempty (H.Iso (extLinearCactus k m t)) := by
  have hmt : 3 * t ≤ m := by rw [← hsz, ← hcyc]; exact three_mul_cycleCount_le_size hL
  refine ⟨fun hmax ↦ ?_,
    fun ⟨φ⟩ ↦ isMaxLinearKCactus_iff.mpr ⟨hL, hsz, hcyc, fun G hGL hGsz hGcyc ↦ ?_⟩⟩
  · have hle1 : largestMatchingRoot k (extLinearCactus k m t) ≤ largestMatchingRoot k H :=
      hmax.le_of_isLinearKCactus (by omega) hm (isLinearKCactus_extLinearCactus hk m t)
        (extLinearCactus_size hk hmt) (extLinearCactus_cycleCount hk m t)
    have hle2 := largestMatchingRoot_le_extLinearCactus hk hm hL hsz hcyc
    exact (largestMatchingRoot_eq_extLinearCactus_iff hk hm hL hsz hcyc).mp (le_antisymm hle2 hle1)
  · rw [Iso.largestMatchingRoot_eq φ]
    exact largestMatchingRoot_le_extLinearCactus hk hm hGL hGsz hGcyc

/-- For `3 ≤ k`, `1 ≤ m`, `2 * t ≤ m`, and `(m, t) ≠ (3, 1)`, `extCactus k m t` is maximizing in
`Ca_k(m, t)`. -/
theorem isMaxKCactus_extCactus {k m t : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m)
    (hne : ¬ (m = 3 ∧ t = 1)) (hmt : 2 * t ≤ m) :
    IsMaxKCactus k m t (extCactus k m t) :=
  (isMaxKCactus_iff_iso_extCactus hk hm hne (isKCactus_extCactus hk m t)
    (extCactus_size hk hmt) (extCactus_cycleCount hk m t)).mpr ⟨Iso.refl _⟩

/-- For `2 ≤ k`, `1 ≤ m`, and `3 * t ≤ m`, `extLinearCactus k m t` is maximizing in
`LCa_k(m, t)`. -/
theorem isMaxLinearKCactus_extLinearCactus {k m t : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hmt : 3 * t ≤ m) :
    IsMaxLinearKCactus k m t (extLinearCactus k m t) :=
  (isMaxLinearKCactus_iff_iso_extLinearCactus hk hm (isLinearKCactus_extLinearCactus hk m t)
    (extLinearCactus_size hk hmt) (extLinearCactus_cycleCount hk m t)).mpr ⟨Iso.refl _⟩

/-- Concrete non-degenerate joint-hypothesis witness for Theorems 1.1 and 4.5–4.9 on
`Ca_3(4, 1)`, `Ca_3(3, 1)`, and `LCa_3(4, 1)`. -/
theorem nonvacuity_extremalCacti :
    (IsKCactus 3 (extCactus 3 4 1) ∧ (extCactus 3 4 1).size = 4 ∧
      cycleCount (extCactus 3 4 1) = 1 ∧ IsMaxKCactus 3 4 1 (extCactus 3 4 1)) ∧
    (IsKCactus 3 (extCactus 3 3 1) ∧ (extCactus 3 3 1).size = 3 ∧
      cycleCount (extCactus 3 3 1) = 1 ∧ IsMaxKCactus 3 3 1 (extCactus 3 3 1)) ∧
    (IsLinearKCactus 3 (extLinearCactus 3 4 1) ∧ (extLinearCactus 3 4 1).size = 4 ∧
      cycleCount (extLinearCactus 3 4 1) = 1 ∧
      IsMaxLinearKCactus 3 4 1 (extLinearCactus 3 4 1)) := by
  refine ⟨⟨isKCactus_extCactus (by decide) 4 1, extCactus_size (by decide) (by decide),
      extCactus_cycleCount (by decide) 4 1,
      isMaxKCactus_extCactus (by decide) (by decide) (by decide) (by decide)⟩,
    ⟨isKCactus_extCactus (by decide) 3 1, extCactus_size (by decide) (by decide),
      extCactus_cycleCount (by decide) 3 1, isMaxKCactus_extCactus_three_one (by decide)⟩,
    ⟨isLinearKCactus_extLinearCactus (by decide) 4 1,
      extLinearCactus_size (by decide) (by decide),
      extLinearCactus_cycleCount (by decide) 4 1,
      isMaxLinearKCactus_extLinearCactus (by decide) (by decide) (by decide)⟩⟩

end MainExtremalTheorem

end Papers.arxiv_2605_14882
