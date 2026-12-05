module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pingshan Li, "On the K\H{o}nig-Egerv\'{a}ry
   theorem for $k$-trees", arXiv:2611.11207 (v1), https://arxiv.org/abs/2611.11207. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_11207.Defs
public import Papers.arxiv_2611_11207.StructureClass

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Maps
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block
import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex
import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Hereditary Property of the Structural Class $\mathcal{H}_k$

This file proves that the structural class $\mathcal{H}_k$ is closed under taking induced
subgraphs for $k \ge 3$ (`inClassH_induce`).

## Main declarations

- `Papers.«arxiv-2611.11207».inClassH_induce`: if `G` is in $\mathcal{H}_k$ ($k \ge 3$) and `S`
  is a vertex subset, then `G.induce S` is in $\mathcal{H}_k$.

## Source correspondence

- `K-E-theorem_for_trees.tex`, Section 3 (lines 349–351,
  hereditary closure of $\mathcal{H}_k$), `arXiv:2611.11207v1`.
-/

namespace Papers.arxiv_2611_11207

open SimpleGraph
open scoped Graph

public section

/-! ### Graph isomorphism, block, and attachment helpers -/

private theorem iso_isCutVertex_iff' {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : H.IsCutVertex (e v) ↔ G.IsCutVertex v := by
  simp only [isCutVertex_iff_exists_forall_walk_mem_support]
  constructor
  · rintro ⟨u', w', hu', hw', ⟨p⟩, hall⟩
    refine ⟨e.symm u', e.symm w', fun h ↦ hu' (by simpa using congrArg e h),
      fun h ↦ hw' (by simpa using congrArg e h), ⟨p.map e.symm.toHom⟩, fun q ↦ ?_⟩
    have hq := hall ((q.map e.toHom).copy (by simp) (by simp))
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at hq
    obtain ⟨z, hz, hze⟩ := hq
    exact e.injective hze ▸ hz
  · rintro ⟨u, w, hu, hw, ⟨p⟩, hall⟩
    refine ⟨e u, e w, fun h ↦ hu (e.injective h), fun h ↦ hw (e.injective h),
      ⟨p.map e.toHom⟩, fun q ↦ ?_⟩
    have hq := hall ((q.map e.symm.toHom).copy (by simp) (by simp))
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at hq
    obtain ⟨z, hz, hze⟩ := hq
    simpa [← hze] using hz

private theorem adj_mem_attachmentSet_of_notMem' {V : Type*} [Finite V] {G : SimpleGraph V}
    {B : Set V} (hB : G.IsBlock B) {u v : V} (huB : u ∈ B) (hvB : v ∉ B)
    (hadj : G.Adj u v) : v ∈ attachmentSet G B u ∧ u ∈ cutVerticesIn G B := by
  obtain ⟨C, hC, huvC⟩ := hadj.exists_isBlock_superset_pair
  have huC : u ∈ C := huvC (Set.mem_insert u {v})
  have hvC : v ∈ C := huvC (Set.mem_insert_of_mem u (Set.mem_singleton v))
  have hCB : C ≠ B := fun h ↦ hvB (h ▸ hvC)
  refine ⟨?_, mem_cutVerticesIn.mpr ⟨huB, hB.isCutVertex_of_ne hC hCB.symm huB huC⟩⟩
  rw [mem_attachmentSet_iff]
  refine ⟨mem_componentOfBlock_iff.mpr ⟨u, huB, hadj.reachable⟩, hadj.ne',
    fun b hbB hbu p ↦ ?_⟩
  exact hB.mem_support_of_ne hC hCB.symm huB huC hbB hvC p

private theorem exists_cutVertex_mem_attachmentSet_of_walk {V : Type*} [Finite V]
    {G : SimpleGraph V} {D : Set V} (hD : G.IsBlock D) {u b : V} (hu : u ∉ D) (hb : b ∈ D)
    (q : G.Walk u b) : ∃ z ∈ cutVerticesIn G D, u ∈ attachmentSet G D z := by
  revert hu
  induction q with
  | nil => intro hu; exact (hu hb).elim
  | @cons u v b hadj q' ih =>
    intro hu
    by_cases hv : v ∈ D
    · obtain ⟨hu_att, hv_cut⟩ := adj_mem_attachmentSet_of_notMem' hD hv hu hadj.symm
      exact ⟨v, hv_cut, hu_att⟩
    · obtain ⟨z, hz_cut, hv_att⟩ := ih hb hv
      refine ⟨z, hz_cut, ?_⟩
      by_contra hu_not
      apply not_adj_of_mem_attachmentSet hv_att _ hadj.symm
      rintro (hu_att | rfl)
      · exact hu_not hu_att
      · exact hu (cutVerticesIn_subset G D hz_cut)

private theorem exists_cutVertex_mem_attachmentSet_of_mem_componentOfBlock_sdiff
    {V : Type*} [Finite V] {G : SimpleGraph V} {D : Set V} (hD : G.IsBlock D) {r₀ : V}
    (hr₀ : r₀ ∈ componentOfBlock G D \ D) :
    ∃ z ∈ cutVerticesIn G D, r₀ ∈ attachmentSet G D z := by
  have hr₀_comp := mem_componentOfBlock_iff.mp hr₀.1
  obtain ⟨b, hbD, ⟨p⟩⟩ := hr₀_comp
  exact exists_cutVertex_mem_attachmentSet_of_walk hD hr₀.2 hbD p.reverse

private theorem small_of_union_ncard_le {V : Type*} [Finite V] {G : SimpleGraph V} {D : Set V}
    (hD : G.IsBlock D) {k : ℕ} {z : V} (_hzD : z ∈ D)
    (hcard : (D ∪ ⋃ x ∈ cutVerticesIn G D \ {z}, attachmentSet G D x).ncard ≤ k) :
    (IsEndblock G D ∧ D.ncard = k) ∨
      (D.ncard < k ∧ (cutVerticesIn G D).ncard ≤ k - D.ncard + 1 ∧
        (2 ≤ (cutVerticesIn G D).ncard →
          ∃ j ∈ cutVerticesIn G D,
            (⋃ x ∈ cutVerticesIn G D \ {j}, attachmentSet G D x).ncard <
              k - D.ncard + 1)) := by
  classical
  have hU_card : (D ∪ ⋃ x ∈ cutVerticesIn G D \ {z}, attachmentSet G D x).ncard =
      D.ncard + (⋃ x ∈ cutVerticesIn G D \ {z}, attachmentSet G D x).ncard := by
    refine Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _)
    rw [Set.disjoint_iUnion_right]
    intro x
    rw [Set.disjoint_iUnion_right]
    intro _
    exact attachmentSet_disjoint_block.symm
  rw [hU_card] at hcard
  have hdisj : (cutVerticesIn G D \ {z}).PairwiseDisjoint (attachmentSet G D) :=
    (attachmentSet_pairwise_disjoint hD).mono (Set.sdiff_subset.trans (cutVerticesIn_subset G D))
  have hsum_le : (∑ x ∈ (Set.toFinite (cutVerticesIn G D \ {z})).toFinset,
        (attachmentSet G D x).ncard) =
      (⋃ x ∈ cutVerticesIn G D \ {z}, attachmentSet G D x).ncard := by
    rw [(Set.toFinite _).ncard_biUnion (fun _ _ ↦ Set.toFinite _) hdisj,
      finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  have hcut_le_sum : (cutVerticesIn G D \ {z}).ncard ≤
      (⋃ x ∈ cutVerticesIn G D \ {z}, attachmentSet G D x).ncard := by
    rw [← hsum_le, Set.ncard_eq_toFinset_card _ (Set.toFinite _), Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    rw [Set.Finite.mem_toFinset] at hx
    exact (Set.ncard_pos (Set.toFinite _)).mpr (attachmentSet_nonempty hD hx.1)
  by_cases hDk : D.ncard = k
  · left
    refine ⟨(isEndblock_def G D).mpr ⟨hD, ?_⟩, hDk⟩
    have hzero : (cutVerticesIn G D \ {z}).ncard = 0 := by omega
    rw [Set.ncard_eq_zero (Set.toFinite _)] at hzero
    have hsub : cutVerticesIn G D ⊆ {z} := Set.sdiff_eq_empty.mp hzero
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
  · right
    have hlt : D.ncard < k := by omega
    have hle_cut : (cutVerticesIn G D).ncard ≤ (cutVerticesIn G D \ {z}).ncard + 1 := by
      by_cases hz_cut : z ∈ cutVerticesIn G D
      · have := Set.ncard_sdiff_singleton_add_one hz_cut (Set.toFinite _)
        omega
      · rw [Set.sdiff_singleton_eq_self hz_cut]
        omega
    refine ⟨hlt, by omega, fun hm2 ↦ ?_⟩
    by_cases hz_cut : z ∈ cutVerticesIn G D
    · exact ⟨z, hz_cut, by omega⟩
    · have hne : (cutVerticesIn G D).Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
      obtain ⟨j, hj⟩ := hne
      have hsub : (⋃ x ∈ cutVerticesIn G D \ {j}, attachmentSet G D x) ⊆
          ⋃ x ∈ cutVerticesIn G D \ {z}, attachmentSet G D x := by
        intro v hv
        simp only [Set.mem_iUnion, exists_prop] at hv ⊢
        obtain ⟨x, hx, hvx⟩ := hv
        exact ⟨x, ⟨hx.1, fun hxz ↦ hz_cut (hxz ▸ hx.1)⟩, hvx⟩
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      exact ⟨j, hj, by omega⟩

private theorem walk_mem_sdiff_of_bdry {V : Type*} {G : SimpleGraph V} {U : Set V} {r : V}
    (hbdry : ∀ u ∈ U \ {r}, ∀ v ∉ U, ¬ G.Adj u v) {a b : V} (ha : a ∈ U \ {r})
    (p : G.Walk a b) (hr : r ∉ p.support) : b ∈ U \ {r} := by
  induction p with
  | nil => exact ha
  | @cons a c b hadj q ih =>
    have hc_not_r : c ≠ r := fun h ↦
      hr (Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ (h ▸ q.start_mem_support))
    have hcU : c ∈ U := by
      by_contra hcU
      exact hbdry a ha c hcU hadj
    exact ih ⟨hcU, hc_not_r⟩ fun h ↦ hr (Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ h)

/-! ### Case (iii) degree and subdivision helpers -/

private theorem two_le_ncard_neighborSet_of_nontrivialBlock {V : Type*} [Finite V]
    {G : SimpleGraph V} {D : Set V} (hD : IsNontrivialBlock G D) (u : ↥D) :
    2 ≤ ((G.induce D).neighborSet u).ncard := by
  have hvc : (G.induce D).IsVertexConnected 2 := hD.isVertexConnected_two
  have h3 := hD.three_le_ncard
  have hex_ne : ∃ v ∈ D, v ≠ u.1 := by
    by_contra hall
    push Not at hall
    have hsub : D ⊆ {u.1} := fun v hv ↦ hall v hv
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (by rw [Set.ncard_singleton])
    omega
  obtain ⟨v₀, hv₀D, hv₀u⟩ := hex_ne
  obtain ⟨w₁, hw₁⟩ := hD.isBlock.exists_adj_of_mem_of_ne u.2 hv₀D hv₀u.symm
  have hex : ∃ v ∈ D, v ≠ u.1 ∧ v ≠ w₁ := by
    by_contra hall
    push Not at hall
    have hsub : D ⊆ {u.1, w₁} := fun v hv ↦ by
      by_cases h1 : v = u.1
      · exact Set.mem_insert_iff.mpr (Or.inl h1)
      · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (hall v hv h1)))
    have hpair_le : ({u.1, w₁} : Set V).ncard ≤ 2 :=
      (Set.ncard_insert_le u.1 {w₁}).trans (by simp)
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hpair_le
    omega
  obtain ⟨v, hvD, hvu, hvw₁⟩ := hex
  have hw₁_adj : (G.induce D).Adj u ⟨w₁, hw₁.1⟩ := hw₁.2
  have hpre := (isVertexConnected_iff.mp hvc).2 (s := ({(⟨w₁, hw₁.1⟩ : ↥D)} : Set ↥D))
    (by rw [Set.encard_singleton]; exact (by decide : (1 : ℕ∞) < 2))
  have hu_mem : u ∈ ({(⟨w₁, hw₁.1⟩ : ↥D)} : Set ↥D)ᶜ := fun h ↦ hw₁_adj.ne h
  have hv_mem : (⟨v, hvD⟩ : ↥D) ∈ ({(⟨w₁, hw₁.1⟩ : ↥D)} : Set ↥D)ᶜ :=
    fun h ↦ hvw₁ (congrArg Subtype.val h)
  obtain ⟨p⟩ := hpre ⟨u, hu_mem⟩ ⟨⟨v, hvD⟩, hv_mem⟩
  cases p with
  | nil => exact (hvu rfl).elim
  | @cons _ w₂ _ hadj _ =>
    have hw₂_adj : (G.induce D).Adj u w₂.1 := hadj
    have hw₂_ne : w₂.1 ≠ ⟨w₁, hw₁.1⟩ := w₂.2
    have hpair : ({⟨w₁, hw₁.1⟩, w₂.1} : Set ↥D) ⊆ (G.induce D).neighborSet u := by
      rintro z (rfl | rfl)
      · exact hw₁_adj
      · exact hw₂_adj
    rw [← Set.ncard_pair hw₂_ne.symm]
    exact Set.ncard_le_ncard hpair (Set.toFinite _)

private theorem neighborSet_ncard_le_two_of_isSub {V β : Type*} [Finite V] {G : SimpleGraph V}
    {B : Set V} {k : ℕ} {H : Graph V β} (hB : G.IsBlock B) (hsub : IsSub G B k H)
    (hHcut : ∀ x ∈ cutVerticesIn G B, x ∈ V(H)) {v : V} (hvB : v ∈ B) (hvH : v ∉ V(H)) :
    (G.neighborSet v).ncard ≤ 2 := by
  rcases (isSub_def G B k H).mp hsub with
    ⟨hk3, hVB, pieces, ep, att, hpsub, _, hppath, _, hpunion, _, hpadj, _, hpnoP⟩
  have hv_union : v ∈ ⋃ e, pieces e := by
    rw [hpunion]
    exact ⟨hvB, hvH⟩
  rw [Set.mem_iUnion] at hv_union
  obtain ⟨e, hve⟩ := hv_union
  obtain ⟨φ, h1, h2, h0, hk2⟩ := hppath e
  have hv_not_cut : v ∉ cutVerticesIn G B := fun h ↦ hvH (hHcut v h)
  have hN_sub_B : G.neighborSet v ⊆ B := by
    intro w hw
    by_contra hwB
    exact hv_not_cut (adj_mem_attachmentSet_of_notMem' hB hvB hwB hw).2
  let i : Fin (k - 1) := φ ⟨v, hve⟩
  have h_exists_pair : ∃ a b : V, G.neighborSet v ⊆ {a, b} := by
    by_cases hi0 : i.1 = 0
    · refine ⟨(ep e).1, (φ.symm ⟨1, by omega⟩).1, fun w hw ↦ ?_⟩
      have hwB := hN_sub_B hw
      by_cases hwH : w ∈ V(H)
      · have hv_att1 : v = (att e).1 := by
          have heq : φ ⟨v, hve⟩ = φ ⟨(att e).1, h1⟩ := Fin.ext (hi0.trans h0.symm)
          exact congrArg Subtype.val (φ.injective heq)
        have hv_ne_att2 : v ≠ (att e).2 := by
          intro h
          have heq : (φ ⟨v, hve⟩).1 = (φ ⟨(att e).2, h2⟩).1 :=
            congrArg (fun x ↦ (φ x).1) (Subtype.ext h)
          omega
        rcases (hpadj e w hwH v hve).mp hw.symm with ⟨rfl, _⟩ | ⟨_, hv2⟩
        · exact Or.inl rfl
        · exact (hv_ne_att2 hv2).elim
      · have hw_union : w ∈ ⋃ e', pieces e' := by rw [hpunion]; exact ⟨hwB, hwH⟩
        rw [Set.mem_iUnion] at hw_union
        obtain ⟨e', hwe'⟩ := hw_union
        have hee' : e = e' := by
          by_contra hne
          exact hpnoP e e' hne v hve w hwe' hw
        subst hee'
        have hadj_path : (pathGraph (k - 1)).Adj i (φ ⟨w, hwe'⟩) :=
          φ.map_rel_iff.mpr hw
        rw [pathGraph_adj] at hadj_path
        have hj1 : (φ ⟨w, hwe'⟩).1 = 1 := by omega
        have heq_w : (⟨w, hwe'⟩ : ↥(pieces e)) = φ.symm ⟨1, by omega⟩ :=
          φ.injective (by rw [φ.apply_symm_apply]; exact Fin.ext hj1)
        exact Or.inr (congrArg Subtype.val heq_w)
    · by_cases hik : i.1 = k - 2
      · refine ⟨(ep e).2, (φ.symm ⟨k - 3, by omega⟩).1, fun w hw ↦ ?_⟩
        have hwB := hN_sub_B hw
        by_cases hwH : w ∈ V(H)
        · have hv_att2 : v = (att e).2 := by
            have heq : φ ⟨v, hve⟩ = φ ⟨(att e).2, h2⟩ := Fin.ext (hik.trans hk2.symm)
            exact congrArg Subtype.val (φ.injective heq)
          have hv_ne_att1 : v ≠ (att e).1 := by
            intro h
            have heq : (φ ⟨v, hve⟩).1 = (φ ⟨(att e).1, h1⟩).1 :=
              congrArg (fun x ↦ (φ x).1) (Subtype.ext h)
            omega
          rcases (hpadj e w hwH v hve).mp hw.symm with ⟨_, hv1⟩ | ⟨rfl, _⟩
          · exact (hv_ne_att1 hv1).elim
          · exact Or.inl rfl
        · have hw_union : w ∈ ⋃ e', pieces e' := by rw [hpunion]; exact ⟨hwB, hwH⟩
          rw [Set.mem_iUnion] at hw_union
          obtain ⟨e', hwe'⟩ := hw_union
          have hee' : e = e' := by
            by_contra hne
            exact hpnoP e e' hne v hve w hwe' hw
          subst hee'
          have hadj_path : (pathGraph (k - 1)).Adj i (φ ⟨w, hwe'⟩) :=
            φ.map_rel_iff.mpr hw
          rw [pathGraph_adj] at hadj_path
          have hj1 : (φ ⟨w, hwe'⟩).1 = k - 3 := by omega
          have heq_w : (⟨w, hwe'⟩ : ↥(pieces e)) = φ.symm ⟨k - 3, by omega⟩ :=
            φ.injective (by rw [φ.apply_symm_apply]; exact Fin.ext hj1)
          exact Or.inr (congrArg Subtype.val heq_w)
      · have hi_lt : i.1 < k - 2 := by have := i.isLt; omega
        refine ⟨(φ.symm ⟨i.1 - 1, by omega⟩).1,
          (φ.symm ⟨i.1 + 1, by omega⟩).1, fun w hw ↦ ?_⟩
        have hwB := hN_sub_B hw
        have hwH : w ∉ V(H) := by
          intro hwH
          have hv_ne1 : v ≠ (att e).1 := by
            intro h
            have heq : (φ ⟨v, hve⟩).1 = (φ ⟨(att e).1, h1⟩).1 :=
              congrArg (fun x ↦ (φ x).1) (Subtype.ext h)
            omega
          have hv_ne2 : v ≠ (att e).2 := by
            intro h
            have heq : (φ ⟨v, hve⟩).1 = (φ ⟨(att e).2, h2⟩).1 :=
              congrArg (fun x ↦ (φ x).1) (Subtype.ext h)
            omega
          rcases (hpadj e w hwH v hve).mp hw.symm with ⟨_, hv1⟩ | ⟨_, hv2⟩
          · exact hv_ne1 hv1
          · exact hv_ne2 hv2
        have hw_union : w ∈ ⋃ e', pieces e' := by rw [hpunion]; exact ⟨hwB, hwH⟩
        rw [Set.mem_iUnion] at hw_union
        obtain ⟨e', hwe'⟩ := hw_union
        have hee' : e = e' := by
          by_contra hne
          exact hpnoP e e' hne v hve w hwe' hw
        subst hee'
        have hadj_path : (pathGraph (k - 1)).Adj i (φ ⟨w, hwe'⟩) :=
          φ.map_rel_iff.mpr hw
        rw [pathGraph_adj] at hadj_path
        rcases hadj_path with h | h
        · right
          have heq_w : (⟨w, hwe'⟩ : ↥(pieces e)) = φ.symm ⟨i.1 + 1, by omega⟩ :=
            φ.injective (by rw [φ.apply_symm_apply]; exact Fin.ext (by dsimp; omega))
          exact congrArg Subtype.val heq_w
        · left
          have heq_w : (⟨w, hwe'⟩ : ↥(pieces e)) = φ.symm ⟨i.1 - 1, by omega⟩ :=
            φ.injective (by rw [φ.apply_symm_apply]; exact Fin.ext (by dsimp; omega))
          exact congrArg Subtype.val heq_w
  obtain ⟨a, b, hsub_ab⟩ := h_exists_pair
  have hpair_le : ({a, b} : Set V).ncard ≤ 2 := (Set.ncard_insert_le a {b}).trans (by simp)
  exact (Set.ncard_le_ncard hsub_ab (Set.toFinite _)).trans hpair_le

private theorem neighborSet_subset_of_mem_induce {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} {D : Set ↥S} (hD : IsNontrivialBlock (G.induce S) D)
    {B : Set V} (hB : G.IsBlock B) {k : ℕ} {β : Type*} {H : Graph V β}
    (hsub : IsSub G B k H) (hHcut : ∀ x ∈ cutVerticesIn G B, x ∈ V(H))
    {v : ↥D} (hvB : v.1.1 ∈ B) (hvH : v.1.1 ∉ V(H)) :
    G.neighborSet v.1.1 ⊆ Subtype.val '' D := by
  have hle2 := neighborSet_ncard_le_two_of_isSub hB hsub hHcut hvB hvH
  have hge2 := two_le_ncard_neighborSet_of_nontrivialBlock hD v
  let ι : ↥D → V := fun w ↦ w.1.1
  have hι_inj : Function.Injective ι := fun a b h ↦ Subtype.ext (Subtype.ext h)
  let N_D : Set V := ι '' ((G.induce S).induce D).neighborSet v
  have hN_sub : N_D ⊆ G.neighborSet v.1.1 := by
    rintro _ ⟨w, hw, rfl⟩
    exact hw
  have hN_card : N_D.ncard = (((G.induce S).induce D).neighborSet v).ncard :=
    Set.ncard_image_of_injective _ hι_inj
  have hN_eq : N_D = G.neighborSet v.1.1 :=
    Set.eq_of_subset_of_ncard_le hN_sub (by omega) (Set.toFinite _)
  rw [← hN_eq]
  rintro _ ⟨w, _, rfl⟩
  exact ⟨w.1, w.2, rfl⟩

/-! ### Main hereditary theorem -/

/-- The structural class $\mathcal{H}_k$ is hereditary under taking induced subgraphs for
$k \ge 3$ (Section 3, lines 349–351). -/
theorem inClassH_induce {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : InClassH G k) (S : Set V) : InClassH (G.induce S) k := by
  classical
  rw [inClassH_def]
  let F := G.induce S
  intro D hD
  let D_G : Set V := Subtype.val '' D
  let eD : F.induce D ≃g G.induce D_G :=
    { toFun := fun v ↦ ⟨v.1.1, v.1, v.2, rfl⟩
      invFun := fun v ↦ ⟨⟨v.1, v.2.choose_spec.2 ▸ v.2.choose.2⟩, by
        have h : v.2.choose = ⟨v.1, v.2.choose_spec.2 ▸ v.2.choose.2⟩ :=
          Subtype.ext v.2.choose_spec.2
        exact h ▸ v.2.choose_spec.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hD_conn : (G.induce D_G).Connected := eD.connected_iff.mp hD.isBlock.connected
  have hD_nocut : ∀ v, ¬ (G.induce D_G).IsCutVertex v := fun v hv ↦ by
    have hv' : (G.induce D_G).IsCutVertex (eD (eD.symm v)) := by rwa [eD.apply_symm_apply]
    exact hD.isBlock.not_isCutVertex (eD.symm v) ((iso_isCutVertex_iff' eD (eD.symm v)).mp hv')
  obtain ⟨B, hB, hDB⟩ := exists_isBlock_superset hD_conn hD_nocut
  have hD_card : D.ncard = D_G.ncard :=
    (Set.ncard_image_of_injective D Subtype.coe_injective).symm
  have hB_nt : IsNontrivialBlock G B := by
    refine (isNontrivialBlock_def G B).mpr ⟨hB, ?_⟩
    have hle := Set.ncard_le_ncard hDB (Set.toFinite B)
    have h3 := hD.three_le_ncard
    omega
  rcases (inClassH_def G k).mp hG B hB_nt with
      ⟨hEnd, hBk⟩ | ⟨hBk, hm, hsmall⟩ | ⟨H, hsub, hHcut⟩
  · -- Cases (i) and (ii) combined via `small_region_iff`
    obtain ⟨r, hrB, hU_card, _, hU_bdry⟩ :=
      (small_region_iff hB k).mp (Or.inl ⟨hEnd, hBk⟩)
    let U := B ∪ ⋃ x ∈ cutVerticesIn G B \ {r}, attachmentSet G B x
    have hsub_or : ∃ z ∈ D,
        Subtype.val '' (D ∪ ⋃ x ∈ cutVerticesIn F D \ {z}, attachmentSet F D x) ⊆ U := by
      by_cases hr_comp : r ∈ Subtype.val '' componentOfBlock F D
      · obtain ⟨r₀, hr₀_comp, hr₀_val⟩ := hr_comp
        by_cases hr₀D : r₀ ∈ D
        · refine ⟨r₀, hr₀D, ?_⟩
          rintro _ ⟨w, hw, rfl⟩
          rcases hw with hwD | hwS
          · exact Or.inl (hDB ⟨w, hwD, rfl⟩)
          · simp only [Set.mem_iUnion, exists_prop] at hwS
            obtain ⟨x, ⟨hx_cut, hxr⟩, hw_att⟩ := hwS
            have hxD : x ∈ D := cutVerticesIn_subset F D hx_cut
            obtain ⟨p⟩ :=
              (attachmentSet_union_singleton_connected hD.isBlock hxD).preconnected
                ⟨x, Or.inr rfl⟩ ⟨w, Or.inl hw_att⟩
            let pF : F.Walk x w := p.map (Embedding.induce (attachmentSet F D x ∪ {x})).toHom
            have hr₀_not_pF : r₀ ∉ pF.support := by
              intro hmem
              change r₀ ∈ (p.map (Embedding.induce _).toHom).support at hmem
              rw [Walk.support_map, List.mem_map] at hmem
              obtain ⟨y, _, hy⟩ := hmem
              change y.1 = r₀ at hy
              rcases y.2 with hy_att | hy_x
              · exact attachmentSet_disjoint_block.le_bot ⟨hy ▸ hy_att, hr₀D⟩
              · rw [Set.mem_singleton_iff] at hy_x
                exact hxr (Set.mem_singleton_iff.mpr (hy_x.symm.trans hy))
            let pG : G.Walk x.1 w.1 := pF.map (Embedding.induce S).toHom
            have hr_not_pG : r ∉ pG.support := by
              intro hmem
              change r ∈ (pF.map (Embedding.induce S).toHom).support at hmem
              rw [Walk.support_map, List.mem_map] at hmem
              obtain ⟨y, hy, hyr⟩ := hmem
              exact hr₀_not_pF (Subtype.ext (hyr.trans hr₀_val.symm) ▸ hy)
            have hxU : x.1 ∈ U \ {r} :=
              ⟨Or.inl (hDB ⟨x, hxD, rfl⟩),
                fun h ↦ hxr (Set.mem_singleton_iff.mpr
                  (Subtype.ext (h.trans hr₀_val.symm)))⟩
            exact (walk_mem_sdiff_of_bdry hU_bdry hxU pG hr_not_pG).1
        · obtain ⟨z, hz_cut, hr₀_att⟩ :=
            exists_cutVertex_mem_attachmentSet_of_mem_componentOfBlock_sdiff hD.isBlock
              ⟨hr₀_comp, hr₀D⟩
          have hzD : z ∈ D := cutVerticesIn_subset F D hz_cut
          refine ⟨z, hzD, ?_⟩
          rintro _ ⟨w, hw, rfl⟩
          rcases hw with hwD | hwS
          · exact Or.inl (hDB ⟨w, hwD, rfl⟩)
          · simp only [Set.mem_iUnion, exists_prop] at hwS
            obtain ⟨x, ⟨hx_cut, hxz⟩, hw_att⟩ := hwS
            have hxD : x ∈ D := cutVerticesIn_subset F D hx_cut
            obtain ⟨p⟩ :=
              (attachmentSet_union_singleton_connected hD.isBlock hxD).preconnected
                ⟨x, Or.inr rfl⟩ ⟨w, Or.inl hw_att⟩
            let pF : F.Walk x w := p.map (Embedding.induce (attachmentSet F D x ∪ {x})).toHom
            have hr₀_not_pF : r₀ ∉ pF.support := by
              intro hmem
              change r₀ ∈ (p.map (Embedding.induce _).toHom).support at hmem
              rw [Walk.support_map, List.mem_map] at hmem
              obtain ⟨y, _, hy⟩ := hmem
              change y.1 = r₀ at hy
              rcases y.2 with hy_att | hy_x
              · exact (attachmentSet_pairwise_disjoint hD.isBlock hxD hzD hxz).le_bot
                  ⟨hy ▸ hy_att, hr₀_att⟩
              · rw [Set.mem_singleton_iff] at hy_x
                exact hr₀D (hy.symm.trans hy_x ▸ hxD)
            let pG : G.Walk x.1 w.1 := pF.map (Embedding.induce S).toHom
            have hr_not_pG : r ∉ pG.support := by
              intro hmem
              change r ∈ (pF.map (Embedding.induce S).toHom).support at hmem
              rw [Walk.support_map, List.mem_map] at hmem
              obtain ⟨y, hy, hyr⟩ := hmem
              exact hr₀_not_pF (Subtype.ext (hyr.trans hr₀_val.symm) ▸ hy)
            have hxU : x.1 ∈ U \ {r} :=
              ⟨Or.inl (hDB ⟨x, hxD, rfl⟩),
                fun h ↦ hr₀D (Subtype.ext (h.trans hr₀_val.symm) ▸ hxD)⟩
            exact (walk_mem_sdiff_of_bdry hU_bdry hxU pG hr_not_pG).1
      · obtain ⟨z, hzD⟩ := hD.isBlock.nonempty
        refine ⟨z, hzD, ?_⟩
        rintro _ ⟨w, hw, rfl⟩
        have hw_comp : w ∈ componentOfBlock F D := by
          rcases hw with hwD | hwS
          · exact block_subset_componentOfBlock hwD
          · simp only [Set.mem_iUnion, exists_prop] at hwS
            obtain ⟨_, _, hw_att⟩ := hwS
            exact (attachmentSet_subset_componentOfBlock hw_att).1
        obtain ⟨d, hdD, ⟨p⟩⟩ := mem_componentOfBlock_iff.mp hw_comp
        let pG : G.Walk d.1 w.1 := p.map (Embedding.induce S).toHom
        have hr_not_pG : r ∉ pG.support := by
          intro hmem
          change r ∈ (p.map (Embedding.induce S).toHom).support at hmem
          rw [Walk.support_map, List.mem_map] at hmem
          obtain ⟨y, hy, rfl⟩ := hmem
          exact hr_comp ⟨y, mem_componentOfBlock_iff.mpr
            ⟨d, hdD, (p.takeUntil y hy).reachable⟩, rfl⟩
        have hd_not_r : d.1 ≠ r := fun h ↦
          hr_comp ⟨d, block_subset_componentOfBlock hdD, h⟩
        have hdU : d.1 ∈ U \ {r} := ⟨Or.inl (hDB ⟨d, hdD, rfl⟩), hd_not_r⟩
        exact (walk_mem_sdiff_of_bdry hU_bdry hdU pG hr_not_pG).1
    obtain ⟨z, hzD, hsub_U⟩ := hsub_or
    have hcard_le :
        (D ∪ ⋃ x ∈ cutVerticesIn F D \ {z}, attachmentSet F D x).ncard ≤ k := by
      rw [← Set.ncard_image_of_injective _ Subtype.coe_injective]
      exact (Set.ncard_le_ncard hsub_U (Set.toFinite U)).trans hU_card
    rcases small_of_union_ncard_le hD.isBlock hzD hcard_le with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  · obtain ⟨r, hrB, hU_card, _, hU_bdry⟩ :=
      (small_region_iff hB k).mp (Or.inr ⟨hBk, hm, hsmall⟩)
    let U := B ∪ ⋃ x ∈ cutVerticesIn G B \ {r}, attachmentSet G B x
    have hsub_or : ∃ z ∈ D,
        Subtype.val '' (D ∪ ⋃ x ∈ cutVerticesIn F D \ {z}, attachmentSet F D x) ⊆ U := by
      by_cases hr_comp : r ∈ Subtype.val '' componentOfBlock F D
      · obtain ⟨r₀, hr₀_comp, hr₀_val⟩ := hr_comp
        by_cases hr₀D : r₀ ∈ D
        · refine ⟨r₀, hr₀D, ?_⟩
          rintro _ ⟨w, hw, rfl⟩
          rcases hw with hwD | hwS
          · exact Or.inl (hDB ⟨w, hwD, rfl⟩)
          · simp only [Set.mem_iUnion, exists_prop] at hwS
            obtain ⟨x, ⟨hx_cut, hxr⟩, hw_att⟩ := hwS
            have hxD : x ∈ D := cutVerticesIn_subset F D hx_cut
            obtain ⟨p⟩ :=
              (attachmentSet_union_singleton_connected hD.isBlock hxD).preconnected
                ⟨x, Or.inr rfl⟩ ⟨w, Or.inl hw_att⟩
            let pF : F.Walk x w := p.map (Embedding.induce (attachmentSet F D x ∪ {x})).toHom
            have hr₀_not_pF : r₀ ∉ pF.support := by
              intro hmem
              change r₀ ∈ (p.map (Embedding.induce _).toHom).support at hmem
              rw [Walk.support_map, List.mem_map] at hmem
              obtain ⟨y, _, hy⟩ := hmem
              change y.1 = r₀ at hy
              rcases y.2 with hy_att | hy_x
              · exact attachmentSet_disjoint_block.le_bot ⟨hy ▸ hy_att, hr₀D⟩
              · rw [Set.mem_singleton_iff] at hy_x
                exact hxr (Set.mem_singleton_iff.mpr (hy_x.symm.trans hy))
            let pG : G.Walk x.1 w.1 := pF.map (Embedding.induce S).toHom
            have hr_not_pG : r ∉ pG.support := by
              intro hmem
              change r ∈ (pF.map (Embedding.induce S).toHom).support at hmem
              rw [Walk.support_map, List.mem_map] at hmem
              obtain ⟨y, hy, hyr⟩ := hmem
              exact hr₀_not_pF (Subtype.ext (hyr.trans hr₀_val.symm) ▸ hy)
            have hxU : x.1 ∈ U \ {r} :=
              ⟨Or.inl (hDB ⟨x, hxD, rfl⟩),
                fun h ↦ hxr (Set.mem_singleton_iff.mpr
                  (Subtype.ext (h.trans hr₀_val.symm)))⟩
            exact (walk_mem_sdiff_of_bdry hU_bdry hxU pG hr_not_pG).1
        · obtain ⟨z, hz_cut, hr₀_att⟩ :=
            exists_cutVertex_mem_attachmentSet_of_mem_componentOfBlock_sdiff hD.isBlock
              ⟨hr₀_comp, hr₀D⟩
          have hzD : z ∈ D := cutVerticesIn_subset F D hz_cut
          refine ⟨z, hzD, ?_⟩
          rintro _ ⟨w, hw, rfl⟩
          rcases hw with hwD | hwS
          · exact Or.inl (hDB ⟨w, hwD, rfl⟩)
          · simp only [Set.mem_iUnion, exists_prop] at hwS
            obtain ⟨x, ⟨hx_cut, hxz⟩, hw_att⟩ := hwS
            have hxD : x ∈ D := cutVerticesIn_subset F D hx_cut
            obtain ⟨p⟩ :=
              (attachmentSet_union_singleton_connected hD.isBlock hxD).preconnected
                ⟨x, Or.inr rfl⟩ ⟨w, Or.inl hw_att⟩
            let pF : F.Walk x w := p.map (Embedding.induce (attachmentSet F D x ∪ {x})).toHom
            have hr₀_not_pF : r₀ ∉ pF.support := by
              intro hmem
              change r₀ ∈ (p.map (Embedding.induce _).toHom).support at hmem
              rw [Walk.support_map, List.mem_map] at hmem
              obtain ⟨y, _, hy⟩ := hmem
              change y.1 = r₀ at hy
              rcases y.2 with hy_att | hy_x
              · exact (attachmentSet_pairwise_disjoint hD.isBlock hxD hzD hxz).le_bot
                  ⟨hy ▸ hy_att, hr₀_att⟩
              · rw [Set.mem_singleton_iff] at hy_x
                exact hr₀D (hy.symm.trans hy_x ▸ hxD)
            let pG : G.Walk x.1 w.1 := pF.map (Embedding.induce S).toHom
            have hr_not_pG : r ∉ pG.support := by
              intro hmem
              change r ∈ (pF.map (Embedding.induce S).toHom).support at hmem
              rw [Walk.support_map, List.mem_map] at hmem
              obtain ⟨y, hy, hyr⟩ := hmem
              exact hr₀_not_pF (Subtype.ext (hyr.trans hr₀_val.symm) ▸ hy)
            have hxU : x.1 ∈ U \ {r} :=
              ⟨Or.inl (hDB ⟨x, hxD, rfl⟩),
                fun h ↦ hr₀D (Subtype.ext (h.trans hr₀_val.symm) ▸ hxD)⟩
            exact (walk_mem_sdiff_of_bdry hU_bdry hxU pG hr_not_pG).1
      · obtain ⟨z, hzD⟩ := hD.isBlock.nonempty
        refine ⟨z, hzD, ?_⟩
        rintro _ ⟨w, hw, rfl⟩
        have hw_comp : w ∈ componentOfBlock F D := by
          rcases hw with hwD | hwS
          · exact block_subset_componentOfBlock hwD
          · simp only [Set.mem_iUnion, exists_prop] at hwS
            obtain ⟨_, _, hw_att⟩ := hwS
            exact (attachmentSet_subset_componentOfBlock hw_att).1
        obtain ⟨d, hdD, ⟨p⟩⟩ := mem_componentOfBlock_iff.mp hw_comp
        let pG : G.Walk d.1 w.1 := p.map (Embedding.induce S).toHom
        have hr_not_pG : r ∉ pG.support := by
          intro hmem
          change r ∈ (p.map (Embedding.induce S).toHom).support at hmem
          rw [Walk.support_map, List.mem_map] at hmem
          obtain ⟨y, hy, rfl⟩ := hmem
          exact hr_comp ⟨y, mem_componentOfBlock_iff.mpr
            ⟨d, hdD, (p.takeUntil y hy).reachable⟩, rfl⟩
        have hd_not_r : d.1 ≠ r := fun h ↦
          hr_comp ⟨d, block_subset_componentOfBlock hdD, h⟩
        have hdU : d.1 ∈ U \ {r} := ⟨Or.inl (hDB ⟨d, hdD, rfl⟩), hd_not_r⟩
        exact (walk_mem_sdiff_of_bdry hU_bdry hdU pG hr_not_pG).1
    obtain ⟨z, hzD, hsub_U⟩ := hsub_or
    have hcard_le :
        (D ∪ ⋃ x ∈ cutVerticesIn F D \ {z}, attachmentSet F D x).ncard ≤ k := by
      rw [← Set.ncard_image_of_injective _ Subtype.coe_injective]
      exact (Set.ncard_le_ncard hsub_U (Set.toFinite U)).trans hU_card
    rcases small_of_union_ncard_le hD.isBlock hzD hcard_le with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  · -- Case (iii): B = Sub_k(H)
    right; right
    rcases (isSub_def G B k H).mp hsub with
      ⟨_, hVB, pieces, ep, att, hpsub, hpcard, hppath, hpdisj, hpunion, hplink, hpadj,
        hpnoV, hpnoP⟩
    have hpiece_full : ∀ e : E(H), (pieces e ∩ D_G).Nonempty →
        pieces e ⊆ D_G ∧ (ep e).1 ∈ D_G ∧ (ep e).2 ∈ D_G := by
      intro e ⟨v₀, hv₀p, hv₀D⟩
      obtain ⟨φ, h1, h2, h0, hk2⟩ := hppath e
      let p : Fin (k - 1) → V := fun i ↦ (φ.symm i).1
      have hp_mem : ∀ i : Fin (k - 1), p i ∈ pieces e := fun i ↦ (φ.symm i).2
      have hstep : ∀ i : Fin (k - 1), p i ∈ D_G →
          ∀ j : Fin (k - 1), (pathGraph (k - 1)).Adj i j → p j ∈ D_G := by
        intro i hiD j hij
        obtain ⟨u, huD, hu_eq⟩ := hiD
        have huB : u.1 ∈ B := hDB ⟨u, huD, rfl⟩
        have huH : u.1 ∉ V(H) := hu_eq.symm ▸ (hpsub e (hp_mem i)).2
        have hN := neighborSet_subset_of_mem_induce hD hB hsub hHcut (v := ⟨u, huD⟩) huB huH
        apply hN
        change G.Adj u.1 (φ.symm j).1
        rw [hu_eq]
        exact (φ.symm.map_rel_iff).mpr hij
      have hup : ∀ (n : ℕ) (hn : n < k - 1) (m : ℕ) (hm_le : n ≤ m) (hm : m < k - 1),
          p ⟨n, hn⟩ ∈ D_G → p ⟨m, hm⟩ ∈ D_G := by
        intro n hn m hnm hm hpn
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
        induction d with
        | zero => simpa using hpn
        | succ d ih =>
          have hprev := ih (by omega) (by omega)
          refine hstep ⟨n + d, by omega⟩ hprev ⟨n + (d + 1), hm⟩ ?_
          rw [pathGraph_adj]
          left; dsimp; omega
      have hdn : ∀ (n : ℕ) (hn : n < k - 1) (m : ℕ) (hm_le : m ≤ n),
          p ⟨n, hn⟩ ∈ D_G → p ⟨m, by omega⟩ ∈ D_G := by
        intro n hn m hmn hpn
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
        revert hn hpn
        induction d with
        | zero => intro hn hpn; simpa using hpn
        | succ d ih =>
          intro hn hpn
          have hmid : p ⟨m + d, by omega⟩ ∈ D_G := by
            refine hstep ⟨m + (d + 1), hn⟩ hpn ⟨m + d, by omega⟩ ?_
            rw [pathGraph_adj]
            right; dsimp; omega
          exact ih (by omega) (by omega) hmid
      let i₀ : Fin (k - 1) := φ ⟨v₀, hv₀p⟩
      have hi₀_mem : p i₀ ∈ D_G := by
        have : p i₀ = v₀ := by simp [p, i₀]
        rw [this]; exact hv₀D
      have hall_fin : ∀ i : Fin (k - 1), p i ∈ D_G := by
        intro i
        rcases le_total i₀.1 i.1 with hle | hle
        · exact hup i₀.1 i₀.isLt i.1 hle i.isLt hi₀_mem
        · exact hdn i₀.1 i₀.isLt i.1 hle hi₀_mem
      have hpieces_sub : pieces e ⊆ D_G := by
        intro w hw
        have hw_eq : w = p (φ ⟨w, hw⟩) := by simp [p]
        rw [hw_eq]
        exact hall_fin (φ ⟨w, hw⟩)
      have hatt1_D : (att e).1 ∈ D_G := hpieces_sub h1
      have hatt2_D : (att e).2 ∈ D_G := hpieces_sub h2
      obtain ⟨u₁, hu₁D, hu₁_eq⟩ := hatt1_D
      obtain ⟨u₂, hu₂D, hu₂_eq⟩ := hatt2_D
      have hN1 := neighborSet_subset_of_mem_induce hD hB hsub hHcut (v := ⟨u₁, hu₁D⟩)
        (hDB ⟨u₁, hu₁D, rfl⟩) (hu₁_eq.symm ▸ (hpsub e h1).2)
      have hN2 := neighborSet_subset_of_mem_induce hD hB hsub hHcut (v := ⟨u₂, hu₂D⟩)
        (hDB ⟨u₂, hu₂D, rfl⟩) (hu₂_eq.symm ▸ (hpsub e h2).2)
      have hep1_adj : G.Adj (att e).1 (ep e).1 :=
        ((hpadj e (ep e).1 (hplink e).left_mem (att e).1 h1).mpr (Or.inl ⟨rfl, rfl⟩)).symm
      have hep2_adj : G.Adj (att e).2 (ep e).2 :=
        ((hpadj e (ep e).2 (hplink e).right_mem (att e).2 h2).mpr (Or.inr ⟨rfl, rfl⟩)).symm
      exact ⟨hpieces_sub, hN1 (hu₁_eq.symm ▸ hep1_adj), hN2 (hu₂_eq.symm ▸ hep2_adj)⟩
    let HD : Graph ↥S V :=
      { vertexSet := {u : ↥S | u.1 ∈ V(H) ∧ u ∈ D}
        edgeSet := {e ∈ E(H) | ∃ h : e ∈ E(H), (pieces ⟨e, h⟩ ∩ D_G).Nonempty}
        IsLink := fun e u v ↦ u ∈ D ∧ v ∈ D ∧
          ∃ h : e ∈ E(H), (pieces ⟨e, h⟩ ∩ D_G).Nonempty ∧ H.IsLink e u.1 v.1
        isLink_symm := fun _ _ ↦
          ⟨fun _ _ ⟨hu, hv, he, hne, hl⟩ ↦ ⟨hv, hu, he, hne, hl.symm⟩⟩
        eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _
            ⟨_, _, _, _, hl₁⟩ ⟨_, _, _, _, hl₂⟩ ↦ by
          rcases H.eq_or_eq_of_isLink_of_isLink hl₁ hl₂ with h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
        edge_mem_iff_exists_isLink := fun e ↦ by
          constructor
          · rintro ⟨he, he', hne⟩
            obtain ⟨u₁, hu₁D, hu₁_eq⟩ := (hpiece_full ⟨e, he'⟩ hne).2.1
            obtain ⟨u₂, hu₂D, hu₂_eq⟩ := (hpiece_full ⟨e, he'⟩ hne).2.2
            have hl := hplink ⟨e, he'⟩
            rw [← hu₁_eq, ← hu₂_eq] at hl
            exact ⟨u₁, u₂, hu₁D, hu₂D, he', hne, hl⟩
          · rintro ⟨_, _, _, _, he', hne, _⟩
            exact ⟨he', he', hne⟩
        left_mem_of_isLink := fun _ _ _ ⟨huD, _, _, _, hl⟩ ↦ ⟨hl.left_mem, huD⟩ }
    let toE : E(HD) → E(H) := fun e ↦ ⟨e.1, e.2.1⟩
    have htoE_inj : Function.Injective toE := fun a b h ↦
      Subtype.ext (show a.1 = b.1 from congrArg (Subtype.val : E(H) → V) h)
    let epD : E(HD) → ↥S × ↥S := fun e ↦
      (⟨(ep (toE e)).1, by
          obtain ⟨u₁, _, hu₁⟩ := (hpiece_full (toE e) e.2.2.2).2.1
          exact hu₁ ▸ u₁.2⟩,
       ⟨(ep (toE e)).2, by
          obtain ⟨u₂, _, hu₂⟩ := (hpiece_full (toE e) e.2.2.2).2.2
          exact hu₂ ▸ u₂.2⟩)
    have hsubD : IsSub F D k HD := by
      refine (isSub_def F D k HD).mpr ⟨hk, fun u hu ↦ hu.2,
        fun e ↦ {z : ↥S | z.1 ∈ pieces (toE e)},
        epD,
        fun e ↦ (⟨(att (toE e)).1, by
            obtain ⟨u₁, _, hu₁⟩ := (hpiece_full (toE e) e.2.2.2).1
              (hppath (toE e)).choose_spec.choose
            exact hu₁ ▸ u₁.2⟩,
          ⟨(att (toE e)).2, by
            obtain ⟨u₂, _, hu₂⟩ := (hpiece_full (toE e) e.2.2.2).1
              (hppath (toE e)).choose_spec.choose_spec.choose
            exact hu₂ ▸ u₂.2⟩),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e z hz
        obtain ⟨u, huD, hu_eq⟩ := (hpiece_full (toE e) e.2.2.2).1 hz
        have huz : u = z := Subtype.ext hu_eq
        exact ⟨huz ▸ huD, fun hzV ↦ (hpsub (toE e) hz).2 hzV.1⟩
      · intro e
        have hfull := (hpiece_full (toE e) e.2.2.2).1
        have himg : Subtype.val '' {z : ↥S | z.1 ∈ pieces (toE e)} = pieces (toE e) := by
          ext w
          simp only [Set.mem_image, Subtype.exists, Set.mem_ofPred_eq, exists_and_right,
            exists_eq_right]
          constructor
          · rintro ⟨_, hw⟩; exact hw
          · intro hw
            obtain ⟨u, _, hu_eq⟩ := hfull hw
            exact ⟨hu_eq ▸ u.2, hw⟩
        obtain ⟨_, hcard⟩ := hpcard (toE e)
        exact ⟨Set.toFinite _, by
          rw [← himg, Set.ncard_image_of_injective _ Subtype.coe_injective] at hcard
          exact hcard⟩
      · intro e
        obtain ⟨φ, h1, h2, h0, hk2⟩ := hppath (toE e)
        have hfull := (hpiece_full (toE e) e.2.2.2).1
        let eP : F.induce {z : ↥S | z.1 ∈ pieces (toE e)} ≃g G.induce (pieces (toE e)) :=
          { toFun := fun v ↦ ⟨v.1.1, v.2⟩
            invFun := fun v ↦ ⟨⟨v.1, by
              obtain ⟨u, _, hu⟩ := hfull v.2
              exact hu ▸ u.2⟩, v.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := Iff.rfl }
        refine ⟨eP.trans φ, h1, h2, h0, hk2⟩
      · intro e₁ e₂ hne
        rw [Set.disjoint_left]
        intro z hz₁ hz₂
        exact (hpdisj (fun h ↦ hne (htoE_inj h))).le_bot ⟨hz₁, hz₂⟩
      · ext z
        simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨e, hz⟩
          obtain ⟨u, huD, hu_eq⟩ := (hpiece_full (toE e) e.2.2.2).1 hz
          have huz : u = z := Subtype.ext hu_eq
          exact ⟨huz ▸ huD, fun hzV ↦ (hpsub (toE e) hz).2 hzV.1⟩
        · rintro ⟨hzD, hzV⟩
          have hzB : z.1 ∈ B := hDB ⟨z, hzD, rfl⟩
          have hzH : z.1 ∉ V(H) := fun h ↦ hzV ⟨h, hzD⟩
          have hz_union : z.1 ∈ ⋃ e, pieces e := by rw [hpunion]; exact ⟨hzB, hzH⟩
          rw [Set.mem_iUnion] at hz_union
          obtain ⟨e, hze⟩ := hz_union
          have hne : (pieces e ∩ D_G).Nonempty := ⟨z.1, hze, z, hzD, rfl⟩
          exact ⟨⟨e.1, e.2, e.2, hne⟩, hze⟩
      · intro e
        obtain ⟨u₁, hu₁D, hu₁_eq⟩ := (hpiece_full (toE e) e.2.2.2).2.1
        obtain ⟨u₂, hu₂D, hu₂_eq⟩ := (hpiece_full (toE e) e.2.2.2).2.2
        have h1eq : (epD e).1 = u₁ := Subtype.ext hu₁_eq.symm
        have h2eq : (epD e).2 = u₂ := Subtype.ext hu₂_eq.symm
        exact ⟨h1eq ▸ hu₁D, h2eq ▸ hu₂D, e.2.1, e.2.2.2, hplink (toE e)⟩
      · intro e w hw z hz
        change G.Adj w.1 z.1 ↔ _
        simpa [epD, Subtype.ext_iff] using hpadj (toE e) w.1 hw.1 z.1 hz
      · intro u hu v hv
        exact hpnoV u.1 hu.1 v.1 hv.1
      · intro e₁ e₂ hne z₁ hz₁ z₂ hz₂
        exact hpnoP (toE e₁) (toE e₂) (fun h ↦ hne (htoE_inj h)) z₁.1 hz₁ z₂.1 hz₂
    obtain ⟨H', hsub', hVeq, _, _⟩ := hsubD.exists_edgeType_self
    refine ⟨H', hsub', fun x hx ↦ ?_⟩
    rw [hVeq]
    refine ⟨?_, cutVerticesIn_subset F D hx⟩
    by_contra hxH
    have hxB : x.1 ∈ B := hDB ⟨x, cutVerticesIn_subset F D hx, rfl⟩
    have hle2 := neighborSet_ncard_le_two_of_isSub hB hsub hHcut hxB hxH
    obtain ⟨y, hy_att, hxy⟩ := exists_adj_attachmentSet_of_mem_cutVerticesIn hD.isBlock hx
    have hyD : y ∉ D := fun hy ↦ attachmentSet_disjoint_block.le_bot ⟨hy_att, hy⟩
    have hge2 :=
      two_le_ncard_neighborSet_of_nontrivialBlock hD ⟨x, cutVerticesIn_subset F D hx⟩
    let ι : ↥D → ↥S := Subtype.val
    let ND : Set ↥S := ι '' ((F.induce D).neighborSet ⟨x, cutVerticesIn_subset F D hx⟩)
    have hND_sub : ND ⊆ F.neighborSet x := by rintro _ ⟨w, hw, rfl⟩; exact hw
    have hND_card : ND.ncard =
        (((G.induce S).induce D).neighborSet ⟨x, cutVerticesIn_subset F D hx⟩).ncard :=
      Set.ncard_image_of_injective _ Subtype.coe_injective
    have hy_not_ND : y ∉ ND := by
      rintro ⟨w, _, rfl⟩
      exact hyD w.2
    have hinsert_sub : insert y ND ⊆ F.neighborSet x := Set.insert_subset hxy hND_sub
    have hF_ge3 : 3 ≤ (F.neighborSet x).ncard := by
      have h_le := Set.ncard_le_ncard hinsert_sub (Set.toFinite (F.neighborSet x))
      rw [Set.ncard_insert_of_notMem hy_not_ND (Set.toFinite ND), hND_card] at h_le
      omega
    have himg_sub : Subtype.val '' F.neighborSet x ⊆ G.neighborSet x.1 := by
      rintro _ ⟨w, hw, rfl⟩; exact hw
    have hG_ge3 : 3 ≤ (G.neighborSet x.1).ncard := by
      have h_le := Set.ncard_le_ncard himg_sub (Set.toFinite _)
      rw [Set.ncard_image_of_injective _ Subtype.coe_injective] at h_le
      omega
    omega

end

end Papers.arxiv_2611_11207
