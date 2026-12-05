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

public import Papers.arxiv_2611_11207.NecessitySubdivision

import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Necessity Subdivision Step for Non-2-Regular Large Nontrivial Blocks

This module proves the non-2-regular case of `necessity_large_block` (Section 3, lines 343–345
of `arXiv:2611.11207v1`) and combines it with `necessity_large_block_two_reg` to obtain
`necessity_large_block` and the full necessity theorem `inClassJ_subseteq_inClassH`.

## Source correspondence

- `K-E-theorem_for_trees.tex`, Section 3 (lines 339–345,
  decomposition into maximal degree-2 paths between degree-`≥ 3` vertices and completion of
  $\mathcal{J}_k \subseteq \mathcal{H}_k$), `arXiv:2611.11207v1`.
-/

namespace Papers.arxiv_2611_11207

open SimpleGraph
open scoped Graph

public section

/-! ### Branch Vertices and Degree-2 Step Helpers -/

/-- A vertex in `B` is a branch vertex if its degree in `G` is at least `3`. -/
def isBranch {V : Type*} (G : SimpleGraph V) (B : Set V) (u : ↥B) : Prop :=
  3 ≤ (G.neighborSet u.1).ncard

@[simp]
theorem isBranch_iff {V : Type*} (G : SimpleGraph V) (B : Set V) (u : ↥B) :
    isBranch G B u ↔ 3 ≤ (G.neighborSet u.1).ncard := Iff.rfl

lemma two_le_ncard_neighborSet_induce {V : Type*} [Finite V] {G : SimpleGraph V}
    {B : Set V} (hvc : (G.induce B).IsVertexConnected 2) (u : ↥B) :
    2 ≤ ((G.induce B).neighborSet u).ncard :=
  two_le_degree_of_isVertexConnected_two hvc u

private lemma induce_neighborSet_le_G_neighborSet {V : Type*} [Finite V] (G : SimpleGraph V)
    {B : Set V} (u : ↥B) :
    ((G.induce B).neighborSet u).ncard ≤ (G.neighborSet u.1).ncard := by
  have himg : Subtype.val '' (G.induce B).neighborSet u ⊆ G.neighborSet u.1 := by
    rintro _ ⟨w, hw, rfl⟩
    exact hw
  rw [← Set.ncard_image_of_injective _ Subtype.coe_injective]
  exact Set.ncard_le_ncard himg (Set.toFinite _)

lemma not_isBranch_deg_eq_two {V : Type*} [Finite V] {G : SimpleGraph V}
    {B : Set V} (hvc : (G.induce B).IsVertexConnected 2) {u : ↥B}
    (hu : ¬ isBranch G B u) :
    ((G.induce B).neighborSet u).ncard = 2 ∧
    (G.neighborSet u.1).ncard = 2 ∧
    Subtype.val '' (G.induce B).neighborSet u = G.neighborSet u.1 := by
  have h2 := two_le_ncard_neighborSet_induce hvc u
  have hle := induce_neighborSet_le_G_neighborSet G u
  have hlt : (G.neighborSet u.1).ncard ≤ 2 := by dsimp [isBranch] at hu; omega
  have heq1 : ((G.induce B).neighborSet u).ncard = 2 := by omega
  have heq2 : (G.neighborSet u.1).ncard = 2 := by omega
  have himg_sub : Subtype.val '' (G.induce B).neighborSet u ⊆ G.neighborSet u.1 := by
    rintro _ ⟨w, hw, rfl⟩; exact hw
  have himg_card : (Subtype.val '' (G.induce B).neighborSet u).ncard = 2 := by
    rw [Set.ncard_image_of_injective _ Subtype.coe_injective, heq1]
  have himg_eq : Subtype.val '' (G.induce B).neighborSet u = G.neighborSet u.1 :=
    Set.eq_of_subset_of_ncard_le himg_sub (by omega) (Set.toFinite _)
  exact ⟨heq1, heq2, himg_eq⟩

private lemma adj_mem_block_of_not_isBranch {V : Type*} [Finite V] {G : SimpleGraph V}
    {B : Set V} (hvc : (G.induce B).IsVertexConnected 2) {u : ↥B}
    (hu : ¬ isBranch G B u) {w : V} (huw : G.Adj u.1 w) : w ∈ B := by
  have hmem : w ∈ Subtype.val '' (G.induce B).neighborSet u := by
    rw [(not_isBranch_deg_eq_two hvc hu).2.2]
    exact huw
  obtain ⟨z, _, rfl⟩ := hmem
  exact z.2

lemma isBranch_of_mem_cutVerticesIn {V : Type*} [Finite V] {G : SimpleGraph V}
    {B : Set V} (hB : IsNontrivialBlock G B) {x : V} (hx : x ∈ cutVerticesIn G B) :
    ∃ hxB : x ∈ B, isBranch G B ⟨x, hxB⟩ := by
  have hvc := hB.isVertexConnected_two
  obtain ⟨hxB, _⟩ := mem_cutVerticesIn.mp hx
  refine ⟨hxB, ?_⟩
  by_contra hnot
  obtain ⟨w, hw_att, hxw⟩ := exists_adj_attachmentSet_of_mem_cutVerticesIn hB.isBlock hx
  have hwB : w ∈ B := adj_mem_block_of_not_isBranch hvc hnot hxw
  exact attachmentSet_disjoint_block.le_bot ⟨hw_att, hwB⟩

lemma exists_isBranch_of_not_two_reg {V : Type*} [Finite V] {G : SimpleGraph V}
    {B : Set V} (hvc : (G.induce B).IsVertexConnected 2)
    (hnotreg : ¬ ∀ v : ↥B, ∀ [Fintype ((G.induce B).neighborSet v)],
      (G.induce B).degree v = 2) :
    ∃ v₀ : ↥B, isBranch G B v₀ := by
  classical
  push Not at hnotreg
  obtain ⟨v₀, inst, hne⟩ := hnotreg
  refine ⟨v₀, ?_⟩
  have h2 := two_le_ncard_neighborSet_induce hvc v₀
  have hle := induce_neighborSet_le_G_neighborSet G v₀
  have hcard : ((G.induce B).neighborSet v₀).ncard ≠ 2 := by
    rw [← (G.induce B).ncard_neighborSet (v := v₀)] at hne
    exact hne
  dsimp [isBranch]
  omega

private lemma exists_unique_other_neighbor {V : Type*} [Finite V] {G : SimpleGraph V}
    {B : Set V} (hvc : (G.induce B).IsVertexConnected 2) {u prev : ↥B}
    (hu : ¬ isBranch G B u) (hadj : (G.induce B).Adj prev u) :
    ∃! w : ↥B, (G.induce B).Adj u w ∧ w ≠ prev := by
  have hdeg2 := (not_isBranch_deg_eq_two hvc hu).1
  have hprev : prev ∈ (G.induce B).neighborSet u := hadj.symm
  have hsdiff : ((G.induce B).neighborSet u \ {prev}).ncard = 1 := by
    have := Set.ncard_sdiff_singleton_add_one hprev (Set.toFinite _)
    omega
  obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hsdiff
  refine ⟨w, ?_, ?_⟩
  · have hmem : w ∈ (G.induce B).neighborSet u \ {prev} := by rw [hw]; exact Set.mem_singleton w
    exact ⟨hmem.1, hmem.2⟩
  · intro z hz
    have hmem : z ∈ (G.induce B).neighborSet u \ {prev} := ⟨hz.1, hz.2⟩
    rw [hw, Set.mem_singleton_iff] at hmem
    exact hmem

private noncomputable def stepNext {V : Type*} (G : SimpleGraph V) {B : Set V}
    (u prev : ↥B) : ↥B := by
  classical
  exact if h : ∃ w : ↥B, (G.induce B).Adj u w ∧ w ≠ prev then h.choose else u

private lemma stepNext_spec {V : Type*} [Finite V] {G : SimpleGraph V} {B : Set V}
    (hvc : (G.induce B).IsVertexConnected 2) {u prev : ↥B}
    (hu : ¬ isBranch G B u) (hadj : (G.induce B).Adj prev u) :
    (G.induce B).Adj u (stepNext G u prev) ∧ stepNext G u prev ≠ prev ∧
    ∀ w : ↥B, (G.induce B).Adj u w → w ≠ prev → w = stepNext G u prev := by
  classical
  obtain ⟨w₀, hw₀, huniq⟩ := exists_unique_other_neighbor hvc hu hadj
  have hex : ∃ w : ↥B, (G.induce B).Adj u w ∧ w ≠ prev := ⟨w₀, hw₀⟩
  have hdef : stepNext G u prev = hex.choose := by
    dsimp [stepNext]
    split_ifs with h'
    · rfl
    · exact (h' hex).elim
  have hspec : (G.induce B).Adj u (stepNext G u prev) ∧ stepNext G u prev ≠ prev := by
    rw [hdef]; exact hex.choose_spec
  refine ⟨hspec.1, hspec.2, fun w hw1 hw2 ↦ ?_⟩
  exact (huniq w ⟨hw1, hw2⟩).trans (huniq _ hspec).symm

/-! ### Cycle Obstruction for Branch-Free Paths -/

private lemma cycleGraph_deg2 {n : ℕ} (hn : 3 ≤ n) (x : Fin n) :
    (cycleGraph n).degree x = 2 := by
  classical
  have : NeZero n := ⟨by omega⟩
  rw [← (cycleGraphShiftEquiv hn x).degree_eq x, cycleGraphShiftEquiv_apply, sub_self,
    ← (cycleGraph n).card_neighborFinset_eq_degree]
  have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hsub : (cycleGraph n).neighborFinset 0 = {⟨n - 1, by omega⟩, ⟨1, by omega⟩} := by
    ext z
    rw [mem_neighborFinset, cycleGraph_adj', Finset.mem_insert, Finset.mem_singleton]
    have hz := z.isLt
    by_cases hz0 : z = 0
    · subst hz0; simp [Fin.ext_iff]; omega
    · have h0lt : (0 : Fin n) < z := Fin.pos_iff_ne_zero.mpr hz0
      rw [Fin.coe_sub_iff_lt.mpr h0lt, Fin.coe_sub_iff_le.mpr (Fin.zero_le z)]
      simp only [Fin.val_zero, Nat.sub_zero, Fin.ext_iff]
      omega
  rw [hsub, Finset.card_pair hne]

private lemma cycle_coe_ncard_eq_two {W : Type*} [Finite W] {H : SimpleGraph W} {u₀ : W}
    {c : H.Walk u₀ u₀} (hc : c.IsCycle) {a : W} (ha : a ∈ c.support) :
    (c.toSubgraph.coe.neighborSet ⟨a, (Walk.mem_verts_toSubgraph c).mpr ha⟩).ncard = 2 := by
  classical
  obtain ⟨eIso⟩ := isCycle_nonempty_iso_cycleGraph hc
  let _ : Fintype (c.toSubgraph.coe.neighborSet
      ⟨a, (Walk.mem_verts_toSubgraph c).mpr ha⟩) := Fintype.ofFinite _
  rw [c.toSubgraph.coe.ncard_neighborSet (v := ⟨a, (Walk.mem_verts_toSubgraph c).mpr ha⟩),
    ← eIso.degree_eq ⟨a, (Walk.mem_verts_toSubgraph c).mpr ha⟩]
  exact cycleGraph_deg2 hc.three_le_length _

private lemma no_cycle_only_one_branch {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : InClassJ G k) {B : Set V} (hB : IsNontrivialBlock G B)
    (hBk : k < B.ncard)
    (hnotreg : ¬ ∀ v : ↥B, ∀ [Fintype ((G.induce B).neighborSet v)],
      (G.induce B).degree v = 2)
    {u₀ : ↥B} {c : (G.induce B).Walk u₀ u₀} (hc : c.IsCycle)
    (honly : ∀ x ∈ c.support, x ≠ u₀ → ¬ isBranch G B x) : False := by
  classical
  have hvc : (G.induce B).IsVertexConnected 2 := hB.isVertexConnected_two
  have hchord := (cycle_dvd_and_chordless_of_inClassJ hk hG hB hBk hc).2
  have hex_out : ∃ z : ↥B, z ∉ c.support := by
    by_contra hall
    push Not at hall
    obtain ⟨v₀, hv₀⟩ := exists_isBranch_of_not_two_reg hvc hnotreg
    have hv₀_eq : v₀ = u₀ := by
      by_contra hne
      exact honly v₀ (hall v₀) hne hv₀
    subst hv₀_eq
    have hdeg_ge : 3 ≤ ((G.induce B).neighborSet v₀).ncard := by
      push Not at hnotreg
      obtain ⟨w, inst, hwne⟩ := hnotreg
      have hw_eq : w = v₀ := by
        by_contra hne
        have h2 := (not_isBranch_deg_eq_two hvc (honly w (hall w) hne)).1
        rw [← (G.induce B).ncard_neighborSet (v := w)] at hwne
        exact hwne h2
      subst hw_eq
      have h2 := two_le_ncard_neighborSet_induce hvc w
      rw [← (G.induce B).ncard_neighborSet (v := w)] at hwne
      omega
    have hdeg_c := cycle_coe_ncard_eq_two hc c.start_mem_support
    let S_c : Set ↥B := Subtype.val '' (c.toSubgraph.coe.neighborSet
      ⟨v₀, (Walk.mem_verts_toSubgraph c).mpr c.start_mem_support⟩)
    have hS_c_card : S_c.ncard = 2 := by
      dsimp [S_c]
      rw [Set.ncard_image_of_injective _ Subtype.coe_injective, hdeg_c]
    have hsub : S_c ⊆ (G.induce B).neighborSet v₀ := by
      rintro z ⟨z', hz', rfl⟩
      exact c.toSubgraph.adj_sub ((c.toSubgraph.coe.mem_neighborSet _ _).mp hz')
    have hne : ((G.induce B).neighborSet v₀ \ S_c).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]
      have hadd := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)
      omega
    obtain ⟨z, hz1, hz2⟩ := hne
    apply hz2
    have hadj_c := hchord v₀ c.start_mem_support z (hall z) hz1
    exact ⟨⟨z, (Walk.mem_verts_toSubgraph c).mpr (hall z)⟩,
      (c.toSubgraph.coe.mem_neighborSet _ _).mpr hadj_c, rfl⟩
  obtain ⟨z, hz_not⟩ := hex_out
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  let y : ↥B := c.getVert 1
  have hy_supp : y ∈ c.support := c.getVert_mem_support 1
  have hy_ne : y ≠ u₀ := by
    intro h
    have h01 := hc.getVert_injOn' (by change 1 ≤ c.length - 1; omega)
      (by change 0 ≤ c.length - 1; omega) (h.trans (Walk.getVert_zero c).symm)
    omega
  have hz_ne : z ≠ u₀ := fun h ↦ hz_not (h ▸ c.start_mem_support)
  have hpre : ((G.induce B).induce ({u₀}ᶜ : Set ↥B)).Preconnected := by
    apply (isVertexConnected_iff.mp hvc).2
    rw [Set.encard_singleton]
    exact (by decide : (1 : ℕ∞) < 2)
  obtain ⟨q⟩ := hpre ⟨y, hy_ne⟩ ⟨z, hz_ne⟩
  let qB := q.map (Embedding.induce ({u₀}ᶜ : Set ↥B)).toHom
  have hqB_not : u₀ ∉ qB.support := fun h ↦ by
    rw [Walk.support_map, List.mem_map] at h
    obtain ⟨w, _, hw⟩ := h
    exact w.2 hw
  have h_exit : ∀ (a b : ↥B) (r : (G.induce B).Walk a b),
      u₀ ∉ r.support → a ∈ c.support → b ∉ c.support → False := by
    intro a b r
    induction r with
    | nil => intro _ ha hb; exact hb ha
    | @cons a d b had r ih =>
      intro hr ha hb
      have ha_ne : a ≠ u₀ := fun h ↦ hr (h ▸ Walk.start_mem_support _)
      by_cases hd_supp : d ∈ c.support
      · exact ih (fun h ↦ hr (Walk.support_cons _ _ ▸ List.mem_cons_of_mem a h)) hd_supp hb
      · have had_deg2 := (not_isBranch_deg_eq_two hvc (honly a ha ha_ne)).1
        let S_c : Set ↥B := Subtype.val '' (c.toSubgraph.coe.neighborSet
          ⟨a, (Walk.mem_verts_toSubgraph c).mpr ha⟩)
        have hS_sub : S_c ⊆ (G.induce B).neighborSet a := by
          rintro x ⟨x', hx', rfl⟩
          exact c.toSubgraph.adj_sub ((c.toSubgraph.coe.mem_neighborSet _ _).mp hx')
        have hS_card : S_c.ncard = 2 := by
          dsimp [S_c]
          rw [Set.ncard_image_of_injective _ Subtype.coe_injective,
            cycle_coe_ncard_eq_two hc ha]
        have hS_eq : S_c = (G.induce B).neighborSet a :=
          Set.eq_of_subset_of_ncard_le hS_sub (by omega) (Set.toFinite _)
        have hd_mem : d ∈ S_c := hS_eq.symm ▸ had
        obtain ⟨d', _, rfl⟩ := hd_mem
        exact hd_supp ((Walk.mem_verts_toSubgraph c).mp d'.2)
  exact h_exit y z qB hqB_not hy_supp hz_not

/-! ### Cycle Construction from `List` and Maximal Branch-to-Branch Paths -/

/-- Predicate stating that consecutive entries of `l` are adjacent in `H`. -/
def AdjChain {W : Type*} (H : SimpleGraph W) (l : List W) : Prop :=
  ∀ i (hi : i + 1 < l.length), H.Adj l[i] l[i + 1]

@[simp]
theorem adjChain_iff {W : Type*} (H : SimpleGraph W) (l : List W) :
    AdjChain H l ↔ ∀ i (hi : i + 1 < l.length), H.Adj l[i] l[i + 1] := Iff.rfl

private lemma list_getElem_congr {α : Type*} {l : List α} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hij : i = j) : l[i] = l[j] := by
  subst hij; rfl

private lemma list_getElem_ne_of_nodup {α : Type*} {l : List α} (hnd : l.Nodup)
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i ≠ j) :
    l[i] ≠ l[j] :=
  fun h ↦ hij (hnd.getElem_inj_iff.mp h)

lemma adjChain_getElem {W : Type*} {H : SimpleGraph W} {l : List W}
    (h : AdjChain H l) {a b : ℕ} (ha : a < l.length) (hb : b < l.length) (hab : a + 1 = b) :
    H.Adj l[a] l[b] := by
  subst hab; exact h a hb

lemma adjChain_getElem_symm {W : Type*} {H : SimpleGraph W} {l : List W}
    (h : AdjChain H l) {a b : ℕ} (ha : a < l.length) (hb : b < l.length) (hab : a + 1 = b) :
    H.Adj l[b] l[a] := by
  subst hab; exact (h a hb).symm

private lemma adjChain_cons {W : Type*} {H : SimpleGraph W} {a b : W} {t : List W} :
    AdjChain H (a :: b :: t) ↔ H.Adj a b ∧ AdjChain H (b :: t) := by
  constructor
  · intro h
    refine ⟨h 0 (by simp), fun i hi ↦ ?_⟩
    exact h (i + 1) (by simp at hi ⊢; omega)
  · rintro ⟨hab, ht⟩ i hi
    match i with
    | 0 => exact hab
    | i + 1 => exact ht i (by simp at hi ⊢; omega)

private lemma adjChain_append_singleton {W : Type*} {H : SimpleGraph W}
    (p : List W) (hp : p ≠ []) (x : W) :
    AdjChain H (p ++ [x]) ↔ AdjChain H p ∧ H.Adj (p.getLast hp) x := by
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have h0 := h i (by simp; omega)
      have hL : (p ++ [x])[i]'(by simp; omega) = p[i] :=
        List.getElem_append_left (by omega : i < p.length)
      have hR : (p ++ [x])[i + 1]'(by simp; omega) = p[i + 1] :=
        List.getElem_append_left (by omega : i + 1 < p.length)
      rwa [hL, hR] at h0
    · have hlen := List.length_pos_of_ne_nil hp
      have h0 := h (p.length - 1) (by simp; omega)
      have h1 : p.length - 1 < p.length := by omega
      have h2 : p.length - 1 + 1 = p.length := by omega
      have hL : (p ++ [x])[p.length - 1]'(by simp) = p[p.length - 1] :=
        List.getElem_append_left h1
      have hR : (p ++ [x])[p.length - 1 + 1]'(by simp; omega) = x := by
        rw [List.getElem_append_right (by omega)]
        exact List.getElem_singleton _
      rw [hL, hR, ← List.getLast_eq_getElem hp] at h0
      exact h0
  · rintro ⟨hp_ch, hlast⟩ i hi
    rw [List.length_append, List.length_singleton] at hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | hi'
    · have hL : (p ++ [x])[i]'(by simp; omega) = p[i] := List.getElem_append_left (by omega)
      have hR : (p ++ [x])[i + 1]'(by simp; omega) = p[i + 1] := List.getElem_append_left hi'
      rw [hL, hR]
      exact hp_ch i hi'
    · have hlen := List.length_pos_of_ne_nil hp
      have hi_eq : i = p.length - 1 := by omega
      subst hi_eq
      have hL : (p ++ [x])[p.length - 1]'(by simp) = p[p.length - 1] :=
        List.getElem_append_left (by omega)
      have h2 : p.length - 1 + 1 = p.length := by omega
      have hR : (p ++ [x])[p.length - 1 + 1]'(by simp; omega) = x := by
        rw [List.getElem_append_right (by omega)]
        exact List.getElem_singleton _
      rw [hL, hR, ← List.getLast_eq_getElem hp]
      exact hlast

private lemma adjChain_reverse {W : Type*} {H : SimpleGraph W} {l : List W}
    (h : AdjChain H l) : AdjChain H l.reverse := by
  intro i hi
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  exact adjChain_getElem_symm h (by omega) (by omega) (by omega)

private lemma mem_edges_iff_getVert {W : Type*} {H : SimpleGraph W} {u v : W}
    (p : H.Walk u v) (e : Sym2 W) :
    e ∈ p.edges ↔ ∃ i < p.length, e = s(p.getVert i, p.getVert (i + 1)) := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    rw [Walk.edges_cons, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by simp, by simp⟩
      · exact ⟨i + 1, by simp [hi], by simp⟩
    · rintro ⟨i, hi, rfl⟩
      rcases i with _ | i
      · exact Or.inl (by simp)
      · exact Or.inr ⟨i, by simp at hi; omega, by simp⟩

private def walkOfListAux {W : Type*} {H : SimpleGraph W} :
    ∀ (a : W) (t : List W), AdjChain H (a :: t) →
      H.Walk a ((a :: t).getLast (List.cons_ne_nil a t))
  | _, [], _ => Walk.nil
  | _, b :: t, hc =>
    Walk.cons (adjChain_cons.mp hc).1 (walkOfListAux b t (adjChain_cons.mp hc).2)

private lemma walkOfListAux_support {W : Type*} {H : SimpleGraph W} :
    ∀ (a : W) (t : List W) (hc : AdjChain H (a :: t)),
      (walkOfListAux a t hc).support = a :: t
  | _, [], _ => rfl
  | a, b :: t, hc => by
    change (Walk.cons (adjChain_cons.mp hc).1
      (walkOfListAux b t (adjChain_cons.mp hc).2 :
        H.Walk b ((a :: b :: t).getLast (List.cons_ne_nil a (b :: t))))).support = a :: b :: t
    rw [Walk.support_cons, walkOfListAux_support b t (adjChain_cons.mp hc).2]

private lemma walkOfListAux_isPath {W : Type*} {H : SimpleGraph W} :
    ∀ (a : W) (t : List W) (hc : AdjChain H (a :: t)),
      (a :: t).Nodup → (walkOfListAux a t hc).IsPath
  | _, [], _, _ => Walk.IsPath.nil
  | a, b :: t, hc, hnodup => by
    rw [List.nodup_cons] at hnodup
    change (Walk.cons (adjChain_cons.mp hc).1
      (walkOfListAux b t (adjChain_cons.mp hc).2 :
        H.Walk b ((a :: b :: t).getLast (List.cons_ne_nil a (b :: t))))).IsPath
    refine Walk.IsPath.cons (walkOfListAux_isPath b t (adjChain_cons.mp hc).2 hnodup.2) ?_
    rw [walkOfListAux_support]
    exact hnodup.1

private lemma cycle_of_nodup_chain_adj {W : Type*} {H : SimpleGraph W}
    (l : List W) (hl3 : 3 ≤ l.length) (hc : AdjChain H l) (hnodup : l.Nodup)
    (hl : l ≠ []) (hclose : H.Adj (l.getLast hl) (l.head hl)) :
    ∃ c : H.Walk (l.head hl) (l.head hl),
      c.IsCycle ∧ ∀ x, x ∈ c.support ↔ x ∈ l := by
  classical
  match l, hl with
  | a :: t, _ =>
    have hhead : (a :: t).head (List.cons_ne_nil a t) = a := rfl
    rw [hhead] at hclose
    let p := walkOfListAux a t hc
    have hp : p.IsPath := walkOfListAux_isPath a t hc hnodup
    let c₀ : H.Walk ((a :: t).getLast (List.cons_ne_nil a t))
        ((a :: t).getLast (List.cons_ne_nil a t)) := Walk.cons hclose p
    have hnot_edge : s((a :: t).getLast (List.cons_ne_nil a t), a) ∉ p.edges := by
      intro hmem
      rw [mem_edges_iff_getVert] at hmem
      obtain ⟨i, hi, heq⟩ := hmem
      have hsupp : p.support = a :: t := walkOfListAux_support a t hc
      have hlen : p.length = (a :: t).length - 1 := by
        have := congrArg List.length hsupp
        rw [Walk.length_support] at this
        omega
      have hp0 : p.getVert 0 = a := Walk.getVert_zero p
      have hpend : p.getVert p.length = (a :: t).getLast (List.cons_ne_nil a t) :=
        Walk.getVert_length p
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hi_end : i = p.length :=
          hp.getVert_injOn (by simp; omega) (by simp) (by rw [← h1, hpend])
        omega
      · have hi0 : i = 0 :=
          hp.getVert_injOn (by simp; omega) (by simp) (by rw [← h2, hp0])
        have hi1 : i + 1 = p.length :=
          hp.getVert_injOn (by simp; omega) (by simp) (by rw [← h1, hpend])
        omega
    have hc₀ : c₀.IsCycle := (Walk.cons_isCycle_iff p hclose).mpr ⟨hp, hnot_edge⟩
    have ha_supp : a ∈ c₀.support := by
      dsimp [c₀]
      rw [walkOfListAux_support]
      exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl rfl))
    refine ⟨c₀.rotate a ha_supp, hc₀.rotate ha_supp, fun x ↦ ?_⟩
    have hrot : x ∈ (c₀.rotate a ha_supp).support ↔ x ∈ c₀.support :=
      Walk.mem_support_rotate_iff c₀ a ha_supp
    change x ∈ (c₀.rotate a ha_supp).support ↔ x ∈ a :: t
    rw [hrot, Walk.support_cons, walkOfListAux_support, List.mem_cons]
    exact ⟨fun h ↦ h.elim (fun h ↦ h ▸ List.getLast_mem _) id, Or.inr⟩

private noncomputable def walkAux {V : Type*} (G : SimpleGraph V) {B : Set V} :
    ℕ → ↥B → ↥B → List ↥B
  | 0, _, cur => [cur]
  | fuel + 1, prev, cur =>
    let _ := Classical.propDecidable (isBranch G B cur)
    if isBranch G B cur then [cur]
    else cur :: walkAux G fuel cur (stepNext G cur prev)

private lemma walkAux_spec {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : InClassJ G k) {B : Set V} (hB : IsNontrivialBlock G B)
    (hBk : k < B.ncard)
    (hnotreg : ¬ ∀ v : ↥B, ∀ [Fintype ((G.induce B).neighborSet v)],
      (G.induce B).degree v = 2) :
    ∀ (fuel : ℕ) (p : List ↥B) (hp_ne : p ≠ []) (cur : ↥B),
      p.Nodup →
      AdjChain (G.induce B) p →
      (∀ i (hi : i < p.length), 0 < i → ¬ isBranch G B p[i]) →
      (G.induce B).Adj (p.getLast hp_ne) cur →
      cur ∉ p →
      Nat.card ↥B + 1 ≤ p.length + fuel →
      let q := p ++ walkAux G fuel (p.getLast hp_ne) cur
      q.Nodup ∧
      AdjChain (G.induce B) q ∧
      (p.length + 1 ≤ q.length) ∧
      (∀ (hq : q ≠ []), isBranch G B (q.getLast hq)) ∧
      (∀ i (hi : i < q.length), 0 < i → i + 1 < q.length → ¬ isBranch G B q[i]) := by
  classical
  have hvc := hB.isVertexConnected_two
  intro fuel
  induction fuel with
  | zero =>
    intro p hp_ne cur hnodup _ _ _ _ hlen
    let _ : Fintype ↥B := Fintype.ofFinite ↥B
    have hcard_le : p.length ≤ Nat.card ↥B := by
      rw [Nat.card_eq_fintype_card, ← List.toFinset_card_of_nodup hnodup]
      exact Finset.card_le_univ p.toFinset
    omega
  | succ fuel ih =>
    intro p hp_ne cur hnodup hchain hnob hadj hnotmem hlen
    by_cases hbr : isBranch G B cur
    · dsimp [walkAux]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hbr).elim)]
      refine ⟨List.nodup_append.mpr ⟨hnodup, List.nodup_singleton cur,
        fun a ha b hb ↦ by rw [List.mem_singleton.mp hb]; exact fun h ↦ hnotmem (h ▸ ha)⟩,
        ?_, ?_, ?_, ?_⟩
      · exact (adjChain_append_singleton p hp_ne cur).mpr ⟨hchain, hadj⟩
      · simp
      · intro hq
        rw [List.getLast_append_singleton]
        exact hbr
      · intro i hi hpos hi1
        rw [List.length_append, List.length_singleton] at hi1
        have hip : i < p.length := by omega
        rw [List.getElem_append_left hip]
        exact hnob i hip hpos
    · dsimp [walkAux]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hbr h).elim)]
      let nxt := stepNext G cur (p.getLast hp_ne)
      obtain ⟨hnxt_adj, hnxt_ne, _⟩ := stepNext_spec hvc hbr hadj
      let p' := p ++ [cur]
      have hp'_ne : p' ≠ [] := List.append_ne_nil_of_right_ne_nil p (List.cons_ne_nil cur [])
      have hp'_nodup : p'.Nodup :=
        List.nodup_append.mpr ⟨hnodup, List.nodup_singleton cur,
          fun a ha b hb ↦ by rw [List.mem_singleton.mp hb]; exact fun h ↦ hnotmem (h ▸ ha)⟩
      have hp'_chain : AdjChain (G.induce B) p' :=
        (adjChain_append_singleton p hp_ne cur).mpr ⟨hchain, hadj⟩
      have hp'_nob : ∀ i (hi : i < p'.length), 0 < i → ¬ isBranch G B p'[i] := by
        intro i hi hpos
        have hi_le : i ≤ p.length := by simp [p'] at hi; omega
        rcases lt_or_eq_of_le hi_le with hip | rfl
        · rw [List.getElem_append_left hip]
          exact hnob i hip hpos
        · have heq : p'[p.length]'(by simp [p']) = cur := by simp [p']
          rw [heq]; exact hbr
      have hnxt_notmem : nxt ∉ p' := by
        intro hmem
        rcases List.mem_append.mp hmem with hmem_p | hmem_cur
        · rw [List.mem_iff_getElem] at hmem_p
          obtain ⟨i, hi, hieq⟩ := hmem_p
          by_cases hi0 : i = 0
          · subst hi0
            have hp_len2 : 2 ≤ p.length := by
              by_contra hlt
              have hp1 : p.length = 1 := by
                have := List.length_pos_of_ne_nil hp_ne; omega
              have heq_last : p.getLast hp_ne = p[0] := by
                match p, hp_ne, hp1 with
                | [a], _, _ => rfl
              exact hnxt_ne (hieq.symm.trans heq_last.symm)
            have hp'_len3 : 3 ≤ p'.length := by simp [p']; omega
            have hclose : (G.induce B).Adj (p'.getLast hp'_ne) (p'.head hp'_ne) := by
              rw [List.getLast_append_singleton, List.head_append_left hp_ne,
                List.head_eq_getElem_zero, hieq]
              exact hnxt_adj
            obtain ⟨cyc, hcyc, hcyc_supp⟩ :=
              cycle_of_nodup_chain_adj p' hp'_len3 hp'_chain hp'_nodup hp'_ne hclose
            refine no_cycle_only_one_branch hk hG hB hBk hnotreg hcyc fun x hx hx_ne ↦ ?_
            rw [hcyc_supp, List.mem_iff_getElem] at hx
            obtain ⟨j, hj, rfl⟩ := hx
            by_cases hj0 : j = 0
            · exfalso; apply hx_ne
              rw [list_getElem_congr hj (by omega) hj0, ← List.head_eq_getElem_zero hp'_ne]
            · exact hp'_nob j hj (Nat.pos_of_ne_zero hj0)
          · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
            by_cases hil : i = p.length - 1
            · have heq_last : p.getLast hp_ne = p[i] := by
                rw [List.getLast_eq_getElem]
                exact list_getElem_congr (by omega) hi hil.symm
              exact hnxt_ne (hieq.symm.trans heq_last.symm)
            · have hi_lt : i + 1 < p.length := by omega
              have hdeg_i := (not_isBranch_deg_eq_two hvc (hnob i hi hi_pos)).1
              have h_adj1 : (G.induce B).Adj p[i] p[i - 1] :=
                adjChain_getElem_symm hchain (by omega) hi (by omega)
              have h_adj2 : (G.induce B).Adj p[i] p[i + 1] := hchain i hi_lt
              have hne_12 : p[i - 1] ≠ p[i + 1] :=
                list_getElem_ne_of_nodup hnodup (by omega) hi_lt (by omega)
              have hS_sub : {p[i - 1], p[i + 1]} ⊆ (G.induce B).neighborSet p[i] := by
                rintro z (rfl | rfl)
                · exact h_adj1
                · exact h_adj2
              have hS_card : ({p[i - 1], p[i + 1]} : Set ↥B).ncard = 2 :=
                Set.ncard_pair hne_12
              have hS_eq : {p[i - 1], p[i + 1]} = (G.induce B).neighborSet p[i] :=
                Set.eq_of_subset_of_ncard_le hS_sub (by omega) (Set.toFinite _)
              have hcur_mem : cur ∈ ({p[i - 1], p[i + 1]} : Set ↥B) := by
                rw [hS_eq]; exact hieq ▸ hnxt_adj.symm
              rcases hcur_mem with rfl | rfl
              · exact hnotmem (List.getElem_mem _)
              · exact hnotmem (List.getElem_mem _)
        · rw [List.mem_singleton] at hmem_cur
          exact hnxt_adj.ne' hmem_cur
      have hlen' : Nat.card ↥B + 1 ≤ p'.length + fuel := by
        simp only [p', List.length_append, List.length_singleton]
        omega
      have hadj' : (G.induce B).Adj (p'.getLast hp'_ne) nxt := by
        rw [List.getLast_append_singleton]; exact hnxt_adj
      have h_ih := ih p' hp'_ne nxt hp'_nodup hp'_chain hp'_nob hadj' hnxt_notmem hlen'
      have h_eq : p ++ cur :: walkAux G fuel cur nxt =
          p' ++ walkAux G fuel (p'.getLast hp'_ne) nxt := by
        simp [p', List.append_assoc]
      rw [h_eq]
      refine ⟨h_ih.1, h_ih.2.1, ?_, h_ih.2.2.2.1, h_ih.2.2.2.2⟩
      have hlen_ih := h_ih.2.2.1
      have hp'len : p'.length = p.length + 1 := by simp [p']
      omega

/-- A directed edge `(u, v)` in `G.induce B` starting at a branch vertex `u`. -/
def isDart {V : Type*} (G : SimpleGraph V) (B : Set V) (d : ↥B × ↥B) : Prop :=
  isBranch G B d.1 ∧ (G.induce B).Adj d.1 d.2

@[simp]
theorem isDart_iff {V : Type*} (G : SimpleGraph V) (B : Set V) (d : ↥B × ↥B) :
    isDart G B d ↔ isBranch G B d.1 ∧ (G.induce B).Adj d.1 d.2 := Iff.rfl

/-- The maximal branch-to-branch path in `G.induce B` starting along the dart `d`. -/
noncomputable def walkOfDart {V : Type*} (G : SimpleGraph V) {B : Set V}
    (d : ↥B × ↥B) : List ↥B :=
  d.1 :: walkAux G (Nat.card ↥B) d.1 d.2

lemma walkOfDart_props {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : InClassJ G k) {B : Set V} (hB : IsNontrivialBlock G B)
    (hBk : k < B.ncard)
    (hnotreg : ¬ ∀ v : ↥B, ∀ [Fintype ((G.induce B).neighborSet v)],
      (G.induce B).degree v = 2)
    {d : ↥B × ↥B} (hd : isDart G B d) :
    let l := walkOfDart G d
    l.Nodup ∧ AdjChain (G.induce B) l ∧ 2 ≤ l.length ∧
    l[0]? = some d.1 ∧ l[1]? = some d.2 ∧
    (∀ (hl : l ≠ []), isBranch G B (l.getLast hl)) ∧
    (∀ i (hi : i < l.length), 0 < i → i + 1 < l.length → ¬ isBranch G B l[i]) := by
  classical
  have hadj : (G.induce B).Adj d.1 d.2 := hd.2
  have hspec := walkAux_spec hk hG hB hBk hnotreg (Nat.card ↥B) [d.1] (List.cons_ne_nil d.1 [])
    d.2 (List.nodup_singleton d.1) (fun i hi ↦ by simp at hi)
    (fun i hi hpos ↦ by simp at hi; omega) hadj (by simp [hadj.ne']) (by simp)
  have h_eq : [d.1] ++ walkAux G (Nat.card ↥B) ([d.1].getLast (List.cons_ne_nil d.1 [])) d.2 =
      walkOfDart G d := rfl
  rw [h_eq] at hspec
  refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, rfl, ?_, hspec.2.2.2.1, hspec.2.2.2.2⟩
  dsimp [walkOfDart]
  have : Nonempty ↥B := ⟨d.1⟩
  have hpos : 0 < Nat.card ↥B := Nat.card_pos
  obtain ⟨n, hcard⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
  rw [Nat.card_coe_set_eq] at hcard
  change (walkAux G B.ncard d.1 d.2)[0]? = some d.2
  rw [hcard]
  dsimp [walkAux]
  split_ifs <;> rfl

private lemma list_eq_of_same_start {V : Type*} [Finite V] {G : SimpleGraph V} {B : Set V}
    (hvc : (G.induce B).IsVertexConnected 2)
    {l₁ l₂ : List ↥B}
    (hl₁2 : 2 ≤ l₁.length) (hl₂2 : 2 ≤ l₂.length)
    (h0 : l₁[0] = l₂[0]) (h1 : l₁[1] = l₂[1])
    (hch₁ : AdjChain (G.induce B) l₁) (hch₂ : AdjChain (G.induce B) l₂)
    (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup)
    (hlast₁ : isBranch G B l₁[l₁.length - 1])
    (hlast₂ : isBranch G B l₂[l₂.length - 1])
    (hnob₁ : ∀ i (hi : i < l₁.length), 0 < i → i + 1 < l₁.length → ¬ isBranch G B l₁[i])
    (hnob₂ : ∀ i (hi : i < l₂.length), 0 < i → i + 1 < l₂.length → ¬ isBranch G B l₂[i]) :
    l₁ = l₂ := by
  have hprefix : ∀ i, ∀ (hi₁ : i < l₁.length) (hi₂ : i < l₂.length), l₁[i] = l₂[i] := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi₁ hi₂
      match i with
      | 0 => exact h0
      | 1 => exact h1
      | j + 2 =>
        have hj_lt₁ : j < l₁.length := by omega
        have hj_lt₂ : j < l₂.length := by omega
        have hj1_lt₁ : j + 1 < l₁.length := by omega
        have hj1_lt₂ : j + 1 < l₂.length := by omega
        have heq_prev := ih j (by omega) hj_lt₁ hj_lt₂
        have heq_cur := ih (j + 1) (by omega) hj1_lt₁ hj1_lt₂
        have hnob_j1 : ¬ isBranch G B l₁[j + 1] := hnob₁ (j + 1) hj1_lt₁ (by omega) hi₁
        have hadj_prev : (G.induce B).Adj l₁[j] l₁[j + 1] := hch₁ j hj1_lt₁
        have hadj₁ : (G.induce B).Adj l₁[j + 1] l₁[j + 2] := hch₁ (j + 1) hi₁
        have hadj₂ : (G.induce B).Adj l₁[j + 1] l₂[j + 2] := by
          rw [heq_cur]; exact hch₂ (j + 1) hi₂
        have hne₁ : l₁[j + 2] ≠ l₁[j] :=
          list_getElem_ne_of_nodup hnd₁ hi₁ hj_lt₁ (by omega)
        have hne₂ : l₂[j + 2] ≠ l₁[j] := by
          rw [heq_prev]
          exact list_getElem_ne_of_nodup hnd₂ hi₂ hj_lt₂ (by omega)
        obtain ⟨_, _, huniq⟩ := stepNext_spec hvc hnob_j1 hadj_prev
        exact (huniq _ hadj₁ hne₁).trans (huniq _ hadj₂ hne₂).symm
  have hlen : l₁.length = l₂.length := by
    rcases lt_trichotomy l₁.length l₂.length with hlt | heq | hgt
    · exfalso
      have h1_br := hlast₁
      rw [hprefix (l₁.length - 1) (by omega) (by omega)] at h1_br
      exact hnob₂ (l₁.length - 1) (by omega) (by omega) (by omega) h1_br
    · exact heq
    · exfalso
      have h2_br := hlast₂
      rw [← hprefix (l₂.length - 1) (by omega) (by omega)] at h2_br
      exact hnob₁ (l₂.length - 1) (by omega) (by omega) (by omega) h2_br
  exact List.ext_getElem hlen fun i hi₁ hi₂ ↦ hprefix i hi₁ hi₂

private lemma list_prefix_of_same_start {V : Type*} [Finite V] {G : SimpleGraph V} {B : Set V}
    (hvc : (G.induce B).IsVertexConnected 2)
    {l₁ l₂ : List ↥B}
    (hl₁2 : 2 ≤ l₁.length) (hl₂2 : 2 ≤ l₂.length)
    (h0 : l₁[0] = l₂[0]) (h1 : l₁[1] = l₂[1])
    (hch₁ : AdjChain (G.induce B) l₁) (hch₂ : AdjChain (G.induce B) l₂)
    (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup)
    (hlast₂ : isBranch G B l₂[l₂.length - 1])
    (hnob₁ : ∀ i (hi : i < l₁.length), 0 < i → ¬ isBranch G B l₁[i])
    (_hnob₂ : ∀ i (hi : i < l₂.length), 0 < i → i + 1 < l₂.length → ¬ isBranch G B l₂[i]) :
    ∀ i (hi : i < l₁.length), ∃ hi₂ : i < l₂.length, l₁[i] = l₂[i] := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    match i with
    | 0 => exact ⟨by omega, h0⟩
    | 1 => exact ⟨by omega, h1⟩
    | j + 2 =>
      obtain ⟨hj_lt₂, heq_prev⟩ := ih j (by omega) (by omega)
      obtain ⟨hj1_lt₂, heq_cur⟩ := ih (j + 1) (by omega) (by omega)
      have hnob_j1 : ¬ isBranch G B l₁[j + 1] := hnob₁ (j + 1) (by omega) (by omega)
      have hlt2_j2 : j + 2 < l₂.length := by
        by_contra hle
        have hlast_eq : j + 1 = l₂.length - 1 := by omega
        have hbr := hlast₂
        rw [← list_getElem_congr hj1_lt₂ (by omega) hlast_eq, ← heq_cur] at hbr
        exact hnob_j1 hbr
      refine ⟨hlt2_j2, ?_⟩
      have hadj_prev : (G.induce B).Adj l₁[j] l₁[j + 1] := hch₁ j (by omega)
      have hadj₁ : (G.induce B).Adj l₁[j + 1] l₁[j + 2] := hch₁ (j + 1) hi
      have hadj₂ : (G.induce B).Adj l₁[j + 1] l₂[j + 2] := by
        rw [heq_cur]; exact hch₂ (j + 1) hlt2_j2
      have hne₁ : l₁[j + 2] ≠ l₁[j] :=
        list_getElem_ne_of_nodup hnd₁ hi (by omega) (by omega)
      have hne₂ : l₂[j + 2] ≠ l₁[j] := by
        rw [heq_prev]
        exact list_getElem_ne_of_nodup hnd₂ hlt2_j2 hj_lt₂ (by omega)
      obtain ⟨_, _, huniq⟩ := stepNext_spec hvc hnob_j1 hadj_prev
      exact (huniq _ hadj₁ hne₁).trans (huniq _ hadj₂ hne₂).symm

/-- The reversed dart at the opposite endpoint of `walkOfDart G d`. -/
noncomputable def revDart {V : Type*} (G : SimpleGraph V) {B : Set V}
    (d : ↥B × ↥B) : ↥B × ↥B :=
  let l := walkOfDart G d
  (l[l.length - 1]?.getD d.1, l[l.length - 2]?.getD d.2)

lemma revDart_spec {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : InClassJ G k) {B : Set V} (hB : IsNontrivialBlock G B)
    (hBk : k < B.ncard)
    (hnotreg : ¬ ∀ v : ↥B, ∀ [Fintype ((G.induce B).neighborSet v)],
      (G.induce B).degree v = 2)
    {d : ↥B × ↥B} (hd : isDart G B d) :
    let l := walkOfDart G d
    let rd := revDart G d
    isDart G B rd ∧
    walkOfDart G rd = l.reverse ∧
    revDart G rd = d ∧
    rd ≠ d := by
  have hvc := hB.isVertexConnected_two
  obtain ⟨hnd, hch, hl2, h0q, h1q, hlast, hnob⟩ :=
    walkOfDart_props hk hG hB hBk hnotreg hd
  set l := walkOfDart G d
  set rd := revDart G d
  have hl_ne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hrd1 : rd.1 = l[l.length - 1] := by
    change (l[l.length - 1]?.getD d.1) = l[l.length - 1]
    rw [List.getElem?_eq_getElem (by omega : l.length - 1 < l.length)]; rfl
  have hrd2 : rd.2 = l[l.length - 2] := by
    change (l[l.length - 2]?.getD d.2) = l[l.length - 2]
    rw [List.getElem?_eq_getElem (by omega : l.length - 2 < l.length)]; rfl
  have hrd_br : isBranch G B rd.1 := by
    rw [hrd1, ← List.getLast_eq_getElem hl_ne]; exact hlast hl_ne
  have hrd_adj : (G.induce B).Adj rd.1 rd.2 := by
    rw [hrd1, hrd2]
    exact adjChain_getElem_symm hch (by omega) (by omega) (by omega)
  have hrd_dart : isDart G B rd := ⟨hrd_br, hrd_adj⟩
  obtain ⟨hnd_r, hch_r, hl2_r, h0q_r, h1q_r, hlast_r, hnob_r⟩ :=
    walkOfDart_props hk hG hB hBk hnotreg hrd_dart
  set lr := walkOfDart G rd
  have h0_l : l[0] = d.1 := by
    have := List.getElem?_eq_getElem (by omega : 0 < l.length)
    rw [h0q] at this; exact Option.some.inj this.symm
  have h1_l : l[1] = d.2 := by
    have := List.getElem?_eq_getElem (by omega : 1 < l.length)
    rw [h1q] at this; exact Option.some.inj this.symm
  have h0_lr : lr[0] = rd.1 := by
    have := List.getElem?_eq_getElem (by omega : 0 < lr.length)
    rw [h0q_r] at this; exact Option.some.inj this.symm
  have h1_lr : lr[1] = rd.2 := by
    have := List.getElem?_eq_getElem (by omega : 1 < lr.length)
    rw [h1q_r] at this; exact Option.some.inj this.symm
  have hrev_len : l.reverse.length = l.length := List.length_reverse
  have hrev_0 : l.reverse[0] = rd.1 := by
    rw [List.getElem_reverse, hrd1]; exact list_getElem_congr (by omega) (by omega) (by omega)
  have hrev_1 : l.reverse[1] = rd.2 := by
    rw [List.getElem_reverse, hrd2]; exact list_getElem_congr (by omega) (by omega) (by omega)
  have hrev_last : isBranch G B l.reverse[l.reverse.length - 1] := by
    rw [List.getElem_reverse]
    have hidx : l.length - 1 - (l.reverse.length - 1) = 0 := by rw [hrev_len]; omega
    simp only [hidx, h0_l]
    exact hd.1
  have hlr_last : isBranch G B lr[lr.length - 1] := by
    have hne : lr ≠ [] := List.ne_nil_of_length_pos (by omega)
    rw [← List.getLast_eq_getElem hne]; exact hlast_r hne
  have hrev_nob : ∀ i (hi : i < l.reverse.length), 0 < i → i + 1 < l.reverse.length →
      ¬ isBranch G B l.reverse[i] := by
    intro i hi hpos hi1
    rw [List.getElem_reverse]
    exact hnob (l.length - 1 - i) (by omega) (by rw [hrev_len] at hi1; omega) (by omega)
  have heq_rev : lr = l.reverse :=
    list_eq_of_same_start hvc hl2_r (by omega) (h0_lr.trans hrev_0.symm)
      (h1_lr.trans hrev_1.symm) hch_r (adjChain_reverse hch) hnd_r (List.nodup_reverse.mpr hnd)
      hlr_last hrev_last hnob_r hrev_nob
  have hlr_len : lr.length = l.length := by rw [heq_rev, List.length_reverse]
  have hrev_rev : revDart G rd = d := by
    have h1 : (revDart G rd).1 = lr[lr.length - 1] := by
      change (lr[lr.length - 1]?.getD rd.1) = lr[lr.length - 1]
      rw [List.getElem?_eq_getElem (by omega : lr.length - 1 < lr.length)]; rfl
    have h2 : (revDart G rd).2 = lr[lr.length - 2] := by
      change (lr[lr.length - 2]?.getD rd.2) = lr[lr.length - 2]
      rw [List.getElem?_eq_getElem (by omega : lr.length - 2 < lr.length)]; rfl
    apply Prod.ext
    · rw [h1]; simp only [heq_rev, List.getElem_reverse]
      have hidx : l.length - 1 - (l.reverse.length - 1) = 0 := by rw [hrev_len]; omega
      simp only [hidx, h0_l]
    · rw [h2]; simp only [heq_rev, List.getElem_reverse]
      have hidx : l.length - 1 - (l.reverse.length - 2) = 1 := by rw [hrev_len]; omega
      simp only [hidx, h1_l]
  have hne : rd ≠ d := by
    intro heq
    have h01 : rd.1 = d.1 := congrArg Prod.fst heq
    rw [hrd1, ← h0_l] at h01
    exact list_getElem_ne_of_nodup hnd (by omega) (by omega) (by omega) h01
  exact ⟨hrd_dart, heq_rev, hrev_rev, hne⟩

lemma exists_dart_mem_walkOfDart {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : InClassJ G k) {B : Set V} (hB : IsNontrivialBlock G B)
    (hBk : k < B.ncard)
    (hnotreg : ¬ ∀ v : ↥B, ∀ [Fintype ((G.induce B).neighborSet v)],
      (G.induce B).degree v = 2)
    {v : ↥B} (hv : ¬ isBranch G B v) :
    ∃ d : ↥B × ↥B, isDart G B d ∧ v ∈ walkOfDart G d := by
  classical
  have hvc := hB.isVertexConnected_two
  have hdeg := two_le_ncard_neighborSet_induce hvc v
  have hne : ((G.induce B).neighborSet v).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]; omega
  obtain ⟨w₀, hw₀⟩ := hne
  have hw₀_ne : w₀ ≠ v := ((G.induce B).mem_neighborSet v w₀).mp hw₀ |>.ne'
  have hspec := walkAux_spec hk hG hB hBk hnotreg (Nat.card ↥B) [v] (List.cons_ne_nil v [])
    w₀ (List.nodup_singleton v) (fun i hi ↦ by simp at hi)
    (fun i hi hpos ↦ by simp at hi; omega) hw₀ (by simp [hw₀_ne]) (by simp)
  set q := [v] ++ walkAux G (Nat.card ↥B) ([v].getLast (List.cons_ne_nil v [])) w₀
  obtain ⟨hq_nd, hq_ch, hq_len, hq_last, hq_nob⟩ := hspec
  have hq_ne : q ≠ [] := List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil v []) _
  let qr := q.reverse
  have hqr_len_eq : qr.length = q.length := List.length_reverse
  have hqr_ne : qr ≠ [] := List.reverse_ne_nil_iff.mpr hq_ne
  have hqr_len : 2 ≤ qr.length := by simp only [hqr_len_eq]; simp at hq_len; omega
  have hqr_nd : qr.Nodup := List.nodup_reverse.mpr hq_nd
  have hqr_ch : AdjChain (G.induce B) qr := adjChain_reverse hq_ch
  have hqr_0_br : isBranch G B qr[0] := by
    rw [List.getElem_reverse]
    have hidx : q.length - 1 - 0 = q.length - 1 := by omega
    simp only [hidx, ← List.getLast_eq_getElem hq_ne]
    exact hq_last hq_ne
  have hqr_01_adj : (G.induce B).Adj qr[0] qr[1] := hqr_ch 0 (by omega)
  let d : ↥B × ↥B := (qr[0], qr[1])
  have hd : isDart G B d := ⟨hqr_0_br, hqr_01_adj⟩
  obtain ⟨hl_nd, hl_ch, hl_len, hl_0, hl_1, hl_last, hl_nob⟩ :=
    walkOfDart_props hk hG hB hBk hnotreg hd
  set l := walkOfDart G d
  have hl_ne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  have h0_l : l[0] = qr[0] := by
    have := List.getElem?_eq_getElem (by omega : 0 < l.length)
    rw [hl_0] at this; exact Option.some.inj this.symm
  have h1_l : l[1] = qr[1] := by
    have := List.getElem?_eq_getElem (by omega : 1 < l.length)
    rw [hl_1] at this; exact Option.some.inj this.symm
  have hqr_nob : ∀ i (hi : i < qr.length), 0 < i → ¬ isBranch G B qr[i] := by
    intro i hi hpos
    rw [List.getElem_reverse]
    by_cases hil : q.length - 1 - i = 0
    · rw [list_getElem_congr (by omega) (by omega) hil]; exact hv
    · exact hq_nob (q.length - 1 - i) (by omega) (Nat.pos_of_ne_zero hil) (by omega)
  have hl_last' : isBranch G B l[l.length - 1] := by
    rw [← List.getLast_eq_getElem hl_ne]; exact hl_last hl_ne
  have hpref := list_prefix_of_same_start hvc hqr_len hl_len h0_l.symm h1_l.symm hqr_ch hl_ch
    hqr_nd hl_nd hl_last' hqr_nob hl_nob
  refine ⟨d, hd, ?_⟩
  obtain ⟨hlt, heq⟩ := hpref (qr.length - 1) (by omega)
  have hqr_last : qr[qr.length - 1] = v := by
    rw [List.getElem_reverse]
    have hidx : q.length - 1 - (qr.length - 1) = 0 := by omega
    rw [list_getElem_congr (by omega) (by omega) hidx]; rfl
  rw [hqr_last] at heq
  rw [heq]
  exact List.getElem_mem hlt

private lemma dart_eq_or_rev_of_mem_aux {V : Type*} [Finite V] {G : SimpleGraph V} {B : Set V}
    (hvc : (G.induce B).IsVertexConnected 2)
    {d₁ d₂ : ↥B × ↥B} (hd₁ : isDart G B d₁) (hd₂ : isDart G B d₂)
    {l₁ l₂ : List ↥B}
    (hnd₁ : l₁.Nodup) (hch₁ : AdjChain (G.induce B) l₁) (hl₁2 : 2 ≤ l₁.length)
    (h0₁ : l₁[0] = d₁.1) (h1₁ : l₁[1] = d₁.2)
    (_hl₁_last : isBranch G B l₁[l₁.length - 1])
    (hnob₁ : ∀ i (hi : i < l₁.length), 0 < i → i + 1 < l₁.length → ¬ isBranch G B l₁[i])
    (hnd₂ : l₂.Nodup) (hch₂ : AdjChain (G.induce B) l₂) (hl₂2 : 2 ≤ l₂.length)
    (h0₂ : l₂[0] = d₂.1) (h1₂ : l₂[1] = d₂.2)
    (hl₂_last : isBranch G B l₂[l₂.length - 1])
    (hnob₂ : ∀ i (hi : i < l₂.length), 0 < i → i + 1 < l₂.length → ¬ isBranch G B l₂[i])
    {i₁ i₂ : ℕ}
    (hi₁ : 0 < i₁) (hi₁' : i₁ + 1 < l₁.length)
    (hi₂ : 0 < i₂) (hi₂' : i₂ + 1 < l₂.length)
    (heq : l₁[i₁] = l₂[i₂]) :
    (d₁ = d₂ ∧ i₁ = i₂) ∨
    (d₁ = (l₂[l₂.length - 1], l₂[l₂.length - 2]) ∧ i₁ + i₂ = l₂.length - 1) := by
  have hdeg2 := (not_isBranch_deg_eq_two hvc (hnob₁ i₁ (by omega) hi₁ hi₁')).1
  have hadj₁_m : (G.induce B).Adj l₁[i₁] l₁[i₁ - 1] :=
    adjChain_getElem_symm hch₁ (by omega) (by omega) (by omega)
  have hadj₁_p : (G.induce B).Adj l₁[i₁] l₁[i₁ + 1] := hch₁ i₁ hi₁'
  have hne₁ : l₁[i₁ - 1] ≠ l₁[i₁ + 1] :=
    list_getElem_ne_of_nodup hnd₁ (by omega) (by omega) (by omega)
  have hS_sub : {l₁[i₁ - 1], l₁[i₁ + 1]} ⊆ (G.induce B).neighborSet l₁[i₁] := by
    rintro z (rfl | rfl)
    · exact hadj₁_m
    · exact hadj₁_p
  have hS_eq : {l₁[i₁ - 1], l₁[i₁ + 1]} = (G.induce B).neighborSet l₁[i₁] :=
    Set.eq_of_subset_of_ncard_le hS_sub (by rw [Set.ncard_pair hne₁]; exact hdeg2.le)
      (Set.toFinite _)
  have hadj₂_p : (G.induce B).Adj l₁[i₁] l₂[i₂ + 1] := by
    rw [heq]; exact hch₂ i₂ hi₂'
  have hmem₂ : l₂[i₂ + 1] ∈ ({l₁[i₁ - 1], l₁[i₁ + 1]} : Set ↥B) := by
    rw [hS_eq]; exact hadj₂_p
  have hadj₂_m : (G.induce B).Adj l₁[i₁] l₂[i₂ - 1] := by
    rw [heq]
    exact adjChain_getElem_symm hch₂ (by omega) (by omega) (by omega)
  have hmem₂_m : l₂[i₂ - 1] ∈ ({l₁[i₁ - 1], l₁[i₁ + 1]} : Set ↥B) := by
    rw [hS_eq]; exact hadj₂_m
  have hne₂ : l₂[i₂ - 1] ≠ l₂[i₂ + 1] :=
    list_getElem_ne_of_nodup hnd₂ (by omega) (by omega) (by omega)
  rcases hmem₂ with h_eq_m | h_eq_p
  · right
    have h_m_p : l₂[i₂ - 1] = l₁[i₁ + 1] := by
      rcases hmem₂_m with h | h
      · exfalso; exact hne₂ (h.trans h_eq_m.symm)
      · exact h
    have hstep : ∀ (t : ℕ) (ht1 : t ≤ i₁) (ht2 : i₂ + t < l₂.length),
        l₁[i₁ - t] = l₂[i₂ + t] := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro ht1 ht2
        match t with
        | 0 => simpa using heq
        | 1 => exact h_eq_m.symm
        | s + 2 =>
          have heq_prev := ih s (by omega) (by omega) (by omega)
          have heq_cur := ih (s + 1) (by omega) (by omega) (by omega)
          have hnob_cur : ¬ isBranch G B l₁[i₁ - (s + 1)] :=
            hnob₁ _ (by omega) (by omega) (by omega)
          have hadj_p : (G.induce B).Adj l₁[i₁ - s] l₁[i₁ - (s + 1)] :=
            adjChain_getElem_symm hch₁ (by omega) (by omega) (by omega)
          have hadj1 : (G.induce B).Adj l₁[i₁ - (s + 1)] l₁[i₁ - (s + 2)] :=
            adjChain_getElem_symm hch₁ (by omega) (by omega) (by omega)
          have hadj2 : (G.induce B).Adj l₁[i₁ - (s + 1)] l₂[i₂ + (s + 2)] := by
            rw [heq_cur]
            exact adjChain_getElem hch₂ (by omega) (by omega) (by omega)
          have hne1 : l₁[i₁ - (s + 2)] ≠ l₁[i₁ - s] :=
            list_getElem_ne_of_nodup hnd₁ (by omega) (by omega) (by omega)
          have hne2 : l₂[i₂ + (s + 2)] ≠ l₁[i₁ - s] := by
            rw [heq_prev]
            exact list_getElem_ne_of_nodup hnd₂ (by omega) (by omega) (by omega)
          obtain ⟨_, _, huniq⟩ := stepNext_spec hvc hnob_cur hadj_p
          exact (huniq _ hadj1 hne1).trans (huniq _ hadj2 hne2).symm
    have hlen_le : i₁ + i₂ ≤ l₂.length - 1 := by
      by_contra hgt
      have hbr := hl₂_last
      have h_eq := hstep (l₂.length - 1 - i₂) (by omega) (by omega)
      rw [list_getElem_congr (by omega) (by omega)
        (by omega : i₂ + (l₂.length - 1 - i₂) = l₂.length - 1)] at h_eq
      rw [← h_eq] at hbr
      exact hnob₁ (i₁ - (l₂.length - 1 - i₂)) (by omega) (by omega) (by omega) hbr
    have h_last_eq : l₁[0] = l₂[i₁ + i₂] := by
      have := hstep i₁ le_rfl (by omega)
      rwa [list_getElem_congr (by omega) (by omega) (Nat.sub_self i₁),
        list_getElem_congr (by omega) (by omega) (Nat.add_comm i₂ i₁)] at this
    have hi12 : i₁ + i₂ = l₂.length - 1 := by
      by_contra hne_end
      have hbr := hd₁.1
      rw [← h0₁, h_last_eq] at hbr
      exact hnob₂ (i₁ + i₂) (by omega) (by omega) (by omega) hbr
    have hd1_eq : d₁ = (l₂[l₂.length - 1], l₂[l₂.length - 2]) := by
      have h_prev_eq : l₁[1] = l₂[l₂.length - 2] := by
        have := hstep (i₁ - 1) (by omega) (by omega)
        rwa [list_getElem_congr (by omega) (by omega) (by omega : i₁ - (i₁ - 1) = 1),
          list_getElem_congr (by omega) (by omega) (by omega : i₂ + (i₁ - 1) = l₂.length - 2)]
          at this
      apply Prod.ext
      · rw [← h0₁, h_last_eq]
        exact list_getElem_congr (by omega) (by omega) hi12
      · rw [← h1₁, h_prev_eq]
    exact ⟨hd1_eq, hi12⟩
  · left
    have hstep : ∀ (t : ℕ) (ht1 : t ≤ i₁) (ht2 : t ≤ i₂), l₁[i₁ - t] = l₂[i₂ - t] := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro ht1 ht2
        match t with
        | 0 => simpa using heq
        | 1 =>
          rcases hmem₂_m with h | h
          · exact h.symm
          · exfalso; exact hne₂ (h.trans h_eq_p.symm)
        | s + 2 =>
          have heq_prev := ih s (by omega) (by omega) (by omega)
          have heq_cur := ih (s + 1) (by omega) (by omega) (by omega)
          have hnob_cur : ¬ isBranch G B l₁[i₁ - (s + 1)] :=
            hnob₁ _ (by omega) (by omega) (by omega)
          have hadj_p : (G.induce B).Adj l₁[i₁ - s] l₁[i₁ - (s + 1)] :=
            adjChain_getElem_symm hch₁ (by omega) (by omega) (by omega)
          have hadj1 : (G.induce B).Adj l₁[i₁ - (s + 1)] l₁[i₁ - (s + 2)] :=
            adjChain_getElem_symm hch₁ (by omega) (by omega) (by omega)
          have hadj2 : (G.induce B).Adj l₁[i₁ - (s + 1)] l₂[i₂ - (s + 2)] := by
            rw [heq_cur]
            exact adjChain_getElem_symm hch₂ (by omega) (by omega) (by omega)
          have hne1 : l₁[i₁ - (s + 2)] ≠ l₁[i₁ - s] :=
            list_getElem_ne_of_nodup hnd₁ (by omega) (by omega) (by omega)
          have hne2 : l₂[i₂ - (s + 2)] ≠ l₁[i₁ - s] := by
            rw [heq_prev]
            exact list_getElem_ne_of_nodup hnd₂ (by omega) (by omega) (by omega)
          obtain ⟨_, _, huniq⟩ := stepNext_spec hvc hnob_cur hadj_p
          exact (huniq _ hadj1 hne1).trans (huniq _ hadj2 hne2).symm
    have hi_eq : i₁ = i₂ := by
      rcases lt_trichotomy i₁ i₂ with hlt | heq_i | hgt
      · exfalso
        have h0_eq := hstep i₁ le_rfl (by omega)
        rw [list_getElem_congr (by omega) (by omega) (Nat.sub_self i₁), h0₁] at h0_eq
        have hbr := hd₁.1
        rw [h0_eq] at hbr
        exact hnob₂ (i₂ - i₁) (by omega) (by omega) (by omega) hbr
      · exact heq_i
      · exfalso
        have h0_eq := hstep i₂ (by omega) le_rfl
        rw [list_getElem_congr (by omega) (by omega) (Nat.sub_self i₂), h0₂] at h0_eq
        have hbr := hd₂.1
        rw [← h0_eq] at hbr
        exact hnob₁ (i₁ - i₂) (by omega) (by omega) (by omega) hbr
    subst hi_eq
    have h0_eq := hstep i₁ le_rfl le_rfl
    have h0_eq' : l₁[0] = l₂[0] := by
      rwa [list_getElem_congr (by omega) (by omega) (Nat.sub_self i₁),
        list_getElem_congr (by omega) (by omega) (Nat.sub_self i₁)] at h0_eq
    have h1_eq := hstep (i₁ - 1) (by omega) (by omega)
    have h1_eq' : l₁[1] = l₂[1] := by
      rwa [list_getElem_congr (by omega) (by omega) (by omega : i₁ - (i₁ - 1) = 1),
        list_getElem_congr (by omega) (by omega) (by omega : i₁ - (i₁ - 1) = 1)] at h1_eq
    have h_prod : d₁ = d₂ := by
      apply Prod.ext
      · rw [← h0₁, ← h0₂]; exact h0_eq'
      · rw [← h1₁, ← h1₂]; exact h1_eq'
    exact ⟨h_prod, rfl⟩

lemma dart_eq_or_rev_of_mem {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : InClassJ G k) {B : Set V} (hB : IsNontrivialBlock G B)
    (hBk : k < B.ncard)
    (hnotreg : ¬ ∀ v : ↥B, ∀ [Fintype ((G.induce B).neighborSet v)],
      (G.induce B).degree v = 2)
    {d₁ d₂ : ↥B × ↥B} (hd₁ : isDart G B d₁) (hd₂ : isDart G B d₂)
    {i₁ i₂ : ℕ}
    (hi₁ : 0 < i₁) (hi₁' : i₁ + 1 < (walkOfDart G d₁).length)
    (hi₂ : 0 < i₂) (hi₂' : i₂ + 1 < (walkOfDart G d₂).length)
    (heq : (walkOfDart G d₁)[i₁] = (walkOfDart G d₂)[i₂]) :
    (d₁ = d₂ ∧ i₁ = i₂) ∨
    (d₁ = revDart G d₂ ∧ i₁ + i₂ = (walkOfDart G d₂).length - 1) := by
  have hvc := hB.isVertexConnected_two
  obtain ⟨hnd₁, hch₁, hl₁2, h0q₁, h1q₁, hlast₁, hnob₁⟩ :=
    walkOfDart_props hk hG hB hBk hnotreg hd₁
  obtain ⟨hnd₂, hch₂, hl₂2, h0q₂, h1q₂, hlast₂, hnob₂⟩ :=
    walkOfDart_props hk hG hB hBk hnotreg hd₂
  have hl₁_ne : walkOfDart G d₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hl₂_ne : walkOfDart G d₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
  have h0₁ : (walkOfDart G d₁)[0] = d₁.1 := by
    have := List.getElem?_eq_getElem (by omega : 0 < (walkOfDart G d₁).length)
    rw [h0q₁] at this; exact Option.some.inj this.symm
  have h1₁ : (walkOfDart G d₁)[1] = d₁.2 := by
    have := List.getElem?_eq_getElem (by omega : 1 < (walkOfDart G d₁).length)
    rw [h1q₁] at this; exact Option.some.inj this.symm
  have h0₂ : (walkOfDart G d₂)[0] = d₂.1 := by
    have := List.getElem?_eq_getElem (by omega : 0 < (walkOfDart G d₂).length)
    rw [h0q₂] at this; exact Option.some.inj this.symm
  have h1₂ : (walkOfDart G d₂)[1] = d₂.2 := by
    have := List.getElem?_eq_getElem (by omega : 1 < (walkOfDart G d₂).length)
    rw [h1q₂] at this; exact Option.some.inj this.symm
  have hl₁_last : isBranch G B (walkOfDart G d₁)[(walkOfDart G d₁).length - 1] := by
    rw [← List.getLast_eq_getElem hl₁_ne]; exact hlast₁ hl₁_ne
  have hl₂_last : isBranch G B (walkOfDart G d₂)[(walkOfDart G d₂).length - 1] := by
    rw [← List.getLast_eq_getElem hl₂_ne]; exact hlast₂ hl₂_ne
  have hres := dart_eq_or_rev_of_mem_aux hvc hd₁ hd₂ hnd₁ hch₁ hl₁2 h0₁ h1₁ hl₁_last hnob₁
    hnd₂ hch₂ hl₂2 h0₂ h1₂ hl₂_last hnob₂ hi₁ hi₁' hi₂ hi₂' heq
  rcases hres with h | ⟨hd1, hsum⟩
  · exact Or.inl h
  · right
    refine ⟨?_, hsum⟩
    rw [hd1]
    apply Prod.ext
    · change _ = ((walkOfDart G d₂)[(walkOfDart G d₂).length - 1]?.getD d₂.1)
      rw [List.getElem?_eq_getElem
        (by omega : (walkOfDart G d₂).length - 1 < (walkOfDart G d₂).length)]; rfl
    · change _ = ((walkOfDart G d₂)[(walkOfDart G d₂).length - 2]?.getD d₂.2)
      rw [List.getElem?_eq_getElem
        (by omega : (walkOfDart G d₂).length - 2 < (walkOfDart G d₂).length)]; rfl

/-! ### Cycle Containment and Length Divisibility for Maximal Paths -/

private def cycleGraphNegIso {m : ℕ} [NeZero m] : cycleGraph m ≃g cycleGraph m where
  toFun := fun i ↦ -i
  invFun := fun i ↦ -i
  left_inv := neg_neg
  right_inv := neg_neg
  map_rel_iff' := fun {a b} ↦ by
    simp only [Equiv.coe_fn_mk, cycleGraph_adj', neg_sub_neg, or_comm]

private def cycleGraphCast {m₁ m₂ : ℕ} (h : m₁ = m₂) : cycleGraph m₁ ≃g cycleGraph m₂ where
  toFun := fun i ↦ ⟨i.1, h ▸ i.2⟩
  invFun := fun i ↦ ⟨i.1, h.symm ▸ i.2⟩
  left_inv := fun _ ↦ Fin.ext rfl
  right_inv := fun _ ↦ Fin.ext rfl
  map_rel_iff' := by subst h; intro a b; rfl

lemma walkOfDart_length_dvd {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : InClassJ G k) {B : Set V} (hB : IsNontrivialBlock G B)
    (hBk : k < B.ncard)
    (hnotreg : ¬ ∀ v : ↥B, ∀ [Fintype ((G.induce B).neighborSet v)],
      (G.induce B).degree v = 2)
    {d : ↥B × ↥B} (hd : isDart G B d) :
    k ∣ (walkOfDart G d).length - 1 := by
  classical
  have hvc := hB.isVertexConnected_two
  obtain ⟨hnd, hch, hl2, h0q, h1q, hlast, hnob⟩ :=
    walkOfDart_props hk hG hB hBk hnotreg hd
  set P := walkOfDart G d
  have hP_ne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  have h0_P : P[0] = d.1 := by
    have := List.getElem?_eq_getElem (by omega : 0 < P.length)
    rw [h0q] at this; exact Option.some.inj this.symm
  have h1_P : P[1] = d.2 := by
    have := List.getElem?_eq_getElem (by omega : 1 < P.length)
    rw [h1q] at this; exact Option.some.inj this.symm
  have hadj_d : (G.induce B).Adj d.1 d.2 := hd.2
  have hreach_del : ((G.induce B).deleteEdges {s(d.1, d.2)}).Reachable d.1 d.2 :=
    isEdgeConnected_two_iff_forall_preconnected.mp hvc.isEdgeConnected s(d.1, d.2) d.1 d.2
  obtain ⟨w₀, c, hc, hmem_edge⟩ :=
    SimpleGraph.adj_and_reachable_delete_edges_iff_exists_cycle.mp ⟨hadj_d, hreach_del⟩
  set m := c.length
  have hm3 : 3 ≤ m := hc.three_le_length
  have hdvd_m : k ∣ m := (cycle_dvd_and_chordless_of_inClassJ hk hG hB hBk hc).1
  obtain ⟨pm, hpm⟩ := hdvd_m
  rw [mul_comm] at hpm
  have hpm1 : 1 ≤ pm := by
    by_contra h0; have : pm = 0 := by omega
    rw [this, zero_mul] at hpm; omega
  have : NeZero m := ⟨by omega⟩
  obtain ⟨e₀⟩ := isCycle_nonempty_iso_cycleGraph hc
  have h_edge_sub : c.toSubgraph.Adj d.1 d.2 := by
    rw [← Subgraph.mem_edgeSet, Walk.edgeSet_toSubgraph, Walk.mem_edgeSet]; exact hmem_edge
  have hd1_v : d.1 ∈ c.toSubgraph.verts := c.toSubgraph.edge_vert h_edge_sub
  have hd2_v : d.2 ∈ c.toSubgraph.verts := c.toSubgraph.edge_vert h_edge_sub.symm
  let e₁ : c.toSubgraph.coe ≃g cycleGraph m :=
    e₀.trans (cycleGraphShiftEquiv hm3 (e₀ ⟨d.1, hd1_v⟩))
  have he1_0 : e₁ ⟨d.1, hd1_v⟩ = 0 := by
    simp [e₁, cycleGraphShiftEquiv_apply]
  have he1_adj : (cycleGraph m).Adj 0 (e₁ ⟨d.2, hd2_v⟩) := by
    rw [← he1_0, e₁.map_rel_iff]
    exact h_edge_sub
  have hψ_ex : ∃ ψ : c.toSubgraph.coe ≃g cycleGraph m,
      ψ ⟨d.1, hd1_v⟩ = 0 ∧ ψ ⟨d.2, hd2_v⟩ = ⟨1, by omega⟩ := by
    rw [cycleGraph_adj'] at he1_adj
    rcases he1_adj with h | h
    · refine ⟨e₁.trans cycleGraphNegIso, by simp [he1_0, cycleGraphNegIso], ?_⟩
      apply Fin.ext
      have h0 : (-e₁ ⟨d.2, hd2_v⟩).val = (0 - e₁ ⟨d.2, hd2_v⟩).val := by simp
      simpa [cycleGraphNegIso, h0] using h
    · refine ⟨e₁, he1_0, ?_⟩
      apply Fin.ext
      have h0 : (e₁ ⟨d.2, hd2_v⟩ - 0).val = (e₁ ⟨d.2, hd2_v⟩).val := by simp
      simpa [h0] using h
  obtain ⟨ψ, hψ0, hψ1⟩ := hψ_ex
  have hP_embed : ∀ i (hi : i < P.length),
      ∃ him : i < m, (ψ.symm ⟨i, him⟩).1 = P[i] := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      match i with
      | 0 =>
        refine ⟨by omega, ?_⟩
        have : (0 : Fin m) = ⟨0, by omega⟩ := rfl
        rw [h0_P, ← this, ← hψ0, ψ.symm_apply_apply]
      | 1 =>
        refine ⟨by omega, ?_⟩
        rw [h1_P, ← hψ1, ψ.symm_apply_apply]
      | j + 2 =>
        obtain ⟨hj_m, hPj⟩ := ih j (by omega) (by omega)
        obtain ⟨hj1_m, hPj1⟩ := ih (j + 1) (by omega) (by omega)
        let nextFin : Fin m := ⟨(j + 2) % m, Nat.mod_lt _ (by omega)⟩
        have hadj_C : (cycleGraph m).Adj ⟨j + 1, hj1_m⟩ nextFin := by
          rw [cycleGraph_adj']
          right
          have hadd : nextFin = ⟨j + 1, hj1_m⟩ + ⟨1, by omega⟩ := Fin.ext rfl
          rw [hadd, add_sub_cancel_left]
        have hadj_coe : c.toSubgraph.coe.Adj (ψ.symm ⟨j + 1, hj1_m⟩) (ψ.symm nextFin) :=
          ψ.symm.map_rel_iff.mpr hadj_C
        have hadj_B : (G.induce B).Adj P[j + 1] (ψ.symm nextFin).1 := by
          rw [← hPj1]; exact c.toSubgraph.adj_sub hadj_coe
        have hne_fin : nextFin ≠ ⟨j, hj_m⟩ := by
          intro h
          have hadd : nextFin = ⟨j, hj_m⟩ + ⟨2, by omega⟩ := Fin.ext rfl
          rw [hadd] at h
          have h20 : (⟨2, by omega⟩ : Fin m) = 0 :=
            add_left_cancel (a := ⟨j, hj_m⟩) (by simp at h)
          have := congrArg Fin.val h20
          dsimp at this; omega
        have hne_B : (ψ.symm nextFin).1 ≠ P[j] := by
          intro h
          rw [← hPj] at h
          exact hne_fin (ψ.symm.injective (Subtype.ext h))
        have hnob_j1 : ¬ isBranch G B P[j + 1] := hnob (j + 1) (by omega) (by omega) hi
        have hadj_prev : (G.induce B).Adj P[j] P[j + 1] := hch j (by omega)
        have hadj_next : (G.induce B).Adj P[j + 1] P[j + 2] := hch (j + 1) hi
        have hne_next : P[j + 2] ≠ P[j] :=
          list_getElem_ne_of_nodup hnd hi (by omega) (by omega)
        obtain ⟨_, _, huniq⟩ := stepNext_spec hvc hnob_j1 hadj_prev
        have heq_next : (ψ.symm nextFin).1 = P[j + 2] :=
          (huniq _ hadj_B hne_B).trans (huniq _ hadj_next hne_next).symm
        have hj2_lt_m : j + 2 < m := by
          by_contra hge
          have hj2_eq : j + 2 = m := by omega
          have hzero : nextFin = 0 := Fin.ext (by simp [nextFin, hj2_eq])
          rw [hzero, ← hψ0, ψ.symm_apply_apply] at heq_next
          change d.1 = P[j + 2] at heq_next
          rw [← h0_P] at heq_next
          exact list_getElem_ne_of_nodup hnd (by omega) hi (by omega) heq_next
        refine ⟨hj2_lt_m, ?_⟩
        have hnext_eq : (⟨j + 2, hj2_lt_m⟩ : Fin m) = nextFin :=
          Fin.ext (by simp [nextFin, Nat.mod_eq_of_lt hj2_lt_m])
        rwa [hnext_eq]
  obtain ⟨hL_lt_m, hPL⟩ := hP_embed (P.length - 1) (by omega)
  let u₁ := P[P.length - 1]
  have hu₁_br : isBranch G B u₁ := by
    change isBranch G B P[P.length - 1]
    rw [← List.getLast_eq_getElem hP_ne]; exact hlast hP_ne
  have hu₀_ne_u₁ : d.1 ≠ u₁ := by
    rw [← h0_P]
    exact list_getElem_ne_of_nodup hnd (by omega) (by omega) (by omega)
  have hu₀_mem : d.1 ∈ c.support := (Walk.mem_verts_toSubgraph c).mp hd1_v
  have hu₁_mem : u₁ ∈ c.support := by
    change P[P.length - 1] ∈ c.support
    rw [← hPL]
    exact (Walk.mem_verts_toSubgraph c).mp (ψ.symm ⟨P.length - 1, hL_lt_m⟩).2
  let cG := c.map (Embedding.induce B).toHom
  have hcG : cG.IsCycle := hc.map Subtype.coe_injective
  have hcG_len : cG.length = pm * k := by rw [Walk.length_map]; exact hpm
  have hsupp_G : ∀ z : ↥B, z ∈ c.support → z.1 ∈ cG.support := fun z hz ↦ by
    rw [Walk.support_map, List.mem_map]; exact ⟨z, hz, rfl⟩
  obtain ⟨w₀_ext, hw₀_ext, hu₀_ext⟩ := exists_neighbor_notMem_support_of_three_le_degree
    hk hG hB hBk hc hu₀_mem hd.1
  obtain ⟨w₁_ext, hw₁_ext, hu₁_ext⟩ := exists_neighbor_notMem_support_of_three_le_degree
    hk hG hB hBk hc hu₁_mem hu₁_br
  let e_map : cG.toSubgraph.coe ≃g c.toSubgraph.coe :=
    { toFun := fun z ↦ ⟨⟨z.1, by
        have hz := (Walk.mem_verts_toSubgraph cG).mp z.2
        rw [Walk.support_map, List.mem_map] at hz
        obtain ⟨b, _, hb⟩ := hz; exact hb ▸ b.2⟩, by
        have hz := (Walk.mem_verts_toSubgraph cG).mp z.2
        rw [Walk.support_map, List.mem_map] at hz
        obtain ⟨b, hb, hbz⟩ := hz
        rw [Walk.mem_verts_toSubgraph]
        convert hb using 1; exact Subtype.ext hbz.symm⟩
      invFun := fun b ↦ ⟨b.1.1, (Walk.mem_verts_toSubgraph cG).mpr
        (hsupp_G b.1 ((Walk.mem_verts_toSubgraph c).mp b.2))⟩
      left_inv := fun z ↦ Subtype.ext rfl
      right_inv := fun b ↦ Subtype.ext (Subtype.ext rfl)
      map_rel_iff' := fun {a b} ↦ by
        change c.toSubgraph.Adj _ _ ↔ cG.toSubgraph.Adj a.1 b.1
        rw [← Subgraph.mem_edgeSet, Walk.edgeSet_toSubgraph, Walk.mem_edgeSet,
          ← Subgraph.mem_edgeSet, Walk.edgeSet_toSubgraph, Walk.mem_edgeSet,
          Walk.edges_map, List.mem_map]
        constructor
        · intro h; exact ⟨_, h, rfl⟩
        · rintro ⟨e, he, heq⟩
          obtain ⟨x, y⟩ := e
          change s(x.1, y.1) = s(a.1, b.1) at heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · convert he using 1
            rw [Sym2.eq_iff]; left; exact ⟨Subtype.ext hx.symm, Subtype.ext hy.symm⟩
          · convert he using 1
            rw [Sym2.eq_iff]; right; exact ⟨Subtype.ext hy.symm, Subtype.ext hx.symm⟩ }
  let φ_pk : cG.toSubgraph.coe ≃g cycleGraph (pm * k) :=
    e_map.trans (ψ.trans (cycleGraphCast hpm))
  have hmod := cycle_iso_mod_eq_of_inClassJ hk hpm1 hG hcG hcG_len φ_pk
    (hsupp_G d.1 hu₀_mem) (hsupp_G u₁ hu₁_mem) (fun h ↦ hu₀_ne_u₁ (Subtype.ext h))
    ⟨w₀_ext, hw₀_ext, hu₀_ext⟩ ⟨w₁_ext, hw₁_ext, hu₁_ext⟩
  have hval0 : (φ_pk ⟨d.1.1, (Walk.mem_verts_toSubgraph cG).mpr (hsupp_G d.1 hu₀_mem)⟩).1 = 0 := by
    have he0 : e_map ⟨d.1.1, (Walk.mem_verts_toSubgraph cG).mpr (hsupp_G d.1 hu₀_mem)⟩ =
        ⟨d.1, hd1_v⟩ := Subtype.ext (Subtype.ext rfl)
    change (ψ (e_map ⟨d.1.1,
      (Walk.mem_verts_toSubgraph cG).mpr (hsupp_G d.1 hu₀_mem)⟩)).1 = 0
    rw [he0, hψ0]; rfl
  have hvalL : (φ_pk ⟨u₁.1, (Walk.mem_verts_toSubgraph cG).mpr (hsupp_G u₁ hu₁_mem)⟩).1 =
      P.length - 1 := by
    have heL : e_map ⟨u₁.1, (Walk.mem_verts_toSubgraph cG).mpr (hsupp_G u₁ hu₁_mem)⟩ =
        ψ.symm ⟨P.length - 1, hL_lt_m⟩ := Subtype.ext hPL.symm
    change (ψ (e_map ⟨u₁.1,
      (Walk.mem_verts_toSubgraph cG).mpr (hsupp_G u₁ hu₁_mem)⟩)).1 = P.length - 1
    rw [heL, ψ.apply_symm_apply]
  rw [hval0, hvalL, Nat.zero_mod] at hmod
  exact Nat.dvd_of_mod_eq_zero hmod.symm

end

end Papers.arxiv_2611_11207
