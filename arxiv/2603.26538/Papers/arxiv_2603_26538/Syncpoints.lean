module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Vogl, Markus Siegle, "Finding
   Minimal Clusters in st-DAGs", arXiv:2603.26538, https://arxiv.org/abs/2603.26538. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26538.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Finset.Card
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Syncpoints and MSP-DAG Structure (Section 3)

This module proves all structural lemmas of Section 3 of Ulrich Vogl and Markus Siegle,
*Finding Minimal Clusters in st-DAGs* (`arXiv:2603.26538`, `main.tex:189-396`), together with
the exact MSP count bound needed in Theorem 1.

## Main results

* `Papers.arxiv_2603_26538.StDAG.lemma_clust_SP`: Lemma 1 (`lem:clust_SP`, `main.tex:206-209`).
* `Papers.arxiv_2603_26538.StDAG.lemma_maxsp`: Lemma 2 (`lem:maxsp`, `main.tex:219-222`).
* `Papers.arxiv_2603_26538.StDAG.lemma_sp_front_end`: Lemma 3 (`lem:sp_front_end`,
  `main.tex:228-231`) under non-redundancy and `s ≠ t`.
* `Papers.arxiv_2603_26538.StDAG.mspCount_lt_width_mul_sq`: proves `N < k · n²` (`main.tex:711`).
* `Papers.arxiv_2603_26538.StDAG.mspStDAG` and `lemma_msp_dag_stDAG`: unlabeled Lemma 4
  (`main.tex:345-347`), proving `G^M` is an st-DAG whose unique source and target are FSPs.
-/

public section

namespace Papers.arxiv_2603_26538

namespace StDAG

variable {V : Type*} [Fintype V]

/-! ### Reachability, edge-paths, and non-redundancy -/

/-- Well-foundedness of the forward transitive closure of an st-DAG. -/
theorem wellFounded_strictReaches (G : StDAG V) : WellFounded G.StrictReaches := by
  have : IsTrans V G.StrictReaches := ⟨fun _ _ _ h1 h2 ↦ Relation.TransGen.trans h1 h2⟩
  have : Std.Irrefl G.StrictReaches := G.acyclic
  exact Finite.wellFounded_of_trans_of_irrefl G.StrictReaches

/-- Well-foundedness of the backward transitive closure of an st-DAG. -/
theorem wellFounded_strictReaches_rev (G : StDAG V) :
    WellFounded (fun a b : V ↦ G.StrictReaches b a) := by
  have : IsTrans V (fun a b : V ↦ G.StrictReaches b a) :=
    ⟨fun _ _ _ h1 h2 ↦ Relation.TransGen.trans h2 h1⟩
  have : Std.Irrefl (fun a b : V ↦ G.StrictReaches b a) := ⟨fun v hv ↦ G.acyclic.irrefl v hv⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

/-- Every vertex of an st-DAG is reachable from the unique source `s`. -/
theorem reaches_from_source (G : StDAG V) (v : V) : G.Reaches G.s v := by
  refine G.wellFounded_strictReaches.induction (C := fun x ↦ G.Reaches G.s x) v fun x ih ↦ ?_
  by_cases hx : x = G.s
  · subst hx
    exact Relation.ReflTransGen.refl
  · rcases G.exists_pred_of_ne_source hx with ⟨u, hux⟩
    exact Relation.ReflTransGen.tail (ih u (.single hux)) hux

/-- Every vertex of an st-DAG reaches the unique target `t`. -/
theorem reaches_to_target (G : StDAG V) (v : V) : G.Reaches v G.t := by
  refine G.wellFounded_strictReaches_rev.induction (C := fun x ↦ G.Reaches x G.t) v fun x ih ↦ ?_
  by_cases hx : x = G.t
  · subst hx
    exact Relation.ReflTransGen.refl
  · rcases G.exists_succ_of_ne_target hx with ⟨w, hxw⟩
    exact Relation.ReflTransGen.head hxw (ih w (.single hxw))

/-- Strict reachability from `s` to every vertex `v ≠ s`. -/
theorem strictReaches_from_source (G : StDAG V) {v : V} (hv : v ≠ G.s) :
    G.StrictReaches G.s v := by
  rcases Relation.ReflTransGen.cases_head (G.reaches_from_source v) with h | ⟨w, hsw, hwv⟩
  · exact absurd h.symm hv
  · exact Relation.TransGen.head' hsw hwv

/-- Strict reachability from every vertex `v ≠ t` to `t`. -/
theorem strictReaches_to_target (G : StDAG V) {v : V} (hv : v ≠ G.t) :
    G.StrictReaches v G.t := by
  rcases Relation.ReflTransGen.cases_tail (G.reaches_to_target v) with h | ⟨u, hvu, hut⟩
  · exact absurd h.symm hv
  · exact Relation.TransGen.tail' hvu hut

/-- Concatenating two edge-paths sharing a meeting vertex yields an edge-path. -/
theorem isEdgePathBetween_append (G : StDAG V) {u w v : V} {p q : List (V × V)}
    (hp : G.IsEdgePathBetween u w p) (hq : G.IsEdgePathBetween w v q) :
    G.IsEdgePathBetween u v (p ++ q) := by
  refine ⟨List.append_ne_nil_of_left_ne_nil hp.ne_nil q, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.1 he with h | h
    · exact hp.mem_edges e h
    · exact hq.mem_edges e h
  · rw [List.isChain_append]
    refine ⟨hp.isChain, hq.isChain, fun x hx y hy ↦ ?_⟩
    rw [List.getLast?_eq_some_getLast hp.ne_nil, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_eq_some_head hq.ne_nil, Option.mem_def, Option.some.injEq] at hy
    rw [← hx, ← hy, hp.getLast_snd, hq.head_fst]
  · rw [List.head_append_of_ne_nil hp.ne_nil]
    exact hp.head_fst
  · rw [List.getLast_append_of_ne_nil _ hq.ne_nil]
    exact hq.getLast_snd

/-- A single edge forms an edge-path of length 1. -/
theorem isEdgePathBetween_singleton (G : StDAG V) {u v : V} (h : G.Adj u v) :
    G.IsEdgePathBetween u v [(u, v)] := by
  refine ⟨List.cons_ne_nil _ _, ?_, List.isChain_singleton _, rfl, rfl⟩
  intro e he
  simp only [List.mem_singleton] at he
  rw [he]
  exact h

/-- `StrictReaches u v` is equivalent to the existence of an edge-path from `u` to `v`. -/
theorem strictReaches_iff_exists_isEdgePathBetween (G : StDAG V) (u v : V) :
    G.StrictReaches u v ↔ ∃ p : List (V × V), G.IsEdgePathBetween u v p := by
  constructor
  · intro h
    induction h with
    | single huv => exact ⟨[(u, _)], G.isEdgePathBetween_singleton huv⟩
    | tail _ hbc ih =>
      rcases ih with ⟨p, hp⟩
      exact ⟨p ++ [(_, _)], G.isEdgePathBetween_append hp (G.isEdgePathBetween_singleton hbc)⟩
  · rintro ⟨p, hp⟩
    rcases hp with ⟨hne, hadj, hch, hhead, hlast⟩
    induction p generalizing u with
    | nil => exact absurd rfl hne
    | cons e rest ih =>
      cases rest with
      | nil =>
        have he : G.Adj e.1 e.2 := hadj e List.mem_cons_self
        simp only [List.head_cons, List.getLast_singleton] at hhead hlast
        rw [← hhead, ← hlast]
        exact Relation.TransGen.single he
      | cons e' tail =>
        have hne' : e' :: tail ≠ [] := List.cons_ne_nil _ _
        have hch' := List.isChain_cons_cons.1 hch
        have he : G.Adj e.1 e.2 := hadj e List.mem_cons_self
        have hrest : G.StrictReaches e'.1 v := ih e'.1 hne'
          (fun x hx ↦ hadj x (List.mem_cons_of_mem e hx))
          hch'.2 rfl (by simpa [List.getLast_cons hne'] using hlast)
        simp only [List.head_cons] at hhead
        rw [← hhead]
        rw [← hch'.1] at hrest
        exact Relation.TransGen.head he hrest

/-- Every edge-path gives reachability between intermediate endpoints at indices `i < j`. -/
theorem reaches_of_edgePath_lt (G : StDAG V) {p : List (V × V)}
    (hadj : ∀ e ∈ p, G.Adj e.1 e.2)
    (hch : p.IsChain (fun e₁ e₂ ↦ e₁.2 = e₂.1))
    {i j : Fin p.length} (hij : i < j) :
    G.Reaches p[i].2 p[j].1 := by
  have hgen : ∀ (d : ℕ) (a b : ℕ) (ha : a < p.length) (hb : b < p.length),
      b = a + 1 + d → G.Reaches p[a].2 p[b].1 := by
    intro d
    induction d with
    | zero =>
      intro a b ha hb hba
      have heq : p[a].2 = p[a + 1].1 := (List.isChain_iff_getElem.1 hch) a (by omega)
      subst hba
      rw [← heq]
    | succ d ih =>
      intro a b ha hb hba
      have hm : a + 1 + d < p.length := by omega
      have h1 : G.Reaches p[a].2 p[a + 1 + d].1 := ih a (a + 1 + d) ha hm rfl
      have hstep : G.Adj p[a + 1 + d].1 p[a + 1 + d].2 :=
        hadj p[a + 1 + d] (List.getElem_mem hm)
      have heq : p[a + 1 + d].2 = p[a + 1 + d + 1].1 :=
        (List.isChain_iff_getElem.1 hch) (a + 1 + d) (by omega)
      have hidx : p[b] = p[a + 1 + d + 1] := by congr 1
      rw [hidx, ← heq]
      exact Relation.ReflTransGen.tail h1 hstep
  exact hgen (j.1 - i.1 - 1) i.1 j.1 i.2 j.2 (by omega)

/-- Every edge `(u, v)` of an st-DAG lies on some st-path. -/
theorem exists_stPath_containing_edge (G : StDAG V) {u v : V} (h : G.Adj u v) :
    ∃ (p : List (V × V)), G.IsStPath p ∧ ∃ (i : Fin p.length), p[i] = (u, v) := by
  by_cases hs : u = G.s
  · subst hs
    by_cases ht : v = G.t
    · subst ht
      exact ⟨[(G.s, G.t)], G.isEdgePathBetween_singleton h, ⟨0, by simp⟩, rfl⟩
    · rcases (G.strictReaches_iff_exists_isEdgePathBetween v G.t).1
        (G.strictReaches_to_target ht) with ⟨q, hq⟩
      refine ⟨[(G.s, v)] ++ q, G.isEdgePathBetween_append (G.isEdgePathBetween_singleton h) hq,
        ⟨0, by simp⟩, rfl⟩
  · rcases (G.strictReaches_iff_exists_isEdgePathBetween G.s u).1
      (G.strictReaches_from_source hs) with ⟨p₁, hp₁⟩
    have hp₁e := G.isEdgePathBetween_append hp₁ (G.isEdgePathBetween_singleton h)
    by_cases ht : v = G.t
    · subst ht
      refine ⟨p₁ ++ [(u, G.t)], hp₁e, ⟨p₁.length, by simp⟩, by simp⟩
    · rcases (G.strictReaches_iff_exists_isEdgePathBetween v G.t).1
        (G.strictReaches_to_target ht) with ⟨p₂, hp₂⟩
      refine ⟨(p₁ ++ [(u, v)]) ++ p₂, G.isEdgePathBetween_append hp₁e hp₂,
        ⟨p₁.length, by simp⟩, by simp⟩

/-- An edge `(u, v)` is redundant iff there is an intermediate vertex `w` with `u → w →⁺ v`. -/
theorem isRedundantEdge_iff_exists_mid (G : StDAG V) (u v : V) :
    G.IsRedundantEdge (u, v) ↔ G.Adj u v ∧ ∃ w : V, G.Adj u w ∧ G.StrictReaches w v := by
  constructor
  · rintro ⟨huv, p, ⟨hne, hadj, hch, hhead, hlast⟩, hnotmem⟩
    refine ⟨huv, ?_⟩
    cases p with
    | nil => exact absurd rfl hne
    | cons e rest =>
      cases rest with
      | nil =>
        simp only [List.head_cons, List.getLast_singleton] at hhead hlast
        have heq : e = (u, v) := Prod.ext hhead hlast
        exact absurd (heq ▸ List.mem_cons_self) hnotmem
      | cons e' tail =>
        have hne' : e' :: tail ≠ [] := List.cons_ne_nil _ _
        have hch' := List.isChain_cons_cons.1 hch
        simp only [List.head_cons] at hhead
        refine ⟨e.2, hhead ▸ hadj e List.mem_cons_self, ?_⟩
        rw [hch'.1]
        exact (G.strictReaches_iff_exists_isEdgePathBetween e'.1 v).2
          ⟨e' :: tail, ⟨hne', fun x hx ↦ hadj x (List.mem_cons_of_mem e hx),
            hch'.2, rfl, by simpa [List.getLast_cons hne'] using hlast⟩⟩
  · rintro ⟨huv, w, huw, hwv⟩
    rcases (G.strictReaches_iff_exists_isEdgePathBetween w v).1 hwv with ⟨q, hq⟩
    refine ⟨huv, [(u, w)] ++ q, G.isEdgePathBetween_append (G.isEdgePathBetween_singleton huw) hq,
      ?_⟩
    intro hmem
    rcases List.mem_append.1 hmem with h1 | h2
    · simp only [List.mem_singleton, Prod.mk.injEq] at h1
      have : w = v := h1.2.symm
      subst this
      exact G.acyclic.irrefl w hwv
    · rcases List.mem_iff_getElem.1 h2 with ⟨idx, hidx, heq⟩
      by_cases h0 : idx = 0
      · subst h0
        have hhead0 : q.head hq.ne_nil = (u, v) := by
          rw [List.head_eq_getElem_zero]
          exact heq
        have hw : w = u := by
          rw [← hq.head_fst, hhead0]
        subst hw
        exact G.not_adj_self w huw
      · have hpos : 0 < q.length := List.length_pos_iff.2 hq.ne_nil
        have hlt : (⟨0, hpos⟩ : Fin q.length) < ⟨idx, hidx⟩ := Fin.mk_lt_mk.2 (by omega)
        have hreach : G.Reaches (q[0]'hpos).2 (q[idx]'hidx).1 :=
          G.reaches_of_edgePath_lt hq.mem_edges hq.isChain hlt
        have hq0 : G.Adj (q[0]'hpos).1 (q[0]'hpos).2 :=
          hq.mem_edges _ (List.getElem_mem hpos)
        have hq0w : (q[0]'hpos).1 = w := by
          simpa [List.head_eq_getElem_zero] using hq.head_fst
        rw [heq] at hreach
        rw [hq0w] at hq0
        exact G.acyclic.irrefl u (Relation.TransGen.head huw (Relation.TransGen.head' hq0 hreach))

/-- In a non-redundant st-DAG, every successor of `s` has `s` as its unique predecessor. -/
theorem predSet_eq_singleton_source (G : StDAG V) (hnr : G.IsNonRedundant) {v : V}
    (hsv : G.Adj G.s v) : G.predSet v = {G.s} := by
  ext u
  simp only [mem_predSet, Finset.mem_singleton]
  constructor
  · intro huv
    by_contra hus
    rcases Relation.TransGen.head'_iff.1 (G.strictReaches_from_source hus) with ⟨w, hsw, hwu⟩
    exact (G.isNonRedundant_iff.1 hnr) (G.s, v)
      ((G.isRedundantEdge_iff_exists_mid G.s v).2 ⟨hsv, w, hsw, Relation.TransGen.tail' hwu huv⟩)
  · rintro rfl
    exact hsv

/-- In a non-redundant st-DAG, every predecessor of `t` has `t` as its unique successor. -/
theorem succSet_eq_singleton_target (G : StDAG V) (hnr : G.IsNonRedundant) {u : V}
    (hut : G.Adj u G.t) : G.succSet u = {G.t} := by
  ext w
  simp only [mem_succSet, Finset.mem_singleton]
  constructor
  · intro huw
    by_contra hwt
    exact (G.isNonRedundant_iff.1 hnr) (u, G.t)
      ((G.isRedundantEdge_iff_exists_mid u G.t).2 ⟨hut, w, huw, G.strictReaches_to_target hwt⟩)
  · rintro rfl
    exact hut

/-! ### Lemma 1 (`lem:clust_SP`, `main.tex:206-213`): Cluster borders are syncpoints -/

/-- No cluster can contain the unique source `s`. -/
theorem IsCluster.source_notMem {G : StDAG V} {V' : Finset V} (h : G.IsCluster V') :
    G.s ∉ V' := by
  intro hs
  have hsA : G.s ∈ G.entrySet V' := (G.mem_entrySet V' G.s).2 ⟨hs, Or.inr rfl⟩
  have hcard : 2 ≤ (G.entrySet V').card := h.entry_inTwins.two_le_card
  rcases Finset.exists_mem_ne (by omega : 1 < (G.entrySet V').card) G.s with ⟨a, ha, hne⟩
  have hpred : G.predSet a = G.predSet G.s := h.entry_inTwins.predSet_eq a ha G.s hsA
  rw [G.predSet_source, G.predSet_eq_empty_iff] at hpred
  exact hne hpred

/-- No cluster can contain the unique target `t`. -/
theorem IsCluster.target_notMem {G : StDAG V} {V' : Finset V} (h : G.IsCluster V') :
    G.t ∉ V' := by
  intro ht
  have htB : G.t ∈ G.exitSet V' := (G.mem_exitSet V' G.t).2 ⟨ht, Or.inr rfl⟩
  have hcard : 2 ≤ (G.exitSet V').card := h.exit_outTwins.two_le_card
  rcases Finset.exists_mem_ne (by omega : 1 < (G.exitSet V').card) G.t with ⟨b, hb, hne⟩
  have hsucc : G.succSet b = G.succSet G.t := h.exit_outTwins.succSet_eq b hb G.t htB
  rw [G.succSet_target, G.succSet_eq_empty_iff] at hsucc
  exact hne hsucc

/-- Every vertex in a vertex set `V'` is reachable from some entry vertex of `V'`. -/
theorem exists_entry_reaches (G : StDAG V) (V' : Finset V) {v : V} (hv : v ∈ V') :
    ∃ a ∈ G.entrySet V', G.Reaches a v := by
  refine G.wellFounded_strictReaches.induction
    (C := fun x ↦ x ∈ V' → ∃ a ∈ G.entrySet V', G.Reaches a x) v (fun x ih hx ↦ ?_) hv
  by_cases hxs : x = G.s
  · exact ⟨x, (G.mem_entrySet V' x).2 ⟨hx, Or.inr hxs⟩, .refl⟩
  · rcases G.exists_pred_of_ne_source hxs with ⟨u, hux⟩
    by_cases hu : u ∈ V'
    · rcases ih u (.single hux) hu with ⟨a, ha, hau⟩
      exact ⟨a, ha, Relation.ReflTransGen.tail hau hux⟩
    · exact ⟨x, (G.mem_entrySet V' x).2 ⟨hx, Or.inl ⟨u, hu, hux⟩⟩, .refl⟩

/-- Every vertex in a vertex set `V'` reaches some exit vertex of `V'`. -/
theorem exists_exit_reaches (G : StDAG V) (V' : Finset V) {v : V} (hv : v ∈ V') :
    ∃ b ∈ G.exitSet V', G.Reaches v b := by
  refine G.wellFounded_strictReaches_rev.induction
    (C := fun x ↦ x ∈ V' → ∃ b ∈ G.exitSet V', G.Reaches x b) v (fun x ih hx ↦ ?_) hv
  by_cases hxt : x = G.t
  · exact ⟨x, (G.mem_exitSet V' x).2 ⟨hx, Or.inr hxt⟩, .refl⟩
  · rcases G.exists_succ_of_ne_target hxt with ⟨w, hxw⟩
    by_cases hw : w ∈ V'
    · rcases ih w (.single hxw) hw with ⟨b, hb, hwb⟩
      exact ⟨b, hb, Relation.ReflTransGen.head hxw hwb⟩
    · exact ⟨x, (G.mem_exitSet V' x).2 ⟨hx, Or.inl ⟨w, hw, hxw⟩⟩, .refl⟩

/-- All predecessors of entry vertices of a cluster lie outside `V'`. -/
theorem IsCluster.entry_pred_notMem {G : StDAG V} {V' : Finset V} (h : G.IsCluster V')
    {a u : V} (ha : a ∈ G.entrySet V') (hua : G.Adj u a) : u ∉ V' := by
  intro huV
  rcases G.exists_entry_reaches V' huV with ⟨a', ha', ha'u⟩
  have hua' : G.Adj u a' := by
    rw [← G.mem_predSet, h.entry_inTwins.predSet_eq a' ha' a ha, G.mem_predSet]
    exact hua
  exact G.acyclic.irrefl a' (Relation.TransGen.tail' ha'u hua')

/-- All successors of exit vertices of a cluster lie outside `V'`. -/
theorem IsCluster.exit_succ_notMem {G : StDAG V} {V' : Finset V} (h : G.IsCluster V')
    {b w : V} (hb : b ∈ G.exitSet V') (hbw : G.Adj b w) : w ∉ V' := by
  intro hwV
  rcases G.exists_exit_reaches V' hwV with ⟨b', hb', hwb'⟩
  have hb'w : G.Adj b' w := by
    rw [← G.mem_succSet, h.exit_outTwins.succSet_eq b' hb' b hb, G.mem_succSet]
    exact hbw
  exact G.acyclic.irrefl b' (Relation.TransGen.head' hb'w hwb')

/-- **Lemma 1 (entry half, `lem:clust_SP`, `main.tex:206-209`)**:
For any cluster `G[V']` with entry vertices `A`, the set of incoming edges of `A` is
either a Fullsyncpoint (FSP) or a Forward-Halfsyncpoint (FHSP). -/
theorem cluster_incoming_edges_isFSP_or_isFHSP {G : StDAG V} {V' : Finset V}
    (h : G.IsCluster V') :
    G.IsFSP (G.inEdgesOf (G.entrySet V')) ∨ G.IsFHSP (G.inEdgesOf (G.entrySet V')) := by
  set A := G.entrySet V'
  set X := G.inEdgesOf A
  have hA2 : 2 ≤ A.card := h.entry_inTwins.two_le_card
  rcases Finset.card_pos.1 (by omega : 0 < A.card) with ⟨a₀, ha₀⟩
  have ha₀s : a₀ ≠ G.s := fun heq ↦ h.source_notMem (heq ▸ G.entrySet_subset V' ha₀)
  rcases G.exists_pred_of_ne_source ha₀s with ⟨p₀, hp₀⟩
  have hS : endVerts X = A := by
    ext v
    simp only [mem_endVerts, X, mem_inEdgesOf]
    constructor
    · rintro ⟨_, _, hv⟩
      exact hv
    · intro hv
      have hpv : G.Adj p₀ v := by
        rw [← G.mem_predSet, h.entry_inTwins.predSet_eq v hv a₀ ha₀, G.mem_predSet]
        exact hp₀
      exact ⟨p₀, hpv, hv⟩
  have hP : startVerts X = G.predSet a₀ := by
    ext u
    simp only [mem_startVerts, X, mem_inEdgesOf, mem_predSet]
    constructor
    · rintro ⟨v, huv, hv⟩
      rw [← G.mem_predSet, h.entry_inTwins.predSet_eq a₀ ha₀ v hv, G.mem_predSet]
      exact huv
    · intro hu
      exact ⟨a₀, hu, ha₀⟩
  have hblk : G.IsCompleteEdgeBlock X := by
    refine ⟨⟨(p₀, a₀), (G.mem_inEdgesOf A (p₀, a₀)).2 ⟨hp₀, ha₀⟩⟩, ?_, ?_⟩
    · intro e he
      exact (G.mem_edgeFinset e).2 ((G.mem_inEdgesOf A e).1 he).1
    · intro u _ v hv hadj
      rw [hS] at hv
      exact (G.mem_inEdgesOf A (u, v)).2 ⟨hadj, hv⟩
  have hcondA : G.SyncCondA X := by
    refine ⟨Or.inr (hS.symm ▸ h.entry_inTwins), fun v hv ↦ ?_⟩
    rw [hS] at hv
    rw [hP]
    exact h.entry_inTwins.predSet_eq v hv a₀ ha₀
  by_cases hB : G.SyncCondB X
  · exact Or.inl ⟨hblk, hcondA, hB⟩
  · exact Or.inr ⟨hblk, hcondA, hB, by rw [hS]; exact hA2⟩

/-- **Lemma 1 (exit half, `lem:clust_SP`, `main.tex:206-209`)**:
For any cluster `G[V']` with exit vertices `B`, the set of outgoing edges of `B` is
either a Fullsyncpoint (FSP) or a Backward-Halfsyncpoint (BHSP). -/
theorem cluster_outgoing_edges_isFSP_or_isBHSP {G : StDAG V} {V' : Finset V}
    (h : G.IsCluster V') :
    G.IsFSP (G.outEdgesOf (G.exitSet V')) ∨ G.IsBHSP (G.outEdgesOf (G.exitSet V')) := by
  set B := G.exitSet V'
  set Y := G.outEdgesOf B
  have hB2 : 2 ≤ B.card := h.exit_outTwins.two_le_card
  rcases Finset.card_pos.1 (by omega : 0 < B.card) with ⟨b₀, hb₀⟩
  have hb₀t : b₀ ≠ G.t := fun heq ↦ h.target_notMem (heq ▸ G.exitSet_subset V' hb₀)
  rcases G.exists_succ_of_ne_target hb₀t with ⟨q₀, hq₀⟩
  have hP : startVerts Y = B := by
    ext u
    simp only [mem_startVerts, Y, mem_outEdgesOf]
    constructor
    · rintro ⟨_, _, hu⟩
      exact hu
    · intro hu
      have huq : G.Adj u q₀ := by
        rw [← G.mem_succSet, h.exit_outTwins.succSet_eq u hu b₀ hb₀, G.mem_succSet]
        exact hq₀
      exact ⟨q₀, huq, hu⟩
  have hS : endVerts Y = G.succSet b₀ := by
    ext w
    simp only [mem_endVerts, Y, mem_outEdgesOf, mem_succSet]
    constructor
    · rintro ⟨u, huw, hu⟩
      rw [← G.mem_succSet, h.exit_outTwins.succSet_eq b₀ hb₀ u hu, G.mem_succSet]
      exact huw
    · intro hw
      exact ⟨b₀, hw, hb₀⟩
  have hblk : G.IsCompleteEdgeBlock Y := by
    refine ⟨⟨(b₀, q₀), (G.mem_outEdgesOf B (b₀, q₀)).2 ⟨hq₀, hb₀⟩⟩, ?_, ?_⟩
    · intro e he
      exact (G.mem_edgeFinset e).2 ((G.mem_outEdgesOf B e).1 he).1
    · intro u hu v _ hadj
      rw [hP] at hu
      exact (G.mem_outEdgesOf B (u, v)).2 ⟨hadj, hu⟩
  have hcondB : G.SyncCondB Y := by
    refine ⟨Or.inr (hP.symm ▸ h.exit_outTwins), fun u hu ↦ ?_⟩
    rw [hP] at hu
    rw [hS]
    exact h.exit_outTwins.succSet_eq u hu b₀ hb₀
  by_cases hA : G.SyncCondA Y
  · exact Or.inl ⟨hblk, hA, hcondB⟩
  · exact Or.inr ⟨hblk, hcondB, hA, by rw [hP]; exact hB2⟩

/-- **Lemma 1 (`lem:clust_SP`, `main.tex:206-209`)**:
For any cluster `G[V']` with entry vertices `A` and exit vertices `B`, the incoming edges of `A`
form an FSP or FHSP and the outgoing edges of `B` form an FSP or BHSP. -/
theorem lemma_clust_SP {G : StDAG V} {V' : Finset V} (h : G.IsCluster V') :
    (G.IsFSP (G.inEdgesOf (G.entrySet V')) ∨ G.IsFHSP (G.inEdgesOf (G.entrySet V'))) ∧
    (G.IsFSP (G.outEdgesOf (G.exitSet V')) ∨ G.IsBHSP (G.outEdgesOf (G.exitSet V'))) :=
  ⟨cluster_incoming_edges_isFSP_or_isFHSP h, cluster_outgoing_edges_isFSP_or_isBHSP h⟩

/-! ### Lemma 2 (`lem:maxsp`, `main.tex:219-226`): Every FSP is an MSP -/

/-- Any syncpoint sharing an edge with an FSP is a subset of that FSP. -/
theorem isSyncpoint_subset_of_isFSP_overlap {G : StDAG V} {X Y : Finset (V × V)}
    (hX : G.IsFSP X) (hY : G.IsSyncpoint Y) (hov : ∃ e : V × V, e ∈ X ∧ e ∈ Y) :
    Y ⊆ X := by
  rcases hov with ⟨⟨u₀, v₀⟩, hX₀, hY₀⟩
  have hu₀X : u₀ ∈ startVerts X := (mem_startVerts X u₀).2 ⟨v₀, hX₀⟩
  have hv₀X : v₀ ∈ endVerts X := (mem_endVerts X v₀).2 ⟨u₀, hX₀⟩
  have hu₀Y : u₀ ∈ startVerts Y := (mem_startVerts Y u₀).2 ⟨v₀, hY₀⟩
  have hv₀Y : v₀ ∈ endVerts Y := (mem_endVerts Y v₀).2 ⟨u₀, hY₀⟩
  intro ⟨u, v⟩ huv
  have huY : u ∈ startVerts Y := (mem_startVerts Y u).2 ⟨v, huv⟩
  have hvY : v ∈ endVerts Y := (mem_endVerts Y v).2 ⟨u, huv⟩
  have hadj : G.Adj u v := hY.adj_of_mem huY hvY
  rcases (G.isSyncpoint_iff Y).1 hY with hYF | hYFH | hYBH
  · have hPeq : startVerts Y = startVerts X := by
      rw [← hYF.condA.predSet_eq v₀ hv₀Y, hX.condA.predSet_eq v₀ hv₀X]
    have huX : u ∈ startVerts X := hPeq ▸ huY
    have hvX : v ∈ endVerts X := by
      rw [← hX.condB.succSet_eq u huX, G.mem_succSet]
      exact hadj
    exact hX.block.complete u huX v hvX hadj
  · have hPeq : startVerts Y = startVerts X := by
      rw [← hYFH.condA.predSet_eq v₀ hv₀Y, hX.condA.predSet_eq v₀ hv₀X]
    have huX : u ∈ startVerts X := hPeq ▸ huY
    have hvX : v ∈ endVerts X := by
      rw [← hX.condB.succSet_eq u huX, G.mem_succSet]
      exact hadj
    exact hX.block.complete u huX v hvX hadj
  · have hSeq : endVerts Y = endVerts X := by
      rw [← hYBH.condB.succSet_eq u₀ hu₀Y, hX.condB.succSet_eq u₀ hu₀X]
    have hvX : v ∈ endVerts X := hSeq ▸ hvY
    have huX : u ∈ startVerts X := by
      rw [← hX.condA.predSet_eq v hvX, G.mem_predSet]
      exact hadj
    exact hX.block.complete u huX v hvX hadj

/-- **Lemma 2 (`lem:maxsp`, `main.tex:219-222`)**:
A Fullsyncpoint is always a Maximum Syncpoint. -/
theorem lemma_maxsp {G : StDAG V} {X : Finset (V × V)} (hX : G.IsFSP X) : G.IsMSP X := by
  refine ⟨(G.isSyncpoint_iff X).2 (Or.inl hX), fun Y hY hXY ↦ ?_⟩
  rcases hX.block.nonempty with ⟨e, heX⟩
  have hsub : Y ⊆ X := isSyncpoint_subset_of_isFSP_overlap hX hY ⟨e, heX, hXY.1 heX⟩
  exact hXY.2 hsub

/-- No distinct MSP can share an edge with an FSP. -/
theorem eq_of_isFSP_isMSP_overlap {G : StDAG V} {X Y : Finset (V × V)}
    (hX : G.IsFSP X) (hY : G.IsMSP Y) (hov : ∃ e : V × V, e ∈ X ∧ e ∈ Y) :
    Y = X := by
  have hsub : Y ⊆ X := isSyncpoint_subset_of_isFSP_overlap hX hY.isSyncpoint hov
  by_contra hne
  exact hY.maximal X ((G.isSyncpoint_iff X).2 (Or.inl hX))
    (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)

/-! ### Lemma 3 (`lem:sp_front_end`, `main.tex:228-235`): Source and target edge sets are FSPs -/

/-- The set of edges leaving the unique source vertex `s`. -/
noncomputable def sourceOutEdges (G : StDAG V) : Finset (V × V) :=
  G.outEdgesOf {G.s}

/-- Membership in `sourceOutEdges`. -/
@[simp]
theorem mem_sourceOutEdges (G : StDAG V) (e : V × V) :
    e ∈ G.sourceOutEdges ↔ e.1 = G.s ∧ G.Adj G.s e.2 := by
  simp only [sourceOutEdges, mem_outEdgesOf, Finset.mem_singleton]
  constructor
  · rintro ⟨hadj, he⟩
    exact ⟨he, he ▸ hadj⟩
  · rintro ⟨he, hadj⟩
    exact ⟨he.symm ▸ hadj, he⟩

/-- The set of edges entering the unique target vertex `t`. -/
noncomputable def targetInEdges (G : StDAG V) : Finset (V × V) :=
  G.inEdgesOf {G.t}

/-- Membership in `targetInEdges`. -/
@[simp]
theorem mem_targetInEdges (G : StDAG V) (e : V × V) :
    e ∈ G.targetInEdges ↔ e.2 = G.t ∧ G.Adj e.1 G.t := by
  simp only [targetInEdges, mem_inEdgesOf, Finset.mem_singleton]
  constructor
  · rintro ⟨hadj, he⟩
    exact ⟨he, he ▸ hadj⟩
  · rintro ⟨he, hadj⟩
    exact ⟨he.symm ▸ hadj, he⟩

/-- **Lemma 3 (source part, `lem:sp_front_end`, `main.tex:228-231`)**:
In a non-redundant st-DAG with `s ≠ t`, the set of edges leaving `s` is an FSP. -/
theorem lemma_sp_front (G : StDAG V) (hnr : G.IsNonRedundant) (hst : G.s ≠ G.t) :
    G.IsFSP G.sourceOutEdges := by
  rcases G.exists_succ_of_ne_target hst with ⟨v₀, hv₀⟩
  have hP : startVerts G.sourceOutEdges = {G.s} := by
    ext u
    simp only [mem_startVerts, mem_sourceOutEdges, Finset.mem_singleton]
    exact ⟨fun ⟨_, he, _⟩ ↦ he, fun h ↦ ⟨v₀, h, hv₀⟩⟩
  have hS : endVerts G.sourceOutEdges = G.succSet G.s := by
    ext v
    simp only [mem_endVerts, mem_sourceOutEdges, mem_succSet]
    exact ⟨fun ⟨_, _, hadj⟩ ↦ hadj, fun hadj ↦ ⟨G.s, rfl, hadj⟩⟩
  have hblk : G.IsCompleteEdgeBlock G.sourceOutEdges := by
    refine ⟨⟨(G.s, v₀), (G.mem_sourceOutEdges (G.s, v₀)).2 ⟨rfl, hv₀⟩⟩, ?_, ?_⟩
    · intro e he
      rcases (G.mem_sourceOutEdges e).1 he with ⟨h1, hadj⟩
      exact (G.mem_edgeFinset e).2 (h1.symm ▸ hadj)
    · intro u hu v _ hadj
      rw [hP, Finset.mem_singleton] at hu
      exact (G.mem_sourceOutEdges (u, v)).2 ⟨hu, hu ▸ hadj⟩
  have hpred : ∀ v ∈ endVerts G.sourceOutEdges, G.predSet v = startVerts G.sourceOutEdges := by
    intro v hv
    rw [hS, mem_succSet] at hv
    rw [hP]
    exact G.predSet_eq_singleton_source hnr hv
  have hcondA : G.SyncCondA G.sourceOutEdges := by
    refine ⟨?_, hpred⟩
    have hSne : (endVerts G.sourceOutEdges).Nonempty := ⟨v₀, by rw [hS, mem_succSet]; exact hv₀⟩
    have hpos : 1 ≤ (endVerts G.sourceOutEdges).card := Finset.card_pos.2 hSne
    by_cases h1 : (endVerts G.sourceOutEdges).card = 1
    · exact Or.inl h1
    · refine Or.inr ⟨by omega, fun u hu v hv ↦ ?_⟩
      rw [hpred u hu, hpred v hv]
  have hcondB : G.SyncCondB G.sourceOutEdges := by
    refine ⟨Or.inl (by rw [hP, Finset.card_singleton]), fun u hu ↦ ?_⟩
    rw [hP, Finset.mem_singleton] at hu
    rw [hu, hS]
  exact ⟨hblk, hcondA, hcondB⟩

/-- **Lemma 3 (target part, `lem:sp_front_end`, `main.tex:228-231`)**:
In a non-redundant st-DAG with `s ≠ t`, the set of edges entering `t` is an FSP. -/
theorem lemma_sp_end (G : StDAG V) (hnr : G.IsNonRedundant) (hst : G.s ≠ G.t) :
    G.IsFSP G.targetInEdges := by
  rcases G.exists_pred_of_ne_source hst.symm with ⟨u₀, hu₀⟩
  have hS : endVerts G.targetInEdges = {G.t} := by
    ext v
    simp only [mem_endVerts, mem_targetInEdges, Finset.mem_singleton]
    exact ⟨fun ⟨_, he, _⟩ ↦ he, fun h ↦ ⟨u₀, h, hu₀⟩⟩
  have hP : startVerts G.targetInEdges = G.predSet G.t := by
    ext u
    simp only [mem_startVerts, mem_targetInEdges, mem_predSet]
    exact ⟨fun ⟨_, _, hadj⟩ ↦ hadj, fun hadj ↦ ⟨G.t, rfl, hadj⟩⟩
  have hblk : G.IsCompleteEdgeBlock G.targetInEdges := by
    refine ⟨⟨(u₀, G.t), (G.mem_targetInEdges (u₀, G.t)).2 ⟨rfl, hu₀⟩⟩, ?_, ?_⟩
    · intro e he
      rcases (G.mem_targetInEdges e).1 he with ⟨h2, hadj⟩
      exact (G.mem_edgeFinset e).2 (h2.symm ▸ hadj)
    · intro u _ v hv hadj
      rw [hS, Finset.mem_singleton] at hv
      exact (G.mem_targetInEdges (u, v)).2 ⟨hv, hv ▸ hadj⟩
  have hsucc : ∀ u ∈ startVerts G.targetInEdges, G.succSet u = endVerts G.targetInEdges := by
    intro u hu
    rw [hP, mem_predSet] at hu
    rw [hS]
    exact G.succSet_eq_singleton_target hnr hu
  have hcondA : G.SyncCondA G.targetInEdges := by
    refine ⟨Or.inl (by rw [hS, Finset.card_singleton]), fun v hv ↦ ?_⟩
    rw [hS, Finset.mem_singleton] at hv
    rw [hv, hP]
  have hcondB : G.SyncCondB G.targetInEdges := by
    refine ⟨?_, hsucc⟩
    have hPne : (startVerts G.targetInEdges).Nonempty := ⟨u₀, by rw [hP, mem_predSet]; exact hu₀⟩
    have hpos : 1 ≤ (startVerts G.targetInEdges).card := Finset.card_pos.2 hPne
    by_cases h1 : (startVerts G.targetInEdges).card = 1
    · exact Or.inl h1
    · refine Or.inr ⟨by omega, fun u hu v hv ↦ ?_⟩
      rw [hsucc u hu, hsucc v hv]
  exact ⟨hblk, hcondA, hcondB⟩

/-- **Lemma 3 (`lem:sp_front_end`, `main.tex:228-231`)**:
In a non-redundant st-DAG with `s ≠ t`, both the set of edges leaving `s` and the set of
edges entering `t` are FSPs. -/
theorem lemma_sp_front_end (G : StDAG V) (hnr : G.IsNonRedundant) (hst : G.s ≠ G.t) :
    G.IsFSP G.sourceOutEdges ∧ G.IsFSP G.targetInEdges :=
  ⟨G.lemma_sp_front hnr hst, G.lemma_sp_end hnr hst⟩

/-! ### Structural MSP properties, BHSP/FHSP overlap, and cardinality bound (`N < k · n²`) -/

/-- If a BHSP `X` and an FHSP `Y` share an edge, then `P_X ⊆ P_Y` and `S_Y ⊆ S_X`. -/
theorem bhsp_fhsp_overlap_subset {G : StDAG V} {X Y : Finset (V × V)}
    (hX : G.IsBHSP X) (hY : G.IsFHSP Y) (hov : ∃ e : V × V, e ∈ X ∧ e ∈ Y) :
    startVerts X ⊆ startVerts Y ∧ endVerts Y ⊆ endVerts X := by
  rcases hov with ⟨⟨u₀, v₀⟩, hX₀, hY₀⟩
  have hu₀X : u₀ ∈ startVerts X := (mem_startVerts X u₀).2 ⟨v₀, hX₀⟩
  have hv₀X : v₀ ∈ endVerts X := (mem_endVerts X v₀).2 ⟨u₀, hX₀⟩
  have hu₀Y : u₀ ∈ startVerts Y := (mem_startVerts Y u₀).2 ⟨v₀, hY₀⟩
  have hv₀Y : v₀ ∈ endVerts Y := (mem_endVerts Y v₀).2 ⟨u₀, hY₀⟩
  have hXsp : G.IsSyncpoint X := (G.isSyncpoint_iff X).2 (Or.inr (Or.inr hX))
  have hYsp : G.IsSyncpoint Y := (G.isSyncpoint_iff Y).2 (Or.inr (Or.inl hY))
  constructor
  · intro u hu
    have huv₀ : G.Adj u v₀ := hXsp.adj_of_mem hu hv₀X
    rw [← hY.condA.predSet_eq v₀ hv₀Y, G.mem_predSet]
    exact huv₀
  · intro v hv
    have hu₀v : G.Adj u₀ v := hYsp.adj_of_mem hu₀Y hv
    rw [← hX.condB.succSet_eq u₀ hu₀X, G.mem_succSet]
    exact hu₀v

/-- A syncpoint's `endVerts` never contains `s`. -/
theorem IsSyncpoint.source_notMem_endVerts {G : StDAG V} {X : Finset (V × V)}
    (hX : G.IsSyncpoint X) : G.s ∉ endVerts X := by
  intro hs
  rcases (mem_endVerts X G.s).1 hs with ⟨u, hu⟩
  have hadj : G.Adj u G.s := hX.adj_of_mem ((mem_startVerts X u).2 ⟨G.s, hu⟩) hs
  exact G.not_adj_source u hadj

/-- A syncpoint's `startVerts` never contains `t`. -/
theorem IsSyncpoint.target_notMem_startVerts {G : StDAG V} {X : Finset (V × V)}
    (hX : G.IsSyncpoint X) : G.t ∉ startVerts X := by
  intro ht
  rcases (mem_startVerts X G.t).1 ht with ⟨v, hv⟩
  have hadj : G.Adj G.t v := hX.adj_of_mem ht ((mem_endVerts X v).2 ⟨G.t, hv⟩)
  exact G.not_adj_target v hadj

/-- Two distinct MSPs satisfying `SyncCondA` (i.e., FSP or FHSP) have disjoint `endVerts`. -/
theorem msp_endVerts_disjoint_of_condA {G : StDAG V} {X Y : Finset (V × V)}
    (hX : G.IsMSP X) (hY : G.IsMSP Y) (hXA : G.SyncCondA X) (hYA : G.SyncCondA Y)
    (hne : X ≠ Y) : Disjoint (endVerts X) (endVerts Y) := by
  classical
  rw [Finset.disjoint_left]
  intro v hvX hvY
  have hPeq : startVerts X = startVerts Y := by
    rw [← hXA.predSet_eq v hvX, hYA.predSet_eq v hvY]
  set Z := X ∪ Y
  have hPZ : startVerts Z = startVerts X := by
    ext u
    rw [mem_startVerts]
    constructor
    · rintro ⟨w, hw⟩
      rcases Finset.mem_union.1 hw with hwX | hwY
      · exact (mem_startVerts X u).2 ⟨w, hwX⟩
      · rw [hPeq]
        exact (mem_startVerts Y u).2 ⟨w, hwY⟩
    · intro hu
      rcases (mem_startVerts X u).1 hu with ⟨w, hw⟩
      exact ⟨w, Finset.mem_union_left _ hw⟩
  have hSZ : endVerts Z = endVerts X ∪ endVerts Y := by
    ext w
    rw [mem_endVerts, Finset.mem_union]
    constructor
    · rintro ⟨u, hu⟩
      rcases Finset.mem_union.1 hu with huX | huY
      · exact Or.inl ((mem_endVerts X w).2 ⟨u, huX⟩)
      · exact Or.inr ((mem_endVerts Y w).2 ⟨u, huY⟩)
    · rintro (hw | hw)
      · rcases (mem_endVerts X w).1 hw with ⟨u, hu⟩
        exact ⟨u, Finset.mem_union_left _ hu⟩
      · rcases (mem_endVerts Y w).1 hw with ⟨u, hu⟩
        exact ⟨u, Finset.mem_union_right _ hu⟩
  have hpredZ : ∀ w ∈ endVerts Z, G.predSet w = startVerts Z := by
    intro w hw
    rw [hPZ]
    rw [hSZ, Finset.mem_union] at hw
    rcases hw with hwX | hwY
    · exact hXA.predSet_eq w hwX
    · rw [hPeq]
      exact hYA.predSet_eq w hwY
  have hblkZ : G.IsCompleteEdgeBlock Z := by
    refine ⟨?_, ?_, ?_⟩
    · rcases hX.isSyncpoint.block.nonempty with ⟨e, he⟩
      exact ⟨e, Finset.mem_union_left _ he⟩
    · intro e he
      rcases Finset.mem_union.1 he with heX | heY
      · exact hX.isSyncpoint.block.subset_edges heX
      · exact hY.isSyncpoint.block.subset_edges heY
    · intro u hu w hw _
      rw [hPZ] at hu
      rw [hSZ, Finset.mem_union] at hw
      rcases hw with hwX | hwY
      · exact Finset.mem_union_left _
          (by rw [hX.isSyncpoint.eq_product]; exact Finset.mem_product.2 ⟨hu, hwX⟩)
      · exact Finset.mem_union_right _
          (by rw [hY.isSyncpoint.eq_product]; exact Finset.mem_product.2 ⟨hPeq ▸ hu, hwY⟩)
  have hSpos : 1 ≤ (endVerts Z).card :=
    Finset.card_pos.2 ⟨v, by rw [hSZ]; exact Finset.mem_union_left _ hvX⟩
  have hcondAZ : G.SyncCondA Z := by
    refine ⟨?_, hpredZ⟩
    by_cases h1 : (endVerts Z).card = 1
    · exact Or.inl h1
    · exact Or.inr ⟨by omega, fun a ha b hb ↦ by rw [hpredZ a ha, hpredZ b hb]⟩
  have hZsp : G.IsSyncpoint Z := by
    by_cases hBZ : G.SyncCondB Z
    · exact (G.isSyncpoint_iff Z).2 (Or.inl ⟨hblkZ, hcondAZ, hBZ⟩)
    · have hS2 : 2 ≤ (endVerts Z).card := by
        by_contra hlt
        have h1 : (endVerts Z).card = 1 := by omega
        have hXpos : 1 ≤ (endVerts X).card := Finset.card_pos.2 hX.isSyncpoint.endVerts_nonempty
        have hYpos : 1 ≤ (endVerts Y).card := Finset.card_pos.2 hY.isSyncpoint.endVerts_nonempty
        have hSX : endVerts X = endVerts Z :=
          Finset.eq_of_subset_of_card_le (by rw [hSZ]; exact Finset.subset_union_left) (by omega)
        have hSY : endVerts Y = endVerts Z :=
          Finset.eq_of_subset_of_card_le (by rw [hSZ]; exact Finset.subset_union_right) (by omega)
        have hXY : X = Y := by
          rw [hX.isSyncpoint.eq_product, hY.isSyncpoint.eq_product, hPeq, hSX, hSY]
        exact hne hXY
      exact (G.isSyncpoint_iff Z).2 (Or.inr (Or.inl ⟨hblkZ, hcondAZ, hBZ, hS2⟩))
  have hZX : Z = X := by
    by_contra hne'
    exact hX.maximal Z hZsp
      (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left, Ne.symm hne'⟩)
  have hZY : Z = Y := by
    by_contra hne'
    exact hY.maximal Z hZsp
      (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_right, Ne.symm hne'⟩)
  exact hne (hZX.symm.trans hZY)

/-- Two distinct MSPs satisfying `SyncCondB` (i.e., FSP or BHSP) have disjoint `startVerts`. -/
theorem msp_startVerts_disjoint_of_condB {G : StDAG V} {X Y : Finset (V × V)}
    (hX : G.IsMSP X) (hY : G.IsMSP Y) (hXB : G.SyncCondB X) (hYB : G.SyncCondB Y)
    (hne : X ≠ Y) : Disjoint (startVerts X) (startVerts Y) := by
  classical
  rw [Finset.disjoint_left]
  intro u huX huY
  have hSeq : endVerts X = endVerts Y := by
    rw [← hXB.succSet_eq u huX, hYB.succSet_eq u huY]
  set Z := X ∪ Y
  have hSZ : endVerts Z = endVerts X := by
    ext w
    rw [mem_endVerts]
    constructor
    · rintro ⟨a, ha⟩
      rcases Finset.mem_union.1 ha with haX | haY
      · exact (mem_endVerts X w).2 ⟨a, haX⟩
      · rw [hSeq]
        exact (mem_endVerts Y w).2 ⟨a, haY⟩
    · intro hw
      rcases (mem_endVerts X w).1 hw with ⟨a, ha⟩
      exact ⟨a, Finset.mem_union_left _ ha⟩
  have hPZ : startVerts Z = startVerts X ∪ startVerts Y := by
    ext a
    rw [mem_startVerts, Finset.mem_union]
    constructor
    · rintro ⟨w, hw⟩
      rcases Finset.mem_union.1 hw with hwX | hwY
      · exact Or.inl ((mem_startVerts X a).2 ⟨w, hwX⟩)
      · exact Or.inr ((mem_startVerts Y a).2 ⟨w, hwY⟩)
    · rintro (ha | ha)
      · rcases (mem_startVerts X a).1 ha with ⟨w, hw⟩
        exact ⟨w, Finset.mem_union_left _ hw⟩
      · rcases (mem_startVerts Y a).1 ha with ⟨w, hw⟩
        exact ⟨w, Finset.mem_union_right _ hw⟩
  have hsuccZ : ∀ a ∈ startVerts Z, G.succSet a = endVerts Z := by
    intro a ha
    rw [hSZ]
    rw [hPZ, Finset.mem_union] at ha
    rcases ha with haX | haY
    · exact hXB.succSet_eq a haX
    · rw [hSeq]
      exact hYB.succSet_eq a haY
  have hblkZ : G.IsCompleteEdgeBlock Z := by
    refine ⟨?_, ?_, ?_⟩
    · rcases hX.isSyncpoint.block.nonempty with ⟨e, he⟩
      exact ⟨e, Finset.mem_union_left _ he⟩
    · intro e he
      rcases Finset.mem_union.1 he with heX | heY
      · exact hX.isSyncpoint.block.subset_edges heX
      · exact hY.isSyncpoint.block.subset_edges heY
    · intro a ha w hw _
      rw [hSZ] at hw
      rw [hPZ, Finset.mem_union] at ha
      rcases ha with haX | haY
      · exact Finset.mem_union_left _
          (by rw [hX.isSyncpoint.eq_product]; exact Finset.mem_product.2 ⟨haX, hw⟩)
      · exact Finset.mem_union_right _
          (by rw [hY.isSyncpoint.eq_product]; exact Finset.mem_product.2 ⟨haY, hSeq ▸ hw⟩)
  have hPpos : 1 ≤ (startVerts Z).card :=
    Finset.card_pos.2 ⟨u, by rw [hPZ]; exact Finset.mem_union_left _ huX⟩
  have hcondBZ : G.SyncCondB Z := by
    refine ⟨?_, hsuccZ⟩
    by_cases h1 : (startVerts Z).card = 1
    · exact Or.inl h1
    · exact Or.inr ⟨by omega, fun a ha b hb ↦ by rw [hsuccZ a ha, hsuccZ b hb]⟩
  have hZsp : G.IsSyncpoint Z := by
    by_cases hAZ : G.SyncCondA Z
    · exact (G.isSyncpoint_iff Z).2 (Or.inl ⟨hblkZ, hAZ, hcondBZ⟩)
    · have hP2 : 2 ≤ (startVerts Z).card := by
        by_contra hlt
        have h1 : (startVerts Z).card = 1 := by omega
        have hXpos : 1 ≤ (startVerts X).card :=
          Finset.card_pos.2 hX.isSyncpoint.startVerts_nonempty
        have hYpos : 1 ≤ (startVerts Y).card :=
          Finset.card_pos.2 hY.isSyncpoint.startVerts_nonempty
        have hPX : startVerts X = startVerts Z :=
          Finset.eq_of_subset_of_card_le (by rw [hPZ]; exact Finset.subset_union_left) (by omega)
        have hPY : startVerts Y = startVerts Z :=
          Finset.eq_of_subset_of_card_le (by rw [hPZ]; exact Finset.subset_union_right) (by omega)
        have hXY : X = Y := by
          rw [hX.isSyncpoint.eq_product, hY.isSyncpoint.eq_product, hSeq, hPX, hPY]
        exact hne hXY
      exact (G.isSyncpoint_iff Z).2 (Or.inr (Or.inr ⟨hblkZ, hcondBZ, hAZ, hP2⟩))
  have hZX : Z = X := by
    by_contra hne'
    exact hX.maximal Z hZsp
      (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left, Ne.symm hne'⟩)
  have hZY : Z = Y := by
    by_contra hne'
    exact hY.maximal Z hZsp
      (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_right, Ne.symm hne'⟩)
  exact hne (hZX.symm.trans hZY)

/-- An st-DAG with `n = |V|` vertices has at most `2 * (n - 1)` Maximum Syncpoints. -/
theorem mspCount_le_two_mul_pred (G : StDAG V) :
    G.mspCount ≤ 2 * (Fintype.card V - 1) := by
  classical
  set Aset := G.mspFinset.filter (fun X ↦ G.SyncCondA X)
  set Bset := G.mspFinset.filter (fun X ↦ G.SyncCondB X)
  have hcov : G.mspFinset ⊆ Aset ∪ Bset := by
    intro X hX
    have hmsp : G.IsMSP X := (G.mem_mspFinset X).1 hX
    rcases (G.isSyncpoint_iff X).1 hmsp.isSyncpoint with hF | hFH | hBH
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hX, hF.condA⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hX, hFH.condA⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hX, hBH.condB⟩)
  have hAcard : Aset.card ≤ Fintype.card V - 1 := by
    have hdisj : Set.PairwiseDisjoint (Aset : Set (Finset (V × V))) endVerts := by
      intro X hX Y hY hne
      have hXm := Finset.mem_filter.1 hX
      have hYm := Finset.mem_filter.1 hY
      exact msp_endVerts_disjoint_of_condA ((G.mem_mspFinset X).1 hXm.1)
        ((G.mem_mspFinset Y).1 hYm.1) hXm.2 hYm.2 hne
    have hsum_le : ∑ X ∈ Aset, (endVerts X).card ≤ (Finset.univ.erase G.s).card := by
      rw [← Finset.card_biUnion hdisj]
      refine Finset.card_le_card fun v hv ↦ ?_
      rcases Finset.mem_biUnion.1 hv with ⟨X, hX, hvX⟩
      have hXm := Finset.mem_filter.1 hX
      have hsp := ((G.mem_mspFinset X).1 hXm.1).isSyncpoint
      exact Finset.mem_erase.2
        ⟨fun hvs ↦ hsp.source_notMem_endVerts (hvs ▸ hvX), Finset.mem_univ v⟩
    have hone_le : Aset.card ≤ ∑ X ∈ Aset, (endVerts X).card := by
      calc Aset.card = ∑ _X ∈ Aset, 1 := by simp
        _ ≤ ∑ X ∈ Aset, (endVerts X).card := Finset.sum_le_sum fun X hX ↦ by
            have hXm := Finset.mem_filter.1 hX
            exact Finset.card_pos.2 ((G.mem_mspFinset X).1 hXm.1).isSyncpoint.endVerts_nonempty
    have herase : (Finset.univ.erase G.s).card = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ G.s), Finset.card_univ]
    omega
  have hBcard : Bset.card ≤ Fintype.card V - 1 := by
    have hdisj : Set.PairwiseDisjoint (Bset : Set (Finset (V × V))) startVerts := by
      intro X hX Y hY hne
      have hXm := Finset.mem_filter.1 hX
      have hYm := Finset.mem_filter.1 hY
      exact msp_startVerts_disjoint_of_condB ((G.mem_mspFinset X).1 hXm.1)
        ((G.mem_mspFinset Y).1 hYm.1) hXm.2 hYm.2 hne
    have hsum_le : ∑ X ∈ Bset, (startVerts X).card ≤ (Finset.univ.erase G.t).card := by
      rw [← Finset.card_biUnion hdisj]
      refine Finset.card_le_card fun u hu ↦ ?_
      rcases Finset.mem_biUnion.1 hu with ⟨X, hX, huX⟩
      have hXm := Finset.mem_filter.1 hX
      have hsp := ((G.mem_mspFinset X).1 hXm.1).isSyncpoint
      exact Finset.mem_erase.2
        ⟨fun hut ↦ hsp.target_notMem_startVerts (hut ▸ huX), Finset.mem_univ u⟩
    have hone_le : Bset.card ≤ ∑ X ∈ Bset, (startVerts X).card := by
      calc Bset.card = ∑ _X ∈ Bset, 1 := by simp
        _ ≤ ∑ X ∈ Bset, (startVerts X).card := Finset.sum_le_sum fun X hX ↦ by
            have hXm := Finset.mem_filter.1 hX
            exact Finset.card_pos.2 ((G.mem_mspFinset X).1 hXm.1).isSyncpoint.startVerts_nonempty
    have herase : (Finset.univ.erase G.t).card = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ G.t), Finset.card_univ]
    omega
  have hle : G.mspFinset.card ≤ Aset.card + Bset.card :=
    le_trans (Finset.card_le_card hcov) (Finset.card_union_le Aset Bset)
  rw [G.mspCount_eq]
  omega

/-- For any nontrivial non-redundant st-DAG, `1 ≤ maxSyncpointWidth G` and `N < k · n²`
(justifying `main.tex:711`: `k · n² > N`). -/
theorem mspCount_lt_width_mul_sq (G : StDAG V) (hnr : G.IsNonRedundant) (hst : G.s ≠ G.t) :
    1 ≤ G.maxSyncpointWidth ∧ G.mspCount < G.maxSyncpointWidth * (Fintype.card V) ^ 2 := by
  have hmsp_s : G.IsMSP G.sourceOutEdges := lemma_maxsp (G.lemma_sp_front hnr hst)
  have hk1 : 1 ≤ G.maxSyncpointWidth := by
    have hpos : 1 ≤ (endVerts G.sourceOutEdges).card :=
      Finset.card_pos.2 hmsp_s.isSyncpoint.endVerts_nonempty
    exact le_trans hpos (G.card_endVerts_le_maxSyncpointWidth hmsp_s)
  have hn2 : 2 ≤ Fintype.card V := by
    classical
    have : ({G.s, G.t} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
    rw [Finset.card_pair hst] at this
    exact this
  have hN : G.mspCount ≤ 2 * (Fintype.card V - 1) := G.mspCount_le_two_mul_pred
  have hsq : 2 * (Fintype.card V - 1) < (Fintype.card V) ^ 2 := by
    have h1 : 2 * Fintype.card V < Fintype.card V * Fintype.card V + 2 := by nlinarith
    rw [sq]
    omega
  have hmul : (Fintype.card V) ^ 2 ≤ G.maxSyncpointWidth * (Fintype.card V) ^ 2 :=
    Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨hk1, lt_of_le_of_lt hN (lt_of_lt_of_le hsq hmul)⟩

/-! ### Lemma 4 (`main.tex:345-352`): The MSP-DAG `G^M` is an st-DAG -/

/-- A single step `X ⇝ Y` of type 1 (along an st-path) sends every `p ∈ P_X` strictly forward
to a fixed witness `u ∈ P_Y`. -/
private theorem mspPrecedes_path_step {G : StDAG V} {X Y : G.MSP}
    (h : ∃ p : List (V × V), G.IsStPath p ∧
      ∃ (i j : Fin p.length), i < j ∧ p[i] ∈ X.1 ∧ p[j] ∈ Y.1) :
    ∃ u ∈ startVerts Y.1, ∀ p ∈ startVerts X.1, G.StrictReaches p u := by
  rcases h with ⟨path, hpath, i, j, hij, hi, hj⟩
  have hreach : G.Reaches path[i].2 path[j].1 :=
    G.reaches_of_edgePath_lt hpath.mem_edges hpath.isChain hij
  refine ⟨path[j].1, (mem_startVerts Y.1 _).2 ⟨path[j].2, hj⟩, fun p hp ↦ ?_⟩
  have hv : path[i].2 ∈ endVerts X.1 := (mem_endVerts X.1 _).2 ⟨path[i].1, hi⟩
  have hpv : G.Adj p path[i].2 := X.2.isSyncpoint.adj_of_mem hp hv
  exact Relation.TransGen.head' hpv hreach

/-- The MSP precedence relation `⇝` is acyclic. -/
theorem mspPrecedes_acyclic (G : StDAG V) : Relation.Acyclic G.mspPrecedes := by
  refine ⟨fun X hXX ↦ ?_⟩
  have hcycle : ∀ {A B : G.MSP}, Relation.TransGen G.mspPrecedes A B →
      (∃ u ∈ startVerts B.1, ∀ p ∈ startVerts A.1, G.StrictReaches p u) ∨
      (G.IsBHSP A.1 ∧ G.IsFHSP B.1 ∧ startVerts A.1 ⊆ startVerts B.1) := by
    intro A B hAB
    induction hAB with
    | @single B hstep =>
      rcases (G.mspPrecedes_iff A B).1 hstep |>.2 with hpath | ⟨hov, hBH, hFH⟩
      · exact Or.inl (mspPrecedes_path_step hpath)
      · exact Or.inr ⟨hBH, hFH, (bhsp_fhsp_overlap_subset hBH hFH hov).1⟩
    | @tail B C _ hBC ih =>
      rcases ih with ⟨u, huB, hAu⟩ | ⟨hBHA, hFHB, hsubAB⟩
      · rcases (G.mspPrecedes_iff B C).1 hBC |>.2 with hpath | ⟨hov, hBHB, hFHC⟩
        · rcases mspPrecedes_path_step hpath with ⟨w, hwC, hBw⟩
          exact Or.inl ⟨w, hwC, fun p hp ↦ Relation.TransGen.trans (hAu p hp) (hBw u huB)⟩
        · have hsub := bhsp_fhsp_overlap_subset hBHB hFHC hov
          exact Or.inl ⟨u, hsub.1 huB, hAu⟩
      · rcases (G.mspPrecedes_iff B C).1 hBC |>.2 with hpath | ⟨_, hBHB, _⟩
        · rcases mspPrecedes_path_step hpath with ⟨w, hwC, hBw⟩
          exact Or.inl ⟨w, hwC, fun p hp ↦ hBw p (hsubAB hp)⟩
        · exact absurd hFHB.condA hBHB.not_condA
  rcases hcycle hXX with ⟨u, huX, hXu⟩ | ⟨hBH, hFH, _⟩
  · exact G.acyclic.irrefl u (hXu u huX)
  · exact hBH.not_condA hFH.condA

/-- The MSP-DAG `G^M` is acyclic. -/
theorem mspDigraph_acyclic (G : StDAG V) : Relation.Acyclic G.mspDigraph.Adj := by
  refine ⟨fun X hXX ↦ G.mspPrecedes_acyclic.irrefl X ?_⟩
  have hlift : ∀ {A B : G.MSP}, Relation.TransGen G.mspDigraph.Adj A B →
      Relation.TransGen G.mspPrecedes A B := by
    intro A B hAB
    induction hAB with
    | single h =>
      exact Relation.TransGen.single
        (G.mspPrecedes_of_mspImmPrecedes ((G.mspDigraph_adj _ _).1 h))
    | tail _ h ih =>
      exact Relation.TransGen.tail ih
        (G.mspPrecedes_of_mspImmPrecedes ((G.mspDigraph_adj _ _).1 h))
  exact hlift hXX

/-- No edge-path in an st-DAG can contain two edges from the same syncpoint `X`. -/
theorem not_two_edges_in_syncpoint_of_edgePath (G : StDAG V) {X : Finset (V × V)}
    (hX : G.IsSyncpoint X) {p : List (V × V)}
    (hadj : ∀ e ∈ p, G.Adj e.1 e.2) (hch : p.IsChain (fun e₁ e₂ ↦ e₁.2 = e₂.1))
    {i j : Fin p.length} (hij : i < j) (hi : p[i] ∈ X) (hj : p[j] ∈ X) : False := by
  have hreach : G.Reaches p[i].2 p[j].1 := G.reaches_of_edgePath_lt hadj hch hij
  have hv : p[i].2 ∈ endVerts X := (mem_endVerts X _).2 ⟨p[i].1, hi⟩
  have hu : p[j].1 ∈ startVerts X := (mem_startVerts X _).2 ⟨p[j].2, hj⟩
  have hback : G.Adj p[j].1 p[i].2 := hX.adj_of_mem hu hv
  exact G.acyclic.irrefl p[i].2 (Relation.TransGen.tail' hreach hback)

/-- The source MSP `X_s = sourceOutEdges G` is the unique source of `G.mspDigraph`. -/
theorem mspDigraph_unique_source (G : StDAG V) (hnr : G.IsNonRedundant) (hst : G.s ≠ G.t) :
    let srcMSP : G.MSP := ⟨G.sourceOutEdges, lemma_maxsp (G.lemma_sp_front hnr hst)⟩
    ∀ Y : G.MSP, (∀ Z : G.MSP, ¬ G.mspDigraph.Adj Z Y) ↔ Y = srcMSP := by
  intro srcMSP Y
  have hFSPs : G.IsFSP G.sourceOutEdges := G.lemma_sp_front hnr hst
  constructor
  · intro hnoin
    by_contra hne
    rcases Y.2.isSyncpoint.startVerts_nonempty with ⟨u, hu⟩
    rcases (mem_startVerts Y.1 u).1 hu with ⟨v, huv⟩
    have hadj_uv : G.Adj u v :=
      Y.2.isSyncpoint.adj_of_mem hu ((mem_endVerts Y.1 v).2 ⟨u, huv⟩)
    rcases G.exists_stPath_containing_edge hadj_uv with ⟨p, hp, j, hpj⟩
    have hplen : 0 < p.length := List.length_pos_iff.2 hp.ne_nil
    have hp0 : p[0]'hplen ∈ G.sourceOutEdges := by
      have h0head : (p[0]'hplen).1 = G.s := by
        simpa [List.head_eq_getElem_zero] using hp.head_fst
      have h0adj : G.Adj (p[0]'hplen).1 (p[0]'hplen).2 :=
        hp.mem_edges _ (List.getElem_mem hplen)
      exact (G.mem_sourceOutEdges _).2 ⟨h0head, h0head ▸ h0adj⟩
    have hj_pos : 0 < j.1 := by
      by_contra h0
      have hj0 : j.1 = 0 := by omega
      have hov : p[j] ∈ G.sourceOutEdges ∧ p[j] ∈ Y.1 := by
        refine ⟨?_, hpj ▸ huv⟩
        have hidx : p[j] = p[0]'hplen := by
          simp only [Fin.getElem_fin, hj0]
        rw [hidx]
        exact hp0
      have heq : Y.1 = G.sourceOutEdges := eq_of_isFSP_isMSP_overlap hFSPs Y.2 ⟨p[j], hov.1, hov.2⟩
      exact hne (Subtype.ext heq)
    classical
    let idxSet : Finset (Fin p.length) :=
      Finset.univ.filter (fun k : Fin p.length ↦ k < j ∧ ∃ Z : G.MSP, p[k] ∈ Z.1)
    have hidx_ne : idxSet.Nonempty := by
      refine ⟨⟨0, hplen⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.mk_lt_mk.2 hj_pos, ?_⟩⟩
      exact ⟨srcMSP, hp0⟩
    let i : Fin p.length := idxSet.max' hidx_ne
    have hi_mem := Finset.mem_filter.1 (Finset.max'_mem idxSet hidx_ne)
    have hij : i < j := hi_mem.2.1
    rcases hi_mem.2.2 with ⟨Z, hZi⟩
    have hZY : Z ≠ Y := by
      intro hEq
      subst hEq
      exact G.not_two_edges_in_syncpoint_of_edgePath Z.2.isSyncpoint
        hp.mem_edges hp.isChain hij hZi (hpj ▸ huv)
    have himm : G.mspDigraph.Adj Z Y := by
      rw [G.mspDigraph_adj, G.mspImmPrecedes_iff]
      refine ⟨hZY, Or.inl ⟨p, hp, i, j, hij, hZi, hpj ▸ huv, ?_⟩⟩
      intro k hik hkj W hWk
      have hk_in : k ∈ idxSet := Finset.mem_filter.2 ⟨Finset.mem_univ _, hkj, ⟨W, hWk⟩⟩
      exact not_lt_of_ge (Finset.le_max' idxSet k hk_in) hik
    exact hnoin Z himm
  · rintro rfl Z hZ
    rw [G.mspDigraph_adj, G.mspImmPrecedes_iff] at hZ
    rcases hZ.2 with ⟨p, hp, i, j, hij, _, hj, _⟩ | ⟨_, _, hFH⟩
    · have hj_src : p[j].1 = G.s := ((G.mem_sourceOutEdges _).1 hj).1
      have hreach : G.Reaches p[i].2 p[j].1 :=
        G.reaches_of_edgePath_lt hp.mem_edges hp.isChain hij
      have hi_adj : G.Adj p[i].1 p[i].2 := hp.mem_edges _ (List.getElem_mem i.2)
      rw [hj_src] at hreach
      rcases Relation.ReflTransGen.cases_tail hreach with heq | ⟨w, _, hws⟩
      · exact G.not_adj_source p[i].1 (heq ▸ hi_adj)
      · exact G.not_adj_source w hws
    · exact hFH.not_condB hFSPs.condB

/-- The target MSP `X_t = targetInEdges G` is the unique target of `G.mspDigraph`. -/
theorem mspDigraph_unique_target (G : StDAG V) (hnr : G.IsNonRedundant) (hst : G.s ≠ G.t) :
    let tgtMSP : G.MSP := ⟨G.targetInEdges, lemma_maxsp (G.lemma_sp_end hnr hst)⟩
    ∀ X : G.MSP, (∀ Z : G.MSP, ¬ G.mspDigraph.Adj X Z) ↔ X = tgtMSP := by
  intro tgtMSP X
  have hFSPt : G.IsFSP G.targetInEdges := G.lemma_sp_end hnr hst
  constructor
  · intro hnoout
    by_contra hne
    rcases X.2.isSyncpoint.startVerts_nonempty with ⟨u, hu⟩
    rcases (mem_startVerts X.1 u).1 hu with ⟨v, huv⟩
    have hadj_uv : G.Adj u v :=
      X.2.isSyncpoint.adj_of_mem hu ((mem_endVerts X.1 v).2 ⟨u, huv⟩)
    rcases G.exists_stPath_containing_edge hadj_uv with ⟨p, hp, i, hpi⟩
    have hplen : 0 < p.length := List.length_pos_iff.2 hp.ne_nil
    let lastIdx : Fin p.length := ⟨p.length - 1, by omega⟩
    have hplast_mem : p[lastIdx] ∈ G.targetInEdges := by
      have h2 : p[lastIdx].2 = G.t := by
        simpa [lastIdx, List.getLast_eq_getElem] using hp.getLast_snd
      have hadj_last : G.Adj p[lastIdx].1 p[lastIdx].2 :=
        hp.mem_edges _ (List.getElem_mem lastIdx.2)
      exact (G.mem_targetInEdges _).2 ⟨h2, h2 ▸ hadj_last⟩
    have hi_lt : i < lastIdx := by
      by_contra hge
      have hge' : p.length - 1 ≤ i.1 := by
        simpa [lastIdx, Fin.lt_def] using hge
      have hil : i = lastIdx :=
        Fin.ext (show i.1 = lastIdx.1 by dsimp [lastIdx]; have := i.2; omega)
      have hov : p[i] ∈ G.targetInEdges ∧ p[i] ∈ X.1 := ⟨hil ▸ hplast_mem, hpi ▸ huv⟩
      have heq : X.1 = G.targetInEdges := eq_of_isFSP_isMSP_overlap hFSPt X.2 ⟨p[i], hov.1, hov.2⟩
      exact hne (Subtype.ext heq)
    classical
    let idxSet : Finset (Fin p.length) :=
      Finset.univ.filter (fun k : Fin p.length ↦ i < k ∧ ∃ Z : G.MSP, p[k] ∈ Z.1)
    have hidx_ne : idxSet.Nonempty :=
      ⟨lastIdx, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi_lt, ⟨tgtMSP, hplast_mem⟩⟩⟩
    let j : Fin p.length := idxSet.min' hidx_ne
    have hj_mem := Finset.mem_filter.1 (Finset.min'_mem idxSet hidx_ne)
    have hij : i < j := hj_mem.2.1
    rcases hj_mem.2.2 with ⟨Z, hZj⟩
    have hXZ : X ≠ Z := by
      intro hEq
      subst hEq
      exact G.not_two_edges_in_syncpoint_of_edgePath X.2.isSyncpoint
        hp.mem_edges hp.isChain hij (hpi ▸ huv) hZj
    have himm : G.mspDigraph.Adj X Z := by
      rw [G.mspDigraph_adj, G.mspImmPrecedes_iff]
      refine ⟨hXZ, Or.inl ⟨p, hp, i, j, hij, hpi ▸ huv, hZj, ?_⟩⟩
      intro k hik hkj W hWk
      have hk_in : k ∈ idxSet := Finset.mem_filter.2 ⟨Finset.mem_univ _, hik, ⟨W, hWk⟩⟩
      exact not_lt_of_ge (Finset.min'_le idxSet k hk_in) hkj
    exact hnoout Z himm
  · rintro rfl Z hZ
    rw [G.mspDigraph_adj, G.mspImmPrecedes_iff] at hZ
    rcases hZ.2 with ⟨p, hp, i, j, hij, hi, _, _⟩ | ⟨_, hBH, _⟩
    · have hi_tgt : p[i].2 = G.t := ((G.mem_targetInEdges _).1 hi).1
      have hreach : G.Reaches p[i].2 p[j].1 :=
        G.reaches_of_edgePath_lt hp.mem_edges hp.isChain hij
      have hj_adj : G.Adj p[j].1 p[j].2 := hp.mem_edges _ (List.getElem_mem j.2)
      rw [hi_tgt] at hreach
      rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨w, htw, _⟩
      · exact G.not_adj_target p[j].2 (heq ▸ hj_adj)
      · exact G.not_adj_target w htw
    · exact hBH.not_condA hFSPt.condA

/-- **Lemma 4 (construction, `main.tex:345-347`)**:
For any non-redundant st-DAG `G` with `s ≠ t`, its MSP-DAG `G^M` is itself an `StDAG`. -/
noncomputable def mspStDAG (G : StDAG V) (hnr : G.IsNonRedundant) (hst : G.s ≠ G.t) :
    let _ : Fintype G.MSP := Fintype.ofFinite G.MSP
    StDAG G.MSP :=
  let _ : Fintype G.MSP := Fintype.ofFinite G.MSP
  { digraph := G.mspDigraph
    s := ⟨G.sourceOutEdges, lemma_maxsp (G.lemma_sp_front hnr hst)⟩
    t := ⟨G.targetInEdges, lemma_maxsp (G.lemma_sp_end hnr hst)⟩
    acyclic := G.mspDigraph_acyclic
    unique_source := G.mspDigraph_unique_source hnr hst
    unique_target := G.mspDigraph_unique_target hnr hst }

/-- **Lemma 4 (`main.tex:345-347`)**:
The MSP-DAG `G^M` of a non-redundant st-DAG with `s ≠ t` is an st-DAG whose unique source MSP
and unique target MSP are both Fullsyncpoints (FSPs). -/
theorem lemma_msp_dag_stDAG (G : StDAG V) (hnr : G.IsNonRedundant) (hst : G.s ≠ G.t) :
    let _ : Fintype G.MSP := Fintype.ofFinite G.MSP
    let GM := G.mspStDAG hnr hst
    GM.digraph = G.mspDigraph ∧ G.IsFSP GM.s.1 ∧ G.IsFSP GM.t.1 := by
  let _ : Fintype G.MSP := Fintype.ofFinite G.MSP
  exact ⟨rfl, G.lemma_sp_front hnr hst, G.lemma_sp_end hnr hst⟩

end StDAG

end Papers.arxiv_2603_26538
