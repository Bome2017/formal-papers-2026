module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Chung, Sawyer Jack Robertson, "Optimal
   Transport on Graphs and Stochastically Evolving Trees", arXiv:2608.14839,
   https://arxiv.org/abs/2608.14839. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_14839.StateGraph

import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge

/-!
# Polytope Edge Lifting to State Graph Adjacency

This module formalizes the polytope-edge lifting mechanism of Section 3 of Chung and Robertson
(`arXiv:2608.14839`):

1. **Cycle-free feasible flow membership**: `mem_flowPolytope_of_isFeasibleFlow_of_no_directedCycle`
   shows that any feasible dart flow $K$ without opposing $2$-cycles or directed cycles lies in
   $\mathcal{K}(\mu, \nu)$.
2. **Lifting polytope edges**:
   `exists_stateGraph_adj_of_isAdjacentVertex` proves that every edge $\{K_1, K_2\}$ of the
   $(\mu, \nu)$-tree polytope $\mathcal{K}(\mu, \nu)$ whose midpoint $\frac{1}{2}(K_1 + K_2)$
   contains no directed cycles lifts to an adjacent pair of spanning trees $S_1 \sim S_2$ in
   $\mathbb{T}(G)$ with $\mathsf{k}[S_1] = K_1$ and $\mathsf{k}[S_2] = K_2$.
   `exists_fiber_walk_then_adj_of_isAdjacentVertex` provides the fiber-traversal lifting for an
   arbitrary starting tree $T \in \mathsf{k}^{-1}[K_1]$ (first walking inside the connected
   constant-flow fiber $\mathsf{k}^{-1}[K_1]$ before taking a single edge exchange to
   $\mathsf{k}^{-1}[K_2]$; see `README.md#formalization-notes`).

## Main declarations

- `Papers.arxiv_2608_14839.mem_flowPolytope_of_isFeasibleFlow_of_no_directedCycle`
- `Papers.arxiv_2608_14839.exists_stateGraph_adj_of_isAdjacentVertex`
- `Papers.arxiv_2608_14839.exists_fiber_walk_then_adj_of_isAdjacentVertex`

## Source correspondence

- `version_05.tex` (`arXiv:2608.14839`, Section 3):
  - `\label{lem:adjacency-in-K}`: `exists_stateGraph_adj_of_isAdjacentVertex`,
    `exists_fiber_walk_then_adj_of_isAdjacentVertex`.

## Formalization Notes

- `\label{lem:adjacency-in-K}` (`version_05.tex`, lines 677–713):
  (a) a fixed tree $T \in \mathsf{k}^{-1}[K_1]$ may omit two or more edges of $F_2 \setminus F_1$ on
  the unique cycle $C \subseteq F_1 \cup F_2$, so $T$ first traverses a neutral path in
  $\mathsf{k}^{-1}[K_1]$ to reach a tree $S_1 \in \mathsf{k}^{-1}[K_1]$ adjacent in $\mathbb{T}(G)$
  to some $S_2 \in \mathsf{k}^{-1}[K_2]$; and (b) when $\frac{1}{2}(K_1 + K_2)$ contains a directed
  cycle, an edge $\{K_1, K_2\}$ of the bounded polytope $\mathcal{K}(\mu, \nu)$ need not lift to
  adjacent fibers in $\mathbb{T}(G)$. See `README.md#formalization-notes`.
-/

@[expose] public section

open Convex MeasureTheory Set SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2608_14839

section PolytopeEdgeLifting

variable {V : Type*} (G : SimpleGraph V)

private lemma support_mapLe {H G' : SimpleGraph V} (hle : H ≤ G') {a b : V} (q : H.Walk a b) :
    (q.mapLe hle).support = q.support := by
  induction q with
  | nil => rfl
  | cons _ _ ih => simp [Walk.mapLe, ih]

private lemma edges_mapLe {H G' : SimpleGraph V} (hle : H ≤ G') {a b : V} (q : H.Walk a b) :
    (q.mapLe hle).edges = q.edges := by
  induction q with
  | nil => rfl
  | cons _ _ ih => simp [Walk.mapLe, ih]

private lemma isCycle_mapLe {H G' : SimpleGraph V} (hle : H ≤ G') {u : V} {q : H.Walk u u}
    (hq : q.IsCycle) : (q.mapLe hle).IsCycle := by
  rw [Walk.isCycle_def, Walk.isTrail_def] at hq ⊢
  refine ⟨?_, fun hnil ↦ hq.2.1 (by cases q <;> simp [Walk.mapLe] at hnil ⊢), ?_⟩
  · rw [edges_mapLe]; exact hq.1
  · rw [support_mapLe]; exact hq.2.2

private lemma walk_dart_incidence_sum [DecidableEq V] (v : V) {a b : V} (r : G.Walk a b) :
    (r.darts.map fun d : G.Dart ↦
      (if d.fst = v then (1 : ℝ) else 0) - (if d.snd = v then 1 else 0)).sum =
      (if a = v then (1 : ℝ) else 0) - (if b = v then 1 else 0) := by
  induction r with
  | nil => simp
  | cons _ _ ih => simp only [Walk.darts_cons, List.map_cons, List.sum_cons, ih]; ring

/-- Any feasible dart flow `K` with no directed cycles (including no opposing 2-cycles) lies in
`flowPolytope G μ ν`. -/
theorem mem_flowPolytope_of_isFeasibleFlow_of_no_directedCycle [Fintype V]
    (hconn : G.Connected) {μ ν : V → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν)
    {K : G.Dart → ℝ} (hK : IsFeasibleFlow G μ ν K)
    (hno2 : ∀ d : G.Dart, K d = 0 ∨ K d.symm = 0)
    (hnodir : ∀ (u : V) (p : G.Walk u u), p.IsCycle → ¬ ∀ d ∈ p.darts, 0 < K d) :
    K ∈ flowPolytope G μ ν := by
  classical
  let _ : Fintype G.Dart := finDart G
  let X : V → V → ℝ := netDartFlow G K
  have hX_skew : IsSkewFlow G X := ⟨fun u v ↦ by
    by_cases h : G.Adj u v
    · simp [X, netDartFlow_apply, dite_eq_left h, dite_eq_left h.symm]
    · have h' : ¬ G.Adj v u := fun hvu ↦ h hvu.symm
      simp [X, netDartFlow_apply, dite_eq_right fun ha ↦ False.elim (h ha),
        dite_eq_right fun ha ↦ False.elim (h' ha)],
    fun u v h ↦ dite_eq_right fun ha ↦ False.elim (h ha)⟩
  have hpos_eq : posDartFlow G X = K := by
    ext d
    simp only [posDartFlow_apply, X, netDartFlow_apply, dite_eq_left d.adj]
    have hsym_eq : (⟨(d.snd, d.fst), d.adj.symm⟩ : G.Dart) = d.symm := by cases d; rfl
    rw [hsym_eq]
    rcases hno2 d with hd0 | hsym0
    · rw [hd0, zero_sub, max_eq_right (neg_nonpos.mpr (hK.nonneg d.symm))]
    · rw [hsym0, sub_zero, max_eq_left (hK.nonneg d)]
  have hcons : ∀ v : V, ∑ w : V, X v w = μ v - ν v := by
    intro v
    have h1 : biOrientedIncidence G (posDartFlow G X) v = μ v - ν v := by
      rw [hpos_eq]; exact congrFun hK.incidence_eq v
    have h2 : ∑ w : V, netDartFlow G (posDartFlow G X) v w = μ v - ν v := by
      rw [← h1, biOrientedIncidence_apply]
      let pair : V → Finset G.Dart := fun w ↦
        if h : G.Adj v w then {⟨(v, w), h⟩, ⟨(w, v), h.symm⟩} else ∅
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset V) pair := by
        intro w₁ _ w₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro d hd₁ hd₂
        by_cases h₁ : G.Adj v w₁ <;> by_cases h₂ : G.Adj v w₂
        · simp only [pair, dite_eq_left h₁, dite_eq_left h₂, Finset.mem_insert,
            Finset.mem_singleton] at hd₁ hd₂
          have hvne₁ : v ≠ w₁ := G.ne_of_adj h₁
          have hvne₂ : v ≠ w₂ := G.ne_of_adj h₂
          rcases hd₁ with rfl | rfl <;> rcases hd₂ with h | h
          · exact hne (congrArg (fun x : G.Dart ↦ x.snd) h)
          · exact hvne₂ (congrArg (fun x : G.Dart ↦ x.fst) h)
          · exact hvne₁ (congrArg (fun x : G.Dart ↦ x.fst) h).symm
          · exact hne (congrArg (fun x : G.Dart ↦ x.fst) h)
        · simp [pair, dite_eq_right fun h ↦ False.elim (h₂ h)] at hd₂
        · simp [pair, dite_eq_right fun h ↦ False.elim (h₁ h)] at hd₁
        · simp [pair, dite_eq_right fun h ↦ False.elim (h₁ h)] at hd₁
      let S : Finset G.Dart := Finset.univ.biUnion pair
      have hsub :
          ∑ e : G.Dart, (if e.fst = v then (1 : ℝ) else if e.snd = v then -1 else 0) *
            posDartFlow G X e =
          ∑ e ∈ S, (if e.fst = v then (1 : ℝ) else if e.snd = v then -1 else 0) *
            posDartFlow G X e := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun e _ he ↦ ?_
        by_cases h1' : e.fst = v
        · exfalso; apply he
          refine Finset.mem_biUnion.mpr ⟨e.snd, Finset.mem_univ _, ?_⟩
          have hadj : G.Adj v e.snd := h1' ▸ e.adj
          simp only [pair, dite_eq_left hadj, Finset.mem_insert, Finset.mem_singleton]
          left; cases e; cases h1'; rfl
        · by_cases h2' : e.snd = v
          · exfalso; apply he
            refine Finset.mem_biUnion.mpr ⟨e.fst, Finset.mem_univ _, ?_⟩
            have hadj : G.Adj v e.fst := (h2' ▸ e.adj).symm
            simp only [pair, dite_eq_left hadj, Finset.mem_insert, Finset.mem_singleton]
            right; cases e; cases h2'; rfl
          · simp [h1', h2']
      rw [hsub, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases h : G.Adj v w
      · simp only [pair, dite_eq_left h]
        have hne_d : (⟨(v, w), h⟩ : G.Dart) ≠ ⟨(w, v), h.symm⟩ := fun eq ↦
          G.ne_of_adj h (congrArg (fun d : G.Dart ↦ d.fst) eq)
        rw [Finset.sum_pair hne_d]
        have hvw_ne : v ≠ w := G.ne_of_adj h
        simp only [netDartFlow_apply, dite_eq_left h, ite_true, Ne.symm hvw_ne, ite_false,
          one_mul, neg_one_mul]
        ring
      · simp [pair, dite_eq_right fun ha ↦ False.elim (h ha), netDartFlow_apply]
    have hnet_id : netDartFlow G (posDartFlow G X) = X := by
      ext u w
      by_cases h : G.Adj u w
      · simp only [netDartFlow_apply, dite_eq_left h, posDartFlow_apply]
        rw [hX_skew.1 w u]
        rcases le_total 0 (X u w) with hs | hs
        · rw [max_eq_left hs, max_eq_right (neg_nonpos.mpr hs), sub_zero]
        · rw [max_eq_right hs, max_eq_left (neg_nonneg.mpr hs), zero_sub, neg_neg]
      · simp [netDartFlow_apply, dite_eq_right fun ha ↦ False.elim (h ha), hX_skew.2 u w h]
    rwa [hnet_id] at h2
  rw [← hpos_eq]
  refine posDartFlow_mem_flowPolytope_of_no_directedCycle G hconn hμ hν
    (skewSupportEdges X).card rfl hX_skew hcons fun u p hp hall ↦ hnodir u p hp fun d hd ↦ ?_
  have hXpos := hall d hd
  simp only [X, netDartFlow_apply, dite_eq_left d.adj] at hXpos
  have hsym_eq : (⟨(d.snd, d.fst), d.adj.symm⟩ : G.Dart) = d.symm := by cases d; rfl
  rw [hsym_eq] at hXpos
  linarith [hK.nonneg d.symm]

private lemma isAcyclic_fromEdgeSet_insert [DecidableEq V] {H_edges : Finset (Sym2 V)}
    (hH : (fromEdgeSet (H_edges : Set (Sym2 V))).IsAcyclic) {a b : V} (hab : a ≠ b)
    (hnr : ¬ (fromEdgeSet (H_edges : Set (Sym2 V))).Reachable a b) :
    (fromEdgeSet ((insert s(a, b) H_edges : Finset (Sym2 V)) : Set (Sym2 V))).IsAcyclic := by
  let H : SimpleGraph V := fromEdgeSet (H_edges : Set (Sym2 V))
  let H' : SimpleGraph V := fromEdgeSet ((insert s(a, b) H_edges : Finset (Sym2 V)) : Set (Sym2 V))
  have hHH' : H ≤ H' := fromEdgeSet_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
  rw [isAcyclic_iff_forall_isBridge]
  intro e he
  induction e using Sym2.inductionOn with
  | _ u v =>
    have hadj' : H'.Adj u v := he
    rw [isBridge_iff_forall_walk_mem_edges]
    intro w
    by_contra hno_uv
    by_cases huv_ab : s(u, v) = s(a, b)
    · have hwH : H.Reachable u v := by
        have hab_not_mem : s(a, b) ∉ w.edges := (congrArg (· ∉ w.edges) huv_ab).mp hno_uv
        clear he hadj' hno_uv huv_ab
        induction w with
        | nil => exact Reachable.refl _
        | @cons x y z hxy r ih =>
          have hxy_mem := (fromEdgeSet_adj ..).mp hxy
          have hxyH : s(x, y) ∈ (H_edges : Set (Sym2 V)) := by
            rw [Finset.coe_insert, Set.mem_insert_iff] at hxy_mem
            exact hxy_mem.1.resolve_left fun h ↦
              hab_not_mem ((congrArg (· ∈ (Walk.cons hxy r).edges) h).mp List.mem_cons_self)
          exact (Adj.reachable ((fromEdgeSet_adj ..).mpr ⟨hxyH, hxy_mem.2⟩)).trans
            (ih fun hm ↦ hab_not_mem (List.mem_cons_of_mem _ hm))
      rcases Sym2.eq_iff.mp huv_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnr hwH
      · exact hnr hwH.symm
    · have hadj_mem := (fromEdgeSet_adj ..).mp hadj'
      have huvH : s(u, v) ∈ (H_edges : Set (Sym2 V)) := by
        rw [Finset.coe_insert, Set.mem_insert_iff] at hadj_mem
        exact hadj_mem.1.resolve_left huv_ab
      have hbr : H.IsBridge s(u, v) :=
        isAcyclic_iff_forall_isBridge.mp hH ((fromEdgeSet_adj ..).mpr ⟨huvH, hadj_mem.2⟩)
      let H₀ : SimpleGraph V := H \ fromEdgeSet {s(u, v)}
      have hnot_H₀ : ¬ H₀.Reachable u v := by
        intro hr
        obtain ⟨q⟩ := hr
        have hmem : s(u, v) ∈ q.edges := by
          simpa using (isBridge_iff_forall_walk_mem_edges.mp hbr) (q.mapLe sdiff_le)
        have hq_edges := q.edges_subset_edgeSet hmem
        simp [H₀] at hq_edges
      have hdecomp : ∀ {x y : V} (r : H'.Walk x y), s(u, v) ∉ r.edges →
          H₀.Reachable x y ∨
            ((H₀.Reachable x a ∨ H₀.Reachable x b) ∧ (H₀.Reachable a y ∨ H₀.Reachable b y)) := by
        intro x y r
        induction r with
        | nil => intro _; exact Or.inl (Reachable.refl _)
        | @cons x y z hxy r' ih =>
          intro hno
          have hne_uv : s(x, y) ≠ s(u, v) := fun h ↦ hno (h ▸ List.mem_cons_self)
          have hno' : s(u, v) ∉ r'.edges := fun h ↦ hno (List.mem_cons_of_mem _ h)
          have hxy_mem := (fromEdgeSet_adj ..).mp hxy
          rw [Finset.coe_insert, Set.mem_insert_iff] at hxy_mem
          rcases hxy_mem.1 with hxy_ab | hxy_H
          · have hxa_or_b : H₀.Reachable x a ∨ H₀.Reachable x b := by
              rcases Sym2.eq_iff.mp hxy_ab with ⟨hx, _⟩ | ⟨hx, _⟩
              · exact Or.inl (hx ▸ Reachable.refl x)
              · exact Or.inr (hx ▸ Reachable.refl x)
            have hya_or_b : H₀.Reachable a y ∨ H₀.Reachable b y := by
              rcases Sym2.eq_iff.mp hxy_ab with ⟨_, hy⟩ | ⟨_, hy⟩
              · exact Or.inr (hy ▸ Reachable.refl y)
              · exact Or.inl (hy ▸ Reachable.refl y)
            rcases ih hno' with hyz | ⟨_, hzy⟩
            · exact Or.inr ⟨hxa_or_b, hya_or_b.imp (fun h ↦ h.trans hyz) (fun h ↦ h.trans hyz)⟩
            · exact Or.inr ⟨hxa_or_b, hzy⟩
          · have hxy₀ : H₀.Adj x y := by
              refine ⟨(fromEdgeSet_adj ..).mpr ⟨hxy_H, hxy_mem.2⟩, ?_⟩
              rw [fromEdgeSet_adj]
              rintro ⟨h1, _⟩
              exact hne_uv (Set.mem_singleton_iff.mp h1)
            rcases ih hno' with hyz | ⟨hyab, hzab⟩
            · exact Or.inl ((Adj.reachable hxy₀).trans hyz)
            · exact Or.inr ⟨hyab.imp (fun h ↦ (Adj.reachable hxy₀).trans h)
                (fun h ↦ (Adj.reachable hxy₀).trans h), hzab⟩
      have hadjH : H.Adj u v := (fromEdgeSet_adj ..).mpr ⟨huvH, hadj_mem.2⟩
      rcases hdecomp w hno_uv with huv₀ | ⟨huab, hvab⟩
      · exact hnot_H₀ huv₀
      · rcases huab with hua | hub <;> rcases hvab with hav | hbv
        · exact hnot_H₀ (hua.trans hav)
        · exact hnr ((hua.mono sdiff_le).symm.trans
            ((Adj.reachable hadjH).trans (hbv.mono sdiff_le).symm))
        · exact hnr ((hav.mono sdiff_le).trans
            ((Adj.reachable hadjH.symm).trans (hub.mono sdiff_le)))
        · exact hnot_H₀ (hub.trans hbv)

/-- **Lifting polytope edges (`\label{lem:adjacency-in-K}`, existential form)**: for any two
adjacent vertices `K₁, K₂` of `flowPolytope G μ ν` whose sum `K₁ + K₂` contains no opposing
2-cycles or directed cycles, there exist adjacent spanning trees `S₁ ~ S₂` in `stateGraph G`
representing `K₁` and `K₂`. -/
theorem exists_stateGraph_adj_of_isAdjacentVertex [Fintype V] (hconn : G.Connected)
    {μ ν : V → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν)
    {K₁ K₂ : G.Dart → ℝ} (hadj : IsAdjacentVertex (flowPolytope G μ ν) K₁ K₂)
    (hno2 : ∀ d : G.Dart, (K₁ + K₂) d = 0 ∨ (K₁ + K₂) d.symm = 0)
    (hnodir : ∀ (u : V) (p : G.Walk u u), p.IsCycle → ¬ ∀ d ∈ p.darts, 0 < (K₁ + K₂) d) :
    ∃ S₁ S₂ : SpanningTree G,
      canonicalTreeFlow G μ ν S₁ = K₁ ∧
      canonicalTreeFlow G μ ν S₂ = K₂ ∧
      (stateGraph G).Adj S₁ S₂ := by
  classical
  let _ : Fintype G.Dart := finDart G
  have hK₁_ext : K₁ ∈ (flowPolytope G μ ν).extremePoints ℝ := hadj.1
  have hK₂_ext : K₂ ∈ (flowPolytope G μ ν).extremePoints ℝ := hadj.2.1
  have hK_ne : K₁ ≠ K₂ := hadj.2.2.1
  have hface : IsFace (flowPolytope G μ ν) (segment ℝ K₁ K₂) := hadj.2.2.2.1
  obtain ⟨T₁₀, hT₁₀⟩ := (extremePoints_flowPolytope_eq_range G hμ hν) ▸ hK₁_ext
  obtain ⟨T₂₀, hT₂₀⟩ := (extremePoints_flowPolytope_eq_range G hμ hν) ▸ hK₂_ext
  let F₁ : Finset (Sym2 V) := flowSupportEdges G K₁
  let F₂ : Finset (Sym2 V) := flowSupportEdges G K₂
  let F : Finset (Sym2 V) := F₁ ∪ F₂
  have hF₁_T₁₀ : F₁ ⊆ T₁₀.1 := by
    change flowSupportEdges G K₁ ⊆ (T₁₀ : Finset (Sym2 V))
    rw [← hT₁₀]; exact flowSupportEdges_canonicalTreeFlow_subset G μ ν T₁₀
  have hF₂_T₂₀ : F₂ ⊆ T₂₀.1 := by
    change flowSupportEdges G K₂ ⊆ (T₂₀ : Finset (Sym2 V))
    rw [← hT₂₀]; exact flowSupportEdges_canonicalTreeFlow_subset G μ ν T₂₀
  have hFG : (F : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e he
    rcases Finset.mem_union.mp (Finset.mem_coe.mp he) with h1 | h2
    · exact T₁₀.2.1 (hF₁_T₁₀ h1)
    · exact T₂₀.2.1 (hF₂_T₂₀ h2)
  let validM₁ : Finset (Finset (Sym2 V)) :=
    F.powerset.filter (fun M ↦ F₁ ⊆ M ∧ (fromEdgeSet (M : Set (Sym2 V))).IsAcyclic)
  let validM₂ : Finset (Finset (Sym2 V)) :=
    F.powerset.filter (fun M ↦ F₂ ⊆ M ∧ (fromEdgeSet (M : Set (Sym2 V))).IsAcyclic)
  have hF₁_valid : F₁ ∈ validM₁ := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr Finset.subset_union_left, Finset.Subset.rfl,
      (isTree_treeGraph G T₁₀).isAcyclic.anti (fromEdgeSet_mono (Finset.coe_subset.mpr hF₁_T₁₀))⟩
  have hF₂_valid : F₂ ∈ validM₂ := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr Finset.subset_union_right, Finset.Subset.rfl,
      (isTree_treeGraph G T₂₀).isAcyclic.anti (fromEdgeSet_mono (Finset.coe_subset.mpr hF₂_T₂₀))⟩
  let pairs : Finset (Finset (Sym2 V) × Finset (Sym2 V)) := validM₁ ×ˢ validM₂
  have hpairs_ne : pairs.Nonempty := ⟨(F₁, F₂), Finset.mem_product.mpr ⟨hF₁_valid, hF₂_valid⟩⟩
  obtain ⟨⟨M₁, M₂⟩, hM_mem, hM_max⟩ := pairs.exists_max_image
    (fun p ↦ p.1.card + p.2.card + (p.1 ∩ p.2).card) hpairs_ne
  obtain ⟨hM₁_v, hM₂_v⟩ := Finset.mem_product.mp hM_mem
  obtain ⟨hM₁_subF, hF₁_M₁, hM₁_acyc⟩ := Finset.mem_filter.mp hM₁_v
  obtain ⟨hM₂_subF, hF₂_M₂, hM₂_acyc⟩ := Finset.mem_filter.mp hM₂_v
  rw [Finset.mem_powerset] at hM₁_subF hM₂_subF
  have hM₁_max_forest : ∀ e ∈ F, e ∉ M₁ →
      ¬ (fromEdgeSet ((insert e M₁ : Finset (Sym2 V)) : Set (Sym2 V))).IsAcyclic := by
    intro e heF heM₁ hacyc'
    have hmem' : (insert e M₁, M₂) ∈ pairs := Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset heF hM₁_subF),
        hF₁_M₁.trans (Finset.subset_insert _ _), hacyc'⟩, hM₂_v⟩
    have hle := hM_max (insert e M₁, M₂) hmem'
    dsimp only at hle
    have hcard_ins : (insert e M₁).card = M₁.card + 1 := Finset.card_insert_of_notMem heM₁
    have hinter_le : (M₁ ∩ M₂).card ≤ (insert e M₁ ∩ M₂).card := Finset.card_le_card
      (Finset.subset_inter (Finset.inter_subset_left.trans (Finset.subset_insert _ _))
        Finset.inter_subset_right)
    omega
  have hM₂_max_forest : ∀ e ∈ F, e ∉ M₂ →
      ¬ (fromEdgeSet ((insert e M₂ : Finset (Sym2 V)) : Set (Sym2 V))).IsAcyclic := by
    intro e heF heM₂ hacyc'
    have hmem' : (M₁, insert e M₂) ∈ pairs := Finset.mem_product.mpr
      ⟨hM₁_v, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset heF hM₂_subF),
        hF₂_M₂.trans (Finset.subset_insert _ _), hacyc'⟩⟩
    have hle := hM_max (M₁, insert e M₂) hmem'
    dsimp only at hle
    have hcard_ins : (insert e M₂).card = M₂.card + 1 := Finset.card_insert_of_notMem heM₂
    have hinter_le : (M₁ ∩ M₂).card ≤ (M₁ ∩ insert e M₂).card := Finset.card_le_card
      (Finset.subset_inter Finset.inter_subset_left
        (Finset.inter_subset_right.trans (Finset.subset_insert _ _)))
    omega
  obtain ⟨T₁, hM₁_T₁⟩ := exists_spanningTree_superset_of_isAcyclic G hconn
    (Finset.coe_subset.mpr hM₁_subF |>.trans hFG) hM₁_acyc
  have hT₁_inter : T₁.1 ∩ F = M₁ := by
    refine Finset.Subset.antisymm (fun e he ↦ ?_) (Finset.subset_inter hM₁_T₁ hM₁_subF)
    obtain ⟨heT₁, heF⟩ := Finset.mem_inter.mp he
    by_contra heM₁
    exact hM₁_max_forest e heF heM₁ ((isTree_treeGraph G T₁).isAcyclic.anti
      (fromEdgeSet_mono (Finset.coe_subset.mpr (Finset.insert_subset heT₁ hM₁_T₁))))
  have hM₁_reach_F : ∀ {x y : V}, (fromEdgeSet (F : Set (Sym2 V))).Reachable x y →
      (fromEdgeSet (M₁ : Set (Sym2 V))).Reachable x y := by
    intro x y hxy
    obtain ⟨w⟩ := hxy
    induction w with
    | nil => exact Reachable.refl _
    | @cons a b c hab _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      rw [fromEdgeSet_adj] at hab
      rcases hab with ⟨habF, hab_ne⟩
      have habF' : s(a, b) ∈ F := Finset.mem_coe.mp habF
      by_cases habM₁ : s(a, b) ∈ M₁
      · exact Adj.reachable ((fromEdgeSet_adj ..).mpr ⟨Finset.mem_coe.mpr habM₁, hab_ne⟩)
      · have hnot := hM₁_max_forest s(a, b) habF' habM₁
        by_contra hnot_reach
        exact hnot (isAcyclic_fromEdgeSet_insert hM₁_acyc hab_ne hnot_reach)
  have hM₂_reach_F : ∀ {x y : V}, (fromEdgeSet (F : Set (Sym2 V))).Reachable x y →
      (fromEdgeSet (M₂ : Set (Sym2 V))).Reachable x y := by
    intro x y hxy
    obtain ⟨w⟩ := hxy
    induction w with
    | nil => exact Reachable.refl _
    | @cons a b c hab _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      rw [fromEdgeSet_adj] at hab
      rcases hab with ⟨habF, hab_ne⟩
      have habF' : s(a, b) ∈ F := Finset.mem_coe.mp habF
      by_cases habM₂ : s(a, b) ∈ M₂
      · exact Adj.reachable ((fromEdgeSet_adj ..).mpr ⟨Finset.mem_coe.mpr habM₂, hab_ne⟩)
      · have hnot := hM₂_max_forest s(a, b) habF' habM₂
        by_contra hnot_reach
        exact hnot (isAcyclic_fromEdgeSet_insert hM₂_acyc hab_ne hnot_reach)
  let E_out : Finset (Sym2 V) := T₁.1 \ F
  have hT₁_split : T₁.1 = M₁ ∪ E_out := by
    ext e
    by_cases he : e ∈ F
    · have h1 : e ∈ M₁ ↔ e ∈ T₁.1 := by
        rw [← hT₁_inter]; simp [he]
      simp [E_out, he, h1]
    · simp only [E_out, Finset.mem_union, Finset.mem_sdiff, he, not_false_eq_true, and_true]
      exact ⟨fun h ↦ Or.inr h, fun h ↦ h.elim (fun hm ↦ hM₁_T₁ hm) id⟩
  let T₂_set : Finset (Sym2 V) := M₂ ∪ E_out
  have hT₂_subG : (T₂_set : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e he
    rcases Finset.mem_union.mp (Finset.mem_coe.mp he) with hM | hO
    · exact hFG (Finset.mem_coe.mpr (hM₂_subF hM))
    · exact T₁.2.1 (Finset.mem_sdiff.mp hO).1
  have hT₂_conn : (fromEdgeSet (T₂_set : Set (Sym2 V))).Connected := by
    have : Nonempty V := hconn.nonempty
    refine ⟨fun x y ↦ ?_⟩
    have hreach₁ : (fromEdgeSet (T₁.1 : Set (Sym2 V))).Reachable x y :=
      (isTree_treeGraph G T₁).connected x y
    obtain ⟨w⟩ := hreach₁
    induction w with
    | nil => exact Reachable.refl _
    | @cons a b c hab _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      rw [fromEdgeSet_adj] at hab
      rcases hab with ⟨habT₁, hab_ne⟩
      have habT₁' : s(a, b) ∈ T₁.1 := Finset.mem_coe.mp habT₁
      by_cases habF : s(a, b) ∈ F
      · have hreachF : (fromEdgeSet (F : Set (Sym2 V))).Reachable a b :=
          Adj.reachable ((fromEdgeSet_adj ..).mpr ⟨Finset.mem_coe.mpr habF, hab_ne⟩)
        exact (hM₂_reach_F hreachF).mono (fromEdgeSet_mono
          (Finset.coe_subset.mpr Finset.subset_union_left))
      · have habO : s(a, b) ∈ E_out := Finset.mem_sdiff.mpr ⟨habT₁', habF⟩
        exact Adj.reachable ((fromEdgeSet_adj ..).mpr
          ⟨Finset.mem_coe.mpr (Finset.mem_union_right _ habO), hab_ne⟩)
  have hT₂_acyc : (fromEdgeSet (T₂_set : Set (Sym2 V))).IsAcyclic := by
    suffices ∀ (S : Finset (Sym2 V)), S ⊆ E_out →
        (fromEdgeSet ((M₂ ∪ S : Finset (Sym2 V)) : Set (Sym2 V))).IsAcyclic from
      this E_out Finset.Subset.rfl
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simpa using hM₂_acyc
    | @insert e S' heS' ih =>
      intro hsub
      have hS'_sub : S' ⊆ E_out := (Finset.subset_insert _ _).trans hsub
      have heO : e ∈ E_out := hsub (Finset.mem_insert_self _ _)
      have heT₁ : e ∈ T₁.1 := (Finset.mem_sdiff.mp heO).1
      have heF : e ∉ F := (Finset.mem_sdiff.mp heO).2
      have hacyc' := ih hS'_sub
      rw [show M₂ ∪ insert e S' = insert e (M₂ ∪ S') by ext; simp]
      induction e using Sym2.inductionOn with
      | _ a b =>
        have hab_ne : a ≠ b := G.ne_of_adj (T₁.2.1 heT₁)
        refine isAcyclic_fromEdgeSet_insert hacyc' hab_ne fun hreach ↦ ?_
        have hreach₁ :
            (fromEdgeSet ((M₁ ∪ S' : Finset (Sym2 V)) : Set (Sym2 V))).Reachable a b := by
          obtain ⟨w⟩ := hreach
          clear hsub heS' hS'_sub hab_ne heO heT₁ heF hacyc' ih
          induction w with
          | nil => exact Reachable.refl _
          | @cons u v z huv _ ihw =>
            refine SimpleGraph.Reachable.trans ?_ ihw
            rw [fromEdgeSet_adj] at huv
            rcases huv with ⟨huv_mem, huv_ne⟩
            rcases Finset.mem_union.mp (Finset.mem_coe.mp huv_mem) with huvM₂ | huvS'
            · have huvF : (fromEdgeSet (F : Set (Sym2 V))).Reachable u v :=
                Adj.reachable ((fromEdgeSet_adj ..).mpr
                  ⟨Finset.mem_coe.mpr (hM₂_subF huvM₂), huv_ne⟩)
              exact (hM₁_reach_F huvF).mono (fromEdgeSet_mono
                (Finset.coe_subset.mpr Finset.subset_union_left))
            · exact Adj.reachable ((fromEdgeSet_adj ..).mpr
                ⟨Finset.mem_coe.mpr (Finset.mem_union_right _ huvS'), huv_ne⟩)
        have hsub_T₁ : M₁ ∪ S' ⊆ T₁.1 \ {s(a, b)} := by
          intro g hg
          rcases Finset.mem_union.mp hg with hgM₁ | hgS'
          · exact Finset.mem_sdiff.mpr ⟨hM₁_T₁ hgM₁,
              Finset.mem_singleton.not.mpr fun hge ↦ heF (hge ▸ hM₁_subF hgM₁)⟩
          · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hS'_sub hgS')).1,
              Finset.mem_singleton.not.mpr fun hge ↦ heS' (hge ▸ hgS')⟩
        have hreach_del :
            (fromEdgeSet ((T₁.1 \ {s(a, b)} : Finset (Sym2 V)) : Set (Sym2 V))).Reachable a b :=
          hreach₁.mono (fromEdgeSet_mono (Finset.coe_subset.mpr hsub_T₁))
        have hadj_T₁ : (treeGraph G T₁).Adj a b := (treeGraph_adj_iff G).mpr heT₁
        have hbr : (treeGraph G T₁).IsBridge s(a, b) :=
          isAcyclic_iff_forall_adj_isBridge.mp (isTree_treeGraph G T₁).isAcyclic hadj_T₁
        have hnot_br : ¬ (treeGraph G T₁ \ fromEdgeSet {s(a, b)}).Reachable a b := by
          intro hr
          obtain ⟨w⟩ := hr
          have hmem : s(a, b) ∈ w.edges := by
            simpa using (isBridge_iff_forall_walk_mem_edges.mp hbr) (w.mapLe sdiff_le)
          have hw_edges := w.edges_subset_edgeSet hmem
          simp at hw_edges
        apply hnot_br
        refine hreach_del.mono fun u v huv ↦ ?_
        rw [fromEdgeSet_adj] at huv
        rcases huv with ⟨huv_mem, huv_ne⟩
        obtain ⟨huvT₁, huv_ne_ab⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp huv_mem)
        simp only [Finset.mem_singleton] at huv_ne_ab
        refine ⟨(treeGraph_adj_iff G).mpr huvT₁, ?_⟩
        rw [fromEdgeSet_adj]
        rintro ⟨h1, _⟩
        exact huv_ne_ab (Set.mem_singleton_iff.mp h1)
  let T₂ : SpanningTree G := ⟨T₂_set, ⟨hT₂_subG, hT₂_conn, hT₂_acyc⟩⟩
  have hT₁_flow : canonicalTreeFlow G μ ν T₁ = K₁ :=
    ((fiber_canonicalTreeFlow_eq G hμ hν T₁₀ T₁).mpr (by
      rw [hT₁₀]
      change F₁ ⊆ (T₁ : Finset (Sym2 V))
      rw [hT₁_split]; exact hF₁_M₁.trans Finset.subset_union_left)).trans hT₁₀
  have hT₂_flow : canonicalTreeFlow G μ ν T₂ = K₂ :=
    ((fiber_canonicalTreeFlow_eq G hμ hν T₂₀ T₂).mpr (by
      rw [hT₂₀]
      change F₂ ⊆ M₂ ∪ E_out; exact hF₂_M₂.trans Finset.subset_union_left)).trans hT₂₀
  have hM₁_disj : Disjoint M₁ E_out := Finset.disjoint_left.mpr fun e heM₁ heO ↦
    (Finset.mem_sdiff.mp heO).2 (hM₁_subF heM₁)
  have hM₂_disj : Disjoint M₂ E_out := Finset.disjoint_left.mpr fun e heM₂ heO ↦
    (Finset.mem_sdiff.mp heO).2 (hM₂_subF heM₂)
  have hcard_M : M₁.card = M₂.card := by
    have h1 : T₁.1.card = M₁.card + E_out.card := by
      rw [hT₁_split, Finset.card_union_of_disjoint hM₁_disj]
    have h2 : T₂.1.card = M₂.card + E_out.card := by
      change (M₂ ∪ E_out).card = M₂.card + E_out.card
      exact Finset.card_union_of_disjoint hM₂_disj
    have h3 : T₁.1.card + 1 = Fintype.card V := T₁.2.card_add_one
    have h4 : T₂.1.card + 1 = Fintype.card V := T₂.2.card_add_one
    omega
  have hdiff_pos : 0 < (M₂ \ M₁).card := by
    by_contra h0
    rw [Nat.not_lt, Nat.le_zero, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
    have hMeq : M₂ = M₁ := Finset.eq_of_subset_of_card_le h0 (by omega)
    have hTeq : T₂ = T₁ := Subtype.ext (by change M₂ ∪ E_out = T₁.1; rw [hMeq, ← hT₁_split])
    exact hK_ne (hT₁_flow.symm.trans (by rw [← hTeq]; exact hT₂_flow))
  by_cases hdiff_one : (M₂ \ M₁).card = 1
  · obtain ⟨e₂, he₂_eq⟩ := Finset.card_eq_one.mp hdiff_one
    have he₂_mem : e₂ ∈ M₂ \ M₁ := by rw [he₂_eq]; exact Finset.mem_singleton_self e₂
    obtain ⟨he₂M₂, he₂M₁⟩ := Finset.mem_sdiff.mp he₂_mem
    have hM₁_sdiff_card : (M₁ \ M₂).card = 1 := by
      have h1 : (M₁ \ M₂).card + (M₁ ∩ M₂).card = M₁.card := Finset.card_sdiff_add_card_inter M₁ M₂
      have h2 : (M₂ \ M₁).card + (M₂ ∩ M₁).card = M₂.card := Finset.card_sdiff_add_card_inter M₂ M₁
      rw [Finset.inter_comm] at h2
      omega
    obtain ⟨e₁, he₁_eq⟩ := Finset.card_eq_one.mp hM₁_sdiff_card
    have he₁_mem : e₁ ∈ M₁ \ M₂ := by rw [he₁_eq]; exact Finset.mem_singleton_self e₁
    obtain ⟨he₁M₁, he₁M₂⟩ := Finset.mem_sdiff.mp he₁_mem
    have he₁T₁ : e₁ ∈ T₁.1 := hM₁_T₁ he₁M₁
    have he₂T₁ : e₂ ∉ T₁.1 := by
      rw [hT₁_split, Finset.mem_union]
      rintro (h | h)
      · exact he₂M₁ h
      · exact (Finset.mem_sdiff.mp h).2 (hM₂_subF he₂M₂)
    have hT₂_eq : T₂.1 = (T₁.1 \ {e₁}) ∪ {e₂} := by
      ext g
      change g ∈ M₂ ∪ E_out ↔ g ∈ (T₁.1 \ {e₁}) ∪ {e₂}
      rw [hT₁_split]
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro (hgM₂ | hgO)
        · by_cases hge₂ : g = e₂
          · exact Or.inr hge₂
          · have hgM₁ : g ∈ M₁ := by
              by_contra hn
              have hmem : g ∈ M₂ \ M₁ := Finset.mem_sdiff.mpr ⟨hgM₂, hn⟩
              rw [he₂_eq, Finset.mem_singleton] at hmem
              exact hge₂ hmem
            have hge₁ : g ≠ e₁ := fun h ↦ he₁M₂ (h ▸ hgM₂)
            exact Or.inl ⟨Or.inl hgM₁, hge₁⟩
        · obtain ⟨_, hgF⟩ := Finset.mem_sdiff.mp hgO
          have hge₁ : g ≠ e₁ := fun h ↦ hgF (h ▸ hM₁_subF he₁M₁)
          exact Or.inl ⟨Or.inr hgO, hge₁⟩
      · rintro (⟨hg_union, hge₁⟩ | rfl)
        · rcases hg_union with hgM₁ | hgO
          · have hgM₂ : g ∈ M₂ := by
              by_contra hn
              have hmem : g ∈ M₁ \ M₂ := Finset.mem_sdiff.mpr ⟨hgM₁, hn⟩
              rw [he₁_eq, Finset.mem_singleton] at hmem
              exact hge₁ hmem
            exact Or.inl hgM₂
          · exact Or.inr hgO
        · exact Or.inl he₂M₂
    exact ⟨T₁, T₂, hT₁_flow, hT₂_flow, stateGraph_adj_of_sdiff_union G he₁T₁ he₂T₁ hT₂_eq⟩
  · exfalso
    have hdiff_ge2 : 2 ≤ (M₂ \ M₁).card := by omega
    let Kmid : G.Dart → ℝ := (1 / 2 : ℝ) • (K₁ + K₂)
    have hK₁_feas := isFeasibleFlow_of_mem_flowPolytope G hμ hν (extremePoints_subset hK₁_ext)
    have hK₂_feas := isFeasibleFlow_of_mem_flowPolytope G hμ hν (extremePoints_subset hK₂_ext)
    have hKmid_pos_edge : ∀ e ∈ F, ∃ d : G.Dart, s(d.fst, d.snd) = e ∧ 0 < Kmid d := by
      intro e heF
      rcases Finset.mem_union.mp heF with h1 | h2
      · obtain ⟨d, hdpos, rfl⟩ := (mem_flowSupportEdges_iff G).mp h1
        refine ⟨d, rfl, ?_⟩
        simp only [Kmid, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        linarith [hK₂_feas.nonneg d]
      · obtain ⟨d, hdpos, rfl⟩ := (mem_flowSupportEdges_iff G).mp h2
        refine ⟨d, rfl, ?_⟩
        simp only [Kmid, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        linarith [hK₁_feas.nonneg d]
    have hM₂_sdiff_F₂ : ∀ e ∈ M₂ \ M₁, e ∈ F₂ \ F₁ := by
      intro e he
      obtain ⟨heM₂, heM₁⟩ := Finset.mem_sdiff.mp he
      have heF₁ : e ∉ F₁ := fun h ↦ heM₁ (hF₁_M₁ h)
      have heF₂ : e ∈ F₂ := by
        rcases Finset.mem_union.mp (hM₂_subF heM₂) with h1 | h2
        · exact False.elim (heF₁ h1)
        · exact h2
      exact Finset.mem_sdiff.mpr ⟨heF₂, heF₁⟩
    obtain ⟨e₂, he₂_mem⟩ := Finset.card_pos.mp (by omega : 0 < (M₂ \ M₁).card)
    have herase_pos : 0 < ((M₂ \ M₁).erase e₂).card := by
      rw [Finset.card_erase_of_mem he₂_mem]; omega
    obtain ⟨e₂', he₂'_erase⟩ := Finset.card_pos.mp herase_pos
    have he₂'_ne : e₂' ≠ e₂ := (Finset.mem_erase.mp he₂'_erase).1
    have he₂'_mem : e₂' ∈ M₂ \ M₁ := (Finset.mem_erase.mp he₂'_erase).2
    have hex_cycle_M₁ : ∀ g ∈ M₂ \ M₁,
        ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ g ∈ p.edges ∧
          ∀ e ∈ p.edges, e ∈ insert g M₁ := by
      intro g hg
      obtain ⟨hgM₂, hgM₁⟩ := Finset.mem_sdiff.mp hg
      induction g using Sym2.inductionOn with
      | _ a b =>
        have habG : G.Adj a b := hFG (Finset.mem_coe.mpr (hM₂_subF hgM₂))
        have hne_ab : a ≠ b := G.ne_of_adj habG
        have hreachF : (fromEdgeSet (F : Set (Sym2 V))).Reachable a b :=
          Adj.reachable ((fromEdgeSet_adj ..).mpr ⟨Finset.mem_coe.mpr (hM₂_subF hgM₂), hne_ab⟩)
        obtain ⟨q⟩ := hM₁_reach_F hreachF
        let q₀ := q.bypass
        have hq₀_path : q₀.IsPath := q.bypass_isPath
        have hleM₁ : fromEdgeSet (M₁ : Set (Sym2 V)) ≤ G :=
          G.fromEdgeSet_le.mpr (Set.sdiff_subset.trans
            (Finset.coe_subset.mpr hM₁_subF |>.trans hFG))
        let cyc : G.Walk b b := Walk.cons habG.symm (q₀.mapLe hleM₁)
        have hq₀_not_ab : s(a, b) ∉ q₀.edges := by
          intro hmem
          have hmemM₁ : s(a, b) ∈ (fromEdgeSet (M₁ : Set (Sym2 V))).edgeSet :=
            q₀.edges_subset_edgeSet hmem
          rw [edgeSet_fromEdgeSet] at hmemM₁
          exact hgM₁ (Finset.mem_coe.mp hmemM₁.1)
        have hcyc_isCycle : cyc.IsCycle := by
          rw [Walk.isCycle_def, Walk.isTrail_def]
          refine ⟨?_, ?_, ?_⟩
          · simp only [cyc, Walk.edges_cons, List.nodup_cons, edges_mapLe, Sym2.eq_swap]
            exact ⟨hq₀_not_ab, hq₀_path.isTrail.edges_nodup⟩
          · intro hnil; simp [cyc] at hnil
          · simp only [cyc, Walk.support_cons, List.tail_cons, support_mapLe]
            exact hq₀_path.support_nodup
        refine ⟨b, cyc, hcyc_isCycle, ?_, fun e he ↦ ?_⟩
        · simp [cyc, Sym2.eq_swap]
        · simp only [cyc, Walk.edges_cons, List.mem_cons, edges_mapLe] at he
          rcases he with rfl | heq₀
          · rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _
          · have hmemM₁ := q₀.edges_subset_edgeSet heq₀
            rw [edgeSet_fromEdgeSet] at hmemM₁
            exact Finset.mem_insert_of_mem (Finset.mem_coe.mp hmemM₁.1)
    obtain ⟨u₁, p₁, hp₁, he₂_p₁, hp₁_sub⟩ := hex_cycle_M₁ e₂ he₂_mem
    have he₂'_not_p₁ : e₂' ∉ p₁.edges := by
      intro hmem
      rcases Finset.mem_insert.mp (hp₁_sub e₂' hmem) with heq | hM₁
      · exact he₂'_ne heq
      · exact (Finset.mem_sdiff.mp he₂'_mem).2 hM₁
    let suppKmid : Finset G.Dart := Finset.univ.filter (fun d : G.Dart ↦ 0 < Kmid d)
    have hF_suppKmid : ∀ e ∈ F, ∃ d ∈ suppKmid, s(d.fst, d.snd) = e := by
      intro e heF
      obtain ⟨d, hde, hdpos⟩ := hKmid_pos_edge e heF
      exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hdpos⟩, hde⟩
    let mkCirc' : ∀ {u : V} (q : G.Walk u u), (∀ e ∈ q.edges, e ∈ F) → G.Dart → ℝ :=
      fun {u} q _ d ↦
        if ∃ d' ∈ q.darts, d'.fst = d.fst ∧ d'.snd = d.snd then
          (if 0 < Kmid d then (1 : ℝ) else 0)
        else if ∃ d' ∈ q.darts, d'.fst = d.snd ∧ d'.snd = d.fst then
          (if 0 < Kmid d.symm then (0 : ℝ) else -1)
        else 0
    have hmkCirc'_supp : ∀ {u : V} (q : G.Walk u u) (hqF : ∀ e ∈ q.edges, e ∈ F) (d : G.Dart),
        mkCirc' q hqF d ≠ 0 → 0 < Kmid d := by
      intro u q hqF d hnz
      dsimp [mkCirc'] at hnz
      split_ifs at hnz with h1 hpos1 h2 hpos2
      · exact hpos1
      · exact False.elim (hnz rfl)
      · exact False.elim (hnz rfl)
      · obtain ⟨d', hd', hfst, hsnd⟩ := h2
        have he_mem : s(d.fst, d.snd) ∈ F := hqF _ (by
          have hm : s(d'.fst, d'.snd) ∈ q.edges := List.mem_map_of_mem hd'
          rw [hfst, hsnd, Sym2.eq_swap] at hm
          exact hm)
        obtain ⟨d₀, hd₀_supp, hd₀_eq⟩ := hF_suppKmid s(d.fst, d.snd) he_mem
        have hd₀_pos : 0 < Kmid d₀ := (Finset.mem_filter.mp hd₀_supp).2
        rcases Sym2.eq_iff.mp hd₀_eq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact (Dart.ext d₀ d (Prod.ext h1' h2')) ▸ hd₀_pos
        · have hd₀_symm : d₀ = d.symm := Dart.ext d₀ d.symm (Prod.ext h1' h2')
          exact False.elim (hpos2 (hd₀_symm ▸ hd₀_pos))
      · exact False.elim (hnz rfl)
    have hp₁F : ∀ e ∈ p₁.edges, e ∈ F := fun e he ↦ by
      rcases Finset.mem_insert.mp (hp₁_sub e he) with heq | hM₁
      · rw [heq]; exact Finset.mem_union_right _ (Finset.mem_sdiff.mp (hM₂_sdiff_F₂ e₂ he₂_mem)).1
      · exact hM₁_subF hM₁
    let W₁ : G.Dart → ℝ := mkCirc' p₁ hp₁F
    have hW₁_e₂' : ∀ d : G.Dart, s(d.fst, d.snd) = e₂' → W₁ d = 0 := by
      intro d hde
      dsimp [W₁, mkCirc']
      have hn1 : ¬ ∃ d' ∈ p₁.darts, d'.fst = d.fst ∧ d'.snd = d.snd := by
        rintro ⟨d', hd', hfst, hsnd⟩
        apply he₂'_not_p₁
        rw [← hde, ← hfst, ← hsnd]
        exact List.mem_map_of_mem hd'
      have hn2 : ¬ ∃ d' ∈ p₁.darts, d'.fst = d.snd ∧ d'.snd = d.fst := by
        rintro ⟨d', hd', hfst, hsnd⟩
        apply he₂'_not_p₁
        rw [← hde, Sym2.eq_swap, ← hfst, ← hsnd]
        exact List.mem_map_of_mem hd'
      simp [hn1, hn2]
    have hW_inc : ∀ {u : V} (q : G.Walk u u) (hq : q.IsCycle) (hqF : ∀ e ∈ q.edges, e ∈ F),
        biOrientedIncidence G (mkCirc' q hqF) = 0 := by
      intro u q hq hqF
      ext v
      have hnet : netDartFlow G (mkCirc' q hqF) = fun a b ↦
          (if ∃ d' ∈ q.darts, d'.fst = a ∧ d'.snd = b then (1 : ℝ) else 0) -
            (if ∃ d' ∈ q.darts, d'.fst = b ∧ d'.snd = a then 1 else 0) := by
        ext a b
        by_cases hadj : G.Adj a b
        · simp only [netDartFlow_apply, dite_eq_left hadj, mkCirc']
          by_cases h1 : ∃ d' ∈ q.darts, d'.fst = a ∧ d'.snd = b
          · have hn2 : ¬ ∃ d' ∈ q.darts, d'.fst = b ∧ d'.snd = a := by
              rintro ⟨d', hd', hfst, hsnd⟩
              obtain ⟨d₁, hd₁, h1f, h1s⟩ := h1
              have hedge : d'.edge = d₁.edge := by
                change s(d'.fst, d'.snd) = s(d₁.fst, d₁.snd)
                rw [hfst, hsnd, h1f, h1s]; exact Sym2.eq_swap
              have hne_d : d' ≠ d₁ := fun h ↦
                G.ne_of_adj hadj
                  (h1f.symm.trans ((congrArg (fun x : G.Dart ↦ x.fst) h.symm).trans hfst))
              obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hd₁
              have hedges_nodup : ((l₁ ++ d₁ :: l₂).map Dart.edge).Nodup := by
                have heq : (l₁ ++ d₁ :: l₂).map Dart.edge = q.edges := by rw [← hsplit]; rfl
                rw [heq]; exact hq.isTrail.edges_nodup
              rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons]
                at hedges_nodup
              have hmem_other : d' ∈ l₁ ++ l₂ := by
                rw [hsplit, List.mem_append, List.mem_cons] at hd'
                rcases hd' with h | rfl | h
                · exact List.mem_append_left _ h
                · exact False.elim (hne_d rfl)
                · exact List.mem_append_right _ h
              rw [List.mem_append] at hmem_other
              rcases hmem_other with hl | hl
              · exact hedges_nodup.2.2 d'.edge (List.mem_map_of_mem hl) d₁.edge
                  List.mem_cons_self hedge
              · exact hedges_nodup.2.1.1 (hedge ▸ List.mem_map_of_mem hl)
            have hval1 : (if ∃ d' ∈ q.darts, d'.fst = a ∧ d'.snd = b then
                  if 0 < Kmid (⟨(a, b), hadj⟩ : G.Dart) then (1 : ℝ) else 0
                else if ∃ d' ∈ q.darts, d'.fst = b ∧ d'.snd = a then
                  if 0 < Kmid (⟨(a, b), hadj⟩ : G.Dart).symm then 0 else -1
                else 0) = if 0 < Kmid (⟨(a, b), hadj⟩ : G.Dart) then 1 else 0 :=
              ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h1)
            have hval2 : (if ∃ d' ∈ q.darts, d'.fst = b ∧ d'.snd = a then
                  if 0 < Kmid (⟨(b, a), hadj.symm⟩ : G.Dart) then (1 : ℝ) else 0
                else if ∃ d' ∈ q.darts, d'.fst = a ∧ d'.snd = b then
                  if 0 < Kmid (⟨(b, a), hadj.symm⟩ : G.Dart).symm then 0 else -1
                else 0) = if 0 < Kmid (⟨(a, b), hadj⟩ : G.Dart) then 0 else -1 :=
              (ite_eq_right_iff.mpr fun hm ↦ False.elim (hn2 hm)).trans
                (ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h1))
            rw [hval1, hval2]
            split_ifs <;> ring
          · by_cases h2 : ∃ d' ∈ q.darts, d'.fst = b ∧ d'.snd = a
            · have hval1 : (if ∃ d' ∈ q.darts, d'.fst = a ∧ d'.snd = b then
                    if 0 < Kmid (⟨(a, b), hadj⟩ : G.Dart) then (1 : ℝ) else 0
                  else if ∃ d' ∈ q.darts, d'.fst = b ∧ d'.snd = a then
                    if 0 < Kmid (⟨(a, b), hadj⟩ : G.Dart).symm then 0 else -1
                  else 0) = if 0 < Kmid (⟨(b, a), hadj.symm⟩ : G.Dart) then 0 else -1 :=
                (ite_eq_right_iff.mpr fun hm ↦ False.elim (h1 hm)).trans
                  (ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h2))
              have hval2 : (if ∃ d' ∈ q.darts, d'.fst = b ∧ d'.snd = a then
                    if 0 < Kmid (⟨(b, a), hadj.symm⟩ : G.Dart) then (1 : ℝ) else 0
                  else if ∃ d' ∈ q.darts, d'.fst = a ∧ d'.snd = b then
                    if 0 < Kmid (⟨(b, a), hadj.symm⟩ : G.Dart).symm then 0 else -1
                  else 0) = if 0 < Kmid (⟨(b, a), hadj.symm⟩ : G.Dart) then 1 else 0 :=
                ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h2)
              rw [hval1, hval2]
              split_ifs <;> ring
            · simp [h1, h2]
        · have hn1 : ¬ ∃ d' ∈ q.darts, d'.fst = a ∧ d'.snd = b := by
            rintro ⟨d', _, rfl, rfl⟩; exact hadj d'.adj
          have hn2 : ¬ ∃ d' ∈ q.darts, d'.fst = b ∧ d'.snd = a := by
            rintro ⟨d', _, rfl, rfl⟩; exact hadj d'.adj.symm
          simp [netDartFlow_apply, dite_eq_right fun ha ↦ False.elim (hadj ha), hn1, hn2]
      have hsum_net :
          ∑ w : V, netDartFlow G (mkCirc' q hqF) v w = biOrientedIncidence G (mkCirc' q hqF) v := by
        rw [biOrientedIncidence_apply]
        let pair : V → Finset G.Dart := fun w ↦
          if h : G.Adj v w then {⟨(v, w), h⟩, ⟨(w, v), h.symm⟩} else ∅
        have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset V) pair := by
          intro w₁ _ w₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro d hd₁ hd₂
          by_cases h₁ : G.Adj v w₁ <;> by_cases h₂ : G.Adj v w₂
          · simp only [pair, dite_eq_left h₁, dite_eq_left h₂, Finset.mem_insert,
              Finset.mem_singleton] at hd₁ hd₂
            have hvne₁ : v ≠ w₁ := G.ne_of_adj h₁
            have hvne₂ : v ≠ w₂ := G.ne_of_adj h₂
            rcases hd₁ with rfl | rfl <;> rcases hd₂ with h | h
            · exact hne (congrArg (fun x : G.Dart ↦ x.snd) h)
            · exact hvne₂ (congrArg (fun x : G.Dart ↦ x.fst) h)
            · exact hvne₁ (congrArg (fun x : G.Dart ↦ x.fst) h).symm
            · exact hne (congrArg (fun x : G.Dart ↦ x.fst) h)
          · simp [pair, dite_eq_right fun h ↦ False.elim (h₂ h)] at hd₂
          · simp [pair, dite_eq_right fun h ↦ False.elim (h₁ h)] at hd₁
          · simp [pair, dite_eq_right fun h ↦ False.elim (h₁ h)] at hd₁
        let S : Finset G.Dart := Finset.univ.biUnion pair
        have hsub :
            ∑ e : G.Dart, (if e.fst = v then (1 : ℝ) else if e.snd = v then -1 else 0) *
              mkCirc' q hqF e =
            ∑ e ∈ S, (if e.fst = v then (1 : ℝ) else if e.snd = v then -1 else 0) *
              mkCirc' q hqF e := by
          symm
          refine Finset.sum_subset (Finset.subset_univ S) fun e _ he ↦ ?_
          by_cases h1 : e.fst = v
          · exfalso; apply he
            refine Finset.mem_biUnion.mpr ⟨e.snd, Finset.mem_univ _, ?_⟩
            have hadj : G.Adj v e.snd := h1 ▸ e.adj
            simp only [pair, dite_eq_left hadj, Finset.mem_insert, Finset.mem_singleton]
            left; cases e; cases h1; rfl
          · by_cases h2 : e.snd = v
            · exfalso; apply he
              refine Finset.mem_biUnion.mpr ⟨e.fst, Finset.mem_univ _, ?_⟩
              have hadj : G.Adj v e.fst := (h2 ▸ e.adj).symm
              simp only [pair, dite_eq_left hadj, Finset.mem_insert, Finset.mem_singleton]
              right; cases e; cases h2; rfl
            · simp [h1, h2]
        rw [hsub, Finset.sum_biUnion hdisj]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases h : G.Adj v w
        · simp only [pair, dite_eq_left h]
          have hne_d : (⟨(v, w), h⟩ : G.Dart) ≠ ⟨(w, v), h.symm⟩ := fun eq ↦
            G.ne_of_adj h (congrArg (fun d : G.Dart ↦ d.fst) eq)
          rw [Finset.sum_pair hne_d]
          have hvw_ne : v ≠ w := G.ne_of_adj h
          simp only [netDartFlow_apply, dite_eq_left h, ite_true, Ne.symm hvw_ne, ite_false,
            one_mul, neg_one_mul]
          ring
        · simp [pair, dite_eq_right fun ha ↦ False.elim (h ha), netDartFlow_apply]
      rw [← hsum_net, hnet]
      have hnodup : q.darts.Nodup := hq.isTrail.edges_nodup.of_map Dart.edge
      have hterm : ∀ w : V,
          ((if ∃ d ∈ q.darts, d.fst = v ∧ d.snd = w then (1 : ℝ) else 0) -
            (if ∃ d ∈ q.darts, d.fst = w ∧ d.snd = v then 1 else 0)) =
          ∑ d ∈ q.darts.toFinset,
            ((if d.fst = v ∧ d.snd = w then (1 : ℝ) else 0) -
              (if d.snd = v ∧ d.fst = w then 1 else 0)) := fun w ↦ by
        rw [Finset.sum_sub_distrib]
        congr 1
        · by_cases hex : ∃ d ∈ q.darts, d.fst = v ∧ d.snd = w
          · obtain ⟨d₀, hd₀, h1, h2⟩ := hex
            have hif : (if ∃ d ∈ q.darts, d.fst = v ∧ d.snd = w then (1 : ℝ) else 0) = 1 :=
              ite_eq_left_iff.mpr fun hn ↦ False.elim (hn ⟨d₀, hd₀, h1, h2⟩)
            rw [hif]; symm
            refine (Finset.sum_eq_single d₀ (fun d _ hne ↦ ?_)
              (fun h ↦ False.elim (h (List.mem_toFinset.mpr hd₀)))).trans ?_
            · have hnot : ¬ (d.fst = v ∧ d.snd = w) := fun ⟨hf, hs⟩ ↦
                hne (Dart.ext d d₀ (Prod.ext (hf.trans h1.symm) (hs.trans h2.symm)))
              simp [hnot]
            · simp [h1, h2]
          · have hif : (if ∃ d ∈ q.darts, d.fst = v ∧ d.snd = w then (1 : ℝ) else 0) = 0 :=
              ite_eq_right_iff.mpr fun hm ↦ False.elim (hex hm)
            rw [hif]; symm
            refine Finset.sum_eq_zero fun d hd ↦ ?_
            have hnot : ¬ (d.fst = v ∧ d.snd = w) := fun h ↦ hex ⟨d, List.mem_toFinset.mp hd, h⟩
            simp [hnot]
        · by_cases hex : ∃ d ∈ q.darts, d.fst = w ∧ d.snd = v
          · obtain ⟨d₀, hd₀, h1, h2⟩ := hex
            have hif : (if ∃ d ∈ q.darts, d.fst = w ∧ d.snd = v then (1 : ℝ) else 0) = 1 :=
              ite_eq_left_iff.mpr fun hn ↦ False.elim (hn ⟨d₀, hd₀, h1, h2⟩)
            rw [hif]; symm
            refine (Finset.sum_eq_single d₀ (fun d _ hne ↦ ?_)
              (fun h ↦ False.elim (h (List.mem_toFinset.mpr hd₀)))).trans ?_
            · have hnot : ¬ (d.snd = v ∧ d.fst = w) := fun ⟨hs, hf⟩ ↦
                hne (Dart.ext d d₀ (Prod.ext (hf.trans h1.symm) (hs.trans h2.symm)))
              simp [hnot]
            · simp [h1, h2]
          · have hif : (if ∃ d ∈ q.darts, d.fst = w ∧ d.snd = v then (1 : ℝ) else 0) = 0 :=
              ite_eq_right_iff.mpr fun hm ↦ False.elim (hex hm)
            rw [hif]; symm
            refine Finset.sum_eq_zero fun d hd ↦ ?_
            have hnot : ¬ (d.snd = v ∧ d.fst = w) := fun ⟨hs, hf⟩ ↦
              hex ⟨d, List.mem_toFinset.mp hd, hf, hs⟩
            simp [hnot]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hinner : ∀ d ∈ q.darts.toFinset,
          ∑ w : V, ((if d.fst = v ∧ d.snd = w then (1 : ℝ) else 0) -
            (if d.snd = v ∧ d.fst = w then 1 else 0)) =
          (if d.fst = v then (1 : ℝ) else 0) - (if d.snd = v then 1 else 0) := fun d _ ↦ by
        rw [Finset.sum_sub_distrib]
        congr 1
        · by_cases hf : d.fst = v <;> simp [hf]
        · by_cases hs : d.snd = v <;> simp [hs]
      rw [Finset.sum_congr rfl hinner, List.sum_toFinset _ hnodup]
      simpa using walk_dart_incidence_sum G v q
    have hW₁_inc : biOrientedIncidence G W₁ = 0 := hW_inc p₁ hp₁ hp₁F
    have hKmid_open : Kmid ∈ openSegment ℝ K₁ K₂ :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp [Kmid, smul_add]⟩
    have hKmid_mem : Kmid ∈ flowPolytope G μ ν :=
      hface.subset (openSegment_subset_segment ℝ K₁ K₂ hKmid_open)
    have hKmid_feas : IsFeasibleFlow G μ ν Kmid :=
      isFeasibleFlow_of_mem_flowPolytope G hμ hν hKmid_mem
    have hperturb_segment : ∀ (W : G.Dart → ℝ),
        (∃ ε : ℝ, 0 < ε ∧ Kmid + ε • W ∈ flowPolytope G μ ν ∧
          Kmid - ε • W ∈ flowPolytope G μ ν) →
        ∃ t : ℝ, W = t • (K₁ - K₂) := by
      rintro W ⟨ε, hε_pos, hplus, hminus⟩
      have hmid_combo : (1 / 2 : ℝ) • (Kmid + ε • W) + (1 / 2 : ℝ) • (Kmid - ε • W) = Kmid := by
        module
      have hplus_seg : Kmid + ε • W ∈ segment ℝ K₁ K₂ := by
        refine hface.mem_left_of_open_combo hplus hminus (t := 1 / 2) ⟨by norm_num, by norm_num⟩ ?_
        have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
        rw [h12, hmid_combo]
        exact openSegment_subset_segment ℝ K₁ K₂ hKmid_open
      obtain ⟨a, b, _, _, hab, hseg_eq⟩ := hplus_seg
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq] at hseg_eq
      refine ⟨(1 / 2 - b) / ε, ?_⟩
      have hW_eq : ε • W = (1 / 2 - b) • (K₁ - K₂) := by
        ext d
        have hd := congrFun hseg_eq d
        simp only [Kmid, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hd ⊢
        linarith
      calc W = ε⁻¹ • (ε • W) := by rw [smul_smul, inv_mul_cancel₀ hε_pos.ne', one_smul]
        _ = ε⁻¹ • ((1 / 2 - b) • (K₁ - K₂)) := by rw [hW_eq]
        _ = ((1 / 2 - b) / ε) • (K₁ - K₂) := by simp only [smul_smul, div_eq_inv_mul]
    have hpert_W₁_of_no_cyc :
        ((∀ d : G.Dart, Kmid d = 0 ∨ Kmid d.symm = 0) ∧
          (∀ (u : V) (p : G.Walk u u), p.IsCycle → ¬ ∀ d ∈ p.darts, 0 < Kmid d)) →
        ∃ ε : ℝ, 0 < ε ∧ Kmid + ε • W₁ ∈ flowPolytope G μ ν ∧
          Kmid - ε • W₁ ∈ flowPolytope G μ ν := by
      intro hno_cyc
      let D_W : Finset G.Dart := Finset.univ.filter (fun d : G.Dart ↦ W₁ d ≠ 0)
      let ε : ℝ := if hD : D_W.Nonempty then
        (1 / 2 : ℝ) * D_W.inf' hD (fun d ↦ Kmid d / |W₁ d|) else 1
      have hε_pos : 0 < ε := by
        dsimp [ε]
        split_ifs with hD
        · refine mul_pos (by norm_num) ((Finset.lt_inf'_iff hD).mpr fun d hd ↦ ?_)
          have hWnz : W₁ d ≠ 0 := (Finset.mem_filter.mp hd).2
          exact div_pos (hmkCirc'_supp p₁ hp₁F d hWnz) (abs_pos.mpr hWnz)
        · exact zero_lt_one
      have hbound : ∀ d : G.Dart, ε * |W₁ d| ≤ (1 / 2 : ℝ) * Kmid d := by
        intro d
        by_cases hW0 : W₁ d = 0
        · simp [hW0, hKmid_feas.nonneg d]
        · have hdD : d ∈ D_W := Finset.mem_filter.mpr ⟨Finset.mem_univ d, hW0⟩
          have hD : D_W.Nonempty := ⟨d, hdD⟩
          have hε_eq : ε = (1 / 2 : ℝ) * D_W.inf' hD (fun e ↦ Kmid e / |W₁ e|) :=
            dite_eq_left hD
          have hinf_le : D_W.inf' hD (fun e ↦ Kmid e / |W₁ e|) ≤ Kmid d / |W₁ d| :=
            Finset.inf'_le _ hdD
          have habs_pos : 0 < |W₁ d| := abs_pos.mpr hW0
          calc ε * |W₁ d|
              = (1 / 2 : ℝ) * (D_W.inf' hD (fun e ↦ Kmid e / |W₁ e|) * |W₁ d|) := by
                rw [hε_eq, mul_assoc]
            _ ≤ (1 / 2 : ℝ) * ((Kmid d / |W₁ d|) * |W₁ d|) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hinf_le habs_pos.le) (by norm_num)
            _ = (1 / 2 : ℝ) * Kmid d := by rw [div_mul_cancel₀ _ habs_pos.ne']
      have hpos_iff_plus : ∀ d : G.Dart, 0 < (Kmid + ε • W₁) d ↔ 0 < Kmid d := by
        intro d
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hb := hbound d
        have habs := le_abs_self (ε * W₁ d)
        have hneg_abs := neg_abs_le (ε * W₁ d)
        rw [abs_mul, abs_of_pos hε_pos] at habs hneg_abs
        constructor
        · intro hgt
          by_contra hle0
          have hk0 : Kmid d = 0 := le_antisymm (not_lt.mp hle0) (hKmid_feas.nonneg d)
          rw [hk0, mul_zero] at hb
          linarith
        · intro hgt; linarith
      have hpos_iff_minus : ∀ d : G.Dart, 0 < (Kmid - ε • W₁) d ↔ 0 < Kmid d := by
        intro d
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have hb := hbound d
        have habs := le_abs_self (ε * W₁ d)
        have hneg_abs := neg_abs_le (ε * W₁ d)
        rw [abs_mul, abs_of_pos hε_pos] at habs hneg_abs
        constructor
        · intro hgt
          by_contra hle0
          have hk0 : Kmid d = 0 := le_antisymm (not_lt.mp hle0) (hKmid_feas.nonneg d)
          rw [hk0, mul_zero] at hb
          linarith
        · intro hgt; linarith
      have hplus_nn : ∀ d : G.Dart, 0 ≤ (Kmid + ε • W₁) d := fun d ↦ by
        by_cases hk : 0 < Kmid d
        · exact ((hpos_iff_plus d).mpr hk).le
        · have hk0 : Kmid d = 0 := le_antisymm (not_lt.mp hk) (hKmid_feas.nonneg d)
          have hW0 : W₁ d = 0 := by_contra fun hn ↦ hk (hmkCirc'_supp p₁ hp₁F d hn)
          simp [hk0, hW0]
      have hminus_nn : ∀ d : G.Dart, 0 ≤ (Kmid - ε • W₁) d := fun d ↦ by
        by_cases hk : 0 < Kmid d
        · exact ((hpos_iff_minus d).mpr hk).le
        · have hk0 : Kmid d = 0 := le_antisymm (not_lt.mp hk) (hKmid_feas.nonneg d)
          have hW0 : W₁ d = 0 := by_contra fun hn ↦ hk (hmkCirc'_supp p₁ hp₁F d hn)
          simp [hk0, hW0]
      have hplus_inc : biOrientedIncidence G (Kmid + ε • W₁) = μ - ν := by
        calc biOrientedIncidence G (Kmid + ε • W₁)
            = biOrientedIncidence G Kmid + ε • biOrientedIncidence G W₁ := by
              simp [map_add, map_smul]
          _ = μ - ν := by rw [hKmid_feas.incidence_eq, hW₁_inc, smul_zero, add_zero]
      have hminus_inc : biOrientedIncidence G (Kmid - ε • W₁) = μ - ν := by
        calc biOrientedIncidence G (Kmid - ε • W₁)
            = biOrientedIncidence G Kmid - ε • biOrientedIncidence G W₁ := by
              simp [map_sub, map_smul]
          _ = μ - ν := by rw [hKmid_feas.incidence_eq, hW₁_inc, smul_zero, sub_zero]
      refine ⟨ε, hε_pos,
        mem_flowPolytope_of_isFeasibleFlow_of_no_directedCycle G hconn hμ hν
          ⟨hplus_nn, hplus_inc⟩
          (fun d ↦ by
            rcases hno_cyc.1 d with h0 | h0
            · left; by_contra hn
              have hp : 0 < (Kmid + ε • W₁) d := lt_of_le_of_ne (hplus_nn d) (Ne.symm hn)
              have hkpos := (hpos_iff_plus d).mp hp
              linarith
            · right; by_contra hn
              have hp : 0 < (Kmid + ε • W₁) d.symm :=
                lt_of_le_of_ne (hplus_nn d.symm) (Ne.symm hn)
              have hkpos := (hpos_iff_plus d.symm).mp hp
              linarith)
          (fun u p hp hall ↦ hno_cyc.2 u p hp fun d hd ↦ (hpos_iff_plus d).mp (hall d hd)),
        mem_flowPolytope_of_isFeasibleFlow_of_no_directedCycle G hconn hμ hν
          ⟨hminus_nn, hminus_inc⟩
          (fun d ↦ by
            rcases hno_cyc.1 d with h0 | h0
            · left; by_contra hn
              have hp : 0 < (Kmid - ε • W₁) d := lt_of_le_of_ne (hminus_nn d) (Ne.symm hn)
              have hkpos := (hpos_iff_minus d).mp hp
              linarith
            · right; by_contra hn
              have hp : 0 < (Kmid - ε • W₁) d.symm :=
                lt_of_le_of_ne (hminus_nn d.symm) (Ne.symm hn)
              have hkpos := (hpos_iff_minus d.symm).mp hp
              linarith)
          (fun u p hp hall ↦ hno_cyc.2 u p hp fun d hd ↦ (hpos_iff_minus d).mp (hall d hd))⟩
    have hcontra_of_W₁_prop : (∃ t₁ : ℝ, W₁ = t₁ • (K₁ - K₂)) → False := by
      rintro ⟨t₁, ht₁_eq⟩
      obtain ⟨d₂'_p, hd₂'_pv, hd₂'_ed⟩ :=
        (mem_flowSupportEdges_iff G).mp (Finset.mem_sdiff.mp (hM₂_sdiff_F₂ e₂' he₂'_mem)).1
      have hK₁0 : K₁ d₂'_p = 0 := by
        by_contra hnz
        exact (Finset.mem_sdiff.mp (hM₂_sdiff_F₂ e₂' he₂'_mem)).2
          ((mem_flowSupportEdges_iff G).mpr
            ⟨d₂'_p, lt_of_le_of_ne (hK₁_feas.nonneg d₂'_p) (Ne.symm hnz), hd₂'_ed⟩)
      have hdiff_nz : (K₁ - K₂) d₂'_p ≠ 0 := by
        simp only [Pi.sub_apply, hK₁0, zero_sub, neg_ne_zero]
        exact hd₂'_pv.ne'
      have h1 : W₁ d₂'_p = t₁ * (K₁ - K₂) d₂'_p := by simpa using congrFun ht₁_eq d₂'_p
      rw [hW₁_e₂' d₂'_p hd₂'_ed] at h1
      have ht₁0 : t₁ = 0 := (mul_eq_zero.mp h1.symm).resolve_right hdiff_nz
      have hW₁0 : W₁ = 0 := by rw [ht₁_eq, ht₁0, zero_smul]
      rw [Walk.edges, List.mem_map] at he₂_p₁
      obtain ⟨d₁, hd₁, hd₁_ed⟩ := he₂_p₁
      by_cases hpos : 0 < Kmid d₁
      · have h1d : W₁ d₁ = 1 := by
          dsimp [W₁, mkCirc']
          have hex1 : ∃ d'' ∈ p₁.darts, d''.fst = d₁.fst ∧ d''.snd = d₁.snd := ⟨d₁, hd₁, rfl, rfl⟩
          simp [hex1, hpos]
        have h0d := congrFun hW₁0 d₁
        simp only [Pi.zero_apply] at h0d
        linarith
      · have h1d : W₁ d₁.symm = -1 := by
          have hn1 : ¬ ∃ d'' ∈ p₁.darts, d''.fst = d₁.symm.fst ∧ d''.snd = d₁.symm.snd := by
            rintro ⟨d'', hd'', hfst, hsnd⟩
            have hedge : d''.edge = d₁.edge := by
              change s(d''.fst, d''.snd) = s(d₁.fst, d₁.snd)
              rw [hfst, hsnd]; exact Sym2.eq_swap
            have hne_d : d'' ≠ d₁ := fun h ↦
              G.ne_of_adj d₁.adj ((congrArg (fun d : G.Dart ↦ d.fst) h.symm).trans hfst)
            obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hd₁
            have hedges_nodup : ((l₁ ++ d₁ :: l₂).map Dart.edge).Nodup := by
              have heq : (l₁ ++ d₁ :: l₂).map Dart.edge = p₁.edges := by rw [← hsplit]; rfl
              rw [heq]; exact hp₁.isTrail.edges_nodup
            rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hedges_nodup
            have hmem_other : d'' ∈ l₁ ++ l₂ := by
              rw [hsplit, List.mem_append, List.mem_cons] at hd''
              rcases hd'' with h | rfl | h
              · exact List.mem_append_left _ h
              · exact False.elim (hne_d rfl)
              · exact List.mem_append_right _ h
            rw [List.mem_append] at hmem_other
            rcases hmem_other with hl | hl
            · exact hedges_nodup.2.2 d''.edge (List.mem_map_of_mem hl) d₁.edge
                List.mem_cons_self hedge
            · exact hedges_nodup.2.1.1 (hedge ▸ List.mem_map_of_mem hl)
          have h2d : ∃ d'' ∈ p₁.darts, d''.fst = d₁.symm.snd ∧ d''.snd = d₁.symm.fst :=
            ⟨d₁, hd₁, rfl, rfl⟩
          have hsym_symm : d₁.symm.symm = d₁ := by cases d₁; rfl
          simp only [W₁, mkCirc', hn1, ↓reduceIte, h2d, hsym_symm, hpos]
        have h0d := congrFun hW₁0 d₁.symm
        simp only [Pi.zero_apply] at h0d
        linarith
    have hno_cyc : (∀ d : G.Dart, Kmid d = 0 ∨ Kmid d.symm = 0) ∧
        (∀ (u : V) (p : G.Walk u u), p.IsCycle → ¬ ∀ d ∈ p.darts, 0 < Kmid d) := by
      refine ⟨fun d ↦ ?_, fun u p hp hall ↦ ?_⟩
      · rcases hno2 d with h0 | h0
        · left; simp only [Kmid, Pi.smul_apply, smul_eq_mul, h0]; ring
        · right; simp only [Kmid, Pi.smul_apply, smul_eq_mul, h0]; ring
      · refine hnodir u p hp fun d hd ↦ ?_
        have hpos := hall d hd
        simp only [Kmid, Pi.smul_apply, smul_eq_mul] at hpos
        linarith
    exact hcontra_of_W₁_prop (hperturb_segment W₁ (hpert_W₁_of_no_cyc hno_cyc))

/-- **Fiber-walk + edge lifting (repaired `\label{lem:adjacency-in-K}`)**: for an edge `{K₁, K₂}`
of `flowPolytope G μ ν` whose sum `K₁ + K₂` contains no opposing 2-cycles or directed cycles,
and any spanning tree `T` with `canonicalTreeFlow G μ ν T = K₁`, there exist spanning trees
`S₁, S₂` and a walk `wf` from `T` to `S₁` of length at most `Fintype.card V - 1` inside the
constant-flow fiber `treesContaining G (flowSupportEdges G K₁)` such that
`canonicalTreeFlow G μ ν S₁ = K₁`, `canonicalTreeFlow G μ ν S₂ = K₂`, and
`(stateGraph G).Adj S₁ S₂`. -/
theorem exists_fiber_walk_then_adj_of_isAdjacentVertex [Fintype V] (hconn : G.Connected)
    {μ ν : V → ℝ} (hμ : IsWeightVec μ) (hν : IsWeightVec ν)
    {K₁ K₂ : G.Dart → ℝ} (hadj : IsAdjacentVertex (flowPolytope G μ ν) K₁ K₂)
    (hno2 : ∀ d : G.Dart, (K₁ + K₂) d = 0 ∨ (K₁ + K₂) d.symm = 0)
    (hnodir : ∀ (u : V) (p : G.Walk u u), p.IsCycle → ¬ ∀ d ∈ p.darts, 0 < (K₁ + K₂) d)
    {T : SpanningTree G} (hT : canonicalTreeFlow G μ ν T = K₁) :
    ∃ (S₁ S₂ : SpanningTree G)
      (hT_mem : T ∈ treesContaining G (flowSupportEdges G K₁))
      (hS₁_mem : S₁ ∈ treesContaining G (flowSupportEdges G K₁))
      (wf : ((stateGraph G).induce (treesContaining G (flowSupportEdges G K₁))).Walk
        ⟨T, hT_mem⟩ ⟨S₁, hS₁_mem⟩),
      wf.length ≤ Fintype.card V - 1 ∧
      canonicalTreeFlow G μ ν S₁ = K₁ ∧
      canonicalTreeFlow G μ ν S₂ = K₂ ∧
      (stateGraph G).Adj S₁ S₂ := by
  classical
  obtain ⟨S₁, S₂, hS₁, hS₂, hadj_S⟩ :=
    exists_stateGraph_adj_of_isAdjacentVertex G hconn hμ hν hadj hno2 hnodir
  have hT_mem : T ∈ treesContaining G (flowSupportEdges G K₁) := by
    rw [mem_treesContaining_iff, ← hT]
    exact flowSupportEdges_canonicalTreeFlow_subset G μ ν T
  have hS₁_mem : S₁ ∈ treesContaining G (flowSupportEdges G K₁) := by
    rw [mem_treesContaining_iff, ← hS₁]
    exact flowSupportEdges_canonicalTreeFlow_subset G μ ν S₁
  obtain ⟨wf, -, hwf_le⟩ := exists_walk_stateGraph_induce_treesContaining G
    (flowSupportEdges G K₁) ⟨T, hT_mem⟩ ⟨S₁, hS₁_mem⟩
  exact ⟨S₁, S₂, hT_mem, hS₁_mem, wf, hwf_le, hS₁, hS₂, hadj_S⟩

end PolytopeEdgeLifting

end Papers.arxiv_2608_14839
