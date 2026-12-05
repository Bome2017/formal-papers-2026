module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Deng, Samuel McCauley, Aidin
   Niaparast, Helia Niaparast, Bennett Ptak, Shirel Quintanilla, Shikha Singh, Nathan Vosburg,
   "Incremental Strongly Connected Components with Predictions", arXiv:2604.26062,
   https://arxiv.org/abs/2604.26062. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.DFS.SCC
public import Papers.arxiv_2604_26062.Defs
public import Papers.arxiv_2604_26062.SubproblemTree

import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup

/-!
# Offline Recursive Tree and Subproblem Edge Characterization

This module formalizes the recursive subproblem construction from Sections 2.2 and 3.1 of
*Incremental Strongly Connected Components with Predictions* (`arXiv:2604.26062`), using
`Cslib.Algorithms.Lean.DFS.sccs` to compute the SCCs of each contracted active subgraph
$\tilde{G}_x = (V_x, E_x)$:

- `SubproblemNode` and `buildNode`: stores the interval $[\ell, r]$, contraction map `rep`,
  edge list `edges`, trimmed active vertex list `activeVerts` ($|V_x| \le 2 |E_x|$),
  computed SCC partition `sccList`, partitioned `leftEdges` / `rightEdges`, and right-child
  contraction map `rightRep`.
- `buildRoot`, `buildLeftChild`, `buildRightChild`, `offlineNode`: recursive offline tree
  construction.
- `combining_time_in_subproblem` (Lemma 4.2, `lem:combining_time_in_subproblem`).
- `edges_in_subproblem` (Lemma 5.1, `lem:edges_in_subproblem`, sharp half-open interval
  characterization) together with `edges_in_subproblem_closed_counterexample`, a concrete
  counterexample to the literal closed-interval equivalence at the shared left endpoint
  $C_{u,v} = \ell > 0$.
-/

public section

namespace Papers.arxiv_2604_26062

/-- Data stored at a subproblem $[\ell, r]$ in the divide-and-conquer recursion tree
(Section 3.1, "What We Store"). -/
structure SubproblemNode (V : Type*) (m : ℕ) where
  /-- The subproblem interval $[\ell, r]$. -/
  interval : Subproblem
  /-- Contraction map from original vertices `V` to their contracted representatives in `V`. -/
  rep : V → V
  /-- Edge tokens $E_x$ assigned to this subproblem. -/
  edges : List (Fin m)
  /-- Active (non-isolated) contracted vertices $V_x$ incident to `edges`. -/
  activeVerts : List V
  /-- Strongly connected components of the active subgraph at `interval.threshold`,
  computed by `Cslib.Algorithms.Lean.DFS.sccs`. -/
  sccList : List (List V)
  /-- Intra-SCC edges $E_x^{\mathrm{left}}$ passed to the left child. -/
  leftEdges : List (Fin m)
  /-- Inter-SCC edges $E_x^{\mathrm{right}}$ passed to the right child. -/
  rightEdges : List (Fin m)
  /-- Contraction map for the right child (contracting SCCs at `interval.threshold`). -/
  rightRep : V → V

/-- Exact linear-time work cost of building a `SubproblemNode`: proportional to
$|V_x| + |E_x| + 1$. -/
def SubproblemNode.buildWork {V : Type*} {m : ℕ} (node : SubproblemNode V m) : ℕ :=
  node.activeVerts.length + node.edges.length + 1

/-! ### Building a single subproblem node via `Cslib.Algorithms.Lean.DFS.sccs` -/

private def computeActiveVerts {V : Type*} {m : ℕ} [DecidableEq V]
    (σ : Fin m → V × V) (rep : V → V) (edges : List (Fin m)) : List V :=
  (edges.flatMap fun e ↦ [rep (σ e).1, rep (σ e).2]).dedup

private theorem mem_computeActiveVerts_of_mem {V : Type*} {m : ℕ} [DecidableEq V]
    (σ : Fin m → V × V) (rep : V → V) {edges : List (Fin m)} {e : Fin m} (he : e ∈ edges) :
    rep (σ e).1 ∈ computeActiveVerts σ rep edges ∧
      rep (σ e).2 ∈ computeActiveVerts σ rep edges := by
  simp only [computeActiveVerts, List.mem_dedup, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false]
  exact ⟨⟨e, he, Or.inl rfl⟩, ⟨e, he, Or.inr rfl⟩⟩

private theorem computeActiveVerts_length_le {V : Type*} {m : ℕ} [DecidableEq V]
    (σ : Fin m → V × V) (rep : V → V) (edges : List (Fin m)) :
    (computeActiveVerts σ rep edges).length ≤ 2 * edges.length := by
  unfold computeActiveVerts
  calc
    (edges.flatMap fun e ↦ [rep (σ e).1, rep (σ e).2]).dedup.length
        ≤ (edges.flatMap fun e ↦ [rep (σ e).1, rep (σ e).2]).length :=
          (List.dedup_sublist _).length_le
    _ = 2 * edges.length := by
          induction edges with
          | nil => simp
          | cons e rest ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
            omega

private theorem computeActiveVerts_nodup {V : Type*} {m : ℕ} [DecidableEq V]
    (σ : Fin m → V × V) (rep : V → V) (edges : List (Fin m)) :
    (computeActiveVerts σ rep edges).Nodup :=
  List.nodup_dedup _

private def activeAdj {V : Type*} {m : ℕ} [DecidableEq V]
    (σ : Fin m → V × V) (π : Equiv.Perm (Fin m)) (rep : V → V) (edges : List (Fin m))
    (x : ℕ) (u : { w : V // w ∈ computeActiveVerts σ rep edges }) :
    List { w : V // w ∈ computeActiveVerts σ rep edges } :=
  edges.attach.filterMap fun ⟨e, he⟩ ↦
    if predPos π e ≤ x ∧ rep (σ e).1 = u.val then
      some ⟨rep (σ e).2, (mem_computeActiveVerts_of_mem σ rep he).2⟩
    else none

private theorem edge_activeAdj_iff {V : Type*} {m : ℕ} [DecidableEq V]
    (σ : Fin m → V × V) (π : Equiv.Perm (Fin m)) (rep : V → V) (edges : List (Fin m))
    (x : ℕ) (u v : { w : V // w ∈ computeActiveVerts σ rep edges }) :
    Cslib.Algorithms.Lean.DFS.Edge (activeAdj σ π rep edges x) u v ↔
      ∃ e ∈ edges, predPos π e ≤ x ∧ rep (σ e).1 = u.val ∧ rep (σ e).2 = v.val := by
  simp only [Cslib.Algorithms.Lean.DFS.Edge, activeAdj, List.mem_filterMap]
  constructor
  · rintro ⟨⟨e, he⟩, _, hsome⟩
    split_ifs at hsome with h
    · injection hsome with hval
      have hv : rep (σ e).2 = v.val := congrArg Subtype.val hval
      exact ⟨e, he, h.1, h.2, hv⟩
  · rintro ⟨e, he, hle, hu, hv⟩
    refine ⟨⟨e, he⟩, List.mem_attach _ _, ?_⟩
    simp only [hle, hu, and_self, ↓reduceIte, Option.some.injEq]
    exact Subtype.ext hv

/-- Build a `SubproblemNode` for interval `I`, contraction map `rep`, and edge list `edges`
under prediction `π`, computing SCCs at `x = I.threshold` with
`Cslib.Algorithms.Lean.DFS.sccs`. -/
def buildNode {V : Type*} {m : ℕ} [DecidableEq V] (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) (I : Subproblem) (rep : V → V) (edges : List (Fin m)) :
    SubproblemNode V m :=
  let activeVerts := computeActiveVerts σ rep edges
  let adj := activeAdj σ π rep edges I.threshold
  let comps := Cslib.Algorithms.Lean.DFS.sccs adj activeVerts.attach
  let hcond := Cslib.Algorithms.Lean.DFS.isSCCCondensation_sccs (adj := adj)
    (vs := activeVerts.attach) (fun w ↦ List.mem_attach activeVerts w)
  let idx := Cslib.Algorithms.Lean.DFS.indexComponents comps
  let compIdx : V → Option ℕ := fun w ↦
    if h : w ∈ activeVerts then some (idx ⟨w, h⟩) else none
  let leftEdges := edges.filter fun e ↦ decide (compIdx (rep (σ e).1) = compIdx (rep (σ e).2))
  let rightEdges := edges.filter fun e ↦ decide (compIdx (rep (σ e).1) ≠ compIdx (rep (σ e).2))
  let rightRep : V → V := fun v ↦
    if h : rep v ∈ activeVerts then
      let i := idx ⟨rep v, h⟩
      let hi := hcond.indexComponents_lt ⟨rep v, h⟩
      let c := comps[i]'hi
      let hc := hcond.ne_nil c (List.getElem_mem hi)
      (c.head hc).val
    else rep v
  { interval := I
    rep := rep
    edges := edges
    activeVerts := activeVerts
    sccList := comps.map (List.map Subtype.val)
    leftEdges := leftEdges
    rightEdges := rightEdges
    rightRep := rightRep }

/-- The interval stored by `buildNode` is `I`. -/
@[simp] theorem buildNode_interval {V : Type*} {m : ℕ} [DecidableEq V] (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) (I : Subproblem) (rep : V → V) (edges : List (Fin m)) :
    (buildNode σ π I rep edges).interval = I := by
  unfold buildNode; rfl

/-- The edge list stored by `buildNode` is `edges`. -/
@[simp] theorem buildNode_edges {V : Type*} {m : ℕ} [DecidableEq V] (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) (I : Subproblem) (rep : V → V) (edges : List (Fin m)) :
    (buildNode σ π I rep edges).edges = edges := by
  unfold buildNode; rfl

/-- The contraction map stored by `buildNode` is `rep`. -/
@[simp] theorem buildNode_rep {V : Type*} {m : ℕ} [DecidableEq V] (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) (I : Subproblem) (rep : V → V) (edges : List (Fin m)) :
    (buildNode σ π I rep edges).rep = rep := by
  unfold buildNode; rfl

/-- Trimming bound: `activeVerts.length ≤ 2 * edges.length`. -/
theorem buildNode_activeVerts_length_le {V : Type*} {m : ℕ} [DecidableEq V] (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) (I : Subproblem) (rep : V → V) (edges : List (Fin m)) :
    (buildNode σ π I rep edges).activeVerts.length ≤ 2 * edges.length :=
  computeActiveVerts_length_le σ rep edges

/-- Build work bound: `buildWork ≤ 3 * edges.length + 1`. -/
theorem buildNode_buildWork_le {V : Type*} {m : ℕ} [DecidableEq V] (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) (I : Subproblem) (rep : V → V) (edges : List (Fin m)) :
    (buildNode σ π I rep edges).buildWork ≤ 3 * edges.length + 1 := by
  unfold SubproblemNode.buildWork
  rw [buildNode_edges]
  have h := buildNode_activeVerts_length_le σ π I rep edges
  omega

private theorem map_map_flatten {α β : Type*} (f : α → β) :
    ∀ (l : List (List α)), (l.map (List.map f)).flatten = l.flatten.map f
  | [] => rfl
  | c :: cs => by
    simp only [List.map_cons, List.flatten_cons, List.map_append, map_map_flatten f cs]

/-- The total number of vertices across all SCCs in `sccList` equals `activeVerts.length`,
hence is at most `2 * edges.length`. -/
theorem buildNode_sccList_flatten_length {V : Type*} {m : ℕ} [DecidableEq V] (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) (I : Subproblem) (rep : V → V) (edges : List (Fin m)) :
    (buildNode σ π I rep edges).sccList.flatten.length =
      (buildNode σ π I rep edges).activeVerts.length := by
  unfold buildNode
  dsimp only
  set activeVerts := computeActiveVerts σ rep edges
  set adj := activeAdj σ π rep edges I.threshold
  set comps := Cslib.Algorithms.Lean.DFS.sccs adj activeVerts.attach
  have hcond := Cslib.Algorithms.Lean.DFS.isSCCCondensation_sccs (adj := adj)
    (vs := activeVerts.attach) (fun w ↦ List.mem_attach activeVerts w)
  rw [map_map_flatten, List.length_map]
  have hnd_att : activeVerts.attach.Nodup :=
    List.nodup_attach.2 (computeActiveVerts_nodup σ rep edges)
  have hperm : comps.flatten.Perm activeVerts.attach :=
    (List.perm_ext_iff_of_nodup hcond.nodup_flatten hnd_att).2
      (fun w ↦ ⟨fun _ ↦ List.mem_attach _ w, fun _ ↦ hcond.mem_flatten w⟩)
  rw [hperm.length_eq, List.length_attach]

/-- Invariance of `buildNode`: if `π₁` and `π₂` agree on which edges in `edges` arrive at
time `≤ I.threshold`, then `buildNode` produces the exact same `SubproblemNode`. -/
theorem buildNode_eq_of_predPos_le_iff {V : Type*} {m : ℕ} [DecidableEq V] (σ : Fin m → V × V)
    {π₁ π₂ : Equiv.Perm (Fin m)} (I : Subproblem) (rep : V → V) (edges : List (Fin m))
    (h : ∀ e ∈ edges, predPos π₁ e ≤ I.threshold ↔ predPos π₂ e ≤ I.threshold) :
    buildNode σ π₁ I rep edges = buildNode σ π₂ I rep edges := by
  have hadj : activeAdj σ π₁ rep edges I.threshold = activeAdj σ π₂ rep edges I.threshold := by
    funext u
    unfold activeAdj
    congr 1
    funext ⟨e, he⟩
    simp only [h e he]
  unfold buildNode
  simp only [hadj]

/-- Preservation of `Nodup` for `leftEdges` and `rightEdges`. -/
theorem buildNode_children_nodup {V : Type*} {m : ℕ} [DecidableEq V] (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) (I : Subproblem) (rep : V → V) {edges : List (Fin m)}
    (hnd : edges.Nodup) :
    (buildNode σ π I rep edges).leftEdges.Nodup ∧
      (buildNode σ π I rep edges).rightEdges.Nodup := by
  unfold buildNode
  exact ⟨hnd.filter _, hnd.filter _⟩

/-! ### Master inductive invariant of a subproblem node -/

/-- Inductive validity invariant for a subproblem node `buildNode σ π I rep edges`
with respect to `(σ, π)` on an interval `I` (`1 ≤ I.width`, `I.r ≤ m`). -/
structure ValidSubproblemInput {V : Type*} {m : ℕ} (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) (I : Subproblem) (rep : V → V) (edges : List (Fin m)) : Prop where
  /-- Interval has positive width. -/
  one_le_width : 1 ≤ I.width
  /-- Right endpoint is at most `m`. -/
  r_le : I.r ≤ m
  /-- `rep` contracts exactly the SCCs of $G_\ell(\hat{\sigma})$. -/
  rep_eq_iff : ∀ u v : V, rep u = rep v ↔ SameSCC (prefixDigraph σ π I.l) u v
  /-- Each vertex lies in the same SCC of $G_\ell(\hat{\sigma})$ as its representative. -/
  rep_sameSCC : ∀ v : V, SameSCC (prefixDigraph σ π I.l) v (rep v)
  /-- Edge list is duplicate-free. -/
  edges_nodup : edges.Nodup
  /-- Exact half-open characterization of the edges in `I`. -/
  mem_edges_iff : ∀ e : Fin m, e ∈ edges ↔
    (I.r = m ∧ combiningTime σ π (σ e).1 (σ e).2 = none) ∨
      (∃ c, combiningTime σ π (σ e).1 (σ e).2 = some c ∧ I.inInterval c)

private theorem sameSCC_of_mem_path {V : Type*} {G : Digraph V} {u v : V}
    (hvu : Relation.ReflTransGen G.Adj v u)
    {w z : V} (huw : Relation.ReflTransGen G.Adj u w) (hwz : G.Adj w z)
    (hzv : Relation.ReflTransGen G.Adj z v) : SameSCC G w z :=
  SameSCC.mk (.single hwz) ((hzv.trans hvu).trans huw)

private theorem activeAdj_reach_sound {V : Type*} {m : ℕ} [DecidableEq V]
    {σ : Fin m → V × V} {π : Equiv.Perm (Fin m)} {I : Subproblem} {rep : V → V}
    {edges : List (Fin m)} (hv : ValidSubproblemInput σ π I rep edges)
    {a b : { w : V // w ∈ computeActiveVerts σ rep edges }}
    (hreach : Relation.ReflTransGen (Cslib.Algorithms.Lean.DFS.Edge
      (activeAdj σ π rep edges I.threshold)) a b) :
    Relation.ReflTransGen (prefixDigraph σ π I.threshold).Adj a.val b.val := by
  have hl_le_x : I.l ≤ I.threshold := le_of_lt (Subproblem.l_lt_threshold hv.one_le_width)
  induction hreach with
  | refl => exact .refl
  | @tail y z _ hyz ih =>
    obtain ⟨e, _, hle, hy, hz⟩ := (edge_activeAdj_iff σ π rep edges I.threshold y z).1 hyz
    have hy1 : SameSCC (prefixDigraph σ π I.l) y.val (σ e).1 := by
      rw [← hv.rep_eq_iff]
      have h1 : rep (rep (σ e).1) = rep (σ e).1 :=
        (hv.rep_eq_iff _ _).2 (sameSCC_symm (hv.rep_sameSCC (σ e).1))
      rw [← hy, h1]
    have hz1 : SameSCC (prefixDigraph σ π I.l) (σ e).2 z.val := by
      rw [← hv.rep_eq_iff]
      have h2 : rep (rep (σ e).2) = rep (σ e).2 :=
        (hv.rep_eq_iff _ _).2 (sameSCC_symm (hv.rep_sameSCC (σ e).2))
      rw [← hz, h2]
    have hyx := (sameSCC_mono (prefixDigraph_mono σ π hl_le_x) hy1).reach
    have hzx := (sameSCC_mono (prefixDigraph_mono σ π hl_le_x) hz1).reach
    have hedge : (prefixDigraph σ π I.threshold).Adj (σ e).1 (σ e).2 :=
      (prefixDigraph_adj σ π I.threshold _ _).2 ⟨e, hle, rfl⟩
    exact ((ih.trans hyx).tail hedge).trans hzx

private theorem activeAdj_reach_complete {V : Type*} {m : ℕ} [DecidableEq V]
    {σ : Fin m → V × V} {π : Equiv.Perm (Fin m)} {I : Subproblem} {rep : V → V}
    {edges : List (Fin m)} (hv : ValidSubproblemInput σ π I rep edges)
    {u v : V} (huv : Relation.ReflTransGen (prefixDigraph σ π I.threshold).Adj u v)
    (hvu : Relation.ReflTransGen (prefixDigraph σ π I.threshold).Adj v u) :
    rep u = rep v ∨
      ∃ (hu : rep u ∈ computeActiveVerts σ rep edges)
        (hv' : rep v ∈ computeActiveVerts σ rep edges),
        Relation.ReflTransGen (Cslib.Algorithms.Lean.DFS.Edge
          (activeAdj σ π rep edges I.threshold)) ⟨rep u, hu⟩ ⟨rep v, hv'⟩ := by
  have hwalk : ∀ a b,
      Relation.ReflTransGen (prefixDigraph σ π I.threshold).Adj a b →
      Relation.ReflTransGen (prefixDigraph σ π I.threshold).Adj b a →
      rep a = rep b ∨
        ∃ (ha : rep a ∈ computeActiveVerts σ rep edges)
          (hb : rep b ∈ computeActiveVerts σ rep edges),
          Relation.ReflTransGen (Cslib.Algorithms.Lean.DFS.Edge
            (activeAdj σ π rep edges I.threshold)) ⟨rep a, ha⟩ ⟨rep b, hb⟩ := by
    intro a b hab hba
    induction hab with
    | refl => exact Or.inl rfl
    | @tail w z haw hwz ih =>
      have hwa : Relation.ReflTransGen (prefixDigraph σ π I.threshold).Adj w a :=
        (Relation.ReflTransGen.single hwz).trans hba
      have hscc_wz : SameSCC (prefixDigraph σ π I.threshold) w z :=
        sameSCC_of_mem_path hba haw hwz .refl
      have hih := ih hwa
      by_cases hrep_wz : rep w = rep z
      · rcases hih with h1 | ⟨ha, hw, hr⟩
        · exact Or.inl (h1.trans hrep_wz)
        · right
          have hz : rep z ∈ computeActiveVerts σ rep edges := hrep_wz ▸ hw
          refine ⟨ha, hz, ?_⟩
          have hsub : (⟨rep w, hw⟩ : { x // x ∈ computeActiveVerts σ rep edges }) = ⟨rep z, hz⟩ :=
            Subtype.ext hrep_wz
          exact hsub ▸ hr
      · obtain ⟨e, he_le, he_eq⟩ := (prefixDigraph_adj σ π I.threshold w z).1 hwz
        obtain ⟨c, hc_eq, hc_le⟩ :=
          (sameSCC_prefixDigraph_iff σ π I.threshold w z).1 hscc_wz
        have hc_gt_l : I.l < c := by
          by_contra hle
          push Not at hle
          have hscc_l : SameSCC (prefixDigraph σ π I.l) w z :=
            (sameSCC_prefixDigraph_iff σ π I.l w z).2 ⟨c, hc_eq, hle⟩
          exact hrep_wz ((hv.rep_eq_iff w z).2 hscc_l)
        have hc_in : I.inInterval c := by
          rw [Subproblem.inInterval_iff_of_pos (by omega)]
          exact ⟨hc_gt_l, le_trans hc_le I.threshold_le_r⟩
        have he_mem : e ∈ edges := by
          rw [hv.mem_edges_iff]
          right
          refine ⟨c, ?_, hc_in⟩
          simpa [he_eq] using hc_eq
        have ⟨hw_act, hz_act⟩ := mem_computeActiveVerts_of_mem σ rep he_mem
        rw [he_eq] at hw_act hz_act
        have hstep : Cslib.Algorithms.Lean.DFS.Edge (activeAdj σ π rep edges I.threshold)
            ⟨rep w, hw_act⟩ ⟨rep z, hz_act⟩ := by
          rw [edge_activeAdj_iff]
          exact ⟨e, he_mem, he_le, by rw [he_eq], by rw [he_eq]⟩
        right
        rcases hih with h1 | ⟨ha, hw', hr⟩
        · have ha_act : rep a ∈ computeActiveVerts σ rep edges := h1 ▸ hw_act
          refine ⟨ha_act, hz_act, ?_⟩
          have hsub : (⟨rep a, ha_act⟩ : { x // x ∈ computeActiveVerts σ rep edges }) =
              ⟨rep w, hw_act⟩ := Subtype.ext h1
          rw [hsub]
          exact .single hstep
        · exact ⟨ha, hz_act, hr.tail hstep⟩
  exact hwalk u v huv hvu

/-- Exact SCC characterization for `buildNode`:
1. Two vertices in the same component of `node.sccList` are in the same SCC at `I.threshold`.
2. Conversely, any pair `u, v` that are in the same SCC at `I.threshold` but not yet at `I.l`
   have `rep u` and `rep v` in the same component of `node.sccList`.
3. `node.rightRep` contracts exactly the SCCs of $G_{\mathrm{threshold}}(\hat{\sigma})$ and
   preserves representative membership.
4. For internal nodes (`2 ≤ I.width`), `leftEdges` and `rightEdges` satisfy the exact
   half-open characterizations on `I.leftChild` and `I.rightChild`. -/
theorem buildNode_spec {V : Type*} {m : ℕ} [DecidableEq V]
    {σ : Fin m → V × V} {π : Equiv.Perm (Fin m)} {I : Subproblem} {rep : V → V}
    {edges : List (Fin m)} (hv : ValidSubproblemInput σ π I rep edges) :
    let node := buildNode σ π I rep edges
    (∀ c ∈ node.sccList, ∀ a ∈ c, ∀ b ∈ c, SameSCC (prefixDigraph σ π I.threshold) a b) ∧
    (∀ u v, SameSCC (prefixDigraph σ π I.threshold) u v →
      ¬ SameSCC (prefixDigraph σ π I.l) u v →
      ∃ c ∈ node.sccList, rep u ∈ c ∧ rep v ∈ c) ∧
    (∀ u v, node.rightRep u = node.rightRep v ↔ SameSCC (prefixDigraph σ π I.threshold) u v) ∧
    (∀ v, SameSCC (prefixDigraph σ π I.threshold) v (node.rightRep v)) ∧
    (2 ≤ I.width → ∀ e : Fin m, e ∈ node.leftEdges ↔
      ∃ c, combiningTime σ π (σ e).1 (σ e).2 = some c ∧ I.leftChild.inInterval c) ∧
    (2 ≤ I.width → ∀ e : Fin m, e ∈ node.rightEdges ↔
      (I.rightChild.r = m ∧ combiningTime σ π (σ e).1 (σ e).2 = none) ∨
        (∃ c, combiningTime σ π (σ e).1 (σ e).2 = some c ∧ I.rightChild.inInterval c)) := by
  dsimp only
  set activeVerts := computeActiveVerts σ rep edges
  set adj := activeAdj σ π rep edges I.threshold
  set comps := Cslib.Algorithms.Lean.DFS.sccs adj activeVerts.attach
  have hcond := Cslib.Algorithms.Lean.DFS.isSCCCondensation_sccs (adj := adj)
    (vs := activeVerts.attach) (fun w ↦ List.mem_attach activeVerts w)
  set idx := Cslib.Algorithms.Lean.DFS.indexComponents comps
  have hl_le_x : I.l ≤ I.threshold := le_of_lt (Subproblem.l_lt_threshold hv.one_le_width)
  have hsc_iff : ∀ (a b : { w : V // w ∈ activeVerts }),
      Cslib.Algorithms.Lean.DFS.StronglyConnected adj a b ↔
        SameSCC (prefixDigraph σ π I.threshold) a.val b.val := by
    intro a b
    constructor
    · rintro ⟨hab, hba⟩
      exact SameSCC.mk (activeAdj_reach_sound hv hab) (activeAdj_reach_sound hv hba)
    · intro hab
      have hrep_idem : ∀ w ∈ activeVerts, rep w = w := by
        intro w hw
        simp only [activeVerts, computeActiveVerts, List.mem_dedup, List.mem_flatMap,
          List.mem_cons, List.not_mem_nil, or_false] at hw
        obtain ⟨e, _, heq | heq⟩ := hw <;> rw [heq] <;>
          exact (hv.rep_eq_iff _ _).2 (sameSCC_symm (hv.rep_sameSCC _))
      have ha_rep : rep a.val = a.val := hrep_idem a.val a.property
      have hb_rep : rep b.val = b.val := hrep_idem b.val b.property
      by_cases heq : a = b
      · subst heq; exact Cslib.Algorithms.Lean.DFS.StronglyConnected.refl a
      · have hne : rep a.val ≠ rep b.val := by
          rw [ha_rep, hb_rep]
          exact fun h ↦ heq (Subtype.ext h)
        rcases activeAdj_reach_complete hv hab.reach hab.reach_symm with h1 | ⟨ha', hb', hr1⟩
        · exact absurd h1 hne
        · rcases activeAdj_reach_complete hv hab.reach_symm hab.reach with h2 | ⟨hb'', ha'', hr2⟩
          · exact absurd h2.symm hne
          · have hsub1 : (⟨rep a.val, ha'⟩ : { w // w ∈ activeVerts }) = a := Subtype.ext ha_rep
            have hsub2 : (⟨rep b.val, hb'⟩ : { w // w ∈ activeVerts }) = b := Subtype.ext hb_rep
            have hsub3 : (⟨rep b.val, hb''⟩ : { w // w ∈ activeVerts }) = b := Subtype.ext hb_rep
            have hsub4 : (⟨rep a.val, ha''⟩ : { w // w ∈ activeVerts }) = a := Subtype.ext ha_rep
            exact ⟨hsub1 ▸ hsub2 ▸ hr1, hsub3 ▸ hsub4 ▸ hr2⟩
  have hrep_transfer : ∀ u v,
      SameSCC (prefixDigraph σ π I.threshold) (rep u) (rep v) ↔
        SameSCC (prefixDigraph σ π I.threshold) u v := by
    intro u v
    have hu := sameSCC_mono (prefixDigraph_mono σ π hl_le_x) (hv.rep_sameSCC u)
    have hv' := sameSCC_mono (prefixDigraph_mono σ π hl_le_x) (hv.rep_sameSCC v)
    exact ⟨fun h ↦ sameSCC_trans hu (sameSCC_trans h (sameSCC_symm hv')),
      fun h ↦ sameSCC_trans (sameSCC_symm hu) (sameSCC_trans h hv')⟩
  have hinactive : ∀ u v, rep u ∉ activeVerts →
      (SameSCC (prefixDigraph σ π I.threshold) u v ↔ rep u = rep v) := by
    intro u v hnu
    constructor
    · intro hab
      rcases activeAdj_reach_complete hv hab.reach hab.reach_symm with heq | ⟨hu, _, _⟩
      · exact heq
      · exact absurd hu hnu
    · intro heq
      exact sameSCC_mono (prefixDigraph_mono σ π hl_le_x) ((hv.rep_eq_iff u v).1 heq)
  have hhead_inj : ∀ {i j : ℕ} (hi : i < comps.length) (hj : j < comps.length),
      ((comps[i]'hi).head (hcond.ne_nil _ (List.getElem_mem hi))).val =
        ((comps[j]'hj).head (hcond.ne_nil _ (List.getElem_mem hj))).val → i = j := by
    intro i j hi hj heq
    set h₁ := (comps[i]'hi).head (hcond.ne_nil _ (List.getElem_mem hi))
    set h₂ := (comps[j]'hj).head (hcond.ne_nil _ (List.getElem_mem hj))
    have hsub : h₁ = h₂ := Subtype.ext heq
    have hm1 : h₁ ∈ comps[i]'hi := List.head_mem _
    have hm2 : h₁ ∈ comps[j]'hj := hsub ▸ List.head_mem _
    have hi1 := Cslib.Algorithms.Lean.DFS.indexComponents_eq_of_mem hcond.nodup_flatten hi hm1
    have hi2 := Cslib.Algorithms.Lean.DFS.indexComponents_eq_of_mem hcond.nodup_flatten hj hm2
    exact hi1.symm.trans hi2
  have hrightRep_eq : ∀ v : V,
      (buildNode σ π I rep edges).rightRep v =
        if h : rep v ∈ activeVerts then
          let i := idx ⟨rep v, h⟩
          let hi := hcond.indexComponents_lt ⟨rep v, h⟩
          let c := comps[i]'hi
          let hc := hcond.ne_nil c (List.getElem_mem hi)
          (c.head hc).val
        else rep v := fun _ ↦ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: sccList soundness
    intro c hc a ha b hb
    unfold buildNode at hc
    dsimp only at hc
    rw [List.mem_map] at hc
    obtain ⟨c', hc', rfl⟩ := hc
    rw [List.mem_map] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    exact (hsc_iff a' b').1 ((hcond.same_comp_iff a' b').1 ⟨c', hc', ha', hb'⟩)
  · -- Part 2: sccList completeness for newly merged pairs
    intro u v huv hnotl
    have hne : rep u ≠ rep v := fun h ↦ hnotl ((hv.rep_eq_iff u v).1 h)
    rcases activeAdj_reach_complete hv huv.reach huv.reach_symm with h | ⟨hu, hv', _⟩
    · exact absurd h hne
    · have hsc : Cslib.Algorithms.Lean.DFS.StronglyConnected adj ⟨rep u, hu⟩ ⟨rep v, hv'⟩ :=
        (hsc_iff ⟨rep u, hu⟩ ⟨rep v, hv'⟩).2 ((hrep_transfer u v).2 huv)
      obtain ⟨c', hc', huc, hvc⟩ := (hcond.same_comp_iff ⟨rep u, hu⟩ ⟨rep v, hv'⟩).2 hsc
      refine ⟨c'.map Subtype.val, ?_, List.mem_map_of_mem huc, List.mem_map_of_mem hvc⟩
      unfold buildNode
      dsimp only
      exact List.mem_map_of_mem hc'
  · -- Part 3: rightRep equivalence
    intro u v
    rw [hrightRep_eq u, hrightRep_eq v]
    by_cases hu : rep u ∈ activeVerts <;> by_cases hv' : rep v ∈ activeVerts
    · simp only [hu, hv', ↓reduceDIte]
      constructor
      · intro heq
        have hidx : idx ⟨rep u, hu⟩ = idx ⟨rep v, hv'⟩ :=
          hhead_inj (hcond.indexComponents_lt _) (hcond.indexComponents_lt _) heq
        exact (hrep_transfer u v).1 ((hsc_iff _ _).1 ((hcond.indexComponents_eq_iff _ _).1 hidx))
      · intro hscc
        have hsc := (hsc_iff ⟨rep u, hu⟩ ⟨rep v, hv'⟩).2 ((hrep_transfer u v).2 hscc)
        have hidx : idx ⟨rep u, hu⟩ = idx ⟨rep v, hv'⟩ := (hcond.indexComponents_eq_iff _ _).2 hsc
        simp only [hidx]
    · simp only [hu, hv', ↓reduceDIte]
      constructor
      · intro heq
        exfalso
        have hmem : ((comps[idx ⟨rep u, hu⟩]'(hcond.indexComponents_lt _)).head
            (hcond.ne_nil _ (List.getElem_mem _))).val ∈ activeVerts :=
          ((comps[idx ⟨rep u, hu⟩]'(hcond.indexComponents_lt _)).head
            (hcond.ne_nil _ (List.getElem_mem _))).property
        exact hv' (heq ▸ hmem)
      · intro hscc
        exfalso
        have heq := (hinactive v u hv').1 (sameSCC_symm hscc)
        exact hv' (heq ▸ hu)
    · simp only [hu, hv', ↓reduceDIte]
      constructor
      · intro heq
        exfalso
        have hmem : ((comps[idx ⟨rep v, hv'⟩]'(hcond.indexComponents_lt _)).head
            (hcond.ne_nil _ (List.getElem_mem _))).val ∈ activeVerts :=
          ((comps[idx ⟨rep v, hv'⟩]'(hcond.indexComponents_lt _)).head
            (hcond.ne_nil _ (List.getElem_mem _))).property
        exact hu (heq.symm ▸ hmem)
      · intro hscc
        exfalso
        have heq := (hinactive u v hu).1 hscc
        exact hu (heq ▸ hv')
    · simp only [hu, hv', ↓reduceDIte]
      exact (hinactive u v hu).symm
  · -- Part 4: v is in the same SCC as rightRep v at I.threshold
    intro v
    rw [hrightRep_eq v]
    by_cases hv' : rep v ∈ activeVerts
    · simp only [hv', ↓reduceDIte]
      set i := idx ⟨rep v, hv'⟩
      have hi : i < comps.length := hcond.indexComponents_lt _
      set c := comps[i]'hi
      have hc : c ≠ [] := hcond.ne_nil c (List.getElem_mem hi)
      have hm1 : ⟨rep v, hv'⟩ ∈ c := hcond.mem_getElem_indexComponents _
      have hm2 : c.head hc ∈ c := List.head_mem hc
      have hsc := (hcond.same_comp_iff ⟨rep v, hv'⟩ (c.head hc)).1
        ⟨c, List.getElem_mem hi, hm1, hm2⟩
      have hs1 := (hsc_iff ⟨rep v, hv'⟩ (c.head hc)).1 hsc
      exact sameSCC_trans (sameSCC_mono (prefixDigraph_mono σ π hl_le_x) (hv.rep_sameSCC v)) hs1
    · simp only [hv', ↓reduceDIte]
      exact sameSCC_mono (prefixDigraph_mono σ π hl_le_x) (hv.rep_sameSCC v)
  · -- Part 5: leftEdges characterization (when 2 ≤ I.width)
    intro hw e
    have hthresh : I.threshold = I.mid := Subproblem.threshold_of_two_le hw
    unfold buildNode
    dsimp only
    rw [List.mem_filter]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨he, hsame⟩
      have ⟨h1, h2⟩ := mem_computeActiveVerts_of_mem σ rep he
      simp only [h1, h2, ↓reduceDIte, Option.some.injEq] at hsame
      have hscc : SameSCC (prefixDigraph σ π I.mid) (σ e).1 (σ e).2 := by
        rw [← hthresh]
        exact (hrep_transfer _ _).1 ((hsc_iff _ _).1 ((hcond.indexComponents_eq_iff _ _).1 hsame))
      obtain ⟨c, hc_eq, hc_le⟩ := (sameSCC_prefixDigraph_iff σ π I.mid _ _).1 hscc
      have he' := (hv.mem_edges_iff e).1 he
      rcases he' with ⟨_, hnone⟩ | ⟨c', hc', hin⟩
      · simp [hc_eq] at hnone
      · rw [hc_eq] at hc'
        have hc_eq' : c' = c := Option.some.inj hc'.symm
        subst hc_eq'
        exact ⟨c', hc_eq, (Subproblem.inInterval_leftChild_iff hw c').2 ⟨hin, hc_le⟩⟩
    · rintro ⟨c, hc_eq, hinL⟩
      have ⟨hin, hc_le⟩ := (Subproblem.inInterval_leftChild_iff hw c).1 hinL
      have he : e ∈ edges := (hv.mem_edges_iff e).2 (Or.inr ⟨c, hc_eq, hin⟩)
      refine ⟨he, ?_⟩
      have ⟨h1, h2⟩ := mem_computeActiveVerts_of_mem σ rep he
      simp only [h1, h2, ↓reduceDIte, Option.some.injEq]
      have hscc : SameSCC (prefixDigraph σ π I.threshold) (σ e).1 (σ e).2 := by
        rw [hthresh]
        exact (sameSCC_prefixDigraph_iff σ π I.mid _ _).2 ⟨c, hc_eq, hc_le⟩
      exact (hcond.indexComponents_eq_iff _ _).2 ((hsc_iff _ _).2 ((hrep_transfer _ _).2 hscc))
  · -- Part 6: rightEdges characterization (when 2 ≤ I.width)
    intro hw e
    have hthresh : I.threshold = I.mid := Subproblem.threshold_of_two_le hw
    unfold buildNode
    dsimp only
    rw [List.mem_filter]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨he, hdiff⟩
      have ⟨h1, h2⟩ := mem_computeActiveVerts_of_mem σ rep he
      simp only [h1, h2, ↓reduceDIte, ne_eq, Option.some.injEq] at hdiff
      have hnscc : ¬ SameSCC (prefixDigraph σ π I.mid) (σ e).1 (σ e).2 := by
        intro hscc
        rw [← hthresh] at hscc
        exact hdiff ((hcond.indexComponents_eq_iff _ _).2
          ((hsc_iff _ _).2 ((hrep_transfer _ _).2 hscc)))
      rcases (hv.mem_edges_iff e).1 he with ⟨hrm, hnone⟩ | ⟨c, hc_eq, hin⟩
      · exact Or.inl ⟨hrm, hnone⟩
      · right
        have hc_gt : I.mid < c := by
          by_contra hle
          push Not at hle
          exact hnscc ((sameSCC_prefixDigraph_iff σ π I.mid _ _).2 ⟨c, hc_eq, hle⟩)
        exact ⟨c, hc_eq, (Subproblem.inInterval_rightChild_iff hw c).2 ⟨hin, hc_gt⟩⟩
    · intro h
      have he : e ∈ edges := by
        rw [hv.mem_edges_iff]
        rcases h with ⟨hrm, hnone⟩ | ⟨c, hc_eq, hinR⟩
        · exact Or.inl ⟨hrm, hnone⟩
        · exact Or.inr ⟨c, hc_eq, ((Subproblem.inInterval_rightChild_iff hw c).1 hinR).1⟩
      refine ⟨he, ?_⟩
      have ⟨h1, h2⟩ := mem_computeActiveVerts_of_mem σ rep he
      simp only [h1, h2, ↓reduceDIte, ne_eq, Option.some.injEq]
      intro hidx
      have hscc : SameSCC (prefixDigraph σ π I.mid) (σ e).1 (σ e).2 := by
        rw [← hthresh]
        exact (hrep_transfer _ _).1 ((hsc_iff _ _).1 ((hcond.indexComponents_eq_iff _ _).1 hidx))
      obtain ⟨c', hc', hle⟩ := (sameSCC_prefixDigraph_iff σ π I.mid _ _).1 hscc
      rcases h with ⟨_, hnone⟩ | ⟨c, hc_eq, hinR⟩
      · simp [hc'] at hnone
      · rw [hc_eq] at hc'
        have : c' = c := Option.some.inj hc'.symm
        have hgt := ((Subproblem.inInterval_rightChild_iff hw c).1 hinR).2
        omega

/-! ### Recursive offline tree construction -/

/-- Build the root subproblem node `[0, m]` under prediction `π`. -/
def buildRoot {V : Type*} {m : ℕ} [DecidableEq V] (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) : SubproblemNode V m :=
  buildNode σ π ⟨0, m⟩ id (List.finRange m)

/-- The interval of `buildRoot` is `⟨0, m⟩`. -/
@[simp] theorem buildRoot_interval {V : Type*} {m : ℕ} [DecidableEq V] (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) : (buildRoot σ π).interval = ⟨0, m⟩ :=
  buildNode_interval _ _ _ _ _

/-- Invariance of `buildRoot` when `π₁` and `π₂` agree on edges arriving by `⟨0, m⟩.threshold`. -/
theorem buildRoot_eq_of_predPos_le_iff {V : Type*} {m : ℕ} [DecidableEq V] (σ : Fin m → V × V)
    {π₁ π₂ : Equiv.Perm (Fin m)}
    (h : ∀ e : Fin m, predPos π₁ e ≤ (⟨0, m⟩ : Subproblem).threshold ↔
      predPos π₂ e ≤ (⟨0, m⟩ : Subproblem).threshold) :
    buildRoot σ π₁ = buildRoot σ π₂ :=
  buildNode_eq_of_predPos_le_iff σ ⟨0, m⟩ id (List.finRange m) (fun e _ ↦ h e)

/-- Build the left child of `parent` directly from `parent.rep` and `parent.leftEdges`. -/
def buildLeftChild {V : Type*} {m : ℕ} [DecidableEq V] (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) (parent : SubproblemNode V m) : SubproblemNode V m :=
  buildNode σ π parent.interval.leftChild parent.rep parent.leftEdges

/-- The interval of `buildLeftChild` is `parent.interval.leftChild`. -/
@[simp] theorem buildLeftChild_interval {V : Type*} {m : ℕ} [DecidableEq V] (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) (parent : SubproblemNode V m) :
    (buildLeftChild σ π parent).interval = parent.interval.leftChild :=
  buildNode_interval _ _ _ _ _

/-- Invariance of `buildLeftChild` when `π₁` and `π₂` agree on edges arriving by the left
child's threshold. -/
theorem buildLeftChild_eq_of_predPos_le_iff {V : Type*} {m : ℕ} [DecidableEq V]
    (σ : Fin m → V × V) {π₁ π₂ : Equiv.Perm (Fin m)} (parent : SubproblemNode V m)
    (h : ∀ e : Fin m, predPos π₁ e ≤ parent.interval.leftChild.threshold ↔
      predPos π₂ e ≤ parent.interval.leftChild.threshold) :
    buildLeftChild σ π₁ parent = buildLeftChild σ π₂ parent :=
  buildNode_eq_of_predPos_le_iff σ parent.interval.leftChild parent.rep parent.leftEdges
    (fun e _ ↦ h e)

/-- Build the right child of `parent` directly from `parent.rightRep` and `parent.rightEdges`. -/
def buildRightChild {V : Type*} {m : ℕ} [DecidableEq V] (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) (parent : SubproblemNode V m) : SubproblemNode V m :=
  buildNode σ π parent.interval.rightChild parent.rightRep parent.rightEdges

/-- The interval of `buildRightChild` is `parent.interval.rightChild`. -/
@[simp] theorem buildRightChild_interval {V : Type*} {m : ℕ} [DecidableEq V] (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) (parent : SubproblemNode V m) :
    (buildRightChild σ π parent).interval = parent.interval.rightChild :=
  buildNode_interval _ _ _ _ _

/-- Invariance of `buildRightChild` when `π₁` and `π₂` agree on edges arriving by the right
child's threshold. -/
theorem buildRightChild_eq_of_predPos_le_iff {V : Type*} {m : ℕ} [DecidableEq V]
    (σ : Fin m → V × V) {π₁ π₂ : Equiv.Perm (Fin m)} (parent : SubproblemNode V m)
    (h : ∀ e : Fin m, predPos π₁ e ≤ parent.interval.rightChild.threshold ↔
      predPos π₂ e ≤ parent.interval.rightChild.threshold) :
    buildRightChild σ π₁ parent = buildRightChild σ π₂ parent :=
  buildNode_eq_of_predPos_le_iff σ parent.interval.rightChild parent.rightRep parent.rightEdges
    (fun e _ ↦ h e)

/-- Descend `d` levels from `cur` toward `target` in the offline recursive tree. -/
def descendNode {V : Type*} {m : ℕ} [DecidableEq V] (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) : ℕ → SubproblemNode V m → ℕ → SubproblemNode V m
  | 0, cur, _ => cur
  | d + 1, cur, target =>
    if target ≤ cur.interval.mid then
      descendNode σ π d (buildLeftChild σ π cur) target
    else
      descendNode σ π d (buildRightChild σ π cur) target

/-- Base equation for `descendNode`. -/
@[simp] theorem descendNode_zero {V : Type*} {m : ℕ} [DecidableEq V] (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) (cur : SubproblemNode V m) (target : ℕ) :
    descendNode σ π 0 cur target = cur := by
  unfold descendNode; rfl

/-- Step equation for `descendNode`. -/
theorem descendNode_succ {V : Type*} {m : ℕ} [DecidableEq V] (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) (d : ℕ) (cur : SubproblemNode V m) (target : ℕ) :
    descendNode σ π (d + 1) cur target =
      if target ≤ cur.interval.mid then
        descendNode σ π d (buildLeftChild σ π cur) target
      else
        descendNode σ π d (buildRightChild σ π cur) target := by
  conv_lhs => unfold descendNode

/-- Composition of `descendNode` along the same target. -/
theorem descendNode_add {V : Type*} {m : ℕ} [DecidableEq V] (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) (target : ℕ) :
    ∀ (a b : ℕ) (cur : SubproblemNode V m),
      descendNode σ π b (descendNode σ π a cur target) target =
        descendNode σ π (a + b) cur target
  | 0, _, _ => by simp
  | a + 1, b, cur => by
    by_cases h : target ≤ cur.interval.mid
    · simp only [descendNode_succ, h, ↓reduceIte, Nat.succ_add]
      exact descendNode_add σ π target a b (buildLeftChild σ π cur)
    · simp only [descendNode_succ, h, ↓reduceIte, Nat.succ_add]
      exact descendNode_add σ π target a b (buildRightChild σ π cur)

/-- The depth-`d` subproblem node on the path to `target` in the offline recursive tree
built on `(σ, π)`. For any `I` with `InTree m d I`, taking `target = I.r` (or any
`target` with `I.inInterval target` and `1 ≤ target ≤ m`) computes the exact node for `I`. -/
def offlineNode {V : Type*} {m : ℕ} [DecidableEq V] (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) (d target : ℕ) : SubproblemNode V m :=
  descendNode σ π d (buildRoot σ π) target

/-- Characterization of `offlineNode` via `descendNode`. -/
theorem offlineNode_eq_descendNode {V : Type*} {m : ℕ} [DecidableEq V] (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) (d target : ℕ) :
    offlineNode σ π d target = descendNode σ π d (buildRoot σ π) target := by
  unfold offlineNode; rfl

/-- At depth `0`, `offlineNode` returns `buildRoot`. -/
@[simp] theorem offlineNode_zero {V : Type*} {m : ℕ} [DecidableEq V] (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) (target : ℕ) :
    offlineNode σ π 0 target = buildRoot σ π := by
  unfold offlineNode descendNode; rfl

private theorem descendNode_succ_right {V : Type*} {m : ℕ} [DecidableEq V] (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) :
    ∀ (d : ℕ) (cur : SubproblemNode V m) (target : ℕ),
      descendNode σ π (d + 1) cur target =
        if target ≤ (descendNode σ π d cur target).interval.mid then
          buildLeftChild σ π (descendNode σ π d cur target)
        else
          buildRightChild σ π (descendNode σ π d cur target)
  | 0, _, _ => rfl
  | d + 1, cur, target => by
    by_cases h : target ≤ cur.interval.mid
    · simp only [descendNode, h, ↓reduceIte]
      exact descendNode_succ_right σ π d (buildLeftChild σ π cur) target
    · simp only [descendNode, h, ↓reduceIte]
      exact descendNode_succ_right σ π d (buildRightChild σ π cur) target

/-- Step identity for `offlineNode`: descending to depth `d + 1` builds either the left
or right child of the depth-`d` node. -/
theorem offlineNode_succ {V : Type*} {m : ℕ} [DecidableEq V] (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) (d target : ℕ) :
    offlineNode σ π (d + 1) target =
      if target ≤ (offlineNode σ π d target).interval.mid then
        buildLeftChild σ π (offlineNode σ π d target)
      else
        buildRightChild σ π (offlineNode σ π d target) :=
  descendNode_succ_right σ π d (buildRoot σ π) target

/-- Every node `I` in `InTree m d I` is uniquely computed by `offlineNode σ π d I.r`,
equals `buildNode σ π I node.rep node.edges`, agrees with `offlineNode σ π d target` for
any positive `target` in `I.inInterval`, and satisfies `ValidSubproblemInput`. -/
theorem offlineNode_valid {V : Type*} {m : ℕ} [DecidableEq V] (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) :
    ∀ {d : ℕ} {I : Subproblem}, InTree m d I →
      let node := offlineNode σ π d I.r
      node.interval = I ∧
      node = buildNode σ π I node.rep node.edges ∧
      ValidSubproblemInput σ π I node.rep node.edges ∧
      (∀ target, 1 ≤ target → I.inInterval target → offlineNode σ π d target = node)
  | _, _, InTree.root hm => by
    dsimp only
    rw [offlineNode_zero]
    refine ⟨buildNode_interval _ _ _ _ _, ?_, ?_, fun _ _ _ ↦ by rw [offlineNode_zero]⟩
    · unfold buildRoot
      rw [buildNode_rep, buildNode_edges]
    · refine ⟨by rw [Subproblem.width_eq]; dsimp only; omega, le_rfl, ?_, ?_, ?_, ?_⟩
      · intro u v
        simp only [buildRoot, buildNode_rep, id_eq, prefixDigraph_zero, sameSCC_bot_iff]
      · intro v
        simp only [buildRoot, buildNode_rep, id_eq, prefixDigraph_zero, sameSCC_bot_iff]
      · simpa [buildRoot, buildNode_edges] using List.nodup_finRange m
      · intro e
        simp only [buildRoot, buildNode_edges, List.mem_finRange, true_iff, true_and]
        cases hc : combiningTime σ π (σ e).1 (σ e).2 with
        | none => exact Or.inl rfl
        | some c =>
          right
          refine ⟨c, rfl, ?_⟩
          rw [Subproblem.inInterval_iff]
          simp only [↓reduceIte]
          exact combiningTime_le_m σ π hc
  | _, _, @InTree.left _ d P hP hw => by
    dsimp only
    obtain ⟨hInt, hEqBuild, hVal, hCon⟩ := offlineNode_valid σ π hP
    set pNode := offlineNode σ π d P.r
    have hmid_pos : 1 ≤ P.mid := by have := Subproblem.l_lt_mid hw; omega
    have hmid_inP : P.inInterval P.mid := by
      rw [Subproblem.inInterval_iff_of_pos (by omega)]
      exact ⟨Subproblem.l_lt_mid hw, le_of_lt (Subproblem.mid_lt_r hw)⟩
    have hstep : offlineNode σ π (d + 1) P.leftChild.r = buildLeftChild σ π pNode := by
      rw [Subproblem.leftChild_r, offlineNode_succ, hCon P.mid hmid_pos hmid_inP, hInt]
      simp
    have hspec := buildNode_spec hVal
    have hnd := (buildNode_children_nodup σ π P pNode.rep hVal.edges_nodup).1
    have hwidthL : 1 ≤ P.leftChild.width := Subproblem.leftChild_width_pos hw
    have hrL : P.leftChild.r ≤ m := le_trans (le_of_lt (Subproblem.mid_lt_r hw)) hVal.r_le
    have hleft_eq : buildLeftChild σ π pNode =
        buildNode σ π P.leftChild pNode.rep (buildNode σ π P pNode.rep pNode.edges).leftEdges := by
      unfold buildLeftChild
      rw [hInt]
      conv_lhs => rw [hEqBuild]
      rw [buildNode_rep]
    have hvalidL : ValidSubproblemInput σ π P.leftChild (buildLeftChild σ π pNode).rep
        (buildLeftChild σ π pNode).edges := by
      rw [hleft_eq, buildNode_rep, buildNode_edges]
      refine ⟨hwidthL, hrL, hVal.rep_eq_iff, hVal.rep_sameSCC, hnd, ?_⟩
      intro e
      rw [hspec.2.2.2.2.1 hw e]
      have hne : P.leftChild.r ≠ m := by
        have := Subproblem.mid_lt_r hw
        have := hVal.r_le
        rw [Subproblem.leftChild_r]
        omega
      simp [hne]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hstep, hleft_eq, buildNode_interval]
    · rw [hstep, hleft_eq, buildNode_rep, buildNode_edges]
    · rw [hstep]; exact hvalidL
    · intro target htp htin
      have ⟨htP, htle⟩ := (Subproblem.inInterval_leftChild_iff hw target).1 htin
      rw [offlineNode_succ, hCon target htp htP, hInt]
      simp only [htle, ↓reduceIte]
      exact hstep.symm
  | _, _, @InTree.right _ d P hP hw => by
    dsimp only
    obtain ⟨hInt, hEqBuild, hVal, hCon⟩ := offlineNode_valid σ π hP
    set pNode := offlineNode σ π d P.r
    have hstep : offlineNode σ π (d + 1) P.rightChild.r = buildRightChild σ π pNode := by
      rw [Subproblem.rightChild_r, offlineNode_succ, hInt]
      have hgt : ¬ P.r ≤ P.mid := not_le_of_gt (Subproblem.mid_lt_r hw)
      simp only [hgt, ↓reduceIte]
      rfl
    have hspec := buildNode_spec hVal
    have hnd := (buildNode_children_nodup σ π P pNode.rep hVal.edges_nodup).2
    have hwidthR : 1 ≤ P.rightChild.width := Subproblem.rightChild_width_pos hw
    have hthresh : P.threshold = P.mid := Subproblem.threshold_of_two_le hw
    have hright_eq : buildRightChild σ π pNode =
        buildNode σ π P.rightChild
          (buildNode σ π P pNode.rep pNode.edges).rightRep
          (buildNode σ π P pNode.rep pNode.edges).rightEdges := by
      unfold buildRightChild
      rw [hInt]
      conv_lhs => rw [hEqBuild]
    have hvalidR : ValidSubproblemInput σ π P.rightChild (buildRightChild σ π pNode).rep
        (buildRightChild σ π pNode).edges := by
      rw [hright_eq, buildNode_rep, buildNode_edges]
      refine ⟨hwidthR, hVal.r_le, ?_, ?_, hnd, hspec.2.2.2.2.2 hw⟩
      · intro u v
        rw [Subproblem.rightChild_l, ← hthresh]
        exact hspec.2.2.1 u v
      · intro v
        rw [Subproblem.rightChild_l, ← hthresh]
        exact hspec.2.2.2.1 v
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hstep, hright_eq, buildNode_interval]
    · rw [hstep, hright_eq, buildNode_rep, buildNode_edges]
    · rw [hstep]; exact hvalidR
    · intro target htp htin
      have ⟨htP, htgt⟩ := (Subproblem.inInterval_rightChild_iff hw target).1 htin
      rw [offlineNode_succ, hCon target htp htP, hInt]
      have hnot : ¬ target ≤ P.mid := not_le_of_gt htgt
      simp only [hnot, ↓reduceIte]
      exact hstep.symm

/-! ### Lemma 4.2 (`lem:combining_time_in_subproblem`) and Lemma 5.1 (`lem:edges_in_subproblem`) -/

/-- **Lemma 5.1** (`lem:edges_in_subproblem`, sharp half-open characterization):
at any time $t$, for any subproblem $[\ell, r]$ in the offline recursive tree built on
$\hat{\sigma}_t$, an edge $e = (u, v)$ belongs to $[\ell, r]$ if and only if either
$r = m$ and $C_{u,v}(\hat{\sigma}_t)$ is undefined, or $C_{u,v}(\hat{\sigma}_t) \in (\ell, r]$
(with $0 \in [0, r]$ when $\ell = 0$ for self-loops). -/
theorem edges_in_subproblem {V : Type*} {m : ℕ} [DecidableEq V] (σ : Fin m → V × V)
    (π₀ : Equiv.Perm (Fin m)) (t : ℕ) {d : ℕ} {I : Subproblem} (hI : InTree m d I) (e : Fin m) :
    e ∈ (offlineNode σ (updatedPred π₀ t) d I.r).edges ↔
      (I.r = m ∧ combiningTime σ (updatedPred π₀ t) (σ e).1 (σ e).2 = none) ∨
        (∃ c, combiningTime σ (updatedPred π₀ t) (σ e).1 (σ e).2 = some c ∧ I.inInterval c) :=
  (offlineNode_valid σ (updatedPred π₀ t) hI).2.2.1.mem_edges_iff e

/-- Specialization of Lemma 5.1 for non-self-loop edges ($u \neq v$), where `I.inInterval c`
simplifies directly to the half-open interval $\ell < c \le r$. -/
theorem edges_in_subproblem_of_ne {V : Type*} {m : ℕ} [DecidableEq V] (σ : Fin m → V × V)
    (π₀ : Equiv.Perm (Fin m)) (t : ℕ) {d : ℕ} {I : Subproblem} (hI : InTree m d I) {e : Fin m}
    (hne : (σ e).1 ≠ (σ e).2) :
    e ∈ (offlineNode σ (updatedPred π₀ t) d I.r).edges ↔
      (I.r = m ∧ combiningTime σ (updatedPred π₀ t) (σ e).1 (σ e).2 = none) ∨
        (∃ c, combiningTime σ (updatedPred π₀ t) (σ e).1 (σ e).2 = some c ∧
          I.l < c ∧ c ≤ I.r) := by
  rw [edges_in_subproblem σ π₀ t hI e]
  constructor
  · rintro (h | ⟨c, hc, hin⟩)
    · exact Or.inl h
    · right
      have hpos := combiningTime_pos_of_ne σ (updatedPred π₀ t) hne hc
      exact ⟨c, hc, (Subproblem.inInterval_iff_of_pos hpos).1 hin⟩
  · rintro (h | ⟨c, hc, hlt, hle⟩)
    · exact Or.inl h
    · right
      have hpos := combiningTime_pos_of_ne σ (updatedPred π₀ t) hne hc
      exact ⟨c, hc, (Subproblem.inInterval_iff_of_pos hpos).2 ⟨hlt, hle⟩⟩

/-- **Lemma 4.2** (`lem:combining_time_in_subproblem`):
if subproblem $[\ell, r]$ in the offline recursive tree built on $\hat{\sigma}_t$ contains
edge $e = (u, v)$, then:
- if $C_{u,v}(\hat{\sigma}_t) = c$ is defined, then $c \in [\ell, r]$ (indeed `I.inInterval c`);
- if $C_{u,v}(\hat{\sigma}_t)$ is undefined, then $r = m$. -/
theorem combining_time_in_subproblem {V : Type*} {m : ℕ} [DecidableEq V] (σ : Fin m → V × V)
    (π₀ : Equiv.Perm (Fin m)) (t : ℕ) {d : ℕ} {I : Subproblem} (hI : InTree m d I) {e : Fin m}
    (he : e ∈ (offlineNode σ (updatedPred π₀ t) d I.r).edges) :
    (∀ c, combiningTime σ (updatedPred π₀ t) (σ e).1 (σ e).2 = some c → I.l ≤ c ∧ c ≤ I.r) ∧
      (combiningTime σ (updatedPred π₀ t) (σ e).1 (σ e).2 = none → I.r = m) := by
  have hmem := (edges_in_subproblem σ π₀ t hI e).1 he
  constructor
  · intro c hc
    rcases hmem with ⟨_, hnone⟩ | ⟨c', hc', hin⟩
    · simp [hc] at hnone
    · rw [hc] at hc'
      have hc_eq : c' = c := Option.some.inj hc'.symm
      subst hc_eq
      exact Subproblem.inInterval_imp_closed hin
  · intro hnone
    rcases hmem with ⟨hrm, _⟩ | ⟨c', hc', _⟩
    · exact hrm
    · simp [hnone] at hc'

/-! ### Case-1 counterexample to the literal closed-interval iff of Lemma 5.1 -/

/-- Counterexample edge stream on `V = Fin 4` with `m = 4` edges:
`e₀ = (0, 1)`, `e₁ = (1, 0)` (forming an SCC at time `2`), `e₂ = (2, 3)`, `e₃ = (3, 2)`. -/
def closedCounterexampleStream : Fin 4 → Fin 4 × Fin 4
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (1, 0)
  | ⟨2, _⟩ => (2, 3)
  | ⟨3, _⟩ => (3, 2)

/-- Counterexample prediction permutation on `Fin 4` swapping edges `0` and `1`, having
exact maximum error `η = 1` (satisfying the Section 2 standing assumption `η ≥ 1`). -/
def closedCounterexamplePred : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 1

private theorem closedCounterexample_hasMaxError :
    HasMaxError closedCounterexamplePred 1 ∧ ¬ HasMaxError closedCounterexamplePred 0 := by
  constructor
  · apply HasMaxError.of_forall
    intro e
    rw [edgeError_eq_dist, truePos_eq_val_add_one, predPos_eq_val_add_one]
    match e with
    | ⟨0, _⟩ => simp [closedCounterexamplePred, Nat.dist]
    | ⟨1, _⟩ => simp [closedCounterexamplePred, Nat.dist]
    | ⟨2, _⟩ => simp [closedCounterexamplePred, Nat.dist, Equiv.swap_apply_def]
    | ⟨3, _⟩ => simp [closedCounterexamplePred, Nat.dist, Equiv.swap_apply_def]
  · intro h0
    have h := h0.edgeError_le (0 : Fin 4)
    rw [edgeError_eq_dist, truePos_eq_val_add_one, predPos_eq_val_add_one] at h
    simp [closedCounterexamplePred, Nat.dist] at h

private theorem closedCounterexample_no_isolated :
    ∀ v : Fin 4, ∃ e : Fin 4,
      (closedCounterexampleStream e).1 = v ∨ (closedCounterexampleStream e).2 = v := by
  intro v
  match v with
  | ⟨0, _⟩ => exact ⟨0, Or.inl rfl⟩
  | ⟨1, _⟩ => exact ⟨0, Or.inr rfl⟩
  | ⟨2, _⟩ => exact ⟨2, Or.inl rfl⟩
  | ⟨3, _⟩ => exact ⟨2, Or.inr rfl⟩

private theorem closedCounterexample_combiningTime :
    combiningTime closedCounterexampleStream closedCounterexamplePred
      (closedCounterexampleStream 0).1 (closedCounterexampleStream 0).2 = some 2 := by
  rw [combiningTime_eq_some_iff]
  change SameSCC (prefixDigraph closedCounterexampleStream closedCounterexamplePred 2) 0 1 ∧
    ∀ k < 2, ¬ SameSCC (prefixDigraph closedCounterexampleStream closedCounterexamplePred k) 0 1
  constructor
  · have h01 : (prefixDigraph closedCounterexampleStream closedCounterexamplePred 2).Adj 0 1 :=
      (prefixDigraph_adj _ _ _ _ _).2
        ⟨⟨0, by omega⟩, by rw [predPos_eq_val_add_one]; simp [closedCounterexamplePred], rfl⟩
    have h10 : (prefixDigraph closedCounterexampleStream closedCounterexamplePred 2).Adj 1 0 :=
      (prefixDigraph_adj _ _ _ _ _).2
        ⟨⟨1, by omega⟩, by rw [predPos_eq_val_add_one]; simp [closedCounterexamplePred], rfl⟩
    exact SameSCC.mk (.single h01) (.single h10)
  · intro k hk hsc
    have hsc1 : SameSCC (prefixDigraph closedCounterexampleStream closedCounterexamplePred 1) 0 1 :=
      sameSCC_mono (prefixDigraph_mono _ _ (by omega : k ≤ 1)) hsc
    have hno : ∀ w : Fin 4, Relation.ReflTransGen
        (prefixDigraph closedCounterexampleStream closedCounterexamplePred 1).Adj 0 w →
        w = 0 := by
      intro w hw
      induction hw with
      | refl => rfl
      | tail _ hstep ih =>
        subst ih
        obtain ⟨e, he_le, he_eq⟩ := (prefixDigraph_adj _ _ _ _ _).1 hstep
        rw [predPos_eq_val_add_one] at he_le
        match e with
        | ⟨0, _⟩ =>
          simp [closedCounterexamplePred] at he_le
        | ⟨1, _⟩ =>
          simp only [closedCounterexampleStream, Prod.mk.injEq] at he_eq
          exact absurd he_eq.1 (by decide)
        | ⟨2, _⟩ =>
          simp [closedCounterexamplePred, Equiv.swap_apply_def] at he_le
        | ⟨3, _⟩ =>
          simp [closedCounterexamplePred, Equiv.swap_apply_def] at he_le
    exact absurd (hno 1 hsc1.reach) (by decide)

/-- **Counterexample to the literal closed-interval iff in Lemma 5.1 (`lem:edges_in_subproblem`)**:
satisfying **all** standing assumptions of Section 2 (`m = 4 = 2^2`, no isolated vertices,
prediction permutation `closedCounterexamplePred` with exact maximum error `η = 1 ≥ 1`),
at time `t = 0` for right child `I = ⟨2, 4⟩` (width `2`, midpoint `3`) of the root `⟨0, 4⟩`
(midpoint `2`), edge `e = 0 = (0, 1)` has combining time `C_{0,1}(\hat{σ}_0) = 2 ∈ [2, 4]`,
yet `0 ∉ E_{[2, 4]}` because at midpoint `2` vertices `0` and `1` already lie in the same
SCC so `e` is routed exclusively to the left child `[0, 2]`. -/
theorem edges_in_subproblem_closed_counterexample :
    HasMaxError closedCounterexamplePred 1 ∧
    ¬ HasMaxError closedCounterexamplePred 0 ∧
    (∀ v : Fin 4, ∃ e : Fin 4,
      (closedCounterexampleStream e).1 = v ∨ (closedCounterexampleStream e).2 = v) ∧
    ∃ (I : Subproblem) (_ : InTree 4 1 I),
      2 ≤ I.width ∧
      combiningTime closedCounterexampleStream (updatedPred closedCounterexamplePred 0)
        (closedCounterexampleStream 0).1 (closedCounterexampleStream 0).2 = some 2 ∧
      (I.l ≤ 2 ∧ 2 ≤ I.r) ∧
      (0 : Fin 4) ∉ (offlineNode closedCounterexampleStream
        (updatedPred closedCounterexamplePred 0) 1 I.r).edges := by
  have htree : InTree 4 1 ⟨2, 4⟩ := by
    have hroot : InTree 4 0 ⟨0, 4⟩ := InTree.root (by omega)
    exact hroot.right (by rw [Subproblem.width_eq]; dsimp only; omega)
  refine ⟨closedCounterexample_hasMaxError.1, closedCounterexample_hasMaxError.2,
    closedCounterexample_no_isolated, ⟨2, 4⟩, htree,
    by rw [Subproblem.width_eq]; dsimp only; omega, ?_,
    ⟨le_rfl, by simp⟩, ?_⟩
  · rw [updatedPred_zero]
    exact closedCounterexample_combiningTime
  · intro hmem
    have h := (edges_in_subproblem closedCounterexampleStream closedCounterexamplePred 0 htree 0).1
      hmem
    rw [updatedPred_zero, closedCounterexample_combiningTime] at h
    rcases h with ⟨_, hnone⟩ | ⟨c, hc, hin⟩
    · simp at hnone
    · have hc2 : c = 2 := Option.some.inj hc.symm
      subst hc2
      rw [Subproblem.inInterval_iff] at hin
      simp at hin

end Papers.arxiv_2604_26062
