module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Morse, Tamás Kozsik, "Fully Dynamic
   Maintenance of Loop Nesting Forests in Reducible Flow Graphs", arXiv:2604.13664,
   https://arxiv.org/abs/2604.13664. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2604_13664.FlowGraph
public import Papers.arxiv_2604_13664.DFSTree

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Chain

/-!
# Reducible Flow Graphs and Havlak Loop Nesting Forests

This module formalizes reducible flow graphs, Tarjan's dominator/DFS back-edge characterizations of
reducibility, natural loop bodies, the lamellar nesting theorem for reducible loops, the Havlak
loop-type / immediate-header encoding `(loopTypes, loopHeaders)`, loop-header acyclicity, and the
relationship between loop-forest ancestry and dominance.

## Main definitions

* `Papers.arxiv_2604_13664.IsReducible`: retreat-free / dominator-back-edge characterization of
  reducible flow graphs (no directed cycle uses exclusively non-dominating edges).
* `Papers.arxiv_2604_13664.LoopType`, `Papers.arxiv_2604_13664.LNFState`: Havlak per-vertex
  loop classification (`nonHeader`, `selfLoop`, `reducible`) and immediate-header map.
* `Papers.arxiv_2604_13664.HasBackEdge`, `Papers.arxiv_2604_13664.canonicalLoopType`,
  `Papers.arxiv_2604_13664.naturalLoop`: proper back edges, canonical loop types, and natural
  loop bodies relative to a DFS tree `D`.
* `Papers.arxiv_2604_13664.IsImmLoopHeader`, `Papers.arxiv_2604_13664.IsValidLNF`,
  `Papers.arxiv_2604_13664.IsLoopAncestor`: immediate enclosing loop header relation, canonical
  validity of a Havlak loop nesting forest, and loop-forest ancestry.

## Main results

* `Papers.arxiv_2604_13664.dominates_implies_isTreeAncestor`: every dominator of `v` is a tree
  ancestor of `v` in every DFS spanning tree.
* `Papers.arxiv_2604_13664.isReducible_iff_dfst_back_edges_dominate`,
  `Papers.arxiv_2604_13664.isReducible_iff_exists_dfst_back_edges_dominate`,
  `Papers.arxiv_2604_13664.IsReducible.anti`: Tarjan's DFS back-edge characterizations and
  subgraph monotonicity of reducibility.
* `Papers.arxiv_2604_13664.header_dominates_of_mem_naturalLoop`,
  `Papers.arxiv_2604_13664.naturalLoop_strongly_connected`: loop-body dominance and strong
  connectivity.
* `Papers.arxiv_2604_13664.naturalLoop_nested_or_disjoint`,
  `Papers.arxiv_2604_13664.naturalLoop_ssubset_of_mem`: the lamellar forest property of
  reducible loops.
* `Papers.arxiv_2604_13664.IsValidLNF.mem_naturalLoop_iff_isLoopAncestor`,
  `Papers.arxiv_2604_13664.IsValidLNF.dominates_of_isLoopAncestor`,
  `Papers.arxiv_2604_13664.IsValidLNF.dominates_iff_isLoopAncestor_of_reachable`: loop-forest
  characterization and dominator recovery.
* `Papers.arxiv_2604_13664.not_isReducible_of_entry_edge`: entry from a non-ancestor into a nested
  reducible loop body witnesses irreducibility even across DFS-tree restructuring.

## References

* R. E. Tarjan, *Testing flow graph reducibility*, Journal of Computer and System Sciences 9(3),
  1974, pp. 355–365, `doi:10.1016/S0022-0000(74)80049-8`.
* P. Havlak, *Nesting of reducible and irreducible loops*, ACM Transactions on Programming
  Languages and Systems 19(4), 1997, pp. 557–567, `doi:10.1145/262004.262005`.
* G. Ramalingam, *Identifying loops in almost linear time*, ACM Transactions on Programming
  Languages and Systems 21(2), 1999, pp. 175–188, `doi:10.1145/316686.316687`.
* G. Ramalingam, *On loops, dominators, and dominance frontiers*, ACM Transactions on Programming
  Languages and Systems 24(5), 2002, pp. 455–490, `doi:10.1145/570886.570887`.
-/

public section

namespace Papers.arxiv_2604_13664

section Reducibility

variable {V : Type*}

/-- A rooted digraph `(G, r)` is **reducible** if every directed cycle passes through at least one
edge `(a, b)` whose target `b` dominates its source `a`. Equivalently, the subgraph of
non-dominating edges is acyclic. -/
def IsReducible (G : Digraph V) (r : V) : Prop :=
  ∀ v : V, ¬ Relation.TransGen (fun a b => G.Adj a b ∧ ¬ Dominates G r b a) v v

/-- Definitional characterization of `IsReducible`. -/
theorem isReducible_iff {G : Digraph V} {r : V} :
    IsReducible G r ↔
      ∀ v : V, ¬ Relation.TransGen (fun a b => G.Adj a b ∧ ¬ Dominates G r b a) v v :=
  Iff.rfl

/-- Deleting edges from a reducible flow graph preserves reducibility. -/
theorem IsReducible.anti {G H : Digraph V} {r : V} (hHG : H ≤ G) (hG : IsReducible G r) :
    IsReducible H r := by
  rw [isReducible_iff] at hG ⊢
  intro v hcyc
  have hmono : ∀ {a : V},
      Relation.TransGen (fun x y => H.Adj x y ∧ ¬ Dominates H r y x) v a →
      Relation.TransGen (fun x y => G.Adj x y ∧ ¬ Dominates G r y x) v a := by
    intro a hpath
    induction hpath with
    | single hab =>
      exact .single ⟨hHG hab.1, fun hd => hab.2 (dominates_mono hHG hd)⟩
    | tail _ hbc ih =>
      exact ih.tail ⟨hHG hbc.1, fun hd => hbc.2 (dominates_mono hHG hd)⟩
  exact hG v (hmono hcyc)

/-- In any DFS spanning tree `D` of `(G, r)`, every dominator of `v` is a `D.tree`-ancestor of
`v`. -/
theorem dominates_implies_isTreeAncestor {G : Digraph V} {r : V} (D : DFSTree G r)
    {d v : V} (hd : Dominates G r d v) : IsTreeAncestor D.tree d v := by
  have hrv := isTreeAncestor_root_of_isOutArborescence D.arborescence v
  obtain ⟨l, hl⟩ := exists_isWalk_of_isTreeAncestor hrv
  have hd_mem : d ∈ l := hd.mem (hl.mono D.le)
  obtain ⟨_, l₂, _, hl₂, _, _, _, _⟩ := hl.split_first hd_mem
  exact hl₂.isTreeAncestor

private theorem tree_adj_not_dominates {G : Digraph V} {r : V} (D : DFSTree G r)
    {a b : V} (hab : D.tree.Adj a b) : ¬ Dominates G r b a := by
  intro hba
  have hanc := isTreeAncestor_iff.mp (dominates_implies_isTreeAncestor D hba)
  have hB := Digraph.IsBranching.of_isOutArborescence D.arborescence
  exact hB.acyclic (Relation.TransGen.head' hab hanc)

/-- **Tarjan's Characterization (universal)**: `(G, r)` is reducible if and only if in **every**
DFS spanning tree `D`, every back edge `(u, v)` satisfies `Dominates G r v u`. -/
theorem isReducible_iff_dfst_back_edges_dominate {G : Digraph V} {r : V}
    (hne : Nonempty (DFSTree G r)) :
    IsReducible G r ↔
      ∀ (D : DFSTree G r) (u v : V),
        G.Adj u v → IsTreeAncestor D.tree v u → Dominates G r v u := by
  constructor
  · intro hred D u v huv hvu
    by_contra hn
    have htree_nondom :
        Relation.ReflTransGen (fun a b => G.Adj a b ∧ ¬ Dominates G r b a) v u :=
      hvu.reflTransGen_mono fun hab => ⟨D.le hab, tree_adj_not_dominates D hab⟩
    exact isReducible_iff.mp hred v (Relation.TransGen.tail' htree_nondom ⟨huv, hn⟩)
  · intro hback v hcyc
    obtain ⟨D⟩ := hne
    have hnonback : ∀ {a : V},
        Relation.TransGen (fun x y => G.Adj x y ∧ ¬ Dominates G r y x) v a →
        Relation.TransGen (fun x y => G.Adj x y ∧ ¬ IsTreeAncestor D.tree y x) v a := by
      intro a hpath
      induction hpath with
      | single hab =>
        exact .single ⟨hab.1, fun hba => hab.2 (hback D _ _ hab.1 hba)⟩
      | tail _ hbc ih =>
        exact ih.tail ⟨hbc.1, fun hcb => hbc.2 (hback D _ _ hbc.1 hcb)⟩
    exact D.acyclic_nonBackEdges v (hnonback hcyc)

/-- **Tarjan's Characterization (existential)**: `(G, r)` is reducible if and only if **there
exists** a DFS spanning tree `D` whose back edges all dominate their sources. -/
theorem isReducible_iff_exists_dfst_back_edges_dominate {G : Digraph V} {r : V}
    (hne : Nonempty (DFSTree G r)) :
    IsReducible G r ↔
      ∃ (D : DFSTree G r), ∀ u v : V,
        G.Adj u v → IsTreeAncestor D.tree v u → Dominates G r v u := by
  constructor
  · intro hred
    obtain ⟨D⟩ := hne
    exact ⟨D, (isReducible_iff_dfst_back_edges_dominate ⟨D⟩).mp hred D⟩
  · rintro ⟨D, hback⟩ v hcyc
    have hnonback : ∀ {a : V},
        Relation.TransGen (fun x y => G.Adj x y ∧ ¬ Dominates G r y x) v a →
        Relation.TransGen (fun x y => G.Adj x y ∧ ¬ IsTreeAncestor D.tree y x) v a := by
      intro a hpath
      induction hpath with
      | single hab =>
        exact .single ⟨hab.1, fun hba => hab.2 (hback _ _ hab.1 hba)⟩
      | tail _ hbc ih =>
        exact ih.tail ⟨hbc.1, fun hcb => hbc.2 (hback _ _ hbc.1 hcb)⟩
    exact D.acyclic_nonBackEdges v (hnonback hcyc)

/-- In a reducible graph, an edge `G.Adj u v` is a back edge in a DFS tree `D` if and only if `v`
dominates `u` (independent of `D`). -/
theorem IsReducible.isTreeAncestor_iff_dominates_of_adj {G : Digraph V} {r : V}
    (hred : IsReducible G r) (D : DFSTree G r) {u v : V} (huv : G.Adj u v) :
    IsTreeAncestor D.tree v u ↔ Dominates G r v u :=
  ⟨fun hvu => (isReducible_iff_dfst_back_edges_dominate ⟨D⟩).mp hred D u v huv hvu,
    dominates_implies_isTreeAncestor D⟩

end Reducibility

section NaturalLoops

variable {V : Type*}

/-- Havlak loop classification of a vertex in a reducible flow graph. -/
inductive LoopType
  /-- Not the header of any loop. -/
  | nonHeader
  /-- Header of a self-loop `(v, v)` only, with no proper back edge `(z, v)` (`z ≠ v`). -/
  | selfLoop
  /-- Header of a nontrivial reducible loop (at least one proper back edge `(z, v)`, `z ≠ v`). -/
  | reducible
  deriving DecidableEq, Repr, Inhabited

/-- Per-vertex state representing a Havlak loop nesting forest. -/
@[ext]
structure LNFState (V : Type*) where
  /-- Loop role of each vertex (`nonHeader`, `selfLoop`, or `reducible`). -/
  loopTypes : V → LoopType
  /-- Immediate strictly enclosing reducible loop header of each vertex (`none` if top-level). -/
  loopHeaders : V → Option V

/-- Vertex `h` has at least one proper back edge `(z, h)` with `z ≠ h` relative to DFS tree `D`. -/
def HasBackEdge (G : Digraph V) {r : V} (D : DFSTree G r) (h : V) : Prop :=
  ∃ z : V, z ≠ h ∧ G.Adj z h ∧ IsTreeAncestor D.tree h z

/-- Characterization of `HasBackEdge G D h`. -/
theorem hasBackEdge_iff {G : Digraph V} {r : V} {D : DFSTree G r} {h : V} :
    HasBackEdge G D h ↔ ∃ z : V, z ≠ h ∧ G.Adj z h ∧ IsTreeAncestor D.tree h z :=
  Iff.rfl

/-- Canonical Havlak loop type of vertex `h` in `(G, D)`. -/
noncomputable def canonicalLoopType (G : Digraph V) {r : V} (D : DFSTree G r) (h : V) :
    LoopType := by
  classical
  exact if HasBackEdge G D h then .reducible
    else if G.Adj h h then .selfLoop
    else .nonHeader

/-- Exact characterization of `canonicalLoopType` equaling `.reducible`. -/
theorem canonicalLoopType_eq_reducible_iff {G : Digraph V} {r : V} {D : DFSTree G r} {h : V} :
    canonicalLoopType G D h = .reducible ↔ HasBackEdge G D h := by
  classical
  simp only [canonicalLoopType]
  split_ifs with h1 h2
  · exact ⟨fun _ => h1, fun _ => rfl⟩
  all_goals exact ⟨fun h => (by cases h), fun h => absurd h h1⟩

/-- Exact characterization of `canonicalLoopType` equaling `.selfLoop`. -/
theorem canonicalLoopType_eq_selfLoop_iff {G : Digraph V} {r : V} {D : DFSTree G r} {h : V} :
    canonicalLoopType G D h = .selfLoop ↔ ¬ HasBackEdge G D h ∧ G.Adj h h := by
  classical
  simp only [canonicalLoopType]
  split_ifs with h1 h2
  · exact ⟨fun h => (by cases h), fun ⟨hn, _⟩ => absurd h1 hn⟩
  · exact ⟨fun _ => ⟨h1, h2⟩, fun _ => rfl⟩
  · exact ⟨fun h => (by cases h), fun ⟨_, hh⟩ => absurd hh h2⟩

/-- Exact characterization of `canonicalLoopType` equaling `.nonHeader`. -/
theorem canonicalLoopType_eq_nonHeader_iff {G : Digraph V} {r : V} {D : DFSTree G r} {h : V} :
    canonicalLoopType G D h = .nonHeader ↔ ¬ HasBackEdge G D h ∧ ¬ G.Adj h h := by
  classical
  simp only [canonicalLoopType]
  split_ifs with h1 h2
  · exact ⟨fun h => (by cases h), fun ⟨hn, _⟩ => absurd h1 hn⟩
  · exact ⟨fun h => (by cases h), fun ⟨_, hn⟩ => absurd h2 hn⟩
  · exact ⟨fun _ => ⟨h1, h2⟩, fun _ => rfl⟩

/-- The **natural loop** `naturalLoop G D h` of a vertex `h` relative to DFS tree `D`: if `h` has
a proper back edge, it consists of `h` together with all vertices reachable in `G \ {h}` backward
from some proper back-edge source `z` of `h`; otherwise it is empty. -/
def naturalLoop (G : Digraph V) {r : V} (D : DFSTree G r) (h : V) : Set V :=
  {v | HasBackEdge G D h ∧
    (v = h ∨ ∃ z : V, z ≠ h ∧ G.Adj z h ∧ IsTreeAncestor D.tree h z ∧
      Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ≠ h ∧ b ≠ h) v z)}

/-- Characterization of membership in `naturalLoop G D h`. -/
theorem mem_naturalLoop_iff {G : Digraph V} {r : V} {D : DFSTree G r} {h v : V} :
    v ∈ naturalLoop G D h ↔
      HasBackEdge G D h ∧
        (v = h ∨ ∃ z : V, z ≠ h ∧ G.Adj z h ∧ IsTreeAncestor D.tree h z ∧
          Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ≠ h ∧ b ≠ h) v z) :=
  Iff.rfl

/-- `h` belongs to `naturalLoop G D h` if and only if `h` has a proper back edge. -/
theorem mem_naturalLoop_self {G : Digraph V} {r : V} {D : DFSTree G r} {h : V} :
    h ∈ naturalLoop G D h ↔ HasBackEdge G D h :=
  ⟨fun hmem => hmem.1, fun hback => ⟨hback, .inl rfl⟩⟩

/-- Every vertex belonging to `naturalLoop G D h` witnesses `HasBackEdge G D h`. -/
theorem hasBackEdge_of_mem_naturalLoop {G : Digraph V} {r : V} {D : DFSTree G r} {h v : V}
    (hv : v ∈ naturalLoop G D h) : HasBackEdge G D h :=
  hv.1

/-- Every proper back-edge source `z` targeting `h` belongs to `naturalLoop G D h`. -/
theorem mem_naturalLoop_of_backEdge {G : Digraph V} {r : V} {D : DFSTree G r} {h z : V}
    (hzh_ne : z ≠ h) (hzh : G.Adj z h) (hanc : IsTreeAncestor D.tree h z) :
    z ∈ naturalLoop G D h :=
  ⟨⟨z, hzh_ne, hzh, hanc⟩, .inr ⟨z, hzh_ne, hzh, hanc, .refl⟩⟩

/-- Backward closure of `naturalLoop G D h \ {h}` along edges `(u, v)` with `u ≠ h`. -/
theorem mem_naturalLoop_of_adj_ne {G : Digraph V} {r : V} {D : DFSTree G r} {h u v : V}
    (huv : G.Adj u v) (hv : v ∈ naturalLoop G D h) (hne_v : v ≠ h) (hne_u : u ≠ h) :
    u ∈ naturalLoop G D h := by
  obtain ⟨hback, hveq | ⟨z, hzh_ne, hzh, hanc, hvz⟩⟩ := hv
  · exact absurd hveq hne_v
  · exact ⟨hback, .inr ⟨z, hzh_ne, hzh, hanc, .head ⟨huv, hne_u, hne_v⟩ hvz⟩⟩

/-- Backward closure of `naturalLoop G D h` along `h`-avoiding paths. -/
theorem mem_naturalLoop_of_reflTransGen {G : Digraph V} {r : V} {D : DFSTree G r} {h u v : V}
    (huv : Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ≠ h ∧ b ≠ h) u v)
    (hv : v ∈ naturalLoop G D h) : u ∈ naturalLoop G D h := by
  induction huv using Relation.ReflTransGen.head_induction_on with
  | refl => exact hv
  | @head a b hab _ ih =>
    exact mem_naturalLoop_of_adj_ne hab.1 ih hab.2.2 hab.2.1

/-- In a reducible flow graph, a loop header `h` dominates every member `v` of its natural loop. -/
theorem header_dominates_of_mem_naturalLoop {G : Digraph V} {r : V} (hred : IsReducible G r)
    {D : DFSTree G r} {h v : V} (hv : v ∈ naturalLoop G D h) :
    Dominates G r h v := by
  obtain ⟨_, rfl | ⟨z, hzh_ne, hzh, hanc, hvz⟩⟩ := hv
  · exact dominates_refl G r v
  · by_cases hvh : v = h
    · exact hvh ▸ dominates_refl G r h
    · have hdom_z : Dominates G r h z :=
        (hred.isTreeAncestor_iff_dominates_of_adj D hzh).mp hanc
      by_contra hndom
      have havoid : ¬ (h = r ∨ h = v ∨
          ¬ Relation.ReflTransGen (fun x y => G.Adj x y ∧ x ≠ h ∧ y ≠ h) r v) :=
        fun h' => hndom (dominates_iff_avoiding.mpr h')
      rw [not_or, not_or, not_not] at havoid
      obtain ⟨hhr, _, hrv⟩ := havoid
      obtain hr | hz | hna := dominates_iff_avoiding.mp hdom_z
      · exact hhr hr
      · exact hzh_ne hz.symm
      · exact hna (hrv.trans hvz)

/-- In a reducible flow graph, every member of `naturalLoop G D h` is a `D.tree`-descendant of
`h`. -/
theorem isTreeAncestor_of_mem_naturalLoop {G : Digraph V} {r : V} (hred : IsReducible G r)
    {D : DFSTree G r} {h v : V} (hv : v ∈ naturalLoop G D h) :
    IsTreeAncestor D.tree h v :=
  dominates_implies_isTreeAncestor D (header_dominates_of_mem_naturalLoop hred hv)

/-- Every vertex on the `D.tree`-path between `h` and `v ∈ naturalLoop G D h` lies in
`naturalLoop G D h`. -/
theorem naturalLoop_tree_subset {G : Digraph V} {r : V}
    {D : DFSTree G r} {h w v : V} (hv : v ∈ naturalLoop G D h)
    (hhw : IsTreeAncestor D.tree h w) (hwv : IsTreeAncestor D.tree w v) :
    w ∈ naturalLoop G D h := by
  by_cases hwh : w = h
  · rw [hwh]
    exact mem_naturalLoop_self.mpr hv.1
  · have hvh : v ≠ h := fun heq =>
      hwh (isTreeAncestor_antisymm D.arborescence (heq ▸ hwv) hhw)
    obtain ⟨hback, hveq | ⟨z, hzh_ne, hzh, hanc, hvz⟩⟩ := hv
    · exact absurd hveq hvh
    · have hreach : Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ≠ h ∧ b ≠ h) w v := by
        obtain ⟨l, hl⟩ := exists_isWalk_of_isTreeAncestor hwv
        exact (hl.mono D.le).avoid_set_reflTransGen (S := {h}) fun z hz hzh => by
          obtain ⟨l₁, _, hl₁, _, _, _, _, _⟩ := hl.split_first hz
          have hzw : IsTreeAncestor D.tree w z := hl₁.isTreeAncestor
          exact hwh (isTreeAncestor_antisymm D.arborescence (Set.mem_singleton_iff.mp hzh ▸ hzw)
            hhw)
      exact ⟨hback, .inr ⟨z, hzh_ne, hzh, hanc, hreach.trans hvz⟩⟩

/-- In a reducible flow graph, `naturalLoop G D h` is strongly connected inside itself: every
`v ∈ naturalLoop G D h` can reach `h` and be reached from `h` by walks whose vertices all lie in
`naturalLoop G D h`. -/
theorem naturalLoop_strongly_connected {G : Digraph V} {r : V} (hred : IsReducible G r)
    {D : DFSTree G r} {h v : V} (hv : v ∈ naturalLoop G D h) :
    (∃ l₁, IsWalk G h v l₁ ∧ ∀ x ∈ l₁, x ∈ naturalLoop G D h) ∧
    (∃ l₂, IsWalk G v h l₂ ∧ ∀ x ∈ l₂, x ∈ naturalLoop G D h) := by
  have hanc := isTreeAncestor_of_mem_naturalLoop hred hv
  obtain ⟨l₁, hl₁⟩ := exists_isWalk_of_isTreeAncestor hanc
  refine ⟨⟨l₁, hl₁.mono D.le, fun x hx => ?_⟩, ?_⟩
  · obtain ⟨l₁₀, l₁', hl₁₀, hl₁', _, _, _, _⟩ := hl₁.split_first hx
    exact naturalLoop_tree_subset hv hl₁₀.isTreeAncestor hl₁'.isTreeAncestor
  · obtain ⟨hback, rfl | ⟨z, hzh_ne, hzh, hanc_z, hvz⟩⟩ := hv
    · refine ⟨[v], isWalk_singleton G v, fun x hx => ?_⟩
      rw [List.mem_singleton.mp hx]
      exact mem_naturalLoop_self.mpr hback
    · let H : Digraph V := { Adj := fun a b => G.Adj a b ∧ a ≠ h ∧ b ≠ h }
      obtain ⟨l₂, hl₂⟩ := exists_isWalk_of_reflTransGen (G := H) hvz
      refine ⟨l₂ ++ [h], (hl₂.mono (show H ≤ G from fun _ _ e => e.1)).concat hzh, fun x hx => ?_⟩
      rcases List.mem_append.mp hx with hx₂ | hx_end
      · obtain ⟨_, l₂', _, hl₂', _, _, _, _⟩ := hl₂.split_first hx₂
        exact ⟨hback, .inr ⟨z, hzh_ne, hzh, hanc_z, hl₂'.reflTransGen⟩⟩
      · rw [List.mem_singleton.mp hx_end]
        exact mem_naturalLoop_self.mpr hback

private theorem mem_naturalLoop_subset_helper {G : Digraph V} {r : V}
    (hG : IsFlowGraph G r) (hred : IsReducible G r) {D : DFSTree G r} {h₁ h₂ : V}
    (hne : h₁ ≠ h₂) (hdom : Dominates G r h₂ h₁)
    (hx₁ : ∃ x, x ∈ naturalLoop G D h₁ ∧ x ∈ naturalLoop G D h₂) :
    naturalLoop G D h₁ ⊆ naturalLoop G D h₂ ∧ h₂ ∉ naturalLoop G D h₁ := by
  have hh2_n1 : h₂ ∉ naturalLoop G D h₁ := by
    intro h21
    have h12 : Dominates G r h₁ h₂ := header_dominates_of_mem_naturalLoop hred h21
    exact hne (dominates_antisymm (hG.reachable h₁) hdom h12).symm
  obtain ⟨x, hx1, hx2⟩ := hx₁
  have hxh2 : x ≠ h₂ := fun heq => hh2_n1 (heq ▸ hx1)
  have hh1_in2 : h₁ ∈ naturalLoop G D h₂ := by
    obtain ⟨hback2, hxeq | ⟨z₂, hz2_ne, hz2, hanc2, hxz2⟩⟩ := hx2
    · exact absurd hxeq hxh2
    · have hh1_x : IsTreeAncestor D.tree h₁ x := isTreeAncestor_of_mem_naturalLoop hred hx1
      have hh2_h1 : IsTreeAncestor D.tree h₂ h₁ := dominates_implies_isTreeAncestor D hdom
      obtain ⟨l, hl⟩ := exists_isWalk_of_isTreeAncestor hh1_x
      have hreach_h1_x :
          Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ≠ h₂ ∧ b ≠ h₂) h₁ x := by
        refine (hl.mono D.le).avoid_set_reflTransGen (S := {h₂}) fun y hy hy2 => ?_
        rw [Set.mem_singleton_iff] at hy2
        obtain ⟨l₁, _, hl₁, _, _, _, _, _⟩ := hl.split_first hy
        have h12 : IsTreeAncestor D.tree h₁ h₂ := hy2 ▸ hl₁.isTreeAncestor
        exact hne (isTreeAncestor_antisymm D.arborescence h12 hh2_h1)
      exact ⟨hback2, .inr ⟨z₂, hz2_ne, hz2, hanc2, hreach_h1_x.trans hxz2⟩⟩
  refine ⟨fun v hv1 => ?_, hh2_n1⟩
  obtain ⟨_, ⟨lv, hlv_walk, hlv_mem⟩⟩ := naturalLoop_strongly_connected hred hv1
  have hreach_v_h1 :
      Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ≠ h₂ ∧ b ≠ h₂) v h₁ :=
    hlv_walk.avoid_set_reflTransGen (S := {h₂}) fun w hw hw2 =>
      hh2_n1 (Set.mem_singleton_iff.mp hw2 ▸ hlv_mem w hw)
  exact mem_naturalLoop_of_reflTransGen hreach_v_h1 hh1_in2

/-- **Lamellar Forest Theorem**: in a reducible flow graph, any two natural loops are either
nested (one contained in the other) or disjoint. -/
theorem naturalLoop_nested_or_disjoint {G : Digraph V} {r : V}
    (hG : IsFlowGraph G r) (hred : IsReducible G r) (D : DFSTree G r) (h₁ h₂ : V) :
    naturalLoop G D h₁ ⊆ naturalLoop G D h₂ ∨
      naturalLoop G D h₂ ⊆ naturalLoop G D h₁ ∨
      Disjoint (naturalLoop G D h₁) (naturalLoop G D h₂) := by
  by_cases hdisj : Disjoint (naturalLoop G D h₁) (naturalLoop G D h₂)
  · exact .inr (.inr hdisj)
  · rw [Set.not_disjoint_iff] at hdisj
    obtain ⟨x, hx1, hx2⟩ := hdisj
    by_cases heq : h₁ = h₂
    · subst heq; exact .inl Set.Subset.rfl
    · have hd1 := header_dominates_of_mem_naturalLoop hred hx1
      have hd2 := header_dominates_of_mem_naturalLoop hred hx2
      rcases dominates_total (hG.reachable x) hd1 hd2 with h12 | h21
      · exact .inr (.inl (mem_naturalLoop_subset_helper hG hred (Ne.symm heq) h12
          ⟨x, hx2, hx1⟩).1)
      · exact .inl (mem_naturalLoop_subset_helper hG hred heq h21 ⟨x, hx1, hx2⟩).1

/-- Strict nesting corollary: if `h₁ ≠ h₂` and `h₁ ∈ naturalLoop G D h₂`, then
`naturalLoop G D h₁ ⊂ naturalLoop G D h₂` with `h₂ ∉ naturalLoop G D h₁`. -/
theorem naturalLoop_ssubset_of_mem {G : Digraph V} {r : V}
    (hG : IsFlowGraph G r) (hred : IsReducible G r) {D : DFSTree G r} {h₁ h₂ : V}
    (hne : h₁ ≠ h₂) (hmem : h₁ ∈ naturalLoop G D h₂) :
    naturalLoop G D h₁ ⊂ naturalLoop G D h₂ ∧ h₂ ∉ naturalLoop G D h₁ := by
  by_cases hback1 : HasBackEdge G D h₁
  · obtain ⟨hsub, hnmem⟩ := mem_naturalLoop_subset_helper hG hred hne
      (header_dominates_of_mem_naturalLoop hred hmem) ⟨h₁, mem_naturalLoop_self.mpr hback1, hmem⟩
    exact ⟨⟨hsub, fun hsup => hnmem (hsup (mem_naturalLoop_self.mpr hmem.1))⟩, hnmem⟩
  · have hemp : naturalLoop G D h₁ = ∅ := Set.eq_empty_of_forall_notMem fun _ hv => hback1 hv.1
    rw [hemp]
    refine ⟨⟨Set.empty_subset _, fun hsup => ?_⟩, Set.notMem_empty h₂⟩
    exact absurd (hsup (mem_naturalLoop_self.mpr hmem.1)) (Set.notMem_empty h₂)

/-- On a reducible graph, `HasBackEdge` is independent of the choice of DFS spanning tree. -/
theorem IsReducible.hasBackEdge_iff_of_dfsTree {G : Digraph V} {r : V}
    (hred : IsReducible G r) (D₁ D₂ : DFSTree G r) (h : V) :
    HasBackEdge G D₁ h ↔ HasBackEdge G D₂ h := by
  constructor <;> rintro ⟨z, hzne, hzh, hanc⟩
  · exact ⟨z, hzne, hzh, (hred.isTreeAncestor_iff_dominates_of_adj D₂ hzh).mpr
      ((hred.isTreeAncestor_iff_dominates_of_adj D₁ hzh).mp hanc)⟩
  · exact ⟨z, hzne, hzh, (hred.isTreeAncestor_iff_dominates_of_adj D₁ hzh).mpr
      ((hred.isTreeAncestor_iff_dominates_of_adj D₂ hzh).mp hanc)⟩

/-- On a reducible graph, `canonicalLoopType` is independent of the choice of DFS tree. -/
theorem IsReducible.canonicalLoopType_eq_of_dfsTree {G : Digraph V} {r : V}
    (hred : IsReducible G r) (D₁ D₂ : DFSTree G r) (h : V) :
    canonicalLoopType G D₁ h = canonicalLoopType G D₂ h := by
  classical
  simp only [canonicalLoopType, hred.hasBackEdge_iff_of_dfsTree D₁ D₂ h]

/-- On a reducible graph, `naturalLoop` is independent of the choice of DFS tree. -/
theorem IsReducible.naturalLoop_eq_of_dfsTree {G : Digraph V} {r : V}
    (hred : IsReducible G r) (D₁ D₂ : DFSTree G r) (h : V) :
    naturalLoop G D₁ h = naturalLoop G D₂ h := by
  ext v
  simp only [mem_naturalLoop_iff, hred.hasBackEdge_iff_of_dfsTree D₁ D₂ h]
  constructor <;> rintro ⟨hb, rfl | ⟨z, hzne, hzh, hanc, hvz⟩⟩
  · exact ⟨hb, .inl rfl⟩
  · exact ⟨hb, .inr ⟨z, hzne, hzh, (hred.isTreeAncestor_iff_dominates_of_adj D₂ hzh).mpr
      ((hred.isTreeAncestor_iff_dominates_of_adj D₁ hzh).mp hanc), hvz⟩⟩
  · exact ⟨hb, .inl rfl⟩
  · exact ⟨hb, .inr ⟨z, hzne, hzh, (hred.isTreeAncestor_iff_dominates_of_adj D₁ hzh).mpr
      ((hred.isTreeAncestor_iff_dominates_of_adj D₂ hzh).mp hanc), hvz⟩⟩

end NaturalLoops

section LoopNestingForest

variable {V : Type*}

/-- Relational specification of the immediate strictly enclosing reducible loop header `h?` of
vertex `v` relative to `(G, D)`. -/
def IsImmLoopHeader (G : Digraph V) {r : V} (D : DFSTree G r) (v : V) (h? : Option V) : Prop :=
  match h? with
  | none => ∀ h : V, h ≠ v → v ∉ naturalLoop G D h
  | some h =>
    h ≠ v ∧ v ∈ naturalLoop G D h ∧
      ∀ h' : V, h' ≠ v → v ∈ naturalLoop G D h' → naturalLoop G D h ⊆ naturalLoop G D h'

/-- Characterization of `IsImmLoopHeader G D v none`. -/
theorem isImmLoopHeader_none_iff {G : Digraph V} {r : V} {D : DFSTree G r} {v : V} :
    IsImmLoopHeader G D v none ↔ ∀ h : V, h ≠ v → v ∉ naturalLoop G D h :=
  Iff.rfl

/-- Characterization of `IsImmLoopHeader G D v (some h)`. -/
theorem isImmLoopHeader_some_iff {G : Digraph V} {r : V} {D : DFSTree G r} {v h : V} :
    IsImmLoopHeader G D v (some h) ↔
      h ≠ v ∧ v ∈ naturalLoop G D h ∧
        ∀ h' : V, h' ≠ v → v ∈ naturalLoop G D h' → naturalLoop G D h ⊆ naturalLoop G D h' :=
  Iff.rfl

/-- Uniqueness of the immediate strictly enclosing loop header in a reducible flow graph. -/
theorem IsImmLoopHeader.unique {G : Digraph V} {r : V}
    (hG : IsFlowGraph G r) (hred : IsReducible G r) {D : DFSTree G r} {v : V} {h₁? h₂? : Option V}
    (h₁ : IsImmLoopHeader G D v h₁?) (h₂ : IsImmLoopHeader G D v h₂?) :
    h₁? = h₂? := by
  rcases h₁? with _ | g₁ <;> rcases h₂? with _ | g₂
  · rfl
  · exact absurd h₂.2.1 (h₁ g₂ h₂.1)
  · exact absurd h₁.2.1 (h₂ g₁ h₁.1)
  · congr 1
    have hsub12 : naturalLoop G D g₁ ⊆ naturalLoop G D g₂ := h₁.2.2 g₂ h₂.1 h₂.2.1
    have hsub21 : naturalLoop G D g₂ ⊆ naturalLoop G D g₁ := h₂.2.2 g₁ h₁.1 h₁.2.1
    by_contra hne
    have hg1_in2 : g₁ ∈ naturalLoop G D g₂ := hsub12 (mem_naturalLoop_self.mpr h₁.2.1.1)
    have hg2_in1 : g₂ ∈ naturalLoop G D g₁ := hsub21 (mem_naturalLoop_self.mpr h₂.2.1.1)
    exact (naturalLoop_ssubset_of_mem hG hred hne hg1_in2).2 hg2_in1

/-- Existence of an immediate strictly enclosing loop header for every vertex in a finite reducible
flow graph. -/
theorem exists_isImmLoopHeader [Finite V] {G : Digraph V} {r : V}
    (hG : IsFlowGraph G r) (hred : IsReducible G r) (D : DFSTree G r) (v : V) :
    ∃ h? : Option V, IsImmLoopHeader G D v h? := by
  classical
  have := Fintype.ofFinite V
  let S : Finset V := Finset.univ.filter fun h => h ≠ v ∧ v ∈ naturalLoop G D h
  by_cases hne : S.Nonempty
  · obtain ⟨h, hhS, hmax⟩ := S.exists_max_image D.pre hne
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hhS
    refine ⟨some h, hhS.1, hhS.2, fun h' hh' hv' => ?_⟩
    by_cases heq : h = h'
    · subst heq; exact Set.Subset.rfl
    · have hh'S : h' ∈ S := by simp [S, hh', hv']
      have hpre_le : D.pre h' ≤ D.pre h := hmax h' hh'S
      rcases naturalLoop_nested_or_disjoint hG hred D h h' with hsub | hsup | hdisj
      · exact hsub
      · have hh'_in_h : h' ∈ naturalLoop G D h := hsup (mem_naturalLoop_self.mpr hv'.1)
        have hanc := isTreeAncestor_of_mem_naturalLoop hred hh'_in_h
        have ⟨hpre_lt, _⟩ := D.strict_interval_iff.mpr ⟨heq, hanc⟩
        exact absurd hpre_le (Nat.not_le.mpr hpre_lt)
      · exact absurd hv' (Set.disjoint_left.mp hdisj hhS.2)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨none, fun h hne' hv => ?_⟩
    have hhS : h ∈ S := by simp [S, hne', hv]
    rw [hne] at hhS
    simp at hhS

/-- Validity predicate stating that `state : LNFState V` is the canonical Havlak loop nesting
forest of `(G, D)`. -/
def IsValidLNF (G : Digraph V) {r : V} (D : DFSTree G r) (state : LNFState V) : Prop :=
  (∀ v : V, state.loopTypes v = canonicalLoopType G D v) ∧
    ∀ v : V, IsImmLoopHeader G D v (state.loopHeaders v)

/-- Characterization of `IsValidLNF G D state`. -/
theorem isValidLNF_iff {G : Digraph V} {r : V} {D : DFSTree G r} {state : LNFState V} :
    IsValidLNF G D state ↔
      (∀ v : V, state.loopTypes v = canonicalLoopType G D v) ∧
        ∀ v : V, IsImmLoopHeader G D v (state.loopHeaders v) :=
  Iff.rfl

/-- Loop-forest ancestry: `h` is an ancestor of `v` in `state.loopHeaders` (reflexive). -/
def IsLoopAncestor (state : LNFState V) (h v : V) : Prop :=
  Relation.ReflTransGen (fun a b => state.loopHeaders b = some a) h v

/-- Characterization of `IsLoopAncestor state h v`. -/
theorem isLoopAncestor_iff {state : LNFState V} {h v : V} :
    IsLoopAncestor state h v ↔
      Relation.ReflTransGen (fun a b => state.loopHeaders b = some a) h v :=
  Iff.rfl

namespace IsValidLNF

/-- `IsLoopAncestor` is reflexive. -/
theorem isLoopAncestor_refl (state : LNFState V) (u : V) : IsLoopAncestor state u u :=
  .refl

/-- `IsLoopAncestor` is transitive. -/
theorem isLoopAncestor_trans {state : LNFState V} {a b c : V}
    (hab : IsLoopAncestor state a b) (hbc : IsLoopAncestor state b c) :
    IsLoopAncestor state a c :=
  hab.trans hbc

/-- Single `loopHeaders` edge yields `IsLoopAncestor`. -/
theorem isLoopAncestor_of_loopHeader {state : LNFState V} {v h : V}
    (hh : state.loopHeaders v = some h) : IsLoopAncestor state h v :=
  .single hh

variable {G : Digraph V} {r : V} {D : DFSTree G r} {state : LNFState V}

/-- In a valid LNF, `state.loopTypes v` equals `canonicalLoopType G D v`. -/
theorem loopType_eq (hval : IsValidLNF G D state) (v : V) :
    state.loopTypes v = canonicalLoopType G D v :=
  hval.1 v

/-- In a valid LNF, `state.loopHeaders v` satisfies `IsImmLoopHeader`. -/
theorem immLoopHeader (hval : IsValidLNF G D state) (v : V) :
    IsImmLoopHeader G D v (state.loopHeaders v) :=
  hval.2 v

/-- In a valid LNF, `state.loopHeaders v = h?` is equivalent to `IsImmLoopHeader G D v h?`. -/
theorem loopHeaders_eq_iff (hG : IsFlowGraph G r) (hred : IsReducible G r)
    (hval : IsValidLNF G D state) {v : V} {h? : Option V} :
    state.loopHeaders v = h? ↔ IsImmLoopHeader G D v h? :=
  ⟨fun heq => heq ▸ hval.2 v, fun himm => (hval.2 v).unique hG hred himm⟩

/-- Every `state.loopHeaders v = some h` places `v ≠ h` strictly inside `naturalLoop G D h`. -/
theorem mem_naturalLoop_of_loopHeader (hval : IsValidLNF G D state) {v h : V}
    (hh : state.loopHeaders v = some h) : h ≠ v ∧ v ∈ naturalLoop G D h := by
  have himm := hval.2 v
  rw [hh] at himm
  exact ⟨himm.1, himm.2.1⟩

/-- Every `state.loopHeaders v = some h` implies `Dominates G r h v`. -/
theorem dominates_of_loopHeader (hred : IsReducible G r) (hval : IsValidLNF G D state) {v h : V}
    (hh : state.loopHeaders v = some h) : Dominates G r h v :=
  header_dominates_of_mem_naturalLoop hred (hval.mem_naturalLoop_of_loopHeader hh).2

/-- Every `state.loopHeaders v = some h` implies `h ≠ v`, `IsTreeAncestor D.tree h v`, and
`D.pre h < D.pre v`. -/
theorem isTreeAncestor_of_loopHeader (hred : IsReducible G r) (hval : IsValidLNF G D state)
    {v h : V} (hh : state.loopHeaders v = some h) :
    h ≠ v ∧ IsTreeAncestor D.tree h v ∧ D.pre h < D.pre v := by
  obtain ⟨hne, hv⟩ := hval.mem_naturalLoop_of_loopHeader hh
  have hanc := isTreeAncestor_of_mem_naturalLoop hred hv
  exact ⟨hne, hanc, (D.strict_interval_iff.mpr ⟨hne, hanc⟩).1⟩

/-- Loop-header parent links are strictly increasing in `D.pre`, hence acyclic. -/
theorem loopHeaders_acyclic (hred : IsReducible G r) (hval : IsValidLNF G D state) (v : V) :
    ¬ Relation.TransGen (fun a b => state.loopHeaders b = some a) v v := by
  intro hcyc
  have hlt : ∀ {a b : V},
      Relation.TransGen (fun x y => state.loopHeaders y = some x) a b → D.pre a < D.pre b := by
    intro a b hab
    induction hab with
    | single hstep => exact (hval.isTreeAncestor_of_loopHeader hred hstep).2.2
    | tail _ hstep ih => exact lt_trans ih (hval.isTreeAncestor_of_loopHeader hred hstep).2.2
  exact Nat.lt_irrefl (D.pre v) (hlt hcyc)

/-- Every `IsLoopAncestor state h v` implies `Dominates G r h v`. -/
theorem dominates_of_isLoopAncestor (hred : IsReducible G r) (hval : IsValidLNF G D state)
    {h v : V} (hanc : IsLoopAncestor state h v) : Dominates G r h v := by
  induction hanc with
  | refl => exact dominates_refl G r h
  | tail _ hstep ih => exact dominates_trans ih (hval.dominates_of_loopHeader hred hstep)

/-- If `h` has a proper back edge and `IsLoopAncestor state h v`, then `v ∈ naturalLoop G D h`. -/
theorem mem_naturalLoop_of_isLoopAncestor (hG : IsFlowGraph G r) (hred : IsReducible G r)
    (hval : IsValidLNF G D state) {h v : V} (hback : HasBackEdge G D h)
    (hanc : IsLoopAncestor state h v) : v ∈ naturalLoop G D h := by
  induction hanc with
  | refl => exact mem_naturalLoop_self.mpr hback
  | @tail b c _ hstep ih =>
    have hcb : b ≠ c ∧ c ∈ naturalLoop G D b := hval.mem_naturalLoop_of_loopHeader hstep
    by_cases hbh : b = h
    · exact hbh ▸ hcb.2
    · rcases naturalLoop_nested_or_disjoint hG hred D b h with hsub | hsup | hdisj
      · exact hsub hcb.2
      · have hh_in_b : h ∈ naturalLoop G D b := hsup (mem_naturalLoop_self.mpr hback)
        exact absurd ih (naturalLoop_ssubset_of_mem hG hred (Ne.symm hbh) hh_in_b).2
      · exact absurd ih (Set.disjoint_left.mp hdisj (mem_naturalLoop_self.mpr hcb.2.1))

private theorem isLoopAncestor_of_mem_naturalLoop_aux
    (hred : IsReducible G r) (hval : IsValidLNF G D state) :
    ∀ (n : ℕ) {h v : V}, D.pre v - D.pre h ≤ n → v ∈ naturalLoop G D h →
      IsLoopAncestor state h v := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro h v hle hv
    by_cases heq : v = h
    · exact heq ▸ .refl
    · have himm := hval.2 v
      cases hg : state.loopHeaders v with
      | none =>
        rw [hg] at himm
        exact absurd hv (himm h (Ne.symm heq))
      | some g =>
        rw [hg] at himm
        have hgv_lt : D.pre g < D.pre v := (hval.isTreeAncestor_of_loopHeader hred hg).2.2
        have hsub : naturalLoop G D g ⊆ naturalLoop G D h := himm.2.2 h (Ne.symm heq) hv
        have hg_mem : g ∈ naturalLoop G D h := hsub (mem_naturalLoop_self.mpr himm.2.1.1)
        have hhg_anc := isTreeAncestor_of_mem_naturalLoop hred hg_mem
        have hhg_pre : D.pre h ≤ D.pre g := (D.interval_subset_iff.mpr hhg_anc).1
        have hlt_diff : D.pre g - D.pre h < n := by omega
        have hanc_hg := ih (D.pre g - D.pre h) hlt_diff le_rfl hg_mem
        exact Relation.ReflTransGen.tail hanc_hg hg

/-- In a valid LNF, a vertex belongs to `naturalLoop G D h` if and only if `h` is a loop-forest
ancestor of `v` (provided `h` has a proper back edge). -/
theorem mem_naturalLoop_iff_isLoopAncestor (hG : IsFlowGraph G r) (hred : IsReducible G r)
    (hval : IsValidLNF G D state) {h v : V} (hback : HasBackEdge G D h) :
    v ∈ naturalLoop G D h ↔ IsLoopAncestor state h v :=
  ⟨isLoopAncestor_of_mem_naturalLoop_aux hred hval _ le_rfl,
    hval.mem_naturalLoop_of_isLoopAncestor hG hred hback⟩

/-- **Header Dominance / Loop Ancestry Correspondence (dominated region)**: for any reducible
loop header `h` and any vertex `v`, `h` is a loop-forest ancestor of `v` if and only if `h`
dominates `v` and `v` can reach `h` without leaving the region dominated by `h`. -/
theorem isLoopAncestor_iff_dominates_and_domRegion_reachable (hG : IsFlowGraph G r)
    (hred : IsReducible G r) (hval : IsValidLNF G D state) {h v : V} (hback : HasBackEdge G D h) :
    IsLoopAncestor state h v ↔
      Dominates G r h v ∧
        Relation.ReflTransGen (fun a b => G.Adj a b ∧ Dominates G r h a ∧
          Dominates G r h b) v h := by
  constructor
  · intro hanc
    refine ⟨hval.dominates_of_isLoopAncestor hred hanc, ?_⟩
    have hv : v ∈ naturalLoop G D h :=
      (hval.mem_naturalLoop_iff_isLoopAncestor hG hred hback).mpr hanc
    obtain ⟨_, ⟨l, hl, hl_mem⟩⟩ := naturalLoop_strongly_connected hred hv
    have hreach_neg :
        Relation.ReflTransGen
          (fun a b => G.Adj a b ∧ a ∉ {z | ¬ Dominates G r h z} ∧ b ∉ {z | ¬ Dominates G r h z})
          v h :=
      hl.avoid_set_reflTransGen (S := {z | ¬ Dominates G r h z}) fun z hz hnz =>
        hnz (header_dominates_of_mem_naturalLoop hred (hl_mem z hz))
    exact Relation.ReflTransGen.mono
      (fun _ _ hab => ⟨hab.1, not_not.mp hab.2.1, not_not.mp hab.2.2⟩) _ _ hreach_neg
  · rintro ⟨_, hreach⟩
    rw [← hval.mem_naturalLoop_iff_isLoopAncestor hG hred hback]
    by_cases hvh : v = h
    · rw [hvh]; exact mem_naturalLoop_self.mpr hback
    · let H : Digraph V :=
        { Adj := fun a b => G.Adj a b ∧ Dominates G r h a ∧ Dominates G r h b }
      obtain ⟨l, hl⟩ := exists_isWalk_of_reflTransGen (G := H) hreach
      have hex : ∃ x ∈ l, x ∈ ({h} : Set V) := ⟨h, hl.getLast_mem, Set.mem_singleton h⟩
      obtain ⟨m, l₁, _, hm, hl₁, _, hsub1, _, hdrop, _, _⟩ := hl.split_first_set hex
      have hmm : m = h := Set.mem_singleton_iff.mp hm
      subst hmm
      have hlen : 2 ≤ l₁.length := by
        rcases l₁ with _ | ⟨a, _ | ⟨b, bs⟩⟩
        · exact absurd rfl hl₁.ne_nil
        · exfalso
          have hav : a = v := Option.some.inj hl₁.head?
          have ham : a = m := Option.some.inj hl₁.getLast?
          exact hvh (hav.symm.trans ham)
        · simp
      obtain ⟨p, hp_walk, hpm, hdl_sub⟩ := hl₁.dropLast_snoc hlen
      have hp_ne : p ≠ m := fun heq => hdrop p hp_walk.getLast_mem (Set.mem_singleton_iff.mpr heq)
      have hp_in_l : p ∈ l := hsub1 p (hdl_sub p hp_walk.getLast_mem)
      have hp_dom : Dominates G r m p := by
        rcases l with _ | ⟨x, _ | ⟨y, ys⟩⟩
        · exact absurd rfl hl.ne_nil
        · exfalso
          have hxv : x = v := Option.some.inj hl.head?
          have hxm : x = m := Option.some.inj hl.getLast?
          exact hvh (hxv.symm.trans hxm)
        · clear hpm hp_ne hlen hdrop hsub1 hl₁ hm hex hreach
          have hmem_dom : ∀ {m' : List V}, m'.IsChain H.Adj → 2 ≤ m'.length → ∀ z ∈ m',
              Dominates G r m z := by
            intro m' hm' hlen' z hz
            induction m' with
            | nil => simp at hz
            | cons a rest ih =>
              cases rest with
              | nil => simp at hlen'
              | cons b bs =>
                have hab := (List.isChain_cons_cons.mp hm').1
                rcases List.mem_cons.mp hz with rfl | hz'
                · exact hab.2.1
                · cases bs with
                  | nil =>
                    have hzb : z = b := by simpa using hz'
                    exact hzb ▸ hab.2.2
                  | cons c cs => exact ih (List.isChain_cons_cons.mp hm').2 (by simp) hz'
          exact hmem_dom hl.isChain (by simp) p hp_in_l
      have hvp_avoid : Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ≠ m ∧ b ≠ m) v p :=
        (hp_walk.mono (show H ≤ G from fun _ _ e => e.1)).avoid_set_reflTransGen (S := {m})
          fun z hz hzm => hdrop z hz hzm
      have hp_mem : p ∈ naturalLoop G D m :=
        mem_naturalLoop_of_backEdge hp_ne hpm.1 (dominates_implies_isTreeAncestor D hp_dom)
      exact mem_naturalLoop_of_reflTransGen hvp_avoid hp_mem

/-- On any digraph and DFS tree, the `D.pre`-minimal vertex `g` on a nontrivial closed walk `l`
has a proper back edge inside `l`, and every vertex of `l` belongs to `naturalLoop G D g`. -/
theorem mem_naturalLoop_of_cycle {G : Digraph V} {r : V} (D : DFSTree G r) {v w : V}
    {l : List V} (hl : IsWalk G v v l) (hw : w ∈ l) (hnev : ∃ x ∈ l, x ≠ w) :
    ∃ g ∈ l, HasBackEdge G D g ∧ ∀ z ∈ l, z ∈ naturalLoop G D g := by
  classical
  let S : Finset V := l.toFinset
  have hS_ne : S.Nonempty := ⟨v, List.mem_toFinset.mpr hl.head_mem⟩
  obtain ⟨g, hgS, hg_min⟩ := S.exists_min_image D.pre hS_ne
  have hg : g ∈ l := List.mem_toFinset.mp hgS
  obtain ⟨lgv, lvg, hlgv, hlvg, hsub_lgv, hsub_lvg, _, _⟩ := hl.split_first hg
  have hmem_ne : ∀ y ∈ l, y ≠ g → HasBackEdge G D g ∧ y ∈ naturalLoop G D g := by
    intro y hy hyg
    obtain ⟨ly1, ly2, hly1, hly2, hsub_y1, hsub_y2, _, _⟩ := hl.split_first hy
    let lgy := lvg ++ ly1.tail
    have hlgy : IsWalk G g y lgy := hlvg.append hly1
    have hlgy_sub : ∀ q ∈ lgy, q ∈ l := by
      intro q hq
      rw [IsWalk.mem_append_iff hly1.ne_nil (hlvg.getLast?.trans hly1.head?.symm)] at hq
      exact hq.elim (hsub_lvg q) (hsub_y1 q)
    let lyg := ly2 ++ lgv.tail
    have hlyg : IsWalk G y g lyg := hly2.append hlgv
    have hlyg_sub : ∀ q ∈ lyg, q ∈ l := by
      intro q hq
      rw [IsWalk.mem_append_iff hlgv.ne_nil (hly2.getLast?.trans hlgv.head?.symm)] at hq
      exact hq.elim (hsub_y2 q) (hsub_lgv q)
    have hex : ∃ q ∈ lyg, q ∈ ({g} : Set V) := ⟨g, hlyg.getLast_mem, Set.mem_singleton g⟩
    obtain ⟨m, lp, _, hm, hlp, _, hsub_lp, _, hdrop, _, _⟩ := hlyg.split_first_set hex
    have hmm : m = g := Set.mem_singleton_iff.mp hm
    subst hmm
    have hlen : 2 ≤ lp.length := by
      rcases lp with _ | ⟨a, _ | ⟨b, bs⟩⟩
      · exact absurd rfl hlp.ne_nil
      · exfalso
        have hay : a = y := Option.some.inj hlp.head?
        have ham : a = m := Option.some.inj hlp.getLast?
        exact hyg (hay.symm.trans ham)
      · simp
    obtain ⟨u, hu_walk, hug, hdl_sub⟩ := hlp.dropLast_snoc hlen
    have hug_ne : u ≠ m := fun heq => hdrop u hu_walk.getLast_mem (Set.mem_singleton_iff.mpr heq)
    have hlgu : IsWalk G m u (lgy ++ lp.dropLast.tail) := hlgy.append hu_walk
    have hlgu_sub : ∀ q ∈ lgy ++ lp.dropLast.tail, q ∈ l := by
      intro q hq
      rw [IsWalk.mem_append_iff hu_walk.ne_nil (hlgy.getLast?.trans hu_walk.head?.symm)] at hq
      rcases hq with hq | hq
      · exact hlgy_sub q hq
      · exact hlyg_sub q (hsub_lp q (hdl_sub q hq))
    have hm_le_u : D.pre m ≤ D.pre u :=
      hg_min u (List.mem_toFinset.mpr (hlgu_sub u hlgu.getLast_mem))
    have hanc_mu : IsTreeAncestor D.tree m u := by
      by_contra hnot
      have hum : ¬ IsTreeAncestor D.tree u m := fun h => by
        have hpre := (D.interval_subset_iff.mpr h).1
        exact hug_ne (D.pre_inj (le_antisymm hpre hm_le_u))
      obtain hlt | hlt := D.interval_disjoint_iff.mpr ⟨hnot, hum⟩
      · obtain ⟨c, hc_mem, hcm, hcu⟩ := D.exists_common_ancestor_on_walk hlgu hlt
        have hcm_ne : c ≠ m := fun heq => hnot (heq ▸ hcu)
        have hc_pre : D.pre c < D.pre m := (D.strict_interval_iff.mpr ⟨hcm_ne, hcm⟩).1
        exact absurd (hg_min c (List.mem_toFinset.mpr (hlgu_sub c hc_mem))) (Nat.not_le.mpr hc_pre)
      · have := D.pre_lt_post u
        omega
    have hyu_avoid : Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ≠ m ∧ b ≠ m) y u :=
      hu_walk.avoid_set_reflTransGen (S := {m}) fun z hz hzm => hdrop z hz hzm
    exact ⟨⟨u, hug_ne, hug, hanc_mu⟩,
      mem_naturalLoop_of_reflTransGen hyu_avoid (mem_naturalLoop_of_backEdge hug_ne hug hanc_mu)⟩
  obtain ⟨x, hx, hxw⟩ := hnev
  have hback_g : HasBackEdge G D g := by
    by_cases hwg : w = g
    · exact (hmem_ne x hx (hwg ▸ hxw)).1
    · exact (hmem_ne w hw hwg).1
  refine ⟨g, hg, hback_g, fun z hz => ?_⟩
  by_cases hzg : z = g
  · rw [hzg]; exact mem_naturalLoop_self.mpr hback_g
  · exact (hmem_ne z hz hzg).2

/-- **Top-level Header Dominance / Loop Ancestry Correspondence**: if `h` is a top-level
reducible loop header (`state.loopHeaders h = none`) and `v` can reach `h` in `G`, then `h`
dominates `v` if and only if `h` is a loop-forest ancestor of `v`. -/
theorem isLoopAncestor_iff_dominates_of_topLevel (hG : IsFlowGraph G r)
    (hred : IsReducible G r) (hval : IsValidLNF G D state) {h v : V}
    (hback : HasBackEdge G D h) (htop : state.loopHeaders h = none)
    (hreach : Relation.ReflTransGen G.Adj v h) :
    Dominates G r h v ↔ IsLoopAncestor state h v := by
  refine ⟨fun hdom => ?_, hval.dominates_of_isLoopAncestor hred⟩
  by_cases hvh : v = h
  · exact hvh ▸ .refl
  · rw [← hval.mem_naturalLoop_iff_isLoopAncestor hG hred hback]
    obtain ⟨lhv, hlhv⟩ := exists_isWalk_of_isTreeAncestor (dominates_implies_isTreeAncestor D hdom)
    obtain ⟨lvh, hlvh⟩ := exists_isWalk_of_reflTransGen hreach
    let hlhvG := IsWalk.mono D.le hlhv
    let lc := lhv ++ lvh.tail
    have hlc : IsWalk G h h lc := hlhvG.append hlvh
    have hv_lc : v ∈ lc := by
      rw [IsWalk.mem_append_iff hlvh.ne_nil (hlhvG.getLast?.trans hlvh.head?.symm)]
      exact .inl hlhvG.getLast_mem
    obtain ⟨g, _, _, hmem_g⟩ :=
      mem_naturalLoop_of_cycle D hlc hv_lc ⟨h, hlc.head_mem, fun heq => hvh heq.symm⟩
    have hh_mem_g : h ∈ naturalLoop G D g := hmem_g h hlc.head_mem
    have hvg : g = h := by
      by_contra hgh
      have himm := hval.2 h
      rw [htop] at himm
      exact himm g hgh hh_mem_g
    exact hvg ▸ hmem_g v hv_lc

/-- Uniqueness of valid `LNFState`s for a reducible flow graph. -/
theorem ext (hG : IsFlowGraph G r) (hred : IsReducible G r) {s₁ s₂ : LNFState V}
    (h₁ : IsValidLNF G D s₁) (h₂ : IsValidLNF G D s₂) : s₁ = s₂ := by
  refine LNFState.ext (funext fun v => ?_) (funext fun v => ?_)
  · exact (h₁.1 v).trans (h₂.1 v).symm
  · exact (h₁.2 v).unique hG hred (h₂.2 v)

/-- On a reducible flow graph, `IsValidLNF` is independent of the choice of DFS spanning tree. -/
theorem of_dfsTree (hred : IsReducible G r) {D₁ D₂ : DFSTree G r}
    (hval : IsValidLNF G D₁ state) : IsValidLNF G D₂ state := by
  refine ⟨fun v => (hval.1 v).trans (hred.canonicalLoopType_eq_of_dfsTree D₁ D₂ v), fun v => ?_⟩
  have hv := hval.2 v
  cases h : state.loopHeaders v with
  | none =>
    rw [h] at hv
    intro g hgv
    simpa [hred.naturalLoop_eq_of_dfsTree D₁ D₂ g] using hv g hgv
  | some g =>
    rw [h] at hv
    refine ⟨hv.1, ?_, fun h' hh' hv' => ?_⟩
    · simpa [hred.naturalLoop_eq_of_dfsTree D₁ D₂ g] using hv.2.1
    · rw [← hred.naturalLoop_eq_of_dfsTree D₁ D₂ g, ← hred.naturalLoop_eq_of_dfsTree D₁ D₂ h']
      exact hv.2.2 h' hh' ((hred.naturalLoop_eq_of_dfsTree D₁ D₂ h').symm ▸ hv')

end IsValidLNF

/-- Existence of a canonical valid `LNFState` on every finite reducible flow graph. -/
theorem exists_validLNF [Finite V] {G : Digraph V} {r : V}
    (hG : IsFlowGraph G r) (hred : IsReducible G r) (D : DFSTree G r) :
    ∃ state : LNFState V, IsValidLNF G D state := by
  classical
  refine ⟨⟨fun v => canonicalLoopType G D v,
    fun v => Classical.choose (exists_isImmLoopHeader hG hred D v)⟩, fun _ => rfl, fun v => ?_⟩
  exact Classical.choose_spec (exists_isImmLoopHeader hG hred D v)

/-- Reaching a non-ancestor `x` of `h` backward in `G \ {h}` from a proper back-edge source `z`
of `h` witnesses irreducibility of `(G, r)`. -/
theorem not_isReducible_of_non_ancestor_in_loop {G : Digraph V} {r : V} (D : DFSTree G r)
    {h x z : V} (hzh_ne : z ≠ h) (hzh : G.Adj z h) (hanc : IsTreeAncestor D.tree h z)
    (hxz : Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ≠ h ∧ b ≠ h) x z)
    (hnot : ¬ IsTreeAncestor D.tree h x) :
    ¬ IsReducible G r := by
  intro hred
  have hx : x ∈ naturalLoop G D h :=
    mem_naturalLoop_of_reflTransGen hxz (mem_naturalLoop_of_backEdge hzh_ne hzh hanc)
  exact hnot (isTreeAncestor_of_mem_naturalLoop hred hx)

/-- **Irreducibility by Side Entry**: adding an edge `(x, y)` into an existing reducible loop
body `naturalLoop G₀ D₀ h \ {h}` from a non-ancestor `x` of `h` produces an irreducible graph,
even if `(x, y)` restructures the DFS spanning tree. -/
theorem not_isReducible_of_entry_edge [Finite V] {G₀ G : Digraph V} {r : V}
    (hsub : G₀ ≤ G) (hG₀ : IsFlowGraph G₀ r) (hred₀ : IsReducible G₀ r)
    (D₀ : DFSTree G₀ r) {h x y : V}
    (hy : y ∈ naturalLoop G₀ D₀ h) (hy_ne : y ≠ h)
    (hxy : G.Adj x y) (hnot : ¬ IsTreeAncestor D₀.tree h x) :
    ¬ IsReducible G r := by
  intro hred
  have hG : IsFlowGraph G r :=
    isFlowGraph_iff.mpr fun v => Relation.ReflTransGen.mono hsub _ _ (hG₀.reachable v)
  obtain ⟨D⟩ := hG.exists_dfsTree
  obtain ⟨_, hyeq | ⟨z, hzh_ne, hzh, hanc, hyz⟩⟩ := hy
  · exact absurd hyeq hy_ne
  · have hxh : x ≠ h := fun heq => hnot (heq ▸ isTreeAncestor_refl D₀.tree h)
    have hhr : h ≠ r := fun heq =>
      hnot (heq ▸ isTreeAncestor_root_of_isOutArborescence D₀.arborescence x)
    have hndom0 : ¬ Dominates G₀ r h x := fun hd => hnot (dominates_implies_isTreeAncestor D₀ hd)
    have havoid0 : ¬ (h = r ∨ h = x ∨
        ¬ Relation.ReflTransGen (fun a b => G₀.Adj a b ∧ a ≠ h ∧ b ≠ h) r x) :=
      fun h' => hndom0 (dominates_iff_avoiding.mpr h')
    rw [not_or, not_or, not_not] at havoid0
    obtain ⟨_, _, hrx0⟩ := havoid0
    have hrx : Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ≠ h ∧ b ≠ h) r x :=
      Relation.ReflTransGen.mono (fun _ _ e => ⟨hsub e.1, e.2⟩) _ _ hrx0
    have hyzG : Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ≠ h ∧ b ≠ h) y z :=
      Relation.ReflTransGen.mono (fun _ _ e => ⟨hsub e.1, e.2⟩) _ _ hyz
    have hrz : Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ≠ h ∧ b ≠ h) r z :=
      (hrx.tail ⟨hxy, hxh, hy_ne⟩).trans hyzG
    have hndom_z : ¬ Dominates G r h z := by
      intro hdz
      obtain h1 | h2 | hna := dominates_iff_avoiding.mp hdz
      · exact hhr h1
      · exact hzh_ne h2.symm
      · exact hna hrz
    have hnanc_z : ¬ IsTreeAncestor D.tree h z := fun hanc_z =>
      hndom_z ((hred.isTreeAncestor_iff_dominates_of_adj D (hsub hzh)).mp hanc_z)
    have hpost_lt : D.post h < D.post z := D.post_lt_of_non_back_adj (hsub hzh) hnanc_z
    obtain ⟨l₁, hl₁⟩ := exists_isWalk_of_isTreeAncestor (isTreeAncestor_of_mem_naturalLoop hred₀
      ⟨⟨z, hzh_ne, hzh, hanc⟩, .inr ⟨z, hzh_ne, hzh, hanc, hyz⟩⟩)
    let H₀ : Digraph V := { Adj := fun a b => G₀.Adj a b ∧ a ≠ h ∧ b ≠ h }
    obtain ⟨l₂, hl₂⟩ := exists_isWalk_of_reflTransGen (G := H₀) hyz
    let l := l₁ ++ l₂.tail
    have hl₁G : IsWalk G h y l₁ := hl₁.mono (D₀.le.trans hsub)
    have hl₂G : IsWalk G y z l₂ := hl₂.mono (show H₀ ≤ G from fun _ _ e => hsub e.1)
    have hl : IsWalk G h z l := hl₁G.append hl₂G
    have hl_mem : ∀ w ∈ l, w ∈ naturalLoop G₀ D₀ h := by
      intro w hw
      rw [IsWalk.mem_append_iff hl₂G.ne_nil (hl₁G.getLast?.trans hl₂G.head?.symm)] at hw
      rcases hw with hw1 | hw2
      · obtain ⟨la, lb, hla, hlb, _, _, _, _⟩ := hl₁.split_first hw1
        exact naturalLoop_tree_subset
          ⟨⟨z, hzh_ne, hzh, hanc⟩, .inr ⟨z, hzh_ne, hzh, hanc, hyz⟩⟩
          hla.isTreeAncestor hlb.isTreeAncestor
      · obtain ⟨_, lb, _, hlb, _, _, _, _⟩ := hl₂.split_first hw2
        exact ⟨⟨z, hzh_ne, hzh, hanc⟩, .inr ⟨z, hzh_ne, hzh, hanc, hlb.reflTransGen⟩⟩
    obtain ⟨a, ha_mem, hah, ha_ne, _⟩ := D.exists_ancestor_on_walk_of_post_lt hl hpost_lt
    have ha_anc0 : IsTreeAncestor D₀.tree h a :=
      isTreeAncestor_of_mem_naturalLoop hred₀ (hl_mem a ha_mem)
    have hha_nondom :
        Relation.TransGen (fun c d => G.Adj c d ∧ ¬ Dominates G r d c) h a :=
      ha_anc0.transGen_mono
        (fun e => ⟨hsub (D₀.le e), fun hd => tree_adj_not_dominates D₀ e (dominates_mono hsub hd)⟩)
        ha_ne.symm
    have hah_nondom :
        Relation.TransGen (fun c d => G.Adj c d ∧ ¬ Dominates G r d c) a h :=
      hah.transGen_mono (fun e => ⟨D.le e, tree_adj_not_dominates D e⟩) ha_ne
    exact isReducible_iff.mp hred h (hha_nondom.trans hah_nondom)

end LoopNestingForest

end Papers.arxiv_2604_13664
