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

public import CslibFrontier.Foundations.Combinatorics.Digraph.Branching
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2604_13664.FlowGraph

import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith

/-!
# Directed Depth-First Search Spanning Trees and Edge Classification

This module develops directed depth-first search (DFS) spanning out-arborescences on
`Digraph V`, preorder/postorder interval timestamps, nearest common ancestors, the DFS
path-ancestor theorem, edge classification, and existence of DFS trees on every finite flow graph.

## Main definitions

* `Papers.arxiv_2604_13664.IsTreeAncestor`: reflexive ancestor relation along a directed tree `T`.
* `Papers.arxiv_2604_13664.DFSTree`: directed DFS spanning out-arborescence rooted at `r` with
  Euler-tour preorder/postorder timestamps `(pre, post)` and no forward-cross edges.
* `Papers.arxiv_2604_13664.EdgeKind`, `Papers.arxiv_2604_13664.DFSTree.classifyEdge`: six-way
  edge taxonomy (`tree`, `forward`, `selfLoop`, `back`, `forwardCross`, `backCross`).
* `Papers.arxiv_2604_13664.DFSTree.IsNCA`, `Papers.arxiv_2604_13664.DFSTree.nca`: nearest
  common ancestors in a DFS spanning tree.

## Main results

* `Papers.arxiv_2604_13664.isTreeAncestor_antisymm`,
  `Papers.arxiv_2604_13664.isTreeAncestor_total`: tree ancestry order properties in an
  out-arborescence.
* `Papers.arxiv_2604_13664.DFSTree.acyclic_nonBackEdges`: the non-back edges of a DFS tree form
  a DAG.
* `Papers.arxiv_2604_13664.DFSTree.isForwardEdge_iff_interval`,
  `Papers.arxiv_2604_13664.DFSTree.isBackEdge_iff_interval`,
  `Papers.arxiv_2604_13664.DFSTree.isForwardCross_iff_interval`,
  `Papers.arxiv_2604_13664.DFSTree.isBackCross_iff_interval`: interval characterizations of DFS
  edges.
* `Papers.arxiv_2604_13664.DFSTree.exists_nca`,
  `Papers.arxiv_2604_13664.DFSTree.exists_common_ancestor_on_walk`: NCA existence and the DFS
  path-ancestor theorem.
* `Papers.arxiv_2604_13664.IsFlowGraph.exists_dfsTree`: every finite flow graph admits a DFS
  spanning tree.

## References

* T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to Algorithms*, 3rd ed.,
  MIT Press, 2009, Section 22.3, `ISBN 978-0-262-03384-8`.
* R. E. Tarjan, *Depth-first search and linear graph algorithms*, SIAM Journal on Computing 1(2),
  1972, pp. 146–160, `doi:10.1137/0201010`.
-/

public section

namespace Papers.arxiv_2604_13664

section DFSTrees

variable {V : Type*}

/-- Ancestor relation in a directed tree `T`: `u` is an ancestor of `v` when `v` is reachable
from `u` along `T`-edges (reflexive). -/
def IsTreeAncestor (T : Digraph V) (u v : V) : Prop :=
  Relation.ReflTransGen T.Adj u v

/-- Equivalence between `IsTreeAncestor` and reflexive-transitive reachability in `T`. -/
theorem isTreeAncestor_iff {T : Digraph V} {u v : V} :
    IsTreeAncestor T u v ↔ Relation.ReflTransGen T.Adj u v :=
  Iff.rfl

/-- Tree ancestry is reflexive. -/
theorem isTreeAncestor_refl (T : Digraph V) (u : V) : IsTreeAncestor T u u :=
  .refl

/-- Every vertex in an out-arborescence rooted at `r` has `r` as a tree ancestor. -/
theorem isTreeAncestor_root_of_isOutArborescence {T : Digraph V} {r : V}
    (hT : T.IsOutArborescence r) (v : V) : IsTreeAncestor T r v :=
  (Digraph.isOutArborescence_iff.mp hT).2.2 v

/-- Tree ancestry can be decomposed into a directed walk in `T`. -/
theorem exists_isWalk_of_isTreeAncestor {T : Digraph V} {u v : V}
    (h : IsTreeAncestor T u v) : ∃ l, IsWalk T u v l :=
  exists_isWalk_of_reflTransGen h

/-- A directed walk in `T` yields `IsTreeAncestor`. -/
theorem IsWalk.isTreeAncestor {T : Digraph V} {u v : V} {l : List V}
    (h : IsWalk T u v l) : IsTreeAncestor T u v :=
  h.reflTransGen

/-- Lifting a strict tree ancestry path to a transitive relation `R` preserved by tree edges. -/
theorem IsTreeAncestor.transGen_mono {T : Digraph V} {R : V → V → Prop}
    (hstep : ∀ {a b : V}, T.Adj a b → R a b) {u v : V}
    (hanc : IsTreeAncestor T u v) (hne : u ≠ v) : Relation.TransGen R u v := by
  rcases Relation.ReflTransGen.cases_head hanc with rfl | ⟨w, huw, hwv⟩
  · exact absurd rfl hne
  · exact Relation.TransGen.head' (hstep huw)
      (Relation.ReflTransGen.mono (fun _ _ e => hstep e) _ _ hwv)

/-- Lifting tree ancestry to a reflexive-transitive relation `R` preserved by tree edges. -/
theorem IsTreeAncestor.reflTransGen_mono {T : Digraph V} {R : V → V → Prop}
    (hstep : ∀ {a b : V}, T.Adj a b → R a b) {u v : V}
    (hanc : IsTreeAncestor T u v) : Relation.ReflTransGen R u v :=
  Relation.ReflTransGen.mono (fun _ _ e => hstep e) _ _ hanc

/-- Tree ancestry is transitive. -/
theorem isTreeAncestor_trans {T : Digraph V} {u v w : V}
    (huv : IsTreeAncestor T u v) (hvw : IsTreeAncestor T v w) : IsTreeAncestor T u w :=
  huv.trans hvw

/-- A single tree edge witnesses tree ancestry. -/
theorem isTreeAncestor_of_adj {T : Digraph V} {u v : V} (h : T.Adj u v) :
    IsTreeAncestor T u v :=
  Relation.ReflTransGen.single h

/-- Tree ancestry in a spanning out-arborescence is antisymmetric. -/
theorem isTreeAncestor_antisymm {T : Digraph V} {r : V} (hT : T.IsOutArborescence r)
    {u v : V} (huv : IsTreeAncestor T u v) (hvu : IsTreeAncestor T v u) : u = v := by
  by_contra hne
  have hB := Digraph.IsBranching.of_isOutArborescence hT
  rcases Relation.ReflTransGen.cases_head huv with rfl | ⟨w, huw, hwv⟩
  · exact hne rfl
  · exact hB.acyclic (Relation.TransGen.head' huw (hwv.trans hvu))

private theorem isTreeAncestor_total_walks {T : Digraph V} {r : V} (hT : T.IsOutArborescence r) :
    ∀ (n : ℕ) {a b v : V} {la lb : List V},
      la.length + lb.length ≤ n → IsWalk T a v la → IsWalk T b v lb →
        IsTreeAncestor T a b ∨ IsTreeAncestor T b a := by
  intro n
  induction n with
  | zero =>
    intro a b v la lb hlen hla _
    have : la = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact absurd this hla.ne_nil
  | succ n ih =>
    intro a b v la lb hlen hla hlb
    have hB := Digraph.IsBranching.of_isOutArborescence hT
    by_cases h1 : la.length ≤ 1
    · rcases la with _ | ⟨x, _ | ⟨y, ys⟩⟩
      · exact absurd rfl hla.ne_nil
      · have hxa : x = a := Option.some.inj hla.head?
        have hxv : x = v := Option.some.inj hla.getLast?
        rw [← hxa, hxv]
        exact .inr hlb.reflTransGen
      · simp at h1
    · by_cases h2 : lb.length ≤ 1
      · rcases lb with _ | ⟨x, _ | ⟨y, ys⟩⟩
        · exact absurd rfl hlb.ne_nil
        · have hxb : x = b := Option.some.inj hlb.head?
          have hxv : x = v := Option.some.inj hlb.getLast?
          rw [← hxb, hxv]
          exact .inl hla.reflTransGen
        · simp at h2
      · obtain ⟨pa, hpa_walk, hpav, _⟩ := hla.dropLast_snoc (by omega)
        obtain ⟨pb, hpb_walk, hpbv, _⟩ := hlb.dropLast_snoc (by omega)
        have hpeq : pa = pb := hB.in_unique hpav hpbv
        subst hpeq
        have hlen_lt : la.dropLast.length + lb.dropLast.length ≤ n := by
          have ha_pos : 0 < la.length := List.length_pos_of_ne_nil hla.ne_nil
          have hb_pos : 0 < lb.length := List.length_pos_of_ne_nil hlb.ne_nil
          simp only [List.length_dropLast]
          omega
        exact ih hlen_lt hpa_walk hpb_walk

/-- Ancestors of a common vertex in an out-arborescence are comparable. -/
theorem isTreeAncestor_total {T : Digraph V} {r : V} (hT : T.IsOutArborescence r)
    {a b v : V} (ha : IsTreeAncestor T a v) (hb : IsTreeAncestor T b v) :
    IsTreeAncestor T a b ∨ IsTreeAncestor T b a := by
  obtain ⟨la, hla⟩ := exists_isWalk_of_reflTransGen ha
  obtain ⟨lb, hlb⟩ := exists_isWalk_of_reflTransGen hb
  exact isTreeAncestor_total_walks hT (la.length + lb.length) le_rfl hla hlb

/-- If `a` is an ancestor of `v` and `p → v` is an arborescence arc, then `a = v` or `a` is an
ancestor of `p`. -/
theorem isTreeAncestor_adj_split {T : Digraph V} {r : V} (hT : T.IsOutArborescence r)
    {a p v : V} (hav : IsTreeAncestor T a v) (hpv : T.Adj p v) :
    a = v ∨ IsTreeAncestor T a p := by
  rcases Relation.ReflTransGen.cases_tail hav with rfl | ⟨q, haq, hqv⟩
  · exact .inl rfl
  · have hB := Digraph.IsBranching.of_isOutArborescence hT
    exact .inr (hB.in_unique hqv hpv ▸ haq)

private theorem mem_isWalk_of_isOutArborescence_aux {T : Digraph V} {r : V}
    (hT : T.IsOutArborescence r) :
    ∀ (n : ℕ) {a w v : V} {l : List V}, l.length ≤ n → IsWalk T a v l →
      IsTreeAncestor T a w → IsTreeAncestor T w v → w ∈ l := by
  intro n
  induction n with
  | zero =>
    intro a w v l hlen hl _ _
    exact absurd (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)) hl.ne_nil
  | succ n ih =>
    intro a w v l hlen hl haw hwv
    by_cases hwv_eq : w = v
    · exact hwv_eq ▸ hl.getLast_mem
    · have hlen2 : 2 ≤ l.length := by
        rcases l with _ | ⟨x, _ | ⟨y, ys⟩⟩
        · exact absurd rfl hl.ne_nil
        · exfalso
          have hxa : x = a := Option.some.inj hl.head?
          have hxv : x = v := Option.some.inj hl.getLast?
          have hav : a = v := hxa.symm.trans hxv
          rw [hav] at haw
          exact hwv_eq (isTreeAncestor_antisymm hT hwv haw)
        · simp
      obtain ⟨p, hp_walk, hpv, hsub⟩ := hl.dropLast_snoc hlen2
      rcases isTreeAncestor_adj_split hT hwv hpv with rfl | hwp
      · exact absurd rfl hwv_eq
      · have hdl_len : l.dropLast.length ≤ n := by
          simp only [List.length_dropLast]
          omega
        exact hsub w (ih hdl_len hp_walk haw hwp)

/-- Any intermediate ancestor between `a` and `v` lies on every `T`-walk from `a` to `v`. -/
theorem IsTreeAncestor.mem_isWalk_of_isOutArborescence {T : Digraph V} {r : V}
    (hT : T.IsOutArborescence r) {a w v : V} {l : List V} (hl : IsWalk T a v l)
    (haw : IsTreeAncestor T a w) (hwv : IsTreeAncestor T w v) : w ∈ l :=
  mem_isWalk_of_isOutArborescence_aux hT l.length le_rfl hl haw hwv

/-- A directed depth-first search spanning tree of `(G, r)` equipped with Euler-tour
preorder/postorder timestamps `(pre, post)` and no forward-cross edges. -/
@[ext]
structure DFSTree (G : Digraph V) (r : V) where
  /-- The underlying spanning out-arborescence rooted at `r`. -/
  tree : Digraph V
  /-- Every tree edge is an edge of `G`. -/
  le : tree ≤ G
  /-- `tree` is a spanning out-arborescence rooted at `r`. -/
  arborescence : tree.IsOutArborescence r
  /-- Preorder discovery timestamp of each vertex. -/
  pre : V → ℕ
  /-- Postorder finish timestamp of each vertex. -/
  post : V → ℕ
  /-- Every vertex is discovered strictly before it finishes. -/
  pre_lt_post : ∀ u : V, pre u < post u
  /-- Discovery timestamps are injective. -/
  pre_inj : Function.Injective pre
  /-- Finish timestamps are injective. -/
  post_inj : Function.Injective post
  /-- Discovery and finish timestamps are distinct. -/
  pre_ne_post : ∀ u v : V, pre u ≠ post v
  /-- Interval containment characterizes tree ancestry. -/
  interval_subset_iff : ∀ {u v : V},
    (pre u ≤ pre v ∧ post v ≤ post u) ↔ IsTreeAncestor tree u v
  /-- Disjointness of intervals characterizes incomparable tree positions. -/
  interval_disjoint_iff : ∀ {u v : V},
    (post u < pre v ∨ post v < pre u) ↔
      ¬ IsTreeAncestor tree u v ∧ ¬ IsTreeAncestor tree v u
  /-- No edge of `G` goes from an earlier-finished vertex to a later-discovered vertex. -/
  no_forward_cross : ∀ {u v : V}, G.Adj u v → ¬ post u < pre v

/-- Six-way classification of ordered vertex pairs relative to a DFS spanning tree. -/
inductive EdgeKind
  /-- A tree edge `(x, y)` belonging to `D.tree`. -/
  | tree
  /-- A forward non-tree edge `(x, y)` where `x` is a strict ancestor of `y`. -/
  | forward
  /-- A self-loop `(x, x)`. -/
  | selfLoop
  /-- A back edge `(x, y)` where `y` is a strict ancestor of `x`. -/
  | back
  /-- A forward-cross edge `(x, y)` with `post x < pre y`. -/
  | forwardCross
  /-- A back-cross edge `(x, y)` with `post y < pre x`. -/
  | backCross
  deriving DecidableEq, Repr, Inhabited

namespace DFSTree

variable {G : Digraph V} {r : V} (D : DFSTree G r)

/-- Strict interval containment characterizes strict tree ancestry. -/
theorem strict_interval_iff {u v : V} :
    (D.pre u < D.pre v ∧ D.post v < D.post u) ↔
      u ≠ v ∧ IsTreeAncestor D.tree u v := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun heq => by subst heq; exact Nat.lt_irrefl _ h1,
      D.interval_subset_iff.mp ⟨h1.le, h2.le⟩⟩
  · rintro ⟨hne, hanc⟩
    obtain ⟨h1, h2⟩ := D.interval_subset_iff.mpr hanc
    refine ⟨lt_of_le_of_ne h1 fun heq => hne (D.pre_inj heq),
      lt_of_le_of_ne h2 fun heq => hne (D.post_inj heq).symm⟩

/-- Every non-back edge `(u, v)` of `G` strictly decreases `D.post`. -/
theorem post_lt_of_non_back_adj {u v : V} (huv : G.Adj u v)
    (hnback : ¬ IsTreeAncestor D.tree v u) : D.post v < D.post u := by
  have hnfc := D.no_forward_cross huv
  by_cases huv_anc : IsTreeAncestor D.tree u v
  · by_cases heq : u = v
    · subst heq; exact absurd (isTreeAncestor_refl D.tree u) hnback
    · exact (D.strict_interval_iff.mpr ⟨heq, huv_anc⟩).2
  · obtain h1 | h2 := D.interval_disjoint_iff.mpr ⟨huv_anc, hnback⟩
    · exact absurd h1 hnfc
    · exact lt_trans h2 (D.pre_lt_post u)

/-- Any nonempty path of non-back edges strictly decreases `D.post`. -/
theorem post_lt_of_non_back_transGen {u v : V}
    (h : Relation.TransGen (fun a b => G.Adj a b ∧ ¬ IsTreeAncestor D.tree b a) u v) :
    D.post v < D.post u := by
  induction h with
  | single hab => exact D.post_lt_of_non_back_adj hab.1 hab.2
  | tail _ hbc ih => exact lt_trans (D.post_lt_of_non_back_adj hbc.1 hbc.2) ih

/-- The subgraph of non-back edges of `G` relative to `D` is acyclic. -/
theorem acyclic_nonBackEdges (v : V) :
    ¬ Relation.TransGen (fun a b => G.Adj a b ∧ ¬ IsTreeAncestor D.tree b a) v v :=
  fun hc => Nat.lt_irrefl (D.post v) (D.post_lt_of_non_back_transGen hc)

/-- Nearest common ancestor specification in `D.tree`. -/
def IsNCA (u v c : V) : Prop :=
  IsTreeAncestor D.tree c u ∧ IsTreeAncestor D.tree c v ∧
    ∀ w : V, IsTreeAncestor D.tree w u → IsTreeAncestor D.tree w v → IsTreeAncestor D.tree w c

/-- The nearest common ancestor of two vertices is unique. -/
theorem IsNCA.unique {u v c₁ c₂ : V} (h₁ : D.IsNCA u v c₁) (h₂ : D.IsNCA u v c₂) :
    c₁ = c₂ :=
  isTreeAncestor_antisymm D.arborescence (h₂.2.2 c₁ h₁.1 h₁.2.1) (h₁.2.2 c₂ h₂.1 h₂.2.1)

/-- Every pair of vertices admits a nearest common ancestor in `D.tree`. -/
theorem exists_nca (u v : V) : ∃ c : V, D.IsNCA u v c := by
  have hru : IsTreeAncestor D.tree r u :=
    (Digraph.isOutArborescence_iff.mp D.arborescence).2.2 u
  have hrv : IsTreeAncestor D.tree r v :=
    (Digraph.isOutArborescence_iff.mp D.arborescence).2.2 v
  obtain ⟨l, hl⟩ := exists_isWalk_of_reflTransGen hru
  have hanc_mem : ∀ w ∈ l, IsTreeAncestor D.tree w u := by
    intro w hw
    obtain ⟨_, l₂, _, hl₂, _, _, _, _⟩ := hl.split_first hw
    exact hl₂.reflTransGen
  let S : Set V := {c | IsTreeAncestor D.tree c v}
  have hex : ∃ c ∈ l, c ∈ S := ⟨r, hl.head_mem, hrv⟩
  obtain ⟨m, _, l₂, hm_v, _, hl₂, _, hsub2, htail⟩ := hl.split_last_set hex
  have hm_u : IsTreeAncestor D.tree m u := hanc_mem m (hsub2 m hl₂.head_mem)
  refine ⟨m, hm_u, hm_v, fun w hwu hwv => ?_⟩
  rcases isTreeAncestor_total D.arborescence hwu hm_u with hwm | hmw
  · exact hwm
  · have hw_in_l2 : w ∈ l₂ :=
      IsTreeAncestor.mem_isWalk_of_isOutArborescence D.arborescence hl₂ hmw hwu
    rcases l₂ with _ | ⟨a, as⟩
    · exact absurd rfl hl₂.ne_nil
    · have ham : a = m := Option.some.inj hl₂.head?
      rcases List.mem_cons.mp hw_in_l2 with rfl | hwtail
      · rw [ham]; exact isTreeAncestor_refl D.tree m
      · exact absurd hwv (htail w hwtail)

/-- Nearest common ancestor of `u` and `v` in `D.tree`. -/
noncomputable def nca (u v : V) : V :=
  Classical.choose (D.exists_nca u v)

/-- `D.nca u v` satisfies `D.IsNCA u v`. -/
theorem nca_spec (u v : V) : D.IsNCA u v (D.nca u v) :=
  Classical.choose_spec (D.exists_nca u v)

/-- `D.nca u v` is a tree ancestor of `u`. -/
theorem nca_anc_left (u v : V) : IsTreeAncestor D.tree (D.nca u v) u :=
  (D.nca_spec u v).1

/-- `D.nca u v` is a tree ancestor of `v`. -/
theorem nca_anc_right (u v : V) : IsTreeAncestor D.tree (D.nca u v) v :=
  (D.nca_spec u v).2.1

/-- Any common tree ancestor of `u` and `v` is an ancestor of `D.nca u v`. -/
theorem le_nca {u v w : V} (hwu : IsTreeAncestor D.tree w u)
    (hwv : IsTreeAncestor D.tree w v) : IsTreeAncestor D.tree w (D.nca u v) :=
  (D.nca_spec u v).2.2 w hwu hwv

/-- Classification of an ordered vertex pair `(x, y)` relative to `D`. -/
noncomputable def classifyEdge (x y : V) : EdgeKind := by
  classical
  exact if x = y then .selfLoop
    else if D.tree.Adj x y then .tree
    else if IsTreeAncestor D.tree x y then .forward
    else if IsTreeAncestor D.tree y x then .back
    else if D.post x < D.pre y then .forwardCross
    else .backCross

/-- No edge of `G` is classified as forward-cross relative to a DFS tree `D` of `G`. -/
theorem classifyEdge_of_adj_ne_forwardCross {x y : V} (hxy : G.Adj x y) :
    D.classifyEdge x y ≠ .forwardCross := by
  classical
  simp only [classifyEdge]
  split_ifs with h1 h2 h3 h4 h5
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · exact absurd h5 (D.no_forward_cross hxy)
  · intro h; cases h

/-- Interval characterization of self-loop edges. -/
theorem isSelfEdge_iff {x y : V} : D.classifyEdge x y = .selfLoop ↔ x = y := by
  classical
  simp only [classifyEdge]
  split_ifs with h1 h2 h3 h4 h5
  · exact ⟨fun _ => h1, fun _ => rfl⟩
  all_goals exact ⟨fun h => (by cases h), fun h => absurd h h1⟩

/-- Ancestry characterization of tree edges. -/
theorem isTreeEdge_iff {x y : V} : D.classifyEdge x y = .tree ↔ D.tree.Adj x y := by
  classical
  simp only [classifyEdge]
  split_ifs with h1 h2 h3 h4 h5
  · constructor
    · intro h; cases h
    · intro h
      exact absurd (h1 ▸ h) ((Digraph.IsBranching.of_isOutArborescence D.arborescence).loopless y)
  · exact ⟨fun _ => h2, fun _ => rfl⟩
  all_goals exact ⟨fun h => (by cases h), fun h => absurd h h2⟩

/-- Interval characterization of forward edges. -/
theorem isForwardEdge_iff_interval {x y : V} :
    D.classifyEdge x y = .forward ↔
      ¬ D.tree.Adj x y ∧ x ≠ y ∧ D.pre x < D.pre y ∧ D.post y < D.post x := by
  classical
  simp only [classifyEdge]
  split_ifs with h1 h2 h3 h4 h5
  · exact ⟨fun h => (by cases h), fun ⟨_, hne, _⟩ => absurd h1 hne⟩
  · exact ⟨fun h => (by cases h), fun ⟨hn, _⟩ => absurd h2 hn⟩
  · constructor
    · intro _
      obtain ⟨hpre, hpost⟩ := D.strict_interval_iff.mpr ⟨h1, h3⟩
      exact ⟨h2, h1, hpre, hpost⟩
    · intro _; rfl
  all_goals
    exact ⟨fun h => (by cases h), fun ⟨_, _, hlt1, hlt2⟩ =>
      absurd (D.strict_interval_iff.mp ⟨hlt1, hlt2⟩).2 h3⟩

/-- Interval characterization of back edges. -/
theorem isBackEdge_iff_interval {x y : V} :
    D.classifyEdge x y = .back ↔
      x ≠ y ∧ D.pre y < D.pre x ∧ D.post x < D.post y := by
  classical
  simp only [classifyEdge]
  split_ifs with h1 h2 h3 h4 h5
  · exact ⟨fun h => (by cases h), fun ⟨hne, _⟩ => absurd h1 hne⟩
  · constructor
    · intro h; cases h
    · intro ⟨_, hlt1, hlt2⟩
      have hba := (D.strict_interval_iff.mp ⟨hlt1, hlt2⟩).2
      exact absurd (isTreeAncestor_antisymm D.arborescence (isTreeAncestor_of_adj h2) hba) h1
  · constructor
    · intro h; cases h
    · intro ⟨_, hlt1, hlt2⟩
      have hba := (D.strict_interval_iff.mp ⟨hlt1, hlt2⟩).2
      exact absurd (isTreeAncestor_antisymm D.arborescence h3 hba) h1
  · constructor
    · intro _
      obtain ⟨hpre, hpost⟩ := D.strict_interval_iff.mpr ⟨Ne.symm h1, h4⟩
      exact ⟨h1, hpre, hpost⟩
    · intro _; rfl
  all_goals
    exact ⟨fun h => (by cases h), fun ⟨_, hlt1, hlt2⟩ =>
      absurd (D.strict_interval_iff.mp ⟨hlt1, hlt2⟩).2 h4⟩

/-- Interval characterization of forward-cross edges. -/
theorem isForwardCross_iff_interval {x y : V} :
    D.classifyEdge x y = .forwardCross ↔ D.post x < D.pre y := by
  classical
  simp only [classifyEdge]
  split_ifs with h1 h2 h3 h4 h5
  · constructor
    · intro h; cases h
    · intro hlt; subst h1; exact absurd hlt (D.pre_lt_post x).not_gt
  · constructor
    · intro h; cases h
    · intro hlt
      have ⟨hpre, _⟩ := D.interval_subset_iff.mpr (isTreeAncestor_of_adj h2)
      linarith [D.pre_lt_post x, D.pre_lt_post y]
  · constructor
    · intro h; cases h
    · intro hlt
      have ⟨hpre, _⟩ := D.interval_subset_iff.mpr h3
      linarith [D.pre_lt_post x, D.pre_lt_post y]
  · constructor
    · intro h; cases h
    · intro hlt
      have ⟨_, hpost⟩ := D.interval_subset_iff.mpr h4
      linarith [D.pre_lt_post x, D.pre_lt_post y]
  · exact ⟨fun _ => h5, fun _ => rfl⟩
  · exact ⟨fun h => (by cases h), fun hlt => absurd hlt h5⟩

/-- Interval characterization of back-cross edges. -/
theorem isBackCross_iff_interval {x y : V} :
    D.classifyEdge x y = .backCross ↔ D.post y < D.pre x := by
  classical
  simp only [classifyEdge]
  split_ifs with h1 h2 h3 h4 h5
  · constructor
    · intro h; cases h
    · intro hlt; subst h1; exact absurd hlt (D.pre_lt_post x).not_gt
  · constructor
    · intro h; cases h
    · intro hlt
      have ⟨_, hpost⟩ := D.interval_subset_iff.mpr (isTreeAncestor_of_adj h2)
      linarith [D.pre_lt_post x, D.pre_lt_post y]
  · constructor
    · intro h; cases h
    · intro hlt
      have ⟨_, hpost⟩ := D.interval_subset_iff.mpr h3
      linarith [D.pre_lt_post x, D.pre_lt_post y]
  · constructor
    · intro h; cases h
    · intro hlt
      have ⟨hpre, _⟩ := D.interval_subset_iff.mpr h4
      linarith [D.pre_lt_post x, D.pre_lt_post y]
  · constructor
    · intro h; cases h
    · intro hlt; linarith [D.pre_lt_post x, D.pre_lt_post y]
  · constructor
    · intro _
      obtain h | h := D.interval_disjoint_iff.mpr ⟨h3, h4⟩
      · exact absurd h h5
      · exact h
    · intro _; rfl

/-- Step lemma for the DFS Path-Ancestor Theorem: if an edge `(x, y)` goes from a vertex
finishing at most at `D.post u` to a vertex finishing strictly after `D.post u`, then `y` is a
strict tree ancestor of `u`. -/
theorem isTreeAncestor_of_adj_post_crossing {u x y : V} (hxy : G.Adj x y)
    (hx : D.post x ≤ D.post u) (hy : D.post u < D.post y) :
    IsTreeAncestor D.tree y u ∧ y ≠ u := by
  have hyx : IsTreeAncestor D.tree y x := by
    by_contra hnyx
    exact absurd (D.post_lt_of_non_back_adj hxy hnyx) (by omega)
  have hy_ne_u : y ≠ u := fun heq => by subst heq; exact Nat.lt_irrefl _ hy
  refine ⟨?_, hy_ne_u⟩
  by_cases hux : IsTreeAncestor D.tree u x
  · rcases isTreeAncestor_total D.arborescence hux hyx with huy | hyu
    · have ⟨_, hpost⟩ := D.interval_subset_iff.mpr huy
      omega
    · exact hyu
  · by_cases hxu : IsTreeAncestor D.tree x u
    · exact hyx.trans hxu
    · obtain hdisj | hdisj := D.interval_disjoint_iff.mpr ⟨hux, hxu⟩
      · have := D.pre_lt_post x
        omega
      · obtain ⟨hpre_yx, _⟩ := D.interval_subset_iff.mpr hyx
        have := D.pre_lt_post x
        have := D.pre_lt_post u
        exact D.interval_subset_iff.mp ⟨by omega, hy.le⟩

/-- **DFS Path-Ancestor Theorem (postorder jump)**: if `D.post u < D.post v`, every directed
walk in `G` from `u` to `v` passes through a strict tree ancestor `a` of `u` with
`D.post u < D.post a`. -/
theorem exists_ancestor_on_walk_of_post_lt {u v : V} {l : List V} (hl : IsWalk G u v l)
    (huv : D.post u < D.post v) :
    ∃ a ∈ l, IsTreeAncestor D.tree a u ∧ a ≠ u ∧ D.post u < D.post a := by
  classical
  let S : Set V := {w | D.post u < D.post w}
  have hex : ∃ x ∈ l, x ∈ S := ⟨v, hl.getLast_mem, huv⟩
  obtain ⟨m, l₁, _, hmS, hl₁, _, hsub1, _, hdrop, _, _⟩ := hl.split_first_set hex
  have hlen : 2 ≤ l₁.length := by
    rcases l₁ with _ | ⟨a, _ | ⟨b, bs⟩⟩
    · exact absurd rfl hl₁.ne_nil
    · exfalso
      have hau : a = u := Option.some.inj hl₁.head?
      have ham : a = m := Option.some.inj hl₁.getLast?
      have hum : u = m := hau.symm.trans ham
      rw [← hum] at hmS
      exact Nat.lt_irrefl (D.post u) hmS
    · simp
  obtain ⟨p, hp_walk, hpm, _⟩ := hl₁.dropLast_snoc hlen
  have hp_not_S : D.post p ≤ D.post u := by
    have hp_mem : p ∈ l₁.dropLast := hp_walk.getLast_mem
    exact Nat.le_of_not_lt (hdrop p hp_mem)
  obtain ⟨hmu, hmne⟩ := D.isTreeAncestor_of_adj_post_crossing hpm hp_not_S hmS
  exact ⟨m, hsub1 m hl₁.getLast_mem, hmu, hmne, hmS⟩

/-- **DFS White-Path / Common-Ancestor Theorem**: if `D.post u < D.pre v`, every directed walk
in `G` from `u` to `v` passes through a common ancestor of `u` and `v`. -/
theorem exists_common_ancestor_on_walk {u v : V} {l : List V} (hl : IsWalk G u v l)
    (huv : D.post u < D.pre v) :
    ∃ c ∈ l, IsTreeAncestor D.tree c u ∧ IsTreeAncestor D.tree c v := by
  classical
  suffices hgen : ∀ (n : ℕ) {w : V} {l' : List V}, l'.length ≤ n → IsWalk G w v l' →
      IsTreeAncestor D.tree w u → D.post w < D.pre v →
      ∃ c ∈ l', IsTreeAncestor D.tree c u ∧ IsTreeAncestor D.tree c v by
    exact hgen l.length le_rfl hl (isTreeAncestor_refl D.tree u) huv
  intro n
  induction n with
  | zero =>
    intro w l' hlen hl' _ _
    have : l'.length = 0 := Nat.eq_zero_of_le_zero hlen
    exact absurd (List.eq_nil_of_length_eq_zero this) hl'.ne_nil
  | succ n ih =>
    intro w l' hlen hl' hwu hwv
    have hwv_post : D.post w < D.post v := lt_trans hwv (D.pre_lt_post v)
    let S : Set V := {z | D.post w < D.post z}
    have hex : ∃ z ∈ l', z ∈ S := ⟨v, hl'.getLast_mem, hwv_post⟩
    obtain ⟨m, l₁, l₂, hmS, hl₁, hl₂, hsub1, hsub2, hdrop, _, hlt_len⟩ := hl'.split_first_set hex
    have hlen1 : 2 ≤ l₁.length := by
      rcases l₁ with _ | ⟨a, _ | ⟨b, bs⟩⟩
      · exact absurd rfl hl₁.ne_nil
      · exfalso
        have haw : a = w := Option.some.inj hl₁.head?
        have ham : a = m := Option.some.inj hl₁.getLast?
        have hwm : w = m := haw.symm.trans ham
        rw [← hwm] at hmS
        exact Nat.lt_irrefl (D.post w) hmS
      · simp
    obtain ⟨p, hp_walk, hpm, _⟩ := hl₁.dropLast_snoc hlen1
    have hp_not_S : D.post p ≤ D.post w := Nat.le_of_not_lt (hdrop p hp_walk.getLast_mem)
    obtain ⟨hmw, _⟩ := D.isTreeAncestor_of_adj_post_crossing hpm hp_not_S hmS
    have hmu : IsTreeAncestor D.tree m u := hmw.trans hwu
    have hpre_m : D.pre m < D.pre v := by
      have hpre_mw : D.pre m ≤ D.pre w := (D.interval_subset_iff.mpr hmw).1
      exact lt_of_le_of_lt hpre_mw (lt_trans (D.pre_lt_post w) hwv)
    by_cases hmv : D.post v ≤ D.post m
    · exact ⟨m, hsub1 m hl₁.getLast_mem, hmu, D.interval_subset_iff.mp ⟨hpre_m.le, hmv⟩⟩
    · have hmv_lt : D.post m < D.pre v ∨ D.pre v ≤ D.post m := lt_or_ge (D.post m) (D.pre v)
      rcases hmv_lt with hm_pre | hm_ge
      · have hw_nmem : w ∉ S := fun hwS => Nat.lt_irrefl _ hwS
        have hl2_lt : l₂.length ≤ n := Nat.le_of_lt_succ (lt_of_lt_of_le (hlt_len hw_nmem) hlen)
        obtain ⟨c, hc2, hcu, hcv⟩ := ih hl2_lt hl₂ hmu hm_pre
        exact ⟨c, hsub2 c hc2, hcu, hcv⟩
      · exfalso
        have hm_not_v : ¬ IsTreeAncestor D.tree m v := fun h =>
          hmv (D.interval_subset_iff.mpr h).2
        have hv_not_m : ¬ IsTreeAncestor D.tree v m := fun h => by
          have := (D.interval_subset_iff.mpr h).1
          omega
        obtain h | h := D.interval_disjoint_iff.mpr ⟨hm_not_v, hv_not_m⟩
        · omega
        · have := D.pre_lt_post v; omega

end DFSTree

end DFSTrees

section DFSConstruction

variable {V : Type*}

private structure DFSState (V : Type*) where
  visited : Finset V
  finished : Finset V
  tree : Digraph V
  pre : V → ℕ
  post : V → ℕ
  clock : ℕ

private def edgeDigraph (p u : V) : Digraph V where
  Adj a b := a = p ∧ b = u

private def dfsVisit [DecidableEq V] (adj : V → List V) :
    ℕ → Option V → V → DFSState V → DFSState V
  | 0, _, _, s => s
  | k + 1, p?, u, s =>
    if u ∈ s.visited then s
    else
      let tree₀ := match p? with
        | none => s.tree
        | some p => s.tree ⊔ edgeDigraph p u
      let s₀ : DFSState V :=
        { visited := insert u s.visited
          finished := s.finished
          tree := tree₀
          pre := Function.update s.pre u s.clock
          post := s.post
          clock := s.clock + 1 }
      let s₁ := (adj u).foldl (fun st v => dfsVisit adj k (some u) v st) s₀
      { visited := s₁.visited
        finished := insert u s₁.finished
        tree := s₁.tree
        pre := s₁.pre
        post := Function.update s₁.post u s₁.clock
        clock := s₁.clock + 1 }

private structure DFSInv (G : Digraph V) (r : V) (s : DFSState V) : Prop where
  finished_sub : s.finished ⊆ s.visited
  tree_le : s.tree ≤ G
  tree_in_vis : ∀ {a b}, s.tree.Adj a b → a ∈ s.visited ∧ b ∈ s.visited
  finished_tree_closed : ∀ {a b}, a ∈ s.finished → s.tree.Adj a b → b ∈ s.finished
  root_no_in : ∀ a, ¬ s.tree.Adj a r
  in_unique : ∀ {a₁ a₂ b}, s.tree.Adj a₁ b → s.tree.Adj a₂ b → a₁ = a₂
  pre_lt_clock : ∀ v ∈ s.visited, s.pre v < s.clock
  post_lt_clock : ∀ v ∈ s.finished, s.pre v < s.post v ∧ s.post v < s.clock
  closed : ∀ v ∈ s.finished, ∀ w, G.Adj v w → w ∈ s.visited
  adj_pre_lt_post : ∀ u ∈ s.finished, ∀ v, G.Adj u v → s.pre v < s.post u
  pre_inj_on : ∀ u ∈ s.visited, ∀ v ∈ s.visited, s.pre u = s.pre v → u = v
  post_inj_on : ∀ u ∈ s.finished, ∀ v ∈ s.finished, s.post u = s.post v → u = v
  pre_ne_post_on : ∀ u ∈ s.visited, ∀ v ∈ s.finished, s.pre u ≠ s.post v
  interval_subset_on : ∀ u ∈ s.finished, ∀ v ∈ s.finished,
    (s.pre u ≤ s.pre v ∧ s.post v ≤ s.post u) ↔ IsTreeAncestor s.tree u v
  interval_disjoint_on : ∀ u ∈ s.finished, ∀ v ∈ s.finished,
    (s.post u < s.pre v ∨ s.post v < s.pre u) ↔
      ¬ IsTreeAncestor s.tree u v ∧ ¬ IsTreeAncestor s.tree v u
  tree_reach_root : ∀ v ∈ s.visited, IsTreeAncestor s.tree r v

private structure DFSExt (s t : DFSState V) : Prop where
  visited_sub : s.visited ⊆ t.visited
  finished_sub : s.finished ⊆ t.finished
  tree_le : s.tree ≤ t.tree
  clock_le : s.clock ≤ t.clock
  pre_eq : ∀ x ∈ s.visited, t.pre x = s.pre x
  post_eq : ∀ x ∈ s.finished, t.post x = s.post x
  new_finished : ∀ x ∈ t.visited, x ∉ s.visited → x ∈ t.finished
  finished_only_new : ∀ x ∈ t.finished, x ∉ s.finished → x ∉ s.visited
  new_pre_ge : ∀ x ∈ t.visited, x ∉ s.visited → s.clock ≤ t.pre x
  new_post_lt : ∀ x ∈ t.visited, x ∉ s.visited → t.post x < t.clock
  new_edges : ∀ a b, t.tree.Adj a b → s.tree.Adj a b ∨ b ∉ s.visited
  gray_eq : ∀ x ∈ t.visited, x ∉ t.finished → x ∈ s.visited ∧ x ∉ s.finished

private theorem DFSExt.refl (s : DFSState V) : DFSExt s s where
  visited_sub := Finset.Subset.rfl
  finished_sub := Finset.Subset.rfl
  tree_le := le_rfl
  clock_le := le_rfl
  pre_eq _ _ := rfl
  post_eq _ _ := rfl
  new_finished _ h1 h2 := absurd h1 h2
  finished_only_new _ h1 h2 := absurd h1 h2
  new_pre_ge _ h1 h2 := absurd h1 h2
  new_post_lt _ h1 h2 := absurd h1 h2
  new_edges _ _ h := .inl h
  gray_eq _ h1 h2 := ⟨h1, h2⟩

private theorem DFSExt.trans {s₁ s₂ s₃ : DFSState V}
    (h₁ : DFSExt s₁ s₂) (h₂ : DFSExt s₂ s₃) : DFSExt s₁ s₃ where
  visited_sub := h₁.visited_sub.trans h₂.visited_sub
  finished_sub := h₁.finished_sub.trans h₂.finished_sub
  tree_le := h₁.tree_le.trans h₂.tree_le
  clock_le := h₁.clock_le.trans h₂.clock_le
  pre_eq x hx := (h₂.pre_eq x (h₁.visited_sub hx)).trans (h₁.pre_eq x hx)
  post_eq x hx := (h₂.post_eq x (h₁.finished_sub hx)).trans (h₁.post_eq x hx)
  new_finished x hx3 hx1 := by
    by_cases hx2 : x ∈ s₂.visited
    · exact h₂.finished_sub (h₁.new_finished x hx2 hx1)
    · exact h₂.new_finished x hx3 hx2
  finished_only_new x hx3 hx1 := by
    by_cases hx2 : x ∈ s₂.finished
    · exact h₁.finished_only_new x hx2 hx1
    · exact fun h => h₂.finished_only_new x hx3 hx2 (h₁.visited_sub h)
  new_pre_ge x hx3 hx1 := by
    by_cases hx2 : x ∈ s₂.visited
    · rw [h₂.pre_eq x hx2]; exact h₁.new_pre_ge x hx2 hx1
    · exact h₁.clock_le.trans (h₂.new_pre_ge x hx3 hx2)
  new_post_lt x hx3 hx1 := by
    by_cases hx2 : x ∈ s₂.visited
    · have hxf2 := h₁.new_finished x hx2 hx1
      rw [h₂.post_eq x hxf2]
      exact (h₁.new_post_lt x hx2 hx1).trans_le h₂.clock_le
    · exact h₂.new_post_lt x hx3 hx2
  new_edges a b hab := by
    rcases h₂.new_edges a b hab with h | h
    · exact h₁.new_edges a b h
    · exact .inr fun ha => h (h₁.visited_sub ha)
  gray_eq x hx3 hxf3 := by
    obtain ⟨hx2, hxf2⟩ := h₂.gray_eq x hx3 hxf3
    exact h₁.gray_eq x hx2 hxf2

private theorem reach_closed_of_finished {G : Digraph V} {r : V} {s : DFSState V}
    (hI : DFSInv G r s) {x y : V} (hx : x ∈ s.finished) (hxy : IsTreeAncestor s.tree x y) :
    y ∈ s.finished := by
  induction hxy with
  | refl => exact hx
  | tail _ hbc ih => exact hI.finished_tree_closed ih hbc

private theorem not_reach_old_of_u_or_new {s₀ s₁ : DFSState V} {u : V}
    (hEs : DFSExt s₀ s₁) (hu_no_out : ∀ b, ¬ s₀.tree.Adj u b)
    (hs0_in : ∀ {a b}, s₀.tree.Adj a b → a ∈ s₀.visited ∧ b ∈ s₀.visited)
    {x y : V} (hx : x = u ∨ x ∉ s₀.visited) (hy : y ∈ s₀.visited) (hyu : y ≠ u) :
    ¬ IsTreeAncestor s₁.tree x y := by
  intro hxy
  induction hxy using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rcases hx with rfl | hx
    · exact hyu rfl
    · exact hx hy
  | @head a b hab _ ih =>
    rcases hEs.new_edges a b hab with hab0 | hb_nvis
    · rcases hx with rfl | ha
      · exact hu_no_out b hab0
      · exact ha (hs0_in hab0).1
    · exact ih (.inr hb_nvis)

private theorem not_reach_old_of_new {s₀ s₁ : DFSState V}
    (hEs : DFSExt s₀ s₁)
    (hs0_in : ∀ {a b}, s₀.tree.Adj a b → a ∈ s₀.visited ∧ b ∈ s₀.visited)
    {x y : V} (hx : x ∉ s₀.visited) (hy : y ∈ s₀.visited) :
    ¬ IsTreeAncestor s₁.tree x y := by
  intro hxy
  induction hxy using Relation.ReflTransGen.head_induction_on with
  | refl => exact hx hy
  | @head a b hab _ ih =>
    rcases hEs.new_edges a b hab with hab0 | hb_nvis
    · exact hx (hs0_in hab0).1
    · exact ih hb_nvis

private theorem dfsVisit_spec [DecidableEq V] [Fintype V] {G : Digraph V} {r : V}
    (adj : V → List V) (hadj : ∀ u v, v ∈ adj u ↔ G.Adj u v) :
    ∀ (k : ℕ) (p? : Option V) (u : V) (s : DFSState V),
      DFSInv G r s →
      Fintype.card V - s.visited.card ≤ k →
      (∀ p, p? = some p → G.Adj p u ∧ p ∈ s.visited ∧ p ∉ s.finished) →
      (p? = none → u = r ∧ r ∉ s.visited) →
      (∀ p, p? = some p → r ∈ s.visited) →
      DFSInv G r (dfsVisit adj k p? u s) ∧
        DFSExt s (dfsVisit adj k p? u s) ∧
        u ∈ (dfsVisit adj k p? u s).visited ∧
        (∀ x ∈ (dfsVisit adj k p? u s).visited, x ∉ s.visited →
          IsTreeAncestor (dfsVisit adj k p? u s).tree u x) ∧
        (∀ p, p? = some p → u ∉ s.visited → (dfsVisit adj k p? u s).tree.Adj p u)
  | 0, _, u, s, hI, hk, _, _, _ => by
    have huniv : s.visited = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by omega))
    exact ⟨hI, DFSExt.refl s, huniv ▸ Finset.mem_univ u,
      fun x _ hns => absurd (huniv ▸ Finset.mem_univ x) hns,
      fun _ _ hnu => absurd (huniv ▸ Finset.mem_univ u) hnu⟩
  | k + 1, p?, u, s, hI, hk, hp, hnone, hsome => by
    by_cases hu : u ∈ s.visited
    · have hres : dfsVisit adj (k + 1) p? u s = s := by
        simp only [dfsVisit, hu, ↓reduceIte]
      rw [hres]
      exact ⟨hI, DFSExt.refl s, hu, fun _ hx hnx => absurd hx hnx, fun _ _ hnu => absurd hu hnu⟩
    have hu_nfin : u ∉ s.finished := fun hf => hu (hI.finished_sub hf)
    let tree₀ : Digraph V := match p? with
      | none => s.tree
      | some p => s.tree ⊔ edgeDigraph p u
    have htree0_le : tree₀ ≤ G := by
      cases p? with
      | none => exact hI.tree_le
      | some p =>
        intro a b hab
        rcases hab with h | ⟨hap, hbu⟩
        · exact hI.tree_le h
        · rw [hap, hbu]; exact (hp p rfl).1
    have htree0_new : ∀ a b, tree₀.Adj a b →
        s.tree.Adj a b ∨ (b = u ∧ ∃ p, p? = some p ∧ a = p) := by
      intro a b hab
      cases p? with
      | none => exact .inl hab
      | some p =>
        rcases hab with h | ⟨hap, hbu⟩
        · exact .inl h
        · exact .inr ⟨hbu, p, rfl, hap⟩
    have hsame_fin_tree : ∀ {x y : V}, x ∈ s.finished →
        (IsTreeAncestor tree₀ x y ↔ IsTreeAncestor s.tree x y) := by
      intro x y hx
      constructor
      · intro hxy
        induction hxy using Relation.ReflTransGen.head_induction_on with
        | refl => exact .refl
        | @head c d hcd _ ih =>
          rcases htree0_new c d hcd with hcds | ⟨_, p, hpeq, hcp⟩
          · exact .head hcds (ih (hI.finished_tree_closed hx hcds))
          · exact absurd (hcp ▸ hx) (hp p hpeq).2.2
      · intro h
        exact Relation.ReflTransGen.mono (fun _ _ e => by
          cases p? with | none => exact e | some _ => exact .inl e) _ _ h
    let s₀ : DFSState V :=
      { visited := insert u s.visited
        finished := s.finished
        tree := tree₀
        pre := Function.update s.pre u s.clock
        post := s.post
        clock := s.clock + 1 }
    have hs0_clock : s₀.clock = s.clock + 1 := rfl
    have hr_s0 : r ∈ s₀.visited := by
      cases p? with
      | none => exact (hnone rfl).1 ▸ Finset.mem_insert_self u s.visited
      | some p => exact Finset.mem_insert_of_mem (hsome p rfl)
    have hI₀ : DFSInv G r s₀ := by
      refine
        { finished_sub := fun x hx => Finset.mem_insert_of_mem (hI.finished_sub hx)
          tree_le := htree0_le
          tree_in_vis := fun hab => by
            rcases htree0_new _ _ hab with h | ⟨hbu, p, hpeq, hap⟩
            · have ⟨ha, hb⟩ := hI.tree_in_vis h
              exact ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem hb⟩
            · exact ⟨Finset.mem_insert_of_mem (hap ▸ (hp p hpeq).2.1),
                hbu ▸ Finset.mem_insert_self _ _⟩
          finished_tree_closed := fun ha hab => by
            rcases htree0_new _ _ hab with h | ⟨_, p, hpeq, hap⟩
            · exact hI.finished_tree_closed ha h
            · exact absurd (hap ▸ ha) (hp p hpeq).2.2
          root_no_in := fun a har => by
            rcases htree0_new a r har with h | ⟨hru, p, hpq, _⟩
            · exact hI.root_no_in a h
            · exact hu (hru ▸ hsome p hpq)
          in_unique := fun h1 h2 => by
            rcases htree0_new _ _ h1 with h1' | ⟨hbu1, p1, hp1, hap1⟩
            · rcases htree0_new _ _ h2 with h2' | ⟨hbu, _, _, _⟩
              · exact hI.in_unique h1' h2'
              · exact absurd (hbu ▸ (hI.tree_in_vis h1').2) hu
            · rcases htree0_new _ _ h2 with h2' | ⟨_, p2, hp2, hap2⟩
              · exact absurd (hbu1 ▸ (hI.tree_in_vis h2').2) hu
              · rw [hap1, hap2]
                exact congrArg id (Option.some.inj (hp1.symm.trans hp2))
          pre_lt_clock := fun v hv => by
            rcases Finset.mem_insert.mp hv with hvu | hv'
            · rw [hvu]; simp [s₀]
            · have hne : v ≠ u := fun heq => hu (heq ▸ hv')
              simp only [s₀, Function.update_of_ne hne]
              exact (hI.pre_lt_clock v hv').trans (Nat.lt_succ_self _)
          post_lt_clock := fun v hv => by
            have hne : v ≠ u := fun heq => hu_nfin (heq ▸ hv)
            have := hI.post_lt_clock v hv
            simp only [s₀, Function.update_of_ne hne]
            exact ⟨this.1, this.2.trans (Nat.lt_succ_self _)⟩
          closed := fun v hv w hvw => Finset.mem_insert_of_mem (hI.closed v hv w hvw)
          adj_pre_lt_post := fun v hv w hvw => by
            have hwvis := hI.closed v hv w hvw
            have hwne : w ≠ u := fun heq => hu (heq ▸ hwvis)
            simp only [s₀, Function.update_of_ne hwne]
            exact hI.adj_pre_lt_post v hv w hvw
          pre_inj_on := fun a ha b hb hab => by
            rcases Finset.mem_insert.mp ha with hau | ha' <;>
            rcases Finset.mem_insert.mp hb with hbu | hb'
            · exact hau.trans hbu.symm
            · have hne : b ≠ u := fun heq => hu (heq ▸ hb')
              rw [hau] at hab
              simp only [s₀, Function.update_self, Function.update_of_ne hne] at hab
              exact absurd hab.symm (Nat.ne_of_lt (hI.pre_lt_clock b hb'))
            · have hne : a ≠ u := fun heq => hu (heq ▸ ha')
              rw [hbu] at hab
              simp only [s₀, Function.update_self, Function.update_of_ne hne] at hab
              exact absurd hab (Nat.ne_of_lt (hI.pre_lt_clock a ha'))
            · have hnea : a ≠ u := fun heq => hu (heq ▸ ha')
              have hneb : b ≠ u := fun heq => hu (heq ▸ hb')
              simp only [s₀, Function.update_of_ne hnea, Function.update_of_ne hneb] at hab
              exact hI.pre_inj_on a ha' b hb' hab
          post_inj_on := hI.post_inj_on
          pre_ne_post_on := fun a ha b hb heq => by
            rcases Finset.mem_insert.mp ha with hau | ha'
            · rw [hau] at heq
              simp only [s₀, Function.update_self] at heq
              exact absurd heq.symm (Nat.ne_of_lt (hI.post_lt_clock b hb).2)
            · have hne : a ≠ u := fun h => hu (h ▸ ha')
              simp only [s₀, Function.update_of_ne hne] at heq
              exact hI.pre_ne_post_on a ha' b hb heq
          interval_subset_on := fun a ha b hb => by
            have hnea : a ≠ u := fun h => hu_nfin (h ▸ ha)
            have hneb : b ≠ u := fun h => hu_nfin (h ▸ hb)
            simp only [s₀, Function.update_of_ne hnea, Function.update_of_ne hneb]
            rw [hI.interval_subset_on a ha b hb]
            exact (hsame_fin_tree ha).symm
          interval_disjoint_on := fun a ha b hb => by
            have hnea : a ≠ u := fun h => hu_nfin (h ▸ ha)
            have hneb : b ≠ u := fun h => hu_nfin (h ▸ hb)
            simp only [s₀, Function.update_of_ne hnea, Function.update_of_ne hneb]
            rw [hI.interval_disjoint_on a ha b hb, hsame_fin_tree ha, hsame_fin_tree hb]
          tree_reach_root := fun v hv => by
            rcases Finset.mem_insert.mp hv with hvu | hv'
            · rw [hvu]
              cases p? with
              | none =>
                have hur := (hnone rfl).1
                rw [hur]
                exact .refl
              | some p =>
                dsimp only [s₀, tree₀]
                have hrp : IsTreeAncestor (s.tree ⊔ edgeDigraph p u) r p :=
                  Relation.ReflTransGen.mono (fun _ _ e => Or.inl e) _ _
                    (hI.tree_reach_root p (hp p rfl).2.1)
                exact hrp.tail (Or.inr ⟨rfl, rfl⟩)
            · exact Relation.ReflTransGen.mono (fun _ _ e => by
                cases p? with | none => exact e | some _ => exact .inl e) _ _
                (hI.tree_reach_root v hv') }
    have hk₀ : Fintype.card V - s₀.visited.card ≤ k := by
      have hcard := Finset.card_insert_of_notMem hu
      simp only [s₀, hcard]
      omega
    have hfold : ∀ l : List V, (∀ v ∈ l, G.Adj u v) → ∀ st : DFSState V,
        DFSInv G r st →
        Fintype.card V - st.visited.card ≤ k →
        u ∈ st.visited → u ∉ st.finished → r ∈ st.visited →
        DFSInv G r (l.foldl (fun st v => dfsVisit adj k (some u) v st) st) ∧
          DFSExt st (l.foldl (fun st v => dfsVisit adj k (some u) v st) st) ∧
          (∀ v ∈ l, v ∈ (l.foldl (fun st v => dfsVisit adj k (some u) v st) st).visited) ∧
          (∀ x ∈ (l.foldl (fun st v => dfsVisit adj k (some u) v st) st).visited,
            x ∉ st.visited →
            IsTreeAncestor (l.foldl (fun st v => dfsVisit adj k (some u) v st) st).tree u x) := by
      intro l
      induction l with
      | nil =>
        intro _ st hIst _ _ _ _
        exact ⟨hIst, DFSExt.refl st, by simp, fun _ hx hnx => absurd hx hnx⟩
      | cons v vs ih =>
        intro hl st hIst hkst hust hufst hrst
        have huv : G.Adj u v := hl v List.mem_cons_self
        obtain ⟨hIt₁, hEt₁, hv₁, hr₁, hedge₁⟩ := dfsVisit_spec adj hadj k (some u) v st hIst hkst
          (fun _ heq => Option.some.inj heq ▸ ⟨huv, hust, hufst⟩)
          (fun heq => by cases heq) (fun _ _ => hrst)
        have hkt₁ : Fintype.card V - (dfsVisit adj k (some u) v st).visited.card ≤ k := by
          have := Finset.card_le_card hEt₁.visited_sub
          omega
        have hu_t1_vis : u ∈ (dfsVisit adj k (some u) v st).visited := hEt₁.visited_sub hust
        have hu_t1_nfin : u ∉ (dfsVisit adj k (some u) v st).finished := fun hf =>
          hEt₁.finished_only_new u hf hufst hust
        have hr_t1 : r ∈ (dfsVisit adj k (some u) v st).visited := hEt₁.visited_sub hrst
        obtain ⟨hIt₂, hEt₂, hvs₂, hr₂⟩ := ih (fun w hw => hl w (List.mem_cons_of_mem v hw))
          (dfsVisit adj k (some u) v st) hIt₁ hkt₁ hu_t1_vis hu_t1_nfin hr_t1
        rw [List.foldl_cons]
        refine ⟨hIt₂, hEt₁.trans hEt₂, List.forall_mem_cons.mpr ⟨hEt₂.visited_sub hv₁, hvs₂⟩, ?_⟩
        intro x hx hx_not
        by_cases hx_t1 : x ∈ (dfsVisit adj k (some u) v st).visited
        · have hvx := hr₁ x hx_t1 hx_not
          have hvn : v ∉ st.visited := fun hvs => by
            cases k with
            | zero =>
              have huniv : st.visited = Finset.univ :=
                Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by omega))
              exact absurd (huniv ▸ Finset.mem_univ x) hx_not
            | succ k' =>
              have hres : dfsVisit adj (k' + 1) (some u) v st = st := by
                simp only [dfsVisit, hvs, ↓reduceIte]
              rw [hres] at hx_t1
              exact hx_not hx_t1
          exact Relation.ReflTransGen.mono hEt₂.tree_le _ _
            (Relation.ReflTransGen.head (hedge₁ u rfl hvn) hvx)
        · exact hr₂ x hx hx_t1
    have hfold_res := hfold (adj u) (fun v hv => (hadj u v).mp hv)
      s₀ hI₀ hk₀ (Finset.mem_insert_self u s.visited) hu_nfin hr_s0
    generalize hs₁ : (adj u).foldl (fun st v => dfsVisit adj k (some u) v st) s₀ = s₁
      at hfold_res
    obtain ⟨hIs₁, hEs₁, hadj_vis, hreach₁⟩ := hfold_res
    let s' : DFSState V :=
      { visited := s₁.visited
        finished := insert u s₁.finished
        tree := s₁.tree
        pre := s₁.pre
        post := Function.update s₁.post u s₁.clock
        clock := s₁.clock + 1 }
    have hu_nfin1 : u ∉ s₁.finished := fun hf =>
      hEs₁.finished_only_new u hf hu_nfin (Finset.mem_insert_self u s.visited)
    have hu_vis1 : u ∈ s₁.visited := hEs₁.visited_sub (Finset.mem_insert_self u s.visited)
    have hpre_u1 : s₁.pre u = s.clock := by
      rw [hEs₁.pre_eq u (Finset.mem_insert_self u s.visited)]
      simp [s₀]
    have hu_no_out0 : ∀ b, ¬ s₀.tree.Adj u b := by
      intro b hb
      rcases htree0_new u b hb with hbs | ⟨_, p, hpq, hup⟩
      · exact hu (hI.tree_in_vis hbs).1
      · exact hu (hup ▸ (hp p hpq).2.1)
    have hnot_u_reach_old : ∀ y ∈ s.visited, ¬ IsTreeAncestor s₁.tree u y := fun y hy =>
      not_reach_old_of_u_or_new hEs₁ hu_no_out0 hI₀.tree_in_vis (.inl rfl)
        (Finset.mem_insert_of_mem hy) (fun heq => hu (heq ▸ hy))
    have hnot_old_fin_reach_u : ∀ x ∈ s.finished, ¬ IsTreeAncestor s₁.tree x u := fun x hx hxu =>
      hu_nfin1 (reach_closed_of_finished hIs₁ (hEs₁.finished_sub hx) hxu)
    have hnot_new_reach_u : ∀ x ∈ s₁.visited, x ∉ s₀.visited → ¬ IsTreeAncestor s₁.tree x u :=
      fun x _ hx_n0 => not_reach_old_of_new hEs₁ hI₀.tree_in_vis hx_n0
        (Finset.mem_insert_self u s.visited)
    have hfin1_split : ∀ x ∈ s₁.finished,
        x ∈ s.finished ∨ (x ∈ s₁.visited ∧ x ∉ s₀.visited) := by
      intro x hx1
      by_cases hxf : x ∈ s.finished
      · exact .inl hxf
      · exact .inr ⟨hIs₁.finished_sub hx1, hEs₁.finished_only_new x hx1 hxf⟩
    have hu_closed_tree : ∀ b, s₁.tree.Adj u b → b ∈ s₁.finished := by
      intro b hub
      have hb_vis : b ∈ s₁.visited := (hIs₁.tree_in_vis hub).2
      rcases hEs₁.new_edges u b hub with hub0 | hb_n0
      · exact absurd hub0 (hu_no_out0 b)
      · exact hEs₁.new_finished b hb_vis hb_n0
    have hI' : DFSInv G r s' := by
      refine
        { finished_sub := fun x hx => by
            rcases Finset.mem_insert.mp hx with hxu | hx'
            · exact hxu ▸ hu_vis1
            · exact hIs₁.finished_sub hx'
          tree_le := hIs₁.tree_le
          tree_in_vis := hIs₁.tree_in_vis
          finished_tree_closed := fun ha hab => by
            rcases Finset.mem_insert.mp ha with hau | ha'
            · rw [hau] at hab; exact Finset.mem_insert_of_mem (hu_closed_tree _ hab)
            · exact Finset.mem_insert_of_mem (hIs₁.finished_tree_closed ha' hab)
          root_no_in := hIs₁.root_no_in
          in_unique := hIs₁.in_unique
          pre_lt_clock := fun v hv => (hIs₁.pre_lt_clock v hv).trans (Nat.lt_succ_self _)
          post_lt_clock := fun v hv => by
            rcases Finset.mem_insert.mp hv with hvu | hv'
            · rw [hvu]
              simp only [s', Function.update_self, hpre_u1]
              have hcl := hEs₁.clock_le
              rw [hs0_clock] at hcl
              exact ⟨by omega, Nat.lt_succ_self _⟩
            · have hne : v ≠ u := fun h => hu_nfin1 (h ▸ hv')
              simp only [s', Function.update_of_ne hne]
              have := hIs₁.post_lt_clock v hv'
              exact ⟨this.1, this.2.trans (Nat.lt_succ_self _)⟩
          closed := fun v hv w hvw => by
            rcases Finset.mem_insert.mp hv with hvu | hv'
            · rw [hvu] at hvw; exact hadj_vis w ((hadj u w).mpr hvw)
            · exact hIs₁.closed v hv' w hvw
          adj_pre_lt_post := fun v hv w hvw => by
            rcases Finset.mem_insert.mp hv with hvu | hv'
            · rw [hvu] at hvw ⊢
              have hw1 : w ∈ s₁.visited := hadj_vis w ((hadj u w).mpr hvw)
              simp only [s', Function.update_self]
              exact hIs₁.pre_lt_clock w hw1
            · have hne : v ≠ u := fun h => hu_nfin1 (h ▸ hv')
              simp only [s', Function.update_of_ne hne]
              exact hIs₁.adj_pre_lt_post v hv' w hvw
          pre_inj_on := hIs₁.pre_inj_on
          post_inj_on := fun a ha b hb hab => by
            rcases Finset.mem_insert.mp ha with hau | ha' <;>
            rcases Finset.mem_insert.mp hb with hbu | hb'
            · exact hau.trans hbu.symm
            · have hne : b ≠ u := fun h => hu_nfin1 (h ▸ hb')
              rw [hau] at hab
              simp only [s', Function.update_self, Function.update_of_ne hne] at hab
              exact absurd hab.symm (Nat.ne_of_lt (hIs₁.post_lt_clock b hb').2)
            · have hne : a ≠ u := fun h => hu_nfin1 (h ▸ ha')
              rw [hbu] at hab
              simp only [s', Function.update_self, Function.update_of_ne hne] at hab
              exact absurd hab (Nat.ne_of_lt (hIs₁.post_lt_clock a ha').2)
            · have hnea : a ≠ u := fun h => hu_nfin1 (h ▸ ha')
              have hneb : b ≠ u := fun h => hu_nfin1 (h ▸ hb')
              simp only [s', Function.update_of_ne hnea, Function.update_of_ne hneb] at hab
              exact hIs₁.post_inj_on a ha' b hb' hab
          pre_ne_post_on := fun a ha b hb heq => by
            rcases Finset.mem_insert.mp hb with hbu | hb'
            · rw [hbu] at heq
              simp only [s', Function.update_self] at heq
              exact absurd heq (Nat.ne_of_lt (hIs₁.pre_lt_clock a ha))
            · have hne : b ≠ u := fun h => hu_nfin1 (h ▸ hb')
              simp only [s', Function.update_of_ne hne] at heq
              exact hIs₁.pre_ne_post_on a ha b hb' heq
          interval_subset_on := fun a ha b hb => by
            rcases Finset.mem_insert.mp ha with hau | ha' <;>
            rcases Finset.mem_insert.mp hb with hbu | hb'
            · rw [hau, hbu]; simp [isTreeAncestor_refl]
            · have hneb : b ≠ u := fun h => hu_nfin1 (h ▸ hb')
              rw [hau]
              simp only [s', Function.update_self, Function.update_of_ne hneb, hpre_u1]
              rcases hfin1_split b hb' with hbf | ⟨hbv, hbn0⟩
              · constructor
                · intro ⟨_, _⟩
                  have hpre_b : s₁.pre b < s.clock := by
                    rw [hEs₁.pre_eq b (Finset.mem_insert_of_mem (hI.finished_sub hbf))]
                    have hneb' : b ≠ u := fun h => hu (h ▸ hI.finished_sub hbf)
                    simp only [s₀, Function.update_of_ne hneb']
                    exact hI.pre_lt_clock b (hI.finished_sub hbf)
                  omega
                · intro hub
                  exact absurd hub (hnot_u_reach_old b (hI.finished_sub hbf))
              · have h1 := hEs₁.new_pre_ge b hbv hbn0
                rw [hs0_clock] at h1
                have h2 := hEs₁.new_post_lt b hbv hbn0
                have hr := hreach₁ b hbv hbn0
                constructor
                · intro _; exact hr
                · intro _; exact ⟨by omega, h2.le⟩
            · have hnea : a ≠ u := fun h => hu_nfin1 (h ▸ ha')
              rw [hbu]
              simp only [s', Function.update_self, Function.update_of_ne hnea, hpre_u1]
              rcases hfin1_split a ha' with haf | ⟨hav, han0⟩
              · constructor
                · intro ⟨_, _⟩
                  have hpost_a : s₁.post a < s.clock := by
                    rw [hEs₁.post_eq a haf]
                    exact (hI.post_lt_clock a haf).2
                  have hcl := hEs₁.clock_le
                  rw [hs0_clock] at hcl
                  omega
                · intro hau'
                  exact absurd hau' (hnot_old_fin_reach_u a haf)
              · have hcl := hEs₁.clock_le
                rw [hs0_clock] at hcl
                have hge := hEs₁.new_pre_ge a hav han0
                rw [hs0_clock] at hge
                have hpost_a := (hIs₁.post_lt_clock a ha').2
                constructor
                · intro ⟨_, _⟩; omega
                · intro hau'
                  exact absurd hau' (hnot_new_reach_u a hav han0)
            · have hnea : a ≠ u := fun h => hu_nfin1 (h ▸ ha')
              have hneb : b ≠ u := fun h => hu_nfin1 (h ▸ hb')
              simp only [s', Function.update_of_ne hnea, Function.update_of_ne hneb]
              exact hIs₁.interval_subset_on a ha' b hb'
          interval_disjoint_on := fun a ha b hb => by
            rcases Finset.mem_insert.mp ha with hau | ha' <;>
            rcases Finset.mem_insert.mp hb with hbu | hb'
            · rw [hau, hbu]
              have hlt : s₁.pre u < s₁.clock := hIs₁.pre_lt_clock u hu_vis1
              constructor
              · rintro (h | h) <;> simp only [s', Function.update_self] at h <;> omega
              · intro ⟨h, _⟩; exact absurd (isTreeAncestor_refl _ u) h
            · have hneb : b ≠ u := fun h => hu_nfin1 (h ▸ hb')
              rw [hau]
              simp only [s', Function.update_self, Function.update_of_ne hneb, hpre_u1]
              rcases hfin1_split b hb' with hbf | ⟨hbv, hbn0⟩
              · have hpost_b : s₁.post b < s.clock := by
                  rw [hEs₁.post_eq b hbf]
                  exact (hI.post_lt_clock b hbf).2
                constructor
                · intro _
                  exact ⟨hnot_u_reach_old b (hI.finished_sub hbf), hnot_old_fin_reach_u b hbf⟩
                · intro _
                  exact .inr hpost_b
              · have h1 := hEs₁.new_pre_ge b hbv hbn0
                rw [hs0_clock] at h1
                have hpre_lt := hIs₁.pre_lt_clock b hbv
                have hpost_b := hIs₁.post_lt_clock b hb'
                have hr := hreach₁ b hbv hbn0
                constructor
                · rintro (hlt | hlt)
                  · omega
                  · omega
                · intro ⟨h, _⟩; exact absurd hr h
            · have hnea : a ≠ u := fun h => hu_nfin1 (h ▸ ha')
              rw [hbu]
              simp only [s', Function.update_self, Function.update_of_ne hnea, hpre_u1]
              rcases hfin1_split a ha' with haf | ⟨hav, han0⟩
              · have hpost_a : s₁.post a < s.clock := by
                  rw [hEs₁.post_eq a haf]
                  exact (hI.post_lt_clock a haf).2
                constructor
                · intro _
                  exact ⟨hnot_old_fin_reach_u a haf, hnot_u_reach_old a (hI.finished_sub haf)⟩
                · intro _
                  exact .inl hpost_a
              · have h1 := hEs₁.new_pre_ge a hav han0
                rw [hs0_clock] at h1
                have hpre_lt := hIs₁.pre_lt_clock a hav
                have hpost_a := hIs₁.post_lt_clock a ha'
                have hr := hreach₁ a hav han0
                constructor
                · rintro (hlt | hlt)
                  · omega
                  · omega
                · intro ⟨_, h⟩; exact absurd hr h
            · have hnea : a ≠ u := fun h => hu_nfin1 (h ▸ ha')
              have hneb : b ≠ u := fun h => hu_nfin1 (h ▸ hb')
              simp only [s', Function.update_of_ne hnea, Function.update_of_ne hneb]
              exact hIs₁.interval_disjoint_on a ha' b hb'
          tree_reach_root := hIs₁.tree_reach_root }
    have hE' : DFSExt s s' := by
      refine
        { visited_sub := (Finset.subset_insert u s.visited).trans hEs₁.visited_sub
          finished_sub := fun x hx => Finset.mem_insert_of_mem (hEs₁.finished_sub hx)
          tree_le := le_trans (show s.tree ≤ tree₀ from fun _ _ hab => by
            cases p? with | none => exact hab | some _ => exact .inl hab) hEs₁.tree_le
          clock_le := (Nat.le_succ s.clock).trans (hEs₁.clock_le.trans (Nat.le_succ _))
          pre_eq := fun x hx => by
            have hne : x ≠ u := fun h => hu (h ▸ hx)
            exact (hEs₁.pre_eq x (Finset.mem_insert_of_mem hx)).trans
              (Function.update_of_ne hne _ _)
          post_eq := fun x hx => by
            have hne : x ≠ u := fun h => hu_nfin (h ▸ hx)
            simp only [s', Function.update_of_ne hne]
            exact hEs₁.post_eq x hx
          new_finished := fun x hx hns => by
            by_cases hxu : x = u
            · subst hxu; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hEs₁.new_finished x hx (by
                simp only [s₀, Finset.mem_insert, not_or]; exact ⟨hxu, hns⟩))
          finished_only_new := fun x hx hns => by
            rcases Finset.mem_insert.mp hx with hxu | hx'
            · exact hxu ▸ hu
            · intro hxs
              exact hEs₁.finished_only_new x hx' hns (Finset.mem_insert_of_mem hxs)
          new_pre_ge := fun x hx hns => by
            by_cases hxu : x = u
            · rw [hxu, hpre_u1]
            · have hge := hEs₁.new_pre_ge x hx (by
                simp only [s₀, Finset.mem_insert, not_or]; exact ⟨hxu, hns⟩)
              rw [hs0_clock] at hge
              simp only [s']
              omega
          new_post_lt := fun x hx hns => by
            by_cases hxu : x = u
            · subst hxu; simp [s']
            · have hne : x ≠ u := hxu
              simp only [s', Function.update_of_ne hne]
              have hlt := hEs₁.new_post_lt x hx (by
                simp only [s₀, Finset.mem_insert, not_or]; exact ⟨hxu, hns⟩)
              exact hlt.trans (Nat.lt_succ_self _)
          new_edges := fun a b hab => by
            rcases hEs₁.new_edges a b hab with h | h
            · rcases htree0_new a b h with h' | ⟨rfl, _, _, _⟩
              · exact .inl h'
              · exact .inr hu
            · exact .inr fun hb => h (Finset.mem_insert_of_mem hb)
          gray_eq := fun x hx hxf => by
            simp only [s', Finset.mem_insert, not_or] at hxf
            obtain ⟨hx0, hxf0⟩ := hEs₁.gray_eq x hx hxf.2
            simp only [s₀, Finset.mem_insert] at hx0
            exact ⟨hx0.resolve_left hxf.1, hxf0⟩ }
    have hreach' : ∀ x ∈ s'.visited, x ∉ s.visited → IsTreeAncestor s'.tree u x := by
      intro x hx hns
      by_cases hxu : x = u
      · subst hxu; exact .refl
      · exact hreach₁ x hx (by simp only [s₀, Finset.mem_insert, not_or]; exact ⟨hxu, hns⟩)
    have hedge' : ∀ p, p? = some p → u ∉ s.visited → s'.tree.Adj p u := by
      intro p hpq _
      apply hEs₁.tree_le
      rcases hpq with rfl
      exact .inr ⟨rfl, rfl⟩
    have hres_eq : dfsVisit adj (k + 1) p? u s = s' := by
      dsimp only [s']
      rw [← hs₁]
      cases p? <;> simp [dfsVisit, hu, s₀, tree₀]
    rw [hres_eq]
    exact ⟨hI', hE', hu_vis1, hreach', hedge'⟩

/-- Every finite flow graph admits a directed DFS spanning tree with valid Euler-tour
preorder/postorder timestamps. -/
theorem IsFlowGraph.exists_dfsTree [Finite V] {G : Digraph V} {r : V}
    (hG : IsFlowGraph G r) : Nonempty (DFSTree G r) := by
  classical
  have := Fintype.ofFinite V
  let adj : V → List V := fun u => (Finset.univ.filter fun v => G.Adj u v).toList
  have hadj : ∀ u v, v ∈ adj u ↔ G.Adj u v := by
    intro u v
    simp [adj]
  let init : DFSState V :=
    { visited := ∅
      finished := ∅
      tree := ⊥
      pre := fun _ => 0
      post := fun _ => 0
      clock := 0 }
  have hI0 : DFSInv G r init :=
    { finished_sub := Finset.Subset.refl _
      tree_le := bot_le
      tree_in_vis := fun h => by simp [init] at h
      finished_tree_closed := fun h => by simp [init] at h
      root_no_in := fun _ h => by simp [init] at h
      in_unique := fun h => by simp [init] at h
      pre_lt_clock := fun _ h => by simp [init] at h
      post_lt_clock := fun _ h => by simp [init] at h
      closed := fun _ h => by simp [init] at h
      adj_pre_lt_post := fun _ h => by simp [init] at h
      pre_inj_on := fun _ h => by simp [init] at h
      post_inj_on := fun _ h => by simp [init] at h
      pre_ne_post_on := fun _ h => by simp [init] at h
      interval_subset_on := fun _ h => by simp [init] at h
      interval_disjoint_on := fun _ h => by simp [init] at h
      tree_reach_root := fun _ h => by simp [init] at h }
  obtain ⟨hIf, hEf, hrf, _, _⟩ := dfsVisit_spec adj hadj (Fintype.card V) none r init hI0
    (by simp [init]) (fun _ h => by cases h) (fun _ => ⟨rfl, by simp [init]⟩)
    (fun _ h => by cases h)
  let s := dfsVisit adj (Fintype.card V) none r init
  have hvis_univ : ∀ v : V, v ∈ s.visited := by
    intro v
    have hreach := hG.reachable v
    induction hreach with
    | refl => exact hrf
    | @tail b c _ hbc ih =>
      have hbf : b ∈ s.finished := hEf.new_finished b ih (by simp [init])
      exact hIf.closed b hbf c hbc
  have hfin_univ : ∀ v : V, v ∈ s.finished := fun v =>
    hEf.new_finished v (hvis_univ v) (by simp [init])
  have harb : s.tree.IsOutArborescence r := by
    rw [Digraph.isOutArborescence_iff]
    refine ⟨hIf.root_no_in, fun v hv => ?_, fun v => hIf.tree_reach_root v (hvis_univ v)⟩
    have hrv := hIf.tree_reach_root v (hvis_univ v)
    cases Relation.ReflTransGen.cases_tail hrv with
    | inl hr => subst hr; exact absurd rfl hv
    | inr h =>
      obtain ⟨p, _, hpv⟩ := h
      exact ⟨p, hpv, fun q hqv => hIf.in_unique hqv hpv⟩
  exact ⟨{
    tree := s.tree
    le := hIf.tree_le
    arborescence := harb
    pre := s.pre
    post := s.post
    pre_lt_post := fun u => (hIf.post_lt_clock u (hfin_univ u)).1
    pre_inj := fun _ _ h => hIf.pre_inj_on _ (hvis_univ _) _ (hvis_univ _) h
    post_inj := fun _ _ h => hIf.post_inj_on _ (hfin_univ _) _ (hfin_univ _) h
    pre_ne_post := fun _ _ h => hIf.pre_ne_post_on _ (hvis_univ _) _ (hfin_univ _) h
    interval_subset_iff := fun {u v} => hIf.interval_subset_on u (hfin_univ u) v (hfin_univ v)
    interval_disjoint_iff := fun {u v} => hIf.interval_disjoint_on u (hfin_univ u) v (hfin_univ v)
    no_forward_cross := fun {u v} huv hlt =>
      Nat.not_lt.mpr (hIf.adj_pre_lt_post u (hfin_univ u) v huv).le hlt
  }⟩

end DFSConstruction

end Papers.arxiv_2604_13664
