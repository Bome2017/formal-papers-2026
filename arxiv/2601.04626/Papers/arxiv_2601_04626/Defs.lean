module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Therese Biedl, Prashant Gokhale, "Using
   Ray-shooting Queries for Sublinear Algorithms for Dominating Sets in RDV Graphs",
   arXiv:2601.04626, https://arxiv.org/abs/2601.04626. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.DominatingSet
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Dominating Sets in RDV Graphs

This module formalizes the foundational graph-theoretic and geometric objects from Section 2
(`sec:background`) of Biedl and Gokhale, *Using Ray-shooting Queries for Sublinear Algorithms for
Dominating Sets in RDV Graphs* (`arXiv:2601.04626`):

- Closed and order-restricted neighborhoods $N[z]$, $N_{\ge}[z_i]$, $N_{\le}[z_i]$, $N_{>}[z_i]$,
  $N_{<}[z_i]$ (`closedNeighborSet`, `closedNeighborGe`, `closedNeighborLe`, `closedNeighborGt`,
  `closedNeighborLt`) and minimum dominating sets (`IsMinDominatingSet`, built on
  `SimpleGraph.IsDominatingSet` from `CslibFrontier`).
- Rooted-tree ancestor, descendant, depth, child, and leaf relations built on Mathlib's
  `SimpleGraph.IsTree` and `CslibFrontier`'s `SimpleGraph.IsTree.pathTo` / `parent`.
- Rooted directed path representations (`RDVRep`, `IsRDVGraph`, `main.tex:165-167`), bottom-up
  vertex enumerations (`IsBottomUpOrder`, `main.tex:171`), nice representations (`RDVRep.IsNice`,
  `main.tex:315-319`), and path-host (interval) representations (`RDVRep.IsPathHost`,
  `main.tex:766-774`).
- Axis-aligned horizontal and vertical segments (`HorizSeg`, `VertSeg`), segment intersection,
  disjointness, and orthogonal ray-shooting hit predicates (`main.tex:283-299`, `main.tex:570-573`).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2601_04626

universe u v

/-! ### 1. Closed Neighborhoods and Minimum Dominating Sets -/

section Domination

variable {V : Type u}

/-- The closed neighborhood $N[z] = \{z\} \cup N(z)$ of a vertex `z` in `G`. -/
def closedNeighborSet (G : SimpleGraph V) (z : V) : Set V :=
  {w | w = z ∨ G.Adj z w}

/-- Membership characterization for `closedNeighborSet`. -/
theorem mem_closedNeighborSet_iff {G : SimpleGraph V} {z w : V} :
    w ∈ closedNeighborSet G z ↔ w = z ∨ G.Adj z w :=
  Iff.rfl

/-- Every vertex belongs to its own closed neighborhood. -/
@[simp]
theorem self_mem_closedNeighborSet (G : SimpleGraph V) (z : V) :
    z ∈ closedNeighborSet G z :=
  Or.inl rfl

/-- Closed neighborhood membership is symmetric. -/
theorem mem_closedNeighborSet_comm {G : SimpleGraph V} {z w : V} :
    w ∈ closedNeighborSet G z ↔ z ∈ closedNeighborSet G w := by
  simp only [mem_closedNeighborSet_iff, eq_comm, G.adj_comm]

/-- A set `S` is a dominating set iff every vertex meets `S` in its closed neighborhood. -/
theorem isDominatingSet_iff_closedNeighborSet {G : SimpleGraph V} {S : Set V} :
    G.IsDominatingSet S ↔ ∀ v, ∃ s ∈ S, s ∈ closedNeighborSet G v := by
  rw [SimpleGraph.isDominatingSet_iff]
  constructor
  · intro h v
    rcases h v with hv | ⟨s, hs, hadj⟩
    · exact ⟨v, hv, Or.inl rfl⟩
    · exact ⟨s, hs, Or.inr hadj⟩
  · intro h v
    obtain ⟨s, hs, rfl | hadj⟩ := h v
    · exact Or.inl hs
    · exact Or.inr ⟨s, hs, hadj⟩

/-- Order-restricted closed neighborhood $N_{\ge}[z_i]$ along a vertex enumeration `order`. -/
def closedNeighborGe (G : SimpleGraph V) {n : ℕ} (order : Fin n ≃ V) (i : Fin n) : Set (Fin n) :=
  {q | i ≤ q ∧ order q ∈ closedNeighborSet G (order i)}

/-- Order-restricted closed neighborhood $N_{\le}[z_i]$ along a vertex enumeration `order`. -/
def closedNeighborLe (G : SimpleGraph V) {n : ℕ} (order : Fin n ≃ V) (i : Fin n) : Set (Fin n) :=
  {q | q ≤ i ∧ order q ∈ closedNeighborSet G (order i)}

/-- Strictly-greater closed neighborhood $N_{>}[z_i]$ along a vertex enumeration `order`. -/
def closedNeighborGt (G : SimpleGraph V) {n : ℕ} (order : Fin n ≃ V) (i : Fin n) : Set (Fin n) :=
  {q | i < q ∧ order q ∈ closedNeighborSet G (order i)}

/-- Strictly-smaller closed neighborhood $N_{<}[z_i]$ along a vertex enumeration `order`. -/
def closedNeighborLt (G : SimpleGraph V) {n : ℕ} (order : Fin n ≃ V) (i : Fin n) : Set (Fin n) :=
  {q | q < i ∧ order q ∈ closedNeighborSet G (order i)}

/-- Membership characterization for `closedNeighborGe`. -/
theorem mem_closedNeighborGe_iff {G : SimpleGraph V} {n : ℕ} {order : Fin n ≃ V} {i q : Fin n} :
    q ∈ closedNeighborGe G order i ↔ i ≤ q ∧ order q ∈ closedNeighborSet G (order i) :=
  Iff.rfl

/-- Membership characterization for `closedNeighborLe`. -/
theorem mem_closedNeighborLe_iff {G : SimpleGraph V} {n : ℕ} {order : Fin n ≃ V} {i q : Fin n} :
    q ∈ closedNeighborLe G order i ↔ q ≤ i ∧ order q ∈ closedNeighborSet G (order i) :=
  Iff.rfl

/-- Membership characterization for `closedNeighborGt`. -/
theorem mem_closedNeighborGt_iff {G : SimpleGraph V} {n : ℕ} {order : Fin n ≃ V} {i q : Fin n} :
    q ∈ closedNeighborGt G order i ↔ i < q ∧ order q ∈ closedNeighborSet G (order i) :=
  Iff.rfl

/-- Membership characterization for `closedNeighborLt`. -/
theorem mem_closedNeighborLt_iff {G : SimpleGraph V} {n : ℕ} {order : Fin n ≃ V} {i q : Fin n} :
    q ∈ closedNeighborLt G order i ↔ q < i ∧ order q ∈ closedNeighborSet G (order i) :=
  Iff.rfl

/-- A finite vertex subset `D` is a **minimum dominating set** of `G` if `D` dominates `G` and has
minimum cardinality among all finite dominating sets of `G`. -/
def IsMinDominatingSet (G : SimpleGraph V) (D : Finset V) : Prop :=
  G.IsDominatingSet (D : Set V) ∧
    ∀ D' : Finset V, G.IsDominatingSet (D' : Set V) → D.card ≤ D'.card

/-- Characterization of `IsMinDominatingSet`. -/
theorem isMinDominatingSet_iff {G : SimpleGraph V} {D : Finset V} :
    IsMinDominatingSet G D ↔
      G.IsDominatingSet (D : Set V) ∧
        ∀ D' : Finset V, G.IsDominatingSet (D' : Set V) → D.card ≤ D'.card :=
  Iff.rfl

/-- A dominating set whose size equals the size of a 2-packing (a finite set of vertices with
pairwise disjoint closed neighborhoods) is a minimum dominating set. -/
theorem isMinDominatingSet_of_packing {G : SimpleGraph V} {D P : Finset V}
    (hdom : G.IsDominatingSet (D : Set V))
    (hpack : ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
      Disjoint (closedNeighborSet G u) (closedNeighborSet G v))
    (hcard : D.card = P.card) :
    IsMinDominatingSet G D := by
  classical
  refine ⟨hdom, fun D' hD' => ?_⟩
  rw [hcard]
  have hchoose : ∀ u ∈ P, ∃ d ∈ D', d ∈ closedNeighborSet G u := fun u _ =>
    (isDominatingSet_iff_closedNeighborSet.mp hD') u
  choose f hfD hfN using hchoose
  have hinj : Set.InjOn (fun u => if hu : u ∈ P then f u hu else u) (P : Set V) := by
    intro u hu v hv heq
    have hu' : u ∈ P := Finset.mem_coe.mp hu
    have hv' : v ∈ P := Finset.mem_coe.mp hv
    simp only [hu', hv', ↓reduceDIte] at heq
    by_contra hne
    have hdisj := hpack u hu' v hv' hne
    exact Set.disjoint_left.mp hdisj (hfN u hu') (heq ▸ hfN v hv')
  have hmaps : Set.MapsTo (fun u => if hu : u ∈ P then f u hu else u) (P : Set V) (D' : Set V) := by
    intro u hu
    have hu' : u ∈ P := Finset.mem_coe.mp hu
    simp only [hu', ↓reduceDIte, Finset.mem_coe]
    exact hfD u hu'
  exact Finset.card_le_card_of_injOn _ (fun u hu => hmaps hu) hinj

end Domination

/-! ### 2. Rooted Trees: Ancestors, Depth, Children, Leaves, and Downward Paths -/

section RootedTree

variable {W : Type v} {T : SimpleGraph W} (hT : T.IsTree) (r : W)

/-- Depth (distance from the root `r`) of a node `u` in the rooted tree `(T, hT, r)`. -/
noncomputable def treeDepth (u : W) : ℕ :=
  (hT.pathTo r u).length

/-- Ancestor relation in `(T, hT, r)`: `u` is an ancestor of `v` iff `u` lies on the unique path
from `v` to the root `r`. -/
def IsTreeAncestor (u v : W) : Prop :=
  u ∈ (hT.pathTo r v).support

/-- Child relation in `(T, hT, r)`: `c` is a child of `p` iff `c ≠ r` and `hT.parent r c = p`. -/
def IsTreeChild (p c : W) : Prop :=
  c ≠ r ∧ hT.parent r c = p

/-- Leaf predicate in `(T, hT, r)`: `u` has no children. -/
def IsTreeLeaf (u : W) : Prop :=
  ∀ c : W, ¬ IsTreeChild hT r u c

/-- Characterization of `treeDepth` as the length of `pathTo`. -/
theorem treeDepth_eq_length (u : W) : treeDepth hT r u = (hT.pathTo r u).length := by
  rfl

/-- Characterization of `IsTreeAncestor`. -/
theorem isTreeAncestor_iff {u v : W} : IsTreeAncestor hT r u v ↔ u ∈ (hT.pathTo r v).support := by
  rfl

/-- Characterization of `IsTreeChild`. -/
theorem isTreeChild_iff {p c : W} : IsTreeChild hT r p c ↔ c ≠ r ∧ hT.parent r c = p := by
  rfl

/-- Characterization of `IsTreeLeaf`. -/
theorem isTreeLeaf_iff {u : W} : IsTreeLeaf hT r u ↔ ∀ c : W, ¬ IsTreeChild hT r u c := by
  rfl

/-- The root has depth `0`. -/
@[simp]
theorem treeDepth_root : treeDepth hT r r = 0 := by
  simp [treeDepth]

/-- The depth of a node equals its graph distance from the root. -/
theorem treeDepth_eq_dist (u : W) : treeDepth hT r u = T.dist r u := by
  classical
  have hle : T.dist r u ≤ (hT.pathTo r u).length := by
    rw [T.dist_comm]
    exact SimpleGraph.dist_le (hT.pathTo r u)
  obtain ⟨q, hqlen⟩ := hT.1.exists_walk_length_eq_dist u r
  have hqpath : q.bypass.length ≤ q.length := SimpleGraph.Walk.length_bypass_le_length q
  have hqeq : q.bypass = hT.pathTo r u := hT.eq_pathTo r q.bypass_isPath
  have hge : (hT.pathTo r u).length ≤ T.dist r u := by
    rw [T.dist_comm, ← hqlen, ← hqeq]
    exact hqpath
  exact le_antisymm hge hle

/-- A node has depth `0` iff it is the root. -/
theorem treeDepth_eq_zero_iff {u : W} : treeDepth hT r u = 0 ↔ u = r := by
  constructor
  · intro h
    have haux : ∀ {a b : W} (p : T.Walk a b), p.length = 0 → a = b := by
      intro a b p hp
      cases p with
      | nil => rfl
      | cons _ _ => simp at hp
    exact haux (hT.pathTo r u) h
  · intro h
    rw [h, treeDepth_root]

/-- The parent of a non-root node has depth one less than the node. -/
theorem treeDepth_parent_add_one {u : W} (hu : u ≠ r) :
    treeDepth hT r (hT.parent r u) + 1 = treeDepth hT r u :=
  hT.length_pathTo_parent r hu

/-- A child has depth one more than its parent. -/
theorem IsTreeChild.depth_eq {p c : W} (h : IsTreeChild hT r p c) :
    treeDepth hT r c = treeDepth hT r p + 1 := by
  rw [← h.2, treeDepth_parent_add_one hT r h.1]

/-- The unique path from `u` to `r` splits as a single edge to `parent u` followed by `pathTo`. -/
theorem pathTo_eq_cons_parent {u : W} (hu : u ≠ r) :
    hT.pathTo r u = SimpleGraph.Walk.cons (hT.adj_parent r hu) (hT.pathTo r (hT.parent r u)) := by
  classical
  have hnotmem : u ∉ (hT.pathTo r (hT.parent r u)).support := by
    intro hmem
    let q := (hT.pathTo r (hT.parent r u)).dropUntil u hmem
    have hqpath : q.IsPath := (hT.isPath_pathTo r (hT.parent r u)).dropUntil hmem
    have hqeq : q = hT.pathTo r u := hT.eq_pathTo r hqpath
    have hqlen : q.length ≤ (hT.pathTo r (hT.parent r u)).length :=
      SimpleGraph.Walk.length_dropUntil_le_length _ hmem
    have hpar := hT.length_pathTo_parent r hu
    rw [hqeq] at hqlen
    omega
  exact (hT.eq_pathTo r ((hT.isPath_pathTo r (hT.parent r u)).cons hnotmem)).symm

/-- Ancestor characterization for a non-root node `v`: `u` is an ancestor of `v` iff `u = v` or `u`
is an ancestor of `parent v`. -/
theorem isTreeAncestor_iff_eq_or_parent {u v : W} (hv : v ≠ r) :
    IsTreeAncestor hT r u v ↔ u = v ∨ IsTreeAncestor hT r u (hT.parent r v) := by
  simp only [IsTreeAncestor]
  rw [pathTo_eq_cons_parent hT r hv, SimpleGraph.Walk.support_cons, List.mem_cons]

/-- Every node is an ancestor of itself. -/
@[simp]
theorem isTreeAncestor_refl (u : W) : IsTreeAncestor hT r u u :=
  SimpleGraph.Walk.start_mem_support (hT.pathTo r u)

/-- The root is an ancestor of every node. -/
@[simp]
theorem isTreeAncestor_root (u : W) : IsTreeAncestor hT r r u :=
  SimpleGraph.Walk.end_mem_support (hT.pathTo r u)

/-- Only the root is an ancestor of the root. -/
@[simp]
theorem isTreeAncestor_root_iff {u : W} : IsTreeAncestor hT r u r ↔ u = r := by
  simp [IsTreeAncestor]

/-- The parent of `v` is an ancestor of `v`. -/
theorem isTreeAncestor_parent (v : W) : IsTreeAncestor hT r (hT.parent r v) v := by
  by_cases hv : v = r
  · subst hv
    simp
  · rw [isTreeAncestor_iff_eq_or_parent hT r hv]
    exact Or.inr (isTreeAncestor_refl hT r _)

/-- Every ancestor of `v` has depth at most `treeDepth v`, and strictly less if distinct. -/
theorem treeDepth_le_of_isTreeAncestor {u v : W} (h : IsTreeAncestor hT r u v) :
    treeDepth hT r u ≤ treeDepth hT r v := by
  induction hd : treeDepth hT r v generalizing v with
  | zero =>
    have hvr : v = r := (treeDepth_eq_zero_iff hT r).mp hd
    rw [hvr] at h
    have hur : u = r := (isTreeAncestor_root_iff hT r).mp h
    rw [hur, treeDepth_root]
  | succ k ih =>
    have hv : v ≠ r := by
      intro hvr
      rw [hvr, treeDepth_root] at hd
      omega
    rcases (isTreeAncestor_iff_eq_or_parent hT r hv).mp h with rfl | hp
    · rw [hd]
    · have hdp : treeDepth hT r (hT.parent r v) = k := by
        have := treeDepth_parent_add_one hT r hv
        omega
      exact (ih hp hdp).trans (by omega)

/-- A strict ancestor has strictly smaller depth. -/
theorem treeDepth_lt_of_isTreeAncestor_ne {u v : W} (h : IsTreeAncestor hT r u v) (hne : u ≠ v) :
    treeDepth hT r u < treeDepth hT r v := by
  have hv : v ≠ r := by
    intro hvr
    rw [hvr] at h hne
    exact hne ((isTreeAncestor_root_iff hT r).mp h)
  rcases (isTreeAncestor_iff_eq_or_parent hT r hv).mp h with rfl | hp
  · exact (hne rfl).elim
  · have hle := treeDepth_le_of_isTreeAncestor hT r hp
    have hdp := treeDepth_parent_add_one hT r hv
    omega

/-- The ancestor relation is antisymmetric. -/
theorem isTreeAncestor_antisymm {u v : W} (huv : IsTreeAncestor hT r u v)
    (hvu : IsTreeAncestor hT r v u) : u = v := by
  by_contra hne
  have h1 := treeDepth_lt_of_isTreeAncestor_ne hT r huv hne
  have h2 := treeDepth_lt_of_isTreeAncestor_ne hT r hvu (Ne.symm hne)
  omega

/-- The ancestor relation is transitive. -/
theorem isTreeAncestor_trans {u v w : W} (huv : IsTreeAncestor hT r u v)
    (hvw : IsTreeAncestor hT r v w) : IsTreeAncestor hT r u w := by
  induction hd : treeDepth hT r w generalizing w with
  | zero =>
    have hwr : w = r := (treeDepth_eq_zero_iff hT r).mp hd
    rw [hwr] at hvw ⊢
    have hvr : v = r := (isTreeAncestor_root_iff hT r).mp hvw
    rw [hvr] at huv
    exact huv
  | succ k ih =>
    have hw : w ≠ r := by
      intro hwr
      rw [hwr, treeDepth_root] at hd
      omega
    rcases (isTreeAncestor_iff_eq_or_parent hT r hw).mp hvw with rfl | hp
    · exact huv
    · have hdp : treeDepth hT r (hT.parent r w) = k := by
        have := treeDepth_parent_add_one hT r hw
        omega
      exact (isTreeAncestor_iff_eq_or_parent hT r hw).mpr (Or.inr (ih hp hdp))

/-- Any two ancestors of a common node `w` are comparable, ordered by depth. -/
theorem isTreeAncestor_of_isTreeAncestor_of_depth_le {u v w : W}
    (hu : IsTreeAncestor hT r u w) (hv : IsTreeAncestor hT r v w)
    (hdepth : treeDepth hT r u ≤ treeDepth hT r v) :
    IsTreeAncestor hT r u v := by
  induction hd : treeDepth hT r w generalizing w with
  | zero =>
    have hwr : w = r := (treeDepth_eq_zero_iff hT r).mp hd
    rw [hwr] at hu hv
    have hur : u = r := (isTreeAncestor_root_iff hT r).mp hu
    have hvr : v = r := (isTreeAncestor_root_iff hT r).mp hv
    rw [hur, hvr]
    exact isTreeAncestor_refl hT r r
  | succ k ih =>
    have hw : w ≠ r := by
      intro hwr
      rw [hwr, treeDepth_root] at hd
      omega
    rcases (isTreeAncestor_iff_eq_or_parent hT r hw).mp hv with rfl | hvp
    · exact hu
    · rcases (isTreeAncestor_iff_eq_or_parent hT r hw).mp hu with rfl | hup
      · have hle := treeDepth_le_of_isTreeAncestor hT r hvp
        have hdp := treeDepth_parent_add_one hT r hw
        omega
      · have hdp : treeDepth hT r (hT.parent r w) = k := by
          have := treeDepth_parent_add_one hT r hw
          omega
        exact ih hup hvp hdp

/-- Two ancestors of a common node are comparable. -/
theorem isTreeAncestor_total_of_common_desc {u v w : W}
    (hu : IsTreeAncestor hT r u w) (hv : IsTreeAncestor hT r v w) :
    IsTreeAncestor hT r u v ∨ IsTreeAncestor hT r v u := by
  rcases le_total (treeDepth hT r u) (treeDepth hT r v) with h | h
  · exact Or.inl (isTreeAncestor_of_isTreeAncestor_of_depth_le hT r hu hv h)
  · exact Or.inr (isTreeAncestor_of_isTreeAncestor_of_depth_le hT r hv hu h)

/-- Distinct nodes at the same depth have no common descendant. -/
theorem not_common_desc_of_ne_of_depth_eq {u v w : W} (hne : u ≠ v)
    (hdepth : treeDepth hT r u = treeDepth hT r v)
    (hu : IsTreeAncestor hT r u w) (hv : IsTreeAncestor hT r v w) : False := by
  have huv := isTreeAncestor_of_isTreeAncestor_of_depth_le hT r hu hv hdepth.le
  have hvu := isTreeAncestor_of_isTreeAncestor_of_depth_le hT r hv hu hdepth.ge
  exact hne (isTreeAncestor_antisymm hT r huv hvu)

/-- A node `u` is a leaf iff it has no strict descendants. -/
theorem isTreeLeaf_iff_forall_desc_eq {u : W} :
    IsTreeLeaf hT r u ↔ ∀ v : W, IsTreeAncestor hT r u v → v = u := by
  constructor
  · intro hleaf v huv
    induction hd : treeDepth hT r v generalizing v with
    | zero =>
      have hvr : v = r := (treeDepth_eq_zero_iff hT r).mp hd
      rw [hvr] at huv ⊢
      exact ((isTreeAncestor_root_iff hT r).mp huv).symm
    | succ k ih =>
      have hv : v ≠ r := by
        intro hvr
        rw [hvr, treeDepth_root] at hd
        omega
      rcases (isTreeAncestor_iff_eq_or_parent hT r hv).mp huv with rfl | hp
      · rfl
      · have hdp : treeDepth hT r (hT.parent r v) = k := by
          have := treeDepth_parent_add_one hT r hv
          omega
        have hpeq := ih (v := hT.parent r v) hp hdp
        exact (hleaf v ⟨hv, hpeq⟩).elim
  · intro h c hc
    have hanc : IsTreeAncestor hT r u c := by
      rw [isTreeAncestor_iff_eq_or_parent hT r hc.1]
      exact Or.inr (hc.2 ▸ isTreeAncestor_refl hT r _)
    have hcu : c = u := h c hanc
    have hd := hc.depth_eq hT r
    rw [hcu] at hd
    omega

/-- In a finite rooted tree, every node has a leaf descendant. -/
theorem exists_leaf_descendant [Finite W] (u : W) :
    ∃ l : W, IsTreeLeaf hT r l ∧ IsTreeAncestor hT r u l := by
  classical
  let _ := Fintype.ofFinite W
  let S : Finset W := Finset.univ.filter (fun v => IsTreeAncestor hT r u v)
  have hS : S.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, isTreeAncestor_refl hT r u⟩⟩
  obtain ⟨l, hlS, hmax⟩ := S.exists_max_image (treeDepth hT r) hS
  have hul : IsTreeAncestor hT r u l := (Finset.mem_filter.mp hlS).2
  refine ⟨l, ?_, hul⟩
  intro c hc
  have hlc : IsTreeAncestor hT r l c := by
    rw [isTreeAncestor_iff_eq_or_parent hT r hc.1]
    exact Or.inr (hc.2 ▸ isTreeAncestor_refl hT r _)
  have huc : IsTreeAncestor hT r u c := isTreeAncestor_trans hT r hul hlc
  have hcS : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ c, huc⟩
  have hle : treeDepth hT r c ≤ treeDepth hT r l := hmax c hcS
  have hcd : treeDepth hT r c = treeDepth hT r l + 1 := hc.depth_eq hT r
  omega

/-- The set of nodes on the downward path from ancestor `t` to descendant `b`. -/
def treeDownwardPath (t b : W) : Set W :=
  {u | IsTreeAncestor hT r t u ∧ IsTreeAncestor hT r u b}

/-- Membership characterization for `treeDownwardPath`. -/
theorem mem_treeDownwardPath_iff {t b u : W} :
    u ∈ treeDownwardPath hT r t b ↔ IsTreeAncestor hT r t u ∧ IsTreeAncestor hT r u b :=
  Iff.rfl

/-- `u` lies on the downward path from `t` to `b` iff `u` is an ancestor of `b` with depth
between `treeDepth t` and `treeDepth b` (given `t` is an ancestor of `b`). -/
theorem mem_treeDownwardPath_iff_depth {t b u : W} (htb : IsTreeAncestor hT r t b) :
    u ∈ treeDownwardPath hT r t b ↔
      IsTreeAncestor hT r u b ∧ treeDepth hT r t ≤ treeDepth hT r u := by
  constructor
  · rintro ⟨htu, hub⟩
    exact ⟨hub, treeDepth_le_of_isTreeAncestor hT r htu⟩
  · rintro ⟨hub, hd⟩
    exact ⟨isTreeAncestor_of_isTreeAncestor_of_depth_le hT r htb hub hd, hub⟩

end RootedTree

/-! ### 3. RDV Representations and Graphs (Section 2, `main.tex:165-172`, `315-319`, `766-774`) -/

section RDV

/-- An **RDV representation** `(T, t, b)` of a simple graph `G` (`main.tex:165-170`): a rooted
host-tree `(tree, isTree, root)` on node type `W`, together with top and bottom nodes `top z`,
`bot z` for each vertex `z` of `G` such that `top z` is an ancestor of `bot z` and two distinct
vertices are adjacent iff their downward paths intersect. -/
structure RDVRep {V : Type u} (G : SimpleGraph V) (W : Type v) where
  /-- The host tree graph on node type `W`. -/
  tree : SimpleGraph W
  /-- Proof that `tree` is a tree. -/
  isTree : tree.IsTree
  /-- The designated root node of the host tree. -/
  root : W
  /-- The top node $t(z)$ of the downward path representing vertex `z`. -/
  top : V → W
  /-- The bottom node $b(z)$ of the downward path representing vertex `z`. -/
  bot : V → W
  /-- For every vertex `z`, $t(z)$ is an ancestor of $b(z)$ in the rooted host tree. -/
  top_isAncestor_bot : ∀ z : V, IsTreeAncestor isTree root (top z) (bot z)
  /-- Two vertices are adjacent in `G` iff they are distinct and their downward paths share a
  host-tree node. -/
  adj_iff : ∀ z w : V, G.Adj z w ↔
    z ≠ w ∧ ∃ u : W,
      u ∈ treeDownwardPath isTree root (top z) (bot z) ∧
      u ∈ treeDownwardPath isTree root (top w) (bot w)

/-- A simple graph `G` is a **rooted directed path graph** (or **RDV graph**, `main.tex:165-167`)
if it admits a finite RDV representation. -/
def IsRDVGraph {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ m : ℕ, Nonempty (RDVRep G (Fin (m + 1)))

/-- Characterization of `IsRDVGraph`. -/
theorem isRDVGraph_iff {V : Type u} {G : SimpleGraph V} :
    IsRDVGraph G ↔ ∃ m : ℕ, Nonempty (RDVRep G (Fin (m + 1))) := by
  rfl

namespace RDVRep

variable {V : Type u} {W : Type v} {G : SimpleGraph V} (R : RDVRep G W)

/-- Depth $y(\nu)$ of a host-tree node $\nu$ from the root. -/
noncomputable def depth (u : W) : ℕ :=
  treeDepth R.isTree R.root u

/-- Ancestor relation in the host tree of `R`. -/
def IsAncestor (u v : W) : Prop :=
  IsTreeAncestor R.isTree R.root u v

/-- Child relation in the host tree of `R`. -/
def IsChild (p c : W) : Prop :=
  IsTreeChild R.isTree R.root p c

/-- Leaf predicate in the host tree of `R`. -/
def IsLeaf (u : W) : Prop :=
  IsTreeLeaf R.isTree R.root u

/-- The downward path $T(z)$ of vertex `z` in the host tree. -/
def path (z : V) : Set W :=
  treeDownwardPath R.isTree R.root (R.top z) (R.bot z)

/-- Characterization of `RDVRep.depth`. -/
theorem depth_eq (u : W) : R.depth u = treeDepth R.isTree R.root u := by
  rfl

/-- Characterization of `RDVRep.IsAncestor`. -/
theorem isAncestor_iff {u v : W} : R.IsAncestor u v ↔ IsTreeAncestor R.isTree R.root u v := by
  rfl

/-- Characterization of `RDVRep.IsChild`. -/
theorem isChild_iff {p c : W} : R.IsChild p c ↔ IsTreeChild R.isTree R.root p c := by
  rfl

/-- Characterization of `RDVRep.IsLeaf`. -/
theorem isLeaf_iff {u : W} : R.IsLeaf u ↔ IsTreeLeaf R.isTree R.root u := by
  rfl

/-- Characterization of `RDVRep.path`. -/
theorem path_eq (z : V) : R.path z = treeDownwardPath R.isTree R.root (R.top z) (R.bot z) := by
  rfl

/-- Membership characterization for `RDVRep.path`. -/
theorem mem_path_iff {z : V} {u : W} :
    u ∈ R.path z ↔ IsTreeAncestor R.isTree R.root (R.top z) u ∧
      IsTreeAncestor R.isTree R.root u (R.bot z) := by
  rfl

/-- The top node of `z` belongs to its downward path $T(z)$. -/
theorem top_mem_path (z : V) : R.top z ∈ R.path z :=
  ⟨isTreeAncestor_refl R.isTree R.root _, R.top_isAncestor_bot z⟩

/-- The bottom node of `z` belongs to its downward path $T(z)$. -/
theorem bot_mem_path (z : V) : R.bot z ∈ R.path z :=
  ⟨R.top_isAncestor_bot z, isTreeAncestor_refl R.isTree R.root _⟩

/-- Depth monotonicity along a vertex path: $y(t(z)) \le y(b(z))$. -/
theorem depth_top_le_depth_bot (z : V) : R.depth (R.top z) ≤ R.depth (R.bot z) :=
  treeDepth_le_of_isTreeAncestor R.isTree R.root (R.top_isAncestor_bot z)

/-- Closed neighborhood characterization via downward-path intersection:
$w \in N[z] \iff T(z) \cap T(w) \neq \emptyset$. -/
theorem mem_closedNeighborSet_iff_path_inter {z w : V} :
    w ∈ closedNeighborSet G z ↔ ∃ u : W, u ∈ R.path z ∧ u ∈ R.path w := by
  constructor
  · rintro (rfl | hadj)
    · exact ⟨R.top w, R.top_mem_path w, R.top_mem_path w⟩
    · exact ((R.adj_iff z w).mp hadj).2
  · intro hinter
    by_cases hzw : z = w
    · exact Or.inl hzw.symm
    · exact Or.inr ((R.adj_iff z w).mpr ⟨hzw, hinter⟩)

/-- **Fundamental downward-path intersection lemma**: if $y(t(z)) \ge y(t(w))$ and $w \in N[z]$,
then $t(z) \in T(w)$. -/
theorem top_mem_path_of_mem_closedNeighborSet {z w : V}
    (hdepth : R.depth (R.top w) ≤ R.depth (R.top z))
    (hmem : w ∈ closedNeighborSet G z) :
    R.top z ∈ R.path w := by
  obtain ⟨u, huz, huw⟩ := R.mem_closedNeighborSet_iff_path_inter.mp hmem
  have htz_u : IsTreeAncestor R.isTree R.root (R.top z) u := huz.1
  have htw_u : IsTreeAncestor R.isTree R.root (R.top w) u := huw.1
  have hu_bw : IsTreeAncestor R.isTree R.root u (R.bot w) := huw.2
  refine ⟨?_, isTreeAncestor_trans R.isTree R.root htz_u hu_bw⟩
  exact isTreeAncestor_of_isTreeAncestor_of_depth_le R.isTree R.root htw_u htz_u hdepth

/-- **Bottom-up enumeration** (`main.tex:171`): a vertex order $z_1, \dots, z_n$ sorted by
decreasing distance of $t(z)$ to the root. -/
def IsBottomUpOrder {n : ℕ} (order : Fin n ≃ V) : Prop :=
  ∀ i j : Fin n, i ≤ j → R.depth (R.top (order j)) ≤ R.depth (R.top (order i))

/-- Monotonicity of top-node depth along a bottom-up enumeration. -/
theorem IsBottomUpOrder.depth_anti {n : ℕ} {order : Fin n ≃ V} (hord : R.IsBottomUpOrder order)
    {i j : Fin n} (hij : i ≤ j) :
    R.depth (R.top (order j)) ≤ R.depth (R.top (order i)) :=
  hord i j hij

/-- **Nice RDV representation** (`lem:nice`, `main.tex:315-319`): all top nodes are distinct, all
bottom nodes are distinct, every bottom node is a leaf, and no top node is a leaf. -/
structure IsNice : Prop where
  /-- Top nodes are pairwise distinct: $t(z) \neq t(w)$ for $z \neq w$. -/
  top_injective : Function.Injective R.top
  /-- Bottom nodes are pairwise distinct: $b(z) \neq b(w)$ for $z \neq w$. -/
  bot_injective : Function.Injective R.bot
  /-- Every bottom node is a leaf of the host tree. -/
  bot_isLeaf : ∀ z : V, R.IsLeaf (R.bot z)
  /-- No top node is a leaf of the host tree. -/
  top_not_isLeaf : ∀ z : V, ¬ R.IsLeaf (R.top z)

/-- A host tree is a **rooted path** (`sec:interval`, `main.tex:766-769`) iff every node has at
most one child (equivalently, the depth map `R.depth` is injective). -/
def IsPathHost : Prop :=
  ∀ u c₁ c₂ : W, R.IsChild u c₁ → R.IsChild u c₂ → c₁ = c₂

/-- In a path host tree, nodes at equal depth are equal. -/
theorem IsPathHost.eq_of_depth_eq (hpath : R.IsPathHost) {u v : W}
    (hd : R.depth u = R.depth v) : u = v := by
  induction hk : R.depth u generalizing u v with
  | zero =>
    have hu : u = R.root := (treeDepth_eq_zero_iff R.isTree R.root).mp hk
    have hv : v = R.root := (treeDepth_eq_zero_iff R.isTree R.root).mp (hd.symm.trans hk)
    rw [hu, hv]
  | succ k ih =>
    have hu : u ≠ R.root := by
      intro h; subst h; simp [depth] at hk
    have hv : v ≠ R.root := by
      intro h; subst h; simp [depth] at hd hk; omega
    have hpu : R.depth (R.isTree.parent R.root u) = k := by
      have := treeDepth_parent_add_one R.isTree R.root hu
      change R.depth (R.isTree.parent R.root u) + 1 = R.depth u at this
      omega
    have hpv : R.depth (R.isTree.parent R.root v) = k := by
      have := treeDepth_parent_add_one R.isTree R.root hv
      change R.depth (R.isTree.parent R.root v) + 1 = R.depth v at this
      omega
    have hpeq : R.isTree.parent R.root u = R.isTree.parent R.root v :=
      ih (hpu.trans hpv.symm) hpu
    exact hpath (R.isTree.parent R.root u) u v ⟨hu, rfl⟩ ⟨hv, hpeq.symm⟩

/-- In a path host tree, `u` is an ancestor of `v` iff `R.depth u ≤ R.depth v`. -/
theorem IsPathHost.isAncestor_iff_depth_le (hpath : R.IsPathHost) {u v : W} :
    R.IsAncestor u v ↔ R.depth u ≤ R.depth v := by
  constructor
  · exact treeDepth_le_of_isTreeAncestor R.isTree R.root
  · intro hle
    induction hk : R.depth v - R.depth u generalizing v with
    | zero =>
      have hdeq : R.depth u = R.depth v := by omega
      rw [IsPathHost.eq_of_depth_eq R hpath hdeq]
      exact isTreeAncestor_refl R.isTree R.root _
    | succ k ih =>
      have hv : v ≠ R.root := by
        intro h
        rw [h, depth, treeDepth_root] at hk
        omega
      have hdp := treeDepth_parent_add_one R.isTree R.root hv
      change R.depth (R.isTree.parent R.root v) + 1 = R.depth v at hdp
      have hle' : R.depth u ≤ R.depth (R.isTree.parent R.root v) := by omega
      have hanc' := ih hle' (by omega)
      exact (isTreeAncestor_iff_eq_or_parent R.isTree R.root hv).mpr (Or.inr hanc')

/-- In a path host tree, adjacency is exact interval intersection of `[y(t(z)), y(b(z))]`. -/
theorem IsPathHost.mem_closedNeighborSet_iff_interval_inter (hpath : R.IsPathHost) {z w : V} :
    w ∈ closedNeighborSet G z ↔
      R.depth (R.top z) ≤ R.depth (R.bot w) ∧ R.depth (R.top w) ≤ R.depth (R.bot z) := by
  rw [R.mem_closedNeighborSet_iff_path_inter]
  constructor
  · rintro ⟨u, huz, huw⟩
    have h1 := treeDepth_le_of_isTreeAncestor R.isTree R.root huz.1
    have h2 := treeDepth_le_of_isTreeAncestor R.isTree R.root huz.2
    have h3 := treeDepth_le_of_isTreeAncestor R.isTree R.root huw.1
    have h4 := treeDepth_le_of_isTreeAncestor R.isTree R.root huw.2
    exact ⟨le_trans h1 h4, le_trans h3 h2⟩
  · rintro ⟨h1, h2⟩
    rcases le_total (R.depth (R.top z)) (R.depth (R.top w)) with htw | htz
    · refine ⟨R.top w, ?_, R.top_mem_path w⟩
      exact ⟨(hpath.isAncestor_iff_depth_le).mpr htw, (hpath.isAncestor_iff_depth_le).mpr h2⟩
    · refine ⟨R.top z, R.top_mem_path z, ?_⟩
      exact ⟨(hpath.isAncestor_iff_depth_le).mpr htz, (hpath.isAncestor_iff_depth_le).mpr h1⟩

end RDVRep

end RDV

/-! ### 4. Axis-Aligned Segments and Orthogonal Ray Shooting (`main.tex:283-299`, `570-573`) -/

section GeometryPrimitives

/-- A closed horizontal segment $[x_{\min}, x_{\max}] \times \{y\}$ with integer grid endpoints. -/
@[ext]
structure HorizSeg where
  /-- Common $y$-coordinate of the horizontal segment. -/
  y : ℕ
  /-- Left endpoint $x$-coordinate. -/
  xMin : ℕ
  /-- Right endpoint $x$-coordinate. -/
  xMax : ℕ
  /-- Non-emptiness of the $x$-interval. -/
  xMin_le_xMax : xMin ≤ xMax
  deriving DecidableEq

/-- A closed vertical segment $\{x\} \times [y_{\min}, y_{\max}]$ with integer grid endpoints. -/
@[ext]
structure VertSeg where
  /-- Common $x$-coordinate of the vertical segment. -/
  x : ℕ
  /-- Top (minimum $y$) endpoint coordinate (note: $y$ increases top-to-bottom). -/
  yMin : ℕ
  /-- Bottom (maximum $y$) endpoint coordinate. -/
  yMax : ℕ
  /-- Non-emptiness of the $y$-interval. -/
  yMin_le_yMax : yMin ≤ yMax
  deriving DecidableEq

/-- A horizontal segment `h` and a vertical segment `v` intersect iff `v.x ∈ [h.xMin, h.xMax]`
and `h.y ∈ [v.yMin, v.yMax]`. -/
def SegIntersects (h : HorizSeg) (v : VertSeg) : Prop :=
  h.xMin ≤ v.x ∧ v.x ≤ h.xMax ∧ v.yMin ≤ h.y ∧ h.y ≤ v.yMax

instance instDecidableSegIntersects (h : HorizSeg) (v : VertSeg) :
    Decidable (SegIntersects h v) :=
  inferInstanceAs (Decidable (h.xMin ≤ v.x ∧ v.x ≤ h.xMax ∧ v.yMin ≤ h.y ∧ h.y ≤ v.yMax))

/-- Characterization of `SegIntersects`. -/
theorem segIntersects_iff {h : HorizSeg} {v : VertSeg} :
    SegIntersects h v ↔ h.xMin ≤ v.x ∧ v.x ≤ h.xMax ∧ v.yMin ≤ h.y ∧ h.y ≤ v.yMax :=
  Iff.rfl

/-- Two horizontal segments are geometrically disjoint. -/
def HorizDisjoint (h₁ h₂ : HorizSeg) : Prop :=
  h₁.y ≠ h₂.y ∨ h₁.xMax < h₂.xMin ∨ h₂.xMax < h₁.xMin

/-- Symmetry of `HorizDisjoint`. -/
theorem HorizDisjoint.symm {h₁ h₂ : HorizSeg} (h : HorizDisjoint h₁ h₂) :
    HorizDisjoint h₂ h₁ := by
  rcases h with hy | hx | hx
  · exact Or.inl hy.symm
  · exact Or.inr (Or.inr hx)
  · exact Or.inr (Or.inl hx)

/-- Two vertical segments are geometrically disjoint. -/
def VertDisjoint (v₁ v₂ : VertSeg) : Prop :=
  v₁.x ≠ v₂.x ∨ v₁.yMax < v₂.yMin ∨ v₂.yMax < v₁.yMin

/-- Symmetry of `VertDisjoint`. -/
theorem VertDisjoint.symm {v₁ v₂ : VertSeg} (h : VertDisjoint v₁ v₂) :
    VertDisjoint v₂ v₁ := by
  rcases h with hx | hy | hy
  · exact Or.inl hx.symm
  · exact Or.inr (Or.inr hy)
  · exact Or.inr (Or.inl hy)

/-- A downward vertical ray from `(qx, qy)` towards $+\infty$ in $y$ hits horizontal segment `h`. -/
def DownwardRayHits (qx qy : ℕ) (h : HorizSeg) : Prop :=
  h.xMin ≤ qx ∧ qx ≤ h.xMax ∧ qy ≤ h.y

instance instDecidableDownwardRayHits (qx qy : ℕ) (h : HorizSeg) :
    Decidable (DownwardRayHits qx qy h) :=
  inferInstanceAs (Decidable (h.xMin ≤ qx ∧ qx ≤ h.xMax ∧ qy ≤ h.y))

/-- A rightward horizontal ray from `(qx, qy)` towards $+\infty$ in $x$ hits vertical segment
`v`. -/
def RightwardRayHits (qx qy : ℕ) (v : VertSeg) : Prop :=
  v.yMin ≤ qy ∧ qy ≤ v.yMax ∧ qx ≤ v.x

instance instDecidableRightwardRayHits (qx qy : ℕ) (v : VertSeg) :
    Decidable (RightwardRayHits qx qy v) :=
  inferInstanceAs (Decidable (v.yMin ≤ qy ∧ qy ≤ v.yMax ∧ qx ≤ v.x))

/-- Two disjoint horizontal segments hit by the same downward ray have distinct $y$-coordinates. -/
theorem HorizDisjoint.y_ne_of_downwardRayHits {h₁ h₂ : HorizSeg} {qx qy : ℕ}
    (hdisj : HorizDisjoint h₁ h₂)
    (hit₁ : DownwardRayHits qx qy h₁) (hit₂ : DownwardRayHits qx qy h₂) :
    h₁.y ≠ h₂.y := by
  obtain ⟨hx1, hx2, _⟩ := hit₁
  obtain ⟨hx3, hx4, _⟩ := hit₂
  rcases hdisj with hy | hx | hx
  · exact hy
  · omega
  · omega

/-- Two disjoint vertical segments hit by the same rightward ray have distinct $x$-coordinates. -/
theorem VertDisjoint.x_ne_of_rightwardRayHits {v₁ v₂ : VertSeg} {qx qy : ℕ}
    (hdisj : VertDisjoint v₁ v₂)
    (hit₁ : RightwardRayHits qx qy v₁) (hit₂ : RightwardRayHits qx qy v₂) :
    v₁.x ≠ v₂.x := by
  obtain ⟨hy1, hy2, _⟩ := hit₁
  obtain ⟨hy3, hy4, _⟩ := hit₂
  rcases hdisj with hx | hy | hy
  · exact hx
  · omega
  · omega

/-- Characterization of `DownwardRayHits`. -/
theorem downwardRayHits_iff {qx qy : ℕ} {h : HorizSeg} :
    DownwardRayHits qx qy h ↔ h.xMin ≤ qx ∧ qx ≤ h.xMax ∧ qy ≤ h.y := by
  rfl

/-- Characterization of `RightwardRayHits`. -/
theorem rightwardRayHits_iff {qx qy : ℕ} {v : VertSeg} :
    RightwardRayHits qx qy v ↔ v.yMin ≤ qy ∧ qy ≤ v.yMax ∧ qx ≤ v.x := by
  rfl

/-- Characterization of `HorizDisjoint`. -/
theorem horizDisjoint_iff {h₁ h₂ : HorizSeg} :
    HorizDisjoint h₁ h₂ ↔ h₁.y ≠ h₂.y ∨ h₁.xMax < h₂.xMin ∨ h₂.xMax < h₁.xMin := by
  rfl

/-- Characterization of `VertDisjoint`. -/
theorem vertDisjoint_iff {v₁ v₂ : VertSeg} :
    VertDisjoint v₁ v₂ ↔ v₁.x ≠ v₂.x ∨ v₁.yMax < v₂.yMin ∨ v₂.yMax < v₁.yMin := by
  rfl

/-- Characterization of `RDVRep.IsBottomUpOrder`. -/
theorem RDVRep.isBottomUpOrder_iff {V : Type u} {W : Type v} {G : SimpleGraph V} (R : RDVRep G W)
    {n : ℕ} {order : Fin n ≃ V} :
    R.IsBottomUpOrder order ↔
      ∀ i j : Fin n, i ≤ j → R.depth (R.top (order j)) ≤ R.depth (R.top (order i)) := by
  rfl

/-- Characterization of `RDVRep.IsPathHost`. -/
theorem RDVRep.isPathHost_iff {V : Type u} {W : Type v} {G : SimpleGraph V} (R : RDVRep G W) :
    R.IsPathHost ↔ ∀ u c₁ c₂ : W, R.IsChild u c₁ → R.IsChild u c₂ → c₁ = c₂ := by
  rfl

end GeometryPrimitives

end Papers.arxiv_2601_04626
