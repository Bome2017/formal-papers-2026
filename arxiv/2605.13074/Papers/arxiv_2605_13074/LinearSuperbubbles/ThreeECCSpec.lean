module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Schmidt, Juha Harviainen,
   Corentin Moumard, Aleksandr Politov, Francisco Sena, Alexandru I. Tomescu, "Computing
   Ultrabubbles in Linear Time by Reduction to Weak Superbubbles in the Double Covering Graph",
   arXiv:2605.13074, https://arxiv.org/abs/2605.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Linear-Time 3-Edge-Connected Component Decomposition on 2-Edge-Connected Multigraphs

Pure mathematical specification and correctness proof for Engine 3a of the linear-time weak
superbubble algorithm (`lem:linear-superbubbles`, `main.tex:704-707`): decomposing a finite
2-edge-connected loopless undirected multigraph `U : MultiGraph` into its exact 3-edge-connected
components (`ThreeEdgeConn U`) in `O(n + m)` time via Tsin's single-DFS absorb-eject algorithm.

## Main definitions

* `Papers.«arxiv-2605.13074».MultiGraph`: finite edge-indexed loopless undirected multigraph.
* `Papers.«arxiv-2605.13074».MultiGraph.ReachWithout`,
  `Papers.«arxiv-2605.13074».MultiGraph.IsTwoEdgeConnected`,
  `Papers.«arxiv-2605.13074».MultiGraph.ThreeEdgeConn`: edge-deletion reachability,
  2-edge-connectivity, and 3-edge-connectivity equivalence relation.
* `Papers.«arxiv-2605.13074».IsTwoEdgeCut`: 2-edge-cut predicate on a 2-edge-connected multigraph.
* `Papers.«arxiv-2605.13074».DFSTree`: DFS spanning tree specification (`tin`, `tout`, `parent`,
  `parentEdge`, no cross-edges).

## Main results

* `Papers.«arxiv-2605.13074».threeEdgeConn_iff_forall_cut`: `ThreeEdgeConn U u v` iff no
  2-edge-cut separates `u` and `v`.
* `Papers.«arxiv-2605.13074».twoEdgeCut_classification`: every 2-edge-cut in a 2-edge-connected
  multigraph is either Type I (`parentEdge v` + unique outgoing back-edge) or Type II
  (`parentEdge v` + `parentEdge w` with `w ∈ T_v \ {v}` and `outBackEdges T v = outBackEdges T w`).

See `TsinSpec` and `TsinCorrectness` for Tsin's reverse-preorder absorb-eject 3-ECC decomposition
(`TsinState`, `tsinStep`, `tsinRoot`, and `tsinRoot_eq_iff_threeEdgeConn`).
-/

public section

namespace Papers.arxiv_2605_13074

/-- Finite edge-indexed loopless undirected multigraph on `Fin n` with `m` undirected edges. -/
structure MultiGraph where
  /-- Number of vertices. -/
  n : ℕ
  /-- Number of undirected edges. -/
  m : ℕ
  /-- First endpoint of edge `e`. -/
  ep1 : Fin m → Fin n
  /-- Second endpoint of edge `e`. -/
  ep2 : Fin m → Fin n
  /-- No self-loops. -/
  no_loop : ∀ e : Fin m, ep1 e ≠ ep2 e

namespace MultiGraph

/-- Edge `e` joins `u` and `v` (in either orientation). -/
@[expose] def Joins (U : MultiGraph) (e : Fin U.m) (u v : Fin U.n) : Prop :=
  (U.ep1 e = u ∧ U.ep2 e = v) ∨ (U.ep1 e = v ∧ U.ep2 e = u)

theorem joins_iff (U : MultiGraph) (e : Fin U.m) (u v : Fin U.n) :
    U.Joins e u v ↔ (U.ep1 e = u ∧ U.ep2 e = v) ∨ (U.ep1 e = v ∧ U.ep2 e = u) := Iff.rfl

theorem joins_symm {U : MultiGraph} {e : Fin U.m} {u v : Fin U.n} (h : U.Joins e u v) :
    U.Joins e v u := h.symm

/-- Adjacency in `U` avoiding edge set `S`. -/
@[expose] def AdjWithout (U : MultiGraph) (S : Finset (Fin U.m)) (u v : Fin U.n) : Prop :=
  ∃ e : Fin U.m, e ∉ S ∧ U.Joins e u v

theorem adjWithout_symm {U : MultiGraph} {S : Finset (Fin U.m)} {u v : Fin U.n}
    (h : U.AdjWithout S u v) : U.AdjWithout S v u := by
  obtain ⟨e, he, hj⟩ := h; exact ⟨e, he, hj.symm⟩

/-- Reachability in `U` avoiding edge set `S`. -/
@[expose] def ReachWithout (U : MultiGraph) (S : Finset (Fin U.m)) (u v : Fin U.n) : Prop :=
  Relation.ReflTransGen (U.AdjWithout S) u v

theorem reachWithout_refl (U : MultiGraph) (S : Finset (Fin U.m)) (u : Fin U.n) :
    U.ReachWithout S u u := .refl

theorem reachWithout_symm {U : MultiGraph} {S : Finset (Fin U.m)} {u v : Fin U.n}
    (h : U.ReachWithout S u v) : U.ReachWithout S v u := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact .head (adjWithout_symm hbc) ih

theorem reachWithout_trans {U : MultiGraph} {S : Finset (Fin U.m)} {u v w : Fin U.n}
    (h1 : U.ReachWithout S u v) (h2 : U.ReachWithout S v w) : U.ReachWithout S u w :=
  h1.trans h2

theorem reachWithout_mono {U : MultiGraph} {S T : Finset (Fin U.m)} (hST : S ⊆ T)
    {u v : Fin U.n} (h : U.ReachWithout T u v) : U.ReachWithout S u v := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih =>
    obtain ⟨e, he, hj⟩ := hbc
    exact ih.tail ⟨e, fun hS => he (hST hS), hj⟩

/-- `U` is 2-edge-connected: deleting any single edge leaves every pair of vertices connected. -/
@[expose] def IsTwoEdgeConnected (U : MultiGraph) : Prop :=
  ∀ (e : Fin U.m) (u v : Fin U.n), U.ReachWithout {e} u v

/-- `u` and `v` are 3-edge-connected in `U`: deleting any two edges leaves `u` and `v` connected.
-/
@[expose] def ThreeEdgeConn (U : MultiGraph) (u v : Fin U.n) : Prop :=
  ∀ e₁ e₂ : Fin U.m, U.ReachWithout {e₁, e₂} u v

theorem threeEdgeConn_refl (U : MultiGraph) (u : Fin U.n) : U.ThreeEdgeConn u u :=
  fun _ _ => .refl

theorem threeEdgeConn_symm {U : MultiGraph} {u v : Fin U.n} (h : U.ThreeEdgeConn u v) :
    U.ThreeEdgeConn v u := fun e₁ e₂ => reachWithout_symm (h e₁ e₂)

theorem threeEdgeConn_trans {U : MultiGraph} {u v w : Fin U.n}
    (h1 : U.ThreeEdgeConn u v) (h2 : U.ThreeEdgeConn v w) : U.ThreeEdgeConn u w :=
  fun e₁ e₂ => (h1 e₁ e₂).trans (h2 e₁ e₂)

/-- Edge `e` crosses cut `A` (exactly one endpoint in `A`). -/
@[expose] def Crosses (U : MultiGraph) (A : Finset (Fin U.n)) (e : Fin U.m) : Prop :=
  (U.ep1 e ∈ A ∧ U.ep2 e ∉ A) ∨ (U.ep1 e ∉ A ∧ U.ep2 e ∈ A)

theorem crosses_iff (U : MultiGraph) (A : Finset (Fin U.n)) (e : Fin U.m) :
    U.Crosses A e ↔ (U.ep1 e ∈ A ∧ U.ep2 e ∉ A) ∨ (U.ep1 e ∉ A ∧ U.ep2 e ∈ A) := Iff.rfl

/-- Any walk starting in `A` and ending outside `A` uses an edge crossing `A`. -/
theorem exists_crossing_of_reachWithout {U : MultiGraph} {S : Finset (Fin U.m)}
    {A : Finset (Fin U.n)} {u v : Fin U.n} (h : U.ReachWithout S u v)
    (hu : u ∈ A) (hv : v ∉ A) :
    ∃ e : Fin U.m, e ∉ S ∧ U.Crosses A e := by
  induction h with
  | refl => exact absurd hu hv
  | @tail b c _ hbc ih =>
    by_cases hb : b ∈ A
    · obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hbc
      · exact ⟨e, he, Or.inl ⟨hb, hv⟩⟩
      · exact ⟨e, he, Or.inr ⟨hv, hb⟩⟩
    · exact ih hb

end MultiGraph

/-- `{e₁, e₂}` is a 2-edge-cut of `U` with side `A`: `A` is nonempty and proper, `e₁ ≠ e₂`, and
the edges crossing `A` are precisely `e₁` and `e₂`. -/
@[expose] def IsTwoEdgeCut (U : MultiGraph) (e₁ e₂ : Fin U.m) (A : Finset (Fin U.n)) : Prop :=
  A.Nonempty ∧ A ≠ Finset.univ ∧ e₁ ≠ e₂ ∧
  ∀ e : Fin U.m, U.Crosses A e ↔ (e = e₁ ∨ e = e₂)

/-- `u` and `v` are 3-edge-connected in a 2-edge-connected multigraph iff no 2-edge-cut separates
them. -/
theorem threeEdgeConn_iff_forall_cut {U : MultiGraph} (h2 : U.IsTwoEdgeConnected)
    (u v : Fin U.n) :
    U.ThreeEdgeConn u v ↔ ∀ e₁ e₂ A, IsTwoEdgeCut U e₁ e₂ A → (u ∈ A ↔ v ∈ A) := by
  classical
  constructor
  · intro h3 e₁ e₂ A hcut
    constructor
    · intro hu
      by_contra hv
      obtain ⟨e, he_not, hcr⟩ := U.exists_crossing_of_reachWithout (h3 e₁ e₂) hu hv
      rcases (hcut.2.2.2 e).mp hcr with rfl | rfl <;> simp at he_not
    · intro hv
      by_contra hu
      obtain ⟨e, he_not, hcr⟩ :=
        U.exists_crossing_of_reachWithout (U.reachWithout_symm (h3 e₁ e₂)) hv hu
      rcases (hcut.2.2.2 e).mp hcr with rfl | rfl <;> simp at he_not
  · intro hall e₁ e₂
    by_contra hnot
    let A : Finset (Fin U.n) := Finset.univ.filter fun x => U.ReachWithout {e₁, e₂} u x
    have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
    have hvA : v ∉ A := fun h => hnot (Finset.mem_filter.mp h).2
    have hcr_sub : ∀ e, U.Crosses A e → e = e₁ ∨ e = e₂ := by
      intro e hcr
      by_contra hne
      push Not at hne
      have he_not : e ∉ ({e₁, e₂} : Finset (Fin U.m)) := by simp [hne.1, hne.2]
      rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hr : U.ReachWithout {e₁, e₂} u (U.ep2 e) :=
          (Finset.mem_filter.mp h1).2.tail ⟨e, he_not, Or.inl ⟨rfl, rfl⟩⟩
        exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
      · have hr : U.ReachWithout {e₁, e₂} u (U.ep1 e) :=
          (Finset.mem_filter.mp h2).2.tail ⟨e, he_not, Or.inr ⟨rfl, rfl⟩⟩
        exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
    obtain ⟨e', he'_ne, hcr'⟩ := U.exists_crossing_of_reachWithout (h2 e₁ u v) huA hvA
    have he'_eq : e' = e₂ := (hcr_sub e' hcr').resolve_left (by simpa using he'_ne)
    have hne12 : e₁ ≠ e₂ := fun h => by
      subst h; exact he'_ne (Finset.mem_singleton.mpr he'_eq)
    have hcr2 : U.Crosses A e₂ := he'_eq ▸ hcr'
    obtain ⟨e'', he''_ne, hcr''⟩ := U.exists_crossing_of_reachWithout (h2 e₂ u v) huA hvA
    have he''_eq : e'' = e₁ := (hcr_sub e'' hcr'').resolve_right (by simpa using he''_ne)
    have hcr1 : U.Crosses A e₁ := he''_eq ▸ hcr''
    have hcut : IsTwoEdgeCut U e₁ e₂ A :=
      ⟨⟨u, huA⟩, fun h => hvA (h ▸ Finset.mem_univ v), hne12, fun e =>
        ⟨hcr_sub e, fun h => h.elim (· ▸ hcr1) (· ▸ hcr2)⟩⟩
    exact hvA ((hall e₁ e₂ A hcut).mp huA)

/-! ### DFS spanning tree and Type I / Type II 2-edge-cut classification -/

/-- A DFS spanning tree `T` of a connected loopless multigraph `U`. -/
structure DFSTree (U : MultiGraph) where
  /-- Root vertex of the DFS tree. -/
  root : Fin U.n
  /-- Discovery time (`0`-indexed bijection `Fin U.n → ℕ` with image `{0, …, U.n - 1}`). -/
  tin : Fin U.n → ℕ
  /-- Exit time (subtree interval `[tin v, tout v)`). -/
  tout : Fin U.n → ℕ
  /-- Parent vertex (`parent root = root`). -/
  parent : Fin U.n → Fin U.n
  /-- Tree edge connecting `parent v` and `v` (for `v ≠ root`). -/
  parentEdge : Fin U.n → Fin U.m
  /-- Discovery time of `root` is `0`. -/
  tin_root : tin root = 0
  /-- Discovery times lie in `< U.n`. -/
  tin_lt : ∀ v, tin v < U.n
  /-- Discovery times are injective. -/
  tin_inj : Function.Injective tin
  /-- Subtree intervals are nonempty and bounded by `U.n`. -/
  tin_lt_tout : ∀ v, tin v < tout v ∧ tout v ≤ U.n
  /-- `root` covers all vertices. -/
  tout_root : tout root = U.n
  /-- Parent has strictly smaller `tin` and strictly encloses child's interval. -/
  parent_props : ∀ v, v ≠ root →
    tin (parent v) < tin v ∧ tout v ≤ tout (parent v) ∧
    U.Joins (parentEdge v) (parent v) v
  /-- Subtree intervals are laminar (nested or disjoint). -/
  laminar : ∀ u v, (tin u ≤ tin v ∧ tin v < tout u) → tout v ≤ tout u
  /-- Every non-root vertex's subtree equals the reflexive-transitive closure of `parent`. -/
  parent_step_in : ∀ u v, v ≠ root → tin u ≤ tin v → tin v < tout u → u ≠ v →
    tin u ≤ tin (parent v) ∧ tin (parent v) < tout u
  /-- Tree edges of distinct non-root vertices are distinct. -/
  parentEdge_inj : ∀ u v, u ≠ root → v ≠ root → parentEdge u = parentEdge v → u = v
  /-- **DFS no-cross-edge property:** every edge of `U` connects an ancestor and descendant. -/
  no_cross : ∀ e : Fin U.m,
    (tin (U.ep1 e) ≤ tin (U.ep2 e) ∧ tin (U.ep2 e) < tout (U.ep1 e)) ∨
    (tin (U.ep2 e) ≤ tin (U.ep1 e) ∧ tin (U.ep1 e) < tout (U.ep2 e))

namespace DFSTree

/-- `x` lies in the DFS subtree rooted at `v`. -/
@[expose] def InSubtree {U : MultiGraph} (T : DFSTree U) (v x : Fin U.n) : Prop :=
  T.tin v ≤ T.tin x ∧ T.tin x < T.tout v

theorem inSubtree_iff {U : MultiGraph} (T : DFSTree U) (v x : Fin U.n) :
    T.InSubtree v x ↔ T.tin v ≤ T.tin x ∧ T.tin x < T.tout v := Iff.rfl

instance {U : MultiGraph} (T : DFSTree U) (v x : Fin U.n) : Decidable (T.InSubtree v x) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Subtree vertex set `T_v`. -/
def subtree {U : MultiGraph} (T : DFSTree U) (v : Fin U.n) : Finset (Fin U.n) :=
  Finset.univ.filter fun x => T.InSubtree v x

theorem mem_subtree_iff {U : MultiGraph} (T : DFSTree U) (v x : Fin U.n) :
    x ∈ T.subtree v ↔ T.InSubtree v x := by
  simp [subtree]

theorem self_mem_subtree {U : MultiGraph} (T : DFSTree U) (v : Fin U.n) :
    v ∈ T.subtree v :=
  (T.mem_subtree_iff v v).mpr ⟨le_rfl, (T.tin_lt_tout v).1⟩

theorem subtree_subset_of_mem {U : MultiGraph} (T : DFSTree U) {u v : Fin U.n}
    (h : v ∈ T.subtree u) : T.subtree v ⊆ T.subtree u := by
  intro x hx
  rw [mem_subtree_iff] at h hx ⊢
  have ht := T.laminar u v h
  exact ⟨le_trans h.1 hx.1, lt_of_lt_of_le hx.2 ht⟩

theorem subtree_disjoint_or_nested {U : MultiGraph} (T : DFSTree U) (u v : Fin U.n) :
    Disjoint (T.subtree u) (T.subtree v) ∨
      T.subtree u ⊆ T.subtree v ∨ T.subtree v ⊆ T.subtree u := by
  by_cases h1 : T.InSubtree u v
  · exact Or.inr (Or.inr (T.subtree_subset_of_mem ((T.mem_subtree_iff u v).mpr h1)))
  · by_cases h2 : T.InSubtree v u
    · exact Or.inr (Or.inl (T.subtree_subset_of_mem ((T.mem_subtree_iff v u).mpr h2)))
    · left
      rw [Finset.disjoint_left]
      intro x hxu hxv
      rw [mem_subtree_iff] at hxu hxv
      rcases le_total (T.tin u) (T.tin v) with huv | hvu
      · exact h1 ⟨huv, lt_of_le_of_lt hxv.1 hxu.2⟩
      · exact h2 ⟨hvu, lt_of_le_of_lt hxu.1 hxv.2⟩

/-- `e` is a tree edge of `T`. -/
@[expose] def IsTreeEdge {U : MultiGraph} (T : DFSTree U) (e : Fin U.m) : Prop :=
  ∃ v : Fin U.n, v ≠ T.root ∧ T.parentEdge v = e

theorem isTreeEdge_iff {U : MultiGraph} (T : DFSTree U) (e : Fin U.m) :
    T.IsTreeEdge e ↔ ∃ v : Fin U.n, v ≠ T.root ∧ T.parentEdge v = e := Iff.rfl

/-- Outgoing non-tree (back) edges leaving `T_v` to `V \ T_v`. -/
noncomputable def outBackEdges {U : MultiGraph} (T : DFSTree U) (v : Fin U.n) :
    Finset (Fin U.m) := by
  classical
  exact Finset.univ.filter fun e => ¬T.IsTreeEdge e ∧ U.Crosses (T.subtree v) e

theorem mem_outBackEdges {U : MultiGraph} (T : DFSTree U) (v : Fin U.n) (e : Fin U.m) :
    e ∈ T.outBackEdges v ↔ ¬T.IsTreeEdge e ∧ U.Crosses (T.subtree v) e := by
  classical
  simp [outBackEdges]

/-- Every tree edge `parentEdge w` crosses `T_v` iff `w = v`. -/
theorem parentEdge_crosses_subtree_iff {U : MultiGraph} (T : DFSTree U) {v w : Fin U.n}
    (hw : w ≠ T.root) :
    U.Crosses (T.subtree v) (T.parentEdge w) ↔ w = v := by
  have hp := T.parent_props w hw
  have hcp : ∀ a b, U.Joins (T.parentEdge w) a b →
      (U.Crosses (T.subtree v) (T.parentEdge w) ↔
        (a ∈ T.subtree v ∧ b ∉ T.subtree v) ∨ (a ∉ T.subtree v ∧ b ∈ T.subtree v)) := by
    intro a b hab
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [MultiGraph.Crosses, h1, h2]
    · simp [MultiGraph.Crosses, h1, h2, or_comm, and_comm]
  rw [hcp _ _ hp.2.2, mem_subtree_iff, mem_subtree_iff]
  constructor
  · rintro (⟨hpar, hnotw⟩ | ⟨hnotpar, hw_in⟩)
    · exfalso
      have ht := T.laminar v (T.parent w) hpar
      exact hnotw ⟨le_trans hpar.1 (Nat.le_of_lt hp.1),
        lt_of_lt_of_le (T.tin_lt_tout w).1 (le_trans hp.2.1 ht)⟩
    · by_contra hne
      exact hnotpar (T.parent_step_in v w hw hw_in.1 hw_in.2 (Ne.symm hne))
  · rintro rfl
    refine Or.inr ⟨fun hpar => ?_, ⟨le_rfl, (T.tin_lt_tout w).1⟩⟩
    exact Nat.not_lt_of_ge hpar.1 hp.1

/-- Connectedness of `T_v` using only tree edges strictly inside `T_v`. -/
theorem reach_in_subtree {U : MultiGraph} (T : DFSTree U) (v : Fin U.n)
    {S : Finset (Fin U.m)} (hS : ∀ w : Fin U.n, w ≠ T.root → w ∈ T.subtree v → w ≠ v →
      T.parentEdge w ∉ S) :
    ∀ x ∈ T.subtree v, U.ReachWithout S x v := by
  intro x hx
  suffices ∀ d (y : Fin U.n), y ∈ T.subtree v → T.tin y - T.tin v ≤ d → U.ReachWithout S y v from
    this (T.tin x - T.tin v) x hx le_rfl
  intro d
  induction d with
  | zero =>
    intro y hy hd
    rw [mem_subtree_iff, InSubtree] at hy
    have heq : y = v := T.tin_inj (by omega)
    subst heq; exact .refl
  | succ d ih =>
    intro y hy hd
    by_cases hyv : y = v
    · subst hyv; exact .refl
    · have hy_ne_r : y ≠ T.root := by
        intro hr; subst hr
        rw [mem_subtree_iff, InSubtree] at hy
        have := T.tin_root; have := T.tin_lt v
        have hvv : v = T.root := T.tin_inj (by omega)
        exact hyv hvv.symm
      have hp := T.parent_props y hy_ne_r
      rw [mem_subtree_iff, InSubtree] at hy
      have hpar_in : T.parent y ∈ T.subtree v :=
        (T.mem_subtree_iff v _).mpr (T.parent_step_in v y hy_ne_r hy.1 hy.2 (Ne.symm hyv))
      have hstep : U.AdjWithout S y (T.parent y) :=
        ⟨T.parentEdge y, hS y hy_ne_r ((T.mem_subtree_iff v y).mpr hy) hyv, hp.2.2.symm⟩
      exact .head hstep (ih (T.parent y) hpar_in (by
        rw [mem_subtree_iff, InSubtree] at hpar_in; omega))

/-- Connectedness of `V \ T_v` to `T.root` using only tree edges outside `T_v`. -/
theorem reach_outside_subtree {U : MultiGraph} (T : DFSTree U) (v : Fin U.n)
    {S : Finset (Fin U.m)} (hS : ∀ w : Fin U.n, w ≠ T.root → w ∉ T.subtree v →
      T.parentEdge w ∉ S) :
    ∀ x ∉ T.subtree v, U.ReachWithout S x T.root := by
  intro x hx
  suffices ∀ d (y : Fin U.n), y ∉ T.subtree v → T.tin y ≤ d → U.ReachWithout S y T.root from
    this (T.tin x) x hx le_rfl
  intro d
  induction d with
  | zero =>
    intro y _ hd
    have heq : y = T.root := T.tin_inj (by rw [T.tin_root]; omega)
    subst heq; exact .refl
  | succ d ih =>
    intro y hy hd
    by_cases hyr : y = T.root
    · subst hyr; exact .refl
    · have hp := T.parent_props y hyr
      have hpar_not : T.parent y ∉ T.subtree v := by
        intro hpar_in
        rw [mem_subtree_iff] at hpar_in
        have ht := T.laminar v (T.parent y) hpar_in
        exact hy ((T.mem_subtree_iff v y).mpr
          ⟨le_trans hpar_in.1 (Nat.le_of_lt hp.1),
            lt_of_lt_of_le (T.tin_lt_tout y).1 (le_trans hp.2.1 ht)⟩)
      have hstep : U.AdjWithout S y (T.parent y) := ⟨T.parentEdge y, hS y hyr hy, hp.2.2.symm⟩
      exact .head hstep (ih (T.parent y) hpar_not (by omega))

end DFSTree

/-- **Tree-Cut Classification Theorem (Tarjan / Tsin):**
In any DFS tree `T` of a 2-edge-connected loopless multigraph `U`, every 2-edge-cut `{e₁, e₂}`
with side `A` avoiding `T.root` is either:
- **Type I**: one edge is `T.parentEdge v` (`v ≠ T.root`), the other is the unique edge in
  `T.outBackEdges v`, and `A = T.subtree v`, OR
- **Type II**: `{e₁, e₂} = {T.parentEdge v, T.parentEdge w}` with `v ≠ T.root`, `w ∈ T.subtree v`,
  `w ≠ v`, `T.outBackEdges v = T.outBackEdges w`, and `A = T.subtree v \ T.subtree w`. -/
theorem twoEdgeCut_classification {U : MultiGraph} (h2 : U.IsTwoEdgeConnected) (T : DFSTree U)
    {e₁ e₂ : Fin U.m} {A : Finset (Fin U.n)} (hcut : IsTwoEdgeCut U e₁ e₂ A)
    (hroot : T.root ∉ A) :
    (∃ v : Fin U.n, v ≠ T.root ∧ ∃ b : Fin U.m,
      ((e₁ = T.parentEdge v ∧ e₂ = b) ∨ (e₁ = b ∧ e₂ = T.parentEdge v)) ∧
      T.outBackEdges v = {b} ∧ A = T.subtree v) ∨
    (∃ v w : Fin U.n, v ≠ T.root ∧ w ≠ T.root ∧ w ∈ T.subtree v ∧ w ≠ v ∧
      ((e₁ = T.parentEdge v ∧ e₂ = T.parentEdge w) ∨
       (e₁ = T.parentEdge w ∧ e₂ = T.parentEdge v)) ∧
      T.outBackEdges v = T.outBackEdges w ∧ A = T.subtree v \ T.subtree w) := by
  classical
  -- At least one of `{e₁, e₂}` must be a tree edge (otherwise `T` connects `A` to `T.root`).
  have htree_exists : T.IsTreeEdge e₁ ∨ T.IsTreeEdge e₂ := by
    by_contra hnot
    push Not at hnot
    obtain ⟨u, huA⟩ := hcut.1
    have hreach : U.ReachWithout {e₁, e₂} u T.root := by
      have hall : ∀ d (y : Fin U.n), T.tin y ≤ d → U.ReachWithout {e₁, e₂} y T.root := by
        intro d
        induction d with
        | zero =>
          intro y hd
          have heq : y = T.root := T.tin_inj (by rw [T.tin_root]; omega)
          subst heq; exact .refl
        | succ d ih =>
          intro y hd
          by_cases hyr : y = T.root
          · subst hyr; exact .refl
          · have hp := T.parent_props y hyr
            have hne : T.parentEdge y ∉ ({e₁, e₂} : Finset (Fin U.m)) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => hnot.1 ⟨y, hyr, h⟩, fun h => hnot.2 ⟨y, hyr, h⟩⟩
            exact .head ⟨T.parentEdge y, hne, hp.2.2.symm⟩ (ih (T.parent y) (by omega))
      exact hall (T.tin u) u le_rfl
    obtain ⟨e, he_not, hcr⟩ := U.exists_crossing_of_reachWithout hreach huA hroot
    rcases (hcut.2.2.2 e).mp hcr with rfl | rfl <;> simp at he_not
  -- Helper: if `e_t = T.parentEdge v` is the ONLY tree edge in `{e₁, e₂}`, then `A = T.subtree v`.
  have htype1 : ∀ (v : Fin U.n) (hv : v ≠ T.root) (b : Fin U.m),
      ¬T.IsTreeEdge b →
      ((e₁ = T.parentEdge v ∧ e₂ = b) ∨ (e₁ = b ∧ e₂ = T.parentEdge v)) →
      T.outBackEdges v = {b} ∧ A = T.subtree v := by
    intro v hv b hnb hpair
    have hS_eq : ({e₁, e₂} : Finset (Fin U.m)) = {T.parentEdge v, b} := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · ext x; simp [or_comm]
    have h_in_conn : ∀ x ∈ T.subtree v, U.ReachWithout {e₁, e₂} x v :=
      T.reach_in_subtree v fun w hw _ hwv => by
        rw [hS_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hwv (T.parentEdge_inj w v hw hv h), fun h => hnb ⟨w, hw, h⟩⟩
    have h_out_conn : ∀ x ∉ T.subtree v, U.ReachWithout {e₁, e₂} x T.root :=
      T.reach_outside_subtree v fun w hw hw_not => by
        rw [hS_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hw_not ((T.parentEdge_inj w v hw hv h).symm ▸ T.self_mem_subtree v),
          fun h => hnb ⟨w, hw, h⟩⟩
    have hnot_in_A : ∀ x ∉ T.subtree v, x ∉ A := fun x hx hxA => by
      obtain ⟨e, he_not, hcr⟩ := U.exists_crossing_of_reachWithout (h_out_conn x hx) hxA hroot
      rcases (hcut.2.2.2 e).mp hcr with rfl | rfl <;> simp at he_not
    have hvA : v ∈ A := by
      obtain ⟨u, huA⟩ := hcut.1
      have hu_sub : u ∈ T.subtree v := by
        by_contra hnu; exact hnot_in_A u hnu huA
      by_contra hnv
      obtain ⟨e, he_not, hcr⟩ := U.exists_crossing_of_reachWithout (h_in_conn u hu_sub) huA hnv
      rcases (hcut.2.2.2 e).mp hcr with rfl | rfl <;> simp at he_not
    have hA_eq : A = T.subtree v := by
      ext x
      constructor
      · intro hxA; by_contra hnx; exact hnot_in_A x hnx hxA
      · intro hxsub; by_contra hnxA
        obtain ⟨e, he_not, hcr⟩ :=
          U.exists_crossing_of_reachWithout (U.reachWithout_symm (h_in_conn x hxsub)) hvA hnxA
        rcases (hcut.2.2.2 e).mp hcr with rfl | rfl <;> simp at he_not
    refine ⟨?_, hA_eq⟩
    ext e
    simp only [DFSTree.outBackEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    rw [← hA_eq, hcut.2.2.2 e]
    constructor
    · rintro ⟨hnt, rfl | rfl⟩
      · rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd ⟨v, hv, h1.symm⟩ hnt
        · exact h1
      · rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2
        · exact absurd ⟨v, hv, h2.symm⟩ hnt
    · rintro rfl
      refine ⟨hnb, ?_⟩
      rcases hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact Or.inr rfl
      · exact Or.inl rfl
  by_cases ht1 : T.IsTreeEdge e₁
  · by_cases ht2 : T.IsTreeEdge e₂
    · -- Both `e₁` and `e₂` are tree edges!
      obtain ⟨u₁, hu₁, rfl⟩ := ht1
      obtain ⟨u₂, hu₂, rfl⟩ := ht2
      have hne_u : u₁ ≠ u₂ := fun h => hcut.2.2.1 (congrArg T.parentEdge h)
      -- Helper for nested case `w ∈ T.subtree v` (`w ≠ v`).
      have hnested : ∀ (v w : Fin U.n) (hv : v ≠ T.root) (hw : w ≠ T.root),
          w ∈ T.subtree v → w ≠ v →
          ((T.parentEdge u₁ = T.parentEdge v ∧ T.parentEdge u₂ = T.parentEdge w) ∨
           (T.parentEdge u₁ = T.parentEdge w ∧ T.parentEdge u₂ = T.parentEdge v)) →
          T.outBackEdges v = T.outBackEdges w ∧ A = T.subtree v \ T.subtree w := by
        intro v w hv hw hwv hwv_ne hpair
        have hS_eq : ({T.parentEdge u₁, T.parentEdge u₂} : Finset (Fin U.m)) =
            {T.parentEdge v, T.parentEdge w} := by
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2]; ext x; simp [or_comm]
        have h_out : ∀ x ∉ T.subtree v,
            U.ReachWithout {T.parentEdge u₁, T.parentEdge u₂} x T.root :=
          T.reach_outside_subtree v fun z hz hz_not => by
            rw [hS_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hz_not ((T.parentEdge_inj z v hz hv h).symm ▸ T.self_mem_subtree v),
              fun h => hz_not ((T.parentEdge_inj z w hz hw h).symm ▸ hwv)⟩
        have h_low : ∀ x ∈ T.subtree w, U.ReachWithout {T.parentEdge u₁, T.parentEdge u₂} x w :=
          T.reach_in_subtree w fun z hz hz_sub hzw => by
            rw [hS_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨fun h => ?_, fun h => hzw (T.parentEdge_inj z w hz hw h)⟩
            have hzv := T.parentEdge_inj z v hz hv h
            rw [hzv] at hz_sub
            have h1 := (T.mem_subtree_iff v w).mp hwv
            have h2 := (T.mem_subtree_iff w v).mp hz_sub
            exact hwv_ne (T.tin_inj (le_antisymm h2.1 h1.1))
        have h_mid : ∀ x ∈ T.subtree v \ T.subtree w,
            U.ReachWithout {T.parentEdge u₁, T.parentEdge u₂} x v := by
          intro x hx
          suffices ∀ d (y : Fin U.n), y ∈ T.subtree v \ T.subtree w → T.tin y - T.tin v ≤ d →
              U.ReachWithout {T.parentEdge u₁, T.parentEdge u₂} y v from
            this (T.tin x - T.tin v) x hx le_rfl
          intro d
          induction d with
          | zero =>
            intro y hy hd
            have hy1 := (T.mem_subtree_iff v y).mp (Finset.mem_sdiff.mp hy).1
            unfold DFSTree.InSubtree at hy1
            have heq : y = v := T.tin_inj (by omega)
            subst heq; exact .refl
          | succ d ih =>
            intro y hy hd
            by_cases hyv : y = v
            · subst hyv; exact .refl
            · obtain ⟨hyv_in, hyw_not⟩ := Finset.mem_sdiff.mp hy
              have hy_ne_r : y ≠ T.root := fun h => by
                subst h; have h1 := (T.mem_subtree_iff v T.root).mp hyv_in
                unfold DFSTree.InSubtree at h1
                have := T.tin_root; exact hyv (T.tin_inj (by omega)).symm
              have hp := T.parent_props y hy_ne_r
              have hpy_v : T.parent y ∈ T.subtree v :=
                (T.mem_subtree_iff v _).mpr (T.parent_step_in v y hy_ne_r
                  ((T.mem_subtree_iff v y).mp hyv_in).1 ((T.mem_subtree_iff v y).mp hyv_in).2
                  (Ne.symm hyv))
              have hpy_notw : T.parent y ∉ T.subtree w := fun hpyw => by
                have ht := T.laminar w (T.parent y) ((T.mem_subtree_iff w _).mp hpyw)
                exact hyw_not ((T.mem_subtree_iff w y).mpr
                  ⟨le_trans ((T.mem_subtree_iff w _).mp hpyw).1 (Nat.le_of_lt hp.1),
                   lt_of_lt_of_le (T.tin_lt_tout y).1 (le_trans hp.2.1 ht)⟩)
              have hne_e :
                  T.parentEdge y ∉ ({T.parentEdge u₁, T.parentEdge u₂} : Finset (Fin U.m)) := by
                rw [hS_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun h => hyv (T.parentEdge_inj y v hy_ne_r hv h),
                  fun h => hyw_not
                    ((T.parentEdge_inj y w hy_ne_r hw h).symm ▸ T.self_mem_subtree w)⟩
              exact .head ⟨T.parentEdge y, hne_e, hp.2.2.symm⟩
                (ih (T.parent y) (Finset.mem_sdiff.mpr ⟨hpy_v, hpy_notw⟩) (by
                  have := (T.mem_subtree_iff v _).mp hpy_v; omega))
        have hnot_out : ∀ x ∉ T.subtree v, x ∉ A := fun x hx hxA => by
          obtain ⟨e, he_not, hcr⟩ := U.exists_crossing_of_reachWithout (h_out x hx) hxA hroot
          rcases (hcut.2.2.2 e).mp hcr with rfl | rfl <;> simp at he_not
        -- `T.parent v ∉ T.subtree v` ⇒ `∉ A`; since `parentEdge v` crosses `A`, `v ∈ A`.
        have hpar_v_not : T.parent v ∉ T.subtree v := fun h =>
          Nat.not_lt_of_ge ((T.mem_subtree_iff v _).mp h).1 (T.parent_props v hv).1
        have hcr_v : U.Crosses A (T.parentEdge v) := (hcut.2.2.2 _).mpr (by
          rcases hpair with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Or.inl h1.symm
          · exact Or.inr h2.symm)
        have hvA : v ∈ A := by
          have hpar_notA := hnot_out (T.parent v) hpar_v_not
          rcases (T.parent_props v hv).2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases hcr_v with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp_all
        have hmid_in : ∀ x ∈ T.subtree v \ T.subtree w, x ∈ A := fun x hx => by
          by_contra hnx
          obtain ⟨e, he_not, hcr⟩ :=
            U.exists_crossing_of_reachWithout (U.reachWithout_symm (h_mid x hx)) hvA hnx
          rcases (hcut.2.2.2 e).mp hcr with rfl | rfl <;> simp at he_not
        -- `T.parent w ∈ T.subtree v \ T.subtree w ⊆ A`, and `parentEdge w` crosses `A`, so `w ∉ A`!
        have hpar_w_mid : T.parent w ∈ T.subtree v \ T.subtree w := by
          refine Finset.mem_sdiff.mpr ⟨?_, fun h =>
            Nat.not_lt_of_ge ((T.mem_subtree_iff w _).mp h).1 (T.parent_props w hw).1⟩
          exact (T.mem_subtree_iff v _).mpr (T.parent_step_in v w hw
            ((T.mem_subtree_iff v w).mp hwv).1 ((T.mem_subtree_iff v w).mp hwv).2 (Ne.symm hwv_ne))
        have hcr_w : U.Crosses A (T.parentEdge w) := (hcut.2.2.2 _).mpr (by
          rcases hpair with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inr h2.symm
          · exact Or.inl h1.symm)
        have hw_notA : w ∉ A := by
          have hpar_inA := hmid_in (T.parent w) hpar_w_mid
          rcases (T.parent_props w hw).2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases hcr_w with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp_all
        have hlow_notA : ∀ x ∈ T.subtree w, x ∉ A := fun x hx hxA => by
          obtain ⟨e, he_not, hcr⟩ := U.exists_crossing_of_reachWithout (h_low x hx) hxA hw_notA
          rcases (hcut.2.2.2 e).mp hcr with rfl | rfl <;> simp at he_not
        have hA_eq : A = T.subtree v \ T.subtree w := by
          ext x
          constructor
          · intro hxA
            refine Finset.mem_sdiff.mpr ⟨?_, fun hxw => hlow_notA x hxw hxA⟩
            by_contra hnv; exact hnot_out x hnv hxA
          · exact hmid_in x
        refine ⟨?_, hA_eq⟩
        ext e
        simp only [DFSTree.outBackEdges, Finset.mem_filter, Finset.mem_univ, true_and]
        have hno_cross_A : ¬T.IsTreeEdge e → ¬U.Crosses A e := fun hnt hcr => by
          rcases (hcut.2.2.2 e).mp hcr with rfl | rfl
          · exact hnt ⟨u₁, hu₁, rfl⟩
          · exact hnt ⟨u₂, hu₂, rfl⟩
        have hsub_wv : T.subtree w ⊆ T.subtree v := T.subtree_subset_of_mem hwv
        constructor
        · rintro ⟨hnt, hcr⟩
          refine ⟨hnt, ?_⟩
          have hnc := hno_cross_A hnt
          rw [hA_eq] at hnc
          rcases hcr with ⟨h1v, h2nv⟩ | ⟨h1nv, h2v⟩
          · have h2nw : U.ep2 e ∉ T.subtree w := fun h => h2nv (hsub_wv h)
            have h1w : U.ep1 e ∈ T.subtree w := by
              by_contra h1nw
              exact hnc (Or.inl ⟨Finset.mem_sdiff.mpr ⟨h1v, h1nw⟩,
                fun h => h2nv (Finset.mem_sdiff.mp h).1⟩)
            exact Or.inl ⟨h1w, h2nw⟩
          · have h1nw : U.ep1 e ∉ T.subtree w := fun h => h1nv (hsub_wv h)
            have h2w : U.ep2 e ∈ T.subtree w := by
              by_contra h2nw
              exact hnc (Or.inr ⟨fun h => h1nv (Finset.mem_sdiff.mp h).1,
                Finset.mem_sdiff.mpr ⟨h2v, h2nw⟩⟩)
            exact Or.inr ⟨h1nw, h2w⟩
        · rintro ⟨hnt, hcr⟩
          refine ⟨hnt, ?_⟩
          have hnc := hno_cross_A hnt
          rw [hA_eq] at hnc
          rcases hcr with ⟨h1w, h2nw⟩ | ⟨h1nw, h2w⟩
          · have h1v : U.ep1 e ∈ T.subtree v := hsub_wv h1w
            have h2nv : U.ep2 e ∉ T.subtree v := fun h2v =>
              hnc (Or.inr ⟨fun h => (Finset.mem_sdiff.mp h).2 h1w,
                Finset.mem_sdiff.mpr ⟨h2v, h2nw⟩⟩)
            exact Or.inl ⟨h1v, h2nv⟩
          · have h2v : U.ep2 e ∈ T.subtree v := hsub_wv h2w
            have h1nv : U.ep1 e ∉ T.subtree v := fun h1v =>
              hnc (Or.inl ⟨Finset.mem_sdiff.mpr ⟨h1v, h1nw⟩,
                fun h => (Finset.mem_sdiff.mp h).2 h2w⟩)
            exact Or.inr ⟨h1nv, h2v⟩
      rcases T.subtree_disjoint_or_nested u₁ u₂ with hdisj | hsub12 | hsub21
      · -- Disjoint subtrees `T_{u₁}` and `T_{u₂}`: impossible in a 2-edge-connected DFS tree!
        exfalso
        have h_in1 : ∀ x ∈ T.subtree u₁, U.ReachWithout {T.parentEdge u₁, T.parentEdge u₂} x u₁ :=
          T.reach_in_subtree u₁ fun w hw hw_in hwu₁ => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hwu₁ (T.parentEdge_inj w u₁ hw hu₁ h),
              fun h => Finset.disjoint_left.mp hdisj hw_in
                ((T.parentEdge_inj w u₂ hw hu₂ h).symm ▸ T.self_mem_subtree u₂)⟩
        have h_in2 : ∀ x ∈ T.subtree u₂, U.ReachWithout {T.parentEdge u₁, T.parentEdge u₂} x u₂ :=
          T.reach_in_subtree u₂ fun w hw hw_in hwu₂ => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => Finset.disjoint_left.mp hdisj
                ((T.parentEdge_inj w u₁ hw hu₁ h).symm ▸ T.self_mem_subtree u₁) hw_in,
              fun h => hwu₂ (T.parentEdge_inj w u₂ hw hu₂ h)⟩
        have h_out : ∀ x, x ∉ T.subtree u₁ → x ∉ T.subtree u₂ →
            U.ReachWithout {T.parentEdge u₁, T.parentEdge u₂} x T.root := by
          intro x hx1 hx2
          suffices ∀ d (y : Fin U.n), y ∉ T.subtree u₁ → y ∉ T.subtree u₂ → T.tin y ≤ d →
              U.ReachWithout {T.parentEdge u₁, T.parentEdge u₂} y T.root from
            this (T.tin x) x hx1 hx2 le_rfl
          intro d
          induction d with
          | zero =>
            intro y _ _ hd
            have heq : y = T.root := T.tin_inj (by rw [T.tin_root]; omega)
            subst heq; exact .refl
          | succ d ih =>
            intro y hy1 hy2 hd
            by_cases hyr : y = T.root
            · subst hyr; exact .refl
            · have hp := T.parent_props y hyr
              have hpy1 : T.parent y ∉ T.subtree u₁ := fun h => by
                have ht := T.laminar u₁ _ ((T.mem_subtree_iff u₁ _).mp h)
                exact hy1 ((T.mem_subtree_iff u₁ y).mpr
                  ⟨le_trans ((T.mem_subtree_iff u₁ _).mp h).1 (Nat.le_of_lt hp.1),
                   lt_of_lt_of_le (T.tin_lt_tout y).1 (le_trans hp.2.1 ht)⟩)
              have hpy2 : T.parent y ∉ T.subtree u₂ := fun h => by
                have ht := T.laminar u₂ _ ((T.mem_subtree_iff u₂ _).mp h)
                exact hy2 ((T.mem_subtree_iff u₂ y).mpr
                  ⟨le_trans ((T.mem_subtree_iff u₂ _).mp h).1 (Nat.le_of_lt hp.1),
                   lt_of_lt_of_le (T.tin_lt_tout y).1 (le_trans hp.2.1 ht)⟩)
              have hne :
                  T.parentEdge y ∉ ({T.parentEdge u₁, T.parentEdge u₂} : Finset (Fin U.m)) := by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun h => hy1
                    ((T.parentEdge_inj y u₁ hyr hu₁ h).symm ▸ T.self_mem_subtree u₁),
                  fun h => hy2 ((T.parentEdge_inj y u₂ hyr hu₂ h).symm ▸ T.self_mem_subtree u₂)⟩
              exact .head ⟨T.parentEdge y, hne, hp.2.2.symm⟩ (ih (T.parent y) hpy1 hpy2 (by omega))
        have hnot_out : ∀ x, x ∉ T.subtree u₁ → x ∉ T.subtree u₂ → x ∉ A := fun x h1 h2 hxA => by
          obtain ⟨e, he_not, hcr⟩ := U.exists_crossing_of_reachWithout (h_out x h1 h2) hxA hroot
          rcases (hcut.2.2.2 e).mp hcr with rfl | rfl <;> simp at he_not
        have hpar1_out : T.parent u₁ ∉ T.subtree u₁ ∧ T.parent u₁ ∉ T.subtree u₂ := by
          refine ⟨fun h => Nat.not_lt_of_ge ((T.mem_subtree_iff u₁ _).mp h).1
              (T.parent_props u₁ hu₁).1,
            fun h => ?_⟩
          have ht := T.laminar u₂ _ ((T.mem_subtree_iff u₂ _).mp h)
          have hu1_in2 : u₁ ∈ T.subtree u₂ := (T.mem_subtree_iff u₂ u₁).mpr
            ⟨le_trans ((T.mem_subtree_iff u₂ _).mp h).1 (Nat.le_of_lt (T.parent_props u₁ hu₁).1),
             lt_of_lt_of_le (T.tin_lt_tout u₁).1 (le_trans (T.parent_props u₁ hu₁).2.1 ht)⟩
          exact Finset.disjoint_left.mp hdisj (T.self_mem_subtree u₁) hu1_in2
        have hcr1 : U.Crosses A (T.parentEdge u₁) := (hcut.2.2.2 _).mpr (Or.inl rfl)
        have hu1A : u₁ ∈ A := by
          have hnotA := hnot_out _ hpar1_out.1 hpar1_out.2
          rcases (T.parent_props u₁ hu₁).2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases hcr1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp_all
        have hsub1_A : ∀ x ∈ T.subtree u₁, x ∈ A := fun x hx => by
          by_contra hnx
          obtain ⟨e, he_not, hcr⟩ :=
            U.exists_crossing_of_reachWithout (U.reachWithout_symm (h_in1 x hx)) hu1A hnx
          rcases (hcut.2.2.2 e).mp hcr with rfl | rfl <;> simp at he_not
        -- By 2-edge-connectivity, `T_{u₁}` has a non-tree edge `f` leaving `T_{u₁}`; by `no_cross`,
        -- its other endpoint is a strict ancestor of `u₁`, hence outside `T_{u₁} ∪ T_{u₂}`.
        have hroot_not1 : T.root ∉ T.subtree u₁ := fun h => by
          have h1 := (T.mem_subtree_iff u₁ T.root).mp h
          unfold DFSTree.InSubtree at h1
          have := T.tin_root; exact hu₁ (T.tin_inj (by omega))
        obtain ⟨f, hf_ne, hcr_f⟩ := U.exists_crossing_of_reachWithout
          (h2 (T.parentEdge u₁) u₁ T.root) (T.self_mem_subtree u₁) hroot_not1
        have hf_ne1 : f ≠ T.parentEdge u₁ := by simpa using hf_ne
        have hf_not_in_2 : ∀ x y, U.Joins f x y → x ∈ T.subtree u₁ → y ∉ T.subtree u₁ →
            y ∉ T.subtree u₂ := by
          intro x y hxy hx1 hy1 hy2
          have hnc := T.no_cross f
          have hxy_nc : T.InSubtree x y ∨ T.InSubtree y x := by
            rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all [DFSTree.InSubtree, or_comm]
          rcases hxy_nc with hxy' | hyx'
          · exact hy1 (T.subtree_subset_of_mem hx1 ((T.mem_subtree_iff x y).mpr hxy'))
          · exact Finset.disjoint_left.mp hdisj hx1
              (T.subtree_subset_of_mem hy2 ((T.mem_subtree_iff y x).mpr hyx'))
        have hf_cross_A : U.Crosses A f := by
          rcases hcr_f with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨hsub1_A _ h1, hnot_out _ h2 (hf_not_in_2 _ _ (Or.inl ⟨rfl, rfl⟩) h1 h2)⟩
          · exact Or.inr ⟨hnot_out _ h1 (hf_not_in_2 _ _ (Or.inr ⟨rfl, rfl⟩) h2 h1), hsub1_A _ h2⟩
        have hf_eq2 : f = T.parentEdge u₂ := ((hcut.2.2.2 f).mp hf_cross_A).resolve_left hf_ne1
        have hu2_eq1 : u₂ = u₁ := (T.parentEdge_crosses_subtree_iff hu₂).mp (hf_eq2 ▸ hcr_f)
        exact hne_u hu2_eq1.symm
      · -- `u₁ ∈ T.subtree u₂` (`v = u₂, w = u₁`)
        have hu1_in2 : u₁ ∈ T.subtree u₂ := hsub12 (T.self_mem_subtree u₁)
        obtain ⟨hout_eq, hA_eq⟩ := hnested u₂ u₁ hu₂ hu₁ hu1_in2 hne_u (Or.inr ⟨rfl, rfl⟩)
        exact Or.inr ⟨u₂, u₁, hu₂, hu₁, hu1_in2, hne_u, Or.inr ⟨rfl, rfl⟩, hout_eq, hA_eq⟩
      · -- `u₂ ∈ T.subtree u₁` (`v = u₁, w = u₂`)
        have hu2_in1 : u₂ ∈ T.subtree u₁ := hsub21 (T.self_mem_subtree u₂)
        obtain ⟨hout_eq, hA_eq⟩ := hnested u₁ u₂ hu₁ hu₂ hu2_in1 hne_u.symm (Or.inl ⟨rfl, rfl⟩)
        exact Or.inr ⟨u₁, u₂, hu₁, hu₂, hu2_in1, hne_u.symm, Or.inl ⟨rfl, rfl⟩, hout_eq, hA_eq⟩
    · -- `e₁` is tree edge, `e₂` is non-tree edge (Type I)
      obtain ⟨v, hv, rfl⟩ := ht1
      obtain ⟨hout, hA⟩ := htype1 v hv e₂ ht2 (Or.inl ⟨rfl, rfl⟩)
      exact Or.inl ⟨v, hv, e₂, Or.inl ⟨rfl, rfl⟩, hout, hA⟩
  · -- `e₁` is non-tree edge, `e₂` is tree edge (Type I)
    have ht2 := htree_exists.resolve_left ht1
    obtain ⟨v, hv, rfl⟩ := ht2
    obtain ⟨hout, hA⟩ := htype1 v hv e₁ ht1 (Or.inr ⟨rfl, rfl⟩)
    exact Or.inl ⟨v, hv, e₁, Or.inr ⟨rfl, rfl⟩, hout, hA⟩

end Papers.arxiv_2605_13074
