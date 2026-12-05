module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Arrighi, Marin Costes, Luidnel
   Maignan, "Causal graph rewriting", arXiv:2609.25188 (v1), https://arxiv.org/abs/2609.25188v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.ChainFinite
public import PaperLib.Combinatorics.Digraph.PortGraph

import Mathlib.Data.Set.Finite.Lattice

/-!
# Causal Port Graphs, Induced Subgraphs, Partial Joins, Renamings, and Closed Families

This module formalizes Section 3.1 of Pablo Arrighi, Marin Costes, and Luidnel Maignan,
*Causal graph rewriting* (`arXiv:2609.25188v1`), building on `Digraph.PortGraph.BorderedPortGraph`
and `Digraph.IsChainFinite` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_25188.Name`, `Papers.arxiv_2609_25188.PortName`,
  `Papers.arxiv_2609_25188.isChainFinite_iff_no_infinite_walk`
- `Papers.arxiv_2609_25188.IsCausalGraph`, `Papers.arxiv_2609_25188.CausalGraph`,
  `Papers.arxiv_2609_25188.CausalGraph.induce`,
  `Papers.arxiv_2609_25188.CausalGraph.inducePos`
- `Papers.arxiv_2609_25188.CausalGraph.Compatible`,
  `Papers.arxiv_2609_25188.CausalGraph.join`,
  `Papers.arxiv_2609_25188.CausalGraph.compatible_iff_of_disjoint`
- `Papers.arxiv_2609_25188.CausalGraph.interior`,
  `Papers.arxiv_2609_25188.CausalGraph.boundary`
- `Papers.arxiv_2609_25188.Renaming`, `Papers.arxiv_2609_25188.Renaming.actGraph`,
  `Papers.arxiv_2609_25188.IsClosedFamily`, `Papers.arxiv_2609_25188.closedClosure`

## Source correspondence

- `main.tex` (Section 3.1, lines 948–1277):
  - Def. 3.1 (lines 948–954): `Name`, `Name.timeShift`, `Name.posSet`, `Name.liftPos`, `PortName`.
  - Def. 3.2 & Rmk. 3.1 (lines 959–1091): `isChainFinite_iff_no_infinite_walk`, `IsCausalGraph`,
    `CausalGraph`, `CausalGraph.border_exists_edge_internal`.
  - Def. 3.3 & Rmk. 3.2 (lines 1096–1148): `CausalGraph.induce`, `CausalGraph.inducePos`,
    `CausalGraph.instPartialOrder`, `CausalGraph.induce_eq_self_iff`,
    `CausalGraph.inducePos_eq_self_iff`, `CausalGraph.induce_internal_eq_self`.
  - Def. 3.4, Rmk. 3.3 & Lem. 3.1 (lines 1154–1202): `CausalGraph.Compatible`,
    `CausalGraph.IsJoin`, `CausalGraph.join`, `CausalGraph.split_inducePos`,
    `CausalGraph.compatible_iff_of_disjoint`, `CausalGraph.compatible_of_disjoint_posSet_verts`.
  - Def. 3.5 (lines 1208–1211): `CausalGraph.interior`, `CausalGraph.boundary`,
    `CausalGraph.exists_danglingEdge_of_mem_boundary`.
  - Def. 3.6, Rmk. 3.4 & Def. 3.7 (lines 1242–1277): `Renaming`, `Renaming.ofMap`,
    `Renaming.toNameEquiv`, `Renaming.actGraph`, `IsClosedFamily`, `closedClosure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25188

open Digraph Digraph.PortGraph Function Relation

/-! ### 1. Positions, Time-Tagged Names, and Port References -/

/-- A vertex name `⟨time, pos⟩` pairing an integer time tag with a spatial position in `X`. -/
@[ext] structure Name (X : Type*) where
  /-- Integer time tag of the named event vertex. -/
  time : ℤ
  /-- Spatial position of the named event vertex. -/
  pos : X
  deriving DecidableEq

namespace Name
variable {X : Type*}

/-- Shifts the integer time tag of `u` by `t' : ℤ`, preserving `u.pos`. -/
def timeShift (t' : ℤ) (u : Name X) : Name X := ⟨t' + u.time, u.pos⟩
theorem timeShift_def (t' : ℤ) (u : Name X) : timeShift t' u = ⟨t' + u.time, u.pos⟩ := by rfl
@[simp, grind =] theorem timeShift_time (t' : ℤ) (u : Name X) :
    (timeShift t' u).time = t' + u.time := by rfl
@[simp, grind =] theorem timeShift_pos (t' : ℤ) (u : Name X) :
    (timeShift t' u).pos = u.pos := by rfl
@[simp, grind =] theorem timeShift_zero (u : Name X) : timeShift 0 u = u := by ext <;> simp
@[simp] theorem timeShift_add (t₁ t₂ : ℤ) (u : Name X) :
    timeShift t₁ (timeShift t₂ u) = timeShift (t₁ + t₂) u := by ext <;> simp [Int.add_assoc]

/-- Set of spatial positions occurring in a set of vertex names `U : Set (Name X)`. -/
def posSet (U : Set (Name X)) : Set X := {x | ∃ t : ℤ, ⟨t, x⟩ ∈ U}
theorem posSet_def (U : Set (Name X)) : posSet U = {x | ∃ t : ℤ, ⟨t, x⟩ ∈ U} := by rfl
@[simp, grind =] theorem mem_posSet_iff {U : Set (Name X)} {x : X} :
    x ∈ posSet U ↔ ∃ t : ℤ, ⟨t, x⟩ ∈ U := by rfl
theorem pos_mem_posSet {U : Set (Name X)} {u : Name X} (hu : u ∈ U) : u.pos ∈ posSet U :=
  ⟨u.time, hu⟩
theorem posSet_mono {U W : Set (Name X)} (h : U ⊆ W) : posSet U ⊆ posSet W :=
  fun _ ⟨t, ht⟩ ↦ ⟨t, h ht⟩
@[simp] theorem posSet_empty : posSet (∅ : Set (Name X)) = ∅ := by ext; simp
@[simp] theorem posSet_univ : posSet (Set.univ : Set (Name X)) = Set.univ := by
  ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨0, trivial⟩⟩
@[simp] theorem posSet_union (U W : Set (Name X)) : posSet (U ∪ W) = posSet U ∪ posSet W := by
  ext; simp [exists_or]
@[simp] theorem posSet_singleton (u : Name X) : posSet ({u} : Set (Name X)) = {u.pos} := by
  ext x; simp only [mem_posSet_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, h⟩ ↦ by cases h; rfl, fun h ↦ ⟨u.time, by subst h; rfl⟩⟩
@[simp] theorem posSet_insert (u : Name X) (U : Set (Name X)) :
    posSet (insert u U) = insert u.pos (posSet U) := by
  rw [Set.insert_eq, posSet_union, posSet_singleton, Set.insert_eq]
theorem posSet_finite {U : Set (Name X)} (hU : U.Finite) : (posSet U).Finite :=
  (hU.image Name.pos).subset fun x ⟨t, ht⟩ ↦ ⟨⟨t, x⟩, ht, rfl⟩

/-- Cylindrical preimage of `S : Set X` consisting of all names at positions in `S`. -/
def liftPos (S : Set X) : Set (Name X) := {u | u.pos ∈ S}
theorem liftPos_def (S : Set X) : liftPos S = {u | u.pos ∈ S} := by rfl
@[simp, grind =] theorem mem_liftPos_iff {S : Set X} {u : Name X} :
    u ∈ liftPos S ↔ u.pos ∈ S := by rfl
@[simp] theorem liftPos_empty : liftPos (∅ : Set X) = ∅ := by ext; simp
@[simp] theorem liftPos_univ : liftPos (Set.univ : Set X) = Set.univ := by ext; simp
@[simp] theorem liftPos_compl (S : Set X) : liftPos Sᶜ = (liftPos S)ᶜ := by ext; simp
@[simp] theorem liftPos_union (S T : Set X) : liftPos (S ∪ T) = liftPos S ∪ liftPos T := by
  ext; simp
@[simp] theorem liftPos_inter (S T : Set X) : liftPos (S ∩ T) = liftPos S ∩ liftPos T := by
  ext; simp
@[simp] theorem posSet_liftPos (S : Set X) : posSet (liftPos S) = S := by
  ext x; exact ⟨fun ⟨_, h⟩ ↦ h, fun hx ↦ ⟨0, hx⟩⟩

end Name

/-- Canonical port reference `⟨vertex, port⟩` over vertex names `Name X` and ports `Pi`. -/
abbrev PortName (X Pi : Type*) := Digraph.PortRef (Name X) Pi

/-! ### 2. Causal Graphs and Walk-Finiteness Equivalence -/

private lemma wellFounded_of_no_descending {V : Type*} {r : V → V → Prop}
    (hno : ¬ ∃ f : ℕ → V, ∀ n : ℕ, r (f (n + 1)) (f n)) : WellFounded r := by
  refine ⟨fun a ↦ by_contra fun ha ↦ hno ?_⟩
  have hstep : ∀ x : {v : V // ¬ Acc r v}, ∃ y : {v : V // ¬ Acc r v}, r y.1 x.1 := by
    rintro ⟨x, hx⟩; by_contra! hall
    exact hx (Acc.intro x fun y hyx ↦ by_contra fun hy ↦ hall ⟨y, hy⟩ hyx)
  choose next hnext using hstep
  let g : ℕ → {v : V // ¬ Acc r v} := fun n ↦ Nat.rec ⟨a, ha⟩ (fun _ cur ↦ next cur) n
  exact ⟨fun n ↦ (g n).1, fun n ↦ hnext (g n)⟩

private lemma wellFounded_transGen {V : Type*} {r : V → V → Prop} (hwf : WellFounded r) :
    WellFounded (TransGen r) :=
  ⟨fun x ↦ hwf.induction x fun a ih ↦ Acc.intro a fun z hza ↦ by
    cases hza with | single h => exact ih z h | tail hzy hya => exact (ih _ hya).inv hzy⟩

/-- On an acyclic digraph `D`, finiteness of all reachability chains (`D.IsChainFinite`) is
equivalent to the absence of both infinite forward walks and infinite backward walks. -/
theorem isChainFinite_iff_no_infinite_walk {V : Type*} {D : Digraph V} (hacyc : D.IsAcyclic) :
    D.IsChainFinite ↔ (¬ ∃ f : ℕ → V, ∀ n : ℕ, D.Adj (f n) (f (n + 1))) ∧
      (¬ ∃ f : ℕ → V, ∀ n : ℕ, D.Adj (f (n + 1)) (f n)) := by
  refine ⟨fun hcf ↦
    ⟨hacyc.not_exists_infinite_forward_walk hcf, hacyc.not_exists_infinite_backward_walk hcf⟩, ?_⟩
  rw [Digraph.isChainFinite_iff]; rintro ⟨hfwd, hbwd⟩ C hC; by_contra hinf
  have wf_tr := wellFounded_transGen (wellFounded_of_no_descending hbwd)
  have wf_rev := wellFounded_transGen
    (wellFounded_of_no_descending (r := D.reverse.Adj) fun ⟨f, hf⟩ ↦ hfwd ⟨f, hf⟩)
  let step : {S : Set V // S ⊆ C ∧ S.Infinite} → {S : Set V // S ⊆ C ∧ S.Infinite} := fun S ↦
    ⟨S.1 \ {wf_tr.min S.1 S.2.2.nonempty}, Set.sdiff_subset.trans S.2.1,
      S.2.2.sdiff (Set.finite_singleton _)⟩
  let T : ℕ → {S : Set V // S ⊆ C ∧ S.Infinite} :=
    fun n ↦ Nat.rec ⟨C, Set.Subset.rfl, hinf⟩ (fun _ cur ↦ step cur) n
  let c : ℕ → V := fun n ↦ wf_tr.min (T n).1 (T n).2.2.nonempty
  have hc : ∀ n : ℕ, TransGen D.reverse.Adj (c (n + 1)) (c n) := fun n ↦ by
    have hm : c (n + 1) ∈ (T n).1 \ {c n} := wf_tr.min_mem (T (n + 1)).1 _
    have hne : c n ≠ c (n + 1) := fun h ↦ hm.2 h.symm
    rcases hC ((T n).2.1 (wf_tr.min_mem (T n).1 _)) ((T (n + 1)).2.1 hm) hne with h1 | h2
    · exact Digraph.transGen_reverse_iff.mpr
        ((reflTransGen_iff_eq_or_transGen.mp h1).resolve_left hne.symm)
    · exact absurd ((reflTransGen_iff_eq_or_transGen.mp h2).resolve_left hne)
        (wf_tr.not_lt_min (T n).1 hm.1)
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := wf_rev.has_min (Set.range c) ⟨c 0, 0, rfl⟩
  exact hk (c (k + 1)) ⟨k + 1, rfl⟩ (hc k)

/-- Well-formedness predicate for a causal port graph over `(X, Pi, Sigma)`: a bordered port
digraph whose underlying digraph is acyclic and chain-finite and whose vertices carry pairwise
distinct spatial positions. -/
class IsCausalGraph {X Pi Sigma : Type*} (G : PortGraph (Name X) Pi Sigma) : Prop
    extends IsBorderedPortGraph G where
  /-- The underlying vertex digraph has no directed cycles. -/
  acyclic : G.toDigraph.IsAcyclic
  /-- Spatial positions appear at most once across all vertices of `G`. -/
  unique_pos : ∀ u ∈ G.verts, ∀ v ∈ G.verts, u.pos = v.pos → u = v
  /-- Every reachability chain in `G` is finite. -/
  chainFinite : G.toDigraph.IsChainFinite

/-- Canonical type of causal port graphs over `(X, Pi, Sigma)`. -/
@[expose] def CausalGraph (X Pi Sigma : Type*) : Type _ :=
  {G : PortGraph (Name X) Pi Sigma // IsCausalGraph G}

private lemma bordered_verts_eq {V Pi Sigma : Type*} (B : BorderedPortGraph V Pi Sigma) :
    B.verts = B.1.verts := by
  rw [BorderedPortGraph.verts_def, PortGraph.verts_def, BorderedPortGraph.internal_def,
    BorderedPortGraph.border_def]

private lemma bordered_toDigraph_eq {V Pi Sigma : Type*} (B : BorderedPortGraph V Pi Sigma) :
    B.toDigraph = B.1.toDigraph := by
  ext u v; simp [PortGraph.adj_iff, BorderedPortGraph.adj_iff, BorderedPortGraph.edges_def]

namespace CausalGraph

section Basic
variable {X Pi Sigma : Type*}

/-- Underlying raw `Digraph.PortGraph` of a causal graph. -/
@[coe] def toPortGraph (G : CausalGraph X Pi Sigma) : PortGraph (Name X) Pi Sigma := G.1
/-- Canonical coercion from `CausalGraph` to `Digraph.PortGraph`. -/
instance instCoeOutPortGraph :
    CoeOut (CausalGraph X Pi Sigma) (PortGraph (Name X) Pi Sigma) := ⟨toPortGraph⟩
/-- Every `CausalGraph` satisfies `IsCausalGraph` on its underlying `PortGraph`. -/
instance instIsCausalGraph (G : CausalGraph X Pi Sigma) : IsCausalGraph G.1 := G.2
/-- Underlying `BorderedPortGraph` of a causal graph. -/
def toBorderedPortGraph (G : CausalGraph X Pi Sigma) :
    BorderedPortGraph (Name X) Pi Sigma := ⟨G.1, G.2.toIsBorderedPortGraph⟩
theorem toBorderedPortGraph_injective :
    Injective (toBorderedPortGraph (X := X) (Pi := Pi) (Sigma := Sigma)) :=
  fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : BorderedPortGraph _ _ _ → _) h)
@[simp] theorem toBorderedPortGraph_inj {G H : CausalGraph X Pi Sigma} :
    G.toBorderedPortGraph = H.toBorderedPortGraph ↔ G = H := toBorderedPortGraph_injective.eq_iff

/-- Set of stateful internal vertices of `G`. -/
def internal (G : CausalGraph X Pi Sigma) : Set (Name X) := G.toBorderedPortGraph.internal
/-- Set of stateless border vertices of `G`. -/
def border (G : CausalGraph X Pi Sigma) : Set (Name X) := G.toBorderedPortGraph.border
/-- Set of directed port-to-port edges of `G`. -/
def edges (G : CausalGraph X Pi Sigma) : Set (PortName X Pi × PortName X Pi) :=
  G.toBorderedPortGraph.edges
/-- Partial state assignment on vertices of `G`. -/
def state (G : CausalGraph X Pi Sigma) : Name X → Option Sigma := G.toBorderedPortGraph.state
/-- Total set of vertices `internal ∪ border` of `G`. -/
def verts (G : CausalGraph X Pi Sigma) : Set (Name X) := G.toBorderedPortGraph.verts
/-- Directed vertex adjacency induced by port-to-port edges of `G`. -/
def Adj (G : CausalGraph X Pi Sigma) (u v : Name X) : Prop := G.toBorderedPortGraph.Adj u v
/-- Underlying vertex `Digraph (Name X)` of `G`. -/
def toDigraph (G : CausalGraph X Pi Sigma) : Digraph (Name X) := G.toBorderedPortGraph.toDigraph
/-- Past (source-internal) vertex set of `G`: internal vertices with no incoming edges. -/
def past (G : CausalGraph X Pi Sigma) : Set (Name X) := G.toBorderedPortGraph.past
/-- Set of dangling (border-incident) edges of `G`. -/
def danglingEdges (G : CausalGraph X Pi Sigma) : Set (PortName X Pi × PortName X Pi) :=
  G.toBorderedPortGraph.danglingEdges

theorem internal_def (G : CausalGraph X Pi Sigma) : G.internal = G.1.internal :=
  G.toBorderedPortGraph.internal_def
theorem border_def (G : CausalGraph X Pi Sigma) : G.border = G.1.border :=
  G.toBorderedPortGraph.border_def
theorem edges_def (G : CausalGraph X Pi Sigma) : G.edges = G.1.edges :=
  G.toBorderedPortGraph.edges_def
theorem state_def (G : CausalGraph X Pi Sigma) : G.state = G.1.state :=
  G.toBorderedPortGraph.state_def
theorem verts_def (G : CausalGraph X Pi Sigma) : G.verts = G.internal ∪ G.border :=
  G.toBorderedPortGraph.verts_def
theorem adj_def (G : CausalGraph X Pi Sigma) (u v : Name X) :
    G.Adj u v = ∃ p q : Pi, (⟨u, p⟩, ⟨v, q⟩) ∈ G.edges := G.toBorderedPortGraph.adj_def u v
theorem toDigraph_def (G : CausalGraph X Pi Sigma) : G.toDigraph = ⟨G.Adj⟩ :=
  G.toBorderedPortGraph.toDigraph_def
theorem past_def (G : CausalGraph X Pi Sigma) :
    G.past = {u ∈ G.internal | G.toDigraph.IsSource u} := G.toBorderedPortGraph.past_def
theorem danglingEdges_def (G : CausalGraph X Pi Sigma) :
    G.danglingEdges = {e ∈ G.edges | e.1.vertex ∈ G.border ∨ e.2.vertex ∈ G.border} :=
  G.toBorderedPortGraph.danglingEdges_def

@[simp, grind =] theorem mem_verts_iff {G : CausalGraph X Pi Sigma} {u : Name X} :
    u ∈ G.verts ↔ u ∈ G.internal ∨ u ∈ G.border := G.toBorderedPortGraph.mem_verts_iff
@[grind =] theorem adj_iff {G : CausalGraph X Pi Sigma} {u v : Name X} :
    G.Adj u v ↔ ∃ p q : Pi, (⟨u, p⟩, ⟨v, q⟩) ∈ G.edges := G.toBorderedPortGraph.adj_iff
@[simp, grind =] theorem toDigraph_adj (G : CausalGraph X Pi Sigma) (u v : Name X) :
    G.toDigraph.Adj u v ↔ G.Adj u v := G.toBorderedPortGraph.toDigraph_adj u v
@[simp, grind =] theorem mem_past_iff {G : CausalGraph X Pi Sigma} {u : Name X} :
    u ∈ G.past ↔ u ∈ G.internal ∧ ∀ v : Name X, ¬ G.Adj v u := G.toBorderedPortGraph.mem_past_iff
@[simp, grind =] theorem mem_danglingEdges_iff {G : CausalGraph X Pi Sigma}
    {e : PortName X Pi × PortName X Pi} :
    e ∈ G.danglingEdges ↔ e ∈ G.edges ∧ (e.1.vertex ∈ G.border ∨ e.2.vertex ∈ G.border) :=
  G.toBorderedPortGraph.mem_danglingEdges_iff

private lemma toDigraph_adj_eq (G : CausalGraph X Pi Sigma) : G.toDigraph.Adj = G.Adj :=
  funext₂ fun u v ↦ propext (G.toDigraph_adj u v)

@[ext] theorem ext {G H : CausalGraph X Pi Sigma} (hI : G.internal = H.internal)
    (hB : G.border = H.border) (hE : G.edges = H.edges)
    (hS : ∀ u ∈ G.internal, G.state u = H.state u) : G = H :=
  toBorderedPortGraph_injective (BorderedPortGraph.ext hI hB hE hS)
theorem state_eq_none (G : CausalGraph X Pi Sigma) {u : Name X} (hu : u ∉ G.internal) :
    G.state u = none := G.toBorderedPortGraph.state_eq_none hu
theorem disjoint_internal_border (G : CausalGraph X Pi Sigma) :
    Disjoint G.internal G.border := G.toBorderedPortGraph.disjoint_internal_border
theorem not_mem_border_of_mem_internal (G : CausalGraph X Pi Sigma) {u : Name X}
    (hu : u ∈ G.internal) : u ∉ G.border :=
  G.toBorderedPortGraph.not_mem_border_of_mem_internal hu
theorem not_mem_internal_of_mem_border (G : CausalGraph X Pi Sigma) {u : Name X}
    (hu : u ∈ G.border) : u ∉ G.internal :=
  G.toBorderedPortGraph.not_mem_internal_of_mem_border hu
theorem edges_mem_verts (G : CausalGraph X Pi Sigma) {e : PortName X Pi × PortName X Pi}
    (he : e ∈ G.edges) : e.1.vertex ∈ G.verts ∧ e.2.vertex ∈ G.verts :=
  G.toBorderedPortGraph.edges_mem_verts he
theorem edges_not_both_border (G : CausalGraph X Pi Sigma) {e : PortName X Pi × PortName X Pi}
    (he : e ∈ G.edges) : e.1.vertex ∈ G.internal ∨ e.2.vertex ∈ G.internal :=
  G.toBorderedPortGraph.edges_not_both_border he
theorem border_attached (G : CausalGraph X Pi Sigma) {u : Name X} (hu : u ∈ G.border) :
    ∃ e ∈ G.edges, e.1.vertex = u ∨ e.2.vertex = u := G.toBorderedPortGraph.border_attached hu

/-- Every border vertex of `G` is connected by an edge of `G` to an internal vertex of `G`. -/
theorem border_exists_edge_internal (G : CausalGraph X Pi Sigma) {v : Name X}
    (hv : v ∈ G.border) : ∃ u ∈ G.internal, ∃ e ∈ G.edges,
      (e.1.vertex = v ∧ e.2.vertex = u) ∨ (e.1.vertex = u ∧ e.2.vertex = v) :=
  G.toBorderedPortGraph.border_exists_edge_internal hv

theorem mem_border_iff {G : CausalGraph X Pi Sigma} {v : Name X} :
    v ∈ G.border ↔ v ∉ G.internal ∧ ∃ e ∈ G.edges, e.1.vertex = v ∨ e.2.vertex = v :=
  G.toBorderedPortGraph.mem_border_iff
theorem port_saturated (G : CausalGraph X Pi Sigma) {e₁ e₂ : PortName X Pi × PortName X Pi}
    (he₁ : e₁ ∈ G.edges) (he₂ : e₂ ∈ G.edges) :
    e₁.1 ≠ e₂.2 ∧ (e₁.1 = e₂.1 ↔ e₁.2 = e₂.2) := G.toBorderedPortGraph.port_saturated he₁ he₂
theorem acyclic (G : CausalGraph X Pi Sigma) : G.toDigraph.IsAcyclic := by
  change G.toBorderedPortGraph.toDigraph.IsAcyclic
  exact (bordered_toDigraph_eq G.toBorderedPortGraph).symm ▸ G.2.acyclic
theorem chainFinite (G : CausalGraph X Pi Sigma) : G.toDigraph.IsChainFinite := by
  change G.toBorderedPortGraph.toDigraph.IsChainFinite
  exact (bordered_toDigraph_eq G.toBorderedPortGraph).symm ▸ G.2.chainFinite
theorem unique_pos (G : CausalGraph X Pi Sigma) {u v : Name X}
    (hu : u ∈ G.verts) (hv : v ∈ G.verts) (hpos : u.pos = v.pos) : u = v :=
  G.2.unique_pos u (bordered_verts_eq G.toBorderedPortGraph ▸ hu) v
    (bordered_verts_eq G.toBorderedPortGraph ▸ hv) hpos
theorem mem_internal_of_pos_mem_posSet (G : CausalGraph X Pi Sigma) {u : Name X}
    (hu : u ∈ G.verts) (hpos : u.pos ∈ Name.posSet G.internal) : u ∈ G.internal := by
  obtain ⟨t, ht⟩ := hpos; exact G.unique_pos hu (G.mem_verts_iff.mpr (Or.inl ht)) rfl ▸ ht
theorem wellFounded_adj (G : CausalGraph X Pi Sigma) : WellFounded G.Adj :=
  toDigraph_adj_eq G ▸ G.acyclic.wellFounded_adj_of_isChainFinite G.chainFinite
theorem wellFounded_flip_adj (G : CausalGraph X Pi Sigma) : WellFounded (flip G.Adj) :=
  toDigraph_adj_eq G ▸ G.acyclic.wellFounded_flip_adj_of_isChainFinite G.chainFinite
theorem outNeighbors_finite [Finite Pi] (G : CausalGraph X Pi Sigma) (u : Name X) :
    (G.toDigraph.outNeighborSet u).Finite := G.toBorderedPortGraph.outNeighbors_finite u
theorem inNeighbors_finite [Finite Pi] (G : CausalGraph X Pi Sigma) (u : Name X) :
    (G.toDigraph.inNeighborSet u).Finite := G.toBorderedPortGraph.inNeighbors_finite u
theorem reachable_finite [Finite Pi] (G : CausalGraph X Pi Sigma) (u : Name X) :
    {v : Name X | ReflTransGen G.Adj u v}.Finite :=
  toDigraph_adj_eq G ▸ G.acyclic.reachable_finite G.chainFinite G.outNeighbors_finite u
theorem edges_finite_of_internal_finite [Finite Pi] {G : CausalGraph X Pi Sigma}
    (hI : G.internal.Finite) : G.edges.Finite :=
  G.toBorderedPortGraph.edges_finite_of_internal_finite hI
theorem border_finite_of_internal_finite [Finite Pi] {G : CausalGraph X Pi Sigma}
    (hI : G.internal.Finite) : G.border.Finite :=
  G.toBorderedPortGraph.border_finite_of_internal_finite hI
theorem verts_finite_of_internal_finite [Finite Pi] {G : CausalGraph X Pi Sigma}
    (hI : G.internal.Finite) : G.verts.Finite :=
  G.toBorderedPortGraph.verts_finite_of_internal_finite hI

/-- The empty causal graph over `(X, Pi, Sigma)`. -/
def empty : CausalGraph X Pi Sigma :=
  ⟨(BorderedPortGraph.empty : BorderedPortGraph (Name X) Pi Sigma).1, by
    let E : BorderedPortGraph (Name X) Pi Sigma := BorderedPortGraph.empty
    have hbot : E.toDigraph = ⊥ := by ext u v; simp [E]
    refine { toIsBorderedPortGraph := E.2
             acyclic := bordered_toDigraph_eq E ▸ hbot ▸ Digraph.isAcyclic_bot
             unique_pos := fun _ hu ↦ by
               rw [← bordered_verts_eq E, BorderedPortGraph.empty_verts] at hu; exact hu.elim
             chainFinite := bordered_toDigraph_eq E ▸ hbot ▸ Digraph.isChainFinite_bot }⟩

@[simp] private theorem toBorderedPortGraph_empty :
    (empty : CausalGraph X Pi Sigma).toBorderedPortGraph = BorderedPortGraph.empty := by rfl
@[simp] theorem empty_internal : (empty : CausalGraph X Pi Sigma).internal = ∅ :=
  BorderedPortGraph.empty_internal
@[simp] theorem empty_border : (empty : CausalGraph X Pi Sigma).border = ∅ :=
  BorderedPortGraph.empty_border
@[simp] theorem empty_edges : (empty : CausalGraph X Pi Sigma).edges = ∅ :=
  BorderedPortGraph.empty_edges
@[simp] theorem empty_verts : (empty : CausalGraph X Pi Sigma).verts = ∅ :=
  BorderedPortGraph.empty_verts
@[simp] theorem empty_state (u : Name X) : (empty : CausalGraph X Pi Sigma).state u = none :=
  BorderedPortGraph.empty_state u
@[simp] theorem empty_adj (u v : Name X) : ¬ (empty : CausalGraph X Pi Sigma).Adj u v :=
  BorderedPortGraph.empty_adj u v
@[simp] theorem empty_past : (empty : CausalGraph X Pi Sigma).past = ∅ :=
  BorderedPortGraph.empty_past

end Basic

/-! ### 3. Induced Subgraphs and Subgraph Partial Order -/

section InducedSubgraphs
variable {X Pi Sigma : Type*}

/-- Subgraph `G.induce U` of `G` induced on a vertex-name set `U : Set (Name X)`. -/
noncomputable def induce (G : CausalGraph X Pi Sigma) (U : Set (Name X)) :
    CausalGraph X Pi Sigma :=
  ⟨(G.toBorderedPortGraph.induce U).1, by
    let B := G.toBorderedPortGraph.induce U
    have hle : B.toDigraph ≤ G.toDigraph := fun u v h ↦ (G.toDigraph_adj u v).mpr
      (((G.toBorderedPortGraph.induce_adj_iff U).mp ((B.toDigraph_adj u v).mp h)).1)
    refine { toIsBorderedPortGraph := B.2
             acyclic := bordered_toDigraph_eq B ▸ G.acyclic.anti hle
             unique_pos := fun u hu v hv ↦ G.unique_pos
               (G.toBorderedPortGraph.induce_verts_subset U (bordered_verts_eq B ▸ hu))
               (G.toBorderedPortGraph.induce_verts_subset U (bordered_verts_eq B ▸ hv))
             chainFinite := bordered_toDigraph_eq B ▸ G.chainFinite.anti hle }⟩

@[simp] private theorem toBorderedPortGraph_induce (G : CausalGraph X Pi Sigma)
    (U : Set (Name X)) :
    (G.induce U).toBorderedPortGraph = G.toBorderedPortGraph.induce U := by rfl
@[simp, grind =] theorem induce_internal (G : CausalGraph X Pi Sigma) (U : Set (Name X)) :
    (G.induce U).internal = G.internal ∩ U := G.toBorderedPortGraph.induce_internal U
@[simp, grind =] theorem induce_edges (G : CausalGraph X Pi Sigma) (U : Set (Name X)) :
    (G.induce U).edges =
      {e ∈ G.edges | e.1.vertex ∈ G.internal ∩ U ∨ e.2.vertex ∈ G.internal ∩ U} :=
  G.toBorderedPortGraph.induce_edges U
theorem induce_border (G : CausalGraph X Pi Sigma) (U : Set (Name X)) :
    (G.induce U).border = {w ∈ G.verts \ (G.internal ∩ U) |
      ∃ e ∈ G.edges, (e.1.vertex ∈ G.internal ∩ U ∨ e.2.vertex ∈ G.internal ∩ U) ∧
        (e.1.vertex = w ∨ e.2.vertex = w)} := G.toBorderedPortGraph.induce_border U
theorem induce_state_of_mem (G : CausalGraph X Pi Sigma) (U : Set (Name X)) {u : Name X}
    (hu : u ∈ G.internal ∩ U) : (G.induce U).state u = G.state u :=
  G.toBorderedPortGraph.induce_state_of_mem U hu
theorem induce_verts_subset (G : CausalGraph X Pi Sigma) (U : Set (Name X)) :
    (G.induce U).verts ⊆ G.verts := G.toBorderedPortGraph.induce_verts_subset U
theorem induce_adj_iff (G : CausalGraph X Pi Sigma) (U : Set (Name X)) {u v : Name X} :
    (G.induce U).Adj u v ↔ G.Adj u v ∧ (u ∈ G.internal ∩ U ∨ v ∈ G.internal ∩ U) :=
  G.toBorderedPortGraph.induce_adj_iff U
@[simp] theorem induce_induce (G : CausalGraph X Pi Sigma) (U W : Set (Name X)) :
    (G.induce U).induce W = G.induce (U ∩ W) :=
  toBorderedPortGraph_injective (G.toBorderedPortGraph.induce_induce U W)

/-- `G.induce U = G` holds if and only if `G.internal ⊆ U`. -/
theorem induce_eq_self_iff (G : CausalGraph X Pi Sigma) (U : Set (Name X)) :
    G.induce U = G ↔ G.internal ⊆ U :=
  toBorderedPortGraph_inj.symm.trans (G.toBorderedPortGraph.induce_eq_self_iff U)

/-- Inducing `G` on its own internal vertex set recovers `G`. -/
@[simp] theorem induce_internal_eq_self (G : CausalGraph X Pi Sigma) : G.induce G.internal = G :=
  (G.induce_eq_self_iff G.internal).mpr Set.Subset.rfl
@[simp] theorem induce_univ (G : CausalGraph X Pi Sigma) : G.induce Set.univ = G :=
  toBorderedPortGraph_injective G.toBorderedPortGraph.induce_univ
@[simp] theorem induce_empty (G : CausalGraph X Pi Sigma) : G.induce ∅ = empty :=
  toBorderedPortGraph_injective G.toBorderedPortGraph.induce_empty

/-- Subgraph `G.inducePos S` induced by `G` on all vertex names with spatial position in `S`. -/
noncomputable def inducePos (G : CausalGraph X Pi Sigma) (S : Set X) : CausalGraph X Pi Sigma :=
  G.induce (Name.liftPos S)
theorem inducePos_def (G : CausalGraph X Pi Sigma) (S : Set X) :
    G.inducePos S = G.induce (Name.liftPos S) := by rfl
@[simp, grind =] theorem inducePos_internal (G : CausalGraph X Pi Sigma) (S : Set X) :
    (G.inducePos S).internal = G.internal ∩ Name.liftPos S := G.induce_internal (Name.liftPos S)
@[simp, grind =] theorem inducePos_edges (G : CausalGraph X Pi Sigma) (S : Set X) :
    (G.inducePos S).edges = {e ∈ G.edges | e.1.vertex ∈ G.internal ∩ Name.liftPos S ∨
      e.2.vertex ∈ G.internal ∩ Name.liftPos S} := G.induce_edges (Name.liftPos S)
theorem inducePos_border (G : CausalGraph X Pi Sigma) (S : Set X) :
    (G.inducePos S).border = {w ∈ G.verts \ (G.internal ∩ Name.liftPos S) |
      ∃ e ∈ G.edges, (e.1.vertex ∈ G.internal ∩ Name.liftPos S ∨
        e.2.vertex ∈ G.internal ∩ Name.liftPos S) ∧
        (e.1.vertex = w ∨ e.2.vertex = w)} := G.induce_border (Name.liftPos S)
theorem inducePos_state_of_mem (G : CausalGraph X Pi Sigma) (S : Set X) {u : Name X}
    (hu : u ∈ G.internal) (hpos : u.pos ∈ S) : (G.inducePos S).state u = G.state u :=
  G.induce_state_of_mem (Name.liftPos S) ⟨hu, hpos⟩
@[simp] theorem inducePos_inducePos (G : CausalGraph X Pi Sigma) (S T : Set X) :
    (G.inducePos S).inducePos T = G.inducePos (S ∩ T) := by simp [inducePos_def]
@[simp] theorem inducePos_univ (G : CausalGraph X Pi Sigma) : G.inducePos Set.univ = G := by
  simp [inducePos_def]
@[simp] theorem inducePos_empty (G : CausalGraph X Pi Sigma) : G.inducePos ∅ = empty := by
  simp [inducePos_def]

/-- `G.inducePos S = G` holds if and only if `Name.posSet G.internal ⊆ S`. -/
theorem inducePos_eq_self_iff (G : CausalGraph X Pi Sigma) (S : Set X) :
    G.inducePos S = G ↔ Name.posSet G.internal ⊆ S := by
  rw [inducePos_def, induce_eq_self_iff]
  exact ⟨fun h _ ⟨t, ht⟩ ↦ h ht, fun h u hu ↦ h ⟨u.time, hu⟩⟩

theorem inducePos_eq_empty_of_disjoint (G : CausalGraph X Pi Sigma) {S : Set X}
    (h : Disjoint (Name.posSet G.internal) S) : G.inducePos S = empty := by
  have hI : G.internal ∩ Name.liftPos S = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun u ⟨hu, huS⟩ ↦ Set.disjoint_left.mp h ⟨u.time, hu⟩ huS
  rw [inducePos_def, ← G.induce_internal_eq_self, induce_induce, hI, induce_empty]
theorem posSet_internal_inducePos (G : CausalGraph X Pi Sigma) (S : Set X) :
    Name.posSet (G.inducePos S).internal = Name.posSet G.internal ∩ S := by ext x; simp
theorem posSet_internal_inducePos_of_subset (G : CausalGraph X Pi Sigma) {S : Set X}
    (hS : S ⊆ Name.posSet G.internal) : Name.posSet (G.inducePos S).internal = S := by
  rw [posSet_internal_inducePos, Set.inter_eq_right.mpr hS]

/-- Induced-subgraph partial order `H ≤ G`, holding when `H = G.induce U` for some `U`. -/
instance instPartialOrder : PartialOrder (CausalGraph X Pi Sigma) where
  le H G := ∃ U : Set (Name X), H = G.induce U
  le_refl G := ⟨G.internal, G.induce_internal_eq_self.symm⟩
  le_trans _ _ G := by rintro ⟨W, rfl⟩ ⟨U, rfl⟩; exact ⟨U ∩ W, G.induce_induce U W⟩
  le_antisymm _ G := by
    rintro ⟨U, rfl⟩ ⟨W, hG⟩; refine (G.induce_eq_self_iff U).mpr fun u hu ↦ ?_
    have hu' : u ∈ ((G.induce U).induce W).internal := by rwa [← hG]
    rw [induce_internal, induce_internal] at hu'; exact hu'.1.2

theorem le_def (H G : CausalGraph X Pi Sigma) :
    (H ≤ G) = ∃ U : Set (Name X), H = G.induce U := by rfl
@[simp] theorem toBorderedPortGraph_le_iff {H G : CausalGraph X Pi Sigma} :
    H.toBorderedPortGraph ≤ G.toBorderedPortGraph ↔ H ≤ G := by
  simp only [BorderedPortGraph.le_def, le_def, ← toBorderedPortGraph_induce,
    toBorderedPortGraph_inj]
theorem le_iff_eq_induce_internal {H G : CausalGraph X Pi Sigma} :
    H ≤ G ↔ H = G.induce H.internal := by
  rw [← toBorderedPortGraph_le_iff, BorderedPortGraph.le_iff_eq_induce_internal,
    ← toBorderedPortGraph_induce, toBorderedPortGraph_inj]; rfl
theorem induce_le (G : CausalGraph X Pi Sigma) (U : Set (Name X)) : G.induce U ≤ G := ⟨U, rfl⟩
theorem inducePos_le (G : CausalGraph X Pi Sigma) (S : Set X) : G.inducePos S ≤ G :=
  ⟨Name.liftPos S, rfl⟩
@[simp] theorem empty_le (G : CausalGraph X Pi Sigma) : (empty : CausalGraph X Pi Sigma) ≤ G :=
  ⟨∅, G.induce_empty.symm⟩
theorem internal_subset_of_le {H G : CausalGraph X Pi Sigma} (h : H ≤ G) :
    H.internal ⊆ G.internal :=
  BorderedPortGraph.internal_subset_of_le (toBorderedPortGraph_le_iff.mpr h)
theorem edges_subset_of_le {H G : CausalGraph X Pi Sigma} (h : H ≤ G) : H.edges ⊆ G.edges :=
  BorderedPortGraph.edges_subset_of_le (toBorderedPortGraph_le_iff.mpr h)
theorem verts_subset_of_le {H G : CausalGraph X Pi Sigma} (h : H ≤ G) : H.verts ⊆ G.verts :=
  BorderedPortGraph.verts_subset_of_le (toBorderedPortGraph_le_iff.mpr h)
theorem state_eq_of_le {H G : CausalGraph X Pi Sigma} (h : H ≤ G) {u : Name X}
    (hu : u ∈ H.internal) : H.state u = G.state u :=
  BorderedPortGraph.state_eq_of_le (toBorderedPortGraph_le_iff.mpr h) hu
theorem induce_mono {H G : CausalGraph X Pi Sigma} (hHG : H ≤ G)
    {U W : Set (Name X)} (hUW : U ⊆ W) : H.induce U ≤ G.induce W :=
  toBorderedPortGraph_le_iff.mp
    (BorderedPortGraph.induce_mono (toBorderedPortGraph_le_iff.mpr hHG) hUW)
theorem inducePos_mono {H G : CausalGraph X Pi Sigma} (hHG : H ≤ G)
    {S T : Set X} (hST : S ⊆ T) : H.inducePos S ≤ G.inducePos T := induce_mono hHG fun _ h ↦ hST h
theorem induce_eq_induce_of_le {H G : CausalGraph X Pi Sigma} (hHG : H ≤ G)
    {U : Set (Name X)} (hsub : G.internal ∩ U ⊆ H.internal) : H.induce U = G.induce U :=
  toBorderedPortGraph_injective
    (BorderedPortGraph.induce_eq_induce_of_le (toBorderedPortGraph_le_iff.mpr hHG) hsub)
theorem inducePos_eq_inducePos_of_le {H G : CausalGraph X Pi Sigma} (hHG : H ≤ G)
    {S : Set X} (hsub : Name.posSet G.internal ∩ S ⊆ Name.posSet H.internal) :
    H.inducePos S = G.inducePos S := by
  refine induce_eq_induce_of_le hHG fun u ⟨huG, huS⟩ ↦ ?_
  obtain ⟨t, ht⟩ := hsub ⟨⟨u.time, huG⟩, huS⟩
  exact G.unique_pos (G.mem_verts_iff.mpr (Or.inl huG))
    (G.mem_verts_iff.mpr (Or.inl (internal_subset_of_le hHG ht))) rfl ▸ ht

end InducedSubgraphs

/-! ### 4. Composition of Graphs and Disjoint Compatibility -/

section Join
variable {X Pi Sigma : Type*}

/-- Two causal graphs `G` and `H` are compatible when both occur as induced subgraphs of a common
causal graph `K`. -/
def Compatible (G H : CausalGraph X Pi Sigma) : Prop :=
  ∃ K : CausalGraph X Pi Sigma, G ≤ K ∧ H ≤ K
theorem compatible_def (G H : CausalGraph X Pi Sigma) :
    Compatible G H = ∃ K : CausalGraph X Pi Sigma, G ≤ K ∧ H ≤ K := by rfl
theorem Compatible.symm {G H : CausalGraph X Pi Sigma} (h : Compatible G H) : Compatible H G :=
  let ⟨K, hG, hH⟩ := h; ⟨K, hH, hG⟩
theorem Compatible.of_le {G H : CausalGraph X Pi Sigma} (h : G ≤ H) : Compatible G H :=
  ⟨H, h, le_rfl⟩
theorem Compatible.mono {G₁ G₂ H₁ H₂ : CausalGraph X Pi Sigma}
    (h₁ : G₁ ≤ G₂) (h₂ : H₁ ≤ H₂) (h : Compatible G₂ H₂) : Compatible G₁ H₁ :=
  let ⟨K, hG, hH⟩ := h; ⟨K, h₁.trans hG, h₂.trans hH⟩

/-- Least-upper-bound predicate `IsJoin G H J` in the induced-subgraph order on `CausalGraph`. -/
def IsJoin (G H J : CausalGraph X Pi Sigma) : Prop :=
  G ≤ J ∧ H ≤ J ∧ ∀ M : CausalGraph X Pi Sigma, G ≤ M → H ≤ M → J ≤ M
theorem isJoin_def (G H J : CausalGraph X Pi Sigma) :
    IsJoin G H J = (G ≤ J ∧ H ≤ J ∧ ∀ M : CausalGraph X Pi Sigma, G ≤ M → H ≤ M → J ≤ M) := by
  rfl
theorem IsJoin.unique {G H J₁ J₂ : CausalGraph X Pi Sigma}
    (h₁ : IsJoin G H J₁) (h₂ : IsJoin G H J₂) : J₁ = J₂ :=
  le_antisymm (h₁.2.2 J₂ h₂.1 h₂.2.1) (h₂.2.2 J₁ h₁.1 h₁.2.1)

/-- Partial composition `G.join H` of two causal graphs: `K.induce (G.internal ∪ H.internal)` for
a common upper bound `K` when `Compatible G H`, and `empty` otherwise. -/
noncomputable def join (G H : CausalGraph X Pi Sigma) : CausalGraph X Pi Sigma :=
  @dite _ (Compatible G H) (Classical.propDecidable _)
    (fun h ↦ (Classical.choose h).induce (G.internal ∪ H.internal)) fun _ ↦ empty

theorem join_eq_induce_of_upperBound {G H K : CausalGraph X Pi Sigma}
    (hGK : G ≤ K) (hHK : H ≤ K) : G.join H = K.induce (G.internal ∪ H.internal) := by
  classical
  rw [join]; split_ifs with hc
  · let K₀ : CausalGraph X Pi Sigma := Classical.choose hc
    have hK₀ : G ≤ K₀ ∧ H ≤ K₀ := Classical.choose_spec hc
    change K₀.induce (G.internal ∪ H.internal) = K.induce (G.internal ∪ H.internal)
    apply toBorderedPortGraph_injective
    change K₀.toBorderedPortGraph.induce
        (G.toBorderedPortGraph.internal ∪ H.toBorderedPortGraph.internal) =
      K.toBorderedPortGraph.induce
        (G.toBorderedPortGraph.internal ∪ H.toBorderedPortGraph.internal)
    rw [← BorderedPortGraph.join_eq_induce_of_upperBound
        (toBorderedPortGraph_le_iff.mpr hK₀.1) (toBorderedPortGraph_le_iff.mpr hK₀.2),
      BorderedPortGraph.join_eq_induce_of_upperBound
        (toBorderedPortGraph_le_iff.mpr hGK) (toBorderedPortGraph_le_iff.mpr hHK)]
  · exact absurd ⟨K, hGK, hHK⟩ hc

private theorem toBorderedPortGraph_join {G H : CausalGraph X Pi Sigma} (h : Compatible G H) :
    (G.join H).toBorderedPortGraph = G.toBorderedPortGraph.join H.toBorderedPortGraph := by
  obtain ⟨K, hGK, hHK⟩ := h
  rw [join_eq_induce_of_upperBound hGK hHK, toBorderedPortGraph_induce]
  exact (BorderedPortGraph.join_eq_induce_of_upperBound
    (toBorderedPortGraph_le_iff.mpr hGK) (toBorderedPortGraph_le_iff.mpr hHK)).symm

theorem isJoin_join {G H : CausalGraph X Pi Sigma} (h : Compatible G H) :
    IsJoin G H (G.join H) := by
  obtain ⟨K, hGK, hHK⟩ := h
  refine ⟨?_, ?_, fun M hGM hHM ↦ (join_eq_induce_of_upperBound hGM hHM).trans_le (M.induce_le _)⟩
  · rw [join_eq_induce_of_upperBound hGK hHK]
    conv_lhs => rw [le_iff_eq_induce_internal.mp hGK]
    exact induce_mono le_rfl Set.subset_union_left
  · rw [join_eq_induce_of_upperBound hGK hHK]
    conv_lhs => rw [le_iff_eq_induce_internal.mp hHK]
    exact induce_mono le_rfl Set.subset_union_right

theorem le_join_left {G H : CausalGraph X Pi Sigma} (h : Compatible G H) : G ≤ G.join H :=
  (isJoin_join h).1
theorem le_join_right {G H : CausalGraph X Pi Sigma} (h : Compatible G H) : H ≤ G.join H :=
  (isJoin_join h).2.1
theorem join_le {G H M : CausalGraph X Pi Sigma} (hGM : G ≤ M) (hHM : H ≤ M) : G.join H ≤ M :=
  (isJoin_join ⟨M, hGM, hHM⟩).2.2 M hGM hHM
theorem join_comm (G H : CausalGraph X Pi Sigma) : G.join H = H.join G := by
  classical
  by_cases h : Compatible G H
  · exact toBorderedPortGraph_injective <| (toBorderedPortGraph_join h).trans
      ((BorderedPortGraph.join_comm _ _).trans (toBorderedPortGraph_join h.symm).symm)
  · have h' : ¬ Compatible H G := fun hHG ↦ h hHG.symm
    simp [join, h, h']
@[simp] theorem join_idem (G : CausalGraph X Pi Sigma) : G.join G = G :=
  (isJoin_join (Compatible.of_le le_rfl)).unique ⟨le_rfl, le_rfl, fun _ h _ ↦ h⟩
@[simp] theorem join_empty_right (G : CausalGraph X Pi Sigma) : G.join empty = G :=
  (isJoin_join ⟨G, le_rfl, empty_le G⟩).unique ⟨le_rfl, empty_le G, fun _ h _ ↦ h⟩
@[simp] theorem join_empty_left (G : CausalGraph X Pi Sigma) : empty.join G = G := by
  rw [join_comm, join_empty_right]

@[simp, grind =] theorem join_internal {G H : CausalGraph X Pi Sigma} (h : Compatible G H) :
    (G.join H).internal = G.internal ∪ H.internal := by
  obtain ⟨K, hGK, hHK⟩ := h; rw [join_eq_induce_of_upperBound hGK hHK, induce_internal]
  exact Set.inter_eq_right.mpr
    (Set.union_subset (internal_subset_of_le hGK) (internal_subset_of_le hHK))

@[simp, grind =] theorem join_edges {G H : CausalGraph X Pi Sigma} (h : Compatible G H) :
    (G.join H).edges = G.edges ∪ H.edges := by
  obtain ⟨K, hGK, hHK⟩ := h
  have hI := Set.inter_eq_right.mpr
    (Set.union_subset (internal_subset_of_le hGK) (internal_subset_of_le hHK))
  have hGE : G.edges = {e ∈ K.edges | e.1.vertex ∈ G.internal ∨ e.2.vertex ∈ G.internal} := by
    conv_lhs => rw [le_iff_eq_induce_internal.mp hGK, induce_edges,
      Set.inter_eq_right.mpr (internal_subset_of_le hGK)]
  have hHE : H.edges = {e ∈ K.edges | e.1.vertex ∈ H.internal ∨ e.2.vertex ∈ H.internal} := by
    conv_lhs => rw [le_iff_eq_induce_internal.mp hHK, induce_edges,
      Set.inter_eq_right.mpr (internal_subset_of_le hHK)]
  rw [join_eq_induce_of_upperBound hGK hHK, induce_edges, hI, hGE, hHE]
  ext e; simp only [Set.mem_sep_iff, Set.mem_union]; tauto

@[simp, grind =] theorem join_border {G H : CausalGraph X Pi Sigma} (h : Compatible G H) :
    (G.join H).border = (G.border ∪ H.border) \ (G.internal ∪ H.internal) := by
  ext w; rw [mem_border_iff, join_internal h, join_edges h]
  simp only [Set.mem_sdiff, Set.mem_union, not_or]; constructor
  · rintro ⟨⟨hwG, hwH⟩, e, heG | heH, rfl | rfl⟩
    · exact ⟨Or.inl ((G.mem_verts_iff.mp (G.edges_mem_verts heG).1).resolve_left hwG), hwG, hwH⟩
    · exact ⟨Or.inl ((G.mem_verts_iff.mp (G.edges_mem_verts heG).2).resolve_left hwG), hwG, hwH⟩
    · exact ⟨Or.inr ((H.mem_verts_iff.mp (H.edges_mem_verts heH).1).resolve_left hwH), hwG, hwH⟩
    · exact ⟨Or.inr ((H.mem_verts_iff.mp (H.edges_mem_verts heH).2).resolve_left hwH), hwG, hwH⟩
  · rintro ⟨hwGB | hwHB, hwG, hwH⟩
    · obtain ⟨e, heG, hew⟩ := G.border_attached hwGB; exact ⟨⟨hwG, hwH⟩, e, Or.inl heG, hew⟩
    · obtain ⟨e, heH, hew⟩ := H.border_attached hwHB; exact ⟨⟨hwG, hwH⟩, e, Or.inr heH, hew⟩

@[simp, grind =] theorem join_verts {G H : CausalGraph X Pi Sigma} (h : Compatible G H) :
    (G.join H).verts = G.verts ∪ H.verts := by
  rw [verts_def, join_internal h, join_border h]
  ext u; simp only [Set.mem_union, Set.mem_sdiff, mem_verts_iff, not_or]; tauto

theorem join_state_left {G H : CausalGraph X Pi Sigma} (h : Compatible G H) {u : Name X}
    (hu : u ∈ G.internal) : (G.join H).state u = G.state u :=
  (state_eq_of_le (le_join_left h) hu).symm
theorem join_state_right {G H : CausalGraph X Pi Sigma} (h : Compatible G H) {u : Name X}
    (hu : u ∈ H.internal) : (G.join H).state u = H.state u :=
  (state_eq_of_le (le_join_right h) hu).symm
theorem state_eq_of_compatible {G H : CausalGraph X Pi Sigma} (h : Compatible G H)
    {u : Name X} (huG : u ∈ G.internal) (huH : u ∈ H.internal) : G.state u = H.state u :=
  (join_state_left h huG).symm.trans (join_state_right h huH)

/-- Canonical splitting of `G` along a position set `S` and its complement `Sᶜ`. -/
theorem split_inducePos (G : CausalGraph X Pi Sigma) (S : Set X) :
    Compatible (G.inducePos S) (G.inducePos Sᶜ) ∧
      (G.inducePos S).join (G.inducePos Sᶜ) = G := by
  refine ⟨⟨G, G.inducePos_le S, G.inducePos_le Sᶜ⟩, ?_⟩
  rw [join_eq_induce_of_upperBound (G.inducePos_le S) (G.inducePos_le Sᶜ), inducePos_internal,
    inducePos_internal, ← Set.inter_union_distrib_left, ← Name.liftPos_union,
    Set.union_compl_self, Name.liftPos_univ, Set.inter_univ, induce_internal_eq_self]

theorem induce_join {G H : CausalGraph X Pi Sigma} (h : Compatible G H) (U : Set (Name X)) :
    (G.join H).induce U = (G.induce U).join (H.induce U) := by
  obtain ⟨K, hGK, hHK⟩ := h
  rw [join_eq_induce_of_upperBound hGK hHK, induce_induce,
    join_eq_induce_of_upperBound (induce_mono hGK Set.Subset.rfl)
      (induce_mono hHK Set.Subset.rfl), induce_induce, induce_internal, induce_internal]
  congr 1; ext x; simp only [Set.mem_inter_iff, Set.mem_union]; tauto
theorem inducePos_join {G H : CausalGraph X Pi Sigma} (h : Compatible G H) (S : Set X) :
    (G.join H).inducePos S = (G.inducePos S).join (H.inducePos S) :=
  induce_join h (Name.liftPos S)
theorem join_inducePos_union (G : CausalGraph X Pi Sigma) (S T : Set X) :
    (G.inducePos S).join (G.inducePos T) = G.inducePos (S ∪ T) := by
  rw [join_eq_induce_of_upperBound (G.inducePos_le S) (G.inducePos_le T), inducePos_internal,
    inducePos_internal, ← Set.inter_union_distrib_left, ← Name.liftPos_union, ← induce_induce,
    induce_internal_eq_self, inducePos_def]
theorem join_mono {G₁ G₂ H₁ H₂ : CausalGraph X Pi Sigma}
    (h₁ : G₁ ≤ G₂) (h₂ : H₁ ≤ H₂) (h : Compatible G₂ H₂) : G₁.join H₁ ≤ G₂.join H₂ :=
  join_le (h₁.trans (le_join_left h)) (h₂.trans (le_join_right h))
theorem join_assoc_of_upperBound {G H K M : CausalGraph X Pi Sigma}
    (hGM : G ≤ M) (hHM : H ≤ M) (hKM : K ≤ M) : (G.join H).join K = G.join (H.join K) := by
  rw [join_eq_induce_of_upperBound (join_le hGM hHM) hKM, join_internal ⟨M, hGM, hHM⟩,
    Set.union_assoc, ← join_internal ⟨M, hHM, hKM⟩,
    join_eq_induce_of_upperBound hGM (join_le hHM hKM)]
theorem join_assoc {G H K : CausalGraph X Pi Sigma}
    (hGH : Compatible G H) (_hHK : Compatible H K) (hGHK : Compatible (G.join H) K) :
    (G.join H).join K = G.join (H.join K) := by
  obtain ⟨M, hGHM, hKM⟩ := hGHK
  exact join_assoc_of_upperBound ((le_join_left hGH).trans hGHM)
    ((le_join_right hGH).trans hGHM) hKM

private lemma border_coherence_iff {G H : CausalGraph X Pi Sigma}
    (hdisj : Disjoint G.internal H.internal) :
    (∀ e ∈ G.danglingEdges, ∀ u ∈ G.internal, ∀ v ∈ G.border ∩ H.internal,
      ((e.1.vertex = u ∧ e.2.vertex = v) ∨ (e.1.vertex = v ∧ e.2.vertex = u)) →
        e ∈ H.danglingEdges ∧ u ∈ H.border) ↔
      ∀ e ∈ G.edges, (e.1.vertex ∈ H.internal ∨ e.2.vertex ∈ H.internal) → e ∈ H.edges := by
  constructor
  · rintro hcoh e heG (h1 | h2)
    · have hnG := Set.disjoint_right.mp hdisj h1
      have h1B := (G.mem_verts_iff.mp (G.edges_mem_verts heG).1).resolve_left hnG
      exact (H.mem_danglingEdges_iff.mp <| (hcoh e (G.mem_danglingEdges_iff.mpr ⟨heG, Or.inl h1B⟩)
        e.2.vertex ((G.edges_not_both_border heG).resolve_left hnG)
        e.1.vertex ⟨h1B, h1⟩ (Or.inr ⟨rfl, rfl⟩)).1).1
    · have hnG := Set.disjoint_right.mp hdisj h2
      have h2B := (G.mem_verts_iff.mp (G.edges_mem_verts heG).2).resolve_left hnG
      exact (H.mem_danglingEdges_iff.mp <| (hcoh e (G.mem_danglingEdges_iff.mpr ⟨heG, Or.inr h2B⟩)
        e.1.vertex ((G.edges_not_both_border heG).resolve_right hnG)
        e.2.vertex ⟨h2B, h2⟩ (Or.inl ⟨rfl, rfl⟩)).1).1
  · intro hcoh e heGD u huI v hv huv
    have heG := (G.mem_danglingEdges_iff.mp heGD).1
    have heH := huv.elim (fun h ↦ hcoh e heG (Or.inr (h.2 ▸ hv.2)))
      (fun h ↦ hcoh e heG (Or.inl (h.1 ▸ hv.2)))
    have hnH := Set.disjoint_left.mp hdisj huI
    rcases huv with ⟨h1, _⟩ | ⟨_, h2⟩
    · have huB := (H.mem_verts_iff.mp (h1 ▸ (H.edges_mem_verts heH).1)).resolve_left hnH
      exact ⟨H.mem_danglingEdges_iff.mpr ⟨heH, Or.inl (h1 ▸ huB)⟩, huB⟩
    · have huB := (H.mem_verts_iff.mp (h2 ▸ (H.edges_mem_verts heH).2)).resolve_left hnH
      exact ⟨H.mem_danglingEdges_iff.mpr ⟨heH, Or.inr (h2 ▸ huB)⟩, huB⟩

/-- Characterization of compatibility for causal graphs `G` and `H` with disjoint internal vertex
sets (`Disjoint H.internal G.internal`). -/
theorem compatible_iff_of_disjoint {G H : CausalGraph X Pi Sigma}
    (hdisj : Disjoint H.internal G.internal) :
    Compatible H G ↔
      (∀ u ∈ G.verts, ∀ v ∈ H.verts, u.pos = v.pos → u = v) ∧
      ((∀ e ∈ G.danglingEdges, ∀ u ∈ G.internal, ∀ v ∈ G.border ∩ H.internal,
          ((e.1.vertex = u ∧ e.2.vertex = v) ∨ (e.1.vertex = v ∧ e.2.vertex = u)) →
            e ∈ H.danglingEdges ∧ u ∈ H.border) ∧
       (∀ e ∈ H.danglingEdges, ∀ u ∈ H.internal, ∀ v ∈ H.border ∩ G.internal,
          ((e.1.vertex = u ∧ e.2.vertex = v) ∨ (e.1.vertex = v ∧ e.2.vertex = u)) →
            e ∈ G.danglingEdges ∧ u ∈ G.border)) ∧
      ((H.toDigraph ⊔ G.toDigraph).IsAcyclic ∧ (H.toDigraph ⊔ G.toDigraph).IsChainFinite) ∧
      (∀ v ∈ H.border ∩ G.border, ∀ e₁ ∈ H.edges, ∀ e₂ ∈ G.edges, ∀ p : Pi,
        (e₁.1 = ⟨v, p⟩ ∨ e₁.2 = ⟨v, p⟩) → ¬ (e₂.1 = ⟨v, p⟩ ∨ e₂.2 = ⟨v, p⟩)) := by
  rw [border_coherence_iff hdisj.symm, border_coherence_iff hdisj]; constructor
  · intro h
    have hHJ := le_join_left h; have hGJ := le_join_right h
    have hdig : (H.join G).toDigraph = H.toDigraph ⊔ G.toDigraph := by
      ext u v; simp only [toDigraph_adj, Digraph.sup_adj, adj_iff, join_edges h, Set.mem_union]
      exact ⟨fun ⟨p, q, hpq⟩ ↦ hpq.imp (fun h1 ↦ ⟨p, q, h1⟩) (fun h2 ↦ ⟨p, q, h2⟩),
        fun h12 ↦ h12.elim (fun ⟨p, q, h1⟩ ↦ ⟨p, q, Or.inl h1⟩)
          (fun ⟨p, q, h2⟩ ↦ ⟨p, q, Or.inr h2⟩)⟩
    refine ⟨fun u hu v hv hpos ↦ (H.join G).unique_pos
        ((join_verts h).symm ▸ Or.inr hu) ((join_verts h).symm ▸ Or.inl hv) hpos,
      ⟨fun e heG heH ↦ ?_, fun e heH heG ↦ ?_⟩,
      ⟨hdig ▸ (H.join G).acyclic, hdig ▸ (H.join G).chainFinite⟩,
      fun v ⟨hvH, hvG⟩ e₁ he₁ e₂ he₂ p h₁ h₂ ↦ ?_⟩
    · rw [le_iff_eq_induce_internal.mp hHJ, induce_edges,
        Set.inter_eq_right.mpr (internal_subset_of_le hHJ)]
      exact ⟨edges_subset_of_le hGJ heG, heH⟩
    · rw [le_iff_eq_induce_internal.mp hGJ, induce_edges,
        Set.inter_eq_right.mpr (internal_subset_of_le hGJ)]
      exact ⟨edges_subset_of_le hHJ heH, heG⟩
    · have hs₁₂ := (H.join G).port_saturated (edges_subset_of_le hHJ he₁)
        (edges_subset_of_le hGJ he₂)
      have hs₂₁ := (H.join G).port_saturated (edges_subset_of_le hGJ he₂)
        (edges_subset_of_le hHJ he₁)
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · have he₂' := hs₁₂.2.mp (h₁.trans h₂.symm)
        exact Set.disjoint_left.mp hdisj
          ((H.edges_not_both_border he₁).resolve_left
            (H.not_mem_internal_of_mem_border (congrArg PortRef.vertex h₁ ▸ hvH)))
          (congrArg PortRef.vertex he₂' ▸ (G.edges_not_both_border he₂).resolve_left
            (G.not_mem_internal_of_mem_border (congrArg PortRef.vertex h₂ ▸ hvG)))
      · exact hs₁₂.1 (h₁.trans h₂.symm)
      · exact hs₂₁.1 (h₂.trans h₁.symm)
      · have he₁' := hs₁₂.2.mpr (h₁.trans h₂.symm)
        exact Set.disjoint_left.mp hdisj
          ((H.edges_not_both_border he₁).resolve_right
            (H.not_mem_internal_of_mem_border (congrArg PortRef.vertex h₁ ▸ hvH)))
          (congrArg PortRef.vertex he₁' ▸ (G.edges_not_both_border he₂).resolve_right
            (G.not_mem_internal_of_mem_border (congrArg PortRef.vertex h₂ ▸ hvG)))
  · rintro ⟨hpos, ⟨hcohG, hcohH⟩, ⟨hacyc, hcf⟩, hport⟩
    have hB : BorderedPortGraph.Compatible H.toBorderedPortGraph G.toBorderedPortGraph := by
      rw [BorderedPortGraph.compatible_iff_of_disjoint_internal hdisj]
      refine ⟨hcohH, hcohG, fun v hv p ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ ↦ ?_⟩
      rcases hq₁ with hq₁ | hq₁ <;> rcases hq₂ with hq₂ | hq₂
      · exact hport v hv _ hq₁ _ hq₂ p (Or.inl rfl) (Or.inl rfl)
      · exact hport v hv _ hq₁ _ hq₂ p (Or.inl rfl) (Or.inr rfl)
      · exact hport v hv _ hq₁ _ hq₂ p (Or.inr rfl) (Or.inl rfl)
      · exact hport v hv _ hq₁ _ hq₂ p (Or.inr rfl) (Or.inr rfl)
    let KB := H.toBorderedPortGraph.join G.toBorderedPortGraph
    have hKB_dig : KB.1.toDigraph = H.toDigraph ⊔ G.toDigraph := by
      rw [← bordered_toDigraph_eq KB]; ext u v; dsimp only [KB]
      simp only [BorderedPortGraph.toDigraph_adj, Digraph.sup_adj, BorderedPortGraph.adj_iff,
        BorderedPortGraph.join_edges hB, Set.mem_union, toDigraph_adj, adj_iff]
      exact ⟨fun ⟨p, q, hpq⟩ ↦ hpq.imp (fun h1 ↦ ⟨p, q, h1⟩) (fun h2 ↦ ⟨p, q, h2⟩),
        fun h12 ↦ h12.elim (fun ⟨p, q, h1⟩ ↦ ⟨p, q, Or.inl h1⟩)
          (fun ⟨p, q, h2⟩ ↦ ⟨p, q, Or.inr h2⟩)⟩
    have hKB_verts : KB.1.verts = H.verts ∪ G.verts :=
      (bordered_verts_eq KB).symm.trans (BorderedPortGraph.join_verts hB)
    let K : CausalGraph X Pi Sigma :=
      ⟨KB.1, { toIsBorderedPortGraph := KB.2, acyclic := hKB_dig ▸ hacyc,
               chainFinite := hKB_dig ▸ hcf,
               unique_pos := fun u hu v hv huv ↦ by
                 rw [hKB_verts] at hu hv
                 rcases hu with huH | huG <;> rcases hv with hvH | hvG
                 · exact H.unique_pos huH hvH huv
                 · exact (hpos v hvG u huH huv.symm).symm
                 · exact hpos u huG v hvH huv
                 · exact G.unique_pos huG hvG huv }⟩
    exact ⟨K, toBorderedPortGraph_le_iff.mp (BorderedPortGraph.le_join_left hB),
      toBorderedPortGraph_le_iff.mp (BorderedPortGraph.le_join_right hB)⟩

theorem disjoint_verts_of_disjoint_posSet {G H : CausalGraph X Pi Sigma}
    (hpos : Disjoint (Name.posSet G.verts) (Name.posSet H.verts)) : Disjoint G.verts H.verts :=
  Set.disjoint_left.mpr fun _ huG huH ↦
    Set.disjoint_left.mp hpos (Name.pos_mem_posSet huG) (Name.pos_mem_posSet huH)

private lemma adj_mem_verts {G : CausalGraph X Pi Sigma} {u v : Name X}
    (h : G.toDigraph.Adj u v) : u ∈ G.verts ∧ v ∈ G.verts :=
  let ⟨_, _, hpq⟩ := G.adj_iff.mp ((G.toDigraph_adj u v).mp h); G.edges_mem_verts hpq

private lemma transGen_sup_of_disjoint_verts {G H : CausalGraph X Pi Sigma}
    (hverts : Disjoint G.verts H.verts) {x y : Name X}
    (h : TransGen (H.toDigraph ⊔ G.toDigraph).Adj x y) :
    (TransGen H.toDigraph.Adj x y ∧ x ∈ H.verts) ∨
      (TransGen G.toDigraph.Adj x y ∧ x ∈ G.verts) := by
  induction h with
  | @single b hab =>
    exact hab.imp (fun hH ↦ ⟨.single hH, (adj_mem_verts hH).1⟩)
      (fun hG ↦ ⟨.single hG, (adj_mem_verts hG).1⟩)
  | @tail b c _ hbc ih =>
    rcases ih with ⟨htH, hxH⟩ | ⟨htG, hxG⟩ <;> rcases hbc with hH | hG
    · exact Or.inl ⟨htH.tail hH, hxH⟩
    · obtain ⟨_, _, hlast⟩ := TransGen.tail'_iff.mp htH
      exact absurd (adj_mem_verts hG).1 (Set.disjoint_left.mp hverts.symm (adj_mem_verts hlast).2)
    · obtain ⟨_, _, hlast⟩ := TransGen.tail'_iff.mp htG
      exact absurd (adj_mem_verts hH).1 (Set.disjoint_left.mp hverts (adj_mem_verts hlast).2)
    · exact Or.inr ⟨htG.tail hG, hxG⟩

/-- Causal graphs whose vertex sets occupy disjoint sets of spatial positions are compatible. -/
theorem compatible_of_disjoint_posSet_verts {G H : CausalGraph X Pi Sigma}
    (hpos : Disjoint (Name.posSet G.verts) (Name.posSet H.verts)) : Compatible G H := by
  apply Compatible.symm
  have hverts := disjoint_verts_of_disjoint_posSet hpos
  have hI : Disjoint H.internal G.internal :=
    hverts.symm.mono (fun _ h ↦ H.mem_verts_iff.mpr (Or.inl h))
      (fun _ h ↦ G.mem_verts_iff.mpr (Or.inl h))
  have hacyc : (H.toDigraph ⊔ G.toDigraph).IsAcyclic := fun u hu ↦
    (transGen_sup_of_disjoint_verts hverts hu).elim (fun h ↦ H.acyclic u h.1)
      (fun h ↦ G.acyclic u h.1)
  rw [compatible_iff_of_disjoint hI]
  refine ⟨fun u hu v hv hp ↦ absurd (hp ▸ Name.pos_mem_posSet hv)
      (Set.disjoint_left.mp hpos (Name.pos_mem_posSet hu)),
    ⟨fun _ _ _ _ v hv _ ↦ absurd (H.mem_verts_iff.mpr (Or.inl hv.2))
      (Set.disjoint_left.mp hverts (G.mem_verts_iff.mpr (Or.inr hv.1))),
     fun _ _ _ _ v hv _ ↦ absurd (H.mem_verts_iff.mpr (Or.inr hv.1))
      (Set.disjoint_left.mp hverts (G.mem_verts_iff.mpr (Or.inl hv.2)))⟩,
    ⟨hacyc, (isChainFinite_iff_no_infinite_walk hacyc).mpr ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩⟩,
    fun v hv _ _ _ _ _ _ _ ↦ absurd (H.mem_verts_iff.mpr (Or.inr hv.1))
      (Set.disjoint_left.mp hverts (G.mem_verts_iff.mpr (Or.inr hv.2)))⟩
  · rcases hf 0 with h0 | h0
    · refine H.acyclic.not_exists_infinite_forward_walk H.chainFinite ⟨f, fun n ↦ ?_⟩
      induction n with
      | zero => exact h0
      | succ n ih => exact (hf (n + 1)).resolve_right fun hG ↦
          Set.disjoint_left.mp hverts (adj_mem_verts hG).1 (adj_mem_verts ih).2
    · refine G.acyclic.not_exists_infinite_forward_walk G.chainFinite ⟨f, fun n ↦ ?_⟩
      induction n with
      | zero => exact h0
      | succ n ih => exact (hf (n + 1)).resolve_left fun hH ↦
          Set.disjoint_left.mp hverts (adj_mem_verts ih).2 (adj_mem_verts hH).1
  · rcases hf 0 with h0 | h0
    · refine H.acyclic.not_exists_infinite_backward_walk H.chainFinite ⟨f, fun n ↦ ?_⟩
      induction n with
      | zero => exact h0
      | succ n ih => exact (hf (n + 1)).resolve_right fun hG ↦
          Set.disjoint_left.mp hverts (adj_mem_verts hG).2 (adj_mem_verts ih).1
    · refine G.acyclic.not_exists_infinite_backward_walk G.chainFinite ⟨f, fun n ↦ ?_⟩
      induction n with
      | zero => exact h0
      | succ n ih => exact (hf (n + 1)).resolve_left fun hH ↦
          Set.disjoint_left.mp hverts (adj_mem_verts ih).1 (adj_mem_verts hH).2

theorem compatible_iff_disjoint_posSet_of_disjoint_verts {G H : CausalGraph X Pi Sigma}
    (hverts : Disjoint G.verts H.verts) :
    Compatible G H ↔ Disjoint (Name.posSet G.verts) (Name.posSet H.verts) :=
  ⟨fun h ↦ Set.disjoint_left.mpr fun _ ⟨_, ht₁⟩ ⟨_, ht₂⟩ ↦ Set.disjoint_left.mp hverts ht₁
      ((G.join H).unique_pos (verts_subset_of_le (le_join_left h) ht₁)
        (verts_subset_of_le (le_join_right h) ht₂) rfl ▸ ht₂),
   compatible_of_disjoint_posSet_verts⟩

end Join

/-! ### 5. Interior and Boundary Position Sets -/

section Boundary
variable {X Pi Sigma : Type*}

/-- Interior positions `S⁻` of a position set `S` in `G`. -/
def interior (G : CausalGraph X Pi Sigma) (S : Set X) : Set X :=
  {x ∈ Name.posSet G.internal | Name.posSet (G.inducePos {x}).verts ⊆ S}
theorem interior_def (G : CausalGraph X Pi Sigma) (S : Set X) :
    G.interior S = {x ∈ Name.posSet G.internal | Name.posSet (G.inducePos {x}).verts ⊆ S} := by
  rfl
@[simp, grind =] theorem mem_interior_iff {G : CausalGraph X Pi Sigma} {S : Set X} {x : X} :
    x ∈ G.interior S ↔
      x ∈ Name.posSet G.internal ∧ Name.posSet (G.inducePos {x}).verts ⊆ S := by rfl

/-- Boundary positions `S \ G.interior S` of a position set `S` in `G`. -/
def boundary (G : CausalGraph X Pi Sigma) (S : Set X) : Set X := S \ G.interior S
theorem boundary_def (G : CausalGraph X Pi Sigma) (S : Set X) :
    G.boundary S = S \ G.interior S := by rfl
@[simp, grind =] theorem mem_boundary_iff {G : CausalGraph X Pi Sigma} {S : Set X} {x : X} :
    x ∈ G.boundary S ↔ x ∈ S ∧ x ∉ G.interior S := by rfl
theorem interior_subset (G : CausalGraph X Pi Sigma) (S : Set X) : G.interior S ⊆ S := by
  rintro x ⟨⟨t, ht⟩, hsub⟩
  refine hsub ⟨t, (G.inducePos {x}).mem_verts_iff.mpr (Or.inl ?_)⟩
  rw [inducePos_internal]; exact ⟨ht, rfl⟩
theorem interior_union_boundary (G : CausalGraph X Pi Sigma) (S : Set X) :
    G.interior S ∪ G.boundary S = S := Set.union_sdiff_cancel (G.interior_subset S)
theorem disjoint_interior_boundary (G : CausalGraph X Pi Sigma) (S : Set X) :
    Disjoint (G.interior S) (G.boundary S) := disjoint_sdiff_self_right
@[simp] theorem interior_inducePos_self (G : CausalGraph X Pi Sigma) (S : Set X) :
    (G.inducePos S).interior S = G.interior S := by
  ext x; simp only [mem_interior_iff, posSet_internal_inducePos, Set.mem_inter_iff]
  refine ⟨fun ⟨⟨hxG, hxS⟩, hsub⟩ ↦ ⟨hxG, ?_⟩, fun ⟨hxG, hsub⟩ ↦ ?_⟩
  · rwa [inducePos_inducePos, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hxS)] at hsub
  · have hxS : x ∈ S := G.interior_subset S ⟨hxG, hsub⟩
    refine ⟨⟨hxG, hxS⟩, ?_⟩
    rwa [inducePos_inducePos, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hxS)]
@[simp] theorem boundary_inducePos_self (G : CausalGraph X Pi Sigma) (S : Set X) :
    (G.inducePos S).boundary S = G.boundary S := by
  rw [boundary_def, boundary_def, interior_inducePos_self]

/-- Every internal vertex `u` of `G.inducePos S` (with `S ⊆ Name.posSet G.internal`) whose
position lies in `G.boundary S` is incident to a dangling edge of `G.inducePos S` reaching an
external vertex `v ∈ G.verts \ (G.inducePos S).internal`. -/
theorem exists_danglingEdge_of_mem_boundary (G : CausalGraph X Pi Sigma) {S : Set X}
    (hS : S ⊆ Name.posSet G.internal) {u : Name X}
    (hu : u ∈ (G.inducePos S).internal) (hbound : u.pos ∈ G.boundary S) :
    ∃ v ∈ G.verts \ (G.inducePos S).internal, ∃ e ∈ (G.inducePos S).danglingEdges,
      (e.1.vertex = u ∧ e.2.vertex = v) ∨ (e.1.vertex = v ∧ e.2.vertex = u) := by
  have hu' : u ∈ G.internal ∧ u.pos ∈ S := by simpa [inducePos_internal] using hu
  have hnotSub : ¬ Name.posSet (G.inducePos {u.pos}).verts ⊆ S :=
    fun hsub ↦ (mem_boundary_iff.mp hbound).2 ⟨hS hu'.2, hsub⟩
  obtain ⟨z, ⟨tz, hzV⟩, hzS⟩ := Set.not_subset.mp hnotSub
  let v : Name X := ⟨tz, z⟩
  have hve : ∃ e ∈ G.edges, (e.1.vertex = u ∧ e.2.vertex = v) ∨
      (e.1.vertex = v ∧ e.2.vertex = u) := by
    rcases (G.inducePos {u.pos}).mem_verts_iff.mp hzV with hzI | hzB
    · rw [inducePos_internal] at hzI
      have hvpos : z = u.pos := Set.mem_singleton_iff.mp (Name.mem_liftPos_iff.mp hzI.2)
      exact absurd (hvpos ▸ hu'.2) hzS
    · rw [inducePos_border] at hzB; obtain ⟨_, e, he, heI, hev⟩ := hzB; refine ⟨e, he, ?_⟩
      rcases heI with h1 | h2 <;> rcases hev with h1v | h2v
      · have hvpos : z = u.pos := (congrArg Name.pos h1v).symm.trans
          (Set.mem_singleton_iff.mp (Name.mem_liftPos_iff.mp h1.2))
        exact absurd (hvpos ▸ hu'.2) hzS
      · exact Or.inl ⟨G.unique_pos (G.mem_verts_iff.mpr (Or.inl h1.1))
          (G.mem_verts_iff.mpr (Or.inl hu'.1)) h1.2, h2v⟩
      · exact Or.inr ⟨h1v, G.unique_pos (G.mem_verts_iff.mpr (Or.inl h2.1))
          (G.mem_verts_iff.mpr (Or.inl hu'.1)) h2.2⟩
      · have hvpos : z = u.pos := (congrArg Name.pos h2v).symm.trans
          (Set.mem_singleton_iff.mp (Name.mem_liftPos_iff.mp h2.2))
        exact absurd (hvpos ▸ hu'.2) hzS
  obtain ⟨e, he, huv⟩ := hve
  have hvV : v ∈ G.verts :=
    huv.elim (fun h ↦ h.2 ▸ (G.edges_mem_verts he).2) (fun h ↦ h.1 ▸ (G.edges_mem_verts he).1)
  have hvNot : v ∉ (G.inducePos S).internal := fun hvI ↦ by
    rw [inducePos_internal] at hvI; exact hzS hvI.2
  have heIndI : e.1.vertex ∈ G.internal ∩ Name.liftPos S ∨
      e.2.vertex ∈ G.internal ∩ Name.liftPos S :=
    huv.elim (fun h ↦ Or.inl (h.1.symm ▸ hu')) (fun h ↦ Or.inr (h.2.symm ▸ hu'))
  have heInd : e ∈ (G.inducePos S).edges := by rw [inducePos_edges]; exact ⟨he, heIndI⟩
  have hvB : v ∈ (G.inducePos S).border := by
    rw [inducePos_border]
    have hvNot' : v ∉ G.internal ∩ Name.liftPos S := by rwa [← inducePos_internal]
    exact ⟨⟨hvV, hvNot'⟩, e, he, heIndI, huv.elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.1)⟩
  refine ⟨v, ⟨hvV, hvNot⟩, e, (G.inducePos S).mem_danglingEdges_iff.mpr ⟨heInd, ?_⟩, huv⟩
  exact huv.elim (fun h ↦ Or.inr (h.2.symm ▸ hvB)) (fun h ↦ Or.inl (h.1.symm ▸ hvB))

theorem exists_internal_danglingEdge_of_mem_boundary (G : CausalGraph X Pi Sigma) {S : Set X}
    (hS : S ⊆ Name.posSet G.internal) (hsub : (G.inducePos S).verts ⊆ G.internal)
    {u : Name X} (hu : u ∈ (G.inducePos S).internal) (hbound : u.pos ∈ G.boundary S) :
    ∃ v ∈ G.internal \ (G.inducePos S).internal, ∃ e ∈ (G.inducePos S).danglingEdges,
      (e.1.vertex = u ∧ e.2.vertex = v) ∨ (e.1.vertex = v ∧ e.2.vertex = u) := by
  obtain ⟨v, ⟨_, hvNot⟩, e, heDang, huv⟩ := G.exists_danglingEdge_of_mem_boundary hS hu hbound
  have hvB : v ∈ (G.inducePos S).border := by
    rcases ((G.inducePos S).mem_danglingEdges_iff.mp heDang).2 with h1 | h2 <;>
      rcases huv with ⟨hu1, hv2⟩ | ⟨hv1, hu2⟩
    · exact absurd (hu1 ▸ h1) ((G.inducePos S).not_mem_border_of_mem_internal hu)
    · exact hv1 ▸ h1
    · exact hv2 ▸ h2
    · exact absurd (hu2 ▸ h2) ((G.inducePos S).not_mem_border_of_mem_internal hu)
  exact ⟨v, ⟨hsub ((G.inducePos S).mem_verts_iff.mpr (Or.inr hvB)), hvNot⟩, e, heDang, huv⟩

end Boundary

end CausalGraph

/-! ### 6. Vertex Renamings and Closed Graph Families -/

/-- A vertex renaming on position set `X`, specified by a spatial bijection `posEquiv : X ≃ X` and
a position-dependent integer time-tag offset `timeOffset : X → ℤ`. -/
@[ext] structure Renaming (X : Type*) where
  /-- Bijective action of the renaming on spatial positions. -/
  posEquiv : X ≃ X
  /-- Integer time-tag shift applied at each position. -/
  timeOffset : X → ℤ

namespace Renaming
variable {X Pi Sigma : Type*}

/-- Underlying position-to-name map `x ↦ ⟨R.timeOffset x, R.posEquiv x⟩` of a renaming `R`. -/
def toMap (R : Renaming X) (x : X) : Name X := ⟨R.timeOffset x, R.posEquiv x⟩
theorem bijective_pos_comp_toMap (R : Renaming X) : Bijective (Name.pos ∘ R.toMap) :=
  R.posEquiv.bijective

/-- Constructs a `Renaming X` from `f : X → Name X` with bijective `Name.pos ∘ f`. -/
noncomputable def ofMap (f : X → Name X) (hf : Bijective (Name.pos ∘ f)) : Renaming X where
  posEquiv := Equiv.ofBijective (Name.pos ∘ f) hf
  timeOffset x := (f x).time

@[simp] theorem ofMap_posEquiv_apply (f : X → Name X) (hf : Bijective (Name.pos ∘ f)) (x : X) :
    (ofMap f hf).posEquiv x = (f x).pos := by rfl
@[simp] theorem ofMap_timeOffset (f : X → Name X) (hf : Bijective (Name.pos ∘ f)) (x : X) :
    (ofMap f hf).timeOffset x = (f x).time := by rfl
@[simp] theorem ofMap_toMap (R : Renaming X) : ofMap R.toMap R.bijective_pos_comp_toMap = R := by
  ext x <;> rfl

/-- Identity renaming on `X`. -/
def refl (X : Type*) : Renaming X := ⟨Equiv.refl X, fun _ ↦ 0⟩
/-- Inverse renaming of `R`. -/
def symm (R : Renaming X) : Renaming X :=
  ⟨R.posEquiv.symm, fun y ↦ -R.timeOffset (R.posEquiv.symm y)⟩
/-- Diagrammatic composition `R₁.trans R₂` applying `R₁` followed by `R₂`. -/
def trans (R₁ R₂ : Renaming X) : Renaming X :=
  ⟨R₁.posEquiv.trans R₂.posEquiv, fun x ↦ R₁.timeOffset x + R₂.timeOffset (R₁.posEquiv x)⟩
/-- Functional composition `R₂.comp R₁ = R₁.trans R₂`. -/
def comp (R₂ R₁ : Renaming X) : Renaming X := R₁.trans R₂

@[simp] theorem symm_symm (R : Renaming X) : R.symm.symm = R := by ext x <;> simp [symm]
@[simp] theorem trans_symm (R : Renaming X) : R.trans R.symm = refl X := by
  ext x <;> simp [trans, symm, refl]
@[simp] theorem symm_trans (R : Renaming X) : R.symm.trans R = refl X := by
  ext x <;> simp [trans, symm, refl]

/-- Equivalence on `Name X` induced by `R`, sending `⟨t, y⟩` to
`⟨t + R.timeOffset y, R.posEquiv y⟩` (`Name.timeShift t (R.toMap y)`). -/
def toNameEquiv (R : Renaming X) : Name X ≃ Name X where
  toFun u := ⟨u.time + R.timeOffset u.pos, R.posEquiv u.pos⟩
  invFun u := ⟨u.time - R.timeOffset (R.posEquiv.symm u.pos), R.posEquiv.symm u.pos⟩
  left_inv u := by ext <;> simp
  right_inv u := by ext <;> simp

theorem toNameEquiv_eq_timeShift (R : Renaming X) (t : ℤ) (y : X) :
    R.toNameEquiv ⟨t, y⟩ = Name.timeShift t (R.toMap y) := by rfl
@[simp, grind =] theorem toNameEquiv_time (R : Renaming X) (u : Name X) :
    (R.toNameEquiv u).time = u.time + R.timeOffset u.pos := by rfl
@[simp, grind =] theorem toNameEquiv_pos (R : Renaming X) (u : Name X) :
    (R.toNameEquiv u).pos = R.posEquiv u.pos := by rfl
@[simp] theorem toNameEquiv_ofMap (f : X → Name X) (hf : Bijective (Name.pos ∘ f)) (t : ℤ)
    (y : X) : (ofMap f hf).toNameEquiv ⟨t, y⟩ = Name.timeShift t (f y) := by rfl
@[simp] theorem toNameEquiv_refl : (refl X).toNameEquiv = Equiv.refl (Name X) := by
  ext u <;> simp [refl]
@[simp] theorem toNameEquiv_trans (R₁ R₂ : Renaming X) :
    (R₁.trans R₂).toNameEquiv = R₁.toNameEquiv.trans R₂.toNameEquiv := by
  ext u <;> simp [trans, Int.add_assoc]
@[simp] theorem toNameEquiv_symm (R : Renaming X) : R.symm.toNameEquiv = R.toNameEquiv.symm := by
  ext u : 1; apply R.toNameEquiv.injective
  rw [Equiv.apply_symm_apply, ← Equiv.trans_apply, ← toNameEquiv_trans, symm_trans,
    toNameEquiv_refl, Equiv.refl_apply]
@[simp] theorem posSet_image_toNameEquiv (R : Renaming X) (U : Set (Name X)) :
    Name.posSet (R.toNameEquiv '' U) = R.posEquiv '' Name.posSet U := by
  ext y; simp only [Name.mem_posSet_iff, Set.mem_image]
  refine ⟨fun ⟨_, u, hu, htu⟩ ↦ ⟨u.pos, ⟨u.time, hu⟩, congrArg Name.pos htu⟩, ?_⟩
  rintro ⟨x, ⟨t, ht⟩, rfl⟩; exact ⟨t + R.timeOffset x, ⟨t, x⟩, ht, Name.ext rfl rfl⟩
@[simp] theorem image_toNameEquiv_liftPos (R : Renaming X) (S : Set X) :
    R.toNameEquiv '' Name.liftPos S = Name.liftPos (R.posEquiv '' S) := by
  ext u; simp only [Set.mem_image, Name.mem_liftPos_iff]
  refine ⟨fun ⟨v, hv, hvu⟩ ↦ ⟨v.pos, hv, hvu ▸ toNameEquiv_pos R v⟩, fun ⟨x, hx, hxu⟩ ↦ ?_⟩
  refine ⟨R.toNameEquiv.symm u, ?_, R.toNameEquiv.apply_symm_apply u⟩
  rw [← toNameEquiv_symm, toNameEquiv_pos]
  exact (show R.symm.posEquiv u.pos = x from R.posEquiv.symm_apply_eq.mpr hxu.symm) ▸ hx

/-- Action `R.actGraph G` of a renaming `R` on a causal graph `G` via
`BorderedPortGraph.mapEquiv R.toNameEquiv`. -/
def actGraph (R : Renaming X) (G : CausalGraph X Pi Sigma) : CausalGraph X Pi Sigma :=
  ⟨(G.toBorderedPortGraph.mapEquiv R.toNameEquiv).1, by
    let M := G.toBorderedPortGraph.mapEquiv R.toNameEquiv
    let φ : M.toDigraph.Iso G.toDigraph :=
      ⟨R.toNameEquiv.symm, fun {a b} ↦ by
        rw [CausalGraph.toDigraph_adj, M.toDigraph_adj,
          G.toBorderedPortGraph.mapEquiv_adj R.toNameEquiv a b]; rfl⟩
    refine { toIsBorderedPortGraph := M.2
             acyclic := bordered_toDigraph_eq M ▸ φ.isAcyclic_iff.mpr G.acyclic
             chainFinite := bordered_toDigraph_eq M ▸ φ.isChainFinite_iff.mpr G.chainFinite
             unique_pos := fun u hu v hv hpos ↦ ?_ }
    rw [← bordered_verts_eq M, G.toBorderedPortGraph.mapEquiv_verts R.toNameEquiv] at hu hv
    rcases hu with ⟨u₀, hu₀, rfl⟩; rcases hv with ⟨v₀, hv₀, rfl⟩
    exact congrArg R.toNameEquiv (G.unique_pos hu₀ hv₀ (R.posEquiv.injective hpos))⟩

@[simp] private theorem toBorderedPortGraph_actGraph (R : Renaming X)
    (G : CausalGraph X Pi Sigma) :
    (R.actGraph G).toBorderedPortGraph = G.toBorderedPortGraph.mapEquiv R.toNameEquiv := by rfl
@[simp, grind =] theorem actGraph_internal (R : Renaming X) (G : CausalGraph X Pi Sigma) :
    (R.actGraph G).internal = R.toNameEquiv '' G.internal :=
  G.toBorderedPortGraph.mapEquiv_internal R.toNameEquiv
@[simp, grind =] theorem actGraph_border (R : Renaming X) (G : CausalGraph X Pi Sigma) :
    (R.actGraph G).border = R.toNameEquiv '' G.border :=
  G.toBorderedPortGraph.mapEquiv_border R.toNameEquiv
@[simp, grind =] theorem actGraph_verts (R : Renaming X) (G : CausalGraph X Pi Sigma) :
    (R.actGraph G).verts = R.toNameEquiv '' G.verts :=
  G.toBorderedPortGraph.mapEquiv_verts R.toNameEquiv
@[simp, grind =] theorem actGraph_edges (R : Renaming X) (G : CausalGraph X Pi Sigma) :
    (R.actGraph G).edges =
      Prod.map (PortRef.mapEquiv R.toNameEquiv) (PortRef.mapEquiv R.toNameEquiv) '' G.edges :=
  G.toBorderedPortGraph.mapEquiv_edges R.toNameEquiv
@[simp, grind =] theorem actGraph_state (R : Renaming X) (G : CausalGraph X Pi Sigma)
    (u : Name X) : (R.actGraph G).state u = G.state (R.toNameEquiv.symm u) :=
  G.toBorderedPortGraph.mapEquiv_state R.toNameEquiv u
@[simp] theorem actGraph_adj (R : Renaming X) (G : CausalGraph X Pi Sigma) (u v : Name X) :
    (R.actGraph G).Adj u v ↔ G.Adj (R.toNameEquiv.symm u) (R.toNameEquiv.symm v) :=
  G.toBorderedPortGraph.mapEquiv_adj R.toNameEquiv u v
@[simp] theorem actGraph_refl (G : CausalGraph X Pi Sigma) : (refl X).actGraph G = G := by
  apply CausalGraph.toBorderedPortGraph_injective
  rw [toBorderedPortGraph_actGraph, toNameEquiv_refl, BorderedPortGraph.mapEquiv_refl]
@[simp] theorem actGraph_trans (R₁ R₂ : Renaming X) (G : CausalGraph X Pi Sigma) :
    R₂.actGraph (R₁.actGraph G) = (R₁.trans R₂).actGraph G := by
  apply CausalGraph.toBorderedPortGraph_injective
  rw [toBorderedPortGraph_actGraph, toBorderedPortGraph_actGraph,
    BorderedPortGraph.mapEquiv_trans, ← toNameEquiv_trans, toBorderedPortGraph_actGraph]
theorem comp_actGraph (R₂ R₁ : Renaming X) (G : CausalGraph X Pi Sigma) :
    (R₂.comp R₁).actGraph G = R₂.actGraph (R₁.actGraph G) := (actGraph_trans R₁ R₂ G).symm
theorem symm_actGraph_actGraph (R : Renaming X) (G : CausalGraph X Pi Sigma) :
    R.symm.actGraph (R.actGraph G) = G := by simp
theorem actGraph_symm_actGraph (R : Renaming X) (G : CausalGraph X Pi Sigma) :
    R.actGraph (R.symm.actGraph G) = G := by simp
theorem actGraph_induce (R : Renaming X) (G : CausalGraph X Pi Sigma) (U : Set (Name X)) :
    R.actGraph (G.induce U) = (R.actGraph G).induce (R.toNameEquiv '' U) :=
  CausalGraph.toBorderedPortGraph_injective
    (G.toBorderedPortGraph.mapEquiv_induce R.toNameEquiv U)
theorem actGraph_inducePos (R : Renaming X) (G : CausalGraph X Pi Sigma) (S : Set X) :
    R.actGraph (G.inducePos S) = (R.actGraph G).inducePos (R.posEquiv '' S) := by
  rw [CausalGraph.inducePos_def, CausalGraph.inducePos_def, actGraph_induce,
    image_toNameEquiv_liftPos]
@[simp] theorem actGraph_le_iff (R : Renaming X) {H G : CausalGraph X Pi Sigma} :
    R.actGraph H ≤ R.actGraph G ↔ H ≤ G := by
  have hmono : ∀ (R' : Renaming X) {A B : CausalGraph X Pi Sigma},
      A ≤ B → R'.actGraph A ≤ R'.actGraph B := by
    rintro R' _ B ⟨U, rfl⟩; exact ⟨R'.toNameEquiv '' U, R'.actGraph_induce B U⟩
  exact ⟨fun h ↦ by simpa using hmono R.symm h, hmono R⟩
@[simp] theorem compatible_actGraph_iff (R : Renaming X) {G H : CausalGraph X Pi Sigma} :
    CausalGraph.Compatible (R.actGraph G) (R.actGraph H) ↔ CausalGraph.Compatible G H := by
  refine ⟨fun ⟨K, hG, hH⟩ ↦ ⟨R.symm.actGraph K, ?_, ?_⟩,
    fun ⟨K, hG, hH⟩ ↦ ⟨R.actGraph K, (R.actGraph_le_iff).mpr hG, (R.actGraph_le_iff).mpr hH⟩⟩
  · simpa using (R.symm.actGraph_le_iff).mpr hG
  · simpa using (R.symm.actGraph_le_iff).mpr hH
theorem actGraph_join (R : Renaming X) (G H : CausalGraph X Pi Sigma) :
    R.actGraph (G.join H) = (R.actGraph G).join (R.actGraph H) := by
  classical
  by_cases h : CausalGraph.Compatible G H
  · have hR := (R.compatible_actGraph_iff).mpr h
    apply CausalGraph.toBorderedPortGraph_injective
    rw [toBorderedPortGraph_actGraph, CausalGraph.toBorderedPortGraph_join h,
      BorderedPortGraph.mapEquiv_join, CausalGraph.toBorderedPortGraph_join hR,
      toBorderedPortGraph_actGraph, toBorderedPortGraph_actGraph]
  · have hR : ¬ CausalGraph.Compatible (R.actGraph G) (R.actGraph H) :=
      fun h' ↦ h ((R.compatible_actGraph_iff).mp h')
    have h1 : G.join H = CausalGraph.empty := by rw [CausalGraph.join]; split_ifs; rfl
    have h2 : (R.actGraph G).join (R.actGraph H) = CausalGraph.empty := by
      rw [CausalGraph.join]; split_ifs; rfl
    rw [h1, h2]; ext <;> simp
theorem posSet_actGraph_internal (R : Renaming X) (G : CausalGraph X Pi Sigma) :
    Name.posSet (R.actGraph G).internal = R.posEquiv '' Name.posSet G.internal := by simp
theorem posSet_actGraph_verts (R : Renaming X) (G : CausalGraph X Pi Sigma) :
    Name.posSet (R.actGraph G).verts = R.posEquiv '' Name.posSet G.verts := by simp
@[simp] theorem past_actGraph (R : Renaming X) (G : CausalGraph X Pi Sigma) :
    (R.actGraph G).past = R.toNameEquiv '' G.past :=
  G.toBorderedPortGraph.mapEquiv_past R.toNameEquiv
theorem interior_actGraph (R : Renaming X) (G : CausalGraph X Pi Sigma) (S : Set X) :
    (R.actGraph G).interior (R.posEquiv '' S) = R.posEquiv '' G.interior S := by
  ext y; obtain ⟨x, rfl⟩ := R.posEquiv.surjective y
  have hsing : ({R.posEquiv x} : Set X) = R.posEquiv '' {x} := by simp
  simp only [CausalGraph.mem_interior_iff, actGraph_internal, posSet_image_toNameEquiv,
    Set.mem_image, R.posEquiv.injective.eq_iff, exists_eq_right, hsing, ← actGraph_inducePos,
    actGraph_verts]
  refine ⟨fun ⟨hx, hsub⟩ ↦ ⟨hx, fun z hz ↦ ?_⟩, fun ⟨hx, hsub⟩ ↦ ⟨hx, Set.image_mono hsub⟩⟩
  obtain ⟨w, hw, hwz⟩ := hsub ⟨z, hz, rfl⟩; exact R.posEquiv.injective hwz ▸ hw
theorem boundary_actGraph (R : Renaming X) (G : CausalGraph X Pi Sigma) (S : Set X) :
    (R.actGraph G).boundary (R.posEquiv '' S) = R.posEquiv '' G.boundary S := by
  rw [CausalGraph.boundary_def, CausalGraph.boundary_def, interior_actGraph,
    ← Set.image_sdiff R.posEquiv.injective]

end Renaming

section ClosedFamilies
variable {X Pi Sigma : Type*}

/-- Closure predicate for a family `S` of causal graphs: stability under arbitrary renamings,
induced subgraphs, and compatible vertex-disjoint joins. -/
structure IsClosedFamily (S : Set (CausalGraph X Pi Sigma)) : Prop where
  /-- Closure under vertex renamings. -/
  renaming_mem : ∀ {G : CausalGraph X Pi Sigma}, G ∈ S → ∀ R : Renaming X, R.actGraph G ∈ S
  /-- Downward closure under the induced-subgraph order `≤`. -/
  le_mem : ∀ {G H : CausalGraph X Pi Sigma}, G ∈ S → H ≤ G → H ∈ S
  /-- Closure under compatible joins of vertex-disjoint graphs in `S`. -/
  disjoint_join_mem :
    ∀ {G H : CausalGraph X Pi Sigma},
      G ∈ S → H ∈ S → Disjoint G.verts H.verts → CausalGraph.Compatible G H → G.join H ∈ S

theorem IsClosedFamily.disjoint_posSet_join_mem {S : Set (CausalGraph X Pi Sigma)}
    (hS : IsClosedFamily S) {G H : CausalGraph X Pi Sigma} (hG : G ∈ S) (hH : H ∈ S)
    (hpos : Disjoint (Name.posSet G.verts) (Name.posSet H.verts)) : G.join H ∈ S :=
  hS.disjoint_join_mem hG hH (CausalGraph.disjoint_verts_of_disjoint_posSet hpos)
    (CausalGraph.compatible_of_disjoint_posSet_verts hpos)

theorem isClosedFamily_univ : IsClosedFamily (Set.univ : Set (CausalGraph X Pi Sigma)) where
  renaming_mem _ _ := trivial
  le_mem _ _ := trivial
  disjoint_join_mem _ _ _ _ := trivial

/-- Smallest closed family of causal graphs containing a generator set `L`. -/
def closedClosure (L : Set (CausalGraph X Pi Sigma)) : Set (CausalGraph X Pi Sigma) :=
  ⋂₀ {S : Set (CausalGraph X Pi Sigma) | L ⊆ S ∧ IsClosedFamily S}
theorem closedClosure_def (L : Set (CausalGraph X Pi Sigma)) :
    closedClosure L = ⋂₀ {S : Set (CausalGraph X Pi Sigma) | L ⊆ S ∧ IsClosedFamily S} := by rfl
theorem subset_closedClosure (L : Set (CausalGraph X Pi Sigma)) : L ⊆ closedClosure L :=
  fun _ hG _ hS ↦ hS.1 hG
theorem isClosedFamily_closedClosure (L : Set (CausalGraph X Pi Sigma)) :
    IsClosedFamily (closedClosure L) where
  renaming_mem hG R S hS := hS.2.renaming_mem (hG S hS) R
  le_mem hG hHG S hS := hS.2.le_mem (hG S hS) hHG
  disjoint_join_mem hG hH hdisj hcomp S hS :=
    hS.2.disjoint_join_mem (hG S hS) (hH S hS) hdisj hcomp
theorem closedClosure_minimal {L S : Set (CausalGraph X Pi Sigma)}
    (hS : IsClosedFamily S) (hLS : L ⊆ S) : closedClosure L ⊆ S := fun _ hG ↦ hG S ⟨hLS, hS⟩

end ClosedFamilies

end Papers.arxiv_2609_25188
