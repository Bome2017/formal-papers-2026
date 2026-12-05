module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radford Green, Cornell Holmes, Mee Seong
   Im, "Multisymmetric polynomials on set-theoretic quiver representations", arXiv:2606.16956,
   https://arxiv.org/abs/2606.16956. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.MobiusInversion.MaximalChainBound
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Combinatorics.Quiver.Subquiver

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

/-!
# Directed Multigraphs, Acyclicity, Weights, and Poset Chains

Formalizes Sections 2.1 and 2.3 of Radford Green, Cornell Holmes, and Mee Seong Im,
"Multisymmetric polynomials on set-theoretic quiver representations" (`arXiv:2606.16956`).

## Main declarations

- `Subgraph`: subgraphs $H = (H_V, H_E)$ of an ambient directed multigraph (`Quiver V`), with
  `edgeless`, `ambient`, `IsSpanning`, `OnSet`, `disjointUnion` ($H \star H'$), `restrict`
  ($H|_T$), and `outSubgraph` ($H^\mathrm{out}_T$).
- `Subgraph.Walk`, `Subgraph.IsAcyclic`, `Subgraph.IsSuccessor`, `Subgraph.IsSuccessorClosed`:
  walks, acyclicity (including the finite bounded-length equivalence), and successor closure
  ($H = H^\mathrm{out}_{H_V \setminus T} \star H|_T$).
- `Subgraph.inDeg`, `Subgraph.outDeg`, `Subgraph.sources`, `Subgraph.sinks`,
  `Subgraph.nonSinkSources`: vertex degrees, sources, sinks, and non-sink sources.
- `EdgePoly`, `VertexPoly`, `graphWeight`, `setWeight`, `targetSpec`: commuting edge- and
  vertex-variable monomial weights and the target specialization homomorphism.
- `chainOrderIsoFin`, `chainLen`, `chainProd`, `strictChainFinsetsIcc_erase_top_equiv`:
  canonical enumeration and product API for strict chains in a locally finite poset.

## Source correspondence

- `main.tex`: Section 2.1,
  Figure `\label{fig_00018}`, and Section 2.3.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2606_16956

/-! ### Finite Quiver Total Instances -/

section QuiverInstances

/-- Canonical `Fintype` instance on the edge set `Quiver.Total V` of a finite directed
multigraph. -/
scoped instance instFintypeQuiverTotal {V : Type*} [Fintype V] [Quiver V]
    [∀ a b : V, Fintype (a ⟶ b)] : Fintype (Quiver.Total V) :=
  Fintype.ofEquiv (Σ a b : V, a ⟶ b)
    { toFun := fun ⟨a, b, e⟩ ↦ ⟨a, b, e⟩
      invFun := fun ⟨a, b, e⟩ ↦ ⟨a, b, e⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Canonical `DecidableEq` instance on `Quiver.Total V`. -/
scoped instance instDecidableEqQuiverTotal {V : Type*} [DecidableEq V] [Quiver V]
    [∀ a b : V, DecidableEq (a ⟶ b)] : DecidableEq (Quiver.Total V) :=
  fun e₁ e₂ ↦
    decidable_of_iff
      (∃ (ha : e₁.left = e₂.left) (hb : e₁.right = e₂.right),
        Quiver.homOfEq e₁.hom ha hb = e₂.hom)
      (by
        cases e₁ with | mk l₁ r₁ h₁ =>
        cases e₂ with | mk l₂ r₂ h₂ =>
        dsimp
        constructor
        · rintro ⟨rfl, rfl, h⟩
          simp only [Quiver.homOfEq_rfl] at h
          subst h; rfl
        · intro heq
          cases heq
          exact ⟨rfl, rfl, Quiver.homOfEq_rfl _⟩)

end QuiverInstances

/-! ### Subgraphs, Operations, and Degrees -/

/-- A directed subgraph `H = (verts, edges)` of an ambient directed multigraph `[Quiver V]`. -/
@[ext]
structure Subgraph (V : Type*) [Quiver V] where
  /-- The vertex set $H_V$. -/
  verts : Finset V
  /-- The edge set $H_E$. -/
  edges : Finset (Quiver.Total V)
  /-- Every edge in $H_E$ has its source in $H_V$. -/
  src_mem : ∀ e ∈ edges, e.left ∈ verts
  /-- Every edge in $H_E$ has its target in $H_V$. -/
  tgt_mem : ∀ e ∈ edges, e.right ∈ verts

namespace Subgraph

section BasicOps

variable {V : Type*} [Quiver V]

instance instDecidableEq [DecidableEq V] [∀ a b : V, DecidableEq (a ⟶ b)] :
    DecidableEq (Subgraph V) :=
  fun H₁ H₂ ↦
    decidable_of_iff (H₁.verts = H₂.verts ∧ H₁.edges = H₂.edges)
      ⟨fun ⟨hv, he⟩ ↦ Subgraph.ext hv he, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

instance instFintype [Fintype V] [DecidableEq V] [∀ a b : V, Fintype (a ⟶ b)]
    [∀ a b : V, DecidableEq (a ⟶ b)] : Fintype (Subgraph V) :=
  Fintype.ofEquiv
    { p : Finset V × Finset (Quiver.Total V) //
      ∀ e ∈ p.2, e.left ∈ p.1 ∧ e.right ∈ p.1 }
    { toFun := fun ⟨⟨vs, es⟩, h⟩ ↦
        ⟨vs, es, fun e he ↦ (h e he).1, fun e he ↦ (h e he).2⟩
      invFun := fun H ↦ ⟨⟨H.verts, H.edges⟩, fun e he ↦ ⟨H.src_mem e he, H.tgt_mem e he⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }

end BasicOps

section AmbientSubgraph

/-- The ambient multigraph `G` as a subgraph of itself. -/
def ambient (V : Type*) [Fintype V] [Quiver V] [∀ a b : V, Fintype (a ⟶ b)] : Subgraph V where
  verts := Finset.univ
  edges := Finset.univ
  src_mem _ _ := Finset.mem_univ _
  tgt_mem _ _ := Finset.mem_univ _

@[simp]
theorem ambient_verts {V : Type*} [Fintype V] [Quiver V] [∀ a b : V, Fintype (a ⟶ b)] :
    (ambient V).verts = Finset.univ := rfl

@[simp]
theorem ambient_edges {V : Type*} [Fintype V] [Quiver V] [∀ a b : V, Fintype (a ⟶ b)] :
    (ambient V).edges = Finset.univ := rfl

end AmbientSubgraph

section BasicOps

variable {V : Type*} [Quiver V]

/-- The edgeless subgraph on a vertex subset `U`. -/
def edgeless (U : Finset V) : Subgraph V where
  verts := U
  edges := ∅
  src_mem _ h := False.elim (Finset.notMem_empty _ h)
  tgt_mem _ h := False.elim (Finset.notMem_empty _ h)

@[simp]
theorem edgeless_verts (U : Finset V) : (edgeless U).verts = U := rfl

@[simp]
theorem edgeless_edges (U : Finset V) : (edgeless U).edges = ∅ := rfl

/-- A subgraph `H` is spanning in `G` if `H.verts = Finset.univ`. -/
def IsSpanning [Fintype V] (H : Subgraph V) : Prop :=
  H.verts = Finset.univ

theorem isSpanning_def [Fintype V] (H : Subgraph V) :
    H.IsSpanning = (H.verts = Finset.univ) := rfl

@[simp, grind =]
theorem isSpanning_iff [Fintype V] {H : Subgraph V} :
    H.IsSpanning ↔ H.verts = Finset.univ := Iff.rfl

/-- A subgraph `H` is on `U` if `H.verts = U`. -/
def OnSet (H : Subgraph V) (U : Finset V) : Prop :=
  H.verts = U

theorem onSet_def (H : Subgraph V) (U : Finset V) :
    H.OnSet U = (H.verts = U) := rfl

@[simp, grind =]
theorem onSet_iff {H : Subgraph V} {U : Finset V} :
    H.OnSet U ↔ H.verts = U := Iff.rfl

variable [DecidableEq V]

/-- The union $H_1 \star H_2$ of two subgraphs (used when `Disjoint H₁.edges H₂.edges`). -/
def disjointUnion (H₁ H₂ : Subgraph V) [∀ a b : V, DecidableEq (a ⟶ b)] : Subgraph V where
  verts := H₁.verts ∪ H₂.verts
  edges := H₁.edges ∪ H₂.edges
  src_mem e he := by
    rcases Finset.mem_union.1 he with h | h
    · exact Finset.mem_union_left _ (H₁.src_mem e h)
    · exact Finset.mem_union_right _ (H₂.src_mem e h)
  tgt_mem e he := by
    rcases Finset.mem_union.1 he with h | h
    · exact Finset.mem_union_left _ (H₁.tgt_mem e h)
    · exact Finset.mem_union_right _ (H₂.tgt_mem e h)

@[simp]
theorem disjointUnion_verts (H₁ H₂ : Subgraph V) [∀ a b : V, DecidableEq (a ⟶ b)] :
    (H₁.disjointUnion H₂).verts = H₁.verts ∪ H₂.verts := rfl

@[simp]
theorem disjointUnion_edges (H₁ H₂ : Subgraph V) [∀ a b : V, DecidableEq (a ⟶ b)] :
    (H₁.disjointUnion H₂).edges = H₁.edges ∪ H₂.edges := rfl

theorem disjointUnion_comm (H₁ H₂ : Subgraph V) [∀ a b : V, DecidableEq (a ⟶ b)] :
    H₁.disjointUnion H₂ = H₂.disjointUnion H₁ := by
  ext <;> simp [Finset.union_comm]

theorem disjointUnion_assoc (H₁ H₂ H₃ : Subgraph V) [∀ a b : V, DecidableEq (a ⟶ b)] :
    (H₁.disjointUnion H₂).disjointUnion H₃ = H₁.disjointUnion (H₂.disjointUnion H₃) := by
  ext <;> simp [Finset.union_assoc]

@[simp]
theorem edgeless_disjointUnion (U : Finset V) (H : Subgraph V)
    [∀ a b : V, DecidableEq (a ⟶ b)] (hU : U ⊆ H.verts) :
    (edgeless U).disjointUnion H = H := by
  ext <;> simp [Finset.union_eq_right.2 hU]

@[simp]
theorem disjointUnion_edgeless (H : Subgraph V) (U : Finset V)
    [∀ a b : V, DecidableEq (a ⟶ b)] (hU : U ⊆ H.verts) :
    H.disjointUnion (edgeless U) = H := by
  ext <;> simp [Finset.union_eq_left.2 hU]

/-- Restriction $H|_T$ of a subgraph `H` to vertex set `T` (keeping edges with both endpoints
in `T`). -/
def restrict (H : Subgraph V) (T : Finset V) : Subgraph V where
  verts := T
  edges := H.edges.filter fun e ↦ e.left ∈ T ∧ e.right ∈ T
  src_mem _ he := (Finset.mem_filter.1 he).2.1
  tgt_mem _ he := (Finset.mem_filter.1 he).2.2

@[simp]
theorem restrict_verts (H : Subgraph V) (T : Finset V) : (H.restrict T).verts = T := rfl

theorem restrict_edges_def (H : Subgraph V) (T : Finset V) :
    (H.restrict T).edges = H.edges.filter fun e ↦ e.left ∈ T ∧ e.right ∈ T := rfl

@[simp, grind =]
theorem mem_restrict_edges {H : Subgraph V} {T : Finset V} {e : Quiver.Total V} :
    e ∈ (H.restrict T).edges ↔ e ∈ H.edges ∧ e.left ∈ T ∧ e.right ∈ T :=
  Finset.mem_filter

/-- Outgoing subgraph $H^\mathrm{out}_T$: spanning subgraph of `H` keeping all edges with source
in `T`. -/
def outSubgraph (H : Subgraph V) (T : Finset V) : Subgraph V where
  verts := H.verts
  edges := H.edges.filter fun e ↦ e.left ∈ T
  src_mem e he := H.src_mem e (Finset.mem_filter.1 he).1
  tgt_mem e he := H.tgt_mem e (Finset.mem_filter.1 he).1

@[simp]
theorem outSubgraph_verts (H : Subgraph V) (T : Finset V) :
    (H.outSubgraph T).verts = H.verts := rfl

theorem outSubgraph_edges_def (H : Subgraph V) (T : Finset V) :
    (H.outSubgraph T).edges = H.edges.filter fun e ↦ e.left ∈ T := rfl

@[simp, grind =]
theorem mem_outSubgraph_edges {H : Subgraph V} {T : Finset V} {e : Quiver.Total V} :
    e ∈ (H.outSubgraph T).edges ↔ e ∈ H.edges ∧ e.left ∈ T :=
  Finset.mem_filter

theorem disjoint_outSubgraph_edges {H : Subgraph V} {T₁ T₂ : Finset V}
    (hT : Disjoint T₁ T₂) : Disjoint (H.outSubgraph T₁).edges (H.outSubgraph T₂).edges := by
  rw [Finset.disjoint_left]
  intro e h₁ h₂
  exact Finset.disjoint_left.1 hT (mem_outSubgraph_edges.1 h₁).2 (mem_outSubgraph_edges.1 h₂).2

/-- Out-degree of vertex `u` in `H`. -/
def outDeg (H : Subgraph V) (u : V) : ℕ :=
  (H.edges.filter fun e ↦ e.left = u).card

theorem outDeg_def (H : Subgraph V) (u : V) :
    H.outDeg u = (H.edges.filter fun e ↦ e.left = u).card := rfl

/-- In-degree of vertex `v` in `H`. -/
def inDeg (H : Subgraph V) (v : V) : ℕ :=
  (H.edges.filter fun e ↦ e.right = v).card

theorem inDeg_def (H : Subgraph V) (v : V) :
    H.inDeg v = (H.edges.filter fun e ↦ e.right = v).card := rfl

theorem outDeg_eq_zero_iff {H : Subgraph V} {u : V} :
    H.outDeg u = 0 ↔ ∀ e ∈ H.edges, e.left ≠ u := by
  simp [outDeg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

theorem inDeg_eq_zero_iff {H : Subgraph V} {v : V} :
    H.inDeg v = 0 ↔ ∀ e ∈ H.edges, e.right ≠ v := by
  simp [inDeg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- Source vertices $\mathrm{Src}(H)$: vertices in `H` with in-degree `0`. -/
def sources (H : Subgraph V) : Finset V :=
  H.verts.filter fun v ↦ H.inDeg v = 0

theorem sources_def (H : Subgraph V) :
    H.sources = H.verts.filter fun v ↦ H.inDeg v = 0 := rfl

@[simp, grind =]
theorem mem_sources {H : Subgraph V} {v : V} :
    v ∈ H.sources ↔ v ∈ H.verts ∧ ∀ e ∈ H.edges, e.right ≠ v := by
  simp [sources, inDeg_eq_zero_iff]

/-- Sink vertices $\mathrm{Snk}(H)$: vertices in `H` with out-degree `0`. -/
def sinks (H : Subgraph V) : Finset V :=
  H.verts.filter fun v ↦ H.outDeg v = 0

theorem sinks_def (H : Subgraph V) :
    H.sinks = H.verts.filter fun v ↦ H.outDeg v = 0 := rfl

@[simp, grind =]
theorem mem_sinks {H : Subgraph V} {v : V} :
    v ∈ H.sinks ↔ v ∈ H.verts ∧ ∀ e ∈ H.edges, e.left ≠ v := by
  simp [sinks, outDeg_eq_zero_iff]

/-- Non-sink sources $\mathrm{Nss}(H) = \mathrm{Src}(H) \setminus \mathrm{Snk}(H)$. -/
def nonSinkSources (H : Subgraph V) : Finset V :=
  H.sources \ H.sinks

theorem nonSinkSources_def (H : Subgraph V) :
    H.nonSinkSources = H.sources \ H.sinks := rfl

@[simp, grind =]
theorem mem_nonSinkSources {H : Subgraph V} {v : V} :
    v ∈ H.nonSinkSources ↔
      v ∈ H.verts ∧ (∀ e ∈ H.edges, e.right ≠ v) ∧ ∃ e ∈ H.edges, e.left = v := by
  simp only [nonSinkSources, Finset.mem_sdiff, mem_sources, mem_sinks, not_and, not_forall,
    not_ne_iff]
  constructor
  · rintro ⟨⟨hv, hsrc⟩, hnsnk⟩
    rcases hnsnk hv with ⟨e, he, hleft⟩
    exact ⟨hv, hsrc, e, he, hleft⟩
  · rintro ⟨hv, hsrc, e, he, hleft⟩
    exact ⟨⟨hv, hsrc⟩, fun _ ↦ ⟨e, he, hleft⟩⟩

@[simp]
theorem sources_subset (H : Subgraph V) : H.sources ⊆ H.verts :=
  Finset.filter_subset _ _

@[simp]
theorem sinks_subset (H : Subgraph V) : H.sinks ⊆ H.verts :=
  Finset.filter_subset _ _

@[simp]
theorem nonSinkSources_subset (H : Subgraph V) : H.nonSinkSources ⊆ H.verts :=
  Finset.sdiff_subset.trans H.sources_subset

@[simp]
theorem sinks_edgeless (U : Finset V) : (edgeless U).sinks = U := by
  ext v; simp

@[simp]
theorem sources_edgeless (U : Finset V) : (edgeless U).sources = U := by
  ext v; simp

@[simp]
theorem nonSinkSources_edgeless (U : Finset V) : (edgeless U).nonSinkSources = ∅ := by
  ext v; simp

theorem inDeg_disjointUnion {H₁ H₂ : Subgraph V} [∀ a b : V, DecidableEq (a ⟶ b)]
    (hdisj : Disjoint H₁.edges H₂.edges) (v : V) :
    (H₁.disjointUnion H₂).inDeg v = H₁.inDeg v + H₂.inDeg v := by
  rw [inDeg, disjointUnion_edges, Finset.filter_union, Finset.card_union_of_disjoint]
  · rfl
  · exact hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

theorem outDeg_disjointUnion {H₁ H₂ : Subgraph V} [∀ a b : V, DecidableEq (a ⟶ b)]
    (hdisj : Disjoint H₁.edges H₂.edges) (u : V) :
    (H₁.disjointUnion H₂).outDeg u = H₁.outDeg u + H₂.outDeg u := by
  rw [outDeg, disjointUnion_edges, Finset.filter_union, Finset.card_union_of_disjoint]
  · rfl
  · exact hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

end BasicOps

/-! ### Walks, Acyclicity, and Successor Closure -/

section Walks

variable {V : Type*} [Quiver V]

/-- Vertex wrapper carrying the induced quiver structure of a subgraph `H`. -/
structure Node (H : Subgraph V) where
  /-- The underlying vertex in `V`. -/
  val : V

instance instQuiverNode (H : Subgraph V) : Quiver (Node H) where
  Hom u v := { e : Quiver.Total V // e ∈ H.edges ∧ e.left = u.val ∧ e.right = v.val }

/-- A walk in `H` from `u` to `v` (using `Quiver.Path` on `Node H`). -/
abbrev Walk (H : Subgraph V) (u v : V) : Type _ :=
  Quiver.Path (⟨u⟩ : Node H) ⟨v⟩

/-- Construct a length-1 walk from an edge of `H`. -/
def Walk.ofEdge {H : Subgraph V} {e : Quiver.Total V} (he : e ∈ H.edges) :
    H.Walk e.left e.right :=
  Quiver.Hom.toPath ⟨e, he, rfl, rfl⟩

@[simp]
theorem Walk.length_ofEdge {H : Subgraph V} {e : Quiver.Total V} (he : e ∈ H.edges) :
    (Walk.ofEdge he).length = 1 :=
  Quiver.Path.length_toPath _

/-- Map a path in `Node H₁` along an inclusion of edge sets. -/
def Node.mapPath {H₁ H₂ : Subgraph V} (hsub : H₁.edges ⊆ H₂.edges) {a : Node H₁} :
    ∀ {b : Node H₁}, Quiver.Path a b → Quiver.Path (⟨a.val⟩ : Node H₂) ⟨b.val⟩
  | _, .nil => .nil
  | _, .cons p e => .cons (Node.mapPath hsub p) ⟨e.1, hsub e.2.1, e.2.2⟩

@[simp]
theorem Node.length_mapPath {H₁ H₂ : Subgraph V} (hsub : H₁.edges ⊆ H₂.edges)
    {a b : Node H₁} (p : Quiver.Path a b) : (Node.mapPath hsub p).length = p.length := by
  induction p with
  | nil => rfl
  | cons p _ ih => simp [Node.mapPath, ih]

/-- Map a walk along an inclusion of edge sets. -/
def Walk.mapSub {H₁ H₂ : Subgraph V} (hsub : H₁.edges ⊆ H₂.edges) {u v : V}
    (p : H₁.Walk u v) : H₂.Walk u v :=
  Node.mapPath hsub p

@[simp]
theorem Walk.length_mapSub {H₁ H₂ : Subgraph V} (hsub : H₁.edges ⊆ H₂.edges)
    {u v : V} (p : H₁.Walk u v) : (Walk.mapSub hsub p).length = p.length :=
  Node.length_mapPath hsub p

private lemma path_endpoints_mem_verts {H : Subgraph V} {a b : Node H}
    (p : Quiver.Path a b) (hp : 0 < p.length) : a.val ∈ H.verts ∧ b.val ∈ H.verts := by
  induction p with
  | nil => simp at hp
  | @cons b' c p e ih =>
    rcases Nat.eq_zero_or_pos p.length with h0 | hpos
    · have ha : a = b' := Quiver.Path.eq_of_length_zero p h0
      exact ⟨ha ▸ e.2.2.1 ▸ H.src_mem e.1 e.2.1, e.2.2.2 ▸ H.tgt_mem e.1 e.2.1⟩
    · exact ⟨(ih hpos).1, e.2.2.2 ▸ H.tgt_mem e.1 e.2.1⟩

/-- Every positive-length walk in `H` starts and ends in `H.verts`. -/
theorem Walk.endpoints_mem_verts {H : Subgraph V} {u v : V} (p : H.Walk u v)
    (hp : 0 < p.length) : u ∈ H.verts ∧ v ∈ H.verts :=
  path_endpoints_mem_verts p hp

private lemma path_toList_mem_verts {H : Subgraph V} {a b : Node H}
    (p : Quiver.Path a b) (hp : 0 < p.length) {w : Node H} (hw : w ∈ p.toList) :
    w.val ∈ H.verts := by
  induction p with
  | nil => simp at hp
  | @cons b' c p e ih =>
    simp only [Quiver.Path.toList, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact e.2.2.1 ▸ H.src_mem e.1 e.2.1
    · rcases Nat.eq_zero_or_pos p.length with h0 | hpos
      · cases p with
        | nil => simp [Quiver.Path.toList] at hw'
        | cons _ _ => simp at h0
      · exact ih hpos hw'

/-- Every vertex appearing in `p.toList` for a positive-length walk lies in `H.verts`. -/
theorem Walk.toList_mem_verts {H : Subgraph V} {u v : V} (p : H.Walk u v)
    (hp : 0 < p.length) {w : Node H} (hw : w ∈ p.toList) : w.val ∈ H.verts :=
  path_toList_mem_verts p hp hw

/-- A subgraph `H` is a directed acyclic graph (DAG) if it admits no closed walk of length ≥ 1. -/
def IsAcyclic (H : Subgraph V) : Prop :=
  ∀ (v : V) (p : H.Walk v v), p.length = 0

theorem isAcyclic_def (H : Subgraph V) :
    H.IsAcyclic = ∀ (v : V) (p : H.Walk v v), p.length = 0 := rfl

@[simp, grind =]
theorem isAcyclic_iff {H : Subgraph V} :
    H.IsAcyclic ↔ ∀ (v : V) (p : H.Walk v v), p.length = 0 := Iff.rfl

theorem IsAcyclic.anti {H₁ H₂ : Subgraph V} (hsub : H₁.edges ⊆ H₂.edges)
    (h₂ : H₂.IsAcyclic) : H₁.IsAcyclic := fun v p ↦ by
  simpa using h₂ v (Walk.mapSub hsub p)

theorem isAcyclic_edgeless (U : Finset V) : (edgeless U).IsAcyclic := fun _ p ↦ by
  cases p with
  | nil => rfl
  | cons _ e => exact False.elim (Finset.notMem_empty _ e.2.1)

/-- Any vertex appearing in `p.toList` has a positive-length path to the target of `p`. -/
private lemma mem_toList_exists_pos_path {W : Type*} [Quiver W] {a b : W}
    (p : Quiver.Path a b) {z : W} (hz : z ∈ p.toList) :
    ∃ q : Quiver.Path z b, 0 < q.length := by
  induction p with
  | nil => simp [Quiver.Path.toList] at hz
  | @cons y c p e ih =>
    simp only [Quiver.Path.toList, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact ⟨e.toPath, by simp⟩
    · obtain ⟨q, hq⟩ := ih hz'
      exact ⟨q.cons e, by simp⟩

private lemma isAcyclic_nodup_cons_toList {H : Subgraph V} (hH : H.IsAcyclic)
    {a b : Node H} (p : Quiver.Path a b) : (b :: p.toList).Nodup := by
  induction p with
  | nil => simp [Quiver.Path.toList]
  | @cons y c p e ih =>
    rw [Quiver.Path.toList, List.nodup_cons, List.mem_cons]
    refine ⟨?_, ih⟩
    rintro (hcy | hc)
    · cases hcy
      have h0 := hH y.val (Quiver.Hom.toPath e)
      simp at h0
    · obtain ⟨q, hq⟩ := mem_toList_exists_pos_path p hc
      have h0 := hH c.val (q.cons e)
      simp at h0

/-- In an acyclic subgraph, the vertex list `⟨v⟩ :: p.toList` of any walk `p : H.Walk u v` has no
duplicates. -/
theorem IsAcyclic.nodup_cons_toList {H : Subgraph V} (hH : H.IsAcyclic) {u v : V}
    (p : H.Walk u v) : ((⟨v⟩ : Node H) :: p.toList).Nodup :=
  isAcyclic_nodup_cons_toList hH p

private lemma path_length_toList {W : Type*} [Quiver W] {a b : W} (p : Quiver.Path a b) :
    p.toList.length = p.length := by
  induction p with
  | nil => rfl
  | cons p _ ih => simp [Quiver.Path.toList, ih]

private def walkPow {W : Type*} [Quiver W] {v : W} (p : Quiver.Path v v) : ℕ → Quiver.Path v v
  | 0 => .nil
  | k + 1 => (walkPow p k).comp p

private lemma walkPow_length {W : Type*} [Quiver W] {v : W} (p : Quiver.Path v v) (k : ℕ) :
    (walkPow p k).length = k * p.length := by
  induction k with
  | zero => simp [walkPow]
  | succ k ih => simp [walkPow, Quiver.Path.length_comp, ih, Nat.succ_mul]

/-- In an acyclic subgraph `H`, every walk `p : H.Walk u v` has length `< H.verts.card`
(when `0 < p.length`, and hence `≤ H.verts.card` unconditionally). -/
theorem IsAcyclic.walk_length_lt_verts_card {H : Subgraph V} (hH : H.IsAcyclic)
    {u v : V} (p : H.Walk u v) (hp : 0 < p.length) : p.length < H.verts.card := by
  classical
  have hnodup := ((hH.nodup_cons_toList p).map (f := Node.val))
    (fun ⟨x⟩ ⟨y⟩ h ↦ congrArg Node.mk h)
  have hsub : (((⟨v⟩ : Node H) :: p.toList).map Node.val).toFinset ⊆ H.verts := by
    intro w hw
    simp only [List.mem_toFinset, List.mem_map, List.mem_cons] at hw
    rcases hw with ⟨w', hw', rfl⟩
    rcases hw' with rfl | hw''
    · exact (Walk.endpoints_mem_verts p hp).2
    · exact Walk.toList_mem_verts p hp hw''
  have hlen : (((⟨v⟩ : Node H) :: p.toList).map Node.val).length ≤ H.verts.card := by
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_card hsub
  simp only [List.length_map, List.length_cons, path_length_toList] at hlen
  omega

/-- Finite graphs are acyclic if and only if walk lengths are uniformly bounded. -/
theorem isAcyclic_iff_bounded_walks {H : Subgraph V} :
    H.IsAcyclic ↔ ∃ B : ℕ, ∀ (u v : V) (p : H.Walk u v), p.length ≤ B := by
  constructor
  · intro hH
    refine ⟨H.verts.card, fun u v p ↦ ?_⟩
    rcases Nat.eq_zero_or_pos p.length with h0 | hp
    · omega
    · exact (hH.walk_length_lt_verts_card p hp).le
  · rintro ⟨B, hB⟩ v p
    by_contra hp0
    have hpos : 0 < p.length := Nat.pos_of_ne_zero hp0
    have hle := hB v v (walkPow p (B + 1))
    rw [walkPow_length] at hle
    have hge : B + 1 ≤ (B + 1) * p.length := Nat.le_mul_of_pos_right _ hpos
    omega

/-- Vertex `v` is a successor of `u` in `H` if there is a positive-length walk from `u` to `v`. -/
def IsSuccessor (H : Subgraph V) (u v : V) : Prop :=
  ∃ p : H.Walk u v, 0 < p.length

theorem isSuccessor_def (H : Subgraph V) (u v : V) :
    H.IsSuccessor u v = ∃ p : H.Walk u v, 0 < p.length := rfl

@[simp, grind =]
theorem isSuccessor_iff {H : Subgraph V} {u v : V} :
    H.IsSuccessor u v ↔ ∃ p : H.Walk u v, 0 < p.length := Iff.rfl

/-- Vertex `v` is a direct successor of `u` in `H` if there is an edge from `u` to `v` in `H`. -/
def IsDirectSuccessor (H : Subgraph V) (u v : V) : Prop :=
  ∃ e ∈ H.edges, e.left = u ∧ e.right = v

theorem isDirectSuccessor_iff {H : Subgraph V} {u v : V} :
    H.IsDirectSuccessor u v ↔ ∃ e ∈ H.edges, e.left = u ∧ e.right = v := Iff.rfl

theorem IsDirectSuccessor.isSuccessor {H : Subgraph V} {u v : V}
    (h : H.IsDirectSuccessor u v) : H.IsSuccessor u v := by
  rcases h with ⟨e, he, rfl, rfl⟩
  exact ⟨Walk.ofEdge he, by simp⟩

/-- A subset `T` is closed under successors in `H`. -/
def IsSuccessorClosed (H : Subgraph V) (T : Finset V) : Prop :=
  ∀ u ∈ T, ∀ v, H.IsSuccessor u v → v ∈ T

theorem isSuccessorClosed_def (H : Subgraph V) (T : Finset V) :
    H.IsSuccessorClosed T = ∀ u ∈ T, ∀ v, H.IsSuccessor u v → v ∈ T := rfl

private lemma mem_of_isDirectSuccessor_walk {H : Subgraph V} {T : Finset V}
    (h : ∀ u ∈ T, ∀ v, H.IsDirectSuccessor u v → v ∈ T)
    {nu nv : Node H} (p : Quiver.Path nu nv) (hp : 0 < p.length) (hu : nu.val ∈ T) :
    nv.val ∈ T := by
  induction p with
  | nil => simp at hp
  | @cons b c p e ih =>
    rcases Nat.eq_zero_or_pos p.length with h0 | hpos
    · have hbu : b.val = nu.val := (congrArg Node.val (Quiver.Path.eq_of_length_zero p h0)).symm
      exact h nu.val hu c.val ⟨e.1, e.2.1, e.2.2.1.trans hbu, e.2.2.2⟩
    · exact h b.val (ih hpos) c.val ⟨e.1, e.2.1, e.2.2.1, e.2.2.2⟩

/-- Closure under successors is equivalent to closure under direct successors. -/
theorem isSuccessorClosed_iff_direct {H : Subgraph V} {T : Finset V} :
    H.IsSuccessorClosed T ↔ ∀ u ∈ T, ∀ v, H.IsDirectSuccessor u v → v ∈ T :=
  ⟨fun h u hu v huv ↦ h u hu v huv.isSuccessor,
   fun h _ hu _ ⟨p, hp⟩ ↦ mem_of_isDirectSuccessor_walk h p hp hu⟩

/-- For `T ⊆ H.verts`, `T` is closed under successors iff all edges with source in `T` lie in
`H.restrict T` iff `H = (H.outSubgraph (H.verts \ T)).disjointUnion (H.restrict T)`. -/
theorem isSuccessorClosed_tfae [DecidableEq V] [∀ a b : V, DecidableEq (a ⟶ b)]
    {H : Subgraph V} {T : Finset V} (hT : T ⊆ H.verts) :
    List.TFAE
      [ H.IsSuccessorClosed T,
        ∀ e ∈ H.edges, e.left ∈ T → e ∈ (H.restrict T).edges,
        H = (H.outSubgraph (H.verts \ T)).disjointUnion (H.restrict T) ] := by
  tfae_have 1 → 2 := by
    intro hsc e he hsrc
    exact mem_restrict_edges.2
      ⟨he, hsrc, (isSuccessorClosed_iff_direct.1 hsc) e.left hsrc e.right ⟨e, he, rfl, rfl⟩⟩
  tfae_have 2 → 3 := by
    intro hedge
    ext x
    · simp only [disjointUnion_verts, outSubgraph_verts, restrict_verts, Finset.mem_union]
      exact ⟨fun hx ↦ Or.inl hx, fun h ↦ h.elim id (fun hx ↦ hT hx)⟩
    · simp only [disjointUnion_edges, mem_outSubgraph_edges, mem_restrict_edges, Finset.mem_union,
        Finset.mem_sdiff]
      constructor
      · intro hx
        by_cases hsrc : x.left ∈ T
        · exact Or.inr (mem_restrict_edges.1 (hedge x hx hsrc))
        · exact Or.inl ⟨hx, H.src_mem x hx, hsrc⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  tfae_have 3 → 1 := by
    intro heq
    rw [isSuccessorClosed_iff_direct]
    rintro u hu v ⟨e, he, rfl, rfl⟩
    rw [heq] at he
    simp only [disjointUnion_edges, Finset.mem_union, mem_outSubgraph_edges, mem_restrict_edges,
      Finset.mem_sdiff] at he
    rcases he with ⟨_, _, hnot⟩ | ⟨_, _, hright⟩
    · exact False.elim (hnot hu)
    · exact hright
  tfae_finish

private def liftWalkOut [DecidableEq V] {H : Subgraph V} {T : Finset V}
    (hsc : H.IsSuccessorClosed T) {nu : Node H} :
    ∀ {nv : Node H} (_q : Quiver.Path nu nv),
      nv.val ∉ T → (H.outSubgraph (H.verts \ T)).Walk nu.val nv.val
  | _, .nil, _ => .nil
  | nv, .cons q e, hb =>
    have hsrc_not : e.1.left ∉ T := fun hmem ↦ by
      have htgt :=
        (isSuccessorClosed_iff_direct.1 hsc) e.1.left hmem e.1.right ⟨e.1, e.2.1, rfl, rfl⟩
      exact hb (e.2.2.2 ▸ htgt)
    have hsrc_mem : e.1.left ∈ H.verts \ T :=
      Finset.mem_sdiff.2 ⟨H.src_mem e.1 e.2.1, hsrc_not⟩
    have hb_not : _ := fun hmem ↦ hsrc_not (e.2.2.1.symm ▸ hmem)
    .cons (liftWalkOut hsc q hb_not)
      ⟨e.1, mem_outSubgraph_edges.2 ⟨e.2.1, hsrc_mem⟩, e.2.2⟩

private lemma length_liftWalkOut [DecidableEq V] {H : Subgraph V} {T : Finset V}
    (hsc : H.IsSuccessorClosed T) {nu nv : Node H} (q : Quiver.Path nu nv) (hq : nv.val ∉ T) :
    (liftWalkOut hsc q hq).length = q.length := by
  induction q with
  | nil => rfl
  | cons q e ih => simp only [liftWalkOut, Quiver.Path.length_cons, ih]

/-- For a successor-closed subset `T ⊆ H.verts`, `H^\mathrm{out}_{H_V \setminus T}` is acyclic
if and only if all sufficiently long walks in `H` have target in `T`. -/
theorem isAcyclic_outSubgraph_iff_walks_eventually_in [DecidableEq V]
    {H : Subgraph V} {T : Finset V} (hsc : H.IsSuccessorClosed T) :
    (H.outSubgraph (H.verts \ T)).IsAcyclic ↔
      ∃ B : ℕ, ∀ (u v : V) (p : H.Walk u v), B < p.length → v ∈ T := by
  constructor
  · intro hacyc
    refine ⟨H.verts.card, fun u v p hp ↦ ?_⟩
    by_contra hv
    let hp_out := liftWalkOut hsc p hv
    have hlt := hacyc.walk_length_lt_verts_card hp_out
      (by dsimp [hp_out]; rw [length_liftWalkOut]; omega)
    dsimp [hp_out] at hlt
    rw [length_liftWalkOut] at hlt
    omega
  · rintro ⟨B, hB⟩ v p
    by_contra hp0
    obtain ⟨c, e, _, hcomp, _⟩ :=
      (Quiver.Path.length_ne_zero_iff_eq_comp p).1 hp0
    have hv_not : v ∉ T := by
      have he := mem_outSubgraph_edges.1 e.2.1
      have hleft : e.1.left = v := e.2.2.1
      rw [← hleft]
      exact (Finset.mem_sdiff.1 he.2).2
    have hpos : 0 < p.length := Nat.pos_of_ne_zero hp0
    let pH : H.Walk v v := Walk.mapSub (Finset.filter_subset _ _) p
    have hlt : B < (walkPow pH (B + 1)).length := by
      rw [walkPow_length]
      have hlen_pH : pH.length = p.length := Walk.length_mapSub _ p
      rw [hlen_pH]
      have := Nat.le_mul_of_pos_right (B + 1) hpos
      omega
    exact hv_not (hB v v (walkPow pH (B + 1)) hlt)

end Walks

end Subgraph

/-! ### Polynomial Weights and Target Specialization -/

section Weights

/-- Edge-variable polynomial ring $R_{G_E} = \mathbb{Z}[x_e : e \in G_E]$. -/
abbrev EdgePoly (V : Type*) [Quiver V] : Type _ :=
  MvPolynomial (Quiver.Total V) ℤ

/-- Vertex-variable polynomial ring $R_{G_V} = \mathbb{Z}[x_v : v \in G_V]$. -/
abbrev VertexPoly (V : Type*) : Type _ :=
  MvPolynomial V ℤ

/-- Target specialization algebra homomorphism $R_{G_E} \to R_{G_V}$ sending
$x_e \mapsto x_{t(e)}$. -/
noncomputable def targetSpec (V : Type*) [Quiver V] : EdgePoly V →ₐ[ℤ] VertexPoly V :=
  MvPolynomial.rename Quiver.Total.right

theorem targetSpec_def (V : Type*) [Quiver V] :
    targetSpec V = MvPolynomial.rename Quiver.Total.right := rfl

variable {V : Type*} [Quiver V]

/-- Monomial weight $w(H) = \prod_{e \in H_E} x_e \in R_{G_E}$ of a subgraph `H`. -/
noncomputable def graphWeight (H : Subgraph V) : EdgePoly V :=
  ∏ e ∈ H.edges, MvPolynomial.X e

theorem graphWeight_def (H : Subgraph V) :
    graphWeight H = ∏ e ∈ H.edges, MvPolynomial.X e := rfl

@[simp]
theorem graphWeight_edgeless (U : Finset V) :
    graphWeight (Subgraph.edgeless U) = 1 := by
  simp [graphWeight]

theorem graphWeight_disjointUnion [DecidableEq V] [∀ a b : V, DecidableEq (a ⟶ b)]
    {H₁ H₂ : Subgraph V} (hdisj : Disjoint H₁.edges H₂.edges) :
    graphWeight (H₁.disjointUnion H₂) = graphWeight H₁ * graphWeight H₂ := by
  simp [graphWeight, Finset.prod_union hdisj]

/-- Monomial weight $w(\mathcal{S}) = \sum_{H \in \mathcal{S}} w(H)$ of a finite set of
subgraphs. -/
noncomputable def setWeight (S : Finset (Subgraph V)) : EdgePoly V :=
  ∑ H ∈ S, graphWeight H

theorem setWeight_def (S : Finset (Subgraph V)) :
    setWeight S = ∑ H ∈ S, graphWeight H := rfl

@[simp]
theorem setWeight_empty : setWeight (∅ : Finset (Subgraph V)) = 0 :=
  Finset.sum_empty

@[simp]
theorem setWeight_singleton (H : Subgraph V) :
    setWeight ({H} : Finset (Subgraph V)) = graphWeight H :=
  Finset.sum_singleton _ _

theorem setWeight_union_of_disjoint [DecidableEq V] [∀ a b : V, DecidableEq (a ⟶ b)]
    {S₁ S₂ : Finset (Subgraph V)} (h : Disjoint S₁ S₂) :
    setWeight (S₁ ∪ S₂) = setWeight S₁ + setWeight S₂ :=
  Finset.sum_union h

@[simp]
theorem targetSpec_X (e : Quiver.Total V) :
    targetSpec V (MvPolynomial.X e) = MvPolynomial.X e.right :=
  MvPolynomial.rename_X _ e

/-- Target specialization of `graphWeight H` equals
$\prod_{v \in H_V} x_v^{\mathrm{inDeg}_H(v)}$. -/
theorem targetSpec_graphWeight [DecidableEq V] (H : Subgraph V) :
    targetSpec V (graphWeight H) = ∏ v ∈ H.verts, (MvPolynomial.X v) ^ H.inDeg v := by
  rw [graphWeight_def, map_prod]
  simp_rw [targetSpec_X]
  rw [← Finset.prod_fiberwise_of_maps_to (fun e he ↦ H.tgt_mem e he)]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [Finset.prod_congr rfl fun e he ↦ by rw [(Finset.mem_filter.1 he).2],
    Finset.prod_const, Subgraph.inDeg_def]

end Weights

/-! ### Strict Chains in a Locally Finite Poset -/

section PosetChains

/-- Length $L(\Gamma) = |\Gamma| - 1$ of a nonempty chain $\Gamma$. -/
def chainLen {α : Type*} (C : Finset α) : ℕ :=
  #C - 1

theorem chainLen_def {α : Type*} (C : Finset α) : chainLen C = #C - 1 := rfl

variable {α : Type*} [PartialOrder α] [DecidableEq α] [DecidableLT α]

/-- Canonical order isomorphism `Fin #C ≃o ↥C` enumerating a finite strict chain `C` in strictly
ascending order. -/
noncomputable def chainOrderIsoFin (C : Finset α) (hc : IsChain (· < ·) (C : Set α)) :
    Fin #C ≃o ↥C := by
  let rank : ↥C → Fin #C := fun X ↦
    ⟨#(C.filter (· < X.1)), Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
      ⟨Finset.filter_subset _ _, fun h ↦ by
        have hmem : X.1 ∈ C.filter (· < X.1) := by rw [h]; exact X.2
        exact (Finset.mem_filter.1 hmem).2.false⟩)⟩
  have hstrict : StrictMono rank := fun X Y hXY ↦
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
      ⟨fun z hz ↦ Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hz).1,
        (Finset.mem_filter.1 hz).2.trans hXY⟩, fun heq ↦ by
        have hmem : X.1 ∈ C.filter (· < X.1) := by
          rw [heq]; exact Finset.mem_filter.2 ⟨X.2, hXY⟩
        exact (Finset.mem_filter.1 hmem).2.false⟩)
  have hrel : ∀ X Y : ↥C, rank X ≤ rank Y ↔ X ≤ Y := fun X Y ↦
    ⟨fun hle ↦ by
      by_cases hXY : X = Y
      · exact hXY.le
      · rcases hc X.2 Y.2 (Subtype.coe_ne_coe.2 hXY) with h | h
        · exact h.le
        · exact ((hstrict h).not_ge hle).elim,
      fun hle ↦ (lt_or_eq_of_le hle).elim (fun h ↦ (hstrict h).le) (· ▸ le_rfl)⟩
  have hbij : Function.Bijective rank :=
    (Fintype.bijective_iff_injective_and_card rank).2
      ⟨fun X Y h ↦ le_antisymm ((hrel X Y).1 h.le) ((hrel Y X).1 h.symm.le), by simp⟩
  exact ({ toEquiv := Equiv.ofBijective rank hbij, map_rel_iff' := hrel _ _ } :
    ↥C ≃o Fin #C).symm

theorem chainOrderIsoFin_symm_val (C : Finset α) (hc : IsChain (· < ·) (C : Set α)) (X : ↥C) :
    ((chainOrderIsoFin C hc).symm X : ℕ) = #(C.filter (· < X.1)) := rfl

/-- Product $\prod_{\ell=1}^{L(\Gamma)} f(\Gamma_{\ell-1}, \Gamma_\ell)$ over consecutive pairs
of a strict chain `C`. -/
noncomputable def chainProd {R : Type*} [CommMonoid R] (f : α → α → R) (C : Finset α) : R :=
  if hc : IsChain (· < ·) (C : Set α) then
    ∏ i : Fin (#C - 1),
      let e := chainOrderIsoFin C hc
      f (e ⟨i.1, by omega⟩).1 (e ⟨i.1 + 1, by omega⟩).1
  else 1

theorem chainProd_singleton {R : Type*} [CommMonoid R] (f : α → α → R) (a : α) :
    chainProd f ({a} : Finset α) = 1 := by
  simp [chainProd]

theorem chainProd_of_isChain {R : Type*} [CommMonoid R] (f : α → α → R) {C : Finset α}
    (hc : IsChain (· < ·) (C : Set α)) :
    chainProd f C = ∏ i : Fin (#C - 1),
      f (chainOrderIsoFin C hc ⟨i.1, by omega⟩).1
        (chainOrderIsoFin C hc ⟨i.1 + 1, by omega⟩).1 := by
  dsimp only [chainProd]
  split_ifs
  rfl

theorem chainProd_of_not_isChain {R : Type*} [CommMonoid R] (f : α → α → R) {C : Finset α}
    (hc : ¬ IsChain (· < ·) (C : Set α)) : chainProd f C = 1 := by
  dsimp only [chainProd]
  split_ifs
  rfl

variable [LocallyFiniteOrder α]

/-- The minimum element of a chain in `PosetChain.strictChainFinsetsIcc a b` is `a`. -/
theorem chainOrderIsoFin_zero {a b : α} {C : Finset α}
    (hC : C ∈ PosetChain.strictChainFinsetsIcc a b)
    (hc : IsChain (· < ·) (C : Set α) := (PosetChain.mem_strictChainFinsetsIcc.1 hC).2.1) :
    (chainOrderIsoFin C hc ⟨0, PosetChain.card_pos_of_mem_strictChainFinsetsIcc hC⟩).1 = a := by
  obtain ⟨hsub, _, ha, _⟩ := PosetChain.mem_strictChainFinsetsIcc.1 hC
  have hrank : ((chainOrderIsoFin C hc).symm ⟨a, ha⟩ : ℕ) = 0 := by
    rw [chainOrderIsoFin_symm_val, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hxa
    exact hxa.not_ge (Finset.mem_Icc.1 (hsub hx)).1
  have hi : (chainOrderIsoFin C hc).symm ⟨a, ha⟩ =
      ⟨0, PosetChain.card_pos_of_mem_strictChainFinsetsIcc hC⟩ :=
    Fin.ext hrank
  rw [← hi, (chainOrderIsoFin C hc).apply_symm_apply]

/-- The maximum element of a chain in `PosetChain.strictChainFinsetsIcc a b` is `b`. -/
theorem chainOrderIsoFin_last {a b : α} {C : Finset α}
    (hC : C ∈ PosetChain.strictChainFinsetsIcc a b)
    (hc : IsChain (· < ·) (C : Set α) := (PosetChain.mem_strictChainFinsetsIcc.1 hC).2.1) :
    (chainOrderIsoFin C hc
      ⟨#C - 1, Nat.sub_lt (PosetChain.card_pos_of_mem_strictChainFinsetsIcc hC) zero_lt_one⟩).1 =
      b := by
  obtain ⟨hsub, _, _, hb⟩ := PosetChain.mem_strictChainFinsetsIcc.1 hC
  have hfilter : C.filter (· < b) = C.erase b := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    refine ⟨fun ⟨hx, hxb⟩ ↦ ⟨hxb.ne, hx⟩, fun ⟨hne, hx⟩ ↦ ?_⟩
    exact ⟨hx, lt_of_le_of_ne (Finset.mem_Icc.1 (hsub hx)).2 hne⟩
  have hrank : ((chainOrderIsoFin C hc).symm ⟨b, hb⟩ : ℕ) = #C - 1 := by
    rw [chainOrderIsoFin_symm_val, hfilter, Finset.card_erase_of_mem hb]
  have hi : (chainOrderIsoFin C hc).symm ⟨b, hb⟩ =
      ⟨#C - 1, Nat.sub_lt (PosetChain.card_pos_of_mem_strictChainFinsetsIcc hC) zero_lt_one⟩ :=
    Fin.ext hrank
  rw [← hi, (chainOrderIsoFin C hc).apply_symm_apply]

theorem card_ge_two_of_mem_strictChainFinsetsIcc {a b : α} (hab : a < b) {C : Finset α}
    (hC : C ∈ PosetChain.strictChainFinsetsIcc a b) : 2 ≤ #C := by
  obtain ⟨_, _, ha, hb⟩ := PosetChain.mem_strictChainFinsetsIcc.1 hC
  have hne : a ≠ b := hab.ne
  have hsub : {a, b} ⊆ C := Finset.insert_subset_iff.2 ⟨ha, Finset.singleton_subset_iff.2 hb⟩
  simpa [Finset.card_pair hne] using Finset.card_le_card hsub

/-- When `a < b`, inserting `b` into a strict chain `C' ∈ strictChainFinsetsIcc a x`
(`x ∈ [a, b)`) multiplies `chainProd f` on the right by `f x b`. -/
theorem chainProd_insert_top {R : Type*} [CommMonoid R] (f : α → α → R)
    {a b x : α} (hax : a ≤ x) (hxb : x < b) {C' : Finset α}
    (hC' : C' ∈ PosetChain.strictChainFinsetsIcc a x) :
    insert b C' ∈ PosetChain.strictChainFinsetsIcc a b ∧
      #(insert b C') = #C' + 1 ∧
      chainProd f (insert b C') = chainProd f C' * f x b := by
  obtain ⟨hsub', hc', ha', hx'⟩ := PosetChain.mem_strictChainFinsetsIcc.1 hC'
  have hb_not : b ∉ C' := fun hb ↦
    hxb.not_ge (Finset.mem_Icc.1 (hsub' hb)).2
  have hC : insert b C' ∈ PosetChain.strictChainFinsetsIcc a b := by
    rw [PosetChain.mem_strictChainFinsetsIcc]
    refine ⟨Finset.insert_subset_iff.2 ⟨Finset.mem_Icc.2 ⟨hax.trans hxb.le, le_rfl⟩,
      fun y hy ↦ Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 (hsub' hy)).1,
        (Finset.mem_Icc.1 (hsub' hy)).2.trans hxb.le⟩⟩, ?_,
      Finset.mem_insert_of_mem ha', Finset.mem_insert_self b C'⟩
    intro u hu v hv huv
    rcases Finset.mem_insert.1 hu with rfl | hu' <;>
      rcases Finset.mem_insert.1 hv with rfl | hv'
    · exact (huv rfl).elim
    · exact Or.inr ((Finset.mem_Icc.1 (hsub' hv')).2.trans_lt hxb)
    · exact Or.inl ((Finset.mem_Icc.1 (hsub' hu')).2.trans_lt hxb)
    · exact hc' hu' hv' huv
  have hcard : #(insert b C') = #C' + 1 := Finset.card_insert_of_notMem hb_not
  have hc : IsChain (· < ·) ((insert b C' : Finset α) : Set α) :=
    (PosetChain.mem_strictChainFinsetsIcc.1 hC).2.1
  have hcompat : ∀ (i : Fin #C'),
      (chainOrderIsoFin (insert b C') hc ⟨i.1, by omega⟩).1 =
        (chainOrderIsoFin C' hc' i).1 := by
    intro i
    have hmem' : (chainOrderIsoFin C' hc' i).1 ∈ insert b C' :=
      Finset.mem_insert_of_mem (chainOrderIsoFin C' hc' i).2
    have hfilter : (insert b C').filter (· < (chainOrderIsoFin C' hc' i).1) =
        C'.filter (· < (chainOrderIsoFin C' hc' i).1) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hz, hlt⟩
        · exact False.elim (hlt.not_ge
            ((Finset.mem_Icc.1 (hsub' (chainOrderIsoFin C' hc' i).2)).2.trans hxb.le))
        · exact ⟨hz, hlt⟩
      · rintro ⟨hz, hlt⟩
        exact ⟨Or.inr hz, hlt⟩
    have hrank : ((chainOrderIsoFin (insert b C') hc).symm
        ⟨(chainOrderIsoFin C' hc' i).1, hmem'⟩ : ℕ) = i.1 := by
      rw [chainOrderIsoFin_symm_val, hfilter, ← chainOrderIsoFin_symm_val C' hc' _]
      simp
    have hfin : (chainOrderIsoFin (insert b C') hc).symm
        ⟨(chainOrderIsoFin C' hc' i).1, hmem'⟩ = ⟨i.1, by omega⟩ := Fin.ext hrank
    calc (chainOrderIsoFin (insert b C') hc ⟨i.1, by omega⟩).1
        = (chainOrderIsoFin (insert b C') hc
            ((chainOrderIsoFin (insert b C') hc).symm
              ⟨(chainOrderIsoFin C' hc' i).1, hmem'⟩)).1 := by rw [hfin]
      _ = (chainOrderIsoFin C' hc' i).1 := by simp
  refine ⟨hC, hcard, ?_⟩
  simp only [chainProd, dite_eq_left_of_eq_true (eq_true hc),
    dite_eq_left_of_eq_true (eq_true hc')]
  have hpos : 0 < #C' := PosetChain.card_pos_of_mem_strictChainFinsetsIcc hC'
  have heq_len : #(insert b C') - 1 = (#C' - 1) + 1 := by omega
  have hcast : ∀ (n m : ℕ) (hn : n = m) (g : Fin n → R),
      (∏ i : Fin n, g i) = ∏ i : Fin m, g (Fin.cast hn.symm i) := by
    rintro n _ rfl g; rfl
  rw [hcast _ _ heq_len _, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hidx0 : ((Fin.cast heq_len.symm i.castSucc : Fin (#(insert b C') - 1)) : ℕ) = i.1 := by
      simp
    simp only [hidx0]
    rw [hcompat ⟨i.1, by omega⟩, hcompat ⟨i.1 + 1, by omega⟩]
  · have hidx1 : ((Fin.cast heq_len.symm (Fin.last (#C' - 1)) :
        Fin (#(insert b C') - 1)) : ℕ) = #C' - 1 := by
      simp
    simp only [hidx1]
    have hlast_C' := chainOrderIsoFin_last hC' hc'
    have hlast_C := chainOrderIsoFin_last hC hc
    rw [hcompat ⟨#C' - 1, by omega⟩, hlast_C']
    have hsub1 : (⟨(#C' - 1) + 1, by omega⟩ : Fin #(insert b C')) =
        ⟨#(insert b C') - 1, Nat.sub_lt (by omega) zero_lt_one⟩ := by
      ext; simp only [hcard]; omega
    rw [hsub1, hlast_C]

/-- Every chain `C ∈ strictChainFinsetsIcc a b` (`a < b`) decomposes uniquely by erasing its top
element `b`, revealing its penultimate element `x ∈ Ico a b`. -/
theorem strictChainFinsetsIcc_erase_top_equiv {a b : α} (hab : a < b) :
    Nonempty ({ C : Finset α // C ∈ PosetChain.strictChainFinsetsIcc a b } ≃
      Σ x : Ico a b, { C' : Finset α // C' ∈ PosetChain.strictChainFinsetsIcc a x.1 }) := by
  let toFun : { C : Finset α // C ∈ PosetChain.strictChainFinsetsIcc a b } →
      Σ x : Ico a b, { C' : Finset α // C' ∈ PosetChain.strictChainFinsetsIcc a x.1 } :=
    fun ⟨C, hC⟩ ↦
      have hc := (PosetChain.mem_strictChainFinsetsIcc.1 hC).2.1
      have hge := card_ge_two_of_mem_strictChainFinsetsIcc hab hC
      let e := chainOrderIsoFin C hc
      let x := (e ⟨#C - 2, by omega⟩).1
      have hx_mem_C : x ∈ C := (e ⟨#C - 2, by omega⟩).2
      have hx_lt_b : x < b := by
        rw [← chainOrderIsoFin_last hC hc]
        exact e.strictMono (Fin.mk_lt_mk.2 (by omega))
      have ha_le_x : a ≤ x :=
        (Finset.mem_Icc.1 ((PosetChain.mem_strictChainFinsetsIcc.1 hC).1 hx_mem_C)).1
      have hC'_mem : C.erase b ∈ PosetChain.strictChainFinsetsIcc a x := by
        obtain ⟨hsub, hc, ha, hb⟩ := PosetChain.mem_strictChainFinsetsIcc.1 hC
        rw [PosetChain.mem_strictChainFinsetsIcc]
        refine ⟨fun y hy ↦ ?_, hc.mono (Finset.erase_subset b C), ?_,
          Finset.mem_erase.2 ⟨hx_lt_b.ne, hx_mem_C⟩⟩
        · obtain ⟨hne, hyC⟩ := Finset.mem_erase.1 hy
          have hya : a ≤ y := (Finset.mem_Icc.1 (hsub hyC)).1
          have hrank_lt : (e.symm ⟨y, hyC⟩ : ℕ) < #C - 1 := by
            have hne_fin : e.symm ⟨y, hyC⟩ ≠ ⟨#C - 1, by omega⟩ := fun heq ↦ by
              have hyb := congrArg (fun k ↦ (e k).1) heq
              simp only [e.apply_symm_apply] at hyb
              exact hne (hyb.trans (chainOrderIsoFin_last hC hc))
            exact Nat.lt_of_le_of_ne (Nat.le_pred_of_lt (e.symm ⟨y, hyC⟩).2)
              (fun h ↦ hne_fin (Fin.ext h))
          have hrank_le : (e.symm ⟨y, hyC⟩ : ℕ) ≤ #C - 2 := by omega
          have hyx : y ≤ x := by
            have hle : e.symm ⟨y, hyC⟩ ≤ ⟨#C - 2, by omega⟩ := Fin.mk_le_mk.2 hrank_le
            have hmono : (e (e.symm ⟨y, hyC⟩)).1 ≤ x := e.monotone hle
            simpa using hmono
          exact Finset.mem_Icc.2 ⟨hya, hyx⟩
        · exact Finset.mem_erase.2 ⟨hab.ne, ha⟩
      ⟨⟨x, Finset.mem_Ico.2 ⟨ha_le_x, hx_lt_b⟩⟩, ⟨C.erase b, hC'_mem⟩⟩
  let invFun :
      (Σ x : Ico a b, { C' : Finset α // C' ∈ PosetChain.strictChainFinsetsIcc a x.1 }) →
      { C : Finset α // C ∈ PosetChain.strictChainFinsetsIcc a b } :=
    fun ⟨⟨x, hx⟩, ⟨C', hC'⟩⟩ ↦
      ⟨insert b C', (chainProd_insert_top (fun _ _ ↦ (1 : ℕ))
        (Finset.mem_Ico.1 hx).1 (Finset.mem_Ico.1 hx).2 hC').1⟩
  refine ⟨⟨toFun, invFun, ?_, ?_⟩⟩
  · rintro ⟨C, hC⟩
    ext y
    simp only [toFun, invFun, Finset.mem_insert, Finset.mem_erase]
    have hb : b ∈ C := (PosetChain.mem_strictChainFinsetsIcc.1 hC).2.2.2
    constructor
    · rintro (rfl | ⟨_, hy⟩)
      · exact hb
      · exact hy
    · intro hy
      by_cases hyb : y = b
      · exact Or.inl hyb
      · exact Or.inr ⟨hyb, hy⟩
  · rintro ⟨⟨x, hx⟩, ⟨C', hC'⟩⟩
    have hxb : x < b := (Finset.mem_Ico.1 hx).2
    have hb_not : b ∉ C' := fun hb ↦
      hxb.not_ge (Finset.mem_Icc.1 ((PosetChain.mem_strictChainFinsetsIcc.1 hC').1 hb)).2
    have htop := chainProd_insert_top (fun _ _ ↦ (1 : ℕ)) (Finset.mem_Ico.1 hx).1 hxb hC'
    have hC_erase : (insert b C').erase b = C' := Finset.erase_insert hb_not
    have hc_ins := (PosetChain.mem_strictChainFinsetsIcc.1 htop.1).2.1
    have hrank_x : (chainOrderIsoFin (insert b C') hc_ins
        ⟨#(insert b C') - 2, by
          rw [htop.2.1]; have := PosetChain.card_pos_of_mem_strictChainFinsetsIcc hC'; omega⟩).1 =
        x := by
      have hxC' : x ∈ C' := (PosetChain.mem_strictChainFinsetsIcc.1 hC').2.2.2
      have hsub' := (PosetChain.mem_strictChainFinsetsIcc.1 hC').1
      have hfilter : (insert b C').filter (· < x) = C'.erase x := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | hz, hzx⟩
          · exact False.elim (hzx.not_ge hxb.le)
          · exact ⟨hzx.ne, hz⟩
        · rintro ⟨hne, hz⟩
          exact ⟨Or.inr hz, lt_of_le_of_ne (Finset.mem_Icc.1 (hsub' hz)).2 hne⟩
      have hsymm : ((chainOrderIsoFin (insert b C') hc_ins).symm
          ⟨x, Finset.mem_insert_of_mem hxC'⟩ : ℕ) = #(insert b C') - 2 := by
        rw [chainOrderIsoFin_symm_val, hfilter, Finset.card_erase_of_mem hxC', htop.2.1]
        omega
      have hfin : (chainOrderIsoFin (insert b C') hc_ins).symm
          ⟨x, Finset.mem_insert_of_mem hxC'⟩ =
          ⟨#(insert b C') - 2, by
            rw [htop.2.1]; have := PosetChain.card_pos_of_mem_strictChainFinsetsIcc hC'; omega⟩ :=
        Fin.ext hsymm
      rw [← hfin, (chainOrderIsoFin (insert b C') hc_ins).apply_symm_apply]
    refine Sigma.ext (Subtype.ext hrank_x) ?_
    have hto : (toFun (invFun ⟨⟨x, hx⟩, ⟨C', hC'⟩⟩)).1.1 = x := hrank_x
    exact (Subtype.heq_iff_coe_eq (fun y ↦ by simp [hto])).2 hC_erase

end PosetChains

end Papers.arxiv_2606_16956
