module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yongtang Shi, "A cubic
   refinement of Jackson's Chvátal--Erdős condition for Hamilton cycles in digraphs",
   arXiv:2606.08401, https://arxiv.org/abs/2606.08401. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.SymmetricConnectivity
public import TauCeti.Combinatorics.Network.Connectivity.Basic

import PaperLib.Combinatorics.Digraph.Fragment

/-!
# Core Definitions for the Cubic Directed Chvátal–Erdős Bound

This module defines the paper-specific objects used in the formalization of Ai and Shi's cubic
refinement of Jackson's directed Chvátal–Erdős theorem (`arXiv:2606.08401`):

- `IsHamiltonConnectivityThreshold a K`: every loopless finite $K$-vertex-strong digraph with
  $\alpha_2(D) \le a$ admits a directed Hamilton cycle, together with its equivalence over
  arbitrary finite vertex types (`isHamiltonConnectivityThreshold_iff_forall_fintype`).
- `f2 a`: the least integer $K$ satisfying `IsHamiltonConnectivityThreshold a K`.
- `ContractVertex V S q`, `PathCoverOn D S q P`, and `contractDigraph D S s r`: the auxiliary
  contraction digraph $D^*$ obtained by replacing each directed path $P_j$ covering $S$ with a
  single vertex $p_j$ whose incoming arcs come from $s_j$ and outgoing arcs leave $r_j$.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2606_08401

open Finset

section Threshold

/-- A connectivity threshold `K` forces Hamiltonicity for $2$-cycle independence at most `a` if
every loopless finite digraph on `Fin n` that is `K`-vertex-strong and has `alphaTwo ≤ a` has a
directed Hamilton cycle. -/
def IsHamiltonConnectivityThreshold (a K : ℕ) : Prop :=
  ∀ {n : ℕ} (D : Digraph (Fin n)), D.IsLoopless →
    TauCeti.IsVertexStrong D.AdjHom K → D.alphaTwo ≤ a → D.HasDirectedHamiltonCycle

/-- Definitional unfolding of `IsHamiltonConnectivityThreshold`. -/
theorem isHamiltonConnectivityThreshold_def (a K : ℕ) :
    IsHamiltonConnectivityThreshold a K =
      (∀ {n : ℕ} (D : Digraph (Fin n)), D.IsLoopless →
        TauCeti.IsVertexStrong D.AdjHom K → D.alphaTwo ≤ a → D.HasDirectedHamiltonCycle) := by
  rfl

/-- Characterization of `IsHamiltonConnectivityThreshold`. -/
theorem isHamiltonConnectivityThreshold_iff {a K : ℕ} :
    IsHamiltonConnectivityThreshold a K ↔
      ∀ {n : ℕ} (D : Digraph (Fin n)), D.IsLoopless →
        TauCeti.IsVertexStrong D.AdjHom K → D.alphaTwo ≤ a → D.HasDirectedHamiltonCycle :=
  Iff.rfl

/-- Monotonicity of `IsHamiltonConnectivityThreshold` in the connectivity bound `K`. -/
theorem isHamiltonConnectivityThreshold_mono {a K K' : ℕ}
    (h : IsHamiltonConnectivityThreshold a K) (hK : K ≤ K') :
    IsHamiltonConnectivityThreshold a K' := fun D hloop hconn hα ↦
  h D hloop (hconn.anti hK) hα

private def isoOfEquiv {V W : Type*} (D : Digraph V) (e : V ≃ W) :
    D.Iso ({ Adj := fun x y ↦ D.Adj (e.symm x) (e.symm y) } : Digraph W) where
  toEquiv := e
  map_rel_iff' := by intro a b; simp

/-- `IsHamiltonConnectivityThreshold a K` is equivalent to the same condition quantified over all
finite vertex types in any universe `u`. -/
theorem isHamiltonConnectivityThreshold_iff_forall_fintype.{u} {a K : ℕ} :
    IsHamiltonConnectivityThreshold a K ↔
      ∀ {V : Type u} [Fintype V] (D : Digraph V), D.IsLoopless →
        TauCeti.IsVertexStrong D.AdjHom K → D.alphaTwo ≤ a → D.HasDirectedHamiltonCycle := by
  constructor
  · intro h V _ D hloop hconn hα
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let φ := isoOfEquiv D e
    have hE := h _ (φ.isLoopless_iff.mp hloop) (φ.isVertexStrong_congr.mp hconn)
      (φ.alphaTwo_eq ▸ hα)
    exact φ.hasDirectedHamiltonCycle_iff.mpr hE
  · intro h n D hloop hconn hα
    let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let φ := isoOfEquiv D e
    have hE := h _ (φ.isLoopless_iff.mp hloop) (φ.isVertexStrong_congr.mp hconn)
      (φ.alphaTwo_eq ▸ hα)
    exact φ.hasDirectedHamiltonCycle_iff.mpr hE

/-- The threshold function `f2 a`, defined as the least integer `K` such that every loopless
finite `K`-vertex-strong digraph with `alphaTwo ≤ a` has a directed Hamilton cycle. -/
noncomputable def f2 (a : ℕ) : ℕ :=
  sInf {K : ℕ | IsHamiltonConnectivityThreshold a K}

/-- Definitional unfolding of `f2`. -/
theorem f2_def (a : ℕ) : f2 a = sInf {K : ℕ | IsHamiltonConnectivityThreshold a K} := by
  rfl

/-- Any valid connectivity threshold `K` is an upper bound on `f2 a`. -/
theorem f2_le_of_isHamiltonConnectivityThreshold {a K : ℕ}
    (h : IsHamiltonConnectivityThreshold a K) : f2 a ≤ K :=
  Nat.sInf_le h

/-- Whenever a finite threshold exists for `a`, `f2 a` itself is a valid threshold. -/
theorem isHamiltonConnectivityThreshold_f2 {a : ℕ}
    (h : ∃ K, IsHamiltonConnectivityThreshold a K) :
    IsHamiltonConnectivityThreshold a (f2 a) :=
  Nat.sInf_mem (s := {K : ℕ | IsHamiltonConnectivityThreshold a K}) h

end Threshold

section Contraction

/-- The vertex type of the auxiliary contraction digraph $D^*$ obtained by replacing $q$ paths
covering `S` with $q$ new vertices `Fin q`. -/
abbrev ContractVertex (V : Type*) (S : Finset V) (q : ℕ) := {v : V // v ∉ S} ⊕ Fin q

/-- Cardinality of the contracted vertex type `ContractVertex V S q`. -/
theorem card_contractVertex {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) (q : ℕ) :
    Fintype.card (ContractVertex V S q) = Fintype.card V - S.card + q := by
  rw [Fintype.card_sum, Fintype.card_fin]
  have hsub : Fintype.card {v : V // v ∉ S} = Fintype.card V - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  rw [hsub]

/-- A family `P : Fin q → List V` is a vertex-disjoint directed path cover of `S` in `D`. -/
def PathCoverOn {V : Type*} (D : Digraph V) (S : Finset V) (q : ℕ) (P : Fin q → List V) : Prop :=
  (∀ j : Fin q, D.IsDirectedPath (P j)) ∧
  (∀ j : Fin q, ∀ v ∈ P j, v ∈ S) ∧
  (∀ i j : Fin q, i ≠ j → List.Disjoint (P i) (P j)) ∧
  (∀ v ∈ S, ∃ j : Fin q, v ∈ P j)

/-- Definitional unfolding of `PathCoverOn`. -/
theorem pathCoverOn_def {V : Type*} (D : Digraph V) (S : Finset V) (q : ℕ) (P : Fin q → List V) :
    PathCoverOn D S q P =
      ((∀ j : Fin q, D.IsDirectedPath (P j)) ∧
        (∀ j : Fin q, ∀ v ∈ P j, v ∈ S) ∧
        (∀ i j : Fin q, i ≠ j → List.Disjoint (P i) (P j)) ∧
        (∀ v ∈ S, ∃ j : Fin q, v ∈ P j)) := by
  rfl

/-- Characterization of `PathCoverOn`. -/
theorem pathCoverOn_iff {V : Type*} {D : Digraph V} {S : Finset V} {q : ℕ}
    {P : Fin q → List V} :
    PathCoverOn D S q P ↔
      (∀ j : Fin q, D.IsDirectedPath (P j)) ∧
      (∀ j : Fin q, ∀ v ∈ P j, v ∈ S) ∧
      (∀ i j : Fin q, i ≠ j → List.Disjoint (P i) (P j)) ∧
      (∀ v ∈ S, ∃ j : Fin q, v ∈ P j) :=
  Iff.rfl

theorem PathCoverOn.isDirectedPath {V : Type*} {D : Digraph V} {S : Finset V} {q : ℕ}
    {P : Fin q → List V} (h : PathCoverOn D S q P) (j : Fin q) :
    D.IsDirectedPath (P j) := h.1 j

theorem PathCoverOn.mem_of_mem {V : Type*} {D : Digraph V} {S : Finset V} {q : ℕ}
    {P : Fin q → List V} (h : PathCoverOn D S q P) {j : Fin q} {v : V} (hv : v ∈ P j) :
    v ∈ S := h.2.1 j v hv

theorem PathCoverOn.disjoint {V : Type*} {D : Digraph V} {S : Finset V} {q : ℕ}
    {P : Fin q → List V} (h : PathCoverOn D S q P) {i j : Fin q} (hij : i ≠ j) :
    List.Disjoint (P i) (P j) := h.2.2.1 i j hij

theorem PathCoverOn.exists_mem {V : Type*} {D : Digraph V} {S : Finset V} {q : ℕ}
    {P : Fin q → List V} (h : PathCoverOn D S q P) {v : V} (hv : v ∈ S) :
    ∃ j : Fin q, v ∈ P j := h.2.2.2 v hv

theorem PathCoverOn.ne_nil {V : Type*} {D : Digraph V} {S : Finset V} {q : ℕ}
    {P : Fin q → List V} (h : PathCoverOn D S q P) (j : Fin q) :
    P j ≠ [] := (h.isDirectedPath j).ne_nil

theorem PathCoverOn.nodup {V : Type*} {D : Digraph V} {S : Finset V} {q : ℕ}
    {P : Fin q → List V} (h : PathCoverOn D S q P) (j : Fin q) :
    (P j).Nodup := (h.isDirectedPath j).nodup

theorem PathCoverOn.isChain {V : Type*} {D : Digraph V} {S : Finset V} {q : ℕ}
    {P : Fin q → List V} (h : PathCoverOn D S q P) (j : Fin q) :
    (P j).IsChain D.Adj := (h.isDirectedPath j).isChain

/-- The auxiliary contraction digraph $D^*$ on `ContractVertex V S q` determined by start
endpoints `s` and end endpoints `r` of the contracted paths, with loops ignored. -/
def contractDigraph {V : Type*} (D : Digraph V) (S : Finset V) {q : ℕ}
    (s r : Fin q → V) : Digraph (ContractVertex V S q) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inl v => u ≠ v ∧ D.Adj u.1 v.1
    | Sum.inl u, Sum.inr j => D.Adj u.1 (s j)
    | Sum.inr j, Sum.inl u => D.Adj (r j) u.1
    | Sum.inr i, Sum.inr j => i ≠ j ∧ D.Adj (r i) (s j)

/-- Definitional unfolding of `contractDigraph` adjacency. -/
theorem contractDigraph_adj_def {V : Type*} (D : Digraph V) (S : Finset V) {q : ℕ}
    (s r : Fin q → V) (x y : ContractVertex V S q) :
    (contractDigraph D S s r).Adj x y =
      (match x, y with
      | Sum.inl u, Sum.inl v => u ≠ v ∧ D.Adj u.1 v.1
      | Sum.inl u, Sum.inr j => D.Adj u.1 (s j)
      | Sum.inr j, Sum.inl u => D.Adj (r j) u.1
      | Sum.inr i, Sum.inr j => i ≠ j ∧ D.Adj (r i) (s j)) := by
  rfl

/-- Adjacency between two uncontracted vertices in `contractDigraph`. -/
@[simp] theorem contractDigraph_adj_inl_inl {V : Type*} (D : Digraph V) (S : Finset V) {q : ℕ}
    (s r : Fin q → V) (u v : {v : V // v ∉ S}) :
    (contractDigraph D S s r).Adj (Sum.inl u) (Sum.inl v) ↔ u ≠ v ∧ D.Adj u.1 v.1 :=
  Iff.rfl

/-- Adjacency from an uncontracted vertex to a contracted path vertex in `contractDigraph`. -/
@[simp] theorem contractDigraph_adj_inl_inr {V : Type*} (D : Digraph V) (S : Finset V) {q : ℕ}
    (s r : Fin q → V) (u : {v : V // v ∉ S}) (j : Fin q) :
    (contractDigraph D S s r).Adj (Sum.inl u) (Sum.inr j) ↔ D.Adj u.1 (s j) :=
  Iff.rfl

/-- Adjacency from a contracted path vertex to an uncontracted vertex in `contractDigraph`. -/
@[simp] theorem contractDigraph_adj_inr_inl {V : Type*} (D : Digraph V) (S : Finset V) {q : ℕ}
    (s r : Fin q → V) (j : Fin q) (u : {v : V // v ∉ S}) :
    (contractDigraph D S s r).Adj (Sum.inr j) (Sum.inl u) ↔ D.Adj (r j) u.1 :=
  Iff.rfl

/-- Adjacency between two contracted path vertices in `contractDigraph`. -/
@[simp] theorem contractDigraph_adj_inr_inr {V : Type*} (D : Digraph V) (S : Finset V) {q : ℕ}
    (s r : Fin q → V) (i j : Fin q) :
    (contractDigraph D S s r).Adj (Sum.inr i) (Sum.inr j) ↔ i ≠ j ∧ D.Adj (r i) (s j) :=
  Iff.rfl

/-- For a loopless digraph `D`, adjacency between uncontracted vertices in `contractDigraph`
coincides with adjacency in `D`. -/
theorem contractDigraph_adj_inl_inl_of_isLoopless {V : Type*} {D : Digraph V}
    (hloop : D.IsLoopless) (S : Finset V) {q : ℕ} (s r : Fin q → V)
    (u v : {v : V // v ∉ S}) :
    (contractDigraph D S s r).Adj (Sum.inl u) (Sum.inl v) ↔ D.Adj u.1 v.1 := by
  simp only [contractDigraph_adj_inl_inl, and_iff_right_iff_imp]
  intro hadj huv
  subst huv
  exact hloop u.1 hadj

/-- The contraction digraph `contractDigraph D S s r` is always loopless. -/
theorem isLoopless_contractDigraph {V : Type*} (D : Digraph V) (S : Finset V) {q : ℕ}
    (s r : Fin q → V) :
    (contractDigraph D S s r).IsLoopless := by
  rw [Digraph.isLoopless_iff]
  rintro (u | i) h
  · exact h.1 rfl
  · exact h.1 rfl

end Contraction

end Papers.arxiv_2606_08401
