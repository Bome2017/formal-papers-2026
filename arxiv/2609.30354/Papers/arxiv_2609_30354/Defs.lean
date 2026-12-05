module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sogol Jahanbekam, "Spanning Trees with Many
   Leaves in Graphs of Minimum Degree at Least 7", arXiv:2609.30354 (v1),
   https://arxiv.org/abs/2609.30354. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import PaperLib.Combinatorics.SimpleGraph.SubtreeHull
public import PaperLib.Combinatorics.SimpleGraph.TreeGluing
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Rat.Floor

import Mathlib.Tactic.Linarith

/-!
# Maximum-Leaf Guarantee `l(n, δ)`, Control Quantities, and Subtree Vertex Partitions

This module formalizes the foundational definitions, algorithm control quantities (`a_δ`, `β_i`,
`I_δ`), and current-subtree vertex partitions (`X`, `Y`, `Z`, `N_Z(v)`, and sizes `x`, `y`, `z`)
from Section 1 and Section 2 of Sogol Jahanbekam, *Spanning Trees with Many Leaves in Graphs of
Minimum Degree at Least 7* (`arXiv:2609.30354v1`).

## Main declarations

- **Maximum-leaf spanning tree guarantee (`l(n, δ)`)**:
  `Papers.«arxiv-2609.30354».HasSpanningTreeWithLeaves`,
  `Papers.«arxiv-2609.30354».maxLeafGuarantee`,
  `Papers.«arxiv-2609.30354».connectedDominationBound`,
  `Papers.«arxiv-2609.30354».le_maxLeafGuarantee_of_forall`,
  `Papers.«arxiv-2609.30354».maxLeafGuarantee_le_card`,
  `Papers.«arxiv-2609.30354».maxLeafGuarantee_eq_sSup_unbounded`.
- **Algorithm control quantities (`a_δ`, `β_i`, `I_δ`)**:
  `Papers.«arxiv-2609.30354».aDelta`, `Papers.«arxiv-2609.30354».iMax`,
  `Papers.«arxiv-2609.30354».beta`, `Papers.«arxiv-2609.30354».aDelta_eq_div`,
  `Papers.«arxiv-2609.30354».iMax_eq_div`, `Papers.«arxiv-2609.30354».aDelta_eq_iMax_add_two`,
  `Papers.«arxiv-2609.30354».beta_eq_div`,
  `Papers.«arxiv-2609.30354».aDelta_sub_sub_one_le_two_mul_beta`,
  `Papers.«arxiv-2609.30354».two_mul_sub_two_le_three_mul_aDelta_sub_one`.
- **Subtree sets (`X, Y, Z, N_Z(v)`) and counts (`x, y, z`)**:
  `Papers.«arxiv-2609.30354».vertFinset`, `Papers.«arxiv-2609.30354».subNeighborFinset`,
  `Papers.«arxiv-2609.30354».subDegree`, `Papers.«arxiv-2609.30354».treeLeaves`,
  `Papers.«arxiv-2609.30354».nonLeaves`, `Papers.«arxiv-2609.30354».extVerts`,
  `Papers.«arxiv-2609.30354».xCount`, `Papers.«arxiv-2609.30354».yCount`,
  `Papers.«arxiv-2609.30354».zCount`, `Papers.«arxiv-2609.30354».nzNeighbors`,
  `Papers.«arxiv-2609.30354».xCount_add_yCount_add_zCount`.

## Source correspondence

- `jahanbekam-delta7-general.tex`, Section 1 (line 31):
  `HasSpanningTreeWithLeaves`, `maxLeafGuarantee`, `connectedDominationBound`.
- `jahanbekam-delta7-general.tex`, Section 2 (`\label{sec:alg}`,
  lines 65–73, 95): `aDelta`, `beta`, `iMax`, `nonLeaves`, `treeLeaves`, `extVerts`, `xCount`,
  `yCount`, `zCount`, `nzNeighbors`, `xCount_add_yCount_add_zCount`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30354

open SimpleGraph

/-! ### 1. Maximum-Leaf Spanning Tree Guarantee `l(n, δ)` -/

section MaxLeafGuarantee

variable {V W : Type*}

/-- A finite simple graph `G` has a spanning tree with at least `m` leaves (vertices of degree `1`
in the spanning tree). -/
def HasSpanningTreeWithLeaves [Fintype V] (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ T : G.SpanningTree, by classical exact m ≤ T.toSimpleGraph.leaves.card

/-- Unfolding characterization of `HasSpanningTreeWithLeaves`. -/
theorem hasSpanningTreeWithLeaves_def [Fintype V] (G : SimpleGraph V) (m : ℕ) :
    HasSpanningTreeWithLeaves G m ↔
      ∃ T : G.SpanningTree, by classical exact m ≤ T.toSimpleGraph.leaves.card :=
  Iff.rfl

/-- Equivalence of `HasSpanningTreeWithLeaves` with an unbundled subgraph `T ≤ G` that is a tree. -/
theorem hasSpanningTreeWithLeaves_iff_exists_isTree [Fintype V] (G : SimpleGraph V) (m : ℕ) :
    HasSpanningTreeWithLeaves G m ↔
      ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ by classical exact m ≤ T.leaves.card := by
  constructor
  · rintro ⟨T, hT⟩
    exact ⟨T.toSimpleGraph, T.le, T.isTree, hT⟩
  · rintro ⟨T, hle, hT, hm⟩
    exact ⟨⟨T, hle, hT⟩, hm⟩

/-- Graph isomorphisms preserve `HasSpanningTreeWithLeaves`. -/
theorem Iso.hasSpanningTreeWithLeaves_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (m : ℕ) :
    HasSpanningTreeWithLeaves G m ↔ HasSpanningTreeWithLeaves H m := by
  classical
  rw [hasSpanningTreeWithLeaves_iff_exists_isTree, hasSpanningTreeWithLeaves_iff_exists_isTree]
  constructor
  · rintro ⟨T, hle, hT, hm⟩
    let T' : SimpleGraph W := T.map e.toEquiv.toEmbedding
    have eT : T ≃g T' := Iso.map e.toEquiv T
    refine ⟨T', ?_, eT.isTree_iff.mp hT, ?_⟩
    · intro x y hxy
      rcases hxy with ⟨_, a, b, hab, rfl, rfl⟩
      exact e.map_rel_iff.mpr (hle hab)
    · convert hm.trans_eq eT.card_leaves_eq
  · rintro ⟨T, hle, hT, hm⟩
    let T' : SimpleGraph V := T.map e.symm.toEquiv.toEmbedding
    have eT : T ≃g T' := Iso.map e.symm.toEquiv T
    refine ⟨T', ?_, eT.isTree_iff.mp hT, ?_⟩
    · intro x y hxy
      rcases hxy with ⟨_, a, b, hab, rfl, rfl⟩
      exact e.symm.map_rel_iff.mpr (hle hab)
    · convert hm.trans_eq eT.card_leaves_eq

/-- The quantity `l(n, δ)`: the largest integer `m ≤ n` such that every connected `n`-vertex simple
graph of minimum degree at least `δ` has a spanning tree with at least `m` leaves. -/
noncomputable def maxLeafGuarantee (n δ : ℕ) : ℕ :=
  sSup {m : ℕ | m ≤ n ∧ ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → δ ≤ G.minDegree → HasSpanningTreeWithLeaves G m}

/-- Definitional characterization of `maxLeafGuarantee`. -/
theorem maxLeafGuarantee_def (n δ : ℕ) :
    maxLeafGuarantee n δ =
      sSup {m : ℕ | m ≤ n ∧ ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.Connected → δ ≤ G.minDegree → HasSpanningTreeWithLeaves G m} :=
  rfl

/-- The largest connected domination number `n - l(n, δ)` across connected `n`-vertex graphs of
minimum degree at least `δ`. -/
noncomputable def connectedDominationBound (n δ : ℕ) : ℕ :=
  n - maxLeafGuarantee n δ

/-- Definitional characterization of `connectedDominationBound`. -/
theorem connectedDominationBound_def (n δ : ℕ) :
    connectedDominationBound n δ = n - maxLeafGuarantee n δ :=
  rfl

private theorem bddAbove_maxLeafGuaranteeSet (n δ : ℕ) :
    BddAbove {m : ℕ | m ≤ n ∧ ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected → δ ≤ G.minDegree → HasSpanningTreeWithLeaves G m} :=
  ⟨n, fun _ hm ↦ hm.1⟩

private theorem zero_mem_maxLeafGuaranteeSet (n δ : ℕ) :
    0 ∈ {m : ℕ | m ≤ n ∧ ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected → δ ≤ G.minDegree → HasSpanningTreeWithLeaves G m} := by
  refine ⟨Nat.zero_le n, fun G _ hconn _ ↦ ?_⟩
  obtain ⟨T⟩ := hconn.nonempty_spanningTree
  exact ⟨T, Nat.zero_le _⟩

/-- Always `maxLeafGuarantee n δ ≤ n`. -/
theorem maxLeafGuarantee_le_card (n δ : ℕ) : maxLeafGuarantee n δ ≤ n :=
  csSup_le ⟨0, zero_mem_maxLeafGuaranteeSet n δ⟩ fun _ hm ↦ hm.1

/-- If every connected `n`-vertex simple graph on `Fin n` of minimum degree at least `δ` has a
spanning tree with at least `m` leaves (with `m ≤ n`), then `m ≤ maxLeafGuarantee n δ`. -/
theorem le_maxLeafGuarantee_of_forall {n δ m : ℕ} (hmn : m ≤ n)
    (h : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected → δ ≤ G.minDegree → HasSpanningTreeWithLeaves G m) :
    m ≤ maxLeafGuarantee n δ :=
  le_csSup (bddAbove_maxLeafGuaranteeSet n δ) ⟨hmn, h⟩

/-- Whenever `δ < n` (so the complete graph `K_n` is a connected `n`-vertex graph of minimum degree
`n - 1 ≥ δ`), the bound `m ≤ n` is automatic and `maxLeafGuarantee n δ` coincides with the
unrestricted supremum. -/
theorem maxLeafGuarantee_eq_sSup_unbounded {n δ : ℕ} (hδn : δ < n) :
    maxLeafGuarantee n δ =
      sSup {m : ℕ | ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.Connected → δ ≤ G.minDegree → HasSpanningTreeWithLeaves G m} := by
  refine congrArg sSup (Set.ext fun m ↦ ⟨fun hm ↦ hm.2, fun hm ↦ ⟨?_, hm⟩⟩)
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hconn : (⊤ : SimpleGraph (Fin n)).Connected := connected_top
  have hmindeg : δ ≤ (⊤ : SimpleGraph (Fin n)).minDegree := by
    obtain ⟨v, hv⟩ := (⊤ : SimpleGraph (Fin n)).exists_minimal_degree_vertex
    rw [hv, ← card_neighborFinset_eq_degree, neighborFinset_top, Finset.card_compl,
      Finset.card_singleton, Fintype.card_fin]
    omega
  obtain ⟨T, hT⟩ := hm ⊤ hconn hmindeg
  classical
  exact hT.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))

/-- The guarantee `maxLeafGuarantee n δ` applies to any finite connected `n`-vertex graph on an
arbitrary vertex type `V` (via transport along `Fintype.equivFinOfCardEq`). -/
theorem hasSpanningTreeWithLeaves_maxLeafGuarantee [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {δ : ℕ} (hmindeg : δ ≤ G.minDegree) :
    HasSpanningTreeWithLeaves G (maxLeafGuarantee (Fintype.card V) δ) := by
  classical
  set n := Fintype.card V
  set S : Set ℕ := {m : ℕ | m ≤ n ∧ ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    H.Connected → δ ≤ H.minDegree → HasSpanningTreeWithLeaves H m}
  have hmem : maxLeafGuarantee n δ ∈ S :=
    Nat.sSup_mem ⟨0, zero_mem_maxLeafGuaranteeSet n δ⟩ (bddAbove_maxLeafGuaranteeSet n δ)
  let e : V ≃ Fin n := Fintype.equivFin V
  let H : SimpleGraph (Fin n) := G.map e.toEmbedding
  have eGH : G ≃g H := Iso.map e G
  have hconnH : H.Connected := eGH.connected_iff.mp hconn
  have hmindegH : δ ≤ H.minDegree := by
    have hdeg_eq : H.minDegree = G.minDegree := by
      have : Nonempty V := hconn.nonempty
      have : Nonempty (Fin n) := hconnH.nonempty
      apply le_antisymm
      · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
        rw [hv, ← eGH.degree_eq v]
        exact H.minDegree_le_degree (eGH v)
      · obtain ⟨w, hw⟩ := H.exists_minimal_degree_vertex
        rw [hw, ← eGH.symm.degree_eq w]
        exact G.minDegree_le_degree (eGH.symm w)
    omega
  exact (Iso.hasSpanningTreeWithLeaves_iff eGH _).mpr (hmem.2 H hconnH hmindegH)

end MaxLeafGuarantee

/-! ### 2. Algorithm Control Quantities `a_δ`, `β_i`, and `I_δ` -/

section ControlQuantities

/-- The parameter `a_δ = ⌈(2δ - 1) / 3⌉` controlling extension `(E1_i)`. -/
def aDelta (δ : ℕ) : ℕ :=
  ⌈((2 : ℚ) * δ - 1) / 3⌉₊

/-- Definitional characterization of `aDelta`. -/
theorem aDelta_def (δ : ℕ) : aDelta δ = ⌈((2 : ℚ) * δ - 1) / 3⌉₊ := rfl

/-- The number of stages `I_δ = ⌈(2δ - 7) / 3⌉`. -/
def iMax (δ : ℕ) : ℕ :=
  ⌈((2 : ℚ) * δ - 7) / 3⌉₊

/-- Definitional characterization of `iMax`. -/
theorem iMax_def (δ : ℕ) : iMax δ = ⌈((2 : ℚ) * δ - 7) / 3⌉₊ := rfl

/-- The threshold `β_i = ⌈(2δ - 4 - 3i) / 6⌉` controlling extension `(E2_i)` in stage `i`. -/
def beta (δ i : ℕ) : ℕ :=
  ⌈((2 : ℚ) * δ - 4 - 3 * i) / 6⌉₊

/-- Definitional characterization of `beta`. -/
theorem beta_def (δ i : ℕ) : beta δ i = ⌈((2 : ℚ) * δ - 4 - 3 * i) / 6⌉₊ := rfl

/-- Natural-division representation `a_δ = (2δ + 1) / 3` for `1 ≤ δ`. -/
theorem aDelta_eq_div {δ : ℕ} (hδ : 1 ≤ δ) : aDelta δ = (2 * δ + 1) / 3 := by
  apply le_antisymm
  · rw [aDelta, Nat.ceil_le]
    have h1 : 2 * δ - 1 ≤ 3 * ((2 * δ + 1) / 3) := by omega
    have h2 : ((2 * δ - 1 : ℕ) : ℚ) ≤ ((3 * ((2 * δ + 1) / 3) : ℕ) : ℚ) := by exact_mod_cast h1
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_mul,
      Nat.cast_ofNat] at h2
    linarith
  · have hle : ((2 : ℚ) * δ - 1) / 3 ≤ (aDelta δ : ℚ) := Nat.le_ceil _
    have hmul : ((2 * δ - 1 : ℕ) : ℚ) ≤ ((3 * aDelta δ : ℕ) : ℚ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_mul,
        Nat.cast_ofNat]
      linarith
    have hnat : 2 * δ - 1 ≤ 3 * aDelta δ := by exact_mod_cast hmul
    omega

/-- Natural-division representation `I_δ = (2δ - 5) / 3` for `3 ≤ δ`. -/
theorem iMax_eq_div {δ : ℕ} (hδ : 3 ≤ δ) : iMax δ = (2 * δ - 5) / 3 := by
  by_cases h3 : δ = 3
  · subst h3
    rw [iMax]
    have hneg : ((2 : ℚ) * (3 : ℕ) - 7) / 3 ≤ 0 := by push_cast; linarith
    rw [Nat.ceil_eq_zero.mpr hneg]
  · apply le_antisymm
    · rw [iMax, Nat.ceil_le]
      have h1 : 2 * δ - 7 ≤ 3 * ((2 * δ - 5) / 3) := by omega
      have h2 : ((2 * δ - 7 : ℕ) : ℚ) ≤ ((3 * ((2 * δ - 5) / 3) : ℕ) : ℚ) := by exact_mod_cast h1
      rw [Nat.cast_sub (by omega)] at h2
      push_cast at h2
      linarith
    · have hle : ((2 : ℚ) * δ - 7) / 3 ≤ (iMax δ : ℚ) := Nat.le_ceil _
      have hmul : ((2 * δ - 7 : ℕ) : ℚ) ≤ ((3 * iMax δ : ℕ) : ℚ) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        linarith
      have hnat : 2 * δ - 7 ≤ 3 * iMax δ := by exact_mod_cast hmul
      omega

/-- For `3 ≤ δ`, `a_δ = I_δ + 2`. -/
theorem aDelta_eq_iMax_add_two {δ : ℕ} (hδ : 3 ≤ δ) : aDelta δ = iMax δ + 2 := by
  rw [aDelta_eq_div (by omega), iMax_eq_div hδ]
  omega

/-- Natural-division representation `β_i = (2δ + 1 - 3i) / 6` for `0 ≤ i ≤ I_δ` and `3 ≤ δ`. -/
theorem beta_eq_div {δ i : ℕ} (hδ : 3 ≤ δ) (hi : i ≤ iMax δ) :
    beta δ i = (2 * δ + 1 - 3 * i) / 6 := by
  have hi' : 3 * i ≤ 2 * δ - 5 := by
    have := iMax_eq_div hδ
    omega
  apply le_antisymm
  · rw [beta, Nat.ceil_le]
    have h1 : 2 * δ - 4 - 3 * i ≤ 6 * ((2 * δ + 1 - 3 * i) / 6) := by omega
    have h2 : ((2 * δ - 4 - 3 * i : ℕ) : ℚ) ≤
        ((6 * ((2 * δ + 1 - 3 * i) / 6) : ℕ) : ℚ) := by exact_mod_cast h1
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h2
    push_cast at h2
    linarith
  · have hle : ((2 : ℚ) * δ - 4 - 3 * i) / 6 ≤ (beta δ i : ℚ) := Nat.le_ceil _
    have hmul : ((2 * δ - 4 - 3 * i : ℕ) : ℚ) ≤ ((6 * beta δ i : ℕ) : ℚ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      linarith
    have hnat : 2 * δ - 4 - 3 * i ≤ 6 * beta δ i := by exact_mod_cast hmul
    omega

/-- For `3 ≤ δ` and `i ≤ I_δ`, `1 ≤ a_δ - i - 1`. -/
theorem one_le_aDelta_sub_sub_one {δ i : ℕ} (hδ : 3 ≤ δ) (hi : i ≤ iMax δ) :
    1 ≤ aDelta δ - i - 1 := by
  have := aDelta_eq_iMax_add_two hδ
  omega

/-- For `3 ≤ δ` and `i ≤ I_δ`, `1 ≤ β_i`. -/
theorem one_le_beta {δ i : ℕ} (hδ : 3 ≤ δ) (hi : i ≤ iMax δ) : 1 ≤ beta δ i := by
  rw [beta_eq_div hδ hi]
  have := iMax_eq_div hδ
  omega

/-- The key inequality `(a_δ - i - 1) / 2 ≤ β_i` (in integer form `a_δ - i - 1 ≤ 2 β_i`) for
`0 ≤ i ≤ I_δ` from the proof of Lemma 5 (`\label{lem:ratio}`). -/
theorem aDelta_sub_sub_one_le_two_mul_beta {δ i : ℕ} (hδ : 3 ≤ δ) (hi : i ≤ iMax δ) :
    aDelta δ - i - 1 ≤ 2 * beta δ i := by
  rw [aDelta_eq_div (by omega), beta_eq_div hδ hi]
  have := iMax_eq_div hδ
  omega

/-- The key inequality `(δ - 2) / 3 ≤ (a_δ - 1) / 2` (in integer form `2(δ - 2) ≤ 3(a_δ - 1)`)
from the proof of Lemma 5 (`\label{lem:ratio}`). -/
theorem two_mul_sub_two_le_three_mul_aDelta_sub_one {δ : ℕ} (hδ : 2 ≤ δ) :
    2 * (δ - 2) ≤ 3 * (aDelta δ - 1) := by
  rw [aDelta_eq_div (by omega)]
  omega

/-- For `3 ≤ δ`, `a_δ ≤ δ - 1`, so `2 ≤ δ - a_δ + i + 1`. -/
theorem aDelta_le_sub_one {δ : ℕ} (hδ : 3 ≤ δ) : aDelta δ ≤ δ - 1 := by
  rw [aDelta_eq_div (by omega)]
  omega

/-- For `7 ≤ δ`, `a_δ ≤ δ - 2`, so `3 ≤ δ - a_δ + i + 1`. -/
theorem aDelta_le_sub_two {δ : ℕ} (hδ : 7 ≤ δ) : aDelta δ ≤ δ - 2 := by
  rw [aDelta_eq_div (by omega)]
  omega

end ControlQuantities

/-! ### 3. Subtree Vertex Sets `X, Y, Z`, Sizes `x, y, z`, and Exterior Neighborhoods `N_Z(v)` -/

section SubtreePartition

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The finite vertex set `V(T)` of a subgraph `T : G.Subgraph`. -/
noncomputable def vertFinset (T : G.Subgraph) : Finset V := by
  classical exact T.verts.toFinset

@[simp]
theorem mem_vertFinset_iff {T : G.Subgraph} {v : V} : v ∈ vertFinset T ↔ v ∈ T.verts := by
  classical exact Set.mem_toFinset

/-- The finite neighborhood of `v` in a subgraph `T : G.Subgraph`. -/
noncomputable def subNeighborFinset (T : G.Subgraph) (v : V) : Finset V := by
  classical exact Finset.univ.filter (T.Adj v)

@[simp]
theorem mem_subNeighborFinset_iff {T : G.Subgraph} {v w : V} :
    w ∈ subNeighborFinset T v ↔ T.Adj v w := by
  classical simp [subNeighborFinset]

theorem subNeighborFinset_subset_vertFinset (T : G.Subgraph) (v : V) :
    subNeighborFinset T v ⊆ vertFinset T := by
  intro w hw
  rw [mem_vertFinset_iff]
  exact T.edge_vert (mem_subNeighborFinset_iff.mp hw).symm

/-- The degree of `v` in a subgraph `T : G.Subgraph`. -/
noncomputable def subDegree (T : G.Subgraph) (v : V) : ℕ :=
  (subNeighborFinset T v).card

theorem subDegree_def (T : G.Subgraph) (v : V) :
    subDegree T v = (subNeighborFinset T v).card := rfl

private theorem coe_degree_eq_subDegree (T : G.Subgraph) [Fintype T.verts] [DecidableRel T.coe.Adj]
    (v : T.verts) : T.coe.degree v = subDegree T v.1 := by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset, subDegree]
  refine Finset.card_bij (fun (u : T.verts) _ ↦ u.1) ?_ ?_ ?_
  · intro u hu
    rw [Set.mem_toFinset, mem_neighborSet] at hu
    exact mem_subNeighborFinset_iff.mpr hu
  · intro u₁ _ u₂ _ h
    exact Subtype.ext h
  · intro w hw
    have hadj : T.Adj v.1 w := mem_subNeighborFinset_iff.mp hw
    exact ⟨⟨w, T.edge_vert hadj.symm⟩, Set.mem_toFinset.mpr hadj, rfl⟩

/-- The set `Y(T)` of leaves of `T` (vertices of `T` of degree `1` in `T`), mapped from
`T.coe.leaves`. -/
noncomputable def treeLeaves (T : G.Subgraph) : Finset V := by
  classical exact T.coe.leaves.map (Function.Embedding.subtype _)

/-- The set `X(T)` of non-leaves of `T` (vertices of `T` of degree `≠ 1` in `T`), mapped from
`T.coe.internalNodes`. -/
noncomputable def nonLeaves (T : G.Subgraph) : Finset V := by
  classical exact T.coe.internalNodes.map (Function.Embedding.subtype _)

/-- The set `Z(T) = V(G) \ V(T)` of vertices outside `T`. -/
noncomputable def extVerts (T : G.Subgraph) : Finset V := by
  classical exact Finset.univ \ vertFinset T

theorem extVerts_def [DecidableEq V] (T : G.Subgraph) :
    extVerts T = Finset.univ \ vertFinset T := by
  ext v
  simp [extVerts]

/-- The number `x = |X(T)|` of non-leaves of `T`. -/
noncomputable def xCount (T : G.Subgraph) : ℕ :=
  (nonLeaves T).card

theorem xCount_def (T : G.Subgraph) : xCount T = (nonLeaves T).card := rfl

/-- The number `y = |Y(T)|` of leaves of `T`. -/
noncomputable def yCount (T : G.Subgraph) : ℕ :=
  (treeLeaves T).card

theorem yCount_def (T : G.Subgraph) : yCount T = (treeLeaves T).card := rfl

/-- The number `z = |Z(T)|` of vertices of `G` outside `T`. -/
noncomputable def zCount (T : G.Subgraph) : ℕ :=
  (extVerts T).card

theorem zCount_def (T : G.Subgraph) : zCount T = (extVerts T).card := rfl

/-- The exterior neighborhood `N_Z(v) = N_G(v) ∩ Z(T)` of `v` outside `T`. -/
noncomputable def nzNeighbors (T : G.Subgraph) (v : V) : Finset V := by
  classical exact (Finset.univ.filter (G.Adj v)) ∩ extVerts T

@[simp]
theorem mem_treeLeaves_iff {T : G.Subgraph} {v : V} :
    v ∈ treeLeaves T ↔ v ∈ T.verts ∧ subDegree T v = 1 := by
  classical
  simp only [treeLeaves, Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists,
    mem_leaves_iff]
  refine ⟨fun ⟨u, hu, hdeg, hval⟩ ↦ ?_, fun ⟨hv, hdeg⟩ ↦ ⟨v, hv, ?_, rfl⟩⟩
  · subst hval
    rw [coe_degree_eq_subDegree] at hdeg
    exact ⟨hu, hdeg⟩
  · rwa [coe_degree_eq_subDegree]

@[simp]
theorem mem_nonLeaves_iff {T : G.Subgraph} {v : V} :
    v ∈ nonLeaves T ↔ v ∈ T.verts ∧ subDegree T v ≠ 1 := by
  classical
  simp only [nonLeaves, Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists,
    mem_internalNodes_iff]
  refine ⟨fun ⟨u, hu, hdeg, hval⟩ ↦ ?_, fun ⟨hv, hdeg⟩ ↦ ⟨v, hv, ?_, rfl⟩⟩
  · subst hval
    rw [coe_degree_eq_subDegree] at hdeg
    exact ⟨hu, hdeg⟩
  · rwa [coe_degree_eq_subDegree]

@[simp]
theorem mem_extVerts_iff {T : G.Subgraph} {v : V} :
    v ∈ extVerts T ↔ v ∉ T.verts := by
  classical simp [extVerts]

@[simp]
theorem mem_nzNeighbors_iff {T : G.Subgraph} {v w : V} :
    w ∈ nzNeighbors T v ↔ G.Adj v w ∧ w ∉ T.verts := by
  classical simp [nzNeighbors]

theorem nzNeighbors_subset_extVerts (T : G.Subgraph) (v : V) :
    nzNeighbors T v ⊆ extVerts T := by
  intro w hw
  exact mem_extVerts_iff.mpr (mem_nzNeighbors_iff.mp hw).2

theorem notMem_nzNeighbors_self (T : G.Subgraph) (v : V) :
    v ∉ nzNeighbors T v := by
  rw [mem_nzNeighbors_iff]
  exact fun h ↦ G.loopless.irrefl v h.1

theorem treeLeaves_subset_vertFinset (T : G.Subgraph) :
    treeLeaves T ⊆ vertFinset T := by
  intro v hv
  exact mem_vertFinset_iff.mpr (mem_treeLeaves_iff.mp hv).1

theorem nonLeaves_subset_vertFinset (T : G.Subgraph) :
    nonLeaves T ⊆ vertFinset T := by
  intro v hv
  exact mem_vertFinset_iff.mpr (mem_nonLeaves_iff.mp hv).1

theorem disjoint_nonLeaves_treeLeaves (T : G.Subgraph) :
    Disjoint (nonLeaves T) (treeLeaves T) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  exact (mem_nonLeaves_iff.mp h1).2 (mem_treeLeaves_iff.mp h2).2

theorem nonLeaves_union_treeLeaves [DecidableEq V] (T : G.Subgraph) :
    nonLeaves T ∪ treeLeaves T = vertFinset T := by
  ext v
  simp only [Finset.mem_union, mem_nonLeaves_iff, mem_treeLeaves_iff, mem_vertFinset_iff]
  tauto

theorem xCount_add_yCount (T : G.Subgraph) :
    xCount T + yCount T = (vertFinset T).card := by
  classical
  rw [xCount, yCount, ← Finset.card_union_of_disjoint (disjoint_nonLeaves_treeLeaves T),
    nonLeaves_union_treeLeaves]

/-- At every stage of the algorithm, `x + y + z = n` (`|V(G)|`). -/
theorem xCount_add_yCount_add_zCount (T : G.Subgraph) :
    xCount T + yCount T + zCount T = Fintype.card V := by
  classical
  rw [xCount_add_yCount, zCount, extVerts, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ]
  exact Nat.add_sub_of_le (Finset.card_le_univ _)

/-- Every vertex in a connected subgraph `T` on at least `2` vertices has degree at least `1` in
`T`. -/
theorem one_le_subDegree_of_connected {T : G.Subgraph} (hconn : T.Connected)
    (hcard : 2 ≤ (vertFinset T).card) {v : V} (hv : v ∈ T.verts) :
    1 ≤ subDegree T v := by
  classical
  obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne hcard v
  rw [mem_vertFinset_iff] at hw
  obtain ⟨p⟩ := hconn.preconnected ⟨v, hv⟩ ⟨w, hw⟩
  have hne : (⟨v, hv⟩ : T.verts) ≠ ⟨w, hw⟩ := fun h ↦ hwv.symm (congrArg Subtype.val h)
  have hp : ¬p.Nil := Walk.not_nil_of_ne hne
  have hadj : T.Adj v p.snd.1 := p.adj_snd hp
  exact Finset.card_pos.mpr ⟨p.snd.1, mem_subNeighborFinset_iff.mpr hadj⟩

end SubtreePartition

end Papers.arxiv_2609_30354
