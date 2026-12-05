module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongyi Zhang, Yixin Cao, "Minimum Sum Set
   Cover: Structures and Algorithm", arXiv:2605.21920, https://arxiv.org/abs/2605.21920.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import PaperLib.Combinatorics.Hypergraph.Transversal
public import PaperLib.Combinatorics.Hypergraph.TreeLike

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Minimum Sum Set Cover

This module defines the fundamental notions for the minimum sum set cover (MSSC) problem on
finite hypergraphs (`Hypergraph V`) and simple graphs (`SimpleGraph V`), following Sections 1–2
of Zhongyi Zhang and Yixin Cao, *"Minimum Sum Set Cover: Structures and Algorithm"*
(`arXiv:2605.21920`).

## Main definitions

- `Papers.«arxiv-2605.21920».VertexOrdering`: a bijection `↥V(H) ≃ Fin H.order` assigning each
  vertex of `H` a unique `0`-indexed position (whose `1`-indexed position is `(σ v).1 + 1`).
- `Papers.«arxiv-2605.21920».deleteVertices`: the induced subhypergraph `H - S = H.induce Sᶜ`.
- `Papers.«arxiv-2605.21920».edgeCoverPos`: the `1`-indexed position `min_{v ∈ e} σ(v)` at which
  hyperedge `e` is first covered by `σ`.
- `Papers.«arxiv-2605.21920».effCov`: the effective coverage `r_σ(i)` of position `i`.
- `Papers.«arxiv-2605.21920».sumCoverCost`: total cost `∑ i, (i + 1) * r_σ(i)`.
- `Papers.«arxiv-2605.21920».minSumCost`: optimal cost `φ(H)`.
- `Papers.«arxiv-2605.21920».IsMinSumSetCover`: optimality predicate for an ordering `σ`.
- `Papers.«arxiv-2605.21920».coverSize`: implied set-cover size
  `|S_σ| = max_{e ∈ E(H)} min_{v ∈ e} σ(v)`.
- `Papers.«arxiv-2605.21920».tau`: classical minimum set-cover number `τ(H)` in `ℕ`.
- `Papers.«arxiv-2605.21920».tauPlus`: maximum size `\overrightarrow{τ}(H)` of `S_σ` over all
  optimal orderings `σ`.
- `Papers.«arxiv-2605.21920».HypergraphIso`: isomorphism between hypergraphs preserving `φ`,
  `τ`, and `\overrightarrow{τ}`.
- `Papers.«arxiv-2605.21920».toHypergraph_finite_vertexSet`: finiteness of the vertex set of
  `G.toHypergraph` for finite `V`.
-/

public section

namespace Papers.arxiv_2605_21920

open Finset
open scoped Hypergraph

section BasicDefs

variable {V : Type*}

/-- A vertex ordering of a hypergraph `H` is a bijection `↥V(H) ≃ Fin H.order`.
Position `i : Fin H.order` corresponds to the `(i.1 + 1)`-th selected vertex `σ.symm i`. -/
abbrev VertexOrdering (H : Hypergraph V) := ↥V(H) ≃ Fin H.order

/-- The subhypergraph `H - S` obtained by deleting vertex set `S` and all hyperedges intersecting
`S`, defined as the induced subhypergraph `H.induce Sᶜ`. -/
abbrev deleteVertices (H : Hypergraph V) (S : Set V) : Hypergraph V :=
  H.induce Sᶜ

/-- Vertex set of `deleteVertices H S` equals `V(H) \ S`. -/
theorem deleteVertices_vertexSet (H : Hypergraph V) (S : Set V) :
    V(deleteVertices H S) = V(H) \ S := by
  ext x; rfl

theorem mem_deleteVertices_edgeSet_iff {H : Hypergraph V} {S : Set V} {e : Set V} :
    e ∈ E(deleteVertices H S) ↔ e ∈ E(H) ∧ Disjoint e S := by
  simp only [deleteVertices, Hypergraph.induce_edgeSet, Set.mem_ofPred_eq,
    Set.subset_compl_iff_disjoint_right]

theorem deleteVertices_hasNonemptyEdges {H : Hypergraph V} (h : H.HasNonemptyEdges) (S : Set V) :
    (deleteVertices H S).HasNonemptyEdges :=
  fun _ he => h _ (mem_deleteVertices_edgeSet_iff.mp he).1

theorem deleteVertices_finite_vertexSet {H : Hypergraph V} (hV : V(H).Finite) (S : Set V) :
    V(deleteVertices H S).Finite :=
  hV.sdiff

@[simp]
theorem deleteVertices_empty (H : Hypergraph V) : deleteVertices H ∅ = H := by
  ext v
  · simp [deleteVertices]
  · simp

theorem deleteVertices_union (H : Hypergraph V) (S T : Set V) :
    deleteVertices (deleteVertices H S) T = deleteVertices H (S ∪ T) := by
  ext v
  · simp [deleteVertices, and_assoc]
  · simp only [mem_deleteVertices_edgeSet_iff, Set.disjoint_union_right, and_assoc]

theorem deleteVertices_isSubhypergraph (H : Hypergraph V) (S : Set V) :
    (deleteVertices H S).IsSubhypergraph H :=
  ⟨Set.sdiff_subset, fun _ he => (mem_deleteVertices_edgeSet_iff.mp he).1⟩

theorem deleteVertices_size_le {H : Hypergraph V} (hV : V(H).Finite) (S : Set V) :
    (deleteVertices H S).size ≤ H.size := by
  rw [Hypergraph.size_def, Hypergraph.size_def]
  exact Set.ncard_le_ncard (fun _ he => (mem_deleteVertices_edgeSet_iff.mp he).1)
    (H.finite_edgeSet_of_finite_vertexSet hV)

theorem deleteVertices_vertexCoverNum_le (H : Hypergraph V) (S : Set V) :
    (deleteVertices H S).vertexCoverNum ≤ H.vertexCoverNum := by
  rw [Hypergraph.vertexCoverNum_def, Hypergraph.vertexCoverNum_def]
  apply le_sInf
  rintro _ ⟨T, hT, rfl⟩
  refine sInf_le ⟨T, ?_, rfl⟩
  intro e he
  exact hT e (mem_deleteVertices_edgeSet_iff.mp he).1

/-- Classical minimum set-cover (transversal) number `τ(H)` as a natural number. -/
noncomputable def tau (H : Hypergraph V) : ℕ :=
  H.vertexCoverNum.toNat

theorem vertexCoverNum_ne_top_of_finite {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) : H.vertexCoverNum ≠ ⊤ := by
  have hcov : H.IsVertexCover V(H) := by
    intro e he
    obtain ⟨x, hx⟩ := hne e he
    exact ⟨x, hx, H.mem_vertexSet_of_mem_edgeSet he hx⟩
  have hle : H.vertexCoverNum ≤ V(H).encard := hcov.vertexCoverNum_le_encard
  exact ne_top_of_le_ne_top hV.encard_lt_top.ne hle

theorem coe_tau_eq_vertexCoverNum {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) : (tau H : ℕ∞) = H.vertexCoverNum :=
  ENat.natCast_toNat (vertexCoverNum_ne_top_of_finite hV hne)

theorem tau_le_ncard_of_isVertexCover {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) {T : Set V} (hT : H.IsVertexCover T) (hTf : T.Finite) :
    tau H ≤ T.ncard := by
  have h1 : (tau H : ℕ∞) ≤ (T.ncard : ℕ∞) := by
    rw [coe_tau_eq_vertexCoverNum hV hne, hTf.cast_ncard_eq]
    exact hT.vertexCoverNum_le_encard
  exact Nat.cast_le.mp h1

theorem exists_min_isVertexCover {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) :
    ∃ T : Set V, T ⊆ V(H) ∧ T.Finite ∧ H.IsVertexCover T ∧ T.ncard = tau H := by
  have hneS : (Set.encard '' {T : Set V | H.IsVertexCover T}).Nonempty := by
    refine ⟨V(H).encard, V(H), ?_, rfl⟩
    intro e he
    obtain ⟨x, hx⟩ := hne e he
    exact ⟨x, hx, H.mem_vertexSet_of_mem_edgeSet he hx⟩
  have hmem := csInf_mem hneS
  rw [← Hypergraph.vertexCoverNum_def] at hmem
  rcases hmem with ⟨T, hT, hTcard⟩
  refine ⟨T ∩ V(H), Set.inter_subset_right, hV.subset Set.inter_subset_right,
    hT.inter_vertexSet, ?_⟩
  have hle1 : (T ∩ V(H)).encard ≤ T.encard := Set.encard_le_encard Set.inter_subset_left
  have hle2 : H.vertexCoverNum ≤ (T ∩ V(H)).encard := hT.inter_vertexSet.vertexCoverNum_le_encard
  have heq : (T ∩ V(H)).encard = H.vertexCoverNum := le_antisymm (hle1.trans hTcard.le) hle2
  have hfin : (T ∩ V(H)).Finite := hV.subset Set.inter_subset_right
  have hcast : ((T ∩ V(H)).ncard : ℕ∞) = (tau H : ℕ∞) := by
    rw [hfin.cast_ncard_eq, heq, coe_tau_eq_vertexCoverNum hV hne]
  exact Nat.cast_injective hcast

theorem tau_deleteVertices_le {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) (S : Set V) :
    tau (deleteVertices H S) ≤ tau H := by
  have h1 : (tau (deleteVertices H S) : ℕ∞) ≤ (tau H : ℕ∞) := by
    rw [coe_tau_eq_vertexCoverNum (deleteVertices_finite_vertexSet hV S)
        (deleteVertices_hasNonemptyEdges hne S),
      coe_tau_eq_vertexCoverNum hV hne]
    exact deleteVertices_vertexCoverNum_le H S
  exact Nat.cast_le.mp h1

theorem tau_pos_of_nonempty_edgeSet {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) (hE : E(H).Nonempty) : 0 < tau H := by
  obtain ⟨T, -, hTf, hT, hcard⟩ := exists_min_isVertexCover hV hne
  obtain ⟨e, he⟩ := hE
  obtain ⟨x, -, hxT⟩ := hT e he
  rw [← hcard]
  exact (Set.ncard_pos hTf).mpr ⟨x, hxT⟩

theorem tau_eq_zero_iff {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) : tau H = 0 ↔ E(H) = ∅ := by
  constructor
  · intro h0
    by_contra hE
    have := tau_pos_of_nonempty_edgeSet hV hne (Set.nonempty_iff_ne_empty.mpr hE)
    omega
  · intro hE
    have hcov : H.IsVertexCover ∅ := fun e he => by simp [hE] at he
    have := tau_le_ncard_of_isVertexCover hV hne hcov Set.finite_empty
    simpa using this

theorem nonempty_vertexOrdering {H : Hypergraph V} (hV : V(H).Finite) :
    Nonempty (VertexOrdering H) := by
  have : Fintype ↥V(H) := hV.fintype
  have hcard : Fintype.card ↥V(H) = H.order := by
    rw [Hypergraph.order_def, Set.ncard_def, ← Nat.card_eq_fintype_card]
    rfl
  exact ⟨(Fintype.equivFin ↥V(H)).trans (finCongr hcard)⟩

/-- The `1`-indexed position `min_{v ∈ e} σ(v)` at which hyperedge `e` is first hit by ordering
`σ`. Returns `0` if `e` contains no vertices of `H`. -/
noncomputable def edgeCoverPos (H : Hypergraph V) (σ : VertexOrdering H) (e : Set V) : ℕ :=
  sInf { k : ℕ | ∃ v : ↥V(H), (v : V) ∈ e ∧ (σ v).1 + 1 = k }

theorem edgeCoverPos_pos {H : Hypergraph V} (hne : H.HasNonemptyEdges) (σ : VertexOrdering H)
    {e : Set V} (he : e ∈ E(H)) : 1 ≤ edgeCoverPos H σ e := by
  obtain ⟨x, hx⟩ := hne e he
  have hneS : { k : ℕ | ∃ v : ↥V(H), (v : V) ∈ e ∧ (σ v).1 + 1 = k }.Nonempty :=
    ⟨(σ ⟨x, H.mem_vertexSet_of_mem_edgeSet he hx⟩).1 + 1,
      ⟨x, H.mem_vertexSet_of_mem_edgeSet he hx⟩, hx, rfl⟩
  have hmem := Nat.sInf_mem hneS
  rcases hmem with ⟨v, -, hv⟩
  change 1 ≤ sInf { k : ℕ | ∃ v : ↥V(H), (v : V) ∈ e ∧ (σ v).1 + 1 = k }
  omega

theorem edgeCoverPos_le_of_mem {H : Hypergraph V} (σ : VertexOrdering H) {e : Set V}
    {v : ↥V(H)} (hv : (v : V) ∈ e) : edgeCoverPos H σ e ≤ (σ v).1 + 1 :=
  Nat.sInf_le ⟨v, hv, rfl⟩

theorem exists_mem_edgeCoverPos_eq {H : Hypergraph V} (hne : H.HasNonemptyEdges)
    (σ : VertexOrdering H) {e : Set V} (he : e ∈ E(H)) :
    ∃ v : ↥V(H), (v : V) ∈ e ∧ edgeCoverPos H σ e = (σ v).1 + 1 := by
  obtain ⟨x, hx⟩ := hne e he
  have hneS : { k : ℕ | ∃ v : ↥V(H), (v : V) ∈ e ∧ (σ v).1 + 1 = k }.Nonempty :=
    ⟨(σ ⟨x, H.mem_vertexSet_of_mem_edgeSet he hx⟩).1 + 1,
      ⟨x, H.mem_vertexSet_of_mem_edgeSet he hx⟩, hx, rfl⟩
  obtain ⟨v, hve, hv⟩ := Nat.sInf_mem hneS
  exact ⟨v, hve, hv.symm⟩

theorem edgeCoverPos_le_order {H : Hypergraph V} (hne : H.HasNonemptyEdges)
    (σ : VertexOrdering H) {e : Set V} (he : e ∈ E(H)) : edgeCoverPos H σ e ≤ H.order := by
  obtain ⟨v, -, hv⟩ := exists_mem_edgeCoverPos_eq hne σ he
  rw [hv]
  exact (σ v).2

theorem edgeCoverPos_eq_iff {H : Hypergraph V} (hne : H.HasNonemptyEdges)
    (σ : VertexOrdering H) {e : Set V} (he : e ∈ E(H)) (i : Fin H.order) :
    edgeCoverPos H σ e = i.1 + 1 ↔
      (σ.symm i : V) ∈ e ∧ ∀ j : Fin H.order, j < i → (σ.symm j : V) ∉ e := by
  constructor
  · intro hpos
    obtain ⟨v, hve, hv⟩ := exists_mem_edgeCoverPos_eq hne σ he
    have hvi : σ v = i := Fin.ext (by omega)
    have hv' : v = σ.symm i := by rw [← hvi, Equiv.symm_apply_apply]
    subst hv'
    refine ⟨hve, fun j hj hje => ?_⟩
    have hle := edgeCoverPos_le_of_mem σ (v := σ.symm j) hje
    simp only [Equiv.apply_symm_apply] at hle
    exact absurd (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hj 1) (by omega)) (lt_irrefl _)
  · rintro ⟨hmem, hmin⟩
    have hle : edgeCoverPos H σ e ≤ i.1 + 1 := by
      simpa using edgeCoverPos_le_of_mem σ (v := σ.symm i) hmem
    obtain ⟨v, hve, hv⟩ := exists_mem_edgeCoverPos_eq hne σ he
    by_contra hne_eq
    have hlt : σ v < i := by
      change (σ v).1 < i.1
      omega
    have hnot := hmin (σ v) hlt
    rw [Equiv.symm_apply_apply] at hnot
    exact hnot hve

theorem edgeCoverPos_le_iff {H : Hypergraph V} (hne : H.HasNonemptyEdges)
    (σ : VertexOrdering H) {e : Set V} (he : e ∈ E(H)) (k : ℕ) :
    edgeCoverPos H σ e ≤ k ↔ ∃ v : ↥V(H), (v : V) ∈ e ∧ (σ v).1 + 1 ≤ k := by
  constructor
  · intro hle
    obtain ⟨v, hve, hv⟩ := exists_mem_edgeCoverPos_eq hne σ he
    exact ⟨v, hve, by omega⟩
  · rintro ⟨v, hve, hv⟩
    exact (edgeCoverPos_le_of_mem σ hve).trans hv

theorem lt_edgeCoverPos_iff {H : Hypergraph V} (hne : H.HasNonemptyEdges)
    (σ : VertexOrdering H) {e : Set V} (he : e ∈ E(H)) (k : ℕ) :
    k < edgeCoverPos H σ e ↔ ∀ v : ↥V(H), (v : V) ∈ e → k < (σ v).1 + 1 := by
  rw [← not_le, edgeCoverPos_le_iff hne σ he k]
  push Not
  rfl

/-- The set of hyperedges first covered at position `i` under vertex ordering `σ`. -/
def coveredAt (H : Hypergraph V) (σ : VertexOrdering H) (i : Fin H.order) : Set (Set V) :=
  { e ∈ E(H) | edgeCoverPos H σ e = i.1 + 1 }

theorem mem_coveredAt_iff {H : Hypergraph V} (hne : H.HasNonemptyEdges)
    (σ : VertexOrdering H) {i : Fin H.order} {e : Set V} :
    e ∈ coveredAt H σ i ↔
      e ∈ E(H) ∧ (σ.symm i : V) ∈ e ∧ ∀ j : Fin H.order, j < i → (σ.symm j : V) ∉ e := by
  simp only [coveredAt, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨he, hpos⟩
    exact ⟨he, (edgeCoverPos_eq_iff hne σ he i).mp hpos⟩
  · rintro ⟨he, h1, h2⟩
    exact ⟨he, (edgeCoverPos_eq_iff hne σ he i).mpr ⟨h1, h2⟩⟩

theorem coveredAt_subset_edgeSet (H : Hypergraph V) (σ : VertexOrdering H) (i : Fin H.order) :
    coveredAt H σ i ⊆ E(H) := fun _ he => he.1

theorem coveredAt_pairwiseDisjoint (H : Hypergraph V) (σ : VertexOrdering H) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin H.order)) (coveredAt H σ) := by
  intro i _ j _ hij
  rw [Function.onFun, Set.disjoint_left]
  intro e hei hej
  exact hij (Fin.ext (by have := hei.2; have := hej.2; omega))

/-- The effective coverage `r_σ(i)` of the `(i.1 + 1)`-th vertex in ordering `σ`. -/
noncomputable def effCov (H : Hypergraph V) (σ : VertexOrdering H) (i : Fin H.order) : ℕ :=
  (coveredAt H σ i).ncard

theorem effCov_eq_ncard_coveredAt (H : Hypergraph V) (σ : VertexOrdering H) (i : Fin H.order) :
    effCov H σ i = (coveredAt H σ i).ncard := by rfl

theorem edgeCoverPos_eq_of_mem_coveredAt {H : Hypergraph V} {σ : VertexOrdering H}
    {i : Fin H.order} {e : Set V} (he : e ∈ coveredAt H σ i) :
    edgeCoverPos H σ e = i.1 + 1 := by exact he.2

/-- The set of the first `k` vertices in ordering `σ`. -/
def prefixSet (H : Hypergraph V) (σ : VertexOrdering H) (k : ℕ) : Set V :=
  { v : V | ∃ j : Fin H.order, j.1 < k ∧ (σ.symm j : V) = v }

theorem mem_prefixSet_val_iff {H : Hypergraph V} {σ : VertexOrdering H} {k : ℕ} {v : V} :
    v ∈ prefixSet H σ k ↔ ∃ j : Fin H.order, j.1 < k ∧ (σ.symm j : V) = v := by rfl

theorem prefixSet_one (H : Hypergraph V) (σ : VertexOrdering H) (h0 : 0 < H.order) :
    prefixSet H σ 1 = {(σ.symm ⟨0, h0⟩ : V)} := by
  ext x
  simp only [mem_prefixSet_val_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj0 : j = ⟨0, h0⟩ := Fin.ext (by dsimp; omega)
    rw [hj0]
  · rintro rfl
    exact ⟨⟨0, h0⟩, Nat.zero_lt_one, rfl⟩

theorem prefixSet_subset_vertexSet (H : Hypergraph V) (σ : VertexOrdering H) (k : ℕ) :
    prefixSet H σ k ⊆ V(H) := by
  rintro v ⟨j, -, rfl⟩
  exact (σ.symm j).2

theorem mem_prefixSet_iff {H : Hypergraph V} {σ : VertexOrdering H} {k : ℕ} {v : ↥V(H)} :
    (v : V) ∈ prefixSet H σ k ↔ (σ v).1 < k := by
  constructor
  · rintro ⟨j, hj, hv⟩
    have : σ.symm j = v := Subtype.ext hv
    rw [← this, Equiv.apply_symm_apply]
    exact hj
  · intro hv
    exact ⟨σ v, hv, by simp⟩

theorem prefixSet_zero (H : Hypergraph V) (σ : VertexOrdering H) : prefixSet H σ 0 = ∅ := by
  ext v; simp [prefixSet]

theorem prefixSet_ncard (H : Hypergraph V) (σ : VertexOrdering H) {k : ℕ} (hk : k ≤ H.order) :
    (prefixSet H σ k).ncard = k := by
  let f : Fin k → V := fun j => (σ.symm ⟨j.1, lt_of_lt_of_le j.2 hk⟩ : V)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have h1 : σ.symm ⟨a.1, lt_of_lt_of_le a.2 hk⟩ = σ.symm ⟨b.1, lt_of_lt_of_le b.2 hk⟩ :=
      Subtype.ext hab
    have h2 := σ.symm.injective h1
    exact Fin.ext (by simpa using congrArg Fin.val h2)
  have hrange : Set.range f = prefixSet H σ k := by
    ext v
    simp only [Set.mem_range, prefixSet, Set.mem_ofPred_eq, f]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, j.2, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j.1, hj⟩, rfl⟩
  rw [← hrange, Set.ncard_range_of_injective hf_inj, Nat.card_fin]

theorem coveredAt_eq_incEdges_deletePrefix {H : Hypergraph V} (hne : H.HasNonemptyEdges)
    (σ : VertexOrdering H) (i : Fin H.order) :
    coveredAt H σ i = (deleteVertices H (prefixSet H σ i.1)).incEdges (σ.symm i) := by
  ext e
  rw [mem_coveredAt_iff hne σ, Hypergraph.mem_incEdges_iff, mem_deleteVertices_edgeSet_iff]
  constructor
  · rintro ⟨he, hmem, hmin⟩
    refine ⟨⟨he, ?_⟩, hmem⟩
    rw [Set.disjoint_left]
    rintro x hxe ⟨j, hj, rfl⟩
    exact hmin j hj hxe
  · rintro ⟨⟨he, hdisj⟩, hmem⟩
    refine ⟨he, hmem, fun j hj hje => ?_⟩
    exact Set.disjoint_left.mp hdisj hje ⟨j, hj, rfl⟩

theorem effCov_eq_degree_deletePrefix {H : Hypergraph V} (hne : H.HasNonemptyEdges)
    (σ : VertexOrdering H) (i : Fin H.order) :
    effCov H σ i = (deleteVertices H (prefixSet H σ i.1)).degree (σ.symm i) := by
  rw [effCov, Hypergraph.degree_def, coveredAt_eq_incEdges_deletePrefix hne σ i]

theorem effCov_zero_eq_degree {H : Hypergraph V} (hne : H.HasNonemptyEdges)
    (σ : VertexOrdering H) (h0 : 0 < H.order) :
    effCov H σ ⟨0, h0⟩ = H.degree (σ.symm ⟨0, h0⟩) := by
  rw [effCov_eq_degree_deletePrefix hne σ ⟨0, h0⟩, prefixSet_zero, deleteVertices_empty]

theorem effCov_le_degree {H : Hypergraph V} (hV : V(H).Finite) (hne : H.HasNonemptyEdges)
    (σ : VertexOrdering H) (i : Fin H.order) :
    effCov H σ i ≤ H.degree (σ.symm i) := by
  rw [effCov, Hypergraph.degree_def]
  refine Set.ncard_le_ncard ?_ (H.finite_incEdges hV _)
  intro e he
  rw [mem_coveredAt_iff hne σ] at he
  exact ⟨he.1, he.2.1⟩

/-- The total minimum-sum set cover cost of ordering `σ`: `∑ i, (i + 1) * r_σ(i)`. -/
noncomputable def sumCoverCost (H : Hypergraph V) (σ : VertexOrdering H) : ℕ :=
  ∑ i : Fin H.order, (i.1 + 1) * effCov H σ i

theorem sumCoverCost_eq_sum_effCov (H : Hypergraph V) (σ : VertexOrdering H) :
    sumCoverCost H σ = ∑ i : Fin H.order, (i.1 + 1) * effCov H σ i := by rfl

theorem sum_effCov_eq_size {H : Hypergraph V} (hV : V(H).Finite) (hne : H.HasNonemptyEdges)
    (σ : VertexOrdering H) :
    ∑ i : Fin H.order, effCov H σ i = H.size := by
  classical
  have hEfin := H.finite_edgeSet_of_finite_vertexSet hV
  have hcov_fin : ∀ i : Fin H.order, (coveredAt H σ i).Finite := fun i =>
    hEfin.subset (coveredAt_subset_edgeSet H σ i)
  have hpart : (Finset.univ : Finset (Fin H.order)).biUnion
      (fun i => (hcov_fin i).toFinset) = hEfin.toFinset := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨i, hi⟩; exact hi.1
    · intro he
      have hpos := edgeCoverPos_pos hne σ he
      have hle := edgeCoverPos_le_order hne σ he
      refine ⟨⟨edgeCoverPos H σ e - 1, by omega⟩, he, ?_⟩
      change edgeCoverPos H σ e = edgeCoverPos H σ e - 1 + 1
      omega
  rw [Hypergraph.size_def, Set.ncard_eq_toFinset_card E(H) hEfin, ← hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [effCov, Set.ncard_eq_toFinset_card _ (hcov_fin i)]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro e hei hej
    rw [Set.Finite.mem_toFinset] at hei hej
    exact Set.disjoint_left.mp (coveredAt_pairwiseDisjoint H σ (Set.mem_univ i)
      (Set.mem_univ j) hij) hei hej

theorem sumCoverCost_eq_sum_edgeCoverPos {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) (σ : VertexOrdering H) :
    sumCoverCost H σ = ∑ e ∈ (H.finite_edgeSet_of_finite_vertexSet hV).toFinset,
      edgeCoverPos H σ e := by
  classical
  have hEfin := H.finite_edgeSet_of_finite_vertexSet hV
  have hcov_fin : ∀ i : Fin H.order, (coveredAt H σ i).Finite := fun i =>
    hEfin.subset (coveredAt_subset_edgeSet H σ i)
  have hpart : (Finset.univ : Finset (Fin H.order)).biUnion
      (fun i => (hcov_fin i).toFinset) = hEfin.toFinset := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨i, hi⟩; exact hi.1
    · intro he
      have hpos := edgeCoverPos_pos hne σ he
      have hle := edgeCoverPos_le_order hne σ he
      refine ⟨⟨edgeCoverPos H σ e - 1, by omega⟩, he, ?_⟩
      change edgeCoverPos H σ e = edgeCoverPos H σ e - 1 + 1
      omega
  rw [← hpart, Finset.sum_biUnion]
  · rw [sumCoverCost]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hconst : ∑ e ∈ (hcov_fin i).toFinset, edgeCoverPos H σ e =
        ∑ _e ∈ (hcov_fin i).toFinset, (i.1 + 1) :=
      Finset.sum_congr rfl fun e he => ((Set.Finite.mem_toFinset _).mp he).2
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm, effCov,
      Set.ncard_eq_toFinset_card _ (hcov_fin i)]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro e hei hej
    rw [Set.Finite.mem_toFinset] at hei hej
    exact Set.disjoint_left.mp (coveredAt_pairwiseDisjoint H σ (Set.mem_univ i)
      (Set.mem_univ j) hij) hei hej

/-- The minimum sum set cover cost `φ(H)` of `H`. -/
noncomputable def minSumCost (H : Hypergraph V) : ℕ :=
  sInf (Set.range (sumCoverCost H))

/-- Predicate asserting that vertex ordering `σ` achieves the minimum sum set cover cost. -/
def IsMinSumSetCover (H : Hypergraph V) (σ : VertexOrdering H) : Prop :=
  ∀ σ' : VertexOrdering H, sumCoverCost H σ ≤ sumCoverCost H σ'

theorem isMinSumSetCover_iff_le {H : Hypergraph V} {σ : VertexOrdering H} :
    IsMinSumSetCover H σ ↔ ∀ σ' : VertexOrdering H, sumCoverCost H σ ≤ sumCoverCost H σ' := by
  rfl

theorem IsMinSumSetCover.le {H : Hypergraph V} {σ : VertexOrdering H}
    (hσ : IsMinSumSetCover H σ) (σ' : VertexOrdering H) :
    sumCoverCost H σ ≤ sumCoverCost H σ' := by exact hσ σ'

theorem minSumCost_le (H : Hypergraph V) (σ : VertexOrdering H) :
    minSumCost H ≤ sumCoverCost H σ :=
  Nat.sInf_le ⟨σ, rfl⟩

theorem isMinSumSetCover_iff_eq_minSumCost {H : Hypergraph V} {σ : VertexOrdering H} :
    IsMinSumSetCover H σ ↔ sumCoverCost H σ = minSumCost H := by
  constructor
  · intro h
    apply le_antisymm _ (minSumCost_le H σ)
    exact le_csInf ⟨sumCoverCost H σ, σ, rfl⟩ (by rintro _ ⟨σ', rfl⟩; exact h σ')
  · intro h σ'
    rw [h]
    exact minSumCost_le H σ'

theorem exists_isMinSumSetCover {H : Hypergraph V} (hV : V(H).Finite) :
    ∃ σ : VertexOrdering H, IsMinSumSetCover H σ := by
  obtain ⟨σ₀⟩ := nonempty_vertexOrdering hV
  have hneS : (Set.range (sumCoverCost H)).Nonempty := ⟨sumCoverCost H σ₀, σ₀, rfl⟩
  obtain ⟨σ, hσ⟩ := Nat.sInf_mem hneS
  exact ⟨σ, isMinSumSetCover_iff_eq_minSumCost.mpr hσ⟩

/-- The implied set-cover size `|S_σ| = max_{e ∈ E(H)} min_{v ∈ e} σ(v)` (0 if `E(H) = ∅`). -/
noncomputable def coverSize (H : Hypergraph V) (σ : VertexOrdering H) : ℕ :=
  sSup (edgeCoverPos H σ '' E(H))

theorem coverSize_eq_zero_of_empty {H : Hypergraph V} (σ : VertexOrdering H) (hE : E(H) = ∅) :
    coverSize H σ = 0 := by
  simp [coverSize, hE]

theorem edgeCoverPos_le_coverSize {H : Hypergraph V} (hV : V(H).Finite)
    (σ : VertexOrdering H) {e : Set V} (he : e ∈ E(H)) :
    edgeCoverPos H σ e ≤ coverSize H σ := by
  have hbdd : BddAbove (edgeCoverPos H σ '' E(H)) :=
    ((H.finite_edgeSet_of_finite_vertexSet hV).image _).bddAbove
  exact le_csSup hbdd (Set.mem_image_of_mem _ he)

theorem coverSize_le_order {H : Hypergraph V} (hne : H.HasNonemptyEdges)
    (σ : VertexOrdering H) : coverSize H σ ≤ H.order := by
  by_cases hE : E(H).Nonempty
  · refine csSup_le (hE.image _) ?_
    rintro _ ⟨e, he, rfl⟩
    exact edgeCoverPos_le_order hne σ he
  · rw [Set.not_nonempty_iff_eq_empty] at hE
    rw [coverSize_eq_zero_of_empty σ hE]
    exact Nat.zero_le _

theorem coverSize_le_of_forall {H : Hypergraph V} (σ : VertexOrdering H) {k : ℕ}
    (hk : ∀ e ∈ E(H), edgeCoverPos H σ e ≤ k) : coverSize H σ ≤ k := by
  by_cases hE : E(H).Nonempty
  · refine csSup_le (hE.image _) ?_
    rintro _ ⟨e, he, rfl⟩
    exact hk e he
  · rw [Set.not_nonempty_iff_eq_empty] at hE
    rw [coverSize_eq_zero_of_empty σ hE]
    exact Nat.zero_le _

theorem effCov_eq_zero_of_coverSize_le {H : Hypergraph V} (hV : V(H).Finite)
    (σ : VertexOrdering H) {i : Fin H.order} (hi : coverSize H σ ≤ i.1) :
    effCov H σ i = 0 := by
  rw [effCov, Set.ncard_eq_zero ((H.finite_edgeSet_of_finite_vertexSet hV).subset
    (coveredAt_subset_edgeSet H σ i))]
  ext e
  simp only [coveredAt, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro he hpos
  have := edgeCoverPos_le_coverSize hV σ he
  omega

theorem exists_edge_coverSize_eq {H : Hypergraph V} (hV : V(H).Finite) (hE : E(H).Nonempty)
    (σ : VertexOrdering H) :
    ∃ e ∈ E(H), edgeCoverPos H σ e = coverSize H σ := by
  have hfin : (edgeCoverPos H σ '' E(H)).Finite :=
    (H.finite_edgeSet_of_finite_vertexSet hV).image _
  exact Set.Nonempty.csSup_mem (hE.image _) hfin

theorem coverSize_pos_of_nonempty_edgeSet {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) (hE : E(H).Nonempty) (σ : VertexOrdering H) :
    0 < coverSize H σ := by
  obtain ⟨e, he, hpos⟩ := exists_edge_coverSize_eq hV hE σ
  have := edgeCoverPos_pos hne σ he
  omega

theorem effCov_pos_at_coverSize_sub_one {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) (hE : E(H).Nonempty) (σ : VertexOrdering H) :
    0 < effCov H σ ⟨coverSize H σ - 1,
      Nat.lt_of_lt_of_le (Nat.sub_lt (coverSize_pos_of_nonempty_edgeSet hV hne hE σ)
        Nat.zero_lt_one) (coverSize_le_order hne σ)⟩ := by
  obtain ⟨e, he, hpos⟩ := exists_edge_coverSize_eq hV hE σ
  have hcpos := coverSize_pos_of_nonempty_edgeSet hV hne hE σ
  have hfin := (H.finite_edgeSet_of_finite_vertexSet hV).subset
    (coveredAt_subset_edgeSet H σ ⟨coverSize H σ - 1, by
      have := coverSize_le_order hne σ; omega⟩)
  rw [effCov, Set.ncard_pos hfin]
  exact ⟨e, he, by dsimp; omega⟩

theorem isVertexCover_prefixSet_coverSize {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) (σ : VertexOrdering H) :
    H.IsVertexCover (prefixSet H σ (coverSize H σ)) := by
  intro e he
  obtain ⟨v, hve, hv⟩ := exists_mem_edgeCoverPos_eq hne σ he
  have hle := edgeCoverPos_le_coverSize hV σ he
  refine ⟨v, hve, ?_⟩
  rw [mem_prefixSet_iff]
  omega

theorem tau_le_coverSize {H : Hypergraph V} (hV : V(H).Finite) (hne : H.HasNonemptyEdges)
    (σ : VertexOrdering H) : tau H ≤ coverSize H σ := by
  have hcov := isVertexCover_prefixSet_coverSize hV hne σ
  have hfin := hV.subset (prefixSet_subset_vertexSet H σ (coverSize H σ))
  have hle := tau_le_ncard_of_isVertexCover hV hne hcov hfin
  rwa [prefixSet_ncard H σ (coverSize_le_order hne σ)] at hle

/-- The maximum implied cover size `\overrightarrow{τ}(H)` over all optimal MSSC orderings. -/
noncomputable def tauPlus (H : Hypergraph V) : ℕ :=
  sSup { k : ℕ | ∃ σ : VertexOrdering H, IsMinSumSetCover H σ ∧ coverSize H σ = k }

theorem tauPlus_bddAbove {H : Hypergraph V} (hne : H.HasNonemptyEdges) :
    BddAbove { k : ℕ | ∃ σ : VertexOrdering H, IsMinSumSetCover H σ ∧ coverSize H σ = k } := by
  refine ⟨H.order, ?_⟩
  rintro _ ⟨σ, -, rfl⟩
  exact coverSize_le_order hne σ

theorem coverSize_le_tauPlus {H : Hypergraph V} (hne : H.HasNonemptyEdges)
    {σ : VertexOrdering H} (hσ : IsMinSumSetCover H σ) :
    coverSize H σ ≤ tauPlus H :=
  le_csSup (tauPlus_bddAbove hne) ⟨σ, hσ, rfl⟩

theorem exists_isMinSumSetCover_coverSize_eq_tauPlus {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) :
    ∃ σ : VertexOrdering H, IsMinSumSetCover H σ ∧ coverSize H σ = tauPlus H := by
  obtain ⟨σ₀, hσ₀⟩ := exists_isMinSumSetCover hV
  have hneS : { k : ℕ | ∃ σ : VertexOrdering H,
      IsMinSumSetCover H σ ∧ coverSize H σ = k }.Nonempty :=
    ⟨coverSize H σ₀, σ₀, hσ₀, rfl⟩
  have hfin : { k : ℕ | ∃ σ : VertexOrdering H,
      IsMinSumSetCover H σ ∧ coverSize H σ = k }.Finite :=
    (Set.finite_Iic H.order).subset (fun _ ⟨σ, _, hk⟩ => hk ▸ coverSize_le_order hne σ)
  exact Set.Nonempty.csSup_mem hneS hfin

theorem tau_le_tauPlus {H : Hypergraph V} (hV : V(H).Finite) (hne : H.HasNonemptyEdges) :
    tau H ≤ tauPlus H := by
  obtain ⟨σ, -, hσ⟩ := exists_isMinSumSetCover_coverSize_eq_tauPlus hV hne
  exact hσ ▸ tau_le_coverSize hV hne σ

theorem tauPlus_le_order {H : Hypergraph V} (hV : V(H).Finite) (hne : H.HasNonemptyEdges) :
    tauPlus H ≤ H.order := by
  obtain ⟨σ, -, hσ⟩ := exists_isMinSumSetCover_coverSize_eq_tauPlus hV hne
  exact hσ ▸ coverSize_le_order hne σ

theorem tauPlus_eq_zero_of_empty {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) (hE : E(H) = ∅) : tauPlus H = 0 := by
  obtain ⟨σ, -, hσ⟩ := exists_isMinSumSetCover_coverSize_eq_tauPlus hV hne
  rw [← hσ, coverSize_eq_zero_of_empty σ hE]

end BasicDefs

section PrefixTail

variable {V : Type*}

/-- The order of `H - prefixSet H σ k` equals `H.order - k` when `k ≤ H.order`. -/
theorem deletePrefix_order {H : Hypergraph V} (hV : V(H).Finite)
    (σ : VertexOrdering H) {k : ℕ} (hk : k ≤ H.order) :
    (deleteVertices H (prefixSet H σ k)).order = H.order - k := by
  have hsub := prefixSet_subset_vertexSet H σ k
  rw [Hypergraph.order_def, deleteVertices_vertexSet, Set.ncard_sdiff hsub (hV.subset hsub),
    prefixSet_ncard H σ hk, Hypergraph.order_def]

/-- The tail ordering of `H - prefixSet H σ k` induced by an ordering `σ` of `H`. -/
noncomputable def tailOrdering {H : Hypergraph V} (hV : V(H).Finite)
    (σ : VertexOrdering H) {k : ℕ} (hk : k ≤ H.order) :
    VertexOrdering (deleteVertices H (prefixSet H σ k)) where
  toFun v :=
    ⟨(σ ⟨v.1, v.2.1⟩).1 - k, by
      have hord := deletePrefix_order hV σ hk
      have hge : k ≤ (σ ⟨v.1, v.2.1⟩).1 := by
        by_contra hlt
        push Not at hlt
        exact v.2.2 (mem_prefixSet_iff.mpr hlt)
      have hlt2 := (σ ⟨v.1, v.2.1⟩).2
      omega⟩
  invFun i :=
    ⟨(σ.symm ⟨k + i.1, by have hord := deletePrefix_order hV σ hk; have hi := i.2; omega⟩).1,
      (σ.symm ⟨k + i.1, by have hord := deletePrefix_order hV σ hk; have hi := i.2; omega⟩).2,
      by
        intro hmem
        have hlt := mem_prefixSet_iff.mp hmem
        simp only [Equiv.apply_symm_apply] at hlt
        omega⟩
  left_inv v := by
    apply Subtype.ext
    have hge : k ≤ (σ ⟨v.1, v.2.1⟩).1 := by
      by_contra hlt
      push Not at hlt
      exact v.2.2 (mem_prefixSet_iff.mpr hlt)
    have hfin : (⟨k + ((σ ⟨v.1, v.2.1⟩).1 - k), by
        have := (σ ⟨v.1, v.2.1⟩).2; omega⟩ : Fin H.order) = σ ⟨v.1, v.2.1⟩ :=
      Fin.ext (by dsimp; omega)
    simp only [hfin, Equiv.symm_apply_apply]
  right_inv i := by
    apply Fin.ext
    simp only [Subtype.coe_eta, Equiv.apply_symm_apply, Nat.add_sub_cancel_left]

/-- Concatenating the first `k` vertices of `σ` with an arbitrary ordering `τ` of
`H - prefixSet H σ k` yields an ordering of `H`. -/
noncomputable def concatTailOrdering {H : Hypergraph V} (hV : V(H).Finite)
    (σ : VertexOrdering H) {k : ℕ} (hk : k ≤ H.order)
    (τ : VertexOrdering (deleteVertices H (prefixSet H σ k))) :
    VertexOrdering H where
  toFun v :=
    if h : (σ v).1 < k then σ v
    else
      ⟨k + (τ ⟨v.1, v.2, fun hm => h (mem_prefixSet_iff.mp hm)⟩).1, by
        have hord := deletePrefix_order hV σ hk
        have ht := (τ ⟨v.1, v.2, fun hm => h (mem_prefixSet_iff.mp hm)⟩).2
        omega⟩
  invFun i :=
    if h : i.1 < k then σ.symm i
    else
      let w := τ.symm ⟨i.1 - k, by have hord := deletePrefix_order hV σ hk; have hi := i.2; omega⟩
      ⟨w.1, w.2.1⟩
  left_inv v := by
    by_cases h : (σ v).1 < k
    · simp only [h, ↓reduceDIte, Equiv.symm_apply_apply]
    · simp only [h, ↓reduceDIte]
      have hge : ¬ (k + (τ ⟨v.1, v.2, fun hm => h (mem_prefixSet_iff.mp hm)⟩).1 < k) := by omega
      simp only [hge, ↓reduceDIte]
      have hord := deletePrefix_order hV σ hk
      have hfin : (⟨k + (τ ⟨v.1, v.2, fun hm => h (mem_prefixSet_iff.mp hm)⟩).1 - k, by
          have := (τ ⟨v.1, v.2, fun hm => h (mem_prefixSet_iff.mp hm)⟩).2; omega⟩ :
          Fin (deleteVertices H (prefixSet H σ k)).order) =
          τ ⟨v.1, v.2, fun hm => h (mem_prefixSet_iff.mp hm)⟩ := Fin.ext (by dsimp; omega)
      simp only [hfin, Equiv.symm_apply_apply]
  right_inv i := by
    by_cases h : i.1 < k
    · simp only [h, ↓reduceDIte, Equiv.apply_symm_apply]
    · simp only [h, ↓reduceDIte]
      have hord := deletePrefix_order hV σ hk
      set j : Fin (deleteVertices H (prefixSet H σ k)).order := ⟨i.1 - k, by have := i.2; omega⟩
      have hw : ¬ (σ ⟨(τ.symm j).1, (τ.symm j).2.1⟩).1 < k := fun hlt =>
        (τ.symm j).2.2 (mem_prefixSet_iff.mpr hlt)
      change (if h' : (σ ⟨(τ.symm j).1, (τ.symm j).2.1⟩).1 < k then
        σ ⟨(τ.symm j).1, (τ.symm j).2.1⟩ else
        ⟨k + (τ ⟨(τ.symm j).1, (τ.symm j).2.1, fun hm => h' (mem_prefixSet_iff.mp hm)⟩).1, _⟩) = i
      rw [dite_eq_right (fun hlt => absurd hlt hw)]
      apply Fin.ext
      dsimp only
      have hτ : τ ⟨(τ.symm j).1, (τ.symm j).2.1, fun hm => hw (mem_prefixSet_iff.mp hm)⟩ = j := by
        exact τ.apply_symm_apply j
      rw [hτ]
      dsimp [j]
      omega

theorem concatTailOrdering_symm_lt {H : Hypergraph V} (hV : V(H).Finite)
    (σ : VertexOrdering H) {k : ℕ} (hk : k ≤ H.order)
    (τ : VertexOrdering (deleteVertices H (prefixSet H σ k)))
    {i : Fin H.order} (hi : i.1 < k) :
    ((concatTailOrdering hV σ hk τ).symm i : V) = (σ.symm i : V) := by
  simp [concatTailOrdering, hi]

theorem concatTailOrdering_symm_ge {H : Hypergraph V} (hV : V(H).Finite)
    (σ : VertexOrdering H) {k : ℕ} (hk : k ≤ H.order)
    (τ : VertexOrdering (deleteVertices H (prefixSet H σ k)))
    {i : Fin H.order} (hi : k ≤ i.1) :
    ((concatTailOrdering hV σ hk τ).symm i : V) =
      (τ.symm ⟨i.1 - k, by have := deletePrefix_order hV σ hk; have := i.2; omega⟩ : V) := by
  have hnot : ¬ i.1 < k := by omega
  simp [concatTailOrdering, hnot]

theorem tailOrdering_apply_val {H : Hypergraph V} (hV : V(H).Finite) (σ : VertexOrdering H)
    {k : ℕ} (hk : k ≤ H.order) (v : ↥V(deleteVertices H (prefixSet H σ k))) :
    (tailOrdering hV σ hk v).1 = (σ ⟨v.1, v.2.1⟩).1 - k := by
  rfl

theorem effCov_tailOrdering {H : Hypergraph V} (hV : V(H).Finite) (hne : H.HasNonemptyEdges)
    (σ : VertexOrdering H) {k : ℕ} (hk : k ≤ H.order)
    (j : Fin (deleteVertices H (prefixSet H σ k)).order) :
    effCov (deleteVertices H (prefixSet H σ k)) (tailOrdering hV σ hk) j =
      effCov H σ ⟨k + j.1, by have hord := deletePrefix_order hV σ hk; have hj := j.2; omega⟩ := by
  have hord := deletePrefix_order hV σ hk
  have hjlt : k + j.1 < H.order := by have hj := j.2; omega
  rw [effCov, effCov]
  congr 1
  ext e
  rw [mem_coveredAt_iff (deleteVertices_hasNonemptyEdges hne _) (tailOrdering hV σ hk),
    mem_coveredAt_iff hne σ, mem_deleteVertices_edgeSet_iff]
  constructor
  · rintro ⟨⟨he, hdisj⟩, hmem, hmin⟩
    refine ⟨he, hmem, fun m hm hme => ?_⟩
    by_cases hmk : m.1 < k
    · exact Set.disjoint_left.mp hdisj hme ⟨m, hmk, rfl⟩
    · have hm' : (⟨m.1 - k, by have := m.2; omega⟩ :
          Fin (deleteVertices H (prefixSet H σ k)).order) < j := by
        change m.1 - k < j.1
        have : m.1 < k + j.1 := hm
        omega
      have hsub := hmin ⟨m.1 - k, by have := m.2; omega⟩ hm'
      have hfin : (⟨k + (m.1 - k), by have := m.2; omega⟩ : Fin H.order) = m :=
        Fin.ext (by dsimp; omega)
      have hsymm : ((tailOrdering hV σ hk).symm ⟨m.1 - k, by have := m.2; omega⟩ : V) =
          (σ.symm m : V) := by
        change (σ.symm ⟨k + (m.1 - k), _⟩ : V) = (σ.symm m : V)
        rw [hfin]
      exact hsub (hsymm.symm ▸ hme)
  · rintro ⟨he, hmem, hmin⟩
    refine ⟨⟨he, ?_⟩, hmem, fun m hm hme => ?_⟩
    · rw [Set.disjoint_left]
      rintro x hxe ⟨m, hmk, rfl⟩
      exact hmin m (Nat.lt_of_lt_of_le hmk (Nat.le_add_right k j.1)) hxe
    · have hmlt : k + m.1 < k + j.1 := Nat.add_lt_add_left hm k
      exact hmin ⟨k + m.1, lt_trans hmlt hjlt⟩ hmlt hme

theorem effCov_concatTailOrdering_lt {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) (σ : VertexOrdering H) {k : ℕ} (hk : k ≤ H.order)
    (τ : VertexOrdering (deleteVertices H (prefixSet H σ k)))
    {i : Fin H.order} (hi : i.1 < k) :
    effCov H (concatTailOrdering hV σ hk τ) i = effCov H σ i := by
  rw [effCov, effCov]
  congr 1
  ext e
  rw [mem_coveredAt_iff hne (concatTailOrdering hV σ hk τ), mem_coveredAt_iff hne σ]
  have hsymm : ∀ j : Fin H.order, j.1 < k →
      ((concatTailOrdering hV σ hk τ).symm j : V) = (σ.symm j : V) := by
    intro j hj
    simp [concatTailOrdering, hj]
  rw [hsymm i hi]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  refine forall_congr' fun j => imp_congr_right fun hj => ?_
  rw [hsymm j (lt_trans hj hi)]

theorem effCov_concatTailOrdering_ge {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) (σ : VertexOrdering H) {k : ℕ} (hk : k ≤ H.order)
    (τ : VertexOrdering (deleteVertices H (prefixSet H σ k)))
    (j : Fin (deleteVertices H (prefixSet H σ k)).order) :
    effCov H (concatTailOrdering hV σ hk τ)
      ⟨k + j.1, by have hord := deletePrefix_order hV σ hk; have hj := j.2; omega⟩ =
      effCov (deleteVertices H (prefixSet H σ k)) τ j := by
  have hord := deletePrefix_order hV σ hk
  have hjlt : k + j.1 < H.order := by have hj := j.2; omega
  rw [effCov, effCov]
  congr 1
  ext e
  rw [mem_coveredAt_iff hne (concatTailOrdering hV σ hk τ),
    mem_coveredAt_iff (deleteVertices_hasNonemptyEdges hne _) τ,
    mem_deleteVertices_edgeSet_iff]
  have hsymm_ge : ((concatTailOrdering hV σ hk τ).symm ⟨k + j.1, hjlt⟩ : V) = (τ.symm j : V) := by
    have hnot : ¬ (k + j.1 < k) := by omega
    simp only [concatTailOrdering, Equiv.coe_fn_symm_mk, hnot, ↓reduceDIte]
    have hfin : (⟨k + j.1 - k, by omega⟩ :
        Fin (deleteVertices H (prefixSet H σ k)).order) = j := Fin.ext (by dsimp; omega)
    rw [hfin]
  rw [hsymm_ge]
  constructor
  · rintro ⟨he, hmem, hmin⟩
    refine ⟨⟨he, ?_⟩, hmem, fun m hm hme => ?_⟩
    · rw [Set.disjoint_left]
      rintro x hxe ⟨m, hmk, rfl⟩
      have hm_lt : m < ⟨k + j.1, hjlt⟩ := Nat.lt_of_lt_of_le hmk (Nat.le_add_right k j.1)
      have := hmin m hm_lt
      simp only [concatTailOrdering, Equiv.coe_fn_symm_mk, hmk, ↓reduceDIte] at this
      exact this hxe
    · have hmlt : k + m.1 < k + j.1 := Nat.add_lt_add_left hm k
      have hnot : ¬ (k + m.1 < k) := by omega
      have := hmin ⟨k + m.1, lt_trans hmlt hjlt⟩ hmlt
      simp only [concatTailOrdering, Equiv.coe_fn_symm_mk, hnot, ↓reduceDIte] at this
      have hfin : (⟨k + m.1 - k, by omega⟩ :
          Fin (deleteVertices H (prefixSet H σ k)).order) = m := Fin.ext (by dsimp; omega)
      rw [hfin] at this
      exact this hme
  · rintro ⟨⟨he, hdisj⟩, hmem, hmin⟩
    refine ⟨he, hmem, fun m hm hme => ?_⟩
    by_cases hmk : m.1 < k
    · simp only [concatTailOrdering, Equiv.coe_fn_symm_mk, hmk, ↓reduceDIte] at hme
      exact Set.disjoint_left.mp hdisj hme ⟨m, hmk, rfl⟩
    · simp only [concatTailOrdering, Equiv.coe_fn_symm_mk, hmk, ↓reduceDIte] at hme
      have hm_sub : (⟨m.1 - k, by have := m.2; omega⟩ :
          Fin (deleteVertices H (prefixSet H σ k)).order) < j := by
        change m.1 - k < j.1
        have : m.1 < k + j.1 := hm
        omega
      exact hmin ⟨m.1 - k, by have := m.2; omega⟩ hm_sub hme

/-- Splitting the total sum cover cost of `concatTailOrdering` into prefix cost, shift cost,
and tail cost. -/
theorem sumCoverCost_concatTailOrdering {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) (σ : VertexOrdering H) {k : ℕ} (hk : k ≤ H.order)
    (τ : VertexOrdering (deleteVertices H (prefixSet H σ k))) :
    sumCoverCost H (concatTailOrdering hV σ hk τ) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin H.order => i.1 < k), (i.1 + 1) * effCov H σ i) +
      k * (deleteVertices H (prefixSet H σ k)).size +
      sumCoverCost (deleteVertices H (prefixSet H σ k)) τ := by
  classical
  have hord := deletePrefix_order hV σ hk
  rw [sumCoverCost, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin H.order => i.1 < k)]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin H.order => i.1 < k),
      (i.1 + 1) * effCov H (concatTailOrdering hV σ hk τ) i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin H.order => i.1 < k), (i.1 + 1) * effCov H σ i :=
    Finset.sum_congr rfl fun i hi => by
      rw [effCov_concatTailOrdering_lt hV hne σ hk τ (Finset.mem_filter.mp hi).2]
  have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin H.order => ¬ i.1 < k),
      (i.1 + 1) * effCov H (concatTailOrdering hV σ hk τ) i =
      ∑ j : Fin (deleteVertices H (prefixSet H σ k)).order,
        (k + j.1 + 1) * effCov (deleteVertices H (prefixSet H σ k)) τ j := by
    refine Finset.sum_bij (fun i hi => ⟨i.1 - k, by
        have := (Finset.mem_filter.mp hi).2; have := i.2; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have := congrArg Fin.val hab
      dsimp at this
      exact Fin.ext (by omega)
    · intro j _
      have hjlt : k + j.1 < H.order := by have := j.2; omega
      refine ⟨⟨k + j.1, hjlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      apply Fin.ext; dsimp; omega
    · intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      set j : Fin (deleteVertices H (prefixSet H σ k)).order := ⟨i.1 - k, by have := i.2; omega⟩
      have heq : (⟨k + j.1, by have := j.2; omega⟩ : Fin H.order) = i :=
        Fin.ext (by dsimp [j]; omega)
      have hcov := effCov_concatTailOrdering_ge hV hne σ hk τ j
      rw [heq] at hcov
      rw [hcov]
      have hval : i.1 + 1 = k + j.1 + 1 := by dsimp [j]; omega
      rw [hval]
  rw [h1, h2]
  have hsplit : ∑ j : Fin (deleteVertices H (prefixSet H σ k)).order,
      (k + j.1 + 1) * effCov (deleteVertices H (prefixSet H σ k)) τ j =
      k * (∑ j : Fin (deleteVertices H (prefixSet H σ k)).order,
        effCov (deleteVertices H (prefixSet H σ k)) τ j) +
      ∑ j : Fin (deleteVertices H (prefixSet H σ k)).order,
        (j.1 + 1) * effCov (deleteVertices H (prefixSet H σ k)) τ j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsplit, sum_effCov_eq_size (deleteVertices_finite_vertexSet hV _)
    (deleteVertices_hasNonemptyEdges hne _) τ, ← sumCoverCost, add_assoc]

/-- Splitting the total sum cover cost of `σ` at position `k` into prefix, shift, and tail costs. -/
theorem sumCoverCost_split {H : Hypergraph V} (hV : V(H).Finite) (hne : H.HasNonemptyEdges)
    (σ : VertexOrdering H) {k : ℕ} (hk : k ≤ H.order) :
    sumCoverCost H σ =
      (∑ i ∈ Finset.univ.filter (fun i : Fin H.order => i.1 < k), (i.1 + 1) * effCov H σ i) +
      k * (deleteVertices H (prefixSet H σ k)).size +
      sumCoverCost (deleteVertices H (prefixSet H σ k)) (tailOrdering hV σ hk) := by
  have hconcat : concatTailOrdering hV σ hk (tailOrdering hV σ hk) = σ := by
    ext v
    by_cases h : (σ v).1 < k
    · simp [concatTailOrdering, h]
    · simp only [concatTailOrdering, Equiv.coe_fn_mk, h, ↓reduceDIte, tailOrdering, Subtype.coe_eta]
      omega
  have := sumCoverCost_concatTailOrdering hV hne σ hk (tailOrdering hV σ hk)
  rwa [hconcat] at this

theorem coverSize_concatTailOrdering {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) (σ : VertexOrdering H) {k : ℕ} (hk : k ≤ H.order)
    (τ : VertexOrdering (deleteVertices H (prefixSet H σ k)))
    (hE' : E(deleteVertices H (prefixSet H σ k)).Nonempty) :
    coverSize H (concatTailOrdering hV σ hk τ) =
      k + coverSize (deleteVertices H (prefixSet H σ k)) τ := by
  have hord := deletePrefix_order hV σ hk
  have hV' := deleteVertices_finite_vertexSet hV (prefixSet H σ k)
  have hne' := deleteVertices_hasNonemptyEdges hne (prefixSet H σ k)
  have hpos_eq : ∀ e ∈ E(deleteVertices H (prefixSet H σ k)),
      edgeCoverPos H (concatTailOrdering hV σ hk τ) e =
        k + edgeCoverPos (deleteVertices H (prefixSet H σ k)) τ e := by
    intro e he
    have heH : e ∈ E(H) := (mem_deleteVertices_edgeSet_iff.mp he).1
    have hdisj : Disjoint e (prefixSet H σ k) := (mem_deleteVertices_edgeSet_iff.mp he).2
    have hpos' := edgeCoverPos_pos hne' τ he
    have hle' := edgeCoverPos_le_order hne' τ he
    set j : Fin (deleteVertices H (prefixSet H σ k)).order :=
      ⟨edgeCoverPos (deleteVertices H (prefixSet H σ k)) τ e - 1, by omega⟩
    have hj_eq : edgeCoverPos (deleteVertices H (prefixSet H σ k)) τ e = j.1 + 1 := by
      dsimp [j]; omega
    have hmem' : e ∈ coveredAt (deleteVertices H (prefixSet H σ k)) τ j := ⟨he, hj_eq⟩
    have hjlt : k + j.1 < H.order := by have := j.2; omega
    have he_mem : e ∈ coveredAt H (concatTailOrdering hV σ hk τ) ⟨k + j.1, hjlt⟩ := by
      rw [mem_coveredAt_iff hne (concatTailOrdering hV σ hk τ)]
      rw [mem_coveredAt_iff hne' τ] at hmem'
      have hsymm_ge : ((concatTailOrdering hV σ hk τ).symm ⟨k + j.1, hjlt⟩ : V) =
          (τ.symm j : V) := by
        have hnot : ¬ (k + j.1 < k) := by omega
        simp only [concatTailOrdering, Equiv.coe_fn_symm_mk, hnot, ↓reduceDIte]
        have hfin : (⟨k + j.1 - k, by omega⟩ :
            Fin (deleteVertices H (prefixSet H σ k)).order) = j := Fin.ext (by dsimp; omega)
        rw [hfin]
      rw [hsymm_ge]
      refine ⟨heH, hmem'.2.1, fun m hm hme => ?_⟩
      by_cases hmk : m.1 < k
      · simp only [concatTailOrdering, Equiv.coe_fn_symm_mk, hmk, ↓reduceDIte] at hme
        exact Set.disjoint_left.mp hdisj hme ⟨m, hmk, rfl⟩
      · simp only [concatTailOrdering, Equiv.coe_fn_symm_mk, hmk, ↓reduceDIte] at hme
        have hm_sub : (⟨m.1 - k, by have := m.2; omega⟩ :
            Fin (deleteVertices H (prefixSet H σ k)).order) < j := by
          change m.1 - k < j.1
          have : m.1 < k + j.1 := hm
          omega
        exact hmem'.2.2 ⟨m.1 - k, by have := m.2; omega⟩ hm_sub hme
    have hval := he_mem.2
    dsimp [j] at hval
    omega
  apply le_antisymm
  · refine coverSize_le_of_forall (concatTailOrdering hV σ hk τ) fun e he => ?_
    by_cases hdisj : Disjoint e (prefixSet H σ k)
    · have he' : e ∈ E(deleteVertices H (prefixSet H σ k)) :=
        mem_deleteVertices_edgeSet_iff.mpr ⟨he, hdisj⟩
      rw [hpos_eq e he']
      exact Nat.add_le_add_left (edgeCoverPos_le_coverSize hV' τ he') k
    · rw [Set.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨x, hxe, j, hj, rfl⟩
      have hle : edgeCoverPos H (concatTailOrdering hV σ hk τ) e ≤
          (concatTailOrdering hV σ hk τ (σ.symm j)).1 + 1 :=
        edgeCoverPos_le_of_mem (concatTailOrdering hV σ hk τ) hxe
      have hσ' : (concatTailOrdering hV σ hk τ (σ.symm j)).1 = j.1 := by
        simp [concatTailOrdering, hj]
      omega
  · obtain ⟨e, he', heq⟩ := exists_edge_coverSize_eq hV' hE' τ
    rw [← heq, ← hpos_eq e he']
    exact edgeCoverPos_le_coverSize hV (concatTailOrdering hV σ hk τ)
      (mem_deleteVertices_edgeSet_iff.mp he').1

theorem coverSize_tailOrdering {H : Hypergraph V} (hV : V(H).Finite) (hne : H.HasNonemptyEdges)
    (σ : VertexOrdering H) {k : ℕ} (hk : k ≤ H.order)
    (hE' : E(deleteVertices H (prefixSet H σ k)).Nonempty) :
    coverSize H σ = k + coverSize (deleteVertices H (prefixSet H σ k)) (tailOrdering hV σ hk) := by
  have hconcat : concatTailOrdering hV σ hk (tailOrdering hV σ hk) = σ := by
    ext v
    by_cases h : (σ v).1 < k
    · simp [concatTailOrdering, h]
    · simp only [concatTailOrdering, Equiv.coe_fn_mk, h, ↓reduceDIte, tailOrdering, Subtype.coe_eta]
      omega
  have := coverSize_concatTailOrdering hV hne σ hk (tailOrdering hV σ hk) hE'
  rwa [hconcat] at this

end PrefixTail

section IsoAndGraphBridge

variable {V W : Type*}

/-- An isomorphism between two hypergraphs, given by a bijection between their vertex sets
preserving hyperedges. -/
structure HypergraphIso (H₁ : Hypergraph V) (H₂ : Hypergraph W) where
  /-- The bijection between vertex sets. -/
  toEquiv : ↥V(H₁) ≃ ↥V(H₂)
  /-- Forward edge preservation. -/
  map_edge : ∀ e ∈ E(H₁),
    (Subtype.val '' (toEquiv '' ((Subtype.val : ↥V(H₁) → V) ⁻¹' e))) ∈ E(H₂)
  /-- Backward edge preservation. -/
  inv_edge : ∀ e ∈ E(H₂),
    (Subtype.val '' (toEquiv.symm '' ((Subtype.val : ↥V(H₂) → W) ⁻¹' e))) ∈ E(H₁)

namespace HypergraphIso

/-- The inverse of a hypergraph isomorphism. -/
def symm {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : HypergraphIso H₁ H₂) :
    HypergraphIso H₂ H₁ where
  toEquiv := φ.toEquiv.symm
  map_edge := φ.inv_edge
  inv_edge := by
    intro e he
    simpa using φ.map_edge e he

/-- Forward action of a hypergraph isomorphism on vertex subsets of `H₁`. -/
def mapSet {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : HypergraphIso H₁ H₂) (s : Set V) : Set W :=
  Subtype.val '' (φ.toEquiv '' ((Subtype.val : ↥V(H₁) → V) ⁻¹' s))

theorem mem_mapSet_iff {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : HypergraphIso H₁ H₂)
    {s : Set V} {w : ↥V(H₂)} :
    (w : W) ∈ φ.mapSet s ↔ ((φ.toEquiv.symm w : ↥V(H₁)) : V) ∈ s := by
  simp only [mapSet, Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨y, ⟨x, hxs, rfl⟩, hyw⟩
    have hyw' : φ.toEquiv x = w := Subtype.ext hyw
    rw [← hyw', Equiv.symm_apply_apply]
    exact hxs
  · intro h
    exact ⟨w, ⟨φ.toEquiv.symm w, h, Equiv.apply_symm_apply _ _⟩, rfl⟩

theorem symm_mapSet_mapSet {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : HypergraphIso H₁ H₂)
    {s : Set V} (hs : s ⊆ V(H₁)) : φ.symm.mapSet (φ.mapSet s) = s := by
  ext v
  constructor
  · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
    exact (φ.mem_mapSet_iff (w := y)).mp hy
  · intro hv
    refine ⟨⟨v, hs hv⟩, ⟨φ.toEquiv ⟨v, hs hv⟩, ?_, Equiv.symm_apply_apply _ _⟩, rfl⟩
    change ((φ.toEquiv ⟨v, hs hv⟩ : ↥V(H₂)) : W) ∈ φ.mapSet s
    rw [φ.mem_mapSet_iff, Equiv.symm_apply_apply]
    exact hv

theorem mapSet_subset_vertexSet {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : HypergraphIso H₁ H₂)
    (s : Set V) : φ.mapSet s ⊆ V(H₂) := by
  rintro _ ⟨y, -, rfl⟩
  exact y.2

theorem order_eq {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : HypergraphIso H₁ H₂) :
    H₁.order = H₂.order := by
  rw [Hypergraph.order_def, Hypergraph.order_def, Set.ncard_def, Set.ncard_def]
  exact congrArg ENat.toNat (ENat.card_congr φ.toEquiv)

/-- Transport a vertex ordering along a hypergraph isomorphism. -/
noncomputable def mapOrdering {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : HypergraphIso H₁ H₂)
    (σ : VertexOrdering H₁) : VertexOrdering H₂ :=
  (φ.toEquiv.symm.trans σ).trans (finCongr φ.order_eq)

theorem mapOrdering_apply_val {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : HypergraphIso H₁ H₂)
    (σ : VertexOrdering H₁) (w : ↥V(H₂)) :
    (φ.mapOrdering σ w).1 = (σ (φ.toEquiv.symm w)).1 := by
  rfl

/-- The canonical hypergraph isomorphism induced by an equality of hypergraphs. -/
def ofEq {H₁ H₂ : Hypergraph V} (h : H₁ = H₂) : HypergraphIso H₁ H₂ := by
  subst h
  have hmem : ∀ e ∈ E(H₁),
      Subtype.val '' ((Equiv.refl ↥V(H₁)) '' ((Subtype.val : ↥V(H₁) → V) ⁻¹' e)) = e := by
    intro e he
    ext x
    simp only [Equiv.refl_apply, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, H₁.subset_vertexSet_of_mem_edgeSet he hx⟩,
        ⟨⟨x, H₁.subset_vertexSet_of_mem_edgeSet he hx⟩, hx, rfl⟩, rfl⟩
  exact
    { toEquiv := Equiv.refl _
      map_edge := fun e he => by rwa [hmem e he]
      inv_edge := fun e he => by rw [Equiv.refl_symm, hmem e he]; exact he }

theorem ofEq_toEquiv_symm_val {H₁ H₂ : Hypergraph V} (h : H₁ = H₂) (w : ↥V(H₂)) :
    ((ofEq h).toEquiv.symm w : V) = w.1 := by
  subst h; rfl

theorem edgeCoverPos_mapSet {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : HypergraphIso H₁ H₂)
    (σ : VertexOrdering H₁) {e : Set V} :
    edgeCoverPos H₂ (φ.mapOrdering σ) (φ.mapSet e) = edgeCoverPos H₁ σ e := by
  simp only [edgeCoverPos]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, mapOrdering, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  constructor
  · rintro ⟨w, hw, hk⟩
    exact ⟨φ.toEquiv.symm w, (φ.mem_mapSet_iff (w := w)).mp hw, hk⟩
  · rintro ⟨v, hv, hk⟩
    refine ⟨φ.toEquiv v, ?_, by simpa using hk⟩
    rw [φ.mem_mapSet_iff, Equiv.symm_apply_apply]
    exact hv

theorem effCov_mapOrdering {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : HypergraphIso H₁ H₂)
    (σ : VertexOrdering H₁) (i : Fin H₁.order) :
    effCov H₂ (φ.mapOrdering σ) (finCongr φ.order_eq i) = effCov H₁ σ i := by
  rw [effCov, effCov]
  have hbij : Set.BijOn φ.mapSet (coveredAt H₁ σ i)
      (coveredAt H₂ (φ.mapOrdering σ) (finCongr φ.order_eq i)) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro e ⟨he, hpos⟩
      refine ⟨φ.map_edge e he, ?_⟩
      rw [φ.edgeCoverPos_mapSet σ, hpos]
      rfl
    · intro e₁ he₁ e₂ he₂ heq
      have h1 := φ.symm_mapSet_mapSet (H₁.subset_vertexSet_of_mem_edgeSet he₁.1)
      have h2 := φ.symm_mapSet_mapSet (H₁.subset_vertexSet_of_mem_edgeSet he₂.1)
      rw [← h1, ← h2, heq]
    · rintro e' ⟨he', hpos'⟩
      refine ⟨φ.symm.mapSet e', ⟨φ.inv_edge e' he', ?_⟩, ?_⟩
      · have hback := φ.symm.symm_mapSet_mapSet (H₂.subset_vertexSet_of_mem_edgeSet he')
        have heq_pos := φ.edgeCoverPos_mapSet σ (e := φ.symm.mapSet e')
        have hmap_back : φ.mapSet (φ.symm.mapSet e') = e' := by
          simpa [HypergraphIso.symm, mapSet] using hback
        rw [hmap_back] at heq_pos
        rw [← heq_pos, hpos']
        rfl
      · simpa [HypergraphIso.symm, mapSet] using
          φ.symm.symm_mapSet_mapSet (H₂.subset_vertexSet_of_mem_edgeSet he')
  exact (Set.ncard_congr (fun e _ => φ.mapSet e) (fun _ he => hbij.mapsTo he)
    (fun _ _ h1 h2 heq => hbij.injOn h1 h2 heq)
    (fun _ he' => by
      obtain ⟨e, he, rfl⟩ := hbij.surjOn he'
      exact ⟨e, he, rfl⟩)).symm

theorem sumCoverCost_mapOrdering {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : HypergraphIso H₁ H₂)
    (σ : VertexOrdering H₁) :
    sumCoverCost H₂ (φ.mapOrdering σ) = sumCoverCost H₁ σ := by
  rw [sumCoverCost, sumCoverCost]
  refine Fintype.sum_equiv (finCongr φ.order_eq).symm _ _ fun j => ?_
  have hj : finCongr φ.order_eq ((finCongr φ.order_eq).symm j) = j := Equiv.apply_symm_apply _ _
  have hcov := φ.effCov_mapOrdering σ ((finCongr φ.order_eq).symm j)
  rw [hj] at hcov
  rw [hcov]
  rfl

theorem coverSize_mapOrdering {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : HypergraphIso H₁ H₂)
    (σ : VertexOrdering H₁) :
    coverSize H₂ (φ.mapOrdering σ) = coverSize H₁ σ := by
  rw [coverSize, coverSize]
  congr 1
  ext k
  simp only [Set.mem_image]
  constructor
  · rintro ⟨e', he', rfl⟩
    refine ⟨φ.symm.mapSet e', φ.inv_edge e' he', ?_⟩
    have hback : φ.mapSet (φ.symm.mapSet e') = e' := by
      simpa [HypergraphIso.symm, mapSet] using
        φ.symm.symm_mapSet_mapSet (H₂.subset_vertexSet_of_mem_edgeSet he')
    rw [← φ.edgeCoverPos_mapSet σ, hback]
  · rintro ⟨e, he, rfl⟩
    exact ⟨φ.mapSet e, φ.map_edge e he, φ.edgeCoverPos_mapSet σ⟩

theorem minSumCost_eq {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : HypergraphIso H₁ H₂) :
    minSumCost H₁ = minSumCost H₂ := by
  rw [minSumCost, minSumCost]
  congr 1
  ext k
  simp only [Set.mem_range]
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨φ.mapOrdering σ, φ.sumCoverCost_mapOrdering σ⟩
  · rintro ⟨τ, rfl⟩
    exact ⟨φ.symm.mapOrdering τ, φ.symm.sumCoverCost_mapOrdering τ⟩

theorem isMinSumSetCover_mapOrdering_iff {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : HypergraphIso H₁ H₂) {σ : VertexOrdering H₁} :
    IsMinSumSetCover H₂ (φ.mapOrdering σ) ↔ IsMinSumSetCover H₁ σ := by
  rw [isMinSumSetCover_iff_eq_minSumCost, isMinSumSetCover_iff_eq_minSumCost,
    φ.sumCoverCost_mapOrdering σ, φ.minSumCost_eq]

theorem tauPlus_eq {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : HypergraphIso H₁ H₂) :
    tauPlus H₁ = tauPlus H₂ := by
  rw [tauPlus, tauPlus]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨φ.mapOrdering σ, φ.isMinSumSetCover_mapOrdering_iff.mpr hσ,
      φ.coverSize_mapOrdering σ⟩
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨φ.symm.mapOrdering τ, φ.symm.isMinSumSetCover_mapOrdering_iff.mpr hτ,
      φ.symm.coverSize_mapOrdering τ⟩

private theorem vertexCoverNum_le_of_iso {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    (φ : HypergraphIso H₁ H₂) : H₂.vertexCoverNum ≤ H₁.vertexCoverNum := by
  rw [Hypergraph.vertexCoverNum_def, Hypergraph.vertexCoverNum_def]
  apply le_sInf
  rintro _ ⟨T, hT, rfl⟩
  refine le_trans (sInf_le ⟨φ.mapSet T, ?_, rfl⟩) ?_
  · intro e' he'
    obtain ⟨x, hxe, hxT⟩ := hT (φ.symm.mapSet e') (φ.inv_edge e' he')
    have hxV : x ∈ V(H₁) := H₁.mem_vertexSet_of_mem_edgeSet (φ.inv_edge e' he') hxe
    refine ⟨(φ.toEquiv ⟨x, hxV⟩ : W), ?_, ?_⟩
    · have := (φ.symm.mem_mapSet_iff (w := ⟨x, hxV⟩)).mp hxe
      simpa [HypergraphIso.symm] using this
    · rw [φ.mem_mapSet_iff, Equiv.symm_apply_apply]
      exact hxT
  · have hsub : φ.mapSet T =
        (fun v : ↥V(H₁) => (φ.toEquiv v : W)) '' ((Subtype.val : ↥V(H₁) → V) ⁻¹' T) := by
      ext w
      simp only [mapSet, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨y, ⟨x, hxT, rfl⟩, rfl⟩
        exact ⟨x, hxT, rfl⟩
      · rintro ⟨x, hxT, rfl⟩
        exact ⟨φ.toEquiv x, ⟨x, hxT, rfl⟩, rfl⟩
    rw [hsub]
    calc ((fun v : ↥V(H₁) => (φ.toEquiv v : W)) ''
            ((Subtype.val : ↥V(H₁) → V) ⁻¹' T)).encard
        ≤ ((Subtype.val : ↥V(H₁) → V) ⁻¹' T).encard := Set.encard_image_le _ _
      _ = (Subtype.val '' ((Subtype.val : ↥V(H₁) → V) ⁻¹' T)).encard :=
          (Subtype.val_injective.encard_image _).symm
      _ ≤ T.encard := Set.encard_le_encard (Set.image_preimage_subset _ _)

theorem vertexCoverNum_eq {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : HypergraphIso H₁ H₂) :
    H₁.vertexCoverNum = H₂.vertexCoverNum :=
  le_antisymm (vertexCoverNum_le_of_iso φ.symm) (vertexCoverNum_le_of_iso φ)

theorem tau_eq {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : HypergraphIso H₁ H₂) :
    tau H₁ = tau H₂ := by
  rw [tau, tau, φ.vertexCoverNum_eq]

theorem size_eq {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : HypergraphIso H₁ H₂) :
    H₁.size = H₂.size := by
  rw [Hypergraph.size_def, Hypergraph.size_def]
  exact Set.ncard_congr (fun e _ => φ.mapSet e) (fun _ he => φ.map_edge _ he)
    (fun e₁ e₂ h1 h2 heq => by
      have h1' := φ.symm_mapSet_mapSet (H₁.subset_vertexSet_of_mem_edgeSet h1)
      have h2' := φ.symm_mapSet_mapSet (H₁.subset_vertexSet_of_mem_edgeSet h2)
      rw [← h1', ← h2', heq])
    (fun e' he' => ⟨φ.symm.mapSet e', φ.inv_edge e' he', by
      simpa [HypergraphIso.symm, mapSet] using
        φ.symm.symm_mapSet_mapSet (H₂.subset_vertexSet_of_mem_edgeSet he')⟩)

end HypergraphIso

/-- Convert a simple-graph isomorphism into a hypergraph isomorphism between `toHypergraph`s. -/
def simpleGraphIsoToHypergraphIso {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (f : G₁ ≃g G₂) :
    HypergraphIso G₁.toHypergraph G₂.toHypergraph where
  toEquiv := (Equiv.Set.univ V).trans (f.toEquiv.trans (Equiv.Set.univ W).symm)
  map_edge := by
    rintro _ ⟨u, v, huv, rfl⟩
    refine ⟨f u, f v, f.map_rel_iff.mpr huv, ?_⟩
    ext w
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨x, hx | hx, rfl⟩, rfl⟩
      · left; exact congrArg f hx
      · right; exact congrArg f hx
    · rintro (rfl | rfl)
      · exact ⟨⟨f u, trivial⟩, ⟨⟨u, trivial⟩, Or.inl rfl, rfl⟩, rfl⟩
      · exact ⟨⟨f v, trivial⟩, ⟨⟨v, trivial⟩, Or.inr rfl, rfl⟩, rfl⟩
  inv_edge := by
    rintro _ ⟨u, v, huv, rfl⟩
    refine ⟨f.symm u, f.symm v, f.symm.map_rel_iff.mpr huv, ?_⟩
    ext w
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨x, hx | hx, rfl⟩, rfl⟩
      · left; exact congrArg f.symm hx
      · right; exact congrArg f.symm hx
    · rintro (rfl | rfl)
      · exact ⟨⟨f.symm u, trivial⟩, ⟨⟨u, trivial⟩, Or.inl rfl, rfl⟩, rfl⟩
      · exact ⟨⟨f.symm v, trivial⟩, ⟨⟨v, trivial⟩, Or.inr rfl, rfl⟩, rfl⟩

/-- Deleting vertex set `S` from `G.toHypergraph` is isomorphic to `(G.induce Sᶜ).toHypergraph`. -/
def deleteVerticesToHypergraphIso (G : SimpleGraph V) (S : Set V) :
    HypergraphIso (deleteVertices G.toHypergraph S) (G.induce Sᶜ).toHypergraph where
  toEquiv :=
    { toFun := fun v => ⟨⟨v.1, v.2.2⟩, trivial⟩
      invFun := fun w => ⟨w.1.1, trivial, w.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  map_edge := by
    rintro e he
    rw [mem_deleteVertices_edgeSet_iff] at he
    rcases he with ⟨⟨u, v, huv, rfl⟩, hdisj⟩
    have hu : u ∈ Sᶜ := Set.disjoint_left.mp hdisj (Set.mem_insert u {v})
    have hv : v ∈ Sᶜ := Set.disjoint_left.mp hdisj (Set.mem_insert_of_mem u rfl)
    refine ⟨⟨u, hu⟩, ⟨v, hv⟩, huv, ?_⟩
    ext w
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff,
      Equiv.coe_fn_mk]
    constructor
    · rintro ⟨_, ⟨x, hx | hx, rfl⟩, rfl⟩
      · left; exact Subtype.ext hx
      · right; exact Subtype.ext hx
    · rintro (rfl | rfl)
      · exact ⟨⟨⟨u, hu⟩, trivial⟩, ⟨⟨u, trivial, hu⟩, Or.inl rfl, rfl⟩, rfl⟩
      · exact ⟨⟨⟨v, hv⟩, trivial⟩, ⟨⟨v, trivial, hv⟩, Or.inr rfl, rfl⟩, rfl⟩
  inv_edge := by
    rintro _ ⟨u, v, huv, rfl⟩
    rw [mem_deleteVertices_edgeSet_iff]
    refine ⟨⟨u.1, v.1, huv, ?_⟩, ?_⟩
    · ext w
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff,
        Equiv.coe_fn_symm_mk]
      constructor
      · rintro ⟨_, ⟨x, hx | hx, rfl⟩, rfl⟩
        · left; exact congrArg Subtype.val hx
        · right; exact congrArg Subtype.val hx
      · rintro (rfl | rfl)
        · exact ⟨⟨u.1, trivial, u.2⟩, ⟨⟨u, trivial⟩, Or.inl rfl, rfl⟩, rfl⟩
        · exact ⟨⟨v.1, trivial, v.2⟩, ⟨⟨v, trivial⟩, Or.inr rfl, rfl⟩, rfl⟩
    · rw [Set.disjoint_left]
      rintro w ⟨_, ⟨x, hx | hx, rfl⟩, rfl⟩
      · exact (congrArg Subtype.val hx).symm ▸ u.2
      · exact (congrArg Subtype.val hx).symm ▸ v.2

theorem toHypergraph_hasNonemptyEdges (G : SimpleGraph V) : G.toHypergraph.HasNonemptyEdges := by
  rintro _ ⟨u, v, -, rfl⟩
  exact ⟨u, Set.mem_insert u {v}⟩

theorem toHypergraph_finite_vertexSet [Finite V] (G : SimpleGraph V) :
    V(G.toHypergraph).Finite := by
  rw [SimpleGraph.toHypergraph_vertexSet]
  exact Set.finite_univ

theorem toHypergraph_order [Fintype V] (G : SimpleGraph V) :
    G.toHypergraph.order = Fintype.card V := by
  rw [Hypergraph.order_def, SimpleGraph.toHypergraph_vertexSet, Set.ncard_univ,
    Nat.card_eq_fintype_card]

theorem toHypergraph_isVertexCover_iff (G : SimpleGraph V) (S : Set V) :
    G.toHypergraph.IsVertexCover S ↔ G.IsVertexCover S := by
  constructor
  · intro h u v huv
    obtain ⟨w, hwe, hwS⟩ := h {u, v} ⟨u, v, huv, rfl⟩
    rcases hwe with rfl | rfl
    · exact Or.inl hwS
    · exact Or.inr hwS
  · rintro h _ ⟨u, v, huv, rfl⟩
    rcases h huv with hu | hv
    · exact ⟨u, Set.mem_insert u {v}, hu⟩
    · exact ⟨v, Set.mem_insert_of_mem u rfl, hv⟩

theorem toHypergraph_vertexCoverNum_eq (G : SimpleGraph V) :
    G.toHypergraph.vertexCoverNum = G.vertexCoverNum := by
  apply le_antisymm
  · rw [SimpleGraph.vertexCoverNum]
    refine le_iInf fun s => le_iInf fun hs => ?_
    exact ((toHypergraph_isVertexCover_iff G s).mpr hs).vertexCoverNum_le_encard
  · rw [Hypergraph.vertexCoverNum_def]
    refine le_sInf ?_
    rintro _ ⟨s, hs, rfl⟩
    exact ((toHypergraph_isVertexCover_iff G s).mp hs).vertexCoverNum_le

theorem toHypergraph_tau_eq (G : SimpleGraph V) :
    tau G.toHypergraph = G.vertexCoverNum.toNat := by
  rw [tau, toHypergraph_vertexCoverNum_eq]

theorem toHypergraph_degree_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.toHypergraph.degree v = G.degree v := by
  classical
  rw [Hypergraph.degree_def, SimpleGraph.degree, ← Set.ncard_coe_finset]
  have himg : (fun w : V => ({v, w} : Set V)) '' (G.neighborFinset v : Set V) =
      G.toHypergraph.incEdges v := by
    ext e
    simp only [Set.mem_image, Finset.mem_coe, SimpleGraph.mem_neighborFinset,
      Hypergraph.mem_incEdges_iff, SimpleGraph.toHypergraph_edgeSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hvw, rfl⟩
      exact ⟨⟨v, w, hvw, rfl⟩, Set.mem_insert v {w}⟩
    · rintro ⟨⟨a, b, hab, rfl⟩, hmem⟩
      rcases hmem with rfl | rfl
      · exact ⟨b, hab, rfl⟩
      · exact ⟨a, hab.symm, Set.pair_comm _ a⟩
  rw [← himg]
  symm
  refine Set.ncard_congr
    (fun (w : V) (_ : w ∈ (G.neighborFinset v : Set V)) => ({v, w} : Set V))
    (fun w hw => Set.mem_image_of_mem _ hw) ?_ ?_
  · intro w₁ w₂ hw₁ hw₂ heq
    have h1 : G.Adj v w₁ := (SimpleGraph.mem_neighborFinset G v w₁).mp (Finset.mem_coe.mp hw₁)
    have hmem : w₁ ∈ ({v, w₂} : Set V) := heq ▸ Set.mem_insert_of_mem v rfl
    rcases hmem with rfl | rfl
    · exact absurd rfl h1.ne
    · rfl
  · intro e he
    rcases he with ⟨w, hw, rfl⟩
    exact ⟨w, hw, rfl⟩

theorem toHypergraph_size_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.toHypergraph.size = G.edgeFinset.card := by
  classical
  rw [Hypergraph.size_def, ← Set.ncard_coe_finset]
  have himg : (fun e : Sym2 V => (e : Set V)) '' (G.edgeFinset : Set (Sym2 V)) =
      E(G.toHypergraph) := by
    ext s
    simp only [Set.mem_image, Finset.mem_coe, SimpleGraph.mem_edgeFinset,
      SimpleGraph.toHypergraph_edgeSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨e, he, rfl⟩
      induction e using Sym2.ind with
      | _ u v =>
        exact ⟨u, v, he, by ext x; simp⟩
    · rintro ⟨u, v, huv, rfl⟩
      exact ⟨s(u, v), huv, by ext x; simp⟩
  rw [← himg, Set.ncard_image_of_injective]
  intro e₁ e₂ heq
  dsimp at heq
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      have ha : a = c ∨ a = d := by
        have h : a ∈ (s(a, b) : Set V) := by simp
        rw [heq] at h; simpa using h
      have hb : b = c ∨ b = d := by
        have h : b ∈ (s(a, b) : Set V) := by simp
        rw [heq] at h; simpa using h
      have hc : c = a ∨ c = b := by
        have h : c ∈ (s(c, d) : Set V) := by simp
        rw [← heq] at h; simpa using h
      have hd : d = a ∨ d = b := by
        have h : d ∈ (s(c, d) : Set V) := by simp
        rw [← heq] at h; simpa using h
      rcases ha with rfl | rfl <;> rcases hb with hbc | hbd
      · rcases hd with rfl | rfl
        · simp [hbc]
        · simp [hbc]
      · simp [hbd]
      · simp [hbc, Sym2.eq_swap]
      · rcases hc with rfl | rfl
        · simp [hbd]
        · simp [hbd]

end IsoAndGraphBridge

end Papers.arxiv_2605_21920
