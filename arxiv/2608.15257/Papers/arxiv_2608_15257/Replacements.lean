module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Wu, Yong Lu, "A Proof of the
   Chen--Raspaud Conjecture", arXiv:2608.15257, https://arxiv.org/abs/2608.15257. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_15257/README.md.
-/

public import Papers.arxiv_2608_15257.IncidentThreads
public import Papers.arxiv_2608_15257.Threads

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Replacement Graphs at `3⁺`-Vertices and Universal Link-Graph Properties

This module formalizes the replacement-graph carrier `ReplVert` and graph `replacementGraph` at a
`3⁺`-vertex `v` for an arbitrary link graph `Λ : SimpleGraph (Fin d)` (supporting repeated far
endpoints via fresh simple cycles), and proves universal properties independent of the choice of
`Λ`: fresh internal vertices have degree `2`, the `3⁺`-vertex count strictly decreases, every link
edge yields a walk of length `t_i + t_j` and `(t_i + t_j)`-compatible endpoint colors under any
`(2k + 1 : k)`-coloring, and the extended odd girth does not decrease, from Section 2 of Qi Wu
and Yong Lu, *A Proof of the Chen--Raspaud Conjecture*
(`arXiv:2608.15257`), proved under standard Lean axioms.

## Main declarations

- **Replacement graph carrier & link geometry**: `OldVert`, `oldEnd`, `oldEnd_def`, `oldEnd_val`,
  `LinkIdx`, `linkLen`, `linkLen_def`, `two_le_linkLen`, `three_le_linkLen_of_oldEnd_eq`,
  `FreshVert`, `ReplVert`, `replacementGraph`, `replacementGraph_adj_inl_inl`,
  `replacementGraph_adj_inl_inr`, `replacementGraph_adj_inr_inl`, `replacementGraph_adj_inr_inr`,
  `replacementGraphInlEmbedding`, `replacementGraph_induce_inl`, `linkVert`, `linkVert_def`,
  `linkVert_zero`, `linkVert_internal`, `linkVert_succ_fin`, `linkVert_end`, `linkVert_adj_succ`,
  `adj_inr_iff_eq_linkVert`, `linkVert_left_ne_right`.
- **Universal properties for arbitrary link graphs**: `replacementGraph_degree_inr_eq_two`,
  `card_threePlus_replacementGraph_lt`, `exists_walk_replacementGraph_of_adj`,
  `replacementGraph_hom_isThreadCompatible`, `eoddGirth_le_replacementGraph`.

## Source correspondence

Corresponds to `A_Proof_of_the_Chen__Raspaud_Conjecture.tex`:
- Section 2 (, lines 241--256): old vertices, fresh links with repeated-end
  convention (`three_le_linkLen_of_oldEnd_eq`), and link lengths `t_i + t_j`.
- Section 2 (, lines 285--293) and Lemma 2.5 (,
  lines 315--320, 360--361): universal odd-girth preservation (`eoddGirth_le_replacementGraph`),
  strict reduction of `3⁺`-vertices (`card_threePlus_replacementGraph_lt`), and
  `(t_i + t_j)`-thread compatibility (`replacementGraph_hom_isThreadCompatible`) for any link
  graph `Λ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15257

open SimpleGraph

/-! ### 1. Replacement Graph Carrier and Link Geometry -/

section Carrier

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The retained ("old") vertices of `G` after deleting `v` and all internal vertices of the
incident strong maximal threads at `v`. -/
@[expose] def OldVert (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) : Type _ :=
  {w : V // w ∉ removedVerts hconn hmin hthree hnocyc hv}

noncomputable instance instFintypeOldVert (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) : Fintype (OldVert hconn hmin hthree hnocyc hv) := by
  let := Classical.decEq V
  exact Subtype.fintype _

noncomputable instance instDecidableEqOldVert (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) : DecidableEq (OldVert hconn hmin hthree hnocyc hv) :=
  Classical.decEq _

/-- The retained far endpoint `x_i : OldVert ...` of the `i`-th incident strong maximal thread at
`v` under neighbor indexing `idx : Fin d ≃ G.neighborFinset v`. -/
noncomputable def oldEnd (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v) (i : Fin d) :
    OldVert hconn hmin hthree hnocyc hv :=
  ⟨incidentEnd hconn hmin hthree hnocyc hv (idx i),
    (removedVerts_def hconn hmin hthree hnocyc hv).symm ▸
      incidentEnd_notMem_deletedSubVerts hconn hmin hthree hnocyc hv Finset.univ (idx i)⟩

/-- Definitional expansion of `oldEnd`. -/
theorem oldEnd_def (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v) (i : Fin d) :
    oldEnd hconn hmin hthree hnocyc hv idx i =
      ⟨incidentEnd hconn hmin hthree hnocyc hv (idx i),
        (removedVerts_def hconn hmin hthree hnocyc hv).symm ▸
          incidentEnd_notMem_deletedSubVerts hconn hmin hthree hnocyc hv
            Finset.univ (idx i)⟩ := by
  rfl

/-- Underlying vertex in `V` of `oldEnd`. -/
@[simp]
theorem oldEnd_val (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v) (i : Fin d) :
    (oldEnd hconn hmin hthree hnocyc hv idx i).1 =
      incidentEnd hconn hmin hthree hnocyc hv (idx i) := by
  rfl

/-- Canonical unordered-edge index type `{p : Fin d × Fin d // p.1 < p.2 ∧ Λ.Adj p.1 p.2}` for a
link graph `Λ : SimpleGraph (Fin d)`. -/
@[expose] def LinkIdx {d : ℕ} (Λ : SimpleGraph (Fin d)) : Type :=
  {p : Fin d × Fin d // p.1 < p.2 ∧ Λ.Adj p.1 p.2}

noncomputable instance instFintypeLinkIdx {d : ℕ} (Λ : SimpleGraph (Fin d)) :
    Fintype (LinkIdx Λ) := by
  let := Classical.decRel Λ.Adj
  exact Subtype.fintype _

noncomputable instance instDecidableEqLinkIdx {d : ℕ} (Λ : SimpleGraph (Fin d)) :
    DecidableEq (LinkIdx Λ) :=
  Classical.decEq _

/-- The length `t_i + t_j` of the fresh link indexed by `ℓ : LinkIdx Λ`. -/
noncomputable def linkLen (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    {Λ : SimpleGraph (Fin d)} (ℓ : LinkIdx Λ) : ℕ :=
  incidentLen hconn hmin hthree hnocyc hv (idx ℓ.1.1) +
    incidentLen hconn hmin hthree hnocyc hv (idx ℓ.1.2)

/-- Definitional expansion of `linkLen`. -/
theorem linkLen_def (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    {Λ : SimpleGraph (Fin d)} (ℓ : LinkIdx Λ) :
    linkLen hconn hmin hthree hnocyc hv idx ℓ =
      incidentLen hconn hmin hthree hnocyc hv (idx ℓ.1.1) +
        incidentLen hconn hmin hthree hnocyc hv (idx ℓ.1.2) := by
  rfl

/-- Every fresh link has length at least `2`. -/
theorem two_le_linkLen (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    {Λ : SimpleGraph (Fin d)} (ℓ : LinkIdx Λ) :
    2 ≤ linkLen hconn hmin hthree hnocyc hv idx ℓ := by
  have h1 := one_le_incidentLen hconn hmin hthree hnocyc hv (idx ℓ.1.1)
  have h2 := one_le_incidentLen hconn hmin hthree hnocyc hv (idx ℓ.1.2)
  rw [linkLen_def]
  omega

/-- Every fresh link with coincident old endpoints (`oldEnd ℓ.1.1 = oldEnd ℓ.1.2`) has length at
least `3`. -/
theorem three_le_linkLen_of_oldEnd_eq (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    {Λ : SimpleGraph (Fin d)} (ℓ : LinkIdx Λ)
    (heq : oldEnd hconn hmin hthree hnocyc hv idx ℓ.1.1 =
      oldEnd hconn hmin hthree hnocyc hv idx ℓ.1.2) :
    3 ≤ linkLen hconn hmin hthree hnocyc hv idx ℓ := by
  have hne : idx ℓ.1.1 ≠ idx ℓ.1.2 := fun h ↦ ℓ.2.1.ne (idx.injective h)
  have hend : incidentEnd hconn hmin hthree hnocyc hv (idx ℓ.1.1) =
      incidentEnd hconn hmin hthree hnocyc hv (idx ℓ.1.2) :=
    congrArg Subtype.val heq
  rw [linkLen_def]
  exact three_le_add_incidentLen_of_end_eq hconn hmin hthree hnocyc hv hne hend

private lemma oldEnd_ne_of_linkLen_eq_two (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    {Λ : SimpleGraph (Fin d)} (ℓ : LinkIdx Λ)
    (hlen : linkLen hconn hmin hthree hnocyc hv idx ℓ = 2) :
    oldEnd hconn hmin hthree hnocyc hv idx ℓ.1.1 ≠
      oldEnd hconn hmin hthree hnocyc hv idx ℓ.1.2 := by
  intro heq
  have h3 := three_le_linkLen_of_oldEnd_eq hconn hmin hthree hnocyc hv idx ℓ heq
  omega

/-- Fresh internal vertices added across all links of `Λ`: link `ℓ` contributes `linkLen ℓ - 1`
fresh internal vertices. -/
abbrev FreshVert (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    (Λ : SimpleGraph (Fin d)) : Type :=
  Σ ℓ : LinkIdx Λ, Fin (linkLen hconn hmin hthree hnocyc hv idx ℓ - 1)

/-- Total vertex type `OldVert ⊕ FreshVert` of the replacement graph for link graph `Λ`. -/
abbrev ReplVert (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    (Λ : SimpleGraph (Fin d)) : Type _ :=
  OldVert hconn hmin hthree hnocyc hv ⊕ FreshVert hconn hmin hthree hnocyc hv idx Λ

/-- The replacement simple graph obtained from `G` by deleting `removedVerts ... hv` and
attaching, for each unordered edge `ℓ = (i, j)` (`i < j`) of `Λ`, a fresh link of length
`t_i + t_j` between `oldEnd ... i` and `oldEnd ... j`. -/
def replacementGraph (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    (Λ : SimpleGraph (Fin d)) : SimpleGraph (ReplVert hconn hmin hthree hnocyc hv idx Λ) where
  Adj u w :=
    match u, w with
    | Sum.inl x, Sum.inl y => G.Adj x.1 y.1
    | Sum.inl x, Sum.inr z =>
        (z.2.1 = 0 ∧ x = oldEnd hconn hmin hthree hnocyc hv idx z.1.1.1) ∨
          (z.2.1 + 1 = linkLen hconn hmin hthree hnocyc hv idx z.1 - 1 ∧
            x = oldEnd hconn hmin hthree hnocyc hv idx z.1.1.2)
    | Sum.inr z, Sum.inl x =>
        (z.2.1 = 0 ∧ x = oldEnd hconn hmin hthree hnocyc hv idx z.1.1.1) ∨
          (z.2.1 + 1 = linkLen hconn hmin hthree hnocyc hv idx z.1 - 1 ∧
            x = oldEnd hconn hmin hthree hnocyc hv idx z.1.1.2)
    | Sum.inr z₁, Sum.inr z₂ =>
        z₁.1 = z₂.1 ∧ (z₁.2.1 + 1 = z₂.2.1 ∨ z₂.2.1 + 1 = z₁.2.1)
  symm := ⟨by
    rintro (x | z₁) (y | z₂) h
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := by
    refine ⟨?_⟩
    rintro (x | z) h
    · exact G.loopless.irrefl x.1 h
    · rcases h with ⟨_, h1 | h2⟩ <;> omega

noncomputable instance instDecidableRelReplacementGraphAdj (hconn : G.Connected)
    (hmin : ∀ w, 2 ≤ G.degree w) (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    (Λ : SimpleGraph (Fin d)) :
    DecidableRel (replacementGraph hconn hmin hthree hnocyc hv idx Λ).Adj :=
  Classical.decRel _

@[simp]
theorem replacementGraph_adj_inl_inl (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    (Λ : SimpleGraph (Fin d)) (x y : OldVert hconn hmin hthree hnocyc hv) :
    (replacementGraph hconn hmin hthree hnocyc hv idx Λ).Adj (Sum.inl x) (Sum.inl y) ↔
      G.Adj x.1 y.1 :=
  Iff.rfl

@[simp]
theorem replacementGraph_adj_inl_inr (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    (Λ : SimpleGraph (Fin d)) (x : OldVert hconn hmin hthree hnocyc hv)
    (z : FreshVert hconn hmin hthree hnocyc hv idx Λ) :
    (replacementGraph hconn hmin hthree hnocyc hv idx Λ).Adj (Sum.inl x) (Sum.inr z) ↔
      (z.2.1 = 0 ∧ x = oldEnd hconn hmin hthree hnocyc hv idx z.1.1.1) ∨
        (z.2.1 + 1 = linkLen hconn hmin hthree hnocyc hv idx z.1 - 1 ∧
          x = oldEnd hconn hmin hthree hnocyc hv idx z.1.1.2) :=
  Iff.rfl

@[simp]
theorem replacementGraph_adj_inr_inl (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    (Λ : SimpleGraph (Fin d)) (z : FreshVert hconn hmin hthree hnocyc hv idx Λ)
    (x : OldVert hconn hmin hthree hnocyc hv) :
    (replacementGraph hconn hmin hthree hnocyc hv idx Λ).Adj (Sum.inr z) (Sum.inl x) ↔
      (z.2.1 = 0 ∧ x = oldEnd hconn hmin hthree hnocyc hv idx z.1.1.1) ∨
        (z.2.1 + 1 = linkLen hconn hmin hthree hnocyc hv idx z.1 - 1 ∧
          x = oldEnd hconn hmin hthree hnocyc hv idx z.1.1.2) :=
  Iff.rfl

@[simp]
theorem replacementGraph_adj_inr_inr (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    (Λ : SimpleGraph (Fin d)) (z₁ z₂ : FreshVert hconn hmin hthree hnocyc hv idx Λ) :
    (replacementGraph hconn hmin hthree hnocyc hv idx Λ).Adj (Sum.inr z₁) (Sum.inr z₂) ↔
      z₁.1 = z₂.1 ∧ (z₁.2.1 + 1 = z₂.2.1 ∨ z₂.2.1 + 1 = z₁.2.1) :=
  Iff.rfl

/-- Graph embedding of the retained old subgraph `G.induce {w : V | w ∉ removedVerts ...}` into
`replacementGraph` via `Sum.inl`. -/
def replacementGraphInlEmbedding (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    (Λ : SimpleGraph (Fin d)) :
    G.induce {w : V | w ∉ removedVerts hconn hmin hthree hnocyc hv} ↪g
      replacementGraph hconn hmin hthree hnocyc hv idx Λ where
  toFun x := Sum.inl x
  inj' _ _ h := Sum.inl.inj h
  map_rel_iff' := Iff.rfl

/-- Restricting `replacementGraph` to `Set.range Sum.inl` is isomorphic to the induced subgraph
`G.induce {w : V | w ∉ removedVerts ...}` on the old vertices. -/
def replacementGraph_induce_inl (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    (Λ : SimpleGraph (Fin d)) :
    (replacementGraph hconn hmin hthree hnocyc hv idx Λ).induce (Set.range Sum.inl) ≃g
      G.induce {w : V | w ∉ removedVerts hconn hmin hthree hnocyc hv} where
  toFun u :=
    match u with
    | ⟨Sum.inl x, _⟩ => x
    | ⟨Sum.inr _, h⟩ => False.elim (by rcases h with ⟨_, hx⟩; cases hx)
  invFun x := ⟨Sum.inl x, ⟨x, rfl⟩⟩
  left_inv := by
    rintro ⟨x | z, h⟩
    · rfl
    · rcases h with ⟨_, hx⟩; cases hx
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨x | z₁, h₁⟩ ⟨y | z₂, h₂⟩
    · rfl
    · rcases h₂ with ⟨_, hx⟩; cases hx
    · rcases h₁ with ⟨_, hx⟩; cases hx
    · rcases h₁ with ⟨_, hx⟩; cases hx

/-- The `r`-th vertex along fresh link `ℓ` (`0 ≤ r ≤ linkLen ... ℓ`), interpolating between
`Sum.inl (oldEnd ... ℓ.1.1)` (`r = 0`), the fresh internal vertices `Sum.inr ⟨ℓ, r - 1⟩`, and
`Sum.inl (oldEnd ... ℓ.1.2)` (`r ≥ linkLen ... ℓ`). -/
noncomputable def linkVert (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    {Λ : SimpleGraph (Fin d)} (ℓ : LinkIdx Λ) (r : ℕ) :
    ReplVert hconn hmin hthree hnocyc hv idx Λ :=
  if r = 0 then
    Sum.inl (oldEnd hconn hmin hthree hnocyc hv idx ℓ.1.1)
  else if hrl : r - 1 < linkLen hconn hmin hthree hnocyc hv idx ℓ - 1 then
    Sum.inr ⟨ℓ, ⟨r - 1, hrl⟩⟩
  else
    Sum.inl (oldEnd hconn hmin hthree hnocyc hv idx ℓ.1.2)

/-- Definitional expansion of `linkVert`. -/
theorem linkVert_def (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    {Λ : SimpleGraph (Fin d)} (ℓ : LinkIdx Λ) (r : ℕ) :
    linkVert hconn hmin hthree hnocyc hv idx ℓ r =
      if r = 0 then
        Sum.inl (oldEnd hconn hmin hthree hnocyc hv idx ℓ.1.1)
      else if hrl : r - 1 < linkLen hconn hmin hthree hnocyc hv idx ℓ - 1 then
        Sum.inr ⟨ℓ, ⟨r - 1, hrl⟩⟩
      else
        Sum.inl (oldEnd hconn hmin hthree hnocyc hv idx ℓ.1.2) := by
  rfl

/-- At index `0`, `linkVert` evaluates to the first old endpoint `Sum.inl (oldEnd ... ℓ.1.1)`. -/
theorem linkVert_zero (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    {Λ : SimpleGraph (Fin d)} (ℓ : LinkIdx Λ) :
    linkVert hconn hmin hthree hnocyc hv idx ℓ 0 =
      Sum.inl (oldEnd hconn hmin hthree hnocyc hv idx ℓ.1.1) := by
  simp [linkVert_def]

/-- For `0 < r < linkLen ... ℓ`, `linkVert` evaluates to the fresh internal vertex
`Sum.inr ⟨ℓ, ⟨r - 1, _⟩⟩`. -/
theorem linkVert_internal (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    {Λ : SimpleGraph (Fin d)} (ℓ : LinkIdx Λ) {r : ℕ} (hr0 : 0 < r)
    (hrl : r < linkLen hconn hmin hthree hnocyc hv idx ℓ) :
    linkVert hconn hmin hthree hnocyc hv idx ℓ r =
      Sum.inr ⟨ℓ, ⟨r - 1, by omega⟩⟩ := by
  have hr_ne : r ≠ 0 := by omega
  have hr_lt : r - 1 < linkLen hconn hmin hthree hnocyc hv idx ℓ - 1 := by omega
  simp [linkVert_def, hr_ne, hr_lt]

/-- For a fresh internal index `m : Fin (linkLen ... ℓ - 1)`, `linkVert` at `m.1 + 1` is
`Sum.inr ⟨ℓ, m⟩`. -/
theorem linkVert_succ_fin (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    {Λ : SimpleGraph (Fin d)} (ℓ : LinkIdx Λ)
    (m : Fin (linkLen hconn hmin hthree hnocyc hv idx ℓ - 1)) :
    linkVert hconn hmin hthree hnocyc hv idx ℓ (m.1 + 1) = Sum.inr ⟨ℓ, m⟩ := by
  have hm := m.isLt
  rw [linkVert_internal hconn hmin hthree hnocyc hv idx ℓ (by omega) (by omega)]
  rfl

/-- At `linkLen ... ℓ`, `linkVert` evaluates to the second old endpoint
`Sum.inl (oldEnd ... ℓ.1.2)`. -/
theorem linkVert_end (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    {Λ : SimpleGraph (Fin d)} (ℓ : LinkIdx Λ) :
    linkVert hconn hmin hthree hnocyc hv idx ℓ (linkLen hconn hmin hthree hnocyc hv idx ℓ) =
      Sum.inl (oldEnd hconn hmin hthree hnocyc hv idx ℓ.1.2) := by
  have h2 := two_le_linkLen hconn hmin hthree hnocyc hv idx ℓ
  have hne : linkLen hconn hmin hthree hnocyc hv idx ℓ ≠ 0 := by omega
  simp [linkVert_def, hne]

/-- Consecutive vertices along a fresh link `ℓ` (`r < linkLen ... ℓ`) are adjacent in
`replacementGraph`. -/
theorem linkVert_adj_succ (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    {Λ : SimpleGraph (Fin d)} (ℓ : LinkIdx Λ) {r : ℕ}
    (hr : r < linkLen hconn hmin hthree hnocyc hv idx ℓ) :
    (replacementGraph hconn hmin hthree hnocyc hv idx Λ).Adj
      (linkVert hconn hmin hthree hnocyc hv idx ℓ r)
      (linkVert hconn hmin hthree hnocyc hv idx ℓ (r + 1)) := by
  have h2 := two_le_linkLen hconn hmin hthree hnocyc hv idx ℓ
  by_cases hr0 : r = 0
  · subst hr0
    rw [linkVert_zero, linkVert_internal hconn hmin hthree hnocyc hv idx ℓ (by omega) (by omega)]
    simp
  · by_cases hlast : r + 1 = linkLen hconn hmin hthree hnocyc hv idx ℓ
    · rw [linkVert_internal hconn hmin hthree hnocyc hv idx ℓ (by omega) hr, hlast, linkVert_end]
      simp only [replacementGraph_adj_inr_inl]
      right
      exact ⟨by omega, trivial⟩
    · rw [linkVert_internal hconn hmin hthree hnocyc hv idx ℓ (by omega) hr,
        linkVert_internal hconn hmin hthree hnocyc hv idx ℓ (by omega) (by omega)]
      simp only [replacementGraph_adj_inr_inr, true_and]
      left
      omega

/-- Exact neighbor characterization for any fresh internal vertex `Sum.inr ⟨ℓ, m⟩` in
`replacementGraph`: its neighbors are precisely `linkVert ... ℓ m.1` and
`linkVert ... ℓ (m.1 + 2)`. -/
theorem adj_inr_iff_eq_linkVert (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    {Λ : SimpleGraph (Fin d)} (ℓ : LinkIdx Λ)
    (m : Fin (linkLen hconn hmin hthree hnocyc hv idx ℓ - 1))
    (w : ReplVert hconn hmin hthree hnocyc hv idx Λ) :
    (replacementGraph hconn hmin hthree hnocyc hv idx Λ).Adj (Sum.inr ⟨ℓ, m⟩) w ↔
      w = linkVert hconn hmin hthree hnocyc hv idx ℓ m.1 ∨
        w = linkVert hconn hmin hthree hnocyc hv idx ℓ (m.1 + 2) := by
  have hm := m.isLt
  have h2 := two_le_linkLen hconn hmin hthree hnocyc hv idx ℓ
  constructor
  · rcases w with x | ⟨ℓ', m'⟩
    · simp only [replacementGraph_adj_inr_inl]
      rintro (⟨hm0, rfl⟩ | ⟨hml, rfl⟩)
      · left
        rw [hm0, linkVert_zero]
      · right
        have hlen : m.1 + 2 = linkLen hconn hmin hthree hnocyc hv idx ℓ := by omega
        rw [hlen, linkVert_end]
    · simp only [replacementGraph_adj_inr_inr]
      rintro ⟨rfl, hm_succ | hm_pred⟩
      · right
        have hm' := m'.isLt
        rw [linkVert_internal hconn hmin hthree hnocyc hv idx ℓ (by omega) (by omega)]
        congr 1; congr 1; ext; dsimp only; omega
      · left
        rw [linkVert_internal hconn hmin hthree hnocyc hv idx ℓ (by omega) (by omega)]
        congr 1; congr 1; ext; dsimp only; omega
  · rintro (rfl | rfl)
    · rw [← linkVert_succ_fin hconn hmin hthree hnocyc hv idx ℓ m]
      exact (linkVert_adj_succ hconn hmin hthree hnocyc hv idx ℓ (by omega)).symm
    · rw [← linkVert_succ_fin hconn hmin hthree hnocyc hv idx ℓ m]
      exact linkVert_adj_succ hconn hmin hthree hnocyc hv idx ℓ (by omega)

/-- The two neighbors `linkVert ... ℓ m.1` and `linkVert ... ℓ (m.1 + 2)` of any fresh internal
vertex `Sum.inr ⟨ℓ, m⟩` are distinct. -/
theorem linkVert_left_ne_right (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    {Λ : SimpleGraph (Fin d)} (ℓ : LinkIdx Λ)
    (m : Fin (linkLen hconn hmin hthree hnocyc hv idx ℓ - 1)) :
    linkVert hconn hmin hthree hnocyc hv idx ℓ m.1 ≠
      linkVert hconn hmin hthree hnocyc hv idx ℓ (m.1 + 2) := by
  have hm := m.isLt
  have h2 := two_le_linkLen hconn hmin hthree hnocyc hv idx ℓ
  by_cases hm0 : m.1 = 0
  · by_cases hlen2 : linkLen hconn hmin hthree hnocyc hv idx ℓ = 2
    · rw [hm0, zero_add, linkVert_zero, ← hlen2, linkVert_end]
      intro h
      exact oldEnd_ne_of_linkLen_eq_two hconn hmin hthree hnocyc hv idx ℓ hlen2 (Sum.inl.inj h)
    · rw [hm0, zero_add, linkVert_zero,
        linkVert_internal hconn hmin hthree hnocyc hv idx ℓ (by omega) (by omega)]
      simp
  · by_cases hlast : m.1 + 2 = linkLen hconn hmin hthree hnocyc hv idx ℓ
    · rw [linkVert_internal hconn hmin hthree hnocyc hv idx ℓ (by omega) (by omega),
        hlast, linkVert_end]
      simp
    · rw [linkVert_internal hconn hmin hthree hnocyc hv idx ℓ (by omega) (by omega),
        linkVert_internal hconn hmin hthree hnocyc hv idx ℓ (by omega) (by omega)]
      intro h
      have hv_eq := congrArg (fun z : FreshVert hconn hmin hthree hnocyc hv idx Λ ↦ z.2.1)
        (Sum.inr.inj h)
      dsimp only at hv_eq
      omega

end Carrier

/-! ### 2. Universal Properties for Arbitrary Link Graphs -/

section UniversalProperties

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every fresh internal vertex `Sum.inr z` has degree `2` in `replacementGraph`. -/
theorem replacementGraph_degree_inr_eq_two (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    (Λ : SimpleGraph (Fin d)) (z : FreshVert hconn hmin hthree hnocyc hv idx Λ) :
    (replacementGraph hconn hmin hthree hnocyc hv idx Λ).degree (Sum.inr z) = 2 := by
  rcases z with ⟨ℓ, m⟩
  let u₁ := linkVert hconn hmin hthree hnocyc hv idx ℓ m.1
  let u₂ := linkVert hconn hmin hthree hnocyc hv idx ℓ (m.1 + 2)
  have hnbhd : (replacementGraph hconn hmin hthree hnocyc hv idx Λ).neighborFinset
      (Sum.inr ⟨ℓ, m⟩) = {u₁, u₂} := by
    ext w
    rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    exact adj_inr_iff_eq_linkVert hconn hmin hthree hnocyc hv idx ℓ m w
  rw [← card_neighborFinset_eq_degree, hnbhd,
    Finset.card_pair (linkVert_left_ne_right hconn hmin hthree hnocyc hv idx ℓ m)]

/-- Every `3⁺`-vertex of `replacementGraph` is an old vertex `Sum.inl x` whose underlying vertex
`x.1` already has degree at least `3` in `G`. -/
private lemma three_le_degree_old_of_replacementGraph (hconn : G.Connected)
    (hmin : ∀ w, 2 ≤ G.degree w) (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    (Λ : SimpleGraph (Fin d)) {x : OldVert hconn hmin hthree hnocyc hv}
    (hx3 : 3 ≤ (replacementGraph hconn hmin hthree hnocyc hv idx Λ).degree (Sum.inl x)) :
    3 ≤ G.degree x.1 := by
  by_cases hend : ∃ i : Fin d, x = oldEnd hconn hmin hthree hnocyc hv idx i
  · obtain ⟨i, rfl⟩ := hend
    exact three_le_degree_incidentEnd hconn hmin hthree hnocyc hv (idx i)
  · push Not at hend
    let R := replacementGraph hconn hmin hthree hnocyc hv idx Λ
    let f : ReplVert hconn hmin hthree hnocyc hv idx Λ → V := fun w ↦
      match w with
      | Sum.inl y => y.1
      | Sum.inr _ => x.1
    have hno_inr : ∀ z : FreshVert hconn hmin hthree hnocyc hv idx Λ,
        ¬ R.Adj (Sum.inl x) (Sum.inr z) := by
      intro z hz
      rcases hz with ⟨_, hx_eq⟩ | ⟨_, hx_eq⟩
      · exact hend z.1.1.1 hx_eq
      · exact hend z.1.1.2 hx_eq
    have hmaps : (R.neighborFinset (Sum.inl x) : Set _).MapsTo f (G.neighborFinset x.1) := by
      rintro (y | z) hw
      · rw [Finset.mem_coe, mem_neighborFinset] at hw
        exact Finset.mem_coe.mpr ((mem_neighborFinset G x.1 y.1).mpr hw)
      · rw [Finset.mem_coe, mem_neighborFinset] at hw
        exact False.elim (hno_inr z hw)
    have hinj : (R.neighborFinset (Sum.inl x) : Set _).InjOn f := by
      rintro (y₁ | z₁) h₁ (y₂ | z₂) h₂ hfeq
      · exact congrArg Sum.inl (Subtype.ext hfeq)
      · exact False.elim (hno_inr z₂ ((mem_neighborFinset _ _ _).mp (Finset.mem_coe.mp h₂)))
      · exact False.elim (hno_inr z₁ ((mem_neighborFinset _ _ _).mp (Finset.mem_coe.mp h₁)))
      · exact False.elim (hno_inr z₁ ((mem_neighborFinset _ _ _).mp (Finset.mem_coe.mp h₁)))
    have hle : (R.neighborFinset (Sum.inl x)).card ≤ (G.neighborFinset x.1).card :=
      Finset.card_le_card_of_injOn f hmaps hinj
    rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hle
    exact hx3.trans hle

/-- Replacing `v` and its incident strong maximal threads strictly decreases the number of
`3⁺`-vertices for every link graph `Λ`. -/
theorem card_threePlus_replacementGraph_lt (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    (Λ : SimpleGraph (Fin d)) :
    (Finset.univ.filter fun w ↦
      3 ≤ (replacementGraph hconn hmin hthree hnocyc hv idx Λ).degree w).card <
      (Finset.univ.filter fun w : V ↦ 3 ≤ G.degree w).card := by
  classical
  let R := replacementGraph hconn hmin hthree hnocyc hv idx Λ
  let TR := Finset.univ.filter fun w ↦ 3 ≤ R.degree w
  let TG := Finset.univ.filter fun w : V ↦ 3 ≤ G.degree w
  let φ : ReplVert hconn hmin hthree hnocyc hv idx Λ → V := fun w ↦
    match w with
    | Sum.inl x => x.1
    | Sum.inr _ => v
  have hnot_inr : ∀ z : FreshVert hconn hmin hthree hnocyc hv idx Λ, Sum.inr z ∉ TR := by
    intro z hz
    have hdeg := (Finset.mem_filter.mp hz).2
    rw [replacementGraph_degree_inr_eq_two] at hdeg
    omega
  have hinj : (TR : Set _).InjOn φ := by
    rintro (x₁ | z₁) h₁ (x₂ | z₂) h₂ hfeq
    · exact congrArg Sum.inl (Subtype.ext hfeq)
    · exact False.elim (hnot_inr z₂ h₂)
    · exact False.elim (hnot_inr z₁ h₁)
    · exact False.elim (hnot_inr z₁ h₁)
  have hsub : TR.image φ ⊆ TG := by
    intro u hu
    obtain ⟨x | z, hw, rfl⟩ := Finset.mem_image.mp hu
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        three_le_degree_old_of_replacementGraph hconn hmin hthree hnocyc hv idx Λ
          (Finset.mem_filter.mp hw).2⟩
    · exact False.elim (hnot_inr z hw)
  have hv_mem : v ∈ TG := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
  have hv_notMem : v ∉ TR.image φ := by
    rintro hu
    obtain ⟨x | z, hw, heq⟩ := Finset.mem_image.mp hu
    · have hv_in : v ∈ removedVerts hconn hmin hthree hnocyc hv := by
        rw [removedVerts_def, mem_deletedSubVerts]
        exact Or.inl rfl
      exact x.2
        ((congrArg (· ∈ removedVerts hconn hmin hthree hnocyc hv) (heq : x.1 = v)).mpr hv_in)
    · exact hnot_inr z hw
  have hssub : TR.image φ ⊂ TG :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hv_notMem (h ▸ hv_mem)⟩
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_lt_card hssub

private noncomputable def linkPrefixWalk (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    {Λ : SimpleGraph (Fin d)} (ℓ : LinkIdx Λ) :
    (n : ℕ) → (hn : n ≤ linkLen hconn hmin hthree hnocyc hv idx ℓ) →
      {w : (replacementGraph hconn hmin hthree hnocyc hv idx Λ).Walk
          (linkVert hconn hmin hthree hnocyc hv idx ℓ 0)
          (linkVert hconn hmin hthree hnocyc hv idx ℓ n) // w.length = n}
  | 0, _ => ⟨.nil, rfl⟩
  | n + 1, hn =>
      let prev := linkPrefixWalk hconn hmin hthree hnocyc hv idx ℓ n (by omega)
      have hadj := linkVert_adj_succ hconn hmin hthree hnocyc hv idx ℓ (r := n) (by omega)
      ⟨prev.1.append hadj.toWalk, by simp [prev.2]⟩

/-- Every edge `Λ.Adj i j` in the link graph determines a walk in `replacementGraph` of length
`t_i + t_j` between `Sum.inl (oldEnd ... i)` and `Sum.inl (oldEnd ... j)`. -/
theorem exists_walk_replacementGraph_of_adj (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    {Λ : SimpleGraph (Fin d)} {i j : Fin d} (hadj : Λ.Adj i j) :
    ∃ w : (replacementGraph hconn hmin hthree hnocyc hv idx Λ).Walk
        (Sum.inl (oldEnd hconn hmin hthree hnocyc hv idx i))
        (Sum.inl (oldEnd hconn hmin hthree hnocyc hv idx j)),
      w.length =
        incidentLen hconn hmin hthree hnocyc hv (idx i) +
          incidentLen hconn hmin hthree hnocyc hv (idx j) := by
  have hne : i ≠ j := Λ.ne_of_adj hadj
  rcases lt_or_gt_of_ne hne with hij | hji
  · let ℓ : LinkIdx Λ := ⟨(i, j), hij, hadj⟩
    obtain ⟨w, hw⟩ := linkPrefixWalk hconn hmin hthree hnocyc hv idx ℓ
      (linkLen hconn hmin hthree hnocyc hv idx ℓ) le_rfl
    refine ⟨w.copy (linkVert_zero hconn hmin hthree hnocyc hv idx ℓ)
      (linkVert_end hconn hmin hthree hnocyc hv idx ℓ), ?_⟩
    rw [Walk.length_copy, hw, linkLen_def]
  · let ℓ : LinkIdx Λ := ⟨(j, i), hji, hadj.symm⟩
    obtain ⟨w, hw⟩ := linkPrefixWalk hconn hmin hthree hnocyc hv idx ℓ
      (linkLen hconn hmin hthree hnocyc hv idx ℓ) le_rfl
    refine ⟨(w.copy (linkVert_zero hconn hmin hthree hnocyc hv idx ℓ)
      (linkVert_end hconn hmin hthree hnocyc hv idx ℓ)).reverse, ?_⟩
    rw [Walk.length_reverse, Walk.length_copy, hw, linkLen_def, Nat.add_comm]

/-- Any `(2k + 1 : k)`-coloring of `replacementGraph` (`1 ≤ k`) makes the endpoint colors of every
link `Λ.Adj i j` `(t_i + t_j)`-compatible. -/
theorem replacementGraph_hom_isThreadCompatible (hconn : G.Connected)
    (hmin : ∀ w, 2 ≤ G.degree w) (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    {Λ : SimpleGraph (Fin d)} {k : ℕ} (hk : 1 ≤ k)
    (c : replacementGraph hconn hmin hthree hnocyc hv idx Λ →g kneserGraph (Fin (2 * k + 1)) k)
    {i j : Fin d} (hadj : Λ.Adj i j) :
    IsThreadCompatible k
      (incidentLen hconn hmin hthree hnocyc hv (idx i) +
        incidentLen hconn hmin hthree hnocyc hv (idx j))
      (c (Sum.inl (oldEnd hconn hmin hthree hnocyc hv idx i)))
      (c (Sum.inl (oldEnd hconn hmin hthree hnocyc hv idx j))) := by
  obtain ⟨w, hw⟩ := exists_walk_replacementGraph_of_adj hconn hmin hthree hnocyc hv idx hadj
  rw [← hw]
  exact walk_isThreadCompatible_of_hom_kneserGraph w hk c

private lemma exists_inl_mem_support_of_isCycle (hconn : G.Connected)
    (hmin : ∀ w, 2 ≤ G.degree w) (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    {Λ : SimpleGraph (Fin d)} {a : ReplVert hconn hmin hthree hnocyc hv idx Λ}
    {w₀ : (replacementGraph hconn hmin hthree hnocyc hv idx Λ).Walk a a} (hc : w₀.IsCycle) :
    ∃ x₀ : OldVert hconn hmin hthree hnocyc hv, Sum.inl x₀ ∈ w₀.support := by
  classical
  by_contra hnone
  push Not at hnone
  have hinr : ∀ u ∈ w₀.support,
      ∃ z : FreshVert hconn hmin hthree hnocyc hv idx Λ, u = Sum.inr z := by
    rintro (x | z) hu
    · exact False.elim (hnone x hu)
    · exact ⟨z, rfl⟩
  obtain ⟨z₀, ha_eq⟩ := hinr a w₀.start_mem_support
  let Scyc : Finset (FreshVert hconn hmin hthree hnocyc hv idx Λ) :=
    Finset.univ.filter fun z ↦ Sum.inr z ∈ w₀.support
  have hScyc : Scyc.Nonempty :=
    ⟨z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_eq ▸ w₀.start_mem_support⟩⟩
  obtain ⟨zmin, hzmin_mem, hzmin_le⟩ :=
    Finset.exists_min_image Scyc (fun z ↦ z.2.1) hScyc
  have hzmin_supp : Sum.inr zmin ∈ w₀.support := (Finset.mem_filter.mp hzmin_mem).2
  let c₁ := w₀.rotate (Sum.inr zmin) hzmin_supp
  have hc₁ : c₁.IsCycle := hc.rotate hzmin_supp
  have h3 : 3 ≤ c₁.length := hc₁.three_le_length
  let u₁ := c₁.getVert 1
  let u₂ := c₁.getVert (c₁.length - 1)
  have hu₁_adj : (replacementGraph hconn hmin hthree hnocyc hv idx Λ).Adj (Sum.inr zmin) u₁ := by
    simpa [u₁] using (walk_adj_getVert_succ_and_mem_edges c₁ (j := 0) (by omega)).1
  have hu₂_adj : (replacementGraph hconn hmin hthree hnocyc hv idx Λ).Adj (Sum.inr zmin) u₂ := by
    have hadj := (walk_adj_getVert_succ_and_mem_edges c₁ (j := c₁.length - 1) (by omega)).1
    have hlast : c₁.length - 1 + 1 = c₁.length := by omega
    rw [hlast, Walk.getVert_length] at hadj
    exact hadj.symm
  have hu₁_ne_u₂ : u₁ ≠ u₂ := by
    intro heq
    have hnodup : c₁.support.tail.Nodup := hc₁.support_nodup
    have hlen_supp : c₁.support.length = c₁.length + 1 := Walk.length_support c₁
    have hlen_tail : c₁.support.tail.length = c₁.length := by simp [hlen_supp]
    have hget1 : c₁.support.tail[0]'(by omega) = u₁ := by
      simp only [List.getElem_tail, zero_add, Walk.support_getElem_eq_getVert, u₁]
    have hget2 : c₁.support.tail[c₁.length - 2]'(by omega) = u₂ := by
      have hidx : c₁.length - 2 + 1 = c₁.length - 1 := by omega
      simp only [List.getElem_tail, hidx, Walk.support_getElem_eq_getVert, u₂]
    have hinj := hnodup.getElem_inj_iff.mp (hget1.trans (heq.trans hget2.symm))
    omega
  have hu₁_supp : u₁ ∈ w₀.support :=
    (Walk.mem_support_rotate_iff w₀ (Sum.inr zmin) hzmin_supp).mp (c₁.getVert_mem_support 1)
  have hu₂_supp : u₂ ∈ w₀.support :=
    (Walk.mem_support_rotate_iff w₀ (Sum.inr zmin) hzmin_supp).mp
      (c₁.getVert_mem_support (c₁.length - 1))
  obtain ⟨z₁, hz₁_eq⟩ := hinr u₁ hu₁_supp
  obtain ⟨z₂, hz₂_eq⟩ := hinr u₂ hu₂_supp
  have hz₁_min : zmin.2.1 ≤ z₁.2.1 :=
    hzmin_le z₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₁_eq ▸ hu₁_supp⟩)
  have hz₂_min : zmin.2.1 ≤ z₂.2.1 :=
    hzmin_le z₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₂_eq ▸ hu₂_supp⟩)
  rw [hz₁_eq, replacementGraph_adj_inr_inr] at hu₁_adj
  rw [hz₂_eq, replacementGraph_adj_inr_inr] at hu₂_adj
  have hz₁_val : z₁.2.1 = zmin.2.1 + 1 := by omega
  have hz₂_val : z₂.2.1 = zmin.2.1 + 1 := by omega
  have hz_eq : z₁ = z₂ := by
    rcases z₁ with ⟨ℓ₁, m₁⟩
    rcases z₂ with ⟨ℓ₂, m₂⟩
    have hℓ : ℓ₁ = ℓ₂ := hu₁_adj.1.symm.trans hu₂_adj.1
    subst hℓ
    exact congrArg (Sigma.mk ℓ₁) (Fin.ext (hz₁_val.trans hz₂_val.symm))
  exact hu₁_ne_u₂ (hz₁_eq.trans (congrArg Sum.inr hz_eq |>.trans hz₂_eq.symm))

private lemma forced_forward_suffix (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    {Λ : SimpleGraph (Fin d)} (ℓ : LinkIdx Λ)
    {y : OldVert hconn hmin hthree hnocyc hv} :
    ∀ (drem k : ℕ), k + drem = linkLen hconn hmin hthree hnocyc hv idx ℓ → 1 ≤ k →
      ∀ (r : (replacementGraph hconn hmin hthree hnocyc hv idx Λ).Walk
          (linkVert hconn hmin hthree hnocyc hv idx ℓ k) (Sum.inl y))
        (hprev : (replacementGraph hconn hmin hthree hnocyc hv idx Λ).Adj
          (linkVert hconn hmin hthree hnocyc hv idx ℓ (k - 1))
          (linkVert hconn hmin hthree hnocyc hv idx ℓ k)),
        (Walk.cons hprev r).edges.Nodup →
        ∃ r_end : (replacementGraph hconn hmin hthree hnocyc hv idx Λ).Walk
            (linkVert hconn hmin hthree hnocyc hv idx ℓ
              (linkLen hconn hmin hthree hnocyc hv idx ℓ)) (Sum.inl y),
          r_end.edges.Nodup ∧ r.length = drem + r_end.length
  | 0, k, hkd, _, r, _, hnodup => by
      rw [add_zero] at hkd
      subst hkd
      exact ⟨r, (List.nodup_cons.mp hnodup).2, (zero_add _).symm⟩
  | drem + 1, k, hkd, hk1, r, hprev, hnodup => by
      have hkl : k < linkLen hconn hmin hthree hnocyc hv idx ℓ := by omega
      have hlink_inr : linkVert hconn hmin hthree hnocyc hv idx ℓ k =
          Sum.inr ⟨ℓ, ⟨k - 1, by omega⟩⟩ :=
        linkVert_internal hconn hmin hthree hnocyc hv idx ℓ (by omega) hkl
      generalize hu₀ : linkVert hconn hmin hthree hnocyc hv idx ℓ k = u₀ at r hprev hnodup
      cases r with
      | nil =>
          exact absurd (hlink_inr.symm.trans hu₀) (by simp)
      | @cons _ u _ hnext r₁ =>
          subst hu₀
          have hnodup' := List.nodup_cons.mp hnodup
          have hadj_iff : u = linkVert hconn hmin hthree hnocyc hv idx ℓ (k - 1) ∨
              u = linkVert hconn hmin hthree hnocyc hv idx ℓ (k + 1) := by
            have hnext' : (replacementGraph hconn hmin hthree hnocyc hv idx Λ).Adj
                (Sum.inr ⟨ℓ, ⟨k - 1, by omega⟩⟩) u := hlink_inr ▸ hnext
            have hiff := (adj_inr_iff_eq_linkVert hconn hmin hthree hnocyc hv idx ℓ
              ⟨k - 1, by omega⟩ u).mp hnext'
            have hk_add : k - 1 + 2 = k + 1 := by omega
            rwa [hk_add] at hiff
          rcases hadj_iff with rfl | rfl
          · exfalso
            refine hnodup'.1 ?_
            simp [Sym2.eq_swap]
          · have hprev' : (replacementGraph hconn hmin hthree hnocyc hv idx Λ).Adj
                (linkVert hconn hmin hthree hnocyc hv idx ℓ ((k + 1) - 1))
                (linkVert hconn hmin hthree hnocyc hv idx ℓ (k + 1)) := hnext
            obtain ⟨r_end, hrend_nodup, hrend_len⟩ :=
              forced_forward_suffix hconn hmin hthree hnocyc hv idx ℓ drem (k + 1)
                (by omega) (by omega) r₁ hprev' hnodup'.2
            refine ⟨r_end, hrend_nodup, ?_⟩
            rw [Walk.length_cons, hrend_len]
            omega

private lemma forced_backward_suffix (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    {Λ : SimpleGraph (Fin d)} (ℓ : LinkIdx Λ)
    {y : OldVert hconn hmin hthree hnocyc hv} :
    ∀ (k : ℕ), k < linkLen hconn hmin hthree hnocyc hv idx ℓ →
      ∀ (r : (replacementGraph hconn hmin hthree hnocyc hv idx Λ).Walk
          (linkVert hconn hmin hthree hnocyc hv idx ℓ k) (Sum.inl y))
        (hprev : (replacementGraph hconn hmin hthree hnocyc hv idx Λ).Adj
          (linkVert hconn hmin hthree hnocyc hv idx ℓ (k + 1))
          (linkVert hconn hmin hthree hnocyc hv idx ℓ k)),
        (Walk.cons hprev r).edges.Nodup →
        ∃ r_end : (replacementGraph hconn hmin hthree hnocyc hv idx Λ).Walk
            (linkVert hconn hmin hthree hnocyc hv idx ℓ 0) (Sum.inl y),
          r_end.edges.Nodup ∧ r.length = k + r_end.length
  | 0, _, r, _, hnodup =>
      ⟨r, (List.nodup_cons.mp hnodup).2, (zero_add _).symm⟩
  | k + 1, hkl, r, hprev, hnodup => by
      have hlink_inr : linkVert hconn hmin hthree hnocyc hv idx ℓ (k + 1) =
          Sum.inr ⟨ℓ, ⟨k, by omega⟩⟩ :=
        linkVert_internal hconn hmin hthree hnocyc hv idx ℓ (by omega) hkl
      generalize hu₀ : linkVert hconn hmin hthree hnocyc hv idx ℓ (k + 1) = u₀ at r hprev hnodup
      cases r with
      | nil =>
          exact absurd (hlink_inr.symm.trans hu₀) (by simp)
      | @cons _ u _ hnext r₁ =>
          subst hu₀
          have hnodup' := List.nodup_cons.mp hnodup
          have hadj_iff : u = linkVert hconn hmin hthree hnocyc hv idx ℓ k ∨
              u = linkVert hconn hmin hthree hnocyc hv idx ℓ (k + 2) := by
            have hnext' : (replacementGraph hconn hmin hthree hnocyc hv idx Λ).Adj
                (Sum.inr ⟨ℓ, ⟨k, by omega⟩⟩) u := hlink_inr ▸ hnext
            exact (adj_inr_iff_eq_linkVert hconn hmin hthree hnocyc hv idx ℓ
              ⟨k, by omega⟩ u).mp hnext'
          rcases hadj_iff with rfl | rfl
          · obtain ⟨r_end, hrend_nodup, hrend_len⟩ :=
              forced_backward_suffix hconn hmin hthree hnocyc hv idx ℓ k
                (by omega) r₁ hnext hnodup'.2
            refine ⟨r_end, hrend_nodup, ?_⟩
            rw [Walk.length_cons, hrend_len]
            omega
          · exfalso
            refine hnodup'.1 ?_
            simp [Sym2.eq_swap]

private lemma lift_trail_to_oldGraph (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    {Λ : SimpleGraph (Fin d)} :
    ∀ (n : ℕ) {x y : OldVert hconn hmin hthree hnocyc hv}
      (p : (replacementGraph hconn hmin hthree hnocyc hv idx Λ).Walk (Sum.inl x) (Sum.inl y)),
      p.length = n → p.edges.Nodup →
      ∃ p' : G.Walk x.1 y.1, p'.length = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y p hp_len hp_nodup
    cases p with
    | nil =>
        subst hp_len
        exact ⟨.nil, rfl⟩
    | @cons _ u _ hadj q =>
        rcases u with z | ⟨ℓ, m⟩
        · have hq_nodup : q.edges.Nodup := (List.nodup_cons.mp hp_nodup).2
          have hq_lt : q.length < n := by rw [← hp_len, Walk.length_cons]; omega
          obtain ⟨q', hq'⟩ := ih q.length hq_lt q rfl hq_nodup
          have hadj' : G.Adj x.1 z.1 :=
            (replacementGraph_adj_inl_inl hconn hmin hthree hnocyc hv idx Λ x z).mp hadj
          exact ⟨Walk.cons hadj' q', by rw [Walk.length_cons, hq', ← hp_len, Walk.length_cons]⟩
        · have h2 := two_le_linkLen hconn hmin hthree hnocyc hv idx ℓ
          have hadj_or :=
            (replacementGraph_adj_inl_inr hconn hmin hthree hnocyc hv idx Λ x ⟨ℓ, m⟩).mp hadj
          dsimp only at hadj_or
          rcases hadj_or with ⟨hm0, rfl⟩ | ⟨hml, rfl⟩
          · have hl0 : Sum.inl (oldEnd hconn hmin hthree hnocyc hv idx ℓ.1.1) =
                linkVert hconn hmin hthree hnocyc hv idx ℓ (1 - 1) :=
              (linkVert_zero hconn hmin hthree hnocyc hv idx ℓ).symm
            have hl1 : Sum.inr ⟨ℓ, m⟩ = linkVert hconn hmin hthree hnocyc hv idx ℓ 1 := by
              rw [← linkVert_succ_fin hconn hmin hthree hnocyc hv idx ℓ m, hm0]
            let q₁ := q.copy hl1 rfl
            have hadj₁ : (replacementGraph hconn hmin hthree hnocyc hv idx Λ).Adj
                (linkVert hconn hmin hthree hnocyc hv idx ℓ (1 - 1))
                (linkVert hconn hmin hthree hnocyc hv idx ℓ 1) :=
              linkVert_adj_succ hconn hmin hthree hnocyc hv idx ℓ (by omega)
            have hhead :
                s(linkVert hconn hmin hthree hnocyc hv idx ℓ (1 - 1),
                    linkVert hconn hmin hthree hnocyc hv idx ℓ 1) =
                  s(Sum.inl (oldEnd hconn hmin hthree hnocyc hv idx ℓ.1.1), Sum.inr ⟨ℓ, m⟩) := by
              rw [hl0, hl1]
            have heq_edges : (Walk.cons hadj₁ q₁).edges = (Walk.cons hadj q).edges := by
              rw [Walk.edges_cons, Walk.edges_cons, Walk.edges_copy, hhead]
            have hnodup₁ : (Walk.cons hadj₁ q₁).edges.Nodup := heq_edges ▸ hp_nodup
            have hq₁_len : q₁.length = q.length := Walk.length_copy q hl1 rfl
            obtain ⟨r_end, hrend_nodup, hrend_len⟩ :=
              forced_forward_suffix hconn hmin hthree hnocyc hv idx ℓ
                (linkLen hconn hmin hthree hnocyc hv idx ℓ - 1) 1
                (by omega) le_rfl q₁ hadj₁ hnodup₁
            let r_end' := r_end.copy (linkVert_end hconn hmin hthree hnocyc hv idx ℓ) rfl
            have hrend_nodup' : r_end'.edges.Nodup := by
              simpa [r_end', Walk.edges_copy] using hrend_nodup
            have hlt : r_end'.length < n := by
              rw [Walk.length_copy, ← hp_len, Walk.length_cons, ← hq₁_len, hrend_len]
              omega
            obtain ⟨p_rem, hprem_len⟩ := ih r_end'.length hlt r_end' rfl hrend_nodup'
            let p_rem' :=
              p_rem.copy (oldEnd_val hconn hmin hthree hnocyc hv idx ℓ.1.2) rfl
            let arm := (incidentWalk hconn hmin hthree hnocyc hv (idx ℓ.1.1)).reverse.append
              (incidentWalk hconn hmin hthree hnocyc hv (idx ℓ.1.2))
            refine ⟨(arm.append p_rem').copy
              (oldEnd_val hconn hmin hthree hnocyc hv idx ℓ.1.1).symm rfl, ?_⟩
            rw [Walk.length_copy, Walk.length_append, Walk.length_append, Walk.length_reverse,
              Walk.length_copy, ← incidentLen_def, ← incidentLen_def, ← linkLen_def, hprem_len,
              Walk.length_copy, ← hp_len, Walk.length_cons, ← hq₁_len, hrend_len]
            omega
          · have hm_lt := m.isLt
            let k₀ := linkLen hconn hmin hthree hnocyc hv idx ℓ - 1
            have hlL : Sum.inl (oldEnd hconn hmin hthree hnocyc hv idx ℓ.1.2) =
                linkVert hconn hmin hthree hnocyc hv idx ℓ (k₀ + 1) := by
              have hkL : k₀ + 1 = linkLen hconn hmin hthree hnocyc hv idx ℓ := by omega
              rw [hkL, linkVert_end]
            have hlk : Sum.inr ⟨ℓ, m⟩ = linkVert hconn hmin hthree hnocyc hv idx ℓ k₀ := by
              rw [← linkVert_succ_fin hconn hmin hthree hnocyc hv idx ℓ m, hml]
            let q₁ := q.copy hlk rfl
            have hadj₁ : (replacementGraph hconn hmin hthree hnocyc hv idx Λ).Adj
                (linkVert hconn hmin hthree hnocyc hv idx ℓ (k₀ + 1))
                (linkVert hconn hmin hthree hnocyc hv idx ℓ k₀) :=
              (linkVert_adj_succ hconn hmin hthree hnocyc hv idx ℓ (r := k₀) (by omega)).symm
            have hhead :
                s(linkVert hconn hmin hthree hnocyc hv idx ℓ (k₀ + 1),
                    linkVert hconn hmin hthree hnocyc hv idx ℓ k₀) =
                  s(Sum.inl (oldEnd hconn hmin hthree hnocyc hv idx ℓ.1.2), Sum.inr ⟨ℓ, m⟩) := by
              rw [hlL, hlk]
            have heq_edges : (Walk.cons hadj₁ q₁).edges = (Walk.cons hadj q).edges := by
              rw [Walk.edges_cons, Walk.edges_cons, Walk.edges_copy, hhead]
            have hnodup₁ : (Walk.cons hadj₁ q₁).edges.Nodup := heq_edges ▸ hp_nodup
            have hq₁_len : q₁.length = q.length := Walk.length_copy q hlk rfl
            obtain ⟨r_end, hrend_nodup, hrend_len⟩ :=
              forced_backward_suffix hconn hmin hthree hnocyc hv idx ℓ k₀
                (by omega) q₁ hadj₁ hnodup₁
            let r_end' := r_end.copy (linkVert_zero hconn hmin hthree hnocyc hv idx ℓ) rfl
            have hrend_nodup' : r_end'.edges.Nodup := by
              simpa [r_end', Walk.edges_copy] using hrend_nodup
            have hlt : r_end'.length < n := by
              rw [Walk.length_copy, ← hp_len, Walk.length_cons, ← hq₁_len, hrend_len]
              omega
            obtain ⟨p_rem, hprem_len⟩ := ih r_end'.length hlt r_end' rfl hrend_nodup'
            let p_rem' :=
              p_rem.copy (oldEnd_val hconn hmin hthree hnocyc hv idx ℓ.1.1) rfl
            let arm := (incidentWalk hconn hmin hthree hnocyc hv (idx ℓ.1.2)).reverse.append
              (incidentWalk hconn hmin hthree hnocyc hv (idx ℓ.1.1))
            refine ⟨(arm.append p_rem').copy
              (oldEnd_val hconn hmin hthree hnocyc hv idx ℓ.1.2).symm rfl, ?_⟩
            have harm_len : arm.length = linkLen hconn hmin hthree hnocyc hv idx ℓ := by
              rw [Walk.length_append, Walk.length_reverse, ← incidentLen_def, ← incidentLen_def,
                linkLen_def, Nat.add_comm]
            rw [Walk.length_copy, Walk.length_append, harm_len, Walk.length_copy, hprem_len,
              Walk.length_copy, ← hp_len, Walk.length_cons, ← hq₁_len, hrend_len]
            omega

/-- **Odd-girth preservation**: for every link graph `Λ`, the extended odd girth of
`replacementGraph` is at least `G.eoddGirth`. -/
theorem eoddGirth_le_replacementGraph (hconn : G.Connected) (hmin : ∀ w, 2 ≤ G.degree w)
    (hthree : ∃ w, 3 ≤ G.degree w) (hnocyc : ¬ HasPendentCycle G)
    {v : V} (hv : 3 ≤ G.degree v) {d : ℕ} (idx : Fin d ≃ G.neighborFinset v)
    (Λ : SimpleGraph (Fin d)) :
    G.eoddGirth ≤ (replacementGraph hconn hmin hthree hnocyc hv idx Λ).eoddGirth := by
  rw [le_eoddGirth]
  intro a w₀ hc hodd
  obtain ⟨x₀, hx₀⟩ :=
    exists_inl_mem_support_of_isCycle hconn hmin hthree hnocyc hv idx hc
  let c₀ := w₀.rotate (Sum.inl x₀) hx₀
  have hc₀_nodup : c₀.edges.Nodup := (hc.rotate hx₀).isTrail.edges_nodup
  have hc₀_len : c₀.length = w₀.length := Walk.length_rotate w₀ (Sum.inl x₀) hx₀
  obtain ⟨p', hp'_len⟩ :=
    lift_trail_to_oldGraph hconn hmin hthree hnocyc hv idx w₀.length c₀ hc₀_len hc₀_nodup
  have hodd' : Odd p'.length := hp'_len ▸ hodd
  simpa [hp'_len] using p'.eoddGirth_le_length_of_odd hodd'

end UniversalProperties

end Papers.arxiv_2608_15257
