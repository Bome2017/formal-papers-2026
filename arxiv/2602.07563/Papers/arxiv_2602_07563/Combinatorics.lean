module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Wästlund, "Moment generating
   functions in combinatorial optimization: Bipartite matching", arXiv:2602.07563 (v1),
   https://arxiv.org/abs/2602.07563. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Bipartite and Extended Ghost Matchings: Definitions, Locality, and Nesting

This module develops the foundational deterministic combinatorics of minimum-cost bipartite
$k$-matchings and extended ghost $k$-matchings in Lean with standard axioms for
`arXiv:2602.07563v1`.

On a complete bipartite graph with vertex sets $A$ and $B$, an ordinary $k$-matching is a set of
$k$ edges sharing no endpoints. Extending $A$ by a ghost vertex $g$ (modeled as `none` in
`Option A`) yields the extended matching problem on $(A + g, B)$, where vertices of $A$ and $B$
have degree at most $1$ while the ghost vertex $g$ may be incident to any number of edges.
Ghost-cloning locality, outside-column optimality, ghost nesting, and piecewise-linear dependence
on the last ghost edge cost are proved in `Papers.arxiv_2602_07563.GhostCombinatorics`.

## Main declarations

- `Papers.arxiv_2602_07563.IsBipartiteKMatching`, `Papers.arxiv_2602_07563.matchedLeft`,
  `Papers.arxiv_2602_07563.matchedRight`, `Papers.arxiv_2602_07563.bipartiteKMatchings`:
  ordinary $k$-matchings on $A \times B$, matched vertex sets, and nonemptiness criterion.
- `Papers.arxiv_2602_07563.bipartiteKMatchingSubgraphEquiv`,
  `Papers.arxiv_2602_07563.isBipartiteKMatching_iff_exists_isMatching`: canonical equivalence
  between `IsBipartiteKMatching k M` and $k$-edge `SimpleGraph.Subgraph.IsMatching` on
  `completeBipartiteGraph A B`.
- `Papers.arxiv_2602_07563.card_perfectMatchings_fin`,
  `Papers.arxiv_2602_07563.card_perfectMatchings_three`: $n!$ perfect matchings on $K_{n,n}$
  ($3! = 6$).
- `Papers.arxiv_2602_07563.matchingCost`, `Papers.arxiv_2602_07563.minBipartiteMatchingCost`:
  total edge cost and minimum bipartite $k$-matching cost with attainment and bounds.
- `Papers.arxiv_2602_07563.IsGhostKMatching`, `Papers.arxiv_2602_07563.matchedOrdinary`,
  `Papers.arxiv_2602_07563.ghostEdgeSet`, `Papers.arxiv_2602_07563.ghostMatchedB`,
  `Papers.arxiv_2602_07563.ghostKMatchings`, `Papers.arxiv_2602_07563.minGhostMatchingCost`:
  extended ghost $k$-matchings on `Option A × B` and minimum ghost matching costs.
- `Papers.arxiv_2602_07563.exists_cheaper_isBipartiteKMatching_local`: locality for ordinary
  bipartite $k$-matchings via alternating-component switching.
- `Papers.arxiv_2602_07563.exists_minCost_isBipartiteKMatching_nesting`: nesting of minimum-cost
  ordinary bipartite matchings between $(A, B - b_0)$ and $(A, B)$.

## Source correspondence

- `\label{F:matchings}` (`Moments1.tex`, lines 51–133): `card_perfectMatchings_fin`,
  `card_perfectMatchings_three`.
- `\label{S:bipartiteMatching}` (`Moments1.tex`, lines 5429–5434): `IsBipartiteKMatching`,
  `bipartiteKMatchings`, `bipartiteKMatchingSubgraphEquiv`, `matchingCost`,
  `minBipartiteMatchingCost`.
- `\label{S:ghost}` (`Moments1.tex`, lines 5435–5444): `IsGhostKMatching`, `matchedOrdinary`,
  `ghostEdgeSet`, `ghostMatchedB`, `ghostKMatchings`, `minGhostMatchingCost`.
- `\label{L:locality}` (`Moments1.tex`, lines 5884–5890):
  `exists_cheaper_isBipartiteKMatching_local`.
- `\label{L:nesting}` (`Moments1.tex`, lines 5894–5910):
  `exists_minCost_isBipartiteKMatching_nesting`.

## Formalization Notes

None in this module; see `Papers.arxiv_2602_07563.GhostCombinatorics` for
`\label{L:ghostLocality}`.
-/

public section

namespace Papers.arxiv_2602_07563

/-! ### Section 1: Ordinary Bipartite $k$-Matchings and `SimpleGraph` Bridge -/

section OrdinaryBipartite

/-- An ordinary bipartite $k$-matching between vertex types `A` and `B` is a finite set `M` of `k`
edges in `A × B` such that no two distinct edges in `M` share a left or right endpoint. -/
def IsBipartiteKMatching {A B : Type*} (k : ℕ) (M : Finset (A × B)) : Prop :=
  M.card = k ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁ = e₂) ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂)

/-- Definitional unfolding of `IsBipartiteKMatching`. -/
theorem isBipartiteKMatching_def {A B : Type*} (k : ℕ) (M : Finset (A × B)) :
    IsBipartiteKMatching k M ↔
      M.card = k ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁ = e₂) ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂) := by rfl

@[simp, grind =]
theorem isBipartiteKMatching_iff {A B : Type*} (k : ℕ) (M : Finset (A × B)) :
    IsBipartiteKMatching k M ↔
      M.card = k ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁ = e₂) ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂) := by rfl

theorem isBipartiteKMatching_empty {A B : Type*} :
    IsBipartiteKMatching 0 (∅ : Finset (A × B)) := by simp

/-- Any subset `N` of a bipartite matching `M` is a bipartite `#N`-matching. -/
theorem IsBipartiteKMatching.subset {A B : Type*} {k : ℕ} {M N : Finset (A × B)}
    (hM : IsBipartiteKMatching k M) (hNM : N ⊆ M) :
    IsBipartiteKMatching N.card N :=
  ⟨rfl, fun e₁ he₁ e₂ he₂ h ↦ hM.2.1 e₁ (hNM he₁) e₂ (hNM he₂) h,
    fun e₁ he₁ e₂ he₂ h ↦ hM.2.2 e₁ (hNM he₁) e₂ (hNM he₂) h⟩

/-- The finite set of left vertices in `A` incident to an edge of `M`. -/
def matchedLeft {A B : Type*} [DecidableEq A] (M : Finset (A × B)) : Finset A :=
  M.image Prod.fst

/-- The finite set of right vertices in `B` incident to an edge of `M`. -/
def matchedRight {A B : Type*} [DecidableEq B] (M : Finset (A × B)) : Finset B :=
  M.image Prod.snd

@[simp, grind =]
theorem mem_matchedLeft {A B : Type*} [DecidableEq A] {M : Finset (A × B)} {a : A} :
    a ∈ matchedLeft M ↔ ∃ b, (a, b) ∈ M := by simp [matchedLeft, Prod.exists]

@[simp, grind =]
theorem mem_matchedRight {A B : Type*} [DecidableEq B] {M : Finset (A × B)} {b : B} :
    b ∈ matchedRight M ↔ ∃ a, (a, b) ∈ M := by simp [matchedRight, Prod.exists]

@[simp]
theorem matchedLeft_empty {A B : Type*} [DecidableEq A] :
    matchedLeft (∅ : Finset (A × B)) = ∅ := by simp [matchedLeft]

@[simp]
theorem matchedRight_empty {A B : Type*} [DecidableEq B] :
    matchedRight (∅ : Finset (A × B)) = ∅ := by simp [matchedRight]

/-- An ordinary bipartite $k$-matching saturates `k` distinct left vertices. -/
theorem IsBipartiteKMatching.card_matchedLeft {A B : Type*} [DecidableEq A] {k : ℕ}
    {M : Finset (A × B)} (hM : IsBipartiteKMatching k M) :
    (matchedLeft M).card = k :=
  (Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ h ↦ hM.2.1 e₁ he₁ e₂ he₂ h).trans hM.1

/-- An ordinary bipartite $k$-matching saturates `k` distinct right vertices. -/
theorem IsBipartiteKMatching.card_matchedRight {A B : Type*} [DecidableEq B] {k : ℕ}
    {M : Finset (A × B)} (hM : IsBipartiteKMatching k M) :
    (matchedRight M).card = k :=
  (Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ h ↦ hM.2.2 e₁ he₁ e₂ he₂ h).trans hM.1

/-- Decidability of `IsBipartiteKMatching k M` when `A` and `B` have decidable equality. -/
instance instDecidableIsBipartiteKMatching {A B : Type*} [DecidableEq A] [DecidableEq B]
    (k : ℕ) (M : Finset (A × B)) : Decidable (IsBipartiteKMatching k M) :=
  decidable_of_iff' _ (isBipartiteKMatching_def k M)

/-- The finite set of all ordinary bipartite $k$-matchings between finite types `A` and `B`. -/
def bipartiteKMatchings (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (k : ℕ) : Finset (Finset (A × B)) :=
  Finset.univ.filter (IsBipartiteKMatching k)

@[simp, grind =]
theorem mem_bipartiteKMatchings {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] {k : ℕ} {M : Finset (A × B)} :
    M ∈ bipartiteKMatchings A B k ↔ IsBipartiteKMatching k M := by simp [bipartiteKMatchings]

/-- A bipartite $k$-matching between finite types `A` and `B` exists if and only if
`k ≤ min (Fintype.card A) (Fintype.card B)`. -/
theorem bipartiteKMatchings_nonempty_iff {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] {k : ℕ} :
    (bipartiteKMatchings A B k).Nonempty ↔ k ≤ min (Fintype.card A) (Fintype.card B) := by
  constructor
  · rintro ⟨M, hM⟩
    rw [mem_bipartiteKMatchings] at hM
    exact le_min (hM.card_matchedLeft ▸ Finset.card_le_univ _)
      (hM.card_matchedRight ▸ Finset.card_le_univ _)
  · intro hk
    rw [le_min_iff] at hk
    let eA : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
    let eB : B ≃ Fin (Fintype.card B) := Fintype.equivFin B
    let f : Fin k ↪ A × B :=
      ⟨fun i ↦ (eA.symm (Fin.castLE hk.1 i), eB.symm (Fin.castLE hk.2 i)), fun _ _ h ↦
        Fin.castLE_injective hk.1 (eA.symm.injective (congrArg Prod.fst h))⟩
    refine ⟨Finset.univ.map f, ?_⟩
    rw [mem_bipartiteKMatchings, isBipartiteKMatching_iff]
    refine ⟨by simp, fun e₁ he₁ e₂ he₂ h1 ↦ ?_, fun e₁ he₁ e₂ he₂ h2 ↦ ?_⟩
    · rcases Finset.mem_map.mp he₁ with ⟨i, -, rfl⟩
      rcases Finset.mem_map.mp he₂ with ⟨j, -, rfl⟩
      rw [Fin.castLE_injective hk.1 (eA.symm.injective h1)]
    · rcases Finset.mem_map.mp he₁ with ⟨i, -, rfl⟩
      rcases Finset.mem_map.mp he₂ with ⟨j, -, rfl⟩
      rw [Fin.castLE_injective hk.2 (eB.symm.injective h2)]

private lemma bipEdgeMap_injective {A B : Type*} :
    Function.Injective (fun e : A × B ↦ s(Sum.inl e.1, Sum.inr e.2)) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  simp only [Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk, Prod.mk.injEq, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, and_self] at h
  exact h.elim (fun ⟨rfl, rfl⟩ ↦ rfl) False.elim

/-- Subgraph of `completeBipartiteGraph A B` induced by an edge set `M : Finset (A × B)`. -/
def toCompleteBipartiteSubgraph {A B : Type*} (M : Finset (A × B)) :
    (completeBipartiteGraph A B).Subgraph where
  verts := {v | (∃ a b, (a, b) ∈ M ∧ v = Sum.inl a) ∨ (∃ a b, (a, b) ∈ M ∧ v = Sum.inr b)}
  Adj u v :=
    (∃ a b, (a, b) ∈ M ∧ u = Sum.inl a ∧ v = Sum.inr b) ∨
      (∃ a b, (a, b) ∈ M ∧ u = Sum.inr b ∧ v = Sum.inl a)
  adj_sub := by rintro _ _ (⟨_, _, -, rfl, rfl⟩ | ⟨_, _, -, rfl, rfl⟩) <;> simp
  edge_vert := by
    rintro _ _ (⟨a, b, h, rfl, rfl⟩ | ⟨a, b, h, rfl, rfl⟩)
    · exact Or.inl ⟨a, b, h, rfl⟩
    · exact Or.inr ⟨a, b, h, rfl⟩
  symm := ⟨by
    rintro _ _ (⟨a, b, h, rfl, rfl⟩ | ⟨a, b, h, rfl, rfl⟩)
    · exact Or.inr ⟨a, b, h, rfl, rfl⟩
    · exact Or.inl ⟨a, b, h, rfl, rfl⟩⟩

@[simp]
theorem toCompleteBipartiteSubgraph_edgeSet {A B : Type*} (M : Finset (A × B)) :
    (toCompleteBipartiteSubgraph M).edgeSet =
      (fun e : A × B ↦ s(Sum.inl e.1, Sum.inr e.2)) '' (M : Set (A × B)) := by
  ext e; refine Sym2.ind (fun u v ↦ ?_) e
  cases u <;> cases v <;>
    simp [SimpleGraph.Subgraph.mem_edgeSet, toCompleteBipartiteSubgraph, Sym2.eq, Sym2.rel_iff',
      Prod.exists]

/-- If `M` is a bipartite $k$-matching, then `toCompleteBipartiteSubgraph M` is a `SimpleGraph`
matching with edge set of extended cardinality `k`. -/
theorem IsBipartiteKMatching.isMatching_toCompleteBipartiteSubgraph {A B : Type*} {k : ℕ}
    {M : Finset (A × B)} (hM : IsBipartiteKMatching k M) :
    (toCompleteBipartiteSubgraph M).IsMatching ∧
      (toCompleteBipartiteSubgraph M).edgeSet.encard = k := by
  refine ⟨?_, ?_⟩
  · rintro v (⟨a, b, hab, rfl⟩ | ⟨a, b, hab, rfl⟩)
    · refine ⟨Sum.inr b, Or.inl ⟨a, b, hab, rfl, rfl⟩, ?_⟩
      rintro w (⟨a', b', hab', ha, rfl⟩ | ⟨_, _, _, hb, _⟩)
      · cases ha; cases hM.2.1 (a, b') hab' (a, b) hab rfl; rfl
      · cases hb
    · refine ⟨Sum.inl a, Or.inr ⟨a, b, hab, rfl, rfl⟩, ?_⟩
      rintro w (⟨_, _, _, ha, _⟩ | ⟨a', b', hab', hb, rfl⟩)
      · cases ha
      · cases hb; cases hM.2.2 (a', b) hab' (a, b) hab rfl; rfl
  · rw [toCompleteBipartiteSubgraph_edgeSet, bipEdgeMap_injective.encard_image]
    simp [hM.1]

/-- Extract the finite edge set in `A × B` from a finite-edge subgraph of
`completeBipartiteGraph A B`. -/
noncomputable def ofCompleteBipartiteSubgraph {A B : Type*}
    (S : (completeBipartiteGraph A B).Subgraph) (hfin : S.edgeSet.Finite) : Finset (A × B) := by
  classical exact (hfin.preimage bipEdgeMap_injective.injOn).toFinset

@[simp]
theorem mem_ofCompleteBipartiteSubgraph {A B : Type*}
    {S : (completeBipartiteGraph A B).Subgraph} (hfin : S.edgeSet.Finite) {e : A × B} :
    e ∈ ofCompleteBipartiteSubgraph S hfin ↔ S.Adj (Sum.inl e.1) (Sum.inr e.2) := by
  classical simp [ofCompleteBipartiteSubgraph, SimpleGraph.Subgraph.mem_edgeSet]

private lemma edgeSet_eq_image_ofCompleteBipartiteSubgraph {A B : Type*}
    {S : (completeBipartiteGraph A B).Subgraph} (hfin : S.edgeSet.Finite) :
    (fun e : A × B ↦ s(Sum.inl e.1, Sum.inr e.2)) ''
      (ofCompleteBipartiteSubgraph S hfin : Set (A × B)) = S.edgeSet := by
  ext e; refine Sym2.ind (fun u v ↦ ?_) e
  constructor
  · rintro ⟨⟨a, b⟩, hab, heq⟩
    rw [Finset.mem_coe, mem_ofCompleteBipartiteSubgraph] at hab
    exact heq ▸ hab
  · intro he
    rw [SimpleGraph.Subgraph.mem_edgeSet] at he
    have hadj := S.adj_sub he
    cases u with
    | inl a =>
      cases v with
      | inl _ => simp at hadj
      | inr b => exact ⟨(a, b), (mem_ofCompleteBipartiteSubgraph hfin).mpr he, rfl⟩
    | inr b =>
      cases v with
      | inl a => exact ⟨(a, b), (mem_ofCompleteBipartiteSubgraph hfin).mpr he.symm, Sym2.eq_swap⟩
      | inr _ => simp at hadj

private lemma isBipartiteKMatching_ofCompleteBipartiteSubgraph {A B : Type*} {k : ℕ}
    {S : (completeBipartiteGraph A B).Subgraph} (hS : S.IsMatching)
    (henc : S.edgeSet.encard = k) :
    IsBipartiteKMatching k
      (ofCompleteBipartiteSubgraph S (Set.finite_of_encard_le_coe henc.le)) := by
  let hfin : S.edgeSet.Finite := Set.finite_of_encard_le_coe henc.le
  refine ⟨?_, ?_, ?_⟩
  · have hc : ((ofCompleteBipartiteSubgraph S hfin : Set (A × B)).encard) = k := by
      rw [← bipEdgeMap_injective.encard_image, edgeSet_eq_image_ofCompleteBipartiteSubgraph hfin,
        henc]
    exact Nat.cast_injective (Set.encard_coe_eq_coe_finsetCard _ ▸ hc)
  · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ (rfl : a₁ = a₂)
    rw [mem_ofCompleteBipartiteSubgraph] at h₁ h₂
    cases hS.eq_of_adj_left h₁ h₂; rfl
  · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ (rfl : b₁ = b₂)
    rw [mem_ofCompleteBipartiteSubgraph] at h₁ h₂
    cases hS.eq_of_adj_right h₁ h₂; rfl

/-- Canonical equivalence between edge-set bipartite $k$-matchings `IsBipartiteKMatching k M` and
$k$-edge matchings `SimpleGraph.Subgraph.IsMatching` of `completeBipartiteGraph A B`. -/
noncomputable def bipartiteKMatchingSubgraphEquiv (A B : Type*) (k : ℕ) :
    {M : Finset (A × B) // IsBipartiteKMatching k M} ≃
      {S : (completeBipartiteGraph A B).Subgraph // S.IsMatching ∧ S.edgeSet.encard = k} where
  toFun M := ⟨toCompleteBipartiteSubgraph M.1, M.2.isMatching_toCompleteBipartiteSubgraph⟩
  invFun S :=
    ⟨ofCompleteBipartiteSubgraph S.1 (Set.finite_of_encard_le_coe S.2.2.le),
      isBipartiteKMatching_ofCompleteBipartiteSubgraph S.2.1 S.2.2⟩
  left_inv M := by apply Subtype.ext; ext ⟨a, b⟩; simp [toCompleteBipartiteSubgraph]
  right_inv S := by
    apply Subtype.ext
    refine SimpleGraph.Subgraph.IsMatching.injOn_edgeSet
      (isBipartiteKMatching_ofCompleteBipartiteSubgraph S.2.1
        S.2.2).isMatching_toCompleteBipartiteSubgraph.1 S.2.1 ?_
    rw [toCompleteBipartiteSubgraph_edgeSet, edgeSet_eq_image_ofCompleteBipartiteSubgraph]

/-- Characterization of `IsBipartiteKMatching k M` via `SimpleGraph.Subgraph.IsMatching` on
`completeBipartiteGraph A B`. -/
theorem isBipartiteKMatching_iff_exists_isMatching {A B : Type*} {k : ℕ} {M : Finset (A × B)} :
    IsBipartiteKMatching k M ↔
      ∃ S : (completeBipartiteGraph A B).Subgraph,
        S.IsMatching ∧
          S.edgeSet = (fun e : A × B ↦ s(Sum.inl e.1, Sum.inr e.2)) '' (M : Set (A × B)) ∧
          M.card = k := by
  refine ⟨fun hM ↦ ⟨toCompleteBipartiteSubgraph M, hM.isMatching_toCompleteBipartiteSubgraph.1,
    toCompleteBipartiteSubgraph_edgeSet M, hM.1⟩, ?_⟩
  rintro ⟨S, hS, hedge, rfl⟩
  refine ⟨rfl, ?_, ?_⟩
  · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ (rfl : a₁ = a₂)
    have ha₁ : S.Adj (Sum.inl a₁) (Sum.inr b₁) :=
      SimpleGraph.Subgraph.mem_edgeSet.mp (hedge ▸ ⟨(a₁, b₁), h₁, rfl⟩)
    have ha₂ : S.Adj (Sum.inl a₁) (Sum.inr b₂) :=
      SimpleGraph.Subgraph.mem_edgeSet.mp (hedge ▸ ⟨(a₁, b₂), h₂, rfl⟩)
    cases hS.eq_of_adj_left ha₁ ha₂; rfl
  · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ (rfl : b₁ = b₂)
    have ha₁ : S.Adj (Sum.inl a₁) (Sum.inr b₁) :=
      SimpleGraph.Subgraph.mem_edgeSet.mp (hedge ▸ ⟨(a₁, b₁), h₁, rfl⟩)
    have ha₂ : S.Adj (Sum.inl a₂) (Sum.inr b₁) :=
      SimpleGraph.Subgraph.mem_edgeSet.mp (hedge ▸ ⟨(a₂, b₁), h₂, rfl⟩)
    cases hS.eq_of_adj_right ha₁ ha₂; rfl

private def permGraphFin {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.map ⟨fun i ↦ (i, σ i), fun _ _ h ↦ congrArg Prod.fst h⟩

private lemma mem_permGraphFin {n : ℕ} {σ : Equiv.Perm (Fin n)} {i j : Fin n} :
    (i, j) ∈ permGraphFin σ ↔ j = σ i := by
  simp only [permGraphFin, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨k, hk⟩ ↦ (congrArg Prod.snd hk).symm.trans (congrArg σ (congrArg Prod.fst hk)),
    fun h ↦ ⟨i, Prod.ext rfl h.symm⟩⟩

private lemma isBipartiteKMatching_permGraphFin {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsBipartiteKMatching n (permGraphFin σ) := by
  refine ⟨by simp [permGraphFin], ?_, ?_⟩
  · rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ (rfl : i₁ = i₂)
    rw [mem_permGraphFin.mp h₁, mem_permGraphFin.mp h₂]
  · rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ (rfl : j₁ = j₂)
    rw [σ.injective ((mem_permGraphFin.mp h₁).symm.trans (mem_permGraphFin.mp h₂))]

private lemma perfectMatching_exists_right {n : ℕ} {M : Finset (Fin n × Fin n)}
    (hM : IsBipartiteKMatching n M) (i : Fin n) : ∃ j : Fin n, (i, j) ∈ M :=
  mem_matchedLeft.mp (Finset.eq_univ_of_card _
    (hM.card_matchedLeft.trans (Fintype.card_fin n).symm) ▸ Finset.mem_univ i)

private noncomputable def perfectMatchingToPerm {n : ℕ} {M : Finset (Fin n × Fin n)}
    (hM : IsBipartiteKMatching n M) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i ↦ (perfectMatching_exists_right hM i).choose)
    (Finite.injective_iff_bijective.mp fun i₁ i₂ h ↦
      congrArg Prod.fst (hM.2.2 _ (perfectMatching_exists_right hM i₁).choose_spec
        _ (perfectMatching_exists_right hM i₂).choose_spec h))

private lemma perfectMatchingToPerm_mem {n : ℕ} {M : Finset (Fin n × Fin n)}
    (hM : IsBipartiteKMatching n M) (i : Fin n) :
    (i, perfectMatchingToPerm hM i) ∈ M :=
  (perfectMatching_exists_right hM i).choose_spec

/-- Bijection between permutations of `Fin n` and perfect matchings of `K_{n,n}`. -/
noncomputable def permEquivPerfectMatchingFin (n : ℕ) :
    Equiv.Perm (Fin n) ≃ {M : Finset (Fin n × Fin n) // IsBipartiteKMatching n M} where
  toFun σ := ⟨permGraphFin σ, isBipartiteKMatching_permGraphFin σ⟩
  invFun M := perfectMatchingToPerm M.2
  left_inv σ := by
    ext i
    exact congrArg Fin.val (mem_permGraphFin.mp
      (perfectMatchingToPerm_mem (isBipartiteKMatching_permGraphFin σ) i))
  right_inv M := by
    apply Subtype.ext; ext ⟨i, j⟩; rw [mem_permGraphFin]
    exact ⟨fun h ↦ h ▸ perfectMatchingToPerm_mem M.2 i,
      fun hij ↦ (congrArg Prod.snd (M.2.2.1 _ (perfectMatchingToPerm_mem M.2 i) _ hij rfl)).symm⟩

/-- The complete bipartite graph $K_{n,n}$ has exactly $n!$ perfect matchings. -/
theorem card_perfectMatchings_fin (n : ℕ) :
    (bipartiteKMatchings (Fin n) (Fin n) n).card = n.factorial := by
  have heq : Fintype.card {M : Finset (Fin n × Fin n) // IsBipartiteKMatching n M} =
      (bipartiteKMatchings (Fin n) (Fin n) n).card :=
    (Fintype.card_congr ⟨fun x ↦ ⟨x.1, mem_bipartiteKMatchings.mpr x.2⟩,
      fun x ↦ ⟨x.1, mem_bipartiteKMatchings.mp x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans
      (Fintype.card_coe _)
  rw [← heq, ← Fintype.card_congr (permEquivPerfectMatchingFin n), Fintype.card_perm,
    Fintype.card_fin]

/-- The complete bipartite graph $K_{3,3}$ has $3! = 6$ perfect matchings. -/
theorem card_perfectMatchings_three :
    (bipartiteKMatchings (Fin 3) (Fin 3) 3).card = 6 := by
  rw [card_perfectMatchings_fin]; rfl

/-- Total cost of an edge set `M` under edge cost function `cost`. -/
def matchingCost {E : Type*} (cost : E → ℝ) (M : Finset E) : ℝ :=
  ∑ e ∈ M, cost e

/-- Definitional unfolding of `matchingCost`. -/
theorem matchingCost_def {E : Type*} (cost : E → ℝ) (M : Finset E) :
    matchingCost cost M = ∑ e ∈ M, cost e := by rfl

@[simp]
theorem matchingCost_empty {E : Type*} (cost : E → ℝ) :
    matchingCost cost (∅ : Finset E) = 0 := by simp [matchingCost]

@[simp]
theorem matchingCost_singleton {E : Type*} (cost : E → ℝ) (e : E) :
    matchingCost cost ({e} : Finset E) = cost e := by simp [matchingCost]

@[simp]
theorem matchingCost_insert {E : Type*} [DecidableEq E] (cost : E → ℝ) {e : E} {M : Finset E}
    (he : e ∉ M) :
    matchingCost cost (insert e M) = cost e + matchingCost cost M := by simp [matchingCost, he]

/-- Additivity of `matchingCost` on disjoint finite edge sets. -/
theorem matchingCost_union_disjoint {E : Type*} [DecidableEq E] (cost : E → ℝ)
    {M₁ M₂ : Finset E} (h : Disjoint M₁ M₂) :
    matchingCost cost (M₁ ∪ M₂) = matchingCost cost M₁ + matchingCost cost M₂ :=
  Finset.sum_union h

/-- Nonnegativity of `matchingCost` when edge costs are nonnegative on `M`. -/
theorem matchingCost_nonneg {E : Type*} {cost : E → ℝ} {M : Finset E}
    (hcost : ∀ e ∈ M, 0 ≤ cost e) : 0 ≤ matchingCost cost M :=
  Finset.sum_nonneg hcost

/-- Monotonicity of `matchingCost` with respect to edgewise cost bounds. -/
theorem matchingCost_mono_cost {E : Type*} {cost₁ cost₂ : E → ℝ} {M : Finset E}
    (h : ∀ e ∈ M, cost₁ e ≤ cost₂ e) : matchingCost cost₁ M ≤ matchingCost cost₂ M :=
  Finset.sum_le_sum h

/-- Monotonicity of `matchingCost` under subset inclusion when edge costs are nonnegative. -/
theorem matchingCost_mono {E : Type*} {cost : E → ℝ} {M₁ M₂ : Finset E}
    (hcost : ∀ e ∈ M₂, 0 ≤ cost e) (hsub : M₁ ⊆ M₂) :
    matchingCost cost M₁ ≤ matchingCost cost M₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ ↦ hcost e he

/-- Minimum total cost of an ordinary bipartite $k$-matching on `Fin m × Fin n` (and `0` when
`¬ k ≤ min m n`). -/
noncomputable def minBipartiteMatchingCost (k m n : ℕ) (cost : Fin m × Fin n → ℝ) : ℝ :=
  if hk : k ≤ min m n then
    (bipartiteKMatchings (Fin m) (Fin n) k).inf'
      (bipartiteKMatchings_nonempty_iff.mpr (by simpa using hk)) (matchingCost cost)
  else 0

/-- Definitional unfolding of `minBipartiteMatchingCost`. -/
theorem minBipartiteMatchingCost_def (k m n : ℕ) (cost : Fin m × Fin n → ℝ) :
    minBipartiteMatchingCost k m n cost =
      if hk : k ≤ min m n then
        (bipartiteKMatchings (Fin m) (Fin n) k).inf'
          (bipartiteKMatchings_nonempty_iff.mpr (by simpa using hk)) (matchingCost cost)
      else 0 := by rfl

@[simp]
theorem minBipartiteMatchingCost_zero (m n : ℕ) (cost : Fin m × Fin n → ℝ) :
    minBipartiteMatchingCost 0 m n cost = 0 := by
  rw [minBipartiteMatchingCost_def]; split_ifs with hk
  · refine le_antisymm ((Finset.inf'_le _ (mem_bipartiteKMatchings.mpr
      isBipartiteKMatching_empty)).trans (by simp)) (Finset.le_inf' _ _ fun M hM ↦ ?_)
    simp [Finset.card_eq_zero.mp (mem_bipartiteKMatchings.mp hM).1]
  · rfl

/-- Attainment of `minBipartiteMatchingCost`: when `k ≤ min m n`, there exists a bipartite
$k$-matching achieving the minimum cost. -/
theorem exists_isBipartiteKMatching_matchingCost_eq {k m n : ℕ} (hk : k ≤ min m n)
    (cost : Fin m × Fin n → ℝ) :
    ∃ M : Finset (Fin m × Fin n),
      IsBipartiteKMatching k M ∧ matchingCost cost M = minBipartiteMatchingCost k m n cost := by
  obtain ⟨M, hM, hmin⟩ := Finset.exists_mem_eq_inf'
    (bipartiteKMatchings_nonempty_iff.mpr (by simpa using hk)) (matchingCost cost)
  refine ⟨M, mem_bipartiteKMatchings.mp hM, ?_⟩
  rw [minBipartiteMatchingCost_def]; split_ifs; exact hmin.symm

/-- Every bipartite $k$-matching on `Fin m × Fin n` has cost at least
`minBipartiteMatchingCost k m n cost`. -/
theorem minBipartiteMatchingCost_le_of_isBipartiteKMatching {k m n : ℕ}
    {cost : Fin m × Fin n → ℝ} {M : Finset (Fin m × Fin n)} (hM : IsBipartiteKMatching k M) :
    minBipartiteMatchingCost k m n cost ≤ matchingCost cost M := by
  have hmem : M ∈ bipartiteKMatchings (Fin m) (Fin n) k := mem_bipartiteKMatchings.mpr hM
  have hk : k ≤ min m n := by simpa using bipartiteKMatchings_nonempty_iff.mp ⟨M, hmem⟩
  rw [minBipartiteMatchingCost_def]; split_ifs; exact Finset.inf'_le _ hmem

/-- Nonnegativity of `minBipartiteMatchingCost` for nonnegative edge costs. -/
theorem minBipartiteMatchingCost_nonneg {k m n : ℕ} {cost : Fin m × Fin n → ℝ}
    (hcost : ∀ e, 0 ≤ cost e) : 0 ≤ minBipartiteMatchingCost k m n cost := by
  by_cases hk : k ≤ min m n
  · obtain ⟨M, -, hmin⟩ := exists_isBipartiteKMatching_matchingCost_eq hk cost
    exact hmin ▸ matchingCost_nonneg fun e _ ↦ hcost e
  · simp [minBipartiteMatchingCost_def, hk]

/-- Upper bound on `minBipartiteMatchingCost` by the diagonal $k$-matching cost. -/
theorem minBipartiteMatchingCost_le_diag_sum {k m n : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    (cost : Fin m × Fin n → ℝ) :
    minBipartiteMatchingCost k m n cost ≤
      ∑ i : Fin k, cost (Fin.castLE hm i, Fin.castLE hn i) := by
  let f : Fin k ↪ Fin m × Fin n :=
    ⟨fun i ↦ (Fin.castLE hm i, Fin.castLE hn i),
      fun _ _ h ↦ Fin.castLE_injective hm (congrArg Prod.fst h)⟩
  have hM : IsBipartiteKMatching k (Finset.univ.map f) := by
    refine ⟨by simp, fun e₁ he₁ e₂ he₂ h1 ↦ ?_, fun e₁ he₁ e₂ he₂ h2 ↦ ?_⟩
    · rcases Finset.mem_map.mp he₁ with ⟨i, -, rfl⟩
      rcases Finset.mem_map.mp he₂ with ⟨j, -, rfl⟩
      rw [Fin.castLE_injective hm h1]
    · rcases Finset.mem_map.mp he₁ with ⟨i, -, rfl⟩
      rcases Finset.mem_map.mp he₂ with ⟨j, -, rfl⟩
      rw [Fin.castLE_injective hn h2]
  exact (minBipartiteMatchingCost_le_of_isBipartiteKMatching hM).trans_eq
    (by rw [matchingCost_def, Finset.sum_map]; rfl)

end OrdinaryBipartite

/-! ### Section 2: Extended Ghost $k$-Matchings and Induced Subgraphs -/

section GhostMatchings

/-- An extended ghost $k$-matching on `Option A × B`, modeling $(A + g, B)$ with `some a` as an
ordinary vertex in $A$ and `none` as the ghost vertex $g$: `M` has `k` edges, at most one edge
incident to each vertex of `B`, and at most one edge incident to each ordinary vertex `a : A`. -/
def IsGhostKMatching {A B : Type*} (k : ℕ) (M : Finset (Option A × B)) : Prop :=
  M.card = k ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂) ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, ∀ a : A, e₁.1 = some a → e₂.1 = some a → e₁ = e₂)

/-- Definitional unfolding of `IsGhostKMatching`. -/
theorem isGhostKMatching_def {A B : Type*} (k : ℕ) (M : Finset (Option A × B)) :
    IsGhostKMatching k M ↔
      M.card = k ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂) ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, ∀ a : A, e₁.1 = some a → e₂.1 = some a → e₁ = e₂) := by rfl

@[simp, grind =]
theorem isGhostKMatching_iff {A B : Type*} (k : ℕ) (M : Finset (Option A × B)) :
    IsGhostKMatching k M ↔
      M.card = k ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂) ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, ∀ a : A, e₁.1 = some a → e₂.1 = some a → e₁ = e₂) := by rfl

theorem isGhostKMatching_empty {A B : Type*} :
    IsGhostKMatching 0 (∅ : Finset (Option A × B)) := by simp

/-- Decidability of `IsGhostKMatching k M` when `A` and `B` are finite with decidable equality. -/
instance instDecidableIsGhostKMatching {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (k : ℕ) (M : Finset (Option A × B)) : Decidable (IsGhostKMatching k M) :=
  decidable_of_iff' _ (isGhostKMatching_def k M)

/-- The finite set of ordinary vertices in `A` matched by `M : Finset (Option A × B)`. -/
def matchedOrdinary {A B : Type*} [DecidableEq A] (M : Finset (Option A × B)) : Finset A :=
  M.biUnion fun e ↦ match e.1 with | some a => {a} | none => ∅

@[simp, grind =]
theorem mem_matchedOrdinary {A B : Type*} [DecidableEq A] {M : Finset (Option A × B)} {a : A} :
    a ∈ matchedOrdinary M ↔ ∃ b, (some a, b) ∈ M := by
  simp only [matchedOrdinary, Finset.mem_biUnion, Prod.exists]
  refine ⟨fun ⟨o, b, hmem, ha⟩ ↦ ?_, fun ⟨b, hmem⟩ ↦ ⟨some a, b, hmem, Finset.mem_singleton_self a⟩⟩
  cases o with
  | none => simp at ha
  | some a' => exact ⟨b, (Finset.mem_singleton.mp ha) ▸ hmem⟩

/-- The subset of ghost edges `(none, b)` in `M`. -/
def ghostEdgeSet {A B : Type*} (M : Finset (Option A × B)) : Finset (Option A × B) :=
  M.filter fun e ↦ e.1.isNone

@[simp, grind =]
theorem mem_ghostEdgeSet {A B : Type*} {M : Finset (Option A × B)} {e : Option A × B} :
    e ∈ ghostEdgeSet M ↔ e ∈ M ∧ e.1 = none := by
  simp [ghostEdgeSet, Option.isNone_iff_eq_none]

/-- The set of vertices in `B` matched to the ghost vertex `none` in `M`. -/
def ghostMatchedB {A B : Type*} [DecidableEq B] (M : Finset (Option A × B)) : Finset B :=
  (M.filter fun e ↦ e.1.isNone).image Prod.snd

@[simp, grind =]
theorem mem_ghostMatchedB {A B : Type*} [DecidableEq B] {M : Finset (Option A × B)} {b : B} :
    b ∈ ghostMatchedB M ↔ (none, b) ∈ M := by
  simp only [ghostMatchedB, Finset.mem_image, Finset.mem_filter, Option.isNone_iff_eq_none,
    Prod.exists]
  exact ⟨fun ⟨_, _, ⟨hmem, ho⟩, hb⟩ ↦ by subst ho hb; exact hmem, fun h ↦ ⟨none, b, ⟨h, rfl⟩, rfl⟩⟩

/-- Every ghost edge has a distinct endpoint in `B`, so `#ghostMatchedB M = #ghostEdgeSet M`. -/
@[simp]
theorem card_ghostMatchedB {A B : Type*} [DecidableEq B] (M : Finset (Option A × B)) :
    (ghostMatchedB M).card = (ghostEdgeSet M).card := by
  rw [ghostMatchedB, ghostEdgeSet, Finset.card_image_of_injOn]
  rintro ⟨o₁, b₁⟩ h₁ ⟨o₂, b₂⟩ h₂ (rfl : b₁ = b₂)
  rw [Finset.mem_coe, Finset.mem_filter, Option.isNone_iff_eq_none] at h₁ h₂
  exact Prod.ext (h₁.2.trans h₂.2.symm) rfl

/-- Partition of a ghost $k$-matching into ordinary edges and ghost edges:
`#matchedOrdinary M + #ghostEdgeSet M = k`. -/
theorem IsGhostKMatching.card_matchedOrdinary_add_card_ghostEdgeSet {A B : Type*}
    [DecidableEq A] {k : ℕ} {M : Finset (Option A × B)}
    (hM : IsGhostKMatching k M) :
    (matchedOrdinary M).card + (ghostEdgeSet M).card = k := by
  have hord_card : (M.filter fun e ↦ ¬ e.1.isNone).card = (matchedOrdinary M).card := by
    symm
    refine Finset.card_bij (fun a ha ↦ (some a, (mem_matchedOrdinary.mp ha).choose))
      (fun a ha ↦ by simp [(mem_matchedOrdinary.mp ha).choose_spec])
      (fun _ _ _ _ h ↦ Option.some.inj (congrArg Prod.fst h)) ?_
    rintro ⟨o, b⟩ hmem
    rw [Finset.mem_filter] at hmem
    cases o with
    | none => simp at hmem
    | some a =>
      have ha : a ∈ matchedOrdinary M := mem_matchedOrdinary.mpr ⟨b, hmem.1⟩
      exact ⟨a, ha, hM.2.2 _ (mem_matchedOrdinary.mp ha).choose_spec _ hmem.1 a rfl rfl⟩
  rw [← hord_card, ghostEdgeSet, add_comm]
  exact (Finset.card_filter_add_card_filter_not fun e : Option A × B ↦ (e.1.isNone : Prop)).trans
    hM.1

/-- An ordinary $k$-matching embeds into `Option A × B` via `some` as a ghost $k$-matching. -/
theorem IsBipartiteKMatching.isGhostKMatching_map_some {A B : Type*} {k : ℕ}
    {M : Finset (A × B)} (hM : IsBipartiteKMatching k M) :
    IsGhostKMatching k
      (M.map ⟨fun e : A × B ↦ (some e.1, e.2), by rintro ⟨_, _⟩ ⟨_, _⟩ h; simpa using h⟩) := by
  refine ⟨by simp [hM.1], fun e₁ he₁ e₂ he₂ h2 ↦ ?_, fun e₁ he₁ e₂ he₂ a ha₁ ha₂ ↦ ?_⟩
  · rcases Finset.mem_map.mp he₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_map.mp he₂ with ⟨x₂, hx₂, rfl⟩
    rw [hM.2.2 x₁ hx₁ x₂ hx₂ h2]
  · rcases Finset.mem_map.mp he₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_map.mp he₂ with ⟨x₂, hx₂, rfl⟩
    rw [hM.2.1 x₁ hx₁ x₂ hx₂ (Option.some.inj (ha₁.trans ha₂.symm))]

/-- The finite set of all extended ghost $k$-matchings on `Option (Fin m) × Fin n`. -/
def ghostKMatchings (m n k : ℕ) : Finset (Finset (Option (Fin m) × Fin n)) :=
  Finset.univ.filter (IsGhostKMatching k)

@[simp, grind =]
theorem mem_ghostKMatchings {m n k : ℕ} {M : Finset (Option (Fin m) × Fin n)} :
    M ∈ ghostKMatchings m n k ↔ IsGhostKMatching k M := by simp [ghostKMatchings]

/-- Every ghost $k$-matching saturates `k` distinct vertices of `B`. -/
theorem IsGhostKMatching.card_image_snd {A B : Type*} [DecidableEq B] {k : ℕ}
    {M : Finset (Option A × B)} (hM : IsGhostKMatching k M) :
    (M.image Prod.snd).card = k :=
  (Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ h ↦ hM.2.1 e₁ he₁ e₂ he₂ h).trans hM.1

/-- Extended ghost $k$-matchings on `Option (Fin m) × Fin n` exist if and only if `k ≤ n`. -/
theorem ghostKMatchings_nonempty_iff {m n k : ℕ} :
    (ghostKMatchings m n k).Nonempty ↔ k ≤ n := by
  constructor
  · rintro ⟨M, hM⟩
    exact (mem_ghostKMatchings.mp hM).card_image_snd ▸
      (Finset.card_le_univ _).trans_eq (Finset.card_fin n)
  · intro hk
    let f : Fin k ↪ Option (Fin m) × Fin n :=
      ⟨fun i ↦ (none, Fin.castLE hk i),
        fun _ _ h ↦ Fin.castLE_injective hk (congrArg Prod.snd h)⟩
    refine ⟨Finset.univ.map f, mem_ghostKMatchings.mpr ⟨by simp, ?_, ?_⟩⟩
    · intro e₁ he₁ e₂ he₂ h2
      rcases Finset.mem_map.mp he₁ with ⟨i, -, rfl⟩
      rcases Finset.mem_map.mp he₂ with ⟨j, -, rfl⟩
      rw [Fin.castLE_injective hk h2]
    · intro e₁ he₁ _ _ _ ha₁ _
      rcases Finset.mem_map.mp he₁ with ⟨_, -, rfl⟩
      exact nomatch ha₁

/-- Minimum total cost of an extended ghost $k$-matching on `Option (Fin m) × Fin n` (and `0` when
`¬ k ≤ n`). -/
noncomputable def minGhostMatchingCost (k m n : ℕ) (cost : Option (Fin m) × Fin n → ℝ) : ℝ :=
  if hk : k ≤ n then
    (ghostKMatchings m n k).inf' (ghostKMatchings_nonempty_iff.mpr hk) (matchingCost cost)
  else 0

/-- Definitional unfolding of `minGhostMatchingCost`. -/
theorem minGhostMatchingCost_def (k m n : ℕ) (cost : Option (Fin m) × Fin n → ℝ) :
    minGhostMatchingCost k m n cost =
      if hk : k ≤ n then
        (ghostKMatchings m n k).inf' (ghostKMatchings_nonempty_iff.mpr hk) (matchingCost cost)
      else 0 := by rfl

@[simp]
theorem minGhostMatchingCost_zero (m n : ℕ) (cost : Option (Fin m) × Fin n → ℝ) :
    minGhostMatchingCost 0 m n cost = 0 := by
  rw [minGhostMatchingCost_def]; split_ifs with hk
  · refine le_antisymm ((Finset.inf'_le _ (mem_ghostKMatchings.mpr
      isGhostKMatching_empty)).trans (by simp)) (Finset.le_inf' _ _ fun M hM ↦ ?_)
    simp [Finset.card_eq_zero.mp (mem_ghostKMatchings.mp hM).1]
  · rfl

/-- Attainment of `minGhostMatchingCost`: when `k ≤ n`, some ghost $k$-matching achieves the
minimum cost. -/
theorem exists_isGhostKMatching_matchingCost_eq {k m n : ℕ} (hk : k ≤ n)
    (cost : Option (Fin m) × Fin n → ℝ) :
    ∃ M : Finset (Option (Fin m) × Fin n),
      IsGhostKMatching k M ∧ matchingCost cost M = minGhostMatchingCost k m n cost := by
  obtain ⟨M, hM, hmin⟩ :=
    Finset.exists_mem_eq_inf' (ghostKMatchings_nonempty_iff.mpr hk) (matchingCost cost)
  refine ⟨M, mem_ghostKMatchings.mp hM, ?_⟩
  rw [minGhostMatchingCost_def]; split_ifs; exact hmin.symm

/-- Every ghost $k$-matching on `Option (Fin m) × Fin n` has cost at least
`minGhostMatchingCost k m n cost`. -/
theorem minGhostMatchingCost_le_of_isGhostKMatching {k m n : ℕ}
    {cost : Option (Fin m) × Fin n → ℝ} {M : Finset (Option (Fin m) × Fin n)}
    (hM : IsGhostKMatching k M) :
    minGhostMatchingCost k m n cost ≤ matchingCost cost M := by
  have hmem : M ∈ ghostKMatchings m n k := mem_ghostKMatchings.mpr hM
  have hk : k ≤ n := ghostKMatchings_nonempty_iff.mp ⟨M, hmem⟩
  rw [minGhostMatchingCost_def]; split_ifs; exact Finset.inf'_le _ hmem

/-- Nonnegativity of `minGhostMatchingCost` for nonnegative edge costs. -/
theorem minGhostMatchingCost_nonneg {k m n : ℕ} {cost : Option (Fin m) × Fin n → ℝ}
    (hcost : ∀ e, 0 ≤ cost e) : 0 ≤ minGhostMatchingCost k m n cost := by
  by_cases hk : k ≤ n
  · obtain ⟨M, -, hmin⟩ := exists_isGhostKMatching_matchingCost_eq hk cost
    exact hmin ▸ matchingCost_nonneg fun e _ ↦ hcost e
  · simp [minGhostMatchingCost_def, hk]

/-- Allowing ghost edges can only decrease the minimum $k$-matching cost when `k ≤ min m n`. -/
theorem minGhostMatchingCost_le_minBipartiteMatchingCost {k m n : ℕ} (hk : k ≤ min m n)
    (cost : Option (Fin m) × Fin n → ℝ) :
    minGhostMatchingCost k m n cost ≤
      minBipartiteMatchingCost k m n (fun e ↦ cost (some e.1, e.2)) := by
  obtain ⟨M, hM, hmin⟩ :=
    exists_isBipartiteKMatching_matchingCost_eq hk (fun e ↦ cost (some e.1, e.2))
  rw [← hmin]
  exact (minGhostMatchingCost_le_of_isGhostKMatching
    (IsBipartiteKMatching.isGhostKMatching_map_some hM)).trans_eq
    (by rw [matchingCost_def, matchingCost_def, Finset.sum_map]; rfl)

end GhostMatchings

/-! ### Section 3: Locality and Nesting Lemmas -/

section LocalityAndNesting

/-- Closedness of `C ⊆ symmDiff M N` under shared endpoints inside `symmDiff M N`. -/
private def IsSymmDiffClosed {A B : Type*} [DecidableEq A] [DecidableEq B]
    (M N C : Finset (A × B)) : Prop :=
  C ⊆ symmDiff M N ∧ ∀ e₁ ∈ C, ∀ e₂ ∈ symmDiff M N, (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) → e₂ ∈ C

private lemma sdiff_eq_inter_of_subset_symmDiff {E : Type*} [DecidableEq E]
    {M N C : Finset E} (hC : C ⊆ symmDiff M N) : C \ M = C ∩ N := by
  ext e; simp only [Finset.mem_sdiff, Finset.mem_inter]
  refine ⟨fun ⟨heC, heM⟩ ↦ ⟨heC, ?_⟩, fun ⟨heC, heN⟩ ↦ ⟨heC, ?_⟩⟩
  · exact (Finset.mem_symmDiff.mp (hC heC)).elim (fun ⟨h1, _⟩ ↦ (heM h1).elim) And.left
  · exact (Finset.mem_symmDiff.mp (hC heC)).elim (fun ⟨_, h2⟩ ↦ (h2 heN).elim) And.right

private lemma symmDiff_closed_symm {A B : Type*} [DecidableEq A] [DecidableEq B]
    {M N C : Finset (A × B)} (hC : IsSymmDiffClosed M N C) : IsSymmDiffClosed N M C :=
  ⟨by simpa [symmDiff_comm] using hC.1, fun e₁ he₁ e₂ he₂ h ↦
    hC.2 e₁ he₁ e₂ (by simpa [symmDiff_comm] using he₂) h⟩

private lemma symmDiff_closed_union {A B : Type*} [DecidableEq A] [DecidableEq B]
    {M N C₁ C₂ : Finset (A × B)} (h₁ : IsSymmDiffClosed M N C₁) (h₂ : IsSymmDiffClosed M N C₂) :
    IsSymmDiffClosed M N (C₁ ∪ C₂) :=
  ⟨Finset.union_subset h₁.1 h₂.1, fun e₁ he₁ e₂ he₂ h ↦
    (Finset.mem_union.mp he₁).elim (fun h' ↦ Finset.mem_union_left _ (h₁.2 e₁ h' e₂ he₂ h))
      (fun h' ↦ Finset.mem_union_right _ (h₂.2 e₁ h' e₂ he₂ h))⟩

private lemma isBipartiteKMatching_symmDiff_of_closed {A B : Type*} [DecidableEq A]
    [DecidableEq B] {k₁ k₂ : ℕ} {M N C : Finset (A × B)}
    (hM : IsBipartiteKMatching k₁ M) (hN : IsBipartiteKMatching k₂ N)
    (hC : IsSymmDiffClosed M N C) :
    IsBipartiteKMatching ((M \ C).card + (C ∩ N).card) (symmDiff M C) := by
  have hunion : symmDiff M C = (M \ C) ∪ (C ∩ N) := by
    rw [Finset.symmDiff_def, sdiff_eq_inter_of_subset_symmDiff hC.1]
  have hdisj : Disjoint (M \ C) (C ∩ N) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
  have hcrossL : ∀ x ∈ M \ C, ∀ y ∈ C ∩ N, x.1 ≠ y.1 := fun x hx y hy h1 ↦ by
    rcases Finset.mem_sdiff.mp hx with ⟨hxM, hxnC⟩; rcases Finset.mem_inter.mp hy with ⟨hyC, hyN⟩
    by_cases hxN : x ∈ N
    · exact hxnC (hN.2.1 x hxN y hyN h1 ▸ hyC)
    · exact hxnC (hC.2 y hyC x (Finset.mem_symmDiff.mpr (Or.inl ⟨hxM, hxN⟩)) (Or.inl h1.symm))
  have hcrossR : ∀ x ∈ M \ C, ∀ y ∈ C ∩ N, x.2 ≠ y.2 := fun x hx y hy h2 ↦ by
    rcases Finset.mem_sdiff.mp hx with ⟨hxM, hxnC⟩; rcases Finset.mem_inter.mp hy with ⟨hyC, hyN⟩
    by_cases hxN : x ∈ N
    · exact hxnC (hN.2.2 x hxN y hyN h2 ▸ hyC)
    · exact hxnC (hC.2 y hyC x (Finset.mem_symmDiff.mpr (Or.inl ⟨hxM, hxN⟩)) (Or.inr h2.symm))
  refine ⟨by rw [hunion, Finset.card_union_of_disjoint hdisj], ?_, ?_⟩
  · intro e₁ he₁ e₂ he₂ h1; rw [hunion, Finset.mem_union] at he₁ he₂
    rcases he₁ with he₁ | he₁ <;> rcases he₂ with he₂ | he₂
    · exact hM.2.1 _ (Finset.mem_sdiff.mp he₁).1 _ (Finset.mem_sdiff.mp he₂).1 h1
    · exact (hcrossL _ he₁ _ he₂ h1).elim
    · exact (hcrossL _ he₂ _ he₁ h1.symm).elim
    · exact hN.2.1 _ (Finset.mem_inter.mp he₁).2 _ (Finset.mem_inter.mp he₂).2 h1
  · intro e₁ he₁ e₂ he₂ h2; rw [hunion, Finset.mem_union] at he₁ he₂
    rcases he₁ with he₁ | he₁ <;> rcases he₂ with he₂ | he₂
    · exact hM.2.2 _ (Finset.mem_sdiff.mp he₁).1 _ (Finset.mem_sdiff.mp he₂).1 h2
    · exact (hcrossR _ he₁ _ he₂ h2).elim
    · exact (hcrossR _ he₂ _ he₁ h2.symm).elim
    · exact hN.2.2 _ (Finset.mem_inter.mp he₁).2 _ (Finset.mem_inter.mp he₂).2 h2

private lemma symmDiff_cost_switch {E : Type*} [DecidableEq E] (cost : E → ℝ)
    {M N C : Finset E} (hC : C ⊆ symmDiff M N) :
    matchingCost cost (symmDiff M C) + matchingCost cost (symmDiff N C) =
      matchingCost cost M + matchingCost cost N := by
  have hCN : C ⊆ symmDiff N M := by simpa [symmDiff_comm] using hC
  have hMC : symmDiff M C = (M \ C) ∪ (C ∩ N) := by
    rw [Finset.symmDiff_def, sdiff_eq_inter_of_subset_symmDiff hC]
  have hNC : symmDiff N C = (N \ C) ∪ (C ∩ M) := by
    rw [Finset.symmDiff_def, sdiff_eq_inter_of_subset_symmDiff hCN]
  have hd (X Y : Finset E) : Disjoint (X \ C) (C ∩ Y) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
  have hsplit (X : Finset E) :
      matchingCost cost X = matchingCost cost (X \ C) + matchingCost cost (C ∩ X) := by
    rw [← matchingCost_union_disjoint cost (hd X X)]; congr 1; ext e
    by_cases he : e ∈ C <;> simp [he]
  rw [hMC, hNC, matchingCost_union_disjoint cost (hd M N),
    matchingCost_union_disjoint cost (hd N M), hsplit M, hsplit N]; ring

private def symmDiffEdgeGraph {A B : Type*} [DecidableEq A] [DecidableEq B]
    (M N : Finset (A × B)) : SimpleGraph {e // e ∈ symmDiff M N} where
  Adj x y := x ≠ y ∧ (x.1.1 = y.1.1 ∨ x.1.2 = y.1.2)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ Eq.symm)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private noncomputable def compFinset {A B : Type*} [DecidableEq A] [DecidableEq B]
    {M N : Finset (A × B)} (K : (symmDiffEdgeGraph M N).ConnectedComponent) : Finset (A × B) := by
  classical
  exact ((symmDiff M N).attach.filter
    (fun x ↦ (symmDiffEdgeGraph M N).connectedComponentMk x = K)).map
    ⟨Subtype.val, Subtype.val_injective⟩

private lemma mem_compFinset {A B : Type*} [DecidableEq A] [DecidableEq B]
    {M N : Finset (A × B)} {K : (symmDiffEdgeGraph M N).ConnectedComponent} {e : A × B} :
    e ∈ compFinset K ↔
      ∃ h : e ∈ symmDiff M N, (symmDiffEdgeGraph M N).connectedComponentMk ⟨e, h⟩ = K := by
  classical simp [compFinset]

private lemma isSymmDiffClosed_compFinset {A B : Type*} [DecidableEq A] [DecidableEq B]
    {M N : Finset (A × B)} (K : (symmDiffEdgeGraph M N).ConnectedComponent) :
    IsSymmDiffClosed M N (compFinset K) := by
  refine ⟨fun _ he ↦ (mem_compFinset.mp he).choose, fun e₁ he₁ e₂ he₂ h ↦ ?_⟩
  obtain ⟨h₁, hc₁⟩ := mem_compFinset.mp he₁; refine mem_compFinset.mpr ⟨he₂, ?_⟩
  by_cases hne : e₁ = e₂
  · subst hne; exact hc₁
  · have hadj : (symmDiffEdgeGraph M N).Adj ⟨e₁, h₁⟩ ⟨e₂, he₂⟩ :=
      ⟨fun hsub ↦ hne (congrArg Subtype.val hsub), h⟩
    exact hc₁ ▸ SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable.symm

private lemma symmDiffEdgeGraph_bipartite {A B : Type*} [DecidableEq A] [DecidableEq B]
    {k₁ k₂ : ℕ} {M N : Finset (A × B)}
    (hM : IsBipartiteKMatching k₁ M) (hN : IsBipartiteKMatching k₂ N)
    {x y : {e // e ∈ symmDiff M N}} (hadj : (symmDiffEdgeGraph M N).Adj x y) :
    (x.1 ∈ M ∧ y.1 ∈ N ∧ x.1 ∉ N ∧ y.1 ∉ M) ∨ (x.1 ∈ N ∧ y.1 ∈ M ∧ x.1 ∉ M ∧ y.1 ∉ N) := by
  rcases Finset.mem_symmDiff.mp x.2 with ⟨hxM, hxN⟩ | ⟨hxN, hxM⟩ <;>
    rcases Finset.mem_symmDiff.mp y.2 with ⟨hyM, hyN⟩ | ⟨hyN, hyM⟩
  · exact (hadj.2.elim (fun h1 ↦ hadj.1 (Subtype.ext (hM.2.1 _ hxM _ hyM h1)))
      (fun h2 ↦ hadj.1 (Subtype.ext (hM.2.2 _ hxM _ hyM h2)))).elim
  · exact Or.inl ⟨hxM, hyN, hxN, hyM⟩
  · exact Or.inr ⟨hxN, hyM, hxM, hyN⟩
  · exact (hadj.2.elim (fun h1 ↦ hadj.1 (Subtype.ext (hN.2.1 _ hxN _ hyN h1)))
      (fun h2 ↦ hadj.1 (Subtype.ext (hN.2.2 _ hxN _ hyN h2)))).elim

private lemma path_alternating_endpoint {A B : Type*} [DecidableEq A] [DecidableEq B]
    {k₁ k₂ : ℕ} {M N : Finset (A × B)}
    (hM : IsBipartiteKMatching k₁ M) (hN : IsBipartiteKMatching k₂ N) :
    ∀ {u y v : {e // e ∈ symmDiff M N}} (huy : (symmDiffEdgeGraph M N).Adj u y)
      (p : (symmDiffEdgeGraph M N).Walk y v), (SimpleGraph.Walk.cons huy p).IsPath →
      ((u.1.2 = y.1.2 →
          ((v.1 ∈ N ↔ u.1 ∈ N) → v.1.1 ∈ matchedLeft M ∧ v.1.1 ∈ matchedLeft N) ∧
          ((v.1 ∈ N ↔ u.1 ∉ N) → v.1.2 ∈ matchedRight M ∧ v.1.2 ∈ matchedRight N)) ∧
       (u.1.1 = y.1.1 →
          ((v.1 ∈ N ↔ u.1 ∈ N) → v.1.2 ∈ matchedRight M ∧ v.1.2 ∈ matchedRight N) ∧
          ((v.1 ∈ N ↔ u.1 ∉ N) → v.1.1 ∈ matchedLeft M ∧ v.1.1 ∈ matchedLeft N))) := by
  intro u y v huy p hp; induction p generalizing u with
  | nil =>
    have hbip := symmDiffEdgeGraph_bipartite hM hN huy
    refine ⟨fun h2 ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩, fun h1 ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩⟩
    · exfalso; rcases hbip with ⟨_, hyN, huN, _⟩ | ⟨huN, _, _, hyN⟩ <;> tauto
    · rcases hbip with ⟨huM, hyN, _, _⟩ | ⟨huN, hyM, _, _⟩
      · exact ⟨h2 ▸ Finset.mem_image_of_mem Prod.snd huM, Finset.mem_image_of_mem Prod.snd hyN⟩
      · exact ⟨Finset.mem_image_of_mem Prod.snd hyM, h2 ▸ Finset.mem_image_of_mem Prod.snd huN⟩
    · exfalso; rcases hbip with ⟨_, hyN, huN, _⟩ | ⟨huN, _, _, hyN⟩ <;> tauto
    · rcases hbip with ⟨huM, hyN, _, _⟩ | ⟨huN, hyM, _, _⟩
      · exact ⟨h1 ▸ Finset.mem_image_of_mem Prod.fst huM, Finset.mem_image_of_mem Prod.fst hyN⟩
      · exact ⟨Finset.mem_image_of_mem Prod.fst hyM, h1 ▸ Finset.mem_image_of_mem Prod.fst huN⟩
  | @cons y z v hyz q ih =>
    have huz : u ≠ z := fun h ↦ by
      subst h; have hnd := hp.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
      exact hnd.1 (Or.inr (SimpleGraph.Walk.start_mem_support q))
    have hbip1 := symmDiffEdgeGraph_bipartite hM hN huy
    have hbip2 := symmDiffEdgeGraph_bipartite hM hN hyz
    have hy_opp : y.1 ∈ N ↔ u.1 ∉ N := by
      rcases hbip1 with ⟨_, hyN, huN, _⟩ | ⟨huN, _, _, hyN⟩ <;> tauto
    refine ⟨fun h2 ↦ ?_, fun h1 ↦ ?_⟩
    · have hyz1 : y.1.1 = z.1.1 := hyz.2.resolve_right fun h_r ↦ by
        rcases hbip1 with ⟨huM, _, _, hyM⟩ | ⟨huN, _, _, hyN⟩ <;>
          rcases hbip2 with ⟨hyM', hzN, _, _⟩ | ⟨hyN', hzM, _, _⟩
        · exact hyM hyM'
        · exact huz (Subtype.ext (hM.2.2 _ huM _ hzM (h2.trans h_r)))
        · exact huz (Subtype.ext (hN.2.2 _ huN _ hzN (h2.trans h_r)))
        · exact hyN hyN'
      have step := (ih hyz hp.of_cons).2 hyz1
      exact ⟨fun hv ↦ step.2 (by tauto), fun hv ↦ step.1 (by tauto)⟩
    · have hyz2 : y.1.2 = z.1.2 := hyz.2.resolve_left fun h_l ↦ by
        rcases hbip1 with ⟨huM, _, _, hyM⟩ | ⟨huN, _, _, hyN⟩ <;>
          rcases hbip2 with ⟨hyM', hzN, _, _⟩ | ⟨hyN', hzM, _, _⟩
        · exact hyM hyM'
        · exact huz (Subtype.ext (hM.2.1 _ huM _ hzM (h1.trans h_l)))
        · exact huz (Subtype.ext (hN.2.1 _ huN _ hzN (h1.trans h_l)))
        · exact hyN hyN'
      have step := (ih hyz hp.of_cons).1 hyz2
      exact ⟨fun hv ↦ step.2 (by tauto), fun hv ↦ step.1 (by tauto)⟩

private lemma compFinset_left_sdiff_le_one {A B : Type*} [DecidableEq A] [DecidableEq B]
    {k₁ k₂ : ℕ} {M N : Finset (A × B)}
    (hM : IsBipartiteKMatching k₁ M) (hN : IsBipartiteKMatching k₂ N)
    (K : (symmDiffEdgeGraph M N).ConnectedComponent) :
    (matchedLeft (compFinset K ∩ N) \ matchedLeft M).card ≤ 1 := by
  rw [Finset.card_le_one]; intro a₁ ha₁ a₂ ha₂
  rcases Finset.mem_sdiff.mp ha₁ with ⟨ha₁K, ha₁nM⟩
  rcases Finset.mem_sdiff.mp ha₂ with ⟨ha₂K, ha₂nM⟩
  rcases mem_matchedLeft.mp ha₁K with ⟨b₁, hb₁⟩; rcases mem_matchedLeft.mp ha₂K with ⟨b₂, hb₂⟩
  rcases Finset.mem_inter.mp hb₁ with ⟨he₁K, he₁N⟩
  rcases Finset.mem_inter.mp hb₂ with ⟨he₂K, he₂N⟩
  obtain ⟨h₁sd, hc₁⟩ := mem_compFinset.mp he₁K; obtain ⟨h₂sd, hc₂⟩ := mem_compFinset.mp he₂K
  by_contra hne_a
  obtain ⟨p, hp⟩ := (SimpleGraph.ConnectedComponent.eq.mp (hc₁.trans hc₂.symm)).exists_isPath
  cases p with
  | nil => exact hne_a rfl
  | @cons _ y _ huy q =>
    have hu2 : b₁ = y.1.2 := huy.2.resolve_left fun (hl : a₁ = y.1.1) ↦ by
      rcases symmDiffEdgeGraph_bipartite hM hN huy with ⟨huM, _, _, _⟩ | ⟨_, hyM, _, _⟩
      · exact ha₁nM (Finset.mem_image_of_mem Prod.fst huM)
      · exact ha₁nM (hl.symm ▸ Finset.mem_image_of_mem Prod.fst hyM)
    exact ha₂nM (((path_alternating_endpoint hM hN huy q hp).1 hu2).1 (by simp [he₁N, he₂N])).1

private lemma compFinset_right_sdiff_le_one {A B : Type*} [DecidableEq A] [DecidableEq B]
    {k₁ k₂ : ℕ} {M N : Finset (A × B)}
    (hM : IsBipartiteKMatching k₁ M) (hN : IsBipartiteKMatching k₂ N)
    (K : (symmDiffEdgeGraph M N).ConnectedComponent) :
    (matchedRight (compFinset K ∩ N) \ matchedRight M).card ≤ 1 := by
  rw [Finset.card_le_one]; intro b₁ hb₁ b₂ hb₂
  rcases Finset.mem_sdiff.mp hb₁ with ⟨hb₁K, hb₁nM⟩
  rcases Finset.mem_sdiff.mp hb₂ with ⟨hb₂K, hb₂nM⟩
  rcases mem_matchedRight.mp hb₁K with ⟨a₁, ha₁⟩; rcases mem_matchedRight.mp hb₂K with ⟨a₂, ha₂⟩
  rcases Finset.mem_inter.mp ha₁ with ⟨he₁K, he₁N⟩
  rcases Finset.mem_inter.mp ha₂ with ⟨he₂K, he₂N⟩
  obtain ⟨h₁sd, hc₁⟩ := mem_compFinset.mp he₁K; obtain ⟨h₂sd, hc₂⟩ := mem_compFinset.mp he₂K
  by_contra hne_b
  obtain ⟨p, hp⟩ := (SimpleGraph.ConnectedComponent.eq.mp (hc₁.trans hc₂.symm)).exists_isPath
  cases p with
  | nil => exact hne_b rfl
  | @cons _ y _ huy q =>
    have hu1 : a₁ = y.1.1 := huy.2.resolve_right fun (hr : b₁ = y.1.2) ↦ by
      rcases symmDiffEdgeGraph_bipartite hM hN huy with ⟨huM, _, _, _⟩ | ⟨_, hyM, _, _⟩
      · exact hb₁nM (Finset.mem_image_of_mem Prod.snd huM)
      · exact hb₁nM (hr.symm ▸ Finset.mem_image_of_mem Prod.snd hyM)
    exact hb₂nM (((path_alternating_endpoint hM hN huy q hp).2 hu1).1 (by simp [he₁N, he₂N])).1

private lemma closed_card_inter_le {A B : Type*} [DecidableEq A] [DecidableEq B]
    {k₁ k₂ : ℕ} {M N C : Finset (A × B)}
    (hM : IsBipartiteKMatching k₁ M) (hN : IsBipartiteKMatching k₂ N)
    (hC : IsSymmDiffClosed M N C) (hle1 : (matchedLeft (C ∩ N) \ matchedLeft M).card ≤ 1) :
    (C ∩ N).card ≤ (C ∩ M).card + 1 := by
  have hsub : matchedLeft (C ∩ N) ⊆
      (matchedLeft (C ∩ N) \ matchedLeft M) ∪ matchedLeft (C ∩ M) := fun a ha ↦ by
    by_cases haM : a ∈ matchedLeft M
    · refine Finset.mem_union_right _ ?_
      rcases mem_matchedLeft.mp ha with ⟨b, hb⟩; rcases Finset.mem_inter.mp hb with ⟨heC, heN⟩
      rcases mem_matchedLeft.mp haM with ⟨b', hb'⟩
      by_cases hb'N : (a, b') ∈ N
      · cases hN.2.1 (a, b') hb'N (a, b) heN rfl
        exact (Finset.mem_symmDiff.mp (hC.1 heC)).elim (fun ⟨_, hn⟩ ↦ (hn heN).elim)
          (fun ⟨_, hm⟩ ↦ (hm hb').elim)
      · exact mem_matchedLeft.mpr ⟨b', Finset.mem_inter.mpr
          ⟨hC.2 (a, b) heC (a, b') (Finset.mem_symmDiff.mpr (Or.inl ⟨hb', hb'N⟩)) (Or.inl rfl),
            hb'⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, haM⟩)
  have hcN := (hN.subset (Finset.inter_subset_right (s₁ := C))).card_matchedLeft
  have hcM := (hM.subset (Finset.inter_subset_right (s₁ := C))).card_matchedLeft
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega

private lemma walk_symm_graph {A B : Type*} [DecidableEq A] [DecidableEq B]
    {M N : Finset (A × B)} {x y : {e // e ∈ symmDiff M N}}
    (w : (symmDiffEdgeGraph M N).Walk x y) :
    ∀ (hx' : x.1 ∈ symmDiff N M) (hy' : y.1 ∈ symmDiff N M),
      (symmDiffEdgeGraph N M).Reachable ⟨x.1, hx'⟩ ⟨y.1, hy'⟩ := by
  induction w with
  | nil => intro _ _; exact SimpleGraph.Reachable.refl _
  | @cons u z _ hadj _ ih =>
    intro hx' hy'
    have hz' : z.1 ∈ symmDiff N M := by simp [symmDiff_comm]
    have hadj' : (symmDiffEdgeGraph N M).Adj ⟨u.1, hx'⟩ ⟨z.1, hz'⟩ :=
      ⟨fun h ↦ hadj.1 (Subtype.ext (Subtype.mk.inj h)), hadj.2⟩
    exact hadj'.reachable.trans (ih hz' hy')

private lemma compFinset_symm_exists {A B : Type*} [DecidableEq A] [DecidableEq B]
    {M N : Finset (A × B)} (K : (symmDiffEdgeGraph M N).ConnectedComponent) :
    ∃ K' : (symmDiffEdgeGraph N M).ConnectedComponent, compFinset K' = compFinset K := by
  obtain ⟨⟨e₀, he₀⟩, hK⟩ := K.exists_rep
  have he₀' : e₀ ∈ symmDiff N M := by simpa [symmDiff_comm] using he₀
  refine ⟨(symmDiffEdgeGraph N M).connectedComponentMk ⟨e₀, he₀'⟩, ?_⟩
  ext e; rw [← hK]
  change e ∈ compFinset _ ↔ e ∈ compFinset ((symmDiffEdgeGraph M N).connectedComponentMk ⟨e₀, he₀⟩)
  rw [mem_compFinset, mem_compFinset]; constructor
  · rintro ⟨hsd', hc'⟩
    have hsd : e ∈ symmDiff M N := by simpa [symmDiff_comm] using hsd'
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.eq.mp hc'
    exact ⟨hsd, SimpleGraph.ConnectedComponent.eq.mpr (walk_symm_graph w hsd he₀)⟩
  · rintro ⟨hsd, hc⟩
    have hsd' : e ∈ symmDiff N M := by simpa [symmDiff_comm] using hsd
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.eq.mp hc
    exact ⟨hsd', SimpleGraph.ConnectedComponent.eq.mpr (walk_symm_graph w hsd' he₀')⟩

private lemma compFinset_card_inter_bounds {A B : Type*} [DecidableEq A] [DecidableEq B]
    {k₁ k₂ : ℕ} {M N : Finset (A × B)}
    (hM : IsBipartiteKMatching k₁ M) (hN : IsBipartiteKMatching k₂ N)
    (K : (symmDiffEdgeGraph M N).ConnectedComponent) :
    (compFinset K ∩ N).card ≤ (compFinset K ∩ M).card + 1 ∧
      (compFinset K ∩ M).card ≤ (compFinset K ∩ N).card + 1 := by
  refine ⟨closed_card_inter_le hM hN (isSymmDiffClosed_compFinset K)
    (compFinset_left_sdiff_le_one hM hN K), ?_⟩
  obtain ⟨K', hK'⟩ := compFinset_symm_exists K; rw [← hK']
  exact closed_card_inter_le hN hM (isSymmDiffClosed_compFinset K')
    (compFinset_left_sdiff_le_one hN hM K')

private lemma mExcess_compFinset_no_new {A B : Type*} [DecidableEq A] [DecidableEq B]
    {k₁ k₂ : ℕ} {M N : Finset (A × B)}
    (hM : IsBipartiteKMatching k₁ M) (hN : IsBipartiteKMatching k₂ N)
    {K : (symmDiffEdgeGraph M N).ConnectedComponent}
    (hKM : (compFinset K ∩ M).card = (compFinset K ∩ N).card + 1) :
    matchedLeft (compFinset K ∩ N) \ matchedLeft M = ∅ ∧
      matchedRight (compFinset K ∩ N) \ matchedRight M = ∅ := by
  refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun a₁ ha₁ ↦ ?_,
    Finset.eq_empty_iff_forall_notMem.mpr fun b₁ hb₁ ↦ ?_⟩
  · rcases Finset.mem_sdiff.mp ha₁ with ⟨haK, hanM⟩; rcases mem_matchedLeft.mp haK with ⟨b₁, hb₁⟩
    rcases Finset.mem_inter.mp hb₁ with ⟨he₁K, he₁N⟩
    obtain ⟨h₁sd, hc₁⟩ := mem_compFinset.mp he₁K
    have hsubR : matchedRight (compFinset K ∩ M) ⊆ matchedRight (compFinset K ∩ N) :=
      fun b₂ hb₂ ↦ by
        rcases mem_matchedRight.mp hb₂ with ⟨a₂, ha₂⟩
        rcases Finset.mem_inter.mp ha₂ with ⟨he₂K, he₂M⟩
        obtain ⟨h₂sd, hc₂⟩ := mem_compFinset.mp he₂K
        have he₂nN : (a₂, b₂) ∉ N := fun h ↦
          (Finset.mem_symmDiff.mp h₂sd).elim (fun ⟨_, hn⟩ ↦ hn h) (fun ⟨_, hm⟩ ↦ hm he₂M)
        obtain ⟨p, hp⟩ := (SimpleGraph.ConnectedComponent.eq.mp (hc₁.trans hc₂.symm)).exists_isPath
        cases p with
        | nil => exact (he₂nN he₁N).elim
        | @cons _ y _ huy q =>
          have hu2 : b₁ = y.1.2 := huy.2.resolve_left fun (hl : a₁ = y.1.1) ↦ by
            rcases symmDiffEdgeGraph_bipartite hM hN huy with ⟨huM, _, _, _⟩ | ⟨_, hyM, _, _⟩
            · exact hanM (Finset.mem_image_of_mem Prod.fst huM)
            · exact hanM (hl.symm ▸ Finset.mem_image_of_mem Prod.fst hyM)
          have hv := ((path_alternating_endpoint hM hN huy q hp).1 hu2).2 (by simp [he₁N, he₂nN])
          rcases mem_matchedRight.mp hv.2 with ⟨a', ha'N⟩
          by_cases ha'M : (a', b₂) ∈ M
          · cases hM.2.2 (a', b₂) ha'M (a₂, b₂) he₂M rfl; exact (he₂nN ha'N).elim
          · exact mem_matchedRight.mpr ⟨a', Finset.mem_inter.mpr
              ⟨(isSymmDiffClosed_compFinset K).2 (a₂, b₂) he₂K (a', b₂)
                (Finset.mem_symmDiff.mpr (Or.inr ⟨ha'N, ha'M⟩)) (Or.inr rfl), ha'N⟩⟩
    have hcM := (hM.subset (Finset.inter_subset_right (s₁ := compFinset K))).card_matchedRight
    have hcN := (hN.subset (Finset.inter_subset_right (s₁ := compFinset K))).card_matchedRight
    have := Finset.card_le_card hsubR; omega
  · rcases Finset.mem_sdiff.mp hb₁ with ⟨hbK, hbnM⟩; rcases mem_matchedRight.mp hbK with ⟨a₁, ha₁⟩
    rcases Finset.mem_inter.mp ha₁ with ⟨he₁K, he₁N⟩
    obtain ⟨h₁sd, hc₁⟩ := mem_compFinset.mp he₁K
    have hsubL : matchedLeft (compFinset K ∩ M) ⊆ matchedLeft (compFinset K ∩ N) :=
      fun a₂ ha₂ ↦ by
        rcases mem_matchedLeft.mp ha₂ with ⟨b₂, hb₂⟩
        rcases Finset.mem_inter.mp hb₂ with ⟨he₂K, he₂M⟩
        obtain ⟨h₂sd, hc₂⟩ := mem_compFinset.mp he₂K
        have he₂nN : (a₂, b₂) ∉ N := fun h ↦
          (Finset.mem_symmDiff.mp h₂sd).elim (fun ⟨_, hn⟩ ↦ hn h) (fun ⟨_, hm⟩ ↦ hm he₂M)
        obtain ⟨p, hp⟩ := (SimpleGraph.ConnectedComponent.eq.mp (hc₁.trans hc₂.symm)).exists_isPath
        cases p with
        | nil => exact (he₂nN he₁N).elim
        | @cons _ y _ huy q =>
          have hu1 : a₁ = y.1.1 := huy.2.resolve_right fun (hr : b₁ = y.1.2) ↦ by
            rcases symmDiffEdgeGraph_bipartite hM hN huy with ⟨huM, _, _, _⟩ | ⟨_, hyM, _, _⟩
            · exact hbnM (Finset.mem_image_of_mem Prod.snd huM)
            · exact hbnM (hr.symm ▸ Finset.mem_image_of_mem Prod.snd hyM)
          have hv := ((path_alternating_endpoint hM hN huy q hp).2 hu1).2 (by simp [he₁N, he₂nN])
          rcases mem_matchedLeft.mp hv.2 with ⟨b', hb'N⟩
          by_cases hb'M : (a₂, b') ∈ M
          · cases hM.2.1 (a₂, b') hb'M (a₂, b₂) he₂M rfl; exact (he₂nN hb'N).elim
          · exact mem_matchedLeft.mpr ⟨b', Finset.mem_inter.mpr
              ⟨(isSymmDiffClosed_compFinset K).2 (a₂, b₂) he₂K (a₂, b')
                (Finset.mem_symmDiff.mpr (Or.inr ⟨hb'N, hb'M⟩)) (Or.inl rfl), hb'N⟩⟩
    have hcM := (hM.subset (Finset.inter_subset_right (s₁ := compFinset K))).card_matchedLeft
    have hcN := (hN.subset (Finset.inter_subset_right (s₁ := compFinset K))).card_matchedLeft
    have := Finset.card_le_card hsubL; omega

private lemma compFinset_nonempty {A B : Type*} [DecidableEq A] [DecidableEq B]
    {M N : Finset (A × B)} (K : (symmDiffEdgeGraph M N).ConnectedComponent) :
    (compFinset K).Nonempty := by
  obtain ⟨x, rfl⟩ := K.exists_rep; exact ⟨x.1, mem_compFinset.mpr ⟨x.2, rfl⟩⟩

private lemma sum_compFinset_inter_card {A B : Type*} [DecidableEq A] [DecidableEq B]
    (M N S : Finset (A × B)) [Fintype (symmDiffEdgeGraph M N).ConnectedComponent] :
    ∑ K : (symmDiffEdgeGraph M N).ConnectedComponent, (compFinset K ∩ S).card =
      (symmDiff M N ∩ S).card := by
  classical
  rw [← Finset.card_biUnion]
  · congr 1; ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter, mem_compFinset]
    exact ⟨fun ⟨_, ⟨hsd, _⟩, heS⟩ ↦ ⟨hsd, heS⟩, fun ⟨hsd, heS⟩ ↦ ⟨_, ⟨hsd, rfl⟩, heS⟩⟩
  · intro K₁ _ K₂ _ hne; refine Finset.disjoint_left.mpr fun e h₁ h₂ ↦ hne ?_
    exact (mem_compFinset.mp (Finset.mem_inter.mp h₁).1).2.symm.trans
      (mem_compFinset.mp (Finset.mem_inter.mp h₂).1).2

private lemma symmDiff_sdiff_eq {E : Type*} [DecidableEq E] {M N C : Finset E}
    (hC : C ⊆ symmDiff M N) : symmDiff M (symmDiff N C) = symmDiff M N \ C := by
  ext e; have : e ∈ C → (e ∈ M ∧ e ∉ N) ∨ (e ∈ N ∧ e ∉ M) := fun h ↦ Finset.mem_symmDiff.mp (hC h)
  simp only [Finset.mem_symmDiff, Finset.mem_sdiff]; tauto

private lemma matched_sdiff_subset_symmDiff_inter {A B : Type*} [DecidableEq A] [DecidableEq B]
    (M N : Finset (A × B)) :
    matchedLeft N \ matchedLeft M ⊆ matchedLeft (symmDiff M N ∩ N) \ matchedLeft M ∧
      matchedRight N \ matchedRight M ⊆ matchedRight (symmDiff M N ∩ N) \ matchedRight M := by
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rcases Finset.mem_sdiff.mp ha with ⟨haN, hanM⟩; rcases mem_matchedLeft.mp haN with ⟨b, hbN⟩
    exact Finset.mem_sdiff.mpr ⟨mem_matchedLeft.mpr ⟨b, Finset.mem_inter.mpr
      ⟨Finset.mem_symmDiff.mpr (Or.inr ⟨hbN, fun h ↦ hanM (mem_matchedLeft.mpr ⟨b, h⟩)⟩), hbN⟩⟩,
      hanM⟩
  · rcases Finset.mem_sdiff.mp hb with ⟨hbN, hbnM⟩; rcases mem_matchedRight.mp hbN with ⟨a, haN⟩
    exact Finset.mem_sdiff.mpr ⟨mem_matchedRight.mpr ⟨a, Finset.mem_inter.mpr
      ⟨Finset.mem_symmDiff.mpr (Or.inr ⟨haN, fun h ↦ hbnM (mem_matchedRight.mpr ⟨a, h⟩)⟩), haN⟩⟩,
      hbnM⟩

/-- Locality for ordinary bipartite $k$-matchings: if `M` is a bipartite $k$-matching on finite
vertex types `A` and `B` that does not have minimum total cost, there exists a strictly cheaper
bipartite $k$-matching `M'` introducing at most one new left vertex and at most one new right
vertex compared to `M`. -/
theorem exists_cheaper_isBipartiteKMatching_local {A B : Type*} [Finite A] [Finite B]
    [DecidableEq A] [DecidableEq B] {k : ℕ} {cost : A × B → ℝ}
    {M : Finset (A × B)} (hM : IsBipartiteKMatching k M)
    (hcheaper : ∃ M'', IsBipartiteKMatching k M'' ∧ matchingCost cost M'' < matchingCost cost M) :
    ∃ M', IsBipartiteKMatching k M' ∧
      matchingCost cost M' < matchingCost cost M ∧
      (matchedLeft M' \ matchedLeft M).card ≤ 1 ∧
      (matchedRight M' \ matchedRight M).card ≤ 1 := by
  classical
  let _ : Fintype A := Fintype.ofFinite A; let _ : Fintype B := Fintype.ofFinite B
  let S := (bipartiteKMatchings A B k).filter fun N ↦ matchingCost cost N < matchingCost cost M
  obtain ⟨M'', hM'', hlt⟩ := hcheaper
  obtain ⟨N, hNS, hNmin⟩ := Finset.exists_min_image S (fun X ↦ (symmDiff M X).card)
    ⟨M'', Finset.mem_filter.mpr ⟨mem_bipartiteKMatchings.mpr hM'', hlt⟩⟩
  rcases Finset.mem_filter.mp hNS with ⟨hNmem, hNlt⟩
  have hN : IsBipartiteKMatching k N := mem_bipartiteKMatchings.mp hNmem
  have no_proper_balanced : ∀ C : Finset (A × B),
      IsSymmDiffClosed M N C → C.Nonempty → C ≠ symmDiff M N →
      (C ∩ M).card ≠ (C ∩ N).card := fun C hC hCne hCne_all hbal ↦ by
    have hMC : IsBipartiteKMatching k (symmDiff M C) := by
      have : (M \ C).card + (C ∩ N).card = k := by
        rw [← hbal, Finset.inter_comm]; exact (Finset.card_sdiff_add_card_inter M C).trans hM.1
      exact this ▸ isBipartiteKMatching_symmDiff_of_closed hM hN hC
    have hNC : IsBipartiteKMatching k (symmDiff N C) := by
      have : (N \ C).card + (C ∩ M).card = k := by
        rw [hbal, Finset.inter_comm]; exact (Finset.card_sdiff_add_card_inter N C).trans hN.1
      exact this ▸ isBipartiteKMatching_symmDiff_of_closed hN hM (symmDiff_closed_symm hC)
    have hsum := symmDiff_cost_switch cost hC.1
    have hlt_or : matchingCost cost (symmDiff M C) < matchingCost cost M ∨
        matchingCost cost (symmDiff N C) < matchingCost cost M := by
      by_contra hnot; push Not at hnot; linarith
    rcases hlt_or with hlt1 | hlt2
    · have hle := hNmin _ (Finset.mem_filter.mpr ⟨mem_bipartiteKMatchings.mpr hMC, hlt1⟩)
      rw [symmDiff_symmDiff_cancel_left M C] at hle
      have := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hC.1, hCne_all⟩); omega
    · have hle := hNmin _ (Finset.mem_filter.mpr ⟨mem_bipartiteKMatchings.mpr hNC, hlt2⟩)
      rw [symmDiff_sdiff_eq hC.1] at hle
      have := Finset.card_lt_card (Finset.sdiff_ssubset hC.1 hCne); omega
  have h_tot_bal : (symmDiff M N ∩ M).card = (symmDiff M N ∩ N).card := by
    have h1 : symmDiff M N ∩ M = M \ N := by
      ext e; simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_sdiff]; tauto
    have h2 : symmDiff M N ∩ N = N \ M := by
      ext e; simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_sdiff]; tauto
    rw [h1, h2]; have := (Finset.card_sdiff_add_card_inter M N).trans hM.1
    have := (Finset.inter_comm N M ▸ Finset.card_sdiff_add_card_inter N M).trans hN.1; omega
  have hsubMN := matched_sdiff_subset_symmDiff_inter M N
  by_cases hex_bal : ∃ K : (symmDiffEdgeGraph M N).ConnectedComponent,
      (compFinset K ∩ M).card = (compFinset K ∩ N).card
  · obtain ⟨K, hKbal⟩ := hex_bal
    have hKall : compFinset K = symmDiff M N := by
      by_contra hne
      exact no_proper_balanced _ (isSymmDiffClosed_compFinset K) (compFinset_nonempty K) hne hKbal
    exact ⟨N, hN, hNlt,
      (Finset.card_le_card hsubMN.1).trans (hKall ▸ compFinset_left_sdiff_le_one hM hN K),
      (Finset.card_le_card hsubMN.2).trans (hKall ▸ compFinset_right_sdiff_le_one hM hN K)⟩
  · push Not at hex_bal
    obtain ⟨e₀, he₀⟩ : (symmDiff M N).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
      lt_irrefl _ (symmDiff_eq_bot.mp hemp ▸ hNlt)
    let K₀ := (symmDiffEdgeGraph M N).connectedComponentMk ⟨e₀, he₀⟩
    have hex_M : ∃ K : (symmDiffEdgeGraph M N).ConnectedComponent,
        (compFinset K ∩ M).card = (compFinset K ∩ N).card + 1 := by
      by_contra hnoM; push Not at hnoM
      have hle : ∀ K, (compFinset K ∩ M).card + 1 ≤ (compFinset K ∩ N).card := fun K ↦ by
        have := (compFinset_card_inter_bounds hM hN K).2; have := hex_bal K; have := hnoM K; omega
      have hlt_sum : ∑ K, (compFinset K ∩ M).card < ∑ K, (compFinset K ∩ N).card :=
        Finset.sum_lt_sum (fun K _ ↦ by have := hle K; omega)
          ⟨K₀, Finset.mem_univ K₀, by have := hle K₀; omega⟩
      rw [sum_compFinset_inter_card, sum_compFinset_inter_card] at hlt_sum; omega
    have hex_N : ∃ K : (symmDiffEdgeGraph M N).ConnectedComponent,
        (compFinset K ∩ N).card = (compFinset K ∩ M).card + 1 := by
      by_contra hnoN; push Not at hnoN
      have hle : ∀ K, (compFinset K ∩ N).card + 1 ≤ (compFinset K ∩ M).card := fun K ↦ by
        have := (compFinset_card_inter_bounds hM hN K).1; have := hex_bal K; have := hnoN K; omega
      have hlt_sum : ∑ K, (compFinset K ∩ N).card < ∑ K, (compFinset K ∩ M).card :=
        Finset.sum_lt_sum (fun K _ ↦ by have := hle K; omega)
          ⟨K₀, Finset.mem_univ K₀, by have := hle K₀; omega⟩
      rw [sum_compFinset_inter_card, sum_compFinset_inter_card] at hlt_sum; omega
    obtain ⟨K_M, hKM⟩ := hex_M; obtain ⟨K_N, hKN⟩ := hex_N
    have hdisj : Disjoint (compFinset K_M) (compFinset K_N) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ (fun h : K_M = K_N ↦ by subst h; omega)
        ((mem_compFinset.mp h1).2.symm.trans (mem_compFinset.mp h2).2)
    let C := compFinset K_M ∪ compFinset K_N
    have hC_bal : (C ∩ M).card = (C ∩ N).card := by
      have hd1 : Disjoint (compFinset K_M ∩ M) (compFinset K_N ∩ M) :=
        hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
      have hd2 : Disjoint (compFinset K_M ∩ N) (compFinset K_N ∩ N) :=
        hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
      rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
        Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]; omega
    have hCall : C = symmDiff M N := by
      by_contra hne
      exact no_proper_balanced C
        (symmDiff_closed_union (isSymmDiffClosed_compFinset K_M) (isSymmDiffClosed_compFinset K_N))
        ((compFinset_nonempty K_M).mono Finset.subset_union_left) hne hC_bal
    have hKM_emp := mExcess_compFinset_no_new hM hN hKM
    have hL : matchedLeft (symmDiff M N ∩ N) \ matchedLeft M ⊆
        matchedLeft (compFinset K_N ∩ N) \ matchedLeft M := by
      rw [← hCall, Finset.union_inter_distrib_right]; intro a ha
      rcases Finset.mem_sdiff.mp ha with ⟨haU, hanM⟩; rcases mem_matchedLeft.mp haU with ⟨b, hbU⟩
      rcases Finset.mem_union.mp hbU with hbM | hbN
      · exfalso; have : a ∈ matchedLeft (compFinset K_M ∩ N) \ matchedLeft M :=
          Finset.mem_sdiff.mpr ⟨mem_matchedLeft.mpr ⟨b, hbM⟩, hanM⟩
        rw [hKM_emp.1] at this; exact Finset.notMem_empty a this
      · exact Finset.mem_sdiff.mpr ⟨mem_matchedLeft.mpr ⟨b, hbN⟩, hanM⟩
    have hR : matchedRight (symmDiff M N ∩ N) \ matchedRight M ⊆
        matchedRight (compFinset K_N ∩ N) \ matchedRight M := by
      rw [← hCall, Finset.union_inter_distrib_right]; intro b hb
      rcases Finset.mem_sdiff.mp hb with ⟨hbU, hbnM⟩; rcases mem_matchedRight.mp hbU with ⟨a, haU⟩
      rcases Finset.mem_union.mp haU with haM | haN
      · exfalso; have : b ∈ matchedRight (compFinset K_M ∩ N) \ matchedRight M :=
          Finset.mem_sdiff.mpr ⟨mem_matchedRight.mpr ⟨a, haM⟩, hbnM⟩
        rw [hKM_emp.2] at this; exact Finset.notMem_empty b this
      · exact Finset.mem_sdiff.mpr ⟨mem_matchedRight.mpr ⟨a, haN⟩, hbnM⟩
    exact ⟨N, hN, hNlt,
      (Finset.card_le_card (hsubMN.1.trans hL)).trans (compFinset_left_sdiff_le_one hM hN K_N),
      (Finset.card_le_card (hsubMN.2.trans hR)).trans (compFinset_right_sdiff_le_one hM hN K_N)⟩

/-- Nesting of minimum-cost ordinary bipartite matchings: if `M` is any minimum-cost
`(k - 1)`-matching on the induced subgraph `(A, B - b₀)` (so `b₀ ∉ matchedRight M`) and a
`k`-matching exists on `(A, B)`, then there exists a minimum-cost `k`-matching `N` on `(A, B)`
such that `matchedLeft M ⊆ matchedLeft N` and `#(matchedLeft N \ matchedLeft M) = 1`. -/
theorem exists_minCost_isBipartiteKMatching_nesting {A B : Type*} [Finite A] [Finite B]
    [DecidableEq A] [DecidableEq B] {k : ℕ} (hk1 : 1 ≤ k) (b₀ : B) (cost : A × B → ℝ)
    {M : Finset (A × B)} (hM : IsBipartiteKMatching (k - 1) M) (hb₀ : b₀ ∉ matchedRight M)
    (hM_min : ∀ X, IsBipartiteKMatching (k - 1) X → b₀ ∉ matchedRight X →
      matchingCost cost M ≤ matchingCost cost X)
    (hfeas : ∃ Y : Finset (A × B), IsBipartiteKMatching k Y) :
    ∃ N : Finset (A × B),
      IsBipartiteKMatching k N ∧
      (∀ Y, IsBipartiteKMatching k Y → matchingCost cost N ≤ matchingCost cost Y) ∧
      matchedLeft M ⊆ matchedLeft N ∧
      (matchedLeft N \ matchedLeft M).card = 1 := by
  classical
  let _ : Fintype A := Fintype.ofFinite A; let _ : Fintype B := Fintype.ofFinite B
  obtain ⟨Y₀, hY₀⟩ := hfeas
  obtain ⟨N₀, hN₀mem, hN₀min⟩ := Finset.exists_min_image (bipartiteKMatchings A B k)
    (matchingCost cost) ⟨Y₀, mem_bipartiteKMatchings.mpr hY₀⟩
  let Opt := (bipartiteKMatchings A B k).filter fun X ↦ matchingCost cost X = matchingCost cost N₀
  obtain ⟨N, hNOpt, hNsd_min⟩ := Finset.exists_min_image Opt (fun X ↦ (symmDiff M X).card)
    ⟨N₀, Finset.mem_filter.mpr ⟨hN₀mem, rfl⟩⟩
  rcases Finset.mem_filter.mp hNOpt with ⟨hNmem, hNcost⟩
  have hN : IsBipartiteKMatching k N := mem_bipartiteKMatchings.mp hNmem
  have hN_opt : ∀ Y, IsBipartiteKMatching k Y → matchingCost cost N ≤ matchingCost cost Y :=
    fun Y hY ↦ hNcost.trans_le (hN₀min Y (mem_bipartiteKMatchings.mpr hY))
  have no_balanced_avoid_b₀ : ∀ C : Finset (A × B),
      IsSymmDiffClosed M N C → C.Nonempty → b₀ ∉ matchedRight (C ∩ N) →
      (C ∩ M).card ≠ (C ∩ N).card := fun C hC ⟨x, hxC⟩ hb₀C hbal ↦ by
    have hMC : IsBipartiteKMatching (k - 1) (symmDiff M C) := by
      have : (M \ C).card + (C ∩ N).card = k - 1 := by
        rw [← hbal, Finset.inter_comm]; exact (Finset.card_sdiff_add_card_inter M C).trans hM.1
      exact this ▸ isBipartiteKMatching_symmDiff_of_closed hM hN hC
    have hNC : IsBipartiteKMatching k (symmDiff N C) := by
      have : (N \ C).card + (C ∩ M).card = k := by
        rw [hbal, Finset.inter_comm]; exact (Finset.card_sdiff_add_card_inter N C).trans hN.1
      exact this ▸ isBipartiteKMatching_symmDiff_of_closed hN hM (symmDiff_closed_symm hC)
    have hb₀_MC : b₀ ∉ matchedRight (symmDiff M C) := by
      have hunion : symmDiff M C = (M \ C) ∪ (C ∩ N) := by
        rw [Finset.symmDiff_def, sdiff_eq_inter_of_subset_symmDiff hC.1]
      intro hb; rcases mem_matchedRight.mp hb with ⟨a, ha⟩
      exact (Finset.mem_union.mp (hunion ▸ ha)).elim
        (fun h ↦ hb₀ (mem_matchedRight.mpr ⟨a, (Finset.mem_sdiff.mp h).1⟩))
        (fun h ↦ hb₀C (mem_matchedRight.mpr ⟨a, h⟩))
    have hsum := symmDiff_cost_switch cost hC.1
    have hgeM := hM_min _ hMC hb₀_MC; have hgeN := hN_opt _ hNC
    have hle_sd := hNsd_min (symmDiff N C)
      (Finset.mem_filter.mpr ⟨mem_bipartiteKMatchings.mpr hNC, by linarith⟩)
    rw [symmDiff_sdiff_eq hC.1] at hle_sd
    have := Finset.card_lt_card (Finset.sdiff_ssubset hC.1 ⟨x, hxC⟩); omega
  have no_M_excess : ∀ K : (symmDiffEdgeGraph M N).ConnectedComponent,
      (compFinset K ∩ M).card ≤ (compFinset K ∩ N).card := fun K_M ↦ by
    by_contra hgt
    have hKM : (compFinset K_M ∩ M).card = (compFinset K_M ∩ N).card + 1 := by
      have := (compFinset_card_inter_bounds hM hN K_M).2; omega
    have hdiff : (symmDiff M N ∩ N).card = (symmDiff M N ∩ M).card + 1 := by
      have h1 : symmDiff M N ∩ M = M \ N := by
        ext e; simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_sdiff]; tauto
      have h2 : symmDiff M N ∩ N = N \ M := by
        ext e; simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_sdiff]; tauto
      rw [h1, h2]; have := (Finset.card_sdiff_add_card_inter M N).trans hM.1
      have := (Finset.inter_comm N M ▸ Finset.card_sdiff_add_card_inter N M).trans hN.1; omega
    let Pos := (Finset.univ : Finset (symmDiffEdgeGraph M N).ConnectedComponent).filter
      fun K ↦ (compFinset K ∩ N).card = (compFinset K ∩ M).card + 1
    have hPos_card : 2 ≤ Pos.card := by
      by_contra hlt2
      have hKM_not_Pos : K_M ∉ Pos := by
        simp only [Pos, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hPos_sub : Pos ⊆ Finset.univ.erase K_M := fun K hK ↦
        Finset.mem_erase.mpr ⟨fun heq ↦ hKM_not_Pos (heq ▸ hK), Finset.mem_univ K⟩
      have hsumN := sum_compFinset_inter_card M N N; have hsumM := sum_compFinset_inter_card M N M
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ K_M),
        ← Finset.sum_sdiff hPos_sub] at hsumN hsumM
      have h1 : ∑ K ∈ (Finset.univ.erase K_M) \ Pos, (compFinset K ∩ N).card ≤
          ∑ K ∈ (Finset.univ.erase K_M) \ Pos, (compFinset K ∩ M).card :=
        Finset.sum_le_sum fun K hK ↦ by
          have := (compFinset_card_inter_bounds hM hN K).1
          have hnPos := (Finset.mem_sdiff.mp hK).2
          simp only [Pos, Finset.mem_filter, Finset.mem_univ, true_and] at hnPos; omega
      have h2 : ∑ K ∈ Pos, (compFinset K ∩ N).card =
          ∑ K ∈ Pos, (compFinset K ∩ M).card + Pos.card := by
        rw [Finset.sum_congr rfl fun K hK ↦ (Finset.mem_filter.mp hK).2, Finset.sum_add_distrib,
          Finset.sum_const, smul_eq_mul, mul_one]
      omega
    obtain ⟨K₁, hK₁, K₂, hK₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < Pos.card)
    have hex_avoid : ∃ K_N ∈ Pos, b₀ ∉ matchedRight (compFinset K_N ∩ N) := by
      by_cases hb1 : b₀ ∈ matchedRight (compFinset K₁ ∩ N)
      · refine ⟨K₂, hK₂, fun hb2 ↦ hne12 ?_⟩
        rcases mem_matchedRight.mp hb1 with ⟨a₁, ha₁⟩; rcases mem_matchedRight.mp hb2 with ⟨a₂, ha₂⟩
        rcases Finset.mem_inter.mp ha₁ with ⟨he₁K₁, he₁N⟩
        rcases Finset.mem_inter.mp ha₂ with ⟨he₂K₂, he₂N⟩
        cases hN.2.2 (a₁, b₀) he₁N (a₂, b₀) he₂N rfl
        exact (mem_compFinset.mp he₁K₁).2.symm.trans (mem_compFinset.mp he₂K₂).2
      · exact ⟨K₁, hK₁, hb1⟩
    obtain ⟨K_N, hKN_Pos, hb₀_KN⟩ := hex_avoid
    have hKN := (Finset.mem_filter.mp hKN_Pos).2
    have hb₀_KM : b₀ ∉ matchedRight (compFinset K_M ∩ N) := fun hb ↦ by
      have : b₀ ∈ matchedRight (compFinset K_M ∩ N) \ matchedRight M :=
        Finset.mem_sdiff.mpr ⟨hb, hb₀⟩
      rw [(mExcess_compFinset_no_new hM hN hKM).2] at this; exact Finset.notMem_empty b₀ this
    let C := compFinset K_M ∪ compFinset K_N
    have hdisj : Disjoint (compFinset K_M) (compFinset K_N) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ (fun h : K_M = K_N ↦ by subst h; omega)
        ((mem_compFinset.mp h1).2.symm.trans (mem_compFinset.mp h2).2)
    have hC_bal : (C ∩ M).card = (C ∩ N).card := by
      have hd1 : Disjoint (compFinset K_M ∩ M) (compFinset K_N ∩ M) :=
        hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
      have hd2 : Disjoint (compFinset K_M ∩ N) (compFinset K_N ∩ N) :=
        hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
      rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
        Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]; omega
    have hb₀_C : b₀ ∉ matchedRight (C ∩ N) := by
      rw [Finset.union_inter_distrib_right]; intro hb
      rcases mem_matchedRight.mp hb with ⟨a, ha⟩
      exact (Finset.mem_union.mp ha).elim (fun h ↦ hb₀_KM (mem_matchedRight.mpr ⟨a, h⟩))
        (fun h ↦ hb₀_KN (mem_matchedRight.mpr ⟨a, h⟩))
    exact no_balanced_avoid_b₀ C
      (symmDiff_closed_union (isSymmDiffClosed_compFinset K_M) (isSymmDiffClosed_compFinset K_N))
      ((compFinset_nonempty K_M).mono Finset.subset_union_left) hb₀_C hC_bal
  have hsubL : matchedLeft M ⊆ matchedLeft N := by
    intro a haM; by_contra hanN; rcases mem_matchedLeft.mp haM with ⟨b, hbM⟩
    have hbN : (a, b) ∉ N := fun h ↦ hanN (mem_matchedLeft.mpr ⟨b, h⟩)
    have hsd : (a, b) ∈ symmDiff M N := Finset.mem_symmDiff.mpr (Or.inl ⟨hbM, hbN⟩)
    let K := (symmDiffEdgeGraph M N).connectedComponentMk ⟨(a, b), hsd⟩
    have heK : (a, b) ∈ compFinset K := mem_compFinset.mpr ⟨hsd, rfl⟩
    have hK_bal : (compFinset K ∩ M).card = (compFinset K ∩ N).card := by
      have := no_M_excess K; have := (compFinset_card_inter_bounds hM hN K).1
      by_contra hne; obtain ⟨K', hK'⟩ := compFinset_symm_exists K
      have hK'N : (compFinset K' ∩ N).card = (compFinset K' ∩ M).card + 1 := by rw [hK']; omega
      have hemp := (mExcess_compFinset_no_new hN hM hK'N).1; rw [hK'] at hemp
      have : a ∈ matchedLeft (compFinset K ∩ M) \ matchedLeft N :=
        Finset.mem_sdiff.mpr ⟨mem_matchedLeft.mpr ⟨b, Finset.mem_inter.mpr ⟨heK, hbM⟩⟩, hanN⟩
      rw [hemp] at this; exact Finset.notMem_empty a this
    have hb₀K : b₀ ∉ matchedRight (compFinset K ∩ N) := by
      intro hb₀K; rcases mem_matchedRight.mp hb₀K with ⟨a₀, ha₀⟩
      rcases Finset.mem_inter.mp ha₀ with ⟨he₀K, he₀N⟩
      obtain ⟨h₀sd, hc₀⟩ := mem_compFinset.mp he₀K
      obtain ⟨p, hp⟩ := (SimpleGraph.ConnectedComponent.eq.mp hc₀.symm).exists_isPath
      cases p with
      | nil => exact hbN he₀N
      | @cons _ y _ huy q =>
        have hu2 : b = y.1.2 := huy.2.resolve_left fun (hl : a = y.1.1) ↦ by
          rcases symmDiffEdgeGraph_bipartite hM hN huy with ⟨_, hyN, _, _⟩ | ⟨huN, _, _, _⟩
          · exact hanN (hl.symm ▸ Finset.mem_image_of_mem Prod.fst hyN)
          · exact hbN huN
        exact hb₀ (((path_alternating_endpoint hM hN huy q hp).1 hu2).2 (by simp [hbN, he₀N])).1
    exact no_balanced_avoid_b₀ (compFinset K) (isSymmDiffClosed_compFinset K)
      ⟨(a, b), heK⟩ hb₀K hK_bal
  refine ⟨N, hN, hN_opt, hsubL, ?_⟩
  have hadd := Finset.card_sdiff_add_card_eq_card hsubL
  rw [hM.card_matchedLeft, hN.card_matchedLeft] at hadd; omega

end LocalityAndNesting

end Papers.arxiv_2602_07563
