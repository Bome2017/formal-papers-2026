module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Heng, Yi Sun, Jianhua Guo, "An
   efficient recursive decomposition algorithm for undirected graphs", arXiv:2602.19189 (v1),
   https://arxiv.org/abs/2602.19189. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.AtomConvexity
public import Papers.arxiv_2602_19189.Convexity

/-!
# Atom Convexity, Prime Subgraph Persistence, and Corollary 3.6

This module formalizes the structural theory of convex subgraphs, prime subgraphs, and atoms from
Section 3 of Pei Heng, Yi Sun, and Jianhua Guo, *An efficient recursive
decomposition algorithm for undirected graphs* (`arXiv:2602.19189v1`), recalling the reusable
monophonic-convexity and atom-convexity theorems from
`PaperLib.Combinatorics.SimpleGraph.ConvexSeparator` and
`PaperLib.Combinatorics.SimpleGraph.AtomConvexity`:

- Induced separator equivalence on convex subgraphs (`IsConvexSubgraph.isVertexSep_iff_induce`,
  `IsConvexSubgraph.isMinVertexSep_iff_induce`,
  `IsConvexSubgraph.exists_isCliqueSepDecomp_of_hasCliqueMinimalSeparatorIn`,
  `IsConvexSubgraph.of_induce`, `IsConvexSubgraph.induce_preimage`).
- Persistence of prime subgraphs in closed neighborhoods of complement components
  (`IsPrimeSubgraph.not_isVertexSep_induce_of_isClique`,
  `IsPrimeSubgraph.subset_setClosedNeighborSet_of_isConvexSubgraph`,
  `IsPrimeSubgraph.subset_setClosedNeighborSet_compl_of_not_subset`).
- Convexity of every atom (`IsAtom.isConvexSubgraph`), non-containment of a clique atom in the
  external neighborhood of a complement connected subgraph
  (`IsAtom.not_subset_externalNeighborSet_of_isClique`,
  `IsAtom.sdiff_externalNeighborSet_nonempty`), induced atom preservation
  (`isAtom_induce_setClosedNeighborSet_iff`), and **Corollary 3.6**
  (`cor_lem_1`, `IsAtom.isCliqueMinimalSeparator_externalNeighborSet`).

## Main declarations

- `Papers.arxiv_2602_19189.IsConvexSubgraph.isVertexSep_iff_induce`,
  `Papers.arxiv_2602_19189.IsConvexSubgraph.isMinVertexSep_iff_induce`,
  `Papers.arxiv_2602_19189.IsConvexSubgraph.of_induce`,
  `Papers.arxiv_2602_19189.IsConvexSubgraph.induce_preimage`
- `Papers.arxiv_2602_19189.IsPrimeSubgraph.subset_setClosedNeighborSet_of_isConvexSubgraph`,
  `Papers.arxiv_2602_19189.IsPrimeSubgraph.subset_setClosedNeighborSet_compl_of_not_subset`
- `Papers.arxiv_2602_19189.IsAtom.isConvexSubgraph`,
  `Papers.arxiv_2602_19189.isAtom_induce_setClosedNeighborSet_iff`,
  `Papers.arxiv_2602_19189.cor_lem_1`,
  `Papers.arxiv_2602_19189.IsAtom.isCliqueMinimalSeparator_externalNeighborSet`

## Source correspondence

- `main.tex`, Section 3 (lines 487–496):
  Corollary 3.6 and structural atom/convexity lemmas supporting
  Propositions 3.1–3.2 and Theorems 3.3 / Algorithm 3.
-/

public section

namespace Papers.arxiv_2602_19189

open SimpleGraph

section AtomConvexityAndSeparators

variable {V : Type*} {G : SimpleGraph V}

/-- If `H` is convex in `G` and `p : G.Walk u v` is a walk between `u, v ∈ H`, then there exists a
walk `q : G.Walk u v` whose support is contained in `p.support ∩ H`. -/
theorem IsConvexSubgraph.exists_walk_support_subset_inter {H : Set V}
    (hH : IsConvexSubgraph G H) {u v : V} (hu : u ∈ H) (hv : v ∈ H) (p : G.Walk u v) :
    ∃ q : G.Walk u v, ∀ z ∈ q.support, z ∈ p.support ∧ z ∈ H :=
  (isConvexSubgraph_iff_isMonophonicConvex.mp hH).exists_walk_support_subset_inter hu hv p

/-- If `H` is convex in `G`, then `Subtype.val '' S₀` separates `x.1` and `y.1` in `G` iff `S₀`
separates `x` and `y` in `G.induce H`. -/
theorem IsConvexSubgraph.isVertexSep_iff_induce {H : Set V}
    (hH : IsConvexSubgraph G H) {x y : H} {S₀ : Set H} :
    G.IsVertexSep x.1 y.1 (Subtype.val '' S₀) ↔ (G.induce H).IsVertexSep x y S₀ :=
  (isConvexSubgraph_iff_isMonophonicConvex.mp hH).isVertexSep_iff_induce

/-- If `H` is convex in `G`, then `Subtype.val '' S₀` is a minimal `x.1`–`y.1` separator in `G` iff
`S₀` is a minimal `x`–`y` separator in `G.induce H`. -/
theorem IsConvexSubgraph.isMinVertexSep_iff_induce {H : Set V}
    (hH : IsConvexSubgraph G H) {x y : H} {S₀ : Set H} :
    G.IsMinVertexSep x.1 y.1 (Subtype.val '' S₀) ↔ (G.induce H).IsMinVertexSep x y S₀ :=
  (isConvexSubgraph_iff_isMonophonicConvex.mp hH).isMinVertexSep_iff_induce

/-- If `H` is convex in `G` and `G.induce H` has a clique minimal separator, then there exists a
clique minimal separator decomposition `(A, B, S)_G` of `G` with `S ⊆ H`, `(A ∩ H).Nonempty`, and
`(B ∩ H).Nonempty`. -/
theorem IsConvexSubgraph.exists_isCliqueSepDecomp_of_hasCliqueMinimalSeparatorIn {H : Set V}
    (hH : IsConvexSubgraph G H) (hsep : HasCliqueMinimalSeparatorIn G H) :
    ∃ A B S : Set V,
      IsCliqueSepDecomp G A B S ∧ S ⊆ H ∧ (A ∩ H).Nonempty ∧ (B ∩ H).Nonempty :=
  SimpleGraph.IsMonophonicConvex.exists_isCliqueSepDecomp_of_hasCliqueMinimalSeparatorIn
    (isConvexSubgraph_iff_isMonophonicConvex.mp hH) hsep

/-- If `U` is convex in `G` and `C ⊆ U` is convex in `G.induce U`, then `C` is convex in `G`. -/
theorem IsConvexSubgraph.of_induce {U C : Set V} (hU : IsConvexSubgraph G U) (hCU : C ⊆ U)
    (hC : IsConvexSubgraph (G.induce U) (Subtype.val ⁻¹' C)) : IsConvexSubgraph G C :=
  isConvexSubgraph_iff_isMonophonicConvex.mpr <|
    (isConvexSubgraph_iff_isMonophonicConvex.mp hU).of_induce hCU
      (isConvexSubgraph_iff_isMonophonicConvex.mp hC)

/-- If `U ⊆ V` and `H` is convex in `G`, then `Subtype.val ⁻¹' H` is convex in `G.induce U`. -/
theorem IsConvexSubgraph.induce_preimage {U H : Set V} (hH : IsConvexSubgraph G H) :
    IsConvexSubgraph (G.induce U) (Subtype.val ⁻¹' H) :=
  isConvexSubgraph_iff_isMonophonicConvex.mpr
    ((isConvexSubgraph_iff_isMonophonicConvex.mp hH).induce_preimage U)

/-- On a finite graph, no two vertices of a prime subgraph `H ⊆ H'` can be separated in
`G.induce H'` by a clique `S₀` of `G.induce H'`. -/
theorem IsPrimeSubgraph.not_isVertexSep_induce_of_isClique [Finite V] {H H' : Set V}
    (hH : IsPrimeSubgraph G H) (hHH' : H ⊆ H') {S₀ : Set H'}
    (hS₀ : (G.induce H').IsClique S₀) {x y : H'} (hxH : x.1 ∈ H) (hyH : y.1 ∈ H) :
    ¬ (G.induce H').IsVertexSep x y S₀ :=
  SimpleGraph.IsPrimeSubgraph.not_isVertexSep_induce_of_isClique hH hHH' hS₀ hxH hyH

/-- If `H` is convex in `G`, `A` is a prime subgraph of `G`, and `y ∈ A \ H`, then `A` is contained
in `G.setClosedNeighborSet (connectedComponentOf G Hᶜ y hyHc)`. -/
theorem IsPrimeSubgraph.subset_setClosedNeighborSet_of_isConvexSubgraph [Finite V]
    {H A : Set V} (hH : IsConvexSubgraph G H) (hA : IsPrimeSubgraph G A)
    {y : V} (hyA : y ∈ A) (hyHc : y ∈ Hᶜ) :
    A ⊆ G.setClosedNeighborSet (connectedComponentOf G Hᶜ y hyHc) :=
  SimpleGraph.IsPrimeSubgraph.subset_setClosedNeighborSet_of_isMonophonicConvex
    (isConvexSubgraph_iff_isMonophonicConvex.mp hH) hA hyA hyHc

/-- If `H` is convex in `G` and `A` is a prime subgraph of `G` with `¬ (A ⊆ H)`, then
`A ⊆ G.setClosedNeighborSet Hᶜ`. -/
theorem IsPrimeSubgraph.subset_setClosedNeighborSet_compl_of_not_subset [Finite V]
    {H A : Set V} (hH : IsConvexSubgraph G H) (hA : IsPrimeSubgraph G A) (hnot : ¬ (A ⊆ H)) :
    A ⊆ G.setClosedNeighborSet Hᶜ :=
  SimpleGraph.IsPrimeSubgraph.subset_setClosedNeighborSet_compl_of_not_subset
    (isConvexSubgraph_iff_isMonophonicConvex.mp hH) hA hnot

/-- Every atom `H` of a finite simple graph `G` is a convex subgraph of `G`. -/
theorem IsAtom.isConvexSubgraph [Finite V] {H : Set V} (hH : IsAtom G H) :
    IsConvexSubgraph G H :=
  isConvexSubgraph_iff_isMonophonicConvex.mpr
    (SimpleGraph.IsAtom.isMonophonicConvex hH)

/-- No clique atom `H` of a finite simple graph `G` can be contained in the external neighborhood of
a nonempty connected induced subgraph `M₀ ⊆ Hᶜ`. -/
theorem IsAtom.not_subset_externalNeighborSet_of_isClique [Finite V] {H M₀ : Set V}
    (hH : IsAtom G H) (hHcl : G.IsClique H) (hM₀Hc : M₀ ⊆ Hᶜ)
    (hM₀ne : M₀.Nonempty) (hM₀conn : (G.induce M₀).Connected) :
    ¬ (H ⊆ G.externalNeighborSet M₀) :=
  SimpleGraph.IsAtom.not_subset_externalNeighborSet_of_isClique hH hHcl hM₀Hc hM₀ne hM₀conn

/-- If `H` is an atom of a finite simple graph `G` and `M` is a connected component of `G_{V \ H}`,
then `H \ G.externalNeighborSet M` is nonempty. -/
theorem IsAtom.sdiff_externalNeighborSet_nonempty [Finite V] {H M : Set V}
    (hH : IsAtom G H) (hM : IsConnectedComponentOf G Hᶜ M) :
    (H \ G.externalNeighborSet M).Nonempty :=
  SimpleGraph.IsAtom.sdiff_externalNeighborSet_nonempty hH hM

/-- If `H` is convex in `G` and `M` is a connected component of `G_{Hᶜ}`, then the atoms of
`G.induce (G.setClosedNeighborSet M)` are precisely the atoms of `G` contained in
`G.setClosedNeighborSet M`. -/
theorem isAtom_induce_setClosedNeighborSet_iff [Finite V] {H M B : Set V}
    (hH : IsConvexSubgraph G H) (hM : IsConnectedComponentOf G Hᶜ M)
    (hBU : B ⊆ G.setClosedNeighborSet M) :
    IsAtom (G.induce (G.setClosedNeighborSet M)) (Subtype.val ⁻¹' B) ↔ IsAtom G B :=
  SimpleGraph.isAtom_induce_setClosedNeighborSet_iff
    (isConvexSubgraph_iff_isMonophonicConvex.mp hH) hM hBU

/-- **Corollary 3.6**: If `H` is an atom of a finite simple graph `G` and `M`
is a connected component of `G_{V \ H}`, then `S := G.externalNeighborSet M` is a clique in `G`,
`H \ S` is nonempty, and for every `x ∈ H \ S` and `y ∈ M`, `S` is a minimal `x`–`y` separator in
`G`. -/
theorem cor_lem_1 [Finite V] {H M : Set V} (hH : IsAtom G H) (hM : IsConnectedComponentOf G Hᶜ M) :
    let S := G.externalNeighborSet M
    G.IsClique S ∧ (H \ S).Nonempty ∧ ∀ x ∈ H \ S, ∀ y ∈ M, G.IsMinVertexSep x y S :=
  SimpleGraph.IsAtom.isMinVertexSep_externalNeighborSet hH hM

/-- **Corollary 3.6**: If `G_H` is an atom of a finite simple graph `G` and
`M` is a connected component of `G_{V \ H}`, then `G.externalNeighborSet M` is a clique minimal
separator of `G`. -/
theorem IsAtom.isCliqueMinimalSeparator_externalNeighborSet [Finite V] {H M : Set V}
    (hH : IsAtom G H) (hM : IsConnectedComponentOf G Hᶜ M) :
    IsCliqueMinimalSeparator G (G.externalNeighborSet M) :=
  SimpleGraph.IsAtom.isCliqueMinimalSeparator_externalNeighborSet hH hM

end AtomConvexityAndSeparators

end Papers.arxiv_2602_19189
