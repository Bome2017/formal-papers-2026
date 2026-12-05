module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Aliabadi, Elliot Krop, "A $2/3$
   Bound for Vizing's Conjecture", arXiv:2607.01109, https://arxiv.org/abs/2607.01109. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PackingFunction
public import Mathlib.Combinatorics.SimpleGraph.Prod

import Mathlib.Tactic.Linarith

/-!
# Preliminaries for the $2/3$ Bound on Vizing's Conjecture

Formalizes Section 2 of Mohsen Aliabadi and Elliot Krop,
*A $2/3$ Bound for Vizing's Conjecture* (`arXiv:2607.01109`), on canonical `SimpleGraph`,
`SimpleGraph.boxProd` ($G \mathbin{\square} H$), `SimpleGraph.dominationNumber`,
`SimpleGraph.subsetDominationNumber`, `SimpleGraph.packingNumber`,
`SimpleGraph.subsetPackingNumber`, and `SimpleGraph.kPackingNumber` carriers.

## Main declarations

- `Papers.arxiv_2607_01109.packing_upper_bound`
- `Papers.arxiv_2607_01109.subset_domination_bresar_steiner`
- `Papers.arxiv_2607_01109.subset_domination_steiner`
- `Papers.arxiv_2607_01109.closedNeighborSet_boxProd`
- `Papers.arxiv_2607_01109.layer_projection_isDominatingSet` and
  `Papers.arxiv_2607_01109.card_layer_ge_dominationNumber`
- `Papers.arxiv_2607_01109.boxProdCommIso` and
  `Papers.arxiv_2607_01109.dominationNumber_boxProd_comm`

## Source correspondence

Corresponds to `Aliabadi_Krop_two-thirds_bound_for_Vizing_s_conjecture.tex`
(`arXiv:2607.01109`, Section 2, lines 251–363):
- `\label{lem:packing-upper}` (L274–291): `packing_upper_bound`
- `\label{lem:bresar-steiner}` (L297–319): `subset_domination_bresar_steiner`
- `\label{lem:steiner-subset}` (L321–326): `subset_domination_steiner`
- `\label{eq:closed-product}` (L334–340): `closedNeighborSet_boxProd`
- `\label{lem:layer-dominates}` (L349–363): `layer_projection_isDominatingSet`,
  `card_layer_ge_dominationNumber`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_01109

open SimpleGraph

section PreliminaryBounds

variable {V W : Type*}

/-- For every finite graph $G$, $\rho(G) \le \gamma(G)$ and $\rho^{\{2\}}(G) \le 2\gamma(G)$. -/
theorem packing_upper_bound [Fintype V] (G : SimpleGraph V) :
    G.packingNumber ≤ G.dominationNumber ∧ G.kPackingNumber 2 ≤ 2 * G.dominationNumber :=
  ⟨G.packingNumber_le_dominationNumber, G.kPackingNumber_le_mul_dominationNumber 2⟩

/-- Real-valued Brešar–Steiner subset domination estimate: for every finite graph $G$ and every
vertex subset $S \subseteq V(G)$,
$\gamma_G(S) \le \frac{|S| + \rho_G(S)}{2} \le \frac{|S| + \rho(G)}{2}$. -/
theorem subset_domination_bresar_steiner [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    (G.subsetDominationNumber (S : Set V) : ℝ) ≤
        ((S.card : ℝ) + (G.subsetPackingNumber (S : Set V) : ℝ)) / 2 ∧
      ((S.card : ℝ) + (G.subsetPackingNumber (S : Set V) : ℝ)) / 2 ≤
        ((S.card : ℝ) + (G.packingNumber : ℝ)) / 2 := by
  have h1 : (2 * G.subsetDominationNumber (S : Set V) : ℕ) ≤
      S.card + G.subsetPackingNumber (S : Set V) :=
    G.two_mul_subsetDominationNumber_le_add_subsetPackingNumber S
  have h2 : G.subsetPackingNumber (S : Set V) ≤ G.packingNumber := by
    simpa [G.subsetPackingNumber_univ] using
      G.subsetPackingNumber_mono_set (Set.subset_univ (S : Set V))
  have h1R : (2 : ℝ) * (G.subsetDominationNumber (S : Set V) : ℝ) ≤
      (S.card : ℝ) + (G.subsetPackingNumber (S : Set V) : ℝ) := by exact_mod_cast h1
  have h2R : (G.subsetPackingNumber (S : Set V) : ℝ) ≤ (G.packingNumber : ℝ) := by
    exact_mod_cast h2
  exact ⟨by linarith, by linarith⟩

/-- Real-valued Steiner `2`-packing function subset domination estimate: for every finite graph
$G$ and every vertex subset $S \subseteq V(G)$,
$\gamma_G(S) \le \frac{|S| + \rho^{\{2\}}(G)}{3}$. -/
theorem subset_domination_steiner [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    (G.subsetDominationNumber (S : Set V) : ℝ) ≤
      ((S.card : ℝ) + (G.kPackingNumber 2 : ℝ)) / 3 := by
  have h : 3 * G.subsetDominationNumber (S : Set V) ≤ S.card + G.kPackingNumber 2 :=
    G.three_mul_subsetDominationNumber_le_add_kPackingNumber S
  have hR : (3 : ℝ) * (G.subsetDominationNumber (S : Set V) : ℝ) ≤
      (S.card : ℝ) + (G.kPackingNumber 2 : ℝ) := by exact_mod_cast h
  linarith

/-- Closed neighborhood identity in the Cartesian product $G \mathbin{\square} H$:
$N_{G \square H}[(g, h)] = (N_G[g] \times \{h\}) \cup (\{g\} \times N_H[h])$. -/
theorem closedNeighborSet_boxProd (G : SimpleGraph V) (H : SimpleGraph W) (g : V) (h : W) :
    (G □ H).closedNeighborSet (g, h) =
      (G.closedNeighborSet g ×ˢ {h}) ∪ ({g} ×ˢ H.closedNeighborSet h) := by
  ext ⟨g', h'⟩
  simp only [SimpleGraph.mem_closedNeighborSet, SimpleGraph.boxProd_adj, Prod.mk.injEq,
    Set.mem_union, Set.mem_prod, Set.mem_singleton_iff]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨hg, rfl⟩ | ⟨hh, rfl⟩)
    · exact Or.inl ⟨Or.inl rfl, rfl⟩
    · exact Or.inl ⟨Or.inr hg, rfl⟩
    · exact Or.inr ⟨rfl, Or.inr hh⟩
  · rintro (⟨rfl | hg, rfl⟩ | ⟨rfl, rfl | hh⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨hg, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨hh, rfl⟩)

/-- Coordinate swap isomorphism $G \mathbin{\square} H \cong H \mathbin{\square} G$. -/
def boxProdCommIso (G : SimpleGraph V) (H : SimpleGraph W) : (G □ H) ≃g (H □ G) where
  toEquiv := Equiv.prodComm V W
  map_rel_iff' := by
    intro ⟨g₁, h₁⟩ ⟨g₂, h₂⟩
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, SimpleGraph.boxProd_adj]
    exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- Symmetry of the domination number of a Cartesian product:
$\gamma(G \mathbin{\square} H) = \gamma(H \mathbin{\square} G)$. -/
theorem dominationNumber_boxProd_comm [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G □ H).dominationNumber = (H □ G).dominationNumber :=
  (boxProdCommIso G H).dominationNumber_eq

/-- Layer domination lemma: if $D$ dominates $G \mathbin{\square} H$, then for every vertex
$h \in V(H)$ the projection $P_G(D \cap (V(G) \times N_H[h]))$ dominates $G$. -/
theorem layer_projection_isDominatingSet {G : SimpleGraph V} {H : SimpleGraph W}
    {D : Set (V × W)} (hD : (G □ H).IsDominatingSet D) (h : W) :
    G.IsDominatingSet (Prod.fst '' (D ∩ (Set.univ ×ˢ H.closedNeighborSet h))) := by
  rw [SimpleGraph.isDominatingSet_iff]
  intro g hgNot
  by_cases hghD : (g, h) ∈ D
  · exfalso
    exact hgNot ⟨(g, h), ⟨hghD, Set.mem_univ g, H.self_mem_closedNeighborSet h⟩, rfl⟩
  · obtain ⟨⟨g', h'⟩, hmemD, hadj⟩ := (SimpleGraph.isDominatingSet_iff _ D).mp hD (g, h) hghD
    rcases (SimpleGraph.boxProd_adj).mp hadj with ⟨hgg', hhh'⟩ | ⟨hhh', hgg'⟩
    · dsimp only at hhh'
      subst hhh'
      exact ⟨g', ⟨(g', h), ⟨hmemD, Set.mem_univ g', H.self_mem_closedNeighborSet h⟩, rfl⟩, hgg'⟩
    · dsimp only at hgg'
      subst hgg'
      exfalso
      exact hgNot ⟨(g, h'), ⟨hmemD, Set.mem_univ g,
        (H.mem_closedNeighborSet h h').mpr (Or.inr hhh')⟩, rfl⟩

/-- Consequence of layer domination: if $D$ is a dominating finset of $G \mathbin{\square} H$,
then for every $h \in V(H)$, $|D \cap (V(G) \times N_H[h])| \ge \gamma(G)$. -/
theorem card_layer_ge_dominationNumber [Fintype V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {D : Finset (V × W)}
    (hD : (G □ H).IsDominatingSet (D : Set (V × W))) (h : W) :
    G.dominationNumber ≤ (D.filter fun x ↦ x.2 ∈ H.closedNeighborFinset h).card := by
  classical
  let L : Finset (V × W) := D.filter fun x ↦ x.2 ∈ H.closedNeighborFinset h
  have hcoe : (L.image Prod.fst : Set V) =
      Prod.fst '' ((D : Set (V × W)) ∩ (Set.univ ×ˢ H.closedNeighborSet h)) := by
    ext g
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter, L,
      Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and,
      ← H.coe_closedNeighborFinset h]
  have hdom : G.IsDominatingSet (L.image Prod.fst : Set V) := by
    rw [hcoe]
    exact layer_projection_isDominatingSet hD h
  exact (G.dominationNumber_le_of_isDominatingSet hdom).trans Finset.card_image_le

end PreliminaryBounds

end Papers.arxiv_2607_01109
