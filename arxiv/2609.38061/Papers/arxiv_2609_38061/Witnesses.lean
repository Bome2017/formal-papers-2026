module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Valentin Clarisse,
   "Kruskal-style algorithm for Boltzmann equation molecule reduction", arXiv:2609.38061,
   https://arxiv.org/abs/2609.38061v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38061.ChainBuilder
public import Papers.arxiv_2609_38061.MainTheorems

/-!
# Explicit TikZ Initial-Molecule & Toy Model III Witnesses (`arXiv:2609.38061v1`, Section 3)

This module instantiates `MainTheorems` on the four initial two-layer TikZ examples of
Bruned–Clarisse (`arXiv:2609.38061v1`), together with `literalTypeIIIMolecule` inhabiting the
strict `2`-connection regime `0 < |X| < #2-conn` (see `UpSixWitness.lean` for the 6-atom `UP`
witness).

## Main declarations

* `typeIMolecule`, `typeIMolecule_connected`, `typeIMolecule_isToyModelI`,
  `typeIMolecule_crossLayerBonds`, `typeIMolecule_main_theorem`: the 10-atom connected
  fixed-end-free `IsToyModelI` initial molecule (`d₁..d₅, u₁..u₅`, `#2-conn = 0`,
  `|crossLayerBonds| = 5`).
* `typeIPlusMolecule`, `typeIPlusMolecule_connected`, `typeIPlusMolecule_isToyModelIPlus`,
  `typeIPlusMolecule_main_theorem`: the 18-atom connected fixed-end-free `IsToyModelIPlusRegime`
  initial molecule (`d₁..d₉, u₁..u₉`, `|X| = 6`, `#comp(X) ≤ 2 < 6`).
* `typeIIMolecule`, `typeIIMolecule_connected`, `typeIIMolecule_isToyModelII`,
  `typeIIMolecule_main_theorem`: the 18-atom connected fixed-end-free `IsToyModelIIRegime` initial
  molecule (`d₁..d₉, u₁..u₉`, `|X| = 3`, `#comp(X) = 3`, upper layer `M_U` inducing a forest).
* `typeIIIMolecule`, `typeIIIMolecule_connected`, `typeIIIMolecule_connectingSet`,
  `typeIIIMolecule_crossLayerBonds`, `typeIIIMolecule_isToyModelIII`,
  `typeIIIMolecule_main_theorem`: the 14-atom connected fixed-end-free `IsToyModelIIIRegime`
  initial molecule (`d₁..d₇, u₁..u₇`, `|X| = 4 < 6 = |crossLayerBonds|`).
* `literalTypeIIIMolecule`, `literalTypeIIIMolecule_connected`,
  `literalTypeIIIMolecule_connectingSet`, `literalTypeIIIMolecule_numTwoConnections`,
  `literalTypeIIIMolecule_isToyModelIIILiteral`, `literalTypeIIIMolecule_main_theorem`: 5-atom
  connected two-layer molecule with fixed ends satisfying `0 < |X| = 2 < 4 = #2-conn`
  (`IsToyModelIIILiteral 0 1`).

## Source correspondence

* Section 3, Figure 3 & Section 3.1, Initial type I molecule (`main.tex` lines 1674–1748,
  1981–2055): `typeIMolecule`, `typeIMolecule_crossLayerBonds`, `typeIMolecule_isToyModelI`,
  `typeIMolecule_main_theorem`.
* Section 3.2, Initial type I+ molecule (`main.tex` lines 2892–2985): `typeIPlusMolecule`,
  `typeIPlusMolecule_isToyModelIPlus`, `typeIPlusMolecule_main_theorem`.
* Section 3.3, Initial type II molecule (`main.tex` lines 5312–5438): `typeIIMolecule`,
  `typeIIMolecule_isToyModelII`, `typeIIMolecule_main_theorem`.
* Section 3.4, Toy model III & Initial type III molecule (`main.tex` lines 5923–5926, 6068–6177):
  `typeIIIMolecule`, `typeIIIMolecule_isToyModelIII`, `typeIIIMolecule_main_theorem`,
  `literalTypeIIIMolecule`, `literalTypeIIIMolecule_isToyModelIIILiteral`,
  `literalTypeIIIMolecule_main_theorem`.

## Formalization Notes

* `typeIIMolecule` satisfies `numComponentsX 0 1 = 3 = (connectingSet 0 1).card`, illustrating that
  the Toy model II regime corresponds to `IsToyModelIIRegime` (`M_U` induces a forest) rather than
  `#comp(X) > |X|` (see `Counterexamples.lean` and `README.md#formalization-notes` §1).
* `typeIMolecule` and `typeIIIMolecule` are fixed-end-free (`numTwoConnections 0 1 = 0`), with
  `5` and `6` cross-layer bonds respectively, whereas `literalTypeIIIMolecule` has fixed ends and
  `numTwoConnections 0 1 = 4 > 2 = (connectingSet 0 1).card` (see `Counterexamples.lean` and
  `README.md#formalization-notes` §5).
-/

public section

namespace Papers.arxiv_2609_38061

open Set Relation
open scoped Graph

section InitialTikzMolecules

private lemma noFixed_of_all_false {M : Molecule ℕ (ℕ × ℕ)}
    (h : ∀ e ∈ M.edges, M.edgeFixed e = false) :
    M.noTopFixedEnd ∧ M.noBottomFixedEnd :=
  (M.noTop_and_noBottom_iff_all_not_fixed).mpr h

/-! ### Initial Type I Molecule (`main.tex` lines 1981–2055) -/

private def typeIChains : List ParticleChain :=
  [ ⟨[0, 1, 2, 3, 4], 0, 0, false, false⟩,
    ⟨[5, 6, 7, 8, 9], 1, 1, false, false⟩,
    ⟨[0, 5], 0, 1, false, false⟩,
    ⟨[2, 6], 0, 1, false, false⟩,
    ⟨[1, 7], 0, 1, false, false⟩,
    ⟨[4, 8], 0, 1, false, false⟩,
    ⟨[3, 9], 0, 1, false, false⟩ ]

private def typeILayer (a : ℕ) : ℕ := if a < 5 then 0 else 1

private lemma typeIChains_valid :
    isParticleChainListValid 10 0 1 typeILayer id typeIChains = true := by
  decide

/-- Initial 10-atom Type I molecule (`d₁..d₅` indexed `0..4`, `u₁..u₅` indexed `5..9`). -/
def typeIMolecule : Molecule ℕ (ℕ × ℕ) :=
  buildMoleculeOfChains 10 0 1 typeILayer id typeIChains typeIChains_valid

private lemma typeIMolecule_atoms : typeIMolecule.atoms = Finset.range 10 := rfl

private lemma typeIMolecule_edges :
    typeIMolecule.edges = (chainEdgesList typeIChains).toFinset := rfl

private lemma typeIMolecule_layer : typeIMolecule.layer = typeILayer := rfl

private lemma typeIMolecule_edgeChild :
    typeIMolecule.edgeChild = chainChild typeIChains := rfl

private lemma typeIMolecule_edgeParent :
    typeIMolecule.edgeParent = chainParent typeIChains := rfl

private lemma typeIMolecule_edgeFixed :
    typeIMolecule.edgeFixed = chainFixed typeIChains := rfl

/-- The bond graph of `typeIMolecule` is connected. -/
theorem typeIMolecule_connected : typeIMolecule.bondGraph.Connected := by
  refine bondGraph_connected_of_cert typeIMolecule (root := 0)
    (step := fun a ↦ match a with
      | 0 => (0, (0, 0))
      | 1 => (0, (0, 1))
      | 2 => (1, (0, 2))
      | 3 => (2, (0, 3))
      | 4 => (3, (0, 4))
      | 5 => (0, (2, 1))
      | 6 => (2, (3, 1))
      | 7 => (1, (4, 1))
      | 8 => (4, (5, 1))
      | 9 => (3, (6, 1))
      | _ => (0, (0, 0)))
    (depth := fun a ↦ match a with
      | 0 => 0 | 1 => 1 | 5 => 1 | 2 => 2 | 7 => 2 | 3 => 3 | 6 => 3 | 4 => 4 | 9 => 4 | _ => 5) ?_
  decide

/-- `typeIMolecule` has neither top nor bottom fixed ends. -/
theorem typeIMolecule_noFixed : typeIMolecule.noTopFixedEnd ∧ typeIMolecule.noBottomFixedEnd :=
  noFixed_of_all_false fun e he ↦ by
    rw [typeIMolecule_edges, List.mem_toFinset] at he
    rw [typeIMolecule_edgeFixed]
    have hdec : ∀ e ∈ chainEdgesList typeIChains, chainFixed typeIChains e = false := by
      decide
    exact hdec e he

/-- `typeIMolecule` satisfies the Toy model I regime `IsToyModelI 0 1`. -/
theorem typeIMolecule_isToyModelI : typeIMolecule.IsToyModelI 0 1 := by
  rw [Molecule.isToyModelI_def]
  refine ⟨⟨by decide, fun a ha ↦ ?_⟩, ?_, ?_⟩
  · rw [typeIMolecule_atoms, Finset.mem_range] at ha
    rw [typeIMolecule_layer, typeILayer]
    split_ifs <;> omega
  · refine connectingSet_eq_of_filter typeIMolecule 0 1 (typeIMolecule.layerAtoms 1) ?_
    ext a
    simp only [Finset.mem_filter, Molecule.mem_layerAtoms_iff, typeIMolecule_atoms,
      typeIMolecule_layer, typeIMolecule_edges, List.mem_toFinset,
      typeIMolecule_edgeChild, typeIMolecule_edgeParent, and_assoc]
    by_cases ha : a ∈ Finset.range 10
    · have hdec : ∀ a ∈ Finset.range 10,
          (a ∈ Finset.range 10 ∧ typeILayer a = 1 ∧
              ∃ d ∈ Finset.range 10, typeILayer d = 0 ∧ ∃ e ∈ chainEdgesList typeIChains,
                (chainChild typeIChains e = some a ∧ chainParent typeIChains e = some d) ∨
                (chainChild typeIChains e = some d ∧ chainParent typeIChains e = some a)) ↔
            (a ∈ Finset.range 10 ∧ typeILayer a = 1) := by
        decide
      exact hdec a ha
    · simp [ha]
  · exact numTwoConnections_eq_zero_of_noFixed typeIMolecule 0 1
      typeIMolecule_noFixed.1 typeIMolecule_noFixed.2

/-- `typeIMolecule` has exactly `5` cross-layer bonds `{(2, 1), (3, 1), (4, 1), (5, 1), (6, 1)}`
between `M_D` and `M_U` (corresponding to `#2-conn = 5` in `Figure 3`, `main.tex` line 1747). -/
theorem typeIMolecule_crossLayerBonds :
    typeIMolecule.crossLayerBonds 0 1 = {(2, 1), (3, 1), (4, 1), (5, 1), (6, 1)} := by
  refine crossLayerBonds_eq_of_filter typeIMolecule 0 1
    {(2, 1), (3, 1), (4, 1), (5, 1), (6, 1)} ?_
  decide

/-- Kruskal spanning-tree and weight-optimality instantiation for `typeIMolecule`. -/
theorem typeIMolecule_main_theorem :
    ∃ steps G_final, ∃ σ : Fin typeIMolecule.bonds.card ≃ ↥typeIMolecule.bonds,
      ToyModelITrace 0 1 typeIMolecule (Graph.noEdge (typeIMolecule.atoms : Set ℕ) (ℕ × ℕ))
        steps G_final ∧
      G_final.IsSpanningTree typeIMolecule.bondGraph ∧
      E(G_final) = (typeIMolecule.bondGraph.cycleMatroid.greedyFinsetOn typeIMolecule.bonds σ :
        Set (ℕ × ℕ)) ∧
      (∀ (w : ℕ → ℝ), Monotone w →
        ∀ c : (ℕ × ℕ) → ℝ,
          (∀ i, ∀ hlen : i < (stepRemovedBonds typeIMolecule steps).length,
            ∀ e ∈ (stepRemovedBonds typeIMolecule steps)[i], c e = w i) →
          Monotone (fun k ↦ c (σ k)) ∧
          ∀ B : Finset (ℕ × ℕ), typeIMolecule.bondGraph.cycleMatroid.IsBase (B : Set (ℕ × ℕ)) →
            ∑ e ∈ typeIMolecule.bondGraph.cycleMatroid.greedyFinsetOn typeIMolecule.bonds σ, c e ≤
              ∑ e ∈ B, c e) :=
  main_theorem_toyModelI_connected typeIMolecule typeIMolecule_isToyModelI
    typeIMolecule_connected ⟨5, by
      rw [Molecule.mem_layerAtoms_iff, typeIMolecule_atoms, typeIMolecule_layer]
      decide⟩

/-! ### Initial Type I+ Molecule (`main.tex` lines 2892–2985) -/

private def typeIPlusChains : List ParticleChain :=
  [ ⟨[0, 1, 2, 3, 4], 0, 0, false, false⟩,
    ⟨[8, 7, 6, 5, 4], 0, 0, false, false⟩,
    ⟨[9, 10, 11, 12, 13], 1, 1, false, false⟩,
    ⟨[17, 16, 15, 14, 13], 1, 1, false, false⟩,
    ⟨[1, 10], 0, 1, false, false⟩,
    ⟨[3, 11], 0, 1, false, false⟩,
    ⟨[2, 12], 0, 1, false, false⟩,
    ⟨[6, 14], 0, 1, false, false⟩,
    ⟨[5, 15], 0, 1, false, false⟩,
    ⟨[7, 16], 0, 1, false, false⟩,
    ⟨[0], 0, 0, false, false⟩,
    ⟨[8], 0, 0, false, false⟩,
    ⟨[9], 1, 1, false, false⟩,
    ⟨[17], 1, 1, false, false⟩ ]

private def typeIPlusLayer (a : ℕ) : ℕ := if a < 9 then 0 else 1

private def typeIPlusRank (a : ℕ) : ℕ :=
  if a < 9 then (if a ≤ 4 then a else 8 - a)
  else 5 + (if a - 9 ≤ 4 then a - 9 else 17 - a)

private lemma typeIPlusChains_valid :
    isParticleChainListValid 18 0 1 typeIPlusLayer typeIPlusRank typeIPlusChains = true := by
  decide

/-- Initial 18-atom Type I+ molecule (`d₁..d₉` indexed `0..8`, `u₁..u₉` indexed `9..17`). -/
def typeIPlusMolecule : Molecule ℕ (ℕ × ℕ) :=
  buildMoleculeOfChains 18 0 1 typeIPlusLayer typeIPlusRank typeIPlusChains typeIPlusChains_valid

private lemma typeIPlusMolecule_atoms : typeIPlusMolecule.atoms = Finset.range 18 := rfl

private lemma typeIPlusMolecule_edges :
    typeIPlusMolecule.edges = (chainEdgesList typeIPlusChains).toFinset := rfl

private lemma typeIPlusMolecule_layer : typeIPlusMolecule.layer = typeIPlusLayer := rfl

private lemma typeIPlusMolecule_edgeChild :
    typeIPlusMolecule.edgeChild = chainChild typeIPlusChains := rfl

private lemma typeIPlusMolecule_edgeParent :
    typeIPlusMolecule.edgeParent = chainParent typeIPlusChains := rfl

private lemma typeIPlusMolecule_edgeFixed :
    typeIPlusMolecule.edgeFixed = chainFixed typeIPlusChains := rfl

/-- The bond graph of `typeIPlusMolecule` is connected. -/
theorem typeIPlusMolecule_connected : typeIPlusMolecule.bondGraph.Connected := by
  refine bondGraph_connected_of_cert typeIPlusMolecule (root := 4)
    (step := fun a ↦ match a with
      | 4 => (4, (0, 0))
      | 3 => (4, (0, 4))
      | 2 => (3, (0, 3))
      | 1 => (2, (0, 2))
      | 0 => (1, (0, 1))
      | 5 => (4, (1, 4))
      | 6 => (5, (1, 3))
      | 7 => (6, (1, 2))
      | 8 => (7, (1, 1))
      | 10 => (1, (4, 1))
      | 11 => (3, (5, 1))
      | 12 => (2, (6, 1))
      | 9 => (10, (2, 1))
      | 13 => (12, (2, 4))
      | 14 => (6, (7, 1))
      | 15 => (5, (8, 1))
      | 16 => (7, (9, 1))
      | 17 => (16, (3, 1))
      | _ => (4, (0, 0)))
    (depth := fun a ↦ match a with
      | 4 => 0 | 3 => 1 | 5 => 1 | 2 => 2 | 6 => 2 | 11 => 2 | 15 => 2
      | 1 => 3 | 7 => 3 | 12 => 3 | 14 => 3 | 0 => 4 | 8 => 4 | 10 => 4
      | 13 => 4 | 16 => 4 | _ => 5) ?_
  decide

/-- `typeIPlusMolecule` has neither top nor bottom fixed ends. -/
theorem typeIPlusMolecule_noFixed :
    typeIPlusMolecule.noTopFixedEnd ∧ typeIPlusMolecule.noBottomFixedEnd :=
  noFixed_of_all_false fun e he ↦ by
    rw [typeIPlusMolecule_edges, List.mem_toFinset] at he
    rw [typeIPlusMolecule_edgeFixed]
    have hdec : ∀ e ∈ chainEdgesList typeIPlusChains,
        chainFixed typeIPlusChains e = false := by
      decide
    exact hdec e he

/-- The connecting set `X` of `typeIPlusMolecule` is `{10, 11, 12, 14, 15, 16}`
(`u₂..u₄, u₆..u₈`). -/
theorem typeIPlusMolecule_connectingSet :
    typeIPlusMolecule.connectingSet 0 1 = {10, 11, 12, 14, 15, 16} := by
  refine connectingSet_eq_of_filter typeIPlusMolecule 0 1 {10, 11, 12, 14, 15, 16} ?_
  ext a
  simp only [Finset.mem_filter, Molecule.mem_layerAtoms_iff, typeIPlusMolecule_atoms,
    typeIPlusMolecule_layer, typeIPlusMolecule_edges, List.mem_toFinset,
    typeIPlusMolecule_edgeChild, typeIPlusMolecule_edgeParent, and_assoc]
  by_cases ha : a ∈ Finset.range 18
  · have hdec : ∀ a ∈ Finset.range 18,
        (a ∈ Finset.range 18 ∧ typeIPlusLayer a = 1 ∧
            ∃ d ∈ Finset.range 18, typeIPlusLayer d = 0 ∧ ∃ e ∈ chainEdgesList typeIPlusChains,
              (chainChild typeIPlusChains e = some a ∧
                chainParent typeIPlusChains e = some d) ∨
              (chainChild typeIPlusChains e = some d ∧
                chainParent typeIPlusChains e = some a)) ↔
          a ∈ ({10, 11, 12, 14, 15, 16} : Finset ℕ) := by
      decide
    exact hdec a ha
  · constructor
    · rintro ⟨ha', _⟩; exact False.elim (ha ha')
    · intro ha'
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
      rw [Finset.mem_range] at ha
      omega

/-- The induced subgraph of `typeIPlusMolecule` on `X` has at most `2` connected components. -/
theorem typeIPlusMolecule_numComponentsX_le :
    typeIPlusMolecule.numComponentsX 0 1 ≤ 2 := by
  refine numComponentsX_le_two_of_cover typeIPlusMolecule typeIPlusMolecule_connectingSet
    (r₁ := 10) (r₂ := 16) (by decide) (by decide) fun u hu ↦ ?_
  have hl10_11 : (typeIPlusMolecule.bondGraph.induce
      (({10, 11, 12, 14, 15, 16} : Finset ℕ) : Set ℕ)).IsLink (2, 2) 10 11 := by
    rw [Graph.induce_isLink, Molecule.bondGraph_isLink_iff, typeIPlusMolecule_edges,
      typeIPlusMolecule_edgeChild, typeIPlusMolecule_edgeParent]
    exact ⟨⟨by decide, Or.inl ⟨rfl, rfl⟩⟩, by decide, by decide⟩
  have hl11_12 : (typeIPlusMolecule.bondGraph.induce
      (({10, 11, 12, 14, 15, 16} : Finset ℕ) : Set ℕ)).IsLink (2, 3) 11 12 := by
    rw [Graph.induce_isLink, Molecule.bondGraph_isLink_iff, typeIPlusMolecule_edges,
      typeIPlusMolecule_edgeChild, typeIPlusMolecule_edgeParent]
    exact ⟨⟨by decide, Or.inl ⟨rfl, rfl⟩⟩, by decide, by decide⟩
  have hl16_15 : (typeIPlusMolecule.bondGraph.induce
      (({10, 11, 12, 14, 15, 16} : Finset ℕ) : Set ℕ)).IsLink (3, 2) 16 15 := by
    rw [Graph.induce_isLink, Molecule.bondGraph_isLink_iff, typeIPlusMolecule_edges,
      typeIPlusMolecule_edgeChild, typeIPlusMolecule_edgeParent]
    exact ⟨⟨by decide, Or.inl ⟨rfl, rfl⟩⟩, by decide, by decide⟩
  have hl15_14 : (typeIPlusMolecule.bondGraph.induce
      (({10, 11, 12, 14, 15, 16} : Finset ℕ) : Set ℕ)).IsLink (3, 3) 15 14 := by
    rw [Graph.induce_isLink, Molecule.bondGraph_isLink_iff, typeIPlusMolecule_edges,
      typeIPlusMolecule_edgeChild, typeIPlusMolecule_edgeParent]
    exact ⟨⟨by decide, Or.inl ⟨rfl, rfl⟩⟩, by decide, by decide⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (.refl (by rw [Graph.vertexSet_induce]; simp))
  · exact Or.inl hl10_11.symm.reachable
  · exact Or.inl (hl11_12.symm.reachable.trans hl10_11.symm.reachable)
  · exact Or.inr (hl15_14.symm.reachable.trans hl16_15.symm.reachable)
  · exact Or.inr hl16_15.symm.reachable
  · exact Or.inr (.refl (by rw [Graph.vertexSet_induce]; simp))

/-- `typeIPlusMolecule` satisfies the Toy model I+ regime `IsToyModelIPlusRegime 0 1`. -/
theorem typeIPlusMolecule_isToyModelIPlus : typeIPlusMolecule.IsToyModelIPlusRegime 0 1 := by
  rw [Molecule.isToyModelIPlusRegime_def]
  refine ⟨⟨by decide, fun a ha ↦ ?_⟩, numTwoConnections_eq_zero_of_noFixed typeIPlusMolecule 0 1
    typeIPlusMolecule_noFixed.1 typeIPlusMolecule_noFixed.2, fun _ ↦ ?_⟩
  · rw [typeIPlusMolecule_atoms, Finset.mem_range] at ha
    rw [typeIPlusMolecule_layer, typeIPlusLayer]
    split_ifs <;> omega
  · rw [typeIPlusMolecule_connectingSet]
    exact lt_of_le_of_lt typeIPlusMolecule_numComponentsX_le (by decide)

/-- Kruskal spanning-tree and weight-optimality instantiation for `typeIPlusMolecule`. -/
theorem typeIPlusMolecule_main_theorem :
    ∃ steps G_final, ∃ σ : Fin typeIPlusMolecule.bonds.card ≃ ↥typeIPlusMolecule.bonds,
      ToyModelIPlusTrace 0 1 (typeIPlusMolecule.connectingSet 0 1) typeIPlusMolecule
        (Graph.noEdge (typeIPlusMolecule.atoms : Set ℕ) (ℕ × ℕ)) steps G_final ∧
      G_final.IsSpanningTree typeIPlusMolecule.bondGraph ∧
      E(G_final) = (typeIPlusMolecule.bondGraph.cycleMatroid.greedyFinsetOn
        typeIPlusMolecule.bonds σ : Set (ℕ × ℕ)) ∧
      (∀ (w : ℕ → ℝ), Monotone w →
        ∀ c : (ℕ × ℕ) → ℝ,
          (∀ i, ∀ hlen : i < (stepRemovedBonds typeIPlusMolecule steps).length,
            ∀ e ∈ (stepRemovedBonds typeIPlusMolecule steps)[i], c e = w i) →
          Monotone (fun k ↦ c (σ k)) ∧
          ∀ B : Finset (ℕ × ℕ), typeIPlusMolecule.bondGraph.cycleMatroid.IsBase (B : Set (ℕ × ℕ)) →
            ∑ e ∈ typeIPlusMolecule.bondGraph.cycleMatroid.greedyFinsetOn
              typeIPlusMolecule.bonds σ, c e ≤ ∑ e ∈ B, c e) :=
  main_theorem_toyModelIPlus_connected typeIPlusMolecule typeIPlusMolecule_isToyModelIPlus
    typeIPlusMolecule_connected ⟨9, by
      rw [Molecule.mem_layerAtoms_iff, typeIPlusMolecule_atoms, typeIPlusMolecule_layer]
      decide⟩

/-! ### Initial Type II Molecule (`main.tex` lines 5312–5438) -/

private def typeIIChains : List ParticleChain :=
  [ ⟨[1, 0, 9, 10], 0, 1, false, false⟩,
    ⟨[0], 0, 0, false, false⟩,
    ⟨[1, 2], 0, 0, false, false⟩,
    ⟨[3, 2], 0, 0, false, false⟩,
    ⟨[3, 4, 13, 12], 0, 1, false, false⟩,
    ⟨[5, 4], 0, 0, false, false⟩,
    ⟨[5, 6], 0, 0, false, false⟩,
    ⟨[7, 6], 0, 0, false, false⟩,
    ⟨[7, 8, 17, 16], 0, 1, false, false⟩,
    ⟨[8], 0, 0, false, false⟩,
    ⟨[9], 1, 1, false, false⟩,
    ⟨[11, 10], 1, 1, false, false⟩,
    ⟨[11, 12], 1, 1, false, false⟩,
    ⟨[13, 14], 1, 1, false, false⟩,
    ⟨[15, 14], 1, 1, false, false⟩,
    ⟨[15, 16], 1, 1, false, false⟩,
    ⟨[17], 1, 1, false, false⟩ ]

private def typeIILayer (a : ℕ) : ℕ := if a < 9 then 0 else 1

private def typeIIRank (a : ℕ) : ℕ :=
  if a < 9 then (if a % 2 = 0 then 1 else 0)
  else (if (a - 9) % 2 = 0 then 2 else 3)

private lemma typeIIChains_valid :
    isParticleChainListValid 18 0 1 typeIILayer typeIIRank typeIIChains = true := by
  decide

/-- Initial 18-atom Type II molecule (`d₁..d₉` indexed `0..8`, `u₁..u₉` indexed `9..17`). -/
def typeIIMolecule : Molecule ℕ (ℕ × ℕ) :=
  buildMoleculeOfChains 18 0 1 typeIILayer typeIIRank typeIIChains typeIIChains_valid

private lemma typeIIMolecule_atoms : typeIIMolecule.atoms = Finset.range 18 := rfl

private lemma typeIIMolecule_edges :
    typeIIMolecule.edges = (chainEdgesList typeIIChains).toFinset := rfl

private lemma typeIIMolecule_layer : typeIIMolecule.layer = typeIILayer := rfl

private lemma typeIIMolecule_edgeChild :
    typeIIMolecule.edgeChild = chainChild typeIIChains := rfl

private lemma typeIIMolecule_edgeParent :
    typeIIMolecule.edgeParent = chainParent typeIIChains := rfl

private lemma typeIIMolecule_edgeFixed :
    typeIIMolecule.edgeFixed = chainFixed typeIIChains := rfl

/-- The bond graph of `typeIIMolecule` is connected. -/
theorem typeIIMolecule_connected : typeIIMolecule.bondGraph.Connected := by
  refine bondGraph_connected_of_cert typeIIMolecule (root := 0)
    (step := fun a ↦ match a with
      | 0 => (0, (0, 0))
      | 1 => (0, (0, 1))
      | 2 => (1, (2, 1))
      | 3 => (2, (3, 1))
      | 4 => (3, (4, 1))
      | 5 => (4, (5, 1))
      | 6 => (5, (6, 1))
      | 7 => (6, (7, 1))
      | 8 => (7, (8, 1))
      | 9 => (0, (0, 2))
      | 10 => (9, (0, 3))
      | 11 => (10, (11, 1))
      | 12 => (11, (12, 1))
      | 13 => (4, (4, 2))
      | 14 => (13, (13, 1))
      | 15 => (14, (14, 1))
      | 16 => (15, (15, 1))
      | 17 => (8, (8, 2))
      | _ => (0, (0, 0)))
    (depth := fun a ↦ if a < 9 then a else match a with
      | 9 => 1 | 10 => 2 | 11 => 3 | 12 => 4
      | 13 => 5 | 14 => 6 | 15 => 7 | 16 => 8 | _ => 9) ?_
  decide

/-- `typeIIMolecule` has neither top nor bottom fixed ends. -/
theorem typeIIMolecule_noFixed :
    typeIIMolecule.noTopFixedEnd ∧ typeIIMolecule.noBottomFixedEnd :=
  noFixed_of_all_false fun e he ↦ by
    rw [typeIIMolecule_edges, List.mem_toFinset] at he
    rw [typeIIMolecule_edgeFixed]
    have hdec : ∀ e ∈ chainEdgesList typeIIChains,
        chainFixed typeIIChains e = false := by
      decide
    exact hdec e he

/-- The connecting set `X` of `typeIIMolecule` is `{9, 13, 17}` (`u₁, u₅, u₉`). -/
theorem typeIIMolecule_connectingSet :
    typeIIMolecule.connectingSet 0 1 = {9, 13, 17} := by
  refine connectingSet_eq_of_filter typeIIMolecule 0 1 {9, 13, 17} ?_
  ext a
  simp only [Finset.mem_filter, Molecule.mem_layerAtoms_iff, typeIIMolecule_atoms,
    typeIIMolecule_layer, typeIIMolecule_edges, List.mem_toFinset,
    typeIIMolecule_edgeChild, typeIIMolecule_edgeParent, and_assoc]
  by_cases ha : a ∈ Finset.range 18
  · have hdec : ∀ a ∈ Finset.range 18,
        (a ∈ Finset.range 18 ∧ typeIILayer a = 1 ∧
            ∃ d ∈ Finset.range 18, typeIILayer d = 0 ∧ ∃ e ∈ chainEdgesList typeIIChains,
              (chainChild typeIIChains e = some a ∧ chainParent typeIIChains e = some d) ∨
              (chainChild typeIIChains e = some d ∧ chainParent typeIIChains e = some a)) ↔
          a ∈ ({9, 13, 17} : Finset ℕ) := by
      decide
    exact hdec a ha
  · constructor
    · rintro ⟨ha', _⟩; exact False.elim (ha ha')
    · intro ha'
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
      rw [Finset.mem_range] at ha
      omega

/-- The induced subgraph of `typeIIMolecule` on `X = {9, 13, 17}` has `3` connected components. -/
theorem typeIIMolecule_numComponentsX : typeIIMolecule.numComponentsX 0 1 = 3 := by
  refine numComponentsX_eq_card_of_edgeless typeIIMolecule typeIIMolecule_connectingSet ?_
  intro e he x hx y hy hxy
  rw [typeIIMolecule_edges, List.mem_toFinset] at he
  rw [typeIIMolecule_edgeChild, typeIIMolecule_edgeParent] at hxy
  have hdec : ∀ e ∈ chainEdgesList typeIIChains, ∀ x ∈ ({9, 13, 17} : Finset ℕ),
      ∀ y ∈ ({9, 13, 17} : Finset ℕ),
      ¬ ((chainChild typeIIChains e = some x ∧ chainParent typeIIChains e = some y) ∨
         (chainChild typeIIChains e = some y ∧ chainParent typeIIChains e = some x)) := by
    decide
  exact hdec e he x hx y hy hxy

/-- The upper layer `M_U` (`layerAtoms 1`) of `typeIIMolecule` induces a forest. -/
theorem typeIIMolecule_upper_isForest :
    (typeIIMolecule.bondGraph.induce (typeIIMolecule.layerAtoms 1 : Set ℕ)).IsForest := by
  have hUeq : typeIIMolecule.layerAtoms 1 = {9, 10, 11, 12, 13, 14, 15, 16, 17} := by
    ext a
    simp only [Molecule.mem_layerAtoms_iff, typeIIMolecule_atoms, typeIIMolecule_layer]
    by_cases ha : a ∈ Finset.range 18
    · have hdec : ∀ a ∈ Finset.range 18,
          (a ∈ Finset.range 18 ∧ typeIILayer a = 1) ↔
            a ∈ ({9, 10, 11, 12, 13, 14, 15, 16, 17} : Finset ℕ) := by
        decide
      exact hdec a ha
    · constructor
      · rintro ⟨ha', _⟩; exact False.elim (ha ha')
      · intro ha'
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
        rw [Finset.mem_range] at ha
        omega
  rw [hUeq]
  have hconn :
      (typeIIMolecule.bondGraph.induce
        (({9, 10, 11, 12, 13, 14, 15, 16, 17} : Finset ℕ) : Set ℕ)).Connected := by
    refine induce_connected_of_cert typeIIMolecule (root := 9)
      (step := fun a ↦ match a with
        | 9 => (9, (0, 0))
        | 10 => (9, (0, 3))
        | 11 => (10, (11, 1))
        | 12 => (11, (12, 1))
        | 13 => (12, (4, 3))
        | 14 => (13, (13, 1))
        | 15 => (14, (14, 1))
        | 16 => (15, (15, 1))
        | 17 => (16, (8, 3))
        | _ => (9, (0, 0)))
      (depth := fun a ↦ a - 9) ?_
    decide
  refine induce_isForest_of_connected_card typeIIMolecule hconn ?_
  simp only [typeIIMolecule_edges, typeIIMolecule_edgeChild, typeIIMolecule_edgeParent]
  decide

/-- `typeIIMolecule` satisfies the combinatorial Toy model II regime `IsToyModelIIRegime 0 1`. -/
theorem typeIIMolecule_isToyModelII : typeIIMolecule.IsToyModelIIRegime 0 1 := by
  rw [Molecule.isToyModelIIRegime_def]
  refine ⟨⟨by decide, fun a ha ↦ ?_⟩, numTwoConnections_eq_zero_of_noFixed typeIIMolecule 0 1
    typeIIMolecule_noFixed.1 typeIIMolecule_noFixed.2, typeIIMolecule_upper_isForest⟩
  rw [typeIIMolecule_atoms, Finset.mem_range] at ha
  rw [typeIIMolecule_layer, typeIILayer]
  split_ifs <;> omega

/-- Kruskal spanning-tree and weight-optimality instantiation for `typeIIMolecule`. -/
theorem typeIIMolecule_main_theorem :
    ∃ steps G_final, ∃ σ : Fin typeIIMolecule.bonds.card ≃ ↥typeIIMolecule.bonds,
      ToyModelIITrace 0 1 typeIIMolecule
        (Graph.noEdge (typeIIMolecule.atoms : Set ℕ) (ℕ × ℕ)) steps G_final ∧
      G_final.IsSpanningTree typeIIMolecule.bondGraph ∧
      E(G_final) = (typeIIMolecule.bondGraph.cycleMatroid.greedyFinsetOn
        typeIIMolecule.bonds σ : Set (ℕ × ℕ)) ∧
      (∀ (w : ℕ → ℝ), Monotone w →
        ∀ c : (ℕ × ℕ) → ℝ,
          (∀ i, ∀ hlen : i < (stepRemovedBonds typeIIMolecule steps).length,
            ∀ e ∈ (stepRemovedBonds typeIIMolecule steps)[i], c e = w i) →
          Monotone (fun k ↦ c (σ k)) ∧
          ∀ B : Finset (ℕ × ℕ), typeIIMolecule.bondGraph.cycleMatroid.IsBase (B : Set (ℕ × ℕ)) →
            ∑ e ∈ typeIIMolecule.bondGraph.cycleMatroid.greedyFinsetOn
              typeIIMolecule.bonds σ, c e ≤ ∑ e ∈ B, c e) :=
  main_theorem_toyModelII_connected typeIIMolecule typeIIMolecule_isToyModelII
    typeIIMolecule_connected typeIIMolecule_noFixed.1 typeIIMolecule_noFixed.2

/-! ### Initial Type III Molecule (`main.tex` lines 6068–6177) -/

private def typeIIIChains : List ParticleChain :=
  [ ⟨[0, 1, 7, 8], 0, 1, false, false⟩,
    ⟨[2, 1, 9, 8], 0, 1, false, false⟩,
    ⟨[2, 3, 9, 10], 0, 1, false, false⟩,
    ⟨[4, 3, 11, 10], 0, 1, false, false⟩,
    ⟨[4, 5, 11, 12], 0, 1, false, false⟩,
    ⟨[6, 5, 13, 12], 0, 1, false, false⟩,
    ⟨[0], 0, 0, false, false⟩,
    ⟨[6], 0, 0, false, false⟩,
    ⟨[7], 1, 1, false, false⟩,
    ⟨[13], 1, 1, false, false⟩ ]

private def typeIIILayer (a : ℕ) : ℕ := if a < 7 then 0 else 1

private def typeIIIRank (a : ℕ) : ℕ :=
  if a < 7 then (if a % 2 = 0 then 0 else 1)
  else (if (a - 7) % 2 = 0 then 2 else 3)

private lemma typeIIIChains_valid :
    isParticleChainListValid 14 0 1 typeIIILayer typeIIIRank typeIIIChains = true := by
  decide

/-- Initial 14-atom Type III molecule (`d₁..d₇` indexed `0..6`, `u₁..u₇` indexed `7..13`). -/
def typeIIIMolecule : Molecule ℕ (ℕ × ℕ) :=
  buildMoleculeOfChains 14 0 1 typeIIILayer typeIIIRank typeIIIChains typeIIIChains_valid

private lemma typeIIIMolecule_atoms : typeIIIMolecule.atoms = Finset.range 14 := rfl

private lemma typeIIIMolecule_edges :
    typeIIIMolecule.edges = (chainEdgesList typeIIIChains).toFinset := rfl

private lemma typeIIIMolecule_layer : typeIIIMolecule.layer = typeIIILayer := rfl

private lemma typeIIIMolecule_edgeChild :
    typeIIIMolecule.edgeChild = chainChild typeIIIChains := rfl

private lemma typeIIIMolecule_edgeParent :
    typeIIIMolecule.edgeParent = chainParent typeIIIChains := rfl

private lemma typeIIIMolecule_edgeFixed :
    typeIIIMolecule.edgeFixed = chainFixed typeIIIChains := rfl

/-- The bond graph of `typeIIIMolecule` is connected. -/
theorem typeIIIMolecule_connected : typeIIIMolecule.bondGraph.Connected := by
  refine bondGraph_connected_of_cert typeIIIMolecule (root := 0)
    (step := fun a ↦ match a with
      | 0 => (0, (0, 0))
      | 1 => (0, (0, 1))
      | 2 => (1, (1, 1))
      | 3 => (2, (2, 1))
      | 4 => (3, (3, 1))
      | 5 => (4, (4, 1))
      | 6 => (5, (5, 1))
      | 7 => (1, (0, 2))
      | 8 => (7, (0, 3))
      | 9 => (1, (1, 2))
      | 10 => (9, (2, 3))
      | 11 => (3, (3, 2))
      | 12 => (11, (4, 3))
      | 13 => (5, (5, 2))
      | _ => (0, (0, 0)))
    (depth := fun a ↦ if a < 7 then a else match a with
      | 7 => 2 | 9 => 2 | 8 => 3 | 10 => 3 | 11 => 4 | 12 => 5 | _ => 6) ?_
  decide

/-- `typeIIIMolecule` has neither top nor bottom fixed ends. -/
theorem typeIIIMolecule_noFixed :
    typeIIIMolecule.noTopFixedEnd ∧ typeIIIMolecule.noBottomFixedEnd :=
  noFixed_of_all_false fun e he ↦ by
    rw [typeIIIMolecule_edges, List.mem_toFinset] at he
    rw [typeIIIMolecule_edgeFixed]
    have hdec : ∀ e ∈ chainEdgesList typeIIIChains,
        chainFixed typeIIIChains e = false := by
      decide
    exact hdec e he

/-- The connecting set `X` of `typeIIIMolecule` is `{7, 9, 11, 13}` (`u₁, u₃, u₅, u₇`,
cardinality `4`). -/
theorem typeIIIMolecule_connectingSet :
    typeIIIMolecule.connectingSet 0 1 = {7, 9, 11, 13} := by
  refine connectingSet_eq_of_filter typeIIIMolecule 0 1 {7, 9, 11, 13} ?_
  decide

/-- `typeIIIMolecule` has `6` cross-layer bonds
`{(0, 2), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)}` between `M_D` and `M_U`. -/
theorem typeIIIMolecule_crossLayerBonds :
    typeIIIMolecule.crossLayerBonds 0 1 =
      {(0, 2), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)} := by
  refine crossLayerBonds_eq_of_filter typeIIIMolecule 0 1
    {(0, 2), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)} ?_
  decide

/-- `typeIIIMolecule` satisfies the Toy model III regime `IsToyModelIIIRegime 0 1`
(`|X| = 4 < 6 = |crossLayerBonds|`). -/
theorem typeIIIMolecule_isToyModelIII : typeIIIMolecule.IsToyModelIIIRegime 0 1 := by
  rw [Molecule.isToyModelIIIRegime_def, Molecule.isTwoLayer_def,
    typeIIIMolecule_connectingSet, typeIIIMolecule_crossLayerBonds]
  refine ⟨⟨by decide, fun a ha ↦ ?_⟩, by decide⟩
  rw [typeIIIMolecule_atoms, Finset.mem_range] at ha
  rw [typeIIIMolecule_layer, typeIIILayer]
  split_ifs <;> omega

/-- Kruskal spanning-tree and weight-optimality instantiation for `typeIIIMolecule`. -/
theorem typeIIIMolecule_main_theorem :
    ∃ steps G_final, ∃ σ : Fin typeIIIMolecule.bonds.card ≃ ↥typeIIIMolecule.bonds,
      ToyModelIIITrace 0 1 typeIIIMolecule
        (Graph.noEdge (typeIIIMolecule.atoms : Set ℕ) (ℕ × ℕ)) steps G_final ∧
      G_final.IsSpanningTree typeIIIMolecule.bondGraph ∧
      E(G_final) = (typeIIIMolecule.bondGraph.cycleMatroid.greedyFinsetOn
        typeIIIMolecule.bonds σ : Set (ℕ × ℕ)) ∧
      (∀ (w : ℕ → ℝ), Monotone w →
        ∀ c : (ℕ × ℕ) → ℝ,
          (∀ i, ∀ hlen : i < (stepRemovedBonds typeIIIMolecule steps).length,
            ∀ e ∈ (stepRemovedBonds typeIIIMolecule steps)[i], c e = w i) →
          Monotone (fun k ↦ c (σ k)) ∧
          ∀ B : Finset (ℕ × ℕ), typeIIIMolecule.bondGraph.cycleMatroid.IsBase (B : Set (ℕ × ℕ)) →
            ∑ e ∈ typeIIIMolecule.bondGraph.cycleMatroid.greedyFinsetOn
              typeIIIMolecule.bonds σ, c e ≤ ∑ e ∈ B, c e) :=
  main_theorem_toyModelIII_connected typeIIIMolecule typeIIIMolecule_isToyModelIII
    typeIIIMolecule_connected

/-! ### Connected Literal `#2-conn > |X|` Toy Model III Witness (`main.tex` lines 5923–5926) -/

private def literalTypeIIIChains : List ParticleChain :=
  [ ⟨[0, 3], 0, 1, true, true⟩,
    ⟨[0, 2, 4], 0, 1, true, true⟩,
    ⟨[1, 3], 0, 1, true, true⟩,
    ⟨[1, 4], 0, 1, true, true⟩,
    ⟨[2], 0, 0, true, true⟩ ]

private def literalTypeIIILayer (a : ℕ) : ℕ := if a < 3 then 0 else 1

private lemma literalTypeIIIChains_valid :
    isParticleChainListValid 5 0 1 literalTypeIIILayer id literalTypeIIIChains = true := by
  decide

/-- Connected 5-atom two-layer molecule (`M_D = {0, 1, 2}`, `M_U = {3, 4}`) with fixed ends in
which every atom has initial degree `2`, `connectingSet 0 1 = {3, 4}` (`|X| = 2`), and all `4`
cross-layer bonds are genuine `2`-connections (`numTwoConnections 0 1 = 4 > 2 = |X|`). -/
def literalTypeIIIMolecule : Molecule ℕ (ℕ × ℕ) :=
  buildMoleculeOfChains 5 0 1 literalTypeIIILayer id literalTypeIIIChains
    literalTypeIIIChains_valid

/-- The bond graph of `literalTypeIIIMolecule` (the 5-cycle `0–2–4–1–3–0`) is connected. -/
theorem literalTypeIIIMolecule_connected : literalTypeIIIMolecule.bondGraph.Connected := by
  refine bondGraph_connected_of_cert literalTypeIIIMolecule (root := 0)
    (step := fun a ↦ match a with
      | 0 => (0, (0, 0))
      | 2 => (0, (1, 1))
      | 3 => (0, (0, 1))
      | 4 => (2, (1, 2))
      | 1 => (3, (2, 1))
      | _ => (0, (0, 0)))
    (depth := fun a ↦ match a with
      | 0 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | 1 => 2 | _ => 0) ?_
  decide

/-- The connecting set `X` of `literalTypeIIIMolecule` is `{3, 4}` (cardinality `2`). -/
theorem literalTypeIIIMolecule_connectingSet :
    literalTypeIIIMolecule.connectingSet 0 1 = {3, 4} := by
  refine connectingSet_eq_of_filter literalTypeIIIMolecule 0 1 {3, 4} ?_
  decide

/-- The `2`-connection set of `literalTypeIIIMolecule` consists of all `4` cross-layer bonds
`{(0, 1), (1, 2), (2, 1), (3, 1)}`. -/
theorem literalTypeIIIMolecule_twoConnections :
    literalTypeIIIMolecule.twoConnections 0 1 = {(0, 1), (1, 2), (2, 1), (3, 1)} := by
  refine twoConnections_eq_of_filter literalTypeIIIMolecule 0 1
    {(0, 1), (1, 2), (2, 1), (3, 1)} ?_
  decide

/-- `literalTypeIIIMolecule` has `#2-conn = 4` (attaining the sharp `2 |X|` bound on `|X| = 2`). -/
theorem literalTypeIIIMolecule_numTwoConnections :
    literalTypeIIIMolecule.numTwoConnections 0 1 = 4 := by
  rw [Molecule.numTwoConnections_def, literalTypeIIIMolecule_twoConnections]
  decide

/-- `literalTypeIIIMolecule` inhabits the literal `#2-conn > |X|` Toy model III regime
(`0 < |X| = 2 < 4 = #2-conn`). -/
theorem literalTypeIIIMolecule_isToyModelIIILiteral :
    literalTypeIIIMolecule.IsToyModelIIILiteral 0 1 := by
  rw [Molecule.isToyModelIIILiteral_def, Molecule.isTwoLayer_def,
    literalTypeIIIMolecule_connectingSet, literalTypeIIIMolecule_numTwoConnections]
  refine ⟨⟨by decide, fun a ha ↦ ?_⟩, by decide⟩
  change a ∈ Finset.range 5 at ha
  rw [Finset.mem_range] at ha
  change literalTypeIIILayer a = 1 ∨ literalTypeIIILayer a = 0
  unfold literalTypeIIILayer
  split_ifs <;> omega

/-- Kruskal spanning-tree and weight-optimality instantiation on `literalTypeIIIMolecule`
(`0 < |X| < #2-conn`). -/
theorem literalTypeIIIMolecule_main_theorem :
    ∃ steps G_final, ∃ σ : Fin literalTypeIIIMolecule.bonds.card ≃ ↥literalTypeIIIMolecule.bonds,
      ToyModelIIITrace 0 1 literalTypeIIIMolecule
        (Graph.noEdge (literalTypeIIIMolecule.atoms : Set ℕ) (ℕ × ℕ)) steps G_final ∧
      G_final.IsSpanningTree literalTypeIIIMolecule.bondGraph ∧
      E(G_final) = (literalTypeIIIMolecule.bondGraph.cycleMatroid.greedyFinsetOn
        literalTypeIIIMolecule.bonds σ : Set (ℕ × ℕ)) ∧
      (∀ (w : ℕ → ℝ), Monotone w →
        ∀ c : (ℕ × ℕ) → ℝ,
          (∀ i, ∀ hlen : i < (stepRemovedBonds literalTypeIIIMolecule steps).length,
            ∀ e ∈ (stepRemovedBonds literalTypeIIIMolecule steps)[i], c e = w i) →
          Monotone (fun k ↦ c (σ k)) ∧
          ∀ B : Finset (ℕ × ℕ),
            literalTypeIIIMolecule.bondGraph.cycleMatroid.IsBase (B : Set (ℕ × ℕ)) →
            ∑ e ∈ literalTypeIIIMolecule.bondGraph.cycleMatroid.greedyFinsetOn
              literalTypeIIIMolecule.bonds σ, c e ≤ ∑ e ∈ B, c e) :=
  main_theorem_toyModelIII_literal_connected literalTypeIIIMolecule
    literalTypeIIIMolecule_isToyModelIIILiteral literalTypeIIIMolecule_connected

end InitialTikzMolecules

end Papers.arxiv_2609_38061
