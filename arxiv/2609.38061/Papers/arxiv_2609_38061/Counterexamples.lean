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

public import Papers.arxiv_2609_38061.Witnesses

/-!
# Source-Discrepancy Counterexamples on Admissible Molecules (`arXiv:2609.38061v1`)

This module constructs genuine, connected, fixed-end-free two-layer collision molecules
(`Molecule ℕ (ℕ × ℕ)`) certifying the four algorithmic/definitional statement discrepancies
documented in `README.md#formalization-notes` (alongside `upSix_step4_cycle_refute` in
`UpSixWitness.lean`):

1. **Toy model II `#comp(X) ≫ |X|` discrepancy** (`main.tex` lines 1302, 4617–4620):
   `typeIIMolecule_numComponentsX_eq_card` and `typeIIMolecule_not_isToyModelIILiteral` certify on
   the connected fixed-end-free initial Type II molecule `typeIIMolecule` (`main.tex` lines
   5312–5438) that `(connectingSet 0 1).card = 3 = numComponentsX 0 1`, refuting `#comp(X) > |X|`
   while satisfying the combinatorial regime `IsToyModelIIRegime 0 1`.
2. **Toy model I Steps (4), (6) and Toy model I+ Steps (4), (6) degree-`≤ 2` deadlock**
   (`main.tex` lines 1892, 1928–1930, 2846, 2851–2852): `lowDegCounterexampleMolecule` is a 5-atom
   connected fixed-end-free molecule satisfying both `IsToyModelI 0 1` and
   `IsToyModelIPlusRegime 0 1`. Cutting the unique lowest upper atom `{3}` and the unique `{33}`
   pair `{1, 2}` in `M_D` leaves `M₂` where `M₂.layerAtoms 0 = {0}` has `M₂.degree 0 = 2`, so
   `¬ M₂.IsProper (M₂.layerAtoms 0)` holds while `M₂.layerAtoms 0` contains no `{33}` pair, no
   `{343}` triple, and no degree-3 atom (and similarly after cutting `{4}` in Step (6)).
3. **Toy model I Step (2) `m`-only bond retention** (`main.tex` line 1834):
   `step2CounterexampleMolecule` is a 5-atom connected fixed-end-free `IsToyModelI 0 1` molecule
   where cutting the unique lowest upper atom `{2}` leaves `n = 3` as the unique lowest upper atom
   (`deg = 3`) adjacent to the unique degree-3 atom `m = 0 ∈ M_D`. Any subgraph whose edges come
   only from Step-1 removed bonds `M.removedBonds {2}`, bonds incident to `m = 0`
   (`M₁.removedBonds {0}`), and surviving residual bonds `M₂.bonds` omits the bridge `(0, 3)`
   (`3–4`), hence fails to connect `0` to `4` or form a spanning tree of `M.bondGraph`.
4. **`#2-conn` degree-`2` definition vs cross-layer bond count in `Figure 3` and Toy model III**
   (`main.tex` lines 1670–1671, 1747, 5923–5926, 6068–6177):
   `typeIMolecule_numTwoConnections_vs_crossLayerBonds` and
   `typeIIIMolecule_not_isToyModelIIILiteral` certify that on fixed-end-free molecules
   `numTwoConnections 0 1 = 0` (`numTwoConnections_eq_zero_of_noTopFixedEnd`), whereas
   `crossLayerBonds 0 1` has cardinality `5` on `typeIMolecule` (`Figure 3`) and `6 > 4 = |X|` on
   `typeIIIMolecule` (`IsToyModelIIIRegime 0 1`, alongside `literalTypeIIIMolecule` in `Witnesses`
   inhabiting `IsToyModelIIILiteral 0 1`).

## Main declarations

* `typeIIMolecule_numComponentsX_eq_card`, `typeIIMolecule_not_isToyModelIILiteral`: concrete
  refutation of `IsToyModelIILiteral` on `typeIIMolecule`.
* `lowDegCounterexampleMolecule`, `lowDegCounterexample_isToyModelI`,
  `lowDegCounterexample_isToyModelIPlus`, `lowDegCounterexample_step4_and_step6_deadlock`:
  5-atom connected fixed-end-free counterexample for Toy model I / I+ Steps (4) and (6).
* `step2CounterexampleMolecule`, `step2Counterexample_isToyModelI`,
  `step2Counterexample_m_only_disconnected`: 5-atom connected fixed-end-free counterexample for
  Toy model I Step (2) `m`-only bond retention.
* `typeIMolecule_numTwoConnections_vs_crossLayerBonds`,
  `typeIIIMolecule_not_isToyModelIIILiteral`: `#2-conn` vs `crossLayerBonds` certifications on
  `typeIMolecule` (`Figure 3`) and `typeIIIMolecule`.

## Source correspondence

* Section 1 & Section 3.3 (`main.tex` lines 1302, 4617–4620):
  `typeIIMolecule_numComponentsX_eq_card`, `typeIIMolecule_not_isToyModelIILiteral`.
* Section 3.1 & Section 3.2 (`main.tex` lines 1892, 1928–1930, 2846, 2851–2852):
  `lowDegCounterexampleMolecule`, `lowDegCounterexample_step4_and_step6_deadlock`.
* Section 3.1 (`main.tex` line 1834): `step2CounterexampleMolecule`,
  `step2Counterexample_m_only_disconnected`.
* Section 3 & Section 3.4 (`main.tex` lines 1670–1671, 1747, 5923–5926, 6068–6177):
  `typeIMolecule_numTwoConnections_vs_crossLayerBonds`,
  `typeIIIMolecule_not_isToyModelIIILiteral`.

## Formalization Notes

All declarations in this module provide compiling counterexamples on genuine admissible molecules
for the items documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_38061

open Set Relation
open scoped Graph

/-! ### Shared decidable residual-degree helper -/

section ResidualDegreeHelper

private lemma residualMolecule_degree_add_cross {α β : Type*} [DecidableEq α] [DecidableEq β]
    (M : Molecule α β) (steps : List (Finset α)) {a : α}
    (ha : a ∈ (residualMolecule M steps).atoms) :
    (residualMolecule M steps).degree a +
      ((M.incidentEdges a).filter (fun e ↦
        (M.edgeChild e = some a ∧ ∃ b ∈ M.atoms \ (residualMolecule M steps).atoms,
          M.edgeParent e = some b) ∨
        (M.edgeParent e = some a ∧ ∃ b ∈ M.atoms \ (residualMolecule M steps).atoms,
          M.edgeChild e = some b))).card = M.degree a := by
  induction steps generalizing M with
  | nil =>
    rw [residualMolecule_nil] at ha ⊢
    rw [Finset.sdiff_self]
    have hempty : (M.incidentEdges a).filter (fun e ↦
        (M.edgeChild e = some a ∧ ∃ b ∈ (∅ : Finset α), M.edgeParent e = some b) ∨
        (M.edgeParent e = some a ∧ ∃ b ∈ (∅ : Finset α), M.edgeChild e = some b)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [Finset.mem_filter] at he
      rcases he.2 with ⟨_, b, hb, _⟩ | ⟨_, b, hb, _⟩ <;> exact Finset.notMem_empty b hb
    rw [hempty, Finset.card_empty, Nat.add_zero]
  | cons S rest ih =>
    rw [residualMolecule_cons] at ha ⊢
    let M₁ := M.cutAtoms S
    let R := residualMolecule M₁ rest
    have ha₁ : a ∈ M₁.atoms := residualMolecule_atoms_subset M₁ rest ha
    have ha_sdiff : a ∈ M.atoms \ S := by simpa [M₁, Molecule.cutAtoms_atoms] using ha₁
    have hih := ih M₁ ha
    have hstep := M.cutAtoms_degree_add_card_crossBonds ha_sdiff
    rw [M.cutAtoms_incidentEdges ha_sdiff] at hih
    let F₁ := (M.incidentEdges a).filter (fun e ↦
      (M₁.edgeChild e = some a ∧ ∃ b ∈ M₁.atoms \ R.atoms, M₁.edgeParent e = some b) ∨
      (M₁.edgeParent e = some a ∧ ∃ b ∈ M₁.atoms \ R.atoms, M₁.edgeChild e = some b))
    let F₀ := (M.incidentEdges a).filter (fun e ↦
      (M.edgeChild e = some a ∧ ∃ b ∈ S, M.edgeParent e = some b) ∨
      (M.edgeParent e = some a ∧ ∃ b ∈ S, M.edgeChild e = some b))
    let F := (M.incidentEdges a).filter (fun e ↦
      (M.edgeChild e = some a ∧ ∃ b ∈ M.atoms \ R.atoms, M.edgeParent e = some b) ∨
      (M.edgeParent e = some a ∧ ∃ b ∈ M.atoms \ R.atoms, M.edgeChild e = some b))
    have hdisj : Disjoint F₁ F₀ := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [F₁, F₀, M₁, Finset.mem_filter, Molecule.cutAtoms_atoms,
        Molecule.cutAtoms_edgeChild_eq_some_iff, Molecule.cutAtoms_edgeParent_eq_some_iff,
        Finset.mem_sdiff] at he1 he2
      rcases he1.2 with ⟨⟨hca, _⟩, b, ⟨⟨_, hbS⟩, hbR⟩, hpb, _⟩ |
          ⟨⟨hpa, _⟩, b, ⟨⟨_, hbS⟩, hbR⟩, hcb, _⟩
      · rcases he2.2 with ⟨_, b', hb'S, hpb'⟩ | ⟨hpa, _⟩
        · rw [hpb] at hpb'; cases hpb'; exact hbS hb'S
        · rw [hpa] at hpb; cases hpb; exact hbR ha
      · rcases he2.2 with ⟨hca, _⟩ | ⟨_, b', hb'S, hcb'⟩
        · rw [hca] at hcb; cases hcb; exact hbR ha
        · rw [hcb] at hcb'; cases hcb'; exact hbS hb'S
    have hunion : F₁ ∪ F₀ = F := by
      ext e
      simp only [F₁, F₀, F, M₁, Finset.mem_union, Finset.mem_filter, Molecule.cutAtoms_atoms,
        Molecule.cutAtoms_edgeChild_eq_some_iff, Molecule.cutAtoms_edgeParent_eq_some_iff,
        Finset.mem_sdiff]
      constructor
      · rintro (⟨he, ⟨⟨hca, _⟩, b, ⟨⟨hbM, _⟩, hbR⟩, hpb, _⟩ |
            ⟨⟨hpa, _⟩, b, ⟨⟨hbM, _⟩, hbR⟩, hcb, _⟩⟩ |
          ⟨he, ⟨hca, b, hbS, hpb⟩ | ⟨hpa, b, hbS, hcb⟩⟩)
        · exact ⟨he, Or.inl ⟨hca, b, ⟨hbM, hbR⟩, hpb⟩⟩
        · exact ⟨he, Or.inr ⟨hpa, b, ⟨hbM, hbR⟩, hcb⟩⟩
        · have heM : e ∈ M.edges := (Molecule.mem_incidentEdges_iff.mp he).1
          have hbM : b ∈ M.atoms := M.edgeParent_mem e heM b hpb
          refine ⟨he, Or.inl ⟨hca, b, ⟨hbM, fun hbR ↦ ?_⟩, hpb⟩⟩
          have hb₁ : b ∈ (M.cutAtoms S).atoms := residualMolecule_atoms_subset _ rest hbR
          rw [Molecule.cutAtoms_atoms, Finset.mem_sdiff] at hb₁
          exact hb₁.2 hbS
        · have heM : e ∈ M.edges := (Molecule.mem_incidentEdges_iff.mp he).1
          have hbM : b ∈ M.atoms := M.edgeChild_mem e heM b hcb
          refine ⟨he, Or.inr ⟨hpa, b, ⟨hbM, fun hbR ↦ ?_⟩, hcb⟩⟩
          have hb₁ : b ∈ (M.cutAtoms S).atoms := residualMolecule_atoms_subset _ rest hbR
          rw [Molecule.cutAtoms_atoms, Finset.mem_sdiff] at hb₁
          exact hb₁.2 hbS
      · rintro ⟨he, ⟨hca, b, ⟨hbM, hbR⟩, hpb⟩ | ⟨hpa, b, ⟨hbM, hbR⟩, hcb⟩⟩
        · by_cases hbS : b ∈ S
          · exact Or.inr ⟨he, Or.inl ⟨hca, b, hbS, hpb⟩⟩
          · exact Or.inl ⟨he, Or.inl ⟨⟨hca, Finset.mem_sdiff.mp ha_sdiff⟩, b,
              ⟨⟨hbM, hbS⟩, hbR⟩, hpb, hbM, hbS⟩⟩
        · by_cases hbS : b ∈ S
          · exact Or.inr ⟨he, Or.inr ⟨hpa, b, hbS, hcb⟩⟩
          · exact Or.inl ⟨he, Or.inr ⟨⟨hpa, Finset.mem_sdiff.mp ha_sdiff⟩, b,
              ⟨⟨hbM, hbS⟩, hbR⟩, hcb, hbM, hbS⟩⟩
    have hcards : F.card = F₁.card + F₀.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    change R.degree a + F.card = M.degree a
    change R.degree a + F₁.card = M₁.degree a at hih
    change M₁.degree a + F₀.card = M.degree a at hstep
    omega

private lemma residualMolecule_degree_eq_four_sub {α β : Type*} [DecidableEq α] [DecidableEq β]
    (M : Molecule α β) (hnoTop : M.noTopFixedEnd) (hnoBot : M.noBottomFixedEnd)
    (steps : List (Finset α)) {a : α} (ha : a ∈ (residualMolecule M steps).atoms) :
    (residualMolecule M steps).degree a =
      4 - (M.edges.filter (fun e ↦
        (M.edgeChild e = some a ∧ ∃ b ∈ M.atoms \ (residualMolecule M steps).atoms,
          M.edgeParent e = some b) ∨
        (M.edgeParent e = some a ∧ ∃ b ∈ M.atoms \ (residualMolecule M steps).atoms,
          M.edgeChild e = some b))).card := by
  have hsum := residualMolecule_degree_add_cross M steps ha
  have hcongr : (M.incidentEdges a).filter (fun e ↦
      (M.edgeChild e = some a ∧ ∃ b ∈ M.atoms \ (residualMolecule M steps).atoms,
        M.edgeParent e = some b) ∨
      (M.edgeParent e = some a ∧ ∃ b ∈ M.atoms \ (residualMolecule M steps).atoms,
        M.edgeChild e = some b)) =
    M.edges.filter (fun e ↦
      (M.edgeChild e = some a ∧ ∃ b ∈ M.atoms \ (residualMolecule M steps).atoms,
        M.edgeParent e = some b) ∨
      (M.edgeParent e = some a ∧ ∃ b ∈ M.atoms \ (residualMolecule M steps).atoms,
        M.edgeChild e = some b)) := by
    ext e
    simp only [Finset.mem_filter, Molecule.mem_incidentEdges_iff]
    constructor
    · rintro ⟨⟨he, _⟩, h⟩; exact ⟨he, h⟩
    · rintro ⟨he, h⟩
      rcases h with ⟨hc, b, hb, hp⟩ | ⟨hp, b, hb, hc⟩
      · exact ⟨⟨he, Or.inl hc⟩, Or.inl ⟨hc, b, hb, hp⟩⟩
      · exact ⟨⟨he, Or.inr hp⟩, Or.inr ⟨hp, b, hb, hc⟩⟩
  rw [hcongr] at hsum
  have h4 := M.degree_eq_four_of_noFixed hnoTop hnoBot (residualMolecule_atoms_subset M steps ha)
  omega

end ResidualDegreeHelper

/-! ### 1. Toy Model II `#comp(X) ≫ |X|` Counterexample (`main.tex` lines 1302, 4617–4620) -/

section ToyModelIICounterexample

/-- On the initial Type II molecule `typeIIMolecule`, `#comp(X) = |X| = 3`, attaining the universal
upper bound `numComponentsX_le_card` with equality rather than strict inequality `#comp(X) > |X|`.
-/
theorem typeIIMolecule_numComponentsX_eq_card :
    typeIIMolecule.numComponentsX 0 1 = (typeIIMolecule.connectingSet 0 1).card := by
  rw [typeIIMolecule_numComponentsX, typeIIMolecule_connectingSet]
  decide

/-- `typeIIMolecule` is a connected, fixed-end-free two-layer molecule satisfying
`IsToyModelIIRegime 0 1` with nonempty `X`, yet refutes `IsToyModelIILiteral 0 1`
(`#comp(X) > |X|`). -/
theorem typeIIMolecule_not_isToyModelIILiteral :
    typeIIMolecule.bondGraph.Connected ∧
    typeIIMolecule.noTopFixedEnd ∧
    typeIIMolecule.noBottomFixedEnd ∧
    typeIIMolecule.IsToyModelIIRegime 0 1 ∧
    (typeIIMolecule.connectingSet 0 1).Nonempty ∧
    ¬ typeIIMolecule.IsToyModelIILiteral 0 1 :=
  ⟨typeIIMolecule_connected, typeIIMolecule_noFixed.1, typeIIMolecule_noFixed.2,
    typeIIMolecule_isToyModelII, by rw [typeIIMolecule_connectingSet]; decide,
    typeIIMolecule.isToyModelIILiteral_false 0 1⟩

end ToyModelIICounterexample

/-! ### 2. Toy Model I / I+ Low-Degree `M_D` Deadlock (`main.tex` lines 1892, 1928, 2846, 2851) -/

section LowDegCounterexample

private def lowDegChains : List ParticleChain :=
  [ ⟨[0, 1, 3, 4], 0, 1, false, false⟩,
    ⟨[0, 2, 4], 0, 1, false, false⟩,
    ⟨[1, 2, 3], 0, 1, false, false⟩ ]

private def lowDegLayer (a : ℕ) : ℕ := if a < 3 then 0 else 1

private lemma lowDegChains_valid :
    isParticleChainListValid 5 0 1 lowDegLayer id lowDegChains = true := by
  decide

/-- Connected 5-atom fixed-end-free molecule (`M_D = {0, 1, 2}`, `M_U = {3, 4}`) satisfying both
`IsToyModelI 0 1` and `IsToyModelIPlusRegime 0 1`, on which cutting `{3}` and the `{33}` pair
`{1, 2}` leaves `0 ∈ M_D` of degree `2`. -/
def lowDegCounterexampleMolecule : Molecule ℕ (ℕ × ℕ) :=
  buildMoleculeOfChains 5 0 1 lowDegLayer id lowDegChains lowDegChains_valid

private lemma lowDeg_atoms : lowDegCounterexampleMolecule.atoms = Finset.range 5 := rfl
private lemma lowDeg_edges :
    lowDegCounterexampleMolecule.edges = (chainEdgesList lowDegChains).toFinset := rfl
private lemma lowDeg_layer : lowDegCounterexampleMolecule.layer = lowDegLayer := rfl
private lemma lowDeg_edgeChild :
    lowDegCounterexampleMolecule.edgeChild = chainChild lowDegChains := rfl
private lemma lowDeg_edgeParent :
    lowDegCounterexampleMolecule.edgeParent = chainParent lowDegChains := rfl
private lemma lowDeg_edgeFixed :
    lowDegCounterexampleMolecule.edgeFixed = chainFixed lowDegChains := rfl

/-- `lowDegCounterexampleMolecule` has a connected bond graph. -/
theorem lowDegCounterexample_connected : lowDegCounterexampleMolecule.bondGraph.Connected := by
  refine bondGraph_connected_of_cert lowDegCounterexampleMolecule (root := 0)
    (step := fun a ↦ match a with
      | 0 => (0, (0, 0))
      | 1 => (0, (0, 1))
      | 2 => (0, (1, 1))
      | 3 => (1, (0, 2))
      | 4 => (2, (1, 2))
      | _ => (0, (0, 0)))
    (depth := fun a ↦ match a with | 0 => 0 | 1 => 1 | 2 => 1 | _ => 2) ?_
  decide

/-- `lowDegCounterexampleMolecule` has no top or bottom fixed ends. -/
theorem lowDegCounterexample_noFixed :
    lowDegCounterexampleMolecule.noTopFixedEnd ∧
    lowDegCounterexampleMolecule.noBottomFixedEnd := by
  rw [Molecule.noTop_and_noBottom_iff_all_not_fixed]
  intro e he
  rw [lowDeg_edges, List.mem_toFinset] at he
  rw [lowDeg_edgeFixed]
  have hdec : ∀ e ∈ chainEdgesList lowDegChains, chainFixed lowDegChains e = false := by decide
  exact hdec e he

/-- Connecting set `X` of `lowDegCounterexampleMolecule` equals `{3, 4} = M_U`. -/
theorem lowDegCounterexample_connectingSet :
    lowDegCounterexampleMolecule.connectingSet 0 1 = {3, 4} := by
  refine connectingSet_eq_of_filter lowDegCounterexampleMolecule 0 1 {3, 4} ?_
  ext a
  simp only [Finset.mem_filter, Molecule.mem_layerAtoms_iff, lowDeg_atoms, lowDeg_layer,
    lowDeg_edges, List.mem_toFinset, lowDeg_edgeChild, lowDeg_edgeParent, and_assoc]
  by_cases ha : a ∈ Finset.range 5
  · have hdec : ∀ a ∈ Finset.range 5,
        (a ∈ Finset.range 5 ∧ lowDegLayer a = 1 ∧
          ∃ d ∈ Finset.range 5, lowDegLayer d = 0 ∧ ∃ e ∈ chainEdgesList lowDegChains,
            (chainChild lowDegChains e = some a ∧ chainParent lowDegChains e = some d) ∨
            (chainChild lowDegChains e = some d ∧ chainParent lowDegChains e = some a)) ↔
          a ∈ ({3, 4} : Finset ℕ) := by decide
    exact hdec a ha
  · constructor
    · rintro ⟨ha', _⟩; exact False.elim (ha ha')
    · intro ha'
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
      rw [Finset.mem_range] at ha; omega

/-- `lowDegCounterexampleMolecule` satisfies `IsToyModelI 0 1`. -/
theorem lowDegCounterexample_isToyModelI : lowDegCounterexampleMolecule.IsToyModelI 0 1 := by
  rw [Molecule.isToyModelI_def]
  refine ⟨⟨by decide, fun a ha ↦ ?_⟩, ?_, numTwoConnections_eq_zero_of_noFixed _ 0 1
    lowDegCounterexample_noFixed.1 lowDegCounterexample_noFixed.2⟩
  · rw [lowDeg_atoms, Finset.mem_range] at ha
    rw [lowDeg_layer, lowDegLayer]; split_ifs <;> omega
  · rw [lowDegCounterexample_connectingSet]
    ext a
    simp only [Molecule.mem_layerAtoms_iff, lowDeg_atoms, lowDeg_layer]
    by_cases ha : a ∈ Finset.range 5
    · have hdec : ∀ a ∈ Finset.range 5,
          a ∈ ({3, 4} : Finset ℕ) ↔ a ∈ Finset.range 5 ∧ lowDegLayer a = 1 := by decide
      exact hdec a ha
    · constructor
      · intro ha'; simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
        rw [Finset.mem_range] at ha; omega
      · rintro ⟨ha', _⟩; exact False.elim (ha ha')

/-- `lowDegCounterexampleMolecule` also satisfies `IsToyModelIPlusRegime 0 1` (`#comp(X) = 1 < 2`).
-/
theorem lowDegCounterexample_isToyModelIPlus :
    lowDegCounterexampleMolecule.IsToyModelIPlusRegime 0 1 := by
  rw [Molecule.isToyModelIPlusRegime_def]
  refine ⟨lowDegCounterexample_isToyModelI.1, lowDegCounterexample_isToyModelI.2.2, fun _ ↦ ?_⟩
  have hle1 : lowDegCounterexampleMolecule.numComponentsX 0 1 ≤ 1 := by
    rw [Molecule.numComponentsX_def, lowDegCounterexample_connectingSet,
      Graph.componentCount_eq_natCard_toSimpleGraph]
    let H := lowDegCounterexampleMolecule.bondGraph.induce (({3, 4} : Finset ℕ) : Set ℕ)
    have hl34 : H.IsLink (0, 3) 3 4 := by
      rw [Graph.induce_isLink, Molecule.bondGraph_isLink_iff, lowDeg_edges, lowDeg_edgeChild,
        lowDeg_edgeParent]
      exact ⟨⟨by decide, Or.inl ⟨rfl, rfl⟩⟩, by decide, by decide⟩
    let f : Unit → H.toSimpleGraph.ConnectedComponent :=
      fun _ ↦ H.toSimpleGraph.connectedComponentMk ⟨3, by rw [Graph.vertexSet_induce]; simp⟩
    have hsurj : Function.Surjective f := by
      intro C
      induction C using SimpleGraph.ConnectedComponent.ind with | h v =>
      refine ⟨(), SimpleGraph.ConnectedComponent.sound ?_⟩
      apply Graph.toSimpleGraph_reachable_iff.mpr
      have hv := v.2
      simp only [H, Graph.vertexSet_induce, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton] at hv
      rcases hv with h3 | h4
      · rw [h3]; exact .refl (Subtype.prop _)
      · rw [h4]; exact hl34.reachable
    simpa using Nat.card_le_card_of_surjective f hsurj
  rw [lowDegCounterexample_connectingSet]
  exact lt_of_le_of_lt hle1 (by decide)

private lemma lowDeg_deg_steps (steps : List (Finset ℕ)) (a : ℕ)
    (ha : a ∈ (residualMolecule lowDegCounterexampleMolecule steps).atoms) :
    (residualMolecule lowDegCounterexampleMolecule steps).degree a =
      4 - ((chainEdgesList lowDegChains).toFinset.filter (fun e ↦
        (chainChild lowDegChains e = some a ∧
          ∃ b ∈ Finset.range 5 \ (residualMolecule lowDegCounterexampleMolecule steps).atoms,
            chainParent lowDegChains e = some b) ∨
        (chainParent lowDegChains e = some a ∧
          ∃ b ∈ Finset.range 5 \ (residualMolecule lowDegCounterexampleMolecule steps).atoms,
            chainChild lowDegChains e = some b))).card := by
  have h := residualMolecule_degree_eq_four_sub lowDegCounterexampleMolecule
    lowDegCounterexample_noFixed.1 lowDegCounterexample_noFixed.2 steps ha
  rwa [lowDeg_edges, lowDeg_atoms, lowDeg_edgeChild, lowDeg_edgeParent] at h

/-- Executing the forced cuts `{3}` (unique lowest atom in `M_U`, with no degree-3 neighbor in
`M_D`) and `{1, 2}` (unique `{33}` pair in `M_D`) on `lowDegCounterexampleMolecule` yields
`M₂ = (M.cutAtoms {3}).cutAtoms {1, 2}` and `M₃ = M₂.cutAtoms {4}` where:
1. `3` is the unique lowest atom in `M.layerAtoms 1`, and every atom in `M.layerAtoms 0` has
   degree `4`;
2. in `M₁ = M.cutAtoms {3}`, `{1, 2}` is an adjacent `{33}` pair in `M_D`;
3. in `M₂ = M₁.cutAtoms {1, 2}`, `M₂.layerAtoms 0 = {0}` has `M₂.degree 0 = 2`, so
   `¬ M₂.IsProper (M₂.layerAtoms 0)` holds while `M₂.layerAtoms 0` contains no degree-3 atom (hence
   neither Step (3) `{33}` nor Step (4) `{343}` applies);
4. after cutting the remaining upper atom `4` (`M₃ = M₂.cutAtoms {4}`), `M₃.layerAtoms 1 = ∅`,
   `M₃.atoms = {0} ≠ ∅`, `¬ M₃.IsProper (M₃.layerAtoms 0)`, and `M₃.layerAtoms 0` has no degree-3
   atom, so Step (6) cannot cut `{0}` without a degree-`≤ 2` rule. -/
theorem lowDegCounterexample_step4_and_step6_deadlock :
    let M := lowDegCounterexampleMolecule
    let M₁ := M.cutAtoms {3}
    let M₂ := M₁.cutAtoms {1, 2}
    let M₃ := M₂.cutAtoms {4}
    (∀ u ∈ M.layerAtoms 1, (∀ x ∈ M.layerAtoms 1, ¬ M.parentDigraph.Adj x u) ↔ u = 3) ∧
    (∀ d ∈ M.layerAtoms 0, M.degree d = 4) ∧
    M₁.degree 1 = 3 ∧ M₁.degree 2 = 3 ∧ M₁.bondGraph.Adj 1 2 ∧
    M₂.layerAtoms 0 = {0} ∧ M₂.degree 0 = 2 ∧ ¬ M₂.IsProper (M₂.layerAtoms 0) ∧
    (∀ d ∈ M₂.layerAtoms 0, M₂.degree d ≠ 3) ∧
    M₃.layerAtoms 1 = ∅ ∧ M₃.atoms = {0} ∧ ¬ M₃.IsProper (M₃.layerAtoms 0) ∧
    (∀ d ∈ M₃.layerAtoms 0, M₃.degree d ≠ 3) := by
  dsimp only
  have hU : lowDegCounterexampleMolecule.layerAtoms 1 = {3, 4} := by
    rw [← lowDegCounterexample_connectingSet, lowDegCounterexample_isToyModelI.2.1]
  have h34 : lowDegCounterexampleMolecule.parentDigraph.Adj 3 4 := by
    rw [Molecule.parentDigraph_adj_iff]
    exact ⟨by rw [lowDeg_atoms]; decide, by rw [lowDeg_atoms]; decide, (0, 3),
      by rw [lowDeg_edges]; decide, by rw [lowDeg_edgeChild]; decide,
      by rw [lowDeg_edgeParent]; decide⟩
  have hno_child3 : ∀ x ∈ lowDegCounterexampleMolecule.layerAtoms 1,
      ¬ lowDegCounterexampleMolecule.parentDigraph.Adj x 3 := by
    rw [hU]
    intro x hx hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact lowDegCounterexampleMolecule.isAcyclic_parentDigraph 3 (.single hadj)
    · exact lowDegCounterexampleMolecule.isAcyclic_parentDigraph 3
        ((TransGen.single h34).tail hadj)
  have hlowU : ∀ u ∈ lowDegCounterexampleMolecule.layerAtoms 1,
      (∀ x ∈ lowDegCounterexampleMolecule.layerAtoms 1,
        ¬ lowDegCounterexampleMolecule.parentDigraph.Adj x u) ↔ u = 3 := by
    intro u hu
    rw [hU] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact ⟨fun _ ↦ rfl, fun _ ↦ hno_child3⟩
    · refine ⟨fun h ↦ False.elim (h 3 (by rw [hU]; decide) h34), fun h ↦ by cases h⟩
  have hdegD : ∀ d ∈ lowDegCounterexampleMolecule.layerAtoms 0,
      lowDegCounterexampleMolecule.degree d = 4 := fun d hd ↦
    lowDegCounterexampleMolecule.degree_eq_four_of_noFixed lowDegCounterexample_noFixed.1
      lowDegCounterexample_noFixed.2 (lowDegCounterexampleMolecule.layerAtoms_subset_atoms 0 hd)
  have hM₁_deg1 : (lowDegCounterexampleMolecule.cutAtoms {3}).degree 1 = 3 := by
    have h := lowDeg_deg_steps [{3}] 1 (by
      simp [Molecule.cutAtoms_atoms, lowDeg_atoms])
    simp only [residualMolecule_cons, residualMolecule_nil, Molecule.cutAtoms_atoms,
      lowDeg_atoms] at h
    exact h.trans (by decide)
  have hM₁_deg2 : (lowDegCounterexampleMolecule.cutAtoms {3}).degree 2 = 3 := by
    have h := lowDeg_deg_steps [{3}] 2 (by
      simp [Molecule.cutAtoms_atoms, lowDeg_atoms])
    simp only [residualMolecule_cons, residualMolecule_nil, Molecule.cutAtoms_atoms,
      lowDeg_atoms] at h
    exact h.trans (by decide)
  have hM₁_adj : (lowDegCounterexampleMolecule.cutAtoms {3}).bondGraph.Adj 1 2 := by
    refine ⟨(2, 1), ?_⟩
    rw [Molecule.bondGraph_isLink_iff]
    have h1_sdiff : (1 : ℕ) ∈ lowDegCounterexampleMolecule.atoms \ {3} := by
      rw [lowDeg_atoms]; decide
    have hinc : (2, 1) ∈ (lowDegCounterexampleMolecule.cutAtoms {3}).incidentEdges 1 := by
      rw [lowDegCounterexampleMolecule.cutAtoms_incidentEdges h1_sdiff,
        Molecule.mem_incidentEdges_iff, lowDeg_edges, lowDeg_edgeChild]
      exact ⟨by decide, Or.inl rfl⟩
    refine ⟨(Molecule.mem_incidentEdges_iff.mp hinc).1, Or.inl ⟨?_, ?_⟩⟩
    · rw [Molecule.cutAtoms_edgeChild_eq_some_iff, lowDeg_atoms, lowDeg_edgeChild]; decide
    · rw [Molecule.cutAtoms_edgeParent_eq_some_iff, lowDeg_atoms, lowDeg_edgeParent]; decide
  have hM₂_L0 :
      ((lowDegCounterexampleMolecule.cutAtoms {3}).cutAtoms {1, 2}).layerAtoms 0 = {0} := by
    ext a
    simp only [Molecule.mem_layerAtoms_iff, Molecule.cutAtoms_atoms, Molecule.cutAtoms_layer,
      lowDeg_atoms, lowDeg_layer]
    by_cases ha : a ∈ Finset.range 5
    · have hdec : ∀ a ∈ Finset.range 5,
          ((a ∈ (Finset.range 5 \ {3}) \ {1, 2}) ∧ lowDegLayer a = 0) ↔
            a ∈ ({0} : Finset ℕ) := by decide
      exact hdec a ha
    · constructor
      · rintro ⟨ha', _⟩
        exact False.elim (ha (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha').1).1)
      · intro ha0
        rw [Finset.mem_singleton] at ha0; subst ha0
        exact False.elim (ha (by decide))
  have hM₂_deg0 :
      ((lowDegCounterexampleMolecule.cutAtoms {3}).cutAtoms {1, 2}).degree 0 = 2 := by
    have h := lowDeg_deg_steps [{3}, {1, 2}] 0 (by
      simp [Molecule.cutAtoms_atoms, lowDeg_atoms])
    simp only [residualMolecule_cons, residualMolecule_nil, Molecule.cutAtoms_atoms,
      lowDeg_atoms] at h
    exact h.trans (by decide)
  have hM₂_not_proper :
      ¬ ((lowDegCounterexampleMolecule.cutAtoms {3}).cutAtoms {1, 2}).IsProper
        (((lowDegCounterexampleMolecule.cutAtoms {3}).cutAtoms {1, 2}).layerAtoms 0) := by
    rw [Molecule.isProper_def]
    rintro ⟨hdeg_ne, _⟩
    exact (hdeg_ne 0 (by rw [hM₂_L0]; simp)).2 hM₂_deg0
  have hM₂_no3 :
      ∀ d ∈ ((lowDegCounterexampleMolecule.cutAtoms {3}).cutAtoms {1, 2}).layerAtoms 0,
        ((lowDegCounterexampleMolecule.cutAtoms {3}).cutAtoms {1, 2}).degree d ≠ 3 := by
    rw [hM₂_L0]
    intro d hd
    rw [Finset.mem_singleton.mp hd, hM₂_deg0]
    decide
  have hM₃_atoms :
      (((lowDegCounterexampleMolecule.cutAtoms {3}).cutAtoms {1, 2}).cutAtoms {4}).atoms =
        {0} := by
    simp only [Molecule.cutAtoms_atoms, lowDeg_atoms]
    decide
  have hM₃_U :
      (((lowDegCounterexampleMolecule.cutAtoms {3}).cutAtoms {1, 2}).cutAtoms {4}).layerAtoms 1 =
        ∅ := by
    ext a
    rw [Molecule.mem_layerAtoms_iff, hM₃_atoms]
    simp only [Molecule.cutAtoms_layer, lowDeg_layer, Finset.mem_singleton, Finset.notMem_empty,
      iff_false]
    rintro ⟨rfl, h⟩
    exact absurd h (by decide)
  have hM₃_L0 :
      (((lowDegCounterexampleMolecule.cutAtoms {3}).cutAtoms {1, 2}).cutAtoms {4}).layerAtoms 0 =
        {0} := by
    ext a
    rw [Molecule.mem_layerAtoms_iff, hM₃_atoms]
    simp only [Molecule.cutAtoms_layer, lowDeg_layer, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by subst h; decide⟩⟩
  have hM₃_deg0 :
      (((lowDegCounterexampleMolecule.cutAtoms {3}).cutAtoms {1, 2}).cutAtoms {4}).degree 0 =
        2 := by
    have h := lowDeg_deg_steps [{3}, {1, 2}, {4}] 0 (by
      simp [Molecule.cutAtoms_atoms, lowDeg_atoms])
    simp only [residualMolecule_cons, residualMolecule_nil, Molecule.cutAtoms_atoms,
      lowDeg_atoms] at h
    exact h.trans (by decide)
  have hM₃_not_proper :
      ¬ (((lowDegCounterexampleMolecule.cutAtoms {3}).cutAtoms {1, 2}).cutAtoms {4}).IsProper
        ((((lowDegCounterexampleMolecule.cutAtoms {3}).cutAtoms {1, 2}).cutAtoms {4}).layerAtoms
          0) := by
    rw [Molecule.isProper_def]
    rintro ⟨hdeg_ne, _⟩
    exact (hdeg_ne 0 (by rw [hM₃_L0]; simp)).2 hM₃_deg0
  have hM₃_no3 :
      ∀ d ∈
        (((lowDegCounterexampleMolecule.cutAtoms {3}).cutAtoms {1, 2}).cutAtoms {4}).layerAtoms 0,
        (((lowDegCounterexampleMolecule.cutAtoms {3}).cutAtoms {1, 2}).cutAtoms {4}).degree d ≠
          3 := by
    rw [hM₃_L0]
    intro d hd
    rw [Finset.mem_singleton.mp hd, hM₃_deg0]
    decide
  exact ⟨hlowU, hdegD, hM₁_deg1, hM₁_deg2, hM₁_adj, hM₂_L0, hM₂_deg0, hM₂_not_proper, hM₂_no3,
    hM₃_U, hM₃_atoms, hM₃_not_proper, hM₃_no3⟩

end LowDegCounterexample

/-! ### 3. Toy Model I Step (2) `m`-Only Bond Retention (`main.tex` line 1834) -/

section Step2Counterexample

private def step2Chains : List ParticleChain :=
  [ ⟨[0, 2, 3, 4], 0, 1, false, false⟩,
    ⟨[0, 3], 0, 1, false, false⟩,
    ⟨[1, 4], 0, 1, false, false⟩,
    ⟨[1], 0, 0, false, false⟩,
    ⟨[2], 1, 1, false, false⟩ ]

private def step2Layer (a : ℕ) : ℕ := if a < 2 then 0 else 1

private lemma step2Chains_valid :
    isParticleChainListValid 5 0 1 step2Layer id step2Chains = true := by
  decide

/-- Connected 5-atom fixed-end-free `IsToyModelI 0 1` molecule (`M_D = {0, 1}`,
`M_U = {2, 3, 4}`) demonstrating that Toy model I Step (2) must retain maximal acyclic subsets from
all bonds removed by `{n, m}` rather than only bonds incident to `m`. -/
def step2CounterexampleMolecule : Molecule ℕ (ℕ × ℕ) :=
  buildMoleculeOfChains 5 0 1 step2Layer id step2Chains step2Chains_valid

private lemma step2_atoms : step2CounterexampleMolecule.atoms = Finset.range 5 := rfl
private lemma step2_edges :
    step2CounterexampleMolecule.edges = (chainEdgesList step2Chains).toFinset := rfl
private lemma step2_layer : step2CounterexampleMolecule.layer = step2Layer := rfl
private lemma step2_edgeChild :
    step2CounterexampleMolecule.edgeChild = chainChild step2Chains := rfl
private lemma step2_edgeParent :
    step2CounterexampleMolecule.edgeParent = chainParent step2Chains := rfl
private lemma step2_edgeFixed :
    step2CounterexampleMolecule.edgeFixed = chainFixed step2Chains := rfl

/-- `step2CounterexampleMolecule` has a connected bond graph. -/
theorem step2Counterexample_connected : step2CounterexampleMolecule.bondGraph.Connected := by
  refine bondGraph_connected_of_cert step2CounterexampleMolecule (root := 0)
    (step := fun a ↦ match a with
      | 0 => (0, (0, 0))
      | 2 => (0, (0, 1))
      | 3 => (0, (1, 1))
      | 4 => (3, (0, 3))
      | 1 => (4, (2, 1))
      | _ => (0, (0, 0)))
    (depth := fun a ↦ match a with | 0 => 0 | 2 => 1 | 3 => 1 | 4 => 2 | _ => 3) ?_
  decide

/-- `step2CounterexampleMolecule` has no top or bottom fixed ends. -/
theorem step2Counterexample_noFixed :
    step2CounterexampleMolecule.noTopFixedEnd ∧
    step2CounterexampleMolecule.noBottomFixedEnd := by
  rw [Molecule.noTop_and_noBottom_iff_all_not_fixed]
  intro e he
  rw [step2_edges, List.mem_toFinset] at he
  rw [step2_edgeFixed]
  have hdec : ∀ e ∈ chainEdgesList step2Chains, chainFixed step2Chains e = false := by decide
  exact hdec e he

/-- `step2CounterexampleMolecule` satisfies `IsToyModelI 0 1`. -/
theorem step2Counterexample_isToyModelI : step2CounterexampleMolecule.IsToyModelI 0 1 := by
  rw [Molecule.isToyModelI_def]
  refine ⟨⟨by decide, fun a ha ↦ ?_⟩, ?_, numTwoConnections_eq_zero_of_noFixed _ 0 1
    step2Counterexample_noFixed.1 step2Counterexample_noFixed.2⟩
  · rw [step2_atoms, Finset.mem_range] at ha
    rw [step2_layer, step2Layer]; split_ifs <;> omega
  · refine connectingSet_eq_of_filter step2CounterexampleMolecule 0 1
      (step2CounterexampleMolecule.layerAtoms 1) ?_
    ext a
    simp only [Finset.mem_filter, Molecule.mem_layerAtoms_iff, step2_atoms, step2_layer,
      step2_edges, List.mem_toFinset, step2_edgeChild, step2_edgeParent, and_assoc]
    by_cases ha : a ∈ Finset.range 5
    · have hdec : ∀ a ∈ Finset.range 5,
          (a ∈ Finset.range 5 ∧ step2Layer a = 1 ∧
            ∃ d ∈ Finset.range 5, step2Layer d = 0 ∧ ∃ e ∈ chainEdgesList step2Chains,
              (chainChild step2Chains e = some a ∧ chainParent step2Chains e = some d) ∨
              (chainChild step2Chains e = some d ∧ chainParent step2Chains e = some a)) ↔
            (a ∈ Finset.range 5 ∧ step2Layer a = 1) := by decide
      exact hdec a ha
    · simp [ha]

private lemma step2_bonds_eq :
    step2CounterexampleMolecule.bonds = {(0, 1), (0, 2), (0, 3), (1, 1), (2, 1)} := by
  ext e
  rw [Molecule.mem_bonds_iff, Molecule.isBond_def, step2_edges, List.mem_toFinset,
    step2_edgeChild, step2_edgeParent]
  constructor
  · rintro ⟨he, hc, hp⟩
    have hdec : ∀ x ∈ chainEdgesList step2Chains,
        (chainChild step2Chains x).isSome = true →
        (chainParent step2Chains x).isSome = true →
        x ∈ ({(0, 1), (0, 2), (0, 3), (1, 1), (2, 1)} : Finset (ℕ × ℕ)) := by decide
    exact hdec e he hc hp
  · intro he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> decide

private lemma step2_deg_steps (steps : List (Finset ℕ)) (a : ℕ)
    (ha : a ∈ (residualMolecule step2CounterexampleMolecule steps).atoms) :
    (residualMolecule step2CounterexampleMolecule steps).degree a =
      4 - ((chainEdgesList step2Chains).toFinset.filter (fun e ↦
        (chainChild step2Chains e = some a ∧
          ∃ b ∈ Finset.range 5 \ (residualMolecule step2CounterexampleMolecule steps).atoms,
            chainParent step2Chains e = some b) ∨
        (chainParent step2Chains e = some a ∧
          ∃ b ∈ Finset.range 5 \ (residualMolecule step2CounterexampleMolecule steps).atoms,
            chainChild step2Chains e = some b))).card := by
  have h := residualMolecule_degree_eq_four_sub step2CounterexampleMolecule
    step2Counterexample_noFixed.1 step2Counterexample_noFixed.2 steps ha
  rwa [step2_edges, step2_atoms, step2_edgeChild, step2_edgeParent] at h

/-- On `M = step2CounterexampleMolecule`:
1. `2` is the unique lowest atom in `M.layerAtoms 1`, and every atom in `M.layerAtoms 0` has
   degree `4`;
2. after cutting `{2}` (`M₁ = M.cutAtoms {2}`), `M₁.IsProper (M₁.layerAtoms 0)` holds, `n = 3` is
   the unique lowest atom in `M₁.layerAtoms 1` with `M₁.degree 3 = 3`, and `m = 0` is the unique
   degree-3 atom in `M₁.layerAtoms 0` adjacent to `3`;
3. for **every** subgraph `H ≤ M.bondGraph` whose edge set `E(H)` is drawn only from
   `M.removedBonds {2} ∪ M₁.removedBonds {0} ∪ (M₁.cutAtoms {3, 0}).bonds` (keeping at Step (2)
   only bonds linked to `m = 0`), `H` cannot reach `4` from `0` and therefore is not a spanning
   tree of `M.bondGraph`. -/
theorem step2Counterexample_m_only_disconnected :
    let M := step2CounterexampleMolecule
    let M₁ := M.cutAtoms {2}
    let M₂ := M₁.cutAtoms {3, 0}
    (∀ u ∈ M.layerAtoms 1, (∀ x ∈ M.layerAtoms 1, ¬ M.parentDigraph.Adj x u) ↔ u = 2) ∧
    (∀ d ∈ M.layerAtoms 0, M.degree d = 4) ∧
    M₁.IsProper (M₁.layerAtoms 0) ∧
    (∀ u ∈ M₁.layerAtoms 1, (∀ x ∈ M₁.layerAtoms 1, ¬ M₁.parentDigraph.Adj x u) ↔ u = 3) ∧
    M₁.degree 3 = 3 ∧ M₁.degree 0 = 3 ∧ M₁.bondGraph.Adj 3 0 ∧
    (∀ H : Graph ℕ (ℕ × ℕ), H ≤ M.bondGraph →
      E(H) ⊆ ((M.removedBonds {2} ∪ M₁.removedBonds {0} ∪ M₂.bonds : Finset (ℕ × ℕ)) :
        Set (ℕ × ℕ)) →
      ¬ H.Reachable 0 4 ∧ ¬ H.IsSpanningTree M.bondGraph) := by
  dsimp only
  have hU : step2CounterexampleMolecule.layerAtoms 1 = {2, 3, 4} := by
    ext a
    simp only [Molecule.mem_layerAtoms_iff, step2_atoms, step2_layer]
    by_cases ha : a ∈ Finset.range 5
    · have hdec : ∀ a ∈ Finset.range 5,
          (a ∈ Finset.range 5 ∧ step2Layer a = 1) ↔ a ∈ ({2, 3, 4} : Finset ℕ) := by decide
      exact hdec a ha
    · constructor
      · rintro ⟨ha', _⟩; exact False.elim (ha ha')
      · intro ha'; simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
        rw [Finset.mem_range] at ha; omega
  have h23 : step2CounterexampleMolecule.parentDigraph.Adj 2 3 :=
    ⟨by rw [step2_atoms]; decide, by rw [step2_atoms]; decide, (0, 2),
      by rw [step2_edges]; decide, by rw [step2_edgeChild]; decide,
      by rw [step2_edgeParent]; decide⟩
  have h34 : step2CounterexampleMolecule.parentDigraph.Adj 3 4 :=
    ⟨by rw [step2_atoms]; decide, by rw [step2_atoms]; decide, (0, 3),
      by rw [step2_edges]; decide, by rw [step2_edgeChild]; decide,
      by rw [step2_edgeParent]; decide⟩
  have hno_child2 : ∀ x ∈ step2CounterexampleMolecule.layerAtoms 1,
      ¬ step2CounterexampleMolecule.parentDigraph.Adj x 2 := by
    rw [hU]
    intro x hx hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact step2CounterexampleMolecule.isAcyclic_parentDigraph 2 (.single hadj)
    · exact step2CounterexampleMolecule.isAcyclic_parentDigraph 2
        ((TransGen.single h23).tail hadj)
    · exact step2CounterexampleMolecule.isAcyclic_parentDigraph 2
        (((TransGen.single h23).tail h34).tail hadj)
  have hlowU : ∀ u ∈ step2CounterexampleMolecule.layerAtoms 1,
      (∀ x ∈ step2CounterexampleMolecule.layerAtoms 1,
        ¬ step2CounterexampleMolecule.parentDigraph.Adj x u) ↔ u = 2 := by
    intro u hu
    rw [hU] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨fun _ ↦ rfl, fun _ ↦ hno_child2⟩
    · refine ⟨fun h ↦ False.elim (h 2 (by rw [hU]; decide) h23), fun h ↦ by cases h⟩
    · refine ⟨fun h ↦ False.elim (h 3 (by rw [hU]; decide) h34), fun h ↦ by cases h⟩
  have hdegD : ∀ d ∈ step2CounterexampleMolecule.layerAtoms 0,
      step2CounterexampleMolecule.degree d = 4 := fun d hd ↦
    step2CounterexampleMolecule.degree_eq_four_of_noFixed step2Counterexample_noFixed.1
      step2Counterexample_noFixed.2 (step2CounterexampleMolecule.layerAtoms_subset_atoms 0 hd)
  have hM₁_L0 : (step2CounterexampleMolecule.cutAtoms {2}).layerAtoms 0 = {0, 1} := by
    ext a
    simp only [Molecule.mem_layerAtoms_iff, Molecule.cutAtoms_atoms, Molecule.cutAtoms_layer,
      step2_atoms, step2_layer]
    by_cases ha : a ∈ Finset.range 5
    · have hdec : ∀ a ∈ Finset.range 5,
          (a ∈ Finset.range 5 \ {2} ∧ step2Layer a = 0) ↔ a ∈ ({0, 1} : Finset ℕ) := by decide
      exact hdec a ha
    · constructor
      · rintro ⟨ha', _⟩; exact False.elim (ha (Finset.mem_sdiff.mp ha').1)
      · intro ha'; simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
        rw [Finset.mem_range] at ha; omega
  have hM₁_L1 : (step2CounterexampleMolecule.cutAtoms {2}).layerAtoms 1 = {3, 4} := by
    ext a
    simp only [Molecule.mem_layerAtoms_iff, Molecule.cutAtoms_atoms, Molecule.cutAtoms_layer,
      step2_atoms, step2_layer]
    by_cases ha : a ∈ Finset.range 5
    · have hdec : ∀ a ∈ Finset.range 5,
          (a ∈ Finset.range 5 \ {2} ∧ step2Layer a = 1) ↔ a ∈ ({3, 4} : Finset ℕ) := by decide
      exact hdec a ha
    · constructor
      · rintro ⟨ha', _⟩; exact False.elim (ha (Finset.mem_sdiff.mp ha').1)
      · intro ha'; simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
        rw [Finset.mem_range] at ha; omega
  have hM₁_deg0 : (step2CounterexampleMolecule.cutAtoms {2}).degree 0 = 3 := by
    have h := step2_deg_steps [{2}] 0 (by
      simp [Molecule.cutAtoms_atoms, step2_atoms])
    simp only [residualMolecule_cons, residualMolecule_nil, Molecule.cutAtoms_atoms,
      step2_atoms] at h
    exact h.trans (by decide)
  have hM₁_deg1 : (step2CounterexampleMolecule.cutAtoms {2}).degree 1 = 4 := by
    have h := step2_deg_steps [{2}] 1 (by
      simp [Molecule.cutAtoms_atoms, step2_atoms])
    simp only [residualMolecule_cons, residualMolecule_nil, Molecule.cutAtoms_atoms,
      step2_atoms] at h
    exact h.trans (by decide)
  have hM₁_deg3 : (step2CounterexampleMolecule.cutAtoms {2}).degree 3 = 3 := by
    have h := step2_deg_steps [{2}] 3 (by
      simp [Molecule.cutAtoms_atoms, step2_atoms])
    simp only [residualMolecule_cons, residualMolecule_nil, Molecule.cutAtoms_atoms,
      step2_atoms] at h
    exact h.trans (by decide)
  have hM₁_proper :
      (step2CounterexampleMolecule.cutAtoms {2}).IsProper
        ((step2CounterexampleMolecule.cutAtoms {2}).layerAtoms 0) := by
    rw [Molecule.isProper_def, hM₁_L0]
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · rw [hM₁_deg0]; decide
      · rw [hM₁_deg1]; decide
    · intro a ha b hb hadj hda hdb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · obtain ⟨e, hl⟩ := hadj.mono (cutAtoms_bondGraph_le step2CounterexampleMolecule {2})
        rw [Molecule.bondGraph_isLink_iff, step2_edges, List.mem_toFinset, step2_edgeChild,
          step2_edgeParent] at hl
        have hdec : ∀ e ∈ chainEdgesList step2Chains,
            ¬ ((chainChild step2Chains e = some 0 ∧ chainParent step2Chains e = some 0) ∨
               (chainChild step2Chains e = some 0 ∧ chainParent step2Chains e = some 0)) := by
          decide
        exact hdec e hl.1 hl.2
      · rw [hM₁_deg1] at hdb; cases hdb
      · rw [hM₁_deg1] at hda; cases hda
      · rw [hM₁_deg1] at hda; cases hda
    · intro c hc _ a ha b hb hne _ _ hda hdb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact hne rfl
      · rw [hM₁_deg1] at hdb; cases hdb
      · rw [hM₁_deg1] at hda; cases hda
      · exact hne rfl
  have hM₁_34 : (step2CounterexampleMolecule.cutAtoms {2}).parentDigraph.Adj 3 4 := by
    rw [Molecule.parentDigraph_adj_iff]
    have h3_sdiff : (3 : ℕ) ∈ step2CounterexampleMolecule.atoms \ {2} := by
      rw [step2_atoms]; decide
    have hinc : (0, 3) ∈ (step2CounterexampleMolecule.cutAtoms {2}).incidentEdges 3 := by
      rw [step2CounterexampleMolecule.cutAtoms_incidentEdges h3_sdiff,
        Molecule.mem_incidentEdges_iff, step2_edges, step2_edgeChild]
      exact ⟨by decide, Or.inl rfl⟩
    refine ⟨by rw [Molecule.cutAtoms_atoms, step2_atoms]; decide,
      by rw [Molecule.cutAtoms_atoms, step2_atoms]; decide,
      (0, 3), (Molecule.mem_incidentEdges_iff.mp hinc).1, ?_, ?_⟩
    · rw [Molecule.cutAtoms_edgeChild_eq_some_iff, step2_atoms, step2_edgeChild]; decide
    · rw [Molecule.cutAtoms_edgeParent_eq_some_iff, step2_atoms, step2_edgeParent]; decide
  have hM₁_lowU :
      ∀ u ∈ (step2CounterexampleMolecule.cutAtoms {2}).layerAtoms 1,
        (∀ x ∈ (step2CounterexampleMolecule.cutAtoms {2}).layerAtoms 1,
          ¬ (step2CounterexampleMolecule.cutAtoms {2}).parentDigraph.Adj x u) ↔ u = 3 := by
    have hno3 : ∀ x ∈ (step2CounterexampleMolecule.cutAtoms {2}).layerAtoms 1,
        ¬ (step2CounterexampleMolecule.cutAtoms {2}).parentDigraph.Adj x 3 := by
      rw [hM₁_L1]
      intro x hx hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (step2CounterexampleMolecule.cutAtoms {2}).isAcyclic_parentDigraph 3 (.single hadj)
      · exact (step2CounterexampleMolecule.cutAtoms {2}).isAcyclic_parentDigraph 3
          ((TransGen.single hM₁_34).tail hadj)
    intro u hu
    rw [hM₁_L1] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact ⟨fun _ ↦ rfl, fun _ ↦ hno3⟩
    · refine ⟨fun h ↦ False.elim (h 3 (by rw [hM₁_L1]; decide) hM₁_34), fun h ↦ by cases h⟩
  have hM₁_adj30 : (step2CounterexampleMolecule.cutAtoms {2}).bondGraph.Adj 3 0 := by
    refine ⟨(1, 1), ?_⟩
    rw [Molecule.bondGraph_isLink_iff]
    have h0_sdiff : (0 : ℕ) ∈ step2CounterexampleMolecule.atoms \ {2} := by
      rw [step2_atoms]; decide
    have hinc : (1, 1) ∈ (step2CounterexampleMolecule.cutAtoms {2}).incidentEdges 0 := by
      rw [step2CounterexampleMolecule.cutAtoms_incidentEdges h0_sdiff,
        Molecule.mem_incidentEdges_iff, step2_edges, step2_edgeChild]
      exact ⟨by decide, Or.inl rfl⟩
    refine ⟨(Molecule.mem_incidentEdges_iff.mp hinc).1, Or.inr ⟨?_, ?_⟩⟩
    · rw [Molecule.cutAtoms_edgeChild_eq_some_iff, step2_atoms, step2_edgeChild]; decide
    · rw [Molecule.cutAtoms_edgeParent_eq_some_iff, step2_atoms, step2_edgeParent]; decide
  refine ⟨hlowU, hdegD, hM₁_proper, hM₁_lowU, hM₁_deg3, hM₁_deg0, hM₁_adj30, ?_⟩
  intro H hHle hEH
  have h03_notin : (0, 3) ∉ E(H) := by
    intro h03
    have hmem := Finset.mem_coe.mp (hEH h03)
    simp only [Finset.mem_union] at hmem
    rcases hmem with (hrem2 | hrem0) | hbonds2
    · rw [Molecule.mem_removedBonds_iff, step2_edgeChild, step2_edgeParent] at hrem2
      rcases hrem2.2 with ⟨a, ha, hc⟩ | ⟨a, ha, hp⟩
      · rw [Finset.mem_singleton.mp ha] at hc; exact absurd hc (by decide)
      · rw [Finset.mem_singleton.mp ha] at hp; exact absurd hp (by decide)
    · rw [Molecule.mem_removedBonds_iff] at hrem0
      rcases hrem0.2 with ⟨a, ha, hc⟩ | ⟨a, ha, hp⟩
      · rw [Finset.mem_singleton.mp ha, Molecule.cutAtoms_edgeChild_eq_some_iff,
          step2_edgeChild] at hc
        exact absurd hc.1 (by decide)
      · rw [Finset.mem_singleton.mp ha, Molecule.cutAtoms_edgeParent_eq_some_iff,
          step2_edgeParent] at hp
        exact absurd hp.1 (by decide)
    · rw [(step2CounterexampleMolecule.cutAtoms {2}).cutAtoms_bonds {3, 0}, Finset.mem_sdiff,
        Molecule.mem_removedBonds_iff] at hbonds2
      refine hbonds2.2 ⟨Molecule.mem_bonds_iff.mp hbonds2.1, Or.inl ⟨3, by decide, ?_⟩⟩
      rw [Molecule.cutAtoms_edgeChild_eq_some_iff, step2_atoms, step2_edgeChild]; decide
  have hnot_reach : ¬ H.Reachable 0 4 := by
    intro hreach
    obtain ⟨w, _⟩ := hreach.exists_isPath
    have hcut : ∀ {x y : ℕ}, H.Walk x y → x ∈ ({0, 2, 3} : Finset ℕ) →
        y ∈ ({0, 2, 3} : Finset ℕ) := by
      intro x y p hx
      induction p with
      | nil => exact hx
      | @cons u v z e hl q ih =>
        have heH : e ∈ E(H) := Graph.IsLink.edge_mem hl
        have hlM : step2CounterexampleMolecule.bondGraph.IsLink e u v :=
          Graph.IsLink.mono hHle hl
        have heB : e ∈ step2CounterexampleMolecule.bonds := by
          have hE := hlM.edge_mem
          rwa [Molecule.edgeSet_bondGraph, Finset.mem_coe] at hE
        rw [step2_bonds_eq] at heB
        have he_ne03 : e ≠ (0, 3) := fun hEq ↦ h03_notin (hEq ▸ heH)
        have hv5 : v < 5 := by
          have hvM : v ∈ V(step2CounterexampleMolecule.bondGraph) := hlM.right_mem
          rwa [Molecule.vertexSet_bondGraph, step2_atoms, Finset.mem_coe,
            Finset.mem_range] at hvM
        rw [Molecule.bondGraph_isLink_iff, step2_edgeChild, step2_edgeParent] at hlM
        have hv : v ∈ ({0, 2, 3} : Finset ℕ) := by
          have hdec : ∀ e ∈ ({(0, 1), (0, 2), (0, 3), (1, 1), (2, 1)} : Finset (ℕ × ℕ)),
              e ≠ (0, 3) → ∀ u ∈ ({0, 2, 3} : Finset ℕ), ∀ v < 5,
              ((chainChild step2Chains e = some u ∧ chainParent step2Chains e = some v) ∨
               (chainChild step2Chains e = some v ∧ chainParent step2Chains e = some u)) →
              v ∈ ({0, 2, 3} : Finset ℕ) := by decide
          exact hdec e heB he_ne03 u hx v hv5 hlM.2
        exact ih hv
    have h4in : (4 : ℕ) ∈ ({0, 2, 3} : Finset ℕ) := hcut w (by decide)
    exact (by decide : (4 : ℕ) ∉ ({0, 2, 3} : Finset ℕ)) h4in
  refine ⟨hnot_reach, fun hTree ↦ ?_⟩
  have hconnH : H.Connected := hTree.isTree.connected
  have h0V : (0 : ℕ) ∈ V(H) := by
    rw [hTree.isSpanningSubgraph.vertexSet_eq, Molecule.vertexSet_bondGraph, step2_atoms]
    decide
  have h4V : (4 : ℕ) ∈ V(H) := by
    rw [hTree.isSpanningSubgraph.vertexSet_eq, Molecule.vertexSet_bondGraph, step2_atoms]
    decide
  exact hnot_reach ((Graph.connected_iff_forall_reachable.mp hconnH).2 h0V h4V)

end Step2Counterexample

/-! ### 4. `#2-conn` vs Cross-Layer Bond Count (`main.tex` lines 1670–1671, 1747, 5923–6177) -/

section ToyModelIIITwoConnCounterexample

/-- On the connected fixed-end-free 10-atom molecule `typeIMolecule` (identical to the two-layer
molecule in `Figure 3`, `main.tex` lines 1674–1748), `numTwoConnections 0 1 = 0` under the
degree-2-to-degree-2 definition (`main.tex` lines 1670–1671), whereas `crossLayerBonds 0 1` has
cardinality `5` (matching `Figure 3`'s caption `#2-conn = 5`, `main.tex` line 1747). -/
theorem typeIMolecule_numTwoConnections_vs_crossLayerBonds :
    typeIMolecule.bondGraph.Connected ∧
    typeIMolecule.noTopFixedEnd ∧
    typeIMolecule.noBottomFixedEnd ∧
    typeIMolecule.numTwoConnections 0 1 = 0 ∧
    (typeIMolecule.crossLayerBonds 0 1).card = 5 := by
  refine ⟨typeIMolecule_connected, typeIMolecule_noFixed.1, typeIMolecule_noFixed.2,
    typeIMolecule_isToyModelI.2.2, ?_⟩
  rw [typeIMolecule_crossLayerBonds]
  decide

/-- On the connected fixed-end-free 14-atom Initial Type III molecule `typeIIIMolecule`
(`main.tex` lines 6068–6177), `noTopFixedEnd` forces `numTwoConnections 0 1 = 0`
(`numTwoConnections_eq_zero_of_noTopFixedEnd`), so `¬ typeIIIMolecule.IsToyModelIIILiteral 0 1`
(`|X| = 4`, `#2-conn = 0`), while `(crossLayerBonds 0 1).card = 6 > 4 = |X|`
(`typeIIIMolecule.IsToyModelIIIRegime 0 1`). -/
theorem typeIIIMolecule_not_isToyModelIIILiteral :
    typeIIIMolecule.bondGraph.Connected ∧
    typeIIIMolecule.noTopFixedEnd ∧
    typeIIIMolecule.noBottomFixedEnd ∧
    typeIIIMolecule.numTwoConnections 0 1 = 0 ∧
    (typeIIIMolecule.connectingSet 0 1).card = 4 ∧
    (typeIIIMolecule.crossLayerBonds 0 1).card = 6 ∧
    typeIIIMolecule.IsToyModelIIIRegime 0 1 ∧
    ¬ typeIIIMolecule.IsToyModelIIILiteral 0 1 := by
  have h0 : typeIIIMolecule.numTwoConnections 0 1 = 0 :=
    numTwoConnections_eq_zero_of_noTopFixedEnd typeIIIMolecule_isToyModelIII.1
      typeIIIMolecule_noFixed.1
  have hcX : (typeIIIMolecule.connectingSet 0 1).card = 4 := by
    rw [typeIIIMolecule_connectingSet]; decide
  have hcB : (typeIIIMolecule.crossLayerBonds 0 1).card = 6 := by
    rw [typeIIIMolecule_crossLayerBonds]; decide
  refine ⟨typeIIIMolecule_connected, typeIIIMolecule_noFixed.1, typeIIIMolecule_noFixed.2,
    h0, hcX, hcB, typeIIIMolecule_isToyModelIII, ?_⟩
  rw [Molecule.isToyModelIIILiteral_def, h0, hcX]
  rintro ⟨_, hlt⟩
  omega

end ToyModelIIITwoConnCounterexample

end Papers.arxiv_2609_38061
