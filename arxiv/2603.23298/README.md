# Kruskal-Style Algorithm for Cubic Schrödinger Equation Molecule Reduction (`arXiv:2603.23298`)

Lean 4 formalization of Yvain Bruned and Valentin Clarisse, *Kruskal-style algorithm for cubic Schrödinger equation molecule reduction* (`arXiv:2603.23298v2`).

## Source & Attribution

- **Title**: *Kruskal-style algorithm for cubic Schrödinger equation molecule reduction*
- **Author(s)**: Yvain Bruned, Valentin Clarisse
- **Copyright**: Copyright © 2026 Yvain Bruned, Valentin Clarisse (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.23298 (`arXiv:2603.23298v2`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, propositions, theorems, and explicit examples in `Papers/arxiv_2603_23298/` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Formalized results**: Every combinatorial and graph-theoretic definition, proposition (including Proposition 2.4), main theorem (Proposition 1.3 and Theorem 1.2), Table 1 step-exponent invariant, couple-to-molecule construction, Fubini oscillatory-integral factorization, and explicit example (Figure 3, the 6-atom couple/molecule example, the 5-vertex Prim/Kruskal benchmark, and the 24-atom, 47-bond reduction trace in Section 3.3) in `Algorithme_kruskal_NLS.tex` is formalized and proved unconditionally under standard Lean axioms.
- **External background theorems**: The two analytical theorems from Deng and Hani (2023) recalled as background context in the introduction and Section 3 (Theorem 1.1 on the wave kinetic limit of the cubic nonlinear Schrödinger equation and Theorem 3.1, the Rigidity Theorem on admissible decoration counting bounds) are external background results not proved in the source paper and are neither axiomatized nor proved here.

## Module Structure

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Equation (1.1)) & Section 2–3 Definitions | `Papers.arxiv_2603_23298.Defs` | `WaveKinetic.torusDualLattice`, `WaveKinetic.twistedNormSq`, `WaveKinetic.resonantManifold`, `WaveKinetic.collisionIntegrand`, `TernaryTree`, `SignedTernaryTree`, `TreeCouple`, `TreeCouple.IsRegular`, `TreeCouple.IsIrregular`, `Molecule`, `TreeCouple.molecule`, `AdmissibleBounds`, `Molecule.admissibleDecorations`, `StepKind`, `ReductionStep`, `ReductionTrace` |
| Section 2 (Definitions of trees, couples, decorations, molecules, and base molecules; Proposition 2.4) | `Papers.arxiv_2603_23298.TreesAndMolecules` | `trivialCouple_isRegular`, `TreeCouple.IsMiniOneInsert.card_nodes`, `TreeCouple.IsMiniThreeInsert.card_nodes`, `exampleFig3Couple_isRegular`, `WaveKinetic.treeOscIntegral_leaf`, `WaveKinetic.coupleOscIntegral_eq_mul_treeOscIntegral`, `Molecule.edgeMultiplicity_le_three`, `Molecule.ncard_edgeSet_le_two_mul_sub_one`, `Molecule.IsBase.connected`, `Molecule.IsBase.degree_dichotomy`, `TreeCouple.isBase_molecule`, `TreeCouple.inducedBondDecoration_mem_admissibleDecorations`, `exampleSixAtomMolecule_isBase` |
| Section 3.1 (Proposition 1.3 and Table 1) | `Papers.arxiv_2603_23298.AcyclicSteps` | `StepKind.isNormal_or_isGood`, `StepKind.isGoodStepDelta_of_G`, `acyclic_steps`, `acyclic_steps_componentCount`, `acyclic_step_br_forces_bridge`, `acyclic_step_threeSThreeThreeG_synthetic_redundant`, `acyclic_step_threeDThreeThreeG_synthetic_redundant`, `acyclic_step_scanSafeEdges` |
| Section 3.2 (Theorem 1.2) & Section 1 Figures 1–2 | `Papers.arxiv_2603_23298.KruskalAlgorithm` | `StepKind.priorityRank`, `IsDengHaniAlgorithmTrace`, `AugmentedReductionTrace`, `exists_augmentedReductionTrace`, `dengHani_builds_spanningTree_kruskal`, `kruskal_spanningTree_of_irregular_couple`, `fiveVertexBenchmarkGraph_kruskal_mst` |
| Section 3.3 (Example of spanning tree) | `Papers.arxiv_2603_23298.ExampleSpanningTree` | `example24Molecule`, `example24Molecule_isBase`, `example24Molecule_connected`, `example24_reductionTrace`, `example24_intermediate_disconnected`, `example24_final_isSpanningTree` |
| Root umbrella module | `Papers.arxiv_2603_23298` | Re-exports all five modules above |
