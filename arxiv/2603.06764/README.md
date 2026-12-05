# Efficient Classical Simulation of Low-Rank-Width Quantum Circuits Using ZX-Calculus

Complete, `sorry`-free Lean 4 formalization of Fedor Kuyanov and Aleks Kissinger,
*Efficient Classical Simulation of Low-Rank-Width Quantum Circuits Using ZX-Calculus*
(`arXiv:2603.06764`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

All compiled mathematical definitions, equations, lemmas, propositions, corollaries, and
algorithms from Sections 2–4 and Appendix A of `main.tex` are
formalized inside `namespace Papers.arxiv_2603_06764` and exported via
`Papers/arxiv_2603_06764.lean`. Section 5 (`bench-section`, `main.tex:347-415`) reports
empirical PyZX vs. Quimb numerical benchmarks and contains no formal mathematical theorems.

## Source & Attribution

- **Title**: *Efficient Classical Simulation of Low-Rank-Width Quantum Circuits Using ZX-Calculus*
- **Author(s)**: Fedor Kuyanov, Aleks Kissinger
- **Copyright**: Copyright © 2026 Fedor Kuyanov, Aleks Kissinger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.06764 (`arXiv:2603.06764`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

This formalization builds directly on canonical upstream libraries without duplicating them:

- **Mathlib**: `SimpleGraph`, `Matrix`, `Matrix.rank`, `ZMod 2`, `Complex.exp`, `Finset`,
  `Fintype`, `Module.finrank`, `Sym2`.
- **TauCeti**: `TauCeti.rowReduceMatrix` and `TauCeti.rowReduceMatrix_pivotColumn` for exact
  reduced row echelon form over `ZMod 2` in computable cut-rank evaluation, pivot-column selection,
  and rank-`r` projector splitting.
- **Cslib**: `Cslib.Quantum.Gate` (`Gate.hadamard`, `Gate.pauliZ`, `Gate.phaseT`, `Gate.not`,
  `Gate.cnot`, `Gate.controlled`), `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Circuit`
  (`Circuit.matrix`, `Circuit.run`), and `Cslib.Algorithms.Lean.DFS.topologicalSort` for
  computable `rw-flow` topological ordering.
- **CslibFrontier**: `Cslib.Circuits.Frontier.Carving.SubcubicLeafTree` and
  `Cslib.Circuits.Frontier.Carving.BinTree` (`BinTree.leafSet`, `BinTree.IsPartition`).
- **PaperLib**: `PaperLib.Combinatorics.StructuralDecomposition.CutRank` (`SimpleGraph.cutRank`,
  `SimpleGraph.cutMatrix`, `SimpleGraph.cutRank_compl_set`, `SimpleGraph.cutRank_le_ncard`,
  `SimpleGraph.cutRank_union_add_inter_le`, `SimpleGraph.Embedding.cutRank_preimage_le`) and
  `PaperLib.Combinatorics.StructuralDecomposition.RankLayout` (`SimpleGraph.treeEdgeSide`,
  `SimpleGraph.IsRankLayout`, `SimpleGraph.rankwidth`).

## Module Structure

- `Papers/arxiv_2603_06764.lean`: root export module importing all 11 submodules.
- `Papers/arxiv_2603_06764/ZXCalculus.lean`: Z- and X-spiders, Euler Hadamard decomposition
  (`eq:had-gate`), parity maps, graph-like ZX-diagrams, Clifford/Pauli phases, and cut functionals.
- `Papers/arxiv_2603_06764/ZXRewrites.lean`: exact scalar-preserving local complementation,
  pivoting, isolated-vertex deletion, and phase unfusing.
- `Papers/arxiv_2603_06764/RankDecomposition.lean`: branch-decompositions, rank-decompositions,
  cut-ranks, `flops(T)`, rooted binary trees, linear decompositions, and width/rank-width bounds.
- `Papers/arxiv_2603_06764/GFlow.lean`: open graphs, extended gflow, computable `rw-flow`
  topological ordering, and Lemma `gflow-rw-lemma` (`linearWidth ≤ |O|`).
- `Papers/arxiv_2603_06764/Heuristics.lean`: computable cut-rank (`compCutRank_eq_cutRank`) and
  Algorithms 2–3 (`rw-greedy-linear` and `rw-greedy-b2t`) with `≤ 2 * n^5` operation bounds.
- `Papers/arxiv_2603_06764/Convolution.lean`: fast Walsh–Hadamard transform (FWHT), rank-`r`
  projector splitting (`A = U V A`, `V U = I_r`), and the three tripartite convolution routines
  (`convVW`, `convUV`, `convUW`, `convOptimal`).
- `Papers/arxiv_2603_06764/Contraction.lean`: recursive bottom-up tensor contraction
  (`contractSubtree`, `contractTree`, `contractDiagram`), Proposition `sim-proposition`,
  Corollary `general-decomp-corollary`, and Corollary `linear-decomp-corollary`.
- `Papers/arxiv_2603_06764/CircuitGates.lean`: Clifford + arbitrary `Z`-phase circuit gate set
  wired directly to `Cslib.Quantum.Circuit` and `{H, CZ, R_Z(θ)}` expansion.
- `Papers/arxiv_2603_06764/CircuitCompilation.lean`: open graph-like ZX compilation preserving
  `ExtendedGFlow`, exact unitary semantics, and computational-basis-state plugging.
- `Papers/arxiv_2603_06764/ZXReduction.lean`: closed ZX-diagram reduction to gadget-reduced form
  (`exists_gadgetReduced`) and phase-gadget unit rank-decomposition
  (`IsGadgetReduced.exists_phaseGadget_binTree`).
- `Papers/arxiv_2603_06764/CircuitSimulation.lean`: Algorithm 1 (`sim-algorithm`), Corollary
  `naive-sim-corollary`, Corollary `t-count-corollary`, Clifford exact simulation, and joint
  non-degenerate non-vacuity witnesses.

## Correspondence with Source Paper

Every declaration below lives in `namespace Papers.arxiv_2603_06764` unless noted as an
imported upstream carrier.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Definition: Z- and X-spiders (`main.tex:73-78`) | `zSpider`, `xSpider`, `xSpider_eq_hadamardTensor_mul_zSpider` | `ZXCalculus.lean` |
| Equation `eq:had-gate` (`main.tex:83-86`) | `hadamard_eq_euler_spiders` | `ZXCalculus.lean` |
| Graph-like ZX-diagrams & rewrites (`main.tex:90-98`) | `GraphLikeZX`, `GraphLikeZX.evalUnnorm`, `GraphLikeZX.evalClosed`, `GraphLikeZX.evalUnnorm_localComplement`, `GraphLikeZX.evalUnnorm_pivot`, `GraphLikeZX.evalUnnorm_deleteIsolated`, `GraphLikeZX.evalUnnorm_unfusePhase` | `ZXCalculus.lean`, `ZXRewrites.lean` |
| Parity maps & composition (`main.tex:99-115`) | `parityMap`, `parityMap_comp`, `bipartiteParityDiagram_eq_parityMap` | `ZXCalculus.lean` |
| Definition `ext-gflow-definition` (`main.tex:124-135`) | `OpenGraph`, `PauliPlane`, `oddNeighborhood`, `ExtendedGFlow` | `GFlow.lean` |
| Definition: Branch-decomposition (`main.tex:142-144`) | `BranchDecomposition` (extending `Cslib.Circuits.Frontier.Carving.SubcubicLeafTree`) | `RankDecomposition.lean` |
| Definition: Cut-rank (`main.tex:146-148`) | Upstream `SimpleGraph.cutRank` (`PaperLib`), computable `compCutRank_eq_cutRank` | `Heuristics.lean` |
| Definition: Rank-decomposition & width (`main.tex:152-154`) | `RankDecomposition`, `RankDecomposition.edgeCutRank`, `RankDecomposition.width` | `RankDecomposition.lean` |
| Definition: Rank-width (`main.tex:156-158`) | Upstream `SimpleGraph.rankwidth` (`PaperLib`), `RankDecomposition.rankwidth_le_width`, `rankwidth_le_linearWidth` | `RankDecomposition.lean` |
| Definition: Linear rank-decomposition (`main.tex:169-171`) | `RankDecomposition.IsLinear`, `linearWidth`, `exists_linear_rankDecomposition_of_perm` | `RankDecomposition.lean` |
| Lemma `gflow-rw-lemma` & `rw-flow` (`main.tex:185-188`, `446-492`) | `rwFlowOrder`, `isLinearExtension_rwFlowOrder`, `gflow_rw_lemma`, `exists_linear_rankDecomposition_of_gflow`, `rankwidth_le_card_outputs_of_gflow` | `GFlow.lean` |
| Algorithm 2 `naive-rw-greedy-linear-algorithm` (`main.tex:190-197`, `499-516`) | `rwGreedyLinear`, `rwGreedyLinearOps_le`, `exists_linear_rankDecomposition_rwGreedyLinear` | `Heuristics.lean` |
| Algorithm 3 `naive-rw-greedy-b2t-algorithm` (`main.tex:199-202`, `527-549`) | `rwGreedyB2t`, `rwGreedyB2t_isPartition`, `rwGreedyB2tOps_le`, `exists_subcubicLeafTree_rwGreedyB2t` | `Heuristics.lean` |
| Algorithm 1 `sim-algorithm` (`main.tex:211-222`) | `simulateCircuitWithDecomp`, `sim_algorithm_correct` | `CircuitSimulation.lean` |
| Proposition `sim-proposition` & Eq. `conv-equation` (`main.tex:226-309`) | `RankDecomposition.flops`, `fwht`, `rankProjectorSplit`, `convOptimal`, `convOptimal_fst_eq`, `convOptimal_ops_le`, `contractDiagram`, `sim_proposition` | `RankDecomposition.lean`, `Convolution.lean`, `Contraction.lean` |
| Corollary `general-decomp-corollary` (`main.tex:311-318`) | `RankDecomposition.flops_le_general`, `general_decomp_corollary` | `RankDecomposition.lean`, `Contraction.lean` |
| Corollary `linear-decomp-corollary` (`main.tex:320-327`) | `RankDecomposition.IsLinear.flops_le_linear`, `linear_decomp_corollary` | `RankDecomposition.lean`, `Contraction.lean` |
| Corollary `naive-sim-corollary` (`main.tex:329-336`) | `compileCircuit`, `compileCircuit_evalMatrix`, `simulateCircuitNaive`, `naive_sim_corollary` | `CircuitCompilation.lean`, `CircuitSimulation.lean` |
| Corollary `t-count-corollary` (`main.tex:338-347`) | `exists_gadgetReduced`, `IsGadgetReduced.exists_phaseGadget_binTree`, `simulateCircuitByTCount`, `t_count_corollary`, `clifford_sim_exact` | `ZXReduction.lean`, `CircuitSimulation.lean` |
| Joint non-degenerate witnesses | `witness_clifford_t_circuit`, `witness_nontrivial_gflow`, `witness_nontrivial_contraction` | `CircuitSimulation.lean` |
