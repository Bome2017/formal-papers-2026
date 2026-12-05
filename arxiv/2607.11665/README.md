# Formalization of `arXiv:2607.11665`

Lean 4 (`v4.36.0`) formalization of *The Time-Space Complexity of Checking Multiple Assertions in Quantum Programs* by Shengyuan Yang and Charles Yuan (`arXiv:2607.11665`), proved unconditionally on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero `admit`, and zero `native_decide`.

## Source & Attribution

- **Title**: *The Time-Space Complexity of Checking Multiple Assertions in Quantum Programs*
- **Author(s)**: Shengyuan Yang, Charles Yuan
- **Copyright**: Copyright © 2026 Shengyuan Yang, Charles Yuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.11665 (`arXiv:2607.11665`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Structure

This formalization covers every compiled definition, lemma, theorem, corollary, strategy, and example in `main.tex`, together with all nine tight single-round, disjoint multi-round, and general multi-round space-complexity characterizations summarized in Table 1 (`tab:complexity`, `main.tex:223-255`). Note that the staged `main.tex` contains the complete text of Sections 1–2, 4, and 7 and Appendices A–E, while Sections 3, 5, 6, and 8 appear as brief section introductions referencing definitions and complexity bounds from Table 1 and Appendices A–E; all foundational definitions (`QuantumProgram`, `Instrumentation`, `Strategy`, checker unitaries, deterministic/gapped promises, and the three tasks) and all nine Table 1 bounds are formalized faithfully on canonical `Mathlib`, `TauCeti`, and `CslibFrontier` carriers (`EuclideanSpace ℂ`, `Matrix.toEuclideanCLM`, `Matrix.unitaryGroup`, `Matrix.Norms.L2Operator`, `Matrix.l2OpNormedAlgebraReal`, `Cslib.Quantum.{ket, measureProb, prodState, pureState, partialTraceRight, pauliX, pauliZ, Gate.hadamardMatrix}`, `Cslib.Metric.card_le_of_separated_closedBall`, and `Chebyshev.pi_ge_of_four_le`).

### Modules

- [`Papers/arxiv_2607_11665.lean`](Papers/arxiv_2607_11665/): Root export module importing all submodules below.
- [`Papers/arxiv_2607_11665/Defs.lean`](Papers/arxiv_2607_11665/Defs.lean): Core mathematical model — orthogonal projectors (`IsProjector`), permutation and bit-flip unitaries, checker unitaries (`singleAncillaChecker`, `checkerUnitary`), quantum programs with `n` assertions on `q` qubits (`QuantumProgram`, `bareStep`, `bareStateBefore`, `bareFinalState`, `failProb`), promises (`HasDeterministicFailurePattern`, `HasGapPromise`), tasks (`taskList`, `taskExist`, `taskFirst`), terminal-measurement instrumentations and multi-round strategies (`BlockOp`, `Instrumentation`, `execFinalState`, `Readout`, `readoutProb`, `Strategy`, `Strategy.SolvesTask`), and unitary transition systems (`UnitaryTransitionSystem`, `segmentUnitary`, `inputOperator`, `finalState`, `prefixZeroState`, `MultiRoundUTS`, `MultiRoundUTS.SolvesTask`).
- [`Papers/arxiv_2607_11665/SharedTransfer.lean`](Papers/arxiv_2607_11665/SharedTransfer.lean): Appendix A checker-unitary instantiations (Proq post-measurement blocks, statistical classical/superposition/entanglement projectors, logical-OR and NDD circuits) and Section 4 shared transfer lemmas (`induced_ancilla_evolution`, `witnessProgram`, `strategy_to_uts_reduction`, `answer_separation`).
- [`Papers/arxiv_2607_11665/ListAll.lean`](Papers/arxiv_2607_11665/ListAll.lean): Section 7 `ListAll` lower bound (`S * T ≥ n`), Strategy `str:multi-round-listAll` (`partitionedFullReporting`, `S = ⌈n / T⌉`, `M = n`), single-round tightness `Θ(n)`, and multi-round tightness `Θ(n / T)`.
- [`Papers/arxiv_2607_11665/Stability.lean`](Papers/arxiv_2607_11665/Stability.lean): Appendix B prefix invariance (`prefix_invariance_firstFail`), semantic stability of `ExistFail` and `FirstFail` under gapped promises (`semantic_stability_existFail_firstFail`), the concrete 1-qubit instability example (`exp:instability`, `instability_example_facts`), and semantic instability of `ListAll` (`semantic_instability_listAll`).
- [`Papers/arxiv_2607_11665/UnitaryDimLB.lean`](Papers/arxiv_2607_11665/UnitaryDimLB.lean): Appendix C pumping lemma (`pumping_lemma`) and unitary dimension lower bound (`unitary_dim_lb`), little-endian binary encoding and controlled-permutation block API (`bitsToNat`, `natToBits`, `ctrlPerm`, `ctrlPermBlock`), reversible modular counter (`modIncPerm`, `modCounterRound`), and Table 1 single-round (`Θ(log n)`) and disjoint multi-round (`Θ(log(1 + n / T))`) `ExistFail` tightness.
- [`Papers/arxiv_2607_11665/ExistFailGeneral.lean`](Papers/arxiv_2607_11665/ExistFailGeneral.lean): Tensor-product multi-round UTS reduction (`tensorMultiUTS`), general multi-round `ExistFail` lower bound (`S ≥ log₂(n + 1) / T`), Chinese Remainder Theorem prime-moduli upper bound (`crt_prime_exist_ub`), and asymptotic `Θ((log n) / T)` tightness for `T ∈ O((log n) / (log log n))` (`multi_round_general_exist_loglog_tight`).
- [`Papers/arxiv_2607_11665/FirstFail.lean`](Papers/arxiv_2607_11665/FirstFail.lean): Appendix D modulo-decrement strategy (`decPermZero`, `decPermOne`, `moduloDecrementStrategy`, `moduloDecrementStrategy_solves_firstFail`) and `n = 4`, `F = (0, 1, 0, 1)` trace example (`moduloDecrement_example_n4`); Appendix E pairwise operator-norm separation (`first_pairwise_separation`), volumetric packing (`volumetric_packing`), and `FirstFail` packing lower bound (`first_packing_lb`); and Table 1 single-round, disjoint multi-round (`partitionedModuloDecrement`), and general multi-round `FirstFail` tightness theorems.
- [`Papers/arxiv_2607_11665/NonVacuity.lean`](Papers/arxiv_2607_11665/NonVacuity.lean): Unconditional non-degenerate intended-domain joint witnesses (`q = 2, n = 4, T = 2` multi-qubit programs and strategies, non-deterministic gapped Appendix B programs, and concrete CRT prime-moduli instance `n = 5, T = 2`).

## Main Results Coverage

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2607_11665.*`) |
| :--- | :--- |
| Def. `def:unitary-transition-system` (`L354-370`) | `UnitaryTransitionSystem`, `segmentUnitary`, `inputOperator`, `finalState` |
| Def. `def:distinguish` (`L372-382`) | `MultiRoundUTS`, `MultiRoundUTS.SolvesTask` |
| Lemma `lem:ancilla-evolution` (`L390-404`) | `induced_ancilla_evolution` |
| Lemma `lem:reduction` (`L406-432`) | `strategy_to_uts_reduction` (`_list`, `_exist`, `_first`) |
| Lemma `lem:answer-separation` (`L434-458`) | `answer_separation` |
| Theorem `thm:multi-round-list-lb` (`L468-478`) | `multi_round_list_lb`, `multi_round_list_lb_of_le` |
| Strategy `str:multi-round-listAll` (`L489-495`) | `partitionedFullReporting`, `partitionedFullReporting_isDisjoint`, `partitionedFullReporting_total_measurements`, `partitionedFullReporting_solves_listAll` |
| Theorem `thm:multi-round-list-ub` (`L480-514`) | `multi_round_list_ub` |
| Corollary `cor:single-round-list-complexity` (`L516-521`, Table 1 `L234`) | `single_round_list_complexity` |
| Theorem `thm:multi-round-list-complexity` (`L523-529`, Table 1 `L235-236`) | `multi_round_list_complexity` |
| Appendix A checker instantiations (`L617-698`) | `proq_checker_postBlock_false/true`, `proq_checker_prob_false/true`, `statistical_classical_isProjector`, `statistical_superposition_isProjector`, `statistical_entanglement_isProjector`, `logicalOR_with_X_eq_checker`, `ndd_circuit_eq_checker` |
| Theorem `thm:prefix-invariance-firstfail` (`L717-741`) | `prefix_invariance_firstFail` |
| Theorem `thm:stable` (`L743-768`) | `semantic_stability_existFail_firstFail`, `semantic_stability_strategy_consequence` |
| Example `exp:instability` (`L778-799`) | `instabilityQ0`, `instabilityQ1`, `instabilityQ2`, `instability_example_facts` |
| Theorem `thm:instable` (`L801-843`) | `semantic_instability_listAll` |
| Lemma `lem:pumping` (`L873-912`) | `pumping_lemma` |
| Lemma `thm:unitary-dim-lb` (`L848-981`) | `unitary_dim_lb` |
| Table 1 `ExistFail` single-round (`L239`) | `single_round_exist_lb`, `single_round_exist_tightness` |
| Table 1 `ExistFail` disjoint multi-round (`L240`) | `multi_round_disjoint_exist_lb`, `multi_round_disjoint_exist_complexity` |
| Table 1 `ExistFail` general multi-round (`L241`) | `multi_round_general_exist_lb`, `crt_prime_exist_ub`, `multi_round_general_exist_loglog_tight` |
| Strategy `str:single-round-modulo-decrement` (`L988-1027`, `L1076-1082`) | `moduloDecrementStrategy`, `moduloDecrementStrategy_solves_firstFail`, `moduloDecrementStrategy_spaceBudget`, `moduloDecrementRound_measured_card`, `moduloDecrementRound_checker_count` |
| Appendix D `n = 4` example (`L1029-1074`) | `moduloDecrement_example_n4` |
| Lemma `lem:first-separation` (`L1091-1152`) | `first_pairwise_separation` |
| Lemma `lem:volumetric-packing` (`L1154-1165`) | `volumetric_packing` |
| Lemma `lem:first-packing` (`L1167-1193`) | `first_packing_lb` |
| Table 1 `FirstFail` single-round (`L244`) | `single_round_first_tightness` |
| Table 1 `FirstFail` disjoint multi-round (`L245`) | `partitionedModuloDecrement`, `multi_round_disjoint_first_complexity` |
| Table 1 `FirstFail` general multi-round (`L246`) | `multi_round_general_first_lb`, `multi_round_general_first_complexity` |
