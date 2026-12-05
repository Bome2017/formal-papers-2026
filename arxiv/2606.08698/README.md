# Quotient Admission Algorithms for Witness-Supported Graph Windows

Lean 4 (`v4.36.0`) formalization of Yushan Li, *Quotient Admission Algorithms for Witness-Supported Graph Windows* (`arXiv:2606.08698v1`), unconditionally verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Quotient Admission Algorithms for Witness-Supported Graph Windows*
- **Author(s)**: Yushan Li
- **Copyright**: Copyright © 2026 Yushan Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.08698 (`arXiv:2606.08698v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Upstream Reuse

Every compiled definition, proposition, algorithm, theorem, corollary, and finite example in the source preprint (`arXiv:2606.08698v1`, `main.tex`) is formalized in `namespace Papers.arxiv_2606_08698` and exported via `Papers/arxiv_2606_08698.lean`.

Upstream library components reused directly:
- **Mathlib**: `SimpleGraph`, `Hypergraph`, `MeasurableSpace.comap`, `Setoid.ker`, `Setoid.classes`, `Setoid.IsPartition`, `BooleanSubalgebra`, `OrderIso`, `List.TFAE`, `Fintype.card_set`, `Nat.clog`.
- **Cslib**: `Cslib.Algorithms.Lean.TimeM` (`TimeM`, `tick`), `Cslib.FreeM` (`cost`, `countQueries`, `eval`, `timeMRet_liftM`), `Cslib.Query.LEQuery`, `Cslib.Query.mergeSort` (`mergeSort_perm`, `mergeSort_sorted`, `mergeSort_countQueries_le`).
- **CslibFrontier**: `Cslib.Probability.IsTwoUniversal` (`IsTwoUniversal.sum_ite_le`, `IsUniversalHash.precompose`), `Cslib.BitString.LinearHash` (`LinearHash.hash`, `LinearHash.isTwoUniversal`), and `Cslib.BitString.equivFin`.

## Module Structure

- `Papers/arxiv_2606_08698.lean`: root module re-exporting all submodules.
- `Papers/arxiv_2606_08698/Defs.lean`: graph-window rows, evidence sigma-algebra `F_adm = σ(e)`, equivalence relation `~_e`, atom partition `P_e`, quotient map `q_e`, semantic labels `O`, admission decisions `A`, conservative projection `π`, finite witness-support hypergraphs `H_r` (bridged to Mathlib `Hypergraph`), quotient admission instances, atom-level guard measurability, certificate-valid atoms, feasible (`F1`–`F6`) and maximal maps, and magnitude-only evaluators (Sections 3, 5, 7).
- `Papers/arxiv_2606_08698/Atoms.lean`: atom-union characterization (`thm:atom-union`), Boolean algebra isomorphism (`cor:boolean`), counting identifiable classes (`cor:count`), exact-twin indistinguishability (`cor:twins`), certificate-validity support guard (`prop:support-guard`), and residual admissibility vs. residual magnitude (`prop:residual-gate`) (Sections 4–5).
- `Papers/arxiv_2606_08698/Algorithms.lean`: executable `BuildAtoms` (`alg:build-atoms`) and `QuotientAdmission` (`alg:quotient-admission`), guard-measurability characterization, correctness, maximality, dominance over all feasible evaluators, and uniqueness (`thm:correct-maximal`) (Section 6).
- `Papers/arxiv_2606_08698/ComplexityCommon.lean`: explicit encoded row representations (`n`, `B`, `I`, `L`), `TimeM ℕ`-instrumented hypergraph incidence scan, key equality, and bucket validation/admission phases shared across complexity models (Section 6).
- `Papers/arxiv_2606_08698/ComplexityHashing.lean`: chained-hashing `BuildAtoms` + `QuotientAdmission` pipeline with correctness, expected `O(B + I + n)` time under any 2-universal hash family on the finite key set, `O(B + I + n)` space, and a concrete `LinearHash` instantiation `expected_time_pipelineHashM_linearHash` (`thm:complexity`, hashing bound).
- `Papers/arxiv_2606_08698/ComplexitySorting.lean`: deterministic `Cslib.Query.mergeSort` fallback `O(I + n log n · L)` pipeline, deterministic key-linear comparison sorting model (`O(B + I + n log n)` time and `O(B + I + n)` space), and a concrete binary-trie inhabitant `binTrieKeyLinearSorter` (`thm:complexity`, deterministic bounds).
- `Papers/arxiv_2606_08698/LowerBoundAndExample.lean`: magnitude-only oracle lower bound (`thm:magnitude-lower`), non-recoverability of support compatibility after collapse (Section 7 Corollary) with non-degenerate witness, complete verification of the 7-row, 5-atom finite example (Section 8, Table 1), and explicit concrete instantiations of Theorem 1, Corollaries 1 & 3, Theorem 3, and Theorem 4.

## Statement Correspondence

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Def. 1 (Graph-window row, L98) | `GraphWindowRow` |
| Def. 2 (Admissible evidence and atoms, L106) | `evidenceSigmaAlgebra`, `evidenceSetoid`, `evidenceAtom`, `evidencePartition`, `EvidenceAtom`, `quotientMap` |
| Def. 3 (Semantic labels and decisions, L122) | `SemanticLabel`, `AdmissionDecision`, `conservativeProj` |
| Def. 4 (Quotient admission input, L140) | `QuotientAdmissionInput`, `QuotientAdmissionInput.IsGuardMeasurable` |
| Def. 5 (Feasible quotient admission map, L152) | `QuotientAdmissionInput.IsFeasible`, `QuotientAdmissionInput.IsFeasibleRowEvaluator` |
| Def. 6 (Maximal feasible map, L169) | `QuotientAdmissionInput.IsMaximalFeasible` |
| Thm. 1 (`thm:atom-union`, L176) | `atom_union_characterization`, `evidenceSigmaAlgebra_eq_generateFrom`, `existsUnique_factor_quotientMap` |
| Cor. 1 (`cor:boolean`, L192) | `identifiableSubclasses`, `identifiableSubclassesOrderIso`, `identifiableSubclassesOrderIso_map_compl` |
| Cor. 2 (`cor:count`, L200) | `card_identifiableSubclasses`, `natCard_identifiableSubclasses` |
| Cor. 3 (`cor:twins`, L208) | `exact_twin_indistinguishability`, `not_exists_admissible_separating_twins`, `feasible_eq_block_of_twin_conflict` |
| Def. 7 (Witness-support hypergraph, L219) | `WitnessHypergraph`, `WitnessHypergraph.toHypergraph`, `supportSurface`, `candidateSupportSurface`, `supp`, `partic` |
| Def. 8 (Atom-level guards, L233) | `QuotientAdmissionInput.IsGuardMeasurable`, `factorAtom` |
| Def. 9 (Certificate-valid atom, L237) | `QuotientAdmissionInput.IsCertValidAtom`, `isCertValidAtom_iff_forall` |
| Prop. 1 (`prop:support-guard`, L241) | `certValidAtom_implies_support_guard` |
| Prop. 2 (`prop:residual-gate`, L249) | `residual_guard_of_feasible_res`, `residual_admission_determined_by_magnitude_iff`, `exists_scalar_magnitude_insufficient_for_residual_guard` |
| Alg. 1 (`alg:build-atoms`, L260) | `buildAtoms`, `buildAtoms_ok_iff_isGuardMeasurable` |
| Alg. 2 (`alg:quotient-admission`, L285) | `decideAtomRecord`, `quotientAdmission`, `quotientAdmissionMap` |
| Thm. 2 (`thm:correct-maximal`, L306) | `quotientAdmission_feasible`, `quotientAdmission_maximal`, `quotientAdmission_dominates_feasible`, `isMaximalFeasible_unique` |
| Thm. 3 (`thm:complexity`, L318) | `pipelineHashM_correct`, `expected_time_pipelineHashM`, `expected_time_pipelineHashM_linearHash`, `hashPipelineSpace_le`, `pipelineSortFallbackM_correct`, `time_pipelineSortFallbackM_le`, `time_pipelineSortFallbackM_mul_le`, `pipelineKeyLinearM_correct`, `time_pipelineKeyLinearM_le`, `sortPipelineSpace_le` |
| Def. 10 (Magnitude-only evaluator, L337) | `IsMagnitudeOnlyEvaluator` |
| Thm. 4 (`thm:magnitude-lower`, L341) | `magnitude_only_oracle_lower_bound` |
| Cor. 4 (Support compat. after collapse, L353) | `support_compat_not_recoverable_after_collapse`, `collapseWitness_satisfies_lower_bound` |
| Section 8 Finite Example (Table 1, L362) | `ExampleRow`, `exampleInput`, `exampleInput_isGuardMeasurable`, `exampleInput_natCard_atoms`, `exampleInput_natCard_identifiable`, `exampleInput_table_decisions` |

## Modeling and Complexity Details

- **Evidence sigma-algebra**: `F_adm = σ(e)` is represented canonically as `MeasurableSpace.comap e ⊤` (pullback of the discrete sigma-algebra on the evidence space), and `evidenceSigmaAlgebra_eq_generateFrom` proves its equality with `MeasurableSpace.generateFrom (evidencePartition e)` on every finite row space.
- **Complexity instrumentation**: Theorem 3 (`thm:complexity`) is formalized with executable `TimeM ℕ`-instrumented implementations of all three algorithmic modes (chained 2-universal hashing, deterministic `Cslib.Query.mergeSort` lexicographic fallback, and deterministic key-linear comparison sorting), with explicit constant bounds proved unconditionally and concrete instantiations (`boundedBitListHash` / `expected_time_pipelineHashM_linearHash` via `Cslib.BitString.LinearHash`, and `binTrieKeyLinearSorter`). The set-system condition `HasSetSystemEdges` reflects that `W_r` is a set of hyperedges (hence `∅` occurs at most once per row).
- **Section 8 Finite Example**: All residual magnitudes in Table 1 (`0.08, 0.24, 0.31, 0.19, 0.11`) are represented exactly in `ℚ`, with concrete `GraphWindowRow` and `WitnessHypergraph` realizations verifying every entry of Table 1.
