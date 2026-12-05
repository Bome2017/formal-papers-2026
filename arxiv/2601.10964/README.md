# Stabilizer Code-Generic Universal Fault-Tolerant Quantum Computation (`arXiv:2601.10964`)

Lean 4 formalization of *Stabilizer Code-Generic Universal Fault-Tolerant Quantum Computation* by Nicholas J. C. Papadopoulos and Ramin Ayanzadeh (`arXiv:2601.10964`). All mathematical definitions, protocol correctness theorems, intermediate-code fault-tolerance bounds, and concrete code witnesses are proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Stabilizer Code-Generic Universal Fault-Tolerant Quantum Computation*
- **Author(s)**: Nicholas J. C. Papadopoulos, Ramin Ayanzadeh
- **Copyright**: Copyright © 2026 Nicholas J. C. Papadopoulos, Ramin Ayanzadeh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.10964 (`arXiv:2601.10964`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Module Architecture

All declarations live inside `namespace Papers.arxiv_2601_10964` and are exported through the umbrella module [`Papers/arxiv_2601_10964.lean`](Papers/arxiv_2601_10964/):

1. [`EncodedQubit.lean`](Papers/arxiv_2601_10964/EncodedQubit.lean): Canonical single-logical-qubit stabilizer encoding `EncodedQubit ι` built over `StabilizerCode`, its Hadamard dual `hadamardDual`, two-register product stabilizer codes `prodStabilizerCode`, and isometric encodings `encode` and `encodePair`.
2. [`GeneralizedShorCode.lean`](Papers/arxiv_2601_10964/GeneralizedShorCode.lean): Generalized Shor Code `GSC_{a, b}` (`gscCSS`, `gscCode`, `gscEncoded`) and its Hadamard dual `GSCH_{a, b}` (`gschEncoded`), proving `numLogicalQubits = 1`, `distX = a`, `distZ = b`, `minDist = min a b`, basis-change relation `encode_gsc_eq_gsch_hadamard`, subregister observables, and odd-`b` stabilizer equivalence of single-qubit and all-qubit `Z` observables.
3. [`PieceableControlledFlip.lean`](Papers/arxiv_2601_10964/PieceableControlledFlip.lean): Transversal subregister controlled-Pauli unitaries `subregisterCtrlUnitary`, exact factorization into pairwise-commuting physical two-qubit gates (`subregisterCtrlMat_eq_prod_twoQubit`), exact Pauli conjugation (`subregisterCtrlMat_conj_pauli`) and error-weight bounds (`weight_leftPart_conjSubregisterCtrl_le`, `weight_rightPart_conjSubregisterCtrl_le`), and full `a`-round pieceable logical `CX`/`CZ` gates from `GSCH_{a, b}` or `GSC_{a, b}` targeting any stabilizer code (`fullControlledFlip_encodePair_logX`, `fullControlledFlip_encodePair_logZ`, `fullControlledFlip_gsc_logZ`).
4. [`IntermediateCode.lean`](Papers/arxiv_2601_10964/IntermediateCode.lean): Exact intermediate stabilizer code `intermediateCode` after `k` subregister rounds, proving boundary recovery (`intermediateCode_zero`, `intermediateCode_full`), `numLogicalQubits = 2`, the single modified boundary stabilizer (`modified_boundary_mem_intermediateCode`), exact stabilization of all `a - k + 1` untouched and entangled observables (`untouched_observable_stabilizes`, `entangled_observable_stabilizes`, `entangled_observableAll_stabilizes`, `card_step_observables`), partition-distance lower bound `minDist_ge_intermediateCode` (`≥ min (min a b) C.minDist`), and `t`-fault correctability (`fault_tolerant_correctability_intermediateCode`).
5. [`GenericGates.lean`](Papers/arxiv_2601_10964/GenericGates.lean): Entanglement-preserving correctness and uniform `Bool` measurement distributions (for arbitrary finite reference registers `ρ`) for 1-bit `GSCH` Hadamard teleportation (`hadamardTeleport_correct`), heterogeneous stabilizer-generic `CX`/`CZ` (`genericControlledFlipBlueprint_correct`, `genericControlledFlipMediated_correct`), stabilizer-generic Hadamard `H` (`genericHadamardBlueprint_correct`, `genericHadamardMediated_correct`), and stabilizer-generic `R_z(θ)`, `S`, and `T` gates (`genericRzMeasurement_correct`, `genericRzUnitary_correct`, `genericS_correct`, `genericT_correct`, `genericT_unitary_correct`, with `phaseTUnitary_eq_gatePhaseT`), plus physical mediated primitive instantiation (`physical_mediated_primitives_exist`).
6. [`ReedMuller15.lean`](Papers/arxiv_2601_10964/ReedMuller15.lean): Canonical `[[15, 1, 3]]` punctured quantum Reed–Muller triorthogonal CSS code (`reedMuller15Code`, `reedMuller15Encoded`, `numLogicalQubits = 1`, `minDist = 3`) and an explicit proof that physical transversal `(T†)^{⊗ 15}` implements the exact logical `T` gate `phaseTUnitary` (`transversalTDagger15_encode`).
7. [`Witnesses.lean`](Papers/arxiv_2601_10964/Witnesses.lean): Concrete benchmark codes `GSCH_{3, 5}` (`[[15, 1, 3]]`), `GSCH_{5, 5}` (`[[25, 1, 5]]`), the non-CSS `[[5, 1, 3]]` five-qubit code (`fiveQubitCode`, `fiveQubitCode_not_pure_X_or_Z`, `minDist_fiveQubitCode`), the `[[7, 1, 3]]` Steane CSS code (`steaneStabCode`, `minDist_steaneStabCode`), and the `[[9, 1, 3]]` distance-3 rotated surface code (`rotatedSurfaceCode`, `minDist_rotatedSurfaceCode`), together with joint-hypothesis non-vacuity instantiations (`witness_pieceable_cx_gsch35_to_fiveQubit`, `witness_heterogeneous_cx_surface9_steane7`, `witness_generic_T_on_fiveQubit_via_RM15`).

## Correspondence to Source Paper

| Source Location (`main.tex`) | Mathematical Construction / Claim | Lean Declaration(s) (`Papers.arxiv_2601_10964`) |
| :--- | :--- | :--- |
| Abstract (`main.tex:48-52`), §1 (`main.tex:76-86`) | Stabilizer code-generic Clifford + `T` framework via ancilla mediation and helper `T`-gate code without modifying data codes | `EncodedQubit`, `physical_mediated_primitives_exist`, `genericHadamardMediated_correct`, `genericControlledFlipMediated_correct`, `genericS_correct`, `genericT_correct` |
| §1 (`main.tex:83-84, 91`), §4 (`main.tex:164`) | Generalized Shor Code `GSC_{a, b}` and Hadamard dual `GSCH_{a, b}` (`k = 1`, `d = min a b`, `GSC_{3, 5}`, `GSC_{5, 5}`) | `gscCSS`, `gscCode`, `numLogicalQubits_gscCode`, `distX_gscCSS`, `distZ_gscCSS`, `minDist_gscCode`, `gscEncoded`, `gschEncoded`, `minDist_gschThreeFive`, `minDist_gschFiveFive` |
| §1 (`main.tex:84, 88, 91`) | Pieceable transversal controlled-flip (`CX`/`CZ`) controlled by `GSCH_{a, b}` targeting any stabilizer code `Q` | `exists_subregisterAssignment`, `subregisterCtrlMat_eq_prod_twoQubit`, `subregisterCtrlUnitary`, `fullControlledFlip`, `fullControlledFlip_encodePair_logX`, `fullControlledFlip_encodePair_logZ` |
| §1 (`main.tex:92`) | Basis-change extension to `GSC_{a, b}` controlled-flips surrounded by logical Hadamard gates | `encode_gsc_eq_gsch_hadamard`, `fullControlledFlip_gsc_logZ` |
| §1 (`main.tex:93, 97`) | Stabilizer-generic Hadamard `H` blueprint and `GSCH` ancilla-mediated fault-tolerant protocol | `hadamardTeleport_correct`, `genericHadamardBlueprint_correct`, `genericHadamardMediated_correct` |
| §1 (`main.tex:51, 94, 97`), §3 (`main.tex:115-116`) | Heterogeneous stabilizer-generic controlled-flip (`CX`/`CZ`) between arbitrary stabilizer codes `D₁`, `D₂` (e.g., rotated surface code `[[9, 1, 3]]` and Steane code `[[7, 1, 3]]`) | `genericControlledFlipBlueprint_correct`, `genericControlledFlipMediated_correct`, `physical_mediated_primitives_exist`, `rotatedSurfaceEncoded`, `steaneEncoded`, `witness_heterogeneous_cx_surface9_steane7` |
| §1 (`main.tex:85-86, 95-96`), §3 (`main.tex:111`) | Stabilizer-generic `R_z(θ)` / `S` / `T` gates via entanglement with a transversal-`T` helper code (e.g., `[[15, 1, 3]]` triorthogonal Reed–Muller code) | `genericRzMeasurement_correct`, `genericRzUnitary_correct`, `genericS_correct`, `genericT_correct`, `genericT_unitary_correct`, `phaseTUnitary_eq_gatePhaseT`, `reedMuller15Encoded`, `minDist_reedMuller15Code`, `transversalTDagger15_encode`, `witness_generic_T_on_fiveQubit_via_RM15` |
| §4 (`main.tex:150-165`) | Intermediate stabilizer code after `k` transversal subregister gates (single modified boundary stabilizer), distance preservation `≥ min (min a b) C.minDist`, and `t`-fault correctability | `intermediateCode`, `intermediateCode_zero`, `intermediateCode_full`, `modified_boundary_mem_intermediateCode`, `unmodified_outerX_mem_intermediateCode`, `numLogicalQubits_intermediateCode`, `prefixCtrlUnitary_mem_intermediateCode`, `partition_distance_intermediateCode`, `minDist_ge_intermediateCode`, `fault_tolerant_correctability_intermediateCode` |
| §4 (`main.tex:166-178`) | Deterministic `+1` untouched and entangled observables (`a - k + 1` observables total) and odd-`b` stabilizer equivalence of single-qubit vs. all-qubit `Z` observables | `untouched_observable_stabilizes`, `entangled_observable_stabilizes`, `entangled_observableAll_stabilizes`, `card_step_observables`, `subregisterZAll_mul_single_mem_stabilizer`, `subregisterZAll_toLin_eq_single` |
| §4 (`main.tex:163-164`) | Representative non-CSS `[[5, 1, 3]]` five-qubit benchmark with `GSCH_{3, 5}` | `fiveQubitCode`, `fiveQubitCode_not_pure_X_or_Z`, `numLogicalQubits_fiveQubitCode`, `minDist_fiveQubitCode`, `fiveQubitEncoded`, `witness_pieceable_cx_gsch35_to_fiveQubit` |

## Upstream Reuse

The formalization directly reuses canonical quantum information and coding theory definitions and theorems from upstream libraries without duplication:

- **PaperLib**:
  - `PaperLib.InformationTheory.Coding.StabilizerCode.Defs` (`QubitHilbert`, `PauliOp`, `StabilizerCode`, `codeSubspace`, `symplecticSubspace`, `numLogicalQubits`, `centralizer`, `IsNontrivialLogical`, `minDist`)
  - `PaperLib.InformationTheory.Coding.StabilizerCode.Basic` (`InformationTheory.Coding.CSSCode`, `toStabilizerCode`, `distX`, `distZ`, `minDist_toStabilizerCode`, `numLogicalQubits_toStabilizerCode`)
  - `PaperLib.InformationTheory.Coding.CSSCode` (`InformationTheory.steaneParityCheck`)
- **Cslib & CslibFrontier**:
  - `Cslib.Probability.PMF.uniformOfFintype`
  - `CslibFrontier.Foundations.Quantum.Pauli` (`pauliX`, `pauliZ`, `pauliX_mem_unitaryGroup`, `pauliZ_mem_unitaryGroup`)
  - `CslibFrontier.Foundations.Quantum.Measurement` (`measure`, `condState`, `postMeasure`)
  - `CslibFrontier.Foundations.Quantum.Bipartite` (`prodState`, `ket`, `unitaryEquiv`)
  - `CslibFrontier.Foundations.Quantum.Register` (`onFirst`, `onSecond`)
  - `CslibFrontier.Computability.Circuit.Quantum.PhaseGates` (`Gate.phaseT`, `Gate.hadamardMatrix`, `Gate.cnotMatrix`)
- **Mathlib & TauCeti**:
  - `TauCeti.InformationTheory.Coding.Matrix` (`Matrix.generatedBy`, `Matrix.checkedBy`) and `Mathlib` linear algebra, `EuclideanSpace`, `Matrix.unitaryGroup`, `ZMod 2` / `ZMod 4`, and `hammingNorm`.

## Formalization Notes

- **Preprint TeX source scope (`main.tex:104-106`, `main.tex:506-526`)**: In the provided `arXiv:2601.10964` LaTeX source, `\section{Results}` (`main.tex:104-106`) and the Supplementary Information body (`main.tex:506-526`) are unpopulated placeholders. The formalization faithfully proves every mathematical construction, protocol correctness claim, intermediate-code distance and fault-tolerance property, observable identity, and concrete code benchmark stated across the Abstract, Section 1 (Introduction), Section 3 (Discussion), and Section 4 (Methods).
- **Numerical simulation experiments (`main.tex:146-165`)**: Empirical `stim` and `cirq` depolarizing-noise simulation plots are experimental benchmarks rather than theorems. Rather than modeling floating-point sampling curves, the formalization proves the exact algebraic and error-correcting guarantees underlying those experiments: the exact intermediate stabilizer group `intermediateCode`, its minimum distance bound `minDist_ge_intermediateCode`, exact `t`-fault correctability `fault_tolerant_correctability_intermediateCode`, the `+1` intermediate observables (`untouched_observable_stabilizes`, `entangled_observable_stabilizes`, `entangled_observableAll_stabilizes`), and exact unitary/measurement correctness of every stabilizer-generic gate.
- **Global phase convention for `R_z(θ)` and transversal `T`**: `rzUnitary θ = diag(1, e^{i θ})` agrees with `exp(-i θ Z / 2)` up to the global phase `e^{-i θ / 2}`, so `phaseTUnitary = rzUnitary (π / 4)` matches `Cslib.Quantum.Gate.phaseT` verbatim (`phaseTUnitary_eq_gatePhaseT`), and `transversalTDagger15` implements exact logical `T` on `reedMuller15Encoded` (`transversalTDagger15_encode`).
