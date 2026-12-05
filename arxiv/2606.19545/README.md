# Complexity of Detecting Large Coefficients in the Pauli Basis

Complete Lean 4 (`v4.36.0`) formalization of Santiago Cifuentes, *"Complexity of detecting large
coefficients in the Pauli basis"* (`arXiv:2606.19545`). All 16 definitions, lemmas, propositions,
theorems, and corollaries of the paper are proved with zero `sorry`s under standard Lean axioms.

## Source & Attribution

- **Title**: *Complexity of detecting large coefficients in the Pauli basis*
- **Author(s)**: Santiago Cifuentes
- **Copyright**: Copyright © 2026 Santiago Cifuentes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.19545 (`arXiv:2606.19545`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Paper-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2606_19545` and are re-exported from
`Papers/arxiv_2606_19545.lean`.

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 2.1 (`main.tex:87`) — State preparation circuit | `StatePrepCircuit`, `StatePrepCircuit.preparedState` | `Defs.lean` |
| Definition 2.2 (`main.tex:100`) — `LPC`, `PureLPC`, `LPCBounded` | `LPC`, `PureLPC`, `LPCBounded` | `Defs.lean` |
| Definition 2.3 (`main.tex:137`) — `λ-GapMWC` | `GapMWCInstance`, `GapMWC` | `Defs.lean` |
| Theorem 2.4 (`thm:known-gap`, `main.tex:160`) — `NP`-hardness of `λ-GapMWC` | `gapMWC_npHard`, `exists_gapMWC_npHard` | `GapMWCHardness.lean` |
| Corollary 2.5 (`coro:hardness-of-code`, `main.tex:176`) — `λ-GapMWC ∈ BQP ⇒ NP ⊆ BQP` | `coro_hardness_of_code` | `GapMWCHardness.lean` |
| Lemma 3.1 (`lem:diagonal-pauli`, `main.tex:192`) — Pauli expectations of diagonal states | `diagonal_pauli_Z_expect`, `diagonal_pauli_XY_expect` | `BasicLemmas.lean` |
| Lemma 3.2 (`lem:bias-weight`, `main.tex:229`) — Bias–weight identity (exact & padded) | `bias_weight_eq`, `bias_weight_padded_eq` | `BasicLemmas.lean` |
| Lemma 3.3 (`lem:pauli-expectation-concentration`, `main.tex:272`) — Spherical concentration | `pauli_expectation_concentration`, `exists_pauli_expectation_concentration` | `BasicLemmas.lean` |
| Lemma 3.4 (`lem:pauli-flat-encoding`, `main.tex:292`) — Pauli-flat unitary encoding | `pauli_flat_encoding` | `BasicLemmas.lean` |
| Proposition 4.1 (`prop:qcma`, `main.tex:375`) — `LPC` with `ε = Ω(1/poly(|C|))` in `QCMA` | `lpcBounded_mem_PromiseQCMA` | `QCMA.lean` |
| Lemma 4.2 (`lem:poly-v2`, `main.tex:446`) — Polynomial bounds on `k`, `ε`, circuit size | `lem_poly_v2_bounds`, `chooseK_eq_ceil`, `computableInPolyTime_lpcReduction` | `GaussElim.lean`, `MainReduction.lean` |
| Lemma 4.3 (`lem:key-identity-v2`, `main.tex:516`) — Key identity `Tr(Z^x ρ_{G,t}) = (1 - 2 wt(xG)/N)^k` | `lem_key_identity_Z`, `lem_key_identity_XY`, `columnSampleCircuit_preparedState_eq` | `ColumnSample.lean` |
| Theorem 4.4 (`thm:reduction-v2`, `main.tex:607`) — Poly-time reduction `λ-GapMWC ≤_p LPC` | `lpcReduction_polyTimeReducible`, `gapMWC_polyTimeReducible_LPC` | `MainReduction.lean` |
| Corollary 4.5 (`coro:main`, `main.tex:654`) — `LPC ∈ BQP ⇒ NP ⊆ BQP` | `lpc_in_BQP_implies_NP_subset_BQP` | `MainReduction.lean` |
| Proposition 4.6 (`prop:bqp-hard`, `main.tex:665`) — `LPC` is `BQP`-hard | `lpc_bqpHard` | `BQPHard.lean` |
| Proposition 5.1 (`prop:pure-np-hard`, `main.tex:708`) — `PureLPC ∈ BQP ⇒ NP ⊆ BQP` | `gapMWC_polyTimeReducible_PureLPC`, `pure_lpc_in_BQP_implies_NP_subset_BQP` | `PureState.lean` |

### Non-Degenerate Instance Witnesses

`Witnesses.lean` provides unconditional concrete witnesses ruling out vacuity on genuine
multi-qubit circuits and nontrivial binary linear codes:

- `exists_PureLPC_yes_nondegenerate`: 2-qubit pure YES-instance of `PureLPC`, `LPC`, and
  `LPCBounded (Polynomial.C 2)`.
- `exists_PureLPC_no_nondegenerate`: 10-qubit pure NO-instance of `PureLPC`, `LPC`, and
  `LPCBounded (Polynomial.C 2)` via `flatEncCodes 10`.
- `exists_GapMWC_yes_and_no_nondegenerate`: concrete `2 × 4` YES- and NO-instances of
  `GapMWC (9 / 8)`.

## Upstream Reuse & Architecture

- **Quantum circuits, density matrices, and complexity classes**: reuses `Cslib.Quantum.GateCode`,
  `Cslib.Quantum.PhaseGateCode`, `Cslib.Quantum.UniformCircuitFamily`,
  `Cslib.Quantum.UniformPhaseCircuitFamily`, `Cslib.Quantum.UniformVerifierFamily`,
  `Cslib.Quantum.Reversible`, `Cslib.Quantum.partialTraceRight`, `Cslib.Complexity.BQP`,
  `Cslib.Complexity.NP`, `Cslib.Complexity.PromiseProblem`, and
  `Cslib.Complexity.CircuitValue.exists_uniformCircuits` from `Cslib` / `CslibFrontier`.
- **Linear codes and Hamming distance**: reuses `TauCeti.LinearCode`, `Matrix.generatedBy`, and
  `Set.hammingMinDist` from `TauCeti`, together with `Mathlib` linear algebra, measure theory, and
  `ZMod 2`.
- **Self-contained Austrin–Khot hardness (Theorem 2.4)**: proved unconditionally in
  `GapMWCReduction.lean` and `GapMWCHardness.lean` by reducing `Cslib.Complexity.GapExactThreeSAT`
  to `GapMWC (9 / 8)` via symmetric-tensor matrix encoding and the rank-dichotomy lemma, requiring
  no external axioms.
- **Explicit `GateCode` Pauli-flat encoder (Proposition 5.1)**: alongside the Haar-random
  existence proof of Lemma 3.4 (`BasicLemmas.lean`), `FlatEncoding.lean` constructs an explicit
  constant-size `{H, NOT, CNOT, Toffoli}` encoder `flatEncCodes c` achieving
  `‖⟨x 0^{c-1}| U† P U |y 0^{c-1}⟩‖ ≤ 8 / (√2)^c` for every `c ≥ 3` and every `P ≠ I^{⊗ c}`,
  enabling an exact gate-level reduction in `PureState.lean` without approximating arbitrary
  unitaries.
- **Universal `QCMA` simulator (Proposition 4.1)**: `QCMASim.lean`, `QCMASimSlots.lean`,
  `QCMASimEval.lean`, `QCMASimProb.lean`, `QCMAPreproc.lean`, and `QCMA.lean` construct a uniform
  quantum verifier family on `UniformVerifierFamily` using a polynomial-time classical preprocessor
  compiled via `CircuitValue.exists_uniformCircuits` and `Reversible.codes`, a universal
  `PhaseGateCode` simulator (realified via `UniformPhaseCircuitFamily.realify`), and parallel
  majority amplification (`UniformCircuitFamily.amplify`).
- **Division-free inverse-polynomial threshold**: `LPCBounded q` states `1 ≤ q(|C|) · ε` rather
  than `1 / q(|C|) ≤ ε`, avoiding division-by-zero totalization when `q(|C|) = 0`.

## Module Guide

- `Papers/arxiv_2606_19545.lean` — Root export module re-exporting all submodules.
- `Papers/arxiv_2606_19545/Defs.lean` — Core Pauli, circuit, `LPC`, `GapMWC`, and complexity class
  definitions and framed encodings.
- `Papers/arxiv_2606_19545/BQPClosure.lean` — Closure of `BQP` and `PromiseBQP` under
  deterministic polynomial-time reductions.
- `Papers/arxiv_2606_19545/BasicLemmas.lean` — Lemmas 3.1–3.4 (diagonal Pauli expectations,
  bias–weight identities, Haar concentration, and Pauli-flat encoding existence).
- `Papers/arxiv_2606_19545/GapMWCReduction.lean` & `GapMWCHardness.lean` — Theorem 2.4 and
  Corollary 2.5 (`NP`-hardness of `(9/8)-GapMWC`).
- `Papers/arxiv_2606_19545/GaussElim.lean` — Polynomial-time `𝔽₂` Gaussian elimination and Lemma
  4.2 parameter bounds.
- `Papers/arxiv_2606_19545/ColumnSample.lean` — Reversible `k`-column sampling circuit and Lemma
  4.3 identities.
- `Papers/arxiv_2606_19545/MainReduction.lean` — Theorem 4.4 and Corollary 4.5.
- `Papers/arxiv_2606_19545/BQPHard.lean` — Proposition 4.6 (`BQP`-hardness of `LPC`).
- `Papers/arxiv_2606_19545/FlatEncoding.lean` & `PureState.lean` — Explicit algebraic Pauli-flat
  `GateCode` encoder and Proposition 5.1 (`PureLPC`).
- `Papers/arxiv_2606_19545/QCMASim.lean`, `QCMASimSlots.lean`, `QCMASimEval.lean`,
  `QCMASimProb.lean`, `QCMAPreproc.lean`, & `QCMA.lean` — Proposition 4.1 (`LPCBounded q ∈
  PromiseQCMA`).
- `Papers/arxiv_2606_19545/Witnesses.lean` — Unconditional non-degenerate YES/NO witnesses.
