# Quantum Circuit Realization and Grover Cryptanalysis of the Hybrid ARX-SPN Cipher GFSPX

Lean 4 (`v4.36.0`) formalization of **GFSPX** classical cipher specification, reversible 209-qubit quantum circuit synthesis, Section 4 modular resource accounting, and Section 5 inner-parallelized Grover cryptanalysis and NIST PQC Level 1 evaluation from Ulgen, Cildiroglu, and Yayla (`arXiv:2605.27443`).

## Source & Attribution

- **Title**: *Quantum Circuit Realization and Grover Cryptanalysis of the Hybrid ARX-SPN Cipher GFSPX*
- **Author(s)**: Ibrahim Ulgen, Hasan Ozgur Cildiroglu, Oğuz Yayla
- **Copyright**: Copyright © 2026 Ibrahim Ulgen, Hasan Ozgur Cildiroglu, Oğuz Yayla (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.27443 (`arXiv:2605.27443`); DOI: https://doi.org/10.1088/1402-4896/ae86c7
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

This formalization builds directly on canonical Hilbert-space quantum circuit and quantum query-complexity carriers from `CslibFrontier` and `Mathlib`:

- `Cslib.BitString.equivBitVec` (`CslibFrontier.Foundations.Data.BitString.BitVec`) for `BitVec n ≃ (Fin n → Bool)` basis conversions.
- `Cslib.Quantum.Qubits`, `Cslib.Quantum.Circuit`, `Cslib.Quantum.GateCode`, `Cslib.Quantum.IsClassical`, `Cslib.Quantum.classicalRun`, `Cslib.Quantum.classicalUnrun`, `Cslib.Quantum.Circuit.ofCodes`, `Cslib.Quantum.Circuit.eval`, `Cslib.Quantum.Gate.ofInvolutive`, and `Cslib.Quantum.unitaryEquiv` (`CslibFrontier.Computability.Circuit.Quantum.{Basic,Code,Classical}`) for reversible quantum circuit lowering and unitary evaluation on `ℂ^{{0,1}^m}`.
- `Cslib.Quantum.grover`, `Cslib.Quantum.groverAngle`, `Cslib.Quantum.uniform`, `Cslib.Quantum.marked`, `Cslib.Quantum.run`, `Cslib.Quantum.regProb`, `Cslib.Quantum.grover_success`, and `Cslib.Quantum.card_sub_two_le` (`CslibFrontier.Computability.QueryComplexity.Quantum.{Grover,Search}`) for Grover key-recovery success and the BBBV `Ω(√N)` query lower bound on `N = 2¹²⁸`.

## Module Structure

| Module | Scope |
| --- | --- |
| [`Papers/arxiv_2605_27443.lean`](Papers/arxiv_2605_27443/) | Root umbrella re-exporting all five submodules |
| [`GFSPX.lean`](Papers/arxiv_2605_27443/GFSPX.lean) | Classical 64/128-bit 20-round GFSPX specification, PRESENT `S`-box, `P`-layer cycle structure, dynamic key schedule, invertibility |
| [`RevCircuit.lean`](Papers/arxiv_2605_27443/RevCircuit.lean) | Reversible `{NOT, CNOT, CCNOT, SWAP}` circuit lowering to `Cslib.Quantum.Circuit`, unitary semantics, wire-embedding frame theorem, resource counts, parallel depth, general cycle-halving SWAP network |
| [`Primitives.lean`](Papers/arxiv_2605_27443/Primitives.lean) | Quantum sub-circuits & unitary correctness for modulo-`2ⁿ` Cuccaro RCA, `F₁`/`F₁⁻¹` + Feistel uncomputation, 13-gate `S`/`S⁻¹`, 24-SWAP `P`/`P⁻¹`, `F₂`/`F₂⁻¹`, and 128-qubit key schedule |
| [`FullCircuit.lean`](Papers/arxiv_2605_27443/FullCircuit.lean) | 209-qubit 20-round GFSPX circuit, end-to-end unitary correctness & uncomputation, Table 3 & Section 4 cost-to-depth verification |
| [`GroverAnalysis.lean`](Papers/arxiv_2605_27443/GroverAnalysis.lean) | Spurious-key elimination (`r = 3`), `(209r + 1)`-qubit inner-parallelized Grover oracle with bit-flip & phase-kickback correctness, Grover/BBBV bounds, Tables 5–7, NIST Level 1 evaluation, and formalization-note witnesses |

## Formalized Results

All public declarations live under `namespace Papers.arxiv_2605_27443`.

| Paper Section / Table (`main.tex`) | Lean Declaration | Summary |
| --- | --- | --- |
| §2, Table 1 (`main.tex:166-205`) | `sbox`, `sboxInv`, `sboxEquiv`, `sboxLayer32` | Bijective 4-bit PRESENT `S`-box and 8-parallel 32-bit layer |
| §2, Table 2 (`main.tex:176-218`) | `pLayerIdx`, `pLayerIdx_eq_mod31`, `pLayerIdx_table`, `pLayerCycles_spec`, `pLayer`, `pLayerInv` | Closed-form `8i mod 31`, exact Table 2 check, and decomposition into six disjoint 5-cycles (`24` minimal SWAPs) |
| §2, Fig. 1 (`main.tex:168-221`) | `f1`, `f2`, `f2Equiv`, `keyScheduleStep`, `coprime_113_128`, `roundCounterNotCount_table`, `totalRoundCounterNotCount_eq_40`, `round_equations`, `gfspxEncrypt`, `gfspxDecrypt`, `gfspxPerm`, `gfspx_nondegenerate` | Full 20-round GFSPX permutation, invertibility, 128-bit dynamic key schedule (`gcd(113,128)=1`), exact Table `round` Hamming weights summing to `40`, and non-degeneracy witness |
| §3 (`main.tex:223-294`) | `RevGate`, `toCircuit`, `toCircuit_eval_ket`, `toCircuit_eval_reverse_cancel`, `evalBits_mapWiresList`, `ResourceCounts`, `circuitDepth`, `cycleSwapCircuit`, `evalSwapsOnPerm_cycleSwapCircuit` | Reversible circuit lowering to `Cslib.Quantum.Circuit`, unitary uncomputation on all `ψ : Qubits m`, wire-embedding frame theorem, greedy parallel depth, and general cycle-halving SWAP network correctness |
| §3.1 (`main.tex:244-255`, Table 3) | `cuccaroModAdder`, `countsOf_cuccaroModAdder`, `cuccaroModAdder_correct`, `f1Circuit`, `countsOf_f1Circuit`, `f1Circuit_correct`, `f1_feistel_uncompute_correct` | General `n ≥ 3` modulo-`2ⁿ` Cuccaro RCA (`2n-6` NOT, `5n-8 ≤ 5n-7` CNOT, `2n-3` CCNOT), 33-qubit `F₁`, and 49-qubit Feistel compute–copy–uncompute restoring all 17 ancillas |
| §3.2–3.3 (`main.tex:256-292`, Table 3) | `sboxCircuit`, `countsOf_sboxCircuit`, `depth_sboxCircuit`, `sboxCircuit_correct`, `pLayerCircuit`, `countsOf_pLayerCircuit`, `depth_pLayerCircuit`, `pLayerCircuit_correct`, `f2Circuit`, `countsOf_f2Circuit`, `f2Circuit_correct` | Exact 13-gate `(2,5,4,2)` Selinger depth-33 PRESENT `S`-box, 24-SWAP depth-12 `P`-layer, and 64-qubit `(16,72,32,40)` `F₂` circuit |
| §3.4 (`main.tex:294-323`, Table 3) | `lcr113Circuit128`, `lcr113Circuit128_spec`, `keyScheduleCircuit`, `countsOf_keyScheduleCircuit`, `keyScheduleCircuit_correct` | 127-SWAP 7-layer 113-bit rotation and 128-qubit dynamic key-schedule circuit (`4+RC` NOT, `10` CNOT, `8` CCNOT, `131` SWAP) |
| §3.5, §4, Table 3 (`main.tex:223-231, 325-419, 525`) | `gfspxCircuit`, `wellFormedList_gfspxCircuit`, `countsOf_gfspxCircuit`, `gfspxCircuit_correct`, `gfspxCircuit_uncompute`, `table3_full_verification`, `synthesized_le_table3`, `cost_to_depth_ratios` | 209-qubit 20-round GFSPX unitary correctness & uncomputation, exact Table 3 verification (`2516, 11310, 3112, 5097, 22035, 32498, 47789, 7617`), synthesized circuit improvement (`11230 ≤ 11310` CNOTs), and cost-to-depth ratios (`4.27`, `6.27`, `14.12%`) |
| §5, Fig. 13 (`main.tex:422-435, 497`) | `gfspx_min_pairs_eq_three`, `groverOracle_dimensions`, `oracleForwardCircuit`, `groverOracleUnitary`, `groverOracleUnitary_ket`, `groverOracleUnitary_phaseKickback` | Minimal `r = 3` pair bound (`< 2⁻⁶⁴` spurious keys), `209r + 1` qubits (`419`/`628`) & routing CNOTs (`384`/`704`), and exact unitary bit-flip & `|-⟩` phase-kickback correctness of the inner-parallelized oracle with full uncomputation |
| §5 (`main.tex:425, 500`) | `gfspx_grover_key_recovery`, `gfspx_bbbv_query_lower_bound` | Grover key recovery on `N = 2¹²⁸` (`≥ 1 - 2⁻¹²⁸` success in `≤ (π/4)2⁶⁴` queries) and BBBV `Ω(2⁶⁴)` query lower bound via `Cslib.Quantum` |
| §5, Tables 5–7 (`main.tex:438-529`) | `mcxTGates_gfspx`, `table5_verification`, `table6_and_scaling_verification`, `r3_cost_ratio_and_swap_overhead`, `gfspx_below_nist_level1`, `table7_maxdepth_verification` | Wiebe–Roetteler MCX T-counts (`4012`, `6060`), exact Table 5 & 6 scaling (`1.09×2⁸⁰`, `1.64×2⁸⁰`, `1.06×2⁸¹`, `1.53×2⁸¹`, `1.46×2⁷⁷`, `1.55×2¹⁵⁸`, `1.12×2¹⁵⁹`), strict failure of NIST Level 1 (`< 2¹⁷⁰`), and Table 7 `MAXDEPTH` exponents (`118,94,62` and `119,95,63`) |

## Formalization Notes

During verification of `arXiv:2605.27443`, we identified and formally witnessed three minor Section 5 arithmetic/typographical notes, along with two benign circuit-synthesis observations. None of these affect the correctness of the GFSPX quantum circuit or the paper's main post-quantum security conclusion (that 128-bit GFSPX falls strictly below the NIST Level 1 threshold `2¹⁷⁰`):

1. **MCX T-gate percentage double-counting `2r` (`main.tex:497`, `arXiv:2605.27443`)**:
   In Section 5, the prose computes the `r = 3` cipher Toffoli T-gate count as `2r · 18,672 · 7 = 784,224` (giving `6,060 / 784,224 ≈ 0.77% < 1%`). However, Table 5's `18,672` Toffoli count already equals `2r · 3,112 = 6 · 3,112` across all six parallel cipher instances. The actual per-iteration cipher Toffoli T-count is `18,672 · 7 = 130,704` (which is the value used on `main.tex:500` to obtain `(130,704 + 6,060) · (π/4) · 2⁶⁴ ≈ 1.64 × 2⁸⁰`), so the 192-controlled MCX marking step accounts for `6,060 / 130,704 ≈ 4.64%` of cipher Toffoli T-gates (`6,060 / 136,764 ≈ 4.43% < 5%` of total oracle T-gates), still a small minority. Witnessed by `Papers.arxiv_2605_27443.formalization_note_mcx_tgate_double_count`.
2. **`r = 3` execution depth exponent typo (`main.tex:500`, `arXiv:2605.27443`)**:
   The prose on `main.tex:500` states the `r = 3` critical depth as `1.46 × 2⁷⁸`, whereas Table 6 (`main.tex:488`) and the Conclusion (`main.tex:527`) both report `1.46 × 2⁷⁷`. Direct evaluation of `15,279 · (π/4) · 2⁶⁴` yields `≈ 1.4649 × 2⁷⁷ < 1.46 × 2⁷⁸`, confirming Table 6 and the Conclusion. Witnessed by `Papers.arxiv_2605_27443.formalization_note_r3_depth_exponent`.
3. **Table 5 `r = 3` SWAP overhead carryover (`main.tex:450-451`, `arXiv:2605.27443`)**:
   In Table 5 (`Grover_resource`), both the `r = 2` and `r = 3` rows add the same SWAP overhead `COST* - COST = 61,212 = 3 × 20,404` (and `TOTAL - (NOT + CNOT + CCNOT + 1) = 20,404`), whereas six parallel GFSPX / `GFSPX⁻¹` instances (`r = 3`) contain at least `6 × 5,097 = 30,582` cipher SWAP gates (`3 × 30,582 = 91,746`, raising `COST*` to at least `288,518` and SWAP-inclusive Grover total cost from `1.30 × 2¹⁵⁹` to `≈ 1.43 × 2¹⁵⁹`). As proved in `Papers.arxiv_2605_27443.gfspx_below_nist_level1` and `Papers.arxiv_2605_27443.formalization_note_r3_swap_carryover`, GFSPX remains strictly below the NIST Level 1 threshold `2¹⁷⁰` even with all `30,582` SWAPs included.
4. **Synthesized adder & `S⁻¹` circuit notes**:
   Our explicit general `n ≥ 3` modulo-`2ⁿ` Cuccaro ripple-carry adder `Papers.arxiv_2605_27443.cuccaroModAdder` achieves `(2n - 6, 5n - 8, 2n - 3, 0)` gates (`72 ≤ 73` CNOTs at `n = 16`), saving 1 CNOT per adder call (`80` CNOTs across 20 rounds: `11,230 ≤ 11,310`, `COST = 32,418 ≤ 32,498`, `COST♠ = 47,709 ≤ 47,789`, witnessed by `Papers.arxiv_2605_27443.synthesized_le_table3`); Table 3's exact `5n - 7 = 73` budget is verified alongside it in `Papers.arxiv_2605_27443.table3_full_verification`. For the inverse PRESENT `S`-box (`S⁻¹`, unused by forward GFSPX encryption), our executable `sboxInvCircuit` is realized as `sboxCircuit.reverse` with `(2, 5, 4, 2)` gates, while Table 3's `F₂⁻¹` row (`32, 48, 32, 48` from `(4, 2, 4, 3)` per `S⁻¹`) is also verified in `table3_full_verification`.
