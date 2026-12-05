# A Polylogarithmic-Depth Quantum Multiplier (`arXiv:2604.09847v1`)

Lean 4 formalization of Fred Sun and Anton Borissov, *"A Polylogarithmic-Depth Quantum Multiplier"*
(`main.tex:38`; listed on arXiv metadata as *"A Logarithmic-Depth Quantum Multiplier"*),
`arXiv:2604.09847v1`. Every definition, submodule, correctness theorem, resource bound, asymptotic
`O(·)` bound, and Clifford+$T$ compilation is proved without `sorry` strictly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of `Cslib.Quantum` (`CslibFrontier`).

## Source & Attribution

- **Title**: *A Polylogarithmic-Depth Quantum Multiplier* (arXiv metadata title: *A Logarithmic-Depth Quantum Multiplier*)
- **Author(s)**: Fred Sun, Anton Borissov
- **Copyright**: Copyright © 2026 Fred Sun, Anton Borissov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.09847 (`arXiv:2604.09847v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The formalization models reversible `{CNOT, Toffoli}` layered circuits (`LayeredCircuit`) and
compiles them into exact, zero-ancilla Clifford+$T$ circuits (`CliffordTCircuit` over
`{H, CNOT, T, T†}` with `T`-depth `3` and `7` `T`-gates per Toffoli) whose unitary semantics live
directly in `Cslib.Quantum.Qubits` (`Cslib.Quantum.Circuit.eval`, `Cslib.Quantum.ket`,
`Cslib.Quantum.Gate.{hadamard, cnot, phaseT}`).

Key formalized results include:

- **Section 2.1 (Partial products & partial sums)**: binary-tree recurrence (`partialSum_recurrence`),
  bit-length bounds (`partialSum_lt`, `rangePartialSum_lt`), and root product identity
  (`partialSum_root_eq_mul`, `rangePartialSum_full_eq_mul`).
- **Section 2.2 (Algorithm 1, `fast_copy` & Claim 1)**: `claim_fast_copy` proving `n` copies of an
  `n`-qubit register in exact depth `⌈log₂ n⌉`, `0` Toffoli depth, and `n(n - 1)` `CNOT` gates,
  plus `fastCopy_depth_isBigO` (`O(log n)`).
- **Section 2.3 (Algorithm 2, `partial_products`)**: `partialProductsCircuit_exec` and
  `partialProductsCircuit_counts` proving parallel partial-product generation in depth `1`,
  Toffoli depth `1`, and `n²` Toffoli gates.
- **Section 2.4 (Modified Draper QCLA & `parallel_adder_tree`)**: self-contained out-of-place
  Draper QCLA (`QCLA.lean`, `PrefixTree.lean`, `PrefixTreeExec.lean`), three-stage modified adder
  (`CarryProp.lean`, `ModifiedAdder.lean`), static Pool C wire allocation fitting inside
  `[4n, 2n + 2n²)` for every `n ≥ 2` (`scratch_end_le`), exact correctness
  (`parallelAdderTree_exec`), and exact Table 3 / Section 2.4.4 bounds
  (`parallelAdderTree_toffoliCount_le`, `parallelAdderTree_gateCount_le`,
  `parallelAdderTreeForward_depth_le`, `parallelAdderTreeForward_toffoliDepth_le`,
  `parallelAdderTree_depth_le`, `parallelAdderTree_toffoliDepth_le`).
- **Section 3 (Algorithm 3 & Claim 2)**: `claim_fast_quantum_multiplication` and
  `claim_fast_quantum_multiplication_superposition` proving exact multiplication on computational
  basis states and arbitrary quantum superpositions in both `{CNOT, Toffoli}` and Clifford+$T$
  models, with `3n² - 2n` clean ancillas, exact Table 2/3 Toffoli (`≤ 12n² - n⌈log₂ n⌉`),
  `T`-count (`≤ 84n² - 7n⌈log₂ n⌉`), and gate (`≤ 26n² + 2n⌈log₂ n⌉`) bounds, `O(log² n)`
  circuit depth / Toffoli depth / `T`-depth (`Asymptotics.IsBigO`), and a concrete 4-bit ground
  witness (`fastQuantumMultiplier_witness_4bit`: `11 * 13 = 143` on `56` qubits).

## Formalization Map

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2604_09847` |
| :--- | :--- |
| Sec. 2.1, Eq. (3)–(4) (`L286-306`) | `partialProd`, `rangePartialSum`, `partialSum`, `partialSum_lt`, `rangePartialSum_full_eq_mul`, `partialSum_root_eq_mul` |
| Sec. 2.2, Algorithm 1 (`L462-490`) & Claim 1 (`L494-496`) | `fastCopyCircuit`, `fastCopyCircuit_exec`, `claim_fast_copy`, `fastCopy_depth_isBigO` |
| Sec. 2.3, `conditional_copy` & Algorithm 2 (`L581-681`) | `conditionalCopyLayer`, `partialProductsCircuit`, `partialProductsCircuit_valid`, `partialProductsCircuit_counts`, `partialProductsCircuit_exec` |
| Sec. 2.4, Eq. (9) (`L734`) & Draper QCLA (`Draper2004`) | `partialSum_recurrence`, `draperPrefixCircuit`, `draperPrefixCircuit_exec`, `qclaCircuit`, `qclaCircuit_exec`, `qclaCircuit_depth_le`, `qclaCircuit_toffoliCount_le`, `qclaCircuit_gateCount_le` |
| Sec. 2.4.1, Modified adder stages (`L770-920`) | `suffixCopyLayer`, `carryPropCircuit`, `carryPropCircuit_exec`, `modifiedAdderStage12`, `modifiedAdderStage3`, `modifiedAdderCircuit`, `modifiedAdderCircuit_exec` |
| Sec. 2.4.2–2.4.4, `parallel_adder_tree`, Pool C `< 2n²`, & Table 3 (`L972-1117, 1268-1283`) | `scratch_end_le`, `parallelAdderTreeForward`, `parallelAdderTree`, `parallelAdderTree_valid`, `parallelAdderTree_exec`, `parallelAdderTreeForward_depth_le`, `parallelAdderTreeForward_toffoliDepth_le`, `parallelAdderTree_depth_le`, `parallelAdderTree_toffoliDepth_le`, `parallelAdderTree_toffoliCount_le`, `parallelAdderTree_gateCount_le` |
| Sec. 3, Algorithm 3 (`L1172-1198`), Claim 2 (`L1201-1203`), & Table 2–3 (`L118-174, 1268-1283`) | `fastQuantumMultiplier`, `fastQuantumMultiplierCliffordT`, `fastQuantumMultiplier_valid`, `fastQuantumMultiplierCliffordT_valid`, `fastQuantumMultiplier_exec`, `claim_fast_quantum_multiplication`, `claim_fast_quantum_multiplication_superposition`, `fastQuantumMultiplier_ancillaCount`, `fastQuantumMultiplier_depth_le`, `fastQuantumMultiplier_toffoliDepth_le`, `fastQuantumMultiplier_toffoliCount_le`, `fastQuantumMultiplier_gateCount_le`, `fastQuantumMultiplierCliffordT_tDepth_le`, `fastQuantumMultiplierCliffordT_tCount_le`, `fastQuantumMultiplierCliffordT_depth_le` |
| Abstract & Table 1 (`L49-51, 84-115`) | `fastQuantumMultiplier_depth_isBigO`, `fastQuantumMultiplier_toffoliDepth_isBigO`, `fastQuantumMultiplierCliffordT_tDepth_isBigO`, `fastQuantumMultiplierCliffordT_depth_isBigO`, `fastQuantumMultiplier_gateCount_isBigO`, `fastQuantumMultiplierCliffordT_tCount_isBigO`, `fastQuantumMultiplier_ancillaCount_isBigO` |
| Exact Clifford+$T$ Toffoli compilation (`Selinger2013`, `Amy2012`) | `toffoliCliffordT`, `compileCliffordT`, `compileCliffordT_valid`, `compileCliffordT_tDepth`, `compileCliffordT_tCount`, `compileCliffordT_depth`, `compileCliffordT_eval_ket`, `compileCliffordT_eval` |
| Concrete 4-bit ground witness (`11 * 13 = 143`) | `fastQuantumMultiplier_witness_4bit` |

## Formalization Notes

During formalization of `arXiv:2604.09847v1`, two local uncomputation details in the compiled
manuscript required adjustment to obtain exact clean-ancilla restoration; both are repairable
without altering the main theorem (**Claim 2**) or any asymptotic complexity bound, and each is
accompanied by a compiling witness proved strictly under standard Lean axioms.

1. **Section 2.4.2 (`main.tex:972-985`, concurrent adder-tree uncomputation):** The prose
   describes uncomputing level `d - 2` concurrently with computing level `d` starting at `d = 3`,
   relying on the assumption that earlier levels are no longer needed once level `d - 1` has been
   computed. However, uncomputing level `d - 1` at the following step requires the level-`d - 2`
   partial sums as unmodified control inputs; clearing level `d - 2` early leaves level `d - 1`
   nonzero. For `n = 8` (`x = 1`, `y = 1`),
   `Papers.arxiv_2604_09847.concurrentUncomputeInitState_n8_spec` verifies all standing
   preconditions of the adder tree, and `Papers.arxiv_2604_09847.concurrentUncompute_fails_n8`
   proves that running `concurrentUncomputeSchedule_n8` (`L₁ ; L₂ ; L₃ ; L₁† ; L₂†`) leaves bit
   `0` of `nodeReg 8 2 0` equal to `true` (`readReg final (nodeReg 8 2 0) ≠ 0`).
   - *Repair:* `Papers.arxiv_2604_09847.parallelAdderTree` runs the forward pass across levels
     `1, …, ⌈log₂ n⌉` followed by exact reverse uncomputation of intermediate levels
     `⌈log₂ n⌉ - 1, …, 1`. This fits statically inside the `< 2n²` Pool C workspace for every
     `n ≥ 2` (`scratch_end_le`), restores every ancilla qubit to `|0⟩` (`parallelAdderTree_exec`),
     achieves the exact Table 3 / Section 2.4.4 adder-tree Toffoli and gate counts
     (`≤ 10n² - n⌈log₂ n⌉` and `≤ 16n² + 2n⌈log₂ n⌉`) and Table 2/3 overall counts
     (`≤ 12n² - n⌈log₂ n⌉` and `≤ 26n² + 2n⌈log₂ n⌉`), matches Table 3 / Section 2.4.4 on
     forward depth/Toffoli depth (`≤ 3k² + 13k + 18` and `≤ 3k² + 7k + 12`), and achieves
     `≤ 6k² + 16k + 1` full adder-tree depth (`≤ 6k² + 20k + 3` overall) and `≤ 6k² + 4k` full
     adder-tree Toffoli depth (`≤ 6k² + 4k + 2` overall, `≤ 18k² + 12k + 6` Clifford+$T$
     `T`-depth), preserving the `O(log² n)` depth and `T`-depth of Claim 2.

2. **Section 3, Step 3 prose (`main.tex:1223`, uncomputing `fast_copy`):** The narrative in Step 3
   states that Algorithm 1 (`fast_copy`) can be uncomputed by applying Algorithm 1 again in the
   same forward order, whereas Algorithm 3 (`main.tex:1185`, `uncompute fast_copy`) and Step 7
   (`main.tex:1253`, inverse of `fast_copy`) specify the inverse circuit. Because later rounds of
   `fast_copy` read registers populated by earlier rounds, forward self-composition fails for
   `n ≥ 4`: `Papers.arxiv_2604_09847.fastCopy_self_compose_ne_zero_n4` proves that on `n = 4`
   with `x = 1`, `fastCopyCircuit ++ fastCopyCircuit` leaves bit `0` of copy register `3`
   (wire `12`) equal to `true`.
   - *Repair:* Both Step 3 and Step 7 of `Papers.arxiv_2604_09847.fastQuantumMultiplier` use
     `(step1FastCopy n).rev`, which reverses layer order and restores all copied ancillas to `|0⟩`
     (`LayeredCircuit.Valid.exec_rev_exec`).

## Modeling Notes

- **Algorithm 1 loop upper bound (`main.tex:475`):** The pseudocode prints `t = 0 to ⌈log n⌉`,
  while the accompanying proof (`main.tex:499`) and Table 3 (`main.tex:1271`) use `⌈log₂ n⌉`
  doubling rounds (`t = 0, …, ⌈log₂ n⌉ - 1`), which `fastCopyCircuit` implements.
- **`suffix_copying` in a static wire model (`main.tex:807-810, 1077`):** Rather than dynamically
  aliasing input and output wires across levels, `modifiedAdderStage12` implements
  `suffix_copying` via a single parallel `CNOT` layer (`suffixCopyLayer`) composed in parallel
  (`LayeredCircuit.parTwo`) with `overlapping_sum`. This adds `0` depth and `0` Toffoli depth,
  keeps all input registers completely immutable, and stays strictly within the Table 3 /
  Section 2.4.4 gate count bound `16n² + 2n⌈log₂ n⌉`.
- **Register order in Claim 2 (`main.tex:1202, 1255`):** Claim 2 and Step 7 write the output ket as
  `|y⟩|x⟩|xy⟩`, whereas Algorithm 3's output specification (`main.tex:1197`) and Eq. (6)
  (`main.tex:319`) write `|x⟩|y⟩|xy⟩`; our `multiplierFinalState` follows Algorithm 3 and Eq. (6).

## Module Structure

- `Papers/arxiv_2604_09847.lean`: public umbrella exporting all 12 submodules.
- `Papers/arxiv_2604_09847/Circuits.lean`: layered `{CNOT, Toffoli}` circuits and `Cslib.Quantum`
  unitary semantics.
- `Papers/arxiv_2604_09847/CliffordT.lean`: zero-ancilla `T`-depth-`3` Clifford+$T$ compilation.
- `Papers/arxiv_2604_09847/FastCopy.lean`: Section 2.1 arithmetic, Algorithm 1 (`fast_copy`),
  Claim 1, `fastCopy_self_compose_ne_zero_n4`, and Algorithm 2 (`partial_products`).
- `Papers/arxiv_2604_09847/PrefixTree.lean`, `PrefixTreeExec.lean`, `QCLA.lean`: out-of-place
  Draper quantum carry-lookahead adder.
- `Papers/arxiv_2604_09847/CarryProp.lean`, `ModifiedAdder.lean`: three-stage modified adder.
- `Papers/arxiv_2604_09847/AdderTreeLayout.lean`, `AdderTree.lean`: binary adder tree geometry,
  Pool C layout, correctness, and Table 3 / Section 2.4.4 bounds.
- `Papers/arxiv_2604_09847/ConcurrentUncompute.lean`: Section 2.4.2 concurrent-uncomputation
  witness (`concurrentUncompute_fails_n8`).
- `Papers/arxiv_2604_09847/Multiplier.lean`: Algorithm 3, Claim 2, superposition linearity, exact
  Table 2/3 bounds, `IsBigO` bounds, and 4-bit ground witness.
