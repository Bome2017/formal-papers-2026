# Efficient Classical Simulation of Heuristic Peaked Quantum Circuits (`arXiv:2604.21908`)

Lean 4 (`v4.36.0`) formalization of the mathematical and algorithmic foundations of
David Kremer and Nicolas Dupuis,
*"Efficient Classical Simulation of Heuristic Peaked Quantum Circuits"* (`arXiv:2604.21908v1`, 2026).

All formalized definitions and theorems are proved unconditionally under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom or external
megatheorem axioms. Because `arXiv:2604.21908` is an algorithmic and experimental preprint without
formal theorem environments, this formalization proves the mathematical definitions, algebraic
identities, locality and batch-independence theorems, well-founded termination and completeness
guarantees, strict-vs.-relaxed separation, exact conditional MPS sampling identities, and peak
recovery stability bounds across Sections 1–2, Algorithm 1, Section 3.2, Section 4, and
Appendices A.1–A.3; the empirical GPU timing benchmarks and 56-qubit Nvidia A100 experimental
histograms in Section 3 (Figs. 3–4) are numerical observations outside formal proof scope.

## Source & Attribution

- **Title**: *Efficient Classical Simulation of Heuristic Peaked Quantum Circuits*
- **Author(s)**: David Kremer, Nicolas Dupuis
- **Copyright**: Copyright © 2026 David Kremer, Nicolas Dupuis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.21908 (`arXiv:2604.21908v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2604_21908` and are re-exported from
`Papers/arxiv_2604_21908.lean`.

| Module | Mathematical Content |
| :--- | :--- |
| `Papers/arxiv_2604_21908/Defs.lean` | All-zero ket `allZeroKet`, SWAP gates (`swapGate`, `placedSwap`, `adjSwap`), qubit permutation unitaries `permOp`, wire reindexing `reindexCircuit`, mirror adjoints `daggerCircuit`, linear connectivity `IsLinearCircuit`, and exact constructive transpilation `transpileLinear`. |
| `Papers/arxiv_2604_21908/TensorNetwork.lean` | Genuine 1D `MPS` and `MPO` structures, contraction semantics (`MPS.toState`, `MPO.toMatrix`), tensor element count `MPO.tensorElements`, `MPO.id`/`MPO.mul`/`MPO.applyToZero`, bipartite matricization, singular-value unitary invariance, `cutSingVal`, `opSchmidtRank`, `epsBondDim`, exact Frobenius SVD truncation identities (`cutTruncate`, `cutCompressEps`), and the MPO bond-dimension lower bound. |
| `Papers/arxiv_2604_21908/SwapLocality.lean` | Cut-preserving permutation invariance, strict single-bond locality of `applySwapSide` (`left`, `right`, `both`), batch independence of non-overlapping even/odd swaps (`applyBatchChoice`, `cutSingVal_applyBatchChoice`), exact operator Schmidt rank of qubit permutations (`opSchmidtRank_permOp = 4 ^ crossingCount`), and exponential `4 ^ k` inflation for `halfShift`. |
| `Papers/arxiv_2604_21908/Unswapping.lean` | Well-founded greedy unswapping (`greedyUnswap`), exact Eq. (1) decomposition `M = P_L M̃ P_R`, local irreducibility, exact completeness on every pure permutation at `ε = 0` (`greedyUnswap_permOp_eq_one`), necessity of `.both`-side swaps (`both_side_necessary_rev3`), Appendix A.1 parallel 6-phase unswapping (`parallelUnswap`), and Section 2.2.3 rewiring identities (`rewire_identity`, `rewire_transpile_identity`, `rewire_apply_allZeroKet`). |
| `Papers/arxiv_2604_21908/RelaxedMode.lean` | Appendix A.2 strict vs. relaxed ("equal") acceptance separation via `czPairs4 = CZ(0, 3) · CZ(1, 2)`: strict greedy unswapping is trapped at bond dimensions `(2, 4, 2)` (`strict_stuck_czPairs4`), while a 2-step bond-preserving path escapes to `(2, 1, 2)` (`relaxed_escapes_czPairs4`). |
| `Papers/arxiv_2604_21908/Contraction.lean` | Full well-founded Algorithm 1 contraction loop (`runContraction`) across greedy/parallel unswapping and alternating/adaptive (Appendix A.3) side selection, exact and permutation-obfuscated mirror cancellation (`mirror_iterate_center_eq_one`, `obfuscated_mirror_exact_cancellation`), Frobenius-to-statevector and statistical-distance peak recovery stability (`dist_measure_le_norm_sub`, `peak_recovery_stability`), exact left-to-right MPS conditional sampling and right-environment contraction (`sequentialSamplePMF_eq_measure`, `mpsPrefixWeight_eq`), and an end-to-end 3-qubit witness (`witness_peaked_obfuscated_mirror_pipeline`). |

## Source Correspondence

Mapped against `main.tex` (`arXiv:2604.21908v1`):

| Source Section / Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2604_21908` |
| :--- | :--- |
| §1 (lines 43–45): Peaked circuits & MPS/MPO tensor networks | `IsPeakedCircuit`, `IsPeakedWithGap`, `MPS`, `MPO`, `MPS.toState`, `MPO.toMatrix`, `opSchmidtRank_le_mpo_bondDim` |
| §1 (line 45): Artificial bond-dimension inflation from qubit permutations | `opSchmidtRank_permOp`, `opSchmidtRank_permOp_eq_one_iff`, `opSchmidtRank_halfShift` (`4 ^ k`) |
| §1 (lines 47–53), §4 (line 257): Mirror $UU^\dagger$ & permutation-obfuscated mirror cancellation | `matrix_append_daggerCircuit`, `mirror_absorb_exact_cancel`, `mirror_iterate_center_eq_one`, `obfuscated_mirror_exact_cancellation` |
| §2.1 (lines 67–69), Alg. 1 (lines 120–122): Linear transpilation & midpoint splitting | `IsLinearCircuit`, `transpileLinear`, `isLinearCircuit_transpileLinear`, `matrix_transpileLinear`, `MPO.id_toMatrix`, `initContraction`, `initContraction_isLinear`, `initContraction_evalState` |
| §2.2.1 (lines 163–165), Alg. 1 (lines 125–129): Gate absorption & SVD compression with cutoff $\epsilon$ | `absorbLeftGate`, `absorbRightGate`, `absorbAlternatingStep`, `cutSingVal`, `epsBondDim`, `cutTruncate`, `cutCompressEps`, `frobenius_norm_sub_cutTruncate_sq`, `frobenius_norm_sub_cutCompressEps_sq`, `cutCompressEps_zero` |
| §2.2.2 (lines 169–177), Eq. (1), Alg. 1 (lines 131–147): Greedy unswapping, swap locality & Eq. (1) $M = P_L \tilde{M} P_R$ | `applySwapSide`, `cutSingVal_applySwapSide_ne`, `epsBondDim_applySwapSide_ne`, `greedyUnswap`, `greedyUnswap_decomp`, `totalEpsBondDim_greedyUnswap_le`, `greedyUnswap_irreducible`, `greedyUnswap_permOp_eq_one`, `both_side_necessary_rev3` |
| §2.2.3 (lines 182–189), Alg. 1 (lines 149–152): Rewiring & linear re-transpilation | `reindexCircuit`, `matrix_reindexCircuit`, `rewire_identity`, `rewire_transpile_identity`, `rewire_apply_allZeroKet`, `unswapAndRewireStep_evalState`, `unswapAndRewireLinearStep_evalState`, `unswapAndRewireLinearStep_isLinear` |
| Alg. 1 (lines 123–155): Complete iterative contraction pipeline | `runContractionLoop`, `runContraction`, `runContraction_evalState`, `runContraction_measure_eq`, `MPO.applyToZero_toState`, `witness_peaked_obfuscated_mirror_pipeline` |
| §2.3 (line 195): Exact left-to-right MPS conditional sampling | `prefixWeight`, `condBitProb`, `sequentialSampleProb`, `sequentialSamplePMF`, `sequentialSampleProb_eq_born`, `sequentialSamplePMF_eq_measure`, `mpsRightEnv`, `mpsPrefixWeight_eq` |
| §3.2 (lines 241–243): SVD cutoff error propagation & peak recovery stability | `norm_mulVec_allZero_le_frobenius`, `norm_sub_mulVec_allZero_le_frobenius`, `dist_measure_le_norm_sub`, `peak_recovery_stability` |
| App. A.1 (lines 297–305): Parallel even/odd 6-phase swap selection & batch independence | `evenBonds`, `oddBonds`, `isNonOverlapping_evenBonds`, `isNonOverlapping_oddBonds`, `applyBatchChoice`, `cutSingVal_applyBatchChoice`, `epsBondDim_applyBatchChoice`, `parallelBatchStep`, `parallelSixPhaseStep`, `parallelUnswap`, `parallelUnswap_decomp_and_irreducible`, `parallelUnswap_permOp_eq_one` |
| App. A.2 (lines 306–310): Strict vs. relaxed ("equal") mode separation | `czPairs4`, `strict_stuck_czPairs4`, `relaxed_escapes_czPairs4` |
| App. A.3 (lines 311–315): Adaptive side selection | `SideSelection.adaptive`, `absorbAdaptiveStep`, `absorbAdaptiveStep_evalState`, `runContraction_evalState` |

## Upstream Libraries Reused

This formalization builds directly on canonical types and theorems from upstream libraries:

- **`CslibFrontier.Computability.Circuit.Quantum.{Basic,Parallel}` & `CslibFrontier.Computability.Circuit.Frontier.Quantum.WireNetwork.ActiveSplit`**: `Qubits`, `Gate`, `PlacedGate`, `Circuit`, `Circuit.matrix`, `Circuit.eval`, `Circuit.run`, `Circuit.measure`, `PlacedGate.mapWires`, `Circuit.mapWires`, `Gate.hadamard`, `Gate.not`, `Gate.cnot`, `Gate.ofPerm`, and `TwoLocal`.
- **`CslibFrontier.Foundations.Quantum.Measurement.{Basic,Overlap}`**: `ket`, `measureProb`, `measure`, and `abs_measureProb_sub_le_norm_sub`.
- **`Cslib.Probability.StatisticalDistance`**: scoped `MetricSpace (PMF α)` (`dist_eq`) for total variation / statistical distance between measurement distributions.
- **`Mathlib.Analysis.InnerProductSpace.SingularValues` & `Mathlib.Analysis.Matrix.Normed`**: `LinearMap.singularValues`, `LinearMap.singularValueDecomposition`, Frobenius matrix norm (`Matrix.Norms.Frobenius`), and `Matrix.rank`.

## Formalization Notes

- **Rewiring orientation and outer permutation tracking (Algorithm 1 lines 150–151, Section 2.2.3):** Algorithm 1 describes rewiring concisely as *"Reindex qubits of $C_L$ according to $P_L$"* and *"Reindex qubits of $C_R$ according to $P_R$"* without writing out the inverse orientation on the left half or the residual outer permutation $P_L$ left at the circuit output. Under the standard action $P_\pi \lvert x \rangle = \lvert x \circ \pi^{-1} \rangle$, conjugation satisfies $C_L P_{\pi_L} = P_{\pi_L} \cdot \mathrm{reindex}(\pi_L^{-1}, C_L)$ and $P_{\pi_R} C_R = \mathrm{reindex}(\pi_R, C_R) \cdot P_{\pi_R}$. Acting on $\lvert 0 \rangle^{\otimes N}$, the trailing permutation $P_{\pi_R}$ fixes $\lvert 0 \rangle^{\otimes N}$ identically (`permOp_mulVec_allZero`), while $P_{\pi_L}$ composes into the tracked output permutation `ContractionState.outPerm` (`rewire_identity`, `rewire_apply_allZeroKet`, `unswapAndRewireStep_evalState`).
- **Separation of exact operator dynamics and SVD truncation error (Algorithm 1 lines 125–129, Section 3.2):** Algorithm 1 compresses the central MPO after absorption and candidate swaps using an SVD cutoff $\epsilon$ and bond cap $\chi_{\max}$. In this formalization, the 1D `MPS`/`MPO` structures, exact Frobenius cut-SVD truncation bounds (`cutTruncate`, `cutCompressEps`, `frobenius_norm_sub_cutTruncate_sq`, `frobenius_norm_sub_cutCompressEps_sq`), and MPO bond-dimension lower bound (`opSchmidtRank_le_mpo_bondDim`) are established in `TensorNetwork.lean`, while the well-founded contraction loop `runContraction` tracks the exact central linear operator with cutoff-indexed bond-dimension scores `epsBondDim M ε j` and `totalEpsBondDim M ε`. Error propagation from Frobenius operator truncation error to statevector distance and peak measurement probability is proved in `norm_sub_mulVec_allZero_le_frobenius`, `dist_measure_le_norm_sub`, and `peak_recovery_stability`.
- **Well-founded termination without fuel (Algorithm 1 lines 123–153):** Algorithm 1 strips transpilation SWAPs before reindexing and re-transpiling (lines 149–152). Modeling the iterative loop on the remaining logical gate lists via `unswapAndRewireStep` preserves exact gate count (`reindexCircuit_length`), yielding clean well-founded termination on `leftCircuit.length + rightCircuit.length`, while re-transpilation (`unswapAndRewireLinearStep`) is separately verified to preserve exact semantics (`unswapAndRewireLinearStep_evalState`) and linear connectivity (`unswapAndRewireLinearStep_isLinear`).
