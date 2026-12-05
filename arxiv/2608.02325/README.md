# Learnable Yet Not Simulable: A Quantum Resource Theory of Learning Models (`arXiv:2608.02325`)

This directory contains a complete Lean 4 (`v4.36.0`) formalization of the mathematical
definitions, theorems, lemmas, and remarks in Xinbiao Wang, Yuxuan Du, and Dacheng Tao,
*"Learnable yet not simulable: a quantum resource theory of learning models"*
(`arXiv:2608.02325`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Learnable yet not simulable: a quantum resource theory of learning models*
- **Author(s)**: Xinbiao Wang, Yuxuan Du, Dacheng Tao
- **Copyright**: Copyright © 2026 Xinbiao Wang, Yuxuan Du, Dacheng Tao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.02325 (`arXiv:2608.02325`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results (1:1 Map with `main.tex`)

All public declarations live inside `namespace Papers.arxiv_2608_02325` and are re-exported
through `Papers/arxiv_2608_02325.lean`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Eq. (1) (`eq:target_function_set`, L232–234) | `ParamCircuit`, `heisenbergObs`, `targetFn`, `targetFunctionClass` | `Defs.lean` |
| Eq. (2) (`eq:prediction_error`, L239–241) | `expectedRisk`, `secondMoment` | `Defs.lean` |
| Eq. (3) (`eq:f_x_tri_expansion`, L247–250) | `FreqMode`, `FreqVec`, `trigBasis`, `modeOp`, `modeCoeff`, `targetFn_eq_sum_modeCoeff`, `parseval_trigPoly` | `Defs.lean` |
| Eq. (4) (`eq:SSE`, L254–257) | `renyiEntropy`, `modeWeight`, `modeEntropy`, `dse` | `RenyiEntropy.lean`, `Defs.lean` |
| Eq. (5) (`eq:dse_circuit`, L273–275) | `boundedDSEClass`, `ose` | `Defs.lean` |
| **Theorem 1** (`lem:ose_upper_bound`, L261–264) | `theorem_ose_upper_bound_pauli`, `theorem_ose_upper_bound`, `dse_nonneg`, `dse_precompose_fixed`, `sSup_dse_le_mul_logb_three`, `exists_ose_eq_d_of_pauli`, `exists_ose_ge_linear_of_traceless`, `ose_identity_eq_zero`, `witness_theorem_ose_upper_bound` | `Defs.lean`, `ResourceTheory.lean` |
| **Lemma 1** (`mt:thm:general_ML_complexity`, Eq. (6), L282–295) | `lemma_sample_complexity_upper_bound`, `lemma_sample_complexity_lower_bound`, `lemma_general_ML_complexity`, `exists_hard_circuit_family`, `witness_lemma_general_ML_complexity` | `HardCircuitFamily.lean`, `SampleComplexityUpper.lean`, `SampleComplexityLower.lean` |
| Quantum mode sampler (L302–304) | `PauliDecomposition`, `modeSamplerUnitary`, `modeSamplerUnitary_good_amp`, `ampAmpIterate`, `quantum_mode_sampler_complexity` | `QuantumSampler.lean` |
| Eq. (7) (`eq:kernel_ML`, L305–311) | `partialTrigKernel`, `kernelSurrogate`, `empModeCoeff`, `expectedRisk_kernelSurrogate`, `expected_risk_kernelSurrogate_le` | `SurrogateBound.lean` |
| **Theorem 2** (`mt:thm:prediction_error_bound`, L314–316) & Remark (L321) | `heavyModes`, `theorem_prediction_error_bound`, `trivial_zero_surrogate_risk`, `witness_theorem_prediction_error_bound` | `SurrogateBound.lean` |
| **Theorem 3** (`coro:hardness_classical_simulat`, L342–346) | `InterleavedCircuitDesc`, `encInterleavedCircuitDesc`, `bqpToLowDSEDesc0`, `bqpToLowDSEDesc1`, `ClassicalLowDSESimulator`, `TrigLowDSESimulator`, `theorem_hardness_classical_simulation`, `theorem_hardness_classical_simulation_continuous`, `kernelSurrogate_lipschitz`, `witness_bqp_low_dse_embedding` | `ClassicalHardness.lean` |

## Upstream Libraries Reused

- **Mathlib**: unitary matrices (`Matrix.unitaryGroup`), Haar/Lebesgue integration, product
  measures (`MeasureTheory.Measure.pi`), Euclidean space (`EuclideanSpace`), polynomials,
  trigonometric bounds, and finite combinatorics.
- **TauCeti**: uniform probability measure on intervals (`TauCeti.Probability.uniformMeasure`).
- **Cslib / CslibFrontier**: quantum states, computational basis, measurement probabilities,
  Pauli matrices, Hadamard/NOT/CNOT/Toffoli gate codes and circuits (`Cslib.Quantum.*`),
  uniform circuit families (`Cslib.Quantum.UniformCircuitFamily`), complexity classes
  `Cslib.Complexity.BQP` and `Cslib.Complexity.BPP`, multi-tape polynomial-time computability
  (`Turing.MultiTapeTM.ComputableInPolyTime`), and finite-PMF entropy, KL divergence, and
  Fano's inequality (`Cslib.Probability.PMF.*`).

## Formalization Notes

1. **Non-identity / traceless observable condition in Theorem 1 (`lem:ose_upper_bound`, `main.tex:261–264`, `arXiv:2608.02325`)**:
   The informal statement of Theorem 1 asserts $d \lesssim \max_{\bx, U \in \mathsf{Arc}(N, d)}
   \mathfrak{M}_{\mathrm{ose}}^{(\alpha)}[O(\bx; U)]$ for $d \le N$ without explicitly excluding
   the identity observable $O = I^{\otimes N}$. When $O = I^{\otimes N}$, unitarity yields
   $U(\bx)^\dagger I^{\otimes N} U(\bx) = I^{\otimes N}$, whose operator stabilizer entropy is
   identically $0$ for every $d$ and every circuit $U \in \mathsf{Arc}(N, d)$; this boundary case
   is verified in `Papers.arxiv_2608_02325.ose_identity_eq_zero`. Theorem 1 is formalized in
   full under the natural non-degeneracy hypothesis in both `theorem_ose_upper_bound_pauli`
   (exact $\mathfrak{M}_{\mathrm{ose}}^{(\alpha)} = d$ for any non-identity Pauli $P_0 \ne I^{\otimes N}$)
   and `theorem_ose_upper_bound` (linear lower bound $\frac{\log_2(4/3)}{2} d$ for every nonzero
   traceless Hermitian observable $O$).
2. **Frequency-register size of the quantum mode sampler (`main.tex:303–304`, `arXiv:2608.02325`)**:
   The informal description states a $(N + d + \lceil \log q \rceil)$-qubit circuit preparing
   $|\psi_{\mathsf q}\rangle = \sum_{\bomega \in \Lambda} \bm{s}_{\bomega} \sqrt{\mathrm{p}(\bomega)} |\bomega\rangle$
   over the $3^d$ orthogonal frequency labels $\Lambda = \{-1, 0, 1\}^d$. Since $2^d < 3^d$ for
   $d \ge 1$, representing $3^d$ mutually orthogonal basis states requires a frequency register of
   dimension at least $3^d$ (such as $d$ qutrits or $2d$ qubits). In `QuantumSampler.lean`, we
   embed $\Lambda$ injectively into a $2d$-qubit frequency register (`embedFreqVec`, $2$ qubits
   per tunable rotation), preserving the exact amplitude distribution and the expected gate-count
   bound $\mathcal{O}((qN + G) m_f \|\bm a\|_1 / \sqrt{\nu_f})$.
3. **Self-contained proofs**:
   The staged preprint source (`main.tex`) defers full proofs to a separate Supplementary
   Information document not bundled in the arXiv source archive. All proofs of Theorem 1,
   Lemma 1 (both covering-number Bernstein upper bound and Gilbert–Varshamov + conditional Fano
   lower bound), Theorem 2 (coherent mode sampler, amplitude amplification, mode coverage, and
   Eq. (7) kernel surrogate risk), and Theorem 3 (both arbitrary-hypothesis $d = 0$ and
   continuous $d \ge 1$ trigonometric-surrogate $\mathsf{BQP} \subseteq \mathsf{BPP}$ reductions)
   are constructed and fully verified in Lean 4 under standard Lean axioms.
