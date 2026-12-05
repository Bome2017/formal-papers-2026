# The Quantum Hamming Bound in Arbitrary Local Dimension (`arXiv:2606.22538v1`)

Lean 4 (`v4.36.0`) formalization of Yu-Xuan Zhang and Jing-Ling Chen, *"The Quantum Hamming Bound
in Arbitrary Local Dimension"* (`arXiv:2606.22538v1`). Every compiled theorem, corollary, and
supporting identity in the source preprint (`arXiv:2606.22538v1`) is proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem
axioms. In **Corollary 4**, the cited independent binary endpoint preprint (`arXiv:2606.15558`) is
passed explicitly as a `Prop` hypothesis
(`Papers.arxiv_2606_22538.BinaryQuantumHammingConjecture`) rather than assumed as an axiom.

## Source & Attribution

- **Title**: *The Quantum Hamming Bound in Arbitrary Local Dimension*
- **Author(s)**: Yu-Xuan Zhang, Jing-Ling Chen
- **Copyright**: Copyright © 2026 Yu-Xuan Zhang, Jing-Ling Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.22538v1 (`arXiv:2606.22538v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  `Papers.arxiv_2606_22538.BinaryQuantumHammingConjecture` — explicit `Prop` hypothesis for the
  independent binary (`q = 2`, `Q = 4`) finite-length quantum Hamming bound of Y.-X. Zhang and
  J.-L. Chen, *"Degeneracy Cannot Violate the Quantum Hamming Bound,"* `arXiv:2606.15558
  [quant-ph]` (2026), used only by Corollary 4
  (`Papers.arxiv_2606_22538.quantum_hamming_bound_arbitrary_dim`). Theorems 1, 2, and 3 are
  completely unconditional under standard Lean axioms.

## Main Results (1:1 Correspondence with the Source Preprint)

| Paper item (`arXiv:2606.22538v1`) | Lean declaration (`Papers.arxiv_2606_22538`) | Module |
| :--- | :--- | :--- |
| **Theorem 1** (Nonbinary quantum Hamming bound) | `nonbinary_quantum_hamming_bound` | `QutritClosure` |
| **Theorem 2** (High-alphabet half-gap, Eq. (5)) | `highAlphabet_halfGap`, `quantumHammingBound_of_four_le` | `HighAlphabet` |
| **Theorem 3** (Qutrit bridge estimate, Eqs. (7), (9)–(10)) | `qutrit_bridge_estimate`, `existsUnique_saddleRHS` | `QutritBridgeEstimate` |
| **Corollary 4** (Arbitrary local dimension) | `quantum_hamming_bound_arbitrary_dim` | `QutritClosure` |
| Eq. (2) (Krawtchouk polynomial & Lloyd sum) | `lloydSumInt`, `lloydSum`, `lloydSum_eq_krawtchouk` | `Defs` |
| Eq. (3) (Two-center Fourier inversion) | `twoCenter_fourier_inversion` | `HammingFourier` |
| Eq. (4) (Li–Xing LP reduction) | `liXing_lp_bound`, `quantumHammingBound_of_twoCenterRatio_le_one` | `QuantumLP` |
| Quantum Singleton bound | `quantum_singleton_bound`, `four_mul_t_add_one_le_card` | `QuantumLP` |
| Length monotonicity | `twoCenterRatio_le_of_le_n` | `TwoCenterJacobi` |
| Eq. (6) (High-alphabet endpoints) | `highAlphabet_endpoint_one`, `highAlphabet_endpoint_two` | `HighAlphabet` |
| Qutrit short range & `(1, 5)` endpoint | `qutrit_shortRange_hamming`, `qutrit_endpoint_one_five` | `QutritRanges` |
| Qutrit long range | `qutrit_longRange_halfGap`, `qutrit_longRange_hamming` | `QutritRanges` |
| Eq. (8) (Qutrit bridge filtered LP closure) | `qutrit_bridge_hamming` | `QutritClosure` |
| Non-degenerate witnesses (Theorems 1–3, Corollary 4) | `qutritShor9_witness`, `highAlphabet_halfGap_witness`, `qutrit_bridge_estimate_witness`, `binaryCSS4_witness` | `Witnesses` |

## Upstream Carriers Reused

All definitions are built directly on canonical upstream types and identities rather than paper-local
surrogates:

- **`PaperLib.InformationTheory.Coding.CSS`**: `Coding.QuditSpace`, `Coding.IsQuantumErrorDetecting`,
  `Coding.IsSupportedOnSites`, `Coding.cssQuantumCode`, `Coding.cssDistance`,
  `Coding.isExactQuditQuantumCode_cssQuantumCode`, and `Coding.isExactQuditQuantumCode_binaryCSS4`.
- **`TauCeti.InformationTheory.Coding.Krawtchouk`**: `TauCeti.krawtchouk`,
  `TauCeti.coeff_krawtchouk_generating`, `TauCeti.hammingBallVolume`, `TauCeti.hammingSphereVolume`,
  and `TauCeti.hammingBall`.
- **`PaperLib.InformationTheory.Coding.LinearProgrammingBound.RealKrawtchouk`**:
  `Real.krawtchoukEval` and `Real.krawtchoukEval_natCast`.
- **`PaperLib.InformationTheory.Coding.SpherePacking`**: Hamming-ball cardinality API.

## Module Structure

- `Papers/arxiv_2606_22538/Defs.lean`: exact quantum subspace codes (`IsExactQuantumSubspaceCode`),
  reindexing invariance, `BinaryQuantumHammingConjecture`, Lloyd sums, two-center ball intersections
  (`twoBallInter` and combinatorial characterization `card_inter_hammingBall_eq_twoBallInter`),
  `twoCenterRatio`, `qutritFilter`, `IsBridgeWindow`, `saddleRHS`, and `bridgePoly`.
- `Papers/arxiv_2606_22538/HammingFourier.lean`: generalized Weyl–Heisenberg shift-and-phase error
  basis on `Coding.QuditSpace (ZMod q) ι` and two-center Hamming Fourier inversion
  (`twoCenter_fourier_inversion`).
- `Papers/arxiv_2606_22538/QuantumLP.lean`: Shor–Laflamme–Rains quantum weight enumerators, quantum
  MacWilliams transform, quantum Singleton bound (`quantum_singleton_bound`), Li–Xing LP bound
  (`liXing_lp_bound`), and raw Lloyd-square reduction (`quantumHammingBound_of_twoCenterRatio_le_one`).
- `Papers/arxiv_2606_22538/TwoCenterJacobi.lean`: geometric-series ball-volume bounds, real-rooted
  Newton log-concavity of Krawtchouk polynomials, length monotonicity (`twoCenterRatio_le_of_le_n`),
  and finite-`t` Riccati comparison (`lloydSum_succ_s_ratio_of_riccati`, `riccatiU1_spec`).
- `Papers/arxiv_2606_22538/NodeEdge.lean` & `NodeEdgeBounds.lean`: exact node–edge decomposition of
  two-center ball intersections (`twoBallInter_succ_s_eq_sub`), parity-model domination, and global
  Option-A, tail, and split-charging ratio upper bounds (`twoBallInter_ratio_optA`,
  `twoBallInter_ratio_tail`, `twoBallInter_ratio_split`).
- `Papers/arxiv_2606_22538/HighAlphabet.lean`: critical `s = 1, 2` endpoint bounds, one-step
  separation comparison at `n = 4 * t + 1`, **Theorem 2** (`highAlphabet_halfGap`), and the `q ≥ 4`
  quantum Hamming bound (`quantumHammingBound_of_four_le`).
- `Papers/arxiv_2606_22538/QutritRanges.lean`: qutrit short range (`17 * n ≤ 72 * t`), exact
  `(t, n) = (1, 5)` endpoint, and qutrit long range (`84 * (n - 1) ≥ 373 * t`).
- `Papers/arxiv_2606_22538/QutritBridgeEstimate.lean`: existence/uniqueness of the saddle root on
  `[0, 1/5)`, noncentral hypergeometric Stein-tangent identity, Bernstein positivity certificates,
  exact small-`t` rational isolation, and **Theorem 3** (`qutrit_bridge_estimate`).
- `Papers/arxiv_2606_22538/QutritBridgeDiscrete.lean`, `QutritBridgeBucketsR2.lean`,
  `QutritBridgeBucketsR3.lean`, and `QutritBridgeBulk.lean`: qutrit bridge endpoint bounds, uniform
  bulk Riccati floor, 50 discrete separation checks, 20 split-charging bucket certificates, and the
  bulk ratio bound (`qutrit_bridge_bulk_ratio`).
- `Papers/arxiv_2606_22538/QutritClosure.lean`: dual Krawtchouk representation of the quadratically
  filtered LP polynomial, origin normalization, nonoverlapping and overlapping shell closures,
  **Theorem 1** (`nonbinary_quantum_hamming_bound`), and **Corollary 4**
  (`quantum_hamming_bound_arbitrary_dim`).
- `Papers/arxiv_2606_22538/Witnesses.lean`: concrete, unconditional, non-degenerate joint-hypothesis
  witnesses (`qutritShor9_witness`, `binaryCSS4_witness`, `highAlphabet_halfGap_witness`,
  `qutrit_bridge_estimate_witness`) for Theorems 1–3 and Corollary 4.
