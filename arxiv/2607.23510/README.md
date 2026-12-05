# Lossless Address Coding for Quantum Networks (`arXiv:2607.23510v1`)

Lean 4 formalization of Dick Maryopi, *Lossless Address Coding for Quantum Networks*
(`arXiv:2607.23510v1`).

## Source & Attribution

- **Title**: Lossless Address Coding for Quantum Networks
- **Author**: Dick Maryopi
- **Copyright**: Copyright © 2026 Dick Maryopi (retained under the Creative Commons license below)
- **Source**: [https://arxiv.org/abs/2607.23510](https://arxiv.org/abs/2607.23510)
  (`arXiv:2607.23510v1`); staged LaTeX source in `mainDoc.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (full legal text at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The licensed material is provided as-is and without warranties, as
  stated in Section 5 of the CC BY 4.0 license
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2607.23510/` and
  `Papers/arxiv-2607.23510.lean`, together with this `README.md`, are an
  AI-generated formalization adapted from the source preprint: mathematical definitions,
  observations, propositions, encoding procedures, and numerical evaluations have been translated
  into Lean 4 and verified on exact symbolic Hilbert-space and graph carriers. No endorsement by or
  affiliation with the original author or copyright holder is implied.

## Scope & Foundational Assumptions

- **Axioms**: Every declaration in `Papers.arxiv_2607_23510` is proved in Lean with standard
  axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no external
  `megatheorem`s, and no open-conjecture hypotheses.
- **Carriers**: Network topologies are modeled on `SimpleGraph V` (`TwoTierQuantumNetwork V J`);
  fixed-length multi-qubit spaces $\mathcal{H}^{\otimes \ell}$ and the bounded quantum bitstring
  Fock space $\mathcal{H}^{\oplus \ell_{\max}} = \bigoplus_{\ell=0}^{\ell_{\max}}
  \mathcal{H}^{\otimes \ell}$ are modeled as complex inner-product spaces `QubitSpace ℓ` and
  `BoundedFockSpace ℓ_max = EuclideanSpace ℂ (BoundedBitstring ℓ_max)`; prefix–suffix product
  spaces and direct sums of cluster spaces are modeled via `EuclideanSpace ℂ (I_p × I_s)` and
  `PiLp 2`; classical prefix-free codes and Shannon entropy bounds reuse
  `PaperLib.InformationTheory.Entropy.SourceCoding`.
- **Formalization notes**: No substantive adjustments were needed; see
  [Formalization Notes](#formalization-notes) below for minor source-paper display-equation
  clarifications.

## Formalization Notes

No substantive mathematical adjustments or extra hypotheses were required. Minor display-equation
typographical slips in `mainDoc.tex` — writing $\bigoplus_{j=0}^{n_{\mathrm{e}}}$ in Equation (21)
where cluster indices run over $j = 1, \dots, n_{\mathrm{e}}$, and writing
$|0\rangle\langle\varphi_{j,1}|$ in the displayed expansions of $S_1$ and $S_2$ in Section VI
immediately after specifying the prefix-free Huffman codeword $|h_1(\varphi_{1,1})\rangle = |1\rangle$ —
are transparent in context and formalized using the paper's cluster index type $J$ and prefix-free
codeword assignment $(|1\rangle, |01\rangle, |000\rangle, |001\rangle)$.

## Section-to-Module Map

Top-level umbrella: [`Papers/arxiv-2607.23510.lean`](Papers/arxiv_2607_23510/)
(`namespace Papers.arxiv_2607_23510`).

| Module | Source section (`mainDoc.tex`) | Main declarations |
|:--- |:--- |:--- |
| [`NetworkModel.lean`](Papers/arxiv_2607_23510/NetworkModel.lean) | Section II (System Model), Section III (Problem Formulation), Section IV-B.2 (Suffix Code), Figure 1 | `TwoTierQuantumNetwork`, `espNodes`, `userNodes`, `espSubgraph`, `userSubgraph`, `espNodes_union_userNodes`, `disjoint_espNodes_userNodes`, `card_espFinset_add_card_userFinset`, `clusterNodes`, `clusterSubgraph`, `iUnion_clusterNodes`, `pairwiseDisjoint_clusterNodes`, `existsUnique_cluster`, `clusterNodes_eq_insert_clusterUserNodes`, `intraClusterSuffix`, `hierarchicalBitAddress`, `injective_hierarchicalBitAddress`, `isPrefixFreeCode_hierarchicalBitAddress`, `figOneGraph`, `figOneNetwork` |
| [`QuantumMessageSpace.lean`](Papers/arxiv_2607_23510/QuantumMessageSpace.lean) | Section IV-A (Quantum Message Space), Section IV-B Part 1 (General Encoder), Section V Observations 1–3 | `qubitKetBasis`, `span_range_ket`, `BoundedBitstring`, `card_boundedBitstring`, `BoundedFockSpace`, `fockKet`, `fockKetBasis`, `blockEmbed`, `inner_blockEmbed_eq_zero_of_ne`, `iSup_range_blockEmbed_eq_top`, `quantumCodeEncoder`, `quantumCodeLinearIsometry`, `inner_quantumCodeEncoder`, `injective_quantumCodeEncoder`, `adjoint_comp_quantumCodeEncoder`, `isStarProjection_quantumCodeEncoder_comp_adjoint`, `VisibleQuantumSource`, `orthonormal_fockKet_of_isPrefixFreeCode`, `inner_fockKet_append_eq_zero_of_isPrefixFreeCode`, `fockLengthOp`, `IsLengthEigenstate`, `fockConcatOp`, `inner_fockConcatOp_of_isLengthEigenstate`, `adjoint_comp_fockConcatOp_of_isLengthEigenstate`, `exists_not_isometry_fockConcatOp` |
| [`HierarchicalCoding.lean`](Papers/arxiv_2607_23510/HierarchicalCoding.lean) | Section IV-B Part 2 (Proposition 1), Section IV-C (Proposition 2), Section V (Procedure 1), Section VI metrics | `ketBraProj`, `isStarProjection_ketBraProj`, `PrefixSuffixSpace`, `tensorState`, `inner_tensorState`, `tensorLinearMap`, `tensorLinearMap_comp`, `adjoint_tensorLinearMap`, `localClusterEncoder`, `localClusterDecoder`, `localProjEncoder`, `localProjDecoder`, `inner_localClusterEncoder`, `localClusterDecoder_comp_localClusterEncoder`, `localProjDecoder_comp_localProjEncoder`, `directSumOp`, `hierarchicalDirectSumEncoder`, `hierarchicalDirectSumDecoder`, `inner_hierarchicalDirectSumEncoder`, `hierarchicalDirectSumDecoder_comp_hierarchicalDirectSumEncoder`, `injective_hierarchicalDirectSumEncoder`, `hierarchicalCombinedEncoder`, `hierarchicalCombinedDecoder`, `inner_hierarchicalCombinedEncoder`, `hierarchicalCombinedDecoder_comp_hierarchicalCombinedEncoder`, `injective_hierarchicalCombinedEncoder`, `sourceEnsembleDensity`, `isDensityOperator_sourceEnsembleDensity`, `canonicalEigenProb`, `sum_canonicalEigenProb_eq_one`, `canonicalEigenPMF`, `basisCodeIsometry`, `exists_prefixFree_spectralAddressCode`, `zefEncoder`, `recoveryFidelity`, `isometryError` |
| [`NumericalExample.lean`](Papers/arxiv_2607_23510/NumericalExample.lean) | Section VI (Numerical Example), Table I, Table II | `espClusterProb`, `clusterOneCondProb`, `clusterTwoCondProb`, `tableOneNodeProb`, `sum_tableOneNodeProb_clusterFinset`, `espState`, `espVisibleSource`, `espSourceDensity`, `espEigenval₁`, `espEigenval₂`, `espEigenvec`, `espPrefixEncoder`, `espClusterPrefix`, `inner_espClusterPrefix_zero_one`, `clusterOneState`, `clusterOneSourceDensity`, `clusterOneDensityMatrix`, `clusterOneSuffixEncoder`, `clusterTwoState`, `clusterTwoSourceDensity`, `clusterTwoDensityMatrix`, `clusterTwoEigenval`, `clusterTwoEigenvec`, `huffmanFourCode`, `clusterTwoSuffixEncoder`, `clusterOneHierarchicalEncoder`, `clusterTwoHierarchicalEncoder`, `twoClusterCombinedEncoder`, `recoveryFidelity_clusterOneState`, `recoveryFidelity_clusterTwoState`, `recoveryFidelity_clusterThreeEsp`, `inner_clusterOneHierarchicalEncoder_clusterTwoHierarchicalEncoder`, `clusterOneHierarchicalEncoder_ne_clusterTwoHierarchicalEncoder`, `isometryError_twoClusterCombinedEncoder` |
