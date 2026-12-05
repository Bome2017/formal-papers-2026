# Code-Domain Grouped Index Modulation for Spectrally Efficient Spread-Spectrum Communications (`arXiv:2608.24642v1`)

## Formalization Notes

Source paper: Peng Zhang, Jian Dang, and Zaichen Zhang, *"Code-Domain Grouped Index Modulation for Spectrally Efficient Spread-Spectrum Communications"*, `arXiv:2608.24642v1` (`CGIM.tex`).

None.

## Source & Attribution

- **Title**: *Code-Domain Grouped Index Modulation for Spectrally Efficient Spread-Spectrum Communications*
- **Author(s)**: Peng Zhang, Jian Dang, Zaichen Zhang
- **Copyright**: Copyright © 2026 Peng Zhang, Jian Dang, Zaichen Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.24642 (`arXiv:2608.24642v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers every mathematical definition, proposition, corollary, analytical derivation, and parameter benchmark in `CGIM.tex` (`arXiv:2608.24642v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **System Model & Spectral Efficiency (`Papers/arxiv-2608.24642/SystemModel.lean`)**:
   - Orthogonal and normalized Hadamard spreading-code banks (`IsOrthonormalCodeBank`, `IsHadamardCodeBank`) and recursive Sylvester–Hadamard matrices (`sylvesterMatrix`, `hadamardCodeBank`, `isHadamardCodeBank_hadamardCodeBank`).
   - Symmetric zero-free PAM alphabets (`IsSymmetricZeroFreeAlphabet`), unit-energy square $4^k$-QAM alphabets (`unitEnergyPamLevels`, `unitEnergyPamAlphabet`, `avgEnergy_unitEnergyPamAlphabet`), and binary reflected Gray labeling (`grayCodeBits`, `injective_grayCodeBits`).
   - CGIM group and composite transmit chip vectors (`cgimGroupSignal`, `cgimTransmitSignal`), inter-group orthogonality (`dotProduct_conj_cgimGroupSignal_eq_zero`), deterministic energy scaling (`sum_norm_sq_cgimGroupSignal`, `sum_norm_sq_cgimTransmitSignal`), and expected block energy preservation (`integral_sum_norm_sq_cgimTransmitSignal`).
   - SIMO received blocks (`cgimReceivedBlock`), unit-modulus channel-phase compensation (`phaseCompensatedRow`, `phaseCompensatedRow_eq_norm_mul_add`), and circularly symmetric complex Gaussian noise law invariance (`hasLaw_phaseCompensatedNoise`).
   - Bits per block and spectral efficiencies for CIM, GCIM, QCIM, and CGIM (`bitsPerBlockCGIM`, `spectralEfficiencyCIM`, `spectralEfficiencyGCIM`, `spectralEfficiencyQCIM`, `spectralEfficiencyCGIM`), specialization identities at $G = 1$ and $G = 2$, linear scaling in $G$, and equal-rate benchmark values (`bitsPerBlockCGIM_benchmarks`, `spectralEfficiency_benchmarks`).

2. **Group-Wise Despreading & Maximum-Likelihood Detection (`Papers/arxiv-2608.24642/ReceiverML.lean`)**:
   - Group-wise despreading `despreadGroup`, inter-group interference removal (`despreadGroup_cgimReceivedBlock`), and centered proper complex Gaussian noise distribution preservation across all `(g, r, p)` coordinates (`hasLaw_despreadNoise`).
   - Code-subspace orthogonal projectors `codeGroupProjector` and unused-subspace projector `unusedSubspaceProjector`, orthogonal Frobenius-norm decomposition (`frobenius_norm_sq_joint_ml_decomp`), and Frobenius distance preservation under despreading (`frobenius_norm_sq_proj_eq_despread`).
   - **Proposition 1** (Appendix A): exact equivalence (including uniqueness) between independent group-wise ML detection and joint block-wise ML detection (`isJointMLMinimizer_iff_forall_isGroupMLMinimizer`, `isUniqueJointMLMinimizer_iff_forall_isUniqueGroupMLMinimizer`).
   - Matched-filter outputs (`matchedFilterOutput`) and reduction of the group ML objective to the separable in-phase and quadrature PAM branch metrics (`expandedGroupMetric`, `groupMLObjective_eq_norm_sq_add_expandedGroupMetric`).

3. **Greedy Detection & Complexity Analysis (`Papers/arxiv-2608.24642/GreedyDetector.lean`)**:
   - Nearest-PAM slicer (`IsNearestPamSlicer`, `nearestPamSlice`), greedy active code-index selection (`IsGDActiveIndex`, `gdActiveIndex`), and single-branch and group-wise greedy detectors (`IsGDBranchDecision`, `IsGDGroupDecision`, `gdBranchDecision`, `gdGroupDecision`).
   - Completing the square for the branch ML metric (`branchMLMetric_eq_completing_square`), equivalence with nearest-PAM slicing (`isNearestPamSlicer_iff_isMinOn_branchMLMetric`), branch score $\Lambda(t)$ (`branchScore`), even symmetry (`branchScore_neg`), and strict monotonicity in $|t|$ (`strictMonoOn_branchScore`).
   - **Corollary 1** (Appendix B): deterministic equivalence between greedy decisions and branch, group-wise, and joint block-wise ML minimizers (`corollary_1_gd_ml_equivalence`), zero-probability Gaussian ties (`ae_noGroupTies_cgimReceivedBlock`), and almost-sure unique equivalence (`corollary_1_gd_ml_almost_surely`).
   - Real-multiplication (RM) counts for group-wise despreading (`despreadRMs`), direct group-wise ML search (`groupMLAdditionalRMs`, `groupMLTotalRMs`), and separable greedy detection (`gdAdditionalRMs`, `gdTotalRMs`), with strict complexity reduction (`gdAdditionalRMs_lt_groupMLAdditionalRMs`, `gdTotalRMs_lt_groupMLTotalRMs`).

4. **Full-Pair PEP & BER Union-Bound Analysis (`Papers/arxiv-2608.24642/PEPAnalysis.lean` & `PaperLib/Probability/GaussianTail/CraigFormula.lean`)**:
   - Craig's integral formula for the Gaussian $Q$-function (`ProbabilityTheory.gaussianQ_eq_craig_integral`) and Craig's MGF expectation identity (`ProbabilityTheory.integral_gaussianQ_sqrt_mul_eq_craig_mgf`) in `PaperLib/Probability/GaussianTail/CraigFormula.lean`.
   - Representative branch states (`BranchState`), normalized branch amplitudes (`normBranchAmp`), squared Euclidean branch distance (`branchSquaredDistance`), Frobenius distance factorization (`frobenius_norm_sq_branch_diff`), and exact conditional PEP (`conditional_pep_eq_gaussianQ`).
   - Unconditional PEP via Craig's integral (`unconditionalPEP_eq_craig`), maximal-ratio-combining gain laws and MGFs under Rayleigh (`mgf_mrcChannelGain_rayleigh`), Nakagami-$m$ (`mgf_mrcChannelGain_nakagami`, `mgf_nakagami_one_eq_rayleigh`), and AWGN (`mgf_mrcChannelGain_awgn`, `unconditionalPEP_awgn_eq_gaussianQ`) channels, and diversity-order bounds $N_{\mathrm{r}}$ and $m N_{\mathrm{r}}$ (`unconditionalPEP_rayleigh_le`, `unconditionalPEP_nakagami_le`).
   - Chiani's two-exponential $Q$-function approximation (`chianiQApprox`, `twoExpPEPApprox_eq_mgf`) and closed forms under Rayleigh, Nakagami-$m$, and AWGN channels (`twoExpPEPApprox_rayleigh_eq`, `twoExpPEPApprox_nakagami_eq`, `twoExpPEPApprox_awgn_eq`).
   - Bit-weighted full-pair BER union bounds (`branchBER`, `branchBERUnionBound`, `branchBER_le_unionBound`, `branchBER_le_fading_unionBound`) and Section VI benchmark configurations for $(G, P, M) \in \{(1, 8, 1024), (2, 4, 16), (4, 2, 4)\}$ with $L = 8$, $B = 16$, $N_{\mathrm{r}} \in \{1, 3, 5\}$, and $m = 2$ (`benchmark_hadamardCodeBanks_valid`, `benchmark_branchConstellations`, `cgim_benchmark_branchSquaredDistance_ge`, `nakagami_m2_diversity_benchmarks`).

*(Monte Carlo BER simulation curves plotted in Section VI are empirical numerical evaluations and are not claimed as formal theorems.)*

## Module Map

- `Papers/arxiv-2608.24642.lean`: Root re-export module importing all submodules.
- `Papers/arxiv-2608.24642/SystemModel.lean`: Spreading-code banks, PAM/QAM constellations, Gray labeling, transmit/receive signal model, phase compensation, and spectral efficiency.
- `Papers/arxiv-2608.24642/ReceiverML.lean`: Group-wise despreading, noise distribution invariance, orthogonal projectors, Proposition 1 (group-wise vs. joint ML equivalence), and separable ML metric.
- `Papers/arxiv-2608.24642/GreedyDetector.lean`: Greedy detector, completing-the-square and branch-score monotonicity, Corollary 1 (deterministic and almost-sure GD–ML equivalence), and RM complexity counts.
- `Papers/arxiv-2608.24642/PEPAnalysis.lean`: Branch squared distance, conditional and unconditional PEP, fading MGFs and diversity orders, two-exponential approximation, full-pair BER union bound, and Section VI benchmark configurations.
- `## Formalization Notes`: Source discrepancy notes.
