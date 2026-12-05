# Boosting Spectral Efficiency via Spatial Path Index Modulation in RIS-Aided mMIMO

All definitions, lemmas, theorems, algorithmic step specifications, non-vacuity witnesses, and errata counterexamples are formalized inside `namespace Papers.arxiv_2603_12619` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external `megatheorem` axioms and zero open-conjecture hypotheses.

## Source & Attribution

- **Title**: *Boosting Spectral Efficiency via Spatial Path Index Modulation in RIS-Aided mMIMO*
- **Author(s)**: Ahmet M. Elbir, Abdulkadir Celik, Asmaa Abdallah, Ahmed M. Eltawil
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2603.12619 (`arXiv:2603.12619v1`); arXiv `cs.IT`, `eess.SP`, `math.IT` (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

This formalization covers the analytical system models, spectral efficiency (SE) expressions and mutual information lower bounds, single-user and multi-user hybrid beamforming and reconfigurable intelligent surface (RIS) optimization formulations, sparse channel recovery and index-detection steps, and proofs across Sections II–V and Appendices A–C of `arXiv:2603.12619v1` (note that in the source LaTeX preamble `\newtheorem{lemma}[theorem]{Lemma}` shares the `theorem` counter, so `\label{lemma1}` compiles as Lemma 1, `\label{thereom1}` as Theorem 2, and `\label{lemma3}` as Lemma 3):

1. **System Model (Section II, Eq. (1)–(3), and Eq. (7))**:
   - Spatial path index modulation (SPIM) combinatorial bit count $B = \lfloor\log_2 \binom{L}{L_\mathrm{S}}\rfloor$ (`spimBits`) and pattern cardinality $S = 2^B$ (`spimPatternCount`, `spimBits_eq_nat_log`, `spimPatternCount_le_choose`).
   - Constant-modulus analog precoding $|[\mathbf{A}_i]_{n,r}| = 1/\sqrt{N}$ (`HasConstantModulus`), hybrid power normalization $\|\mathbf{A}_i\mathbf{B}_i\|_\mathrm{F}^2 = N_\mathrm{S}$ (`HasHybridPower`), proper complex Gaussian symbol covariance expectations (`integral_transmitSignal_mul_conj_properComplexGaussian`, `integral_sum_normSq_transmitSignal_eq_of_hasHybridPower`), unitary continuous and $\Delta$-level discrete RIS phase shift matrices (`risDiscretePhaseSet`, `risPhaseMatrix`, `risPhaseMatrixComplex`, `risPhaseMatrix_mem_unitaryGroup`), cascaded channel $\mathbf{H} = \mathbf{H}_{\mathrm{RU}}\boldsymbol{\Psi}\mathbf{H}_{\mathrm{BR}}$ (`cascadedChannel`), and received AWGN covariance $\mathbf{M}_i = \sigma_n^2\mathbf{I}_{\bar{N}} + \frac{1}{N_\mathrm{S}}\mathbf{H}\mathbf{F}_i\mathbf{F}_i^\mathsf{H}\mathbf{H}^\mathsf{H}$ (`receivedCov`, `posDef_receivedCov`, `integral_receivedSignal_mul_conj_properComplexGaussian`).

2. **Single-User Spectral Efficiency, Lemma 1, Theorem 2 (`thereom1`), and Problem `(opt1)` (Section III, Eq. (4)–(17), Appendices A–B)**:
   - Conventional APM SE $\mathcal{I}_{\mathrm{APM}}$ (`seAPM`), spatial-index lower bound $\mathcal{I}_{\mathrm{LB}}(\mathbf{y}_i;\mathbf{F}_i)$ (`seSPIMLowerBound`), closed-form SPIM SE $\mathcal{I}_{\mathrm{SPIM}}$ (`seSPIM`), exact bias-decomposition identity $\mathcal{I}_{\mathrm{SPIM}} = \mathcal{I}_{\mathrm{APM}} + \mathcal{I}_{\mathrm{LB}} + \bar{N}(\log_2 e - 1)$ (`seSPIM_eq_seAPM_add_lowerBound_add_bias`), and normalized determinant representation (`seSPIM_eq_normalized`).
   - Repaired Lemma 1 (`seSPIM_one_eq_seMIMORepaired`): at $S = 1$, $\mathcal{I}_{\mathrm{SPIM}} = \log_2 |\sigma_n^{-2}\mathbf{M}_1| = \log_2(\sigma_n^{-2\bar{N}}|\mathbf{M}_1|)$ (`seMIMORepaired`), with exact characterization of when it coincides with the unexponentiated formula $\log_2(\sigma_n^{-2}|\mathbf{M}_1|)$ (`seMIMORepaired_eq_asWritten_iff`).
   - Full-digital SE $\mathcal{I}_{\mathrm{FD}}$ (`seFD`), Appendix B determinant inequality $|2\mathbf{I}_{N_\mathrm{S}} + \mathbf{D}| \ge 1 + |\mathbf{I}_{N_\mathrm{S}} + \mathbf{D}|$ (`det_two_one_add_ge_det_one_add`, `seFD_le_logb_det_two_one_add`), and repaired Theorem 2 singular-subspace Loewner bounds (`seSPIM_sub_seFD_ge_of_subspace_sketch`, `seSPIM_sub_seFD_ge_uniform`, `seSPIM_sub_seFD_ge_zero`).
   - Single-user joint hybrid/RIS optimization feasibility and objective (`Opt1Feasible`, `opt1Objective`, Eq. (17a)–(17b)) and non-degenerate multi-pattern witnesses (`opt1Feasible_witness`, `repairedTheorem1_nonvacuity_witness`).

3. **Channel Acquisition, Hybrid Beamforming, RIS Coordinate Optimization, and Receiver Detection (Section IV, Eq. (18)–(34), Algorithms 1–2)**:
   - ULA and UPA steering vectors (`ulaSteeringVector`, `upaSteeringVector`), Saleh–Valenzuela uplink channels (`svUplinkChannelBR`, `svUplinkChannelRU`), pilot collection (`collectedPilots`), $\ell_{2,0}$ row-sparsity objective (`l20Norm`, `sparseRecoveryObj`, `l20Norm_mul_le_card_rowSupport`), and OMP column selection and least-squares residual orthogonality (`ompSelectCol_spec`, `ompResidual_orth_of_eq_R`, Algorithm 1).
   - Selection-matrix analog beamformers and Moore–Penrose baseband normalization (`selectionMatrix`, `basebandNormalized`, `hasConstantModulus_mul_selectionMatrix`, `hasHybridPower_basebandNormalized`).
   - Full-digital SE upper bound via Jensen's log-determinant inequality and singular-value trace inequality (`logb_det_fd_le_jensen_trace`, `sum_sq_singularValues_le_cascaded_trace`, `logb_det_fd_le_cascaded_trace_bound`, `seFD_le_risQuadForm_bound`, Eq. (31)), quadratic RIS channel matrix $\mathbf{Q}$ (`risQuadraticMatrix`, `re_trace_cascaded_eq_quadForm`, Eq. (32)), repaired coordinate decomposition (`risQuadForm_coord_decomp_re`, Eq. (33)), single-coordinate global phase maximizer (`risCoordOptPhase`, `risQuadForm_update_le_update_opt`), discrete phase quantization (`risQuantizePhase_mem_risDiscretePhaseSet`), top-$L_\mathrm{S}$ path index detector (`spimTopKIndices_card`, `spimTopKIndices_spec`, Eq. (34)), and alternating step specification (`algSPIMStep_spec`, Algorithm 2).

4. **Multi-User SPIM Extension, Lemma 3 (`lemma3`), and Rank-One RIS SDR (Section V, Eq. (35)–(46), Appendix C)**:
   - Multi-user downlink baseband signal decomposition (`muBasebandSignal_eq_signal_add_iui_add_noise`, Eq. (36)), combined constant-modulus AWGN variance (`integral_normSq_combiner_noise_eq`), per-user SINR and variance $\gamma_{u,i} = 1 + \mathrm{SINR}_{u,i}$ (`muSINR`, `muGamma`), genuine Bochner integral definition of the Gaussian-mixture spatial-index mutual information (`muSpatialMI`), concavity lower bound (`muSpatialMI_ge_lowerBound`), and closed-form Lemma 3 (`\label{lemma3}`, Eq. (37): `seSPIMMU`, `muTotalMIBound_add_bias_eq_seSPIMMU`, `seSPIMMU_le_total_mi_sub_bias`, `seSPIMMU_one_eq`).
   - Multi-user stacked pilot acquisition (`muCollectedPilots_col_eq_sum`, Eq. (41)), block-diagonal constant-modulus analog selection (`hasConstantModulus_muDictionaryBS_mul_blockSelection`), per-user top-$L_\mathrm{S}$ path recovery (`muReceiverTopK_spec`), repaired multi-user RIS effective vector (`muRISVectorRepaired`), exact equivalence between SINR thresholds, quadratic RIS constraints, and rank-one positive semidefinite SDR (`muRIS_sinr_iff_quadFeasible`, `muRIS_sdr_equiv_sinr`, Eq. (44)–(46)), and non-degenerate two-user feasibility witness (`muRIS_sdr_witness_two_by_two`).

Section VI (*Numerical Simulations*, L812–975) reports empirical Monte Carlo curves and is outside the mathematical scope of this formalization. Four compiled-source mathematical discrepancies in `arXiv:2603.12619v1` (in Lemma 1 / Eq. (11) & Eq. (14), Theorem 2 / Eq. (16), Eq. (33), and the multi-user RIS SDR constraints Eq. (45)–(46)) are documented in [Formalization Notes](#formalization-notes) and certified by non-degenerate counterexamples in `Papers/arxiv_2603_12619/ErrataWitnesses.lean`.

## Module Mapping

| Module | Paper Sections | Principal Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2603_12619/SystemModel.lean` | Section II, Eq. (1)–(3), & Eq. (7) | `spimBits`, `spimPatternCount`, `HasConstantModulus`, `HasHybridPower`, `transmitSignal`, `risDiscretePhaseSet`, `risPhaseMatrix`, `cascadedChannel`, `receivedSignal`, `receivedCov`, `posDef_receivedCov`, `integral_receivedSignal_mul_conj_properComplexGaussian` |
| `Papers/arxiv_2603_12619/SingleUserSE.lean` | Section III, Eq. (4)–(17), Appendices A–B | `seAPM`, `seSPIMLowerBound`, `seSPIM`, `seSPIM_eq_seAPM_add_lowerBound_add_bias`, `seSPIM_eq_normalized`, `seMIMORepaired`, `seSPIM_one_eq_seMIMORepaired`, `seFD`, `seFD_le_logb_det_two_one_add`, `seSPIM_sub_seFD_ge_of_subspace_sketch`, `Opt1Feasible`, `repairedTheorem1_nonvacuity_witness` |
| `Papers/arxiv_2603_12619/ChannelAndBeamforming.lean` | Section IV, Eq. (18)–(34), Alg. 1–2 | `ulaSteeringVector`, `upaSteeringVector`, `svUplinkChannelBR`, `svUplinkChannelRU`, `bsDictionary`, `collectedPilots`, `l20Norm`, `ompSelectCol_spec`, `ompResidual_orth_of_eq_R`, `selectionMatrix`, `basebandNormalized`, `logb_det_fd_le_cascaded_trace_bound`, `risQuadraticMatrix`, `risQuadForm_coord_decomp_re`, `risQuadForm_update_le_update_opt`, `spimTopKIndices_spec`, `algSPIMStep_spec` |
| `Papers/arxiv_2603_12619/MultiUserSPIM.lean` | Section V, Eq. (35)–(46), Appendix C | `HasCombinerConstantModulus`, `integral_normSq_combiner_noise_eq`, `muBasebandSignal_eq_signal_add_iui_add_noise`, `muSINR`, `muGamma`, `seSPIMMU`, `muSpatialMI`, `muSpatialMI_ge_lowerBound`, `muTotalMIBound_add_bias_eq_seSPIMMU`, `muCollectedPilots_col_eq_sum`, `muReceiverTopK_spec`, `muRISVectorRepaired`, `muRIS_sdr_equiv_sinr`, `muRIS_sdr_witness_two_by_two` |
| `Papers/arxiv_2603_12619/ErrataWitnesses.lean` | Errata counterexamples & Eq. (31) bridge | `erratum1_lemma1_counterexample`, `erratum2_theorem1_ideal_beamformer_counterexample`, `erratum2_theorem1_two_pattern_spim_counterexample`, `erratum3_opt_RIS3_counterexample`, `erratum4_opt_RIS_MU_vector_counterexample`, `erratum4_opt_RIS_MU_noise_counterexample`, `seFD_le_risQuadForm_bound` |
| `Papers/arxiv_2603_12619.lean` | Top-level export | Re-exports all paper modules |

Reusable paper-independent background modules added in `PaperLib/`:

- `PaperLib/InformationTheory/Entropy/ComplexGaussian.lean`: differential entropy, quadratic moments, and mixture log-likelihood concavity bounds for proper complex Gaussian densities.
- `PaperLib/Analysis/Matrix/HermitianLogDetExt.lean`: Frobenius norm trace identities, positive-definite log-determinant midpoint concavity, and Jensen trace upper bounds.
- `PaperLib/Analysis/Matrix/SubspaceLogDet.lean`: unitary SVD singular-subspace determinant reduction, singular-value trace inequalities, and Loewner subspace-sketch determinant lower bounds.

## Formalization Notes

This document records mathematical discrepancies identified in the compiled LaTeX source of:

- **Authors**: Ahmet M. Elbir, Abdulkadir Celik, Asmaa Abdallah, and Ahmed M. Eltawil
- **Title**: *Boosting Spectral Efficiency via Spatial Path Index Modulation in RIS-Aided mMIMO*
- **Source version**: `arXiv:2603.12619v1` (`p141_SPIM_IRS_v3_TWC_revision.tex`, lines 1–1228; note `\newtheorem{lemma}[theorem]{Lemma}` shares the `theorem` counter, so `\label{lemma1}` is Lemma 1, `\label{thereom1}` is Theorem 2, and `\label{lemma3}` is Lemma 3)

Standard standing hypotheses (such as positive noise variance $\sigma_n^2 > 0$, positive stream and pattern counts $N_\mathrm{S}, S \ge 1$, and $N_\mathrm{S} \le \min(\bar{N}, N)$) are made explicit directly in theorem signatures without being listed as errata. Each entry below concerns a compiled mathematical statement or derivation step in `arXiv:2603.12619v1` that does not hold under the paper's standing assumptions, and is paired with both a non-degenerate counterexample in `Papers/arxiv_2603_12619/ErrataWitnesses.lean` and a sharp repaired theorem.

---

### 1. Missing Receive-Antenna Exponent $\bar{N}$ in Conventional MIMO SE (`se_mmWave`, Lemma 1, and Appendix A) and Numerator Factor in `SE_23`

- **Compiled source location (`arXiv:2603.12619v1`)**:
  - Section III-A, Eq. (11) (`\label{SE_23}`, L368–371) and Eq. (12) (L373–376).
  - Section III-B, Eq. (14) (`\label{se_mmWave}`, L389–391) and Lemma 1 (`\label{lemma1}`, L393–396).
  - Appendix A, Eq. (47) (`\label{SE_15}`, L1018–1025), and Appendix B, Eq. (48) (`\label{se_mmwave}`, L1045–1050).
- **Discrepancy**:
  Equation (6) (`\label{SE_12}`, L347–349) defines the conditional mutual information for the $\bar{N} \times \bar{N}$ received covariance $\mathbf{M}_i \in \mathbb{C}^{\bar{N} \times \bar{N}}$ via the matrix determinant $\log_2 |\sigma_n^{-2} \mathbf{M}_i| = \log_2(\sigma_n^{-2\bar{N}} |\mathbf{M}_i|)$, as expanded in Eq. (10) (`\label{SE_22}`, L364–366). In Eq. (14) (`\label{se_mmWave}`, L390) and in the proof of Lemma 1 (Eq. (47), L1024), the scalar factor $(2\sigma_n^2)^{-\bar{N}}$ is cancelled against $|2\mathbf{M}_1|^{-1} = 2^{-\bar{N}} |\mathbf{M}_1|^{-1}$ while writing $\mathcal{I}_{\mathrm{MIMO}} = \log_2(\sigma_n^{-2}|\mathbf{M}_1|)$ without the exponent $\bar{N}$ on $\sigma_n^{-2}$. Whenever $\bar{N} \ne 1$ and $\sigma_n^2 \ne 1$ (with $\sigma_n^2 > 0$), $\log_2(|\sigma_n^{-2}\mathbf{M}_1|)$ and $\log_2(\sigma_n^{-2}|\mathbf{M}_1|)$ differ by $(\bar{N} - 1)\log_2(\sigma_n^2)$.
  In addition, in the intermediate algebraic expansion Eq. (11) (`\label{SE_23}`, L368–371, repeated in Eq. (12) at L374–375), factoring $\log_2 |\mathbf{M}_i|$ out of $\log_2 \sum_{j=1}^S \frac{|\mathbf{M}_i|}{|\mathbf{M}_i + \mathbf{M}_j|}$ leaves $|\mathbf{M}_i|$ in the numerator of the second sum instead of $1$; the subsequent Eq. (13) (`\label{SE_14}`, L378–380) uses the intended unit numerator $\sum_{j=1}^S |\mathbf{M}_i + \mathbf{M}_j|^{-1}$.
- **Counterexample**:
  `Papers.arxiv_2603_12619.erratum1_lemma1_counterexample` (`Papers/arxiv_2603_12619/ErrataWitnesses.lean`) constructs a full-rank RIS-mMIMO instance with $\bar{N} = 2$, $N = 2$, $M = 2$, $N_\mathrm{RF} = 1$, $N_\mathrm{S} = 1$, $S = 1$, and $\sigma_n^2 = 2$, satisfying `HasConstantModulus` and `HasHybridPower`, for which $|\mathbf{M}_1| = 6$ (so Eq. (11) `\label{SE_23}` fails as written: $\log_2(6/24) \ne \log_2 6 + \log_2(6/24)$) and `seSPIM 1 2 2 M = seMIMORepaired 2 (M 0) = log₂(3/2)` while `seMIMOAsWritten 2 (M 0) = log₂ 3`.
- **Repaired statements**:
  - `Papers.arxiv_2603_12619.sum_logb_sum_div_eq` (`Papers/arxiv_2603_12619/SingleUserSE.lean`): exact factorization with unit numerator for Eq. (11).
  - `Papers.arxiv_2603_12619.seSPIM_one_eq_seMIMORepaired` and `Papers.arxiv_2603_12619.seMIMORepaired_eq_asWritten_iff` (`Papers/arxiv_2603_12619/SingleUserSE.lean`): at $S = 1$, `seSPIM 1 NBar σSq M = seMIMORepaired σSq (M 0)`, and `seMIMORepaired` agrees with `seMIMOAsWritten` if and only if $\bar{N} = 1$ or $\sigma_n^2 = 1$.

---

### 2. Unsound Lower Bound in Theorem 2 (`thereom1` / `thereom1eq`) and Appendix B (`proofT1`)

- **Compiled source location (`arXiv:2603.12619v1`)**:
  - Section III-B, Theorem 2 (`\label{thereom1}`, Eq. (16) `\label{thereom1eq}`, L414–421).
  - Appendix B (`\label{proofT1}`, L1044–1132, specifically Eq. (48) `\label{se_mmwave}` at L1045–1050, Eq. (51) `\label{xi1}` at L1061–1066, Eq. (54) `\label{xi2}` at L1080–1083, L1106 inside Eq. (55) `\label{spim2}`, Eq. (56) at L1121–1125, and Eq. (57) `\label{inequality_fd}` at L1127–1131).
- **Discrepancy**:
  Theorem 2 asserts that for $u_z = \|\mathbf{V}_1^\mathsf{H} \mathbf{F}_z\|_\mathrm{F}^2$,
  $$\mathcal{I}_{\mathrm{SPIM}} - \mathcal{I}_{\mathrm{FD}} \ge \log_2\!\left(\frac{S}{4}\right) - N_\mathrm{S} - \frac{1}{S}\log_2\!\left(\prod_{i=1}^S \sum_{j=1}^S 2^{-(u_i + u_j)}\right).$$
  In Appendix B, Eq. (48) (`\label{se_mmwave}`, L1049) replaces the rank-$N_\mathrm{S}$ matrix products by scalar Frobenius norms without a Loewner lower bound on $\mathbf{V}_1^\mathsf{H} \mathbf{F}_i \mathbf{F}_i^\mathsf{H} \mathbf{V}_1$, and Eq. (51) (`\label{xi1}`, L1065), Eq. (54) (`\label{xi2}`, L1081–1082), and L1106 (inside Eq. (55) `\label{spim2}`) pull the scalar factor $2$ out of $\bar{N} \times \bar{N}$ and $N_\mathrm{S} \times N_\mathrm{S}$ determinants as $2^1$ rather than $2^{\bar{N}}$ and $2^{N_\mathrm{S}}$, dropping factors of $2^{N_\mathrm{S} - 1}$. As a result, the stated lower bound fails in both single-pattern ($S = 1$) and multi-pattern ($S = 2$) regimes:
  1. When $S = 1$, $\bar{N} = N = N_\mathrm{RF} = N_\mathrm{S} = 4$, $\sigma_n^2 = 1$, $\mathbf{H} = \mathbf{I}_4$, and $\mathbf{F}_1 = \mathbf{A}_1 \mathbf{B}_1 = \mathbf{I}_4$ (realized via a $4 \times 4$ normalized Hadamard analog beamformer $\mathbf{A}_1$ satisfying $|\mathbf{A}_{1}(n,r)| = 1/\sqrt{4} = 1/2$ and $\mathbf{B}_1 = \mathbf{A}_1^\mathsf{H}$ with $\|\mathbf{F}_1\|_\mathrm{F}^2 = 4 = N_\mathrm{S}$), we have $u_1 = \|\mathbf{V}_1^\mathsf{H}\mathbf{F}_1\|_\mathrm{F}^2 = 4$ and $\mathcal{I}_{\mathrm{SPIM}} - \mathcal{I}_{\mathrm{FD}} = 0$, whereas the RHS of Eq. (16) evaluates to $\log_2(1/4) - 4 - \log_2(2^{-8}) = -2 - 4 + 8 = 2 > 0$.
  2. When $L = 2$, $L_\mathrm{S} = 1$, $S = 2^{\lfloor \log_2 \binom{2}{1}\rfloor} = 2$, $\bar{N} = 1$, $N = 2$, $N_\mathrm{RF} = N_\mathrm{S} = 1$, $\sigma_n^2 = 1$, $\mathbf{H} = \begin{bmatrix} 8 & 8 \end{bmatrix}$, and $\mathbf{A}_1, \mathbf{A}_2$ are orthogonal constant-modulus DFT steering vectors $\frac{1}{\sqrt{2}}[1, \pm 1]^\mathsf{T}$ with $\mathbf{B}_i = 1$, we have $u_1 = 1$, $u_2 = 0$, $\mathcal{I}_{\mathrm{SPIM}} - \mathcal{I}_{\mathrm{FD}} < -3$, whereas the RHS of Eq. (16) is $-2 - \frac{1}{2}\log_2(9/8) > -3$.
- **Counterexamples**:
  - `Papers.arxiv_2603_12619.erratum2_theorem1_ideal_beamformer_counterexample` (`Papers/arxiv_2603_12619/ErrataWitnesses.lean`).
  - `Papers.arxiv_2603_12619.erratum2_theorem1_two_pattern_spim_counterexample` (`Papers/arxiv_2603_12619/ErrataWitnesses.lean`).
- **Repaired statements**:
  - `Papers.arxiv_2603_12619.seSPIM_sub_seFD_ge_of_subspace_sketch` (`Papers/arxiv_2603_12619/SingleUserSE.lean`): under the pairwise singular-subspace Loewner condition $\frac{1}{2}\mathbf{V}_1^\mathsf{H}(\mathbf{F}_i\mathbf{F}_i^\mathsf{H} + \mathbf{F}_j\mathbf{F}_j^\mathsf{H})\mathbf{V}_1 \succeq (1 - \delta_{ij})\mathbf{I}_{N_\mathrm{S}}$ ($0 \le \delta_{ij} < 1$),
    $$\mathcal{I}_{\mathrm{SPIM}} - \mathcal{I}_{\mathrm{FD}} \ge \log_2 S - \frac{1}{S}\sum_{i=1}^S \log_2\!\left(\sum_{j=1}^S (1 - \delta_{ij})^{-N_\mathrm{S}}\right).$$
  - `Papers.arxiv_2603_12619.seSPIM_sub_seFD_ge_uniform` and `Papers.arxiv_2603_12619.seSPIM_sub_seFD_ge_zero` (`Papers/arxiv_2603_12619/SingleUserSE.lean`): uniform-defect corollary $\mathcal{I}_{\mathrm{SPIM}} - \mathcal{I}_{\mathrm{FD}} \ge N_\mathrm{S}\log_2(1 - \delta_0)$ (tight at $\delta_0 = 0$, giving $\mathcal{I}_{\mathrm{SPIM}} \ge \mathcal{I}_{\mathrm{FD}}$), inhabited on non-degenerate RIS-mMIMO data in `repairedTheorem1_nonvacuity_witness`.
  - `Papers.arxiv_2603_12619.det_two_one_add_ge_det_one_add` and `Papers.arxiv_2603_12619.seFD_le_logb_det_two_one_add`: proves the valid Appendix B determinant inequality $|2\mathbf{I}_{N_\mathrm{S}} + \mathbf{D}| \ge 1 + |\mathbf{I}_{N_\mathrm{S}} + \mathbf{D}|$ (Eq. (56)–(57)) for $N_\mathrm{S} \ge 1$ and nonnegative diagonal $\mathbf{D}$.

---

### 3. Conjugated Phase Exponents in Coordinate RIS Decomposition (`opt_RIS3`)

- **Compiled source location (`arXiv:2603.12619v1`)**:
  - Section IV-B, Eq. (33) (`\label{opt_RIS3}`, L637–641) and inline coordinate cross-term expression at L643.
- **Discrepancy**:
  With $\boldsymbol{\psi} = [e^{\mathrm{j}\psi_1}, \dots, e^{\mathrm{j}\psi_M}]^\mathsf{T}$ (`L635`) and Hermitian positive semidefinite $\mathbf{Q} = \left(\sum_{n=1}^{\bar{N}} \mathrm{diag}(\mathbf{h}_{\mathrm{RU},n}) \mathbf{H}_{\mathrm{BR}}\mathbf{H}_{\mathrm{BR}}^\mathsf{H} \mathrm{diag}(\mathbf{h}_{\mathrm{RU},n})^\mathsf{H}\right)^\mathsf{T}$ (`L636`, Eq. (32) `\label{opt_RIS2}`), expanding the real quadratic form $\boldsymbol{\psi}^\mathsf{H}\mathbf{Q}\boldsymbol{\psi} = \sum_{m_1, m_2} e^{-\mathrm{j}\psi_{m_1}} Q_{m_1, m_2} e^{\mathrm{j}\psi_{m_2}}$ gives exponents $e^{\mathrm{j}(\psi_{m_2} - \psi_{m_1})}$ and isolated coordinate cross-term $2\,\mathrm{Re}\{e^{-\mathrm{j}\psi_m} \sum_{j \ne m} Q_{m,j} e^{\mathrm{j}\psi_j}\}$. Equation (33) (`\label{opt_RIS3}`, L637–641) and the inline subproblem at L643 instead write the conjugated exponents $e^{\mathrm{j}(\psi_{m_1} - \psi_{m_2})}$ and $2\,\mathrm{Re}\{e^{\mathrm{j}\psi_m} \sum_{j \ne m} Q_{m,j} e^{-\mathrm{j}\psi_j}\}$. Whenever $\mathbf{Q}$ has nonreal off-diagonal entries, `opt_RIS3` as written does not equal $\boldsymbol{\psi}^\mathsf{H}\mathbf{Q}\boldsymbol{\psi}$.
- **Counterexample**:
  `Papers.arxiv_2603_12619.erratum3_opt_RIS3_counterexample` (`Papers/arxiv_2603_12619/ErrataWitnesses.lean`) exhibits $\bar{N} = 1$, $M = 2$, $N = 1$ with $\mathbf{H}_{\mathrm{RU}} = \begin{bmatrix} 1 & \mathrm{j} \end{bmatrix}$, $\mathbf{H}_{\mathrm{BR}} = \begin{bmatrix} 1 \\ 1 \end{bmatrix}$, and $\psi = (\pi/2, 0)$, where $\mathbf{Q} = \begin{bmatrix} 1 & \mathrm{j} \\ -\mathrm{j} & 1 \end{bmatrix}$ is Hermitian positive semidefinite, $\mathrm{Tr}(\mathbf{H}\mathbf{H}^\mathsf{H}) = \boldsymbol{\psi}^\mathsf{H}\mathbf{Q}\boldsymbol{\psi} = 4$, and `optRIS3AsWritten Q ψ 0 = 0`.
- **Repaired statements**:
  - `Papers.arxiv_2603_12619.risQuadForm_coord_decomp_re` (`Papers/arxiv_2603_12619/ChannelAndBeamforming.lean`): exact coordinate decomposition of $(\boldsymbol{\psi}^\mathsf{H}\mathbf{Q}\boldsymbol{\psi}).\mathrm{re}$ with $e^{\mathrm{j}(\psi_{m_2} - \psi_{m_1})}$ and $2\,\mathrm{Re}\{e^{-\mathrm{j}\psi_m}\sum_{j \ne m} Q_{m,j} e^{\mathrm{j}\psi_j}\}$.
  - `Papers.arxiv_2603_12619.risQuadForm_update_le_update_opt` (`Papers/arxiv_2603_12619/ChannelAndBeamforming.lean`): proves that $\zeta_m = \arg(\sum_{j \ne m} Q_{m,j} e^{\mathrm{j}\psi_j})$ (`risCoordOptPhase`) globally maximizes the single-coordinate update of $\boldsymbol{\psi}^\mathsf{H}\mathbf{Q}\boldsymbol{\psi}$.

---

### 4. Channel-Index, Conjugation, and Noise-Scaling Discrepancies in Multi-User RIS SDR (`opt_RIS_MU2` and `opt_RIS_MU3`)

- **Compiled source location (`arXiv:2603.12619v1`)**:
  - Section V-B, effective channel vector definition $\mathbf{z}_{u_1, u_2, i}$ (L772), Eq. (45) (`\label{opt_RIS_MU2}`, L773–778), and Eq. (46) (`\label{opt_RIS_MU3}`, L782–790).
- **Discrepancy**:
  In user $u$'s combined downlink signal (Eq. (36) `\label{sigModel_MU}`, L689–692) and SINR expression (Lemma 3 `\label{lemma3}`, L700–707), both the desired signal ($u' = u$) and the inter-user interference terms ($u' \ne u$) propagate through user $u$'s RIS-to-user channel $\mathbf{H}_{\mathrm{RU}, u}$:
  $$\mathbf{c}_{u,i}^\mathsf{H}\mathbf{H}_{u,i}\mathbf{A}_i\mathbf{b}_{u',i} = \mathbf{c}_{u,i}^\mathsf{H}\mathbf{H}_{\mathrm{RU}, u}\boldsymbol{\Psi}\mathbf{H}_{\mathrm{BR}}\mathbf{A}_i\mathbf{b}_{u',i} = \sum_{m=1}^M v_m \bigl(\mathrm{diag}(\mathbf{c}_{u,i}^\mathsf{H}\mathbf{H}_{\mathrm{RU}, u})\mathbf{H}_{\mathrm{BR}}\mathbf{A}_i\mathbf{b}_{u',i}\bigr)_m.$$
  Two discrepancies arise in L772–790:
  1. Line 772 defines $\mathbf{z}_{u_1,u_2,i} = \mathrm{diag}(\mathbf{c}_{u_1,i}^\mathsf{H}\mathbf{H}_{\mathrm{RU}, u_2})\mathbf{H}_{\mathrm{BR}}\mathbf{A}_i\mathbf{b}_{u_2,i}$ using $\mathbf{H}_{\mathrm{RU}, u_2}$ instead of $\mathbf{H}_{\mathrm{RU}, u_1}$, and writes $|\boldsymbol{\psi}^\mathsf{H}\mathbf{z}_{u_1,u_2,i}|^2 = \boldsymbol{\psi}^\mathsf{H}\mathbf{Z}_{u_1,u_2,i}\boldsymbol{\psi}$ without complex-conjugating the entries of $\mathbf{z}$ to match $\boldsymbol{\psi}^\mathsf{H}$ (`star v ⬝ᵥ z`).
  2. In Lemma 3 (`\label{lemma3}`, L706), the SINR denominator is $\frac{1}{U}\sum_{u' \ne u} |\cdot|^2 + \sigma_n^2$, so clearing the factor $\frac{1}{U}$ yields $\sum_{u' \ne u} |\cdot|^2 + U\sigma_n^2$. Equations (45) (`\label{opt_RIS_MU2}`, L773–778) and (46) (`\label{opt_RIS_MU3}`, L782–790) instead place $+\sigma_n^2$ inside $\sum_{u' \ne u} (\cdots + \sigma_n^2)$, producing $(U - 1)\sigma_n^2$ (which vanishes at $U = 1$ and undercounts noise by $\sigma_n^2$ for every $U \ge 1$).
- **Counterexamples**:
  - `Papers.arxiv_2603_12619.erratum4_opt_RIS_MU_vector_counterexample` (`Papers/arxiv_2603_12619/ErrataWitnesses.lean`): two-user constant-modulus witness where $|\mathbf{v}^\mathsf{H}\mathbf{z}_{0,1}^{\text{as-written}}|^2 = 1/2$ while the true cascaded interference power $|\mathbf{c}_0^\mathsf{H}\mathbf{H}_0\mathbf{A}\mathbf{b}_1|^2$ is $0$.
  - `Papers.arxiv_2603_12619.erratum4_opt_RIS_MU_noise_counterexample` (`Papers/arxiv_2603_12619/ErrataWitnesses.lean`): two-user constant-modulus witness with $\sigma_n^2 = 2$ and $\kappa_u = 1$ satisfying `OptRISMU2AsWritten` ($3 \ge 3$) while failing `MURSINRThreshold` ($\mathrm{SINR}_0 = 3/5 < 1$).
- **Repaired statements**:
  - `Papers.arxiv_2603_12619.dotProduct_muRISVectorRepaired` and `Papers.arxiv_2603_12619.muRIS_quadForm_eq_normSq` (`Papers/arxiv_2603_12619/MultiUserSPIM.lean`): exact identity $|\mathbf{c}_{u,i}^\mathsf{H}\mathbf{H}_{u,i}\mathbf{A}_i\mathbf{b}_{u',i}|^2 = (\mathbf{v}^\mathsf{H}\mathbf{Z}_{u,u',i}\mathbf{v}).\mathrm{re}$ using `muRISVectorRepaired` (with $\mathbf{H}_{\mathrm{RU}, u}$ and entrywise conjugation).
  - `Papers.arxiv_2603_12619.muRIS_sinr_iff_quadFeasible` and `Papers.arxiv_2603_12619.muRIS_sdr_equiv_sinr` (`Papers/arxiv_2603_12619/MultiUserSPIM.lean`): exact bidirectional equivalence between the multi-user SINR threshold constraints (Eq. (44) `\label{opt_RIS_MU}`), the repaired quadratic form `MURISQuadFeasible` (with $U\sigma_n^2$), and the rank-one positive semidefinite SDR `MURISSDRFeasible`, inhabited on a non-degenerate two-user witness in `muRIS_sdr_witness_two_by_two`.
