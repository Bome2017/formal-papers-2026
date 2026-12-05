# Formalization of *Maximizing Connectivity of Uplink RIS-Assisted UAV Networks*

Lean 4 formalization of Mohammed Saif and Shahrokh Valaee, *Maximizing Connectivity of Uplink RIS-Assisted UAV Networks* (`arXiv:2606.11523v1`), compiled strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders and zero custom axioms.

## Formalization Notes

All items below concern the compiled LaTeX source `Globecom2027.tex` of Mohammed Saif and Shahrokh Valaee, *Maximizing Connectivity of Uplink RIS-Assisted UAV Networks* (`arXiv:2606.11523v1`, 707 compiled lines ending at `\end{document}`). Every mathematical discrepancy is accompanied by compiling Lean 4 counterexamples on canonical carriers in `Papers/arxiv_2606_11523/Errata.lean` and sharp amended statements across the formalization modules.

---

### 1. Second Moment of the Double-Nakagami Sum $Q$

- **Source location**: `Globecom2027.tex` (`arXiv:2606.11523v1`), line 439 (Proof of Proposition 2).
- **Source text**:
  $$\mathrm{E}\Big\{\big|\sqrt{\beta_m^{\mathrm{MR}}\beta_k^{\mathrm{RK}}}\,\alpha_k Q\big|^2\Big\} = \beta_m^{\mathrm{MR}}\beta_k^{\mathrm{RK}} \alpha_k^2 N^2 z, \qquad z = \frac{1}{\tilde{f}\hat{f}}\frac{\Gamma(\tilde{f}+0.5)^2}{\Gamma(\tilde{f})^2}\frac{\Gamma(\hat{f}+0.5)^2}{\Gamma(\hat{f})^2},$$
  for $Q = \sum_{n=1}^N |g_{n,m}^{\mathrm{MR}}||g_{n,k}^{\mathrm{RK}}|$ where each term is an i.i.d. product of unit-spread Nakagami-$f$ amplitudes ($\Omega_1 = \Omega_2 = 1$).
- **Note**: For independent unit-spread random variables $X \sim \mathrm{Nakagami}(\tilde{f}, 1)$ and $Y \sim \mathrm{Nakagami}(\hat{f}, 1)$, one has $\mathbb{E}[(XY)^2] = \mathbb{E}[X^2]\mathbb{E}[Y^2] = 1$, whereas $(\mathbb{E}[XY])^2 = z(\tilde{f}, \hat{f}) < 1$ because both random variables have strictly positive variance. Expanding $Q^2$ yields
  $$(\mathbb{E}[Q])^2 = N^2 z, \qquad \mathbb{E}[Q^2] = N + N(N - 1)z = N^2 z + N(1 - z),$$
  so $\mathbb{E}[Q^2] > N^2 z$ strictly whenever $N \ge 1$ and $\tilde{f}, \hat{f} > 0$, with $\mathrm{Var}(Q) = N(1 - z) > 0$.
- **Lean counterexamples and amended statements**:
  - Concrete $N = 1$, $\tilde{f} = \hat{f} = 5$, $\alpha = 1/2$ counterexample on the product measure `nakagamiProdMeasure` (`TauCeti.Probability.nakagamiMeasure 5 1`): `nakagamiProdMeasure_scaled_secondMoment`, `nakagamiProdMeasure_paper_formula_strict_lt`, and `nakagamiProdMeasure_paper_formula_ne` in `Papers/arxiv_2606_11523/Errata.lean`.
  - General $N \ge 1$ strict gap and amended formulas: `nakagamiSum_secondMoment_gt_expectation_sq` and `nakagamiSum_expectation_sq_lt_secondMoment` (`Errata.lean`), and `nakagamiSum_secondMoment` and `nakagamiSum_variance` (`ChannelModel.lean`).

---

### 2. Centering Projection Denominator in the SDP Reformulation (Eq. (14))

- **Source location**: `Globecom2027.tex` (`arXiv:2606.11523v1`), line 536 (Eq. (14), Proof of Proposition 3).
- **Source text**:
  $$s\!\left(\mathbf{I} - \frac{1}{|\mathbf{x}|}\mathbf{1}\mathbf{1}^T\right) \preceq \mathbf{L}'(\mathbf{x}),$$
  where $\mathbf{I} \in \mathbb{R}^{V \times V}$, $\mathbf{1} \in \mathbb{R}^V$, and $\mathbf{x} \in \mathbb{R}^J$ has length $|\mathbf{x}| = J$.
- **Note**: Because $\mathbf{L}'(\mathbf{x}) \mathbf{1}_V = \mathbf{0}$, evaluating the quadratic form of $\mathbf{L}'(\mathbf{x}) - s(\mathbf{I}_V - \frac{1}{|\mathbf{x}|}\mathbf{1}_V\mathbf{1}_V^T)$ at $\mathbf{1}_V$ gives
  $$\mathbf{1}_V^T \Bigl(\mathbf{L}'(\mathbf{x}) - s\Bigl(\mathbf{I}_V - \frac{1}{J}\mathbf{1}_V\mathbf{1}_V^T\Bigr)\Bigr)\mathbf{1}_V = s |V|\Bigl(\frac{|V|}{J} - 1\Bigr).$$
  Whenever the grid size $J = |\mathbf{x}|$ exceeds the vertex count $|V|$ (such as the Section V setting $J = 40 > |V|$), this quantity is strictly negative for every $s > 0$, making the stated linear matrix inequality infeasible for all $s > 0$. The orthogonal projection onto $(\mathbb{R}\mathbf{1}_V)^\perp$ requires the vertex-count denominator $|V| = |\mathcal{V}|$ (`Matrix.centeringProj V`), i.e., $s(\mathbf{I}_V - \frac{1}{|V|}\mathbf{1}_V\mathbf{1}_V^T) \preceq \mathbf{L}'(\mathbf{x})$.
- **Lean counterexamples and amended statements**:
  - Concrete counterexample on `sampleUavNetwork` (`|V| = 5`, `J = 40`, $s = \lambda_2 > 0$): `sampleUavNetwork_sdp_grid_dim_fails`, `sampleUavNetwork_sdp_centering_holds`, and `erratum2_sdp_centering_counterexample` in `Papers/arxiv_2606_11523/Errata.lean`.
  - General sharpness and exact SDP equivalence: `sdp_centering_denominator_sharpness`, `mem_sdpFeasibleSet_iff`, and `sdp_equiv_relaxedPosition` in `Papers/arxiv_2606_11523/UavPositioning.lean`.

---

### 3. Closed-Form RIS Partitioning (Proposition 2, Eq. (5))

- **Source location**: `Globecom2027.tex` (`arXiv:2606.11523v1`), lines 428–450 (Proposition 2, Eq. (5)).
- **Source text**: For $k^* = \arg\max_{k \in \mathcal{K}_{\mathrm{RIS}}}\{\mathcal{R}_k\}$, Proposition 2 states that
  $$\alpha^*_k = \begin{cases} \sqrt{\frac{\mathcal{R}_k \gamma_{\mathrm{th}}(\tilde{\gamma} + N_0) - p\beta^{\mathrm{MK}}}{p\beta^{\mathrm{MR}}\beta_k^{\mathrm{RK}} N^2 z}}, & \text{if } k \neq k^*, \\ 1 - \sum_{k=1}^{K_{\mathrm{RIS}}-1}\alpha^*_k, & \text{if } k = k^*, \end{cases}$$
  maximizes network connectivity via maximizing the sum SINR of the newly established $\mathrm{UE} \to \mathrm{RIS} \to \mathrm{UAV}_{k \in \mathcal{K}_{\mathrm{RIS}}}$ links.
- **Discrepancies**:
  1. **Suboptimality of $k^* = \arg\max_k \mathcal{R}_k$ on heterogeneous channels**: Writing $\mathrm{SINR}_k(\alpha_k) = c_k + d_k \alpha_k^2$ with minimum required allocation $m_k$ and surplus $\Delta = 1 - \sum_{j \in S} m_j \ge 0$, the simplex sum-SINR maximizer places all surplus $\Delta$ on an index $k^*$ maximizing the marginal gain $k \mapsto d_k (2 m_k + \Delta)$, rather than $\mathcal{R}_k$. When $\beta_k^{\mathrm{RK}}$, $\beta_{m,k}^{\mathrm{MK}}$, or $\tilde{\gamma}_k$ vary across UAVs, assigning $\Delta$ to $\arg\max_k \mathcal{R}_k$ can be strictly suboptimal (`erratum3a_heterogeneous_suboptimal` on `heterogeneousChannel` in `Errata.lean`). Under uniform channel gains and interference across $S$, selecting the most reliable UAV is optimal (`closedFormPartition_mostReliable_maximizes_of_uniform` in `RisPartitioning.lean`).
  2. **Index range in the residual allocation**: The formula $1 - \sum_{k=1}^{K_{\mathrm{RIS}}-1} \alpha^*_k$ matches $1 - \sum_{k \neq k^*} \alpha^*_k$ only when $k^* = K_{\mathrm{RIS}}$; for any $k^* < K_{\mathrm{RIS}}$ it replaces $\alpha^*_{K_{\mathrm{RIS}}}$ with $\alpha^*_{k^*}$ in the sum and produces a total budget exceeding $1$ whenever $\alpha^*_{k^*} < \alpha^*_{K_{\mathrm{RIS}}}$ (`erratum3b_indexing_infeasible_fin2`, `erratum3b_concrete_fin2` in `Errata.lean`).
  3. **Unclamped radicand when the direct link satisfies the threshold**: When $p\beta_{m,k}^{\mathrm{MK}} > \mathcal{R}_k \gamma_{\mathrm{th}}(\tilde{\gamma}_k + N_0)$, the ratio inside the square root is strictly negative. The minimum feasible fraction is $m_k = 0$ ($\max(0, \cdot)$ inside the square root, matching Lean's `Real.sqrt` totalization), for which $\mathrm{SINR}_k(0) > \mathcal{R}_k \gamma_{\mathrm{th}}$ (`risPartitionMinAlpha_eq_zero_of_direct_exceeds`, `erratum3c_negative_radicand_witness` in `Errata.lean`).
  - *(Also note: the numerator in line 432 omits the subscripts $m, k$ on $\beta^{\mathrm{MK}}$ and leaves the feasibility condition $\sum_{k \in S} m_k \le 1$ implicit.)*
- **Amended theorems**: `closedFormPartition_feasible`, `closedFormPartition_maximizes_sumExpectedSinr`, `exists_closedFormPartition_maximizes_sumExpectedSinr`, and `closedFormPartition_mostReliable_maximizes_of_uniform` in `Papers/arxiv_2606_11523/RisPartitioning.lean`.

---

### 4. Spectral Perturbation Upper Bound Prefactor (Proposition 1)

- **Source location**: `Globecom2027.tex` (`arXiv:2606.11523v1`), line 397 (Proposition 1).
- **Source text**: "$\lambda_2(\mathbf{L}')$ is upper bounded by $\lambda_2(\mathbf{L}) + \mathcal{R}_k (v_m - v_k)^2$, where $v_m$ and $v_k$ are the corresponding values of $\mathrm{UE}_m$ and $\mathrm{UAV}_k$ indices of the Fiedler vector $\mathbf{v}$ of $\lambda_2(\mathbf{L})$."
- **Note**: Evaluating the Rayleigh quotient of $\mathbf{L}' = \mathbf{L} + w_{mk}\mathbf{e}_{mk}\mathbf{e}_{mk}^T$ at the unit mean-zero Fiedler eigenvector $\mathbf{v}$ yields $\lambda_2(\mathbf{L}') \le \lambda_2(\mathbf{L}) + w_{mk}(v_m - v_k)^2$, where $w_{mk} \ge 0$ is the weight of the newly added edge. Substituting node reliability $\mathcal{R}_k = \lambda_2(\mathcal{G}_{-k})$ for $w_{mk}$ does not hold in general whenever $w_{mk} > \mathcal{R}_k$; in particular, when $\mathrm{UAV}_k$ is a cut vertex so $\mathcal{G}_{-k}$ is disconnected, $\mathcal{R}_k = 0$ while adding a positive-weight edge can strictly increase $\lambda_2$.
- **Lean counterexamples and amended statements**:
  - Connected 4-vertex path `counterexamplePath4` on `Fin 1 ⊕ Fin 3` (`Sum.inl 0 — Sum.inr 1 — Sum.inr 0 — Sum.inr 2`, unit weights): removing cut vertex `Sum.inr 0` yields $\mathcal{R}_0 = 0$ (`counterexamplePath4_nodeReliability_uav0`) and $\lambda_2(\mathbf{L}) \le 3/5$ (`counterexamplePath4_algebraicConnectivity_le`), while adding a unit-weight edge `(Sum.inl 0, Sum.inr 0)` yields $\lambda_2(\mathbf{L}') \ge 1$ (`counterexamplePath4Augmented_algebraicConnectivity_ge`), giving a counterexample to Proposition 1 for every vector $\mathbf{v}$ (`erratum4_prop1_counterexample` in `Errata.lean`).
  - Amended bounds using edge weight $w_{mk}$ (and the conditional case $w_{mk} \le \mathcal{R}_k$): `erratum4_repaired_bound_on_counterexamplePath4` (`Errata.lean`), and `fiedlerValue_add_singleEdge_le` / `fiedlerValue_add_risLink_le_reliability` (`LinkSelection.lean`).

---

### 5. Positive Semidefinite Laplacian Notation ($\mathbf{L} \ge 1$ vs $\mathbf{L} \succeq \mathbf{0}$)

- **Source location**: `Globecom2027.tex` (`arXiv:2606.11523v1`), line 352 (Section III-A).
- **Source text**: "The Laplacian matrix $\mathbf{L}$ is a positive semi-definite matrix, i.e., $\mathbf{L} \geq 1$."
- **Note**: Positive semidefiniteness of a weighted graph Laplacian is $\mathbf{L} \succeq \mathbf{0}$ (`Matrix.PosSemidef`). Because $\mathbf{L}\mathbf{1}_V = \mathbf{0}$, neither Loewner dominance $\mathbf{L} \succeq \mathbf{I}$ (giving $\mathbf{1}_V^T (\mathbf{L} - \mathbf{I})\mathbf{1}_V = -|V| < 0$ for nonempty $V$) nor entrywise $\mathbf{L}_{ij} \ge 1$ (since off-diagonal entries are $-w_{ij} \le 0$) holds.
- **Lean theorems and counterexamples**: `erratum5_laplacian_posSemidef_and_not_ge_one`, `erratum5_sampleUavNetwork_not_ge_one`, and `erratum5_laplacian_entrywise_lt_one` in `Papers/arxiv_2606_11523/Errata.lean`, and `laplacianMatrix_posSemidef` in `Papers/arxiv_2606_11523/NetworkModel.lean`.

---

### Minor Notation Notes

The following typographical notations in `Globecom2027.tex` (`arXiv:2606.11523v1`) were normalized directly in the formalization without separate counterexample modules:
- **Line 318 (Eq. (1))**: The direct path-loss symbol in the aligned numerator appears as $\beta_{m,k}^{\mathrm{UK}}$ instead of $\beta_{m,k}^{\mathrm{MK}}$ (as in line 319 and Eq. (6)), and the multi-user interference denominator writes $\sum_{m' \ne m}\sqrt{\beta_{m',k}^{\mathrm{MK}}}\,g_{m',k}^{\mathrm{MK}}$ in Eq. (1) versus the squared-amplitude expected power $\sum_{m' \ne m} p\,\beta_{m',k}^{\mathrm{MK}}$ in Eq. (6) (`ChannelModel.lean` models `exactSinrDenominator` as $\sum_{m' \ne m} p\,\beta_{m',k}^{\mathrm{MK}}|g_{m',k}^{\mathrm{MK}}|^2 + N_0$).
- **Lines 328–329**: Index notation alternates between $g_{m,n,k}^{\mathrm{MRK}}$, $g_{n,m}^{\mathrm{MR}}$, and $g_{n,k}^{\mathrm{RK}}$ (line 312) versus $g_{n,k}^{\mathrm{MRK}}$, $g_n^{\mathrm{MR}}$, and $\theta_n$ aligned with $\psi_{n,j}$, while step `(a)` treats the ceiling $N_k = \lceil \alpha_k N \rceil$ continuously as $\alpha_k N$.
- **Line 365**: Writes $x_u = 0$ for the inactive case of UE assignment $x_m \in \{0, 1\}$.
- **Lines 495 (Eq. (10)), 503 (Eq. (11)), and 504–507**: The matrix factor $\mathbf{A}_j^{(k)} \mathrm{diag}(w_j^{(k)}) \mathbf{A}_j^{(k)}$ omits the trailing transpose ${}^T$ (cf. Eq. (2) at line 349), and line 504 writes $(\mathbf{x} \otimes \mathbf{1}_V)\Delta$ instead of $(\mathbf{x}^T \otimes \mathbf{I}_V)\Delta = \sum_i x_i \mathbf{L}_i$ (`gridLaplacian` in `UavPositioning.lean`).

## Source & Attribution

- **Title**: *Maximizing Connectivity of Uplink RIS-Assisted UAV Networks*
- **Author(s)**: Mohammed Saif, Shahrokh Valaee
- **Copyright**: Copyright © 2026 Mohammed Saif, Shahrokh Valaee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.11523 (`arXiv:2606.11523v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification Status

- **Compiled source**: `Globecom2027.tex` (`arXiv:2606.11523v1`, 707 compiled lines ending at `\end{document}`).
- **Axioms**: Every theorem and lemma in `Papers.arxiv_2606_11523` and the supporting module `PaperLib.Combinatorics.SpectralGraph.WeightedConnectivity` uses only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Formalized analytical content**:
  - Physical channel model, coherent RIS phase alignment, exact SINR (Eq. (1)), expected SINR (Eq. (6)), and exact double-Nakagami-$f$ first/second moments and variance via `TauCeti.Probability.nakagamiMeasure` (Section II).
  - Weighted graph incidence Laplacian (Eq. (2)), SNR-threshold network construction, vertex-deletion node reliability $\mathcal{R}_k = \lambda_2(\mathcal{G}_{-k})$, joint problem formulation (Eq. (3)), and variational Rayleigh Fiedler characterizations (Eqs. (8)–(9)) via `ElectricalNetwork.ResistorNetwork`, `Matrix.fiedlerValue`, and `Matrix.centeringProj` (Section III & Section IV-C).
  - First-order spectral perturbation upper bounds and greedy UE-RIS-UAV link selection preserving single-UE association and $\le K_{\mathrm{RIS}}$ budget (Section IV-A, Proposition 1).
  - Closed-form RIS element partitioning (Eq. (5)), quadratic sum-SINR optimality over the simplex, and symmetric-channel specialization (Section IV-B, Proposition 2).
  - Discretized 3D UAV grid pencil (Eqs. (10)–(11)), convex box relaxation (Eq. (13)), concavity of $\lambda_2(\mathbf{L}'(\mathbf{x}))$, exact semidefinite programming reformulation (Eq. (14)), and top-$K_{\mathrm{RIS}}$ rounding optimality (Section IV-C, Proposition 3).
  - Alternating three-subproblem step yielding a jointly feasible schedule (`IsJointFeasible`), monotone-guarded outer loop convergence (`tendsto_monotoneOuterFiedler`), and an explicit 5-node 3D witness matching Section V parameters (Section IV & Section V).
  - Five source statement/proof discrepancies verified with compiling canonical-carrier counterexamples and sharp amended theorems (documented in `## Formalization Notes` and `Papers/arxiv_2606_11523/Errata.lean`).
- **Out-of-scope empirical/numerical aspects**:
  - Section V Monte Carlo simulations, MATLAB/CVX numerical plots (Figs. 1–3, included from `Fig3aa.tex`, `Fig3b.tex`, `Fig3c.tex`, `Fig3cc.tex`, `Fig4b.tex`), and empirical benchmark comparisons (Section V) are simulation studies rather than formal mathematical theorems.
  - Likewise, the numerical claim that ignoring the non-aligned phase terms in Eq. (1) has minimal impact is an empirical observation in the source.
  - Because alternating heuristic updates of discrete link selection and top-$K_{\mathrm{RIS}}$ rounding are not unconditionally monotone at every outer iteration, outer convergence is formalized under a monotone acceptance guard (`monotoneOuterNetwork` / `monotoneOuterFiedler`).

## Module Map

| Source section | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Mathematical prerequisites | `PaperLib.Combinatorics.SpectralGraph.WeightedConnectivity` | `Matrix.fiedlerValue`, weighted `ResistorNetwork.algebraicConnectivity`, eigenvector attainment, connectivity iff, perturbation upper bounds, `Matrix.lmiEval` concavity, exact centering-projection LMI equivalence, denominator sharpness |
| Section II (Eq. (1), Eq. (6)) | `Papers/arxiv_2606_11523/ChannelModel.lean` | `UplinkRisChannel`, `cascadedGain`, `polarChannel`, `cascaded_phase_alignment`, `mul_cascaded_exp_alignedPhase`, `exactSinr`, `expectedSinr`, `nakagamiProductFactor`, double-Nakagami moments `nakagamiSum_expectation_sq`, `nakagamiSum_secondMoment`, `nakagamiSum_variance` |
| Section III (Eq. (2), Eq. (3)) & Eqs. (8)–(9) | `Papers/arxiv_2606_11523/NetworkModel.lean` | `WeightedEdgeList`, `edgeIncidenceMatrix`, `incidence_mul_diagonal_mul_transpose_eq_laplacianMatrix`, `snrThresholdNetwork`, `nodeReliability`, `distancePathLoss`, `channelAtUavPos`, `JointSchedule`, `IsStaticJointFeasible`, `IsJointFeasible`, `fiedlerValue_eq_sInf_rayleigh`, `fiedlerValue_isLeast_rayleigh` |
| Section IV-A (Proposition 1, greedy link selection) | `Papers/arxiv_2606_11523/LinkSelection.lean` | `fiedlerVector`, `fiedlerValue_add_singleEdge_le`, `fiedlerValue_add_risLink_le_reliability`, `risLinkStarNetwork`, `perturbationGainMetric`, `greedyStepLink`, `greedyLinkSequence`, `greedyLinkSequence_p0_budget`, `sampleUavNetwork_greedyRun_summary` |
| Section IV-B (Proposition 2, Eq. (4), Eq. (5)) | `Papers/arxiv_2606_11523/RisPartitioning.lean` | `IsRisPartitionFeasible`, `risPartitionNetwork`, `risPartitionObjective`, `sumExpectedSinr`, `risPartitionMinAlpha`, `expectedSinr_ge_threshold_iff`, `closedFormPartition`, `closedFormPartition_maximizes_sumExpectedSinr`, `closedFormPartition_mostReliable_maximizes_of_uniform`, `closedFormPartition_singleton_maximizes_risPartitionObjective` |
| Section IV-C (Eq. (7), Eqs. (10)–(14), Proposition 3, rounding) | `Papers/arxiv_2606_11523/UavPositioning.lean` | `uniformGrid3D`, `gridLaplacian`, `binaryPositionSet`, `relaxedPositionSet`, `concaveOn_fiedlerValue_gridLaplacian`, `sdpFeasibleSet`, `sdp_equiv_relaxedPosition`, `sdp_centering_denominator_sharpness`, `roundTopK`, `sum_mul_roundTopK_ge`, `l1Dist_roundTopK_le` |
| Section IV alternating framework | `Papers/arxiv_2606_11523/IterativeFramework.lean` | `alternatingStepLinks`, `alternatingStepPartition`, `alternatingStepJointSchedule`, `alternatingStep_isStaticJointFeasible`, `alternatingStep_isJointFeasible`, `monotoneOuterFiedler`, `tendsto_monotoneOuterFiedler` |
| Section V 5-node 3D witness | `Papers/arxiv_2606_11523/SectionVWitness.lean` | `sampleSectionVUePos`, `sampleSectionVRisPos`, `sampleSectionVUavPos`, `sampleSectionVNakagamiFactor`, `sampleSectionVChannel`, `sampleSectionVJointSchedule`, `sampleSectionVJointWitness` |
| Source discrepancies | `Papers/arxiv_2606_11523/Errata.lean` | Canonical-carrier counterexamples and amended theorems for all five verified discrepancies in `arXiv:2606.11523v1` |
| Root export | `Papers/arxiv_2606_11523.lean` | Umbrella export of all eight paper modules |
