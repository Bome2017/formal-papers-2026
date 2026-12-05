# Communication-Efficient Federated AUC Maximization with Cyclic Client Participation

Lean 4 formalization of *Communication-Efficient Federated AUC Maximization with Cyclic Client Participation* (`arXiv:2601.01649v1`, TMLR 2026). All compiled theoretical results—including the minimax formulation (`CyCp-Minimax` / `OSFM`, Theorem 4.5), the general pairwise surrogate formulation (`CyCP-Pairwise` / `OSFP`, Theorems 5.2 and 5.3), the Ying et al. (2016) squared-surrogate minimax equivalence, and the Appendix G pairwise loss verifications—are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms. Clarifications and sharp refinements for literal source hypotheses (paired with compiling counterexamples and non-degenerate `d = 2` joint witnesses) are documented in `## Formalization Notes` below.

## Source & Attribution

- **Title**: *Communication-Efficient Federated AUC Maximization with Cyclic Client Participation*
- **Author(s)**: Umesh Vangapally, Wenhan Wu, Chen Chen, Zhishuai Guo
- **Copyright**: Copyright © 2026 Umesh Vangapally, Wenhan Wu, Chen Chen, Zhishuai Guo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.01649 (`arXiv:2601.01649v1`); published in *Transactions on Machine Learning Research (TMLR)*, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper studies federated deep AUC maximization under cyclic client-group participation: `N = K * G₀` clients are partitioned into `K` groups of size `G₀`, groups participate cyclically `k = 0, ..., K - 1` within each cycle-epoch, and `M ≤ G₀` clients are sampled without replacement per group round for `I` local stochastic steps.

1. **Minimax AUC Maximization (Section 4 & Appendix B):**
   * Algorithm 1 (`OSFM`) and Algorithm 2 (`CyCp-Minimax`) solve proximally regularized stage subproblems with `γ = 2 ℓ`.
   * We prove the exact one-stage splitting lemma (Lemma 4.2 / Lemma B.3: `minimax_one_stage_split`), virtual ghost-sequence drift and epoch bounds (Lemma 4.3: `osfm_client_drift_sq_le`, `osfm_epoch_A1_bound`; Lemma B.4: `osfm_epoch_A2_bound`), exact without-replacement anchor-gradient unbiasedness and variance (`osfm_anchorGradV_var_le_general`, `osfm_anchorGradV_var_le_fullGroup`), the single-stage convergence bound (Lemma 4.4 / Lemma B.5: `osfm_one_stage_general`, `osfm_one_stage_fullGroup`, `osfm_one_stage_gap_fullGroup`), and the full multi-stage convergence and complexity guarantees of Theorem 4.5 (`cycpMinimax_convergence`, `cycpMinimax_stage_count_suffices`, `cycpMinimax_iteration_complexity`, `cycpMinimax_communication_complexity`), achieving `Õ(L̂ / (μ² M ε))` iterations (linear speedup in `M`) and `Õ(K / (μ^{3/2} ε^{1/2}))` communications.
2. **Pairwise AUC Maximization (Section 5, Appendices C–D & Appendix G):**
   * Algorithm 3 (`OSFP`) decouples positive/negative client pairs via active-passive prediction buffers shuffled across epochs by independent uniform random permutations, and Algorithm 4 (`CyCP-Pairwise`) applies multi-stage restarts under the Polyak–Łojasiewicz (PL) condition.
   * We prove the composite gradient smoothness bound (`PairwiseAssumptions.globalObj_isSmooth`), exact two-epoch Hoeffding random-permutation plus without-replacement variance bounds (`osfp_anchorGrad_var_le_general`, `osfp_anchorGrad_var_le_fullGroup`), nonconvex convergence and complexity of Theorem 5.2 (`osfp_convergence_general`, `osfp_convergence_fullGroup`, `osfp_iteration_communication_complexity` giving `O(1 / (M ε⁴))` iterations and `O(K / ε³)` communications), PL convergence and complexity of Theorem 5.3 (`cycpPairwise_pl_convergence`, `cycpPairwise_pl_stage_count_suffices`, `cycpPairwise_pl_iteration_complexity`, `cycpPairwise_pl_communication_complexity` giving `O(1 / (μ² M ε))` iterations and `O(K / (μ^{3/2} ε^{1/2}))` communications), and Appendix G's verification of Assumption 5.1(i) for pairwise logistic and sigmoid losses (`pairwiseLogisticLoss_ass2i`, `pairwiseSigmoidLoss_ass2i`).

## Module Structure

All declarations live in `namespace Papers.arxiv_2601_01649` and are re-exported by `Papers/arxiv_2601_01649.lean`:

| Module | Contents |
| :--- | :--- |
| `ProbabilityTools.lean` | Finite-`PMF` expectation (`pmfExp`, `pmfExpVec`, `pmfExpInf`), `PMF.pi` coordinate disintegration, exact without-replacement sampling (`SubsetCard`, `uniformSubsetPMF`, `finPopFactor`), and Hoeffding random-permutation mean/variance. |
| `ConvexTools.lean` | `IsSmooth`, `SatisfiesPLOn`/`SatisfiesPL`, Nesterov gradient self-boundedness, global impossibility theorems, and Ying et al. (2016) squared-surrogate minimax equivalence. |
| `MinimaxDefs.lean` | `FederatedMinimaxObj`, `MinimaxAssumptions` (Assumption 4.1), `IntraGroupHeterogeneity`, `OsfmStageGradBound`, Algorithms 1 (`FederatedMinimaxObj.osfmOutputPMF`) and 2 (`FederatedMinimaxObj.cycpMinimaxPMF`), virtual sequences. |
| `MinimaxSplit.lean` | Smoothness/strong-convexity inheritance, Yan et al. (2020) Lemmas B.1 & B.2, Lemma 4.2 / Lemma B.3 (`minimax_epoch_split`, `minimax_one_stage_split`). |
| `MinimaxVariance.lean` | Anchor-gradient unbiasedness and variance bounds for all `1 ≤ M ≤ G₀` and full-group `M = G₀`. |
| `MinimaxOneStage.lean` | Client drift (`osfm_client_drift_sq_le`), virtual bounds (Lemma 4.3: `osfm_epoch_A1_bound`, Lemma B.4: `osfm_epoch_A2_bound`), Lemma 4.4 / Lemma B.5 (`osfm_one_stage_general`, `osfm_one_stage_fullGroup`, `osfm_one_stage_gap_fullGroup`). |
| `MinimaxTheorem.lean` | Theorem 4.5 (`cycpMinimax_convergence`, `cycpMinimax_stage_count_suffices`, `cycpMinimax_iteration_complexity`, `cycpMinimax_communication_complexity`). |
| `PairwiseDefs.lean` | `FederatedPairwiseObj`, `PairwiseAssumptions` (Assumption 5.1), derived smoothness (`PairwiseAssumptions.globalObj_isSmooth`), `OsfpEpochSample`, Algorithms 3 (`FederatedPairwiseObj.osfpRandOutputPMF`) and 4 (`FederatedPairwiseObj.cycpPairwisePMF`), Appendix G losses. |
| `PairwiseAnchor.lean` | Two-epoch conditioning, anchor gradients (`osfpAnchorG1`, `osfpAnchorG2`, `osfpAnchorGrad`), unbiasedness, and slot variance bounds. |
| `PairwiseVariance.lean` | General `1 ≤ M ≤ G₀` and full-group (`M = G₀`) anchor-gradient variance bounds combining without-replacement sampling and Hoeffding permutations. |
| `PairwiseTheorem.lean` | Theorem 5.2 (`osfp_convergence_general`, `osfp_convergence_fullGroup`, `osfp_iteration_communication_complexity`) and Theorem 5.3 (`cycpPairwise_pl_convergence`, `cycpPairwise_pl_stage_count_suffices`, `cycpPairwise_pl_iteration_complexity`, `cycpPairwise_pl_communication_complexity`). |
| `Counterexamples.lean` | Compiling counterexamples documenting the partial-group (`M < G₀`) variance requirement and Algorithm 1 epoch-boundary averaging requirement. |
| `JointWitnesses.lean` | Non-degenerate `d = 2` joint satisfiability witnesses (`minimax_joint_witness`, `pairwise_joint_witness`) inhabiting all main convergence theorems. |

## Main Results

Every compiled mathematical definition, assumption, algorithm, lemma, theorem, remark, and loss verification in `main.tex` (`arXiv:2601.01649v1`) maps 1:1 to the following declarations in `namespace Papers.arxiv_2601_01649`:

| Source item (`main.tex` line) | Lean declaration(s) |
| :--- | :--- |
| Section 3 preliminaries (L704–732) | `IsSmooth`, `SatisfiesPLOn`, `SatisfiesPL` |
| Squared AUC minimax equivalence (L736–748) | `aucSquaredSurrogate`, `aucMinimaxSample`, `aucMinimaxObj`, `aucMinimaxObj_strongConcave`, `aucMinimaxObj_saddle_eq_squared` |
| Federated minimax objective (L753–780) | `FederatedMinimaxObj`, `FederatedMinimaxObj.globalObj`, `FederatedMinimaxObj.stageGlobalObj`, `FederatedMinimaxObj.phi`, `FederatedMinimaxObj.stagePhi` |
| Assumption 4.1 (L784–796) | `MinimaxAssumptions`, `OsfmStageGradBound`, `IntraGroupHeterogeneity` |
| Remark on proximal strong convexity (L797–799) | `IsSmooth.strongConvexOn_prox`, `MinimaxAssumptions.stageGlobalObj_strongConvex_v` |
| Algorithm 1 (OSFM, L802–829) | `OsfmEpochSample`, `FederatedMinimaxObj.osfmEpochDist`, `FederatedMinimaxObj.osfmLocalIter`, `FederatedMinimaxObj.osfmGroupRound`, `FederatedMinimaxObj.osfmEpochStep`, `FederatedMinimaxObj.osfmAvgOutput`, `FederatedMinimaxObj.osfmOutputPMF` |
| Algorithm 2 (CyCp-Minimax, L831–839) | `FederatedMinimaxObj.cycpMinimaxPMF` |
| Lemma 4.2 / Lemma B.3 (L842–859, 1308–1449) | `minimax_epoch_split`, `minimax_one_stage_split` |
| Lemma 4.3 (L865–886, 1451–1581) | `osfm_client_drift_sq_le`, `osfm_avgGradV_sub_anchor_sq_le`, `osfm_epoch_A1_bound` |
| Lemma B.4 (L1583–1602) | `osfm_avgGradAlpha_sub_anchor_sq_le`, `osfm_epoch_A2_bound` |
| Lemma 4.4 / Lemma B.5 (L891–900, 1613–1670) | `osfm_one_stage_general`, `osfm_one_stage_fullGroup`, `osfm_one_stage_fullGroup_random`, `osfm_one_stage_gap_fullGroup` |
| Lemma B.1 (Yan et al., L1275–1294) | `yan_lemma1_distance_le_gap`, `yan_lemma1_stageGap` |
| Lemma B.2 (Yan et al., L1297–1303) | `yan_lemma5_gap_lower_bound` |
| Theorem 4.5 (L905–914, 1672–1874) | `cycpMinimax_convergence`, `cycpMinimax_stage_count_suffices`, `cycpMinimax_iteration_complexity`, `cycpMinimax_communication_complexity` |
| Federated pairwise objective (L926–956) | `FederatedPairwiseObj`, `FederatedPairwiseObj.globalObj`, `FederatedPairwiseObj.G1`, `FederatedPairwiseObj.G2`, `FederatedPairwiseObj.hasGradientAt_globalObj` |
| Algorithm 3 (OSFP, L964–1007) | `OsfpEpochSample`, `FederatedPairwiseObj.osfpEpochDist`, `FederatedPairwiseObj.osfpLocalIter`, `FederatedPairwiseObj.osfpGroupPrefix`, `FederatedPairwiseObj.osfpEpochState`, `FederatedPairwiseObj.osfpRandOutputPMF` |
| Algorithm 4 (CyCP-Pairwise, L1009–1019) | `FederatedPairwiseObj.cycpPairwisePMF` |
| Assumption 5.1 (L1023–1029) | `PairwiseAssumptions`, `PairwiseAssumptions.G1_lip`, `PairwiseAssumptions.G2_lip`, `PairwiseAssumptions.globalObj_isSmooth` |
| Theorem 5.2 & Remark (L1031–1044, 1877–2045) | `osfp_convergence_general`, `osfp_convergence_fullGroup`, `osfp_iteration_communication_complexity` |
| Theorem 5.3 & Remark (L1048–1055, 2049–2089) | `cycpPairwise_pl_convergence`, `cycpPairwise_pl_stage_count_suffices`, `cycpPairwise_pl_iteration_complexity`, `cycpPairwise_pl_communication_complexity` |
| Appendix G (L2668–2686) | `pairwiseLogisticLoss`, `pairwiseSigmoidLoss`, `pairwiseLogisticLoss_ass2i`, `pairwiseSigmoidLoss_ass2i` |

## Formalization Notes

During formalization of `arXiv:2601.01649v1`, we verified the exact hypotheses required by each proof and documented four points where literal wording in `main.tex` requires slight refinement to hold in full mathematical generality. Each note is paired with a compiling theorem under standard Lean axioms and a sharp formalized repair (plus non-degenerate `d = 2` joint satisfiability witnesses `minimax_joint_witness` and `pairwise_joint_witness`):

1. **Trajectory gradient bound in Assumption 4.1(iv) (`main.tex:787`) and local PL in Theorem 5.3 (`main.tex:1048`):**
   * On any nontrivial real Hilbert space, a globally `m`-strongly convex differentiable function (`m > 0`) cannot have a globally bounded gradient norm (`Papers.arxiv_2601_01649.not_bdd_gradient_of_strongConvexOn`), so Assumption 4.1(iv) on the proximally regularized stage subproblem `f^s` cannot hold simultaneously on all of `ℝ^{d+2}`. We therefore separate Assumption 4.1(iv) as an explicit trajectory gradient bound `OsfmStageGradBound` along the stage iterates.
   * Similarly, any `L`-smooth function bounded below that satisfies both a global gradient bound (implied by Assumption 5.1(i)–(ii)) and a global `μ`-PL condition (`μ > 0`) on all of `ℝ^d` must be constant (`Papers.arxiv_2601_01649.eq_const_of_isSmooth_bdd_gradient_satisfiesPL`). We therefore formulate Theorem 5.3 (`cycpPairwise_pl_convergence`) using `SatisfiesPLOn S μ P.globalObj fInf` on a domain `S` containing the algorithm's iterates.
   * Both refined formulations are non-vacuously inhabited on non-constant `d = 2` objectives via forward-invariant balls (`minimax_joint_witness`, `pairwise_joint_witness`).

2. **Client-sampling variance under partial-group participation (`M < G₀`) in Lemma 4.4 / Lemma B.5 (`main.tex:891–900, 1613–1670`) and Theorem 5.2 (`main.tex:1031–1040, 1877–2045`):**
   * When `M < G₀`, sampling `M` clients uniformly without replacement from `G₀` heterogeneous clients in a group introduces a finite-population variance term proportional to `finPopFactor G₀ M = (G₀ - M) / (M (G₀ - 1))`, which does not vanish when `σ = 0`.
   * Two compiling counterexamples—`Papers.arxiv_2601_01649.counterexample_osfm_partial_group` and `Papers.arxiv_2601_01649.counterexample_osfp_partial_group`—show that at `K = 1, G₀ = 2, M = 1, σ = 0`, omitting this finite-population client-sampling variance term fails for every constant `C : ℝ`.
   * We formalize both the exact general `1 ≤ M ≤ G₀` bounds with the explicit `finPopFactor G₀ M` term (`osfm_one_stage_general`, `osfp_convergence_general`) and the exact full-group (`M = G₀`) theorems (`osfm_one_stage_fullGroup`, `cycpMinimax_convergence`, `osfp_convergence_fullGroup`, `cycpPairwise_pl_convergence`), where `finPopFactor G₀ G₀ = 0` recovers the paper's stated bounds verbatim.

3. **Epoch-boundary averaging in Algorithm 1 (`main.tex:818`) vs. Lemma 4.2 / Lemma B.3 (`main.tex:1314, 1335`):**
   * Algorithm 1 line 818 states the returned average as a double average over epochs and groups `(E K)⁻¹ ∑_{e, k} (v^{e, k}, α^{e, k})`, whereas Lemma 4.2 / Lemma B.3 (`main.tex:1314, 1335`) applies Jensen's inequality to the epoch-boundary average `E⁻¹ ∑_{e=0}^{E-1} (v^{e+1, 0}, α^{e+1, 0})`.
   * `Papers.arxiv_2601_01649.counterexample_osfm_double_average_jensen` verifies that at `K = 2, G₀ = M = I = E = 1, σ = 0, η = 1/40`, both 0-indexed and 1-indexed double averages strictly exceed the stage objective at the epoch-boundary output, so `osfmAvgOutput` adopts the epoch-boundary average used in Lemma B.3's proof.

4. **Schedule notation in Theorem 5.3 (`main.tex:1051, 2074–2088`):**
   * Theorem 5.3's statement writes `I_s = Θ(1 / √(K η_s))` whereas its proof (`main.tex:2074`) uses `I_s = O(σ² / (M K √(μ ε_s))) = Θ(1 / (K √(M η_s)))`, and `main.tex:2080` sums `I_s E_s` omitting the factor `K` per epoch while still stating the true total iteration complexity `∑ E_s K I_s = O(1 / (μ² M ε))`. Our formalized complexity bounds (`cycpPairwise_pl_iteration_complexity`, `cycpPairwise_pl_communication_complexity`) use the exact `K` and `√M` factors consistent with the proof and stated `O(1 / (μ² M ε))` and `O(K / (μ^{3/2} ε^{1/2}))` rates.
   * Note that lines `2091–2563` of `main.tex` are enclosed in `\iffalse ... \fi` and are excluded from the compiled paper.
