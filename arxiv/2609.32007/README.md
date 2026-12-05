# Interactive Proofs of Proximity for Model Evaluation (`arXiv:2609.32007`)

Lean 4 formalization of *"Interactive Proofs of Proximity for Model Evaluation"* by Geoffroy
Couteau, Nikolas Melissaris, and Tamara Paris (`arXiv:2609.32007`, 2026) inside namespace
`Papers.arxiv_2609_32007`, verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Interactive Proofs of Proximity for Model Evaluation*
- **Author(s)**: Geoffroy Couteau, Nikolas Melissaris, Tamara Paris
- **Copyright**: Copyright © 2026 Geoffroy Couteau, Nikolas Melissaris, Tamara Paris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.32007 (`arXiv:2609.32007`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream & Shared-Library Foundations

- **`Mathlib`, `Cslib`, & `CslibFrontier` reuse**: discrete probability distributions (`PMF`,
  `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.uniformOfFinset`), total
  variation metric (`Cslib.Probability.StatisticalDistance`), independent product and i.i.d. laws
  (`CslibFrontier.Probability.Product`, `CslibFrontier.Probability.IID`), `k`-wise independent hash
  families (`CslibFrontier.Probability.KWiseIndependent`), Hoeffding concentration
  (`CslibFrontier.Probability.Concentration`), finite-field extensions (`GaloisField`) for affine
  pairwise-independent random tapes over $\mathbb{F}_{2^s}$, and real convexity/calculus for KL and
  moment-generating-function inequalities.
- **`PaperLib` probability leaves** (`namespace PaperLib.Probability`):
  - `PaperLib/Probability/Concentration/AdaptedBernoulli.lean`: adapted sequential Bernoulli
    trajectories (`seqRun`, `flagCount`) with Freedman upper-tail (`seqRun_flagCount_ge_le`,
    `seqRun_flagCount_gt_le`) and multiplicative Chernoff lower-tail (`seqRun_flagCount_le_le`)
    concentration, `t`-wise independent finite `PMF`s (`IsTIndependentPMF`) with Chebyshev tail
    bounds, and Carathéodory sparse-support existence (`exists_isTIndependentPMF_card_le`,
    `exists_pairwiseIndependentPMF_card_le`).
  - `PaperLib/Probability/Concentration/DiscreteDivergence.lean`: finite-support total
    variation distance (`pmfTV`), binary and discrete KL divergence (`binaryKL`, `pmfKL`),
    Pinsker's inequality (`two_mul_pmfTV_sq_le_pmfKL`), Bretagnolle–Huber (`bretagnolle_huber_pmf`),
    data processing (`pmfTV_bind_le`, `pmfKL_map_le`, `pmfKL_bind_le`), i.i.d. sampling
    (`iidSamples`) and KL tensorization (`pmfKL_iidSamples_le`), and deterministic adaptive
    query-tree KL/Pinsker lower bounds on uniform Hamming slices (`QueryTree`,
    `queryTree_uniformSlice_kl_le`, `queryTree_uniformSlice_pinsker`).

## Module Structure

| Module | Paper Section(s) | Main Formalized Content |
| --- | --- | --- |
| `Papers/arxiv_2609_32007.lean` | All | Public umbrella exporting every module of `Papers.arxiv_2609_32007` |
| `Papers/arxiv_2609_32007/Defs.lean` | §2.1, §4.1 | `relHammingWeight`, `stringPropDist_hammingWeightSet`, `weightedHammingWeight`, `dwHWDist_eq_tvDist_bernoulli`, `IsTIndependent`, `exists_gf2_pairwiseIndependent_tapes`, `IsGrayBoxSampler` |
| `Papers/arxiv_2609_32007/Protocol.lean` | §2.2, §4.1 | `OracleProg`, `OracleProtocol`, `CheatingProver`, Defs 2.1 (`IsTolerantIPPWithErrors`, `IsTolerantIPP`), 2.2 (`IsDoublySublinear`), 2.3 (`IsBlackBoxDWHWIPPWithErrors`), 4.1 (`IsBlackBoxDWHWIPP`), 4.2–4.3 (`IsGrayBoxDWHWIPP`), Remarks 2.4 & 4.1 |
| `Papers/arxiv_2609_32007/ProtocolReductions.lean` | §3.1, §4.1, App. B | `OracleProtocol.exists_preSample_kernel`, `OracleProtocol.exists_verifier_queryTree`, `OracleProtocol.exists_combined_queryTree`, Yao flattening from interactive oracle protocols against adaptive provers to distributions over deterministic `QueryTree`s |
| `Papers/arxiv_2609_32007/ExactHammingWeight.lean` | §3, §4.1 | `intervalHW`, `exactHWLogIPP`, `exactHWLogIPP_spec`, `exactHWLogIPP_sound_of_dist_ge` ($\lceil\log_2 m\rceil$-round exact Hamming-weight IPP) |
| `Papers/arxiv_2609_32007/OneRoundSubprotocol.lean` | §3.1.1 | `oneRoundCheckProg`, `oneRoundCheck_complete`, `oneRoundCheck_sound`, `oneRound_canonical_complexity` (multi-scale $\tilde{O}(1/g^{4/3})$ one-round exact Hamming-weight checker) |
| `Papers/arxiv_2609_32007/HammingWeight.lean` | §1.1, §3 | `sampleAndVerify`, Theorem 3.1 (`sampleAndVerify_spec`, `sampleAndVerify_isHWIPP`) + introductory informal theorem, Corollary 3.2 (`logRoundHW_isHWIPP`) |
| `Papers/arxiv_2609_32007/HammingWeightOptimality.lean` | §3.1–§3.2 | Corollary 3.2 (`logRoundHW_isDoublySublinear`), `oneRoundHWProto`, Theorem 3.4 (`oneRoundHW_isHWIPP`, `oneRoundHW_isDoublySublinear`), Proposition 3.5 (`hw_query_lower_bounds`, `hw_prover_query_lb_of_subquadratic_verifier`), Proposition 3.6 (`hw_no_perfect_completeness`, `hw_no_perfect_completeness_dsIPP`) & Remark 3.7 |
| `Papers/arxiv_2609_32007/WeightedHammingWeight.lean` | §4.1.1 | `piWMBB`, Theorem 4.4 (`piWMBB_spec`, `piWMBB_isBlackBoxDWHWIPP`), Theorem 4.5 (`blackBox_sample_lower_bound`), Remarks 4.6 (`blackBox_boundary_tester_spec`) & 4.7 (`blackBox_sample_lower_bound_log_delta`), Corollary 4.8 (`blackBox_sample_complexity_optimal`) |
| `Papers/arxiv_2609_32007/GrayBoxWeight.lean` | §§4.1.2–4.1.3 | Lemma 4.10 (`grayBox_pullback_weight`), `grayBoxTransfer`, Theorem 4.11 (`piWMGB_spec`, `grayBox_oneRound_isDWHWIPP`), Proposition 4.12 (`publicAuditProtocol`, `reusable_audit_set`) |
| `Papers/arxiv_2609_32007/EvaluatorDisagreement.lean` | §§4.2.1–4.2.2, App. A | `ScoreGrid`, Def 4.13 (`HasBoundedMismatch`), Lemma 4.14 (`fixed_mismatch_mean_le`), Eq. (1) (`randScoreCmp_prob_eq`), `one_convex_descent`, Lemma 4.15 (`one_robust_descent`), Lemma A.1 (`one_banded_descent`) |
| `Papers/arxiv_2609_32007/SeqDescentCore.lean` | §4.2.3, App. A | `seqDescentFixed`, `seqDescentFixed_complexity`, bounded Hoeffding & Chernoff lower-tail inequalities, coin-splitting helpers |
| `Papers/arxiv_2609_32007/SeqDescentSoundness.lean` | §4.2.3, App. A | `seqDescentFixed_spec` (honest Freedman completeness and universal adaptive cheating-prover soundness) |
| `Papers/arxiv_2609_32007/MismatchProtocols.lean` | §4.2.3, App. A | `wrapSeqDescentBB`, `piMisBB` & Theorem 4.16 (`piMisBB_spec`), Corollary 4.17 (`piMisBB_fixed_fraction`), `piBandBB` & Theorem A.2 (`piBandBB_spec`, Remark 4.18) |
| `Papers/arxiv_2609_32007/GrayBoxMismatch.lean` | §4.2.4 | `simGrayBoxScore`, `liftScoreProgGB`, Corollary 4.19 (`piMisGB_spec`, gray-box protocol $\Pi_{\mathrm{mis}}^{\mathrm{GB}}$) |
| `Papers/arxiv_2609_32007/MismatchLowerBounds.lean` | App. B.1–B.3 | `kappaStar`, `etaStar`, `etaZero`, Lemma B.1 (`reachable_means_diff_le`), Theorem B.2 (`mismatch_impossibility`), Theorem B.3 (`mismatch_sample_lower_bound`), Proposition B.4 (`mismatch_query_reduction`) |
| `Papers/arxiv_2609_32007/MismatchOptimality.lean` | App. B.3 | Theorem B.5 (`mismatch_disagreement_query_lb`, $\Omega(\rho / \eta_0^2)$) and Corollary B.6 (`mismatch_query_landscape`, tight $\Theta(1/g + \rho / \eta_0^2)$ query landscape) |
| `Papers/arxiv_2609_32007/Applications.lean` | §§5.1–5.5 | Generated prompt-evaluator audit reduction (§5.1), reusable audit benchmarks (§5.2), accuracy/conditional rates/fairness and §5.4.1 footnote TV separation (`statParity_diff_and_ratio_not_tv`), scalar score lifting (§5.4.2), binned calibration (§5.4.3), perturbation robustness (§5.4.4), TV-certified distribution shift (§5.5), and intended-domain joint non-vacuity (`nonvacuity_mismatch_and_hw_protocols`) |
