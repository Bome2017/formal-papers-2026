# Resource-efficient Semantic Coding Schemes with Manifold-constrained Hyper-connections (`arXiv:2608.13253v1`)

Lean 4 formalization of the mathematical architecture and theoretical analysis of Jingwen Fu and
Ming Xiao, *"Resource-efficient Semantic Coding Schemes with Manifold-constrained
Hyper-connections"* (`arXiv:2608.13253v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry` declarations and zero custom axioms or
megatheorems.

## Formalization Notes

The notes below record one compiled mathematical statement/proof discrepancy in Jingwen Fu and Ming
Xiao, *"Resource-efficient Semantic Coding Schemes with Manifold-constrained Hyper-connections"*
(`arXiv:2608.13253v1`, `bare_jrnl.tex`), together with its compiling counterexample and sharp
repair in `Papers.arxiv_2608_13253`.

---

### 1. Single-Stream Weight Assignment vs. Replicated Stream Expansion in Lemma 1

- **Source location**: `bare_jrnl.tex`, Section V-C,
  Lemma 1 (lines 672–677), in conjunction with Section IV-A
  stream expansion (line 378) and stream reduction (line 394).
- **Source statement and proof sketch**: Lemma 1 asserts $\mathcal{F}_{\mathrm{base}} \subseteq
  \mathcal{F}_{\mathrm{mHC}}$ by arguing: *"Since $\mathbf{I} \in \mathcal{DS}_S$, choosing
  $\mathbf{H}^{\mathrm{res}}_l = \mathbf{I}$ for all layers and assigning the pre/post-mixing
  weights to one stream makes the mHC layer reduce to the standard residual layer, up to a fixed
  scaling that can be absorbed by the channel encoder parameters."*
- **Mathematical discrepancy for $S \ge 2$ streams**:
  1. In Section IV-A (`bare_jrnl.tex`, line 378), stream expansion replicates the input token
     embedding $\mathbf{x} \in \mathbb{R}^d$ across all $S$ streams: $(\mathbf{x}_0)_s = \mathbf{x}$
     for every $s \in \{1, \dots, S\}$. Under $\mathbf{H}^{\mathrm{res}}_l = \mathbf{I}_S$ and
     single-stream weights $\mathbf{H}^{\mathrm{pre}}_l = \mathbf{H}^{\mathrm{post}}_l =
     \mathbf{e}_{s_0}$, stream $s_0$ follows the standard residual recursion
     $(\mathbf{x}_L)_{s_0} = \mathbf{x}^{\mathrm{base}}_L(\mathbf{x})$, while each of the remaining
     $S - 1$ streams stays unchanged at $(\mathbf{x}_L)_s = \mathbf{x}$ (`mhcStack_singleStreamMHCLayer_apply`).
     Consequently, stream-sum reduction $\mathbf{y} = \sum_{s=1}^S \mathbf{x}_{L,s}$
     (`bare_jrnl.tex`, line 394) outputs
     $$\mathbf{y} = \mathbf{x}^{\mathrm{base}}_L(\mathbf{x}) + (S - 1)\mathbf{x}$$
     (`mhcEncode_singleStreamMHCLayer_eq`), which for $S \ge 2$ adds an uncancelled input-bypass
     term $(S - 1)\mathbf{x}$ rather than multiplying $\mathbf{x}^{\mathrm{base}}_L(\mathbf{x})$ by
     a fixed scalar. (In addition, for finite real logits, $\mathrm{softmax}(\mathbf{a})$ is
     strictly positive entrywise, so $\mathbf{e}_{s_0}$ lies on the boundary rather than in the
     image of finite-logit $\mathrm{softmax}$ when $S \ge 2$.)
  2. **Compiling counterexamples** (`Papers/arxiv_2608_13253/BaselineInclusion.lean`):
     - `singleStream_mhcEncode_counterexample_fin4`: At the paper's default stream count $S = 4$
       (`Fin 4`) and any nonempty feature index $D$, for the 1-layer ReLU sub-block
       $\mathcal{F}_0(\mathbf{v})_j = -4 \max(0, v_j)$ (`reluNegFour`), the single-stream
       assignment collapses every strictly positive input $\mathbf{x} \in (0, \infty)^D$ to
       $\mathbf{y} = \mathbf{x} - 4\mathbf{x} + 3\mathbf{x} = \mathbf{0}$, whereas the single-stream
       residual baseline $\mathbf{x}^{\mathrm{base}}_1(\mathbf{x}) = -3\mathbf{x}$ separates
       $\mathbf{1}$ and $2\cdot\mathbf{1}$. Hence no channel encoder $g: \mathbb{R}^D \to
       \mathbb{R}^D$ (linear or nonlinear) can recover the identity-encoded baseline output from
       that single-stream `mHC` output.
     - `not_baselineEncoderClass_subset_mhcEncoderClass_singleton`: If the sub-block family is fixed
       to the singleton $\{\mathcal{F}_0\}$ without output-scale closure, every `mHC` layer on
       $S = 4$ streams satisfies $\sum_{s=1}^4 (\mathbf{x}_1)_s = 4\mathbf{x} + \mathcal{F}_0(\mathbf{x})$
       by `streamReduce_mhcLayer_step`, which again vanishes on $(0, \infty)$, so
       $\mathcal{F}_{\mathrm{base}} \not\subseteq \mathcal{F}_{\mathrm{mHC}}$.
- **Formalization**: Replacing the one-hot weights in Lemma 1 with the **uniform softmax
  initialization** already introduced in Section IV-A (`bare_jrnl.tex`, line 379:
  $\mathbf{H}^{\mathrm{res}}_l = \mathbf{I}_S \in \mathcal{DS}_S$ and
  $\mathbf{H}^{\mathrm{pre}}_l = \mathbf{H}^{\mathrm{post}}_l = \mathrm{softmax}(\mathbf{0}) =
  \frac{1}{S}\mathbf{1}_S$) and scaling each Transformer sub-block output projection by $S$ gives
  $(\mathbf{x}_L)_s = \mathbf{x}^{\mathrm{base}}_L(\mathbf{x})$ on *every* stream $s$
  (`mhcStack_uniformMHCLayer_eq_residualStack`), so stream reduction (with or without per-stream
  output normalization such as LayerNorm) produces $S \cdot \mathrm{norm}(\mathbf{x}^{\mathrm{base}}_L(\mathbf{x}))$
  (`mhcEncodeNorm_uniformMHCLayer_eq_smul`). Absorbing the scalar factor $S^{-1}$ into the linear/affine
  channel encoder (`bare_jrnl.tex`, line 746) yields $\mathcal{F}_{\mathrm{base}} \subseteq
  \mathcal{F}_{\mathrm{mHC}}$ cleanly (`baselineEncoderClass_subset_mhcSoftmaxEncoderClass_of_smul`,
  `baselineEncoderClass_proj_subset_mhcEncoderClass`, and `lem_baseline_scheme_inclusion`), from
  which Theorem 3 (`thm_rd_dominance_mhc` and `thm_rd_dominance_mhc_real`) follows in full.

## Source & Attribution

- **Title**: *Resource-efficient Semantic Coding Schemes with Manifold-constrained Hyper-connections*
- **Author(s)**: Jingwen Fu, Ming Xiao
- **Copyright**: Copyright © 2026 Jingwen Fu, Ming Xiao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.13253 (`arXiv:2608.13253v1`); arXiv cs.IT, eess.IV, math.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, theorems, and corollaries live inside
`namespace Papers.arxiv_2608_13253` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(`doublyStochastic`, `Equiv.Perm.permMatrix`, `Matrix.IsPermutationMatrix`, `Matrix.vec`,
`Matrix.kronecker`, `Finset.softmax`, `Finset.IsSimplexWeightOn`,
`InformationTheory.relDiffEntropy`, `InformationTheory.pmfShannonEntropy`,
`InformationTheory.pmfEntropyBase`, `InformationTheory.pmfCrossEntropy`,
`InformationTheory.discreteKLDiv`, `InformationTheory.klDiv`, and `PMF.pi`) and depend only on
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized mathematical scope** (Sections III–V and Appendices A–C of `arXiv:2608.13253v1`):
  - **System model, connection architectures, and resource scaling** (`Defs.lean`): single-stream
    residual (`residualStep`, `residualStack`), unconstrained `HC` (`HCLayer`, `hcStack`), and
    manifold-constrained `mHC` (`MHCLayer`, `MHCLayer.ofLogits`, `mhcStack`) layers; single-stream
    reduction at $S = 1$ (`HCLayer.step_fin_one_eq_residualStep`); Sinkhorn-Knopp alternating
    row/column normalization (`sinkhornRowNorm`, `sinkhornColNorm`, `sinkhornStep`, `sinkhornIter`)
    and doubly-stochastic fixed points (`sinkhornIter_eq_self_of_mem_doublyStochastic`); stream
    expansion (`streamExpand`), stream-sum reduction (`streamReduce`, `mhcEncode`,
    `mhcEncodeNorm`), and stream-sum invariance under doubly stochastic mixing
    (`one_vecMul_mul_doublyStochastic`, `streamReduce_mul_doublyStochastic`,
    `streamReduce_mhcLayer_step`); entropy-bottleneck coding length (`ebCodeLength`), AWGN, Rician,
    and Rayleigh fading models with unit average power (`integral_norm_sq_ricianFadingGain`),
    semantic/task cross-entropy losses (`semanticCrossEntropy`, `perplexity`, `tocCrossEntropy`),
    rate-task Lagrangian objective (`rateTaskObjective`), bandwidth ratio (`bandwidthRatio`), and
    FLOPs/parameter overhead ratios (`mhcFlopsRatio_eq`, `mhcParamRatio_eq`).
  - **Doubly stochastic determinant bound** (`DoublyStochasticDet.lean`, Assumption 1, Theorem 2,
    and Appendix B): non-singularity predicate (`IsNonsingularDoublyStochastic`), simplex
    $\ell_2 \le \ell_1$ row bounds (`sum_sq_le_one_of_nonneg_of_sum_eq_one`,
    `row_l2Norm_le_one_of_mem_doublyStochastic`, `row_l2Norm_eq_one_iff_unique_one`), Hadamard's row
    determinant inequality (`abs_det_le_prod_row_l2Norm`), $|\det(\mathbf{H})| \le 1$ on
    $\mathcal{DS}_S$ (`abs_det_le_one_of_mem_doublyStochastic`), equality characterization via
    permutation matrices (`abs_det_eq_one_iff_isPermutationMatrix`,
    `abs_det_eq_one_iff_exists_permMatrix`), and an explicit $4 \times 4$ strictly mixing witness
    (`strictMixingFin4`).
  - **Differential entropy under stream mixing & EB rates** (`EntropyMixing.lean`, Theorem 1,
    Corollary 1, Section V-B, and Appendix A): columnwise-vectorized differential entropy
    (`vecDiffEntropyEReal`, `vecDiffEntropy`, `vecDiffEntropy_eq_neg_integral_rnDeriv_mul_log`),
    Kronecker-`vec` Jacobian derivation (`vec_mul_eq_one_kronecker_mulVec`,
    `det_one_kronecker_eq_pow`, `relDiffEntropy_map_mulVec`), exact entropy shift
    $h(\mathrm{vec}(\mathbf{H}\mathbf{Z})) = h(\mathrm{vec}(\mathbf{Z})) + d \log |\det(\mathbf{H})|$
    (`vecDiffEntropyEReal_mul_eq`, `vecDiffEntropy_mul_eq`), entropy non-increasing property and
    permutation equality characterization (`vecDiffEntropy_mul_le_of_mem_doublyStochastic`,
    `vecDiffEntropy_mul_eq_iff_isPermutationMatrix`), ideal vs. model-based EB rate decomposition
    via Kullback-Leibler divergence (`ebModelRate_eq_ebIdealRate_add_klDiv`,
    `ebIdealRate_le_ebModelRate`, `ebModelRate_eq_ebIdealRate_iff`,
    `sum_mul_ebCodeLength_eq_ebModelRate_pi`), and joint non-vacuity on $S = 4, d = 2$
    (`unitCube_strictMixingFin4_joint_nonvacuity`).
  - **Baseline inclusion, two-stage adaptation & rate-distortion dominance**
    (`BaselineInclusion.lean` and `RateDistortionDominance.lean`, Algorithm 1, Lemma 1, Theorem 3,
    and Appendix C): single-stream `mHC` discrepancy analysis and counterexamples at $S = 4$
    (`mhcEncode_singleStreamMHCLayer_eq`, `singleStream_mhcEncode_counterexample_fin4`,
    `not_baselineEncoderClass_subset_mhcEncoderClass_singleton`), uniform-softmax inclusion repair
    (`baselineEncoderClass_subset_mhcSoftmaxEncoderClass_of_smul`,
    `baselineEncoderClass_proj_subset_mhcEncoderClass`, `lem_baseline_scheme_inclusion`; see
    `## Formalization Notes`), Stage-2 `TOC` frozen-backbone rate and support-admissibility invariance
    (`tocAdaptCodingScheme_rate_eq`, `tocAdaptCodingScheme_valid_eq`,
    `expectedSchemeRate_tocAdaptCodingScheme`), `P`-a.e. support-admissible achievable `RD`/`DR`
    functions and attainment equivalence (`rdFeasibleSchemes`, `drFeasibleSchemes`,
    `achievableDistortion`, `achievableRate`,
    `achievableDistortion_le_iff_achievableRate_le_of_attained`), `mHC` rate-distortion dominance
    (`thm_rd_dominance_mhc`, `thm_rd_dominance_mhc_real`), and joint non-vacuity at $S = 4$
    (`mhc_rd_dominance_fin4_nonvacuous`).
- **Empirical / numerical boundary**: Section VI empirical training runs and benchmark tables/plots
  on FineWeb10B, WikiText-103, and AG News (`fig_snr_ppl.pdf`, `fig_agnews_snr.pdf`,
  `fig_training_convergence.pdf`, Tables II–VI) are experimental evaluations rather than
  mathematical theorems and are outside formalization scope.

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2608_13253.lean` | Root umbrella module re-exporting all leaf modules |
| `Papers/arxiv_2608_13253/Defs.lean` | Residual/`HC`/`mHC` architectures, Sinkhorn-Knopp step, stream-sum invariance, transceiver/EB/channel/loss definitions |
| `Papers/arxiv_2608_13253/DoublyStochasticDet.lean` | Assumption 1, Hadamard inequality, Theorem 2 ($|\det(\mathbf{H})| \le 1$ and permutation equality), $S = 4$ witness |
| `Papers/arxiv_2608_13253/EntropyMixing.lean` | Theorem 1, Corollary 1, Section V-B ideal vs. model EB rates, factorized prior bridge, $S = 4, d = 2$ non-vacuity |
| `Papers/arxiv_2608_13253/BaselineInclusion.lean` | Lemma 1 single-stream discrepancy & $S = 4$ counterexamples, uniform-softmax encoder-class inclusion repair |
| `Papers/arxiv_2608_13253/RateDistortionDominance.lean` | End-to-end coding schemes, Stage-2 `TOC` rate invariance, Theorem 3 (`RD`/`DR` dominance), $S = 4$ non-vacuity |
| `## Formalization Notes` | Collegial statement note, counterexamples, and adjusted formulation for Lemma 1 |
