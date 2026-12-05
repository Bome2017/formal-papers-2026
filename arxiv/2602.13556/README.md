# Discrete-Space Generative AI Pipeline for Semantic Transmission of Signals (`arXiv:2602.13556v1`)

Lean 4 formalization of the mathematical models, signal transforms, discrete latent quantization,
autoregressive and discrete-diffusion training objectives, continuous-time reverse diffusion
dynamics, Mask-and-Replace transition matrices, and truncation/puncturing semantic erasure channels
from **Silvija Kokalj-Filipovic and Yagna Kaasaragadda**, *"Discrete-Space Generative AI Pipeline
for Semantic Transmission of Signals"* (`arXiv:2602.13556v1`).

## Source & Attribution

- **Title**: *Discrete-Space Generative AI Pipeline for Semantic Transmission of Signals*
- **Author(s)**: Silvija Kokalj-Filipovic, Yagna Kaasaragadda (Rowan University)
- **Copyright**: Copyright © 2026 Silvija Kokalj-Filipovic, Yagna Kaasaragadda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.13556 (`arXiv:2602.13556v1`, submitted 2026-02-14, updated 2026-02-17; compiled source `semanticConf.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2602.13556.lean` and `Papers/arxiv-2602.13556/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint, translating and formalizing its mathematical definitions, equations, and structural properties in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `namespace Papers.arxiv_2602_13556.Discernment` are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, zero
imported megatheorems, and zero open-conjecture hypotheses:

1. **Semantic Communication Channel Model, RF/Audio Signal Spaces, and Table I Configurations
   (`SemanticChannel.lean`)**:
   - **Equation (1) (Section II-E)**: Semantic channel transition law
     $$\Pr(\hat{w} \mid w) = \sum_{s, \hat{s}} p(s \mid w)\, c(\hat{s} \mid s)\, q(\hat{w} \mid \hat{s}),$$
     conditional probability kernel conservation $\sum_{\hat{w}} \Pr(\hat{w} \mid w) = 1$, monadic
     `PMF` bridge (`semanticChannelPMF`, `toReal_semanticChannelPMF_apply`), matrix product
     factorization $\Pr(\hat{w} \mid w) = (P C Q)_{w, \hat{w}}$, noiseless identity-channel
     reduction and $100\%$ exact meaning recovery (`semanticChannelProb_exact_of_noiseless`), and
     total-variation data-processing contraction (`kernelTVDist_semanticChannelProb_le`).
   - **RF I/Q Passband & Baseband Signals and `ComplexTo2D` (Section III-A.1)**: Passband signal
     $s(t) = I(t)\cos(2\pi f t) - Q(t)\sin(2\pi f t)$, complex baseband signal
     $h(t) = I(t) + j Q(t)$, exact carrier identity $s(t) = \mathrm{Re}\bigl(h(t) e^{2\pi j f t}\bigr)$,
     quadrature power identity, envelope bound $|s(t)| \le \|h(t)\|$, the 6 TorchSig modulation
     classes $\mathcal{A} = \{\text{4ASK}, \text{8PAM}, \text{16PSK}, \text{32QAM-X}, \text{2FSK},
     \text{OFDM256}\}$, and the real linear equivalence and energy isometry `complexTo2DLinearEquiv`
     between $\mathbb{C}^p$ and $\mathbb{R}^{2 \times p}$ ($p = 1024$).
   - **AudioMNIST STFT Spectrograms (Section III-A.2)**: 2-channel real spectrogram linear
     equivalence `spectrogramTo2DLinearEquiv` on $\mathbb{C}^{\Tau \times F} \simeq_{\mathbb{R}}
     \mathbb{R}^{2 \times \Tau \times F}$ ($F = 128, \Tau = 44$) and Frobenius spectral energy
     conservation (`sum_sq_spectrogramTo2D`).
   - **Table I Configurations (Section II-D)**: Parameter-count records for
     Configurations 1–4 ($N \in \{128, 256, 512, 1024\}$) and the order-of-magnitude parameter
     reduction of SEDD compared to MONAI and NanoGPT (`tableI_sedd_complexity_scaling`).

2. **VQVAE Input-Space Discretization and Equation (2) Training Loss (`VqvaeDiscretization.lean`)**:
   - **Codebook & Latent Geometry (Section III-B, Figure 1)**: Codebook
     $Q \in \mathbb{R}^{\ell \times N}$, discrete latent sequences
     $z_Q \in \{0, 1, \ldots, N - 1\}^{d_s}$ of cardinality $N^{d_s}$, latent sequence length
     relation $d_s = K / \ell$ ($K = 512 \times 128 = 65536, \ell = 128, d_s = 512, N = 256$ in
     Conf. 2), nearest-neighbor quantizer `quantizeSlice` and `quantizeEncoderOutput`, distance
     optimality, zero quantization error on codewords, and idempotence of codebook projection.
   - **Equation (2) & Variational Information Bottleneck (Section III-B)**: Total VQVAE loss
     $$L_{\mathrm{total}} = L_{\mathrm{recon}} + L_{\mathrm{quant}}
       + \beta \bigl(L_{\mathrm{commit}} + D_{\mathrm{KL}}(P(z_Q \mid x) \parallel P_{\mathrm{prior}})\bigr),$$
     exact uniform-prior KL decomposition
     $D_{\mathrm{KL}}(P \parallel \mathrm{Unif}) = \log |N_Q| - H(P) \ge 0$ with equality if and only
     if $P = \mathrm{Unif}$ (`vqvaeUniformPriorKL_eq_log_card_sub_entropy`,
     `vqvaeUniformPriorKL_eq_zero_iff`), global zero-loss characterization of Equation (2), and the
     Variational Information Bottleneck bound
     $J_{\mathrm{IB}} = I(z_Q; \hat{x}) - \beta I(z_Q; x) \le (1 - \beta) I(z_Q; x)$.

3. **Decoder-Only Transformer Autoregressive Prior (`AutoregressivePrior.lean`)**:
   - **Equation (4) (Section III-C)**: Autoregressive product factorization
     $$P(z_1, z_2, \ldots, z_{d_s}) = \prod_{i=1}^{d_s} P(z_i \mid z_1^T, \ldots, z_{i-1}^T),$$
     recursive `Fin.snoc` factorization, exact normalization
     $\sum_{z \in N_Q^{d_s}} P(z_1, \ldots, z_{d_s}) = 1$ (`sum_autoregressiveJointProb_eq_one`),
     and bundled `PMF` (`autoregressiveJointPMF`).
   - **Equations (3) & (5) (Section III-C)**: Next-token negative log-likelihood objective
     $$L_{\mathrm{CE}} = -\sum_{i=1}^{d_s - 1} \log P(z_{i+1} \mid \mathrm{BOS}, C, z_1, \ldots, z_i),$$
     log-product equivalence with Equation (4), expected cross-entropy KL decomposition and Gibbs
     optimality (`expectedNextTokenCE_eq_entropy_add_kl`, `expectedNextTokenCE_ge_self`), and
     recursive BOS-seeded sequence generation (`generateFromBOS`).

4. **Score Entropy Discrete Diffusion (SEDD) and Semantic Erasure Channel Pipeline
   (`DiscreteDiffusionPipeline.lean`)**:
   - **Equation (6) (Section III-D)**: Masked cross-entropy loss
     $L_{\mathrm{mask-CE}} = -\sum_{i=1}^{d_s} m_i^t \log P(z_i \mid Z_Q, t, C)$ and Gibbs
     optimality on masked token positions (`expectedMaskedCE_ge_self`).
   - **Reverse-Time Discrete Diffusion ODE & Score Ratios (Section III-D)**: Concrete score ratio
     $s(p_t, x, y) = p_t(y) / p_t(x)$, exact distribution recovery from score ratios, reverse rate
     generator $\bar{Q}_t(y, x) = Q_t(x, y) p_t(y) / p_t(x)$ ($x \ne y$), matrix-vector identity
     $\bar{Q}_t p_t = -Q_t p_t$, and the time-reversed Kolmogorov differential equation
     $\frac{dp_{T-t}}{dt} = \bar{Q}_{T-t} p_{T-t}$ (`hasDerivAt_timeReversed_diffusion`).
   - **Equation (7) (Section III-D)**: The $(N + 1) \times (N + 1)$
     Mask-and-Replace transition matrix $Q_t$, unit column sums under
     $N \beta_t = 1 - \alpha_t - \gamma_t$ (`sum_col_seddTransitionMatrix_eq_one`), the
     masking-only specialization $\beta_t = 0$ ($\alpha_t + \gamma_t = 1$), exact semigroup closure
     and $k$-step power formula $(Q_t(\alpha_t, 0, \gamma_t))^k = Q_t(\alpha_t^k, 0, 1 - \alpha_t^k)$
     (`seddTransitionMatrix_beta_zero_pow`), and linear and cosine masking schedules.
   - **Truncation & Puncturing Erasure Channels and Pipeline Verification (Sections III-E & IV,
     Figures 2–5)**: Truncation capacity $C = 2^x / d_s$, erasure rate $\epsilon = 1 - C$, and
     received count $t_e = (1 - \epsilon)d_s = 2^x$ (verified at $d_s = 512, x \in \{2, 6, 8\}$);
     prefix-preserving DoT completion; puncturing mask replacement and SEDD denoising; Figure 2
     puncturing fraction $\epsilon = 3 / 7$; Figure 5 periodic contiguous-drop erasure rates
     $\epsilon(i) = i / (i + 1)$ at $i \in \{1, 2, 4, 8, 16, 32\}$; Top-$F_1$ harmonic-mean
     bounds and diversity monotonicity; and the joint intended-domain pipeline theorem
     `discernment_joint_pipeline_nonvacuity`.

Empirical deep-learning training runs and test-set evaluation plots on the TorchSig and AudioMNIST
datasets reported in Section IV are experimental evaluations; their mathematical signal models,
architectural parameter counts, loss functions, diffusion equations, erasure channel models, and
evaluation metrics are formalized across the four modules below.

## Section-to-Module Mapping

| Source Section / Equation / Figure (`semanticConf.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II-D Table I, Section II-E Eq. (1), Section III-A | [`Papers/arxiv-2602.13556/SemanticChannel.lean`](Papers/arxiv_2602_13556/SemanticChannel.lean) | `IsConditionalKernel`, `pmfKernel`, `semanticChannelProb`, `semanticChannelPMF`, `toReal_semanticChannelPMF_apply`, `sum_semanticChannelProb_eq_one`, `semanticChannelProb_eq_matrix_mul`, `semanticChannelProb_exact_of_noiseless`, `kernelTVDist_semanticChannelProb_le`, `passbandSignal`, `basebandSignal`, `passbandSignal_eq_re_baseband_mul_exp`, `ModulationClass`, `complexTo2DLinearEquiv`, `sum_sq_complexTo2D`, `spectrogramTo2DLinearEquiv`, `sum_sq_spectrogramTo2D`, `ModelConfig`, `tableI_sedd_complexity_scaling` |
| Section III-B, Fig. 1, Eq. (2) | [`Papers/arxiv-2602.13556/VqvaeDiscretization.lean`](Papers/arxiv_2602_13556/VqvaeDiscretization.lean) | `Codebook`, `LatentTokens`, `card_latentTokens`, `latentSeqLength`, `latentSeqLength_torchsig`, `codewordDistSq`, `quantizeSlice`, `quantizeEncoderOutput`, `lookupCodewords`, `codewordDistSq_quantizeSlice_le`, `quantizeSlice_codeword_eq_of_injective`, `vqvaeTotalLoss`, `vqvaeQuantLoss`, `vqvaeReconLoss`, `vqvaeUniformPriorKL`, `vqvaeUniformPriorKL_eq_log_card_sub_entropy`, `vqvaeUniformPriorKL_eq_zero_iff`, `vqvaeTotalLoss_concrete_eq_zero_iff`, `vibObjective`, `vibObjective_le_one_sub_beta_mul` |
| Section III-C, Eqs. (3)–(5), Fig. 2 | [`Papers/arxiv-2602.13556/AutoregressivePrior.lean`](Papers/arxiv_2602_13556/AutoregressivePrior.lean) | `seqPrefix`, `AutoregressiveKernel`, `IsAutoregressiveKernel`, `autoregressiveJointProb`, `sum_autoregressiveJointProb_eq_one`, `autoregressiveJointPMF`, `stepCrossEntropyLoss`, `dotCrossEntropyLoss`, `dotCrossEntropyLoss_eq_neg_log_prod`, `dotCrossEntropyLoss_eq_zero_iff`, `expectedNextTokenCE`, `expectedNextTokenCE_eq_entropy_add_kl`, `expectedNextTokenCE_ge_self`, `generateFromBOS`, `generateFromBOS_zero` |
| Section III-D Eqs. (6)–(7), Section III-E, Section IV, Figs. 2–5 | [`Papers/arxiv-2602.13556/DiscreteDiffusionPipeline.lean`](Papers/arxiv_2602_13556/DiscreteDiffusionPipeline.lean) | `maskedCrossEntropyLoss`, `expectedMaskedCE_eq_entropy_add_kl`, `expectedMaskedCE_ge_self`, `diffusionScoreRatio`, `prob_eq_diffusionScoreRatio_div_sum`, `reverseRateMatrix`, `reverseRateMatrix_mulVec_eq_neg`, `hasDerivAt_timeReversed_diffusion`, `seddTransitionMatrix`, `sum_col_seddTransitionMatrix_eq_one`, `seddTransitionMatrix_beta_zero_mul`, `seddTransitionMatrix_beta_zero_pow`, `truncationCapacity`, `truncation_torchsig_benchmarks`, `truncateTokens`, `completeTruncatedTokens`, `punctureTokens`, `denoisePuncturedTokens`, `fig2_punctureErasureRate_eq`, `periodicDropErasureRate`, `sedd_periodic_drop_benchmarks`, `f1Score_strictMono_diversity`, `discernment_joint_pipeline_nonvacuity` |
| Umbrella module | [`Papers/arxiv-2602.13556.lean`](Papers/arxiv_2602_13556/) | Re-exports all four paper modules |
