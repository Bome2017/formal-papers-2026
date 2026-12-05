module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Silvija Kokalj-Filipovic, Yagna Kaasaragadda,
"Discrete-Space Generative AI Pipeline for Semantic Transmission of Signals",
arXiv:2602.13556 (v1), https://arxiv.org/abs/2602.13556.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# VQVAE Input-Space Discretization, Nearest-Neighbor Quantization, and Equation (2) Training Loss

This module formalizes Section III-B (Figure 1 and Equation (2)) of Silvija Kokalj-Filipovic and
Yagna Kaasaragadda, *"Discrete-Space Generative AI Pipeline for Semantic Transmission of Signals"*
(`arXiv:2602.13556v1`).

## Main declarations

- `Papers.arxiv_2602_13556.Discernment.Codebook`,
  `Papers.arxiv_2602_13556.Discernment.LatentTokens`,
  `Papers.arxiv_2602_13556.Discernment.card_latentTokens`,
  `Papers.arxiv_2602_13556.Discernment.latentSeqLength`:
  VQVAE codebook $Q \in \mathbb{R}^{\ell \times N}$, discrete token sequences
  $z_Q \in \{0, 1, \ldots, N - 1\}^{d_s}$, and the latent dimension relation $d_s = K / \ell$
  ($K = 512 \times 128$, $\ell = 128$, $d_s = 512$, $N = 256$ in Conf. 2).
- `Papers.arxiv_2602_13556.Discernment.codewordDistSq`,
  `Papers.arxiv_2602_13556.Discernment.quantizeSlice`,
  `Papers.arxiv_2602_13556.Discernment.quantizeEncoderOutput`,
  `Papers.arxiv_2602_13556.Discernment.lookupCodewords`:
  nearest-neighbor slice quantization $z_e \mapsto \mathrm{argmin}_{j \in N_Q} \|z_e - e_j\|_2^2$
  and codebook lookup $z_Q \mapsto (e_{z_Q^1}, \ldots, e_{z_Q^{d_s}})$.
- `Papers.arxiv_2602_13556.Discernment.codewordDistSq_quantizeSlice_le`,
  `Papers.arxiv_2602_13556.Discernment.norm_sub_quantizeSlice_le`,
  `Papers.arxiv_2602_13556.Discernment.quantizeSlice_codeword_apply_eq`,
  `Papers.arxiv_2602_13556.Discernment.quantizeSlice_codeword_eq_of_injective`,
  `Papers.arxiv_2602_13556.Discernment.lookupCodewords_quantizeEncoderOutput_lookupCodewords`:
  distance-minimization optimality, exact recovery on codewords, and idempotence of codebook
  projection.
- `Papers.arxiv_2602_13556.Discernment.vqvaeTotalLoss`,
  `Papers.arxiv_2602_13556.Discernment.vqvaeQuantLoss`,
  `Papers.arxiv_2602_13556.Discernment.vqvaeReconLoss`,
  `Papers.arxiv_2602_13556.Discernment.vqvaeUniformPriorKL`:
  Equation (2) VQVAE total training loss
  $$L_{\mathrm{total}} = L_{\mathrm{recon}} + L_{\mathrm{quant}}
    + \beta \bigl(L_{\mathrm{commit}}
      + D_{\mathrm{KL}}(P(z_Q \mid x) \parallel P_{\mathrm{prior}})\bigr)$$
  and its exact entropy decomposition
  $D_{\mathrm{KL}}(P \parallel \mathrm{Unif}) = \log |N_Q^{d_s}| - H(P) \ge 0$ with equality if and
  only if $P = \mathrm{Unif}$ (`vqvaeUniformPriorKL_eq_log_card_sub_entropy`,
  `vqvaeUniformPriorKL_nonneg`, `vqvaeUniformPriorKL_eq_zero_iff`).
- `Papers.arxiv_2602_13556.Discernment.vibObjective`,
  `Papers.arxiv_2602_13556.Discernment.vibObjective_le_one_sub_beta_mul`:
  the Variational Information Bottleneck objective
  $J_{\mathrm{IB}} = I(z_Q; \hat{x}) - \beta I(z_Q; x)$ and its Data Processing Inequality upper
  bound $J_{\mathrm{IB}} \le (1 - \beta) I(z_Q; x)$.

## Source correspondence

- Section III-B, Figure 1 (`\label{fig:VQVAE Architecture}`, `semanticConf.tex`, lines 147–165):
  `Codebook`, `LatentTokens`, `card_latentTokens`, `latentSeqLength`, `torchsigLatentDim`,
  `torchsigCodewordLen`, `torchsigSeqLen`, `torchsigConf2CodebookSize`, `audioMnistSeqLen`,
  `fig1CodebookSize`, `latentSeqLength_torchsig`, `codewordDistSq`, `quantizeSlice`,
  `quantizeEncoderOutput`, `lookupCodewords`, `codewordDistSq_quantizeSlice_le`,
  `norm_sub_quantizeSlice_le`, `quantizeSlice_codeword_apply_eq`,
  `quantizeSlice_codeword_eq_of_injective`,
  `lookupCodewords_quantizeEncoderOutput_lookupCodewords`.
- Section III-B, Equation (2) (`semanticConf.tex`, lines 166–170): `vqvaeTotalLoss`,
  `vqvaeQuantLoss`, `vqvaeReconLoss`, `vqvaeQuantLoss_quantizeEncoderOutput_le`,
  `vqvaeUniformPriorKL`, `vqvaeUniformPriorKL_eq_log_card_sub_entropy`,
  `vqvaeUniformPriorKL_nonneg`, `vqvaeUniformPriorKL_eq_zero_iff`,
  `vqvaeTotalLoss_concrete_nonneg`, `vqvaeTotalLoss_concrete_eq_zero_iff`, `vibObjective`,
  `vibObjective_le_one_sub_beta_mul`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2602_13556.Discernment

/-! ### Section III-B & Figure 1: Codebook Geometry and Discrete Latent Sequence Space -/

section CodebookGeometry

/-- A VQVAE codebook $Q \in \mathbb{R}^{\ell \times N}$ consisting of $N$ codewords
$e_0, \ldots, e_{N-1} \in \mathbb{R}^\ell$ (`semanticConf.tex`, Section III-B, lines 148–160,
Figure 1). -/
abbrev Codebook (ℓ N : ℕ) : Type :=
  Fin N → EuclideanSpace ℝ (Fin ℓ)

/-- A discrete latent token sequence $z_Q \in N_Q^{d_s}$ of length $d_s$ with token indices in
$N_Q = \{0, 1, \ldots, N - 1\}$ (`semanticConf.tex`, Section III-B, line 148). -/
abbrev LatentTokens (d_s N : ℕ) : Type :=
  Fin d_s → Fin N

/-- The discrete latent sequence space $N_Q^{d_s}$ has cardinality $N^{d_s}$. -/
theorem card_latentTokens (d_s N : ℕ) :
    Fintype.card (LatentTokens d_s N) = N ^ d_s := by
  unfold LatentTokens
  rw [Fintype.card_pi]
  simp

/-- Latent token sequence length $d_s = K / \ell$ determined by the encoder output product dimension
$K = \prod \dim(Z_E)$ and codeword length $\ell$ (`semanticConf.tex`, Section III-B, line 158). -/
def latentSeqLength (K ℓ : ℕ) : ℕ :=
  K / ℓ

/-- Definitional unfolding of `latentSeqLength`. -/
lemma latentSeqLength_def (K ℓ : ℕ) : latentSeqLength K ℓ = K / ℓ := rfl

/-- When codeword length $\ell$ divides total encoder dimension $K$, $d_s \cdot \ell = K$
(Figure 1: $\dim(Z_E) = \ell \times d_s$). -/
theorem latentSeqLength_mul_eq {K ℓ : ℕ} (h : ℓ ∣ K) :
    latentSeqLength K ℓ * ℓ = K :=
  Nat.div_mul_cancel h

/-- For $K = d_s \cdot \ell$ with $\ell > 0$, `latentSeqLength (d_s * ℓ) ℓ = d_s`. -/
@[simp]
theorem latentSeqLength_mul_right {d_s ℓ : ℕ} (hℓ : 0 < ℓ) :
    latentSeqLength (d_s * ℓ) ℓ = d_s :=
  Nat.mul_div_cancel d_s hℓ

/-- Total encoder embedding dimension $K = 512 \times 128 = 65{,}536$ for the TorchSig VQVAE design
(`semanticConf.tex`, Section III-B, line 158). -/
def torchsigLatentDim : ℕ := 512 * 128

/-- Definitional unfolding of `torchsigLatentDim`. -/
lemma torchsigLatentDim_def : torchsigLatentDim = 512 * 128 := rfl

/-- Codeword embedding dimension $\ell = 128$ in Configuration 2 (`semanticConf.tex`, Section III-B,
line 159). -/
def torchsigCodewordLen : ℕ := 128

/-- Definitional unfolding of `torchsigCodewordLen`. -/
lemma torchsigCodewordLen_def : torchsigCodewordLen = 128 := rfl

/-- Discrete latent sequence length $d_s = 512$ for TorchSig (`semanticConf.tex`, Section III-B,
line 160). -/
def torchsigSeqLen : ℕ := 512

/-- Definitional unfolding of `torchsigSeqLen`. -/
lemma torchsigSeqLen_def : torchsigSeqLen = 512 := rfl

/-- Codebook size $N = 256$ in Configuration 2 (`semanticConf.tex`, Section III-B, line 159). -/
def torchsigConf2CodebookSize : ℕ := 256

/-- Definitional unfolding of `torchsigConf2CodebookSize`. -/
lemma torchsigConf2CodebookSize_def : torchsigConf2CodebookSize = 256 := rfl

/-- Discrete latent sequence length $d_s = 352$ for AudioMNIST (`semanticConf.tex`, Section IV,
line 282). -/
def audioMnistSeqLen : ℕ := 352

/-- Codebook size $N = 64$ depicted in Figure 1 (`semanticConf.tex`, line 151). -/
def fig1CodebookSize : ℕ := 64

/-- Verification of the TorchSig Configuration 2 latent dimension relation
$d_s = K / \ell = (512 \times 128) / 128 = 512$ (`semanticConf.tex`, lines 158–160). -/
@[simp]
theorem latentSeqLength_torchsig :
    latentSeqLength torchsigLatentDim torchsigCodewordLen = torchsigSeqLen := rfl

end CodebookGeometry

/-! ### Section III-B: Nearest-Neighbor Vector Quantization and Codebook Lookup -/

section VectorQuantization

variable {d_s ℓ N : ℕ}

/-- Squared Euclidean distance $\|z_e - e_j\|_2^2$ between an encoder output slice
$z_e \in \mathbb{R}^\ell$ and codeword $e_j = Q(j) \in \mathbb{R}^\ell$ (`semanticConf.tex`,
Section III-B, lines 156–158). -/
def codewordDistSq (Q : Codebook ℓ N) (z_e : EuclideanSpace ℝ (Fin ℓ)) (j : Fin N) : ℝ :=
  ‖z_e - Q j‖ ^ 2

/-- Definitional unfolding of `codewordDistSq`. -/
lemma codewordDistSq_def (Q : Codebook ℓ N) (z_e : EuclideanSpace ℝ (Fin ℓ)) (j : Fin N) :
    codewordDistSq Q z_e j = ‖z_e - Q j‖ ^ 2 := rfl

/-- Squared codeword distance is non-negative. -/
@[simp]
theorem codewordDistSq_nonneg (Q : Codebook ℓ N) (z_e : EuclideanSpace ℝ (Fin ℓ)) (j : Fin N) :
    0 ≤ codewordDistSq Q z_e j :=
  sq_nonneg _

/-- Squared codeword distance vanishes if and only if the slice $z_e$ equals codeword $Q(j)$. -/
@[simp, grind =]
theorem codewordDistSq_eq_zero_iff (Q : Codebook ℓ N) (z_e : EuclideanSpace ℝ (Fin ℓ))
    (j : Fin N) :
    codewordDistSq Q z_e j = 0 ↔ z_e = Q j := by
  rw [codewordDistSq_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Deterministic nearest-neighbor vector quantizer selecting an index $k \in N_Q$ that minimizes
$\|z_e - e_k\|_2^2$ over all codewords in $Q$ (`semanticConf.tex`, Section III-B, lines 156–158). -/
def quantizeSlice [NeZero N] (Q : Codebook ℓ N) (z_e : EuclideanSpace ℝ (Fin ℓ)) : Fin N :=
  (Finset.exists_min_image Finset.univ (codewordDistSq Q z_e) Finset.univ_nonempty).choose

/-- **Nearest-neighbor distance-squared optimality**: the selected codeword index
$k = \mathrm{quantizeSlice}(Q, z_e)$ minimizes $\|z_e - e_j\|_2^2$ across all $j \in N_Q$. -/
theorem codewordDistSq_quantizeSlice_le [NeZero N] (Q : Codebook ℓ N)
    (z_e : EuclideanSpace ℝ (Fin ℓ)) (j : Fin N) :
    codewordDistSq Q z_e (quantizeSlice Q z_e) ≤ codewordDistSq Q z_e j :=
  (Finset.exists_min_image Finset.univ (codewordDistSq Q z_e)
    Finset.univ_nonempty).choose_spec.2 j (Finset.mem_univ j)

/-- **Nearest-neighbor Euclidean distance optimality**:
$\|z_e - Q(\mathrm{quantizeSlice}(Q, z_e))\|_2 \le \|z_e - Q(j)\|_2$ for every $j \in N_Q$. -/
theorem norm_sub_quantizeSlice_le [NeZero N] (Q : Codebook ℓ N)
    (z_e : EuclideanSpace ℝ (Fin ℓ)) (j : Fin N) :
    ‖z_e - Q (quantizeSlice Q z_e)‖ ≤ ‖z_e - Q j‖ := by
  have hsq := codewordDistSq_quantizeSlice_le Q z_e j
  rw [codewordDistSq_def, codewordDistSq_def, sq, sq] at hsq
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) hsq

/-- Quantizing a codeword $Q(k)$ produces zero quantization error:
$Q(\mathrm{quantizeSlice}(Q, Q(k))) = Q(k)$. -/
theorem quantizeSlice_codeword_apply_eq [NeZero N] (Q : Codebook ℓ N) (k : Fin N) :
    Q (quantizeSlice Q (Q k)) = Q k := by
  have hle := codewordDistSq_quantizeSlice_le Q (Q k) k
  have h0 : codewordDistSq Q (Q k) k = 0 := by simp [codewordDistSq_def]
  rw [h0] at hle
  have hzero : codewordDistSq Q (Q k) (quantizeSlice Q (Q k)) = 0 :=
    le_antisymm hle (codewordDistSq_nonneg Q (Q k) _)
  exact ((codewordDistSq_eq_zero_iff Q (Q k) _).1 hzero).symm

/-- If the codebook $Q$ has distinct codewords (is injective), quantizing $Q(k)$ recovers index $k$
exactly. -/
theorem quantizeSlice_codeword_eq_of_injective [NeZero N] {Q : Codebook ℓ N}
    (hQ : Function.Injective Q) (k : Fin N) :
    quantizeSlice Q (Q k) = k :=
  hQ (quantizeSlice_codeword_apply_eq Q k)

/-- Slice-by-slice quantization mapping an encoder output tensor
$z_E \in (\mathbb{R}^\ell)^{d_s}$ to its discrete token sequence $z_Q \in N_Q^{d_s}$
(`semanticConf.tex`, Section III-B, lines 156–158). -/
def quantizeEncoderOutput [NeZero N] (Q : Codebook ℓ N)
    (z_E : Fin d_s → EuclideanSpace ℝ (Fin ℓ)) : LatentTokens d_s N :=
  fun i ↦ quantizeSlice Q (z_E i)

/-- Definitional unfolding of `quantizeEncoderOutput`. -/
lemma quantizeEncoderOutput_def [NeZero N] (Q : Codebook ℓ N)
    (z_E : Fin d_s → EuclideanSpace ℝ (Fin ℓ)) :
    quantizeEncoderOutput Q z_E = fun i ↦ quantizeSlice Q (z_E i) := rfl

/-- Pointwise evaluation of `quantizeEncoderOutput`. -/
@[simp, grind =]
lemma quantizeEncoderOutput_apply [NeZero N] (Q : Codebook ℓ N)
    (z_E : Fin d_s → EuclideanSpace ℝ (Fin ℓ)) (i : Fin d_s) :
    quantizeEncoderOutput Q z_E i = quantizeSlice Q (z_E i) := rfl

/-- Codebook embedding lookup mapping a discrete token sequence $z_Q \in N_Q^{d_s}$ to the sequence
of quantized codeword vectors $(e_{z_Q^1}, \ldots, e_{z_Q^{d_s}}) \in (\mathbb{R}^\ell)^{d_s}$
passed to the VQVAE decoder $D_\theta$ (`semanticConf.tex`, Section III-B, line 164). -/
def lookupCodewords (Q : Codebook ℓ N) (z_Q : LatentTokens d_s N) :
    Fin d_s → EuclideanSpace ℝ (Fin ℓ) :=
  fun i ↦ Q (z_Q i)

/-- Definitional unfolding of `lookupCodewords`. -/
lemma lookupCodewords_def (Q : Codebook ℓ N) (z_Q : LatentTokens d_s N) :
    lookupCodewords Q z_Q = fun i ↦ Q (z_Q i) := rfl

/-- Pointwise evaluation of `lookupCodewords`. -/
@[simp, grind =]
lemma lookupCodewords_apply (Q : Codebook ℓ N) (z_Q : LatentTokens d_s N) (i : Fin d_s) :
    lookupCodewords Q z_Q i = Q (z_Q i) := rfl

/-- **Idempotence of VQVAE codebook projection**: quantizing a looked-up codeword sequence and
looking up the resulting indices reproduces the exact codeword sequence. -/
@[simp, grind =]
theorem lookupCodewords_quantizeEncoderOutput_lookupCodewords [NeZero N] (Q : Codebook ℓ N)
    (z_Q : LatentTokens d_s N) :
    lookupCodewords Q (quantizeEncoderOutput Q (lookupCodewords Q z_Q)) =
      lookupCodewords Q z_Q := by
  ext i k
  simp [lookupCodewords_def, quantizeEncoderOutput_def, quantizeSlice_codeword_apply_eq]

/-- If the codebook $Q$ is injective, `quantizeEncoderOutput Q` is a left inverse to
`lookupCodewords Q`. -/
theorem quantizeEncoderOutput_lookupCodewords_of_injective [NeZero N] {Q : Codebook ℓ N}
    (hQ : Function.Injective Q) (z_Q : LatentTokens d_s N) :
    quantizeEncoderOutput Q (lookupCodewords Q z_Q) = z_Q := by
  ext i : 1
  exact quantizeSlice_codeword_eq_of_injective hQ (z_Q i)

end VectorQuantization

/-! ### Section III-B, Equation (2): VQVAE Total Loss, Uniform-Prior KL, & VIB Objective -/

section VqvaeTrainingLoss

variable {d_s ℓ N : ℕ}

/-- **Equation (2)**: Total VQVAE training objective combining reconstruction fidelity
$L_{\mathrm{recon}}$, quantization error $L_{\mathrm{quant}}$, commitment regularization
$L_{\mathrm{commit}}$, and prior-matching Kullback–Leibler divergence
$D_{\mathrm{KL}}(P(z_Q \mid x) \parallel P_{\mathrm{prior}})$ with weight $\beta$:
$$L_{\mathrm{total}} = L_{\mathrm{recon}} + L_{\mathrm{quant}}
  + \beta \bigl(L_{\mathrm{commit}}
    + D_{\mathrm{KL}}(P(z_Q \mid x) \parallel P_{\mathrm{prior}})\bigr)$$
(`semanticConf.tex`, Section III-B, Equation (2), lines 166–170). -/
def vqvaeTotalLoss (L_recon L_quant L_commit β D_kl : ℝ) : ℝ :=
  L_recon + L_quant + β * (L_commit + D_kl)

/-- Definitional unfolding of `vqvaeTotalLoss`. -/
lemma vqvaeTotalLoss_def (L_recon L_quant L_commit β D_kl : ℝ) :
    vqvaeTotalLoss L_recon L_quant L_commit β D_kl =
      L_recon + L_quant + β * (L_commit + D_kl) := rfl

/-- Total squared quantization / commitment error
$\sum_{i=1}^{d_s} \|z_E^i - e_{z_Q^i}\|_2^2$ between encoder slices $z_E$ and selected codebook
vectors $e_{z_Q}$. -/
def vqvaeQuantLoss (Q : Codebook ℓ N) (z_E : Fin d_s → EuclideanSpace ℝ (Fin ℓ))
    (z_Q : LatentTokens d_s N) : ℝ :=
  ∑ i : Fin d_s, codewordDistSq Q (z_E i) (z_Q i)

/-- Definitional unfolding of `vqvaeQuantLoss`. -/
lemma vqvaeQuantLoss_def (Q : Codebook ℓ N) (z_E : Fin d_s → EuclideanSpace ℝ (Fin ℓ))
    (z_Q : LatentTokens d_s N) :
    vqvaeQuantLoss Q z_E z_Q = ∑ i : Fin d_s, codewordDistSq Q (z_E i) (z_Q i) := rfl

/-- `vqvaeQuantLoss` is non-negative. -/
theorem vqvaeQuantLoss_nonneg (Q : Codebook ℓ N) (z_E : Fin d_s → EuclideanSpace ℝ (Fin ℓ))
    (z_Q : LatentTokens d_s N) :
    0 ≤ vqvaeQuantLoss Q z_E z_Q :=
  Finset.sum_nonneg fun i _ ↦ codewordDistSq_nonneg Q (z_E i) (z_Q i)

/-- `vqvaeQuantLoss Q z_E z_Q = 0` if and only if every encoder slice $z_E^i$ equals the looked-up
codeword $Q(z_Q^i)$. -/
@[simp, grind =]
theorem vqvaeQuantLoss_eq_zero_iff (Q : Codebook ℓ N) (z_E : Fin d_s → EuclideanSpace ℝ (Fin ℓ))
    (z_Q : LatentTokens d_s N) :
    vqvaeQuantLoss Q z_E z_Q = 0 ↔ z_E = lookupCodewords Q z_Q := by
  rw [vqvaeQuantLoss_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ codewordDistSq_nonneg Q (z_E i) (z_Q i)),
    funext_iff]
  simp [codewordDistSq_eq_zero_iff, lookupCodewords_apply]

/-- **Global optimality of nearest-neighbor quantization**: `quantizeEncoderOutput Q z_E` minimizes
`vqvaeQuantLoss Q z_E` over all token sequences $z_Q \in N_Q^{d_s}$. -/
theorem vqvaeQuantLoss_quantizeEncoderOutput_le [NeZero N] (Q : Codebook ℓ N)
    (z_E : Fin d_s → EuclideanSpace ℝ (Fin ℓ)) (z_Q : LatentTokens d_s N) :
    vqvaeQuantLoss Q z_E (quantizeEncoderOutput Q z_E) ≤ vqvaeQuantLoss Q z_E z_Q :=
  Finset.sum_le_sum fun i _ ↦ codewordDistSq_quantizeSlice_le Q (z_E i) (z_Q i)

/-- Squared-error signal reconstruction loss
$L_{\mathrm{recon}}(x, \hat{x}) = \sum_i (x_i - \hat{x}_i)^2$ between input signal $x$ and VQVAE
decoder output $\hat{x} = D_\theta(e_{z_Q})$. -/
def vqvaeReconLoss {ι : Type*} [Fintype ι] (x xHat : ι → ℝ) : ℝ :=
  ∑ i : ι, (x i - xHat i) ^ 2

/-- Definitional unfolding of `vqvaeReconLoss`. -/
lemma vqvaeReconLoss_def {ι : Type*} [Fintype ι] (x xHat : ι → ℝ) :
    vqvaeReconLoss x xHat = ∑ i : ι, (x i - xHat i) ^ 2 := rfl

/-- Reconstruction loss `vqvaeReconLoss` is non-negative. -/
theorem vqvaeReconLoss_nonneg {ι : Type*} [Fintype ι] (x xHat : ι → ℝ) :
    0 ≤ vqvaeReconLoss x xHat :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i - xHat i)

/-- Reconstruction loss vanishes if and only if $\hat{x} = x$. -/
@[simp, grind =]
theorem vqvaeReconLoss_eq_zero_iff {ι : Type*} [Fintype ι] (x xHat : ι → ℝ) :
    vqvaeReconLoss x xHat = 0 ↔ x = xHat := by
  rw [vqvaeReconLoss_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (x i - xHat i)), funext_iff]
  simp [sub_eq_zero]

/-- Kullback–Leibler divergence
$D_{\mathrm{KL}}\bigl(P(z_Q \mid x) \parallel P_{\mathrm{prior}}\bigr)$ between a posterior
distribution $P$ on a finite latent alphabet $\alpha$ and the uniform prior
$P_{\mathrm{prior}} = \mathrm{Unif}(\alpha)$ (`semanticConf.tex`, Section III-B, Equation (2) and
line 170). -/
def vqvaeUniformPriorKL {α : Type*} [Fintype α] [Nonempty α] (P : PMF α) : ℝ :=
  InformationTheory.discreteKLDiv (fun z ↦ (P z).toReal)
    (fun z ↦ (PMF.uniformFintype α z).toReal)

/-- Definitional unfolding of `vqvaeUniformPriorKL`. -/
lemma vqvaeUniformPriorKL_def {α : Type*} [Fintype α] [Nonempty α] (P : PMF α) :
    vqvaeUniformPriorKL P =
      InformationTheory.discreteKLDiv (fun z ↦ (P z).toReal)
        (fun z ↦ (PMF.uniformFintype α z).toReal) := rfl

/-- **Exact entropy identity for the VQVAE uniform-prior KL divergence**:
$$D_{\mathrm{KL}}\bigl(P \parallel \mathrm{Unif}(\alpha)\bigr) = \log |\alpha| - H(P).$$
Consequently, minimizing $D_{\mathrm{KL}}(P(z_Q \mid x) \parallel P_{\mathrm{prior}})$ in
Equation (2) is equivalent to maximizing the posterior Shannon entropy $H(P(z_Q \mid x))$. -/
theorem vqvaeUniformPriorKL_eq_log_card_sub_entropy {α : Type*} [Fintype α] [Nonempty α]
    (P : PMF α) :
    vqvaeUniformPriorKL P =
      Real.log (Fintype.card α) - InformationTheory.pmfShannonEntropyReal P := by
  rw [vqvaeUniformPriorKL_def, InformationTheory.discreteKLDiv_eq_sum,
    InformationTheory.pmfShannonEntropyReal_def]
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have hterm : ∀ z : α,
      (P z).toReal * Real.log ((P z).toReal / (PMF.uniformFintype α z).toReal) =
        (P z).toReal * Real.log (Fintype.card α) - Real.negMulLog (P z).toReal := fun z ↦ by
    rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_inv_eq_mul,
      Real.negMulLog]
    by_cases hpz : (P z).toReal = 0
    · simp [hpz]
    · rw [Real.log_mul hpz hcard_pos.ne']; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_toReal_eq_one, one_mul]

/-- The uniform-prior KL regularization term $D_{\mathrm{KL}}(P \parallel \mathrm{Unif}(\alpha))$ in
Equation (2) is non-negative. -/
theorem vqvaeUniformPriorKL_nonneg {α : Type*} [Fintype α] [Nonempty α] (P : PMF α) :
    0 ≤ vqvaeUniformPriorKL P := by
  rw [vqvaeUniformPriorKL_eq_log_card_sub_entropy, sub_nonneg]
  exact InformationTheory.pmfShannonEntropyReal_le_log_card P

/-- **Uniform codeword usage characterization (`semanticConf.tex`, line 170)**:
$D_{\mathrm{KL}}(P \parallel \mathrm{Unif}(\alpha)) = 0$ if and only if $P$ is the uniform
distribution $\mathrm{Unif}(\alpha)$. -/
@[simp, grind =]
theorem vqvaeUniformPriorKL_eq_zero_iff {α : Type*} [Fintype α] [Nonempty α] (P : PMF α) :
    vqvaeUniformPriorKL P = 0 ↔ P = PMF.uniformFintype α := by
  rw [vqvaeUniformPriorKL_eq_log_card_sub_entropy, sub_eq_zero, eq_comm,
    InformationTheory.pmfShannonEntropyReal_eq_log_card_iff]

/-- Concrete Equation (2) total VQVAE loss evaluated on signal reconstruction $(x, \hat{x})$,
encoder slices $z_E$, quantized tokens $z_Q$, commitment weight $\beta \ge 0$, and posterior
distribution $P(z_Q \mid x)$ is always non-negative. -/
theorem vqvaeTotalLoss_concrete_nonneg {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α]
    (x xHat : ι → ℝ) (Q : Codebook ℓ N) (z_E : Fin d_s → EuclideanSpace ℝ (Fin ℓ))
    (z_Q : LatentTokens d_s N) {β : ℝ} (hβ : 0 ≤ β) (P : PMF α) :
    0 ≤ vqvaeTotalLoss (vqvaeReconLoss x xHat) (vqvaeQuantLoss Q z_E z_Q)
          (vqvaeQuantLoss Q z_E z_Q) β (vqvaeUniformPriorKL P) := by
  rw [vqvaeTotalLoss_def]
  exact add_nonneg (add_nonneg (vqvaeReconLoss_nonneg x xHat) (vqvaeQuantLoss_nonneg Q z_E z_Q))
    (mul_nonneg hβ (add_nonneg (vqvaeQuantLoss_nonneg Q z_E z_Q) (vqvaeUniformPriorKL_nonneg P)))

/-- For $\beta > 0$, the concrete Equation (2) VQVAE total loss vanishes if and only if
reconstruction is exact ($x = \hat{x}$), quantization error vanishes ($z_E = Q(z_Q)$), and the
posterior matches the uniform prior ($P = \mathrm{Unif}(\alpha)$). -/
theorem vqvaeTotalLoss_concrete_eq_zero_iff {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α]
    (x xHat : ι → ℝ) (Q : Codebook ℓ N) (z_E : Fin d_s → EuclideanSpace ℝ (Fin ℓ))
    (z_Q : LatentTokens d_s N) {β : ℝ} (hβ : 0 < β) (P : PMF α) :
    vqvaeTotalLoss (vqvaeReconLoss x xHat) (vqvaeQuantLoss Q z_E z_Q)
        (vqvaeQuantLoss Q z_E z_Q) β (vqvaeUniformPriorKL P) = 0 ↔
      x = xHat ∧ z_E = lookupCodewords Q z_Q ∧ P = PMF.uniformFintype α := by
  rw [vqvaeTotalLoss_def]
  have h1 := vqvaeReconLoss_nonneg x xHat
  have h2 := vqvaeQuantLoss_nonneg Q z_E z_Q
  have h3 := vqvaeUniformPriorKL_nonneg P
  constructor
  · intro h
    have hr : vqvaeReconLoss x xHat = 0 := by nlinarith
    have hq : vqvaeQuantLoss Q z_E z_Q = 0 := by nlinarith
    have hkl : vqvaeUniformPriorKL P = 0 := by nlinarith
    exact ⟨(vqvaeReconLoss_eq_zero_iff x xHat).1 hr,
      (vqvaeQuantLoss_eq_zero_iff Q z_E z_Q).1 hq,
      (vqvaeUniformPriorKL_eq_zero_iff P).1 hkl⟩
  · rintro ⟨hx, hz, hp⟩
    have hr : vqvaeReconLoss x xHat = 0 := (vqvaeReconLoss_eq_zero_iff x xHat).2 hx
    have hq : vqvaeQuantLoss Q z_E z_Q = 0 := (vqvaeQuantLoss_eq_zero_iff Q z_E z_Q).2 hz
    have hkl : vqvaeUniformPriorKL P = 0 := (vqvaeUniformPriorKL_eq_zero_iff P).2 hp
    rw [hr, hq, hkl]
    ring

/-- Variational Information Bottleneck (VIB) objective
$J_{\mathrm{IB}} = I(z_Q; \hat{x}) - \beta I(z_Q; x)$ from which the hyperparameter $\beta$ in
Equation (2) originates (`semanticConf.tex`, Section III-B, line 170). -/
def vibObjective (I_recon I_enc β : ℝ) : ℝ :=
  I_recon - β * I_enc

/-- Definitional unfolding of `vibObjective`. -/
lemma vibObjective_def (I_recon I_enc β : ℝ) :
    vibObjective I_recon I_enc β = I_recon - β * I_enc := rfl

/-- Under the Data Processing Inequality $I(z_Q; \hat{x}) \le I(z_Q; x)$ along the encoding–decoding
Markov chain $x \to z_Q \to \hat{x}$, the VIB objective satisfies
$J_{\mathrm{IB}} \le (1 - \beta) I(z_Q; x)$. -/
theorem vibObjective_le_one_sub_beta_mul {I_recon I_enc : ℝ} (h_dpi : I_recon ≤ I_enc) (β : ℝ) :
    vibObjective I_recon I_enc β ≤ (1 - β) * I_enc := by
  rw [vibObjective_def]
  linarith

end VqvaeTrainingLoss

end Papers.arxiv_2602_13556.Discernment

end
