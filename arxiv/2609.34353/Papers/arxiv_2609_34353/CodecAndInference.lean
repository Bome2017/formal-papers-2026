module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hu Xu, Chun Li, Siyuan Qiu, Zeyan Li,
   Jianfeng Xu, "SemRD-V2X: Closure-Guided Communication with Bounded Inference for Cooperative
   Perception", arXiv:2609.34353 (v1), https://arxiv.org/abs/2609.34353. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_34353.SupportSelection
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Pointwise Channel Codec and Support-Anchored Bounded Differentiable Inference

This module formalizes the pointwise channel codec and the shared-weight Differentiable Inference
Module (DIM) of SemRD-V2X:

1. **Bias-free pointwise channel codec (`PointwiseCodec`, `pointwiseEncode`,
   `pointwiseCodecInit`)**: encodes remote BEV features along the channel axis
   $\mathbf{Z}_i = Q_b(g_{\mathrm{enc}}(\mathbf{F}_i))$, applies the active spatial mask, and
   decodes via bias-free $1 \times 1$ projection
   $\mathbf{X}_i^{(0)} = g_{\mathrm{dec}}(\widetilde{\mathbf{M}}_i \odot \mathbf{Z}_i)$. Proves
   per-position spatial locality and exact vanishing $\mathbf{X}_i^{(0)}(:, h, w) = 0$ at
   unselected mask positions.
2. **Differentiable Inference Module (`DIMParams`, `depthwiseConv3x3`, `groupNorm8`, `gelu`,
   `pointwiseMix`, `gateConv3x3`, `dimStep`, `concreteDimStep`, `dimIter`, `concreteDimIter`)**:
   implements the $\delta$-step shared-weight gated residual update
   $$\mathbf{X}_i^{(t+1)} = \mathbf{X}_i^{(0)} + (1 - \widetilde{\mathbf{M}}_i) \odot
   (\mathbf{X}_i^{(t)} + \mathbf{G}_i^{(t)} \odot \mathbf{P}_i^{(t)}).$$
3. **Theory-to-design invariants (`maskMul_dimIter_eq`, `dimIter_eq_init_add_refinement`,
   `dimIter_eq_init_add_sum_delta_of_zero_omitted`)**: proves that for any binary mask
   $\mathbf{M}_i^\rho \in \{0, 1\}^{H \times W}$, transmitted positions remain anchored
   $\mathbf{M}_i^\rho \odot \mathbf{X}_i^{(t)} = \mathbf{M}_i^\rho \odot \mathbf{X}_i^{(0)}$ for
   all $t \ge 0$, and $\mathbf{X}_i^{(\delta)} = \mathbf{X}_i^{(0)} +
   (1 - \mathbf{M}_i^\rho) \odot \mathbf{R}_i^{(\delta)}$.
4. **Chebyshev receptive-field bound (`chebyshevDist`, `dimIter_congr_ball`,
   `concreteDimIter_congr_ball`)**: proves that $3 \times 3$ depthwise and gate convolutions have
   Chebyshev radius $1$, so $\delta$ DIM iterations depend spatially only on the radius-$\delta$
   Chebyshev neighborhood.

## Main declarations

- `Papers.«arxiv-2609.34353».maskMul`, `Papers.«arxiv-2609.34353».complementMask`,
  `Papers.«arxiv-2609.34353».channelMeanAbs`
- `Papers.«arxiv-2609.34353».PointwiseCodec`, `Papers.«arxiv-2609.34353».pointwiseEncode`,
  `Papers.«arxiv-2609.34353».pointwiseCodecInit`,
  `Papers.«arxiv-2609.34353».pointwiseCodecInit_zero_of_mask_zero`,
  `Papers.«arxiv-2609.34353».one_sub_maskMul_pointwiseCodecInit`,
  `Papers.«arxiv-2609.34353».pointwiseCodecInit_congr`
- `Papers.«arxiv-2609.34353».gelu`, `Papers.«arxiv-2609.34353».zeroPadFeature`,
  `Papers.«arxiv-2609.34353».depthwiseConv3x3`, `Papers.«arxiv-2609.34353».groupNorm8`,
  `Papers.«arxiv-2609.34353».localGroupNorm8`, `Papers.«arxiv-2609.34353».pointwiseMix`,
  `Papers.«arxiv-2609.34353».gateConv3x3`
- `Papers.«arxiv-2609.34353».DIMParams`, `Papers.«arxiv-2609.34353».dimProposal`,
  `Papers.«arxiv-2609.34353».dimGate`, `Papers.«arxiv-2609.34353».dimStep`,
  `Papers.«arxiv-2609.34353».concreteDimStep`, `Papers.«arxiv-2609.34353».dimIter`,
  `Papers.«arxiv-2609.34353».concreteDimIter`, `Papers.«arxiv-2609.34353».dimRefinement`
- `Papers.«arxiv-2609.34353».maskMul_dimIter_eq`,
  `Papers.«arxiv-2609.34353».dimIter_eq_init_add_refinement`,
  `Papers.«arxiv-2609.34353».dimIter_eq_init_add_sum_delta_of_zero_omitted`
- `Papers.«arxiv-2609.34353».chebyshevDist`, `Papers.«arxiv-2609.34353».dimIter_congr_ball`,
  `Papers.«arxiv-2609.34353».concreteDimIter_congr_ball`

## Source correspondence

In `paper.tex` (`arXiv:2609.34353v1`, Sections 3.2 and 3.4):
- `\label{eq:method_constraints}` (support anchoring and cumulative omitted-region refinement):
  `maskMul_dimIter_eq`, `dimIter_eq_init_add_refinement`,
  `dimIter_eq_init_add_sum_delta_of_zero_omitted`.
- `\label{eq:method_codec}`: `PointwiseCodec`, `pointwiseEncode`, `pointwiseCodecInit`,
  `pointwiseCodecInit_zero_of_mask_zero`, `one_sub_maskMul_pointwiseCodecInit`,
  `pointwiseCodecInit_congr`.
- `\label{eq:method_dim}`: `gelu`, `depthwiseConv3x3`, `groupNorm8`, `localGroupNorm8`,
  `pointwiseMix`, `gateConv3x3`, `DIMParams`, `dimProposal`, `dimGate`, `dimStep`,
  `concreteDimStep`, `dimIter`, `concreteDimIter`, `chebyshevDist`, `dimIter_congr_ball`,
  `concreteDimIter_congr_ball`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2609_34353

section MaskAndCodec

/-- Spatial-channel Hadamard product $(\mathbf{M} \odot \mathbf{X})(c, h, w) =
\mathbf{M}(h, w) \mathbf{X}(c, h, w)$. -/
def maskMul {C H W : ℕ} (M : SpatialMask H W) (X : BEVFeature C H W) : BEVFeature C H W :=
  fun c h w ↦ M h w * X c h w

/-- Definitional unfolding of `maskMul`. -/
lemma maskMul_def {C H W : ℕ} (M : SpatialMask H W) (X : BEVFeature C H W)
    (c : Fin C) (h : Fin H) (w : Fin W) :
    maskMul M X c h w = M h w * X c h w := rfl

/-- Spatial complement mask $(1 - \mathbf{M})(h, w) = 1 - \mathbf{M}(h, w)$. -/
def complementMask {H W : ℕ} (M : SpatialMask H W) : SpatialMask H W :=
  fun h w ↦ 1 - M h w

/-- Definitional unfolding of `complementMask`. -/
lemma complementMask_def {H W : ℕ} (M : SpatialMask H W) (h : Fin H) (w : Fin W) :
    complementMask M h w = 1 - M h w := rfl

/-- Channel-averaged feature magnitude $\mathrm{mean}_c |\mathbf{X}(:, h, w)|$. -/
def channelMeanAbs {C H W : ℕ} (X : BEVFeature C H W) : SpatialMask H W :=
  fun h w ↦ (∑ c : Fin C, |X c h w|) / (C : ℝ)

/-- Definitional unfolding of `channelMeanAbs`. -/
lemma channelMeanAbs_def {C H W : ℕ} (X : BEVFeature C H W) (h : Fin H) (w : Fin W) :
    channelMeanAbs X h w = (∑ c : Fin C, |X c h w|) / (C : ℝ) := rfl

/-- Bias-free $1 \times 1$ pointwise channel codec with transport precision simulator $Q_b$
mapping $0 \mapsto 0$. -/
@[ext]
structure PointwiseCodec (C Cz : ℕ) where
  /-- Bias-free $1 \times 1$ encoder projection matrix
  $g_{\mathrm{enc}} \in \mathbb{R}^{C_z \times C}$. -/
  encWeight : Matrix (Fin Cz) (Fin C) ℝ
  /-- Precision-round-trip quantization operator $Q_b : \mathbb{R} \to \mathbb{R}$. -/
  quantize : ℝ → ℝ
  /-- Quantization preserves zero so unselected positions decode to zero. -/
  quantize_zero : quantize 0 = 0
  /-- Bias-free $1 \times 1$ decoder projection matrix
  $g_{\mathrm{dec}} \in \mathbb{R}^{C \times C_z}$. -/
  decWeight : Matrix (Fin C) (Fin Cz) ℝ

/-- Pointwise channel encoding $\mathbf{Z}_i = Q_b(g_{\mathrm{enc}}(\mathbf{F}_i))$. -/
def pointwiseEncode {C Cz H W : ℕ} (codec : PointwiseCodec C Cz)
    (F : BEVFeature C H W) : BEVFeature Cz H W :=
  fun c_z h w ↦ codec.quantize (∑ c : Fin C, codec.encWeight c_z c * F c h w)

/-- Definitional unfolding of `pointwiseEncode`. -/
lemma pointwiseEncode_def {C Cz H W : ℕ} (codec : PointwiseCodec C Cz)
    (F : BEVFeature C H W) (c_z : Fin Cz) (h : Fin H) (w : Fin W) :
    pointwiseEncode codec F c_z h w =
      codec.quantize (∑ c : Fin C, codec.encWeight c_z c * F c h w) := rfl

/-- Decoded initial feature tensor
$\mathbf{X}_i^{(0)} = g_{\mathrm{dec}}(\widetilde{\mathbf{M}}_i \odot \mathbf{Z}_i)$. -/
def pointwiseCodecInit {C Cz H W : ℕ} (codec : PointwiseCodec C Cz)
    (M : SpatialMask H W) (F : BEVFeature C H W) : BEVFeature C H W :=
  fun c h w ↦ ∑ c_z : Fin Cz, codec.decWeight c c_z * (M h w * pointwiseEncode codec F c_z h w)

/-- Definitional unfolding of `pointwiseCodecInit`. -/
lemma pointwiseCodecInit_def {C Cz H W : ℕ} (codec : PointwiseCodec C Cz)
    (M : SpatialMask H W) (F : BEVFeature C H W) (c : Fin C) (h : Fin H) (w : Fin W) :
    pointwiseCodecInit codec M F c h w =
      ∑ c_z : Fin Cz, codec.decWeight c c_z * (M h w * pointwiseEncode codec F c_z h w) := rfl

/-- Because $g_{\mathrm{dec}}$ is bias-free, $\mathbf{X}_i^{(0)}(:, h, w) = 0$ at every unselected
position where $\widetilde{\mathbf{M}}_i(h, w) = 0$. -/
theorem pointwiseCodecInit_zero_of_mask_zero {C Cz H W : ℕ} (codec : PointwiseCodec C Cz)
    (M : SpatialMask H W) (F : BEVFeature C H W) {h : Fin H} {w : Fin W}
    (hM : M h w = 0) (c : Fin C) :
    pointwiseCodecInit codec M F c h w = 0 := by
  rw [pointwiseCodecInit_def]
  exact Finset.sum_eq_zero fun c_z _ ↦ by rw [hM, zero_mul, mul_zero]

/-- For any binary mask $\mathbf{M} \in \{0, 1\}^{H \times W}$, the omitted-position projection
$(1 - \mathbf{M}) \odot \mathbf{X}_i^{(0)}$ vanishes identically. -/
theorem one_sub_maskMul_pointwiseCodecInit {C Cz H W : ℕ} (codec : PointwiseCodec C Cz)
    {M : SpatialMask H W} (hbin : ∀ h w, M h w = 0 ∨ M h w = 1)
    (F : BEVFeature C H W) :
    maskMul (complementMask M) (pointwiseCodecInit codec M F) = 0 := by
  ext c h w
  rw [maskMul_def, complementMask_def]
  rcases hbin h w with h0 | h1
  · rw [pointwiseCodecInit_zero_of_mask_zero codec M F h0 c, mul_zero]
    rfl
  · rw [h1, sub_self, zero_mul]
    rfl

/-- Pointwise spatial locality of the codec: $\mathbf{X}_i^{(0)}(:, h, w)$ depends solely on
$\widetilde{\mathbf{M}}_i(h, w)$ and $\mathbf{F}_i(:, h, w)$ at the single position `(h, w)`. -/
theorem pointwiseCodecInit_congr {C Cz H W : ℕ} (codec : PointwiseCodec C Cz)
    {M₁ M₂ : SpatialMask H W} {F₁ F₂ : BEVFeature C H W} {h : Fin H} {w : Fin W}
    (hM : M₁ h w = M₂ h w) (hF : ∀ c : Fin C, F₁ c h w = F₂ c h w) (c : Fin C) :
    pointwiseCodecInit codec M₁ F₁ c h w = pointwiseCodecInit codec M₂ F₂ c h w := by
  simp only [pointwiseCodecInit_def, pointwiseEncode_def, hM, hF]

end MaskAndCodec

section DIMOperators

/-- Gaussian Error Linear Unit
$\mathrm{GELU}(x) = \frac{1}{2} x (1 + \mathrm{erf}(x / \sqrt{2}))$. -/
def gelu (x : ℝ) : ℝ :=
  ((1 : ℝ) / 2) * x * (1 + TauCeti.Real.erf (x / Real.sqrt 2))

/-- Definitional unfolding of `gelu`. -/
lemma gelu_def (x : ℝ) :
    gelu x = ((1 : ℝ) / 2) * x * (1 + TauCeti.Real.erf (x / Real.sqrt 2)) := rfl

@[simp]
lemma gelu_zero : gelu 0 = 0 := by
  simp [gelu_def]

/-- `gelu` is continuous on `ℝ`. -/
theorem continuous_gelu : Continuous gelu := by
  unfold gelu
  fun_prop

/-- Zero-padded spatial indexing into a BEV feature tensor `X : BEVFeature C H W` at integer
coordinates `(r, col)`. -/
def zeroPadFeature {C H W : ℕ} (X : BEVFeature C H W) (c : Fin C) (r col : ℤ) : ℝ :=
  if hr : 0 ≤ r ∧ r < (H : ℤ) then
    if hc : 0 ≤ col ∧ col < (W : ℤ) then
      X c ⟨r.toNat, by omega⟩ ⟨col.toNat, by omega⟩
    else 0
  else 0

/-- Definitional unfolding of `zeroPadFeature`. -/
lemma zeroPadFeature_def {C H W : ℕ} (X : BEVFeature C H W) (c : Fin C) (r col : ℤ) :
    zeroPadFeature X c r col =
      if hr : 0 ≤ r ∧ r < (H : ℤ) then
        if hc : 0 ≤ col ∧ col < (W : ℤ) then
          X c ⟨r.toNat, by omega⟩ ⟨col.toNat, by omega⟩
        else 0
      else 0 := rfl

/-- Zero-padded spatial indexing into a 2-D spatial map `M : SpatialMask H W` at integer
coordinates `(r, col)`. -/
def zeroPadMask {H W : ℕ} (M : SpatialMask H W) (r col : ℤ) : ℝ :=
  if hr : 0 ≤ r ∧ r < (H : ℤ) then
    if hc : 0 ≤ col ∧ col < (W : ℤ) then
      M ⟨r.toNat, by omega⟩ ⟨col.toNat, by omega⟩
    else 0
  else 0

/-- Definitional unfolding of `zeroPadMask`. -/
lemma zeroPadMask_def {H W : ℕ} (M : SpatialMask H W) (r col : ℤ) :
    zeroPadMask M r col =
      if hr : 0 ≤ r ∧ r < (H : ℤ) then
        if hc : 0 ≤ col ∧ col < (W : ℤ) then
          M ⟨r.toNat, by omega⟩ ⟨col.toNat, by omega⟩
        else 0
      else 0 := rfl

/-- Depthwise $3 \times 3$ spatial convolution $W_d * \mathbf{X}$ with zero boundary padding. -/
def depthwiseConv3x3 {C H W : ℕ} (wd : Fin C → Fin 3 → Fin 3 → ℝ)
    (X : BEVFeature C H W) : BEVFeature C H W :=
  fun c h w ↦
    ∑ dh : Fin 3, ∑ dw : Fin 3,
      wd c dh dw * zeroPadFeature X c ((h.1 : ℤ) + (dh.1 : ℤ) - 1) ((w.1 : ℤ) + (dw.1 : ℤ) - 1)

/-- Definitional unfolding of `depthwiseConv3x3`. -/
lemma depthwiseConv3x3_def {C H W : ℕ} (wd : Fin C → Fin 3 → Fin 3 → ℝ)
    (X : BEVFeature C H W) (c : Fin C) (h : Fin H) (w : Fin W) :
    depthwiseConv3x3 wd X c h w =
      ∑ dh : Fin 3, ∑ dw : Fin 3,
        wd c dh dw *
          zeroPadFeature X c ((h.1 : ℤ) + (dh.1 : ℤ) - 1) ((w.1 : ℤ) + (dw.1 : ℤ) - 1) := rfl

/-- Channel group index in `Fin 8` assigned to channel `c : Fin C` in 8-group GroupNorm. -/
def groupIndex8 {C : ℕ} (c : Fin C) : Fin 8 :=
  ⟨(c.1 * 8) / C, Nat.div_lt_of_lt_mul (by omega)⟩

/-- Finset of channels belonging to group `g : Fin 8` under `groupIndex8`. -/
def groupChannels (C : ℕ) (g : Fin 8) : Finset (Fin C) :=
  Finset.univ.filter (fun c : Fin C ↦ groupIndex8 c = g)

/-- Spatial-channel mean $\mu_g$ of group `g : Fin 8` across `(groupChannels C g) × H × W`. -/
def groupMean {C H W : ℕ} (X : BEVFeature C H W) (g : Fin 8) : ℝ :=
  (∑ c ∈ groupChannels C g, ∑ h : Fin H, ∑ w : Fin W, X c h w) /
    max 1 (((groupChannels C g).card * H * W : ℕ) : ℝ)

/-- Spatial-channel variance $\sigma_g^2$ of group `g : Fin 8` across
`(groupChannels C g) × H × W`. -/
def groupVar {C H W : ℕ} (X : BEVFeature C H W) (g : Fin 8) : ℝ :=
  (∑ c ∈ groupChannels C g, ∑ h : Fin H, ∑ w : Fin W, (X c h w - groupMean X g) ^ 2) /
    max 1 (((groupChannels C g).card * H * W : ℕ) : ℝ)

/-- Eight-group GroupNorm $\mathrm{GN}(X)$ normalizing across each channel group and spatial
lattice `(Fin H × Fin W)` with affine parameters `γ, β : Fin C → ℝ` and `eps : ℝ`. -/
def groupNorm8 {C H W : ℕ} (γ β : Fin C → ℝ) (eps : ℝ)
    (X : BEVFeature C H W) : BEVFeature C H W :=
  fun c h w ↦
    let g := groupIndex8 c
    γ c * ((X c h w - groupMean X g) / Real.sqrt (groupVar X g + eps)) + β c

/-- Definitional unfolding of `groupNorm8`. -/
lemma groupNorm8_def {C H W : ℕ} (γ β : Fin C → ℝ) (eps : ℝ)
    (X : BEVFeature C H W) (c : Fin C) (h : Fin H) (w : Fin W) :
    groupNorm8 γ β eps X c h w =
      γ c * ((X c h w - groupMean X (groupIndex8 c)) /
        Real.sqrt (groupVar X (groupIndex8 c) + eps)) + β c := rfl

/-- Per-position 8-group channel normalization (normalizing across `groupChannels C g` at each
spatial position `(h, w)` independently). -/
def localGroupNorm8 {C H W : ℕ} (γ β : Fin C → ℝ) (eps : ℝ)
    (X : BEVFeature C H W) : BEVFeature C H W :=
  fun c h w ↦
    let g := groupIndex8 c
    let denom := max 1 ((groupChannels C g).card : ℝ)
    let μ := (∑ c' ∈ groupChannels C g, X c' h w) / denom
    let v := (∑ c' ∈ groupChannels C g, (X c' h w - μ) ^ 2) / denom
    γ c * ((X c h w - μ) / Real.sqrt (v + eps)) + β c

/-- Pointwise $1 \times 1$ channel mixer $W_p \in \mathbb{R}^{C \times C}$. -/
def pointwiseMix {C H W : ℕ} (wp : Matrix (Fin C) (Fin C) ℝ)
    (X : BEVFeature C H W) : BEVFeature C H W :=
  fun c h w ↦ ∑ c' : Fin C, wp c c' * X c' h w

/-- Definitional unfolding of `pointwiseMix`. -/
lemma pointwiseMix_def {C H W : ℕ} (wp : Matrix (Fin C) (Fin C) ℝ)
    (X : BEVFeature C H W) (c : Fin C) (h : Fin H) (w : Fin W) :
    pointwiseMix wp X c h w = ∑ c' : Fin C, wp c c' * X c' h w := rfl

/-- Spatial gate $3 \times 3$ convolution + sigmoid
$\mathbf{G}_i^{(t)} = \sigma(W_g * [\mathrm{mean}_c |\mathbf{X}_i^{(t)}|,
\widetilde{\mathbf{M}}_i])$. -/
def gateConv3x3 {C H W : ℕ} (wgFeat wgMask : Fin 3 → Fin 3 → ℝ) (wgBias : ℝ)
    (X : BEVFeature C H W) (M : SpatialMask H W) : SpatialMask H W :=
  fun h w ↦
    Real.sigmoid
      (wgBias +
        ∑ dh : Fin 3, ∑ dw : Fin 3,
          (wgFeat dh dw *
              zeroPadMask (channelMeanAbs X) ((h.1 : ℤ) + (dh.1 : ℤ) - 1)
                ((w.1 : ℤ) + (dw.1 : ℤ) - 1) +
            wgMask dh dw *
              zeroPadMask M ((h.1 : ℤ) + (dh.1 : ℤ) - 1) ((w.1 : ℤ) + (dw.1 : ℤ) - 1)))

/-- Definitional unfolding of `gateConv3x3`. -/
lemma gateConv3x3_def {C H W : ℕ} (wgFeat wgMask : Fin 3 → Fin 3 → ℝ) (wgBias : ℝ)
    (X : BEVFeature C H W) (M : SpatialMask H W) (h : Fin H) (w : Fin W) :
    gateConv3x3 wgFeat wgMask wgBias X M h w =
      Real.sigmoid
        (wgBias +
          ∑ dh : Fin 3, ∑ dw : Fin 3,
            (wgFeat dh dw *
                zeroPadMask (channelMeanAbs X) ((h.1 : ℤ) + (dh.1 : ℤ) - 1)
                  ((w.1 : ℤ) + (dw.1 : ℤ) - 1) +
              wgMask dh dw *
                zeroPadMask M ((h.1 : ℤ) + (dh.1 : ℤ) - 1) ((w.1 : ℤ) + (dw.1 : ℤ) - 1))) := rfl

/-- Spatial gate entries always lie strictly in `(0, 1)`. -/
theorem gateConv3x3_pos {C H W : ℕ} (wgFeat wgMask : Fin 3 → Fin 3 → ℝ) (wgBias : ℝ)
    (X : BEVFeature C H W) (M : SpatialMask H W) (h : Fin H) (w : Fin W) :
    0 < gateConv3x3 wgFeat wgMask wgBias X M h w :=
  Real.sigmoid_pos _

/-- Spatial gate entries are strictly less than `1`. -/
theorem gateConv3x3_lt_one {C H W : ℕ} (wgFeat wgMask : Fin 3 → Fin 3 → ℝ) (wgBias : ℝ)
    (X : BEVFeature C H W) (M : SpatialMask H W) (h : Fin H) (w : Fin W) :
    gateConv3x3 wgFeat wgMask wgBias X M h w < 1 :=
  Real.sigmoid_lt_one _

/-- Shared-weight parameter bundle of the Differentiable Inference Module (DIM). -/
@[ext]
structure DIMParams (C : ℕ) where
  /-- Depthwise $3 \times 3$ convolution weights $W_d$. -/
  wd : Fin C → Fin 3 → Fin 3 → ℝ
  /-- GroupNorm affine scale $\gamma$. -/
  gnGamma : Fin C → ℝ
  /-- GroupNorm affine shift $\beta$. -/
  gnBeta : Fin C → ℝ
  /-- GroupNorm numerical stability constant $\varepsilon$. -/
  gnEps : ℝ
  /-- Pointwise $1 \times 1$ channel mixer $W_p$. -/
  wp : Matrix (Fin C) (Fin C) ℝ
  /-- Spatial gate $3 \times 3$ kernel weights applied to $\mathrm{mean}_c |\mathbf{X}|$. -/
  wgFeat : Fin 3 → Fin 3 → ℝ
  /-- Spatial gate $3 \times 3$ kernel weights applied to the active mask
  $\widetilde{\mathbf{M}}$. -/
  wgMask : Fin 3 → Fin 3 → ℝ
  /-- Spatial gate scalar bias. -/
  wgBias : ℝ

/-- Residual refinement proposal
$\mathbf{P}_i^{(t)} = W_p \, \mathrm{GELU}(\mathrm{GN}(W_d * \mathbf{X}_i^{(t)}))$. -/
def dimProposal {C H W : ℕ} (params : DIMParams C)
    (norm : BEVFeature C H W → BEVFeature C H W) (X : BEVFeature C H W) : BEVFeature C H W :=
  pointwiseMix params.wp (fun c h w ↦ gelu (norm (depthwiseConv3x3 params.wd X) c h w))

/-- Definitional unfolding of `dimProposal`. -/
lemma dimProposal_def {C H W : ℕ} (params : DIMParams C)
    (norm : BEVFeature C H W → BEVFeature C H W) (X : BEVFeature C H W) :
    dimProposal params norm X =
      pointwiseMix params.wp (fun c h w ↦ gelu (norm (depthwiseConv3x3 params.wd X) c h w)) := rfl

/-- Spatial gate $\mathbf{G}_i^{(t)} = \sigma(W_g * [\mathrm{mean}_c |\mathbf{X}_i^{(t)}|,
\widetilde{\mathbf{M}}_i])$. -/
def dimGate {C H W : ℕ} (params : DIMParams C) (M : SpatialMask H W)
    (X : BEVFeature C H W) : SpatialMask H W :=
  gateConv3x3 params.wgFeat params.wgMask params.wgBias X M

/-- Definitional unfolding of `dimGate`. -/
lemma dimGate_def {C H W : ℕ} (params : DIMParams C) (M : SpatialMask H W)
    (X : BEVFeature C H W) :
    dimGate params M X = gateConv3x3 params.wgFeat params.wgMask params.wgBias X M := rfl

/-- Single shared-weight DIM update step
$\mathbf{X}_i^{(t+1)} = \mathbf{X}_i^{(0)} + (1 - \widetilde{\mathbf{M}}_i) \odot
(\mathbf{X}_i^{(t)} + \mathbf{G}_i^{(t)} \odot \mathbf{P}_i^{(t)})$. -/
def dimStep {C H W : ℕ} (params : DIMParams C)
    (norm : BEVFeature C H W → BEVFeature C H W) (M : SpatialMask H W)
    (X₀ X : BEVFeature C H W) : BEVFeature C H W :=
  fun c h w ↦
    X₀ c h w + (1 - M h w) * (X c h w + dimGate params M X h w * dimProposal params norm X c h w)

/-- Definitional unfolding of `dimStep`. -/
lemma dimStep_def {C H W : ℕ} (params : DIMParams C)
    (norm : BEVFeature C H W → BEVFeature C H W) (M : SpatialMask H W)
    (X₀ X : BEVFeature C H W) (c : Fin C) (h : Fin H) (w : Fin W) :
    dimStep params norm M X₀ X c h w =
      X₀ c h w +
        (1 - M h w) * (X c h w + dimGate params M X h w * dimProposal params norm X c h w) := rfl

/-- Concrete DIM step instantiated with eight-group `groupNorm8`. -/
def concreteDimStep {C H W : ℕ} (params : DIMParams C) (M : SpatialMask H W)
    (X₀ X : BEVFeature C H W) : BEVFeature C H W :=
  dimStep params (groupNorm8 params.gnGamma params.gnBeta params.gnEps) M X₀ X

/-- $\delta$-step bounded DIM trajectory $\mathbf{X}_i^{(\delta)}$ starting from
$\mathbf{X}_i^{(0)}$. -/
def dimIter {C H W : ℕ} (params : DIMParams C)
    (norm : BEVFeature C H W → BEVFeature C H W) (M : SpatialMask H W)
    (X₀ : BEVFeature C H W) (δ : ℕ) : BEVFeature C H W :=
  (dimStep params norm M X₀)^[δ] X₀

/-- Concrete $\delta$-step DIM trajectory instantiated with eight-group `groupNorm8`. -/
def concreteDimIter {C H W : ℕ} (params : DIMParams C) (M : SpatialMask H W)
    (X₀ : BEVFeature C H W) (δ : ℕ) : BEVFeature C H W :=
  dimIter params (groupNorm8 params.gnGamma params.gnBeta params.gnEps) M X₀ δ

@[simp]
lemma dimIter_zero {C H W : ℕ} (params : DIMParams C)
    (norm : BEVFeature C H W → BEVFeature C H W) (M : SpatialMask H W)
    (X₀ : BEVFeature C H W) :
    dimIter params norm M X₀ 0 = X₀ := rfl

lemma dimIter_succ {C H W : ℕ} (params : DIMParams C)
    (norm : BEVFeature C H W → BEVFeature C H W) (M : SpatialMask H W)
    (X₀ : BEVFeature C H W) (t : ℕ) :
    dimIter params norm M X₀ (t + 1) =
      dimStep params norm M X₀ (dimIter params norm M X₀ t) :=
  Function.iterate_succ_apply' (dimStep params norm M X₀) t X₀

end DIMOperators

section SupportAnchoringInvariants

/-- **Support-anchoring invariant (`\label{eq:method_constraints}`)**: for any binary mask
$\mathbf{M}_i^\rho \in \{0, 1\}^{H \times W}$ and any refinement depth $t \ge 0$,
$\mathbf{M}_i^\rho \odot \mathbf{X}_i^{(t)} = \mathbf{M}_i^\rho \odot \mathbf{X}_i^{(0)}$. -/
theorem maskMul_dimIter_eq {C H W : ℕ} (params : DIMParams C)
    (norm : BEVFeature C H W → BEVFeature C H W) {M : SpatialMask H W}
    (hbin : ∀ h w, M h w = 0 ∨ M h w = 1) (X₀ : BEVFeature C H W) (t : ℕ) :
    maskMul M (dimIter params norm M X₀ t) = maskMul M X₀ := by
  ext c h w
  rw [maskMul_def, maskMul_def]
  rcases hbin h w with h0 | h1
  · simp [h0]
  · cases t with
    | zero => rfl
    | succ t' =>
      rw [dimIter_succ, dimStep_def, h1, sub_self, zero_mul, add_zero]

/-- Cumulative omitted-region refinement tensor $\mathbf{R}_i^{(\delta)}$ satisfying
$\mathbf{X}_i^{(\delta)} = \mathbf{X}_i^{(0)} + (1 - \mathbf{M}_i^\rho) \odot
\mathbf{R}_i^{(\delta)}$. -/
def dimRefinement {C H W : ℕ} (params : DIMParams C)
    (norm : BEVFeature C H W → BEVFeature C H W) (M : SpatialMask H W)
    (X₀ : BEVFeature C H W) : ℕ → BEVFeature C H W
  | 0 => 0
  | t + 1 =>
    fun c h w ↦
      X₀ c h w + dimRefinement params norm M X₀ t c h w +
        dimGate params M (dimIter params norm M X₀ t) h w *
          dimProposal params norm (dimIter params norm M X₀ t) c h w

/-- **Omitted-region refinement decomposition (`\label{eq:method_constraints}`)**: for any binary
mask $\mathbf{M}_i^\rho \in \{0, 1\}^{H \times W}$ and any depth $\delta \ge 0$,
$\mathbf{X}_i^{(\delta)} = \mathbf{X}_i^{(0)} + (1 - \mathbf{M}_i^\rho) \odot
\mathbf{R}_i^{(\delta)}$. -/
theorem dimIter_eq_init_add_refinement {C H W : ℕ} (params : DIMParams C)
    (norm : BEVFeature C H W → BEVFeature C H W) {M : SpatialMask H W}
    (hbin : ∀ h w, M h w = 0 ∨ M h w = 1) (X₀ : BEVFeature C H W) (δ : ℕ) :
    dimIter params norm M X₀ δ =
      fun c h w ↦ X₀ c h w + (1 - M h w) * dimRefinement params norm M X₀ δ c h w := by
  induction δ with
  | zero =>
    ext c h w
    simp [dimRefinement]
  | succ t ih =>
    ext c h w
    rw [dimIter_succ, dimStep_def]
    have hiter : dimIter params norm M X₀ t c h w =
        X₀ c h w + (1 - M h w) * dimRefinement params norm M X₀ t c h w :=
      congrFun (congrFun (congrFun ih c) h) w
    rw [hiter]
    dsimp only [dimRefinement]
    rcases hbin h w with h0 | h1
    · rw [h0]
      ring
    · rw [h1]
      ring

/-- When $\mathbf{X}_i^{(0)}$ vanishes at unselected hard-mask positions (as guaranteed by the
bias-free pointwise codec `pointwiseCodecInit`), the cumulative refinement equals the direct sum
of gated proposals $\sum_{t < \delta} \mathbf{G}_i^{(t)} \odot \mathbf{P}_i^{(t)}$. -/
theorem dimIter_eq_init_add_sum_delta_of_zero_omitted {C H W : ℕ} (params : DIMParams C)
    (norm : BEVFeature C H W → BEVFeature C H W) {M : SpatialMask H W}
    (hbin : ∀ h w, M h w = 0 ∨ M h w = 1) {X₀ : BEVFeature C H W}
    (homit : maskMul (complementMask M) X₀ = 0) (δ : ℕ) (c : Fin C) (h : Fin H) (w : Fin W) :
    dimIter params norm M X₀ δ c h w =
      X₀ c h w +
        (1 - M h w) *
          (∑ t ∈ Finset.range δ,
            dimGate params M (dimIter params norm M X₀ t) h w *
              dimProposal params norm (dimIter params norm M X₀ t) c h w) := by
  have homit_pt : (1 - M h w) * X₀ c h w = 0 := by
    have hpt := congrFun (congrFun (congrFun homit c) h) w
    simpa [maskMul_def, complementMask_def] using hpt
  induction δ with
  | zero => simp
  | succ t ih =>
    rw [dimIter_succ, dimStep_def, ih, Finset.sum_range_succ, mul_add]
    rcases hbin h w with h0 | h1
    · rw [h0] at homit_pt ⊢
      linarith
    · rw [h1]
      ring

end SupportAnchoringInvariants

section ReceptiveField

/-- Chebyshev ($L_\infty$) grid distance on `Fin H × Fin W`. -/
def chebyshevDist {H W : ℕ} (p q : Fin H × Fin W) : ℕ :=
  max (Int.natAbs ((p.1 : ℤ) - (q.1 : ℤ))) (Int.natAbs ((p.2 : ℤ) - (q.2 : ℤ)))

/-- Definitional unfolding of `chebyshevDist`. -/
lemma chebyshevDist_def {H W : ℕ} (p q : Fin H × Fin W) :
    chebyshevDist p q =
      max (Int.natAbs ((p.1 : ℤ) - (q.1 : ℤ))) (Int.natAbs ((p.2 : ℤ) - (q.2 : ℤ))) := rfl

@[simp]
lemma chebyshevDist_self {H W : ℕ} (p : Fin H × Fin W) : chebyshevDist p p = 0 := by
  simp [chebyshevDist_def]

lemma chebyshevDist_comm {H W : ℕ} (p q : Fin H × Fin W) :
    chebyshevDist p q = chebyshevDist q p := by
  have h1 : Int.natAbs ((p.1 : ℤ) - (q.1 : ℤ)) = Int.natAbs ((q.1 : ℤ) - (p.1 : ℤ)) := by omega
  have h2 : Int.natAbs ((p.2 : ℤ) - (q.2 : ℤ)) = Int.natAbs ((q.2 : ℤ) - (p.2 : ℤ)) := by omega
  rw [chebyshevDist_def, chebyshevDist_def, h1, h2]

lemma chebyshevDist_triangle {H W : ℕ} (p q r : Fin H × Fin W) :
    chebyshevDist p r ≤ chebyshevDist p q + chebyshevDist q r := by
  simp only [chebyshevDist_def]
  have h1 : Int.natAbs ((p.1 : ℤ) - (r.1 : ℤ)) ≤
      Int.natAbs ((p.1 : ℤ) - (q.1 : ℤ)) + Int.natAbs ((q.1 : ℤ) - (r.1 : ℤ)) := by
    have heq : (p.1 : ℤ) - (r.1 : ℤ) = ((p.1 : ℤ) - (q.1 : ℤ)) + ((q.1 : ℤ) - (r.1 : ℤ)) := by
      ring
    rw [heq]
    exact Int.natAbs_add_le _ _
  have h2 : Int.natAbs ((p.2 : ℤ) - (r.2 : ℤ)) ≤
      Int.natAbs ((p.2 : ℤ) - (q.2 : ℤ)) + Int.natAbs ((q.2 : ℤ) - (r.2 : ℤ)) := by
    have heq : (p.2 : ℤ) - (r.2 : ℤ) = ((p.2 : ℤ) - (q.2 : ℤ)) + ((q.2 : ℤ) - (r.2 : ℤ)) := by
      ring
    rw [heq]
    exact Int.natAbs_add_le _ _
  omega

private lemma zeroPadFeature_congr_window {C H W : ℕ} {X Y : BEVFeature C H W}
    {h : Fin H} {w : Fin W}
    (hXY : ∀ q : Fin H × Fin W, chebyshevDist (h, w) q ≤ 1 → ∀ c, X c q.1 q.2 = Y c q.1 q.2)
    (c : Fin C) (dh dw : Fin 3) :
    zeroPadFeature X c ((h.1 : ℤ) + (dh.1 : ℤ) - 1) ((w.1 : ℤ) + (dw.1 : ℤ) - 1) =
      zeroPadFeature Y c ((h.1 : ℤ) + (dh.1 : ℤ) - 1) ((w.1 : ℤ) + (dw.1 : ℤ) - 1) := by
  rw [zeroPadFeature_def, zeroPadFeature_def]
  split_ifs with hr hc
  · apply hXY (⟨((h.1 : ℤ) + (dh.1 : ℤ) - 1).toNat, by omega⟩,
      ⟨((w.1 : ℤ) + (dw.1 : ℤ) - 1).toNat, by omega⟩)
    rw [chebyshevDist_def]
    dsimp only
    have hdh : dh.1 < 3 := dh.2
    have hdw : dw.1 < 3 := dw.2
    omega
  · rfl
  · rfl

private lemma zeroPadMask_congr_window {H W : ℕ} {M₁ M₂ : SpatialMask H W}
    {h : Fin H} {w : Fin W}
    (hM : ∀ q : Fin H × Fin W, chebyshevDist (h, w) q ≤ 1 → M₁ q.1 q.2 = M₂ q.1 q.2)
    (dh dw : Fin 3) :
    zeroPadMask M₁ ((h.1 : ℤ) + (dh.1 : ℤ) - 1) ((w.1 : ℤ) + (dw.1 : ℤ) - 1) =
      zeroPadMask M₂ ((h.1 : ℤ) + (dh.1 : ℤ) - 1) ((w.1 : ℤ) + (dw.1 : ℤ) - 1) := by
  rw [zeroPadMask_def, zeroPadMask_def]
  split_ifs with hr hc
  · apply hM (⟨((h.1 : ℤ) + (dh.1 : ℤ) - 1).toNat, by omega⟩,
      ⟨((w.1 : ℤ) + (dw.1 : ℤ) - 1).toNat, by omega⟩)
    rw [chebyshevDist_def]
    dsimp only
    have hdh : dh.1 < 3 := dh.2
    have hdw : dw.1 < 3 := dw.2
    omega
  · rfl
  · rfl

/-- Depthwise $3 \times 3$ convolution at `(h, w)` depends only on the radius-`1` Chebyshev ball
around `(h, w)`. -/
theorem depthwiseConv3x3_congr_ball {C H W : ℕ} (wd : Fin C → Fin 3 → Fin 3 → ℝ)
    {X Y : BEVFeature C H W} {h : Fin H} {w : Fin W}
    (hXY : ∀ q : Fin H × Fin W, chebyshevDist (h, w) q ≤ 1 → ∀ c, X c q.1 q.2 = Y c q.1 q.2)
    (c : Fin C) :
    depthwiseConv3x3 wd X c h w = depthwiseConv3x3 wd Y c h w := by
  rw [depthwiseConv3x3_def, depthwiseConv3x3_def]
  refine Finset.sum_congr rfl fun dh _ ↦ Finset.sum_congr rfl fun dw _ ↦ ?_
  rw [zeroPadFeature_congr_window hXY c dh dw]

/-- Spatial gate $3 \times 3$ convolution at `(h, w)` depends only on the radius-`1` Chebyshev ball
around `(h, w)`. -/
theorem gateConv3x3_congr_ball {C H W : ℕ} (wgFeat wgMask : Fin 3 → Fin 3 → ℝ) (wgBias : ℝ)
    {X Y : BEVFeature C H W} {M₁ M₂ : SpatialMask H W} {h : Fin H} {w : Fin W}
    (hXY : ∀ q : Fin H × Fin W, chebyshevDist (h, w) q ≤ 1 → ∀ c, X c q.1 q.2 = Y c q.1 q.2)
    (hM : ∀ q : Fin H × Fin W, chebyshevDist (h, w) q ≤ 1 → M₁ q.1 q.2 = M₂ q.1 q.2) :
    gateConv3x3 wgFeat wgMask wgBias X M₁ h w = gateConv3x3 wgFeat wgMask wgBias Y M₂ h w := by
  rw [gateConv3x3_def, gateConv3x3_def]
  congr 2
  refine Finset.sum_congr rfl fun dh _ ↦ Finset.sum_congr rfl fun dw _ ↦ ?_
  have hmean : ∀ q : Fin H × Fin W, chebyshevDist (h, w) q ≤ 1 →
      channelMeanAbs X q.1 q.2 = channelMeanAbs Y q.1 q.2 := fun q hq ↦ by
    rw [channelMeanAbs_def, channelMeanAbs_def]
    congr 1
    exact Finset.sum_congr rfl fun c _ ↦ by rw [hXY q hq c]
  rw [zeroPadMask_congr_window hmean dh dw, zeroPadMask_congr_window hM dh dw]

/-- **Bounded Chebyshev receptive field (spatially pointwise normalization)**: if `norm` acts
spatially pointwise (`norm X · h w` depends only on `X · h w`, e.g., `localGroupNorm8`), then
`δ` DIM iterations at position `p` depend solely on the radius-`δ` Chebyshev neighborhood of `p`. -/
theorem dimIter_congr_ball {C H W : ℕ} (params : DIMParams C)
    (norm : BEVFeature C H W → BEVFeature C H W)
    (hnorm : ∀ (X Y : BEVFeature C H W) (h : Fin H) (w : Fin W),
      (∀ c, X c h w = Y c h w) → ∀ c, norm X c h w = norm Y c h w)
    {M₁ M₂ : SpatialMask H W} {X₀ Y₀ : BEVFeature C H W}
    (δ : ℕ) {p : Fin H × Fin W}
    (hXY : ∀ q : Fin H × Fin W, chebyshevDist p q ≤ δ → ∀ c, X₀ c q.1 q.2 = Y₀ c q.1 q.2)
    (hM : ∀ q : Fin H × Fin W, chebyshevDist p q ≤ δ → M₁ q.1 q.2 = M₂ q.1 q.2)
    (c : Fin C) :
    dimIter params norm M₁ X₀ δ c p.1 p.2 = dimIter params norm M₂ Y₀ δ c p.1 p.2 := by
  induction δ generalizing p c with
  | zero =>
    exact hXY p (by simp) c
  | succ k ih =>
    rw [dimIter_succ, dimIter_succ, dimStep_def, dimStep_def]
    have hp0 : chebyshevDist p p ≤ k + 1 := by simp
    have hX₀_p : X₀ c p.1 p.2 = Y₀ c p.1 p.2 := hXY p hp0 c
    have hM_p : M₁ p.1 p.2 = M₂ p.1 p.2 := hM p hp0
    have hball_k : ∀ q : Fin H × Fin W, chebyshevDist p q ≤ 1 →
        ∀ c', dimIter params norm M₁ X₀ k c' q.1 q.2 =
          dimIter params norm M₂ Y₀ k c' q.1 q.2 := by
      intro q hq c'
      refine ih (p := q) (fun r hr c'' ↦ hXY r ?_ c'') (fun r hr ↦ hM r ?_) c'
      · exact (chebyshevDist_triangle p q r).trans (by omega)
      · exact (chebyshevDist_triangle p q r).trans (by omega)
    have hq0 : dimIter params norm M₁ X₀ k c p.1 p.2 =
        dimIter params norm M₂ Y₀ k c p.1 p.2 :=
      hball_k p (by simp) c
    have hgate : dimGate params M₁ (dimIter params norm M₁ X₀ k) p.1 p.2 =
        dimGate params M₂ (dimIter params norm M₂ Y₀ k) p.1 p.2 :=
      gateConv3x3_congr_ball params.wgFeat params.wgMask params.wgBias hball_k
        (fun q hq ↦ hM q (hq.trans (by omega)))
    have hprop : dimProposal params norm (dimIter params norm M₁ X₀ k) c p.1 p.2 =
        dimProposal params norm (dimIter params norm M₂ Y₀ k) c p.1 p.2 := by
      rw [dimProposal_def, dimProposal_def, pointwiseMix_def, pointwiseMix_def]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      congr 2
      exact hnorm _ _ p.1 p.2 (fun c'' ↦ depthwiseConv3x3_congr_ball params.wd hball_k c'') c'
    rw [hX₀_p, hM_p, hq0, hgate, hprop]

/-- **Bounded Chebyshev receptive field for `concreteDimIter` (with global `groupNorm8`)**:
when initial features and masks agree on the radius-`δ` Chebyshev ball around `p` and the
per-group mean and variance statistics of `depthwiseConv3x3` match along steps `t < δ`, the
`δ`-step `concreteDimIter` outputs agree at `p`. -/
theorem concreteDimIter_congr_ball {C H W : ℕ} (params : DIMParams C)
    {M₁ M₂ : SpatialMask H W} {X₀ Y₀ : BEVFeature C H W}
    (δ : ℕ) {p : Fin H × Fin W}
    (hXY : ∀ q : Fin H × Fin W, chebyshevDist p q ≤ δ → ∀ c, X₀ c q.1 q.2 = Y₀ c q.1 q.2)
    (hM : ∀ q : Fin H × Fin W, chebyshevDist p q ≤ δ → M₁ q.1 q.2 = M₂ q.1 q.2)
    (hstats : ∀ t < δ, ∀ g : Fin 8,
      groupMean (depthwiseConv3x3 params.wd (concreteDimIter params M₁ X₀ t)) g =
        groupMean (depthwiseConv3x3 params.wd (concreteDimIter params M₂ Y₀ t)) g ∧
      groupVar (depthwiseConv3x3 params.wd (concreteDimIter params M₁ X₀ t)) g =
        groupVar (depthwiseConv3x3 params.wd (concreteDimIter params M₂ Y₀ t)) g)
    (c : Fin C) :
    concreteDimIter params M₁ X₀ δ c p.1 p.2 =
      concreteDimIter params M₂ Y₀ δ c p.1 p.2 := by
  induction δ generalizing p c with
  | zero =>
    exact hXY p (by simp) c
  | succ k ih =>
    rw [concreteDimIter, dimIter_succ, dimStep_def, concreteDimIter, dimIter_succ, dimStep_def]
    have hp0 : chebyshevDist p p ≤ k + 1 := by simp
    have hX₀_p : X₀ c p.1 p.2 = Y₀ c p.1 p.2 := hXY p hp0 c
    have hM_p : M₁ p.1 p.2 = M₂ p.1 p.2 := hM p hp0
    have hball_k : ∀ q : Fin H × Fin W, chebyshevDist p q ≤ 1 →
        ∀ c', concreteDimIter params M₁ X₀ k c' q.1 q.2 =
          concreteDimIter params M₂ Y₀ k c' q.1 q.2 := by
      intro q hq c'
      refine ih (p := q) (fun r hr c'' ↦ hXY r ?_ c'') (fun r hr ↦ hM r ?_)
        (fun t ht g ↦ hstats t (by omega) g) c'
      · exact (chebyshevDist_triangle p q r).trans (by omega)
      · exact (chebyshevDist_triangle p q r).trans (by omega)
    have hq0 :
        dimIter params (groupNorm8 params.gnGamma params.gnBeta params.gnEps) M₁ X₀ k c p.1 p.2 =
          dimIter params (groupNorm8 params.gnGamma params.gnBeta params.gnEps) M₂ Y₀ k c p.1 p.2 :=
      hball_k p (by simp) c
    have hgate : dimGate params M₁
          (dimIter params (groupNorm8 params.gnGamma params.gnBeta params.gnEps) M₁ X₀ k) p.1 p.2 =
        dimGate params M₂
          (dimIter params (groupNorm8 params.gnGamma params.gnBeta params.gnEps) M₂ Y₀ k) p.1 p.2 :=
      gateConv3x3_congr_ball params.wgFeat params.wgMask params.wgBias hball_k
        (fun q hq ↦ hM q (hq.trans (by omega)))
    have hprop : dimProposal params
          (groupNorm8 params.gnGamma params.gnBeta params.gnEps)
          (dimIter params (groupNorm8 params.gnGamma params.gnBeta params.gnEps) M₁ X₀ k)
          c p.1 p.2 =
        dimProposal params
          (groupNorm8 params.gnGamma params.gnBeta params.gnEps)
          (dimIter params (groupNorm8 params.gnGamma params.gnBeta params.gnEps) M₂ Y₀ k)
          c p.1 p.2 := by
      rw [dimProposal_def, dimProposal_def, pointwiseMix_def, pointwiseMix_def]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      congr 2
      rw [groupNorm8_def, groupNorm8_def]
      have hconv : depthwiseConv3x3 params.wd
            (dimIter params (groupNorm8 params.gnGamma params.gnBeta params.gnEps) M₁ X₀ k)
            c' p.1 p.2 =
          depthwiseConv3x3 params.wd
            (dimIter params (groupNorm8 params.gnGamma params.gnBeta params.gnEps) M₂ Y₀ k)
            c' p.1 p.2 :=
        depthwiseConv3x3_congr_ball params.wd hball_k c'
      have hst := hstats k (Nat.lt_succ_self k) (groupIndex8 c')
      change params.gnGamma c' * ((_ - groupMean (depthwiseConv3x3 params.wd
          (concreteDimIter params M₁ X₀ k)) (groupIndex8 c')) /
        Real.sqrt (groupVar (depthwiseConv3x3 params.wd
          (concreteDimIter params M₁ X₀ k)) (groupIndex8 c') + params.gnEps)) + params.gnBeta c' =
        params.gnGamma c' * ((_ - groupMean (depthwiseConv3x3 params.wd
          (concreteDimIter params M₂ Y₀ k)) (groupIndex8 c')) /
        Real.sqrt (groupVar (depthwiseConv3x3 params.wd
          (concreteDimIter params M₂ Y₀ k)) (groupIndex8 c') + params.gnEps)) + params.gnBeta c'
      rw [hconv, hst.1, hst.2]
    rw [hX₀_p, hM_p, hq0, hgate, hprop]

end ReceptiveField

end Papers.arxiv_2609_34353

end
