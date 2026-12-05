module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ouns El Harzli, Yudong Cao, "Autoregressive
   Differentiable Method for Integer Programming", arXiv:2610.02528 (v1),
   https://arxiv.org/abs/2610.02528. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02528.TransformerRollout
public import Papers.arxiv_2610_02528.QKBlockDecomposition

import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators

/-!
# Euclidean Block Parameterization of Causal `SequenceTransformer` Architectures

This module establishes the exact, round-trip invertible Euclidean block decomposition
$(W_Q, W_K, \theta_{\mathrm{rest}})$ of arbitrary `NeuralNetwork.SequenceTransformer`
architectures around any decoder layer `layerIdx` and self-attention head `headIdx`, for Theorem
3 of Ouns El Harzli and Yudong Cao,
*Autoregressive Differentiable Method for Integer Programming* (`arXiv:2610.02528v1`),
under standard Lean axioms:

1. **Exact Dimensions & Block Extraction (`qkAffineDim`, `qkMatDim`, `seqRestDim`)**:
   - Counts the exact Euclidean parameter dimensions for full affine `(wq, wk)` blocks,
     bias-free `(wq.weight, wk.weight)` matrices, and all remaining transformer weights/biases.
2. **Round-Trip Reconstruction & QK-Rescaling (`seqTransformerOfQKRest`,
   `extractSeqTransformer*`)**:
   - `seqTransformerOfQKRest_extract_eq`: proves exact round-trip reconstruction of any
     `SequenceTransformer` from `(extractQ T, extractK T, extractRest T)`.
   - `seqTransformerOfQKRest_rescale_eq`: proves that rescaling `(W_Q, W_K)` by `(c, c⁻¹)`
     agrees identically with `rescaleSequenceTransformerDecoderSelfAttn`.
3. **Coordinate Projection Invariants (`IsAffineCoord`, `IsLayerNormCoord`)**:
   - Exposes coordinate-projection invariants for `seqTransformerOfQKRest`, `packEncLayer`, and
     `packDecLayer` so `TransformerSmoothness` proves joint `ContDiff` regularity cleanly.

## Main declarations

- `qkAffineDim`, `qkMatDim`, `seqRestDim`: exact Euclidean block dimensions.
- `seqTransformerOfQKRest`, `packEncLayer`, `packDecLayer`: `SequenceTransformer` reconstruction.
- `extractSeqTransformerQ`, `extractSeqTransformerK`, `extractSeqTransformerRest`: extraction.
- `seqTransformerOfQKRest_extract_eq`, `seqTransformerOfQKRest_rescale_eq`: round-trip & scaling.
- `IsAffineCoord`, `IsLayerNormCoord`: coordinate-projection predicates for smoothness proofs.

## Source correspondence

- `iclr2027_conference.tex`:
  all declarations in this module support `TransformerSmoothness` and `UniversalTheorem3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_02528

open NeuralNetwork

section ParameterPacking

/-- Flattened Euclidean dimension of an affine projection `AffineLayer d_model d_k`. -/
def qkAffineDim (d_model d_k : ℕ) : ℕ := d_k * d_model + d_k

/-- Definitional unfolding of `qkAffineDim`. -/
lemma qkAffineDim_def (d_model d_k : ℕ) : qkAffineDim d_model d_k = d_k * d_model + d_k := by
  rfl

/-- Flattened Euclidean dimension of a bias-free matrix `Matrix (Fin d_k) (Fin d_model) ℝ`. -/
def qkMatDim (d_model d_k : ℕ) : ℕ := d_k * d_model

/-- Definitional unfolding of `qkMatDim`. -/
lemma qkMatDim_def (d_model d_k : ℕ) : qkMatDim d_model d_k = d_k * d_model := by
  rfl

/-- Canonical equivalence packing `(Fin d_k × Fin d_model) ⊕ Fin d_k` into
`Fin (qkAffineDim d_model d_k)`. -/
def qkAffineEquiv (d_model d_k : ℕ) :
    (Fin d_k × Fin d_model) ⊕ Fin d_k ≃ Fin (qkAffineDim d_model d_k) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin d_k))).trans finSumFinEquiv

private abbrev LayerNormIdx (d : ℕ) : Type := Fin 2 × Fin d

private abbrev AffineIdx (m k : ℕ) : Type := (Fin k × Fin m) ⊕ Fin k

private abbrev FFNIdx (d_model d_ff : ℕ) : Type :=
  AffineIdx d_model d_ff ⊕ AffineIdx d_ff d_model

private abbrev AttnHeadIdx (d_model d_k d_v : ℕ) : Type :=
  AffineIdx d_model d_k ⊕ AffineIdx d_model d_k ⊕ AffineIdx d_model d_v

private abbrev MHAIdx (h d_model d_k d_v : ℕ) : Type :=
  (Fin h × AttnHeadIdx d_model d_k d_v) ⊕ AffineIdx (h * d_v) d_model

private abbrev EncLayerIdx (h d_model d_k d_v d_ff : ℕ) : Type :=
  MHAIdx h d_model d_k d_v ⊕
  FFNIdx d_model d_ff ⊕
  LayerNormIdx d_model ⊕
  LayerNormIdx d_model

private abbrev DecLayerBaseIdx (h d_model d_k d_v d_ff : ℕ) : Type :=
  (Fin h × AffineIdx d_model d_v) ⊕
  AffineIdx (h * d_v) d_model ⊕
  MHAIdx h d_model d_k d_v ⊕
  FFNIdx d_model d_ff ⊕
  LayerNormIdx d_model ⊕
  LayerNormIdx d_model ⊕
  LayerNormIdx d_model

private abbrev SeqRestIdx (d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec : ℕ)
    (layerIdx : Fin L_dec) (headIdx : Fin h) : Type :=
  AffineIdx d_in d_model ⊕
  AffineIdx d_out d_model ⊕
  (Fin nSrc × Fin d_model) ⊕
  (Fin n × Fin d_model) ⊕
  AffineIdx d_model d_out ⊕
  (Fin L_enc × EncLayerIdx h d_model d_k d_v d_ff) ⊕
  (Fin L_dec × DecLayerBaseIdx h d_model d_k d_v d_ff) ⊕
  ({p : Fin L_dec × Fin h // p ≠ (layerIdx, headIdx)} × (Bool × AffineIdx d_model d_k))

@[instance_reducible] private def fintypeSeqRest
    (d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec : ℕ)
    (layerIdx : Fin L_dec) (headIdx : Fin h) :
    Fintype (SeqRestIdx d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx) :=
  @instFintypeSum _ _ inferInstance
    (@instFintypeSum _ _ inferInstance
      (@instFintypeSum _ _ inferInstance
        (@instFintypeSum _ _ inferInstance
          (@instFintypeSum _ _ inferInstance
            (@instFintypeSum _ _ inferInstance
              (@instFintypeSum _ _ inferInstance inferInstance))))))

/-- Exact Euclidean dimension of all `SequenceTransformer` parameters outside the `(wq, wk)`
projections of decoder layer `layerIdx` and head `headIdx`. -/
def seqRestDim (d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec : ℕ)
    (layerIdx : Fin L_dec) (headIdx : Fin h) : ℕ :=
  @Fintype.card
    (SeqRestIdx d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx)
    (fintypeSeqRest d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx)

private noncomputable def seqRestEquiv
    {d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec : ℕ}
    (layerIdx : Fin L_dec) (headIdx : Fin h) :
    SeqRestIdx d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx ≃
      Fin (seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx) :=
  @Fintype.equivFin _
    (fintypeSeqRest d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx)

private def readAffine {m k : ℕ} (L : AffineLayer m k) : AffineIdx m k → ℝ
  | .inl (i, j) => L.weight i j
  | .inr i => L.bias i

private def buildAffine {m k : ℕ} (f : AffineIdx m k → ℝ) : AffineLayer m k where
  weight := Matrix.of fun i j ↦ f (.inl (i, j))
  bias := fun i ↦ f (.inr i)

private lemma buildAffine_readAffine {m k : ℕ} (L : AffineLayer m k) :
    buildAffine (readAffine L) = L := by
  ext <;> rfl

private def readLayerNorm {d : ℕ} (N : LayerNormAffine d) : LayerNormIdx d → ℝ
  | (0, i) => N.gain i
  | (1, i) => N.bias i

private def buildLayerNorm {d : ℕ} (f : LayerNormIdx d → ℝ) : LayerNormAffine d where
  gain := fun i ↦ f (0, i)
  bias := fun i ↦ f (1, i)

private lemma buildLayerNorm_readLayerNorm {d : ℕ} (N : LayerNormAffine d) :
    buildLayerNorm (readLayerNorm N) = N := by
  ext i <;> rfl

private def readFFN {d_model d_ff : ℕ} (F : FeedForwardSublayer d_model d_ff) :
    FFNIdx d_model d_ff → ℝ
  | .inl x => readAffine F.fc1 x
  | .inr x => readAffine F.fc2 x

private def buildFFN {d_model d_ff : ℕ} (f : FFNIdx d_model d_ff → ℝ) :
    FeedForwardSublayer d_model d_ff where
  fc1 := buildAffine (fun x ↦ f (.inl x))
  fc2 := buildAffine (fun x ↦ f (.inr x))

private lemma buildFFN_readFFN {d_model d_ff : ℕ} (F : FeedForwardSublayer d_model d_ff) :
    buildFFN (readFFN F) = F := by
  ext <;> rfl

private def readAttnHead {d_model d_k d_v : ℕ} (H : AttentionHead d_model d_k d_v) :
    AttnHeadIdx d_model d_k d_v → ℝ
  | .inl x => readAffine H.wq x
  | .inr (.inl x) => readAffine H.wk x
  | .inr (.inr x) => readAffine H.wv x

private def buildAttnHead {d_model d_k d_v : ℕ} (f : AttnHeadIdx d_model d_k d_v → ℝ) :
    AttentionHead d_model d_k d_v where
  wq := buildAffine (fun x ↦ f (.inl x))
  wk := buildAffine (fun x ↦ f (.inr (.inl x)))
  wv := buildAffine (fun x ↦ f (.inr (.inr x)))

private lemma buildAttnHead_readAttnHead {d_model d_k d_v : ℕ}
    (H : AttentionHead d_model d_k d_v) : buildAttnHead (readAttnHead H) = H := by
  ext <;> rfl

private def readMHA {h d_model d_k d_v : ℕ} (M : MultiHeadAttention h d_model d_k d_v) :
    MHAIdx h d_model d_k d_v → ℝ
  | .inl (k, x) => readAttnHead (M.heads k) x
  | .inr x => readAffine M.wo x

private def buildMHA {h d_model d_k d_v : ℕ} (f : MHAIdx h d_model d_k d_v → ℝ) :
    MultiHeadAttention h d_model d_k d_v where
  heads := fun k ↦ buildAttnHead (fun x ↦ f (.inl (k, x)))
  wo := buildAffine (fun x ↦ f (.inr x))

private lemma buildMHA_readMHA {h d_model d_k d_v : ℕ}
    (M : MultiHeadAttention h d_model d_k d_v) : buildMHA (readMHA M) = M := by
  ext <;> rfl

private def readEncLayer {h d_model d_k d_v d_ff : ℕ}
    (E : TransformerEncoderLayer h d_model d_k d_v d_ff) :
    EncLayerIdx h d_model d_k d_v d_ff → ℝ
  | .inl x => readMHA E.selfAttn x
  | .inr (.inl x) => readFFN E.ffn x
  | .inr (.inr (.inl x)) => readLayerNorm E.norm1 x
  | .inr (.inr (.inr x)) => readLayerNorm E.norm2 x

private def buildEncLayer {h d_model d_k d_v d_ff : ℕ}
    (f : EncLayerIdx h d_model d_k d_v d_ff → ℝ) :
    TransformerEncoderLayer h d_model d_k d_v d_ff where
  selfAttn := buildMHA (fun x ↦ f (.inl x))
  ffn := buildFFN (fun x ↦ f (.inr (.inl x)))
  norm1 := buildLayerNorm (fun x ↦ f (.inr (.inr (.inl x))))
  norm2 := buildLayerNorm (fun x ↦ f (.inr (.inr (.inr x))))

private lemma buildEncLayer_readEncLayer {h d_model d_k d_v d_ff : ℕ}
    (E : TransformerEncoderLayer h d_model d_k d_v d_ff) :
    buildEncLayer (readEncLayer E) = E := by
  ext <;> rfl

private def readDecLayerBase {h d_model d_k d_v d_ff : ℕ}
    (D : TransformerDecoderLayer h d_model d_k d_v d_ff) :
    DecLayerBaseIdx h d_model d_k d_v d_ff → ℝ
  | .inl (k, x) => readAffine (D.selfAttn.heads k).wv x
  | .inr (.inl x) => readAffine D.selfAttn.wo x
  | .inr (.inr (.inl x)) => readMHA D.crossAttn x
  | .inr (.inr (.inr (.inl x))) => readFFN D.ffn x
  | .inr (.inr (.inr (.inr (.inl x)))) => readLayerNorm D.norm1 x
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => readLayerNorm D.norm2 x
  | .inr (.inr (.inr (.inr (.inr (.inr x))))) => readLayerNorm D.norm3 x

private def buildAffineFromQVec {d_model d_k : ℕ} (v : Fin (qkAffineDim d_model d_k) → ℝ) :
    AffineLayer d_model d_k :=
  buildAffine fun x ↦ v (qkAffineEquiv d_model d_k x)

private lemma buildAffineFromQVec_smul {d_model d_k : ℕ} (c : ℝ)
    (v : EuclideanSpace ℝ (Fin (qkAffineDim d_model d_k))) :
    buildAffineFromQVec (c • v).ofLp =
      ⟨c • (buildAffineFromQVec v.ofLp).weight, c • (buildAffineFromQVec v.ofLp).bias⟩ := by
  ext <;> simp [buildAffineFromQVec, buildAffine]

private noncomputable def restCoord
    {d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec : ℕ}
    (layerIdx : Fin L_dec) (headIdx : Fin h)
    (idx : SeqRestIdx d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx) :
    Fin ((qkAffineDim d_model d_k + qkAffineDim d_model d_k) +
      seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx) :=
  Fin.natAdd (qkAffineDim d_model d_k + qkAffineDim d_model d_k)
    (seqRestEquiv layerIdx headIdx idx)

/-- Reconstruct encoder layer `l` from a flattened Euclidean parameter vector `z`. -/
noncomputable def packEncLayer
    {d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec : ℕ}
    (layerIdx : Fin L_dec) (headIdx : Fin h)
    (z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k + qkAffineDim d_model d_k) +
      seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx)))
    (l : Fin L_enc) : TransformerEncoderLayer h d_model d_k d_v d_ff :=
  buildEncLayer fun x ↦
    z.ofLp (restCoord layerIdx headIdx (.inr (.inr (.inr (.inr (.inr (.inl (l, x))))))))

/-- Reconstruct decoder layer `l` from a flattened Euclidean parameter vector `z`. -/
noncomputable def packDecLayer
    {d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec : ℕ}
    (layerIdx : Fin L_dec) (headIdx : Fin h)
    (z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k + qkAffineDim d_model d_k) +
      seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx)))
    (l : Fin L_dec) : TransformerDecoderLayer h d_model d_k d_v d_ff :=
  let pQ := qkAffineDim d_model d_k
  let pK := qkAffineDim d_model d_k
  let pR := seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx
  let qVec : Fin pQ → ℝ := fun i ↦ z.ofLp (Fin.castAdd pR (Fin.castAdd pK i))
  let kVec : Fin pK → ℝ := fun j ↦ z.ofLp (Fin.castAdd pR (Fin.natAdd pQ j))
  let rFun : SeqRestIdx d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx → ℝ :=
    fun idx ↦ z.ofLp (restCoord layerIdx headIdx idx)
  let base : DecLayerBaseIdx h d_model d_k d_v d_ff → ℝ :=
    fun x ↦ rFun (.inr (.inr (.inr (.inr (.inr (.inr (.inl (l, x))))))))
  { selfAttn :=
      { heads := fun j ↦
          { wq :=
              if hlj : (l, j) = (layerIdx, headIdx) then buildAffineFromQVec qVec
              else buildAffine fun x ↦
                rFun (.inr (.inr (.inr (.inr (.inr (.inr (.inr (⟨(l, j), hlj⟩, false, x))))))))
            wk :=
              if hlj : (l, j) = (layerIdx, headIdx) then buildAffineFromQVec kVec
              else buildAffine fun x ↦
                rFun (.inr (.inr (.inr (.inr (.inr (.inr (.inr (⟨(l, j), hlj⟩, true, x))))))))
            wv := buildAffine fun x ↦ base (.inl (j, x)) }
        wo := buildAffine fun x ↦ base (.inr (.inl x)) }
    crossAttn := buildMHA fun x ↦ base (.inr (.inr (.inl x)))
    ffn := buildFFN fun x ↦ base (.inr (.inr (.inr (.inl x))))
    norm1 := buildLayerNorm fun x ↦ base (.inr (.inr (.inr (.inr (.inl x)))))
    norm2 := buildLayerNorm fun x ↦ base (.inr (.inr (.inr (.inr (.inr (.inl x))))))
    norm3 := buildLayerNorm fun x ↦ base (.inr (.inr (.inr (.inr (.inr (.inr x)))))) }

/-- Reconstruct a `SequenceTransformer` with `L_enc` encoder layers and `L_dec` decoder layers
from a flattened parameter vector `(W_Q, W_K, θ_rest)`, injecting `(W_Q, W_K)` directly into the
query and key affine layers of head `headIdx` in decoder layer `layerIdx`. -/
noncomputable def seqTransformerOfQKRest
    {d_in d_out d_model h d_k d_v d_ff nSrc n : ℕ} (L_enc L_dec : ℕ)
    (layerIdx : Fin L_dec) (headIdx : Fin h)
    (z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k + qkAffineDim d_model d_k) +
      seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx))) :
    SequenceTransformer d_in d_out d_model h d_k d_v d_ff nSrc n :=
  let rFun : SeqRestIdx d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx → ℝ :=
    fun idx ↦ z.ofLp (restCoord layerIdx headIdx idx)
  { inEmbed := buildAffine fun x ↦ rFun (.inl x)
    outEmbed := buildAffine fun x ↦ rFun (.inr (.inl x))
    posEncIn := fun pos a ↦ rFun (.inr (.inr (.inl (pos, a))))
    posEncOut := fun pos a ↦ rFun (.inr (.inr (.inr (.inl (pos, a)))))
    encoder := List.ofFn (packEncLayer layerIdx headIdx z)
    decoder := List.ofFn (packDecLayer layerIdx headIdx z)
    outProj := buildAffine fun x ↦ rFun (.inr (.inr (.inr (.inr (.inl x))))) }

/-- Encoder stack of `seqTransformerOfQKRest` equals `List.map (packEncLayer ...)`. -/
lemma seqTransformerOfQKRest_encoder_eq_map
    {d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec : ℕ}
    (layerIdx : Fin L_dec) (headIdx : Fin h)
    (z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k + qkAffineDim d_model d_k) +
      seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx))) :
    (seqTransformerOfQKRest L_enc L_dec layerIdx headIdx z).encoder =
      (List.finRange L_enc).map (packEncLayer layerIdx headIdx z) := by
  rw [← List.ofFn_eq_map]
  rfl

/-- Decoder stack of `seqTransformerOfQKRest` equals `List.map (packDecLayer ...)`. -/
lemma seqTransformerOfQKRest_decoder_eq_map
    {d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec : ℕ}
    (layerIdx : Fin L_dec) (headIdx : Fin h)
    (z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k + qkAffineDim d_model d_k) +
      seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx))) :
    (seqTransformerOfQKRest L_enc L_dec layerIdx headIdx z).decoder =
      (List.finRange L_dec).map (packDecLayer layerIdx headIdx z) := by
  rw [← List.ofFn_eq_map]
  rfl

/-- Extract the affine query parameters of `(layerIdx, headIdx)` from `T`. -/
noncomputable def extractSeqTransformerQ
    {d_in d_out d_model h d_k d_v d_ff nSrc n : ℕ}
    (T : SequenceTransformer d_in d_out d_model h d_k d_v d_ff nSrc n)
    (layerIdx : Fin T.decoder.length) (headIdx : Fin h) :
    EuclideanSpace ℝ (Fin (qkAffineDim d_model d_k)) :=
  let H := ((T.decoder[layerIdx.1]'layerIdx.2).selfAttn.heads headIdx)
  WithLp.toLp 2 fun i ↦ readAffine H.wq ((qkAffineEquiv d_model d_k).symm i)

/-- Extract the affine key parameters of `(layerIdx, headIdx)` from `T`. -/
noncomputable def extractSeqTransformerK
    {d_in d_out d_model h d_k d_v d_ff nSrc n : ℕ}
    (T : SequenceTransformer d_in d_out d_model h d_k d_v d_ff nSrc n)
    (layerIdx : Fin T.decoder.length) (headIdx : Fin h) :
    EuclideanSpace ℝ (Fin (qkAffineDim d_model d_k)) :=
  let H := ((T.decoder[layerIdx.1]'layerIdx.2).selfAttn.heads headIdx)
  WithLp.toLp 2 fun i ↦ readAffine H.wk ((qkAffineEquiv d_model d_k).symm i)

/-- Extract all remaining parameters of `T` outside `(wq, wk)` of `(layerIdx, headIdx)`. -/
noncomputable def extractSeqTransformerRest
    {d_in d_out d_model h d_k d_v d_ff nSrc n : ℕ}
    (T : SequenceTransformer d_in d_out d_model h d_k d_v d_ff nSrc n)
    (layerIdx : Fin T.decoder.length) (headIdx : Fin h) :
    EuclideanSpace ℝ
      (Fin (seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n
        T.encoder.length T.decoder.length layerIdx headIdx)) :=
  WithLp.toLp 2 fun i ↦
    match (seqRestEquiv layerIdx headIdx).symm i with
    | .inl x => readAffine T.inEmbed x
    | .inr (.inl x) => readAffine T.outEmbed x
    | .inr (.inr (.inl (pos, a))) => T.posEncIn pos a
    | .inr (.inr (.inr (.inl (pos, a)))) => T.posEncOut pos a
    | .inr (.inr (.inr (.inr (.inl x)))) => readAffine T.outProj x
    | .inr (.inr (.inr (.inr (.inr (.inl (l, x)))))) =>
        readEncLayer (T.encoder[l.1]'l.2) x
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (l, x))))))) =>
        readDecLayerBase (T.decoder[l.1]'l.2) x
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (⟨(l, j), _⟩, false, x))))))) =>
        readAffine ((T.decoder[l.1]'l.2).selfAttn.heads j).wq x
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (⟨(l, j), _⟩, true, x))))))) =>
        readAffine ((T.decoder[l.1]'l.2).selfAttn.heads j).wk x

private lemma packQKRestParams_qCoord {pQ pK pR : ℕ}
    (W_Q : EuclideanSpace ℝ (Fin pQ)) (W_K : EuclideanSpace ℝ (Fin pK))
    (θ_rest : EuclideanSpace ℝ (Fin pR)) (i : Fin pQ) :
    (packQKRestParams W_Q W_K θ_rest).ofLp (Fin.castAdd pR (Fin.castAdd pK i)) = W_Q.ofLp i := by
  rw [packQKRestParams_def, WithLp.ofLp_toLp, Fin.append_left, Fin.append_left]

private lemma packQKRestParams_kCoord {pQ pK pR : ℕ}
    (W_Q : EuclideanSpace ℝ (Fin pQ)) (W_K : EuclideanSpace ℝ (Fin pK))
    (θ_rest : EuclideanSpace ℝ (Fin pR)) (j : Fin pK) :
    (packQKRestParams W_Q W_K θ_rest).ofLp (Fin.castAdd pR (Fin.natAdd pQ j)) = W_K.ofLp j := by
  rw [packQKRestParams_def, WithLp.ofLp_toLp, Fin.append_left, Fin.append_right]

private lemma packQKRestParams_restCoord {pQ pK pR : ℕ}
    (W_Q : EuclideanSpace ℝ (Fin pQ)) (W_K : EuclideanSpace ℝ (Fin pK))
    (θ_rest : EuclideanSpace ℝ (Fin pR)) (k : Fin pR) :
    (packQKRestParams W_Q W_K θ_rest).ofLp (Fin.natAdd (pQ + pK) k) = θ_rest.ofLp k := by
  rw [packQKRestParams_def, WithLp.ofLp_toLp, Fin.append_right]

/-- Exact round-trip reconstruction: packing `(extractQ T, extractK T, extractRest T)` recovers `T`
identically. -/
theorem seqTransformerOfQKRest_extract_eq
    {d_in d_out d_model h d_k d_v d_ff nSrc n : ℕ}
    (T : SequenceTransformer d_in d_out d_model h d_k d_v d_ff nSrc n)
    (layerIdx : Fin T.decoder.length) (headIdx : Fin h) :
    seqTransformerOfQKRest T.encoder.length T.decoder.length layerIdx headIdx
      (packQKRestParams (extractSeqTransformerQ T layerIdx headIdx)
        (extractSeqTransformerK T layerIdx headIdx)
        (extractSeqTransformerRest T layerIdx headIdx)) = T := by
  ext1
  · dsimp only [seqTransformerOfQKRest]
    ext <;> simp [restCoord, packQKRestParams_restCoord, extractSeqTransformerRest, buildAffine,
      readAffine]
  · dsimp only [seqTransformerOfQKRest]
    ext <;> simp [restCoord, packQKRestParams_restCoord, extractSeqTransformerRest, buildAffine,
      readAffine]
  · ext pos a
    simp [seqTransformerOfQKRest, restCoord, packQKRestParams_restCoord, extractSeqTransformerRest]
  · ext pos a
    simp [seqTransformerOfQKRest, restCoord, packQKRestParams_restCoord, extractSeqTransformerRest]
  · refine List.ext_getElem (by simp [seqTransformerOfQKRest]) fun l hl₁ hl₂ ↦ ?_
    simp only [seqTransformerOfQKRest, packEncLayer, restCoord, List.getElem_ofFn,
      packQKRestParams_restCoord, extractSeqTransformerRest, Equiv.symm_apply_apply]
    exact buildEncLayer_readEncLayer _
  · refine List.ext_getElem (by simp [seqTransformerOfQKRest]) fun l hl₁ hl₂ ↦ ?_
    simp only [seqTransformerOfQKRest, packDecLayer, restCoord, List.getElem_ofFn,
      packQKRestParams_restCoord, extractSeqTransformerRest, Equiv.symm_apply_apply]
    ext1
    · ext1
      · funext j
        dsimp only
        by_cases hlj : (⟨l, hl₂⟩, j) = (layerIdx, headIdx)
        · have hl' : (⟨l, hl₂⟩ : Fin T.decoder.length) = layerIdx := congrArg Prod.fst hlj
          have hj' : j = headIdx := congrArg Prod.snd hlj
          subst hl' hj'
          rw [dite_eq_left hlj, dite_eq_left hlj]
          refine AttentionHead.ext ?_ ?_ ?_
          · ext <;> simp [buildAffineFromQVec, buildAffine, packQKRestParams_qCoord,
              extractSeqTransformerQ, readAffine]
          · ext <;> simp only [buildAffineFromQVec, buildAffine, Matrix.of_apply,
              packQKRestParams_kCoord, extractSeqTransformerK,
              Equiv.symm_apply_apply, readAffine]
          · ext <;> simp [buildAffine, readDecLayerBase, readAffine]
        · rw [dite_eq_right hlj, dite_eq_right hlj]
          refine AttentionHead.ext ?_ ?_ ?_
          · ext <;> simp [buildAffine, readAffine]
          · ext <;> simp [buildAffine, readAffine]
          · ext <;> simp [buildAffine, readDecLayerBase, readAffine]
      · ext <;> simp [buildAffine, readDecLayerBase, readAffine]
    · exact buildMHA_readMHA _
    · exact buildFFN_readFFN _
    · exact buildLayerNorm_readLayerNorm _
    · exact buildLayerNorm_readLayerNorm _
    · exact buildLayerNorm_readLayerNorm _
  · dsimp only [seqTransformerOfQKRest]
    ext <;> simp [restCoord, packQKRestParams_restCoord, extractSeqTransformerRest, buildAffine,
      readAffine]

/-- Scaling the `(W_Q, W_K)` parameter blocks by `(c, c⁻¹)` matches
`rescaleSequenceTransformerDecoderSelfAttn` identically. -/
theorem seqTransformerOfQKRest_rescale_eq
    {d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec : ℕ}
    (layerIdx : Fin L_dec) (headIdx : Fin h) (c : ℝ)
    (W_Q : EuclideanSpace ℝ (Fin (qkAffineDim d_model d_k)))
    (W_K : EuclideanSpace ℝ (Fin (qkAffineDim d_model d_k)))
    (θ_rest : EuclideanSpace ℝ (Fin (seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n
      L_enc L_dec layerIdx headIdx))) :
    seqTransformerOfQKRest L_enc L_dec layerIdx headIdx (rescaleQKRestParams c W_Q W_K θ_rest) =
      rescaleSequenceTransformerDecoderSelfAttn layerIdx.1 headIdx c
        (seqTransformerOfQKRest L_enc L_dec layerIdx headIdx
          (packQKRestParams W_Q W_K θ_rest)) := by
  ext1
  · simp [seqTransformerOfQKRest, restCoord, rescaleSequenceTransformerDecoderSelfAttn_def,
      rescaleQKRestParams_def, packQKRestParams_restCoord]
  · simp [seqTransformerOfQKRest, restCoord, rescaleSequenceTransformerDecoderSelfAttn_def,
      rescaleQKRestParams_def, packQKRestParams_restCoord]
  · ext pos a
    simp [seqTransformerOfQKRest, restCoord, rescaleSequenceTransformerDecoderSelfAttn_def,
      rescaleQKRestParams_def, packQKRestParams_restCoord]
  · ext pos a
    simp [seqTransformerOfQKRest, restCoord, rescaleSequenceTransformerDecoderSelfAttn_def,
      rescaleQKRestParams_def, packQKRestParams_restCoord]
  · refine List.ext_getElem (by simp [seqTransformerOfQKRest,
      rescaleSequenceTransformerDecoderSelfAttn_def]) fun l hl₁ hl₂ ↦ ?_
    simp only [seqTransformerOfQKRest, packEncLayer, restCoord,
      rescaleSequenceTransformerDecoderSelfAttn_def, List.getElem_ofFn,
      rescaleQKRestParams_def, packQKRestParams_restCoord]
  · refine List.ext_getElem (by simp [seqTransformerOfQKRest,
      rescaleSequenceTransformerDecoderSelfAttn_def, List.length_modify]) fun l hl₁ hl₂ ↦ ?_
    have hl' : l < L_dec := by simpa [seqTransformerOfQKRest] using hl₁
    revert hl₂
    rw [rescaleSequenceTransformerDecoderSelfAttn_def]
    intro hl₂
    simp only [seqTransformerOfQKRest, packDecLayer, restCoord, List.getElem_modify,
      List.getElem_ofFn, rescaleQKRestParams_def, packQKRestParams_restCoord]
    by_cases hlay : l = layerIdx.1
    · subst hlay
      simp only [↓reduceIte, rescaleDecoderLayerSelfAttn_def, rescaleMultiHeadAttention_def,
        Fin.eta]
      refine TransformerDecoderLayer.ext ?_ rfl rfl rfl rfl rfl
      refine MultiHeadAttention.ext ?_ rfl
      funext j
      dsimp only
      by_cases hhd : j = headIdx
      · subst hhd
        rw [Function.update_self, dite_eq_left rfl, dite_eq_left rfl, rescaleAttentionHead_def]
        refine AttentionHead.ext ?_ ?_ rfl
        · ext <;> simp only [dite_eq_left trivial, buildAffineFromQVec, buildAffine,
            Matrix.of_apply, packQKRestParams_qCoord, WithLp.ofLp_smul, Pi.smul_apply,
            smul_eq_mul, Matrix.smul_apply]
        · ext <;> simp only [dite_eq_left trivial, buildAffineFromQVec, buildAffine,
            Matrix.of_apply, packQKRestParams_kCoord, WithLp.ofLp_smul, Pi.smul_apply,
            smul_eq_mul, Matrix.smul_apply]
      · have hne : (layerIdx, j) ≠ (layerIdx, headIdx) := fun h ↦ hhd (congrArg Prod.snd h)
        simp only [Function.update_of_ne hhd, dite_eq_right hne]
    · have hlay' : ¬(layerIdx.1 = l) := fun h ↦ hlay h.symm
      rw [ite_eq_right hlay']
      refine TransformerDecoderLayer.ext ?_ rfl rfl rfl rfl rfl
      refine MultiHeadAttention.ext ?_ rfl
      funext j
      dsimp only
      have hne : ∀ hpf : l < L_dec, ((⟨l, hpf⟩ : Fin L_dec), j) ≠ (layerIdx, headIdx) :=
        fun _ h ↦ hlay (congrArg (Fin.val ∘ Prod.fst) h)
      simp only [dite_eq_right (hne _)]
  · simp [seqTransformerOfQKRest, restCoord, rescaleSequenceTransformerDecoderSelfAttn_def,
      rescaleQKRestParams_def, packQKRestParams_restCoord]

end ParameterPacking

section CoordinateProjections

/-- Predicate stating that every weight and bias entry of a Euclidean-parameterized `AffineLayer`
reads a fixed coordinate of `z : EuclideanSpace ℝ (Fin P)`. -/
def IsAffineCoord {P m k : ℕ} (L : EuclideanSpace ℝ (Fin P) → AffineLayer m k) : Prop :=
  (∀ i j, ∃ idx, ∀ z, (L z).weight i j = z.ofLp idx) ∧
  (∀ i, ∃ idx, ∀ z, (L z).bias i = z.ofLp idx)

/-- Definitional unfolding of `IsAffineCoord`. -/
lemma isAffineCoord_def {P m k : ℕ} (L : EuclideanSpace ℝ (Fin P) → AffineLayer m k) :
    IsAffineCoord L ↔
      (∀ i j, ∃ idx, ∀ z, (L z).weight i j = z.ofLp idx) ∧
      (∀ i, ∃ idx, ∀ z, (L z).bias i = z.ofLp idx) := by rfl

/-- Predicate stating that every gain and bias entry of a Euclidean-parameterized
`LayerNormAffine` reads a fixed coordinate of `z : EuclideanSpace ℝ (Fin P)`. -/
def IsLayerNormCoord {P d : ℕ} (N : EuclideanSpace ℝ (Fin P) → LayerNormAffine d) : Prop :=
  (∀ i, ∃ idx, ∀ z, (N z).gain i = z.ofLp idx) ∧
  (∀ i, ∃ idx, ∀ z, (N z).bias i = z.ofLp idx)

/-- Definitional unfolding of `IsLayerNormCoord`. -/
lemma isLayerNormCoord_def {P d : ℕ} (N : EuclideanSpace ℝ (Fin P) → LayerNormAffine d) :
    IsLayerNormCoord N ↔
      (∀ i, ∃ idx, ∀ z, (N z).gain i = z.ofLp idx) ∧
      (∀ i, ∃ idx, ∀ z, (N z).bias i = z.ofLp idx) := by rfl

/-- Coordinate projection property for embeddings, positional encodings, and output projection of
`seqTransformerOfQKRest`. -/
lemma seqTransformerOfQKRest_top_coord
    {d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec : ℕ}
    (layerIdx : Fin L_dec) (headIdx : Fin h) :
    IsAffineCoord (fun z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k +
        qkAffineDim d_model d_k) + seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n
        L_enc L_dec layerIdx headIdx)) ↦
      (seqTransformerOfQKRest L_enc L_dec layerIdx headIdx z).inEmbed) ∧
    IsAffineCoord (fun z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k +
        qkAffineDim d_model d_k) + seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n
        L_enc L_dec layerIdx headIdx)) ↦
      (seqTransformerOfQKRest L_enc L_dec layerIdx headIdx z).outEmbed) ∧
    IsAffineCoord (fun z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k +
        qkAffineDim d_model d_k) + seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n
        L_enc L_dec layerIdx headIdx)) ↦
      (seqTransformerOfQKRest L_enc L_dec layerIdx headIdx z).outProj) ∧
    (∀ (pos : Fin nSrc) (a : Fin d_model), ∃ idx,
      ∀ z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k + qkAffineDim d_model d_k) +
        seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx)),
      (seqTransformerOfQKRest L_enc L_dec layerIdx headIdx z).posEncIn pos a = z.ofLp idx) ∧
    (∀ (pos : Fin n) (a : Fin d_model), ∃ idx,
      ∀ z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k + qkAffineDim d_model d_k) +
        seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx)),
      (seqTransformerOfQKRest L_enc L_dec layerIdx headIdx z).posEncOut pos a = z.ofLp idx) :=
  ⟨⟨fun _ _ ↦ ⟨_, fun _ ↦ rfl⟩, fun _ ↦ ⟨_, fun _ ↦ rfl⟩⟩,
   ⟨fun _ _ ↦ ⟨_, fun _ ↦ rfl⟩, fun _ ↦ ⟨_, fun _ ↦ rfl⟩⟩,
   ⟨fun _ _ ↦ ⟨_, fun _ ↦ rfl⟩, fun _ ↦ ⟨_, fun _ ↦ rfl⟩⟩,
   fun _ _ ↦ ⟨_, fun _ ↦ rfl⟩,
   fun _ _ ↦ ⟨_, fun _ ↦ rfl⟩⟩

/-- Matrix-weight coordinate evaluation of `extractSeqTransformerQ`. -/
lemma extractSeqTransformerQ_inl
    {d_in d_out d_model h d_k d_v d_ff nSrc n : ℕ}
    (T : SequenceTransformer d_in d_out d_model h d_k d_v d_ff nSrc n)
    (layerIdx : Fin T.decoder.length) (headIdx : Fin h)
    (i : Fin d_k) (j : Fin d_model) :
    (extractSeqTransformerQ T layerIdx headIdx).ofLp
        (qkAffineEquiv d_model d_k (.inl (i, j))) =
      ((T.decoder[layerIdx.1]'layerIdx.2).selfAttn.heads headIdx).wq.weight i j := by
  simp [extractSeqTransformerQ, readAffine]

/-- Bias coordinate evaluation of `extractSeqTransformerQ`. -/
lemma extractSeqTransformerQ_inr
    {d_in d_out d_model h d_k d_v d_ff nSrc n : ℕ}
    (T : SequenceTransformer d_in d_out d_model h d_k d_v d_ff nSrc n)
    (layerIdx : Fin T.decoder.length) (headIdx : Fin h) (i : Fin d_k) :
    (extractSeqTransformerQ T layerIdx headIdx).ofLp (qkAffineEquiv d_model d_k (.inr i)) =
      ((T.decoder[layerIdx.1]'layerIdx.2).selfAttn.heads headIdx).wq.bias i := by
  simp [extractSeqTransformerQ, readAffine]

/-- Matrix-weight coordinate evaluation of `extractSeqTransformerK`. -/
lemma extractSeqTransformerK_inl
    {d_in d_out d_model h d_k d_v d_ff nSrc n : ℕ}
    (T : SequenceTransformer d_in d_out d_model h d_k d_v d_ff nSrc n)
    (layerIdx : Fin T.decoder.length) (headIdx : Fin h)
    (i : Fin d_k) (j : Fin d_model) :
    (extractSeqTransformerK T layerIdx headIdx).ofLp
        (qkAffineEquiv d_model d_k (.inl (i, j))) =
      ((T.decoder[layerIdx.1]'layerIdx.2).selfAttn.heads headIdx).wk.weight i j := by
  simp [extractSeqTransformerK, readAffine]

/-- Bias coordinate evaluation of `extractSeqTransformerK`. -/
lemma extractSeqTransformerK_inr
    {d_in d_out d_model h d_k d_v d_ff nSrc n : ℕ}
    (T : SequenceTransformer d_in d_out d_model h d_k d_v d_ff nSrc n)
    (layerIdx : Fin T.decoder.length) (headIdx : Fin h) (i : Fin d_k) :
    (extractSeqTransformerK T layerIdx headIdx).ofLp (qkAffineEquiv d_model d_k (.inr i)) =
      ((T.decoder[layerIdx.1]'layerIdx.2).selfAttn.heads headIdx).wk.bias i := by
  simp [extractSeqTransformerK, readAffine]

/-- Coordinate projection property for all components of `packEncLayer`. -/
lemma packEncLayer_coord
    {d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec : ℕ}
    (layerIdx : Fin L_dec) (headIdx : Fin h) (l : Fin L_enc) :
    (∀ k,
      IsAffineCoord (fun z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k +
          qkAffineDim d_model d_k) + seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n
          L_enc L_dec layerIdx headIdx)) ↦
        (packEncLayer layerIdx headIdx z l).selfAttn.heads k |>.wq) ∧
      IsAffineCoord (fun z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k +
          qkAffineDim d_model d_k) + seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n
          L_enc L_dec layerIdx headIdx)) ↦
        (packEncLayer layerIdx headIdx z l).selfAttn.heads k |>.wk) ∧
      IsAffineCoord (fun z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k +
          qkAffineDim d_model d_k) + seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n
          L_enc L_dec layerIdx headIdx)) ↦
        (packEncLayer layerIdx headIdx z l).selfAttn.heads k |>.wv)) ∧
    IsAffineCoord (fun z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k +
        qkAffineDim d_model d_k) + seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n
        L_enc L_dec layerIdx headIdx)) ↦
      (packEncLayer layerIdx headIdx z l).selfAttn.wo) ∧
    IsAffineCoord (fun z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k +
        qkAffineDim d_model d_k) + seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n
        L_enc L_dec layerIdx headIdx)) ↦
      (packEncLayer layerIdx headIdx z l).ffn.fc1) ∧
    IsAffineCoord (fun z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k +
        qkAffineDim d_model d_k) + seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n
        L_enc L_dec layerIdx headIdx)) ↦
      (packEncLayer layerIdx headIdx z l).ffn.fc2) ∧
    IsLayerNormCoord (fun z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k +
        qkAffineDim d_model d_k) + seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n
        L_enc L_dec layerIdx headIdx)) ↦
      (packEncLayer layerIdx headIdx z l).norm1) ∧
    IsLayerNormCoord (fun z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k +
        qkAffineDim d_model d_k) + seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n
        L_enc L_dec layerIdx headIdx)) ↦
      (packEncLayer layerIdx headIdx z l).norm2) :=
  ⟨fun _ ↦ ⟨⟨fun _ _ ↦ ⟨_, fun _ ↦ rfl⟩, fun _ ↦ ⟨_, fun _ ↦ rfl⟩⟩,
     ⟨fun _ _ ↦ ⟨_, fun _ ↦ rfl⟩, fun _ ↦ ⟨_, fun _ ↦ rfl⟩⟩,
     ⟨fun _ _ ↦ ⟨_, fun _ ↦ rfl⟩, fun _ ↦ ⟨_, fun _ ↦ rfl⟩⟩⟩,
   ⟨fun _ _ ↦ ⟨_, fun _ ↦ rfl⟩, fun _ ↦ ⟨_, fun _ ↦ rfl⟩⟩,
   ⟨fun _ _ ↦ ⟨_, fun _ ↦ rfl⟩, fun _ ↦ ⟨_, fun _ ↦ rfl⟩⟩,
   ⟨fun _ _ ↦ ⟨_, fun _ ↦ rfl⟩, fun _ ↦ ⟨_, fun _ ↦ rfl⟩⟩,
   ⟨fun _ ↦ ⟨_, fun _ ↦ rfl⟩, fun _ ↦ ⟨_, fun _ ↦ rfl⟩⟩,
   ⟨fun _ ↦ ⟨_, fun _ ↦ rfl⟩, fun _ ↦ ⟨_, fun _ ↦ rfl⟩⟩⟩

/-- Coordinate projection property for all components of `packDecLayer`. -/
lemma packDecLayer_coord
    {d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec : ℕ}
    (layerIdx : Fin L_dec) (headIdx : Fin h) (l : Fin L_dec) :
    (∀ k,
      IsAffineCoord (fun z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k +
          qkAffineDim d_model d_k) + seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n
          L_enc L_dec layerIdx headIdx)) ↦
        (packDecLayer layerIdx headIdx z l).selfAttn.heads k |>.wq) ∧
      IsAffineCoord (fun z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k +
          qkAffineDim d_model d_k) + seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n
          L_enc L_dec layerIdx headIdx)) ↦
        (packDecLayer layerIdx headIdx z l).selfAttn.heads k |>.wk) ∧
      IsAffineCoord (fun z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k +
          qkAffineDim d_model d_k) + seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n
          L_enc L_dec layerIdx headIdx)) ↦
        (packDecLayer layerIdx headIdx z l).selfAttn.heads k |>.wv)) ∧
    IsAffineCoord (fun z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k +
        qkAffineDim d_model d_k) + seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n
        L_enc L_dec layerIdx headIdx)) ↦
      (packDecLayer layerIdx headIdx z l).selfAttn.wo) ∧
    (∀ k,
      IsAffineCoord (fun z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k +
          qkAffineDim d_model d_k) + seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n
          L_enc L_dec layerIdx headIdx)) ↦
        (packDecLayer layerIdx headIdx z l).crossAttn.heads k |>.wq) ∧
      IsAffineCoord (fun z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k +
          qkAffineDim d_model d_k) + seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n
          L_enc L_dec layerIdx headIdx)) ↦
        (packDecLayer layerIdx headIdx z l).crossAttn.heads k |>.wk) ∧
      IsAffineCoord (fun z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k +
          qkAffineDim d_model d_k) + seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n
          L_enc L_dec layerIdx headIdx)) ↦
        (packDecLayer layerIdx headIdx z l).crossAttn.heads k |>.wv)) ∧
    IsAffineCoord (fun z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k +
        qkAffineDim d_model d_k) + seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n
        L_enc L_dec layerIdx headIdx)) ↦
      (packDecLayer layerIdx headIdx z l).crossAttn.wo) ∧
    IsAffineCoord (fun z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k +
        qkAffineDim d_model d_k) + seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n
        L_enc L_dec layerIdx headIdx)) ↦
      (packDecLayer layerIdx headIdx z l).ffn.fc1) ∧
    IsAffineCoord (fun z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k +
        qkAffineDim d_model d_k) + seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n
        L_enc L_dec layerIdx headIdx)) ↦
      (packDecLayer layerIdx headIdx z l).ffn.fc2) ∧
    IsLayerNormCoord (fun z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k +
        qkAffineDim d_model d_k) + seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n
        L_enc L_dec layerIdx headIdx)) ↦
      (packDecLayer layerIdx headIdx z l).norm1) ∧
    IsLayerNormCoord (fun z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k +
        qkAffineDim d_model d_k) + seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n
        L_enc L_dec layerIdx headIdx)) ↦
      (packDecLayer layerIdx headIdx z l).norm2) ∧
    IsLayerNormCoord (fun z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k +
        qkAffineDim d_model d_k) + seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n
        L_enc L_dec layerIdx headIdx)) ↦
      (packDecLayer layerIdx headIdx z l).norm3) := by
  refine ⟨fun k ↦ ⟨⟨fun i j ↦ ?_, fun i ↦ ?_⟩, ⟨fun i j ↦ ?_, fun i ↦ ?_⟩,
      ⟨fun _ _ ↦ ⟨_, fun _ ↦ rfl⟩, fun _ ↦ ⟨_, fun _ ↦ rfl⟩⟩⟩,
    ⟨fun _ _ ↦ ⟨_, fun _ ↦ rfl⟩, fun _ ↦ ⟨_, fun _ ↦ rfl⟩⟩,
    fun _ ↦ ⟨⟨fun _ _ ↦ ⟨_, fun _ ↦ rfl⟩, fun _ ↦ ⟨_, fun _ ↦ rfl⟩⟩,
      ⟨fun _ _ ↦ ⟨_, fun _ ↦ rfl⟩, fun _ ↦ ⟨_, fun _ ↦ rfl⟩⟩,
      ⟨fun _ _ ↦ ⟨_, fun _ ↦ rfl⟩, fun _ ↦ ⟨_, fun _ ↦ rfl⟩⟩⟩,
    ⟨fun _ _ ↦ ⟨_, fun _ ↦ rfl⟩, fun _ ↦ ⟨_, fun _ ↦ rfl⟩⟩,
    ⟨fun _ _ ↦ ⟨_, fun _ ↦ rfl⟩, fun _ ↦ ⟨_, fun _ ↦ rfl⟩⟩,
    ⟨fun _ _ ↦ ⟨_, fun _ ↦ rfl⟩, fun _ ↦ ⟨_, fun _ ↦ rfl⟩⟩,
    ⟨fun _ ↦ ⟨_, fun _ ↦ rfl⟩, fun _ ↦ ⟨_, fun _ ↦ rfl⟩⟩,
    ⟨fun _ ↦ ⟨_, fun _ ↦ rfl⟩, fun _ ↦ ⟨_, fun _ ↦ rfl⟩⟩,
    ⟨fun _ ↦ ⟨_, fun _ ↦ rfl⟩, fun _ ↦ ⟨_, fun _ ↦ rfl⟩⟩⟩
  · by_cases hlj : (l, k) = (layerIdx, headIdx)
    · refine ⟨Fin.castAdd _ (Fin.castAdd _ (qkAffineEquiv d_model d_k (.inl (i, j)))),
        fun z ↦ ?_⟩
      simp only [packDecLayer, dite_eq_left hlj, buildAffineFromQVec, buildAffine, Matrix.of_apply]
    · refine ⟨restCoord layerIdx headIdx (.inr (.inr (.inr (.inr (.inr (.inr (.inr
          (⟨(l, k), hlj⟩, false, .inl (i, j))))))))), fun z ↦ ?_⟩
      simp only [packDecLayer, dite_eq_right hlj, buildAffine, Matrix.of_apply]
  · by_cases hlj : (l, k) = (layerIdx, headIdx)
    · refine ⟨Fin.castAdd _ (Fin.castAdd _ (qkAffineEquiv d_model d_k (.inr i))), fun z ↦ ?_⟩
      simp only [packDecLayer, dite_eq_left hlj, buildAffineFromQVec, buildAffine]
    · refine ⟨restCoord layerIdx headIdx (.inr (.inr (.inr (.inr (.inr (.inr (.inr
          (⟨(l, k), hlj⟩, false, .inr i)))))))), fun z ↦ ?_⟩
      simp only [packDecLayer, dite_eq_right hlj, buildAffine]
  · by_cases hlj : (l, k) = (layerIdx, headIdx)
    · refine ⟨Fin.castAdd _ (Fin.natAdd _ (qkAffineEquiv d_model d_k (.inl (i, j)))),
        fun z ↦ ?_⟩
      simp only [packDecLayer, dite_eq_left hlj, buildAffineFromQVec, buildAffine, Matrix.of_apply]
    · refine ⟨restCoord layerIdx headIdx (.inr (.inr (.inr (.inr (.inr (.inr (.inr
          (⟨(l, k), hlj⟩, true, .inl (i, j))))))))), fun z ↦ ?_⟩
      simp only [packDecLayer, dite_eq_right hlj, buildAffine, Matrix.of_apply]
  · by_cases hlj : (l, k) = (layerIdx, headIdx)
    · refine ⟨Fin.castAdd _ (Fin.natAdd _ (qkAffineEquiv d_model d_k (.inr i))), fun z ↦ ?_⟩
      simp only [packDecLayer, dite_eq_left hlj, buildAffineFromQVec, buildAffine]
    · refine ⟨restCoord layerIdx headIdx (.inr (.inr (.inr (.inr (.inr (.inr (.inr
          (⟨(l, k), hlj⟩, true, .inr i)))))))), fun z ↦ ?_⟩
      simp only [packDecLayer, dite_eq_right hlj, buildAffine]

end CoordinateProjections

section RestCongruence

private noncomputable def extractRestOfFn
    {d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec : ℕ}
    (inEmbed : AffineLayer d_in d_model) (outEmbed : AffineLayer d_out d_model)
    (posEncIn : Fin nSrc → Fin d_model → ℝ) (posEncOut : Fin n → Fin d_model → ℝ)
    (outProj : AffineLayer d_model d_out)
    (enc : Fin L_enc → TransformerEncoderLayer h d_model d_k d_v d_ff)
    (dec : Fin L_dec → TransformerDecoderLayer h d_model d_k d_v d_ff)
    (layerIdx : Fin L_dec) (headIdx : Fin h) :
    EuclideanSpace ℝ
      (Fin (seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx)) :=
  WithLp.toLp 2 fun i ↦
    match (seqRestEquiv layerIdx headIdx).symm i with
    | .inl x => readAffine inEmbed x
    | .inr (.inl x) => readAffine outEmbed x
    | .inr (.inr (.inl (pos, a))) => posEncIn pos a
    | .inr (.inr (.inr (.inl (pos, a)))) => posEncOut pos a
    | .inr (.inr (.inr (.inr (.inl x)))) => readAffine outProj x
    | .inr (.inr (.inr (.inr (.inr (.inl (l, x)))))) => readEncLayer (enc l) x
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (l, x))))))) => readDecLayerBase (dec l) x
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (⟨(l, j), _⟩, false, x))))))) =>
        readAffine ((dec l).selfAttn.heads j).wq x
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (⟨(l, j), _⟩, true, x))))))) =>
        readAffine ((dec l).selfAttn.heads j).wk x

private lemma extractRestOfFn_heq
    {d_in d_out d_model h d_k d_v d_ff nSrc n L_enc₁ L_enc₂ L_dec₁ L_dec₂ : ℕ}
    {in₁ in₂ : AffineLayer d_in d_model} {out₁ out₂ : AffineLayer d_out d_model}
    {peIn₁ peIn₂ : Fin nSrc → Fin d_model → ℝ} {peOut₁ peOut₂ : Fin n → Fin d_model → ℝ}
    {op₁ op₂ : AffineLayer d_model d_out}
    {enc₁ : Fin L_enc₁ → TransformerEncoderLayer h d_model d_k d_v d_ff}
    {enc₂ : Fin L_enc₂ → TransformerEncoderLayer h d_model d_k d_v d_ff}
    {dec₁ : Fin L_dec₁ → TransformerDecoderLayer h d_model d_k d_v d_ff}
    {dec₂ : Fin L_dec₂ → TransformerDecoderLayer h d_model d_k d_v d_ff}
    {layerIdx₁ : Fin L_dec₁} {layerIdx₂ : Fin L_dec₂} (headIdx : Fin h)
    (hEncLen : L_enc₁ = L_enc₂) (hDecLen : L_dec₁ = L_dec₂) (hLayer : layerIdx₁.1 = layerIdx₂.1)
    (hin : in₁ = in₂) (hout : out₁ = out₂)
    (hpeIn : peIn₁ = peIn₂) (hpeOut : peOut₁ = peOut₂) (hop : op₁ = op₂)
    (hEnc : ∀ (l₁ : Fin L_enc₁) (l₂ : Fin L_enc₂), l₁.1 = l₂.1 → enc₁ l₁ = enc₂ l₂)
    (hDec : ∀ (l₁ : Fin L_dec₁) (l₂ : Fin L_dec₂), l₁.1 = l₂.1 →
      (dec₁ l₁).crossAttn = (dec₂ l₂).crossAttn ∧
      (dec₁ l₁).ffn = (dec₂ l₂).ffn ∧
      (dec₁ l₁).norm1 = (dec₂ l₂).norm1 ∧
      (dec₁ l₁).norm2 = (dec₂ l₂).norm2 ∧
      (dec₁ l₁).norm3 = (dec₂ l₂).norm3 ∧
      (dec₁ l₁).selfAttn.wo = (dec₂ l₂).selfAttn.wo ∧
      (∀ k : Fin h, ((dec₁ l₁).selfAttn.heads k).wv = ((dec₂ l₂).selfAttn.heads k).wv) ∧
      (∀ k : Fin h, (l₁, k) ≠ (layerIdx₁, headIdx) →
        ((dec₁ l₁).selfAttn.heads k).wq = ((dec₂ l₂).selfAttn.heads k).wq ∧
        ((dec₁ l₁).selfAttn.heads k).wk = ((dec₂ l₂).selfAttn.heads k).wk)) :
    HEq (extractRestOfFn in₁ out₁ peIn₁ peOut₁ op₁ enc₁ dec₁ layerIdx₁ headIdx)
      (extractRestOfFn in₂ out₂ peIn₂ peOut₂ op₂ enc₂ dec₂ layerIdx₂ headIdx) := by
  subst hEncLen hDecLen hin hout hpeIn hpeOut hop
  have hlay : layerIdx₁ = layerIdx₂ := Fin.ext hLayer
  subst hlay
  refine heq_of_eq ?_
  apply WithLp.ofLp_injective
  ext i
  dsimp only [extractRestOfFn]
  rcases (seqRestEquiv layerIdx₁ headIdx).symm i with
      x | x | pa | pa | x | lx | lx | xqk
  · dsimp only
  · dsimp only
  · dsimp only
  · dsimp only
  · dsimp only
  · obtain ⟨l, x⟩ := lx; dsimp only; rw [hEnc l l rfl]
  · obtain ⟨l, x⟩ := lx
    obtain ⟨hc, hf, hn1, hn2, hn3, hwo, hwv, _⟩ := hDec l l rfl
    dsimp only
    rcases x with ⟨k, y⟩ | y | y | y | y | y | y <;>
      simp only [readDecLayerBase, hc, hf, hn1, hn2, hn3, hwo, hwv]
  · obtain ⟨⟨lj, hlj⟩, b, x⟩ := xqk
    obtain ⟨l, j⟩ := lj
    cases b <;> dsimp only
    · rw [(hDec l l rfl).2.2.2.2.2.2.2 j hlj |>.1]
    · rw [(hDec l l rfl).2.2.2.2.2.2.2 j hlj |>.2]

private lemma extractSeqTransformerRest_eq_extractRestOfFn
    {d_in d_out d_model h d_k d_v d_ff nSrc n : ℕ}
    (T : SequenceTransformer d_in d_out d_model h d_k d_v d_ff nSrc n)
    (layerIdx : Fin T.decoder.length) (headIdx : Fin h) :
    extractSeqTransformerRest T layerIdx headIdx =
      extractRestOfFn T.inEmbed T.outEmbed T.posEncIn T.posEncOut T.outProj
        (fun l ↦ T.encoder[l.1]'l.2) (fun l ↦ T.decoder[l.1]'l.2) layerIdx headIdx := by
  apply WithLp.ofLp_injective
  ext i
  dsimp only [extractSeqTransformerRest, extractRestOfFn]
  rcases (seqRestEquiv layerIdx headIdx).symm i with
      x | x | pa | pa | x | lx | lx | xqk
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · obtain ⟨⟨_, _⟩, b, _⟩ := xqk; cases b <;> rfl

/-- Two `SequenceTransformer`s sharing all components outside `(wq, wk)` of decoder head
`(layerIdx, headIdx)` have `HEq` `extractSeqTransformerRest` parameter vectors. -/
theorem extractSeqTransformerRest_heq_of_congr
    {d_in d_out d_model h d_k d_v d_ff nSrc n : ℕ}
    {T₁ T₂ : SequenceTransformer d_in d_out d_model h d_k d_v d_ff nSrc n}
    {layerIdx₁ : Fin T₁.decoder.length} {layerIdx₂ : Fin T₂.decoder.length}
    (headIdx : Fin h)
    (hEncLen : T₁.encoder.length = T₂.encoder.length)
    (hDecLen : T₁.decoder.length = T₂.decoder.length)
    (hLayer : layerIdx₁.1 = layerIdx₂.1)
    (hin : T₁.inEmbed = T₂.inEmbed) (hout : T₁.outEmbed = T₂.outEmbed)
    (hposIn : T₁.posEncIn = T₂.posEncIn) (hposOut : T₁.posEncOut = T₂.posEncOut)
    (houtProj : T₁.outProj = T₂.outProj)
    (hEnc : ∀ (l₁ : Fin T₁.encoder.length) (l₂ : Fin T₂.encoder.length),
      l₁.1 = l₂.1 → T₁.encoder[l₁.1]'l₁.2 = T₂.encoder[l₂.1]'l₂.2)
    (hDec : ∀ (l₁ : Fin T₁.decoder.length) (l₂ : Fin T₂.decoder.length), l₁.1 = l₂.1 →
      (T₁.decoder[l₁.1]'l₁.2).crossAttn = (T₂.decoder[l₂.1]'l₂.2).crossAttn ∧
      (T₁.decoder[l₁.1]'l₁.2).ffn = (T₂.decoder[l₂.1]'l₂.2).ffn ∧
      (T₁.decoder[l₁.1]'l₁.2).norm1 = (T₂.decoder[l₂.1]'l₂.2).norm1 ∧
      (T₁.decoder[l₁.1]'l₁.2).norm2 = (T₂.decoder[l₂.1]'l₂.2).norm2 ∧
      (T₁.decoder[l₁.1]'l₁.2).norm3 = (T₂.decoder[l₂.1]'l₂.2).norm3 ∧
      (T₁.decoder[l₁.1]'l₁.2).selfAttn.wo = (T₂.decoder[l₂.1]'l₂.2).selfAttn.wo ∧
      (∀ k : Fin h, ((T₁.decoder[l₁.1]'l₁.2).selfAttn.heads k).wv =
        ((T₂.decoder[l₂.1]'l₂.2).selfAttn.heads k).wv) ∧
      (∀ k : Fin h, (l₁, k) ≠ (layerIdx₁, headIdx) →
        ((T₁.decoder[l₁.1]'l₁.2).selfAttn.heads k).wq =
          ((T₂.decoder[l₂.1]'l₂.2).selfAttn.heads k).wq ∧
        ((T₁.decoder[l₁.1]'l₁.2).selfAttn.heads k).wk =
          ((T₂.decoder[l₂.1]'l₂.2).selfAttn.heads k).wk)) :
    HEq (extractSeqTransformerRest T₁ layerIdx₁ headIdx)
      (extractSeqTransformerRest T₂ layerIdx₂ headIdx) := by
  rw [extractSeqTransformerRest_eq_extractRestOfFn T₁ layerIdx₁ headIdx,
    extractSeqTransformerRest_eq_extractRestOfFn T₂ layerIdx₂ headIdx]
  exact extractRestOfFn_heq headIdx hEncLen hDecLen hLayer hin hout hposIn hposOut houtProj
    hEnc hDec

end RestCongruence

end Papers.arxiv_2610_02528
