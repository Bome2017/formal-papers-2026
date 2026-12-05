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

public import Papers.arxiv_2610_02528.Basic
public import PaperLib.NumericalAnalysis.Transformer.Attention
public import PaperLib.NumericalAnalysis.Transformer.Architecture

/-!
# Causal Autoregressive Transformer Rollout and Attention QK-Rescaling Invariance

This module defines the step-by-step causal autoregressive relaxed rollout
`autoregressiveRollout` of a `NeuralNetwork.SequenceTransformer` with binary Gumbel--softmax
activations and proves attention query--key rescaling invariance from Ouns El Harzli and Yudong Cao,
*Autoregressive Differentiable Method for Integer Programming* (`arXiv:2610.02528v1`),
under standard Lean axioms:

1. **Autoregressive relaxed rollout (`autoregressivePrefix`, `autoregressiveRollout`)**:
   - Generates $\tilde{x}_\theta \in (0, 1)^n$ sequentially from causal prefixes via
     `gumbelSoftmaxBit`, matching `\label{eq:gumbel_softmax}` and Section 4.6.
   - When `g = 0` and `τ = 1`, `autoregressiveRollout` reduces identically to step-by-step
     `SequenceTransformer.evalSigmoid` rollout (`autoregressiveRollout_zero_one_apply`).
2. **Attention $(W_Q, W_K)$ rescaling invariance (`\label{eq:qk-rescaling}`, Theorem 3 Part 1)**:
   - Rescaling `wq` by `c` and `wk` by `c⁻¹` (`c ≠ 0`) inside a decoder self-attention head
     preserves `AttentionHead.eval`, `MultiHeadAttention.eval`, `TransformerDecoderLayer.eval`,
     `SequenceTransformer.eval`, and the complete `n`-step `autoregressiveRollout` identically
     (`autoregressiveRollout_rescale_eq`).

## Main declarations

- `prefixTargetSeq`, `autoregressivePrefix`, `autoregressiveRollout`: causal autoregressive
  relaxed rollout of a `SequenceTransformer`.
- `autoregressiveRollout_mem_Ioo`, `autoregressiveRollout_ne_zero`: strict open-cube containment
  $(0, 1)^n$ and nonvanishing for $0 < n$.
- `rescaleAttentionHead`, `rescaleMultiHeadAttention`, `rescaleDecoderLayerSelfAttn`,
  `rescaleSequenceTransformerDecoderSelfAttn`: QK-rescaling operations $(c, c^{-1})$ on
  canonical `NeuralNetwork` transformer structures.
- `autoregressiveRollout_rescale_eq`: Theorem 3, Part 1.

## Source correspondence

- `iclr2027_conference.tex`:
  all declarations in this module.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_02528

open Matrix NeuralNetwork Optimization Real Set
open scoped BigOperators

/-! ### Attention QK Rescaling Invariance -/

section AttentionQKRescaling

/-- Reparameterize an attention head by scaling `wq` by `c` and `wk` by `c⁻¹` while keeping `wv`
fixed. When `wq.bias = 0` and `wk.bias = 0`, this is literally
$W_Q^{(c)} = c W_Q$, $W_K^{(c)} = c^{-1} W_K$. -/
noncomputable def rescaleAttentionHead {d_model d_k d_v : ℕ} (c : ℝ)
    (H : AttentionHead d_model d_k d_v) : AttentionHead d_model d_k d_v where
  wq := ⟨c • H.wq.weight, c • H.wq.bias⟩
  wk := ⟨c⁻¹ • H.wk.weight, c⁻¹ • H.wk.bias⟩
  wv := H.wv

/-- Definitional unfolding of `rescaleAttentionHead`. -/
lemma rescaleAttentionHead_def {d_model d_k d_v : ℕ} (c : ℝ)
    (H : AttentionHead d_model d_k d_v) :
    rescaleAttentionHead c H =
      ⟨⟨c • H.wq.weight, c • H.wq.bias⟩, ⟨c⁻¹ • H.wk.weight, c⁻¹ • H.wk.bias⟩, H.wv⟩ := by rfl

@[simp, grind =]
lemma rescaleAttentionHead_one {d_model d_k d_v : ℕ} (H : AttentionHead d_model d_k d_v) :
    rescaleAttentionHead 1 H = H := by
  ext <;> simp [rescaleAttentionHead_def]

lemma rescaleAttentionHead_mul {d_model d_k d_v : ℕ} (c₁ c₂ : ℝ)
    (H : AttentionHead d_model d_k d_v) :
    rescaleAttentionHead c₁ (rescaleAttentionHead c₂ H) = rescaleAttentionHead (c₁ * c₂) H := by
  ext <;> simp [rescaleAttentionHead_def, smul_smul, mul_comm]

lemma rescaleAttentionHead_wq_eval {d_model d_k d_v : ℕ} (c : ℝ)
    (H : AttentionHead d_model d_k d_v) (x : Fin d_model → ℝ) :
    (rescaleAttentionHead c H).wq.eval x = c • H.wq.eval x := by
  ext i
  simp only [rescaleAttentionHead_def, AffineLayer.eval_apply, mulVec, dotProduct,
    Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum, mul_add]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

lemma rescaleAttentionHead_wk_eval {d_model d_k d_v : ℕ} (c : ℝ)
    (H : AttentionHead d_model d_k d_v) (x : Fin d_model → ℝ) :
    (rescaleAttentionHead c H).wk.eval x = c⁻¹ • H.wk.eval x := by
  ext i
  simp only [rescaleAttentionHead_def, AffineLayer.eval_apply, mulVec, dotProduct,
    Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum, mul_add]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- For every `c ≠ 0`, `rescaleAttentionHead c H` produces identically the same attention output as
`H` for every mask `allowed` (including `causalMask m`) and all inputs `Xq, Xkv`. -/
theorem rescaleAttentionHead_eval_eq {d_model d_k d_v m n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (H : AttentionHead d_model d_k d_v) (allowed : Fin m → Finset (Fin n))
    (Xq : Fin m → Fin d_model → ℝ) (Xkv : Fin n → Fin d_model → ℝ) :
    (rescaleAttentionHead c H).eval allowed Xq Xkv = H.eval allowed Xq Xkv := by
  ext i a
  rw [AttentionHead.eval_apply, AttentionHead.eval_apply,
    scaledDotProductAttention_apply, scaledDotProductAttention_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hweights :
      attentionWeights allowed (fun r ↦ (rescaleAttentionHead c H).wq.eval (Xq r))
        (fun s ↦ (rescaleAttentionHead c H).wk.eval (Xkv s)) i =
      attentionWeights allowed (fun r ↦ H.wq.eval (Xq r)) (fun s ↦ H.wk.eval (Xkv s)) i := by
    ext s
    by_cases hs : s ∈ allowed i
    · rw [attentionWeights_of_mem _ _ _ _ hs, attentionWeights_of_mem _ _ _ _ hs]
      congr 1
      ext r
      rw [rescaleAttentionHead_wq_eval, rescaleAttentionHead_wk_eval,
        attentionScore_smul_left, attentionScore_smul_right, ← mul_assoc, mul_inv_cancel₀ hc,
        one_mul]
    · rw [attentionWeights_of_notMem _ _ _ _ hs, attentionWeights_of_notMem _ _ _ _ hs]
  rw [hweights]
  rfl

/-- Rescale head `headIdx` of a `MultiHeadAttention` layer by `(c, c⁻¹)`. -/
noncomputable def rescaleMultiHeadAttention {h d_model d_k d_v : ℕ} (headIdx : Fin h) (c : ℝ)
    (M : MultiHeadAttention h d_model d_k d_v) : MultiHeadAttention h d_model d_k d_v where
  heads := Function.update M.heads headIdx (rescaleAttentionHead c (M.heads headIdx))
  wo := M.wo

/-- Definitional unfolding of `rescaleMultiHeadAttention`. -/
lemma rescaleMultiHeadAttention_def {h d_model d_k d_v : ℕ} (headIdx : Fin h) (c : ℝ)
    (M : MultiHeadAttention h d_model d_k d_v) :
    rescaleMultiHeadAttention headIdx c M =
      ⟨Function.update M.heads headIdx (rescaleAttentionHead c (M.heads headIdx)), M.wo⟩ := by rfl

/-- Rescaling a single head of `MultiHeadAttention` by `(c, c⁻¹)` (`c ≠ 0`) leaves `M.eval`
identically unchanged. -/
theorem rescaleMultiHeadAttention_eval_eq {h d_model d_k d_v m n : ℕ}
    (headIdx : Fin h) {c : ℝ} (hc : c ≠ 0) (M : MultiHeadAttention h d_model d_k d_v)
    (allowed : Fin m → Finset (Fin n))
    (Xq : Fin m → Fin d_model → ℝ) (Xkv : Fin n → Fin d_model → ℝ) :
    (rescaleMultiHeadAttention headIdx c M).eval allowed Xq Xkv = M.eval allowed Xq Xkv := by
  ext i a
  rw [MultiHeadAttention.eval_apply, MultiHeadAttention.eval_apply]
  have hcat : (rescaleMultiHeadAttention headIdx c M).concatHeads allowed Xq Xkv i =
      M.concatHeads allowed Xq Xkv i := by
    ext r
    rw [MultiHeadAttention.concatHeads_apply, MultiHeadAttention.concatHeads_apply]
    simp only [rescaleMultiHeadAttention_def]
    by_cases hk : (finProdFinEquiv.symm r).1 = headIdx
    · rw [hk, Function.update_self, rescaleAttentionHead_eval_eq hc]
    · rw [Function.update_of_ne hk]
  rw [hcat]
  rfl

/-- Rescale head `headIdx` in the causal self-attention sublayer of a
`TransformerDecoderLayer`. -/
noncomputable def rescaleDecoderLayerSelfAttn {h d_model d_k d_v d_ff : ℕ} (headIdx : Fin h) (c : ℝ)
    (L : TransformerDecoderLayer h d_model d_k d_v d_ff) :
    TransformerDecoderLayer h d_model d_k d_v d_ff where
  selfAttn := rescaleMultiHeadAttention headIdx c L.selfAttn
  crossAttn := L.crossAttn
  ffn := L.ffn
  norm1 := L.norm1
  norm2 := L.norm2
  norm3 := L.norm3

/-- Definitional unfolding of `rescaleDecoderLayerSelfAttn`. -/
lemma rescaleDecoderLayerSelfAttn_def {h d_model d_k d_v d_ff : ℕ} (headIdx : Fin h) (c : ℝ)
    (L : TransformerDecoderLayer h d_model d_k d_v d_ff) :
    rescaleDecoderLayerSelfAttn headIdx c L =
      ⟨rescaleMultiHeadAttention headIdx c L.selfAttn, L.crossAttn, L.ffn,
        L.norm1, L.norm2, L.norm3⟩ := by rfl

/-- Rescaling a causal self-attention head in `TransformerDecoderLayer` by `(c, c⁻¹)` (`c ≠ 0`)
leaves `L.eval` identically unchanged. -/
theorem rescaleDecoderLayerSelfAttn_eval_eq {h d_model d_k d_v d_ff m n : ℕ}
    (headIdx : Fin h) {c : ℝ} (hc : c ≠ 0)
    (L : TransformerDecoderLayer h d_model d_k d_v d_ff)
    (act : ℝ → ℝ) (eps : ℝ) (X_enc : Fin n → Fin d_model → ℝ) (Y : Fin m → Fin d_model → ℝ) :
    (rescaleDecoderLayerSelfAttn headIdx c L).eval act eps X_enc Y = L.eval act eps X_enc Y := by
  have hself : (rescaleDecoderLayerSelfAttn headIdx c L).selfAttnSublayer eps Y =
      L.selfAttnSublayer eps Y := by
    ext i a
    rw [TransformerDecoderLayer.selfAttnSublayer_apply,
      TransformerDecoderLayer.selfAttnSublayer_apply]
    simp only [rescaleDecoderLayerSelfAttn_def]
    rw [rescaleMultiHeadAttention_eval_eq headIdx hc]
  ext i a
  rw [TransformerDecoderLayer.eval_apply, TransformerDecoderLayer.eval_apply, hself]
  rfl

/-- Rescale head `headIdx` in decoder layer `layerIdx` of a `SequenceTransformer`. -/
noncomputable def rescaleSequenceTransformerDecoderSelfAttn
    {d_in d_out d_model h d_k d_v d_ff nSrc n : ℕ}
    (layerIdx : ℕ) (headIdx : Fin h) (c : ℝ)
    (T : SequenceTransformer d_in d_out d_model h d_k d_v d_ff nSrc n) :
    SequenceTransformer d_in d_out d_model h d_k d_v d_ff nSrc n where
  inEmbed := T.inEmbed
  outEmbed := T.outEmbed
  posEncIn := T.posEncIn
  posEncOut := T.posEncOut
  encoder := T.encoder
  decoder := T.decoder.modify layerIdx (rescaleDecoderLayerSelfAttn headIdx c)
  outProj := T.outProj

/-- Definitional unfolding of `rescaleSequenceTransformerDecoderSelfAttn`. -/
lemma rescaleSequenceTransformerDecoderSelfAttn_def
    {d_in d_out d_model h d_k d_v d_ff nSrc n : ℕ} (layerIdx : ℕ) (headIdx : Fin h) (c : ℝ)
    (T : SequenceTransformer d_in d_out d_model h d_k d_v d_ff nSrc n) :
    rescaleSequenceTransformerDecoderSelfAttn layerIdx headIdx c T =
      ⟨T.inEmbed, T.outEmbed, T.posEncIn, T.posEncOut, T.encoder,
        T.decoder.modify layerIdx (rescaleDecoderLayerSelfAttn headIdx c), T.outProj⟩ := by rfl

private lemma evalStack_modify_rescale_eq {h d_model d_k d_v d_ff m n : ℕ}
    (headIdx : Fin h) {c : ℝ} (hc : c ≠ 0) :
    ∀ (layers : List (TransformerDecoderLayer h d_model d_k d_v d_ff)) (idx : ℕ)
      (act : ℝ → ℝ) (eps : ℝ) (X_enc : Fin n → Fin d_model → ℝ) (Y : Fin m → Fin d_model → ℝ),
      TransformerDecoderLayer.evalStack
        (layers.modify idx (rescaleDecoderLayerSelfAttn headIdx c)) act eps X_enc Y =
      TransformerDecoderLayer.evalStack layers act eps X_enc Y
  | [], _, _, _, _, _ => by simp [List.modify_nil]
  | L :: rest, 0, act, eps, X_enc, Y => by
    simp only [List.modify_cons, ite_true, TransformerDecoderLayer.evalStack_cons,
      rescaleDecoderLayerSelfAttn_eval_eq headIdx hc]
  | L :: rest, idx + 1, act, eps, X_enc, Y => by
    simp only [List.modify_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
      Nat.add_sub_cancel, TransformerDecoderLayer.evalStack_cons]
    exact evalStack_modify_rescale_eq headIdx hc rest idx act eps X_enc _

/-- Rescaling a decoder self-attention head in `SequenceTransformer` by `(c, c⁻¹)` (`c ≠ 0`)
leaves `T.eval` identically unchanged. -/
theorem rescaleSequenceTransformerDecoderSelfAttn_eval_eq
    {d_in d_out d_model h d_k d_v d_ff nSrc n : ℕ}
    (layerIdx : ℕ) (headIdx : Fin h) {c : ℝ} (hc : c ≠ 0)
    (T : SequenceTransformer d_in d_out d_model h d_k d_v d_ff nSrc n)
    (act : ℝ → ℝ) (eps : ℝ) (X_ctx : Fin nSrc → Fin d_in → ℝ) (Y : Fin n → Fin d_out → ℝ) :
    (rescaleSequenceTransformerDecoderSelfAttn layerIdx headIdx c T).eval act eps X_ctx Y =
      T.eval act eps X_ctx Y := by
  ext i a
  rw [SequenceTransformer.eval_apply, SequenceTransformer.eval_apply,
    SequenceTransformer.decode_def, SequenceTransformer.decode_def]
  simp only [rescaleSequenceTransformerDecoderSelfAttn_def, SequenceTransformer.encode_def,
    SequenceTransformer.embedIn_def, SequenceTransformer.embedOut_def]
  rw [evalStack_modify_rescale_eq headIdx hc]

end AttentionQKRescaling

/-! ### Causal Autoregressive Relaxed Rollout -/

section AutoregressiveRollout

/-- Padded prefix target sequence of length `n` constructed from the first `k` generated relaxed
bits `pref : Fin k → ℝ`. -/
def prefixTargetSeq (n : ℕ) {k : ℕ} (pref : Fin k → ℝ) : Fin n → Fin 1 → ℝ :=
  fun j _ ↦ if hj : j.1 < k then pref ⟨j.1, hj⟩ else 0

/-- Definitional unfolding of `prefixTargetSeq`. -/
lemma prefixTargetSeq_def (n : ℕ) {k : ℕ} (pref : Fin k → ℝ) :
    prefixTargetSeq n pref = fun j _ ↦ if hj : j.1 < k then pref ⟨j.1, hj⟩ else 0 := by rfl

/-- Step-by-step prefix recursion generating the first `k` relaxed bits of a causal
`SequenceTransformer` under binary Gumbel--softmax (`\label{eq:gumbel_softmax}`, Section 4.6). -/
noncomputable def autoregressivePrefix {d_in d_model h d_k d_v d_ff nSrc n : ℕ}
    (T : SequenceTransformer d_in 1 d_model h d_k d_v d_ff nSrc n)
    (act : ℝ → ℝ) (eps : ℝ) (X_ctx : Fin nSrc → Fin d_in → ℝ)
    (g : Fin n → ℝ) (τ : ℝ) : (k : ℕ) → k ≤ n → Fin k → ℝ
  | 0, _ => fun i ↦ Fin.elim0 i
  | k + 1, hk =>
    let prev := autoregressivePrefix T act eps X_ctx g τ k (Nat.le_of_succ_le hk)
    let logit := T.eval act eps X_ctx (prefixTargetSeq n prev) ⟨k, hk⟩ 0
    Fin.snoc prev (gumbelSoftmaxBit 0 logit 0 (g ⟨k, hk⟩) τ)

/-- Base step `k = 0` of `autoregressivePrefix`. -/
lemma autoregressivePrefix_zero {d_in d_model h d_k d_v d_ff nSrc n : ℕ}
    (T : SequenceTransformer d_in 1 d_model h d_k d_v d_ff nSrc n)
    (act : ℝ → ℝ) (eps : ℝ) (X_ctx : Fin nSrc → Fin d_in → ℝ)
    (g : Fin n → ℝ) (τ : ℝ) :
    autoregressivePrefix T act eps X_ctx g τ 0 (Nat.zero_le n) = fun i ↦ Fin.elim0 i :=
  autoregressivePrefix.eq_1 T act eps X_ctx g τ (Nat.zero_le n)

/-- Step recurrence for `autoregressivePrefix`. -/
lemma autoregressivePrefix_succ {d_in d_model h d_k d_v d_ff nSrc n k : ℕ}
    (T : SequenceTransformer d_in 1 d_model h d_k d_v d_ff nSrc n)
    (act : ℝ → ℝ) (eps : ℝ) (X_ctx : Fin nSrc → Fin d_in → ℝ)
    (g : Fin n → ℝ) (τ : ℝ) (hk : k + 1 ≤ n) :
    autoregressivePrefix T act eps X_ctx g τ (k + 1) hk =
      let prev := autoregressivePrefix T act eps X_ctx g τ k (Nat.le_of_succ_le hk)
      let logit := T.eval act eps X_ctx (prefixTargetSeq n prev) ⟨k, hk⟩ 0
      Fin.snoc prev (gumbelSoftmaxBit 0 logit 0 (g ⟨k, hk⟩) τ) :=
  autoregressivePrefix.eq_2 T act eps X_ctx g τ k hk

/-- Full `n`-step autoregressive relaxed rollout $\tilde{x}_\theta \in (0, 1)^n$ of a causal
`SequenceTransformer` (`\label{eq:gumbel_softmax}`, Section 4.6). -/
noncomputable def autoregressiveRollout {d_in d_model h d_k d_v d_ff nSrc n : ℕ}
    (T : SequenceTransformer d_in 1 d_model h d_k d_v d_ff nSrc n)
    (act : ℝ → ℝ) (eps : ℝ) (X_ctx : Fin nSrc → Fin d_in → ℝ)
    (g : Fin n → ℝ) (τ : ℝ) : Fin n → ℝ :=
  autoregressivePrefix T act eps X_ctx g τ n le_rfl

/-- Definitional unfolding of `autoregressiveRollout`. -/
lemma autoregressiveRollout_def {d_in d_model h d_k d_v d_ff nSrc n : ℕ}
    (T : SequenceTransformer d_in 1 d_model h d_k d_v d_ff nSrc n)
    (act : ℝ → ℝ) (eps : ℝ) (X_ctx : Fin nSrc → Fin d_in → ℝ)
    (g : Fin n → ℝ) (τ : ℝ) :
    autoregressiveRollout T act eps X_ctx g τ =
      autoregressivePrefix T act eps X_ctx g τ n le_rfl := by rfl

private lemma autoregressivePrefix_eq_of_lt {d_in d_model h d_k d_v d_ff nSrc n : ℕ}
    (T : SequenceTransformer d_in 1 d_model h d_k d_v d_ff nSrc n)
    (act : ℝ → ℝ) (eps : ℝ) (X_ctx : Fin nSrc → Fin d_in → ℝ)
    (g : Fin n → ℝ) (τ : ℝ) {k m : ℕ} (hkm : k < m) (hm : m ≤ n) :
    autoregressivePrefix T act eps X_ctx g τ m hm ⟨k, hkm⟩ =
      autoregressivePrefix T act eps X_ctx g τ (k + 1) (Nat.lt_of_lt_of_le hkm hm)
        ⟨k, Nat.lt_succ_self k⟩ := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkm with hlt | rfl
    · rw [autoregressivePrefix_succ]
      have hcast : (⟨k, Nat.lt_succ_of_lt hlt⟩ : Fin (m + 1)) = Fin.castSucc ⟨k, hlt⟩ := rfl
      rw [hcast, Fin.snoc_castSucc]
      exact ih hlt (Nat.le_of_succ_le hm)
    · rfl

/-- Coordinatewise `evalSigmoid` formula at `g = 0` and `τ = 1`: at step `i : Fin n`,
`autoregressiveRollout T act eps X_ctx 0 1 i` evaluates `T.evalSigmoid` on the prefix `i`
generated so far. -/
theorem autoregressiveRollout_zero_one_apply {d_in d_model h d_k d_v d_ff nSrc n : ℕ}
    (T : SequenceTransformer d_in 1 d_model h d_k d_v d_ff nSrc n)
    (act : ℝ → ℝ) (eps : ℝ) (X_ctx : Fin nSrc → Fin d_in → ℝ) (i : Fin n) :
    autoregressiveRollout T act eps X_ctx 0 1 i =
      T.evalSigmoid act eps X_ctx
        (prefixTargetSeq n (autoregressivePrefix T act eps X_ctx 0 1 i.1 i.2.le)) i 0 := by
  have hi : i = ⟨i.1, i.2⟩ := rfl
  rw [autoregressiveRollout_def, hi,
    autoregressivePrefix_eq_of_lt T act eps X_ctx 0 1 i.2 le_rfl,
    autoregressivePrefix_succ]
  have hlast : (⟨i.1, Nat.lt_succ_self i.1⟩ : Fin (i.1 + 1)) = Fin.last i.1 := rfl
  rw [hlast, Fin.snoc_last, gumbelSoftmaxBit_eq_sigmoid, SequenceTransformer.evalSigmoid_apply]
  simp only [Pi.zero_apply, sub_zero, add_zero, div_one]

private lemma autoregressivePrefix_mem_Ioo {d_in d_model h d_k d_v d_ff nSrc n : ℕ}
    (T : SequenceTransformer d_in 1 d_model h d_k d_v d_ff nSrc n)
    (act : ℝ → ℝ) (eps : ℝ) (X_ctx : Fin nSrc → Fin d_in → ℝ)
    (g : Fin n → ℝ) (τ : ℝ) :
    ∀ (k : ℕ) (hk : k ≤ n) (i : Fin k),
      autoregressivePrefix T act eps X_ctx g τ k hk i ∈ Ioo 0 1
  | 0, _, i => Fin.elim0 i
  | k + 1, hk, i => by
    simp only [autoregressivePrefix_succ]
    refine Fin.lastCases ?_ ?_ i
    · simpa using gumbelSoftmaxBit_mem_Ioo 0 _ 0 (g ⟨k, hk⟩) τ
    · intro j
      simpa using autoregressivePrefix_mem_Ioo T act eps X_ctx g τ k (Nat.le_of_succ_le hk) j

/-- Every coordinate of `autoregressiveRollout` lies strictly in `(0, 1)`. -/
theorem autoregressiveRollout_mem_Ioo {d_in d_model h d_k d_v d_ff nSrc n : ℕ}
    (T : SequenceTransformer d_in 1 d_model h d_k d_v d_ff nSrc n)
    (act : ℝ → ℝ) (eps : ℝ) (X_ctx : Fin nSrc → Fin d_in → ℝ)
    (g : Fin n → ℝ) (τ : ℝ) (i : Fin n) :
    autoregressiveRollout T act eps X_ctx g τ i ∈ Ioo 0 1 :=
  autoregressivePrefix_mem_Ioo T act eps X_ctx g τ n le_rfl i

/-- For `0 < n`, `autoregressiveRollout` is always nonzero (`r = x̃ᵀ x̃ > 0`, Eq. 1050). -/
theorem autoregressiveRollout_ne_zero {d_in d_model h d_k d_v d_ff nSrc n : ℕ} (hn : 0 < n)
    (T : SequenceTransformer d_in 1 d_model h d_k d_v d_ff nSrc n)
    (act : ℝ → ℝ) (eps : ℝ) (X_ctx : Fin nSrc → Fin d_in → ℝ)
    (g : Fin n → ℝ) (τ : ℝ) :
    autoregressiveRollout T act eps X_ctx g τ ≠ 0 := by
  intro hzero
  have hpos := (autoregressiveRollout_mem_Ioo T act eps X_ctx g τ ⟨0, hn⟩).1
  rw [hzero] at hpos
  exact lt_irrefl 0 hpos

private lemma autoregressivePrefix_rescale_eq {d_in d_model h d_k d_v d_ff nSrc n : ℕ}
    (layerIdx : ℕ) (headIdx : Fin h) {c : ℝ} (hc : c ≠ 0)
    (T : SequenceTransformer d_in 1 d_model h d_k d_v d_ff nSrc n)
    (act : ℝ → ℝ) (eps : ℝ) (X_ctx : Fin nSrc → Fin d_in → ℝ)
    (g : Fin n → ℝ) (τ : ℝ) :
    ∀ (k : ℕ) (hk : k ≤ n),
      autoregressivePrefix (rescaleSequenceTransformerDecoderSelfAttn layerIdx headIdx c T)
        act eps X_ctx g τ k hk =
      autoregressivePrefix T act eps X_ctx g τ k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [autoregressivePrefix_succ,
      autoregressivePrefix_rescale_eq layerIdx headIdx hc T act eps X_ctx g τ k
        (Nat.le_of_succ_le hk),
      rescaleSequenceTransformerDecoderSelfAttn_eval_eq layerIdx headIdx hc]

/-- **Theorem 3, Part 1**:
For every `c ≠ 0` (in particular `c > 0`), rescaling a causal self-attention head by
`(c, c⁻¹)` produces identically the same `n`-step autoregressive relaxed rollout for every input
context `X_ctx`, Gumbel noise `g`, and temperature `τ`. -/
theorem autoregressiveRollout_rescale_eq {d_in d_model h d_k d_v d_ff nSrc n : ℕ}
    (layerIdx : ℕ) (headIdx : Fin h) {c : ℝ} (hc : c ≠ 0)
    (T : SequenceTransformer d_in 1 d_model h d_k d_v d_ff nSrc n)
    (act : ℝ → ℝ) (eps : ℝ) (X_ctx : Fin nSrc → Fin d_in → ℝ)
    (g : Fin n → ℝ) (τ : ℝ) :
    autoregressiveRollout (rescaleSequenceTransformerDecoderSelfAttn layerIdx headIdx c T)
      act eps X_ctx g τ =
    autoregressiveRollout T act eps X_ctx g τ :=
  autoregressivePrefix_rescale_eq layerIdx headIdx hc T act eps X_ctx g τ n le_rfl

end AutoregressiveRollout

end Papers.arxiv_2610_02528
