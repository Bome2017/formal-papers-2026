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

public import Papers.arxiv_2610_02528.TransformerParamPacking

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Universal Parameter-Space Smoothness of Causal `SequenceTransformer` Rollout

This module proves joint `ContDiff ℝ r` smoothness of the `n`-step causal
`autoregressiveRollout` with respect to the flattened Euclidean transformer parameter vector
`(W_Q, W_K, θ_rest)` (`seqTransformerParamRollout`) for arbitrary `SequenceTransformer`
architectures, under standard Lean axioms:

1. **Compositional `ContDiff` Layer Lemmas**:
   - Proves joint parameter-and-activation `ContDiff ℝ r` regularity for parameterized
     `AffineLayer`, `LayerNormAffine` (`0 < eps`), `AttentionHead`, `MultiHeadAttention`,
     `TransformerEncoderLayer.evalStack`, and `TransformerDecoderLayer.evalStack`.
2. **Joint Smoothness (`contDiff_seqTransformerParamRollout`)**:
   - Proves `ContDiff ℝ r` of `seqTransformerParamRollout L_enc L_dec layerIdx headIdx act eps`
     whenever `ContDiff ℝ r act` and `0 < eps`.

## Main declarations

- `seqTransformerParamRollout`, `seqTransformerParamRollout_def`: Euclidean rollout map
  induced by `seqTransformerOfQKRest`.
- `contDiff_seqTransformerParamRollout`: universal joint `ContDiff ℝ r` parameter smoothness of
  `autoregressiveRollout`.

## Source correspondence

- `iclr2027_conference.tex`:
  universal smoothness of the relaxed transformer rollout for `UniversalTheorem3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_02528

open NeuralNetwork Real

section Smoothness

private def SmoothAffine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : WithTop ℕ∞) {m k : ℕ} (L : E → AffineLayer m k) : Prop :=
  (∀ i j, ContDiff ℝ r fun z ↦ (L z).weight i j) ∧ (∀ i, ContDiff ℝ r fun z ↦ (L z).bias i)

private def SmoothLayerNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : WithTop ℕ∞) {d : ℕ} (N : E → LayerNormAffine d) : Prop :=
  (∀ i, ContDiff ℝ r fun z ↦ (N z).gain i) ∧ (∀ i, ContDiff ℝ r fun z ↦ (N z).bias i)

private def SmoothAttnHead {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : WithTop ℕ∞) {d_model d_k d_v : ℕ} (H : E → AttentionHead d_model d_k d_v) : Prop :=
  SmoothAffine r (fun z ↦ (H z).wq) ∧ SmoothAffine r (fun z ↦ (H z).wk) ∧
    SmoothAffine r (fun z ↦ (H z).wv)

private def SmoothMHA {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : WithTop ℕ∞) {h d_model d_k d_v : ℕ} (M : E → MultiHeadAttention h d_model d_k d_v) :
    Prop :=
  (∀ k, SmoothAttnHead r (fun z ↦ (M z).heads k)) ∧ SmoothAffine r (fun z ↦ (M z).wo)

private lemma contDiff_affine_eval_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : WithTop ℕ∞} {m k : ℕ} {L : E → AffineLayer m k} {x : E → Fin m → ℝ}
    (hL : SmoothAffine r L) (hx : ContDiff ℝ r x) :
    ContDiff ℝ r fun z ↦ (L z).eval (x z) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  change ContDiff ℝ r fun z ↦ (∑ j : Fin m, (L z).weight i j * x z j) + (L z).bias i
  refine (ContDiff.sum fun j _ ↦ ?_).add (hL.2 i)
  exact (hL.1 i j).mul ((contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) j).comp hx)

private lemma contDiff_layerNorm_eval_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : WithTop ℕ∞} {d : ℕ} {eps : ℝ} (heps : 0 < eps)
    {N : E → LayerNormAffine d} {x : E → Fin d → ℝ}
    (hN : SmoothLayerNorm r N) (hx : ContDiff ℝ r x) :
    ContDiff ℝ r fun z ↦ (N z).eval eps (x z) := by
  have hmean : ContDiff ℝ r fun z ↦ coordMean (x z) := by
    change ContDiff ℝ r fun z ↦ (∑ i : Fin d, x z i) / d
    exact (ContDiff.sum fun i _ ↦ (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).comp hx).div_const _
  have hvar : ContDiff ℝ r fun z ↦ coordVar (x z) := by
    change ContDiff ℝ r fun z ↦ (∑ i : Fin d, (x z i - coordMean (x z)) ^ 2) / d
    refine (ContDiff.sum fun i _ ↦ ?_).div_const _
    exact (((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).comp hx).sub hmean).pow 2
  refine contDiff_pi.mpr fun i ↦ ?_
  change ContDiff ℝ r fun z ↦
    (N z).gain i * ((x z i - coordMean (x z)) / Real.sqrt (coordVar (x z) + eps)) + (N z).bias i
  have hsqrt : ContDiff ℝ r fun z ↦ Real.sqrt (coordVar (x z) + eps) :=
    (hvar.add contDiff_const).sqrt fun z ↦ (coordVar_add_pos (x z) heps).ne'
  have hfrac : ContDiff ℝ r fun z ↦
      (x z i - coordMean (x z)) / Real.sqrt (coordVar (x z) + eps) :=
    (((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).comp hx).sub hmean).div hsqrt fun z ↦
      (Real.sqrt_pos.mpr (coordVar_add_pos (x z) heps)).ne'
  exact ((hN.1 i).mul hfrac).add (hN.2 i)

private lemma contDiff_attnHead_eval_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : WithTop ℕ∞} {d_model d_k d_v m n : ℕ}
    {H : E → AttentionHead d_model d_k d_v} (hH : SmoothAttnHead r H)
    (allowed : Fin m → Finset (Fin n))
    {Xq : E → Fin m → Fin d_model → ℝ} {Xkv : E → Fin n → Fin d_model → ℝ}
    (hXq : ContDiff ℝ r Xq) (hXkv : ContDiff ℝ r Xkv) :
    ContDiff ℝ r fun z ↦ (H z).eval allowed (Xq z) (Xkv z) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  by_cases hi : (allowed i).Nonempty
  · have hQ : ContDiff ℝ r fun z ↦ (H z).wq.eval (Xq z i) :=
      contDiff_affine_eval_param hH.1
        ((contDiff_apply ℝ (fun _ : Fin m ↦ Fin d_model → ℝ) i).comp hXq)
    have hK : ∀ j : Fin n, ContDiff ℝ r fun z ↦ (H z).wk.eval (Xkv z j) := fun j ↦
      contDiff_affine_eval_param hH.2.1
        ((contDiff_apply ℝ (fun _ : Fin n ↦ Fin d_model → ℝ) j).comp hXkv)
    have hV : ∀ j : Fin n, ContDiff ℝ r fun z ↦ (H z).wv.eval (Xkv z j) := fun j ↦
      contDiff_affine_eval_param hH.2.2
        ((contDiff_apply ℝ (fun _ : Fin n ↦ Fin d_model → ℝ) j).comp hXkv)
    have hscore : ∀ j : Fin n, ContDiff ℝ r fun z ↦
        attentionScore d_k ((H z).wq.eval (Xq z i)) ((H z).wk.eval (Xkv z j)) := fun j ↦ by
      change ContDiff ℝ r fun z ↦
        (∑ k : Fin d_k, (H z).wq.eval (Xq z i) k * (H z).wk.eval (Xkv z j) k) / Real.sqrt d_k
      refine (ContDiff.sum fun k _ ↦ ?_).div_const _
      exact ((contDiff_apply ℝ (fun _ : Fin d_k ↦ ℝ) k).comp hQ).mul
        ((contDiff_apply ℝ (fun _ : Fin d_k ↦ ℝ) k).comp (hK j))
    have hw : ∀ j ∈ allowed i, ContDiff ℝ r fun z ↦
        attentionWeights allowed (fun r ↦ (H z).wq.eval (Xq z r))
          (fun s ↦ (H z).wk.eval (Xkv z s)) i j := by
      intro j hj
      have heq :
          (fun z ↦ attentionWeights allowed (fun r ↦ (H z).wq.eval (Xq z r))
            (fun s ↦ (H z).wk.eval (Xkv z s)) i j) =
          fun z ↦
            Real.exp (attentionScore d_k ((H z).wq.eval (Xq z i)) ((H z).wk.eval (Xkv z j))) /
            ∑ k ∈ allowed i,
              Real.exp (attentionScore d_k ((H z).wq.eval (Xq z i))
                ((H z).wk.eval (Xkv z k))) := by
        ext z
        rw [attentionWeights_of_mem _ _ _ _ hj, Finset.softmax_apply]
      rw [heq]
      refine ContDiff.div (Real.contDiff_exp.comp (hscore j))
        (ContDiff.sum fun k _ ↦ Real.contDiff_exp.comp (hscore k)) fun z ↦ ?_
      exact (Finset.sum_pos (fun k _ ↦ Real.exp_pos _) hi).ne'
    refine contDiff_pi.mpr fun a ↦ ?_
    change ContDiff ℝ r fun z ↦ ∑ j ∈ allowed i,
      attentionWeights allowed (fun r ↦ (H z).wq.eval (Xq z r))
        (fun s ↦ (H z).wk.eval (Xkv z s)) i j * (H z).wv.eval (Xkv z j) a
    refine ContDiff.sum fun j hj ↦ (hw j hj).mul ?_
    exact (contDiff_apply ℝ (fun _ : Fin d_v ↦ ℝ) a).comp (hV j)
  · rw [Finset.not_nonempty_iff_eq_empty] at hi
    have hzero : (fun z ↦ (H z).eval allowed (Xq z) (Xkv z) i) = fun _ _ ↦ (0 : ℝ) := by
      ext z a
      rw [AttentionHead.eval_apply, scaledDotProductAttention_apply, hi, Finset.sum_empty]
    rw [hzero]
    exact contDiff_const

private lemma contDiff_mha_eval_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : WithTop ℕ∞} {h d_model d_k d_v m n : ℕ}
    {M : E → MultiHeadAttention h d_model d_k d_v} (hM : SmoothMHA r M)
    (allowed : Fin m → Finset (Fin n))
    {Xq : E → Fin m → Fin d_model → ℝ} {Xkv : E → Fin n → Fin d_model → ℝ}
    (hXq : ContDiff ℝ r Xq) (hXkv : ContDiff ℝ r Xkv) :
    ContDiff ℝ r fun z ↦ (M z).eval allowed (Xq z) (Xkv z) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  change ContDiff ℝ r fun z ↦ (M z).wo.eval ((M z).concatHeads allowed (Xq z) (Xkv z) i)
  refine contDiff_affine_eval_param hM.2 ?_
  refine contDiff_pi.mpr fun s ↦ ?_
  change ContDiff ℝ r fun z ↦
    ((M z).heads (finProdFinEquiv.symm s).1).eval allowed (Xq z) (Xkv z) i
      (finProdFinEquiv.symm s).2
  have hh := contDiff_attnHead_eval_param (hM.1 (finProdFinEquiv.symm s).1) allowed hXq hXkv
  exact (contDiff_apply ℝ (fun _ : Fin d_v ↦ ℝ) _).comp
    ((contDiff_apply ℝ (fun _ : Fin m ↦ Fin d_v → ℝ) i).comp hh)

private lemma contDiff_encStack_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : WithTop ℕ∞} {h d_model d_k d_v d_ff m : ℕ} {act : ℝ → ℝ} (ha : ContDiff ℝ r act)
    {eps : ℝ} (heps : 0 < eps) {α : Type}
    (layer : α → E → TransformerEncoderLayer h d_model d_k d_v d_ff)
    (hlayer : ∀ a,
      SmoothMHA r (fun z ↦ (layer a z).selfAttn) ∧
      SmoothAffine r (fun z ↦ (layer a z).ffn.fc1) ∧
      SmoothAffine r (fun z ↦ (layer a z).ffn.fc2) ∧
      SmoothLayerNorm r (fun z ↦ (layer a z).norm1) ∧
      SmoothLayerNorm r (fun z ↦ (layer a z).norm2)) :
    ∀ (xs : List α) {X : E → Fin m → Fin d_model → ℝ},
      ContDiff ℝ r X →
      ContDiff ℝ r fun z ↦
        TransformerEncoderLayer.evalStack (xs.map fun a ↦ layer a z) act eps (X z)
  | [], _, hX => by simpa using hX
  | a :: xs, X, hX => by
    simp only [List.map_cons, TransformerEncoderLayer.evalStack_cons]
    refine contDiff_encStack_param ha heps layer hlayer xs ?_
    rcases hlayer a with ⟨hM, hfc1, hfc2, hn1, hn2⟩
    have hself := contDiff_mha_eval_param hM (fullMask m m) hX hX
    have hattn : ContDiff ℝ r fun z ↦ (layer a z).attnSublayer eps (X z) := by
      refine contDiff_pi.mpr fun i ↦ ?_
      change ContDiff ℝ r fun z ↦
        (layer a z).norm1.eval eps (X z i + (layer a z).selfAttn.eval (fullMask m m) (X z) (X z) i)
      refine contDiff_layerNorm_eval_param heps hn1 ?_
      exact ((contDiff_apply ℝ (fun _ : Fin m ↦ Fin d_model → ℝ) i).comp hX).add
        ((contDiff_apply ℝ (fun _ : Fin m ↦ Fin d_model → ℝ) i).comp hself)
    refine contDiff_pi.mpr fun i ↦ ?_
    change ContDiff ℝ r fun z ↦ (layer a z).norm2.eval eps
      ((layer a z).attnSublayer eps (X z) i +
        (layer a z).ffn.eval act ((layer a z).attnSublayer eps (X z) i))
    refine contDiff_layerNorm_eval_param heps hn2 ?_
    have hi := (contDiff_apply ℝ (fun _ : Fin m ↦ Fin d_model → ℝ) i).comp hattn
    have hff1 := contDiff_affine_eval_param hfc1 hi
    have hact1 : ContDiff ℝ r fun z ↦
        multidimAct act ((layer a z).ffn.fc1.eval ((layer a z).attnSublayer eps (X z) i)) :=
      contDiff_pi.mpr fun k ↦ ha.comp ((contDiff_apply ℝ (fun _ : Fin d_ff ↦ ℝ) k).comp hff1)
    exact hi.add (contDiff_affine_eval_param hfc2 hact1)

private lemma contDiff_decStack_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : WithTop ℕ∞} {h d_model d_k d_v d_ff m n : ℕ} {act : ℝ → ℝ} (ha : ContDiff ℝ r act)
    {eps : ℝ} (heps : 0 < eps) {α : Type}
    (layer : α → E → TransformerDecoderLayer h d_model d_k d_v d_ff)
    (hlayer : ∀ a,
      SmoothMHA r (fun z ↦ (layer a z).selfAttn) ∧
      SmoothMHA r (fun z ↦ (layer a z).crossAttn) ∧
      SmoothAffine r (fun z ↦ (layer a z).ffn.fc1) ∧
      SmoothAffine r (fun z ↦ (layer a z).ffn.fc2) ∧
      SmoothLayerNorm r (fun z ↦ (layer a z).norm1) ∧
      SmoothLayerNorm r (fun z ↦ (layer a z).norm2) ∧
      SmoothLayerNorm r (fun z ↦ (layer a z).norm3))
    {X_enc : E → Fin n → Fin d_model → ℝ} (hXenc : ContDiff ℝ r X_enc) :
    ∀ (xs : List α) {Y : E → Fin m → Fin d_model → ℝ},
      ContDiff ℝ r Y →
      ContDiff ℝ r fun z ↦
        TransformerDecoderLayer.evalStack (xs.map fun a ↦ layer a z) act eps (X_enc z) (Y z)
  | [], _, hY => by simpa using hY
  | a :: xs, Y, hY => by
    simp only [List.map_cons, TransformerDecoderLayer.evalStack_cons]
    refine contDiff_decStack_param ha heps layer hlayer hXenc xs ?_
    rcases hlayer a with ⟨hs, hc, hfc1, hfc2, hn1, hn2, hn3⟩
    have hselfM := contDiff_mha_eval_param hs (causalMask m) hY hY
    have h1 : ContDiff ℝ r fun z ↦ (layer a z).selfAttnSublayer eps (Y z) := by
      refine contDiff_pi.mpr fun i ↦ ?_
      change ContDiff ℝ r fun z ↦
        (layer a z).norm1.eval eps (Y z i + (layer a z).selfAttn.eval (causalMask m) (Y z) (Y z) i)
      exact contDiff_layerNorm_eval_param heps hn1
        (((contDiff_apply ℝ (fun _ : Fin m ↦ Fin d_model → ℝ) i).comp hY).add
          ((contDiff_apply ℝ (fun _ : Fin m ↦ Fin d_model → ℝ) i).comp hselfM))
    have hcrossM := contDiff_mha_eval_param hc (fullMask m n) h1 hXenc
    have h2 : ContDiff ℝ r fun z ↦
        (layer a z).crossAttnSublayer eps (X_enc z) ((layer a z).selfAttnSublayer eps (Y z)) := by
      refine contDiff_pi.mpr fun i ↦ ?_
      change ContDiff ℝ r fun z ↦
        (layer a z).norm2.eval eps
          ((layer a z).selfAttnSublayer eps (Y z) i +
            (layer a z).crossAttn.eval (fullMask m n)
              ((layer a z).selfAttnSublayer eps (Y z)) (X_enc z) i)
      exact contDiff_layerNorm_eval_param heps hn2
        (((contDiff_apply ℝ (fun _ : Fin m ↦ Fin d_model → ℝ) i).comp h1).add
          ((contDiff_apply ℝ (fun _ : Fin m ↦ Fin d_model → ℝ) i).comp hcrossM))
    refine contDiff_pi.mpr fun i ↦ ?_
    change ContDiff ℝ r fun z ↦ (layer a z).norm3.eval eps
      ((layer a z).crossAttnSublayer eps (X_enc z) ((layer a z).selfAttnSublayer eps (Y z)) i +
        (layer a z).ffn.eval act
          ((layer a z).crossAttnSublayer eps (X_enc z)
            ((layer a z).selfAttnSublayer eps (Y z)) i))
    refine contDiff_layerNorm_eval_param heps hn3 ?_
    have hi := (contDiff_apply ℝ (fun _ : Fin m ↦ Fin d_model → ℝ) i).comp h2
    have hff1 := contDiff_affine_eval_param hfc1 hi
    have hact1 : ContDiff ℝ r fun z ↦ multidimAct act
        ((layer a z).ffn.fc1.eval
          ((layer a z).crossAttnSublayer eps (X_enc z)
            ((layer a z).selfAttnSublayer eps (Y z)) i)) :=
      contDiff_pi.mpr fun k ↦ ha.comp ((contDiff_apply ℝ (fun _ : Fin d_ff ↦ ℝ) k).comp hff1)
    exact hi.add (contDiff_affine_eval_param hfc2 hact1)

private lemma contDiff_ofLp_coord {P : ℕ} (idx : Fin P) {r : WithTop ℕ∞} :
    ContDiff ℝ r fun z : EuclideanSpace ℝ (Fin P) ↦ z.ofLp idx :=
  (contDiff_apply ℝ (fun _ : Fin P ↦ ℝ) idx).comp
    (WithLp.linearEquiv 2 ℝ (Fin P → ℝ)).toContinuousLinearEquiv.contDiff

private lemma smoothAffine_of_coord {P m k n : ℕ}
    {L : EuclideanSpace ℝ (Fin P) → AffineLayer m k} (hL : IsAffineCoord L)
    {r : WithTop ℕ∞} :
    SmoothAffine r (fun p : EuclideanSpace ℝ (Fin P) × (Fin n → Fin 1 → ℝ) ↦ L p.1) := by
  rw [isAffineCoord_def] at hL
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rcases hL.1 i j with ⟨idx, hidx⟩
    have heq : (fun p : EuclideanSpace ℝ (Fin P) × (Fin n → Fin 1 → ℝ) ↦ (L p.1).weight i j) =
        fun p ↦ p.1.ofLp idx := funext fun p ↦ hidx p.1
    rw [heq]
    exact (contDiff_ofLp_coord idx).comp contDiff_fst
  · rcases hL.2 i with ⟨idx, hidx⟩
    have heq : (fun p : EuclideanSpace ℝ (Fin P) × (Fin n → Fin 1 → ℝ) ↦ (L p.1).bias i) =
        fun p ↦ p.1.ofLp idx := funext fun p ↦ hidx p.1
    rw [heq]
    exact (contDiff_ofLp_coord idx).comp contDiff_fst

private lemma smoothLayerNorm_of_coord {P d n : ℕ}
    {N : EuclideanSpace ℝ (Fin P) → LayerNormAffine d} (hN : IsLayerNormCoord N)
    {r : WithTop ℕ∞} :
    SmoothLayerNorm r (fun p : EuclideanSpace ℝ (Fin P) × (Fin n → Fin 1 → ℝ) ↦ N p.1) := by
  rw [isLayerNormCoord_def] at hN
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rcases hN.1 i with ⟨idx, hidx⟩
    have heq : (fun p : EuclideanSpace ℝ (Fin P) × (Fin n → Fin 1 → ℝ) ↦ (N p.1).gain i) =
        fun p ↦ p.1.ofLp idx := funext fun p ↦ hidx p.1
    rw [heq]
    exact (contDiff_ofLp_coord idx).comp contDiff_fst
  · rcases hN.2 i with ⟨idx, hidx⟩
    have heq : (fun p : EuclideanSpace ℝ (Fin P) × (Fin n → Fin 1 → ℝ) ↦ (N p.1).bias i) =
        fun p ↦ p.1.ofLp idx := funext fun p ↦ hidx p.1
    rw [heq]
    exact (contDiff_ofLp_coord idx).comp contDiff_fst

private lemma smoothAffine_of_coord' {P m k d_out n : ℕ}
    {L : EuclideanSpace ℝ (Fin P) → AffineLayer m k} (hL : IsAffineCoord L)
    {r : WithTop ℕ∞} :
    SmoothAffine r (fun p : EuclideanSpace ℝ (Fin P) × (Fin n → Fin d_out → ℝ) ↦ L p.1) := by
  rw [isAffineCoord_def] at hL
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rcases hL.1 i j with ⟨idx, hidx⟩
    have heq : (fun p : EuclideanSpace ℝ (Fin P) × (Fin n → Fin d_out → ℝ) ↦ (L p.1).weight i j) =
        fun p ↦ p.1.ofLp idx := funext fun p ↦ hidx p.1
    rw [heq]
    exact (contDiff_ofLp_coord idx).comp contDiff_fst
  · rcases hL.2 i with ⟨idx, hidx⟩
    have heq : (fun p : EuclideanSpace ℝ (Fin P) × (Fin n → Fin d_out → ℝ) ↦ (L p.1).bias i) =
        fun p ↦ p.1.ofLp idx := funext fun p ↦ hidx p.1
    rw [heq]
    exact (contDiff_ofLp_coord idx).comp contDiff_fst

private lemma smoothLayerNorm_of_coord' {P d d_out n : ℕ}
    {N : EuclideanSpace ℝ (Fin P) → LayerNormAffine d} (hN : IsLayerNormCoord N)
    {r : WithTop ℕ∞} :
    SmoothLayerNorm r (fun p : EuclideanSpace ℝ (Fin P) × (Fin n → Fin d_out → ℝ) ↦ N p.1) := by
  rw [isLayerNormCoord_def] at hN
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rcases hN.1 i with ⟨idx, hidx⟩
    have heq : (fun p : EuclideanSpace ℝ (Fin P) × (Fin n → Fin d_out → ℝ) ↦ (N p.1).gain i) =
        fun p ↦ p.1.ofLp idx := funext fun p ↦ hidx p.1
    rw [heq]
    exact (contDiff_ofLp_coord idx).comp contDiff_fst
  · rcases hN.2 i with ⟨idx, hidx⟩
    have heq : (fun p : EuclideanSpace ℝ (Fin P) × (Fin n → Fin d_out → ℝ) ↦ (N p.1).bias i) =
        fun p ↦ p.1.ofLp idx := funext fun p ↦ hidx p.1
    rw [heq]
    exact (contDiff_ofLp_coord idx).comp contDiff_fst

private lemma contDiff_seqTransformerOfQKRest_eval
    {d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec : ℕ}
    (layerIdx : Fin L_dec) (headIdx : Fin h)
    {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act) {eps : ℝ} (heps : 0 < eps)
    (X_ctx : Fin nSrc → Fin d_in → ℝ) :
    ContDiff ℝ r fun p :
        EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k + qkAffineDim d_model d_k) +
          seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx)) ×
          (Fin n → Fin d_out → ℝ) ↦
      (seqTransformerOfQKRest L_enc L_dec layerIdx headIdx p.1).eval act eps X_ctx p.2 := by
  let P := (qkAffineDim d_model d_k + qkAffineDim d_model d_k) +
    seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx
  let E := EuclideanSpace ℝ (Fin P) × (Fin n → Fin d_out → ℝ)
  rcases seqTransformerOfQKRest_top_coord (d_in := d_in) (d_out := d_out) (d_model := d_model)
      (h := h) (d_k := d_k) (d_v := d_v) (d_ff := d_ff) (nSrc := nSrc) (n := n)
      (L_enc := L_enc) (L_dec := L_dec) layerIdx headIdx with
    ⟨hinC, houtEC, houtPC, hposInC, hposOutC⟩
  have hposIn : ContDiff ℝ r fun p : E ↦
      (seqTransformerOfQKRest L_enc L_dec layerIdx headIdx p.1).posEncIn := by
    refine contDiff_pi.mpr fun pos ↦ contDiff_pi.mpr fun a ↦ ?_
    rcases hposInC pos a with ⟨idx, hidx⟩
    have heq : (fun p : E ↦
        (seqTransformerOfQKRest L_enc L_dec layerIdx headIdx p.1).posEncIn pos a) =
        fun p ↦ p.1.ofLp idx := funext fun p ↦ hidx p.1
    rw [heq]
    exact (contDiff_ofLp_coord idx).comp contDiff_fst
  have hposOut : ContDiff ℝ r fun p : E ↦
      (seqTransformerOfQKRest L_enc L_dec layerIdx headIdx p.1).posEncOut := by
    refine contDiff_pi.mpr fun pos ↦ contDiff_pi.mpr fun a ↦ ?_
    rcases hposOutC pos a with ⟨idx, hidx⟩
    have heq : (fun p : E ↦
        (seqTransformerOfQKRest L_enc L_dec layerIdx headIdx p.1).posEncOut pos a) =
        fun p ↦ p.1.ofLp idx := funext fun p ↦ hidx p.1
    rw [heq]
    exact (contDiff_ofLp_coord idx).comp contDiff_fst
  have hembIn : ContDiff ℝ r fun p : E ↦
      (seqTransformerOfQKRest L_enc L_dec layerIdx headIdx p.1).embedIn X_ctx :=
    contDiff_pi.mpr fun pos ↦
      (contDiff_affine_eval_param (smoothAffine_of_coord' hinC) contDiff_const).add
        ((contDiff_apply ℝ (fun _ : Fin nSrc ↦ Fin d_model → ℝ) pos).comp hposIn)
  have hembOut : ContDiff ℝ r fun p : E ↦
      (seqTransformerOfQKRest L_enc L_dec layerIdx headIdx p.1).embedOut p.2 :=
    contDiff_pi.mpr fun pos ↦
      (contDiff_affine_eval_param (smoothAffine_of_coord' houtEC)
        ((contDiff_apply ℝ (fun _ : Fin n ↦ Fin d_out → ℝ) pos).comp contDiff_snd)).add
        ((contDiff_apply ℝ (fun _ : Fin n ↦ Fin d_model → ℝ) pos).comp hposOut)
  let encLayer : Fin L_enc → E → TransformerEncoderLayer h d_model d_k d_v d_ff :=
    fun l p ↦ packEncLayer layerIdx headIdx p.1 l
  have hencSmooth : ∀ l : Fin L_enc,
      SmoothMHA r (fun p ↦ (encLayer l p).selfAttn) ∧
      SmoothAffine r (fun p ↦ (encLayer l p).ffn.fc1) ∧
      SmoothAffine r (fun p ↦ (encLayer l p).ffn.fc2) ∧
      SmoothLayerNorm r (fun p ↦ (encLayer l p).norm1) ∧
      SmoothLayerNorm r (fun p ↦ (encLayer l p).norm2) := by
    intro l
    rcases packEncLayer_coord (d_in := d_in) (d_out := d_out) (d_model := d_model)
        (h := h) (d_k := d_k) (d_v := d_v) (d_ff := d_ff) (nSrc := nSrc) (n := n)
        (L_enc := L_enc) (L_dec := L_dec) layerIdx headIdx l with
      ⟨hs, hwo, hfc1, hfc2, hn1, hn2⟩
    exact ⟨⟨fun k ↦ ⟨smoothAffine_of_coord' (hs k).1, smoothAffine_of_coord' (hs k).2.1,
        smoothAffine_of_coord' (hs k).2.2⟩, smoothAffine_of_coord' hwo⟩,
      smoothAffine_of_coord' hfc1, smoothAffine_of_coord' hfc2,
      smoothLayerNorm_of_coord' hn1, smoothLayerNorm_of_coord' hn2⟩
  have hXenc : ContDiff ℝ r fun p : E ↦
      (seqTransformerOfQKRest L_enc L_dec layerIdx headIdx p.1).encode act eps X_ctx := by
    have hfun :
        (fun p : E ↦
          (seqTransformerOfQKRest L_enc L_dec layerIdx headIdx p.1).encode act eps X_ctx) =
        fun p ↦ TransformerEncoderLayer.evalStack ((List.finRange L_enc).map fun l ↦ encLayer l p)
          act eps ((seqTransformerOfQKRest L_enc L_dec layerIdx headIdx p.1).embedIn X_ctx) := by
      ext p
      rw [SequenceTransformer.encode_def, seqTransformerOfQKRest_encoder_eq_map]
    rw [hfun]
    exact contDiff_encStack_param ha heps encLayer hencSmooth (List.finRange L_enc) hembIn
  let decLayer : Fin L_dec → E → TransformerDecoderLayer h d_model d_k d_v d_ff :=
    fun l p ↦ packDecLayer layerIdx headIdx p.1 l
  have hdecSmooth : ∀ l : Fin L_dec,
      SmoothMHA r (fun p ↦ (decLayer l p).selfAttn) ∧
      SmoothMHA r (fun p ↦ (decLayer l p).crossAttn) ∧
      SmoothAffine r (fun p ↦ (decLayer l p).ffn.fc1) ∧
      SmoothAffine r (fun p ↦ (decLayer l p).ffn.fc2) ∧
      SmoothLayerNorm r (fun p ↦ (decLayer l p).norm1) ∧
      SmoothLayerNorm r (fun p ↦ (decLayer l p).norm2) ∧
      SmoothLayerNorm r (fun p ↦ (decLayer l p).norm3) := by
    intro l
    rcases packDecLayer_coord (d_in := d_in) (d_out := d_out) (d_model := d_model)
        (h := h) (d_k := d_k) (d_v := d_v) (d_ff := d_ff) (nSrc := nSrc) (n := n)
        (L_enc := L_enc) (L_dec := L_dec) layerIdx headIdx l with
      ⟨hs, hswo, hc, hcwo, hfc1, hfc2, hn1, hn2, hn3⟩
    exact ⟨⟨fun k ↦ ⟨smoothAffine_of_coord' (hs k).1, smoothAffine_of_coord' (hs k).2.1,
        smoothAffine_of_coord' (hs k).2.2⟩, smoothAffine_of_coord' hswo⟩,
      ⟨fun k ↦ ⟨smoothAffine_of_coord' (hc k).1, smoothAffine_of_coord' (hc k).2.1,
        smoothAffine_of_coord' (hc k).2.2⟩, smoothAffine_of_coord' hcwo⟩,
      smoothAffine_of_coord' hfc1, smoothAffine_of_coord' hfc2,
      smoothLayerNorm_of_coord' hn1, smoothLayerNorm_of_coord' hn2, smoothLayerNorm_of_coord' hn3⟩
  have hdec : ContDiff ℝ r fun p : E ↦
      (seqTransformerOfQKRest L_enc L_dec layerIdx headIdx p.1).decode act eps
        ((seqTransformerOfQKRest L_enc L_dec layerIdx headIdx p.1).encode act eps X_ctx) p.2 := by
    have hfun :
        (fun p : E ↦ (seqTransformerOfQKRest L_enc L_dec layerIdx headIdx p.1).decode act eps
          ((seqTransformerOfQKRest L_enc L_dec layerIdx headIdx p.1).encode act eps X_ctx) p.2) =
        fun p ↦ TransformerDecoderLayer.evalStack ((List.finRange L_dec).map fun l ↦ decLayer l p)
          act eps ((seqTransformerOfQKRest L_enc L_dec layerIdx headIdx p.1).encode act eps X_ctx)
          ((seqTransformerOfQKRest L_enc L_dec layerIdx headIdx p.1).embedOut p.2) := by
      ext p
      rw [SequenceTransformer.decode_def, seqTransformerOfQKRest_decoder_eq_map]
    rw [hfun]
    exact contDiff_decStack_param ha heps decLayer hdecSmooth hXenc (List.finRange L_dec) hembOut
  refine contDiff_pi.mpr fun i ↦ ?_
  change ContDiff ℝ r fun p : E ↦
    (seqTransformerOfQKRest L_enc L_dec layerIdx headIdx p.1).outProj.eval
      ((seqTransformerOfQKRest L_enc L_dec layerIdx headIdx p.1).decode act eps
        ((seqTransformerOfQKRest L_enc L_dec layerIdx headIdx p.1).encode act eps X_ctx) p.2 i)
  exact contDiff_affine_eval_param (smoothAffine_of_coord' houtPC)
    ((contDiff_apply ℝ (fun _ : Fin n ↦ Fin d_model → ℝ) i).comp hdec)

private lemma contDiff_autoregressivePrefix_ofQKRest
    {d_in d_model h d_k d_v d_ff nSrc n : ℕ} (L_enc L_dec : ℕ)
    (layerIdx : Fin L_dec) (headIdx : Fin h)
    {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act) {eps : ℝ} (heps : 0 < eps)
    (X_ctx : Fin nSrc → Fin d_in → ℝ) (g : Fin n → ℝ) (τ : ℝ) :
    ∀ (k : ℕ) (hk : k ≤ n),
      ContDiff ℝ r fun z :
          EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k + qkAffineDim d_model d_k) +
            seqRestDim d_in 1 d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx)) ↦
        autoregressivePrefix (seqTransformerOfQKRest L_enc L_dec layerIdx headIdx z)
          act eps X_ctx g τ k hk
  | 0, hk => by
    have hfun : (fun z :
        EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k + qkAffineDim d_model d_k) +
          seqRestDim d_in 1 d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx)) ↦
        autoregressivePrefix (seqTransformerOfQKRest L_enc L_dec layerIdx headIdx z)
          act eps X_ctx g τ 0 hk) =
        fun _ i ↦ Fin.elim0 i := by
      ext z i
      exact Fin.elim0 i
    rw [hfun]
    exact contDiff_const
  | k + 1, hk => by
    have hprev := contDiff_autoregressivePrefix_ofQKRest (d_model := d_model) (d_k := d_k)
      (d_v := d_v) (d_ff := d_ff) L_enc L_dec layerIdx headIdx ha heps X_ctx g τ k
      (Nat.le_of_succ_le hk)
    let E := EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k + qkAffineDim d_model d_k) +
      seqRestDim d_in 1 d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx))
    let stepT : E → SequenceTransformer d_in 1 d_model h d_k d_v d_ff nSrc n :=
      seqTransformerOfQKRest L_enc L_dec layerIdx headIdx
    have hprev' : ContDiff ℝ r fun z : E ↦
        autoregressivePrefix (stepT z) act eps X_ctx g τ k (Nat.le_of_succ_le hk) := hprev
    have hpref : ContDiff ℝ r fun z : E ↦ prefixTargetSeq n
        (autoregressivePrefix (stepT z) act eps X_ctx g τ k (Nat.le_of_succ_le hk)) := by
      refine contDiff_pi.mpr fun j ↦ contDiff_pi.mpr fun _ ↦ ?_
      simp only [prefixTargetSeq_def]
      split_ifs with hj
      · exact (contDiff_apply ℝ (fun _ : Fin k ↦ ℝ) ⟨j.1, hj⟩).comp hprev'
      · exact contDiff_const
    have hev : ContDiff ℝ r fun z : E ↦
        (stepT z).eval act eps X_ctx
          (prefixTargetSeq n (autoregressivePrefix (stepT z)
            act eps X_ctx g τ k (Nat.le_of_succ_le hk))) :=
      (contDiff_seqTransformerOfQKRest_eval layerIdx headIdx ha heps X_ctx).comp
        (contDiff_id.prodMk hpref)
    have hlogit : ContDiff ℝ r fun z : E ↦
        (stepT z).eval act eps X_ctx
          (prefixTargetSeq n (autoregressivePrefix (stepT z)
            act eps X_ctx g τ k (Nat.le_of_succ_le hk))) ⟨k, hk⟩ 0 :=
      (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp
        ((contDiff_apply ℝ (fun _ : Fin n ↦ Fin 1 → ℝ) ⟨k, hk⟩).comp hev)
    have hbit : ContDiff ℝ r fun z : E ↦
        gumbelSoftmaxBit 0
          ((stepT z).eval act eps X_ctx
            (prefixTargetSeq n (autoregressivePrefix (stepT z)
              act eps X_ctx g τ k (Nat.le_of_succ_le hk))) ⟨k, hk⟩ 0) 0 (g ⟨k, hk⟩) τ := by
      have heq : ∀ z : E, gumbelSoftmaxBit 0
            ((stepT z).eval act eps X_ctx
              (prefixTargetSeq n (autoregressivePrefix (stepT z)
                act eps X_ctx g τ k (Nat.le_of_succ_le hk))) ⟨k, hk⟩ 0) 0 (g ⟨k, hk⟩) τ =
          Real.sigmoid
            ((((stepT z).eval act eps X_ctx
                (prefixTargetSeq n (autoregressivePrefix (stepT z)
                  act eps X_ctx g τ k (Nat.le_of_succ_le hk))) ⟨k, hk⟩ 0 - 0) +
              (g ⟨k, hk⟩ - 0)) / τ) := fun _ ↦ gumbelSoftmaxBit_eq_sigmoid _ _ _ _ _
      simp_rw [heq]
      exact (contDiff_sigmoid.of_le le_top).comp
        (((hlogit.sub contDiff_const).add contDiff_const).div_const _)
    refine contDiff_pi.mpr fun i ↦ ?_
    change ContDiff ℝ r fun z : E ↦
      autoregressivePrefix (stepT z) act eps X_ctx g τ (k + 1) hk i
    simp only [autoregressivePrefix_succ]
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.snoc_last]
      exact hbit
    · intro j
      simp only [Fin.snoc_castSucc]
      exact (contDiff_apply ℝ (fun _ : Fin k ↦ ℝ) j).comp hprev'

/-- Euclidean rollout map induced by `seqTransformerOfQKRest` at fixed encoder/decoder depths and
rescaled head `(layerIdx, headIdx)`. -/
noncomputable def seqTransformerParamRollout
    {d_in d_model h d_k d_v d_ff nSrc n : ℕ} (L_enc L_dec : ℕ)
    (layerIdx : Fin L_dec) (headIdx : Fin h)
    (act : ℝ → ℝ) (eps : ℝ) (X_ctx : Fin nSrc → Fin d_in → ℝ) (g : Fin n → ℝ) (τ : ℝ)
    (z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k + qkAffineDim d_model d_k) +
      seqRestDim d_in 1 d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2
    (autoregressiveRollout (seqTransformerOfQKRest L_enc L_dec layerIdx headIdx z)
      act eps X_ctx g τ)

/-- Definitional unfolding of `seqTransformerParamRollout`. -/
lemma seqTransformerParamRollout_def
    {d_in d_model h d_k d_v d_ff nSrc n : ℕ} (L_enc L_dec : ℕ)
    (layerIdx : Fin L_dec) (headIdx : Fin h)
    (act : ℝ → ℝ) (eps : ℝ) (X_ctx : Fin nSrc → Fin d_in → ℝ) (g : Fin n → ℝ) (τ : ℝ)
    (z : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k + qkAffineDim d_model d_k) +
      seqRestDim d_in 1 d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx))) :
    seqTransformerParamRollout L_enc L_dec layerIdx headIdx act eps X_ctx g τ z =
      WithLp.toLp 2
        (autoregressiveRollout (seqTransformerOfQKRest L_enc L_dec layerIdx headIdx z)
          act eps X_ctx g τ) := by
  rfl

/-- **Universal Smoothness (`ContDiff`) of Causal `SequenceTransformer` Rollout**:
for any `act` of regularity `ContDiff ℝ r act`, any `0 < eps`, any source context `X_ctx`, Gumbel
noise `g`, and temperature `τ`, `seqTransformerParamRollout` is `ContDiff ℝ r` everywhere on the
Euclidean transformer parameter space. -/
theorem contDiff_seqTransformerParamRollout
    {d_in d_model h d_k d_v d_ff nSrc n : ℕ} (L_enc L_dec : ℕ)
    (layerIdx : Fin L_dec) (headIdx : Fin h)
    {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act) {eps : ℝ} (heps : 0 < eps)
    (X_ctx : Fin nSrc → Fin d_in → ℝ) (g : Fin n → ℝ) (τ : ℝ) :
    ContDiff ℝ r
      (seqTransformerParamRollout (d_model := d_model) (d_k := d_k) (d_v := d_v) (d_ff := d_ff)
        L_enc L_dec layerIdx headIdx act eps X_ctx g τ) := by
  have heq :
      seqTransformerParamRollout (d_model := d_model) (d_k := d_k) (d_v := d_v) (d_ff := d_ff)
        L_enc L_dec layerIdx headIdx act eps X_ctx g τ =
      fun z ↦ WithLp.toLp 2
        (autoregressivePrefix (seqTransformerOfQKRest L_enc L_dec layerIdx headIdx z)
          act eps X_ctx g τ n le_rfl) := by
    ext z i
    rw [seqTransformerParamRollout_def, autoregressiveRollout_def]
  rw [heq]
  have hraw := contDiff_autoregressivePrefix_ofQKRest (d_model := d_model) (d_k := d_k)
    (d_v := d_v) (d_ff := d_ff) L_enc L_dec layerIdx headIdx ha heps X_ctx g τ n le_rfl
  exact (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp hraw

end Smoothness

end Papers.arxiv_2610_02528
