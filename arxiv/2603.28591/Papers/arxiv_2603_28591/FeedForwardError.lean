module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kuehn, Sara-Viola Kuntz, Tobias
   Wöhrer, "Universal Approximation Constraints of Narrow ResNets: The Tunnel Effect",
   arXiv:2603.28591 (v1), https://arxiv.org/abs/2603.28591v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28591.FeedForward

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Quantitative Approximation Error Between ResNets and FNNs / MLPs

Formalization of Section 4.2 and Appendix B.2 of `arXiv:2603.28591v1` under standard Lean axioms,
deriving the explicit ResNet layer-sum representation, architectural correspondence with zero-skip
FNNs and MLPs, the explicit non-asymptotic and asymptotic `O(ε²)` ResNet-to-FNN error bounds, and
their canonical ResNet-to-MLP specializations.

## Main declarations

- `resnet_hiddenAt_eq_sum`: explicit algebraic expansion of `net.hiddenAt l x` as
  `ε^l λ(x) + δ ∑_{j=0}^{l-1} ε^{l-1-j} f_j(h_j, θ_j)`.
- `ResNetArch.IsZeroSkipFNN`, `ResNetArch.IsZeroSkipFNN.hiddenAt_eq`,
  `ResNetArch.IsZeroSkipFNN.eval_eq`, `ResNetArch.exists_isZeroSkipFNN`,
  `CanonicalResNetArch.exists_isZeroSkipMLP`, `prop_resnet_mlp_a_zeroSkip`,
  `canonical_prop_resnet_mlp_a_zeroSkip`: architectural correspondence between a ResNet (or
  canonical ResNet) and its zero-skip FNN / MLP limit, plus inhabitedness via explicit
  constructions and `prop_resnet_mlp_a` / `canonical_prop_resnet_mlp_a`.
- `mlp_resnet_error_explicit`, `mlp_resnet_error_asymptotic`: non-asymptotic and `O(ε²)`
  asymptotic global error bounds between ResNets and corresponding zero-skip FNNs.
- `cor_mlp_resnet_error_explicit`, `cor_mlp_resnet_error_asymptotic`,
  `exists_cor_mlp_resnet_error_explicit`, `exists_cor_mlp_resnet_error_asymptotic`: canonical
  ResNet-to-MLP error bounds under `(A1)`, `(A2)`, and `(B1)`.

## Source correspondence

- Lemma 4.10:
  `resnet_hiddenAt_eq_sum`.
- Theorem 4.12: `ResNetArch.IsZeroSkipFNN`, `mlp_resnet_error_explicit`,
  `mlp_resnet_error_asymptotic`.
- Corollary 4.15 (`\label{cor:mlp_resnet_error}`, Appendix B.2 `\label{app:cor_proof_resnet_mlp}`):
  `cor_mlp_resnet_error_explicit`, `cor_mlp_resnet_error_asymptotic`,
  `exists_cor_mlp_resnet_error_explicit`, `exists_cor_mlp_resnet_error_asymptotic`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_28591

open Filter Set Topology
open scoped Matrix NNReal ENNReal Topology

/-! ### Private Dimension-Cast and Matrix Helpers -/

private lemma contDiff_castVec' {m n : ℕ} {k : WithTop ℕ∞} (h : m = n) :
    ContDiff ℝ k (NeuralNetwork.castVec h) :=
  contDiff_pi.2 fun i ↦ contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) (i.cast h)

private lemma castVec_cancel_eq {a b : ℕ} (h1 : a = b) (h2 : b = a) (v : Fin a → ℝ) :
    NeuralNetwork.castVec h1 (NeuralNetwork.castVec h2 v) = v := by subst h1; rfl

private def castMat' {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    (A : Matrix (Fin a) (Fin b) ℝ) : Matrix (Fin a') (Fin b') ℝ :=
  fun i j ↦ A (i.cast ha.symm) (j.cast hb.symm)

private lemma castMat'_rfl {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) :
    castMat' rfl rfl A = A := rfl

private lemma canonicalLayer_cast_eval' {a m c a' m' c' : ℕ} (ha : a' = a) (hm : m' = m)
    (hc : c' = c) (s : ℝ) (σ : ℝ → ℝ) (θ : CanonicalLayer a m c) (x : Fin a' → ℝ) :
    CanonicalLayer.eval σ
      { W := castMat' hm.symm ha.symm θ.W, Wtilde := castMat' hc.symm hm.symm (s • θ.Wtilde)
        b := NeuralNetwork.castVec hm θ.b, btilde := NeuralNetwork.castVec hc (s • θ.btilde) } x =
      NeuralNetwork.castVec hc (s • θ.eval σ (NeuralNetwork.castVec ha.symm x)) := by
  subst ha hm hc; ext i
  simp only [CanonicalLayer.eval_apply, CanonicalLayer.preAct_def, castMat'_rfl,
    NeuralNetwork.castVec_rfl, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_add]

private lemma canonicalLayer_cast_eval_unscaled' {a m c a' m' c' : ℕ} (ha : a' = a) (hm : m' = m)
    (hc : c' = c) (σ : ℝ → ℝ) (θ : CanonicalLayer a m c) (x : Fin a' → ℝ) :
    CanonicalLayer.eval σ
      { W := castMat' hm.symm ha.symm θ.W, Wtilde := castMat' hc.symm hm.symm θ.Wtilde
        b := NeuralNetwork.castVec hm θ.b, btilde := NeuralNetwork.castVec hc θ.btilde } x =
      NeuralNetwork.castVec hc (θ.eval σ (NeuralNetwork.castVec ha.symm x)) := by
  subst ha hm hc; rfl

/-! ### Explicit ResNet Input-Output Expansion -/

/-- Explicit input-output expansion of the `l`-th ResNet hidden layer `h_l(x)` in terms of
powers of the skip parameter `ε` and the residual terms `f_j(h_j, θ_j)` (valid for all `ε, δ ∈ ℝ`,
including `ε = 0` or `δ = 0`). -/
theorem resnet_hiddenAt_eq_sum {n_in n_hid n_out L : ℕ}
    (net : ResNetArch n_in n_hid n_out L) (l : Fin (L + 1)) (x : Fin n_in → ℝ) :
    net.hiddenAt l x = net.skipParam ^ (l : ℕ) • net.inputMap x +
      net.resParam • ∑ j : Fin (l : ℕ), net.skipParam ^ ((l : ℕ) - 1 - (j : ℕ)) •
        net.resFunc ⟨j.val, by omega⟩ (net.hiddenAt ⟨j.val, by omega⟩ x)
          (net.params ⟨j.val, by omega⟩) := by
  induction l using Fin.induction with
  | zero =>
    rw [ResNetArch.hiddenAt_zero, Finset.sum_eq_zero fun j _ ↦ absurd j.isLt (by simp),
      smul_zero, add_zero, Fin.val_zero, pow_zero, one_smul]
  | succ l ih =>
    rw [ResNetArch.hiddenAt_succ, congrArg (net.skipParam • ·) ih, smul_add, smul_smul,
      ← pow_succ', smul_comm net.skipParam net.resParam, Finset.smul_sum]
    let g : Fin ((l : ℕ) + 1) → Fin n_hid → ℝ := fun j ↦
      net.skipParam ^ (((l : ℕ) + 1) - 1 - (j : ℕ)) •
        net.resFunc ⟨j.val, by omega⟩ (net.hiddenAt ⟨j.val, by omega⟩ x)
          (net.params ⟨j.val, by omega⟩)
    have hsp : (∑ j : Fin (l.succ : ℕ), net.skipParam ^ ((l.succ : ℕ) - 1 - (j : ℕ)) •
          net.resFunc ⟨j.val, by omega⟩ (net.hiddenAt ⟨j.val, by omega⟩ x)
            (net.params ⟨j.val, by omega⟩)) =
        (∑ j : Fin (l : ℕ), g j.castSucc) + g (Fin.last (l : ℕ)) := by
      simpa only [g, Fin.val_succ l] using Fin.sum_univ_castSucc g
    have hsum :
        (∑ j : Fin (l.succ : ℕ), net.skipParam ^ ((l.succ : ℕ) - 1 - (j : ℕ)) •
          net.resFunc ⟨j.val, by omega⟩ (net.hiddenAt ⟨j.val, by omega⟩ x)
            (net.params ⟨j.val, by omega⟩)) =
        (∑ j : Fin (l : ℕ), net.skipParam • net.skipParam ^ ((l : ℕ) - 1 - (j : ℕ)) •
          net.resFunc ⟨j.val, by omega⟩ (net.hiddenAt ⟨j.val, by omega⟩ x)
            (net.params ⟨j.val, by omega⟩)) +
        net.resFunc l (net.hiddenAt l.castSucc x) (net.params l) := by
      rw [hsp]; congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : (j : ℕ) < (l : ℕ) := j.isLt
        have hexp : ((l : ℕ) + 1) - 1 - (j.castSucc : ℕ) = ((l : ℕ) - 1 - (j : ℕ)) + 1 := by
          simp only [Fin.val_castSucc]; omega
        dsimp only [g]; rw [hexp, pow_succ', smul_smul]; rfl
      · dsimp only [g]; rw [show ((l : ℕ) + 1) - 1 - (Fin.last (l : ℕ) : ℕ) = 0 by simp,
          pow_zero, one_smul]; rfl
    rw [hsum, smul_add]; simp only [Fin.val_castSucc, ← Fin.val_succ]; abel

/-! ### Zero-Skip FNN Correspondence and Inhabitation -/

/-- Architectural correspondence asserting that an FNN `fnn : FNNArch n_in n_out L` realizes the
zero-skip (`ε = 0`) limit of a ResNet `net : ResNetArch n_in n_hid n_out L`: `fnn` has step
parameter `net.resParam`, constant hidden width `n_hid`, `fnn.stateAt 0 x = net.inputMap x`,
middle layer maps matching `net.resFunc`, and output matching `net.outputMap` on the `L`-th hidden
state. -/
def ResNetArch.IsZeroSkipFNN {n_in n_hid n_out L : ℕ}
    (net : ResNetArch n_in n_hid n_out L) (fnn : FNNArch n_in n_out L) : Prop :=
  fnn.stepParam = net.resParam ∧ (∀ l : Fin (L + 1), fnn.hiddenWidth l = n_hid) ∧
  (∀ (h0 : n_hid = outDim n_out fnn.hiddenWidth 0) (x : Fin n_in → ℝ),
    NeuralNetwork.castVec h0 (fnn.stateAt 0 x) = net.inputMap x) ∧
  (∀ (j : Fin L) (hIn : inDim n_in fnn.hiddenWidth j.castSucc.succ = n_hid)
      (hOut : n_hid = outDim n_out fnn.hiddenWidth j.castSucc.succ) (h : Fin n_hid → ℝ),
    NeuralNetwork.castVec hOut (fnn.layerFunc j.castSucc.succ (NeuralNetwork.castVec hIn h)
      (fnn.params j.castSucc.succ)) = net.resFunc j h (net.params j)) ∧
  (∀ (hL : n_hid = outDim n_out fnn.hiddenWidth (Fin.last L).castSucc) (x : Fin n_in → ℝ),
    fnn.eval x = net.outputMap (NeuralNetwork.castVec hL (fnn.stateAt (Fin.last L).castSucc x)))

lemma ResNetArch.isZeroSkipFNN_def {n_in n_hid n_out L : ℕ}
    (net : ResNetArch n_in n_hid n_out L) (fnn : FNNArch n_in n_out L) :
    net.IsZeroSkipFNN fnn ↔
      fnn.stepParam = net.resParam ∧ (∀ l : Fin (L + 1), fnn.hiddenWidth l = n_hid) ∧
      (∀ (h0 : n_hid = outDim n_out fnn.hiddenWidth 0) (x : Fin n_in → ℝ),
        NeuralNetwork.castVec h0 (fnn.stateAt 0 x) = net.inputMap x) ∧
      (∀ (j : Fin L) (hIn : inDim n_in fnn.hiddenWidth j.castSucc.succ = n_hid)
          (hOut : n_hid = outDim n_out fnn.hiddenWidth j.castSucc.succ) (h : Fin n_hid → ℝ),
        NeuralNetwork.castVec hOut (fnn.layerFunc j.castSucc.succ (NeuralNetwork.castVec hIn h)
          (fnn.params j.castSucc.succ)) = net.resFunc j h (net.params j)) ∧
      (∀ (hL : n_hid = outDim n_out fnn.hiddenWidth (Fin.last L).castSucc) (x : Fin n_in → ℝ),
        fnn.eval x = net.outputMap
          (NeuralNetwork.castVec hL (fnn.stateAt (Fin.last L).castSucc x))) := Iff.rfl

lemma ResNetArch.IsZeroSkipFNN.with_skipParam {n_in n_hid n_out L : ℕ}
    {net : ResNetArch n_in n_hid n_out L} {fnn : FNNArch n_in n_out L}
    (hfnn : net.IsZeroSkipFNN fnn) (ε : ℝ) :
    ({ net with skipParam := ε } : ResNetArch n_in n_hid n_out L).IsZeroSkipFNN fnn := hfnn

lemma outDim_eq_of_isZeroSkipFNN {n_in n_hid n_out L : ℕ}
    {net : ResNetArch n_in n_hid n_out L} {fnn : FNNArch n_in n_out L}
    (hfnn : net.IsZeroSkipFNN fnn) (m : Fin (L + 1)) :
    n_hid = outDim n_out fnn.hiddenWidth m.castSucc := by rw [outDim_castSucc, hfnn.2.1 m]

private lemma inDim_succ_eq_of_isZeroSkipFNN {n_in n_hid n_out L : ℕ}
    {net : ResNetArch n_in n_hid n_out L} {fnn : FNNArch n_in n_out L}
    (hfnn : net.IsZeroSkipFNN fnn) (j : Fin L) :
    inDim n_in fnn.hiddenWidth j.castSucc.succ = n_hid := by rw [inDim_succ, hfnn.2.1 j.castSucc]

/-- Every hidden state `fnn.stateAt m.castSucc x` of a corresponding zero-skip FNN equals the
hidden state of `{ net with skipParam := 0 }` at layer `m`. -/
theorem ResNetArch.IsZeroSkipFNN.hiddenAt_eq {n_in n_hid n_out L : ℕ}
    {net : ResNetArch n_in n_hid n_out L} {fnn : FNNArch n_in n_out L}
    (hfnn : net.IsZeroSkipFNN fnn) (m : Fin (L + 1)) (x : Fin n_in → ℝ) :
    NeuralNetwork.castVec (outDim_eq_of_isZeroSkipFNN hfnn m) (fnn.stateAt m.castSucc x) =
      ({ net with skipParam := 0 } : ResNetArch n_in n_hid n_out L).hiddenAt m x := by
  induction m using Fin.induction with
  | zero => rw [ResNetArch.hiddenAt_zero]; exact hfnn.2.2.1 (outDim_eq_of_isZeroSkipFNN hfnn 0) x
  | succ j ih =>
    rw [ResNetArch.hiddenAt_succ, zero_smul, zero_add]
    have hsucc : j.succ.castSucc = j.castSucc.succ := Fin.castSucc_succ j
    have hout : n_hid = outDim n_out fnn.hiddenWidth j.castSucc.succ := by
      rw [← hsucc]; exact outDim_eq_of_isZeroSkipFNN hfnn j.succ
    have hcast_st : NeuralNetwork.castVec (outDim_eq_of_isZeroSkipFNN hfnn j.succ)
        (fnn.stateAt j.succ.castSucc x) =
        NeuralNetwork.castVec hout (fnn.stateAt j.castSucc.succ x) := by cases hsucc; rfl
    rw [hcast_st, FNNArch.stateAt_succ, NeuralNetwork.castVec_smul, hfnn.1]; congr 1
    have hmid := hfnn.2.2.2.1 j (inDim_succ_eq_of_isZeroSkipFNN hfnn j) hout
      (NeuralNetwork.castVec (outDim_eq_of_isZeroSkipFNN hfnn j.castSucc)
        (fnn.stateAt j.castSucc.castSucc x))
    simp only [NeuralNetwork.castVec_castVec] at hmid
    rw [← ih]; exact hmid

/-- A corresponding zero-skip FNN realizes the same input-output map as
`{ net with skipParam := 0 }`. -/
theorem ResNetArch.IsZeroSkipFNN.eval_eq {n_in n_hid n_out L : ℕ}
    {net : ResNetArch n_in n_hid n_out L} {fnn : FNNArch n_in n_out L}
    (hfnn : net.IsZeroSkipFNN fnn) (x : Fin n_in → ℝ) :
    fnn.eval x = ({ net with skipParam := 0 } : ResNetArch n_in n_hid n_out L).eval x := by
  rw [hfnn.2.2.2.2 (outDim_eq_of_isZeroSkipFNN hfnn (Fin.last L)) x,
    hfnn.hiddenAt_eq (Fin.last L) x, ResNetArch.eval_def]

private def zeroSkipParamDim {n_in n_hid n_out L : ℕ}
    (net : ResNetArch n_in n_hid n_out L) : Fin (L + 2) → ℕ :=
  Fin.cases 0 fun k ↦ if hk : k.val < L then net.paramDim ⟨k.val, hk⟩ else 0

private lemma zeroSkipParamDim_succ {n_in n_hid n_out L : ℕ}
    (net : ResNetArch n_in n_hid n_out L) {k : Fin (L + 1)} (hk : k.val < L) :
    zeroSkipParamDim net k.succ = net.paramDim ⟨k.val, hk⟩ := by
  dsimp only [zeroSkipParamDim, Fin.cases_succ]; split_ifs; rfl

private lemma outDim_const_eq {n_out L : ℕ} (n_hid : ℕ) (l : Fin (L + 1)) :
    outDim n_out (fun _ : Fin (L + 1) ↦ n_hid) l.castSucc = n_hid := by simp

private lemma inDim_const_eq {n_in L : ℕ} (n_hid : ℕ) (l : Fin (L + 1)) :
    inDim n_in (fun _ : Fin (L + 1) ↦ n_hid) l.succ = n_hid := by simp

/-- Every ResNet `net` with positive residual parameter `0 < net.resParam` admits an explicit
corresponding zero-skip FNN `fnn` satisfying `net.IsZeroSkipFNN fnn` (and preserving `C^k`
regularity). -/
theorem ResNetArch.exists_isZeroSkipFNN {n_in n_hid n_out L : ℕ}
    (net : ResNetArch n_in n_hid n_out L) (hδ : 0 < net.resParam) :
    ∃ fnn : FNNArch n_in n_out L,
      net.IsZeroSkipFNN fnn ∧ ∀ k : ℕ, net.IsRegular k → fnn.IsRegular k := by
  let hid : Fin (L + 1) → ℕ := fun _ ↦ n_hid
  let lfunc : (l : Fin (L + 2)) → (Fin (inDim n_in hid l) → ℝ) →
      (Fin (zeroSkipParamDim net l) → ℝ) → (Fin (outDim n_out hid l) → ℝ) :=
    Fin.cases
      (fun x _ ↦ NeuralNetwork.castVec (outDim_const_eq n_hid 0)
        (net.resParam⁻¹ • net.inputMap (NeuralNetwork.castVec (inDim_zero n_in hid).symm x)))
      fun k x v ↦ if hk : k.val < L then
        let j : Fin L := ⟨k.val, hk⟩
        have hk_out : outDim n_out hid k.succ = n_hid := by
          rw [show k = j.castSucc from Fin.ext rfl, ← Fin.castSucc_succ]
          exact outDim_const_eq n_hid j.succ
        NeuralNetwork.castVec hk_out (net.resFunc j
          (NeuralNetwork.castVec (inDim_const_eq n_hid k).symm x)
          (NeuralNetwork.castVec (zeroSkipParamDim_succ net hk).symm v))
      else
        have hL : k = Fin.last L := Fin.ext (by simp only [Fin.val_last]; omega)
        NeuralNetwork.castVec (by rw [hL]; exact outDim_last n_out hid)
          (net.resParam⁻¹ • net.outputMap (NeuralNetwork.castVec (inDim_const_eq n_hid k).symm x))
  let fparams : (l : Fin (L + 2)) → Fin (zeroSkipParamDim net l) → ℝ :=
    Fin.cases 0 fun k ↦ if hk : k.val < L then
      NeuralNetwork.castVec (zeroSkipParamDim_succ net hk) (net.params ⟨k.val, hk⟩) else 0
  let fnn : FNNArch n_in n_out L :=
    { stepParam := net.resParam, hiddenWidth := hid, paramDim := zeroSkipParamDim net
      layerFunc := lfunc, params := fparams }
  refine ⟨fnn, ⟨rfl, fun _ ↦ rfl, ?_, ?_, ?_⟩, ?_⟩
  · intro h0 x; rw [FNNArch.stateAt_zero]; dsimp only [fnn, lfunc, Fin.cases_zero]
    rw [NeuralNetwork.castVec_smul]
    refine (congrArg (net.resParam • ·) (castVec_cancel_eq h0 (outDim_const_eq n_hid 0) _)).trans ?_
    rw [NeuralNetwork.castVec_castVec, NeuralNetwork.castVec_rfl, smul_smul,
      mul_inv_cancel₀ hδ.ne', one_smul]
  · intro j hIn hOut h; dsimp only [fnn, lfunc, fparams, Fin.cases_succ]; split_ifs with hk
    · refine (castVec_cancel_eq hOut _ _).trans ?_
      rw [NeuralNetwork.castVec_castVec, NeuralNetwork.castVec_castVec,
        NeuralNetwork.castVec_rfl, NeuralNetwork.castVec_rfl]; rfl
    · exact absurd j.isLt hk
  · intro hL x; rw [FNNArch.eval_def]
    change NeuralNetwork.castVec (outDim_last n_out fnn.hiddenWidth).symm
        (fnn.stateAt (Fin.last L).succ x) = _
    rw [FNNArch.stateAt_succ]; dsimp only [fnn, lfunc, Fin.cases_succ]; split_ifs with hk
    · exact absurd hk (by simp)
    · rw [NeuralNetwork.castVec_smul, NeuralNetwork.castVec_smul]
      refine (congrArg (fnn.stepParam • net.resParam⁻¹ • ·)
        (castVec_cancel_eq (outDim_last n_out fnn.hiddenWidth).symm _ _)).trans ?_
      rw [show fnn.stepParam = net.resParam from rfl, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
      rfl
  · intro k hreg; rw [FNNArch.isRegular_def]; intro l; cases l using Fin.cases with
    | zero =>
      dsimp only [fnn, lfunc, Fin.cases_zero]
      exact (contDiff_castVec' _).comp (ContDiff.const_smul _ (hreg.1.comp (contDiff_castVec' _)))
    | succ m =>
      by_cases hm : m.val < L
      · let j : Fin L := ⟨m.val, hm⟩
        have hj_out : outDim n_out hid m.succ = n_hid := by
          rw [show m = j.castSucc from Fin.ext rfl, ← Fin.castSucc_succ]
          exact outDim_const_eq n_hid j.succ
        have hf : (fun x ↦ fnn.layerFunc m.succ x (fnn.params m.succ)) = fun x ↦
            NeuralNetwork.castVec hj_out (net.resFunc j
              (NeuralNetwork.castVec (inDim_const_eq n_hid m).symm x) (net.params j)) := by
          ext x i; dsimp only [fnn, lfunc, fparams, Fin.cases_succ]; split_ifs
          simp only [NeuralNetwork.castVec_castVec, NeuralNetwork.castVec_rfl]; rfl
        rw [hf]; exact (contDiff_castVec' _).comp ((hreg.2.2 j).comp (contDiff_castVec' _))
      · have hL : m = Fin.last L := Fin.ext (by simp only [Fin.val_last]; omega)
        have hf : (fun x ↦ fnn.layerFunc m.succ x (fnn.params m.succ)) = fun x ↦
            NeuralNetwork.castVec (by rw [hL]; exact outDim_last n_out hid) (net.resParam⁻¹ •
              net.outputMap (NeuralNetwork.castVec (inDim_const_eq n_hid m).symm x)) := by
          ext x i; dsimp only [fnn, lfunc, Fin.cases_succ]; split_ifs; rfl
        rw [hf]
        exact (contDiff_castVec' _).comp
          (ContDiff.const_smul _ (hreg.2.1.comp (contDiff_castVec' _)))

/-- Setting `skipParam := 0` on a `C^k`-regular ResNet `net` with `0 < net.resParam` satisfies
`prop_resnet_mlp_a`, yielding a matching `C^k` FNN with constant hidden width `n_hid`. -/
theorem prop_resnet_mlp_a_zeroSkip {n_in n_hid n_out L k : ℕ}
    (net : ResNetArch n_in n_hid n_out L) (hδ : 0 < net.resParam) (hreg : net.IsRegular k) :
    ∃ fnn : FNNArch n_in n_out L,
      fnn.stepParam = net.resParam ∧ fnn.IsRegular k ∧
        (∀ l : Fin (L + 1), fnn.hiddenWidth l = n_hid) ∧
        ∀ x : Fin n_in → ℝ,
          fnn.eval x = ({ net with skipParam := 0 } : ResNetArch n_in n_hid n_out L).eval x :=
  prop_resnet_mlp_a { net with skipParam := 0 } rfl hδ hreg

/-! ### Explicit and Asymptotic `O(ε²)` ResNet–FNN Error Bounds -/

private lemma norm_hiddenAt_le_geom {n_in n_hid n_out L : ℕ}
    {net : ResNetArch n_in n_hid n_out L} {X : Set (Fin n_in → ℝ)}
    (hε_pos : 0 < net.skipParam) (hε_lt : net.skipParam < 1) (hδ : 0 < net.resParam)
    {S_f S_lam : ℝ} (hSf_nn : 0 ≤ S_f)
    (h_res_bdd : ∀ (l : Fin L) (h : Fin n_hid → ℝ), ‖net.resFunc l h (net.params l)‖ ≤ S_f)
    (h_in_bdd : supNormOn X net.inputMap ≤ (S_lam : EReal))
    {x : Fin n_in → ℝ} (hx : x ∈ X) (l : Fin (L + 1)) :
    ‖net.hiddenAt l x‖ ≤ S_lam + net.resParam * S_f / (1 - net.skipParam) := by
  have hSlam := supNormOn_le_coe_iff.mp h_in_bdd
  have h0_sub : 0 < 1 - net.skipParam := sub_pos.mpr hε_lt
  rw [resnet_hiddenAt_eq_sum]
  have htri : ‖net.skipParam ^ (l : ℕ) • net.inputMap x + net.resParam • ∑ j : Fin (l : ℕ),
        net.skipParam ^ ((l : ℕ) - 1 - (j : ℕ)) •
          net.resFunc ⟨j.val, by omega⟩ (net.hiddenAt ⟨j.val, by omega⟩ x)
            (net.params ⟨j.val, by omega⟩)‖ ≤ net.skipParam ^ (l : ℕ) * ‖net.inputMap x‖ +
      net.resParam * ∑ j : Fin (l : ℕ), net.skipParam ^ ((l : ℕ) - 1 - (j : ℕ)) * S_f := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hε_pos.le _)]
    · rw [norm_smul, Real.norm_of_nonneg hδ.le]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
        hδ.le
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hε_pos.le _)]
      exact mul_le_mul_of_nonneg_left (h_res_bdd _ _) (pow_nonneg hε_pos.le _)
  have h1 : net.skipParam ^ (l : ℕ) * ‖net.inputMap x‖ ≤ S_lam :=
    (mul_le_mul_of_nonneg_left (hSlam.2 x hx) (pow_nonneg hε_pos.le _)).trans
      ((mul_le_mul_of_nonneg_right (pow_le_one₀ hε_pos.le hε_lt.le) hSlam.1).trans (one_mul _).le)
  have hgeom : (∑ j : Fin (l : ℕ), net.skipParam ^ ((l : ℕ) - 1 - (j : ℕ))) ≤
      1 / (1 - net.skipParam) := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ net.skipParam ^ ((l : ℕ) - 1 - j)) (l : ℕ),
      Finset.sum_range_reflect (fun j ↦ net.skipParam ^ j) (l : ℕ), geom_sum_eq hε_lt.ne,
      ← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hε_pos.le _)) h0_sub.le
  have h2 : net.resParam * (∑ j : Fin (l : ℕ), net.skipParam ^ ((l : ℕ) - 1 - (j : ℕ)) * S_f) ≤
      net.resParam * S_f / (1 - net.skipParam) := by
    rw [← Finset.sum_mul, ← mul_assoc, mul_right_comm]
    exact (mul_le_mul_of_nonneg_left hgeom (mul_nonneg hδ.le hSf_nn)).trans_eq (by ring)
  exact htri.trans (add_le_add h1 h2)

private lemma norm_hiddenAt_sub_zeroSkip_le {n_in n_hid n_out L : ℕ}
    {net : ResNetArch n_in n_hid n_out L} {X : Set (Fin n_in → ℝ)}
    (hε_pos : 0 < net.skipParam) (hε_lt : net.skipParam < 1) (hδ : 0 < net.resParam)
    (hL : 1 ≤ L) {S_f K_f S_lam : ℝ}
    (h_res_bdd : ∀ (l : Fin L) (h : Fin n_hid → ℝ), ‖net.resFunc l h (net.params l)‖ ≤ S_f)
    (hKf_nn : 0 ≤ K_f)
    (h_res_lip : ∀ l : Fin L, LipschitzWith K_f.toNNReal (fun h ↦ net.resFunc l h (net.params l)))
    (h_in_bdd : supNormOn X net.inputMap ≤ (S_lam : EReal)) {x : Fin n_in → ℝ} (hx : x ∈ X) :
    ∀ m : ℕ, 1 ≤ m → (hm : m ≤ L) →
      ‖net.hiddenAt ⟨m, Nat.lt_succ_of_le hm⟩ x -
          ({ net with skipParam := 0 } : ResNetArch n_in n_hid n_out L).hiddenAt
            ⟨m, Nat.lt_succ_of_le hm⟩ x‖ ≤
        net.skipParam * ((net.resParam * K_f) ^ (m - 1) * S_lam +
          (S_lam + net.resParam * S_f / (1 - net.skipParam)) *
            ∑ j ∈ Finset.range (m - 1), (net.resParam * K_f) ^ j) := by
  have hSf_nn : 0 ≤ S_f := (norm_nonneg _).trans (h_res_bdd ⟨0, hL⟩ 0)
  have hSlam := supNormOn_le_coe_iff.mp h_in_bdd
  let net0 : ResNetArch n_in n_hid n_out L := { net with skipParam := 0 }
  let H : ℝ := S_lam + net.resParam * S_f / (1 - net.skipParam)
  intro m hm1; induction m, hm1 using Nat.le_induction with
  | base =>
    intro hmL; let l0 : Fin L := ⟨0, hL⟩
    have hidx : (⟨1, Nat.lt_succ_of_le hmL⟩ : Fin (L + 1)) = l0.succ := rfl
    rw [hidx, ResNetArch.hiddenAt_succ, ResNetArch.hiddenAt_succ]
    change ‖(net.skipParam • net.inputMap x +
        net.resParam • net.resFunc l0 (net.inputMap x) (net.params l0)) -
      ((0 : ℝ) • net.inputMap x +
        net.resParam • net.resFunc l0 (net.inputMap x) (net.params l0))‖ ≤ _
    rw [zero_smul, zero_add, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hε_pos.le]
    simpa using mul_le_mul_of_nonneg_left (hSlam.2 x hx) hε_pos.le
  | succ m hm1 ih =>
    intro hm1L; have hmL : m ≤ L := Nat.le_of_lt hm1L; let ml : Fin L := ⟨m, hm1L⟩
    have hidx : (⟨m + 1, Nat.lt_succ_of_le hm1L⟩ : Fin (L + 1)) = ml.succ := rfl
    have hprev : ml.castSucc = ⟨m, Nat.lt_succ_of_le hmL⟩ := rfl
    rw [hidx, ResNetArch.hiddenAt_succ, ResNetArch.hiddenAt_succ]
    let a := net.hiddenAt ml.castSucc x; let b := net0.hiddenAt ml.castSucc x
    let fa := net.resFunc ml a (net.params ml); let fb := net.resFunc ml b (net.params ml)
    change ‖(net.skipParam • a + net.resParam • fa) - ((0 : ℝ) • b + net.resParam • fb)‖ ≤ _
    rw [show (net.skipParam • a + net.resParam • fa) - ((0 : ℝ) • b + net.resParam • fb) =
          net.skipParam • a + net.resParam • (fa - fb) by
        simp only [zero_smul, zero_add, smul_sub]; abel]
    have hH := norm_hiddenAt_le_geom hε_pos hε_lt hδ hSf_nn h_res_bdd h_in_bdd hx ml.castSucc
    have hlip : ‖fa - fb‖ ≤ K_f * ‖a - b‖ := by
      have hli := (h_res_lip ml).norm_sub_le a b; rwa [Real.coe_toNNReal K_f hKf_nn] at hli
    have ih' := ih hmL; rw [← hprev] at ih'
    refine (calc ‖net.skipParam • a + net.resParam • (fa - fb)‖
      _ ≤ net.skipParam * ‖a‖ + net.resParam * ‖fa - fb‖ := (norm_add_le _ _).trans (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hε_pos.le, Real.norm_of_nonneg hδ.le])
      _ ≤ net.skipParam * H + (net.resParam * K_f) * ‖a - b‖ := by
          rw [mul_assoc net.resParam K_f]
          exact add_le_add (mul_le_mul_of_nonneg_left hH hε_pos.le)
            (mul_le_mul_of_nonneg_left hlip hδ.le)
      _ ≤ net.skipParam * H + (net.resParam * K_f) *
            (net.skipParam * ((net.resParam * K_f) ^ (m - 1) * S_lam +
              H * ∑ j ∈ Finset.range (m - 1), (net.resParam * K_f) ^ j)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left ih' (mul_nonneg hδ.le hKf_nn))).trans_eq ?_
    have hm_sub : (m + 1) - 1 = (m - 1) + 1 := by omega
    have hmul : (net.resParam * K_f) * ∑ j ∈ Finset.range (m - 1), (net.resParam * K_f) ^ j =
        ∑ k ∈ Finset.range (m - 1), (net.resParam * K_f) ^ (k + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ (pow_succ' _ k).symm
    rw [hm_sub, pow_succ', Finset.sum_range_succ' (fun j ↦ (net.resParam * K_f) ^ j) (m - 1),
      pow_zero]; dsimp only [H]
    linear_combination (S_lam + net.resParam * S_f / (1 - net.skipParam)) * net.skipParam * hmul

/-- Explicit non-asymptotic global error bound between a ResNet `net` (`0 < ε < 1`, `δ > 0`,
`L ≥ 1`) and a corresponding zero-skip FNN `fnn`. -/
theorem mlp_resnet_error_explicit {n_in n_hid n_out L : ℕ}
    (net : ResNetArch n_in n_hid n_out L) (fnn : FNNArch n_in n_out L) (X : Set (Fin n_in → ℝ))
    (hε_pos : 0 < net.skipParam) (hε_lt : net.skipParam < 1) (hδ : 0 < net.resParam)
    (hL : 1 ≤ L) (hfnn : net.IsZeroSkipFNN fnn) {S_f K_f S_lam K_ltilde : ℝ}
    (h_res_bdd : ∀ (l : Fin L) (h : Fin n_hid → ℝ), ‖net.resFunc l h (net.params l)‖ ≤ S_f)
    (hKf_nn : 0 ≤ K_f)
    (h_res_lip : ∀ l : Fin L, LipschitzWith K_f.toNNReal (fun h ↦ net.resFunc l h (net.params l)))
    (h_in_bdd : supNormOn X net.inputMap ≤ (S_lam : EReal))
    (hK_ltilde_nn : 0 ≤ K_ltilde) (h_out_lip : LipschitzWith K_ltilde.toNNReal net.outputMap) :
    supNormOn X (fun x ↦ net.eval x - fnn.eval x) ≤
      ((net.skipParam * K_ltilde * ((net.resParam * K_f) ^ (L - 1) * S_lam +
        (S_lam + net.resParam * S_f / (1 - net.skipParam)) *
          ∑ j ∈ Finset.range (L - 1), (net.resParam * K_f) ^ j) : ℝ) : EReal) := by
  have hSf_nn : 0 ≤ S_f := (norm_nonneg _).trans (h_res_bdd ⟨0, hL⟩ 0)
  have hSlam_nn : 0 ≤ S_lam := (supNormOn_le_coe_iff.mp h_in_bdd).1
  have hsub_pos : 0 < 1 - net.skipParam := sub_pos.mpr hε_lt
  have hrhs_nn : 0 ≤ net.skipParam * K_ltilde * ((net.resParam * K_f) ^ (L - 1) * S_lam +
      (S_lam + net.resParam * S_f / (1 - net.skipParam)) *
        ∑ j ∈ Finset.range (L - 1), (net.resParam * K_f) ^ j) := by positivity
  rw [supNormOn_le_coe_iff]; refine ⟨hrhs_nn, fun x hx ↦ ?_⟩
  rw [hfnn.eval_eq x, ResNetArch.eval_def, ResNetArch.eval_def]
  have hout_lip := h_out_lip.norm_sub_le (net.hiddenAt (Fin.last L) x)
    (({ net with skipParam := 0 } : ResNetArch n_in n_hid n_out L).hiddenAt (Fin.last L) x)
  rw [Real.coe_toNNReal K_ltilde hK_ltilde_nn] at hout_lip
  have hhid := norm_hiddenAt_sub_zeroSkip_le hε_pos hε_lt hδ hL h_res_bdd hKf_nn h_res_lip
    h_in_bdd hx L hL le_rfl
  exact hout_lip.trans ((mul_le_mul_of_nonneg_left hhid hK_ltilde_nn).trans_eq (by ring))

/-- Asymptotic `O(ε²)` global approximation error bound as `ε → 0⁺` between a family of ResNets
`{ net with skipParam := ε }` (`δ > 0`, `L ≥ 1`) and a corresponding zero-skip FNN `fnn`. -/
theorem mlp_resnet_error_asymptotic {n_in n_hid n_out L : ℕ}
    (net : ResNetArch n_in n_hid n_out L) (fnn : FNNArch n_in n_out L) (X : Set (Fin n_in → ℝ))
    (hδ : 0 < net.resParam) (hL : 1 ≤ L) (hfnn : net.IsZeroSkipFNN fnn)
    {S_f K_f S_lam K_ltilde : ℝ}
    (h_res_bdd : ∀ (l : Fin L) (h : Fin n_hid → ℝ), ‖net.resFunc l h (net.params l)‖ ≤ S_f)
    (hKf_nn : 0 ≤ K_f)
    (h_res_lip : ∀ l : Fin L, LipschitzWith K_f.toNNReal (fun h ↦ net.resFunc l h (net.params l)))
    (h_in_bdd : supNormOn X net.inputMap ≤ (S_lam : EReal))
    (hK_ltilde_nn : 0 ≤ K_ltilde) (h_out_lip : LipschitzWith K_ltilde.toNNReal net.outputMap) :
    ∃ R : ℝ → ℝ, (R =O[𝓝[>] (0 : ℝ)] fun ε ↦ ε ^ 2) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        supNormOn X
            (fun x ↦ ({ net with skipParam := ε } : ResNetArch n_in n_hid n_out L).eval x -
              fnn.eval x) ≤
          ((ε * K_ltilde * ((net.resParam * K_f) ^ (L - 1) * S_lam +
            (S_lam + net.resParam * S_f) *
              ∑ j ∈ Finset.range (L - 1), (net.resParam * K_f) ^ j) + R ε : ℝ) : EReal) := by
  let G : ℝ := ∑ j ∈ Finset.range (L - 1), (net.resParam * K_f) ^ j
  let C : ℝ := K_ltilde * net.resParam * S_f * G
  let R : ℝ → ℝ := fun ε ↦ C * (ε ^ 2 / (1 - ε))
  have hIoo_half : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < 1 / 2 :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num)))
  have hR_bigO : R =O[𝓝[>] (0 : ℝ)] fun ε ↦ ε ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (2 * |C|) ?_
    filter_upwards [hIoo_half] with ε ⟨hε0, hε_half⟩
    have hinv_le : (1 - ε)⁻¹ ≤ 2 := by
      have h1 : (1 - ε)⁻¹ < (1 / 2 : ℝ)⁻¹ :=
        (inv_lt_inv₀ (by linarith) (by norm_num)).mpr (by linarith)
      linarith [show ((1 / 2 : ℝ)⁻¹ : ℝ) = 2 by norm_num]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (div_nonneg (sq_nonneg ε) (by linarith)), abs_of_nonneg (sq_nonneg ε)]
    calc |C| * (ε ^ 2 / (1 - ε)) = |C| * (1 - ε)⁻¹ * ε ^ 2 := by ring
      _ ≤ (2 * |C|) * ε ^ 2 := by
        rw [show (2 * |C|) * ε ^ 2 = (|C| * 2) * ε ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinv_le (abs_nonneg C)) (sq_nonneg _)
  refine ⟨R, hR_bigO, ?_⟩
  have hIoo_one : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < 1 :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))
  filter_upwards [hIoo_one] with ε ⟨hε0, hε1⟩
  have hexp := mlp_resnet_error_explicit { net with skipParam := ε } fnn X hε0 hε1 hδ hL
    (hfnn.with_skipParam ε) h_res_bdd hKf_nn h_res_lip h_in_bdd hK_ltilde_nn h_out_lip
  have hAlg : ε * K_ltilde * ((net.resParam * K_f) ^ (L - 1) * S_lam +
        (S_lam + net.resParam * S_f / (1 - ε)) * G) =
      ε * K_ltilde * ((net.resParam * K_f) ^ (L - 1) * S_lam +
        (S_lam + net.resParam * S_f) * G) + R ε := by
    have h1ε : 1 - ε ≠ 0 := (sub_pos.mpr hε1).ne'; dsimp only [R, C]; field_simp [h1ε]; ring
  dsimp only [G] at hAlg; simpa only [hAlg] using hexp

/-! ### Canonical Layer Estimates, Zero-Skip MLPs, and Canonical Error Bounds -/

/-- Uniform max-norm bound `‖θ.eval σ h‖ ≤ ω̃_∞ * S_σ + β̃_∞` on rectangular canonical blocks. -/
theorem canonicalLayer_eval_norm_le' {a m c : ℕ} {σ : ℝ → ℝ} (θ : CanonicalLayer a m c)
    {S_σ ωInf ωTildeInf βInf βTildeInf : ℝ} (hσ_bdd : IsActBounded (fun _ : Unit ↦ σ) S_σ)
    (hθ_bdd : θ.BoundedInf ωInf ωTildeInf βInf βTildeInf) (h : Fin a → ℝ) :
    ‖θ.eval σ h‖ ≤ ωTildeInf * S_σ + βTildeInf := by
  rcases (CanonicalLayer.boundedInf_def θ ωInf ωTildeInf βInf βTildeInf).mp hθ_bdd with
    ⟨_, hωt, _, _, _, hWt, _, hbt⟩
  have hact : ‖NeuralNetwork.multidimAct σ (θ.preAct h)‖ ≤ S_σ :=
    (pi_norm_le_iff_of_nonneg hσ_bdd.1.le).2 fun i ↦
      (isActBounded_iff.mp hσ_bdd).2 () (θ.preAct h i)
  rw [CanonicalLayer.eval_def]
  calc ‖θ.Wtilde *ᵥ NeuralNetwork.multidimAct σ (θ.preAct h) + θ.btilde‖
    _ ≤ ‖θ.Wtilde *ᵥ NeuralNetwork.multidimAct σ (θ.preAct h)‖ + ‖θ.btilde‖ := norm_add_le _ _
    _ ≤ matInfNorm θ.Wtilde * ‖NeuralNetwork.multidimAct σ (θ.preAct h)‖ + βTildeInf :=
        add_le_add (norm_mulVec_le_matInfNorm _ _) hbt
    _ ≤ ωTildeInf * S_σ + βTildeInf := add_le_add (mul_le_mul hWt hact (norm_nonneg _) hωt) le_rfl

/-- Global Lipschitz bound `LipschitzWith (ω̃_∞ * K_σ * ω_∞).toNNReal (θ.eval σ)` on rectangular
canonical blocks under `(A1)` and `(B1)`. -/
theorem canonicalLayer_eval_lipschitzWith' {a m c : ℕ} {σ : ℝ → ℝ} (θ : CanonicalLayer a m c)
    {K_σ ωInf ωTildeInf βInf βTildeInf : ℝ} (hσ_lip : IsActLipschitz (fun _ : Unit ↦ σ) K_σ)
    (hθ_bdd : θ.BoundedInf ωInf ωTildeInf βInf βTildeInf) :
    LipschitzWith (ωTildeInf * K_σ * ωInf).toNNReal (θ.eval σ) := by
  rcases (CanonicalLayer.boundedInf_def θ ωInf ωTildeInf βInf βTildeInf).mp hθ_bdd with
    ⟨hω, hωt, _, _, hW, hWt, _, _⟩
  have hK_nn : 0 ≤ ωTildeInf * K_σ * ωInf := mul_nonneg (mul_nonneg hωt hσ_lip.1.le) hω
  refine LipschitzWith.of_dist_le_mul fun h₁ h₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hK_nn]
  have hdiff : θ.eval σ h₁ - θ.eval σ h₂ = θ.Wtilde *ᵥ
      (NeuralNetwork.multidimAct σ (θ.preAct h₁) - NeuralNetwork.multidimAct σ (θ.preAct h₂)) := by
    ext i; simp only [CanonicalLayer.eval_apply, Pi.sub_apply, Matrix.mulVec_sub]; ring
  have hact : ‖NeuralNetwork.multidimAct σ (θ.preAct h₁) -
        NeuralNetwork.multidimAct σ (θ.preAct h₂)‖ ≤ K_σ * ‖θ.preAct h₁ - θ.preAct h₂‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hσ_lip.1.le (norm_nonneg _))).2 fun i ↦ ?_
    have hli := (hσ_lip.2 ()).norm_sub_le (θ.preAct h₁ i) (θ.preAct h₂ i)
    rw [Real.coe_toNNReal K_σ hσ_lip.1.le] at hli
    exact hli.trans (mul_le_mul_of_nonneg_left
      (norm_le_pi_norm (θ.preAct h₁ - θ.preAct h₂) i) hσ_lip.1.le)
  have hpre : ‖θ.preAct h₁ - θ.preAct h₂‖ ≤ ωInf * ‖h₁ - h₂‖ := by
    have hpd : θ.preAct h₁ - θ.preAct h₂ = θ.W *ᵥ (h₁ - h₂) := by
      ext i; simp [CanonicalLayer.preAct_apply, Matrix.mulVec_sub]
    rw [hpd]; exact (norm_mulVec_le_matInfNorm θ.W _).trans
      (mul_le_mul_of_nonneg_right hW (norm_nonneg _))
  rw [hdiff]
  calc ‖θ.Wtilde *ᵥ (NeuralNetwork.multidimAct σ (θ.preAct h₁) -
          NeuralNetwork.multidimAct σ (θ.preAct h₂))‖
    _ ≤ matInfNorm θ.Wtilde * ‖NeuralNetwork.multidimAct σ (θ.preAct h₁) -
          NeuralNetwork.multidimAct σ (θ.preAct h₂)‖ := norm_mulVec_le_matInfNorm _ _
    _ ≤ ωTildeInf * (K_σ * (ωInf * ‖h₁ - h₂‖)) :=
        mul_le_mul hWt (hact.trans (mul_le_mul_of_nonneg_left hpre hσ_lip.1.le)) (norm_nonneg _) hωt
    _ = (ωTildeInf * K_σ * ωInf) * ‖h₁ - h₂‖ := by ring

private def zeroSkipInterDim {L : ℕ} (m₀ mL : ℕ) (interDim : Fin L → ℕ) : Fin (L + 2) → ℕ :=
  Fin.cases m₀ fun k ↦ if hk : k.val < L then interDim ⟨k.val, hk⟩ else mL

private lemma zeroSkipInterDim_mid {L : ℕ} (m₀ mL : ℕ) (interDim : Fin L → ℕ)
    {k : Fin (L + 1)} (hk : k.val < L) :
    zeroSkipInterDim m₀ mL interDim k.succ = interDim ⟨k.val, hk⟩ := by
  dsimp only [zeroSkipInterDim, Fin.cases_succ]; split_ifs; rfl

private lemma zeroSkipInterDim_last {L : ℕ} (m₀ mL : ℕ) (interDim : Fin L → ℕ)
    {k : Fin (L + 1)} (hk : ¬ k.val < L) :
    zeroSkipInterDim m₀ mL interDim k.succ = mL := by
  dsimp only [zeroSkipInterDim, Fin.cases_succ]; split_ifs; rfl

/-- Every canonical ResNet `cnet` with canonical input/output maps `θ₀.eval σ₀` and `θL.eval σL`
and `0 < cnet.resParam` admits a corresponding MLP `mlp` satisfying
`cnet.toResNetArch.IsZeroSkipFNN mlp.toFNNArch` (and preserving `C^k` regularity). -/
theorem CanonicalResNetArch.exists_isZeroSkipMLP {n_in n_hid n_out L m₀ mL : ℕ}
    (cnet : CanonicalResNetArch n_in n_hid n_out L) (σ₀ σL : ℝ → ℝ)
    (θ₀ : CanonicalLayer n_in m₀ n_hid) (θL : CanonicalLayer n_hid mL n_out)
    (hδ : 0 < cnet.resParam) (hin : cnet.inputMap = θ₀.eval σ₀)
    (hout : cnet.outputMap = θL.eval σL) :
    ∃ mlp : MLPArch n_in n_out L,
      cnet.toResNetArch.IsZeroSkipFNN mlp.toFNNArch ∧
      ∀ k : ℕ, cnet.IsRegular k → ContDiff ℝ k σ₀ → ContDiff ℝ k σL → mlp.IsRegular k := by
  let hid : Fin (L + 1) → ℕ := fun _ ↦ n_hid
  let σs : Fin (L + 2) → ℝ → ℝ :=
    Fin.cases σ₀ fun k ↦ if hk : k.val < L then cnet.act ⟨k.val, hk⟩ else σL
  let lParams : (l : Fin (L + 2)) → CanonicalLayer (inDim n_in hid l)
      (zeroSkipInterDim m₀ mL cnet.interDim l) (outDim n_out hid l) :=
    Fin.cases
      { W := castMat' rfl (inDim_zero n_in hid).symm θ₀.W
        Wtilde := castMat' (outDim_const_eq n_hid 0).symm rfl (cnet.resParam⁻¹ • θ₀.Wtilde)
        b := NeuralNetwork.castVec rfl θ₀.b
        btilde := NeuralNetwork.castVec (outDim_const_eq n_hid 0) (cnet.resParam⁻¹ • θ₀.btilde) }
      fun k ↦ if hk : k.val < L then
        let j : Fin L := ⟨k.val, hk⟩
        have hmj := zeroSkipInterDim_mid m₀ mL cnet.interDim hk
        have hk_out : outDim n_out hid k.succ = n_hid := by
          rw [show k = j.castSucc from Fin.ext rfl, ← Fin.castSucc_succ]
          exact outDim_const_eq n_hid j.succ
        { W := castMat' hmj.symm (inDim_const_eq n_hid k).symm (cnet.layerParams j).W
          Wtilde := castMat' hk_out.symm hmj.symm (cnet.layerParams j).Wtilde
          b := NeuralNetwork.castVec hmj (cnet.layerParams j).b
          btilde := NeuralNetwork.castVec hk_out (cnet.layerParams j).btilde }
      else
        have hL : k = Fin.last L := Fin.ext (by simp only [Fin.val_last]; omega)
        have hk_out : outDim n_out hid k.succ = n_out := by rw [hL]; exact outDim_last n_out hid
        have hmL := zeroSkipInterDim_last m₀ mL cnet.interDim hk
        { W := castMat' hmL.symm (inDim_const_eq n_hid k).symm θL.W
          Wtilde := castMat' hk_out.symm hmL.symm (cnet.resParam⁻¹ • θL.Wtilde)
          b := NeuralNetwork.castVec hmL θL.b
          btilde := NeuralNetwork.castVec hk_out (cnet.resParam⁻¹ • θL.btilde) }
  let mlp : MLPArch n_in n_out L :=
    { stepParam := cnet.resParam, hiddenWidth := hid
      interDim := zeroSkipInterDim m₀ mL cnet.interDim, act := σs, layerParams := lParams }
  refine ⟨mlp, ⟨rfl, fun _ ↦ rfl, ?_, ?_, ?_⟩, ?_⟩
  · intro h0 x; rw [FNNArch.stateAt_zero, MLPArch.toFNNArch_stepParam]
    have hlay : mlp.toFNNArch.layerFunc 0
          (NeuralNetwork.castVec (inDim_zero n_in mlp.toFNNArch.hiddenWidth) x)
          (mlp.toFNNArch.params 0) =
        (mlp.layerParams 0).eval (mlp.act 0) (NeuralNetwork.castVec (inDim_zero n_in hid) x) :=
      mlp.toFNNArch_layerFunc_params 0 _
    have hev : (mlp.layerParams 0).eval (mlp.act 0)
          (NeuralNetwork.castVec (inDim_zero n_in hid) x) =
        NeuralNetwork.castVec (outDim_const_eq n_hid 0) (cnet.resParam⁻¹ • θ₀.eval σ₀ x) :=
      (canonicalLayer_cast_eval' (inDim_zero n_in hid) rfl (outDim_const_eq n_hid 0)
        cnet.resParam⁻¹ σ₀ θ₀ (NeuralNetwork.castVec (inDim_zero n_in hid) x)).trans
        (by rw [NeuralNetwork.castVec_castVec, NeuralNetwork.castVec_rfl])
    rw [hlay, hev, CanonicalResNetArch.toResNetArch_inputMap, hin]
    simp only [NeuralNetwork.castVec_smul]
    refine (congrArg (fun v : Fin n_hid → ℝ ↦ cnet.resParam • cnet.resParam⁻¹ • v)
      (castVec_cancel_eq h0 (outDim_const_eq n_hid 0) _)).trans ?_
    rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]; rfl
  · intro j hIn hOut h; have hIn0 : inDim n_in hid j.castSucc.succ = n_hid := hIn
    have hlay : mlp.toFNNArch.layerFunc j.castSucc.succ (NeuralNetwork.castVec hIn h)
          (mlp.toFNNArch.params j.castSucc.succ) =
        (mlp.layerParams j.castSucc.succ).eval (mlp.act j.castSucc.succ)
          (NeuralNetwork.castVec hIn0 h) := mlp.toFNNArch_layerFunc_params j.castSucc.succ _
    rw [hlay, CanonicalResNetArch.toResNetArch_resFunc_params]
    dsimp only [mlp, lParams, σs, Fin.cases_succ]; split_ifs with hk
    · rw [canonicalLayer_cast_eval_unscaled' hIn0 (zeroSkipInterDim_mid m₀ mL cnet.interDim hk) _]
      refine (castVec_cancel_eq hOut _ _).trans ?_
      rw [NeuralNetwork.castVec_castVec, NeuralNetwork.castVec_rfl]; rfl
    · exact absurd j.isLt hk
  · intro hL x; rw [← MLPArch.eval_eq_toFNNArch_eval, MLPArch.eval_def, FNNArch.eval_def,
      CanonicalResNetArch.toResNetArch_outputMap, hout]
    change NeuralNetwork.castVec (outDim_last n_out mlp.toFNNArch.hiddenWidth).symm
        (mlp.toFNNArch.stateAt (Fin.last L).succ x) = _
    rw [FNNArch.stateAt_succ, MLPArch.toFNNArch_stepParam]
    have hlay : mlp.toFNNArch.layerFunc (Fin.last L).succ (NeuralNetwork.castVec
          (inDim_succ_eq_outDim_castSucc n_in n_out mlp.toFNNArch.hiddenWidth (Fin.last L))
          (mlp.toFNNArch.stateAt (Fin.last L).castSucc x))
          (mlp.toFNNArch.params (Fin.last L).succ) =
        (mlp.layerParams (Fin.last L).succ).eval (mlp.act (Fin.last L).succ) (NeuralNetwork.castVec
          (inDim_succ_eq_outDim_castSucc n_in n_out mlp.hiddenWidth (Fin.last L))
          (mlp.toFNNArch.stateAt (Fin.last L).castSucc x)) :=
      mlp.toFNNArch_layerFunc_params (Fin.last L).succ _
    rw [hlay]; dsimp only [mlp, lParams, σs, Fin.cases_succ]; split_ifs with hk
    · exact absurd hk (by simp)
    · rw [canonicalLayer_cast_eval' (inDim_const_eq n_hid (Fin.last L))
        (zeroSkipInterDim_last m₀ mL cnet.interDim hk) _]
      simp only [NeuralNetwork.castVec_smul]
      refine (congrArg (mlp.stepParam • cnet.resParam⁻¹ • ·)
        (castVec_cancel_eq (outDim_last n_out mlp.toFNNArch.hiddenWidth).symm _ _)).trans ?_
      rw [show mlp.stepParam = cnet.resParam from rfl, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
      rfl
  · intro k hreg hσ₀ hσL; rw [MLPArch.isRegular_def]; intro l; cases l using Fin.cases with
    | zero => exact hσ₀
    | succ m => dsimp only [mlp, σs, Fin.cases_succ]; split_ifs with hm; exacts [hreg.2.2 _, hσL]

/-- Setting `skipParam := 0` on a `C^k`-regular canonical ResNet `cnet` with canonical input/output
maps satisfies `canonical_prop_resnet_mlp_a`. -/
theorem canonical_prop_resnet_mlp_a_zeroSkip {n_in n_hid n_out L k m₀ mL : ℕ}
    (cnet : CanonicalResNetArch n_in n_hid n_out L) (σ₀ σL : ℝ → ℝ)
    (θ₀ : CanonicalLayer n_in m₀ n_hid) (θL : CanonicalLayer n_hid mL n_out)
    (hδ : 0 < cnet.resParam) (hreg : cnet.IsRegular k) (hσ₀ : ContDiff ℝ k σ₀)
    (hσL : ContDiff ℝ k σL) (hin : cnet.inputMap = θ₀.eval σ₀)
    (hout : cnet.outputMap = θL.eval σL) :
    ∃ mlp : MLPArch n_in n_out L,
      mlp.stepParam = cnet.resParam ∧ mlp.IsRegular k ∧
        (∀ l : Fin (L + 1), mlp.hiddenWidth l = n_hid) ∧
        ∀ x : Fin n_in → ℝ, mlp.eval x =
          ({ cnet with skipParam := 0 } : CanonicalResNetArch n_in n_hid n_out L).eval x :=
  canonical_prop_resnet_mlp_a { cnet with skipParam := 0 } σ₀ σL θ₀ θL rfl hδ hreg hσ₀ hσL
    hin hout

private lemma isActBounded_of_cons {L : ℕ} {σ₀ : ℝ → ℝ} {act : Fin L → ℝ → ℝ} {S_σ : ℝ}
    (h : IsActBounded (Fin.cons σ₀ act) S_σ) :
    IsActBounded (fun _ : Unit ↦ σ₀) S_σ ∧ ∀ l : Fin L, IsActBounded (fun _ : Unit ↦ act l) S_σ :=
  ⟨⟨h.1, fun _ ↦ h.2 0⟩, fun l ↦ ⟨h.1, fun _ ↦ h.2 l.succ⟩⟩

private lemma isActLipschitz_of_snoc {L : ℕ} {act : Fin L → ℝ → ℝ} {σL : ℝ → ℝ} {K_σ : ℝ}
    (h : IsActLipschitz (Fin.snoc act σL) K_σ) :
    (∀ l : Fin L, IsActLipschitz (fun _ : Unit ↦ act l) K_σ) ∧
      IsActLipschitz (fun _ : Unit ↦ σL) K_σ :=
  ⟨fun l ↦ ⟨h.1, fun _ ↦ by simpa using h.2 l.castSucc⟩,
    ⟨h.1, fun _ ↦ by simpa using h.2 (Fin.last L)⟩⟩

private lemma canonicalResNetArch_with_skipParam_toResNetArch {n_in n_hid n_out L : ℕ}
    (cnet : CanonicalResNetArch n_in n_hid n_out L) (ε : ℝ) :
    ({ cnet with skipParam := ε } : CanonicalResNetArch n_in n_hid n_out L).toResNetArch =
      { cnet.toResNetArch with skipParam := ε } := rfl

private lemma canonical_error_bounds {n_in n_hid n_out L m₀ mL : ℕ}
    (cnet : CanonicalResNetArch n_in n_hid n_out L) (X : Set (Fin n_in → ℝ)) (σ₀ σL : ℝ → ℝ)
    (θ₀ : CanonicalLayer n_in m₀ n_hid) (θL : CanonicalLayer n_hid mL n_out)
    (hin : cnet.inputMap = θ₀.eval σ₀) (hout : cnet.outputMap = θL.eval σL)
    {K_σ S_σ ωInf ωTildeInf βInf βTildeInf : ℝ}
    (h_act_lip : IsActLipschitz (Fin.snoc cnet.act σL) K_σ)
    (h_act_bdd : IsActBounded (Fin.cons σ₀ cnet.act) S_σ)
    (h_θ0_bdd : θ₀.BoundedInf ωInf ωTildeInf βInf βTildeInf)
    (h_θ_bdd : ∀ l : Fin L, (cnet.layerParams l).BoundedInf ωInf ωTildeInf βInf βTildeInf)
    (h_θL_bdd : θL.BoundedInf ωInf ωTildeInf βInf βTildeInf) :
    0 ≤ ωTildeInf * S_σ + βTildeInf ∧ 0 ≤ ωTildeInf * K_σ * ωInf ∧
    (∀ (l : Fin L) (h : Fin n_hid → ℝ),
      ‖cnet.toResNetArch.resFunc l h (cnet.toResNetArch.params l)‖ ≤
        ωTildeInf * S_σ + βTildeInf) ∧
    (∀ l : Fin L, LipschitzWith (ωTildeInf * K_σ * ωInf).toNNReal
      (fun h ↦ cnet.toResNetArch.resFunc l h (cnet.toResNetArch.params l))) ∧
    supNormOn X cnet.toResNetArch.inputMap ≤ ((ωTildeInf * S_σ + βTildeInf : ℝ) : EReal) ∧
    LipschitzWith (ωTildeInf * K_σ * ωInf).toNNReal cnet.toResNetArch.outputMap := by
  obtain ⟨hσ₀_bdd, hσ_bdd⟩ := isActBounded_of_cons h_act_bdd
  obtain ⟨hσ_lip, hσL_lip⟩ := isActLipschitz_of_snoc h_act_lip
  have hS_nn : 0 ≤ ωTildeInf * S_σ + βTildeInf :=
    add_nonneg (mul_nonneg h_θ0_bdd.2.1 h_act_bdd.1.le) h_θ0_bdd.2.2.2.1
  have hK_nn : 0 ≤ ωTildeInf * K_σ * ωInf :=
    mul_nonneg (mul_nonneg h_θ0_bdd.2.1 h_act_lip.1.le) h_θ0_bdd.1
  refine ⟨hS_nn, hK_nn, ?_, ?_, ?_, ?_⟩
  · intro l h; rw [CanonicalResNetArch.toResNetArch_resFunc_params]
    exact canonicalLayer_eval_norm_le' (cnet.layerParams l) (hσ_bdd l) (h_θ_bdd l) h
  · intro l
    have hfn : (fun h ↦ cnet.toResNetArch.resFunc l h (cnet.toResNetArch.params l)) =
        (cnet.layerParams l).eval (cnet.act l) := by
      ext h i; rw [CanonicalResNetArch.toResNetArch_resFunc_params]
    rw [hfn]; exact canonicalLayer_eval_lipschitzWith' (cnet.layerParams l) (hσ_lip l) (h_θ_bdd l)
  · rw [supNormOn_le_coe_iff]; refine ⟨hS_nn, fun x _ ↦ ?_⟩
    rw [CanonicalResNetArch.toResNetArch_inputMap, hin]
    exact canonicalLayer_eval_norm_le' θ₀ hσ₀_bdd h_θ0_bdd x
  · rw [CanonicalResNetArch.toResNetArch_outputMap, hout]
    exact canonicalLayer_eval_lipschitzWith' θL hσL_lip h_θL_bdd

/-- Explicit non-asymptotic global error bound between a canonical ResNet `cnet` (`0 < ε < 1`,
`δ > 0`, `L ≥ 1`) and a corresponding zero-skip MLP `mlp` under `(A1)`, `(A2)`, and `(B1)`. -/
theorem cor_mlp_resnet_error_explicit {n_in n_hid n_out L m₀ mL : ℕ}
    (cnet : CanonicalResNetArch n_in n_hid n_out L) (mlp : MLPArch n_in n_out L)
    (X : Set (Fin n_in → ℝ)) (σ₀ σL : ℝ → ℝ) (θ₀ : CanonicalLayer n_in m₀ n_hid)
    (θL : CanonicalLayer n_hid mL n_out) (hε_pos : 0 < cnet.skipParam)
    (hε_lt : cnet.skipParam < 1) (hδ : 0 < cnet.resParam) (hL : 1 ≤ L)
    (hin : cnet.inputMap = θ₀.eval σ₀) (hout : cnet.outputMap = θL.eval σL)
    (hmlp : cnet.toResNetArch.IsZeroSkipFNN mlp.toFNNArch)
    {K_σ S_σ ωInf ωTildeInf βInf βTildeInf : ℝ}
    (h_act_lip : IsActLipschitz (Fin.snoc cnet.act σL) K_σ)
    (h_act_bdd : IsActBounded (Fin.cons σ₀ cnet.act) S_σ)
    (h_θ0_bdd : θ₀.BoundedInf ωInf ωTildeInf βInf βTildeInf)
    (h_θ_bdd : ∀ l : Fin L, (cnet.layerParams l).BoundedInf ωInf ωTildeInf βInf βTildeInf)
    (h_θL_bdd : θL.BoundedInf ωInf ωTildeInf βInf βTildeInf) :
    supNormOn X (fun x ↦ cnet.eval x - mlp.eval x) ≤
      ((cnet.skipParam * (ωTildeInf * S_σ + βTildeInf) * (ωTildeInf * K_σ * ωInf) *
        ((cnet.resParam * (ωTildeInf * K_σ * ωInf)) ^ (L - 1) +
          (1 + cnet.resParam / (1 - cnet.skipParam)) * ∑ j ∈ Finset.range (L - 1),
            (cnet.resParam * (ωTildeInf * K_σ * ωInf)) ^ j) : ℝ) : EReal) := by
  obtain ⟨_, hK_nn, h_res_bdd, h_res_lip, h_in_bdd, h_out_lip⟩ :=
    canonical_error_bounds cnet X σ₀ σL θ₀ θL hin hout h_act_lip h_act_bdd h_θ0_bdd h_θ_bdd h_θL_bdd
  have hexp := mlp_resnet_error_explicit cnet.toResNetArch mlp.toFNNArch X hε_pos hε_lt hδ hL
    hmlp h_res_bdd hK_nn h_res_lip h_in_bdd hK_nn h_out_lip
  have hAlg : cnet.skipParam * (ωTildeInf * K_σ * ωInf) *
      ((cnet.resParam * (ωTildeInf * K_σ * ωInf)) ^ (L - 1) * (ωTildeInf * S_σ + βTildeInf) +
        (ωTildeInf * S_σ + βTildeInf + cnet.resParam * (ωTildeInf * S_σ + βTildeInf) /
          (1 - cnet.skipParam)) * ∑ j ∈ Finset.range (L - 1),
            (cnet.resParam * (ωTildeInf * K_σ * ωInf)) ^ j) =
      cnet.skipParam * (ωTildeInf * S_σ + βTildeInf) * (ωTildeInf * K_σ * ωInf) *
        ((cnet.resParam * (ωTildeInf * K_σ * ωInf)) ^ (L - 1) +
          (1 + cnet.resParam / (1 - cnet.skipParam)) * ∑ j ∈ Finset.range (L - 1),
            (cnet.resParam * (ωTildeInf * K_σ * ωInf)) ^ j) := by ring
  simpa only [CanonicalResNetArch.eval_eq_toResNetArch_eval, MLPArch.eval_eq_toFNNArch_eval,
    CanonicalResNetArch.toResNetArch_skipParam, CanonicalResNetArch.toResNetArch_resParam,
    hAlg] using hexp

/-- Asymptotic `O(ε²)` global approximation error bound as `ε → 0⁺` between canonical ResNets
`{ cnet with skipParam := ε }` (`δ > 0`, `L ≥ 1`) and a corresponding zero-skip MLP `mlp` under
`(A1)`, `(A2)`, and `(B1)`. -/
theorem cor_mlp_resnet_error_asymptotic {n_in n_hid n_out L m₀ mL : ℕ}
    (cnet : CanonicalResNetArch n_in n_hid n_out L) (mlp : MLPArch n_in n_out L)
    (X : Set (Fin n_in → ℝ)) (σ₀ σL : ℝ → ℝ) (θ₀ : CanonicalLayer n_in m₀ n_hid)
    (θL : CanonicalLayer n_hid mL n_out) (hδ : 0 < cnet.resParam) (hL : 1 ≤ L)
    (hin : cnet.inputMap = θ₀.eval σ₀) (hout : cnet.outputMap = θL.eval σL)
    (hmlp : cnet.toResNetArch.IsZeroSkipFNN mlp.toFNNArch)
    {K_σ S_σ ωInf ωTildeInf βInf βTildeInf : ℝ}
    (h_act_lip : IsActLipschitz (Fin.snoc cnet.act σL) K_σ)
    (h_act_bdd : IsActBounded (Fin.cons σ₀ cnet.act) S_σ)
    (h_θ0_bdd : θ₀.BoundedInf ωInf ωTildeInf βInf βTildeInf)
    (h_θ_bdd : ∀ l : Fin L, (cnet.layerParams l).BoundedInf ωInf ωTildeInf βInf βTildeInf)
    (h_θL_bdd : θL.BoundedInf ωInf ωTildeInf βInf βTildeInf) :
    ∃ R : ℝ → ℝ, (R =O[𝓝[>] (0 : ℝ)] fun ε ↦ ε ^ 2) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        supNormOn X (fun x ↦
            ({ cnet with skipParam := ε } : CanonicalResNetArch n_in n_hid n_out L).eval x -
              mlp.eval x) ≤
          ((ε * (ωTildeInf * S_σ + βTildeInf) * (ωTildeInf * K_σ * ωInf) *
            ((cnet.resParam * (ωTildeInf * K_σ * ωInf)) ^ (L - 1) +
              (1 + cnet.resParam) * ∑ j ∈ Finset.range (L - 1),
                (cnet.resParam * (ωTildeInf * K_σ * ωInf)) ^ j) + R ε : ℝ) : EReal) := by
  obtain ⟨_, hK_nn, h_res_bdd, h_res_lip, h_in_bdd, h_out_lip⟩ :=
    canonical_error_bounds cnet X σ₀ σL θ₀ θL hin hout h_act_lip h_act_bdd h_θ0_bdd h_θ_bdd h_θL_bdd
  obtain ⟨R, hR_bigO, hR_ev⟩ := mlp_resnet_error_asymptotic cnet.toResNetArch mlp.toFNNArch X hδ hL
    hmlp h_res_bdd hK_nn h_res_lip h_in_bdd hK_nn h_out_lip
  refine ⟨R, hR_bigO, ?_⟩
  filter_upwards [hR_ev] with ε hε
  have hAlg : ε * (ωTildeInf * K_σ * ωInf) *
      ((cnet.resParam * (ωTildeInf * K_σ * ωInf)) ^ (L - 1) * (ωTildeInf * S_σ + βTildeInf) +
        (ωTildeInf * S_σ + βTildeInf + cnet.resParam * (ωTildeInf * S_σ + βTildeInf)) *
          ∑ j ∈ Finset.range (L - 1), (cnet.resParam * (ωTildeInf * K_σ * ωInf)) ^ j) + R ε =
      ε * (ωTildeInf * S_σ + βTildeInf) * (ωTildeInf * K_σ * ωInf) *
        ((cnet.resParam * (ωTildeInf * K_σ * ωInf)) ^ (L - 1) +
          (1 + cnet.resParam) * ∑ j ∈ Finset.range (L - 1),
            (cnet.resParam * (ωTildeInf * K_σ * ωInf)) ^ j) + R ε := by ring
  rw [CanonicalResNetArch.eval_eq_toResNetArch_eval,
    canonicalResNetArch_with_skipParam_toResNetArch, MLPArch.eval_eq_toFNNArch_eval]
  simpa only [CanonicalResNetArch.toResNetArch_resParam, hAlg] using hε

/-- Existential non-asymptotic explicit bound: every canonical ResNet satisfying `(A1)`, `(A2)`,
`(B1)` with `0 < ε < 1`, `δ > 0`, `L ≥ 1` admits a corresponding zero-skip MLP `mlp` satisfying
the explicit bound. -/
theorem exists_cor_mlp_resnet_error_explicit {n_in n_hid n_out L m₀ mL : ℕ}
    (cnet : CanonicalResNetArch n_in n_hid n_out L) (X : Set (Fin n_in → ℝ)) (σ₀ σL : ℝ → ℝ)
    (θ₀ : CanonicalLayer n_in m₀ n_hid) (θL : CanonicalLayer n_hid mL n_out)
    (hε_pos : 0 < cnet.skipParam) (hε_lt : cnet.skipParam < 1) (hδ : 0 < cnet.resParam)
    (hL : 1 ≤ L) (hin : cnet.inputMap = θ₀.eval σ₀) (hout : cnet.outputMap = θL.eval σL)
    {K_σ S_σ ωInf ωTildeInf βInf βTildeInf : ℝ}
    (h_act_lip : IsActLipschitz (Fin.snoc cnet.act σL) K_σ)
    (h_act_bdd : IsActBounded (Fin.cons σ₀ cnet.act) S_σ)
    (h_θ0_bdd : θ₀.BoundedInf ωInf ωTildeInf βInf βTildeInf)
    (h_θ_bdd : ∀ l : Fin L, (cnet.layerParams l).BoundedInf ωInf ωTildeInf βInf βTildeInf)
    (h_θL_bdd : θL.BoundedInf ωInf ωTildeInf βInf βTildeInf) :
    ∃ mlp : MLPArch n_in n_out L, cnet.toResNetArch.IsZeroSkipFNN mlp.toFNNArch ∧
      supNormOn X (fun x ↦ cnet.eval x - mlp.eval x) ≤
        ((cnet.skipParam * (ωTildeInf * S_σ + βTildeInf) * (ωTildeInf * K_σ * ωInf) *
          ((cnet.resParam * (ωTildeInf * K_σ * ωInf)) ^ (L - 1) +
            (1 + cnet.resParam / (1 - cnet.skipParam)) * ∑ j ∈ Finset.range (L - 1),
              (cnet.resParam * (ωTildeInf * K_σ * ωInf)) ^ j) : ℝ) : EReal) := by
  obtain ⟨mlp, hmlp, _⟩ := cnet.exists_isZeroSkipMLP σ₀ σL θ₀ θL hδ hin hout
  exact ⟨mlp, hmlp, cor_mlp_resnet_error_explicit cnet mlp X σ₀ σL θ₀ θL hε_pos hε_lt hδ hL
    hin hout hmlp h_act_lip h_act_bdd h_θ0_bdd h_θ_bdd h_θL_bdd⟩

/-- Existential asymptotic `O(ε²)` bound: every canonical ResNet satisfying `(A1)`, `(A2)`, `(B1)`
with `δ > 0`, `L ≥ 1` admits a corresponding zero-skip MLP `mlp` satisfying the `O(ε²)` error bound
as `ε → 0⁺`. -/
theorem exists_cor_mlp_resnet_error_asymptotic {n_in n_hid n_out L m₀ mL : ℕ}
    (cnet : CanonicalResNetArch n_in n_hid n_out L) (X : Set (Fin n_in → ℝ)) (σ₀ σL : ℝ → ℝ)
    (θ₀ : CanonicalLayer n_in m₀ n_hid) (θL : CanonicalLayer n_hid mL n_out)
    (hδ : 0 < cnet.resParam) (hL : 1 ≤ L) (hin : cnet.inputMap = θ₀.eval σ₀)
    (hout : cnet.outputMap = θL.eval σL) {K_σ S_σ ωInf ωTildeInf βInf βTildeInf : ℝ}
    (h_act_lip : IsActLipschitz (Fin.snoc cnet.act σL) K_σ)
    (h_act_bdd : IsActBounded (Fin.cons σ₀ cnet.act) S_σ)
    (h_θ0_bdd : θ₀.BoundedInf ωInf ωTildeInf βInf βTildeInf)
    (h_θ_bdd : ∀ l : Fin L, (cnet.layerParams l).BoundedInf ωInf ωTildeInf βInf βTildeInf)
    (h_θL_bdd : θL.BoundedInf ωInf ωTildeInf βInf βTildeInf) :
    ∃ (mlp : MLPArch n_in n_out L) (R : ℝ → ℝ),
      cnet.toResNetArch.IsZeroSkipFNN mlp.toFNNArch ∧
      (R =O[𝓝[>] (0 : ℝ)] fun ε ↦ ε ^ 2) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        supNormOn X (fun x ↦
            ({ cnet with skipParam := ε } : CanonicalResNetArch n_in n_hid n_out L).eval x -
              mlp.eval x) ≤
          ((ε * (ωTildeInf * S_σ + βTildeInf) * (ωTildeInf * K_σ * ωInf) *
            ((cnet.resParam * (ωTildeInf * K_σ * ωInf)) ^ (L - 1) +
              (1 + cnet.resParam) * ∑ j ∈ Finset.range (L - 1),
                (cnet.resParam * (ωTildeInf * K_σ * ωInf)) ^ j) + R ε : ℝ) : EReal) := by
  obtain ⟨mlp, hmlp, _⟩ := cnet.exists_isZeroSkipMLP σ₀ σL θ₀ θL hδ hin hout
  obtain ⟨R, hR_bigO, hR_ev⟩ := cor_mlp_resnet_error_asymptotic cnet mlp X σ₀ σL θ₀ θL hδ hL
    hin hout hmlp h_act_lip h_act_bdd h_θ0_bdd h_θ_bdd h_θL_bdd
  exact ⟨mlp, R, hmlp, hR_bigO, hR_ev⟩

end Papers.arxiv_2603_28591
