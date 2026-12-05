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

public import Papers.arxiv_2610_02528.TransformerSmoothness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Path-Dependent Induced Geometry (Theorem 3) on `SequenceTransformer`

This module formalizes the universal version of Theorem 3 directly on arbitrary causal
`NeuralNetwork.SequenceTransformer` architectures (`autoregressiveRollout`), under standard Lean
axioms:

1. **Bias-Free Matrix Parameterization (`seqTransformerOfQKMatRest`,
   `seqTransformerMatParamRollout`)**:
   - Lifts bias-free query and key weight matrices `(W_Q, W_K)` (`qkMatDim`) into
     `seqTransformerOfQKRest` via the continuous linear map `qkMatToAffineParamCLM`.
   - Proves exact round-trip recovery when `wq.bias = 0` and `wk.bias = 0`
     (`seqTransformerOfQKMatRest_extract_eq`), QK-rescaling equivariance
     (`seqTransformerOfQKMatRest_rescale_eq`), and joint `ContDiff` parameter smoothness
     (`contDiff_seqTransformerMatParamRollout`).
2. **Universal Theorem 3 (`path_dependent_induced_geometry`,
   `path_dependent_induced_geometry_of_zeroBias`)**:
   - Consumes an arbitrary `SequenceTransformer` directly (zero `hinv`, `hdiff`, or `hbox`
     callback binders), deriving prefix and rollout invariance internally via
     `autoregressiveRollout_rescale_eq`, differentiability via
     `contDiff_seqTransformerParamRollout`, strict open-cube containment via
     `autoregressiveRollout_mem_Ioo`, metric non-invariance via
     `exists_rescale_inducedKernelMat_ne`, and instantaneous QKP gradient-ascent velocity
     separation wired directly through Theorem 2 (`induced_decision_space_dynamics_penalizedBQIP`).

## Main declarations

- `liftQKMatToAffineCLM`, `qkMatToAffineParamCLM`: continuous linear lifts from bias-free matrices.
- `extractSeqTransformerQMat`, `extractSeqTransformerKMat`, `seqTransformerOfQKMatRest`:
  bias-free matrix extraction and `SequenceTransformer` reconstruction.
- `seqTransformerMatParamRollout`, `contDiff_seqTransformerMatParamRollout`: smooth rollout map.
- `path_dependent_conclusion_of_rollout`: QKP metric and Theorem 2 velocity separation lemma.
- `path_dependent_induced_geometry`: universal Theorem 3 for arbitrary `SequenceTransformer`s.
- `path_dependent_induced_geometry_of_zeroBias`: bias-free weight-matrix version of Theorem 3.

## Source correspondence

- `iclr2027_conference.tex`: all declarations in this module.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_02528

open Matrix NeuralNetwork Optimization Real Set
open scoped BigOperators InnerProduct

/-! ### Bias-Free Matrix Parameterization -/

section BiasFreeParameterization

private def qkMatAffineCoord {d_model d_k : ℕ}
    (v : Fin (qkMatDim d_model d_k) → ℝ) (idx : Fin (qkAffineDim d_model d_k)) : ℝ :=
  match (qkAffineEquiv d_model d_k).symm idx with
  | .inl ij => v (Fin.cast (qkMatDim_def d_model d_k).symm (finProdFinEquiv ij))
  | .inr _ => 0

private lemma qkMatAffineCoord_add {d_model d_k : ℕ}
    (u v : Fin (qkMatDim d_model d_k) → ℝ) (idx : Fin (qkAffineDim d_model d_k)) :
    qkMatAffineCoord (u + v) idx = qkMatAffineCoord u idx + qkMatAffineCoord v idx := by
  dsimp only [qkMatAffineCoord]
  cases (qkAffineEquiv d_model d_k).symm idx <;> simp

private lemma qkMatAffineCoord_smul {d_model d_k : ℕ} (a : ℝ)
    (v : Fin (qkMatDim d_model d_k) → ℝ) (idx : Fin (qkAffineDim d_model d_k)) :
    qkMatAffineCoord (a • v) idx = a * qkMatAffineCoord v idx := by
  dsimp only [qkMatAffineCoord]
  cases (qkAffineEquiv d_model d_k).symm idx <;> simp

/-- Continuous linear map embedding a bias-free matrix vector
`EuclideanSpace ℝ (Fin (d_k * d_model))` into the affine block
`EuclideanSpace ℝ (Fin (qkAffineDim d_model d_k))` with zero bias. -/
noncomputable def liftQKMatToAffineCLM (d_model d_k : ℕ) :
    EuclideanSpace ℝ (Fin (qkMatDim d_model d_k)) →L[ℝ]
      EuclideanSpace ℝ (Fin (qkAffineDim d_model d_k)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (qkMatAffineCoord v.ofLp)
      map_add' := fun u v ↦ by
        apply WithLp.ofLp_injective
        ext idx
        simpa [WithLp.ofLp_add] using qkMatAffineCoord_add u.ofLp v.ofLp idx
      map_smul' := fun a v ↦ by
        apply WithLp.ofLp_injective
        ext idx
        simpa [WithLp.ofLp_smul] using qkMatAffineCoord_smul a v.ofLp idx }

/-- Matrix-entry evaluation of `liftQKMatToAffineCLM`. -/
lemma liftQKMatToAffineCLM_apply_inl (d_model d_k : ℕ)
    (M : EuclideanSpace ℝ (Fin (qkMatDim d_model d_k))) (i : Fin d_k) (j : Fin d_model) :
    (liftQKMatToAffineCLM d_model d_k M).ofLp (qkAffineEquiv d_model d_k (.inl (i, j))) =
      M.ofLp (Fin.cast (qkMatDim_def d_model d_k).symm (finProdFinEquiv (i, j))) := by
  change qkMatAffineCoord M.ofLp (qkAffineEquiv d_model d_k (.inl (i, j))) = _
  simp [qkMatAffineCoord]

/-- Bias-entry evaluation of `liftQKMatToAffineCLM` vanishes identically. -/
@[simp]
lemma liftQKMatToAffineCLM_apply_inr (d_model d_k : ℕ)
    (M : EuclideanSpace ℝ (Fin (qkMatDim d_model d_k))) (i : Fin d_k) :
    (liftQKMatToAffineCLM d_model d_k M).ofLp (qkAffineEquiv d_model d_k (.inr i)) = 0 := by
  change qkMatAffineCoord M.ofLp (qkAffineEquiv d_model d_k (.inr i)) = 0
  simp [qkMatAffineCoord]

private noncomputable def projQBlockCLM (p_Q p_K p_rest : ℕ) :
    EuclideanSpace ℝ (Fin ((p_Q + p_K) + p_rest)) →L[ℝ] EuclideanSpace ℝ (Fin p_Q) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 fun i ↦ z.ofLp (Fin.castAdd p_rest (Fin.castAdd p_K i))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private noncomputable def projKBlockCLM (p_Q p_K p_rest : ℕ) :
    EuclideanSpace ℝ (Fin ((p_Q + p_K) + p_rest)) →L[ℝ] EuclideanSpace ℝ (Fin p_K) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 fun j ↦ z.ofLp (Fin.castAdd p_rest (Fin.natAdd p_Q j))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private noncomputable def projRestBlockCLM (p_Q p_K p_rest : ℕ) :
    EuclideanSpace ℝ (Fin ((p_Q + p_K) + p_rest)) →L[ℝ] EuclideanSpace ℝ (Fin p_rest) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 fun k ↦ z.ofLp (Fin.natAdd (p_Q + p_K) k)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Continuous linear map embedding bias-free `(M_Q, M_K, θ_rest)` parameter vectors into the full
affine parameter space `(W_Q, W_K, θ_rest)`. -/
noncomputable def qkMatToAffineParamCLM
    (d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec : ℕ)
    (layerIdx : Fin L_dec) (headIdx : Fin h) :
    EuclideanSpace ℝ (Fin ((qkMatDim d_model d_k + qkMatDim d_model d_k) +
        seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx)) →L[ℝ]
      EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k + qkAffineDim d_model d_k) +
        seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx)) :=
  let pQm := qkMatDim d_model d_k
  let pQa := qkAffineDim d_model d_k
  let pR := seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx
  (inlQCLM pQa pQa pR).comp ((liftQKMatToAffineCLM d_model d_k).comp (projQBlockCLM pQm pQm pR)) +
    (inlKCLM pQa pQa pR).comp ((liftQKMatToAffineCLM d_model d_k).comp (projKBlockCLM pQm pQm pR)) +
    (inrRestCLM pQa pQa pR).comp (projRestBlockCLM pQm pQm pR)

private lemma packQKRestParams_add_decomp {p_Q p_K p_rest : ℕ}
    (q : EuclideanSpace ℝ (Fin p_Q)) (k : EuclideanSpace ℝ (Fin p_K))
    (r : EuclideanSpace ℝ (Fin p_rest)) :
    packQKRestParams q 0 0 + packQKRestParams 0 k 0 + packQKRestParams 0 0 r =
      packQKRestParams q k r := by
  apply WithLp.ofLp_injective
  ext idx
  simp only [packQKRestParams_def, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_toLp,
    WithLp.ofLp_zero]
  refine Fin.addCases (fun ij ↦ ?_) (fun t ↦ ?_) idx
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) ij <;> simp
  · simp

/-- Action of `qkMatToAffineParamCLM` on packed triples `packQKRestParams M_Q M_K θ_rest`. -/
@[simp]
lemma qkMatToAffineParamCLM_packQKRestParams
    {d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec : ℕ}
    (layerIdx : Fin L_dec) (headIdx : Fin h)
    (M_Q M_K : EuclideanSpace ℝ (Fin (qkMatDim d_model d_k)))
    (θ_rest : EuclideanSpace ℝ (Fin (seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n
      L_enc L_dec layerIdx headIdx))) :
    qkMatToAffineParamCLM d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx
        (packQKRestParams M_Q M_K θ_rest) =
      packQKRestParams (liftQKMatToAffineCLM d_model d_k M_Q)
        (liftQKMatToAffineCLM d_model d_k M_K) θ_rest := by
  have hq : projQBlockCLM (qkMatDim d_model d_k) (qkMatDim d_model d_k) _
      (packQKRestParams M_Q M_K θ_rest) = M_Q := by
    apply WithLp.ofLp_injective; ext i
    change (packQKRestParams M_Q M_K θ_rest).ofLp (Fin.castAdd _ (Fin.castAdd _ i)) = M_Q.ofLp i
    rw [packQKRestParams_def, WithLp.ofLp_toLp, Fin.append_left, Fin.append_left]
  have hk : projKBlockCLM (qkMatDim d_model d_k) (qkMatDim d_model d_k) _
      (packQKRestParams M_Q M_K θ_rest) = M_K := by
    apply WithLp.ofLp_injective; ext j
    change (packQKRestParams M_Q M_K θ_rest).ofLp (Fin.castAdd _ (Fin.natAdd _ j)) = M_K.ofLp j
    rw [packQKRestParams_def, WithLp.ofLp_toLp, Fin.append_left, Fin.append_right]
  have hr : projRestBlockCLM (qkMatDim d_model d_k) (qkMatDim d_model d_k) _
      (packQKRestParams M_Q M_K θ_rest) = θ_rest := by
    apply WithLp.ofLp_injective; ext t
    change (packQKRestParams M_Q M_K θ_rest).ofLp (Fin.natAdd _ t) = θ_rest.ofLp t
    rw [packQKRestParams_def, WithLp.ofLp_toLp, Fin.append_right]
  dsimp only [qkMatToAffineParamCLM]
  simp only [add_apply, ContinuousLinearMap.comp_apply]
  rw [hq, hk, hr, inlQCLM_apply, inlKCLM_apply, inrRestCLM_apply, packQKRestParams_add_decomp]

/-- Extract the bias-free query weight matrix of `(layerIdx, headIdx)` from `T`. -/
noncomputable def extractSeqTransformerQMat
    {d_in d_out d_model h d_k d_v d_ff nSrc n : ℕ}
    (T : SequenceTransformer d_in d_out d_model h d_k d_v d_ff nSrc n)
    (layerIdx : Fin T.decoder.length) (headIdx : Fin h) :
    EuclideanSpace ℝ (Fin (qkMatDim d_model d_k)) :=
  let H := (T.decoder[layerIdx.1]'layerIdx.2).selfAttn.heads headIdx
  WithLp.toLp 2 fun idx ↦
    let ij := finProdFinEquiv.symm (Fin.cast (qkMatDim_def d_model d_k) idx)
    H.wq.weight ij.1 ij.2

/-- Extract the bias-free key weight matrix of `(layerIdx, headIdx)` from `T`. -/
noncomputable def extractSeqTransformerKMat
    {d_in d_out d_model h d_k d_v d_ff nSrc n : ℕ}
    (T : SequenceTransformer d_in d_out d_model h d_k d_v d_ff nSrc n)
    (layerIdx : Fin T.decoder.length) (headIdx : Fin h) :
    EuclideanSpace ℝ (Fin (qkMatDim d_model d_k)) :=
  let H := (T.decoder[layerIdx.1]'layerIdx.2).selfAttn.heads headIdx
  WithLp.toLp 2 fun idx ↦
    let ij := finProdFinEquiv.symm (Fin.cast (qkMatDim_def d_model d_k) idx)
    H.wk.weight ij.1 ij.2

/-- Coordinate evaluation of `extractSeqTransformerQMat`. -/
lemma extractSeqTransformerQMat_apply
    {d_in d_out d_model h d_k d_v d_ff nSrc n : ℕ}
    (T : SequenceTransformer d_in d_out d_model h d_k d_v d_ff nSrc n)
    (layerIdx : Fin T.decoder.length) (headIdx : Fin h) (i : Fin d_k) (j : Fin d_model) :
    (extractSeqTransformerQMat T layerIdx headIdx).ofLp
        (Fin.cast (qkMatDim_def d_model d_k).symm (finProdFinEquiv (i, j))) =
      ((T.decoder[layerIdx.1]'layerIdx.2).selfAttn.heads headIdx).wq.weight i j := by
  have hp : finProdFinEquiv.symm (Fin.cast (qkMatDim_def d_model d_k)
      (Fin.cast (qkMatDim_def d_model d_k).symm (finProdFinEquiv (i, j)))) = (i, j) := by
    rw [Fin.cast_cast, Fin.cast_refl, id_eq, Equiv.symm_apply_apply]
  dsimp only [extractSeqTransformerQMat]
  rw [hp]

/-- Coordinate evaluation of `extractSeqTransformerKMat`. -/
lemma extractSeqTransformerKMat_apply
    {d_in d_out d_model h d_k d_v d_ff nSrc n : ℕ}
    (T : SequenceTransformer d_in d_out d_model h d_k d_v d_ff nSrc n)
    (layerIdx : Fin T.decoder.length) (headIdx : Fin h) (i : Fin d_k) (j : Fin d_model) :
    (extractSeqTransformerKMat T layerIdx headIdx).ofLp
        (Fin.cast (qkMatDim_def d_model d_k).symm (finProdFinEquiv (i, j))) =
      ((T.decoder[layerIdx.1]'layerIdx.2).selfAttn.heads headIdx).wk.weight i j := by
  have hp : finProdFinEquiv.symm (Fin.cast (qkMatDim_def d_model d_k)
      (Fin.cast (qkMatDim_def d_model d_k).symm (finProdFinEquiv (i, j)))) = (i, j) := by
    rw [Fin.cast_cast, Fin.cast_refl, id_eq, Equiv.symm_apply_apply]
  dsimp only [extractSeqTransformerKMat]
  rw [hp]

private lemma liftQKMatToAffineCLM_extractQMat
    {d_in d_out d_model h d_k d_v d_ff nSrc n : ℕ}
    (T : SequenceTransformer d_in d_out d_model h d_k d_v d_ff nSrc n)
    (layerIdx : Fin T.decoder.length) (headIdx : Fin h)
    (hwq_bias : ((T.decoder[layerIdx.1]'layerIdx.2).selfAttn.heads headIdx).wq.bias = 0) :
    liftQKMatToAffineCLM d_model d_k (extractSeqTransformerQMat T layerIdx headIdx) =
      extractSeqTransformerQ T layerIdx headIdx := by
  apply WithLp.ofLp_injective
  ext idx
  obtain ⟨s, rfl⟩ := (qkAffineEquiv d_model d_k).surjective idx
  rcases s with ⟨i, j⟩ | i
  · rw [liftQKMatToAffineCLM_apply_inl, extractSeqTransformerQ_inl,
      extractSeqTransformerQMat_apply]
  · rw [liftQKMatToAffineCLM_apply_inr, extractSeqTransformerQ_inr, hwq_bias, Pi.zero_apply]

private lemma liftQKMatToAffineCLM_extractKMat
    {d_in d_out d_model h d_k d_v d_ff nSrc n : ℕ}
    (T : SequenceTransformer d_in d_out d_model h d_k d_v d_ff nSrc n)
    (layerIdx : Fin T.decoder.length) (headIdx : Fin h)
    (hwk_bias : ((T.decoder[layerIdx.1]'layerIdx.2).selfAttn.heads headIdx).wk.bias = 0) :
    liftQKMatToAffineCLM d_model d_k (extractSeqTransformerKMat T layerIdx headIdx) =
      extractSeqTransformerK T layerIdx headIdx := by
  apply WithLp.ofLp_injective
  ext idx
  obtain ⟨s, rfl⟩ := (qkAffineEquiv d_model d_k).surjective idx
  rcases s with ⟨i, j⟩ | i
  · rw [liftQKMatToAffineCLM_apply_inl, extractSeqTransformerK_inl,
      extractSeqTransformerKMat_apply]
  · rw [liftQKMatToAffineCLM_apply_inr, extractSeqTransformerK_inr, hwk_bias, Pi.zero_apply]

/-- Reconstruct a `SequenceTransformer` from bias-free query/key matrices `(M_Q, M_K)` and
remaining parameters `θ_rest`. -/
noncomputable def seqTransformerOfQKMatRest
    {d_in d_out d_model h d_k d_v d_ff nSrc n : ℕ} (L_enc L_dec : ℕ)
    (layerIdx : Fin L_dec) (headIdx : Fin h)
    (z : EuclideanSpace ℝ (Fin ((qkMatDim d_model d_k + qkMatDim d_model d_k) +
      seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx))) :
    SequenceTransformer d_in d_out d_model h d_k d_v d_ff nSrc n :=
  seqTransformerOfQKRest L_enc L_dec layerIdx headIdx
    (qkMatToAffineParamCLM d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx z)

/-- Definitional unfolding of `seqTransformerOfQKMatRest`. -/
lemma seqTransformerOfQKMatRest_def
    {d_in d_out d_model h d_k d_v d_ff nSrc n : ℕ} (L_enc L_dec : ℕ)
    (layerIdx : Fin L_dec) (headIdx : Fin h)
    (z : EuclideanSpace ℝ (Fin ((qkMatDim d_model d_k + qkMatDim d_model d_k) +
      seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx))) :
    seqTransformerOfQKMatRest L_enc L_dec layerIdx headIdx z =
      seqTransformerOfQKRest L_enc L_dec layerIdx headIdx
        (qkMatToAffineParamCLM d_in d_out d_model h d_k d_v d_ff nSrc n
          L_enc L_dec layerIdx headIdx z) := by
  rfl

/-- Exact round-trip recovery for any bias-free `SequenceTransformer` (`wq.bias = 0, wk.bias = 0`)
from `(extractQMat T, extractKMat T, extractRest T)`. -/
theorem seqTransformerOfQKMatRest_extract_eq
    {d_in d_out d_model h d_k d_v d_ff nSrc n : ℕ}
    (T : SequenceTransformer d_in d_out d_model h d_k d_v d_ff nSrc n)
    (layerIdx : Fin T.decoder.length) (headIdx : Fin h)
    (hwq_bias : ((T.decoder[layerIdx.1]'layerIdx.2).selfAttn.heads headIdx).wq.bias = 0)
    (hwk_bias : ((T.decoder[layerIdx.1]'layerIdx.2).selfAttn.heads headIdx).wk.bias = 0) :
    seqTransformerOfQKMatRest T.encoder.length T.decoder.length layerIdx headIdx
      (packQKRestParams (extractSeqTransformerQMat T layerIdx headIdx)
        (extractSeqTransformerKMat T layerIdx headIdx)
        (extractSeqTransformerRest T layerIdx headIdx)) = T := by
  rw [seqTransformerOfQKMatRest_def, qkMatToAffineParamCLM_packQKRestParams,
    liftQKMatToAffineCLM_extractQMat T layerIdx headIdx hwq_bias,
    liftQKMatToAffineCLM_extractKMat T layerIdx headIdx hwk_bias]
  exact seqTransformerOfQKRest_extract_eq T layerIdx headIdx

/-- Rescaling the bias-free `(M_Q, M_K)` blocks by `(c, c⁻¹)` matches
`rescaleSequenceTransformerDecoderSelfAttn` identically. -/
theorem seqTransformerOfQKMatRest_rescale_eq
    {d_in d_out d_model h d_k d_v d_ff nSrc n L_enc L_dec : ℕ}
    (layerIdx : Fin L_dec) (headIdx : Fin h) (c : ℝ)
    (M_Q M_K : EuclideanSpace ℝ (Fin (qkMatDim d_model d_k)))
    (θ_rest : EuclideanSpace ℝ (Fin (seqRestDim d_in d_out d_model h d_k d_v d_ff nSrc n
      L_enc L_dec layerIdx headIdx))) :
    seqTransformerOfQKMatRest L_enc L_dec layerIdx headIdx (rescaleQKRestParams c M_Q M_K θ_rest) =
      rescaleSequenceTransformerDecoderSelfAttn layerIdx.1 headIdx c
        (seqTransformerOfQKMatRest L_enc L_dec layerIdx headIdx
          (packQKRestParams M_Q M_K θ_rest)) := by
  rw [seqTransformerOfQKMatRest_def, seqTransformerOfQKMatRest_def, rescaleQKRestParams_def,
    qkMatToAffineParamCLM_packQKRestParams, qkMatToAffineParamCLM_packQKRestParams,
    map_smul, map_smul, ← rescaleQKRestParams_def]
  exact seqTransformerOfQKRest_rescale_eq layerIdx headIdx c _ _ θ_rest

/-- Euclidean rollout map induced by bias-free matrix parameterization `(M_Q, M_K, θ_rest)`. -/
noncomputable def seqTransformerMatParamRollout
    {d_in d_model h d_k d_v d_ff nSrc n : ℕ} (L_enc L_dec : ℕ)
    (layerIdx : Fin L_dec) (headIdx : Fin h)
    (act : ℝ → ℝ) (eps : ℝ) (X_ctx : Fin nSrc → Fin d_in → ℝ) (g : Fin n → ℝ) (τ : ℝ)
    (z : EuclideanSpace ℝ (Fin ((qkMatDim d_model d_k + qkMatDim d_model d_k) +
      seqRestDim d_in 1 d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx))) :
    EuclideanSpace ℝ (Fin n) :=
  seqTransformerParamRollout L_enc L_dec layerIdx headIdx act eps X_ctx g τ
    (qkMatToAffineParamCLM d_in 1 d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx z)

/-- Definitional unfolding of `seqTransformerMatParamRollout`. -/
lemma seqTransformerMatParamRollout_def
    {d_in d_model h d_k d_v d_ff nSrc n : ℕ} (L_enc L_dec : ℕ)
    (layerIdx : Fin L_dec) (headIdx : Fin h)
    (act : ℝ → ℝ) (eps : ℝ) (X_ctx : Fin nSrc → Fin d_in → ℝ) (g : Fin n → ℝ) (τ : ℝ)
    (z : EuclideanSpace ℝ (Fin ((qkMatDim d_model d_k + qkMatDim d_model d_k) +
      seqRestDim d_in 1 d_model h d_k d_v d_ff nSrc n L_enc L_dec layerIdx headIdx))) :
    seqTransformerMatParamRollout L_enc L_dec layerIdx headIdx act eps X_ctx g τ z =
      WithLp.toLp 2
        (autoregressiveRollout (seqTransformerOfQKMatRest L_enc L_dec layerIdx headIdx z)
          act eps X_ctx g τ) := by
  rw [seqTransformerMatParamRollout, seqTransformerParamRollout_def,
    seqTransformerOfQKMatRest_def]

/-- Joint `ContDiff ℝ r` smoothness of `seqTransformerMatParamRollout` on the bias-free parameter
space. -/
theorem contDiff_seqTransformerMatParamRollout
    {d_in d_model h d_k d_v d_ff nSrc n : ℕ} (L_enc L_dec : ℕ)
    (layerIdx : Fin L_dec) (headIdx : Fin h)
    {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act) {eps : ℝ} (heps : 0 < eps)
    (X_ctx : Fin nSrc → Fin d_in → ℝ) (g : Fin n → ℝ) (τ : ℝ) :
    ContDiff ℝ r
      (seqTransformerMatParamRollout (d_model := d_model) (d_k := d_k) (d_v := d_v)
        (d_ff := d_ff) L_enc L_dec layerIdx headIdx act eps X_ctx g τ) :=
  (contDiff_seqTransformerParamRollout (d_model := d_model) (d_k := d_k) (d_v := d_v)
    (d_ff := d_ff) L_enc L_dec layerIdx headIdx ha heps X_ctx g τ).comp
    (qkMatToAffineParamCLM d_in 1 d_model h d_k d_v d_ff nSrc n L_enc L_dec
      layerIdx headIdx).contDiff

end BiasFreeParameterization

/-! ### Universal Theorem 3 -/

section UniversalTheorem3

private lemma exists_matrix_ne_mulVec {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D ≠ 0) :
    ∃ g : Fin n → ℝ, D *ᵥ g ≠ 0 := by
  by_contra h
  push Not at h
  apply hD
  ext i j
  have hij := congrFun (h (Pi.single j 1)) i
  simpa [mulVec_single] using hij

/-- Shared helper proving Parts 2 and 3 (kernel non-invariance and QKP gradient-ascent velocity
separation via Theorem 2 `induced_decision_space_dynamics_penalizedBQIP`) for any smooth
QK-rescaling-invariant rollout map whose values lie in `(0, 1)^n`. -/
lemma path_dependent_conclusion_of_rollout {p_Q p_K p_rest n : ℕ} (hn : 0 < n)
    {rollout : EuclideanSpace ℝ (Fin ((p_Q + p_K) + p_rest)) → EuclideanSpace ℝ (Fin n)}
    {W_Q : EuclideanSpace ℝ (Fin p_Q)} {W_K : EuclideanSpace ℝ (Fin p_K)}
    {θ_rest : EuclideanSpace ℝ (Fin p_rest)}
    (hinv : ∀ {c : ℝ}, 0 < c → ∀ u v w,
      rollout (rescaleQKRestParams c u v w) = rollout (packQKRestParams u v w))
    (hdiff : ∀ {c : ℝ}, 0 < c →
      DifferentiableAt ℝ rollout (rescaleQKRestParams c W_Q W_K θ_rest))
    (hnondeg :
      rolloutJacobianMat (fun u ↦ rollout (packQKRestParams u W_K θ_rest)) W_Q ≠ 0 ∨
      rolloutJacobianMat (fun v ↦ rollout (packQKRestParams W_Q v θ_rest)) W_K ≠ 0)
    (hbox : ∀ i : Fin n, (rollout (packQKRestParams W_Q W_K θ_rest)).ofLp i ∈ Ioo (0 : ℝ) 1) :
    ∃ (c : ℝ), 0 < c ∧ c ≠ 1 ∧
      let θ := packQKRestParams W_Q W_K θ_rest
      let θc := rescaleQKRestParams c W_Q W_K θ_rest
      rollout θc = rollout θ ∧
      inducedKernelMat (rolloutJacobianMat rollout θc) ≠
        inducedKernelMat (rolloutJacobianMat rollout θ) ∧
      ∃ (Q_dist : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (C : ℝ) (g : Fin n → ℝ)
        (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin ((p_Q + p_K) + p_rest)))
        (grad₁ grad₂ : EuclideanSpace ℝ (Fin ((p_Q + p_K) + p_rest))),
        (∀ i, 0 < w i) ∧ 0 < C ∧
        HasDerivAt γ₁ grad₁ 0 ∧ γ₁ 0 = θ ∧
        HasGradientAt ((fun y : EuclideanSpace ℝ (Fin n) ↦
          penalizedBQIPObj Q_dist (Matrix.of fun (_ : Fin 1) j ↦ w j) (fun _ ↦ C) 1 y.ofLp) ∘
          rollout) grad₁ θ ∧
        HasDerivAt γ₂ grad₂ 0 ∧ γ₂ 0 = θc ∧
        HasGradientAt ((fun y : EuclideanSpace ℝ (Fin n) ↦
          penalizedBQIPObj Q_dist (Matrix.of fun (_ : Fin 1) j ↦ w j) (fun _ ↦ C) 1 y.ofLp) ∘
          rollout) grad₂ θc ∧
        (∀ lam : ℝ,
          HasGradientAt
            (fun y : EuclideanSpace ℝ (Fin n) ↦
              penalizedBQIPObj Q_dist (Matrix.of fun (_ : Fin 1) j ↦ w j) (fun _ ↦ C) lam y.ofLp)
            (WithLp.toLp 2 g) (rollout θ)) ∧
        HasDerivAt (fun s ↦ (rollout (γ₁ s)).ofLp)
          (inducedKernelMat (rolloutJacobianMat rollout θ) *ᵥ g) 0 ∧
        HasDerivAt (fun s ↦ (rollout (γ₂ s)).ofLp)
          (inducedKernelMat (rolloutJacobianMat rollout θc) *ᵥ g) 0 ∧
        inducedKernelMat (rolloutJacobianMat rollout θ) *ᵥ g ≠
          inducedKernelMat (rolloutJacobianMat rollout θc) *ᵥ g := by
  let θ := packQKRestParams W_Q W_K θ_rest
  have hdiff1 : DifferentiableAt ℝ rollout θ := by
    simpa [θ, rescaleQKRestParams_def] using hdiff zero_lt_one
  obtain ⟨c, hcpos, hcne, hKne⟩ :=
    exists_rescale_inducedKernelMat_ne (fun _ hc u v w ↦ hinv hc u v w) hdiff1 hnondeg
  let θc := rescaleQKRestParams c W_Q W_K θ_rest
  have hsame : rollout θc = rollout θ := hinv hcpos W_Q W_K θ_rest
  have hD : inducedKernelMat (rolloutJacobianMat rollout θ) -
      inducedKernelMat (rolloutJacobianMat rollout θc) ≠ 0 := sub_ne_zero.mpr hKne.symm
  obtain ⟨g, hg⟩ := exists_matrix_ne_mulVec hD
  have hvel_ne : inducedKernelMat (rolloutJacobianMat rollout θ) *ᵥ g ≠
      inducedKernelMat (rolloutJacobianMat rollout θc) *ᵥ g := by
    intro heq
    apply hg
    rw [Matrix.sub_mulVec, heq, sub_self]
  let x : Fin n → ℝ := (rollout θ).ofLp
  have hxne : x ≠ 0 := by
    intro hz
    have h0 := (hbox ⟨0, hn⟩).1
    change 0 < x ⟨0, hn⟩ at h0
    rw [hz] at h0
    exact lt_irrefl 0 h0
  let Q_dist : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • realizeGradSymMatrix x g
  let w : Fin n → ℝ := fun _ ↦ 1
  let C : ℝ := (n : ℝ) + 1
  let A : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j ↦ w j
  let b : Fin 1 → ℝ := fun _ ↦ C
  have hsum_lt : (A *ᵥ x) 0 < b 0 := by
    change (∑ i : Fin n, 1 * x i) < (n : ℝ) + 1
    calc ∑ i : Fin n, 1 * x i
        = ∑ i : Fin n, x i := by simp
      _ < ∑ _ : Fin n, (1 : ℝ) := by
          refine Finset.sum_lt_sum (fun i _ ↦ (hbox i).2.le)
            ⟨⟨0, hn⟩, Finset.mem_univ _, (hbox ⟨0, hn⟩).2⟩
      _ = (n : ℝ) := by simp
      _ < (n : ℝ) + 1 := by linarith
  have hnonkink : ∀ j : Fin 1, (A *ᵥ x) j ≠ b j := fun j ↦ by
    obtain rfl : j = 0 := Fin.eq_zero j
    exact hsum_lt.ne
  have hgrad_pen : ∀ lam : ℝ,
      HasGradientAt
        (fun y : EuclideanSpace ℝ (Fin n) ↦ penalizedBQIPObj Q_dist A b lam y.ofLp)
        (WithLp.toLp 2 g) (rollout θ) := by
    intro lam
    have hraw := hasGradientAt_penalizedBQIPObj Q_dist A b lam hnonkink
    have hsymm : (realizeGradSymMatrix x g)ᵀ = realizeGradSymMatrix x g :=
      realizeGradSymMatrix_isSymm x g
    have hQQ : (Q_dist + Q_distᵀ) *ᵥ x = g := by
      dsimp only [Q_dist]
      rw [Matrix.transpose_smul, hsymm, ← add_smul]
      norm_num
      exact realizeGradSymMatrix_mulVec hxne g
    have hpen_zero : (fun j : Fin 1 ↦ if 0 < (A *ᵥ x - b) j then (1 : ℝ) else 0) = 0 := by
      ext j
      obtain rfl : j = 0 := Fin.eq_zero j
      have hneg : ¬ 0 < (A *ᵥ x - b) 0 := by
        rw [Pi.sub_apply, sub_pos]
        exact not_lt.mpr hsum_lt.le
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hneg h)
    have hx_eq : (rollout θ).ofLp = x := rfl
    rwa [hx_eq, hQQ, hpen_zero, Matrix.mulVec_zero, smul_zero, sub_zero] at hraw
  have hdiffc : DifferentiableAt ℝ rollout θc := hdiff hcpos
  obtain ⟨J₁, hJ₁⟩ := hdiff1
  obtain ⟨Jc, hJc⟩ := hdiffc
  let grad₁ : EuclideanSpace ℝ (Fin ((p_Q + p_K) + p_rest)) := (J₁†) (WithLp.toLp 2 g)
  let grad₂ : EuclideanSpace ℝ (Fin ((p_Q + p_K) + p_rest)) := (Jc†) (WithLp.toLp 2 g)
  let γ₁ : ℝ → EuclideanSpace ℝ (Fin ((p_Q + p_K) + p_rest)) := fun s ↦ θ + s • grad₁
  let γ₂ : ℝ → EuclideanSpace ℝ (Fin ((p_Q + p_K) + p_rest)) := fun s ↦ θc + s • grad₂
  have hγ₁ : HasDerivAt γ₁ grad₁ 0 := by
    simpa [γ₁] using (hasDerivAt_id (0 : ℝ)).smul_const grad₁ |>.const_add θ
  have hγ₂ : HasDerivAt γ₂ grad₂ 0 := by
    simpa [γ₂] using (hasDerivAt_id (0 : ℝ)).smul_const grad₂ |>.const_add θc
  have hgradθ₁ : HasGradientAt ((fun y : EuclideanSpace ℝ (Fin n) ↦
      penalizedBQIPObj Q_dist A b 1 y.ofLp) ∘ rollout) grad₁ θ :=
    hasGradientAt_comp_adjoint hJ₁ (hgrad_pen 1)
  have hgradθc : HasGradientAt ((fun y : EuclideanSpace ℝ (Fin n) ↦
      penalizedBQIPObj Q_dist A b 1 y.ofLp) ∘ rollout) grad₂ θc := by
    have hF_c : HasGradientAt
        (fun y : EuclideanSpace ℝ (Fin n) ↦ penalizedBQIPObj Q_dist A b 1 y.ofLp)
        (WithLp.toLp 2 g) (rollout θc) := by
      simpa [hsame] using hgrad_pen 1
    exact hasGradientAt_comp_adjoint hJc hF_c
  have hγ₁0 : γ₁ 0 = θ := by simp [γ₁]
  have hγ₂0 : γ₂ 0 = θc := by simp [γ₂]
  have hnonkink₁ : ∀ j : Fin 1, (A *ᵥ (rollout (γ₁ 0)).ofLp) j ≠ b j := by
    simpa [hγ₁0, x] using hnonkink
  have hnonkink₂ : ∀ j : Fin 1, (A *ᵥ (rollout (γ₂ 0)).ofLp) j ≠ b j := by
    simpa [hγ₂0, hsame, x] using hnonkink
  have hdyn₁ := induced_decision_space_dynamics_penalizedBQIP Q_dist A b 1
    hγ₁ (by rwa [hγ₁0]) (by rwa [hγ₁0]) hnonkink₁
  have hdyn₂ := induced_decision_space_dynamics_penalizedBQIP Q_dist A b 1
    hγ₂ (by rwa [hγ₂0]) (by rwa [hγ₂0]) hnonkink₂
  have hpen₁ : ((Q_dist + Q_distᵀ) *ᵥ x -
      (1 : ℝ) • (Aᵀ *ᵥ fun j : Fin 1 ↦ if 0 < (A *ᵥ x - b) j then 1 else 0)) = g := by
    have hsymm : (realizeGradSymMatrix x g)ᵀ = realizeGradSymMatrix x g :=
      realizeGradSymMatrix_isSymm x g
    have hQQ : (Q_dist + Q_distᵀ) *ᵥ x = g := by
      dsimp only [Q_dist]
      rw [Matrix.transpose_smul, hsymm, ← add_smul]
      norm_num
      exact realizeGradSymMatrix_mulVec hxne g
    have hpen_zero : (fun j : Fin 1 ↦ if 0 < (A *ᵥ x - b) j then (1 : ℝ) else 0) = 0 := by
      ext j; obtain rfl : j = 0 := Fin.eq_zero j
      have hneg : ¬ 0 < (A *ᵥ x - b) 0 := by
        rw [Pi.sub_apply, sub_pos]
        exact not_lt.mpr hsum_lt.le
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hneg h)
    rw [hQQ, hpen_zero, Matrix.mulVec_zero, smul_zero, sub_zero]
  have hvel₁ : HasDerivAt (fun s ↦ (rollout (γ₁ s)).ofLp)
      (inducedKernelMat (rolloutJacobianMat rollout θ) *ᵥ g) 0 := by
    have h1 := hdyn₁.1
    rw [hγ₁0] at h1
    change HasDerivAt _ (inducedKernelMat (rolloutJacobianMat rollout θ) *ᵥ _) 0 at h1
    rwa [show (rollout θ).ofLp = x from rfl, hpen₁] at h1
  have hvel₂ : HasDerivAt (fun s ↦ (rollout (γ₂ s)).ofLp)
      (inducedKernelMat (rolloutJacobianMat rollout θc) *ᵥ g) 0 := by
    have h2 := hdyn₂.1
    rw [hγ₂0, hsame] at h2
    change HasDerivAt _ (inducedKernelMat (rolloutJacobianMat rollout θc) *ᵥ _) 0 at h2
    rwa [show (rollout θ).ofLp = x from rfl, hpen₁] at h2
  exact ⟨c, hcpos, hcne, hsame, hKne, Q_dist, w, C, g, γ₁, γ₂, grad₁, grad₂,
    fun _ ↦ zero_lt_one, by positivity, hγ₁, hγ₁0, hgradθ₁, hγ₂, hγ₂0, hgradθc,
    hgrad_pen, hvel₁, hvel₂, hvel_ne⟩

/-- **Universal Theorem 3**:
For any causal `SequenceTransformer` with `0 < n`, smooth activation `act` (`ContDiff ℝ 1 act`),
LayerNorm smoothing `0 < eps`, and any decoder self-attention head `(layerIdx, headIdx)`
satisfying attention nondegeneracy ($J_Q \neq 0 \lor J_K \neq 0$):
1. For every `c > 0`, rescaling `(wq, wk)` by `(c, c⁻¹)` leaves
   `T.eval` on every prefix `Y` and the entire `n`-step `autoregressiveRollout` identically
   unchanged.
2. There exists `c > 0` (`c ≠ 1`) with strictly different induced kernel $K_{\theta^{(c)}} \neq
   K_\theta$.
3. There exists a QKP objective whose Theorem 2 (`induced_decision_space_dynamics_penalizedBQIP`)
   instantaneous relaxed velocities satisfy
   $\dot{\tilde{x}}_\theta \neq \dot{\tilde{x}}_{\theta^{(c)}}$. -/
theorem path_dependent_induced_geometry
    {d_in d_model h d_k d_v d_ff nSrc n : ℕ} (hn : 0 < n)
    (T : SequenceTransformer d_in 1 d_model h d_k d_v d_ff nSrc n)
    (layerIdx : Fin T.decoder.length) (headIdx : Fin h)
    {act : ℝ → ℝ} (ha : ContDiff ℝ 1 act) {eps : ℝ} (heps : 0 < eps)
    (X_ctx : Fin nSrc → Fin d_in → ℝ) (g_noise : Fin n → ℝ) (τ : ℝ)
    (hnondeg :
      let rollout := seqTransformerParamRollout (d_model := d_model) (d_k := d_k) (d_v := d_v)
        (d_ff := d_ff) T.encoder.length T.decoder.length layerIdx headIdx act eps X_ctx
        g_noise τ
      let W_Q := extractSeqTransformerQ T layerIdx headIdx
      let W_K := extractSeqTransformerK T layerIdx headIdx
      let θ_rest := extractSeqTransformerRest T layerIdx headIdx
      rolloutJacobianMat (fun u ↦ rollout (packQKRestParams u W_K θ_rest)) W_Q ≠ 0 ∨
      rolloutJacobianMat (fun v ↦ rollout (packQKRestParams W_Q v θ_rest)) W_K ≠ 0) :
    (∀ {c : ℝ}, 0 < c →
      (∀ Y : Fin n → Fin 1 → ℝ,
        (rescaleSequenceTransformerDecoderSelfAttn layerIdx.1 headIdx c T).eval
          act eps X_ctx Y = T.eval act eps X_ctx Y) ∧
      autoregressiveRollout (rescaleSequenceTransformerDecoderSelfAttn layerIdx.1 headIdx c T)
        act eps X_ctx g_noise τ = autoregressiveRollout T act eps X_ctx g_noise τ) ∧
    (let rollout := seqTransformerParamRollout (d_model := d_model) (d_k := d_k) (d_v := d_v)
       (d_ff := d_ff) T.encoder.length T.decoder.length layerIdx headIdx act eps X_ctx g_noise τ
     let W_Q := extractSeqTransformerQ T layerIdx headIdx
     let W_K := extractSeqTransformerK T layerIdx headIdx
     let θ_rest := extractSeqTransformerRest T layerIdx headIdx
     ∃ c : ℝ, 0 < c ∧ c ≠ 1 ∧
       let θ := packQKRestParams W_Q W_K θ_rest
       let θc := rescaleQKRestParams c W_Q W_K θ_rest
       rollout θc = rollout θ ∧
       inducedKernelMat (rolloutJacobianMat rollout θc) ≠
         inducedKernelMat (rolloutJacobianMat rollout θ) ∧
       ∃ (Q_dist : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (C : ℝ) (g : Fin n → ℝ)
         (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k +
           qkAffineDim d_model d_k) + seqRestDim d_in 1 d_model h d_k d_v d_ff nSrc n
           T.encoder.length T.decoder.length layerIdx headIdx)))
         (grad₁ grad₂ : EuclideanSpace ℝ (Fin ((qkAffineDim d_model d_k +
           qkAffineDim d_model d_k) + seqRestDim d_in 1 d_model h d_k d_v d_ff nSrc n
           T.encoder.length T.decoder.length layerIdx headIdx))),
         (∀ i, 0 < w i) ∧ 0 < C ∧
         HasDerivAt γ₁ grad₁ 0 ∧ γ₁ 0 = θ ∧
         HasGradientAt ((fun y : EuclideanSpace ℝ (Fin n) ↦
           penalizedBQIPObj Q_dist (Matrix.of fun (_ : Fin 1) j ↦ w j) (fun _ ↦ C) 1 y.ofLp) ∘
           rollout) grad₁ θ ∧
         HasDerivAt γ₂ grad₂ 0 ∧ γ₂ 0 = θc ∧
         HasGradientAt ((fun y : EuclideanSpace ℝ (Fin n) ↦
           penalizedBQIPObj Q_dist (Matrix.of fun (_ : Fin 1) j ↦ w j) (fun _ ↦ C) 1 y.ofLp) ∘
           rollout) grad₂ θc ∧
         (∀ lam : ℝ,
           HasGradientAt
             (fun y : EuclideanSpace ℝ (Fin n) ↦
               penalizedBQIPObj Q_dist (Matrix.of fun (_ : Fin 1) j ↦ w j) (fun _ ↦ C) lam y.ofLp)
             (WithLp.toLp 2 g) (rollout θ)) ∧
         HasDerivAt (fun s ↦ (rollout (γ₁ s)).ofLp)
           (inducedKernelMat (rolloutJacobianMat rollout θ) *ᵥ g) 0 ∧
         HasDerivAt (fun s ↦ (rollout (γ₂ s)).ofLp)
           (inducedKernelMat (rolloutJacobianMat rollout θc) *ᵥ g) 0 ∧
         inducedKernelMat (rolloutJacobianMat rollout θ) *ᵥ g ≠
           inducedKernelMat (rolloutJacobianMat rollout θc) *ᵥ g) := by
  refine ⟨fun {c} hc ↦ ⟨fun Y ↦
      rescaleSequenceTransformerDecoderSelfAttn_eval_eq layerIdx.1 headIdx hc.ne' T act eps
        X_ctx Y,
      autoregressiveRollout_rescale_eq layerIdx.1 headIdx hc.ne' T act eps X_ctx g_noise τ⟩, ?_⟩
  let rollout := seqTransformerParamRollout (d_model := d_model) (d_k := d_k) (d_v := d_v)
    (d_ff := d_ff) T.encoder.length T.decoder.length layerIdx headIdx act eps X_ctx g_noise τ
  let W_Q := extractSeqTransformerQ T layerIdx headIdx
  let W_K := extractSeqTransformerK T layerIdx headIdx
  let θ_rest := extractSeqTransformerRest T layerIdx headIdx
  have hinv : ∀ {c : ℝ}, 0 < c → ∀ u v w,
      rollout (rescaleQKRestParams c u v w) = rollout (packQKRestParams u v w) := by
    intro c hc u v w
    apply WithLp.ofLp_injective
    ext i
    simp only [rollout, seqTransformerParamRollout_def, WithLp.ofLp_toLp,
      seqTransformerOfQKRest_rescale_eq]
    exact congrFun (autoregressiveRollout_rescale_eq layerIdx.1 headIdx hc.ne'
      (seqTransformerOfQKRest T.encoder.length T.decoder.length layerIdx headIdx
        (packQKRestParams u v w)) act eps X_ctx g_noise τ) i
  have hdiff : ∀ {c : ℝ}, 0 < c →
      DifferentiableAt ℝ rollout (rescaleQKRestParams c W_Q W_K θ_rest) := fun _ ↦
    (contDiff_seqTransformerParamRollout (d_model := d_model) (d_k := d_k) (d_v := d_v)
      (d_ff := d_ff) T.encoder.length T.decoder.length layerIdx headIdx ha
      heps X_ctx g_noise τ).differentiable one_ne_zero _
  have hbox : ∀ i : Fin n, (rollout (packQKRestParams W_Q W_K θ_rest)).ofLp i ∈ Ioo (0 : ℝ) 1 := by
    intro i
    dsimp only [rollout]
    rw [seqTransformerParamRollout_def, WithLp.ofLp_toLp]
    exact autoregressiveRollout_mem_Ioo _ _ _ _ _ _ i
  exact path_dependent_conclusion_of_rollout hn hinv hdiff hnondeg hbox

/-- **Bias-Free Matrix Specialization of Universal Theorem 3**:
For any causal `SequenceTransformer` whose rescaled head `(layerIdx, headIdx)` has bias-free query
and key projections `wq.bias = 0` and `wk.bias = 0`, Theorem 3 holds with `(W_Q, W_K)` ranged
directly over the weight matrices `qkMatDim d_model d_k` ($W_Q^{(c)} = c W_Q$,
$W_K^{(c)} = c^{-1} W_K$). -/
theorem path_dependent_induced_geometry_of_zeroBias
    {d_in d_model h d_k d_v d_ff nSrc n : ℕ} (hn : 0 < n)
    (T : SequenceTransformer d_in 1 d_model h d_k d_v d_ff nSrc n)
    (layerIdx : Fin T.decoder.length) (headIdx : Fin h)
    (hwq_bias : ((T.decoder[layerIdx.1]'layerIdx.2).selfAttn.heads headIdx).wq.bias = 0)
    (hwk_bias : ((T.decoder[layerIdx.1]'layerIdx.2).selfAttn.heads headIdx).wk.bias = 0)
    {act : ℝ → ℝ} (ha : ContDiff ℝ 1 act) {eps : ℝ} (heps : 0 < eps)
    (X_ctx : Fin nSrc → Fin d_in → ℝ) (g_noise : Fin n → ℝ) (τ : ℝ)
    (hnondeg :
      let rollout := seqTransformerMatParamRollout (d_model := d_model) (d_k := d_k)
        (d_v := d_v) (d_ff := d_ff) T.encoder.length T.decoder.length layerIdx
        headIdx act eps X_ctx g_noise τ
      let M_Q := extractSeqTransformerQMat T layerIdx headIdx
      let M_K := extractSeqTransformerKMat T layerIdx headIdx
      let θ_rest := extractSeqTransformerRest T layerIdx headIdx
      rolloutJacobianMat (fun u ↦ rollout (packQKRestParams u M_K θ_rest)) M_Q ≠ 0 ∨
      rolloutJacobianMat (fun v ↦ rollout (packQKRestParams M_Q v θ_rest)) M_K ≠ 0) :
    let rollout := seqTransformerMatParamRollout (d_model := d_model) (d_k := d_k) (d_v := d_v)
      (d_ff := d_ff) T.encoder.length T.decoder.length layerIdx headIdx act eps X_ctx g_noise τ
    let M_Q := extractSeqTransformerQMat T layerIdx headIdx
    let M_K := extractSeqTransformerKMat T layerIdx headIdx
    let θ_rest := extractSeqTransformerRest T layerIdx headIdx
    seqTransformerOfQKMatRest T.encoder.length T.decoder.length layerIdx headIdx
        (packQKRestParams M_Q M_K θ_rest) = T ∧
    (∀ {c : ℝ}, 0 < c →
      (∀ Y : Fin n → Fin 1 → ℝ,
        (rescaleSequenceTransformerDecoderSelfAttn layerIdx.1 headIdx c T).eval
          act eps X_ctx Y = T.eval act eps X_ctx Y) ∧
      autoregressiveRollout (rescaleSequenceTransformerDecoderSelfAttn layerIdx.1 headIdx c T)
        act eps X_ctx g_noise τ = autoregressiveRollout T act eps X_ctx g_noise τ) ∧
    (∃ c : ℝ, 0 < c ∧ c ≠ 1 ∧
      let θ := packQKRestParams M_Q M_K θ_rest
      let θc := rescaleQKRestParams c M_Q M_K θ_rest
      rollout θc = rollout θ ∧
      inducedKernelMat (rolloutJacobianMat rollout θc) ≠
        inducedKernelMat (rolloutJacobianMat rollout θ) ∧
      ∃ (Q_dist : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (C : ℝ) (g : Fin n → ℝ)
        (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin ((qkMatDim d_model d_k +
          qkMatDim d_model d_k) + seqRestDim d_in 1 d_model h d_k d_v d_ff nSrc n
          T.encoder.length T.decoder.length layerIdx headIdx)))
        (grad₁ grad₂ : EuclideanSpace ℝ (Fin ((qkMatDim d_model d_k +
          qkMatDim d_model d_k) + seqRestDim d_in 1 d_model h d_k d_v d_ff nSrc n
          T.encoder.length T.decoder.length layerIdx headIdx))),
        (∀ i, 0 < w i) ∧ 0 < C ∧
        HasDerivAt γ₁ grad₁ 0 ∧ γ₁ 0 = θ ∧
        HasGradientAt ((fun y : EuclideanSpace ℝ (Fin n) ↦
          penalizedBQIPObj Q_dist (Matrix.of fun (_ : Fin 1) j ↦ w j) (fun _ ↦ C) 1 y.ofLp) ∘
          rollout) grad₁ θ ∧
        HasDerivAt γ₂ grad₂ 0 ∧ γ₂ 0 = θc ∧
        HasGradientAt ((fun y : EuclideanSpace ℝ (Fin n) ↦
          penalizedBQIPObj Q_dist (Matrix.of fun (_ : Fin 1) j ↦ w j) (fun _ ↦ C) 1 y.ofLp) ∘
          rollout) grad₂ θc ∧
        (∀ lam : ℝ,
          HasGradientAt
            (fun y : EuclideanSpace ℝ (Fin n) ↦
              penalizedBQIPObj Q_dist (Matrix.of fun (_ : Fin 1) j ↦ w j) (fun _ ↦ C) lam y.ofLp)
            (WithLp.toLp 2 g) (rollout θ)) ∧
        HasDerivAt (fun s ↦ (rollout (γ₁ s)).ofLp)
          (inducedKernelMat (rolloutJacobianMat rollout θ) *ᵥ g) 0 ∧
        HasDerivAt (fun s ↦ (rollout (γ₂ s)).ofLp)
          (inducedKernelMat (rolloutJacobianMat rollout θc) *ᵥ g) 0 ∧
        inducedKernelMat (rolloutJacobianMat rollout θ) *ᵥ g ≠
          inducedKernelMat (rolloutJacobianMat rollout θc) *ᵥ g) := by
  refine ⟨seqTransformerOfQKMatRest_extract_eq T layerIdx headIdx hwq_bias hwk_bias,
    fun {c} hc ↦ ⟨fun Y ↦
        rescaleSequenceTransformerDecoderSelfAttn_eval_eq layerIdx.1 headIdx hc.ne' T act eps
          X_ctx Y,
      autoregressiveRollout_rescale_eq layerIdx.1 headIdx hc.ne' T act eps X_ctx g_noise τ⟩, ?_⟩
  let rollout := seqTransformerMatParamRollout (d_model := d_model) (d_k := d_k) (d_v := d_v)
    (d_ff := d_ff) T.encoder.length T.decoder.length layerIdx headIdx act eps X_ctx g_noise τ
  let M_Q := extractSeqTransformerQMat T layerIdx headIdx
  let M_K := extractSeqTransformerKMat T layerIdx headIdx
  let θ_rest := extractSeqTransformerRest T layerIdx headIdx
  have hinv : ∀ {c : ℝ}, 0 < c → ∀ u v w,
      rollout (rescaleQKRestParams c u v w) = rollout (packQKRestParams u v w) := by
    intro c hc u v w
    apply WithLp.ofLp_injective
    ext i
    simp only [rollout, seqTransformerMatParamRollout_def, WithLp.ofLp_toLp,
      seqTransformerOfQKMatRest_rescale_eq]
    exact congrFun (autoregressiveRollout_rescale_eq layerIdx.1 headIdx hc.ne'
      (seqTransformerOfQKMatRest T.encoder.length T.decoder.length layerIdx headIdx
        (packQKRestParams u v w)) act eps X_ctx g_noise τ) i
  have hdiff : ∀ {c : ℝ}, 0 < c →
      DifferentiableAt ℝ rollout (rescaleQKRestParams c M_Q M_K θ_rest) := fun _ ↦
    (contDiff_seqTransformerMatParamRollout (d_model := d_model) (d_k := d_k) (d_v := d_v)
      (d_ff := d_ff) T.encoder.length T.decoder.length layerIdx headIdx ha
      heps X_ctx g_noise τ).differentiable one_ne_zero _
  have hbox : ∀ i : Fin n, (rollout (packQKRestParams M_Q M_K θ_rest)).ofLp i ∈ Ioo (0 : ℝ) 1 := by
    intro i
    dsimp only [rollout]
    rw [seqTransformerMatParamRollout_def, WithLp.ofLp_toLp]
    exact autoregressiveRollout_mem_Ioo _ _ _ _ _ _ i
  exact path_dependent_conclusion_of_rollout hn hinv hdiff hnondeg hbox

end UniversalTheorem3

end Papers.arxiv_2610_02528
