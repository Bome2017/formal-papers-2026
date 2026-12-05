module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Berthier, Loucas Pillaud-Vivien,
   "Incremental Learning in Mirror Flows", arXiv:2606.23198, https://arxiv.org/abs/2606.23198.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2606_23198.ConvexPrelims
public import Papers.arxiv_2606_23198.LimitingMirrorFlow
public import Papers.arxiv_2606_23198.MatrixCone
public import Papers.arxiv_2606_23198.MirrorFlow
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.SpecialFunctions.Exp.DividedDifference

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Matrix.Exponential.Derivative
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Matrix-Cone Limiting Mirror Flow, Low-Rank Bias, and Matrix Factorization Non-Equivalence

This module formalizes under standard Lean axioms Section 4.2 and Appendix C.2 of Berthier and
Pillaud-Vivien (`arXiv:2606.23198`) on the canonical symmetric Frobenius matrix Hilbert space
`SymmMatrix d := Matrix.SymmFrobenius (Fin d)` and semidefinite proper cone
`ProperCone.psdCone (Fin d)`: support geometry, low-rank complementarity, smooth and limiting
matrix mirror flows on `𝓢_+^d`, and non-equivalence with Frobenius matrix factorization gradient
flow.

## Main declarations

* `supportFun_psdCone`, `effDom_supportFun_psdCone`, `affineSpan_nsdCone`,
  `intrinsicInterior_nsdCone`: support function `σ_{𝓢_+^d} = ι_{𝓢_-^d}`, affine span, and
  relative interior `ndCone d` (in `Papers.arxiv_2606_23198`).
* `subdiff_indicatorFun_nsdCone_eq_inner_zero`, `subdiff_indicatorFun_nsdCone_eq_mul_zero`,
  `subdiff_indicatorFun_nsdCone_eq_range_le_ker`, `rank_le_finrank_ker_of_mem_subdiff_nsdCone`:
  complementarity and low-rank optimality `rank X ≤ dim ker W`.
* `matrixConeDual`, `matrixConePrimal`, `isSmoothMirrorFlowWithPrimal_matrixCone`,
  `matrixCone_limiting_mirrorFlow`, `matrixCone_limiting_mirrorFlow_identity_exists`: smooth and
  limiting matrix mirror flows from `X₀^ε = ε I_d`.
* `symmExpDeriv`, `hasFDerivAt_symmExp`, `toMatrix_symmExpDeriv_diagonal`, `symmGram`,
  `matrixFactorizationGrad`, `hasGradientAt_quadLoss_symmGram`, `hasFDerivAt_quadLoss_symmGram`,
  `matrixFactorizationInducedVelocity`, `vonNeumannPrimalVelocity`,
  `hasDerivAt_mul_transpose_of_matrixFactorization`, `hasDerivAt_vonNeumannPrimal`,
  `matrixFactorizationInducedVelocity_smul_symmIdentity`,
  `exists_vonNeumannMirrorFlow_ne_matrixFactorization`: Fréchet derivative of `symmExp`, Frobenius
  gradient of `U ↦ ℓ(U Uᵀ)`, primal ODEs, factor-`4` isotropic scaling, and `d = 2`
  non-equivalence.

## Source correspondence

Read against `mirror-flows.tex` (`arXiv:2606.23198`):
* `\label{subsec:matrix}` (Section 4.2.1, lines 480–518) and Section 4.2.2 (lines 530–534).
* `\label{app:MMcomp}` (Appendix C.2, lines 1265–1341).

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Function Matrix MeasureTheory Metric NormedSpace Set Topology
open scoped ENNReal Gradient InnerProductSpace MatrixOrder NNReal Pointwise

namespace Papers.arxiv_2606_23198

/-! ### Section 1: Support function, affine hull, and relative interior on `𝓢^d` -/
section SupportAndGeometry

/-- The support function of `psdCone d` is the indicator of `nsdCone d`. -/
@[simp] theorem supportFun_psdCone (d : ℕ) : supportFun (psdCone d) = indicatorFun (nsdCone d) := by
  ext W; rw [supportFun_apply]
  by_cases hW : W ∈ nsdCone d
  · rw [indicatorFun_of_mem hW]
    refine le_antisymm (iSup₂_le fun X hX ↦ ?_)
      (by simpa using le_biSup (fun X ↦ (⟪W, X⟫_ℝ : EReal)) (zero_mem_psdCone d))
    rw [real_inner_comm, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact ProperCone.mem_polar_iff.1 hW X hX
  · rw [indicatorFun_of_notMem hW]
    have hnot : ∃ X ∈ ProperCone.psdCone (Fin d), 0 < ⟪X, W⟫_ℝ := by
      by_contra! hall
      exact hW (ProperCone.mem_polar_iff.2 hall)
    obtain ⟨X, hX, hpos⟩ := hnot
    by_contra hne
    set S : EReal := ⨆ Y ∈ psdCone d, (⟪W, Y⟫_ℝ : EReal)
    have h0 : (0 : EReal) ≤ S := by
      simpa [S] using le_biSup (fun Y ↦ (⟪W, Y⟫_ℝ : EReal)) (zero_mem_psdCone d)
    have hS_eq : S = (S.toReal : EReal) :=
      (EReal.coe_toReal hne (ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) h0)).symm
    let t : ℝ := max 0 ((S.toReal + 1) / ⟪X, W⟫_ℝ)
    have ht_mem : t • X ∈ psdCone d :=
      mem_psdCone_iff.2 ((mem_psdCone_iff.1 hX).smul (le_max_left _ _))
    have hle : (⟪W, t • X⟫_ℝ : EReal) ≤ S :=
      le_biSup (fun Y ↦ (⟪W, Y⟫_ℝ : EReal)) ht_mem
    rw [hS_eq, real_inner_smul_right, real_inner_comm X W, EReal.coe_le_coe_iff] at hle
    have hmul : ((S.toReal + 1) / ⟪X, W⟫_ℝ) * ⟪X, W⟫_ℝ ≤ t * ⟪X, W⟫_ℝ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le
    rw [div_mul_cancel₀ _ hpos.ne'] at hmul
    linarith

/-- The effective domain of `supportFun (psdCone d)` is `nsdCone d`. -/
theorem effDom_supportFun_psdCone (d : ℕ) :
    effDom (supportFun (psdCone d)) = nsdCone d := by
  rw [supportFun_psdCone, effDom_indicatorFun]

/-- The affine span of `nsdCone d` is the entire symmetric matrix space `SymmMatrix d`. -/
@[simp] theorem affineSpan_nsdCone (d : ℕ) : affineSpan ℝ (nsdCone d) = ⊤ := by
  have htop : affineSpan ℝ (ndCone d) = ⊤ :=
    (isOpen_ndCone d).affineSpan_eq_top ⟨-symmIdentity d, neg_symmIdentity_mem_ndCone d⟩
  exact top_unique (htop ▸ affineSpan_mono ℝ (ndCone_subset_nsdCone d))

/-- The relative interior of `nsdCone d` is the negative definite cone `ndCone d`. -/
@[simp] theorem intrinsicInterior_nsdCone (d : ℕ) :
    intrinsicInterior ℝ (nsdCone d) = ndCone d := by
  ext W
  rw [TauCeti.mem_intrinsicInterior_iff_eventually]
  have hmem : ∀ Y : SymmMatrix d, Y ∈ affineSpan ℝ (nsdCone d) := fun Y ↦ by
    rw [affineSpan_nsdCone]; trivial
  simp only [hmem, true_imp_iff, true_and]
  exact mem_interior_iff_mem_nhds.symm

end SupportAndGeometry

/-! ### Section 2: Low-rank complementarity and subdifferential characterizations -/
section LowRankSubdifferential

/-- Outside `nsdCone d`, the subdifferential of `indicatorFun (nsdCone d)` is empty. -/
theorem subdiff_indicatorFun_nsdCone_of_notMem {d : ℕ} {W : SymmMatrix d} (hW : W ∉ nsdCone d) :
    subdiff (indicatorFun (nsdCone d)) W = ∅ := by
  ext X; simp [mem_subdiff_iff, indicatorFun_of_notMem hW]

/-- Complementarity characterization of `subdiff (indicatorFun (nsdCone d)) W` on `nsdCone d`. -/
theorem subdiff_indicatorFun_nsdCone_eq_inner_zero {d : ℕ} {W : SymmMatrix d} (hW : W ∈ nsdCone d) :
    subdiff (indicatorFun (nsdCone d)) W = {X ∈ psdCone d | ⟪X, W⟫_ℝ = 0} := by
  ext X; rw [mem_subdiff_iff, indicatorFun_of_mem hW, Set.mem_sep_iff]; constructor
  · rintro ⟨-, -, h⟩
    have hX_psd : X ∈ psdCone d := by
      refine ProperCone.mem_psdCone_iff_forall_inner_nonneg.2 fun B hB ↦ ?_
      have hnegB : -B ∈ (ProperCone.psdCone (Fin d)).polar :=
        ProperCone.mem_polar_psdCone_iff.2 (by simpa using hB)
      have hWB : W - B ∈ nsdCone d := by
        rw [sub_eq_add_neg]
        exact (ProperCone.psdCone (Fin d)).polar.add_mem hW hnegB
      have hsub := h (W - B)
      rw [zero_add, indicatorFun_of_mem hWB, sub_sub_cancel_left, inner_neg_right,
        ← EReal.coe_zero, EReal.coe_le_coe_iff, neg_nonpos] at hsub
      exact hsub
    have h0 := h 0
    rw [zero_add, indicatorFun_of_mem (zero_mem_nsdCone d), zero_sub, inner_neg_right,
      ← EReal.coe_zero, EReal.coe_le_coe_iff, neg_nonpos] at h0
    exact ⟨hX_psd, le_antisymm (ProperCone.mem_polar_iff.1 hW X hX_psd) h0⟩
  · rintro ⟨hX_psd, hXW0⟩
    refine ⟨EReal.zero_ne_bot, EReal.zero_ne_top, fun Y ↦ ?_⟩
    rw [zero_add]
    by_cases hY : Y ∈ nsdCone d
    · rw [indicatorFun_of_mem hY, inner_sub_right, hXW0, sub_zero, ← EReal.coe_zero,
        EReal.coe_le_coe_iff]
      exact ProperCone.mem_polar_iff.1 hY X hX_psd
    · rw [indicatorFun_of_notMem hY]; exact le_top

/-- The subdifferential domain of `indicatorFun (nsdCone d)` is `nsdCone d`. -/
@[simp] theorem subdiffDom_indicatorFun_nsdCone (d : ℕ) :
    subdiffDom (indicatorFun (nsdCone d)) = nsdCone d := by
  ext W; by_cases hW : W ∈ nsdCone d
  · rw [mem_subdiffDom_iff, subdiff_indicatorFun_nsdCone_eq_inner_zero hW]
    exact ⟨fun _ ↦ hW, fun _ ↦ ⟨0, zero_mem_psdCone d, by simp⟩⟩
  · rw [mem_subdiffDom_iff, subdiff_indicatorFun_nsdCone_of_notMem hW]; simp [hW]

/-- The subdifferential domain of `supportFun (psdCone d)` is `nsdCone d`. -/
theorem subdiffDom_supportFun_psdCone (d : ℕ) :
    subdiffDom (supportFun (psdCone d)) = nsdCone d := by
  rw [supportFun_psdCone, subdiffDom_indicatorFun_nsdCone]

/-- Trace orthogonality on `psdCone d × nsdCone d` holds iff `X.toMatrix * W.toMatrix = 0`. -/
theorem inner_eq_zero_iff_mul_eq_zero {d : ℕ} {X W : SymmMatrix d}
    (hX : X ∈ psdCone d) (hW : W ∈ nsdCone d) : ⟪X, W⟫_ℝ = 0 ↔ X.toMatrix * W.toMatrix = 0 := by
  have hnegW : -W ∈ ProperCone.psdCone (Fin d) := ProperCone.mem_polar_psdCone_iff.1 hW
  rw [← neg_eq_zero (a := ⟪X, W⟫_ℝ), ← inner_neg_right,
    ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hX hnegW, map_neg, Matrix.mul_neg,
    neg_eq_zero]

/-- For symmetric matrices `X, W : SymmMatrix d`, `X.toMatrix * W.toMatrix = 0` iff
`W.toMatrix * X.toMatrix = 0`. -/
theorem symmMatrix_mul_eq_zero_comm {d : ℕ} {X W : SymmMatrix d} :
    X.toMatrix * W.toMatrix = 0 ↔ W.toMatrix * X.toMatrix = 0 :=
  X.toMatrix_mul_eq_zero_comm W

/-- Matrix-product characterization of `subdiff (indicatorFun (nsdCone d)) W`. -/
theorem subdiff_indicatorFun_nsdCone_eq_mul_zero {d : ℕ} {W : SymmMatrix d} (hW : W ∈ nsdCone d) :
    subdiff (indicatorFun (nsdCone d)) W = {X ∈ psdCone d | X.toMatrix * W.toMatrix = 0} := by
  rw [subdiff_indicatorFun_nsdCone_eq_inner_zero hW]
  ext X; exact and_congr_right fun hX ↦ inner_eq_zero_iff_mul_eq_zero hX hW

/-- For symmetric `X, W`, `X.toMatrix * W.toMatrix = 0` iff
`range X.toMatrix.mulVecLin ≤ ker W.toMatrix.mulVecLin`. -/
theorem mul_eq_zero_iff_range_le_ker {d : ℕ} {X W : SymmMatrix d} :
    X.toMatrix * W.toMatrix = 0 ↔
      LinearMap.range X.toMatrix.mulVecLin ≤ LinearMap.ker W.toMatrix.mulVecLin := by
  rw [symmMatrix_mul_eq_zero_comm]; constructor
  · rintro hWX _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hWX,
      Matrix.mulVecLin_zero, LinearMap.zero_apply]
  · intro hle; ext i j
    have hker := LinearMap.mem_ker.1 (hle ⟨Pi.single j 1, rfl⟩)
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] at hker
    simpa [Matrix.mulVec_single, mul_one] using congrFun hker i

/-- Subspace-inclusion characterization of `subdiff (indicatorFun (nsdCone d)) W`. -/
theorem subdiff_indicatorFun_nsdCone_eq_range_le_ker {d : ℕ} {W : SymmMatrix d}
    (hW : W ∈ nsdCone d) : subdiff (indicatorFun (nsdCone d)) W =
      {X ∈ psdCone d |
        LinearMap.range X.toMatrix.mulVecLin ≤ LinearMap.ker W.toMatrix.mulVecLin} := by
  rw [subdiff_indicatorFun_nsdCone_eq_mul_zero hW]
  ext X; exact and_congr_right fun _ ↦ mul_eq_zero_iff_range_le_ker

/-- **Low-rank bias on the positive semidefinite cone:** every primal matrix
`X ∈ subdiff (indicatorFun (nsdCone d)) W` satisfies `rank X ≤ dim ker W`. -/
theorem rank_le_finrank_ker_of_mem_subdiff_nsdCone {d : ℕ} {W X : SymmMatrix d}
    (hX : X ∈ subdiff (indicatorFun (nsdCone d)) W) :
    X.toMatrix.rank ≤ Module.finrank ℝ (LinearMap.ker W.toMatrix.mulVecLin) := by
  have hW : W ∈ nsdCone d :=
    effDom_indicatorFun (nsdCone d) ▸ subdiffDom_subset_effDom _ (mem_subdiffDom_iff.2 ⟨X, hX⟩)
  rw [subdiff_indicatorFun_nsdCone_eq_range_le_ker hW] at hX
  exact Submodule.finrank_mono hX.2

end LowRankSubdifferential

/-! ### Section 3: Smooth matrix mirror flow and limiting dynamics on `𝓢_+^d` -/
section MatrixLimitingDynamics

section SymmExpFDerivAux

open scoped Matrix.Norms.L2Operator

private noncomputable def transposeCLM_l2 (d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose, map_add' := Matrix.transpose_add
      map_smul' := Matrix.transpose_smul }

private noncomputable def symmetrizeCLM_l2 (d : ℕ) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] SymmMatrix d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ Matrix.SymmFrobenius.ofIsSymm ((1 / 2 : ℝ) • (A + Aᵀ)) (by
        change ((1 / 2 : ℝ) • (A + Aᵀ))ᵀ = (1 / 2 : ℝ) • (A + Aᵀ)
        rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm])
      map_add' := fun A B ↦ symmMatrix_ext (Matrix.ext fun i j ↦ by
        simp [Matrix.add_apply, Matrix.smul_apply]; ring)
      map_smul' := fun r A ↦ symmMatrix_ext (Matrix.ext fun i j ↦ by
        simp [Matrix.add_apply, Matrix.smul_apply]; ring) }

private lemma toMatrix_symmetrizeCLM_l2_of_isSymm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) : (symmetrizeCLM_l2 d A).toMatrix = A := by
  change (1 / 2 : ℝ) • (A + Aᵀ) = A
  rw [hA.eq, ← two_smul ℝ A, smul_smul]; norm_num

private lemma symmetrizeCLM_l2_toMatrix {d : ℕ} (A : SymmMatrix d) :
    symmetrizeCLM_l2 d A.toMatrix = A :=
  symmMatrix_ext (toMatrix_symmetrizeCLM_l2_of_isSymm A.isSymm_toMatrix)

private lemma expFDeriv_isSymm_l2 {d : ℕ} (W H : SymmMatrix d) :
    let _ : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.l2OpNormedAlgebraReal
    (TauCeti.expFDeriv ℝ W.toMatrix H.toMatrix).IsSymm := by
  let _ : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℝ) := TauCeti.normedAlgebraRatOfReal
  have hline : HasDerivAt (fun t : ℝ ↦ W.toMatrix + t • H.toMatrix) H.toMatrix 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const H.toMatrix).const_add W.toMatrix
  have hf_exp : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (W.toMatrix + t • H.toMatrix))
      (TauCeti.expFDeriv ℝ W.toMatrix H.toMatrix) 0 := by
    simpa only [Function.comp_def, zero_smul, add_zero] using
      (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) W.toMatrix).comp_hasDerivAt_of_eq 0 hline (by simp)
  have htr1 : HasDerivAt (fun t : ℝ ↦ (NormedSpace.exp (W.toMatrix + t • H.toMatrix))ᵀ)
      (TauCeti.expFDeriv ℝ W.toMatrix H.toMatrix)ᵀ 0 :=
    (transposeCLM_l2 d).hasFDerivAt.comp_hasDerivAt 0 hf_exp
  have htr_eq : (fun t : ℝ ↦ (NormedSpace.exp (W.toMatrix + t • H.toMatrix))ᵀ) =
      fun t : ℝ ↦ NormedSpace.exp (W.toMatrix + t • H.toMatrix) := by
    ext t i j
    rw [← Matrix.exp_transpose, Matrix.transpose_add, Matrix.transpose_smul,
      W.transpose_toMatrix, H.transpose_toMatrix]
  rw [htr_eq] at htr1
  exact (hf_exp.unique htr1).symm

private noncomputable def symmExpDeriv_aux {d : ℕ} (W : SymmMatrix d) :
    SymmMatrix d →L[ℝ] SymmMatrix d :=
  let _ : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.l2OpNormedAlgebraReal
  let inc : SymmMatrix d →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.SymmFrobenius.toMatrix
        map_add' := map_add _
        map_smul' := map_smul _ }
  ((symmetrizeCLM_l2 d).comp (TauCeti.expFDeriv ℝ W.toMatrix)).comp inc

private lemma hasFDerivAt_symmExp_aux {d : ℕ} (W : SymmMatrix d) :
    HasFDerivAt (symmExp (d := d)) (symmExpDeriv_aux W) W := by
  let _ : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℝ) := TauCeti.normedAlgebraRatOfReal
  let inc : SymmMatrix d →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.SymmFrobenius.toMatrix
        map_add' := map_add _
        map_smul' := map_smul _ }
  have hexp := ((symmetrizeCLM_l2 d).hasFDerivAt.comp W.toMatrix
    (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) W.toMatrix)).comp W inc.hasFDerivAt
  refine hexp.congr_of_eventuallyEq (Eventually.of_forall fun V ↦ ?_)
  change symmExp V = symmetrizeCLM_l2 d (NormedSpace.exp V.toMatrix)
  rw [← toMatrix_symmExp V, symmetrizeCLM_l2_toMatrix]

private lemma toMatrix_symmExpDeriv_aux_diagonal {d : ℕ} (v : Fin d → ℝ) {W : SymmMatrix d}
    (hW : W.toMatrix = Matrix.diagonal v) (H : SymmMatrix d) :
    (symmExpDeriv_aux W H).toMatrix =
      Matrix.of (fun i j ↦ dslope Real.exp (v i) (v j) * H.toMatrix i j) := by
  let _ : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.l2OpNormedAlgebraReal
  have hsym := expFDeriv_isSymm_l2 W H
  change (symmetrizeCLM_l2 d (TauCeti.expFDeriv ℝ W.toMatrix H.toMatrix)).toMatrix = _
  rw [toMatrix_symmetrizeCLM_l2_of_isSymm hsym]
  have hexp_d := Matrix.expFDeriv_diagonal (𝕜 := ℝ) v H.toMatrix
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hexp_d
  rw [hW, hexp_d]

private lemma continuous_symmExp (d : ℕ) : Continuous (symmExp : SymmMatrix d → SymmMatrix d) :=
  Differentiable.continuous fun W ↦ (hasFDerivAt_symmExp_aux W).differentiableAt

end SymmExpFDerivAux

/-- Canonical smooth dual mirror-flow trajectory on `SymmMatrix d` for `vonNeumannPotential d`. -/
noncomputable def matrixConeDual {d : ℕ} (M : SymmMatrix d →ₗ[ℝ] SymmMatrix d)
    (q w₀ : SymmMatrix d) (t : ℝ) : SymmMatrix d :=
  if 0 ≤ t then mirrorFlowTrajectory (vonNeumannPotential d) M q w₀ t
  else w₀ - t • gradQuadLoss M q (symmExp w₀)

/-- Definitional formula of `matrixConeDual`. -/
theorem matrixConeDual_def {d : ℕ} (M : SymmMatrix d →ₗ[ℝ] SymmMatrix d) (q w₀ : SymmMatrix d)
    (t : ℝ) : matrixConeDual M q w₀ t = if 0 ≤ t then
      mirrorFlowTrajectory (vonNeumannPotential d) M q w₀ t
      else w₀ - t • gradQuadLoss M q (symmExp w₀) := (rfl)

/-- Canonical strictly positive definite primal trajectory `X(t) = exp(W(t))`. -/
noncomputable def matrixConePrimal {d : ℕ} (M : SymmMatrix d →ₗ[ℝ] SymmMatrix d)
    (q w₀ : SymmMatrix d) (t : ℝ) : SymmMatrix d := symmExp (matrixConeDual M q w₀ t)

/-- Definitional formula of `matrixConePrimal`. -/
theorem matrixConePrimal_def {d : ℕ} (M : SymmMatrix d →ₗ[ℝ] SymmMatrix d) (q w₀ : SymmMatrix d)
    (t : ℝ) : matrixConePrimal M q w₀ t = symmExp (matrixConeDual M q w₀ t) := (rfl)

/-- Initial value `matrixConeDual M q w₀ 0 = w₀`. -/
@[simp] theorem matrixConeDual_zero {d : ℕ} (M : SymmMatrix d →ₗ[ℝ] SymmMatrix d)
    (q w₀ : SymmMatrix d) : matrixConeDual M q w₀ 0 = w₀ := by simp [matrixConeDual_def]

/-- Initial value `matrixConePrimal M q w₀ 0 = symmExp w₀`. -/
@[simp] theorem matrixConePrimal_zero {d : ℕ} (M : SymmMatrix d →ₗ[ℝ] SymmMatrix d)
    (q w₀ : SymmMatrix d) : matrixConePrimal M q w₀ 0 = symmExp w₀ := by simp [matrixConePrimal_def]

/-- Smoothness and solvability of `(matrixConeDual M q w₀, matrixConePrimal M q w₀)`. -/
theorem isSmoothMirrorFlowWithPrimal_matrixCone {d : ℕ}
    {M : SymmMatrix d →ₗ[ℝ] SymmMatrix d} (hM : IsSymmPSD M) {q : SymmMatrix d}
    (hq : q ∈ LinearMap.range M) (w₀ : SymmMatrix d) :
    (∃ K : ℝ≥0, LipschitzOnWith K (matrixConeDual M q w₀) (Ici 0)) ∧
      matrixConeDual M q w₀ 0 = w₀ ∧
      IsSmoothMirrorFlowWithPrimal (vonNeumannPotential d) M q
        (matrixConeDual M q w₀) (matrixConePrimal M q w₀) ∧
      IsMirrorFlowWithPrimal (vonNeumannPotential d) M q
        (matrixConeDual M q w₀) (matrixConePrimal M q w₀) := by
  have hh := isGammaZero_vonNeumannPotential d
  have hinit := mem_mirrorFlow_init_of_effDom_eq_univ hh (effDom_fenchelConj_vonNeumannPotential d)
    M w₀
  set w_traj := mirrorFlowTrajectory (vonNeumannPotential d) M q w₀
  obtain ⟨K_traj, hLip_traj⟩ : ∃ K : ℝ≥0, LipschitzWith K w_traj :=
    ⟨_, lipschitzWith_mirrorFlowTrajectory hh hM q hinit⟩
  have hw0_traj : w_traj 0 = w₀ := mirrorFlowTrajectory_zero (vonNeumannPotential d) M q w₀
  have hw_eq_Ici : EqOn w_traj (matrixConeDual M q w₀) (Ici 0) := fun t (ht : 0 ≤ t) ↦ by
    simp [matrixConeDual_def, ht, w_traj]
  obtain ⟨_, hx_raw⟩ :=
    (isMirrorFlow_def _ _ _ _).1 (isMirrorFlow_mirrorFlowTrajectory hh hM hq hinit)
  let x_traj : ℝ → SymmMatrix d := fun s ↦ symmExp (w_traj s)
  let rhs : ℝ → SymmMatrix d := fun s ↦ -gradQuadLoss M q (x_traj s)
  have hae_eq : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
      DifferentiableAt ℝ w_traj t ∧ deriv w_traj t = rhs t := by
    rw [isMirrorFlowWithPrimal_def] at hx_raw; filter_upwards [hx_raw] with t ⟨hdw, hderiv, hsub⟩
    have hx_conj := hh.mem_subdiff_iff_mem_subdiff_fenchelConj.1 hsub
    rw [subdiff_fenchelConj_vonNeumannPotential, Set.mem_singleton_iff] at hx_conj
    exact ⟨hdw, by rw [hderiv, hx_conj]⟩
  have hcont_rhs : Continuous rhs := by
    rw [show rhs = fun s ↦ -(M.toContinuousLinearMap (x_traj s) - q) from by ext s; simp [rhs]]
    exact ((M.toContinuousLinearMap.continuous.comp
      ((continuous_symmExp d).comp hLip_traj.continuous)).sub continuous_const).neg
  have hftc : ∀ t ≥ (0 : ℝ), w_traj t = w₀ + ∫ s in (0 : ℝ)..t, rhs s := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp [hw0_traj]
    let z : SymmMatrix d := w_traj t - (w₀ + ∫ s in (0 : ℝ)..t, rhs s)
    let Lz := InnerProductSpace.toDual ℝ (SymmMatrix d) z
    have hgz_lip : LipschitzOnWith (‖z‖₊ * K_traj) (fun s ↦ Lz (w_traj s)) (uIcc 0 t) :=
      LipschitzOnWith.of_dist_le_mul fun s _ r _ ↦ by
        rw [Real.dist_eq, ← map_sub, InnerProductSpace.toDual_apply_apply, NNReal.coe_mul,
          coe_nnNorm, mul_assoc]
        exact (abs_real_inner_le_norm z _).trans (mul_le_mul_of_nonneg_left
          (by simpa [dist_eq_norm] using hLip_traj.dist_le_mul s r) (norm_nonneg z))
    have hae_z : ∀ᵐ s ∂volume, s ∈ uIoc 0 t → deriv (fun r ↦ Lz (w_traj r)) s = Lz (rhs s) := by
      rw [uIoc_of_le ht_pos.le, ← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans Icc_subset_Ici_self) hae_eq] with s ⟨hds, hderiv_s⟩
      exact (Lz.hasFDerivAt.comp_hasDerivAt s hds.hasDerivAt).deriv.trans (congrArg Lz hderiv_s)
    have hint_z := hgz_lip.absolutelyContinuousOnInterval.integral_deriv_eq_sub
    rw [intervalIntegral.integral_congr_ae hae_z, hw0_traj,
      Lz.intervalIntegral_comp_comm (hcont_rhs.intervalIntegrable 0 t)] at hint_z
    have hnorm0 : ‖z‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, show ⟪z, z⟫_ℝ = Lz z from rfl]
      change Lz (w_traj t - (w₀ + ∫ s in (0 : ℝ)..t, rhs s)) = 0
      rw [map_sub, map_add]; linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm0))
  have hsmooth : IsSmoothMirrorFlowWithPrimal (vonNeumannPotential d) M q
      (matrixConeDual M q w₀) (matrixConePrimal M q w₀) := by
    rw [isSmoothMirrorFlowWithPrimal_def]; intro t ht
    have hprim : HasDerivAt (fun r ↦ w₀ + ∫ s in (0 : ℝ)..r, rhs s) (rhs t) t :=
      (intervalIntegral.integral_hasDerivAt_right (hcont_rhs.intervalIntegrable 0 t)
        (hcont_rhs.stronglyMeasurableAtFilter volume (𝓝 t)) hcont_rhs.continuousAt).const_add w₀
    have hdw : HasDerivAt (matrixConeDual M q w₀) (rhs t) t := by
      rcases ht.eq_or_lt with rfl | ht_pos
      · have h_r : HasDerivWithinAt (matrixConeDual M q w₀) (rhs 0) (Ici 0) 0 :=
          hprim.hasDerivWithinAt.congr (fun r (hr : 0 ≤ r) ↦
            (hw_eq_Ici hr).symm.trans (hftc r hr)) (by simp [matrixConeDual_zero])
        have hrhs0 : rhs 0 = -gradQuadLoss M q (symmExp w₀) := by simp [rhs, x_traj, hw0_traj]
        have hlin : HasDerivAt (fun r : ℝ ↦ w₀ + r • rhs 0) (rhs 0) (0 : ℝ) := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (rhs 0)).const_add w₀
        have h_l : HasDerivWithinAt (matrixConeDual M q w₀) (rhs 0) (Iic 0) (0 : ℝ) :=
          hlin.hasDerivWithinAt.congr (fun r (hr : r ≤ 0) ↦ by
            rcases hr.eq_or_lt with rfl | hr_neg
            · simp [matrixConeDual_zero]
            · simp [matrixConeDual_def, not_le.2 hr_neg, hrhs0, sub_eq_add_neg])
            (by simp [matrixConeDual_zero])
        exact hasDerivWithinAt_univ.1 (Iic_union_Ici (a := (0 : ℝ)) ▸ h_l.union h_r)
      · exact hprim.congr_of_eventuallyEq (by
          filter_upwards [isOpen_Ioi.mem_nhds ht_pos] with r (hr : 0 < r)
          exact (hw_eq_Ici hr.le).symm.trans (hftc r hr.le))
    have hgrad :=
      hasGradientAt_vonNeumannPotential_toReal (symmExp_mem_pdCone (matrixConeDual M q w₀ t))
    rw [symmLog_symmExp] at hgrad
    refine ⟨hdw.differentiableAt, ?_, effDom_vonNeumannPotential d ▸ symmExp_mem_psdCone _, hgrad⟩
    rw [hdw.deriv, show matrixConePrimal M q w₀ t = x_traj t by
      simp [matrixConePrimal_def, x_traj, hw_eq_Ici ht]]
  refine ⟨⟨K_traj, LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_⟩,
    matrixConeDual_zero M q w₀, hsmooth,
    hsmooth.isMirrorFlowWithPrimal hh.convex_epigraph hh.ne_bot⟩
  rw [← hw_eq_Ici hs, ← hw_eq_Ici ht]; exact hLip_traj.dist_le_mul s t

/-- `symmExp (r • symmIdentity d) = (Real.exp r) • symmIdentity d`. -/
theorem symmExp_smul_symmIdentity (d : ℕ) (r : ℝ) :
    symmExp (r • symmIdentity d) = Real.exp r • symmIdentity d := by
  refine symmMatrix_ext ?_
  rw [toMatrix_symmExp, map_smul, map_smul, toMatrix_symmIdentity,
    ← Matrix.diagonal_one, ← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  simp [Pi.smul_def, smul_eq_mul, mul_one, Real.exp_eq_exp_ℝ]

/-- Norm of `w₀^ε = (log ε) I_d` for `0 < ε < 1`: `‖(log ε) I_d‖ = √d * log (1 / ε)`. -/
theorem norm_log_smul_symmIdentity (d : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ‖(Real.log ε) • symmIdentity d‖ = Real.sqrt d * Real.log (1 / ε) := by
  rw [norm_smul, norm_symmIdentity, Real.norm_eq_abs, abs_of_neg (Real.log_neg hε0 hε1),
    one_div, Real.log_inv, mul_comm]

/-- Divergence `‖(log ε) • symmIdentity d‖ → +∞` as `ε → 0⁺` when `0 < d`. -/
theorem tendsto_norm_log_smul_symmIdentity {d : ℕ} (hd : 0 < d) :
    Tendsto (fun ε : ℝ ↦ ‖(Real.log ε) • symmIdentity d‖) (𝓝[>] (0 : ℝ)) atTop := by
  rw [show (fun ε : ℝ ↦ ‖(Real.log ε) • symmIdentity d‖) = fun ε ↦ |Real.log ε| * Real.sqrt d by
    ext ε; rw [norm_smul, norm_symmIdentity, Real.norm_eq_abs]]
  exact (tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_mul_const
    (Real.sqrt_pos.2 (Nat.cast_pos.2 hd))

/-- Normalized initialization limit `‖w₀^ε‖⁻¹ • w₀^ε → -(1 / √d) • symmIdentity d`. -/
theorem tendsto_normalized_log_smul_symmIdentity {d : ℕ} (hd : 0 < d) :
    Tendsto (fun ε : ℝ ↦ ‖(Real.log ε) • symmIdentity d‖⁻¹ • ((Real.log ε) • symmIdentity d))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(1 / Real.sqrt d) • symmIdentity d)) := by
  have hsqrt_ne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hd)).ne'
  have hev : (fun ε : ℝ ↦ ‖(Real.log ε) • symmIdentity d‖⁻¹ • ((Real.log ε) • symmIdentity d))
      =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ -(1 / Real.sqrt d) • symmIdentity d := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hlog_neg : Real.log ε < 0 := Real.log_neg hε.1 hε.2
    refine symmMatrix_ext ?_
    simp only [norm_smul, norm_symmIdentity, Real.norm_eq_abs, abs_of_neg hlog_neg,
      map_smul, toMatrix_symmIdentity, smul_smul]
    congr 1; field_simp [hlog_neg.ne, hsqrt_ne]
  exact tendsto_const_nhds.congr' hev.symm

/-- **Limiting mirror-flow dynamics on `𝓢_+^d` from `X₀^ε = ε I_d`:**
unique limiting dual flow initialized at `-(1 / √d) I_d`, uniform dual convergence,
`L²`/`L¹` gradient and loss convergence, and a.e. low-rank optimality `rank ≤ dim ker w̄(s)`. -/
theorem matrixCone_limiting_mirrorFlow {d : ℕ} (hd : 0 < d)
    {M : SymmMatrix d →ₗ[ℝ] SymmMatrix d} (hM : IsSymmPSD M) {q : SymmMatrix d}
    (hq : q ∈ LinearMap.range M) (c : ℝ) {w_fam x_fam : ℝ → ℝ → SymmMatrix d}
    (hflow_fam : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∃ K : ℝ≥0, LipschitzOnWith K (w_fam ε) (Ici 0)) ∧ w_fam ε 0 = (Real.log ε) • symmIdentity d
        ∧ IsMirrorFlowWithPrimal (vonNeumannPotential d) M q (w_fam ε) (x_fam ε)) :
    let w₀_fam : ℝ → SymmMatrix d := fun ε ↦ (Real.log ε) • symmIdentity d
    let wBar₀ : SymmMatrix d := -(1 / Real.sqrt d) • symmIdentity d
    (∃ (wBar : ℝ → SymmMatrix d) (K : ℝ≥0), LipschitzOnWith K wBar (Ici 0) ∧ wBar 0 = wBar₀ ∧
      IsMirrorFlow (indicatorFun (psdCone d)) M q wBar ∧
      ∀ (wBar' : ℝ → SymmMatrix d) (K' : ℝ≥0), LipschitzOnWith K' wBar' (Ici 0) →
        IsMirrorFlow (indicatorFun (psdCone d)) M q wBar' → wBar' 0 = wBar₀ →
          EqOn wBar' wBar (Ici 0)) ∧
    ∀ {wBar xBar : ℝ → SymmMatrix d} {K_bar : ℝ≥0},
      LipschitzOnWith K_bar wBar (Ici 0) → wBar 0 = wBar₀ →
      IsMirrorFlowWithPrimal (indicatorFun (psdCone d)) M q wBar xBar → ∀ {S : ℝ}, 0 < S →
        TendstoUniformlyOn (rescaledDual (fun ε ↦ ‖w₀_fam ε‖) w_fam) wBar (𝓝[>] 0) (Icc 0 S) ∧
        Tendsto (fun ε ↦ eLpNorm (fun s ↦ gradQuadLoss M q
            (rescaledPrimal (fun ε ↦ ‖w₀_fam ε‖) x_fam ε s) - gradQuadLoss M q (xBar s))
          2 (weightedTimeMeasure S)) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun ε ↦ eLpNorm (fun s ↦ quadLoss M q c
            (rescaledPrimal (fun ε ↦ ‖w₀_fam ε‖) x_fam ε s) - quadLoss M q c (xBar s))
          1 (weightedTimeMeasure S)) (𝓝[>] 0) (𝓝 0) ∧
        (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)), wBar s ∈ nsdCone d ∧
          xBar s ∈ argminSet {Y ∈ psdCone d |
            LinearMap.range Y.toMatrix.mulVecLin ≤ LinearMap.ker (wBar s).toMatrix.mulVecLin}
            (quadLoss M q c) ∧
          (xBar s).toMatrix.rank ≤ Module.finrank ℝ (LinearMap.ker (wBar s).toMatrix.mulVecLin) ∧
          quadLoss M q c (xBar s) = sInf (quadLoss M q c '' {Y ∈ psdCone d |
            LinearMap.range Y.toMatrix.mulVecLin ≤ LinearMap.ker (wBar s).toMatrix.mulVecLin})) ∧
        (∀ {yBar : ℝ → SymmMatrix d} {ε_seq : ℕ → ℝ}, Tendsto ε_seq atTop (𝓝[>] 0) →
          (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)), Tendsto (fun k ↦
            rescaledPrimal (fun ε ↦ ‖w₀_fam ε‖) x_fam (ε_seq k) s) atTop (𝓝 (yBar s))) →
          ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)), yBar s ∈ argminSet {Y ∈ psdCone d |
            LinearMap.range Y.toMatrix.mulVecLin ≤ LinearMap.ker (wBar s).toMatrix.mulVecLin}
              (quadLoss M q c) ∧
            (yBar s).toMatrix.rank ≤
              Module.finrank ℝ (LinearMap.ker (wBar s).toMatrix.mulVecLin)) := by
  intro w₀_fam wBar₀
  have hwBar₀_nd : wBar₀ ∈ ndCone d := by
    rw [mem_ndCone_iff, show wBar₀ = -((1 / Real.sqrt d) • symmIdentity d) by
      simp [wBar₀, neg_smul], map_neg, neg_neg, map_smul, toMatrix_symmIdentity]
    exact Matrix.PosDef.one.smul (one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 hd)))
  have hwBar₀_init : wBar₀ ∈ subdiffDom (supportFun (effDom (vonNeumannPotential d))) ∩
      (intrinsicInterior ℝ (effDom (supportFun (effDom (vonNeumannPotential d)))) +
        (LinearMap.range M : Set (SymmMatrix d))) := by
    have hgamma_ind : IsGammaZero (indicatorFun (effDom (vonNeumannPotential d))) := by
      rw [effDom_vonNeumannPotential]
      exact isGammaZero_indicatorFun ⟨0, zero_mem_psdCone d⟩ (convex_psdCone d) (isClosed_psdCone d)
    simpa only [fenchelConj_indicatorFun] using mem_mirrorFlow_init_of_mem_intrinsicInterior
      hgamma_ind M (by simpa only [fenchelConj_indicatorFun, effDom_vonNeumannPotential,
        supportFun_psdCone, effDom_indicatorFun, intrinsicInterior_nsdCone] using hwBar₀_nd)
  have hmain := limiting_mirrorFlow (isGammaZero_vonNeumannPotential d)
    (by rw [effDom_vonNeumannPotential]; exact isClosed_psdCone d)
    (effDom_fenchelConj_vonNeumannPotential d) hM hq c (tendsto_norm_log_smul_symmIdentity hd)
    hflow_fam (tendsto_normalized_log_smul_symmIdentity hd) hwBar₀_init
    (eventually_sub_mem_affineSpan_of_eq_top (by simp [effDom_vonNeumannPotential]) _ _ _)
  refine ⟨by simpa only [effDom_vonNeumannPotential] using hmain.1, ?_⟩
  intro wBar xBar K_bar hLip_bar hwBar0 hxBar S hS
  obtain ⟨hunif, -, -, hgrad_lp, -, -, -, hloss_lp, -, hae_min, hacc⟩ :=
    hmain.2 hLip_bar hwBar0 (by simpa only [effDom_vonNeumannPotential] using hxBar) hS
  have hae_nsd : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)), wBar s ∈ nsdCone d := by
    filter_upwards [hae_min] with s ⟨_, hne, _, _⟩
    exact (effDom_vonNeumannPotential d ▸ subdiffDom_supportFun_psdCone d) ▸
      mem_subdiffDom_iff.2 hne
  have hsub_eq : ∀ {W : SymmMatrix d}, W ∈ nsdCone d →
      subdiff (supportFun (effDom (vonNeumannPotential d))) W =
        {Y ∈ psdCone d |
          LinearMap.range Y.toMatrix.mulVecLin ≤ LinearMap.ker W.toMatrix.mulVecLin} :=
    fun hW ↦ by
      rw [effDom_vonNeumannPotential, supportFun_psdCone,
        subdiff_indicatorFun_nsdCone_eq_range_le_ker hW]
  refine ⟨hunif, hgrad_lp, hloss_lp, ?_, ?_⟩
  · filter_upwards [hae_nsd, hae_min] with s hws ⟨hx_arg, _, _, hsinf⟩
    rw [hsub_eq hws] at hx_arg hsinf
    exact ⟨hws, hx_arg, rank_le_finrank_ker_of_mem_subdiff_nsdCone (by
      rw [subdiff_indicatorFun_nsdCone_eq_range_le_ker hws]; exact (mem_argminSet_iff.1 hx_arg).1),
      hsinf⟩
  · intro yBar ε_seq hε_seq hpt_y
    filter_upwards [hae_nsd, hacc hε_seq hpt_y] with s hws hy_arg
    rw [hsub_eq hws] at hy_arg
    exact ⟨hy_arg, rank_le_finrank_ker_of_mem_subdiff_nsdCone (by
      rw [subdiff_indicatorFun_nsdCone_eq_range_le_ker hws]; exact (mem_argminSet_iff.1 hy_arg).1)⟩

/-- **Concrete benchmark for `M = id` on `SymmMatrix d` (`0 < d`):** instantiates
`matrixCone_limiting_mirrorFlow` on `X₀^ε = ε I_d`, `W₀^ε = (log ε) I_d`. -/
theorem matrixCone_limiting_mirrorFlow_identity_exists {d : ℕ} (hd : 0 < d)
    (q : SymmMatrix d) (c : ℝ) :
    let M : SymmMatrix d →ₗ[ℝ] SymmMatrix d := LinearMap.id
    let w₀_fam : ℝ → SymmMatrix d := fun ε ↦ (Real.log ε) • symmIdentity d
    let w_fam : ℝ → ℝ → SymmMatrix d := fun ε ↦ matrixConeDual M q (w₀_fam ε)
    let x_fam : ℝ → ℝ → SymmMatrix d := fun ε ↦ matrixConePrimal M q (w₀_fam ε)
    let wBar₀ : SymmMatrix d := -(1 / Real.sqrt d) • symmIdentity d
    (∀ {ε : ℝ}, 0 < ε → x_fam ε 0 = ε • symmIdentity d) ∧
    ∃ (wBar xBar : ℝ → SymmMatrix d) (K_bar : ℝ≥0),
      LipschitzOnWith K_bar wBar (Ici 0) ∧ wBar 0 = wBar₀ ∧
        IsMirrorFlowWithPrimal (indicatorFun (psdCone d)) M q wBar xBar ∧ ∀ {S : ℝ}, 0 < S →
          TendstoUniformlyOn (rescaledDual (fun ε ↦ ‖w₀_fam ε‖) w_fam) wBar (𝓝[>] 0) (Icc 0 S) ∧
          Tendsto (fun ε ↦ eLpNorm (fun s ↦ gradQuadLoss M q
              (rescaledPrimal (fun ε ↦ ‖w₀_fam ε‖) x_fam ε s) - gradQuadLoss M q (xBar s))
            2 (weightedTimeMeasure S)) (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun ε ↦ eLpNorm (fun s ↦ quadLoss M q c
              (rescaledPrimal (fun ε ↦ ‖w₀_fam ε‖) x_fam ε s) - quadLoss M q c (xBar s))
            1 (weightedTimeMeasure S)) (𝓝[>] 0) (𝓝 0) ∧
          (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) S)), wBar s ∈ nsdCone d ∧
            (xBar s).toMatrix.rank ≤
              Module.finrank ℝ (LinearMap.ker (wBar s).toMatrix.mulVecLin)) := by
  intro M w₀_fam w_fam x_fam wBar₀
  have hM : IsSymmPSD M := isSymmPSD_iff.2 ⟨fun _ _ ↦ rfl, fun _ ↦ real_inner_self_nonneg⟩
  have hflow_fam : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∃ K : ℝ≥0, LipschitzOnWith K (w_fam ε) (Ici 0)) ∧ w_fam ε 0 = w₀_fam ε ∧
        IsMirrorFlowWithPrimal (vonNeumannPotential d) M q (w_fam ε) (x_fam ε) :=
    Eventually.of_forall fun ε ↦
      let hsm := isSmoothMirrorFlowWithPrimal_matrixCone hM ⟨q, rfl⟩ (w₀_fam ε)
      ⟨hsm.1, hsm.2.1, hsm.2.2.2⟩
  obtain ⟨⟨wBar, K_bar, hLip, hw0, hmf, _⟩, hlim⟩ :=
    matrixCone_limiting_mirrorFlow hd hM ⟨q, rfl⟩ c hflow_fam
  obtain ⟨xBar, hxBar⟩ := (isMirrorFlow_def _ _ _ _).1 hmf
  refine ⟨fun {ε} hε ↦ by simp [x_fam, w₀_fam, symmExp_smul_symmIdentity, Real.exp_log hε],
    wBar, xBar, K_bar, hLip, hw0, hxBar, fun {S} hS ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, _⟩ := hlim hLip hw0 hxBar hS
  exact ⟨h1, h2, h3, h4.mono fun s hs ↦ ⟨hs.1, hs.2.2.1⟩⟩

private lemma smoothMirrorFlow_id_d2 (Q W₀ : SymmMatrix 2) :
    IsSmoothMirrorFlowWithPrimal (vonNeumannPotential 2) LinearMap.id Q
      (matrixConeDual LinearMap.id Q W₀) (matrixConePrimal LinearMap.id Q W₀) :=
  (isSmoothMirrorFlowWithPrimal_matrixCone
    (isSymmPSD_iff.2 ⟨fun _ _ ↦ rfl, fun _ ↦ real_inner_self_nonneg⟩) ⟨Q, rfl⟩ W₀).2.2.1

end MatrixLimitingDynamics

/-! ### Section 4: Matrix factorization non-equivalence (Section 4.2.2 & Appendix C.2) -/
section MatrixFactorizationNonEquivalence

open scoped Matrix.Norms.Frobenius

/-- Fréchet derivative `D exp(W) : SymmMatrix d →L[ℝ] SymmMatrix d` of `symmExp` at `W`. -/
noncomputable def symmExpDeriv {d : ℕ} (W : SymmMatrix d) : SymmMatrix d →L[ℝ] SymmMatrix d :=
  symmExpDeriv_aux W

/-- `symmExp` has Fréchet derivative `symmExpDeriv W` at every `W : SymmMatrix d`. -/
theorem hasFDerivAt_symmExp {d : ℕ} (W : SymmMatrix d) :
    HasFDerivAt (symmExp (d := d)) (symmExpDeriv W) W :=
  hasFDerivAt_symmExp_aux W

/-- Divided-difference formula for `symmExpDeriv W H` at a diagonal matrix `W`. -/
theorem toMatrix_symmExpDeriv_diagonal {d : ℕ} (v : Fin d → ℝ) {W : SymmMatrix d}
    (hW : W.toMatrix = Matrix.diagonal v) (H : SymmMatrix d) :
    (symmExpDeriv W H).toMatrix =
      Matrix.of (fun i j ↦ dslope Real.exp (v i) (v j) * H.toMatrix i j) :=
  toMatrix_symmExpDeriv_aux_diagonal v hW H

/-- Gram matrix `U * Uᵀ` viewed in `SymmMatrix d`. -/
def symmGram {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) : SymmMatrix d :=
  Matrix.SymmFrobenius.ofIsSymm (U * Uᵀ) (by
    change (U * Uᵀ)ᵀ = U * Uᵀ; rw [Matrix.transpose_mul, Matrix.transpose_transpose])

/-- Underlying matrix of `symmGram U`. -/
@[simp, grind =] theorem toMatrix_symmGram {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) :
    (symmGram U).toMatrix = U * Uᵀ := (rfl)

/-- Matrix factorization gradient `∇_U ℓ(U Uᵀ) = 2 (M(U Uᵀ) - Q) U`. -/
def matrixFactorizationGrad {d : ℕ} (M : SymmMatrix d →ₗ[ℝ] SymmMatrix d)
    (Q : SymmMatrix d) (U : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (2 : ℝ) • ((gradQuadLoss M Q (symmGram U)).toMatrix * U)

/-- Definitional formula of `matrixFactorizationGrad`. -/
theorem matrixFactorizationGrad_def {d : ℕ} (M : SymmMatrix d →ₗ[ℝ] SymmMatrix d)
    (Q : SymmMatrix d) (U : Matrix (Fin d) (Fin d) ℝ) :
    matrixFactorizationGrad M Q U =
      (2 : ℝ) • ((gradQuadLoss M Q (symmGram U)).toMatrix * U) := (rfl)

/-- Induced primal velocity `-2 (∇ℓ(X) X + X ∇ℓ(X))` of `X(t) = U(t) U(t)ᵀ` along the matrix
factorization gradient flow `U'(t) = -matrixFactorizationGrad M Q (U t)`. -/
def matrixFactorizationInducedVelocity {d : ℕ} (M : SymmMatrix d →ₗ[ℝ] SymmMatrix d)
    (Q X : SymmMatrix d) : SymmMatrix d :=
  let G := (gradQuadLoss M Q X).toMatrix
  Matrix.SymmFrobenius.ofIsSymm (-(2 : ℝ) • (G * X.toMatrix + X.toMatrix * G)) (by
    change (-(2 : ℝ) • (G * X.toMatrix + X.toMatrix * G))ᵀ =
      -(2 : ℝ) • (G * X.toMatrix + X.toMatrix * G)
    rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      X.transpose_toMatrix, (gradQuadLoss M Q X).transpose_toMatrix, add_comm])

/-- Definitional formula of `matrixFactorizationInducedVelocity`. -/
theorem matrixFactorizationInducedVelocity_def {d : ℕ} (M : SymmMatrix d →ₗ[ℝ] SymmMatrix d)
    (Q X : SymmMatrix d) : (matrixFactorizationInducedVelocity M Q X).toMatrix =
      -(2 : ℝ) • ((gradQuadLoss M Q X).toMatrix * X.toMatrix +
        X.toMatrix * (gradQuadLoss M Q X).toMatrix) := (rfl)

private noncomputable def transposeCLM (d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose, map_add' := Matrix.transpose_add
      map_smul' := Matrix.transpose_smul }

private noncomputable def symmetrizeCLM (d : ℕ) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] SymmMatrix d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ Matrix.SymmFrobenius.ofIsSymm ((1 / 2 : ℝ) • (A + Aᵀ)) (by
        change ((1 / 2 : ℝ) • (A + Aᵀ))ᵀ = (1 / 2 : ℝ) • (A + Aᵀ)
        rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm])
      map_add' := fun A B ↦ symmMatrix_ext (Matrix.ext fun i j ↦ by
        simp [Matrix.add_apply, Matrix.smul_apply]; ring)
      map_smul' := fun r A ↦ symmMatrix_ext (Matrix.ext fun i j ↦ by
        simp [Matrix.add_apply, Matrix.smul_apply]; ring) }

private lemma toMatrix_symmetrizeCLM_of_isSymm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) : (symmetrizeCLM d A).toMatrix = A := by
  change (1 / 2 : ℝ) • (A + Aᵀ) = A
  rw [hA.eq, ← two_smul ℝ A, smul_smul]; norm_num

private lemma symmetrizeCLM_toMatrix {d : ℕ} (A : SymmMatrix d) :
    symmetrizeCLM d A.toMatrix = A :=
  symmMatrix_ext (toMatrix_symmetrizeCLM_of_isSymm A.isSymm_toMatrix)

/-- Fréchet derivative of `U ↦ quadLoss M Q c (symmGram U)` under the Frobenius norm is
`H ↦ ((matrixFactorizationGrad M Q U)ᵀ * H).trace`. -/
theorem hasFDerivAt_quadLoss_symmGram {d : ℕ} {M : SymmMatrix d →ₗ[ℝ] SymmMatrix d}
    (hM : IsSymmPSD M) (Q : SymmMatrix d) (c : ℝ) (U : Matrix (Fin d) (Fin d) ℝ) :
    HasFDerivAt (fun V : Matrix (Fin d) (Fin d) ℝ ↦ quadLoss M Q c (symmGram V))
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun H ↦ ((matrixFactorizationGrad M Q U)ᵀ * H).trace
           map_add' := fun H₁ H₂ ↦ by simp [Matrix.mul_add, Matrix.trace_add]
           map_smul' := fun r H ↦ by simp [Matrix.trace_smul, smul_eq_mul] } :
          Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ)) U := by
  let dmul : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun H ↦ U * Hᵀ + H * Uᵀ
        map_add' := fun H₁ H₂ ↦ by simp [Matrix.mul_add, Matrix.add_mul, add_add_add_comm]
        map_smul' := fun r H ↦ by simp [smul_add] }
  have hmul : HasFDerivAt (fun V : Matrix (Fin d) (Fin d) ℝ ↦ V * Vᵀ) dmul U :=
    ((hasFDerivAt_id (𝕜 := ℝ) U).fun_mul' (transposeCLM d).hasFDerivAt).congr_fderiv
      (by ext H i j; rfl)
  have hgram : HasFDerivAt (fun V : Matrix (Fin d) (Fin d) ℝ ↦ symmGram V)
      ((symmetrizeCLM d).comp dmul) U :=
    ((symmetrizeCLM d).hasFDerivAt.comp U hmul).congr_of_eventuallyEq
      (Eventually.of_forall fun V ↦ (symmetrizeCLM_toMatrix (symmGram V)).symm)
  refine ((hasGradientAt_quadLoss hM Q c (symmGram U)).hasFDerivAt.comp U hgram).congr_fderiv ?_
  ext H
  have hsym : (((symmetrizeCLM d).comp dmul) H).toMatrix = U * Hᵀ + H * Uᵀ :=
    toMatrix_symmetrizeCLM_of_isSymm (by
      change (U * Hᵀ + H * Uᵀ)ᵀ = U * Hᵀ + H * Uᵀ; simp [Matrix.transpose_add, add_comm])
  change ⟪gradQuadLoss M Q (symmGram U), ((symmetrizeCLM d).comp dmul) H⟫_ℝ =
    ((matrixFactorizationGrad M Q U)ᵀ * H).trace
  rw [symmMatrix_inner_eq_trace, hsym, matrixFactorizationGrad_def]
  set G : Matrix (Fin d) (Fin d) ℝ := (gradQuadLoss M Q (symmGram U)).toMatrix
  have hG : Gᵀ = G := (gradQuadLoss M Q (symmGram U)).transpose_toMatrix
  rw [Matrix.mul_add, Matrix.trace_add, Matrix.transpose_smul, Matrix.transpose_mul, hG,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    show (G * (U * Hᵀ)).trace = (Uᵀ * G * H).trace by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hG, Matrix.mul_assoc, Matrix.trace_mul_comm H (Uᵀ * G)],
    show (G * (H * Uᵀ)).trace = (Uᵀ * G * H).trace by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (G * H) Uᵀ, Matrix.mul_assoc], two_mul]

/-- **Frobenius gradient of the factorized quadratic loss `U ↦ ℓ(U Uᵀ)`:**
`∇_U ℓ(U Uᵀ) = 2 (M(U Uᵀ) - Q) U` with respect to the Frobenius inner product on
`Matrix (Fin d) (Fin d) ℝ`. -/
theorem hasGradientAt_quadLoss_symmGram {d : ℕ} {M : SymmMatrix d →ₗ[ℝ] SymmMatrix d}
    (hM : IsSymmPSD M) (Q : SymmMatrix d) (c : ℝ) (U : Matrix (Fin d) (Fin d) ℝ) :
    HasGradientAt (fun V : Matrix (Fin d) (Fin d) ℝ ↦ quadLoss M Q c (symmGram V))
      (matrixFactorizationGrad M Q U) U := by
  rw [hasGradientAt_iff_isLittleO]
  have hfd := (@hasFDerivAt_iff_isLittleO ℝ _ (Matrix (Fin d) (Fin d) ℝ)
    Matrix.frobeniusSeminormedAddCommGroup Matrix.frobeniusNormedSpace ℝ _ _
    (fun V ↦ quadLoss M Q c (symmGram V)) _ U).1 (hasFDerivAt_quadLoss_symmGram hM Q c U)
  refine hfd.congr_left fun V ↦ ?_
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  rfl

/-- Primal velocity `-symmExpDeriv W (gradQuadLoss M Q (symmExp W))` of `X(t) = symmExp (W t)`
along the von Neumann mirror flow `W'(t) = -gradQuadLoss M Q (symmExp (W t))`. -/
noncomputable def vonNeumannPrimalVelocity {d : ℕ} (M : SymmMatrix d →ₗ[ℝ] SymmMatrix d)
    (Q W : SymmMatrix d) : SymmMatrix d :=
  -symmExpDeriv W (gradQuadLoss M Q (symmExp W))

/-- Definitional formula of `vonNeumannPrimalVelocity`. -/
theorem vonNeumannPrimalVelocity_def {d : ℕ} (M : SymmMatrix d →ₗ[ℝ] SymmMatrix d)
    (Q W : SymmMatrix d) : vonNeumannPrimalVelocity M Q W =
      -symmExpDeriv W (gradQuadLoss M Q (symmExp W)) := (rfl)

/-- **Induced primal ODE for matrix factorization:** if `U` solves `U'(t) = -∇_U ℓ(U Uᵀ)` at `t`,
then `X(t) = U(t) U(t)ᵀ` satisfies `X'(t) = -2 (∇ℓ(X(t)) X(t) + X(t) ∇ℓ(X(t)))`. -/
theorem hasDerivAt_mul_transpose_of_matrixFactorization {d : ℕ}
    {M : SymmMatrix d →ₗ[ℝ] SymmMatrix d} {Q : SymmMatrix d}
    {U : ℝ → Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hU : HasDerivAt U (-matrixFactorizationGrad M Q (U t)) t) :
    HasDerivAt (fun s ↦ symmGram (U s))
      (matrixFactorizationInducedVelocity M Q (symmGram (U t))) t := by
  have hUt : HasDerivAt (fun s ↦ (U s)ᵀ) (-matrixFactorizationGrad M Q (U t))ᵀ t :=
    (transposeCLM d).hasFDerivAt.comp_hasDerivAt t hU
  refine (((symmetrizeCLM d).hasFDerivAt.comp_hasDerivAt t (hU.fun_mul hUt)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by
      change symmGram (U s) = symmetrizeCLM d (U s * (U s)ᵀ)
      rw [← toMatrix_symmGram (U s), symmetrizeCLM_toMatrix])).congr_deriv ?_
  have hderiv_eq : (-matrixFactorizationGrad M Q (U t)) * (U t)ᵀ +
      U t * (-matrixFactorizationGrad M Q (U t))ᵀ =
      (matrixFactorizationInducedVelocity M Q (symmGram (U t))).toMatrix := by
    have hG := (gradQuadLoss M Q (symmGram (U t))).transpose_toMatrix
    rw [matrixFactorizationInducedVelocity_def, toMatrix_symmGram, matrixFactorizationGrad_def]
    simp only [Matrix.neg_mul, Matrix.transpose_neg, Matrix.transpose_smul, Matrix.transpose_mul,
      hG, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, neg_smul, Matrix.mul_assoc]
    rw [← neg_add, ← smul_add]
  change symmetrizeCLM d ((-matrixFactorizationGrad M Q (U t)) * (U t)ᵀ +
      U t * (-matrixFactorizationGrad M Q (U t))ᵀ) = _
  rw [hderiv_eq, symmetrizeCLM_toMatrix]

/-- **Primal ODE for the von Neumann mirror flow:** if `W` satisfies `W'(t) = -∇ℓ(exp W(t))` at
`t`, then `X(t) = exp W(t)` satisfies `X'(t) = -D exp(W(t))[∇ℓ(X(t))]`. -/
theorem hasDerivAt_vonNeumannPrimal {d : ℕ} {M : SymmMatrix d →ₗ[ℝ] SymmMatrix d}
    {Q : SymmMatrix d} {W : ℝ → SymmMatrix d} {t : ℝ}
    (hW : HasDerivAt W (-gradQuadLoss M Q (symmExp (W t))) t) :
    HasDerivAt (fun s ↦ symmExp (W s)) (vonNeumannPrimalVelocity M Q (W t)) t := by
  refine ((hasFDerivAt_symmExp (W t)).comp_hasDerivAt t hW).congr_deriv ?_
  rw [vonNeumannPrimalVelocity_def, map_neg]

/-- **Exact factor-`4` scaling at isotropic scalar matrices:** at `X = c I_d` (`c > 0`) and
`W = (log c) I_d`, the induced matrix-factorization primal velocity is `4` times the von Neumann
mirror-flow primal velocity. -/
theorem matrixFactorizationInducedVelocity_smul_symmIdentity {d : ℕ}
    (M : SymmMatrix d →ₗ[ℝ] SymmMatrix d) (Q : SymmMatrix d) {c : ℝ} (hc : 0 < c) :
    matrixFactorizationInducedVelocity M Q (c • symmIdentity d) =
      (4 : ℝ) • vonNeumannPrimalVelocity M Q ((Real.log c) • symmIdentity d) := by
  refine symmMatrix_ext ?_
  have hW_diag : ((Real.log c • symmIdentity d).toMatrix : Matrix (Fin d) (Fin d) ℝ) =
      Matrix.diagonal (fun _ : Fin d ↦ Real.log c) := by
    rw [map_smul, toMatrix_symmIdentity, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    simp [Pi.smul_def, smul_eq_mul]
  rw [map_smul, matrixFactorizationInducedVelocity_def, vonNeumannPrimalVelocity_def,
    map_neg, symmExp_smul_symmIdentity, Real.exp_log hc,
    toMatrix_symmExpDeriv_diagonal (fun _ : Fin d ↦ Real.log c) hW_diag]
  have hexp_eval : Matrix.of (fun i j : Fin d ↦
      dslope Real.exp (Real.log c) (Real.log c) *
        (gradQuadLoss M Q (c • symmIdentity d)).toMatrix i j) =
      c • (gradQuadLoss M Q (c • symmIdentity d)).toMatrix := by
    ext i j
    rw [Matrix.of_apply, dslope_same, (Real.hasDerivAt_exp _).deriv, Real.exp_log hc,
      Matrix.smul_apply, smul_eq_mul]
  rw [hexp_eval]
  simp only [map_smul, toMatrix_symmIdentity, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, smul_neg, ← two_smul ℝ, smul_smul]
  rw [← neg_smul]; congr 1; ring

private lemma d2_velocities_ne (Q W₀ X₀ G₀ : SymmMatrix 2)
    (hX₀_eq : symmExp W₀ = X₀) (hQ : Q = X₀ - G₀)
    (hW₀ : W₀.toMatrix = Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 2))
    (hX₀_diag : X₀.toMatrix =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else Real.exp 2))
    (hG₀ : G₀.toMatrix = Matrix.of (fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (0 : ℝ) else 1)) :
    ∀ α : ℝ, matrixFactorizationInducedVelocity LinearMap.id Q X₀ ≠
      α • vonNeumannPrimalVelocity LinearMap.id Q W₀ := by
  intro α hα
  have hgrad : gradQuadLoss (LinearMap.id : SymmMatrix 2 →ₗ[ℝ] SymmMatrix 2) Q X₀ = G₀ := by
    rw [gradQuadLoss_apply, LinearMap.id_apply, hQ, sub_sub_cancel]
  have hvMF_00 : (matrixFactorizationInducedVelocity LinearMap.id Q X₀).toMatrix 0 0 = -4 := by
    rw [matrixFactorizationInducedVelocity_def, hgrad, hX₀_diag, hG₀]
    simp [Matrix.mul_apply]; norm_num
  have hvMF_01 : (matrixFactorizationInducedVelocity LinearMap.id Q X₀).toMatrix 0 1 =
      -2 * (Real.exp 2 + 1) := by
    rw [matrixFactorizationInducedVelocity_def, hgrad, hX₀_diag, hG₀]; simp [Matrix.mul_apply]
  have hvVN_exp := toMatrix_symmExpDeriv_diagonal
    (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 2) hW₀ G₀
  have hvVN_00 : (vonNeumannPrimalVelocity LinearMap.id Q W₀).toMatrix 0 0 = -1 := by
    rw [vonNeumannPrimalVelocity_def, map_neg, hX₀_eq, hgrad, hvVN_exp, hG₀]; simp
  have hvVN_01 : (vonNeumannPrimalVelocity LinearMap.id Q W₀).toMatrix 0 1 =
      -(Real.exp 2 - 1) / 2 := by
    rw [vonNeumannPrimalVelocity_def, map_neg, hX₀_eq, hgrad, hvVN_exp, hG₀]
    have hdsl : dslope Real.exp 0 2 = (Real.exp 2 - 1) / 2 := by
      rw [dslope_of_ne Real.exp (by norm_num : (2 : ℝ) ≠ 0), slope_def_field]; simp
    simp [hdsl]; ring
  have h00 := congrArg (fun Z : SymmMatrix 2 ↦ Z.toMatrix 0 0) hα
  have h01 := congrArg (fun Z : SymmMatrix 2 ↦ Z.toMatrix 0 1) hα
  rw [map_smul, Matrix.smul_apply, smul_eq_mul, hvMF_00, hvVN_00] at h00
  rw [map_smul, Matrix.smul_apply, smul_eq_mul, hvMF_01, hvVN_01] at h01
  have hα4 : α = 4 := by linarith
  subst hα4; linarith

private lemma d2_mf_flow_exists (Q : SymmMatrix 2) (U₀ : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ (U : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ), 0 < ε ∧ U 0 = U₀ ∧
      ∀ t ∈ Ioo (-ε) ε, HasDerivAt U (-matrixFactorizationGrad LinearMap.id Q (U t)) t := by
  let incCLM : SymmMatrix 2 →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.SymmFrobenius.toMatrix
        map_add' := map_add _
        map_smul' := map_smul _ }
  let symmId : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    incCLM.comp (symmetrizeCLM 2)
  have hvf : ContDiff ℝ 1 (fun U : Matrix (Fin 2) (Fin 2) ℝ ↦
      -matrixFactorizationGrad LinearMap.id Q U) := by
    rw [show (fun U ↦ -matrixFactorizationGrad LinearMap.id Q U) =
        fun U ↦ (-2 : ℝ) • ((symmId (U * Uᵀ) - Q.toMatrix) * U) from by
      ext U i j
      have hsym : symmId (U * Uᵀ) = (symmGram U).toMatrix := by
        change (symmetrizeCLM 2 (symmGram U).toMatrix).toMatrix = (symmGram U).toMatrix
        rw [symmetrizeCLM_toMatrix]
      simp only [matrixFactorizationGrad_def, gradQuadLoss_apply, LinearMap.id_apply,
        map_sub, hsym, neg_smul]]
    exact (((symmId.contDiff.comp (contDiff_id.mul (transposeCLM 2).contDiff)).sub
      contDiff_const).mul contDiff_id).const_smul (-2 : ℝ)
  obtain ⟨U, hU₀, ε, hε_pos, hU_deriv_raw⟩ :=
    hvf.contDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  exact ⟨U, ε, hε_pos, hU₀, fun t ht ↦ hU_deriv_raw t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

/-- **Explicit `d = 2` non-equivalence theorem:**
for `M = LinearMap.id` on `SymmMatrix 2` from matching initial point `X₀ = symmExp W₀ =
symmGram U₀`, no time rescaling `α : ℝ` aligns the von Neumann mirror flow and the Frobenius
matrix-factorization gradient flow `U'(t) = -∇_U ℓ(U(t) U(t)ᵀ)` in velocity or on any interval
`[0, δ)`. -/
theorem exists_vonNeumannMirrorFlow_ne_matrixFactorization :
    ∃ (Q W₀ X₀ : SymmMatrix 2) (U₀ : Matrix (Fin 2) (Fin 2) ℝ),
      symmExp W₀ = X₀ ∧ symmGram U₀ = X₀ ∧
      let M : SymmMatrix 2 →ₗ[ℝ] SymmMatrix 2 := LinearMap.id
      let W_VN := matrixConeDual M Q W₀
      let X_VN := matrixConePrimal M Q W₀
      IsSmoothMirrorFlowWithPrimal (vonNeumannPotential 2) M Q W_VN X_VN ∧
      X_VN 0 = X₀ ∧ HasDerivAt X_VN (vonNeumannPrimalVelocity M Q W₀) 0 ∧
      (∃ (U : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ), 0 < ε ∧ U 0 = U₀ ∧
        (∀ t ∈ Ioo (-ε) ε,
          HasGradientAt (fun V ↦ quadLoss M Q 0 (symmGram V))
            (matrixFactorizationGrad M Q (U t)) (U t) ∧
          HasDerivAt U (-matrixFactorizationGrad M Q (U t)) t) ∧
        HasDerivAt (fun t ↦ symmGram (U t)) (matrixFactorizationInducedVelocity M Q X₀) 0 ∧
        (∀ α : ℝ, matrixFactorizationInducedVelocity M Q X₀ ≠
          α • vonNeumannPrimalVelocity M Q W₀) ∧
        (∀ (α δ : ℝ), 0 < δ →
          ¬ EqOn (fun t ↦ symmGram (U t)) (fun t ↦ X_VN (α * t)) (Ico 0 δ))) := by
  let W₀ : SymmMatrix 2 :=
    Matrix.SymmFrobenius.ofIsSymm
      (Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 2))
      (Matrix.isSymm_diagonal _)
  let X₀ : SymmMatrix 2 := symmExp W₀
  let U₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else Real.exp 1)
  let G₀ : SymmMatrix 2 :=
    Matrix.SymmFrobenius.ofIsSymm
      (Matrix.of (fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (0 : ℝ) else 1))
      (by ext i j; simp [and_comm])
  let Q : SymmMatrix 2 := X₀ - G₀
  have hM_id : IsSymmPSD (LinearMap.id : SymmMatrix 2 →ₗ[ℝ] SymmMatrix 2) :=
    isSymmPSD_iff.2 ⟨fun _ _ ↦ rfl, fun _ ↦ real_inner_self_nonneg⟩
  have hX₀_diag :
      X₀.toMatrix = Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else Real.exp 2) := by
    simp only [X₀, W₀, toMatrix_symmExp, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      Matrix.exp_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Real.exp_eq_exp_ℝ]
  have hGram : symmGram U₀ = X₀ := symmMatrix_ext (by
    rw [toMatrix_symmGram, hX₀_diag]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [U₀, Matrix.mul_apply, ← Real.exp_add, one_add_one_eq_two])
  have hsm := smoothMirrorFlow_id_d2 Q W₀
  have hW_deriv0 : HasDerivAt (matrixConeDual LinearMap.id Q W₀)
      (-gradQuadLoss LinearMap.id Q (symmExp (matrixConeDual LinearMap.id Q W₀ 0))) 0 := by
    obtain ⟨hdw, hderiv, -, -⟩ := (isSmoothMirrorFlowWithPrimal_def _ _ _ _ _).1 hsm 0 le_rfl
    rw [← show (-gradQuadLoss LinearMap.id Q (matrixConePrimal LinearMap.id Q W₀ 0)) =
      -gradQuadLoss LinearMap.id Q (symmExp (matrixConeDual LinearMap.id Q W₀ 0)) from rfl,
      ← hderiv]; exact hdw.hasDerivAt
  have hX_deriv0 : HasDerivAt (matrixConePrimal LinearMap.id Q W₀)
      (vonNeumannPrimalVelocity LinearMap.id Q W₀) 0 := by
    have h := hasDerivAt_vonNeumannPrimal hW_deriv0
    rwa [show (fun s ↦ symmExp (matrixConeDual LinearMap.id Q W₀ s)) =
      matrixConePrimal LinearMap.id Q W₀ from funext fun s ↦ rfl, matrixConeDual_zero] at h
  obtain ⟨U, ε, hε_pos, hU₀, hU_deriv⟩ := d2_mf_flow_exists Q U₀
  have hGram_deriv0 : HasDerivAt (fun t ↦ symmGram (U t))
      (matrixFactorizationInducedVelocity LinearMap.id Q X₀) 0 := by
    simpa only [hU₀, hGram] using hasDerivAt_mul_transpose_of_matrixFactorization
      (hU_deriv 0 ⟨neg_lt_zero.2 hε_pos, hε_pos⟩)
  have hno_vel := d2_velocities_ne Q W₀ X₀ G₀ rfl rfl rfl hX₀_diag rfl
  refine ⟨Q, W₀, X₀, U₀, rfl, hGram, hsm, by simp [X₀], hX_deriv0,
    U, ε, hε_pos, hU₀,
    fun t ht ↦ ⟨hasGradientAt_quadLoss_symmGram hM_id Q 0 (U t), hU_deriv t ht⟩,
    hGram_deriv0, hno_vel, fun α δ hδ hEqOn ↦ ?_⟩
  have hresc : HasDerivAt (fun t ↦ matrixConePrimal LinearMap.id Q W₀ (α * t))
      (α • vonNeumannPrimalVelocity LinearMap.id Q W₀) 0 := by
    simpa only [Function.comp_def, mul_zero] using
      (by simpa only [mul_zero] using hX_deriv0 :
        HasDerivAt (matrixConePrimal LinearMap.id Q W₀) _ (α * 0)).scomp 0
        (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul α)
  exact hno_vel α ((uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _
    (hGram_deriv0.hasDerivWithinAt (s := Ici 0))
    ((hresc.hasDerivWithinAt (s := Ici 0)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ico_mem_nhdsGE hδ) hEqOn)
      (by simp [hU₀, hGram, matrixConePrimal_zero, X₀])))

end MatrixFactorizationNonEquivalence
end Papers.arxiv_2606_23198
end
end
