module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulysse Naepels, Paul Freulon, Victor M.
   Panaretos, "Graphical Modeling from Marginal Information via Optimal Transport",
   arXiv:2610.40070 (v1), https://arxiv.org/abs/2610.40070v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_40070.MarginalStability

import PaperLib.Analysis.Matrix.LogDetConcavity
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Weight Sensitivity, Misspecification Bounds, and Joint Differential

This module establishes `C^1` regularity, the exact Fréchet derivative (`thm:diff-graph`,
`eq:diff-exact-graph`), injectivity, and operator-norm bounds (`eq:opnorm-chi`) for
`weightSolMap`, Lipschitz misspecification bounds including edge deletion and sign reversal
(`rem:misspec`, `eq:lipschitz-graph`), and the additive joint differential of `jointSolMap`
(`rem:joint-differential`).

## Source correspondence

* Section 3.2 (`multimargins_main.tex:363-402`), Appendix A.4 (`appendix.tex:474-511`).
-/

namespace Papers.arxiv_2610_40070

open Matrix Filter Topology
open scoped RealInnerProductSpace MatrixOrder

public section

/-! ### Weight-to-Covariance Map and Symmetric Calculus Helpers -/

/-- Weight-to-covariance selection map `\chi : \mathcal{W}_d \to S_{dp}(\mathbb{R})` for fixed
marginals `\underline{\Sigma}` and regularization `\varepsilon` (`thm:diff-graph`). -/
noncomputable def weightSolMap {p d : ℕ} (S : SymTuple p d) (ε : ℝ) :
    WeightTuple p d → SymMat (Fin p × Fin d) := fun w ↦ jointSolMap p d ε (S, w)

lemma weightSolMap_def {p d : ℕ} (S : SymTuple p d) (ε : ℝ) (w : WeightTuple p d) :
    weightSolMap S ε w = jointSolMap p d ε (S, w) := by rfl

@[simp] lemma weightSolMap_val {p d : ℕ} {S : SymTuple p d} {ε : ℝ} (hε : 0 < ε)
    (hS : S ∈ SymTuple.posDefDomain p d) (w : WeightTuple p d) :
    (weightSolMap S ε w).val = weightedSolution w (fun i ↦ (S i).val) ε := jointSolMap_val w hε hS

/-- Continuous linear map `w ↦ L_w` embedding `WeightTuple p d` into `SymMat (Fin p × Fin d)`. -/
noncomputable def weightedLaplacianCLM {p d : ℕ} : WeightTuple p d →L[ℝ] SymMat (Fin p × Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun w := ⟨weightedLaplacian w, weightedLaplacian_isSymm w⟩
      map_add' _ _ := Matrix.SymMatrix.ext (weightedLaplacian_add _ _)
      map_smul' _ _ := Matrix.SymMatrix.ext (weightedLaplacian_smul _ _) }

@[simp] lemma weightedLaplacianCLM_val {p d : ℕ} (w : WeightTuple p d) :
    (weightedLaplacianCLM w).val = weightedLaplacian w := by rfl

private noncomputable def symmetrizeCLM (n : Type*) [Fintype n] : Matrix n n ℝ →L[ℝ] SymMat n :=
  LinearMap.toContinuousLinearMap
    { toFun M := ⟨(2⁻¹ : ℝ) • (M + Mᵀ), by
        rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add,
          Matrix.transpose_transpose, add_comm]⟩
      map_add' _ _ := by ext i j; simp [Matrix.transpose_add]; ring
      map_smul' _ _ := by ext i j; simp [Matrix.transpose_smul]; ring }

private lemma symmetrizeCLM_of_isSymm {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.IsSymm) : (symmetrizeCLM n M).val = M := by
  ext i j; change 2⁻¹ * (M i j + Mᵀ i j) = M i j; rw [Matrix.transpose_apply, hM.apply i j]; ring

private noncomputable def symMatInv {n : Type*} [Fintype n] [DecidableEq n] (C : SymMat n) :
    SymMat n := symmetrizeCLM n (SymMat.toMatrixCLM n C)⁻¹

private lemma symMatInv_val {n : Type*} [Fintype n] [DecidableEq n] (C : SymMat n) :
    (symMatInv C).val = C.val⁻¹ := by
  rw [symMatInv, SymMat.toMatrixCLM_apply]
  exact symmetrizeCLM_of_isSymm (by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, C.isSymm.eq])

private noncomputable def symMatConjInv {n : Type*} [Fintype n] [DecidableEq n] (C : SymMat n) :
    SymMat n →L[ℝ] SymMat n :=
  LinearMap.toContinuousLinearMap
    { toFun K := symmetrizeCLM n (C.val⁻¹ * K.val * C.val⁻¹)
      map_add' _ _ := by
        simp only [Matrix.SymMatrix.val_add, Matrix.mul_add, Matrix.add_mul, map_add]
      map_smul' _ _ := by
        simp only [Matrix.SymMatrix.val_smul, Matrix.mul_smul, Matrix.smul_mul, map_smul]; rfl }

private lemma symMatConjInv_val {n : Type*} [Fintype n] [DecidableEq n] (C K : SymMat n) :
    (symMatConjInv C K).val = C.val⁻¹ * K.val * C.val⁻¹ := symmetrizeCLM_of_isSymm (by
  have hCi : C.val⁻¹.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, C.isSymm.eq]
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hCi.eq, K.isSymm.eq,
    Matrix.mul_assoc])

private lemma symMatConjInv_symMatConj {n : Type*} [Fintype n] [DecidableEq n]
    {C : SymMat n} (hC : C.val.PosDef) (K : SymMat n) : symMatConjInv C (symMatConj C K) = K := by
  have hu : IsUnit C.val.det := isUnit_iff_ne_zero.mpr hC.det_pos.ne'
  ext i j; rw [symMatConjInv_val, symMatConj_val]; simp only [Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

private lemma symMatConj_symMatConjInv {n : Type*} [Fintype n] [DecidableEq n]
    {C : SymMat n} (hC : C.val.PosDef) (K : SymMat n) : symMatConj C (symMatConjInv C K) = K := by
  have hu : IsUnit C.val.det := isUnit_iff_ne_zero.mpr hC.det_pos.ne'
  ext i j; rw [symMatConj_val, symMatConjInv_val]; simp only [Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]

section Calculus
open scoped Matrix.Norms.Operator

private lemma hasFDerivAt_symMatInv {n : Type*} [Fintype n] [DecidableEq n]
    {C₀ : SymMat n} (hC₀ : C₀.val.PosDef) :
    HasFDerivAt (symMatInv : SymMat n → SymMat n) (-symMatConjInv C₀) C₀ := by
  let u : (Matrix n n ℝ)ˣ :=
    (C₀.val.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hC₀.det_pos.ne')).unit
  have huA : (u : Matrix n n ℝ) = C₀.val := IsUnit.unit_spec _
  have hinv : HasFDerivAt (fun X : Matrix n n ℝ ↦ X⁻¹) (-ContinuousLinearMap.mulLeftRight ℝ
      (Matrix n n ℝ) C₀.val⁻¹ C₀.val⁻¹) (SymMat.toMatrixCLM n C₀) := by
    rw [show (fun X : Matrix n n ℝ ↦ X⁻¹) = Ring.inverse from
      funext fun X ↦ Matrix.nonsing_inv_eq_ringInverse X, SymMat.toMatrixCLM_apply]
    simpa only [huA, Matrix.coe_units_inv] using hasFDerivAt_ringInverse (𝕜 := ℝ) u
  refine ((symmetrizeCLM n).hasFDerivAt.comp C₀
    (hinv.comp C₀ (SymMat.toMatrixCLM n).hasFDerivAt)).congr_fderiv
    (ContinuousLinearMap.ext fun K ↦ Matrix.SymMatrix.ext ?_)
  change (symmetrizeCLM n (-((C₀.val)⁻¹ * (SymMat.toMatrixCLM n K) * (C₀.val)⁻¹))).val =
    -(symMatConjInv C₀ K).val
  rw [SymMat.toMatrixCLM_apply, map_neg, Matrix.SymMatrix.val_neg]; rfl

end Calculus

/-! ### Exact Weight Differential (`thm:diff-graph`, `eq:diff-exact-graph`) -/

/-- Positive definiteness of the joint solution map on `{0 < ε} × posDefDomain`. -/
lemma jointSolMap_posDef {p d : ℕ} {S : SymTuple p d} (w : WeightTuple p d) {ε : ℝ}
    (hε : 0 < ε) (hS : S ∈ SymTuple.posDefDomain p d) :
    (jointSolMap p d ε (S, w)).val.PosDef :=
  (jointSolMap_val w hε hS) ▸ weightedSolution_posDef w hε (mem_posDefDomain_iff.mp hS)

/-- Exact Fréchet derivative `d\chi_{\underline{w}}(\underline{h}) = -\varepsilon^{-1}
[C L_{\underline{h}} C - C \mathrm{diag}^*(\Phi_C^{-1}(\mathrm{diag}(C L_{\underline{h}} C)))
C]` (`eq:diff-exact-graph`), guarded to `0` outside `{0 < ε} × posDefDomain`. -/
noncomputable def weightDeriv {p d : ℕ} (S : SymTuple p d) (w : WeightTuple p d) (ε : ℝ) :
    WeightTuple p d →L[ℝ] SymMat (Fin p × Fin d) := by
  classical
  exact if h : 0 < ε ∧ S ∈ SymTuple.posDefDomain p d then
    let C := jointSolMap p d ε (S, w)
    have hC : C.val.PosDef := jointSolMap_posDef w h.1 h.2
    (-ε⁻¹) • ((symMatConj C - (symMatConj C).comp (SymTuple.diagAdjCLM.comp
      (((phiOpEquiv C hC).symm : SymTuple p d →L[ℝ] SymTuple p d).comp
        (SymMat.diagCLM.comp (symMatConj C))))).comp weightedLaplacianCLM)
  else 0

lemma weightDeriv_eq {p d : ℕ} (S : SymTuple p d) (w : WeightTuple p d) {ε : ℝ}
    (hε : 0 < ε) (hS : S ∈ SymTuple.posDefDomain p d) :
    let C := jointSolMap p d ε (S, w)
    let hC : C.val.PosDef := jointSolMap_posDef w hε hS
    weightDeriv S w ε =
      (-ε⁻¹) • ((symMatConj C - (symMatConj C).comp (SymTuple.diagAdjCLM.comp
        (((phiOpEquiv C hC).symm : SymTuple p d →L[ℝ] SymTuple p d).comp
          (SymMat.diagCLM.comp (symMatConj C))))).comp weightedLaplacianCLM) := by
  classical
  have h : 0 < ε ∧ S ∈ SymTuple.posDefDomain p d := ⟨hε, hS⟩; rw [weightDeriv, dite_eq_left h]

lemma weightDeriv_apply_val {p d : ℕ} (S : SymTuple p d) (w : WeightTuple p d) {ε : ℝ}
    (hε : 0 < ε) (hS : S ∈ SymTuple.posDefDomain p d) (h : WeightTuple p d) :
    let C := jointSolMap p d ε (S, w)
    let hC : C.val.PosDef := jointSolMap_posDef w hε hS
    let V := (phiOpEquiv C hC).symm (SymMat.diagCLM (symMatConj C (weightedLaplacianCLM h)))
    (weightDeriv S w ε h).val = (-ε⁻¹) • (C.val * weightedLaplacian h * C.val -
      C.val * blockDiagAdj (fun i ↦ (V i).val) * C.val) := by
  rw [weightDeriv_eq S w hε hS]
  simp only [FunLike.coe_smul, FunLike.coe_sub, ContinuousLinearMap.comp_apply, Pi.smul_apply,
    Pi.sub_apply, ContinuousLinearEquiv.coe_coe, Matrix.SymMatrix.val_smul,
    Matrix.SymMatrix.val_sub, symMatConj_val, SymTuple.diagAdjCLM_val, weightedLaplacianCLM_val]

/-- Vanishing block diagonal `\mathrm{diag}(d\chi_{\underline{w}}(\underline{h})) = 0`
(`eq:diff-exact-graph`). -/
theorem diagCLM_weightDeriv {p d : ℕ} {S : SymTuple p d} (w : WeightTuple p d) {ε : ℝ}
    (hε : 0 < ε) (hS : S ∈ SymTuple.posDefDomain p d) (h : WeightTuple p d) :
    SymMat.diagCLM (weightDeriv S w ε h) = 0 := by
  rw [weightDeriv_eq S w hε hS]
  simp only [FunLike.coe_smul, FunLike.coe_sub, ContinuousLinearMap.comp_apply, Pi.smul_apply,
    Pi.sub_apply, ContinuousLinearEquiv.coe_coe, map_smul, map_sub, ← phiOp_apply,
    phiOp_phiOpEquiv_symm, sub_self, smul_zero]

private lemma weightDeriv_kkt_eq {p d : ℕ} {S : SymTuple p d} (w : WeightTuple p d) {ε : ℝ}
    (hε : 0 < ε) (hS : S ∈ SymTuple.posDefDomain p d) (h : WeightTuple p d) :
    let C := jointSolMap p d ε (S, w)
    let hC : C.val.PosDef := jointSolMap_posDef w hε hS
    let V := -(phiOpEquiv C hC).symm (SymMat.diagCLM (symMatConj C (weightedLaplacianCLM h)))
    ε • symMatConjInv C (weightDeriv S w ε h) + SymTuple.diagAdjCLM V =
      -weightedLaplacianCLM h := by
  intro C hC V
  have hK : weightDeriv S w ε h = (-ε⁻¹) • (symMatConj C (weightedLaplacianCLM h) +
      symMatConj C (SymTuple.diagAdjCLM V)) := by
    rw [weightDeriv_eq S w hε hS]; dsimp only [C, V]
    simp only [FunLike.coe_smul, FunLike.coe_sub, ContinuousLinearMap.comp_apply, Pi.smul_apply,
      Pi.sub_apply, ContinuousLinearEquiv.coe_coe, map_neg, ← sub_eq_add_neg]
  rw [hK, map_smul, map_add, symMatConjInv_symMatConj hC, symMatConjInv_symMatConj hC,
    smul_smul, mul_neg, mul_inv_cancel₀ hε.ne', neg_one_smul, neg_add, neg_add_cancel_right]

/-- Injectivity of `weightDeriv S w ε` (`thm:diff-graph`). -/
theorem injective_weightDeriv {p d : ℕ} {S : SymTuple p d} (w : WeightTuple p d) {ε : ℝ}
    (hε : 0 < ε) (hS : S ∈ SymTuple.posDefDomain p d) :
    Function.Injective (weightDeriv S w ε) := by
  rw [injective_iff_map_eq_zero]; intro h hh
  have hkkt := weightDeriv_kkt_eq w hε hS h; dsimp only at hkkt
  rw [hh, map_zero, smul_zero, zero_add] at hkkt
  ext i j a b; by_cases hij : i = j
  · subst hij; simp [h.diag_zero i]
  · have hblk := congrArg (fun M : SymMat (Fin p × Fin d) ↦ blockOffDiag M.val i j a b) hkkt
    simp only [Matrix.SymMatrix.val_neg, weightedLaplacianCLM_val, SymTuple.diagAdjCLM_val,
      blockOffDiag_neg, blockOffDiag_weightedLaplacian_of_ne h hij,
      blockOffDiag_blockDiagAdj_of_ne _ hij, neg_neg] at hblk; simp [hblk]

/-- Global `C^1` smoothness of `weightSolMap S ε` on `WeightTuple p d` (`thm:diff-graph`). -/
theorem contDiff_weightSolMap {p d : ℕ} {S : SymTuple p d} {ε : ℝ}
    (hε : 0 < ε) (hS : S ∈ SymTuple.posDefDomain p d) : ContDiff ℝ 1 (weightSolMap S ε) :=
  contDiffOn_univ.mp <| (contDiffOn_jointSolMap hε).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn fun _ _ ↦ ⟨hS, trivial⟩

/-- Exact Fréchet differentiability of `weightSolMap S ε` with derivative `weightDeriv S w ε`
(`thm:diff-graph`, `eq:diff-exact-graph`). -/
theorem hasFDerivAt_weightSolMap {p d : ℕ} {S : SymTuple p d} (w : WeightTuple p d) {ε : ℝ}
    (hε : 0 < ε) (hS : S ∈ SymTuple.posDefDomain p d) :
    HasFDerivAt (weightSolMap S ε) (weightDeriv S w ε) w := by
  set D := fderiv ℝ (weightSolMap S ε) w
  have hD := ((contDiff_weightSolMap hε hS).differentiable one_ne_zero w).hasFDerivAt
  set C := weightSolMap S ε w
  have hS' := mem_posDefDomain_iff.mp hS
  have hC : C.val.PosDef := jointSolMap_posDef w hε hS
  have hinv_diff := (hasFDerivAt_symMatInv hC).comp w hD
  set dΛ := SymMat.diagCLM.comp (-(ε • ((symMatConjInv C).comp D)) - weightedLaplacianCLM)
  let Λmap : WeightTuple p d → SymTuple p d :=
    ⇑SymMat.diagCLM ∘ (ε • symMatInv ∘ weightSolMap S ε - ⇑weightedLaplacianCLM)
  have hΛ_fderiv : HasFDerivAt Λmap dΛ w := by
    have h0 := SymMat.diagCLM.hasFDerivAt.comp w
      ((hinv_diff.const_smul ε).sub weightedLaplacianCLM.hasFDerivAt)
    rwa [ContinuousLinearMap.neg_comp, smul_neg] at h0
  have hdiag_D : SymMat.diagCLM.comp D = 0 := by
    have h1 := SymMat.diagCLM.hasFDerivAt.comp w hD
    rw [show SymMat.diagCLM ∘ weightSolMap S ε = fun _ ↦ S from funext fun w' ↦ by
      ext i a b; rw [Function.comp_apply, SymMat.diagCLM_apply_val, weightSolMap_val hε hS,
        weightedSolution_blockDiag w' hε hS']] at h1
    exact h1.unique (hasFDerivAt_const S w)
  have hkkt_zero : ((⇑weightedLaplacianCLM + ⇑SymTuple.diagAdjCLM ∘ Λmap) -
      ε • symMatInv ∘ weightSolMap S ε) = 0 := funext fun w' ↦ by
    obtain ⟨Λ₀, _, _, hkkt₀, _, _⟩ := exists_kkt_weightedSolution w' hε hS'
    have hΛ_eq : blockDiagAdj (fun i ↦ (Λmap w' i).val) = blockDiagAdj Λ₀ :=
      congrArg blockDiagAdj (funext fun i ↦ by
        simp only [Λmap, Function.comp_apply, Pi.sub_apply, Pi.smul_apply,
          SymMat.diagCLM_apply_val, Matrix.SymMatrix.val_sub, Matrix.SymMatrix.val_smul,
          symMatInv_val, weightedLaplacianCLM_val, weightSolMap_val hε hS, hkkt₀,
          blockDiag_blockDiagAdj, add_sub_cancel_left])
    exact Matrix.SymMatrix.ext <| by
      simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, Pi.smul_apply, Pi.zero_apply,
        Matrix.SymMatrix.val_sub, Matrix.SymMatrix.val_add, Matrix.SymMatrix.val_smul,
        weightedLaplacianCLM_val, SymTuple.diagAdjCLM_val, symMatInv_val,
        Matrix.SymMatrix.val_zero, weightSolMap_val hε hS, hΛ_eq, ← hkkt₀, sub_self]
  have hkkt_D : weightedLaplacianCLM + SymTuple.diagAdjCLM.comp dΛ +
      ε • ((symMatConjInv C).comp D) = 0 := by
    have h1 := (weightedLaplacianCLM.hasFDerivAt.add (SymTuple.diagAdjCLM.hasFDerivAt.comp w
      hΛ_fderiv)).sub (hinv_diff.const_smul ε)
    rw [hkkt_zero] at h1
    have hu := h1.unique (hasFDerivAt_const (0 : SymMat (Fin p × Fin d)) w)
    rwa [ContinuousLinearMap.neg_comp, smul_neg, sub_neg_eq_add] at hu
  have hD_eq : D = weightDeriv S w ε := ContinuousLinearMap.ext fun h ↦ by
    have heq : weightedLaplacianCLM h + SymTuple.diagAdjCLM (dΛ h) +
        ε • symMatConjInv C (D h) = 0 := by simpa using DFunLike.congr_fun hkkt_D h
    have hconj : symMatConj C (weightedLaplacianCLM h) +
        symMatConj C (SymTuple.diagAdjCLM (dΛ h)) + ε • D h = 0 := by
      simpa only [map_add, map_smul, map_zero, symMatConj_symMatConjInv hC] using
        congrArg (symMatConj C) heq
    have hdΛ : dΛ h = -(phiOpEquiv C hC).symm (SymMat.diagCLM (symMatConj C
        (weightedLaplacianCLM h))) := by
      have h1 := congrArg SymMat.diagCLM hconj
      have hdh : SymMat.diagCLM (D h) = 0 := by simpa using DFunLike.congr_fun hdiag_D h
      simp only [map_add, map_smul, map_zero, hdh, smul_zero, add_zero, ← phiOp_apply] at h1
      rw [← phiOpEquiv_symm_phiOp C hC (dΛ h), eq_neg_of_add_eq_zero_right h1, map_neg]
    rw [hdΛ, map_neg, map_neg, ← sub_eq_add_neg] at hconj
    rw [weightDeriv_eq S w hε hS,
      show D h = ε⁻¹ • (ε • D h) by rw [smul_smul, inv_mul_cancel₀ hε.ne', one_smul],
      eq_neg_of_add_eq_zero_right hconj, smul_neg, neg_smul]; rfl
  exact hD_eq ▸ hD

/-! ### Quantitative Operator Norm Bounds (`eq:opnorm-chi`) -/

section WeightSpectralBounds

open scoped Matrix.Norms.L2Operator

private lemma frobNormSq_mul_le {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq n] (A : Matrix m n ℝ) (X : Matrix n k ℝ) :
    frobNormSq (A * X) ≤ ‖A‖ ^ 2 * frobNormSq X := by
  rw [frobNormSq_apply, frobNormSq_apply, Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
  let xj : EuclideanSpace ℝ n := WithLp.toLp 2 fun r ↦ X r j
  have hsq : ‖A.toEuclideanLin xj‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖xj‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec A xj) 2
  have hL : (∑ i : m, ((A * X) i j) ^ 2) = ‖A.toEuclideanLin xj‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [xj, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hR : (∑ r : n, (X r j) ^ 2) = ‖xj‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; simp [xj]
  simpa only [hL, hR] using hsq

private lemma frobNorm_mul_mul_le {n : Type*} [Fintype n] [DecidableEq n]
    (A X B : Matrix n n ℝ) : frobNorm (A * X * B) ≤ ‖A‖ * frobNorm X * ‖B‖ := by
  have hright : frobNormSq (A * X * B) ≤ frobNormSq (A * X) * ‖B‖ ^ 2 := by
    rw [← frobNormSq_transpose (A * X * B), Matrix.transpose_mul]
    have h := frobNormSq_mul_le Bᵀ (A * X)ᵀ
    rwa [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose,
      frobNormSq_transpose, mul_comm] at h
  rw [frobNorm_def, frobNorm_def]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc frobNormSq (A * X * B) ≤ frobNormSq (A * X) * ‖B‖ ^ 2 := hright
    _ ≤ (‖A‖ ^ 2 * frobNormSq X) * ‖B‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (frobNormSq_mul_le A X) (sq_nonneg _)
    _ = (‖A‖ * Real.sqrt (frobNormSq X) * ‖B‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (frobNormSq_nonneg X)]

private lemma l2_opNorm_cfcSqrt_sq {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : C.PosSemidef) : ‖CFC.sqrt C‖ ^ 2 = ‖C‖ := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (CFC.sqrt C)ᵀ
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
    hC.sqrt_mul_transpose_sqrt, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.l2_opNorm_conjTranspose, ← sq] at h; exact h.symm

private lemma two_mul_sum_lt_frobInner_le {p d : ℕ} (h : WeightTuple p d)
    {K : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ} (hK : K.IsSymm) :
    2 * (∑ i : Fin p, ∑ j : Fin p,
        if i < j then frobInner (h.val i j) (blockOffDiag K i j) else 0) ≤
      Real.sqrt 2 * weightNorm h * frobNorm K := by
  let u : (Fin p × Fin p) × (Fin d × Fin d) → ℝ :=
    fun ⟨⟨i, j⟩, ⟨a, b⟩⟩ ↦ if i < j then h.val i j a b else 0
  let v : (Fin p × Fin p) × (Fin d × Fin d) → ℝ :=
    fun ⟨⟨i, j⟩, ⟨a, b⟩⟩ ↦ if i < j then blockOffDiag K i j a b else 0
  have hL : (∑ i : Fin p, ∑ j : Fin p,
        if i < j then frobInner (h.val i j) (blockOffDiag K i j) else 0) = ∑ q, u q * v q := by
    simp only [u, v, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      by_cases hij : i < j <;> simp [hij, frobInner_apply]
  have h1 : (∑ q, u q ^ 2) = weightNorm h ^ 2 := by
    rw [weightNorm_sq, weightNormSq_eq_sum_lt]; simp only [u, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      by_cases hij : i < j <;> simp [hij, frobNormSq_apply]
  have hv : (∑ q, v q ^ 2) =
      ∑ i : Fin p, ∑ j : Fin p, if i < j then frobNormSq (blockOffDiag K i j) else 0 := by
    simp only [v, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      by_cases hij : i < j <;> simp [hij, frobNormSq_apply]
  have hsw : (∑ i : Fin p, ∑ j : Fin p, if i < j then frobNormSq (blockOffDiag K i j) else 0) =
      ∑ i : Fin p, ∑ j : Fin p, if j < i then frobNormSq (blockOffDiag K i j) else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hij : i < j
    · have htr : blockOffDiag K j i = (blockOffDiag K i j)ᵀ := by
        rw [← blockOffDiag_transpose, hK.eq]
      simp only [hij, ↓reduceIte, htr, frobNormSq_transpose]
    · simp [hij]
  have h2 : (∑ q, v q ^ 2) ≤ 2⁻¹ * frobNorm K ^ 2 := by
    have hadd : (∑ i, ∑ j, if i < j then frobNormSq (blockOffDiag K i j) else 0) +
        (∑ i, ∑ j, if j < i then frobNormSq (blockOffDiag K i j) else 0) ≤ frobNormSq K := by
      rw [frobNormSq_eq_sum_blockOffDiag, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun j _ ↦ ?_
        rcases lt_trichotomy i j with hij | rfl | hij
        · simp [hij, hij.not_gt]
        · simp only [lt_self_iff_false, ↓reduceIte, add_zero]; exact frobNormSq_nonneg _
        · simp [hij, hij.not_gt]
    rw [hv, frobNorm_sq]; linarith
  have hsq : (∑ q, u q * v q) ^ 2 ≤ weightNorm h ^ 2 * (2⁻¹ * frobNorm K ^ 2) :=
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v).trans
      (h1 ▸ mul_le_mul_of_nonneg_left h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  calc 2 * (∑ i, ∑ j, if i < j then frobInner (h.val i j) (blockOffDiag K i j) else 0)
      ≤ 2 * Real.sqrt (weightNorm h ^ 2 * (2⁻¹ * frobNorm K ^ 2)) := by
          rw [hL]; exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hsq) (by norm_num)
    _ = Real.sqrt (2 ^ 2) * Real.sqrt 2⁻¹ * weightNorm h * frobNorm K := by
          rw [Real.sqrt_sq (by norm_num), Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_mul (by norm_num), Real.sqrt_sq (weightNorm_nonneg h),
            Real.sqrt_sq (frobNorm_nonneg K)]; ring
    _ = Real.sqrt 2 * weightNorm h * frobNorm K := by
          rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) ^ 2 * 2⁻¹ = 2 by norm_num]

/-- Spectral operator-norm bound `\|d\chi_{\underline{w}}\|_{\mathrm{op}} \leq \sqrt{2}\,
\|C_{\underline{w}}^{\varepsilon}\|_{\mathrm{op}}^2 / \varepsilon` (`thm:diff-graph`,
`eq:opnorm-chi`). -/
theorem opNorm_weightDeriv_le_opNorm {p d : ℕ} {S : SymTuple p d} (w : WeightTuple p d)
    {ε : ℝ} (hε : 0 < ε) (hS : S ∈ SymTuple.posDefDomain p d) :
    ‖weightDeriv S w ε‖ ≤
      Real.sqrt 2 * ‖weightedSolution w (fun i ↦ (S i).val) ε‖ ^ 2 / ε := by
  set C := jointSolMap p d ε (S, w)
  have hC_eq : C.val = weightedSolution w (fun i ↦ (S i).val) ε := jointSolMap_val w hε hS
  have hC_pd : C.val.PosDef := hC_eq ▸ weightedSolution_posDef w hε (mem_posDefDomain_iff.mp hS)
  rw [← hC_eq]
  have hbound_nonneg : 0 ≤ Real.sqrt 2 * ‖C.val‖ ^ 2 / ε := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hbound_nonneg fun h ↦ ?_
  set K := weightDeriv S w ε h
  have hsqrt_norm : ‖CFC.sqrt C.val‖ ^ 2 = ‖C.val‖ := l2_opNorm_cfcSqrt_sq hC_pd.posSemidef
  have hsqrt_unit : IsUnit (CFC.sqrt C.val).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hC_pd.isStrictlyPositive.isUnit_cfcSqrt C.val)
  have hK_fac : K.val = CFC.sqrt C.val * (CFC.sqrt C.val⁻¹ * K.val * CFC.sqrt C.val⁻¹) *
      CFC.sqrt C.val := by
    simp only [← hC_pd.posSemidef.inv_sqrt, Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul _ hsqrt_unit, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hsqrt_unit, Matrix.one_mul]
  have hL1 : ⟪ε • symMatConjInv C K, K⟫ =
      ε * frobNormSq (CFC.sqrt C.val⁻¹ * K.val * CFC.sqrt C.val⁻¹) := by
    rw [inner_smul_left, starRingEnd_apply, star_trivial, symMat_inner_eq_frobInner,
      frobInner_eq_trace_mul_of_isSymm K.isSymm, symMatConjInv_val]; congr 1
    have hS_herm : (CFC.sqrt C.val⁻¹ * K.val * CFC.sqrt C.val⁻¹).IsHermitian :=
      Matrix.isHermitian_sqrt_mul_mul_sqrt C.val⁻¹ (Matrix.isHermitian_iff_isSymm.mpr K.isSymm)
    rw [frobNormSq_def, frobInner_def, hS_herm.isSymm.eq,
      hC_pd.inv.posSemidef.trace_sqrt_mul_mul_sqrt_mul_self K.val]
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm C.val⁻¹ (K.val * C.val⁻¹ * K.val)
  have hK_diag : ∀ i, blockDiag K.val i = 0 := fun i ↦ by
    simpa only [SymMat.diagCLM_apply_val, PiLp.zero_apply, Matrix.SymMatrix.val_zero] using
      congrArg (fun T : SymTuple p d ↦ (T i).val) (diagCLM_weightDeriv w hε hS h)
  have hinner_eq := congrArg (fun X ↦ ⟪X, K⟫) (weightDeriv_kkt_eq w hε hS h)
  rw [inner_add_left, hL1, inner_diagAdjCLM, diagCLM_weightDeriv w hε hS h, inner_zero_right,
    add_zero, inner_neg_left, symMat_inner_eq_frobInner, weightedLaplacianCLM_val,
    frobInner_weightedLaplacian_eq h K.isSymm] at hinner_eq
  simp only [hK_diag, frobInner_zero_right, Finset.sum_const_zero, zero_sub, neg_neg] at hinner_eq
  have hεM : ε * frobNormSq (CFC.sqrt C.val⁻¹ * K.val * CFC.sqrt C.val⁻¹) ≤
      Real.sqrt 2 * weightNorm h * frobNorm K.val :=
    hinner_eq ▸ two_mul_sum_lt_frobInner_le h K.isSymm
  have hK_le : frobNorm K.val ≤
      ‖C.val‖ * frobNorm (CFC.sqrt C.val⁻¹ * K.val * CFC.sqrt C.val⁻¹) := by
    conv_lhs => rw [hK_fac]
    exact (frobNorm_mul_mul_le _ _ _).trans_eq (by rw [← hsqrt_norm, sq]; ring)
  have hK_sq : frobNorm K.val ^ 2 ≤
      ‖C.val‖ ^ 2 * frobNormSq (CFC.sqrt C.val⁻¹ * K.val * CFC.sqrt C.val⁻¹) := by
    simpa only [mul_pow, frobNorm_sq] using pow_le_pow_left₀ (frobNorm_nonneg _) hK_le 2
  have h1 := mul_le_mul_of_nonneg_left hK_sq hε.le; rw [mul_left_comm] at h1
  have h2 := mul_le_mul_of_nonneg_left hεM (sq_nonneg ‖C.val‖)
  rw [symMat_norm_eq_frobNorm, WeightTuple.norm_eq_weightNorm]
  rcases eq_or_lt_of_le (frobNorm_nonneg K.val) with hK0 | hKpos
  · rw [← hK0]; exact mul_nonneg hbound_nonneg (weightNorm_nonneg h)
  · have hlin : ε * frobNorm K.val ≤ Real.sqrt 2 * ‖C.val‖ ^ 2 * weightNorm h := by nlinarith
    exact ((le_div_iff₀' hε).mpr hlin).trans_eq (div_mul_eq_mul_div _ _ _).symm

private lemma posDef_of_spectralBand {p d : ℕ} {S : Fin p → Matrix (Fin d) (Fin d) ℝ}
    {σMinSq σMaxSq : ℝ} (hσMin : 0 < σMinSq) (hS : S ∈ SpectralBandSet p d σMinSq σMaxSq) :
    ∀ i : Fin p, (S i).PosDef := fun i ↦ by
  obtain ⟨hSymm, hLow, _⟩ := (mem_spectralBandSet_iff.mp hS) i
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hSymm)
    fun x hx ↦ ?_
  have h0 := hLow.dotProduct_mulVec_nonneg x
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at h0
  exact lt_of_lt_of_le (mul_pos hσMin (by simpa using Matrix.dotProduct_star_self_pos_iff.mpr hx))
    h0

/-- Quantitative `\lambda_+` operator-norm bound `\|d\chi_{\underline{w}}\|_{\mathrm{op}} \leq
\sqrt{2}\,\lambda_+^2 / \varepsilon` (`thm:diff-graph`, `eq:opnorm-chi`). -/
theorem opNorm_weightDeriv_le {p d : ℕ} (w : WeightTuple p d) {S : SymTuple p d}
    {ε σMinSq σMaxSq δMax : ℝ} (hε : 0 < ε) (hσMin : 0 < σMinSq) (hσMax : 0 ≤ σMaxSq)
    (hS : (fun i ↦ (S i).val) ∈ SpectralBandSet p d σMinSq σMaxSq)
    (hδ : ∀ i : Fin p, ∑ j ∈ Finset.univ.filter (· ≠ i), ‖w.val i j‖ ≤ δMax) :
    ‖weightDeriv S w ε‖ ≤ Real.sqrt 2 * (lambdaPlus p δMax σMaxSq ε) ^ 2 / ε := by
  have hsq : ‖weightedSolution w (fun i ↦ (S i).val) ε‖ ^ 2 ≤
      (lambdaPlus p δMax σMaxSq ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
    (l2_opNorm_weightedSolution_le_lambdaPlus w hε hσMin hσMax hS hδ) 2
  exact (opNorm_weightDeriv_le_opNorm w hε (mem_posDefDomain_iff.mpr
    (posDef_of_spectralBand hσMin hS))).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)) hε.le)

/-! ### Graph Misspecification Bounds (`rem:misspec`, `eq:lipschitz-graph`) -/

/-- Degree-constrained global Lipschitz stability in the weights (`rem:misspec`,
`eq:lipschitz-graph`). -/
theorem lipschitz_weightSolMap_of_degree_le {p d : ℕ} (w₁ w₂ : WeightTuple p d)
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε σMinSq σMaxSq δMax : ℝ}
    (hε : 0 < ε) (hσMin : 0 < σMinSq) (hσMax : 0 ≤ σMaxSq)
    (hS : S ∈ SpectralBandSet p d σMinSq σMaxSq)
    (hδ₁ : ∀ i : Fin p, ∑ j ∈ Finset.univ.filter (· ≠ i), ‖w₁.val i j‖ ≤ δMax)
    (hδ₂ : ∀ i : Fin p, ∑ j ∈ Finset.univ.filter (· ≠ i), ‖w₂.val i j‖ ≤ δMax) :
    frobNorm (weightedSolution w₁ S ε - weightedSolution w₂ S ε) ≤
      (Real.sqrt 2 * (lambdaPlus p δMax σMaxSq ε) ^ 2 / ε) * weightNorm (w₁ - w₂) := by
  let S_tup : SymTuple p d := WithLp.toLp 2 fun i ↦ ⟨S i, ((mem_spectralBandSet_iff.mp hS) i).1⟩
  have hS_tup : (fun i ↦ (S_tup i).val) = S := rfl
  have hS_pd := mem_posDefDomain_iff.mpr (posDef_of_spectralBand hσMin (hS_tup ▸ hS))
  have hD_conv : Convex ℝ {w : WeightTuple p d |
      ∀ i : Fin p, ∑ j ∈ Finset.univ.filter (· ≠ i), ‖w.val i j‖ ≤ δMax} :=
    fun u hu v hv a b ha hb hab i ↦ (Finset.sum_le_sum fun j _ ↦ by
      simp only [WeightTuple.val_add, WeightTuple.val_smul]
      exact (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])).trans <| by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact (add_le_add (mul_le_mul_of_nonneg_left (hu i) ha)
        (mul_le_mul_of_nonneg_left (hv i) hb)).trans_eq (by rw [← add_mul, hab, one_mul])
  simpa only [symMat_norm_eq_frobNorm, Matrix.SymMatrix.val_sub, weightSolMap_val hε hS_pd, hS_tup,
    WeightTuple.norm_eq_weightNorm] using
    hD_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := weightSolMap S_tup ε)
      (f' := fun w ↦ weightDeriv S_tup w ε)
      (C := Real.sqrt 2 * (lambdaPlus p δMax σMaxSq ε) ^ 2 / ε)
      (fun w _ ↦ (hasFDerivAt_weightSolMap w hε hS_pd).hasFDerivWithinAt)
      (fun w hw ↦ opNorm_weightDeriv_le w hε hσMin hσMax (hS_tup ▸ hS) hw) hδ₂ hδ₁

/-- Unconstrained global Lipschitz stability on `\mathcal{W}_d` using
`\lambda_+ \leq p\,\sigma_{\max}^2` (`rem:misspec`, `eq:lipschitz-graph`). -/
theorem lipschitz_weightSolMap {p d : ℕ} (w₁ w₂ : WeightTuple p d)
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε σMinSq σMaxSq : ℝ}
    (hε : 0 < ε) (hσMin : 0 < σMinSq) (hσMax : 0 ≤ σMaxSq)
    (hS : S ∈ SpectralBandSet p d σMinSq σMaxSq) :
    frobNorm (weightedSolution w₁ S ε - weightedSolution w₂ S ε) ≤
      (Real.sqrt 2 * ((p : ℝ) * σMaxSq) ^ 2 / ε) * weightNorm (w₁ - w₂) := by
  let f : Fin p → ℝ := fun k ↦ ∑ j ∈ Finset.univ.filter (· ≠ k), ‖w₁.val k j‖ +
    ∑ j ∈ Finset.univ.filter (· ≠ k), ‖w₂.val k j‖
  let δMax : ℝ := ∑ k : Fin p, f k
  have hδ₁ : ∀ i : Fin p, ∑ j ∈ Finset.univ.filter (· ≠ i), ‖w₁.val i j‖ ≤ δMax := fun i ↦
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).trans
      (Finset.single_le_sum (fun k _ ↦ show 0 ≤ f k by positivity) (Finset.mem_univ i))
  have hδ₂ : ∀ i : Fin p, ∑ j ∈ Finset.univ.filter (· ≠ i), ‖w₂.val i j‖ ≤ δMax := fun i ↦
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).trans
      (Finset.single_le_sum (fun k _ ↦ show 0 ≤ f k by positivity) (Finset.mem_univ i))
  have hconst : Real.sqrt 2 * (lambdaPlus p δMax σMaxSq ε) ^ 2 / ε ≤
      Real.sqrt 2 * ((p : ℝ) * σMaxSq) ^ 2 / ε := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (lambdaPlus_nonneg hσMax hε.le)
      (lambdaPlus_le_card_mul hσMax) 2) (Real.sqrt_nonneg _)) hε.le
  exact (lipschitz_weightSolMap_of_degree_le w₁ w₂ hε hσMin hσMax hS hδ₁ hδ₂).trans
    (mul_le_mul_of_nonneg_right hconst (weightNorm_nonneg _))

/-- Weight tuple obtained by deleting edges in `E` (`rem:misspec`). -/
def deleteEdgesWeight {p d : ℕ} (w : WeightTuple p d) (E : Finset (Sym2 (Fin p))) :
    WeightTuple p d where
  val i j := if s(i, j) ∈ E then 0 else w.val i j
  diag_zero i := by split_ifs <;> simp [w.diag_zero i]
  symm i j := by rw [Sym2.eq_swap]; split_ifs <;> simp [w.symm i j]

@[simp] lemma deleteEdgesWeight_val {p d : ℕ} (w : WeightTuple p d) (E : Finset (Sym2 (Fin p)))
    (i j : Fin p) :
    (deleteEdgesWeight w E).val i j = if s(i, j) ∈ E then 0 else w.val i j := by rfl

/-- Weight tuple obtained by reversing interaction signs on edges in `E` (`rem:misspec`). -/
def reverseSignsWeight {p d : ℕ} (w : WeightTuple p d) (E : Finset (Sym2 (Fin p))) :
    WeightTuple p d where
  val i j := if s(i, j) ∈ E then -w.val i j else w.val i j
  diag_zero i := by split_ifs <;> simp [w.diag_zero i]
  symm i j := by rw [Sym2.eq_swap]; split_ifs <;> simp [w.symm i j, Matrix.transpose_neg]

@[simp] lemma reverseSignsWeight_val {p d : ℕ} (w : WeightTuple p d) (E : Finset (Sym2 (Fin p)))
    (i j : Fin p) : (reverseSignsWeight w E).val i j =
      if s(i, j) ∈ E then -w.val i j else w.val i j := by rfl

private lemma weightDegree_le_of_lt {p d : ℕ} {w₁ w₂ : WeightTuple p d} {δMax : ℝ}
    (hδ₁ : ∀ i : Fin p, ∑ j ∈ Finset.univ.filter (· ≠ i), ‖w₁.val i j‖ ≤ δMax)
    (hlt : ∀ i j : Fin p, i < j → ‖w₂.val i j‖ ≤ ‖w₁.val i j‖) (i : Fin p) :
    ∑ j ∈ Finset.univ.filter (· ≠ i), ‖w₂.val i j‖ ≤ δMax := by
  refine (Finset.sum_le_sum fun j hj ↦ ?_).trans (hδ₁ i)
  rcases lt_or_gt_of_ne (Finset.mem_filter.mp hj).2.symm with h1 | h2
  · exact hlt i j h1
  · rw [w₂.symm j i, w₁.symm j i, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose,
      Matrix.l2_opNorm_conjTranspose]; exact hlt j i h2

/-- Coupling perturbation bound when deleting a subset `E` of edges (`rem:misspec`). -/
theorem misspec_deleteEdges_bound {p d : ℕ} (w₁ w₂ : WeightTuple p d)
    (E : Finset (Sym2 (Fin p))) {S : Fin p → Matrix (Fin d) (Fin d) ℝ}
    {ε σMinSq σMaxSq δMax : ℝ} (hε : 0 < ε) (hσMin : 0 < σMinSq) (hσMax : 0 ≤ σMaxSq)
    (hS : S ∈ SpectralBandSet p d σMinSq σMaxSq)
    (hδ₁ : ∀ i : Fin p, ∑ j ∈ Finset.univ.filter (· ≠ i), ‖w₁.val i j‖ ≤ δMax)
    (hdel : ∀ i j : Fin p, i < j → s(i, j) ∈ E → w₂.val i j = 0)
    (hkeep : ∀ i j : Fin p, i < j → s(i, j) ∉ E → w₂.val i j = w₁.val i j) :
    frobNorm (weightedSolution w₁ S ε - weightedSolution w₂ S ε) ≤
      (Real.sqrt 2 * (lambdaPlus p δMax σMaxSq ε) ^ 2 / ε) *
        Real.sqrt (∑ i : Fin p, ∑ j : Fin p,
          if i < j ∧ s(i, j) ∈ E then frobNormSq (w₁.val i j) else 0) := by
  have hδ₂ := weightDegree_le_of_lt hδ₁ fun i j hij ↦ by
    by_cases he : s(i, j) ∈ E <;> [rw [hdel i j hij he, norm_zero]; rw [hkeep i j hij he]]
    exact norm_nonneg _
  have hdiff : weightNormSq (w₁ - w₂) = ∑ i : Fin p, ∑ j : Fin p,
      if i < j ∧ s(i, j) ∈ E then frobNormSq (w₁.val i j) else 0 := by
    rw [weightNormSq_eq_sum_lt]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      by_cases hij : i < j <;> by_cases he : s(i, j) ∈ E <;>
        simp [hij, he, fun h1 h2 ↦ hdel i j h1 h2, fun h1 h2 ↦ hkeep i j h1 h2]
  rw [← hdiff, ← weightNorm_def]
  exact lipschitz_weightSolMap_of_degree_le w₁ w₂ hε hσMin hσMax hS hδ₁ hδ₂

/-- Coupling perturbation bound when reversing interaction signs on `E` (`rem:misspec`). -/
theorem misspec_reverseSigns_bound {p d : ℕ} (w₁ w₂ : WeightTuple p d)
    (E : Finset (Sym2 (Fin p))) {S : Fin p → Matrix (Fin d) (Fin d) ℝ}
    {ε σMinSq σMaxSq δMax : ℝ} (hε : 0 < ε) (hσMin : 0 < σMinSq) (hσMax : 0 ≤ σMaxSq)
    (hS : S ∈ SpectralBandSet p d σMinSq σMaxSq)
    (hδ₁ : ∀ i : Fin p, ∑ j ∈ Finset.univ.filter (· ≠ i), ‖w₁.val i j‖ ≤ δMax)
    (hrev : ∀ i j : Fin p, i < j → s(i, j) ∈ E → w₂.val i j = -w₁.val i j)
    (hkeep : ∀ i j : Fin p, i < j → s(i, j) ∉ E → w₂.val i j = w₁.val i j) :
    frobNorm (weightedSolution w₁ S ε - weightedSolution w₂ S ε) ≤
      (2 * Real.sqrt 2 * (lambdaPlus p δMax σMaxSq ε) ^ 2 / ε) *
        Real.sqrt (∑ i : Fin p, ∑ j : Fin p,
          if i < j ∧ s(i, j) ∈ E then frobNormSq (w₁.val i j) else 0) := by
  have hδ₂ := weightDegree_le_of_lt hδ₁ fun i j hij ↦ by
    by_cases he : s(i, j) ∈ E <;> [rw [hrev i j hij he, norm_neg]; rw [hkeep i j hij he]]
  have hdiff : weightNormSq (w₁ - w₂) = 4 * ∑ i : Fin p, ∑ j : Fin p,
      if i < j ∧ s(i, j) ∈ E then frobNormSq (w₁.val i j) else 0 := by
    rw [weightNormSq_eq_sum_lt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i < j
      · by_cases he : s(i, j) ∈ E
        · have hw : w₁.val i j - w₂.val i j = (2 : ℝ) • w₁.val i j := by
            rw [hrev i j hij he, sub_neg_eq_add, two_smul]
          simp only [hij, he, and_self, ↓reduceIte, WeightTuple.val_sub, hw, ← frobNorm_sq,
            frobNorm_smul, mul_pow]; norm_num
        · simp [hij, he, hkeep i j hij he]
      · simp [hij]
  have hwn : weightNorm (w₁ - w₂) = 2 * Real.sqrt (∑ i : Fin p, ∑ j : Fin p,
      if i < j ∧ s(i, j) ∈ E then frobNormSq (w₁.val i j) else 0) := by
    rw [weightNorm_def, hdiff, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  exact (lipschitz_weightSolMap_of_degree_le w₁ w₂ hε hσMin hσMax hS hδ₁ hδ₂).trans_eq
    (by rw [hwn]; ring)

end WeightSpectralBounds

/-! ### Joint Differential (`rem:joint-differential`) -/

/-- Additive joint Fréchet differential `d\Theta_{(\underline{\Sigma}, \underline{w})}
(\underline{H}, \underline{h}) = d\varphi_{\underline{\Sigma}, \underline{w}}(\underline{H}) +
d\chi_{\underline{\Sigma}, \underline{w}}(\underline{h})` (`rem:joint-differential`). -/
theorem hasFDerivAt_jointSolMap {p d : ℕ} {S : SymTuple p d} (w : WeightTuple p d) {ε : ℝ}
    (hε : 0 < ε) (hS : S ∈ SymTuple.posDefDomain p d) :
    HasFDerivAt (jointSolMap p d ε)
      ((marginalDeriv w S ε).coprod (weightDeriv S w ε)) (S, w) := by
  have hdiff : DifferentiableAt ℝ (jointSolMap p d ε) (S, w) :=
    ((contDiffOn_jointSolMap hε).differentiableOn one_ne_zero).differentiableAt
      (((isOpen_posDefDomain p d).prod isOpen_univ).mem_nhds ⟨hS, trivial⟩)
  have hD := hdiff.hasFDerivAt
  have hcomp₁ := (hD.comp S ((hasFDerivAt_id S).prodMk (hasFDerivAt_const w S))).unique
    (hasFDerivAt_marginalSolMap w hε hS)
  have hcomp₂ := (hD.comp w ((hasFDerivAt_const S w).prodMk (hasFDerivAt_id w))).unique
    (hasFDerivAt_weightSolMap w hε hS)
  refine hD.congr_fderiv (ContinuousLinearMap.ext fun ⟨H, h⟩ ↦ ?_)
  change fderiv ℝ (jointSolMap p d ε) (S, w) (H, h) = marginalDeriv w S ε H + weightDeriv S w ε h
  rw [show (H, h) = (H, (0 : WeightTuple p d)) + ((0 : SymTuple p d), h) by ext <;> simp,
    map_add, ← hcomp₁, ← hcomp₂]; rfl

theorem fderiv_jointSolMap_apply {p d : ℕ} {S : SymTuple p d} (w : WeightTuple p d) {ε : ℝ}
    (hε : 0 < ε) (hS : S ∈ SymTuple.posDefDomain p d) (H : SymTuple p d) (h : WeightTuple p d) :
    fderiv ℝ (jointSolMap p d ε) (S, w) (H, h) = marginalDeriv w S ε H + weightDeriv S w ε h := by
  rw [(hasFDerivAt_jointSolMap w hε hS).fderiv]; rfl

end

end Papers.arxiv_2610_40070
