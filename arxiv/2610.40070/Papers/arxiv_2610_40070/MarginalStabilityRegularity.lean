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

public import Papers.arxiv_2610_40070.MarginalStabilityCore
public import Mathlib.Analysis.InnerProductSpace.Spectrum

import PaperLib.Statistics.Multivariate.MatrixNormalMLE
import Mathlib.Analysis.Calculus.ImplicitContDiff
import TauCeti.Analysis.Matrix.PosDef

/-!
# Implicit Regularity, Exact Marginal Differential, and Differential Structure

This module establishes the `C^1` regularity and injectivity of the joint and marginal entropic
OT covariance solution maps (`thm:regularity-implicit`, `rem:joint-differential`), derives the
exact Fréchet derivative `marginalDeriv` (`eq:diff-exact`), specializes to graph couplings
(`graphSolMap`), and proves the structural identities of `lem:diff-structure`.

## Main declarations

* `jointImplicitFun`, `marginalDeriv`, `marginalDeriv_eq`, `marginalDeriv_apply_val`
* `contDiffOn_jointSolMap`, `hasFDerivAt_marginalSolMap`, `contDiffOn_marginalSolMap`,
  `marginalSolMap_injectiveOn`
* `graphSolMap`, `graphSolMap_val`, `contDiffOn_graphSolMap`, `graphSolMap_injectiveOn`,
  `hasFDerivAt_graphSolMap`
* `symMatSq`, `diagCLM_comp_marginalDeriv`, `diagCLM_compL_marginalDeriv`, `marginalDeriv_gram`,
  `marginalDeriv_adjoint_comp_self`, `opNorm_marginalDeriv_sq_eq`,
  `opNorm_marginalDeriv_sq_eq_max_eigenvalue`, `opNorm_marginalDeriv_sq_eq_sSup_rayleigh`,
  `norm_le_marginalDeriv`, `norm_sq_le_inner_marginalDeriv_gram`, `one_le_opNorm_marginalDeriv`

## Source correspondence

* Section 3.1 (`multimargins_main.tex:300-329`): `thm:regularity-implicit`, `eq:diff-exact`,
  `rem:joint-differential`.
* Appendix A.4 (`appendix.tex:367-391`): `lem:diff-structure`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2610_40070

open Matrix Filter Topology
open scoped RealInnerProductSpace MatrixOrder

public section

/-! ### Implicit KKT Formulation and Exact Marginal Differential -/

private noncomputable def weightedLaplacianCLM {p d : ℕ} :
    WeightTuple p d →L[ℝ] SymMat (Fin p × Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun w := ⟨weightedLaplacian w, weightedLaplacian_isSymm w⟩
      map_add' _ _ := Matrix.SymMatrix.ext (weightedLaplacian_add _ _)
      map_smul' _ _ := Matrix.SymMatrix.ext (weightedLaplacian_smul _ _) }

private lemma weightedLaplacianCLM_val {p d : ℕ} (w : WeightTuple p d) :
    (weightedLaplacianCLM w).val = weightedLaplacian w := by rfl

/-- Implicit KKT map `((S, w), (C, Λ)) ↦ (L_w + \mathrm{diag}^*(Λ) - ε C^{-1},
\mathrm{diag}(C) - S)` (`eq:equation_implicit`). -/
noncomputable def jointImplicitFun (p d : ℕ) (ε : ℝ) :
    (SymTuple p d × WeightTuple p d) × (SymMat (Fin p × Fin d) × SymTuple p d) →
      SymMat (Fin p × Fin d) × SymTuple p d
  | ((S, w), (C, Λ)) =>
    (weightedLaplacianCLM w + SymTuple.diagAdjCLM Λ - ε • Matrix.symInv C,
      SymMat.diagCLM C - S)

private noncomputable def symMatConjInv {n : Type*} [Fintype n] [DecidableEq n] (C : SymMat n) :
    SymMat n →L[ℝ] SymMat n :=
  LinearMap.toContinuousLinearMap
    { toFun K := Matrix.SymMatrix.symmetrizeCLM (fun i j ↦ (C.val⁻¹ * K.val * C.val⁻¹) i j)
      map_add' K₁ K₂ := by
        have h : (fun i j ↦ (C.val⁻¹ * (K₁ + K₂).val * C.val⁻¹) i j) =
            (fun i j ↦ (C.val⁻¹ * K₁.val * C.val⁻¹) i j) +
              (fun i j ↦ (C.val⁻¹ * K₂.val * C.val⁻¹) i j) := by
          ext i j
          simp only [Matrix.SymMatrix.val_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply,
            Pi.add_apply]
        rw [h]
        exact (Matrix.SymMatrix.symmetrizeCLM (n := n)).map_add _ _
      map_smul' r K := by
        have h : (fun i j ↦ (C.val⁻¹ * (r • K).val * C.val⁻¹) i j) =
            r • (fun i j ↦ (C.val⁻¹ * K.val * C.val⁻¹) i j) := by
          ext i j
          simp only [Matrix.SymMatrix.val_smul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.smul_apply, Pi.smul_apply]
        rw [h]
        exact (Matrix.SymMatrix.symmetrizeCLM (n := n)).map_smul r _ }

private lemma symMatConjInv_val {n : Type*} [Fintype n] [DecidableEq n]
    (C K : SymMat n) :
    (symMatConjInv C K).val = C.val⁻¹ * K.val * C.val⁻¹ := by
  change (Matrix.SymMatrix.symmetrizeCLM (fun i j ↦ (C.val⁻¹ * K.val * C.val⁻¹) i j)).val = _
  rw [Matrix.SymMatrix.symmetrizeCLM_apply]
  refine Matrix.SymMatrix.val_symmetrize_of_isSymm ?_
  have hCi : C.val⁻¹.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, C.isSymm.eq]
  change (C.val⁻¹ * K.val * C.val⁻¹).IsSymm
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hCi.eq, K.isSymm.eq,
    Matrix.mul_assoc]

section Calculus

open scoped Matrix.Norms.Operator NNReal

private noncomputable def symToMatrixOp (n : Type*) [Fintype n] :
    SymMat n →L[ℝ] Matrix n n ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.SymMatrix.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (Fintype.card n : ℝ) fun A ↦ by
      rw [Matrix.linfty_opNorm_def]
      have h1 : ∀ i j : n, ‖A.val i j‖ ≤ ‖A‖ := fun i j ↦ by
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg A)]
        refine Real.sqrt_le_sqrt ?_
        rw [Matrix.SymMatrix.norm_sq_eq_sum_sq]
        exact (Finset.single_le_sum (f := fun b ↦ A.val i b ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ j)).trans (Finset.single_le_sum
          (f := fun a ↦ ∑ b, A.val a b ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
      have h2 : Finset.univ.sup (fun i ↦ ∑ j, ‖A.val i j‖₊) ≤
          (Fintype.card n : ℝ≥0) * ‖A‖₊ := by
        refine Finset.sup_le fun i _ ↦ ?_
        calc ∑ j : n, ‖A.val i j‖₊
            ≤ ∑ _j : n, ‖A‖₊ := Finset.sum_le_sum fun j _ ↦ by exact_mod_cast h1 i j
          _ = (Fintype.card n : ℝ≥0) * ‖A‖₊ := by simp
      exact_mod_cast h2

private lemma symToMatrixOp_apply {n : Type*} [Fintype n] (A : SymMat n) :
    symToMatrixOp n A = A.val := rfl

private noncomputable def matrixToSymCLM (n : Type*) [Fintype n] :
    Matrix n n ℝ →L[ℝ] SymMat n :=
  Matrix.SymMatrix.symmetrizeCLM.comp
    (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
      LinearMap.mkContinuous
        { toFun := fun A : Matrix n n ℝ ↦ A i j
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        1 fun A ↦ by
          rw [one_mul, Matrix.linfty_opNorm_def]
          have h1 : ‖A i j‖₊ ≤ ∑ j', ‖A i j'‖₊ :=
            Finset.single_le_sum (f := fun j' ↦ ‖A i j'‖₊) (fun _ _ ↦ bot_le)
              (Finset.mem_univ j)
          have h2 : (∑ j', ‖A i j'‖₊) ≤ Finset.univ.sup fun i' ↦ ∑ j', ‖A i' j'‖₊ :=
            Finset.le_sup (f := fun i' ↦ ∑ j', ‖A i' j'‖₊) (Finset.mem_univ i)
          exact_mod_cast h1.trans h2)

private lemma matrixToSymCLM_apply {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    matrixToSymCLM n M = Matrix.SymMatrix.symmetrizeCLM (fun i j ↦ M i j) := rfl

private lemma matrixToSymCLM_inv_eq {n : Type*} [Fintype n] [DecidableEq n] :
    (fun C : SymMat n ↦ matrixToSymCLM n (symToMatrixOp n C)⁻¹) =
      (Matrix.symInv : SymMat n → SymMat n) := by
  funext C
  refine Matrix.SymMatrix.ext ?_
  rw [matrixToSymCLM_apply, symToMatrixOp_apply, Matrix.SymMatrix.symmetrizeCLM_apply,
    Matrix.val_symInv]
  refine Matrix.SymMatrix.val_symmetrize_of_isSymm ?_
  change C.val⁻¹.IsSymm
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, C.isSymm.eq]

private lemma hasFDerivAt_symInv {n : Type*} [Fintype n] [DecidableEq n]
    {C₀ : SymMat n} (hC₀ : C₀.val.PosDef) :
    HasFDerivAt (Matrix.symInv : SymMat n → SymMat n) (-symMatConjInv C₀) C₀ := by
  have hunit : IsUnit C₀.val.det := isUnit_iff_ne_zero.mpr hC₀.det_pos.ne'
  have hinv := ProbabilityTheory.hasFDerivAt_matrix_inv hunit
  rw [← symToMatrixOp_apply (n := n) C₀] at hinv
  have hcomp := (matrixToSymCLM n).hasFDerivAt.comp C₀
    (hinv.comp C₀ (symToMatrixOp n).hasFDerivAt)
  have heq : (⇑(matrixToSymCLM n) ∘ (fun X : Matrix n n ℝ ↦ X⁻¹) ∘ ⇑(symToMatrixOp n)) =
      (Matrix.symInv : SymMat n → SymMat n) := matrixToSymCLM_inv_eq
  rw [heq] at hcomp
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun K ↦ Matrix.SymMatrix.ext ?_)
  change (matrixToSymCLM n (-((symToMatrixOp n C₀)⁻¹ *
    symToMatrixOp n K * (symToMatrixOp n C₀)⁻¹))).val = -(symMatConjInv C₀ K).val
  rw [symToMatrixOp_apply, symToMatrixOp_apply, map_neg, Matrix.SymMatrix.val_neg,
    matrixToSymCLM_apply]
  congr 1

private lemma contDiffAt_symInv {n : Type*} [Fintype n] [DecidableEq n]
    {C₀ : SymMat n} (hC₀ : C₀.val.PosDef) :
    ContDiffAt ℝ 1 (Matrix.symInv : SymMat n → SymMat n) C₀ := by
  have hu : IsUnit C₀.val := C₀.val.isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr hC₀.det_pos.ne')
  have hring : ContDiffAt ℝ 1 (fun X : Matrix n n ℝ ↦ X⁻¹) (symToMatrixOp n C₀) := by
    have hfun : (fun X : Matrix n n ℝ ↦ X⁻¹) = Ring.inverse :=
      funext fun X ↦ Matrix.nonsing_inv_eq_ringInverse X
    rw [hfun, symToMatrixOp_apply]
    simpa only [IsUnit.unit_spec] using contDiffAt_ringInverse ℝ (n := 1) hu.unit
  have hcomp := (matrixToSymCLM n).contDiff.contDiffAt.comp C₀
    (hring.comp C₀ (symToMatrixOp n).contDiff.contDiffAt)
  have heq : (⇑(matrixToSymCLM n) ∘ (fun X : Matrix n n ℝ ↦ X⁻¹) ∘ ⇑(symToMatrixOp n)) =
      (Matrix.symInv : SymMat n → SymMat n) := matrixToSymCLM_inv_eq
  exact heq ▸ hcomp

end Calculus

private noncomputable def jointImplicitDeriv {p d : ℕ} (ε : ℝ) (C₀ : SymMat (Fin p × Fin d)) :
    (SymTuple p d × WeightTuple p d) × (SymMat (Fin p × Fin d) × SymTuple p d) →L[ℝ]
      SymMat (Fin p × Fin d) × SymTuple p d :=
  let projS : (SymTuple p d × WeightTuple p d) × (SymMat (Fin p × Fin d) × SymTuple p d) →L[ℝ]
      SymTuple p d :=
    (ContinuousLinearMap.fst ℝ (SymTuple p d) (WeightTuple p d)).comp
      (ContinuousLinearMap.fst ℝ _ _)
  let projW : (SymTuple p d × WeightTuple p d) × (SymMat (Fin p × Fin d) × SymTuple p d) →L[ℝ]
      WeightTuple p d :=
    (ContinuousLinearMap.snd ℝ (SymTuple p d) (WeightTuple p d)).comp
      (ContinuousLinearMap.fst ℝ _ _)
  let projC : (SymTuple p d × WeightTuple p d) × (SymMat (Fin p × Fin d) × SymTuple p d) →L[ℝ]
      SymMat (Fin p × Fin d) :=
    (ContinuousLinearMap.fst ℝ (SymMat (Fin p × Fin d)) (SymTuple p d)).comp
      (ContinuousLinearMap.snd ℝ _ _)
  let projΛ : (SymTuple p d × WeightTuple p d) × (SymMat (Fin p × Fin d) × SymTuple p d) →L[ℝ]
      SymTuple p d :=
    (ContinuousLinearMap.snd ℝ (SymMat (Fin p × Fin d)) (SymTuple p d)).comp
      (ContinuousLinearMap.snd ℝ _ _)
  (weightedLaplacianCLM.comp projW + SymTuple.diagAdjCLM.comp projΛ +
    ε • (symMatConjInv C₀).comp projC).prod (SymMat.diagCLM.comp projC - projS)

private lemma hasFDerivAt_jointImplicitFun {p d : ℕ} (ε : ℝ)
    (S₀ : SymTuple p d) (w₀ : WeightTuple p d)
    {C₀ : SymMat (Fin p × Fin d)} (hC₀ : C₀.val.PosDef) (Λ₀ : SymTuple p d) :
    HasFDerivAt (jointImplicitFun p d ε) (jointImplicitDeriv ε C₀) ((S₀, w₀), (C₀, Λ₀)) := by
  let x₀ := ((S₀, w₀), (C₀, Λ₀))
  let projS : (SymTuple p d × WeightTuple p d) × (SymMat (Fin p × Fin d) × SymTuple p d) →L[ℝ]
      SymTuple p d :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  let projW : (SymTuple p d × WeightTuple p d) × (SymMat (Fin p × Fin d) × SymTuple p d) →L[ℝ]
      WeightTuple p d :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  let projC : (SymTuple p d × WeightTuple p d) × (SymMat (Fin p × Fin d) × SymTuple p d) →L[ℝ]
      SymMat (Fin p × Fin d) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let projΛ : (SymTuple p d × WeightTuple p d) × (SymMat (Fin p × Fin d) × SymTuple p d) →L[ℝ]
      SymTuple p d :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have h1 := ((weightedLaplacianCLM.comp projW).hasFDerivAt (x := x₀)).add
    ((SymTuple.diagAdjCLM.comp projΛ).hasFDerivAt (x := x₀)) |>.sub
    (((hasFDerivAt_symInv hC₀).comp x₀ projC.hasFDerivAt).const_smul ε)
  have h2 := ((SymMat.diagCLM.comp projC).hasFDerivAt (x := x₀)).sub (projS.hasFDerivAt (x := x₀))
  refine (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun ⟨⟨H, h⟩, ⟨K, V⟩⟩ ↦ ?_)
  ext <;> simp [jointImplicitDeriv, projS, projW, projC, projΛ, add_assoc, sub_eq_add_neg]

private lemma contDiffAt_jointImplicitFun {p d : ℕ} (ε : ℝ)
    (S₀ : SymTuple p d) (w₀ : WeightTuple p d)
    {C₀ : SymMat (Fin p × Fin d)} (hC₀ : C₀.val.PosDef) (Λ₀ : SymTuple p d) :
    ContDiffAt ℝ 1 (jointImplicitFun p d ε) ((S₀, w₀), (C₀, Λ₀)) := by
  let x₀ := ((S₀, w₀), (C₀, Λ₀))
  let projS : (SymTuple p d × WeightTuple p d) × (SymMat (Fin p × Fin d) × SymTuple p d) →L[ℝ]
      SymTuple p d :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  let projW : (SymTuple p d × WeightTuple p d) × (SymMat (Fin p × Fin d) × SymTuple p d) →L[ℝ]
      WeightTuple p d :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  let projC : (SymTuple p d × WeightTuple p d) × (SymMat (Fin p × Fin d) × SymTuple p d) →L[ℝ]
      SymMat (Fin p × Fin d) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let projΛ : (SymTuple p d × WeightTuple p d) × (SymMat (Fin p × Fin d) × SymTuple p d) →L[ℝ]
      SymTuple p d :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have hw := ((weightedLaplacianCLM.comp projW).contDiff (n := 1)).contDiffAt (x := x₀)
  have hΛ := ((SymTuple.diagAdjCLM.comp projΛ).contDiff (n := 1)).contDiffAt (x := x₀)
  have hC := (contDiffAt_symInv hC₀).comp x₀ ((projC.contDiff (n := 1)).contDiffAt (x := x₀))
  have h2 := ((SymMat.diagCLM.comp projC).contDiff (n := 1)).contDiffAt (x := x₀) |>.sub
    ((projS.contDiff (n := 1)).contDiffAt (x := x₀))
  exact ((hw.add hΛ).sub (hC.const_smul ε)).prodMk h2

private noncomputable def jointImplicitPartialInv {p d : ℕ} (ε : ℝ)
    {C₀ : SymMat (Fin p × Fin d)} (hC₀ : C₀.val.PosDef) :
    SymMat (Fin p × Fin d) × SymTuple p d →L[ℝ] SymMat (Fin p × Fin d) × SymTuple p d :=
  let Vmap : SymMat (Fin p × Fin d) × SymTuple p d →L[ℝ] SymTuple p d :=
    ((phiOpEquiv C₀ hC₀).symm : SymTuple p d →L[ℝ] SymTuple p d).comp
      ((SymMat.diagCLM.comp (symMatConj C₀)).comp (ContinuousLinearMap.fst ℝ _ _) -
        ε • ContinuousLinearMap.snd ℝ _ _)
  let Kmap : SymMat (Fin p × Fin d) × SymTuple p d →L[ℝ] SymMat (Fin p × Fin d) :=
    ε⁻¹ • ((symMatConj C₀).comp (ContinuousLinearMap.fst ℝ _ _) -
      (symMatConj C₀).comp (SymTuple.diagAdjCLM.comp Vmap))
  Kmap.prod Vmap

private lemma symMatConj_symMatConjInv {n : Type*} [Fintype n] [DecidableEq n]
    {C : SymMat n} (hC : C.val.PosDef) (K : SymMat n) :
    symMatConj C (symMatConjInv C K) = K := by
  have hu : IsUnit C.val.det := isUnit_iff_ne_zero.mpr hC.det_pos.ne'
  ext i j
  rw [symMatConj_val, symMatConjInv_val]
  have hmul : C.val * (C.val⁻¹ * K.val * C.val⁻¹) * C.val = K.val := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  rw [hmul]

private lemma symMatConjInv_symMatConj {n : Type*} [Fintype n] [DecidableEq n]
    {C : SymMat n} (hC : C.val.PosDef) (K : SymMat n) :
    symMatConjInv C (symMatConj C K) = K := by
  have hu : IsUnit C.val.det := isUnit_iff_ne_zero.mpr hC.det_pos.ne'
  ext i j
  rw [symMatConjInv_val, symMatConj_val]
  have hmul : C.val⁻¹ * (C.val * K.val * C.val) * C.val⁻¹ = K.val := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  rw [hmul]

private lemma jointImplicitDeriv_apply {p d : ℕ} (ε : ℝ) (C₀ : SymMat (Fin p × Fin d))
    (H : SymTuple p d) (h : WeightTuple p d) (K : SymMat (Fin p × Fin d)) (V : SymTuple p d) :
    jointImplicitDeriv ε C₀ ((H, h), (K, V)) =
      (weightedLaplacianCLM h + SymTuple.diagAdjCLM V + ε • symMatConjInv C₀ K,
        SymMat.diagCLM K - H) := rfl

private lemma jointImplicitPartialInv_apply {p d : ℕ} (ε : ℝ)
    {C₀ : SymMat (Fin p × Fin d)} (hC₀ : C₀.val.PosDef)
    (A : SymMat (Fin p × Fin d)) (B : SymTuple p d) :
    let V := (phiOpEquiv C₀ hC₀).symm (SymMat.diagCLM (symMatConj C₀ A) - ε • B)
    jointImplicitPartialInv ε hC₀ (A, B) =
      (ε⁻¹ • (symMatConj C₀ A - symMatConj C₀ (SymTuple.diagAdjCLM V)), V) := rfl

private lemma jointImplicitPartial_isInvertible_and_inverse {p d : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    {C₀ : SymMat (Fin p × Fin d)} (hC₀ : C₀.val.PosDef) :
    let fz := jointImplicitDeriv (p := p) (d := d) ε C₀ ∘L
      ContinuousLinearMap.inr ℝ (SymTuple p d × WeightTuple p d)
        (SymMat (Fin p × Fin d) × SymTuple p d)
    fz.IsInvertible ∧ fz.inverse = jointImplicitPartialInv ε hC₀ := by
  intro fz
  have hl : fz ∘L jointImplicitPartialInv ε hC₀ = .id ℝ _ := by
    refine ContinuousLinearMap.ext fun ⟨A, B⟩ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    set V := (phiOpEquiv C₀ hC₀).symm (SymMat.diagCLM (symMatConj C₀ A) - ε • B)
    set K := ε⁻¹ • (symMatConj C₀ A - symMatConj C₀ (SymTuple.diagAdjCLM V))
    have h1 : SymTuple.diagAdjCLM V + ε • symMatConjInv C₀ K = A := by
      have hK : symMatConjInv C₀ K = ε⁻¹ • (A - SymTuple.diagAdjCLM V) := by
        simp only [K, map_smul, map_sub, symMatConjInv_symMatConj hC₀]
      rw [hK, smul_smul, mul_inv_cancel₀ hε, one_smul, add_sub_cancel]
    have h2 : SymMat.diagCLM K = B := by
      have hphi : SymMat.diagCLM (symMatConj C₀ (SymTuple.diagAdjCLM V)) =
          SymMat.diagCLM (symMatConj C₀ A) - ε • B := by
        rw [← phiOp_apply, phiOp_phiOpEquiv_symm]
      simp only [K, map_smul, map_sub, hphi, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hε,
        one_smul]
    change jointImplicitDeriv ε C₀ ((0, 0), jointImplicitPartialInv ε hC₀ (A, B)) = (A, B)
    rw [jointImplicitPartialInv_apply, jointImplicitDeriv_apply, map_zero, zero_add, sub_zero]
    exact Prod.ext h1 h2
  have hr : jointImplicitPartialInv ε hC₀ ∘L fz = .id ℝ _ := by
    refine ContinuousLinearMap.ext fun ⟨K, V⟩ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    set A := SymTuple.diagAdjCLM V + ε • symMatConjInv C₀ K
    set B := SymMat.diagCLM K
    have hCA : symMatConj C₀ A = symMatConj C₀ (SymTuple.diagAdjCLM V) + ε • K := by
      simp only [A, map_add, map_smul, symMatConj_symMatConjInv hC₀]
    have hV : (phiOpEquiv C₀ hC₀).symm (SymMat.diagCLM (symMatConj C₀ A) - ε • B) = V := by
      rw [hCA, map_add, map_smul, add_sub_cancel_right, ← phiOp_apply]
      exact phiOpEquiv_symm_phiOp C₀ hC₀ V
    have hK : ε⁻¹ • (symMatConj C₀ A - symMatConj C₀ (SymTuple.diagAdjCLM V)) = K := by
      rw [hCA, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hε, one_smul]
    change jointImplicitPartialInv ε hC₀ (jointImplicitDeriv ε C₀ ((0, 0), (K, V))) = (K, V)
    rw [jointImplicitDeriv_apply, map_zero, zero_add, sub_zero]
    change jointImplicitPartialInv ε hC₀ (A, B) = (K, V)
    rw [jointImplicitPartialInv_apply]
    exact Prod.ext (by rw [hV, hK]) hV
  exact ⟨ContinuousLinearMap.IsInvertible.of_inverse hl hr, ContinuousLinearMap.inverse_eq hl hr⟩

/-- Exact Fréchet derivative `d\varphi_{\underline{\Sigma}, \underline{w}}(\underline{H}) =
C \mathrm{diag}^*(\Phi_C^{-1}(\underline{H})) C` (`eq:diff-exact`, `thm:regularity-implicit`). -/
noncomputable def marginalDeriv {p d : ℕ} (w : WeightTuple p d) (S : SymTuple p d) (ε : ℝ) :
    SymTuple p d →L[ℝ] SymMat (Fin p × Fin d) := by
  classical
  exact if h : 0 < ε ∧ S ∈ SymTuple.posDefDomain p d then
    let C := jointSolMap p d ε (S, w)
    have hC : C.val.PosDef := by
      have hS' : ∀ i, (S i).val.PosDef := mem_posDefDomain_iff.mp h.2
      change (jointSolMap p d ε (S, w)).val.PosDef
      rw [jointSolMap_val w h.1 h.2]
      exact weightedSolution_posDef w h.1 hS'
    (symMatConj C).comp (SymTuple.diagAdjCLM.comp
      ((phiOpEquiv C hC).symm : SymTuple p d →L[ℝ] SymTuple p d))
  else 0

lemma marginalDeriv_eq {p d : ℕ} (w : WeightTuple p d) {S : SymTuple p d} {ε : ℝ}
    (hε : 0 < ε) (hS : S ∈ SymTuple.posDefDomain p d) :
    marginalDeriv w S ε =
      (symMatConj (jointSolMap p d ε (S, w))).comp
        (SymTuple.diagAdjCLM.comp
          ((phiOpEquiv (jointSolMap p d ε (S, w))
            (by rw [jointSolMap_val w hε hS]
                exact weightedSolution_posDef w hε (mem_posDefDomain_iff.mp hS))).symm :
            SymTuple p d →L[ℝ] SymTuple p d)) := by
  classical
  have h : 0 < ε ∧ S ∈ SymTuple.posDefDomain p d := ⟨hε, hS⟩
  rw [marginalDeriv, dite_eq_left h]

lemma marginalDeriv_apply_val {p d : ℕ} (w : WeightTuple p d) {S : SymTuple p d} {ε : ℝ}
    (hε : 0 < ε) (hS : S ∈ SymTuple.posDefDomain p d) (H : SymTuple p d) :
    (marginalDeriv w S ε H).val =
      (jointSolMap p d ε (S, w)).val *
        blockDiagAdj (fun i ↦
          ((phiOpEquiv (jointSolMap p d ε (S, w))
            (by rw [jointSolMap_val w hε hS]
                exact weightedSolution_posDef w hε (mem_posDefDomain_iff.mp hS))).symm H i).val) *
        (jointSolMap p d ε (S, w)).val := by
  rw [marginalDeriv_eq w hε hS]
  simp only [ContinuousLinearMap.comp_apply, symMatConj_val, SymTuple.diagAdjCLM_val]
  rfl

private lemma jointSolMap_implicit_local {p d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {S₀ : SymTuple p d} (hS₀ : S₀ ∈ SymTuple.posDefDomain p d) (w₀ : WeightTuple p d) :
    ∃ ψ : SymTuple p d × WeightTuple p d → SymMat (Fin p × Fin d) × SymTuple p d,
      ContDiffAt ℝ 1 ψ (S₀, w₀) ∧
      HasFDerivAt ψ
        (-(jointImplicitPartialInv ε (by
            rw [jointSolMap_val w₀ hε hS₀]
            exact weightedSolution_posDef w₀ hε (mem_posDefDomain_iff.mp hS₀))) ∘L
          (jointImplicitDeriv ε (jointSolMap p d ε (S₀, w₀)) ∘L
            ContinuousLinearMap.inl ℝ (SymTuple p d × WeightTuple p d)
              (SymMat (Fin p × Fin d) × SymTuple p d)))
        (S₀, w₀) ∧
      (∀ᶠ x in 𝓝 (S₀, w₀), (ψ x).1 = jointSolMap p d ε x) := by
  have hS₀' : ∀ i, (S₀ i).val.PosDef := mem_posDefDomain_iff.mp hS₀
  obtain ⟨Λ₀val, hΛ₀_symm, _, hkkt₀, _, hdiag₀⟩ :=
    exists_kkt_weightedSolution w₀ hε hS₀'
  let C₀ := jointSolMap p d ε (S₀, w₀)
  let Λ₀ : SymTuple p d := WithLp.toLp 2 fun i ↦ ⟨Λ₀val i, hΛ₀_symm i⟩
  have hC₀ : C₀.val.PosDef := by
    change (jointSolMap p d ε (S₀, w₀)).val.PosDef
    rw [jointSolMap_val w₀ hε hS₀]
    exact weightedSolution_posDef w₀ hε hS₀'
  have hcd := contDiffAt_jointImplicitFun ε S₀ w₀ hC₀ Λ₀
  have hfd := hasFDerivAt_jointImplicitFun ε S₀ w₀ hC₀ Λ₀
  have hif := jointImplicitPartial_isInvertible_and_inverse hε.ne' hC₀
  have hfd_eq : fderiv ℝ (jointImplicitFun p d ε) ((S₀, w₀), (C₀, Λ₀)) =
      jointImplicitDeriv ε C₀ := hfd.fderiv
  have hif' : (fderiv ℝ (jointImplicitFun p d ε) ((S₀, w₀), (C₀, Λ₀)) ∘L
      ContinuousLinearMap.inr ℝ (SymTuple p d × WeightTuple p d)
        (SymMat (Fin p × Fin d) × SymTuple p d)).IsInvertible := by
    rw [hfd_eq]; exact hif.1
  let ψ := hcd.implicitFunction one_ne_zero hif'
  have hf₀ : jointImplicitFun p d ε ((S₀, w₀), (C₀, Λ₀)) = (0, 0) := by
    refine Prod.ext (Matrix.SymMatrix.ext ?_) ?_
    · simp only [jointImplicitFun, Matrix.SymMatrix.val_sub, Matrix.SymMatrix.val_add,
        Matrix.SymMatrix.val_smul, weightedLaplacianCLM_val, SymTuple.diagAdjCLM_val,
        Matrix.val_symInv, Matrix.SymMatrix.val_zero]
      change weightedLaplacian w₀ + blockDiagAdj Λ₀val - ε • C₀.val⁻¹ = 0
      have hC₀_eq : C₀.val = weightedSolution w₀ (fun i ↦ (S₀ i).val) ε :=
        jointSolMap_val w₀ hε hS₀
      rw [hC₀_eq, ← hkkt₀, sub_self]
    · ext i a b
      simp only [jointImplicitFun]
      have hC₀_eq : C₀.val = weightedSolution w₀ (fun i ↦ (S₀ i).val) ε :=
        jointSolMap_val w₀ hε hS₀
      simp only [PiLp.sub_apply, Matrix.SymMatrix.val_sub, SymMat.diagCLM_apply_val,
        PiLp.zero_apply, Matrix.SymMatrix.val_zero, hC₀_eq, hdiag₀, sub_self]
  have hcd_ψ : ContDiffAt ℝ 1 ψ (S₀, w₀) := hcd.contDiffAt_implicitFunction one_ne_zero hif'
  have hfd_ψ : HasFDerivAt ψ
      (-(jointImplicitPartialInv ε hC₀) ∘L
        (jointImplicitDeriv ε C₀ ∘L
          ContinuousLinearMap.inl ℝ (SymTuple p d × WeightTuple p d)
            (SymMat (Fin p × Fin d) × SymTuple p d)))
      (S₀, w₀) := by
    have hs := (hcd.hasStrictFDerivAt_implicitFunction one_ne_zero hif').hasFDerivAt
    rwa [hfd_eq, hif.2] at hs
  have hev_eq := hcd.eventually_apply_implicitFunction one_ne_zero hif'
  have hev_dom : ∀ᶠ x : SymTuple p d × WeightTuple p d in 𝓝 (S₀, w₀),
      x.1 ∈ SymTuple.posDefDomain p d :=
    continuousAt_fst.eventually_mem ((isOpen_posDefDomain p d).mem_nhds hS₀)
  have hψ0 : ψ (S₀, w₀) = (C₀, Λ₀) := hcd.implicitFunction_apply_self one_ne_zero hif'
  have hev_pd : ∀ᶠ x : SymTuple p d × WeightTuple p d in 𝓝 (S₀, w₀),
      (ψ x).1 ∈ (Matrix.posDefCone (Fin p × Fin d) : Set (SymMat (Fin p × Fin d))) := by
    refine (continuousAt_fst.comp hcd_ψ.continuousAt).eventually_mem
      ((Matrix.posDefCone (Fin p × Fin d)).isOpen.mem_nhds ?_)
    dsimp only [Function.comp_def]
    rw [SetLike.mem_coe, Matrix.mem_posDefCone_iff, hψ0]
    exact hC₀
  refine ⟨ψ, hcd_ψ, hfd_ψ, ?_⟩
  filter_upwards [hev_eq, hev_dom, hev_pd] with x hx_fun hx_dom hx_pd
  have hx_pd' : (ψ x).1.val.PosDef := Matrix.mem_posDefCone_iff.mp hx_pd
  have hx0 : jointImplicitFun p d ε (x, ψ x) = (0, 0) := hx_fun.trans hf₀
  have hfst := congrArg Prod.fst hx0
  have hsnd := congrArg Prod.snd hx0
  dsimp only [jointImplicitFun] at hfst hsnd
  have hdiag_x : blockDiag (ψ x).1.val = fun i ↦ (x.1 i).val := by
    ext i a b
    have := sub_eq_zero.mp (congrArg (fun T : SymTuple p d ↦ (T i).val a b) hsnd)
    simpa using this
  have hkkt_x : ε • (ψ x).1.val⁻¹ =
      weightedLaplacian x.2 + blockDiagAdj (fun i ↦ ((ψ x).2 i).val) := by
    have h0 := sub_eq_zero.mp (congrArg Matrix.SymMatrix.val hfst)
    symm
    simpa [weightedLaplacianCLM_val, SymTuple.diagAdjCLM_val, Matrix.val_symInv] using h0
  refine Matrix.SymMatrix.ext ?_
  rw [show (jointSolMap p d ε x).val = weightedSolution x.2 (fun i ↦ (x.1 i).val) ε from
    jointSolMap_val x.2 hε hx_dom]
  exact weightedSolution_of_kkt x.2 hε (mem_posDefDomain_iff.mp hx_dom)
    (mem_covConstraintSet_iff.mpr ⟨hx_pd'.posSemidef, hdiag_x⟩) hx_pd'
    ⟨fun i ↦ ((ψ x).2 i).val, fun i ↦ ((ψ x).2 i).isSymm, hkkt_x⟩

/-- Joint smoothness of `(S, w) ↦ C_{S, w}` (`ContDiffOn ℝ 1`) on
`SymTuple.posDefDomain p d ×ˢ Set.univ` (`rem:joint-differential`). -/
theorem contDiffOn_jointSolMap {p d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ 1 (jointSolMap p d ε) (SymTuple.posDefDomain p d ×ˢ Set.univ) := by
  rw [((isOpen_posDefDomain p d).prod isOpen_univ).contDiffOn_iff]
  rintro ⟨S₀, w₀⟩ ⟨hS₀, -⟩
  obtain ⟨ψ, hcd_ψ, _, hev⟩ := jointSolMap_implicit_local hε hS₀ w₀
  have hcd_fst : ContDiffAt ℝ 1 (fun x ↦ (ψ x).1) (S₀, w₀) :=
    ((ContinuousLinearMap.fst ℝ (SymMat (Fin p × Fin d)) (SymTuple p d)).contDiff
      (n := 1)).contDiffAt.comp (S₀, w₀) hcd_ψ
  exact hcd_fst.congr_of_eventuallyEq (hev.mono fun _ h ↦ h.symm)

/-- Exact Fréchet differentiability of `S ↦ jointSolMap p d ε (S, w)` with derivative
`marginalDeriv w S ε` (`thm:regularity-implicit`, `eq:diff-exact`). -/
theorem hasFDerivAt_marginalSolMap {p d : ℕ} (w : WeightTuple p d) {S : SymTuple p d} {ε : ℝ}
    (hε : 0 < ε) (hS : S ∈ SymTuple.posDefDomain p d) :
    HasFDerivAt (fun X ↦ jointSolMap p d ε (X, w)) (marginalDeriv w S ε) S := by
  obtain ⟨ψ, _, hfd_ψ, hev⟩ := jointSolMap_implicit_local hε hS w
  have hfd_fst : HasFDerivAt (fun x ↦ (ψ x).1)
      ((ContinuousLinearMap.fst ℝ (SymMat (Fin p × Fin d)) (SymTuple p d)) ∘L _) (S, w) :=
    (ContinuousLinearMap.fst ℝ (SymMat (Fin p × Fin d)) (SymTuple p d)).hasFDerivAt.comp
      (S, w) hfd_ψ
  have hfd_j : HasFDerivAt (jointSolMap p d ε) _ (S, w) :=
    hfd_fst.congr_of_eventuallyEq (hev.mono fun _ h ↦ h.symm)
  have hpair : HasFDerivAt (fun X : SymTuple p d ↦ (X, w))
      (ContinuousLinearMap.inl ℝ (SymTuple p d) (WeightTuple p d)) S :=
    (hasFDerivAt_id S).prodMk (hasFDerivAt_const w S)
  refine (hfd_j.comp S hpair).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  change -(jointImplicitPartialInv ε _ (jointImplicitDeriv ε _ ((H, 0), (0, 0)))).1 =
    marginalDeriv w S ε H
  rw [jointImplicitDeriv_apply]
  simp only [map_zero, smul_zero, add_zero, zero_sub]
  rw [jointImplicitPartialInv_apply, marginalDeriv_eq w hε hS]
  simp only [map_zero, zero_sub, smul_neg, neg_neg, map_smul, smul_smul,
    inv_mul_cancel₀ hε.ne', one_smul, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]

/-- Marginal smoothness (`thm:regularity-implicit`): for fixed `w` and `0 < ε`, `S ↦ C_{S, w}`
is `ContDiffOn ℝ 1` on `SymTuple.posDefDomain p d`. -/
theorem contDiffOn_marginalSolMap {p d : ℕ} (w : WeightTuple p d) {ε : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ 1 (fun S ↦ jointSolMap p d ε (S, w)) (SymTuple.posDefDomain p d) :=
  (contDiffOn_jointSolMap hε).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hS ↦ ⟨hS, trivial⟩

/-- Injectivity of `S ↦ jointSolMap p d ε (S, w)` on `SymTuple.posDefDomain p d`
(`thm:regularity-implicit`). -/
theorem marginalSolMap_injectiveOn {p d : ℕ} (w : WeightTuple p d) {ε : ℝ} (hε : 0 < ε) :
    Set.InjOn (fun S ↦ jointSolMap p d ε (S, w)) (SymTuple.posDefDomain p d) := by
  intro S₁ hS₁ S₂ hS₂ hEq
  have hdiag := congrArg SymMat.diagCLM hEq
  ext i a b
  have h1 : (SymMat.diagCLM (jointSolMap p d ε (S₁, w)) i).val a b = (S₁ i).val a b := by
    rw [SymMat.diagCLM_apply_val, jointSolMap_val w hε hS₁,
      weightedSolution_blockDiag w hε (mem_posDefDomain_iff.mp hS₁)]
  have h2 : (SymMat.diagCLM (jointSolMap p d ε (S₂, w)) i).val a b = (S₂ i).val a b := by
    rw [SymMat.diagCLM_apply_val, jointSolMap_val w hε hS₂,
      weightedSolution_blockDiag w hε (mem_posDefDomain_iff.mp hS₂)]
  have h3 := congrArg (fun T : SymTuple p d ↦ (T i).val a b) hdiag
  linarith

/-- Graph entropic OT covariance solution map `\varphi : \underline{\Sigma} \mapsto
C_{\underline{\Sigma}}` (`thm:regularity-implicit`). -/
noncomputable def graphSolMap {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (d : ℕ) (ε : ℝ) (S : SymTuple p d) : SymMat (Fin p × Fin d) :=
  jointSolMap p d ε (S, defaultGraphWeights G d)

lemma graphSolMap_def {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (d : ℕ) (ε : ℝ) (S : SymTuple p d) :
    graphSolMap G d ε S = jointSolMap p d ε (S, defaultGraphWeights G d) := by rfl

@[simp]
lemma graphSolMap_val {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (d : ℕ) {ε : ℝ} {S : SymTuple p d} (hε : 0 < ε) (hS : S ∈ SymTuple.posDefDomain p d) :
    (graphSolMap G d ε S).val = graphSolution G (fun i ↦ (S i).val) ε := by
  rw [graphSolMap, jointSolMap_val (defaultGraphWeights G d) hε hS, graphSolution_def]

lemma graphSolMap_of_not {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (d : ℕ) {ε : ℝ} {S : SymTuple p d} (h : ¬ (0 < ε ∧ S ∈ SymTuple.posDefDomain p d)) :
    graphSolMap G d ε S = 0 := by
  rw [graphSolMap_def, jointSolMap_of_not h]

theorem contDiffOn_graphSolMap {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ 1 (graphSolMap G d ε) (SymTuple.posDefDomain p d) :=
  contDiffOn_marginalSolMap (defaultGraphWeights G d) hε

theorem graphSolMap_injectiveOn {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Set.InjOn (graphSolMap G d ε) (SymTuple.posDefDomain p d) :=
  marginalSolMap_injectiveOn (defaultGraphWeights G d) hε

theorem hasFDerivAt_graphSolMap {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (d : ℕ) {S : SymTuple p d} {ε : ℝ} (hε : 0 < ε) (hS : S ∈ SymTuple.posDefDomain p d) :
    HasFDerivAt (graphSolMap G d ε) (marginalDeriv (defaultGraphWeights G d) S ε) S :=
  hasFDerivAt_marginalSolMap (defaultGraphWeights G d) hε hS

/-! ### Differential Structure (`lem:diff-structure`) -/

/-- Matrix square `C^2 = C * C` in `SymMat n`. -/
def symMatSq {n : Type*} [Fintype n] (C : SymMat n) : SymMat n :=
  ⟨C.val * C.val, by rw [Matrix.IsSymm, Matrix.transpose_mul, C.isSymm.eq]⟩

@[simp]
lemma symMatSq_val {n : Type*} [Fintype n] (C : SymMat n) :
    (symMatSq C).val = C.val * C.val := by rfl

/-- Right-inverse property `\mathrm{diag}(d\varphi_{\underline{\Sigma}}(\underline{H})) =
\underline{H}` (`lem:diff-structure` (i)). -/
theorem diagCLM_comp_marginalDeriv {p d : ℕ} (w : WeightTuple p d) {S : SymTuple p d} {ε : ℝ}
    (hε : 0 < ε) (hS : S ∈ SymTuple.posDefDomain p d) (H : SymTuple p d) :
    SymMat.diagCLM (marginalDeriv w S ε H) = H := by
  rw [marginalDeriv_eq w hε hS]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ← phiOp_apply]
  exact phiOp_phiOpEquiv_symm _ _ H

theorem diagCLM_compL_marginalDeriv {p d : ℕ} (w : WeightTuple p d) {S : SymTuple p d} {ε : ℝ}
    (hε : 0 < ε) (hS : S ∈ SymTuple.posDefDomain p d) :
    SymMat.diagCLM.comp (marginalDeriv w S ε) = ContinuousLinearMap.id ℝ (SymTuple p d) :=
  ContinuousLinearMap.ext (diagCLM_comp_marginalDeriv w hε hS)

/-- Gram operator identity for the marginal differential (`lem:diff-structure` (ii)):
`d\varphi^\top d\varphi = \Phi_C^{-1} \Phi_{C^2} \Phi_C^{-1}`. -/
theorem marginalDeriv_gram {p d : ℕ} (w : WeightTuple p d) {S : SymTuple p d} {ε : ℝ}
    (hε : 0 < ε) (hS : S ∈ SymTuple.posDefDomain p d) (H : SymTuple p d) :
    let C := jointSolMap p d ε (S, w)
    let hC : C.val.PosDef := by
      rw [jointSolMap_val w hε hS]
      exact weightedSolution_posDef w hε (mem_posDefDomain_iff.mp hS)
    ⟪H, ((marginalDeriv w S ε).adjoint ∘L marginalDeriv w S ε) H⟫ =
        ‖marginalDeriv w S ε H‖ ^ 2 ∧
      ‖marginalDeriv w S ε H‖ ^ 2 =
        ⟪(phiOpEquiv C hC).symm H, phiOp (symMatSq C) ((phiOpEquiv C hC).symm H)⟫ := by
  intro C hC
  have h1 : ⟪H, ((marginalDeriv w S ε).adjoint ∘L marginalDeriv w S ε) H⟫ =
      ‖marginalDeriv w S ε H‖ ^ 2 := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]
  refine ⟨h1, ?_⟩
  set u := (phiOpEquiv C hC).symm H
  set M := (SymTuple.diagAdjCLM u).val
  have hM_symm : M.IsSymm := (SymTuple.diagAdjCLM u).isSymm
  have hM_eq : M = blockDiagAdj fun i ↦ (u i).val := SymTuple.diagAdjCLM_val u
  have hdφ : (marginalDeriv w S ε H).val = C.val * M * C.val := by
    rw [marginalDeriv_apply_val w hε hS H, ← hM_eq]
  rw [symMat_norm_eq_frobNorm, frobNorm_sq, frobNormSq_def, hdφ, frobInner_def]
  have hT : (C.val * M * C.val)ᵀ = C.val * M * C.val := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, C.isSymm.eq, hM_symm.eq, Matrix.mul_assoc]
  rw [hT]
  have htr : (C.val * M * C.val * (C.val * M * C.val)).trace =
      (M * ((C.val * C.val) * M * (C.val * C.val))).trace := by
    calc (C.val * M * C.val * (C.val * M * C.val)).trace
        = (C.val * (M * C.val * (C.val * M * C.val))).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((M * C.val * (C.val * M * C.val)) * C.val).trace := Matrix.trace_mul_comm C.val _
      _ = (M * ((C.val * C.val) * M * (C.val * C.val))).trace := by
          simp only [Matrix.mul_assoc]
  rw [htr, phiOp_apply, ← inner_diagAdjCLM, symMat_inner_eq_frobInner, frobInner_def,
    symMatConj_val]
  have hT2 : ((symMatSq C).val * M * (symMatSq C).val)ᵀ =
      (symMatSq C).val * M * (symMatSq C).val := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, (symMatSq C).isSymm.eq, hM_symm.eq,
      Matrix.mul_assoc]
  rw [show (SymTuple.diagAdjCLM u).val = M from rfl, hT2, symMatSq_val]

/-- Operator-level Gram factorization `d\varphi^\top \circ d\varphi = \Phi_C^{-1} \circ
\Phi_{C^2} \circ \Phi_C^{-1}` (`lem:diff-structure` (ii)). -/
theorem marginalDeriv_adjoint_comp_self {p d : ℕ} (w : WeightTuple p d) {S : SymTuple p d}
    {ε : ℝ} (hε : 0 < ε) (hS : S ∈ SymTuple.posDefDomain p d) :
    let C := jointSolMap p d ε (S, w)
    let hC : C.val.PosDef := by
      rw [jointSolMap_val w hε hS]
      exact weightedSolution_posDef w hε (mem_posDefDomain_iff.mp hS)
    (marginalDeriv w S ε).adjoint ∘L marginalDeriv w S ε =
      ((phiOpEquiv C hC).symm : SymTuple p d →L[ℝ] SymTuple p d) ∘L
        (phiOp (symMatSq C) ∘L ((phiOpEquiv C hC).symm : SymTuple p d →L[ℝ] SymTuple p d)) := by
  intro C hC
  refine ContinuousLinearMap.ext fun H ↦ ?_
  refine ext_inner_left ℝ fun G ↦ ?_
  have hpol : ∀ X : SymTuple p d,
      ⟪X, ((marginalDeriv w S ε).adjoint ∘L marginalDeriv w S ε) X⟫ =
        ⟪X, (((phiOpEquiv C hC).symm : SymTuple p d →L[ℝ] SymTuple p d) ∘L
          (phiOp (symMatSq C) ∘L
            ((phiOpEquiv C hC).symm : SymTuple p d →L[ℝ] SymTuple p d))) X⟫ := by
    intro X
    obtain ⟨h1, h2⟩ := marginalDeriv_gram w hε hS X
    rw [h1, h2]
    change _ = ⟪X, (phiOpEquiv C hC).symm (phiOp (symMatSq C) ((phiOpEquiv C hC).symm X))⟫
    rw [phiOpEquiv_symm_selfAdjoint C hC]
  set T₁ := (marginalDeriv w S ε).adjoint ∘L marginalDeriv w S ε
  set T₂ := ((phiOpEquiv C hC).symm : SymTuple p d →L[ℝ] SymTuple p d) ∘L
    (phiOp (symMatSq C) ∘L ((phiOpEquiv C hC).symm : SymTuple p d →L[ℝ] SymTuple p d))
  have hsym₁ : ∀ X Y, ⟪X, T₁ Y⟫ = ⟪Y, T₁ X⟫ := fun X Y ↦ by
    simp only [T₁, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    exact real_inner_comm _ _
  have hsym₂ : ∀ X Y, ⟪X, T₂ Y⟫ = ⟪Y, T₂ X⟫ := fun X Y ↦ by
    simp only [T₂, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [phiOpEquiv_symm_selfAdjoint C hC, phiOp_selfAdjoint, phiOpEquiv_symm_selfAdjoint C hC,
      real_inner_comm]
  have hsum := hpol (G + H)
  have hG := hpol G
  have hH := hpol H
  simp only [map_add, inner_add_left, inner_add_right, hsym₁ H G, hsym₂ H G] at hsum
  linarith

/-- Operator-norm squared identity `\|d\varphi\|_{\mathrm{op}}^2 =
\|\Phi_C^{-1} \circ \Phi_{C^2} \circ \Phi_C^{-1}\|_{\mathrm{op}}`
(`lem:diff-structure` (ii)). -/
theorem opNorm_marginalDeriv_sq_eq {p d : ℕ} (w : WeightTuple p d) {S : SymTuple p d} {ε : ℝ}
    (hε : 0 < ε) (hS : S ∈ SymTuple.posDefDomain p d) :
    let C := jointSolMap p d ε (S, w)
    let hC : C.val.PosDef := by
      rw [jointSolMap_val w hε hS]
      exact weightedSolution_posDef w hε (mem_posDefDomain_iff.mp hS)
    ‖marginalDeriv w S ε‖ ^ 2 =
      ‖((phiOpEquiv C hC).symm : SymTuple p d →L[ℝ] SymTuple p d) ∘L
        (phiOp (symMatSq C) ∘L
          ((phiOpEquiv C hC).symm : SymTuple p d →L[ℝ] SymTuple p d))‖ := by
  intro C hC
  rw [← marginalDeriv_adjoint_comp_self w hε hS, ContinuousLinearMap.norm_adjoint_comp_self, sq]

private lemma marginalDeriv_gramOp_isSymmetric {p d : ℕ} (w : WeightTuple p d)
    {S : SymTuple p d} {ε : ℝ} (hε : 0 < ε) (hS : S ∈ SymTuple.posDefDomain p d) :
    let C := jointSolMap p d ε (S, w)
    let hC : C.val.PosDef := by
      rw [jointSolMap_val w hε hS]
      exact weightedSolution_posDef w hε (mem_posDefDomain_iff.mp hS)
    (((phiOpEquiv C hC).symm : SymTuple p d →L[ℝ] SymTuple p d) ∘L
      (phiOp (symMatSq C) ∘L
        ((phiOpEquiv C hC).symm : SymTuple p d →L[ℝ] SymTuple p d))).toLinearMap.IsSymmetric := by
  intro C hC x y
  rw [← marginalDeriv_adjoint_comp_self w hε hS]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]

/-- Maximum-eigenvalue characterization of `\|d\varphi\|_{\mathrm{op}}^2`
(`lem:diff-structure` (ii)): when `0 < p` and `0 < d`, `\|d\varphi\|_{\mathrm{op}}^2` is
attained as an eigenvalue of `G = \Phi_C^{-1} \circ \Phi_{C^2} \circ \Phi_C^{-1}`, upper-bounds
all eigenvalues of `G`, and equals `hG.eigenvalues rfl ⟨0, hN⟩` (the largest eigenvalue in
decreasing spectral order). -/
theorem opNorm_marginalDeriv_sq_eq_max_eigenvalue {p d : ℕ} (w : WeightTuple p d)
    {S : SymTuple p d} {ε : ℝ} (hp : 0 < p) (hd : 0 < d) (hε : 0 < ε)
    (hS : S ∈ SymTuple.posDefDomain p d) :
    let C := jointSolMap p d ε (S, w)
    let hC : C.val.PosDef := by
      rw [jointSolMap_val w hε hS]
      exact weightedSolution_posDef w hε (mem_posDefDomain_iff.mp hS)
    let G : SymTuple p d →L[ℝ] SymTuple p d :=
      ((phiOpEquiv C hC).symm : SymTuple p d →L[ℝ] SymTuple p d) ∘L
        (phiOp (symMatSq C) ∘L
          ((phiOpEquiv C hC).symm : SymTuple p d →L[ℝ] SymTuple p d))
    (∃ H : SymTuple p d, H ≠ 0 ∧ G H = (‖marginalDeriv w S ε‖ ^ 2) • H) ∧
      (∀ μ : ℝ, (∃ H : SymTuple p d, H ≠ 0 ∧ G H = μ • H) → μ ≤ ‖marginalDeriv w S ε‖ ^ 2) ∧
      (∀ (hG : G.toLinearMap.IsSymmetric) (hN : 0 < Module.finrank ℝ (SymTuple p d)),
        ‖marginalDeriv w S ε‖ ^ 2 = hG.eigenvalues rfl ⟨0, hN⟩) := by
  intro C hC G
  have hG_eq : (marginalDeriv w S ε).adjoint ∘L marginalDeriv w S ε = G :=
    marginalDeriv_adjoint_comp_self w hε hS
  have hN_pos : 0 < Module.finrank ℝ (SymTuple p d) := by
    let H₀ : SymTuple p d := SymMat.diagCLM 1
    have hH₀_ne : H₀ ≠ 0 := by
      intro h0
      have := congrArg (fun T : SymTuple p d ↦ (T ⟨0, hp⟩).val ⟨0, hd⟩ ⟨0, hd⟩) h0
      simp [H₀] at this
    have : Nontrivial (SymTuple p d) := ⟨⟨H₀, 0, hH₀_ne⟩⟩
    exact Module.finrank_pos
  have heig_top : ∀ (hG : G.toLinearMap.IsSymmetric) (hN : 0 < Module.finrank ℝ (SymTuple p d)),
      ‖marginalDeriv w S ε‖ ^ 2 = hG.eigenvalues rfl ⟨0, hN⟩ := by
    intro hG hN
    let b := hG.eigenvectorBasis rfl
    let μ := hG.eigenvalues rfl
    have hμ_nonneg : ∀ i, 0 ≤ μ i := fun i ↦ by
      have hnonneg : 0 ≤ ⟪b i, G (b i)⟫ := by
        rw [← hG_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
          real_inner_self_eq_norm_sq]
        exact sq_nonneg _
      have hev : G (b i) = μ i • b i := hG.apply_eigenvectorBasis rfl i
      have hbi : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
      rwa [hev, inner_smul_right, real_inner_self_eq_norm_sq, hbi, one_pow, mul_one] at hnonneg
    have hG_le : ‖G‖ ≤ μ ⟨0, hN⟩ := by
      refine ContinuousLinearMap.opNorm_le_bound G (hμ_nonneg ⟨0, hN⟩) fun x ↦ ?_
      have hnorm_x : ‖x‖ ^ 2 = ∑ i, ‖b.repr x i‖ ^ 2 := by
        rw [← b.repr.norm_map x, PiLp.norm_sq_eq_of_L2]
      have hnorm_Gx : ‖G x‖ ^ 2 = ∑ i, (μ i) ^ 2 * ‖b.repr x i‖ ^ 2 := by
        rw [← b.repr.norm_map (G x), PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hrepr : b.repr (G x) i = μ i * b.repr x i :=
          hG.eigenvectorBasis_apply_self_apply rfl x i
        rw [hrepr, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
      have hsq_le : ‖G x‖ ^ 2 ≤ (μ ⟨0, hN⟩ * ‖x‖) ^ 2 := by
        rw [hnorm_Gx, mul_pow, hnorm_x, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hμ_le : μ i ≤ μ ⟨0, hN⟩ :=
          hG.eigenvalues_antitone rfl (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
        have hsq_μ : (μ i) ^ 2 ≤ (μ ⟨0, hN⟩) ^ 2 :=
          sq_le_sq' (by linarith [hμ_nonneg i, hμ_nonneg ⟨0, hN⟩]) hμ_le
        exact mul_le_mul_of_nonneg_right hsq_μ (sq_nonneg _)
      have h0 : 0 ≤ μ ⟨0, hN⟩ * ‖x‖ := mul_nonneg (hμ_nonneg ⟨0, hN⟩) (norm_nonneg x)
      nlinarith [norm_nonneg (G x)]
    have hG_ge : μ ⟨0, hN⟩ ≤ ‖G‖ := by
      let v₀ := b ⟨0, hN⟩
      have hv₀ : ‖v₀‖ = 1 := b.orthonormal.norm_eq_one ⟨0, hN⟩
      have hev : G v₀ = μ ⟨0, hN⟩ • v₀ := hG.apply_eigenvectorBasis rfl ⟨0, hN⟩
      have h1 := G.le_opNorm v₀
      rw [hev, norm_smul, hv₀, mul_one, Real.norm_of_nonneg (hμ_nonneg ⟨0, hN⟩)] at h1
      simpa only [hv₀, mul_one] using h1
    exact (opNorm_marginalDeriv_sq_eq w hε hS).trans (le_antisymm hG_le hG_ge)
  have hG_sym : G.toLinearMap.IsSymmetric := marginalDeriv_gramOp_isSymmetric w hε hS
  refine ⟨?_, ?_, heig_top⟩
  · refine ⟨hG_sym.eigenvectorBasis rfl ⟨0, hN_pos⟩, ?_, ?_⟩
    · intro h0
      have h1 := (hG_sym.eigenvectorBasis rfl).orthonormal.norm_eq_one ⟨0, hN_pos⟩
      rw [h0, norm_zero] at h1
      norm_num at h1
    · rw [heig_top hG_sym hN_pos]
      exact hG_sym.apply_eigenvectorBasis rfl ⟨0, hN_pos⟩
  · rintro μ ⟨H, hH_ne, hGH⟩
    have hpos : 0 < ‖H‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hH_ne)
    have hinner : ⟪H, G H⟫ = μ * ‖H‖ ^ 2 := by
      rw [hGH, inner_smul_right, real_inner_self_eq_norm_sq]
    have hnorm : ⟪H, G H⟫ = ‖marginalDeriv w S ε H‖ ^ 2 := by
      rw [← hG_eq]
      exact (marginalDeriv_gram w hε hS H).1
    have hle : ‖marginalDeriv w S ε H‖ ^ 2 ≤ ‖marginalDeriv w S ε‖ ^ 2 * ‖H‖ ^ 2 := by
      have hop := (marginalDeriv w S ε).le_opNorm H
      have h0 : 0 ≤ ‖marginalDeriv w S ε‖ * ‖H‖ :=
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
      calc ‖marginalDeriv w S ε H‖ ^ 2 ≤ (‖marginalDeriv w S ε‖ * ‖H‖) ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (marginalDeriv w S ε H)]) hop
        _ = ‖marginalDeriv w S ε‖ ^ 2 * ‖H‖ ^ 2 := by ring
    have hmul_le : μ * ‖H‖ ^ 2 ≤ ‖marginalDeriv w S ε‖ ^ 2 * ‖H‖ ^ 2 := by linarith
    exact le_of_mul_le_mul_right hmul_le hpos

/-- Rayleigh quotient supremum characterization of `\|d\varphi\|_{\mathrm{op}}^2`
(`lem:diff-structure` (ii)): `\|d\varphi\|_{\mathrm{op}}^2 =
\sup_{H \neq 0} \langle H, \Phi_C^{-1}\Phi_{C^2}\Phi_C^{-1} H \rangle / \|H\|^2`. -/
theorem opNorm_marginalDeriv_sq_eq_sSup_rayleigh {p d : ℕ} (w : WeightTuple p d)
    {S : SymTuple p d} {ε : ℝ} (hε : 0 < ε) (hS : S ∈ SymTuple.posDefDomain p d) :
    let C := jointSolMap p d ε (S, w)
    let hC : C.val.PosDef := by
      rw [jointSolMap_val w hε hS]
      exact weightedSolution_posDef w hε (mem_posDefDomain_iff.mp hS)
    let G : SymTuple p d →L[ℝ] SymTuple p d :=
      ((phiOpEquiv C hC).symm : SymTuple p d →L[ℝ] SymTuple p d) ∘L
        (phiOp (symMatSq C) ∘L
          ((phiOpEquiv C hC).symm : SymTuple p d →L[ℝ] SymTuple p d))
    (∀ H : SymTuple p d, H ≠ 0 → ⟪H, G H⟫ / ‖H‖ ^ 2 ≤ ‖marginalDeriv w S ε‖ ^ 2) ∧
      sSup {r : ℝ | ∃ H : SymTuple p d, H ≠ 0 ∧ r = ⟪H, G H⟫ / ‖H‖ ^ 2} =
        ‖marginalDeriv w S ε‖ ^ 2 := by
  intro C hC G
  have hG_eq : (marginalDeriv w S ε).adjoint ∘L marginalDeriv w S ε = G :=
    marginalDeriv_adjoint_comp_self w hε hS
  have hray : ∀ H : SymTuple p d, H ≠ 0 → ⟪H, G H⟫ / ‖H‖ ^ 2 ≤ ‖marginalDeriv w S ε‖ ^ 2 := by
    intro H hH_ne
    have hpos : 0 < ‖H‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hH_ne)
    refine (div_le_iff₀ hpos).mpr ?_
    have hnorm : ⟪H, G H⟫ = ‖marginalDeriv w S ε H‖ ^ 2 := by
      rw [← hG_eq]
      exact (marginalDeriv_gram w hε hS H).1
    rw [hnorm]
    have hop := (marginalDeriv w S ε).le_opNorm H
    have h0 : 0 ≤ ‖marginalDeriv w S ε‖ * ‖H‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc ‖marginalDeriv w S ε H‖ ^ 2 ≤ (‖marginalDeriv w S ε‖ * ‖H‖) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (marginalDeriv w S ε H)]) hop
      _ = ‖marginalDeriv w S ε‖ ^ 2 * ‖H‖ ^ 2 := by ring
  refine ⟨hray, ?_⟩
  by_cases hpd : 0 < p ∧ 0 < d
  · obtain ⟨⟨H₀, hH₀_ne, hGH₀⟩, -, -⟩ :=
      opNorm_marginalDeriv_sq_eq_max_eigenvalue w hpd.1 hpd.2 hε hS
    have hH₀_pos : ‖H₀‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hH₀_ne)).ne'
    have hmem : ‖marginalDeriv w S ε‖ ^ 2 ∈
        {r : ℝ | ∃ H : SymTuple p d, H ≠ 0 ∧ r = ⟪H, G H⟫ / ‖H‖ ^ 2} := by
      refine ⟨H₀, hH₀_ne, ?_⟩
      rw [hGH₀, inner_smul_right, real_inner_self_eq_norm_sq, mul_div_cancel_right₀ _ hH₀_pos]
    refine le_antisymm ?_ (le_csSup ⟨‖marginalDeriv w S ε‖ ^ 2, ?_⟩ hmem)
    · refine csSup_le ⟨‖marginalDeriv w S ε‖ ^ 2, hmem⟩ ?_
      rintro r ⟨H, hH_ne, rfl⟩
      exact hray H hH_ne
    · rintro r ⟨H, hH_ne, rfl⟩
      exact hray H hH_ne
  · have hsub_dom : Subsingleton (SymTuple p d) := by
      simp only [not_and_or, not_lt, Nat.le_zero] at hpd
      rcases hpd with rfl | rfl
      · exact ⟨fun x y ↦ PiLp.ext fun i ↦ Fin.elim0 i⟩
      · exact ⟨fun x y ↦ PiLp.ext fun i ↦ Matrix.SymMatrix.ext <| Matrix.ext fun a _ ↦
          Fin.elim0 a⟩
    have hsub_empty : IsEmpty (Fin p × Fin d) := by
      simp only [not_and_or, not_lt, Nat.le_zero] at hpd
      rcases hpd with rfl | rfl <;> infer_instance
    have hsub_cod : Subsingleton (SymMat (Fin p × Fin d)) :=
      ⟨fun _ _ ↦ Matrix.SymMatrix.ext <| Matrix.ext fun q _ ↦ (hsub_empty.false q).elim⟩
    have hempty : {r : ℝ | ∃ H : SymTuple p d, H ≠ 0 ∧ r = ⟪H, G H⟫ / ‖H‖ ^ 2} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro H hH
      exact absurd (Subsingleton.elim H 0) hH
    have hD0 : marginalDeriv w S ε = 0 :=
      ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _
    rw [hempty, Real.sSup_empty, hD0, norm_zero, zero_pow (by norm_num)]

/-- Norm expansion lower bound `\|\underline{H}\|_{\mathcal{X}} \leq
\|d\varphi(\underline{H})\|_{\mathrm{F}}` (`lem:diff-structure` (iii)). -/
theorem norm_le_marginalDeriv {p d : ℕ} (w : WeightTuple p d) {S : SymTuple p d} {ε : ℝ}
    (hε : 0 < ε) (hS : S ∈ SymTuple.posDefDomain p d) (H : SymTuple p d) :
    ‖H‖ ≤ ‖marginalDeriv w S ε H‖ := by
  have hdiag : SymMat.diagCLM (marginalDeriv w S ε H) = H :=
    diagCLM_comp_marginalDeriv w hε hS H
  calc ‖H‖ = ‖SymMat.diagCLM (marginalDeriv w S ε H)‖ := by rw [hdiag]
    _ = tupleFrobNorm (fun i ↦ (SymMat.diagCLM (marginalDeriv w S ε H) i).val) :=
        SymTuple.norm_eq_tupleFrobNorm _
    _ = tupleFrobNorm (blockDiag (marginalDeriv w S ε H).val) := by
        simp only [SymMat.diagCLM_apply_val]
    _ ≤ frobNorm (marginalDeriv w S ε H).val := tupleFrobNorm_blockDiag_le _
    _ = ‖marginalDeriv w S ε H‖ := (symMat_norm_eq_frobNorm _).symm

/-- Gram quadratic lower bound `\|\underline{H}\|_{\mathcal{X}}^2 \leq
\langle \underline{H}, d\varphi^\top d\varphi\,\underline{H} \rangle` (`lem:diff-structure`
(iii)). -/
theorem norm_sq_le_inner_marginalDeriv_gram {p d : ℕ} (w : WeightTuple p d)
    {S : SymTuple p d} {ε : ℝ} (hε : 0 < ε) (hS : S ∈ SymTuple.posDefDomain p d)
    (H : SymTuple p d) :
    ‖H‖ ^ 2 ≤ ⟪H, ((marginalDeriv w S ε).adjoint ∘L marginalDeriv w S ε) H⟫ := by
  rw [(marginalDeriv_gram w hε hS H).1]
  exact sq_le_sq' (by linarith [norm_nonneg H, norm_nonneg (marginalDeriv w S ε H)])
    (norm_le_marginalDeriv w hε hS H)

/-- Singular-value lower bound `1 \leq \|d\varphi\|_{\mathrm{op}}` whenever `0 < p` and `0 < d`
(`lem:diff-structure` (iii)). -/
theorem one_le_opNorm_marginalDeriv {p d : ℕ} (w : WeightTuple p d) {S : SymTuple p d} {ε : ℝ}
    (hp : 0 < p) (hd : 0 < d) (hε : 0 < ε) (hS : S ∈ SymTuple.posDefDomain p d) :
    1 ≤ ‖marginalDeriv w S ε‖ := by
  let H : SymTuple p d := SymMat.diagCLM 1
  have hH_ne : H ≠ 0 := by
    intro h0
    have := congrArg (fun T : SymTuple p d ↦ (T ⟨0, hp⟩).val ⟨0, hd⟩ ⟨0, hd⟩) h0
    simp [H] at this
  have hH_pos : 0 < ‖H‖ := norm_pos_iff.mpr hH_ne
  have hle : ‖H‖ ≤ ‖marginalDeriv w S ε‖ * ‖H‖ :=
    (norm_le_marginalDeriv w hε hS H).trans ((marginalDeriv w S ε).le_opNorm H)
  exact (le_mul_iff_one_le_left hH_pos).mp hle

end

end Papers.arxiv_2610_40070
