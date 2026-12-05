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

public import Papers.arxiv_2610_40070.KKT
public import PaperLib.Geometry.Riemannian.PositiveDefiniteHadamard
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Symmetric Frobenius Spaces, `Phi_C` Operator, and Joint Solution Map

This module aliases `SymMat` to the canonical Frobenius inner-product space `Matrix.SymMatrix`,
constructs the product space `SymTuple` and the block-diagonal extraction/embedding operators
`SymMat.diagCLM` and `SymTuple.diagAdjCLM`, proves openness of the positive-definite marginal cone
`SymTuple.posDefDomain`, constructs the self-adjoint positive-definite operator `phiOp` (`\Phi_C`)
and its inverse equivalence `phiOpEquiv`, and defines the joint solution map `jointSolMap`.

## Main declarations

* `SymMat`, `SymTuple`, `symMat_inner_eq_frobInner`, `symMat_norm_eq_frobNorm`,
  `SymMat.toMatrixCLM`, `SymMat.diagCLM`, `SymTuple.diagAdjCLM`, `inner_diagAdjCLM`,
  `SymTuple.posDefDomain`, `isOpen_posDefDomain`
* `symMatConj`, `phiOp`, `phiOp_selfAdjoint`, `inner_phiOp_eq`, `phiOp_posDef`,
  `phiOp_isInvertible`, `phiOpEquiv`
* `jointSolMap`, `jointSolMap_val`

## Source correspondence

* Section 3.1 (`multimargins_main.tex:285-329`): `eq:Phi-def`, `thm:regularity-implicit`,
  `rem:joint-differential`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2610_40070

open Matrix Filter Topology
open scoped RealInnerProductSpace MatrixOrder

public section

/-! ### Symmetric Matrix and Marginal-Tuple Frobenius Spaces -/

/-- Space `S_n(\mathbb{R})` of real symmetric `n × n` matrices equipped with the Frobenius inner
product `\langle A, B \rangle_{\mathrm{F}} = \mathrm{tr}(A B^\top)` (`Matrix.SymMatrix`). -/
abbrev SymMat (n : Type*) : Type _ := Matrix.SymMatrix n

lemma symMat_inner_eq_frobInner {n : Type*} [Fintype n] (A B : SymMat n) :
    ⟪A, B⟫ = frobInner A.val B.val := by
  rw [Matrix.SymMatrix.inner_eq_trace, frobInner_eq_trace_mul_of_isSymm B.isSymm]

lemma symMat_norm_eq_frobNorm {n : Type*} [Fintype n] (A : SymMat n) :
    ‖A‖ = frobNorm A.val := by
  rw [← Real.sqrt_sq (norm_nonneg A), ← real_inner_self_eq_norm_sq, symMat_inner_eq_frobInner,
    frobNorm_def, frobNormSq_def]

/-- Continuous linear embedding `SymMat n →L[ℝ] Matrix n n ℝ`. -/
noncomputable def SymMat.toMatrixCLM (n : Type*) [Fintype n] : SymMat n →L[ℝ] Matrix n n ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.SymMatrix.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp]
lemma SymMat.toMatrixCLM_apply {n : Type*} [Fintype n] (A : SymMat n) :
    SymMat.toMatrixCLM n A = A.val := by rfl

/-- Euclidean product space `(S_d(\mathbb{R}))^p` equipped with the `L^2` tuple Frobenius
inner product `\langle \underline{A}, \underline{B} \rangle_{\mathcal{X}}`. -/
abbrev SymTuple (p d : ℕ) : Type :=
  PiLp 2 (fun _ : Fin p ↦ SymMat (Fin d))

lemma SymTuple.inner_eq_tupleFrobInner {p d : ℕ} (U V : SymTuple p d) :
    ⟪U, V⟫ = tupleFrobInner (fun i ↦ (U i).val) (fun i ↦ (V i).val) := by
  rw [PiLp.inner_apply, tupleFrobInner_def]
  exact Finset.sum_congr rfl fun i _ ↦ symMat_inner_eq_frobInner _ _

lemma SymTuple.norm_eq_tupleFrobNorm {p d : ℕ} (V : SymTuple p d) :
    ‖V‖ = tupleFrobNorm (fun i ↦ (V i).val) := by
  rw [PiLp.norm_eq_of_L2, tupleFrobNorm_def, tupleFrobNormSq_def, tupleFrobInner_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [symMat_norm_eq_frobNorm, frobNorm_sq, frobNormSq_def]

/-- Continuous linear block-diagonal extraction `\mathrm{diag} : S_{dp}(\mathbb{R}) \to
(S_d(\mathbb{R}))^p`. -/
noncomputable def SymMat.diagCLM {p d : ℕ} : SymMat (Fin p × Fin d) →L[ℝ] SymTuple p d :=
  LinearMap.toContinuousLinearMap
    { toFun M := WithLp.toLp 2 fun i : Fin p ↦
        ⟨blockDiag M.val i, by rw [blockDiag_def]; exact M.isSymm.submatrix (Prod.mk i)⟩
      map_add' _ _ := by ext i a b; simp
      map_smul' _ _ := by ext i a b; simp }

@[simp]
lemma SymMat.diagCLM_apply_val {p d : ℕ} (M : SymMat (Fin p × Fin d)) (i : Fin p) :
    (SymMat.diagCLM M i).val = blockDiag M.val i := by rfl

/-- Continuous linear block-diagonal embedding `\mathrm{diag}^* : (S_d(\mathbb{R}))^p \to
S_{dp}(\mathbb{R})`. -/
noncomputable def SymTuple.diagAdjCLM {p d : ℕ} : SymTuple p d →L[ℝ] SymMat (Fin p × Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun V :=
        ⟨blockDiagAdj (fun i ↦ (V i).val), (isSymm_blockDiagAdj_iff _).mpr fun i ↦ (V i).isSymm⟩
      map_add' _ _ := by ext ⟨i, a⟩ ⟨j, b⟩; simp; split_ifs <;> simp
      map_smul' _ _ := by ext ⟨i, a⟩ ⟨j, b⟩; simp }

@[simp]
lemma SymTuple.diagAdjCLM_val {p d : ℕ} (V : SymTuple p d) :
    (SymTuple.diagAdjCLM V).val = blockDiagAdj (fun i ↦ (V i).val) := by rfl

@[simp]
lemma SymMat.diagCLM_diagAdjCLM {p d : ℕ} (V : SymTuple p d) :
    SymMat.diagCLM (SymTuple.diagAdjCLM V) = V := by
  ext i a b; simp

/-- Adjointness of `SymTuple.diagAdjCLM` and `SymMat.diagCLM` with respect to the Frobenius
inner products. -/
theorem inner_diagAdjCLM {p d : ℕ} (V : SymTuple p d) (M : SymMat (Fin p × Fin d)) :
    ⟪SymTuple.diagAdjCLM V, M⟫ = ⟪V, SymMat.diagCLM M⟫ := by
  rw [symMat_inner_eq_frobInner, SymTuple.inner_eq_tupleFrobInner, SymTuple.diagAdjCLM_val]
  simpa only [SymMat.diagCLM_apply_val] using
    (tupleFrobInner_blockDiag (fun i ↦ (V i).val) M.val).symm

/-- Open positive-definite marginal cone `(S_d^{++}(\mathbb{R}))^p` in `SymTuple p d`. -/
def SymTuple.posDefDomain (p d : ℕ) : Set (SymTuple p d) :=
  {S | ∀ i, (S i).val.PosDef}

lemma mem_posDefDomain_iff {p d : ℕ} {S : SymTuple p d} :
    S ∈ SymTuple.posDefDomain p d ↔ ∀ i, (S i).val.PosDef := by rfl

/-- The positive-definite marginal cone `SymTuple.posDefDomain p d` is open in `SymTuple p d`. -/
theorem isOpen_posDefDomain (p d : ℕ) : IsOpen (SymTuple.posDefDomain p d) := by
  have heq : SymTuple.posDefDomain p d = ⋂ i : Fin p,
      (fun S : SymTuple p d ↦ S i) ⁻¹'
        (Matrix.posDefCone (Fin d) : Set (SymMat (Fin d))) := by
    ext S
    simp only [mem_posDefDomain_iff, Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe,
      Matrix.mem_posDefCone_iff]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    (Matrix.posDefCone (Fin d)).isOpen.preimage (PiLp.continuous_apply 2 _ i)

/-! ### Operator `\Phi_C`, Self-Adjointness, Positivity, and Invertibility -/

/-- Symmetric conjugation operator `A ↦ C * A * C` on `SymMat n`. -/
noncomputable def symMatConj {n : Type*} [Fintype n] (C : SymMat n) :
    SymMat n →L[ℝ] SymMat n :=
  LinearMap.toContinuousLinearMap
    { toFun A := ⟨C.val * A.val * C.val, by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, C.isSymm.eq, A.isSymm.eq,
          Matrix.mul_assoc]⟩
      map_add' _ _ := by ext i j; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' _ _ := by ext i j; simp [Matrix.mul_smul, Matrix.smul_mul] }

@[simp]
lemma symMatConj_val {n : Type*} [Fintype n] (C A : SymMat n) :
    (symMatConj C A).val = C.val * A.val * C.val := by rfl

/-- Linear operator `\Phi_C(\underline{V}) = \mathrm{diag}(C\,\mathrm{diag}^*(\underline{V})\,C)`
on `SymTuple p d` (`eq:Phi-def`). -/
noncomputable def phiOp {p d : ℕ} (C : SymMat (Fin p × Fin d)) :
    SymTuple p d →L[ℝ] SymTuple p d :=
  SymMat.diagCLM.comp ((symMatConj C).comp SymTuple.diagAdjCLM)

lemma phiOp_apply {p d : ℕ} (C : SymMat (Fin p × Fin d)) (V : SymTuple p d) :
    phiOp C V = SymMat.diagCLM (symMatConj C (SymTuple.diagAdjCLM V)) := by rfl

lemma phiOp_apply_val {p d : ℕ} (C : SymMat (Fin p × Fin d)) (V : SymTuple p d) (i : Fin p) :
    (phiOp C V i).val =
      blockDiag (C.val * blockDiagAdj (fun k ↦ (V k).val) * C.val) i := by rfl

lemma phiOp_apply_block {p d : ℕ} (C : SymMat (Fin p × Fin d)) (V : SymTuple p d) (i : Fin p) :
    (phiOp C V i).val =
      ∑ k : Fin p, blockOffDiag C.val i k * (V k).val * (blockOffDiag C.val i k)ᵀ := by
  rw [phiOp_apply_val, ← blockOffDiag_self, blockOffDiag_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [blockOffDiag_mul_blockDiagAdj]
  congr 1
  rw [← blockOffDiag_transpose, C.isSymm.eq]

/-- `phiOp C` is self-adjoint with respect to the tuple Frobenius inner product. -/
theorem phiOp_selfAdjoint {p d : ℕ} (C : SymMat (Fin p × Fin d)) (U V : SymTuple p d) :
    ⟪U, phiOp C V⟫ = ⟪phiOp C U, V⟫ := by
  change ⟪U, SymMat.diagCLM (symMatConj C (SymTuple.diagAdjCLM V))⟫ =
    ⟪SymMat.diagCLM (symMatConj C (SymTuple.diagAdjCLM U)), V⟫
  rw [← inner_diagAdjCLM]
  conv_rhs => rw [real_inner_comm, ← inner_diagAdjCLM]
  simp only [symMat_inner_eq_frobInner, frobInner_def, symMatConj_val]
  set A := (SymTuple.diagAdjCLM U).val
  set B := (SymTuple.diagAdjCLM V).val
  have hT₁ : (C.val * B * C.val)ᵀ = C.val * B * C.val := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, C.isSymm.eq, (SymTuple.diagAdjCLM V).isSymm.eq,
      Matrix.mul_assoc]
  have hT₂ : (C.val * A * C.val)ᵀ = C.val * A * C.val := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, C.isSymm.eq, (SymTuple.diagAdjCLM U).isSymm.eq,
      Matrix.mul_assoc]
  rw [hT₁, hT₂]
  calc (A * (C.val * B * C.val)).trace
      = (A * C.val * B * C.val).trace := by simp only [Matrix.mul_assoc]
    _ = (C.val * (A * C.val * B)).trace := Matrix.trace_mul_comm _ C.val
    _ = (C.val * A * C.val * B).trace := by simp only [Matrix.mul_assoc]
    _ = (B * (C.val * A * C.val)).trace := Matrix.trace_mul_comm _ B

@[simp]
lemma phiOp_adjoint {p d : ℕ} (C : SymMat (Fin p × Fin d)) :
    (phiOp C).adjoint = phiOp C := by
  symm
  exact (ContinuousLinearMap.eq_adjoint_iff (phiOp C) (phiOp C)).mpr
    fun x y ↦ (phiOp_selfAdjoint C x y).symm

/-- Quadratic form identity `\langle \underline{V}, \Phi_C(\underline{V}) \rangle =
\|C^{1/2}\,\mathrm{diag}^*(\underline{V})\,C^{1/2}\|_{\mathrm{F}}^2` for positive-semidefinite
`C`. -/
theorem inner_phiOp_eq {p d : ℕ} {C : SymMat (Fin p × Fin d)} (hC : C.val.PosSemidef)
    (V : SymTuple p d) :
    ⟪V, phiOp C V⟫ =
      frobNormSq (CFC.sqrt C.val * blockDiagAdj (fun i ↦ (V i).val) * CFC.sqrt C.val) := by
  classical
  set M := blockDiagAdj (fun i ↦ (V i).val)
  have hM_symm : M.IsSymm := (isSymm_blockDiagAdj_iff _).mpr fun i ↦ (V i).isSymm
  have hL : ⟪V, phiOp C V⟫ = (M * C.val * M * C.val).trace := by
    change ⟪V, SymMat.diagCLM (symMatConj C (SymTuple.diagAdjCLM V))⟫ = _
    rw [← inner_diagAdjCLM, symMat_inner_eq_frobInner, frobInner_def, SymTuple.diagAdjCLM_val,
      symMatConj_val]
    have hT : (C.val * M * C.val)ᵀ = C.val * M * C.val := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, C.isSymm.eq, hM_symm.eq, Matrix.mul_assoc]
    change (M * (C.val * M * C.val)ᵀ).trace = _
    rw [hT]
    simp only [Matrix.mul_assoc]
  have hS_herm : (CFC.sqrt C.val * M * CFC.sqrt C.val).IsHermitian :=
    Matrix.isHermitian_sqrt_mul_mul_sqrt C.val (Matrix.isHermitian_iff_isSymm.mpr hM_symm)
  have hR : frobNormSq (CFC.sqrt C.val * M * CFC.sqrt C.val) = (M * C.val * M * C.val).trace := by
    rw [frobNormSq_def, frobInner_def, hS_herm.isSymm.eq]
    exact hC.trace_sqrt_mul_mul_sqrt_mul_self M
  exact hL.trans hR.symm

/-- Strict positive definiteness of `phiOp C` for positive-definite `C`. -/
theorem phiOp_posDef {p d : ℕ} {C : SymMat (Fin p × Fin d)} (hC : C.val.PosDef)
    {V : SymTuple p d} (hV : V ≠ 0) :
    0 < ⟪V, phiOp C V⟫ := by
  rw [inner_phiOp_eq hC.posSemidef V]
  refine lt_of_le_of_ne (frobNormSq_nonneg _) (Ne.symm fun h0 ↦ hV ?_)
  rw [frobNormSq_eq_zero_iff] at h0
  have hunit : IsUnit (CFC.sqrt C.val).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hC.isStrictlyPositive.isUnit_cfcSqrt C.val)
  have hM0 : blockDiagAdj (fun i ↦ (V i).val) = 0 := by
    have h1 : ((CFC.sqrt C.val)⁻¹ * CFC.sqrt C.val) * blockDiagAdj (fun i ↦ (V i).val) *
        (CFC.sqrt C.val * (CFC.sqrt C.val)⁻¹) = 0 := by
      calc ((CFC.sqrt C.val)⁻¹ * CFC.sqrt C.val) * blockDiagAdj (fun i ↦ (V i).val) *
              (CFC.sqrt C.val * (CFC.sqrt C.val)⁻¹)
          = (CFC.sqrt C.val)⁻¹ *
              (CFC.sqrt C.val * blockDiagAdj (fun i ↦ (V i).val) * CFC.sqrt C.val) *
              (CFC.sqrt C.val)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    rwa [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul, Matrix.mul_nonsing_inv _ hunit,
      Matrix.mul_one] at h1
  ext i a b
  simpa using congrArg (fun M ↦ blockDiag M i a b) hM0

private lemma phiOp_injective {p d : ℕ} {C : SymMat (Fin p × Fin d)} (hC : C.val.PosDef) :
    Function.Injective (phiOp C) := by
  rw [injective_iff_map_eq_zero]
  intro V hV
  by_contra hne
  have hpos := phiOp_posDef hC hne
  rw [hV, inner_zero_right] at hpos
  exact lt_irrefl 0 hpos

/-- Continuous linear equivalence `\Phi_C : SymTuple p d \simeq_L SymTuple p d` when
`C.val.PosDef`. -/
noncomputable def phiOpEquiv {p d : ℕ} (C : SymMat (Fin p × Fin d)) (hC : C.val.PosDef) :
    SymTuple p d ≃L[ℝ] SymTuple p d :=
  let hinj := phiOp_injective hC
  let hbij : Function.Bijective (phiOp C : SymTuple p d →ₗ[ℝ] SymTuple p d) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  (LinearEquiv.ofBijective (phiOp C : SymTuple p d →ₗ[ℝ] SymTuple p d) hbij).toContinuousLinearEquiv

/-- Invertibility of `phiOp C` as a continuous linear map when `C.val.PosDef`. -/
theorem phiOp_isInvertible {p d : ℕ} {C : SymMat (Fin p × Fin d)} (hC : C.val.PosDef) :
    (phiOp C).IsInvertible :=
  ⟨phiOpEquiv C hC, rfl⟩

@[simp]
lemma phiOpEquiv_apply {p d : ℕ} (C : SymMat (Fin p × Fin d)) (hC : C.val.PosDef)
    (V : SymTuple p d) :
    phiOpEquiv C hC V = phiOp C V := by rfl

@[simp]
lemma phiOp_phiOpEquiv_symm {p d : ℕ} (C : SymMat (Fin p × Fin d)) (hC : C.val.PosDef)
    (V : SymTuple p d) :
    phiOp C ((phiOpEquiv C hC).symm V) = V :=
  (phiOpEquiv C hC).apply_symm_apply V

@[simp]
lemma phiOpEquiv_symm_phiOp {p d : ℕ} (C : SymMat (Fin p × Fin d)) (hC : C.val.PosDef)
    (V : SymTuple p d) :
    (phiOpEquiv C hC).symm (phiOp C V) = V :=
  (phiOpEquiv C hC).symm_apply_apply V

lemma phiOpEquiv_symm_selfAdjoint {p d : ℕ} (C : SymMat (Fin p × Fin d)) (hC : C.val.PosDef)
    (U V : SymTuple p d) :
    ⟪U, (phiOpEquiv C hC).symm V⟫ = ⟪(phiOpEquiv C hC).symm U, V⟫ := by
  calc ⟪U, (phiOpEquiv C hC).symm V⟫
      = ⟪phiOp C ((phiOpEquiv C hC).symm U), (phiOpEquiv C hC).symm V⟫ := by
          rw [phiOp_phiOpEquiv_symm]
    _ = ⟪(phiOpEquiv C hC).symm U, phiOp C ((phiOpEquiv C hC).symm V)⟫ :=
        (phiOp_selfAdjoint C _ _).symm
    _ = ⟪(phiOpEquiv C hC).symm U, V⟫ := by rw [phiOp_phiOpEquiv_symm]

@[simp]
lemma phiOpEquiv_symm_adjoint {p d : ℕ} (C : SymMat (Fin p × Fin d)) (hC : C.val.PosDef) :
    ((phiOpEquiv C hC).symm : SymTuple p d →L[ℝ] SymTuple p d).adjoint =
      (phiOpEquiv C hC).symm := by
  symm
  exact (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    fun x y ↦ (phiOpEquiv_symm_selfAdjoint C hC x y).symm

/-! ### Joint Entropic OT Solution Map -/

/-- Joint entropic OT covariance solution map `(S, w) ↦ C_{S, w}` (`thm:regularity-implicit`,
`rem:joint-differential`), guarded to `0` outside the positive-definite domain. -/
noncomputable def jointSolMap (p d : ℕ) (ε : ℝ)
    (x : SymTuple p d × WeightTuple p d) : SymMat (Fin p × Fin d) := by
  classical
  exact if h : 0 < ε ∧ x.1 ∈ SymTuple.posDefDomain p d then
    ⟨weightedSolution x.2 (fun i ↦ (x.1 i).val) ε,
      Matrix.isHermitian_iff_isSymm.mp
        (weightedSolution_posDef x.2 h.1 (mem_posDefDomain_iff.mp h.2)).isHermitian⟩
  else 0

@[simp]
lemma jointSolMap_val {p d : ℕ} (w : WeightTuple p d) {S : SymTuple p d} {ε : ℝ}
    (hε : 0 < ε) (hS : S ∈ SymTuple.posDefDomain p d) :
    (jointSolMap p d ε (S, w)).val = weightedSolution w (fun i ↦ (S i).val) ε := by
  classical
  have h : 0 < ε ∧ (S, w).1 ∈ SymTuple.posDefDomain p d := ⟨hε, hS⟩
  rw [jointSolMap, dite_eq_left h]

lemma jointSolMap_of_not {p d : ℕ} {ε : ℝ} {x : SymTuple p d × WeightTuple p d}
    (hx : ¬ (0 < ε ∧ x.1 ∈ SymTuple.posDefDomain p d)) :
    jointSolMap p d ε x = 0 := by
  classical
  rw [jointSolMap, dite_eq_right_iff]
  intro h
  exact absurd h hx

end

end Papers.arxiv_2610_40070
