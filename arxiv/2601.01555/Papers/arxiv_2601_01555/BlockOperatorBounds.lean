module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Sababheh, Hamid Reza Moradi, "More
   inner product bounds with applications", arXiv:2601.01555, https://arxiv.org/abs/2601.01555.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Papers.arxiv_2601_01555.OperatorMatrixBounds
public import TauCeti.Analysis.InnerProductSpace.Modulus

/-!
# Numerical Radius Bounds for Block and Single Operators

Formalization of the `2 × 2` block-operator and single-operator numerical radius corollaries in
Section 3 of *More inner product bounds with applications* (`arXiv:2601.01555v1`) by Mohammad
Sababheh and Hamid Reza Moradi.

## Main declarations

* `Papers.arxiv_2601_01555.numericalRadius_blockOp_le_cor1`,
  `Papers.arxiv_2601_01555.numericalRadius_blockOp_diag_le`,
  `Papers.arxiv_2601_01555.numericalRadius_blockOp_offDiag_le`,
  `Papers.arxiv_2601_01555.numericalRadius_blockOp_offDiag_le_half_add_norm`,
  `Papers.arxiv_2601_01555.numericalRadius_blockOp_upperRow_le`: first `2 × 2` block operator
  numerical radius bound and its diagonal, off-diagonal, and upper-row specializations.
* `Papers.arxiv_2601_01555.numericalRadius_le_cor2` and
  `Papers.arxiv_2601_01555.cor2_bound_le_opNorm`: first single-operator numerical radius bound
  refining `ω(B) ≤ ‖B‖`.
* `Papers.arxiv_2601_01555.numericalRadius_blockOp_le_cor3`,
  `Papers.arxiv_2601_01555.numericalRadius_le_cor4`, and
  `Papers.arxiv_2601_01555.cor4_bound_le_cor2_bound`: second `2 × 2` block numerical radius
  bound and its single-operator specialization improving upon the first bound.

## Source correspondence

Cites `Inner_w_Mixed.tex` (`arXiv:2601.01555v1`, Section 3):
* Corollary 3.1: `Papers.arxiv_2601_01555.numericalRadius_blockOp_le_cor1`.
* Remark 3.3, Eq. (3.2): `Papers.arxiv_2601_01555.numericalRadius_blockOp_offDiag_le`,
  `Papers.arxiv_2601_01555.numericalRadius_blockOp_offDiag_le_half_add_norm`.
* Remark 3.4, Eq. (3.3): `Papers.arxiv_2601_01555.numericalRadius_blockOp_upperRow_le`.
* Corollary 3.2: `Papers.arxiv_2601_01555.numericalRadius_le_cor2`.
* Corollary 3.3: `Papers.arxiv_2601_01555.numericalRadius_blockOp_le_cor3`.
* Corollary 3.4: `Papers.arxiv_2601_01555.numericalRadius_le_cor4`.
-/

@[expose] public section

noncomputable section

open scoped InnerProduct InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2601_01555

section

universe u₁ u₂

private abbrev pairSpace (H₁ : Type u₁) (H₂ : Type u₂) : Fin 2 → Type (max u₁ u₂)
  | ⟨0, _⟩ => ULift.{u₂, u₁} H₁
  | ⟨1, _⟩ => ULift.{u₁, u₂} H₂

private local instance instNormedAddCommGroupPairSpace {H₁ : Type u₁} {H₂ : Type u₂}
    [NormedAddCommGroup H₁] [NormedAddCommGroup H₂] :
    ∀ i : Fin 2, NormedAddCommGroup (pairSpace H₁ H₂ i)
  | ⟨0, _⟩ => ULift.normedAddCommGroup
  | ⟨1, _⟩ => ULift.normedAddCommGroup

private local instance instInnerULift (E : Type u₁) [Inner ℂ E] :
    Inner ℂ (ULift.{u₂, u₁} E) where
  inner x y := ⟪x.down, y.down⟫_ℂ

private local instance instInnerProductSpaceULift (E : Type u₁)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    InnerProductSpace ℂ (ULift.{u₂, u₁} E) where
  norm_sq_eq_re_inner x := norm_sq_eq_re_inner x.down
  conj_inner_symm x y := inner_conj_symm x.down y.down
  add_left x y z := inner_add_left x.down y.down z.down
  smul_left x y r := inner_smul_left x.down y.down r

private local instance instInnerProductSpacePairSpace {H₁ : Type u₁} {H₂ : Type u₂}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] :
    ∀ i : Fin 2, InnerProductSpace ℂ (pairSpace H₁ H₂ i)
  | ⟨0, _⟩ => instInnerProductSpaceULift H₁
  | ⟨1, _⟩ => instInnerProductSpaceULift H₂

private local instance instCompleteSpacePairSpace {H₁ : Type u₁} {H₂ : Type u₂}
    [NormedAddCommGroup H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [CompleteSpace H₂] :
    ∀ i : Fin 2, CompleteSpace (pairSpace H₁ H₂ i)
  | ⟨0, _⟩ => ULift.instCompleteSpace
  | ⟨1, _⟩ => ULift.instCompleteSpace

section TwoByTwoBridge

private def liftCLM {X Y X' Y' : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup X'] [NormedAddCommGroup Y']
    [NormedSpace ℂ X] [NormedSpace ℂ Y] [NormedSpace ℂ X'] [NormedSpace ℂ Y']
    (eY : Y ≃ₗᵢ[ℂ] Y') (eX : X ≃ₗᵢ[ℂ] X') (F : X →L[ℂ] Y) : X' →L[ℂ] Y' :=
  (eY : Y →L[ℂ] Y') ∘L F ∘L (eX.symm : X' →L[ℂ] X)

@[simp]
private lemma liftCLM_apply {X Y X' Y' : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup X'] [NormedAddCommGroup Y']
    [NormedSpace ℂ X] [NormedSpace ℂ Y] [NormedSpace ℂ X'] [NormedSpace ℂ Y']
    (eY : Y ≃ₗᵢ[ℂ] Y') (eX : X ≃ₗᵢ[ℂ] X') (F : X →L[ℂ] Y) (x : X') :
    liftCLM eY eX F x = eY (F (eX.symm x)) :=
  rfl

private lemma norm_liftCLM {X Y X' Y' : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup X'] [NormedAddCommGroup Y']
    [NormedSpace ℂ X] [NormedSpace ℂ Y] [NormedSpace ℂ X'] [NormedSpace ℂ Y']
    (eY : Y ≃ₗᵢ[ℂ] Y') (eX : X ≃ₗᵢ[ℂ] X') (F : X →L[ℂ] Y) :
    ‖liftCLM eY eX F‖ = ‖F‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F) fun x' ↦ ?_
    rw [liftCLM_apply, eY.norm_map]
    simpa only [eX.symm.norm_map] using F.le_opNorm (eX.symm x')
  · refine ContinuousLinearMap.opNorm_le_bound F (norm_nonneg _) fun x ↦ ?_
    have hx : F x = eY.symm (liftCLM eY eX F (eX x)) := by simp
    rw [hx, eY.symm.norm_map]
    simpa only [eX.norm_map] using (liftCLM eY eX F).le_opNorm (eX x)

private lemma adjoint_liftCLM {X Y X' Y' : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup X'] [InnerProductSpace ℂ X'] [CompleteSpace X']
    [NormedAddCommGroup Y'] [InnerProductSpace ℂ Y'] [CompleteSpace Y']
    (eY : Y ≃ₗᵢ[ℂ] Y') (eX : X ≃ₗᵢ[ℂ] X') (F : X →L[ℂ] Y) :
    (liftCLM eY eX F)† = liftCLM eX eY (F†) := by
  rw [liftCLM, liftCLM, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    LinearIsometryEquiv.adjoint_eq_symm, LinearIsometryEquiv.adjoint_eq_symm,
    LinearIsometryEquiv.symm_symm, ContinuousLinearMap.comp_assoc]

private lemma modulus_liftCLM {X Y X' Y' : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup X'] [InnerProductSpace ℂ X'] [CompleteSpace X']
    [NormedAddCommGroup Y'] [InnerProductSpace ℂ Y'] [CompleteSpace Y']
    (eY : Y ≃ₗᵢ[ℂ] Y') (eX : X ≃ₗᵢ[ℂ] X') (F : X →L[ℂ] Y) :
    (liftCLM eY eX F).modulus = liftCLM eX eX F.modulus :=
  ContinuousLinearMap.modulus_conj eY eX F

private lemma comp_liftCLM {X Y Z X' Y' Z' : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    [NormedAddCommGroup X'] [NormedAddCommGroup Y'] [NormedAddCommGroup Z']
    [NormedSpace ℂ X] [NormedSpace ℂ Y] [NormedSpace ℂ Z]
    [NormedSpace ℂ X'] [NormedSpace ℂ Y'] [NormedSpace ℂ Z']
    (eZ : Z ≃ₗᵢ[ℂ] Z') (eY : Y ≃ₗᵢ[ℂ] Y') (eX : X ≃ₗᵢ[ℂ] X')
    (G : Y →L[ℂ] Z) (F : X →L[ℂ] Y) :
    liftCLM eZ eY G ∘L liftCLM eY eX F = liftCLM eZ eX (G ∘L F) := by
  ext x'
  simp

private lemma add_liftCLM {X Y X' Y' : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup X'] [NormedAddCommGroup Y']
    [NormedSpace ℂ X] [NormedSpace ℂ Y] [NormedSpace ℂ X'] [NormedSpace ℂ Y']
    (eY : Y ≃ₗᵢ[ℂ] Y') (eX : X ≃ₗᵢ[ℂ] X') (F G : X →L[ℂ] Y) :
    liftCLM eY eX F + liftCLM eY eX G = liftCLM eY eX (F + G) := by
  ext x'
  simp

private lemma smul_liftCLM {X Y X' Y' : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup X'] [NormedAddCommGroup Y']
    [NormedSpace ℂ X] [NormedSpace ℂ Y] [NormedSpace ℂ X'] [NormedSpace ℂ Y']
    (eY : Y ≃ₗᵢ[ℂ] Y') (eX : X ≃ₗᵢ[ℂ] X') (c : ℂ) (F : X →L[ℂ] Y) :
    c • liftCLM eY eX F = liftCLM eY eX (c • F) := by
  ext x'
  simp

private lemma sq_liftCLM {X X' : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup X']
    [NormedSpace ℂ X] [NormedSpace ℂ X']
    (eX : X ≃ₗᵢ[ℂ] X') (F : X →L[ℂ] X) :
    liftCLM eX eX F ^ 2 = liftCLM eX eX (F ^ 2) := by
  rw [sq, sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, comp_liftCLM]

private lemma numericalRadius_liftCLM {X X' : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup X'] [InnerProductSpace ℂ X']
    (eX : X ≃ₗᵢ[ℂ] X') (F : X →L[ℂ] X) :
    (liftCLM eX eX F).numericalRadius = F.numericalRadius := by
  simpa [liftCLM] using ContinuousLinearMap.numericalRadius_linearIsometryEquiv_conj eX.symm F

private def pairEquiv (H₁ : Type u₁) (H₂ : Type u₂)
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] :
    WithLp 2 (H₁ × H₂) ≃ₗᵢ[ℂ] PiLp 2 (pairSpace H₁ H₂) where
  toFun x := WithLp.toLp 2 fun i : Fin 2 ↦ match i with
    | ⟨0, _⟩ => ULift.up.{u₂, u₁} x.fst
    | ⟨1, _⟩ => ULift.up.{u₁, u₂} x.snd
  invFun y := WithLp.toLp 2 ((y 0).down, (y 1).down)
  left_inv x := WithLp.ofLp_injective 2 <| Prod.ext rfl rfl
  right_inv y := WithLp.ofLp_injective 2 <| funext fun i ↦ by
    fin_cases i <;> rfl
  map_add' x y := WithLp.ofLp_injective 2 <| funext fun i ↦ by
    fin_cases i <;> rfl
  map_smul' c x := WithLp.ofLp_injective 2 <| funext fun i ↦ by
    fin_cases i <;> rfl
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, Fin.sum_univ_two]
    rfl

private def block2x2 {H₁ : Type u₁} {H₂ : Type u₂}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₁) (C : H₁ →L[ℂ] H₂) (D : H₂ →L[ℂ] H₂) :
    ∀ i j : Fin 2, pairSpace H₁ H₂ j →L[ℂ] pairSpace H₁ H₂ i
  | ⟨0, _⟩, ⟨0, _⟩ =>
      liftCLM (LinearIsometryEquiv.ulift ℂ H₁ : ULift.{u₂, u₁} H₁ ≃ₗᵢ[ℂ] H₁).symm
        (LinearIsometryEquiv.ulift ℂ H₁ : ULift.{u₂, u₁} H₁ ≃ₗᵢ[ℂ] H₁).symm A
  | ⟨0, _⟩, ⟨1, _⟩ =>
      liftCLM (LinearIsometryEquiv.ulift ℂ H₁ : ULift.{u₂, u₁} H₁ ≃ₗᵢ[ℂ] H₁).symm
        (LinearIsometryEquiv.ulift ℂ H₂ : ULift.{u₁, u₂} H₂ ≃ₗᵢ[ℂ] H₂).symm B
  | ⟨1, _⟩, ⟨0, _⟩ =>
      liftCLM (LinearIsometryEquiv.ulift ℂ H₂ : ULift.{u₁, u₂} H₂ ≃ₗᵢ[ℂ] H₂).symm
        (LinearIsometryEquiv.ulift ℂ H₁ : ULift.{u₂, u₁} H₁ ≃ₗᵢ[ℂ] H₁).symm C
  | ⟨1, _⟩, ⟨1, _⟩ =>
      liftCLM (LinearIsometryEquiv.ulift ℂ H₂ : ULift.{u₁, u₂} H₂ ≃ₗᵢ[ℂ] H₂).symm
        (LinearIsometryEquiv.ulift ℂ H₂ : ULift.{u₁, u₂} H₂ ≃ₗᵢ[ℂ] H₂).symm D

private lemma numericalRadius_blockOp_eq_opMatrix {H₁ : Type u₁} {H₂ : Type u₂}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₁) (C : H₁ →L[ℂ] H₂) (D : H₂ →L[ℂ] H₂) :
    (ContinuousLinearMap.blockOp A B C D).numericalRadius =
      (opMatrix (block2x2 A B C D)).numericalRadius := by
  set e := pairEquiv H₁ H₂
  have hconj :
      (e.symm : PiLp 2 (pairSpace H₁ H₂) →L[ℂ] WithLp 2 (H₁ × H₂)) ∘L
        opMatrix (block2x2 A B C D) ∘L
        (e : WithLp 2 (H₁ × H₂) →L[ℂ] PiLp 2 (pairSpace H₁ H₂)) =
      ContinuousLinearMap.blockOp A B C D := by
    ext x
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
    · change (opMatrix (block2x2 A B C D) (e x) 0).down = _
      rw [opMatrix_apply, Fin.sum_univ_two]
      rfl
    · change (opMatrix (block2x2 A B C D) (e x) 1).down = _
      rw [opMatrix_apply, Fin.sum_univ_two]
      rfl
  rw [← hconj]
  exact ContinuousLinearMap.numericalRadius_linearIsometryEquiv_conj e (opMatrix (block2x2 A B C D))

end TwoByTwoBridge

section CorollariesAndRemarks

/-- First `2 × 2` block operator numerical radius bound:
`ω(blockOp A B C D) ≤ (1 / 2) * (ω(A) + ω(D)) +
  (1 / 2) * √((ω(A) - ω(D)) ^ 2 + ω(|B| + i|C†|) * ω(|B†| + i|C|) + ‖B‖ * ‖C‖ + ω(C ∘L B))`.
-/
theorem numericalRadius_blockOp_le_cor1 {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₁) (C : H₁ →L[ℂ] H₂) (D : H₂ →L[ℂ] H₂) :
    (ContinuousLinearMap.blockOp A B C D).numericalRadius ≤
      (1 / 2 : ℝ) * (A.numericalRadius + D.numericalRadius) +
        (1 / 2 : ℝ) * √((A.numericalRadius - D.numericalRadius) ^ 2 +
          (B.modulus + Complex.I • (C†).modulus).numericalRadius *
          ((B†).modulus + Complex.I • C.modulus).numericalRadius +
          ‖B‖ * ‖C‖ + (C ∘L B).numericalRadius) := by
  set T := block2x2 A B C D
  have h00 : alphaEntry T 0 0 = A.numericalRadius := by
    rw [alphaEntry_def]
    simp only [↓reduceIte]
    exact numericalRadius_liftCLM _ A
  have h11 : alphaEntry T 1 1 = D.numericalRadius := by
    rw [alphaEntry_def]
    simp only [↓reduceIte]
    exact numericalRadius_liftCLM _ D
  have h10 : alphaEntry T 1 0 = 0 := by
    simp [alphaEntry_def]
  set c : ℝ :=
    √((B.modulus + Complex.I • (C†).modulus).numericalRadius *
      ((B†).modulus + Complex.I • C.modulus).numericalRadius +
      ‖B‖ * ‖C‖ + (C ∘L B).numericalRadius)
  have h01 : alphaEntry T 0 1 = c := by
    have hlt : (0 : Fin 2) < 1 := by decide
    have hne : (0 : Fin 2) ≠ 1 := by decide
    simp only [alphaEntry_def, hne, ↓reduceIte, hlt]
    dsimp only [T, block2x2, c]
    rw [modulus_liftCLM, adjoint_liftCLM, modulus_liftCLM, smul_liftCLM, add_liftCLM,
      numericalRadius_liftCLM, adjoint_liftCLM, modulus_liftCLM, modulus_liftCLM, smul_liftCLM,
      add_liftCLM, numericalRadius_liftCLM, norm_liftCLM, norm_liftCLM, comp_liftCLM,
      numericalRadius_liftCLM]
  have hmat_eq : alphaMatrix T =
      matFinTwo (A.numericalRadius : ℂ) (c : ℂ) 0 (D.numericalRadius : ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  have hle1 : (ContinuousLinearMap.blockOp A B C D).numericalRadius ≤
      (alphaMatrix T).numericalRadius :=
    (numericalRadius_blockOp_eq_opMatrix A B C D).trans_le
      (numericalRadius_opMatrix_le_alpha T)
  have hle2 : (alphaMatrix T).numericalRadius ≤
      (1 / 2 : ℝ) * (A.numericalRadius + D.numericalRadius) +
        (1 / 2 : ℝ) * √((A.numericalRadius - D.numericalRadius) ^ 2 + c ^ 2) := by
    rw [hmat_eq]
    exact numericalRadius_matFinTwo_upperTri_le A.numericalRadius_nonneg
      (Real.sqrt_nonneg _) D.numericalRadius_nonneg
  have hc_sq : c ^ 2 =
      (B.modulus + Complex.I • (C†).modulus).numericalRadius *
        ((B†).modulus + Complex.I • C.modulus).numericalRadius +
        ‖B‖ * ‖C‖ + (C ∘L B).numericalRadius := by
    dsimp only [c]
    have h1 := (B.modulus + Complex.I • (C†).modulus).numericalRadius_nonneg
    have h2 := ((B†).modulus + Complex.I • C.modulus).numericalRadius_nonneg
    have h3 := (C ∘L B).numericalRadius_nonneg
    exact Real.sq_sqrt (by positivity)
  rw [hc_sq] at hle2
  exact hle1.trans (by simpa only [add_assoc] using hle2)

/-- Diagonal block specialization: `(blockOp A 0 0 D).numericalRadius ≤ max ω(A) ω(D)`. -/
theorem numericalRadius_blockOp_diag_le {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℂ] H₁) (D : H₂ →L[ℂ] H₂) :
    (ContinuousLinearMap.blockOp A (0 : H₂ →L[ℂ] H₁) (0 : H₁ →L[ℂ] H₂) D).numericalRadius ≤
      max A.numericalRadius D.numericalRadius := by
  have h := numericalRadius_blockOp_le_cor1 A (0 : H₂ →L[ℂ] H₁) (0 : H₁ →L[ℂ] H₂) D
  simp only [ContinuousLinearMap.modulus_zero, LinearIsometryEquiv.map_zero, smul_zero, add_zero,
    ContinuousLinearMap.numericalRadius_zero, mul_zero, norm_zero,
    ContinuousLinearMap.zero_comp, Real.sqrt_sq_eq_abs] at h
  rcases le_total A.numericalRadius D.numericalRadius with had | hda
  · rw [abs_of_nonpos (sub_nonpos.mpr had)] at h
    rw [max_eq_right had]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hda)] at h
    rw [max_eq_left hda]
    linarith

/-- Off-diagonal block specialization:
`ω(blockOp 0 B C 0) ≤ (1 / 2) * √(ω(|B| + i|C†|) * ω(|B†| + i|C|) + ‖B‖ * ‖C‖ + ω(C ∘L B))`. -/
theorem numericalRadius_blockOp_offDiag_le {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (B : H₂ →L[ℂ] H₁) (C : H₁ →L[ℂ] H₂) :
    (ContinuousLinearMap.blockOp (0 : H₁ →L[ℂ] H₁) B C (0 : H₂ →L[ℂ] H₂)).numericalRadius ≤
      (1 / 2 : ℝ) * √((B.modulus + Complex.I • (C†).modulus).numericalRadius *
        ((B†).modulus + Complex.I • C.modulus).numericalRadius +
        ‖B‖ * ‖C‖ + (C ∘L B).numericalRadius) := by
  have h := numericalRadius_blockOp_le_cor1 (0 : H₁ →L[ℂ] H₁) B C (0 : H₂ →L[ℂ] H₂)
  simpa using h

/-- Refinement of Hirzallah–Kittaneh–Shebrawi's off-diagonal inequality:
`ω(blockOp 0 B C 0) ≤ (‖B‖ + ‖C‖) / 2`. -/
theorem numericalRadius_blockOp_offDiag_le_half_add_norm {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (B : H₂ →L[ℂ] H₁) (C : H₁ →L[ℂ] H₂) :
    (ContinuousLinearMap.blockOp (0 : H₁ →L[ℂ] H₁) B C (0 : H₂ →L[ℂ] H₂)).numericalRadius ≤
      (‖B‖ + ‖C‖) / 2 := by
  have h1 := numericalRadius_blockOp_offDiag_le B C
  have h2 := (lemma21_bound_le_bhunia_bound B C).trans (bhunia_bound_le_add_norm B C)
  linarith

/-- Upper-row block specialization:
`ω(blockOp A B 0 0) ≤ (1 / 2) * (ω(A) + √(ω(A) ^ 2 + ‖B‖ ^ 2))`. -/
theorem numericalRadius_blockOp_upperRow_le {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₁) :
    (ContinuousLinearMap.blockOp A B (0 : H₁ →L[ℂ] H₂) (0 : H₂ →L[ℂ] H₂)).numericalRadius ≤
      (1 / 2 : ℝ) * (A.numericalRadius + √(A.numericalRadius ^ 2 + ‖B‖ ^ 2)) := by
  have h := numericalRadius_blockOp_le_cor1 A B (0 : H₁ →L[ℂ] H₂) (0 : H₂ →L[ℂ] H₂)
  simp only [ContinuousLinearMap.numericalRadius_zero, add_zero, sub_zero,
    LinearIsometryEquiv.map_zero, ContinuousLinearMap.modulus_zero, smul_zero, norm_zero,
    mul_zero, ContinuousLinearMap.zero_comp] at h
  have hw1 : B.modulus.numericalRadius = ‖B‖ := by
    rw [B.isSelfAdjoint_modulus.numericalRadius_eq_opNorm, B.norm_modulus]
  have hw2 : (B†).modulus.numericalRadius = ‖B‖ := by
    rw [(B†).isSelfAdjoint_modulus.numericalRadius_eq_opNorm, (B†).norm_modulus,
      LinearIsometryEquiv.norm_map]
  rw [hw1, hw2, ← sq] at h
  linarith

private lemma numericalRadius_le_numericalRadius_blockOp_offDiag_self {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (B : H →L[ℂ] H) :
    B.numericalRadius ≤
      (ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) B B (0 : H →L[ℂ] H)).numericalRadius := by
  set M : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
    ContinuousLinearMap.blockOp (0 : H →L[ℂ] H) B B (0 : H →L[ℂ] H)
  refine ContinuousLinearMap.numericalRadius_le_iff M.numericalRadius_nonneg |>.mpr ?_
  intro x hx
  set z : WithLp 2 (H × H) := ((1 / √2 : ℝ) : ℂ) • WithLp.toLp 2 (x, x)
  have hz : ‖z‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg z) zero_le_one).mp ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, hx, one_div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hinner : ⟪z, M z⟫_ℂ = ⟪x, B x⟫_ℂ := by
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      ContinuousLinearMap.inner_blockOp_apply]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, zero_apply, inner_zero_right, zero_add, add_zero]
    rw [← two_smul ℂ ⟪x, B x⟫_ℂ, smul_eq_mul, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul,
      one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    push_cast
    ring
  rw [← hinner]
  simpa only [hz, one_pow, mul_one] using M.norm_inner_apply_self_le_numericalRadius z

private lemma numericalRadius_adjoint_modulus_add_I_smul {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (B : H →L[ℂ] H) :
    ((B†).modulus + Complex.I • B.modulus).numericalRadius =
      (B.modulus + Complex.I • (B†).modulus).numericalRadius := by
  have h1 : ((B†).modulus + Complex.I • B.modulus).numericalRadius =
      (Complex.I • ((B†).modulus + Complex.I • B.modulus)).numericalRadius := by
    rw [ContinuousLinearMap.numericalRadius_smul, Complex.norm_I, one_mul]
  have h2 : Complex.I • ((B†).modulus + Complex.I • B.modulus) =
      -(B.modulus + Complex.I • (B†).modulus)† := by
    rw [map_add, (ContinuousLinearMap.adjoint).map_smulₛₗ, ContinuousLinearMap.adjoint_modulus,
      ContinuousLinearMap.adjoint_modulus, Complex.conj_I, smul_add, smul_smul, Complex.I_mul_I]
    ext y
    simp only [neg_apply, add_apply, smul_apply, neg_smul, one_smul]
    abel
  rw [h1, h2, ContinuousLinearMap.numericalRadius_neg, ContinuousLinearMap.numericalRadius_adjoint]

/-- First single-operator numerical radius bound:
`ω(B) ≤ (1 / 2) * √(ω(|B| + i|B†|) ^ 2 + ‖B‖ ^ 2 + ω(B ^ 2))`. -/
theorem numericalRadius_le_cor2 {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : H →L[ℂ] H) :
    B.numericalRadius ≤
      (1 / 2 : ℝ) * √((B.modulus + Complex.I • (B†).modulus).numericalRadius ^ 2 +
        ‖B‖ ^ 2 + (B ^ 2).numericalRadius) := by
  have h1 := numericalRadius_le_numericalRadius_blockOp_offDiag_self B
  have h2 := numericalRadius_blockOp_offDiag_le B B
  rw [numericalRadius_adjoint_modulus_add_I_smul B, ← sq, ← sq, ← ContinuousLinearMap.mul_def,
    ← sq] at h2
  exact h1.trans h2

/-- Refinement of `ω(B) ≤ ‖B‖`: the bound in `numericalRadius_le_cor2` is at most `‖B‖`. -/
theorem cor2_bound_le_opNorm {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : H →L[ℂ] H) :
    (1 / 2 : ℝ) * √((B.modulus + Complex.I • (B†).modulus).numericalRadius ^ 2 +
      ‖B‖ ^ 2 + (B ^ 2).numericalRadius) ≤ ‖B‖ := by
  have hw := numericalRadius_add_I_smul_le_sqrt_norm_sq B.isSelfAdjoint_modulus
    (B†).isSelfAdjoint_modulus
  have hw_sq : (B.modulus + Complex.I • (B†).modulus).numericalRadius ^ 2 ≤
      ‖B.modulus ^ 2 + (B†).modulus ^ 2‖ := by
    have h := pow_le_pow_left₀ (B.modulus + Complex.I • (B†).modulus).numericalRadius_nonneg hw 2
    rwa [Real.sq_sqrt (norm_nonneg _)] at h
  have hn : ‖B.modulus ^ 2 + (B†).modulus ^ 2‖ ≤ 2 * ‖B‖ ^ 2 := by
    have hB2 : ‖B.modulus ^ 2‖ = ‖B‖ ^ 2 := by
      rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.modulus_comp_modulus,
        ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.star_eq_adjoint,
        CStarRing.norm_star_mul_self, sq]
    have hBs2 : ‖(B†).modulus ^ 2‖ = ‖B‖ ^ 2 := by
      rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.modulus_comp_modulus,
        ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.star_eq_adjoint,
        CStarRing.norm_star_mul_self, LinearIsometryEquiv.norm_map, sq]
    calc ‖B.modulus ^ 2 + (B†).modulus ^ 2‖
        ≤ ‖B.modulus ^ 2‖ + ‖(B†).modulus ^ 2‖ := norm_add_le _ _
      _ = 2 * ‖B‖ ^ 2 := by rw [hB2, hBs2]; ring
  have hBsq : (B ^ 2).numericalRadius ≤ ‖B‖ ^ 2 := by
    calc (B ^ 2).numericalRadius ≤ ‖B ^ 2‖ := (B ^ 2).numericalRadius_le_opNorm
      _ = ‖B ∘L B‖ := by rw [sq, ContinuousLinearMap.mul_def]
      _ ≤ ‖B‖ * ‖B‖ := ContinuousLinearMap.opNorm_comp_le B B
      _ = ‖B‖ ^ 2 := (sq ‖B‖).symm
  have hsqrt : √((B.modulus + Complex.I • (B†).modulus).numericalRadius ^ 2 +
      ‖B‖ ^ 2 + (B ^ 2).numericalRadius) ≤ 2 * ‖B‖ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    linarith
  linarith

/-- Second `2 × 2` block operator numerical radius bound:
`ω(blockOp A B C D) ≤ (1 / 2) * (ω(A) + ω(D)) +
  (1 / 2) * √((ω(A) - ω(D)) ^ 2 + ω(|B| + i|C†|) * ω(|B†| + i|C|) +
    (1 / 2) * ‖|B| ^ 2 + |C†| ^ 2‖ + ω(C ∘L B))`. -/
theorem numericalRadius_blockOp_le_cor3 {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₁) (C : H₁ →L[ℂ] H₂) (D : H₂ →L[ℂ] H₂) :
    (ContinuousLinearMap.blockOp A B C D).numericalRadius ≤
      (1 / 2 : ℝ) * (A.numericalRadius + D.numericalRadius) +
        (1 / 2 : ℝ) * √((A.numericalRadius - D.numericalRadius) ^ 2 +
          (B.modulus + Complex.I • (C†).modulus).numericalRadius *
          ((B†).modulus + Complex.I • C.modulus).numericalRadius +
          (1 / 2 : ℝ) * ‖B.modulus ^ 2 + (C†).modulus ^ 2‖ + (C ∘L B).numericalRadius) := by
  set T := block2x2 A B C D
  have h00 : betaEntry T 0 0 = A.numericalRadius := by
    rw [betaEntry_def]
    simp only [↓reduceIte]
    exact numericalRadius_liftCLM _ A
  have h11 : betaEntry T 1 1 = D.numericalRadius := by
    rw [betaEntry_def]
    simp only [↓reduceIte]
    exact numericalRadius_liftCLM _ D
  have h10 : betaEntry T 1 0 = 0 := by
    simp [betaEntry_def]
  set c : ℝ :=
    √((B.modulus + Complex.I • (C†).modulus).numericalRadius *
      ((B†).modulus + Complex.I • C.modulus).numericalRadius +
      (1 / 2 : ℝ) * ‖B.modulus ^ 2 + (C†).modulus ^ 2‖ + (C ∘L B).numericalRadius)
  have h01 : betaEntry T 0 1 = c := by
    have hlt : (0 : Fin 2) < 1 := by decide
    have hne : (0 : Fin 2) ≠ 1 := by decide
    simp only [betaEntry_def, hne, ↓reduceIte, hlt]
    dsimp only [T, block2x2, c]
    rw [modulus_liftCLM, adjoint_liftCLM, modulus_liftCLM, smul_liftCLM, add_liftCLM,
      numericalRadius_liftCLM, adjoint_liftCLM, modulus_liftCLM, modulus_liftCLM, smul_liftCLM,
      add_liftCLM, numericalRadius_liftCLM, sq_liftCLM, sq_liftCLM, add_liftCLM, norm_liftCLM,
      comp_liftCLM, numericalRadius_liftCLM]
  have hmat_eq : betaMatrix T =
      matFinTwo (A.numericalRadius : ℂ) (c : ℂ) 0 (D.numericalRadius : ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  have hle1 : (ContinuousLinearMap.blockOp A B C D).numericalRadius ≤
      (betaMatrix T).numericalRadius :=
    (numericalRadius_blockOp_eq_opMatrix A B C D).trans_le
      (numericalRadius_opMatrix_le_beta T)
  have hle2 : (betaMatrix T).numericalRadius ≤
      (1 / 2 : ℝ) * (A.numericalRadius + D.numericalRadius) +
        (1 / 2 : ℝ) * √((A.numericalRadius - D.numericalRadius) ^ 2 + c ^ 2) := by
    rw [hmat_eq]
    exact numericalRadius_matFinTwo_upperTri_le A.numericalRadius_nonneg
      (Real.sqrt_nonneg _) D.numericalRadius_nonneg
  have hc_sq : c ^ 2 =
      (B.modulus + Complex.I • (C†).modulus).numericalRadius *
        ((B†).modulus + Complex.I • C.modulus).numericalRadius +
        (1 / 2 : ℝ) * ‖B.modulus ^ 2 + (C†).modulus ^ 2‖ + (C ∘L B).numericalRadius := by
    dsimp only [c]
    have h1 := (B.modulus + Complex.I • (C†).modulus).numericalRadius_nonneg
    have h2 := ((B†).modulus + Complex.I • C.modulus).numericalRadius_nonneg
    have h3 := (C ∘L B).numericalRadius_nonneg
    exact Real.sq_sqrt (by positivity)
  rw [hc_sq] at hle2
  exact hle1.trans (by simpa only [add_assoc] using hle2)

/-- Second single-operator numerical radius bound:
`ω(T) ≤ (1 / 2) * √(ω(|T| + i|T†|) ^ 2 + (1 / 2) * ‖|T| ^ 2 + |T†| ^ 2‖ + ω(T ^ 2))`. -/
theorem numericalRadius_le_cor4 {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) :
    T.numericalRadius ≤
      (1 / 2 : ℝ) * √((T.modulus + Complex.I • (T†).modulus).numericalRadius ^ 2 +
        (1 / 2 : ℝ) * ‖T.modulus ^ 2 + (T†).modulus ^ 2‖ + (T ^ 2).numericalRadius) := by
  have h1 := numericalRadius_le_numericalRadius_blockOp_offDiag_self T
  have h2 := numericalRadius_blockOp_le_cor3 (0 : H →L[ℂ] H) T T (0 : H →L[ℂ] H)
  simp only [ContinuousLinearMap.numericalRadius_zero, add_zero, sub_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at h2
  rw [numericalRadius_adjoint_modulus_add_I_smul T, ← sq, ← ContinuousLinearMap.mul_def, ← sq] at h2
  exact h1.trans h2

/-- The second single-operator numerical radius bound (`numericalRadius_le_cor4`) is always at most
the first (`numericalRadius_le_cor2`). -/
theorem cor4_bound_le_cor2_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) :
    (1 / 2 : ℝ) * √((T.modulus + Complex.I • (T†).modulus).numericalRadius ^ 2 +
        (1 / 2 : ℝ) * ‖T.modulus ^ 2 + (T†).modulus ^ 2‖ + (T ^ 2).numericalRadius) ≤
      (1 / 2 : ℝ) * √((T.modulus + Complex.I • (T†).modulus).numericalRadius ^ 2 +
        ‖T‖ ^ 2 + (T ^ 2).numericalRadius) := by
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  have hT2 : ‖T.modulus ^ 2‖ = ‖T‖ ^ 2 := by
    rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.modulus_comp_modulus,
      ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.star_eq_adjoint,
      CStarRing.norm_star_mul_self, sq]
  have hTs2 : ‖(T†).modulus ^ 2‖ = ‖T‖ ^ 2 := by
    rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.modulus_comp_modulus,
      ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.star_eq_adjoint,
      CStarRing.norm_star_mul_self, LinearIsometryEquiv.norm_map, sq]
  have hhalf : (1 / 2 : ℝ) * ‖T.modulus ^ 2 + (T†).modulus ^ 2‖ ≤ ‖T‖ ^ 2 := by
    calc (1 / 2 : ℝ) * ‖T.modulus ^ 2 + (T†).modulus ^ 2‖
        ≤ (1 / 2 : ℝ) * (‖T.modulus ^ 2‖ + ‖(T†).modulus ^ 2‖) := by
          gcongr; exact norm_add_le _ _
      _ = ‖T‖ ^ 2 := by rw [hT2, hTs2]; ring
  linarith

end CorollariesAndRemarks

end

end Papers.arxiv_2601_01555
