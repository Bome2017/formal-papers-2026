module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
William Huang and Jose Israel Rodriguez, "Euclidean Distance Degrees in Macaulay2",
arXiv:2607.13277 (v1), https://arxiv.org/abs/2607.13277. Original paper copyright (c) 2026
William Huang and Jose Israel Rodriguez, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2607_13277.Conormal

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Symmetric `3 × 3` Gram Matrix Parameterization and Fiber Multiplicity

This module formalizes the `5`-parameter symmetric `3 × 3` rank-`≤ 2` Gram parameterization from
Huang and Rodriguez (2026), Subsection 3.4 (`arXiv:2607.13277v1`, lines 322–326):

- `gramMatrixParam`: `(x₀, x₁, x₂, x₃, x₄) ↦ (x₀² + x₃², x₁² + x₄², x₂² + 1, x₀ x₁ + x₃ x₄,
  x₀ x₂ + x₃, x₁ x₂ + x₄)`.
- `gramSyzygyMatrix`: the `6 × 1` kernel syzygy matrix built from the Cauchy–Binet minors
  `Δ₁ = x₁ - x₂ x₄`, `Δ₂ = x₂ x₃ - x₀`, `Δ₃ = x₀ x₄ - x₁ x₃`.
- Krull dimension `6` of the affine conormal variety in characteristic zero
  (`ringKrullDim_affineConormalVariety_gramMatrixParam`).
- Exact `4`-point fiber over `gramFiberTarget = ![53, 130, 26, 83, 17, 26]` with full Jacobian
  rank `5` and full syzygy rank `1` (`ncard_fiber_gramMatrixParam_gramFiberTarget`), explaining the
  factor `52 = 4 × 13` between the parameterized critical-ideal degree (`52`) and the generic ED
  degree (`13`).

## Main declarations

- `Papers.arxiv_2607_13277.gramMatrixParam`,
  `Papers.arxiv_2607_13277.gramSyzygyMatrix`,
  `Papers.arxiv_2607_13277.symm3x3GramDetPoly`,
  `Papers.arxiv_2607_13277.transpose_jacobianMatrix_gramMatrixParam_mul_gramSyzygyMatrix`,
  `Papers.arxiv_2607_13277.aeval_gramMatrixParam_symm3x3GramDetPoly`,
  `Papers.arxiv_2607_13277.isKernelSyzygyMatrix_gramMatrixParam`,
  `Papers.arxiv_2607_13277.rank_jacobiMatrixAt_gramMatrixParam_of_minors_ne_zero`,
  `Papers.arxiv_2607_13277.maxJacobianRank_gramMatrixParam`,
  `Papers.arxiv_2607_13277.ringKrullDim_affineConormalVariety_gramMatrixParam`,
  `Papers.arxiv_2607_13277.paramVariety_gramMatrixParam_subset_zeroLocus_symm3x3GramDetPoly`,
  `Papers.arxiv_2607_13277.gramFiberTarget`,
  `Papers.arxiv_2607_13277.fiber_gramMatrixParam_eq`,
  `Papers.arxiv_2607_13277.ncard_fiber_gramMatrixParam_gramFiberTarget`.

## Source correspondence

Source: `main.tex` (`arXiv:2607.13277v1`).

- Subsection 3.4 (lines 322–326): `gramMatrixParam`, `gramSyzygyMatrix`, `symm3x3GramDetPoly`,
  `ringKrullDim_affineConormalVariety_gramMatrixParam`, `gramFiberTarget`,
  `ncard_fiber_gramMatrixParam_gramFiberTarget`.

## Formalization Notes

- On the paper's own Subsection 3.4 Gram parameterization `gramMatrixParam`, the generic fiber
  cardinality is `4` (`ncard_fiber_gramMatrixParam_gramFiberTarget`), accounting for the factor `4`
  in `52 = 4 × 13` between the parameterized critical-ideal degree and the generic ED degree of
  symmetric `3 × 3` rank-`≤ 2` matrices.
-/

@[expose] public section

namespace Papers.arxiv_2607_13277

open AlgebraicGeometry MvPolynomial
open scoped Matrix

section GramParameterizationRing
variable {R : Type*} [CommRing R]

/-- Symmetric `3 × 3` rank-`≤ 2` Gram parameterization `(Fin 5 → R) → (Fin 6 → R)` given by
`![x₀² + x₃², x₁² + x₄², x₂² + 1, x₀ x₁ + x₃ x₄, x₀ x₂ + x₃, x₁ x₂ + x₄]`. -/
noncomputable def gramMatrixParam : Fin 6 → MvPolynomial (Fin 5) R :=
  ![X 0 ^ 2 + X 3 ^ 2, X 1 ^ 2 + X 4 ^ 2, X 2 ^ 2 + 1, X 0 * X 1 + X 3 * X 4,
    X 0 * X 2 + X 3, X 1 * X 2 + X 4]
theorem gramMatrixParam_def : gramMatrixParam (R := R) = ![X 0 ^ 2 + X 3 ^ 2, X 1 ^ 2 + X 4 ^ 2,
    X 2 ^ 2 + 1, X 0 * X 1 + X 3 * X 4, X 0 * X 2 + X 3, X 1 * X 2 + X 4] := rfl
/-- The `6 × 1` kernel syzygy matrix of `gramMatrixParam` built from the `2 × 2` Cauchy–Binet
minors `Δ₁ = x₁ - x₂ x₄`, `Δ₂ = x₂ x₃ - x₀`, `Δ₃ = x₀ x₄ - x₁ x₃`. -/
noncomputable def gramSyzygyMatrix : Matrix (Fin 6) (Fin 1) (MvPolynomial (Fin 5) R) :=
  let Δ₁ : MvPolynomial (Fin 5) R := X 1 - X 2 * X 4
  let Δ₂ : MvPolynomial (Fin 5) R := X 2 * X 3 - X 0
  let Δ₃ : MvPolynomial (Fin 5) R := X 0 * X 4 - X 1 * X 3
  Matrix.of ![![Δ₁ ^ 2], ![Δ₂ ^ 2], ![Δ₃ ^ 2], ![2 * Δ₁ * Δ₂], ![2 * Δ₁ * Δ₃], ![2 * Δ₂ * Δ₃]]
theorem gramSyzygyMatrix_def : gramSyzygyMatrix (R := R) =
    let Δ₁ : MvPolynomial (Fin 5) R := X 1 - X 2 * X 4
    let Δ₂ : MvPolynomial (Fin 5) R := X 2 * X 3 - X 0
    let Δ₃ : MvPolynomial (Fin 5) R := X 0 * X 4 - X 1 * X 3
    Matrix.of ![![Δ₁ ^ 2], ![Δ₂ ^ 2], ![Δ₃ ^ 2],
      ![2 * Δ₁ * Δ₂], ![2 * Δ₁ * Δ₃], ![2 * Δ₂ * Δ₃]] := rfl
/-- Cubic determinant polynomial of a generic symmetric `3 × 3` matrix with diagonal
`(X 0, X 1, X 2)` and off-diagonal `(X 3, X 4, X 5)`. -/
noncomputable def symm3x3GramDetPoly : MvPolynomial (Fin 6) R :=
  X 0 * X 1 * X 2 + 2 * X 3 * X 4 * X 5 - X 0 * X 5 ^ 2 - X 1 * X 4 ^ 2 - X 2 * X 3 ^ 2
theorem symm3x3GramDetPoly_def : symm3x3GramDetPoly (R := R) =
    X 0 * X 1 * X 2 + 2 * X 3 * X 4 * X 5 - X 0 * X 5 ^ 2 - X 1 * X 4 ^ 2 - X 2 * X 3 ^ 2 := rfl

/-- Over any commutative ring `R`, `(jacobianMatrix gramMatrixParam)ᵀ * gramSyzygyMatrix = 0`. -/
theorem transpose_jacobianMatrix_gramMatrixParam_mul_gramSyzygyMatrix :
    (jacobianMatrix (gramMatrixParam (R := R)))ᵀ * gramSyzygyMatrix (R := R) = 0 := by
  refine Matrix.ext fun j c ↦ ?_; obtain rfl : c = 0 := Fin.ext (by omega)
  rw [Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_six]
  rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
    rfl | rfl | rfl | rfl | rfl <;>
    · simp only [Matrix.transpose_apply, jacobianMatrix_apply, gramMatrixParam_def,
        gramSyzygyMatrix_def, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, map_add,
        pderiv_pow, Nat.cast_ofNat, Nat.reduceSub, pow_one, pderiv_mul, pderiv_one, pderiv_X,
        Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring

/-- `gramMatrixParam` satisfies `symm3x3GramDetPoly = 0` identically over any commutative ring `R`.
-/
theorem aeval_gramMatrixParam_symm3x3GramDetPoly :
    aeval (gramMatrixParam (R := R)) (symm3x3GramDetPoly (R := R)) = 0 := by
  simp only [symm3x3GramDetPoly_def, gramMatrixParam_def, map_add, map_sub, map_mul, map_pow,
    map_ofNat, aeval_X, Matrix.cons_val, Fin.isValue]; ring

end GramParameterizationRing

section GramParameterizationField

private lemma one_le_rank_gram {K m p : Type*} [Field K] [Fintype p] {A : Matrix m p K}
    {i : m} {j : p} (h : A i j ≠ 0) : 1 ≤ A.rank := by
  classical
  rw [Matrix.rank, Nat.one_le_iff_ne_zero, ← pos_iff_ne_zero, Module.finrank_pos_iff_exists_ne_zero]
  refine ⟨⟨A.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩, fun h0 ↦ h ?_⟩
  simpa using congrFun (congrArg Subtype.val h0) i

/-- Over any field `K`, `IsKernelSyzygyMatrix gramMatrixParam gramSyzygyMatrix` holds. -/
theorem isKernelSyzygyMatrix_gramMatrixParam {K : Type*} [Field K] :
    IsKernelSyzygyMatrix (gramMatrixParam (R := K)) (gramSyzygyMatrix (R := K)) :=
  ⟨transpose_jacobianMatrix_gramMatrixParam_mul_gramSyzygyMatrix, ![1, 0, 0, 0, 0],
    le_antisymm (((gramSyzygyMatrix (R := K)).map _).rank_le_card_width.trans_eq
      (Fintype.card_fin 1)) (one_le_rank_gram (i := 1) (j := 0)
        (by simp [gramSyzygyMatrix_def]))⟩

/-- Pointwise full-rank criterion for `gramMatrixParam`: when `(2 : K) ≠ 0`, `x 2 ≠ 0`,
`x 1 - x 2 * x 4 ≠ 0`, and `x 2 * x 3 - x 0 ≠ 0`, `(jacobiMatrixAt gramMatrixParam x).rank = 5`. -/
theorem rank_jacobiMatrixAt_gramMatrixParam_of_minors_ne_zero {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) {x : Fin 5 → K} (hx2 : x 2 ≠ 0)
    (hΔ₁ : x 1 - x 2 * x 4 ≠ 0) (hΔ₂ : x 2 * x 3 - x 0 ≠ 0) :
    (TauCeti.jacobiMatrixAt (gramMatrixParam (R := K)) x).rank = 5 := by
  suffices Function.Injective (TauCeti.jacobiMatrixAt (gramMatrixParam (R := K)) x).mulVec by
    exact ((Matrix.rank_eq_card_iff_mulVec_injective _).mpr this).trans (Fintype.card_fin 5)
  rw [← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]; intro v hv
  have row_eq (i : Fin 6) :
      (TauCeti.jacobiMatrixAt (gramMatrixParam (R := K)) x).mulVec v i = 0 := congrFun hv i
  have r0 := row_eq 0; have r1 := row_eq 1; have r2 := row_eq 2
  have r4 := row_eq 4; have r5 := row_eq 5
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, TauCeti.jacobiMatrixAt_apply,
    gramMatrixParam_def, Matrix.cons_val, map_add, pderiv_pow, Nat.cast_ofNat, Nat.reduceSub,
    pow_one, pderiv_mul, pderiv_one, pderiv_X, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, map_zero, map_one, map_mul, map_ofNat, eval_X, mul_zero, zero_mul, add_zero,
    zero_add] at r0 r1 r2 r4 r5
  have hv2 : v 2 = 0 := (mul_eq_zero.mp
    (by linear_combination r2 : (2 * x 2) * v 2 = 0)).resolve_left (mul_ne_zero h2 hx2)
  have hv3 : v 3 = -x 2 * v 0 := by linear_combination r4 - x 0 * hv2
  have hv4 : v 4 = -x 2 * v 1 := by linear_combination r5 - x 1 * hv2
  have hv0 : v 0 = 0 :=
    (mul_eq_zero.mp (by linear_combination r0 - 2 * x 3 * hv3 :
      2 * -(x 2 * x 3 - x 0) * v 0 = 0)).resolve_left (mul_ne_zero h2 (neg_ne_zero.mpr hΔ₂))
  have hv1 : v 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination r1 - 2 * x 4 * hv4 :
      2 * (x 1 - x 2 * x 4) * v 1 = 0)).resolve_left (mul_ne_zero h2 hΔ₁)
  ext j; fin_cases j <;> simp [hv0, hv1, hv2, hv3, hv4]

/-- Over any field `K` with `(2 : K) ≠ 0`, `maxJacobianRank gramMatrixParam = 5`. -/
theorem maxJacobianRank_gramMatrixParam {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    maxJacobianRank (gramMatrixParam (R := K)) = 5 := by
  have hrk5 := rank_jacobiMatrixAt_gramMatrixParam_of_minors_ne_zero h2
    (x := ![1, 1, 1, 0, 0]) one_ne_zero (by simp) (by simp)
  exact le_antisymm ((maxJacobianRank_le_card_right _).trans_eq (Fintype.card_fin 5))
    (hrk5.symm.le.trans (rank_jacobiMatrixAt_le_maxJacobianRank (gramMatrixParam (R := K)) _))

/-- Over a characteristic-zero field `K`, the affine conormal variety of `gramMatrixParam` has
Krull dimension `6`. -/
theorem ringKrullDim_affineConormalVariety_gramMatrixParam {K : Type*} [Field K] [CharZero K] :
    ringKrullDim (MvPolynomial (Fin 6 ⊕ Fin 6) K ⧸ vanishingIdeal K
        (affineConormalVariety (gramMatrixParam (R := K)) (gramSyzygyMatrix (R := K)))) = 6 := by
  have hrk5 := rank_jacobiMatrixAt_gramMatrixParam_of_minors_ne_zero (K := K) two_ne_zero
    (x := ![1, 1, 1, 0, 0]) one_ne_zero (by simp) (by simp)
  simpa using ringKrullDim_affineConormalVariety_eq (by omega : 5 < 6)
    ⟨![1, 1, 1, 0, 0], hrk5⟩ isKernelSyzygyMatrix_gramMatrixParam

/-- Over any field `K`, `paramVariety gramMatrixParam` lies inside
`zeroLocus K (span {symm3x3GramDetPoly})`. -/
theorem paramVariety_gramMatrixParam_subset_zeroLocus_symm3x3GramDetPoly {K : Type*} [Field K] :
    paramVariety (gramMatrixParam (R := K)) ⊆
      zeroLocus K (Ideal.span {symm3x3GramDetPoly (R := K)}) := by
  rw [paramVariety_def, zariskiClosure_le_zeroLocus_iff]; rintro _ ⟨x, rfl⟩ p hp
  refine Submodule.span_induction (fun q hq ↦ ?_) (map_zero _)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
    (fun _ _ _ h₁ ↦ by rw [smul_eq_mul, map_mul, h₁, mul_zero]) hp
  rw [Set.mem_singleton_iff.mp hq]
  have hcomp := AlgHom.congr_fun (comp_aeval (gramMatrixParam (R := K)) (aeval x))
    (symm3x3GramDetPoly (R := K))
  simpa only [AlgHom.comp_apply, paramEvalMap_def, aeval_eq_eval,
    aeval_gramMatrixParam_symm3x3GramDetPoly, map_zero] using hcomp.symm

/-- Concrete smooth point `![53, 130, 26, 83, 17, 26]` in the image of `gramMatrixParam`. -/
noncomputable def gramFiberTarget : Fin 6 → ℂ := ![53, 130, 26, 83, 17, 26]
theorem gramFiberTarget_def : gramFiberTarget = ![53, 130, 26, 83, 17, 26] := rfl

/-- Exact 4-element description of the `gramMatrixParam` fiber over `gramFiberTarget`. -/
theorem fiber_gramMatrixParam_eq :
    {x : Fin 5 → ℂ | paramEvalMap gramMatrixParam x = gramFiberTarget} =
      {![2, 3, 5, 7, 11], ![-2, -3, -5, 7, 11],
        ![59 / 13, 7, 5, -74 / 13, -9], ![-59 / 13, -7, -5, -74 / 13, -9]} := by
  have hpos (x : Fin 5 → ℂ) (hx : paramEvalMap gramMatrixParam x = gramFiberTarget)
      (hx2 : x 2 = 5) : x = ![2, 3, 5, 7, 11] ∨ x = ![59 / 13, 7, 5, -74 / 13, -9] := by
    have e0 := congrFun hx 0; have e3 := congrFun hx 3
    have e4 := congrFun hx 4; have e5 := congrFun hx 5
    simp only [paramEvalMap_apply, gramMatrixParam_def, gramFiberTarget_def, Matrix.cons_val,
      Fin.isValue, map_add, map_pow, map_mul, eval_X, hx2] at e0 e3 e4 e5
    have hx3 : x 3 = 17 - 5 * x 0 := by linear_combination e4
    have hx4 : x 4 = 26 - 5 * x 1 := by linear_combination e5
    rcases mul_eq_zero.mp
      (by rw [hx3] at e0; linear_combination e0 : 2 * (x 0 - 2) * (13 * x 0 - 59) = 0) with hl | hr
    · have hx0 : x 0 = 2 := by linear_combination hl / 2
      have hx3' : x 3 = 7 := by rw [hx3, hx0]; norm_num
      have hx1 : x 1 = 3 := by rw [hx0, hx3', hx4] at e3; linear_combination e3 / (-33)
      have hx4' : x 4 = 11 := by rw [hx4, hx1]; norm_num
      left; ext j; fin_cases j <;> simp [hx0, hx1, hx2, hx3', hx4']
    · have hx0 : x 0 = 59 / 13 := by linear_combination hr / 13
      have hx3' : x 3 = -74 / 13 := by rw [hx3, hx0]; norm_num
      have hx1 : x 1 = 7 := by rw [hx0, hx3', hx4] at e3; linear_combination e3 * (13 / 429)
      have hx4' : x 4 = -9 := by rw [hx4, hx1]; norm_num
      right; ext j; fin_cases j <;> simp [hx0, hx1, hx2, hx3', hx4']
  have hflip {x z : Fin 5 → ℂ} (hyz : ![-x 0, -x 1, -x 2, x 3, x 4] = z) :
      x = ![-z 0, -z 1, -z 2, z 3, z 4] := by
    ext j; have hj := congrFun hyz j
    rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
      rfl | rfl | rfl | rfl | rfl
    · simp at hj ⊢; linear_combination -hj
    · simp at hj ⊢; linear_combination -hj
    · simp at hj ⊢; linear_combination -hj
    · simpa using hj
    · simpa using hj
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · intro hx; have e2 := congrFun hx 2
    simp only [paramEvalMap_apply, gramMatrixParam_def, gramFiberTarget_def, Matrix.cons_val,
      Fin.isValue, map_add, map_pow, map_one, eval_X] at e2
    rcases mul_eq_zero.mp (by linear_combination e2 : (x 2 - 5) * (x 2 + 5) = 0) with hm | hp
    · rcases hpos x hx (sub_eq_zero.mp hm) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
    · have hx2 : x 2 = -5 := by linear_combination hp
      let y : Fin 5 → ℂ := ![-x 0, -x 1, -x 2, x 3, x 4]
      have hy : paramEvalMap gramMatrixParam y = gramFiberTarget := by
        rw [← hx]; ext i; fin_cases i <;> simp [y, gramMatrixParam_def]
      rcases hpos y hy (by simp [y, hx2]) with hy_eq | hy_eq
      · exact Or.inr (Or.inl (by simpa using hflip hy_eq))
      · refine Or.inr (Or.inr (Or.inr ((hflip hy_eq).trans ?_)))
        ext j; fin_cases j <;> norm_num
  · rintro (rfl | rfl | rfl | rfl) <;>
      · ext i; fin_cases i <;> simp [gramMatrixParam_def, gramFiberTarget_def] <;> norm_num

/-- **4-to-1 Fiber Multiplicity of the Gram Parameterization**: the fiber of `gramMatrixParam` over
`gramFiberTarget = ![53, 130, 26, 83, 17, 26]` is finite of cardinality `4`, and every point in
this fiber has full Jacobian rank `5` and full syzygy rank `1`. -/
theorem ncard_fiber_gramMatrixParam_gramFiberTarget :
    {x : Fin 5 → ℂ | paramEvalMap gramMatrixParam x = gramFiberTarget}.Finite ∧
      {x : Fin 5 → ℂ | paramEvalMap gramMatrixParam x = gramFiberTarget}.ncard = 4 ∧
      ∀ x : Fin 5 → ℂ, paramEvalMap gramMatrixParam x = gramFiberTarget →
        (TauCeti.jacobiMatrixAt gramMatrixParam x).rank = 5 ∧
          (gramSyzygyMatrix.map (eval x)).rank = 1 := by
  let p₁ : Fin 5 → ℂ := ![2, 3, 5, 7, 11]; let p₂ : Fin 5 → ℂ := ![-2, -3, -5, 7, 11]
  let p₃ : Fin 5 → ℂ := ![59 / 13, 7, 5, -74 / 13, -9]
  let p₄ : Fin 5 → ℂ := ![-59 / 13, -7, -5, -74 / 13, -9]
  have hne {a b : Fin 5 → ℂ} (i : Fin 5) (h : a i ≠ b i) : a ≠ b := fun e ↦ h (congrFun e i)
  have h12 := hne (a := p₁) (b := p₂) 2 (by simp [p₁, p₂]; norm_num)
  have h13 := hne (a := p₁) (b := p₃) 3 (by simp [p₁, p₃]; norm_num)
  have h14 := hne (a := p₁) (b := p₄) 2 (by simp [p₁, p₄]; norm_num)
  have h23 := hne (a := p₂) (b := p₃) 2 (by simp [p₂, p₃]; norm_num)
  have h24 := hne (a := p₂) (b := p₄) 3 (by simp [p₂, p₄]; norm_num)
  have h34 := hne (a := p₃) (b := p₄) 2 (by simp [p₃, p₄]; norm_num)
  have hcard : ({p₁, p₂, p₃, p₄} : Set (Fin 5 → ℂ)).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by simp [h12, h13, h14]),
      Set.ncard_insert_of_notMem (by simp [h23, h24]),
      Set.ncard_insert_of_notMem (by simp [h34]), Set.ncard_singleton]
  have hsyz_rk (x : Fin 5 → ℂ) (hΔ₃ : x 0 * x 4 - x 1 * x 3 ≠ 0) :
      (gramSyzygyMatrix.map (eval x)).rank = 1 :=
    le_antisymm ((gramSyzygyMatrix.map _).rank_le_card_width.trans_eq (Fintype.card_fin 1))
      (one_le_rank_gram (i := 2) (j := 0)
        (by simpa [gramSyzygyMatrix_def] using pow_ne_zero 2 hΔ₃))
  refine ⟨fiber_gramMatrixParam_eq ▸ by simp, fiber_gramMatrixParam_eq ▸ hcard, fun x hx ↦ ?_⟩
  change x ∈ {x : Fin 5 → ℂ | paramEvalMap gramMatrixParam x = gramFiberTarget} at hx
  rw [fiber_gramMatrixParam_eq] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    exact ⟨rank_jacobiMatrixAt_gramMatrixParam_of_minors_ne_zero two_ne_zero
      (by simp only [Matrix.cons_val, Fin.isValue]; norm_num)
      (by simp only [Matrix.cons_val, Fin.isValue]; norm_num)
      (by simp only [Matrix.cons_val, Fin.isValue]; norm_num),
      hsyz_rk _ (by simp only [Matrix.cons_val, Fin.isValue]; norm_num)⟩

end GramParameterizationField

end Papers.arxiv_2607_13277
