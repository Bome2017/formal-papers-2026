module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjian Xie, Yingxi Miao, Haocheng Yang,
   "An Efficient Energy Stable Structure Preserving Method for The Landau-Lifshitz Equation",
   arXiv:2602.10689 (v1), https://arxiv.org/abs/2602.10689. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# General Skew-Symmetric Cayley Transform

Formalization in Lean 4 (under standard Lean axioms) of the general $n \times n$ real
skew-symmetric Cayley transform, its orthogonality and special-orthogonality properties, unique
solvability of the associated Crank–Nicolson linear system, Euclidean inner-product and norm
preservation, and the step-size-independent induced $2$-norm identity $\|A\|_2 = 1$ from Section 3
of Changjian Xie, Yingxi Miao, and Haocheng Yang, *"An Efficient Energy Stable Structure Preserving
Method for The Landau-Lifshitz Equation"* (`arXiv:2602.10689v1`,
https://arxiv.org/abs/2602.10689).

## Main declarations

- **Skew-symmetric quadratic forms**: `dotProduct_mulVec_eq_zero_of_skew`,
  `dotProduct_self_eq_of_sub_eq_neg_smul_mulVec_add`.
- **Invertibility and definition**: `isUnit_one_add_smul_skew`,
  `isUnit_det_one_add_smul_skew`, `isUnit_one_sub_smul_skew`, `isUnit_det_one_sub_smul_skew`,
  `skewCayleyMatrix`, `skewCayleyMatrix_def`, `skewCayleyMatrix_zero_left`,
  `skewCayleyMatrix_zero_right`, `skewCayleyMatrix_smul`.
- **Factorizations and orthogonality**: `one_add_smul_mul_one_sub_smul_comm`,
  `inv_one_sub_smul_mul_inv_one_add_smul_skew`, `one_add_smul_mul_skewCayleyMatrix`,
  `skewCayleyMatrix_eq_one_sub_smul_mul_inv`, `skewCayleyMatrix_mul_one_add_smul`,
  `transpose_skewCayleyMatrix`, `transpose_mul_skewCayleyMatrix`,
  `skewCayleyMatrix_mul_transpose`, `skewCayleyMatrix_mem_orthogonalGroup`, `det_skewCayleyMatrix`,
  `skewCayleyMatrix_mem_specialOrthogonalGroup`, `inv_skewCayleyMatrix`,
  `skewCayleyMatrix_neg_left`.
- **Linear system equivalence and Euclidean $2$-norm isometry**:
  `one_add_smul_mulVec_eq_one_sub_smul_iff`, `sub_eq_neg_smul_mulVec_add_iff_matrix_eq`,
  `sub_eq_neg_smul_mulVec_add_iff_eq_skewCayleyMatrix`,
  `existsUnique_sub_eq_neg_smul_mulVec_add`, `dotProduct_skewCayleyMatrix_mulVec`,
  `dotProduct_skewCayleyMatrix_mulVec_self`, `norm_toEuclideanLin_skewCayleyMatrix`,
  `inner_toEuclideanLin_skewCayleyMatrix`, `isometry_toEuclideanLin_skewCayleyMatrix`,
  `opNorm_skewCayleyMatrix_le_one`, `opNorm_skewCayleyMatrix_eq_one`
  (all in `Papers.«arxiv-2602.10689»`).

## Source correspondence

- `draft1_simulation_v1.tex` (`arXiv:2602.10689v1`), Section 3
  ("Proposed method"), lines 288–334:
  - Implicit Crank–Nicolson system `(I + β C) m^{n+1} = (I - β C) m^n` and Cayley form
    `A = (I + β C)⁻¹ (I - β C)` (`\label{eq:A_def}`, lines 288–308):
    `skewCayleyMatrix`, `sub_eq_neg_smul_mulVec_add_iff_eq_skewCayleyMatrix`,
    `existsUnique_sub_eq_neg_smul_mulVec_add`.
  - Transpose identity `Aᵀ = (I + β C)(I - β C)⁻¹`, orthogonality `Aᵀ A = I`, and Euclidean
    norm/isometry identities (lines 309–329):
    `transpose_skewCayleyMatrix`, `transpose_mul_skewCayleyMatrix`,
    `skewCayleyMatrix_mem_orthogonalGroup`, `dotProduct_skewCayleyMatrix_mulVec_self`,
    `norm_toEuclideanLin_skewCayleyMatrix`.
  - Induced $2$-norm identity `‖A‖₂ = 1` independent of step parameter `β` (lines 329–334):
    `opNorm_skewCayleyMatrix_le_one`, `opNorm_skewCayleyMatrix_eq_one`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2602_10689

/-! ### 1. Skew-Symmetric Quadratic Forms -/

section SkewQuadraticForm

variable {n : Type*} [Fintype n]

/-- Every real skew-symmetric matrix `C` (`Cᵀ = -C`) has vanishing quadratic form
`v ⬝ᵥ (C *ᵥ v) = 0` for all `v : n → ℝ`. -/
theorem dotProduct_mulVec_eq_zero_of_skew {C : Matrix n n ℝ} (hC : Cᵀ = -C) (v : n → ℝ) :
    v ⬝ᵥ (C *ᵥ v) = 0 := by
  have h : v ⬝ᵥ (C *ᵥ v) = -(v ⬝ᵥ (C *ᵥ v)) :=
    calc
      v ⬝ᵥ (C *ᵥ v) = (v ᵥ* C) ⬝ᵥ v := Matrix.dotProduct_mulVec v C v
      _ = (Cᵀ *ᵥ v) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
      _ = ((-C) *ᵥ v) ⬝ᵥ v := by rw [hC]
      _ = -(v ⬝ᵥ (C *ᵥ v)) := by rw [Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

/-- Direct inner-product quadratic norm preservation: for any real skew-symmetric matrix `C`,
any `β : ℝ`, and any vectors satisfying `mNext - mPrev = -β • (C *ᵥ (mNext + mPrev))`, one has
`mNext ⬝ᵥ mNext = mPrev ⬝ᵥ mPrev`. -/
theorem dotProduct_self_eq_of_sub_eq_neg_smul_mulVec_add {β : ℝ} {C : Matrix n n ℝ}
    (hC : Cᵀ = -C) {mPrev mNext : n → ℝ}
    (h : mNext - mPrev = -β • (C *ᵥ (mNext + mPrev))) :
    mNext ⬝ᵥ mNext = mPrev ⬝ᵥ mPrev := by
  have hpair : (mNext + mPrev) ⬝ᵥ (mNext - mPrev) = 0 := by
    rw [h, dotProduct_smul, dotProduct_mulVec_eq_zero_of_skew hC, smul_zero]
  have hexp : (mNext + mPrev) ⬝ᵥ (mNext - mPrev) = mNext ⬝ᵥ mNext - mPrev ⬝ᵥ mPrev := by
    rw [add_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm mPrev mNext]; ring
  linarith

end SkewQuadraticForm

/-! ### 2. General Skew-Symmetric Cayley Transform on `Matrix n n ℝ` -/

section SkewCayley

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For every real skew-symmetric matrix `C` (`Cᵀ = -C`) and every scalar `β : ℝ`, the shifted
matrix `1 + β • C` is a unit in `Matrix n n ℝ`. -/
theorem isUnit_one_add_smul_skew (β : ℝ) {C : Matrix n n ℝ} (hC : Cᵀ = -C) :
    IsUnit (1 + β • C) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u w huw
  have hv : (1 + β • C) *ᵥ (u - w) = 0 := by rw [Matrix.mulVec_sub, huw, sub_self]
  have hdot : (u - w) ⬝ᵥ ((1 + β • C) *ᵥ (u - w)) = 0 := by rw [hv, dotProduct_zero]
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, dotProduct_mulVec_eq_zero_of_skew hC (u - w), mul_zero, add_zero] at hdot
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hdot)

/-- For every real skew-symmetric matrix `C` (`Cᵀ = -C`) and every scalar `β : ℝ`, the determinant
of `1 + β • C` is a unit in `ℝ` (hence nonzero). -/
theorem isUnit_det_one_add_smul_skew (β : ℝ) {C : Matrix n n ℝ} (hC : Cᵀ = -C) :
    IsUnit (1 + β • C).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_smul_skew β hC)

/-- For every real skew-symmetric matrix `C` (`Cᵀ = -C`) and every scalar `β : ℝ`, the shifted
matrix `1 - β • C` is a unit in `Matrix n n ℝ`. -/
theorem isUnit_one_sub_smul_skew (β : ℝ) {C : Matrix n n ℝ} (hC : Cᵀ = -C) :
    IsUnit (1 - β • C) := by
  have hsub : (1 : Matrix n n ℝ) - β • C = 1 + (-β) • C := by rw [neg_smul, sub_eq_add_neg]
  rw [hsub]
  exact isUnit_one_add_smul_skew (-β) hC

/-- For every real skew-symmetric matrix `C` (`Cᵀ = -C`) and every scalar `β : ℝ`, the determinant
of `1 - β • C` is a unit in `ℝ` (hence nonzero). -/
theorem isUnit_det_one_sub_smul_skew (β : ℝ) {C : Matrix n n ℝ} (hC : Cᵀ = -C) :
    IsUnit (1 - β • C).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_skew β hC)

/-- The Cayley transform `(1 + β • C)⁻¹ * (1 - β • C)` associated with step parameter `β : ℝ` and
matrix `C : Matrix n n ℝ`. -/
noncomputable def skewCayleyMatrix (β : ℝ) (C : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 + β • C)⁻¹ * (1 - β • C)

theorem skewCayleyMatrix_def (β : ℝ) (C : Matrix n n ℝ) :
    skewCayleyMatrix β C = (1 + β • C)⁻¹ * (1 - β • C) :=
  rfl

@[simp, grind =]
theorem skewCayleyMatrix_zero_left (C : Matrix n n ℝ) :
    skewCayleyMatrix 0 C = 1 := by
  simp [skewCayleyMatrix_def]

@[simp, grind =]
theorem skewCayleyMatrix_zero_right (β : ℝ) :
    skewCayleyMatrix β (0 : Matrix n n ℝ) = 1 := by
  simp [skewCayleyMatrix_def]

/-- Scaling invariance of the Cayley transform: `skewCayleyMatrix β (c • C)` coincides with
`skewCayleyMatrix (β * c) C`. -/
theorem skewCayleyMatrix_smul (β c : ℝ) (C : Matrix n n ℝ) :
    skewCayleyMatrix β (c • C) = skewCayleyMatrix (β * c) C := by
  simp only [skewCayleyMatrix_def, smul_smul]

/-- The linear factors `1 + β • C` and `1 - β • C` commute for any square matrix `C`. -/
theorem one_add_smul_mul_one_sub_smul_comm (β : ℝ) (C : Matrix n n ℝ) :
    (1 + β • C) * (1 - β • C) = (1 - β • C) * (1 + β • C) := by
  simp only [mul_sub, sub_mul, add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul]
  abel

/-- For a skew-symmetric matrix `C`, the inverses `(1 - β • C)⁻¹` and `(1 + β • C)⁻¹` commute. -/
theorem inv_one_sub_smul_mul_inv_one_add_smul_skew (β : ℝ) {C : Matrix n n ℝ} (hC : Cᵀ = -C) :
    (1 - β • C)⁻¹ * (1 + β • C)⁻¹ = (1 + β • C)⁻¹ * (1 - β • C)⁻¹ := by
  have hP := isUnit_det_one_add_smul_skew β hC
  have hQ := isUnit_det_one_sub_smul_skew β hC
  have hcancel :
      (1 + β • C) * ((1 - β • C) * ((1 - β • C)⁻¹ * (1 + β • C)⁻¹)) =
        (1 + β • C) * ((1 - β • C) * ((1 + β • C)⁻¹ * (1 - β • C)⁻¹)) := by
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hQ, Matrix.mul_nonsing_inv _ hP,
      ← Matrix.mul_assoc (1 + β • C) (1 - β • C), one_add_smul_mul_one_sub_smul_comm,
      Matrix.mul_assoc (1 - β • C) (1 + β • C),
      Matrix.mul_nonsing_inv_cancel_left _ _ hP, Matrix.mul_nonsing_inv _ hQ]
  have h1 :
      (1 - β • C) * ((1 - β • C)⁻¹ * (1 + β • C)⁻¹) =
        (1 - β • C) * ((1 + β • C)⁻¹ * (1 - β • C)⁻¹) := by
    simpa [Matrix.nonsing_inv_mul_cancel_left _ _ hP] using congr((1 + β • C)⁻¹ * $hcancel)
  simpa [Matrix.nonsing_inv_mul_cancel_left _ _ hQ] using congr((1 - β • C)⁻¹ * $h1)

/-- Left cancellation of `1 + β • C` against `skewCayleyMatrix β C`. -/
theorem one_add_smul_mul_skewCayleyMatrix (β : ℝ) {C : Matrix n n ℝ} (hC : Cᵀ = -C) :
    (1 + β • C) * skewCayleyMatrix β C = 1 - β • C := by
  rw [skewCayleyMatrix_def,
    Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_det_one_add_smul_skew β hC)]

/-- Equivalent right-inverse factorization `skewCayleyMatrix β C = (1 - β • C) * (1 + β • C)⁻¹`
for a real skew-symmetric matrix `C`. -/
theorem skewCayleyMatrix_eq_one_sub_smul_mul_inv (β : ℝ) {C : Matrix n n ℝ} (hC : Cᵀ = -C) :
    skewCayleyMatrix β C = (1 - β • C) * (1 + β • C)⁻¹ := by
  have hP := isUnit_det_one_add_smul_skew β hC
  have hmul : (1 + β • C) * ((1 - β • C) * (1 + β • C)⁻¹) = 1 - β • C := by
    rw [← Matrix.mul_assoc, one_add_smul_mul_one_sub_smul_comm, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hP, Matrix.mul_one]
  rw [skewCayleyMatrix_def]
  conv_lhs => rw [← hmul]
  exact Matrix.nonsing_inv_mul_cancel_left _ _ hP

/-- Right cancellation of `1 + β • C` against `skewCayleyMatrix β C`. -/
theorem skewCayleyMatrix_mul_one_add_smul (β : ℝ) {C : Matrix n n ℝ} (hC : Cᵀ = -C) :
    skewCayleyMatrix β C * (1 + β • C) = 1 - β • C := by
  rw [skewCayleyMatrix_eq_one_sub_smul_mul_inv β hC,
    Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_det_one_add_smul_skew β hC)]

/-- Transpose formula for the Cayley transform of a skew-symmetric matrix `C`:
`(skewCayleyMatrix β C)ᵀ = (1 + β • C) * (1 - β • C)⁻¹`. -/
theorem transpose_skewCayleyMatrix (β : ℝ) {C : Matrix n n ℝ} (hC : Cᵀ = -C) :
    (skewCayleyMatrix β C)ᵀ = (1 + β • C) * (1 - β • C)⁻¹ := by
  rw [skewCayleyMatrix_def, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
  have hsub : ((1 : Matrix n n ℝ) - β • C)ᵀ = 1 + β • C := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, hC, smul_neg,
      sub_neg_eq_add]
  have hadd : ((1 : Matrix n n ℝ) + β • C)ᵀ = 1 - β • C := by
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, hC, smul_neg,
      ← sub_eq_add_neg]
  rw [hsub, hadd]

/-- Left orthogonality identity `(skewCayleyMatrix β C)ᵀ * skewCayleyMatrix β C = 1` for any real
skew-symmetric matrix `C` and any scalar `β : ℝ`. -/
theorem transpose_mul_skewCayleyMatrix (β : ℝ) {C : Matrix n n ℝ} (hC : Cᵀ = -C) :
    (skewCayleyMatrix β C)ᵀ * skewCayleyMatrix β C = 1 := by
  have hP := isUnit_det_one_add_smul_skew β hC
  have hQ := isUnit_det_one_sub_smul_skew β hC
  calc
    (skewCayleyMatrix β C)ᵀ * skewCayleyMatrix β C
      = (1 + β • C) * (1 - β • C)⁻¹ * ((1 + β • C)⁻¹ * (1 - β • C)) := by
          rw [transpose_skewCayleyMatrix β hC, skewCayleyMatrix_def]
    _ = (1 + β • C) * ((1 - β • C)⁻¹ * (1 + β • C)⁻¹) * (1 - β • C) := by
          simp only [Matrix.mul_assoc]
    _ = (1 + β • C) * ((1 + β • C)⁻¹ * (1 - β • C)⁻¹) * (1 - β • C) := by
          rw [inv_one_sub_smul_mul_inv_one_add_smul_skew β hC]
    _ = 1 := by
          rw [Matrix.mul_nonsing_inv_cancel_left _ _ hP, Matrix.nonsing_inv_mul _ hQ]

/-- The Cayley transform `skewCayleyMatrix β C` of any real skew-symmetric matrix `C` belongs to
the orthogonal group `Matrix.orthogonalGroup n ℝ` for every `β : ℝ`. -/
theorem skewCayleyMatrix_mem_orthogonalGroup (β : ℝ) {C : Matrix n n ℝ} (hC : Cᵀ = -C) :
    skewCayleyMatrix β C ∈ Matrix.orthogonalGroup n ℝ :=
  (Matrix.mem_orthogonalGroup_iff' n ℝ).mpr (transpose_mul_skewCayleyMatrix β hC)

/-- Right orthogonality identity `skewCayleyMatrix β C * (skewCayleyMatrix β C)ᵀ = 1` for any real
skew-symmetric matrix `C` and any scalar `β : ℝ`. -/
theorem skewCayleyMatrix_mul_transpose (β : ℝ) {C : Matrix n n ℝ} (hC : Cᵀ = -C) :
    skewCayleyMatrix β C * (skewCayleyMatrix β C)ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff n ℝ).mp (skewCayleyMatrix_mem_orthogonalGroup β hC)

/-- Every real skew-symmetric Cayley transform `skewCayleyMatrix β C` has determinant `1`. -/
theorem det_skewCayleyMatrix (β : ℝ) {C : Matrix n n ℝ} (hC : Cᵀ = -C) :
    (skewCayleyMatrix β C).det = 1 := by
  have hP := isUnit_det_one_add_smul_skew β hC
  have hdet_eq : (1 - β • C).det = (1 + β • C).det := by
    have hT : ((1 : Matrix n n ℝ) + β • C)ᵀ = 1 - β • C := by
      rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, hC, smul_neg,
        ← sub_eq_add_neg]
    rw [← hT, Matrix.det_transpose]
  have hmul : (1 + β • C).det * ((1 + β • C)⁻¹).det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv _ hP, Matrix.det_one]
  rw [skewCayleyMatrix_def, Matrix.det_mul, hdet_eq, mul_comm, hmul]

/-- The Cayley transform `skewCayleyMatrix β C` of any real skew-symmetric matrix `C` belongs to
the special orthogonal group `Matrix.specialOrthogonalGroup n ℝ`. -/
theorem skewCayleyMatrix_mem_specialOrthogonalGroup (β : ℝ) {C : Matrix n n ℝ} (hC : Cᵀ = -C) :
    skewCayleyMatrix β C ∈ Matrix.specialOrthogonalGroup n ℝ :=
  ⟨skewCayleyMatrix_mem_orthogonalGroup β hC, det_skewCayleyMatrix β hC⟩

/-- The inverse of `skewCayleyMatrix β C` equals its transpose `(skewCayleyMatrix β C)ᵀ`. -/
theorem inv_skewCayleyMatrix (β : ℝ) {C : Matrix n n ℝ} (hC : Cᵀ = -C) :
    (skewCayleyMatrix β C)⁻¹ = (skewCayleyMatrix β C)ᵀ :=
  Matrix.inv_eq_right_inv (skewCayleyMatrix_mul_transpose β hC)

/-- Negating `β` transposes `skewCayleyMatrix β C` (equivalently, reverses the rotation). -/
theorem skewCayleyMatrix_neg_left (β : ℝ) {C : Matrix n n ℝ} (hC : Cᵀ = -C) :
    skewCayleyMatrix (-β) C = (skewCayleyMatrix β C)ᵀ := by
  have hprod : skewCayleyMatrix (-β) C * skewCayleyMatrix β C = 1 := by
    have h1 : (1 : Matrix n n ℝ) + (-β) • C = 1 - β • C := by rw [neg_smul, sub_eq_add_neg]
    have h2 : (1 : Matrix n n ℝ) - (-β) • C = 1 + β • C := by rw [neg_smul, sub_neg_eq_add]
    rw [skewCayleyMatrix_def, skewCayleyMatrix_def, h1, h2, Matrix.mul_assoc,
      ← Matrix.mul_assoc (1 + β • C),
      Matrix.mul_nonsing_inv _ (isUnit_det_one_add_smul_skew β hC), Matrix.one_mul,
      Matrix.nonsing_inv_mul _ (isUnit_det_one_sub_smul_skew β hC)]
  rw [← Matrix.mul_one (skewCayleyMatrix (-β) C), ← skewCayleyMatrix_mul_transpose β hC,
    ← Matrix.mul_assoc, hprod, Matrix.one_mul]

/-- Unconditional equivalence between `(1 + β • C) *ᵥ mNext = (1 - β • C) *ᵥ mPrev` and the
explicit Cayley update `mNext = skewCayleyMatrix β C *ᵥ mPrev` for skew-symmetric `C`. -/
theorem one_add_smul_mulVec_eq_one_sub_smul_iff (β : ℝ) {C : Matrix n n ℝ} (hC : Cᵀ = -C)
    (mPrev mNext : n → ℝ) :
    (1 + β • C) *ᵥ mNext = (1 - β • C) *ᵥ mPrev ↔
      mNext = skewCayleyMatrix β C *ᵥ mPrev := by
  have hP := isUnit_det_one_add_smul_skew β hC
  constructor
  · intro h
    calc
      mNext = ((1 + β • C)⁻¹ * (1 + β • C)) *ᵥ mNext := by
          rw [Matrix.nonsing_inv_mul _ hP, Matrix.one_mulVec]
      _ = skewCayleyMatrix β C *ᵥ mPrev := by
          rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_mulVec, skewCayleyMatrix_def]
  · intro h; rw [h, Matrix.mulVec_mulVec, one_add_smul_mul_skewCayleyMatrix β hC]

/-- Equivalence between the implicit linear Crank–Nicolson step
`mNext - mPrev = -β • (C *ᵥ (mNext + mPrev))` and the linear matrix system
`(1 + β • C) *ᵥ mNext = (1 - β • C) *ᵥ mPrev`. -/
theorem sub_eq_neg_smul_mulVec_add_iff_matrix_eq (β : ℝ) (C : Matrix n n ℝ)
    (mPrev mNext : n → ℝ) :
    mNext - mPrev = -β • (C *ᵥ (mNext + mPrev)) ↔
      (1 + β • C) *ᵥ mNext = (1 - β • C) *ᵥ mPrev := by
  simp_rw [Matrix.mulVec_add, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec]
  constructor <;> intro h <;> ext i <;> have hi := congrFun h i <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢ <;>
    linarith

/-- Equivalence between the implicit skew-symmetric Crank–Nicolson step
`mNext - mPrev = -β • (C *ᵥ (mNext + mPrev))` and the explicit Cayley update
`mNext = skewCayleyMatrix β C *ᵥ mPrev`. -/
theorem sub_eq_neg_smul_mulVec_add_iff_eq_skewCayleyMatrix (β : ℝ) {C : Matrix n n ℝ}
    (hC : Cᵀ = -C) (mPrev mNext : n → ℝ) :
    mNext - mPrev = -β • (C *ᵥ (mNext + mPrev)) ↔
      mNext = skewCayleyMatrix β C *ᵥ mPrev :=
  (sub_eq_neg_smul_mulVec_add_iff_matrix_eq β C mPrev mNext).trans
    (one_add_smul_mulVec_eq_one_sub_smul_iff β hC mPrev mNext)

/-- Multiplication by `skewCayleyMatrix β C` preserves the standard dot product on `n → ℝ`. -/
theorem dotProduct_skewCayleyMatrix_mulVec (β : ℝ) {C : Matrix n n ℝ} (hC : Cᵀ = -C)
    (u v : n → ℝ) :
    (skewCayleyMatrix β C *ᵥ u) ⬝ᵥ (skewCayleyMatrix β C *ᵥ v) = u ⬝ᵥ v := by
  rw [← Matrix.vecMul_transpose (skewCayleyMatrix β C) u, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, transpose_mul_skewCayleyMatrix β hC, Matrix.vecMul_one]

/-- Multiplication by `skewCayleyMatrix β C` preserves quadratic self-dot-products `v ⬝ᵥ v`. -/
theorem dotProduct_skewCayleyMatrix_mulVec_self (β : ℝ) {C : Matrix n n ℝ} (hC : Cᵀ = -C)
    (v : n → ℝ) :
    (skewCayleyMatrix β C *ᵥ v) ⬝ᵥ (skewCayleyMatrix β C *ᵥ v) = v ⬝ᵥ v :=
  dotProduct_skewCayleyMatrix_mulVec β hC v v

/-- The Euclidean linear operator `Matrix.toEuclideanLin (skewCayleyMatrix β C)` preserves the
Euclidean $L^2$ norm on `EuclideanSpace ℝ n` for every `β : ℝ`. -/
theorem norm_toEuclideanLin_skewCayleyMatrix (β : ℝ) {C : Matrix n n ℝ} (hC : Cᵀ = -C)
    (x : EuclideanSpace ℝ n) :
    ‖Matrix.toEuclideanLin (skewCayleyMatrix β C) x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  have hsq (w : n → ℝ) : (∑ i, w i ^ 2) = w ⬝ᵥ w := by simp only [sq, dotProduct]
  change (∑ i, (skewCayleyMatrix β C *ᵥ x.ofLp) i ^ 2) = ∑ i, x.ofLp i ^ 2
  rw [hsq, hsq]
  exact dotProduct_skewCayleyMatrix_mulVec_self β hC x.ofLp

/-- The Euclidean linear operator `Matrix.toEuclideanLin (skewCayleyMatrix β C)` preserves the
real inner product on `EuclideanSpace ℝ n`. -/
theorem inner_toEuclideanLin_skewCayleyMatrix (β : ℝ) {C : Matrix n n ℝ} (hC : Cᵀ = -C)
    (x y : EuclideanSpace ℝ n) :
    inner ℝ (Matrix.toEuclideanLin (skewCayleyMatrix β C) x)
      (Matrix.toEuclideanLin (skewCayleyMatrix β C) y) = inner ℝ x y := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (skewCayleyMatrix β C *ᵥ y.ofLp) ⬝ᵥ (skewCayleyMatrix β C *ᵥ x.ofLp) =
    y.ofLp ⬝ᵥ x.ofLp
  exact dotProduct_skewCayleyMatrix_mulVec β hC y.ofLp x.ofLp

/-- `Matrix.toEuclideanLin (skewCayleyMatrix β C)` is a metric isometry on `EuclideanSpace ℝ n`. -/
theorem isometry_toEuclideanLin_skewCayleyMatrix (β : ℝ) {C : Matrix n n ℝ} (hC : Cᵀ = -C) :
    Isometry (Matrix.toEuclideanLin (skewCayleyMatrix β C)) := by
  rw [isometry_iff_dist_eq]
  intro x y
  simp only [dist_eq_norm, ← map_sub]
  exact norm_toEuclideanLin_skewCayleyMatrix β hC (x - y)

/-- Unconditional upper bound `≤ 1` on the induced Euclidean operator $2$-norm of
`skewCayleyMatrix β C` on `EuclideanSpace ℝ n` (including when `n` is empty), independent of `β`. -/
theorem opNorm_skewCayleyMatrix_le_one (β : ℝ) {C : Matrix n n ℝ} (hC : Cᵀ = -C) :
    ‖(Matrix.toEuclideanLin (skewCayleyMatrix β C)).toContinuousLinearMap‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  simp [norm_toEuclideanLin_skewCayleyMatrix β hC x]

/-- Induced Euclidean operator $2$-norm identity: on any nonempty finite index type `n`, the
operator norm of `skewCayleyMatrix β C` on `EuclideanSpace ℝ n` equals `1` for every `β : ℝ`,
independently of the time-step parameter. -/
theorem opNorm_skewCayleyMatrix_eq_one [Nonempty n] (β : ℝ) {C : Matrix n n ℝ} (hC : Cᵀ = -C) :
    ‖(Matrix.toEuclideanLin (skewCayleyMatrix β C)).toContinuousLinearMap‖ = 1 := by
  apply le_antisymm (opNorm_skewCayleyMatrix_le_one β hC)
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let e : EuclideanSpace ℝ n := EuclideanSpace.single i₀ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have hle :=
    (Matrix.toEuclideanLin (skewCayleyMatrix β C)).toContinuousLinearMap.le_opNorm e
  have hTe :
      ‖(Matrix.toEuclideanLin (skewCayleyMatrix β C)).toContinuousLinearMap e‖ = 1 := by
    simpa [he] using norm_toEuclideanLin_skewCayleyMatrix β hC e
  rw [he, hTe, mul_one] at hle
  exact hle

end SkewCayley

section SkewSolvability

variable {n : Type*} [Fintype n]

/-- Unconditional existence and uniqueness of `mNext` solving
`mNext - mPrev = -β • (C *ᵥ (mNext + mPrev))` for any real skew-symmetric matrix `C`. -/
theorem existsUnique_sub_eq_neg_smul_mulVec_add (β : ℝ) {C : Matrix n n ℝ} (hC : Cᵀ = -C)
    (mPrev : n → ℝ) :
    ∃! mNext, mNext - mPrev = -β • (C *ᵥ (mNext + mPrev)) := by
  classical
  simp_rw [sub_eq_neg_smul_mulVec_add_iff_eq_skewCayleyMatrix β hC]
  exact existsUnique_eq

end SkewSolvability

end Papers.arxiv_2602_10689
end
