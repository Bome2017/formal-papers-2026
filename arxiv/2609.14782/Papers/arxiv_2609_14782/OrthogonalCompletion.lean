module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacques Peyrière, "Fast tensor transforms
   and ring-valued orthogonal matrices: an application to cryptography", arXiv:2609.14782,
   https://arxiv.org/abs/2609.14782. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Orthogonal
public import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Orthogonal Matrix Completion from a Prescribed First Row

Formalization of Section 3.1 ("Orthogonal matrices whose first row is given") and the opening of
Section 3.2 ("Orthogonal matrices with entries in a ring") from Jacques Peyrière,
*Fast Tensor Transforms and Ring-Valued Orthogonal Matrices: An Application to Cryptography*
(`tensors_cryptosystem.tex`, lines 183–299).

Given a scalar `a₀` and a row vector `L : Fin m → R` satisfying `a₀ ^ 2 + L ⬝ᵥ L = 1` over a
commutative ring `R`, we analyze block-bordered matrices `borderMatrix a₀ L V A` in
`Matrix.orthogonalGroup (Fin (m + 1)) R`, establish the redundancy of the first equation when
`a₀` is a unit, classify solutions via orthogonal left multiplication, determine all rank-one
ansatz solutions over `ℝ`, construct the explicit completions `orthogonalCompletion` and
`iteratedCompletion`, prove the general-solution parametrization over a field, and verify the
stereographic parametrization `(stereoA0 b, stereoVec b)` over a commutative ring.

## Main declarations

* `Matrix.finSuccSumEquiv`, `Matrix.borderMatrix`, `Matrix.borderMatrix_mem_orthogonalGroup_iff`:
  block-bordered `(m + 1) × (m + 1)` matrices and equivalence with the orthogonality system.
* `Matrix.vecMulVec_mul_self_of_sq_add_dotProduct`,
  `Matrix.isUnit_one_sub_vecMulVec`, `Matrix.isUnit_of_vecMulVec_add_transpose_mul_eq_one`:
  invertibility of rank-one completions and solutions to the lower-right block equation.
* `Matrix.borderMatrix_mem_orthogonalGroup_of_isUnit`,
  `Matrix.borderMatrix_mem_orthogonalGroup_real`:
  redundancy of the first orthogonality equation when `a₀` is a unit (and over `ℝ`).
* `Matrix.exists_orthogonal_mul_eq_of_vecMulVec_add_transpose_mul_eq_one`,
  `Matrix.vecMulVec_add_transpose_mul_eq_one_of_orthogonal_mul`:
  classification of solutions to the lower-right block equation up to an orthogonal left factor.
* `Matrix.vecMulVec_add_sq_one_add_smul`, `Matrix.one_add_smul_vecMulVec_solves_iff_real`:
  analysis of the rank-one ansatz `1 + t • vecMulVec L L`.
* `Matrix.orthogonalCompletion`, `Matrix.orthogonalCompletion_mem_orthogonalGroup`,
  `Matrix.orthogonalCompletion_hasOrthogonalRows`, `Matrix.orthogonalCompletion_hasOrthogonalCols`,
  `Matrix.det_one_sub_completionBlock`, `Matrix.completionBlock_mulVec_self`,
  `Matrix.isUnit_completionBlock_iff`:
  explicit rank-one completion `U_ε` over any commutative ring with `IsUnit (1 + ε * a₀)`.
* `Matrix.neg_smul_mulVec_inv_completionBlock`,
  `Matrix.borderMatrix_general_mem_orthogonalGroup_iff`,
  `Matrix.borderMatrix_mem_orthogonalGroup_iff_exists_general`:
  general orthogonal completion parametrization over a field.
* `Matrix.iteratedCompletion`, `Matrix.iteratedCompletion_eq_borderMatrix`,
  `Matrix.iteratedCompletion_mem_orthogonalGroup`:
  iterated completion without requiring `IsUnit a₀`.
* `Matrix.stereoA0`, `Matrix.stereoVec`, `Matrix.stereoA0_sq_add_dotProduct_stereoVec`,
  `Matrix.isUnit_one_add_stereoA0`, `Matrix.orthogonalCompletion_stereo_one_mem_orthogonalGroup`,
  `Matrix.isUnit_one_sub_stereoA0`,
  `Matrix.orthogonalCompletion_stereo_neg_one_mem_orthogonalGroup`:
  stereographic parametrization of unit vectors over a commutative ring.

## Source correspondence

* Section 3.1 (`lines 183–270`, equations `\eqref{e1}`–`\eqref{e3}`, `\eqref{general}`,
  Remark `\ref{iter}`): `Matrix.borderMatrix_mem_orthogonalGroup_iff` through
  `Matrix.iteratedCompletion_mem_orthogonalGroup`.
* Section 3.2 opening (`lines 273–299`, equations `\eqref{mat}`, `\eqref{stereo}`):
  `Matrix.orthogonalCompletion_mem_orthogonalGroup`, `Matrix.stereoA0`, `Matrix.stereoVec`, and
  their orthogonality theorems.

-/

@[expose] public section

namespace Papers.arxiv_2609_14782

open Matrix

section BorderMatrix

/-- Equivalence between `Fin (m + 1)` and `Unit ⊕ Fin m`, sending `0` to `Sum.inl ()` and
`Fin.succ i` to `Sum.inr i`. -/
def finSuccSumEquiv (m : ℕ) : Fin (m + 1) ≃ Unit ⊕ Fin m where
  toFun := Fin.cases (Sum.inl ()) Sum.inr
  invFun := Sum.elim (fun _ ↦ 0) Fin.succ
  left_inv x := by induction x using Fin.cases <;> rfl
  right_inv x := by rcases x with ⟨⟩ | i <;> rfl

@[simp]
theorem finSuccSumEquiv_apply (m : ℕ) (x : Fin (m + 1)) :
    finSuccSumEquiv m x = Fin.cases (Sum.inl ()) Sum.inr x :=
  rfl

@[simp]
theorem finSuccSumEquiv_symm_apply (m : ℕ) (x : Unit ⊕ Fin m) :
    (finSuccSumEquiv m).symm x = Sum.elim (fun _ ↦ 0) Fin.succ x :=
  rfl

/-- Block-bordered `(m + 1) × (m + 1)` matrix with top-left entry `a₀`, top-right row `L`,
bottom-left column `V`, and bottom-right `m × m` block `A`. -/
def borderMatrix {m : ℕ} {R : Type*} (a₀ : R) (L V : Fin m → R)
    (A : Matrix (Fin m) (Fin m) R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Fin.cases (Fin.cases a₀ L) fun i ↦ Fin.cases (V i) (A i)

/-- Definitional expansion of `Matrix.borderMatrix`. -/
theorem borderMatrix_def {m : ℕ} {R : Type*} (a₀ : R) (L V : Fin m → R)
    (A : Matrix (Fin m) (Fin m) R) :
    borderMatrix a₀ L V A = Fin.cases (Fin.cases a₀ L) fun i ↦ Fin.cases (V i) (A i) :=
  rfl

@[simp, grind =]
theorem borderMatrix_zero_zero {m : ℕ} {R : Type*} (a₀ : R) (L V : Fin m → R)
    (A : Matrix (Fin m) (Fin m) R) : borderMatrix a₀ L V A 0 0 = a₀ :=
  rfl

@[simp, grind =]
theorem borderMatrix_zero_succ {m : ℕ} {R : Type*} (a₀ : R) (L V : Fin m → R)
    (A : Matrix (Fin m) (Fin m) R) (j : Fin m) : borderMatrix a₀ L V A 0 j.succ = L j :=
  rfl

@[simp, grind =]
theorem borderMatrix_succ_zero {m : ℕ} {R : Type*} (a₀ : R) (L V : Fin m → R)
    (A : Matrix (Fin m) (Fin m) R) (i : Fin m) : borderMatrix a₀ L V A i.succ 0 = V i :=
  rfl

@[simp, grind =]
theorem borderMatrix_succ_succ {m : ℕ} {R : Type*} (a₀ : R) (L V : Fin m → R)
    (A : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    borderMatrix a₀ L V A i.succ j.succ = A i j :=
  rfl

/-- `Matrix.borderMatrix` agrees with `Matrix.fromBlocks` reindexed along
`Matrix.finSuccSumEquiv`. -/
theorem borderMatrix_eq_reindex_fromBlocks {m : ℕ} {R : Type*} (a₀ : R) (L V : Fin m → R)
    (A : Matrix (Fin m) (Fin m) R) :
    borderMatrix a₀ L V A =
      (fromBlocks (of (Function.const Unit (Function.const Unit a₀))) (replicateRow Unit L)
        (replicateCol Unit V) A).reindex
        (finSuccSumEquiv m).symm (finSuccSumEquiv m).symm := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;> simp

/-- Transposing a `Matrix.borderMatrix` swaps its border vectors `L` and `V` and transposes `A`. -/
@[simp]
theorem transpose_borderMatrix {m : ℕ} {R : Type*} (a₀ : R) (L V : Fin m → R)
    (A : Matrix (Fin m) (Fin m) R) :
    (borderMatrix a₀ L V A)ᵀ = borderMatrix a₀ V L Aᵀ := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;> simp

/-- Block multiplication formula for two `Matrix.borderMatrix` matrices over a commutative
semiring. -/
theorem borderMatrix_mul {m : ℕ} {R : Type*} [CommSemiring R] (a₀ b₀ : R) (L V L' V' : Fin m → R)
    (A B : Matrix (Fin m) (Fin m) R) :
    borderMatrix a₀ L V A * borderMatrix b₀ L' V' B =
      borderMatrix (a₀ * b₀ + L ⬝ᵥ V') (a₀ • L' + L ᵥ* B) (b₀ • V + A *ᵥ V')
        (vecMulVec V L' + A * B) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [dotProduct, mulVec, vecMul, vecMulVec_apply, Matrix.mul_apply, mul_comm]

/-- The identity matrix as a `Matrix.borderMatrix`. -/
@[simp]
theorem borderMatrix_one {m : ℕ} {R : Type*} [Zero R] [One R] :
    borderMatrix (1 : R) (0 : Fin m → R) 0 (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

/-- Two `Matrix.borderMatrix` matrices are equal if and only if all four blocks coincide. -/
@[simp]
theorem borderMatrix_ext_iff {m : ℕ} {R : Type*} {a₀ b₀ : R} {L V L' V' : Fin m → R}
    {A B : Matrix (Fin m) (Fin m) R} :
    borderMatrix a₀ L V A = borderMatrix b₀ L' V' B ↔
      a₀ = b₀ ∧ L = L' ∧ V = V' ∧ A = B := by
  refine ⟨fun h ↦ ⟨?_, funext fun j ↦ ?_, funext fun i ↦ ?_, Matrix.ext fun i j ↦ ?_⟩, ?_⟩
  · simpa using congrFun (congrFun h 0) 0
  · simpa using congrFun (congrFun h 0) j.succ
  · simpa using congrFun (congrFun h i.succ) 0
  · simpa using congrFun (congrFun h i.succ) j.succ
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- Characterization of `borderMatrix a₀ L V A ∈ orthogonalGroup (Fin (m + 1)) R` by the three
block orthogonality equations. -/
theorem borderMatrix_mem_orthogonalGroup_iff {m : ℕ} {R : Type*} [CommRing R] (a₀ : R)
    (L V : Fin m → R) (A : Matrix (Fin m) (Fin m) R) :
    borderMatrix a₀ L V A ∈ orthogonalGroup (Fin (m + 1)) R ↔
      a₀ ^ 2 + V ⬝ᵥ V = 1 ∧ a₀ • L + V ᵥ* A = 0 ∧ vecMulVec L L + Aᵀ * A = 1 := by
  rw [mem_orthogonalGroup_iff', transpose_borderMatrix, borderMatrix_mul, ← borderMatrix_one,
    borderMatrix_ext_iff, sq, mulVec_transpose]
  tauto

end BorderMatrix

section Section31

section CommRingAnalysis

variable {m : ℕ} {R : Type*} [CommRing R]

/-- When `a₀ ^ 2 + L ⬝ᵥ L = 1`, the rank-one matrix `vecMulVec L L` satisfies the quadratic
relation `(vecMulVec L L) ^ 2 = (1 - a₀ ^ 2) • vecMulVec L L`. -/
theorem vecMulVec_mul_self_of_sq_add_dotProduct {a₀ : R} {L : Fin m → R}
    (hL : a₀ ^ 2 + L ⬝ᵥ L = 1) :
    vecMulVec L L * vecMulVec L L = (1 - a₀ ^ 2) • vecMulVec L L := by
  have hdot : L ⬝ᵥ L = 1 - a₀ ^ 2 := eq_sub_of_add_eq' hL
  rw [vecMulVec_mul_vecMulVec, hdot, vecMulVec_smul]

/-- Explicit inverse identity `(1 - Lᵀ * L) * (1 + a₀⁻² • Lᵀ * L) = 1` over a commutative ring
when `a₀` is a unit and `a₀ ^ 2 + L ⬝ᵥ L = 1`. -/
theorem one_sub_vecMulVec_mul_one_add_ringInverse_sq_smul {a₀ : R} {L : Fin m → R}
    (ha₀ : IsUnit a₀) (hL : a₀ ^ 2 + L ⬝ᵥ L = 1) :
    (1 - vecMulVec L L) * (1 + Ring.inverse a₀ ^ 2 • vecMulVec L L) = 1 := by
  have hsq : vecMulVec L L * vecMulVec L L = (1 - a₀ ^ 2) • vecMulVec L L :=
    vecMulVec_mul_self_of_sq_add_dotProduct hL
  have hinv : a₀ * Ring.inverse a₀ = 1 := Ring.mul_inverse_cancel a₀ ha₀
  calc
    (1 - vecMulVec L L) * (1 + Ring.inverse a₀ ^ 2 • vecMulVec L L)
      = 1 + Ring.inverse a₀ ^ 2 • vecMulVec L L - vecMulVec L L -
          Ring.inverse a₀ ^ 2 • (vecMulVec L L * vecMulVec L L) := by
        simp only [sub_mul, mul_add, one_mul, mul_one, Matrix.mul_smul]
        abel
    _ = 1 + (Ring.inverse a₀ ^ 2 - 1 - Ring.inverse a₀ ^ 2 * (1 - a₀ ^ 2)) • vecMulVec L L := by
        rw [hsq, smul_smul]
        module
    _ = 1 + ((a₀ * Ring.inverse a₀) ^ 2 - 1) • vecMulVec L L := by
        congr 2
        ring
    _ = 1 := by rw [hinv, one_pow, sub_self, zero_smul, add_zero]

/-- If `a₀` is a unit and `a₀ ^ 2 + L ⬝ᵥ L = 1`, then `1 - vecMulVec L L` is a unit in the
matrix ring. -/
theorem isUnit_one_sub_vecMulVec {a₀ : R} {L : Fin m → R} (ha₀ : IsUnit a₀)
    (hL : a₀ ^ 2 + L ⬝ᵥ L = 1) : IsUnit (1 - vecMulVec L L) := by
  rw [Matrix.isUnit_iff_isUnit_det, TauCeti.det_one_sub_vecMulVec, eq_sub_of_add_eq' hL,
    sub_sub_cancel]
  exact ha₀.pow 2

/-- Any solution `A` to `vecMulVec L L + Aᵀ * A = 1` is a unit when `a₀` is a unit and
`a₀ ^ 2 + L ⬝ᵥ L = 1`. -/
theorem isUnit_of_vecMulVec_add_transpose_mul_eq_one {a₀ : R} {L : Fin m → R}
    {A : Matrix (Fin m) (Fin m) R} (ha₀ : IsUnit a₀) (hL : a₀ ^ 2 + L ⬝ᵥ L = 1)
    (he3 : vecMulVec L L + Aᵀ * A = 1) : IsUnit A := by
  have hAA : Aᵀ * A = 1 - vecMulVec L L := eq_sub_of_add_eq' he3
  have hunit : IsUnit (Aᵀ * A) := hAA ▸ isUnit_one_sub_vecMulVec ha₀ hL
  rw [Matrix.isUnit_iff_isUnit_det] at hunit ⊢
  rw [det_mul, det_transpose] at hunit
  exact isUnit_of_mul_isUnit_left hunit

/-- Over a commutative ring with `IsUnit a₀` and `a₀ ^ 2 + L ⬝ᵥ L = 1`, the second and third
orthogonality equations automatically imply the first equation `a₀ ^ 2 + V ⬝ᵥ V = 1`. -/
theorem sq_add_dotProduct_eq_one_of_isUnit {a₀ : R} {L V : Fin m → R}
    {A : Matrix (Fin m) (Fin m) R} (ha₀ : IsUnit a₀) (hL : a₀ ^ 2 + L ⬝ᵥ L = 1)
    (he2 : a₀ • L + V ᵥ* A = 0) (he3 : vecMulVec L L + Aᵀ * A = 1) :
    a₀ ^ 2 + V ⬝ᵥ V = 1 := by
  let B : Matrix (Fin m) (Fin m) R := 1 + Ring.inverse a₀ ^ 2 • vecMulVec L L
  have hAA : Aᵀ * A = 1 - vecMulVec L L := eq_sub_of_add_eq' he3
  have hAAB : (Aᵀ * A) * B = 1 := by
    rw [hAA]
    exact one_sub_vecMulVec_mul_one_add_ringInverse_sq_smul ha₀ hL
  have hAunit : IsUnit A := isUnit_of_vecMulVec_add_transpose_mul_eq_one ha₀ hL he3
  obtain ⟨uA, huA⟩ := hAunit
  have hAinv_mul : A * (uA⁻¹ : (Matrix (Fin m) (Fin m) R)ˣ).1 = 1 := by
    rw [← huA, Units.mul_inv]
  have hAB : A * B = ((uA⁻¹ : (Matrix (Fin m) (Fin m) R)ˣ).1)ᵀ := by
    calc
      A * B = 1 * (A * B) := (Matrix.one_mul _).symm
      _ = (((uA⁻¹ : (Matrix (Fin m) (Fin m) R)ˣ).1)ᵀ * Aᵀ) * (A * B) := by
          rw [← transpose_mul, hAinv_mul, transpose_one]
      _ = ((uA⁻¹ : (Matrix (Fin m) (Fin m) R)ˣ).1)ᵀ * ((Aᵀ * A) * B) := by
          simp only [Matrix.mul_assoc]
      _ = ((uA⁻¹ : (Matrix (Fin m) (Fin m) R)ˣ).1)ᵀ := by rw [hAAB, Matrix.mul_one]
  have hABA : A * B * Aᵀ = 1 := by
    rw [hAB, ← transpose_mul, hAinv_mul, transpose_one]
  have hVA : V ᵥ* A = -(a₀ • L) := eq_neg_of_add_eq_zero_right he2
  have hBL : B *ᵥ L = (1 + Ring.inverse a₀ ^ 2 * (1 - a₀ ^ 2)) • L := by
    have hdot : L ⬝ᵥ L = 1 - a₀ ^ 2 := eq_sub_of_add_eq' hL
    simp only [B, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
      smul_smul, hdot, one_smul, add_smul]
  have hVV : V ⬝ᵥ V = 1 - a₀ ^ 2 := by
    calc
      V ⬝ᵥ V = V ⬝ᵥ ((A * B * Aᵀ) *ᵥ V) := by rw [hABA, one_mulVec]
      _ = (V ᵥ* A) ⬝ᵥ (B *ᵥ (Aᵀ *ᵥ V)) := by
          rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_mulVec]
      _ = (-(a₀ • L)) ⬝ᵥ (B *ᵥ (-(a₀ • L))) := by rw [mulVec_transpose, hVA]
      _ = a₀ ^ 2 * (L ⬝ᵥ (B *ᵥ L)) := by
          simp only [dotProduct_neg, neg_dotProduct, smul_dotProduct, dotProduct_smul, mulVec_neg,
            mulVec_smul, smul_eq_mul]
          ring
      _ = a₀ ^ 2 * ((1 + Ring.inverse a₀ ^ 2 * (1 - a₀ ^ 2)) * (1 - a₀ ^ 2)) := by
          rw [hBL, dotProduct_smul, smul_eq_mul, eq_sub_of_add_eq' hL]
      _ = (a₀ * Ring.inverse a₀) ^ 2 * (1 - a₀ ^ 2) ^ 2 + a₀ ^ 2 * (1 - a₀ ^ 2) := by ring
      _ = 1 - a₀ ^ 2 := by
          rw [Ring.mul_inverse_cancel a₀ ha₀, one_pow, one_mul]
          ring
  rw [hVV, add_sub_cancel]

/-- Over a commutative ring with `IsUnit a₀` and `a₀ ^ 2 + L ⬝ᵥ L = 1`, the cross-row equation
`a₀ • L + V ᵥ* A = 0` and lower-right equation `vecMulVec L L + Aᵀ * A = 1` imply
`a₀ ^ 2 + V ⬝ᵥ V = 1` and orthogonality of `borderMatrix a₀ L V A`. -/
theorem borderMatrix_mem_orthogonalGroup_of_isUnit {a₀ : R} {L V : Fin m → R}
    {A : Matrix (Fin m) (Fin m) R} (ha₀ : IsUnit a₀) (hL : a₀ ^ 2 + L ⬝ᵥ L = 1)
    (he2 : a₀ • L + V ᵥ* A = 0) (he3 : vecMulVec L L + Aᵀ * A = 1) :
    a₀ ^ 2 + V ⬝ᵥ V = 1 ∧ borderMatrix a₀ L V A ∈ orthogonalGroup (Fin (m + 1)) R := by
  have he1 : a₀ ^ 2 + V ⬝ᵥ V = 1 := sq_add_dotProduct_eq_one_of_isUnit ha₀ hL he2 he3
  exact ⟨he1, (borderMatrix_mem_orthogonalGroup_iff a₀ L V A).mpr ⟨he1, he2, he3⟩⟩

/-- Classification of solutions to the lower-right block equation: if `A` and `B` both solve
`vecMulVec L L + Xᵀ * X = 1` and `B` is a unit, then `A = C * B` for some orthogonal matrix `C`. -/
theorem exists_orthogonal_mul_eq_of_vecMulVec_add_transpose_mul_eq_one {L : Fin m → R}
    {A B : Matrix (Fin m) (Fin m) R} (hA : vecMulVec L L + Aᵀ * A = 1)
    (hB : vecMulVec L L + Bᵀ * B = 1) (hBunit : IsUnit B) :
    ∃ C ∈ orthogonalGroup (Fin m) R, A = C * B := by
  obtain ⟨uB, huB⟩ := hBunit
  let Binv : Matrix (Fin m) (Fin m) R := (uB⁻¹ : (Matrix (Fin m) (Fin m) R)ˣ).1
  have hBBinv : B * Binv = 1 := by rw [← huB, Units.mul_inv]
  have hBinvB : Binv * B = 1 := by rw [← huB, Units.inv_mul]
  have hAB : Aᵀ * A = Bᵀ * B := add_left_cancel (hA.trans hB.symm)
  refine ⟨A * Binv, ?_, ?_⟩
  · rw [mem_orthogonalGroup_iff', transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Aᵀ A Binv, hAB]
    calc
      Binvᵀ * ((Bᵀ * B) * Binv) = (Binvᵀ * Bᵀ) * (B * Binv) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [← transpose_mul, hBBinv, transpose_one, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hBinvB, Matrix.mul_one]

/-- Classification of solutions to `vecMulVec L L + Xᵀ * X = 1` assuming `IsUnit a₀` and
`a₀ ^ 2 + L ⬝ᵥ L = 1`. -/
theorem exists_orthogonal_mul_eq_of_isUnit {a₀ : R} {L : Fin m → R}
    {A B : Matrix (Fin m) (Fin m) R} (ha₀ : IsUnit a₀) (hL : a₀ ^ 2 + L ⬝ᵥ L = 1)
    (hA : vecMulVec L L + Aᵀ * A = 1) (hB : vecMulVec L L + Bᵀ * B = 1) :
    ∃ C ∈ orthogonalGroup (Fin m) R, A = C * B :=
  exists_orthogonal_mul_eq_of_vecMulVec_add_transpose_mul_eq_one hA hB
    (isUnit_of_vecMulVec_add_transpose_mul_eq_one ha₀ hL hB)

/-- Converse of the lower-right block classification: multiplying a solution `B` to
`vecMulVec L L + Xᵀ * X = 1` on the left by any orthogonal matrix `C` yields another solution
`C * B`. -/
theorem vecMulVec_add_transpose_mul_eq_one_of_orthogonal_mul {L : Fin m → R}
    {B C : Matrix (Fin m) (Fin m) R} (hB : vecMulVec L L + Bᵀ * B = 1)
    (hC : C ∈ orthogonalGroup (Fin m) R) :
    vecMulVec L L + (C * B)ᵀ * (C * B) = 1 := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Cᵀ C B,
    (mem_orthogonalGroup_iff' (Fin m) R).mp hC, Matrix.one_mul, hB]

/-- Expansion of `vecMulVec L L + (1 + t • vecMulVec L L)ᵀ * (1 + t • vecMulVec L L)` under
`a₀ ^ 2 + L ⬝ᵥ L = 1`. -/
theorem vecMulVec_add_sq_one_add_smul {a₀ : R} {L : Fin m → R} (hL : a₀ ^ 2 + L ⬝ᵥ L = 1)
    (t : R) :
    vecMulVec L L + (1 + t • vecMulVec L L)ᵀ * (1 + t • vecMulVec L L) =
      1 + (1 + 2 * t + (1 - a₀ ^ 2) * t ^ 2) • vecMulVec L L := by
  have htr : (1 + t • vecMulVec L L)ᵀ = 1 + t • vecMulVec L L := by
    simp only [transpose_add, transpose_one, transpose_smul, transpose_vecMulVec]
  have hsq : vecMulVec L L * vecMulVec L L = (1 - a₀ ^ 2) • vecMulVec L L :=
    vecMulVec_mul_self_of_sq_add_dotProduct hL
  rw [htr]
  simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
  module

end CommRingAnalysis

section FieldAndRealAnalysis

/-- Explicit inverse identity `(1 - Lᵀ * L) * (1 + a₀⁻² • Lᵀ * L) = 1` over a field when
`a₀ ≠ 0`. -/
theorem one_sub_vecMulVec_mul_one_add_inv_sq_smul {m : ℕ} {K : Type*} [Field K] {a₀ : K}
    {L : Fin m → K} (ha₀ : a₀ ≠ 0) (hL : a₀ ^ 2 + L ⬝ᵥ L = 1) :
    (1 - vecMulVec L L) * (1 + a₀⁻¹ ^ 2 • vecMulVec L L) = 1 := by
  simpa only [Ring.inverse_eq_inv] using
    one_sub_vecMulVec_mul_one_add_ringInverse_sq_smul (Ne.isUnit ha₀) hL

/-- Over a field, `1 - vecMulVec L L` is a unit when `a₀ ≠ 0` and `a₀ ^ 2 + L ⬝ᵥ L = 1`. -/
theorem isUnit_one_sub_vecMulVec_of_ne_zero {m : ℕ} {K : Type*} [Field K] {a₀ : K}
    {L : Fin m → K} (ha₀ : a₀ ≠ 0) (hL : a₀ ^ 2 + L ⬝ᵥ L = 1) :
    IsUnit (1 - vecMulVec L L) :=
  isUnit_one_sub_vecMulVec (Ne.isUnit ha₀) hL

/-- Over a field, any solution `A` to `vecMulVec L L + Aᵀ * A = 1` is a unit when `a₀ ≠ 0` and
`a₀ ^ 2 + L ⬝ᵥ L = 1`. -/
theorem isUnit_of_vecMulVec_add_transpose_mul_eq_one_of_ne_zero {m : ℕ} {K : Type*} [Field K]
    {a₀ : K} {L : Fin m → K} {A : Matrix (Fin m) (Fin m) K} (ha₀ : a₀ ≠ 0)
    (hL : a₀ ^ 2 + L ⬝ᵥ L = 1) (he3 : vecMulVec L L + Aᵀ * A = 1) : IsUnit A :=
  isUnit_of_vecMulVec_add_transpose_mul_eq_one (Ne.isUnit ha₀) hL he3

/-- Over `ℝ`, `1 - vecMulVec L L` is a unit when `0 < |a₀|` and `a₀ ^ 2 + L ⬝ᵥ L = 1`. -/
theorem isUnit_one_sub_vecMulVec_real {m : ℕ} {a₀ : ℝ} {L : Fin m → ℝ} (ha₀ : 0 < |a₀|)
    (hL : a₀ ^ 2 + L ⬝ᵥ L = 1) : IsUnit (1 - vecMulVec L L) :=
  isUnit_one_sub_vecMulVec_of_ne_zero (abs_pos.mp ha₀) hL

/-- Over `ℝ`, any solution `A` to `vecMulVec L L + Aᵀ * A = 1` is a unit when `0 < |a₀|` and
`a₀ ^ 2 + L ⬝ᵥ L = 1`. -/
theorem isUnit_of_vecMulVec_add_transpose_mul_eq_one_real {m : ℕ} {a₀ : ℝ} {L : Fin m → ℝ}
    {A : Matrix (Fin m) (Fin m) ℝ} (ha₀ : 0 < |a₀|) (hL : a₀ ^ 2 + L ⬝ᵥ L = 1)
    (he3 : vecMulVec L L + Aᵀ * A = 1) : IsUnit A :=
  isUnit_of_vecMulVec_add_transpose_mul_eq_one_of_ne_zero (abs_pos.mp ha₀) hL he3

/-- Over `ℝ` with `2 < q`, `0 < |a₀| < 1`, and `a₀ ^ 2 + L ⬝ᵥ L = 1`, the cross-row equation
`a₀ • L + V ᵥ* A = 0` and lower-right equation `vecMulVec L L + Aᵀ * A = 1` imply `0 < L ⬝ᵥ L`,
`a₀ ^ 2 + V ⬝ᵥ V = 1`, and orthogonality of the `q × q` bordered matrix. -/
theorem borderMatrix_mem_orthogonalGroup_real {q : ℕ} (hq : 2 < q) {a₀ : ℝ}
    {L V : Fin (q - 1) → ℝ} {A : Matrix (Fin (q - 1)) (Fin (q - 1)) ℝ} (ha₀Pos : 0 < |a₀|)
    (ha₀Lt : |a₀| < 1) (hL : a₀ ^ 2 + L ⬝ᵥ L = 1) (he2 : a₀ • L + V ᵥ* A = 0)
    (he3 : vecMulVec L L + Aᵀ * A = 1) :
    0 < L ⬝ᵥ L ∧ a₀ ^ 2 + V ⬝ᵥ V = 1 ∧
      (borderMatrix a₀ L V A).reindex (finCongr (Nat.sub_add_cancel (by omega)))
        (finCongr (Nat.sub_add_cancel (by omega))) ∈ orthogonalGroup (Fin q) ℝ := by
  have hdot_pos : 0 < L ⬝ᵥ L := by
    have hlt := abs_lt.mp ha₀Lt
    have hsq : a₀ ^ 2 < 1 := by nlinarith
    linarith
  have hmain := borderMatrix_mem_orthogonalGroup_of_isUnit (abs_pos.mp ha₀Pos).isUnit hL he2 he3
  refine ⟨hdot_pos, hmain.1, ?_⟩
  let e : Fin q ≃ Fin (q - 1 + 1) := (finCongr (Nat.sub_add_cancel (by omega))).symm
  change (borderMatrix a₀ L V A).submatrix e e ∈ orthogonalGroup (Fin q) ℝ
  exact submatrix_equiv_mem_unitary.mpr hmain.2

/-- Over `ℝ` with `0 < |a₀| < 1` and `a₀ ^ 2 + L ⬝ᵥ L = 1`, the rank-one ansatz
`1 + t • vecMulVec L L` solves `vecMulVec L L + Xᵀ * X = 1` if and only if `t = -(1 + a₀)⁻¹` or
`t = -(1 - a₀)⁻¹`. -/
theorem one_add_smul_vecMulVec_solves_iff_real {m : ℕ} {a₀ : ℝ} {L : Fin m → ℝ}
    (ha₀ : 0 < |a₀| ∧ |a₀| < 1) (hL : a₀ ^ 2 + L ⬝ᵥ L = 1) (t : ℝ) :
    vecMulVec L L + (1 + t • vecMulVec L L)ᵀ * (1 + t • vecMulVec L L) = 1 ↔
      t = -(1 + a₀)⁻¹ ∨ t = -(1 - a₀)⁻¹ := by
  have hlt := abs_lt.mp ha₀.2
  have hsq : a₀ ^ 2 < 1 := by nlinarith
  have hdot_pos : 0 < L ⬝ᵥ L := by linarith
  have hLne : L ≠ 0 := by
    intro h0
    simp [h0] at hdot_pos
  have hPne : vecMulVec L L ≠ 0 := vecMulVec_ne_zero hLne hLne
  have h1p : 1 + a₀ ≠ 0 := by linarith
  have h1m : 1 - a₀ ≠ 0 := by linarith
  rw [vecMulVec_add_sq_one_add_smul hL, add_eq_left, smul_eq_zero, or_iff_left hPne]
  have hfac : 1 + 2 * t + (1 - a₀ ^ 2) * t ^ 2 = (1 + (1 + a₀) * t) * (1 + (1 - a₀) * t) := by
    ring
  rw [hfac, mul_eq_zero]
  constructor
  · rintro (h | h)
    · left
      field_simp [h1p]
      linarith
    · right
      field_simp [h1m]
      linarith
  · rintro (rfl | rfl)
    · left
      field_simp [h1p]
      ring
    · right
      field_simp [h1m]
      ring

end FieldAndRealAnalysis

end Section31

section Completion

/-- The explicit orthogonal completion `U_ε` of a vector `(a₀, L)` over a commutative ring `R`,
defined as `borderMatrix a₀ L (-ε • L) (1 - Ring.inverse (1 + ε * a₀) • vecMulVec L L)`. -/
noncomputable def orthogonalCompletion {m : ℕ} {R : Type*} [CommRing R] (ε a₀ : R)
    (L : Fin m → R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  borderMatrix a₀ L (-ε • L) (1 - Ring.inverse (1 + ε * a₀) • vecMulVec L L)

/-- Definitional expansion of `Matrix.orthogonalCompletion`. -/
theorem orthogonalCompletion_def {m : ℕ} {R : Type*} [CommRing R] (ε a₀ : R) (L : Fin m → R) :
    orthogonalCompletion ε a₀ L =
      borderMatrix a₀ L (-ε • L) (1 - Ring.inverse (1 + ε * a₀) • vecMulVec L L) :=
  rfl

@[simp, grind =]
theorem orthogonalCompletion_zero_zero {m : ℕ} {R : Type*} [CommRing R] (ε a₀ : R)
    (L : Fin m → R) : orthogonalCompletion ε a₀ L 0 0 = a₀ :=
  rfl

@[simp, grind =]
theorem orthogonalCompletion_zero_succ {m : ℕ} {R : Type*} [CommRing R] (ε a₀ : R)
    (L : Fin m → R) (j : Fin m) : orthogonalCompletion ε a₀ L 0 j.succ = L j :=
  rfl

@[simp, grind =]
theorem orthogonalCompletion_succ_zero {m : ℕ} {R : Type*} [CommRing R] (ε a₀ : R)
    (L : Fin m → R) (i : Fin m) : orthogonalCompletion ε a₀ L i.succ 0 = -(ε * L i) := by
  simp [orthogonalCompletion_def]

@[simp, grind =]
theorem orthogonalCompletion_succ_succ {m : ℕ} {R : Type*} [CommRing R] (ε a₀ : R)
    (L : Fin m → R) (i j : Fin m) :
    orthogonalCompletion ε a₀ L i.succ j.succ =
      (1 : Matrix (Fin m) (Fin m) R) i j - Ring.inverse (1 + ε * a₀) * (L i * L j) := by
  simp [orthogonalCompletion_def, vecMulVec_apply]

/-- For any unit `x` in `ZMod n`, `Ring.inverse x` coincides with `x⁻¹`. -/
@[simp]
theorem ringInverse_zmod_eq_inv_of_isUnit {n : ℕ} {x : ZMod n} (hx : IsUnit x) :
    Ring.inverse x = x⁻¹ := by
  obtain ⟨u, rfl⟩ := hx
  rw [Ring.inverse_unit, ZMod.inv_coe_unit]

/-- Over a field, `Matrix.orthogonalCompletion` uses the ordinary field inverse `(1 + ε * a₀)⁻¹`. -/
theorem orthogonalCompletion_eq_inv {m : ℕ} {K : Type*} [Field K] (ε a₀ : K) (L : Fin m → K) :
    orthogonalCompletion ε a₀ L =
      borderMatrix a₀ L (-ε • L) (1 - (1 + ε * a₀)⁻¹ • vecMulVec L L) := by
  rw [orthogonalCompletion_def, Ring.inverse_eq_inv]

/-- Over `ZMod n`, when `1 + ε * a₀` is a unit, `Matrix.orthogonalCompletion` agrees with using
`(1 + ε * a₀)⁻¹`. -/
theorem orthogonalCompletion_zmod_eq_inv {m n : ℕ} (ε a₀ : ZMod n) (L : Fin m → ZMod n)
    (hu : IsUnit (1 + ε * a₀)) :
    orthogonalCompletion ε a₀ L =
      borderMatrix a₀ L (-ε • L) (1 - (1 + ε * a₀)⁻¹ • vecMulVec L L) := by
  rw [orthogonalCompletion_def, ringInverse_zmod_eq_inv_of_isUnit hu]

/-- Over a commutative ring, if `ε ^ 2 = 1`, `a₀ ^ 2 + L ⬝ᵥ L = 1`, and `1 + ε * a₀` is a unit,
then `orthogonalCompletion ε a₀ L` lies in `orthogonalGroup (Fin (m + 1)) R`. -/
theorem orthogonalCompletion_mem_orthogonalGroup {m : ℕ} {R : Type*} [CommRing R] {ε a₀ : R}
    {L : Fin m → R} (hε : ε ^ 2 = 1) (hL : a₀ ^ 2 + L ⬝ᵥ L = 1) (hu : IsUnit (1 + ε * a₀)) :
    orthogonalCompletion ε a₀ L ∈ orthogonalGroup (Fin (m + 1)) R := by
  let r : R := Ring.inverse (1 + ε * a₀)
  have hru : r * (1 + ε * a₀) = 1 := Ring.inverse_mul_cancel _ hu
  have hdot : L ⬝ᵥ L = 1 - a₀ ^ 2 := eq_sub_of_add_eq' hL
  have hfac : 1 - a₀ ^ 2 = (1 + ε * a₀) * (1 - ε * a₀) := by
    calc
      1 - a₀ ^ 2 = 1 - ε ^ 2 * a₀ ^ 2 := by rw [hε, one_mul]
      _ = (1 + ε * a₀) * (1 - ε * a₀) := by ring
  have hmul_dot : r * (L ⬝ᵥ L) = 1 - ε * a₀ := by
    rw [hdot, hfac, ← mul_assoc, hru, one_mul]
  rw [orthogonalCompletion_def, borderMatrix_mem_orthogonalGroup_iff]
  refine ⟨?_, ?_, ?_⟩
  · calc
      a₀ ^ 2 + (-ε • L) ⬝ᵥ (-ε • L) = a₀ ^ 2 + ε ^ 2 * (L ⬝ᵥ L) := by
          simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
          ring
      _ = 1 := by rw [hε, one_mul, hL]
  · have hsm : (-ε • L) ᵥ* (1 - r • vecMulVec L L) = (-ε + ε * r * (L ⬝ᵥ L)) • L := by
      rw [vecMul_sub, vecMul_one, vecMul_smul, vecMul_vecMulVec, smul_dotProduct, smul_eq_mul]
      module
    rw [hsm, ← add_smul, mul_assoc, hmul_dot]
    have hcoeff : a₀ + (-ε + ε * (1 - ε * a₀)) = 0 := by
      calc
        a₀ + (-ε + ε * (1 - ε * a₀)) = a₀ - ε ^ 2 * a₀ := by ring
        _ = 0 := by rw [hε, one_mul, sub_self]
    rw [hcoeff, zero_smul]
  · rw [show (1 - r • vecMulVec L L) = 1 + (-r) • vecMulVec L L by rw [sub_eq_add_neg, neg_smul]]
    rw [vecMulVec_add_sq_one_add_smul hL (-r)]
    have hcoeff : 1 + 2 * (-r) + (1 - a₀ ^ 2) * (-r) ^ 2 = 0 := by
      calc
        1 + 2 * (-r) + (1 - a₀ ^ 2) * (-r) ^ 2 = 1 - 2 * r + r * (r * (1 - a₀ ^ 2)) := by ring
        _ = 1 - 2 * r + r * (1 - ε * a₀) := by rw [← hdot, hmul_dot]
        _ = 1 - r * (1 + ε * a₀) := by ring
        _ = 0 := by rw [hru, sub_self]
    rw [hcoeff, zero_smul, add_zero]

/-- `Matrix.orthogonalCompletion` has orthogonal rows whenever `ε ^ 2 = 1`,
`a₀ ^ 2 + L ⬝ᵥ L = 1`, and `IsUnit (1 + ε * a₀)`. -/
theorem orthogonalCompletion_hasOrthogonalRows {m : ℕ} {R : Type*} [CommRing R] {ε a₀ : R}
    {L : Fin m → R} (hε : ε ^ 2 = 1) (hL : a₀ ^ 2 + L ⬝ᵥ L = 1) (hu : IsUnit (1 + ε * a₀)) :
    (orthogonalCompletion ε a₀ L).HasOrthogonalRows := by
  intro i₁ i₂ hne
  have hmem := orthogonalCompletion_mem_orthogonalGroup hε hL hu
  have hmul := (mem_orthogonalGroup_iff (Fin (m + 1)) R).mp hmem
  calc
    orthogonalCompletion ε a₀ L i₁ ⬝ᵥ orthogonalCompletion ε a₀ L i₂
      = (orthogonalCompletion ε a₀ L * (orthogonalCompletion ε a₀ L)ᵀ) i₁ i₂ := rfl
    _ = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i₁ i₂ := by rw [hmul]
    _ = 0 := one_apply_ne hne

/-- `Matrix.orthogonalCompletion` has orthogonal columns whenever `ε ^ 2 = 1`,
`a₀ ^ 2 + L ⬝ᵥ L = 1`, and `IsUnit (1 + ε * a₀)`. -/
theorem orthogonalCompletion_hasOrthogonalCols {m : ℕ} {R : Type*} [CommRing R] {ε a₀ : R}
    {L : Fin m → R} (hε : ε ^ 2 = 1) (hL : a₀ ^ 2 + L ⬝ᵥ L = 1) (hu : IsUnit (1 + ε * a₀)) :
    (orthogonalCompletion ε a₀ L).HasOrthogonalCols := by
  intro j₁ j₂ hne
  have hmem := orthogonalCompletion_mem_orthogonalGroup hε hL hu
  have hmul := (mem_orthogonalGroup_iff' (Fin (m + 1)) R).mp hmem
  calc
    (orthogonalCompletion ε a₀ L)ᵀ j₁ ⬝ᵥ (orthogonalCompletion ε a₀ L)ᵀ j₂
      = ((orthogonalCompletion ε a₀ L)ᵀ * orthogonalCompletion ε a₀ L) j₁ j₂ := rfl
    _ = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) j₁ j₂ := by rw [hmul]
    _ = 0 := one_apply_ne hne

/-- Determinant of the lower-right block `1 - Ring.inverse (1 + a₀) • vecMulVec L L` when
`a₀ ^ 2 + L ⬝ᵥ L = 1` and `IsUnit (1 + a₀)`. -/
theorem det_one_sub_completionBlock {m : ℕ} {R : Type*} [CommRing R] {a₀ : R} {L : Fin m → R}
    (hL : a₀ ^ 2 + L ⬝ᵥ L = 1) (hu : IsUnit (1 + a₀)) :
    (1 - Ring.inverse (1 + a₀) • vecMulVec L L).det = a₀ := by
  rw [← vecMulVec_smul, TauCeti.det_one_sub_vecMulVec, smul_dotProduct, smul_eq_mul,
    eq_sub_of_add_eq' hL, show 1 - a₀ ^ 2 = (1 + a₀) * (1 - a₀) by ring, ← mul_assoc,
    Ring.inverse_mul_cancel _ hu, one_mul, sub_sub_cancel]

/-- Action of `1 - Ring.inverse (1 + a₀) • vecMulVec L L` on `L`: it scales `L` by `a₀`. -/
theorem completionBlock_mulVec_self {m : ℕ} {R : Type*} [CommRing R] {a₀ : R} {L : Fin m → R}
    (hL : a₀ ^ 2 + L ⬝ᵥ L = 1) (hu : IsUnit (1 + a₀)) :
    (1 - Ring.inverse (1 + a₀) • vecMulVec L L) *ᵥ L = a₀ • L := by
  have hmul : Ring.inverse (1 + a₀) * (L ⬝ᵥ L) = 1 - a₀ := by
    rw [eq_sub_of_add_eq' hL, show 1 - a₀ ^ 2 = (1 + a₀) * (1 - a₀) by ring, ← mul_assoc,
      Ring.inverse_mul_cancel _ hu, one_mul]
  rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul, hmul]
  module

/-- Over a commutative ring with `a₀ ^ 2 + L ⬝ᵥ L = 1` and `IsUnit (1 + a₀)`, the lower-right
block `1 - Ring.inverse (1 + a₀) • vecMulVec L L` is a unit if and only if `a₀` is a unit. -/
theorem isUnit_completionBlock_iff {m : ℕ} {R : Type*} [CommRing R] {a₀ : R} {L : Fin m → R}
    (hL : a₀ ^ 2 + L ⬝ᵥ L = 1) (hu : IsUnit (1 + a₀)) :
    IsUnit (1 - Ring.inverse (1 + a₀) • vecMulVec L L) ↔ IsUnit a₀ := by
  rw [Matrix.isUnit_iff_isUnit_det, det_one_sub_completionBlock hL hu]

section GeneralSolution

variable {m : ℕ} {K : Type*} [Field K]

private lemma isUnit_completionBlock_field {a₀ : K} {L : Fin m → K} (ha₀ : a₀ ≠ 0)
    (h1a₀ : 1 + a₀ ≠ 0) (hL : a₀ ^ 2 + L ⬝ᵥ L = 1) :
    IsUnit (1 - (1 + a₀)⁻¹ • vecMulVec L L) := by
  rw [← Ring.inverse_eq_inv, isUnit_completionBlock_iff hL (Ne.isUnit h1a₀)]
  exact Ne.isUnit ha₀

/-- In the general orthogonal-completion parametrization over a field, `-a₀ • (M *ᵥ (A₁⁻¹ *ᵥ L))`
simplifies to `-(M *ᵥ L)`, where `A₁ = 1 - (1 + a₀)⁻¹ • vecMulVec L L`. -/
theorem neg_smul_mulVec_inv_completionBlock {a₀ : K} {L : Fin m → K} (M : Matrix (Fin m) (Fin m) K)
    (ha₀ : a₀ ≠ 0) (h1a₀ : 1 + a₀ ≠ 0) (hL : a₀ ^ 2 + L ⬝ᵥ L = 1) :
    -a₀ • (M *ᵥ ((1 - (1 + a₀)⁻¹ • vecMulVec L L)⁻¹ *ᵥ L)) = -(M *ᵥ L) := by
  have hA1 : (1 - (1 + a₀)⁻¹ • vecMulVec L L) *ᵥ L = a₀ • L := by
    simpa only [Ring.inverse_eq_inv] using completionBlock_mulVec_self hL (Ne.isUnit h1a₀)
  have hdet : IsUnit (1 - (1 + a₀)⁻¹ • vecMulVec L L).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_completionBlock_field ha₀ h1a₀ hL)
  have hinvL : a₀ • ((1 - (1 + a₀)⁻¹ • vecMulVec L L)⁻¹ *ᵥ L) = L := by
    calc
      a₀ • ((1 - (1 + a₀)⁻¹ • vecMulVec L L)⁻¹ *ᵥ L)
        = (1 - (1 + a₀)⁻¹ • vecMulVec L L)⁻¹ *ᵥ (a₀ • L) := (mulVec_smul _ _ _).symm
      _ = (1 - (1 + a₀)⁻¹ • vecMulVec L L)⁻¹ *ᵥ
            ((1 - (1 + a₀)⁻¹ • vecMulVec L L) *ᵥ L) := by rw [hA1]
      _ = L := by rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  rw [neg_smul, ← mulVec_smul, hinvL]

/-- A bordered matrix parametrized by `M` via `A₁ = 1 - (1 + a₀)⁻¹ • vecMulVec L L` is
orthogonal over a field if and only if `M` is orthogonal. -/
theorem borderMatrix_general_mem_orthogonalGroup_iff {a₀ : K} {L : Fin m → K}
    (M : Matrix (Fin m) (Fin m) K) (ha₀ : a₀ ≠ 0) (h1a₀ : 1 + a₀ ≠ 0)
    (hL : a₀ ^ 2 + L ⬝ᵥ L = 1) :
    borderMatrix a₀ L (-a₀ • (M *ᵥ ((1 - (1 + a₀)⁻¹ • vecMulVec L L)⁻¹ *ᵥ L)))
        (M * (1 - (1 + a₀)⁻¹ • vecMulVec L L)) ∈ orthogonalGroup (Fin (m + 1)) K ↔
      M ∈ orthogonalGroup (Fin m) K := by
  rw [neg_smul_mulVec_inv_completionBlock M ha₀ h1a₀ hL]
  have hmul :
      borderMatrix a₀ L (-(M *ᵥ L)) (M * (1 - (1 + a₀)⁻¹ • vecMulVec L L)) =
        borderMatrix 1 0 0 M * orthogonalCompletion 1 a₀ L := by
    rw [orthogonalCompletion_eq_inv, one_mul, borderMatrix_mul]
    simp only [one_mul, zero_dotProduct, add_zero, one_smul, zero_vecMul, smul_zero,
      neg_smul, mulVec_neg, zero_vecMulVec, zero_add]
  have hU1 : orthogonalCompletion (1 : K) a₀ L ∈ orthogonalGroup (Fin (m + 1)) K :=
    orthogonalCompletion_mem_orthogonalGroup (one_pow 2) hL (by simpa using Ne.isUnit h1a₀)
  have hMiff : borderMatrix (1 : K) 0 0 M ∈ orthogonalGroup (Fin (m + 1)) K ↔
      M ∈ orthogonalGroup (Fin m) K := by
    rw [borderMatrix_mem_orthogonalGroup_iff]
    simp [mem_orthogonalGroup_iff']
  rw [hmul, ← hMiff]
  constructor
  · intro hprod
    have hU1T : (orthogonalCompletion (1 : K) a₀ L)ᵀ ∈ orthogonalGroup (Fin (m + 1)) K := by
      rw [mem_orthogonalGroup_iff, transpose_transpose]
      exact (mem_orthogonalGroup_iff' (Fin (m + 1)) K).mp hU1
    have hmul_id :
        (borderMatrix (1 : K) 0 0 M * orthogonalCompletion 1 a₀ L) *
          (orthogonalCompletion (1 : K) a₀ L)ᵀ = borderMatrix (1 : K) 0 0 M := by
      rw [Matrix.mul_assoc, (mem_orthogonalGroup_iff (Fin (m + 1)) K).mp hU1, Matrix.mul_one]
    rw [← hmul_id]
    exact (orthogonalGroup (Fin (m + 1)) K).mul_mem hprod hU1T
  · intro hM
    exact (orthogonalGroup (Fin (m + 1)) K).mul_mem hM hU1

/-- General orthogonal-completion parametrization over a field: a bordered matrix with first row
`(a₀, L)` is orthogonal if and only if it arises from an orthogonal matrix
`M ∈ orthogonalGroup (Fin m) K` via `A₁ = 1 - (1 + a₀)⁻¹ • vecMulVec L L`. -/
theorem borderMatrix_mem_orthogonalGroup_iff_exists_general {a₀ : K} {L V : Fin m → K}
    {A : Matrix (Fin m) (Fin m) K} (ha₀ : a₀ ≠ 0) (h1a₀ : 1 + a₀ ≠ 0)
    (hL : a₀ ^ 2 + L ⬝ᵥ L = 1) :
    borderMatrix a₀ L V A ∈ orthogonalGroup (Fin (m + 1)) K ↔
      ∃ M ∈ orthogonalGroup (Fin m) K,
        borderMatrix a₀ L V A =
          borderMatrix a₀ L (-a₀ • (M *ᵥ ((1 - (1 + a₀)⁻¹ • vecMulVec L L)⁻¹ *ᵥ L)))
            (M * (1 - (1 + a₀)⁻¹ • vecMulVec L L)) := by
  constructor
  · intro hU
    obtain ⟨_, he2, he3⟩ := (borderMatrix_mem_orthogonalGroup_iff a₀ L V A).mp hU
    let A₁ : Matrix (Fin m) (Fin m) K := 1 - (1 + a₀)⁻¹ • vecMulVec L L
    have hU1 : orthogonalCompletion (1 : K) a₀ L ∈ orthogonalGroup (Fin (m + 1)) K :=
      orthogonalCompletion_mem_orthogonalGroup (one_pow 2) hL (by simpa using Ne.isUnit h1a₀)
    have hA₁e3 : vecMulVec L L + A₁ᵀ * A₁ = 1 := by
      have hU1' := hU1
      rw [orthogonalCompletion_eq_inv, one_mul, borderMatrix_mem_orthogonalGroup_iff] at hU1'
      exact hU1'.2.2
    have hA₁unit : IsUnit A₁ := isUnit_completionBlock_field ha₀ h1a₀ hL
    obtain ⟨M, hM, hAeq⟩ :=
      exists_orthogonal_mul_eq_of_vecMulVec_add_transpose_mul_eq_one he3 hA₁e3 hA₁unit
    have hA₁T : A₁ᵀ = A₁ := by
      simp only [A₁, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]
    have hdetA₁ : IsUnit A₁.det := (Matrix.isUnit_iff_isUnit_det _).mp hA₁unit
    have hMTV : Mᵀ *ᵥ V = -a₀ • (A₁⁻¹ *ᵥ L) := by
      have he2' : A₁ᵀ *ᵥ (Mᵀ *ᵥ V) = -(a₀ • L) := by
        rw [mulVec_mulVec, ← transpose_mul, ← hAeq, mulVec_transpose]
        exact eq_neg_of_add_eq_zero_right he2
      rw [hA₁T] at he2'
      calc
        Mᵀ *ᵥ V = A₁⁻¹ *ᵥ (A₁ *ᵥ (Mᵀ *ᵥ V)) := by
            rw [mulVec_mulVec, nonsing_inv_mul _ hdetA₁, one_mulVec]
        _ = A₁⁻¹ *ᵥ (-(a₀ • L)) := by rw [he2']
        _ = -a₀ • (A₁⁻¹ *ᵥ L) := by rw [mulVec_neg, mulVec_smul, neg_smul]
    have hVeq : V = -a₀ • (M *ᵥ (A₁⁻¹ *ᵥ L)) := by
      calc
        V = M *ᵥ (Mᵀ *ᵥ V) := by
            rw [mulVec_mulVec, (mem_orthogonalGroup_iff (Fin m) K).mp hM, one_mulVec]
        _ = -a₀ • (M *ᵥ (A₁⁻¹ *ᵥ L)) := by rw [hMTV, mulVec_smul]
    refine ⟨M, hM, ?_⟩
    rw [borderMatrix_ext_iff]
    exact ⟨rfl, rfl, hVeq, hAeq⟩
  · rintro ⟨M, hM, heq⟩
    rw [heq]
    exact (borderMatrix_general_mem_orthogonalGroup_iff M ha₀ h1a₀ hL).mpr hM

end GeneralSolution

section Iterated

/-- Iterated completion `diag(1, M) * orthogonalCompletion ε a₀ L`, valid over any commutative
ring without requiring `IsUnit a₀`. -/
noncomputable def iteratedCompletion {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin m) (Fin m) R) (ε a₀ : R) (L : Fin m → R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  borderMatrix 1 0 0 M * orthogonalCompletion ε a₀ L

/-- Definitional expansion of `Matrix.iteratedCompletion`. -/
theorem iteratedCompletion_def {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin m) (Fin m) R) (ε a₀ : R) (L : Fin m → R) :
    iteratedCompletion M ε a₀ L = borderMatrix 1 0 0 M * orthogonalCompletion ε a₀ L :=
  rfl

/-- Explicit block-bordered formula for `Matrix.iteratedCompletion`. -/
theorem iteratedCompletion_eq_borderMatrix {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin m) (Fin m) R) (ε a₀ : R) (L : Fin m → R) :
    iteratedCompletion M ε a₀ L =
      borderMatrix a₀ L (-ε • (M *ᵥ L)) (M * (1 - Ring.inverse (1 + ε * a₀) • vecMulVec L L)) := by
  rw [iteratedCompletion_def, orthogonalCompletion_def, borderMatrix_mul]
  simp only [one_mul, zero_dotProduct, add_zero, one_smul, zero_vecMul, smul_zero,
    neg_smul, mulVec_neg, mulVec_smul, zero_vecMulVec, zero_add]

/-- Over any commutative ring, `Matrix.iteratedCompletion` produces an orthogonal matrix whenever
`M` is orthogonal, `ε ^ 2 = 1`, `a₀ ^ 2 + L ⬝ᵥ L = 1`, and `1 + ε * a₀` is a unit, without
requiring `IsUnit a₀`. -/
theorem iteratedCompletion_mem_orthogonalGroup {m : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin m) (Fin m) R} {ε a₀ : R} {L : Fin m → R}
    (hM : M ∈ orthogonalGroup (Fin m) R) (hε : ε ^ 2 = 1) (hL : a₀ ^ 2 + L ⬝ᵥ L = 1)
    (hu : IsUnit (1 + ε * a₀)) :
    iteratedCompletion M ε a₀ L ∈ orthogonalGroup (Fin (m + 1)) R := by
  have hdiag : borderMatrix (1 : R) 0 0 M ∈ orthogonalGroup (Fin (m + 1)) R := by
    rw [borderMatrix_mem_orthogonalGroup_iff]
    simpa using (mem_orthogonalGroup_iff' (Fin m) R).mp hM
  rw [iteratedCompletion_def]
  exact (orthogonalGroup (Fin (m + 1)) R).mul_mem hdiag
    (orthogonalCompletion_mem_orthogonalGroup hε hL hu)

end Iterated

end Completion

section Stereographic

/-- First coordinate `a₀ = (1 - ∑ b_j^2) / (1 + ∑ b_j^2)` of the stereographic parametrization
over a commutative ring. -/
noncomputable def stereoA0 {m : ℕ} {R : Type*} [CommRing R] (b : Fin m → R) : R :=
  (1 - ∑ j, b j ^ 2) * Ring.inverse (1 + ∑ j, b j ^ 2)

/-- Definitional expansion of `Matrix.stereoA0`. -/
theorem stereoA0_def {m : ℕ} {R : Type*} [CommRing R] (b : Fin m → R) :
    stereoA0 b = (1 - ∑ j, b j ^ 2) * Ring.inverse (1 + ∑ j, b j ^ 2) :=
  rfl

/-- Remaining coordinates `a_k = (2 * b_k) / (1 + ∑ b_j^2)` of the stereographic parametrization
over a commutative ring. -/
noncomputable def stereoVec {m : ℕ} {R : Type*} [CommRing R] (b : Fin m → R) : Fin m → R :=
  fun j ↦ (2 * b j) * Ring.inverse (1 + ∑ k, b k ^ 2)

/-- Definitional expansion of `Matrix.stereoVec`. -/
theorem stereoVec_def {m : ℕ} {R : Type*} [CommRing R] (b : Fin m → R) :
    stereoVec b = fun j ↦ (2 * b j) * Ring.inverse (1 + ∑ k, b k ^ 2) :=
  rfl

@[simp, grind =]
theorem stereoVec_apply {m : ℕ} {R : Type*} [CommRing R] (b : Fin m → R) (j : Fin m) :
    stereoVec b j = (2 * b j) * Ring.inverse (1 + ∑ k, b k ^ 2) :=
  rfl

/-- Over a field, `Matrix.stereoA0` simplifies to ordinary division. -/
theorem stereoA0_eq_div {m : ℕ} {K : Type*} [Field K] (b : Fin m → K) :
    stereoA0 b = (1 - ∑ j, b j ^ 2) / (1 + ∑ j, b j ^ 2) := by
  rw [stereoA0_def, Ring.inverse_eq_inv, div_eq_mul_inv]

/-- Over a field, `Matrix.stereoVec` simplifies entrywise to ordinary division. -/
theorem stereoVec_apply_eq_div {m : ℕ} {K : Type*} [Field K] (b : Fin m → K) (j : Fin m) :
    stereoVec b j = (2 * b j) / (1 + ∑ k, b k ^ 2) := by
  rw [stereoVec_apply, Ring.inverse_eq_inv, div_eq_mul_inv]

/-- Over `ZMod n`, when `1 + ∑ j, b j ^ 2` is a unit, `Matrix.stereoA0` uses `(·)⁻¹`. -/
theorem stereoA0_zmod_eq_mul_inv {m n : ℕ} (b : Fin m → ZMod n)
    (hd : IsUnit (1 + ∑ j, b j ^ 2)) :
    stereoA0 b = (1 - ∑ j, b j ^ 2) * (1 + ∑ j, b j ^ 2)⁻¹ := by
  rw [stereoA0_def, ringInverse_zmod_eq_inv_of_isUnit hd]

/-- Over `ZMod n`, when `1 + ∑ j, b j ^ 2` is a unit, `Matrix.stereoVec` uses `(·)⁻¹`. -/
theorem stereoVec_zmod_apply_eq_mul_inv {m n : ℕ} (b : Fin m → ZMod n)
    (hd : IsUnit (1 + ∑ j, b j ^ 2)) (j : Fin m) :
    stereoVec b j = (2 * b j) * (1 + ∑ k, b k ^ 2)⁻¹ := by
  rw [stereoVec_apply, ringInverse_zmod_eq_inv_of_isUnit hd]

/-- The stereographic vector `(stereoA0 b, stereoVec b)` satisfies the unit-norm identity
`(stereoA0 b) ^ 2 + stereoVec b ⬝ᵥ stereoVec b = 1` whenever `1 + ∑ j, b j ^ 2` is a unit. -/
theorem stereoA0_sq_add_dotProduct_stereoVec {m : ℕ} {R : Type*} [CommRing R] (b : Fin m → R)
    (hd : IsUnit (1 + ∑ j, b j ^ 2)) :
    stereoA0 b ^ 2 + stereoVec b ⬝ᵥ stereoVec b = 1 := by
  let s : R := ∑ j, b j ^ 2
  let r : R := Ring.inverse (1 + s)
  have hdr : (1 + s) * r = 1 := Ring.mul_inverse_cancel _ hd
  have hsum : ∑ j : Fin m, (2 * b j * r) * (2 * b j * r) = 4 * s * r ^ 2 := by
    calc
      ∑ j : Fin m, (2 * b j * r) * (2 * b j * r)
        = ∑ j : Fin m, (4 * r ^ 2) * b j ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
      _ = (4 * r ^ 2) * s := by rw [← Finset.mul_sum]
      _ = 4 * s * r ^ 2 := by ring
  calc
    stereoA0 b ^ 2 + stereoVec b ⬝ᵥ stereoVec b
      = ((1 - s) * r) ^ 2 + 4 * s * r ^ 2 := by
          rw [stereoA0_def]
          simp only [dotProduct, stereoVec_apply]
          rw [hsum]
    _ = ((1 + s) * r) ^ 2 := by ring
    _ = 1 := by rw [hdr, one_pow]

/-- If `2` and `1 + ∑ j, b j ^ 2` are units in `R`, then `1 + stereoA0 b` is a unit. -/
theorem isUnit_one_add_stereoA0 {m : ℕ} {R : Type*} [CommRing R] (b : Fin m → R)
    (h2 : IsUnit (2 : R)) (hd : IsUnit (1 + ∑ j, b j ^ 2)) :
    IsUnit (1 + stereoA0 b) := by
  let s : R := ∑ j, b j ^ 2
  let r : R := Ring.inverse (1 + s)
  have hdr : (1 + s) * r = 1 := Ring.mul_inverse_cancel _ hd
  have heq : 1 + stereoA0 b = 2 * r := by
    calc
      1 + stereoA0 b = (1 + s) * r + (1 - s) * r := by rw [hdr, stereoA0_def]
      _ = 2 * r := by ring
  rw [heq]
  exact h2.mul hd.ringInverse

/-- When `2` and `1 + ∑ j, b j ^ 2` are units, `orthogonalCompletion 1 (stereoA0 b) (stereoVec b)`
is orthogonal. -/
theorem orthogonalCompletion_stereo_one_mem_orthogonalGroup {m : ℕ} {R : Type*} [CommRing R]
    (b : Fin m → R) (h2 : IsUnit (2 : R)) (hd : IsUnit (1 + ∑ j, b j ^ 2)) :
    orthogonalCompletion 1 (stereoA0 b) (stereoVec b) ∈ orthogonalGroup (Fin (m + 1)) R :=
  orthogonalCompletion_mem_orthogonalGroup (one_pow 2)
    (stereoA0_sq_add_dotProduct_stereoVec b hd)
    (by simpa only [one_mul] using isUnit_one_add_stereoA0 b h2 hd)

/-- If `2 * ∑ j, b j ^ 2` and `1 + ∑ j, b j ^ 2` are units in `R`, then `1 - stereoA0 b` is a
unit. -/
theorem isUnit_one_sub_stereoA0 {m : ℕ} {R : Type*} [CommRing R] (b : Fin m → R)
    (h2s : IsUnit (2 * ∑ j, b j ^ 2)) (hd : IsUnit (1 + ∑ j, b j ^ 2)) :
    IsUnit (1 - stereoA0 b) := by
  let s : R := ∑ j, b j ^ 2
  let r : R := Ring.inverse (1 + s)
  have hdr : (1 + s) * r = 1 := Ring.mul_inverse_cancel _ hd
  have heq : 1 - stereoA0 b = (2 * s) * r := by
    calc
      1 - stereoA0 b = (1 + s) * r - (1 - s) * r := by rw [hdr, stereoA0_def]
      _ = (2 * s) * r := by ring
  rw [heq]
  exact h2s.mul hd.ringInverse

/-- When `2 * ∑ j, b j ^ 2` and `1 + ∑ j, b j ^ 2` are units,
`orthogonalCompletion (-1) (stereoA0 b) (stereoVec b)` is orthogonal. -/
theorem orthogonalCompletion_stereo_neg_one_mem_orthogonalGroup {m : ℕ} {R : Type*} [CommRing R]
    (b : Fin m → R) (h2s : IsUnit (2 * ∑ j, b j ^ 2)) (hd : IsUnit (1 + ∑ j, b j ^ 2)) :
    orthogonalCompletion (-1) (stereoA0 b) (stereoVec b) ∈ orthogonalGroup (Fin (m + 1)) R :=
  orthogonalCompletion_mem_orthogonalGroup (neg_one_sq)
    (stereoA0_sq_add_dotProduct_stereoVec b hd)
    (by
      simpa only [neg_one_mul, ← sub_eq_add_neg] using isUnit_one_sub_stereoA0 b h2s hd)

end Stereographic

end Papers.arxiv_2609_14782
