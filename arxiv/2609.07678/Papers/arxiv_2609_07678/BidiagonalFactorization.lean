module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amílcar Branquinho, Juan E. F. Díaz, Ana
   Foulquié-Moreno, Manuel Mañas, "Piñeiro mixed orthogonal polynomials and bidiagonal
   factorization", arXiv:2609.07678, https://arxiv.org/abs/2609.07678. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07678.GaussBorelBidiagonal
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral
public import TauCeti.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.Algebra.Polynomial.Roots

/-!
# Shift Matrices, Christoffel Perturbations, and Bidiagonal Factorizations

Formalization under standard Lean axioms of Subsections 3.4–3.5 and Section 4 of Branquinho,
Díaz, Foulquié-Moreno, and Mañas, *"Piñeiro mixed orthogonal polynomials and bidiagonal
factorization"* (`arXiv:2609.07678`). In 0-based indexing matching `semiAscProd` and
`semiDescProd`, `leftBidiagFactor L_L k` (`0 ≤ k < p`) represents `L_{k+1}` and
`rightBidiagFactor U_R k` (`0 ≤ k < q`) represents `U_{k+1}`.

## Main declarations

* `shiftMatrix`, `blockShiftMatrix`, `momentMatrix_hankel_symm`, `recurrenceMatrix`,
  `recurrenceMatrix_eq_right`, `recurrenceMatrix_isPQBanded`, `recurrenceMatrix_mul_stepPolyBEval`,
  `stepPolyAEval_mul_recurrenceMatrix`: shift matrices, Hankel symmetry, `(p, q)`-bandedness of
  `T`, and right/left eigenvalue equations.
* `christoffelMatrix`, `christoffelMatrix_pow_apply`, `christoffelMatrix_pow_self`,
  `signedMomentMatrix`, `leftChristoffelSignedMeasure`, `rightChristoffelSignedMeasure`,
  `leftChristoffelSignedMeasure_p_eq_rightChristoffelSignedMeasure_q`,
  `signedMomentMatrix_leftChristoffelSignedMeasure`,
  `signedMomentMatrix_rightChristoffelSignedMeasure`, `leftChristoffelMomentMatrix`,
  `rightChristoffelMomentMatrix`, `leftChristoffelMomentMatrix_eq`,
  `rightChristoffelMomentMatrix_eq`: Christoffel matrix `𝔛_{[r]}(x)`, signed Christoffel measure
  perturbations on general `Δ ⊆ ℝ`, and perturbed moments.
* `leftBidiagFactor`, `rightBidiagFactor`, `leftBidiagFactor_isUnitLowerBidiagonal`,
  `rightBidiagFactor_isUnitSuperUpperBidiagonal`, `leftChristoffel_factorization`,
  `rightChristoffel_factorization`, `recurrenceMatrix_bidiagonal_factorization`,
  `leftBidiagFactor_subdiag_eq_leadingCoeff_div`, `rightBidiagFactor_diag_eq_leadingCoeff_div`,
  `leftPerturbedRecurrence_darboux`, `rightPerturbedRecurrence_darboux`: bidiagonal factorization
  `T = L_1 ⋯ L_p U_q ⋯ U_1`, ratio formulas, and Darboux transformations.

## Source correspondence

* Subsection 3.4 (lines 1094–1131, `\label{eq:banded_recurrence_matrix}`): Section 1 declarations.
* Subsection 3.5 (lines 1132–1180, `\label{eq:Christoffel}`): Section 2 declarations.
* Section 4 (lines 1181–1394, Proposition 4.1 `\label{eq:left_Christoffel}` and
  `\label{eq:right_Christoffel}`, Theorem 4.2 `\label{eq:T_L_bidiagonal}`, Corollary 4.3,
  Corollary 4.4 `\label{coro}`, Proposition 4.5): Section 3 declarations.

-/

@[expose] public section

open scoped ENNReal Matrix Polynomial
open ContinuousLinearMap MeasureTheory Polynomial

namespace Papers.arxiv_2609_07678

/-! ### 1. Shift matrices, Hankel symmetry, and banded recurrence matrix -/

section RecurrenceMatrix

private theorem isSemiRowFinite_of_unitSuperUpperBidiag {R : Type*} [Zero R] [One R]
    {U : Matrix ℕ ℕ R} (hU : IsUnitSuperUpperBidiagonal U) : IsSemiRowFinite U :=
  (IsPQBanded.isSemiRowFinite (p := 0) (q := 1)) fun i j hij ↦ by
    rcases hij with h | h <;> exact hU.2 i j (by omega) (by omega)

private theorem semiMul_eq_semiUpperInv_of_gaussBorel {M L U : Matrix ℕ ℕ ℝ}
    (hL : IsSemiLowerUnitriangular L) (hGB : M = semiMul (semiLowerInv L) (semiUpperInv U)) :
    semiMul L M = semiUpperInv U := by
  rw [hGB, ← semiMul_assoc_of_row _ hL.isSemiRowFinite
    (semiLowerInv_isSemiLowerUnitriangular L).isSemiRowFinite, semiMul_semiLowerInv hL, one_semiMul]

private theorem semiMul_eq_semiLowerInv_of_gaussBorel {M L U : Matrix ℕ ℕ ℝ}
    (hU : IsSemiNonsingUpper U) (hGB : M = semiMul (semiLowerInv L) (semiUpperInv U)) :
    semiMul M U = semiLowerInv L := by
  rw [hGB, semiMul_assoc_of_col _ (semiUpperInv_isSemiNonsingUpper hU).isSemiColFinite
    hU.isSemiColFinite, semiUpperInv_semiMul hU, semiMul_one]

/-- Standard semi-infinite upper shift matrix `Λ` with entries `Λ_{i, j} = δ_{i + 1, j}`. -/
def shiftMatrix (R : Type*) [Zero R] [One R] : Matrix ℕ ℕ R :=
  Matrix.of fun i j ↦ if j = i + 1 then 1 else 0

/-- Unfolding definition of `shiftMatrix`. -/
theorem shiftMatrix_def (R : Type*) [Zero R] [One R] :
    shiftMatrix R = Matrix.of fun i j ↦ if j = i + 1 then 1 else 0 := rfl

/-- Entrywise evaluation of `shiftMatrix`. -/
@[simp, grind =] theorem shiftMatrix_apply (R : Type*) [Zero R] [One R] (i j : ℕ) :
    shiftMatrix R i j = if j = i + 1 then 1 else 0 := rfl

/-- Semi-infinite `r`-step block shift matrix `Λ_{[r]}` with `(Λ_{[r]})_{i, j} = δ_{i + r, j}`. -/
def blockShiftMatrix (R : Type*) [Zero R] [One R] (r : ℕ) : Matrix ℕ ℕ R :=
  Matrix.of fun i j ↦ if j = i + r then 1 else 0

/-- Unfolding definition of `blockShiftMatrix`. -/
theorem blockShiftMatrix_def (R : Type*) [Zero R] [One R] (r : ℕ) :
    blockShiftMatrix R r = Matrix.of fun i j ↦ if j = i + r then 1 else 0 := rfl

/-- Entrywise evaluation of `blockShiftMatrix`. -/
@[simp, grind =] theorem blockShiftMatrix_apply (R : Type*) [Zero R] [One R] (r i j : ℕ) :
    blockShiftMatrix R r i j = if j = i + r then 1 else 0 := rfl

/-- The `0`-step block shift matrix is the semi-infinite identity matrix. -/
@[simp] theorem blockShiftMatrix_zero (R : Type*) [Zero R] [One R] : blockShiftMatrix R 0 = 1 := by
  ext i j; simp [blockShiftMatrix, Matrix.one_apply, eq_comm]

/-- The `1`-step block shift matrix coincides with `shiftMatrix`. -/
theorem blockShiftMatrix_one (R : Type*) [Zero R] [One R] :
    blockShiftMatrix R 1 = shiftMatrix R := rfl

/-- Every block shift matrix is row-finite. -/
theorem blockShiftMatrix_isSemiRowFinite (R : Type*) [Zero R] [One R] (r : ℕ) :
    IsSemiRowFinite (blockShiftMatrix R r) := fun i ↦
  ({i + r} : Finset ℕ).finite_toSet.subset fun j hj ↦ by
    simp only [Finset.coe_singleton, Set.mem_singleton_iff]
    by_contra h; exact hj (by simp [blockShiftMatrix, h])

/-- Every block shift matrix is column-finite. -/
theorem blockShiftMatrix_isSemiColFinite (R : Type*) [Zero R] [One R] (r : ℕ) :
    IsSemiColFinite (blockShiftMatrix R r) := fun j ↦
  (Finset.range (j + 1)).finite_toSet.subset fun i hi ↦ Finset.mem_coe.mpr <|
    Finset.mem_range.mpr <| by
      by_contra h; exact hi (by simp [blockShiftMatrix, show j ≠ i + r by omega])

private theorem blockShiftMatrix_transpose_isSemiColFinite (R : Type*) [Zero R] [One R] (r : ℕ) :
    IsSemiColFinite (blockShiftMatrix R r)ᵀ := fun j ↦ blockShiftMatrix_isSemiRowFinite R r j

/-- The block shift matrix `Λ_{[r]}` is `(0, r)`-banded. -/
theorem blockShiftMatrix_isPQBanded (R : Type*) [Zero R] [One R] (r : ℕ) :
    IsPQBanded 0 r (blockShiftMatrix R r) := fun i j hij ↦ by
  have hne : j ≠ i + r := by rcases hij with h | h <;> omega
  simp [blockShiftMatrix_apply, hne]

/-- The transposed block shift matrix `Λ_{[r]}^⊤` is `(r, 0)`-banded. -/
theorem blockShiftMatrix_transpose_isPQBanded (R : Type*) [Zero R] [One R] (r : ℕ) :
    IsPQBanded r 0 (blockShiftMatrix R r)ᵀ := fun i j hij ↦ by
  have hne : i ≠ j + r := by rcases hij with h | h <;> omega
  simp [Matrix.transpose_apply, blockShiftMatrix_apply, hne]

/-- Semigroup law `Λ_{[a]} Λ_{[b]} = Λ_{[a + b]}` for block shift matrices. -/
theorem blockShiftMatrix_add {R : Type*} [Semiring R] (a b : ℕ) :
    semiMul (blockShiftMatrix R a) (blockShiftMatrix R b) = blockShiftMatrix R (a + b) := by
  ext i j
  rw [semiMul_apply_eq_sum_finset_left i j (s := {i + a}) (fun k hk ↦ by
    simp only [Finset.mem_singleton]; by_contra h; exact hk (by simp [blockShiftMatrix, h]))]
  simp [blockShiftMatrix, Nat.add_assoc]

private theorem blockShiftMatrix_transpose_add {R : Type*} [CommSemiring R] (a b : ℕ) :
    semiMul (blockShiftMatrix R a)ᵀ (blockShiftMatrix R b)ᵀ = (blockShiftMatrix R (a + b))ᵀ := by
  rw [← semiMul_transpose, blockShiftMatrix_add, Nat.add_comm]

/-- Power identity `Λ_{[r]} = Λ^r` as the `r`-fold semi-infinite product of `shiftMatrix R`. -/
theorem blockShiftMatrix_eq_semiAscProd_shift {R : Type*} [Semiring R] (r : ℕ) :
    blockShiftMatrix R r = semiAscProd (fun _ ↦ shiftMatrix R) 0 r := by
  induction r with
  | zero => simp [blockShiftMatrix_zero]
  | succ r ih => rw [semiAscProd_succ, ← ih]; exact (blockShiftMatrix_add r 1).symm

/-- Action `Λ_{[r]} X_{[r]}(x) = x X_{[r]}(x)` of `blockShiftMatrix` on `monomialBlockMatrix`. -/
theorem blockShiftMatrix_mul_monomialBlockMatrix {r : ℕ} (hr : 0 < r) (x : ℝ) :
    semiMul (blockShiftMatrix ℝ r) (monomialBlockMatrix r x) = x • monomialBlockMatrix r x := by
  ext i j
  rw [semiMul_apply_eq_sum_finset_left i j (s := {i + r}) (fun k hk ↦ by
    simp only [Finset.mem_singleton]; by_contra h; exact hk (by simp [blockShiftMatrix, h]))]
  simp only [Finset.sum_singleton, blockShiftMatrix_apply, ↓reduceIte, one_mul,
    Matrix.smul_apply, smul_eq_mul, monomialBlockMatrix_apply, Nat.add_mod_right,
    Nat.add_div_right i hr]
  split_ifs
  · rw [pow_succ']
  · rw [mul_zero]

/-- Right action `X_{[r]}(x)^⊤ Λ_{[r]}^⊤ = x X_{[r]}(x)^⊤` on the transposed monomial matrix. -/
theorem monomialBlockMatrix_transpose_mul_blockShiftMatrix_transpose {r : ℕ} (hr : 0 < r) (x : ℝ) :
    semiMul (monomialBlockMatrix r x)ᵀ (blockShiftMatrix ℝ r)ᵀ =
      x • (monomialBlockMatrix r x)ᵀ := by
  rw [← semiMul_transpose, blockShiftMatrix_mul_monomialBlockMatrix hr x, Matrix.transpose_smul]

private theorem semiMul_blockShiftMatrix_left_apply {R : Type*} [Semiring R]
    (M : Matrix ℕ ℕ R) (r i j : ℕ) : semiMul (blockShiftMatrix R r) M i j = M (i + r) j := by
  rw [semiMul_apply_eq_sum_finset_left i j (s := {i + r}) (fun k hk ↦ by
    simp only [Finset.mem_singleton]; by_contra h; exact hk (by simp [blockShiftMatrix, h]))]
  simp [blockShiftMatrix]

private theorem semiMul_blockShiftMatrix_transpose_right_apply {R : Type*} [Semiring R]
    (M : Matrix ℕ ℕ R) (r i j : ℕ) : semiMul M (blockShiftMatrix R r)ᵀ i j = M i (j + r) := by
  rw [semiMul_apply_eq_sum_finset_right i j (s := {j + r}) (fun k hk ↦ by
    simp only [Finset.mem_singleton]; by_contra h; exact hk (by simp [blockShiftMatrix, h]))]
  simp [blockShiftMatrix]

/-- Hankel-type shift symmetry of the mixed moment matrix: `Λ_{[q]} 𝓜 = 𝓜 Λ_{[p]}^⊤`. -/
theorem momentMatrix_hankel_symm {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) :
    semiMul (blockShiftMatrix ℝ q) (momentMatrix Δ μ hq hp) =
      semiMul (momentMatrix Δ μ hq hp) (blockShiftMatrix ℝ p)ᵀ := by
  ext i j
  rw [semiMul_blockShiftMatrix_left_apply, semiMul_blockShiftMatrix_transpose_right_apply,
    momentMatrix_apply, momentMatrix_apply]
  simp only [Nat.add_mod_right, Nat.add_div_right _ hq, Nat.add_div_right _ hp]
  rw [Nat.add_right_comm (i / q) 1 (j / p), Nat.add_assoc]

/-- Semi-infinite recurrence matrix `T := mathscrL Λ_{[q]} mathscrL⁻¹`. -/
noncomputable def recurrenceMatrix (L : Matrix ℕ ℕ ℝ) (q : ℕ) : Matrix ℕ ℕ ℝ :=
  semiMul (semiMul L (blockShiftMatrix ℝ q)) (semiLowerInv L)

/-- Unfolding definition of `recurrenceMatrix`. -/
theorem recurrenceMatrix_def (L : Matrix ℕ ℕ ℝ) (q : ℕ) :
    recurrenceMatrix L q = semiMul (semiMul L (blockShiftMatrix ℝ q)) (semiLowerInv L) := rfl

/-- Entrywise evaluation of `recurrenceMatrix`. -/
@[simp, grind =] theorem recurrenceMatrix_apply (L : Matrix ℕ ℕ ℝ) (q i j : ℕ) :
    recurrenceMatrix L q i j =
      semiMul (semiMul L (blockShiftMatrix ℝ q)) (semiLowerInv L) i j := rfl

private theorem semiMul_lower_blockShift_eq_zero {R : Type*} [Semiring R]
    {L : Matrix ℕ ℕ R} (hL : IsSemiLowerTriangular L) (q i j : ℕ) (hij : i + q < j) :
    semiMul L (blockShiftMatrix R q) i j = 0 := by
  rw [semiMul_apply_of_isSemiLowerTriangular_left hL]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [Finset.mem_range] at hm; simp [blockShiftMatrix_apply, show j ≠ m + q by omega]

/-- Unit `q`-th superdiagonal normalization `T_{n, n + q} = 1` of `recurrenceMatrix L q`. -/
theorem recurrenceMatrix_superdiag_eq_one {L : Matrix ℕ ℕ ℝ} (hL : IsSemiLowerUnitriangular L)
    (q n : ℕ) : recurrenceMatrix L q n (n + q) = 1 := by
  have hLinv := semiLowerInv_isSemiLowerUnitriangular L
  rw [recurrenceMatrix_def, semiMul_apply_eq_sum_finset_left n (n + q)
    (s := Finset.range (n + q + 1)) (fun k hk ↦ Finset.mem_range.mpr <| by
      by_contra h; exact hk (semiMul_lower_blockShift_eq_zero hL.1 q n k (by omega))),
    Finset.sum_range_succ, Finset.sum_eq_zero (fun k hk ↦ by
      rw [hLinv.1 k (n + q) (Finset.mem_range.mp hk), mul_zero]), zero_add, hLinv.2 (n + q),
    mul_one, semiMul_apply_of_isSemiLowerTriangular_left hL.1, Finset.sum_range_succ,
    Finset.sum_eq_zero (fun m hm ↦ by
      rw [Finset.mem_range] at hm; simp [blockShiftMatrix_apply, show n ≠ m by omega]),
    zero_add, hL.2 n]
  simp [blockShiftMatrix_apply]

/-- Intertwining identity `T = mathscrL Λ_{[q]} mathscrL⁻¹ = mathscrU⁻¹ Λ_{[p]}^⊤ mathscrU`. -/
theorem recurrenceMatrix_eq_right {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) {L U : Matrix ℕ ℕ ℝ}
    (hL : IsSemiLowerUnitriangular L) (hU : IsSemiNonsingUpper U)
    (hGB : momentMatrix Δ μ hq hp = semiMul (semiLowerInv L) (semiUpperInv U)) :
    recurrenceMatrix L q = semiMul (semiMul (semiUpperInv U) (blockShiftMatrix ℝ p)ᵀ) U := by
  have hLq := hL.isSemiRowFinite.semiMul (blockShiftMatrix_isSemiRowFinite ℝ q)
  rw [recurrenceMatrix_def, ← semiMul_eq_semiLowerInv_of_gaussBorel hU hGB,
    ← semiMul_assoc_of_row_col _ hLq hU.isSemiColFinite,
    semiMul_assoc_of_row _ hL.isSemiRowFinite (blockShiftMatrix_isSemiRowFinite ℝ q),
    momentMatrix_hankel_symm hq hp Δ μ,
    ← semiMul_assoc_of_row_col _ hL.isSemiRowFinite
      (blockShiftMatrix_transpose_isSemiColFinite ℝ p),
    semiMul_eq_semiUpperInv_of_gaussBorel hL hGB]

/-- The recurrence matrix `T` of a `(q × p)` matrix of measures is `(p, q)`-banded. -/
theorem recurrenceMatrix_isPQBanded {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) {L U : Matrix ℕ ℕ ℝ}
    (hL : IsSemiLowerUnitriangular L) (hU : IsSemiNonsingUpper U)
    (hGB : momentMatrix Δ μ hq hp = semiMul (semiLowerInv L) (semiUpperInv U)) :
    IsPQBanded p q (recurrenceMatrix L q) := by
  have hLinv := semiLowerInv_isSemiLowerUnitriangular L
  have hUinv := semiUpperInv_isSemiNonsingUpper hU
  intro i j hij
  rcases hij with hsub | hsup
  · rw [recurrenceMatrix_eq_right hq hp Δ μ hL hU hGB,
      semiMul_apply_of_isSemiUpperTriangular_right hU.1]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [semiMul_blockShiftMatrix_transpose_right_apply, hUinv.1 i (k + p) (by omega), zero_mul]
  · rw [recurrenceMatrix_def, semiMul_apply_eq_sum_finset_left i j
      (s := Finset.range (i + q + 1)) (fun k hk ↦ Finset.mem_range.mpr <| by
        by_contra h; exact hk (semiMul_lower_blockShift_eq_zero hL.1 q i k (by omega)))]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk; rw [hLinv.1 k j (by omega), mul_zero]

/-- Right eigenvalue recurrence equation `T B(x) = x B(x)` for `B(x) = mathscrL X_{[q]}(x)`. -/
theorem recurrenceMatrix_mul_stepPolyBEval {q : ℕ} (hq : 0 < q)
    {L : Matrix ℕ ℕ ℝ} (hL : IsSemiLowerUnitriangular L) (x : ℝ) :
    semiMul (recurrenceMatrix L q) (stepPolyBEval L q x) = x • stepPolyBEval L q x := by
  have hLinv := semiLowerInv_isSemiLowerUnitriangular L
  have hLambda := blockShiftMatrix_isSemiRowFinite ℝ q
  rw [recurrenceMatrix_def, stepPolyBEval_def,
    semiMul_assoc_of_row _ (hL.isSemiRowFinite.semiMul hLambda) hLinv.isSemiRowFinite,
    ← semiMul_assoc_of_row _ hLinv.isSemiRowFinite hL.isSemiRowFinite,
    semiLowerInv_semiMul hL, one_semiMul, semiMul_assoc_of_row _ hL.isSemiRowFinite hLambda,
    blockShiftMatrix_mul_monomialBlockMatrix hq x]
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, semiMul_apply_of_isSemiLowerTriangular_left hL.1,
    semiMul_apply_of_isSemiLowerTriangular_left hL.1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Matrix.smul_apply, smul_eq_mul]; ring

/-- Left eigenvalue recurrence equation `A(x) T = x A(x)` for `A(x) = X_{[p]}^⊤(x) mathscrU`. -/
theorem stepPolyAEval_mul_recurrenceMatrix {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) {L U : Matrix ℕ ℕ ℝ}
    (hL : IsSemiLowerUnitriangular L) (hU : IsSemiNonsingUpper U)
    (hGB : momentMatrix Δ μ hq hp = semiMul (semiLowerInv L) (semiUpperInv U)) (x : ℝ) :
    semiMul (stepPolyAEval U p x) (recurrenceMatrix L q) = x • stepPolyAEval U p x := by
  have hUinv := semiUpperInv_isSemiNonsingUpper hU
  have hLambda := blockShiftMatrix_transpose_isSemiColFinite ℝ p
  rw [recurrenceMatrix_eq_right hq hp Δ μ hL hU hGB, stepPolyAEval_def,
    ← semiMul_assoc_of_col _ (hUinv.isSemiColFinite.semiMul hLambda) hU.isSemiColFinite,
    semiMul_assoc_of_col _ hU.isSemiColFinite (hUinv.isSemiColFinite.semiMul hLambda),
    ← semiMul_assoc_of_col U hUinv.isSemiColFinite hLambda, semiMul_semiUpperInv hU, one_semiMul,
    monomialBlockMatrix_transpose_mul_blockShiftMatrix_transpose hp x]
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, semiMul_apply_of_isSemiUpperTriangular_right hU.1,
    semiMul_apply_of_isSemiUpperTriangular_right hU.1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Matrix.smul_apply, smul_eq_mul]; ring

end RecurrenceMatrix

/-! ### 2. Elementary Christoffel perturbations -/

section ChristoffelPerturbations

/-- Elementary `r × r` polynomial Christoffel shift matrix `𝔛_{[r]}(x)`. -/
def christoffelMatrix (r : ℕ) (x : ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ if i.1 + 1 = j.1 then 1 else if i.1 + 1 = r ∧ j.1 = 0 then x else 0

/-- Unfolding definition of `christoffelMatrix`. -/
theorem christoffelMatrix_def (r : ℕ) (x : ℝ) : christoffelMatrix r x = Matrix.of fun i j ↦
    if i.1 + 1 = j.1 then 1 else if i.1 + 1 = r ∧ j.1 = 0 then x else 0 := rfl

/-- Entrywise evaluation of `christoffelMatrix`. -/
@[simp, grind =] theorem christoffelMatrix_apply {r : ℕ} (x : ℝ) (i j : Fin r) :
    christoffelMatrix r x i j =
      if i.1 + 1 = j.1 then 1 else if i.1 + 1 = r ∧ j.1 = 0 then x else 0 := rfl

/-- Entry formula for powers `𝔛_{[r]}(x)^k` when `k ≤ r`: entry `(i, j)` is `1` if
`i + k = j`, `x` if `i + k = j + r`, and `0` otherwise. -/
theorem christoffelMatrix_pow_apply {r : ℕ} (hr : 0 < r) (x : ℝ) :
    ∀ k ≤ r, ∀ i j : Fin r, ((christoffelMatrix r x) ^ k) i j =
      if i.1 + k = j.1 then 1 else if i.1 + k = j.1 + r then x else 0 := by
  intro k hk
  induction k with
  | zero =>
    intro i j; have hi := i.2; have hj := j.2
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Fin.val_ne_of_ne hij, show i.1 ≠ j.1 + r by omega]
  | succ k ih =>
    have hk_le : k ≤ r := by omega
    intro i j; have hi := i.2; have hj := j.2
    rw [pow_succ, Matrix.mul_apply, ← Nat.add_assoc]
    have ihk := ih hk_le i
    rcases lt_trichotomy (i.1 + k + 1) r with hlt | heq_r | hgt
    · have hik : i.1 + k < r := by omega
      rw [Finset.sum_eq_single ⟨i.1 + k, hik⟩]
      · rw [ihk ⟨i.1 + k, hik⟩, christoffelMatrix_apply]
        simp [show ¬ i.1 + k + 1 = r by omega, show ¬ i.1 + k + 1 = j.1 + r by omega]
      · intro m _ hm; have hm_lt := m.2; rw [ihk m]
        simp [show i.1 + k ≠ m.1 from fun h ↦ hm (Fin.ext h.symm), show i.1 + k ≠ m.1 + r by omega]
      · simp
    · have hik : i.1 + k < r := by omega
      rw [Finset.sum_eq_single ⟨i.1 + k, hik⟩]
      · rw [ihk ⟨i.1 + k, hik⟩, christoffelMatrix_apply]
        by_cases hj0 : j.1 = 0
        · simp [heq_r, hj0, show ¬ r = 0 by omega]
        · simp [heq_r, hj0, show ¬ r = j.1 by omega]
      · intro m _ hm; have hm_lt := m.2; rw [ihk m]
        simp [show i.1 + k ≠ m.1 from fun h ↦ hm (Fin.ext h.symm), show i.1 + k ≠ m.1 + r by omega]
      · simp
    · have hd_lt : i.1 + k - r < r := by omega
      rw [Finset.sum_eq_single ⟨i.1 + k - r, hd_lt⟩]
      · rw [ihk ⟨i.1 + k - r, hd_lt⟩, christoffelMatrix_apply]
        have hne1 : ¬ i.1 + k = i.1 + k - r := by omega
        have h2 : (if i.1 + k = (i.1 + k - r) + r then x else 0) = x := by
          split_ifs with h
          · rfl
          · omega
        have hnr : ¬ (i.1 + k - r) + 1 = r := by omega
        have hnj : ¬ i.1 + k + 1 = j.1 := by omega
        simp only [hne1, ↓reduceIte, h2]
        by_cases hdj : (i.1 + k - r) + 1 = j.1
        · simp [hdj, hr.ne', show i.1 + k + 1 = j.1 + r by omega]
        · simp [hdj, hnr, hnj, show ¬ i.1 + k + 1 = j.1 + r by omega]
      · intro m _ hm
        have hm_lt := m.2; rw [ihk m]
        have hne1 : i.1 + k ≠ m.1 := by omega
        have hne2 : i.1 + k ≠ m.1 + r := fun heq ↦ hm (Fin.ext (by dsimp only; omega))
        simp [hne1, hne2]
      · simp

/-- Matrix power identity `𝔛_{[r]}(x)^r = x I_r` for `0 < r`. -/
theorem christoffelMatrix_pow_self {r : ℕ} (hr : 0 < r) (x : ℝ) :
    (christoffelMatrix r x) ^ r = x • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  ext i j
  have hi := i.2; have hj := j.2
  rw [christoffelMatrix_pow_apply hr x r le_rfl i j, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply]
  have hne1 : ¬ i.1 + r = j.1 := by omega
  by_cases hij : i = j
  · subst hij; simp [hr.ne']
  · simp [hij, Fin.val_ne_of_ne hij, hne1]

/-- Quotient-remainder decomposition `𝔛_{[r]}(x)^k = x^{k / r} • 𝔛_{[r]}(x)^{k % r}` for all
`k : ℕ` and `0 < r`. -/
theorem christoffelMatrix_pow_eq_smul_mod {r : ℕ} (hr : 0 < r) (x : ℝ) (k : ℕ) :
    (christoffelMatrix r x) ^ k = (x ^ (k / r)) • ((christoffelMatrix r x) ^ (k % r)) := by
  conv_lhs => rw [(Nat.div_add_mod k r).symm]
  rw [pow_add, pow_mul, christoffelMatrix_pow_self hr x, smul_pow, one_pow, smul_mul_assoc,
    one_mul]

/-- Intertwining identity `X_{[r]}(x) 𝔛_{[r]}(x) = Λ X_{[r]}(x)` in entrywise form for `0 < r`. -/
theorem monomialBlockMatrix_mul_christoffelMatrix {r : ℕ} (hr : 0 < r) (x : ℝ) (i : ℕ)
    (b : Fin r) : (∑ a : Fin r, monomialBlockMatrix r x i a.1 * christoffelMatrix r x a b) =
      monomialBlockMatrix r x (i + 1) b.1 := by
  have himod : i % r < r := Nat.mod_lt i hr; have hidiv := Nat.div_add_mod i r; have hb := b.2
  rw [Finset.sum_eq_single ⟨i % r, himod⟩]
  · simp only [monomialBlockMatrix_apply, himod, true_and, ↓reduceIte, christoffelMatrix_apply, hb]
    rcases lt_or_ge (i % r + 1) r with hlt | hge
    · have hi1 : i + 1 = (i / r) * r + (i % r + 1) := by
        calc i + 1 = r * (i / r) + i % r + 1 := by omega
          _ = (i / r) * r + (i % r + 1) := by ring
      rw [show (i + 1) % r = i % r + 1 by
            rw [hi1, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hlt],
          show (i + 1) / r = i / r by
            rw [hi1, mul_comm (i / r) r, Nat.mul_add_div hr, Nat.div_eq_of_lt hlt, add_zero]]
      simp only [show ¬ i % r + 1 = r by omega, false_and, ↓reduceIte]; split_ifs <;> simp
    · have hir : i % r + 1 = r := by omega
      have hi1 : i + 1 = (i / r + 1) * r := by
        calc i + 1 = r * (i / r) + (i % r + 1) := by omega
          _ = (i / r + 1) * r := by rw [hir]; ring
      rw [show (i + 1) % r = 0 by rw [hi1, Nat.mul_mod_left],
        show (i + 1) / r = i / r + 1 by rw [hi1, Nat.mul_div_left _ hr], hir]
      simp only [show ¬ r = b.1 by omega, true_and, ↓reduceIte]
      by_cases hb0 : b.1 = 0
      · simp [hb0, pow_succ]
      · simp [hb0, Ne.symm hb0]
  · intro a _ ha
    simp [monomialBlockMatrix_apply, show i % r ≠ a.1 from fun heq ↦ ha (Fin.ext heq.symm)]
  · simp

/-- Iterated intertwining identity `X_{[r]}(x) 𝔛_{[r]}(x)^k = Λ^k X_{[r]}(x)` for `0 < r`. -/
theorem monomialBlockMatrix_mul_christoffelMatrix_pow {r : ℕ} (hr : 0 < r) (x : ℝ) :
    ∀ k i : ℕ, ∀ b : Fin r,
      (∑ a : Fin r, monomialBlockMatrix r x i a.1 * ((christoffelMatrix r x) ^ k) a b) =
        monomialBlockMatrix r x (i + k) b.1 := by
  intro k; induction k with
  | zero =>
    intro i b; simp only [pow_zero, Matrix.one_apply, Nat.add_zero]; rw [Finset.sum_eq_single b]
    · simp
    · intro a _ ha; simp [ha]
    · simp
  | succ k ih =>
    intro i b
    calc
      ∑ a : Fin r, monomialBlockMatrix r x i a.1 * ((christoffelMatrix r x) ^ (k + 1)) a b
        = ∑ c : Fin r, (∑ a : Fin r, monomialBlockMatrix r x i a.1 *
            ((christoffelMatrix r x) ^ k) a c) * christoffelMatrix r x c b := by
          simp_rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ c : Fin r, monomialBlockMatrix r x (i + k) c.1 * christoffelMatrix r x c b :=
          Finset.sum_congr rfl fun c _ ↦ by rw [ih i c]
      _ = monomialBlockMatrix r x (i + (k + 1)) b.1 := by
          rw [← Nat.add_assoc]; exact monomialBlockMatrix_mul_christoffelMatrix hr x (i + k) b

/-- Semi-infinite moment matrix `𝓜(σ)` of a `q × p` matrix of signed measures `σ` on `Δ ⊆ ℝ`. -/
noncomputable def signedMomentMatrix {q p : ℕ} (Δ : Set ℝ) (σ : Fin q → Fin p → SignedMeasure ℝ)
    (hq : 0 < q) (hp : 0 < p) : Matrix ℕ ℕ ℝ :=
  Matrix.of fun i j ↦
    ∫ᵛ x in Δ, x ^ (i / q + j / p) ∂[mul ℝ ℝ; σ ⟨i % q, Nat.mod_lt i hq⟩ ⟨j % p, Nat.mod_lt j hp⟩]

theorem signedMomentMatrix_def {q p : ℕ} (Δ : Set ℝ) (σ : Fin q → Fin p → SignedMeasure ℝ)
    (hq : 0 < q) (hp : 0 < p) : signedMomentMatrix Δ σ hq hp = Matrix.of fun i j ↦
      ∫ᵛ x in Δ, x ^ (i / q + j / p)
        ∂[mul ℝ ℝ; σ ⟨i % q, Nat.mod_lt i hq⟩ ⟨j % p, Nat.mod_lt j hp⟩] := rfl

@[simp, grind =] theorem signedMomentMatrix_apply {q p : ℕ} (Δ : Set ℝ)
    (σ : Fin q → Fin p → SignedMeasure ℝ) (hq : 0 < q) (hp : 0 < p) (i j : ℕ) :
    signedMomentMatrix Δ σ hq hp i j = ∫ᵛ x in Δ, x ^ (i / q + j / p)
      ∂[mul ℝ ℝ; σ ⟨i % q, Nat.mod_lt i hq⟩ ⟨j % p, Nat.mod_lt j hp⟩] := rfl

/-- Left `k`-th signed Christoffel measure perturbation `dμ_L^{(k)} = dμ (𝔛_{[p]}^k)^⊤` on `Δ ⊆ ℝ`
(no nonnegativity restriction on `Δ`). -/
noncomputable def leftChristoffelSignedMeasure {q p : ℕ} (Δ : Set ℝ)
    (μ : Fin q → Fin p → Measure ℝ) (k : ℕ) (a : Fin q) (b : Fin p) : SignedMeasure ℝ :=
  ∑ c : Fin p, ((μ a c).restrict Δ).withDensityᵥ fun x ↦ ((christoffelMatrix p x) ^ k) b c

theorem leftChristoffelSignedMeasure_def {q p : ℕ} (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ)
    (k : ℕ) (a : Fin q) (b : Fin p) : leftChristoffelSignedMeasure Δ μ k a b =
      ∑ c : Fin p, ((μ a c).restrict Δ).withDensityᵥ fun x ↦
        ((christoffelMatrix p x) ^ k) b c := rfl

theorem leftChristoffelSignedMeasure_apply {q p : ℕ} (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ)
    (k : ℕ) (a : Fin q) (b : Fin p) : leftChristoffelSignedMeasure Δ μ k a b =
      ∑ c : Fin p, ((μ a c).restrict Δ).withDensityᵥ fun x ↦
        ((christoffelMatrix p x) ^ k) b c := rfl

/-- Right `k`-th signed Christoffel measure perturbation `dμ_R^{(k)} = 𝔛_{[q]}^k dμ` on `Δ ⊆ ℝ`
(no nonnegativity restriction on `Δ`). -/
noncomputable def rightChristoffelSignedMeasure {q p : ℕ} (Δ : Set ℝ)
    (μ : Fin q → Fin p → Measure ℝ) (k : ℕ) (a : Fin q) (b : Fin p) : SignedMeasure ℝ :=
  ∑ c : Fin q, ((μ c b).restrict Δ).withDensityᵥ fun x ↦ ((christoffelMatrix q x) ^ k) a c

theorem rightChristoffelSignedMeasure_def {q p : ℕ} (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ)
    (k : ℕ) (a : Fin q) (b : Fin p) : rightChristoffelSignedMeasure Δ μ k a b =
      ∑ c : Fin q, ((μ c b).restrict Δ).withDensityᵥ fun x ↦
        ((christoffelMatrix q x) ^ k) a c := rfl

theorem rightChristoffelSignedMeasure_apply {q p : ℕ} (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ)
    (k : ℕ) (a : Fin q) (b : Fin p) : rightChristoffelSignedMeasure Δ μ k a b =
      ∑ c : Fin q, ((μ c b).restrict Δ).withDensityᵥ fun x ↦
        ((christoffelMatrix q x) ^ k) a c := rfl

@[simp] theorem leftChristoffelSignedMeasure_zero {q p : ℕ} (Δ : Set ℝ)
    (μ : Fin q → Fin p → Measure ℝ) (a : Fin q) (b : Fin p) :
    leftChristoffelSignedMeasure Δ μ 0 a b = ((μ a b).restrict Δ).withDensityᵥ fun _ ↦ 1 := by
  rw [leftChristoffelSignedMeasure_apply, Finset.sum_eq_single b]
  · simp [pow_zero]
  · intro c _ hcb
    simp only [pow_zero, Matrix.one_apply, Ne.symm hcb, ↓reduceIte]
    exact withDensityᵥ_zero
  · simp

@[simp] theorem rightChristoffelSignedMeasure_zero {q p : ℕ} (Δ : Set ℝ)
    (μ : Fin q → Fin p → Measure ℝ) (a : Fin q) (b : Fin p) :
    rightChristoffelSignedMeasure Δ μ 0 a b = ((μ a b).restrict Δ).withDensityᵥ fun _ ↦ 1 := by
  rw [rightChristoffelSignedMeasure_apply, Finset.sum_eq_single a]
  · simp [pow_zero]
  · intro c _ hca
    simp only [pow_zero, Matrix.one_apply, Ne.symm hca, ↓reduceIte]
    exact withDensityᵥ_zero
  · simp

/-- Equality of full-period signed Christoffel perturbations `dμ_L^{(p)} = x dμ = dμ_R^{(q)}` on
any `Δ ⊆ ℝ` (including intervals intersecting `(-∞, 0)`). -/
theorem leftChristoffelSignedMeasure_p_eq_rightChristoffelSignedMeasure_q {q p : ℕ}
    (hq : 0 < q) (hp : 0 < p) (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) :
    leftChristoffelSignedMeasure Δ μ p = rightChristoffelSignedMeasure Δ μ q := by
  ext a b : 2
  have hl : leftChristoffelSignedMeasure Δ μ p a b = ((μ a b).restrict Δ).withDensityᵥ id := by
    rw [leftChristoffelSignedMeasure_apply, Finset.sum_eq_single b]
    · simp [christoffelMatrix_pow_self hp]; rfl
    · intro c _ hcb
      simp only [christoffelMatrix_pow_self hp, Matrix.smul_apply, Matrix.one_apply, Ne.symm hcb,
        ↓reduceIte, smul_zero]
      exact withDensityᵥ_zero
    · simp
  have hr : rightChristoffelSignedMeasure Δ μ q a b = ((μ a b).restrict Δ).withDensityᵥ id := by
    rw [rightChristoffelSignedMeasure_apply, Finset.sum_eq_single a]
    · simp [christoffelMatrix_pow_self hq]; rfl
    · intro c _ hca
      simp only [christoffelMatrix_pow_self hq, Matrix.smul_apply, Matrix.one_apply, Ne.symm hca,
        ↓reduceIte, smul_zero]
      exact withDensityᵥ_zero
    · simp
  rw [hl, hr]

/-- Moment matrix `𝓜_L^{(k)}` of the `k`-th left Christoffel perturbation `dμ (𝔛_{[p]}^k)^⊤`. -/
noncomputable def leftChristoffelMomentMatrix {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) (k : ℕ) : Matrix ℕ ℕ ℝ :=
  Matrix.of fun i j ↦ ∑ c : Fin p, ∫ x in Δ,
    x ^ (i / q + j / p) * ((christoffelMatrix p x) ^ k) ⟨j % p, Nat.mod_lt j hp⟩ c
      ∂(μ ⟨i % q, Nat.mod_lt i hq⟩ c)

/-- Unfolding definition of `leftChristoffelMomentMatrix`. -/
theorem leftChristoffelMomentMatrix_def {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) (k : ℕ) :
    leftChristoffelMomentMatrix hq hp Δ μ k = Matrix.of fun i j ↦ ∑ c : Fin p, ∫ x in Δ,
      x ^ (i / q + j / p) * ((christoffelMatrix p x) ^ k) ⟨j % p, Nat.mod_lt j hp⟩ c
        ∂(μ ⟨i % q, Nat.mod_lt i hq⟩ c) := rfl

/-- Entrywise evaluation of `leftChristoffelMomentMatrix`. -/
@[simp, grind =] theorem leftChristoffelMomentMatrix_apply {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) (k i j : ℕ) :
    leftChristoffelMomentMatrix hq hp Δ μ k i j = ∑ c : Fin p, ∫ x in Δ,
      x ^ (i / q + j / p) * ((christoffelMatrix p x) ^ k) ⟨j % p, Nat.mod_lt j hp⟩ c
        ∂(μ ⟨i % q, Nat.mod_lt i hq⟩ c) := rfl

/-- Moment matrix `𝓜_R^{(k)}` of the `k`-th right Christoffel perturbation `𝔛_{[q]}^k dμ`. -/
noncomputable def rightChristoffelMomentMatrix {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) (k : ℕ) : Matrix ℕ ℕ ℝ :=
  Matrix.of fun i j ↦ ∑ c : Fin q, ∫ x in Δ,
    ((christoffelMatrix q x) ^ k) ⟨i % q, Nat.mod_lt i hq⟩ c * x ^ (i / q + j / p)
      ∂(μ c ⟨j % p, Nat.mod_lt j hp⟩)

/-- Unfolding definition of `rightChristoffelMomentMatrix`. -/
theorem rightChristoffelMomentMatrix_def {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) (k : ℕ) :
    rightChristoffelMomentMatrix hq hp Δ μ k = Matrix.of fun i j ↦ ∑ c : Fin q, ∫ x in Δ,
      ((christoffelMatrix q x) ^ k) ⟨i % q, Nat.mod_lt i hq⟩ c * x ^ (i / q + j / p)
        ∂(μ c ⟨j % p, Nat.mod_lt j hp⟩) := rfl

/-- Entrywise evaluation of `rightChristoffelMomentMatrix`. -/
@[simp, grind =] theorem rightChristoffelMomentMatrix_apply {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) (k i j : ℕ) :
    rightChristoffelMomentMatrix hq hp Δ μ k i j = ∑ c : Fin q, ∫ x in Δ,
      ((christoffelMatrix q x) ^ k) ⟨i % q, Nat.mod_lt i hq⟩ c * x ^ (i / q + j / p)
        ∂(μ c ⟨j % p, Nat.mod_lt j hp⟩) := rfl

private theorem integrableOn_pow_mul_christoffelMatrix_pow {r : ℕ}
    {Δ : Set ℝ} {ν : Measure ℝ} (hInt : ∀ m : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ m) Δ ν)
    (s k : ℕ) (i j : Fin r) :
    IntegrableOn (fun x : ℝ ↦ x ^ s * ((christoffelMatrix r x) ^ k) i j) Δ ν := by
  have hr : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i
  have heq : (fun x : ℝ ↦ x ^ s * ((christoffelMatrix r x) ^ k) i j) =
      if i.1 + k % r = j.1 then fun x ↦ x ^ (s + k / r)
      else if i.1 + k % r = j.1 + r then fun x ↦ x ^ (s + (k / r + 1)) else fun _ ↦ 0 := by
    ext x
    rw [christoffelMatrix_pow_eq_smul_mod hr x k, Matrix.smul_apply, smul_eq_mul,
      christoffelMatrix_pow_apply hr x (k % r) (le_of_lt (Nat.mod_lt k hr)) i j]
    split_ifs
    · simp [pow_add]
    · dsimp only; rw [pow_add, pow_succ]
    · simp
  rw [heq]; split_ifs <;> first | exact hInt _ | exact integrableOn_zero

private theorem integrableOn_christoffelMatrix_pow {r : ℕ}
    {Δ : Set ℝ} {ν : Measure ℝ} (hInt : ∀ m : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ m) Δ ν)
    (k : ℕ) (i j : Fin r) :
    IntegrableOn (fun x : ℝ ↦ ((christoffelMatrix r x) ^ k) i j) Δ ν := by
  simpa using integrableOn_pow_mul_christoffelMatrix_pow hInt 0 k i j

private theorem vectorMeasure_restrict_finsetSum {ι : Type*} (s : Finset ι)
    (σ : ι → SignedMeasure ℝ) (Δ : Set ℝ) :
    (∑ c ∈ s, σ c).restrict Δ = ∑ c ∈ s, (σ c).restrict Δ :=
  map_sum (VectorMeasure.restrictGm Δ) σ s

private theorem withDensityᵥ_restrict_self {ν : Measure ℝ} {Δ : Set ℝ} (hΔ : MeasurableSet Δ)
    {g : ℝ → ℝ} (hg : IntegrableOn g Δ ν) :
    ((ν.restrict Δ).withDensityᵥ g).restrict Δ = (ν.restrict Δ).withDensityᵥ g := by
  ext s hs
  rw [VectorMeasure.restrict_apply _ hΔ hs, withDensityᵥ_apply hg (hs.inter hΔ),
    withDensityᵥ_apply hg hs, Measure.restrict_restrict (hs.inter hΔ),
    Measure.restrict_restrict hs, Set.inter_assoc, Set.inter_self]

private theorem setIntegral_pow_finsetSum_christoffelSigned {r : ℕ} {Δ : Set ℝ}
    (hΔ_meas : MeasurableSet Δ) (ν : Fin r → Measure ℝ)
    (hInt : ∀ (c : Fin r) (m : ℕ), IntegrableOn (fun x : ℝ ↦ x ^ m) Δ (ν c))
    (s k : ℕ) (u : Fin r) :
    ∫ᵛ x in Δ, x ^ s ∂[mul ℝ ℝ; ∑ c : Fin r, ((ν c).restrict Δ).withDensityᵥ fun x ↦
        ((christoffelMatrix r x) ^ k) u c] =
      ∑ c : Fin r, ∫ x in Δ, x ^ s * ((christoffelMatrix r x) ^ k) u c ∂(ν c) := by
  have hg_int : ∀ c : Fin r,
      IntegrableOn (fun x : ℝ ↦ ((christoffelMatrix r x) ^ k) u c) Δ (ν c) :=
    fun c ↦ integrableOn_christoffelMatrix_pow (hInt c) k u c
  have hv_int : ∀ c : Fin r,
      (((ν c).restrict Δ).withDensityᵥ fun x ↦
        ((christoffelMatrix r x) ^ k) u c).Integrable (fun x : ℝ ↦ x ^ s) := fun c ↦ by
    rw [VectorMeasure.Integrable, Measure.variation_withDensityᵥ (hg_int c),
      integrable_withDensity_iff_integrable_smul₀'
        (hg_int c).aestronglyMeasurable.eNorm (ae_of_all _ fun _ ↦ eNorm_lt_top)]
    simp only [toReal_eNorm]
    have hprod : Integrable (fun x : ℝ ↦ ‖x ^ s * ((christoffelMatrix r x) ^ k) u c‖)
        ((ν c).restrict Δ) :=
      (integrableOn_pow_mul_christoffelMatrix_pow (hInt c) s k u c).integrable.norm
    refine hprod.mono' ((hg_int c).aestronglyMeasurable.norm.smul
      (continuous_pow s).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    simp [norm_mul, mul_comm]
  change ∫ᵛ x, x ^ s ∂[mul ℝ ℝ; (∑ c : Fin r, ((ν c).restrict Δ).withDensityᵥ fun x ↦
      ((christoffelMatrix r x) ^ k) u c).restrict Δ] = _
  rw [vectorMeasure_restrict_finsetSum,
    Finset.sum_congr rfl fun c _ ↦ withDensityᵥ_restrict_self hΔ_meas (hg_int c),
    VectorMeasure.integral_finsetSum_vectorMeasure (fun c _ ↦ hv_int c)]
  exact Finset.sum_congr rfl fun c _ ↦ VectorMeasure.integral_mul_withDensityᵥ (hg_int c)

/-- On **any** measurable support `Δ ⊆ ℝ` (including intervals intersecting `(-∞, 0)`) with
integrable moments, the signed moment matrix of `leftChristoffelSignedMeasure Δ μ k` equals
`leftChristoffelMomentMatrix hq hp Δ μ k`. -/
theorem signedMomentMatrix_leftChristoffelSignedMeasure {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    {Δ : Set ℝ} (hΔ_meas : MeasurableSet Δ) (μ : Fin q → Fin p → Measure ℝ)
    (hInt : ∀ (a : Fin q) (b : Fin p) (r : ℕ), IntegrableOn (fun x : ℝ ↦ x ^ r) Δ (μ a b))
    (k : ℕ) :
    signedMomentMatrix Δ (leftChristoffelSignedMeasure Δ μ k) hq hp =
      leftChristoffelMomentMatrix hq hp Δ μ k := by
  ext i j
  exact setIntegral_pow_finsetSum_christoffelSigned hΔ_meas
    (fun c ↦ μ ⟨i % q, Nat.mod_lt i hq⟩ c) (fun c ↦ hInt _ c) (i / q + j / p) k
    ⟨j % p, Nat.mod_lt j hp⟩

/-- On **any** measurable support `Δ ⊆ ℝ` (including intervals intersecting `(-∞, 0)`) with
integrable moments, the signed moment matrix of `rightChristoffelSignedMeasure Δ μ k` equals
`rightChristoffelMomentMatrix hq hp Δ μ k`. -/
theorem signedMomentMatrix_rightChristoffelSignedMeasure {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    {Δ : Set ℝ} (hΔ_meas : MeasurableSet Δ) (μ : Fin q → Fin p → Measure ℝ)
    (hInt : ∀ (a : Fin q) (b : Fin p) (r : ℕ), IntegrableOn (fun x : ℝ ↦ x ^ r) Δ (μ a b))
    (k : ℕ) :
    signedMomentMatrix Δ (rightChristoffelSignedMeasure Δ μ k) hq hp =
      rightChristoffelMomentMatrix hq hp Δ μ k := by
  ext i j
  rw [signedMomentMatrix_apply, rightChristoffelSignedMeasure_apply,
    setIntegral_pow_finsetSum_christoffelSigned hΔ_meas
      (fun c ↦ μ c ⟨j % p, Nat.mod_lt j hp⟩) (fun c ↦ hInt c _) (i / q + j / p) k
      ⟨i % q, Nat.mod_lt i hq⟩,
    rightChristoffelMomentMatrix_apply]
  exact Finset.sum_congr rfl fun c _ ↦ integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)

/-- Fundamental left Christoffel moment matrix identity: `𝓜_L^{(k)} = 𝓜(μ) (Λ^k)^⊤`. -/
theorem leftChristoffelMomentMatrix_eq {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) (k : ℕ) :
    leftChristoffelMomentMatrix hq hp Δ μ k =
      semiMul (momentMatrix Δ μ hq hp) (blockShiftMatrix ℝ k)ᵀ := by
  ext i j
  rw [leftChristoffelMomentMatrix_apply, semiMul_blockShiftMatrix_transpose_right_apply,
    momentMatrix_apply]
  let b : Fin p := ⟨j % p, Nat.mod_lt j hp⟩
  let c₀ : Fin p := ⟨(j + k) % p, Nat.mod_lt (j + k) hp⟩
  have hpoint : ∀ (c : Fin p) (x : ℝ),
      x ^ (j / p) * ((christoffelMatrix p x) ^ k) b c = monomialBlockMatrix p x (j + k) c.1 := by
    intro c x
    rw [← monomialBlockMatrix_mul_christoffelMatrix_pow hp x k j c, Finset.sum_eq_single b]
    · simp [b, monomialBlockMatrix_apply, Nat.mod_lt j hp]
    · intro β _ hβ
      simp [monomialBlockMatrix_apply, show j % p ≠ β.1 from fun heq ↦ hβ (Fin.ext heq.symm)]
    · simp
  rw [Finset.sum_eq_single c₀]
  · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [pow_add, mul_assoc, hpoint c₀ x]
    simp [c₀, monomialBlockMatrix_apply, Nat.mod_lt (j + k) hp, pow_add]
  · intro c _ hc
    have hne : (j + k) % p ≠ c.1 := fun heq ↦ hc (Fin.ext heq.symm)
    have hzero : (fun x : ℝ ↦ x ^ (i / q + j / p) * ((christoffelMatrix p x) ^ k) b c) =
        fun _ ↦ 0 := by
      ext x; rw [pow_add, mul_assoc, hpoint c x]; simp [monomialBlockMatrix_apply, hne]
    rw [hzero, integral_zero]
  · simp

/-- Fundamental right Christoffel moment matrix identity: `𝓜_R^{(k)} = Λ^k 𝓜(μ)`. -/
theorem rightChristoffelMomentMatrix_eq {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) (k : ℕ) :
    rightChristoffelMomentMatrix hq hp Δ μ k =
      semiMul (blockShiftMatrix ℝ k) (momentMatrix Δ μ hq hp) := by
  ext i j
  rw [rightChristoffelMomentMatrix_apply, semiMul_blockShiftMatrix_left_apply, momentMatrix_apply]
  let a : Fin q := ⟨i % q, Nat.mod_lt i hq⟩
  let c₀ : Fin q := ⟨(i + k) % q, Nat.mod_lt (i + k) hq⟩
  have hpoint : ∀ (c : Fin q) (x : ℝ),
      x ^ (i / q) * ((christoffelMatrix q x) ^ k) a c = monomialBlockMatrix q x (i + k) c.1 := by
    intro c x
    rw [← monomialBlockMatrix_mul_christoffelMatrix_pow hq x k i c, Finset.sum_eq_single a]
    · simp [a, monomialBlockMatrix_apply, Nat.mod_lt i hq]
    · intro α _ hα
      simp [monomialBlockMatrix_apply, show i % q ≠ α.1 from fun heq ↦ hα (Fin.ext heq.symm)]
    · simp
  rw [Finset.sum_eq_single c₀]
  · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have hmul : ((christoffelMatrix q x) ^ k) a c₀ * x ^ (i / q + j / p) =
        (x ^ (i / q) * ((christoffelMatrix q x) ^ k) a c₀) * x ^ (j / p) := by rw [pow_add]; ring
    rw [hmul, hpoint c₀ x]; simp [c₀, monomialBlockMatrix_apply, Nat.mod_lt (i + k) hq, pow_add]
  · intro c _ hc
    have hne : (i + k) % q ≠ c.1 := fun heq ↦ hc (Fin.ext heq.symm)
    have hzero : (fun x : ℝ ↦ ((christoffelMatrix q x) ^ k) a c * x ^ (i / q + j / p)) =
        fun _ ↦ 0 := by
      ext x
      have hmul : ((christoffelMatrix q x) ^ k) a c * x ^ (i / q + j / p) =
          (x ^ (i / q) * ((christoffelMatrix q x) ^ k) a c) * x ^ (j / p) := by rw [pow_add]; ring
      rw [hmul, hpoint c x]; simp [monomialBlockMatrix_apply, hne]
    rw [hzero, integral_zero]
  · simp

/-- At `k = 0`, the left Christoffel moment matrix equals the unperturbed moment matrix. -/
@[simp] theorem leftChristoffelMomentMatrix_zero {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) :
    leftChristoffelMomentMatrix hq hp Δ μ 0 = momentMatrix Δ μ hq hp := by
  rw [leftChristoffelMomentMatrix_eq, blockShiftMatrix_zero, Matrix.transpose_one, semiMul_one]

/-- At `k = 0`, the right Christoffel moment matrix equals the unperturbed moment matrix. -/
@[simp] theorem rightChristoffelMomentMatrix_zero {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) :
    rightChristoffelMomentMatrix hq hp Δ μ 0 = momentMatrix Δ μ hq hp := by
  rw [rightChristoffelMomentMatrix_eq, blockShiftMatrix_zero, one_semiMul]

/-- One-step recurrence `𝓜_L^{(k + 1)} = 𝓜_L^{(k)} Λ^⊤` for left Christoffel moment matrices. -/
theorem leftChristoffelMomentMatrix_succ {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) (k : ℕ) :
    leftChristoffelMomentMatrix hq hp Δ μ (k + 1) =
      semiMul (leftChristoffelMomentMatrix hq hp Δ μ k) (shiftMatrix ℝ)ᵀ := by
  rw [leftChristoffelMomentMatrix_eq, leftChristoffelMomentMatrix_eq, ← blockShiftMatrix_one,
    semiMul_assoc_of_col _ (blockShiftMatrix_transpose_isSemiColFinite ℝ k)
      (blockShiftMatrix_transpose_isSemiColFinite ℝ 1),
    blockShiftMatrix_transpose_add]

/-- One-step recurrence `𝓜_R^{(k + 1)} = Λ 𝓜_R^{(k)}` for right Christoffel moment matrices. -/
theorem rightChristoffelMomentMatrix_succ {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) (k : ℕ) :
    rightChristoffelMomentMatrix hq hp Δ μ (k + 1) =
      semiMul (shiftMatrix ℝ) (rightChristoffelMomentMatrix hq hp Δ μ k) := by
  rw [rightChristoffelMomentMatrix_eq, rightChristoffelMomentMatrix_eq, ← blockShiftMatrix_one,
    ← semiMul_assoc_of_row _ (blockShiftMatrix_isSemiRowFinite ℝ 1)
      (blockShiftMatrix_isSemiRowFinite ℝ k),
    blockShiftMatrix_add, Nat.add_comm]

/-- Equality of full-period Christoffel moment matrices: `𝓜_L^{(p)} = 𝓜_R^{(q)}`. -/
theorem leftChristoffelMomentMatrix_p_eq_rightChristoffelMomentMatrix_q {q p : ℕ}
    (hq : 0 < q) (hp : 0 < p) (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) :
    leftChristoffelMomentMatrix hq hp Δ μ p = rightChristoffelMomentMatrix hq hp Δ μ q := by
  rw [leftChristoffelMomentMatrix_eq, rightChristoffelMomentMatrix_eq,
    momentMatrix_hankel_symm hq hp Δ μ]

end ChristoffelPerturbations

/-! ### 3. Bidiagonal factorizations, leading-coefficient ratios, and Darboux transformations -/

section BidiagonalAndDarboux

/-- The 0-indexed `(k + 1)`-th elementary left bidiagonal factor
`L_{k+1} := mathscrL_L^{(k)} (mathscrL_L^{(k+1)})⁻¹`. -/
noncomputable def leftBidiagFactor (L_L : ℕ → Matrix ℕ ℕ ℝ) (k : ℕ) : Matrix ℕ ℕ ℝ :=
  semiMul (L_L k) (semiLowerInv (L_L (k + 1)))

/-- Unfolding definition of `leftBidiagFactor`. -/
theorem leftBidiagFactor_def (L_L : ℕ → Matrix ℕ ℕ ℝ) (k : ℕ) :
    leftBidiagFactor L_L k = semiMul (L_L k) (semiLowerInv (L_L (k + 1))) := rfl

/-- Entrywise evaluation of `leftBidiagFactor`. -/
@[simp, grind =] theorem leftBidiagFactor_apply (L_L : ℕ → Matrix ℕ ℕ ℝ) (k i j : ℕ) :
    leftBidiagFactor L_L k i j = semiMul (L_L k) (semiLowerInv (L_L (k + 1))) i j := rfl

/-- The 0-indexed `(k + 1)`-th elementary right bidiagonal factor
`U_{k+1} := (mathscrU_R^{(k+1)})⁻¹ mathscrU_R^{(k)}`. -/
noncomputable def rightBidiagFactor (U_R : ℕ → Matrix ℕ ℕ ℝ) (k : ℕ) : Matrix ℕ ℕ ℝ :=
  semiMul (semiUpperInv (U_R (k + 1))) (U_R k)

/-- Unfolding definition of `rightBidiagFactor`. -/
theorem rightBidiagFactor_def (U_R : ℕ → Matrix ℕ ℕ ℝ) (k : ℕ) :
    rightBidiagFactor U_R k = semiMul (semiUpperInv (U_R (k + 1))) (U_R k) := rfl

/-- Entrywise evaluation of `rightBidiagFactor`. -/
@[simp, grind =] theorem rightBidiagFactor_apply (U_R : ℕ → Matrix ℕ ℕ ℝ) (k i j : ℕ) :
    rightBidiagFactor U_R k i j = semiMul (semiUpperInv (U_R (k + 1))) (U_R k) i j := rfl

/-- `leftBidiagFactor L_L k` is lower unitriangular whenever `L_L k` is lower unitriangular. -/
theorem leftBidiagFactor_isSemiLowerUnitriangular {L_L : ℕ → Matrix ℕ ℕ ℝ} {k : ℕ}
    (hLk : IsSemiLowerUnitriangular (L_L k)) :
    IsSemiLowerUnitriangular (leftBidiagFactor L_L k) :=
  hLk.semiMul (semiLowerInv_isSemiLowerUnitriangular (L_L (k + 1)))

/-- `rightBidiagFactor U_R k` is nonsingular upper triangular for nonsingular upper factors. -/
theorem rightBidiagFactor_isSemiNonsingUpper {U_R : ℕ → Matrix ℕ ℕ ℝ} {k : ℕ}
    (hUk : IsSemiNonsingUpper (U_R k)) (hUk1 : IsSemiNonsingUpper (U_R (k + 1))) :
    IsSemiNonsingUpper (rightBidiagFactor U_R k) :=
  (semiUpperInv_isSemiNonsingUpper hUk1).semiMul hUk

/-- Telescoping product identity `L_{a+1} ⋯ L_{a+m} = mathscrL_L^{(a)} (mathscrL_L^{(a+m)})⁻¹`. -/
theorem semiAscProd_leftBidiagFactor_eq {L_L : ℕ → Matrix ℕ ℕ ℝ} (a m : ℕ)
    (hL : ∀ j ≤ a + m, IsSemiLowerUnitriangular (L_L j)) :
    semiAscProd (leftBidiagFactor L_L) a m = semiMul (L_L a) (semiLowerInv (L_L (a + m))) := by
  induction m with
  | zero =>
    simp only [semiAscProd_zero, Nat.add_zero]; exact (semiMul_semiLowerInv (hL a le_rfl)).symm
  | succ m ih =>
    have hLa := hL a (by omega); have hLam := hL (a + m) (by omega)
    have hLam_inv := semiLowerInv_isSemiLowerUnitriangular (L_L (a + m))
    rw [semiAscProd_succ, ih (fun j hj ↦ hL j (by omega)), leftBidiagFactor_def, ← Nat.add_assoc,
      semiMul_assoc_of_row _ hLa.isSemiRowFinite hLam_inv.isSemiRowFinite,
      ← semiMul_assoc_of_row _ hLam_inv.isSemiRowFinite hLam.isSemiRowFinite,
      semiLowerInv_semiMul hLam, one_semiMul, Nat.add_assoc]

/-- Telescoping product identity `U_{a+m} ⋯ U_{a+1} = (mathscrU_R^{(a+m)})⁻¹ mathscrU_R^{(a)}`. -/
theorem semiDescProd_rightBidiagFactor_eq {U_R : ℕ → Matrix ℕ ℕ ℝ} (a m : ℕ)
    (hU : ∀ j ≤ a + m, IsSemiNonsingUpper (U_R j)) :
    semiDescProd (rightBidiagFactor U_R) a m = semiMul (semiUpperInv (U_R (a + m))) (U_R a) := by
  induction m with
  | zero =>
    simp only [semiDescProd_zero, Nat.add_zero]; exact (semiUpperInv_semiMul (hU a le_rfl)).symm
  | succ m ih =>
    have hUa := hU a (by omega); have hUam := hU (a + m) (by omega)
    have hUam_inv := semiUpperInv_isSemiNonsingUpper hUam
    rw [semiDescProd_succ, ih (fun j hj ↦ hU j (by omega)), rightBidiagFactor_def,
      semiMul_assoc_of_col _ hUam.isSemiColFinite (hUam_inv.semiMul hUa).isSemiColFinite,
      ← semiMul_assoc_of_col _ hUam_inv.isSemiColFinite hUa.isSemiColFinite,
      semiMul_semiUpperInv hUam, one_semiMul, Nat.add_assoc]

/-- Upper-triangular representation `L_{k+1} = (mathscrU_L^{(k)})⁻¹ Λ^⊤ mathscrU_L^{(k+1)}`. -/
theorem leftBidiagFactor_eq_upper {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) {L_L U_L : ℕ → Matrix ℕ ℕ ℝ} {k : ℕ}
    (hLk : IsSemiLowerUnitriangular (L_L k)) (hUk1 : IsSemiNonsingUpper (U_L (k + 1)))
    (hGBk : leftChristoffelMomentMatrix hq hp Δ μ k =
      semiMul (semiLowerInv (L_L k)) (semiUpperInv (U_L k)))
    (hGBk1 : leftChristoffelMomentMatrix hq hp Δ μ (k + 1) =
      semiMul (semiLowerInv (L_L (k + 1))) (semiUpperInv (U_L (k + 1)))) :
    leftBidiagFactor L_L k =
      semiMul (semiMul (semiUpperInv (U_L k)) (shiftMatrix ℝ)ᵀ) (U_L (k + 1)) := by
  rw [leftBidiagFactor_def, ← semiMul_eq_semiLowerInv_of_gaussBorel hUk1 hGBk1,
    ← semiMul_assoc_of_row_col _ hLk.isSemiRowFinite hUk1.isSemiColFinite,
    leftChristoffelMomentMatrix_succ hq hp Δ μ k, ← blockShiftMatrix_one,
    ← semiMul_assoc_of_row_col _ hLk.isSemiRowFinite
      (blockShiftMatrix_transpose_isSemiColFinite ℝ 1),
    semiMul_eq_semiUpperInv_of_gaussBorel hLk hGBk]

/-- Single-step left Christoffel connection identities
`(mathscrU_L^{(k)})⁻¹ Λ^⊤ = L_{k+1} (mathscrU_L^{(k+1)})⁻¹` and
`mathscrL_L^{(k+1)} = L_{k+1}⁻¹ mathscrL_L^{(k)}`. -/
theorem leftChristoffel_step {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) {L_L U_L : ℕ → Matrix ℕ ℕ ℝ} {k : ℕ}
    (hLk : IsSemiLowerUnitriangular (L_L k)) (hLk1 : IsSemiLowerUnitriangular (L_L (k + 1)))
    (hUk1 : IsSemiNonsingUpper (U_L (k + 1)))
    (hGBk : leftChristoffelMomentMatrix hq hp Δ μ k =
      semiMul (semiLowerInv (L_L k)) (semiUpperInv (U_L k)))
    (hGBk1 : leftChristoffelMomentMatrix hq hp Δ μ (k + 1) =
      semiMul (semiLowerInv (L_L (k + 1))) (semiUpperInv (U_L (k + 1)))) :
    semiMul (semiUpperInv (U_L k)) (shiftMatrix ℝ)ᵀ =
        semiMul (leftBidiagFactor L_L k) (semiUpperInv (U_L (k + 1))) ∧
      L_L (k + 1) = semiMul (semiLowerInv (leftBidiagFactor L_L k)) (L_L k) := by
  constructor
  · rw [leftBidiagFactor_eq_upper hq hp Δ μ hLk hUk1 hGBk hGBk1,
      semiMul_assoc_of_col _ hUk1.isSemiColFinite
        (semiUpperInv_isSemiNonsingUpper hUk1).isSemiColFinite,
      semiMul_semiUpperInv hUk1, semiMul_one]
  · rw [leftBidiagFactor_def,
      semiLowerInv_semiMul_distrib hLk (semiLowerInv_isSemiLowerUnitriangular (L_L (k + 1))),
      semiLowerInv_involutive hLk1,
      semiMul_assoc_of_row _ hLk1.isSemiRowFinite
        (semiLowerInv_isSemiLowerUnitriangular (L_L k)).isSemiRowFinite,
      semiLowerInv_semiMul hLk, semiMul_one]

/-- Every left elementary factor `leftBidiagFactor L_L k` is a unit lower bidiagonal matrix. -/
theorem leftBidiagFactor_isUnitLowerBidiagonal {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) {L_L U_L : ℕ → Matrix ℕ ℕ ℝ} {k : ℕ}
    (hLk : IsSemiLowerUnitriangular (L_L k)) (hUk1 : IsSemiNonsingUpper (U_L (k + 1)))
    (hGBk : leftChristoffelMomentMatrix hq hp Δ μ k =
      semiMul (semiLowerInv (L_L k)) (semiUpperInv (U_L k)))
    (hGBk1 : leftChristoffelMomentMatrix hq hp Δ μ (k + 1) =
      semiMul (semiLowerInv (L_L (k + 1))) (semiUpperInv (U_L (k + 1)))) :
    IsUnitLowerBidiagonal (leftBidiagFactor L_L k) := by
  have hlow := leftBidiagFactor_isSemiLowerUnitriangular hLk
  refine ⟨hlow.2, fun i j hij hij1 ↦ ?_⟩
  rcases lt_or_ge i j with hlt | _
  · exact hlow.1 i j hlt
  · rw [leftBidiagFactor_eq_upper hq hp Δ μ hLk hUk1 hGBk hGBk1,
      semiMul_apply_of_isSemiUpperTriangular_right hUk1.1]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    rw [← blockShiftMatrix_one, semiMul_blockShiftMatrix_transpose_right_apply,
      semiUpperInv_apply_lt (U_L k) (by omega), zero_mul]

/-- Subdiagonal difference formula
`(L_{k+1})_{n + 1, n} = (mathscrL_L^{(k)})_{n + 1, n} - (mathscrL_L^{(k+1)})_{n + 1, n}`. -/
theorem leftBidiagFactor_subdiag_eq_sub {L_L : ℕ → Matrix ℕ ℕ ℝ} {k : ℕ}
    (hLk : IsSemiLowerUnitriangular (L_L k)) (n : ℕ) :
    (leftBidiagFactor L_L k) (n + 1) n = (L_L k) (n + 1) n - (L_L (k + 1)) (n + 1) n := by
  rw [leftBidiagFactor_def, semiMul_apply_of_isSemiLowerTriangular_left hLk.1,
    Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_eq_zero (fun m hm ↦ by
      rw [semiLowerInv_apply_gt (L_L (k + 1)) (Finset.mem_range.mp hm), mul_zero]),
    zero_add, semiLowerInv_apply_diag, mul_one, hLk.2 (n + 1), one_mul,
    semiLowerInv_subdiag, sub_eq_add_neg]

/-- Subdiagonal upper-diagonal ratio formula
`(L_{k+1})_{n + 1, n} = (mathscrU_L^{(k+1)})_{n, n} / (mathscrU_L^{(k)})_{n + 1, n + 1}`. -/
theorem leftBidiagFactor_subdiag_eq_div {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) {L_L U_L : ℕ → Matrix ℕ ℕ ℝ} {k : ℕ}
    (hLk : IsSemiLowerUnitriangular (L_L k)) (hUk : IsSemiNonsingUpper (U_L k))
    (hUk1 : IsSemiNonsingUpper (U_L (k + 1)))
    (hGBk : leftChristoffelMomentMatrix hq hp Δ μ k =
      semiMul (semiLowerInv (L_L k)) (semiUpperInv (U_L k)))
    (hGBk1 : leftChristoffelMomentMatrix hq hp Δ μ (k + 1) =
      semiMul (semiLowerInv (L_L (k + 1))) (semiUpperInv (U_L (k + 1)))) (n : ℕ) :
    (leftBidiagFactor L_L k) (n + 1) n = (U_L (k + 1)) n n / (U_L k) (n + 1) (n + 1) := by
  rw [leftBidiagFactor_eq_upper hq hp Δ μ hLk hUk1 hGBk hGBk1,
    semiMul_apply_of_isSemiUpperTriangular_right hUk1.1, Finset.sum_range_succ,
    Finset.sum_eq_zero (fun m hm ↦ by
      rw [Finset.mem_range] at hm
      rw [← blockShiftMatrix_one, semiMul_blockShiftMatrix_transpose_right_apply,
        semiUpperInv_apply_lt (U_L k) (by omega), zero_mul]),
    zero_add, ← blockShiftMatrix_one, semiMul_blockShiftMatrix_transpose_right_apply,
    semiUpperInv_apply_diag, eq_div_iff (hUk.2 (n + 1)).ne_zero, mul_right_comm,
    Ring.inverse_mul_cancel _ (hUk.2 (n + 1)), one_mul]

/-- Lower-triangular representation `U_{k+1} = mathscrL_R^{(k+1)} Λ (mathscrL_R^{(k)})⁻¹`. -/
theorem rightBidiagFactor_eq_lower {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) {L_R U_R : ℕ → Matrix ℕ ℕ ℝ} {k : ℕ}
    (hLk1 : IsSemiLowerUnitriangular (L_R (k + 1))) (hUk : IsSemiNonsingUpper (U_R k))
    (hGBk : rightChristoffelMomentMatrix hq hp Δ μ k =
      semiMul (semiLowerInv (L_R k)) (semiUpperInv (U_R k)))
    (hGBk1 : rightChristoffelMomentMatrix hq hp Δ μ (k + 1) =
      semiMul (semiLowerInv (L_R (k + 1))) (semiUpperInv (U_R (k + 1)))) :
    rightBidiagFactor U_R k =
      semiMul (semiMul (L_R (k + 1)) (shiftMatrix ℝ)) (semiLowerInv (L_R k)) := by
  rw [rightBidiagFactor_def, ← semiMul_eq_semiUpperInv_of_gaussBorel hLk1 hGBk1,
    rightChristoffelMomentMatrix_succ hq hp Δ μ k, ← blockShiftMatrix_one,
    ← semiMul_assoc_of_row _ hLk1.isSemiRowFinite (blockShiftMatrix_isSemiRowFinite ℝ 1),
    semiMul_assoc_of_row_col _
      (hLk1.isSemiRowFinite.semiMul (blockShiftMatrix_isSemiRowFinite ℝ 1)) hUk.isSemiColFinite,
    semiMul_eq_semiLowerInv_of_gaussBorel hUk hGBk]

/-- Single-step right Christoffel connection identities
`Λ (mathscrL_R^{(k)})⁻¹ = (mathscrL_R^{(k+1)})⁻¹ U_{k+1}` and
`mathscrU_R^{(k+1)} = mathscrU_R^{(k)} U_{k+1}⁻¹`. -/
theorem rightChristoffel_step {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) {L_R U_R : ℕ → Matrix ℕ ℕ ℝ} {k : ℕ}
    (hLk1 : IsSemiLowerUnitriangular (L_R (k + 1))) (hUk : IsSemiNonsingUpper (U_R k))
    (hUk1 : IsSemiNonsingUpper (U_R (k + 1)))
    (hGBk : rightChristoffelMomentMatrix hq hp Δ μ k =
      semiMul (semiLowerInv (L_R k)) (semiUpperInv (U_R k)))
    (hGBk1 : rightChristoffelMomentMatrix hq hp Δ μ (k + 1) =
      semiMul (semiLowerInv (L_R (k + 1))) (semiUpperInv (U_R (k + 1)))) :
    semiMul (shiftMatrix ℝ) (semiLowerInv (L_R k)) =
        semiMul (semiLowerInv (L_R (k + 1))) (rightBidiagFactor U_R k) ∧
      U_R (k + 1) = semiMul (U_R k) (semiUpperInv (rightBidiagFactor U_R k)) := by
  have hLk1_inv := semiLowerInv_isSemiLowerUnitriangular (L_R (k + 1))
  constructor
  · rw [rightBidiagFactor_eq_lower hq hp Δ μ hLk1 hUk hGBk hGBk1, ← blockShiftMatrix_one,
      ← semiMul_assoc_of_row _ hLk1_inv.isSemiRowFinite
        (hLk1.isSemiRowFinite.semiMul (blockShiftMatrix_isSemiRowFinite ℝ 1)),
      ← semiMul_assoc_of_row _ hLk1_inv.isSemiRowFinite hLk1.isSemiRowFinite,
      semiLowerInv_semiMul hLk1, one_semiMul]
  · rw [rightBidiagFactor_def,
      semiUpperInv_semiMul_distrib (semiUpperInv_isSemiNonsingUpper hUk1) hUk,
      semiUpperInv_involutive hUk1,
      ← semiMul_assoc_of_col _ (semiUpperInv_isSemiNonsingUpper hUk).isSemiColFinite
        hUk1.isSemiColFinite,
      semiMul_semiUpperInv hUk, one_semiMul]

/-- Every right elementary factor `rightBidiagFactor U_R k` is an upper bidiagonal matrix with
unit first superdiagonal. -/
theorem rightBidiagFactor_isUnitSuperUpperBidiagonal {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) {L_R U_R : ℕ → Matrix ℕ ℕ ℝ} {k : ℕ}
    (hLk1 : IsSemiLowerUnitriangular (L_R (k + 1))) (hUk : IsSemiNonsingUpper (U_R k))
    (hUk1 : IsSemiNonsingUpper (U_R (k + 1)))
    (hGBk : rightChristoffelMomentMatrix hq hp Δ μ k =
      semiMul (semiLowerInv (L_R k)) (semiUpperInv (U_R k)))
    (hGBk1 : rightChristoffelMomentMatrix hq hp Δ μ (k + 1) =
      semiMul (semiLowerInv (L_R (k + 1))) (semiUpperInv (U_R (k + 1)))) :
    IsUnitSuperUpperBidiagonal (rightBidiagFactor U_R k) := by
  have hupp := rightBidiagFactor_isSemiNonsingUpper hUk hUk1
  have hLk_inv := semiLowerInv_isSemiLowerUnitriangular (L_R k)
  have hlow_eq := rightBidiagFactor_eq_lower hq hp Δ μ hLk1 hUk hGBk hGBk1
  refine ⟨fun i ↦ ?_, fun i j hji hji1 ↦ ?_⟩
  · rw [hlow_eq, ← blockShiftMatrix_one,
      semiMul_apply_eq_sum_finset_left i (i + 1) (s := Finset.range (i + 2))
        (fun m hm ↦ Finset.mem_range.mpr <| by
          by_contra h; exact hm (semiMul_lower_blockShift_eq_zero hLk1.1 1 i m (by omega))),
      Finset.sum_range_succ,
      Finset.sum_eq_zero (fun m hm ↦ by
        rw [hLk_inv.1 m (i + 1) (Finset.mem_range.mp hm), mul_zero]),
      zero_add, hLk_inv.2 (i + 1), mul_one,
      semiMul_apply_of_isSemiLowerTriangular_left hLk1.1, Finset.sum_range_succ,
      Finset.sum_eq_zero (fun m hm ↦ by
        rw [Finset.mem_range] at hm; simp [blockShiftMatrix_apply, show i ≠ m by omega]),
      zero_add, hLk1.2 i]
    simp [blockShiftMatrix_apply]
  · rcases lt_or_ge j i with hlt | _
    · exact hupp.1 i j hlt
    · rw [hlow_eq, ← blockShiftMatrix_one,
        semiMul_apply_eq_sum_finset_left i j (s := Finset.range (i + 2))
          (fun m hm ↦ Finset.mem_range.mpr <| by
            by_contra h; exact hm (semiMul_lower_blockShift_eq_zero hLk1.1 1 i m (by omega)))]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_range] at hm; rw [hLk_inv.1 m j (by omega), mul_zero]

/-- Diagonal ratio formula
`(U_{k+1})_{n, n} = (mathscrU_R^{(k)})_{n, n} / (mathscrU_R^{(k+1)})_{n, n}`. -/
theorem rightBidiagFactor_diag_eq_div {U_R : ℕ → Matrix ℕ ℕ ℝ} {k : ℕ}
    (hUk : IsSemiNonsingUpper (U_R k)) (hUk1 : IsSemiNonsingUpper (U_R (k + 1))) (n : ℕ) :
    (rightBidiagFactor U_R k) n n = (U_R k) n n / (U_R (k + 1)) n n := by
  rw [rightBidiagFactor_def, semiMul_apply_of_isSemiUpperTriangular_right hUk.1,
    Finset.sum_range_succ,
    Finset.sum_eq_zero (fun m hm ↦ by
      rw [semiUpperInv_apply_lt (U_R (k + 1)) (Finset.mem_range.mp hm), zero_mul]),
    zero_add, semiUpperInv_apply_diag, eq_div_iff (hUk1.2 n).ne_zero, mul_right_comm,
    Ring.inverse_mul_cancel _ (hUk1.2 n), one_mul]

private theorem leftChristoffel_factorization_from {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) {L_L U_L : ℕ → Matrix ℕ ℕ ℝ} (a m : ℕ)
    (hL_L : ∀ j ≤ a + m, IsSemiLowerUnitriangular (L_L j))
    (hU_L : ∀ j ≤ a + m, IsSemiNonsingUpper (U_L j))
    (hGB_L : ∀ j ≤ a + m, leftChristoffelMomentMatrix hq hp Δ μ j =
      semiMul (semiLowerInv (L_L j)) (semiUpperInv (U_L j))) :
    semiMul (semiUpperInv (U_L a)) (blockShiftMatrix ℝ m)ᵀ =
      semiMul (semiAscProd (leftBidiagFactor L_L) a m) (semiUpperInv (U_L (a + m))) := by
  induction m with
  | zero => simp [blockShiftMatrix_zero]
  | succ m ih =>
    have hAsc := semiAscProd_isSemiLowerUnitriangular (F := leftBidiagFactor L_L) (a := a) (k := m)
      fun j hj ↦ leftBidiagFactor_isSemiLowerUnitriangular (hL_L (a + j) (by omega))
    have hfac := leftBidiagFactor_isSemiLowerUnitriangular (hL_L (a + m) (by omega))
    have hstep := (leftChristoffel_step hq hp Δ μ (hL_L (a + m) (by omega))
      (hL_L (a + m + 1) (by omega)) (hU_L (a + m + 1) (by omega))
      (hGB_L (a + m) (by omega)) (hGB_L (a + m + 1) (by omega))).1
    rw [← blockShiftMatrix_transpose_add m 1, ← semiMul_assoc_of_col _
        (blockShiftMatrix_transpose_isSemiColFinite ℝ m)
        (blockShiftMatrix_transpose_isSemiColFinite ℝ 1),
      ih (fun j hj ↦ hL_L j (by omega)) (fun j hj ↦ hU_L j (by omega))
        (fun j hj ↦ hGB_L j (by omega)),
      semiMul_assoc_of_row_col _ hAsc.isSemiRowFinite
        (blockShiftMatrix_transpose_isSemiColFinite ℝ 1),
      blockShiftMatrix_one, hstep, semiAscProd_succ,
      ← semiMul_assoc_of_row _ hAsc.isSemiRowFinite hfac.isSemiRowFinite, Nat.add_assoc]

/-- Iterated `k`-th left Christoffel bidiagonal factorization:
`(mathscrU_L^{(0)})⁻¹ (Λ^k)^⊤ = (L_1 ⋯ L_k) (mathscrU_L^{(k)})⁻¹` and
`mathscrL_L^{(k)} = (L_k⁻¹ ⋯ L_1⁻¹) mathscrL_L^{(0)}`. -/
theorem leftChristoffel_factorization {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) {L_L U_L : ℕ → Matrix ℕ ℕ ℝ} (k : ℕ)
    (hL_L : ∀ j ≤ k, IsSemiLowerUnitriangular (L_L j))
    (hU_L : ∀ j ≤ k, IsSemiNonsingUpper (U_L j))
    (hGB_L : ∀ j ≤ k, leftChristoffelMomentMatrix hq hp Δ μ j =
      semiMul (semiLowerInv (L_L j)) (semiUpperInv (U_L j))) :
    semiMul (semiUpperInv (U_L 0)) (blockShiftMatrix ℝ k)ᵀ =
        semiMul (semiAscProd (leftBidiagFactor L_L) 0 k) (semiUpperInv (U_L k)) ∧
      L_L k = semiMul (semiDescProd (fun i ↦ semiLowerInv (leftBidiagFactor L_L i)) 0 k)
        (L_L 0) := by
  constructor
  · have h := leftChristoffel_factorization_from hq hp Δ μ (L_L := L_L) (U_L := U_L) 0 k
      (by simpa using hL_L) (by simpa using hU_L) (by simpa using hGB_L)
    rwa [Nat.zero_add] at h
  · have hunit : ∀ j < k, IsSemiLowerUnitriangular (leftBidiagFactor L_L (0 + j)) := fun j hj ↦
      leftBidiagFactor_isSemiLowerUnitriangular (hL_L (0 + j) (by omega))
    have hL0 := hL_L 0 (Nat.zero_le k); have hLk := hL_L k le_rfl
    rw [← semiLowerInv_semiAscProd _ 0 k hunit,
      semiAscProd_leftBidiagFactor_eq 0 k (by simpa using hL_L), Nat.zero_add,
      semiLowerInv_semiMul_distrib hL0 (semiLowerInv_isSemiLowerUnitriangular (L_L k)),
      semiLowerInv_involutive hLk, semiMul_assoc_of_row _ hLk.isSemiRowFinite
        (semiLowerInv_isSemiLowerUnitriangular (L_L 0)).isSemiRowFinite,
      semiLowerInv_semiMul hL0, semiMul_one]

private theorem rightChristoffel_factorization_from {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) {L_R U_R : ℕ → Matrix ℕ ℕ ℝ} (a m : ℕ)
    (hL_R : ∀ j ≤ a + m, IsSemiLowerUnitriangular (L_R j))
    (hU_R : ∀ j ≤ a + m, IsSemiNonsingUpper (U_R j))
    (hGB_R : ∀ j ≤ a + m, rightChristoffelMomentMatrix hq hp Δ μ j =
      semiMul (semiLowerInv (L_R j)) (semiUpperInv (U_R j))) :
    semiMul (blockShiftMatrix ℝ m) (semiLowerInv (L_R a)) =
      semiMul (semiLowerInv (L_R (a + m))) (semiDescProd (rightBidiagFactor U_R) a m) := by
  induction m with
  | zero => simp [blockShiftMatrix_zero]
  | succ m ih =>
    have hLam1_inv := semiLowerInv_isSemiLowerUnitriangular (L_R (a + m + 1))
    have hLam_inv := semiLowerInv_isSemiLowerUnitriangular (L_R (a + m))
    have hUbidiag := rightBidiagFactor_isUnitSuperUpperBidiagonal hq hp Δ μ
      (hL_R (a + m + 1) (by omega)) (hU_R (a + m) (by omega)) (hU_R (a + m + 1) (by omega))
      (hGB_R (a + m) (by omega)) (hGB_R (a + m + 1) (by omega))
    have hstep := (rightChristoffel_step hq hp Δ μ (hL_R (a + m + 1) (by omega))
      (hU_R (a + m) (by omega)) (hU_R (a + m + 1) (by omega))
      (hGB_R (a + m) (by omega)) (hGB_R (a + m + 1) (by omega))).1
    rw [Nat.add_comm m 1, ← blockShiftMatrix_add 1 m, semiMul_assoc_of_row _
        (blockShiftMatrix_isSemiRowFinite ℝ 1) (blockShiftMatrix_isSemiRowFinite ℝ m),
      ih (fun j hj ↦ hL_R j (by omega)) (fun j hj ↦ hU_R j (by omega))
        (fun j hj ↦ hGB_R j (by omega)),
      ← semiMul_assoc_of_row _ (blockShiftMatrix_isSemiRowFinite ℝ 1) hLam_inv.isSemiRowFinite,
      blockShiftMatrix_one, hstep, Nat.add_comm 1 m, semiDescProd_succ,
      semiMul_assoc_of_row _ hLam1_inv.isSemiRowFinite
        (isSemiRowFinite_of_unitSuperUpperBidiag hUbidiag), Nat.add_assoc]

/-- Iterated `k`-th right Christoffel bidiagonal factorization:
`Λ^k (mathscrL_R^{(0)})⁻¹ = (mathscrL_R^{(k)})⁻¹ (U_k ⋯ U_1)` and
`mathscrU_R^{(k)} = mathscrU_R^{(0)} (U_1⁻¹ ⋯ U_k⁻¹)`. -/
theorem rightChristoffel_factorization {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) {L_R U_R : ℕ → Matrix ℕ ℕ ℝ} (k : ℕ)
    (hL_R : ∀ j ≤ k, IsSemiLowerUnitriangular (L_R j))
    (hU_R : ∀ j ≤ k, IsSemiNonsingUpper (U_R j))
    (hGB_R : ∀ j ≤ k, rightChristoffelMomentMatrix hq hp Δ μ j =
      semiMul (semiLowerInv (L_R j)) (semiUpperInv (U_R j))) :
    semiMul (blockShiftMatrix ℝ k) (semiLowerInv (L_R 0)) =
        semiMul (semiLowerInv (L_R k)) (semiDescProd (rightBidiagFactor U_R) 0 k) ∧
      U_R k = semiMul (U_R 0) (semiAscProd (fun i ↦ semiUpperInv (rightBidiagFactor U_R i))
        0 k) := by
  constructor
  · have h := rightChristoffel_factorization_from hq hp Δ μ (L_R := L_R) (U_R := U_R) 0 k
      (by simpa using hL_R) (by simpa using hU_R) (by simpa using hGB_R)
    rwa [Nat.zero_add] at h
  · have hnonsing : ∀ j < k, IsSemiNonsingUpper (rightBidiagFactor U_R (0 + j)) := fun j hj ↦
      rightBidiagFactor_isSemiNonsingUpper (hU_R (0 + j) (by omega)) (hU_R (0 + j + 1) (by omega))
    have hU0 := hU_R 0 (Nat.zero_le k); have hUk := hU_R k le_rfl
    rw [← semiUpperInv_semiDescProd _ 0 k hnonsing,
      semiDescProd_rightBidiagFactor_eq 0 k (by simpa using hU_R), Nat.zero_add,
      semiUpperInv_semiMul_distrib (semiUpperInv_isSemiNonsingUpper hUk) hU0,
      semiUpperInv_involutive hUk, ← semiMul_assoc_of_col _
        (semiUpperInv_isSemiNonsingUpper hU0).isSemiColFinite hUk.isSemiColFinite,
      semiMul_semiUpperInv hU0, one_semiMul]

/-- Coincidence of the `0`-th left and right Gauss–Borel factors by Gauss–Borel uniqueness. -/
theorem christoffel_gaussBorel_zero_eq {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) {L_L U_L L_R U_R : ℕ → Matrix ℕ ℕ ℝ}
    (hL_L0 : IsSemiLowerUnitriangular (L_L 0)) (hU_L0 : IsSemiNonsingUpper (U_L 0))
    (hL_R0 : IsSemiLowerUnitriangular (L_R 0)) (hU_R0 : IsSemiNonsingUpper (U_R 0))
    (hGB_L0 : leftChristoffelMomentMatrix hq hp Δ μ 0 =
      semiMul (semiLowerInv (L_L 0)) (semiUpperInv (U_L 0)))
    (hGB_R0 : rightChristoffelMomentMatrix hq hp Δ μ 0 =
      semiMul (semiLowerInv (L_R 0)) (semiUpperInv (U_R 0))) :
    L_L 0 = L_R 0 ∧ U_L 0 = U_R 0 := by
  rw [leftChristoffelMomentMatrix_zero] at hGB_L0; rw [rightChristoffelMomentMatrix_zero] at hGB_R0
  exact gaussBorel_unique hL_L0 hU_L0 hL_R0 hU_R0 hGB_L0 hGB_R0

/-- Coincidence of `p`-th left and `q`-th right Christoffel Gauss–Borel factors. -/
theorem christoffel_gaussBorel_p_eq_q {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) {L_L U_L L_R U_R : ℕ → Matrix ℕ ℕ ℝ}
    (hL_Lp : IsSemiLowerUnitriangular (L_L p)) (hU_Lp : IsSemiNonsingUpper (U_L p))
    (hL_Rq : IsSemiLowerUnitriangular (L_R q)) (hU_Rq : IsSemiNonsingUpper (U_R q))
    (hGB_Lp : leftChristoffelMomentMatrix hq hp Δ μ p =
      semiMul (semiLowerInv (L_L p)) (semiUpperInv (U_L p)))
    (hGB_Rq : rightChristoffelMomentMatrix hq hp Δ μ q =
      semiMul (semiLowerInv (L_R q)) (semiUpperInv (U_R q))) :
    L_L p = L_R q ∧ U_L p = U_R q := by
  rw [leftChristoffelMomentMatrix_p_eq_rightChristoffelMomentMatrix_q] at hGB_Lp
  exact gaussBorel_unique hL_Lp hU_Lp hL_Rq hU_Rq hGB_Lp hGB_Rq

private theorem christoffel_gaussBorel_endpoints {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) {L_L U_L L_R U_R : ℕ → Matrix ℕ ℕ ℝ}
    (hL_L : ∀ j ≤ p, IsSemiLowerUnitriangular (L_L j)) (hU_L : ∀ j ≤ p, IsSemiNonsingUpper (U_L j))
    (hGB_L : ∀ j ≤ p, leftChristoffelMomentMatrix hq hp Δ μ j =
      semiMul (semiLowerInv (L_L j)) (semiUpperInv (U_L j)))
    (hL_R : ∀ j ≤ q, IsSemiLowerUnitriangular (L_R j)) (hU_R : ∀ j ≤ q, IsSemiNonsingUpper (U_R j))
    (hGB_R : ∀ j ≤ q, rightChristoffelMomentMatrix hq hp Δ μ j =
      semiMul (semiLowerInv (L_R j)) (semiUpperInv (U_R j))) :
    (L_L 0 = L_R 0 ∧ U_L 0 = U_R 0) ∧ (L_L p = L_R q ∧ U_L p = U_R q) :=
  ⟨christoffel_gaussBorel_zero_eq hq hp Δ μ (hL_L 0 (Nat.zero_le p)) (hU_L 0 (Nat.zero_le p))
      (hL_R 0 (Nat.zero_le q)) (hU_R 0 (Nat.zero_le q)) (hGB_L 0 (Nat.zero_le p))
      (hGB_R 0 (Nat.zero_le q)),
    christoffel_gaussBorel_p_eq_q hq hp Δ μ (hL_L p le_rfl) (hU_L p le_rfl) (hL_R q le_rfl)
      (hU_R q le_rfl) (hGB_L p le_rfl) (hGB_R q le_rfl)⟩

/-- **Bidiagonal factorization of the banded recurrence matrix**:
assuming Gauss–Borel factorizations of the left Christoffel moment matrices for `0 ≤ j ≤ p` and of
the right Christoffel moment matrices for `0 ≤ j ≤ q`, the recurrence matrix factors into `p` unit
lower bidiagonal matrices and `q` unit superdiagonal upper bidiagonal matrices as
`T = L_1 ⋯ L_p U_q ⋯ U_1`. -/
theorem recurrenceMatrix_bidiagonal_factorization {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) {L_L U_L L_R U_R : ℕ → Matrix ℕ ℕ ℝ}
    (hL_L : ∀ j ≤ p, IsSemiLowerUnitriangular (L_L j))
    (hU_L : ∀ j ≤ p, IsSemiNonsingUpper (U_L j))
    (hGB_L : ∀ j ≤ p, leftChristoffelMomentMatrix hq hp Δ μ j =
      semiMul (semiLowerInv (L_L j)) (semiUpperInv (U_L j)))
    (hL_R : ∀ j ≤ q, IsSemiLowerUnitriangular (L_R j))
    (hU_R : ∀ j ≤ q, IsSemiNonsingUpper (U_R j))
    (hGB_R : ∀ j ≤ q, rightChristoffelMomentMatrix hq hp Δ μ j =
      semiMul (semiLowerInv (L_R j)) (semiUpperInv (U_R j))) :
    recurrenceMatrix (L_L 0) q =
      semiMul (semiAscProd (leftBidiagFactor L_L) 0 p)
        (semiDescProd (rightBidiagFactor U_R) 0 q) := by
  have hGB0 : momentMatrix Δ μ hq hp = semiMul (semiLowerInv (L_L 0)) (semiUpperInv (U_L 0)) := by
    rw [← leftChristoffelMomentMatrix_zero hq hp Δ μ]; exact hGB_L 0 (Nat.zero_le p)
  obtain ⟨h0_eq, hpq_eq⟩ := christoffel_gaussBorel_endpoints hq hp Δ μ hL_L hU_L hGB_L hL_R hU_R
    hGB_R
  have hAsc := semiAscProd_isSemiLowerUnitriangular (F := leftBidiagFactor L_L) (a := 0) (k := p)
    fun j hj ↦ leftBidiagFactor_isSemiLowerUnitriangular (hL_L (0 + j) (by omega))
  have hdesc := semiDescProd_rightBidiagFactor_eq 0 q (by simpa using hU_R)
  rw [Nat.zero_add] at hdesc
  rw [recurrenceMatrix_eq_right hq hp Δ μ (hL_L 0 (Nat.zero_le p)) (hU_L 0 (Nat.zero_le p)) hGB0,
    (leftChristoffel_factorization hq hp Δ μ p hL_L hU_L hGB_L).1,
    semiMul_assoc_of_row_col _ hAsc.isSemiRowFinite (hU_L 0 (Nat.zero_le p)).isSemiColFinite,
    hpq_eq.2, h0_eq.2, ← hdesc]

private theorem stepPolyA_mod_eq_sum {p : ℕ} (hp : 0 < p) {U : Matrix ℕ ℕ ℝ}
    (hU : IsSemiUpperTriangular U) (n : ℕ) : stepPolyA U p (n % p) n = ∑ k ∈ Finset.range (n + 1),
      if k % p = n % p then Polynomial.C (U k n) * Polynomial.X ^ (k / p) else 0 := by
  refine Polynomial.funext fun x ↦ ?_
  rw [stepPolyA_eval hU, stepPolyAEval_apply, semiMul_apply_of_isSemiUpperTriangular_right hU,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Matrix.transpose_apply, monomialBlockMatrix_apply, Nat.mod_lt n hp, hk, and_self, ↓reduceIte]
    ring
  · simp [monomialBlockMatrix_apply, Nat.mod_lt n hp, hk]

private theorem stepPolyB_mod_eq_sum {q : ℕ} (hq : 0 < q) {L : Matrix ℕ ℕ ℝ}
    (hL : IsSemiLowerTriangular L) (n : ℕ) : stepPolyB L q n (n % q) = ∑ k ∈ Finset.range (n + 1),
      if k % q = n % q then Polynomial.C (L n k) * Polynomial.X ^ (k / q) else 0 := by
  refine Polynomial.funext fun x ↦ ?_
  rw [stepPolyB_eval hL, stepPolyBEval_apply, semiMul_apply_of_isSemiLowerTriangular_left hL,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk <;> simp [monomialBlockMatrix_apply, Nat.mod_lt n hq, hk]

private theorem stepSum_coeff_diag {r : ℕ} (c : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      if k % r = n % r then Polynomial.C (c k) * Polynomial.X ^ (k / r) else 0).coeff (n / r) =
        c n := by
  rw [Polynomial.finsetSum_coeff, Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ ?_, zero_add]
  · simp
  · rw [Finset.mem_range] at hk
    split_ifs with hkmod
    · have hdiv_ne : n / r ≠ k / r := fun hdiv_eq ↦ by
        have hk_eq := Nat.div_add_mod k r; have hn_eq := Nat.div_add_mod n r
        rw [← hn_eq, hdiv_eq, ← hkmod, hk_eq] at hk; exact Nat.lt_irrefl k hk
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hdiv_ne]
    · simp

private theorem stepSum_coeff_gt {r : ℕ} (c : ℕ → ℝ) (n : ℕ) {d : ℕ} (hd : n / r < d) :
    (∑ k ∈ Finset.range (n + 1),
      if k % r = n % r then Polynomial.C (c k) * Polynomial.X ^ (k / r) else 0).coeff d = 0 := by
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  split_ifs
  · have hk_le : k / r ≤ n / r := Nat.div_le_div_right (Nat.lt_succ_iff.mp hk)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show d ≠ k / r by omega]
  · simp

/-- Exact degree `(stepPolyA U p (n % p) n).natDegree = n / p` of the remainder-component
step-line Type-I polynomial whenever `0 < p` and `U` is nonsingular upper triangular. -/
theorem stepPolyA_natDegree_eq {p : ℕ} (hp : 0 < p) {U : Matrix ℕ ℕ ℝ}
    (hU : IsSemiNonsingUpper U) (n : ℕ) :
    (stepPolyA U p (n % p) n).natDegree = n / p := by
  rw [stepPolyA_mod_eq_sum hp hU.1 n]
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hd ↦
    stepSum_coeff_gt (fun k ↦ U k n) n hd) ?_
  apply Polynomial.le_natDegree_of_ne_zero
  rw [stepSum_coeff_diag (fun k ↦ U k n) n]; exact (hU.2 n).ne_zero

/-- Leading coefficient identity `LC(A_n^{(r(n, p) + 1)}) = U_{n, n}` for the remainder-component
step-line Type-I polynomial whenever `0 < p` and `U` is nonsingular upper triangular. -/
theorem stepPolyA_leadingCoeff_eq_diag {p : ℕ} (hp : 0 < p) {U : Matrix ℕ ℕ ℝ}
    (hU : IsSemiNonsingUpper U) (n : ℕ) :
    (stepPolyA U p (n % p) n).leadingCoeff = U n n := by
  rw [Polynomial.leadingCoeff, stepPolyA_natDegree_eq hp hU n, stepPolyA_mod_eq_sum hp hU.1 n]
  exact stepSum_coeff_diag (fun k ↦ U k n) n

/-- Nonvanishing of the leading coefficient of `stepPolyA U p (n % p) n`. -/
theorem stepPolyA_leadingCoeff_ne_zero {p : ℕ} (hp : 0 < p) {U : Matrix ℕ ℕ ℝ}
    (hU : IsSemiNonsingUpper U) (n : ℕ) :
    (stepPolyA U p (n % p) n).leadingCoeff ≠ 0 := by
  rw [stepPolyA_leadingCoeff_eq_diag hp hU n]; exact (hU.2 n).ne_zero

/-- Exact degree `(stepPolyB L q n (n % q)).natDegree = n / q` of the remainder-component
step-line Type-II polynomial whenever `0 < q` and `L` is lower unitriangular. -/
theorem stepPolyB_natDegree_eq {q : ℕ} (hq : 0 < q) {L : Matrix ℕ ℕ ℝ}
    (hL : IsSemiLowerUnitriangular L) (n : ℕ) :
    (stepPolyB L q n (n % q)).natDegree = n / q := by
  rw [stepPolyB_mod_eq_sum hq hL.1 n]
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hd ↦
    stepSum_coeff_gt (fun k ↦ L n k) n hd) ?_
  apply Polynomial.le_natDegree_of_ne_zero
  rw [stepSum_coeff_diag (fun k ↦ L n k) n, hL.2 n]; exact one_ne_zero

/-- Monicity `LC(B_n^{(r(n, q) + 1)}) = 1` of `stepPolyB L q n (n % q)`. -/
theorem stepPolyB_monic {q : ℕ} (hq : 0 < q) {L : Matrix ℕ ℕ ℝ}
    (hL : IsSemiLowerUnitriangular L) (n : ℕ) :
    (stepPolyB L q n (n % q)).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, stepPolyB_natDegree_eq hq hL n,
    stepPolyB_mod_eq_sum hq hL.1 n, stepSum_coeff_diag (fun k ↦ L n k) n, hL.2 n]

/-- Leading-coefficient ratio formula for the subdiagonal entries of `leftBidiagFactor`:
`(L_{k+1})_{n + 1, n} = LC((A_L^{(k+1)})_n^{(r(n, p) + 1)}) /
LC((A_L^{(k)})_{n + 1}^{(r(n + 1, p) + 1)})`. -/
theorem leftBidiagFactor_subdiag_eq_leadingCoeff_div {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) {L_L U_L : ℕ → Matrix ℕ ℕ ℝ} {k : ℕ}
    (hLk : IsSemiLowerUnitriangular (L_L k)) (hUk : IsSemiNonsingUpper (U_L k))
    (hUk1 : IsSemiNonsingUpper (U_L (k + 1)))
    (hGBk : leftChristoffelMomentMatrix hq hp Δ μ k =
      semiMul (semiLowerInv (L_L k)) (semiUpperInv (U_L k)))
    (hGBk1 : leftChristoffelMomentMatrix hq hp Δ μ (k + 1) =
      semiMul (semiLowerInv (L_L (k + 1))) (semiUpperInv (U_L (k + 1)))) (n : ℕ) :
    (leftBidiagFactor L_L k) (n + 1) n =
      (stepPolyA (U_L (k + 1)) p (n % p) n).leadingCoeff /
        (stepPolyA (U_L k) p ((n + 1) % p) (n + 1)).leadingCoeff := by
  rw [stepPolyA_leadingCoeff_eq_diag hp hUk1 n, stepPolyA_leadingCoeff_eq_diag hp hUk (n + 1)]
  exact leftBidiagFactor_subdiag_eq_div hq hp Δ μ hLk hUk hUk1 hGBk hGBk1 n

/-- Leading-coefficient ratio formula for the diagonal entries of `rightBidiagFactor`:
`(U_{k+1})_{n, n} = LC((A_R^{(k)})_n^{(r(n, p) + 1)}) / LC((A_R^{(k+1)})_n^{(r(n, p) + 1)})`. -/
theorem rightBidiagFactor_diag_eq_leadingCoeff_div {p : ℕ} (hp : 0 < p)
    {U_R : ℕ → Matrix ℕ ℕ ℝ} {k : ℕ}
    (hUk : IsSemiNonsingUpper (U_R k)) (hUk1 : IsSemiNonsingUpper (U_R (k + 1))) (n : ℕ) :
    (rightBidiagFactor U_R k) n n =
      (stepPolyA (U_R k) p (n % p) n).leadingCoeff /
        (stepPolyA (U_R (k + 1)) p (n % p) n).leadingCoeff := by
  rw [stepPolyA_leadingCoeff_eq_diag hp hUk n, stepPolyA_leadingCoeff_eq_diag hp hUk1 n]
  exact rightBidiagFactor_diag_eq_div hUk hUk1 n

/-- **Left Darboux transformation** of the recurrence matrix: for `k ≤ p`,
`T_L^{(k)} = L_{k+1} ⋯ L_p U_q ⋯ U_1 L_1 ⋯ L_k`. -/
theorem leftPerturbedRecurrence_darboux {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) {L_L U_L L_R U_R : ℕ → Matrix ℕ ℕ ℝ} {k : ℕ}
    (hk : k ≤ p) (hL_L : ∀ j ≤ p, IsSemiLowerUnitriangular (L_L j))
    (hU_L : ∀ j ≤ p, IsSemiNonsingUpper (U_L j))
    (hGB_L : ∀ j ≤ p, leftChristoffelMomentMatrix hq hp Δ μ j =
      semiMul (semiLowerInv (L_L j)) (semiUpperInv (U_L j)))
    (hL_R : ∀ j ≤ q, IsSemiLowerUnitriangular (L_R j))
    (hU_R : ∀ j ≤ q, IsSemiNonsingUpper (U_R j))
    (hGB_R : ∀ j ≤ q, rightChristoffelMomentMatrix hq hp Δ μ j =
      semiMul (semiLowerInv (L_R j)) (semiUpperInv (U_R j))) :
    recurrenceMatrix (L_L k) q =
      semiMul (semiMul (semiAscProd (leftBidiagFactor L_L) k (p - k))
        (semiDescProd (rightBidiagFactor U_R) 0 q)) (semiAscProd (leftBidiagFactor L_L) 0 k) := by
  obtain ⟨h0_eq, hpq_eq⟩ := christoffel_gaussBorel_endpoints hq hp Δ μ hL_L hU_L hGB_L hL_R hU_R
    hGB_R
  have hright_q := (rightChristoffel_factorization hq hp Δ μ q hL_R hU_R hGB_R).1
  have hLk := hL_L k hk; have hL0 := hL_L 0 (Nat.zero_le p)
  have hL0_inv := semiLowerInv_isSemiLowerUnitriangular (L_L 0)
  have hLp_inv := semiLowerInv_isSemiLowerUnitriangular (L_L p)
  have htail : semiAscProd (leftBidiagFactor L_L) k (p - k) =
      semiMul (L_L k) (semiLowerInv (L_L p)) := by
    rw [semiAscProd_leftBidiagFactor_eq k (p - k) (fun j hj ↦ hL_L j (by omega)),
      Nat.add_sub_cancel' hk]
  have hhead : semiAscProd (leftBidiagFactor L_L) 0 k = semiMul (L_L 0) (semiLowerInv (L_L k)) := by
    rw [semiAscProd_leftBidiagFactor_eq 0 k (fun j hj ↦ hL_L j (by omega)), Nat.zero_add]
  calc
    recurrenceMatrix (L_L k) q
      = semiMul (semiMul (L_L k) (blockShiftMatrix ℝ q))
          (semiMul (semiMul (semiLowerInv (L_L 0)) (L_L 0)) (semiLowerInv (L_L k))) := by
        rw [semiLowerInv_semiMul hL0, one_semiMul]; rfl
    _ = semiMul (semiMul (L_L k) (semiMul (blockShiftMatrix ℝ q) (semiLowerInv (L_L 0))))
          (semiAscProd (leftBidiagFactor L_L) 0 k) := by
        rw [semiMul_assoc_of_row _ hL0_inv.isSemiRowFinite hL0.isSemiRowFinite,
          ← semiMul_assoc_of_row _
            (hLk.isSemiRowFinite.semiMul (blockShiftMatrix_isSemiRowFinite ℝ q))
            hL0_inv.isSemiRowFinite,
          semiMul_assoc_of_row _ hLk.isSemiRowFinite (blockShiftMatrix_isSemiRowFinite ℝ q), hhead]
    _ = semiMul (semiMul (semiAscProd (leftBidiagFactor L_L) k (p - k))
          (semiDescProd (rightBidiagFactor U_R) 0 q)) (semiAscProd (leftBidiagFactor L_L) 0 k) := by
        rw [h0_eq.1, hright_q, ← hpq_eq.1,
          ← semiMul_assoc_of_row _ hLk.isSemiRowFinite hLp_inv.isSemiRowFinite, htail]

/-- **Right Darboux transformation** of the recurrence matrix: for `k ≤ q`,
`T_R^{(k)} = U_k ⋯ U_1 L_1 ⋯ L_p U_q ⋯ U_{k+1}`. -/
theorem rightPerturbedRecurrence_darboux {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (Δ : Set ℝ) (μ : Fin q → Fin p → Measure ℝ) {L_L U_L L_R U_R : ℕ → Matrix ℕ ℕ ℝ} {k : ℕ}
    (hk : k ≤ q) (hL_L : ∀ j ≤ p, IsSemiLowerUnitriangular (L_L j))
    (hU_L : ∀ j ≤ p, IsSemiNonsingUpper (U_L j))
    (hGB_L : ∀ j ≤ p, leftChristoffelMomentMatrix hq hp Δ μ j =
      semiMul (semiLowerInv (L_L j)) (semiUpperInv (U_L j)))
    (hL_R : ∀ j ≤ q, IsSemiLowerUnitriangular (L_R j))
    (hU_R : ∀ j ≤ q, IsSemiNonsingUpper (U_R j))
    (hGB_R : ∀ j ≤ q, rightChristoffelMomentMatrix hq hp Δ μ j =
      semiMul (semiLowerInv (L_R j)) (semiUpperInv (U_R j))) :
    recurrenceMatrix (L_R k) q =
      semiMul (semiMul (semiDescProd (rightBidiagFactor U_R) 0 k)
        (semiAscProd (leftBidiagFactor L_L) 0 p))
        (semiDescProd (rightBidiagFactor U_R) k (q - k)) := by
  obtain ⟨h0_eq, hpq_eq⟩ := christoffel_gaussBorel_endpoints hq hp Δ μ hL_L hU_L hGB_L hL_R hU_R
    hGB_R
  have hLk := hL_R k hk; have hLk_inv := semiLowerInv_isSemiLowerUnitriangular (L_R k)
  have hL0 := hL_R 0 (Nat.zero_le q); have hL0_inv := semiLowerInv_isSemiLowerUnitriangular (L_R 0)
  have hLq_inv := semiLowerInv_isSemiLowerUnitriangular (L_R q)
  have hUhead_eq : semiDescProd (rightBidiagFactor U_R) 0 k =
      semiMul (semiMul (L_R k) (blockShiftMatrix ℝ k)) (semiLowerInv (L_R 0)) := by
    have hfac := (rightChristoffel_factorization hq hp Δ μ k (fun j hj ↦ hL_R j (by omega))
      (fun j hj ↦ hU_R j (by omega)) (fun j hj ↦ hGB_R j (by omega))).1
    rw [← one_semiMul (semiDescProd (rightBidiagFactor U_R) 0 k), ← semiMul_semiLowerInv hLk,
      semiMul_assoc_of_row _ hLk.isSemiRowFinite hLk_inv.isSemiRowFinite, ← hfac,
      ← semiMul_assoc_of_row _ hLk.isSemiRowFinite (blockShiftMatrix_isSemiRowFinite ℝ k)]
  have hLall : semiAscProd (leftBidiagFactor L_L) 0 p = semiMul (L_R 0) (semiLowerInv (L_R q)) := by
    rw [semiAscProd_leftBidiagFactor_eq 0 p (by simpa using hL_L), Nat.zero_add, h0_eq.1, hpq_eq.1]
  have hUtail : semiMul (semiLowerInv (L_R q)) (semiDescProd (rightBidiagFactor U_R) k (q - k)) =
      semiMul (blockShiftMatrix ℝ (q - k)) (semiLowerInv (L_R k)) := by
    have hfrom := rightChristoffel_factorization_from hq hp Δ μ k (q - k)
      (fun j hj ↦ hL_R j (by omega)) (fun j hj ↦ hU_R j (by omega)) (fun j hj ↦ hGB_R j (by omega))
    rw [Nat.add_sub_cancel' hk] at hfrom; exact hfrom.symm
  have hA_row := hLk.isSemiRowFinite.semiMul (blockShiftMatrix_isSemiRowFinite ℝ k)
  symm
  calc
    semiMul (semiMul (semiDescProd (rightBidiagFactor U_R) 0 k)
        (semiAscProd (leftBidiagFactor L_L) 0 p)) (semiDescProd (rightBidiagFactor U_R) k (q - k))
      = semiMul (semiMul (semiMul (L_R k) (blockShiftMatrix ℝ k)) (semiLowerInv (L_R q)))
          (semiDescProd (rightBidiagFactor U_R) k (q - k)) := by
        rw [hUhead_eq, hLall, semiMul_assoc_of_row _ hA_row hL0_inv.isSemiRowFinite,
          ← semiMul_assoc_of_row _ hL0_inv.isSemiRowFinite hL0.isSemiRowFinite,
          semiLowerInv_semiMul hL0, one_semiMul]
    _ = semiMul (semiMul (L_R k) (blockShiftMatrix ℝ k))
          (semiMul (blockShiftMatrix ℝ (q - k)) (semiLowerInv (L_R k))) := by
        rw [semiMul_assoc_of_row _ hA_row hLq_inv.isSemiRowFinite, hUtail]
    _ = recurrenceMatrix (L_R k) q := by
        rw [← semiMul_assoc_of_row _ hA_row (blockShiftMatrix_isSemiRowFinite ℝ (q - k)),
          semiMul_assoc_of_row _ hLk.isSemiRowFinite (blockShiftMatrix_isSemiRowFinite ℝ k),
          blockShiftMatrix_add, Nat.add_sub_cancel' hk, recurrenceMatrix_def]

end BidiagonalAndDarboux

end Papers.arxiv_2609_07678
