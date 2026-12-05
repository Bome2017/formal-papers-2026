module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Li, Zhouchen Lin, "Convergence Rate
   Analysis of SOAP with Arbitrary Orthogonal Projection Matrices", arXiv:2604.21616,
   https://arxiv.org/abs/2604.21616. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2604_21616.Defs

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# Matrix Norms, Orthogonal Invariance, One-Step Descent, and Conditional Jensen Helpers

Analytic and algebraic lemmas supporting the convergence rate analysis of Generalized SOAP and SOAP.

## Main declarations

1. **Elementwise nonnegativity and Frobenius / operator / entrywise L1 norm identities**:
   `entrySq_nonneg`, `entrySqrt_nonneg`, `entryFourthRoot_nonneg`, `entryAddConst_pos`,
   `frobeniusNorm_sq_eq_sum_sq`, `opNorm_le_frobeniusNorm`, `entryL1Norm_le_sqrt_mul_frobeniusNorm`,
   `frobeniusNorm_sq_entryDiv_entryFourthRoot`, `frobeniusNorm_sq_entryDiv_entrySqrt_le`,
   `frobeniusNorm_sq_entryDiv_fourthRoot_sub_le`.
2. **Orthogonal invariance and entrywise operator norm bound**:
   `frobeniusNorm_orthogonal_conj`, `frobeniusNorm_orthogonal_conj'`,
   `frobeniusInner_orthogonal_conj`, `abs_orthogonal_mul_apply_sq_le_opNorm_sq`.
3. **Nuclear-to-entrywise-L1 norm comparison and SVD tightness**:
   `nuclearNorm_le_entryL1Norm`, `nuclearNorm_orthogonal_conj`,
   `nuclearNorm_le_entryL1Norm_orthogonal_conj`,
   `entryL1Norm_orthogonal_conj_eq_nuclearNorm_of_isFullSVD`,
   `exists_orthogonal_entryL1Norm_eq_nuclearNorm`.
4. **Frobenius smoothness and deterministic one-step Generalized SOAP descent**:
   `isFrobeniusSmooth_apply_le`, `isFrobeniusSmooth_abs_sub_le`,
   `frobeniusNorm_grad_sq_le_two_mul_sub`, `grad_eq_zero_of_isFrobeniusSmooth_zero`,
   `gsoap_one_step_descent`.
5. **Conditional Jensen inequalities for square-root and inverse-square-root preconditioning**:
   `condExp_sqrt_le`, `inv_sqrt_le_condExp`.

## Source correspondence

- `SOAP.tex`:
  - Equation `\label{equ1}`: `gsoap_one_step_descent` and supporting elementwise/orthogonal lemmas.
  - Equation `\label{equ2}`: `abs_orthogonal_mul_apply_sq_le_opNorm_sq`.
  - Lemma `\label{nuclear-l1-norms}` and Section 2 SVD tightness remark (`SOAP.tex:232`):
    `nuclearNorm_le_entryL1Norm`, `nuclearNorm_orthogonal_conj`,
    `nuclearNorm_le_entryL1Norm_orthogonal_conj`,
    `entryL1Norm_orthogonal_conj_eq_nuclearNorm_of_isFullSVD`,
    `exists_orthogonal_entryL1Norm_eq_nuclearNorm`.
  - Lemma `\label{second-moment-lemma}` and Theorem `\label{main-theorem}`: `condExp_sqrt_le`,
    `inv_sqrt_le_condExp`, `entryL1Norm_le_sqrt_mul_frobeniusNorm`,
    `frobeniusNorm_grad_sq_le_two_mul_sub`, `grad_eq_zero_of_isFrobeniusSmooth_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_21616

open scoped Matrix

/-! ### 1. Elementwise Nonnegativity and Frobenius / Operator / L1 Norm Identities -/

section ElementwiseAndNorms

/-- Every entry of `entrySq X` is nonnegative. -/
theorem entrySq_nonneg {m n : Type*} (X : Matrix m n ℝ) (i : m) (j : n) :
    0 ≤ entrySq X i j := by
  rw [entrySq_apply]
  exact sq_nonneg (X i j)

/-- Every entry of `entrySqrt X` is nonnegative. -/
theorem entrySqrt_nonneg {m n : Type*} (X : Matrix m n ℝ) (i : m) (j : n) :
    0 ≤ entrySqrt X i j := by
  rw [entrySqrt_apply]
  exact Real.sqrt_nonneg (X i j)

/-- Every entry of `entryFourthRoot X` is nonnegative. -/
theorem entryFourthRoot_nonneg {m n : Type*} (X : Matrix m n ℝ) (i : m) (j : n) :
    0 ≤ entryFourthRoot X i j := by
  rw [entryFourthRoot_apply]
  exact Real.sqrt_nonneg _

/-- Adding a positive constant to a nonnegative matrix entry yields a strictly positive entry. -/
theorem entryAddConst_pos {m n : Type*} {X : Matrix m n ℝ} {c : ℝ} {i : m} {j : n}
    (hX : 0 ≤ X i j) (hc : 0 < c) : 0 < entryAddConst X c i j := by
  rw [entryAddConst_apply]
  linarith

section FrobeniusIdentities

open scoped Matrix.Norms.Frobenius

private lemma frobeniusNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobeniusNorm A := by
  rw [frobeniusNorm_eq_norm]
  exact norm_nonneg A

private lemma frobeniusInner_eq_sum_mul {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    frobeniusInner A B = ∑ i : m, ∑ j : n, A i j * B i j := by
  rw [frobeniusInner_eq_inner, Matrix.frobenius_real_inner_eq_sum_mul]

private lemma frobeniusInner_neg_right {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    frobeniusInner A (-B) = -frobeniusInner A B := by
  rw [frobeniusInner_eq_inner, frobeniusInner_eq_inner, inner_neg_right]

private lemma frobeniusInner_smul_right {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A B : Matrix m n ℝ) :
    frobeniusInner A (c • B) = c * frobeniusInner A B := by
  rw [frobeniusInner_eq_sum_mul, frobeniusInner_eq_sum_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum]

private lemma frobeniusNorm_neg_eq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNorm (-A) = frobeniusNorm A := by
  rw [frobeniusNorm_eq_norm, frobeniusNorm_eq_norm, norm_neg]

private lemma frobeniusNorm_smul_eq {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A : Matrix m n ℝ) :
    frobeniusNorm (c • A) = |c| * frobeniusNorm A := by
  rw [frobeniusNorm_eq_norm, frobeniusNorm_eq_norm, norm_smul, Real.norm_eq_abs]

private lemma frobeniusInner_eq {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    frobeniusInner A B =
      (1 / 2 : ℝ) * frobeniusNorm A ^ 2 + (1 / 2 : ℝ) * frobeniusNorm B ^ 2 -
        (1 / 2 : ℝ) * frobeniusNorm (A - B) ^ 2 := by
  rw [frobeniusInner_eq_inner, frobeniusNorm_eq_norm, frobeniusNorm_eq_norm,
    frobeniusNorm_eq_norm, norm_sub_sq_real]
  ring

/-- The squared Frobenius norm of a real matrix equals the sum of squares of its entries. -/
theorem frobeniusNorm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNorm A ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [frobeniusNorm_eq_norm, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp_rw [sq]

end FrobeniusIdentities

section OpNormVsFrobenius

open scoped Matrix.Norms.L2Operator

/-- The spectral (`L^2` operator) norm is bounded above by the Frobenius norm. -/
theorem opNorm_le_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : opNorm A ≤ frobeniusNorm A := by
  rw [opNorm_eq_norm, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (frobeniusNorm_nonneg A) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (frobeniusNorm_nonneg A) (norm_nonneg x))).mp ?_
  rw [mul_pow, frobeniusNorm_sq_eq_sum_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hrow (i : m) :
      ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A x) i‖ ^ 2 ≤
        (∑ j : n, A i j ^ 2) * ∑ j : n, ‖x j‖ ^ 2 := by
    have hval : ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A x) i =
        ∑ j : n, A i j * x j := by
      simp [Matrix.toEuclideanLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    rw [hval, Real.norm_eq_abs, sq_abs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : n ↦ A i j) (fun j : n ↦ x j)
    refine hcs.trans_eq ?_
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  calc
    ∑ i : m, ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A x) i‖ ^ 2
        ≤ ∑ i : m, (∑ j : n, A i j ^ 2) * ∑ j : n, ‖x j‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (∑ i : m, ∑ j : n, A i j ^ 2) * ∑ j : n, ‖x j‖ ^ 2 := (Finset.sum_mul _ _ _).symm

end OpNormVsFrobenius

/-- Entrywise `L^1` norm is bounded by `√(|m| * |n|)` times the Frobenius norm. -/
theorem entryL1Norm_le_sqrt_mul_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    A.entryL1Norm ≤ Real.sqrt (Fintype.card m * Fintype.card n) * frobeniusNorm A := by
  have hprod : A.entryL1Norm = ∑ p : m × n, |A p.1 p.2| := by
    rw [Matrix.entryL1Norm_def, ← Finset.sum_product']
    rfl
  have hfrob : frobeniusNorm A ^ 2 = ∑ p : m × n, |A p.1 p.2| ^ 2 := by
    rw [frobeniusNorm_sq_eq_sum_sq, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun p _ ↦ (sq_abs (A p.1 p.2)).symm
  refine (sq_le_sq₀ (Matrix.entryL1Norm_nonneg A)
    (mul_nonneg (Real.sqrt_nonneg _) (frobeniusNorm_nonneg A))).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), hprod, hfrob, ← Nat.cast_mul, ← Fintype.card_prod]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (m × n))
    (fun _ ↦ (1 : ℝ)) (fun p ↦ |A p.1 p.2|)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using hcs

private lemma frobeniusInner_entryDiv_entrySqrt {m n : Type*} [Fintype m] [Fintype n]
    (A B W : Matrix m n ℝ) :
    frobeniusInner A (entryDiv B (entrySqrt W)) =
      frobeniusInner (entryDiv A (entryFourthRoot W)) (entryDiv B (entryFourthRoot W)) := by
  rw [frobeniusInner_eq_sum_mul, frobeniusInner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [entryDiv_apply, entrySqrt_apply, entryFourthRoot_apply]
  rw [div_mul_div_comm, Real.mul_self_sqrt (Real.sqrt_nonneg (W i j)), ← mul_div_assoc]

/-- Squared Frobenius norm of `A / √√W` equals `∑ i, ∑ j, A i j ^ 2 / √(W i j)`. -/
theorem frobeniusNorm_sq_entryDiv_entryFourthRoot {m n : Type*} [Fintype m] [Fintype n]
    (A W : Matrix m n ℝ) :
    frobeniusNorm (entryDiv A (entryFourthRoot W)) ^ 2 =
      ∑ i : m, ∑ j : n, A i j ^ 2 / Real.sqrt (W i j) := by
  rw [frobeniusNorm_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [entryDiv_apply, entryFourthRoot_apply, div_pow, Real.sq_sqrt (Real.sqrt_nonneg (W i j))]

/-- Bounding `‖A / √(V + ε)‖_F^2 ≤ ‖A / √√(V + ε)‖_F^2 / √ε` when `V ≥ 0` and `ε > 0`. -/
theorem frobeniusNorm_sq_entryDiv_entrySqrt_le {m n : Type*} [Fintype m] [Fintype n]
    (A V : Matrix m n ℝ) {ε : ℝ} (hV : ∀ i j, 0 ≤ V i j) (hε : 0 < ε) :
    frobeniusNorm (entryDiv A (entrySqrt (entryAddConst V ε))) ^ 2 ≤
      frobeniusNorm (entryDiv A (entryFourthRoot (entryAddConst V ε))) ^ 2 / Real.sqrt ε := by
  rw [frobeniusNorm_sq_eq_sum_sq, frobeniusNorm_sq_entryDiv_entryFourthRoot, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [entryDiv_apply, entrySqrt_apply, entryAddConst_apply]
  have hle : Real.sqrt ε ≤ Real.sqrt (V i j + ε) :=
    Real.sqrt_le_sqrt (by linarith [hV i j])
  have hpos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hpos' : 0 < Real.sqrt (V i j + ε) := lt_of_lt_of_le hpos hle
  have hmul : Real.sqrt (V i j + ε) * Real.sqrt ε ≤
      Real.sqrt (V i j + ε) * Real.sqrt (V i j + ε) :=
    mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
  rw [Real.mul_self_sqrt (by linarith [hV i j])] at hmul
  calc
    (A i j / Real.sqrt (V i j + ε)) ^ 2
        = A i j ^ 2 / (V i j + ε) := by rw [div_pow, Real.sq_sqrt (by linarith [hV i j])]
    _ ≤ A i j ^ 2 / (Real.sqrt (V i j + ε) * Real.sqrt ε) :=
        div_le_div_of_nonneg_left (sq_nonneg (A i j)) (mul_pos hpos' hpos) hmul
    _ = A i j ^ 2 / Real.sqrt (V i j + ε) / Real.sqrt ε := by
        rw [div_div]

/-- Bounding `‖A / √√(V + ε) - B / √√(V + ε)‖_F^2 ≤ ‖A - B‖_F^2 / √ε` when `V ≥ 0` and `ε > 0`. -/
theorem frobeniusNorm_sq_entryDiv_fourthRoot_sub_le {m n : Type*} [Fintype m] [Fintype n]
    (A B V : Matrix m n ℝ) {ε : ℝ} (hV : ∀ i j, 0 ≤ V i j) (hε : 0 < ε) :
    frobeniusNorm (entryDiv A (entryFourthRoot (entryAddConst V ε)) -
      entryDiv B (entryFourthRoot (entryAddConst V ε))) ^ 2 ≤
      frobeniusNorm (A - B) ^ 2 / Real.sqrt ε := by
  rw [frobeniusNorm_sq_eq_sum_sq, frobeniusNorm_sq_eq_sum_sq, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.sub_apply, entryDiv_apply, entryFourthRoot_apply, entryAddConst_apply]
  rw [← sub_div, div_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hpos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hle : Real.sqrt ε ≤ Real.sqrt (V i j + ε) :=
    Real.sqrt_le_sqrt (by linarith [hV i j])
  exact div_le_div_of_nonneg_left (sq_nonneg (A i j - B i j)) hpos hle

end ElementwiseAndNorms

/-! ### 2. Orthogonal Invariance and Entrywise Spectral Bound -/

section OrthogonalInvariance

section FrobeniusOrthogonal

open scoped Matrix.Norms.Frobenius

/-- Orthogonal conjugation `Pᵀ * A * Q` preserves the Frobenius norm. -/
theorem frobeniusNorm_orthogonal_conj {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (P : Matrix.orthogonalGroup m ℝ) (Q : Matrix.orthogonalGroup n ℝ) (A : Matrix m n ℝ) :
    frobeniusNorm ((P : Matrix m m ℝ)ᵀ * A * (Q : Matrix n n ℝ)) = frobeniusNorm A := by
  rw [frobeniusNorm_eq_norm, frobeniusNorm_eq_norm]
  have hP : (P : Matrix m m ℝ)ᵀ =
      ((Matrix.UnitaryGroup.transpose P : Matrix.unitaryGroup m ℝ) : Matrix m m ℝ) := rfl
  rw [hP, Matrix.frobenius_norm_mul_unitary, Matrix.frobenius_norm_unitary_mul]

/-- Orthogonal conjugation `P * A * Qᵀ` preserves the Frobenius norm. -/
theorem frobeniusNorm_orthogonal_conj' {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (P : Matrix.orthogonalGroup m ℝ) (Q : Matrix.orthogonalGroup n ℝ) (A : Matrix m n ℝ) :
    frobeniusNorm ((P : Matrix m m ℝ) * A * (Q : Matrix n n ℝ)ᵀ) = frobeniusNorm A := by
  rw [frobeniusNorm_eq_norm, frobeniusNorm_eq_norm]
  have hQ : (Q : Matrix n n ℝ)ᵀ =
      ((Matrix.UnitaryGroup.transpose Q : Matrix.unitaryGroup n ℝ) : Matrix n n ℝ) := rfl
  rw [hQ, Matrix.frobenius_norm_mul_unitary, Matrix.frobenius_norm_unitary_mul]

/-- Adjoint identity for the Frobenius inner product under orthogonal conjugation:
`⟪A, P * B * Qᵀ⟫_F = ⟪Pᵀ * A * Q, B⟫_F`. -/
theorem frobeniusInner_orthogonal_conj {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (P : Matrix.orthogonalGroup m ℝ) (Q : Matrix.orthogonalGroup n ℝ) (A B : Matrix m n ℝ) :
    frobeniusInner A ((P : Matrix m m ℝ) * B * (Q : Matrix n n ℝ)ᵀ) =
      frobeniusInner ((P : Matrix m m ℝ)ᵀ * A * (Q : Matrix n n ℝ)) B := by
  rw [frobeniusInner_eq_inner, frobeniusInner_eq_inner,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  have htr : ((P : Matrix m m ℝ)ᵀ * A * (Q : Matrix n n ℝ))ᵀ =
      (Q : Matrix n n ℝ)ᵀ * Aᵀ * (P : Matrix m m ℝ) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [htr, ← Matrix.mul_assoc Aᵀ ((P : Matrix m m ℝ) * B) (Q : Matrix n n ℝ)ᵀ,
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

end FrobeniusOrthogonal

section L2OpOrthogonal

open scoped Matrix.Norms.L2Operator

private lemma abs_apply_le_l2_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (i : m) (j : n) : |M i j| ≤ ‖M‖ := by
  let e : EuclideanSpace ℝ n := PiLp.single 2 j (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hmul : ‖(EuclideanSpace.equiv m ℝ).symm (M *ᵥ e)‖ ≤ ‖M‖ * ‖e‖ := M.l2_opNorm_mulVec e
  have hle : |M i j| ≤ ‖(EuclideanSpace.equiv m ℝ).symm (M *ᵥ e)‖ := by
    simpa [e, Matrix.mulVec_single, Real.norm_eq_abs] using
      PiLp.norm_apply_le ((EuclideanSpace.equiv m ℝ).symm (M *ᵥ e)) i
  exact hle.trans (hmul.trans_eq (by rw [he, mul_one]))

/-- Every entry of `Pᵀ * A * Q` has squared magnitude at most `opNorm A ^ 2`. -/
theorem abs_orthogonal_mul_apply_sq_le_opNorm_sq {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (P : Matrix.orthogonalGroup m ℝ) (Q : Matrix.orthogonalGroup n ℝ) (A : Matrix m n ℝ)
    (i : m) (j : n) :
    |((P : Matrix m m ℝ)ᵀ * A * (Q : Matrix n n ℝ)) i j| ^ 2 ≤ opNorm A ^ 2 := by
  have hP : (P : Matrix m m ℝ)ᵀ =
      ((Matrix.UnitaryGroup.transpose P : Matrix.unitaryGroup m ℝ) : Matrix m m ℝ) := rfl
  have hle : |((P : Matrix m m ℝ)ᵀ * A * (Q : Matrix n n ℝ)) i j| ≤ opNorm A := by
    rw [opNorm_eq_norm]
    refine (abs_apply_le_l2_opNorm ((P : Matrix m m ℝ)ᵀ * A * (Q : Matrix n n ℝ)) i j).trans_eq ?_
    rw [hP, Matrix.l2_opNorm_mul_unitary, Matrix.l2_opNorm_unitary_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) hle 2

end L2OpOrthogonal

end OrthogonalInvariance

/-! ### 3. Nuclear-to-Entrywise-L1 Norm Comparison -/

section NuclearVsEntryL1

private lemma nuclearNorm_sum_le {ι m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (s : Finset ι) (f : ι → Matrix m n ℝ) :
    Matrix.nuclearNorm (∑ k ∈ s, f k) ≤ ∑ k ∈ s, Matrix.nuclearNorm (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact (Matrix.nuclearNorm_add_le _ _).trans (add_le_add_right ih _)

private lemma norm_toLp_single_one {p : Type*} [Fintype p] [DecidableEq p] (i : p) :
    ‖WithLp.toLp 2 (Pi.single (M := fun _ : p ↦ ℝ) i (1 : ℝ))‖ = 1 := by
  rw [PiLp.norm_eq_of_L2]
  simp only [Pi.single_apply, Real.norm_eq_abs]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    simp [hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The nuclear norm of any real matrix is bounded above by its entrywise `L^1` norm. -/
theorem nuclearNorm_le_entryL1Norm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : Matrix.nuclearNorm A ≤ A.entryL1Norm := by
  classical
  have hdecomp : A = ∑ i : m, ∑ j : n,
      A i j • Matrix.vecMulVec (Pi.single (M := fun _ : m ↦ ℝ) i (1 : ℝ))
        (Pi.single (M := fun _ : n ↦ ℝ) j (1 : ℝ)) := by
    ext i₀ j₀
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.single_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj
        simp [hj.symm]
      · intro hj₀
        exact absurd (Finset.mem_univ j₀) hj₀
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [hi.symm]
    · intro hi₀
      exact absurd (Finset.mem_univ i₀) hi₀
  conv_lhs => rw [hdecomp]
  rw [Matrix.entryL1Norm_def]
  refine (nuclearNorm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (nuclearNorm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [Matrix.nuclearNorm_smul, Matrix.nuclearNorm_vecMulVec,
    norm_toLp_single_one i, norm_toLp_single_one j, mul_one, mul_one]

/-- Orthogonal conjugation `Pᵀ * A * Q` preserves `Matrix.nuclearNorm`. -/
theorem nuclearNorm_orthogonal_conj {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (P : Matrix.orthogonalGroup m ℝ) (Q : Matrix.orthogonalGroup n ℝ) (A : Matrix m n ℝ) :
    Matrix.nuclearNorm ((P : Matrix m m ℝ)ᵀ * A * (Q : Matrix n n ℝ)) =
      Matrix.nuclearNorm A := by
  have hP : ((P : Matrix m m ℝ)ᵀ)ᵀ * (P : Matrix m m ℝ)ᵀ = 1 := by
    rw [Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff m ℝ).mp P.2
  have hQ : ((Q : Matrix n n ℝ)ᵀ)ᵀ * (Q : Matrix n n ℝ)ᵀ = 1 := by
    rw [Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff n ℝ).mp Q.2
  conv_lhs => rw [← Matrix.transpose_transpose (Q : Matrix n n ℝ)]
  rw [Matrix.nuclearNorm_mul_transpose_of_transpose_mul_self hQ,
    Matrix.nuclearNorm_mul_left_of_transpose_mul_self hP]

/-- The nuclear norm of `A` is bounded above by the entrywise `L^1` norm of `Pᵀ * A * Q`. -/
theorem nuclearNorm_le_entryL1Norm_orthogonal_conj {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (P : Matrix.orthogonalGroup m ℝ) (Q : Matrix.orthogonalGroup n ℝ) (A : Matrix m n ℝ) :
    Matrix.nuclearNorm A ≤ ((P : Matrix m m ℝ)ᵀ * A * (Q : Matrix n n ℝ)).entryL1Norm := by
  rw [← nuclearNorm_orthogonal_conj P Q A]
  exact nuclearNorm_le_entryL1Norm _

/-- **SVD tightness of the projected `L^1` norm**: when `D : Matrix.FullSVD m n` is a full
singular value decomposition of `A`, projecting by the left and right singular vector matrices `D.U`
and `D.V` achieves exact equality `(D.Uᵀ * A * D.V).entryL1Norm = A.nuclearNorm`. -/
theorem entryL1Norm_orthogonal_conj_eq_nuclearNorm_of_isFullSVD {m n : ℕ}
    {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) :
    (D.Uᵀ * A * D.V).entryL1Norm = Matrix.nuclearNorm A := by
  rcases (Matrix.FullSVD.isFullSVD_iff D A).mp hD with ⟨hU, hV, hs, _, hA⟩
  have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
  have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  have hconj : D.Uᵀ * A * D.V = D.sigmaMatrix := by
    rw [hA, Matrix.FullSVD.eval_def]
    calc D.Uᵀ * (D.U * D.sigmaMatrix * D.Vᵀ) * D.V
        = (D.Uᵀ * D.U) * D.sigmaMatrix * (D.Vᵀ * D.V) := by simp only [Matrix.mul_assoc]
      _ = D.sigmaMatrix := by rw [hUtU, hVtV, Matrix.one_mul, Matrix.mul_one]
  rw [hconj, hD.toOrderedThinSVD.1.nuclearNorm_eq, Matrix.entryL1Norm_def]
  have hrow : ∀ i : Fin m,
      ∑ j : Fin n, |D.sigmaMatrix i j| =
        if hi : i.1 < min m n then D.s ⟨i.1, hi⟩ else 0 := by
    intro i
    split_ifs with hi
    · have hj : i.1 < n := (Nat.lt_min.mp hi).2
      rw [Finset.sum_eq_single ⟨i.1, hj⟩]
      · simp only [Matrix.FullSVD.sigmaMatrix_apply, dite_true, abs_of_nonneg (hs ⟨i.1, hi⟩)]
      · intro j _ hne
        have hij : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h.symm)
        simp [Matrix.FullSVD.sigmaMatrix_apply, hij]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hij : i.1 ≠ j.1 := fun h ↦ hi (Nat.lt_min.mpr ⟨i.2, h ▸ j.2⟩)
      simp [Matrix.FullSVD.sigmaMatrix_apply, hij]
  simp_rw [hrow]
  let emb : Fin (min m n) ↪ Fin m :=
    ⟨Fin.castLE (min_le_left m n), Fin.castLE_injective (min_le_left m n)⟩
  have hsub : ∑ i : Fin m, (if hi : i.1 < min m n then D.s ⟨i.1, hi⟩ else 0) =
      ∑ i ∈ Finset.univ.map emb, (if hi : i.1 < min m n then D.s ⟨i.1, hi⟩ else 0) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi_not ↦ ?_).symm
    have hnot : ¬ i.1 < min m n := fun hlt ↦
      hi_not (Finset.mem_map.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hnot]
  rw [hsub, Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [emb, k.2]

/-- For every real matrix `A : Matrix (Fin m) (Fin n) ℝ`, there exist orthogonal matrices `P` and
`Q` (given by the left and right singular vector matrices of `A`) such that
`((P : Matrix (Fin m) (Fin m) ℝ)ᵀ * A * (Q : Matrix (Fin n) (Fin n) ℝ)).entryL1Norm =`
`Matrix.nuclearNorm A`. -/
theorem exists_orthogonal_entryL1Norm_eq_nuclearNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (P : Matrix.orthogonalGroup (Fin m) ℝ) (Q : Matrix.orthogonalGroup (Fin n) ℝ),
      ((P : Matrix (Fin m) (Fin m) ℝ)ᵀ * A *
        (Q : Matrix (Fin n) (Fin n) ℝ)).entryL1Norm = Matrix.nuclearNorm A := by
  have hD := Matrix.isFullSVD_canonicalFullSVD A
  rcases (Matrix.FullSVD.isFullSVD_iff _ A).mp hD with ⟨hU, hV, _, _, _⟩
  exact ⟨⟨_, hU⟩, ⟨_, hV⟩, entryL1Norm_orthogonal_conj_eq_nuclearNorm_of_isFullSVD hD⟩

end NuclearVsEntryL1

/-! ### 4. Frobenius Smoothness and Deterministic One-Step Descent -/

section SmoothnessAndDescent

section SmoothnessHelpers

open scoped Matrix.Norms.Frobenius

private lemma isFrobeniusSmooth_nonneg {m n : Type*} [Fintype m] [Fintype n]
    {L : ℝ} {f : Matrix m n ℝ → ℝ} {gradF : Matrix m n ℝ → Matrix m n ℝ}
    (hf : IsFrobeniusSmooth L f gradF) : 0 ≤ L :=
  (isFrobeniusSmooth_iff.mp hf).nonneg

/-- Quadratic upper bound for Frobenius `L`-smooth functions:
`f Y ≤ f X + frobeniusInner (gradF X) (Y - X) + (L / 2) * frobeniusNorm (Y - X) ^ 2`. -/
theorem isFrobeniusSmooth_apply_le {m n : Type*} [Fintype m] [Fintype n]
    {L : ℝ} {f : Matrix m n ℝ → ℝ} {gradF : Matrix m n ℝ → Matrix m n ℝ}
    (hf : IsFrobeniusSmooth L f gradF) (X Y : Matrix m n ℝ) :
    f Y ≤ f X + frobeniusInner (gradF X) (Y - X) + L / 2 * frobeniusNorm (Y - X) ^ 2 := by
  rw [frobeniusInner_eq_inner, frobeniusNorm_eq_norm]
  exact (isFrobeniusSmooth_iff.mp hf).apply_le_add_inner_add_div_norm_sq X Y

/-- Quadratic smoothness sandwich for Frobenius `L`-smooth functions:
`|f Y - f X - frobeniusInner (gradF X) (Y - X)| ≤ (L / 2) * frobeniusNorm (Y - X) ^ 2`. -/
theorem isFrobeniusSmooth_abs_sub_le {m n : Type*} [Fintype m] [Fintype n]
    {L : ℝ} {f : Matrix m n ℝ → ℝ} {gradF : Matrix m n ℝ → Matrix m n ℝ}
    (hf : IsFrobeniusSmooth L f gradF) (X Y : Matrix m n ℝ) :
    |f Y - f X - frobeniusInner (gradF X) (Y - X)| ≤ L / 2 * frobeniusNorm (Y - X) ^ 2 := by
  rw [frobeniusInner_eq_inner, frobeniusNorm_eq_norm]
  exact (isFrobeniusSmooth_iff.mp hf).abs_sub_sub_inner_le X Y

/-- Self-bounding gradient inequality for `L`-smooth functions bounded below by `fStar`:
`frobeniusNorm (gradF X) ^ 2 ≤ 2 * L * (f X - fStar)` for `0 < L`. -/
theorem frobeniusNorm_grad_sq_le_two_mul_sub {m n : Type*} [Fintype m] [Fintype n]
    {L fStar : ℝ} {f : Matrix m n ℝ → ℝ} {gradF : Matrix m n ℝ → Matrix m n ℝ}
    (hf : IsFrobeniusSmooth L f gradF) (hL : 0 < L) (hlow : ∀ Y, fStar ≤ f Y)
    (X : Matrix m n ℝ) :
    frobeniusNorm (gradF X) ^ 2 ≤ 2 * L * (f X - fStar) := by
  have hquad := isFrobeniusSmooth_apply_le hf X (X - L⁻¹ • gradF X)
  rw [sub_sub_cancel_left, frobeniusInner_neg_right, frobeniusInner_smul_right,
    frobeniusInner_eq_inner, real_inner_self_eq_norm_sq, ← frobeniusNorm_eq_norm,
    frobeniusNorm_neg_eq, frobeniusNorm_smul_eq, abs_of_nonneg (inv_nonneg.mpr hL.le),
    mul_pow] at hquad
  have h1 : fStar ≤ f X - L⁻¹ * frobeniusNorm (gradF X) ^ 2 +
      L / 2 * ((L⁻¹) ^ 2 * frobeniusNorm (gradF X) ^ 2) := by
    linarith [hlow (X - L⁻¹ • gradF X)]
  have h2 : L⁻¹ * frobeniusNorm (gradF X) ^ 2 -
      L / 2 * ((L⁻¹) ^ 2 * frobeniusNorm (gradF X) ^ 2) =
      frobeniusNorm (gradF X) ^ 2 / (2 * L) := by
    have hL_ne : L ≠ 0 := hL.ne'
    field_simp
    ring
  have hdiv : frobeniusNorm (gradF X) ^ 2 / (2 * L) ≤ f X - fStar := by linarith
  exact ((div_le_iff₀ (mul_pos two_pos hL)).mp hdiv).trans_eq (mul_comm _ _)

/-- A `0`-smooth function bounded below by `fStar` has identically zero gradient. -/
theorem grad_eq_zero_of_isFrobeniusSmooth_zero {m n : Type*} [Fintype m] [Fintype n]
    {fStar : ℝ} {f : Matrix m n ℝ → ℝ} {gradF : Matrix m n ℝ → Matrix m n ℝ}
    (hf : IsFrobeniusSmooth 0 f gradF) (hlow : ∀ Y, fStar ≤ f Y)
    (X : Matrix m n ℝ) :
    gradF X = 0 := by
  by_contra hne
  have hnorm_pos : 0 < frobeniusNorm (gradF X) := by
    rw [frobeniusNorm_eq_norm]
    exact norm_pos_iff.mpr hne
  have hsq_pos : 0 < frobeniusNorm (gradF X) ^ 2 := sq_pos_of_pos hnorm_pos
  let t : ℝ := (f X - fStar + 1) / frobeniusNorm (gradF X) ^ 2
  let Y : Matrix m n ℝ := X - t • gradF X
  have hquad := isFrobeniusSmooth_apply_le hf X Y
  have hsub : Y - X = -(t • gradF X) := by simp [Y]
  rw [hsub, frobeniusInner_neg_right, frobeniusInner_smul_right, frobeniusInner_eq_inner,
    real_inner_self_eq_norm_sq, ← frobeniusNorm_eq_norm] at hquad
  have hcancel : t * frobeniusNorm (gradF X) ^ 2 = f X - fStar + 1 :=
    div_mul_cancel₀ _ hsq_pos.ne'
  linarith [hlow Y]

end SmoothnessHelpers

/-- Deterministic one-step descent inequality for Generalized SOAP when `L * η ≤ √ε / 2`. -/
theorem gsoap_one_step_descent {m n : ℕ} {Ω : Type*}
    (cfg : GSOAP) (X₁ : Matrix (Fin m) (Fin n) ℝ)
    (gradOracle : ℕ → Matrix (Fin m) (Fin n) ℝ → Ω → Matrix (Fin m) (Fin n) ℝ)
    (P : ℕ → Ω → Matrix.orthogonalGroup (Fin m) ℝ)
    (Q : ℕ → Ω → Matrix.orthogonalGroup (Fin n) ℝ)
    {L : ℝ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradF : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hf : IsFrobeniusSmooth L f gradF)
    (hε : 0 < cfg.eps) (hη : 0 ≤ cfg.eta) (hstep : L * cfg.eta ≤ Real.sqrt cfg.eps / 2)
    {k : ℕ} (hk : 1 ≤ k) (ω : Ω)
    (hV : ∀ i j, 0 ≤ gsoapV cfg X₁ gradOracle P Q k ω i j) :
    f (gsoapX cfg X₁ gradOracle P Q (k + 1) ω) - f (gsoapX cfg X₁ gradOracle P Q k ω) ≤
      -(cfg.eta / 2) * frobeniusNorm
        (entryDiv
          ((P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)ᵀ *
            gradF (gsoapX cfg X₁ gradOracle P Q k ω) *
            (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ))
          (entryFourthRoot (entryAddConst (gsoapV cfg X₁ gradOracle P Q k ω) cfg.eps))) ^ 2 -
      (cfg.eta / 4) * frobeniusNorm
        (entryDiv
          (gsoapMProj cfg X₁ gradOracle P Q k ω)
          (entryFourthRoot (entryAddConst (gsoapV cfg X₁ gradOracle P Q k ω) cfg.eps))) ^ 2 +
      cfg.eta / (2 * Real.sqrt cfg.eps) *
        frobeniusNorm (gradF (gsoapX cfg X₁ gradOracle P Q k ω) -
          gsoapM cfg X₁ gradOracle P Q k ω) ^ 2 := by
  set Xk := gsoapX cfg X₁ gradOracle P Q k ω
  set Xk1 := gsoapX cfg X₁ gradOracle P Q (k + 1) ω
  set Mk := gsoapM cfg X₁ gradOracle P Q k ω
  set Mproj := gsoapMProj cfg X₁ gradOracle P Q k ω
  set Vk := gsoapV cfg X₁ gradOracle P Q k ω
  set Pk1 : Matrix (Fin m) (Fin m) ℝ := (P (k - 1) ω : Matrix (Fin m) (Fin m) ℝ)
  set Qk1 : Matrix (Fin n) (Fin n) ℝ := (Q (k - 1) ω : Matrix (Fin n) (Fin n) ℝ)
  set gradProj := Pk1ᵀ * gradF Xk * Qk1
  set denom2 := entrySqrt (entryAddConst Vk cfg.eps)
  set denom4 := entryFourthRoot (entryAddConst Vk cfg.eps)
  set stepMat := entryDiv Mproj denom2
  have hL : 0 ≤ L := isFrobeniusSmooth_nonneg hf
  have hsqrt_pos : 0 < Real.sqrt cfg.eps := Real.sqrt_pos.mpr hε
  have hdiff : Xk1 - Xk = -(cfg.eta • (Pk1 * stepMat * Qk1ᵀ)) := by
    change gsoapX cfg X₁ gradOracle P Q (k + 1) ω - Xk = _
    rw [gsoapX_step cfg X₁ gradOracle P Q hk ω, sub_sub_cancel_left]
  have hsmooth := isFrobeniusSmooth_apply_le hf Xk Xk1
  rw [hdiff, frobeniusInner_neg_right, frobeniusInner_smul_right,
    frobeniusInner_orthogonal_conj (P (k - 1) ω) (Q (k - 1) ω) (gradF Xk) stepMat,
    frobeniusInner_entryDiv_entrySqrt gradProj Mproj (entryAddConst Vk cfg.eps),
    frobeniusNorm_neg_eq, frobeniusNorm_smul_eq, mul_pow, sq_abs,
    frobeniusNorm_orthogonal_conj' (P (k - 1) ω) (Q (k - 1) ω) stepMat] at hsmooth
  have hpol : -cfg.eta * frobeniusInner (entryDiv gradProj denom4) (entryDiv Mproj denom4) =
      -(cfg.eta / 2) * frobeniusNorm (entryDiv gradProj denom4) ^ 2 -
        (cfg.eta / 2) * frobeniusNorm (entryDiv Mproj denom4) ^ 2 +
        (cfg.eta / 2) * frobeniusNorm (entryDiv gradProj denom4 - entryDiv Mproj denom4) ^ 2 := by
    rw [frobeniusInner_eq (entryDiv gradProj denom4) (entryDiv Mproj denom4)]
    ring
  have hquad_bd : L / 2 * (cfg.eta ^ 2 * frobeniusNorm stepMat ^ 2) ≤
      (L * cfg.eta ^ 2 / (2 * Real.sqrt cfg.eps)) *
        frobeniusNorm (entryDiv Mproj denom4) ^ 2 := by
    have h1 := frobeniusNorm_sq_entryDiv_entrySqrt_le Mproj Vk hV hε
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (div_nonneg hL zero_le_two) (sq_nonneg cfg.eta))
    calc
      L / 2 * (cfg.eta ^ 2 * frobeniusNorm stepMat ^ 2)
          = L / 2 * cfg.eta ^ 2 * frobeniusNorm stepMat ^ 2 := by ring
      _ ≤ L / 2 * cfg.eta ^ 2 *
          (frobeniusNorm (entryDiv Mproj denom4) ^ 2 / Real.sqrt cfg.eps) := h2
      _ = (L * cfg.eta ^ 2 / (2 * Real.sqrt cfg.eps)) *
          frobeniusNorm (entryDiv Mproj denom4) ^ 2 := by ring
  have hsub_bd : (cfg.eta / 2) *
      frobeniusNorm (entryDiv gradProj denom4 - entryDiv Mproj denom4) ^ 2 ≤
      cfg.eta / (2 * Real.sqrt cfg.eps) * frobeniusNorm (gradF Xk - Mk) ^ 2 := by
    have h1 := frobeniusNorm_sq_entryDiv_fourthRoot_sub_le gradProj Mproj Vk hV hε
    have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hη zero_le_two)
    have hconj : frobeniusNorm (gradProj - Mproj) = frobeniusNorm (gradF Xk - Mk) := by
      have hmat : gradProj - Mproj = Pk1ᵀ * (gradF Xk - Mk) * Qk1 := by
        simp only [gradProj, Mproj, gsoapMProj_def, Pk1, Qk1, Mk, Matrix.mul_sub, Matrix.sub_mul]
      rw [hmat, frobeniusNorm_orthogonal_conj (P (k - 1) ω) (Q (k - 1) ω) (gradF Xk - Mk)]
    rw [hconj] at h2
    refine h2.trans_eq ?_
    ring
  have hcoef : L * cfg.eta ^ 2 / (2 * Real.sqrt cfg.eps) ≤ cfg.eta / 4 := by
    have hmul : L * cfg.eta * cfg.eta ≤ (Real.sqrt cfg.eps / 2) * cfg.eta :=
      mul_le_mul_of_nonneg_right hstep hη
    rw [div_le_div_iff₀ (mul_pos two_pos hsqrt_pos) (by norm_num)]
    have hring1 : L * cfg.eta ^ 2 * 4 = 4 * (L * cfg.eta * cfg.eta) := by ring
    have hring2 : cfg.eta * (2 * Real.sqrt cfg.eps) = 4 * ((Real.sqrt cfg.eps / 2) * cfg.eta) := by
      ring
    linarith
  have hmid : -(cfg.eta / 2) * frobeniusNorm (entryDiv Mproj denom4) ^ 2 +
      (L * cfg.eta ^ 2 / (2 * Real.sqrt cfg.eps)) * frobeniusNorm (entryDiv Mproj denom4) ^ 2 ≤
      -(cfg.eta / 4) * frobeniusNorm (entryDiv Mproj denom4) ^ 2 := by
    have hle := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (frobeniusNorm (entryDiv Mproj denom4)))
    linarith
  linarith

end SmoothnessAndDescent

/-! ### 5. Conditional Jensen Helpers -/

section ConditionalJensen

open MeasureTheory

private lemma concaveOn_sqrt_Ici : ConcaveOn ℝ (Set.Ici (0 : ℝ)) Real.sqrt := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [Set.mem_Ici] at hx hy
  simp only [smul_eq_mul]
  refine (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt (by positivity), add_sq, mul_pow, mul_pow,
    Real.sq_sqrt hx, Real.sq_sqrt hy]
  have h2 := two_mul_le_add_sq (Real.sqrt x) (Real.sqrt y)
  rw [Real.sq_sqrt hx, Real.sq_sqrt hy] at h2
  have hmul : 2 * (a * Real.sqrt x) * (b * Real.sqrt y) ≤ a * b * (x + y) := by
    calc
      2 * (a * Real.sqrt x) * (b * Real.sqrt y)
          = (a * b) * (2 * Real.sqrt x * Real.sqrt y) := by ring
      _ ≤ (a * b) * (x + y) := mul_le_mul_of_nonneg_left h2 (mul_nonneg ha hb)
  have hid : a ^ 2 * x + a * b * (x + y) + b ^ 2 * y = (a + b) * (a * x + b * y) := by ring
  rw [hab, one_mul] at hid
  linarith

private lemma convexOn_inv_sqrt_Ici {ε : ℝ} (hε : 0 < ε) :
    ConvexOn ℝ (Set.Ici ε) (fun x : ℝ ↦ (Real.sqrt x)⁻¹) := by
  refine ⟨convex_Ici ε, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [Set.mem_Ici] at hx hy
  simp only [smul_eq_mul]
  have hx0 : 0 ≤ x := hε.le.trans hx
  have hy0 : 0 ≤ y := hε.le.trans hy
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr (hε.trans_le hx)
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr (hε.trans_le hy)
  have hlin_pos : 0 < a * Real.sqrt x + b * Real.sqrt y := by
    have hse : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    have hle : Real.sqrt ε ≤ a * Real.sqrt x + b * Real.sqrt y := by
      calc
        Real.sqrt ε = (a + b) * Real.sqrt ε := by rw [hab, one_mul]
        _ = a * Real.sqrt ε + b * Real.sqrt ε := by ring
        _ ≤ a * Real.sqrt x + b * Real.sqrt y :=
          add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx) ha)
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hy) hb)
    exact hse.trans_le hle
  have hconc : a * Real.sqrt x + b * Real.sqrt y ≤ Real.sqrt (a * x + b * y) := by
    simpa only [smul_eq_mul] using concaveOn_sqrt_Ici.2 hx0 hy0 ha hb hab
  have hstep1 : (Real.sqrt (a * x + b * y))⁻¹ ≤ (a * Real.sqrt x + b * Real.sqrt y)⁻¹ :=
    inv_anti₀ hlin_pos hconc
  have hstep2 : (a * Real.sqrt x + b * Real.sqrt y)⁻¹ ≤
      a * (Real.sqrt x)⁻¹ + b * (Real.sqrt y)⁻¹ := by
    rw [inv_eq_one_div, div_le_iff₀ hlin_pos]
    have hprod : 0 < Real.sqrt x * Real.sqrt y := mul_pos hsx hsy
    refine (mul_le_mul_iff_left₀ hprod).mp ?_
    have hsq : 0 ≤ a * b * (Real.sqrt x - Real.sqrt y) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hid : (a * (Real.sqrt x)⁻¹ + b * (Real.sqrt y)⁻¹) *
        (a * Real.sqrt x + b * Real.sqrt y) * (Real.sqrt x * Real.sqrt y) =
        (a + b) ^ 2 * (Real.sqrt x * Real.sqrt y) + a * b * (Real.sqrt x - Real.sqrt y) ^ 2 := by
      field_simp
      ring
    rw [hid, hab, one_pow, one_mul]
    linarith
  exact hstep1.trans hstep2

/-- Conditional Jensen's inequality for `Real.sqrt` on `[0, ∞)`:
`𝔼[√f | m] ≤ √(𝔼[f | m])` almost surely when `0 ≤ f` a.e. and `f`, `√f` are integrable. -/
theorem condExp_sqrt_le {α : Type*} {m mα : MeasurableSpace α} {μ : Measure α}
    (hm : m ≤ mα) [SigmaFinite (μ.trim hm)] {f : α → ℝ}
    (hf_nonneg : ∀ᵐ a ∂μ, 0 ≤ f a) (hf_int : Integrable f μ)
    (hsqrt_int : Integrable (fun a ↦ Real.sqrt (f a)) μ) :
    μ[fun a ↦ Real.sqrt (f a) | m] ≤ᵐ[μ] fun a ↦ Real.sqrt (μ[f | m] a) :=
  concaveOn_sqrt_Ici.condExp_map_le hm
    Real.continuous_sqrt.continuousOn.upperSemicontinuousOn
    hf_nonneg isClosed_Ici hf_int hsqrt_int

/-- Conditional Jensen's inequality for `x ↦ (√x)⁻¹` on `[ε, ∞)` (`0 < ε`):
`(√(𝔼[f | m]))⁻¹ ≤ 𝔼[(√f)⁻¹ | m]` almost surely when `ε ≤ f` a.e. and `f`, `(√f)⁻¹` are
integrable. -/
theorem inv_sqrt_le_condExp {α : Type*} {m mα : MeasurableSpace α} {μ : Measure α}
    (hm : m ≤ mα) [SigmaFinite (μ.trim hm)] {f : α → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf_ge : ∀ᵐ a ∂μ, ε ≤ f a) (hf_int : Integrable f μ)
    (hinv_int : Integrable (fun a ↦ (Real.sqrt (f a))⁻¹) μ) :
    (fun a ↦ (Real.sqrt (μ[f | m] a))⁻¹) ≤ᵐ[μ] μ[fun a ↦ (Real.sqrt (f a))⁻¹ | m] := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (Real.sqrt x)⁻¹) (Set.Ici ε) :=
    Real.continuous_sqrt.continuousOn.inv₀ fun x hx ↦
      (Real.sqrt_pos.mpr (hε.trans_le hx)).ne'
  exact (convexOn_inv_sqrt_Ici hε).map_condExp_le hm hcont.lowerSemicontinuousOn
    hf_ge isClosed_Ici hf_int hinv_int

end ConditionalJensen

end Papers.arxiv_2604_21616

end
