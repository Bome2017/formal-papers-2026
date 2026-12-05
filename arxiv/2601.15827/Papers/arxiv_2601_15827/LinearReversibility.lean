module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuntal Banerjee, Anubrato Bhattacharyya,
   Krishnendu Gongopadhyay, Subhamoy Mondal, "Reversibility and symmetry of affine toral
   automorphisms", arXiv:2601.15827 (v2), https://arxiv.org/abs/2601.15827. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Torsion.RealElement
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Papers.arxiv_2601_15827.Preliminaries
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Reversibility in `GL(2, ℤ)` and `PGL(2, ℤ)`

This module formalizes Section 3 of *Reversibility and symmetry of affine toral automorphisms*
(`arXiv:2601.15827v2`): classification of involutions in `GL (Fin 2) ℤ`, reversibility
(`IsRealElem`) and sign invariance in `GL (Fin 2) ℤ`, Möbius fixed-point characterization of
hyperbolic reversibility in `PGL2Z` on `OnePoint ℝ`, and strong reversibility
(`IsStronglyRealElem`) in `GL (Fin 2) ℤ`.

## Main declarations

* `Papers.arxiv_2601_15827.mkGL2`, `matNegOne`, `matSwap`, `matRefl`, `matRot`
* `Papers.arxiv_2601_15827.gl2_det_conj`, `gl2_det_inv_conj`, `gl2_trace_conj`,
  `gl2_trace_inv_conj`, `gl2_pow_two_of_trace_zero`, `gl2_diag_of_one_zero_eq_zero`,
  `conj_shear_upper`, `exists_nearest_half_mul`, `quadForm`, `quadForm_conj`,
  `exists_conj_quadForm_min`
* `Papers.arxiv_2601_15827.gl2Z_involution_classification`, `gl2Z_isRealElem_iff`,
  `gl2Z_isRealElem_neg_iff`, `gl2Z_isStronglyRealElem_neg_iff`
* `Papers.arxiv_2601_15827.PGL2Z`, `pgl2ZToReal`, `mobiusAct`, `pglMobiusAct`,
  `involutionI1`, `involutionI2`, `negMobius`, `IsReciprocalPair`, `IsSymmetricPair`,
  `IsMobiusFixedPoint`
* `Papers.arxiv_2601_15827.pgl2Z_isRealElem_iff_of_isHyperbolic`
* `Papers.arxiv_2601_15827.gl2Z_isStronglyRealElem_of_isElliptic`,
  `gl2Z_isStronglyRealElem_of_isParabolic`, `gl2Z_isStronglyRealElem_of_isDetOneHyperbolic`,
  `gl2Z_isStronglyRealElem_iff_of_det_neg_one`, `gl2Z_isStronglyRealElem_of_isHyperbolic`,
  `gl2Z_classification_nonvacuous_witnesses`

## Source correspondence

Citing `main.tex` (Section 3):
- `\label{GL2Z-involutions}` (Lemma 3.1): `gl2Z_involution_classification`.
- `\label{GL2Z-reversible}` (Theorem 3.2) and sign-invariance remark: `gl2Z_isRealElem_iff`,
  `gl2Z_isRealElem_neg_iff`, `gl2Z_isStronglyRealElem_neg_iff`.
- `\label{PGLrev}` (Lemma 3.4): `pgl2Z_isRealElem_iff_of_isHyperbolic` (up to `PGL2Z`-conjugacy).
- `\label{GL2Z-strong}` (Theorem 3.5): `gl2Z_isStronglyRealElem_of_isElliptic`,
  `gl2Z_isStronglyRealElem_of_isParabolic`, `gl2Z_isStronglyRealElem_of_isDetOneHyperbolic`,
  `gl2Z_isStronglyRealElem_iff_of_det_neg_one`, `gl2Z_isStronglyRealElem_of_isHyperbolic`.

## Formalization Notes

- In `Definition 2.2` (`main.tex:240-245`, `arXiv:2601.15827v2`), the classification of
  `GL(2, ℤ)` writes `|c(A)|` instead of `c(A)` for `c(A) = tr(A)^2 / det(A)` (repaired in
  `IsElliptic`, `IsParabolic`, and `IsHyperbolic`; literal predicates are `IsPaperElliptic`,
  `IsPaperParabolic`, and `IsPaperHyperbolic`).
- In `Lemma \ref{GL2Z-involutions}` (`main.tex:255-261`, `arXiv:2601.15827v2`),
  `gl2Z_involution_classification` includes the standard non-identity involution condition
  `A ≠ 1`.
- In `Lemma \ref{PGLrev}` (`main.tex:298-329`, `arXiv:2601.15827v2`), the statement omits
  conjugacy in `PGL(2, ℤ)`: `[[4, -5], [1, -1]]` is conjugate to `[[2, 1], [1, 1]]` and
  reversible in `PGL(2, ℤ)`, yet its fixed points satisfy `z^2 - 5z + 5 = 0` (`p1 + p2 = 5`,
  `p1 * p2 = 5`), forming neither a reciprocal nor a symmetric pair.
  `pgl2Z_isRealElem_iff_of_isHyperbolic` quantifies over conjugates in `PGL2Z`.
- In `Theorem \ref{GL2Z-strong}`(2) (`main.tex:333-344`, `arXiv:2601.15827v2`), the statement
  ranges over all hyperbolic matrices in `GL(2, ℤ)` (including `det = -1`), whereas
  `[[2, 1], [5, 2]]` has `det = -1`, `tr = 4`, `|c(A)| = 16 > 4`, and `a = d = 2`, so it fails
  `Theorem \ref{GL2Z-strong}`(2) under both `IsHyperbolic` and `IsPaperHyperbolic`
  (`|c(A)| > 4`). Part (2) holds for `IsDetOneHyperbolic`, while for `det = -1` strong
  reversibility is equivalent to `A ^ 2 = 1`.
-/

public section

noncomputable section

open PaperLib
open scoped Matrix MatrixGroups OnePoint

namespace Papers.arxiv_2601_15827

/-! ### Constructors and standard involutions in `GL (Fin 2) ℤ` -/

/-- Construct an element of `GL (Fin 2) ℤ` from integer entries `a, b, c, d` satisfying
`|(a * d - b * c)| = 1`. -/
@[expose] def mkGL2 (a b c d : ℤ) (h : (a * d - b * c).natAbs = 1) : GL (Fin 2) ℤ where
  val := Matrix.of ![![a, b], ![c, d]]
  inv := (a * d - b * c) • Matrix.of ![![d, -b], ![-c, a]]
  val_inv := by
    have hsq : (a * d - b * c) * (a * d - b * c) = 1 := by
      rcases Int.natAbs_eq_iff.mp h with h1 | h1 <;> simp [h1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith
  inv_val := by
    have hsq : (a * d - b * c) * (a * d - b * c) = 1 := by
      rcases Int.natAbs_eq_iff.mp h with h1 | h1 <;> simp [h1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

theorem mkGL2_val_def (a b c d : ℤ) (h : (a * d - b * c).natAbs = 1) :
    (mkGL2 a b c d h).val = Matrix.of ![![a, b], ![c, d]] := rfl
@[simp] theorem mkGL2_val_zero_zero (a b c d : ℤ) (h : (a * d - b * c).natAbs = 1) :
    (mkGL2 a b c d h).val 0 0 = a := rfl
@[simp] theorem mkGL2_val_zero_one (a b c d : ℤ) (h : (a * d - b * c).natAbs = 1) :
    (mkGL2 a b c d h).val 0 1 = b := rfl
@[simp] theorem mkGL2_val_one_zero (a b c d : ℤ) (h : (a * d - b * c).natAbs = 1) :
    (mkGL2 a b c d h).val 1 0 = c := rfl
@[simp] theorem mkGL2_val_one_one (a b c d : ℤ) (h : (a * d - b * c).natAbs = 1) :
    (mkGL2 a b c d h).val 1 1 = d := rfl
@[simp] theorem mkGL2_det (a b c d : ℤ) (h : (a * d - b * c).natAbs = 1) :
    (mkGL2 a b c d h).val.det = a * d - b * c := by rw [Matrix.det_fin_two]; rfl

/-- The central involution `-I_2` in `GL (Fin 2) ℤ`. -/
@[expose] def matNegOne : GL (Fin 2) ℤ := -1
/-- The swap involution `[[0, 1], [1, 0]]` in `GL (Fin 2) ℤ`. -/
@[expose] def matSwap : GL (Fin 2) ℤ := mkGL2 0 1 1 0 (by decide)
/-- The reflection involution `[[1, 0], [0, -1]]` in `GL (Fin 2) ℤ`. -/
@[expose] def matRefl : GL (Fin 2) ℤ := mkGL2 1 0 0 (-1) (by decide)
/-- The quarter-turn matrix `[[0, -1], [1, 0]]` of order `4` in `GL (Fin 2) ℤ`. -/
@[expose] def matRot : GL (Fin 2) ℤ := mkGL2 0 (-1) 1 0 (by decide)

theorem matNegOne_def : matNegOne = -1 := rfl
theorem matSwap_def : matSwap = mkGL2 0 1 1 0 (by decide) := rfl
theorem matRefl_def : matRefl = mkGL2 1 0 0 (-1) (by decide) := rfl
theorem matRot_def : matRot = mkGL2 0 (-1) 1 0 (by decide) := rfl

@[simp] theorem matNegOne_sq : matNegOne ^ 2 = 1 := by
  rw [matNegOne_def, sq, neg_mul_neg, one_mul]
@[simp] theorem matSwap_sq : matSwap ^ 2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
@[simp] theorem matRefl_sq : matRefl ^ 2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
@[simp] theorem matRot_sq : matRot ^ 2 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide
@[simp] theorem matSwap_inv : matSwap⁻¹ = matSwap := by
  rw [inv_eq_iff_mul_eq_one, ← sq, matSwap_sq]
@[simp] theorem matRefl_inv : matRefl⁻¹ = matRefl := by
  rw [inv_eq_iff_mul_eq_one, ← sq, matRefl_sq]
@[simp] theorem matRot_inv : matRot⁻¹ = -matRot := by
  rw [inv_eq_iff_mul_eq_one, mul_neg, ← sq, matRot_sq, neg_neg]
@[simp] theorem matNegOne_det : matNegOne.val.det = 1 := by
  rw [matNegOne_def, Units.val_neg, Units.val_one, Matrix.det_neg]; simp
@[simp] theorem matSwap_det : matSwap.val.det = -1 := by
  rw [matSwap_def, mkGL2_det]; norm_num
@[simp] theorem matRefl_det : matRefl.val.det = -1 := by
  rw [matRefl_def, mkGL2_det]; norm_num
@[simp] theorem matRot_det : matRot.val.det = 1 := by
  rw [matRot_def, mkGL2_det]; norm_num

/-! ### Conjugacy, entry formulas, and integer basis completion helpers -/

/-- Conjugation `C * A * C⁻¹` in `GL (Fin 2) ℤ` preserves determinant. -/
lemma gl2_det_conj (C A : GL (Fin 2) ℤ) : (C * A * C⁻¹).val.det = A.val.det := by
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
    ← Matrix.det_mul, C.mul_inv, Matrix.det_one, one_mul]
/-- Conjugation `C⁻¹ * A * C` in `GL (Fin 2) ℤ` preserves determinant. -/
lemma gl2_det_inv_conj (C A : GL (Fin 2) ℤ) : (C⁻¹ * A * C).val.det = A.val.det := by
  simpa using gl2_det_conj C⁻¹ A
/-- Conjugation `C * A * C⁻¹` in `GL (Fin 2) ℤ` preserves trace. -/
lemma gl2_trace_conj (C A : GL (Fin 2) ℤ) : (C * A * C⁻¹).val.trace = A.val.trace := by
  rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, C.inv_mul, Matrix.one_mul]
/-- Conjugation `C⁻¹ * A * C` in `GL (Fin 2) ℤ` preserves trace. -/
lemma gl2_trace_inv_conj (C A : GL (Fin 2) ℤ) : (C⁻¹ * A * C).val.trace = A.val.trace := by
  simpa using gl2_trace_conj C⁻¹ A
private lemma det_eq_of_isConj {A B : GL (Fin 2) ℤ} (h : IsConj A B) : A.val.det = B.val.det := by
  obtain ⟨C, rfl⟩ := isConj_iff.mp h; exact (gl2_det_conj C A).symm
private lemma gl2_smul_one_apply (s : ℤ) (i j : Fin 2) :
    (s • (1 : Matrix (Fin 2) (Fin 2) ℤ)) i j = if i = j then s else 0 := by
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
private lemma mkGL2_inv_val (a b c d : ℤ) (h : (a * d - b * c).natAbs = 1) :
    ((mkGL2 a b c d h)⁻¹).val = (a * d - b * c) • Matrix.of ![![d, -b], ![-c, a]] := rfl

private lemma gl2_eq_zero_of_smul_eq_zero {M : GL (Fin 2) ℤ} {t : ℤ}
    (h : t • M.val = 0) : t = 0 := by
  have hmul := congrArg (· * (M⁻¹).val) h
  rw [Matrix.smul_mul, M.mul_inv, Matrix.zero_mul] at hmul
  simpa using congrFun (congrFun hmul 0) 0

private lemma gl2_sq_eq_trace_sub_det (A : GL (Fin 2) ℤ) :
    A.val ^ 2 = A.val.trace • A.val - A.val.det • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  have h := gl2_cayley_hamilton A
  calc A.val ^ 2 = (A.val ^ 2 - A.val.trace • A.val + A.val.det • 1) +
        (A.val.trace • A.val - A.val.det • 1) := by abel
    _ = A.val.trace • A.val - A.val.det • 1 := by rw [h, zero_add]

/-- A traceless `A ∈ GL (Fin 2) ℤ` has `A ^ 2 = -1` when `det = 1` and `1` when `det = -1`. -/
lemma gl2_pow_two_of_trace_zero {A : GL (Fin 2) ℤ} (htr : A.val.trace = 0) :
    (A.val.det = 1 → A ^ 2 = -1) ∧ (A.val.det = -1 → A ^ 2 = 1) := by
  have hsq := gl2_sq_eq_trace_sub_det A
  rw [htr, zero_smul, zero_sub] at hsq
  constructor <;> intro hd <;> rw [hd] at hsq <;> ext i j <;>
    have hij := congrFun (congrFun hsq i) j <;>
    fin_cases i <;> fin_cases j <;> simpa using hij

private lemma gl2_val_eq_one_or_neg_one_of_scalar {A : GL (Fin 2) ℤ} {s : ℤ}
    (hs : A.val = s • (1 : Matrix (Fin 2) (Fin 2) ℤ)) : A = 1 ∨ A = -1 := by
  have hdet : A.val.det = s ^ 2 := by rw [hs, Matrix.det_fin_two]; simp [sq]
  have hs2 : s ^ 2 = 1 := by
    rcases gl2_det_eq_one_or_neg_one A with hd | hd <;> nlinarith [sq_nonneg s]
  rcases mul_eq_zero.mp (by linarith : (s - 1) * (s + 1) = 0) with h | h
  · left; ext i j; have hij := congrFun (congrFun hs i) j
    rw [show s = 1 by omega, one_smul] at hij; exact hij
  · right; ext i j; have hij := congrFun (congrFun hs i) j
    rw [gl2_smul_one_apply] at hij
    fin_cases i <;> fin_cases j <;> simpa [show s = -1 by omega] using hij

/-- Diagonal entries of an upper-triangular matrix in `GL (Fin 2) ℤ`. -/
lemma gl2_diag_of_one_zero_eq_zero {B : GL (Fin 2) ℤ} (hc0 : B.val 1 0 = 0) :
    (B.val.det = 1 → B.val 0 0 = B.val 1 1 ∧ (B.val 0 0 = 1 ∨ B.val 0 0 = -1)) ∧
    (B.val.det = -1 → B.val 0 0 = -B.val 1 1 ∧ (B.val 0 0 = 1 ∨ B.val 0 0 = -1)) := by
  have hd : B.val 0 0 * B.val 1 1 = B.val.det := by
    rw [Matrix.det_fin_two, hc0, mul_zero, sub_zero]
  constructor <;> intro hdet <;> rw [hdet] at hd <;>
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp
      (by first | exact hd | exact (by linarith : (-B.val 0 0) * B.val 1 1 = 1)) with
      ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega

private lemma exists_primitive_basis_matrix (u0 u1 : ℤ) (hu : u0 ≠ 0 ∨ u1 ≠ 0) :
    ∃ (x y : ℤ) (g : ℕ) (C : GL (Fin 2) ℤ),
      0 < g ∧ u0 = x * g ∧ u1 = y * g ∧ C.val 0 0 = x ∧ C.val 1 0 = y ∧ C.val.det = 1 := by
  have hpos : 0 < Int.gcd u0 u1 :=
    hu.elim (Int.gcd_pos_of_ne_zero_left u1) (Int.gcd_pos_of_ne_zero_right u0)
  obtain ⟨x, y, hgcd, hx, hy⟩ := Int.exists_gcd_one hpos
  have hbez := Int.gcd_eq_gcd_ab x y; rw [hgcd, Nat.cast_one] at hbez
  have hdet1 : x * Int.gcdA x y - (-Int.gcdB x y) * y = 1 := by linarith
  refine ⟨x, y, Int.gcd u0 u1,
    mkGL2 x (-Int.gcdB x y) y (Int.gcdA x y) (by rw [hdet1]; decide),
    hpos, hx, hy, rfl, rfl, by rw [mkGL2_det, hdet1]⟩

private lemma conj_col_of_eigenvector {A C : GL (Fin 2) ℤ} {x y s : ℤ}
    (hx : C.val 0 0 = x) (hy : C.val 1 0 = y)
    (he0 : A.val 0 0 * x + A.val 0 1 * y = s * x)
    (he1 : A.val 1 0 * x + A.val 1 1 * y = s * y) :
    (C⁻¹ * A * C).val 0 0 = s ∧ (C⁻¹ * A * C).val 1 0 = 0 := by
  have hAC0 : (A * C).val 0 0 = s * C.val 0 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, hx, hy, he0]
  have hAC1 : (A * C).val 1 0 = s * C.val 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, hx, hy, he1]
  have hid0 : (C⁻¹).val 0 0 * C.val 0 0 + (C⁻¹).val 0 1 * C.val 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun C.inv_mul 0) 0
  have hid1 : (C⁻¹).val 1 0 * C.val 0 0 + (C⁻¹).val 1 1 * C.val 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun C.inv_mul 1) 0
  refine ⟨?_, ?_⟩ <;>
    · rw [mul_assoc, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hAC0, hAC1]
      first | linear_combination s * hid0 | linear_combination s * hid1

/-- Entry formulas for conjugation by the upper shear `[[1, k], [0, 1]]` in `GL (Fin 2) ℤ`. -/
lemma conj_shear_upper (k : ℤ) (B : GL (Fin 2) ℤ) :
    let U := mkGL2 1 k 0 1 (by simp)
    (U⁻¹ * B * U).val 0 0 = B.val 0 0 - k * B.val 1 0 ∧
    (U⁻¹ * B * U).val 0 1 = B.val 0 1 + k * (B.val 0 0 - B.val 1 1) - k ^ 2 * B.val 1 0 ∧
    (U⁻¹ * B * U).val 1 0 = B.val 1 0 ∧
    (U⁻¹ * B * U).val 1 1 = B.val 1 1 + k * B.val 1 0 := by
  intro U
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [U, Units.val_mul, mkGL2_inv_val, mkGL2_val_zero_zero, mkGL2_val_zero_one,
        mkGL2_val_one_zero, mkGL2_val_one_one, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring

/-! ### Lemma 3.1: Classification of involutions in `GL (Fin 2) ℤ` -/

private lemma gl2Z_involution_det_one {A : GL (Fin 2) ℤ}
    (hsq : A ^ 2 = 1) (hdet : A.val.det = 1) : A = 1 ∨ A = -1 := by
  have hA2 : A.val ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, hsq, Units.val_one]
  have hsc : A.val.trace • A.val = (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    have h := gl2_sq_eq_trace_sub_det A; rw [hA2, hdet, one_smul] at h
    calc A.val.trace • A.val = (A.val.trace • A.val - 1) + 1 := by abel
      _ = 1 + 1 := by rw [← h]
      _ = (2 : ℤ) • 1 := by rw [two_smul]
  have htr : A.val.trace = 2 ∨ A.val.trace = -2 := by
    have htr_eq := congrArg Matrix.trace hsc
    simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr_eq
    norm_num at htr_eq
    rcases mul_eq_zero.mp (by linarith : (A.val.trace - 2) * (A.val.trace + 2) = 0) with h | h <;>
      omega
  rcases htr with h2 | h2 <;> [left; right] <;>
    · rw [h2] at hsc; ext i j; have hij := congrFun (congrFun hsc i) j
      rw [Matrix.smul_apply, smul_eq_mul, gl2_smul_one_apply] at hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega

private lemma gl2Z_involution_det_neg_one {A : GL (Fin 2) ℤ}
    (hsq : A ^ 2 = 1) (hdet : A.val.det = -1) : IsConj matSwap A ∨ IsConj matRefl A := by
  have hA2 : A.val ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, hsq, Units.val_one]
  have htr : A.val.trace = 0 := by
    apply gl2_eq_zero_of_smul_eq_zero (M := A)
    have h := gl2_sq_eq_trace_sub_det A; rw [hA2, hdet, neg_one_smul, sub_neg_eq_add] at h
    calc A.val.trace • A.val = (A.val.trace • A.val + 1) - 1 := by abel
      _ = 1 - 1 := by rw [← h]
      _ = 0 := sub_self 1
  have hsub : (A.val - 1) * (A.val + 1) = 0 := by
    ext i j; have hij := congrFun (congrFun hA2 i) j
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two] at hij ⊢ <;>
      linear_combination hij
  have hex : ∃ u0 u1 : ℤ, (u0 ≠ 0 ∨ u1 ≠ 0) ∧
      A.val 0 0 * u0 + A.val 0 1 * u1 = u0 ∧ A.val 1 0 * u0 + A.val 1 1 * u1 = u1 := by
    by_cases hcol0 : A.val 0 0 + 1 ≠ 0 ∨ A.val 1 0 ≠ 0
    · refine ⟨A.val 0 0 + 1, A.val 1 0, hcol0, ?_, ?_⟩
      · have h0 := congrFun (congrFun hsub 0) 0
        simp [Matrix.mul_apply, Fin.sum_univ_two] at h0; linarith
      · have h1 := congrFun (congrFun hsub 1) 0
        simp [Matrix.mul_apply, Fin.sum_univ_two] at h1; linarith
    · push Not at hcol0
      have ht : A.val 0 0 + A.val 1 1 = 0 := by simpa [Matrix.trace_fin_two] using htr
      refine ⟨A.val 0 1, A.val 1 1 + 1, Or.inr (by linarith [hcol0.1]), ?_, ?_⟩
      · have h0 := congrFun (congrFun hsub 0) 1
        simp [Matrix.mul_apply, Fin.sum_univ_two] at h0; linarith
      · have h1 := congrFun (congrFun hsub 1) 1
        simp [Matrix.mul_apply, Fin.sum_univ_two] at h1; linarith
  obtain ⟨u0, u1, hu, he0, he1⟩ := hex
  obtain ⟨x, y, g, C, _, hx, hy, hC0, hC1, _⟩ := exists_primitive_basis_matrix u0 u1 hu
  have hgne : (g : ℤ) ≠ 0 := by omega
  have he0' : A.val 0 0 * x + A.val 0 1 * y = 1 * x := by
    rw [one_mul]; apply mul_right_cancel₀ hgne
    linear_combination he0 - A.val 0 0 * hx - A.val 0 1 * hy + hx
  have he1' : A.val 1 0 * x + A.val 1 1 * y = 1 * y := by
    rw [one_mul]; apply mul_right_cancel₀ hgne
    linear_combination he1 - A.val 1 0 * hx - A.val 1 1 * hy + hy
  obtain ⟨hB00, hB10⟩ := conj_col_of_eigenvector hC0 hC1 he0' he1'
  let B := C⁻¹ * A * C
  have hBdet : B.val.det = -1 := by rw [show B = C⁻¹ * A * C from rfl, gl2_det_inv_conj, hdet]
  have hB11 : B.val 1 1 = -1 := by
    rw [Matrix.det_fin_two] at hBdet
    change B.val 0 0 * B.val 1 1 - B.val 0 1 * B.val 1 0 = -1 at hBdet
    rw [hB00, hB10] at hBdet; linarith
  let k := B.val 0 1; let q := k / 2; let U := mkGL2 1 (-q) 0 1 (by simp); let W := U⁻¹ * B * U
  have hU := conj_shear_upper (-q) B
  have hUB_00 : W.val 0 0 = 1 := by rw [show W = U⁻¹ * B * U from rfl, hU.1, hB00, hB10]; ring
  have hUB_10 : W.val 1 0 = 0 := by rw [show W = U⁻¹ * B * U from rfl, hU.2.2.1, hB10]
  have hUB_11 : W.val 1 1 = -1 := by
    rw [show W = U⁻¹ * B * U from rfl, hU.2.2.2, hB11, hB10]; ring
  have hUB_01 : W.val 0 1 = k - 2 * q := by
    rw [show W = U⁻¹ * B * U from rfl, hU.2.1, hB00, hB10, hB11]
    change k + (-q) * (1 - -1) - (-q) ^ 2 * 0 = k - 2 * q; ring
  have hAB : IsConj B A := isConj_iff.mpr ⟨C, by simp [B, mul_assoc]⟩
  have hk_rem : k - 2 * q = 0 ∨ k - 2 * q = 1 := by
    have := Int.mul_ediv_add_emod k 2
    have := Int.emod_nonneg k (by norm_num : (2 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 2)
    change 2 * q + k % 2 = k at *; omega
  rcases hk_rem with h0 | h1
  · right
    have hm : W = matRefl := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [matRefl_def, hUB_00, hUB_01, hUB_10, hUB_11, h0]
    exact IsConj.trans (isConj_iff.mpr ⟨U, by rw [← hm]; simp [W, mul_assoc]⟩) hAB
  · left
    let V := mkGL2 1 0 1 1 (by decide)
    have hV : V * W * V⁻¹ = matSwap := by
      have h01 : W.val 0 1 = 1 := hUB_01.trans h1
      ext i j; rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      have hV00 : V.val 0 0 = 1 := rfl; have hV01 : V.val 0 1 = 0 := rfl
      have hV10 : V.val 1 0 = 1 := rfl; have hV11 : V.val 1 1 = 1 := rfl
      have hVi00 : (V⁻¹).val 0 0 = 1 := rfl; have hVi01 : (V⁻¹).val 0 1 = 0 := rfl
      have hVi10 : (V⁻¹).val 1 0 = -1 := rfl; have hVi11 : (V⁻¹).val 1 1 = 1 := rfl
      fin_cases i <;> fin_cases j <;>
        simp [matSwap_def, hUB_00, h01, hUB_10, hUB_11, hV00, hV01, hV10, hV11,
          hVi00, hVi01, hVi10, hVi11]
    exact IsConj.trans (isConj_iff.mpr ⟨U * V⁻¹, by rw [← hV]; simp [W, mul_assoc]⟩) hAB

/-- Classification of involutions in `GL (Fin 2) ℤ`: every matrix `A ≠ 1` with `A ^ 2 = 1`
is conjugate in `GL (Fin 2) ℤ` to `-1`, `[[0, 1], [1, 0]]`, or `[[1, 0], [0, -1]]`. -/
theorem gl2Z_involution_classification {A : GL (Fin 2) ℤ} (hsq : A ^ 2 = 1) (hne : A ≠ 1) :
    IsConj matNegOne A ∨ IsConj matSwap A ∨ IsConj matRefl A := by
  rcases gl2_det_eq_one_or_neg_one A with hdet | hdet
  · rcases gl2Z_involution_det_one hsq hdet with rfl | rfl
    · exact False.elim (hne rfl)
    · exact Or.inl (IsConj.refl matNegOne)
  · exact Or.inr (gl2Z_involution_det_neg_one hsq hdet)

/-! ### Quadratic form minimization and matrices of square `-1` -/

/-- Nearest integer multiple approximation: `∃ k, |2 * d * k + m| ≤ |d|` when `d ≠ 0`. -/
lemma exists_nearest_half_mul (m d : ℤ) (hd : d ≠ 0) :
    ∃ k : ℤ, |2 * d * k + m| ≤ |d| := by
  have aux : ∀ n : ℤ, 0 < n → ∃ k : ℤ, |2 * n * k + m| ≤ n := by
    intro n hn
    let q := (-m) / (2 * n); let r := (-m) % (2 * n)
    have hdiv : 2 * n * q + r = -m := Int.mul_ediv_add_emod (-m) (2 * n)
    have hr0 : 0 ≤ r := Int.emod_nonneg (-m) (by omega)
    have hrlt : r < 2 * n := Int.emod_lt_of_pos (-m) (by omega)
    rcases le_or_gt r n with hrle | hrgt
    · exact ⟨q, by rw [show 2 * n * q + m = -r by linarith, abs_neg, abs_of_nonneg hr0]; exact hrle⟩
    · exact ⟨q + 1, by
        rw [show 2 * n * (q + 1) + m = 2 * n - r by linarith, abs_of_nonneg (by omega)]; omega⟩
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · obtain ⟨k, hk⟩ := aux (-d) (by omega)
    exact ⟨-k, by rw [abs_of_neg hneg, show 2 * d * (-k) + m = 2 * (-d) * k + m by ring]; exact hk⟩
  · obtain ⟨k, hk⟩ := aux d hpos
    exact ⟨k, by rw [abs_of_pos hpos]; exact hk⟩

/-- The binary quadratic form `M 1 0 * x^2 + (M 1 1 - M 0 0) * x * y - M 0 1 * y^2`. -/
@[expose] def quadForm (M : Matrix (Fin 2) (Fin 2) ℤ) (x y : ℤ) : ℤ :=
  M 1 0 * x ^ 2 + (M 1 1 - M 0 0) * x * y - M 0 1 * y ^ 2

/-- Transformation of `quadForm` under unimodular conjugation `C * M' = M * C`. -/
lemma quadForm_conj (M C M' : Matrix (Fin 2) (Fin 2) ℤ)
    (hconj : C * M' = M * C) (hdet : C.det = 1) (w0 w1 : ℤ) :
    quadForm M (C 0 0 * w0 + C 0 1 * w1) (C 1 0 * w0 + C 1 1 * w1) = quadForm M' w0 w1 := by
  have he (i j : Fin 2) :
      M i 0 * C 0 j + M i 1 * C 1 j = C i 0 * M' 0 j + C i 1 * M' 1 j := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using (congrFun (congrFun hconj i) j).symm
  rw [Matrix.det_fin_two] at hdet; unfold quadForm
  linear_combination (C 0 0 * w0 + C 0 1 * w1) * (w0 * he 1 0 + w1 * he 1 1) -
    (C 1 0 * w0 + C 1 1 * w1) * (w0 * he 0 0 + w1 * he 0 1) +
    (M' 1 0 * w0 ^ 2 + (M' 1 1 - M' 0 0) * w0 * w1 - M' 0 1 * w1 ^ 2) * hdet

/-- Existence of an `SL(2, ℤ)`-conjugate minimizing `|(C⁻¹ * M * C).val 1 0|`. -/
lemma exists_conj_quadForm_min (M : GL (Fin 2) ℤ)
    (hpos : ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → quadForm M.val x y ≠ 0) :
    ∃ C : GL (Fin 2) ℤ, C.val.det = 1 ∧ (C⁻¹ * M * C).val 1 0 ≠ 0 ∧
      ∀ w0 w1 : ℤ, (w0 ≠ 0 ∨ w1 ≠ 0) →
        |(C⁻¹ * M * C).val 1 0| ≤ |quadForm (C⁻¹ * M * C).val w0 w1| := by
  classical
  let P : ℕ → Prop := fun n ↦
    0 < n ∧ ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ (quadForm M.val x y).natAbs = n
  have hex : ∃ n, P n := ⟨(quadForm M.val 1 0).natAbs,
    Int.natAbs_pos.mpr (hpos 1 0 (Or.inl one_ne_zero)), 1, 0, Or.inl one_ne_zero, rfl⟩
  let n₀ := Nat.find hex
  have hmin : ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → n₀ ≤ (quadForm M.val x y).natAbs :=
    fun x y hxy ↦ Nat.find_min' hex ⟨Int.natAbs_pos.mpr (hpos x y hxy), x, y, hxy, rfl⟩
  obtain ⟨_, u0, u1, hu, hqn₀⟩ := Nat.find_spec hex
  obtain ⟨x, y, g, C, _, hx, hy, hC0, hC1, hCdet⟩ := exists_primitive_basis_matrix u0 u1 hu
  let M' := C⁻¹ * M * C
  have hCM' : C.val * M'.val = M.val * C.val := by
    rw [← Units.val_mul, ← Units.val_mul]; congr 1; simp [M', mul_assoc]
  have hquad_eq := quadForm_conj M.val C.val M'.val hCM' hCdet
  have hM'10_eq : M'.val 1 0 = quadForm M.val x y := by
    have h1 := hquad_eq 1 0; rw [hC0, hC1] at h1; simpa [quadForm] using h1.symm
  have hgu : quadForm M.val u0 u1 = (g : ℤ) ^ 2 * quadForm M.val x y := by
    unfold quadForm; rw [hx, hy]; ring
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    rcases hu with h0 | h1
    · left; intro hx0; rw [hx0, zero_mul] at hx; exact h0 hx
    · right; intro hy0; rw [hy0, zero_mul] at hy; exact h1 hy
  have hM'10_abs : (M'.val 1 0).natAbs = n₀ := by
    have hle : n₀ ≤ (quadForm M.val x y).natAbs := hmin x y hxy_ne
    have hmul : n₀ = (g : ℤ).natAbs ^ 2 * (quadForm M.val x y).natAbs := by
      rw [show n₀ = (quadForm M.val u0 u1).natAbs from hqn₀.symm, hgu,
        Int.natAbs_mul, Int.natAbs_pow]
    have hg1 : (g : ℤ).natAbs ^ 2 ≥ 1 := by
      have : (g : ℤ).natAbs = g := Int.natAbs_natCast g; nlinarith
    rw [hM'10_eq]; nlinarith
  refine ⟨C, hCdet, fun h0 ↦ by rw [h0, Int.natAbs_zero] at hM'10_abs; omega, fun w0 w1 hw ↦ ?_⟩
  have hpair : C.val 0 0 * w0 + C.val 0 1 * w1 ≠ 0 ∨ C.val 1 0 * w0 + C.val 1 1 * w1 ≠ 0 := by
    by_contra h; push Not at h
    have hid00 : (C⁻¹).val 0 0 * C.val 0 0 + (C⁻¹).val 0 1 * C.val 1 0 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun C.inv_mul 0) 0
    have hid01 : (C⁻¹).val 0 0 * C.val 0 1 + (C⁻¹).val 0 1 * C.val 1 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun C.inv_mul 0) 1
    have hid10 : (C⁻¹).val 1 0 * C.val 0 0 + (C⁻¹).val 1 1 * C.val 1 0 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun C.inv_mul 1) 0
    have hid11 : (C⁻¹).val 1 0 * C.val 0 1 + (C⁻¹).val 1 1 * C.val 1 1 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun C.inv_mul 1) 1
    have hw0 : w0 = 0 := by
      have hc : (C⁻¹).val 0 0 * (C.val 0 0 * w0 + C.val 0 1 * w1) +
          (C⁻¹).val 0 1 * (C.val 1 0 * w0 + C.val 1 1 * w1) = w0 := by
        linear_combination w0 * hid00 + w1 * hid01
      rw [h.1, h.2, mul_zero, mul_zero, add_zero] at hc; exact hc.symm
    have hw1 : w1 = 0 := by
      have hc : (C⁻¹).val 1 0 * (C.val 0 0 * w0 + C.val 0 1 * w1) +
          (C⁻¹).val 1 1 * (C.val 1 0 * w0 + C.val 1 1 * w1) = w1 := by
        linear_combination w0 * hid10 + w1 * hid11
      rw [h.1, h.2, mul_zero, mul_zero, add_zero] at hc; exact hc.symm
    rcases hw with h' | h' <;> contradiction
  have hminw := hmin _ _ hpair
  rw [hquad_eq, ← hM'10_abs] at hminw; simp only [Int.abs_eq_natAbs]; exact Nat.cast_le.mpr hminw

private lemma abs_eq_one_of_quad_bound {c m r q : ℤ} (hc : c ≠ 0) (hle : |c| ≤ |q|)
    (hm : |m| ≤ |c|) (hr0 : 0 ≤ r) (hr4 : r ≤ 4) (hid : 4 * c * q = m ^ 2 + r) : |c| = 1 := by
  have hm2 : m ^ 2 ≤ c ^ 2 := by nlinarith [abs_nonneg m, abs_nonneg c, sq_abs m, sq_abs c]
  have h4c : 4 * c ^ 2 ≤ 4 * |c| * |q| := by nlinarith [abs_nonneg c, sq_abs c]
  have habs : 4 * |c| * |q| = |4 * c * q| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 4)]
  have hrhs : |4 * c * q| = m ^ 2 + r := by rw [hid, abs_of_nonneg (by positivity)]
  have : c ^ 2 ≤ 1 := by linarith
  nlinarith [sq_abs c, abs_pos.mpr hc]

private lemma gl2Z_sq_eq_neg_one_det_trace {R : GL (Fin 2) ℤ} (hsq : R ^ 2 = -1) :
    R.val.det = 1 ∧ R.val.trace = 0 := by
  have hR2 : R.val ^ 2 = -1 := by
    rw [← Units.val_pow_eq_pow_val, hsq, Units.val_neg, Units.val_one]
  have hch := gl2_sq_eq_trace_sub_det R; rw [hR2] at hch
  have hdet : R.val.det = 1 := by
    rcases gl2_det_eq_one_or_neg_one R with hd | hd
    · exact hd
    · exfalso; rw [hd, neg_one_smul, sub_neg_eq_add] at hch
      have hsc : R.val.trace • R.val = (-2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
        calc R.val.trace • R.val = (R.val.trace • R.val + 1) - 1 := by abel
          _ = -1 - 1 := by rw [← hch]
          _ = (-2 : ℤ) • 1 := by
            ext i j; fin_cases i <;> fin_cases j <;> simp
      have htr := congrArg Matrix.trace hsc
      simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr
      norm_num at htr; nlinarith [sq_nonneg R.val.trace]
  refine ⟨hdet, gl2_eq_zero_of_smul_eq_zero (M := R) ?_⟩
  rw [hdet, one_smul] at hch
  calc R.val.trace • R.val = (R.val.trace • R.val - 1) + 1 := by abel
    _ = -1 + 1 := by rw [← hch]
    _ = 0 := neg_add_cancel 1

private lemma gl2Z_sq_eq_neg_one_quad_pos {R : GL (Fin 2) ℤ} (hsq : R ^ 2 = -1)
    {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    R.val 1 0 ≠ 0 ∧
      R.val 1 0 * quadForm R.val x y = (R.val 1 0 * x - R.val 0 0 * y) ^ 2 + y ^ 2 ∧
      quadForm R.val x y ≠ 0 := by
  obtain ⟨hdet, htr⟩ := gl2Z_sq_eq_neg_one_det_trace hsq
  let p := R.val 0 0; let q := R.val 0 1; let r := R.val 1 0; let s := R.val 1 1
  have h11 : s = -p := by
    have ht : p + s = 0 := by simpa [p, s, Matrix.trace_fin_two] using htr
    linarith
  have hqr : q * r = -(p ^ 2 + 1) := by
    have hd : p * s - q * r = 1 := by simpa [p, q, r, s, Matrix.det_fin_two] using hdet
    rw [h11] at hd; linarith
  have hrne : r ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hqr; nlinarith [sq_nonneg p]
  have hid : r * quadForm R.val x y = (r * x - p * y) ^ 2 + y ^ 2 := by
    unfold quadForm; change r * (r * x ^ 2 + (s - p) * x * y - q * y ^ 2) = _; rw [h11]
    linear_combination -y ^ 2 * hqr
  refine ⟨hrne, hid, fun hq ↦ ?_⟩
  rw [hq, mul_zero] at hid
  have hy0 : y = 0 := by nlinarith [sq_nonneg (r * x - p * y), sq_nonneg y]
  have hx0 : x = 0 := by
    rw [hy0] at hid; exact (mul_eq_zero.mp (by nlinarith : r * x = 0)).resolve_left hrne
  rcases hxy with h | h <;> contradiction

private lemma gl2Z_sq_eq_neg_one_conj {R : GL (Fin 2) ℤ} (hsq : R ^ 2 = -1) :
    IsConj matRot R := by
  obtain ⟨C, _, hR'10_ne, hmin⟩ := exists_conj_quadForm_min R
    fun x y hxy ↦ (gl2Z_sq_eq_neg_one_quad_pos hsq hxy).2.2
  let R' := C⁻¹ * R * C
  have hR'sq : R' ^ 2 = -1 := by
    calc R' ^ 2 = C⁻¹ * R ^ 2 * C := by simp [R', sq, mul_assoc]
      _ = -1 := by rw [hsq]; simp
  obtain ⟨k, hk⟩ := exists_nearest_half_mul (-2 * R'.val 0 0) (R'.val 1 0) hR'10_ne
  have hk_id := (gl2Z_sq_eq_neg_one_quad_pos hR'sq (x := k) (y := 1) (Or.inr one_ne_zero)).2.1
  have h4id : 4 * R'.val 1 0 * quadForm R'.val k 1 =
      (2 * R'.val 1 0 * k + (-2 * R'.val 0 0)) ^ 2 + 4 := by linear_combination 4 * hk_id
  have hr_abs : |R'.val 1 0| = 1 := abs_eq_one_of_quad_bound hR'10_ne
    (hmin k 1 (Or.inr one_ne_zero)) hk (by norm_num) (by norm_num) h4id
  have hr_cases : R'.val 1 0 = 1 ∨ R'.val 1 0 = -1 := (abs_eq (zero_le_one' ℤ)).mp hr_abs
  have hp0 : R'.val 0 0 = R'.val 1 0 * k := by
    have hk' := abs_le.mp hk; rw [hr_abs] at hk'
    rcases hr_cases with h1 | h1 <;> rw [h1] at hk' ⊢ <;> omega
  let T := mkGL2 1 k 0 1 (by simp); let R'' := T⁻¹ * R' * T
  have hT := conj_shear_upper k R'
  obtain ⟨hR'det, hR'tr⟩ := gl2Z_sq_eq_neg_one_det_trace hR'sq
  have hR'11 : R'.val 1 1 = -R'.val 0 0 := by
    have ht : R'.val 0 0 + R'.val 1 1 = 0 := by simpa [Matrix.trace_fin_two] using hR'tr
    linarith
  have hR''_00 : R''.val 0 0 = 0 := by rw [hT.1, hp0]; ring
  have hR''_11 : R''.val 1 1 = 0 := by rw [hT.2.2.2, hR'11, hp0]; ring
  have hR''_10 : R''.val 1 0 = R'.val 1 0 := hT.2.2.1
  have hR''_01 : R''.val 0 1 = -R'.val 1 0 := by
    have hdet'' : R''.val.det = 1 := by
      rw [show R'' = T⁻¹ * R' * T from rfl, gl2_det_inv_conj, hR'det]
    rw [Matrix.det_fin_two, hR''_00, hR''_11, hR''_10] at hdet''
    rcases hr_cases with h1 | h1 <;> rw [h1] at hdet'' ⊢ <;> linarith
  have hR_conj_R'' : IsConj R'' R := isConj_iff.mpr ⟨C * T, by
    calc (C * T) * R'' * (C * T)⁻¹ = C * T * (T⁻¹ * (C⁻¹ * R * C) * T) * T⁻¹ * C⁻¹ := by
          simp [R'', R', mul_assoc]
      _ = R := by group⟩
  rcases hr_cases with h1 | h1
  · have hm : R'' = matRot := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [matRot_def, hR''_00, hR''_01, hR''_10, hR''_11, h1]
    exact hm ▸ hR_conj_R''
  · have hm : matRefl * R'' * matRefl⁻¹ = matRot := by
      ext i j; rw [matRefl_inv, Units.val_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      have h00 : matRefl.val 0 0 = 1 := rfl; have h01 : matRefl.val 0 1 = 0 := rfl
      have h10 : matRefl.val 1 0 = 0 := rfl; have h11 : matRefl.val 1 1 = -1 := rfl
      fin_cases i <;> fin_cases j <;>
        simp [matRot_def, hR''_00, hR''_01, hR''_10, hR''_11, h1, h00, h01, h10, h11]
    exact IsConj.trans (isConj_iff.mpr ⟨matRefl⁻¹, by rw [← hm]; group⟩) hR_conj_R''

/-! ### Theorem 3.2: Reversibility in `GL (Fin 2) ℤ` and sign invariance -/

private lemma gl2Z_trace_eq_zero_of_anti_comm {R : GL (Fin 2) ℤ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : M ≠ 0) (hanti : R.val * M = -(M * R.val)) : R.val.trace = 0 := by
  have hcomm : R.val ^ 2 * M = M * R.val ^ 2 := by
    calc R.val ^ 2 * M = R.val * (R.val * M) := by rw [sq, Matrix.mul_assoc]
      _ = -(R.val * (M * R.val)) := by rw [hanti, Matrix.mul_neg]
      _ = -((R.val * M) * R.val) := by rw [Matrix.mul_assoc]
      _ = M * R.val ^ 2 := by rw [hanti, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, sq]
  have htr_comm : (R.val.trace • R.val) * M = M * (R.val.trace • R.val) := by
    rw [show R.val.trace • R.val = R.val ^ 2 + R.val.det • 1 by
      rw [gl2_sq_eq_trace_sub_det]; abel]
    rw [Matrix.add_mul, Matrix.mul_add, hcomm, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
  have heq : R.val.trace • (R.val * M) = -(R.val.trace • (R.val * M)) := by
    calc R.val.trace • (R.val * M) = (R.val.trace • R.val) * M := by rw [Matrix.smul_mul]
      _ = R.val.trace • (M * R.val) := by rw [htr_comm, Matrix.mul_smul]
      _ = -(R.val.trace • (R.val * M)) := by
        rw [show M * R.val = -(R.val * M) by rw [hanti, neg_neg], smul_neg]
  have hmul : (2 * R.val.trace) • M = 0 := by
    have h2 : (2 * R.val.trace) • (R.val * M) = 0 := by
      rw [two_mul, add_smul]; nth_rw 1 [heq]; exact neg_add_cancel _
    have := congrArg ((R⁻¹).val * ·) h2
    rwa [Matrix.mul_smul, ← Matrix.mul_assoc, R.inv_mul, Matrix.one_mul, Matrix.mul_zero] at this
  by_contra htr; apply hM; ext i j
  have hij := congrFun (congrFun hmul i) j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij
  rcases mul_eq_zero.mp hij with h2t | h0 <;> [exact False.elim (htr (by omega)); exact h0]

private lemma gl2Z_symm_rev_iff (B : GL (Fin 2) ℤ) :
    (matRefl.val * B.val = (B.val.trace • 1 - B.val) * matRefl.val ↔ B.val 0 0 = B.val 1 1) ∧
    (matRot.val * B.val = (B.val.trace • 1 - B.val) * matRot.val ↔ B.val 0 1 = B.val 1 0) ∧
    (matSwap.val * B.val = (B.val.trace • 1 - B.val) * matSwap.val ↔ B.val 0 1 = -B.val 1 0) := by
  have fwd (Q : GL (Fin 2) ℤ) (h : Q.val * B.val = (B.val.trace • 1 - B.val) * Q.val) :
      Q.val 0 0 * B.val 0 0 + Q.val 0 1 * B.val 1 0 =
        B.val 1 1 * Q.val 0 0 - B.val 0 1 * Q.val 1 0 := by
    have h00 := congrFun (congrFun h 0) 0
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.sub_apply, gl2_smul_one_apply, gl2_smul_one_apply,
      Matrix.trace_fin_two] at h00
    simp only [↓reduceIte, zero_ne_one] at h00; linarith
  have bwd (Q : GL (Fin 2) ℤ)
      (h : ∀ i j : Fin 2, (Q.val * B.val) i j = ((B.val.trace • 1 - B.val) * Q.val) i j) :
      Q.val * B.val = (B.val.trace • 1 - B.val) * Q.val := Matrix.ext h
  refine ⟨⟨fun h ↦ by have := fwd _ h; simp [matRefl_def] at this; omega, fun h00 ↦ bwd _ ?_⟩,
    ⟨fun h ↦ by have := fwd _ h; simp [matRot_def] at this; linarith, fun h01 ↦ bwd _ ?_⟩,
    ⟨fun h ↦ by have := fwd _ h; simp [matSwap_def] at this; linarith, fun h01 ↦ bwd _ ?_⟩⟩
  · intro i j; rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.sub_apply, Matrix.trace_fin_two]
    fin_cases i <;> fin_cases j <;> simp [matRefl_def] <;> omega
  · intro i j; rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.sub_apply, Matrix.trace_fin_two]
    fin_cases i <;> fin_cases j <;> simp [matRot_def] <;> omega
  · intro i j; rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.sub_apply, Matrix.trace_fin_two]
    fin_cases i <;> fin_cases j <;> simp [matSwap_def] <;> omega

private lemma gl2Z_conj_eq_det_inv_of_mul_eq {Q B : GL (Fin 2) ℤ}
    (h : Q.val * B.val = (B.val.trace • 1 - B.val) * Q.val) :
    (Q * B * Q⁻¹).val = B.val.det • (B⁻¹).val := by
  have hinv : B.val.det • (B⁻¹).val = B.val.trace • 1 - B.val := by
    calc B.val.det • (B⁻¹).val = (B.val + B.val.det • (B⁻¹).val) - B.val := by abel
      _ = B.val.trace • 1 - B.val := by rw [gl2_add_det_mul_inv]
  rw [Units.val_mul, Units.val_mul, h, Matrix.mul_assoc, Q.mul_inv, Matrix.mul_one, hinv]

private lemma gl2Z_mul_eq_trace_sub_of_conj_inv {A R : GL (Fin 2) ℤ}
    (hdet : A.val.det = 1) (hR : R * A * R⁻¹ = A⁻¹) :
    R.val * A.val = (A.val.trace • 1 - A.val) * R.val := by
  have hinv : (A⁻¹).val = A.val.trace • 1 - A.val := by
    calc (A⁻¹).val = (A.val + (A⁻¹).val) - A.val := by abel
      _ = A.val.trace • 1 - A.val := by rw [gl2_add_inv hdet]
  have hval := congrArg Units.val hR; rw [Units.val_mul, Units.val_mul, hinv] at hval
  calc R.val * A.val = R.val * A.val * ((R⁻¹).val * R.val) := by
        rw [R.inv_mul, Matrix.mul_one]
    _ = (R.val * A.val * (R⁻¹).val) * R.val := by simp only [Matrix.mul_assoc]
    _ = (A.val.trace • 1 - A.val) * R.val := by rw [hval]

private lemma gl2Z_conj_mul_eq_trace_sub {A R Q C : GL (Fin 2) ℤ}
    (hconj : R.val * A.val = (A.val.trace • 1 - A.val) * R.val) (hQ : C * R * C⁻¹ = Q) :
    Q.val * (C * A * C⁻¹).val =
      ((C * A * C⁻¹).val.trace • 1 - (C * A * C⁻¹).val) * Q.val := by
  rw [← hQ, gl2_trace_conj]
  have h1 : (C * R * C⁻¹).val * (C * A * C⁻¹).val = (C.val * (R.val * A.val)) * (C⁻¹).val := by
    have hunit : (C * R * C⁻¹) * (C * A * C⁻¹) = C * (R * A) * C⁻¹ := by group
    have hval := congrArg Units.val hunit
    simpa only [Units.val_mul, Matrix.mul_assoc] using hval
  have hsub : C.val * (A.val.trace • (1 : Matrix (Fin 2) (Fin 2) ℤ) - A.val) =
      (A.val.trace • 1 - C.val * A.val * (C⁻¹).val) * C.val := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc (C.val * A.val), C.inv_mul, Matrix.mul_one]
  rw [h1, hconj, ← Matrix.mul_assoc, hsub]
  simp only [Units.val_mul, Matrix.mul_assoc]

private lemma gl2Z_conj_symmetric_of_mul_eq_trace_sub {A R : GL (Fin 2) ℤ}
    (hM : (2 : ℤ) • A.val - A.val.trace • 1 ≠ 0)
    (hconj : R.val * A.val = (A.val.trace • 1 - A.val) * R.val) :
    ∃ B : GL (Fin 2) ℤ, IsConj A B ∧
      (B.val 0 0 = B.val 1 1 ∨ B.val 0 1 = B.val 1 0 ∨ B.val 0 1 = -B.val 1 0) := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := (2 : ℤ) • A.val - A.val.trace • 1
  have hanti : R.val * M = -(M * R.val) := by
    dsimp [M]
    calc R.val * ((2 : ℤ) • A.val - A.val.trace • 1)
        = (2 : ℤ) • ((A.val.trace • 1 - A.val) * R.val) - A.val.trace • R.val := by
          rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hconj]
      _ = -(((2 : ℤ) • A.val - A.val.trace • 1) * R.val) := by
          rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
            smul_sub, two_smul ℤ (A.val.trace • R.val)]; abel
  have hRtr : R.val.trace = 0 := gl2Z_trace_eq_zero_of_anti_comm hM hanti
  rcases gl2_det_eq_one_or_neg_one R with hRdet | hRdet
  · have hRsq : R ^ 2 = -1 := (gl2_pow_two_of_trace_zero hRtr).1 hRdet
    obtain ⟨C, hC⟩ := isConj_iff.mp (gl2Z_sq_eq_neg_one_conj hRsq).symm
    exact ⟨C * A * C⁻¹, isConj_iff.mpr ⟨C, rfl⟩,
      Or.inr (Or.inl ((gl2Z_symm_rev_iff _).2.1.mp (gl2Z_conj_mul_eq_trace_sub hconj hC)))⟩
  · have hRsq : R ^ 2 = 1 := (gl2_pow_two_of_trace_zero hRtr).2 hRdet
    have hRne : R ≠ 1 := fun h1 ↦ by
      rw [h1, Units.val_one, Matrix.det_one] at hRdet; norm_num at hRdet
    rcases gl2Z_involution_classification hRsq hRne with hc | hc | hc
    · exact False.elim (by have := det_eq_of_isConj hc; rw [matNegOne_det, hRdet] at this; omega)
    · obtain ⟨C, hC⟩ := isConj_iff.mp hc.symm
      exact ⟨C * A * C⁻¹, isConj_iff.mpr ⟨C, rfl⟩,
        Or.inr (Or.inr ((gl2Z_symm_rev_iff _).2.2.mp (gl2Z_conj_mul_eq_trace_sub hconj hC)))⟩
    · obtain ⟨C, hC⟩ := isConj_iff.mp hc.symm
      exact ⟨C * A * C⁻¹, isConj_iff.mpr ⟨C, rfl⟩,
        Or.inl ((gl2Z_symm_rev_iff _).1.mp (gl2Z_conj_mul_eq_trace_sub hconj hC))⟩

/-- Characterization of reversible elements in `GL (Fin 2) ℤ`: either `det(A) = -1` and
`A ^ 2 = 1`, or `det(A) = 1` and `A` is conjugate in `GL (Fin 2) ℤ` to a matrix `B` with
`B 0 0 = B 1 1` or `B 0 1 = B 1 0` or `B 0 1 = -B 1 0`. -/
theorem gl2Z_isRealElem_iff (A : GL (Fin 2) ℤ) :
    Group.IsRealElem A ↔
      (A.val.det = -1 ∧ A ^ 2 = 1) ∨
      (A.val.det = 1 ∧ ∃ B : GL (Fin 2) ℤ, IsConj A B ∧
        (B.val 0 0 = B.val 1 1 ∨ B.val 0 1 = B.val 1 0 ∨ B.val 0 1 = -B.val 1 0)) := by
  constructor
  · rintro ⟨R, hR⟩
    rcases gl2_det_eq_one_or_neg_one A with hdet | hdet
    · right; refine ⟨hdet, ?_⟩
      by_cases hM : (2 : ℤ) • A.val - A.val.trace • 1 = 0
      · have h00 : A.val 0 0 = A.val 1 1 := by
          have h := congrFun (congrFun hM 0) 0
          rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gl2_smul_one_apply,
            Matrix.trace_fin_two, Matrix.zero_apply] at h
          change 2 * A.val 0 0 - (A.val 0 0 + A.val 1 1) = 0 at h; omega
        exact ⟨A, IsConj.refl A, Or.inl h00⟩
      · exact gl2Z_conj_symmetric_of_mul_eq_trace_sub hM
          (gl2Z_mul_eq_trace_sub_of_conj_inv hdet hR)
    · left; refine ⟨hdet, ?_⟩
      have htr_inv : (A⁻¹).val.trace = A.val.trace := by rw [← hR, gl2_trace_conj]
      have hsub := congrArg Matrix.trace (gl2_add_det_mul_inv A)
      rw [hdet] at hsub
      simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul, Nat.cast_ofNat, htr_inv] at hsub
      exact (gl2_pow_two_of_trace_zero (by linarith)).2 hdet
  · rintro (⟨_, hsq⟩ | ⟨hdet, B, hconj, hcond⟩)
    · exact Group.isRealElem_of_sq_eq_one hsq
    · have hBdet : B.val.det = 1 := (det_eq_of_isConj hconj).symm.trans hdet
      have hsym := gl2Z_symm_rev_iff B
      have hBreal : Group.IsRealElem B := by
        rcases hcond with h | h | h
        · exact ⟨matRefl, Units.ext (by
            simpa [hBdet] using gl2Z_conj_eq_det_inv_of_mul_eq (hsym.1.mpr h))⟩
        · exact ⟨matRot, Units.ext (by
            simpa [hBdet] using gl2Z_conj_eq_det_inv_of_mul_eq (hsym.2.1.mpr h))⟩
        · exact ⟨matSwap, Units.ext (by
            simpa [hBdet] using gl2Z_conj_eq_det_inv_of_mul_eq (hsym.2.2.mpr h))⟩
      exact hBreal.of_isConj hconj.symm

/-- Negation preserves reversibility in `GL (Fin 2) ℤ`. -/
theorem gl2Z_isRealElem_neg_iff (A : GL (Fin 2) ℤ) :
    Group.IsRealElem (-A) ↔ Group.IsRealElem A := by
  simp only [Group.isRealElem_iff, inv_neg, mul_neg, neg_mul, neg_inj]

/-- Negation preserves strong reversibility in `GL (Fin 2) ℤ`. -/
theorem gl2Z_isStronglyRealElem_neg_iff (A : GL (Fin 2) ℤ) :
    Group.IsStronglyRealElem (-A) ↔ Group.IsStronglyRealElem A := by
  simp only [Group.isStronglyRealElem_iff, inv_neg, mul_neg, neg_mul, neg_inj]

/-! ### Reversibility in `PGL(2, ℤ)` and Möbius fixed points -/

/-- The projective general linear group `PGL(2, ℤ) = GL(2, ℤ) / Z(GL(2, ℤ))`. -/
abbrev PGL2Z : Type := PGL(2, ℤ)

/-- Canonical homomorphism `PGL(2, ℤ) →* PGL(2, ℝ)` induced by `Int.castRingHom ℝ`. -/
@[expose] def pgl2ZToReal : PGL(2, ℤ) →* PGL(2, ℝ) :=
  Matrix.ProjGenLinGroup.map (Int.castRingHom ℝ)

theorem pgl2ZToReal_def :
    pgl2ZToReal = Matrix.ProjGenLinGroup.map (Int.castRingHom ℝ) := rfl

@[simp] theorem pgl2ZToReal_mk (A : GL (Fin 2) ℤ) :
    pgl2ZToReal (Matrix.ProjGenLinGroup.mk A) =
      Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) A) :=
  Matrix.ProjGenLinGroup.map_mk (Int.castRingHom ℝ) A

/-- The center of `GL (Fin 2) ℤ` consists precisely of `1` and `-1`. -/
theorem gl2Z_mem_center_iff (A : GL (Fin 2) ℤ) :
    A ∈ Subgroup.center (GL (Fin 2) ℤ) ↔ A = 1 ∨ A = -1 := by
  constructor
  · intro hA; rw [Subgroup.mem_center_iff] at hA
    have hR := congrArg Units.val (hA matRefl); have hS := congrArg Units.val (hA matSwap)
    rw [Units.val_mul, Units.val_mul] at hR hS
    have h01 : A.val 0 1 = 0 := by
      have h := congrFun (congrFun hR 0) 1
      simp [matRefl_def, Matrix.mul_apply, Fin.sum_univ_two] at h; omega
    have h10 : A.val 1 0 = 0 := by
      have h := congrFun (congrFun hR 1) 0
      simp [matRefl_def, Matrix.mul_apply, Fin.sum_univ_two] at h; omega
    have h00 : A.val 0 0 = A.val 1 1 := by
      have h := congrFun (congrFun hS 0) 1
      simp [matSwap_def, Matrix.mul_apply, Fin.sum_univ_two] at h; linarith
    have hsc : A.val = A.val 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
      ext i j; rw [gl2_smul_one_apply]; fin_cases i <;> fin_cases j <;> simp [h01, h10, h00]
    exact gl2_val_eq_one_or_neg_one_of_scalar hsc
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · rw [Subgroup.mem_center_iff]; intro g; simp

/-- Two elements of `GL (Fin 2) ℤ` represent the same element of `PGL2Z` iff they agree up to
sign. -/
theorem pgl2Z_mk_eq_mk_iff (A B : GL (Fin 2) ℤ) :
    (Matrix.ProjGenLinGroup.mk A : PGL2Z) = Matrix.ProjGenLinGroup.mk B ↔ A = B ∨ A = -B := by
  rw [Matrix.ProjGenLinGroup.mk_eq_mk_iff']; constructor
  · rintro ⟨z, hz, rfl⟩
    rcases (gl2Z_mem_center_iff z).mp hz with rfl | rfl
    · exact Or.inl (mul_one A).symm
    · exact Or.inr (by simp)
  · rintro (rfl | rfl)
    · exact ⟨1, Subgroup.one_mem _, mul_one A⟩
    · exact ⟨-1, (gl2Z_mem_center_iff (-1)).mpr (Or.inr rfl), by simp⟩

/-- Möbius action of `GL (Fin 2) ℤ` on the real projective line `OnePoint ℝ`, induced via
`pgl2ZToReal` and TauCeti's canonical `PGL(2, ℝ)` action. -/
@[expose] def mobiusAct (A : GL (Fin 2) ℤ) (z : OnePoint ℝ) : OnePoint ℝ :=
  (pgl2ZToReal (Matrix.ProjGenLinGroup.mk A)) • z

theorem mobiusAct_def (A : GL (Fin 2) ℤ) (z : OnePoint ℝ) :
    mobiusAct A z = (pgl2ZToReal (Matrix.ProjGenLinGroup.mk A)) • z := rfl

theorem mobiusAct_eq_glReal_smul (A : GL (Fin 2) ℤ) (z : OnePoint ℝ) :
    mobiusAct A z = (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) A) • z := by
  rw [mobiusAct_def, pgl2ZToReal_mk, OnePoint.pglMk_smul]

@[simp] theorem mobiusAct_infty (A : GL (Fin 2) ℤ) :
    mobiusAct A (∞ : OnePoint ℝ) =
      if (A.val 1 0 : ℝ) = 0 then ∞ else ((A.val 0 0 : ℝ) / (A.val 1 0 : ℝ) : OnePoint ℝ) := by
  rw [mobiusAct_eq_glReal_smul, OnePoint.smul_infty_eq_ite]; simp

@[simp] theorem mobiusAct_coe (A : GL (Fin 2) ℤ) (x : ℝ) :
    mobiusAct A (x : OnePoint ℝ) =
      if (A.val 1 0 : ℝ) * x + (A.val 1 1 : ℝ) = 0 then ∞
      else (((A.val 0 0 : ℝ) * x + (A.val 0 1 : ℝ)) /
        ((A.val 1 0 : ℝ) * x + (A.val 1 1 : ℝ)) : OnePoint ℝ) := by
  rw [mobiusAct_eq_glReal_smul, OnePoint.smul_some_eq_ite]; simp

/-- `mobiusAct` is invariant under negation of the matrix. -/
@[simp] theorem mobiusAct_neg (A : GL (Fin 2) ℤ) (z : OnePoint ℝ) :
    mobiusAct (-A) z = mobiusAct A z := by
  have hmk : (Matrix.ProjGenLinGroup.mk (-A) : PGL2Z) = Matrix.ProjGenLinGroup.mk A :=
    (pgl2Z_mk_eq_mk_iff (-A) A).mpr (Or.inr rfl)
  simp only [mobiusAct_def, hmk]

@[simp] theorem mobiusAct_one (z : OnePoint ℝ) : mobiusAct 1 z = z := by
  rw [mobiusAct_def, Matrix.ProjGenLinGroup.mk_one, map_one, one_smul]

/-- Induced Möbius action of `PGL2Z` on `OnePoint ℝ`. -/
@[expose] def pglMobiusAct (g : PGL2Z) (z : OnePoint ℝ) : OnePoint ℝ :=
  (pgl2ZToReal g) • z

theorem pglMobiusAct_def (g : PGL2Z) (z : OnePoint ℝ) :
    pglMobiusAct g z = (pgl2ZToReal g) • z := rfl

@[simp] theorem pglMobiusAct_mk (A : GL (Fin 2) ℤ) (z : OnePoint ℝ) :
    pglMobiusAct (Matrix.ProjGenLinGroup.mk A) z = mobiusAct A z := rfl

/-- The involution $\mathbf{I}_1(z) = 1/z$ on `OnePoint ℝ` swapping `0` and `∞`. -/
@[expose] def involutionI1 (z : OnePoint ℝ) : OnePoint ℝ :=
  match z with | .infty => (0 : ℝ) | .some x => if x = 0 then ∞ else ((1 : ℝ) / x : ℝ)
/-- The involution $\mathbf{I}_2(z) = -1/z$ on `OnePoint ℝ` swapping `0` and `∞`. -/
@[expose] def involutionI2 (z : OnePoint ℝ) : OnePoint ℝ :=
  match z with | .infty => (0 : ℝ) | .some x => if x = 0 then ∞ else ((-1 : ℝ) / x : ℝ)
/-- The sign-flip involution $z \mapsto -z$ on `OnePoint ℝ` fixing `0` and `∞`. -/
@[expose] def negMobius (z : OnePoint ℝ) : OnePoint ℝ :=
  match z with | .infty => ∞ | .some x => (-x : ℝ)

theorem involutionI1_def (z : OnePoint ℝ) : involutionI1 z = match z with
    | .infty => (0 : ℝ) | .some x => if x = 0 then ∞ else ((1 : ℝ) / x : ℝ) := rfl
theorem involutionI2_def (z : OnePoint ℝ) : involutionI2 z = match z with
    | .infty => (0 : ℝ) | .some x => if x = 0 then ∞ else ((-1 : ℝ) / x : ℝ) := rfl
theorem negMobius_def (z : OnePoint ℝ) :
    negMobius z = match z with | .infty => ∞ | .some x => (-x : ℝ) := rfl

@[simp] theorem involutionI1_infty : involutionI1 ∞ = (0 : ℝ) := rfl
@[simp] theorem involutionI2_infty : involutionI2 ∞ = (0 : ℝ) := rfl
@[simp] theorem negMobius_infty : negMobius ∞ = ∞ := rfl
@[simp] theorem negMobius_coe (x : ℝ) : negMobius (x : OnePoint ℝ) = (-x : ℝ) := rfl
@[simp] theorem involutionI1_involutionI1 (z : OnePoint ℝ) :
    involutionI1 (involutionI1 z) = z := by
  induction z using OnePoint.rec with
  | infty => simp [involutionI1_def]
  | coe x => by_cases hx : x = 0 <;> simp [involutionI1_def, hx]
@[simp] theorem involutionI2_involutionI2 (z : OnePoint ℝ) :
    involutionI2 (involutionI2 z) = z := by
  induction z using OnePoint.rec with
  | infty => simp [involutionI2_def]
  | coe x => by_cases hx : x = 0 <;> simp [involutionI2_def, hx]
@[simp] theorem negMobius_negMobius (z : OnePoint ℝ) : negMobius (negMobius z) = z := by
  induction z using OnePoint.rec with | infty => rfl | coe x => simp [negMobius_coe]

/-- Predicate asserting that `{p1, p2}` is a reciprocal pair (invariant under `involutionI1` or
`involutionI2`). -/
@[expose] def IsReciprocalPair (p1 p2 : OnePoint ℝ) : Prop :=
  involutionI1 '' ({p1, p2} : Set (OnePoint ℝ)) = {p1, p2} ∨
    involutionI2 '' ({p1, p2} : Set (OnePoint ℝ)) = {p1, p2}
/-- Predicate asserting that `{p1, p2}` is a symmetric pair (invariant under `negMobius`). -/
@[expose] def IsSymmetricPair (p1 p2 : OnePoint ℝ) : Prop :=
  negMobius '' ({p1, p2} : Set (OnePoint ℝ)) = {p1, p2}
/-- Predicate asserting that `z : OnePoint ℝ` is fixed by the Möbius transformation of `A`. -/
@[expose] def IsMobiusFixedPoint (A : GL (Fin 2) ℤ) (z : OnePoint ℝ) : Prop := mobiusAct A z = z

theorem isReciprocalPair_def (p1 p2 : OnePoint ℝ) : IsReciprocalPair p1 p2 ↔
    involutionI1 '' ({p1, p2} : Set (OnePoint ℝ)) = {p1, p2} ∨
      involutionI2 '' ({p1, p2} : Set (OnePoint ℝ)) = {p1, p2} := Iff.rfl
theorem isSymmetricPair_def (p1 p2 : OnePoint ℝ) :
    IsSymmetricPair p1 p2 ↔ negMobius '' ({p1, p2} : Set (OnePoint ℝ)) = {p1, p2} := Iff.rfl
@[simp, grind =] theorem isMobiusFixedPoint_def (A : GL (Fin 2) ℤ) (z : OnePoint ℝ) :
    IsMobiusFixedPoint A z ↔ mobiusAct A z = z := Iff.rfl

private lemma image_pair_eq_pair_iff_of_invol {f : OnePoint ℝ → OnePoint ℝ}
    (hf : ∀ z, f (f z) = z) {p1 p2 : OnePoint ℝ} (hne : p1 ≠ p2) :
    f '' ({p1, p2} : Set (OnePoint ℝ)) = {p1, p2} ↔
      (f p1 = p1 ∧ f p2 = p2) ∨ (f p1 = p2 ∧ f p2 = p1) := by
  have hinj : Function.Injective f := fun a b h ↦ by rw [← hf a, ← hf b, h]
  constructor
  · intro heq
    have h1 : f p1 ∈ ({p1, p2} : Set (OnePoint ℝ)) := by rw [← heq]; exact ⟨p1, Or.inl rfl, rfl⟩
    have h2 : f p2 ∈ ({p1, p2} : Set (OnePoint ℝ)) := by rw [← heq]; exact ⟨p2, Or.inr rfl, rfl⟩
    have hfne : f p1 ≠ f p2 := fun h ↦ hne (hinj h)
    rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
    · exact False.elim (hfne (h1a.trans h2a.symm))
    · exact Or.inl ⟨h1a, h2b⟩
    · exact Or.inr ⟨h1b, h2a⟩
    · exact False.elim (hfne (h1b.trans h2b.symm))
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      · ext z; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨w, hw, hzw⟩ ↦ ?_, fun hz ↦ ?_⟩
        · rcases hw with rfl | rfl <;> [rw [← hzw, h1]; rw [← hzw, h2]] <;> simp
        · rcases hz with hz | hz <;> rw [hz] <;> first
            | exact ⟨p1, Or.inl rfl, h1⟩ | exact ⟨p2, Or.inr rfl, h2⟩

private lemma isReciprocalPair_coe_iff {x1 x2 : ℝ} (hne : x1 ≠ x2) :
    IsReciprocalPair (x1 : OnePoint ℝ) (x2 : OnePoint ℝ) ↔ x1 * x2 = 1 ∨ x1 * x2 = -1 := by
  have hne' : (x1 : OnePoint ℝ) ≠ (x2 : OnePoint ℝ) := fun h ↦ hne (OnePoint.coe_eq_coe.mp h)
  rw [isReciprocalPair_def, image_pair_eq_pair_iff_of_invol involutionI1_involutionI1 hne',
    image_pair_eq_pair_iff_of_invol involutionI2_involutionI2 hne']
  constructor
  · rintro ((⟨h1, h2⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩))
    · by_cases hx1 : x1 = 0; · simp [involutionI1_def, hx1] at h1
      by_cases hx2 : x2 = 0; · simp [involutionI1_def, hx2] at h2
      simp only [involutionI1_def, hx1, hx2, ↓reduceIte, OnePoint.coe_eq_coe] at h1 h2
      have h1sq : x1 ^ 2 = 1 := by have := congrArg (· * x1) h1; field_simp at this; linarith
      have h2sq : x2 ^ 2 = 1 := by have := congrArg (· * x2) h2; field_simp at this; linarith
      have hsum : x1 + x2 = 0 :=
        (mul_eq_zero.mp (by linarith : (x1 - x2) * (x1 + x2) = 0)).resolve_left
          (sub_ne_zero.mpr hne)
      right; nlinarith
    · by_cases hx1 : x1 = 0; · simp [involutionI1_def, hx1] at h1
      simp only [involutionI1_def, hx1, ↓reduceIte, OnePoint.coe_eq_coe] at h1
      left; field_simp [hx1] at h1; linarith
    · by_cases hx1 : x1 = 0; · simp [involutionI2_def, hx1] at h1
      simp only [involutionI2_def, hx1, ↓reduceIte, OnePoint.coe_eq_coe] at h1
      have h1sq : x1 ^ 2 = -1 := by have := congrArg (· * x1) h1; field_simp [hx1] at this; linarith
      nlinarith [sq_nonneg x1]
    · by_cases hx1 : x1 = 0; · simp [involutionI2_def, hx1] at h1
      simp only [involutionI2_def, hx1, ↓reduceIte, OnePoint.coe_eq_coe] at h1
      right; field_simp [hx1] at h1; linarith
  · rintro (hm | hm)
    · have hx1 : x1 ≠ 0 := by rintro rfl; simp at hm
      have hx2 : x2 ≠ 0 := by rintro rfl; simp at hm
      left; right; simp only [involutionI1_def, hx1, hx2, ↓reduceIte, OnePoint.coe_eq_coe]
      exact ⟨by field_simp; linarith, by field_simp; linarith⟩
    · have hx1 : x1 ≠ 0 := by rintro rfl; simp at hm
      have hx2 : x2 ≠ 0 := by rintro rfl; simp at hm
      right; right; simp only [involutionI2_def, hx1, hx2, ↓reduceIte, OnePoint.coe_eq_coe]
      exact ⟨by field_simp; linarith, by field_simp; linarith⟩

private lemma isSymmetricPair_coe_iff {x1 x2 : ℝ} (hne : x1 ≠ x2) :
    IsSymmetricPair (x1 : OnePoint ℝ) (x2 : OnePoint ℝ) ↔ x1 + x2 = 0 := by
  have hne' : (x1 : OnePoint ℝ) ≠ (x2 : OnePoint ℝ) := fun h ↦ hne (OnePoint.coe_eq_coe.mp h)
  rw [isSymmetricPair_def, image_pair_eq_pair_iff_of_invol negMobius_negMobius hne']; constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
    · simp only [negMobius_coe, OnePoint.coe_eq_coe] at h1 h2; exact False.elim (hne (by linarith))
    · simp only [negMobius_coe, OnePoint.coe_eq_coe] at h1; linarith
  · intro hsum; right; simp only [negMobius_coe, OnePoint.coe_eq_coe]; exact ⟨by linarith,
    by linarith⟩

private lemma isHyperbolic_iff_four_det_lt_trace_sq (A : GL (Fin 2) ℤ) :
    IsHyperbolic A ↔ 4 * A.val.det < A.val.trace ^ 2 := by
  rw [isHyperbolic_iff]; rcases gl2_det_eq_one_or_neg_one A with hd | hd <;> rw [hd]
  · omega
  · have := sq_nonneg A.val.trace; omega

private lemma pgl2Z_rev_of_symm_entries {B : GL (Fin 2) ℤ}
    (hcond : B.val 0 0 = B.val 1 1 ∨ B.val 0 1 = B.val 1 0 ∨ B.val 0 1 = -B.val 1 0) :
    Group.IsRealElem (Matrix.ProjGenLinGroup.mk B : PGL2Z) := by
  have hstep : ∀ R : GL (Fin 2) ℤ, (R * B * R⁻¹).val = B.val.det • (B⁻¹).val →
      Group.IsRealElem (Matrix.ProjGenLinGroup.mk B : PGL2Z) := by
    intro R hR; refine ⟨Matrix.ProjGenLinGroup.mk R, ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul, ← map_inv, pgl2Z_mk_eq_mk_iff]
    rcases gl2_det_eq_one_or_neg_one B with hd | hd
    · left; ext i j; have h := congrFun (congrFun hR i) j; simpa [hd] using h
    · right; ext i j; have h := congrFun (congrFun hR i) j; simpa [hd] using h
  have hsym := gl2Z_symm_rev_iff B
  rcases hcond with h | h | h
  · exact hstep matRefl (gl2Z_conj_eq_det_inv_of_mul_eq (hsym.1.mpr h))
  · exact hstep matRot (gl2Z_conj_eq_det_inv_of_mul_eq (hsym.2.1.mpr h))
  · exact hstep matSwap (gl2Z_conj_eq_det_inv_of_mul_eq (hsym.2.2.mpr h))

private lemma one_zero_ne_zero_of_hyp_trace_ne_zero {B : GL (Fin 2) ℤ}
    (hhyp : 4 * B.val.det < B.val.trace ^ 2) (htr : B.val.trace ≠ 0) : B.val 1 0 ≠ 0 := by
  intro hc0; have hdiag := gl2_diag_of_one_zero_eq_zero hc0
  rcases gl2_det_eq_one_or_neg_one B with hdet | hdet
  · obtain ⟨h00_11, h00⟩ := hdiag.1 hdet; rw [hdet] at hhyp
    rcases h00 with h1 | h1 <;> rw [Matrix.trace_fin_two, ← h00_11, h1] at hhyp <;> norm_num at hhyp
  · obtain ⟨h00_11, _⟩ := hdiag.2 hdet; apply htr; rw [Matrix.trace_fin_two, h00_11]; ring

private lemma exists_two_fixed_points_of_symm_entries {B : GL (Fin 2) ℤ}
    (hhyp : 4 * B.val.det < B.val.trace ^ 2) (htr : B.val.trace ≠ 0)
    (hcond : B.val 0 0 = B.val 1 1 ∨ B.val 0 1 = B.val 1 0 ∨ B.val 0 1 = -B.val 1 0) :
    ∃ p1 p2 : OnePoint ℝ, p1 ≠ p2 ∧ IsMobiusFixedPoint B p1 ∧ IsMobiusFixedPoint B p2 ∧
      (IsReciprocalPair p1 p2 ∨ IsSymmetricPair p1 p2) := by
  let a : ℝ := B.val 0 0; let b : ℝ := B.val 0 1
  let c : ℝ := B.val 1 0; let d : ℝ := B.val 1 1
  have hc_ne : c ≠ 0 := Int.cast_ne_zero.mpr (one_zero_ne_zero_of_hyp_trace_ne_zero hhyp htr)
  let Δ : ℝ := (d - a) ^ 2 + 4 * b * c
  have hΔ : 0 < Δ := by
    have htr_det : ((B.val.trace : ℤ) ^ 2 - 4 * B.val.det : ℤ) > 0 := by omega
    have hreal : (0 : ℝ) < (B.val.trace : ℝ) ^ 2 - 4 * (B.val.det : ℝ) := by exact_mod_cast htr_det
    have hid : Δ = (B.val.trace : ℝ) ^ 2 - 4 * (B.val.det : ℝ) := by
      dsimp [Δ, a, b, c, d]; rw [Matrix.trace_fin_two, Matrix.det_fin_two]; push_cast; ring
    rw [hid]; exact hreal
  have hsqrt_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ
  let x1 : ℝ := (-(d - a) + Real.sqrt Δ) / (2 * c); let x2 : ℝ := (-(d - a) - Real.sqrt Δ) / (2 * c)
  have hxne : x1 ≠ x2 := by
    intro h; have hsub : x1 - x2 = Real.sqrt Δ / c := by dsimp [x1, x2]; field_simp; ring
    rw [sub_eq_zero.mpr h, eq_comm, div_eq_zero_iff] at hsub
    rcases hsub with h0 | h0 <;> [linarith; exact hc_ne h0]
  have hdet_ne : a * d - b * c ≠ 0 := by
    have hid : a * d - b * c = (B.val.det : ℝ) := by
      dsimp [a, b, c, d]; rw [Matrix.det_fin_two]; push_cast; rfl
    rw [hid]; exact Int.cast_ne_zero.mpr B.det_ne_zero
  have hfix : ∀ x : ℝ, c * x ^ 2 + (d - a) * x - b = 0 → IsMobiusFixedPoint B (x : OnePoint ℝ) := by
    intro x hx
    have hden : c * x + d ≠ 0 := by
      intro hd0; have hnum : a * x + b = 0 := by linear_combination x * hd0 - hx
      exact hdet_ne (by linear_combination a * hd0 - c * hnum)
    rw [isMobiusFixedPoint_def, mobiusAct_coe]; simp only [c, d] at hden
    simp only [hden, ↓reduceIte, OnePoint.coe_eq_coe]; rw [div_eq_iff hden]; linear_combination -hx
  have hsqΔ : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ.le
  have hquad1 : c * x1 ^ 2 + (d - a) * x1 - b = 0 := by
    dsimp [x1]; field_simp; linear_combination hsqΔ
  have hquad2 : c * x2 ^ 2 + (d - a) * x2 - b = 0 := by
    dsimp [x2]; field_simp; linear_combination hsqΔ
  refine ⟨↑x1, ↑x2, fun h ↦ hxne (OnePoint.coe_eq_coe.mp h), hfix x1 hquad1, hfix x2 hquad2, ?_⟩
  have hsum : x1 + x2 = (a - d) / c := by dsimp [x1, x2]; field_simp; ring
  have hprod : x1 * x2 = -b / c := by
    dsimp [x1, x2]; field_simp; linear_combination -hsqΔ
  rcases hcond with h00 | h01 | h01
  · right; rw [isSymmetricPair_coe_iff hxne, hsum]
    have had : a = d := by dsimp [a, d]; exact congrArg Int.cast h00
    rw [had, sub_self, zero_div]
  · left; rw [isReciprocalPair_coe_iff hxne, hprod]; right
    have hbc : b = c := by dsimp [b, c]; exact congrArg Int.cast h01
    rw [hbc]; field_simp
  · left; rw [isReciprocalPair_coe_iff hxne, hprod]; left
    have hbc : b = -c := by dsimp [b, c]; exact_mod_cast h01
    rw [hbc]; field_simp

/-- Repaired characterization of reversibility in `PGL(2, ℤ)` for hyperbolic elements:
`Matrix.ProjGenLinGroup.mk A : PGL2Z` is reversible iff `A` is conjugate in `PGL2Z` to some `B`
having two distinct fixed points in `OnePoint ℝ` forming a reciprocal or symmetric pair. -/
theorem pgl2Z_isRealElem_iff_of_isHyperbolic {A : GL (Fin 2) ℤ} (h : IsHyperbolic A) :
    Group.IsRealElem (Matrix.ProjGenLinGroup.mk A : PGL2Z) ↔
      ∃ B : GL (Fin 2) ℤ,
        IsConj (Matrix.ProjGenLinGroup.mk A : PGL2Z) (Matrix.ProjGenLinGroup.mk B) ∧
        ∃ p1 p2 : OnePoint ℝ, p1 ≠ p2 ∧
          IsMobiusFixedPoint B p1 ∧ IsMobiusFixedPoint B p2 ∧
          (IsReciprocalPair p1 p2 ∨ IsSymmetricPair p1 p2) := by
  have hhyp : 4 * A.val.det < A.val.trace ^ 2 := (isHyperbolic_iff_four_det_lt_trace_sq A).mp h
  constructor
  · rintro ⟨q, hq⟩
    induction q using Matrix.ProjGenLinGroup.induction_on with | mk R =>
    rw [← map_inv, ← map_mul, ← map_mul, ← map_inv, pgl2Z_mk_eq_mk_iff] at hq
    by_cases htr : A.val.trace = 0
    · have hdet_neg : A.val.det = -1 := by
        rcases gl2_det_eq_one_or_neg_one A with hd | hd
        · rw [hd, htr] at hhyp; norm_num at hhyp
        · exact hd
      have hsq : A ^ 2 = 1 :=
        (gl2_pow_two_of_trace_zero htr).2 hdet_neg
      have hAne : A ≠ 1 := fun h1 ↦ by
        rw [h1, Units.val_one, Matrix.det_one] at hdet_neg; norm_num at hdet_neg
      rcases gl2Z_involution_classification hsq hAne with hc | hc | hc
      · exact False.elim (by
          have := det_eq_of_isConj hc; rw [matNegOne_det, hdet_neg] at this; omega)
      · refine ⟨matSwap, Matrix.ProjGenLinGroup.mk.map_isConj hc.symm,
          ((1 : ℝ) : OnePoint ℝ), ((-1 : ℝ) : OnePoint ℝ),
          OnePoint.coe_eq_coe.ne.mpr (by norm_num), ?_, ?_, Or.inl ?_⟩
        · rw [isMobiusFixedPoint_def, mobiusAct_coe]; simp [matSwap_def]
        · rw [isMobiusFixedPoint_def, mobiusAct_coe]; simp [matSwap_def]
        · rw [isReciprocalPair_coe_iff (by norm_num)]; right; norm_num
      · refine ⟨matRefl, Matrix.ProjGenLinGroup.mk.map_isConj hc.symm,
          ((0 : ℝ) : OnePoint ℝ), ∞, OnePoint.coe_ne_infty (0 : ℝ), ?_, ?_, Or.inr ?_⟩
        · rw [isMobiusFixedPoint_def, mobiusAct_coe]; simp [matRefl_def]
        · simp [isMobiusFixedPoint_def, mobiusAct_infty, matRefl_def]
        · rw [isSymmetricPair_def,
            image_pair_eq_pair_iff_of_invol negMobius_negMobius (OnePoint.coe_ne_infty (0 : ℝ))]
          exact Or.inl ⟨by simp, rfl⟩
    · have hM : (2 : ℤ) • A.val - A.val.trace • 1 ≠ 0 := by
        intro h0
        have he (i j : Fin 2) : ((2 : ℤ) • A.val - A.val.trace • 1) i j = 0 :=
          congrFun (congrFun h0 i) j
        have h01 := he 0 1; have h10 := he 1 0; have h00 := he 0 0
        rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gl2_smul_one_apply] at h01 h10 h00
        rw [Matrix.trace_fin_two] at h00; simp at h01 h10 h00
        rw [Matrix.det_fin_two, Matrix.trace_fin_two] at hhyp; nlinarith
      have hconj_mul : R.val * A.val = (A.val.trace • 1 - A.val) * R.val := by
        have hdet_case : (R * A * R⁻¹).val = A.val.det • (A⁻¹).val := by
          rcases hq with hpos | hneg
          · rcases gl2_det_eq_one_or_neg_one A with hdet | hdet
            · have := congrArg Units.val hpos; simpa [hdet] using this
            · have htr_inv : (A⁻¹).val.trace = A.val.trace := by
                have := congrArg (fun X ↦ X.val.trace) hpos
                rw [gl2_trace_conj] at this; exact this.symm
              have hm := congrArg Matrix.trace (gl2_add_det_mul_inv A)
              rw [hdet] at hm; simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
                Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat, htr_inv] at hm
              exact False.elim (htr (by linarith))
          · rcases gl2_det_eq_one_or_neg_one A with hdet | hdet
            · have htr_neg_inv : (-A⁻¹).val.trace = A.val.trace := by
                have := congrArg (fun X ↦ X.val.trace) hneg
                rw [gl2_trace_conj] at this; exact this.symm
              have hm := congrArg Matrix.trace (gl2_add_inv hdet)
              simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
                smul_eq_mul, Nat.cast_ofNat] at hm
              have hnegtr : (-A⁻¹).val.trace = -(A⁻¹).val.trace := by
                rw [Units.val_neg, Matrix.trace_neg]
              rw [hnegtr] at htr_neg_inv; exact False.elim (htr (by linarith))
            · have := congrArg Units.val hneg; simpa [hdet] using this
        have hinv : A.val.det • (A⁻¹).val = A.val.trace • 1 - A.val := by
          calc A.val.det • (A⁻¹).val = (A.val + A.val.det • (A⁻¹).val) - A.val := by abel
            _ = A.val.trace • 1 - A.val := by rw [gl2_add_det_mul_inv A]
        rw [Units.val_mul, Units.val_mul, hinv] at hdet_case
        calc R.val * A.val = R.val * A.val * ((R⁻¹).val * R.val) := by
              rw [R.inv_mul, Matrix.mul_one]
          _ = (R.val * A.val * (R⁻¹).val) * R.val := by simp only [Matrix.mul_assoc]
          _ = (A.val.trace • 1 - A.val) * R.val := by rw [hdet_case]
      obtain ⟨B, hAB, hcond⟩ := gl2Z_conj_symmetric_of_mul_eq_trace_sub hM hconj_mul
      have hBhyp : 4 * B.val.det < B.val.trace ^ 2 := by
        obtain ⟨C, rfl⟩ := isConj_iff.mp hAB; rw [gl2_det_conj, gl2_trace_conj]; exact hhyp
      have hBtr : B.val.trace ≠ 0 := by
        obtain ⟨C, rfl⟩ := isConj_iff.mp hAB; rw [gl2_trace_conj]; exact htr
      obtain ⟨p1, p2, hpne, hp1, hp2, hpair⟩ :=
        exists_two_fixed_points_of_symm_entries hBhyp hBtr hcond
      exact ⟨B, Matrix.ProjGenLinGroup.mk.map_isConj hAB,
        p1, p2, hpne, hp1, hp2, hpair⟩
  · rintro ⟨B, hconj, p1, p2, hpne, hp1, hp2, hpair⟩
    apply fun hr ↦ Group.IsRealElem.of_isConj hr hconj.symm
    have hBhyp : 4 * B.val.det < B.val.trace ^ 2 := by
      obtain ⟨q, hq⟩ := isConj_iff.mp hconj
      induction q using Matrix.ProjGenLinGroup.induction_on with | mk C =>
      rw [← map_inv, ← map_mul, ← map_mul, pgl2Z_mk_eq_mk_iff] at hq
      rcases hq with heq | heq
      · rw [← heq, gl2_det_conj, gl2_trace_conj]; exact hhyp
      · have hd : (C * A * C⁻¹).val.det = (-B).val.det := congrArg (fun X ↦ X.val.det) heq
        have ht : (C * A * C⁻¹).val.trace = (-B).val.trace := congrArg (fun X ↦ X.val.trace) heq
        rw [gl2_det_conj] at hd; rw [gl2_trace_conj] at ht
        have hd' : (-B).val.det = B.val.det := by rw [Units.val_neg, Matrix.det_neg]; simp
        have ht' : (-B).val.trace = -B.val.trace := by simp
        rw [hd'] at hd; rw [ht'] at ht; rw [hd, ht] at hhyp; nlinarith
    by_cases hc0 : B.val 1 0 = 0
    · have hdiag := gl2_diag_of_one_zero_eq_zero hc0
      rcases gl2_det_eq_one_or_neg_one B with hdet | hdet
      · obtain ⟨h00_11, h00⟩ := hdiag.1 hdet; rw [hdet] at hBhyp
        rcases h00 with h1 | h1 <;> rw [Matrix.trace_fin_two, ← h00_11, h1] at hBhyp <;>
          norm_num at hBhyp
      · obtain ⟨h00_11, _⟩ := hdiag.2 hdet
        have htr0 : B.val.trace = 0 := by rw [Matrix.trace_fin_two, h00_11]; ring
        have hBsq : B ^ 2 = 1 :=
          (gl2_pow_two_of_trace_zero htr0).2 hdet
        exact Group.isRealElem_of_sq_eq_one
          (by rw [← map_pow, hBsq, Matrix.ProjGenLinGroup.mk_one])
    · have hc_real : (B.val 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc0
      have hnot_infty : ∀ p : OnePoint ℝ, IsMobiusFixedPoint B p → p ≠ ∞ := by
        intro p hp hinf; subst hinf; rw [isMobiusFixedPoint_def, mobiusAct_infty] at hp
        simp only [hc_real, ↓reduceIte] at hp; exact OnePoint.coe_ne_infty _ hp
      obtain ⟨x1, rfl⟩ := OnePoint.ne_infty_iff_exists.mp (hnot_infty p1 hp1)
      obtain ⟨x2, rfl⟩ := OnePoint.ne_infty_iff_exists.mp (hnot_infty p2 hp2)
      have hxne : x1 ≠ x2 := fun h ↦ hpne (by rw [h])
      let a : ℝ := B.val 0 0; let b : ℝ := B.val 0 1
      let c : ℝ := B.val 1 0; let d : ℝ := B.val 1 1
      have hquad : ∀ x : ℝ, IsMobiusFixedPoint B (x : OnePoint ℝ) →
          c * x ^ 2 + (d - a) * x - b = 0 := by
        intro x hx; rw [isMobiusFixedPoint_def, mobiusAct_coe] at hx
        by_cases hden : c * x + d = 0
        · simp only [c, d] at hden; simp only [hden, ↓reduceIte] at hx
          exact False.elim (OnePoint.infty_ne_coe x hx)
        · simp only [c, d] at hden; simp only [hden, ↓reduceIte, OnePoint.coe_eq_coe] at hx
          have hx' : (a * x + b) / (c * x + d) = x := hx; rw [div_eq_iff hden] at hx'; linarith
      have hq1 := hquad x1 hp1; have hq2 := hquad x2 hp2
      have hfac : (x1 - x2) * (c * (x1 + x2) + (d - a)) = 0 := by linear_combination hq1 - hq2
      have hsum : c * (x1 + x2) = a - d := by
        have := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hxne); linarith
      have hprod : c * (x1 * x2) = -b := by linear_combination -hq1 + x1 * hsum
      have hcond : B.val 0 0 = B.val 1 1 ∨ B.val 0 1 = B.val 1 0 ∨ B.val 0 1 = -B.val 1 0 := by
        rcases hpair with hrec | hsym
        · rcases (isReciprocalPair_coe_iff hxne).mp hrec with hm | hm
          · right; right; rw [hm, mul_one] at hprod
            have hbc : (B.val 0 1 : ℝ) = ((-B.val 1 0 : ℤ) : ℝ) := by
              push_cast; dsimp [b, c] at hprod; linarith
            exact_mod_cast hbc
          · right; left; rw [hm, mul_neg, mul_one] at hprod
            have hbc : (B.val 0 1 : ℝ) = (B.val 1 0 : ℝ) := by dsimp [b, c] at hprod; linarith
            exact_mod_cast hbc
        · left; rw [(isSymmetricPair_coe_iff hxne).mp hsym, mul_zero] at hsum
          have had : (B.val 0 0 : ℝ) = (B.val 1 1 : ℝ) := by dsimp [a, d] at hsum; linarith
          exact_mod_cast had
      exact pgl2Z_rev_of_symm_entries hcond

/-! ### Theorem 3.5: Strong reversibility in `GL (Fin 2) ℤ` -/

private lemma isElliptic_quad_pos {A : GL (Fin 2) ℤ} (h : IsElliptic A)
    {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    A.val 1 0 ≠ 0 ∧ 4 * A.val 1 0 * quadForm A.val x y =
      (2 * A.val 1 0 * x + (A.val 1 1 - A.val 0 0) * y) ^ 2 + (4 - A.val.trace ^ 2) * y ^ 2 ∧
      quadForm A.val x y ≠ 0 := by
  obtain ⟨hdet, habs⟩ := (isElliptic_iff A).mp h
  have htr_sq : A.val.trace ^ 2 ≤ 1 := by nlinarith [sq_abs A.val.trace, abs_nonneg A.val.trace]
  have hcne : A.val 1 0 ≠ 0 := by
    intro hc0; obtain ⟨h00_11, h00⟩ := (gl2_diag_of_one_zero_eq_zero hc0).1 hdet
    rcases h00 with h1 | h1 <;> rw [Matrix.trace_fin_two, ← h00_11, h1] at habs <;> norm_num at habs
  have hbc : 4 * A.val 0 1 * A.val 1 0 = 4 * A.val 0 0 * A.val 1 1 - 4 := by
    have hd : A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using hdet
    linarith
  have hid : 4 * A.val 1 0 * quadForm A.val x y =
      (2 * A.val 1 0 * x + (A.val 1 1 - A.val 0 0) * y) ^ 2 + (4 - A.val.trace ^ 2) * y ^ 2 := by
    unfold quadForm; rw [Matrix.trace_fin_two]; linear_combination -y ^ 2 * hbc
  refine ⟨hcne, hid, fun hq ↦ ?_⟩
  rw [hq, mul_zero] at hid
  have hy0 : y = 0 := by
    nlinarith [sq_nonneg (2 * A.val 1 0 * x + (A.val 1 1 - A.val 0 0) * y), sq_nonneg y]
  have hx0 : x = 0 := by
    rw [hy0] at hid
    exact (mul_eq_zero.mp (by nlinarith : 2 * A.val 1 0 * x = 0)).resolve_left (by omega)
  rcases hxy with hx | hy <;> contradiction

/-- Every elliptic matrix in `GL (Fin 2) ℤ` is strongly reversible. -/
theorem gl2Z_isStronglyRealElem_of_isElliptic {A : GL (Fin 2) ℤ} (h : IsElliptic A) :
    Group.IsStronglyRealElem A := by
  obtain ⟨hdet, habs⟩ := (isElliptic_iff A).mp h
  obtain ⟨C, _, hB10_ne, hmin⟩ := exists_conj_quadForm_min A
    fun x y hxy ↦ (isElliptic_quad_pos h hxy).2.2
  let B := C⁻¹ * A * C
  have hBell : IsElliptic B := by
    rw [isElliptic_iff, show B.val.det = A.val.det from gl2_det_inv_conj C A,
      show B.val.trace = A.val.trace from gl2_trace_inv_conj C A]; exact ⟨hdet, habs⟩
  obtain ⟨k, hk⟩ := exists_nearest_half_mul (B.val 1 1 - B.val 0 0) (B.val 1 0) hB10_ne
  have hk_id := (isElliptic_quad_pos hBell (x := k) (y := 1) (Or.inr one_ne_zero)).2.1
  have h4id : 4 * B.val 1 0 * quadForm B.val k 1 =
      (2 * B.val 1 0 * k + (B.val 1 1 - B.val 0 0)) ^ 2 + (4 - B.val.trace ^ 2) := by
    linear_combination hk_id
  have htrB : B.val.trace ^ 2 ≤ 1 := by
    have habsB := ((isElliptic_iff B).mp hBell).2
    nlinarith [sq_abs B.val.trace, abs_nonneg B.val.trace]
  have hc_abs_one : |B.val 1 0| = 1 := abs_eq_one_of_quad_bound hB10_ne
    (hmin k 1 (Or.inr one_ne_zero)) hk (by omega) (by nlinarith [sq_nonneg B.val.trace]) h4id
  let U := mkGL2 1 k 0 1 (by simp); let B' := U⁻¹ * B * U
  have hU := conj_shear_upper k B
  have hB'det : B'.val.det = 1 := by
    rw [show B' = U⁻¹ * B * U from rfl, gl2_det_inv_conj, ((isElliptic_iff B).mp hBell).1]
  have hB'tr : B'.val.trace = B.val.trace := gl2_trace_inv_conj U B
  have hsum_le : (B'.val 0 0 + B'.val 1 1) ^ 2 ≤ 1 := by
    rwa [← Matrix.trace_fin_two, hB'tr]
  have hdiff_le : (B'.val 1 1 - B'.val 0 0) ^ 2 ≤ 1 := by
    have hd : B'.val 1 1 - B'.val 0 0 = 2 * B.val 1 0 * k + (B.val 1 1 - B.val 0 0) := by
      rw [hU.1, hU.2.2.2]; ring
    rw [hd]; have hk1 : |2 * B.val 1 0 * k + (B.val 1 1 - B.val 0 0)| ≤ 1 := by
      rwa [hc_abs_one] at hk
    have hsq1 : (2 * B.val 1 0 * k + (B.val 1 1 - B.val 0 0)) ^ 2 ≤ (1 : ℤ) ^ 2 :=
      sq_le_sq.mpr (by simpa using hk1)
    linarith
  have h00_mul_11 : B'.val 0 0 * B'.val 1 1 = 0 := by
    have : B'.val 0 0 ^ 2 + B'.val 1 1 ^ 2 ≤ 1 := by linarith
    by_contra hne
    have h1 : B'.val 0 0 ≠ 0 := left_ne_zero_of_mul hne
    have h2 : B'.val 1 1 ≠ 0 := right_ne_zero_of_mul hne
    nlinarith [sq_nonneg (|B'.val 0 0| - 1), sq_nonneg (|B'.val 1 1| - 1),
      sq_abs (B'.val 0 0), sq_abs (B'.val 1 1), abs_pos.mpr h1, abs_pos.mpr h2]
  have hbc' : B'.val 0 1 = -B'.val 1 0 := by
    rw [Matrix.det_fin_two, h00_mul_11, zero_sub] at hB'det
    have hsq' : B'.val 0 1 * B'.val 1 0 = -1 := by linarith
    have h10_cases : B'.val 1 0 = 1 ∨ B'.val 1 0 = -1 := by
      rw [hU.2.2.1]; exact (abs_eq (zero_le_one' ℤ)).mp hc_abs_one
    rcases h10_cases with h1 | h1 <;> rw [h1] at hsq' ⊢ <;> linarith
  have hB'strong : Group.IsStronglyRealElem B' :=
    ⟨matSwap, matSwap_sq, Units.ext (by
      simpa [hB'det] using gl2Z_conj_eq_det_inv_of_mul_eq ((gl2Z_symm_rev_iff B').2.2.mpr hbc'))⟩
  exact hB'strong.of_isConj (isConj_iff.mpr ⟨C * U, by
    calc (C * U) * B' * (C * U)⁻¹ = C * U * (U⁻¹ * (C⁻¹ * A * C) * U) * U⁻¹ * C⁻¹ := by
          simp [B', B, mul_assoc]
      _ = A := by group⟩)

/-- Every parabolic matrix in `GL (Fin 2) ℤ` is strongly reversible. -/
theorem gl2Z_isStronglyRealElem_of_isParabolic {A : GL (Fin 2) ℤ} (h : IsParabolic A) :
    Group.IsStronglyRealElem A := by
  obtain ⟨hdet, htr⟩ := (isParabolic_iff A).mp h
  let s : ℤ := if A.val.trace = 2 then 1 else -1
  have hs_tr : A.val.trace = 2 * s := by rcases htr with ht | ht <;> simp [s, ht]
  have hs_sq : s ^ 2 = 1 := by rcases htr with ht | ht <;> simp [s, ht]
  by_cases hsc : A.val = s • (1 : Matrix (Fin 2) (Fin 2) ℤ)
  · rcases gl2_val_eq_one_or_neg_one_of_scalar hsc with rfl | rfl
    · exact Group.isStronglyRealElem_of_sq_eq_one (one_pow 2)
    · exact Group.isStronglyRealElem_of_sq_eq_one matNegOne_sq
  · have hnilp : (A.val - s • 1) * (A.val - s • 1) = 0 := by
      have heq : (A.val - s • 1) * (A.val - s • 1) = A.val ^ 2 - (2 * s) • A.val + (s ^ 2) • 1 := by
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
        fin_cases i <;> fin_cases j <;> simp <;> ring
      rw [heq, ← hs_tr, hs_sq, ← hdet]; exact gl2_cayley_hamilton A
    have hcol : ∀ j : Fin 2, A.val 0 0 * (A.val - s • 1) 0 j +
        A.val 0 1 * (A.val - s • 1) 1 j = s * (A.val - s • 1) 0 j ∧
        A.val 1 0 * (A.val - s • 1) 0 j + A.val 1 1 * (A.val - s • 1) 1 j =
          s * (A.val - s • 1) 1 j := by
      intro j
      have h0 := congrFun (congrFun hnilp 0) j; have h1 := congrFun (congrFun hnilp 1) j
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at h0 h1
      fin_cases j <;> simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, sub_zero] at h0 h1 ⊢ <;>
        exact ⟨by linarith, by linarith⟩
    have hex : ∃ u0 u1 : ℤ, (u0 ≠ 0 ∨ u1 ≠ 0) ∧
        A.val 0 0 * u0 + A.val 0 1 * u1 = s * u0 ∧ A.val 1 0 * u0 + A.val 1 1 * u1 = s * u1 := by
      by_cases hc0 : (A.val - s • 1) 0 0 ≠ 0 ∨ (A.val - s • 1) 1 0 ≠ 0
      · exact ⟨_, _, hc0, hcol 0⟩
      · have hc1 : (A.val - s • 1) 0 1 ≠ 0 ∨ (A.val - s • 1) 1 1 ≠ 0 := by
          push Not at hc0; by_contra h1; push Not at h1; apply hsc; ext i j
          have hij : (A.val - s • 1) i j = 0 := by
            fin_cases i <;> fin_cases j <;> [exact hc0.1; exact h1.1; exact hc0.2; exact h1.2]
          rw [Matrix.sub_apply] at hij; exact sub_eq_zero.mp hij
        exact ⟨_, _, hc1, hcol 1⟩
    obtain ⟨u0, u1, hu, he0, he1⟩ := hex
    obtain ⟨x, y, g, C, _, hx, hy, hC0, hC1, _⟩ := exists_primitive_basis_matrix u0 u1 hu
    have hgne : (g : ℤ) ≠ 0 := by omega
    have he0' : A.val 0 0 * x + A.val 0 1 * y = s * x := by
      apply mul_right_cancel₀ hgne
      linear_combination he0 - A.val 0 0 * hx - A.val 0 1 * hy + s * hx
    have he1' : A.val 1 0 * x + A.val 1 1 * y = s * y := by
      apply mul_right_cancel₀ hgne
      linear_combination he1 - A.val 1 0 * hx - A.val 1 1 * hy + s * hy
    obtain ⟨hB00, hB10⟩ := conj_col_of_eigenvector hC0 hC1 he0' he1'
    let B := C⁻¹ * A * C
    have hBdet : B.val.det = 1 := by rw [show B = C⁻¹ * A * C from rfl, gl2_det_inv_conj, hdet]
    have hB11 : B.val 1 1 = s := by
      rw [Matrix.det_fin_two] at hBdet
      change B.val 0 0 * B.val 1 1 - B.val 0 1 * B.val 1 0 = 1 at hBdet
      rw [hB00, hB10] at hBdet; rcases htr with ht | ht <;> simp [s, ht] at hBdet ⊢ <;> linarith
    have hBstrong : Group.IsStronglyRealElem B :=
      ⟨matRefl, matRefl_sq, Units.ext (by
        simpa [hBdet] using
          gl2Z_conj_eq_det_inv_of_mul_eq ((gl2Z_symm_rev_iff B).1.mpr (hB00.trans hB11.symm)))⟩
    exact hBstrong.of_isConj (isConj_iff.mpr ⟨C, by simp [B, mul_assoc]⟩)

/-- Characterization of strong reversibility for determinant-one hyperbolic matrices in
`GL (Fin 2) ℤ`. -/
theorem gl2Z_isStronglyRealElem_of_isDetOneHyperbolic {A : GL (Fin 2) ℤ}
    (h : IsDetOneHyperbolic A) :
    Group.IsStronglyRealElem A ↔
      ∃ B : GL (Fin 2) ℤ, IsConj A B ∧ (B.val 0 0 = B.val 1 1 ∨ B.val 0 1 = -B.val 1 0) := by
  obtain ⟨hdet, htr4⟩ := (isDetOneHyperbolic_def A).mp h
  constructor
  · rintro ⟨R, hRsq, hR⟩
    have hAsq_ne : A ^ 2 ≠ 1 := by
      intro hsq; rcases gl2Z_involution_det_one hsq hdet with rfl | rfl <;> simp at htr4
    have hRne : R ≠ 1 := fun h1 ↦ by
      rw [h1, one_mul, inv_one, mul_one] at hR
      exact hAsq_ne (by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr hR)
    have step_inv := fun (Q C : GL (Fin 2) ℤ) (hQ : C * R * C⁻¹ = Q) ↦
      gl2Z_conj_mul_eq_trace_sub (gl2Z_mul_eq_trace_sub_of_conj_inv hdet hR) hQ
    rcases gl2Z_involution_classification hRsq hRne with hc | hc | hc
    · obtain ⟨C, hC⟩ := isConj_iff.mp hc
      have hRneg : R = -1 := by rw [← hC, matNegOne_def]; simp
      rw [hRneg, neg_mul, inv_neg, inv_one, mul_neg, mul_one, neg_neg, one_mul] at hR
      exact False.elim (hAsq_ne (by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr hR))
    · obtain ⟨C, hC⟩ := isConj_iff.mp hc.symm
      exact ⟨C * A * C⁻¹, isConj_iff.mpr ⟨C, rfl⟩,
        Or.inr ((gl2Z_symm_rev_iff _).2.2.mp (step_inv matSwap C hC))⟩
    · obtain ⟨C, hC⟩ := isConj_iff.mp hc.symm
      exact ⟨C * A * C⁻¹, isConj_iff.mpr ⟨C, rfl⟩,
        Or.inl ((gl2Z_symm_rev_iff _).1.mp (step_inv matRefl C hC))⟩
  · rintro ⟨B, hconj, hcond⟩
    have hBdet : B.val.det = 1 := (det_eq_of_isConj hconj).symm.trans hdet
    have hBstrong : Group.IsStronglyRealElem B := by
      rcases hcond with h00 | h01
      · exact ⟨matRefl, matRefl_sq, Units.ext (by
          simpa [hBdet] using gl2Z_conj_eq_det_inv_of_mul_eq ((gl2Z_symm_rev_iff B).1.mpr h00))⟩
      · exact ⟨matSwap, matSwap_sq, Units.ext (by
          simpa [hBdet] using gl2Z_conj_eq_det_inv_of_mul_eq ((gl2Z_symm_rev_iff B).2.2.mpr h01))⟩
    exact hBstrong.of_isConj hconj.symm

/-- For matrices in `GL (Fin 2) ℤ` of determinant `-1`, strong reversibility holds if and only
if `A ^ 2 = 1`. -/
theorem gl2Z_isStronglyRealElem_iff_of_det_neg_one {A : GL (Fin 2) ℤ} (hdet : A.val.det = -1) :
    Group.IsStronglyRealElem A ↔ A ^ 2 = 1 := by
  refine ⟨fun hs ↦ ?_, Group.isStronglyRealElem_of_sq_eq_one⟩
  rcases (gl2Z_isRealElem_iff A).mp hs.isRealElem with ⟨_, hsq⟩ | ⟨h1, _⟩
  · exact hsq
  · omega

/-- Combined characterization of strong reversibility for all hyperbolic matrices in
`GL (Fin 2) ℤ`, splitting into `det(A) = 1` versus `det(A) = -1`. -/
theorem gl2Z_isStronglyRealElem_of_isHyperbolic {A : GL (Fin 2) ℤ} (h : IsHyperbolic A) :
    Group.IsStronglyRealElem A ↔
      (A.val.det = 1 ∧
        ∃ B : GL (Fin 2) ℤ, IsConj A B ∧ (B.val 0 0 = B.val 1 1 ∨ B.val 0 1 = -B.val 1 0)) ∨
      (A.val.det = -1 ∧ A ^ 2 = 1) := by
  have hhyp : 4 * A.val.det < A.val.trace ^ 2 := (isHyperbolic_iff_four_det_lt_trace_sq A).mp h
  rcases gl2_det_eq_one_or_neg_one A with hdet | hdet
  · rw [gl2Z_isStronglyRealElem_of_isDetOneHyperbolic
      ((isDetOneHyperbolic_def A).mpr ⟨hdet, by rw [hdet] at hhyp; linarith⟩)]
    exact ⟨fun hex ↦ Or.inl ⟨hdet, hex⟩, fun h0 ↦ h0.elim (·.2) (fun ⟨_, _⟩ ↦ by omega)⟩
  · rw [gl2Z_isStronglyRealElem_iff_of_det_neg_one hdet]
    exact ⟨fun hsq ↦ Or.inr ⟨hdet, hsq⟩, fun h0 ↦ h0.elim (fun ⟨_, _⟩ ↦ by omega) (·.2)⟩

/-- Non-vacuity witnesses for the `GL (Fin 2) ℤ` classification and strong-reversibility
theorems: non-degenerate elliptic (`matRot`), parabolic (`shearMat`), determinant-one hyperbolic
strongly reversible (`mkGL2 2 1 1 1`), and determinant-`-1` hyperbolic non-reversible
(`mkGL2 1 1 2 1`) elements. -/
theorem gl2Z_classification_nonvacuous_witnesses :
    (matRot ≠ 1 ∧ matRot ≠ -1 ∧ IsElliptic matRot ∧ Group.IsStronglyRealElem matRot) ∧
    (shearMat ≠ 1 ∧ shearMat ≠ -1 ∧ IsParabolic shearMat ∧ Group.IsStronglyRealElem shearMat) ∧
    (let H1 := mkGL2 2 1 1 1 (by decide);
      H1 ≠ 1 ∧ H1 ≠ -1 ∧ IsDetOneHyperbolic H1 ∧ IsHyperbolic H1 ∧
        Group.IsStronglyRealElem H1) ∧
    (let H2 := mkGL2 1 1 2 1 (by decide);
      H2 ≠ 1 ∧ H2 ≠ -1 ∧ H2.val.det = -1 ∧ IsHyperbolic H2 ∧
        ¬ Group.IsRealElem H2 ∧ ¬ Group.IsStronglyRealElem H2) := by
  have hRotEll : IsElliptic matRot :=
    (isElliptic_iff matRot).mpr ⟨matRot_det, by rw [Matrix.trace_fin_two]; simp [matRot_def]⟩
  let H1 := mkGL2 2 1 1 1 (by decide)
  have hH1det1 : IsDetOneHyperbolic H1 :=
    (isDetOneHyperbolic_def H1).mpr ⟨by simp [H1], by rw [Matrix.trace_fin_two]; simp [H1]⟩
  have hH1strong : Group.IsStronglyRealElem H1 :=
    (gl2Z_isStronglyRealElem_of_isDetOneHyperbolic hH1det1).mpr
      ⟨mkGL2 3 (-1) 1 0 (by decide),
        isConj_iff.mpr ⟨mkGL2 1 1 0 1 (by decide),
          by ext i j; fin_cases i <;> fin_cases j <;> decide⟩,
        Or.inr (by decide)⟩
  let H2 := mkGL2 1 1 2 1 (by decide)
  have hH2notReal : ¬ Group.IsRealElem H2 := by
    intro h
    rcases (gl2Z_isRealElem_iff H2).mp h with ⟨_, hsq⟩ | ⟨hdet1, _⟩
    · have h00 := congrArg (fun X : GL (Fin 2) ℤ ↦ X.val 0 0) hsq
      simp [H2, sq, Matrix.mul_apply, Fin.sum_univ_two] at h00
    · have hdetneg : H2.val.det = -1 := by simp [H2]
      omega
  have ne_of_00 : ∀ {M : GL (Fin 2) ℤ}, M.val 0 0 ≠ 1 → M ≠ 1 := fun hne h ↦
    hne (congrArg (fun X : GL (Fin 2) ℤ ↦ X.val 0 0) h)
  have ne_neg_of_00 : ∀ {M : GL (Fin 2) ℤ}, M.val 0 0 ≠ -1 → M ≠ -1 := fun hne h ↦
    hne (congrArg (fun X : GL (Fin 2) ℤ ↦ X.val 0 0) h)
  have ne_of_01 : ∀ {M : GL (Fin 2) ℤ}, M.val 0 1 ≠ 0 → M ≠ 1 := fun hne h ↦
    hne (congrArg (fun X : GL (Fin 2) ℤ ↦ X.val 0 1) h)
  refine ⟨⟨ne_of_00 (by simp [matRot_def]), ne_neg_of_00 (by simp [matRot_def]),
      hRotEll, gl2Z_isStronglyRealElem_of_isElliptic hRotEll⟩,
    ⟨ne_of_01 (by simp), ne_neg_of_00 (by simp),
      shearMat_isParabolic, gl2Z_isStronglyRealElem_of_isParabolic shearMat_isParabolic⟩,
    ⟨ne_of_00 (by simp), ne_neg_of_00 (by simp), hH1det1,
      (isHyperbolic_iff_four_det_lt_trace_sq H1).mpr (by rw [Matrix.trace_fin_two]; simp [H1]),
      hH1strong⟩,
    ⟨ne_of_01 (by simp), ne_neg_of_00 (by simp), by simp,
      (isHyperbolic_iff_four_det_lt_trace_sq H2).mpr (by rw [Matrix.trace_fin_two]; simp [H2]),
      hH2notReal, fun hs ↦ hH2notReal hs.isRealElem⟩⟩

end Papers.arxiv_2601_15827
