module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasily Stodolsky, "A Nonmonotone
   Real-Rootedness Set for Symmetric Imaginary Shifts", arXiv:2608.19240,
   https://arxiv.org/abs/2608.19240. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Definitions, Symmetry, and Strip Localization for `arXiv:2608.19240`

This module defines the degree-eight real even polynomial `F` from Eq. (1), the symmetric
imaginary-shift operator `A_ω(z) = (F(z + iω) + F(z - iω)) / 2` and real-rootedness parameter set
`ΩF` from Eq. (2), and the even-polynomial quartic reduction `A_ω(z) = P_ω(z^2)` over `ℚ` and `ℝ`.
It proves the reality, evenness, degree, monicity, explicit zero list, and horizontal strip bound
`|Im z| ≤ 11 / 25` for `F` (Section 2 of Stodolsky, `arXiv:2608.19240`).

## Main declarations

- `Papers.arxiv_2608_19240.FRat`, `FReal`, `F`: the degree-8 polynomial of Eq. (1) over `ℚ`,
  `ℝ`, and `ℂ`.
- `Papers.arxiv_2608_19240.shiftAvg`, `A`: the symmetric imaginary-shift average of Eq. (2).
- `Papers.arxiv_2608_19240.realRootedShiftSet`, `ΩF`: the real-rootedness parameter set of
  Eq. (2).
- `Papers.arxiv_2608_19240.PRat`, `PReal`, `AReal`: the quartic reduction `A_ω(z) = P_ω(z^2)`.
- `Papers.arxiv_2608_19240.F_coeff_im_eq_zero`, `F_even`, `eval_F_eq_zero_iff`,
  `F_zeros_in_strip`: Section 2 symmetry, explicit zeros, and strip assertions.
-/

public section

namespace Papers.arxiv_2608_19240

open Polynomial Complex

private lemma degree_C_mul_X_pow_lt {R : Type*} [Semiring R] [Nontrivial R]
    (c : R) {k n : ℕ} (h : k < n) : (C c * X ^ k).degree < (n : WithBot ℕ) := by
  calc
    (C c * X ^ k).degree ≤ (C c).degree + (X ^ k).degree := degree_mul_le _ _
    _ ≤ (0 : WithBot ℕ) + (k : WithBot ℕ) := add_le_add degree_C_le (by rw [degree_X_pow])
    _ = (k : WithBot ℕ) := zero_add _
    _ < (n : WithBot ℕ) := by exact_mod_cast h

private lemma degree_C_mul_X_lt {R : Type*} [Semiring R] [Nontrivial R]
    (c : R) {n : ℕ} (h : 1 < n) : (C c * X).degree < (n : WithBot ℕ) := by
  simpa using degree_C_mul_X_pow_lt c h

/-! ### The degree-eight polynomial `F` -/

/-- The degree-eight rational polynomial `F` of Eq. (1) in `arXiv:2608.19240`. -/
noncomputable def FRat : ℚ[X] :=
  ((X - C (1 / 50 : ℚ)) ^ 2 + C ((7 / 25 : ℚ) ^ 2)) *
  ((X + C (1 / 50 : ℚ)) ^ 2 + C ((7 / 25 : ℚ) ^ 2)) *
  ((X - C (3 / 5 : ℚ)) ^ 2 + C ((11 / 25 : ℚ) ^ 2)) *
  ((X + C (3 / 5 : ℚ)) ^ 2 + C ((11 / 25 : ℚ) ^ 2))

/-- Definitional unfolding of `FRat`. -/
theorem FRat_def :
    FRat =
      ((X - C (1 / 50 : ℚ)) ^ 2 + C ((7 / 25 : ℚ) ^ 2)) *
      ((X + C (1 / 50 : ℚ)) ^ 2 + C ((7 / 25 : ℚ) ^ 2)) *
      ((X - C (3 / 5 : ℚ)) ^ 2 + C ((11 / 25 : ℚ) ^ 2)) *
      ((X + C (3 / 5 : ℚ)) ^ 2 + C ((11 / 25 : ℚ) ^ 2)) := by rfl

/-- The degree-eight real polynomial `F` of Eq. (1) in `arXiv:2608.19240`. -/
noncomputable def FReal : ℝ[X] :=
  ((X - C (1 / 50 : ℝ)) ^ 2 + C ((7 / 25 : ℝ) ^ 2)) *
  ((X + C (1 / 50 : ℝ)) ^ 2 + C ((7 / 25 : ℝ) ^ 2)) *
  ((X - C (3 / 5 : ℝ)) ^ 2 + C ((11 / 25 : ℝ) ^ 2)) *
  ((X + C (3 / 5 : ℝ)) ^ 2 + C ((11 / 25 : ℝ) ^ 2))

/-- Definitional unfolding of `FReal`. -/
theorem FReal_def :
    FReal =
      ((X - C (1 / 50 : ℝ)) ^ 2 + C ((7 / 25 : ℝ) ^ 2)) *
      ((X + C (1 / 50 : ℝ)) ^ 2 + C ((7 / 25 : ℝ) ^ 2)) *
      ((X - C (3 / 5 : ℝ)) ^ 2 + C ((11 / 25 : ℝ) ^ 2)) *
      ((X + C (3 / 5 : ℝ)) ^ 2 + C ((11 / 25 : ℝ) ^ 2)) := by rfl

/-- The degree-eight polynomial `F` of Eq. (1) in `arXiv:2608.19240`, viewed in `ℂ[X]`. -/
noncomputable def F : ℂ[X] :=
  ((X - C (1 / 50 : ℂ)) ^ 2 + C ((7 / 25 : ℂ) ^ 2)) *
  ((X + C (1 / 50 : ℂ)) ^ 2 + C ((7 / 25 : ℂ) ^ 2)) *
  ((X - C (3 / 5 : ℂ)) ^ 2 + C ((11 / 25 : ℂ) ^ 2)) *
  ((X + C (3 / 5 : ℂ)) ^ 2 + C ((11 / 25 : ℂ) ^ 2))

/-- Definitional unfolding of `F`. -/
theorem F_def :
    F =
      ((X - C (1 / 50 : ℂ)) ^ 2 + C ((7 / 25 : ℂ) ^ 2)) *
      ((X + C (1 / 50 : ℂ)) ^ 2 + C ((7 / 25 : ℂ) ^ 2)) *
      ((X - C (3 / 5 : ℂ)) ^ 2 + C ((11 / 25 : ℂ) ^ 2)) *
      ((X + C (3 / 5 : ℂ)) ^ 2 + C ((11 / 25 : ℂ) ^ 2)) := by rfl

/-- `FReal` is obtained from `FRat` by mapping coefficients along `ℚ →+* ℝ`. -/
theorem FReal_eq_map_FRat : FReal = FRat.map (algebraMap ℚ ℝ) := by
  rw [FReal_def, FRat_def]
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  norm_num

/-- `F` is obtained from `FReal` by mapping coefficients along `ℝ →+* ℂ`. -/
theorem F_eq_map_FReal : F = FReal.map Complex.ofRealHom := by
  rw [F_def, FReal_def]
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe]
  norm_num

/-- Pointwise evaluation formula for `F`. -/
@[simp]
theorem eval_F (z : ℂ) :
    F.eval z =
      ((z - 1 / 50) ^ 2 + (7 / 25) ^ 2) *
      ((z + 1 / 50) ^ 2 + (7 / 25) ^ 2) *
      ((z - 3 / 5) ^ 2 + (11 / 25) ^ 2) *
      ((z + 3 / 5) ^ 2 + (11 / 25) ^ 2) := by
  rw [F_def]
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C]

/-- Explicit even-power expansion of `FRat`. -/
theorem FRat_eq_expanded :
    FRat =
      X ^ 8 + (C (-221 / 1250 : ℚ) * X ^ 6 + C (325957 / 1250000 : ℚ) * X ^ 4 +
        C (11167793 / 244140625 : ℚ) * X ^ 2 + C (1161514561 / 610351562500 : ℚ)) := by
  rw [FRat_def]
  apply Polynomial.funext
  intro x
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C]
  ring

private lemma FRat_tail_degree_lt :
    (C (-221 / 1250 : ℚ) * X ^ 6 + C (325957 / 1250000 : ℚ) * X ^ 4 +
      C (11167793 / 244140625 : ℚ) * X ^ 2 +
      C (1161514561 / 610351562500 : ℚ)).degree < (X ^ 8 : ℚ[X]).degree := by
  rw [degree_X_pow]
  refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · exact degree_C_mul_X_pow_lt _ (by omega)
      · exact degree_C_mul_X_pow_lt _ (by omega)
    · exact degree_C_mul_X_pow_lt _ (by omega)
  · exact lt_of_le_of_lt degree_C_le (by decide)

/-- `FRat` is monic. -/
theorem FRat_monic : FRat.Monic := by
  rw [FRat_eq_expanded]
  exact (monic_X_pow 8).add_of_left FRat_tail_degree_lt

/-- `FRat` has degree `8`. -/
theorem FRat_natDegree : FRat.natDegree = 8 := by
  rw [FRat_eq_expanded, natDegree_add_eq_left_of_degree_lt FRat_tail_degree_lt, natDegree_X_pow]

/-- `F` is monic. -/
theorem F_monic : F.Monic := by
  rw [F_eq_map_FReal, FReal_eq_map_FRat]
  exact (FRat_monic.map _).map _

/-- `F` has degree `8`. -/
theorem F_natDegree : F.natDegree = 8 := by
  rw [F_eq_map_FReal, FReal_eq_map_FRat, natDegree_map_eq_of_injective Complex.ofRealHom.injective,
    natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective, FRat_natDegree]

/-- Every coefficient of `F` is real (`(F.coeff k).im = 0`). -/
theorem F_coeff_im_eq_zero (k : ℕ) : (F.coeff k).im = 0 := by
  rw [F_eq_map_FReal, coeff_map, Complex.ofRealHom_eq_coe, Complex.ofReal_im]

/-- Complex conjugation fixes `F`. -/
theorem F_map_conj : F.map (starRingEnd ℂ) = F := by
  ext k
  rw [coeff_map, Complex.conj_eq_iff_im]
  exact F_coeff_im_eq_zero k

/-- `F` is an even polynomial: `F(-X) = F(X)`. -/
theorem F_even : F.comp (-X) = F := by
  apply Polynomial.funext
  intro z
  simp only [eval_comp, eval_neg, eval_X, eval_F]
  ring

/-- Pointwise evenness of `F`: `F(-z) = F(z)` for all `z : ℂ`. -/
theorem eval_F_neg (z : ℂ) : F.eval (-z) = F.eval z := by
  simp only [eval_F]
  ring

/-- A quadratic factor `(z - β)^2 + γ^2` vanishes iff `z = β ± iγ`. -/
private lemma quad_factor_eq_zero_iff (z : ℂ) (β γ : ℂ) :
    (z - β) ^ 2 + γ ^ 2 = 0 ↔ z = β + γ * I ∨ z = β - γ * I := by
  have hfac : (z - β) ^ 2 + γ ^ 2 = (z - (β + γ * I)) * (z - (β - γ * I)) := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Exact characterization of the eight complex zeros of `F` (Section 2 proof). -/
theorem eval_F_eq_zero_iff (z : ℂ) :
    F.eval z = 0 ↔
      z = 1 / 50 + 7 / 25 * I ∨ z = 1 / 50 - 7 / 25 * I ∨
      z = -1 / 50 + 7 / 25 * I ∨ z = -1 / 50 - 7 / 25 * I ∨
      z = 3 / 5 + 11 / 25 * I ∨ z = 3 / 5 - 11 / 25 * I ∨
      z = -3 / 5 + 11 / 25 * I ∨ z = -3 / 5 - 11 / 25 * I := by
  rw [eval_F]
  simp only [mul_eq_zero]
  have h1 := quad_factor_eq_zero_iff z (1 / 50) (7 / 25)
  have h2 : (z + 1 / 50) ^ 2 + (7 / 25) ^ 2 = 0 ↔
      z = -1 / 50 + 7 / 25 * I ∨ z = -1 / 50 - 7 / 25 * I := by
    simpa [sub_neg_eq_add, neg_div] using quad_factor_eq_zero_iff z (-1 / 50) (7 / 25)
  have h3 := quad_factor_eq_zero_iff z (3 / 5) (11 / 25)
  have h4 : (z + 3 / 5) ^ 2 + (11 / 25) ^ 2 = 0 ↔
      z = -3 / 5 + 11 / 25 * I ∨ z = -3 / 5 - 11 / 25 * I := by
    simpa [sub_neg_eq_add, neg_div] using quad_factor_eq_zero_iff z (-3 / 5) (11 / 25)
  rw [h1, h2, h3, h4]
  simp only [or_assoc]

/-- Every complex zero of `F` lies in the horizontal strip `|Im z| ≤ 11 / 25` (Section 2). -/
theorem F_zeros_in_strip {z : ℂ} (hz : F.eval z = 0) : |z.im| ≤ 11 / 25 := by
  rw [eval_F_eq_zero_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Complex.add_im, Complex.sub_im, Complex.mul_im] <;> norm_num

/-! ### Symmetric imaginary-shift operator `A_ω` and parameter set `ΩF` -/

/-- The symmetric imaginary-shift average `p ↦ (p(z + iω) + p(z - iω)) / 2` (Eq. (2)). -/
noncomputable def shiftAvg (p : ℂ[X]) (ω : ℝ) : ℂ[X] :=
  C ((2 : ℂ)⁻¹) * (p.comp (X + C (I * (ω : ℂ))) + p.comp (X - C (I * (ω : ℂ))))

/-- Definitional unfolding of `shiftAvg`. -/
theorem shiftAvg_def (p : ℂ[X]) (ω : ℝ) :
    shiftAvg p ω =
      C ((2 : ℂ)⁻¹) * (p.comp (X + C (I * (ω : ℂ))) + p.comp (X - C (I * (ω : ℂ)))) := by rfl

/-- Pointwise evaluation of `shiftAvg`. -/
@[simp]
theorem eval_shiftAvg (p : ℂ[X]) (ω : ℝ) (z : ℂ) :
    (shiftAvg p ω).eval z = (p.eval (z + I * ω) + p.eval (z - I * ω)) / 2 := by
  rw [shiftAvg_def]
  simp only [eval_mul, eval_add, eval_comp, eval_sub, eval_X, eval_C]
  ring

/-- The family `A_ω(z) = (F(z + iω) + F(z - iω)) / 2` from Eq. (2). -/
noncomputable def A (ω : ℝ) : ℂ[X] := shiftAvg F ω

/-- Definitional unfolding of `A`. -/
theorem A_def (ω : ℝ) : A ω = shiftAvg F ω := by rfl

/-- Pointwise evaluation of `A ω`. -/
@[simp]
theorem eval_A (ω : ℝ) (z : ℂ) :
    (A ω).eval z = (F.eval (z + I * ω) + F.eval (z - I * ω)) / 2 :=
  eval_shiftAvg F ω z

/-- The real-rootedness shift set `{ω ≥ 0 | A_ω has only real zeros}` for any `p : ℂ[X]`. -/
noncomputable def realRootedShiftSet (p : ℂ[X]) : Set ℝ :=
  {ω : ℝ | 0 ≤ ω ∧ ∀ z : ℂ, (shiftAvg p ω).eval z = 0 → z.im = 0}

/-- Membership characterization of `realRootedShiftSet`. -/
@[simp]
theorem mem_realRootedShiftSet {p : ℂ[X]} {ω : ℝ} :
    ω ∈ realRootedShiftSet p ↔ 0 ≤ ω ∧ ∀ z : ℂ, (shiftAvg p ω).eval z = 0 → z.im = 0 := by
  rfl

/-- The parameter set `ΩF = {ω ≥ 0 | A_ω has only real zeros}` from Eq. (2). -/
noncomputable def ΩF : Set ℝ := realRootedShiftSet F

/-- Definitional unfolding of `ΩF`. -/
theorem ΩF_def : ΩF = realRootedShiftSet F := by rfl

/-- Membership characterization of `ΩF`. -/
@[simp]
theorem mem_ΩF {ω : ℝ} : ω ∈ ΩF ↔ 0 ≤ ω ∧ ∀ z : ℂ, (A ω).eval z = 0 → z.im = 0 := by
  rfl

/-! ### Even quartic reduction `A_ω(z) = P_ω(z^2)` -/

/-- The reduced rational quartic `PRat ω` satisfying `A_ω(z) = PRat ω (z^2)` for rational `ω`. -/
noncomputable def PRat (ω : ℚ) : ℚ[X] :=
  X ^ 4 +
  (C (-28 * ω ^ 2 - 221 / 1250 : ℚ) * X ^ 3 +
   C (70 * ω ^ 4 + 3315 / 1250 * ω ^ 2 + 325957 / 1250000 : ℚ) * X ^ 2 +
   C (-28 * ω ^ 6 - 3315 / 1250 * ω ^ 4 - 977871 / 625000 * ω ^ 2 +
       11167793 / 244140625 : ℚ) * X +
   C (ω ^ 8 + 221 / 1250 * ω ^ 6 + 325957 / 1250000 * ω ^ 4 -
       11167793 / 244140625 * ω ^ 2 + 1161514561 / 610351562500 : ℚ))

/-- Definitional unfolding of `PRat`. -/
theorem PRat_def (ω : ℚ) :
    PRat ω =
      X ^ 4 +
      (C (-28 * ω ^ 2 - 221 / 1250 : ℚ) * X ^ 3 +
       C (70 * ω ^ 4 + 3315 / 1250 * ω ^ 2 + 325957 / 1250000 : ℚ) * X ^ 2 +
       C (-28 * ω ^ 6 - 3315 / 1250 * ω ^ 4 - 977871 / 625000 * ω ^ 2 +
           11167793 / 244140625 : ℚ) * X +
       C (ω ^ 8 + 221 / 1250 * ω ^ 6 + 325957 / 1250000 * ω ^ 4 -
           11167793 / 244140625 * ω ^ 2 + 1161514561 / 610351562500 : ℚ)) := by rfl

/-- The reduced real quartic `P_ω` satisfying `A_ω(z) = P_ω(z^2)` for all `ω : ℝ`. -/
noncomputable def PReal (ω : ℝ) : ℝ[X] :=
  X ^ 4 +
  (C (-28 * ω ^ 2 - 221 / 1250 : ℝ) * X ^ 3 +
   C (70 * ω ^ 4 + 3315 / 1250 * ω ^ 2 + 325957 / 1250000 : ℝ) * X ^ 2 +
   C (-28 * ω ^ 6 - 3315 / 1250 * ω ^ 4 - 977871 / 625000 * ω ^ 2 +
       11167793 / 244140625 : ℝ) * X +
   C (ω ^ 8 + 221 / 1250 * ω ^ 6 + 325957 / 1250000 * ω ^ 4 -
       11167793 / 244140625 * ω ^ 2 + 1161514561 / 610351562500 : ℝ))

/-- Definitional unfolding of `PReal`. -/
theorem PReal_def (ω : ℝ) :
    PReal ω =
      X ^ 4 +
      (C (-28 * ω ^ 2 - 221 / 1250 : ℝ) * X ^ 3 +
       C (70 * ω ^ 4 + 3315 / 1250 * ω ^ 2 + 325957 / 1250000 : ℝ) * X ^ 2 +
       C (-28 * ω ^ 6 - 3315 / 1250 * ω ^ 4 - 977871 / 625000 * ω ^ 2 +
           11167793 / 244140625 : ℝ) * X +
       C (ω ^ 8 + 221 / 1250 * ω ^ 6 + 325957 / 1250000 * ω ^ 4 -
           11167793 / 244140625 * ω ^ 2 + 1161514561 / 610351562500 : ℝ)) := by rfl

/-- `PReal` agrees with `PRat` on rational parameters `ω : ℚ`. -/
theorem PReal_eq_map_PRat (ω : ℚ) : PReal (ω : ℝ) = (PRat ω).map (algebraMap ℚ ℝ) := by
  rw [PReal_def, PRat_def]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]
  push_cast
  norm_num

/-- The real degree-eight polynomial `AReal ω = (PReal ω)(X^2)`. -/
noncomputable def AReal (ω : ℝ) : ℝ[X] := (PReal ω).comp (X ^ 2)

/-- Definitional unfolding of `AReal`. -/
theorem AReal_def (ω : ℝ) : AReal ω = (PReal ω).comp (X ^ 2) := by rfl

/-- Pointwise evaluation of `AReal ω`. -/
@[simp]
theorem eval_AReal (ω x : ℝ) : (AReal ω).eval x = (PReal ω).eval (x ^ 2) := by
  rw [AReal_def, eval_comp, eval_pow, eval_X]

/-- For every `ω : ℝ`, `A ω` is the complexification of `AReal ω = P_ω(X^2)`. -/
theorem A_eq_map_AReal (ω : ℝ) : A ω = (AReal ω).map Complex.ofRealHom := by
  apply Polynomial.funext
  intro z
  rw [eval_A, eval_F, eval_F, AReal_def, PReal_def]
  simp only [eval_map, eval₂_comp, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
    Complex.ofRealHom_eq_coe]
  push_cast
  ring_nf
  have hI6 : (Complex.I : ℂ) ^ 6 = -1 := by
    calc (Complex.I : ℂ) ^ 6 = Complex.I ^ 4 * Complex.I ^ 2 := by ring
      _ = 1 * (-1) := by rw [Complex.I_pow_four, Complex.I_sq]
      _ = -1 := one_mul _
  have hI8 : (Complex.I : ℂ) ^ 8 = 1 := by
    calc (Complex.I : ℂ) ^ 8 = (Complex.I ^ 4) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [Complex.I_pow_four]
      _ = 1 := one_pow 2
  rw [Complex.I_sq, Complex.I_pow_four, hI6, hI8]
  ring

private lemma PReal_tail_degree_lt (ω : ℝ) :
    (C (-28 * ω ^ 2 - 221 / 1250 : ℝ) * X ^ 3 +
     C (70 * ω ^ 4 + 3315 / 1250 * ω ^ 2 + 325957 / 1250000 : ℝ) * X ^ 2 +
     C (-28 * ω ^ 6 - 3315 / 1250 * ω ^ 4 - 977871 / 625000 * ω ^ 2 +
         11167793 / 244140625 : ℝ) * X +
     C (ω ^ 8 + 221 / 1250 * ω ^ 6 + 325957 / 1250000 * ω ^ 4 -
         11167793 / 244140625 * ω ^ 2 + 1161514561 / 610351562500 : ℝ)).degree <
    (X ^ 4 : ℝ[X]).degree := by
  rw [degree_X_pow]
  refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · exact degree_C_mul_X_pow_lt _ (by omega)
      · exact degree_C_mul_X_pow_lt _ (by omega)
    · exact degree_C_mul_X_lt _ (by omega)
  · exact lt_of_le_of_lt degree_C_le (by decide)

/-- `PReal ω` is monic for every `ω : ℝ`. -/
theorem PReal_monic (ω : ℝ) : (PReal ω).Monic := by
  rw [PReal_def]
  exact (monic_X_pow 4).add_of_left (PReal_tail_degree_lt ω)

/-- `PReal ω` has degree `4` for every `ω : ℝ`. -/
theorem PReal_natDegree (ω : ℝ) : (PReal ω).natDegree = 4 := by
  rw [PReal_def, natDegree_add_eq_left_of_degree_lt (PReal_tail_degree_lt ω), natDegree_X_pow]

/-- `PReal ω` is nonzero for every `ω : ℝ`. -/
theorem PReal_ne_zero (ω : ℝ) : PReal ω ≠ 0 := (PReal_monic ω).ne_zero

/-- `AReal ω` is monic for every `ω : ℝ`. -/
theorem AReal_monic (ω : ℝ) : (AReal ω).Monic := by
  rw [AReal_def]
  exact (PReal_monic ω).comp (monic_X_pow 2) (by rw [natDegree_X_pow]; norm_num)

/-- `AReal ω` has degree `8` for every `ω : ℝ`. -/
theorem AReal_natDegree (ω : ℝ) : (AReal ω).natDegree = 8 := by
  rw [AReal_def, natDegree_comp, PReal_natDegree, natDegree_X_pow]

/-- `AReal ω` is nonzero for every `ω : ℝ`. -/
theorem AReal_ne_zero (ω : ℝ) : AReal ω ≠ 0 := (AReal_monic ω).ne_zero

/-- `A ω` is monic for every `ω : ℝ`. -/
theorem A_monic (ω : ℝ) : (A ω).Monic := by
  rw [A_eq_map_AReal]
  exact (AReal_monic ω).map _

/-- `A ω` has degree `8` for every `ω : ℝ`. -/
theorem A_natDegree (ω : ℝ) : (A ω).natDegree = 8 := by
  rw [A_eq_map_AReal, natDegree_map_eq_of_injective Complex.ofRealHom.injective, AReal_natDegree]

/-- `A ω` is nonzero for every `ω : ℝ`. -/
theorem A_ne_zero (ω : ℝ) : A ω ≠ 0 := (A_monic ω).ne_zero

/-- `A ω` is an even polynomial for every `ω : ℝ`. -/
theorem A_even (ω : ℝ) : (A ω).comp (-X) = A ω := by
  apply Polynomial.funext
  intro z
  rw [eval_comp, eval_neg, eval_X, eval_A, eval_A]
  have h1 : -z + I * ω = -(z - I * ω) := by ring
  have h2 : -z - I * ω = -(z + I * ω) := by ring
  rw [h1, h2, eval_F_neg, eval_F_neg, add_comm]

/-- Every coefficient of `A ω` is real for every `ω : ℝ`. -/
theorem A_coeff_im_eq_zero (ω : ℝ) (k : ℕ) : ((A ω).coeff k).im = 0 := by
  rw [A_eq_map_AReal, coeff_map, Complex.ofRealHom_eq_coe, Complex.ofReal_im]

/-- Complex conjugation commutes with evaluation of `A ω`. -/
theorem eval_A_conj (ω : ℝ) (z : ℂ) : (A ω).eval (star z) = star ((A ω).eval z) := by
  rw [A_eq_map_AReal, eval_map, eval_map]
  have h : Complex.ofRealHom = algebraMap ℝ ℂ := rfl
  rw [h]
  simpa [Polynomial.aeval_def] using Polynomial.aeval_conj (AReal ω) z

end Papers.arxiv_2608_19240
