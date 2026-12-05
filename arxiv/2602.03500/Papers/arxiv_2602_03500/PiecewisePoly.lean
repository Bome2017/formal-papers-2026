module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Risto Korhonen, Chengliang Tan, "n-th Tropical Nevanlinna Theory", arXiv:2602.03500,
https://arxiv.org/abs/2602.03500. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tropical Operations, Taylor Matrices, and Piecewise Polynomial Functions

Foundational operations, Taylor shift matrices, and piecewise polynomial / $n$-th tropical
meromorphic function classes for Section 2 of *n-th Tropical Nevanlinna Theory*
(`arXiv:2602.03500`). Re-exported by `Papers.arxiv_2602_03500.Defs`.

## Main declarations

* `Papers.arxiv_2602_03500.tropAdd`, `Papers.arxiv_2602_03500.tropMul`,
  `Papers.arxiv_2602_03500.tropDiv`, `Papers.arxiv_2602_03500.tropOne`,
  `Papers.arxiv_2602_03500.tropInv`, `Papers.arxiv_2602_03500.tropShift`:
  max-plus operations and shift operator on `ℝ → ℝ`.
* `Papers.arxiv_2602_03500.sgnRight`, `Papers.arxiv_2602_03500.sgnLeft`:
  right- and left-continuous sign functions with `sgnRight 0 = 1` and `sgnLeft 0 = -1`.
* `Papers.arxiv_2602_03500.taylorShiftMatrix`,
  `Papers.arxiv_2602_03500.signedTaylorMatrixRight`,
  `Papers.arxiv_2602_03500.signedTaylorMatrixLeft`,
  `Papers.arxiv_2602_03500.eval_iterate_derivative_div_factorial_eq_mulVec`: Taylor shift matrix
  `\mathcal{C}_n(x_0)` and signed matrices `\mathcal{D}_n(x_0^\pm)` (Eq. `2a1`).
* `Papers.arxiv_2602_03500.IsPiecewisePolyOn`, `Papers.arxiv_2602_03500.IsTropicalMeromorphic`:
  piecewise polynomial functions on bounded intervals and global $n$-th tropical meromorphic
  functions with closure under algebraic, `max`, shift, and reflection operations.

## Source correspondence

* Section 2 of `tropical_tan.tex` (`arXiv:2602.03500`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Polynomial

namespace Papers.arxiv_2602_03500

/-! ### 1. Tropical Operations and Directional Sign Functions -/

/-- Tropical addition on real functions: `(f ⊕ g)(x) = max (f x) (g x)`. -/
def tropAdd (f g : ℝ → ℝ) : ℝ → ℝ := fun x ↦ max (f x) (g x)
theorem tropAdd_def (f g : ℝ → ℝ) : tropAdd f g = fun x ↦ max (f x) (g x) := rfl
@[simp, grind =] theorem tropAdd_apply (f g : ℝ → ℝ) (x : ℝ) : tropAdd f g x = max (f x) (g x) :=
  rfl

/-- Tropical multiplication on real functions: `(f ⊗ g)(x) = f x + g x`. -/
def tropMul (f g : ℝ → ℝ) : ℝ → ℝ := f + g
theorem tropMul_def (f g : ℝ → ℝ) : tropMul f g = f + g := rfl
@[simp, grind =] theorem tropMul_apply (f g : ℝ → ℝ) (x : ℝ) : tropMul f g x = f x + g x := rfl

/-- Tropical division on real functions: `(f ⊘ g)(x) = f x - g x`. -/
def tropDiv (f g : ℝ → ℝ) : ℝ → ℝ := f - g
theorem tropDiv_def (f g : ℝ → ℝ) : tropDiv f g = f - g := rfl
@[simp, grind =] theorem tropDiv_apply (f g : ℝ → ℝ) (x : ℝ) : tropDiv f g x = f x - g x := rfl

/-- Tropical multiplicative identity `1₀` on real functions: identically `0`. -/
def tropOne : ℝ → ℝ := 0
theorem tropOne_def : tropOne = (0 : ℝ → ℝ) := rfl
@[simp, grind =] theorem tropOne_apply (x : ℝ) : tropOne x = 0 := rfl

/-- Tropical multiplicative inverse `1₀ ⊘ f` on real functions: `-f`. -/
def tropInv (f : ℝ → ℝ) : ℝ → ℝ := -f
theorem tropInv_def (f : ℝ → ℝ) : tropInv f = -f := rfl
@[simp, grind =] theorem tropInv_apply (f : ℝ → ℝ) (x : ℝ) : tropInv f x = -f x := rfl

/-- Tropical shift operator `\overline{f}^{[c]}(x) = f (x + c)`. -/
def tropShift (f : ℝ → ℝ) (c : ℝ) : ℝ → ℝ := fun x ↦ f (x + c)
theorem tropShift_def (f : ℝ → ℝ) (c : ℝ) : tropShift f c = fun x ↦ f (x + c) := rfl
@[simp, grind =] theorem tropShift_apply (f : ℝ → ℝ) (c x : ℝ) : tropShift f c x = f (x + c) := rfl
@[simp] theorem tropShift_zero (f : ℝ → ℝ) : tropShift f 0 = f := by ext x; simp [tropShift_apply]
theorem tropShift_add (f : ℝ → ℝ) (c₁ c₂ : ℝ) :
    tropShift (tropShift f c₁) c₂ = tropShift f (c₁ + c₂) := by
  ext x; simp [tropShift_apply, add_assoc, add_comm c₁ c₂]

/-- Right-sided sign function `sgn(x⁺)`, taking value `1` on `[0, ∞)` and `-1` on `(-∞, 0)`. -/
def sgnRight (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1
theorem sgnRight_def (x : ℝ) : sgnRight x = if 0 ≤ x then 1 else -1 := rfl
theorem sgnRight_nonneg {x : ℝ} (hx : 0 ≤ x) : sgnRight x = 1 := by simp [sgnRight_def, hx]
theorem sgnRight_pos {x : ℝ} (hx : 0 < x) : sgnRight x = 1 := sgnRight_nonneg hx.le
theorem sgnRight_neg {x : ℝ} (hx : x < 0) : sgnRight x = -1 := by
  simp [sgnRight_def, not_le.mpr hx]
@[simp, grind =] theorem sgnRight_zero : sgnRight 0 = 1 := sgnRight_nonneg le_rfl
@[simp, grind =] theorem sgnRight_sq (x : ℝ) : sgnRight x ^ 2 = 1 := by
  rw [sgnRight_def]; split_ifs <;> norm_num
theorem sgnRight_ne_zero (x : ℝ) : sgnRight x ≠ 0 := by rw [sgnRight_def]; split_ifs <;> norm_num

/-- Left-sided sign function `sgn(x⁻)`, taking value `-1` on `(-∞, 0]` and `1` on `(0, ∞)`. -/
def sgnLeft (x : ℝ) : ℝ := if x ≤ 0 then -1 else 1
theorem sgnLeft_def (x : ℝ) : sgnLeft x = if x ≤ 0 then -1 else 1 := rfl
theorem sgnLeft_nonpos {x : ℝ} (hx : x ≤ 0) : sgnLeft x = -1 := by simp [sgnLeft_def, hx]
theorem sgnLeft_pos {x : ℝ} (hx : 0 < x) : sgnLeft x = 1 := by simp [sgnLeft_def, not_le.mpr hx]
theorem sgnLeft_neg {x : ℝ} (hx : x < 0) : sgnLeft x = -1 := sgnLeft_nonpos hx.le
@[simp, grind =] theorem sgnLeft_zero : sgnLeft 0 = -1 := sgnLeft_nonpos le_rfl
@[simp, grind =] theorem sgnLeft_sq (x : ℝ) : sgnLeft x ^ 2 = 1 := by
  rw [sgnLeft_def]; split_ifs <;> norm_num
theorem sgnLeft_ne_zero (x : ℝ) : sgnLeft x ≠ 0 := by rw [sgnLeft_def]; split_ifs <;> norm_num

theorem sgnRight_neg_arg (x : ℝ) : sgnRight (-x) = -sgnLeft x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [sgnRight_pos (neg_pos.mpr hx), sgnLeft_neg hx]; norm_num
  · simp
  · rw [sgnRight_neg (neg_neg_of_pos hx), sgnLeft_pos hx]
theorem sgnLeft_neg_arg (x : ℝ) : sgnLeft (-x) = -sgnRight x := by
  have h := sgnRight_neg_arg (-x); rw [neg_neg] at h; linarith
theorem sgnRight_eq_sgnLeft_of_ne_zero {x : ℝ} (hx : x ≠ 0) : sgnRight x = sgnLeft x := by
  rcases hx.lt_or_gt with h | h
  · rw [sgnRight_neg h, sgnLeft_neg h]
  · rw [sgnRight_pos h, sgnLeft_pos h]
theorem sgnRight_pow_even {k : ℕ} (hk : Even k) (x : ℝ) : sgnRight x ^ k = 1 := by
  rcases hk with ⟨m, rfl⟩; rw [← two_mul, pow_mul, sgnRight_sq, one_pow]
theorem sgnLeft_pow_even {k : ℕ} (hk : Even k) (x : ℝ) : sgnLeft x ^ k = 1 := by
  rcases hk with ⟨m, rfl⟩; rw [← two_mul, pow_mul, sgnLeft_sq, one_pow]

/-! ### 2. Taylor Shift and Signed Matrices (Eq. 2a1) -/

/-- Upper-triangular Taylor shift matrix `\mathcal{C}_n(x_0)` with `(i, j)`-entry
`C(j + 1, i + 1) * x_0 ^ (j - i)` for `i ≤ j` and `0` otherwise. -/
def taylorShiftMatrix (n : ℕ) (x₀ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.1 ≤ j.1 then ((j.1 + 1).choose (i.1 + 1) : ℝ) * x₀ ^ (j.1 - i.1) else 0
theorem taylorShiftMatrix_def (n : ℕ) (x₀ : ℝ) :
    taylorShiftMatrix n x₀ = Matrix.of fun i j ↦
      if i.1 ≤ j.1 then ((j.1 + 1).choose (i.1 + 1) : ℝ) * x₀ ^ (j.1 - i.1) else 0 := rfl
@[simp, grind =] theorem taylorShiftMatrix_apply (n : ℕ) (x₀ : ℝ) (i j : Fin n) :
    taylorShiftMatrix n x₀ i j =
      if i.1 ≤ j.1 then ((j.1 + 1).choose (i.1 + 1) : ℝ) * x₀ ^ (j.1 - i.1) else 0 := rfl
theorem taylorShiftMatrix_isUpperTriangular (n : ℕ) (x₀ : ℝ) :
    (taylorShiftMatrix n x₀).IsUpperTriangular := fun _ _ hij ↦ by
  rw [taylorShiftMatrix_apply]; split_ifs with h
  · exact absurd (Fin.lt_def.mp hij) (not_lt.mpr h)
  · rfl
theorem taylorShiftMatrix_diag (n : ℕ) (x₀ : ℝ) (i : Fin n) :
    taylorShiftMatrix n x₀ i i = 1 := by simp [taylorShiftMatrix_apply]
@[simp] theorem det_taylorShiftMatrix (n : ℕ) (x₀ : ℝ) : (taylorShiftMatrix n x₀).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (taylorShiftMatrix_isUpperTriangular n x₀)]; simp
/-- `\mathcal{C}_n(x_0)` is invertible in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem isUnit_taylorShiftMatrix (n : ℕ) (x₀ : ℝ) : IsUnit (taylorShiftMatrix n x₀) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_taylorShiftMatrix]; exact isUnit_one

/-- Signed right-limit Taylor matrix `\mathcal{D}_n(x_0^+)`. -/
def signedTaylorMatrixRight (n : ℕ) (x₀ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ sgnRight x₀ ^ (i.1 + 2) * taylorShiftMatrix n x₀ i j
theorem signedTaylorMatrixRight_def (n : ℕ) (x₀ : ℝ) :
    signedTaylorMatrixRight n x₀ =
      Matrix.of fun i j ↦ sgnRight x₀ ^ (i.1 + 2) * taylorShiftMatrix n x₀ i j := rfl
@[simp, grind =] theorem signedTaylorMatrixRight_apply (n : ℕ) (x₀ : ℝ) (i j : Fin n) :
    signedTaylorMatrixRight n x₀ i j =
      sgnRight x₀ ^ (i.1 + 2) * taylorShiftMatrix n x₀ i j := rfl
theorem signedTaylorMatrixRight_eq_diagonal_mul (n : ℕ) (x₀ : ℝ) :
    signedTaylorMatrixRight n x₀ =
      Matrix.diagonal (fun i : Fin n ↦ sgnRight x₀ ^ (i.1 + 2)) * taylorShiftMatrix n x₀ := by
  ext i j; simp [signedTaylorMatrixRight_apply, Matrix.diagonal_mul]
/-- `\mathcal{D}_n(x_0^+)` is invertible. -/
theorem isUnit_signedTaylorMatrixRight (n : ℕ) (x₀ : ℝ) :
    IsUnit (signedTaylorMatrixRight n x₀) := by
  rw [signedTaylorMatrixRight_eq_diagonal_mul, Matrix.isUnit_iff_isUnit_det,
    Matrix.det_mul, Matrix.det_diagonal, det_taylorShiftMatrix, mul_one, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (sgnRight_ne_zero x₀)

/-- Signed left-limit Taylor matrix `\mathcal{D}_n(x_0^-)`. -/
def signedTaylorMatrixLeft (n : ℕ) (x₀ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ sgnLeft x₀ ^ (i.1 + 2) * taylorShiftMatrix n x₀ i j
theorem signedTaylorMatrixLeft_def (n : ℕ) (x₀ : ℝ) :
    signedTaylorMatrixLeft n x₀ =
      Matrix.of fun i j ↦ sgnLeft x₀ ^ (i.1 + 2) * taylorShiftMatrix n x₀ i j := rfl
@[simp, grind =] theorem signedTaylorMatrixLeft_apply (n : ℕ) (x₀ : ℝ) (i j : Fin n) :
    signedTaylorMatrixLeft n x₀ i j =
      sgnLeft x₀ ^ (i.1 + 2) * taylorShiftMatrix n x₀ i j := rfl
theorem signedTaylorMatrixLeft_eq_diagonal_mul (n : ℕ) (x₀ : ℝ) :
    signedTaylorMatrixLeft n x₀ =
      Matrix.diagonal (fun i : Fin n ↦ sgnLeft x₀ ^ (i.1 + 2)) * taylorShiftMatrix n x₀ := by
  ext i j; simp [signedTaylorMatrixLeft_apply, Matrix.diagonal_mul]
/-- `\mathcal{D}_n(x_0^-)` is invertible. -/
theorem isUnit_signedTaylorMatrixLeft (n : ℕ) (x₀ : ℝ) :
    IsUnit (signedTaylorMatrixLeft n x₀) := by
  rw [signedTaylorMatrixLeft_eq_diagonal_mul, Matrix.isUnit_iff_isUnit_det,
    Matrix.det_mul, Matrix.det_diagonal, det_taylorShiftMatrix, mul_one, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (sgnLeft_ne_zero x₀)

/-- Taylor coefficient matrix identity (Eq. `2a1`): for `p.natDegree ≤ n`, normalized
derivatives equal `\mathcal{C}_n(x_0)` applied to the nonconstant coefficients of `p`. -/
theorem eval_iterate_derivative_div_factorial_eq_mulVec {n : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ n) (x₀ : ℝ) (i : Fin n) :
    (Polynomial.derivative^[i.1 + 1] p).eval x₀ / ((i.1 + 1).factorial : ℝ) =
      ∑ j : Fin n, taylorShiftMatrix n x₀ i j * p.coeff (j.1 + 1) := by
  have hfact : ((i.1 + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hhasse : ((i.1 + 1).factorial : ℝ) * (Polynomial.hasseDeriv (i.1 + 1) p).eval x₀ =
      (Polynomial.derivative^[i.1 + 1] p).eval x₀ := by
    have hs := congr_arg (fun q : ℝ[X] ↦ q.eval x₀)
      (congr_fun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) (k := i.1 + 1)) p)
    simpa [Polynomial.eval_smul, nsmul_eq_mul] using hs
  rw [← hhasse, mul_div_cancel_left₀ _ hfact, Polynomial.hasseDeriv_apply, Polynomial.eval_sum,
    p.sum_over_range' (fun _ ↦ by simp) (n + 1) (Nat.lt_succ_of_le hp),
    Finset.sum_range_succ', Finset.sum_fin_eq_sum_range, Nat.choose_zero_succ]
  simp only [Nat.cast_zero, zero_mul, Polynomial.monomial_zero_right,
    Polynomial.eval_zero, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [dite_eq_left (Finset.mem_range.mp hj), taylorShiftMatrix_apply, Polynomial.eval_monomial]
  by_cases hij : i.1 ≤ j
  · simp only [hij, ↓reduceIte, show j + 1 - (i.1 + 1) = j - i.1 by omega]; ring
  · simp [hij, Nat.choose_eq_zero_of_lt (show j + 1 < i.1 + 1 by omega)]

/-- Polynomial Taylor expansion at `x₀` truncated at degree `n ≥ p.natDegree`. -/
theorem poly_eval_eq_sum_iterate_derivative {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n)
    (x₀ x : ℝ) :
    p.eval x = ∑ j ∈ Finset.range (n + 1),
      (Polynomial.derivative^[j] p).eval x₀ / (j.factorial : ℝ) * (x - x₀) ^ j := by
  have hdeg : (Polynomial.taylor x₀ p).natDegree < n + 1 := by
    rw [Polynomial.natDegree_taylor]; omega
  calc p.eval x = (Polynomial.taylor x₀ p).eval (x - x₀) := by
        rw [Polynomial.taylor_eval, sub_add_cancel]
    _ = ∑ j ∈ Finset.range (n + 1), (Polynomial.taylor x₀ p).coeff j * (x - x₀) ^ j :=
        (Polynomial.taylor x₀ p).eval_eq_sum_range' hdeg (x - x₀)
    _ = ∑ j ∈ Finset.range (n + 1),
          (Polynomial.derivative^[j] p).eval x₀ / (j.factorial : ℝ) * (x - x₀) ^ j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hfact : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        have hs := congr_arg (fun q : ℝ[X] ↦ q.eval x₀)
          (congr_fun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) (k := j)) p)
        rw [Polynomial.taylor_coeff]; congr 1
        apply eq_div_of_mul_eq hfact
        simpa [Polynomial.eval_smul, nsmul_eq_mul, mul_comm] using hs

/-- Shifted polynomial Taylor expansion `p(x) - p(x₀)` over `1 ≤ j ≤ n`. -/
theorem poly_eval_sub_eq_sum_Icc {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) (x₀ x : ℝ) :
    p.eval x - p.eval x₀ = ∑ j ∈ Finset.Icc 1 n,
      (Polynomial.derivative^[j] p).eval x₀ / (j.factorial : ℝ) * (x - x₀) ^ j := by
  have h := poly_eval_eq_sum_iterate_derivative hp x₀ x
  rw [Finset.sum_range_succ'] at h
  simp only [Function.iterate_zero, id_eq, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero,
    mul_one] at h
  have hIcc : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 1, by omega, by omega⟩, by rintro ⟨a, ha, rfl⟩; omega⟩
  rw [hIcc, Finset.sum_image fun a _ b _ hab ↦ Nat.succ.inj hab]; linarith

/-! ### 3. Piecewise Polynomial and $n$-th Tropical Meromorphic Functions -/

/-- `f : ℝ → ℝ` is `n`-piecewise polynomial on `[a, b]` if it is continuous on `[a, b]` and, when
`a < b`, `[a, b]` admits a finite partition on each subinterval of which `f` agrees with a
polynomial of degree at most `n`. -/
def IsPiecewisePolyOn (n : ℕ) (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ContinuousOn f (Set.Icc a b) ∧
    (a < b → ∃ (k : ℕ) (pts : Fin (k + 1) → ℝ) (polys : Fin k → ℝ[X]),
      pts 0 = a ∧ pts ⟨k, Nat.lt_succ_self k⟩ = b ∧ StrictMono pts ∧
        ∀ i : Fin k, (polys i).natDegree ≤ n ∧
          ∀ x ∈ Set.Icc (pts i.castSucc) (pts i.succ), f x = (polys i).eval x)

theorem isPiecewisePolyOn_def (n : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    IsPiecewisePolyOn n f a b ↔ ContinuousOn f (Set.Icc a b) ∧
      (a < b → ∃ (k : ℕ) (pts : Fin (k + 1) → ℝ) (polys : Fin k → ℝ[X]),
        pts 0 = a ∧ pts ⟨k, Nat.lt_succ_self k⟩ = b ∧ StrictMono pts ∧
          ∀ i : Fin k, (polys i).natDegree ≤ n ∧
            ∀ x ∈ Set.Icc (pts i.castSucc) (pts i.succ), f x = (polys i).eval x) := Iff.rfl

theorem IsPiecewisePolyOn.continuousOn {n : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hf : IsPiecewisePolyOn n f a b) : ContinuousOn f (Set.Icc a b) := hf.1

private def HasPolyPartitionOn (n : ℕ) (f : ℝ → ℝ) (a b : ℝ) (S : Finset ℝ) : Prop :=
  a ∈ S ∧ b ∈ S ∧ (∀ s ∈ S, s ∈ Set.Icc a b) ∧
    ∀ x ∈ S, ∀ y ∈ S, x < y → (∀ z ∈ S, ¬ (x < z ∧ z < y)) →
      ∃ P : ℝ[X], P.natDegree ≤ n ∧ Set.EqOn f P.eval (Set.Icc x y)

private lemma hasPolyPartitionOn_refine {n : ℕ} {f : ℝ → ℝ} {a b : ℝ} {S S' : Finset ℝ}
    (hS : HasPolyPartitionOn n f a b S) (hsub : S ⊆ S') (hIcc : ∀ s ∈ S', s ∈ Set.Icc a b) :
    HasPolyPartitionOn n f a b S' := by
  classical
  refine ⟨hsub hS.1, hsub hS.2.1, hIcc, fun x hx y hy hxy hadj ↦ ?_⟩
  have hSL : (S.filter (· ≤ x)).Nonempty := ⟨a, Finset.mem_filter.mpr ⟨hS.1, (hIcc x hx).1⟩⟩
  have hSR : (S.filter (y ≤ ·)).Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hS.2.1, (hIcc y hy).2⟩⟩
  let u := (S.filter (· ≤ x)).max' hSL; let v := (S.filter (y ≤ ·)).min' hSR
  have hu := Finset.mem_filter.mp (Finset.max'_mem _ hSL)
  have hv := Finset.mem_filter.mp (Finset.min'_mem _ hSR)
  obtain ⟨P, hPdeg, hPeq⟩ := hS.2.2.2 u hu.1 v hv.1
    (lt_of_le_of_lt hu.2 (lt_of_lt_of_le hxy hv.2)) fun z hz ⟨huz, hzv⟩ ↦ by
      rcases le_or_gt z x with hzx | hxz
      · exact absurd (Finset.le_max' _ z (Finset.mem_filter.mpr ⟨hz, hzx⟩)) (not_le.mpr huz)
      · rcases le_or_gt y z with hyz | hzy
        · exact absurd (Finset.min'_le _ z (Finset.mem_filter.mpr ⟨hz, hyz⟩)) (not_le.mpr hzv)
        · exact hadj z (hsub hz) ⟨hxz, hzy⟩
  exact ⟨P, hPdeg, fun _ ht ↦ hPeq ⟨le_trans hu.2 ht.1, le_trans ht.2 hv.2⟩⟩

private lemma isPiecewisePolyOn_iff_exists_finset {n : ℕ} {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) :
    IsPiecewisePolyOn n f a b ↔
      ContinuousOn f (Set.Icc a b) ∧ ∃ S : Finset ℝ, HasPolyPartitionOn n f a b S := by
  classical
  constructor
  · rintro ⟨hcont, hpart⟩
    obtain ⟨k, pts, polys, h0, hk, hmono, hpolys⟩ := hpart hab
    refine ⟨hcont, Finset.univ.image pts, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, h0⟩,
      Finset.mem_image.mpr ⟨⟨k, Nat.lt_succ_self k⟩, Finset.mem_univ _, hk⟩, fun s hs ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
      exact ⟨h0 ▸ hmono.monotone (Fin.zero_le i), hk ▸ hmono.monotone (Fin.le_last i)⟩
    · intro x hx y hy hxy hadj
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      have hj_eq : j.1 = i.1 + 1 := by
        by_contra hne
        have hlt : i.1 + 1 < j.1 := lt_of_le_of_ne (hmono.lt_iff_lt.mp hxy) (Ne.symm hne)
        exact hadj (pts ⟨i.1 + 1, lt_trans hlt j.2⟩)
          (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
          ⟨hmono (Nat.lt_succ_self i.1), hmono hlt⟩
      let idx : Fin k := ⟨i.1, by omega⟩
      exact ⟨polys idx, (hpolys idx).1, fun t ht ↦ (hpolys idx).2 t
        ((Fin.ext rfl : idx.castSucc = i) ▸ (Fin.ext hj_eq.symm : idx.succ = j) ▸ ht)⟩
  · rintro ⟨hcont, S, haS, hbS, hIcc, hadj⟩
    refine ⟨hcont, fun _ ↦ ?_⟩
    have h2 : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨a, haS, b, hbS, hab.ne⟩
    let k := S.card - 1
    have hk_eq : S.card = k + 1 := (Nat.sub_add_cancel (by omega)).symm
    let pts : Fin (k + 1) → ℝ := S.orderEmbOfFin hk_eq
    have hpts0 : pts 0 = a := by
      change S.orderEmbOfFin hk_eq ⟨0, Nat.succ_pos k⟩ = a; rw [Finset.orderEmbOfFin_zero]
      exact le_antisymm (Finset.min'_le S a haS) (Finset.le_min' S _ _ fun s hs ↦ (hIcc s hs).1)
    have hptsk : pts ⟨k, Nat.lt_succ_self k⟩ = b := by
      have hidx : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) =
          ⟨(k + 1) - 1, Nat.sub_lt (Nat.succ_pos k) Nat.one_pos⟩ := Fin.ext (by simp)
      change S.orderEmbOfFin hk_eq ⟨k, Nat.lt_succ_self k⟩ = b
      rw [hidx, Finset.orderEmbOfFin_last hk_eq (Nat.succ_pos k)]
      exact le_antisymm (Finset.max'_le S _ _ fun s hs ↦ (hIcc s hs).2) (Finset.le_max' S b hbS)
    have hmono : StrictMono pts := (S.orderEmbOfFin hk_eq).strictMono
    have hpoly_i : ∀ i : Fin k, ∃ P : ℝ[X], P.natDegree ≤ n ∧
        Set.EqOn f P.eval (Set.Icc (pts i.castSucc) (pts i.succ)) := fun i ↦ by
      refine hadj (pts i.castSucc) (S.orderEmbOfFin_mem hk_eq _) (pts i.succ)
        (S.orderEmbOfFin_mem hk_eq _) (hmono (Nat.lt_succ_self i.1)) fun z hz ⟨h1, h2⟩ ↦ ?_
      rcases ((S.range_orderEmbOfFin hk_eq).symm ▸ hz : z ∈ Set.range pts) with ⟨j, rfl⟩
      have hij := hmono.lt_iff_lt.mp h1; have hji := hmono.lt_iff_lt.mp h2
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hij hji; omega
    exact ⟨k, pts, fun i ↦ (hpoly_i i).choose, hpts0, hptsk, hmono, fun i ↦ (hpoly_i i).choose_spec⟩

/-- Restriction of `IsPiecewisePolyOn` to any subinterval `[c, d] ⊆ [a, b]`. -/
theorem IsPiecewisePolyOn.mono {n : ℕ} {f : ℝ → ℝ} {a b c d : ℝ}
    (hf : IsPiecewisePolyOn n f a b) (hac : a ≤ c) (hdb : d ≤ b) :
    IsPiecewisePolyOn n f c d := by
  classical
  refine ⟨hf.continuousOn.mono fun _ hx ↦ ⟨le_trans hac hx.1, le_trans hx.2 hdb⟩, fun hcd ↦ ?_⟩
  obtain ⟨S, hS⟩ := ((isPiecewisePolyOn_iff_exists_finset
    (lt_of_le_of_lt hac (lt_of_lt_of_le hcd hdb))).mp hf).2
  have hS1 := hasPolyPartitionOn_refine hS
    (fun _ hs ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs))
    (fun s hs ↦ (Finset.mem_insert.mp hs).elim (fun h ↦ h ▸ ⟨hac, le_trans hcd.le hdb⟩)
      (fun hs1 ↦ (Finset.mem_insert.mp hs1).elim (fun h ↦ h ▸ ⟨le_trans hac hcd.le, hdb⟩)
        (hS.2.2.1 s)))
  refine ((isPiecewisePolyOn_iff_exists_finset hcd).mpr
    ⟨hf.continuousOn.mono fun _ hx ↦ ⟨le_trans hac hx.1, le_trans hx.2 hdb⟩,
      (insert c (insert d S)).filter (fun s ↦ c ≤ s ∧ s ≤ d),
      Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, le_rfl, hcd.le⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hcd.le, le_rfl⟩,
      fun _ hs ↦ (Finset.mem_filter.mp hs).2, fun x hx y hy hxy hadj ↦ ?_⟩).2 hcd
  rcases Finset.mem_filter.mp hx with ⟨hx1, hcx, _⟩
  rcases Finset.mem_filter.mp hy with ⟨hy1, _, hyd⟩
  exact hS1.2.2.2 x hx1 y hy1 hxy fun z hz ⟨hxz, hzy⟩ ↦
    hadj z (Finset.mem_filter.mpr ⟨hz, le_trans hcx hxz.le, le_trans hzy.le hyd⟩) ⟨hxz, hzy⟩

theorem IsPiecewisePolyOn.mono_deg {n m : ℕ} {f : ℝ → ℝ} {a b : ℝ} (hnm : n ≤ m)
    (hf : IsPiecewisePolyOn n f a b) : IsPiecewisePolyOn m f a b := by
  refine ⟨hf.continuousOn, fun hab ↦ ?_⟩
  obtain ⟨k, pts, polys, h0, hk, hmono, hpolys⟩ := hf.2 hab
  exact ⟨k, pts, polys, h0, hk, hmono, fun i ↦ ⟨(hpolys i).1.trans hnm, (hpolys i).2⟩⟩

theorem isPiecewisePolyOn_poly {n : ℕ} (P : ℝ[X]) (hP : P.natDegree ≤ n) (a b : ℝ) :
    IsPiecewisePolyOn n (fun x ↦ P.eval x) a b :=
  ⟨P.continuous.continuousOn, fun _ ↦ ⟨1, fun i ↦ if i = 0 then a else b, fun _ ↦ P, rfl, rfl,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, fun _ ↦ ⟨hP, fun _ _ ↦ rfl⟩⟩⟩

theorem isPiecewisePolyOn_const (n : ℕ) (c a b : ℝ) : IsPiecewisePolyOn n (fun _ ↦ c) a b := by
  simpa using isPiecewisePolyOn_poly (Polynomial.C c) (by simp) a b

theorem IsPiecewisePolyOn.add {n : ℕ} {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IsPiecewisePolyOn n f a b) (hg : IsPiecewisePolyOn n g a b) :
    IsPiecewisePolyOn n (f + g) a b := by
  refine ⟨hf.continuousOn.add hg.continuousOn, fun hab ↦ ?_⟩
  obtain ⟨Sf, hSf⟩ := ((isPiecewisePolyOn_iff_exists_finset hab).mp hf).2
  obtain ⟨Sg, hSg⟩ := ((isPiecewisePolyOn_iff_exists_finset hab).mp hg).2
  have hIcc : ∀ s ∈ Sf ∪ Sg, s ∈ Set.Icc a b := fun s hs ↦
    (Finset.mem_union.mp hs).elim (hSf.2.2.1 s) (hSg.2.2.1 s)
  have hSf' := hasPolyPartitionOn_refine hSf Finset.subset_union_left hIcc
  have hSg' := hasPolyPartitionOn_refine hSg Finset.subset_union_right hIcc
  refine ((isPiecewisePolyOn_iff_exists_finset hab).mpr
    ⟨hf.continuousOn.add hg.continuousOn, Sf ∪ Sg, hSf'.1, hSf'.2.1, hIcc,
      fun x hx y hy hxy hadj ↦ ?_⟩).2 hab
  obtain ⟨Pf, hPfdeg, hPfeq⟩ := hSf'.2.2.2 x hx y hy hxy hadj
  obtain ⟨Pg, hPgdeg, hPgeq⟩ := hSg'.2.2.2 x hx y hy hxy hadj
  exact ⟨Pf + Pg, (Polynomial.natDegree_add_le _ _).trans (max_le hPfdeg hPgdeg),
    fun _ ht ↦ by simp [hPfeq ht, hPgeq ht]⟩

theorem IsPiecewisePolyOn.neg {n : ℕ} {f : ℝ → ℝ} {a b : ℝ} (hf : IsPiecewisePolyOn n f a b) :
    IsPiecewisePolyOn n (-f) a b := by
  refine ⟨hf.continuousOn.neg, fun hab ↦ ?_⟩
  obtain ⟨k, pts, polys, h0, hk, hmono, hpolys⟩ := hf.2 hab
  exact ⟨k, pts, fun i ↦ -polys i, h0, hk, hmono,
    fun i ↦ ⟨by simpa using (hpolys i).1, fun x hx ↦ by simp [(hpolys i).2 x hx]⟩⟩

theorem IsPiecewisePolyOn.sub {n : ℕ} {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IsPiecewisePolyOn n f a b) (hg : IsPiecewisePolyOn n g a b) :
    IsPiecewisePolyOn n (f - g) a b := by rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem IsPiecewisePolyOn.smul {n : ℕ} (c : ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hf : IsPiecewisePolyOn n f a b) : IsPiecewisePolyOn n (c • f) a b := by
  refine ⟨hf.continuousOn.const_smul c, fun hab ↦ ?_⟩
  obtain ⟨k, pts, polys, h0, hk, hmono, hpolys⟩ := hf.2 hab
  exact ⟨k, pts, fun i ↦ Polynomial.C c * polys i, h0, hk, hmono, fun i ↦
    ⟨(Polynomial.natDegree_C_mul_le _ _).trans (hpolys i).1,
      fun x hx ↦ by simp [(hpolys i).2 x hx]⟩⟩

private lemma le_on_Icc_of_no_roots_Ioo {P Q : ℝ[X]} {u v : ℝ} (huv : u < v)
    (hno : ∀ z ∈ Set.Ioo u v, (P - Q).eval z ≠ 0) (hm_lt : (P - Q).eval ((u + v) / 2) < 0) :
    ∀ t ∈ Set.Icc u v, P.eval t ≤ Q.eval t := by
  have hm : (u + v) / 2 ∈ Set.Ioo u v := ⟨by linarith, by linarith⟩
  have hcont : ContinuousOn (fun t ↦ (P - Q).eval t) (Set.Icc u v) :=
    (P - Q).continuous.continuousOn
  have hIoo : ∀ t ∈ Set.Ioo u v, P.eval t ≤ Q.eval t := fun t ht ↦ by
    by_contra hnot; have hgt_t : 0 < (P - Q).eval t := by simp; linarith
    rcases le_total t ((u + v) / 2) with htm | hmt
    · obtain ⟨z, hz, hzr⟩ := intermediate_value_Icc' htm (hcont.mono fun _ hx ↦
        ⟨le_trans ht.1.le hx.1, le_trans hx.2 hm.2.le⟩) ⟨hm_lt.le, hgt_t.le⟩
      exact hno z ⟨lt_of_lt_of_le ht.1 hz.1, lt_of_le_of_lt hz.2 hm.2⟩ hzr
    · obtain ⟨z, hz, hzr⟩ := intermediate_value_Icc hmt (hcont.mono fun _ hx ↦
        ⟨le_trans hm.1.le hx.1, le_trans hx.2 ht.2.le⟩) ⟨hm_lt.le, hgt_t.le⟩
      exact hno z ⟨lt_of_lt_of_le hm.1 hz.1, lt_of_le_of_lt hz.2 ht.2⟩ hzr
  have hcl : Set.Icc u v ⊆ {b | P.eval b ≤ Q.eval b} := by
    rw [← closure_Ioo huv.ne]
    exact (isClosed_le P.continuous Q.continuous).closure_subset_iff.mpr hIoo
  exact fun _ ht ↦ hcl ht

private lemma max_poly_hasPolyPartitionOn {n : ℕ} {f g : ℝ → ℝ} {a b : ℝ} {S : Finset ℝ}
    (hSf : HasPolyPartitionOn n f a b S) (hSg : HasPolyPartitionOn n g a b S) :
    ∃ S' : Finset ℝ, HasPolyPartitionOn n (fun x ↦ max (f x) (g x)) a b S' := by
  classical
  let segRoots : ℝ × ℝ → Finset ℝ := fun xy ↦
    if h : xy.1 < xy.2 ∧ (∀ z ∈ S, ¬ (xy.1 < z ∧ z < xy.2)) ∧ xy.1 ∈ S ∧ xy.2 ∈ S then
      let Pf := (hSf.2.2.2 xy.1 h.2.2.1 xy.2 h.2.2.2 h.1 h.2.1).choose
      let Pg := (hSg.2.2.2 xy.1 h.2.2.1 xy.2 h.2.2.2 h.1 h.2.1).choose
      (Pf - Pg).roots.toFinset.filter (fun z ↦ xy.1 < z ∧ z < xy.2)
    else ∅
  let S' := S ∪ ((S ×ˢ S).biUnion segRoots).filter (· ∈ Set.Icc a b)
  have hIcc : ∀ s ∈ S', s ∈ Set.Icc a b := fun s hs ↦
    (Finset.mem_union.mp hs).elim (hSf.2.2.1 s) (fun h ↦ (Finset.mem_filter.mp h).2)
  refine ⟨S', Finset.mem_union_left _ hSf.1, Finset.mem_union_left _ hSf.2.1, hIcc,
    fun u hu v hv huv hadj ↦ ?_⟩
  have hSL : (S.filter (· ≤ u)).Nonempty := ⟨a, Finset.mem_filter.mpr ⟨hSf.1, (hIcc u hu).1⟩⟩
  have hSR : (S.filter (v ≤ ·)).Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hSf.2.1, (hIcc v hv).2⟩⟩
  let x := (S.filter (· ≤ u)).max' hSL; let y := (S.filter (v ≤ ·)).min' hSR
  have hx := Finset.mem_filter.mp (Finset.max'_mem _ hSL)
  have hy := Finset.mem_filter.mp (Finset.min'_mem _ hSR)
  have hxy : x < y := lt_of_le_of_lt hx.2 (lt_of_lt_of_le huv hy.2)
  have hxy_adj : ∀ z ∈ S, ¬ (x < z ∧ z < y) := fun z hz ⟨hxz, hzy⟩ ↦ by
    rcases le_or_gt z u with hzu | huz
    · exact absurd (Finset.le_max' _ z (Finset.mem_filter.mpr ⟨hz, hzu⟩)) (not_le.mpr hxz)
    · rcases le_or_gt v z with hvz | hzv
      · exact absurd (Finset.min'_le _ z (Finset.mem_filter.mpr ⟨hz, hvz⟩)) (not_le.mpr hzy)
      · exact hadj z (Finset.mem_union_left _ hz) ⟨huz, hzv⟩
  let hspec := hSf.2.2.2 x hx.1 y hy.1 hxy hxy_adj
  let hgspec := hSg.2.2.2 x hx.1 y hy.1 hxy hxy_adj
  let Pf := hspec.choose; let Pg := hgspec.choose
  by_cases hPQ : Pf = Pg
  · exact ⟨Pf, hspec.choose_spec.1, fun t ht ↦ by
      have htxy : t ∈ Set.Icc x y := ⟨le_trans hx.2 ht.1, le_trans ht.2 hy.2⟩
      change max (f t) (g t) = Pf.eval t
      rw [hspec.choose_spec.2 htxy, hgspec.choose_spec.2 htxy]; simp [Pf, Pg, hPQ]⟩
  · have hno : ∀ z ∈ Set.Ioo u v, (Pf - Pg).eval z ≠ 0 := fun z hz hzr ↦ by
      have hzIcc : z ∈ Set.Icc a b := ⟨le_trans (hSf.2.2.1 x hx.1).1 (le_trans hx.2 hz.1.le),
        le_trans hz.2.le (le_trans hy.2 (hSf.2.2.1 y hy.1).2)⟩
      refine hadj z (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
        ⟨(x, y), Finset.mem_product.mpr ⟨hx.1, hy.1⟩, ?_⟩, hzIcc⟩)) hz
      rw [show segRoots (x, y) = (Pf - Pg).roots.toFinset.filter (fun z ↦ x < z ∧ z < y) from
        dite_eq_left ⟨hxy, hxy_adj, hx.1, hy.1⟩]
      exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (sub_ne_zero.mpr hPQ)).mpr hzr),
        lt_of_le_of_lt hx.2 hz.1, lt_of_lt_of_le hz.2 hy.2⟩
    rcases (hno ((u + v) / 2) ⟨by linarith, by linarith⟩).lt_or_gt with hlt | hgt
    · have hle := le_on_Icc_of_no_roots_Ioo huv hno hlt
      exact ⟨Pg, hgspec.choose_spec.1, fun t ht ↦ by
        have htxy : t ∈ Set.Icc x y := ⟨le_trans hx.2 ht.1, le_trans ht.2 hy.2⟩
        change max (f t) (g t) = Pg.eval t
        rw [hspec.choose_spec.2 htxy, hgspec.choose_spec.2 htxy]; exact max_eq_right (hle t ht)⟩
    · have hno' : ∀ z ∈ Set.Ioo u v, (Pg - Pf).eval z ≠ 0 := fun z hz hzr ↦
        hno z hz (by simp only [Polynomial.eval_sub] at hzr ⊢; linarith)
      have hge := le_on_Icc_of_no_roots_Ioo huv hno'
        (by simp only [Polynomial.eval_sub] at hgt ⊢; linarith)
      exact ⟨Pf, hspec.choose_spec.1, fun t ht ↦ by
        have htxy : t ∈ Set.Icc x y := ⟨le_trans hx.2 ht.1, le_trans ht.2 hy.2⟩
        change max (f t) (g t) = Pf.eval t
        rw [hspec.choose_spec.2 htxy, hgspec.choose_spec.2 htxy]; exact max_eq_left (hge t ht)⟩

/-- Closure of `IsPiecewisePolyOn` under pointwise `max` (`tropAdd`). -/
theorem IsPiecewisePolyOn.max {n : ℕ} {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IsPiecewisePolyOn n f a b) (hg : IsPiecewisePolyOn n g a b) :
    IsPiecewisePolyOn n (fun x ↦ max (f x) (g x)) a b := by
  refine ⟨hf.continuousOn.sup hg.continuousOn, fun hab ↦ ?_⟩
  obtain ⟨Sf, hSf⟩ := ((isPiecewisePolyOn_iff_exists_finset hab).mp hf).2
  obtain ⟨Sg, hSg⟩ := ((isPiecewisePolyOn_iff_exists_finset hab).mp hg).2
  have hIcc : ∀ s ∈ Sf ∪ Sg, s ∈ Set.Icc a b := fun s hs ↦
    (Finset.mem_union.mp hs).elim (hSf.2.2.1 s) (hSg.2.2.1 s)
  obtain ⟨S', hS'⟩ := max_poly_hasPolyPartitionOn
    (hasPolyPartitionOn_refine hSf Finset.subset_union_left hIcc)
    (hasPolyPartitionOn_refine hSg Finset.subset_union_right hIcc)
  exact ((isPiecewisePolyOn_iff_exists_finset hab).mpr
    ⟨hf.continuousOn.sup hg.continuousOn, S', hS'⟩).2 hab

theorem IsPiecewisePolyOn.tropAdd {n : ℕ} {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IsPiecewisePolyOn n f a b) (hg : IsPiecewisePolyOn n g a b) :
    IsPiecewisePolyOn n (tropAdd f g) a b := hf.max hg
theorem IsPiecewisePolyOn.tropMul {n : ℕ} {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IsPiecewisePolyOn n f a b) (hg : IsPiecewisePolyOn n g a b) :
    IsPiecewisePolyOn n (tropMul f g) a b := hf.add hg
theorem IsPiecewisePolyOn.tropDiv {n : ℕ} {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IsPiecewisePolyOn n f a b) (hg : IsPiecewisePolyOn n g a b) :
    IsPiecewisePolyOn n (tropDiv f g) a b := hf.sub hg
theorem IsPiecewisePolyOn.tropInv {n : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hf : IsPiecewisePolyOn n f a b) : IsPiecewisePolyOn n (tropInv f) a b := hf.neg

theorem IsPiecewisePolyOn.tropShift {n : ℕ} {f : ℝ → ℝ} {a b c : ℝ}
    (hf : IsPiecewisePolyOn n f (a + c) (b + c)) :
    IsPiecewisePolyOn n (Papers.arxiv_2602_03500.tropShift f c) a b := by
  have hcont : ContinuousOn (fun x ↦ f (x + c)) (Set.Icc a b) :=
    hf.continuousOn.comp (continuous_id.add continuous_const).continuousOn
      fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨hcont, fun hab ↦ ?_⟩
  obtain ⟨k, pts, polys, h0, hk, hmono, hpolys⟩ := hf.2 (by linarith : a + c < b + c)
  refine ⟨k, fun i ↦ pts i - c, fun i ↦ (polys i).comp (Polynomial.X + Polynomial.C c),
    by simp [h0], by simp [hk], fun _ _ hij ↦ sub_lt_sub_right (hmono hij) c, fun i ↦
    ⟨(Polynomial.natDegree_comp_le.trans (by simp)).trans (hpolys i).1, fun x hx ↦ ?_⟩⟩
  simpa [tropShift_apply] using (hpolys i).2 (x + c) ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem IsPiecewisePolyOn.comp_neg {n : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (hf : IsPiecewisePolyOn n f (-b) (-a)) : IsPiecewisePolyOn n (fun t ↦ f (-t)) a b := by
  have hcont : ContinuousOn (fun t ↦ f (-t)) (Set.Icc a b) :=
    hf.continuousOn.comp continuous_neg.continuousOn fun _ hx ↦ ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
  refine ⟨hcont, fun hab ↦ ?_⟩
  obtain ⟨k, pts, polys, h0, hk, hmono, hpolys⟩ := hf.2 (neg_lt_neg hab)
  refine ⟨k, fun i ↦ -pts ⟨k - i.1, by omega⟩,
    fun i ↦ (polys ⟨k - 1 - i.1, by omega⟩).comp (-Polynomial.X),
    by simp [hk], by simp [h0], fun i j hij ↦ neg_lt_neg (hmono (show
      (⟨k - j.1, by omega⟩ : Fin (k + 1)) < ⟨k - i.1, by omega⟩ by
      change k - j.1 < k - i.1; omega)),
    fun i ↦ ⟨(Polynomial.natDegree_comp_le.trans (by simp)).trans
      (hpolys ⟨k - 1 - i.1, by omega⟩).1, fun x hx ↦ ?_⟩⟩
  simp only [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
  let j : Fin k := ⟨k - 1 - i.1, by omega⟩
  have hj1 : j.castSucc = ⟨k - i.succ.1, by omega⟩ := by ext; simp [j, Fin.val_succ]; omega
  have hj2 : j.succ = ⟨k - i.castSucc.1, by omega⟩ := by ext; simp [j, Fin.val_castSucc]; omega
  exact (hpolys j).2 (-x) ⟨hj1 ▸ by linarith [hx.2], hj2 ▸ by linarith [hx.1]⟩

/-- Gluing two adjacent `IsPiecewisePolyOn` intervals `[a, c]` and `[c, b]`. -/
theorem IsPiecewisePolyOn.join {n : ℕ} {f : ℝ → ℝ} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hf₁ : IsPiecewisePolyOn n f a c) (hf₂ : IsPiecewisePolyOn n f c b) :
    IsPiecewisePolyOn n f a b := by
  have hcont : ContinuousOn f (Set.Icc a b) := by
    rw [← Set.Icc_union_Icc_eq_Icc hac hcb]
    exact ContinuousOn.union_of_isClosed hf₁.continuousOn hf₂.continuousOn isClosed_Icc isClosed_Icc
  refine ⟨hcont, fun hab ↦ ?_⟩
  rcases eq_or_lt_of_le hac with rfl | hac'; · exact hf₂.2 hab
  rcases eq_or_lt_of_le hcb with rfl | hcb'; · exact hf₁.2 hab
  obtain ⟨S₁, hS₁⟩ := ((isPiecewisePolyOn_iff_exists_finset hac').mp hf₁).2
  obtain ⟨S₂, hS₂⟩ := ((isPiecewisePolyOn_iff_exists_finset hcb').mp hf₂).2
  classical
  refine ((isPiecewisePolyOn_iff_exists_finset hab).mpr ⟨hcont, S₁ ∪ S₂,
    Finset.mem_union_left _ hS₁.1, Finset.mem_union_right _ hS₂.2.1, fun s hs ↦
      (Finset.mem_union.mp hs).elim (fun h1 ↦ ⟨(hS₁.2.2.1 s h1).1, le_trans (hS₁.2.2.1 s h1).2 hcb⟩)
        (fun h2 ↦ ⟨le_trans hac (hS₂.2.2.1 s h2).1, (hS₂.2.2.1 s h2).2⟩),
    fun x hx y hy hxy hadj ↦ ?_⟩).2 hab
  rcases lt_or_ge x c with hxc | hcx
  · have hyc : y ≤ c := by
      by_contra hcy; exact hadj c (Finset.mem_union_left _ hS₁.2.1) ⟨hxc, not_le.mp hcy⟩
    exact hS₁.2.2.2 x ((Finset.mem_union.mp hx).elim id
      (fun h2 ↦ absurd (hS₂.2.2.1 x h2).1 (not_le.mpr hxc))) y ((Finset.mem_union.mp hy).elim id
      (fun h2 ↦ (le_antisymm hyc (hS₂.2.2.1 y h2).1) ▸ hS₁.2.1)) hxy
      fun z hz hxz ↦ hadj z (Finset.mem_union_left _ hz) hxz
  · exact hS₂.2.2.2 x ((Finset.mem_union.mp hx).elim
      (fun h1 ↦ (le_antisymm (hS₁.2.2.1 x h1).2 hcx) ▸ hS₂.1) id) y ((Finset.mem_union.mp hy).elim
      (fun h1 ↦ absurd (hS₁.2.2.1 y h1).2 (not_le.mpr (lt_of_le_of_lt hcx hxy))) id) hxy
      fun z hz hxz ↦ hadj z (Finset.mem_union_right _ hz) hxz

/-- An `n`-th tropical meromorphic function is a continuous function `ℝ → ℝ` that is
`n`-piecewise polynomial on every bounded closed interval `[a, b]`. -/
def IsTropicalMeromorphic (n : ℕ) (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ ∀ a b : ℝ, a ≤ b → IsPiecewisePolyOn n f a b

theorem isTropicalMeromorphic_def (n : ℕ) (f : ℝ → ℝ) :
    IsTropicalMeromorphic n f ↔ Continuous f ∧ ∀ a b : ℝ, a ≤ b → IsPiecewisePolyOn n f a b :=
  Iff.rfl
theorem IsTropicalMeromorphic.continuous {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) :
    Continuous f := hf.1
theorem IsTropicalMeromorphic.isPiecewisePolyOn {n : ℕ} {f : ℝ → ℝ}
    (hf : IsTropicalMeromorphic n f) {a b : ℝ} (hab : a ≤ b) : IsPiecewisePolyOn n f a b :=
  hf.2 a b hab
theorem IsTropicalMeromorphic.mono_deg {n m : ℕ} {f : ℝ → ℝ} (hnm : n ≤ m)
    (hf : IsTropicalMeromorphic n f) : IsTropicalMeromorphic m f :=
  ⟨hf.continuous, fun _ _ hab ↦ (hf.isPiecewisePolyOn hab).mono_deg hnm⟩
theorem isTropicalMeromorphic_poly {n : ℕ} (P : ℝ[X]) (hP : P.natDegree ≤ n) :
    IsTropicalMeromorphic n (fun x ↦ P.eval x) :=
  ⟨P.continuous, fun a b _ ↦ isPiecewisePolyOn_poly P hP a b⟩
theorem isTropicalMeromorphic_const (n : ℕ) (c : ℝ) : IsTropicalMeromorphic n (fun _ ↦ c) :=
  ⟨continuous_const, fun a b _ ↦ isPiecewisePolyOn_const n c a b⟩
theorem isTropicalMeromorphic_tropOne (n : ℕ) : IsTropicalMeromorphic n tropOne :=
  isTropicalMeromorphic_const n 0
theorem IsTropicalMeromorphic.add {n : ℕ} {f g : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    (hg : IsTropicalMeromorphic n g) : IsTropicalMeromorphic n (f + g) :=
  ⟨hf.continuous.add hg.continuous,
    fun _ _ h ↦ (hf.isPiecewisePolyOn h).add (hg.isPiecewisePolyOn h)⟩
theorem IsTropicalMeromorphic.neg {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) :
    IsTropicalMeromorphic n (-f) := ⟨hf.continuous.neg, fun _ _ h ↦ (hf.isPiecewisePolyOn h).neg⟩
theorem IsTropicalMeromorphic.sub {n : ℕ} {f g : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    (hg : IsTropicalMeromorphic n g) : IsTropicalMeromorphic n (f - g) :=
  ⟨hf.continuous.sub hg.continuous,
    fun _ _ h ↦ (hf.isPiecewisePolyOn h).sub (hg.isPiecewisePolyOn h)⟩
theorem IsTropicalMeromorphic.smul {n : ℕ} (c : ℝ) {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) :
    IsTropicalMeromorphic n (c • f) :=
  ⟨hf.continuous.const_smul c, fun _ _ h ↦ (hf.isPiecewisePolyOn h).smul c⟩
theorem IsTropicalMeromorphic.max {n : ℕ} {f g : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    (hg : IsTropicalMeromorphic n g) : IsTropicalMeromorphic n (fun x ↦ max (f x) (g x)) :=
  ⟨hf.continuous.max hg.continuous,
    fun _ _ h ↦ (hf.isPiecewisePolyOn h).max (hg.isPiecewisePolyOn h)⟩
theorem IsTropicalMeromorphic.tropAdd {n : ℕ} {f g : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    (hg : IsTropicalMeromorphic n g) : IsTropicalMeromorphic n (tropAdd f g) := hf.max hg
theorem IsTropicalMeromorphic.tropMul {n : ℕ} {f g : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    (hg : IsTropicalMeromorphic n g) : IsTropicalMeromorphic n (tropMul f g) := hf.add hg
theorem IsTropicalMeromorphic.tropDiv {n : ℕ} {f g : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    (hg : IsTropicalMeromorphic n g) : IsTropicalMeromorphic n (tropDiv f g) := hf.sub hg
theorem IsTropicalMeromorphic.tropInv {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) :
    IsTropicalMeromorphic n (tropInv f) := hf.neg
theorem IsTropicalMeromorphic.tropShift {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f)
    (c : ℝ) : IsTropicalMeromorphic n (Papers.arxiv_2602_03500.tropShift f c) :=
  ⟨hf.continuous.comp (continuous_id.add continuous_const),
    fun _ _ h ↦ (hf.isPiecewisePolyOn (by linarith : _ + c ≤ _ + c)).tropShift⟩
theorem IsTropicalMeromorphic.comp_neg {n : ℕ} {f : ℝ → ℝ} (hf : IsTropicalMeromorphic n f) :
    IsTropicalMeromorphic n (fun t ↦ f (-t)) :=
  ⟨hf.continuous.comp continuous_neg, fun _ _ h ↦ (hf.isPiecewisePolyOn (neg_le_neg h)).comp_neg⟩

end Papers.arxiv_2602_03500
