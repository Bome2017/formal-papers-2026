module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sura Khalid Salsal, Eman Shaker Mahmood,
   Farah Tawfiq Abdul Hussien, Maryam Mahdi Alhusseini, Azhar Naji Alyahya, Nikolai Safiullin,
   "A High-Performance Fractal Encryption Framework and Modern Innovations for Secure Image
   Transmission", arXiv:2601.20374v1, https://arxiv.org/abs/2601.20374v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Arnold Cat Map: Algebraic, Fibonacci, Periodic, and Hyperbolic Properties

This module formalizes the Arnold Cat Map and its inverse from Section 4.1(c), Equation (3), and
Section 4.3(i), Equation (11), of `arXiv:2601.20374`.

## Main definitions

* `Papers.arxiv_2601_20374.arnoldMatrix` / `arnoldInvMatrix`: the unimodular integer matrices
  `[[1, 1], [1, 2]]` and `[[2, -1], [-1, 1]]` in `SL₂(ℤ)`.
* `Papers.arxiv_2601_20374.arnoldSL2`: the bundled element of
  `Matrix.SpecialLinearGroup (Fin 2) ℤ`.
* `Papers.arxiv_2601_20374.arnoldCatMap`: the Arnold Cat Map as a permutation
  `Equiv.Perm (ZMod N × ZMod N)` (Equation (3)), with explicit inverse `(arnoldCatMap N).symm`
  (Equation (11)).
* `Papers.arxiv_2601_20374.arnoldCatLinearEquiv`: the Arnold Cat Map as a `ZMod N`-linear
  automorphism of `ZMod N × ZMod N`.
* `Papers.arxiv_2601_20374.arnoldEigenPlus` / `arnoldEigenMinus`: the real hyperbolic
  eigenvalues `(3 ± √5) / 2`.

## Main results

* `arnoldMatrix_det`, `arnoldMatrix_transpose`, `arnoldMatrix_mul_inv`: unimodularity, symmetry,
  and exact inverse.
* `arnoldCatMap_val`: exact modulo-`N` coordinate formula matching Equation (3).
* `arnoldCatMap_fixed_iff`: `(0, 0)` is the unique fixed point of a single iteration for every `N`.
* `arnoldMatrix_pow_succ` and `arnoldCatMap_pow_succ_apply`: closed-form Fibonacci power formula
  `A^(k+1) = [[F_{2k+1}, F_{2k+2}], [F_{2k+2}, F_{2k+3}]]`.
* `arnoldCatMap_periodic` and `arnoldCatMap_order_two`/`three`/`four`: Poincaré recurrence and
  exact periods for small grid sizes.
* `arnoldEigenPlus_gt_one`, `arnoldEigenMinus_mem_Ioo`, `arnoldMatrix_mulVec_eigenPlus`,
  `arnoldMatrix_mulVec_eigenMinus`: hyperbolic area-preserving dynamics over `ℝ`.
-/

public section

namespace Papers.arxiv_2601_20374

open Matrix

section MatrixProperties

/-- The Arnold Cat Map matrix `[[1, 1], [1, 2]]` over `ℤ` (Section 4.1(c), Equation (3)). -/
def arnoldMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 2

/-- The inverse Arnold Cat Map matrix `[[2, -1], [-1, 1]]` over `ℤ` (Equation (11)). -/
def arnoldInvMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 2
    | 0, 1 => -1
    | 1, 0 => -1
    | 1, 1 => 1

/-- Reduction of the Arnold Cat Map matrix modulo `N`. -/
def arnoldMatrixZMod (N : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod N) :=
  arnoldMatrix.map Int.cast

/-- Reduction of the inverse Arnold Cat Map matrix modulo `N`. -/
def arnoldInvMatrixZMod (N : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod N) :=
  arnoldInvMatrix.map Int.cast

/-- Entry `(0, 0)` of `arnoldMatrixZMod N`. -/
@[simp]
theorem arnoldMatrixZMod_00 (N : ℕ) : arnoldMatrixZMod N 0 0 = 1 := by
  simp [arnoldMatrixZMod, arnoldMatrix]

/-- Entry `(0, 1)` of `arnoldMatrixZMod N`. -/
@[simp]
theorem arnoldMatrixZMod_01 (N : ℕ) : arnoldMatrixZMod N 0 1 = 1 := by
  simp [arnoldMatrixZMod, arnoldMatrix]

/-- Entry `(1, 0)` of `arnoldMatrixZMod N`. -/
@[simp]
theorem arnoldMatrixZMod_10 (N : ℕ) : arnoldMatrixZMod N 1 0 = 1 := by
  simp [arnoldMatrixZMod, arnoldMatrix]

/-- Entry `(1, 1)` of `arnoldMatrixZMod N`. -/
@[simp]
theorem arnoldMatrixZMod_11 (N : ℕ) : arnoldMatrixZMod N 1 1 = 2 := by
  simp [arnoldMatrixZMod, arnoldMatrix]

/-- Entry `(0, 0)` of `arnoldInvMatrixZMod N`. -/
@[simp]
theorem arnoldInvMatrixZMod_00 (N : ℕ) : arnoldInvMatrixZMod N 0 0 = 2 := by
  simp [arnoldInvMatrixZMod, arnoldInvMatrix]

/-- Entry `(0, 1)` of `arnoldInvMatrixZMod N`. -/
@[simp]
theorem arnoldInvMatrixZMod_01 (N : ℕ) : arnoldInvMatrixZMod N 0 1 = -1 := by
  simp [arnoldInvMatrixZMod, arnoldInvMatrix]

/-- Entry `(1, 0)` of `arnoldInvMatrixZMod N`. -/
@[simp]
theorem arnoldInvMatrixZMod_10 (N : ℕ) : arnoldInvMatrixZMod N 1 0 = -1 := by
  simp [arnoldInvMatrixZMod, arnoldInvMatrix]

/-- Entry `(1, 1)` of `arnoldInvMatrixZMod N`. -/
@[simp]
theorem arnoldInvMatrixZMod_11 (N : ℕ) : arnoldInvMatrixZMod N 1 1 = 1 := by
  simp [arnoldInvMatrixZMod, arnoldInvMatrix]

/-- The Arnold Cat Map matrix has determinant `1`. -/
theorem arnoldMatrix_det : arnoldMatrix.det = 1 := by
  simp [arnoldMatrix, Matrix.det_fin_two]

/-- The inverse Arnold Cat Map matrix has determinant `1`. -/
theorem arnoldInvMatrix_det : arnoldInvMatrix.det = 1 := by
  simp [arnoldInvMatrix, Matrix.det_fin_two]

/-- The Arnold Cat Map matrix as an element of `SL₂(ℤ)`. -/
def arnoldSL2 : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨arnoldMatrix, arnoldMatrix_det⟩

/-- The Arnold Cat Map matrix is symmetric (`Aᵀ = A`). -/
theorem arnoldMatrix_transpose : arnoldMatrixᵀ = arnoldMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The inverse Arnold Cat Map matrix is symmetric (`(A⁻¹)ᵀ = A⁻¹`). -/
theorem arnoldInvMatrix_transpose : arnoldInvMatrixᵀ = arnoldInvMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Right-inverse identity `arnoldMatrix * arnoldInvMatrix = 1`. -/
theorem arnoldMatrix_mul_inv : arnoldMatrix * arnoldInvMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [arnoldMatrix, arnoldInvMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- Left-inverse identity `arnoldInvMatrix * arnoldMatrix = 1`. -/
theorem arnoldInvMatrix_mul : arnoldInvMatrix * arnoldMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [arnoldMatrix, arnoldInvMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- Modulo `N`, `arnoldMatrixZMod N` is symmetric. -/
theorem arnoldMatrixZMod_transpose (N : ℕ) :
    (arnoldMatrixZMod N)ᵀ = arnoldMatrixZMod N := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Modulo `N`, `arnoldInvMatrixZMod N` is symmetric. -/
theorem arnoldInvMatrixZMod_transpose (N : ℕ) :
    (arnoldInvMatrixZMod N)ᵀ = arnoldInvMatrixZMod N := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Modulo `N`, `arnoldMatrixZMod N * arnoldInvMatrixZMod N = 1`. -/
theorem arnoldMatrixZMod_mul_inv (N : ℕ) :
    arnoldMatrixZMod N * arnoldInvMatrixZMod N = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [arnoldMatrixZMod, arnoldInvMatrixZMod, arnoldMatrix, arnoldInvMatrix,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Modulo `N`, `arnoldInvMatrixZMod N * arnoldMatrixZMod N = 1`. -/
theorem arnoldInvMatrixZMod_mul (N : ℕ) :
    arnoldInvMatrixZMod N * arnoldMatrixZMod N = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [arnoldMatrixZMod, arnoldInvMatrixZMod, arnoldMatrix, arnoldInvMatrix,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Modulo `N`, the powers of `arnoldMatrixZMod N` and `arnoldInvMatrixZMod N` are inverses. -/
theorem arnoldMatrixZMod_pow_mul_inv (N k : ℕ) :
    (arnoldMatrixZMod N) ^ k * (arnoldInvMatrixZMod N) ^ k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (arnoldMatrixZMod N) ^ (k + 1) * (arnoldInvMatrixZMod N) ^ (k + 1)
        = (arnoldMatrixZMod N) ^ k *
            ((arnoldMatrixZMod N * arnoldInvMatrixZMod N) * (arnoldInvMatrixZMod N) ^ k) := by
          rw [pow_succ, pow_succ']
          simp only [Matrix.mul_assoc]
      _ = (arnoldMatrixZMod N) ^ k * (arnoldInvMatrixZMod N) ^ k := by
          rw [arnoldMatrixZMod_mul_inv, Matrix.one_mul]
      _ = 1 := ih

/-- Modulo `N`, `(arnoldInvMatrixZMod N) ^ k * (arnoldMatrixZMod N) ^ k = 1`. -/
theorem arnoldInvMatrixZMod_pow_mul (N k : ℕ) :
    (arnoldInvMatrixZMod N) ^ k * (arnoldMatrixZMod N) ^ k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (arnoldInvMatrixZMod N) ^ (k + 1) * (arnoldMatrixZMod N) ^ (k + 1)
        = (arnoldInvMatrixZMod N) ^ k *
            ((arnoldInvMatrixZMod N * arnoldMatrixZMod N) * (arnoldMatrixZMod N) ^ k) := by
          rw [pow_succ, pow_succ']
          simp only [Matrix.mul_assoc]
      _ = (arnoldInvMatrixZMod N) ^ k * (arnoldMatrixZMod N) ^ k := by
          rw [arnoldInvMatrixZMod_mul, Matrix.one_mul]
      _ = 1 := ih

/-- Every power of `arnoldInvMatrixZMod N` is symmetric. -/
theorem arnoldInvMatrixZMod_pow_transpose (N k : ℕ) :
    ((arnoldInvMatrixZMod N) ^ k)ᵀ = (arnoldInvMatrixZMod N) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.transpose_mul, ih, arnoldInvMatrixZMod_transpose, ← pow_succ', pow_succ]

/-- Every power of `arnoldMatrixZMod N` is symmetric. -/
theorem arnoldMatrixZMod_pow_transpose (N k : ℕ) :
    ((arnoldMatrixZMod N) ^ k)ᵀ = (arnoldMatrixZMod N) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.transpose_mul, ih, arnoldMatrixZMod_transpose, ← pow_succ', pow_succ]

end MatrixProperties

section PermutationAndLinearEquiv

/-- The Arnold Cat Map on the discrete `N × N` torus `ZMod N × ZMod N`, bundled as an
`Equiv.Perm` (Section 4.1(c), Equation (3); inverse Equation (11)). -/
def arnoldCatMap (N : ℕ) : Equiv.Perm (ZMod N × ZMod N) where
  toFun p := (p.1 + p.2, p.1 + 2 * p.2)
  invFun p := (2 * p.1 - p.2, -p.1 + p.2)
  left_inv p := by
    ext <;> dsimp <;> ring
  right_inv p := by
    ext <;> dsimp <;> ring

/-- Coordinate formula for the Arnold Cat Map (Equation (3)). -/
theorem arnoldCatMap_apply (N : ℕ) (p : ZMod N × ZMod N) :
    arnoldCatMap N p = (p.1 + p.2, p.1 + 2 * p.2) := by
  rfl

/-- Coordinate formula for the inverse Arnold Cat Map (Equation (11)). -/
theorem arnoldCatMap_symm_apply (N : ℕ) (p : ZMod N × ZMod N) :
    (arnoldCatMap N).symm p = (2 * p.1 - p.2, -p.1 + p.2) := by
  rfl

/-- Literal modulo-`N` integer coordinate formula for Equation (3) (Section 4.1(c)). -/
theorem arnoldCatMap_val (N : ℕ) [NeZero N] (x y : ZMod N) :
    (arnoldCatMap N (x, y)).1.val = (x.val + y.val) % N ∧
      (arnoldCatMap N (x, y)).2.val = (x.val + 2 * y.val) % N := by
  constructor
  · simp only [arnoldCatMap_apply, ZMod.val_add]
  · simp only [arnoldCatMap_apply]
    have h2 : (2 : ZMod N) = ((2 : ℕ) : ZMod N) := by norm_num
    rw [ZMod.val_add, h2, ZMod.val_mul, Nat.add_mod_mod, ZMod.val_natCast]
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

/-- The Arnold Cat Map bundled as a `ZMod N`-linear automorphism of `ZMod N × ZMod N`. -/
def arnoldCatLinearEquiv (N : ℕ) : (ZMod N × ZMod N) ≃ₗ[ZMod N] (ZMod N × ZMod N) where
  toFun := arnoldCatMap N
  invFun := (arnoldCatMap N).symm
  left_inv := (arnoldCatMap N).left_inv
  right_inv := (arnoldCatMap N).right_inv
  map_add' p q := by
    ext <;> simp only [arnoldCatMap_apply, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' c p := by
    ext <;> simp only [arnoldCatMap_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      RingHom.id_apply] <;> ring

/-- The Arnold Cat Map commutes with negation (`p ↦ -p`). -/
@[simp]
theorem arnoldCatMap_neg (N : ℕ) (p : ZMod N × ZMod N) :
    arnoldCatMap N (-p) = -(arnoldCatMap N p) := by
  ext <;> simp only [arnoldCatMap_apply, Prod.fst_neg, Prod.snd_neg] <;> ring

/-- The inverse Arnold Cat Map commutes with negation (`p ↦ -p`). -/
@[simp]
theorem arnoldCatMap_symm_neg (N : ℕ) (p : ZMod N × ZMod N) :
    (arnoldCatMap N).symm (-p) = -((arnoldCatMap N).symm p) := by
  ext <;> simp only [arnoldCatMap_symm_apply, Prod.fst_neg, Prod.snd_neg] <;> ring

/-- Every iterate of the Arnold Cat Map commutes with negation. -/
theorem arnoldCatMap_pow_neg (N k : ℕ) (p : ZMod N × ZMod N) :
    ((arnoldCatMap N) ^ k) (-p) = -(((arnoldCatMap N) ^ k) p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, arnoldCatMap_neg]
    rfl

/-- Every iterate of the inverse Arnold Cat Map commutes with negation. -/
theorem arnoldCatMap_symm_pow_neg (N k : ℕ) (p : ZMod N × ZMod N) :
    (((arnoldCatMap N).symm) ^ k) (-p) = -((((arnoldCatMap N).symm) ^ k) p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, arnoldCatMap_symm_neg]
    rfl

/-- Every iterate of the Arnold Cat Map fixes the origin `(0, 0)`. -/
@[simp]
theorem arnoldCatMap_pow_zero (N k : ℕ) : ((arnoldCatMap N) ^ k) (0, 0) = (0, 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    simp [arnoldCatMap_apply]

/-- **Unique Fixed Point Theorem**: for every grid dimension `N`, `(0, 0)` is the unique fixed
point of a single iteration of the Arnold Cat Map. -/
theorem arnoldCatMap_fixed_iff (N : ℕ) (p : ZMod N × ZMod N) :
    arnoldCatMap N p = p ↔ p = (0, 0) := by
  rcases p with ⟨x, y⟩
  constructor
  · intro h
    rw [arnoldCatMap_apply] at h
    have h1 : x + y = x := congr_arg Prod.fst h
    have h2 : x + 2 * y = y := congr_arg Prod.snd h
    have hy : y = 0 := by
      have := congr_arg (· - x) h1
      simpa using this
    have hx : x = 0 := by
      rw [hy] at h2
      simpa using h2
    exact Prod.ext hx hy
  · intro h
    rw [h]
    simp [arnoldCatMap_apply]

end PermutationAndLinearEquiv

section FibonacciPowers

/-- The `k`-th odd-indexed Fibonacci matrix `[[F_{2k+1}, F_{2k+2}], [F_{2k+2}, F_{2k+3}]]`. -/
def arnoldFibMatrix (k : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (Nat.fib (2 * k + 1) : ℤ)
    | 0, 1 => (Nat.fib (2 * k + 2) : ℤ)
    | 1, 0 => (Nat.fib (2 * k + 2) : ℤ)
    | 1, 1 => (Nat.fib (2 * k + 3) : ℤ)

/-- **Closed-Form Fibonacci Power Formula**: the `(k + 1)`-th power of the Arnold Cat Map matrix
is `[[F_{2k+1}, F_{2k+2}], [F_{2k+2}, F_{2k+3}]]`. -/
theorem arnoldMatrix_pow_succ (k : ℕ) : arnoldMatrix ^ (k + 1) = arnoldFibMatrix k := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [arnoldFibMatrix, arnoldMatrix, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, mul_one]
      have hfib : Nat.fib (2 * (k + 1) + 1) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, Nat.fib_add_two]
      exact_mod_cast hfib.symm
    · simp only [arnoldFibMatrix, arnoldMatrix, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, mul_one]
      have h1 : Nat.fib (2 * k + 3) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) :=
        Nat.fib_add_two
      have h2 : Nat.fib (2 * (k + 1) + 2) = Nat.fib (2 * k + 2) + Nat.fib (2 * k + 3) := by
        rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by omega, Nat.fib_add_two]
      omega
    · simp only [arnoldFibMatrix, arnoldMatrix, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, mul_one]
      have hfib : Nat.fib (2 * (k + 1) + 2) = Nat.fib (2 * k + 2) + Nat.fib (2 * k + 3) := by
        rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by omega, Nat.fib_add_two]
      exact_mod_cast hfib.symm
    · simp only [arnoldFibMatrix, arnoldMatrix, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, mul_one]
      have h1 : Nat.fib (2 * k + 4) = Nat.fib (2 * k + 2) + Nat.fib (2 * k + 3) :=
        Nat.fib_add_two
      have h2 : Nat.fib (2 * (k + 1) + 3) = Nat.fib (2 * k + 3) + Nat.fib (2 * k + 4) := by
        rw [show 2 * (k + 1) + 3 = (2 * k + 3) + 2 by omega, Nat.fib_add_two]
      omega

/-- Exact Fibonacci coordinate formula for `(k + 1)` iterations of the Arnold Cat Map modulo `N`. -/
theorem arnoldCatMap_pow_succ_apply (N k : ℕ) (p : ZMod N × ZMod N) :
    ((arnoldCatMap N) ^ (k + 1)) p =
      (Nat.fib (2 * k + 1) * p.1 + Nat.fib (2 * k + 2) * p.2,
       Nat.fib (2 * k + 2) * p.1 + Nat.fib (2 * k + 3) * p.2) := by
  induction k with
  | zero =>
    ext <;> simp [arnoldCatMap_apply, Nat.fib]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, arnoldCatMap_apply]
    have hfib3 : Nat.fib (2 * k + 3) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := by
      rw [show 2 * k + 3 = (2 * k + 1) + 2 by omega, Nat.fib_add_two]
    have h3 : Nat.fib (2 * (k + 1) + 1) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := by
      rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega, hfib3]
    have h4 : Nat.fib (2 * (k + 1) + 2) = Nat.fib (2 * k + 2) + Nat.fib (2 * k + 3) := by
      rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by omega, Nat.fib_add_two]
    have h5 : Nat.fib (2 * (k + 1) + 3) =
        Nat.fib (2 * k + 3) + Nat.fib (2 * (k + 1) + 2) := by
      rw [show 2 * (k + 1) + 3 = (2 * k + 3) + 2 by omega,
        show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by omega, Nat.fib_add_two]
    ext
    · simp only [h3, h4, hfib3, Nat.cast_add]
      ring
    · simp only [h5, h4, hfib3, Nat.cast_add]
      ring

end FibonacciPowers

section Periodicity

/-- **Poincaré Recurrence / Finite Periodicity**: for every `N ≥ 1`, the Arnold Cat Map on
`(ZMod N)²` has finite positive order `T > 0` with `(arnoldCatMap N) ^ T = 1`. -/
theorem arnoldCatMap_periodic (N : ℕ) [NeZero N] :
    ∃ T : ℕ, 0 < T ∧ (arnoldCatMap N) ^ T = 1 :=
  ⟨orderOf (arnoldCatMap N), (isOfFinOrder_of_finite (arnoldCatMap N)).orderOf_pos,
    pow_orderOf_eq_one (arnoldCatMap N)⟩

/-- For `N = 2`, the Arnold Cat Map has exact period `3`. -/
theorem arnoldCatMap_order_two : orderOf (arnoldCatMap 2) = 3 := by
  have hpow : (arnoldCatMap 2) ^ 3 = 1 := by
    ext p
    · rcases p with ⟨x, y⟩; fin_cases x <;> fin_cases y <;> decide
    · rcases p with ⟨x, y⟩; fin_cases x <;> fin_cases y <;> decide
  have hne1 : (arnoldCatMap 2) ^ 1 ≠ 1 := by
    intro h
    have h01 := congr_fun (congr_arg DFunLike.coe h) (1, 0)
    have hsnd := congr_arg Prod.snd h01
    revert hsnd
    decide
  have hdvd : orderOf (arnoldCatMap 2) ∣ 3 := orderOf_dvd_of_pow_eq_one hpow
  have hpos : 0 < orderOf (arnoldCatMap 2) :=
    (isOfFinOrder_of_finite (arnoldCatMap 2)).orderOf_pos
  have hne_one : orderOf (arnoldCatMap 2) ≠ 1 := by
    intro h1
    apply hne1
    rw [pow_one]
    exact orderOf_eq_one_iff.mp h1
  have hle : orderOf (arnoldCatMap 2) ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : orderOf (arnoldCatMap 2)
  · exact absurd rfl hne_one
  · norm_num at hdvd
  · rfl

/-- For `N = 3`, the Arnold Cat Map has exact period `4`. -/
theorem arnoldCatMap_order_three : orderOf (arnoldCatMap 3) = 4 := by
  have hpow : (arnoldCatMap 3) ^ 4 = 1 := by
    ext p
    · rcases p with ⟨x, y⟩; fin_cases x <;> fin_cases y <;> decide
    · rcases p with ⟨x, y⟩; fin_cases x <;> fin_cases y <;> decide
  have hne2 : (arnoldCatMap 3) ^ 2 ≠ 1 := by
    intro h
    have h01 := congr_fun (congr_arg DFunLike.coe h) (1, 0)
    have hfst := congr_arg Prod.fst h01
    revert hfst
    decide
  have hdvd : orderOf (arnoldCatMap 3) ∣ 4 := orderOf_dvd_of_pow_eq_one hpow
  have hpos : 0 < orderOf (arnoldCatMap 3) :=
    (isOfFinOrder_of_finite (arnoldCatMap 3)).orderOf_pos
  have hle : orderOf (arnoldCatMap 3) ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : orderOf (arnoldCatMap 3)
  · exfalso
    apply hne2
    have h1 : arnoldCatMap 3 = 1 := orderOf_eq_one_iff.mp h
    rw [h1, one_pow]
  · exfalso
    apply hne2
    rw [← h, pow_orderOf_eq_one]
  · norm_num at hdvd
  · rfl

/-- For `N = 4`, the Arnold Cat Map has exact period `3`. -/
theorem arnoldCatMap_order_four : orderOf (arnoldCatMap 4) = 3 := by
  have hpow : (arnoldCatMap 4) ^ 3 = 1 := by
    ext p
    · rcases p with ⟨x, y⟩; fin_cases x <;> fin_cases y <;> decide
    · rcases p with ⟨x, y⟩; fin_cases x <;> fin_cases y <;> decide
  have hne1 : (arnoldCatMap 4) ^ 1 ≠ 1 := by
    intro h
    have h01 := congr_fun (congr_arg DFunLike.coe h) (1, 0)
    have hsnd := congr_arg Prod.snd h01
    revert hsnd
    decide
  have hdvd : orderOf (arnoldCatMap 4) ∣ 3 := orderOf_dvd_of_pow_eq_one hpow
  have hpos : 0 < orderOf (arnoldCatMap 4) :=
    (isOfFinOrder_of_finite (arnoldCatMap 4)).orderOf_pos
  have hne_one : orderOf (arnoldCatMap 4) ≠ 1 := by
    intro h1
    apply hne1
    rw [pow_one]
    exact orderOf_eq_one_iff.mp h1
  have hle : orderOf (arnoldCatMap 4) ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : orderOf (arnoldCatMap 4)
  · exact absurd rfl hne_one
  · norm_num at hdvd
  · rfl

end Periodicity

section HyperbolicDynamics

/-- The expanding real eigenvalue `λ₊ = (3 + √5) / 2` of the Arnold Cat Map matrix. -/
noncomputable def arnoldEigenPlus : ℝ := (3 + Real.sqrt 5) / 2

/-- The contracting real eigenvalue `λ₋ = (3 - √5) / 2` of the Arnold Cat Map matrix. -/
noncomputable def arnoldEigenMinus : ℝ := (3 - Real.sqrt 5) / 2

/-- Trace relation `λ₊ + λ₋ = 3`. -/
theorem arnoldEigen_sum : arnoldEigenPlus + arnoldEigenMinus = 3 := by
  unfold arnoldEigenPlus arnoldEigenMinus
  ring

/-- Determinant (area-preservation) relation `λ₊ * λ₋ = 1`. -/
theorem arnoldEigen_mul : arnoldEigenPlus * arnoldEigenMinus = 1 := by
  unfold arnoldEigenPlus arnoldEigenMinus
  have hsq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  nlinarith

/-- The expanding eigenvalue strictly exceeds `1` (hyperbolic stretching). -/
theorem arnoldEigenPlus_gt_one : 1 < arnoldEigenPlus := by
  unfold arnoldEigenPlus
  have h5 : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- The contracting eigenvalue lies strictly in `(0, 1)`. -/
theorem arnoldEigenMinus_mem_Ioo : 0 < arnoldEigenMinus ∧ arnoldEigenMinus < 1 := by
  unfold arnoldEigenMinus
  have hlo : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> linarith

/-- Explicit expanding eigenvector `![1, (1 + √5) / 2]` for `arnoldEigenPlus`. -/
theorem arnoldMatrix_mulVec_eigenPlus :
    (arnoldMatrix.map (Int.cast : ℤ → ℝ)).mulVec ![1, (1 + Real.sqrt 5) / 2] =
      arnoldEigenPlus • ![1, (1 + Real.sqrt 5) / 2] := by
  have hsq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  ext i
  fin_cases i
  · change (arnoldMatrix.map (Int.cast : ℤ → ℝ)).mulVec ![1, (1 + Real.sqrt 5) / 2] 0 =
      (arnoldEigenPlus • ![1, (1 + Real.sqrt 5) / 2]) 0
    simp only [arnoldMatrix, arnoldEigenPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.map_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one]
    linarith
  · change (arnoldMatrix.map (Int.cast : ℤ → ℝ)).mulVec ![1, (1 + Real.sqrt 5) / 2] 1 =
      (arnoldEigenPlus • ![1, (1 + Real.sqrt 5) / 2]) 1
    simp only [arnoldMatrix, arnoldEigenPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.map_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_ofNat]
    nlinarith

/-- Explicit contracting eigenvector `![1, (1 - √5) / 2]` for `arnoldEigenMinus`. -/
theorem arnoldMatrix_mulVec_eigenMinus :
    (arnoldMatrix.map (Int.cast : ℤ → ℝ)).mulVec ![1, (1 - Real.sqrt 5) / 2] =
      arnoldEigenMinus • ![1, (1 - Real.sqrt 5) / 2] := by
  have hsq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  ext i
  fin_cases i
  · change (arnoldMatrix.map (Int.cast : ℤ → ℝ)).mulVec ![1, (1 - Real.sqrt 5) / 2] 0 =
      (arnoldEigenMinus • ![1, (1 - Real.sqrt 5) / 2]) 0
    simp only [arnoldMatrix, arnoldEigenMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.map_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one]
    linarith
  · change (arnoldMatrix.map (Int.cast : ℤ → ℝ)).mulVec ![1, (1 - Real.sqrt 5) / 2] 1 =
      (arnoldEigenMinus • ![1, (1 - Real.sqrt 5) / 2]) 1
    simp only [arnoldMatrix, arnoldEigenMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.map_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_ofNat]
    nlinarith

end HyperbolicDynamics

end Papers.arxiv_2601_20374
