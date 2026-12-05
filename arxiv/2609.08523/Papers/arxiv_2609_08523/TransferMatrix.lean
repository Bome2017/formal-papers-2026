module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidia Aceto, Pietro Antonio Grassi, Helmuth
   Robert Malonek, "Arithmetic triangular structures in the transfer-matrix of finite
   Kronig-Penney models", arXiv:2609.08523 (v1), https://arxiv.org/abs/2609.08523v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Sqrt

/-!
# Transfer-Matrix Recurrence and Chebyshev Closed Form for Finite Kronig–Penney Models

This module formalizes Section 2 of Aceto, Grassi, and Malonek (`arXiv:2609.08523v1`), establishing
the Cayley–Hamilton recurrence for the unit-cell transfer matrix `M` of a finite Kronig–Penney
chain, the second-order linear recurrence for its `(1, 1)` entry `M_{11}^{(n)}`, and the closed-form
Chebyshev polynomial and unified combinatorial single-sum representations of `M_{11}^{(N)}`.

## Main declarations

* `Papers.arxiv_2609_08523.transferMatrix` and
  `Papers.arxiv_2609_08523.transferMatrixField`: unit-cell `2 × 2` transfer matrix.
* `Papers.arxiv_2609_08523.transferMatrix_cayley_hamilton` and
  `Papers.arxiv_2609_08523.transferMatrix_pow_recurrence`: Cayley–Hamilton identity and
  second-order matrix power recurrence.
* `Papers.arxiv_2609_08523.transferMatrixEntry11` and
  `Papers.arxiv_2609_08523.transferMatrix_pow_zero_zero`: `(1, 1)` entry sequence and its
  identification with `(M ^ n) 0 0`.
* `Papers.arxiv_2609_08523.transferMatrixEntry11_chebyshev` and
  `Papers.arxiv_2609_08523.transferMatrixEntry11_unified_sum`: closed-form Chebyshev polynomial
  and unified single-sum formulas for `M_{11}^{(N)}`.

## Source correspondence

* `ams.tex` (`arXiv:2609.08523v1`), Section 2:
  Equations `\eqref{eq:matrice_M^N}`–`\eqref{eq:zn_chebyshev}` and Proposition 1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_08523

open Matrix Polynomial

/-! ### Unit-cell transfer matrix and Cayley–Hamilton recurrence -/

section UnitCell

variable {R : Type*} [CommRing R]

/-- The `2 × 2` unit-cell transfer matrix `[[α, -K], [Kinv, β]]` over a commutative ring `R`,
where `Kinv` is a two-sided inverse of `K`. -/
def transferMatrix (α β K Kinv : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => α
    | 0, 1 => -K
    | 1, 0 => Kinv
    | 1, 1 => β

@[simp]
theorem transferMatrix_zero_zero (α β K Kinv : R) :
    transferMatrix α β K Kinv 0 0 = α := rfl

@[simp]
theorem transferMatrix_zero_one (α β K Kinv : R) :
    transferMatrix α β K Kinv 0 1 = -K := rfl

@[simp]
theorem transferMatrix_one_zero (α β K Kinv : R) :
    transferMatrix α β K Kinv 1 0 = Kinv := rfl

@[simp]
theorem transferMatrix_one_one (α β K Kinv : R) :
    transferMatrix α β K Kinv 1 1 = β := rfl

/-- Trace of the unit-cell transfer matrix: `Tr(M) = α + β`. -/
@[simp]
theorem transferMatrix_trace (α β K Kinv : R) :
    (transferMatrix α β K Kinv).trace = α + β := by
  simp [Matrix.trace]

/-- Determinant of the unit-cell transfer matrix when `K * Kinv = 1`: `det(M) = α * β + 1`. -/
theorem transferMatrix_det {α β K Kinv : R} (hK : K * Kinv = 1) :
    (transferMatrix α β K Kinv).det = α * β + 1 := by
  rw [Matrix.det_fin_two]
  simp only [transferMatrix_zero_zero, transferMatrix_zero_one,
    transferMatrix_one_zero, transferMatrix_one_one, neg_mul, sub_neg_eq_add]
  rw [hK]

/-- Characteristic polynomial of the unit-cell transfer matrix over a nontrivial commutative ring:
`charpoly(M) = X ^ 2 - C (α + β) * X + C (α * β + 1)`. -/
theorem transferMatrix_charpoly [Nontrivial R] {α β K Kinv : R} (hK : K * Kinv = 1) :
    Matrix.charpoly (transferMatrix α β K Kinv) =
      Polynomial.X ^ 2 - Polynomial.C (α + β) * Polynomial.X + Polynomial.C (α * β + 1) := by
  rw [Matrix.charpoly_fin_two, transferMatrix_trace, transferMatrix_det hK]

/-- Cayley–Hamilton identity for the unit-cell transfer matrix:
`M ^ 2 - (α + β) • M + (α * β + 1) • 1 = 0`. -/
theorem transferMatrix_cayley_hamilton {α β K Kinv : R} (hK : K * Kinv = 1) :
    (transferMatrix α β K Kinv) ^ 2 - (α + β) • transferMatrix α β K Kinv +
      (α * β + 1) • (1 : Matrix (Fin 2) (Fin 2) R) = 0 := by
  nontriviality R
  have hch := Matrix.aeval_self_charpoly (transferMatrix α β K Kinv)
  rw [transferMatrix_charpoly hK, map_add, map_sub, map_pow, aeval_X, map_mul, aeval_C, aeval_X,
    aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul] at hch
  exact hch

/-- Second-order linear matrix recurrence for powers of the unit-cell transfer matrix:
`M ^ (n + 1) = (α + β) • M ^ n - (α * β + 1) • M ^ (n - 1)` for `n ≥ 1`. -/
theorem transferMatrix_pow_recurrence {α β K Kinv : R} (hK : K * Kinv = 1) {n : ℕ} (hn : 1 ≤ n) :
    (transferMatrix α β K Kinv) ^ (n + 1) =
      (α + β) • (transferMatrix α β K Kinv) ^ n -
        (α * β + 1) • (transferMatrix α β K Kinv) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left, add_comm 1 m]
  set M := transferMatrix α β K Kinv
  have hch := transferMatrix_cayley_hamilton (α := α) (β := β) hK
  have hmul : (M ^ 2 - (α + β) • M + (α * β + 1) • (1 : Matrix (Fin 2) (Fin 2) R)) * M ^ m = 0 := by
    rw [hch, zero_mul]
  rw [add_mul, sub_mul, ← pow_add, smul_mul_assoc, ← pow_succ', smul_mul_assoc, one_mul] at hmul
  have hexp : 2 + m = m + 1 + 1 := by omega
  rw [hexp] at hmul
  exact sub_eq_zero.mp (by
    calc
      M ^ (m + 1 + 1) - ((α + β) • M ^ (m + 1) - (α * β + 1) • M ^ m)
        = M ^ (m + 1 + 1) - (α + β) • M ^ (m + 1) + (α * β + 1) • M ^ m := by abel
      _ = 0 := hmul)

/-- Unit-cell transfer matrix over a field `F`: `[[α, -K], [K⁻¹, β]]`. -/
def transferMatrixField {F : Type*} [Field F] (α β K : F) : Matrix (Fin 2) (Fin 2) F :=
  transferMatrix α β K K⁻¹

/-- Determinant of `transferMatrixField α β K` for `K ≠ 0`: `det(M) = α * β + 1`. -/
theorem transferMatrixField_det {F : Type*} [Field F] {α β K : F} (hK : K ≠ 0) :
    (transferMatrixField α β K).det = α * β + 1 :=
  transferMatrix_det (mul_inv_cancel₀ hK)

end UnitCell

/-! ### Scalar recurrence for the `(1, 1)` entry `M_{11}^{(n)}` -/

section EntryRecurrence

variable {R : Type*} [CommRing R]

/-- The `(1, 1)` entry sequence `M_{11}^{(n)}` defined by the second-order linear recurrence
`M_{11}^{(0)} = 1`, `M_{11}^{(1)} = α`, and
`M_{11}^{(n+2)} = (α + β) M_{11}^{(n+1)} - (α β + 1) M_{11}^{(n)}`. -/
def transferMatrixEntry11 (α β : R) : ℕ → R
  | 0 => 1
  | 1 => α
  | n + 2 =>
    (α + β) * transferMatrixEntry11 α β (n + 1) - (α * β + 1) * transferMatrixEntry11 α β n

@[simp]
theorem transferMatrixEntry11_zero (α β : R) :
    transferMatrixEntry11 α β 0 = 1 := rfl

@[simp]
theorem transferMatrixEntry11_one (α β : R) :
    transferMatrixEntry11 α β 1 = α := rfl

@[simp]
theorem transferMatrixEntry11_add_two (α β : R) (n : ℕ) :
    transferMatrixEntry11 α β (n + 2) =
      (α + β) * transferMatrixEntry11 α β (n + 1) - (α * β + 1) * transferMatrixEntry11 α β n :=
  rfl

/-- Recurrence in shifted index form for `n ≥ 1`:
`M_{11}^{(n+1)} = (α + β) M_{11}^{(n)} - (α β + 1) M_{11}^{(n-1)}`. -/
theorem transferMatrixEntry11_succ_recurrence (α β : R) {n : ℕ} (hn : 1 ≤ n) :
    transferMatrixEntry11 α β (n + 1) =
      (α + β) * transferMatrixEntry11 α β n - (α * β + 1) * transferMatrixEntry11 α β (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left]
  have h1 : 1 + m + 1 = m + 2 := by omega
  have h2 : 1 + m = m + 1 := by omega
  rw [h1, h2, transferMatrixEntry11_add_two]

/-- The `(0, 0)` entry (i.e. `(1, 1)` entry in 1-based indexing) of `M ^ n` equals
`transferMatrixEntry11 α β n` for every `n : ℕ` whenever `K * Kinv = 1`. -/
theorem transferMatrix_pow_zero_zero {α β K Kinv : R} (hK : K * Kinv = 1) (n : ℕ) :
    ((transferMatrix α β K Kinv) ^ n) 0 0 = transferMatrixEntry11 α β n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · simp
    · have hrec := transferMatrix_pow_recurrence (α := α) (β := β) hK (n := m + 1) (by omega)
      rw [Nat.add_sub_cancel] at hrec
      have hentry := congrFun (congrFun hrec 0) 0
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hentry
      rw [hentry, ih (m + 1) (by omega), ih m (by omega), transferMatrixEntry11_add_two]

/-- Specialization of `transferMatrix_pow_zero_zero` to `transferMatrixField` over a field `F`. -/
theorem transferMatrixField_pow_zero_zero {F : Type*} [Field F] {α β K : F} (hK : K ≠ 0) (n : ℕ) :
    ((transferMatrixField α β K) ^ n) 0 0 = transferMatrixEntry11 α β n :=
  transferMatrix_pow_zero_zero (mul_inv_cancel₀ hK) n

end EntryRecurrence

/-! ### Chebyshev polynomial solution of the three-term recurrence -/

section ChebyshevForm

/-- Any sequence `z : ℕ → R` satisfying the canonical Chebyshev three-term recurrence
`z (n + 2) = 2 * x * z (n + 1) - z n` is uniquely determined by `z 0` and `z 1` via
`z n = z 0 * U_n(x) + (z 1 - 2 * x * z 0) * U_{n-1}(x)`. -/
theorem chebyshev_recurrence_eq {R : Type*} [CommRing R] (x : R) (z : ℕ → R)
    (hz : ∀ n : ℕ, z (n + 2) = 2 * x * z (n + 1) - z n) (n : ℕ) :
    z n = z 0 * (Polynomial.Chebyshev.U R (n : ℤ)).eval x +
      (z 1 - 2 * x * z 0) * (Polynomial.Chebyshev.U R ((n : ℤ) - 1)).eval x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp [Polynomial.Chebyshev.U_zero, Polynomial.Chebyshev.U_neg_one]
    · simp [Polynomial.Chebyshev.U_one, Polynomial.Chebyshev.U_zero]
      ring
    · have hm2 : m + 1 + 1 = m + 2 := rfl
      rw [hm2, hz m, ih (m + 1) (by omega), ih m (by omega)]
      have hU1 := Polynomial.Chebyshev.U_add_two (R := R) (m : ℤ)
      have hU2 := Polynomial.Chebyshev.U_add_one (R := R) (m : ℤ)
      have hev1 := congrArg (fun p : R[X] ↦ p.eval x) hU1
      have hev2 := congrArg (fun p : R[X] ↦ p.eval x) hU2
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hev1 hev2
      have hi1 : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := by push_cast; ring
      have hi2 : ((m + 2 : ℕ) : ℤ) - 1 = (m : ℤ) + 1 := by push_cast; ring
      have hi3 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
      have hi4 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
      rw [hi2, hi1, hi4, hi3, hev1, hev2]
      ring

/-- Rescaled Chebyshev representation for any square root `w` of `α * β + 1` in a field `F`
of characteristic `≠ 2` with `w ≠ 0` and `x = (α + β) / (2 * w)`:
`M_{11}^{(n)} = w ^ n * (U_n(x) - (β / w) * U_{n-1}(x))`. -/
theorem rescaled_transferMatrixEntry11_eq {F : Type*} [Field F] [NeZero (2 : F)] {α β w : F}
    (hw0 : w ≠ 0) (hw : w ^ 2 = α * β + 1) (n : ℕ) :
    let x := (α + β) / (2 * w)
    transferMatrixEntry11 α β n =
      w ^ n * ((Polynomial.Chebyshev.U F (n : ℤ)).eval x -
        (β / w) * (Polynomial.Chebyshev.U F ((n : ℤ) - 1)).eval x) := by
  intro x
  let z : ℕ → F := fun k ↦ transferMatrixEntry11 α β k / w ^ k
  have h2 : (2 : F) ≠ 0 := NeZero.ne 2
  have hrec : ∀ k : ℕ, z (k + 2) = 2 * x * z (k + 1) - z k := by
    intro k
    dsimp only [z, x]
    rw [transferMatrixEntry11_add_two]
    have hw1 : w ^ (k + 1) ≠ 0 := pow_ne_zero _ hw0
    have hw2 : w ^ (k + 2) ≠ 0 := pow_ne_zero _ hw0
    have hwk : w ^ k ≠ 0 := pow_ne_zero _ hw0
    field_simp [h2, hw0, hw1, hw2, hwk]
    rw [← hw]
    ring
  have hsol := chebyshev_recurrence_eq x z hrec n
  have hz0 : z 0 = 1 := by simp [z]
  have hz1 : z 1 = α / w := by simp [z]
  have hc2 : z 1 - 2 * x * z 0 = -(β / w) := by
    rw [hz0, hz1]
    dsimp only [x]
    field_simp [h2, hw0]
    ring
  rw [hc2, hz0, one_mul, neg_mul, ← sub_eq_add_neg] at hsol
  dsimp only [z] at hsol
  exact ((div_eq_iff (pow_ne_zero n hw0)).mp hsol).trans (mul_comm _ _)

/-- Closed-form Chebyshev representation of `M_{11}^{(N)}` (Proposition 1, first part, extended
to all `N : ℕ`): for `α, β ∈ ℂ` with `α * β + 1 ≠ 0`, setting `w = Complex.sqrt (α * β + 1)` and
`x = (α + β) / (2 * w)`,
`M_{11}^{(N)} = w ^ N * ((α / w) * U_{N-1}(x) - U_{N-2}(x))`. -/
theorem transferMatrixEntry11_chebyshev {α β : ℂ} (hdet : α * β + 1 ≠ 0) (N : ℕ) :
    let w := Complex.sqrt (α * β + 1)
    let x := (α + β) / (2 * w)
    transferMatrixEntry11 α β N =
      w ^ N * ((α / w) * (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval x -
        (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 2)).eval x) := by
  intro w x
  have hw2 : w ^ 2 = α * β + 1 := Complex.sq_sqrt (α * β + 1)
  have hw0 : w ≠ 0 := by
    intro h
    apply hdet
    rw [← hw2, h]
    norm_num
  have hres := rescaled_transferMatrixEntry11_eq (α := α) (β := β) hw0 hw2 N
  dsimp only at hres
  rw [hres]
  have hU := Polynomial.Chebyshev.U_eq (R := ℂ) (N : ℤ)
  have hev := congrArg (fun p : ℂ[X] ↦ p.eval x) hU
  simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hev
  rw [hev]
  congr 1
  dsimp only [x]
  field_simp [hw0]
  ring

/-- Direct Chebyshev formula for `(M ^ N) 0 0` on the complex transfer matrix `M` with `K ≠ 0`
and `α * β + 1 ≠ 0`. -/
theorem transferMatrixField_pow_zero_zero_chebyshev {α β K : ℂ} (hK : K ≠ 0)
    (hdet : α * β + 1 ≠ 0) (N : ℕ) :
    let w := Complex.sqrt (α * β + 1)
    let x := (α + β) / (2 * w)
    ((transferMatrixField α β K) ^ N) 0 0 =
      w ^ N * ((α / w) * (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 1)).eval x -
        (Polynomial.Chebyshev.U ℂ ((N : ℤ) - 2)).eval x) := by
  rw [transferMatrixField_pow_zero_zero hK]
  exact transferMatrixEntry11_chebyshev hdet N

end ChebyshevForm

/-! ### Explicit binomial expansion of `U_m(x)` and unified single sum for `M_{11}^{(N)}` -/

section UnifiedSum

/-- Explicit binomial polynomial expansion of Chebyshev polynomials of the second kind:
`U_m(x) = ∑ j ∈ range (m / 2 + 1), (-1)^j * C(m - j, j) * (2 x)^(m - 2 j)`. -/
theorem chebyshevU_eval_eq_sum {R : Type*} [CommRing R] (m : ℕ) (x : R) :
    (Polynomial.Chebyshev.U R (m : ℤ)).eval x =
      ∑ j ∈ Finset.range (m / 2 + 1),
        (-1 : R) ^ j * (((m - j).choose j : ℕ) : R) * (2 * x) ^ (m - 2 * j) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · simp [Polynomial.Chebyshev.U_zero]
    · simp [Polynomial.Chebyshev.U_one]
    · have hk2 : k + 1 + 1 = k + 2 := rfl
      rw [hk2]
      have hU := Polynomial.Chebyshev.U_add_two (R := R) (k : ℤ)
      have hev := congrArg (fun p : R[X] ↦ p.eval x) hU
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hev
      have hi2 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      have hi1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [hi2, hev, ← hi1, ih (k + 1) (by omega), ih k (by omega)]
      have hdiv2 : (k + 2) / 2 + 1 = k / 2 + 2 := by omega
      conv_rhs =>
        rw [hdiv2, Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, mul_one]
      have hshift :
          ∑ j ∈ Finset.range (k / 2 + 1),
            (-1 : R) ^ (j + 1) * (((k + 2 - (j + 1)).choose (j + 1) : ℕ) : R) *
              (2 * x) ^ (k + 2 - 2 * (j + 1)) =
          ∑ j ∈ Finset.range (k / 2 + 1),
            ((-1 : R) ^ (j + 1) * (((k + 1 - (j + 1)).choose (j + 1) : ℕ) : R) *
                (2 * x) ^ (k + 2 - 2 * (j + 1)) -
              (-1 : R) ^ j * (((k - j).choose j : ℕ) : R) * (2 * x) ^ (k - 2 * j)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hjk2 : 2 * j ≤ k := by omega
        have hpas : (k + 2 - (j + 1)).choose (j + 1) =
            (k + 1 - (j + 1)).choose (j + 1) + (k - j).choose j := by
          have heq1 : k + 2 - (j + 1) = (k - j) + 1 := by omega
          have heq2 : k + 1 - (j + 1) = k - j := by omega
          rw [heq1, heq2, Nat.choose_succ_succ, add_comm]
        have hexp : k + 2 - 2 * (j + 1) = k - 2 * j := by omega
        rw [hpas, hexp, Nat.cast_add, pow_succ]
        ring
      rw [hshift, Finset.sum_sub_distrib, sub_add_eq_add_sub]
      congr 1
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have hnorm : ∀ n : ℕ, n + n = 2 * n := fun n ↦ by omega
        simp only [hnorm]
        have hd1 : (2 * r + 1) / 2 + 1 = r + 1 := by omega
        have hd0 : (2 * r) / 2 + 1 = r + 1 := by omega
        rw [hd1, hd0, Finset.mul_sum, Finset.sum_range_succ']
        simp only [Nat.mul_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero,
          one_mul, mul_one]
        have hzero : (-1 : R) ^ (r + 1) * (((2 * r + 1 - (r + 1)).choose (r + 1) : ℕ) : R) *
            (2 * x) ^ (2 * r + 2 - 2 * (r + 1)) = 0 := by
          have hch : (2 * r + 1 - (r + 1)).choose (r + 1) = 0 :=
            Nat.choose_eq_zero_of_lt (by omega)
          simp only [hch, Nat.cast_zero, mul_zero, zero_mul]
        have hsplit : ∑ j ∈ Finset.range (r + 1),
            (-1 : R) ^ (j + 1) * (((2 * r + 1 - (j + 1)).choose (j + 1) : ℕ) : R) *
              (2 * x) ^ (2 * r + 2 - 2 * (j + 1)) =
          ∑ j ∈ Finset.range r,
            (-1 : R) ^ (j + 1) * (((2 * r + 1 - (j + 1)).choose (j + 1) : ℕ) : R) *
              (2 * x) ^ (2 * r + 2 - 2 * (j + 1)) := by
          rw [Finset.sum_range_succ, hzero, add_zero]
        rw [hsplit]
        have heq1 : (2 * x) ^ (2 * r + 2) = 2 * x * (2 * x) ^ (2 * r + 1) := by rw [← pow_succ']
        rw [heq1]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjr : j < r := Finset.mem_range.mp hj
        have hexp : 2 * r + 2 - 2 * (j + 1) = (2 * r + 1 - 2 * (j + 1)) + 1 := by omega
        rw [hexp, pow_succ']
        ring
      · have hnorm3 : 2 * r + 1 + 2 = 2 * r + 3 := by omega
        have hnorm2 : 2 * r + 1 + 1 = 2 * r + 2 := by omega
        rw [hnorm3, hnorm2]
        have hd1 : (2 * r + 2) / 2 + 1 = r + 2 := by omega
        have hd0 : (2 * r + 1) / 2 + 1 = r + 1 := by omega
        rw [hd1, hd0, Finset.mul_sum, Finset.sum_range_succ']
        simp only [Nat.mul_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero,
          one_mul, mul_one]
        have heq1 : (2 * x) ^ (2 * r + 3) = 2 * x * (2 * x) ^ (2 * r + 2) := by
          rw [← pow_succ']
        rw [heq1]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjr : j < r + 1 := Finset.mem_range.mp hj
        have hexp : 2 * r + 3 - 2 * (j + 1) = (2 * r + 2 - 2 * (j + 1)) + 1 := by omega
        rw [hexp, pow_succ']
        ring

private def unifiedTerm {R : Type*} [CommRing R] (α β : R) (N n : ℕ) : R :=
  (-1 : R) ^ n * (α * β + 1) ^ n *
    (α * (((N - 1 - n).choose n : ℕ) : R) * (α + β) ^ (N - 1 - 2 * n) +
      (if n = 0 then (0 : R) else (((N - 1 - n).choose (n - 1) : ℕ) : R)) *
        (α + β) ^ (N - 2 * n))

private lemma unifiedTerm_zero {R : Type*} [CommRing R] (α β : R) (N : ℕ) :
    unifiedTerm α β N 0 = α * (α + β) ^ (N - 1) := by
  simp [unifiedTerm]

private lemma unifiedTerm_recurrence {R : Type*} [CommRing R] (α β : R) {N : ℕ} (hN : 2 ≤ N)
    (n : ℕ) :
    unifiedTerm α β (N + 2) (n + 1) =
      (α + β) * unifiedTerm α β (N + 1) (n + 1) - (α * β + 1) * unifiedTerm α β N n := by
  dsimp only [unifiedTerm]
  have hne : (n + 1 = 0) = False := by simp
  simp only [hne, ite_false]
  have hsub1 : N + 2 - 1 - (n + 1) = N - n := by omega
  have hsub2 : N + 1 - 1 - (n + 1) = N - 1 - n := by omega
  have hsub3 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  rw [hsub1, hsub2, hsub3]
  have hc1 : (N - n).choose (n + 1) =
      (N - 1 - n).choose (n + 1) + (N - 1 - n).choose n := by
    by_cases hle : n + 1 ≤ N
    · have e1 : N - n = (N - 1 - n) + 1 := by omega
      rw [e1, Nat.choose_succ_succ, add_comm]
    · have z1 : (N - n).choose (n + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have z2 : (N - 1 - n).choose (n + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have z3 : (N - 1 - n).choose n = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [z1, z2, z3]
  have hc2 : (N - n).choose n =
      (N - 1 - n).choose n + (if n = 0 then 0 else (N - 1 - n).choose (n - 1)) := by
    rcases n with _ | n'
    · simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      by_cases hle : n' + 2 ≤ N
      · have e1 : N - (n' + 1) = (N - 1 - (n' + 1)) + 1 := by omega
        rw [e1, Nat.choose_succ_succ, add_comm]
      · have z1 : (N - (n' + 1)).choose (n' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have z2 : (N - 1 - (n' + 1)).choose (n' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have z3 : (N - 1 - (n' + 1)).choose n' = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [z1, z2, z3]
  rw [hc1, hc2, Nat.cast_add, Nat.cast_add]
  simp only [apply_ite Nat.cast, Nat.cast_zero]
  by_cases h22 : 2 * n + 2 ≤ N
  · have e1 : N + 2 - 1 - 2 * (n + 1) = (N - 2 - 2 * n) + 1 := by omega
    have e2 : N + 2 - 2 * (n + 1) = (N - 2 - 2 * n) + 2 := by omega
    have e3 : N + 1 - 1 - 2 * (n + 1) = N - 2 - 2 * n := by omega
    have e4 : N + 1 - 2 * (n + 1) = (N - 2 - 2 * n) + 1 := by omega
    have e5 : N - 1 - 2 * n = (N - 2 - 2 * n) + 1 := by omega
    have e6 : N - 2 * n = (N - 2 - 2 * n) + 2 := by omega
    rw [e1, e2, e3, e4, e5, e6, pow_succ', pow_succ']
    rcases n with _ | n' <;> simp <;> ring
  · by_cases h21 : N = 2 * n + 1
    · subst h21
      have z1 : (2 * n + 1 - 1 - n).choose (n + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have e1 : 2 * n + 1 + 2 - 2 * (n + 1) = 1 := by omega
      have e2 : 2 * n + 1 - 2 * n = 1 := by omega
      have e3 : 2 * n + 1 + 1 - 2 * (n + 1) = 0 := by omega
      have e4 : 2 * n + 1 - 1 - 2 * n = 0 := by omega
      have e5 : 2 * n + 1 + 2 - 1 - 2 * (n + 1) = 0 := by omega
      have e6 : 2 * n + 1 + 1 - 1 - 2 * (n + 1) = 0 := by omega
      rw [z1, Nat.cast_zero, e1, e2, e3, e4, e5, e6, pow_one, pow_zero]
      ring
    · by_cases h20 : N = 2 * n
      · subst h20
        have z1 : (2 * n - 1 - n).choose (n + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have z2 : (2 * n - 1 - n).choose n = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have e1 : 2 * n + 2 - 2 * (n + 1) = 0 := by omega
        have e2 : 2 * n + 1 - 2 * (n + 1) = 0 := by omega
        have e3 : 2 * n - 2 * n = 0 := by omega
        rw [z1, z2, Nat.cast_zero, e1, e2, e3, pow_zero]
        rcases n with _ | n' <;> simp; ring
      · rcases n with _ | n'
        · omega
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
          have z1 : (N - 1 - (n' + 1)).choose (n' + 1 + 1) = 0 :=
            Nat.choose_eq_zero_of_lt (by omega)
          have z2 : (N - 1 - (n' + 1)).choose (n' + 1) = 0 :=
            Nat.choose_eq_zero_of_lt (by omega)
          have z3 : (N - 1 - (n' + 1)).choose n' = 0 :=
            Nat.choose_eq_zero_of_lt (by omega)
          rw [z1, z2, z3]
          simp

/-- Unified combinatorial single-sum representation of `M_{11}^{(N)}` (Proposition 1, second part):
for any `N ≥ 2` over a commutative ring `R`,
`M_{11}^{(N)} = ∑ n=0^{⌊N/2⌋} (-1)^n (α β + 1)^n [ α C(N-1-n, n) (α+β)^{N-1-2n} +`
`C(N-1-n, n-1) (α+β)^{N-2n} ]`, with the convention `C(N - 1, -1) = 0` at `n = 0`. -/
theorem transferMatrixEntry11_unified_sum {R : Type*} [CommRing R] (α β : R) {N : ℕ} (hN : 2 ≤ N) :
    transferMatrixEntry11 α β N =
      ∑ n ∈ Finset.range (N / 2 + 1),
        (-1 : R) ^ n * (α * β + 1) ^ n *
          (α * (((N - 1 - n).choose n : ℕ) : R) * (α + β) ^ (N - 1 - 2 * n) +
            (if n = 0 then (0 : R) else (((N - 1 - n).choose (n - 1) : ℕ) : R)) *
              (α + β) ^ (N - 2 * n)) := by
  change transferMatrixEntry11 α β N = ∑ n ∈ Finset.range (N / 2 + 1), unifiedTerm α β N n
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases N with _ | _ | _ | _ | m
    · omega
    · omega
    · simp [transferMatrixEntry11, unifiedTerm, Finset.sum_range_succ]
      ring
    · simp [transferMatrixEntry11, unifiedTerm, Finset.sum_range_succ]
      ring
    · have hm4 : m + 1 + 1 + 1 + 1 = m + 4 := rfl
      rw [hm4, transferMatrixEntry11_add_two, ih (m + 3) (by omega) (by omega),
        ih (m + 2) (by omega) (by omega)]
      have hd4 : (m + 4) / 2 + 1 = ((m + 2) / 2 + 1) + 1 := by omega
      have hd3 : (m + 3) / 2 + 1 = ((m + 1) / 2 + 1) + 1 := by omega
      conv_rhs => rw [hd4, Finset.sum_range_succ', unifiedTerm_zero α β (m + 4)]
      conv_lhs =>
        arg 1
        arg 2
        rw [hd3, Finset.sum_range_succ', unifiedTerm_zero α β (m + 3)]
      have hrecSum :
          ∑ x ∈ Finset.range ((m + 2) / 2 + 1), unifiedTerm α β (m + 4) (x + 1) =
          (α + β) * ∑ x ∈ Finset.range ((m + 1) / 2 + 1), unifiedTerm α β (m + 3) (x + 1) -
            (α * β + 1) * ∑ x ∈ Finset.range ((m + 2) / 2 + 1), unifiedTerm α β (m + 2) x := by
        have h1 : ∑ x ∈ Finset.range ((m + 2) / 2 + 1), unifiedTerm α β (m + 4) (x + 1) =
            ∑ x ∈ Finset.range ((m + 2) / 2 + 1),
              ((α + β) * unifiedTerm α β (m + 3) (x + 1) -
                (α * β + 1) * unifiedTerm α β (m + 2) x) :=
          Finset.sum_congr rfl fun x _ ↦ unifiedTerm_recurrence α β (by omega) x
        rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        congr 2
        rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · have hnorm : ∀ k : ℕ, k + k = 2 * k := fun k ↦ by omega
          simp only [hnorm]
          have e1 : (2 * r + 2) / 2 + 1 = r + 2 := by omega
          have e2 : (2 * r + 1) / 2 + 1 = r + 1 := by omega
          rw [e1, e2, Finset.sum_range_succ]
          have hzero : unifiedTerm α β (2 * r + 3) (r + 1 + 1) = 0 := by
            dsimp only [unifiedTerm]
            have z1 : (2 * r + 3 - 1 - (r + 1 + 1)).choose (r + 1 + 1) = 0 :=
              Nat.choose_eq_zero_of_lt (by omega)
            have z2 : (2 * r + 3 - 1 - (r + 1 + 1)).choose (r + 1 + 1 - 1) = 0 :=
              Nat.choose_eq_zero_of_lt (by omega)
            rw [z1, z2]
            simp
          rw [hzero, add_zero]
        · have e1 : (2 * r + 1 + 2) / 2 + 1 = r + 2 := by omega
          have e2 : (2 * r + 1 + 1) / 2 + 1 = r + 2 := by omega
          rw [e1, e2]
      rw [hrecSum]
      have hexp : m + 4 - 1 = (m + 3 - 1) + 1 := by omega
      rw [hexp, pow_succ']
      ring

end UnifiedSum

end Papers.arxiv_2609_08523
