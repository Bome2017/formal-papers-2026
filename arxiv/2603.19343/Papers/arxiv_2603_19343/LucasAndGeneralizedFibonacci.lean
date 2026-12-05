module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Mantovanelli, "Quadratic Reduction
   and Classical Multiple-Index Fibonacci-Lucas Identities", arXiv:2603.19343 (v2),
   https://arxiv.org/abs/2603.19343. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import PaperLib.Data.Nat.Zeckendorf
public import Papers.arxiv_2603_19343.FibonacciIdentity

import Mathlib.Data.Int.Cast.Lemmas

/-!
# Multiple-Index Lucas and Generalized Fibonacci Identities

This module formalizes Section 5.2 ("Lucas numbers": `eq:Lcompact`, `eq:Lexpanded`) and
Section 5.3 ("Generalized Fibonacci sequences": `eq:Grec`, `eq:Gcompact`, `eq:Gexpanded`) of
Marco Mantovanelli's paper *Quadratic Reduction and Classical Multiple-Index Fibonacci--Lucas
Identities* (`arXiv:2603.19343v2`).

## Main definitions

* `Papers.«arxiv-2603.19343».genFib`: generalized Fibonacci sequence `G : ℕ → R` over an additive
  structure `[Add R]` with initial terms `g₀`, `g₁` and recurrence `G (r + 2) = G (r + 1) + G r`.
* `Papers.«arxiv-2603.19343».genFibFunctional`: the `R`-linear functional
  `λ_G : Matrix (Fin 2) (Fin 2) R →ₗ[R] R` sending `X ↦ g₁ * X 0 1 + g₀ * X 1 1`.

## Main results

1. `Papers.«arxiv-2603.19343».lucas_mul_eq_lucasV`,
   `Papers.«arxiv-2603.19343».lucas_mul_eq_dickson_one`,
   `Papers.«arxiv-2603.19343».vorobtsov_lucas_identity`, and
   `Papers.«arxiv-2603.19343».vorobtsov_lucas_identity_field`:
   Section 5.2 (`eq:Lcompact`, `eq:Lexpanded`), taking traces in `A ^ (n * m) = (A ^ n) ^ m` for
   `A = Matrix.fibonacciMatrix` yields `L_{n * m} = Q_m(L_n, (-1) ^ n)`, the first-kind Dickson
   polynomial identity, and Vorobtsov's Theorem 2 binomial expansion over `ℤ` and over any
   characteristic-zero field `K`.
2. `Papers.«arxiv-2603.19343».isSolution_orderTwo_one_neg_one_iff`,
   `Papers.«arxiv-2603.19343».genFib_eq_mul_fib_add`,
   `Papers.«arxiv-2603.19343».genFibFunctional_one`, and
   `Papers.«arxiv-2603.19343».genFibFunctional_map_fibonacciMatrix_pow`:
   Section 5.3 (`eq:Grec`), characterization of solutions to `G (r + 1) = G r + G (r - 1)`,
   the Fibonacci-basis representation `G r = G 1 * F_r + G 0 * F_{r - 1}`, and evaluation of
   `genFibFunctional` on powers of `Matrix.fibonacciMatrix` cast into `R`.
3. `Papers.«arxiv-2603.19343».genFib_mul_eq_lucasU`,
   `Papers.«arxiv-2603.19343».vorobtsov_genFib_identity`,
   `Papers.«arxiv-2603.19343».genFib_mul_eq_lucasU_genFib`, and
   `Papers.«arxiv-2603.19343».vorobtsov_genFib_identity_genFib`:
   Section 5.3 (`eq:Gcompact`, `eq:Gexpanded`), applying `matrix_fin_two_linearMap_pow` to
   `genFibFunctional (G 0) (G 1)` gives `G_{n * m} = G_n * P_m(L_n, (-1)^n) - (-1)^n * G_0 *
   P_{m - 1}(L_n, (-1)^n)` and Vorobtsov's Theorem 3 two-sum binomial formula over any
   commutative ring `R`.

## Source correspondence

* `main.tex` (`arXiv:2603.19343v2`):
  * Section 5.2 ("Lucas numbers", `eq:Lcompact`, `eq:Lexpanded`, lines 368–386):
    `lucas_mul_eq_lucasV`, `lucas_mul_eq_dickson_one`, `vorobtsov_lucas_identity`,
    `vorobtsov_lucas_identity_field`.
  * Section 5.3 ("Generalized Fibonacci sequences", `eq:Grec`, `eq:Gcompact`, `eq:Gexpanded`,
    lines 388–426):
    `genFib`, `genFib_zero`, `genFib_one`, `genFib_add_two`,
    `isSolution_orderTwo_one_neg_one_iff`, `genFib_eq_mul_fib_add`, `genFibFunctional`,
    `genFibFunctional_apply`, `genFibFunctional_one`,
    `genFibFunctional_map_fibonacciMatrix_pow`, `genFib_mul_eq_lucasU`,
    `vorobtsov_genFib_identity`, `genFib_mul_eq_lucasU_genFib`,
    `vorobtsov_genFib_identity_genFib`.
-/

public section

namespace Papers.arxiv_2603_19343

open LinearRecurrence Finset

section LucasNumbers

/-- Compact Lucas-sequence formulation (`eq:Lcompact`, `main.tex`, lines 370–375) of
multiple-index Lucas numbers: taking traces in `A ^ (n * m) = (A ^ n) ^ m` for
`A = Matrix.fibonacciMatrix` yields `L_{n * m} = Q_m(L_n, (-1) ^ n)` for all `n, m : ℕ`. -/
theorem lucas_mul_eq_lucasV (n m : ℕ) :
    (Nat.lucas (n * m) : ℤ) = lucasV (Nat.lucas n : ℤ) ((-1 : ℤ) ^ n) m := by
  rw [← trace_fibonacciMatrix_pow (n * m), pow_mul, trace_matrix_fin_two_pow,
    trace_fibonacciMatrix_pow, det_fibonacciMatrix_pow]

/-- Classical first-kind Dickson polynomial identity (`main.tex`, lines 384–386) for
multiple-index Lucas numbers:
`(Nat.lucas (n * m) : ℤ) = (Polynomial.dickson 1 ((-1 : ℤ) ^ n) m).eval (Nat.lucas n : ℤ)`. -/
theorem lucas_mul_eq_dickson_one (n m : ℕ) :
    (Nat.lucas (n * m) : ℤ) =
      (Polynomial.dickson 1 ((-1 : ℤ) ^ n) m).eval (Nat.lucas n : ℤ) := by
  rw [lucas_mul_eq_lucasV, lucasV_eq_dickson_one]

/-- Multiple-index Lucas binomial identity (`eq:Lexpanded`, `main.tex`, lines 376–386;
Vorobtsov 2026, Theorem 2) over `ℤ`, using the exact integer quotients
`(m * (m - i).choose i) / (m - i)`: for all `n : ℕ` and `m ≥ 1`,
`L_{n * m} = ∑ i ∈ range (m / 2 + 1), (m * choose (m - i) i / (m - i)) * ...`. -/
theorem vorobtsov_lucas_identity (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (Nat.lucas (n * m) : ℤ) =
      ∑ i ∈ range (m / 2 + 1),
        (((m * (m - i).choose i) / (m - i) : ℕ) : ℤ) * (Nat.lucas n : ℤ) ^ (m - 2 * i) *
          (-1 : ℤ) ^ (i * (n + 1)) := by
  rw [lucas_mul_eq_lucasV, lucasV_eq_sum_of_one_le _ _ hm]
  refine sum_congr rfl fun i _ ↦ ?_
  have hneg : -((-1 : ℤ) ^ n) = (-1 : ℤ) ^ (n + 1) := by
    rw [pow_succ']
    ring
  rw [hneg, ← pow_mul, mul_comm (n + 1) i]

/-- Characteristic-zero field formulation of the multiple-index Lucas binomial identity
(`eq:Lexpanded`, `main.tex`, lines 376–386; Vorobtsov 2026, Theorem 2): over any field `K` with
`[CharZero K]`, for all `n : ℕ` and `m ≥ 1`,
`L_{n * m} = ∑ i ∈ range (m / 2 + 1), (m / (m - i)) * choose (m - i) i * ...`. -/
theorem vorobtsov_lucas_identity_field {K : Type*} [Field K] [CharZero K] (n : ℕ) {m : ℕ}
    (hm : 1 ≤ m) :
    (Nat.lucas (n * m) : K) =
      ∑ i ∈ range (m / 2 + 1),
        ((m : K) / (m - i : K)) * ((m - i).choose i : K) * (Nat.lucas n : K) ^ (m - 2 * i) *
          (-1 : K) ^ (i * (n + 1)) := by
  have h := congr_arg (Int.castRingHom K) (lucas_mul_eq_lucasV n m)
  rw [map_lucasV] at h
  simp only [eq_intCast, Int.cast_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one] at h
  rw [h, lucasV_eq_sum_field_of_one_le _ _ hm]
  refine sum_congr rfl fun i _ ↦ ?_
  have hneg : -((-1 : K) ^ n) = (-1 : K) ^ (n + 1) := by
    rw [pow_succ']
    ring
  rw [hneg, ← pow_mul, mul_comm (n + 1) i]

end LucasNumbers

section GeneralizedFibonacci

/-- Generalized Fibonacci sequence `genFib g₀ g₁ : ℕ → R` over an additive type `[Add R]`,
defined by `G 0 = g₀`, `G 1 = g₁`, and `G (r + 2) = G (r + 1) + G r` (`eq:Grec`, `main.tex`,
lines 390–396). -/
def genFib {R : Type*} [Add R] (g₀ g₁ : R) : ℕ → R
  | 0 => g₀
  | 1 => g₁
  | r + 2 => genFib g₀ g₁ (r + 1) + genFib g₀ g₁ r

/-- Base value `genFib g₀ g₁ 0 = g₀`. -/
@[simp]
theorem genFib_zero {R : Type*} [Add R] (g₀ g₁ : R) : genFib g₀ g₁ 0 = g₀ := by
  rfl

/-- Base value `genFib g₀ g₁ 1 = g₁`. -/
@[simp]
theorem genFib_one {R : Type*} [Add R] (g₀ g₁ : R) : genFib g₀ g₁ 1 = g₁ := by
  rfl

/-- Second-order Fibonacci recurrence
`genFib g₀ g₁ (r + 2) = genFib g₀ g₁ (r + 1) + genFib g₀ g₁ r`. -/
@[simp]
theorem genFib_add_two {R : Type*} [Add R] (g₀ g₁ : R) (r : ℕ) :
    genFib g₀ g₁ (r + 2) = genFib g₀ g₁ (r + 1) + genFib g₀ g₁ r := by
  rfl

private lemma genFib_rec {R : Type*} [Add R] (g₀ g₁ : R) (r : ℕ) (hr : 1 ≤ r) :
    genFib g₀ g₁ (r + 1) = genFib g₀ g₁ r + genFib g₀ g₁ (r - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  simp

/-- Over any commutative ring `R`, a sequence `G : ℕ → R` solves `orderTwo (1 : R) (-1)` if and
only if `G (r + 1) = G r + G (r - 1)` for all `r ≥ 1` (`eq:Grec`, `main.tex`, lines 393–396). -/
theorem isSolution_orderTwo_one_neg_one_iff {R : Type*} [CommRing R] {G : ℕ → R} :
    (LinearRecurrence.orderTwo (1 : R) (-1)).IsSolution G ↔
      ∀ r : ℕ, 1 ≤ r → G (r + 1) = G r + G (r - 1) := by
  rw [isSolution_orderTwo_iff]
  constructor
  · intro h r hr
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
    have hk := h k
    rw [one_mul, neg_mul, sub_neg_eq_add] at hk
    simpa using hk
  · intro h n
    have hn := h (n + 1) (Nat.le_add_left 1 n)
    simp only [Nat.add_sub_cancel] at hn
    rw [hn]
    ring

/-- Explicit Fibonacci-basis formula (`main.tex`, lines 397–400): any sequence `G : ℕ → R`
satisfying `G (r + 1) = G r + G (r - 1)` for all `r ≥ 1` obeys
`G r = G 1 * (Nat.fib r : R) + G 0 * (Nat.fib (r - 1) : R)` for every `r ≥ 1`. -/
theorem genFib_eq_mul_fib_add {R : Type*} [CommRing R] {G : ℕ → R}
    (hG : ∀ r : ℕ, 1 ≤ r → G (r + 1) = G r + G (r - 1)) {r : ℕ} (hr : 1 ≤ r) :
    G r = G 1 * (Nat.fib r : R) + G 0 * (Nat.fib (r - 1) : R) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hsol : (LinearRecurrence.orderTwo (1 : R) (-1)).IsSolution G :=
    isSolution_orderTwo_one_neg_one_iff.mpr hG
  have h := succ_eq_lucasU_of_isSolution_orderTwo hsol k
  simp only [lucasU_one_neg_one_eq_fib] at h
  rw [Nat.add_sub_cancel, h]
  ring

/-- The `R`-linear functional `λ_G : Matrix (Fin 2) (Fin 2) R →ₗ[R] R` defined by
`X ↦ g₁ * X 0 1 + g₀ * X 1 1` (`main.tex`, lines 401–405). -/
def genFibFunctional {R : Type*} [CommRing R] (g₀ g₁ : R) :
    Matrix (Fin 2) (Fin 2) R →ₗ[R] R where
  toFun X := g₁ * X 0 1 + g₀ * X 1 1
  map_add' X Y := by
    simp only [Matrix.add_apply]
    ring
  map_smul' c X := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Coordinate evaluation of `genFibFunctional`. -/
theorem genFibFunctional_apply {R : Type*} [CommRing R] (g₀ g₁ : R)
    (X : Matrix (Fin 2) (Fin 2) R) :
    genFibFunctional g₀ g₁ X = g₁ * X 0 1 + g₀ * X 1 1 := by
  rfl

/-- Evaluation of `genFibFunctional g₀ g₁` on the identity matrix `1` equals `g₀`
(`λ_G(I) = G_0`, `main.tex`, line 405). -/
theorem genFibFunctional_one {R : Type*} [CommRing R] (g₀ g₁ : R) :
    genFibFunctional g₀ g₁ (1 : Matrix (Fin 2) (Fin 2) R) = g₀ := by
  simp [genFibFunctional_apply]

/-- For any sequence `G : ℕ → R` solving `G (r + 1) = G r + G (r - 1)` for `r ≥ 1` and every
`r : ℕ`, applying `genFibFunctional (G 0) (G 1)` to
`Matrix.fibonacciMatrix.map (Int.castRingHom R) ^ r` yields `G r` (`λ_G(A ^ r) = G_r`, `main.tex`,
line 405). -/
theorem genFibFunctional_map_fibonacciMatrix_pow {R : Type*} [CommRing R] {G : ℕ → R}
    (hG : ∀ r : ℕ, 1 ≤ r → G (r + 1) = G r + G (r - 1)) (r : ℕ) :
    genFibFunctional (G 0) (G 1) (Matrix.fibonacciMatrix.map (Int.castRingHom R) ^ r) = G r := by
  cases r with
  | zero => rw [pow_zero, genFibFunctional_one]
  | succ k =>
    have hpow :
        Matrix.fibonacciMatrix.map (Int.castRingHom R) ^ (k + 1) =
          (Matrix.fibonacciMatrix ^ (k + 1)).map (Int.castRingHom R) := by
      simpa [RingHom.mapMatrix_apply] using
        (map_pow (Int.castRingHom R).mapMatrix Matrix.fibonacciMatrix (k + 1)).symm
    rw [hpow, fibonacciMatrix_pow_succ k, genFibFunctional_apply]
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, eq_intCast, Int.cast_natCast]
    have h := genFib_eq_mul_fib_add hG (Nat.le_add_left 1 k)
    simpa [Nat.add_sub_cancel] using h.symm

/-- Compact Lucas-polynomial identity (`eq:Gcompact`, `main.tex`, lines 406–411) for
generalized Fibonacci sequences over any commutative ring `R`: for any `G : ℕ → R` solving
`G (r + 1) = G r + G (r - 1)` (`r ≥ 1`), any `n : ℕ`, and any `m ≥ 1`,
`G (n * m) = G n * P_m(L_n, (-1) ^ n) - (-1) ^ n * G 0 * P_{m - 1}(L_n, (-1) ^ n)`. -/
theorem genFib_mul_eq_lucasU {R : Type*} [CommRing R] {G : ℕ → R}
    (hG : ∀ r : ℕ, 1 ≤ r → G (r + 1) = G r + G (r - 1)) (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    G (n * m) =
      G n * lucasU (Nat.lucas n : R) ((-1 : R) ^ n) m -
        (-1 : R) ^ n * G 0 * lucasU (Nat.lucas n : R) ((-1 : R) ^ n) (m - 1) := by
  let A : Matrix (Fin 2) (Fin 2) R := Matrix.fibonacciMatrix.map (Int.castRingHom R)
  let M : Matrix (Fin 2) (Fin 2) R := A ^ n
  have hAn : M = (Matrix.fibonacciMatrix ^ n).map (Int.castRingHom R) := by
    simpa [M, A, RingHom.mapMatrix_apply] using
      (map_pow (Int.castRingHom R).mapMatrix Matrix.fibonacciMatrix n).symm
  have htr : M.trace = (Nat.lucas n : R) := by
    rw [hAn, Matrix.trace_fin_two, Matrix.map_apply, Matrix.map_apply, ← map_add,
      ← Matrix.trace_fin_two, trace_fibonacciMatrix_pow n, eq_intCast, Int.cast_natCast]
  have hdetA : A.det = (-1 : R) := by
    rw [Matrix.det_fin_two]
    simp [A]
  have hdet : M.det = (-1 : R) ^ n := by
    dsimp only [M]
    rw [Matrix.det_pow, hdetA]
  have hlin := matrix_fin_two_linearMap_pow M (genFibFunctional (G 0) (G 1)) hm
  have hMm : genFibFunctional (G 0) (G 1) (M ^ m) = G (n * m) := by
    have hpow : M ^ m = A ^ (n * m) := (pow_mul A n m).symm
    rw [hpow]
    exact genFibFunctional_map_fibonacciMatrix_pow hG (n * m)
  have hM : genFibFunctional (G 0) (G 1) M = G n :=
    genFibFunctional_map_fibonacciMatrix_pow hG n
  rw [hMm, hM, genFibFunctional_one, htr, hdet] at hlin
  rw [hlin]
  ring

/-- Multiple-index generalized Fibonacci identity (`eq:Gexpanded`, `main.tex`, lines 412–426;
Vorobtsov 2026, Theorem 3): for any commutative ring `R`, any `G : ℕ → R` solving
`G (r + 1) = G r + G (r - 1)` (`r ≥ 1`), any `n : ℕ`, and any `m ≥ 1`,
`G (n * m)` decomposes into two binomial sums matching the two terms of `genFib_mul_eq_lucasU`. -/
theorem vorobtsov_genFib_identity {R : Type*} [CommRing R] {G : ℕ → R}
    (hG : ∀ r : ℕ, 1 ≤ r → G (r + 1) = G r + G (r - 1)) (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    G (n * m) =
      G n *
          ∑ i ∈ range ((m - 1) / 2 + 1),
            ((m - 1 - i).choose i : R) * (Nat.lucas n : R) ^ (m - 1 - 2 * i) *
              (-1 : R) ^ (i * (n + 1)) +
        G 0 *
          ∑ i ∈ Icc 1 (m / 2),
            ((m - 1 - i).choose (i - 1) : R) * (Nat.lucas n : R) ^ (m - 2 * i) *
              (-1 : R) ^ (i * (n + 1)) := by
  have hneg : -((-1 : R) ^ n) = (-1 : R) ^ (n + 1) := by
    rw [pow_succ']
    ring
  have hneg_pow (k : ℕ) : (-((-1 : R) ^ n)) ^ k = (-1 : R) ^ (k * (n + 1)) := by
    rw [hneg, ← pow_mul, mul_comm (n + 1) k]
  rw [genFib_mul_eq_lucasU hG n hm, lucasU_eq_sum_of_one_le _ _ hm]
  have hsum1 :
      ∑ i ∈ range ((m - 1) / 2 + 1),
          ((m - 1 - i).choose i : R) * (Nat.lucas n : R) ^ (m - 1 - 2 * i) *
            (-((-1 : R) ^ n)) ^ i =
        ∑ i ∈ range ((m - 1) / 2 + 1),
          ((m - 1 - i).choose i : R) * (Nat.lucas n : R) ^ (m - 1 - 2 * i) *
            (-1 : R) ^ (i * (n + 1)) :=
    sum_congr rfl fun i _ ↦ by rw [hneg_pow]
  rw [hsum1]
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · simp
  · have hm' : 1 ≤ m - 1 := by omega
    rw [lucasU_eq_sum_of_one_le _ _ hm']
    have hdiv : (m - 1 - 1) / 2 + 1 = m / 2 := by omega
    rw [hdiv, sub_eq_add_neg]
    congr 1
    have hmul :
        -((-1 : R) ^ n * G 0 *
            ∑ j ∈ range (m / 2),
              ((m - 1 - 1 - j).choose j : R) * (Nat.lucas n : R) ^ (m - 1 - 1 - 2 * j) *
                (-((-1 : R) ^ n)) ^ j) =
          G 0 *
            ∑ j ∈ range (m / 2),
              (-1 : R) ^ (n + 1) *
                (((m - 1 - 1 - j).choose j : R) * (Nat.lucas n : R) ^ (m - 1 - 1 - 2 * j) *
                  (-((-1 : R) ^ n)) ^ j) := by
      rw [← mul_sum]
      calc
        -((-1 : R) ^ n * G 0 *
            ∑ j ∈ range (m / 2),
              ((m - 1 - 1 - j).choose j : R) * (Nat.lucas n : R) ^ (m - 1 - 1 - 2 * j) *
                (-((-1 : R) ^ n)) ^ j)
          = G 0 * ((-((-1 : R) ^ n)) *
              ∑ j ∈ range (m / 2),
                ((m - 1 - 1 - j).choose j : R) * (Nat.lucas n : R) ^ (m - 1 - 1 - 2 * j) *
                  (-((-1 : R) ^ n)) ^ j) := by ring
        _ = _ := by rw [hneg]
    rw [hmul]
    congr 1
    rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    refine sum_congr rfl fun j _ ↦ ?_
    have h1 : m - 1 - 1 - j = m - 1 - (1 + j) := by omega
    have h2 : m - 1 - 1 - 2 * j = m - 2 * (1 + j) := by omega
    have h3 : (-1 : R) ^ (n + 1) * (-((-1 : R) ^ n)) ^ j = (-1 : R) ^ ((1 + j) * (n + 1)) := by
      rw [hneg_pow, ← pow_add, add_mul, one_mul, add_comm]
    rw [h1, h2, show (-1 : R) ^ (n + 1) *
          (((m - 1 - (1 + j)).choose j : R) * (Nat.lucas n : R) ^ (m - 2 * (1 + j)) *
            (-((-1 : R) ^ n)) ^ j) =
        ((m - 1 - (1 + j)).choose j : R) * (Nat.lucas n : R) ^ (m - 2 * (1 + j)) *
          ((-1 : R) ^ (n + 1) * (-((-1 : R) ^ n)) ^ j) by ring, h3]

/-- Specialization of `genFib_mul_eq_lucasU` (`eq:Gcompact`, `main.tex`, lines 408–411) to
`genFib g₀ g₁`. -/
theorem genFib_mul_eq_lucasU_genFib {R : Type*} [CommRing R] (g₀ g₁ : R) (n : ℕ) {m : ℕ}
    (hm : 1 ≤ m) :
    genFib g₀ g₁ (n * m) =
      genFib g₀ g₁ n * lucasU (Nat.lucas n : R) ((-1 : R) ^ n) m -
        (-1 : R) ^ n * g₀ * lucasU (Nat.lucas n : R) ((-1 : R) ^ n) (m - 1) := by
  simpa only [genFib_zero] using genFib_mul_eq_lucasU (genFib_rec g₀ g₁) n hm

/-- Specialization of `vorobtsov_genFib_identity` (`eq:Gexpanded`, `main.tex`, lines 413–421)
to `genFib g₀ g₁`. -/
theorem vorobtsov_genFib_identity_genFib {R : Type*} [CommRing R] (g₀ g₁ : R) (n : ℕ) {m : ℕ}
    (hm : 1 ≤ m) :
    genFib g₀ g₁ (n * m) =
      genFib g₀ g₁ n *
          ∑ i ∈ range ((m - 1) / 2 + 1),
            ((m - 1 - i).choose i : R) * (Nat.lucas n : R) ^ (m - 1 - 2 * i) *
              (-1 : R) ^ (i * (n + 1)) +
        g₀ *
          ∑ i ∈ Icc 1 (m / 2),
            ((m - 1 - i).choose (i - 1) : R) * (Nat.lucas n : R) ^ (m - 2 * i) *
              (-1 : R) ^ (i * (n + 1)) := by
  simpa only [genFib_zero] using vorobtsov_genFib_identity (genFib_rec g₀ g₁) n hm

end GeneralizedFibonacci

section Witnesses

/-- Non-degenerate sanity check of `lucas_mul_eq_lucasV` and `vorobtsov_lucas_identity` at
`n = 2, m = 3` (`L_6 = 18`), and of `vorobtsov_lucas_identity_field` over `ℚ` at `n = 1, m = 4`
(`L_4 = 7`). -/
theorem vorobtsov_lucas_identity_witness :
    (Nat.lucas (2 * 3) : ℤ) = 18 ∧
      lucasV (Nat.lucas 2 : ℤ) ((-1 : ℤ) ^ 2) 3 = 18 ∧
      (∑ i ∈ range (3 / 2 + 1),
        (((3 * (3 - i).choose i) / (3 - i) : ℕ) : ℤ) * (Nat.lucas 2 : ℤ) ^ (3 - 2 * i) *
          (-1 : ℤ) ^ (i * (2 + 1))) = 18 ∧
      (Nat.lucas (1 * 4) : ℚ) = 7 ∧
      (∑ i ∈ range (4 / 2 + 1),
        ((4 : ℚ) / (4 - i : ℚ)) * ((4 - i).choose i : ℚ) * (Nat.lucas 1 : ℚ) ^ (4 - 2 * i) *
          (-1 : ℚ) ^ (i * (1 + 1))) = 7 := by
  have hL3 : Nat.lucas 3 = 4 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]
  have hL4 : Nat.lucas 4 = 7 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_two, hL3]
  have hL5 : Nat.lucas 5 = 11 := by
    rw [show (5 : ℕ) = 3 + 2 from rfl, Nat.lucas_add_two, hL3, hL4]
  have hL6 : (Nat.lucas (2 * 3) : ℤ) = 18 := by
    have h : Nat.lucas 6 = 18 := by
      rw [show (6 : ℕ) = 4 + 2 from rfl, Nat.lucas_add_two, hL4, hL5]
    exact_mod_cast h
  have hL4q : (Nat.lucas (1 * 4) : ℚ) = 7 := by
    exact_mod_cast hL4
  exact ⟨hL6, (lucas_mul_eq_lucasV 2 3).symm.trans hL6,
    (vorobtsov_lucas_identity 2 (m := 3) (by decide)).symm.trans hL6,
    hL4q, (vorobtsov_lucas_identity_field (K := ℚ) 1 (m := 4) (by decide)).symm.trans hL4q⟩

/-- Non-degenerate sanity check of `genFib_mul_eq_lucasU_genFib` and
`vorobtsov_genFib_identity_genFib` for `genFib (3 : ℤ) 5` at `n = 2, m = 4` (`G_8 = 144`), at
the boundary `n = 1, m = 1` (`G_1 = 5` with empty second sum `Icc 1 0 = ∅`), and over the
finite-characteristic ring `ZMod 7` for `genFib (2 : ZMod 7) 3` at `n = 2, m = 3`
(`G_6 = 6 ≠ 0`). -/
theorem vorobtsov_genFib_identity_witness :
    genFib (3 : ℤ) 5 (2 * 4) = 144 ∧
      (genFib (3 : ℤ) 5 2 * lucasU (Nat.lucas 2 : ℤ) ((-1 : ℤ) ^ 2) 4 -
        (-1 : ℤ) ^ 2 * 3 * lucasU (Nat.lucas 2 : ℤ) ((-1 : ℤ) ^ 2) (4 - 1)) = 144 ∧
      (genFib (3 : ℤ) 5 2 *
          ∑ i ∈ range ((4 - 1) / 2 + 1),
            ((4 - 1 - i).choose i : ℤ) * (Nat.lucas 2 : ℤ) ^ (4 - 1 - 2 * i) *
              (-1 : ℤ) ^ (i * (2 + 1)) +
        3 *
          ∑ i ∈ Icc 1 (4 / 2),
            ((4 - 1 - i).choose (i - 1) : ℤ) * (Nat.lucas 2 : ℤ) ^ (4 - 2 * i) *
              (-1 : ℤ) ^ (i * (2 + 1))) = 144 ∧
      (Icc 1 (1 / 2) : Finset ℕ) = ∅ ∧
      (genFib (3 : ℤ) 5 1 *
          ∑ i ∈ range ((1 - 1) / 2 + 1),
            ((1 - 1 - i).choose i : ℤ) * (Nat.lucas 1 : ℤ) ^ (1 - 1 - 2 * i) *
              (-1 : ℤ) ^ (i * (1 + 1)) +
        3 *
          ∑ i ∈ Icc 1 (1 / 2),
            ((1 - 1 - i).choose (i - 1) : ℤ) * (Nat.lucas 1 : ℤ) ^ (1 - 2 * i) *
              (-1 : ℤ) ^ (i * (1 + 1))) = 5 ∧
      genFib (2 : ZMod 7) 3 (2 * 3) = (6 : ZMod 7) ∧
      (genFib (2 : ZMod 7) 3 2 * lucasU (Nat.lucas 2 : ZMod 7) ((-1 : ZMod 7) ^ 2) 3 -
        (-1 : ZMod 7) ^ 2 * 2 * lucasU (Nat.lucas 2 : ZMod 7) ((-1 : ZMod 7) ^ 2) (3 - 1)) =
          (6 : ZMod 7) ∧
      (genFib (2 : ZMod 7) 3 2 *
          ∑ i ∈ range ((3 - 1) / 2 + 1),
            ((3 - 1 - i).choose i : ZMod 7) * (Nat.lucas 2 : ZMod 7) ^ (3 - 1 - 2 * i) *
              (-1 : ZMod 7) ^ (i * (2 + 1)) +
        2 *
          ∑ i ∈ Icc 1 (3 / 2),
            ((3 - 1 - i).choose (i - 1) : ZMod 7) * (Nat.lucas 2 : ZMod 7) ^ (3 - 2 * i) *
              (-1 : ZMod 7) ^ (i * (2 + 1))) = (6 : ZMod 7) := by
  have hg8 : genFib (3 : ℤ) 5 (2 * 4) = 144 := by
    simp only [genFib_add_two, genFib_one, genFib_zero]
    norm_num
  have hg1 : genFib (3 : ℤ) 5 (1 * 1) = 5 := by
    simp
  have hz6 : genFib (2 : ZMod 7) 3 (2 * 3) = (6 : ZMod 7) := by
    simp only [genFib_add_two, genFib_one, genFib_zero]
    decide
  refine ⟨hg8, (genFib_mul_eq_lucasU_genFib (3 : ℤ) 5 2 (m := 4) (by decide)).symm.trans hg8,
    (vorobtsov_genFib_identity_genFib (3 : ℤ) 5 2 (m := 4) (by decide)).symm.trans hg8,
    by decide,
    (vorobtsov_genFib_identity_genFib (3 : ℤ) 5 1 (m := 1) (by decide)).symm.trans hg1,
    hz6,
    (genFib_mul_eq_lucasU_genFib (2 : ZMod 7) 3 2 (m := 3) (by decide)).symm.trans hz6,
    (vorobtsov_genFib_identity_genFib (2 : ZMod 7) 3 2 (m := 3) (by decide)).symm.trans hz6⟩

end Witnesses

end Papers.arxiv_2603_19343
