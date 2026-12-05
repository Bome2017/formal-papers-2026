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

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.RingTheory.Polynomial.Dickson
public import Papers.arxiv_2603_19343.LucasCompanion
public import Papers.arxiv_2603_19343.UniversalQuadraticIdentity

import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.RingTheory.Polynomial.Dickson

/-!
# Matrix Powers, Linear Functionals, and Chebyshev/Dickson Polynomial Formulations

This module formalizes the Dickson/Chebyshev polynomial identities of Section 3 ("Lucas, Dickson,
and Chebyshev polynomials") and Section 4 ("Matrices and linear functionals") of Marco
Mantovanelli's paper *Quadratic Reduction and Classical Multiple-Index Fibonacci--Lucas Identities*
(`arXiv:2603.19343v2`).

## Main declarations

1. `Papers.«arxiv-2603.19343».matrix_fin_two_pow` and
   `Papers.«arxiv-2603.19343».matrix_fin_two_pow_eq_sum`:
   Corollary 4.1 (`cor:matrix-powers`), for any `2 × 2` matrix `M : Matrix (Fin 2) (Fin 2) R`
   over a commutative ring `R` and any `m ≥ 1`,
   `M ^ m = P_m(tr M, det M) • M - (det M * P_{m - 1}(tr M, det M)) • 1` together with its
   binomial-sum expansion.
2. `Papers.«arxiv-2603.19343».matrix_fin_two_linearMap_pow`,
   `Papers.«arxiv-2603.19343».trace_matrix_fin_two_pow`, and
   `Papers.«arxiv-2603.19343».matrix_fin_two_linear_functional`:
   Corollary 4.2 (`cor:linear-functional`), the `R`-linear functional identity
   `f (M ^ m) = P_m(tr M, det M) * f M - det M * P_{m - 1}(tr M, det M) * f 1` and trace-power
   identity `(M ^ m).trace = lucasV M.trace M.det m`.
3. `Papers.«arxiv-2603.19343».lucasU_succ_eq_dickson_two`,
   `Papers.«arxiv-2603.19343».lucasU_X_C_eq_dickson_two`,
   `Papers.«arxiv-2603.19343».universalQuadPoly_eq_dickson_two`,
   `Papers.«arxiv-2603.19343».lucasU_sq_eq_pow_mul_chebyshev_S`,
   `Papers.«arxiv-2603.19343».lucasU_two_mul_sq_eq_pow_mul_chebyshev_U`, and
   `Papers.«arxiv-2603.19343».universalQuadPoly_chebyshev_eq`:
   identification of `P_m(T, D)` with the second-kind Dickson polynomial `Polynomial.dickson 2`
   and division-free Chebyshev identities over `ℤ[Δ, Z]` and any commutative ring `R`.
4. `Papers.«arxiv-2603.19343».lucasU_eq_pow_mul_chebyshev_U_of_invertible`,
   `Papers.«arxiv-2603.19343».map_lucasU_eq_pow_mul_chebyshev_U_of_invertible`,
   `Papers.«arxiv-2603.19343».ringHom_lucasU_eq_pow_mul_chebyshev_U`,
   `Papers.«arxiv-2603.19343».algebraMap_lucasU_eq_pow_mul_chebyshev_U`,
   `Papers.«arxiv-2603.19343».lucasU_eq_pow_mul_chebyshev_U`, and
   `Papers.«arxiv-2603.19343».matrix_fin_two_pow_eq_chebyshev_U`:
   Proposition 3.1 (`prop:chebyshev`) Chebyshev specialization when `2` and a square root `δ` of
   `d` are invertible, and over extension fields of characteristic not `2`.

## Source correspondence

* `main.tex`:
  * Section 3 (Dickson polynomial of the second kind `eq:Dickson-second`, lines 181–193;
    Proposition `prop:chebyshev`, lines 230–257):
    `lucasU_succ_eq_dickson_two`, `lucasU_X_C_eq_dickson_two`,
    `universalQuadPoly_eq_dickson_two`, `lucasU_sq_eq_pow_mul_chebyshev_S`,
    `lucasU_two_mul_sq_eq_pow_mul_chebyshev_U`, `universalQuadPoly_chebyshev_eq`,
    `lucasU_eq_pow_mul_chebyshev_U_of_invertible`,
    `map_lucasU_eq_pow_mul_chebyshev_U_of_invertible`,
    `ringHom_lucasU_eq_pow_mul_chebyshev_U`, `algebraMap_lucasU_eq_pow_mul_chebyshev_U`,
    `lucasU_eq_pow_mul_chebyshev_U`.
  * Section 4 (Corollary `cor:matrix-powers`, lines 266–282; Corollary `cor:linear-functional`,
    lines 289–309):
    `matrix_fin_two_pow`, `matrix_fin_two_pow_eq_sum`, `matrix_fin_two_linearMap_pow`,
    `trace_matrix_fin_two_pow`, `matrix_fin_two_linear_functional`,
    `matrix_fin_two_pow_eq_chebyshev_U`.
-/

public section

namespace Papers.arxiv_2603_19343

open LinearRecurrence Finset

section MatrixFormulation

/-- Cayley--Hamilton power reduction for `2 × 2` matrices over any commutative ring `R`: for
`M : Matrix (Fin 2) (Fin 2) R` and `m ≥ 1`,
`M ^ m = lucasU M.trace M.det m • M - (M.det * lucasU M.trace M.det (m - 1)) • 1`. -/
theorem matrix_fin_two_pow {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    {m : ℕ} (hm : 1 ≤ m) :
    M ^ m = lucasU M.trace M.det m • M -
      (M.det * lucasU M.trace M.det (m - 1)) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  have hch : M ^ 2 - M.trace • M + algebraMap R (Matrix (Fin 2) (Fin 2) R) M.det = 0 := by
    rw [Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two M, Algebra.algebraMap_eq_smul_one]
    abel
  exact universal_quadratic_reduction_smul hch hm

/-- Expanded binomial form of `matrix_fin_two_pow` for `m ≥ 2`, writing both `P_m(tr M, det M)`
and `P_{m - 1}(tr M, det M)` as explicit binomial sums. -/
theorem matrix_fin_two_pow_eq_sum {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    {m : ℕ} (hm : 2 ≤ m) :
    M ^ m =
      (∑ i ∈ range ((m - 1) / 2 + 1),
        ((m - 1 - i).choose i : R) * M.trace ^ (m - 1 - 2 * i) * (-M.det) ^ i) • M -
      (M.det * ∑ i ∈ range ((m - 2) / 2 + 1),
        ((m - 2 - i).choose i : R) * M.trace ^ (m - 2 - 2 * i) * (-M.det) ^ i) •
          (1 : Matrix (Fin 2) (Fin 2) R) := by
  have hm1 : 1 ≤ m := by omega
  have hm2 : 1 ≤ m - 1 := by omega
  rw [matrix_fin_two_pow M hm1, lucasU_eq_sum_of_one_le M.trace M.det hm1,
    lucasU_eq_sum_of_one_le M.trace M.det hm2]
  simp only [show m - 1 - 1 = m - 2 by omega]

/-- Linear-functional form of `matrix_fin_two_pow`: for any `R`-linear functional
`f : Matrix (Fin 2) (Fin 2) R →ₗ[R] R` and `m ≥ 1`,
`f (M ^ m) = lucasU M.trace M.det m * f M - M.det * lucasU M.trace M.det (m - 1) * f 1`. -/
theorem matrix_fin_two_linearMap_pow {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (f : Matrix (Fin 2) (Fin 2) R →ₗ[R] R) {m : ℕ} (hm : 1 ≤ m) :
    f (M ^ m) =
      lucasU M.trace M.det m * f M -
        M.det * lucasU M.trace M.det (m - 1) * f (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [matrix_fin_two_pow M hm, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Trace-power identity for `2 × 2` matrices over a commutative ring `R`: for every `m : ℕ`,
`(M ^ m).trace = lucasV M.trace M.det m`. -/
theorem trace_matrix_fin_two_pow {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (m : ℕ) : (M ^ m).trace = lucasV M.trace M.det m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pow_zero, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, lucasV_zero]
  · have hm1 : 1 ≤ m := hm
    have h := matrix_fin_two_linearMap_pow M (Matrix.traceLinearMap (Fin 2) R R) hm1
    simp only [Matrix.traceLinearMap_apply, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_ofNat] at h
    rw [h, lucasV_eq_sub_of_one_le M.trace M.det hm1]
    ring

/-- Combined linear-functional and trace-power identity for `2 × 2` matrices over any commutative
ring `R` and `m ≥ 1`. -/
theorem matrix_fin_two_linear_functional {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (f : Matrix (Fin 2) (Fin 2) R →ₗ[R] R) {m : ℕ} (hm : 1 ≤ m) :
    f (M ^ m) =
        lucasU M.trace M.det m * f M -
          M.det * lucasU M.trace M.det (m - 1) * f (1 : Matrix (Fin 2) (Fin 2) R) ∧
      (M ^ m).trace = lucasV M.trace M.det m :=
  ⟨matrix_fin_two_linearMap_pow M f hm, trace_matrix_fin_two_pow M m⟩

end MatrixFormulation

section ChebyshevAndDickson

/-- Ring homomorphisms commute with `LinearRecurrence.lucasU`. -/
theorem map_lucasU {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (t d : R) (m : ℕ) :
    f (lucasU t d m) = lucasU (f t) (f d) m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rw [lucasU_add_two, map_sub, map_mul, map_mul, ih0, ih1, lucasU_add_two]

/-- Over any commutative ring `R`, `LinearRecurrence.lucasU t d (k + 1)` equals the evaluation at
`t` of the second-kind Dickson polynomial `Polynomial.dickson 2 d k`. -/
theorem lucasU_succ_eq_dickson_two {R : Type*} [CommRing R] (t d : R) (k : ℕ) :
    lucasU t d (k + 1) = (Polynomial.dickson 2 d k).eval t := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [zero_add, lucasU_one, Polynomial.dickson_zero]
    norm_num
  | one => simp
  | more k ih0 ih1 =>
    rw [show k + 2 + 1 = (k + 1) + 2 from rfl, lucasU_add_two, ih1, ih0]
    simp only [Polynomial.dickson_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C]

/-- Exact univariate polynomial identity in `R[X]`:
`lucasU Polynomial.X (Polynomial.C d) (k + 1) = Polynomial.dickson 2 d k`. -/
theorem lucasU_X_C_eq_dickson_two {R : Type*} [CommRing R] (d : R) (k : ℕ) :
    lucasU (Polynomial.X : Polynomial R) (Polynomial.C d) (k + 1) = Polynomial.dickson 2 d k := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [zero_add, lucasU_one, Polynomial.dickson_zero]
    norm_num
  | one =>
    rw [show 1 + 1 = 2 from rfl, lucasU_add_two, lucasU_one, lucasU_zero,
      Polynomial.dickson_one]
    ring
  | more k ih0 ih1 =>
    rw [show k + 2 + 1 = (k + 1) + 2 from rfl, lucasU_add_two, Polynomial.dickson_add_two, ih0,
      ih1]

/-- Identification of `universalQuadPoly m` (`m ≥ 1`) with the second-kind Dickson polynomial
`Polynomial.dickson 2 (MvPolynomial.X 1)` evaluated at `MvPolynomial.X 0`. -/
theorem universalQuadPoly_eq_dickson_two {m : ℕ} (hm : 1 ≤ m) :
    universalQuadPoly m =
      (Polynomial.dickson 2 (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) (m - 1)).eval
        (MvPolynomial.X 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [universalQuadPoly_def, Nat.add_sub_cancel]
  exact lucasU_succ_eq_dickson_two (MvPolynomial.X 0) (MvPolynomial.X 1) k

/-- Explicit binomial-sum expansion of the evaluated second-kind Dickson polynomial
`(Polynomial.dickson 2 a r).eval x` over any commutative ring `R`. -/
theorem dickson_two_eval_eq_sum {R : Type*} [CommRing R] (x a : R) (r : ℕ) :
    (Polynomial.dickson 2 a r).eval x =
      ∑ i ∈ range (r / 2 + 1), ((r - i).choose i : R) * x ^ (r - 2 * i) * (-a) ^ i := by
  rw [← lucasU_succ_eq_dickson_two, lucasU_eq_sum_of_one_le x a (Nat.le_add_left 1 r),
    Nat.add_sub_cancel]

/-- Division-free Chebyshev `S` relation over any commutative ring `R`:
`lucasU (s * u) (s ^ 2) (k + 1) = s ^ k * (Polynomial.Chebyshev.S R k).eval u`. -/
theorem lucasU_sq_eq_pow_mul_chebyshev_S {R : Type*} [CommRing R] (s u : R) (k : ℕ) :
    lucasU (s * u) (s ^ 2) (k + 1) = s ^ k * (Polynomial.Chebyshev.S R k).eval u := by
  rw [lucasU_succ_eq_dickson_two, Polynomial.dickson_two_sq_eval_mul]

/-- Division-free Chebyshev `U` relation over any commutative ring `R`:
`lucasU (2 * s * u) (s ^ 2) (k + 1) = s ^ k * (Polynomial.Chebyshev.U R k).eval u`. -/
theorem lucasU_two_mul_sq_eq_pow_mul_chebyshev_U {R : Type*} [CommRing R] (s u : R) (k : ℕ) :
    lucasU (2 * s * u) (s ^ 2) (k + 1) = s ^ k * (Polynomial.Chebyshev.U R k).eval u := by
  rw [show 2 * s * u = s * (2 * u) by ring, lucasU_sq_eq_pow_mul_chebyshev_S,
    ← Polynomial.Chebyshev.S_comp_two_mul_X R k, Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X]

/-- Division-free universal Chebyshev identity in `ℤ[Δ, Z] = MvPolynomial (Fin 2) ℤ`:
`P_m(2 * Δ * Z, Δ ^ 2) = Δ ^ (m - 1) * U_{m - 1}(Z)` for every `m ≥ 1`. -/
theorem universalQuadPoly_chebyshev_eq {m : ℕ} (hm : 1 ≤ m) :
    MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) ℤ))
        ![2 * MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 0 ^ 2]
        (universalQuadPoly m) =
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ (m - 1) *
        (Polynomial.Chebyshev.U (MvPolynomial (Fin 2) ℤ) ((m : ℤ) - 1)).eval
          (MvPolynomial.X 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [eval₂_universalQuadPoly, lucasU_two_mul_sq_eq_pow_mul_chebyshev_U]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

/-- Extension-ring Chebyshev representation of `P_m(t, d)` when `2` and a square root `s` of `d`
are invertible in a commutative ring `S`: for `f : R →+* S` with `s ^ 2 = f d` and `m ≥ 1`,
`f (lucasU t d m) = s ^ (m - 1) * (U S ((m : ℤ) - 1)).eval (f t * ⅟s * ⅟2)`. -/
theorem map_lucasU_eq_pow_mul_chebyshev_U_of_invertible {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (t d : R) {s : S} [Invertible (2 : S)] [Invertible s] (hs : s ^ 2 = f d)
    {m : ℕ} (hm : 1 ≤ m) :
    f (lucasU t d m) =
      s ^ (m - 1) *
        (Polynomial.Chebyshev.U S ((m : ℤ) - 1)).eval (f t * ⅟s * ⅟2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have htwo_s : f t = 2 * s * (f t * ⅟s * ⅟2) := by
    calc
      f t = f t * (s * ⅟s) * (2 * ⅟(2 : S)) := by simp
      _ = 2 * s * (f t * ⅟s * ⅟2) := by ring
  rw [map_lucasU, ← hs]
  nth_rw 1 [htwo_s]
  rw [lucasU_two_mul_sq_eq_pow_mul_chebyshev_U]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

/-- Same-ring Chebyshev specialization of `LinearRecurrence.lucasU t d m` when `2` and a square
root `δ` of `d` are invertible in a commutative ring `S`. -/
theorem lucasU_eq_pow_mul_chebyshev_U_of_invertible {S : Type*} [CommRing S] [Invertible (2 : S)]
    {t d δ : S} [Invertible δ] (hδ : δ ^ 2 = d) {m : ℕ} (hm : 1 ≤ m) :
    lucasU t d m =
      δ ^ (m - 1) * (Polynomial.Chebyshev.U S ((m : ℤ) - 1)).eval (t * ⅟δ * ⅟2) :=
  map_lucasU_eq_pow_mul_chebyshev_U_of_invertible (RingHom.id S) t d hδ hm

/-- Field-extension Chebyshev representation of `P_m(t, d)`: for any ring homomorphism `f : R →+* K`
into a field `K` with `2 ≠ (0 : K)` and nonzero `s : K` satisfying `s ^ 2 = f d`, we have
`f (lucasU t d m) = s ^ (m - 1) * (U K ((m : ℤ) - 1)).eval (f t / (2 * s))` for all `m ≥ 1`. -/
theorem ringHom_lucasU_eq_pow_mul_chebyshev_U {R K : Type*} [CommRing R] [Field K]
    (f : R →+* K) (h2 : (2 : K) ≠ 0) {t d : R} {s : K} (hs0 : s ≠ 0) (hs : s ^ 2 = f d)
    {m : ℕ} (hm : 1 ≤ m) :
    f (lucasU t d m) =
      s ^ (m - 1) *
        (Polynomial.Chebyshev.U K ((m : ℤ) - 1)).eval (f t / (2 * s)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h2s : 2 * s ≠ 0 := mul_ne_zero h2 hs0
  have htwo_s : f t = 2 * s * (f t / (2 * s)) := (mul_div_cancel₀ (f t) h2s).symm
  rw [map_lucasU, ← hs]
  nth_rw 1 [htwo_s]
  rw [lucasU_two_mul_sq_eq_pow_mul_chebyshev_U]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

/-- `R`-algebra extension specialization of `ringHom_lucasU_eq_pow_mul_chebyshev_U`. -/
theorem algebraMap_lucasU_eq_pow_mul_chebyshev_U {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (h2 : (2 : K) ≠ 0) {t d : R} {s : K} (hs0 : s ≠ 0) (hs : s ^ 2 = algebraMap R K d)
    {m : ℕ} (hm : 1 ≤ m) :
    algebraMap R K (lucasU t d m) =
      s ^ (m - 1) *
        (Polynomial.Chebyshev.U K ((m : ℤ) - 1)).eval (algebraMap R K t / (2 * s)) :=
  ringHom_lucasU_eq_pow_mul_chebyshev_U (algebraMap R K) h2 hs0 hs hm

/-- Same-field Chebyshev representation of `LinearRecurrence.lucasU t d m` for `m ≥ 1`. -/
theorem lucasU_eq_pow_mul_chebyshev_U {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {t d s : K} (hs0 : s ≠ 0) (hs : s ^ 2 = d) {m : ℕ} (hm : 1 ≤ m) :
    lucasU t d m =
      s ^ (m - 1) *
        (Polynomial.Chebyshev.U K ((m : ℤ) - 1)).eval (t / (2 * s)) :=
  ringHom_lucasU_eq_pow_mul_chebyshev_U (RingHom.id K) h2 hs0 hs hm

/-- Chebyshev representation of `2 × 2` matrix powers over a field `K` with `2 ≠ (0 : K)`:
if `s : K` is nonzero and `s ^ 2 = M.det`, then for every `m ≥ 1`,
`M ^ m = (s ^ (m - 1) * (U K (m - 1)).eval (tr M / (2 * s))) • M -
(det M * s ^ (m - 2) * (U K (m - 2)).eval (tr M / (2 * s))) • 1`. -/
theorem matrix_fin_two_pow_eq_chebyshev_U {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (M : Matrix (Fin 2) (Fin 2) K) {s : K} (hs0 : s ≠ 0) (hs : s ^ 2 = M.det)
    {m : ℕ} (hm : 1 ≤ m) :
    M ^ m =
      (s ^ (m - 1) *
          (Polynomial.Chebyshev.U K ((m : ℤ) - 1)).eval (M.trace / (2 * s))) • M -
        (M.det * (s ^ ((m : ℤ) - 2) *
          (Polynomial.Chebyshev.U K ((m : ℤ) - 2)).eval (M.trace / (2 * s)))) •
            (1 : Matrix (Fin 2) (Fin 2) K) := by
  rw [matrix_fin_two_pow M hm, lucasU_eq_pow_mul_chebyshev_U h2 hs0 hs hm]
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · simp
  · have hm' : 1 ≤ m - 1 := by omega
    rw [lucasU_eq_pow_mul_chebyshev_U h2 hs0 hs hm']
    have hz1 : ((m - 1 : ℕ) : ℤ) - 1 = (m : ℤ) - 2 := by omega
    have hpow : s ^ (m - 1 - 1) = s ^ ((m : ℤ) - 2) := by
      rw [show (m : ℤ) - 2 = ((m - 2 : ℕ) : ℤ) by omega, zpow_natCast,
        show m - 1 - 1 = m - 2 by omega]
    rw [hz1, hpow]

end ChebyshevAndDickson

section Witnesses

/-- Concrete check of `matrix_fin_two_pow` and `lucasU_two_mul_sq_eq_pow_mul_chebyshev_U` on a
`2 × 2` matrix over `ℚ` with trace `4` and determinant `1` (`s = 1`). -/
example :
    let M : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![2, 1], ![3, 2]]
    M ^ 3 = (Polynomial.Chebyshev.U ℚ 2).eval 2 • M -
      (Polynomial.Chebyshev.U ℚ 1).eval 2 • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  intro M
  have htr : M.trace = 4 := by rw [Matrix.trace_fin_two]; norm_num [M]
  have hdet : M.det = 1 := by rw [Matrix.det_fin_two]; norm_num [M]
  have hdiv : M.trace / (2 * (1 : ℚ)) = 2 := by rw [htr]; norm_num
  have h := matrix_fin_two_pow_eq_chebyshev_U (by norm_num : (2 : ℚ) ≠ 0) M
    (s := 1) one_ne_zero (by simp [hdet]) (m := 3) (by decide)
  rw [hdet, hdiv] at h
  simpa using h

/-- Non-degenerate integer witness checking the linear-functional and trace-power identities on
`M = !![1, 2; 3, 4]`, `f X = 2 * X 0 1 + 3 * X 1 1`, and `m = 3`. -/
theorem matrix_fin_two_linear_functional_witness :
    let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 2], ![3, 4]]
    ∃ f : Matrix (Fin 2) (Fin 2) ℤ →ₗ[ℤ] ℤ,
      (∀ X, f X = 2 * X 0 1 + 3 * X 1 1) ∧
      f (M ^ 3) = 462 ∧
      lucasU M.trace M.det 3 * f M -
          M.det * lucasU M.trace M.det 2 * f (1 : Matrix (Fin 2) (Fin 2) ℤ) = 462 ∧
      (M ^ 3).trace = 155 ∧
      lucasV M.trace M.det 3 = 155 := by
  intro M
  let f : Matrix (Fin 2) (Fin 2) ℤ →ₗ[ℤ] ℤ :=
    { toFun := fun X ↦ 2 * X 0 1 + 3 * X 1 1
      map_add' := fun X Y ↦ by simp; ring
      map_smul' := fun c X ↦ by simp; ring }
  have hM2 : M ^ 2 = Matrix.of ![![7, 10], ![15, 22]] := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two]
  have hM3 : M ^ 3 = Matrix.of ![![37, 54], ![81, 118]] := by
    rw [pow_succ, hM2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two]
  have hfM3 : f (M ^ 3) = 462 := by
    rw [hM3]
    norm_num [f]
  have htrM3 : (M ^ 3).trace = 155 := by
    rw [hM3, Matrix.trace_fin_two]
    norm_num
  have hfunc := matrix_fin_two_linear_functional M f (by decide : 1 ≤ 3)
  exact ⟨f, fun _ ↦ rfl, hfM3, hfunc.1.symm.trans hfM3, htrM3, hfunc.2.symm.trans htrM3⟩

end Witnesses

end Papers.arxiv_2603_19343
