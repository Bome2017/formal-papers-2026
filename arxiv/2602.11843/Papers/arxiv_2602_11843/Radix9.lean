module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piyush Sao, "Fast Evaluation of Truncated
   Neumann Series by Low-Product Radix Kernels", arXiv:2602.11843v1,
   https://arxiv.org/abs/2602.11843v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2602_11843.Background
public import Papers.arxiv_2602_11843.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact 3-Product Radix-9 Kernel

Formalizes Section 3 (`src/kernel.tex`) and Appendix A.2 (`src/appendixcoeffs.tex`) of Piyush Sao,
*Fast Evaluation of Truncated Neumann Series by Low-Product Radix Kernels* (`arXiv:2602.11843v1`),
under standard Lean axioms.

## Main declarations

- `radix9_V_eq`, `radix9_P_expand`, `radix9_Q_expand`, `radix9_W_expand`: intermediate algebraic
  expansions from the proof of Theorem 3.1 (`thm:radix9`).
- `radix9_kernel_eq`, `radix9_kernel_matrix_eq`: Theorem 3.1 (`thm:radix9`), exact evaluation of
  $T_9(B) = I + B + \cdots + B^8$ in 3 non-scalar products over any $\mathbb{Q}$-algebra and over
  real matrices.
- `radix9Circuit`, `evalCircuit_radix9Circuit`, `evalCircuitAlg_radix9Circuit`,
  `hasMulCost_radix9`, `minMulCost_radix9`: explicit 3-product circuit and exact optimality
  $\mu_9 = 3$.
- `radix9_denominators_dvd_800`, `radix9_decimal_identities`: Remark 3.2 (`rem:rational`) and
  Appendix A.2 rational-coefficient and decimal identities.
- `asympCoeff_radix9_bounds`, `radix9_cost_le_five_of_lt_quinary`,
  `asympCoeff_radix9_lt_quinary`, `asympCoeff_radix9_lt_binary`,
  `radix9_savings_over_binary`, `radix9_savings_over_quinary`: asymptotic rate
  $5 / \log_2 9 \approx 1.58$ and 21% / 8% improvements over binary and quinary splitting.
-/

public section

namespace Papers.arxiv_2602_11843

open scoped Polynomial
open Polynomial Finset

/-! ### Step-by-Step Algebraic Verification of Theorem 3.1 -/

/-- Step 2 of Theorem 3.1 (`thm:radix9`): with $U = B^2$, $V = U(B + 2U) = B^3 + 2 B^4$. -/
theorem radix9_V_eq {A : Type*} [Ring A] (B : A) :
    let U := B ^ 2
    U * (B + 2 * U) = B ^ 3 + 2 * B ^ 4 := by
  intro U
  dsimp only [U]
  rw [mul_add, ← pow_succ]
  have hcomm : B ^ 2 * 2 = 2 * B ^ 2 := by
    rw [mul_two, two_mul]
  rw [← mul_assoc, hcomm, mul_assoc, ← pow_add]

private lemma C_eq_mul_C_inv800 (q : ℚ) (n : ℤ) (hq : q = (n : ℚ) * (1 / 800 : ℚ)) :
    (C q : ℚ[X]) = (n : ℚ[X]) * C (1 / 800 : ℚ) := by
  rw [hq, map_mul, map_intCast]

/-- Polynomial identity for Step 3 factor $P$:
$\frac{3}{20} X + 2 X^2 + (X^3 + 2 X^4) = \frac{3}{20} X + 2 X^2 + X^3 + 2 X^4$. -/
theorem radix9_P_poly_eq :
    let U : ℚ[X] := X ^ 2
    let V : ℚ[X] := U * (X + C 2 * U)
    C (3 / 20 : ℚ) * X + C 2 * U + V =
      C (3 / 20 : ℚ) * X + C 2 * X ^ 2 + X ^ 3 + C 2 * X ^ 4 := by
  dsimp only
  simp only [map_ofNat]
  ring

/-- Polynomial identity for Step 3 factor $Q$:
$\frac{11}{40} X - \frac{1}{8} X^2 + \frac{1}{4}(X^3 + 2 X^4)
= \frac{11}{40} X - \frac{1}{8} X^2 + \frac{1}{4} X^3 + \frac{1}{2} X^4$. -/
theorem radix9_Q_poly_eq :
    let U : ℚ[X] := X ^ 2
    let V : ℚ[X] := U * (X + C 2 * U)
    C (11 / 40 : ℚ) * X - C (1 / 8 : ℚ) * U + C (1 / 4 : ℚ) * V =
      C (11 / 40 : ℚ) * X - C (1 / 8 : ℚ) * X ^ 2 + C (1 / 4 : ℚ) * X ^ 3 +
        C (1 / 2 : ℚ) * X ^ 4 := by
  dsimp only
  have h1 : (C (1 / 4 : ℚ) : ℚ[X]) * C (2 : ℚ) = C (1 / 2 : ℚ) := by
    rw [← map_mul]; norm_num
  linear_combination X ^ 4 * h1

/-- Convolution identity from the proof of Theorem 3.1 (`src/kernel.tex:38-44`):
$P \cdot Q = \frac{33}{800} X^2 + \frac{17}{32} X^3 + \frac{1}{16} X^4 + X^5 + X^6 + X^7 + X^8$,
producing coefficient $1$ directly on degrees $5$ through $8$. -/
theorem radix9_W_poly_eq :
    let U : ℚ[X] := X ^ 2
    let V : ℚ[X] := U * (X + C 2 * U)
    let P : ℚ[X] := C (3 / 20 : ℚ) * X + C 2 * U + V
    let Q : ℚ[X] := C (11 / 40 : ℚ) * X - C (1 / 8 : ℚ) * U + C (1 / 4 : ℚ) * V
    P * Q = C (33 / 800 : ℚ) * X ^ 2 + C (17 / 32 : ℚ) * X ^ 3 + C (1 / 16 : ℚ) * X ^ 4 +
      X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8 := by
  dsimp only
  have h800 : (800 : ℚ[X]) * C (1 / 800 : ℚ) = 1 := by
    rw [← map_ofNat C 800, ← map_mul]; norm_num
  rw [C_eq_mul_C_inv800 (3 / 20) 120 (by norm_num),
    C_eq_mul_C_inv800 (11 / 40) 220 (by norm_num),
    C_eq_mul_C_inv800 (1 / 8) 100 (by norm_num),
    C_eq_mul_C_inv800 (1 / 4) 200 (by norm_num),
    C_eq_mul_C_inv800 (33 / 800) 33 (by norm_num),
    C_eq_mul_C_inv800 (17 / 32) 425 (by norm_num),
    C_eq_mul_C_inv800 (1 / 16) 50 (by norm_num), map_ofNat]
  push_cast
  linear_combination
    ((33 * X ^ 2 - 15 * X ^ 3 + 30 * X ^ 4 + 60 * X ^ 5) * C (1 / 800) +
      X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8) * h800

/-- Polynomial form of Theorem 3.1 (`thm:radix9`): the 3-product radix-9 construction equals
$T_9(X) = \sum_{j=0}^{8} X^j$ in $\mathbb{Q}[X]$. -/
theorem radix9_poly_eq :
    let U : ℚ[X] := X ^ 2
    let V : ℚ[X] := U * (X + C 2 * U)
    let P : ℚ[X] := C (3 / 20 : ℚ) * X + C 2 * U + V
    let Q : ℚ[X] := C (11 / 40 : ℚ) * X - C (1 / 8 : ℚ) * U + C (1 / 4 : ℚ) * V
    let W : ℚ[X] := P * Q
    W + 1 + X + C (767 / 800 : ℚ) * U + C (15 / 32 : ℚ) * V = neumannSeries 9 (X : ℚ[X]) := by
  dsimp only
  have hW := radix9_W_poly_eq
  dsimp only at hW
  rw [hW, neumannSeries_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one]
  have h2 : (C (33 / 800 : ℚ) : ℚ[X]) + C (767 / 800 : ℚ) = 1 := by
    rw [← map_add]; norm_num
  have h3 : (C (17 / 32 : ℚ) : ℚ[X]) + C (15 / 32 : ℚ) = 1 := by
    rw [← map_add]; norm_num
  have h4 : (C (1 / 16 : ℚ) : ℚ[X]) + C (15 / 32 : ℚ) * C (2 : ℚ) = 1 := by
    rw [← map_mul, ← map_add]; norm_num
  linear_combination X ^ 2 * h2 + X ^ 3 * h3 + X ^ 4 * h4

/-- Expansion of factor $P$ in any $\mathbb{Q}$-algebra (proof of Theorem 3.1). -/
theorem radix9_P_expand {A : Type*} [Ring A] [Algebra ℚ A] (B : A) :
    let U := B ^ 2
    let V := U * (B + (2 : ℚ) • U)
    (3 / 20 : ℚ) • B + (2 : ℚ) • U + V =
      (3 / 20 : ℚ) • B + (2 : ℚ) • B ^ 2 + B ^ 3 + (2 : ℚ) • B ^ 4 := by
  have h := congrArg (Polynomial.aeval B) radix9_P_poly_eq
  simpa [map_add, map_mul, map_pow, Algebra.smul_def] using h

/-- Expansion of factor $Q$ in any $\mathbb{Q}$-algebra (proof of Theorem 3.1). -/
theorem radix9_Q_expand {A : Type*} [Ring A] [Algebra ℚ A] (B : A) :
    let U := B ^ 2
    let V := U * (B + (2 : ℚ) • U)
    (11 / 40 : ℚ) • B - (1 / 8 : ℚ) • U + (1 / 4 : ℚ) • V =
      (11 / 40 : ℚ) • B - (1 / 8 : ℚ) • B ^ 2 + (1 / 4 : ℚ) • B ^ 3 + (1 / 2 : ℚ) • B ^ 4 := by
  have h := congrArg (Polynomial.aeval B) radix9_Q_poly_eq
  simpa [map_add, map_sub, map_mul, map_pow, Algebra.smul_def] using h

/-- Expansion of product $W = P \cdot Q$ in any $\mathbb{Q}$-algebra (proof of Theorem 3.1). -/
theorem radix9_W_expand {A : Type*} [Ring A] [Algebra ℚ A] (B : A) :
    let U := B ^ 2
    let V := U * (B + (2 : ℚ) • U)
    let P := (3 / 20 : ℚ) • B + (2 : ℚ) • U + V
    let Q := (11 / 40 : ℚ) • B - (1 / 8 : ℚ) • U + (1 / 4 : ℚ) • V
    P * Q =
      (33 / 800 : ℚ) • B ^ 2 + (17 / 32 : ℚ) • B ^ 3 + (1 / 16 : ℚ) • B ^ 4 +
        B ^ 5 + B ^ 6 + B ^ 7 + B ^ 8 := by
  have h := congrArg (Polynomial.aeval B) radix9_W_poly_eq
  simpa [map_add, map_sub, map_mul, map_pow, Algebra.smul_def] using h

/-- Theorem 3.1 (`thm:radix9`, Radix-9 kernel in 3 products): in any $\mathbb{Q}$-algebra $A$,
the 5-step construction using 3 non-scalar products $U = B^2$, $V = U(B + 2U)$, $W = P \cdot Q$
computes $T_9(B) = 1 + B + \cdots + B^8$ exactly. -/
theorem radix9_kernel_eq {A : Type*} [Ring A] [Algebra ℚ A] (B : A) :
    let U := B ^ 2
    let V := U * (B + (2 : ℚ) • U)
    let P := (3 / 20 : ℚ) • B + (2 : ℚ) • U + V
    let Q := (11 / 40 : ℚ) • B - (1 / 8 : ℚ) • U + (1 / 4 : ℚ) • V
    let W := P * Q
    W + 1 + B + (767 / 800 : ℚ) • U + (15 / 32 : ℚ) • V = neumannSeries 9 B := by
  have h := congrArg (Polynomial.aeval B) radix9_poly_eq
  simpa [map_add, map_sub, map_mul, map_pow, aeval_neumannSeries_X, Algebra.smul_def] using h

/-- Real-matrix specialization of Theorem 3.1 (`thm:radix9`) for
$B \in \mathbb{R}^{\iota \times \iota}$. -/
theorem radix9_kernel_matrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) :
    let U := B ^ 2
    let V := U * (B + (2 : ℝ) • U)
    let P := (3 / 20 : ℝ) • B + (2 : ℝ) • U + V
    let Q := (11 / 40 : ℝ) • B - (1 / 8 : ℝ) • U + (1 / 4 : ℝ) • V
    let W := P * Q
    W + 1 + B + (767 / 800 : ℝ) • U + (15 / 32 : ℝ) • V = neumannSeries 9 B := by
  have h := radix9_kernel_eq B
  have hsmul : ∀ (q : ℚ) (M : Matrix ι ι ℝ), q • M = (q : ℝ) • M := fun q M =>
    (algebraMap_smul ℝ q M).symm
  simpa only [hsmul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h

/-! ### Explicit 3-Product Circuit and Optimality $\mu_9 = 3$ -/

/-- Explicit 3-product straight-line circuit realizing Theorem 3.1 (`thm:radix9`) over any
commutative $\mathbb{Q}$-algebra $R$.
The basis elements are $[1, X, U, V, W]$ with $U = X^2$, $V = U(X + 2U)$, $W = P \cdot Q$. -/
def radix9Circuit (R : Type*) [CommRing R] [Algebra ℚ R] : PolyEvalCircuit R 3 where
  chain :=
    let c1 : MulChain R 1 := MulChain.mul MulChain.base ![0, 1] ![0, 1]
    let c2 : MulChain R 2 := MulChain.mul c1 ![0, 0, 1] ![0, 1, algebraMap ℚ R 2]
    MulChain.mul c2
      ![0, algebraMap ℚ R (3 / 20), algebraMap ℚ R 2, 1]
      ![0, algebraMap ℚ R (11 / 40), algebraMap ℚ R (-1 / 8), algebraMap ℚ R (1 / 4)]
  out := ![1, 1, algebraMap ℚ R (767 / 800), algebraMap ℚ R (15 / 32), 1]

/-- The 3-product radix-9 circuit evaluates to $T_9(X) = \sum_{j=0}^{8} X^j$ in $R[X]$. -/
theorem evalCircuit_radix9Circuit {R : Type*} [CommRing R] [Algebra ℚ R] :
    evalCircuit (radix9Circuit R) = neumannSeries 9 (X : R[X]) := by
  let c1 : MulChain R 1 := MulChain.mul MulChain.base ![0, 1] ![0, 1]
  let c2 : MulChain R 2 := MulChain.mul c1 ![0, 0, 1] ![0, 1, algebraMap ℚ R 2]
  let c3 : MulChain R 3 := MulChain.mul c2
    ![0, algebraMap ℚ R (3 / 20), algebraMap ℚ R 2, 1]
    ![0, algebraMap ℚ R (11 / 40), algebraMap ℚ R (-1 / 8), algebraMap ℚ R (1 / 4)]
  let U : R[X] := X ^ 2
  let V : R[X] := U * (X + C (algebraMap ℚ R 2) * U)
  let P : R[X] := C (algebraMap ℚ R (3 / 20)) * X + C (algebraMap ℚ R 2) * U + V
  let Q : R[X] :=
    C (algebraMap ℚ R (11 / 40)) * X - C (algebraMap ℚ R (1 / 8)) * U +
      C (algebraMap ℚ R (1 / 4)) * V
  let W : R[X] := P * Q
  have hc1 : evalChain c1 = ![1, X, U] := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [evalChain_mul, Fin.snoc_last, evalChain_base, Fin.sum_univ_two]
      simp [U, pow_two]
    · rw [evalChain_mul, Fin.snoc_castSucc, evalChain_base]
      fin_cases j <;> rfl
  have hc2 : evalChain c2 = ![1, X, U, V] := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [evalChain_mul, Fin.snoc_last, hc1]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_succ, map_zero, zero_mul, zero_add, add_zero, map_one, one_mul]
      rfl
    · rw [evalChain_mul, Fin.snoc_castSucc, hc1]
      fin_cases j <;> rfl
  have hc3 : evalChain c3 = ![1, X, U, V, W] := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [evalChain_mul, Fin.snoc_last, hc2]
      have hneg : algebraMap ℚ R (-1 / 8) = -algebraMap ℚ R (1 / 8) := by
        rw [neg_div, map_neg]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_succ, hneg, map_zero, zero_mul, zero_add, add_zero, map_one, one_mul,
        map_neg]
      change _ = W
      dsimp only [W, P, Q]
      ring
    · rw [evalChain_mul, Fin.snoc_castSucc, hc2]
      fin_cases j <;> rfl
  have hpoly :
      evalCircuit (radix9Circuit R) =
        Polynomial.mapRingHom (algebraMap ℚ R) (neumannSeries 9 (X : ℚ[X])) := by
    rw [← radix9_poly_eq, evalCircuit_def]
    change ∑ i, C ((radix9Circuit R).out i) * evalChain c3 i = _
    rw [hc3]
    simp only [radix9Circuit, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero, map_one, one_mul,
      Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, W, P, Q, V, U]
    ring
  rw [hpoly, map_neumannSeries, Polynomial.coe_mapRingHom, Polynomial.map_X]

/-- Algebra evaluation of `radix9Circuit` computes $T_9(B)$ in 3 algebra products. -/
theorem evalCircuitAlg_radix9Circuit {R A : Type*} [CommRing R] [Algebra ℚ R]
    [Ring A] [Algebra R A] (B : A) :
    evalCircuitAlg (radix9Circuit R) B = neumannSeries 9 B := by
  rw [evalCircuitAlg_eq_aeval, evalCircuit_radix9Circuit, aeval_neumannSeries_X]

/-- Upper bound: $T_9(X)$ can be evaluated using 3 non-scalar multiplications. -/
theorem hasMulCost_radix9 {R : Type*} [CommRing R] [Algebra ℚ R] :
    HasMulCost 3 (neumannSeries 9 (X : R[X])) :=
  (hasMulCost_iff 3 _).mpr ⟨radix9Circuit R, evalCircuit_radix9Circuit⟩

/-- Exact optimality of the radix-9 kernel: $\mu_9 = 3$ over any nontrivial commutative
$\mathbb{Q}$-algebra (matching the degree-doubling lower bound $\lceil \log_2 8 \rceil = 3$). -/
theorem minMulCost_radix9 {R : Type*} [CommRing R] [Algebra ℚ R] [Nontrivial R] :
    minMulCost (neumannSeries 9 (X : R[X])) = 3 :=
  le_antisymm (minMulCost_le_of_hasMulCost hasMulCost_radix9) three_le_minMulCost_radix9

/-! ### Remark 3.2: Rational Coefficients with Denominators Dividing 800 -/

private lemma rat_den_dvd_of_div (a : ℤ) (b : ℕ) (hb : b ∣ 800) :
    ((a : ℚ) / (b : ℚ)).den ∣ 800 := by
  have h : (((a : ℚ) / (b : ℚ)).den : ℤ) ∣ (b : ℤ) := by
    simpa [Rat.divInt_eq_div] using Rat.den_dvd a (b : ℤ)
  exact dvd_trans (Int.ofNat_dvd.mp h) hb

/-- Remark 3.2 (`rem:rational`, `src/kernel.tex:46-51`): every rational scalar appearing in the
radix-9 circuit (multiplication weights and output weights) has denominator dividing $800$. -/
theorem radix9_denominators_dvd_800 :
    (∀ i : Fin 5, ((radix9Circuit ℚ).out i).den ∣ 800) ∧
      ((3 / 20 : ℚ).den ∣ 800 ∧ (2 : ℚ).den ∣ 800 ∧ (1 : ℚ).den ∣ 800 ∧
        (11 / 40 : ℚ).den ∣ 800 ∧ (-1 / 8 : ℚ).den ∣ 800 ∧ (1 / 4 : ℚ).den ∣ 800 ∧
        (767 / 800 : ℚ).den ∣ 800 ∧ (15 / 32 : ℚ).den ∣ 800) := by
  have h3_20 : (3 / 20 : ℚ).den ∣ 800 := by
    simpa using rat_den_dvd_of_div 3 20 (by norm_num)
  have h11_40 : (11 / 40 : ℚ).den ∣ 800 := by
    simpa using rat_den_dvd_of_div 11 40 (by norm_num)
  have hm1_8 : (-1 / 8 : ℚ).den ∣ 800 := by
    simpa using rat_den_dvd_of_div (-1) 8 (by norm_num)
  have h1_4 : (1 / 4 : ℚ).den ∣ 800 := by simp
  have h767_800 : (767 / 800 : ℚ).den ∣ 800 := by
    simpa using rat_den_dvd_of_div 767 800 (by norm_num)
  have h15_32 : (15 / 32 : ℚ).den ∣ 800 := by
    simpa using rat_den_dvd_of_div 15 32 (by norm_num)
  refine ⟨fun i => ?_, h3_20, by norm_num, by norm_num, h11_40, hm1_8, h1_4, h767_800, h15_32⟩
  fin_cases i
  · norm_num [radix9Circuit]
  · norm_num [radix9Circuit]
  · simp [radix9Circuit, h767_800]
  · simp [radix9Circuit, h15_32]
  · norm_num [radix9Circuit]

/-- Exact decimal representations stated in the proof of Theorem 3.1 (`src/kernel.tex:39`) and
Appendix A.2 (`src/appendixcoeffs.tex:29-30`). -/
theorem radix9_decimal_identities :
    (767 / 800 : ℚ) = 0.95875 ∧ (15 / 32 : ℚ) = 0.46875 ∧
      (3 / 20 : ℚ) = 0.15 ∧ (11 / 40 : ℚ) = 0.275 ∧
      (-1 / 8 : ℚ) = -0.125 ∧ (1 / 4 : ℚ) = 0.25 ∧ (1 / 2 : ℚ) = 0.5 := by
  norm_num

/-! ### Asymptotic Rate and Savings over Binary and Quinary Splitting -/

/-- Tight bounds on the radix-9 asymptotic coefficient:
$5 / \log_2 9 \in (1.577, 1.578)$ (rounded to $1.58$ in Section 3). -/
theorem asympCoeff_radix9_bounds :
    (1.577 : ℝ) < asympCoeff 9 5 ∧ asympCoeff 9 5 < 1.578 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have hlogb : 0 < Real.logb 2 9 := div_pos hlog9 hlog2
  rw [asympCoeff_def]
  push_cast
  constructor
  · rw [lt_div_iff₀ hlogb, Real.logb, mul_div_assoc', div_lt_iff₀ hlog2]
    have hpow : (9 : ℝ) ^ (47 : ℕ) < (2 : ℝ) ^ (149 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  · rw [div_lt_iff₀ hlogb, Real.logb, mul_div_assoc', lt_div_iff₀ hlog2]
    have hpow : (2 : ℝ) ^ (187 : ℕ) < (9 : ℝ) ^ (59 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith

/-- Motivation bound (`src/kernel.tex:9-11`): beating the quinary rate $1.72$ at radix $9$
requires per-step cost $C(9) \le 5$, hence $\mu_9 = C(9) - 2 \le 3$. -/
theorem radix9_cost_le_five_of_lt_quinary {C : ℕ} (h : asympCoeff 9 C < 1.72) : C ≤ 5 := by
  by_contra hgt
  have h6 : (6 : ℝ) ≤ (C : ℝ) := by exact_mod_cast (show 6 ≤ C by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have hlogb : 0 < Real.logb 2 9 := div_pos hlog9 hlog2
  have hge : (1.72 : ℝ) < asympCoeff 9 6 := by
    rw [asympCoeff_def]
    push_cast
    rw [lt_div_iff₀ hlogb, Real.logb, mul_div_assoc', div_lt_iff₀ hlog2]
    have hpow : (9 : ℝ) ^ (43 : ℕ) < (2 : ℝ) ^ (150 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hmono : asympCoeff 9 6 ≤ asympCoeff 9 C := by
    rw [asympCoeff_def, asympCoeff_def]
    exact div_le_div_of_nonneg_right h6 hlogb.le
  linarith

/-- Radix-9 strictly improves on quinary splitting: $5 / \log_2 9 < 4 / \log_2 5$. -/
theorem asympCoeff_radix9_lt_quinary : asympCoeff 9 5 < asympCoeff 5 4 := by
  linarith [asympCoeff_radix9_bounds.2, asympCoeff_quinary_bounds.1]

/-- Radix-9 strictly improves on binary splitting: $5 / \log_2 9 < 2 / \log_2 2$. -/
theorem asympCoeff_radix9_lt_binary : asympCoeff 9 5 < asympCoeff 2 2 := by
  linarith [asympCoeff_radix9_bounds.2, asympCoeff_two_two]

/-- Relative product savings of radix-9 over binary splitting (`src/kernel.tex:56-57`):
$1 - (5 / \log_2 9) / 2 \in (0.21, 0.22)$ (a 21% improvement). -/
theorem radix9_savings_over_binary :
    (0.21 : ℝ) < 1 - asympCoeff 9 5 / asympCoeff 2 2 ∧
      1 - asympCoeff 9 5 / asympCoeff 2 2 < 0.22 := by
  rw [asympCoeff_two_two]
  constructor <;> linarith [asympCoeff_radix9_bounds.1, asympCoeff_radix9_bounds.2]

/-- Relative product savings of radix-9 over quinary splitting (`src/kernel.tex:57`):
$1 - (5 / \log_2 9) / (4 / \log_2 5) \in (0.08, 0.09)$ (an 8% improvement). -/
theorem radix9_savings_over_quinary :
    (0.08 : ℝ) < 1 - asympCoeff 9 5 / asympCoeff 5 4 ∧
      1 - asympCoeff 9 5 / asympCoeff 5 4 < 0.09 := by
  have hq_lo := asympCoeff_quinary_bounds.1
  have hq_hi := asympCoeff_quinary_bounds.2
  have h9_lo := asympCoeff_radix9_bounds.1
  have h9_hi := asympCoeff_radix9_bounds.2
  have hq_pos : 0 < asympCoeff 5 4 := by linarith
  constructor
  · have hdiv : asympCoeff 9 5 / asympCoeff 5 4 < 0.92 := by
      rw [div_lt_iff₀ hq_pos]
      linarith
    linarith
  · have hdiv : (0.91 : ℝ) < asympCoeff 9 5 / asympCoeff 5 4 := by
      rw [lt_div_iff₀ hq_pos]
      linarith
    linarith

end Papers.arxiv_2602_11843

end
