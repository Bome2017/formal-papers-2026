module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wadim Zudilin, "A supercongruence fantasy on
   Fibonacci and Lucas (after Guillera)", arXiv:2602.06679 (v1),
   https://arxiv.org/abs/2602.06679v1. Original paper copyright (c) 2026 Wadim Zudilin, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2602_06679.Defs

/-!
# Algebraic Sequences, Binet Formulas, and Recurrence Orders

This module formalizes the golden-ratio identities, Fibonacci and Lucas Binet decompositions,
Pell--Lucas parameter $\rho = (\sqrt{3} - \sqrt{2})^2 = 5 - 2\sqrt{6}$ and companion sequences
$U_n, V_n$, second-order constant-coefficient linear recurrences, order-$1$ versus higher-order
recursion comparisons (including concrete instantiations on all eight Fibonacci, Lucas, and
Pell--Lucas sequences), order-$1$ rational-coefficient recurrences for the hypergeometric inputs,
and Apéry's order-$2$ versus order-$1$ polynomial-coefficient recurrence from Wadim Zudilin,
*A supercongruence fantasy on Fibonacci and Lucas (after Guillera)*, `arXiv:2602.06679v1`.

## Main declarations

* Golden ratio and conjugate identities: `neg_one_div_goldenRatio_eq_goldenConj`,
  `one_div_goldenRatio_eq_neg_goldenConj`, `goldenRatio_pow_eight`, `goldenConj_pow_eight`,
  `goldenRatio_pow_fifteen`, `goldenConj_pow_fifteen`.
* Lucas and Fibonacci numbers and Binet decompositions: `coe_lucas_eq_lucasV`, `lucas_eight`,
  `fib_eight`, `lucas_fifteen`, `fib_fifteen`, `coe_lucas_eq`, `goldenRatio_pow_eq_fib_lucas`,
  `goldenConj_pow_eq_fib_lucas`.
* Pell--Lucas parameter `ρ` and companion sequences `U_n, V_n`: `zudilinRho_eq`,
  `zudilinRho_poly_eq_zero`, `zudilinU_nonneg`, `two_mul_zudilinV_eq_lucasV`, `zudilinV_pos`,
  `coe_zudilinU_eq`, `coe_zudilinV_eq`, `zudilinRho_even_pow_eq`.
* Second-order `LinearRecurrence.orderTwo` solutions (over `ℤ` and `ℚ`):
  `isSolution_orderTwo_fib`, `isSolution_orderTwo_lucas`, `isSolution_orderTwo_fib_eight_mul`,
  `isSolution_orderTwo_lucas_eight_mul`, `isSolution_orderTwo_fib_fifteen_mul`,
  `isSolution_orderTwo_lucas_fifteen_mul`, `isSolution_orderTwo_zudilinU`,
  `isSolution_orderTwo_zudilinV`, `isSolution_orderTwo_rat_fib`,
  `isSolution_orderTwo_rat_lucas`, `isSolution_orderTwo_rat_fib_eight_mul`,
  `isSolution_orderTwo_rat_lucas_eight_mul`, `isSolution_orderTwo_rat_fib_fifteen_mul`,
  `isSolution_orderTwo_rat_lucas_fifteen_mul`, `isSolution_orderTwo_rat_zudilinU`,
  `isSolution_orderTwo_rat_zudilinV`.
* Order-`1` versus higher-order recursions: `isSolution_orderOne_pow`,
  `pow_succ_eq_mul_of_ne_zero`, `order_gt_one_of_isSolution_of_not_orderOne`,
  `not_exists_orderOne_fib`, `not_exists_orderOne_lucas`, `not_exists_orderOne_fib_eight_mul`,
  `not_exists_orderOne_lucas_eight_mul`, `not_exists_orderOne_fib_fifteen_mul`,
  `not_exists_orderOne_lucas_fifteen_mul`, `not_exists_orderOne_zudilinU`,
  `not_exists_orderOne_zudilinV`, `order_gt_one_fib`, `order_gt_one_lucas`,
  `order_gt_one_fib_eight_mul`, `order_gt_one_lucas_eight_mul`, `order_gt_one_fib_fifteen_mul`,
  `order_gt_one_lucas_fifteen_mul`, `order_gt_one_zudilinU`, `order_gt_one_zudilinV`.
* Hypergeometric order-`1` recurrences and Apéry order-`2` vs order-`1` polynomial recurrence:
  `hypergeomInputCube_pos`, `hypergeomInputCube_succ`, `hypergeomInputCube_succ_div`,
  `hypergeomInputQuint_ne_zero`, `hypergeomInputQuint_succ`, `hypergeomInputQuint_succ_div`,
  `aperyNumber_poly_recurrence_order_two_and_not_order_one`,
  `not_exists_eventually_poly_orderOne_aperyNumber`,
  `not_exists_eventually_rat_orderOne_aperyNumber`.

## Source correspondence

* `2026-02-05_fibolucas.tex` (`arXiv:2602.06679v1`):
  * Line 54: `neg_one_div_goldenRatio_eq_goldenConj`, `one_div_goldenRatio_eq_neg_goldenConj`,
    `goldenRatio_pow_eight`, `goldenConj_pow_eight`, `goldenRatio_pow_fifteen`,
    `goldenConj_pow_fifteen`.
  * Lines 71--76: `coe_lucas_eq`, `goldenRatio_pow_eq_fib_lucas`, `goldenConj_pow_eq_fib_lucas`.
  * Lines 145--157: `isSolution_orderTwo_fib` through `isSolution_orderTwo_zudilinV`,
    `isSolution_orderOne_pow`, `pow_succ_eq_mul_of_ne_zero`,
    `order_gt_one_of_isSolution_of_not_orderOne`, `not_exists_orderOne_fib` through
    `not_exists_orderOne_zudilinV`, `order_gt_one_fib` through `order_gt_one_zudilinV`.
  * Lines 159--166: `hypergeomInputCube_pos`, `hypergeomInputCube_succ`,
    `hypergeomInputCube_succ_div`, `hypergeomInputQuint_ne_zero`, `hypergeomInputQuint_succ`,
    `hypergeomInputQuint_succ_div`, `aperyNumber_poly_recurrence_order_two_and_not_order_one`,
    `not_exists_eventually_poly_orderOne_aperyNumber`,
    `not_exists_eventually_rat_orderOne_aperyNumber`.
  * Lines 171 and 176--180: `zudilinRho_eq`, `zudilinRho_poly_eq_zero`, `zudilinU_nonneg`,
    `two_mul_zudilinV_eq_lucasV`, `zudilinV_pos`, `coe_zudilinU_eq`, `coe_zudilinV_eq`,
    `zudilinRho_even_pow_eq`.
-/

public section

namespace Papers.arxiv_2602_06679

open PaperLib

/-! ### 1. Golden ratio, algebraic conjugate, and exact powers -/

/-- The negative reciprocal `-1 / φ` of the golden ratio `φ = (1 + √5) / 2` equals its algebraic
conjugate `ψ = (1 - √5) / 2`. -/
theorem neg_one_div_goldenRatio_eq_goldenConj : -1 / Real.goldenRatio = Real.goldenConj := by
  rw [neg_div, one_div, Real.inv_goldenRatio, neg_neg]

/-- The reciprocal `1 / φ` of the golden ratio `φ = (1 + √5) / 2` equals `-ψ = (√5 - 1) / 2`. -/
theorem one_div_goldenRatio_eq_neg_goldenConj : 1 / Real.goldenRatio = -Real.goldenConj := by
  rw [one_div, Real.inv_goldenRatio]

/-- Exact evaluation `φ ^ 8 = (47 + 21 √5) / 2` for the golden ratio `φ = (1 + √5) / 2`. -/
theorem goldenRatio_pow_eight : Real.goldenRatio ^ 8 = (47 + 21 * Real.sqrt 5) / 2 := by
  have hf8 : (Nat.fib 8 : ℝ) = 21 := by norm_num
  have hf7 : (Nat.fib 7 : ℝ) = 13 := by norm_num
  rw [← Real.goldenRatio_mul_fib_succ_add_fib 7, hf8, hf7, Real.goldenRatio]
  ring

/-- Exact evaluation `ψ ^ 8 = (47 - 21 √5) / 2` for the golden conjugate `ψ = (1 - √5) / 2`. -/
theorem goldenConj_pow_eight : Real.goldenConj ^ 8 = (47 - 21 * Real.sqrt 5) / 2 := by
  have hf8 : (Nat.fib 8 : ℝ) = 21 := by norm_num
  have hf7 : (Nat.fib 7 : ℝ) = 13 := by norm_num
  rw [← Real.goldenConj_mul_fib_succ_add_fib 7, hf8, hf7, Real.goldenConj]
  ring

/-- Exact evaluation `φ ^ 15 = (1364 + 610 √5) / 2` for the golden ratio `φ = (1 + √5) / 2`. -/
theorem goldenRatio_pow_fifteen : Real.goldenRatio ^ 15 = (1364 + 610 * Real.sqrt 5) / 2 := by
  have hf15 : (Nat.fib 15 : ℝ) = 610 := by norm_num
  have hf14 : (Nat.fib 14 : ℝ) = 377 := by norm_num
  rw [← Real.goldenRatio_mul_fib_succ_add_fib 14, hf15, hf14, Real.goldenRatio]
  ring

/-- Exact evaluation `ψ ^ 15 = (1364 - 610 √5) / 2` for the golden conjugate `ψ = (1 - √5) / 2`. -/
theorem goldenConj_pow_fifteen : Real.goldenConj ^ 15 = (1364 - 610 * Real.sqrt 5) / 2 := by
  have hf15 : (Nat.fib 15 : ℝ) = 610 := by norm_num
  have hf14 : (Nat.fib 14 : ℝ) = 377 := by norm_num
  rw [← Real.goldenConj_mul_fib_succ_add_fib 14, hf15, hf14, Real.goldenConj]
  ring

/-! ### 2. Lucas numbers, Fibonacci numbers, and Binet decompositions -/

private lemma cast_lucas_eq_lucasV {R : Type*} [CommRing R] (n : ℕ) :
    (Nat.lucas n : R) = LinearRecurrence.lucasV (1 : R) (-1) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [Nat.lucas_add_two, Nat.cast_add, ih0, ih1, LinearRecurrence.lucasV_add_two]; ring

/-- Integer bridge identifying `Nat.lucas n` with `LinearRecurrence.lucasV (1 : ℤ) (-1) n`. -/
theorem coe_lucas_eq_lucasV (n : ℕ) :
    (Nat.lucas n : ℤ) = LinearRecurrence.lucasV (1 : ℤ) (-1) n :=
  cast_lucas_eq_lucasV n

/-- Exact value `L_8 = 47`. -/
theorem lucas_eight : Nat.lucas 8 = 47 := by
  rw [Nat.lucas_succ_eq_fib_add_fib_add_two 7]; norm_num

/-- Exact value `F_8 = 21`. -/
theorem fib_eight : Nat.fib 8 = 21 := by norm_num

/-- Exact value `L_{15} = 1364`. -/
theorem lucas_fifteen : Nat.lucas 15 = 1364 := by
  rw [Nat.lucas_succ_eq_fib_add_fib_add_two 14]; norm_num

/-- Exact value `F_{15} = 610`. -/
theorem fib_fifteen : Nat.fib 15 = 610 := by norm_num

/-- **Binet formula for the Lucas numbers.** `(Nat.lucas n : ℝ) = φ ^ n + ψ ^ n`. -/
theorem coe_lucas_eq (n : ℕ) :
    (Nat.lucas n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n := by
  rw [cast_lucas_eq_lucasV]
  have h := LinearRecurrence.lucasV_eq_add_pow Real.goldenRatio Real.goldenConj n
  rwa [Real.goldenRatio_add_goldenConj, Real.goldenRatio_mul_goldenConj] at h

/-- Decomposition `φ ^ n = (L_n + √5 F_n) / 2` of powers of the golden ratio. -/
theorem goldenRatio_pow_eq_fib_lucas (n : ℕ) :
    Real.goldenRatio ^ n = ((Nat.lucas n : ℝ) + Real.sqrt 5 * (Nat.fib n : ℝ)) / 2 := by
  have hs5 : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [coe_lucas_eq, Real.coe_fib_eq, mul_div_cancel₀ _ hs5]; ring

/-- Decomposition `ψ ^ n = (L_n - √5 F_n) / 2` of powers of the golden conjugate. -/
theorem goldenConj_pow_eq_fib_lucas (n : ℕ) :
    Real.goldenConj ^ n = ((Nat.lucas n : ℝ) - Real.sqrt 5 * (Nat.fib n : ℝ)) / 2 := by
  have hs5 : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [coe_lucas_eq, Real.coe_fib_eq, mul_div_cancel₀ _ hs5]; ring

/-! ### 3. Pell--Lucas parameter `ρ = (√3 - √2)²` and companion sequences `U_n, V_n` -/

/-- Radical simplification `ρ = 5 - 2 √6`. -/
theorem zudilinRho_eq : zudilinRho = 5 - 2 * Real.sqrt 6 := by
  rw [zudilinRho_def]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  calc (Real.sqrt 3 - Real.sqrt 2) ^ 2
      = Real.sqrt 3 ^ 2 - 2 * (Real.sqrt 3 * Real.sqrt 2) + Real.sqrt 2 ^ 2 := by ring
    _ = 5 - 2 * Real.sqrt 6 := by rw [h3, h2, h6]; ring

/-- `zudilinRho` is a root of the quadratic polynomial `1 - 10 t + t ^ 2`. -/
theorem zudilinRho_poly_eq_zero : 1 - 10 * zudilinRho + zudilinRho ^ 2 = 0 := by
  rw [zudilinRho_eq]
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  calc 1 - 10 * (5 - 2 * Real.sqrt 6) + (5 - 2 * Real.sqrt 6) ^ 2
      = -24 + 4 * Real.sqrt 6 ^ 2 := by ring
    _ = 0 := by rw [h6]; norm_num

private lemma zudilinU_nonneg_and_mono (n : ℕ) :
    0 ≤ zudilinU n ∧ zudilinU n ≤ zudilinU (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => exact ⟨ih.2.trans' ih.1, by rw [zudilinU_add_two]; omega⟩

/-- Non-negativity `0 ≤ U_n` for all `n : ℕ`. -/
theorem zudilinU_nonneg (n : ℕ) : 0 ≤ zudilinU n := (zudilinU_nonneg_and_mono n).1

/-- Bridge `2 * V_n = LinearRecurrence.lucasV 98 1 n`. -/
theorem two_mul_zudilinV_eq_lucasV (n : ℕ) :
    2 * zudilinV n = LinearRecurrence.lucasV (98 : ℤ) 1 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 => rw [zudilinV_add_two, LinearRecurrence.lucasV_add_two, ← ih1, ← ih0]; ring

private lemma zudilinV_pos_and_mono (n : ℕ) :
    0 < zudilinV n ∧ zudilinV n ≤ zudilinV (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => exact ⟨lt_of_lt_of_le ih.1 ih.2, by rw [zudilinV_add_two]; omega⟩

/-- Strict positivity `0 < V_n` for all `n : ℕ`. -/
theorem zudilinV_pos (n : ℕ) : 0 < zudilinV n := (zudilinV_pos_and_mono n).1

private lemma cast_zudilinU_eq_lucasU {R : Type*} [CommRing R] (n : ℕ) :
    (zudilinU n : R) = LinearRecurrence.lucasU (98 : R) 1 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [zudilinU_add_two, Int.cast_sub, Int.cast_mul, ih0, ih1, LinearRecurrence.lucasU_add_two]
    push_cast; ring

private lemma two_mul_cast_zudilinV_eq_lucasV {R : Type*} [CommRing R] (n : ℕ) :
    2 * (zudilinV n : R) = LinearRecurrence.lucasV (98 : R) 1 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [zudilinV_one, LinearRecurrence.lucasV_one]; norm_num
  | more n ih0 ih1 =>
    rw [zudilinV_add_two, LinearRecurrence.lucasV_add_two]; push_cast
    linear_combination 98 * ih1 - ih0

private lemma zudilin_roots_sum_mul_diff :
    ((5 + 2 * Real.sqrt 6) ^ 2 + (5 - 2 * Real.sqrt 6) ^ 2 = (98 : ℝ)) ∧
      ((5 + 2 * Real.sqrt 6) ^ 2 * (5 - 2 * Real.sqrt 6) ^ 2 = (1 : ℝ)) ∧
      ((5 + 2 * Real.sqrt 6) ^ 2 - (5 - 2 * Real.sqrt 6) ^ 2 = 40 * Real.sqrt 6) := by
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  refine ⟨by linear_combination 8 * h6, ?_, by ring⟩
  calc (5 + 2 * Real.sqrt 6) ^ 2 * (5 - 2 * Real.sqrt 6) ^ 2
      = (25 - 4 * Real.sqrt 6 ^ 2) ^ 2 := by ring
    _ = 1 := by rw [h6]; norm_num

/-- **Closed-form Binet formula for `zudilinU`.** -/
theorem coe_zudilinU_eq (n : ℕ) :
    (zudilinU n : ℝ) =
      ((5 + 2 * Real.sqrt 6) ^ (2 * n) - (5 - 2 * Real.sqrt 6) ^ (2 * n)) /
        (40 * Real.sqrt 6) := by
  obtain ⟨hsum, hmul, hdiff⟩ := zudilin_roots_sum_mul_diff
  have hsub := LinearRecurrence.sub_mul_lucasU_eq_sub_pow
    ((5 + 2 * Real.sqrt 6) ^ 2) ((5 - 2 * Real.sqrt 6) ^ 2) n
  rw [hsum, hmul, hdiff, ← cast_zudilinU_eq_lucasU, ← pow_mul, ← pow_mul] at hsub
  have hne : (40 : ℝ) * Real.sqrt 6 ≠ 0 := by positivity
  rw [eq_div_iff hne, mul_comm]; exact hsub

/-- **Closed-form Binet formula for `zudilinV`.** -/
theorem coe_zudilinV_eq (n : ℕ) :
    (zudilinV n : ℝ) =
      ((5 + 2 * Real.sqrt 6) ^ (2 * n) + (5 - 2 * Real.sqrt 6) ^ (2 * n)) / 2 := by
  obtain ⟨hsum, hmul, _⟩ := zudilin_roots_sum_mul_diff
  have hadd := LinearRecurrence.lucasV_eq_add_pow
    ((5 + 2 * Real.sqrt 6) ^ 2) ((5 - 2 * Real.sqrt 6) ^ 2) n
  rw [hsum, hmul, ← two_mul_cast_zudilinV_eq_lucasV, ← pow_mul, ← pow_mul] at hadd
  linarith

/-- Decomposition `ρ ^ (2 n) = V_n - 20 √6 U_n` of even powers of `ρ = (√3 - √2)²`. -/
theorem zudilinRho_even_pow_eq (n : ℕ) :
    zudilinRho ^ (2 * n) = (zudilinV n : ℝ) - 20 * Real.sqrt 6 * (zudilinU n : ℝ) := by
  have hs6 : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [zudilinRho_eq, coe_zudilinV_eq, coe_zudilinU_eq]; field_simp [hs6]; ring

/-! ### 4. Second-order linear recurrences -/

/-- The Fibonacci sequence `n ↦ (Nat.fib n : ℤ)` solves `LinearRecurrence.orderTwo 1 (-1)`. -/
theorem isSolution_orderTwo_fib :
    (LinearRecurrence.orderTwo (1 : ℤ) (-1)).IsSolution (fun n ↦ (Nat.fib n : ℤ)) := by
  have h : (fun n ↦ (Nat.fib n : ℤ)) = LinearRecurrence.lucasU (1 : ℤ) (-1) :=
    funext fun n ↦ (LinearRecurrence.lucasU_one_neg_one_eq_fib n).symm
  rw [h]; exact LinearRecurrence.isSolution_orderTwo_lucasU (1 : ℤ) (-1)

/-- The Lucas sequence `n ↦ (Nat.lucas n : ℤ)` solves `LinearRecurrence.orderTwo 1 (-1)`. -/
theorem isSolution_orderTwo_lucas :
    (LinearRecurrence.orderTwo (1 : ℤ) (-1)).IsSolution (fun n ↦ (Nat.lucas n : ℤ)) := by
  have h : (fun n ↦ (Nat.lucas n : ℤ)) = LinearRecurrence.lucasV (1 : ℤ) (-1) :=
    funext coe_lucas_eq_lucasV
  rw [h]; exact LinearRecurrence.isSolution_orderTwo_lucasV (1 : ℤ) (-1)

private lemma fib_lucas_mul_rec_real (k n : ℕ) :
    ((Nat.fib (k * (n + 2)) : ℝ) =
      (Nat.lucas k : ℝ) * (Nat.fib (k * (n + 1)) : ℝ) -
        ((-1 : ℝ) ^ k) * (Nat.fib (k * n) : ℝ)) ∧
    ((Nat.lucas (k * (n + 2)) : ℝ) =
      (Nat.lucas k : ℝ) * (Nat.lucas (k * (n + 1)) : ℝ) -
        ((-1 : ℝ) ^ k) * (Nat.lucas (k * n) : ℝ)) := by
  have hprod : Real.goldenRatio ^ k * Real.goldenConj ^ k = (-1 : ℝ) ^ k := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj]
  simp only [Real.coe_fib_eq, coe_lucas_eq, pow_mul, ← hprod]
  constructor <;> ring

/-- The rarefied Fibonacci sequence `F_{8n}` solves `LinearRecurrence.orderTwo 47 1`. -/
theorem isSolution_orderTwo_fib_eight_mul :
    (LinearRecurrence.orderTwo (47 : ℤ) 1).IsSolution (fun n ↦ (Nat.fib (8 * n) : ℤ)) := by
  rw [LinearRecurrence.isSolution_orderTwo_iff]; intro n; apply Int.cast_injective (α := ℝ)
  have h := (fib_lucas_mul_rec_real 8 n).1
  rw [lucas_eight] at h; push_cast at h ⊢; linarith

/-- The rarefied Lucas sequence `L_{8n}` solves `LinearRecurrence.orderTwo 47 1`. -/
theorem isSolution_orderTwo_lucas_eight_mul :
    (LinearRecurrence.orderTwo (47 : ℤ) 1).IsSolution (fun n ↦ (Nat.lucas (8 * n) : ℤ)) := by
  rw [LinearRecurrence.isSolution_orderTwo_iff]; intro n; apply Int.cast_injective (α := ℝ)
  have h := (fib_lucas_mul_rec_real 8 n).2
  rw [lucas_eight] at h; push_cast at h ⊢; linarith

/-- The rarefied Fibonacci sequence `F_{15n}` solves `LinearRecurrence.orderTwo 1364 (-1)`. -/
theorem isSolution_orderTwo_fib_fifteen_mul :
    (LinearRecurrence.orderTwo (1364 : ℤ) (-1)).IsSolution
      (fun n ↦ (Nat.fib (15 * n) : ℤ)) := by
  rw [LinearRecurrence.isSolution_orderTwo_iff]; intro n; apply Int.cast_injective (α := ℝ)
  have h := (fib_lucas_mul_rec_real 15 n).1
  rw [lucas_fifteen] at h; push_cast at h ⊢; linarith

/-- The rarefied Lucas sequence `L_{15n}` solves `LinearRecurrence.orderTwo 1364 (-1)`. -/
theorem isSolution_orderTwo_lucas_fifteen_mul :
    (LinearRecurrence.orderTwo (1364 : ℤ) (-1)).IsSolution
      (fun n ↦ (Nat.lucas (15 * n) : ℤ)) := by
  rw [LinearRecurrence.isSolution_orderTwo_iff]; intro n; apply Int.cast_injective (α := ℝ)
  have h := (fib_lucas_mul_rec_real 15 n).2
  rw [lucas_fifteen] at h; push_cast at h ⊢; linarith

/-- The Pell--Lucas sequence `zudilinU` solves `LinearRecurrence.orderTwo 98 1`. -/
theorem isSolution_orderTwo_zudilinU :
    (LinearRecurrence.orderTwo (98 : ℤ) 1).IsSolution zudilinU := by
  rw [zudilinU_def]
  exact LinearRecurrence.isSolution_orderTwo_lucasU 98 1

/-- The companion Pell--Lucas sequence `zudilinV` solves `LinearRecurrence.orderTwo 98 1`. -/
theorem isSolution_orderTwo_zudilinV :
    (LinearRecurrence.orderTwo (98 : ℤ) 1).IsSolution zudilinV := by
  rw [LinearRecurrence.isSolution_orderTwo_iff]; intro n; rw [zudilinV_add_two, one_mul]

private lemma isSolution_orderTwo_ratCast {p q : ℤ} {u : ℕ → ℤ}
    (hu : (LinearRecurrence.orderTwo p q).IsSolution u) :
    (LinearRecurrence.orderTwo (p : ℚ) (q : ℚ)).IsSolution (fun n ↦ (u n : ℚ)) := by
  rw [LinearRecurrence.isSolution_orderTwo_iff] at hu ⊢
  exact fun n ↦ by simpa only [Int.cast_sub, Int.cast_mul] using congrArg (Int.cast (R := ℚ)) (hu n)

/-- The rational Fibonacci sequence solves `LinearRecurrence.orderTwo (1 : ℚ) (-1)`. -/
theorem isSolution_orderTwo_rat_fib :
    (LinearRecurrence.orderTwo (1 : ℚ) (-1)).IsSolution (fun n ↦ (Nat.fib n : ℚ)) := by
  simpa using isSolution_orderTwo_ratCast isSolution_orderTwo_fib

/-- The rational Lucas sequence solves `LinearRecurrence.orderTwo (1 : ℚ) (-1)`. -/
theorem isSolution_orderTwo_rat_lucas :
    (LinearRecurrence.orderTwo (1 : ℚ) (-1)).IsSolution (fun n ↦ (Nat.lucas n : ℚ)) := by
  simpa using isSolution_orderTwo_ratCast isSolution_orderTwo_lucas

/-- The rational rarefied sequence `F_{8n}` solves `LinearRecurrence.orderTwo (47 : ℚ) 1`. -/
theorem isSolution_orderTwo_rat_fib_eight_mul :
    (LinearRecurrence.orderTwo (47 : ℚ) 1).IsSolution (fun n ↦ (Nat.fib (8 * n) : ℚ)) := by
  simpa using isSolution_orderTwo_ratCast isSolution_orderTwo_fib_eight_mul

/-- The rational rarefied sequence `L_{8n}` solves `LinearRecurrence.orderTwo (47 : ℚ) 1`. -/
theorem isSolution_orderTwo_rat_lucas_eight_mul :
    (LinearRecurrence.orderTwo (47 : ℚ) 1).IsSolution (fun n ↦ (Nat.lucas (8 * n) : ℚ)) := by
  simpa using isSolution_orderTwo_ratCast isSolution_orderTwo_lucas_eight_mul

/-- The rational rarefied sequence `F_{15n}` solves `LinearRecurrence.orderTwo (1364 : ℚ) (-1)`. -/
theorem isSolution_orderTwo_rat_fib_fifteen_mul :
    (LinearRecurrence.orderTwo (1364 : ℚ) (-1)).IsSolution
      (fun n ↦ (Nat.fib (15 * n) : ℚ)) := by
  simpa using isSolution_orderTwo_ratCast isSolution_orderTwo_fib_fifteen_mul

/-- The rational rarefied sequence `L_{15n}` solves `LinearRecurrence.orderTwo (1364 : ℚ) (-1)`. -/
theorem isSolution_orderTwo_rat_lucas_fifteen_mul :
    (LinearRecurrence.orderTwo (1364 : ℚ) (-1)).IsSolution
      (fun n ↦ (Nat.lucas (15 * n) : ℚ)) := by
  simpa using isSolution_orderTwo_ratCast isSolution_orderTwo_lucas_fifteen_mul

/-- The rational Pell--Lucas sequence `U_n` solves `LinearRecurrence.orderTwo (98 : ℚ) 1`. -/
theorem isSolution_orderTwo_rat_zudilinU :
    (LinearRecurrence.orderTwo (98 : ℚ) 1).IsSolution (fun n ↦ (zudilinU n : ℚ)) :=
  isSolution_orderTwo_ratCast isSolution_orderTwo_zudilinU

/-- The rational companion sequence `V_n` solves `LinearRecurrence.orderTwo (98 : ℚ) 1`. -/
theorem isSolution_orderTwo_rat_zudilinV :
    (LinearRecurrence.orderTwo (98 : ℚ) 1).IsSolution (fun n ↦ (zudilinV n : ℚ)) :=
  isSolution_orderTwo_ratCast isSolution_orderTwo_zudilinV

/-! ### 5. Order-`1` versus higher-order recursions -/

/-- For any rational `z : ℚ`, `n ↦ z ^ n` solves the order-`1` recurrence `⟨1, ![z]⟩`. -/
theorem isSolution_orderOne_pow (z : ℚ) :
    (⟨1, ![z]⟩ : LinearRecurrence ℚ).IsSolution (fun n : ℕ ↦ z ^ n) :=
  fun n ↦ by simp [pow_succ, mul_comm]

/-- For any nonzero rational `z ≠ 0`, `a n = z ^ n` is everywhere nonvanishing and satisfies the
order-`1` constant-coefficient recursion `a (n + 1) = z * a n`. -/
theorem pow_succ_eq_mul_of_ne_zero {z : ℚ} (hz : z ≠ 0) :
    (∀ n : ℕ, z ^ n ≠ 0) ∧ ∀ n : ℕ, z ^ (n + 1) = z * z ^ n :=
  ⟨fun n ↦ pow_ne_zero n hz, fun n ↦ pow_succ' z n⟩

private lemma not_exists_orderOne_of_mul_ne_sq {u : ℕ → ℚ} (h : u 0 * u 2 ≠ u 1 ^ 2) :
    ¬ ∃ z : ℚ, ∀ n : ℕ, u (n + 1) = z * u n := by
  rintro ⟨z, hz⟩; apply h; rw [hz 1, hz 0]; ring

/-- Every homogeneous constant-coefficient rational linear recurrence solved by a sequence `u`
with `u 1 ≠ 0` and no order-`1` constant-coefficient recursion has order strictly greater than
`1`. -/
theorem order_gt_one_of_isSolution_of_not_orderOne {u : ℕ → ℚ} (hu1 : u 1 ≠ 0)
    (hno : ¬ ∃ z : ℚ, ∀ n : ℕ, u (n + 1) = z * u n) {E : LinearRecurrence ℚ}
    (hsol : E.IsSolution u) : 1 < E.order := by
  rcases E with ⟨d, c⟩; change 1 < d
  by_contra hle; push Not at hle; interval_cases d
  · exact hu1 (by simpa using hsol 1)
  · exact hno ⟨c 0, fun n ↦ by simpa using hsol n⟩

/-- `F_n` satisfies no order-`1` constant-coefficient rational recursion `u (n + 1) = z * u n`. -/
theorem not_exists_orderOne_fib :
    ¬ ∃ z : ℚ, ∀ n : ℕ, (Nat.fib (n + 1) : ℚ) = z * (Nat.fib n : ℚ) :=
  not_exists_orderOne_of_mul_ne_sq (u := fun n ↦ (Nat.fib n : ℚ)) (by norm_num)

/-- `L_n` satisfies no order-`1` constant-coefficient rational recursion `u (n + 1) = z * u n`. -/
theorem not_exists_orderOne_lucas :
    ¬ ∃ z : ℚ, ∀ n : ℕ, (Nat.lucas (n + 1) : ℚ) = z * (Nat.lucas n : ℚ) :=
  not_exists_orderOne_of_mul_ne_sq (u := fun n ↦ (Nat.lucas n : ℚ))
    (by norm_num [Nat.lucas_zero, Nat.lucas_one, Nat.lucas_two])

/-- `F_{8n}` satisfies no order-`1` constant-coefficient rational recursion. -/
theorem not_exists_orderOne_fib_eight_mul :
    ¬ ∃ z : ℚ, ∀ n : ℕ, (Nat.fib (8 * (n + 1)) : ℚ) = z * (Nat.fib (8 * n) : ℚ) :=
  not_exists_orderOne_of_mul_ne_sq (u := fun n ↦ (Nat.fib (8 * n) : ℚ)) (by norm_num)

/-- `L_{8n}` satisfies no order-`1` constant-coefficient rational recursion. -/
theorem not_exists_orderOne_lucas_eight_mul :
    ¬ ∃ z : ℚ, ∀ n : ℕ, (Nat.lucas (8 * (n + 1)) : ℚ) = z * (Nat.lucas (8 * n) : ℚ) := by
  refine not_exists_orderOne_of_mul_ne_sq (u := fun n ↦ (Nat.lucas (8 * n) : ℚ)) ?_
  have h2q : (Nat.lucas 16 : ℚ) = 2207 := by
    rw [Nat.lucas_succ_eq_fib_add_fib_add_two 15]; norm_num
  simp only [mul_zero, Nat.lucas_zero, mul_one, lucas_eight]
  rw [show 8 * 2 = 16 by rfl, h2q]; norm_num

/-- `F_{15n}` satisfies no order-`1` constant-coefficient rational recursion. -/
theorem not_exists_orderOne_fib_fifteen_mul :
    ¬ ∃ z : ℚ, ∀ n : ℕ, (Nat.fib (15 * (n + 1)) : ℚ) = z * (Nat.fib (15 * n) : ℚ) :=
  not_exists_orderOne_of_mul_ne_sq (u := fun n ↦ (Nat.fib (15 * n) : ℚ)) (by norm_num)

/-- `L_{15n}` satisfies no order-`1` constant-coefficient rational recursion. -/
theorem not_exists_orderOne_lucas_fifteen_mul :
    ¬ ∃ z : ℚ, ∀ n : ℕ, (Nat.lucas (15 * (n + 1)) : ℚ) = z * (Nat.lucas (15 * n) : ℚ) := by
  refine not_exists_orderOne_of_mul_ne_sq (u := fun n ↦ (Nat.lucas (15 * n) : ℚ)) ?_
  have h2q : (Nat.lucas 30 : ℚ) = 1860498 := by
    rw [Nat.lucas_succ_eq_fib_add_fib_add_two 29]; norm_num
  simp only [mul_zero, Nat.lucas_zero, mul_one, lucas_fifteen]
  rw [show 15 * 2 = 30 by rfl, h2q]; norm_num

/-- `U_n` satisfies no order-`1` constant-coefficient rational recursion `u (n + 1) = z * u n`. -/
theorem not_exists_orderOne_zudilinU :
    ¬ ∃ z : ℚ, ∀ n : ℕ, (zudilinU (n + 1) : ℚ) = z * (zudilinU n : ℚ) :=
  not_exists_orderOne_of_mul_ne_sq (u := fun n ↦ (zudilinU n : ℚ)) (by simp)

/-- `V_n` satisfies no order-`1` constant-coefficient rational recursion `u (n + 1) = z * u n`. -/
theorem not_exists_orderOne_zudilinV :
    ¬ ∃ z : ℚ, ∀ n : ℕ, (zudilinV (n + 1) : ℚ) = z * (zudilinV n : ℚ) := by
  refine not_exists_orderOne_of_mul_ne_sq (u := fun n ↦ (zudilinV n : ℚ)) ?_
  have h2 : zudilinV 2 = 4801 := by rw [zudilinV_add_two 0]; norm_num
  rw [zudilinV_zero, zudilinV_one, h2]; norm_num

/-- Every constant-coefficient rational linear recurrence solved by `F_n` has order `> 1`. -/
theorem order_gt_one_fib {E : LinearRecurrence ℚ}
    (hsol : E.IsSolution (fun n ↦ (Nat.fib n : ℚ))) : 1 < E.order :=
  order_gt_one_of_isSolution_of_not_orderOne (by norm_num) not_exists_orderOne_fib hsol

/-- Every constant-coefficient rational linear recurrence solved by `L_n` has order `> 1`. -/
theorem order_gt_one_lucas {E : LinearRecurrence ℚ}
    (hsol : E.IsSolution (fun n ↦ (Nat.lucas n : ℚ))) : 1 < E.order :=
  order_gt_one_of_isSolution_of_not_orderOne (by norm_num [Nat.lucas_one])
    not_exists_orderOne_lucas hsol

/-- Every constant-coefficient rational linear recurrence solved by `F_{8n}` has order `> 1`. -/
theorem order_gt_one_fib_eight_mul {E : LinearRecurrence ℚ}
    (hsol : E.IsSolution (fun n ↦ (Nat.fib (8 * n) : ℚ))) : 1 < E.order :=
  order_gt_one_of_isSolution_of_not_orderOne (by norm_num)
    not_exists_orderOne_fib_eight_mul hsol

/-- Every constant-coefficient rational linear recurrence solved by `L_{8n}` has order `> 1`. -/
theorem order_gt_one_lucas_eight_mul {E : LinearRecurrence ℚ}
    (hsol : E.IsSolution (fun n ↦ (Nat.lucas (8 * n) : ℚ))) : 1 < E.order :=
  order_gt_one_of_isSolution_of_not_orderOne (by simp)
    not_exists_orderOne_lucas_eight_mul hsol

/-- Every constant-coefficient rational linear recurrence solved by `F_{15n}` has order `> 1`. -/
theorem order_gt_one_fib_fifteen_mul {E : LinearRecurrence ℚ}
    (hsol : E.IsSolution (fun n ↦ (Nat.fib (15 * n) : ℚ))) : 1 < E.order :=
  order_gt_one_of_isSolution_of_not_orderOne (by norm_num)
    not_exists_orderOne_fib_fifteen_mul hsol

/-- Every constant-coefficient rational linear recurrence solved by `L_{15n}` has order `> 1`. -/
theorem order_gt_one_lucas_fifteen_mul {E : LinearRecurrence ℚ}
    (hsol : E.IsSolution (fun n ↦ (Nat.lucas (15 * n) : ℚ))) : 1 < E.order :=
  order_gt_one_of_isSolution_of_not_orderOne (by simp)
    not_exists_orderOne_lucas_fifteen_mul hsol

/-- Every constant-coefficient rational linear recurrence solved by `U_n` has order `> 1`. -/
theorem order_gt_one_zudilinU {E : LinearRecurrence ℚ}
    (hsol : E.IsSolution (fun n ↦ (zudilinU n : ℚ))) : 1 < E.order :=
  order_gt_one_of_isSolution_of_not_orderOne (by simp) not_exists_orderOne_zudilinU hsol

/-- Every constant-coefficient rational linear recurrence solved by `V_n` has order `> 1`. -/
theorem order_gt_one_zudilinV {E : LinearRecurrence ℚ}
    (hsol : E.IsSolution (fun n ↦ (zudilinV n : ℚ))) : 1 < E.order :=
  order_gt_one_of_isSolution_of_not_orderOne (by simp) not_exists_orderOne_zudilinV hsol

/-! ### 6. Hypergeometric input order-`1` recurrences -/

/-- Strict positivity `0 < hypergeomInputCube n` for all `n : ℕ`. -/
theorem hypergeomInputCube_pos (n : ℕ) : 0 < hypergeomInputCube n := by
  rw [hypergeomInputCube_def]
  have hc : 0 < ((2 * n).choose n : ℚ) := by exact_mod_cast Nat.choose_pos (by omega : n ≤ 2 * n)
  positivity

private lemma natCast_centralBinom_succ_mul (n : ℕ) :
    ((n + 1 : ℚ) * ((2 * (n + 1)).choose (n + 1) : ℚ)) =
      2 * (2 * (n : ℚ) + 1) * ((2 * n).choose n : ℚ) := by
  have h := Nat.succ_mul_centralBinom_succ n
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  exact_mod_cast h

/-- Order-`1` polynomial-coefficient recurrence for `hypergeomInputCube`:
`512 * (n + 1) ^ 3 * hypergeomInputCube (n + 1) = (2 n + 1) ^ 3 * hypergeomInputCube n`. -/
theorem hypergeomInputCube_succ (n : ℕ) :
    512 * ((n + 1 : ℚ) ^ 3) * hypergeomInputCube (n + 1) =
      (2 * (n : ℚ) + 1) ^ 3 * hypergeomInputCube n := by
  rw [hypergeomInputCube_def, hypergeomInputCube_def]
  have hcb := congrArg (· ^ 3) (natCast_centralBinom_succ_mul n)
  have hpow : (2 : ℚ) ^ (12 * (n + 1)) = 4096 * (2 : ℚ) ^ (12 * n) := by
    rw [show 12 * (n + 1) = 12 * n + 12 by ring, pow_add]; norm_num; ring
  rw [hpow]
  have h2ne : (2 : ℚ) ^ (12 * n) ≠ 0 := by positivity
  field_simp [h2ne]; linear_combination 512 * hcb

/-- Order-`1` rational-function recurrence for `hypergeomInputCube`. -/
theorem hypergeomInputCube_succ_div (n : ℕ) :
    hypergeomInputCube (n + 1) =
      ((2 * (n : ℚ) + 1) ^ 3 / (512 * (n + 1 : ℚ) ^ 3)) * hypergeomInputCube n := by
  have hden : 512 * ((n + 1 : ℚ) ^ 3) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hden, mul_comm]; exact hypergeomInputCube_succ n

/-- Non-vanishing `hypergeomInputQuint n ≠ 0` for all `n : ℕ`. -/
theorem hypergeomInputQuint_ne_zero (n : ℕ) : hypergeomInputQuint n ≠ 0 := by
  rw [hypergeomInputQuint_def]
  have hc2 : ((2 * n).choose n : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : n ≤ 2 * n)).ne'
  have hc3 : ((3 * n).choose n : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : n ≤ 3 * n)).ne'
  have h2 : (2 : ℚ) ^ (6 * n) ≠ 0 := by positivity
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero n (by norm_num))
    (pow_ne_zero 4 hc2)) hc3) h2

private lemma three_mul_choose_succ_nat (n : ℕ) :
    2 * (n + 1) * (2 * n + 1) * (3 * (n + 1)).choose (n + 1) =
      3 * (3 * n + 1) * (3 * n + 2) * (3 * n).choose n := by
  have h1 := Nat.add_one_mul_choose_eq (3 * n + 2) n
  have h2 := Nat.choose_mul_succ_eq (3 * n + 1) n
  have h3 := Nat.choose_mul_succ_eq (3 * n) n
  rw [show 3 * n + 1 + 1 - n = 2 * n + 2 by omega] at h2
  rw [show 3 * n + 1 - n = 2 * n + 1 by omega] at h3
  apply Nat.mul_left_cancel (Nat.succ_pos n)
  rw [show 3 * (n + 1) = 3 * n + 2 + 1 by ring]
  calc (n + 1) * (2 * (n + 1) * (2 * n + 1) * (3 * n + 2 + 1).choose (n + 1))
      = ((3 * n + 2 + 1).choose (n + 1) * (n + 1)) * (2 * n + 2) * (2 * n + 1) := by ring
    _ = ((3 * n + 2).choose n * (2 * n + 2)) * (2 * n + 1) * (3 * n + 3) := by rw [← h1]; ring
    _ = ((3 * n + 1).choose n * (2 * n + 1)) * (3 * n + 2) * (3 * n + 3) := by rw [← h2]; ring
    _ = (n + 1) * (3 * (3 * n + 1) * (3 * n + 2) * (3 * n).choose n) := by rw [← h3]; ring

/-- Order-`1` polynomial-coefficient recurrence for `hypergeomInputQuint`:
`8 * (n + 1) ^ 5 * hypergeomInputQuint (n + 1) =
  -3 * (2 n + 1) ^ 3 * (3 n + 1) * (3 n + 2) * hypergeomInputQuint n`. -/
theorem hypergeomInputQuint_succ (n : ℕ) :
    8 * ((n + 1 : ℚ) ^ 5) * hypergeomInputQuint (n + 1) =
      -3 * (2 * (n : ℚ) + 1) ^ 3 * (3 * (n : ℚ) + 1) * (3 * (n : ℚ) + 2) *
        hypergeomInputQuint n := by
  rw [hypergeomInputQuint_def, hypergeomInputQuint_def]
  have hcb4 := congrArg (· ^ 4) (natCast_centralBinom_succ_mul n)
  have h3c : 2 * (n + 1 : ℚ) * (2 * (n : ℚ) + 1) * ((3 * (n + 1)).choose (n + 1) : ℚ) =
      3 * (3 * (n : ℚ) + 1) * (3 * (n : ℚ) + 2) * ((3 * n).choose n : ℚ) := by
    exact_mod_cast three_mul_choose_succ_nat n
  have hprod : ((n + 1 : ℚ) ^ 5) * ((2 * (n + 1)).choose (n + 1) : ℚ) ^ 4 *
      ((3 * (n + 1)).choose (n + 1) : ℚ) =
      24 * (2 * (n : ℚ) + 1) ^ 3 * (3 * (n : ℚ) + 1) * (3 * (n : ℚ) + 2) *
        ((2 * n).choose n : ℚ) ^ 4 * ((3 * n).choose n : ℚ) := by
    have h2n1 : (2 : ℚ) * (2 * (n : ℚ) + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ h2n1
    calc (2 * (2 * (n : ℚ) + 1)) * (((n + 1 : ℚ) ^ 5) *
            ((2 * (n + 1)).choose (n + 1) : ℚ) ^ 4 * ((3 * (n + 1)).choose (n + 1) : ℚ))
        = ((n + 1 : ℚ) * ((2 * (n + 1)).choose (n + 1) : ℚ)) ^ 4 *
            (2 * (n + 1 : ℚ) * (2 * (n : ℚ) + 1) * ((3 * (n + 1)).choose (n + 1) : ℚ)) := by ring
      _ = (2 * (2 * (n : ℚ) + 1)) *
            (24 * (2 * (n : ℚ) + 1) ^ 3 * (3 * (n : ℚ) + 1) * (3 * (n : ℚ) + 2) *
              ((2 * n).choose n : ℚ) ^ 4 * ((3 * n).choose n : ℚ)) := by rw [hcb4, h3c]; ring
  have hpow : (2 : ℚ) ^ (6 * (n + 1)) = 64 * (2 : ℚ) ^ (6 * n) := by
    rw [show 6 * (n + 1) = 6 * n + 6 by ring, pow_add]; norm_num; ring
  rw [pow_succ, hpow]
  have h2ne : (2 : ℚ) ^ (6 * n) ≠ 0 := by positivity
  field_simp [h2ne]; linear_combination 8 * (-1 : ℚ) ^ n * (-1 : ℚ) * hprod

/-- Order-`1` rational-function recurrence for `hypergeomInputQuint`. -/
theorem hypergeomInputQuint_succ_div (n : ℕ) :
    hypergeomInputQuint (n + 1) =
      (-3 * (2 * (n : ℚ) + 1) ^ 3 * (3 * (n : ℚ) + 1) * (3 * (n : ℚ) + 2) /
        (8 * (n + 1 : ℚ) ^ 5)) * hypergeomInputQuint n := by
  have hden : 8 * ((n + 1 : ℚ) ^ 5) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hden, mul_comm]; exact hypergeomInputQuint_succ n

/-! ### 7. Apéry polynomial recursion of order higher than `1` -/

/-- Over $\mathbb{Q}[X]$, the Apéry sequence $A_n$ satisfies Apéry's explicit order-$2$
polynomial-coefficient linear recurrence
$$(n + 2)^3 A_{n+2} = (2n + 3)\bigl(17(n + 1)^2 + 17(n + 1) + 5\bigr) A_{n+1} - (n + 1)^3 A_n$$
with nonvanishing leading polynomial $(X + 2)^3 \ne 0$, while satisfying no nonzero order-$1$
polynomial-coefficient recurrence $P(n) A_{n+1} = Q(n) A_n$. -/
theorem aperyNumber_poly_recurrence_order_two_and_not_order_one :
    ((Polynomial.X + 2 : Polynomial ℚ) ^ 3 ≠ 0 ∧
      ∀ n : ℕ,
        ((Polynomial.X + 2) ^ 3 : Polynomial ℚ).eval (n : ℚ) *
            (Nat.aperyNumber (n + 2) : ℚ) =
          ((2 * Polynomial.X + 3) *
              (17 * (Polynomial.X + 1) ^ 2 + 17 * (Polynomial.X + 1) + 5) :
                Polynomial ℚ).eval (n : ℚ) *
            (Nat.aperyNumber (n + 1) : ℚ) -
            ((Polynomial.X + 1) ^ 3 : Polynomial ℚ).eval (n : ℚ) *
              (Nat.aperyNumber n : ℚ)) ∧
      ¬ ∃ P Q : Polynomial ℚ,
        P ≠ 0 ∧ ∀ n : ℕ, P.eval (n : ℚ) * (Nat.aperyNumber (n + 1) : ℚ) =
          Q.eval (n : ℚ) * (Nat.aperyNumber n : ℚ) := by
  refine ⟨⟨((Polynomial.monic_X_add_C 2).pow 3).ne_zero, fun n ↦ ?_⟩,
    Nat.not_exists_poly_order_one_aperyNumber⟩
  have h := congrArg (Int.cast : ℤ → ℚ) (Nat.aperyNumber_three_term_recurrence n)
  push_cast at h
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one]
  linear_combination h

/-- The Apéry sequence $A_n$ satisfies no eventual order-$1$ polynomial-coefficient recurrence
$P(n) A_{n+1} = Q(n) A_n$ for all sufficiently large $n \in \mathbb{N}$ with $P \ne 0$. -/
theorem not_exists_eventually_poly_orderOne_aperyNumber :
    ¬ ∃ P Q : Polynomial ℚ, P ≠ 0 ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        P.eval (n : ℚ) * (Nat.aperyNumber (n + 1) : ℚ) =
          Q.eval (n : ℚ) * (Nat.aperyNumber n : ℚ) := by
  rintro ⟨P, Q, hP, hev⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let M : Polynomial ℚ := ∏ k ∈ Finset.range N, (Polynomial.X - Polynomial.C (k : ℚ))
  have hM : M ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k _
    exact Polynomial.X_sub_C_ne_zero (k : ℚ)
  apply Nat.not_exists_poly_order_one_aperyNumber
  refine ⟨M * P, M * Q, mul_ne_zero hM hP, fun n ↦ ?_⟩
  simp only [Polynomial.eval_mul]
  by_cases hn : n < N
  · have hMn : M.eval (n : ℚ) = 0 := by
      simp only [M, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr hn) (sub_self (n : ℚ))
    simp only [hMn, zero_mul]
  · have hge : N ≤ n := Nat.le_of_not_lt hn
    have hrec := hN n hge
    calc
      (M.eval (n : ℚ) * P.eval (n : ℚ)) * (Nat.aperyNumber (n + 1) : ℚ)
          = M.eval (n : ℚ) * (P.eval (n : ℚ) * (Nat.aperyNumber (n + 1) : ℚ)) := mul_assoc _ _ _
      _ = M.eval (n : ℚ) * (Q.eval (n : ℚ) * (Nat.aperyNumber n : ℚ)) := by rw [hrec]
      _ = (M.eval (n : ℚ) * Q.eval (n : ℚ)) * (Nat.aperyNumber n : ℚ) := (mul_assoc _ _ _).symm

/-- The Apéry sequence $A_n$ satisfies no eventual order-$1$ rational-function recurrence
$A_{n+1} = (Q(n) / P(n)) A_n$ for all sufficiently large $n \in \mathbb{N}$ with $P \ne 0$. -/
theorem not_exists_eventually_rat_orderOne_aperyNumber :
    ¬ ∃ P Q : Polynomial ℚ, P ≠ 0 ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        (Nat.aperyNumber (n + 1) : ℚ) =
          (Q.eval (n : ℚ) / P.eval (n : ℚ)) * (Nat.aperyNumber n : ℚ) := by
  rintro ⟨P, Q, hP, hev⟩
  have hfin : ({n : ℕ | P.eval (n : ℚ) = 0}).Finite := by
    have hroots : ({x : ℚ | P.IsRoot x}).Finite :=
      P.roots.toFinset.finite_toSet.subset fun x hx ↦
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hx)
    exact hroots.preimage Nat.cast_injective.injOn
  have hne : ∀ᶠ n : ℕ in Filter.atTop, P.eval (n : ℚ) ≠ 0 := by
    obtain ⟨N, hN⟩ := hfin.bddAbove
    rw [Filter.eventually_atTop]
    exact ⟨N + 1, fun n hn h0 ↦ absurd (hN h0) (by omega)⟩
  apply not_exists_eventually_poly_orderOne_aperyNumber
  refine ⟨P, Q, hP, ?_⟩
  filter_upwards [hev, hne] with n hrec hP0
  rw [hrec, div_mul_eq_mul_div, mul_div_cancel₀ _ hP0]

end Papers.arxiv_2602_06679
