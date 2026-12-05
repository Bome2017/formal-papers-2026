module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hacène Belbachir, "Inverse trigonometric
   and hyperbolic identities,series and products for Lucas sequences", arXiv:2610.24667,
   https://arxiv.org/abs/2610.24667. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_24667/README.md.
-/

public import Papers.arxiv_2610_24667.Preliminaries
public import Papers.arxiv_2610_24667.TwoTermSeries
public import Papers.arxiv_2610_24667.Products
public import Papers.arxiv_2610_24667.Duplication

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fibonacci and Lucas Infinite Products, Finite Products, and Quotient Identities

This module formalizes the Fibonacci and Lucas product evaluations and paired quotient
identities of Belbachir (`arXiv:2610.24667`, Section 7.3, Corollary `\label{C4}`), specializing
the general infinite products, finite products, duplication products, and quotient sum/half-sum
identities at parameter $x = 1$ directly in terms of `Int.fib` and `Int.lucas`, all in Lean with
standard axioms.

## Main declarations

* **Fibonacci quadratic and linear infinite products**:
  `Papers.arxiv_2610_24667.hasProd_fib_four_mul_add_one_sq_add_lucas`,
  `hasProd_fib_six_mul_add_eight`,
  `hasProd_alternating_fib_six_mul_add_one_sq_add_four_lucas`,
  `hasProd_alternating_fib_four_mul_add_three` (and `tprod_*` forms).
* **Lucas quadratic and linear infinite products**:
  `Papers.arxiv_2610_24667.hasProd_lucas_four_mul_sq_add_five_sqrt_five_fib`,
  `hasProd_alternating_lucas_six_mul_sq_add_twenty_sqrt_five_fib`,
  `hasProd_lucas_six_mul_add_one_add_eight_sqrt_five`,
  `hasProd_alternating_lucas_four_mul_add_one_add_three_sqrt_five` (and `tprod_*` forms).
* **Unit-numerator infinite products and finite partial product**:
  `Papers.arxiv_2610_24667.hasProd_fib_four_mul_add_one_div_sub_one`,
  `hasProd_lucas_odd_add_one_div_sub_one`, `tprod_fib_four_mul_eq_tprod_lucas_odd`,
  `hasProd_sqrt_five_fib_even_add_one_div_sub_one`,
  `hasProd_lucas_four_mul_add_one_add_sqrt_five_div_sub` (and `tprod_*` forms), and
  `prod_Icc_fib_four_mul_add_one_div_sub_one`.
* **Paired Fibonacci and Lucas quotient identities**:
  `Papers.arxiv_2610_24667.arctan_fib_sub_one_div_eq_half`,
  `arctan_lucas_sub_one_div_eq_half`, `arctan_fib_quot_add_arctan_lucas_quot`, and
  `artanh_fib_quot_add_artanh_lucas_quot`.

## Source correspondence

* `Trig1_arxiv_final.tex`, Section 7.3:
  * Corollary `\label{C4}` (lines 378–391):
    * Item 1 (line 381): four Fibonacci infinite products (`HasProd` and `tprod` forms).
    * Item 2 (line 383): two quadratic Lucas infinite products (`HasProd` and `tprod` forms).
    * Item 3 (line 385): two linear Lucas infinite products (`HasProd` and `tprod` forms).
    * Item 4 (line 387): four unit-numerator infinite products, equality of the first two
      `tprod` evaluations, and the finite product over `Finset.Icc 1 N`.
    * Item 5 (line 389): half-sum circular quotient relations for $n \ge 2$ and paired circular
      ($n \ge 2$) and hyperbolic ($n \ge 3$) quotient sum identities.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_24667

/-! ### Part 1: Small Evaluations, Radical Identities, and Sign Helpers -/

private lemma fib_eval (n : ℕ)
    (hn : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 9) :
    Int.fib n = match n with
      | 2 => 1 | 3 => 2 | 4 => 3 | 6 => 8 | 9 => 34 | _ => Int.fib n := by
  have h2 : Int.fib 2 = 1 := by rw [show (2 : ℤ) = 0 + 2 from rfl, Int.fib_add_two]; norm_num
  have h3 : Int.fib 3 = 2 := by
    rw [show (3 : ℤ) = 1 + 2 from rfl, Int.fib_add_two]; norm_num [h2]
  have h4 : Int.fib 4 = 3 := by
    rw [show (4 : ℤ) = 2 + 2 from rfl, Int.fib_add_two]; norm_num [h3, h2]
  have h5 : Int.fib 5 = 5 := by
    rw [show (5 : ℤ) = 3 + 2 from rfl, Int.fib_add_two]; norm_num [h4, h3]
  have h6 : Int.fib 6 = 8 := by
    rw [show (6 : ℤ) = 4 + 2 from rfl, Int.fib_add_two]; norm_num [h5, h4]
  have h7 : Int.fib 7 = 13 := by
    rw [show (7 : ℤ) = 5 + 2 from rfl, Int.fib_add_two]; norm_num [h6, h5]
  have h8 : Int.fib 8 = 21 := by
    rw [show (8 : ℤ) = 6 + 2 from rfl, Int.fib_add_two]; norm_num [h7, h6]
  have h9 : Int.fib 9 = 34 := by
    rw [show (9 : ℤ) = 7 + 2 from rfl, Int.fib_add_two]; norm_num [h8, h7]
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> assumption

private lemma lucas_eval (n : ℕ)
    (hn : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 9) :
    Int.lucas n = match n with
      | 2 => 3 | 3 => 4 | 4 => 7 | 9 => 76 | _ => Int.lucas n := by
  have h2 : Int.lucas 2 = 3 := by rw [show (2 : ℤ) = 0 + 2 from rfl, Int.lucas_add_two]; norm_num
  have h3 : Int.lucas 3 = 4 := by
    rw [show (3 : ℤ) = 1 + 2 from rfl, Int.lucas_add_two]; norm_num [h2]
  have h4 : Int.lucas 4 = 7 := by
    rw [show (4 : ℤ) = 2 + 2 from rfl, Int.lucas_add_two]; norm_num [h3, h2]
  have h5 : Int.lucas 5 = 11 := by
    rw [show (5 : ℤ) = 3 + 2 from rfl, Int.lucas_add_two]; norm_num [h4, h3]
  have h6 : Int.lucas 6 = 18 := by
    rw [show (6 : ℤ) = 4 + 2 from rfl, Int.lucas_add_two]; norm_num [h5, h4]
  have h7 : Int.lucas 7 = 29 := by
    rw [show (7 : ℤ) = 5 + 2 from rfl, Int.lucas_add_two]; norm_num [h6, h5]
  have h8 : Int.lucas 8 = 47 := by
    rw [show (8 : ℤ) = 6 + 2 from rfl, Int.lucas_add_two]; norm_num [h7, h6]
  have h9 : Int.lucas 9 = 76 := by
    rw [show (9 : ℤ) = 7 + 2 from rfl, Int.lucas_add_two]; norm_num [h8, h7]
  rcases hn with rfl | rfl | rfl | rfl <;> assumption

private lemma fib_2 : Int.fib 2 = 1 := fib_eval 2 (Or.inl rfl)
private lemma fib_3 : Int.fib 3 = 2 := fib_eval 3 (Or.inr (Or.inl rfl))
private lemma fib_4 : Int.fib 4 = 3 := fib_eval 4 (Or.inr (Or.inr (Or.inl rfl)))
private lemma fib_6 : Int.fib 6 = 8 := fib_eval 6 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
private lemma fib_9 : Int.fib 9 = 34 := fib_eval 9 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private lemma lucas_2 : Int.lucas 2 = 3 := lucas_eval 2 (Or.inl rfl)
private lemma lucas_3 : Int.lucas 3 = 4 := lucas_eval 3 (Or.inr (Or.inl rfl))
private lemma lucas_4 : Int.lucas 4 = 7 := lucas_eval 4 (Or.inr (Or.inr (Or.inl rfl)))
private lemma lucas_9 : Int.lucas 9 = 76 := lucas_eval 9 (Or.inr (Or.inr (Or.inr rfl)))

private lemma sqrt_five_pos : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
private lemma sqrt_five_ne_zero : (√5 : ℝ) ≠ 0 := sqrt_five_pos.ne'
private lemma sq_sqrt_five : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private lemma two_lt_sqrt_five : (2 : ℝ) < √5 :=
  lt_of_pow_lt_pow_left₀ 2 sqrt_five_pos.le (by rw [sq_sqrt_five]; norm_num)

private lemma two_mul_sqrt_five_lt_seven : 2 * √5 < 7 :=
  lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [mul_pow, sq_sqrt_five]; norm_num)

private lemma sqrt_five_lt_four : (√5 : ℝ) < 4 :=
  lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [sq_sqrt_five]; norm_num)

private lemma goldenRatio_pos : (0 : ℝ) < Real.goldenRatio := by
  rw [Real.goldenRatio]; positivity

private lemma div_zpow_neg_one_pow (A B : ℝ) (n : ℕ) :
    ((A + B) / (A - B)) ^ ((-1 : ℤ) ^ n) =
      (A + (-1 : ℝ) ^ n * B) / (A - (-1 : ℝ) ^ n * B) := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [hn.neg_one_pow, hn.neg_one_pow, zpow_one, one_mul]
  · rw [hn.neg_one_pow, hn.neg_one_pow, zpow_neg_one, inv_div]
    congr 1 <;> ring

private lemma fib_pos_of_pos {n : ℤ} (hn : 1 ≤ n) : (0 : ℝ) < (Int.fib n : ℝ) := by
  have h := binetW_pos zero_lt_one (i := 1) hn
  rw [binetW_one_one_param] at h
  exact pos_of_mul_pos_right h sqrt_five_pos.le

private lemma lucas_pos_of_pos {n : ℤ} (hn : 1 ≤ n) : (0 : ℝ) < (Int.lucas n : ℝ) := by
  have h := binetW_pos zero_lt_one (i := 2) hn
  rwa [binetW_one_two_param] at h

/-! ### Part 2: Factor Reduction and Product Wrappers -/

private lemma mul_add_div_mul_sub {c A B : ℝ} (hc : c ≠ 0) :
    (c * A + c * B) / (c * A - c * B) = (A + B) / (A - B) := by
  rw [← mul_add, ← mul_sub, mul_div_mul_left _ _ hc]

private lemma binetW_one_add_div_sub (a b : ℤ) :
    (binetW 1 1 a + binetW 1 1 b) / (binetW 1 1 a - binetW 1 1 b) =
      ((Int.fib a : ℝ) + (Int.fib b : ℝ)) / ((Int.fib a : ℝ) - (Int.fib b : ℝ)) := by
  rw [binetW_one_one_param, binetW_one_one_param]
  exact mul_add_div_mul_sub sqrt_five_ne_zero

private lemma quot_binetW_same_par_one (η : ℤ) (s : ℕ)
    (hpar : (η : ℝ) = (-1 : ℝ) ^ (s : ℤ)) (m r : ℤ) :
    (binetW 1 1 (2 * (s : ℤ) * m + r) ^ 2 +
        binetW 1 1 s * (binetW 1 1 ((2 * m + 1) * s + r) -
          (η : ℝ) * binetW 1 1 ((2 * m - 1) * s + r))) /
      (binetW 1 1 (2 * (s : ℤ) * m + r) ^ 2 -
        binetW 1 1 s * (binetW 1 1 ((2 * m + 1) * s + r) -
          (η : ℝ) * binetW 1 1 ((2 * m - 1) * s + r))) =
      ((Int.fib (2 * (s : ℤ) * m + r) : ℝ) ^ 2 +
        (Int.fib s : ℝ) ^ 2 * (Int.lucas (2 * (s : ℤ) * m + r) : ℝ)) /
      ((Int.fib (2 * (s : ℤ) * m + r) : ℝ) ^ 2 -
        (Int.fib s : ℝ) ^ 2 * (Int.lucas (2 * (s : ℤ) * m + r) : ℝ)) := by
  have hadd := binetW_add_sub_of_eq_neg_one_pow 1 (Or.inl rfl) (2 * (s : ℤ) * m + r) s hpar
  rw [show (2 * (s : ℤ) * m + r) + s = (2 * m + 1) * s + r by ring,
    show (2 * (s : ℤ) * m + r) - s = (2 * m - 1) * s + r by ring,
    show 3 - 1 = 2 from rfl] at hadd
  rw [hadd, binetW_one_one_param, binetW_one_one_param, binetW_one_two_param]
  have h1 : (√5 * (Int.fib (2 * (s : ℤ) * m + r) : ℝ)) ^ 2 =
      5 * (Int.fib (2 * (s : ℤ) * m + r) : ℝ) ^ 2 := by rw [mul_pow, sq_sqrt_five]
  have h2 : √5 * (Int.fib s : ℝ) *
      ((Int.lucas (2 * (s : ℤ) * m + r) : ℝ) * (√5 * (Int.fib s : ℝ))) =
      5 * ((Int.fib s : ℝ) ^ 2 * (Int.lucas (2 * (s : ℤ) * m + r) : ℝ)) := by
    linear_combination (Int.fib s : ℝ) ^ 2 * (Int.lucas (2 * (s : ℤ) * m + r) : ℝ) * sq_sqrt_five
  rw [h1, h2]
  exact mul_add_div_mul_sub (by norm_num)

private lemma quot_binetW_opp_par_one (η : ℤ) (s : ℕ)
    (hpar : (η : ℝ) = -((-1 : ℝ) ^ (s : ℤ))) {m r : ℤ} (hn : 1 ≤ 2 * (s : ℤ) * m + r) :
    (binetW 1 1 (2 * (s : ℤ) * m + r) ^ 2 +
        binetW 1 1 s * (binetW 1 1 ((2 * m + 1) * s + r) -
          (η : ℝ) * binetW 1 1 ((2 * m - 1) * s + r))) /
      (binetW 1 1 (2 * (s : ℤ) * m + r) ^ 2 -
        binetW 1 1 s * (binetW 1 1 ((2 * m + 1) * s + r) -
          (η : ℝ) * binetW 1 1 ((2 * m - 1) * s + r))) =
      ((Int.fib (2 * (s : ℤ) * m + r) : ℝ) + (Int.fib s : ℝ) * (Int.lucas s : ℝ)) /
      ((Int.fib (2 * (s : ℤ) * m + r) : ℝ) - (Int.fib s : ℝ) * (Int.lucas s : ℝ)) := by
  have hadd := binetW_add_sub_of_eq_neg_neg_one_pow 1 1 (2 * (s : ℤ) * m + r) s hpar
  rw [show (2 * (s : ℤ) * m + r) + s = (2 * m + 1) * s + r by ring,
    show (2 * (s : ℤ) * m + r) - s = (2 * m - 1) * s + r by ring] at hadd
  rw [hadd, binetW_one_one_param, binetW_one_one_param, binetW_one_two_param]
  have hF_ne : (Int.fib (2 * (s : ℤ) * m + r) : ℝ) ≠ 0 := (fib_pos_of_pos hn).ne'
  have h1 : (√5 * (Int.fib (2 * (s : ℤ) * m + r) : ℝ)) ^ 2 =
      (5 * (Int.fib (2 * (s : ℤ) * m + r) : ℝ)) * (Int.fib (2 * (s : ℤ) * m + r) : ℝ) := by
    linear_combination (Int.fib (2 * (s : ℤ) * m + r) : ℝ) ^ 2 * sq_sqrt_five
  have h2 : √5 * (Int.fib s : ℝ) *
      (√5 * (Int.fib (2 * (s : ℤ) * m + r) : ℝ) * (Int.lucas s : ℝ)) =
      (5 * (Int.fib (2 * (s : ℤ) * m + r) : ℝ)) * ((Int.fib s : ℝ) * (Int.lucas s : ℝ)) := by
    linear_combination
      (Int.fib (2 * (s : ℤ) * m + r) : ℝ) * (Int.fib s : ℝ) * (Int.lucas s : ℝ) * sq_sqrt_five
  rw [h1, h2]
  exact mul_add_div_mul_sub (mul_ne_zero (by norm_num) hF_ne)

private lemma quot_binetW_same_par_two (η : ℤ) (s : ℕ)
    (hpar : (η : ℝ) = (-1 : ℝ) ^ (s : ℤ)) (m r : ℤ) :
    (binetW 1 2 (2 * (s : ℤ) * m + r) ^ 2 +
        binetW 1 1 s * (binetW 1 2 ((2 * m + 1) * s + r) -
          (η : ℝ) * binetW 1 2 ((2 * m - 1) * s + r))) /
      (binetW 1 2 (2 * (s : ℤ) * m + r) ^ 2 -
        binetW 1 1 s * (binetW 1 2 ((2 * m + 1) * s + r) -
          (η : ℝ) * binetW 1 2 ((2 * m - 1) * s + r))) =
      ((Int.lucas (2 * (s : ℤ) * m + r) : ℝ) ^ 2 +
        5 * √5 * (Int.fib s : ℝ) ^ 2 * (Int.fib (2 * (s : ℤ) * m + r) : ℝ)) /
      ((Int.lucas (2 * (s : ℤ) * m + r) : ℝ) ^ 2 -
        5 * √5 * (Int.fib s : ℝ) ^ 2 * (Int.fib (2 * (s : ℤ) * m + r) : ℝ)) := by
  have hadd := binetW_add_sub_of_eq_neg_one_pow 1 (Or.inr rfl) (2 * (s : ℤ) * m + r) s hpar
  rw [show (2 * (s : ℤ) * m + r) + s = (2 * m + 1) * s + r by ring,
    show (2 * (s : ℤ) * m + r) - s = (2 * m - 1) * s + r by ring,
    show 3 - 2 = 1 from rfl] at hadd
  rw [hadd, binetW_one_two_param, binetW_one_one_param, binetW_one_one_param]
  rw [show √5 * (Int.fib s : ℝ) *
      (√5 * (Int.fib (2 * (s : ℤ) * m + r) : ℝ) * (√5 * (Int.fib s : ℝ))) =
      5 * √5 * (Int.fib s : ℝ) ^ 2 * (Int.fib (2 * (s : ℤ) * m + r) : ℝ) by
    linear_combination
      √5 * (Int.fib s : ℝ) ^ 2 * (Int.fib (2 * (s : ℤ) * m + r) : ℝ) * sq_sqrt_five]

private lemma quot_binetW_opp_par_two (η : ℤ) (s : ℕ)
    (hpar : (η : ℝ) = -((-1 : ℝ) ^ (s : ℤ))) {m r : ℤ} (hn : 1 ≤ 2 * (s : ℤ) * m + r) :
    (binetW 1 2 (2 * (s : ℤ) * m + r) ^ 2 +
        binetW 1 1 s * (binetW 1 2 ((2 * m + 1) * s + r) -
          (η : ℝ) * binetW 1 2 ((2 * m - 1) * s + r))) /
      (binetW 1 2 (2 * (s : ℤ) * m + r) ^ 2 -
        binetW 1 1 s * (binetW 1 2 ((2 * m + 1) * s + r) -
          (η : ℝ) * binetW 1 2 ((2 * m - 1) * s + r))) =
      ((Int.lucas (2 * (s : ℤ) * m + r) : ℝ) +
        √5 * (Int.fib s : ℝ) * (Int.lucas s : ℝ)) /
      ((Int.lucas (2 * (s : ℤ) * m + r) : ℝ) -
        √5 * (Int.fib s : ℝ) * (Int.lucas s : ℝ)) := by
  have hadd := binetW_add_sub_of_eq_neg_neg_one_pow 1 2 (2 * (s : ℤ) * m + r) s hpar
  rw [show (2 * (s : ℤ) * m + r) + s = (2 * m + 1) * s + r by ring,
    show (2 * (s : ℤ) * m + r) - s = (2 * m - 1) * s + r by ring] at hadd
  rw [hadd, binetW_one_two_param, binetW_one_one_param, binetW_one_two_param]
  have hmul : √5 * (Int.fib s : ℝ) * ((Int.lucas (2 * (s : ℤ) * m + r) : ℝ) * (Int.lucas s : ℝ)) =
      (Int.lucas (2 * (s : ℤ) * m + r) : ℝ) * (√5 * (Int.fib s : ℝ) * (Int.lucas s : ℝ)) := by
    ring
  rw [sq, hmul]
  exact mul_add_div_mul_sub (lucas_pos_of_pos hn).ne'

private lemma hasProd_fib_sq_add_lucas_same_par {η : ℤ} (hη : η = 1 ∨ η = -1)
    {s : ℕ} (hs : 1 ≤ s) (hpar : (η : ℝ) = (-1 : ℝ) ^ (s : ℤ))
    (hθ : (-1 : ℤ) ^ ((s : ℤ) + (1 : ℕ) + ((1 : ℕ) : ℤ) - 1).natAbs * η = -1)
    (hlt : (Int.fib (s : ℤ) : ℝ) < (Int.fib ((s + 1 : ℕ) : ℤ) : ℝ)) :
    HasProd (fun k : ℕ ↦
      (((Int.fib (2 * s * (k + 1) + 1) : ℝ) ^ 2 +
          (Int.fib (s : ℤ) : ℝ) ^ 2 * (Int.lucas (2 * s * (k + 1) + 1) : ℝ)) /
        ((Int.fib (2 * s * (k + 1) + 1) : ℝ) ^ 2 -
          (Int.fib (s : ℤ) : ℝ) ^ 2 * (Int.lucas (2 * s * (k + 1) + 1) : ℝ))) ^ (η ^ k))
      (((Int.fib ((s + 1 : ℕ) : ℤ) : ℝ) + (Int.fib (s : ℤ) : ℝ)) /
        ((Int.fib ((s + 1 : ℕ) : ℤ) : ℝ) - (Int.fib (s : ℤ) : ℝ))) := by
  have hdom : binetW 1 1 s < binetW 1 1 ((s + 1 : ℕ) : ℤ) := by
    rw [binetW_one_one_param, binetW_one_one_param]
    exact mul_lt_mul_of_pos_left hlt sqrt_five_pos
  have h := hasProd_quot_binetW zero_lt_one (Or.inl rfl) hη hs (r := 1) (by omega) hθ hdom
  rw [binetW_one_add_div_sub] at h
  refine h.congr_fun fun k ↦ ?_
  have hq := quot_binetW_same_par_one η s hpar ((k : ℤ) + 1) 1
  simp only [Nat.cast_add, Nat.cast_one]
  rw [hq]

private lemma hasProd_lucas_add_opp_par {η : ℤ} (hη : η = 1 ∨ η = -1)
    {s : ℕ} (hs : 1 ≤ s) (hpar : (η : ℝ) = -((-1 : ℝ) ^ (s : ℤ)))
    (hθ : (-1 : ℤ) ^ ((s : ℤ) + (1 : ℕ) + ((2 : ℕ) : ℤ) - 1).natAbs * η = -1)
    (hlt : √5 * (Int.fib (s : ℤ) : ℝ) < (Int.lucas ((s + 1 : ℕ) : ℤ) : ℝ)) :
    HasProd (fun k : ℕ ↦
      (((Int.lucas (2 * s * (k + 1) + 1) : ℝ) +
          √5 * (Int.fib (s : ℤ) : ℝ) * (Int.lucas (s : ℤ) : ℝ)) /
        ((Int.lucas (2 * s * (k + 1) + 1) : ℝ) -
          √5 * (Int.fib (s : ℤ) : ℝ) * (Int.lucas (s : ℤ) : ℝ))) ^ (η ^ k))
      (((Int.lucas ((s + 1 : ℕ) : ℤ) : ℝ) + √5 * (Int.fib (s : ℤ) : ℝ)) /
        ((Int.lucas ((s + 1 : ℕ) : ℤ) : ℝ) - √5 * (Int.fib (s : ℤ) : ℝ))) := by
  have hdom : binetW 1 1 s < binetW 1 2 ((s + 1 : ℕ) : ℤ) := by
    rwa [binetW_one_one_param, binetW_one_two_param]
  have h := hasProd_quot_binetW zero_lt_one (Or.inr rfl) hη hs (r := 1) (by omega) hθ hdom
  have hrhs : (binetW 1 2 ((s + 1 : ℕ) : ℤ) + binetW 1 1 s) /
      (binetW 1 2 ((s + 1 : ℕ) : ℤ) - binetW 1 1 s) =
      ((Int.lucas ((s + 1 : ℕ) : ℤ) : ℝ) + √5 * (Int.fib (s : ℤ) : ℝ)) /
        ((Int.lucas ((s + 1 : ℕ) : ℤ) : ℝ) - √5 * (Int.fib (s : ℤ) : ℝ)) := by
    rw [binetW_one_two_param, binetW_one_one_param]
  rw [hrhs] at h
  refine h.congr_fun fun k ↦ ?_
  have hq := quot_binetW_opp_par_two η s hpar (m := (k : ℤ) + 1) (r := 1) (by nlinarith)
  simp only [Nat.cast_add, Nat.cast_one]
  rw [hq]

private lemma hasProd_fib_r_zero_from_two_helper {s : ℕ} (hs : 1 ≤ s) :
    let η : ℤ := -((-1 : ℤ) ^ s)
    HasProd (fun k : ℕ ↦
      (((Int.fib (2 * s * (k + 2)) : ℝ) + (Int.fib (s : ℤ) : ℝ) * (Int.lucas (s : ℤ) : ℝ)) /
        ((Int.fib (2 * s * (k + 2)) : ℝ) - (Int.fib (s : ℤ) : ℝ) * (Int.lucas (s : ℤ) : ℝ))) ^
        (η ^ (k + 1)))
      ((((Int.fib (3 * (s : ℤ)) : ℝ) + (Int.fib (s : ℤ) : ℝ)) /
        ((Int.fib (3 * (s : ℤ)) : ℝ) - (Int.fib (s : ℤ) : ℝ))) ^ η) := by
  intro η
  have h := hasProd_quot_binetW_one_r_zero_from_two le_rfl hs
  dsimp only at h
  have hpar : (η : ℝ) = -((-1 : ℝ) ^ (s : ℤ)) := by
    dsimp only [η]; push_cast; rw [zpow_natCast]
  rw [binetW_one_add_div_sub] at h
  refine h.congr_fun fun k ↦ ?_
  have hq := quot_binetW_opp_par_one η s hpar (m := (k : ℤ) + 2) (r := 0) (by nlinarith)
  simp only [add_zero] at hq
  simp only [Nat.cast_add, Nat.cast_ofNat]
  rw [hq]

private lemma prodArgZ_one_two_one_two_zero_eq (m : ℕ) (hm : 1 ≤ m) :
    (1 + prodArgZ 1 2 1 2 0 m) / (1 - prodArgZ 1 2 1 2 0 m) =
      ((Int.fib (4 * m) : ℝ) + 1) / ((Int.fib (4 * m) : ℝ) - 1) := by
  rw [prodArgZ_one_of_even zero_lt_one (Or.inr rfl) (by decide) (by decide : Even 2) hm]
  simp only [Nat.cast_ofNat, Nat.cast_zero, mul_zero, add_zero]
  have hev : Even ((2 : ℤ) * ((m : ℤ) - 1) + 2) := ⟨m, by ring⟩
  rw [hev.neg_one_zpow, one_mul, binetW_one_one_param, binetW_one_one_param, fib_2, Int.cast_one]
  have hF_ne : (Int.fib (4 * m) : ℝ) ≠ 0 := (fib_pos_of_pos (by omega)).ne'
  have hidx : (2 : ℤ) * 2 * m = 4 * m := by ring
  rw [hidx, mul_div_mul_left _ _ sqrt_five_ne_zero]
  field_simp [hF_ne]

/-! ### Part 3: Item 1 — Fibonacci Infinite Products -/

/-- First Fibonacci quadratic infinite product:
$\prod_{m=0}^\infty \frac{F_{4(m+1)+1}^2 + L_{4(m+1)+1}}{F_{4(m+1)+1}^2 - L_{4(m+1)+1}} = 3$. -/
theorem hasProd_fib_four_mul_add_one_sq_add_lucas :
    HasProd (fun m : ℕ ↦
      ((Int.fib (4 * (m + 1) + 1) : ℝ) ^ 2 + (Int.lucas (4 * (m + 1) + 1) : ℝ)) /
      ((Int.fib (4 * (m + 1) + 1) : ℝ) ^ 2 - (Int.lucas (4 * (m + 1) + 1) : ℝ))) 3 := by
  have h := hasProd_fib_sq_add_lucas_same_par (η := 1) (Or.inl rfl) (s := 2) (by decide)
    (by norm_num) (by decide) (by
      simp only [Nat.cast_ofNat, show ((2 + 1 : ℕ) : ℤ) = 3 from rfl, fib_2, fib_3]; norm_num)
  simp only [Nat.cast_ofNat, show ((2 + 1 : ℕ) : ℤ) = 3 from rfl, fib_2, fib_3] at h
  norm_num at h
  refine h.congr_fun fun k ↦ ?_
  ring_nf

/-- `tprod` form of `hasProd_fib_four_mul_add_one_sq_add_lucas`. -/
theorem tprod_fib_four_mul_add_one_sq_add_lucas :
    (∏' m : ℕ,
      ((Int.fib (4 * (m + 1) + 1) : ℝ) ^ 2 + (Int.lucas (4 * (m + 1) + 1) : ℝ)) /
      ((Int.fib (4 * (m + 1) + 1) : ℝ) ^ 2 - (Int.lucas (4 * (m + 1) + 1) : ℝ))) = 3 :=
  hasProd_fib_four_mul_add_one_sq_add_lucas.tprod_eq

/-- Second Fibonacci infinite product starting at $m = 2$:
$\prod_{m=0}^\infty \frac{F_{6(m+2)} + 8}{F_{6(m+2)} - 8} = \frac{9}{8}$. -/
theorem hasProd_fib_six_mul_add_eight :
    HasProd (fun m : ℕ ↦
      ((Int.fib (6 * (m + 2)) : ℝ) + 8) / ((Int.fib (6 * (m + 2)) : ℝ) - 8)) (9 / 8) := by
  have h := hasProd_fib_r_zero_from_two_helper (s := 3) (by decide)
  dsimp only at h
  simp only [Nat.cast_ofNat, show -((-1 : ℤ) ^ 3) = 1 by decide,
    show (3 : ℤ) * 3 = 9 from rfl, fib_9, fib_3, lucas_3] at h
  norm_num at h
  refine h.congr_fun fun k ↦ ?_
  ring_nf

/-- `tprod` form of `hasProd_fib_six_mul_add_eight`. -/
theorem tprod_fib_six_mul_add_eight :
    (∏' m : ℕ, ((Int.fib (6 * (m + 2)) : ℝ) + 8) / ((Int.fib (6 * (m + 2)) : ℝ) - 8)) =
      9 / 8 :=
  hasProd_fib_six_mul_add_eight.tprod_eq

/-- Alternating Fibonacci quadratic infinite product:
$\prod_{m=0}^\infty \frac{F_{6(m+1)+1}^2 + 4(-1)^m L_{6(m+1)+1}}
{F_{6(m+1)+1}^2 - 4(-1)^m L_{6(m+1)+1}} = 5$. -/
theorem hasProd_alternating_fib_six_mul_add_one_sq_add_four_lucas :
    HasProd (fun m : ℕ ↦
      ((Int.fib (6 * (m + 1) + 1) : ℝ) ^ 2 +
        4 * (-1 : ℝ) ^ m * (Int.lucas (6 * (m + 1) + 1) : ℝ)) /
      ((Int.fib (6 * (m + 1) + 1) : ℝ) ^ 2 -
        4 * (-1 : ℝ) ^ m * (Int.lucas (6 * (m + 1) + 1) : ℝ))) 5 := by
  have h := hasProd_fib_sq_add_lucas_same_par (η := -1) (Or.inr rfl) (s := 3) (by decide)
    (by norm_num) (by decide) (by
      simp only [Nat.cast_ofNat, show ((3 + 1 : ℕ) : ℤ) = 4 from rfl, fib_3, fib_4]; norm_num)
  simp only [Nat.cast_ofNat, show ((3 + 1 : ℕ) : ℤ) = 4 from rfl, fib_3, fib_4] at h
  norm_num at h
  refine h.congr_fun fun k ↦ ?_
  rw [div_zpow_neg_one_pow]
  ring_nf

/-- `tprod` form of `hasProd_alternating_fib_six_mul_add_one_sq_add_four_lucas`. -/
theorem tprod_alternating_fib_six_mul_add_one_sq_add_four_lucas :
    (∏' m : ℕ,
      ((Int.fib (6 * (m + 1) + 1) : ℝ) ^ 2 +
        4 * (-1 : ℝ) ^ m * (Int.lucas (6 * (m + 1) + 1) : ℝ)) /
      ((Int.fib (6 * (m + 1) + 1) : ℝ) ^ 2 -
        4 * (-1 : ℝ) ^ m * (Int.lucas (6 * (m + 1) + 1) : ℝ))) = 5 :=
  hasProd_alternating_fib_six_mul_add_one_sq_add_four_lucas.tprod_eq

/-- Alternating Fibonacci infinite product starting at $m = 2$:
$\prod_{m=0}^\infty \frac{F_{4(m+2)} + 3(-1)^{m+1}}{F_{4(m+2)} - 3(-1)^{m+1}} = \frac{7}{9}$. -/
theorem hasProd_alternating_fib_four_mul_add_three :
    HasProd (fun m : ℕ ↦
      ((Int.fib (4 * (m + 2)) : ℝ) + 3 * (-1 : ℝ) ^ (m + 1)) /
      ((Int.fib (4 * (m + 2)) : ℝ) - 3 * (-1 : ℝ) ^ (m + 1))) (7 / 9) := by
  have h := hasProd_fib_r_zero_from_two_helper (s := 2) (by decide)
  dsimp only at h
  simp only [Nat.cast_ofNat, show -((-1 : ℤ) ^ 2) = -1 by decide,
    show (3 : ℤ) * 2 = 6 from rfl, fib_6, fib_2, lucas_2, zpow_neg_one, inv_div] at h
  norm_num at h
  refine h.congr_fun fun k ↦ ?_
  rw [div_zpow_neg_one_pow]
  ring_nf

/-- `tprod` form of `hasProd_alternating_fib_four_mul_add_three`. -/
theorem tprod_alternating_fib_four_mul_add_three :
    (∏' m : ℕ,
      ((Int.fib (4 * (m + 2)) : ℝ) + 3 * (-1 : ℝ) ^ (m + 1)) /
      ((Int.fib (4 * (m + 2)) : ℝ) - 3 * (-1 : ℝ) ^ (m + 1))) = 7 / 9 :=
  hasProd_alternating_fib_four_mul_add_three.tprod_eq

/-! ### Part 4: Item 2 — Quadratic Lucas Infinite Products -/

/-- Golden-ratio fourth-power Lucas infinite product:
$\prod_{m=0}^\infty \frac{L_{4(m+1)}^2 + 5\sqrt{5} F_{4(m+1)}}
{L_{4(m+1)}^2 - 5\sqrt{5} F_{4(m+1)}} = \varphi^4$. -/
theorem hasProd_lucas_four_mul_sq_add_five_sqrt_five_fib :
    HasProd (fun m : ℕ ↦
      ((Int.lucas (4 * (m + 1)) : ℝ) ^ 2 + 5 * √5 * (Int.fib (4 * (m + 1)) : ℝ)) /
      ((Int.lucas (4 * (m + 1)) : ℝ) ^ 2 - 5 * √5 * (Int.fib (4 * (m + 1)) : ℝ)))
      (Real.goldenRatio ^ 4) := by
  have h := hasProd_quot_binetW_two_r_zero_even zero_lt_one (s := 2) (by decide)
    (by decide : Even 2)
  rw [domRoot_one_eq_goldenRatio, show (2 : ℤ) * (2 : ℕ) = ((4 : ℕ) : ℤ) from rfl,
    zpow_natCast] at h
  refine h.congr_fun fun k ↦ ?_
  have hq := quot_binetW_same_par_two 1 2 (by norm_num) ((k : ℤ) + 1) 0
  simp only [Nat.cast_ofNat, Int.cast_one, add_zero, fib_2] at hq
  norm_num at hq
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rw [hq]

/-- `tprod` form of `hasProd_lucas_four_mul_sq_add_five_sqrt_five_fib`. -/
theorem tprod_lucas_four_mul_sq_add_five_sqrt_five_fib :
    (∏' m : ℕ,
      ((Int.lucas (4 * (m + 1)) : ℝ) ^ 2 + 5 * √5 * (Int.fib (4 * (m + 1)) : ℝ)) /
      ((Int.lucas (4 * (m + 1)) : ℝ) ^ 2 - 5 * √5 * (Int.fib (4 * (m + 1)) : ℝ))) =
      Real.goldenRatio ^ 4 :=
  hasProd_lucas_four_mul_sq_add_five_sqrt_five_fib.tprod_eq

/-- Alternating quadratic Lucas infinite product starting at $m = 2$:
$\prod_{m=0}^\infty \frac{L_{6(m+2)}^2 + 20\sqrt{5}(-1)^{m+1} F_{6(m+2)}}
{L_{6(m+2)}^2 - 20\sqrt{5}(-1)^{m+1} F_{6(m+2)}} = \frac{38 - \sqrt{5}}{38 + \sqrt{5}}$. -/
theorem hasProd_alternating_lucas_six_mul_sq_add_twenty_sqrt_five_fib :
    HasProd (fun m : ℕ ↦
      ((Int.lucas (6 * (m + 2)) : ℝ) ^ 2 +
        20 * √5 * (-1 : ℝ) ^ (m + 1) * (Int.fib (6 * (m + 2)) : ℝ)) /
      ((Int.lucas (6 * (m + 2)) : ℝ) ^ 2 -
        20 * √5 * (-1 : ℝ) ^ (m + 1) * (Int.fib (6 * (m + 2)) : ℝ)))
      ((38 - √5) / (38 + √5)) := by
  have h := hasProd_quot_binetW_two_r_zero_odd_from_two le_rfl (s := 3) (by decide : Odd 3)
  have hrhs : (binetW 1 2 (3 * ((3 : ℕ) : ℤ)) - binetW 1 1 (3 : ℕ)) /
      (binetW 1 2 (3 * ((3 : ℕ) : ℤ)) + binetW 1 1 (3 : ℕ)) = (38 - √5) / (38 + √5) := by
    rw [binetW_one_two_param, binetW_one_one_param, Nat.cast_ofNat,
      show (3 : ℤ) * 3 = 9 from rfl, lucas_9, fib_3]
    push_cast
    rw [show (76 - √5 * 2) = 2 * (38 - √5) by ring, show (76 + √5 * 2) = 2 * (38 + √5) by ring,
      mul_div_mul_left _ _ (by norm_num)]
  rw [hrhs] at h
  refine h.congr_fun fun k ↦ ?_
  have hq := quot_binetW_same_par_two (-1) 3 (by norm_num) ((k : ℤ) + 2) 0
  simp only [Nat.cast_ofNat, Int.cast_neg, Int.cast_one, add_zero, neg_mul, one_mul,
    sub_neg_eq_add, fib_3] at hq
  norm_num at hq
  simp only [Nat.cast_add, Nat.cast_ofNat]
  rw [show (2 : ℤ) * 3 = 6 from rfl, hq, div_zpow_neg_one_pow]
  ring_nf

/-- `tprod` form of `hasProd_alternating_lucas_six_mul_sq_add_twenty_sqrt_five_fib`. -/
theorem tprod_alternating_lucas_six_mul_sq_add_twenty_sqrt_five_fib :
    (∏' m : ℕ,
      ((Int.lucas (6 * (m + 2)) : ℝ) ^ 2 +
        20 * √5 * (-1 : ℝ) ^ (m + 1) * (Int.fib (6 * (m + 2)) : ℝ)) /
      ((Int.lucas (6 * (m + 2)) : ℝ) ^ 2 -
        20 * √5 * (-1 : ℝ) ^ (m + 1) * (Int.fib (6 * (m + 2)) : ℝ))) =
      (38 - √5) / (38 + √5) :=
  hasProd_alternating_lucas_six_mul_sq_add_twenty_sqrt_five_fib.tprod_eq

/-! ### Part 5: Item 3 — Linear Lucas Infinite Products -/

/-- Linear Lucas infinite product along $6m + 1$:
$\prod_{m=0}^\infty \frac{L_{6(m+1)+1} + 8\sqrt{5}}{L_{6(m+1)+1} - 8\sqrt{5}} =
\frac{7 + 2\sqrt{5}}{7 - 2\sqrt{5}}$. -/
theorem hasProd_lucas_six_mul_add_one_add_eight_sqrt_five :
    HasProd (fun m : ℕ ↦
      ((Int.lucas (6 * (m + 1) + 1) : ℝ) + 8 * √5) /
      ((Int.lucas (6 * (m + 1) + 1) : ℝ) - 8 * √5))
      ((7 + 2 * √5) / (7 - 2 * √5)) := by
  have h := hasProd_lucas_add_opp_par (η := 1) (Or.inl rfl) (s := 3) (by decide) (by norm_num)
    (by decide) (by
      simp only [Nat.cast_ofNat, show ((3 + 1 : ℕ) : ℤ) = 4 from rfl, fib_3, lucas_4]
      push_cast; linarith [two_mul_sqrt_five_lt_seven])
  simp only [Nat.cast_ofNat, show ((3 + 1 : ℕ) : ℤ) = 4 from rfl, fib_3, lucas_3, lucas_4] at h
  norm_num at h
  rw [show (7 + √5 * 2) / (7 - √5 * 2) = (7 + 2 * √5) / (7 - 2 * √5) by ring] at h
  refine h.congr_fun fun k ↦ ?_
  ring_nf

/-- `tprod` form of `hasProd_lucas_six_mul_add_one_add_eight_sqrt_five`. -/
theorem tprod_lucas_six_mul_add_one_add_eight_sqrt_five :
    (∏' m : ℕ,
      ((Int.lucas (6 * (m + 1) + 1) : ℝ) + 8 * √5) /
      ((Int.lucas (6 * (m + 1) + 1) : ℝ) - 8 * √5)) =
      (7 + 2 * √5) / (7 - 2 * √5) :=
  hasProd_lucas_six_mul_add_one_add_eight_sqrt_five.tprod_eq

/-- Alternating linear Lucas infinite product along $4m + 1$:
$\prod_{m=0}^\infty \frac{L_{4(m+1)+1} + 3\sqrt{5}(-1)^m}{L_{4(m+1)+1} - 3\sqrt{5}(-1)^m} =
\frac{4 + \sqrt{5}}{4 - \sqrt{5}}$. -/
theorem hasProd_alternating_lucas_four_mul_add_one_add_three_sqrt_five :
    HasProd (fun m : ℕ ↦
      ((Int.lucas (4 * (m + 1) + 1) : ℝ) + 3 * √5 * (-1 : ℝ) ^ m) /
      ((Int.lucas (4 * (m + 1) + 1) : ℝ) - 3 * √5 * (-1 : ℝ) ^ m))
      ((4 + √5) / (4 - √5)) := by
  have h := hasProd_lucas_add_opp_par (η := -1) (Or.inr rfl) (s := 2) (by decide) (by norm_num)
    (by decide) (by
      simp only [Nat.cast_ofNat, show ((2 + 1 : ℕ) : ℤ) = 3 from rfl, fib_2, lucas_3]
      push_cast; linarith [sqrt_five_lt_four])
  simp only [Nat.cast_ofNat, show ((2 + 1 : ℕ) : ℤ) = 3 from rfl, fib_2, lucas_2, lucas_3] at h
  norm_num at h
  refine h.congr_fun fun k ↦ ?_
  rw [div_zpow_neg_one_pow]
  ring_nf

/-- `tprod` form of `hasProd_alternating_lucas_four_mul_add_one_add_three_sqrt_five`. -/
theorem tprod_alternating_lucas_four_mul_add_one_add_three_sqrt_five :
    (∏' m : ℕ,
      ((Int.lucas (4 * (m + 1) + 1) : ℝ) + 3 * √5 * (-1 : ℝ) ^ m) /
      ((Int.lucas (4 * (m + 1) + 1) : ℝ) - 3 * √5 * (-1 : ℝ) ^ m)) =
      (4 + √5) / (4 - √5) :=
  hasProd_alternating_lucas_four_mul_add_one_add_three_sqrt_five.tprod_eq

/-! ### Part 6: Item 4 — Unit-Numerator Infinite Products and Finite Product -/

/-- Infinite Fibonacci unit-numerator product along $4m$:
$\prod_{m=0}^\infty \frac{F_{4(m+1)} + 1}{F_{4(m+1)} - 1} = \sqrt{5}$. -/
theorem hasProd_fib_four_mul_add_one_div_sub_one :
    HasProd (fun m : ℕ ↦
      ((Int.fib (4 * (m + 1)) : ℝ) + 1) / ((Int.fib (4 * (m + 1)) : ℝ) - 1)) √5 := by
  have hdom : ∀ l : ℕ,
      binetW 1 2 ((l : ℤ) * 2 + 0) < binetW 1 2 (((l + 1 : ℕ) : ℤ) * 2 + 0) :=
    fun l ↦ binetW_lt_binetW_of_same_parity zero_lt_one (by omega) (by push_cast; omega)
      ⟨1, by push_cast; ring⟩
  have h := hasProd_one_add_prodArgZ_div_one_sub zero_lt_one (Or.inr rfl) (s := 2) (r := 0)
    (by decide) hdom
  have hrhs : ((binetW 1 2 (((2 : ℕ) : ℤ) + (0 : ℕ)) + binetW 1 2 (0 : ℕ)) /
        (binetW 1 2 (((2 : ℕ) : ℤ) + (0 : ℕ)) - binetW 1 2 (0 : ℕ))) *
      ((domRoot 1 ^ 2 - 1) / (domRoot 1 ^ 2 + 1)) = √5 := by
    rw [Nat.cast_ofNat, Nat.cast_zero, add_zero, binetW_one_two_param, binetW_two_zero, lucas_2,
      Int.cast_ofNat, domRoot_one_eq_goldenRatio, Real.goldenRatio_sq]
    have h1 : ((3 : ℝ) + 2) / (3 - 2) = 5 := by norm_num
    have h2 : Real.goldenRatio + 1 + 1 = √5 * Real.goldenRatio := by
      rw [Real.goldenRatio]
      linear_combination -1 / 2 * sq_sqrt_five
    rw [h1, show Real.goldenRatio + 1 - 1 = Real.goldenRatio by ring, h2]
    field_simp [goldenRatio_pos.ne', sqrt_five_ne_zero]
    rw [sq_sqrt_five]
  rw [hrhs] at h
  refine h.congr_fun fun m ↦ ?_
  have hq := prodArgZ_one_two_one_two_zero_eq (m + 1) (by omega)
  push_cast at hq
  exact hq.symm

/-- `tprod` form of `hasProd_fib_four_mul_add_one_div_sub_one`. -/
theorem tprod_fib_four_mul_add_one_div_sub_one :
    (∏' m : ℕ, ((Int.fib (4 * (m + 1)) : ℝ) + 1) / ((Int.fib (4 * (m + 1)) : ℝ) - 1)) = √5 :=
  hasProd_fib_four_mul_add_one_div_sub_one.tprod_eq

/-- Infinite Lucas unit-numerator product along odd indices $2m + 1$:
$\prod_{m=0}^\infty \frac{L_{2(m+1)+1} + 1}{L_{2(m+1)+1} - 1} = \sqrt{5}$. -/
theorem hasProd_lucas_odd_add_one_div_sub_one :
    HasProd (fun m : ℕ ↦
      ((Int.lucas (2 * (m + 1) + 1) : ℝ) + 1) / ((Int.lucas (2 * (m + 1) + 1) : ℝ) - 1)) √5 := by
  have h := hasProd_dup_binetW zero_lt_one (i := 2) (Or.inr rfl) (η := 1) (Or.inl rfl)
    (s := 1) (r := 1) le_rfl (by decide)
  have hrhs : rhoW 1 2 ((1 + 1 : ℕ) : ℤ) = √5 := by
    rw [rhoW_def, show ((1 + 1 : ℕ) : ℤ) = 2 from rfl, binetW_one_two_param, lucas_2]
    norm_num
  rw [hrhs] at h
  refine h.congr_fun fun m ↦ ?_
  rw [dupJPrime_two, Nat.cast_one, dupJ_one_one, binetW_two_one, binetW_one_two_param]
  push_cast; simp

/-- `tprod` form of `hasProd_lucas_odd_add_one_div_sub_one`. -/
theorem tprod_lucas_odd_add_one_div_sub_one :
    (∏' m : ℕ, ((Int.lucas (2 * (m + 1) + 1) : ℝ) + 1) / ((Int.lucas (2 * (m + 1) + 1) : ℝ) - 1)) =
      √5 :=
  hasProd_lucas_odd_add_one_div_sub_one.tprod_eq

/-- Equality of the infinite Fibonacci product along $4m$ and the infinite Lucas product along
$2m + 1$. -/
theorem tprod_fib_four_mul_eq_tprod_lucas_odd :
    (∏' m : ℕ, ((Int.fib (4 * (m + 1)) : ℝ) + 1) / ((Int.fib (4 * (m + 1)) : ℝ) - 1)) =
      ∏' m : ℕ, ((Int.lucas (2 * (m + 1) + 1) : ℝ) + 1) / ((Int.lucas (2 * (m + 1) + 1) : ℝ) - 1) :=
  tprod_fib_four_mul_add_one_div_sub_one.trans tprod_lucas_odd_add_one_div_sub_one.symm

/-- Golden-ratio cube infinite product:
$\prod_{m=0}^\infty \frac{\sqrt{5} F_{2(m+1)} + 1}{\sqrt{5} F_{2(m+1)} - 1} = \varphi^3$. -/
theorem hasProd_sqrt_five_fib_even_add_one_div_sub_one :
    HasProd (fun m : ℕ ↦
      (√5 * (Int.fib (2 * (m + 1)) : ℝ) + 1) / (√5 * (Int.fib (2 * (m + 1)) : ℝ) - 1))
      (Real.goldenRatio ^ 3) := by
  have h := hasProd_dup_binetW zero_lt_one (i := 1) (Or.inl rfl) (η := 1) (Or.inl rfl)
    (s := 1) (r := 0) le_rfl (by decide)
  have hrhs : rhoW 1 1 ((1 + 0 : ℕ) : ℤ) = Real.goldenRatio ^ 3 := by
    rw [rhoW_def, Nat.add_zero, Nat.cast_one, binetW_one_one_param]
    simp only [Int.fib_one, Int.cast_one, mul_one]
    have hsub : √5 - 2 ≠ 0 := (sub_pos.mpr two_lt_sqrt_five).ne'
    have hg3 : Real.goldenRatio ^ 3 = 2 + √5 := by
      calc
        Real.goldenRatio ^ 3 = Real.goldenRatio * Real.goldenRatio ^ 2 := by ring
        _ = Real.goldenRatio * (Real.goldenRatio + 1) := by rw [Real.goldenRatio_sq]
        _ = Real.goldenRatio ^ 2 + Real.goldenRatio := by ring
        _ = 2 * Real.goldenRatio + 1 := by rw [Real.goldenRatio_sq]; ring
        _ = 2 + √5 := by rw [Real.goldenRatio]; ring
    have hsq : (√5 + 2) / (√5 - 2) = (Real.goldenRatio ^ 3) ^ 2 := by
      rw [hg3, div_eq_iff hsub]
      linear_combination -(√5 + 2) * sq_sqrt_five
    rw [hsq, Real.sqrt_sq (pow_nonneg goldenRatio_pos.le 3)]
  rw [hrhs] at h
  refine h.congr_fun fun m ↦ ?_
  rw [dupJPrime_one, Nat.cast_one, dupJ_one_one, show 3 - 2 = 1 from rfl, binetW_two_one,
    binetW_one_one_param]
  push_cast; simp

/-- `tprod` form of `hasProd_sqrt_five_fib_even_add_one_div_sub_one`. -/
theorem tprod_sqrt_five_fib_even_add_one_div_sub_one :
    (∏' m : ℕ,
      (√5 * (Int.fib (2 * (m + 1)) : ℝ) + 1) / (√5 * (Int.fib (2 * (m + 1)) : ℝ) - 1)) =
      Real.goldenRatio ^ 3 :=
  hasProd_sqrt_five_fib_even_add_one_div_sub_one.tprod_eq

/-- Golden-ratio infinite product:
$\prod_{m=0}^\infty \frac{L_{4(m+1)+1} + \sqrt{5}}{L_{4(m+1)+1} - \sqrt{5}} = \varphi$. -/
theorem hasProd_lucas_four_mul_add_one_add_sqrt_five_div_sub :
    HasProd (fun m : ℕ ↦
      ((Int.lucas (4 * (m + 1) + 1) : ℝ) + √5) /
      ((Int.lucas (4 * (m + 1) + 1) : ℝ) - √5)) Real.goldenRatio := by
  have h := hasProd_dup_binetW zero_lt_one (i := 1) (Or.inl rfl) (η := 1) (Or.inl rfl)
    (s := 2) (r := 1) (by decide) (by decide)
  have hrhs : rhoW 1 1 ((2 + 1 : ℕ) : ℤ) = Real.goldenRatio := by
    rw [rhoW_def, show ((2 + 1 : ℕ) : ℤ) = 3 from rfl, binetW_one_one_param, fib_3]
    push_cast
    have hsub : √5 * 2 - 2 ≠ 0 := by linarith [two_lt_sqrt_five]
    have hsq : (√5 * 2 + 2) / (√5 * 2 - 2) = Real.goldenRatio ^ 2 := by
      rw [Real.goldenRatio_sq, Real.goldenRatio, div_eq_iff hsub]
      linear_combination -sq_sqrt_five
    rw [hsq, Real.sqrt_sq goldenRatio_pos.le]
  rw [hrhs] at h
  refine h.congr_fun fun m ↦ ?_
  rw [dupJPrime_one, Nat.cast_ofNat, dupJ_one_two, show 3 - 1 = 2 from rfl, binetW_one_one_param,
    binetW_one_two_param, fib_2]
  push_cast; simp

/-- `tprod` form of `hasProd_lucas_four_mul_add_one_add_sqrt_five_div_sub`. -/
theorem tprod_lucas_four_mul_add_one_add_sqrt_five_div_sub :
    (∏' m : ℕ,
      ((Int.lucas (4 * (m + 1) + 1) : ℝ) + √5) /
      ((Int.lucas (4 * (m + 1) + 1) : ℝ) - √5)) = Real.goldenRatio :=
  hasProd_lucas_four_mul_add_one_add_sqrt_five_div_sub.tprod_eq

/-- Finite Fibonacci product over $m = 1, \dots, N$:
$\prod_{m=1}^N \frac{F_{4m} + 1}{F_{4m} - 1} = \frac{L_{2N+1}}{F_{2N+1}}$. -/
theorem prod_Icc_fib_four_mul_add_one_div_sub_one (N : ℕ) :
    (∏ m ∈ Finset.Icc 1 N, ((Int.fib (4 * m) : ℝ) + 1) / ((Int.fib (4 * m) : ℝ) - 1)) =
      (Int.lucas (2 * N + 1) : ℝ) / (Int.fib (2 * N + 1) : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hdom : ∀ l ≤ N,
        binetW 1 2 ((l : ℤ) * 2 + 0) < binetW 1 2 (((l + 1 : ℕ) : ℤ) * 2 + 0) :=
      fun l _ ↦ binetW_lt_binetW_of_same_parity zero_lt_one (by omega) (by push_cast; omega)
        ⟨1, by push_cast; ring⟩
    have h := prod_Icc_one_add_prodArgZ_div_one_sub zero_lt_one (Or.inr rfl) (Or.inl rfl)
      (s := 2) (r := 0) (by decide) hN hdom
    have hcongr : (∏ m ∈ Finset.Icc 1 N,
          ((1 + prodArgZ 1 2 1 2 0 m) / (1 - prodArgZ 1 2 1 2 0 m)) ^ ((1 : ℤ) ^ (m - 1))) =
        ∏ m ∈ Finset.Icc 1 N, ((Int.fib (4 * m) : ℝ) + 1) / ((Int.fib (4 * m) : ℝ) - 1) := by
      refine Finset.prod_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      rw [one_pow, zpow_one, prodArgZ_one_two_one_two_zero_eq m hm.1]
    rw [hcongr] at h
    rw [h]
    have h1 : (binetW 1 2 (((2 : ℕ) : ℤ) + (0 : ℕ)) + binetW 1 2 (0 : ℕ)) /
        (binetW 1 2 (((2 : ℕ) : ℤ) + (0 : ℕ)) - binetW 1 2 (0 : ℕ)) = 5 := by
      rw [Nat.cast_ofNat, Nat.cast_zero, add_zero, binetW_one_two_param, binetW_two_zero, lucas_2]
      norm_num
    have hsub : binetW 1 2 ((2 : ℕ) * (N : ℤ) + (2 : ℕ) + (0 : ℕ)) -
        (1 : ℝ) * binetW 1 2 ((2 : ℕ) * (N : ℤ) + (0 : ℕ)) =
        (Int.lucas (2 * N + 1) : ℝ) := by
      have hadd := binetW_add_sub_of_eq_neg_neg_one_pow 1 2 (η := 1) ((2 : ℤ) * N + 1) 1
        (by norm_num)
      rw [show (2 : ℤ) * N + 1 + 1 = (2 : ℕ) * (N : ℤ) + (2 : ℕ) + (0 : ℕ) by push_cast; ring,
        show (2 : ℤ) * N + 1 - 1 = (2 : ℕ) * (N : ℤ) + (0 : ℕ) by push_cast; ring,
        Int.cast_one, one_mul, binetW_two_one, mul_one] at hadd
      rw [one_mul, hadd, binetW_one_two_param]
    have hadd_sum : binetW 1 2 ((2 : ℕ) * (N : ℤ) + (2 : ℕ) + (0 : ℕ)) +
        (1 : ℝ) * binetW 1 2 ((2 : ℕ) * (N : ℤ) + (0 : ℕ)) =
        5 * (Int.fib (2 * N + 1) : ℝ) := by
      have hadd := binetW_add_sub_of_eq_neg_one_pow 1 (Or.inr rfl) (η := -1) ((2 : ℤ) * N + 1) 1
        (by norm_num)
      rw [show (2 : ℤ) * N + 1 + 1 = (2 : ℕ) * (N : ℤ) + (2 : ℕ) + (0 : ℕ) by push_cast; ring,
        show (2 : ℤ) * N + 1 - 1 = (2 : ℕ) * (N : ℤ) + (0 : ℕ) by push_cast; ring,
        show 3 - 2 = 1 from rfl, Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add,
        binetW_one_one_param, binetW_one_one_param] at hadd
      simp only [Int.fib_one, Int.cast_one, mul_one] at hadd
      rw [one_mul, hadd]
      calc
        √5 * (Int.fib ((2 : ℤ) * N + 1) : ℝ) * √5 =
            (√5) ^ 2 * (Int.fib ((2 : ℤ) * N + 1) : ℝ) := by ring
        _ = 5 * (Int.fib (2 * N + 1) : ℝ) := by rw [sq_sqrt_five]
    rw [h1, Int.cast_one, one_pow, zpow_one, hsub, hadd_sum]
    have hF_ne : (Int.fib (2 * N + 1) : ℝ) ≠ 0 := (fib_pos_of_pos (by omega)).ne'
    field_simp [hF_ne]

/-! ### Part 7: Item 5 — Paired Fibonacci and Lucas Quotient Identities -/

/-- Half-sum circular Fibonacci quotient identity for $n \ge 2$:
$\arctan(F_{n-1} / F_n) = \frac{1}{2}(\arctan 2 + (-1)^n \arctan(2 / L_{2n-1}))$. -/
theorem arctan_fib_sub_one_div_eq_half {n : ℤ} (hn : 2 ≤ n) :
    Real.arctan ((Int.fib (n - 1) : ℝ) / (Int.fib n : ℝ)) =
      (1 / 2 : ℝ) *
        (Real.arctan 2 + (-1 : ℝ) ^ n * Real.arctan (2 / (Int.lucas (2 * n - 1) : ℝ))) := by
  have h := invTrig_binetW_sub_div_eq_half zero_lt_one (Or.inl rfl) (n := n) (k := 1)
    le_rfl (by omega)
  rw [show (-1 : ℤ) ^ (1 + 1 : ℤ).natAbs = 1 by decide] at h
  simp only [invTrig_one, binetW_one_one_param, binetW_one_two_param, binetW_two_one,
    div_one, Nat.cast_one] at h
  rw [mul_div_mul_left _ _ sqrt_five_ne_zero,
    show n + 1 + 1 = n + 2 by ring,
    show (-1 : ℝ) ^ (n + 2) = (-1 : ℝ) ^ n by
      rw [zpow_add₀ (by norm_num)]; norm_num] at h
  exact h

/-- Half-sum circular Lucas quotient identity for $n \ge 2$:
$\arctan(L_{n-1} / L_n) = \frac{1}{2}(\arctan 2 - (-1)^n \arctan(2 / L_{2n-1}))$. -/
theorem arctan_lucas_sub_one_div_eq_half {n : ℤ} (hn : 2 ≤ n) :
    Real.arctan ((Int.lucas (n - 1) : ℝ) / (Int.lucas n : ℝ)) =
      (1 / 2 : ℝ) *
        (Real.arctan 2 - (-1 : ℝ) ^ n * Real.arctan (2 / (Int.lucas (2 * n - 1) : ℝ))) := by
  have h := invTrig_binetW_sub_div_eq_half zero_lt_one (Or.inr rfl) (n := n) (k := 1)
    le_rfl (by omega)
  rw [show (-1 : ℤ) ^ (1 + 1 : ℤ).natAbs = 1 by decide] at h
  simp only [invTrig_one, binetW_one_two_param, binetW_two_one, div_one, Nat.cast_ofNat] at h
  rw [show n + 1 + 2 = n + 3 by ring,
    show (-1 : ℝ) ^ (n + 3) = -((-1 : ℝ) ^ n) by
      rw [zpow_add₀ (by norm_num)]; norm_num] at h
  linarith

/-- Paired circular Fibonacci–Lucas quotient sum identity for $n \ge 2$:
$\arctan(F_{n-1} / F_n) + \arctan(L_{n-1} / L_n) = \arctan 2$. -/
theorem arctan_fib_quot_add_arctan_lucas_quot {n : ℤ} (hn : 2 ≤ n) :
    Real.arctan ((Int.fib (n - 1) : ℝ) / (Int.fib n : ℝ)) +
      Real.arctan ((Int.lucas (n - 1) : ℝ) / (Int.lucas n : ℝ)) = Real.arctan 2 := by
  linarith [arctan_fib_sub_one_div_eq_half hn, arctan_lucas_sub_one_div_eq_half hn]

/-- Paired hyperbolic Fibonacci–Lucas quotient sum identity for $n \ge 3$:
$\mathrm{artanh}(F_{n-2} / F_n) + \mathrm{artanh}(L_{n-2} / L_n) = \mathrm{artanh}(2 / 3)$. -/
theorem artanh_fib_quot_add_artanh_lucas_quot {n : ℤ} (hn : 3 ≤ n) :
    Real.artanh ((Int.fib (n - 2) : ℝ) / (Int.fib n : ℝ)) +
      Real.artanh ((Int.lucas (n - 2) : ℝ) / (Int.lucas n : ℝ)) = Real.artanh (2 / 3) := by
  have h := invTrig_binetW_sub_div_add_two zero_lt_one (n := n) (k := 2) (by norm_num) (by omega)
  simp only [show (2 + 1 : ℤ).natAbs = 3 by rfl, show (-1 : ℤ) ^ 3 = -1 by norm_num,
    invTrig_neg_one, binetW_one_one_param, binetW_one_two_param, lucas_2] at h
  rw [mul_div_mul_left _ _ sqrt_five_ne_zero] at h
  norm_num at h
  exact h

end Papers.arxiv_2610_24667
