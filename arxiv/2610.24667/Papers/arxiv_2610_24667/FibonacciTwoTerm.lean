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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fibonacci and Lucas Two-Term Inverse Tangent Identities

This module formalizes Section 7.1 of Belbachir (`arXiv:2610.24667`) on top of
`Papers.arxiv_2610_24667.Preliminaries` and `Papers.arxiv_2610_24667.TwoTermSeries`,
specializing the general two-term inverse circular and hyperbolic tangent identities to $x = 1$
and $k \in \{1, 2\}$ directly in terms of the two-sided Fibonacci numbers `Int.fib` and Lucas
numbers `Int.lucas`, all under standard Lean axioms.

## Main declarations

* **Equal-numerator Fibonacci and Lucas two-term identities (Corollary `\label{C1}`)**:
  * Unified `invTrig` forms (`invTrig_fib_sub_one_add`, `invTrig_fib_sub_one_sub`,
    `invTrig_fib_sub_two_add`, `invTrig_fib_sub_two_sub`, `invTrig_lucas_sub_one_add`,
    `invTrig_lucas_sub_one_sub`, `invTrig_lucas_sub_two_add`, `invTrig_lucas_sub_two_sub`).
  * All 8 circular (`Real.arctan`) identities (`arctan_fib_sub_one_add`, `arctan_fib_sub_one_sub`,
    `arctan_fib_sub_two_add`, `arctan_fib_sub_two_sub`, `arctan_lucas_sub_one_add`,
    `arctan_lucas_sub_one_sub`, `arctan_lucas_sub_two_add`, `arctan_lucas_sub_two_sub`) and all 8
    hyperbolic (`Real.artanh`) identities (`artanh_fib_sub_one_add`, `artanh_fib_sub_one_sub`,
    `artanh_fib_sub_two_add`, `artanh_fib_sub_two_sub`, `artanh_lucas_sub_one_add`,
    `artanh_lucas_sub_one_sub`, `artanh_lucas_sub_two_add`, `artanh_lucas_sub_two_sub`),
    including the sharp $n = 3$ and $n = 4$ hyperbolic boundary cases.
* **Consecutive-quotient Fibonacci and Lucas two-term identities (Corollary `\label{C2}`)**:
  * Unified `invTrig` forms (`invTrig_fib_quot_sub_of_mul_eq_one`,
    `invTrig_fib_quot_sub_of_mul_eq_neg_one`, `invTrig_lucas_quot_sub_of_mul_eq_one`,
    `invTrig_lucas_quot_sub_of_mul_eq_neg_one`, `invTrig_fib_quot_two_sub_of_mul_eq_one`,
    `invTrig_fib_quot_two_sub_of_mul_eq_neg_one`, `invTrig_lucas_quot_two_sub_of_mul_eq_one`,
    `invTrig_lucas_quot_two_sub_of_mul_eq_neg_one`).
  * All 16 explicit `Real.arctan` and `Real.artanh` identities, starting with the four named
    step-1 Fibonacci identities (`arctan_fib_quot_sub`, `artanh_fib_quot_sub`,
    `arctan_fib_quot_add`, `artanh_fib_quot_add`) and continuing through the step-1 Lucas,
    step-2 Fibonacci, and step-2 Lucas relations.

## Source correspondence

* `Trig1_arxiv_final.tex`, Section 7.1:
  * Corollary `\label{C1}` (lines 292–303): equal-numerator identities for $k = 1, 2$ and
    $i = 1, 2$ across $\eta = \pm 1$ and $\theta = \pm 1$.
  * Corollary `\label{C2}` (lines 307–318) and lines 320–324: consecutive-quotient identities
    for $k = 1, 2$ and $i = 1, 2$ across $\theta = \pm 1$ and $\eta = \pm 1$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_24667

/-! ### Part 1: Specialization Helpers at $x = 1$ -/

private lemma binetW_one_one_one : binetW 1 1 1 = √5 := by
  rw [binetW_one_one_param]; norm_num

private lemma binetW_one_one_two : binetW 1 1 2 = √5 := by
  rw [binetW_one_one_param]; norm_num

private lemma binetW_one_two_one : binetW 1 2 1 = 1 := by
  rw [binetW_one_two_param]; norm_num

private lemma lucas_two : Int.lucas 2 = 3 := by
  rw [show (2 : ℤ) = 0 + 2 from rfl, Int.lucas_add_two, Int.lucas_zero]
  norm_num [Int.lucas_one]

private lemma binetW_one_two_two : binetW 1 2 2 = 3 := by
  rw [binetW_one_two_param, lucas_two]; norm_num

private lemma fib_pos_of_one_le {m : ℤ} (hm : 1 ≤ m) : (0 : ℝ) < (Int.fib m : ℝ) := by
  have h := binetW_pos zero_lt_one (i := 1) hm
  rw [binetW_one_one_param] at h
  exact pos_of_mul_pos_right h (Real.sqrt_nonneg 5)

private lemma lucas_pos_of_one_le {m : ℤ} (hm : 1 ≤ m) : (0 : ℝ) < (Int.lucas m : ℝ) := by
  have h := binetW_pos zero_lt_one (i := 2) hm
  rwa [binetW_one_two_param] at h

private lemma neg_one_pow_natAbs_eq_one_of_even {m : ℤ} (hm : Even m) :
    (-1 : ℤ) ^ m.natAbs = 1 := by
  rw [← Int.coe_negOnePow ℤ m, Int.negOnePow_even m hm]
  rfl

private lemma neg_one_pow_natAbs_eq_neg_one_of_odd {m : ℤ} (hm : Odd m) :
    (-1 : ℤ) ^ m.natAbs = -1 := by
  rw [← Int.coe_negOnePow ℤ m, Int.negOnePow_odd m hm]
  rfl

private lemma neg_one_pow_natAbs_sub_one_eq_add_one (n : ℤ) :
    (-1 : ℤ) ^ (n - 1).natAbs = (-1 : ℤ) ^ (n + 1).natAbs := by
  have hev : Even ((n - 1) - (n + 1)) := ⟨-1, by ring⟩
  rw [← Int.coe_negOnePow ℤ (n - 1), ← Int.coe_negOnePow ℤ (n + 1),
    (Int.negOnePow_eq_iff (n - 1) (n + 1)).mpr hev]

private lemma neg_one_pow_natAbs_sub_two_eq (n : ℤ) :
    (-1 : ℤ) ^ (n - 2).natAbs = (-1 : ℤ) ^ n.natAbs := by
  have hev : Even ((n - 2) - n) := ⟨-1, by ring⟩
  rw [← Int.coe_negOnePow ℤ (n - 2), ← Int.coe_negOnePow ℤ n,
    (Int.negOnePow_eq_iff (n - 2) n).mpr hev]

private lemma sqrt_five_pos : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt_five_ne_zero : (√5 : ℝ) ≠ 0 := sqrt_five_pos.ne'

private lemma sq_sqrt_five : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private lemma sqrt_five_div_mul (a : ℝ) : √5 / (√5 * a) = 1 / a := by
  have h := mul_div_mul_left (1 : ℝ) a sqrt_five_ne_zero
  rwa [mul_one] at h

private lemma binetW_one_one_lt_sub_of_one_div_fib_lt_one {m : ℤ} (hm : 1 ≤ m)
    (hlt : (1 : ℝ) / (Int.fib m : ℝ) < 1) : binetW 1 1 1 < binetW 1 1 m := by
  have hF : (0 : ℝ) < (Int.fib m : ℝ) := fib_pos_of_one_le hm
  have h1 : (1 : ℝ) < (Int.fib m : ℝ) := (div_lt_one hF).mp hlt
  rw [binetW_one_one_one, binetW_one_one_param]
  nlinarith [sqrt_five_pos]

private lemma binetW_one_two_lt_sub_of_one_div_fib_lt_one {m : ℤ} (hm : 1 ≤ m)
    (hlt : (1 : ℝ) / (Int.fib m : ℝ) < 1) : binetW 1 1 2 < binetW 1 1 m := by
  rw [binetW_one_one_two, ← binetW_one_one_one]
  exact binetW_one_one_lt_sub_of_one_div_fib_lt_one hm hlt

private lemma binetW_one_one_lt_lucas_of_sqrt_five_div_lt_one {m : ℤ} (hm : 1 ≤ m)
    (hlt : √5 / (Int.lucas m : ℝ) < 1) : binetW 1 1 1 < binetW 1 2 m := by
  have hL : (0 : ℝ) < (Int.lucas m : ℝ) := lucas_pos_of_one_le hm
  rw [binetW_one_one_one, binetW_one_two_param]
  exact (div_lt_one hL).mp hlt

private lemma binetW_one_two_lt_lucas_of_sqrt_five_div_lt_one {m : ℤ} (hm : 1 ≤ m)
    (hlt : √5 / (Int.lucas m : ℝ) < 1) : binetW 1 1 2 < binetW 1 2 m := by
  have hL : (0 : ℝ) < (Int.lucas m : ℝ) := lucas_pos_of_one_le hm
  rw [binetW_one_one_two, binetW_one_two_param]
  exact (div_lt_one hL).mp hlt

/-! ### Part 2: Equal-Numerator Fibonacci and Lucas Two-Term Identities (Corollary 7.1) -/

/-- **Unified Fibonacci step-1 subtraction identity.** For $n \ge 2$ and
$\theta = (-1)^{n+1}$, under the hyperbolic domain condition $1 / F_{n-1} < 1$ when $\theta = -1$,
$T_\theta(1 / F_{n-1}) - T_\theta(1 / F_{n+1}) = T_\theta(1 / F_n)$. -/
theorem invTrig_fib_sub_one_add {n : ℤ} (hn : 2 ≤ n)
    (hdom : (-1 : ℤ) ^ (n + 1).natAbs = -1 → (1 : ℝ) / (Int.fib (n - 1) : ℝ) < 1) :
    let θ : ℤ := (-1 : ℤ) ^ (n + 1).natAbs
    invTrig θ (1 / (Int.fib (n - 1) : ℝ)) - invTrig θ (1 / (Int.fib (n + 1) : ℝ)) =
      invTrig θ (1 / (Int.fib n : ℝ)) := by
  have h := (invTrig_binetW_sub_add_of_eq_neg_neg_one_pow (x := 1) zero_lt_one
    (i := 1) (Or.inl rfl) (η := 1) (Or.inl rfl) (n := n) (k := 1) le_rfl (by omega)
    (by norm_num) (fun hneg ↦ by
      have hidx : (-1 : ℤ) ^ (n - 1 + ((1 : ℕ) : ℤ) - 1).natAbs =
          (-1 : ℤ) ^ (n + 1).natAbs := by
        rw [show n - 1 + ((1 : ℕ) : ℤ) - 1 = n - 1 by push_cast; ring]
        exact neg_one_pow_natAbs_sub_one_eq_add_one n
      rw [hidx, mul_one] at hneg
      exact binetW_one_one_lt_sub_of_one_div_fib_lt_one (by omega) (hdom hneg))).1
  have hidx : (-1 : ℤ) ^ (n - 1 + ((1 : ℕ) : ℤ) - 1).natAbs = (-1 : ℤ) ^ (n + 1).natAbs := by
    rw [show n - 1 + ((1 : ℕ) : ℤ) - 1 = n - 1 by push_cast; ring]
    exact neg_one_pow_natAbs_sub_one_eq_add_one n
  rw [hidx, mul_one, binetW_one_one_one, binetW_one_two_one] at h
  simp only [Int.cast_one, one_mul, mul_one, binetW_one_one_param] at h
  have h1 : √5 / (√5 * (Int.fib (n - 1) : ℝ)) = 1 / (Int.fib (n - 1) : ℝ) :=
    sqrt_five_div_mul _
  have h2 : √5 / (√5 * (Int.fib (n + 1) : ℝ)) = 1 / (Int.fib (n + 1) : ℝ) :=
    sqrt_five_div_mul _
  have h3 : √5 / (√5 * (Int.fib n : ℝ)) = 1 / (Int.fib n : ℝ) := sqrt_five_div_mul _
  rwa [h1, h2, h3] at h

/-- **Unified Fibonacci step-1 addition identity.** For $n \ge 2$ and
$\theta = -(-1)^{n+1}$, under the hyperbolic domain condition $1 / F_{n-1} < 1$ when
$\theta = -1$, $T_\theta(1 / F_{n-1}) + T_\theta(1 / F_{n+1}) = T_\theta(L_n / F_n^2)$. -/
theorem invTrig_fib_sub_one_sub {n : ℤ} (hn : 2 ≤ n)
    (hdom : (-1 : ℤ) ^ (n + 1).natAbs * (-1) = -1 → (1 : ℝ) / (Int.fib (n - 1) : ℝ) < 1) :
    let θ : ℤ := (-1 : ℤ) ^ (n + 1).natAbs * (-1)
    invTrig θ (1 / (Int.fib (n - 1) : ℝ)) + invTrig θ (1 / (Int.fib (n + 1) : ℝ)) =
      invTrig θ ((Int.lucas n : ℝ) / (Int.fib n : ℝ) ^ 2) := by
  have h := invTrig_binetW_sub_add_of_eq_neg_one_pow (x := 1) zero_lt_one
    (i := 1) (Or.inl rfl) (η := -1) (Or.inr rfl) (n := n) (k := 1) le_rfl (by omega)
    (by norm_num) (fun hneg ↦ by
      have hidx : (-1 : ℤ) ^ (n - 1 + ((1 : ℕ) : ℤ) - 1).natAbs =
          (-1 : ℤ) ^ (n + 1).natAbs := by
        rw [show n - 1 + ((1 : ℕ) : ℤ) - 1 = n - 1 by push_cast; ring]
        exact neg_one_pow_natAbs_sub_one_eq_add_one n
      rw [hidx] at hneg
      exact binetW_one_one_lt_sub_of_one_div_fib_lt_one (by omega) (hdom hneg))
  have hidx : (-1 : ℤ) ^ (n - 1 + ((1 : ℕ) : ℤ) - 1).natAbs = (-1 : ℤ) ^ (n + 1).natAbs := by
    rw [show n - 1 + ((1 : ℕ) : ℤ) - 1 = n - 1 by push_cast; ring]
    exact neg_one_pow_natAbs_sub_one_eq_add_one n
  dsimp only at h
  rw [hidx, binetW_one_one_one, show 3 - 1 = 2 from rfl] at h
  simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add, sq_sqrt_five,
    binetW_one_two_param, binetW_one_one_param] at h
  have h1 : √5 / (√5 * (Int.fib (n - 1) : ℝ)) = 1 / (Int.fib (n - 1) : ℝ) :=
    sqrt_five_div_mul _
  have h2 : √5 / (√5 * (Int.fib (n + 1) : ℝ)) = 1 / (Int.fib (n + 1) : ℝ) :=
    sqrt_five_div_mul _
  have h3 : 5 * (Int.lucas n : ℝ) / (√5 * (Int.fib n : ℝ)) ^ 2 =
      (Int.lucas n : ℝ) / (Int.fib n : ℝ) ^ 2 := by
    rw [mul_pow, sq_sqrt_five]
    exact mul_div_mul_left _ _ (by norm_num)
  rwa [h1, h2, h3] at h

/-- **Unified Fibonacci step-2 subtraction identity.** For $n \ge 3$ and $\theta = (-1)^n$,
under the hyperbolic domain condition $1 / F_{n-2} < 1$ when $\theta = -1$,
$T_\theta(1 / F_{n-2}) - T_\theta(1 / F_{n+2}) = T_\theta(L_n / F_n^2)$. -/
theorem invTrig_fib_sub_two_add {n : ℤ} (hn : 3 ≤ n)
    (hdom : (-1 : ℤ) ^ n.natAbs = -1 → (1 : ℝ) / (Int.fib (n - 2) : ℝ) < 1) :
    let θ : ℤ := (-1 : ℤ) ^ n.natAbs
    invTrig θ (1 / (Int.fib (n - 2) : ℝ)) - invTrig θ (1 / (Int.fib (n + 2) : ℝ)) =
      invTrig θ ((Int.lucas n : ℝ) / (Int.fib n : ℝ) ^ 2) := by
  have h := invTrig_binetW_sub_add_of_eq_neg_one_pow (x := 1) zero_lt_one
    (i := 1) (Or.inl rfl) (η := 1) (Or.inl rfl) (n := n) (k := 2) (by norm_num) (by omega)
    (by norm_num) (fun hneg ↦ by
      have hidx : (-1 : ℤ) ^ (n - 2 + ((1 : ℕ) : ℤ) - 1).natAbs = (-1 : ℤ) ^ n.natAbs := by
        rw [show n - 2 + ((1 : ℕ) : ℤ) - 1 = n - 2 by push_cast; ring]
        exact neg_one_pow_natAbs_sub_two_eq n
      rw [hidx, mul_one] at hneg
      exact binetW_one_two_lt_sub_of_one_div_fib_lt_one (by omega) (hdom hneg))
  have hidx : (-1 : ℤ) ^ (n - 2 + ((1 : ℕ) : ℤ) - 1).natAbs = (-1 : ℤ) ^ n.natAbs := by
    rw [show n - 2 + ((1 : ℕ) : ℤ) - 1 = n - 2 by push_cast; ring]
    exact neg_one_pow_natAbs_sub_two_eq n
  dsimp only at h
  rw [hidx, mul_one, binetW_one_one_two, show 3 - 1 = 2 from rfl] at h
  simp only [Int.cast_one, one_mul, sq_sqrt_five, binetW_one_two_param,
    binetW_one_one_param] at h
  have h1 : √5 / (√5 * (Int.fib (n - 2) : ℝ)) = 1 / (Int.fib (n - 2) : ℝ) :=
    sqrt_five_div_mul _
  have h2 : √5 / (√5 * (Int.fib (n + 2) : ℝ)) = 1 / (Int.fib (n + 2) : ℝ) :=
    sqrt_five_div_mul _
  have h3 : 5 * (Int.lucas n : ℝ) / (√5 * (Int.fib n : ℝ)) ^ 2 =
      (Int.lucas n : ℝ) / (Int.fib n : ℝ) ^ 2 := by
    rw [mul_pow, sq_sqrt_five]
    exact mul_div_mul_left _ _ (by norm_num)
  rwa [h1, h2, h3] at h

/-- **Unified Fibonacci step-2 addition identity.** For $n \ge 3$ and $\theta = -(-1)^n$,
under the hyperbolic domain condition $1 / F_{n-2} < 1$ when $\theta = -1$,
$T_\theta(1 / F_{n-2}) + T_\theta(1 / F_{n+2}) = T_\theta(3 / F_n)$. -/
theorem invTrig_fib_sub_two_sub {n : ℤ} (hn : 3 ≤ n)
    (hdom : (-1 : ℤ) ^ n.natAbs * (-1) = -1 → (1 : ℝ) / (Int.fib (n - 2) : ℝ) < 1) :
    let θ : ℤ := (-1 : ℤ) ^ n.natAbs * (-1)
    invTrig θ (1 / (Int.fib (n - 2) : ℝ)) + invTrig θ (1 / (Int.fib (n + 2) : ℝ)) =
      invTrig θ (3 / (Int.fib n : ℝ)) := by
  have h := (invTrig_binetW_sub_add_of_eq_neg_neg_one_pow (x := 1) zero_lt_one
    (i := 1) (Or.inl rfl) (η := -1) (Or.inr rfl) (n := n) (k := 2) (by norm_num) (by omega)
    (by norm_num) (fun hneg ↦ by
      have hidx : (-1 : ℤ) ^ (n - 2 + ((1 : ℕ) : ℤ) - 1).natAbs = (-1 : ℤ) ^ n.natAbs := by
        rw [show n - 2 + ((1 : ℕ) : ℤ) - 1 = n - 2 by push_cast; ring]
        exact neg_one_pow_natAbs_sub_two_eq n
      rw [hidx] at hneg
      exact binetW_one_two_lt_sub_of_one_div_fib_lt_one (by omega) (hdom hneg))).1
  have hidx : (-1 : ℤ) ^ (n - 2 + ((1 : ℕ) : ℤ) - 1).natAbs = (-1 : ℤ) ^ n.natAbs := by
    rw [show n - 2 + ((1 : ℕ) : ℤ) - 1 = n - 2 by push_cast; ring]
    exact neg_one_pow_natAbs_sub_two_eq n
  rw [hidx, binetW_one_one_two, binetW_one_two_two] at h
  simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add,
    binetW_one_one_param] at h
  have h1 : √5 / (√5 * (Int.fib (n - 2) : ℝ)) = 1 / (Int.fib (n - 2) : ℝ) :=
    sqrt_five_div_mul _
  have h2 : √5 / (√5 * (Int.fib (n + 2) : ℝ)) = 1 / (Int.fib (n + 2) : ℝ) :=
    sqrt_five_div_mul _
  have h3 : √5 * 3 / (√5 * (Int.fib n : ℝ)) = 3 / (Int.fib n : ℝ) :=
    mul_div_mul_left 3 _ sqrt_five_ne_zero
  rwa [h1, h2, h3] at h

/-- **Unified Lucas step-1 subtraction identity.** For $n \ge 2$ and $\theta = (-1)^n$,
under the hyperbolic domain condition $\sqrt{5} / L_{n-1} < 1$ when $\theta = -1$,
$T_\theta(\sqrt{5} / L_{n-1}) - T_\theta(\sqrt{5} / L_{n+1}) = T_\theta(\sqrt{5} / L_n)$. -/
theorem invTrig_lucas_sub_one_add {n : ℤ} (hn : 2 ≤ n)
    (hdom : (-1 : ℤ) ^ n.natAbs = -1 → √5 / (Int.lucas (n - 1) : ℝ) < 1) :
    let θ : ℤ := (-1 : ℤ) ^ n.natAbs
    invTrig θ (√5 / (Int.lucas (n - 1) : ℝ)) - invTrig θ (√5 / (Int.lucas (n + 1) : ℝ)) =
      invTrig θ (√5 / (Int.lucas n : ℝ)) := by
  have h := (invTrig_binetW_sub_add_of_eq_neg_neg_one_pow (x := 1) zero_lt_one
    (i := 2) (Or.inr rfl) (η := 1) (Or.inl rfl) (n := n) (k := 1) le_rfl (by omega)
    (by norm_num) (fun hneg ↦ by
      have hidx : (n - 1 + ((2 : ℕ) : ℤ) - 1).natAbs = n.natAbs := by
        congr 1; push_cast; ring
      rw [hidx, mul_one] at hneg
      exact binetW_one_one_lt_lucas_of_sqrt_five_div_lt_one (by omega) (hdom hneg))).1
  have hidx : (n - 1 + ((2 : ℕ) : ℤ) - 1).natAbs = n.natAbs := by
    congr 1; push_cast; ring
  rw [hidx, mul_one, binetW_one_one_one, binetW_one_two_one] at h
  simpa only [Int.cast_one, one_mul, mul_one, binetW_one_two_param] using h

/-- **Unified Lucas step-1 addition identity.** For $n \ge 2$ and $\theta = -(-1)^n$,
under the hyperbolic domain condition $\sqrt{5} / L_{n-1} < 1$ when $\theta = -1$,
$T_\theta(\sqrt{5} / L_{n-1}) + T_\theta(\sqrt{5} / L_{n+1}) = T_\theta(5\sqrt{5} F_n / L_n^2)$. -/
theorem invTrig_lucas_sub_one_sub {n : ℤ} (hn : 2 ≤ n)
    (hdom : (-1 : ℤ) ^ n.natAbs * (-1) = -1 → √5 / (Int.lucas (n - 1) : ℝ) < 1) :
    let θ : ℤ := (-1 : ℤ) ^ n.natAbs * (-1)
    invTrig θ (√5 / (Int.lucas (n - 1) : ℝ)) + invTrig θ (√5 / (Int.lucas (n + 1) : ℝ)) =
      invTrig θ (5 * √5 * (Int.fib n : ℝ) / (Int.lucas n : ℝ) ^ 2) := by
  have h := invTrig_binetW_sub_add_of_eq_neg_one_pow (x := 1) zero_lt_one
    (i := 2) (Or.inr rfl) (η := -1) (Or.inr rfl) (n := n) (k := 1) le_rfl (by omega)
    (by norm_num) (fun hneg ↦ by
      have hidx : (n - 1 + ((2 : ℕ) : ℤ) - 1).natAbs = n.natAbs := by
        congr 1; push_cast; ring
      rw [hidx] at hneg
      exact binetW_one_one_lt_lucas_of_sqrt_five_div_lt_one (by omega) (hdom hneg))
  have hidx : (n - 1 + ((2 : ℕ) : ℤ) - 1).natAbs = n.natAbs := by
    congr 1; push_cast; ring
  dsimp only at h
  rw [hidx, binetW_one_one_one, show 3 - 2 = 1 from rfl] at h
  simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add, sq_sqrt_five,
    binetW_one_one_param, binetW_one_two_param] at h
  rwa [show (5 : ℝ) * (√5 * (Int.fib n : ℝ)) = 5 * √5 * (Int.fib n : ℝ) by ring] at h

/-- **Unified Lucas step-2 subtraction identity.** For $n \ge 3$ and $\theta = (-1)^{n+1}$,
under the hyperbolic domain condition $\sqrt{5} / L_{n-2} < 1$ when $\theta = -1$,
$T_\theta(\sqrt{5} / L_{n-2}) - T_\theta(\sqrt{5} / L_{n+2}) = T_\theta(5\sqrt{5} F_n / L_n^2)$. -/
theorem invTrig_lucas_sub_two_add {n : ℤ} (hn : 3 ≤ n)
    (hdom : (-1 : ℤ) ^ (n + 1).natAbs = -1 → √5 / (Int.lucas (n - 2) : ℝ) < 1) :
    let θ : ℤ := (-1 : ℤ) ^ (n + 1).natAbs
    invTrig θ (√5 / (Int.lucas (n - 2) : ℝ)) - invTrig θ (√5 / (Int.lucas (n + 2) : ℝ)) =
      invTrig θ (5 * √5 * (Int.fib n : ℝ) / (Int.lucas n : ℝ) ^ 2) := by
  have h := invTrig_binetW_sub_add_of_eq_neg_one_pow (x := 1) zero_lt_one
    (i := 2) (Or.inr rfl) (η := 1) (Or.inl rfl) (n := n) (k := 2) (by norm_num) (by omega)
    (by norm_num) (fun hneg ↦ by
      have hidx : (-1 : ℤ) ^ (n - 2 + ((2 : ℕ) : ℤ) - 1).natAbs = (-1 : ℤ) ^ (n + 1).natAbs := by
        rw [show n - 2 + ((2 : ℕ) : ℤ) - 1 = n - 1 by push_cast; ring]
        exact neg_one_pow_natAbs_sub_one_eq_add_one n
      rw [hidx, mul_one] at hneg
      exact binetW_one_two_lt_lucas_of_sqrt_five_div_lt_one (by omega) (hdom hneg))
  have hidx : (-1 : ℤ) ^ (n - 2 + ((2 : ℕ) : ℤ) - 1).natAbs = (-1 : ℤ) ^ (n + 1).natAbs := by
    rw [show n - 2 + ((2 : ℕ) : ℤ) - 1 = n - 1 by push_cast; ring]
    exact neg_one_pow_natAbs_sub_one_eq_add_one n
  dsimp only at h
  rw [hidx, mul_one, binetW_one_one_two, show 3 - 2 = 1 from rfl] at h
  simp only [Int.cast_one, one_mul, sq_sqrt_five, binetW_one_one_param,
    binetW_one_two_param] at h
  rwa [show (5 : ℝ) * (√5 * (Int.fib n : ℝ)) = 5 * √5 * (Int.fib n : ℝ) by ring] at h

/-- **Unified Lucas step-2 addition identity.** For $n \ge 3$ and $\theta = -(-1)^{n+1}$,
under the hyperbolic domain condition $\sqrt{5} / L_{n-2} < 1$ when $\theta = -1$,
$T_\theta(\sqrt{5} / L_{n-2}) + T_\theta(\sqrt{5} / L_{n+2}) = T_\theta(3\sqrt{5} / L_n)$. -/
theorem invTrig_lucas_sub_two_sub {n : ℤ} (hn : 3 ≤ n)
    (hdom : (-1 : ℤ) ^ (n + 1).natAbs * (-1) = -1 → √5 / (Int.lucas (n - 2) : ℝ) < 1) :
    let θ : ℤ := (-1 : ℤ) ^ (n + 1).natAbs * (-1)
    invTrig θ (√5 / (Int.lucas (n - 2) : ℝ)) + invTrig θ (√5 / (Int.lucas (n + 2) : ℝ)) =
      invTrig θ (3 * √5 / (Int.lucas n : ℝ)) := by
  have h := (invTrig_binetW_sub_add_of_eq_neg_neg_one_pow (x := 1) zero_lt_one
    (i := 2) (Or.inr rfl) (η := -1) (Or.inr rfl) (n := n) (k := 2) (by norm_num) (by omega)
    (by norm_num) (fun hneg ↦ by
      have hidx : (-1 : ℤ) ^ (n - 2 + ((2 : ℕ) : ℤ) - 1).natAbs = (-1 : ℤ) ^ (n + 1).natAbs := by
        rw [show n - 2 + ((2 : ℕ) : ℤ) - 1 = n - 1 by push_cast; ring]
        exact neg_one_pow_natAbs_sub_one_eq_add_one n
      rw [hidx] at hneg
      exact binetW_one_two_lt_lucas_of_sqrt_five_div_lt_one (by omega) (hdom hneg))).1
  have hidx : (-1 : ℤ) ^ (n - 2 + ((2 : ℕ) : ℤ) - 1).natAbs = (-1 : ℤ) ^ (n + 1).natAbs := by
    rw [show n - 2 + ((2 : ℕ) : ℤ) - 1 = n - 1 by push_cast; ring]
    exact neg_one_pow_natAbs_sub_one_eq_add_one n
  rw [hidx, binetW_one_one_two, binetW_one_two_two] at h
  simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add,
    binetW_one_two_param] at h
  rwa [show √5 * 3 = 3 * √5 by ring] at h

/-! #### Circular ($\arctan$) Readings of Corollary 7.1 -/

/-- For odd $n \ge 2$, $\arctan(1 / F_{n-1}) - \arctan(1 / F_{n+1}) = \arctan(1 / F_n)$. -/
theorem arctan_fib_sub_one_add {n : ℤ} (hn : 2 ≤ n) (hodd : Odd n) :
    Real.arctan (1 / (Int.fib (n - 1) : ℝ)) - Real.arctan (1 / (Int.fib (n + 1) : ℝ)) =
      Real.arctan (1 / (Int.fib n : ℝ)) := by
  have h1 : (-1 : ℤ) ^ (n + 1).natAbs = 1 :=
    neg_one_pow_natAbs_eq_one_of_even (hodd.add_odd odd_one)
  have h := invTrig_fib_sub_one_add hn (fun hneg ↦ by omega)
  dsimp only at h
  rwa [h1, invTrig_one, invTrig_one, invTrig_one] at h

/-- For even $n \ge 2$, $\arctan(1 / F_{n-1}) + \arctan(1 / F_{n+1}) = \arctan(L_n / F_n^2)$. -/
theorem arctan_fib_sub_one_sub {n : ℤ} (hn : 2 ≤ n) (heven : Even n) :
    Real.arctan (1 / (Int.fib (n - 1) : ℝ)) + Real.arctan (1 / (Int.fib (n + 1) : ℝ)) =
      Real.arctan ((Int.lucas n : ℝ) / (Int.fib n : ℝ) ^ 2) := by
  have h1 : (-1 : ℤ) ^ (n + 1).natAbs * (-1) = 1 := by
    rw [neg_one_pow_natAbs_eq_neg_one_of_odd (heven.add_odd odd_one)]; norm_num
  have h := invTrig_fib_sub_one_sub hn (fun hneg ↦ by omega)
  dsimp only at h
  rwa [h1, invTrig_one, invTrig_one, invTrig_one] at h

/-- For even $n \ge 3$, $\arctan(1 / F_{n-2}) - \arctan(1 / F_{n+2}) = \arctan(L_n / F_n^2)$. -/
theorem arctan_fib_sub_two_add {n : ℤ} (hn : 3 ≤ n) (heven : Even n) :
    Real.arctan (1 / (Int.fib (n - 2) : ℝ)) - Real.arctan (1 / (Int.fib (n + 2) : ℝ)) =
      Real.arctan ((Int.lucas n : ℝ) / (Int.fib n : ℝ) ^ 2) := by
  have h1 : (-1 : ℤ) ^ n.natAbs = 1 := neg_one_pow_natAbs_eq_one_of_even heven
  have h := invTrig_fib_sub_two_add hn (fun hneg ↦ by omega)
  dsimp only at h
  rwa [h1, invTrig_one, invTrig_one, invTrig_one] at h

/-- For odd $n \ge 3$, $\arctan(1 / F_{n-2}) + \arctan(1 / F_{n+2}) = \arctan(3 / F_n)$. -/
theorem arctan_fib_sub_two_sub {n : ℤ} (hn : 3 ≤ n) (hodd : Odd n) :
    Real.arctan (1 / (Int.fib (n - 2) : ℝ)) + Real.arctan (1 / (Int.fib (n + 2) : ℝ)) =
      Real.arctan (3 / (Int.fib n : ℝ)) := by
  have h1 : (-1 : ℤ) ^ n.natAbs * (-1) = 1 := by
    rw [neg_one_pow_natAbs_eq_neg_one_of_odd hodd]; norm_num
  have h := invTrig_fib_sub_two_sub hn (fun hneg ↦ by omega)
  dsimp only at h
  rwa [h1, invTrig_one, invTrig_one, invTrig_one] at h

/-- For even $n \ge 2$,
$\arctan(\sqrt{5} / L_{n-1}) - \arctan(\sqrt{5} / L_{n+1}) = \arctan(\sqrt{5} / L_n)$. -/
theorem arctan_lucas_sub_one_add {n : ℤ} (hn : 2 ≤ n) (heven : Even n) :
    Real.arctan (√5 / (Int.lucas (n - 1) : ℝ)) - Real.arctan (√5 / (Int.lucas (n + 1) : ℝ)) =
      Real.arctan (√5 / (Int.lucas n : ℝ)) := by
  have h1 : (-1 : ℤ) ^ n.natAbs = 1 := neg_one_pow_natAbs_eq_one_of_even heven
  have h := invTrig_lucas_sub_one_add hn (fun hneg ↦ by omega)
  dsimp only at h
  rwa [h1, invTrig_one, invTrig_one, invTrig_one] at h

/-- For odd $n \ge 2$,
$\arctan(\sqrt{5} / L_{n-1}) + \arctan(\sqrt{5} / L_{n+1}) = \arctan(5\sqrt{5} F_n / L_n^2)$. -/
theorem arctan_lucas_sub_one_sub {n : ℤ} (hn : 2 ≤ n) (hodd : Odd n) :
    Real.arctan (√5 / (Int.lucas (n - 1) : ℝ)) + Real.arctan (√5 / (Int.lucas (n + 1) : ℝ)) =
      Real.arctan (5 * √5 * (Int.fib n : ℝ) / (Int.lucas n : ℝ) ^ 2) := by
  have h1 : (-1 : ℤ) ^ n.natAbs * (-1) = 1 := by
    rw [neg_one_pow_natAbs_eq_neg_one_of_odd hodd]; norm_num
  have h := invTrig_lucas_sub_one_sub hn (fun hneg ↦ by omega)
  dsimp only at h
  rwa [h1, invTrig_one, invTrig_one, invTrig_one] at h

/-- For odd $n \ge 3$,
$\arctan(\sqrt{5} / L_{n-2}) - \arctan(\sqrt{5} / L_{n+2}) = \arctan(5\sqrt{5} F_n / L_n^2)$. -/
theorem arctan_lucas_sub_two_add {n : ℤ} (hn : 3 ≤ n) (hodd : Odd n) :
    Real.arctan (√5 / (Int.lucas (n - 2) : ℝ)) - Real.arctan (√5 / (Int.lucas (n + 2) : ℝ)) =
      Real.arctan (5 * √5 * (Int.fib n : ℝ) / (Int.lucas n : ℝ) ^ 2) := by
  have h1 : (-1 : ℤ) ^ (n + 1).natAbs = 1 :=
    neg_one_pow_natAbs_eq_one_of_even (hodd.add_odd odd_one)
  have h := invTrig_lucas_sub_two_add hn (fun hneg ↦ by omega)
  dsimp only at h
  rwa [h1, invTrig_one, invTrig_one, invTrig_one] at h

/-- For even $n \ge 3$,
$\arctan(\sqrt{5} / L_{n-2}) + \arctan(\sqrt{5} / L_{n+2}) = \arctan(3\sqrt{5} / L_n)$. -/
theorem arctan_lucas_sub_two_sub {n : ℤ} (hn : 3 ≤ n) (heven : Even n) :
    Real.arctan (√5 / (Int.lucas (n - 2) : ℝ)) + Real.arctan (√5 / (Int.lucas (n + 2) : ℝ)) =
      Real.arctan (3 * √5 / (Int.lucas n : ℝ)) := by
  have h1 : (-1 : ℤ) ^ (n + 1).natAbs * (-1) = 1 := by
    rw [neg_one_pow_natAbs_eq_neg_one_of_odd (heven.add_odd odd_one)]; norm_num
  have h := invTrig_lucas_sub_two_sub hn (fun hneg ↦ by omega)
  dsimp only at h
  rwa [h1, invTrig_one, invTrig_one, invTrig_one] at h

/-! #### Hyperbolic ($\mathrm{artanh}$) Readings of Corollary 7.1 (including $n = 3, 4$) -/

private lemma one_div_fib_sub_one_lt_one {n : ℤ} (hn : 4 ≤ n) :
    (1 : ℝ) / (Int.fib (n - 1) : ℝ) < 1 := by
  have hW := binetW_lt_binetW_of_one_le (x := 1) le_rfl (i := 1) (Or.inl rfl)
    (m := 1) (n := n - 1) le_rfl (by omega) (fun ⟨_, _, _, hn2⟩ ↦ by omega)
  rw [binetW_one_one_one, binetW_one_one_param] at hW
  have hF : (0 : ℝ) < (Int.fib (n - 1) : ℝ) := fib_pos_of_one_le (by omega)
  rw [div_lt_one hF]
  nlinarith [sqrt_five_pos]

private lemma one_div_fib_sub_two_lt_one {n : ℤ} (hn : 5 ≤ n) :
    (1 : ℝ) / (Int.fib (n - 2) : ℝ) < 1 := by
  have hW := binetW_lt_binetW_of_one_le (x := 1) le_rfl (i := 1) (Or.inl rfl)
    (m := 2) (n := n - 2) (by norm_num) (by omega) (fun ⟨_, _, hm1, _⟩ ↦ by omega)
  rw [binetW_one_one_two, binetW_one_one_param] at hW
  have hF : (0 : ℝ) < (Int.fib (n - 2) : ℝ) := fib_pos_of_one_le (by omega)
  rw [div_lt_one hF]
  nlinarith [sqrt_five_pos]

private lemma sqrt_five_div_lucas_sub_one_lt_one {n : ℤ} (hn : 3 ≤ n) :
    √5 / (Int.lucas (n - 1) : ℝ) < 1 := by
  have hlt : binetW 1 1 1 < binetW 1 2 (n - 1) := by
    have h2 : binetW 1 1 1 < binetW 1 2 2 := by
      rw [binetW_one_one_one, binetW_one_two_two]
      nlinarith [sq_sqrt_five, sqrt_five_pos]
    exact lt_of_lt_of_le h2
      (binetW_mono_of_one_le (x := 1) le_rfl (i := 2) (Or.inr rfl) (by norm_num) (by omega))
  rw [binetW_one_one_one, binetW_one_two_param] at hlt
  exact (div_lt_one (lucas_pos_of_one_le (by omega))).mpr hlt

private lemma sqrt_five_div_lucas_sub_two_lt_one {n : ℤ} (hn : 4 ≤ n) :
    √5 / (Int.lucas (n - 2) : ℝ) < 1 := by
  have hlt : binetW 1 1 2 < binetW 1 2 (n - 2) := by
    have h2 : binetW 1 1 2 < binetW 1 2 2 := by
      rw [binetW_one_one_two, binetW_one_two_two]
      nlinarith [sq_sqrt_five, sqrt_five_pos]
    exact lt_of_lt_of_le h2
      (binetW_mono_of_one_le (x := 1) le_rfl (i := 2) (Or.inr rfl) (by norm_num) (by omega))
  rw [binetW_one_one_two, binetW_one_two_param] at hlt
  exact (div_lt_one (lucas_pos_of_one_le (by omega))).mpr hlt

/-- For even $n \ge 4$ (covering $n = 4$ and all even $n \ge 5$),
$\mathrm{artanh}(1 / F_{n-1}) - \mathrm{artanh}(1 / F_{n+1}) = \mathrm{artanh}(1 / F_n)$. -/
theorem artanh_fib_sub_one_add {n : ℤ} (hn : 4 ≤ n) (heven : Even n) :
    Real.artanh (1 / (Int.fib (n - 1) : ℝ)) - Real.artanh (1 / (Int.fib (n + 1) : ℝ)) =
      Real.artanh (1 / (Int.fib n : ℝ)) := by
  have h1 : (-1 : ℤ) ^ (n + 1).natAbs = -1 :=
    neg_one_pow_natAbs_eq_neg_one_of_odd (heven.add_odd odd_one)
  have h := invTrig_fib_sub_one_add (by omega) (fun _ ↦ one_div_fib_sub_one_lt_one hn)
  dsimp only at h
  rwa [h1, invTrig_neg_one, invTrig_neg_one, invTrig_neg_one] at h

/-- For odd $n \ge 5$,
$\mathrm{artanh}(1 / F_{n-1}) + \mathrm{artanh}(1 / F_{n+1}) = \mathrm{artanh}(L_n / F_n^2)$. -/
theorem artanh_fib_sub_one_sub {n : ℤ} (hn : 5 ≤ n) (hodd : Odd n) :
    Real.artanh (1 / (Int.fib (n - 1) : ℝ)) + Real.artanh (1 / (Int.fib (n + 1) : ℝ)) =
      Real.artanh ((Int.lucas n : ℝ) / (Int.fib n : ℝ) ^ 2) := by
  have h1 : (-1 : ℤ) ^ (n + 1).natAbs * (-1) = -1 := by
    rw [neg_one_pow_natAbs_eq_one_of_even (hodd.add_odd odd_one)]; norm_num
  have h := invTrig_fib_sub_one_sub (by omega)
    (fun _ ↦ one_div_fib_sub_one_lt_one (n := n) (by omega))
  dsimp only at h
  rwa [h1, invTrig_neg_one, invTrig_neg_one, invTrig_neg_one] at h

/-- For odd $n \ge 5$,
$\mathrm{artanh}(1 / F_{n-2}) - \mathrm{artanh}(1 / F_{n+2}) = \mathrm{artanh}(L_n / F_n^2)$. -/
theorem artanh_fib_sub_two_add {n : ℤ} (hn : 5 ≤ n) (hodd : Odd n) :
    Real.artanh (1 / (Int.fib (n - 2) : ℝ)) - Real.artanh (1 / (Int.fib (n + 2) : ℝ)) =
      Real.artanh ((Int.lucas n : ℝ) / (Int.fib n : ℝ) ^ 2) := by
  have h1 : (-1 : ℤ) ^ n.natAbs = -1 := neg_one_pow_natAbs_eq_neg_one_of_odd hodd
  have h := invTrig_fib_sub_two_add (by omega) (fun _ ↦ one_div_fib_sub_two_lt_one hn)
  dsimp only at h
  rwa [h1, invTrig_neg_one, invTrig_neg_one, invTrig_neg_one] at h

/-- For even $n \ge 5$,
$\mathrm{artanh}(1 / F_{n-2}) + \mathrm{artanh}(1 / F_{n+2}) = \mathrm{artanh}(3 / F_n)$. -/
theorem artanh_fib_sub_two_sub {n : ℤ} (hn : 5 ≤ n) (heven : Even n) :
    Real.artanh (1 / (Int.fib (n - 2) : ℝ)) + Real.artanh (1 / (Int.fib (n + 2) : ℝ)) =
      Real.artanh (3 / (Int.fib n : ℝ)) := by
  have h1 : (-1 : ℤ) ^ n.natAbs * (-1) = -1 := by
    rw [neg_one_pow_natAbs_eq_one_of_even heven]; norm_num
  have h := invTrig_fib_sub_two_sub (by omega) (fun _ ↦ one_div_fib_sub_two_lt_one hn)
  dsimp only at h
  rwa [h1, invTrig_neg_one, invTrig_neg_one, invTrig_neg_one] at h

/-- For odd $n \ge 3$ (covering $n = 3$ and all odd $n \ge 5$),
$\mathrm{artanh}(\sqrt{5} / L_{n-1}) - \mathrm{artanh}(\sqrt{5} / L_{n+1}) =
\mathrm{artanh}(\sqrt{5} / L_n)$. -/
theorem artanh_lucas_sub_one_add {n : ℤ} (hn : 3 ≤ n) (hodd : Odd n) :
    Real.artanh (√5 / (Int.lucas (n - 1) : ℝ)) - Real.artanh (√5 / (Int.lucas (n + 1) : ℝ)) =
      Real.artanh (√5 / (Int.lucas n : ℝ)) := by
  have h1 : (-1 : ℤ) ^ n.natAbs = -1 := neg_one_pow_natAbs_eq_neg_one_of_odd hodd
  have h := invTrig_lucas_sub_one_add (by omega) (fun _ ↦ sqrt_five_div_lucas_sub_one_lt_one hn)
  dsimp only at h
  rwa [h1, invTrig_neg_one, invTrig_neg_one, invTrig_neg_one] at h

/-- For even $n \ge 4$ (covering $n = 4$ and all even $n \ge 5$),
$\mathrm{artanh}(\sqrt{5} / L_{n-1}) + \mathrm{artanh}(\sqrt{5} / L_{n+1}) =
\mathrm{artanh}(5\sqrt{5} F_n / L_n^2)$. -/
theorem artanh_lucas_sub_one_sub {n : ℤ} (hn : 4 ≤ n) (heven : Even n) :
    Real.artanh (√5 / (Int.lucas (n - 1) : ℝ)) + Real.artanh (√5 / (Int.lucas (n + 1) : ℝ)) =
      Real.artanh (5 * √5 * (Int.fib n : ℝ) / (Int.lucas n : ℝ) ^ 2) := by
  have h1 : (-1 : ℤ) ^ n.natAbs * (-1) = -1 := by
    rw [neg_one_pow_natAbs_eq_one_of_even heven]; norm_num
  have h := invTrig_lucas_sub_one_sub (by omega)
    (fun _ ↦ sqrt_five_div_lucas_sub_one_lt_one (n := n) (by omega))
  dsimp only at h
  rwa [h1, invTrig_neg_one, invTrig_neg_one, invTrig_neg_one] at h

/-- For even $n \ge 4$ (covering $n = 4$ and all even $n \ge 5$),
$\mathrm{artanh}(\sqrt{5} / L_{n-2}) - \mathrm{artanh}(\sqrt{5} / L_{n+2}) =
\mathrm{artanh}(5\sqrt{5} F_n / L_n^2)$. -/
theorem artanh_lucas_sub_two_add {n : ℤ} (hn : 4 ≤ n) (heven : Even n) :
    Real.artanh (√5 / (Int.lucas (n - 2) : ℝ)) - Real.artanh (√5 / (Int.lucas (n + 2) : ℝ)) =
      Real.artanh (5 * √5 * (Int.fib n : ℝ) / (Int.lucas n : ℝ) ^ 2) := by
  have h1 : (-1 : ℤ) ^ (n + 1).natAbs = -1 :=
    neg_one_pow_natAbs_eq_neg_one_of_odd (heven.add_odd odd_one)
  have h := invTrig_lucas_sub_two_add (by omega) (fun _ ↦ sqrt_five_div_lucas_sub_two_lt_one hn)
  dsimp only at h
  rwa [h1, invTrig_neg_one, invTrig_neg_one, invTrig_neg_one] at h

/-- For odd $n \ge 5$,
$\mathrm{artanh}(\sqrt{5} / L_{n-2}) + \mathrm{artanh}(\sqrt{5} / L_{n+2}) =
\mathrm{artanh}(3\sqrt{5} / L_n)$. -/
theorem artanh_lucas_sub_two_sub {n : ℤ} (hn : 5 ≤ n) (hodd : Odd n) :
    Real.artanh (√5 / (Int.lucas (n - 2) : ℝ)) + Real.artanh (√5 / (Int.lucas (n + 2) : ℝ)) =
      Real.artanh (3 * √5 / (Int.lucas n : ℝ)) := by
  have h1 : (-1 : ℤ) ^ (n + 1).natAbs * (-1) = -1 := by
    rw [neg_one_pow_natAbs_eq_one_of_even (hodd.add_odd odd_one)]; norm_num
  have h := invTrig_lucas_sub_two_sub (by omega)
    (fun _ ↦ sqrt_five_div_lucas_sub_two_lt_one (n := n) (by omega))
  dsimp only at h
  rwa [h1, invTrig_neg_one, invTrig_neg_one, invTrig_neg_one] at h

/-! ### Part 3: Consecutive-Quotient Fibonacci and Lucas Two-Term Identities (Corollary 7.2) -/

/-- **Unified Fibonacci step-1 consecutive-quotient identity ($\theta\eta = 1$).** For
$\theta, \eta \in \{1, -1\}$ with $\theta\eta = 1$ and $n \ge 2$ ($n \neq 2$ when $\theta = -1$),
$T_\theta(F_{n-1} / F_n) - \eta\,T_\theta(F_n / F_{n+1}) =
T_\theta(((1 - \eta) F_n^2 + (-1)^n) / (F_n L_n))$. -/
theorem invTrig_fib_quot_sub_of_mul_eq_one {θ η : ℤ} (hθ : θ = 1 ∨ θ = -1)
    (hη : η = 1 ∨ η = -1) (hmul : θ * η = 1) {n : ℤ} (hn : 2 ≤ n)
    (hne : ¬(θ = -1 ∧ n = 2)) :
    invTrig θ ((Int.fib (n - 1) : ℝ) / (Int.fib n : ℝ)) -
        (η : ℝ) * invTrig θ ((Int.fib n : ℝ) / (Int.fib (n + 1) : ℝ)) =
      invTrig θ (((1 - (η : ℝ)) * (Int.fib n : ℝ) ^ 2 + (-1 : ℝ) ^ n) /
        ((Int.fib n : ℝ) * (Int.lucas n : ℝ))) := by
  have h := invTrig_binetW_quot_sub_of_eq_neg_neg_one_pow (x := 1) zero_lt_one
    (i := 1) (Or.inl rfl) hθ hη (n := n) (k := 1) le_rfl (by omega)
    (by exact_mod_cast show θ * η = -((-1 : ℤ) ^ (1 : ℕ)) by omega)
    (fun hθneg ↦ binetW_sub_lt_binetW_lt_add_of_one_le (x := 1) le_rfl (i := 1) (Or.inl rfl)
      (n := n) (k := 1) le_rfl (by omega) (fun ⟨_, _, _, hn2⟩ ↦ hne ⟨hθneg, hn2⟩))
  rw [binetW_one_one_one] at h
  simp only [binetW_one_one_param, binetW_one_two_param, sq_sqrt_five,
    show 3 - 1 = 2 from rfl, Nat.cast_one, sub_add_cancel] at h
  have h1 : √5 * (Int.fib (n - 1) : ℝ) / (√5 * (Int.fib n : ℝ)) =
      (Int.fib (n - 1) : ℝ) / (Int.fib n : ℝ) := mul_div_mul_left _ _ sqrt_five_ne_zero
  have h2 : √5 * (Int.fib n : ℝ) / (√5 * (Int.fib (n + 1) : ℝ)) =
      (Int.fib n : ℝ) / (Int.fib (n + 1) : ℝ) := mul_div_mul_left _ _ sqrt_five_ne_zero
  have h3 : ((1 - (η : ℝ)) * (√5 * (Int.fib n : ℝ)) ^ 2 + (-1 : ℝ) ^ n * 5) /
      (√5 * (Int.fib n : ℝ) * (Int.lucas n : ℝ) * √5) =
      ((1 - (η : ℝ)) * (Int.fib n : ℝ) ^ 2 + (-1 : ℝ) ^ n) /
        ((Int.fib n : ℝ) * (Int.lucas n : ℝ)) := by
    have hnum : (1 - (η : ℝ)) * (√5 * (Int.fib n : ℝ)) ^ 2 + (-1 : ℝ) ^ n * 5 =
        5 * ((1 - (η : ℝ)) * (Int.fib n : ℝ) ^ 2 + (-1 : ℝ) ^ n) := by
      rw [mul_pow, sq_sqrt_five]; ring
    have hden : √5 * (Int.fib n : ℝ) * (Int.lucas n : ℝ) * √5 =
        5 * ((Int.fib n : ℝ) * (Int.lucas n : ℝ)) := by
      calc
        √5 * (Int.fib n : ℝ) * (Int.lucas n : ℝ) * √5 =
            (√5) ^ 2 * ((Int.fib n : ℝ) * (Int.lucas n : ℝ)) := by ring
        _ = 5 * ((Int.fib n : ℝ) * (Int.lucas n : ℝ)) := by rw [sq_sqrt_five]
    rw [hnum, hden]
    exact mul_div_mul_left _ _ (by norm_num)
  rwa [h1, h2, h3] at h

/-- **Unified Fibonacci step-1 consecutive-quotient identity ($\theta\eta = -1$).** For
$\theta, \eta \in \{1, -1\}$ with $\theta\eta = -1$ and $n \ge 2$ ($n \neq 2$ when $\theta = -1$),
$T_\theta(F_{n-1} / F_n) - \eta\,T_\theta(F_n / F_{n+1}) =
T_\theta(((1 - \eta) F_n^2 + (-1)^n) / F_n^2)$. -/
theorem invTrig_fib_quot_sub_of_mul_eq_neg_one {θ η : ℤ} (hθ : θ = 1 ∨ θ = -1)
    (hη : η = 1 ∨ η = -1) (hmul : θ * η = -1) {n : ℤ} (hn : 2 ≤ n)
    (hne : ¬(θ = -1 ∧ n = 2)) :
    invTrig θ ((Int.fib (n - 1) : ℝ) / (Int.fib n : ℝ)) -
        (η : ℝ) * invTrig θ ((Int.fib n : ℝ) / (Int.fib (n + 1) : ℝ)) =
      invTrig θ (((1 - (η : ℝ)) * (Int.fib n : ℝ) ^ 2 + (-1 : ℝ) ^ n) /
        (Int.fib n : ℝ) ^ 2) := by
  have h := invTrig_binetW_quot_sub_of_eq_neg_one_pow (x := 1) zero_lt_one
    (i := 1) (Or.inl rfl) hθ hη (n := n) (k := 1) le_rfl (by omega)
    (by exact_mod_cast show θ * η = (-1 : ℤ) ^ (1 : ℕ) by omega)
    (fun hθneg ↦ binetW_sub_lt_binetW_lt_add_of_one_le (x := 1) le_rfl (i := 1) (Or.inl rfl)
      (n := n) (k := 1) le_rfl (by omega) (fun ⟨_, _, _, hn2⟩ ↦ hne ⟨hθneg, hn2⟩))
  rw [binetW_one_one_one, binetW_one_two_one] at h
  simp only [binetW_one_one_param, sq_sqrt_five, mul_one, Nat.cast_one, sub_add_cancel] at h
  have h1 : √5 * (Int.fib (n - 1) : ℝ) / (√5 * (Int.fib n : ℝ)) =
      (Int.fib (n - 1) : ℝ) / (Int.fib n : ℝ) := mul_div_mul_left _ _ sqrt_five_ne_zero
  have h2 : √5 * (Int.fib n : ℝ) / (√5 * (Int.fib (n + 1) : ℝ)) =
      (Int.fib n : ℝ) / (Int.fib (n + 1) : ℝ) := mul_div_mul_left _ _ sqrt_five_ne_zero
  have h3 : ((1 - (η : ℝ)) * (√5 * (Int.fib n : ℝ)) ^ 2 + (-1 : ℝ) ^ n * 5) /
      (√5 * (Int.fib n : ℝ)) ^ 2 =
      ((1 - (η : ℝ)) * (Int.fib n : ℝ) ^ 2 + (-1 : ℝ) ^ n) / (Int.fib n : ℝ) ^ 2 := by
    have hnum : (1 - (η : ℝ)) * (√5 * (Int.fib n : ℝ)) ^ 2 + (-1 : ℝ) ^ n * 5 =
        5 * ((1 - (η : ℝ)) * (Int.fib n : ℝ) ^ 2 + (-1 : ℝ) ^ n) := by
      rw [mul_pow, sq_sqrt_five]; ring
    rw [hnum, mul_pow, sq_sqrt_five]
    exact mul_div_mul_left _ _ (by norm_num)
  rwa [h1, h2, h3] at h

/-- **Unified Lucas step-1 consecutive-quotient identity ($\theta\eta = 1$).** For
$\theta, \eta \in \{1, -1\}$ with $\theta\eta = 1$ and all $n \ge 2$,
$T_\theta(L_{n-1} / L_n) - \eta\,T_\theta(L_n / L_{n+1}) =
T_\theta(((1 - \eta) L_n^2 - 5(-1)^n) / (5 F_n L_n))$. -/
theorem invTrig_lucas_quot_sub_of_mul_eq_one {θ η : ℤ} (hθ : θ = 1 ∨ θ = -1)
    (hη : η = 1 ∨ η = -1) (hmul : θ * η = 1) {n : ℤ} (hn : 2 ≤ n) :
    invTrig θ ((Int.lucas (n - 1) : ℝ) / (Int.lucas n : ℝ)) -
        (η : ℝ) * invTrig θ ((Int.lucas n : ℝ) / (Int.lucas (n + 1) : ℝ)) =
      invTrig θ (((1 - (η : ℝ)) * (Int.lucas n : ℝ) ^ 2 - 5 * (-1 : ℝ) ^ n) /
        (5 * (Int.fib n : ℝ) * (Int.lucas n : ℝ))) := by
  have h := invTrig_binetW_quot_sub_of_eq_neg_neg_one_pow (x := 1) zero_lt_one
    (i := 2) (Or.inr rfl) hθ hη (n := n) (k := 1) le_rfl (by omega)
    (by exact_mod_cast show θ * η = -((-1 : ℤ) ^ (1 : ℕ)) by omega)
    (fun _ ↦ binetW_sub_lt_binetW_lt_add_of_one_le (x := 1) le_rfl (i := 2) (Or.inr rfl)
      (n := n) (k := 1) le_rfl (by omega) (by omega))
  rw [binetW_one_one_one] at h
  simp only [binetW_one_two_param, binetW_one_one_param, sq_sqrt_five,
    show 3 - 2 = 1 from rfl, Nat.cast_ofNat] at h
  rw [show n - 1 + (2 : ℤ) = n + 1 by ring] at h
  have hnum : (1 - (η : ℝ)) * (Int.lucas n : ℝ) ^ 2 + (-1 : ℝ) ^ (n + 1) * 5 =
      (1 - (η : ℝ)) * (Int.lucas n : ℝ) ^ 2 - 5 * (-1 : ℝ) ^ n := by
    rw [zpow_add_one₀ (by norm_num)]; ring
  have hden : (Int.lucas n : ℝ) * (√5 * (Int.fib n : ℝ)) * √5 =
      5 * (Int.fib n : ℝ) * (Int.lucas n : ℝ) := by
    calc
      (Int.lucas n : ℝ) * (√5 * (Int.fib n : ℝ)) * √5 =
          (√5) ^ 2 * ((Int.fib n : ℝ) * (Int.lucas n : ℝ)) := by ring
      _ = 5 * (Int.fib n : ℝ) * (Int.lucas n : ℝ) := by rw [sq_sqrt_five]; ring
  rwa [hnum, hden] at h

/-- **Unified Lucas step-1 consecutive-quotient identity ($\theta\eta = -1$).** For
$\theta, \eta \in \{1, -1\}$ with $\theta\eta = -1$ and all $n \ge 2$,
$T_\theta(L_{n-1} / L_n) - \eta\,T_\theta(L_n / L_{n+1}) =
T_\theta(((1 - \eta) L_n^2 - 5(-1)^n) / L_n^2)$. -/
theorem invTrig_lucas_quot_sub_of_mul_eq_neg_one {θ η : ℤ} (hθ : θ = 1 ∨ θ = -1)
    (hη : η = 1 ∨ η = -1) (hmul : θ * η = -1) {n : ℤ} (hn : 2 ≤ n) :
    invTrig θ ((Int.lucas (n - 1) : ℝ) / (Int.lucas n : ℝ)) -
        (η : ℝ) * invTrig θ ((Int.lucas n : ℝ) / (Int.lucas (n + 1) : ℝ)) =
      invTrig θ (((1 - (η : ℝ)) * (Int.lucas n : ℝ) ^ 2 - 5 * (-1 : ℝ) ^ n) /
        (Int.lucas n : ℝ) ^ 2) := by
  have h := invTrig_binetW_quot_sub_of_eq_neg_one_pow (x := 1) zero_lt_one
    (i := 2) (Or.inr rfl) hθ hη (n := n) (k := 1) le_rfl (by omega)
    (by exact_mod_cast show θ * η = (-1 : ℤ) ^ (1 : ℕ) by omega)
    (fun _ ↦ binetW_sub_lt_binetW_lt_add_of_one_le (x := 1) le_rfl (i := 2) (Or.inr rfl)
      (n := n) (k := 1) le_rfl (by omega) (by omega))
  rw [binetW_one_one_one, binetW_one_two_one] at h
  simp only [binetW_one_two_param, sq_sqrt_five, mul_one, Nat.cast_ofNat] at h
  rw [show n - 1 + (2 : ℤ) = n + 1 by ring] at h
  have hnum : (1 - (η : ℝ)) * (Int.lucas n : ℝ) ^ 2 + (-1 : ℝ) ^ (n + 1) * 5 =
      (1 - (η : ℝ)) * (Int.lucas n : ℝ) ^ 2 - 5 * (-1 : ℝ) ^ n := by
    rw [zpow_add_one₀ (by norm_num)]; ring
  rwa [hnum] at h

/-- **Unified Fibonacci step-2 consecutive-quotient identity ($\theta\eta = 1$).** For
$\theta, \eta \in \{1, -1\}$ with $\theta\eta = 1$ and all $n \ge 3$,
$T_\theta(F_{n-2} / F_n) - \eta\,T_\theta(F_n / F_{n+2}) =
T_\theta(((1 - \eta) F_n^2 - (-1)^n) / (3 F_n^2))$. -/
theorem invTrig_fib_quot_two_sub_of_mul_eq_one {θ η : ℤ} (hθ : θ = 1 ∨ θ = -1)
    (hη : η = 1 ∨ η = -1) (hmul : θ * η = 1) {n : ℤ} (hn : 3 ≤ n) :
    invTrig θ ((Int.fib (n - 2) : ℝ) / (Int.fib n : ℝ)) -
        (η : ℝ) * invTrig θ ((Int.fib n : ℝ) / (Int.fib (n + 2) : ℝ)) =
      invTrig θ (((1 - (η : ℝ)) * (Int.fib n : ℝ) ^ 2 - (-1 : ℝ) ^ n) /
        (3 * (Int.fib n : ℝ) ^ 2)) := by
  have h := invTrig_binetW_quot_sub_of_eq_neg_one_pow (x := 1) zero_lt_one
    (i := 1) (Or.inl rfl) hθ hη (n := n) (k := 2) (by norm_num) (by omega)
    (by exact_mod_cast show θ * η = (-1 : ℤ) ^ (2 : ℕ) by omega)
    (fun _ ↦ binetW_sub_lt_binetW_lt_add_of_one_le (x := 1) le_rfl (i := 1) (Or.inl rfl)
      (n := n) (k := 2) (by norm_num) (by omega) (by omega))
  rw [binetW_one_one_two, binetW_one_two_two] at h
  simp only [binetW_one_one_param, sq_sqrt_five, Nat.cast_one] at h
  rw [show n - 2 + (1 : ℤ) = n - 1 by ring] at h
  have h1 : √5 * (Int.fib (n - 2) : ℝ) / (√5 * (Int.fib n : ℝ)) =
      (Int.fib (n - 2) : ℝ) / (Int.fib n : ℝ) := mul_div_mul_left _ _ sqrt_five_ne_zero
  have h2 : √5 * (Int.fib n : ℝ) / (√5 * (Int.fib (n + 2) : ℝ)) =
      (Int.fib n : ℝ) / (Int.fib (n + 2) : ℝ) := mul_div_mul_left _ _ sqrt_five_ne_zero
  have h3 : ((1 - (η : ℝ)) * (√5 * (Int.fib n : ℝ)) ^ 2 + (-1 : ℝ) ^ (n - 1) * 5) /
      ((√5 * (Int.fib n : ℝ)) ^ 2 * 3) =
      ((1 - (η : ℝ)) * (Int.fib n : ℝ) ^ 2 - (-1 : ℝ) ^ n) / (3 * (Int.fib n : ℝ) ^ 2) := by
    have hpow : (-1 : ℝ) ^ (n - 1) = -((-1 : ℝ) ^ n) := by
      rw [show n - 1 = n + (-1 : ℤ) by ring, zpow_add₀ (by norm_num)]; norm_num
    have hnum : (1 - (η : ℝ)) * (√5 * (Int.fib n : ℝ)) ^ 2 + (-1 : ℝ) ^ (n - 1) * 5 =
        5 * ((1 - (η : ℝ)) * (Int.fib n : ℝ) ^ 2 - (-1 : ℝ) ^ n) := by
      rw [hpow, mul_pow, sq_sqrt_five]; ring
    have hden : (√5 * (Int.fib n : ℝ)) ^ 2 * 3 = 5 * (3 * (Int.fib n : ℝ) ^ 2) := by
      rw [mul_pow, sq_sqrt_five]; ring
    rw [hnum, hden]
    exact mul_div_mul_left _ _ (by norm_num)
  rwa [h1, h2, h3] at h

/-- **Unified Fibonacci step-2 consecutive-quotient identity ($\theta\eta = -1$).** For
$\theta, \eta \in \{1, -1\}$ with $\theta\eta = -1$ and all $n \ge 3$,
$T_\theta(F_{n-2} / F_n) - \eta\,T_\theta(F_n / F_{n+2}) =
T_\theta(((1 - \eta) F_n^2 - (-1)^n) / (F_n L_n))$. -/
theorem invTrig_fib_quot_two_sub_of_mul_eq_neg_one {θ η : ℤ} (hθ : θ = 1 ∨ θ = -1)
    (hη : η = 1 ∨ η = -1) (hmul : θ * η = -1) {n : ℤ} (hn : 3 ≤ n) :
    invTrig θ ((Int.fib (n - 2) : ℝ) / (Int.fib n : ℝ)) -
        (η : ℝ) * invTrig θ ((Int.fib n : ℝ) / (Int.fib (n + 2) : ℝ)) =
      invTrig θ (((1 - (η : ℝ)) * (Int.fib n : ℝ) ^ 2 - (-1 : ℝ) ^ n) /
        ((Int.fib n : ℝ) * (Int.lucas n : ℝ))) := by
  have h := invTrig_binetW_quot_sub_of_eq_neg_neg_one_pow (x := 1) zero_lt_one
    (i := 1) (Or.inl rfl) hθ hη (n := n) (k := 2) (by norm_num) (by omega)
    (by exact_mod_cast show θ * η = -((-1 : ℤ) ^ (2 : ℕ)) by omega)
    (fun _ ↦ binetW_sub_lt_binetW_lt_add_of_one_le (x := 1) le_rfl (i := 1) (Or.inl rfl)
      (n := n) (k := 2) (by norm_num) (by omega) (by omega))
  rw [binetW_one_one_two] at h
  simp only [binetW_one_one_param, binetW_one_two_param, sq_sqrt_five,
    show 3 - 1 = 2 from rfl, Nat.cast_one] at h
  rw [show n - 2 + (1 : ℤ) = n - 1 by ring] at h
  have h1 : √5 * (Int.fib (n - 2) : ℝ) / (√5 * (Int.fib n : ℝ)) =
      (Int.fib (n - 2) : ℝ) / (Int.fib n : ℝ) := mul_div_mul_left _ _ sqrt_five_ne_zero
  have h2 : √5 * (Int.fib n : ℝ) / (√5 * (Int.fib (n + 2) : ℝ)) =
      (Int.fib n : ℝ) / (Int.fib (n + 2) : ℝ) := mul_div_mul_left _ _ sqrt_five_ne_zero
  have h3 : ((1 - (η : ℝ)) * (√5 * (Int.fib n : ℝ)) ^ 2 + (-1 : ℝ) ^ (n - 1) * 5) /
      (√5 * (Int.fib n : ℝ) * (Int.lucas n : ℝ) * √5) =
      ((1 - (η : ℝ)) * (Int.fib n : ℝ) ^ 2 - (-1 : ℝ) ^ n) /
        ((Int.fib n : ℝ) * (Int.lucas n : ℝ)) := by
    have hpow : (-1 : ℝ) ^ (n - 1) = -((-1 : ℝ) ^ n) := by
      rw [show n - 1 = n + (-1 : ℤ) by ring, zpow_add₀ (by norm_num)]; norm_num
    have hnum : (1 - (η : ℝ)) * (√5 * (Int.fib n : ℝ)) ^ 2 + (-1 : ℝ) ^ (n - 1) * 5 =
        5 * ((1 - (η : ℝ)) * (Int.fib n : ℝ) ^ 2 - (-1 : ℝ) ^ n) := by
      rw [hpow, mul_pow, sq_sqrt_five]; ring
    have hden : √5 * (Int.fib n : ℝ) * (Int.lucas n : ℝ) * √5 =
        5 * ((Int.fib n : ℝ) * (Int.lucas n : ℝ)) := by
      calc
        √5 * (Int.fib n : ℝ) * (Int.lucas n : ℝ) * √5 =
            (√5) ^ 2 * ((Int.fib n : ℝ) * (Int.lucas n : ℝ)) := by ring
        _ = 5 * ((Int.fib n : ℝ) * (Int.lucas n : ℝ)) := by rw [sq_sqrt_five]
    rw [hnum, hden]
    exact mul_div_mul_left _ _ (by norm_num)
  rwa [h1, h2, h3] at h

/-- **Unified Lucas step-2 consecutive-quotient identity ($\theta\eta = 1$).** For
$\theta, \eta \in \{1, -1\}$ with $\theta\eta = 1$ and all $n \ge 3$,
$T_\theta(L_{n-2} / L_n) - \eta\,T_\theta(L_n / L_{n+2}) =
T_\theta(((1 - \eta) L_n^2 + 5(-1)^n) / (3 L_n^2))$. -/
theorem invTrig_lucas_quot_two_sub_of_mul_eq_one {θ η : ℤ} (hθ : θ = 1 ∨ θ = -1)
    (hη : η = 1 ∨ η = -1) (hmul : θ * η = 1) {n : ℤ} (hn : 3 ≤ n) :
    invTrig θ ((Int.lucas (n - 2) : ℝ) / (Int.lucas n : ℝ)) -
        (η : ℝ) * invTrig θ ((Int.lucas n : ℝ) / (Int.lucas (n + 2) : ℝ)) =
      invTrig θ (((1 - (η : ℝ)) * (Int.lucas n : ℝ) ^ 2 + 5 * (-1 : ℝ) ^ n) /
        (3 * (Int.lucas n : ℝ) ^ 2)) := by
  have h := invTrig_binetW_quot_sub_of_eq_neg_one_pow (x := 1) zero_lt_one
    (i := 2) (Or.inr rfl) hθ hη (n := n) (k := 2) (by norm_num) (by omega)
    (by exact_mod_cast show θ * η = (-1 : ℤ) ^ (2 : ℕ) by omega)
    (fun _ ↦ binetW_sub_lt_binetW_lt_add_of_one_le (x := 1) le_rfl (i := 2) (Or.inr rfl)
      (n := n) (k := 2) (by norm_num) (by omega) (by omega))
  rw [binetW_one_one_two, binetW_one_two_two] at h
  simp only [binetW_one_two_param, sq_sqrt_five, Nat.cast_ofNat, sub_add_cancel] at h
  rwa [show (-1 : ℝ) ^ n * 5 = 5 * (-1 : ℝ) ^ n by ring,
    show (Int.lucas n : ℝ) ^ 2 * 3 = 3 * (Int.lucas n : ℝ) ^ 2 by ring] at h

/-- **Unified Lucas step-2 consecutive-quotient identity ($\theta\eta = -1$).** For
$\theta, \eta \in \{1, -1\}$ with $\theta\eta = -1$ and all $n \ge 3$,
$T_\theta(L_{n-2} / L_n) - \eta\,T_\theta(L_n / L_{n+2}) =
T_\theta(((1 - \eta) L_n^2 + 5(-1)^n) / (5 F_n L_n))$. -/
theorem invTrig_lucas_quot_two_sub_of_mul_eq_neg_one {θ η : ℤ} (hθ : θ = 1 ∨ θ = -1)
    (hη : η = 1 ∨ η = -1) (hmul : θ * η = -1) {n : ℤ} (hn : 3 ≤ n) :
    invTrig θ ((Int.lucas (n - 2) : ℝ) / (Int.lucas n : ℝ)) -
        (η : ℝ) * invTrig θ ((Int.lucas n : ℝ) / (Int.lucas (n + 2) : ℝ)) =
      invTrig θ (((1 - (η : ℝ)) * (Int.lucas n : ℝ) ^ 2 + 5 * (-1 : ℝ) ^ n) /
        (5 * (Int.fib n : ℝ) * (Int.lucas n : ℝ))) := by
  have h := invTrig_binetW_quot_sub_of_eq_neg_neg_one_pow (x := 1) zero_lt_one
    (i := 2) (Or.inr rfl) hθ hη (n := n) (k := 2) (by norm_num) (by omega)
    (by exact_mod_cast show θ * η = -((-1 : ℤ) ^ (2 : ℕ)) by omega)
    (fun _ ↦ binetW_sub_lt_binetW_lt_add_of_one_le (x := 1) le_rfl (i := 2) (Or.inr rfl)
      (n := n) (k := 2) (by norm_num) (by omega) (by omega))
  rw [binetW_one_one_two] at h
  simp only [binetW_one_two_param, binetW_one_one_param, sq_sqrt_five,
    show 3 - 2 = 1 from rfl, Nat.cast_ofNat, sub_add_cancel] at h
  have hden : (Int.lucas n : ℝ) * (√5 * (Int.fib n : ℝ)) * √5 =
      5 * (Int.fib n : ℝ) * (Int.lucas n : ℝ) := by
    calc
      (Int.lucas n : ℝ) * (√5 * (Int.fib n : ℝ)) * √5 =
          (√5) ^ 2 * ((Int.fib n : ℝ) * (Int.lucas n : ℝ)) := by ring
      _ = 5 * (Int.fib n : ℝ) * (Int.lucas n : ℝ) := by rw [sq_sqrt_five]; ring
  rwa [show (-1 : ℝ) ^ n * 5 = 5 * (-1 : ℝ) ^ n by ring, hden] at h

/-! #### Explicit $\arctan$ and $\mathrm{artanh}$ Specializations of Corollary 7.2 -/

/-- For all $n \ge 2$,
$\arctan(F_{n-1} / F_n) - \arctan(F_n / F_{n+1}) = \arctan((-1)^n / (F_n L_n))$. -/
theorem arctan_fib_quot_sub {n : ℤ} (hn : 2 ≤ n) :
    Real.arctan ((Int.fib (n - 1) : ℝ) / (Int.fib n : ℝ)) -
        Real.arctan ((Int.fib n : ℝ) / (Int.fib (n + 1) : ℝ)) =
      Real.arctan ((-1 : ℝ) ^ n / ((Int.fib n : ℝ) * (Int.lucas n : ℝ))) := by
  have h := invTrig_fib_quot_sub_of_mul_eq_one (Or.inl rfl) (Or.inl rfl) rfl hn (by omega)
  simpa only [invTrig_one, Int.cast_one, one_mul, sub_self, zero_mul, zero_add] using h

/-- For all $n \ge 3$,
$\mathrm{artanh}(F_{n-1} / F_n) - \mathrm{artanh}(F_n / F_{n+1}) =
\mathrm{artanh}((-1)^n / F_n^2)$. -/
theorem artanh_fib_quot_sub {n : ℤ} (hn : 3 ≤ n) :
    Real.artanh ((Int.fib (n - 1) : ℝ) / (Int.fib n : ℝ)) -
        Real.artanh ((Int.fib n : ℝ) / (Int.fib (n + 1) : ℝ)) =
      Real.artanh ((-1 : ℝ) ^ n / (Int.fib n : ℝ) ^ 2) := by
  have h := invTrig_fib_quot_sub_of_mul_eq_neg_one (Or.inr rfl) (Or.inl rfl) rfl (n := n)
    (by omega) (by omega)
  simpa only [invTrig_neg_one, Int.cast_one, one_mul, sub_self, zero_mul, zero_add] using h

/-- For all $n \ge 2$,
$\arctan(F_{n-1} / F_n) + \arctan(F_n / F_{n+1}) = \arctan((2 F_n^2 + (-1)^n) / F_n^2)$. -/
theorem arctan_fib_quot_add {n : ℤ} (hn : 2 ≤ n) :
    Real.arctan ((Int.fib (n - 1) : ℝ) / (Int.fib n : ℝ)) +
        Real.arctan ((Int.fib n : ℝ) / (Int.fib (n + 1) : ℝ)) =
      Real.arctan ((2 * (Int.fib n : ℝ) ^ 2 + (-1 : ℝ) ^ n) / (Int.fib n : ℝ) ^ 2) := by
  have h := invTrig_fib_quot_sub_of_mul_eq_neg_one (Or.inl rfl) (Or.inr rfl) rfl hn (by omega)
  simp only [invTrig_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add] at h
  rwa [show (1 + 1 : ℝ) = 2 by norm_num] at h

/-- For all $n \ge 3$,
$\mathrm{artanh}(F_{n-1} / F_n) + \mathrm{artanh}(F_n / F_{n+1}) =
\mathrm{artanh}((2 F_n^2 + (-1)^n) / (F_n L_n))$. -/
theorem artanh_fib_quot_add {n : ℤ} (hn : 3 ≤ n) :
    Real.artanh ((Int.fib (n - 1) : ℝ) / (Int.fib n : ℝ)) +
        Real.artanh ((Int.fib n : ℝ) / (Int.fib (n + 1) : ℝ)) =
      Real.artanh ((2 * (Int.fib n : ℝ) ^ 2 + (-1 : ℝ) ^ n) /
        ((Int.fib n : ℝ) * (Int.lucas n : ℝ))) := by
  have h := invTrig_fib_quot_sub_of_mul_eq_one (Or.inr rfl) (Or.inr rfl) rfl (n := n)
    (by omega) (by omega)
  simp only [invTrig_neg_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add] at h
  rwa [show (1 + 1 : ℝ) = 2 by norm_num] at h

/-- For all $n \ge 2$,
$\arctan(L_{n-1} / L_n) - \arctan(L_n / L_{n+1}) = \arctan(-5(-1)^n / (5 F_n L_n))$. -/
theorem arctan_lucas_quot_sub {n : ℤ} (hn : 2 ≤ n) :
    Real.arctan ((Int.lucas (n - 1) : ℝ) / (Int.lucas n : ℝ)) -
        Real.arctan ((Int.lucas n : ℝ) / (Int.lucas (n + 1) : ℝ)) =
      Real.arctan (-(5 * (-1 : ℝ) ^ n) / (5 * (Int.fib n : ℝ) * (Int.lucas n : ℝ))) := by
  have h := invTrig_lucas_quot_sub_of_mul_eq_one (Or.inl rfl) (Or.inl rfl) rfl hn
  simpa only [invTrig_one, Int.cast_one, one_mul, sub_self, zero_mul, zero_sub] using h

/-- For all $n \ge 2$,
$\mathrm{artanh}(L_{n-1} / L_n) - \mathrm{artanh}(L_n / L_{n+1}) =
\mathrm{artanh}(-5(-1)^n / L_n^2)$. -/
theorem artanh_lucas_quot_sub {n : ℤ} (hn : 2 ≤ n) :
    Real.artanh ((Int.lucas (n - 1) : ℝ) / (Int.lucas n : ℝ)) -
        Real.artanh ((Int.lucas n : ℝ) / (Int.lucas (n + 1) : ℝ)) =
      Real.artanh (-(5 * (-1 : ℝ) ^ n) / (Int.lucas n : ℝ) ^ 2) := by
  have h := invTrig_lucas_quot_sub_of_mul_eq_neg_one (Or.inr rfl) (Or.inl rfl) rfl hn
  simpa only [invTrig_neg_one, Int.cast_one, one_mul, sub_self, zero_mul, zero_sub] using h

/-- For all $n \ge 2$,
$\arctan(L_{n-1} / L_n) + \arctan(L_n / L_{n+1}) = \arctan((2 L_n^2 - 5(-1)^n) / L_n^2)$. -/
theorem arctan_lucas_quot_add {n : ℤ} (hn : 2 ≤ n) :
    Real.arctan ((Int.lucas (n - 1) : ℝ) / (Int.lucas n : ℝ)) +
        Real.arctan ((Int.lucas n : ℝ) / (Int.lucas (n + 1) : ℝ)) =
      Real.arctan ((2 * (Int.lucas n : ℝ) ^ 2 - 5 * (-1 : ℝ) ^ n) / (Int.lucas n : ℝ) ^ 2) := by
  have h := invTrig_lucas_quot_sub_of_mul_eq_neg_one (Or.inl rfl) (Or.inr rfl) rfl hn
  simp only [invTrig_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add] at h
  rwa [show (1 + 1 : ℝ) = 2 by norm_num] at h

/-- For all $n \ge 2$,
$\mathrm{artanh}(L_{n-1} / L_n) + \mathrm{artanh}(L_n / L_{n+1}) =
\mathrm{artanh}((2 L_n^2 - 5(-1)^n) / (5 F_n L_n))$. -/
theorem artanh_lucas_quot_add {n : ℤ} (hn : 2 ≤ n) :
    Real.artanh ((Int.lucas (n - 1) : ℝ) / (Int.lucas n : ℝ)) +
        Real.artanh ((Int.lucas n : ℝ) / (Int.lucas (n + 1) : ℝ)) =
      Real.artanh ((2 * (Int.lucas n : ℝ) ^ 2 - 5 * (-1 : ℝ) ^ n) /
        (5 * (Int.fib n : ℝ) * (Int.lucas n : ℝ))) := by
  have h := invTrig_lucas_quot_sub_of_mul_eq_one (Or.inr rfl) (Or.inr rfl) rfl hn
  simp only [invTrig_neg_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add] at h
  rwa [show (1 + 1 : ℝ) = 2 by norm_num] at h

/-- For all $n \ge 3$,
$\arctan(F_{n-2} / F_n) - \arctan(F_n / F_{n+2}) = \arctan(-(-1)^n / (3 F_n^2))$. -/
theorem arctan_fib_quot_two_sub {n : ℤ} (hn : 3 ≤ n) :
    Real.arctan ((Int.fib (n - 2) : ℝ) / (Int.fib n : ℝ)) -
        Real.arctan ((Int.fib n : ℝ) / (Int.fib (n + 2) : ℝ)) =
      Real.arctan (-((-1 : ℝ) ^ n) / (3 * (Int.fib n : ℝ) ^ 2)) := by
  have h := invTrig_fib_quot_two_sub_of_mul_eq_one (Or.inl rfl) (Or.inl rfl) rfl hn
  simpa only [invTrig_one, Int.cast_one, one_mul, sub_self, zero_mul, zero_sub] using h

/-- For all $n \ge 3$,
$\mathrm{artanh}(F_{n-2} / F_n) - \mathrm{artanh}(F_n / F_{n+2}) =
\mathrm{artanh}(-(-1)^n / (F_n L_n))$. -/
theorem artanh_fib_quot_two_sub {n : ℤ} (hn : 3 ≤ n) :
    Real.artanh ((Int.fib (n - 2) : ℝ) / (Int.fib n : ℝ)) -
        Real.artanh ((Int.fib n : ℝ) / (Int.fib (n + 2) : ℝ)) =
      Real.artanh (-((-1 : ℝ) ^ n) / ((Int.fib n : ℝ) * (Int.lucas n : ℝ))) := by
  have h := invTrig_fib_quot_two_sub_of_mul_eq_neg_one (Or.inr rfl) (Or.inl rfl) rfl hn
  simpa only [invTrig_neg_one, Int.cast_one, one_mul, sub_self, zero_mul, zero_sub] using h

/-- For all $n \ge 3$,
$\arctan(F_{n-2} / F_n) + \arctan(F_n / F_{n+2}) = \arctan((2 F_n^2 - (-1)^n) / (F_n L_n))$. -/
theorem arctan_fib_quot_two_add {n : ℤ} (hn : 3 ≤ n) :
    Real.arctan ((Int.fib (n - 2) : ℝ) / (Int.fib n : ℝ)) +
        Real.arctan ((Int.fib n : ℝ) / (Int.fib (n + 2) : ℝ)) =
      Real.arctan ((2 * (Int.fib n : ℝ) ^ 2 - (-1 : ℝ) ^ n) /
        ((Int.fib n : ℝ) * (Int.lucas n : ℝ))) := by
  have h := invTrig_fib_quot_two_sub_of_mul_eq_neg_one (Or.inl rfl) (Or.inr rfl) rfl hn
  simp only [invTrig_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add] at h
  rwa [show (1 + 1 : ℝ) = 2 by norm_num] at h

/-- For all $n \ge 3$,
$\mathrm{artanh}(F_{n-2} / F_n) + \mathrm{artanh}(F_n / F_{n+2}) =
\mathrm{artanh}((2 F_n^2 - (-1)^n) / (3 F_n^2))$. -/
theorem artanh_fib_quot_two_add {n : ℤ} (hn : 3 ≤ n) :
    Real.artanh ((Int.fib (n - 2) : ℝ) / (Int.fib n : ℝ)) +
        Real.artanh ((Int.fib n : ℝ) / (Int.fib (n + 2) : ℝ)) =
      Real.artanh ((2 * (Int.fib n : ℝ) ^ 2 - (-1 : ℝ) ^ n) / (3 * (Int.fib n : ℝ) ^ 2)) := by
  have h := invTrig_fib_quot_two_sub_of_mul_eq_one (Or.inr rfl) (Or.inr rfl) rfl hn
  simp only [invTrig_neg_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add] at h
  rwa [show (1 + 1 : ℝ) = 2 by norm_num] at h

/-- For all $n \ge 3$,
$\arctan(L_{n-2} / L_n) - \arctan(L_n / L_{n+2}) = \arctan(5(-1)^n / (3 L_n^2))$. -/
theorem arctan_lucas_quot_two_sub {n : ℤ} (hn : 3 ≤ n) :
    Real.arctan ((Int.lucas (n - 2) : ℝ) / (Int.lucas n : ℝ)) -
        Real.arctan ((Int.lucas n : ℝ) / (Int.lucas (n + 2) : ℝ)) =
      Real.arctan (5 * (-1 : ℝ) ^ n / (3 * (Int.lucas n : ℝ) ^ 2)) := by
  have h := invTrig_lucas_quot_two_sub_of_mul_eq_one (Or.inl rfl) (Or.inl rfl) rfl hn
  simpa only [invTrig_one, Int.cast_one, one_mul, sub_self, zero_mul, zero_add] using h

/-- For all $n \ge 3$,
$\mathrm{artanh}(L_{n-2} / L_n) - \mathrm{artanh}(L_n / L_{n+2}) =
\mathrm{artanh}(5(-1)^n / (5 F_n L_n))$. -/
theorem artanh_lucas_quot_two_sub {n : ℤ} (hn : 3 ≤ n) :
    Real.artanh ((Int.lucas (n - 2) : ℝ) / (Int.lucas n : ℝ)) -
        Real.artanh ((Int.lucas n : ℝ) / (Int.lucas (n + 2) : ℝ)) =
      Real.artanh (5 * (-1 : ℝ) ^ n / (5 * (Int.fib n : ℝ) * (Int.lucas n : ℝ))) := by
  have h := invTrig_lucas_quot_two_sub_of_mul_eq_neg_one (Or.inr rfl) (Or.inl rfl) rfl hn
  simpa only [invTrig_neg_one, Int.cast_one, one_mul, sub_self, zero_mul, zero_add] using h

/-- For all $n \ge 3$,
$\arctan(L_{n-2} / L_n) + \arctan(L_n / L_{n+2}) =
\arctan((2 L_n^2 + 5(-1)^n) / (5 F_n L_n))$. -/
theorem arctan_lucas_quot_two_add {n : ℤ} (hn : 3 ≤ n) :
    Real.arctan ((Int.lucas (n - 2) : ℝ) / (Int.lucas n : ℝ)) +
        Real.arctan ((Int.lucas n : ℝ) / (Int.lucas (n + 2) : ℝ)) =
      Real.arctan ((2 * (Int.lucas n : ℝ) ^ 2 + 5 * (-1 : ℝ) ^ n) /
        (5 * (Int.fib n : ℝ) * (Int.lucas n : ℝ))) := by
  have h := invTrig_lucas_quot_two_sub_of_mul_eq_neg_one (Or.inl rfl) (Or.inr rfl) rfl hn
  simp only [invTrig_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add] at h
  rwa [show (1 + 1 : ℝ) = 2 by norm_num] at h

/-- For all $n \ge 3$,
$\mathrm{artanh}(L_{n-2} / L_n) + \mathrm{artanh}(L_n / L_{n+2}) =
\mathrm{artanh}((2 L_n^2 + 5(-1)^n) / (3 L_n^2))$. -/
theorem artanh_lucas_quot_two_add {n : ℤ} (hn : 3 ≤ n) :
    Real.artanh ((Int.lucas (n - 2) : ℝ) / (Int.lucas n : ℝ)) +
        Real.artanh ((Int.lucas n : ℝ) / (Int.lucas (n + 2) : ℝ)) =
      Real.artanh ((2 * (Int.lucas n : ℝ) ^ 2 + 5 * (-1 : ℝ) ^ n) /
        (3 * (Int.lucas n : ℝ) ^ 2)) := by
  have h := invTrig_lucas_quot_two_sub_of_mul_eq_one (Or.inr rfl) (Or.inr rfl) rfl hn
  simp only [invTrig_neg_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add] at h
  rwa [show (1 + 1 : ℝ) = 2 by norm_num] at h

end Papers.arxiv_2610_24667
