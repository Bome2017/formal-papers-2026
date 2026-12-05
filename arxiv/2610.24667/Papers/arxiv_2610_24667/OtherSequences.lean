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

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.NumberTheory.LucasLehmer
public import Papers.arxiv_2610_24667.Duplication
public import Papers.arxiv_2610_24667.Preliminaries
public import Papers.arxiv_2610_24667.Products
public import Papers.arxiv_2610_24667.TwoTermSeries

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bisections and Other Sequences: Pell, Chebyshev, Jacobsthal, Mersenne, and Balancing

This module formalizes the bisection identities of Section 2 (line 76) and all specializations of
Section 7.3 (`\label{R-other}` and `\label{R-bal}`) of Belbachir (`arXiv:2610.24667`):
bisections for Fibonacci, Lucas, Mersenne, and $2^n + 1$; Pell and Pell--Lucas series, paired
quotients, and infinite products; Chebyshev polynomial series and $\mathrm{arcosh}$ bridges;
Jacobsthal and Jacobsthal--Lucas series; Mersenne circular and alternating hyperbolic series; and
balancing and Lucas-balancing numbers with their series evaluations, all in Lean with standard
axioms.

## Main declarations

* **Section 2 bisections**: `Papers.arxiv_2610_24667.fib_two_mul_eq_lucasU`,
  `lucas_two_mul_eq_lucasV`, `cast_mersenne_eq_lucasU`, `two_pow_add_one_eq_lucasV`.
* **Pell and Pell--Lucas ($x = 2$)**: `hasSum_arctan_two_div_pell_odd`,
  `hasSum_arctan_two_div_pellLucas_even`, `hasSum_alternating_arctan_one_div_pell_even`,
  `arctan_pell_quot_add_arctan_pellLucas_quot`, `hasProd_pell_four_mul_add_two_div_sub`,
  `hasProd_pellLucas_odd_add_two_div_sub`, `hasProd_sqrt_two_pell_even_add_one_div_sub`,
  `hasProd_pellLucas_four_mul_sq_add_64_sqrt_two_pell`, and their `tsum`/`tprod` counterparts.
* **Chebyshev polynomials ($x > 1$)**: `sqrtDisc_sqrt_two_mul_sub_two`,
  `domRoot_sqrt_two_mul_sub_two_sq`, `domRoot_sqrt_two_mul_sub_two_sq_eq_exp_arcosh`,
  `log_domRoot_sqrt_two_mul_sub_two`, `genLucas_sqrt_two_mul_sub_two_two_mul`,
  `genFib_sqrt_two_mul_sub_two_two_mul`, `hasSum_arctan_chebyshev`, `hasSum_artanh_chebyshev`,
  and `tsum` forms.
* **Jacobsthal and Jacobsthal--Lucas**: `sqrtDisc_inv_sqrt_two`, `domRoot_inv_sqrt_two`,
  `genFib_inv_sqrt_two_eq_jacobsthal`, `genLucas_inv_sqrt_two_eq_jacobsthalLucas`,
  `hasSum_arctan_jacobsthal`, `hasSum_artanh_jacobsthal`,
  `hasSum_alternating_arctan_jacobsthal_one`, and `tsum` forms.
* **Mersenne**: `hasSum_arctan_mersenne`, `hasSum_arctan_mersenne_one`,
  `artanh_two_div_five_eq_half_log`, `hasSum_alternating_artanh_mersenne`,
  `hasSum_alternating_artanh_mersenne_eq_half_log`, and `tsum` forms.
* **Balancing and Lucas-balancing**: `balancingB`, `lucasBalancingC`, `balancingB_pos`,
  `lucasBalancingC_pos`, `cast_balancingB_eq_lucasU`, `two_mul_cast_lucasBalancingC_eq_lucasV`,
  `pell_two_mul_eq_two_mul_balancingB`, `two_mul_balancingB_eq_pell`,
  `pellLucas_two_mul_eq_two_mul_lucasBalancingC`, `two_mul_lucasBalancingC_eq_pellLucas`,
  `hasSum_arctan_balancing`, `hasSum_alternating_artanh_balancing`,
  `hasSum_arctan_balancing_one`, `hasSum_alternating_artanh_balancing_one`, and `tsum` forms.

## Source correspondence

* `Trig1_arxiv_final.tex`, Section 2 (line 76):
  `fib_two_mul_eq_lucasU`, `lucas_two_mul_eq_lucasV`, `cast_mersenne_eq_lucasU`,
  `two_pow_add_one_eq_lucasV`.
* `Trig1_arxiv_final.tex`, Section 7.3:
  * Remark `\label{R-other}` (lines 393–407): Pell/Pell--Lucas, Chebyshev, Jacobsthal, and
    Mersenne specializations.
  * Remark `\label{R-bal}` (lines 409–415): Balancing and Lucas-balancing definitions, Pell
    bisection identifications, and four series.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_24667

/-! ### Part 1: Section 2 Bisections for Fibonacci, Lucas, and Mersenne Numbers -/

/-- Bisection identification $F_{2n} = U_n(3, -1)$ (in the convention
`LinearRecurrence.lucasU 3 1 n`). -/
theorem fib_two_mul_eq_lucasU (n : ℕ) :
    (Int.fib (2 * n) : ℝ) = LinearRecurrence.lucasU 3 1 n := by
  have h := sqrt_mul_lucasU_one_eq_genFib_two_mul (x := 3) (by norm_num) n
  norm_num [genFib_one_param] at h
  exact h.symm

/-- Bisection identification $L_{2n} = V_n(3, -1)$ (in the convention
`LinearRecurrence.lucasV 3 1 n`). -/
theorem lucas_two_mul_eq_lucasV (n : ℕ) :
    (Int.lucas (2 * n) : ℝ) = LinearRecurrence.lucasV 3 1 n := by
  have h := lucasV_one_eq_genLucas_two_mul (x := 3) (by norm_num) n
  norm_num [genLucas_one_param] at h
  exact h.symm

/-- Mersenne sequence identification $M_n = 2^n - 1 = U_n(3, -2)$ (in the convention
`LinearRecurrence.lucasU 3 2 n`). -/
theorem cast_mersenne_eq_lucasU (n : ℕ) :
    (mersenne n : ℝ) = LinearRecurrence.lucasU 3 2 n := by
  have h := LinearRecurrence.sub_mul_lucasU_eq_sub_pow (2 : ℝ) 1 n
  norm_num at h
  have hm : (mersenne n : ℝ) + 1 = (2 : ℝ) ^ n := by exact_mod_cast succ_mersenne n
  rw [h]; linarith

/-- Companion Mersenne sequence identification $2^n + 1 = V_n(3, -2)$ (in the convention
`LinearRecurrence.lucasV 3 2 n`). -/
theorem two_pow_add_one_eq_lucasV (n : ℕ) :
    (2 : ℝ) ^ n + 1 = LinearRecurrence.lucasV 3 2 n := by
  have h := LinearRecurrence.lucasV_eq_add_pow (2 : ℝ) 1 n
  norm_num at h
  exact h.symm

/-! ### Part 2: Pell and Pell--Lucas Series, Quotients, and Products -/

private lemma pell_pos_of_one_le {n : ℤ} (hn : 1 ≤ n) : (0 : ℝ) < (Int.pell n : ℝ) := by
  have h := binetW_pos (x := 2) (by norm_num) (i := 1) hn
  rw [binetW_two_one_param] at h
  exact pos_of_mul_pos_right h (by positivity)

private lemma sq_sqrt_two : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma two_mul_sqrt_two_ne_zero : (2 * √2 : ℝ) ≠ 0 := by positivity

private lemma binetW_two_1_1 : binetW 2 1 1 = 2 * √2 := by
  rw [binetW_two_one_param]; norm_num

private lemma binetW_two_1_2 : binetW 2 1 2 = 4 * √2 := by
  rw [binetW_two_one_param, show (2 : ℤ) = (2 : ℕ) from rfl, Int.pell_natCast, Nat.pell_two]
  push_cast; ring

private lemma binetW_two_2_1 : binetW 2 2 1 = 2 := by
  rw [binetW_two_two_param]; norm_num

private lemma binetW_two_2_2 : binetW 2 2 2 = 6 := by
  rw [binetW_two_two_param, show (2 : ℤ) = (2 : ℕ) from rfl, Int.pellLucas_natCast,
    Nat.pellLucas_two]
  norm_num

private lemma hasSum_shift_one {f : ℕ → ℝ} {a b : ℝ}
    (h : HasSum (fun m : ℕ ↦ f (m + 1)) b) (hab : f 0 + b = a) : HasSum f a := by
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
  simpa [show a - f 0 = b by linarith, add_comm] using h

private lemma binetW_two_seriesArgT3_one_1_1_1 (m : ℕ) :
    seriesArgT3 2 1 1 1 1 m = 2 / (Int.pell (2 * (m : ℤ) + 1) : ℝ) := by
  rw [seriesArgT3_def]
  simp only [Nat.cast_one, mul_one, Int.cast_one, one_mul]
  have hadd := binetW_add_sub_of_eq_neg_neg_one_pow 2 1 (η := 1) (2 * (m : ℤ) + 1) 1 (by norm_num)
  rw [show 2 * (m : ℤ) + 1 - 1 = 2 * (m : ℤ) - 1 + 1 by ring, Int.cast_one, one_mul] at hadd
  rw [show 2 * (m : ℤ) + 1 + 1 = 2 * (m : ℤ) + 1 + 1 from rfl, hadd,
    binetW_two_1_1, binetW_two_2_1, binetW_two_one_param]
  have hP := (pell_pos_of_one_le (n := 2 * (m : ℤ) + 1) (by omega)).ne'
  field_simp [two_mul_sqrt_two_ne_zero, hP]

private lemma dup_quot_two_2_1_1 (m : ℤ) :
    binetW 2 (dupJ 1 1) 1 / binetW 2 (dupJPrime 2 1 1) m = 2 / (Int.pellLucas m : ℝ) := by
  rw [dupJPrime_two, dupJ_one_one, binetW_two_2_1, binetW_two_two_param]

private lemma dup_quot_two_2_neg1_1 (m : ℤ) :
    binetW 2 (dupJ (-1) 1) 1 / binetW 2 (dupJPrime 2 (-1) 1) m = 1 / (Int.pell m : ℝ) := by
  rw [dupJPrime_two, dupJ_neg_one_one, binetW_two_1_1, binetW_two_one_param]
  simpa using mul_div_mul_left 1 (Int.pell m : ℝ) two_mul_sqrt_two_ne_zero

/-- Dual of Lehmer's formula for the odd-indexed Pell numbers:
$\sum_{m=0}^\infty \arctan(2 / P_{2m+1}) = \pi / 2$. -/
theorem hasSum_arctan_two_div_pell_odd :
    HasSum (fun m : ℕ ↦ Real.arctan (2 / (Int.pell (2 * m + 1) : ℝ))) (Real.pi / 2) := by
  have hθ : (-1 : ℤ) ^ (((1 : ℕ) : ℤ) + (1 : ℕ) + ((1 : ℕ) : ℤ) - 1).natAbs * (1 : ℤ) =
      1 := by decide
  have h := hasSum_invTrig_seriesArgT3 (x := 2) (by norm_num) (Or.inl rfl) (Or.inl rfl)
    (s := 1) (r := 1) le_rfl (by decide) (fun hneg ↦ by rw [hθ] at hneg; omega)
  dsimp only at h
  rw [hθ] at h
  simp only [invTrig_one, Int.cast_one, one_pow, one_mul, Nat.cast_one] at h
  rw [show ((1 + 1 : ℕ) : ℤ) = 2 from rfl, binetW_two_1_1, binetW_two_1_2] at h
  have h12 : 2 * √2 / (4 * √2) = (1 / 2 : ℝ) := by
    field_simp [two_mul_sqrt_two_ne_zero]; norm_num
  rw [h12] at h
  have hshift : HasSum (fun m : ℕ ↦ Real.arctan (2 / (Int.pell (2 * (m + 1 : ℕ) + 1) : ℝ)))
      (Real.arctan (1 / 2)) := by
    refine h.congr_fun fun m ↦ ?_
    rw [binetW_two_seriesArgT3_one_1_1_1 (m + 1)]
  refine hasSum_shift_one hshift ?_
  have h0 : Real.arctan (2 / (Int.pell (2 * 0 + 1) : ℝ)) = Real.arctan 2 := by norm_num
  have hinv : Real.arctan (1 / 2 : ℝ) = Real.pi / 2 - Real.arctan 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.arctan_inv_of_pos zero_lt_two]
  linarith

/-- `tsum` form of `hasSum_arctan_two_div_pell_odd`. -/
theorem tsum_arctan_two_div_pell_odd :
    (∑' m : ℕ, Real.arctan (2 / (Int.pell (2 * m + 1) : ℝ))) = Real.pi / 2 :=
  hasSum_arctan_two_div_pell_odd.tsum_eq

/-- Even-indexed Pell--Lucas duplication series:
$\sum_{m=0}^\infty \arctan(2 / Q_{2m}) = 3\pi / 8$. -/
theorem hasSum_arctan_two_div_pellLucas_even :
    HasSum (fun m : ℕ ↦ Real.arctan (2 / (Int.pellLucas (2 * m) : ℝ))) (3 * Real.pi / 8) := by
  have h := hasSum_invTrig_dup_binetW (x := 2) (by norm_num) (Or.inr rfl) (Or.inl rfl)
    (s := 1) (r := 0) le_rfl
  simp only [show (-1 : ℤ) ^ (1 + 0 + 2 - 1) = 1 by decide, invTrig_one, Int.cast_one, one_pow,
    one_mul, Nat.add_zero, Nat.cast_one] at h
  rw [binetW_two_2_1, show (2 : ℝ) / 2 = 1 by norm_num, Real.arctan_one] at h
  have hshift : HasSum (fun m : ℕ ↦ Real.arctan (2 / (Int.pellLucas (2 * (m + 1 : ℕ)) : ℝ)))
      (Real.pi / 8) := by
    rw [show (1 / 2 : ℝ) * (Real.pi / 4) = Real.pi / 8 by ring] at h
    refine h.congr_fun fun m ↦ ?_
    rw [dup_quot_two_2_1_1]
    push_cast; ring_nf
  refine hasSum_shift_one hshift ?_
  have h0 : Real.arctan (2 / (Int.pellLucas (2 * 0) : ℝ)) = Real.pi / 4 := by
    norm_num [Real.arctan_one]
  linarith

/-- `tsum` form of `hasSum_arctan_two_div_pellLucas_even`. -/
theorem tsum_arctan_two_div_pellLucas_even :
    (∑' m : ℕ, Real.arctan (2 / (Int.pellLucas (2 * m) : ℝ))) = 3 * Real.pi / 8 :=
  hasSum_arctan_two_div_pellLucas_even.tsum_eq

/-- Alternating even-indexed Pell duplication series:
$\sum_{m=0}^\infty (-1)^m \arctan(1 / P_{2(m+1)}) = \pi / 8$. -/
theorem hasSum_alternating_arctan_one_div_pell_even :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * Real.arctan (1 / (Int.pell (2 * (m + 1)) : ℝ)))
      (Real.pi / 8) := by
  have h := hasSum_invTrig_dup_binetW (x := 2) (by norm_num) (Or.inr rfl) (Or.inr rfl)
    (s := 1) (r := 0) le_rfl
  simp only [show (-1 : ℤ) ^ (1 + 0 + 2 - 1) = 1 by decide, invTrig_one, Int.cast_neg,
    Int.cast_one, Nat.add_zero, Nat.cast_one] at h
  rw [binetW_two_2_1, show (2 : ℝ) / 2 = 1 by norm_num, Real.arctan_one,
    show (1 / 2 : ℝ) * (Real.pi / 4) = Real.pi / 8 by ring] at h
  refine h.congr_fun fun m ↦ ?_
  rw [dup_quot_two_2_neg1_1]
  push_cast; ring_nf

/-- `tsum` form of `hasSum_alternating_arctan_one_div_pell_even`. -/
theorem tsum_alternating_arctan_one_div_pell_even :
    (∑' m : ℕ, (-1 : ℝ) ^ m * Real.arctan (1 / (Int.pell (2 * (m + 1)) : ℝ))) = Real.pi / 8 :=
  hasSum_alternating_arctan_one_div_pell_even.tsum_eq

/-- Paired Pell and Pell--Lucas quotient identity from Theorem `\label{T8}`: for all $n \ge 2$,
$\arctan(P_{n-1} / P_n) + \arctan(Q_{n-1} / Q_n) = \pi / 4$. -/
theorem arctan_pell_quot_add_arctan_pellLucas_quot {n : ℤ} (hn : 2 ≤ n) :
    Real.arctan ((Int.pell (n - 1) : ℝ) / (Int.pell n : ℝ)) +
      Real.arctan ((Int.pellLucas (n - 1) : ℝ) / (Int.pellLucas n : ℝ)) = Real.pi / 4 := by
  have h := invTrig_binetW_sub_div_add_two (x := 2) (by norm_num) (n := n) (k := 1) le_rfl
    (by omega)
  simp only [show (1 + 1 : ℤ).natAbs = 2 by decide, show (-1 : ℤ) ^ 2 = 1 by decide, invTrig_one,
    binetW_two_one_param, binetW_two_two_param] at h
  norm_num [Real.arctan_one] at h
  rwa [mul_div_mul_left _ _ two_mul_sqrt_two_ne_zero] at h

/-- First Pell infinite product from Theorem `\label{T5}` ($\eta = 1$, $i = 2$, $s = 2$, $r = 0$):
$\prod_{m=0}^\infty \frac{P_{4(m+1)} + 2}{P_{4(m+1)} - 2} = \sqrt{2}$. -/
theorem hasProd_pell_four_mul_add_two_div_sub :
    HasProd (fun m : ℕ ↦
      ((Int.pell (4 * (m + 1)) : ℝ) + 2) / ((Int.pell (4 * (m + 1)) : ℝ) - 2)) √2 := by
  have hdom : ∀ l : ℕ,
      binetW 2 2 ((l : ℤ) * 2 + 0) < binetW 2 2 (((l + 1 : ℕ) : ℤ) * 2 + 0) := by
    intro l
    have hall := (forall_binetW_step_lt_iff_of_one_le (x := 2) (by norm_num) (Or.inr rfl)
      (s := 2) (r := 0) (by decide)).mpr (by decide)
    exact hall (l + 1) (by omega) l (by omega)
  have h := hasProd_one_add_prodArgZ_div_one_sub (x := 2) (by norm_num) (Or.inr rfl)
    (s := 2) (r := 0) (by decide) hdom
  simp only [Nat.cast_zero, add_zero, Nat.cast_ofNat, binetW_two_2_2, binetW_two_zero,
    domRoot_two] at h
  have hrhs : (6 + 2) / (6 - 2) * (((1 + √2) ^ 2 - 1) / ((1 + √2) ^ 2 + 1)) = √2 := by
    have hden : (1 + √2) ^ 2 + 1 ≠ 0 := by positivity
    rw [show (6 + 2 : ℝ) / (6 - 2) = 2 by norm_num, mul_div_assoc', div_eq_iff hden]
    linear_combination -√2 * sq_sqrt_two
  rw [hrhs] at h
  refine h.congr_fun fun m ↦ ?_
  have harg := prodArgZ_one_of_even (x := 2) (by norm_num) (Or.inr rfl) (s := 2) (r := 0)
    (m := m + 1) (by decide) ⟨1, rfl⟩ (by omega)
  have hev : Even (((2 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) + ((0 : ℕ) : ℤ) + ((2 : ℕ) : ℤ)) :=
    ⟨(m : ℤ) + 1, by push_cast; ring⟩
  rw [hev.neg_one_zpow, one_mul] at harg
  simp only [Nat.cast_ofNat, Nat.cast_zero] at harg
  rw [binetW_two_1_2, binetW_two_one_param] at harg
  have hidx : 2 * (2 : ℤ) * ((m + 1 : ℕ) : ℤ) + 2 * 0 = 4 * ((m + 1 : ℕ) : ℤ) := by
    push_cast; ring
  rw [hidx] at harg
  have hdiv : 4 * √2 / (2 * √2 * (Int.pell (4 * ((m + 1 : ℕ) : ℤ)) : ℝ)) =
      2 / (Int.pell (4 * ((m + 1 : ℕ) : ℤ)) : ℝ) := by
    have hP := (pell_pos_of_one_le (n := 4 * ((m + 1 : ℕ) : ℤ)) (by omega)).ne'
    field_simp [two_mul_sqrt_two_ne_zero, hP]; norm_num
  rw [harg, hdiv]
  have hP := (pell_pos_of_one_le (n := 4 * ((m + 1 : ℕ) : ℤ)) (by omega)).ne'
  have hPsub : (Int.pell (4 * ((m + 1 : ℕ) : ℤ)) : ℝ) - 2 ≠ 0 := by
    have hlt := binetW_lt_binetW_of_one_le (x := 2) (by norm_num) (Or.inl rfl) (m := 2)
      (n := 4 * ((m + 1 : ℕ) : ℤ)) (by decide) (by omega) (by intro ⟨h, _⟩; norm_num at h)
    rw [binetW_two_1_2, binetW_two_one_param] at hlt
    have hgt2 : (2 : ℝ) < (Int.pell (4 * ((m + 1 : ℕ) : ℤ)) : ℝ) := by
      have : 2 * √2 * 2 < 2 * √2 * (Int.pell (4 * ((m + 1 : ℕ) : ℤ)) : ℝ) := by linarith
      exact lt_of_mul_lt_mul_left this (by positivity)
    linarith
  push_cast at hP hPsub ⊢
  field_simp [hP, hPsub]

/-- `tprod` form of `hasProd_pell_four_mul_add_two_div_sub`. -/
theorem tprod_pell_four_mul_add_two_div_sub :
    (∏' m : ℕ, ((Int.pell (4 * (m + 1)) : ℝ) + 2) / ((Int.pell (4 * (m + 1)) : ℝ) - 2)) = √2 :=
  hasProd_pell_four_mul_add_two_div_sub.tprod_eq

/-- Second Pell infinite product (from Corollary `\label{C-dup}` at $i = 2, s = 1, r = 1$):
$\prod_{m=0}^\infty \frac{Q_{2(m+1)+1} + 2}{Q_{2(m+1)+1} - 2} = \sqrt{2}$. -/
theorem hasProd_pellLucas_odd_add_two_div_sub :
    HasProd (fun m : ℕ ↦
      ((Int.pellLucas (2 * (m + 1) + 1) : ℝ) + 2) /
        ((Int.pellLucas (2 * (m + 1) + 1) : ℝ) - 2)) √2 := by
  have h := hasProd_dup_binetW (x := 2) (by norm_num) (Or.inr rfl) (η := 1) (Or.inl rfl)
    (s := 1) (r := 1) le_rfl (by decide)
  have hrho : rhoW 2 2 ((1 + 1 : ℕ) : ℤ) = √2 := by
    rw [rhoW_def, show ((1 + 1 : ℕ) : ℤ) = 2 from rfl, binetW_two_2_2]; norm_num
  rw [hrho] at h
  refine h.congr_fun fun m ↦ ?_
  simp only [Nat.cast_one, dupJPrime_two, dupJ_one_one, binetW_two_two_param, one_pow, zpow_one,
    Nat.mul_one]
  push_cast; rfl

/-- `tprod` form of `hasProd_pellLucas_odd_add_two_div_sub`. -/
theorem tprod_pellLucas_odd_add_two_div_sub :
    (∏' m : ℕ, ((Int.pellLucas (2 * (m + 1) + 1) : ℝ) + 2) /
      ((Int.pellLucas (2 * (m + 1) + 1) : ℝ) - 2)) = √2 :=
  hasProd_pellLucas_odd_add_two_div_sub.tprod_eq

/-- Third Pell infinite product (from Corollary `\label{C-dup}` at $i = 1, s = 1, r = 0$):
$\prod_{m=0}^\infty \frac{\sqrt{2} P_{2(m+1)} + 1}{\sqrt{2} P_{2(m+1)} - 1} = 1 + \sqrt{2}$. -/
theorem hasProd_sqrt_two_pell_even_add_one_div_sub :
    HasProd (fun m : ℕ ↦
      (√2 * (Int.pell (2 * (m + 1)) : ℝ) + 1) / (√2 * (Int.pell (2 * (m + 1)) : ℝ) - 1))
      (1 + √2) := by
  have h := hasProd_dup_binetW (x := 2) (by norm_num) (Or.inl rfl) (η := 1) (Or.inl rfl)
    (s := 1) (r := 0) le_rfl (by decide)
  have hrho : rhoW 2 1 ((1 + 0 : ℕ) : ℤ) = 1 + √2 := by
    rw [rhoW_def, show ((1 + 0 : ℕ) : ℤ) = 1 from rfl, binetW_two_1_1]
    have hlt : 2 < 2 * √2 := by
      have hsq : (2 : ℝ) ^ 2 < (2 * √2) ^ 2 := by rw [mul_pow, sq_sqrt_two]; norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    have hquot : (2 * √2 + 2) / (2 * √2 - 2) = (1 + √2) ^ 2 := by
      rw [div_eq_iff (by linarith)]
      linear_combination -(2 + 2 * √2) * sq_sqrt_two
    rw [hquot, Real.sqrt_sq (by positivity)]
  rw [hrho] at h
  refine h.congr_fun fun m ↦ ?_
  simp only [Nat.cast_one, dupJPrime_one, dupJ_one_one, Nat.mul_one, Nat.add_zero, one_pow,
    zpow_one]
  rw [show (3 - 2 : ℕ) = 1 from rfl, binetW_two_2_1, binetW_two_one_param]
  have hq : (2 * √2 * (Int.pell (2 * (m + 1 : ℕ)) : ℝ) + 2) /
      (2 * √2 * (Int.pell (2 * (m + 1 : ℕ)) : ℝ) - 2) =
      (√2 * (Int.pell (2 * (m + 1 : ℕ)) : ℝ) + 1) /
        (√2 * (Int.pell (2 * (m + 1 : ℕ)) : ℝ) - 1) := by
    rw [show 2 * √2 * (Int.pell (2 * (m + 1 : ℕ)) : ℝ) + 2 =
        2 * (√2 * (Int.pell (2 * (m + 1 : ℕ)) : ℝ) + 1) by ring,
      show 2 * √2 * (Int.pell (2 * (m + 1 : ℕ)) : ℝ) - 2 =
        2 * (√2 * (Int.pell (2 * (m + 1 : ℕ)) : ℝ) - 1) by ring,
      mul_div_mul_left _ _ two_ne_zero]
  push_cast at hq ⊢; exact hq.symm

/-- `tprod` form of `hasProd_sqrt_two_pell_even_add_one_div_sub`. -/
theorem tprod_sqrt_two_pell_even_add_one_div_sub :
    (∏' m : ℕ, (√2 * (Int.pell (2 * (m + 1)) : ℝ) + 1) /
      (√2 * (Int.pell (2 * (m + 1)) : ℝ) - 1)) = 1 + √2 :=
  hasProd_sqrt_two_pell_even_add_one_div_sub.tprod_eq

/-- Fourth Pell infinite product (from Theorem `\label{T4}` unit evaluation at $s = 2$):
$\prod_{m=0}^\infty \frac{Q_{4(m+1)}^2 + 64\sqrt{2}\,P_{4(m+1)}}
{Q_{4(m+1)}^2 - 64\sqrt{2}\,P_{4(m+1)}} = (1 + \sqrt{2})^4$. -/
theorem hasProd_pellLucas_four_mul_sq_add_64_sqrt_two_pell :
    HasProd (fun m : ℕ ↦
      ((Int.pellLucas (4 * (m + 1)) : ℝ) ^ 2 + 64 * √2 * (Int.pell (4 * (m + 1)) : ℝ)) /
        ((Int.pellLucas (4 * (m + 1)) : ℝ) ^ 2 - 64 * √2 * (Int.pell (4 * (m + 1)) : ℝ)))
      ((1 + √2) ^ 4) := by
  have h := hasProd_quot_binetW_two_r_zero_even (x := 2) (by norm_num) (s := 2) (by decide) ⟨1, rfl⟩
  rw [domRoot_two, show 2 * ((2 : ℕ) : ℤ) = ((4 : ℕ) : ℤ) by decide, zpow_natCast] at h
  simp only [Nat.cast_ofNat] at h
  refine h.congr_fun fun m ↦ ?_
  have hadd := binetW_add_sub_of_eq_neg_one_pow 2 (Or.inr rfl) (η := 1) (4 * ((m + 1 : ℕ) : ℤ)) 2
    (by norm_num)
  rw [Int.cast_one, one_mul, show 3 - 2 = 1 from rfl,
    show 4 * ((m + 1 : ℕ) : ℤ) + 2 = (2 * ((m + 1 : ℕ) : ℤ) + 1) * 2 by ring,
    show 4 * ((m + 1 : ℕ) : ℤ) - 2 = (2 * ((m + 1 : ℕ) : ℤ) - 1) * 2 by ring] at hadd
  have hadd' : binetW 2 2 ((2 * ((m + 1 : ℕ) : ℤ) + 1) * 2) -
      binetW 2 2 ((2 * ((m + 1 : ℕ) : ℤ) - 1) * 2) =
      binetW 2 1 (4 * ((m + 1 : ℕ) : ℤ)) * binetW 2 1 2 := by simpa using hadd
  rw [hadd', binetW_two_1_2, binetW_two_two_param, binetW_two_one_param]
  have h64 : 4 * √2 * (2 * √2 * (Int.pell (4 * ((m + 1 : ℕ) : ℤ)) : ℝ) * (4 * √2)) =
      64 * √2 * (Int.pell (4 * ((m + 1 : ℕ) : ℤ)) : ℝ) := by
    linear_combination 32 * √2 * (Int.pell (4 * ((m + 1 : ℕ) : ℤ)) : ℝ) * sq_sqrt_two
  rw [h64]; push_cast; rfl

/-- `tprod` form of `hasProd_pellLucas_four_mul_sq_add_64_sqrt_two_pell`. -/
theorem tprod_pellLucas_four_mul_sq_add_64_sqrt_two_pell :
    (∏' m : ℕ, ((Int.pellLucas (4 * (m + 1)) : ℝ) ^ 2 +
        64 * √2 * (Int.pell (4 * (m + 1)) : ℝ)) /
      ((Int.pellLucas (4 * (m + 1)) : ℝ) ^ 2 -
        64 * √2 * (Int.pell (4 * (m + 1)) : ℝ))) = (1 + √2) ^ 4 :=
  hasProd_pellLucas_four_mul_sq_add_64_sqrt_two_pell.tprod_eq

/-! ### Part 3: Chebyshev Polynomials and $\mathrm{arcosh}$ Evaluations -/

/-- Discriminant root at the Chebyshev bisection parameter $x' = \sqrt{2x - 2}$ ($x \ge 1$):
$\delta(\sqrt{2x - 2}) = \sqrt{2x + 2}$. -/
theorem sqrtDisc_sqrt_two_mul_sub_two {x : ℝ} (hx : 1 ≤ x) :
    sqrtDisc (√(2 * x - 2)) = √(2 * x + 2) := by
  rw [sqrtDisc_def, disc_def, Real.sq_sqrt (by linarith)]
  congr 1; ring

/-- Dominant-root square at $x' = \sqrt{2x - 2}$ ($x \ge 1$):
$\alpha(\sqrt{2x - 2})^2 = x + \sqrt{x^2 - 1}$. -/
theorem domRoot_sqrt_two_mul_sub_two_sq {x : ℝ} (hx : 1 ≤ x) :
    domRoot (√(2 * x - 2)) ^ 2 = x + √(x ^ 2 - 1) := by
  rw [domRoot_def, sqrtDisc_sqrt_two_mul_sub_two hx]
  have h1 : 0 ≤ 2 * x - 2 := by linarith
  have h2 : 0 ≤ 2 * x + 2 := by linarith
  have hprod : √(2 * x - 2) * √(2 * x + 2) = 2 * √(x ^ 2 - 1) := by
    rw [← Real.sqrt_mul h1,
      show (2 * x - 2) * (2 * x + 2) = 2 ^ 2 * (x ^ 2 - 1) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  calc
    ((√(2 * x - 2) + √(2 * x + 2)) / 2) ^ 2
      = (√(2 * x - 2) ^ 2 + √(2 * x + 2) ^ 2 + 2 * (√(2 * x - 2) * √(2 * x + 2))) / 4 := by ring
    _ = ((2 * x - 2) + (2 * x + 2) + 2 * (2 * √(x ^ 2 - 1))) / 4 := by
        rw [Real.sq_sqrt h1, Real.sq_sqrt h2, hprod]
    _ = x + √(x ^ 2 - 1) := by ring

/-- Exponential $\mathrm{arcosh}$ identity $\alpha(\sqrt{2x - 2})^2 = e^{\mathrm{arcosh}(x)}$
for $x \ge 1$. -/
theorem domRoot_sqrt_two_mul_sub_two_sq_eq_exp_arcosh {x : ℝ} (hx : 1 ≤ x) :
    domRoot (√(2 * x - 2)) ^ 2 = Real.exp (Real.arcosh x) := by
  rw [domRoot_sqrt_two_mul_sub_two_sq hx, Real.exp_arcosh hx]

/-- Logarithmic identity $\log \alpha(\sqrt{2x - 2}) = \frac{1}{2}\,\mathrm{arcosh}(x)$
for $x \ge 1$. -/
theorem log_domRoot_sqrt_two_mul_sub_two {x : ℝ} (hx : 1 ≤ x) :
    Real.log (domRoot (√(2 * x - 2))) = (1 / 2 : ℝ) * Real.arcosh x := by
  have h := congr_arg Real.log (domRoot_sqrt_two_mul_sub_two_sq_eq_exp_arcosh hx)
  rw [Real.log_pow, Real.log_exp] at h
  push_cast at h
  linarith

/-- Even-index Lucas evaluation $V_{2n}(\sqrt{2x - 2}) = 2\,\mathcal{T}_n(x)$ for $x \ge 1$. -/
theorem genLucas_sqrt_two_mul_sub_two_two_mul {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    genLucas (√(2 * x - 2)) (2 * (n : ℤ)) = 2 * (Polynomial.Chebyshev.T ℝ n).eval x := by
  rw [eval_chebyshev_T_eq_lucasV, lucasV_one_eq_genLucas_two_mul (by linarith)]
  ring

/-- Even-index generalized Fibonacci evaluation
$U_{2n}(\sqrt{2x - 2}) = \sqrt{2x - 2}\,\mathcal{U}_{n-1}(x)$ for $x \ge 1$ and $n \ge 1$. -/
theorem genFib_sqrt_two_mul_sub_two_two_mul {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    genFib (√(2 * x - 2)) (2 * (n : ℤ)) =
      √(2 * x - 2) * (Polynomial.Chebyshev.U ℝ (n - 1)).eval x := by
  have h := sqrt_mul_lucasU_one_eq_genFib_two_mul (x := 2 * x) (by linarith) n
  rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, eval_chebyshev_U_eq_lucasU,
    Nat.sub_add_cancel hn]
  exact h.symm

/-- Circular Chebyshev arctangent series (`HasSum`): for $x > 1$ and $s \ge 1$,
$\sum_{m=0}^\infty \arctan\!\left(\frac{2\,\mathcal{U}_{s-1}(x)^2\,\mathcal{T}_{2s(m+1)}(x)}
{\mathcal{U}_{2s(m+1)-1}(x)^2}\right) = \frac{\pi}{4}$. -/
theorem hasSum_arctan_chebyshev {x : ℝ} (hx : 1 < x) {s : ℕ} (hs : 1 ≤ s) :
    HasSum (fun m : ℕ ↦
      Real.arctan (2 * (Polynomial.Chebyshev.U ℝ (s - 1)).eval x ^ 2 *
        (Polynomial.Chebyshev.T ℝ (2 * s * (m + 1))).eval x /
        (Polynomial.Chebyshev.U ℝ (2 * s * (m + 1) - 1)).eval x ^ 2)) (Real.pi / 4) := by
  have hx' : 0 < √(2 * x - 2) := Real.sqrt_pos.mpr (by linarith)
  have h := hasSum_arctan_genFib_even_sq_mul_genLucas hx' hs
  refine h.congr_fun fun m ↦ congrArg Real.arctan ?_
  have h2 : 4 * (s : ℤ) * ((m : ℤ) + 1) = 2 * ((2 * s * (m + 1) : ℕ) : ℤ) := by push_cast; ring
  have hcast : ((2 * s * (m + 1) : ℕ) : ℤ) = 2 * (s : ℤ) * ((m : ℤ) + 1) := by push_cast; ring
  rw [h2, genFib_sqrt_two_mul_sub_two_two_mul hx.le hs,
    genFib_sqrt_two_mul_sub_two_two_mul hx.le (by nlinarith),
    genLucas_sqrt_two_mul_sub_two_two_mul hx.le (2 * s * (m + 1)), hcast]
  symm
  rw [mul_pow, mul_pow,
    show (√(2 * x - 2) ^ 2 * (Polynomial.Chebyshev.U ℝ (s - 1)).eval x ^ 2 *
        (2 * (Polynomial.Chebyshev.T ℝ (2 * (s : ℤ) * ((m : ℤ) + 1))).eval x)) /
      (√(2 * x - 2) ^ 2 *
        (Polynomial.Chebyshev.U ℝ (2 * (s : ℤ) * ((m : ℤ) + 1) - 1)).eval x ^ 2) =
      (√(2 * x - 2) ^ 2 * (2 * (Polynomial.Chebyshev.U ℝ (s - 1)).eval x ^ 2 *
        (Polynomial.Chebyshev.T ℝ (2 * (s : ℤ) * ((m : ℤ) + 1))).eval x)) /
      (√(2 * x - 2) ^ 2 *
        (Polynomial.Chebyshev.U ℝ (2 * (s : ℤ) * ((m : ℤ) + 1) - 1)).eval x ^ 2) by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hx'.ne')

/-- `tsum` form of `hasSum_arctan_chebyshev`. -/
theorem tsum_arctan_chebyshev {x : ℝ} (hx : 1 < x) {s : ℕ} (hs : 1 ≤ s) :
    (∑' m : ℕ, Real.arctan (2 * (Polynomial.Chebyshev.U ℝ (s - 1)).eval x ^ 2 *
      (Polynomial.Chebyshev.T ℝ (2 * s * (m + 1))).eval x /
      (Polynomial.Chebyshev.U ℝ (2 * s * (m + 1) - 1)).eval x ^ 2)) = Real.pi / 4 :=
  (hasSum_arctan_chebyshev hx hs).tsum_eq

/-- Hyperbolic Chebyshev $\mathrm{artanh}$ series (`HasSum`): for $x > 1$ and $s \ge 1$,
$\sum_{m=0}^\infty \mathrm{artanh}\!\left(\frac{2(x^2-1)^{3/2}\,\mathcal{U}_{s-1}(x)^2\,
\mathcal{U}_{2s(m+1)-1}(x)}{\mathcal{T}_{2s(m+1)}(x)^2}\right) = s\,\mathrm{arcosh}(x)$. -/
theorem hasSum_artanh_chebyshev {x : ℝ} (hx : 1 < x) {s : ℕ} (hs : 1 ≤ s) :
    HasSum (fun m : ℕ ↦
      Real.artanh (2 * (x ^ 2 - 1) ^ (3 / 2 : ℝ) *
        (Polynomial.Chebyshev.U ℝ (s - 1)).eval x ^ 2 *
        (Polynomial.Chebyshev.U ℝ (2 * s * (m + 1) - 1)).eval x /
        (Polynomial.Chebyshev.T ℝ (2 * s * (m + 1))).eval x ^ 2)) ((s : ℝ) * Real.arcosh x) := by
  have hx' : 0 < √(2 * x - 2) := Real.sqrt_pos.mpr (by linarith)
  have h := hasSum_artanh_sqrtDisc_cube_mul_genFib hx' hs
  rw [log_domRoot_sqrt_two_mul_sub_two hx.le,
    show 2 * (s : ℝ) * ((1 / 2 : ℝ) * Real.arcosh x) = (s : ℝ) * Real.arcosh x by ring] at h
  refine h.congr_fun fun m ↦ congrArg Real.artanh ?_
  have h2 : 4 * (s : ℤ) * ((m : ℤ) + 1) = 2 * ((2 * s * (m + 1) : ℕ) : ℤ) := by push_cast; ring
  have hcast : ((2 * s * (m + 1) : ℕ) : ℤ) = 2 * (s : ℤ) * ((m : ℤ) + 1) := by push_cast; ring
  rw [h2, sqrtDisc_sqrt_two_mul_sub_two hx.le,
    genFib_sqrt_two_mul_sub_two_two_mul hx.le hs,
    genFib_sqrt_two_mul_sub_two_two_mul hx.le (by nlinarith),
    genLucas_sqrt_two_mul_sub_two_two_mul hx.le (2 * s * (m + 1)), hcast]
  have hx2m1 : 0 < x ^ 2 - 1 := by nlinarith
  have hfac : √(2 * x + 2) ^ 3 * √(2 * x - 2) ^ 2 * √(2 * x - 2) =
      8 * (x ^ 2 - 1) ^ (3 / 2 : ℝ) := by
    have hrpow : (x ^ 2 - 1) ^ (3 / 2 : ℝ) = (x ^ 2 - 1) * √(x ^ 2 - 1) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx2m1, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hmul : √(2 * x + 2) * √(2 * x - 2) = 2 * √(x ^ 2 - 1) := by
      rw [← Real.sqrt_mul (by linarith),
        show (2 * x + 2) * (2 * x - 2) = 2 ^ 2 * (x ^ 2 - 1) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hsq1 : √(2 * x + 2) ^ 2 = 2 * x + 2 := Real.sq_sqrt (by linarith)
    have hsq2 : √(2 * x - 2) ^ 2 = 2 * x - 2 := Real.sq_sqrt (by linarith)
    calc
      √(2 * x + 2) ^ 3 * √(2 * x - 2) ^ 2 * √(2 * x - 2)
        = √(2 * x + 2) ^ 2 * √(2 * x - 2) ^ 2 * (√(2 * x + 2) * √(2 * x - 2)) := by ring
      _ = (2 * x + 2) * (2 * x - 2) * (2 * √(x ^ 2 - 1)) := by rw [hsq1, hsq2, hmul]
      _ = 8 * ((x ^ 2 - 1) * √(x ^ 2 - 1)) := by ring
      _ = 8 * (x ^ 2 - 1) ^ (3 / 2 : ℝ) := by rw [hrpow]
  symm
  calc
    √(2 * x + 2) ^ 3 * (√(2 * x - 2) * (Polynomial.Chebyshev.U ℝ (s - 1)).eval x) ^ 2 *
        (√(2 * x - 2) *
          (Polynomial.Chebyshev.U ℝ (2 * (s : ℤ) * ((m : ℤ) + 1) - 1)).eval x) /
        (2 * (Polynomial.Chebyshev.T ℝ (2 * (s : ℤ) * ((m : ℤ) + 1))).eval x) ^ 2
      = (√(2 * x + 2) ^ 3 * √(2 * x - 2) ^ 2 * √(2 * x - 2)) *
          ((Polynomial.Chebyshev.U ℝ (s - 1)).eval x ^ 2 *
            (Polynomial.Chebyshev.U ℝ (2 * (s : ℤ) * ((m : ℤ) + 1) - 1)).eval x) /
          (4 * (Polynomial.Chebyshev.T ℝ (2 * (s : ℤ) * ((m : ℤ) + 1))).eval x ^ 2) := by ring
    _ = (4 * (2 * (x ^ 2 - 1) ^ (3 / 2 : ℝ) * (Polynomial.Chebyshev.U ℝ (s - 1)).eval x ^ 2 *
          (Polynomial.Chebyshev.U ℝ (2 * (s : ℤ) * ((m : ℤ) + 1) - 1)).eval x)) /
          (4 * (Polynomial.Chebyshev.T ℝ (2 * (s : ℤ) * ((m : ℤ) + 1))).eval x ^ 2) := by
        rw [hfac]; ring
    _ = _ := mul_div_mul_left _ _ (by norm_num)

/-- `tsum` form of `hasSum_artanh_chebyshev`. -/
theorem tsum_artanh_chebyshev {x : ℝ} (hx : 1 < x) {s : ℕ} (hs : 1 ≤ s) :
    (∑' m : ℕ, Real.artanh (2 * (x ^ 2 - 1) ^ (3 / 2 : ℝ) *
      (Polynomial.Chebyshev.U ℝ (s - 1)).eval x ^ 2 *
      (Polynomial.Chebyshev.U ℝ (2 * s * (m + 1) - 1)).eval x /
      (Polynomial.Chebyshev.T ℝ (2 * s * (m + 1))).eval x ^ 2)) = (s : ℝ) * Real.arcosh x :=
  (hasSum_artanh_chebyshev hx hs).tsum_eq

/-! ### Part 4: Jacobsthal and Jacobsthal--Lucas Series -/

private lemma inv_sqrt_two_pos : (0 : ℝ) < 1 / √2 := by positivity

/-- Discriminant root at the Jacobsthal parameter $1/\sqrt{2}$:
$\delta(1/\sqrt{2}) = 3 / \sqrt{2}$. -/
theorem sqrtDisc_inv_sqrt_two : sqrtDisc (1 / √2) = 3 / √2 := by
  rw [sqrtDisc_def, disc_def, div_pow, one_pow, sq_sqrt_two]
  have h : (1 / 2 + 4 : ℝ) = (3 / √2) ^ 2 := by rw [div_pow, sq_sqrt_two]; norm_num
  rw [h, Real.sqrt_sq (by positivity)]

/-- Dominant root at the Jacobsthal parameter $1/\sqrt{2}$: $\alpha(1/\sqrt{2}) = \sqrt{2}$. -/
theorem domRoot_inv_sqrt_two : domRoot (1 / √2) = √2 := by
  rw [domRoot_def, sqrtDisc_inv_sqrt_two]
  field_simp [show (√2 : ℝ) ≠ 0 by positivity]
  rw [sq_sqrt_two]; norm_num

/-- Jacobsthal scaling relation $U_n(1/\sqrt{2}) = 2^{-(n-1)/2} J_n$. -/
theorem genFib_inv_sqrt_two_eq_jacobsthal (n : ℕ) :
    genFib (1 / √2) n = (2 : ℝ) ^ (-(((n : ℝ) - 1) / 2)) * (Nat.jacobsthal n : ℝ) := by
  have h := rpow_mul_lucasU_neg_eq_genFib 1 zero_lt_two n
  rw [← Nat.cast_jacobsthal_eq_lucasU] at h
  exact h.symm

/-- Jacobsthal--Lucas scaling relation $V_n(1/\sqrt{2}) = 2^{-n/2} j_n$. -/
theorem genLucas_inv_sqrt_two_eq_jacobsthalLucas (n : ℕ) :
    genLucas (1 / √2) n = (2 : ℝ) ^ (-((n : ℝ) / 2)) * (Nat.jacobsthalLucas n : ℝ) := by
  have h := rpow_mul_lucasV_neg_eq_genLucas 1 zero_lt_two n
  rw [← Nat.cast_jacobsthalLucas_eq_lucasV] at h
  exact h.symm

private lemma rpow_two_mul_nat (k : ℕ) : (2 : ℝ) ^ (2 * (k : ℝ)) = (4 : ℝ) ^ k := by
  rw [← Real.rpow_natCast 4 k, show (4 : ℝ) = 2 ^ 2 by norm_num,
    ← Real.rpow_natCast 2 2, ← Real.rpow_mul (by norm_num)]
  congr 1

private lemma sq_two_rpow_neg_half (a : ℝ) : ((2 : ℝ) ^ (-(a / 2))) ^ 2 = (2 : ℝ) ^ (-a) := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
  congr 1; ring

private lemma two_rpow_neg_half_sq_div (a b c : ℝ) :
    ((2 : ℝ) ^ (-(a / 2))) ^ 2 * (2 : ℝ) ^ (-(b / 2)) / ((2 : ℝ) ^ (-(c / 2))) ^ 2 =
      (2 : ℝ) ^ (c - a - b / 2) := by
  rw [sq_two_rpow_neg_half, sq_two_rpow_neg_half, ← Real.rpow_add zero_lt_two,
    ← Real.rpow_sub zero_lt_two]
  congr 1; ring

private lemma two_rpow_neg_half_div (a b : ℝ) :
    (2 : ℝ) ^ (-(a / 2)) / (2 : ℝ) ^ (-(b / 2)) = (2 : ℝ) ^ ((b - a) / 2) := by
  rw [← Real.rpow_sub zero_lt_two]
  congr 1; ring

/-- Circular Jacobsthal series (`HasSum`): for every $s \ge 1$,
$\sum_{m=0}^\infty \arctan\!\left(\frac{4^{sm}\,J_{2s}^2\,j_{4s(m+1)}}{J_{4s(m+1)}^2}\right) =
\frac{\pi}{4}$. -/
theorem hasSum_arctan_jacobsthal {s : ℕ} (hs : 1 ≤ s) :
    HasSum (fun m : ℕ ↦
      Real.arctan ((4 : ℝ) ^ (s * m) * (Nat.jacobsthal (2 * s) : ℝ) ^ 2 *
        (Nat.jacobsthalLucas (4 * s * (m + 1)) : ℝ) /
        (Nat.jacobsthal (4 * s * (m + 1)) : ℝ) ^ 2)) (Real.pi / 4) := by
  have h := hasSum_arctan_genFib_even_sq_mul_genLucas inv_sqrt_two_pos hs
  refine h.congr_fun fun m ↦ congrArg Real.arctan ?_
  have hn1 : ((2 * s : ℕ) : ℤ) = 2 * (s : ℤ) := by push_cast; ring
  have hn2 : ((4 * s * (m + 1) : ℕ) : ℤ) = 4 * (s : ℤ) * ((m : ℤ) + 1) := by push_cast; ring
  rw [← hn1, ← hn2, genFib_inv_sqrt_two_eq_jacobsthal,
    genLucas_inv_sqrt_two_eq_jacobsthalLucas, genFib_inv_sqrt_two_eq_jacobsthal]
  symm
  rw [mul_pow, mul_pow]
  calc
    ((2 : ℝ) ^ (-((((2 * s : ℕ) : ℝ) - 1) / 2))) ^ 2 * (Nat.jacobsthal (2 * s) : ℝ) ^ 2 *
        ((2 : ℝ) ^ (-(((4 * s * (m + 1) : ℕ) : ℝ) / 2)) *
          (Nat.jacobsthalLucas (4 * s * (m + 1)) : ℝ)) /
        (((2 : ℝ) ^ (-((((4 * s * (m + 1) : ℕ) : ℝ) - 1) / 2))) ^ 2 *
          (Nat.jacobsthal (4 * s * (m + 1)) : ℝ) ^ 2)
      = (((2 : ℝ) ^ (-((((2 * s : ℕ) : ℝ) - 1) / 2))) ^ 2 *
          (2 : ℝ) ^ (-(((4 * s * (m + 1) : ℕ) : ℝ) / 2)) /
          ((2 : ℝ) ^ (-((((4 * s * (m + 1) : ℕ) : ℝ) - 1) / 2))) ^ 2) *
          (Nat.jacobsthal (2 * s) : ℝ) ^ 2 *
          (Nat.jacobsthalLucas (4 * s * (m + 1)) : ℝ) /
          (Nat.jacobsthal (4 * s * (m + 1)) : ℝ) ^ 2 := by ring
    _ = (2 : ℝ) ^ ((((4 * s * (m + 1) : ℕ) : ℝ) - 1) - (((2 * s : ℕ) : ℝ) - 1) -
          ((4 * s * (m + 1) : ℕ) : ℝ) / 2) * (Nat.jacobsthal (2 * s) : ℝ) ^ 2 *
          (Nat.jacobsthalLucas (4 * s * (m + 1)) : ℝ) /
          (Nat.jacobsthal (4 * s * (m + 1)) : ℝ) ^ 2 := by
        rw [two_rpow_neg_half_sq_div]
    _ = (4 : ℝ) ^ (s * m) * (Nat.jacobsthal (2 * s) : ℝ) ^ 2 *
          (Nat.jacobsthalLucas (4 * s * (m + 1)) : ℝ) /
          (Nat.jacobsthal (4 * s * (m + 1)) : ℝ) ^ 2 := by
        rw [← rpow_two_mul_nat (s * m),
          show (((4 * s * (m + 1) : ℕ) : ℝ) - 1) - (((2 * s : ℕ) : ℝ) - 1) -
            ((4 * s * (m + 1) : ℕ) : ℝ) / 2 = 2 * ((s * m : ℕ) : ℝ) by push_cast; ring]

/-- `tsum` form of `hasSum_arctan_jacobsthal`. -/
theorem tsum_arctan_jacobsthal {s : ℕ} (hs : 1 ≤ s) :
    (∑' m : ℕ, Real.arctan ((4 : ℝ) ^ (s * m) * (Nat.jacobsthal (2 * s) : ℝ) ^ 2 *
      (Nat.jacobsthalLucas (4 * s * (m + 1)) : ℝ) /
      (Nat.jacobsthal (4 * s * (m + 1)) : ℝ) ^ 2)) = Real.pi / 4 :=
  (hasSum_arctan_jacobsthal hs).tsum_eq

/-- Hyperbolic Jacobsthal series (`HasSum`): for every $s \ge 1$,
$\sum_{m=0}^\infty \mathrm{artanh}\!\left(\frac{27 \cdot 4^{sm}\,J_{2s}^2\,J_{4s(m+1)}}
{j_{4s(m+1)}^2}\right) = s \log 2$. -/
theorem hasSum_artanh_jacobsthal {s : ℕ} (hs : 1 ≤ s) :
    HasSum (fun m : ℕ ↦
      Real.artanh (27 * (4 : ℝ) ^ (s * m) * (Nat.jacobsthal (2 * s) : ℝ) ^ 2 *
        (Nat.jacobsthal (4 * s * (m + 1)) : ℝ) /
        (Nat.jacobsthalLucas (4 * s * (m + 1)) : ℝ) ^ 2)) ((s : ℝ) * Real.log 2) := by
  have h := hasSum_artanh_sqrtDisc_cube_mul_genFib inv_sqrt_two_pos hs
  have hlog : Real.log (domRoot (1 / √2)) = (1 / 2 : ℝ) * Real.log 2 := by
    rw [domRoot_inv_sqrt_two, Real.sqrt_eq_rpow 2, Real.log_rpow zero_lt_two]
  rw [hlog, show 2 * (s : ℝ) * ((1 / 2 : ℝ) * Real.log 2) = (s : ℝ) * Real.log 2 by ring] at h
  refine h.congr_fun fun m ↦ congrArg Real.artanh ?_
  have hn1 : ((2 * s : ℕ) : ℤ) = 2 * (s : ℤ) := by push_cast; ring
  have hn2 : ((4 * s * (m + 1) : ℕ) : ℤ) = 4 * (s : ℤ) * ((m : ℤ) + 1) := by push_cast; ring
  rw [← hn1, ← hn2, sqrtDisc_inv_sqrt_two, genFib_inv_sqrt_two_eq_jacobsthal,
    genFib_inv_sqrt_two_eq_jacobsthal, genLucas_inv_sqrt_two_eq_jacobsthalLucas]
  have hdelta : (3 / √2) ^ 3 = 27 * (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [div_pow, show (3 : ℝ) ^ 3 = 27 by norm_num, Real.sqrt_eq_rpow 2,
      ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul (by norm_num),
      div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
    norm_num
  have hpow2 : (2 : ℝ) ^ (-(3 / 2 : ℝ)) *
      (((2 : ℝ) ^ (-((((2 * s : ℕ) : ℝ) - 1) / 2))) ^ 2 *
        (2 : ℝ) ^ (-((((4 * s * (m + 1) : ℕ) : ℝ) - 1) / 2)) /
        ((2 : ℝ) ^ (-(((4 * s * (m + 1) : ℕ) : ℝ) / 2))) ^ 2) = (4 : ℝ) ^ (s * m) := by
    rw [two_rpow_neg_half_sq_div, ← Real.rpow_add zero_lt_two, ← rpow_two_mul_nat (s * m)]
    congr 1; push_cast; ring
  symm
  rw [hdelta, mul_pow, mul_pow]
  calc
    27 * (2 : ℝ) ^ (-(3 / 2 : ℝ)) *
        (((2 : ℝ) ^ (-((((2 * s : ℕ) : ℝ) - 1) / 2))) ^ 2 * (Nat.jacobsthal (2 * s) : ℝ) ^ 2) *
        ((2 : ℝ) ^ (-((((4 * s * (m + 1) : ℕ) : ℝ) - 1) / 2)) *
          (Nat.jacobsthal (4 * s * (m + 1)) : ℝ)) /
        (((2 : ℝ) ^ (-(((4 * s * (m + 1) : ℕ) : ℝ) / 2))) ^ 2 *
          (Nat.jacobsthalLucas (4 * s * (m + 1)) : ℝ) ^ 2)
      = 27 * ((2 : ℝ) ^ (-(3 / 2 : ℝ)) *
          (((2 : ℝ) ^ (-((((2 * s : ℕ) : ℝ) - 1) / 2))) ^ 2 *
            (2 : ℝ) ^ (-((((4 * s * (m + 1) : ℕ) : ℝ) - 1) / 2)) /
            ((2 : ℝ) ^ (-(((4 * s * (m + 1) : ℕ) : ℝ) / 2))) ^ 2)) *
          (Nat.jacobsthal (2 * s) : ℝ) ^ 2 *
          (Nat.jacobsthal (4 * s * (m + 1)) : ℝ) /
          (Nat.jacobsthalLucas (4 * s * (m + 1)) : ℝ) ^ 2 := by ring
    _ = _ := by rw [hpow2]

/-- `tsum` form of `hasSum_artanh_jacobsthal`. -/
theorem tsum_artanh_jacobsthal {s : ℕ} (hs : 1 ≤ s) :
    (∑' m : ℕ, Real.artanh (27 * (4 : ℝ) ^ (s * m) * (Nat.jacobsthal (2 * s) : ℝ) ^ 2 *
      (Nat.jacobsthal (4 * s * (m + 1)) : ℝ) /
      (Nat.jacobsthalLucas (4 * s * (m + 1)) : ℝ) ^ 2)) = (s : ℝ) * Real.log 2 :=
  (hasSum_artanh_jacobsthal hs).tsum_eq

/-- Alternating $s = 1$ Jacobsthal arctangent series (`HasSum`):
$\sum_{m=0}^\infty (-1)^m \arctan(2^m j_{2(m+1)} / J_{2(m+1)}^2) = \pi / 4$. -/
theorem hasSum_alternating_arctan_jacobsthal_one :
    HasSum (fun m : ℕ ↦
      (-1 : ℝ) ^ m * Real.arctan ((2 : ℝ) ^ m * (Nat.jacobsthalLucas (2 * (m + 1)) : ℝ) /
        (Nat.jacobsthal (2 * (m + 1)) : ℝ) ^ 2)) (Real.pi / 4) := by
  have h := hasSum_alternating_arctan_genFib_odd_sq_mul_genLucas inv_sqrt_two_pos (s := 1) le_rfl
  refine h.congr_fun fun m ↦ congrArg ((-1 : ℝ) ^ m * Real.arctan ·) ?_
  have h1 : (2 * ((1 : ℕ) : ℤ) - 1) = (1 : ℤ) := by norm_num
  have h2 : (4 * ((1 : ℕ) : ℤ) - 2) * ((m : ℤ) + 1) = ((2 * (m + 1) : ℕ) : ℤ) := by
    push_cast; ring
  rw [h1, h2, genFib_one, one_pow, one_mul, genLucas_inv_sqrt_two_eq_jacobsthalLucas,
    genFib_inv_sqrt_two_eq_jacobsthal]
  symm
  rw [mul_pow, sq_two_rpow_neg_half]
  have hpow2 : (2 : ℝ) ^ (-(((2 * (m + 1) : ℕ) : ℝ) / 2)) /
      (2 : ℝ) ^ (-(((2 * (m + 1) : ℕ) : ℝ) - 1)) = (2 : ℝ) ^ m := by
    rw [← Real.rpow_sub zero_lt_two, ← Real.rpow_natCast 2 m]
    congr 1; push_cast; ring
  calc
    (2 : ℝ) ^ (-(((2 * (m + 1) : ℕ) : ℝ) / 2)) *
        (Nat.jacobsthalLucas (2 * (m + 1)) : ℝ) /
        ((2 : ℝ) ^ (-(((2 * (m + 1) : ℕ) : ℝ) - 1)) *
          (Nat.jacobsthal (2 * (m + 1)) : ℝ) ^ 2)
      = ((2 : ℝ) ^ (-(((2 * (m + 1) : ℕ) : ℝ) / 2)) /
          (2 : ℝ) ^ (-(((2 * (m + 1) : ℕ) : ℝ) - 1))) *
          (Nat.jacobsthalLucas (2 * (m + 1)) : ℝ) /
          (Nat.jacobsthal (2 * (m + 1)) : ℝ) ^ 2 := by ring
    _ = _ := by rw [hpow2]

/-- `tsum` form of `hasSum_alternating_arctan_jacobsthal_one`. -/
theorem tsum_alternating_arctan_jacobsthal_one :
    (∑' m : ℕ, (-1 : ℝ) ^ m * Real.arctan ((2 : ℝ) ^ m *
      (Nat.jacobsthalLucas (2 * (m + 1)) : ℝ) /
      (Nat.jacobsthal (2 * (m + 1)) : ℝ) ^ 2)) = Real.pi / 4 :=
  hasSum_alternating_arctan_jacobsthal_one.tsum_eq

/-! ### Part 5: Mersenne Series -/

private noncomputable def mersenneParam : ℝ := √(3 / √2 - 2)

private lemma two_lt_three_div_sqrt_two : (2 : ℝ) < 3 / √2 := by
  rw [lt_div_iff₀ (by positivity)]
  have hsq : (2 * √2 : ℝ) ^ 2 < 3 ^ 2 := by rw [mul_pow, sq_sqrt_two]; norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq

private lemma mersenneParam_pos : 0 < mersenneParam :=
  Real.sqrt_pos.mpr (sub_pos.mpr two_lt_three_div_sqrt_two)

private lemma sqrt_two_pow_eq_rpow (n : ℕ) : (√2 : ℝ) ^ n = (2 : ℝ) ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow 2, ← Real.rpow_natCast _ n, ← Real.rpow_mul (by norm_num)]
  congr 1; ring

private lemma inv_sqrt_two_pow_eq_rpow (n : ℕ) :
    ((√2 : ℝ) ^ n)⁻¹ = (2 : ℝ) ^ (-((n : ℝ) / 2)) := by
  rw [sqrt_two_pow_eq_rpow, ← Real.rpow_neg (by norm_num)]

private lemma sqrt_two_pow_mul_self (n : ℕ) : (√2 : ℝ) ^ n * (√2 : ℝ) ^ n = (2 : ℝ) ^ n := by
  rw [← mul_pow, ← sq, sq_sqrt_two]

private lemma sqrt_two_pow_mul_inv (n : ℕ) : (√2 : ℝ) ^ n * ((√2 : ℝ)⁻¹) ^ n = 1 := by
  rw [← mul_pow, mul_inv_cancel₀ (by positivity), one_pow]

private lemma lucasU_three_div_sqrt_two_one (n : ℕ) :
    LinearRecurrence.lucasU (3 / √2) 1 n =
      (2 : ℝ) ^ (-(((n : ℝ) - 1) / 2)) * (mersenne n : ℝ) := by
  have h := LinearRecurrence.sub_mul_lucasU_eq_sub_pow (√2) (√2)⁻¹ n
  have hs : (√2 : ℝ) ≠ 0 := by positivity
  have hsum : √2 + (√2 : ℝ)⁻¹ = 3 / √2 := by
    field_simp [hs]; rw [sq_sqrt_two]; norm_num
  have hprod : √2 * (√2 : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hs
  have hdiff : √2 - (√2 : ℝ)⁻¹ = 1 / √2 := by
    field_simp [hs]; rw [sq_sqrt_two]; norm_num
  rw [hsum, hprod, hdiff] at h
  have hmul : LinearRecurrence.lucasU (3 / √2) 1 n = √2 * ((√2 : ℝ) ^ n - ((√2 : ℝ)⁻¹) ^ n) := by
    rw [← h, ← mul_assoc, show √2 * (1 / √2) = 1 by field_simp [hs], one_mul]
  have hp : (√2 : ℝ) ^ n ≠ 0 := by positivity
  have hpow : √2 * (2 : ℝ) ^ (-((n : ℝ) / 2)) = (2 : ℝ) ^ (-(((n : ℝ) - 1) / 2)) := by
    rw [Real.sqrt_eq_rpow 2, ← Real.rpow_add zero_lt_two]
    congr 1; ring
  have hsub : (2 : ℝ) ^ n - 1 = (mersenne n : ℝ) := by
    have hm : (mersenne n : ℝ) + 1 = (2 : ℝ) ^ n := by exact_mod_cast succ_mersenne n
    linarith
  calc
    LinearRecurrence.lucasU (3 / √2) 1 n
      = √2 * (((√2 : ℝ) ^ n)⁻¹ * (√2 : ℝ) ^ n * ((√2 : ℝ) ^ n - ((√2 : ℝ)⁻¹) ^ n)) := by
        rw [hmul, inv_mul_cancel₀ hp, one_mul]
    _ = √2 * (((√2 : ℝ) ^ n)⁻¹ * ((√2 : ℝ) ^ n * ((√2 : ℝ) ^ n - ((√2 : ℝ)⁻¹) ^ n))) := by
        ring
    _ = (2 : ℝ) ^ (-(((n : ℝ) - 1) / 2)) * (mersenne n : ℝ) := by
        rw [mul_sub, sqrt_two_pow_mul_self, sqrt_two_pow_mul_inv, inv_sqrt_two_pow_eq_rpow,
          ← mul_assoc, hpow, hsub]

private lemma lucasV_three_div_sqrt_two_one (n : ℕ) :
    LinearRecurrence.lucasV (3 / √2) 1 n =
      (2 : ℝ) ^ (-((n : ℝ) / 2)) * ((2 : ℝ) ^ n + 1) := by
  have h := LinearRecurrence.lucasV_eq_add_pow (√2) (√2)⁻¹ n
  have hs : (√2 : ℝ) ≠ 0 := by positivity
  have hsum : √2 + (√2 : ℝ)⁻¹ = 3 / √2 := by
    field_simp [hs]; rw [sq_sqrt_two]; norm_num
  have hprod : √2 * (√2 : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hs
  rw [hsum, hprod] at h
  have hp : (√2 : ℝ) ^ n ≠ 0 := by positivity
  calc
    LinearRecurrence.lucasV (3 / √2) 1 n
      = ((√2 : ℝ) ^ n)⁻¹ * ((√2 : ℝ) ^ n * ((√2 : ℝ) ^ n + ((√2 : ℝ)⁻¹) ^ n)) := by
        rw [h, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]
    _ = (2 : ℝ) ^ (-((n : ℝ) / 2)) * ((2 : ℝ) ^ n + 1) := by
        rw [mul_add, sqrt_two_pow_mul_self, sqrt_two_pow_mul_inv, inv_sqrt_two_pow_eq_rpow]

private lemma genFib_mersenneParam_two_mul (n : ℕ) :
    genFib mersenneParam (2 * (n : ℤ)) =
      mersenneParam * (2 : ℝ) ^ (-(((n : ℝ) - 1) / 2)) * (mersenne n : ℝ) := by
  have h := sqrt_mul_lucasU_one_eq_genFib_two_mul (x := 3 / √2) two_lt_three_div_sqrt_two.le n
  dsimp only [mersenneParam]
  rw [← h, lucasU_three_div_sqrt_two_one n]
  change √(3 / √2 - 2) * ((2 : ℝ) ^ (-(((n : ℝ) - 1) / 2)) * (mersenne n : ℝ)) =
    mersenneParam * (2 : ℝ) ^ (-(((n : ℝ) - 1) / 2)) * (mersenne n : ℝ)
  dsimp only [mersenneParam]; ring

private lemma genLucas_mersenneParam_two_mul (n : ℕ) :
    genLucas mersenneParam (2 * (n : ℤ)) =
      (2 : ℝ) ^ (-((n : ℝ) / 2)) * ((2 : ℝ) ^ n + 1) := by
  have h := lucasV_one_eq_genLucas_two_mul (x := 3 / √2) two_lt_three_div_sqrt_two.le n
  dsimp only [mersenneParam]
  rw [← h, lucasV_three_div_sqrt_two_one n]

private lemma seriesArgT3_one_neg_one_of_even {x : ℝ} (hx : 0 < x) {s r : ℕ} (hs : 1 ≤ s)
    (hs_even : Even s) (m : ℕ) :
    seriesArgT3 x 1 (-1) s r (m + 1) =
      binetW x 1 (2 * (s : ℤ)) / binetW x 1 (2 * (s : ℤ) * ((m + 1 : ℕ) : ℤ) + r) := by
  rw [seriesArgT3_def]
  have hev : ((-1 : ℤ) : ℝ) = -((-1 : ℝ) ^ (s : ℤ)) := by
    have hse : Even (s : ℤ) := by
      rcases hs_even with ⟨k, rfl⟩
      exact ⟨(k : ℤ), by push_cast; ring⟩
    rw [hse.neg_one_zpow]
    norm_num
  have hadd := binetW_add_sub_of_eq_neg_neg_one_pow x 1
    (2 * (s : ℤ) * ((m + 1 : ℕ) : ℤ) + r) s hev
  rw [show 2 * (s : ℤ) * ((m + 1 : ℕ) : ℤ) + r + s = (2 * ((m + 1 : ℕ) : ℤ) + 1) * s + r by
      ring,
    show 2 * (s : ℤ) * ((m + 1 : ℕ) : ℤ) + r - s = (2 * ((m + 1 : ℕ) : ℤ) - 1) * s + r by
      ring,
    Int.cast_neg, Int.cast_one] at hadd
  rw [Int.cast_neg, Int.cast_one, hadd]
  have hs' : (1 : ℤ) ≤ s := by exact_mod_cast hs
  have hm' : (1 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := by omega
  have hr' : (0 : ℤ) ≤ r := Int.natCast_nonneg r
  have hne := (binetW_pos hx (i := 1)
    (n := 2 * (s : ℤ) * ((m + 1 : ℕ) : ℤ) + r) (by nlinarith)).ne'
  rw [show binetW x 1 (s : ℤ) * (binetW x 1 (2 * (s : ℤ) * ((m + 1 : ℕ) : ℤ) + r) *
      binetW x 2 s) / binetW x 1 (2 * (s : ℤ) * ((m + 1 : ℕ) : ℤ) + r) ^ 2 =
    (binetW x 1 (s : ℤ) * binetW x 2 s) /
      binetW x 1 (2 * (s : ℤ) * ((m + 1 : ℕ) : ℤ) + r) by field_simp [hne],
    binetW_one_mul_two]

/-- Circular Mersenne arctangent series (`HasSum`): for every $s \ge 1$,
$\sum_{m=0}^\infty \arctan\!\left(\frac{2^{sm}\,M_s^2\,(2^{2s(m+1)} + 1)}
{M_{2s(m+1)}^2}\right) = \frac{\pi}{4}$. -/
theorem hasSum_arctan_mersenne {s : ℕ} (hs : 1 ≤ s) :
    HasSum (fun m : ℕ ↦
      Real.arctan ((2 : ℝ) ^ (s * m) * (mersenne s : ℝ) ^ 2 *
        ((2 : ℝ) ^ (2 * s * (m + 1)) + 1) / (mersenne (2 * s * (m + 1)) : ℝ) ^ 2))
      (Real.pi / 4) := by
  have h := hasSum_arctan_genFib_even_sq_mul_genLucas mersenneParam_pos hs
  refine h.congr_fun fun m ↦ congrArg Real.arctan ?_
  have hn2 : 4 * (s : ℤ) * ((m : ℤ) + 1) = 2 * ((2 * s * (m + 1) : ℕ) : ℤ) := by push_cast; ring
  rw [hn2, genFib_mersenneParam_two_mul s, genFib_mersenneParam_two_mul (2 * s * (m + 1)),
    genLucas_mersenneParam_two_mul (2 * s * (m + 1))]
  have hm_ne : mersenneParam ^ 2 ≠ 0 := pow_ne_zero 2 mersenneParam_pos.ne'
  have hpow2 : ((2 : ℝ) ^ (-(((s : ℝ) - 1) / 2))) ^ 2 *
      (2 : ℝ) ^ (-(((2 * s * (m + 1) : ℕ) : ℝ) / 2)) /
      ((2 : ℝ) ^ (-((((2 * s * (m + 1) : ℕ) : ℝ) - 1) / 2))) ^ 2 = (2 : ℝ) ^ (s * m) := by
    rw [two_rpow_neg_half_sq_div, ← Real.rpow_natCast 2 (s * m)]
    congr 1; push_cast; ring
  symm
  rw [mul_pow, mul_pow, mul_pow, mul_pow]
  calc
    mersenneParam ^ 2 * ((2 : ℝ) ^ (-(((s : ℝ) - 1) / 2))) ^ 2 * (mersenne s : ℝ) ^ 2 *
        ((2 : ℝ) ^ (-(((2 * s * (m + 1) : ℕ) : ℝ) / 2)) * ((2 : ℝ) ^ (2 * s * (m + 1)) + 1)) /
        (mersenneParam ^ 2 * ((2 : ℝ) ^ (-((((2 * s * (m + 1) : ℕ) : ℝ) - 1) / 2))) ^ 2 *
          (mersenne (2 * s * (m + 1)) : ℝ) ^ 2)
      = (mersenneParam ^ 2 *
          ((((2 : ℝ) ^ (-(((s : ℝ) - 1) / 2))) ^ 2 *
            (2 : ℝ) ^ (-(((2 * s * (m + 1) : ℕ) : ℝ) / 2)) /
            ((2 : ℝ) ^ (-((((2 * s * (m + 1) : ℕ) : ℝ) - 1) / 2))) ^ 2) *
            (mersenne s : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * s * (m + 1)) + 1))) /
          (mersenneParam ^ 2 * (mersenne (2 * s * (m + 1)) : ℝ) ^ 2) := by ring
    _ = _ := by rw [mul_div_mul_left _ _ hm_ne, hpow2]

/-- `tsum` form of `hasSum_arctan_mersenne`. -/
theorem tsum_arctan_mersenne {s : ℕ} (hs : 1 ≤ s) :
    (∑' m : ℕ, Real.arctan ((2 : ℝ) ^ (s * m) * (mersenne s : ℝ) ^ 2 *
      ((2 : ℝ) ^ (2 * s * (m + 1)) + 1) / (mersenne (2 * s * (m + 1)) : ℝ) ^ 2)) =
      Real.pi / 4 :=
  (hasSum_arctan_mersenne hs).tsum_eq

/-- Special case $s = 1$ of `hasSum_arctan_mersenne`:
$\sum_{m=0}^\infty \arctan(2^m (4^{m+1} + 1) / (4^{m+1} - 1)^2) = \pi / 4$. -/
theorem hasSum_arctan_mersenne_one :
    HasSum (fun m : ℕ ↦
      Real.arctan ((2 : ℝ) ^ m * ((4 : ℝ) ^ (m + 1) + 1) / ((4 : ℝ) ^ (m + 1) - 1) ^ 2))
      (Real.pi / 4) := by
  have h := hasSum_arctan_mersenne (s := 1) le_rfl
  refine h.congr_fun fun m ↦ congrArg Real.arctan ?_
  have hm1 : (mersenne 1 : ℝ) = 1 := by norm_num [mersenne]
  have hidx : 2 * 1 * (m + 1) = 2 * (m + 1) := by ring
  have h4 : (2 : ℝ) ^ (2 * (m + 1)) = (4 : ℝ) ^ (m + 1) := by rw [pow_mul]; norm_num
  have hm2 : (mersenne (2 * (m + 1)) : ℝ) = (4 : ℝ) ^ (m + 1) - 1 := by
    have hsuc : (mersenne (2 * (m + 1)) : ℝ) + 1 = (2 : ℝ) ^ (2 * (m + 1)) := by
      exact_mod_cast succ_mersenne (2 * (m + 1))
    linarith
  rw [hidx, hm1, hm2, h4, one_mul, one_pow, mul_one]

/-- `tsum` form of `hasSum_arctan_mersenne_one`. -/
theorem tsum_arctan_mersenne_one :
    (∑' m : ℕ, Real.arctan ((2 : ℝ) ^ m * ((4 : ℝ) ^ (m + 1) + 1) /
      ((4 : ℝ) ^ (m + 1) - 1) ^ 2)) = Real.pi / 4 :=
  hasSum_arctan_mersenne_one.tsum_eq

/-- Logarithmic evaluation $\mathrm{artanh}(2 / 5) = \frac{1}{2} \log(7 / 3)$. -/
theorem artanh_two_div_five_eq_half_log :
    Real.artanh (2 / 5 : ℝ) = (1 / 2 : ℝ) * Real.log (7 / 3) := by
  rw [Real.artanh_eq_half_log (by norm_num)]
  norm_num

/-- Alternating hyperbolic Mersenne series (`HasSum`):
$\sum_{m=0}^\infty (-1)^m \mathrm{artanh}(15 \cdot 2^{2m+1} / M_{4(m+1)+2}) =
\mathrm{artanh}(2 / 5)$. -/
theorem hasSum_alternating_artanh_mersenne :
    HasSum (fun m : ℕ ↦
      (-1 : ℝ) ^ m * Real.artanh (15 * (2 : ℝ) ^ (2 * m + 1) /
        (mersenne (4 * (m + 1) + 2) : ℝ))) (Real.artanh (2 / 5)) := by
  have hθ : (-1 : ℤ) ^ (((4 : ℕ) : ℤ) + ((4 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) - 1).natAbs * (-1 : ℤ) =
      -1 := by decide
  have hdom : binetW mersenneParam 1 4 < binetW mersenneParam 1 ((4 + 4 : ℕ) : ℤ) :=
    binetW_lt_binetW_of_same_parity mersenneParam_pos (by norm_num) (by norm_num) (by decide)
  have h := hasSum_invTrig_seriesArgT3 mersenneParam_pos (i := 1) (Or.inl rfl) (η := -1)
    (Or.inr rfl) (s := 4) (r := 4) (by decide) (by decide) (fun _ ↦ hdom)
  dsimp only at h
  rw [hθ, invTrig_neg_one] at h
  have hrhs : binetW mersenneParam 1 ((4 : ℕ) : ℤ) /
      binetW mersenneParam 1 ((4 + 4 : ℕ) : ℤ) = 2 / 5 := by
    rw [binetW_one_eq_sqrtDisc_mul_genFib, binetW_one_eq_sqrtDisc_mul_genFib,
      mul_div_mul_left _ _ (sqrtDisc_ne_zero mersenneParam),
      show ((4 : ℕ) : ℤ) = 2 * ((2 : ℕ) : ℤ) from rfl,
      show ((4 + 4 : ℕ) : ℤ) = 2 * ((4 : ℕ) : ℤ) from rfl,
      genFib_mersenneParam_two_mul 2, genFib_mersenneParam_two_mul 4]
    have hm2 : (mersenne 2 : ℝ) = 3 := by norm_num [mersenne]
    have hm4 : (mersenne 4 : ℝ) = 15 := by norm_num [mersenne]
    rw [hm2, hm4]
    have hm_ne : mersenneParam ≠ 0 := mersenneParam_pos.ne'
    have hpow : (2 : ℝ) ^ (-(((2 : ℝ) - 1) / 2)) / (2 : ℝ) ^ (-(((4 : ℝ) - 1) / 2)) = 2 := by
      rw [two_rpow_neg_half_div]; norm_num
    calc
      mersenneParam * (2 : ℝ) ^ (-(((2 : ℝ) - 1) / 2)) * 3 /
          (mersenneParam * (2 : ℝ) ^ (-(((4 : ℝ) - 1) / 2)) * 15)
        = (mersenneParam * (3 * ((2 : ℝ) ^ (-(((2 : ℝ) - 1) / 2)) /
            (2 : ℝ) ^ (-(((4 : ℝ) - 1) / 2))))) / (mersenneParam * 15) := by ring
      _ = (3 * 2) / 15 := by rw [mul_div_mul_left _ _ hm_ne, hpow]
      _ = 2 / 5 := by norm_num
  rw [hrhs] at h
  refine h.congr_fun fun m ↦ ?_
  rw [invTrig_neg_one, Int.cast_neg, Int.cast_one]
  congr 2
  rw [seriesArgT3_one_neg_one_of_even mersenneParam_pos (by decide) ⟨2, rfl⟩ m,
    binetW_one_eq_sqrtDisc_mul_genFib, binetW_one_eq_sqrtDisc_mul_genFib,
    mul_div_mul_left _ _ (sqrtDisc_ne_zero mersenneParam),
    show 2 * ((4 : ℕ) : ℤ) = 2 * ((4 : ℕ) : ℤ) from rfl,
    show 2 * ((4 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ) + ((4 : ℕ) : ℤ) =
      2 * ((4 * (m + 1) + 2 : ℕ) : ℤ) by push_cast; ring,
    genFib_mersenneParam_two_mul 4, genFib_mersenneParam_two_mul (4 * (m + 1) + 2)]
  have hm4 : (mersenne 4 : ℝ) = 15 := by norm_num [mersenne]
  have hpow : (2 : ℝ) ^ (-(((4 : ℝ) - 1) / 2)) /
      (2 : ℝ) ^ (-((((4 * (m + 1) + 2 : ℕ) : ℝ) - 1) / 2)) = (2 : ℝ) ^ (2 * m + 1) := by
    rw [two_rpow_neg_half_div, ← Real.rpow_natCast 2 (2 * m + 1)]
    congr 1; push_cast; ring
  have hm_ne : mersenneParam ≠ 0 := mersenneParam_pos.ne'
  symm
  rw [hm4]
  calc
    mersenneParam * (2 : ℝ) ^ (-(((4 : ℝ) - 1) / 2)) * 15 /
        (mersenneParam * (2 : ℝ) ^ (-((((4 * (m + 1) + 2 : ℕ) : ℝ) - 1) / 2)) *
          (mersenne (4 * (m + 1) + 2) : ℝ))
      = (mersenneParam * (15 * ((2 : ℝ) ^ (-(((4 : ℝ) - 1) / 2)) /
          (2 : ℝ) ^ (-((((4 * (m + 1) + 2 : ℕ) : ℝ) - 1) / 2))))) /
          (mersenneParam * (mersenne (4 * (m + 1) + 2) : ℝ)) := by ring
    _ = _ := by rw [mul_div_mul_left _ _ hm_ne, hpow]

/-- `tsum` form of `hasSum_alternating_artanh_mersenne`. -/
theorem tsum_alternating_artanh_mersenne :
    (∑' m : ℕ, (-1 : ℝ) ^ m * Real.artanh (15 * (2 : ℝ) ^ (2 * m + 1) /
      (mersenne (4 * (m + 1) + 2) : ℝ))) = Real.artanh (2 / 5) :=
  hasSum_alternating_artanh_mersenne.tsum_eq

/-- Logarithmic form of `hasSum_alternating_artanh_mersenne`:
$\sum_{m=0}^\infty (-1)^m \mathrm{artanh}(15 \cdot 2^{2m+1} / M_{4(m+1)+2}) =
\frac{1}{2} \log(7 / 3)$. -/
theorem hasSum_alternating_artanh_mersenne_eq_half_log :
    HasSum (fun m : ℕ ↦
      (-1 : ℝ) ^ m * Real.artanh (15 * (2 : ℝ) ^ (2 * m + 1) /
        (mersenne (4 * (m + 1) + 2) : ℝ))) ((1 / 2 : ℝ) * Real.log (7 / 3)) := by
  simpa only [artanh_two_div_five_eq_half_log] using hasSum_alternating_artanh_mersenne

/-- `tsum` form of `hasSum_alternating_artanh_mersenne_eq_half_log`. -/
theorem tsum_alternating_artanh_mersenne_eq_half_log :
    (∑' m : ℕ, (-1 : ℝ) ^ m * Real.artanh (15 * (2 : ℝ) ^ (2 * m + 1) /
      (mersenne (4 * (m + 1) + 2) : ℝ))) = (1 / 2 : ℝ) * Real.log (7 / 3) :=
  hasSum_alternating_artanh_mersenne_eq_half_log.tsum_eq

/-! ### Part 6: Balancing and Lucas-Balancing Numbers -/

/-- The balancing numbers $(B_n)_{n \in \mathbb{N}}$ of Behera and Panda, defined in
$\mathbb{Z}$ by $B_0 = 0$, $B_1 = 1$, and $B_{n+2} = 6 B_{n+1} - B_n$. -/
def balancingB : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 6 * balancingB (n + 1) - balancingB n

/-- Explicit recursive unfolding equation for `balancingB`. -/
theorem balancingB_def (n : ℕ) :
    balancingB n = match n with
      | 0 => 0 | 1 => 1 | k + 2 => 6 * balancingB (k + 1) - balancingB k := by
  rcases n with _ | _ | _ <;> rfl

/-- Initial value $B_0 = 0$. -/
@[simp, grind =] theorem balancingB_zero : balancingB 0 = 0 := by rw [balancingB_def]
/-- Initial value $B_1 = 1$. -/
@[simp, grind =] theorem balancingB_one : balancingB 1 = 1 := by rw [balancingB_def]
/-- Two-step recurrence $B_{n+2} = 6 B_{n+1} - B_n$. -/
@[simp, grind =] theorem balancingB_add_two (n : ℕ) :
    balancingB (n + 2) = 6 * balancingB (n + 1) - balancingB n := by rw [balancingB_def]
/-- Small value $B_2 = 6$. -/
theorem balancingB_two : balancingB 2 = 6 := by simp
/-- Small value $B_3 = 35$. -/
theorem balancingB_three : balancingB 3 = 35 := by simp

/-- The Lucas-balancing numbers $(C_n)_{n \in \mathbb{N}}$, defined in $\mathbb{Z}$ by
$C_0 = 1$, $C_1 = 3$, and $C_{n+2} = 6 C_{n+1} - C_n$. -/
def lucasBalancingC : ℕ → ℤ
  | 0 => 1
  | 1 => 3
  | n + 2 => 6 * lucasBalancingC (n + 1) - lucasBalancingC n

/-- Explicit recursive unfolding equation for `lucasBalancingC`. -/
theorem lucasBalancingC_def (n : ℕ) :
    lucasBalancingC n = match n with
      | 0 => 1 | 1 => 3 | k + 2 => 6 * lucasBalancingC (k + 1) - lucasBalancingC k := by
  rcases n with _ | _ | _ <;> rfl

/-- Initial value $C_0 = 1$. -/
@[simp, grind =] theorem lucasBalancingC_zero : lucasBalancingC 0 = 1 := by
  rw [lucasBalancingC_def]
/-- Initial value $C_1 = 3$. -/
@[simp, grind =] theorem lucasBalancingC_one : lucasBalancingC 1 = 3 := by
  rw [lucasBalancingC_def]
/-- Two-step recurrence $C_{n+2} = 6 C_{n+1} - C_n$. -/
@[simp, grind =] theorem lucasBalancingC_add_two (n : ℕ) :
    lucasBalancingC (n + 2) = 6 * lucasBalancingC (n + 1) - lucasBalancingC n := by
  rw [lucasBalancingC_def]
/-- Small value $C_2 = 17$. -/
theorem lucasBalancingC_two : lucasBalancingC 2 = 17 := by simp
/-- Small value $C_3 = 99$. -/
theorem lucasBalancingC_three : lucasBalancingC 3 = 99 := by simp

private lemma six_sub_mono_lt {u : ℕ → ℤ} (h0 : 0 ≤ u 0) (h1 : u 0 < u 1)
    (hrec : ∀ n : ℕ, u (n + 2) = 6 * u (n + 1) - u n) :
    ∀ n : ℕ, u 0 ≤ u n ∧ u n < u (n + 1) := by
  intro n
  induction n with
  | zero => exact ⟨le_rfl, h1⟩
  | succ n ih =>
    rcases ih with ⟨_, _⟩
    refine ⟨by omega, ?_⟩
    rw [hrec n]
    omega

/-- Strict positivity $B_n > 0$ for all $n \ge 1$. -/
theorem balancingB_pos {n : ℕ} (hn : 1 ≤ n) : 0 < balancingB n := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩
  have h := six_sub_mono_lt (u := balancingB) le_rfl (by decide) balancingB_add_two k
  simp only [balancingB_zero] at h
  omega

/-- Strict positivity $C_n > 0$ for all $n \in \mathbb{N}$. -/
theorem lucasBalancingC_pos (n : ℕ) : 0 < lucasBalancingC n := by
  have h := six_sub_mono_lt (u := lucasBalancingC) (by decide) (by decide) lucasBalancingC_add_two n
  simp only [lucasBalancingC_zero] at h
  omega

private lemma eq_of_six_sub_rec {R : Type*} [Ring R] (u v : ℕ → R)
    (hu0 : u 0 = v 0) (hu1 : u 1 = v 1)
    (hu : ∀ n : ℕ, u (n + 2) = 6 * u (n + 1) - u n)
    (hv : ∀ n : ℕ, v (n + 2) = 6 * v (n + 1) - v n) (n : ℕ) : u n = v n := by
  induction n using Nat.twoStepInduction with
  | zero => exact hu0
  | one => exact hu1
  | more k ih0 ih1 => rw [hu k, hv k, ih0, ih1]

private lemma six_sub_rec_of_two_add_rec (u : ℤ → ℤ)
    (hrec : ∀ k : ℤ, u (k + 2) = 2 * u (k + 1) + u k) (m : ℕ) :
    u (2 * ((m + 2 : ℕ) : ℤ)) = 6 * u (2 * ((m + 1 : ℕ) : ℤ)) - u (2 * (m : ℤ)) := by
  have h1 := hrec (2 * (m : ℤ) + 2)
  have h2 := hrec (2 * (m : ℤ) + 1)
  have h3 := hrec (2 * (m : ℤ))
  rw [show 2 * (m : ℤ) + 2 + 2 = 2 * ((m + 2 : ℕ) : ℤ) by push_cast; ring,
    show 2 * (m : ℤ) + 2 + 1 = 2 * (m : ℤ) + 1 + 2 by ring,
    show 2 * (m : ℤ) + 2 = 2 * ((m + 1 : ℕ) : ℤ) by push_cast; ring] at h1
  rw [show 2 * (m : ℤ) + 1 + 1 = 2 * ((m + 1 : ℕ) : ℤ) by push_cast; ring] at h2
  rw [show 2 * (m : ℤ) + 2 = 2 * ((m + 1 : ℕ) : ℤ) by push_cast; ring] at h3
  linarith

/-- Lucas-sequence identification $B_n = U_n(6, -1)$ (i.e. `LinearRecurrence.lucasU 6 1 n`). -/
theorem cast_balancingB_eq_lucasU (R : Type*) [CommRing R] (n : ℕ) :
    (balancingB n : R) = LinearRecurrence.lucasU 6 1 n :=
  eq_of_six_sub_rec (fun m ↦ (balancingB m : R)) (LinearRecurrence.lucasU 6 1)
    (by simp) (by simp)
    (fun m ↦ by rw [balancingB_add_two]; push_cast; ring)
    (fun m ↦ by rw [LinearRecurrence.lucasU_add_two]; ring) n

/-- Lucas-sequence identification $2 C_n = V_n(6, -1)$ (i.e. `LinearRecurrence.lucasV 6 1 n`). -/
theorem two_mul_cast_lucasBalancingC_eq_lucasV (R : Type*) [CommRing R] (n : ℕ) :
    2 * (lucasBalancingC n : R) = LinearRecurrence.lucasV 6 1 n :=
  eq_of_six_sub_rec (fun m ↦ 2 * (lucasBalancingC m : R)) (LinearRecurrence.lucasV 6 1)
    (by simp) (by simp; ring)
    (fun m ↦ by rw [lucasBalancingC_add_two]; push_cast; ring)
    (fun m ↦ by rw [LinearRecurrence.lucasV_add_two]; ring) n

/-- Integer Pell bisection identity $P_{2n} = 2 B_n$ for all $n \in \mathbb{N}$. -/
theorem pell_two_mul_eq_two_mul_balancingB (n : ℕ) :
    Int.pell (2 * n) = 2 * balancingB n :=
  eq_of_six_sub_rec (fun m ↦ Int.pell (2 * m)) (fun m ↦ 2 * balancingB m)
    (by simp)
    (by
      rw [Nat.cast_one, mul_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, Int.pell_natCast,
        Nat.pell_two]
      simp)
    (six_sub_rec_of_two_add_rec Int.pell Int.pell_add_two)
    (fun m ↦ by rw [balancingB_add_two]; ring) n

/-- Real-cast Pell bisection identity $(P_{2n} : \mathbb{R}) = 2 (B_n : \mathbb{R})$. -/
theorem two_mul_balancingB_eq_pell (n : ℕ) :
    (Int.pell (2 * n) : ℝ) = 2 * (balancingB n : ℝ) := by
  exact_mod_cast pell_two_mul_eq_two_mul_balancingB n

/-- Integer Pell--Lucas bisection identity $Q_{2n} = 2 C_n$ for all $n \in \mathbb{N}$. -/
theorem pellLucas_two_mul_eq_two_mul_lucasBalancingC (n : ℕ) :
    Int.pellLucas (2 * n) = 2 * lucasBalancingC n :=
  eq_of_six_sub_rec (fun m ↦ Int.pellLucas (2 * m)) (fun m ↦ 2 * lucasBalancingC m)
    (by simp)
    (by
      rw [Nat.cast_one, mul_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, Int.pellLucas_natCast,
        Nat.pellLucas_two]
      simp)
    (six_sub_rec_of_two_add_rec Int.pellLucas Int.pellLucas_add_two)
    (fun m ↦ by rw [lucasBalancingC_add_two]; ring) n

/-- Real-cast Pell--Lucas bisection identity $(Q_{2n} : \mathbb{R}) = 2 (C_n : \mathbb{R})$. -/
theorem two_mul_lucasBalancingC_eq_pellLucas (n : ℕ) :
    (Int.pellLucas (2 * n) : ℝ) = 2 * (lucasBalancingC n : ℝ) := by
  exact_mod_cast pellLucas_two_mul_eq_two_mul_lucasBalancingC n

/-- Circular balancing series (`HasSum`): for every $s \ge 1$,
$\sum_{m=0}^\infty \arctan\!\left(\frac{2 B_s^2\,C_{2s(m+1)}}{B_{2s(m+1)}^2}\right) =
\frac{\pi}{4}$. -/
theorem hasSum_arctan_balancing {s : ℕ} (hs : 1 ≤ s) :
    HasSum (fun m : ℕ ↦
      Real.arctan (2 * (balancingB s : ℝ) ^ 2 * (lucasBalancingC (2 * s * (m + 1)) : ℝ) /
        (balancingB (2 * s * (m + 1)) : ℝ) ^ 2)) (Real.pi / 4) := by
  have h := hasSum_arctan_genFib_even_sq_mul_genLucas (x := 2) (by norm_num) hs
  refine h.congr_fun fun m ↦ congrArg Real.arctan ?_
  rw [genFib_two_param, genLucas_two_param, genFib_two_param,
    show (4 * (s : ℤ) * ((m : ℤ) + 1)) = 2 * ((2 * s * (m + 1) : ℕ) : ℤ) by push_cast; ring,
    two_mul_balancingB_eq_pell, two_mul_lucasBalancingC_eq_pellLucas, two_mul_balancingB_eq_pell]
  ring

/-- `tsum` form of `hasSum_arctan_balancing`. -/
theorem tsum_arctan_balancing {s : ℕ} (hs : 1 ≤ s) :
    (∑' m : ℕ, Real.arctan (2 * (balancingB s : ℝ) ^ 2 *
      (lucasBalancingC (2 * s * (m + 1)) : ℝ) /
      (balancingB (2 * s * (m + 1)) : ℝ) ^ 2)) = Real.pi / 4 :=
  (hasSum_arctan_balancing hs).tsum_eq

/-- Alternating hyperbolic balancing series (`HasSum`): for $s \ge 1$ and $1 \le r < 2s$,
$\sum_{m=0}^\infty (-1)^m \mathrm{artanh}\!\left(\frac{B_{2s}}{B_{2s(m+1)+r}}\right) =
\mathrm{artanh}\!\left(\frac{B_s}{B_{s+r}}\right)$. -/
theorem hasSum_alternating_artanh_balancing {s r : ℕ} (hs : 1 ≤ s) (hr1 : 1 ≤ r) (hr2 : r < 2 * s) :
    HasSum (fun m : ℕ ↦
      (-1 : ℝ) ^ m * Real.artanh ((balancingB (2 * s) : ℝ) /
        (balancingB (2 * s * (m + 1) + r) : ℝ)))
      (Real.artanh ((balancingB s : ℝ) / (balancingB (s + r) : ℝ))) := by
  have hθ : (-1 : ℤ) ^ (((2 * s : ℕ) : ℤ) + ((2 * r : ℕ) : ℤ) + ((1 : ℕ) : ℤ) - 1).natAbs *
      (-1 : ℤ) = -1 := by
    have hnat : (((2 * s : ℕ) : ℤ) + ((2 * r : ℕ) : ℤ) + ((1 : ℕ) : ℤ) - 1).natAbs =
        2 * (s + r) := by omega
    rw [hnat, Even.neg_one_pow ⟨s + r, by ring⟩]; norm_num
  have hdom : binetW 2 1 (2 * s : ℕ) < binetW 2 1 ((2 * s + 2 * r : ℕ) : ℤ) :=
    binetW_lt_binetW_of_one_le (x := 2) (by norm_num) (Or.inl rfl) (by omega) (by omega)
      (by intro ⟨h, _⟩; norm_num at h)
  have h := hasSum_invTrig_seriesArgT3 (x := 2) (by norm_num) (i := 1) (Or.inl rfl) (η := -1)
    (Or.inr rfl) (s := 2 * s) (r := 2 * r) (by omega) (by omega) (fun _ ↦ hdom)
  dsimp only at h
  rw [hθ, invTrig_neg_one, binetW_two_one_param, binetW_two_one_param,
    mul_div_mul_left _ _ two_mul_sqrt_two_ne_zero,
    show ((2 * s + 2 * r : ℕ) : ℤ) = 2 * ((s + r : ℕ) : ℤ) by push_cast; ring,
    show ((2 * s : ℕ) : ℤ) = 2 * (s : ℤ) by push_cast; ring,
    two_mul_balancingB_eq_pell, two_mul_balancingB_eq_pell,
    mul_div_mul_left _ _ two_ne_zero] at h
  refine h.congr_fun fun m ↦ ?_
  rw [invTrig_neg_one, Int.cast_neg, Int.cast_one]
  congr 2
  rw [seriesArgT3_one_neg_one_of_even (x := 2) (by norm_num) (by omega) ⟨s, two_mul s⟩ m,
    binetW_two_one_param, binetW_two_one_param, mul_div_mul_left _ _ two_mul_sqrt_two_ne_zero,
    show 2 * ((2 * s : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ) + ((2 * r : ℕ) : ℤ) =
      2 * ((2 * s * (m + 1) + r : ℕ) : ℤ) by push_cast; ring,
    two_mul_balancingB_eq_pell, two_mul_balancingB_eq_pell, mul_div_mul_left _ _ two_ne_zero]

/-- `tsum` form of `hasSum_alternating_artanh_balancing`. -/
theorem tsum_alternating_artanh_balancing {s r : ℕ} (hs : 1 ≤ s) (hr1 : 1 ≤ r) (hr2 : r < 2 * s) :
    (∑' m : ℕ, (-1 : ℝ) ^ m * Real.artanh ((balancingB (2 * s) : ℝ) /
      (balancingB (2 * s * (m + 1) + r) : ℝ))) =
      Real.artanh ((balancingB s : ℝ) / (balancingB (s + r) : ℝ)) :=
  (hasSum_alternating_artanh_balancing hs hr1 hr2).tsum_eq

/-- Special case $s = 1$ of `hasSum_arctan_balancing`:
$\sum_{m=0}^\infty \arctan(2 C_{2(m+1)} / B_{2(m+1)}^2) = \pi / 4$. -/
theorem hasSum_arctan_balancing_one :
    HasSum (fun m : ℕ ↦
      Real.arctan (2 * (lucasBalancingC (2 * (m + 1)) : ℝ) /
        (balancingB (2 * (m + 1)) : ℝ) ^ 2)) (Real.pi / 4) := by
  simpa only [balancingB_one, Int.cast_one, one_pow, mul_one] using
    hasSum_arctan_balancing (s := 1) le_rfl

/-- `tsum` form of `hasSum_arctan_balancing_one`. -/
theorem tsum_arctan_balancing_one :
    (∑' m : ℕ, Real.arctan (2 * (lucasBalancingC (2 * (m + 1)) : ℝ) /
      (balancingB (2 * (m + 1)) : ℝ) ^ 2)) = Real.pi / 4 :=
  hasSum_arctan_balancing_one.tsum_eq

/-- Special case $s = 1, r = 1$ of `hasSum_alternating_artanh_balancing`:
$\sum_{m=0}^\infty (-1)^m \mathrm{artanh}(6 / B_{2(m+1)+1}) = \mathrm{artanh}(1 / 6)$. -/
theorem hasSum_alternating_artanh_balancing_one :
    HasSum (fun m : ℕ ↦
      (-1 : ℝ) ^ m * Real.artanh (6 / (balancingB (2 * (m + 1) + 1) : ℝ)))
      (Real.artanh (1 / 6)) := by
  have h := hasSum_alternating_artanh_balancing (s := 1) (r := 1) le_rfl le_rfl (by decide)
  simpa only [Nat.mul_one, balancingB_two, balancingB_one, show (1 + 1 : ℕ) = 2 from rfl,
    Int.cast_one, Int.cast_ofNat] using h

/-- `tsum` form of `hasSum_alternating_artanh_balancing_one`. -/
theorem tsum_alternating_artanh_balancing_one :
    (∑' m : ℕ, (-1 : ℝ) ^ m * Real.artanh (6 / (balancingB (2 * (m + 1) + 1) : ℝ))) =
      Real.artanh (1 / 6) :=
  hasSum_alternating_artanh_balancing_one.tsum_eq

end Papers.arxiv_2610_24667
