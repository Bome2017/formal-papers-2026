module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Steven E. Landsburg, "Some Integer Sequences Arising From Game Theory", arXiv:2607.17102v1 (2026),
https://arxiv.org/abs/2607.17102. Original paper copyright (c) 2026 Steven E. Landsburg, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2607_17102/README.md. -/

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Data.Nat.Choose.Central

import PaperLib.Combinatorics.Enumerative.CentralBinomial
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Asymptotic Coefficient Bounds and Singularity Transfer Lemmas

This module formalizes Section 4 ("Some Approximation Lemmas") of Steven E. Landsburg,
*Some Integer Sequences Arising From Game Theory* (`arXiv:2607.17102v1`,
`vercounts-arxiv.tex`). It defines the half-integer binomial
coefficients `c_p(n) = (-1)^n \binom{p + 1/2}{n}`, establishes sharp Wallis-type bounds and
asymptotic orders for `|c_p(n)|` and `|\binom{1/2}{n}|`, and proves an elementary singularity
transfer lemma for power series of the form `F(y) (1 - y / \rho)^{p + 1/2}` with `F` analytic on
a strictly larger disk `|y| < r`.

## Main declarations

- `Papers.«arxiv-2607.17102».halfIntCoeff`, `Papers.«arxiv-2607.17102».halfIntCoeff_def`,
  `Papers.«arxiv-2607.17102».halfIntCoeff_zero`,
  `Papers.«arxiv-2607.17102».halfIntCoeff_cast_complex`:
  definition, zero evaluation, and complex coercion of $c_p(n)$.
- `Papers.«arxiv-2607.17102».halfIntCoeff_add_one`,
  `Papers.«arxiv-2607.17102».halfIntCoeff_neg_one`,
  `Papers.«arxiv-2607.17102».halfIntCoeff_neg_one_eq_abs_choose`,
  `Papers.«arxiv-2607.17102».halfIntCoeff_neg_one_pos`,
  `Papers.«arxiv-2607.17102».halfIntCoeff_neg_one_bounds`:
  step recursion $p \mapsto p + 1$, identification $c_{-1}(n) = 4^{-n}\binom{2n}{n}$, positivity,
  and sharp two-sided central binomial bounds.
- `Papers.«arxiv-2607.17102».exists_bounds_abs_halfIntCoeff`,
  `Papers.«arxiv-2607.17102».isBigO_halfIntCoeff`:
  exact asymptotic order $|c_p(n)| \asymp n^{-p-3/2}$ for all $p \in \mathbb{Z}$.
- `Papers.«arxiv-2607.17102».abs_choose_half_bounds`: explicit two-sided bounds on
  $|\binom{1/2}{n}|$ for
  all $n \ge 1$.
- `Papers.«arxiv-2607.17102».hasSum_halfIntCoeff_pow`,
  `Papers.«arxiv-2607.17102».hasSum_halfIntCoeff_pow_real`,
  `Papers.«arxiv-2607.17102».singularity_transfer_complex`,
  `Papers.«arxiv-2607.17102».singularity_transfer_real`,
  `Papers.«arxiv-2607.17102».isBigO_coeff_sqrt_one_sub_complex`,
  `Papers.«arxiv-2607.17102».isBigO_coeff_sqrt_one_sub_real`: binomial power series expansion and
  singularity transfer asymptotics.

## Source correspondence

- `vercounts-arxiv.tex`, Section 4 (`\newsec{Some Approximation
  Lemmas}`, lines 322–407):
  - **Notation 4.1**: `Papers.«arxiv-2607.17102».halfIntCoeff`,
    `Papers.«arxiv-2607.17102».halfIntCoeff_def`,
    `Papers.«arxiv-2607.17102».halfIntCoeff_zero`,
    `Papers.«arxiv-2607.17102».halfIntCoeff_cast_complex`.
  - **Lemma 4.2** and **Equation (4.1)**: `Papers.«arxiv-2607.17102».halfIntCoeff_add_one`,
    `Papers.«arxiv-2607.17102».halfIntCoeff_neg_one`,
    `Papers.«arxiv-2607.17102».halfIntCoeff_neg_one_eq_abs_choose`,
    `Papers.«arxiv-2607.17102».halfIntCoeff_neg_one_pos`,
    `Papers.«arxiv-2607.17102».halfIntCoeff_neg_one_bounds`,
    `Papers.«arxiv-2607.17102».exists_bounds_abs_halfIntCoeff`,
    `Papers.«arxiv-2607.17102».isBigO_halfIntCoeff`.
  - **Remark 4.3**: `Papers.«arxiv-2607.17102».abs_choose_half_bounds`.
  - **Lemma 4.4** and **Equations (4.2)–(4.3)**:
    `Papers.«arxiv-2607.17102».hasSum_halfIntCoeff_pow`,
    `Papers.«arxiv-2607.17102».hasSum_halfIntCoeff_pow_real`,
    `Papers.«arxiv-2607.17102».singularity_transfer_complex`,
    `Papers.«arxiv-2607.17102».singularity_transfer_real`,
    `Papers.«arxiv-2607.17102».isBigO_coeff_sqrt_one_sub_complex`,
    `Papers.«arxiv-2607.17102».isBigO_coeff_sqrt_one_sub_real`.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2607_17102

/-! ### Half-integer binomial coefficients and step recursion -/

/-- For an integer `p : ℤ` and natural number `n : ℕ`, the half-integer coefficient
`(-1) ^ n * Ring.choose ((p : ℝ) + 1 / 2) n`, which is the coefficient of `(y / ρ) ^ n`
in `(1 - y / ρ) ^ (p + 1 / 2)`. -/
noncomputable def halfIntCoeff (p : ℤ) (n : ℕ) : ℝ :=
  (-1) ^ n * Ring.choose ((p : ℝ) + 1 / 2) n

/-- Definitional expansion of `Papers.«arxiv-2607.17102».halfIntCoeff`. -/
theorem halfIntCoeff_def (p : ℤ) (n : ℕ) :
    halfIntCoeff p n = (-1) ^ n * Ring.choose ((p : ℝ) + 1 / 2) n :=
  rfl

@[simp, grind =]
theorem halfIntCoeff_zero (p : ℤ) : halfIntCoeff p 0 = 1 := by
  simp [halfIntCoeff]

/-- Casting `Papers.«arxiv-2607.17102».halfIntCoeff p n` to `ℂ` yields
`(-1) ^ n * Ring.choose ((p : ℂ) + 1 / 2) n`. -/
theorem halfIntCoeff_cast_complex (p : ℤ) (n : ℕ) :
    (halfIntCoeff p n : ℂ) = (-1) ^ n * Ring.choose ((p : ℂ) + 1 / 2) n := by
  rw [halfIntCoeff_def]
  push_cast
  rfl

private lemma descPochhammer_smeval_eq_eval (x : ℝ) (n : ℕ) :
    (descPochhammer ℤ n).smeval x = (descPochhammer ℝ n).eval x := by
  rw [Polynomial.descPochhammer_smeval_eq_ascPochhammer, Polynomial.ascPochhammer_smeval_cast,
    Polynomial.ascPochhammer_smeval_eq_eval, descPochhammer_eval_eq_ascPochhammer]

private lemma choose_add_one_mul_sub (x : ℝ) (n : ℕ) :
    (x + 1 - n) * Ring.choose (x + 1) n = (x + 1) * Ring.choose x n := by
  simp only [Ring.choose_eq_smul, smul_eq_mul, descPochhammer_smeval_eq_eval]
  have hleft :
      (descPochhammer ℝ n).eval (x + 1) * (x + 1 - n) =
        (descPochhammer ℝ (n + 1)).eval (x + 1) := by
    rw [descPochhammer_succ_eval]
  have hright :
      (descPochhammer ℝ (n + 1)).eval (x + 1) =
        (x + 1) * (descPochhammer ℝ n).eval x := by
    rw [descPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      add_sub_cancel_right]
  calc
    (x + 1 - n) * ((n.factorial : ℝ)⁻¹ * (descPochhammer ℝ n).eval (x + 1))
      = (n.factorial : ℝ)⁻¹ * ((descPochhammer ℝ n).eval (x + 1) * (x + 1 - n)) := by ring
    _ = (n.factorial : ℝ)⁻¹ * ((x + 1) * (descPochhammer ℝ n).eval x) := by rw [hleft, hright]
    _ = (x + 1) * ((n.factorial : ℝ)⁻¹ * (descPochhammer ℝ n).eval x) := by ring

private lemma half_int_add_half_ne_zero (k : ℤ) : (k : ℝ) + 1 / 2 ≠ 0 := by
  intro h
  have h2 : ((2 * k + 1 : ℤ) : ℝ) = (0 : ℤ) := by
    push_cast
    linarith
  have h2z : 2 * k + 1 = 0 := Int.cast_injective h2
  omega

private lemma half_int_sub_nat_ne_zero (k : ℤ) (n : ℕ) : (k : ℝ) + 1 / 2 - n ≠ 0 := by
  intro h
  apply half_int_add_half_ne_zero (k - n)
  push_cast
  linarith

/-- Step recursion for `Papers.«arxiv-2607.17102».halfIntCoeff` under $p \mapsto p + 1$. -/
theorem halfIntCoeff_add_one (p : ℤ) (n : ℕ) :
    halfIntCoeff (p + 1) n =
      (((p : ℝ) + 3 / 2) / ((p : ℝ) + 3 / 2 - n)) * halfIntCoeff p n := by
  have hden : (p : ℝ) + 3 / 2 - n ≠ 0 := by
    intro h
    apply half_int_sub_nat_ne_zero (p + 1) n
    push_cast
    linarith
  have hrec := choose_add_one_mul_sub ((p : ℝ) + 1 / 2) n
  have hcast : ((p + 1 : ℤ) : ℝ) + 1 / 2 = (p : ℝ) + 1 / 2 + 1 := by
    push_cast
    ring
  have h32 : (p : ℝ) + 1 / 2 + 1 = (p : ℝ) + 3 / 2 := by ring
  have hmul :
      ((p : ℝ) + 3 / 2 - n) * Ring.choose ((p : ℝ) + 1 / 2 + 1) n =
        ((p : ℝ) + 3 / 2) * Ring.choose ((p : ℝ) + 1 / 2) n := by
    simpa only [h32] using hrec
  rw [halfIntCoeff_def, halfIntCoeff_def, hcast]
  calc
    (-1) ^ n * Ring.choose ((p : ℝ) + 1 / 2 + 1) n
      = ((-1) ^ n * Ring.choose ((p : ℝ) + 1 / 2 + 1) n * ((p : ℝ) + 3 / 2 - n)) /
          ((p : ℝ) + 3 / 2 - n) := (mul_div_cancel_right₀ _ hden).symm
    _ = (-1) ^ n * (((p : ℝ) + 3 / 2 - n) * Ring.choose ((p : ℝ) + 1 / 2 + 1) n) /
          ((p : ℝ) + 3 / 2 - n) := by ring
    _ = (-1) ^ n * (((p : ℝ) + 3 / 2) * Ring.choose ((p : ℝ) + 1 / 2) n) /
          ((p : ℝ) + 3 / 2 - n) := by rw [hmul]
    _ = (((p : ℝ) + 3 / 2) / ((p : ℝ) + 3 / 2 - n)) *
          ((-1) ^ n * Ring.choose ((p : ℝ) + 1 / 2) n) := by ring

private lemma choose_succ_right (x : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * Ring.choose x (n + 1) = (x - n) * Ring.choose x n := by
  simp only [Ring.choose_eq_smul, smul_eq_mul, descPochhammer_smeval_eq_eval]
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [descPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp [hfac, hn1]

/-- Explicit central-binomial formula $c_{-1}(n) = 4^{-n} \binom{2n}{n}$. -/
theorem halfIntCoeff_neg_one (n : ℕ) :
    halfIntCoeff (-1) n = (4 : ℝ)⁻¹ ^ n * (n.centralBinom : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec := choose_succ_right (-1 / 2 : ℝ) n
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcb : ((n + 1 : ℕ) : ℝ) * ((n + 1).centralBinom : ℝ) =
        2 * (2 * (n : ℝ) + 1) * (n.centralBinom : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have hstep :
        halfIntCoeff (-1) (n + 1) =
          ((2 * (n : ℝ) + 1) / (2 * ((n + 1 : ℕ) : ℝ))) * halfIntCoeff (-1) n := by
      rw [halfIntCoeff_def, halfIntCoeff_def]
      have hcast : ((-1 : ℤ) : ℝ) + 1 / 2 = -1 / 2 := by norm_num
      rw [hcast]
      have hc : Ring.choose (-1 / 2 : ℝ) (n + 1) =
          ((-1 / 2 - n) / ((n + 1 : ℕ) : ℝ)) * Ring.choose (-1 / 2 : ℝ) n := by
        field_simp [hn1]
        linarith
      rw [hc, pow_succ]
      ring
    rw [hstep, ih]
    have h4 : (4 : ℝ)⁻¹ ^ (n + 1) = (4 : ℝ)⁻¹ * (4 : ℝ)⁻¹ ^ n := pow_succ' _ n
    rw [h4]
    calc
      (2 * (n : ℝ) + 1) / (2 * ((n + 1 : ℕ) : ℝ)) * ((4 : ℝ)⁻¹ ^ n * (n.centralBinom : ℝ))
        = (4 : ℝ)⁻¹ ^ n * ((4 : ℝ)⁻¹ * (2 * (2 * (n : ℝ) + 1) * (n.centralBinom : ℝ) /
            ((n + 1 : ℕ) : ℝ))) := by ring
      _ = (4 : ℝ)⁻¹ ^ n * ((4 : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) * ((n + 1).centralBinom : ℝ) /
            ((n + 1 : ℕ) : ℝ))) := by rw [hcb]
      _ = (4 : ℝ)⁻¹ * (4 : ℝ)⁻¹ ^ n * ((n + 1).centralBinom : ℝ) := by
          field_simp [hn1]

/-- Strict positivity of $c_{-1}(n)$ for every $n \in \mathbb{N}$. -/
theorem halfIntCoeff_neg_one_pos (n : ℕ) : 0 < halfIntCoeff (-1) n := by
  rw [halfIntCoeff_neg_one]
  have hcb : (0 : ℝ) < n.centralBinom := Nat.cast_pos.2 n.centralBinom_pos
  positivity

/-- Identification $c_{-1}(n) = \left|\binom{-1/2}{n}\right|$ for every $n \in \mathbb{N}$. -/
theorem halfIntCoeff_neg_one_eq_abs_choose (n : ℕ) :
    halfIntCoeff (-1) n = |Ring.choose (-1 / 2 : ℝ) n| := by
  have hpos := halfIntCoeff_neg_one_pos n
  have habs : |halfIntCoeff (-1) n| = |Ring.choose (-1 / 2 : ℝ) n| := by
    rw [halfIntCoeff_def]
    have hcast : ((-1 : ℤ) : ℝ) + 1 / 2 = -1 / 2 := by norm_num
    rw [hcast, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [← habs, abs_of_pos hpos]

/-- Two-sided central-binomial bounds on $c_{-1}(n)$ for every $n \ge 1$. -/
theorem halfIntCoeff_neg_one_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / Real.sqrt (((n : ℝ) + 1) * Real.pi) ≤ halfIntCoeff (-1) n ∧
      halfIntCoeff (-1) n ≤ 1 / Real.sqrt ((n : ℝ) * Real.pi) := by
  rw [halfIntCoeff_neg_one]
  have h4inv : (4 : ℝ)⁻¹ ^ n * (4 : ℝ) ^ n = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
  refine ⟨?_, ?_⟩
  · have hlow := Nat.four_pow_div_sqrt_pi_mul_lt_centralBinom n
    have hmul : 1 / Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) <
        (4 : ℝ)⁻¹ ^ n * (n.centralBinom : ℝ) := by
      have h1 := mul_lt_mul_of_pos_left hlow (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹ ^ n)
      have h2 : (4 : ℝ)⁻¹ ^ n * ((4 : ℝ) ^ n / Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2))) =
          1 / Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) := by
        rw [mul_div_assoc', h4inv]
      linarith
    have hle : Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) ≤ Real.sqrt (((n : ℝ) + 1) * Real.pi) := by
      refine Real.sqrt_le_sqrt ?_
      have hpi : 0 ≤ Real.pi := Real.pi_pos.le
      nlinarith
    have hsqrt_pos : 0 < Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) :=
      Real.sqrt_pos.2 (mul_pos Real.pi_pos (by positivity))
    exact le_trans (one_div_le_one_div_of_le hsqrt_pos hle) hmul.le
  · have hupp := Nat.centralBinom_lt_four_pow_div_sqrt_pi_mul hn
    have hmul : (4 : ℝ)⁻¹ ^ n * (n.centralBinom : ℝ) < 1 / Real.sqrt (Real.pi * (n : ℝ)) := by
      have h1 := mul_lt_mul_of_pos_left hupp (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹ ^ n)
      have h2 : (4 : ℝ)⁻¹ ^ n * ((4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ))) =
          1 / Real.sqrt (Real.pi * (n : ℝ)) := by
        rw [mul_div_assoc', h4inv]
      linarith
    rw [mul_comm Real.pi (n : ℝ)] at hmul
    exact hmul.le

/-! ### Asymptotic order of `halfIntCoeff` and bounds on `Ring.choose (1 / 2) n` -/

private lemma half_int_abs_bounds (m : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    (1 / (4 * (m.natAbs : ℝ) + 2)) * (n : ℝ) ≤ |(m : ℝ) + 1 / 2 - n| ∧
      |(m : ℝ) + 1 / 2 - n| ≤ ((m.natAbs : ℝ) + 3 / 2) * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm_abs : |(m : ℝ)| ≤ (m.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hge_half : (1 / 2 : ℝ) ≤ |(m : ℝ) + 1 / 2 - n| := by
    have hz : 2 * m + 1 - 2 * (n : ℤ) ≠ 0 := by omega
    have h1 : (1 : ℤ) ≤ |2 * m + 1 - 2 * (n : ℤ)| := Int.one_le_abs hz
    have h1r : (1 : ℝ) ≤ |((2 * m + 1 - 2 * (n : ℤ) : ℤ) : ℝ)| := by exact_mod_cast h1
    have heq : ((2 * m + 1 - 2 * (n : ℤ) : ℤ) : ℝ) = 2 * ((m : ℝ) + 1 / 2 - n) := by
      push_cast
      ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1r
    linarith
  refine ⟨?_, ?_⟩
  · by_cases hcase : n ≤ 2 * m.natAbs + 1
    · have hcase_r : (n : ℝ) ≤ 2 * (m.natAbs : ℝ) + 1 := by exact_mod_cast hcase
      have hden : (0 : ℝ) < 4 * (m.natAbs : ℝ) + 2 := by positivity
      calc
        (1 / (4 * (m.natAbs : ℝ) + 2)) * (n : ℝ)
          ≤ (1 / (4 * (m.natAbs : ℝ) + 2)) * (2 * (m.natAbs : ℝ) + 1) := by gcongr
        _ = 1 / 2 := by field_simp [hden.ne']; ring
        _ ≤ |(m : ℝ) + 1 / 2 - n| := hge_half
    · have hlt : 2 * m.natAbs + 2 ≤ n := by omega
      have hltr : 2 * (m.natAbs : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hlt
      have hhalf : |(m : ℝ) + 1 / 2| ≤ (n : ℝ) / 2 := by
        have h1 : |(m : ℝ) + 1 / 2| ≤ |(m : ℝ)| + 1 / 2 := by
          simpa using abs_add_le (m : ℝ) (1 / 2 : ℝ)
        linarith
      have hlow : (n : ℝ) / 2 ≤ |(m : ℝ) + 1 / 2 - n| := by
        have htri : |(n : ℝ)| - |(m : ℝ) + 1 / 2| ≤ |(n : ℝ) - ((m : ℝ) + 1 / 2)| :=
          abs_sub_abs_le_abs_sub (n : ℝ) ((m : ℝ) + 1 / 2)
        rw [abs_sub_comm, abs_of_pos hn_pos] at htri
        linarith
      have hc : (1 / (4 * (m.natAbs : ℝ) + 2)) ≤ 1 / 2 := by
        rw [one_div_le_one_div (by positivity) (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) m.natAbs]
      calc
        (1 / (4 * (m.natAbs : ℝ) + 2)) * (n : ℝ) ≤ (1 / 2) * (n : ℝ) := by gcongr
        _ = (n : ℝ) / 2 := by ring
        _ ≤ |(m : ℝ) + 1 / 2 - n| := hlow
  · have htri : |(m : ℝ) + 1 / 2 - n| ≤ |(m : ℝ) + 1 / 2| + |(n : ℝ)| := abs_sub _ _
    have h1 : |(m : ℝ) + 1 / 2| ≤ (m.natAbs : ℝ) + 1 / 2 := by
      have h := abs_add_le (m : ℝ) (1 / 2 : ℝ)
      linarith [show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    rw [abs_of_pos hn_pos] at htri
    nlinarith

private lemma half_int_abs_ge_half (m : ℤ) : (1 / 2 : ℝ) ≤ |(m : ℝ) + 1 / 2| := by
  have hz : 2 * m + 1 ≠ 0 := by omega
  have h1 : (1 : ℤ) ≤ |2 * m + 1| := Int.one_le_abs hz
  have h1r : (1 : ℝ) ≤ |((2 * m + 1 : ℤ) : ℝ)| := by exact_mod_cast h1
  have heq : ((2 * m + 1 : ℤ) : ℝ) = 2 * ((m : ℝ) + 1 / 2) := by
    push_cast
    ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1r
  linarith

private lemma exists_bounds_abs_halfIntCoeff_neg_one :
    ∃ L > 0, ∃ K > 0, ∀ n : ℕ, 1 ≤ n →
      L * (n : ℝ) ^ (-((-1 : ℤ) : ℝ) - 3 / 2) ≤ |halfIntCoeff (-1) n| ∧
        |halfIntCoeff (-1) n| ≤ K * (n : ℝ) ^ (-((-1 : ℤ) : ℝ) - 3 / 2) := by
  refine ⟨1 / Real.sqrt (2 * Real.pi), by positivity, 1 / Real.sqrt Real.pi, by positivity, ?_⟩
  intro n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hpos := halfIntCoeff_neg_one_pos n
  rw [abs_of_pos hpos]
  have hexp : (-((-1 : ℤ) : ℝ) - 3 / 2) = -(1 / 2 : ℝ) := by norm_num
  rw [hexp, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
  obtain ⟨hlow, hupp⟩ := halfIntCoeff_neg_one_bounds hn
  refine ⟨?_, ?_⟩
  · have hn1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hsqrt : Real.sqrt (((n : ℝ) + 1) * Real.pi) ≤
        Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      nlinarith [Real.pi_pos]
    have hsqrt_pos : 0 < Real.sqrt (((n : ℝ) + 1) * Real.pi) :=
      Real.sqrt_pos.2 (mul_pos (by positivity) Real.pi_pos)
    calc
      (1 / Real.sqrt (2 * Real.pi)) * (Real.sqrt (n : ℝ))⁻¹
        = 1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ)) := by ring
      _ ≤ 1 / Real.sqrt (((n : ℝ) + 1) * Real.pi) := one_div_le_one_div_of_le hsqrt_pos hsqrt
      _ ≤ halfIntCoeff (-1) n := hlow
  · have hsqrt : Real.sqrt ((n : ℝ) * Real.pi) = Real.sqrt Real.pi * Real.sqrt (n : ℝ) := by
      rw [mul_comm, Real.sqrt_mul Real.pi_pos.le]
    calc
      halfIntCoeff (-1) n ≤ 1 / Real.sqrt ((n : ℝ) * Real.pi) := hupp
      _ = (1 / Real.sqrt Real.pi) * (Real.sqrt (n : ℝ))⁻¹ := by
        rw [hsqrt]
        ring

private lemma exists_bounds_abs_halfIntCoeff_step_up {p : ℤ}
    (hp : ∃ L > 0, ∃ K > 0, ∀ n : ℕ, 1 ≤ n →
      L * (n : ℝ) ^ (-(p : ℝ) - 3 / 2) ≤ |halfIntCoeff p n| ∧
        |halfIntCoeff p n| ≤ K * (n : ℝ) ^ (-(p : ℝ) - 3 / 2)) :
    ∃ L > 0, ∃ K > 0, ∀ n : ℕ, 1 ≤ n →
      L * (n : ℝ) ^ (-((p + 1 : ℤ) : ℝ) - 3 / 2) ≤ |halfIntCoeff (p + 1) n| ∧
        |halfIntCoeff (p + 1) n| ≤ K * (n : ℝ) ^ (-((p + 1 : ℤ) : ℝ) - 3 / 2) := by
  obtain ⟨L, hL, K, hK, hbounds⟩ := hp
  let m : ℤ := p + 1
  let M : ℝ := (m.natAbs : ℝ)
  have hm_eq : (p : ℝ) + 3 / 2 = (m : ℝ) + 1 / 2 := by
    simp only [m]
    push_cast
    ring
  have hnum_pos : 0 < |(m : ℝ) + 1 / 2| := lt_of_lt_of_le (by norm_num) (half_int_abs_ge_half m)
  refine ⟨L * (|(m : ℝ) + 1 / 2| / (M + 3 / 2)), by positivity,
    K * (|(m : ℝ) + 1 / 2| * (4 * M + 2)), by positivity, ?_⟩
  intro n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  obtain ⟨hden_low, hden_upp⟩ := half_int_abs_bounds m hn
  have hden_pos : 0 < |(m : ℝ) + 1 / 2 - n| :=
    lt_of_lt_of_le (by positivity) hden_low
  obtain ⟨hp_low, hp_upp⟩ := hbounds n hn
  have hstep : |halfIntCoeff (p + 1) n| =
      (|(m : ℝ) + 1 / 2| / |(m : ℝ) + 1 / 2 - n|) * |halfIntCoeff p n| := by
    rw [halfIntCoeff_add_one p n, abs_mul, abs_div, hm_eq]
  have hexp : (n : ℝ) ^ (-((p + 1 : ℤ) : ℝ) - 3 / 2) =
      (n : ℝ)⁻¹ * (n : ℝ) ^ (-(p : ℝ) - 3 / 2) := by
    rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
    congr 1
    push_cast
    ring
  rw [hstep, hexp]
  refine ⟨?_, ?_⟩
  · have hratio : (|(m : ℝ) + 1 / 2| / (M + 3 / 2)) * (n : ℝ)⁻¹ ≤
        |(m : ℝ) + 1 / 2| / |(m : ℝ) + 1 / 2 - n| := by
      calc
        (|(m : ℝ) + 1 / 2| / (M + 3 / 2)) * (n : ℝ)⁻¹
          = |(m : ℝ) + 1 / 2| / ((M + 3 / 2) * (n : ℝ)) := by field_simp
        _ ≤ |(m : ℝ) + 1 / 2| / |(m : ℝ) + 1 / 2 - n| :=
          div_le_div_of_nonneg_left hnum_pos.le hden_pos hden_upp
    calc
      L * (|(m : ℝ) + 1 / 2| / (M + 3 / 2)) * ((n : ℝ)⁻¹ * (n : ℝ) ^ (-(p : ℝ) - 3 / 2))
        = ((|(m : ℝ) + 1 / 2| / (M + 3 / 2)) * (n : ℝ)⁻¹) *
            (L * (n : ℝ) ^ (-(p : ℝ) - 3 / 2)) := by ring
      _ ≤ (|(m : ℝ) + 1 / 2| / |(m : ℝ) + 1 / 2 - n|) * |halfIntCoeff p n| := by
          gcongr
  · have hratio : |(m : ℝ) + 1 / 2| / |(m : ℝ) + 1 / 2 - n| ≤
        (|(m : ℝ) + 1 / 2| * (4 * M + 2)) * (n : ℝ)⁻¹ := by
      have hden1_pos : 0 < (1 / (4 * M + 2)) * (n : ℝ) := by positivity
      calc
        |(m : ℝ) + 1 / 2| / |(m : ℝ) + 1 / 2 - n|
          ≤ |(m : ℝ) + 1 / 2| / ((1 / (4 * M + 2)) * (n : ℝ)) :=
            div_le_div_of_nonneg_left hnum_pos.le hden1_pos hden_low
        _ = (|(m : ℝ) + 1 / 2| * (4 * M + 2)) * (n : ℝ)⁻¹ := by
            field_simp [hn_pos.ne']
    calc
      (|(m : ℝ) + 1 / 2| / |(m : ℝ) + 1 / 2 - n|) * |halfIntCoeff p n|
        ≤ ((|(m : ℝ) + 1 / 2| * (4 * M + 2)) * (n : ℝ)⁻¹) *
            (K * (n : ℝ) ^ (-(p : ℝ) - 3 / 2)) := by gcongr
      _ = K * (|(m : ℝ) + 1 / 2| * (4 * M + 2)) *
            ((n : ℝ)⁻¹ * (n : ℝ) ^ (-(p : ℝ) - 3 / 2)) := by ring

private lemma exists_bounds_abs_halfIntCoeff_step_down {p : ℤ}
    (hp : ∃ L > 0, ∃ K > 0, ∀ n : ℕ, 1 ≤ n →
      L * (n : ℝ) ^ (-(p : ℝ) - 3 / 2) ≤ |halfIntCoeff p n| ∧
        |halfIntCoeff p n| ≤ K * (n : ℝ) ^ (-(p : ℝ) - 3 / 2)) :
    ∃ L > 0, ∃ K > 0, ∀ n : ℕ, 1 ≤ n →
      L * (n : ℝ) ^ (-((p - 1 : ℤ) : ℝ) - 3 / 2) ≤ |halfIntCoeff (p - 1) n| ∧
        |halfIntCoeff (p - 1) n| ≤ K * (n : ℝ) ^ (-((p - 1 : ℤ) : ℝ) - 3 / 2) := by
  obtain ⟨L, hL, K, hK, hbounds⟩ := hp
  let M : ℝ := (p.natAbs : ℝ)
  have hnum_pos : 0 < |(p : ℝ) + 1 / 2| := lt_of_lt_of_le (by norm_num) (half_int_abs_ge_half p)
  refine ⟨L * (1 / ((4 * M + 2) * |(p : ℝ) + 1 / 2|)), by positivity,
    K * ((M + 3 / 2) / |(p : ℝ) + 1 / 2|), by positivity, ?_⟩
  intro n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  obtain ⟨hden_low, hden_upp⟩ := half_int_abs_bounds p hn
  have hrec := halfIntCoeff_add_one (p - 1) n
  have hp_sub : p - 1 + 1 = p := by omega
  have hp_cast : ((p - 1 : ℤ) : ℝ) + 3 / 2 = (p : ℝ) + 1 / 2 := by
    push_cast
    ring
  rw [hp_sub, hp_cast] at hrec
  have hnum_ne : (p : ℝ) + 1 / 2 ≠ 0 := half_int_add_half_ne_zero p
  have hden_ne : (p : ℝ) + 1 / 2 - n ≠ 0 := half_int_sub_nat_ne_zero p n
  have hinv : halfIntCoeff (p - 1) n =
      (((p : ℝ) + 1 / 2 - n) / ((p : ℝ) + 1 / 2)) * halfIntCoeff p n := by
    rw [hrec, ← mul_assoc, div_mul_div_comm, mul_comm ((p : ℝ) + 1 / 2 - n) ((p : ℝ) + 1 / 2),
      div_self (mul_ne_zero hnum_ne hden_ne), one_mul]
  have hstep : |halfIntCoeff (p - 1) n| =
      (|(p : ℝ) + 1 / 2 - n| / |(p : ℝ) + 1 / 2|) * |halfIntCoeff p n| := by
    rw [hinv, abs_mul, abs_div]
  have hexp : (n : ℝ) ^ (-((p - 1 : ℤ) : ℝ) - 3 / 2) =
      (n : ℝ) * (n : ℝ) ^ (-(p : ℝ) - 3 / 2) := by
    conv_rhs => lhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]
    congr 1
    push_cast
    ring
  obtain ⟨hp_low, hp_upp⟩ := hbounds n hn
  rw [hstep, hexp]
  refine ⟨?_, ?_⟩
  · have hratio : (1 / ((4 * M + 2) * |(p : ℝ) + 1 / 2|)) * (n : ℝ) ≤
        |(p : ℝ) + 1 / 2 - n| / |(p : ℝ) + 1 / 2| := by
      have hmul_eq : (1 / ((4 * M + 2) * |(p : ℝ) + 1 / 2|)) * (n : ℝ) =
          ((1 / (4 * M + 2)) * (n : ℝ)) / |(p : ℝ) + 1 / 2| := by
        field_simp [hnum_pos.ne']
      rw [hmul_eq]
      exact div_le_div_of_nonneg_right hden_low hnum_pos.le
    calc
      L * (1 / ((4 * M + 2) * |(p : ℝ) + 1 / 2|)) * ((n : ℝ) * (n : ℝ) ^ (-(p : ℝ) - 3 / 2))
        = ((1 / ((4 * M + 2) * |(p : ℝ) + 1 / 2|)) * (n : ℝ)) *
            (L * (n : ℝ) ^ (-(p : ℝ) - 3 / 2)) := by ring
      _ ≤ (|(p : ℝ) + 1 / 2 - n| / |(p : ℝ) + 1 / 2|) * |halfIntCoeff p n| := by gcongr
  · have hratio : |(p : ℝ) + 1 / 2 - n| / |(p : ℝ) + 1 / 2| ≤
        ((M + 3 / 2) / |(p : ℝ) + 1 / 2|) * (n : ℝ) := by
      calc
        |(p : ℝ) + 1 / 2 - n| / |(p : ℝ) + 1 / 2|
          ≤ ((M + 3 / 2) * (n : ℝ)) / |(p : ℝ) + 1 / 2| :=
            div_le_div_of_nonneg_right hden_upp hnum_pos.le
        _ = ((M + 3 / 2) / |(p : ℝ) + 1 / 2|) * (n : ℝ) := by ring
    calc
      (|(p : ℝ) + 1 / 2 - n| / |(p : ℝ) + 1 / 2|) * |halfIntCoeff p n|
        ≤ (((M + 3 / 2) / |(p : ℝ) + 1 / 2|) * (n : ℝ)) *
            (K * (n : ℝ) ^ (-(p : ℝ) - 3 / 2)) := by gcongr
      _ = K * ((M + 3 / 2) / |(p : ℝ) + 1 / 2|) *
            ((n : ℝ) * (n : ℝ) ^ (-(p : ℝ) - 3 / 2)) := by ring

/-- Exact asymptotic order $|c_p(n)| \asymp n^{-p - 3/2}$: for every integer $p$, there exist
positive constants $L, K > 0$ such that for all $n \ge 1$,
$L n^{-p - 3/2} \le |c_p(n)| \le K n^{-p - 3/2}$. -/
theorem exists_bounds_abs_halfIntCoeff (p : ℤ) :
    ∃ L > 0, ∃ K > 0, ∀ n : ℕ, 1 ≤ n →
      L * (n : ℝ) ^ (-(p : ℝ) - 3 / 2) ≤ |halfIntCoeff p n| ∧
        |halfIntCoeff p n| ≤ K * (n : ℝ) ^ (-(p : ℝ) - 3 / 2) := by
  have hup : ∀ k : ℕ, ∃ L > 0, ∃ K > 0, ∀ n : ℕ, 1 ≤ n →
      L * (n : ℝ) ^ (-((-1 + (k : ℤ) : ℤ) : ℝ) - 3 / 2) ≤ |halfIntCoeff (-1 + k) n| ∧
        |halfIntCoeff (-1 + k) n| ≤ K * (n : ℝ) ^ (-((-1 + (k : ℤ) : ℤ) : ℝ) - 3 / 2) := by
    intro k
    induction k with
    | zero => simpa using exists_bounds_abs_halfIntCoeff_neg_one
    | succ k ih =>
      have hk_eq : (-1 : ℤ) + ((k + 1 : ℕ) : ℤ) = (-1 + (k : ℤ)) + 1 := by omega
      rw [hk_eq]
      exact exists_bounds_abs_halfIntCoeff_step_up ih
  have hdown : ∀ k : ℕ, ∃ L > 0, ∃ K > 0, ∀ n : ℕ, 1 ≤ n →
      L * (n : ℝ) ^ (-((-1 - (k : ℤ) : ℤ) : ℝ) - 3 / 2) ≤ |halfIntCoeff (-1 - k) n| ∧
        |halfIntCoeff (-1 - k) n| ≤ K * (n : ℝ) ^ (-((-1 - (k : ℤ) : ℤ) : ℝ) - 3 / 2) := by
    intro k
    induction k with
    | zero => simpa using exists_bounds_abs_halfIntCoeff_neg_one
    | succ k ih =>
      have hk_eq : (-1 : ℤ) - ((k + 1 : ℕ) : ℤ) = (-1 - (k : ℤ)) - 1 := by omega
      rw [hk_eq]
      exact exists_bounds_abs_halfIntCoeff_step_down ih
  rcases le_or_gt (-1 : ℤ) p with hp | hp
  · lift p - (-1 : ℤ) to ℕ using (by omega) with k hk
    have hp_eq : p = -1 + (k : ℤ) := by omega
    rw [hp_eq]
    exact hup k
  · lift (-1 : ℤ) - p to ℕ using (by omega) with k hk
    have hp_eq : p = -1 - (k : ℤ) := by omega
    rw [hp_eq]
    exact hdown k

/-- Big-O estimate $c_p(n) = O(n^{-p - 3/2})$ as $n \to \infty$, for every $p \in \mathbb{Z}$. -/
theorem isBigO_halfIntCoeff (p : ℤ) :
    (fun n : ℕ ↦ halfIntCoeff p n) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(p : ℝ) - 3 / 2)) := by
  obtain ⟨_, _, K, hK, hbounds⟩ := exists_bounds_abs_halfIntCoeff p
  refine Asymptotics.isBigO_iff.2 ⟨K, Filter.eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact (hbounds n hn).2

/-- Explicit two-sided bounds on $\left|\binom{1/2}{n}\right|$ for every $n \ge 1$. -/
theorem abs_choose_half_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 * Real.sqrt Real.pi * (n : ℝ) ^ ((3 : ℝ) / 2)) ≤ |Ring.choose (1 / 2 : ℝ) n| ∧
      |Ring.choose (1 / 2 : ℝ) n| ≤
        1 / (2 * Real.sqrt Real.pi * ((n : ℝ) - 1 / 2) ^ ((3 : ℝ) / 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnhalf_pos : (0 : ℝ) < (n : ℝ) - 1 / 2 := by linarith
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have habs_eq : |Ring.choose (1 / 2 : ℝ) n| = |halfIntCoeff 0 n| := by
    rw [halfIntCoeff_def]
    simp only [Int.cast_zero, zero_add, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hstep : |halfIntCoeff 0 n| = (1 / (2 * ((n : ℝ) - 1 / 2))) * halfIntCoeff (-1) n := by
    have h := halfIntCoeff_add_one (-1) n
    norm_num at h
    rw [h, abs_mul, abs_of_pos (halfIntCoeff_neg_one_pos n)]
    have habs_den : |1 / 2 - (n : ℝ)| = (n : ℝ) - 1 / 2 := by
      rw [abs_sub_comm, abs_of_pos hnhalf_pos]
    rw [abs_div, habs_den, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    field_simp [hnhalf_pos.ne']
  rw [habs_eq, hstep]
  obtain ⟨hlow, hupp⟩ := halfIntCoeff_neg_one_bounds hn
  refine ⟨?_, ?_⟩
  · have hlower_step :
        1 / (2 * Real.sqrt Real.pi * ((n : ℝ) - 1 / 2) * Real.sqrt ((n : ℝ) + 1)) ≤
          (1 / (2 * ((n : ℝ) - 1 / 2))) * halfIntCoeff (-1) n := by
      calc
        1 / (2 * Real.sqrt Real.pi * ((n : ℝ) - 1 / 2) * Real.sqrt ((n : ℝ) + 1))
          = (1 / (2 * ((n : ℝ) - 1 / 2))) * (1 / Real.sqrt (((n : ℝ) + 1) * Real.pi)) := by
            rw [mul_comm ((n : ℝ) + 1) Real.pi, Real.sqrt_mul Real.pi_pos.le]
            field_simp [hnhalf_pos.ne', hpi_pos.ne',
              (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < (n : ℝ) + 1)).ne']
        _ ≤ (1 / (2 * ((n : ℝ) - 1 / 2))) * halfIntCoeff (-1) n := by gcongr
    have hpow_n : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hn_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hcmp : ((n : ℝ) - 1 / 2) * Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) * Real.sqrt (n : ℝ) := by
      refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
      rw [← sq, ← sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn_pos.le]
      nlinarith
    have hden_pos : 0 < 2 * Real.sqrt Real.pi * ((n : ℝ) - 1 / 2) * Real.sqrt ((n : ℝ) + 1) := by
      positivity
    refine le_trans ?_ hlower_step
    refine one_div_le_one_div_of_le hden_pos ?_
    rw [hpow_n]
    calc
      2 * Real.sqrt Real.pi * ((n : ℝ) - 1 / 2) * Real.sqrt ((n : ℝ) + 1)
        = (2 * Real.sqrt Real.pi) * (((n : ℝ) - 1 / 2) * Real.sqrt ((n : ℝ) + 1)) := by ring
      _ ≤ (2 * Real.sqrt Real.pi) * ((n : ℝ) * Real.sqrt (n : ℝ)) := by gcongr
      _ = 2 * Real.sqrt Real.pi * ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
  · have hupp_step :
        (1 / (2 * ((n : ℝ) - 1 / 2))) * halfIntCoeff (-1) n ≤
          1 / (2 * Real.sqrt Real.pi * ((n : ℝ) - 1 / 2) * Real.sqrt (n : ℝ)) := by
      calc
        (1 / (2 * ((n : ℝ) - 1 / 2))) * halfIntCoeff (-1) n
          ≤ (1 / (2 * ((n : ℝ) - 1 / 2))) * (1 / Real.sqrt ((n : ℝ) * Real.pi)) := by gcongr
        _ = 1 / (2 * Real.sqrt Real.pi * ((n : ℝ) - 1 / 2) * Real.sqrt (n : ℝ)) := by
            rw [mul_comm (n : ℝ) Real.pi, Real.sqrt_mul Real.pi_pos.le]
            field_simp [hnhalf_pos.ne', hpi_pos.ne', (Real.sqrt_pos.2 hn_pos).ne']
    have hpow_half : ((n : ℝ) - 1 / 2) ^ ((3 : ℝ) / 2) =
        ((n : ℝ) - 1 / 2) * Real.sqrt ((n : ℝ) - 1 / 2) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hnhalf_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hsqrt_le : Real.sqrt ((n : ℝ) - 1 / 2) ≤ Real.sqrt (n : ℝ) :=
      Real.sqrt_le_sqrt (by linarith)
    refine le_trans hupp_step ?_
    rw [hpow_half]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc
      2 * Real.sqrt Real.pi * (((n : ℝ) - 1 / 2) * Real.sqrt ((n : ℝ) - 1 / 2))
        = (2 * Real.sqrt Real.pi * ((n : ℝ) - 1 / 2)) * Real.sqrt ((n : ℝ) - 1 / 2) := by ring
      _ ≤ (2 * Real.sqrt Real.pi * ((n : ℝ) - 1 / 2)) * Real.sqrt (n : ℝ) := by gcongr
      _ = 2 * Real.sqrt Real.pi * ((n : ℝ) - 1 / 2) * Real.sqrt (n : ℝ) := by ring

/-! ### Power series expansion and singularity transfer -/

/-- Complex binomial series expansion of $(1 - y / \rho)^{p + 1/2}$ on $\|y\| < \rho$. -/
theorem hasSum_halfIntCoeff_pow {ρ : ℝ} (hρ : 0 < ρ) (p : ℤ) {y : ℂ} (hy : ‖y‖ < ρ) :
    HasSum (fun n : ℕ ↦ (halfIntCoeff p n : ℂ) * (ρ : ℂ) ^ (-(n : ℤ)) * y ^ n)
      ((1 - y / (ρ : ℂ)) ^ ((p : ℂ) + 1 / 2)) := by
  let z : ℂ := -(y / (ρ : ℂ))
  have hz_mem : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right]
    simpa [z, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_lt_one hρ] using hy
  have hsum := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero
    (a := (p : ℂ) + 1 / 2)).hasSum hz_mem
  have h1z : (1 + z) ^ ((p : ℂ) + 1 / 2) = (1 - y / (ρ : ℂ)) ^ ((p : ℂ) + 1 / 2) := by
    simp [z, sub_eq_add_neg]
  simp only [zero_add] at hsum
  rw [h1z] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [binomialSeries_apply, smul_eq_mul, halfIntCoeff_cast_complex, List.prod_ofFn,
    Finset.prod_const, Finset.card_fin]
  have hzn : z ^ n = (-1 : ℂ) ^ n * (ρ : ℂ) ^ (-(n : ℤ)) * y ^ n := by
    dsimp only [z]
    rw [← neg_one_mul, mul_pow, div_pow, div_eq_mul_inv, zpow_neg, zpow_natCast]
    ring
  rw [hzn]
  ring

/-- Real binomial series expansion of $(1 - y / \rho)^{p + 1/2}$ on $|y| < \rho$. -/
theorem hasSum_halfIntCoeff_pow_real {ρ : ℝ} (hρ : 0 < ρ) (p : ℤ) {y : ℝ} (hy : |y| < ρ) :
    HasSum (fun n : ℕ ↦ halfIntCoeff p n * ρ ^ (-(n : ℤ)) * y ^ n)
      ((1 - y / ρ) ^ ((p : ℝ) + 1 / 2)) := by
  let z : ℝ := -(y / ρ)
  have hz_mem : z ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right]
    simpa [z, Real.norm_eq_abs, abs_div, abs_of_pos hρ, div_lt_one hρ] using hy
  have hsum := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero
    (a := (p : ℝ) + 1 / 2)).hasSum hz_mem
  have h1z : (1 + z) ^ ((p : ℝ) + 1 / 2) = (1 - y / ρ) ^ ((p : ℝ) + 1 / 2) := by
    simp [z, sub_eq_add_neg]
  simp only [zero_add] at hsum
  rw [h1z] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [binomialSeries_apply, smul_eq_mul, halfIntCoeff_def, List.prod_ofFn, Finset.prod_const,
    Finset.card_fin]
  have hzn : z ^ n = (-1 : ℝ) ^ n * ρ ^ (-(n : ℤ)) * y ^ n := by
    dsimp only [z]
    rw [← neg_one_mul, mul_pow, div_pow, div_eq_mul_inv, zpow_neg, zpow_natCast]
    ring
  rw [hzn]
  ring

private lemma summable_norm_halfIntCoeff_pow {ρ : ℝ} (hρ : 0 < ρ) (p : ℤ) {y : ℂ}
    (hy : ‖y‖ < ρ) :
    Summable fun n : ℕ ↦ ‖(halfIntCoeff p n : ℂ) * (ρ : ℂ) ^ (-(n : ℤ)) * y ^ n‖ := by
  let z : ℂ := -(y / (ρ : ℂ))
  have hfps := Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (p : ℂ) + 1 / 2)
  have hz_mem : z ∈ Metric.eball (0 : ℂ) (binomialSeries ℂ ((p : ℂ) + 1 / 2)).radius := by
    refine Metric.eball_subset_eball hfps.r_le ?_
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right]
    simpa [z, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_lt_one hρ] using hy
  have hs := (binomialSeries ℂ ((p : ℂ) + 1 / 2)).summable_norm_apply hz_mem
  refine hs.congr fun n ↦ ?_
  rw [binomialSeries_apply, smul_eq_mul, halfIntCoeff_cast_complex, List.prod_ofFn,
    Finset.prod_const, Finset.card_fin]
  have hzn : z ^ n = (-1 : ℂ) ^ n * (ρ : ℂ) ^ (-(n : ℤ)) * y ^ n := by
    dsimp only [z]
    rw [← neg_one_mul, mul_pow, div_pow, div_eq_mul_inv, zpow_neg, zpow_natCast]
    ring
  rw [hzn]
  congr 1
  ring

private lemma eq_of_hasSum_pow_on_ball {ρ : ℝ} (hρ : 0 < ρ) {φ ψ : ℕ → ℂ} {Φ : ℂ → ℂ}
    (hφ : ∀ y ∈ Metric.ball (0 : ℂ) ρ, HasSum (fun n : ℕ ↦ φ n * y ^ n) (Φ y))
    (hψ : ∀ y ∈ Metric.ball (0 : ℂ) ρ, HasSum (fun n : ℕ ↦ ψ n * y ^ n) (Φ y)) :
    φ = ψ := by
  have hasFPS : ∀ {c : ℕ → ℂ},
      (∀ y ∈ Metric.ball (0 : ℂ) ρ, HasSum (fun n : ℕ ↦ c n * y ^ n) (Φ y)) →
      HasFPowerSeriesAt Φ (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    intro c hc
    let r₀ : NNReal := ⟨ρ / 2, by positivity⟩
    have hr₀_pos_real : (0 : ℝ) < r₀ := by change 0 < ρ / 2; positivity
    have hr₀_pos : (0 : ENNReal) < r₀ :=
      ENNReal.coe_pos.2 (NNReal.coe_pos.1 hr₀_pos_real)
    have hr₀_mem : ((r₀ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact half_lt_self hρ
    have hsum0 := hc ((r₀ : ℝ) : ℂ) hr₀_mem
    have hlim0 : Filter.Tendsto (fun n : ℕ ↦ ‖(FormalMultilinearSeries.ofScalars ℂ c) n‖ *
        (r₀ : ℝ) ^ n) Filter.atTop (𝓝 0) := by
      have ht := hsum0.summable.tendsto_atTop_zero.norm
      rw [norm_zero] at ht
      refine ht.congr fun n ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hrad : (r₀ : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius :=
      (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_tendsto hlim0
    refine ⟨r₀, hrad, hr₀_pos, fun {y} hy ↦ ?_⟩
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right] at hy
    have hy_ball : y ∈ Metric.ball (0 : ℂ) ρ := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hy.trans (half_lt_self hρ)
    rw [zero_add]
    refine (hc y hy_ball).congr_fun fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  exact FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    ((hasFPS hφ).eq_formalMultilinearSeries (hasFPS hψ))

private lemma exists_bound_mul_pow_of_hasSum_ball {R r : ℝ} (hR : 0 < R) (hRr : R < r)
    {v : ℕ → ℂ} {V : ℂ → ℂ}
    (hv : ∀ y ∈ Metric.ball (0 : ℂ) r, HasSum (fun j : ℕ ↦ v j * y ^ j) (V y)) :
    ∃ C > 0, ∀ j : ℕ, ‖v j‖ * R ^ j ≤ C := by
  have hR_ball : (R : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hR.le]
    exact hRr
  have hVR : Filter.Tendsto (fun j : ℕ ↦ v j * (R : ℂ) ^ j) Filter.atTop (𝓝 0) :=
    (hv (R : ℂ) hR_ball).summable.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hVR 1 zero_lt_one
  refine ⟨1 + ∑ j ∈ Finset.range N, ‖v j * (R : ℂ) ^ j‖, ?_, ?_⟩
  · have hnn : 0 ≤ ∑ j ∈ Finset.range N, ‖v j * (R : ℂ) ^ j‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  · intro j
    have hnorm : ‖v j‖ * R ^ j = ‖v j * (R : ℂ) ^ j‖ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
    rw [hnorm]
    by_cases hj : j < N
    · have hle : ‖v j * (R : ℂ) ^ j‖ ≤ ∑ k ∈ Finset.range N, ‖v k * (R : ℂ) ^ k‖ :=
        Finset.single_le_sum (f := fun k ↦ ‖v k * (R : ℂ) ^ k‖)
          (fun k _ ↦ norm_nonneg _) (Finset.mem_range.2 hj)
      linarith
    · have hjN : N ≤ j := Nat.le_of_not_lt hj
      have hlt : ‖v j * (R : ℂ) ^ j‖ < 1 := by simpa [dist_zero_right] using hN j hjN
      have hnn : 0 ≤ ∑ k ∈ Finset.range N, ‖v k * (R : ℂ) ^ k‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith

private lemma singularity_transfer_sum_isBigO {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (p : ℤ)
    {v : ℕ → ℂ} {V : ℂ → ℂ}
    (hv : ∀ y ∈ Metric.ball (0 : ℂ) r, HasSum (fun j : ℕ ↦ v j * y ^ j) (V y)) :
    (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1),
        v j * (halfIntCoeff (p + 1) (n - j) : ℂ) * (ρ : ℂ) ^ j)
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(p : ℝ) - 5 / 2)) := by
  let R : ℝ := (ρ + r) / 2
  have hρR : ρ < R := by dsimp [R]; linarith
  have hRr : R < r := by dsimp [R]; linarith
  have hR_pos : 0 < R := hρ.trans hρR
  let q : ℝ := ρ / R
  have hq_pos : 0 < q := div_pos hρ hR_pos
  have hq_lt : q < 1 := (div_lt_one hR_pos).2 hρR
  obtain ⟨C, hC_pos, hC⟩ := exists_bound_mul_pow_of_hasSum_ball hR_pos hRr hv
  have hq_bound : ∀ j : ℕ, ‖v j * (ρ : ℂ) ^ j‖ ≤ C * q ^ j := by
    intro j
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    have hq_eq : ρ ^ j = R ^ j * q ^ j := by
      dsimp only [q]
      rw [← mul_pow, mul_div_cancel₀ _ hR_pos.ne']
    rw [hq_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC j) (pow_nonneg hq_pos.le j)
  obtain ⟨_, _, K, hK_pos, hK⟩ := exists_bounds_abs_halfIntCoeff (p + 1)
  have hexp_eq : -((p + 1 : ℤ) : ℝ) - 3 / 2 = -(p : ℝ) - 5 / 2 := by
    push_cast
    ring
  let s : ℝ := -(p : ℝ) - 5 / 2
  let M : ℝ := max 1 ((2 : ℝ) ^ (-s))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_half : ∀ {m n : ℕ}, 1 ≤ m → m ≤ n → n ≤ 2 * m →
      (m : ℝ) ^ s ≤ M * (n : ℝ) ^ s := by
    intro m n hm hmn hn2m
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    rcases le_or_gt s 0 with hs | hs
    · have hhalf : (n : ℝ) / 2 ≤ (m : ℝ) := by
        have : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hn2m
        linarith
      have hrpow : (m : ℝ) ^ s ≤ ((n : ℝ) / 2) ^ s :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hhalf hs
      have hsplit : ((n : ℝ) / 2) ^ s = (2 : ℝ) ^ (-s) * (n : ℝ) ^ s := by
        rw [Real.div_rpow hn_pos.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
      have hle : (2 : ℝ) ^ (-s) ≤ M := le_max_right _ _
      calc
        (m : ℝ) ^ s ≤ (2 : ℝ) ^ (-s) * (n : ℝ) ^ s := hrpow.trans_eq hsplit
        _ ≤ M * (n : ℝ) ^ s := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hn_pos.le _)
    · have hrpow : (m : ℝ) ^ s ≤ (n : ℝ) ^ s :=
        Real.rpow_le_rpow hm_pos.le (by exact_mod_cast hmn) hs.le
      have h1M : (1 : ℝ) ≤ M := le_max_left _ _
      calc
        (m : ℝ) ^ s ≤ 1 * (n : ℝ) ^ s := by simpa using hrpow
        _ ≤ M * (n : ℝ) ^ s := mul_le_mul_of_nonneg_right h1M (Real.rpow_nonneg hn_pos.le _)
  let c₁ : ℝ := (C * K * M) / (1 - q)
  let K' : ℝ := max 1 K
  have hK'_pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK'_bound : ∀ {m n : ℕ}, 1 ≤ n → m ≤ n →
      |halfIntCoeff (p + 1) m| ≤ K' * (n : ℝ) ^ |s| := by
    intro m n hn hmn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [halfIntCoeff_zero, abs_one]
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ |s| := Real.one_le_rpow hn1 (abs_nonneg s)
      have hK1 : (1 : ℝ) ≤ K' := le_max_left _ _
      nlinarith
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hm1r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      have hm_le_n : (m : ℝ) ≤ n := by exact_mod_cast hmn
      have h1 := (hK m hm1).2
      rw [hexp_eq] at h1
      have hr1 : (m : ℝ) ^ s ≤ (m : ℝ) ^ |s| :=
        Real.rpow_le_rpow_of_exponent_le hm1r (le_abs_self s)
      have hr2 : (m : ℝ) ^ |s| ≤ (n : ℝ) ^ |s| :=
        Real.rpow_le_rpow (by positivity) hm_le_n (abs_nonneg s)
      have hKK' : K ≤ K' := le_max_right _ _
      calc
        |halfIntCoeff (p + 1) m| ≤ K * (m : ℝ) ^ s := h1
        _ ≤ K * (n : ℝ) ^ |s| := mul_le_mul_of_nonneg_left (hr1.trans hr2) hK_pos.le
        _ ≤ K' * (n : ℝ) ^ |s| :=
            mul_le_mul_of_nonneg_right hKK' (Real.rpow_nonneg (by positivity) _)
  let r₀ : ℝ := Real.sqrt q
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.2 hq_pos
  have hr₀_lt : r₀ < 1 := (Real.sqrt_lt' zero_lt_one).2 (by simpa using hq_lt)
  let B : ℕ := Nat.ceil (1 + |s| - s)
  have hB_ge : 1 + |s| - s ≤ (B : ℝ) := Nat.le_ceil _
  have hB_lim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ B * r₀ ^ n) Filter.atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one B hr₀_pos.le hr₀_lt
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hB_lim 1 zero_lt_one
  let D : ℝ := 1 + ∑ n ∈ Finset.range N₂, (n : ℝ) ^ B * r₀ ^ n
  have hD_pos : 0 < D := by
    have hnn : 0 ≤ ∑ n ∈ Finset.range N₂, (n : ℝ) ^ B * r₀ ^ n :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hD : ∀ n : ℕ, (n : ℝ) ^ B * r₀ ^ n ≤ D := by
    intro n
    by_cases hn : n < N₂
    · have hle : (n : ℝ) ^ B * r₀ ^ n ≤ ∑ k ∈ Finset.range N₂, (k : ℝ) ^ B * r₀ ^ k :=
        Finset.single_le_sum (f := fun k : ℕ ↦ (k : ℝ) ^ B * r₀ ^ k)
          (fun k _ ↦ by positivity) (Finset.mem_range.2 hn)
      linarith
    · have hnN : N₂ ≤ n := Nat.le_of_not_lt hn
      have hlt : |(n : ℝ) ^ B * r₀ ^ n| < 1 := by simpa [dist_zero_right] using hN₂ n hnN
      have hnn : (n : ℝ) ^ B * r₀ ^ n < 1 := (abs_lt.1 hlt).2
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N₂, (k : ℝ) ^ B * r₀ ^ k :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
  let c₂ : ℝ := (2 * C * K' * r₀⁻¹) * D
  refine Asymptotics.isBigO_iff.2 ⟨c₁ + c₂, Filter.eventually_atTop.2 ⟨2, fun n hn ↦ ?_⟩⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le s)]
  have hsplit :
      ∑ j ∈ Finset.range (n + 1), v j * (halfIntCoeff (p + 1) (n - j) : ℂ) * (ρ : ℂ) ^ j =
        (∑ j ∈ Finset.range (n / 2 + 1),
          v j * (halfIntCoeff (p + 1) (n - j) : ℂ) * (ρ : ℂ) ^ j) +
        (∑ j ∈ Finset.Ico (n / 2 + 1) (n + 1),
          v j * (halfIntCoeff (p + 1) (n - j) : ℂ) * (ρ : ℂ) ^ j) := by
    have hle : n / 2 + 1 ≤ n + 1 := by omega
    rw [← Finset.sum_range_add_sum_Ico _ hle]
  have hpart1 :
      ‖∑ j ∈ Finset.range (n / 2 + 1),
          v j * (halfIntCoeff (p + 1) (n - j) : ℂ) * (ρ : ℂ) ^ j‖ ≤
        c₁ * (n : ℝ) ^ s := by
    have hterm : ∀ j ∈ Finset.range (n / 2 + 1),
        ‖v j * (halfIntCoeff (p + 1) (n - j) : ℂ) * (ρ : ℂ) ^ j‖ ≤
          (C * K * M * (n : ℝ) ^ s) * q ^ j := by
      intro j hj
      have hj_le : j ≤ n / 2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hm1 : 1 ≤ n - j := by omega
      have hmn : n - j ≤ n := Nat.sub_le n j
      have hn2m : n ≤ 2 * (n - j) := by omega
      have hnorm : ‖v j * (halfIntCoeff (p + 1) (n - j) : ℂ) * (ρ : ℂ) ^ j‖ =
          ‖v j * (ρ : ℂ) ^ j‖ * |halfIntCoeff (p + 1) (n - j)| := by
        rw [mul_right_comm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hhalf : |halfIntCoeff (p + 1) (n - j)| ≤ K * M * (n : ℝ) ^ s := by
        have hk := (hK (n - j) hm1).2
        rw [hexp_eq] at hk
        have hm := hM_half hm1 hmn hn2m
        calc
          |halfIntCoeff (p + 1) (n - j)| ≤ K * ((n - j : ℕ) : ℝ) ^ s := hk
          _ ≤ K * (M * (n : ℝ) ^ s) := mul_le_mul_of_nonneg_left hm hK_pos.le
          _ = K * M * (n : ℝ) ^ s := by ring
      calc
        ‖v j * (halfIntCoeff (p + 1) (n - j) : ℂ) * (ρ : ℂ) ^ j‖
          = ‖v j * (ρ : ℂ) ^ j‖ * |halfIntCoeff (p + 1) (n - j)| := hnorm
        _ ≤ (C * q ^ j) * (K * M * (n : ℝ) ^ s) :=
            mul_le_mul (hq_bound j) hhalf (abs_nonneg _)
              (mul_nonneg hC_pos.le (pow_nonneg hq_pos.le _))
        _ = (C * K * M * (n : ℝ) ^ s) * q ^ j := by ring
    have hsum_le :
        ‖∑ j ∈ Finset.range (n / 2 + 1),
            v j * (halfIntCoeff (p + 1) (n - j) : ℂ) * (ρ : ℂ) ^ j‖ ≤
          ∑ j ∈ Finset.range (n / 2 + 1), (C * K * M * (n : ℝ) ^ s) * q ^ j :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    have hgeom : ∑ j ∈ Finset.range (n / 2 + 1), q ^ j ≤ 1 / (1 - q) := by
      rw [geom_sum_eq hq_lt.ne]
      have h1q : 0 < 1 - q := sub_pos.2 hq_lt
      have hnum : 1 - q ^ (n / 2 + 1) ≤ 1 := by linarith [pow_nonneg hq_pos.le (n / 2 + 1)]
      calc
        (q ^ (n / 2 + 1) - 1) / (q - 1) = (1 - q ^ (n / 2 + 1)) / (1 - q) := by
          field_simp [h1q.ne', sub_ne_zero.2 hq_lt.ne]
          ring
        _ ≤ 1 / (1 - q) := div_le_div_of_nonneg_right hnum h1q.le
    calc
      ‖∑ j ∈ Finset.range (n / 2 + 1),
          v j * (halfIntCoeff (p + 1) (n - j) : ℂ) * (ρ : ℂ) ^ j‖
        ≤ (C * K * M * (n : ℝ) ^ s) * ∑ j ∈ Finset.range (n / 2 + 1), q ^ j := by
            simpa [Finset.mul_sum] using hsum_le
      _ ≤ (C * K * M * (n : ℝ) ^ s) * (1 / (1 - q)) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = c₁ * (n : ℝ) ^ s := by dsimp [c₁]; ring
  have hpart2 :
      ‖∑ j ∈ Finset.Ico (n / 2 + 1) (n + 1),
          v j * (halfIntCoeff (p + 1) (n - j) : ℂ) * (ρ : ℂ) ^ j‖ ≤
        c₂ * (n : ℝ) ^ s := by
    have hterm : ∀ j ∈ Finset.Ico (n / 2 + 1) (n + 1),
        ‖v j * (halfIntCoeff (p + 1) (n - j) : ℂ) * (ρ : ℂ) ^ j‖ ≤
          C * K' * q ^ (n / 2) * (n : ℝ) ^ |s| := by
      intro j hj
      have hj_lo : n / 2 + 1 ≤ j := (Finset.mem_Ico.1 hj).1
      have hj_hi : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hj).2
      have hnorm : ‖v j * (halfIntCoeff (p + 1) (n - j) : ℂ) * (ρ : ℂ) ^ j‖ =
          ‖v j * (ρ : ℂ) ^ j‖ * |halfIntCoeff (p + 1) (n - j)| := by
        rw [mul_right_comm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hqj : q ^ j ≤ q ^ (n / 2) :=
        pow_le_pow_of_le_one hq_pos.le hq_lt.le (by omega)
      have hvj : ‖v j * (ρ : ℂ) ^ j‖ ≤ C * q ^ (n / 2) :=
        (hq_bound j).trans (mul_le_mul_of_nonneg_left hqj hC_pos.le)
      have hcj : |halfIntCoeff (p + 1) (n - j)| ≤ K' * (n : ℝ) ^ |s| :=
        hK'_bound hn1 (Nat.sub_le n j)
      calc
        ‖v j * (halfIntCoeff (p + 1) (n - j) : ℂ) * (ρ : ℂ) ^ j‖
          = ‖v j * (ρ : ℂ) ^ j‖ * |halfIntCoeff (p + 1) (n - j)| := hnorm
        _ ≤ (C * q ^ (n / 2)) * (K' * (n : ℝ) ^ |s|) :=
            mul_le_mul hvj hcj (abs_nonneg _) (mul_nonneg hC_pos.le (pow_nonneg hq_pos.le _))
        _ = C * K' * q ^ (n / 2) * (n : ℝ) ^ |s| := by ring
    have hcard : ((Finset.Ico (n / 2 + 1) (n + 1)).card : ℝ) ≤ 2 * (n : ℝ) := by
      have hle : (Finset.Ico (n / 2 + 1) (n + 1)).card ≤ 2 * n := by
        rw [Nat.card_Ico]
        omega
      exact_mod_cast hle
    have hsum_le :
        ‖∑ j ∈ Finset.Ico (n / 2 + 1) (n + 1),
            v j * (halfIntCoeff (p + 1) (n - j) : ℂ) * (ρ : ℂ) ^ j‖ ≤
          (2 * (n : ℝ)) * (C * K' * q ^ (n / 2) * (n : ℝ) ^ |s|) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    have hq_r0 : q ^ (n / 2) ≤ r₀⁻¹ * r₀ ^ n := by
      have hsq : q = r₀ ^ 2 := by dsimp [r₀]; rw [Real.sq_sqrt hq_pos.le]
      have hexp : q ^ (n / 2) = r₀ ^ (2 * (n / 2)) := by
        rw [hsq, ← pow_mul]
      have hpow : r₀ ^ (2 * (n / 2)) ≤ r₀ ^ (n - 1) :=
        pow_le_pow_of_le_one hr₀_pos.le hr₀_lt.le (by omega)
      have hsplit_r0 : r₀ ^ n = r₀ * r₀ ^ (n - 1) := by
        conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
      have hr0_inv : r₀ ^ (n - 1) = r₀⁻¹ * r₀ ^ n := by
        rw [hsplit_r0, ← mul_assoc, inv_mul_cancel₀ hr₀_pos.ne', one_mul]
      rw [hexp, ← hr0_inv]
      exact hpow
    have hpow_B : (n : ℝ) ^ (1 + |s| - s) ≤ (n : ℝ) ^ B := by
      have h1 : (n : ℝ) ^ (1 + |s| - s) ≤ (n : ℝ) ^ (B : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn1r hB_ge
      rwa [Real.rpow_natCast] at h1
    have hns : (n : ℝ) * (n : ℝ) ^ |s| = (n : ℝ) ^ (1 + |s| - s) * (n : ℝ) ^ s := by
      conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      congr 1
      ring
    calc
      ‖∑ j ∈ Finset.Ico (n / 2 + 1) (n + 1),
          v j * (halfIntCoeff (p + 1) (n - j) : ℂ) * (ρ : ℂ) ^ j‖
        ≤ (2 * C * K') * ((n : ℝ) * (n : ℝ) ^ |s|) * q ^ (n / 2) :=
            hsum_le.trans_eq (by ring)
      _ = (2 * C * K') * ((n : ℝ) ^ (1 + |s| - s) * q ^ (n / 2)) * (n : ℝ) ^ s := by
            rw [hns]; ring
      _ ≤ (2 * C * K') * ((n : ℝ) ^ B * (r₀⁻¹ * r₀ ^ n)) * (n : ℝ) ^ s := by
            gcongr
      _ = (2 * C * K' * r₀⁻¹) * ((n : ℝ) ^ B * r₀ ^ n) * (n : ℝ) ^ s := by ring
      _ ≤ (2 * C * K' * r₀⁻¹) * D * (n : ℝ) ^ s := by gcongr; exact hD n
      _ = c₂ * (n : ℝ) ^ s := rfl
  rw [hsplit]
  exact (norm_add_le _ _).trans (by linarith [hpart1, hpart2])

/-- Singularity transfer for complex power series coefficients of
$\Phi(y) = F(y) (1 - y / \rho)^{p + 1/2}$ where $F$ is complex-differentiable on a disk of
radius $r > \rho > 0$. -/
theorem singularity_transfer_complex {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (p : ℤ)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 r)) {φ : ℕ → ℂ}
    (hφ : ∀ y ∈ Metric.ball (0 : ℂ) ρ,
      HasSum (fun n : ℕ ↦ φ n * y ^ n) (F y * (1 - y / (ρ : ℂ)) ^ ((p : ℂ) + 1 / 2))) :
    (fun n : ℕ ↦ φ n - F (ρ : ℂ) * (halfIntCoeff p n : ℂ) * (ρ : ℂ) ^ (-(n : ℤ)))
      =O[Filter.atTop] (fun n : ℕ ↦ ρ ^ (-(n : ℤ)) * (n : ℝ) ^ (-(p : ℝ) - 5 / 2)) := by
  have hF_ana : AnalyticOnNhd ℂ F (Metric.ball 0 r) := hF.analyticOnNhd Metric.isOpen_ball
  let V : ℂ → ℂ := dslope F (ρ : ℂ)
  have hV_ana : AnalyticOnNhd ℂ V (Metric.ball 0 r) := hF_ana.dslope (ρ : ℂ)
  have hV_diff : DifferentiableOn ℂ V (Metric.ball 0 r) := hV_ana.differentiableOn
  let v : ℕ → ℂ := fun j ↦ (j.factorial : ℂ)⁻¹ * iteratedDeriv j V 0
  have hv_sum : ∀ y ∈ Metric.ball (0 : ℂ) r, HasSum (fun j : ℕ ↦ v j * y ^ j) (V y) := by
    intro y hy
    have htay := Complex.hasSum_taylorSeries_on_ball hV_diff hy
    refine htay.congr_fun fun j ↦ ?_
    simp only [v, smul_eq_mul]
    ring
  let R : ℝ := (ρ + r) / 2
  have hρR : ρ < R := by dsimp [R]; linarith
  have hRr : R < r := by dsimp [R]; linarith
  have hR_pos : 0 < R := hρ.trans hρR
  obtain ⟨C, _, hC⟩ := exists_bound_mul_pow_of_hasSum_ball hR_pos hRr hv_sum
  let ψ : ℕ → ℂ := fun n ↦
    F (ρ : ℂ) * (halfIntCoeff p n : ℂ) * (ρ : ℂ) ^ (-(n : ℤ)) -
      (ρ : ℂ) * (ρ : ℂ) ^ (-(n : ℤ)) *
        ∑ j ∈ Finset.range (n + 1), v j * (halfIntCoeff (p + 1) (n - j) : ℂ) * (ρ : ℂ) ^ j
  have hψ : ∀ y ∈ Metric.ball (0 : ℂ) ρ,
      HasSum (fun n : ℕ ↦ ψ n * y ^ n) (F y * (1 - y / (ρ : ℂ)) ^ ((p : ℂ) + 1 / 2)) := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hy_r : y ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hy.trans hρr
    have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
    have h1y_ne : 1 - y / (ρ : ℂ) ≠ 0 := by
      intro h0
      have hdiv : y / (ρ : ℂ) = 1 := sub_eq_zero.1 h0 |>.symm
      have hnorm : ‖y‖ / ρ = 1 := by
        simpa [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le] using congrArg norm hdiv
      have : ‖y‖ = ρ := (div_eq_one_iff_eq hρ.ne').1 hnorm
      linarith
    have hcpow_step :
        (1 - y / (ρ : ℂ)) * (1 - y / (ρ : ℂ)) ^ ((p : ℂ) + 1 / 2) =
          (1 - y / (ρ : ℂ)) ^ (((p + 1 : ℤ) : ℂ) + 1 / 2) := by
      have hexp : ((p + 1 : ℤ) : ℂ) + 1 / 2 = 1 + ((p : ℂ) + 1 / 2) := by
        push_cast
        ring
      rw [hexp, Complex.cpow_add 1 ((p : ℂ) + 1 / 2) h1y_ne, Complex.cpow_one]
    have hF_eq :
        F y * (1 - y / (ρ : ℂ)) ^ ((p : ℂ) + 1 / 2) =
          F (ρ : ℂ) * (1 - y / (ρ : ℂ)) ^ ((p : ℂ) + 1 / 2) -
            (ρ : ℂ) * (V y * (1 - y / (ρ : ℂ)) ^ (((p + 1 : ℤ) : ℂ) + 1 / 2)) := by
      have hdslope : (y - (ρ : ℂ)) * V y = F y - F (ρ : ℂ) := by
        simpa [V, smul_eq_mul] using sub_smul_dslope F (ρ : ℂ) y
      have hyρ : y - (ρ : ℂ) = -(ρ : ℂ) * (1 - y / (ρ : ℂ)) := by
        field_simp [hρ_ne]
        ring
      have hFy : F y = F (ρ : ℂ) - (ρ : ℂ) * (V y * (1 - y / (ρ : ℂ))) := by
        rw [hyρ] at hdslope
        linear_combination -hdslope
      calc
        F y * (1 - y / (ρ : ℂ)) ^ ((p : ℂ) + 1 / 2)
          = F (ρ : ℂ) * (1 - y / (ρ : ℂ)) ^ ((p : ℂ) + 1 / 2) -
              (ρ : ℂ) * (V y * ((1 - y / (ρ : ℂ)) *
                (1 - y / (ρ : ℂ)) ^ ((p : ℂ) + 1 / 2))) := by
            rw [hFy]
            ring
        _ = F (ρ : ℂ) * (1 - y / (ρ : ℂ)) ^ ((p : ℂ) + 1 / 2) -
              (ρ : ℂ) * (V y * (1 - y / (ρ : ℂ)) ^ (((p + 1 : ℤ) : ℂ) + 1 / 2)) := by
            rw [hcpow_step]
    have hs_v_norm : Summable fun j : ℕ ↦ ‖v j * y ^ j‖ := by
      have hlt : ‖y‖ / R < 1 := (div_lt_one hR_pos).2 (hy.trans hρR)
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
        ((summable_geometric_of_lt_one (by positivity) hlt).mul_left C)
      rw [norm_mul, norm_pow]
      have hdiv : ‖y‖ ^ j = R ^ j * (‖y‖ / R) ^ j := by
        rw [← mul_pow, mul_div_cancel₀ _ hR_pos.ne']
      rw [hdiv, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hC j) (pow_nonneg (by positivity) j)
    have hs_c_norm :
        Summable fun m : ℕ ↦ ‖(halfIntCoeff (p + 1) m : ℂ) * (ρ : ℂ) ^ (-(m : ℤ)) * y ^ m‖ :=
      summable_norm_halfIntCoeff_pow hρ (p + 1) hy
    have hprod := hasSum_sum_range_mul_of_summable_norm hs_v_norm hs_c_norm
    rw [(hv_sum y hy_r).tsum_eq, (hasSum_halfIntCoeff_pow hρ (p + 1) hy).tsum_eq] at hprod
    have hfirst := (hasSum_halfIntCoeff_pow hρ p hy).const_smul (F (ρ : ℂ))
    have hsecond := hprod.const_smul (ρ : ℂ)
    have hsub := hfirst.sub hsecond
    simp only [smul_eq_mul] at hsub
    rw [← hF_eq] at hsub
    refine hsub.congr_fun fun n ↦ ?_
    dsimp only [ψ]
    have hsum_eq :
        ∑ j ∈ Finset.range (n + 1),
            (v j * y ^ j) *
              ((halfIntCoeff (p + 1) (n - j) : ℂ) * (ρ : ℂ) ^ (-((n - j : ℕ) : ℤ)) *
                y ^ (n - j)) =
          ((ρ : ℂ) ^ (-(n : ℤ)) *
            ∑ j ∈ Finset.range (n + 1),
              v j * (halfIntCoeff (p + 1) (n - j) : ℂ) * (ρ : ℂ) ^ j) * y ^ n := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hy_pow : y ^ j * y ^ (n - j) = y ^ n := by
        rw [← pow_add, Nat.add_sub_of_le hj_le]
      have hρ_pow : (ρ : ℂ) ^ (-((n - j : ℕ) : ℤ)) = (ρ : ℂ) ^ (-(n : ℤ)) * (ρ : ℂ) ^ j := by
        rw [Int.ofNat_sub hj_le]
        have hexp : -((n : ℤ) - (j : ℤ)) = -(n : ℤ) + (j : ℤ) := by omega
        rw [hexp, zpow_add₀ hρ_ne, zpow_natCast]
      calc
        (v j * y ^ j) *
            ((halfIntCoeff (p + 1) (n - j) : ℂ) * (ρ : ℂ) ^ (-((n - j : ℕ) : ℤ)) *
              y ^ (n - j))
          = v j * (halfIntCoeff (p + 1) (n - j) : ℂ) *
              (ρ : ℂ) ^ (-((n - j : ℕ) : ℤ)) * (y ^ j * y ^ (n - j)) := by ring
        _ = v j * (halfIntCoeff (p + 1) (n - j) : ℂ) *
              ((ρ : ℂ) ^ (-(n : ℤ)) * (ρ : ℂ) ^ j) * y ^ n := by rw [hy_pow, hρ_pow]
        _ = (ρ : ℂ) ^ (-(n : ℤ)) *
              (v j * (halfIntCoeff (p + 1) (n - j) : ℂ) * (ρ : ℂ) ^ j) * y ^ n := by ring
    rw [hsum_eq]
    ring
  have hcoeff_eq : φ = ψ := eq_of_hasSum_pow_on_ball hρ hφ hψ
  have hS := singularity_transfer_sum_isBigO hρ hρr p hv_sum
  obtain ⟨K₀, hK₀⟩ := Asymptotics.isBigO_iff.1 hS
  refine Asymptotics.isBigO_iff.2 ⟨ρ * K₀, ?_⟩
  filter_upwards [hK₀] with n hn
  have hφn : φ n - F (ρ : ℂ) * (halfIntCoeff p n : ℂ) * (ρ : ℂ) ^ (-(n : ℤ)) =
      -(ρ : ℂ) * (ρ : ℂ) ^ (-(n : ℤ)) *
        ∑ j ∈ Finset.range (n + 1),
          v j * (halfIntCoeff (p + 1) (n - j) : ℂ) * (ρ : ℂ) ^ j := by
    have := congrFun hcoeff_eq n
    dsimp [ψ] at this
    rw [this]
    ring
  rw [hφn, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hρ.le,
    norm_zpow, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hrhs_nn : 0 ≤ ρ ^ (-(n : ℤ)) * (n : ℝ) ^ (-(p : ℝ) - 5 / 2) :=
    mul_nonneg (zpow_nonneg hρ.le _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [Real.norm_of_nonneg hrhs_nn]
  calc
    ρ * ρ ^ (-(n : ℤ)) *
        ‖∑ j ∈ Finset.range (n + 1),
          v j * (halfIntCoeff (p + 1) (n - j) : ℂ) * (ρ : ℂ) ^ j‖
      ≤ ρ * ρ ^ (-(n : ℤ)) * (K₀ * ‖(n : ℝ) ^ (-(p : ℝ) - 5 / 2)‖) := by
          gcongr
    _ = (ρ * K₀) * (ρ ^ (-(n : ℤ)) * (n : ℝ) ^ (-(p : ℝ) - 5 / 2)) := by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
          ring

/-- Singularity transfer for real power series coefficients of
$\Phi(y) = F(y) (1 - y / \rho)^{p + 1/2}$ where $F$ is complex-differentiable on a disk of
radius $r > \rho > 0$ and $F(\rho) \in \mathbb{R}$. -/
theorem singularity_transfer_real {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (p : ℤ)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 r))
    (hFρ : (F (ρ : ℂ)).im = 0) {φ : ℕ → ℝ}
    (hφ : ∀ y ∈ Metric.ball (0 : ℂ) ρ,
      HasSum (fun n : ℕ ↦ (φ n : ℂ) * y ^ n) (F y * (1 - y / (ρ : ℂ)) ^ ((p : ℂ) + 1 / 2))) :
    (fun n : ℕ ↦ φ n - (F (ρ : ℂ)).re * halfIntCoeff p n * ρ ^ (-(n : ℤ)))
      =O[Filter.atTop] (fun n : ℕ ↦ ρ ^ (-(n : ℤ)) * (n : ℝ) ^ (-(p : ℝ) - 5 / 2)) := by
  have hc := singularity_transfer_complex hρ hρr p hF hφ
  have hF_eq : F (ρ : ℂ) = ((F (ρ : ℂ)).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simp [hFρ]
  obtain ⟨K, hK⟩ := Asymptotics.isBigO_iff.1 hc
  refine Asymptotics.isBigO_iff.2 ⟨K, ?_⟩
  filter_upwards [hK] with n hn
  have hcast :
      ((φ n - (F (ρ : ℂ)).re * halfIntCoeff p n * ρ ^ (-(n : ℤ)) : ℝ) : ℂ) =
        (φ n : ℂ) - F (ρ : ℂ) * (halfIntCoeff p n : ℂ) * (ρ : ℂ) ^ (-(n : ℤ)) := by
    nth_rw 2 [hF_eq]
    push_cast
    rfl
  rw [← Complex.norm_real, hcast]
  exact hn

/-- Asymptotic coefficient bound $O(\rho^{-n} n^{-3/2})$ for complex power series of the form
$F(y) (1 - y / \rho)^{1/2}$ with $F$ complex-differentiable on a disk of radius $r > \rho > 0$. -/
theorem isBigO_coeff_sqrt_one_sub_complex {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 r)) {φ : ℕ → ℂ}
    (hφ : ∀ y ∈ Metric.ball (0 : ℂ) ρ,
      HasSum (fun n : ℕ ↦ φ n * y ^ n) (F y * (1 - y / (ρ : ℂ)) ^ (1 / 2 : ℂ))) :
    φ =O[Filter.atTop] (fun n : ℕ ↦ ρ ^ (-(n : ℤ)) * (n : ℝ) ^ (-(3 : ℝ) / 2)) := by
  have hφ0 : ∀ y ∈ Metric.ball (0 : ℂ) ρ,
      HasSum (fun n : ℕ ↦ φ n * y ^ n) (F y * (1 - y / (ρ : ℂ)) ^ (((0 : ℤ) : ℂ) + 1 / 2)) := by
    simpa only [Int.cast_zero, zero_add] using hφ
  have hrem := singularity_transfer_complex hρ hρr 0 hF hφ0
  have hrem' :
      (fun n : ℕ ↦ φ n - F (ρ : ℂ) * (halfIntCoeff 0 n : ℂ) * (ρ : ℂ) ^ (-(n : ℤ)))
        =O[Filter.atTop] (fun n : ℕ ↦ ρ ^ (-(n : ℤ)) * (n : ℝ) ^ (-(3 : ℝ) / 2)) := by
    refine hrem.trans (Asymptotics.isBigO_iff.2 ⟨1, Filter.eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩⟩)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [one_mul, Real.norm_of_nonneg (mul_nonneg (zpow_nonneg hρ.le _)
        (Real.rpow_nonneg hn_pos.le _)),
      Real.norm_of_nonneg (mul_nonneg (zpow_nonneg hρ.le _)
        (Real.rpow_nonneg hn_pos.le _))]
    refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg hρ.le _)
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hmain :
      (fun n : ℕ ↦ F (ρ : ℂ) * (halfIntCoeff 0 n : ℂ) * (ρ : ℂ) ^ (-(n : ℤ)))
        =O[Filter.atTop] (fun n : ℕ ↦ ρ ^ (-(n : ℤ)) * (n : ℝ) ^ (-(3 : ℝ) / 2)) := by
    obtain ⟨K, hK⟩ := Asymptotics.isBigO_iff.1 (isBigO_halfIntCoeff 0)
    refine Asymptotics.isBigO_iff.2 ⟨‖F (ρ : ℂ)‖ * K, ?_⟩
    filter_upwards [hK, Filter.eventually_ge_atTop 1] with n hn h1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    rw [norm_mul, norm_mul, Complex.norm_real, norm_zpow, Complex.norm_real,
      Real.norm_of_nonneg hρ.le, Real.norm_of_nonneg (mul_nonneg (zpow_nonneg hρ.le _)
        (Real.rpow_nonneg hn_pos.le _))]
    have heq : (-(3 : ℝ) / 2) = -(0 : ℝ) - 3 / 2 := by norm_num
    have h0 : ‖halfIntCoeff 0 n‖ ≤ K * (n : ℝ) ^ (-(3 : ℝ) / 2) := by
      rw [heq]
      simpa only [Int.cast_zero, neg_zero,
        Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] using hn
    calc
      ‖F (ρ : ℂ)‖ * ‖halfIntCoeff 0 n‖ * ρ ^ (-(n : ℤ))
        ≤ ‖F (ρ : ℂ)‖ * (K * (n : ℝ) ^ (-(3 : ℝ) / 2)) * ρ ^ (-(n : ℤ)) := by gcongr
      _ = ‖F (ρ : ℂ)‖ * K * (ρ ^ (-(n : ℤ)) * (n : ℝ) ^ (-(3 : ℝ) / 2)) := by ring
  simpa only [sub_add_cancel] using hrem'.add hmain

/-- Asymptotic coefficient bound $O(\rho^{-n} n^{-3/2})$ for real power series of the form
$F(y) (1 - y / \rho)^{1/2}$ with $F$ complex-differentiable on a disk of radius $r > \rho > 0$. -/
theorem isBigO_coeff_sqrt_one_sub_real {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 r)) {φ : ℕ → ℝ}
    (hφ : ∀ y ∈ Metric.ball (0 : ℂ) ρ,
      HasSum (fun n : ℕ ↦ (φ n : ℂ) * y ^ n) (F y * (1 - y / (ρ : ℂ)) ^ (1 / 2 : ℂ))) :
    φ =O[Filter.atTop] (fun n : ℕ ↦ ρ ^ (-(n : ℤ)) * (n : ℝ) ^ (-(3 : ℝ) / 2)) := by
  have hc := isBigO_coeff_sqrt_one_sub_complex hρ hρr hF hφ
  refine Asymptotics.isBigO_iff.2 ?_
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.1 hc
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hn
  simpa only [Complex.norm_real] using hn

end Papers.arxiv_2607_17102
