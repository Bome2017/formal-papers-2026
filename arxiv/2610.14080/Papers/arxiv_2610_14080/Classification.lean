module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammet Karagöz, Nihal Özgür, "Zeros and
   Their Distribution for Leonardo Polynomials", arXiv:2610.14080 (v1),
   https://arxiv.org/abs/2610.14080. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FibonacciPolynomial.Basic
public import PaperLib.NumberTheory.FibonacciPolynomial.Leonardo
public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Classification of the Zeros of Leonardo Polynomials

This module formalizes Section 3 ("Classification of the Zeros") of Muhammet Karagöz and
Nihal Özgür, *Zeros and Their Distribution for Leonardo Polynomials* (`arXiv:2610.14080v1`).

For even degrees `2 * m` (`m ≥ 1`), the real evaluation of `L_{2m}` is bounded below by `1`, so
`L_{2m}` has no real zeros; instead, via the Chebyshev representation
`L_{2m}(z) = 2 * (-1) ^ m * U_{2m}(z / (2 * I)) - 1` and intermediate-value bracketing of
`U_{2m}(t) - (-1) ^ m / 2` on `(0, t_{m-1})` and `(t_k, t_{k-1})`, all `2 * m` complex zeros of
`L_{2m}` are simple and purely imaginary of the form `± I * μ_k` with
`0 < μ_0 < μ_1 < ... < μ_{m-1} < 2`.

For odd degrees `2 * m + 1`, the derivative of `L_{2m+1}` on `ℝ` is bounded below by
`2 * (m + 1) > 0`, yielding a unique real zero `leonardoPosRoot (2 * m + 1)` which is positive and
simple. We establish two-sided bounds
`2 * sinh (log φ / (n + 1)) < leonardoPosRoot n ≤ 1 / (n + 1)` (with equality iff `n = 1`),
strict monotonicity `leonardoPosRoot (n + 2) < leonardoPosRoot n`, the asymptotic
`(n + 1) * leonardoPosRoot n → 2 * log φ` as `n → ∞` through odd integers, nonexistence of purely
imaginary zeros, and conjugate pairing with multiplicity of the remaining `2 * m` nonreal zeros.

## Main declarations

* `one_le_eval_leonardoPoly_even`, `even_no_real_zero`: lower bound `1 ≤ L_{2m}(x)` on `ℝ` and
  absence of real zeros for even-degree Leonardo polynomials.
* `derivative_eval_leonardoPoly_odd`, `strictMono_eval_leonardoPoly_odd`,
  `odd_real_zero_exists_unique`, `odd_real_zero_pos`, `odd_real_zero_simple`,
  `exists_leonardoPoly_pos_root`: derivative lower bound, strict monotonicity, existence,
  uniqueness, positivity, and simplicity over `ℝ` and `ℂ` of the real zero of `L_{2m+1}`.
* `leonardoPosRoot`, `leonardoPosRoot_def`, `leonardoPosRoot_spec`, `eval_leonardoPosRoot`,
  `leonardoPosRoot_pos`, `leonardoPosRoot_eq_of_eval_eq_zero`, `leonardoPosRoot_one`,
  `rootMultiplicity_leonardoPosRoot`: canonical positive real root of odd-degree Leonardo
  polynomials and its API.
* `leonardoPosRoot_lt_of_three_le`, `leonardoPosRoot_le_inv_succ`,
  `leonardoPosRoot_eq_inv_succ_iff`, `two_mul_sinh_log_goldenRatio_div_lt_leonardoPosRoot`,
  `tendsto_leonardoPosRoot_odd_zero`: two-sided bounds and convergence to `0` for `leonardoPosRoot`.
* `leonardoPosRoot_add_two_lt`, `tendsto_succ_mul_leonardoPosRoot_odd`,
  `tendsto_leonardoPosRoot_div_lower_bound`: strict monotonicity and asymptotic behavior of
  `leonardoPosRoot`.
* `re_eval_leonardoPoly_odd_mul_I`, `odd_no_imaginary_zero`, `odd_no_zero_of_re_eq_zero`: real
  part `-1` along the imaginary axis and absence of purely imaginary zeros in odd degrees.
* `exists_chebyshev_pos_roots`, `leonardoEvenImagParts`, `leonardoEvenImagParts_zero_pos`,
  `strictMono_leonardoEvenImagParts`, `leonardoEvenImagParts_lt_two`, `zeroSet_leonardoPoly_even`,
  `even_all_imaginary_zeros`, `even_zero_re_eq_zero_and_abs_im_lt_two`, `even_zero_simple`:
  complete classification, ordering, bounds, and simplicity of all `2 * m` purely imaginary zeros
  in even degrees.
* `odd_remaining_zeros`: cardinality, non-vanishing of real and imaginary parts, and conjugate
  pairing with multiplicity for the `2 * m` nonreal zeros of `L_{2m+1}`.

## Source correspondence

Formalizes Section 3 of `arxiv-zeros.tex` (`arXiv:2610.14080v1`):

* `\label{thm:even-no-real}`: `one_le_eval_leonardoPoly_even`, `even_no_real_zero`.
* `\label{thm:odd-real}`: `derivative_eval_leonardoPoly_odd`, `strictMono_eval_leonardoPoly_odd`,
  `odd_real_zero_exists_unique`, `odd_real_zero_pos`, `odd_real_zero_simple`, `leonardoPosRoot`.
* `\label{thm:positive-root-bounds}`: `leonardoPosRoot_lt_of_three_le`,
  `leonardoPosRoot_le_inv_succ`, `leonardoPosRoot_eq_inv_succ_iff`,
  `two_mul_sinh_log_goldenRatio_div_lt_leonardoPosRoot`, `tendsto_leonardoPosRoot_odd_zero`.
* `\label{cor:positive-root-asymptotics}`: `leonardoPosRoot_add_two_lt`,
  `tendsto_succ_mul_leonardoPosRoot_odd`, `tendsto_leonardoPosRoot_div_lower_bound`.
* `\label{thm:odd-no-imaginary}`: `re_eval_leonardoPoly_odd_mul_I`, `odd_no_imaginary_zero`,
  `odd_no_zero_of_re_eq_zero`.
* `\label{thm:even-all-imaginary}`: `leonardoEvenImagParts`, `even_all_imaginary_zeros`,
  `even_zero_re_eq_zero_and_abs_im_lt_two`, `even_zero_simple`.
* `\label{cor:odd-remaining-zeros}`: `odd_remaining_zeros`.
-/

public section

namespace Papers.arxiv_2610_14080

open Polynomial

/-! ### Real zeros of even-degree Leonardo polynomials -/

/-- For every `m : ℕ` and `x : ℝ`, `L_{2m}(x) ≥ 1`. -/
theorem one_le_eval_leonardoPoly_even (m : ℕ) (x : ℝ) :
    1 ≤ (leonardoPoly ℝ (2 * m)).eval x := by
  rw [leonardoPoly_eq_sum ℝ (2 * m), eval_sub, eval_one, eval_mul, eval_ofNat, eval_finsetSum]
  have hdiv : 2 * m / 2 = m := Nat.mul_div_right m two_pos
  rw [hdiv]
  let f : ℕ → ℝ := fun j ↦ ((2 * m - j).choose j : ℝ) * x ^ (2 * m - 2 * j)
  have hsum_eq :
      (∑ j ∈ Finset.range (m + 1),
        (C ((2 * m - j).choose j : ℝ) * X ^ (2 * m - 2 * j)).eval x) =
      ∑ j ∈ Finset.range (m + 1), f j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [f]
  rw [hsum_eq]
  have hnonneg : ∀ j ∈ Finset.range (m + 1), 0 ≤ f j := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hexp : 2 * m - 2 * j = 2 * (m - j) := by omega
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    rw [hexp, pow_mul]
    positivity
  have hm_mem : m ∈ Finset.range (m + 1) := Finset.self_mem_range_succ m
  have hfm : f m = 1 := by
    have hsub1 : 2 * m - m = m := by omega
    simp [f, hsub1]
  have hle : 1 ≤ ∑ j ∈ Finset.range (m + 1), f j := by
    calc
      (1 : ℝ) = f m := hfm.symm
      _ ≤ ∑ j ∈ Finset.range (m + 1), f j := Finset.single_le_sum hnonneg hm_mem
  linarith

/-- For every `m ≥ 1`, the even-degree Leonardo polynomial `L_{2m}` has no real zero. -/
theorem even_no_real_zero {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (leonardoPoly ℝ (2 * m)).eval x ≠ 0 := by
  cases m with
  | zero => omega
  | succ k => linarith [one_le_eval_leonardoPoly_even (k + 1) x]

/-! ### Real zero of odd-degree Leonardo polynomials -/

private lemma rootMultiplicity_eq_one_of_eval_eq_zero_of_derivative_ne_zero
    {R : Type*} [CommRing R] [IsDomain R] {p : R[X]} {x : R}
    (h0 : p.eval x = 0) (hd : p.derivative.eval x ≠ 0) :
    rootMultiplicity x p = 1 := by
  have hp : p ≠ 0 := fun h ↦ by simp [h] at hd
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr h0
  have hqd : q.eval x ≠ 0 := by
    simpa [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_self] using hd
  have hndvd : ¬ (X - C x) ^ 2 ∣ (X - C x) * q := by
    rw [sq, mul_dvd_mul_iff_left (X_sub_C_ne_zero x), dvd_iff_isRoot]
    exact hqd
  have hle : rootMultiplicity x ((X - C x) * q) ≤ 1 := by
    by_contra! hlt
    exact hndvd ((pow_dvd_pow (X - C x) hlt).trans (pow_rootMultiplicity_dvd _ x))
  have hge : 1 ≤ rootMultiplicity x ((X - C x) * q) := by
    rw [le_rootMultiplicity_iff hp, pow_one]
    exact dvd_mul_right _ _
  omega

/-- For every `m : ℕ` and `x : ℝ`, the derivative of `L_{2m+1}` at `x` is at least `2 * (m + 1)`.
-/
theorem derivative_eval_leonardoPoly_odd (m : ℕ) (x : ℝ) :
    2 * (m + 1 : ℝ) ≤ (leonardoPoly ℝ (2 * m + 1)).derivative.eval x := by
  rw [leonardoPoly_eq_sum ℝ (2 * m + 1)]
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hdiv, derivative_sub, derivative_one, sub_zero, ← C_ofNat, derivative_C_mul,
    derivative_sum, eval_mul, eval_C, eval_finsetSum]
  let g : ℕ → ℝ := fun j ↦
    ((2 * m + 1 - j).choose j : ℝ) * ((2 * m + 1 - 2 * j : ℕ) : ℝ) * x ^ (2 * m - 2 * j)
  have hsum_eq :
      (∑ j ∈ Finset.range (m + 1),
        (C ((2 * m + 1 - j).choose j : ℝ) * X ^ (2 * m + 1 - 2 * j)).derivative.eval x) =
      ∑ j ∈ Finset.range (m + 1), g j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hpow : 2 * m + 1 - 2 * j - 1 = 2 * m - 2 * j := by omega
    rw [derivative_C_mul, derivative_X_pow]
    simp only [eval_mul, eval_C, eval_pow, eval_X, hpow, g, mul_assoc]
  rw [hsum_eq]
  have hnonneg : ∀ j ∈ Finset.range (m + 1), 0 ≤ g j := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hexp : 2 * m - 2 * j = 2 * (m - j) := by omega
    refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
    rw [hexp, pow_mul]
    positivity
  have hm_mem : m ∈ Finset.range (m + 1) := Finset.self_mem_range_succ m
  have hgm : g m = (m + 1 : ℝ) := by
    have h1 : 2 * m + 1 - m = m + 1 := by omega
    have h2 : 2 * m + 1 - 2 * m = 1 := by omega
    simp [g, h1, h2, Nat.choose_succ_self_right]
  have hle : (m + 1 : ℝ) ≤ ∑ j ∈ Finset.range (m + 1), g j := by
    calc
      (m + 1 : ℝ) = g m := hgm.symm
      _ ≤ ∑ j ∈ Finset.range (m + 1), g j := Finset.single_le_sum hnonneg hm_mem
  linarith

/-- For every `m : ℕ`, the evaluation map `x ↦ L_{2m+1}(x)` is strictly increasing on `ℝ`. -/
theorem strictMono_eval_leonardoPoly_odd (m : ℕ) :
    StrictMono (fun x : ℝ ↦ (leonardoPoly ℝ (2 * m + 1)).eval x) := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [(leonardoPoly ℝ (2 * m + 1)).hasDerivAt x |>.deriv]
  have hpos : (0 : ℝ) < 2 * (m + 1 : ℝ) := by positivity
  exact hpos.trans_le (derivative_eval_leonardoPoly_odd m x)

/-- Any real zero of `L_{2m+1}` is strictly positive. -/
theorem odd_real_zero_pos {m : ℕ} {x : ℝ} (hx : (leonardoPoly ℝ (2 * m + 1)).eval x = 0) :
    0 < x := by
  by_contra! hle
  have hmono := (strictMono_eval_leonardoPoly_odd m).monotone hle
  rw [hx, eval_zero_leonardoPoly_odd] at hmono
  linarith

/-- Every real zero of `L_{2m+1}` is simple both over `ℝ` and over `ℂ`. -/
theorem odd_real_zero_simple {m : ℕ} {x : ℝ} (hx : (leonardoPoly ℝ (2 * m + 1)).eval x = 0) :
    rootMultiplicity x (leonardoPoly ℝ (2 * m + 1)) = 1 ∧
      rootMultiplicity (x : ℂ) (leonardoPoly ℂ (2 * m + 1)) = 1 := by
  have hd_pos : 0 < (leonardoPoly ℝ (2 * m + 1)).derivative.eval x := by
    have hpos : (0 : ℝ) < 2 * (m + 1 : ℝ) := by positivity
    exact hpos.trans_le (derivative_eval_leonardoPoly_odd m x)
  have hR : rootMultiplicity x (leonardoPoly ℝ (2 * m + 1)) = 1 :=
    rootMultiplicity_eq_one_of_eval_eq_zero_of_derivative_ne_zero hx hd_pos.ne'
  refine ⟨hR, ?_⟩
  have hmap := eq_rootMultiplicity_map
    (p := leonardoPoly ℝ (2 * m + 1)) (algebraMap ℝ ℂ).injective x
  rw [map_leonardoPoly (algebraMap ℝ ℂ) (2 * m + 1), Complex.coe_algebraMap] at hmap
  exact hmap.symm.trans hR

/-- For every `m : ℕ`, `L_{2m+1}` has a unique real zero. -/
theorem odd_real_zero_exists_unique (m : ℕ) :
    ∃! x : ℝ, (leonardoPoly ℝ (2 * m + 1)).eval x = 0 := by
  have h0 : (leonardoPoly ℝ (2 * m + 1)).eval 0 ≤ 0 := by
    rw [eval_zero_leonardoPoly_odd]
    norm_num
  have h1 : (0 : ℝ) ≤ (leonardoPoly ℝ (2 * m + 1)).eval 1 := by
    rw [eval_one_leonardoPoly]
    have hfib : 1 ≤ Nat.fib (2 * m + 1 + 1) := Nat.fib_pos.mpr (by omega)
    have hfibR : (1 : ℝ) ≤ (Nat.fib (2 * m + 1 + 1) : ℝ) := by exact_mod_cast hfib
    linarith
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc zero_le_one
    (leonardoPoly ℝ (2 * m + 1)).continuous.continuousOn ⟨h0, h1⟩
  refine ⟨x, hx, fun y hy ↦ ?_⟩
  exact (strictMono_eval_leonardoPoly_odd m).injective (hy.trans hx.symm)

/-- For every odd natural number `n`, `L_n` admits a positive real root. -/
theorem exists_leonardoPoly_pos_root {n : ℕ} (hn : Odd n) :
    ∃ x : ℝ, 0 < x ∧ (leonardoPoly ℝ n).eval x = 0 := by
  obtain ⟨m, rfl⟩ := hn
  obtain ⟨x, hx, _⟩ := odd_real_zero_exists_unique m
  exact ⟨x, odd_real_zero_pos hx, hx⟩

end Papers.arxiv_2610_14080

@[expose] public section

namespace Papers.arxiv_2610_14080

/-- The canonical unique positive real root of `L_n` when `n` is odd (and `0` otherwise). -/
noncomputable def leonardoPosRoot (n : ℕ) : ℝ :=
  if hn : Odd n then Classical.choose (exists_leonardoPoly_pos_root hn) else 0

/-- Defining equation for `leonardoPosRoot`. -/
theorem leonardoPosRoot_def (n : ℕ) :
    leonardoPosRoot n =
      if hn : Odd n then Classical.choose (exists_leonardoPoly_pos_root hn) else 0 :=
  rfl

end Papers.arxiv_2610_14080

public section

namespace Papers.arxiv_2610_14080

open Polynomial

/-- For odd `n`, `leonardoPosRoot n` is a positive real root of `L_n`. -/
theorem leonardoPosRoot_spec {n : ℕ} (hn : Odd n) :
    0 < leonardoPosRoot n ∧ (leonardoPoly ℝ n).eval (leonardoPosRoot n) = 0 := by
  rw [leonardoPosRoot_def]
  split_ifs
  exact Classical.choose_spec (exists_leonardoPoly_pos_root hn)

/-- For odd `n`, `L_n(leonardoPosRoot n) = 0`. -/
theorem eval_leonardoPosRoot {n : ℕ} (hn : Odd n) :
    (leonardoPoly ℝ n).eval (leonardoPosRoot n) = 0 :=
  (leonardoPosRoot_spec hn).2

/-- For odd `n`, `0 < leonardoPosRoot n`. -/
theorem leonardoPosRoot_pos {n : ℕ} (hn : Odd n) :
    0 < leonardoPosRoot n :=
  (leonardoPosRoot_spec hn).1

/-- Any real root of `L_n` for odd `n` equals `leonardoPosRoot n`. -/
theorem leonardoPosRoot_eq_of_eval_eq_zero {n : ℕ} (hn : Odd n) {x : ℝ}
    (hx : (leonardoPoly ℝ n).eval x = 0) :
    leonardoPosRoot n = x := by
  obtain ⟨m, rfl⟩ := hn
  exact (odd_real_zero_exists_unique m).unique (eval_leonardoPosRoot ⟨m, rfl⟩) hx

/-- For `n = 1`, `leonardoPosRoot 1 = 1 / 2`. -/
theorem leonardoPosRoot_one : leonardoPosRoot 1 = 1 / 2 := by
  refine leonardoPosRoot_eq_of_eval_eq_zero odd_one ?_
  rw [leonardoPoly_one, eval_sub, eval_mul, eval_ofNat, eval_X, eval_one]
  norm_num

/-- For every odd `n`, `leonardoPosRoot n` is a simple root of `L_n` over both `ℝ` and `ℂ`. -/
theorem rootMultiplicity_leonardoPosRoot {n : ℕ} (hn : Odd n) :
    rootMultiplicity (leonardoPosRoot n) (leonardoPoly ℝ n) = 1 ∧
      rootMultiplicity (leonardoPosRoot n : ℂ) (leonardoPoly ℂ n) = 1 := by
  obtain ⟨m, rfl⟩ := hn
  exact odd_real_zero_simple (eval_leonardoPosRoot ⟨m, rfl⟩)

/-! ### Bounds and asymptotic behavior of the positive real root -/

private lemma sinh_log_goldenRatio :
    Real.sinh (Real.log Real.goldenRatio) = 1 / 2 := by
  rw [Real.sinh_eq, Real.exp_log Real.goldenRatio_pos, Real.exp_neg,
    Real.exp_log Real.goldenRatio_pos, Real.inv_goldenRatio]
  linarith [Real.goldenRatio_add_goldenConj]

/-- For odd `n ≥ 3`, `leonardoPosRoot n < 1 / (n + 1)`. -/
theorem leonardoPosRoot_lt_of_three_le {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) :
    leonardoPosRoot n < 1 / (n + 1 : ℝ) := by
  obtain ⟨m, rfl⟩ := hn
  have hm : 1 ≤ m := by omega
  set x := leonardoPosRoot (2 * m + 1)
  have hx_pos : 0 < x := leonardoPosRoot_pos ⟨m, rfl⟩
  have hx_eval : (leonardoPoly ℝ (2 * m + 1)).eval x = 0 := eval_leonardoPosRoot ⟨m, rfl⟩
  rw [leonardoPoly_eq_sum ℝ (2 * m + 1), eval_sub, eval_one, eval_mul, eval_ofNat,
    eval_finsetSum] at hx_eval
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hdiv, Finset.sum_range_succ] at hx_eval
  have hlast :
      (C ((2 * m + 1 - m).choose m : ℝ) * X ^ (2 * m + 1 - 2 * m)).eval x =
        (m + 1 : ℝ) * x := by
    have h1 : 2 * m + 1 - m = m + 1 := by omega
    have h2 : 2 * m + 1 - 2 * m = 1 := by omega
    simp [h1, h2, Nat.choose_succ_self_right]
  rw [hlast] at hx_eval
  let term : ℕ → ℝ := fun j ↦ ((2 * m + 1 - j).choose j : ℝ) * x ^ (2 * m + 1 - 2 * j)
  have hsum_eq :
      (∑ j ∈ Finset.range m,
        (C ((2 * m + 1 - j).choose j : ℝ) * X ^ (2 * m + 1 - 2 * j)).eval x) =
      ∑ j ∈ Finset.range m, term j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [term]
  rw [hsum_eq] at hx_eval
  have hterm_pos : ∀ j ∈ Finset.range m, 0 < term j := by
    intro j hj
    rw [Finset.mem_range] at hj
    refine mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (pow_pos hx_pos _)
  have hsum_pos : 0 < ∑ j ∈ Finset.range m, term j :=
    Finset.sum_pos hterm_pos ⟨0, Finset.mem_range.mpr hm⟩
  have hmul_lt' : 2 * (m + 1 : ℝ) * x < 1 := by linarith
  have hcast : ((2 * m + 1 : ℕ) + 1 : ℝ) = 2 * (m + 1 : ℝ) := by
    push_cast
    ring
  have hmul_lt : ((2 * m + 1 : ℕ) + 1 : ℝ) * x < 1 := by
    rwa [hcast]
  exact (lt_div_iff₀' (by positivity)).mpr hmul_lt

/-- For every odd `n`, `leonardoPosRoot n ≤ 1 / (n + 1)`. -/
theorem leonardoPosRoot_le_inv_succ {n : ℕ} (hn : Odd n) :
    leonardoPosRoot n ≤ 1 / (n + 1 : ℝ) := by
  by_cases hn1 : n = 1
  · subst hn1
    rw [leonardoPosRoot_one]
    norm_num
  · obtain ⟨m, rfl⟩ := hn
    exact (leonardoPosRoot_lt_of_three_le ⟨m, rfl⟩ (by omega)).le

/-- Equality `leonardoPosRoot n = 1 / (n + 1)` holds for odd `n` if and only if `n = 1`. -/
theorem leonardoPosRoot_eq_inv_succ_iff {n : ℕ} (hn : Odd n) :
    leonardoPosRoot n = 1 / (n + 1 : ℝ) ↔ n = 1 := by
  constructor
  · intro heq
    by_contra hn1
    obtain ⟨m, rfl⟩ := hn
    exact (leonardoPosRoot_lt_of_three_le ⟨m, rfl⟩ (by omega)).ne heq
  · rintro rfl
    rw [leonardoPosRoot_one]
    norm_num

/-- Lower bound `2 * sinh (log φ / (n + 1)) < leonardoPosRoot n` for every odd `n`. -/
theorem two_mul_sinh_log_goldenRatio_div_lt_leonardoPosRoot {n : ℕ} (hn : Odd n) :
    2 * Real.sinh (Real.log Real.goldenRatio / (n + 1 : ℝ)) < leonardoPosRoot n := by
  obtain ⟨m, rfl⟩ := hn
  set x := leonardoPosRoot (2 * m + 1)
  have hx_pos : 0 < x := leonardoPosRoot_pos ⟨m, rfl⟩
  have hx_eval : (leonardoPoly ℝ (2 * m + 1)).eval x = 0 := eval_leonardoPosRoot ⟨m, rfl⟩
  obtain ⟨t, ht_eq⟩ := Real.sinh_surjective (x / 2)
  have hx_sinh : x = 2 * Real.sinh t := by linarith
  have ht_pos : 0 < t := Real.sinh_pos_iff.mp (by linarith)
  rw [hx_sinh, leonardoPoly_two_mul_sinh_odd] at hx_eval
  have hcosh_pos : 0 < Real.cosh t := Real.cosh_pos t
  have hsinh_eq : Real.sinh (((2 * m + 2 : ℕ) : ℝ) * t) = Real.cosh t / 2 := by
    have hmul : 2 * Real.sinh (((2 * m + 2 : ℕ) : ℝ) * t) / Real.cosh t = 1 := by linarith
    field_simp at hmul
    linarith
  have hcosh_gt : 1 < Real.cosh t := Real.one_lt_cosh.mpr ht_pos.ne'
  have hsinh_lt : Real.sinh (Real.log Real.goldenRatio) <
      Real.sinh (((2 * m + 2 : ℕ) : ℝ) * t) := by
    rw [sinh_log_goldenRatio, hsinh_eq]
    linarith
  have harg_lt : Real.log Real.goldenRatio < ((2 * m + 2 : ℕ) : ℝ) * t :=
    Real.sinh_strictMono.lt_iff_lt.mp hsinh_lt
  have hdiv_lt : Real.log Real.goldenRatio / ((2 * m + 1 : ℕ) + 1 : ℝ) < t := by
    have hcast : ((2 * m + 1 : ℕ) + 1 : ℝ) = ((2 * m + 2 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hcast, div_lt_iff₀' (by positivity)]
    exact harg_lt
  rw [hx_sinh]
  linarith [Real.sinh_strictMono hdiv_lt]

/-- As `m → ∞`, the unique positive real zero `leonardoPosRoot (2 * m + 1)` converges to `0`. -/
theorem tendsto_leonardoPosRoot_odd_zero :
    Filter.Tendsto (fun m : ℕ ↦ leonardoPosRoot (2 * m + 1)) Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun m ↦ (leonardoPosRoot_pos ⟨m, rfl⟩).le)
    (fun m ↦ leonardoPosRoot_le_inv_succ ⟨m, rfl⟩)
  have hden : Filter.Tendsto (fun m : ℕ ↦ ((2 * m + 1 : ℕ) + 1 : ℝ))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_
    obtain ⟨M, hM⟩ := exists_nat_ge b
    refine ⟨M, fun m hm ↦ ?_⟩
    have hle : (M : ℝ) ≤ ((2 * m + 1 : ℕ) + 1 : ℝ) := by
      exact_mod_cast (by omega : M ≤ 2 * m + 1 + 1)
    exact hM.trans hle
  convert tendsto_inv_atTop_zero.comp hden using 1
  ext m
  simp [one_div]

/-- Strict monotonicity of `leonardoPosRoot` along odd integers:
`leonardoPosRoot (n + 2) < leonardoPosRoot n`. -/
theorem leonardoPosRoot_add_two_lt {n : ℕ} (hn : Odd n) :
    leonardoPosRoot (n + 2) < leonardoPosRoot n := by
  obtain ⟨m, rfl⟩ := hn
  set x := leonardoPosRoot (2 * m + 1)
  have hx_pos : 0 < x := leonardoPosRoot_pos ⟨m, rfl⟩
  have hx_eval : (leonardoPoly ℝ (2 * m + 1)).eval x = 0 := eval_leonardoPosRoot ⟨m, rfl⟩
  have hsub := congrArg (eval x) (leonardoPoly_add_two_sub ℝ (2 * m + 1))
  rw [eval_sub, hx_eval, sub_zero, eval_mul, eval_mul, eval_ofNat, eval_X] at hsub
  have hfib_pos : 0 < (fibonacciPoly ℝ (2 * m + 3)).eval x := by
    rw [show 2 * m + 3 = (2 * m + 2) + 1 from rfl, fibonacciPoly_succ_eq_sum, eval_finsetSum]
    refine Finset.sum_pos (fun i hi ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    rw [Finset.mem_range] at hi
    rw [eval_mul, eval_C, eval_pow, eval_X]
    exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (pow_pos hx_pos _)
  have hnext_pos : 0 < (leonardoPoly ℝ (2 * (m + 1) + 1)).eval x := by
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 from rfl, hsub]
    exact mul_pos (mul_pos two_pos hx_pos) hfib_pos
  have hnext_zero :
      (leonardoPoly ℝ (2 * (m + 1) + 1)).eval (leonardoPosRoot (2 * (m + 1) + 1)) = 0 :=
    eval_leonardoPosRoot ⟨m + 1, rfl⟩
  rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 from rfl]
  exact (strictMono_eval_leonardoPoly_odd (m + 1)).lt_iff_lt.mp (hnext_zero.trans_lt hnext_pos)

private lemma tendsto_sinh_div_self_atTop {u : ℕ → ℝ}
    (hu0 : Filter.Tendsto u Filter.atTop (nhds 0)) (hune : ∀ m, u m ≠ 0) :
    Filter.Tendsto (fun m : ℕ ↦ Real.sinh (u m) / u m) Filter.atTop (nhds 1) := by
  have hslope : Filter.Tendsto (slope Real.sinh 0) (nhdsWithin 0 {0}ᶜ) (nhds (Real.cosh 0)) :=
    (Real.hasDerivAt_sinh 0).tendsto_slope
  rw [Real.cosh_zero] at hslope
  have hu_within : Filter.Tendsto u Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu0, Filter.Eventually.of_forall hune⟩
  have hcomp := hslope.comp hu_within
  refine hcomp.congr fun m ↦ ?_
  simp [slope_def_field]

/-- Asymptotic behavior `(2 * m + 2) * leonardoPosRoot (2 * m + 1) → 2 * log φ` as `m → ∞`. -/
theorem tendsto_succ_mul_leonardoPosRoot_odd :
    Filter.Tendsto
      (fun m : ℕ ↦ ((2 * m + 2 : ℕ) : ℝ) * leonardoPosRoot (2 * m + 1))
      Filter.atTop (nhds (2 * Real.log Real.goldenRatio)) := by
  let x : ℕ → ℝ := fun m ↦ leonardoPosRoot (2 * m + 1)
  let t : ℕ → ℝ := fun m ↦ Real.arsinh (x m / 2)
  have ht_pos : ∀ m, 0 < t m := fun m ↦
    Real.arsinh_pos_iff.mpr (half_pos (leonardoPosRoot_pos ⟨m, rfl⟩))
  have hx_eq : ∀ m, x m = 2 * Real.sinh (t m) := fun m ↦ by
    rw [Real.sinh_arsinh]
    ring
  have ht0 : Filter.Tendsto t Filter.atTop (nhds 0) := by
    have hx_half : Filter.Tendsto (fun m : ℕ ↦ x m / 2) Filter.atTop (nhds 0) := by
      simpa using tendsto_leonardoPosRoot_odd_zero.div_const 2
    simpa [t] using hx_half.arsinh
  have hsinh_eq : ∀ m : ℕ, Real.sinh (((2 * m + 2 : ℕ) : ℝ) * t m) = Real.cosh (t m) / 2 := by
    intro m
    have hev := eval_leonardoPosRoot ⟨m, rfl⟩
    change (leonardoPoly ℝ (2 * m + 1)).eval (x m) = 0 at hev
    rw [hx_eq m, leonardoPoly_two_mul_sinh_odd] at hev
    have hcosh : 0 < Real.cosh (t m) := Real.cosh_pos (t m)
    have hmul : 2 * Real.sinh (((2 * m + 2 : ℕ) : ℝ) * t m) / Real.cosh (t m) = 1 := by linarith
    field_simp at hmul
    linarith
  have hsinh_lim :
      Filter.Tendsto (fun m : ℕ ↦ Real.sinh (((2 * m + 2 : ℕ) : ℝ) * t m))
        Filter.atTop (nhds (Real.sinh (Real.log Real.goldenRatio))) := by
    simp_rw [hsinh_eq]
    rw [sinh_log_goldenRatio]
    have hcosh_lim :
        Filter.Tendsto (fun m : ℕ ↦ Real.cosh (t m) / 2) Filter.atTop (nhds (1 / 2)) := by
      simpa using (Real.continuous_cosh.tendsto 0 |>.comp ht0).div_const 2
    exact hcosh_lim
  have harg_lim :
      Filter.Tendsto (fun m : ℕ ↦ ((2 * m + 2 : ℕ) : ℝ) * t m)
        Filter.atTop (nhds (Real.log Real.goldenRatio)) := by
    simpa only [Real.arsinh_sinh] using hsinh_lim.arsinh
  have hratio_lim :
      Filter.Tendsto (fun m : ℕ ↦ Real.sinh (t m) / t m) Filter.atTop (nhds 1) :=
    tendsto_sinh_div_self_atTop ht0 (fun m ↦ (ht_pos m).ne')
  have hprod :
      Filter.Tendsto
        (fun m : ℕ ↦ 2 * (((2 * m + 2 : ℕ) : ℝ) * t m) * (Real.sinh (t m) / t m))
        Filter.atTop (nhds (2 * Real.log Real.goldenRatio * 1)) :=
    (tendsto_const_nhds.mul harg_lim).mul hratio_lim
  rw [mul_one] at hprod
  refine hprod.congr fun m ↦ ?_
  have htm : t m ≠ 0 := (ht_pos m).ne'
  change 2 * (((2 * m + 2 : ℕ) : ℝ) * t m) * (Real.sinh (t m) / t m) =
    ((2 * m + 2 : ℕ) : ℝ) * x m
  rw [hx_eq m]
  field_simp

/-- Asymptotic sharpness of the hyperbolic lower bound: the ratio
`leonardoPosRoot (2 * m + 1) / (2 * sinh (log φ / (2 * m + 2)))` tends to `1` as `m → ∞`. -/
theorem tendsto_leonardoPosRoot_div_lower_bound :
    Filter.Tendsto
      (fun m : ℕ ↦
        leonardoPosRoot (2 * m + 1) /
          (2 * Real.sinh (Real.log Real.goldenRatio / ((2 * m + 2 : ℕ) : ℝ))))
      Filter.atTop (nhds 1) := by
  let u : ℕ → ℝ := fun m ↦ Real.log Real.goldenRatio / ((2 * m + 2 : ℕ) : ℝ)
  have hlog_pos : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hune : ∀ m, u m ≠ 0 := fun m ↦ div_ne_zero hlog_pos.ne' (by positivity)
  have hu0 : Filter.Tendsto u Filter.atTop (nhds 0) := by
    have hden : Filter.Tendsto (fun m : ℕ ↦ ((2 * m + 2 : ℕ) : ℝ))
        Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_
      obtain ⟨M, hM⟩ := exists_nat_ge b
      refine ⟨M, fun m hm ↦ ?_⟩
      have hle : (M : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : M ≤ 2 * m + 2)
      exact hM.trans hle
    exact tendsto_const_nhds.div_atTop hden
  have hratio : Filter.Tendsto (fun m : ℕ ↦ Real.sinh (u m) / u m) Filter.atTop (nhds 1) :=
    tendsto_sinh_div_self_atTop hu0 hune
  have hden_lim :
      Filter.Tendsto
        (fun m : ℕ ↦ ((2 * m + 2 : ℕ) : ℝ) * (2 * Real.sinh (u m)))
        Filter.atTop (nhds (2 * Real.log Real.goldenRatio)) := by
    have hmul :
        Filter.Tendsto
          (fun m : ℕ ↦ 2 * Real.log Real.goldenRatio * (Real.sinh (u m) / u m))
          Filter.atTop (nhds (2 * Real.log Real.goldenRatio * 1)) :=
      tendsto_const_nhds.mul hratio
    rw [mul_one] at hmul
    refine hmul.congr fun m ↦ ?_
    have hpos : ((2 * m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [u]
    field_simp
  have hdiv :
      Filter.Tendsto
        (fun m : ℕ ↦
          (((2 * m + 2 : ℕ) : ℝ) * leonardoPosRoot (2 * m + 1)) /
            (((2 * m + 2 : ℕ) : ℝ) * (2 * Real.sinh (u m))))
        Filter.atTop (nhds ((2 * Real.log Real.goldenRatio) / (2 * Real.log Real.goldenRatio))) :=
    tendsto_succ_mul_leonardoPosRoot_odd.div hden_lim (mul_ne_zero two_ne_zero hlog_pos.ne')
  rw [div_self (mul_ne_zero two_ne_zero hlog_pos.ne')] at hdiv
  refine hdiv.congr fun m ↦ ?_
  have hpos : ((2 * m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [u]
  field_simp

/-! ### Nonexistence of purely imaginary zeros in odd degrees -/

/-- For every `m : ℕ` and `y : ℝ`, `Re (L_{2m+1}(I * y)) = -1`. -/
theorem re_eval_leonardoPoly_odd_mul_I (m : ℕ) (y : ℝ) :
    ((leonardoPoly ℂ (2 * m + 1)).eval ((y : ℂ) * Complex.I)).re = -1 := by
  rw [leonardoPoly_eq_sum ℂ (2 * m + 1)]
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hdiv, eval_sub, eval_one, eval_mul, eval_ofNat, eval_finsetSum, Complex.sub_re,
    Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
    Complex.re_sum]
  have hzero :
      (∑ j ∈ Finset.range (m + 1),
        ((C ((2 * m + 1 - j).choose j : ℂ) *
          X ^ (2 * m + 1 - 2 * j)).eval ((y : ℂ) * Complex.I)).re) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hexp : 2 * m + 1 - 2 * j = 2 * (m - j) + 1 := by omega
    rw [eval_mul, eval_C, eval_pow, eval_X, hexp, mul_pow]
    rw [pow_add Complex.I (2 * (m - j)) 1, pow_one, pow_mul Complex.I 2 (m - j), Complex.I_sq]
    have hreal :
        (((2 * m + 1 - j).choose j : ℂ) * ((y : ℂ) ^ (2 * (m - j) + 1) *
          ((-1 : ℂ) ^ (m - j) * Complex.I))) =
        ((((2 * m + 1 - j).choose j : ℝ) * y ^ (2 * (m - j) + 1) *
          (-1 : ℝ) ^ (m - j) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hreal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hzero]
  norm_num

/-- For every `m : ℕ`, `L_{2m+1}` has no purely imaginary zero `I * y` (`y : ℝ`). -/
theorem odd_no_imaginary_zero (m : ℕ) (y : ℝ) :
    (leonardoPoly ℂ (2 * m + 1)).eval ((y : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  rw [re_eval_leonardoPoly_odd_mul_I, Complex.zero_re] at hre
  norm_num at hre

/-- For every `m : ℕ`, any complex number `z` with `z.re = 0` is not a zero of `L_{2m+1}`. -/
theorem odd_no_zero_of_re_eq_zero (m : ℕ) {z : ℂ} (hz : z.re = 0) :
    (leonardoPoly ℂ (2 * m + 1)).eval z ≠ 0 := by
  have hz_eq : z = (z.im : ℂ) * Complex.I := Complex.ext (by simp [hz]) (by simp)
  rw [hz_eq]
  exact odd_no_imaginary_zero m z.im

/-! ### Purely imaginary zeros in even degrees -/

private noncomputable def chebyshevAngle (m j : ℕ) : ℝ :=
  ((j : ℝ) + 1 / 2) * Real.pi / (2 * m + 1)

private noncomputable def chebyshevNode (m j : ℕ) : ℝ :=
  Real.cos (chebyshevAngle m j)

private lemma chebyshevAngle_pos (m j : ℕ) : 0 < chebyshevAngle m j := by
  rw [chebyshevAngle]
  positivity

private lemma chebyshevAngle_lt_pi {m j : ℕ} (hj : j ≤ 2 * m) :
    chebyshevAngle m j < Real.pi := by
  rw [chebyshevAngle, div_lt_iff₀' (by positivity)]
  have hjR : (j : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hj
  nlinarith [Real.pi_pos]

private lemma chebyshevAngle_strictMono (m : ℕ) : StrictMono (chebyshevAngle m) := by
  intro j₁ j₂ hj
  rw [chebyshevAngle, chebyshevAngle, div_lt_div_iff_of_pos_right (by positivity)]
  have hjR : (j₁ : ℝ) < (j₂ : ℝ) := by exact_mod_cast hj
  nlinarith [Real.pi_pos]

private lemma chebyshevNode_strictAntiOn (m : ℕ) :
    ∀ ⦃j₁ j₂ : ℕ⦄, j₁ ≤ 2 * m → j₂ ≤ 2 * m → j₁ < j₂ →
      chebyshevNode m j₂ < chebyshevNode m j₁ := by
  intro j₁ j₂ hj₁ hj₂ hlt
  refine Real.strictAntiOn_cos ⟨(chebyshevAngle_pos m j₁).le, (chebyshevAngle_lt_pi hj₁).le⟩
    ⟨(chebyshevAngle_pos m j₂).le, (chebyshevAngle_lt_pi hj₂).le⟩
    (chebyshevAngle_strictMono m hlt)

private lemma chebyshevNode_antitone (m : ℕ) :
    ∀ ⦃j₁ j₂ : ℕ⦄, j₁ ≤ 2 * m → j₂ ≤ 2 * m → j₁ ≤ j₂ →
      chebyshevNode m j₂ ≤ chebyshevNode m j₁ := by
  intro j₁ j₂ hj₁ hj₂ hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (chebyshevNode_strictAntiOn m hj₁ hj₂ hlt).le

private lemma chebyshevNode_lt_one (m : ℕ) : chebyshevNode m 0 < 1 := by
  rw [chebyshevNode, ← Real.cos_zero]
  exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
    ⟨(chebyshevAngle_pos m 0).le, (chebyshevAngle_lt_pi (Nat.zero_le _)).le⟩
    (chebyshevAngle_pos m 0)

private lemma chebyshevNode_self (m : ℕ) : chebyshevNode m m = 0 := by
  rw [chebyshevNode, chebyshevAngle, ← Real.cos_pi_div_two]
  congr 1
  have hden : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  field_simp

private lemma eval_chebyshevU_chebyshevNode {m j : ℕ} (hj : j ≤ 2 * m) :
    (Chebyshev.U ℝ (2 * m)).eval (chebyshevNode m j) =
      (-1 : ℝ) ^ j / Real.sin (chebyshevAngle m j) := by
  have hsin_pos : 0 < Real.sin (chebyshevAngle m j) :=
    Real.sin_pos_of_pos_of_lt_pi (chebyshevAngle_pos m j) (chebyshevAngle_lt_pi hj)
  refine eq_div_of_mul_eq hsin_pos.ne' ?_
  have hcos := Chebyshev.U_real_cos (chebyshevAngle m j) (2 * m)
  have harg : (2 * (m : ℝ) + 1) * chebyshevAngle m j =
      (j : ℝ) * Real.pi + Real.pi / 2 := by
    rw [chebyshevAngle]
    have hden : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [chebyshevNode]
  change (Chebyshev.U ℝ (2 * (m : ℤ))).eval (Real.cos (chebyshevAngle m j)) *
    Real.sin (chebyshevAngle m j) = (-1 : ℝ) ^ j
  rw [hcos]
  push_cast
  rw [harg, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]

private lemma exists_root_chebyshevU_sub_half (m j : ℕ) (hj : j < 2 * m) :
    ∃ s ∈ Set.Ioo (chebyshevNode m (j + 1)) (chebyshevNode m j),
      (Chebyshev.U ℝ (2 * m)).eval s - (-1 : ℝ) ^ m / 2 = 0 := by
  let H : ℝ → ℝ := fun t ↦ (Chebyshev.U ℝ (2 * m)).eval t - (-1 : ℝ) ^ m / 2
  let G : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ j * H t
  have hG_cont : Continuous G :=
    continuous_const.mul ((Chebyshev.U ℝ (2 * m)).continuous.sub continuous_const)
  have hsin_j : 0 < Real.sin (chebyshevAngle m j) :=
    Real.sin_pos_of_pos_of_lt_pi (chebyshevAngle_pos m j) (chebyshevAngle_lt_pi hj.le)
  have hsin_j1 : 0 < Real.sin (chebyshevAngle m (j + 1)) :=
    Real.sin_pos_of_pos_of_lt_pi (chebyshevAngle_pos m (j + 1)) (chebyshevAngle_lt_pi hj)
  have h1_j : 1 ≤ 1 / Real.sin (chebyshevAngle m j) :=
    one_le_one_div hsin_j (Real.sin_le_one _)
  have h1_j1 : 1 ≤ 1 / Real.sin (chebyshevAngle m (j + 1)) :=
    one_le_one_div hsin_j1 (Real.sin_le_one _)
  have hpow_succ : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (j + 1) = -1 := by
    rw [← pow_add, show j + (j + 1) = 2 * j + 1 from by omega, pow_add, pow_mul, neg_one_sq,
      one_pow, one_mul, pow_one]
  have hpow_self : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hG_left : G (chebyshevNode m (j + 1)) < 0 := by
    simp only [G, H, eval_chebyshevU_chebyshevNode hj]
    calc
      (-1 : ℝ) ^ j * ((-1 : ℝ) ^ (j + 1) / Real.sin (chebyshevAngle m (j + 1)) -
          (-1 : ℝ) ^ m / 2)
        = -(1 / Real.sin (chebyshevAngle m (j + 1))) - (-1 : ℝ) ^ j * ((-1 : ℝ) ^ m / 2) := by
          rw [mul_sub, ← mul_div_assoc, ← mul_div_assoc, hpow_succ, neg_div]
      _ ≤ -1 + 1 / 2 := by
          have h2 : -1 / 2 ≤ (-1 : ℝ) ^ j * ((-1 : ℝ) ^ m / 2) := by
            rcases neg_one_pow_eq_or ℝ j with hj_eq | hj_eq <;>
              rcases neg_one_pow_eq_or ℝ m with hm_eq | hm_eq <;>
              rw [hj_eq, hm_eq] <;> norm_num
          linarith
      _ < 0 := by norm_num
  have hG_right : 0 < G (chebyshevNode m j) := by
    simp only [G, H, eval_chebyshevU_chebyshevNode hj.le]
    calc
      (0 : ℝ) < 1 - 1 / 2 := by norm_num
      _ ≤ 1 / Real.sin (chebyshevAngle m j) - (-1 : ℝ) ^ j * ((-1 : ℝ) ^ m / 2) := by
          have h2 : (-1 : ℝ) ^ j * ((-1 : ℝ) ^ m / 2) ≤ 1 / 2 := by
            rcases neg_one_pow_eq_or ℝ j with hj_eq | hj_eq <;>
              rcases neg_one_pow_eq_or ℝ m with hm_eq | hm_eq <;>
              rw [hj_eq, hm_eq] <;> norm_num
          linarith
      _ = (-1 : ℝ) ^ j * ((-1 : ℝ) ^ j / Real.sin (chebyshevAngle m j) - (-1 : ℝ) ^ m / 2) := by
          rw [mul_sub, ← mul_div_assoc, ← mul_div_assoc, hpow_self]
  have hlt_node : chebyshevNode m (j + 1) < chebyshevNode m j :=
    chebyshevNode_strictAntiOn m hj.le hj (Nat.lt_succ_self j)
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Ioo hlt_node.le hG_cont.continuousOn
    ⟨hG_left, hG_right⟩
  refine ⟨s, hs_mem, ?_⟩
  exact mul_eq_zero.mp hs_eq |>.resolve_left (pow_ne_zero j (by norm_num))

/-- Existence of `m` strictly increasing positive roots in `(0, 1)` of
`U_{2m}(t) = (-1)^m / 2`. -/
theorem exists_chebyshev_pos_roots (m : ℕ) :
    ∃ s : Fin m → ℝ,
      (∀ k : Fin m, (Chebyshev.U ℝ (2 * m)).eval (s k) = (-1 : ℝ) ^ m / 2) ∧
      (∀ (hm : 1 ≤ m), 0 < s ⟨0, hm⟩) ∧
      StrictMono s ∧
      (∀ k : Fin m, s k < 1) := by
  have hex : ∀ k : Fin m,
      ∃ x ∈ Set.Ioo (chebyshevNode m (m - k.1)) (chebyshevNode m (m - 1 - k.1)),
        (Chebyshev.U ℝ (2 * m)).eval x - (-1 : ℝ) ^ m / 2 = 0 := by
    intro k
    have h := exists_root_chebyshevU_sub_half m (m - 1 - k.1) (by omega)
    have hidx : m - 1 - k.1 + 1 = m - k.1 := by omega
    rwa [hidx] at h
  let s : Fin m → ℝ := fun k ↦ Classical.choose (hex k)
  have hs_mem : ∀ k : Fin m,
      s k ∈ Set.Ioo (chebyshevNode m (m - k.1)) (chebyshevNode m (m - 1 - k.1)) :=
    fun k ↦ (Classical.choose_spec (hex k)).1
  have hs_eval : ∀ k : Fin m, (Chebyshev.U ℝ (2 * m)).eval (s k) = (-1 : ℝ) ^ m / 2 :=
    fun k ↦ sub_eq_zero.mp (Classical.choose_spec (hex k)).2
  have hs_pos : ∀ (hm : 1 ≤ m), 0 < s ⟨0, hm⟩ := by
    intro hm
    have h := (hs_mem ⟨0, hm⟩).1
    simp only [Nat.sub_zero, chebyshevNode_self] at h
    exact h
  have hs_mono : StrictMono s := by
    intro k₁ k₂ hk
    have h1 := (hs_mem k₁).2
    have h2 := (hs_mem k₂).1
    have hle : m - k₂.1 ≤ m - 1 - k₁.1 := by omega
    have hnode : chebyshevNode m (m - 1 - k₁.1) ≤ chebyshevNode m (m - k₂.1) :=
      chebyshevNode_antitone m (by omega) (by omega) hle
    exact h1.trans_le (hnode.trans_lt h2).le
  have hs_lt : ∀ k : Fin m, s k < 1 := by
    intro k
    have h := (hs_mem k).2
    have hnode : chebyshevNode m (m - 1 - k.1) ≤ chebyshevNode m 0 :=
      chebyshevNode_antitone m (Nat.zero_le _) (by omega) (Nat.zero_le _)
    exact h.trans_le (hnode.trans_lt (chebyshevNode_lt_one m)).le
  exact ⟨s, hs_eval, hs_pos, hs_mono, hs_lt⟩

end Papers.arxiv_2610_14080

@[expose] public section

namespace Papers.arxiv_2610_14080

open Polynomial

/-- The strictly increasing positive imaginary parts `0 < μ_0 < ... < μ_{m-1} < 2` of the
purely imaginary zeros of `L_{2m}` for `m ≥ 1`. -/
noncomputable def leonardoEvenImagParts (m : ℕ) (k : Fin m) : ℝ :=
  2 * Classical.choose (exists_chebyshev_pos_roots m) k

end Papers.arxiv_2610_14080

public section

namespace Papers.arxiv_2610_14080

open Polynomial

private lemma eval_chebyshevU_leonardoEvenImagParts (m : ℕ) (k : Fin m) :
    (Chebyshev.U ℝ (2 * m)).eval (leonardoEvenImagParts m k / 2) = (-1 : ℝ) ^ m / 2 := by
  have h := (Classical.choose_spec (exists_chebyshev_pos_roots m)).1 k
  have hdiv : leonardoEvenImagParts m k / 2 =
      Classical.choose (exists_chebyshev_pos_roots m) k := by
    rw [leonardoEvenImagParts]
    ring
  rw [hdiv]
  exact h

/-- For `m ≥ 1`, the smallest positive imaginary part `leonardoEvenImagParts m ⟨0, hm⟩` is
strictly positive. -/
theorem leonardoEvenImagParts_zero_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < leonardoEvenImagParts m ⟨0, hm⟩ := by
  have h := (Classical.choose_spec (exists_chebyshev_pos_roots m)).2.1 hm
  rw [leonardoEvenImagParts]
  exact mul_pos two_pos h

/-- For every `m : ℕ`, `leonardoEvenImagParts m` is strictly increasing on `Fin m`. -/
theorem strictMono_leonardoEvenImagParts (m : ℕ) :
    StrictMono (leonardoEvenImagParts m) := by
  intro k₁ k₂ hk
  have h := (Classical.choose_spec (exists_chebyshev_pos_roots m)).2.2.1 hk
  rw [leonardoEvenImagParts, leonardoEvenImagParts]
  exact mul_lt_mul_of_pos_left h two_pos

/-- Every positive imaginary part `leonardoEvenImagParts m k` satisfies
`leonardoEvenImagParts m k < 2`. -/
theorem leonardoEvenImagParts_lt_two {m : ℕ} (k : Fin m) :
    leonardoEvenImagParts m k < 2 := by
  have h := (Classical.choose_spec (exists_chebyshev_pos_roots m)).2.2.2 k
  rw [leonardoEvenImagParts]
  linarith

private lemma leonardoEvenImagParts_pos {m : ℕ} (k : Fin m) :
    0 < leonardoEvenImagParts m k := by
  rcases m with _ | n
  · exact Fin.elim0 k
  · have hm : 1 ≤ n + 1 := Nat.succ_pos n
    exact (leonardoEvenImagParts_zero_pos hm).trans_le
      ((strictMono_leonardoEvenImagParts (n + 1)).monotone (Fin.zero_le k))

private lemma eval_leonardoPoly_even_mul_I (m : ℕ) (k : Fin m) :
    (leonardoPoly ℂ (2 * m)).eval ((leonardoEvenImagParts m k : ℂ) * Complex.I) = 0 := by
  rw [leonardoPoly_eval_eq_chebyshevU]
  have hdiv : (leonardoEvenImagParts m k : ℂ) * Complex.I / (2 * Complex.I) =
      ((leonardoEvenImagParts m k / 2 : ℝ) : ℂ) := by
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    push_cast
    field_simp
  rw [hdiv]
  change 2 * Complex.I ^ (2 * m) *
    (Chebyshev.U ℂ ((2 * m : ℕ) : ℤ)).eval ((leonardoEvenImagParts m k / 2 : ℝ) : ℂ) - 1 = 0
  rw [← Chebyshev.complex_ofReal_eval_U]
  change 2 * Complex.I ^ (2 * m) *
    (((Chebyshev.U ℝ (2 * m)).eval (leonardoEvenImagParts m k / 2) : ℝ) : ℂ) - 1 = 0
  rw [eval_chebyshevU_leonardoEvenImagParts]
  have hI : Complex.I ^ (2 * m) = (-1 : ℂ) ^ m := by
    rw [pow_mul, Complex.I_sq]
  rw [hI]
  push_cast
  have hpow : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    2 * (-1 : ℂ) ^ m * ((-1 : ℂ) ^ m / 2) - 1
      = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * (2 / 2) - 1 := by ring
    _ = 1 * 1 - 1 := by rw [hpow, div_self two_ne_zero]
    _ = 0 := by norm_num

private lemma eval_leonardoPoly_even_neg_mul_I (m : ℕ) (k : Fin m) :
    (leonardoPoly ℂ (2 * m)).eval (-(leonardoEvenImagParts m k : ℂ) * Complex.I) = 0 := by
  rw [leonardoPoly_eval_eq_chebyshevU]
  have hdiv : -(leonardoEvenImagParts m k : ℂ) * Complex.I / (2 * Complex.I) =
      ((-(leonardoEvenImagParts m k / 2) : ℝ) : ℂ) := by
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    push_cast
    field_simp
  rw [hdiv]
  change 2 * Complex.I ^ (2 * m) *
    (Chebyshev.U ℂ ((2 * m : ℕ) : ℤ)).eval
      ((-(leonardoEvenImagParts m k / 2) : ℝ) : ℂ) - 1 = 0
  rw [← Chebyshev.complex_ofReal_eval_U]
  change 2 * Complex.I ^ (2 * m) *
    (((Chebyshev.U ℝ (2 * m)).eval (-(leonardoEvenImagParts m k / 2)) : ℝ) : ℂ) - 1 = 0
  have hUneg : (Chebyshev.U ℝ (2 * m)).eval (-(leonardoEvenImagParts m k / 2)) =
      (Chebyshev.U ℝ (2 * m)).eval (leonardoEvenImagParts m k / 2) := by
    simpa using Chebyshev.U_eval_neg ℝ (2 * m) (leonardoEvenImagParts m k / 2)
  rw [hUneg, eval_chebyshevU_leonardoEvenImagParts]
  have hI : Complex.I ^ (2 * m) = (-1 : ℂ) ^ m := by
    rw [pow_mul, Complex.I_sq]
  rw [hI]
  push_cast
  have hpow : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    2 * (-1 : ℂ) ^ m * ((-1 : ℂ) ^ m / 2) - 1
      = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * (2 / 2) - 1 := by ring
    _ = 1 * 1 - 1 := by rw [hpow, div_self two_ne_zero]
    _ = 0 := by norm_num

private lemma roots_leonardoPoly_even_eq_finset {m : ℕ} (hm : 1 ≤ m) :
    ∃ S : Finset ℂ,
      (leonardoPoly ℂ (2 * m)).roots = S.val ∧
      (∀ z : ℂ, z ∈ S ↔
        (∃ k : Fin m, (leonardoEvenImagParts m k : ℂ) * Complex.I = z) ∨
        (∃ k : Fin m, -(leonardoEvenImagParts m k : ℂ) * Complex.I = z)) := by
  classical
  let f : Fin m ⊕ Fin m → ℂ :=
    Sum.elim
      (fun k ↦ (leonardoEvenImagParts m k : ℂ) * Complex.I)
      (fun k ↦ -(leonardoEvenImagParts m k : ℂ) * Complex.I)
  have hf_inj : Function.Injective f := by
    rintro (k₁ | k₁) (k₂ | k₂) h
    · have him := congrArg Complex.im h
      simp only [f, Sum.elim_inl, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] at him
      exact congrArg Sum.inl ((strictMono_leonardoEvenImagParts m).injective him)
    · have him := congrArg Complex.im h
      simp only [f, Sum.elim_inl, Sum.elim_inr, neg_mul, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero,
        Complex.neg_im] at him
      exfalso
      linarith [leonardoEvenImagParts_pos k₁, leonardoEvenImagParts_pos k₂]
    · have him := congrArg Complex.im h
      simp only [f, Sum.elim_inl, Sum.elim_inr, neg_mul, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero,
        Complex.neg_im] at him
      exfalso
      linarith [leonardoEvenImagParts_pos k₁, leonardoEvenImagParts_pos k₂]
    · have him := congrArg Complex.im h
      simp only [f, Sum.elim_inr, neg_mul, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero,
        neg_inj] at him
      exact congrArg Sum.inr ((strictMono_leonardoEvenImagParts m).injective him)
  let S : Finset ℂ := Finset.univ.image f
  have hS_card : S.card = 2 * m := by
    rw [Finset.card_image_of_injective Finset.univ hf_inj, Finset.card_univ,
      Fintype.card_sum, Fintype.card_fin, two_mul]
  have hS_eval : ∀ z ∈ S, (leonardoPoly ℂ (2 * m)).eval z = 0 := by
    intro z hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨(k | k), _, rfl⟩
    · exact eval_leonardoPoly_even_mul_I m k
    · exact eval_leonardoPoly_even_neg_mul_I m k
  have hdeg : (leonardoPoly ℂ (2 * m)).natDegree ≤ S.card := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hm
    have h2m : 2 * m = (2 * n + 1) + 1 := by omega
    rw [h2m, natDegree_leonardoPoly_succ, ← h2m, hS_card]
  have hroots : (leonardoPoly ℂ (2 * m)).roots = S.val :=
    roots_eq_of_natDegree_le_card_of_ne_zero hS_eval hdeg (leonardoPoly_ne_zero ℂ (2 * m))
  refine ⟨S, hroots, fun z ↦ ?_⟩
  simp only [S, Finset.mem_image, Finset.mem_univ, true_and, Sum.exists, f, Sum.elim_inl,
    Sum.elim_inr]

/-- Complete characterization of the complex zero set of `L_{2m}` (`m ≥ 1`) in terms of
`leonardoEvenImagParts m`. -/
theorem zeroSet_leonardoPoly_even {m : ℕ} (hm : 1 ≤ m) :
    {z : ℂ | (leonardoPoly ℂ (2 * m)).eval z = 0} =
      (Set.range fun k : Fin m ↦ (leonardoEvenImagParts m k : ℂ) * Complex.I) ∪
        (Set.range fun k : Fin m ↦ -(leonardoEvenImagParts m k : ℂ) * Complex.I) := by
  obtain ⟨S, hroots, hmem⟩ := roots_leonardoPoly_even_eq_finset hm
  ext z
  have hz_roots : (leonardoPoly ℂ (2 * m)).eval z = 0 ↔ z ∈ S := by
    rw [← IsRoot.def, ← mem_roots (leonardoPoly_ne_zero ℂ (2 * m)), hroots, Finset.mem_val]
  exact hz_roots.trans (hmem z)

/-- For every `m ≥ 1`, there exist `0 < μ_0 < μ_1 < ... < μ_{m-1} < 2` such that the zero set
of `L_{2m}` in `ℂ` is `{± I * μ_0, ..., ± I * μ_{m-1}}`. -/
theorem even_all_imaginary_zeros {m : ℕ} (hm : 1 ≤ m) :
    ∃ μ : Fin m → ℝ,
      0 < μ ⟨0, hm⟩ ∧
      StrictMono μ ∧
      (∀ k : Fin m, μ k < 2) ∧
      {z : ℂ | (leonardoPoly ℂ (2 * m)).eval z = 0} =
        (Set.range fun k : Fin m ↦ (μ k : ℂ) * Complex.I) ∪
          (Set.range fun k : Fin m ↦ -(μ k : ℂ) * Complex.I) :=
  ⟨leonardoEvenImagParts m, leonardoEvenImagParts_zero_pos hm,
    strictMono_leonardoEvenImagParts m, fun k ↦ leonardoEvenImagParts_lt_two k,
    zeroSet_leonardoPoly_even hm⟩

/-- For every `m ≥ 1`, every complex zero `z` of `L_{2m}` is purely imaginary (`z.re = 0`) with
`|z.im| < 2`. -/
theorem even_zero_re_eq_zero_and_abs_im_lt_two {m : ℕ} (hm : 1 ≤ m) {z : ℂ}
    (hz : (leonardoPoly ℂ (2 * m)).eval z = 0) :
    z.re = 0 ∧ |z.im| < 2 := by
  obtain ⟨S, hroots, hmem⟩ := roots_leonardoPoly_even_eq_finset hm
  have hzS : z ∈ S := by
    rw [← Finset.mem_val, ← hroots, mem_roots (leonardoPoly_ne_zero ℂ (2 * m))]
    exact hz
  rcases (hmem z).mp hzS with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨by simp, ?_⟩
    simpa [abs_of_pos (leonardoEvenImagParts_pos k)] using leonardoEvenImagParts_lt_two k
  · refine ⟨by simp, ?_⟩
    simpa [abs_of_pos (leonardoEvenImagParts_pos k)] using leonardoEvenImagParts_lt_two k

/-- For every `m ≥ 1`, every complex zero of `L_{2m}` is simple (`rootMultiplicity = 1`). -/
theorem even_zero_simple {m : ℕ} (hm : 1 ≤ m) {z : ℂ}
    (hz : (leonardoPoly ℂ (2 * m)).eval z = 0) :
    rootMultiplicity z (leonardoPoly ℂ (2 * m)) = 1 := by
  classical
  obtain ⟨S, hroots, _⟩ := roots_leonardoPoly_even_eq_finset hm
  have hzS : z ∈ S := by
    rw [← Finset.mem_val, ← hroots, mem_roots (leonardoPoly_ne_zero ℂ (2 * m))]
    exact hz
  rw [← count_roots, hroots, Multiset.count_eq_one_of_mem S.nodup hzS]

/-! ### Remaining nonreal zeros in odd degrees -/

/-- For every `m ≥ 1`, removing the unique positive real zero `leonardoPosRoot (2 * m + 1)` from
the complex roots of `L_{2m+1}` leaves a multiset of `2 * m` nonreal zeros, each having nonzero
real and imaginary parts, and occurring in complex conjugate pairs with multiplicity. -/
theorem odd_remaining_zeros {m : ℕ} (hm : 1 ≤ m) :
    let remRoots :=
      (leonardoPoly ℂ (2 * m + 1)).roots.erase (leonardoPosRoot (2 * m + 1) : ℂ)
    remRoots.card = 2 * m ∧
      (∀ z ∈ remRoots, z.re ≠ 0 ∧ z.im ≠ 0) ∧
      (∀ z : ℂ, remRoots.count (starRingEnd ℂ z) = remRoots.count z) := by
  classical
  rcases m with _ | n
  · omega
  intro remRoots
  set p := leonardoPoly ℂ (2 * (n + 1) + 1)
  set r : ℂ := (leonardoPosRoot (2 * (n + 1) + 1) : ℂ)
  have hp : p ≠ 0 := leonardoPoly_ne_zero ℂ (2 * (n + 1) + 1)
  have hr_evalR :
      (leonardoPoly ℝ (2 * (n + 1) + 1)).eval (leonardoPosRoot (2 * (n + 1) + 1)) = 0 :=
    eval_leonardoPosRoot ⟨n + 1, rfl⟩
  have hr_evalC : p.eval r = 0 := by
    change (leonardoPoly ℂ (2 * (n + 1) + 1)).eval (leonardoPosRoot (2 * (n + 1) + 1) : ℂ) = 0
    rw [← map_leonardoPoly (algebraMap ℝ ℂ) (2 * (n + 1) + 1), eval_map, ← Complex.coe_algebraMap,
      eval₂_at_apply, hr_evalR, map_zero]
  have hr_mem : r ∈ p.roots := (mem_roots hp).mpr hr_evalC
  have hcard_roots : p.roots.card = 2 * (n + 1) + 1 := by
    rw [← Splits.natDegree_eq_card_roots (IsAlgClosed.splits p)]
    exact natDegree_leonardoPoly_succ ℂ (2 * (n + 1))
  have hcard : remRoots.card = 2 * (n + 1) := by
    rw [Multiset.card_erase_of_mem hr_mem, hcard_roots, Nat.pred_succ]
  have hr_simple : rootMultiplicity r p = 1 :=
    (odd_real_zero_simple hr_evalR).2
  have hr_not_mem : r ∉ remRoots := by
    rw [← Multiset.count_eq_zero, Multiset.count_erase_self, count_roots, hr_simple]
  have hprops : ∀ z ∈ remRoots, z.re ≠ 0 ∧ z.im ≠ 0 := by
    intro z hz
    have hzne : z ≠ r := fun h ↦ hr_not_mem (h ▸ hz)
    have hz_mem : z ∈ p.roots := Multiset.mem_of_le (Multiset.erase_le r p.roots) hz
    have hz_eval : p.eval z = 0 := (mem_roots hp).mp hz_mem
    refine ⟨?_, ?_⟩
    · intro hz_re
      exact odd_no_zero_of_re_eq_zero (n + 1) hz_re hz_eval
    · intro hz_im
      have hz_real : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz_im])
      have hevR : (leonardoPoly ℝ (2 * (n + 1) + 1)).eval z.re = 0 := by
        have h1 : (((leonardoPoly ℝ (2 * (n + 1) + 1)).eval z.re : ℝ) : ℂ) = 0 := by
          rw [← Complex.coe_algebraMap, ← eval₂_at_apply, ← eval_map,
            map_leonardoPoly (algebraMap ℝ ℂ) (2 * (n + 1) + 1), Complex.coe_algebraMap,
            ← hz_real]
          exact hz_eval
        exact Complex.ofReal_eq_zero.mp h1
      have heq : leonardoPosRoot (2 * (n + 1) + 1) = z.re :=
        leonardoPosRoot_eq_of_eval_eq_zero ⟨n + 1, rfl⟩ hevR
      exact hzne (hz_real.trans (congrArg Complex.ofReal heq.symm))
  have hconj : ∀ z : ℂ, remRoots.count (starRingEnd ℂ z) = remRoots.count z := by
    intro z
    have hmap : p.map (starRingEnd ℂ) = p := by
      change (leonardoPoly ℂ (2 * (n + 1) + 1)).map (starRingEnd ℂ) =
        leonardoPoly ℂ (2 * (n + 1) + 1)
      rw [← map_leonardoPoly (algebraMap ℝ ℂ) (2 * (n + 1) + 1), Polynomial.map_map]
      congr 1
      ext x
      simp
    have hmult : rootMultiplicity (starRingEnd ℂ z) p = rootMultiplicity z p := by
      have h := eq_rootMultiplicity_map (RingHom.injective (starRingEnd ℂ)) z (p := p)
      rw [hmap] at h
      exact h.symm
    have hcount_p : p.roots.count (starRingEnd ℂ z) = p.roots.count z := by
      rw [count_roots, count_roots, hmult]
    have hr_conj : starRingEnd ℂ r = r := Complex.conj_ofReal _
    by_cases hzr : z = r
    · subst hzr
      rw [hr_conj, Multiset.count_erase_self]
    · have hne : starRingEnd ℂ z ≠ r := by
        intro h
        apply hzr
        calc
          z = starRingEnd ℂ (starRingEnd ℂ z) := (Complex.conj_conj z).symm
          _ = starRingEnd ℂ r := congrArg (starRingEnd ℂ) h
          _ = r := hr_conj
      rw [Multiset.count_erase_of_ne hne, Multiset.count_erase_of_ne hzr, hcount_p]
  exact ⟨hcard, hprops, hconj⟩

end Papers.arxiv_2610_14080
