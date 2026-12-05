module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geno Nikolov, "An inequality for Jacobi
   polynomials: a complement to Finite Increment Theorem", arXiv:2606.25468,
   https://arxiv.org/abs/2606.25468. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25468.ChebyshevFIT

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Chebyshev Refinement of the Robertson and Askey--Gasper Inequalities

Formalizes Theorem A (`\eqref{e1.1}`--`\eqref{e1.2}`) and its consequences from Section 1
(lines 77--106) of Geno Nikolov, *An inequality for Jacobi polynomials: a complement to Finite
Increment Theorem* (`arXiv:2606.25468`,
`Complement-to-FIT-Jacobi.tex`):

1. **Refinement constant and residual** (`chebyshevRefinementConst`, `chebyshevRefinementResidual`):
   definitions, parity formulas, sharp bounds `1 / 2 < chebyshevRefinementConst n < 1` for
   `4 ≤ n`, analytic derivative bridge (`chebyshevRefinementResidual_eq_deriv`), and
   `hasDerivAt_chebyshevRefinementResidual`.
2. **Low-degree exact identities and parameter monotonicity**: vanishing for `n = 1` (arbitrary
   parameter `a`), `n = 2`, and `n = 3` (at `a = chebyshevRefinementConst n`), endpoint values
   at `±1`, and antitonicity in `a` on `[-1, 1]`.
3. **Bridge to Theorem B on `[0, 1]`**: the algebraic identity
   `(n : ℝ) ^ 2 * chebyshevRefinementResidual n 1 x = (1 + x) * chebyshevFitResidual n x`,
   yielding `chebyshevRefinementResidual_one_nonneg` (`3 ≤ n`, `x ∈ [0, 1]`) and
   `chebyshevRefinementResidual_pos_on_Ico_zero_one` (`4 ≤ n`, `x ∈ [0, 1)`).
4. **Elementary proof of Theorem A (`4 ≤ n` on `[-1, 1]`)**:
   - On `(x₀, 0]`: critical-point elimination via the Chebyshev ODE and compactness on `[x₀, 0]`.
   - On `[-1, x₀)`: trigonometric identity `x = -cos φ` (`d = φ₀ - φ`, `u = n * d`), uniform
     lower bounds on `(0, π / n)` for even `n ≥ 4`, and three-regime bounds on `(0, π / (2n)]`,
     `[π / (2n), π / n]`, and `(π / n, 2π / n)` for odd `n ≥ 5`.
5. **Headline results and consequences**: `chebyshevRefinementResidual_nonneg` (`1 ≤ n`),
   `chebyshevRefinementResidual_ge` (`4 ≤ n`, `\eqref{e1.1}`), exact equality characterizations
   `chebyshevRefinementResidual_eq_zero_iff_even` and `chebyshevRefinementResidual_eq_zero_iff_odd`,
   sharpness `chebyshevRefinementConst_optimal`, specializations `robertson_chebyshev_ineq`
   (`a = 0`) and `askey_gasper_chebyshev_ineq` (`a = 1 / 2`), and concrete `n = 4, 5` witnesses.

## Main declarations

* Constant & bounds: `chebyshevRefinementConst`, `chebyshevRefinementConst_def`,
  `chebyshevRefinementConst_even`, `chebyshevRefinementConst_odd`,
  `half_lt_chebyshevRefinementConst`, `chebyshevRefinementConst_lt_one`.
* Residual, calculus & low degrees: `chebyshevRefinementResidual`,
  `chebyshevRefinementResidual_def`, `chebyshevRefinementResidual_eq_deriv`,
  `hasDerivAt_chebyshevRefinementResidual`, `chebyshevRefinementResidual_one`,
  `chebyshevRefinementResidual_two`, `chebyshevRefinementResidual_three`,
  `chebyshevRefinementResidual_eval_one`, `chebyshevRefinementResidual_eval_neg_one_even`,
  `chebyshevRefinementResidual_eval_neg_one_odd`, `chebyshevRefinementResidual_antitone_param`.
* Bridge to Theorem B: `sq_mul_chebyshevRefinementResidual_one`,
  `chebyshevRefinementResidual_one_nonneg`, `chebyshevRefinementResidual_pos_on_Ico_zero_one`.
* Theorem A, optimality & consequences: `chebyshevRefinementResidual_pos`,
  `chebyshevRefinementResidual_nonneg`, `chebyshevRefinementResidual_ge`,
  `chebyshevRefinementResidual_eq_zero_iff_even`, `chebyshevRefinementResidual_eq_zero_iff_odd`,
  `chebyshevRefinementConst_optimal`, `robertson_chebyshev_ineq`,
  `askey_gasper_chebyshev_ineq`, `chebyshevRefinement_witness_four`,
  `chebyshevRefinement_witness_five`, `chebyshevRefinement_sharpness_witness`.

## Source correspondence

* `Complement-to-FIT-Jacobi.tex`: Section 1 (lines 77--106),
  Theorem A (`\eqref{e1.1}`--`\eqref{e1.2}`), Robertson and Askey--Gasper inequalities,
  low-degree identities `n = 1, 2, 3`, and the `a = 1` specialization on `[0, 1]` leading to
  Theorem B.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Polynomial

namespace Papers.arxiv_2606_25468

open Polynomial Polynomial.Chebyshev

/-! ### Section 1: Refinement Constant `a(n)` and Basic Bounds -/

/-- Optimal constant `a(n)` in the Chebyshev refinement inequality:
`(1 + cos (π / n))⁻¹` if `n` is even, and `(1 + cos (2 * π / n))⁻¹` if `n` is odd. -/
@[expose] def chebyshevRefinementConst (n : ℕ) : ℝ :=
  if Even n then (1 + Real.cos (Real.pi / n))⁻¹
  else (1 + Real.cos (2 * Real.pi / n))⁻¹

/-- Definitional expansion of `chebyshevRefinementConst`. -/
theorem chebyshevRefinementConst_def (n : ℕ) :
    chebyshevRefinementConst n =
      if Even n then (1 + Real.cos (Real.pi / n))⁻¹
      else (1 + Real.cos (2 * Real.pi / n))⁻¹ :=
  rfl

/-- Parity specialization of `chebyshevRefinementConst` for even `n`. -/
theorem chebyshevRefinementConst_even {n : ℕ} (hn : Even n) :
    chebyshevRefinementConst n = (1 + Real.cos (Real.pi / n))⁻¹ := by
  simp [chebyshevRefinementConst_def, hn]

/-- Parity specialization of `chebyshevRefinementConst` for odd `n`. -/
theorem chebyshevRefinementConst_odd {n : ℕ} (hn : Odd n) :
    chebyshevRefinementConst n = (1 + Real.cos (2 * Real.pi / n))⁻¹ := by
  simp [chebyshevRefinementConst_def, Nat.not_even_iff_odd.mpr hn]

private def critAngle (n : ℕ) : ℝ :=
  if Even n then Real.pi / (n : ℝ) else 2 * Real.pi / (n : ℝ)

private def critPoint (n : ℕ) : ℝ :=
  -Real.cos (critAngle n)

private lemma chebyshevRefinementConst_eq_inv (n : ℕ) :
    chebyshevRefinementConst n = (1 + Real.cos (critAngle n))⁻¹ := by
  rw [chebyshevRefinementConst_def, critAngle]; split_ifs <;> rfl

private lemma critAngle_pos {n : ℕ} (hn : 1 ≤ n) : 0 < critAngle n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  unfold critAngle; split_ifs <;> positivity

private lemma critAngle_lt_pi {n : ℕ} (hn : 3 ≤ n) : critAngle n < Real.pi := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold critAngle; split_ifs
  · exact div_lt_self Real.pi_pos (by linarith)
  · rw [div_lt_iff₀ hn_pos]; nlinarith [Real.pi_pos]

private lemma critAngle_lt_pi_div_two {n : ℕ} (hn : 4 ≤ n) : critAngle n < Real.pi / 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold critAngle; split_ifs with he
  · rw [div_lt_div_iff₀ hn_pos (by norm_num)]
    have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  · have h5 : 5 ≤ n := by rcases Nat.not_even_iff_odd.mp he with ⟨k, rfl⟩; omega
    have h5R : (5 : ℝ) ≤ n := by exact_mod_cast h5
    rw [div_lt_div_iff₀ hn_pos (by norm_num)]; nlinarith [Real.pi_pos]

private lemma cos_critAngle_pos {n : ℕ} (hn : 4 ≤ n) : 0 < Real.cos (critAngle n) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [critAngle_pos (by omega : 1 ≤ n), Real.pi_pos],
    critAngle_lt_pi_div_two hn⟩

private lemma cos_critAngle_lt_one {n : ℕ} (hn : 2 ≤ n) : Real.cos (critAngle n) < 1 := by
  rw [← Real.cos_zero]
  refine Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ?_ (critAngle_pos (by omega))
  by_cases hn2 : n = 2
  · subst hn2; simp [critAngle, Real.pi_pos.le]
  · exact (critAngle_lt_pi (by omega)).le

private lemma critPoint_mem_Ioo {n : ℕ} (hn : 4 ≤ n) : critPoint n ∈ Set.Ioo (-1 : ℝ) 0 := by
  have hpos := cos_critAngle_pos hn; have hlt := cos_critAngle_lt_one (n := n) (by omega)
  rw [critPoint]; exact ⟨by linarith, by linarith⟩

private lemma chebyshevRefinementConst_mul_one_sub_critPoint {n : ℕ} (hn : 3 ≤ n) :
    chebyshevRefinementConst n * (1 - critPoint n) = 1 := by
  have hgt : -1 < Real.cos (critAngle n) := by
    rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (critAngle_pos (by omega)).le le_rfl
      (critAngle_lt_pi hn)
  have hden : 1 - critPoint n = 1 + Real.cos (critAngle n) := by simp [critPoint]
  rw [chebyshevRefinementConst_eq_inv, hden, inv_mul_cancel₀ (by linarith)]

/-- Sharp lower bound `1 / 2 < chebyshevRefinementConst n` for `4 ≤ n`. -/
theorem half_lt_chebyshevRefinementConst {n : ℕ} (hn : 4 ≤ n) :
    (1 / 2 : ℝ) < chebyshevRefinementConst n := by
  have hpos := cos_critAngle_pos hn; have hlt := cos_critAngle_lt_one (n := n) (by omega)
  rw [chebyshevRefinementConst_eq_inv, one_div, inv_lt_inv₀ (by norm_num) (by linarith)]; linarith

/-- Sharp upper bound `chebyshevRefinementConst n < 1` for `4 ≤ n`. -/
theorem chebyshevRefinementConst_lt_one {n : ℕ} (hn : 4 ≤ n) :
    chebyshevRefinementConst n < 1 := by
  have hpos := cos_critAngle_pos hn
  rw [chebyshevRefinementConst_eq_inv, inv_lt_one_iff₀]; right; linarith

/-! ### Section 2: Refinement Residual, Calculus Bridge, and Low-Degree Identities -/

/-- The residual expression of the Chebyshev refinement inequality with parameter `a` at `x`:
`T_n(x) + 2 - ((x + 2) / n^2) * T_n'(x) - a * ((1 - x) / n^2) * (n^2 - T_n'(x))`. -/
@[expose] def chebyshevRefinementResidual (n : ℕ) (a x : ℝ) : ℝ :=
  (T ℝ n).eval x + 2 - ((x + 2) / (n : ℝ) ^ 2) * (T ℝ n).derivative.eval x -
    a * ((1 - x) / (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 - (T ℝ n).derivative.eval x)

/-- Definitional expansion of `chebyshevRefinementResidual`. -/
theorem chebyshevRefinementResidual_def (n : ℕ) (a x : ℝ) :
    chebyshevRefinementResidual n a x =
      (T ℝ n).eval x + 2 - ((x + 2) / (n : ℝ) ^ 2) * (T ℝ n).derivative.eval x -
        a * ((1 - x) / (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 - (T ℝ n).derivative.eval x) :=
  rfl

/-- Analytic derivative bridge for `chebyshevRefinementResidual`. -/
theorem chebyshevRefinementResidual_eq_deriv (n : ℕ) (a x : ℝ) :
    chebyshevRefinementResidual n a x =
      (T ℝ n).eval x + 2 -
        ((x + 2) / (n : ℝ) ^ 2) * deriv (fun t : ℝ ↦ (T ℝ n).eval t) x -
        a * ((1 - x) / (n : ℝ) ^ 2) *
          ((n : ℝ) ^ 2 - deriv (fun t : ℝ ↦ (T ℝ n).eval t) x) := by
  rw [chebyshevRefinementResidual_def, (T ℝ n).deriv]

/-- Analytic derivative of `x ↦ chebyshevRefinementResidual n a x` on `ℝ`. -/
theorem hasDerivAt_chebyshevRefinementResidual (n : ℕ) (a x : ℝ) :
    HasDerivAt (chebyshevRefinementResidual n a)
      ((((n : ℝ) ^ 2 - 1 - a) * (T ℝ n).derivative.eval x -
        ((1 + a) * x + (2 - a)) * (T ℝ n).derivative.derivative.eval x + a * (n : ℝ) ^ 2) /
          (n : ℝ) ^ 2) x := by
  rw [show chebyshevRefinementResidual n a = fun t : ℝ ↦
      (T ℝ n).eval t + 2 - ((t + 2) / (n : ℝ) ^ 2) * (T ℝ n).derivative.eval t -
        a * ((1 - t) / (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 - (T ℝ n).derivative.eval t) from
    _root_.funext (chebyshevRefinementResidual_def n a)]
  by_cases hn : n = 0
  · subst hn
    have hfun : (fun t : ℝ ↦ (T ℝ (0 : ℕ)).eval t + 2 -
        ((t + 2) / ((0 : ℕ) : ℝ) ^ 2) * (T ℝ (0 : ℕ)).derivative.eval t -
        a * ((1 - t) / ((0 : ℕ) : ℝ) ^ 2) *
          (((0 : ℕ) : ℝ) ^ 2 - (T ℝ (0 : ℕ)).derivative.eval t)) = fun _ ↦ 3 :=
      _root_.funext fun t ↦ by simp; norm_num
    rw [hfun]
    simpa using hasDerivAt_const x (3 : ℝ)
  · have hn2 : (n : ℝ) ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun t : ℝ ↦ (t + 2) / (n : ℝ) ^ 2) (1 / (n : ℝ) ^ 2) x := by
      convert ((hasDerivAt_id x).add_const (2 : ℝ)).div_const ((n : ℝ) ^ 2) using 1
      simp
    have h2 : HasDerivAt (fun t : ℝ ↦ a * ((1 - t) / (n : ℝ) ^ 2)) (-a / (n : ℝ) ^ 2) x := by
      convert (((hasDerivAt_id x).const_sub (1 : ℝ)).div_const ((n : ℝ) ^ 2)).const_mul a using 1
      · ext t; simp
      · ring
    have hd := (((T ℝ n).hasDerivAt x).add_const (2 : ℝ)).sub
      (h1.mul ((T ℝ n).derivative.hasDerivAt x))
    have hd' := hd.sub (h2.mul ((hasDerivAt_const x ((n : ℝ) ^ 2)).sub
      ((T ℝ n).derivative.hasDerivAt x)))
    convert hd' using 1
    simp only [Pi.sub_apply]
    field_simp [hn2]
    ring

private lemma chebyshevRefinementConst_two : chebyshevRefinementConst 2 = 1 := by
  rw [chebyshevRefinementConst_even (by decide)]; norm_num [Real.cos_pi_div_two]

private lemma chebyshevRefinementConst_three : chebyshevRefinementConst 3 = 2 := by
  rw [chebyshevRefinementConst_odd (by decide)]
  rw [show (2 : ℝ) * Real.pi / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 by push_cast; ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num

/-- At `n = 1`, `chebyshevRefinementResidual 1 a x` vanishes identically for every parameter `a`. -/
theorem chebyshevRefinementResidual_one (a x : ℝ) :
    chebyshevRefinementResidual 1 a x = 0 := by
  simp [chebyshevRefinementResidual_def]

/-- At `n = 2` and `a = chebyshevRefinementConst 2`, the refinement residual vanishes identically
on `ℝ`. -/
theorem chebyshevRefinementResidual_two (x : ℝ) :
    chebyshevRefinementResidual 2 (chebyshevRefinementConst 2) x = 0 := by
  have hT2 : T ℝ (2 : ℕ) = Polynomial.C 2 * X ^ 2 - 1 := by
    simpa [Polynomial.C_ofNat] using T_two ℝ
  rw [chebyshevRefinementResidual_def, chebyshevRefinementConst_two, hT2]
  simp only [derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow,
    derivative_one, sub_zero, Nat.cast_ofNat, eval_sub, eval_mul, eval_C, eval_pow, eval_X,
    eval_one]
  ring

/-- At `n = 3` and `a = chebyshevRefinementConst 3`, the refinement residual vanishes identically
on `ℝ`. -/
theorem chebyshevRefinementResidual_three (x : ℝ) :
    chebyshevRefinementResidual 3 (chebyshevRefinementConst 3) x = 0 := by
  have hT3 : T ℝ (3 : ℕ) = Polynomial.C 4 * X ^ 3 - Polynomial.C 3 * X := by
    have h := T_add_two ℝ 1
    have hT2 : T ℝ 2 = Polynomial.C 2 * X ^ 2 - 1 := by
      simpa [Polynomial.C_ofNat] using T_two ℝ
    rw [show (1 : ℤ) + 2 = 3 by rfl, show (1 : ℤ) + 1 = 2 by rfl, hT2, T_one] at h
    simp only [map_ofNat] at h ⊢; linear_combination h
  rw [chebyshevRefinementResidual_def, chebyshevRefinementConst_three, hT3]
  simp only [derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow,
    derivative_X, mul_one, Nat.cast_ofNat, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  ring

/-- Value of `chebyshevRefinementResidual n a 1` for `1 ≤ n`: always `0`. -/
theorem chebyshevRefinementResidual_eval_one {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    chebyshevRefinementResidual n a 1 = 0 := by
  have hn2 : (n : ℝ) ^ 2 ≠ 0 := by positivity
  have hd1 : (T ℝ n).derivative.eval 1 = (n : ℝ) ^ 2 := by
    simpa using derivative_T_eval_one (R := ℝ) (n : ℤ)
  rw [chebyshevRefinementResidual_def, T_eval_one, hd1]; field_simp [hn2]; ring

private lemma derivative_T_eval_neg_one_aux (n : ℕ) :
    (T ℝ n).derivative.eval (-1) = ((n : ℤ) - 1).negOnePow * (n : ℝ) ^ 2 := by
  rw [T_derivative_eq_U, eval_mul, eval_intCast, Int.cast_natCast, U_eval_neg_one]
  push_cast; ring

/-- Value of `chebyshevRefinementResidual n a (-1)` for even `n ≥ 1`: `4 * (1 - a)`. -/
theorem chebyshevRefinementResidual_eval_neg_one_even {n : ℕ} (hn : 1 ≤ n) (he : Even n) (a : ℝ) :
    chebyshevRefinementResidual n a (-1) = 4 * (1 - a) := by
  have hn2 : (n : ℝ) ^ 2 ≠ 0 := by positivity
  have hT : (T ℝ n).eval (-1) = 1 := by
    rw [T_eval_neg_one, Int.negOnePow_even _ (by exact_mod_cast he)]
    norm_num
  have hTd : (T ℝ n).derivative.eval (-1) = -((n : ℝ) ^ 2) := by
    rw [derivative_T_eval_neg_one_aux, Int.negOnePow_odd _ (by
      rcases he with ⟨k, rfl⟩; exact ⟨k - 1, by omega⟩)]
    norm_num
  rw [chebyshevRefinementResidual_def, hT, hTd]; field_simp [hn2]; ring

/-- Value of `chebyshevRefinementResidual n a (-1)` for odd `n ≥ 1`: always `0`. -/
theorem chebyshevRefinementResidual_eval_neg_one_odd {n : ℕ} (hn : 1 ≤ n) (ho : Odd n) (a : ℝ) :
    chebyshevRefinementResidual n a (-1) = 0 := by
  have hn2 : (n : ℝ) ^ 2 ≠ 0 := by positivity
  have hT : (T ℝ n).eval (-1) = -1 := by
    rw [T_eval_neg_one, Int.negOnePow_odd _ (by exact_mod_cast ho)]
    norm_num
  have hTd : (T ℝ n).derivative.eval (-1) = (n : ℝ) ^ 2 := by
    rw [derivative_T_eval_neg_one_aux, Int.negOnePow_even _ (by
      rcases ho with ⟨k, rfl⟩; exact ⟨k, by omega⟩)]
    norm_num
  rw [chebyshevRefinementResidual_def, hT, hTd]; field_simp [hn2]; ring

private lemma mul_pi_sub_critAngle_eq {n : ℕ} (hn : 2 ≤ n) :
    ∃ m : ℤ, Odd m ∧ (n : ℝ) * (Real.pi - critAngle n) = (m : ℝ) * Real.pi := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  unfold critAngle; split_ifs with he
  · refine ⟨(n : ℤ) - 1, by rcases he with ⟨k, rfl⟩; exact ⟨k - 1, by omega⟩, ?_⟩
    push_cast; field_simp [hn_ne]
  · refine ⟨(n : ℤ) - 2,
      by rcases Nat.not_even_iff_odd.mp he with ⟨k, rfl⟩; exact ⟨k - 1, by omega⟩, ?_⟩
    push_cast; field_simp [hn_ne]

private lemma eval_T_critPoint {n : ℕ} (hn : 2 ≤ n) :
    (T ℝ n).eval (critPoint n) = -1 ∧ (T ℝ n).derivative.eval (critPoint n) = 0 := by
  have hcrit : critPoint n = Real.cos (Real.pi - critAngle n) := by rw [critPoint, Real.cos_pi_sub]
  obtain ⟨m, hm, harg⟩ := mul_pi_sub_critAngle_eq hn
  have hT : (T ℝ n).eval (critPoint n) = -1 := by
    rw [hcrit, T_real_cos, Int.cast_natCast, harg, Real.cos_int_mul_pi,
      ← m.cast_negOnePow ℝ, Int.negOnePow_odd _ hm]
    norm_num
  have hsin_pos : 0 < Real.sin (Real.pi - critAngle n) := by
    refine Real.sin_pos_of_pos_of_lt_pi ?_ (by linarith [critAngle_pos (by omega : 1 ≤ n)])
    by_cases hn2 : n = 2
    · subst hn2; simp [critAngle, Real.pi_pos]
    · exact sub_pos.mpr (critAngle_lt_pi (n := n) (by omega))
  have hU := U_real_cos (Real.pi - critAngle n) ((n : ℤ) - 1)
  have hUarg : ((((n : ℤ) - 1 : ℤ) : ℝ) + 1) * (Real.pi - critAngle n) = (m : ℝ) * Real.pi := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_one, sub_add_cancel, harg]
  rw [hUarg, Real.sin_int_mul_pi] at hU
  exact ⟨hT, by
    rw [T_derivative_eq_U, eval_mul, eval_intCast, hcrit,
      (mul_eq_zero.mp hU).resolve_right hsin_pos.ne', mul_zero]⟩

private lemma chebyshevRefinementResidual_eval_critPoint {n : ℕ} (hn : 3 ≤ n) (a : ℝ) :
    chebyshevRefinementResidual n a (critPoint n) =
      (chebyshevRefinementConst n - a) * (1 - critPoint n) := by
  obtain ⟨hT, hTd⟩ := eval_T_critPoint (n := n) (by omega)
  have hn2 : (n : ℝ) ^ 2 ≠ 0 := by positivity
  rw [chebyshevRefinementResidual_def, hT, hTd]
  have hmul := chebyshevRefinementConst_mul_one_sub_critPoint hn
  field_simp [hn2]; linear_combination -(n : ℝ) ^ 2 * hmul

private lemma derivative_T_eval_le_sq {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) : (T ℝ n).derivative.eval x ≤ (n : ℝ) ^ 2 := by
  by_cases hn1 : n = 1
  · subst hn1; simp
  · have hn2 : 2 ≤ n := by omega
    rcases eq_or_lt_of_le hx.2 with rfl | hxlt1
    · simpa using (derivative_T_eval_one (R := ℝ) (n : ℤ)).le
    · rcases eq_or_lt_of_le hx.1 with rfl | hxgt1
      · rw [derivative_T_eval_neg_one_aux]
        rcases Int.even_or_odd ((n : ℤ) - 1) with h | h
        · rw [Int.negOnePow_even _ h]; norm_num
        · rw [Int.negOnePow_odd _ h]; norm_num
      · have h1 : (T ℝ n).derivative.eval 1 = (n : ℝ) ^ 2 := by
          simpa using derivative_T_eval_one (R := ℝ) (n : ℤ)
        exact (derivative_T_eval_lt_eval_one hn2 ⟨hxgt1, hxlt1⟩).le.trans_eq h1

/-- Antitonicity of `chebyshevRefinementResidual n a x` in the parameter `a` on `[-1, 1]`
for `1 ≤ n`. -/
theorem chebyshevRefinementResidual_antitone_param {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) {a₁ a₂ : ℝ} (ha : a₁ ≤ a₂) :
    chebyshevRefinementResidual n a₂ x ≤ chebyshevRefinementResidual n a₁ x := by
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  have hd : 0 ≤ (n : ℝ) ^ 2 - (T ℝ n).derivative.eval x :=
    sub_nonneg.mpr (derivative_T_eval_le_sq hn hx)
  have hcoeff : 0 ≤ ((1 - x) / (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 - (T ℝ n).derivative.eval x) :=
    mul_nonneg (div_nonneg h1x hn2) hd
  rw [chebyshevRefinementResidual_def, chebyshevRefinementResidual_def]; nlinarith

/-! ### Section 3: Bridge to Theorem B on `[0, 1]` -/

/-- Exact bridge between `chebyshevRefinementResidual n 1` and `chebyshevFitResidual n`:
`n ^ 2 * chebyshevRefinementResidual n 1 x = (1 + x) * chebyshevFitResidual n x`. -/
theorem sq_mul_chebyshevRefinementResidual_one (n : ℕ) (x : ℝ) :
    (n : ℝ) ^ 2 * chebyshevRefinementResidual n 1 x = (1 + x) * chebyshevFitResidual n x := by
  by_cases hn : n = 0
  · subst hn; simp [chebyshevFitResidual_zero]
  · have hn2 : (n : ℝ) ^ 2 ≠ 0 := by positivity
    have hode := one_sub_X_sq_mul_iterate_derivative_T_eval (R := ℝ) (n : ℤ) 0 x
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, Function.iterate_succ_apply',
      Function.iterate_zero, Function.id_def] at hode
    have hd1 : (T ℝ n).derivative.eval 1 = (n : ℝ) ^ 2 := by
      simpa using derivative_T_eval_one (R := ℝ) (n : ℤ)
    rw [chebyshevRefinementResidual_def, chebyshevFitResidual_def, hd1]; field_simp [hn2]
    push_cast at hode; linear_combination hode

/-- Nonnegativity of `chebyshevRefinementResidual n 1 x` on `[0, 1]` for `3 ≤ n`. -/
theorem chebyshevRefinementResidual_one_nonneg {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ chebyshevRefinementResidual n 1 x := by
  have hfit := chebyshevFitResidual_nonneg (n := n) hx
  have hbridge := sq_mul_chebyshevRefinementResidual_one n x
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have h1x : 0 ≤ 1 + x := by linarith [hx.1]
  nlinarith

/-- Strict positivity of `chebyshevRefinementResidual n (chebyshevRefinementConst n) x` on
`[0, 1)` for `4 ≤ n`. -/
theorem chebyshevRefinementResidual_pos_on_Ico_zero_one {n : ℕ} (hn : 4 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    0 < chebyshevRefinementResidual n (chebyshevRefinementConst n) x := by
  have h1 := chebyshevRefinementResidual_one_nonneg (by omega : 3 ≤ n)
    (Set.Ico_subset_Icc_self hx)
  have ha := chebyshevRefinementConst_lt_one hn
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hT1 : (T ℝ n).derivative.eval x < (T ℝ n).derivative.eval 1 :=
    derivative_T_eval_lt_eval_one (by omega) ⟨by linarith [hx.1], hx.2⟩
  have hd1 : (T ℝ n).derivative.eval 1 = (n : ℝ) ^ 2 := by
    simpa using derivative_T_eval_one (R := ℝ) (n : ℤ)
  have hdiff : 0 < ((1 - x) / (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 - (T ℝ n).derivative.eval x) :=
    mul_pos (div_pos h1x hn2) (by linarith)
  rw [chebyshevRefinementResidual_def] at h1 ⊢; nlinarith

/-! ### Section 4: Critical-Point Argument on `(x₀, 0]` for `4 ≤ n` -/

private lemma abs_T_eval_le_one (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(T ℝ n).eval t| ≤ 1 := by
  rw [← Real.cos_arccos ht.1 ht.2, T_real_cos]; exact Real.abs_cos_le_one _

private lemma chebyshevRefinementResidual_pos_at_crit {n : ℕ} (hn : 4 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Ioo (critPoint n) 0)
    (hderiv : deriv (chebyshevRefinementResidual n (chebyshevRefinementConst n)) t = 0) :
    0 < chebyshevRefinementResidual n (chebyshevRefinementConst n) t := by
  set a : ℝ := chebyshevRefinementConst n
  set L : ℝ := (1 + a) * t + (2 - a)
  set C1 : ℝ := ((n : ℝ) ^ 2 - 1 - a) * (1 - t ^ 2) - t * L
  have ha_pos : 0 < a := (by norm_num : (0 : ℝ) < 1 / 2).trans (half_lt_chebyshevRefinementConst hn)
  have ha_lt1 : a < 1 := chebyshevRefinementConst_lt_one hn
  have hx0 := critPoint_mem_Ioo hn
  have hmul : a * (1 - critPoint n) = 1 := chebyshevRefinementConst_mul_one_sub_critPoint (by omega)
  have hL_pos : 0 < L := by nlinarith [ht.1, hx0.1]
  have hL_lt2 : L < 2 := by nlinarith [ht.2, ha_pos, ha_lt1]
  have hn16 : (16 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have h1tsq : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hx0.1]
  have hC1_pos : 0 < C1 := by nlinarith [ht.2, h1tsq, hL_pos, hn16, ha_lt1]
  have hd_val := (hasDerivAt_chebyshevRefinementResidual n a t).deriv
  rw [hderiv] at hd_val
  have hn2 : (n : ℝ) ^ 2 ≠ 0 := by positivity
  have hcrit_eq : ((n : ℝ) ^ 2 - 1 - a) * (T ℝ n).derivative.eval t -
      L * (T ℝ n).derivative.derivative.eval t + a * (n : ℝ) ^ 2 = 0 :=
    (div_eq_zero_iff.mp hd_val.symm).resolve_right hn2
  have hode := one_sub_X_sq_mul_iterate_derivative_T_eval (R := ℝ) (n : ℤ) 0 t
  simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, Function.iterate_succ_apply',
    Function.iterate_zero, Function.id_def] at hode
  push_cast at hode
  have hC1_Td : C1 * (T ℝ n).derivative.eval t =
      -(n : ℝ) ^ 2 * (L * (T ℝ n).eval t + a * (1 - t ^ 2)) := by
    linear_combination (1 - t ^ 2) * hcrit_eq + L * hode
  have hN_res : (n : ℝ) ^ 2 * chebyshevRefinementResidual n a t =
      (n : ℝ) ^ 2 * ((T ℝ n).eval t + L - t) - L * (T ℝ n).derivative.eval t := by
    rw [chebyshevRefinementResidual_def]; field_simp [hn2]
    dsimp only [L]; ring
  have hC1_res_mul : (n : ℝ) ^ 2 * (C1 * chebyshevRefinementResidual n a t) =
      (n : ℝ) ^ 2 * ((C1 + L ^ 2) * ((T ℝ n).eval t + 1) +
        a * (t - critPoint n) * (1 + t) * (((n : ℝ) ^ 2 - 1 - a) * (1 - t) - 2 * L)) := by
    have hax0 : a * critPoint n = a - 1 := by linarith
    rw [show a * (t - critPoint n) = a * t - a * critPoint n by ring, hax0]
    dsimp only [C1, L] at hC1_Td hN_res ⊢
    linear_combination C1 * hN_res - L * hC1_Td
  have hC1_res := mul_left_cancel₀ hn2 hC1_res_mul
  have hT_ge : 0 ≤ (T ℝ n).eval t + 1 := by
    have htabs := abs_T_eval_le_one n (t := t) ⟨by linarith [ht.1, hx0.1], by linarith [ht.2]⟩
    linarith [(abs_le.mp htabs).1]
  have hlin_pos : 0 < ((n : ℝ) ^ 2 - 1 - a) * (1 - t) - 2 * L := by
    nlinarith [ht.2, hn16, ha_lt1, hL_lt2]
  have hprod_pos :
      0 < a * (t - critPoint n) * (1 + t) * (((n : ℝ) ^ 2 - 1 - a) * (1 - t) - 2 * L) :=
    mul_pos (mul_pos (mul_pos ha_pos (sub_pos.mpr ht.1)) (by linarith [ht.1, hx0.1])) hlin_pos
  have hCL_pos : 0 ≤ (C1 + L ^ 2) * ((T ℝ n).eval t + 1) := mul_nonneg (by positivity) hT_ge
  have hmul_pos : 0 < C1 * chebyshevRefinementResidual n a t := by linarith
  exact pos_of_mul_pos_right hmul_pos hC1_pos.le

private lemma chebyshevRefinementResidual_pos_on_Ioc_crit_zero {n : ℕ} (hn : 4 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioc (critPoint n) 0) :
    0 < chebyshevRefinementResidual n (chebyshevRefinementConst n) x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hxlt0
  · exact chebyshevRefinementResidual_pos_on_Ico_zero_one hn ⟨le_rfl, zero_lt_one⟩
  set a : ℝ := chebyshevRefinementConst n
  set x0 : ℝ := critPoint n
  have hx0_lt0 : x0 < 0 := (critPoint_mem_Ioo hn).2
  have hfx0 : chebyshevRefinementResidual n a x0 = 0 := by
    rw [chebyshevRefinementResidual_eval_critPoint (by omega), sub_self, zero_mul]
  have hf0 : 0 < chebyshevRefinementResidual n a 0 :=
    chebyshevRefinementResidual_pos_on_Ico_zero_one hn ⟨le_rfl, zero_lt_one⟩
  have hcont : Continuous (chebyshevRefinementResidual n a) := by
    rw [show chebyshevRefinementResidual n a = fun t : ℝ ↦
        (T ℝ n).eval t + 2 - ((t + 2) / (n : ℝ) ^ 2) * (T ℝ n).derivative.eval t -
          a * ((1 - t) / (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 - (T ℝ n).derivative.eval t) from
      _root_.funext (chebyshevRefinementResidual_def n a)]
    refine (((T ℝ n).continuous.add continuous_const).sub
      (((continuous_id.add continuous_const).div_const _).mul
        (T ℝ n).derivative.continuous)).sub ?_
    exact ((continuous_const.mul ((continuous_const.sub continuous_id).div_const _)).mul
      (continuous_const.sub (T ℝ n).derivative.continuous))
  have hnot_min : ∀ t ∈ Set.Ioo x0 0, IsLocalMin (chebyshevRefinementResidual n a) t →
      0 < chebyshevRefinementResidual n a t := fun t ht hloc ↦
    chebyshevRefinementResidual_pos_at_crit hn ht
      ((hasDerivAt_chebyshevRefinementResidual n a t).deriv.trans
        (hloc.hasDerivAt_eq_zero (hasDerivAt_chebyshevRefinementResidual n a t)))
  have hnonneg : ∀ y ∈ Set.Icc x0 0, 0 ≤ chebyshevRefinementResidual n a y := by
    obtain ⟨t, htmem, htmin⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hx0_lt0.le) hcont.continuousOn
    suffices hft : 0 ≤ chebyshevRefinementResidual n a t from fun y hy ↦ hft.trans (htmin hy)
    by_contra hneg; push Not at hneg
    have htx0 : t ≠ x0 := fun h ↦ by subst h; linarith [hfx0]
    have ht0 : t ≠ 0 := fun h ↦ by subst h; linarith [hf0]
    have htIoo : t ∈ Set.Ioo x0 0 := ⟨lt_of_le_of_ne htmem.1 htx0.symm, lt_of_le_of_ne htmem.2 ht0⟩
    linarith [hnot_min t htIoo (htmin.isLocalMin
      (mem_nhds_iff.mpr ⟨Set.Ioo x0 0, Set.Ioo_subset_Icc_self, isOpen_Ioo, htIoo⟩))]
  refine lt_of_le_of_ne (hnonneg x ⟨hx.1.le, hxlt0.le⟩) fun hxz ↦ ?_
  have hxIoo : x ∈ Set.Ioo x0 0 := ⟨hx.1, hxlt0⟩
  have hxmin : IsMinOn (chebyshevRefinementResidual n a) (Set.Icc x0 0) x := fun y hy ↦ by
    rw [← hxz]; exact hnonneg y hy
  linarith [hnot_min x hxIoo (hxmin.isLocalMin
    (mem_nhds_iff.mpr ⟨Set.Ioo x0 0, Set.Ioo_subset_Icc_self, isOpen_Ioo, hxIoo⟩))]

/-! ### Section 5: Trigonometric Transformation and Bounds on `[-1, x₀)` -/

private lemma one_sub_cos_ge_taylor {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / 2 - u ^ 4 / 24 ≤ 1 - Real.cos u := by
  let f : ℝ → ℝ := fun t ↦ 1 - Real.cos t - (t ^ 2 / 2 - t ^ 4 / 24)
  have hd : ∀ t : ℝ, HasDerivAt f (Real.sin t - (t - t ^ 3 / 6)) t := fun t ↦ by
    have hc := (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)
    have hp := (((hasDerivAt_id t).pow 2).div_const 2).sub (((hasDerivAt_id t).pow 4).div_const 24)
    convert hc.sub hp using 1
    · ext s; simp [f]
    · simp; ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).hasDerivWithinAt) fun t ht ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at ht; linarith [Real.sin_gt_sub_cube ht]
  have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  dsimp only [f] at hle
  simp only [Real.cos_zero] at hle
  norm_num at hle
  linarith

private lemma abs_sin_nat_mul_le (n : ℕ) (θ : ℝ) :
    |Real.sin ((n : ℝ) * θ)| ≤ (n : ℝ) * |Real.sin θ| := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hadd : Real.sin (((k + 1 : ℕ) : ℝ) * θ) =
        Real.sin ((k : ℝ) * θ) * Real.cos θ + Real.cos ((k : ℝ) * θ) * Real.sin θ := by
      rw [show ((k + 1 : ℕ) : ℝ) * θ = (k : ℝ) * θ + θ by push_cast; ring, Real.sin_add]
    have htri : |Real.sin (((k + 1 : ℕ) : ℝ) * θ)| ≤
        |Real.sin ((k : ℝ) * θ)| * |Real.cos θ| + |Real.cos ((k : ℝ) * θ)| * |Real.sin θ| := by
      rw [hadd]; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    have h1 := mul_le_of_le_one_right (abs_nonneg (Real.sin ((k : ℝ) * θ))) (Real.abs_cos_le_one θ)
    have h2 := mul_le_of_le_one_left (abs_nonneg (Real.sin θ))
      (Real.abs_cos_le_one ((k : ℝ) * θ))
    push_cast at htri ⊢; linarith

private lemma trig_residual_eq {n : ℕ} (hn : 4 ≤ n) (a : ℝ) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo 0 (critAngle n)) :
    let u := (n : ℝ) * (critAngle n - φ)
    chebyshevRefinementResidual n a (-Real.cos φ) =
      2 - Real.cos u - a * (1 + Real.cos φ) +
        (2 - Real.cos φ - a * (1 + Real.cos φ)) * (Real.sin u / ((n : ℝ) * Real.sin φ)) := by
  intro u
  have hφ_lt_pi : φ < Real.pi :=
    hφ.2.trans ((critAngle_lt_pi_div_two hn).trans (half_lt_self Real.pi_pos))
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ_lt_pi
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨m, hm, harg⟩ := mul_pi_sub_critAngle_eq (by omega : 2 ≤ n)
  have hnu : (n : ℝ) * (Real.pi - φ) = (m : ℝ) * Real.pi + u := by
    dsimp only [u]; linear_combination harg
  have hcos : Real.cos ((n : ℝ) * (Real.pi - φ)) = -Real.cos u := by
    rw [hnu, add_comm, Real.cos_add_int_mul_pi, ← m.cast_negOnePow ℝ, Int.negOnePow_odd _ hm]
    norm_num
  have hsin : Real.sin ((n : ℝ) * (Real.pi - φ)) = -Real.sin u := by
    rw [hnu, add_comm, Real.sin_add_int_mul_pi, ← m.cast_negOnePow ℝ, Int.negOnePow_odd _ hm]
    norm_num
  have hT : (T ℝ n).eval (-Real.cos φ) = -Real.cos u := by
    rw [← Real.cos_pi_sub φ, T_real_cos, Int.cast_natCast, hcos]
  have hU := U_real_cos (Real.pi - φ) ((n : ℤ) - 1)
  have hUarg : ((((n : ℤ) - 1 : ℤ) : ℝ) + 1) * (Real.pi - φ) = (n : ℝ) * (Real.pi - φ) := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_one, sub_add_cancel]
  rw [hUarg, hsin, Real.sin_pi_sub] at hU
  have hTd : (T ℝ n).derivative.eval (-Real.cos φ) = -(n : ℝ) * Real.sin u / Real.sin φ := by
    rw [T_derivative_eq_U, eval_mul, eval_intCast, Int.cast_natCast, ← Real.cos_pi_sub φ,
      eq_div_of_mul_eq hsin_pos.ne' hU]
    ring
  rw [chebyshevRefinementResidual_def, hT, hTd]; field_simp [hn_pos.ne', hsin_pos.ne']; ring

private lemma trig_residual_odd_eq {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) (a : ℝ) {φ : ℝ}
    (hφ0 : 0 < φ) (hφ_lt : φ < 2 * Real.pi / (n : ℝ)) :
    chebyshevRefinementResidual n a (-Real.cos φ) =
      2 - Real.cos ((n : ℝ) * φ) - a * (1 + Real.cos φ) +
        (2 - Real.cos φ - a * (1 + Real.cos φ)) *
          (-Real.sin ((n : ℝ) * φ) / ((n : ℝ) * Real.sin φ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcrit : critAngle n = 2 * Real.pi / (n : ℝ) := by
    simp [critAngle, Nat.not_even_iff_odd.mpr ho]
  have htrig := trig_residual_eq (by omega) a ⟨hφ0, hcrit ▸ hφ_lt⟩
  dsimp only at htrig
  have hu : (n : ℝ) * (critAngle n - φ) = 2 * Real.pi - (n : ℝ) * φ := by
    rw [hcrit]; field_simp [hn_pos.ne']
  rwa [hu, Real.cos_two_pi_sub, Real.sin_two_pi_sub] at htrig

private lemma sin_div_le_one_of_mem_Ioo {n : ℕ} (hn : 4 ≤ n) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo 0 (critAngle n)) (hu : 0 ≤ Real.sin ((n : ℝ) * (critAngle n - φ))) :
    Real.sin ((n : ℝ) * (critAngle n - φ)) / ((n : ℝ) * Real.sin φ) ≤ 1 := by
  have hφ_lt_pi : φ < Real.pi :=
    hφ.2.trans ((critAngle_lt_pi_div_two hn).trans (half_lt_self Real.pi_pos))
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ_lt_pi
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨m, hm, harg⟩ := mul_pi_sub_critAngle_eq (by omega : 2 ≤ n)
  have hnu : (n : ℝ) * (Real.pi - φ) = (m : ℝ) * Real.pi + (n : ℝ) * (critAngle n - φ) := by
    linear_combination harg
  have hsin_eq : |Real.sin ((n : ℝ) * (critAngle n - φ))| = |Real.sin ((n : ℝ) * φ)| := by
    have h1 : Real.sin ((n : ℝ) * (critAngle n - φ)) =
        -Real.sin ((n : ℝ) * (Real.pi - φ)) := by
      rw [hnu, add_comm, Real.sin_add_int_mul_pi, ← m.cast_negOnePow ℝ, Int.negOnePow_odd _ hm]
      norm_num
    have h2 : Real.sin ((n : ℝ) * (Real.pi - φ)) = -((-1 : ℝ) ^ n * Real.sin ((n : ℝ) * φ)) := by
      rw [mul_sub, Real.sin_nat_mul_pi_sub]
    rw [h1, h2, abs_neg, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hle : Real.sin ((n : ℝ) * (critAngle n - φ)) ≤ (n : ℝ) * Real.sin φ := by
    calc Real.sin ((n : ℝ) * (critAngle n - φ))
        = |Real.sin ((n : ℝ) * (critAngle n - φ))| := (abs_of_nonneg hu).symm
      _ = |Real.sin ((n : ℝ) * φ)| := hsin_eq
      _ ≤ (n : ℝ) * |Real.sin φ| := abs_sin_nat_mul_le n φ
      _ = (n : ℝ) * Real.sin φ := by rw [abs_of_pos hsin_pos]
  exact div_le_one_of_le₀ hle (by positivity)

private lemma four_sub_cos_le_residual {n : ℕ} (hn : 4 ≤ n) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo 0 (critAngle n))
    (hu0 : 0 ≤ (n : ℝ) * (critAngle n - φ)) (huπ : (n : ℝ) * (critAngle n - φ) ≤ Real.pi)
    (hc : 2 - Real.cos φ - chebyshevRefinementConst n * (1 + Real.cos φ) ≤ 0) :
    4 - Real.cos ((n : ℝ) * (critAngle n - φ)) - Real.cos φ -
        2 * chebyshevRefinementConst n * (1 + Real.cos φ) ≤
      chebyshevRefinementResidual n (chebyshevRefinementConst n) (-Real.cos φ) := by
  have htrig := trig_residual_eq hn (chebyshevRefinementConst n) hφ
  dsimp only at htrig
  have hS := sin_div_le_one_of_mem_Ioo hn hφ (Real.sin_nonneg_of_nonneg_of_le_pi hu0 huπ)
  nlinarith

private lemma pos_of_c_nonpos_of_pi_div_three_lt {n : ℕ} (hn : 4 ≤ n) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo 0 (critAngle n))
    (hu_gt : Real.pi / 3 < (n : ℝ) * (critAngle n - φ))
    (hu_lt : (n : ℝ) * (critAngle n - φ) < Real.pi)
    (hc : 2 - Real.cos φ - chebyshevRefinementConst n * (1 + Real.cos φ) ≤ 0)
    (ha : chebyshevRefinementConst n < 5 / 8) :
    0 < chebyshevRefinementResidual n (chebyshevRefinementConst n) (-Real.cos φ) := by
  have hle := four_sub_cos_le_residual hn hφ (by linarith [Real.pi_pos]) hu_lt.le hc
  have hcos_u : Real.cos ((n : ℝ) * (critAngle n - φ)) < 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hu_lt.le hu_gt
  have hcos_φ := Real.cos_le_one φ
  have h1p : 0 ≤ 1 + Real.cos φ := by linarith [Real.neg_one_le_cos φ]
  have hmul : 2 * chebyshevRefinementConst n * (1 + Real.cos φ) ≤ 2 * (5 / 8) * 2 :=
    mul_le_mul (by linarith) (by linarith) h1p (by norm_num)
  linarith

private lemma pos_of_c_nonneg_of_u_mem_Ioo {n : ℕ} (hn : 4 ≤ n) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo 0 (critAngle n))
    (hu0 : 0 < (n : ℝ) * (critAngle n - φ))
    (huπ : (n : ℝ) * (critAngle n - φ) < Real.pi)
    (hc : 0 ≤ 2 - Real.cos φ - chebyshevRefinementConst n * (1 + Real.cos φ)) :
    0 < chebyshevRefinementResidual n (chebyshevRefinementConst n) (-Real.cos φ) := by
  set a : ℝ := chebyshevRefinementConst n
  set φ₀ : ℝ := critAngle n
  set d : ℝ := φ₀ - φ
  set u : ℝ := (n : ℝ) * d
  have ha_pos : 0 < a := (by norm_num : (0 : ℝ) < 1 / 2).trans (half_lt_chebyshevRefinementConst hn)
  have ha_lt1 : a < 1 := chebyshevRefinementConst_lt_one hn
  have hφ₀_lt : φ₀ < Real.pi / 2 := critAngle_lt_pi_div_two hn
  have hφ_lt_pi : φ < Real.pi := hφ.2.trans (hφ₀_lt.trans (half_lt_self Real.pi_pos))
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ_lt_pi
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have htrig := trig_residual_eq hn a hφ
  change chebyshevRefinementResidual n a (-Real.cos φ) =
    2 - Real.cos u - a * (1 + Real.cos φ) +
      (2 - Real.cos φ - a * (1 + Real.cos φ)) * (Real.sin u / ((n : ℝ) * Real.sin φ)) at htrig
  rw [htrig]
  by_cases hu_half : Real.pi / 2 ≤ u
  · have hcos_u := Real.cos_nonpos_of_pi_div_two_le_of_le hu_half (by linarith [Real.pi_pos])
    have hsin_u := Real.sin_nonneg_of_nonneg_of_le_pi hu0.le huπ.le
    have hterm : 0 ≤ (2 - Real.cos φ - a * (1 + Real.cos φ)) *
        (Real.sin u / ((n : ℝ) * Real.sin φ)) := mul_nonneg hc (div_nonneg hsin_u (by positivity))
    have hcos_φ : Real.cos φ < 1 := by
      rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hφ_lt_pi.le hφ.1
    nlinarith
  · push Not at hu_half
    have hsin_u_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 huπ
    have hsin_φ_lt : Real.sin φ < Real.sin φ₀ :=
      Real.strictMonoOn_sin ⟨by linarith [hφ.1, Real.pi_pos], (hφ.2.trans hφ₀_lt).le⟩
        ⟨by linarith [critAngle_pos (n := n) (by omega), Real.pi_pos], hφ₀_lt.le⟩ hφ.2
    have hsin_φ₀_pos : 0 < Real.sin φ₀ := Real.sin_pos_of_pos_of_lt_pi
      (critAngle_pos (by omega)) (hφ₀_lt.trans (half_lt_self Real.pi_pos))
    have hS_ge : Real.sin u / ((n : ℝ) * Real.sin φ₀) ≤ Real.sin u / ((n : ℝ) * Real.sin φ) :=
      div_le_div_of_nonneg_left hsin_u_pos.le (by positivity)
        (mul_le_mul_of_nonneg_left hsin_φ_lt.le hn_pos.le)
    have hmul_a : a * (1 + Real.cos φ₀) = 1 := by
      simpa [a, φ₀, critPoint] using chebyshevRefinementConst_mul_one_sub_critPoint (by omega)
    have hsin_sq : 1 - Real.cos φ₀ = a * Real.sin φ₀ ^ 2 := by
      have hsq := Real.sin_sq_add_cos_sq φ₀
      linear_combination -(1 - Real.cos φ₀) * hmul_a - a * hsq
    have hcos_diff : Real.cos φ - Real.cos φ₀ ≤ d * Real.sin φ₀ := by
      have hcos_φ₀_nonneg : 0 ≤ Real.cos φ₀ := Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [critAngle_pos (by omega : 1 ≤ n), Real.pi_pos], hφ₀_lt.le⟩
      have hsub : Real.cos (φ₀ - d) - Real.cos φ₀ =
          Real.sin φ₀ * Real.sin d - Real.cos φ₀ * (1 - Real.cos d) := by rw [Real.cos_sub]; ring
      rw [show φ = φ₀ - d by dsimp only [d]; ring, hsub]
      have hsin_d := Real.sin_le (sub_nonneg.mpr hφ.2.le)
      nlinarith [Real.cos_le_one d]
    have hstep1 : (1 - Real.cos u) - (a * Real.sin φ₀ / (n : ℝ)) * (u - Real.sin u) -
        ((1 + a) / (n : ℝ) ^ 2) * (u * Real.sin u) ≤
        2 - Real.cos u - a * (1 + Real.cos φ) +
          (2 - Real.cos φ - a * (1 + Real.cos φ)) * (Real.sin u / ((n : ℝ) * Real.sin φ)) := by
      have hid1 : 2 - Real.cos u - a * (1 + Real.cos φ) +
          (2 - Real.cos φ - a * (1 + Real.cos φ)) * (Real.sin u / ((n : ℝ) * Real.sin φ₀)) =
          (1 - Real.cos u) + (1 - Real.cos φ₀) * (Real.sin u / ((n : ℝ) * Real.sin φ₀)) -
            (a + (1 + a) * (Real.sin u / ((n : ℝ) * Real.sin φ₀))) *
              (Real.cos φ - Real.cos φ₀) := by
        linear_combination -(1 + Real.sin u / ((n : ℝ) * Real.sin φ₀)) * hmul_a
      have hid2 : (1 - Real.cos u) + (1 - Real.cos φ₀) * (Real.sin u / ((n : ℝ) * Real.sin φ₀)) -
          (a + (1 + a) * (Real.sin u / ((n : ℝ) * Real.sin φ₀))) * (d * Real.sin φ₀) =
          (1 - Real.cos u) - (a * Real.sin φ₀ / (n : ℝ)) * (u - Real.sin u) -
            ((1 + a) / (n : ℝ) ^ 2) * (u * Real.sin u) := by
        rw [hsin_sq]; field_simp [hn_pos.ne', hsin_φ₀_pos.ne']; dsimp only [u]; ring
      have hlow := mul_le_mul_of_nonneg_left hS_ge hc
      have hlow2 : (a + (1 + a) * (Real.sin u / ((n : ℝ) * Real.sin φ₀))) *
            (Real.cos φ - Real.cos φ₀) ≤
          (a + (1 + a) * (Real.sin u / ((n : ℝ) * Real.sin φ₀))) * (d * Real.sin φ₀) :=
        mul_le_mul_of_nonneg_left hcos_diff (by positivity)
      linarith
    have hcos_t := one_sub_cos_ge_taylor hu0.le
    have hsin_t := Real.sin_ge_sub_cube hu0.le
    have hsin_le_u := Real.sin_le hu0.le
    have hu_lt2 : u < 2 := by linarith only [hu_half, Real.pi_le_four]
    have husq_le4 : u ^ 2 ≤ 4 := by nlinarith only [hu0, hu_lt2]
    have hu3_le : u ^ 3 ≤ 2 * u ^ 2 := by nlinarith only [hu0, hu_lt2]
    have hu4_le : u ^ 4 ≤ 4 * u ^ 2 := by nlinarith only [hu0, husq_le4]
    have h1cos_lb : (1 / 3 : ℝ) * u ^ 2 ≤ 1 - Real.cos u := by linarith only [hcos_t, hu4_le]
    have hsub_u : u - Real.sin u ≤ u ^ 2 / 3 := by linarith only [hsin_t, hu3_le]
    have hsin_φ₀_le := Real.sin_le (critAngle_pos (n := n) (by omega)).le
    have hu2_pos : 0 < u ^ 2 := sq_pos_of_pos hu0
    have hus_le : u * Real.sin u ≤ u ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hsin_le_u hu0.le
    by_cases hn4 : n = 4
    · subst hn4
      have hφ₀_le1 : φ₀ ≤ 1 := by
        simp [φ₀, critAngle, show Even 4 by decide]; linarith only [Real.pi_le_four]
      have haφ : a * Real.sin φ₀ ≤ 1 := by
        calc a * Real.sin φ₀ ≤ 1 * 1 :=
              mul_le_mul ha_lt1.le (hsin_φ₀_le.trans hφ₀_le1) hsin_φ₀_pos.le zero_le_one
          _ = 1 := one_mul 1
      have h2 : a * Real.sin φ₀ / ((4 : ℕ) : ℝ) * (u - Real.sin u) ≤ u ^ 2 / 12 := by
        rw [show ((4 : ℕ) : ℝ) = 4 by norm_num]
        exact (mul_le_mul (div_le_div_of_nonneg_right haφ (by norm_num)) hsub_u
          (sub_nonneg.mpr hsin_le_u) (by norm_num)).trans_eq (by ring)
      have h3 : (1 + a) / ((4 : ℕ) : ℝ) ^ 2 * (u * Real.sin u) ≤ (2 / 16) * u ^ 2 := by
        have ha2 : (1 + a) / ((4 : ℕ) : ℝ) ^ 2 ≤ 2 / 16 := by
          rw [show ((4 : ℕ) : ℝ) ^ 2 = 16 by norm_num]; linarith only [ha_lt1]
        exact mul_le_mul ha2 hus_le (mul_nonneg hu0.le hsin_u_pos.le) (by norm_num)
      have hcomb : (1 / 8 : ℝ) * u ^ 2 ≤
          (1 - Real.cos u) - a * Real.sin φ₀ / ((4 : ℕ) : ℝ) * (u - Real.sin u) -
            (1 + a) / ((4 : ℕ) : ℝ) ^ 2 * (u * Real.sin u) := by
        linarith only [h1cos_lb, h2, h3]
      linarith only [hstep1, hcomb, hu2_pos]
    · have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast (by omega : 5 ≤ n)
      have hn2_ge : (25 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn5]
      have hφ₀_le : φ₀ ≤ 8 / (n : ℝ) := by
        have hpi4 := Real.pi_le_four
        dsimp only [φ₀, critAngle]
        split_ifs <;> exact div_le_div_of_nonneg_right (by linarith only [hpi4]) hn_pos.le
      have h2 : a * Real.sin φ₀ / (n : ℝ) * (u - Real.sin u) ≤ (8 / 75 : ℝ) * u ^ 2 := by
        have haφ : a * Real.sin φ₀ / (n : ℝ) ≤ 8 / (n : ℝ) ^ 2 := by
          have h1 := mul_le_mul ha_lt1.le (hsin_φ₀_le.trans hφ₀_le) hsin_φ₀_pos.le zero_le_one
          rw [one_mul] at h1
          exact (div_le_div_of_nonneg_right h1 hn_pos.le).trans_eq (by ring)
        have haφ25 : a * Real.sin φ₀ / (n : ℝ) ≤ 8 / 25 :=
          haφ.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn2_ge)
        exact (mul_le_mul haφ25 hsub_u (sub_nonneg.mpr hsin_le_u) (by norm_num)).trans_eq (by ring)
      have h3 : (1 + a) / (n : ℝ) ^ 2 * (u * Real.sin u) ≤ (2 / 25 : ℝ) * u ^ 2 := by
        have ha2 : (1 + a) / (n : ℝ) ^ 2 ≤ 2 / 25 :=
          (div_le_div_of_nonneg_right (by linarith only [ha_lt1]) (by positivity)).trans
            (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn2_ge)
        exact mul_le_mul ha2 hus_le (mul_nonneg hu0.le hsin_u_pos.le) (by norm_num)
      have hcomb : (11 / 75 : ℝ) * u ^ 2 ≤
          (1 - Real.cos u) - a * Real.sin φ₀ / (n : ℝ) * (u - Real.sin u) -
            (1 + a) / (n : ℝ) ^ 2 * (u * Real.sin u) := by
        linarith only [h1cos_lb, h2, h3]
      linarith only [hstep1, hcomb, hu2_pos]

private lemma c_two_thirds_even_pos {n : ℕ} (hn : 4 ≤ n) (he : Even n) :
    0 < 2 - Real.cos (2 * Real.pi / (3 * (n : ℝ))) -
      chebyshevRefinementConst n * (1 + Real.cos (2 * Real.pi / (3 * (n : ℝ)))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set t : ℝ := Real.pi / (n : ℝ)
  have ht_pos : 0 < t := div_pos Real.pi_pos hn_pos
  have ht_le : t ≤ Real.pi / 4 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hn)
  have htsq : t ^ 2 < 0.63 := by
    have ht_lt : t < 0.79 := ht_le.trans_lt (by linarith [Real.pi_lt_d2])
    nlinarith
  have hcos_t := Real.one_sub_sq_div_two_le_cos (x := t)
  have hcos_23 := one_sub_cos_ge_taylor (u := 2 * t / 3) (by positivity)
  have hden_pos : 0 < 1 + Real.cos t := by
    have : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith, ht_le.trans_lt
      (div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by norm_num))⟩
    linarith
  rw [show 2 * Real.pi / (3 * (n : ℝ)) = 2 * t / 3 by dsimp only [t]; ring,
    chebyshevRefinementConst_even he]
  have hdiff_pos : 0 < (1 - Real.cos (2 * t / 3)) * (2 + Real.cos t) - (1 - Real.cos t) := by
    have h2c : 2.685 ≤ 2 + Real.cos t := by linarith
    have h1 : t ^ 2 * 0.217 ≤ 1 - Real.cos (2 * t / 3) := by nlinarith [sq_nonneg t]
    have hmul : (t ^ 2 * 0.217) * 2.685 ≤ (1 - Real.cos (2 * t / 3)) * (2 + Real.cos t) :=
      mul_le_mul h1 h2c (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))
    nlinarith [sq_pos_of_pos ht_pos]
  have heq : (2 - Real.cos (2 * t / 3) - (1 + Real.cos t)⁻¹ * (1 + Real.cos (2 * t / 3))) *
      (1 + Real.cos t) = (1 - Real.cos (2 * t / 3)) * (2 + Real.cos t) - (1 - Real.cos t) := by
    field_simp [hden_pos.ne']; ring
  exact pos_of_mul_pos_left (heq.symm ▸ hdiff_pos) hden_pos.le

private lemma chebyshevRefinementConst_lt_five_eighths_even {n : ℕ} (hn : 4 ≤ n) (he : Even n) :
    chebyshevRefinementConst n < 5 / 8 := by
  have hpi4 : Real.pi / (n : ℝ) ≤ Real.pi / 4 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hn)
  have hcos : Real.sqrt 2 / 2 ≤ Real.cos (Real.pi / (n : ℝ)) := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hpi4
  have hsqrt2 : (3 / 5 : ℝ) < Real.sqrt 2 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  rw [chebyshevRefinementConst_even he, inv_lt_comm₀ (by linarith) (by norm_num)]; linarith

private lemma chebyshevRefinementResidual_pos_on_Ioo_even {n : ℕ} (hn : 4 ≤ n) (he : Even n)
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) (critPoint n)) :
    0 < chebyshevRefinementResidual n (chebyshevRefinementConst n) x := by
  set φ : ℝ := Real.arccos (-x)
  have hcrit_eq : critAngle n = Real.pi / (n : ℝ) := by simp [critAngle, he]
  have hφ₀_lt : Real.pi / (n : ℝ) < Real.pi / 2 := hcrit_eq ▸ critAngle_lt_pi_div_two hn
  have hxcos : -x = Real.cos φ :=
    (Real.cos_arccos (by linarith [hx.2, (critPoint_mem_Ioo hn).2]) (by linarith [hx.1])).symm
  have hφ_pos : 0 < φ := Real.arccos_pos.mpr (by linarith [hx.1])
  have hφ_lt_φ₀ : φ < Real.pi / (n : ℝ) := by
    have hcos_gt : Real.cos (Real.pi / (n : ℝ)) < Real.cos φ := by
      have : critPoint n = -Real.cos (Real.pi / (n : ℝ)) := by simp [critPoint, hcrit_eq]
      linarith [hx.2, hxcos]
    exact (Real.strictAntiOn_cos.lt_iff_gt ⟨by positivity, hφ₀_lt.le.trans
      (half_le_self Real.pi_pos.le)⟩ ⟨hφ_pos.le, Real.arccos_le_pi _⟩).mp hcos_gt
  have hφ_mem : φ ∈ Set.Ioo 0 (critAngle n) := ⟨hφ_pos, hcrit_eq ▸ hφ_lt_φ₀⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hu0 : 0 < (n : ℝ) * (critAngle n - φ) := mul_pos hn_pos (sub_pos.mpr hφ_mem.2)
  have huπ : (n : ℝ) * (critAngle n - φ) < Real.pi := by
    rw [hcrit_eq, mul_sub, mul_div_cancel₀ _ hn_pos.ne']; linarith [mul_pos hn_pos hφ_pos]
  rw [show x = -Real.cos φ by linarith [hxcos]]
  by_cases hc : 0 ≤ 2 - Real.cos φ - chebyshevRefinementConst n * (1 + Real.cos φ)
  · exact pos_of_c_nonneg_of_u_mem_Ioo hn hφ_mem hu0 huπ hc
  · push Not at hc
    have ha_pos : 0 < chebyshevRefinementConst n :=
      (by norm_num : (0 : ℝ) < 1 / 2).trans (half_lt_chebyshevRefinementConst hn)
    have hcos_lt : Real.cos (2 * Real.pi / (3 * (n : ℝ))) < Real.cos φ := by
      have := c_two_thirds_even_pos hn he; nlinarith
    have hφ_lt_23 : φ < 2 * Real.pi / (3 * (n : ℝ)) :=
      (Real.strictAntiOn_cos.lt_iff_gt ⟨by positivity, by
        rw [div_le_iff₀ (by positivity)]
        have : (4 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [Real.pi_pos]⟩ ⟨hφ_pos.le, Real.arccos_le_pi _⟩).mp hcos_lt
    have hu_gt : Real.pi / 3 < (n : ℝ) * (critAngle n - φ) := by
      rw [hcrit_eq, mul_sub, mul_div_cancel₀ _ hn_pos.ne']
      have hmul : (n : ℝ) * φ < 2 * Real.pi / 3 :=
        (mul_lt_mul_of_pos_left hφ_lt_23 hn_pos).trans_eq (by field_simp [hn_pos.ne'])
      linarith
    exact pos_of_c_nonpos_of_pi_div_three_lt hn hφ_mem hu_gt huπ hc.le
      (chebyshevRefinementConst_lt_five_eighths_even hn he)

private lemma odd_chebyshevRefinementResidual_inner_pos {n : ℕ} (hn : 5 ≤ n) (ho : Odd n)
    {φ : ℝ} (hφ0 : 0 < φ) (hφ_le : φ ≤ Real.pi / (2 * (n : ℝ))) :
    0 < chebyshevRefinementResidual n (chebyshevRefinementConst n) (-Real.cos φ) := by
  set a : ℝ := chebyshevRefinementConst n
  set v : ℝ := (n : ℝ) * φ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hφ_lt : φ < 2 * Real.pi / (n : ℝ) := hφ_le.trans_lt
    (by rw [div_lt_div_iff₀ (by positivity) hn_pos]; nlinarith [Real.pi_pos])
  have htrig := trig_residual_odd_eq hn ho a hφ0 hφ_lt
  set R : ℝ := Real.sin v / ((n : ℝ) * Real.sin φ)
  have hdecomp : chebyshevRefinementResidual n a (-Real.cos φ) =
      (1 - Real.cos v) - (2 * a - 1) * (1 - R) + (a - (1 + a) * R) * (1 - Real.cos φ) := by
    rw [htrig]; dsimp only [R, v]; ring
  have hv0 : 0 < v := mul_pos hn_pos hφ0
  have hv_le : v ≤ Real.pi / 2 := by
    calc v ≤ (n : ℝ) * (Real.pi / (2 * (n : ℝ))) := mul_le_mul_of_nonneg_left hφ_le hn_pos.le
      _ = Real.pi / 2 := by field_simp [hn_pos.ne']
  have hv_le2 : v ≤ 2 := hv_le.trans (by linarith [Real.pi_le_four])
  have hsin_v : 0 < Real.sin v :=
    Real.sin_pos_of_pos_of_lt_pi hv0 (hv_le.trans_lt (half_lt_self Real.pi_pos))
  have hn5R : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hφ_lt_pi : φ < Real.pi := hφ_le.trans_lt (div_lt_self Real.pi_pos (by nlinarith))
  have hsin_φ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφ_lt_pi
  have hR_le1 : R ≤ 1 := div_le_one_of_le₀ (by
    calc Real.sin v ≤ |Real.sin ((n : ℝ) * φ)| := le_abs_self _
      _ ≤ (n : ℝ) * |Real.sin φ| := abs_sin_nat_mul_le n φ
      _ = (n : ℝ) * Real.sin φ := by rw [abs_of_pos hsin_φ]) (by positivity)
  have hR_ge : 1 - v ^ 2 / 6 ≤ R := by
    have h1 : Real.sin v / v ≤ R := div_le_div_of_nonneg_left hsin_v.le (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sin_le hφ0.le) hn_pos.le)
    have h2 : 1 - v ^ 2 / 6 ≤ Real.sin v / v := by
      rw [le_div_iff₀ hv0]; linarith [Real.sin_ge_sub_cube hv0.le]
    exact h2.trans h1
  have ha_lo := half_lt_chebyshevRefinementConst (by omega : 4 ≤ n)
  have ha_hi := chebyshevRefinementConst_lt_one (by omega : 4 ≤ n)
  have hcos_v : (1 / 3 : ℝ) * v ^ 2 ≤ 1 - Real.cos v := by
    have hv2_le4 : v ^ 2 ≤ 4 := by nlinarith [hv0]
    have hv4_le : v ^ 4 ≤ 4 * v ^ 2 := by nlinarith [sq_nonneg v]
    have := one_sub_cos_ge_taylor hv0.le
    linarith
  have h2a_bnd : (2 * a - 1) * (1 - R) ≤ v ^ 2 / 6 := by nlinarith
  have hcos_φ : (a - (1 + a) * R) * (1 - Real.cos φ) ≥ -(v ^ 2 / 50) := by
    have haR : -1 ≤ a - (1 + a) * R := by nlinarith
    have h1cos0 : 0 ≤ 1 - Real.cos φ := sub_nonneg.mpr (Real.cos_le_one φ)
    have h1cos := Real.one_sub_sq_div_two_le_cos (x := φ)
    have hφ_sq : φ ^ 2 / 2 ≤ v ^ 2 / 50 := by
      have : (25 : ℝ) * φ ^ 2 ≤ v ^ 2 := by
        have : (25 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        nlinarith [sq_nonneg φ]
      linarith
    have hmul1 : (-1 : ℝ) * (1 - Real.cos φ) ≤ (a - (1 + a) * R) * (1 - Real.cos φ) :=
      mul_le_mul_of_nonneg_right haR h1cos0
    linarith
  have hv2_pos : 0 < v ^ 2 := sq_pos_of_pos hv0
  rw [hdecomp]; linarith

private lemma c_pi_div_neg {n : ℕ} (hn : 3 ≤ n) (ho : Odd n) :
    2 - Real.cos (Real.pi / (n : ℝ)) -
      chebyshevRefinementConst n * (1 + Real.cos (Real.pi / (n : ℝ))) < 0 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set t : ℝ := Real.pi / (n : ℝ)
  have ht_pos : 0 < t := div_pos Real.pi_pos hn_pos
  have ht_lt : t < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hn_pos (by norm_num)]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have hc_pos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht_lt⟩
  have hc_lt1 : Real.cos t < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (ht_lt.le.trans (half_le_self Real.pi_pos.le))
      ht_pos
  have hcos_2t : Real.cos (2 * Real.pi / (n : ℝ)) = 2 * Real.cos t ^ 2 - 1 := by
    rw [show 2 * Real.pi / (n : ℝ) = 2 * t by dsimp only [t]; ring, Real.cos_two_mul]
  have hden_pos : 0 < 1 + Real.cos (2 * Real.pi / (n : ℝ)) := by rw [hcos_2t]; nlinarith
  rw [chebyshevRefinementConst_odd ho]
  have heq : (2 - Real.cos t - (1 + Real.cos (2 * Real.pi / (n : ℝ)))⁻¹ * (1 + Real.cos t)) *
      (1 + Real.cos (2 * Real.pi / (n : ℝ))) =
      (1 - Real.cos t) * (2 * Real.cos t * (Real.cos t - 1) - 1) := by
    field_simp [hden_pos.ne']; rw [hcos_2t]; ring
  have h1c : 0 < 1 - Real.cos t := sub_pos.mpr hc_lt1
  have h2c : 2 * Real.cos t * (Real.cos t - 1) - 1 < 0 := by nlinarith
  exact neg_of_mul_neg_left (heq.symm ▸ mul_neg_of_pos_of_neg h1c h2c) hden_pos.le

private lemma odd_chebyshevRefinementResidual_mid_pos {n : ℕ} (hn : 5 ≤ n) (ho : Odd n)
    {φ : ℝ} (hφ1 : Real.pi / (2 * (n : ℝ)) ≤ φ) (hφ2 : φ ≤ Real.pi / (n : ℝ)) :
    0 < chebyshevRefinementResidual n (chebyshevRefinementConst n) (-Real.cos φ) := by
  set a : ℝ := chebyshevRefinementConst n
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hφ0 : 0 < φ := lt_of_lt_of_le (by positivity) hφ1
  have hφ_lt : φ < 2 * Real.pi / (n : ℝ) :=
    hφ2.trans_lt (div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hn_pos)
  rw [trig_residual_odd_eq hn ho a hφ0 hφ_lt]
  have hv1 : Real.pi / 2 ≤ (n : ℝ) * φ := by
    calc Real.pi / 2 = (n : ℝ) * (Real.pi / (2 * (n : ℝ))) := by field_simp [hn_pos.ne']
      _ ≤ (n : ℝ) * φ := mul_le_mul_of_nonneg_left hφ1 hn_pos.le
  have hv2 : (n : ℝ) * φ ≤ Real.pi := by
    calc (n : ℝ) * φ ≤ (n : ℝ) * (Real.pi / (n : ℝ)) := mul_le_mul_of_nonneg_left hφ2 hn_pos.le
      _ = Real.pi := mul_div_cancel₀ _ hn_pos.ne'
  have hcos_v := Real.cos_nonpos_of_pi_div_two_le_of_le hv1 (hv2.trans (by linarith [Real.pi_pos]))
  have hsin_v := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hv2
  have hφ_lt_pi : φ < Real.pi :=
    hφ2.trans_lt (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < n)))
  have hsin_φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφ_lt_pi
  have ha_pos : 0 < a :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans (half_lt_chebyshevRefinementConst (by omega))
  have ha_lt1 : a < 1 := chebyshevRefinementConst_lt_one (by omega)
  have hc_le : 2 - Real.cos φ - a * (1 + Real.cos φ) < 0 := by
    have hcos_ge := Real.cos_le_cos_of_nonneg_of_le_pi hφ0.le (div_lt_self Real.pi_pos
      (by exact_mod_cast (by omega : 1 < n))).le hφ2
    have hc_pi := c_pi_div_neg (by omega) ho; nlinarith
  have hterm : 0 ≤ (2 - Real.cos φ - a * (1 + Real.cos φ)) *
      (-Real.sin ((n : ℝ) * φ) / ((n : ℝ) * Real.sin φ)) := by
    have hden_pos : 0 < (n : ℝ) * Real.sin φ := mul_pos hn_pos hsin_φ
    have h1 : 0 ≤ -((2 - Real.cos φ - a * (1 + Real.cos φ)) *
        (Real.sin ((n : ℝ) * φ) / ((n : ℝ) * Real.sin φ))) :=
      neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hc_le.le (div_nonneg hsin_v hden_pos.le))
    have h2 : (2 - Real.cos φ - a * (1 + Real.cos φ)) *
          (-Real.sin ((n : ℝ) * φ) / ((n : ℝ) * Real.sin φ)) =
        -((2 - Real.cos φ - a * (1 + Real.cos φ)) *
          (Real.sin ((n : ℝ) * φ) / ((n : ℝ) * Real.sin φ))) := by ring
    linarith
  have hcos_φ : Real.cos φ < 1 := by
    rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hφ_lt_pi.le hφ0
  nlinarith

private lemma cos_two_pi_div_five :
    Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  rw [show 2 * Real.pi / (5 : ℝ) = 2 * (Real.pi / 5) by ring, Real.cos_two_mul,
    Real.cos_pi_div_five]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num); nlinarith

private lemma chebyshevRefinementConst_five :
    chebyshevRefinementConst 5 = 3 - Real.sqrt 5 := by
  rw [chebyshevRefinementConst_odd (by decide : Odd 5),
    show 2 * Real.pi / ((5 : ℕ) : ℝ) = 2 * Real.pi / 5 by norm_num, cos_two_pi_div_five]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hden : 1 + (Real.sqrt 5 - 1) / 4 ≠ 0 := by
    have : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num); linarith
  exact inv_eq_of_mul_eq_one_right (by nlinarith)

private lemma odd_outer_neg_five_aux {φ : ℝ} (hφ_gt : Real.pi / 5 < φ)
    (hφ_lt : φ < 2 * Real.pi / 5)
    (hc : 2 - Real.cos φ - chebyshevRefinementConst 5 * (1 + Real.cos φ) < 0) :
    0 < chebyshevRefinementResidual 5 (chebyshevRefinementConst 5) (-Real.cos φ) := by
  set a : ℝ := chebyshevRefinementConst 5
  have hcrit5 : critAngle 5 = 2 * Real.pi / 5 := by
    simp [critAngle, Nat.not_even_iff_odd.mpr (by decide : Odd 5)]
  have hφ_mem : φ ∈ Set.Ioo 0 (critAngle 5) := ⟨lt_trans (by positivity) hφ_gt, hcrit5 ▸ hφ_lt⟩
  have ha_eq : a = 3 - Real.sqrt 5 := chebyshevRefinementConst_five
  have hsqrt5_gt : 2.236 < Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  have hsqrt5_lt4 : Real.sqrt 5 < 4 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  have hc_415 : 0 < 2 - Real.cos (4 * Real.pi / 15) - a * (1 + Real.cos (4 * Real.pi / 15)) := by
    have hcos_415 : Real.cos (4 * Real.pi / 15) < 0.6971 := by
      have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num)
        (by linarith [Real.pi_le_four])
        (by linarith [Real.pi_gt_three] : (4 / 5 : ℝ) < 4 * Real.pi / 15)
      have h2 := one_sub_cos_ge_taylor (u := 4 / 5) (by norm_num)
      norm_num at h2; linarith
    rw [ha_eq]; nlinarith
  have hcos_lt : Real.cos (4 * Real.pi / 15) < Real.cos φ := by
    have ha_pos : 0 < a := (by norm_num : (0 : ℝ) < 1 / 2).trans
      (half_lt_chebyshevRefinementConst (by decide))
    nlinarith
  have hφ_lt_415 : φ < 4 * Real.pi / 15 :=
    (Real.strictAntiOn_cos.lt_iff_gt ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨hφ_mem.1.le, by linarith [hφ_lt, Real.pi_pos]⟩).mp hcos_lt
  set u : ℝ := (5 : ℝ) * (critAngle 5 - φ)
  have hu_gt : 2 * Real.pi / 3 < u := by dsimp only [u]; rw [hcrit5]; linarith
  have hu_lt : u < Real.pi := by dsimp only [u]; rw [hcrit5]; linarith
  have hcos_u : Real.cos u < -(1 / 2 : ℝ) := by
    have h23 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    rw [← h23]; exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hu_lt.le hu_gt
  have hu0 : 0 ≤ (5 : ℝ) * (critAngle 5 - φ) := by
    change 0 ≤ u; linarith [Real.pi_pos]
  have hle := four_sub_cos_le_residual (n := 5) (by decide) hφ_mem hu0 hu_lt.le hc.le
  rw [show ((5 : ℕ) : ℝ) = 5 by norm_num] at hle
  dsimp only [u] at hcos_u
  have hcos_φ_le : Real.cos φ ≤ 1 := Real.cos_le_one φ
  have h1p : 0 ≤ 1 + Real.cos φ := by linarith [Real.neg_one_le_cos φ]
  have ha_lt08 : a < 4 / 5 := by rw [ha_eq]; linarith
  have hmul : 2 * chebyshevRefinementConst 5 * (1 + Real.cos φ) ≤ 2 * (4 / 5) * 2 := by
    change 2 * a * (1 + Real.cos φ) ≤ 2 * (4 / 5) * 2
    exact mul_le_mul (by linarith) (by linarith) h1p (by norm_num)
  linarith

private lemma cos_two_pi_div_ge_three_fifths {n : ℕ} (hn : 7 ≤ n) :
    (3 / 5 : ℝ) < Real.cos (2 * Real.pi / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpi7 : Real.pi / (n : ℝ) ≤ Real.pi / 7 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hn)
  have h2pi : 2 * Real.pi / (n : ℝ) ≤ 2 * Real.pi / 7 := by
    rw [show 2 * Real.pi / (n : ℝ) = 2 * (Real.pi / (n : ℝ)) by ring,
      show 2 * Real.pi / 7 = 2 * (Real.pi / 7) by ring]
    linarith
  have hcos_ge : Real.cos (2 * Real.pi / 7) ≤ Real.cos (2 * Real.pi / (n : ℝ)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) h2pi
  set x : ℝ := Real.pi / 7
  have hx_pos : 0 < x := by dsimp only [x]; positivity
  have hx_lo : 3 / 7 < x := by dsimp only [x]; linarith [Real.pi_gt_three]
  have hx_hi : x < 0.45 := by dsimp only [x]; linarith [Real.pi_lt_d2]
  have hbound := Real.sin_bound (x := x) (by rw [abs_of_pos hx_pos]; linarith)
  have hsin_le : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 100 := by
    have h1 := (abs_le.mp hbound).2
    rw [abs_of_pos hx_pos] at h1
    linarith
  have hsin_lt : Real.sin x < 0.44 := by
    have hpow3 : (3 / 7 : ℝ) ^ 3 < x ^ 3 := pow_lt_pow_left₀ hx_lo (by norm_num) (by norm_num)
    have hpow5 : x ^ 5 < (0.45 : ℝ) ^ 5 := pow_lt_pow_left₀ hx_hi hx_pos.le (by norm_num)
    linarith
  have hsin_nonneg : 0 ≤ Real.sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi hx_pos.le (by linarith [Real.pi_gt_three])
  have hcos_2x : Real.cos (2 * Real.pi / 7) = 1 - 2 * Real.sin x ^ 2 := by
    rw [show 2 * Real.pi / 7 = 2 * x by dsimp only [x]; ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq x]
  have hlt_sq : Real.sin x ^ 2 < 0.44 ^ 2 := by nlinarith
  linarith

private lemma odd_outer_neg_ge_seven_aux {n : ℕ} (hn : 7 ≤ n) (ho : Odd n) {φ : ℝ}
    (hφ_gt : Real.pi / (n : ℝ) < φ) (hφ_lt : φ < 2 * Real.pi / (n : ℝ))
    (hc : 2 - Real.cos φ - chebyshevRefinementConst n * (1 + Real.cos φ) < 0) :
    0 < chebyshevRefinementResidual n (chebyshevRefinementConst n) (-Real.cos φ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set a : ℝ := chebyshevRefinementConst n
  set t : ℝ := 2 * Real.pi / (n : ℝ)
  have hcrit : critAngle n = t := by simp [critAngle, Nat.not_even_iff_odd.mpr ho, t]
  have hφ_mem : φ ∈ Set.Ioo 0 (critAngle n) := ⟨lt_trans (by positivity) hφ_gt, hcrit ▸ hφ_lt⟩
  have hcos_gt : (3 / 5 : ℝ) < Real.cos t := cos_two_pi_div_ge_three_fifths hn
  have ha_lt : a < 5 / 8 := by
    rw [show a = chebyshevRefinementConst n from rfl, chebyshevRefinementConst_odd ho,
      inv_lt_comm₀ (by linarith) (by norm_num)]
    linarith
  have ht_pos : 0 < t := by positivity
  have ht_lt : t < 0.9 := by
    have : (7 : ℝ) ≤ n := by exact_mod_cast hn
    rw [show t = 2 * Real.pi / (n : ℝ) from rfl, div_lt_iff₀ hn_pos]; nlinarith [Real.pi_lt_d2]
  have h56_pos : 0 < 2 - Real.cos (5 * t / 6) - a * (1 + Real.cos (5 * t / 6)) := by
    have hden_pos : 0 < 1 + Real.cos t := by linarith
    have hcos_t := Real.one_sub_sq_div_two_le_cos (x := t)
    have hcos_56 := one_sub_cos_ge_taylor (u := 5 * t / 6) (by positivity)
    have htsq : t ^ 2 < 0.81 := by nlinarith
    have hdiff_pos : 0 < (1 - Real.cos (5 * t / 6)) * (2 + Real.cos t) - (1 - Real.cos t) := by
      have h1 : t ^ 2 * 0.33 ≤ 1 - Real.cos (5 * t / 6) := by nlinarith [sq_nonneg t]
      have h2 : (2.6 : ℝ) ≤ 2 + Real.cos t := by linarith
      have hmul : (t ^ 2 * 0.33) * 2.6 ≤ (1 - Real.cos (5 * t / 6)) * (2 + Real.cos t) :=
        mul_le_mul h1 h2 (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))
      nlinarith [sq_pos_of_pos ht_pos]
    have heq : (2 - Real.cos (5 * t / 6) - (1 + Real.cos t)⁻¹ * (1 + Real.cos (5 * t / 6))) *
        (1 + Real.cos t) = (1 - Real.cos (5 * t / 6)) * (2 + Real.cos t) - (1 - Real.cos t) := by
      field_simp [hden_pos.ne']; ring
    rw [show a = (1 + Real.cos t)⁻¹ from chebyshevRefinementConst_odd ho]
    exact pos_of_mul_pos_left (heq.symm ▸ hdiff_pos) hden_pos.le
  have ha_pos : 0 < a := (by norm_num : (0 : ℝ) < 1 / 2).trans
    (half_lt_chebyshevRefinementConst (by omega))
  have hcos_lt : Real.cos (5 * t / 6) < Real.cos φ := by nlinarith
  have hφ_lt_56 : φ < 5 * t / 6 :=
    (Real.strictAntiOn_cos.lt_iff_gt ⟨by positivity, by linarith [ht_lt, Real.pi_gt_three]⟩
      ⟨hφ_mem.1.le, by linarith [hφ_lt, ht_lt, Real.pi_gt_three]⟩).mp hcos_lt
  set u : ℝ := (n : ℝ) * (critAngle n - φ)
  have hu_gt : Real.pi / 3 < u := by
    dsimp only [u]; rw [hcrit]
    have hmul : (n : ℝ) * φ < 5 * Real.pi / 3 :=
      (mul_lt_mul_of_pos_left hφ_lt_56 hn_pos).trans_eq
        (by dsimp only [t]; field_simp [hn_pos.ne']; ring)
    have hnt : (n : ℝ) * t = 2 * Real.pi := mul_div_cancel₀ _ hn_pos.ne'
    linarith
  have hu_lt : u < Real.pi := by
    dsimp only [u]; rw [hcrit]
    have : Real.pi < (n : ℝ) * φ := (div_lt_iff₀ hn_pos).mp hφ_gt |>.trans_eq (mul_comm _ _)
    have hnt : (n : ℝ) * t = 2 * Real.pi := mul_div_cancel₀ _ hn_pos.ne'
    linarith
  exact pos_of_c_nonpos_of_pi_div_three_lt (by omega) hφ_mem hu_gt hu_lt hc.le ha_lt

private lemma chebyshevRefinementResidual_pos_on_Ioo_odd {n : ℕ} (hn : 4 ≤ n) (ho : Odd n)
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) (critPoint n)) :
    0 < chebyshevRefinementResidual n (chebyshevRefinementConst n) x := by
  have hn5 : 5 ≤ n := by rcases ho with ⟨k, rfl⟩; omega
  set φ : ℝ := Real.arccos (-x)
  have hcrit_eq : critAngle n = 2 * Real.pi / (n : ℝ) := by
    simp [critAngle, Nat.not_even_iff_odd.mpr ho]
  have hφ₀_lt : 2 * Real.pi / (n : ℝ) < Real.pi / 2 := hcrit_eq ▸ critAngle_lt_pi_div_two hn
  have hxcos : -x = Real.cos φ :=
    (Real.cos_arccos (by linarith [hx.2, (critPoint_mem_Ioo hn).2]) (by linarith [hx.1])).symm
  have hφ_pos : 0 < φ := Real.arccos_pos.mpr (by linarith [hx.1])
  have hφ_lt_φ₀ : φ < 2 * Real.pi / (n : ℝ) := by
    have hcos_gt : Real.cos (2 * Real.pi / (n : ℝ)) < Real.cos φ := by
      have : critPoint n = -Real.cos (2 * Real.pi / (n : ℝ)) := by simp [critPoint, hcrit_eq]
      linarith [hx.2, hxcos]
    exact (Real.strictAntiOn_cos.lt_iff_gt ⟨by positivity, hφ₀_lt.le.trans
      (half_le_self Real.pi_pos.le)⟩ ⟨hφ_pos.le, Real.arccos_le_pi _⟩).mp hcos_gt
  rw [show x = -Real.cos φ by linarith [hxcos]]
  rcases le_or_gt φ (Real.pi / (2 * (n : ℝ))) with h1 | h1
  · exact odd_chebyshevRefinementResidual_inner_pos hn5 ho hφ_pos h1
  · rcases le_or_gt φ (Real.pi / (n : ℝ)) with h2 | h2
    · exact odd_chebyshevRefinementResidual_mid_pos hn5 ho h1.le h2
    · have hφ_mem : φ ∈ Set.Ioo 0 (critAngle n) := ⟨hφ_pos, hcrit_eq ▸ hφ_lt_φ₀⟩
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hu0 : 0 < (n : ℝ) * (critAngle n - φ) := mul_pos hn_pos (sub_pos.mpr hφ_mem.2)
      have huπ : (n : ℝ) * (critAngle n - φ) < Real.pi := by
        rw [hcrit_eq, mul_sub, mul_div_cancel₀ _ hn_pos.ne']
        have : Real.pi < (n : ℝ) * φ := (div_lt_iff₀ hn_pos).mp h2 |>.trans_eq (mul_comm _ _)
        linarith
      by_cases hc : 0 ≤ 2 - Real.cos φ - chebyshevRefinementConst n * (1 + Real.cos φ)
      · exact pos_of_c_nonneg_of_u_mem_Ioo hn hφ_mem hu0 huπ hc
      · push Not at hc
        by_cases hn5eq : n = 5
        · subst hn5eq
          exact odd_outer_neg_five_aux (by simpa using h2) (by simpa using hφ_lt_φ₀) hc
        · have hn7 : 7 ≤ n := by rcases ho with ⟨k, rfl⟩; omega
          exact odd_outer_neg_ge_seven_aux hn7 ho h2 hφ_lt_φ₀ hc

/-! ### Section 6: Theorem A, Equality Cases, Optimality, Robertson & Askey--Gasper -/

/-- Strict positivity of `chebyshevRefinementResidual n (chebyshevRefinementConst n) x` on `[-1, 1]`
away from the exact equality points (`x = 1`, the interior contact node `x = -cos φ₀`, and `x = -1`
when `n` is odd), for `4 ≤ n`. -/
theorem chebyshevRefinementResidual_pos {n : ℕ} (hn : 4 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hx1 : x ≠ 1)
    (hxm : x ≠ -(if Even n then Real.cos (Real.pi / (n : ℝ))
      else Real.cos (2 * Real.pi / (n : ℝ))))
    (hxneg : ¬(Odd n ∧ x = -1)) :
    0 < chebyshevRefinementResidual n (chebyshevRefinementConst n) x := by
  have hxm' : x ≠ critPoint n := by
    simpa [critPoint, critAngle, apply_ite Real.cos] using hxm
  rcases le_or_gt (0 : ℝ) x with hx0 | hx0
  · exact chebyshevRefinementResidual_pos_on_Ico_zero_one hn ⟨hx0, lt_of_le_of_ne hx.2 hx1⟩
  · rcases lt_trichotomy (critPoint n) x with hcx | hcx | hcx
    · exact chebyshevRefinementResidual_pos_on_Ioc_crit_zero hn ⟨hcx, hx0.le⟩
    · exact absurd hcx.symm hxm'
    · rcases eq_or_lt_of_le hx.1 with rfl | hxgt1
      · rcases Nat.even_or_odd n with he | ho
        · rw [chebyshevRefinementResidual_eval_neg_one_even (by omega) he]
          linarith [chebyshevRefinementConst_lt_one hn]
        · exact absurd ⟨ho, rfl⟩ hxneg
      · rcases Nat.even_or_odd n with he | ho
        · exact chebyshevRefinementResidual_pos_on_Ioo_even hn he ⟨hxgt1, hcx⟩
        · exact chebyshevRefinementResidual_pos_on_Ioo_odd hn ho ⟨hxgt1, hcx⟩

/-- Nonnegativity of `chebyshevRefinementResidual n (chebyshevRefinementConst n) x` on `[-1, 1]`
for all `1 ≤ n`. -/
theorem chebyshevRefinementResidual_nonneg {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ chebyshevRefinementResidual n (chebyshevRefinementConst n) x := by
  match n with
  | 0 => omega
  | 1 => rw [chebyshevRefinementResidual_one]
  | 2 => rw [chebyshevRefinementResidual_two]
  | 3 => rw [chebyshevRefinementResidual_three]
  | m + 4 =>
    by_cases hx1 : x = 1
    · subst hx1; rw [chebyshevRefinementResidual_eval_one (by omega)]
    · by_cases hxm : x = critPoint (m + 4)
      · subst hxm; rw [chebyshevRefinementResidual_eval_critPoint (by omega), sub_self, zero_mul]
      · by_cases hxneg : Odd (m + 4) ∧ x = -1
        · rw [hxneg.2, chebyshevRefinementResidual_eval_neg_one_odd (by omega) hxneg.1]
        · have hxm' : x ≠ -(if Even (m + 4) then Real.cos (Real.pi / ((m + 4 : ℕ) : ℝ))
              else Real.cos (2 * Real.pi / ((m + 4 : ℕ) : ℝ))) := by
            simpa [critPoint, critAngle, apply_ite Real.cos] using hxm
          exact (chebyshevRefinementResidual_pos (by omega) hx hx1 hxm' hxneg).le

/-- Chebyshev refinement inequality (`4 ≤ n`, `x ∈ [-1, 1]`) written directly in terms of
`chebyshevRefinementConst n`. -/
theorem chebyshevRefinementResidual_ge {n : ℕ} (hn : 4 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ (T ℝ n).eval x + 2 - ((x + 2) / (n : ℝ) ^ 2) * (T ℝ n).derivative.eval x -
      chebyshevRefinementConst n * ((1 - x) / (n : ℝ) ^ 2) *
        ((n : ℝ) ^ 2 - (T ℝ n).derivative.eval x) := by
  simpa only [chebyshevRefinementResidual_def] using
    chebyshevRefinementResidual_nonneg (by omega) hx

/-- Exact equality characterization for even `n ≥ 4` on `[-1, 1]`: equality holds if and only if
`x = 1` or `x = -cos (π / n)`. -/
theorem chebyshevRefinementResidual_eq_zero_iff_even {n : ℕ} (hn : 4 ≤ n) (he : Even n)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    chebyshevRefinementResidual n (chebyshevRefinementConst n) x = 0 ↔
      x = 1 ∨ x = -Real.cos (Real.pi / (n : ℝ)) := by
  have hcrit : critPoint n = -Real.cos (Real.pi / (n : ℝ)) := by simp [critPoint, critAngle, he]
  refine ⟨fun hz ↦ ?_, ?_⟩
  · by_contra hnot; push Not at hnot
    have hxneg : ¬(Odd n ∧ x = -1) := fun h ↦ (Nat.not_odd_iff_even.mpr he) h.1
    have hxm : x ≠ -(if Even n then Real.cos (Real.pi / (n : ℝ))
        else Real.cos (2 * Real.pi / (n : ℝ))) := by
      simpa [he] using hnot.2
    exact (chebyshevRefinementResidual_pos hn hx hnot.1 hxm hxneg).ne' hz
  · rintro (rfl | rfl)
    · exact chebyshevRefinementResidual_eval_one (by omega) _
    · rw [← hcrit, chebyshevRefinementResidual_eval_critPoint (by omega), sub_self, zero_mul]

/-- Exact equality characterization for odd `n ≥ 4` on `[-1, 1]`: equality holds if and only if
`x = 1`, `x = -1`, or `x = -cos (2 * π / n)`. -/
theorem chebyshevRefinementResidual_eq_zero_iff_odd {n : ℕ} (hn : 4 ≤ n) (ho : Odd n)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    chebyshevRefinementResidual n (chebyshevRefinementConst n) x = 0 ↔
      x = 1 ∨ x = -1 ∨ x = -Real.cos (2 * Real.pi / (n : ℝ)) := by
  have hcrit : critPoint n = -Real.cos (2 * Real.pi / (n : ℝ)) := by
    simp [critPoint, critAngle, Nat.not_even_iff_odd.mpr ho]
  refine ⟨fun hz ↦ ?_, ?_⟩
  · by_contra hnot; push Not at hnot
    have hxm : x ≠ -(if Even n then Real.cos (Real.pi / (n : ℝ))
        else Real.cos (2 * Real.pi / (n : ℝ))) := by
      simpa [Nat.not_even_iff_odd.mpr ho] using hnot.2.2
    exact (chebyshevRefinementResidual_pos hn hx hnot.1 hxm (fun h ↦ hnot.2.1 h.2)).ne' hz
  · rintro (rfl | rfl | rfl)
    · exact chebyshevRefinementResidual_eval_one (by omega) _
    · exact chebyshevRefinementResidual_eval_neg_one_odd (by omega) ho _
    · rw [← hcrit, chebyshevRefinementResidual_eval_critPoint (by omega), sub_self, zero_mul]

/-- Optimality of `chebyshevRefinementConst n` for `4 ≤ n`: any strictly larger parameter `a`
makes `chebyshevRefinementResidual n a x < 0` for some `x ∈ [-1, 1]`. -/
theorem chebyshevRefinementConst_optimal {n : ℕ} (hn : 4 ≤ n) {a : ℝ}
    (ha : chebyshevRefinementConst n < a) :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1, chebyshevRefinementResidual n a x < 0 := by
  have hx0 := critPoint_mem_Ioo hn
  refine ⟨critPoint n, ⟨hx0.1.le, hx0.2.le.trans zero_le_one⟩, ?_⟩
  rw [chebyshevRefinementResidual_eval_critPoint (by omega)]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr ha) (by linarith [hx0.2])

private lemma half_le_chebyshevRefinementConst {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) ≤ chebyshevRefinementConst n := by
  match n with
  | 0 => omega
  | 1 => rw [chebyshevRefinementConst_odd (by decide)]; norm_num [Real.cos_two_pi]
  | 2 => rw [chebyshevRefinementConst_two]; norm_num
  | 3 => rw [chebyshevRefinementConst_three]; norm_num
  | m + 4 => exact (half_lt_chebyshevRefinementConst (by omega)).le

/-- Robertson's Chebyshev inequality (`a = 0`) on `[-1, 1]` for all `1 ≤ n`. -/
theorem robertson_chebyshev_ineq {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ (T ℝ n).eval x + 2 - ((x + 2) / (n : ℝ) ^ 2) * (T ℝ n).derivative.eval x := by
  have h0 : 0 ≤ chebyshevRefinementConst n :=
    (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (half_le_chebyshevRefinementConst hn)
  have h := (chebyshevRefinementResidual_nonneg hn hx).trans
    (chebyshevRefinementResidual_antitone_param hn hx h0)
  simpa [chebyshevRefinementResidual_def] using h

/-- Askey--Gasper's Chebyshev inequality (`a = 1 / 2`) on `[-1, 1]` for all `1 ≤ n`. -/
theorem askey_gasper_chebyshev_ineq {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ (T ℝ n).eval x + 2 - ((x + 2) / (n : ℝ) ^ 2) * (T ℝ n).derivative.eval x -
      (1 / 2 : ℝ) * ((1 - x) / (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 - (T ℝ n).derivative.eval x) := by
  have h := (chebyshevRefinementResidual_nonneg hn hx).trans
    (chebyshevRefinementResidual_antitone_param hn hx (half_le_chebyshevRefinementConst hn))
  simpa only [chebyshevRefinementResidual_def] using h

/-! ### Section 7: Concrete Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity and sharpness witness at `n = 4`: explicit value of `chebyshevRefinementConst 4`,
equality at `-cos (π / 4)`, strict positivity at `x = -1`, and failure of `a = 1`. -/
theorem chebyshevRefinement_witness_four :
    chebyshevRefinementConst 4 = (1 + Real.sqrt 2 / 2)⁻¹ ∧
      chebyshevRefinementResidual 4 (chebyshevRefinementConst 4) (-Real.cos (Real.pi / 4)) = 0 ∧
      0 < chebyshevRefinementResidual 4 (chebyshevRefinementConst 4) (-1) ∧
      chebyshevRefinementResidual 4 1 (-Real.cos (Real.pi / 4)) < 0 := by
  have ha : chebyshevRefinementConst 4 = (1 + Real.sqrt 2 / 2)⁻¹ := by
    rw [chebyshevRefinementConst_even (by decide)]; norm_num [Real.cos_pi_div_four]
  have hcrit4 : critPoint 4 = -Real.cos (Real.pi / 4) := by
    simp [critPoint, critAngle, show Even 4 by decide]
  refine ⟨ha, ?_, ?_, ?_⟩
  · rw [← hcrit4, chebyshevRefinementResidual_eval_critPoint (by decide), sub_self, zero_mul]
  · rw [chebyshevRefinementResidual_eval_neg_one_even (by decide) (by decide)]
    linarith [chebyshevRefinementConst_lt_one (n := 4) (by decide)]
  · rw [← hcrit4, chebyshevRefinementResidual_eval_critPoint (by decide)]
    exact mul_neg_of_neg_of_pos
      (sub_neg.mpr (chebyshevRefinementConst_lt_one (n := 4) (by decide)))
      (by linarith [(critPoint_mem_Ioo (n := 4) (by decide)).2])

/-- Non-vacuity witness at `n = 5`: explicit value `chebyshevRefinementConst 5 = 3 - √5`,
equality at `-cos (2 * π / 5)` and `-1`, and strict interior positivity at `x = 0`. -/
theorem chebyshevRefinement_witness_five :
    chebyshevRefinementConst 5 = 3 - Real.sqrt 5 ∧
      chebyshevRefinementResidual 5 (chebyshevRefinementConst 5)
        (-Real.cos (2 * Real.pi / 5)) = 0 ∧
      chebyshevRefinementResidual 5 (chebyshevRefinementConst 5) (-1) = 0 ∧
      0 < chebyshevRefinementResidual 5 (chebyshevRefinementConst 5) 0 := by
  have ho5 : Odd 5 := by decide
  have hcrit5 : critPoint 5 = -Real.cos (2 * Real.pi / 5) := by
    simp [critPoint, critAngle, Nat.not_even_iff_odd.mpr ho5]
  refine ⟨chebyshevRefinementConst_five, ?_, ?_, ?_⟩
  · rw [← hcrit5, chebyshevRefinementResidual_eval_critPoint (by decide), sub_self, zero_mul]
  · exact chebyshevRefinementResidual_eval_neg_one_odd (by decide) ho5 _
  · exact chebyshevRefinementResidual_pos_on_Ico_zero_one (by decide) ⟨le_rfl, zero_lt_one⟩

/-- Sharpness witness for `4 ≤ n`: `chebyshevRefinementConst 3 = 2 > 1` and
`chebyshevRefinementResidual 1 2 0 = 0`. -/
theorem chebyshevRefinement_sharpness_witness :
    1 < chebyshevRefinementConst 3 ∧ chebyshevRefinementResidual 1 2 0 = 0 :=
  ⟨by rw [chebyshevRefinementConst_three]; norm_num, chebyshevRefinementResidual_one 2 0⟩

end Papers.arxiv_2606_25468
