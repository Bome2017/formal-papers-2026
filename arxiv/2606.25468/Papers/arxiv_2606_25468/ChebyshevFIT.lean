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

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevKinds
public import PaperLib.Analysis.OrthogonalPolynomials.Gegenbauer

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevII
import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Chebyshev Finite Increment Theorem Inequality and Jacobi Base Cases

Formalizes Section 2.1 of Geno Nikolov, *An inequality for Jacobi polynomials: a complement to
Finite Increment Theorem* (`arXiv:2606.25468`,
`Complement-to-FIT-Jacobi.tex`):

1. **Finite Increment Theorem residual for `T_n`** (`chebyshevFitResidual`, `\eqref{e2.1}`):
   definition, analytic derivative bridge (`chebyshevFitResidual_eq_deriv`), low-degree identities
   (`n ≤ 4`), exact mod-4 formula at `x = 0` (`chebyshevFitResidual_eval_zero`), and
   `hasDerivAt_chebyshevFitResidual`.
2. **Proof of Theorem B (`\eqref{e1.3}`)**:
   ultraspherical bridge for `T_n''` and `T_n'''`, Rolle interlacing locating
   `τ = gegenbauerLargestZero 2 (n - 2)` in `(cos (2π/n), cos (π/n))`, monotonicity of `T_n''` on
   `[τ, 1]`, interior bound `|U_m(x)| < m + 1` on `(-1, 1)`, negativity of `T_n''` on
   `[cos (2π/n), τ)`, Jordan's inequality `cos (2π/n) < 1 - 8/n²`, and critical-point positivity
   (`\eqref{e2.3}`–`\eqref{e2.5}`) on `(0, cos (2π/n))`; yielding `T_deriv_one_sub_deriv_ge`,
   `deriv_eval_T_one_sub_ge`, and equality iff `x = 1 ∨ (n % 4 = 2 ∧ x = 0)`.
3. **Reformulation for `U_n` (`\eqref{e1.5}`), base case for `W_n` (`\eqref{e2.9}`), and Jacobi
   `(1/2, ±1/2)` base cases**:
   `U_eval_one_sub_eval_ge`, `W_eval_one_sub_eval_ge`, `jacobiPoly_half_half_fit_ge`, and
   `jacobiPoly_half_neg_half_fit_ge` with strictness and equality characterizations.

## Main declarations

* Residual & calculus: `chebyshevFitResidual`, `chebyshevFitResidual_def`,
  `chebyshevFitResidual_eq_deriv`, `chebyshevFitResidual_eq_iteratedDeriv`,
  `chebyshevFitResidual_zero`, `chebyshevFitResidual_one`, `chebyshevFitResidual_two`,
  `chebyshevFitResidual_three`, `chebyshevFitResidual_four`, `chebyshevFitResidual_eval_zero`,
  `chebyshevFitResidual_eval_zero_nonneg`, `chebyshevFitResidual_eval_zero_eq_zero_iff`,
  `hasDerivAt_chebyshevFitResidual`.
* Section 2.1: `derivative_derivative_T_eq_C_mul_ultrasphericalPoly`,
  `cos_two_pi_div_lt_gegenbauerLargestZero_lt_cos_pi_div`,
  `strictMonoOn_derivative_derivative_T`, `chebyshevFitResidual_pos_on_Ico_tau_one`,
  `abs_U_eval_lt_of_mem_Ioo`, `derivative_T_eval_lt_eval_one`,
  `derivative_derivative_T_eval_neg_of_mem_Ico`, `chebyshevFitResidual_pos_on_Ico_cos_tau`,
  `cos_two_pi_div_lt_one_sub_eight_div_sq`, `chebyshevFitResidual_pos_on_Ioo_zero_cos`.
* Theorem B, `U_n`, `W_n`, & Jacobi base cases: `chebyshevFitResidual_pos`,
  `chebyshevFitResidual_nonneg`, `chebyshevFitResidual_eq_zero_iff`, `T_deriv_one_sub_deriv_ge`,
  `T_deriv_one_sub_deriv_eq_iff`, `deriv_eval_T_one_sub_ge`, `deriv_eval_T_one_sub_eq_iff`,
  `U_fitResidual_zero`, `U_fitResidual_one`, `U_eval_one_sub_eval_ge`, `U_eval_one_sub_eval_lt`,
  `U_eval_one_sub_eval_eq_iff`, `W_fitResidual_zero`, `W_fitResidual_one`,
  `W_eval_one_sub_eval_ge`, `W_eval_one_sub_eval_lt`, `W_eval_one_sub_eval_eq_iff`,
  `jacobiPoly_half_half_fit_ge`, `jacobiPoly_half_half_fit_lt`, `jacobiPoly_half_half_fit_eq_iff`,
  `jacobiPoly_half_neg_half_fit_ge`, `jacobiPoly_half_neg_half_fit_lt`,
  `jacobiPoly_half_neg_half_fit_eq_iff`.

## Source correspondence

* `Complement-to-FIT-Jacobi.tex`: Theorem B (`\eqref{e1.3}`),
  Section 2.1 (`\eqref{e2.1}`–`\eqref{e2.5}`), `\eqref{e1.5}`, and `(1/2, -1/2)` / `\eqref{e2.9}`.

## Formalization Notes

* Line 240 displays `\mathcal{L}'(x) = (1 - x) y'''(x)` omitting `-`; actual derivative is
  `-(1 - x) y'''(x)` (`hasDerivAt_chebyshevFitResidual`), leaving critical points unaffected.
* Line 282 drops `n^2` in the numerator of the rightmost fraction (actual numerator:
  `n^2 t (n^2 - 4 - (n^2 + 2) t)`).
* Line 312 appends `\ge 0` to `(1 - x) W_n'(x)`, which fails at `n = 3, x = 0`
  (`W_three_deriv_zero_neg`), while `\eqref{e2.9}` (`W_eval_one_sub_eval_ge`) holds for all `n`.
-/

public section

noncomputable section

open scoped Polynomial

namespace Papers.arxiv_2606_25468

open Polynomial Polynomial.Chebyshev

/-! ### Section 1: Residual Definition, Analytic Bridge, Low Degrees, and Endpoint Values -/

/-- The Finite Increment Theorem residual `T_n'(1) - T_n'(x) - (1 - x) T_n''(x)` for Chebyshev
polynomials of the first kind. -/
def chebyshevFitResidual (n : ℕ) (x : ℝ) : ℝ :=
  (T ℝ n).derivative.eval 1 - (T ℝ n).derivative.eval x -
    (1 - x) * (T ℝ n).derivative.derivative.eval x

/-- Definitional expansion of `chebyshevFitResidual`. -/
theorem chebyshevFitResidual_def (n : ℕ) (x : ℝ) :
    chebyshevFitResidual n x =
      (T ℝ n).derivative.eval 1 - (T ℝ n).derivative.eval x -
        (1 - x) * (T ℝ n).derivative.derivative.eval x := by
  rfl

/-- Analytic first- and second-derivative bridge for `chebyshevFitResidual`. -/
theorem chebyshevFitResidual_eq_deriv (n : ℕ) (x : ℝ) :
    chebyshevFitResidual n x =
      deriv (fun t : ℝ ↦ (T ℝ n).eval t) 1 - deriv (fun t : ℝ ↦ (T ℝ n).eval t) x -
        (1 - x) * deriv (deriv (fun t : ℝ ↦ (T ℝ n).eval t)) x := by
  have h1 : ∀ t : ℝ, deriv (fun s : ℝ ↦ (T ℝ n).eval s) t = (T ℝ n).derivative.eval t :=
    fun _ ↦ (T ℝ n).deriv
  rw [chebyshevFitResidual_def, h1 1, h1 x,
    congrArg (fun f ↦ deriv f x) (_root_.funext h1), (T ℝ n).derivative.deriv]

/-- Analytic `iteratedDeriv 2` bridge for `chebyshevFitResidual`. -/
theorem chebyshevFitResidual_eq_iteratedDeriv (n : ℕ) (x : ℝ) :
    chebyshevFitResidual n x =
      deriv (fun t : ℝ ↦ (T ℝ n).eval t) 1 - deriv (fun t : ℝ ↦ (T ℝ n).eval t) x -
        (1 - x) * iteratedDeriv 2 (fun t : ℝ ↦ (T ℝ n).eval t) x := by
  have h1 : ∀ t : ℝ, deriv (fun s : ℝ ↦ (T ℝ n).eval s) t = (T ℝ n).derivative.eval t :=
    fun _ ↦ (T ℝ n).deriv
  have h2 : iteratedDeriv 2 (fun t : ℝ ↦ (T ℝ n).eval t) x =
      (T ℝ n).derivative.derivative.eval x := by simp [Function.iterate_succ_apply']
  rw [chebyshevFitResidual_def, h1 1, h1 x, h2]

/-- At `n = 0`, the Finite Increment Theorem residual vanishes identically on `ℝ`. -/
theorem chebyshevFitResidual_zero (x : ℝ) : chebyshevFitResidual 0 x = 0 := by
  simp [chebyshevFitResidual_def]

/-- At `n = 1`, the Finite Increment Theorem residual vanishes identically on `ℝ`. -/
theorem chebyshevFitResidual_one (x : ℝ) : chebyshevFitResidual 1 x = 0 := by
  simp [chebyshevFitResidual_def]

private lemma T_two_eq : T ℝ 2 = Polynomial.C 2 * X ^ 2 - 1 := by
  have h := T_two ℝ; simpa [Polynomial.C_ofNat] using h

private lemma T_three_eq : T ℝ 3 = Polynomial.C 4 * X ^ 3 - Polynomial.C 3 * X := by
  have h := T_add_two ℝ 1
  rw [show (1 : ℤ) + 2 = 3 by rfl, show (1 : ℤ) + 1 = 2 by rfl, T_two_eq, T_one] at h
  simp only [map_ofNat] at h ⊢; linear_combination h

/-- At `n = 2`, the Finite Increment Theorem residual vanishes identically on `ℝ`. -/
theorem chebyshevFitResidual_two (x : ℝ) : chebyshevFitResidual 2 x = 0 := by
  rw [chebyshevFitResidual_def, show (T ℝ (2 : ℕ)) = T ℝ 2 from rfl, T_two_eq]
  simp only [derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow,
    derivative_one, sub_zero, Nat.cast_ofNat, eval_mul, eval_C, eval_X, eval_pow]; ring

/-- Exact residual at `n = 3`: `chebyshevFitResidual 3 x = 12 * (1 - x) ^ 2`. -/
theorem chebyshevFitResidual_three (x : ℝ) : chebyshevFitResidual 3 x = 12 * (1 - x) ^ 2 := by
  rw [chebyshevFitResidual_def, show (T ℝ (3 : ℕ)) = T ℝ 3 from rfl, T_three_eq]
  simp only [derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow,
    derivative_X, mul_one, Nat.cast_ofNat, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_zero]
  ring

/-- Exact residual at `n = 4`: `chebyshevFitResidual 4 x = 32 * (1 - x) ^ 2 * (1 + 2 * x)`. -/
theorem chebyshevFitResidual_four (x : ℝ) :
    chebyshevFitResidual 4 x = 32 * (1 - x) ^ 2 * (1 + 2 * x) := by
  have hT4 : T ℝ (4 : ℕ) = Polynomial.C 8 * X ^ 4 - Polynomial.C 8 * X ^ 2 + 1 := by
    have h := T_add_two ℝ 2
    rw [show (2 : ℤ) + 2 = (4 : ℕ) by rfl, show (2 : ℤ) + 1 = 3 by rfl, T_three_eq,
      T_two_eq] at h
    simp only [map_ofNat] at h ⊢; linear_combination h
  rw [chebyshevFitResidual_def, hT4]
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_X_pow, derivative_one, add_zero, Nat.cast_ofNat, eval_sub, eval_mul, eval_C,
    eval_pow, eval_X]; ring

/-- Exact mod-4 piecewise value of `chebyshevFitResidual n 0`. -/
theorem chebyshevFitResidual_eval_zero (n : ℕ) :
    chebyshevFitResidual n 0 =
      if n % 4 = 0 then 2 * (n : ℝ) ^ 2
      else if n % 4 = 1 then (n : ℝ) ^ 2 - (n : ℝ)
      else if n % 4 = 2 then 0
      else (n : ℝ) ^ 2 + (n : ℝ) := by
  have h1 : (T ℝ n).derivative.eval 1 = (n : ℝ) ^ 2 := by
    simpa using derivative_T_eval_one (R := ℝ) (n : ℤ)
  have h0d : (T ℝ n).derivative.eval 0 = (n : ℝ) * (U ℝ ((n : ℤ) - 1)).eval 0 := by
    rw [T_derivative_eq_U, eval_mul, eval_intCast, Int.cast_natCast]
  have h0dd : (T ℝ n).derivative.derivative.eval 0 = -((n : ℝ) ^ 2) * (T ℝ n).eval 0 := by
    have h := one_sub_X_sq_mul_iterate_derivative_T_eval (R := ℝ) (n : ℤ) 0 0
    simp only [zero_pow (by norm_num : 2 ≠ 0), sub_zero, one_mul, Nat.cast_zero, mul_zero,
      zero_mul, zero_sub, Function.iterate_succ_apply', Function.iterate_zero, Function.id_def]
      at h
    simp [h]
  rw [chebyshevFitResidual_def, h1, h0d, h0dd]
  have hdiv := (Nat.div_add_mod n 4).symm
  set q := n / 4
  have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  interval_cases hr : n % 4
  · simp only [sub_zero, neg_mul, mul_neg, one_mul, sub_neg_eq_add, ↓reduceIte]
    rw [T_eval_zero_of_even ℝ ⟨2 * (q : ℤ), by omega⟩, U_eval_zero_of_odd ℝ ⟨2 * (q : ℤ) - 1,
      by omega⟩, Int.negOnePow_even _ ⟨(q : ℤ), by omega⟩]; norm_num; ring
  · simp only [sub_zero, neg_mul, mul_neg, one_mul, sub_neg_eq_add, one_ne_zero, ↓reduceIte]
    rw [T_eval_zero_of_odd ℝ ⟨2 * (q : ℤ), by omega⟩, U_eval_zero_of_even ℝ ⟨2 * (q : ℤ),
      by omega⟩, Int.negOnePow_even _ ⟨(q : ℤ), by omega⟩]; norm_num
  · simp only [sub_zero, neg_mul, mul_neg, one_mul, sub_neg_eq_add, OfNat.ofNat_ne_zero,
      ↓reduceIte, OfNat.ofNat_ne_one]
    rw [T_eval_zero_of_even ℝ ⟨2 * (q : ℤ) + 1, by omega⟩, U_eval_zero_of_odd ℝ ⟨2 * (q : ℤ),
      by omega⟩, Int.negOnePow_odd _ ⟨(q : ℤ), by omega⟩]; norm_num
  · simp only [sub_zero, neg_mul, mul_neg, one_mul, sub_neg_eq_add, OfNat.ofNat_ne_zero,
      ↓reduceIte, OfNat.ofNat_ne_one, Nat.succ_ne_self]
    rw [T_eval_zero_of_odd ℝ ⟨2 * (q : ℤ) + 1, by omega⟩,
      U_eval_zero_of_even ℝ ⟨2 * (q : ℤ) + 1, by omega⟩,
      Int.negOnePow_odd _ ⟨(q : ℤ), by omega⟩]; norm_num

/-- Nonnegativity of `chebyshevFitResidual n 0` for every `n : ℕ`. -/
theorem chebyshevFitResidual_eval_zero_nonneg (n : ℕ) : 0 ≤ chebyshevFitResidual n 0 := by
  rw [chebyshevFitResidual_eval_zero]
  split_ifs with h0 h1 h2
  · positivity
  · have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  · exact le_rfl
  · positivity

/-- Characterization of equality at `x = 0` for `3 ≤ n`:
`chebyshevFitResidual n 0 = 0 ↔ n % 4 = 2`. -/
theorem chebyshevFitResidual_eval_zero_eq_zero_iff {n : ℕ} (hn : 3 ≤ n) :
    chebyshevFitResidual n 0 = 0 ↔ n % 4 = 2 := by
  rw [chebyshevFitResidual_eval_zero]
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  split_ifs with h0 h1 h2 <;> try exact ⟨fun h ↦ by nlinarith, fun h ↦ by omega⟩
  simp [h2]

/-- Derivative of `chebyshevFitResidual n`:
`-(1 - x) * (T ℝ n).derivative.derivative.derivative.eval x` at `x`. -/
theorem hasDerivAt_chebyshevFitResidual (n : ℕ) (x : ℝ) :
    HasDerivAt (chebyshevFitResidual n)
      (-(1 - x) * (T ℝ n).derivative.derivative.derivative.eval x) x := by
  rw [show chebyshevFitResidual n = fun t : ℝ ↦ (T ℝ n).derivative.eval 1 -
    (T ℝ n).derivative.eval t - (1 - t) * (T ℝ n).derivative.derivative.eval t from
    _root_.funext (chebyshevFitResidual_def n)]
  have hd1x : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  convert ((hasDerivAt_const x ((T ℝ n).derivative.eval 1)).sub
    ((T ℝ n).derivative.hasDerivAt x)).sub
    (hd1x.mul ((T ℝ n).derivative.derivative.hasDerivAt x)) using 1
  ring

/-! ### Section 2: Ultraspherical Bridges, Rolle Interlacing, and Case Analysis for `5 ≤ n` -/

private lemma ring_choose_add_pos {a : ℝ} (ha : -1 < a) (m : ℕ) :
    0 < Ring.choose (a + m) m := by
  rw [← eval_one_jacobiPoly ℝ a 0 m]; exact eval_one_jacobiPoly_pos ha 0 m

/-- Bridge expressing `(T ℝ n).derivative.derivative` as a positive constant multiple of
`ultrasphericalPoly ℝ 2 (n - 2) = P_{n - 2}^{(3/2, 3/2)}` for `2 ≤ n`. -/
theorem derivative_derivative_T_eq_C_mul_ultrasphericalPoly {n : ℕ} (hn : 2 ≤ n) :
    (T ℝ n).derivative.derivative = Polynomial.C (2 * (n : ℝ) * (Ring.choose (((n - 2 : ℕ) : ℝ) +
      3) (n - 2) / Ring.choose (((n - 2 : ℕ) : ℝ) + 3 / 2) (n - 2))) *
      ultrasphericalPoly ℝ 2 (n - 2) := by
  have h1 := iterate_derivative_T_eq_gegenbauerPoly ℝ (i := 2) (j := n) (by norm_num) hn
  rw [Function.iterate_succ_apply', Function.iterate_one] at h1; push_cast at h1
  have h2 := gegenbauerPoly_eq_C_mul_jacobiPoly (lam := 2) (by norm_num) (n - 2)
  rw [show ((n - 2 : ℕ) : ℝ) + 2 * 2 - 1 = ((n - 2 : ℕ) : ℝ) + 3 by ring,
    show ((n - 2 : ℕ) : ℝ) + 2 - 1 / 2 = ((n - 2 : ℕ) : ℝ) + 3 / 2 by ring] at h2
  have hu : ultrasphericalPoly ℝ 2 (n - 2) = jacobiPoly ℝ (2 - 1 / 2) (2 - 1 / 2) (n - 2) := by
    rw [ultrasphericalPoly_def, one_div]
  rw [h1, h2, ← hu, ← mul_assoc, ← Polynomial.C_mul]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one]

private lemma derivative_derivative_T_coeff_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < 2 * (n : ℝ) * (Ring.choose (((n - 2 : ℕ) : ℝ) + 3) (n - 2) /
      Ring.choose (((n - 2 : ℕ) : ℝ) + 3 / 2) (n - 2)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hc1 := ring_choose_add_pos (a := (3 : ℝ)) (by norm_num) (n - 2)
  have hc2 := ring_choose_add_pos (a := (3 / 2 : ℝ)) (by norm_num) (n - 2)
  rw [add_comm ((n - 2 : ℕ) : ℝ) 3, add_comm ((n - 2 : ℕ) : ℝ) (3 / 2)]; positivity

private lemma leadingCoeff_ultrasphericalPoly_pos {lam : ℝ} (hlam : -1 / 2 < lam) (m : ℕ) :
    0 < (ultrasphericalPoly ℝ lam m).leadingCoeff := by
  have hev1 : 0 < (ultrasphericalPoly ℝ lam m).eval 1 := eval_one_ultrasphericalPoly_pos hlam m
  rw [(splits_ultrasphericalPoly hlam m).eval_eq_prod_roots 1] at hev1
  refine pos_of_mul_pos_left hev1 (Multiset.prod_pos fun y hy ↦ ?_).le
  rcases Multiset.mem_map.mp hy with ⟨r, hr, rfl⟩
  exact sub_pos.mpr (mem_Ioo_of_mem_roots_ultrasphericalPoly hlam hr).2

private lemma image_eq_roots_toFinset_ultrasphericalPoly {lam : ℝ} (hlam : -1 / 2 < lam) {m : ℕ}
    {f : Fin m → ℝ} (hfmono : StrictMono f)
    (hfroot : ∀ k, (ultrasphericalPoly ℝ lam m).eval (f k) = 0) :
    Finset.univ.image f = (ultrasphericalPoly ℝ lam m).roots.toFinset := by
  classical
  refine Finset.eq_of_subset_of_card_le (fun r hr ↦ ?_) ?_
  · rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots (ultrasphericalPoly_ne_zero hlam m), IsRoot.def]
    exact hfroot k
  · rw [Finset.card_image_of_injective _ hfmono.injective, Finset.card_univ, Fintype.card_fin,
      card_roots_toFinset_ultrasphericalPoly hlam m]

private lemma derivative_T_eval_cos_pi_div {n k : ℕ} (hk0 : 1 ≤ k) (hkn : k < n) :
    (T ℝ n).derivative.eval (Real.cos ((k : ℝ) * Real.pi / n)) = 0 := by
  set θ : ℝ := (k : ℝ) * Real.pi / n
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hθ_lt : θ < Real.pi := by
    rw [div_lt_iff₀ hn_pos]; have : (k : ℝ) < n := by exact_mod_cast hkn
    nlinarith [Real.pi_pos]
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi
    (div_pos (mul_pos (by exact_mod_cast (by omega : 0 < k)) Real.pi_pos) hn_pos) hθ_lt
  have hU := U_real_cos θ ((n : ℤ) - 1)
  have harg : ((((n : ℤ) - 1 : ℤ) : ℝ) + 1) * θ = (k : ℝ) * Real.pi := by
    dsimp only [θ]; rw [Int.cast_sub, Int.cast_natCast, Int.cast_one, sub_add_cancel]
    field_simp [hn_pos.ne']
  rw [harg, Real.sin_nat_mul_pi] at hU
  rw [T_derivative_eq_U, eval_mul, (mul_eq_zero.mp hU).resolve_right hsin_pos.ne', mul_zero]

private lemma exists_rolle_roots (p : ℝ[X]) {m : ℕ} (z : Fin (m + 1) → ℝ)
    (hzmono : StrictMono z) (hzroot : ∀ j, p.eval (z j) = 0) :
    ∃ w : Fin m → ℝ, StrictMono w ∧ (∀ k, p.derivative.eval (w k) = 0) ∧
      ∀ k : Fin m, z k.castSucc < w k ∧ w k < z k.succ := by
  classical
  have hex : ∀ k : Fin m, ∃ c ∈ Set.Ioo (z k.castSucc) (z k.succ), p.derivative.eval c = 0 :=
    fun k ↦ exists_hasDerivAt_eq_zero (hzmono Fin.castSucc_lt_succ) p.continuous.continuousOn
      ((hzroot k.castSucc).trans (hzroot k.succ).symm) fun x _ ↦ p.hasDerivAt x
  let w : Fin m → ℝ := fun k ↦ Classical.choose (hex k)
  have hwspec : ∀ k : Fin m, w k ∈ Set.Ioo (z k.castSucc) (z k.succ) ∧
      p.derivative.eval (w k) = 0 := fun k ↦ Classical.choose_spec (hex k)
  refine ⟨w, fun i j hij ↦ ?_, fun k ↦ (hwspec k).2, fun k ↦ (hwspec k).1⟩
  have hle : i.succ ≤ j.castSucc := by change (i : ℕ) + 1 ≤ (j : ℕ); exact hij
  exact (hwspec i).1.2.trans ((hzmono.monotone hle).trans_lt (hwspec j).1.1)

private noncomputable def chebDerivRoot (n : ℕ) (j : Fin (n - 1)) : ℝ :=
  Real.cos (((n - 1 - (j : ℕ) : ℕ) : ℝ) * Real.pi / n)

private lemma chebDerivRoot_strictMono {n : ℕ} (hn : 3 ≤ n) : StrictMono (chebDerivRoot n) := by
  intro i j hij
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmem : ∀ a : Fin (n - 1),
      ((n - 1 - (a : ℕ) : ℕ) : ℝ) * Real.pi / n ∈ Set.Icc (0 : ℝ) Real.pi := fun a ↦ by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hn_pos]; have : ((n - 1 - (a : ℕ) : ℕ) : ℝ) ≤ n := by
      exact_mod_cast (by omega : n - 1 - a ≤ n)
    nlinarith [Real.pi_pos]
  exact Real.strictAntiOn_cos (hmem j) (hmem i) (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
    (by exact_mod_cast (by omega : n - 1 - (j : ℕ) < n - 1 - (i : ℕ))) Real.pi_pos) hn_pos)

private lemma exists_chebSecondDeriv_interlacing {n : ℕ} (hn : 3 ≤ n) :
    ∃ w : Fin (n - 2) → ℝ, StrictMono w ∧
      (∀ k, (T ℝ n).derivative.derivative.eval (w k) = 0) ∧
      (∀ k : Fin (n - 2), chebDerivRoot n ⟨k.1, by omega⟩ < w k ∧
        w k < chebDerivRoot n ⟨k.1 + 1, by omega⟩) ∧
      w ⟨n - 3, by omega⟩ = gegenbauerLargestZero 2 (n - 2) ∧
      ∀ r ∈ (ultrasphericalPoly ℝ 2 (n - 2)).roots,
        r = gegenbauerLargestZero 2 (n - 2) ∨ r < Real.cos (2 * Real.pi / n) := by
  classical
  obtain ⟨w, hwmono, hwroot, hwbnd⟩ := exists_rolle_roots (T ℝ n).derivative
    (fun j : Fin ((n - 2) + 1) ↦ chebDerivRoot n ⟨j.1, by omega⟩)
    (fun _ _ hij ↦ chebDerivRoot_strictMono hn hij)
    (fun j ↦ derivative_T_eval_cos_pi_div (by omega) (by omega))
  have hP := derivative_derivative_T_eq_C_mul_ultrasphericalPoly (by omega : 2 ≤ n)
  have hcpos := derivative_derivative_T_coeff_pos (by omega : 2 ≤ n)
  have hwP : ∀ k, (ultrasphericalPoly ℝ 2 (n - 2)).eval (w k) = 0 := fun k ↦ by
    have hk := hwroot k; rw [hP, eval_mul, eval_C] at hk
    exact (mul_eq_zero.mp hk).resolve_left hcpos.ne'
  have himg := image_eq_roots_toFinset_ultrasphericalPoly (lam := 2) (by norm_num) hwmono hwP
  let last : Fin (n - 2) := ⟨n - 3, by omega⟩
  have htau_mem : gegenbauerLargestZero 2 (n - 2) ∈
      (ultrasphericalPoly ℝ 2 (n - 2)).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots (ultrasphericalPoly_ne_zero (by norm_num) (n - 2)),
      IsRoot.def]
    exact eval_gegenbauerLargestZero (by norm_num) (by omega : 0 < n - 2)
  have htau_le : w last ≤ gegenbauerLargestZero 2 (n - 2) := by
    have hmem := (mem_roots (ultrasphericalPoly_ne_zero (by norm_num) (n - 2))).mpr (hwP last)
    rcases (mem_roots_ultrasphericalPoly_iff_exists_gegenbauerZero (by norm_num)).mp hmem
      with ⟨k, hk⟩
    rw [← hk]; exact gegenbauerZero_le_gegenbauerLargestZero (by norm_num) k
  have htau_ge : gegenbauerLargestZero 2 (n - 2) ≤ w last := by
    rcases Finset.mem_image.mp (himg ▸ htau_mem) with ⟨j, _, hj⟩
    rw [← hj]; exact hwmono.monotone (by change j.1 ≤ n - 3; omega)
  have htau_eq : w last = gegenbauerLargestZero 2 (n - 2) := le_antisymm htau_le htau_ge
  refine ⟨w, hwmono, hwroot, hwbnd, htau_eq, fun r hr ↦ ?_⟩
  rcases Finset.mem_image.mp (himg ▸ Multiset.mem_toFinset.mpr hr) with ⟨k, _, rfl⟩
  by_cases hk : k = last
  · left; rw [hk, htau_eq]
  · right
    have hklt : k.1 < n - 3 := by have : k.1 ≠ n - 3 := fun h ↦ hk (Fin.ext h); omega
    have h2 := (chebDerivRoot_strictMono hn).monotone
      (show (⟨k.1 + 1, by omega⟩ : Fin (n - 1)) ≤ ⟨n - 3, by omega⟩ from by
        change k.1 + 1 ≤ n - 3; omega)
    rw [show chebDerivRoot n ⟨n - 3, by omega⟩ = Real.cos (2 * Real.pi / n) by
      simp [chebDerivRoot, show n - 1 - (n - 3) = 2 by omega]] at h2
    exact (hwbnd k).2.trans_le h2

/-- Localization of the largest zero `τ := gegenbauerLargestZero 2 (n - 2)` of `T_n''`:
`cos (2π / n) < τ < cos (π / n)` for `3 ≤ n`. -/
theorem cos_two_pi_div_lt_gegenbauerLargestZero_lt_cos_pi_div {n : ℕ} (hn : 3 ≤ n) :
    Real.cos (2 * Real.pi / (n : ℝ)) < gegenbauerLargestZero 2 (n - 2) ∧
      gegenbauerLargestZero 2 (n - 2) < Real.cos (Real.pi / (n : ℝ)) := by
  obtain ⟨w, _, _, hwbnd, htau_eq, _⟩ := exists_chebSecondDeriv_interlacing hn
  have hlast := hwbnd ⟨n - 3, by omega⟩; rw [htau_eq] at hlast
  refine ⟨by simpa [chebDerivRoot, show n - 1 - (n - 3) = 2 by omega] using hlast.1, ?_⟩
  convert hlast.2 using 2; simp [chebDerivRoot, show n - 1 - ((n - 3) + 1) = 1 by omega]

/-- Monotonicity of `T_n''` on `[τ, 1]` for `3 ≤ n`. -/
theorem strictMonoOn_derivative_derivative_T {n : ℕ} (hn : 3 ≤ n) :
    StrictMonoOn (fun x : ℝ ↦ (T ℝ n).derivative.derivative.eval x)
      (Set.Icc (gegenbauerLargestZero 2 (n - 2)) 1) := by
  set τ : ℝ := gegenbauerLargestZero 2 (n - 2)
  have h1 := iterate_derivative_T_eq_gegenbauerPoly ℝ (i := 3) (j := n) (by norm_num) hn
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one] at h1
  push_cast at h1
  have h2 := gegenbauerPoly_eq_C_mul_jacobiPoly (lam := 3) (by norm_num) (n - 3)
  have hu : ultrasphericalPoly ℝ 3 (n - 3) = jacobiPoly ℝ (3 - 1 / 2) (3 - 1 / 2) (n - 3) := by
    rw [ultrasphericalPoly_def, one_div]
  have hQ : (T ℝ n).derivative.derivative.derivative = Polynomial.C (2 ^ (3 - 1) * (n : ℝ) *
      ((3 - 1).factorial : ℝ) * (Ring.choose (((n - 3 : ℕ) : ℝ) + 2 * 3 - 1) (n - 3) /
        Ring.choose (((n - 3 : ℕ) : ℝ) + 3 - 1 / 2) (n - 3))) *
      ultrasphericalPoly ℝ 3 (n - 3) := by rw [h1, h2, ← hu, ← mul_assoc, ← Polynomial.C_mul]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hc1 := ring_choose_add_pos (a := (5 : ℝ)) (by norm_num) (n - 3)
  have hc2 := ring_choose_add_pos (a := (5 / 2 : ℝ)) (by norm_num) (n - 3)
  rw [show (5 : ℝ) + ((n - 3 : ℕ) : ℝ) = ((n - 3 : ℕ) : ℝ) + 2 * 3 - 1 by ring] at hc1
  rw [show (5 / 2 : ℝ) + ((n - 3 : ℕ) : ℝ) = ((n - 3 : ℕ) : ℝ) + 3 - 1 / 2 by ring] at hc2
  have hcpos : 0 < 2 ^ (3 - 1) * (n : ℝ) * ((3 - 1).factorial : ℝ) *
      (Ring.choose (((n - 3 : ℕ) : ℝ) + 2 * 3 - 1) (n - 3) /
        Ring.choose (((n - 3 : ℕ) : ℝ) + 3 - 1 / 2) (n - 3)) := by positivity
  have hlead := leadingCoeff_ultrasphericalPoly_pos (lam := 3) (by norm_num) (n - 3)
  have hsp : (ultrasphericalPoly ℝ 3 (n - 3)).Splits :=
    splits_ultrasphericalPoly (by norm_num) (n - 3)
  have hroots_lt : ∀ r ∈ (ultrasphericalPoly ℝ 3 (n - 3)).roots, r < τ := by
    by_cases hn3 : n = 3
    · subst hn3; intro r hr; simp at hr
    · obtain ⟨w, hwmono, hwroot, _, htau_eq, _⟩ := exists_chebSecondDeriv_interlacing hn
      obtain ⟨u, humono, huroot, hubnd⟩ := exists_rolle_roots (T ℝ n).derivative.derivative
        (fun k : Fin ((n - 3) + 1) ↦ w ⟨k.1, by omega⟩) (fun _ _ hij ↦ hwmono hij)
        (fun k ↦ hwroot ⟨k.1, by omega⟩)
      have himg := image_eq_roots_toFinset_ultrasphericalPoly (lam := 3) (by norm_num) humono
        fun k ↦ by
          have hk := huroot k; rw [hQ, eval_mul, eval_C] at hk
          exact (mul_eq_zero.mp hk).resolve_left hcpos.ne'
      intro r hr
      rcases Finset.mem_image.mp (himg ▸ Multiset.mem_toFinset.mpr hr) with ⟨k, _, rfl⟩
      have h2 := hwmono.monotone (show (⟨k.1 + 1, by omega⟩ : Fin (n - 2)) ≤ ⟨n - 3, by omega⟩
        from by change k.1 + 1 ≤ n - 3; omega)
      rw [htau_eq] at h2; exact (hubnd k).2.trans_le h2
  refine strictMonoOn_of_deriv_pos (convex_Icc τ 1)
    (T ℝ n).derivative.derivative.continuous.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(T ℝ n).derivative.derivative.deriv, hQ, eval_mul, eval_C, hsp.eval_eq_prod_roots x]
  refine mul_pos hcpos (mul_pos hlead (Multiset.prod_pos fun y hy ↦ ?_))
  rcases Multiset.mem_map.mp hy with ⟨r, hr, rfl⟩
  exact sub_pos.mpr ((hroots_lt r hr).trans hx.1)

/-- Positivity of `chebyshevFitResidual n x` on `[τ, 1)` for `3 ≤ n`. -/
theorem chebyshevFitResidual_pos_on_Ico_tau_one {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ico (gegenbauerLargestZero 2 (n - 2)) 1) : 0 < chebyshevFitResidual n x := by
  rcases exists_hasDerivAt_eq_slope (fun t : ℝ ↦ (T ℝ n).derivative.eval t)
    (fun t : ℝ ↦ (T ℝ n).derivative.derivative.eval t) hx.2
    (T ℝ n).derivative.continuous.continuousOn (fun t _ ↦ (T ℝ n).derivative.hasDerivAt t) with
    ⟨c, hc, hslope⟩
  have hmono := strictMonoOn_derivative_derivative_T hn ⟨hx.1, hx.2.le⟩
    ⟨hx.1.trans hc.1.le, hc.2.le⟩ hc.1
  dsimp only at hmono; rw [hslope, lt_div_iff₀ (sub_pos.mpr hx.2), mul_comm] at hmono
  rw [chebyshevFitResidual_def]; linarith

private lemma abs_sin_nat_mul_lt_of_mem_Ioo {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    ∀ {k : ℕ}, 2 ≤ k → |Real.sin ((k : ℝ) * θ)| < (k : ℝ) * Real.sin θ
  | 0, hk | 1, hk => by omega
  | 2, _ => by
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
    have hcos : |Real.cos θ| < 1 := by
      rw [abs_lt]
      exact ⟨by linarith [Real.cos_lt_cos_of_nonneg_of_le_pi hθ0.le le_rfl hθπ, Real.cos_pi],
        by linarith [Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθπ.le hθ0, Real.cos_zero]⟩
    rw [Nat.cast_ofNat, Real.sin_two_mul θ, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hsin]
    nlinarith
  | k + 3, _ => by
    have ih := abs_sin_nat_mul_lt_of_mem_Ioo hθ0 hθπ (by omega : 2 ≤ k + 2)
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
    have hadd : Real.sin (((k + 3 : ℕ) : ℝ) * θ) =
        Real.sin (((k + 2 : ℕ) : ℝ) * θ) * Real.cos θ +
          Real.cos (((k + 2 : ℕ) : ℝ) * θ) * Real.sin θ := by
      rw [show ((k + 3 : ℕ) : ℝ) * θ = ((k + 2 : ℕ) : ℝ) * θ + θ by push_cast; ring,
        Real.sin_add]
    have htri : |Real.sin (((k + 3 : ℕ) : ℝ) * θ)| ≤ |Real.sin (((k + 2 : ℕ) : ℝ) * θ)| *
        |Real.cos θ| + |Real.cos (((k + 2 : ℕ) : ℝ) * θ)| * |Real.sin θ| := by
      rw [hadd]; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    have h1 := mul_le_of_le_one_right (abs_nonneg (Real.sin (((k + 2 : ℕ) : ℝ) * θ)))
      (Real.abs_cos_le_one θ)
    have h2 : |Real.cos (((k + 2 : ℕ) : ℝ) * θ)| * |Real.sin θ| ≤ Real.sin θ := by
      rw [abs_of_pos hsin]; exact mul_le_of_le_one_left hsin.le (Real.abs_cos_le_one _)
    push_cast at ih htri h1 h2 ⊢; linarith

/-- Strict interior bound for Chebyshev polynomials of the second kind:
`|(U ℝ (m : ℤ)).eval x| < m + 1` for `1 ≤ m` and `x ∈ (-1, 1)`. -/
theorem abs_U_eval_lt_of_mem_Ioo {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    |(U ℝ (m : ℤ)).eval x| < (m : ℝ) + 1 := by
  set θ : ℝ := Real.arccos x
  have hθ0 := Real.arccos_pos.mpr hx.2; have hθπ := Real.arccos_lt_pi.mpr hx.1
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hU := U_real_cos θ (m : ℤ); rw [Real.cos_arccos hx.1.le hx.2.le] at hU
  have hprod : |(U ℝ (m : ℤ)).eval x| * Real.sin θ < ((m : ℝ) + 1) * Real.sin θ := by
    rw [← abs_of_pos hsin, ← abs_mul, hU]
    simpa [Nat.cast_add, Nat.cast_one, abs_of_pos hsin] using
      abs_sin_nat_mul_lt_of_mem_Ioo hθ0 hθπ (by omega : 2 ≤ m + 1)
  exact lt_of_mul_lt_mul_right hprod hsin.le

/-- Strict interior derivative bound for `T_n`:
`(T ℝ n).derivative.eval x < (T ℝ n).derivative.eval 1` for `2 ≤ n` and `x ∈ (-1, 1)`. -/
theorem derivative_T_eval_lt_eval_one {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : (T ℝ n).derivative.eval x < (T ℝ n).derivative.eval 1 := by
  have h1 : (T ℝ n).derivative.eval 1 = (n : ℝ) ^ 2 := by
    simpa using derivative_T_eval_one (R := ℝ) (n : ℤ)
  have hx_eq : (T ℝ n).derivative.eval x = (n : ℝ) * (U ℝ ((n - 1 : ℕ) : ℤ)).eval x := by
    rw [T_derivative_eq_U, eval_mul, eval_intCast, Int.cast_natCast,
      show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega]
  have hU' := (le_abs_self _).trans_lt (abs_U_eval_lt_of_mem_Ioo (by omega : 1 ≤ n - 1) hx)
  have hnR : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [h1, hx_eq]; nlinarith

/-- Negativity of `T_n''` on `[cos (2π / n), τ)` for `3 ≤ n`. -/
theorem derivative_derivative_T_eval_neg_of_mem_Ico {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ico (Real.cos (2 * Real.pi / (n : ℝ))) (gegenbauerLargestZero 2 (n - 2))) :
    (T ℝ n).derivative.derivative.eval x < 0 := by
  set τ : ℝ := gegenbauerLargestZero 2 (n - 2); set P := ultrasphericalPoly ℝ 2 (n - 2)
  have hP := derivative_derivative_T_eq_C_mul_ultrasphericalPoly (by omega : 2 ≤ n)
  have hcpos := derivative_derivative_T_coeff_pos (by omega : 2 ≤ n)
  have hlead := leadingCoeff_ultrasphericalPoly_pos (lam := 2) (by norm_num) (n - 2)
  have hnodup := nodup_roots_ultrasphericalPoly (lam := 2) (by norm_num) (n - 2)
  have htau_mem : τ ∈ P.roots := (mem_roots (ultrasphericalPoly_ne_zero (by norm_num) (n - 2))).mpr
    (eval_gegenbauerLargestZero (by norm_num) (by omega : 0 < n - 2))
  obtain ⟨_, _, _, _, _, hroots_bnd⟩ := exists_chebSecondDeriv_interlacing hn
  have hcons := Multiset.cons_erase htau_mem
  have htau_not : τ ∉ P.roots.erase τ := by
    rw [← hcons, Multiset.nodup_cons] at hnodup; exact hnodup.1
  have hprod : (P.roots.map (x - ·)).prod = (x - τ) * ((P.roots.erase τ).map (x - ·)).prod := by
    conv_lhs => rw [← hcons, Multiset.map_cons, Multiset.prod_cons]
  have herase_pos : 0 < ((P.roots.erase τ).map (x - ·)).prod := by
    refine Multiset.prod_pos fun y hy ↦ ?_
    rcases Multiset.mem_map.mp hy with ⟨r, hr, rfl⟩
    rcases hroots_bnd r (Multiset.mem_of_mem_erase hr) with rfl | hrlt
    · exact absurd hr htau_not
    · exact sub_pos.mpr (hrlt.trans_le hx.1)
  have hPneg : P.eval x < 0 := by
    rw [(splits_ultrasphericalPoly (by norm_num) (n - 2)).eval_eq_prod_roots x, hprod]
    exact mul_neg_of_pos_of_neg hlead (mul_neg_of_neg_of_pos (sub_neg.mpr hx.2) herase_pos)
  rw [hP, eval_mul, eval_C]; exact mul_neg_of_pos_of_neg hcpos hPneg

/-- Positivity of `chebyshevFitResidual n x` on `[cos (2π / n), τ)` for `3 ≤ n`. -/
theorem chebyshevFitResidual_pos_on_Ico_cos_tau {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ico (Real.cos (2 * Real.pi / (n : ℝ))) (gegenbauerLargestZero 2 (n - 2))) :
    0 < chebyshevFitResidual n x := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2pi_lt : 2 * Real.pi / (n : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hn_pos]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have hcos_gt : -1 < Real.cos (2 * Real.pi / (n : ℝ)) := by
    rw [← Real.cos_pi]; exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) le_rfl h2pi_lt
  have htau_lt := (gegenbauerLargestZero_mem_Ioo (lam := 2) (by norm_num) (by omega : 0 < n - 2)).2
  have hxIoo : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hcos_gt.trans_le hx.1, hx.2.trans htau_lt⟩
  have hderiv := derivative_T_eval_lt_eval_one (by omega : 2 ≤ n) hxIoo
  have hdd := derivative_derivative_T_eval_neg_of_mem_Ico hn hx
  have h1x : 0 < 1 - x := sub_pos.mpr hxIoo.2
  rw [chebyshevFitResidual_def]; nlinarith

/-- Jordan's inequality bound: `cos (2π / n) < 1 - 8 / n ^ 2` for `3 ≤ n`. -/
theorem cos_two_pi_div_lt_one_sub_eight_div_sq {n : ℕ} (hn : 3 ≤ n) :
    Real.cos (2 * Real.pi / (n : ℝ)) < 1 - 8 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hjordan := Real.mul_lt_sin (div_pos Real.pi_pos hn_pos)
    (div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by exact_mod_cast (by omega : 2 < n)))
  rw [show 2 / Real.pi * (Real.pi / (n : ℝ)) = 2 / (n : ℝ) by
    field_simp [Real.pi_pos.ne', hn_pos.ne']] at hjordan
  have hsq := pow_lt_pow_left₀ hjordan (by positivity : 0 ≤ 2 / (n : ℝ)) (by norm_num : 2 ≠ 0)
  have hcos : Real.cos (2 * Real.pi / (n : ℝ)) = 1 - 2 * Real.sin (Real.pi / (n : ℝ)) ^ 2 := by
    rw [show 2 * Real.pi / (n : ℝ) = 2 * (Real.pi / (n : ℝ)) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (Real.pi / (n : ℝ))]
  rw [hcos]; have h8 : 8 / (n : ℝ) ^ 2 = 2 * (2 / (n : ℝ)) ^ 2 := by ring
  linarith

private lemma mem_Ioo_cos_bounds {n : ℕ} (hn : 5 ≤ n) {t c : ℝ}
    (ht : t ∈ Set.Ioo 0 (Real.cos (2 * Real.pi / (n : ℝ)))) (hc : c ≤ 6) :
    t < 1 ∧ t < ((n : ℝ) ^ 2 - c) / ((n : ℝ) ^ 2 + 2) := by
  have ht_lt := ht.2.trans (cos_two_pi_div_lt_one_sub_eight_div_sq (by omega))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h8 : 0 < 8 / (n : ℝ) ^ 2 := by positivity
  refine ⟨by linarith, ht_lt.trans ?_⟩
  rw [lt_div_iff₀ (by positivity)]
  have hdiv : (8 / (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 + 2) = 8 + 16 / (n : ℝ) ^ 2 := by
    field_simp [hn_pos.ne']; ring
  nlinarith [show (0 : ℝ) < 16 / (n : ℝ) ^ 2 by positivity]

/-- Positivity of the critical-point denominator `n^2 - 1 - (n^2 + 2) t^2` on
`(0, cos (2π / n))` for `5 ≤ n`. -/
theorem chebyshevFitResidual_crit_denom_pos {n : ℕ} (hn : 5 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 (Real.cos (2 * Real.pi / (n : ℝ)))) :
    0 < (n : ℝ) ^ 2 - 1 - ((n : ℝ) ^ 2 + 2) * t ^ 2 := by
  obtain ⟨ht1, hb⟩ := mem_Ioo_cos_bounds hn ht (by norm_num : (1 : ℝ) ≤ 6)
  have ht2 := (by nlinarith [ht.1, ht1] : t ^ 2 < t).trans hb
  rw [lt_div_iff₀ (by positivity)] at ht2; linarith

private lemma derivative_T_and_second_at_crit {n : ℕ} {t : ℝ}
    (ht : t ∈ Set.Ioo 0 (Real.cos (2 * Real.pi / (n : ℝ))))
    (h3 : (T ℝ n).derivative.derivative.derivative.eval t = 0) :
    ((n : ℝ) ^ 2 - 1 - ((n : ℝ) ^ 2 + 2) * t ^ 2) * (T ℝ n).derivative.eval t =
        -(3 * (n : ℝ) ^ 2 * t) * (T ℝ n).eval t ∧
      ((n : ℝ) ^ 2 - 1 - ((n : ℝ) ^ 2 + 2) * t ^ 2) * (T ℝ n).derivative.derivative.eval t =
        -((n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1)) * (T ℝ n).eval t := by
  have hode2 := one_sub_X_sq_mul_iterate_derivative_T_eval (R := ℝ) (n : ℤ) 0 t
  simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, sq, Function.iterate_succ_apply',
    Function.iterate_zero, Function.id_def] at hode2
  have hode3 := one_sub_X_sq_mul_iterate_derivative_T_eval (R := ℝ) (n : ℤ) 1 t
  simp only [Nat.cast_one, one_pow, Function.iterate_succ_apply', Function.iterate_zero,
    Function.id_def] at hode3
  rw [h3, mul_zero] at hode3
  have hrel : 3 * t * (T ℝ n).derivative.derivative.eval t =
      ((n : ℝ) ^ 2 - 1) * (T ℝ n).derivative.eval t := by push_cast at hode3; linarith
  have hode2' : (1 - t ^ 2) * (T ℝ n).derivative.derivative.eval t -
      t * (T ℝ n).derivative.eval t + (n : ℝ) ^ 2 * (T ℝ n).eval t = 0 := by
    push_cast at hode2; linear_combination hode2
  have h1 : ((n : ℝ) ^ 2 - 1 - ((n : ℝ) ^ 2 + 2) * t ^ 2) * (T ℝ n).derivative.eval t =
      -(3 * (n : ℝ) ^ 2 * t) * (T ℝ n).eval t := by
    linear_combination 3 * t * hode2' - (1 - t ^ 2) * hrel
  refine ⟨h1, mul_left_cancel₀ (by linarith [ht.1] : 3 * t ≠ 0) ?_⟩
  linear_combination ((n : ℝ) ^ 2 - 1 - ((n : ℝ) ^ 2 + 2) * t ^ 2) * hrel + ((n : ℝ) ^ 2 - 1) * h1

/-- Critical-point first-derivative identity for `T_n` when `t ∈ (0, cos (2π / n))` and
`T_n'''(t) = 0`. -/
theorem derivative_T_eval_eq_of_derivative_three_eq_zero {n : ℕ} (hn : 5 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 (Real.cos (2 * Real.pi / (n : ℝ))))
    (h3 : (T ℝ n).derivative.derivative.derivative.eval t = 0) :
    (T ℝ n).derivative.eval t = -(3 * (n : ℝ) ^ 2 * t /
      ((n : ℝ) ^ 2 - 1 - ((n : ℝ) ^ 2 + 2) * t ^ 2)) * (T ℝ n).eval t := by
  have hD := chebyshevFitResidual_crit_denom_pos hn ht
  rw [eq_div_of_mul_eq hD.ne' ((mul_comm _ _).trans (derivative_T_and_second_at_crit ht h3).1)]
  ring

/-- Critical-point second-derivative identity for `T_n` when `t ∈ (0, cos (2π / n))` and
`T_n'''(t) = 0`. -/
theorem derivative_derivative_T_eval_eq_of_derivative_three_eq_zero {n : ℕ} (hn : 5 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 (Real.cos (2 * Real.pi / (n : ℝ))))
    (h3 : (T ℝ n).derivative.derivative.derivative.eval t = 0) :
    (T ℝ n).derivative.derivative.eval t = -((n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) /
      ((n : ℝ) ^ 2 - 1 - ((n : ℝ) ^ 2 + 2) * t ^ 2)) * (T ℝ n).eval t := by
  have hD := chebyshevFitResidual_crit_denom_pos hn ht
  rw [eq_div_of_mul_eq hD.ne' ((mul_comm _ _).trans (derivative_T_and_second_at_crit ht h3).2)]
  ring

/-- Critical-point formula for `chebyshevFitResidual n t` when `t ∈ (0, cos (2π / n))` and
`T_n'''(t) = 0`. -/
theorem chebyshevFitResidual_eq_of_derivative_three_eq_zero {n : ℕ} (hn : 5 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 (Real.cos (2 * Real.pi / (n : ℝ))))
    (h3 : (T ℝ n).derivative.derivative.derivative.eval t = 0) :
    chebyshevFitResidual n t = (n : ℝ) ^ 2 * (1 + ((n : ℝ) ^ 2 - 1 - ((n : ℝ) ^ 2 - 4) * t) /
      ((n : ℝ) ^ 2 - 1 - ((n : ℝ) ^ 2 + 2) * t ^ 2) * (T ℝ n).eval t) := by
  have hD := chebyshevFitResidual_crit_denom_pos hn ht
  have he1 : (T ℝ n).derivative.eval 1 = (n : ℝ) ^ 2 := by
    simpa using derivative_T_eval_one (R := ℝ) (n : ℤ)
  rw [chebyshevFitResidual_def, he1, derivative_T_eval_eq_of_derivative_three_eq_zero hn ht h3,
    derivative_derivative_T_eval_eq_of_derivative_three_eq_zero hn ht h3]
  field_simp [hD.ne']; ring

/-- Strict positivity of `chebyshevFitResidual n t` at any critical point `t ∈ (0, cos (2π / n))`
for `5 ≤ n`. -/
theorem chebyshevFitResidual_pos_of_derivative_three_eq_zero {n : ℕ} (hn : 5 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 (Real.cos (2 * Real.pi / (n : ℝ))))
    (h3 : (T ℝ n).derivative.derivative.derivative.eval t = 0) : 0 < chebyshevFitResidual n t := by
  have hD := chebyshevFitResidual_crit_denom_pos hn ht
  obtain ⟨ht_lt1, ht_lt4⟩ := mem_Ioo_cos_bounds hn ht (by norm_num : (4 : ℝ) ≤ 6)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hT_ge : -1 ≤ (T ℝ n).eval t := by
    rw [← Real.cos_arccos (by linarith [ht.1] : -1 ≤ t) ht_lt1.le, T_real_cos]
    exact Real.neg_one_le_cos _
  have h5R : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hnum_pos : 0 < (n : ℝ) ^ 2 - 1 - ((n : ℝ) ^ 2 - 4) * t := by nlinarith [ht.1, ht_lt1, h5R]
  rw [lt_div_iff₀ (by positivity)] at ht_lt4
  have hq_nonneg := div_nonneg hnum_pos.le hD.le
  have hstep : 1 - ((n : ℝ) ^ 2 - 1 - ((n : ℝ) ^ 2 - 4) * t) /
      ((n : ℝ) ^ 2 - 1 - ((n : ℝ) ^ 2 + 2) * t ^ 2) ≤ 1 + ((n : ℝ) ^ 2 - 1 -
        ((n : ℝ) ^ 2 - 4) * t) / ((n : ℝ) ^ 2 - 1 - ((n : ℝ) ^ 2 + 2) * t ^ 2) *
          (T ℝ n).eval t := by nlinarith
  have hdiff_pos : 0 < 1 - ((n : ℝ) ^ 2 - 1 - ((n : ℝ) ^ 2 - 4) * t) /
      ((n : ℝ) ^ 2 - 1 - ((n : ℝ) ^ 2 + 2) * t ^ 2) := by
    rw [sub_pos, div_lt_one hD]
    have : ((n : ℝ) ^ 2 - 1 - ((n : ℝ) ^ 2 + 2) * t ^ 2) - ((n : ℝ) ^ 2 - 1 -
      ((n : ℝ) ^ 2 - 4) * t) = t * ((n : ℝ) ^ 2 - 4 - ((n : ℝ) ^ 2 + 2) * t) := by ring
    nlinarith [ht.1]
  rw [chebyshevFitResidual_eq_of_derivative_three_eq_zero hn ht h3]
  exact mul_pos (pow_pos hn_pos 2) (hdiff_pos.trans_le hstep)

/-- Strict positivity of `chebyshevFitResidual n x` on `(0, cos (2π / n))` for `5 ≤ n`. -/
theorem chebyshevFitResidual_pos_on_Ioo_zero_cos {n : ℕ} (hn : 5 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (Real.cos (2 * Real.pi / (n : ℝ)))) : 0 < chebyshevFitResidual n x := by
  set b : ℝ := Real.cos (2 * Real.pi / (n : ℝ))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hb_pos : 0 < b := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) hn_pos, Real.pi_pos],
     by rw [div_lt_div_iff₀ hn_pos (by norm_num)]; have : (5 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [Real.pi_pos]⟩
  have hb_lt1 : b < 1 := by
    have := cos_two_pi_div_lt_one_sub_eight_div_sq (by omega : 3 ≤ n)
    have : 0 < 8 / (n : ℝ) ^ 2 := by positivity
    linarith
  have hfb := chebyshevFitResidual_pos_on_Ico_cos_tau (by omega : 3 ≤ n)
    ⟨le_rfl, (cos_two_pi_div_lt_gegenbauerLargestZero_lt_cos_pi_div (by omega)).1⟩
  have hf0 := chebyshevFitResidual_eval_zero_nonneg n
  have hnot_min : ∀ t ∈ Set.Ioo 0 b, IsLocalMin (chebyshevFitResidual n) t →
      0 < chebyshevFitResidual n t := fun t ht hloc ↦
    chebyshevFitResidual_pos_of_derivative_three_eq_zero hn ht
      ((mul_eq_zero.mp (hloc.hasDerivAt_eq_zero (hasDerivAt_chebyshevFitResidual n t))).resolve_left
        (by linarith [ht.2, hb_lt1] : -(1 - t) ≠ 0))
  have hcont : Continuous (chebyshevFitResidual n) := by
    rw [show chebyshevFitResidual n = fun t : ℝ ↦ (T ℝ n).derivative.eval 1 -
      (T ℝ n).derivative.eval t - (1 - t) * (T ℝ n).derivative.derivative.eval t from
      _root_.funext fun t ↦ chebyshevFitResidual_def n t]
    exact (continuous_const.sub (T ℝ n).derivative.continuous).sub
      ((continuous_const.sub continuous_id).mul (T ℝ n).derivative.derivative.continuous)
  have hnonneg : ∀ y ∈ Set.Icc (0 : ℝ) b, 0 ≤ chebyshevFitResidual n y := by
    obtain ⟨t, htmem, htmin⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hb_pos.le) hcont.continuousOn
    suffices hft : 0 ≤ chebyshevFitResidual n t from fun y hy ↦ hft.trans (htmin hy)
    by_contra hneg; push Not at hneg
    have ht0 : t ≠ 0 := fun h ↦ by subst h; linarith
    have htb : t ≠ b := fun h ↦ by subst h; linarith
    have htIoo : t ∈ Set.Ioo 0 b := ⟨lt_of_le_of_ne htmem.1 ht0.symm, lt_of_le_of_ne htmem.2 htb⟩
    linarith [hnot_min t htIoo (htmin.isLocalMin
      (mem_nhds_iff.mpr ⟨Set.Ioo 0 b, Set.Ioo_subset_Icc_self, isOpen_Ioo, htIoo⟩))]
  refine lt_of_le_of_ne (hnonneg x ⟨hx.1.le, hx.2.le⟩) fun hxz ↦ ?_
  have hxmin : IsMinOn (chebyshevFitResidual n) (Set.Icc (0 : ℝ) b) x := fun y hy ↦ by
    rw [← hxz]; exact hnonneg y hy
  linarith [hnot_min x hx (hxmin.isLocalMin
    (mem_nhds_iff.mpr ⟨Set.Ioo 0 b, Set.Ioo_subset_Icc_self, isOpen_Ioo, hx⟩))]

/-! ### Section 3: Theorem B (`\eqref{e1.3}`) -/

/-- Strict positivity of `chebyshevFitResidual n x` on `[0, 1]` away from `x = 1` and, when
`n ≡ 2 (mod 4)`, `x = 0`, for `3 ≤ n`. -/
theorem chebyshevFitResidual_pos {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hx1 : x ≠ 1) (hx0 : ¬(n % 4 = 2 ∧ x = 0)) : 0 < chebyshevFitResidual n x := by
  by_cases hxeq0 : x = 0
  · subst hxeq0
    exact lt_of_le_of_ne (chebyshevFitResidual_eval_zero_nonneg n) (Ne.symm
      ((chebyshevFitResidual_eval_zero_eq_zero_iff hn).not.mpr fun h ↦ hx0 ⟨h, rfl⟩))
  have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxeq0)
  have hxlt1 : x < 1 := lt_of_le_of_ne hx.2 hx1
  match n with
  | 0 | 1 | 2 => omega
  | 3 => rw [chebyshevFitResidual_three]; have : 0 < 1 - x := sub_pos.mpr hxlt1; positivity
  | 4 =>
    rw [chebyshevFitResidual_four]
    have : 0 < 1 - x := sub_pos.mpr hxlt1
    have : 0 < 1 + 2 * x := by linarith
    positivity
  | m + 5 =>
    rcases le_or_gt (gegenbauerLargestZero 2 (m + 5 - 2)) x with htx | hxt
    · exact chebyshevFitResidual_pos_on_Ico_tau_one (by omega) ⟨htx, hxlt1⟩
    · rcases le_or_gt (Real.cos (2 * Real.pi / ((m + 5 : ℕ) : ℝ))) x with hcx | hxc
      · exact chebyshevFitResidual_pos_on_Ico_cos_tau (by omega) ⟨hcx, hxt⟩
      · exact chebyshevFitResidual_pos_on_Ioo_zero_cos (by omega) ⟨hxpos, hxc⟩

/-- Nonnegativity of `chebyshevFitResidual n x` on `[0, 1]` for every `n : ℕ`. -/
theorem chebyshevFitResidual_nonneg {n : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ chebyshevFitResidual n x := by
  match n with
  | 0 => rw [chebyshevFitResidual_zero]
  | 1 => rw [chebyshevFitResidual_one]
  | 2 => rw [chebyshevFitResidual_two]
  | m + 3 =>
    by_cases hx1 : x = 1
    · subst hx1; simp [chebyshevFitResidual_def]
    · by_cases hx0 : (m + 3) % 4 = 2 ∧ x = 0
      · simp [hx0.2, chebyshevFitResidual_eval_zero, hx0.1]
      · exact (chebyshevFitResidual_pos (by omega) hx hx1 hx0).le

/-- Exact equality characterization for `chebyshevFitResidual n x = 0` when `3 ≤ n` and
`x ∈ [0, 1]`. -/
theorem chebyshevFitResidual_eq_zero_iff {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    chebyshevFitResidual n x = 0 ↔ x = 1 ∨ (n % 4 = 2 ∧ x = 0) := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · by_contra hnot; push Not at hnot
    exact (chebyshevFitResidual_pos hn hx hnot.1 (fun h ↦ hnot.2 h.1 h.2)).ne' hz
  · rintro (rfl | ⟨hmod, rfl⟩) <;> [simp [chebyshevFitResidual_def];
      exact (chebyshevFitResidual_eval_zero_eq_zero_iff hn).mpr hmod]

/-- Finite Increment Theorem inequality for Chebyshev polynomials of the first kind: for `3 ≤ n`
and `x ∈ [0, 1]`, `(1 - x) * T_n''(x) ≤ T_n'(1) - T_n'(x)`. -/
theorem T_deriv_one_sub_deriv_ge {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1 - x) * (T ℝ n).derivative.derivative.eval x ≤
      (T ℝ n).derivative.eval 1 - (T ℝ n).derivative.eval x := by
  match n with
  | 0 | 1 | 2 => omega
  | m + 3 =>
    have h := chebyshevFitResidual_nonneg (n := m + 3) hx; rw [chebyshevFitResidual_def] at h
    linarith

/-- Equality characterization in `T_deriv_one_sub_deriv_ge` for `3 ≤ n` and `x ∈ [0, 1]`. -/
theorem T_deriv_one_sub_deriv_eq_iff {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1 - x) * (T ℝ n).derivative.derivative.eval x = (T ℝ n).derivative.eval 1 -
        (T ℝ n).derivative.eval x ↔ x = 1 ∨ (n % 4 = 2 ∧ x = 0) := by
  have h := chebyshevFitResidual_eq_zero_iff hn hx; rw [chebyshevFitResidual_def] at h; rw [← h]
  exact ⟨fun heq ↦ by linarith, fun heq ↦ by linarith⟩

/-- Analytic derivative form of the Finite Increment Theorem inequality for `T_n` on `[0, 1]`
when `3 ≤ n`. -/
theorem deriv_eval_T_one_sub_ge {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1 - x) * iteratedDeriv 2 (fun t : ℝ ↦ (T ℝ n).eval t) x ≤
      deriv (fun t : ℝ ↦ (T ℝ n).eval t) 1 - deriv (fun t : ℝ ↦ (T ℝ n).eval t) x := by
  have h := T_deriv_one_sub_deriv_ge hn hx
  have heq := chebyshevFitResidual_eq_iteratedDeriv n x; rw [chebyshevFitResidual_def] at heq
  linarith

/-- Equality characterization for `deriv_eval_T_one_sub_ge` when `3 ≤ n` and `x ∈ [0, 1]`. -/
theorem deriv_eval_T_one_sub_eq_iff {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1 - x) * iteratedDeriv 2 (fun t : ℝ ↦ (T ℝ n).eval t) x = deriv (fun t : ℝ ↦
        (T ℝ n).eval t) 1 - deriv (fun t : ℝ ↦ (T ℝ n).eval t) x ↔
      x = 1 ∨ (n % 4 = 2 ∧ x = 0) := by
  have h := T_deriv_one_sub_deriv_eq_iff hn hx
  have heq := chebyshevFitResidual_eq_iteratedDeriv n x; rw [chebyshevFitResidual_def] at heq
  exact ⟨fun hc ↦ h.mp (by linarith), fun hc ↦ by have := h.mpr hc; linarith⟩

/-! ### Section 4: Reformulation `\eqref{e1.5}`, `\eqref{e2.9}`, and Jacobi Base Cases -/

private lemma fitResidual_C_mul (c : ℝ) (p : ℝ[X]) (x : ℝ) : (Polynomial.C c * p).eval 1 -
    (Polynomial.C c * p).eval x - (1 - x) * (Polynomial.C c * p).derivative.eval x =
    c * (p.eval 1 - p.eval x - (1 - x) * p.derivative.eval x) := by
  rw [derivative_C_mul]; simp only [eval_mul, eval_C]; ring

private lemma fitResidual_add (p q : ℝ[X]) (x : ℝ) : (p + q).eval 1 - (p + q).eval x -
    (1 - x) * (p + q).derivative.eval x = (p.eval 1 - p.eval x - (1 - x) * p.derivative.eval x) +
    (q.eval 1 - q.eval x - (1 - x) * q.derivative.eval x) := by
  rw [derivative_add]; simp only [eval_add]; ring

private lemma fit_ge_of_mul_C {c : ℝ} (hc : 0 < c) {P Q : ℝ[X]} (hQP : Q = Polynomial.C c * P)
    {x : ℝ} (hQ : (1 - x) * Q.derivative.eval x ≤ Q.eval 1 - Q.eval x) :
    (1 - x) * P.derivative.eval x ≤ P.eval 1 - P.eval x := by
  have hmul := fitResidual_C_mul c P x; rw [← hQP] at hmul
  linarith [nonneg_of_mul_nonneg_right (by linarith :
    0 ≤ c * (P.eval 1 - P.eval x - (1 - x) * P.derivative.eval x)) hc]

private lemma fit_lt_of_mul_C {c : ℝ} (hc : 0 < c) {P Q : ℝ[X]} (hQP : Q = Polynomial.C c * P)
    {x : ℝ} (hQ : (1 - x) * Q.derivative.eval x < Q.eval 1 - Q.eval x) :
    (1 - x) * P.derivative.eval x < P.eval 1 - P.eval x := by
  have hmul := fitResidual_C_mul c P x; rw [← hQP] at hmul
  linarith [pos_of_mul_pos_right (by linarith :
    0 < c * (P.eval 1 - P.eval x - (1 - x) * P.derivative.eval x)) hc.le]

private lemma fit_eq_iff_of_mul_C {c : ℝ} (hc : 0 < c) {P Q : ℝ[X]}
    (hQP : Q = Polynomial.C c * P) {x : ℝ} : ((1 - x) * P.derivative.eval x = P.eval 1 - P.eval x) ↔
      ((1 - x) * Q.derivative.eval x = Q.eval 1 - Q.eval x) := by
  have hmul := fitResidual_C_mul c P x; rw [← hQP] at hmul
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : c * (P.eval 1 - P.eval x - (1 - x) * P.derivative.eval x) = 0 := by
      rw [show P.eval 1 - P.eval x - (1 - x) * P.derivative.eval x = 0 by linarith, mul_zero]
    linarith
  · linarith [(mul_eq_zero.mp (by linarith :
      c * (P.eval 1 - P.eval x - (1 - x) * P.derivative.eval x) = 0)).resolve_left hc.ne']

private lemma chebyshevFitResidual_succ_eq (n : ℕ) (x : ℝ) :
    chebyshevFitResidual (n + 1) x = ((n : ℝ) + 1) * ((U ℝ (n : ℤ)).eval 1 -
      (U ℝ (n : ℤ)).eval x - (1 - x) * (U ℝ (n : ℤ)).derivative.eval x) := by
  have hU : (T ℝ ((n + 1 : ℕ) : ℤ)).derivative = Polynomial.C ((n : ℝ) + 1) * U ℝ (n : ℤ) := by
    rw [T_derivative_eq_U]; simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    push_cast; rw [← C_eq_natCast, ← C_1, ← C_add]
  rw [chebyshevFitResidual_def, hU, derivative_C_mul]; simp only [eval_mul, eval_C]; ring

/-- At `n = 0`, the Finite Increment Theorem residual for `U_0 = 1` vanishes identically on `ℝ`. -/
theorem U_fitResidual_zero (x : ℝ) : (U ℝ (0 : ℤ)).eval 1 - (U ℝ (0 : ℤ)).eval x -
    (1 - x) * (U ℝ (0 : ℤ)).derivative.eval x = 0 := by simp [U_zero]

/-- At `n = 1`, the Finite Increment Theorem residual for `U_1 = 2X` vanishes identically on `ℝ`. -/
theorem U_fitResidual_one (x : ℝ) : (U ℝ (1 : ℤ)).eval 1 - (U ℝ (1 : ℤ)).eval x -
    (1 - x) * (U ℝ (1 : ℤ)).derivative.eval x = 0 := by
  rw [U_one]; simp only [derivative_mul, derivative_ofNat, zero_mul, zero_add, derivative_X,
    mul_one, eval_mul, eval_ofNat, eval_X]; ring

/-- Finite Increment Theorem inequality for Chebyshev polynomials of the second kind:
`(1 - x) * U_n'(x) ≤ U_n(1) - U_n(x)` for all `n : ℕ` and `x ∈ [0, 1]`. -/
theorem U_eval_one_sub_eval_ge (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1 - x) * (U ℝ (n : ℤ)).derivative.eval x ≤ (U ℝ (n : ℤ)).eval 1 - (U ℝ (n : ℤ)).eval x := by
  have h := chebyshevFitResidual_nonneg (n := n + 1) hx; rw [chebyshevFitResidual_succ_eq n x] at h
  linarith [nonneg_of_mul_nonneg_right h (by positivity : (0 : ℝ) < (n : ℝ) + 1)]

/-- Equality characterization for `U_eval_one_sub_eval_ge` when `2 ≤ n` and `x ∈ [0, 1]`. -/
theorem U_eval_one_sub_eval_eq_iff {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1 - x) * (U ℝ (n : ℤ)).derivative.eval x =
        (U ℝ (n : ℤ)).eval 1 - (U ℝ (n : ℤ)).eval x ↔ x = 1 ∨ (n % 4 = 1 ∧ x = 0) := by
  have h := chebyshevFitResidual_eq_zero_iff (n := n + 1) (by omega) hx
  rw [chebyshevFitResidual_succ_eq n x, mul_eq_zero_iff_left (by positivity),
    show (n + 1) % 4 = 2 ↔ n % 4 = 1 by omega] at h
  rw [← h]; exact ⟨fun heq ↦ by linarith, fun heq ↦ by linarith⟩

/-- Strict inequality in `U_eval_one_sub_eval_ge` for `2 ≤ n` and `x ∈ [0, 1)` when
`¬(n % 4 = 1 ∧ x = 0)`. -/
theorem U_eval_one_sub_eval_lt {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hx0 : ¬(n % 4 = 1 ∧ x = 0)) :
    (1 - x) * (U ℝ (n : ℤ)).derivative.eval x < (U ℝ (n : ℤ)).eval 1 - (U ℝ (n : ℤ)).eval x := by
  refine lt_of_le_of_ne (U_eval_one_sub_eval_ge n (Set.Ico_subset_Icc_self hx)) fun heq ↦ ?_
  rcases (U_eval_one_sub_eval_eq_iff hn (Set.Ico_subset_Icc_self hx)).mp heq with rfl | hbad
  · exact hx.2.ne rfl
  · exact hx0 hbad

/-- At `n = 0`, the Finite Increment Theorem residual for `W_0 = 1` vanishes identically on `ℝ`. -/
theorem W_fitResidual_zero (x : ℝ) :
    (W ℝ 0).eval 1 - (W ℝ 0).eval x - (1 - x) * (W ℝ 0).derivative.eval x = 0 := by simp [W_zero]

/-- At `n = 1`, the Finite Increment Theorem residual for `W_1 = 2X + 1` vanishes on `ℝ`. -/
theorem W_fitResidual_one (x : ℝ) : (W ℝ 1).eval 1 - (W ℝ 1).eval x -
    (1 - x) * (W ℝ 1).derivative.eval x = 0 := by
  rw [W_one, derivative_add, derivative_mul, derivative_ofNat, zero_mul, zero_add, derivative_X,
    mul_one, derivative_one, add_zero]
  simp only [eval_add, eval_mul, eval_ofNat, eval_X, eval_one]; ring

/-- Finite Increment Theorem inequality for Chebyshev polynomials of the fourth kind:
`(1 - x) * W_n'(x) ≤ W_n(1) - W_n(x)` for all `n : ℕ` and `x ∈ [0, 1]`. -/
theorem W_eval_one_sub_eval_ge (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1 - x) * (W ℝ n).derivative.eval x ≤ (W ℝ n).eval 1 - (W ℝ n).eval x := by
  cases n with
  | zero => linarith [W_fitResidual_zero x]
  | succ m =>
    rw [W_eq_U_add]; have hsplit := fitResidual_add (U ℝ ((m + 1 : ℕ) : ℤ)) (U ℝ (m : ℤ)) x
    linarith [U_eval_one_sub_eval_ge (m + 1) hx, U_eval_one_sub_eval_ge m hx]

/-- Strict inequality in `W_eval_one_sub_eval_ge` for `2 ≤ n` on `Set.Ico (0 : ℝ) 1`. -/
theorem W_eval_one_sub_eval_lt {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (1 - x) * (W ℝ n).derivative.eval x < (W ℝ n).eval 1 - (W ℝ n).eval x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [W_eq_U_add]; have hsplit := fitResidual_add (U ℝ ((m + 1 : ℕ) : ℤ)) (U ℝ (m : ℤ)) x
  have hle1 := U_eval_one_sub_eval_ge (m + 1) (Set.Ico_subset_Icc_self hx)
  have hle2 := U_eval_one_sub_eval_ge m (Set.Ico_subset_Icc_self hx)
  by_cases hbad : (m + 1) % 4 = 1 ∧ x = 0
  · linarith [U_eval_one_sub_eval_lt (by omega : 2 ≤ m) hx (fun h ↦ by omega)]
  · linarith [U_eval_one_sub_eval_lt (by omega : 2 ≤ m + 1) hx hbad]

/-- Equality characterization in `W_eval_one_sub_eval_ge` for `2 ≤ n` and `x ∈ [0, 1]`:
iff `x = 1`. -/
theorem W_eval_one_sub_eval_eq_iff {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1 - x) * (W ℝ n).derivative.eval x = (W ℝ n).eval 1 - (W ℝ n).eval x ↔ x = 1 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; simp⟩
  by_contra hx1; exact (W_eval_one_sub_eval_lt hn ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩).ne heq

private lemma choose_n_add_half_pos (n : ℕ) : 0 < Ring.choose ((n : ℝ) + 1 / 2) n := by
  have hc := ring_choose_add_pos (a := (1 / 2 : ℝ)) (by norm_num) n
  rwa [add_comm (1 / 2 : ℝ) (n : ℝ)] at hc

private lemma jacobi_U_coeff_pos (n : ℕ) :
    0 < ((n : ℝ) + 1) * (Ring.choose ((n : ℝ) + 1 / 2) n)⁻¹ :=
  mul_pos (by positivity) (inv_pos.mpr (choose_n_add_half_pos n))

private lemma jacobi_W_coeff_pos (n : ℕ) :
    0 < (2 * (n : ℝ) + 1) * (Ring.choose ((n : ℝ) + 1 / 2) n)⁻¹ :=
  mul_pos (by positivity) (inv_pos.mpr (choose_n_add_half_pos n))

/-- Jacobi `(1/2, 1/2)` base-case Finite Increment Theorem inequality on `[0, 1]` for all
`n : ℕ`. -/
theorem jacobiPoly_half_half_fit_ge (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1 - x) * (jacobiPoly ℝ (1 / 2) (1 / 2) n).derivative.eval x ≤
      (jacobiPoly ℝ (1 / 2) (1 / 2) n).eval 1 - (jacobiPoly ℝ (1 / 2) (1 / 2) n).eval x :=
  fit_ge_of_mul_C (jacobi_U_coeff_pos n) (U_eq_C_mul_jacobiPoly ℝ n) (U_eval_one_sub_eval_ge n hx)

/-- Strictness in the Jacobi `(1/2, 1/2)` base case for `2 ≤ n` on `[0, 1)` away from
`(n % 4 = 1 ∧ x = 0)`. -/
theorem jacobiPoly_half_half_fit_lt {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hx0 : ¬(n % 4 = 1 ∧ x = 0)) :
    (1 - x) * (jacobiPoly ℝ (1 / 2) (1 / 2) n).derivative.eval x <
      (jacobiPoly ℝ (1 / 2) (1 / 2) n).eval 1 - (jacobiPoly ℝ (1 / 2) (1 / 2) n).eval x :=
  fit_lt_of_mul_C (jacobi_U_coeff_pos n) (U_eq_C_mul_jacobiPoly ℝ n)
    (U_eval_one_sub_eval_lt hn hx hx0)

/-- Equality characterization in the Jacobi `(1/2, 1/2)` base case for `2 ≤ n` on `[0, 1]`. -/
theorem jacobiPoly_half_half_fit_eq_iff {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1 - x) * (jacobiPoly ℝ (1 / 2) (1 / 2) n).derivative.eval x =
        (jacobiPoly ℝ (1 / 2) (1 / 2) n).eval 1 - (jacobiPoly ℝ (1 / 2) (1 / 2) n).eval x ↔
      x = 1 ∨ (n % 4 = 1 ∧ x = 0) :=
  (fit_eq_iff_of_mul_C (jacobi_U_coeff_pos n) (U_eq_C_mul_jacobiPoly ℝ n)).trans
    (U_eval_one_sub_eval_eq_iff hn hx)

/-- Jacobi `(1/2, -1/2)` base-case Finite Increment Theorem inequality on `[0, 1]` for all
`n : ℕ`. -/
theorem jacobiPoly_half_neg_half_fit_ge (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1 - x) * (jacobiPoly ℝ (1 / 2) (-(1 / 2)) n).derivative.eval x ≤
      (jacobiPoly ℝ (1 / 2) (-(1 / 2)) n).eval 1 - (jacobiPoly ℝ (1 / 2) (-(1 / 2)) n).eval x :=
  fit_ge_of_mul_C (jacobi_W_coeff_pos n) (W_eq_C_choose_add_half_mul_jacobiPoly ℝ n)
    (W_eval_one_sub_eval_ge n hx)

/-- Strict inequality on `[0, 1)` in the Jacobi `(1/2, -1/2)` base case for `2 ≤ n`. -/
theorem jacobiPoly_half_neg_half_fit_lt {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (1 - x) * (jacobiPoly ℝ (1 / 2) (-(1 / 2)) n).derivative.eval x <
      (jacobiPoly ℝ (1 / 2) (-(1 / 2)) n).eval 1 - (jacobiPoly ℝ (1 / 2) (-(1 / 2)) n).eval x :=
  fit_lt_of_mul_C (jacobi_W_coeff_pos n) (W_eq_C_choose_add_half_mul_jacobiPoly ℝ n)
    (W_eval_one_sub_eval_lt hn hx)

/-- Equality characterization in the Jacobi `(1/2, -1/2)` base case for `2 ≤ n` on `[0, 1]`. -/
theorem jacobiPoly_half_neg_half_fit_eq_iff {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1 - x) * (jacobiPoly ℝ (1 / 2) (-(1 / 2)) n).derivative.eval x = (jacobiPoly ℝ (1 / 2)
        (-(1 / 2)) n).eval 1 - (jacobiPoly ℝ (1 / 2) (-(1 / 2)) n).eval x ↔ x = 1 :=
  (fit_eq_iff_of_mul_C (jacobi_W_coeff_pos n) (W_eq_C_choose_add_half_mul_jacobiPoly ℝ n)).trans
    (W_eval_one_sub_eval_eq_iff hn hx)

/-! ### Section 5: Concrete Non-Vacuity and Sharpness Witnesses -/

/-- Concrete equality and strict-positivity witnesses for `chebyshevFitResidual` at `x = 0`. -/
theorem chebyshevFitResidual_five_six_zero :
    chebyshevFitResidual 6 0 = 0 ∧ chebyshevFitResidual 5 0 = 20 := by
  rw [chebyshevFitResidual_eval_zero 6, chebyshevFitResidual_eval_zero 5]; norm_num

/-- Sharpness witness showing `(1 - x) W_n'(x)` need not be nonnegative on `[0, 1]`:
at `n = 3, x = 0`, `(1 - 0) W_3'(0) = -4 < 0`, while the FIT residual remains strictly positive. -/
theorem W_three_deriv_zero_neg : (1 - (0 : ℝ)) * (W ℝ 3).derivative.eval 0 = -4 ∧
    (1 - (0 : ℝ)) * (W ℝ 3).derivative.eval 0 < (W ℝ 3).eval 1 - (W ℝ 3).eval 0 := by
  have hU3 : U ℝ (3 : ℤ) = Polynomial.C 8 * X ^ 3 - Polynomial.C 4 * X := by
    have h := U_add_two ℝ 1
    rw [show (1 : ℤ) + 2 = 3 by rfl, show (1 : ℤ) + 1 = 2 by rfl, U_two, U_one] at h
    simp only [map_ofNat] at h ⊢; linear_combination h
  have hW3 : W ℝ 3 = Polynomial.C 8 * X ^ 3 + Polynomial.C 4 * X ^ 2 - Polynomial.C 4 * X - 1 := by
    change W ℝ (2 + 1) = _
    rw [W_eq_U_add, show ((2 + 1 : ℕ) : ℤ) = 3 by rfl, show ((2 : ℕ) : ℤ) = 2 by rfl, hU3, U_two]
    simp only [map_ofNat]; ring
  refine ⟨?_, W_eval_one_sub_eval_lt (n := 3) (by omega) ⟨le_rfl, zero_lt_one⟩⟩
  rw [hW3]; simp only [derivative_sub, derivative_add, derivative_C_mul, derivative_X_pow,
    derivative_X, mul_one, derivative_one, sub_zero, Nat.cast_ofNat, eval_sub, eval_add, eval_mul,
    eval_C, eval_pow, eval_X]; norm_num

end Papers.arxiv_2606_25468
