module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco, "Hypergeometric Bernoulli
   Polynomials Defined on Simplicial $d$-Polytopic Numbers", arXiv:2603.28940,
   https://arxiv.org/abs/2603.28940. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2603_28940.Calculus
public import Papers.arxiv_2603_28940.SpecialFunctions

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.Topology

/-!
# Exponential Eigenfunctions and Simplicial Bernoulli Generating Series

This module formalizes under standard Lean axioms the differential eigenfunction property of the
simplicial $d$-polytopic exponential function $\exp_d$ together with the formal and analytic
generating-function definitions of the $\mathrm{S}_d$-hypergeometric Bernoulli and
$\mathrm{S}_d$-Bernoulli numbers and polynomials from Ronald Orozco, *"Hypergeometric Bernoulli
Polynomials Defined on Simplicial $d$-Polytopic Numbers"* (`arXiv:2603.28940v1`):

1. **Simplicial exponential eigenfunctions and differential equation**: termwise differentiation of
   rapidly decaying scalar power series, the eigenfunction law
   $\mathrm{D}_{\mathrm{S}_d}(\exp_d(a x)) = a \exp_d(a x)$ ($d \ge 1$) over $\mathbb{R}$ and
   $\mathbb{C}$, the order-$d$ differential equation
   $\sum_{k=0}^{d-1} \binom{d-1}{k} \frac{1}{(k+1)!} x^k y^{(k+1)}(x) = y(x)$, the $d = 2$
   triangular initial-value problem, and the iterated eigenfunction identity
   $\mathrm{D}_{\mathrm{S}_d}^m(\exp_d(x t)) = t^m \exp_d(x t)$.
2. **Formal power series Jordan expansion**: general coefficient formula for the multiplicative
   inverse of a unit-constant formal power series $g \in \mathbb{Q}\llbracket X \rrbracket$ via
   truncated geometric series of $g - 1$ over positive-integer tuple compositions.
3. **$\mathrm{S}_d$-hypergeometric Bernoulli generating series**: formal power series and rational
   / polynomial definitions `hypergeomBernoulliNum`, `hypergeomBernoulliPoly`,
   `hypergeomBernoulliPolyEval`, and `hypergeomBernoulliOplus`, together with uniform absolute
   convergence on $\|t\| < \frac{1}{2}$ to $\frac{1}{{}_1\sigma_1^d(1; m + 1; t)}$ and
   $\frac{t^m \exp_d(x t) / \langle m \rangle_d!}{\exp_d(t) - \mathrm{T}_{d, m - 1}(t)}$.
4. **$\mathrm{S}_d$-Bernoulli generating series**: direct generating-series definitions
   `simplicialBernoulliNum`, `simplicialBernoulliPoly`, `simplicialBernoulliPolyEval`, and
   `simplicialBernoulliOplus` from $\frac{t}{\exp_d(t) - 1}$ and
   $\frac{t \exp_d(x t)}{\exp_d(t) - 1}$, exact specialization bridges to $m = 1$, and analytic
   convergence on $0 < \|t\| < \frac{1}{2}$.

## Main declarations

* `Papers.arxiv_2603_28940.simplicialDeriv_realSimplicialExp_mul`,
  `simplicialDeriv_complexSimplicialExp_mul`, `simplicialDeriv_realSimplicialExp`,
  `simplicialDeriv_complexSimplicialExp`, `realSimplicialExp_ode`, `complexSimplicialExp_ode`,
  `realSimplicialExp_two_ivp`, `iterSimplicialDeriv_realSimplicialExp_mul_right`,
  `iterSimplicialDeriv_complexSimplicialExp_mul_right`.
* `Papers.arxiv_2603_28940.coeff_inv_eq_one_add_sum_tuple`, `coeff_inv_eq_sum_tuple_of_pos`.
* `Papers.arxiv_2603_28940.simplicialHypergeomOneSeries`, `hypergeomBernoulliNumSeries`,
  `hypergeomBernoulliNum`, `hypergeomBernoulliPoly`, `hypergeomBernoulliPolyEval`,
  `hypergeomBernoulliOplus`, `hasSum_complex_hypergeomBernoulliNum`,
  `hasSum_real_hypergeomBernoulliNum`, `hasSum_complex_hypergeomBernoulliPoly`,
  `hasSum_real_hypergeomBernoulliPoly`.
* `Papers.arxiv_2603_28940.simplicialExpQuotSeries`, `simplicialBernoulliNumSeries`,
  `simplicialBernoulliNum`, `simplicialBernoulliPoly`, `simplicialBernoulliPolyEval`,
  `simplicialBernoulliOplus`, `hasSum_complex_simplicialBernoulliNum`,
  `hasSum_real_simplicialBernoulliNum`, `hasSum_complex_simplicialBernoulliPoly`,
  `hasSum_real_simplicialBernoulliPoly`.

## Source correspondence

Source: `main.tex` (`arXiv:2603.28940v1`):
* Section 1 (`main.tex:128-131`, `main.tex:167-171`), Section 3.3 (`main.tex:553-556`), and
  Section 4 (`main.tex:737`, `main.tex:774`): `simplicialDeriv_realSimplicialExp`,
  `simplicialDeriv_complexSimplicialExp`, `realSimplicialExp_ode`, `complexSimplicialExp_ode`,
  `realSimplicialExp_two_ivp`, `simplicialDeriv_realSimplicialExp_mul_right`,
  `iterSimplicialDeriv_realSimplicialExp_mul_right`.
* Section 4 (`main.tex:676-681`, Definition 7):
  `simplicialHypergeomOneSeries`, `hypergeomBernoulliNumSeries`, `hypergeomBernoulliNum`,
  `hasSum_real_hypergeomBernoulliNum`, `hasSum_complex_hypergeomBernoulliNum`,
  `hasSum_real_hypergeomBernoulliNum_div_sub_partialSum`,
  `hasSum_complex_hypergeomBernoulliNum_div_sub_partialSum`.
* Section 4 (`main.tex:702-709`, Definition 8):
  `hypergeomBernoulliPoly`, `hypergeomBernoulliPolyEval`, `hypergeomBernoulliOplus`,
  `hypergeomBernoulliPolyEval_zero_right`, `hasSum_real_hypergeomBernoulliPoly`,
  `hasSum_complex_hypergeomBernoulliPoly`,
  `hasSum_real_hypergeomBernoulliPoly_div_sub_partialSum`,
  `hasSum_complex_hypergeomBernoulliPoly_div_sub_partialSum`.
* Section 5 (`main.tex:866-871`, Definition 9; `main.tex:910-915`, Definition 10):
  `simplicialExpQuotSeries`, `simplicialBernoulliNumSeries`,
  `simplicialBernoulliNum`, `simplicialBernoulliPoly`, `simplicialBernoulliPolyEval`,
  `simplicialBernoulliOplus`, `hasSum_real_simplicialBernoulliNum`,
  `hasSum_complex_simplicialBernoulliNum`, `hasSum_real_simplicialBernoulliPoly`,
  `hasSum_complex_simplicialBernoulliPoly`.

## Formalization Notes

None in the definitions formalized in this module; statement discrepancies in downstream identities
are documented and paired with counterexamples in `HypergeometricBernoulli.lean` and
`SimplicialBernoulli.lean`.
-/

public section

namespace Papers.arxiv_2603_28940

open Filter Finset Polynomial
open scoped Topology

/-! ### 1. Termwise differentiation and exponential eigenfunction identities -/

private def shiftDerivCoeff {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (n : ℕ) : 𝕂 :=
  ((n + 1 : ℕ) : 𝕂) * c (n + 1)

private lemma norm_shiftDerivCoeff_le {𝕂 : Type*} [RCLike 𝕂] {c : ℕ → 𝕂} {M A : ℝ}
    (_hA : 0 ≤ A) (hc : ∀ n : ℕ, ‖c n‖ ≤ M * A ^ n / (n.factorial : ℝ)) (n : ℕ) :
    ‖shiftDerivCoeff c n‖ ≤ (M * A) * A ^ n / (n.factorial : ℝ) := by
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [shiftDerivCoeff, norm_mul, RCLike.norm_natCast]
  calc ((n + 1 : ℕ) : ℝ) * ‖c (n + 1)‖
      ≤ ((n + 1 : ℕ) : ℝ) * (M * A ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (hc (n + 1)) hn1.le
    _ = (M * A) * A ^ n / (n.factorial : ℝ) := by
        rw [Nat.factorial_succ, pow_succ, Nat.cast_mul]
        field_simp [hn1.ne']

private lemma summable_exp_majorant (C B : ℝ) :
    Summable (fun n : ℕ ↦ C * B ^ n / (n.factorial : ℝ)) := by
  simpa [mul_div_assoc] using (Real.summable_pow_div_factorial B).mul_left C

private lemma summable_norm_of_factorial_bound {𝕂 : Type*} [RCLike 𝕂] {c : ℕ → 𝕂} {M A : ℝ}
    (_hM : 0 ≤ M) (_hA : 0 ≤ A) (hc : ∀ n : ℕ, ‖c n‖ ≤ M * A ^ n / (n.factorial : ℝ)) (x : 𝕂) :
    Summable (fun n : ℕ ↦ ‖c n * x ^ n‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_exp_majorant M (A * ‖x‖))
  rw [norm_mul, norm_pow]
  calc ‖c n‖ * ‖x‖ ^ n
      ≤ (M * A ^ n / (n.factorial : ℝ)) * ‖x‖ ^ n :=
        mul_le_mul_of_nonneg_right (hc n) (pow_nonneg (norm_nonneg x) n)
    _ = M * (A * ‖x‖) ^ n / (n.factorial : ℝ) := by rw [mul_pow]; ring

private lemma deriv_tsum_of_factorial_bound {𝕂 : Type*} [RCLike 𝕂] {c : ℕ → 𝕂} {M A : ℝ}
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hc : ∀ n : ℕ, ‖c n‖ ≤ M * A ^ n / (n.factorial : ℝ)) (x : 𝕂) :
    deriv (fun y : 𝕂 ↦ ∑' n : ℕ, c n * y ^ n) x =
      ∑' n : ℕ, shiftDerivCoeff c n * x ^ n := by
  let R : ℝ := ‖x‖ + 1
  have hR : 0 < R := by positivity
  let s : Set 𝕂 := Metric.ball 0 R
  let g : ℕ → 𝕂 → 𝕂 := fun n y ↦ c n * y ^ n
  let g' : ℕ → 𝕂 → 𝕂 := fun n y ↦ if n = 0 then 0 else ((n : ℕ) : 𝕂) * c n * y ^ (n - 1)
  let u : ℕ → ℝ :=
    fun n ↦ if n = 0 then 0 else (M * A) * (A * R) ^ (n - 1) / ((n - 1).factorial : ℝ)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (summable_exp_majorant (M * A) (A * R)).congr fun n ↦ by simp [u]
  have hg : ∀ n : ℕ, ∀ y ∈ s, HasDerivAt (g n) (g' n y) y := fun n y _ ↦ by
    cases n with
    | zero => simpa [g, g'] using hasDerivAt_const y (c 0)
    | succ m =>
      simpa [g, g', mul_assoc, mul_left_comm, mul_comm] using
        (hasDerivAt_pow (m + 1) y).const_mul (c (m + 1))
  have hg' : ∀ n : ℕ, ∀ y ∈ s, ‖g' n y‖ ≤ u n := fun n y hy ↦ by
    cases n with
    | zero => simp [g', u]
    | succ m =>
      have hyR : ‖y‖ ≤ R := le_of_lt (by simpa [s, Metric.mem_ball, dist_zero_right] using hy)
      simp only [g', u, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [norm_mul, norm_mul, norm_pow, RCLike.norm_natCast]
      have hbd := norm_shiftDerivCoeff_le hA hc m
      rw [shiftDerivCoeff, norm_mul, RCLike.norm_natCast] at hbd
      calc ((m + 1 : ℕ) : ℝ) * ‖c (m + 1)‖ * ‖y‖ ^ m
          ≤ ((M * A) * A ^ m / (m.factorial : ℝ)) * R ^ m :=
            mul_le_mul hbd (pow_le_pow_left₀ (norm_nonneg y) hyR m) (pow_nonneg (norm_nonneg y) m)
              (div_nonneg (mul_nonneg (mul_nonneg hM hA) (pow_nonneg hA m)) (Nat.cast_nonneg _))
        _ = (M * A) * (A * R) ^ m / (m.factorial : ℝ) := by rw [mul_pow]; ring
  have h0s : (0 : 𝕂) ∈ s := Metric.mem_ball_self hR
  have hxs : x ∈ s := by simp only [s, Metric.mem_ball, dist_zero_right, R]; linarith
  have hg0 : Summable (fun n : ℕ ↦ g n 0) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      have hn0 : n ≠ 0 := by simpa using hn
      simp [g, zero_pow hn0]
  have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : 𝕂) R).isPreconnected hg hg' h0s hg0 hxs
  rw [hd.deriv]
  have hsum_g' : Summable (fun n : ℕ ↦ g' n x) :=
    Summable.of_norm_bounded hu fun n ↦ hg' n x hxs
  rw [← hsum_g'.sum_add_tsum_nat_add 1]
  simp [g', shiftDerivCoeff, mul_assoc]

private lemma iter_shiftDerivCoeff_eq {𝕂 : Type*} [RCLike 𝕂] (m : ℕ) :
    ∀ (c : ℕ → 𝕂) (n : ℕ),
      shiftDerivCoeff^[m] c n = (((n + m).descFactorial m : ℕ) : 𝕂) * c (n + m) := by
  induction m with
  | zero => intro c n; simp
  | succ k ih =>
    intro c n
    rw [Function.iterate_succ_apply, ih (shiftDerivCoeff c) n, shiftDerivCoeff,
      show n + k + 1 = n + (k + 1) by omega, ← mul_assoc]
    have hdesc : (n + k).descFactorial k * (n + (k + 1)) =
        (n + (k + 1)).descFactorial (k + 1) := by
      rw [show n + (k + 1) = (n + k) + 1 by omega, Nat.succ_descFactorial_succ, mul_comm]
    exact congrArg (· * c (n + (k + 1))) (by exact_mod_cast hdesc)

private lemma norm_iter_shiftDerivCoeff_le {𝕂 : Type*} [RCLike 𝕂] (m : ℕ) :
    ∀ {c : ℕ → 𝕂} {M A : ℝ}, 0 ≤ M → 0 ≤ A →
      (∀ n : ℕ, ‖c n‖ ≤ M * A ^ n / (n.factorial : ℝ)) →
      ∀ n : ℕ, ‖shiftDerivCoeff^[m] c n‖ ≤ (M * A ^ m) * A ^ n / (n.factorial : ℝ) := by
  induction m with
  | zero => intro c M A _ _ hc n; simpa using hc n
  | succ k ih =>
    intro c M A hM hA hc n
    rw [Function.iterate_succ_apply, pow_succ', ← mul_assoc]
    exact ih (mul_nonneg hM hA) hA (norm_shiftDerivCoeff_le hA hc) n

private lemma iteratedDeriv_tsum_eq_shift {𝕂 : Type*} [RCLike 𝕂] (m : ℕ) :
    ∀ {c : ℕ → 𝕂} {M A : ℝ}, 0 ≤ M → 0 ≤ A →
      (∀ n : ℕ, ‖c n‖ ≤ M * A ^ n / (n.factorial : ℝ)) →
      ∀ x : 𝕂, iteratedDeriv m (fun y : 𝕂 ↦ ∑' n : ℕ, c n * y ^ n) x =
        ∑' n : ℕ, shiftDerivCoeff^[m] c n * x ^ n := by
  induction m with
  | zero => intro c _ _ _ _ _ x; simp
  | succ k ih =>
    intro c M A hM hA hc x
    have hfun : deriv (fun y : 𝕂 ↦ ∑' n : ℕ, c n * y ^ n) =
        fun y : 𝕂 ↦ ∑' n : ℕ, shiftDerivCoeff c n * y ^ n :=
      funext (deriv_tsum_of_factorial_bound hM hA hc)
    rw [iteratedDeriv_succ', hfun, ih (mul_nonneg hM hA) hA (norm_shiftDerivCoeff_le hA hc) x]
    simp_rw [Function.iterate_succ_apply]

private lemma summable_termwise_iteratedDeriv {𝕂 : Type*} [RCLike 𝕂] {c : ℕ → 𝕂} {M A : ℝ}
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hc : ∀ n : ℕ, ‖c n‖ ≤ M * A ^ n / (n.factorial : ℝ))
    (m : ℕ) (x : 𝕂) :
    Summable (fun n : ℕ ↦ c n * iteratedDeriv m (fun y : 𝕂 ↦ y ^ n) x) := by
  rw [← summable_nat_add_iff m]
  have hsum := (summable_norm_of_factorial_bound (mul_nonneg hM (pow_nonneg hA m)) hA
    (norm_iter_shiftDerivCoeff_le m hM hA hc) x).of_norm
  refine hsum.congr fun n ↦ ?_
  rw [iter_shiftDerivCoeff_eq, iteratedDeriv_pow, Nat.add_sub_cancel]
  ring

private lemma iteratedDeriv_tsum_of_factorial_bound {𝕂 : Type*} [RCLike 𝕂] {c : ℕ → 𝕂} {M A : ℝ}
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hc : ∀ n : ℕ, ‖c n‖ ≤ M * A ^ n / (n.factorial : ℝ))
    (m : ℕ) (x : 𝕂) :
    iteratedDeriv m (fun y : 𝕂 ↦ ∑' n : ℕ, c n * y ^ n) x =
      ∑' n : ℕ, c n * iteratedDeriv m (fun y : 𝕂 ↦ y ^ n) x := by
  rw [iteratedDeriv_tsum_eq_shift m hM hA hc x]
  have hsum := summable_termwise_iteratedDeriv hM hA hc m x
  rw [← hsum.sum_add_tsum_nat_add m]
  have hlow : ∑ n ∈ Finset.range m, c n * iteratedDeriv m (fun y : 𝕂 ↦ y ^ n) x = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      rw [iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hn)]
      simp
  rw [hlow, zero_add]
  refine tsum_congr fun n ↦ ?_
  rw [iter_shiftDerivCoeff_eq, iteratedDeriv_pow, Nat.add_sub_cancel]
  ring

private lemma simplicialDeriv_tsum_of_factorial_bound {𝕂 : Type*} [RCLike 𝕂] {d : ℕ} (hd : 1 ≤ d)
    {c : ℕ → 𝕂} {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ M * A ^ n / (n.factorial : ℝ)) (x : 𝕂) :
    simplicialDeriv d (fun y : 𝕂 ↦ ∑' n : ℕ, c n * y ^ n) x =
      ∑' n : ℕ, c n * (simplicialNumber d n : 𝕂) * x ^ (n - 1) := by
  rw [simplicialDeriv_apply]
  have hterm : ∀ k ∈ Finset.range d,
      (((d - 1).choose k : 𝕂) / ((k + 1).factorial : 𝕂)) * x ^ k *
          iteratedDeriv (k + 1) (fun y : 𝕂 ↦ ∑' n : ℕ, c n * y ^ n) x =
        ∑' n : ℕ, c n * ((((d - 1).choose k : 𝕂) / ((k + 1).factorial : 𝕂)) * x ^ k *
          iteratedDeriv (k + 1) (fun y : 𝕂 ↦ y ^ n) x) := fun k _ ↦ by
    rw [iteratedDeriv_tsum_of_factorial_bound hM hA hc (k + 1) x, ← tsum_mul_left]
    exact tsum_congr fun n ↦ by ring
  rw [Finset.sum_congr rfl hterm, ← Summable.tsum_finsetSum]
  · refine tsum_congr fun n ↦ ?_
    rw [← Finset.mul_sum, ← simplicialDeriv_apply, simplicialDeriv_pow hd n x, mul_assoc]
  · intro k _
    refine ((summable_termwise_iteratedDeriv hM hA hc (k + 1) x).mul_left
      ((((d - 1).choose k : 𝕂) / ((k + 1).factorial : 𝕂)) * x ^ k)).congr fun n ↦ by ring

private lemma scaled_exp_coeff_bound {𝕂 : Type*} [RCLike 𝕂] {d : ℕ} (hd : 1 ≤ d) (a : 𝕂)
    (n : ℕ) :
    ‖a ^ n / (simplitorial d n : 𝕂)‖ ≤ 1 * ‖a‖ ^ n / (n.factorial : ℝ) := by
  rw [norm_div, norm_pow, RCLike.norm_natCast, one_mul]
  exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg a) n)
    (Nat.cast_pos.mpr n.factorial_pos) (Nat.cast_le.mpr (factorial_le_simplitorial hd n))

private lemma simplicialDeriv_scaled_exp_series {𝕂 : Type*} [RCLike 𝕂] {d : ℕ} (hd : 1 ≤ d)
    (a x : 𝕂) :
    simplicialDeriv d (fun y : 𝕂 ↦ ∑' n : ℕ, (a ^ n / (simplitorial d n : 𝕂)) * y ^ n) x =
      a * ∑' n : ℕ, (a ^ n / (simplitorial d n : 𝕂)) * x ^ n := by
  rw [simplicialDeriv_tsum_of_factorial_bound hd zero_le_one (norm_nonneg a)
    (scaled_exp_coeff_bound hd a) x]
  let f : ℕ → 𝕂 :=
    fun n ↦ (a ^ n / (simplitorial d n : 𝕂)) * (simplicialNumber d n : 𝕂) * x ^ (n - 1)
  have hf_succ : ∀ m : ℕ, f (m + 1) = a * ((a ^ m / (simplitorial d m : 𝕂)) * x ^ m) := fun m ↦ by
    dsimp only [f]
    have hsn : (simplicialNumber d (m + 1) : 𝕂) ≠ 0 :=
      Nat.cast_ne_zero.mpr (simplicialNumber_pos (Nat.succ_pos m)).ne'
    have hsm : (simplitorial d m : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d m).ne'
    rw [Nat.add_sub_cancel, pow_succ, simplitorial_succ, Nat.cast_mul]
    field_simp [hsn, hsm]
  have hf0 : f 0 = 0 := by simp [f, simplicialNumber_zero_right hd]
  have hsum_rhs : Summable (fun m : ℕ ↦ a * ((a ^ m / (simplitorial d m : 𝕂)) * x ^ m)) :=
    (summable_norm_of_factorial_bound zero_le_one (norm_nonneg a)
      (scaled_exp_coeff_bound hd a) x).of_norm.mul_left a
  have hsum_f : Summable f := by
    rw [← summable_nat_add_iff 1]
    exact hsum_rhs.congr fun m ↦ (hf_succ m).symm
  change ∑' n : ℕ, f n = _
  rw [← hsum_f.sum_add_tsum_nat_add 1, Finset.sum_range_one, hf0, zero_add, ← tsum_mul_left]
  exact tsum_congr hf_succ

/-- Simplicial $d$-polytopic eigenfunction rule for `realSimplicialExp` ($d \ge 1$):
$\mathrm{D}_{\mathrm{S}_d}(y \mapsto \exp_d(a y))(x) = a \exp_d(a x)$. -/
theorem simplicialDeriv_realSimplicialExp_mul {d : ℕ} (hd : 1 ≤ d) (a x : ℝ) :
    simplicialDeriv d (fun y : ℝ ↦ realSimplicialExp d (a * y)) x =
      a * realSimplicialExp d (a * x) := by
  have hfun : (fun y : ℝ ↦ realSimplicialExp d (a * y)) =
      fun y : ℝ ↦ ∑' n : ℕ, (a ^ n / (simplitorial d n : ℝ)) * y ^ n := by
    funext y; rw [realSimplicialExp_def]
    exact tsum_congr fun n ↦ by rw [mul_pow, div_mul_eq_mul_div]
  rw [hfun, simplicialDeriv_scaled_exp_series hd a x, ← congrFun hfun x]

/-- Right-multiplied simplicial $d$-polytopic eigenfunction rule on $\mathbb{R}$ ($d \ge 1$):
$\mathrm{D}_{\mathrm{S}_d}(y \mapsto \exp_d(y t))(x) = t \exp_d(x t)$. -/
theorem simplicialDeriv_realSimplicialExp_mul_right {d : ℕ} (hd : 1 ≤ d) (t x : ℝ) :
    simplicialDeriv d (fun y : ℝ ↦ realSimplicialExp d (y * t)) x =
      t * realSimplicialExp d (x * t) := by
  have hfun : (fun y : ℝ ↦ realSimplicialExp d (y * t)) =
      fun y : ℝ ↦ realSimplicialExp d (t * y) := funext fun y ↦ by rw [mul_comm]
  rw [hfun, mul_comm x t]
  exact simplicialDeriv_realSimplicialExp_mul hd t x

/-- Simplicial $d$-polytopic eigenfunction rule for `complexSimplicialExp` ($d \ge 1$):
$\mathrm{D}_{\mathrm{S}_d}(w \mapsto \exp_d(a w))(z) = a \exp_d(a z)$. -/
theorem simplicialDeriv_complexSimplicialExp_mul {d : ℕ} (hd : 1 ≤ d) (a z : ℂ) :
    simplicialDeriv d (fun w : ℂ ↦ complexSimplicialExp d (a * w)) z =
      a * complexSimplicialExp d (a * z) := by
  have hfun : (fun w : ℂ ↦ complexSimplicialExp d (a * w)) =
      fun w : ℂ ↦ ∑' n : ℕ, (a ^ n / (simplitorial d n : ℂ)) * w ^ n := by
    funext w; rw [complexSimplicialExp_def]
    exact tsum_congr fun n ↦ by rw [mul_pow, div_mul_eq_mul_div]
  rw [hfun, simplicialDeriv_scaled_exp_series hd a z, ← congrFun hfun z]

/-- Right-multiplied simplicial $d$-polytopic eigenfunction rule on $\mathbb{C}$ ($d \ge 1$):
$\mathrm{D}_{\mathrm{S}_d}(w \mapsto \exp_d(w t))(z) = t \exp_d(z t)$. -/
theorem simplicialDeriv_complexSimplicialExp_mul_right {d : ℕ} (hd : 1 ≤ d) (t z : ℂ) :
    simplicialDeriv d (fun w : ℂ ↦ complexSimplicialExp d (w * t)) z =
      t * complexSimplicialExp d (z * t) := by
  have hfun : (fun w : ℂ ↦ complexSimplicialExp d (w * t)) =
      fun w : ℂ ↦ complexSimplicialExp d (t * w) := funext fun w ↦ by rw [mul_comm]
  rw [hfun, mul_comm z t]
  exact simplicialDeriv_complexSimplicialExp_mul hd t z

/-- For $d \ge 1$, `realSimplicialExp d` is a unit-eigenvalue eigenfunction of
$\mathrm{D}_{\mathrm{S}_d}$: $\mathrm{D}_{\mathrm{S}_d}(\exp_d)(x) = \exp_d(x)$. -/
theorem simplicialDeriv_realSimplicialExp {d : ℕ} (hd : 1 ≤ d) (x : ℝ) :
    simplicialDeriv d (realSimplicialExp d) x = realSimplicialExp d x := by
  simpa using simplicialDeriv_realSimplicialExp_mul hd 1 x

/-- For $d \ge 1$, `complexSimplicialExp d` is a unit-eigenvalue eigenfunction of
$\mathrm{D}_{\mathrm{S}_d}$: $\mathrm{D}_{\mathrm{S}_d}(\exp_d)(z) = \exp_d(z)$. -/
theorem simplicialDeriv_complexSimplicialExp {d : ℕ} (hd : 1 ≤ d) (z : ℂ) :
    simplicialDeriv d (complexSimplicialExp d) z = complexSimplicialExp d z := by
  simpa using simplicialDeriv_complexSimplicialExp_mul hd 1 z

/-- Order-$d$ differential equation satisfied by `realSimplicialExp d` ($d \ge 1$):
$\sum_{k=0}^{d-1} \binom{d - 1}{k} \frac{1}{(k + 1)!} x^k \exp_d^{(k + 1)}(x) = \exp_d(x)$. -/
theorem realSimplicialExp_ode {d : ℕ} (hd : 1 ≤ d) (x : ℝ) :
    (∑ k ∈ Finset.range d,
      (((d - 1).choose k : ℝ) / ((k + 1).factorial : ℝ)) * x ^ k *
        iteratedDeriv (k + 1) (realSimplicialExp d) x) =
      realSimplicialExp d x := by
  rw [← simplicialDeriv_apply]
  exact simplicialDeriv_realSimplicialExp hd x

/-- Order-$d$ differential equation satisfied by `complexSimplicialExp d` ($d \ge 1$):
$\sum_{k=0}^{d-1} \binom{d - 1}{k} \frac{1}{(k + 1)!} z^k \exp_d^{(k + 1)}(z) = \exp_d(z)$. -/
theorem complexSimplicialExp_ode {d : ℕ} (hd : 1 ≤ d) (z : ℂ) :
    (∑ k ∈ Finset.range d,
      (((d - 1).choose k : ℂ) / ((k + 1).factorial : ℂ)) * z ^ k *
        iteratedDeriv (k + 1) (complexSimplicialExp d) z) =
      complexSimplicialExp d z := by
  rw [← simplicialDeriv_apply]
  exact simplicialDeriv_complexSimplicialExp hd z

/-- Triangular initial-value problem ($d = 2$): `realSimplicialExp 2` satisfies
$\mathrm{D}_{\mathrm{S}_2} y = y$ everywhere on $\mathbb{R}$ and $y(0) = 1$. -/
theorem realSimplicialExp_two_ivp :
    (∀ x : ℝ, simplicialDeriv 2 (realSimplicialExp 2) x = realSimplicialExp 2 x) ∧
      realSimplicialExp 2 0 = 1 :=
  ⟨simplicialDeriv_realSimplicialExp (by omega : 1 ≤ 2), realSimplicialExp_zero 2⟩

/-- Iterated eigenfunction identity on $\mathbb{R}$ ($d \ge 1$):
$\mathrm{D}_{\mathrm{S}_d}^m(y \mapsto \exp_d(y t))(x) = t^m \exp_d(x t)$. -/
theorem iterSimplicialDeriv_realSimplicialExp_mul_right {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (t x : ℝ) :
    iterSimplicialDeriv d m (fun y : ℝ ↦ realSimplicialExp d (y * t)) x =
      t ^ m * realSimplicialExp d (x * t) := by
  induction m generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iterSimplicialDeriv_succ, _root_.funext ih, simplicialDeriv_const_mul,
      simplicialDeriv_realSimplicialExp_mul_right hd t x, pow_succ]
    ring

/-- Iterated eigenfunction identity on $\mathbb{C}$ ($d \ge 1$):
$\mathrm{D}_{\mathrm{S}_d}^m(w \mapsto \exp_d(w t))(z) = t^m \exp_d(z t)$. -/
theorem iterSimplicialDeriv_complexSimplicialExp_mul_right {d : ℕ} (hd : 1 ≤ d) (m : ℕ)
    (t z : ℂ) :
    iterSimplicialDeriv d m (fun w : ℂ ↦ complexSimplicialExp d (w * t)) z =
      t ^ m * complexSimplicialExp d (z * t) := by
  induction m generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iterSimplicialDeriv_succ, _root_.funext ih, simplicialDeriv_const_mul,
      simplicialDeriv_complexSimplicialExp_mul_right hd t z, pow_succ]
    ring

/-! ### 2. Formal power series Jordan expansion over positive-integer tuples -/

private lemma coeff_pow_eq_zero_of_constantCoeff_zero {R : Type*} [CommSemiring R]
    {h : PowerSeries R} (h0 : PowerSeries.constantCoeff h = 0) :
    ∀ {r m : ℕ}, m < r → PowerSeries.coeff m (h ^ r) = 0 := by
  intro r
  induction r with
  | zero => intro m hm; exact absurd hm (Nat.not_lt_zero m)
  | succ k ih =>
    intro m hm
    rw [pow_succ', PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_eq : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
    rcases Nat.eq_zero_or_pos p.1 with hp1 | hp1
    · rw [hp1, PowerSeries.coeff_zero_eq_constantCoeff, h0, zero_mul]
    · rw [ih (by omega : p.2 < k), mul_zero]

private lemma coeff_pow_eq_sum_piFinset {R : Type*} [CommSemiring R] {h : PowerSeries R}
    (h0 : PowerSeries.constantCoeff h = 0) (i : ℕ) :
    ∀ n : ℕ,
      PowerSeries.coeff n (h ^ i) =
        ∑ k ∈ (Fintype.piFinset fun _ : Fin i ↦ Finset.Icc 1 n) with ∑ j : Fin i, k j = n,
          ∏ j : Fin i, PowerSeries.coeff (k j) h := by
  induction i with
  | zero =>
    intro n
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs with hn
    · subst hn
      have huniq :
          ((Fintype.piFinset fun _ : Fin 0 ↦ Finset.Icc 1 0).filter
            fun k : Fin 0 → ℕ ↦ ∑ j : Fin 0, k j = 0) = {Fin.elim0} := by
        ext k; simp [Subsingleton.elim k Fin.elim0, Subsingleton.elim default Fin.elim0]
      rw [huniq, Finset.sum_singleton, Fin.prod_univ_zero]
    · have hemp :
          ((Fintype.piFinset fun _ : Fin 0 ↦ Finset.Icc 1 n).filter
            fun k : Fin 0 → ℕ ↦ ∑ j : Fin 0, k j = n) = ∅ := by
        ext k; simp [Ne.symm hn]
      rw [hemp, Finset.sum_empty]
  | succ r ih =>
    intro n
    rw [pow_succ', PowerSeries.coeff_mul]
    have hsplit :
        ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 h * PowerSeries.coeff p.2 (h ^ r) =
          ∑ a ∈ Finset.Icc 1 n, PowerSeries.coeff a h * PowerSeries.coeff (n - a) (h ^ r) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp [PowerSeries.coeff_zero_eq_constantCoeff, h0]
      · have hset : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hset, Finset.sum_insert (by simp), PowerSeries.coeff_zero_eq_constantCoeff, h0,
          zero_mul, zero_add]
    rw [hsplit]
    simp_rw [ih, Finset.mul_sum]
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_bij
      (fun (k : Fin (r + 1) → ℕ) _ ↦ ⟨k 0, fun j : Fin r ↦ k j.succ⟩)
      (fun k hk ↦ ?_)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
      (fun ⟨a, tail⟩ hmem ↦ ?_)
      (fun k _ ↦ ?_)
    · simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hk
      obtain ⟨hk_mem, hk_sum⟩ := hk
      have hk0 : 1 ≤ k 0 ∧ k 0 ≤ n := hk_mem 0
      have htail_sum : ∑ j : Fin r, k j.succ = n - k 0 := by
        have hcons := Fin.sum_univ_succ k
        omega
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨hk0, ⟨fun j ↦ ⟨(hk_mem j.succ).1, ?_⟩, htail_sum⟩⟩
      have hj_le : k j.succ ≤ ∑ i : Fin r, k i.succ :=
        Finset.single_le_sum (fun i _ ↦ Nat.zero_le (k i.succ)) (Finset.mem_univ j)
      omega
    · simp only [Sigma.mk.inj_iff] at heq
      obtain ⟨h0_eq, htail_eq⟩ := heq
      have htail_eq' : (fun j : Fin r ↦ k₁ j.succ) = fun j : Fin r ↦ k₂ j.succ :=
        eq_of_heq htail_eq
      funext j
      refine Fin.cases h0_eq (fun i ↦ congrFun htail_eq' i) j
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Fintype.mem_piFinset] at hmem
      obtain ⟨⟨ha1, han⟩, ⟨htail_mem, htail_sum⟩⟩ := hmem
      refine ⟨Fin.cons a tail, ?_, ?_⟩
      · simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
        refine ⟨fun j ↦ Fin.cases ⟨ha1, han⟩
          (fun i ↦ ⟨(htail_mem i).1, (htail_mem i).2.trans (Nat.sub_le n a)⟩) j, ?_⟩
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
      · simp
    · simp [Fin.prod_univ_succ]

/-- Jordan geometric-series coefficient identity for the inverse of a unit-constant formal power
series $g \in \mathbb{Q}\llbracket X \rrbracket$:
$[X^n](g^{-1}) = \delta_{n, 0} + \sum_{i=1}^{n} \sum_{k_1 + \cdots + k_i = n,\, k_j \ge 1}
(-1)^i \prod_{j=1}^{i} [X^{k_j}](g)$. -/
theorem coeff_inv_eq_one_add_sum_tuple {g : PowerSeries ℚ} (hg : PowerSeries.constantCoeff g = 1)
    (n : ℕ) :
    PowerSeries.coeff n g⁻¹ =
      (if n = 0 then 1 else 0) +
        ∑ i ∈ Finset.Icc 1 n,
          ∑ k ∈ (Fintype.piFinset fun _ : Fin i ↦ Finset.Icc 1 n) with ∑ j : Fin i, k j = n,
            (-1 : ℚ) ^ i * ∏ j : Fin i, PowerSeries.coeff (k j) g := by
  let h : PowerSeries ℚ := g - 1
  have hh0 : PowerSeries.constantCoeff h = 0 := by simp [h, hg]
  have hgeom : ∀ m : ℕ,
      (1 + h) * (∑ i ∈ Finset.range (m + 1), (-h) ^ i) = 1 - (-h) ^ (m + 1) := fun m ↦ by
    induction m with
    | zero => simp
    | succ r ihr =>
      rw [Finset.sum_range_succ, mul_add, ihr, pow_succ]
      ring
  have hg_eq : 1 + h = g := by simp [h]
  have hg_ne : PowerSeries.constantCoeff g ≠ 0 := by rw [hg]; exact one_ne_zero
  have htele : g⁻¹ - g⁻¹ * (-h) ^ (n + 1) = ∑ i ∈ Finset.range (n + 1), (-h) ^ i := by
    calc g⁻¹ - g⁻¹ * (-h) ^ (n + 1)
        = g⁻¹ * (1 - (-h) ^ (n + 1)) := by ring
      _ = g⁻¹ * (g * ∑ i ∈ Finset.range (n + 1), (-h) ^ i) := by rw [← hg_eq, hgeom n]
      _ = (g⁻¹ * g) * ∑ i ∈ Finset.range (n + 1), (-h) ^ i := by ring
      _ = ∑ i ∈ Finset.range (n + 1), (-h) ^ i := by
          rw [PowerSeries.inv_mul_cancel g hg_ne, one_mul]
  have hneg0 : PowerSeries.constantCoeff (-h) = 0 := by simp [hh0]
  have hrem : PowerSeries.coeff n (g⁻¹ * (-h) ^ (n + 1)) = 0 := by
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp2 : p.2 < n + 1 := by have := Finset.mem_antidiagonal.mp hp; omega
    rw [coeff_pow_eq_zero_of_constantCoeff_zero hneg0 hp2, mul_zero]
  have hcoeff := congrArg (PowerSeries.coeff n) htele
  rw [map_sub, hrem, sub_zero, map_sum] at hcoeff
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hcoeff, hrange, Finset.sum_insert (by simp), pow_zero, PowerSeries.coeff_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hneg_pow : (-h) ^ i = (-1 : PowerSeries ℚ) ^ i * h ^ i := by
    rw [show (-h : PowerSeries ℚ) = (-1) * h by ring, mul_pow]
  have hneg_one : (-1 : PowerSeries ℚ) ^ i = PowerSeries.C ((-1 : ℚ) ^ i) := by
    rw [show (-1 : PowerSeries ℚ) = PowerSeries.C (-1 : ℚ) by simp, ← map_pow]
  rw [hneg_pow, hneg_one, PowerSeries.coeff_C_mul, coeff_pow_eq_sum_piFinset hh0 i n,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  congr 1
  have hk_mem := (Finset.mem_filter.mp hk).1
  rw [Fintype.mem_piFinset] at hk_mem
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hj1 : k j ≠ 0 := by have := (Finset.mem_Icc.mp (hk_mem j)).1; omega
  simp [h, PowerSeries.coeff_one, hj1]

/-- For $n \ge 1$, the constant term vanishes and Jordan's inverse coefficient formula reduces to
the nonempty outer sum $\sum_{i=1}^{n} \sum_{k_1 + \cdots + k_i = n,\, k_j \ge 1}$. -/
theorem coeff_inv_eq_sum_tuple_of_pos {g : PowerSeries ℚ} (hg : PowerSeries.constantCoeff g = 1)
    {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n g⁻¹ =
      ∑ i ∈ Finset.Icc 1 n,
        ∑ k ∈ (Fintype.piFinset fun _ : Fin i ↦ Finset.Icc 1 n) with ∑ j : Fin i, k j = n,
          (-1 : ℚ) ^ i * ∏ j : Fin i, PowerSeries.coeff (k j) g := by
  rw [coeff_inv_eq_one_add_sum_tuple hg n, ite_eq_right (by omega), zero_add]

/-! ### 3. $\mathrm{S}_d$-Hypergeometric Bernoulli generating series -/

/-- Formal power series
${}_1\sigma_1^d(1; m + 1; X) = \sum_{k=0}^{\infty} \frac{X^k}{(m + 1)_{d, k}}$ over a
commutative $\mathbb{Q}$-algebra $R$. -/
@[expose] noncomputable def simplicialHypergeomOneSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (d m : ℕ) : PowerSeries R :=
  PowerSeries.mk fun k ↦ algebraMap ℚ R ((simplicialPochhammer d ((m : ℚ) + 1) k)⁻¹)

/-- Definitional unfolding of `simplicialHypergeomOneSeries`. -/
theorem simplicialHypergeomOneSeries_def {R : Type*} [CommRing R] [Algebra ℚ R] (d m : ℕ) :
    (simplicialHypergeomOneSeries d m : PowerSeries R) =
      PowerSeries.mk fun k ↦ algebraMap ℚ R ((simplicialPochhammer d ((m : ℚ) + 1) k)⁻¹) := rfl

@[simp, grind =]
theorem coeff_simplicialHypergeomOneSeries {R : Type*} [CommRing R] [Algebra ℚ R] (d m k : ℕ) :
    PowerSeries.coeff k (simplicialHypergeomOneSeries d m : PowerSeries R) =
      algebraMap ℚ R ((simplicialPochhammer d ((m : ℚ) + 1) k)⁻¹) :=
  PowerSeries.coeff_mk _ _

@[simp, grind =]
theorem constantCoeff_simplicialHypergeomOneSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (d m : ℕ) :
    PowerSeries.constantCoeff (simplicialHypergeomOneSeries d m : PowerSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_simplicialHypergeomOneSeries,
    simplicialPochhammer_zero, inv_one, map_one]

/-- Exponential generating formal power series
$\sum_{n=0}^{\infty} B_{d, n}(m) \frac{X^n}{\langle n \rangle_d!} =
\frac{1}{{}_1\sigma_1^d(1; m + 1; X)}$ over a commutative $\mathbb{Q}$-algebra $R$. -/
@[expose] noncomputable def hypergeomBernoulliNumSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (d m : ℕ) : PowerSeries R :=
  PowerSeries.map (algebraMap ℚ R) ((simplicialHypergeomOneSeries d m : PowerSeries ℚ)⁻¹)

/-- Definitional unfolding of `hypergeomBernoulliNumSeries`. -/
theorem hypergeomBernoulliNumSeries_def {R : Type*} [CommRing R] [Algebra ℚ R] (d m : ℕ) :
    (hypergeomBernoulliNumSeries d m : PowerSeries R) =
      PowerSeries.map (algebraMap ℚ R) ((simplicialHypergeomOneSeries d m : PowerSeries ℚ)⁻¹) :=
  rfl

/-- Formal power series identity
${}_1\sigma_1^d(1; m + 1; X) \cdot \sum_{n=0}^{\infty} B_{d, n}(m) \frac{X^n}{\langle n \rangle_d!}
= 1$ in $R\llbracket X \rrbracket$. -/
theorem simplicialHypergeomOneSeries_mul_hypergeomBernoulliNumSeries {R : Type*} [CommRing R]
    [Algebra ℚ R] (d m : ℕ) :
    (simplicialHypergeomOneSeries d m : PowerSeries R) * hypergeomBernoulliNumSeries d m = 1 := by
  have hmap : (simplicialHypergeomOneSeries d m : PowerSeries R) =
      PowerSeries.map (algebraMap ℚ R) (simplicialHypergeomOneSeries d m : PowerSeries ℚ) := by
    ext k; simp
  have hne : PowerSeries.constantCoeff (simplicialHypergeomOneSeries d m : PowerSeries ℚ) ≠ 0 := by
    simp
  rw [hmap, hypergeomBernoulliNumSeries_def, ← map_mul,
    PowerSeries.mul_inv_cancel _ hne, map_one]

/-- The simplicial $d$-polytopic hypergeometric Bernoulli number $B_{d, n}(m) \in \mathbb{Q}$,
defined as $\langle n \rangle_d!$ times the $X^n$-coefficient of
${}_1\sigma_1^d(1; m + 1; X)^{-1}$. -/
@[expose] noncomputable def hypergeomBernoulliNum (d m n : ℕ) : ℚ :=
  (simplitorial d n : ℚ) * PowerSeries.coeff n (hypergeomBernoulliNumSeries d m : PowerSeries ℚ)

/-- Definitional unfolding of `hypergeomBernoulliNum`. -/
theorem hypergeomBernoulliNum_def (d m n : ℕ) :
    hypergeomBernoulliNum d m n =
      (simplitorial d n : ℚ) *
        PowerSeries.coeff n (hypergeomBernoulliNumSeries d m : PowerSeries ℚ) := rfl

@[simp, grind =]
theorem coeff_hypergeomBernoulliNumSeries {R : Type*} [CommRing R] [Algebra ℚ R] (d m n : ℕ) :
    PowerSeries.coeff n (hypergeomBernoulliNumSeries d m : PowerSeries R) =
      algebraMap ℚ R (hypergeomBernoulliNum d m n / (simplitorial d n : ℚ)) := by
  have hsn : (simplitorial d n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d n).ne'
  rw [hypergeomBernoulliNum_def, mul_div_cancel_left₀ _ hsn,
    hypergeomBernoulliNumSeries_def, PowerSeries.coeff_map]
  rfl

@[simp, grind =]
theorem hypergeomBernoulliNum_zero (d m : ℕ) : hypergeomBernoulliNum d m 0 = 1 := by
  rw [hypergeomBernoulliNum_def, simplitorial_zero, Nat.cast_one, one_mul,
    hypergeomBernoulliNumSeries_def, Algebra.algebraMap_self, PowerSeries.map_id, id_eq,
    PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_inv,
    constantCoeff_simplicialHypergeomOneSeries, inv_one]

/-- Exponential generating formal power series
$\frac{\exp_d(x X)}{{}_1\sigma_1^d(1; m + 1; X)}$ of the $\mathrm{S}_d$-hypergeometric Bernoulli
polynomials evaluated at $x \in R$. -/
@[expose] noncomputable def hypergeomBernoulliPolySeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (d m : ℕ) (x : R) : PowerSeries R :=
  hypergeomBernoulliNumSeries d m * PowerSeries.rescale x (simplicialExpSeries d)

/-- Definitional unfolding of `hypergeomBernoulliPolySeries`. -/
theorem hypergeomBernoulliPolySeries_def {R : Type*} [CommRing R] [Algebra ℚ R]
    (d m : ℕ) (x : R) :
    hypergeomBernoulliPolySeries d m x =
      hypergeomBernoulliNumSeries d m * PowerSeries.rescale x (simplicialExpSeries d) := rfl

/-- Formal power series generating relation
${}_1\sigma_1^d(1; m + 1; X) \cdot \sum_{n=0}^{\infty} B_{d, n}(m; x)
\frac{X^n}{\langle n \rangle_d!} = \exp_d(x X)$. -/
theorem simplicialHypergeomOneSeries_mul_hypergeomBernoulliPolySeries {R : Type*} [CommRing R]
    [Algebra ℚ R] (d m : ℕ) (x : R) :
    (simplicialHypergeomOneSeries d m : PowerSeries R) * hypergeomBernoulliPolySeries d m x =
      PowerSeries.rescale x (simplicialExpSeries d) := by
  rw [hypergeomBernoulliPolySeries_def, ← mul_assoc,
    simplicialHypergeomOneSeries_mul_hypergeomBernoulliNumSeries, one_mul]

/-- The simplicial $d$-polytopic hypergeometric Bernoulli polynomial
$B_{d, n}(m; X) \in \mathbb{Q}[X]$, extracted from the generating series
$\frac{\exp_d(X \cdot T)}{{}_1\sigma_1^d(1; m + 1; T)} \in \mathbb{Q}[X]\llbracket T \rrbracket$. -/
@[expose] noncomputable def hypergeomBernoulliPoly (d m n : ℕ) : ℚ[X] :=
  C (simplitorial d n : ℚ) *
    PowerSeries.coeff n (hypergeomBernoulliPolySeries d m (X : ℚ[X]))

/-- Definitional unfolding of `hypergeomBernoulliPoly`. -/
theorem hypergeomBernoulliPoly_def (d m n : ℕ) :
    hypergeomBernoulliPoly d m n =
      C (simplitorial d n : ℚ) *
        PowerSeries.coeff n (hypergeomBernoulliPolySeries d m (X : ℚ[X])) := rfl

/-- Evaluation $B_{d, n}(m; x) \in R$ of the $\mathrm{S}_d$-hypergeometric Bernoulli polynomial in
any commutative $\mathbb{Q}$-algebra $R$, extracted directly from
`hypergeomBernoulliPolySeries d m x`. -/
@[expose] noncomputable def hypergeomBernoulliPolyEval {R : Type*} [CommRing R] [Algebra ℚ R]
    (d m n : ℕ) (x : R) : R :=
  (simplitorial d n : R) * PowerSeries.coeff n (hypergeomBernoulliPolySeries d m x)

/-- Definitional unfolding of `hypergeomBernoulliPolyEval`. -/
theorem hypergeomBernoulliPolyEval_def {R : Type*} [CommRing R] [Algebra ℚ R]
    (d m n : ℕ) (x : R) :
    hypergeomBernoulliPolyEval d m n x =
      (simplitorial d n : R) * PowerSeries.coeff n (hypergeomBernoulliPolySeries d m x) := rfl

/-- Cauchy-product expansion of `hypergeomBernoulliPolyEval`:
$B_{d, n}(m; x) = \sum_{k=0}^{n} \genfrac{\langle}{\rangle}{0pt}{}{n}{k}_d B_{d, k}(m) x^{n-k}$.
-/
theorem hypergeomBernoulliPolyEval_eq_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    (d m n : ℕ) (x : R) :
    hypergeomBernoulliPolyEval d m n x =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R (hoggattBinom d n k * hypergeomBernoulliNum d m k) * x ^ (n - k) := by
  rw [hypergeomBernoulliPolyEval_def, hypergeomBernoulliPolySeries_def, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l ↦ PowerSeries.coeff k (hypergeomBernoulliNumSeries d m) *
        PowerSeries.coeff l (PowerSeries.rescale x (simplicialExpSeries d))),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsn : (simplitorial d n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d n).ne'
  have hsk : (simplitorial d k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d k).ne'
  have hsnk : (simplitorial d (n - k) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (simplitorial_pos d (n - k)).ne'
  rw [coeff_hypergeomBernoulliNumSeries, PowerSeries.coeff_rescale, coeff_simplicialExpSeries]
  have hrat : (simplitorial d n : ℚ) *
      (hypergeomBernoulliNum d m k / (simplitorial d k : ℚ)) *
      ((simplitorial d (n - k) : ℚ)⁻¹) =
      hoggattBinom d n k * hypergeomBernoulliNum d m k := by
    rw [hoggattBinom_of_le hkn]
    field_simp [hsn, hsk, hsnk]
  have hsn_map : (simplitorial d n : R) = algebraMap ℚ R (simplitorial d n : ℚ) := by simp
  rw [hsn_map]
  calc algebraMap ℚ R (simplitorial d n : ℚ) *
        (algebraMap ℚ R (hypergeomBernoulliNum d m k / (simplitorial d k : ℚ)) *
          (x ^ (n - k) * algebraMap ℚ R ((simplitorial d (n - k) : ℚ)⁻¹)))
      = algebraMap ℚ R ((simplitorial d n : ℚ) *
          (hypergeomBernoulliNum d m k / (simplitorial d k : ℚ)) *
          ((simplitorial d (n - k) : ℚ)⁻¹)) * x ^ (n - k) := by
          rw [map_mul, map_mul]; ring
    _ = algebraMap ℚ R (hoggattBinom d n k * hypergeomBernoulliNum d m k) * x ^ (n - k) := by
          rw [hrat]

/-- Monomial expansion of `hypergeomBernoulliPoly`:
$B_{d, n}(m; X) = \sum_{k=0}^{n} \genfrac{\langle}{\rangle}{0pt}{}{n}{k}_d B_{d, k}(m) X^{n-k}$.
-/
theorem hypergeomBernoulliPoly_eq_sum (d m n : ℕ) :
    hypergeomBernoulliPoly d m n =
      ∑ k ∈ Finset.range (n + 1),
        C (hoggattBinom d n k * hypergeomBernoulliNum d m k) * X ^ (n - k) := by
  simpa [hypergeomBernoulliPoly_def, hypergeomBernoulliPolyEval_def] using
    hypergeomBernoulliPolyEval_eq_sum d m n (X : ℚ[X])

/-- Evaluating `hypergeomBernoulliPoly d m n` via `Polynomial.aeval` in any commutative
$\mathbb{Q}$-algebra $R$ coincides with `hypergeomBernoulliPolyEval d m n x`. -/
@[simp, grind =]
theorem aeval_hypergeomBernoulliPoly {R : Type*} [CommRing R] [Algebra ℚ R] (d m n : ℕ) (x : R) :
    Polynomial.aeval x (hypergeomBernoulliPoly d m n) = hypergeomBernoulliPolyEval d m n x := by
  rw [hypergeomBernoulliPoly_eq_sum, hypergeomBernoulliPolyEval_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

@[simp, grind =]
theorem eval_hypergeomBernoulliPoly (d m n : ℕ) (x : ℚ) :
    (hypergeomBernoulliPoly d m n).eval x = hypergeomBernoulliPolyEval d m n x := by
  rw [← Polynomial.coe_aeval_eq_eval]
  exact aeval_hypergeomBernoulliPoly d m n x

@[simp, grind =]
theorem coeff_hypergeomBernoulliPolySeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (d m n : ℕ) (x : R) :
    PowerSeries.coeff n (hypergeomBernoulliPolySeries d m x) =
      hypergeomBernoulliPolyEval d m n x * algebraMap ℚ R ((simplitorial d n : ℚ)⁻¹) := by
  have hsn : (simplitorial d n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d n).ne'
  have hunit : (simplitorial d n : R) * algebraMap ℚ R ((simplitorial d n : ℚ)⁻¹) = 1 := by
    rw [show (simplitorial d n : R) = algebraMap ℚ R (simplitorial d n : ℚ) by simp,
      ← map_mul, mul_inv_cancel₀ hsn, map_one]
  rw [hypergeomBernoulliPolyEval_def, mul_right_comm, hunit, one_mul]

/-- Evaluating $B_{d, n}(m; x)$ at $x = 0$ recovers $B_{d, n}(m)$. -/
@[simp, grind =]
theorem hypergeomBernoulliPolyEval_zero_right {R : Type*} [CommRing R] [Algebra ℚ R] (d m n : ℕ) :
    hypergeomBernoulliPolyEval d m n (0 : R) = algebraMap ℚ R (hypergeomBernoulliNum d m n) := by
  rw [hypergeomBernoulliPolyEval_eq_sum, Finset.sum_range_succ]
  have hlow : ∑ k ∈ Finset.range n,
      algebraMap ℚ R (hoggattBinom d n k * hypergeomBernoulliNum d m k) * (0 : R) ^ (n - k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [zero_pow (by have := Finset.mem_range.mp hk; omega), mul_zero]
  rw [hlow, zero_add, Nat.sub_self, pow_zero, mul_one, hoggattBinom_self, one_mul]

@[simp, grind =]
theorem hypergeomBernoulliPolyEval_zero_index {R : Type*} [CommRing R] [Algebra ℚ R]
    (d m : ℕ) (x : R) : hypergeomBernoulliPolyEval d m 0 x = 1 := by
  simp [hypergeomBernoulliPolyEval_eq_sum]

/-- Naturality of `hypergeomBernoulliPolyEval` under $\mathbb{Q}$-algebra homomorphisms. -/
theorem map_hypergeomBernoulliPolyEval {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S]
    [Algebra ℚ S] (f : R →+* S) (d m n : ℕ) (x : R) :
    f (hypergeomBernoulliPolyEval d m n x) = hypergeomBernoulliPolyEval d m n (f x) := by
  simp [hypergeomBernoulliPolyEval_eq_sum, f.map_rat_algebraMap]

/-- Deformed umbral evaluation $B_{d, n}(m; x \oplus_d y)$, extracted from the generating series
$\frac{\exp_d(x X) \exp_d(y X)}{{}_1\sigma_1^d(1; m + 1; X)} =
\frac{1}{{}_1\sigma_1^d(1; m + 1; X)} \sum_{j=0}^{\infty} (x \oplus_d y)^{(j)}
\frac{X^j}{\langle j \rangle_d!}$. -/
@[expose] noncomputable def hypergeomBernoulliOplus {R : Type*} [CommRing R] [Algebra ℚ R]
    (d m n : ℕ) (x y : R) : R :=
  (simplitorial d n : R) *
    PowerSeries.coeff n
      (hypergeomBernoulliNumSeries d m *
        (PowerSeries.rescale x (simplicialExpSeries d) *
          PowerSeries.rescale y (simplicialExpSeries d)))

/-- Definitional unfolding of `hypergeomBernoulliOplus`. -/
theorem hypergeomBernoulliOplus_def {R : Type*} [CommRing R] [Algebra ℚ R]
    (d m n : ℕ) (x y : R) :
    hypergeomBernoulliOplus d m n x y =
      (simplitorial d n : R) *
        PowerSeries.coeff n
          (hypergeomBernoulliNumSeries d m *
            (PowerSeries.rescale x (simplicialExpSeries d) *
              PowerSeries.rescale y (simplicialExpSeries d))) := rfl

/-- Umbral bivariate-Hoggatt expansion of `hypergeomBernoulliOplus`:
$B_{d, n}(m; x \oplus_d y) =
\sum_{k=0}^{n} \genfrac{\langle}{\rangle}{0pt}{}{n}{k}_d B_{d, k}(m) (x \oplus_d y)^{(n - k)}$. -/
theorem hypergeomBernoulliOplus_eq_sum_bivariateHoggattPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (d m n : ℕ) (x y : R) :
    hypergeomBernoulliOplus d m n x y =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R (hoggattBinom d n k * hypergeomBernoulliNum d m k) *
          bivariateHoggattPoly d (n - k) x y := by
  rw [hypergeomBernoulliOplus_def, simplicialExpSeries_rescale_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l ↦ PowerSeries.coeff k (hypergeomBernoulliNumSeries d m) *
        PowerSeries.coeff l (PowerSeries.mk fun j ↦
          bivariateHoggattPoly d j x y * algebraMap ℚ R ((simplitorial d j : ℚ)⁻¹))),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsn : (simplitorial d n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d n).ne'
  have hsk : (simplitorial d k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d k).ne'
  have hsnk : (simplitorial d (n - k) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (simplitorial_pos d (n - k)).ne'
  rw [coeff_hypergeomBernoulliNumSeries, PowerSeries.coeff_mk]
  have hrat : (simplitorial d n : ℚ) *
      (hypergeomBernoulliNum d m k / (simplitorial d k : ℚ)) *
      ((simplitorial d (n - k) : ℚ)⁻¹) =
      hoggattBinom d n k * hypergeomBernoulliNum d m k := by
    rw [hoggattBinom_of_le hkn]; field_simp [hsn, hsk, hsnk]
  rw [show (simplitorial d n : R) = algebraMap ℚ R (simplitorial d n : ℚ) by simp]
  calc algebraMap ℚ R (simplitorial d n : ℚ) *
        (algebraMap ℚ R (hypergeomBernoulliNum d m k / (simplitorial d k : ℚ)) *
          (bivariateHoggattPoly d (n - k) x y * algebraMap ℚ R ((simplitorial d (n - k) : ℚ)⁻¹)))
      = algebraMap ℚ R ((simplitorial d n : ℚ) *
          (hypergeomBernoulliNum d m k / (simplitorial d k : ℚ)) *
          ((simplitorial d (n - k) : ℚ)⁻¹)) * bivariateHoggattPoly d (n - k) x y := by
          rw [map_mul, map_mul]; ring
    _ = algebraMap ℚ R (hoggattBinom d n k * hypergeomBernoulliNum d m k) *
          bivariateHoggattPoly d (n - k) x y := by rw [hrat]

@[simp, grind =]
theorem hypergeomBernoulliOplus_zero_right {R : Type*} [CommRing R] [Algebra ℚ R]
    (d m n : ℕ) (x : R) :
    hypergeomBernoulliOplus d m n x 0 = hypergeomBernoulliPolyEval d m n x := by
  simp [hypergeomBernoulliOplus_eq_sum_bivariateHoggattPoly, hypergeomBernoulliPolyEval_eq_sum]

@[simp, grind =]
theorem hypergeomBernoulliOplus_zero_left {R : Type*} [CommRing R] [Algebra ℚ R]
    (d m n : ℕ) (y : R) :
    hypergeomBernoulliOplus d m n 0 y = hypergeomBernoulliPolyEval d m n y := by
  simp [hypergeomBernoulliOplus_eq_sum_bivariateHoggattPoly, hypergeomBernoulliPolyEval_eq_sum]

/-! ### Analytic convergence of the $\mathrm{S}_d$-hypergeometric Bernoulli generating series -/

private lemma one_le_simplicialPochhammer_natCast_succ (d m k : ℕ) :
    (1 : ℚ) ≤ simplicialPochhammer d ((m : ℚ) + 1) k := by
  have hle_nat : simplitorial d m ≤ simplitorial d (m + k) := by
    induction k with
    | zero => simp
    | succ r ihr =>
      rw [Nat.add_succ, simplitorial_succ]
      exact ihr.trans (Nat.le_mul_of_pos_right _ (simplicialNumber_pos (Nat.succ_pos _)))
  have hpoc := simplicialPochhammer_natCast_succ_mul_simplitorial (R := ℚ) d m k
  have hsm : (0 : ℚ) < (simplitorial d m : ℚ) := Nat.cast_pos.mpr (simplitorial_pos d m)
  exact (le_mul_iff_one_le_left hsm).mp (hpoc ▸ Nat.cast_le.mpr hle_nat)

private lemma abs_coeff_hypergeomBernoulliNumSeries_le_two_pow (d m : ℕ) :
    ∀ n : ℕ, |PowerSeries.coeff n
      (hypergeomBernoulliNumSeries d m : PowerSeries ℚ)| ≤ (2 : ℚ) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · rw [hypergeomBernoulliNumSeries_def, Algebra.algebraMap_self, PowerSeries.map_id, id_eq,
        PowerSeries.coeff_inv, constantCoeff_simplicialHypergeomOneSeries]
      simp only [hn_pos.ne', ↓reduceIte, inv_one, neg_one_mul, abs_neg]
      calc |∑ p ∈ Finset.antidiagonal n,
              if p.2 < n then
                PowerSeries.coeff p.1 (simplicialHypergeomOneSeries d m : PowerSeries ℚ) *
                  PowerSeries.coeff p.2 ((simplicialHypergeomOneSeries d m : PowerSeries ℚ)⁻¹)
              else 0|
          ≤ ∑ p ∈ Finset.antidiagonal n,
              |if p.2 < n then
                PowerSeries.coeff p.1 (simplicialHypergeomOneSeries d m : PowerSeries ℚ) *
                  PowerSeries.coeff p.2 ((simplicialHypergeomOneSeries d m : PowerSeries ℚ)⁻¹)
              else 0| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.range (n + 1),
              if j < n then
                |PowerSeries.coeff (n - j) (simplicialHypergeomOneSeries d m : PowerSeries ℚ) *
                  PowerSeries.coeff j ((simplicialHypergeomOneSeries d m : PowerSeries ℚ)⁻¹)|
              else 0 := by
              rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                (fun i j ↦ |if j < n then
                  PowerSeries.coeff i (simplicialHypergeomOneSeries d m : PowerSeries ℚ) *
                    PowerSeries.coeff j ((simplicialHypergeomOneSeries d m : PowerSeries ℚ)⁻¹)
                else 0|), ← Finset.sum_range_reflect]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rw [show n + 1 - 1 - j = n - j by omega, Nat.sub_sub_self hjn]
              split_ifs <;> simp
        _ = ∑ j ∈ Finset.range n,
              |PowerSeries.coeff (n - j) (simplicialHypergeomOneSeries d m : PowerSeries ℚ)| *
                |PowerSeries.coeff j (hypergeomBernoulliNumSeries d m : PowerSeries ℚ)| := by
              rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl n), add_zero]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_range.mp hj)), abs_mul,
                hypergeomBernoulliNumSeries_def, Algebra.algebraMap_self, PowerSeries.map_id, id_eq]
        _ ≤ ∑ j ∈ Finset.range n, 1 * (2 : ℚ) ^ j := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjn : j < n := Finset.mem_range.mp hj
              have hg_le : |PowerSeries.coeff (n - j)
                  (simplicialHypergeomOneSeries d m : PowerSeries ℚ)| ≤ 1 := by
                rw [coeff_simplicialHypergeomOneSeries, Algebra.algebraMap_self, RingHom.id_apply,
                  abs_of_pos (inv_pos.mpr (simplicialPochhammer_rat_pos (by positivity) _))]
                exact inv_le_one_of_one_le₀ (one_le_simplicialPochhammer_natCast_succ d m (n - j))
              exact mul_le_mul hg_le (ih j hjn) (abs_nonneg _) zero_le_one
        _ ≤ (2 : ℚ) ^ n := by
              simp only [one_mul]
              have hgeom : (∑ j ∈ Finset.range n, (2 : ℚ) ^ j) + 1 = (2 : ℚ) ^ n := by
                have h := geom_sum_mul (2 : ℚ) n; linarith
              linarith

private lemma summable_norm_hypergeomBernoulliNum_term {𝕂 : Type*} [RCLike 𝕂] (d m : ℕ) {t : 𝕂}
    (ht : ‖t‖ < 1 / 2) :
    Summable (fun n : ℕ ↦
      ‖(hypergeomBernoulliNum d m n : 𝕂) * t ^ n / (simplitorial d n : 𝕂)‖) := by
  have h2t : 2 * ‖t‖ < 1 := by linarith
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (by positivity) h2t)
  have hrat_eq : ((hypergeomBernoulliNum d m n : 𝕂) / (simplitorial d n : 𝕂)) =
      (((PowerSeries.coeff n (hypergeomBernoulliNumSeries d m : PowerSeries ℚ) : ℚ) : ℝ) : 𝕂) := by
    have hc := coeff_hypergeomBernoulliNumSeries (R := ℚ) d m n
    rw [Algebra.algebraMap_self, RingHom.id_apply] at hc
    rw [RCLike.ofReal_ratCast, hc, Rat.cast_div, Rat.cast_natCast]
  rw [mul_div_right_comm, hrat_eq, norm_mul, norm_pow, RCLike.norm_ofReal, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg t) n)
  exact_mod_cast abs_coeff_hypergeomBernoulliNumSeries_le_two_pow d m n

private lemma cauchy_hypergeomOne_mul_bernoulliNum {𝕂 : Type*} [RCLike 𝕂] (d m n : ℕ) (t : 𝕂) :
    (∑ k ∈ Finset.range (n + 1),
      (t ^ k / simplicialPochhammer d ((m : 𝕂) + 1) k) *
        ((hypergeomBernoulliNum d m (n - k) : 𝕂) * t ^ (n - k) / (simplitorial d (n - k) : 𝕂))) =
      if n = 0 then 1 else 0 := by
  have hid := congrArg (PowerSeries.coeff n)
    (simplicialHypergeomOneSeries_mul_hypergeomBernoulliNumSeries (R := ℚ) d m)
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l ↦ PowerSeries.coeff k (simplicialHypergeomOneSeries d m : PowerSeries ℚ) *
        PowerSeries.coeff l (hypergeomBernoulliNumSeries d m : PowerSeries ℚ))] at hid
  have hcast := congrArg (algebraMap ℚ 𝕂) hid
  rw [map_sum] at hcast
  have hlhs :
      (∑ k ∈ Finset.range (n + 1),
        (t ^ k / simplicialPochhammer d ((m : 𝕂) + 1) k) *
          ((hypergeomBernoulliNum d m (n - k) : 𝕂) * t ^ (n - k) /
            (simplitorial d (n - k) : 𝕂))) =
      (∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ 𝕂 (PowerSeries.coeff k (simplicialHypergeomOneSeries d m : PowerSeries ℚ) *
          PowerSeries.coeff (n - k) (hypergeomBernoulliNumSeries d m : PowerSeries ℚ))) *
        t ^ n := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have ht_pow : t ^ k * t ^ (n - k) = t ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]
    have hpoc_map : algebraMap ℚ 𝕂 (simplicialPochhammer d ((m : ℚ) + 1) k) =
        simplicialPochhammer d ((m : 𝕂) + 1) k := by
      simpa using map_simplicialPochhammer (algebraMap ℚ 𝕂) d ((m : ℚ) + 1) k
    rw [coeff_simplicialHypergeomOneSeries, coeff_hypergeomBernoulliNumSeries,
      Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply, map_mul, map_inv₀, hpoc_map,
      map_div₀, eq_ratCast, map_natCast]
    calc (t ^ k / simplicialPochhammer d ((m : 𝕂) + 1) k) *
          ((hypergeomBernoulliNum d m (n - k) : 𝕂) * t ^ (n - k) /
            (simplitorial d (n - k) : 𝕂))
        = (simplicialPochhammer d ((m : 𝕂) + 1) k)⁻¹ *
            ((hypergeomBernoulliNum d m (n - k) : 𝕂) / (simplitorial d (n - k) : 𝕂)) *
            (t ^ k * t ^ (n - k)) := by ring
      _ = (simplicialPochhammer d ((m : 𝕂) + 1) k)⁻¹ *
            ((hypergeomBernoulliNum d m (n - k) : 𝕂) / (simplitorial d (n - k) : 𝕂)) *
            t ^ n := by rw [ht_pow]
  rw [hlhs, hcast]
  split_ifs with hn
  · subst hn; simp
  · simp

/-- Uniform nonvanishing of ${}_1\sigma_1^d(1; m + 1; t)$ on $\|t\| < \frac{1}{2}$ in $\mathbb{C}$
($d \ge 1$). -/
theorem complex_simplicialHypergeom_one_natCast_succ_ne_zero_of_norm_lt {d : ℕ} (hd : 1 ≤ d)
    (m : ℕ) {t : ℂ} (ht : ‖t‖ < 1 / 2) :
    simplicialHypergeom d ![1] ![(m : ℂ) + 1] t ≠ 0 := by
  have hs1 := summable_norm_simplicialHypergeomCoeff_one_natCast_succ_complex hd m t
  have hs1' : Summable (fun k : ℕ ↦ ‖t ^ k / simplicialPochhammer d ((m : ℂ) + 1) k‖) :=
    hs1.congr fun k ↦ by rw [simplicialHypergeomCoeff_one_singleton]
  have hs2 := summable_norm_hypergeomBernoulliNum_term d m ht
  have hcauchy := (hasSum_sum_range_mul_of_summable_norm hs1' hs2).congr_fun
    fun n ↦ (cauchy_hypergeomOne_mul_bernoulliNum d m n t).symm
  have h1 : HasSum (fun n : ℕ ↦ if n = 0 then (1 : ℂ) else 0) 1 := hasSum_ite_eq 0 1
  have hprod : (∑' k : ℕ, t ^ k / simplicialPochhammer d ((m : ℂ) + 1) k) *
      (∑' n : ℕ, (hypergeomBernoulliNum d m n : ℂ) * t ^ n / (simplitorial d n : ℂ)) = 1 :=
    hcauchy.unique h1
  rw [(hasSum_complex_simplicialHypergeom_one_natCast_succ hd m t).tsum_eq] at hprod
  exact left_ne_zero_of_mul_eq_one hprod

/-- Uniform nonvanishing of ${}_1\sigma_1^d(1; m + 1; t)$ on $|t| < \frac{1}{2}$ in $\mathbb{R}$
($d \ge 1$). -/
theorem real_simplicialHypergeom_one_natCast_succ_ne_zero_of_abs_lt {d : ℕ} (hd : 1 ≤ d)
    (m : ℕ) {t : ℝ} (ht : |t| < 1 / 2) :
    simplicialHypergeom d ![1] ![(m : ℝ) + 1] t ≠ 0 := by
  have hc := complex_simplicialHypergeom_one_natCast_succ_ne_zero_of_norm_lt hd m (t := (t : ℂ))
    (by simpa [Complex.norm_real] using ht)
  have hmap := complex_simplicialHypergeom_ofReal d ![1] ![(m : ℝ) + 1] t
  have h1 : (fun i : Fin 1 ↦ ((![1] i : ℝ) : ℂ)) = ![1] := by funext i; fin_cases i; simp
  have hm : (fun j : Fin 1 ↦ ((![(m : ℝ) + 1] j : ℝ) : ℂ)) = ![(m : ℂ) + 1] := by
    funext j; fin_cases j; simp
  rw [h1, hm] at hmap
  intro h0
  rw [hmap, h0, Complex.ofReal_zero] at hc
  exact hc rfl

/-- Complex analytic generating-series convergence: for $d \ge 1$ and
$\|t\| < \frac{1}{2}$,
$\sum_{n=0}^{\infty} B_{d, n}(m) \frac{t^n}{\langle n \rangle_d!} =
\frac{1}{{}_1\sigma_1^d(1; m + 1; t)}$. -/
theorem hasSum_complex_hypergeomBernoulliNum {d : ℕ} (hd : 1 ≤ d) (m : ℕ) {t : ℂ}
    (ht : ‖t‖ < 1 / 2) :
    HasSum (fun n : ℕ ↦ (hypergeomBernoulliNum d m n : ℂ) * t ^ n / (simplitorial d n : ℂ))
      (1 / simplicialHypergeom d ![1] ![(m : ℂ) + 1] t) := by
  have hs1' : Summable (fun k : ℕ ↦ ‖t ^ k / simplicialPochhammer d ((m : ℂ) + 1) k‖) :=
    (summable_norm_simplicialHypergeomCoeff_one_natCast_succ_complex hd m t).congr fun k ↦ by
      rw [simplicialHypergeomCoeff_one_singleton]
  have hs2 := summable_norm_hypergeomBernoulliNum_term d m ht
  have hcauchy := (hasSum_sum_range_mul_of_summable_norm hs1' hs2).congr_fun
    fun n ↦ (cauchy_hypergeomOne_mul_bernoulliNum d m n t).symm
  have hprod : simplicialHypergeom d ![1] ![(m : ℂ) + 1] t *
      (∑' n : ℕ, (hypergeomBernoulliNum d m n : ℂ) * t ^ n / (simplitorial d n : ℂ)) = 1 := by
    rw [← (hasSum_complex_simplicialHypergeom_one_natCast_succ hd m t).tsum_eq]
    exact hcauchy.unique (hasSum_ite_eq 0 1)
  have hne := complex_simplicialHypergeom_one_natCast_succ_ne_zero_of_norm_lt hd m ht
  have hval : (∑' n : ℕ, (hypergeomBernoulliNum d m n : ℂ) * t ^ n / (simplitorial d n : ℂ)) =
      1 / simplicialHypergeom d ![1] ![(m : ℂ) + 1] t := by
    field_simp [hne]; linear_combination hprod
  exact hval ▸ hs2.of_norm.hasSum

/-- Real analytic generating-series convergence: for $d \ge 1$ and
$|t| < \frac{1}{2}$,
$\sum_{n=0}^{\infty} B_{d, n}(m) \frac{t^n}{\langle n \rangle_d!} =
\frac{1}{{}_1\sigma_1^d(1; m + 1; t)}$. -/
theorem hasSum_real_hypergeomBernoulliNum {d : ℕ} (hd : 1 ≤ d) (m : ℕ) {t : ℝ}
    (ht : |t| < 1 / 2) :
    HasSum (fun n : ℕ ↦ (hypergeomBernoulliNum d m n : ℝ) * t ^ n / (simplitorial d n : ℝ))
      (1 / simplicialHypergeom d ![1] ![(m : ℝ) + 1] t) := by
  have hs1' : Summable (fun k : ℕ ↦ ‖t ^ k / simplicialPochhammer d ((m : ℝ) + 1) k‖) :=
    (summable_norm_simplicialHypergeomCoeff_one_natCast_succ_real hd m t).congr fun k ↦ by
      rw [simplicialHypergeomCoeff_one_singleton]
  have hs2 := summable_norm_hypergeomBernoulliNum_term d m (t := t) (by simpa using ht)
  have hcauchy := (hasSum_sum_range_mul_of_summable_norm hs1' hs2).congr_fun
    fun n ↦ (cauchy_hypergeomOne_mul_bernoulliNum d m n t).symm
  have hprod : simplicialHypergeom d ![1] ![(m : ℝ) + 1] t *
      (∑' n : ℕ, (hypergeomBernoulliNum d m n : ℝ) * t ^ n / (simplitorial d n : ℝ)) = 1 := by
    rw [← (hasSum_real_simplicialHypergeom_one_natCast_succ hd m t).tsum_eq]
    exact hcauchy.unique (hasSum_ite_eq 0 1)
  have hne := real_simplicialHypergeom_one_natCast_succ_ne_zero_of_abs_lt hd m ht
  have hval : (∑' n : ℕ, (hypergeomBernoulliNum d m n : ℝ) * t ^ n / (simplitorial d n : ℝ)) =
      1 / simplicialHypergeom d ![1] ![(m : ℝ) + 1] t := by
    field_simp [hne]; linear_combination hprod
  exact hval ▸ hs2.of_norm.hasSum

/-- Exponential-tail quotient form of the real generating function for
$d \ge 1, m \ge 1$, and $0 < |t| < \frac{1}{2}$. -/
theorem hasSum_real_hypergeomBernoulliNum_div_sub_partialSum {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {t : ℝ} (ht0 : t ≠ 0) (ht : |t| < 1 / 2) :
    HasSum (fun n : ℕ ↦ (hypergeomBernoulliNum d m n : ℝ) * t ^ n / (simplitorial d n : ℝ))
      ((t ^ m / (simplitorial d m : ℝ)) /
        (realSimplicialExp d t - simplicialExpPartialSum d (m - 1) t)) := by
  have h := hasSum_real_hypergeomBernoulliNum hd m ht
  have hne := real_simplicialHypergeom_one_natCast_succ_ne_zero_of_abs_lt hd m ht
  have htm : t ^ m ≠ 0 := pow_ne_zero m ht0
  have hsm : (simplitorial d m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d m).ne'
  rw [realSimplicialExp_sub_partialSum_eq_simplicialHypergeom hd hm t]
  exact h.congr_fun (fun _ ↦ rfl) |>.trans_eq (by field_simp [hne, htm, hsm])

/-- Exponential-tail quotient form of the complex generating function for
$d \ge 1, m \ge 1$, and $0 < \|t\| < \frac{1}{2}$. -/
theorem hasSum_complex_hypergeomBernoulliNum_div_sub_partialSum {d m : ℕ} (hd : 1 ≤ d)
    (hm : 1 ≤ m) {t : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1 / 2) :
    HasSum (fun n : ℕ ↦ (hypergeomBernoulliNum d m n : ℂ) * t ^ n / (simplitorial d n : ℂ))
      ((t ^ m / (simplitorial d m : ℂ)) /
        (complexSimplicialExp d t - simplicialExpPartialSum d (m - 1) t)) := by
  have h := hasSum_complex_hypergeomBernoulliNum hd m ht
  have hne := complex_simplicialHypergeom_one_natCast_succ_ne_zero_of_norm_lt hd m ht
  have htm : t ^ m ≠ 0 := pow_ne_zero m ht0
  have hsm : (simplitorial d m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d m).ne'
  rw [complexSimplicialExp_sub_partialSum_eq_simplicialHypergeom hd hm t]
  exact h.congr_fun (fun _ ↦ rfl) |>.trans_eq (by field_simp [hne, htm, hsm])

private lemma cauchy_bernoulliNum_mul_exp {𝕂 : Type*} [RCLike 𝕂] (d m n : ℕ) (x t : 𝕂) :
    (∑ k ∈ Finset.range (n + 1),
      ((hypergeomBernoulliNum d m k : 𝕂) * t ^ k / (simplitorial d k : 𝕂)) *
        ((x * t) ^ (n - k) / (simplitorial d (n - k) : 𝕂))) =
      hypergeomBernoulliPolyEval d m n x * t ^ n / (simplitorial d n : 𝕂) := by
  rw [hypergeomBernoulliPolyEval_eq_sum, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have ht_pow : t ^ k * t ^ (n - k) = t ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]
  have hsn : (simplitorial d n : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d n).ne'
  have hsk : (simplitorial d k : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d k).ne'
  have hsnk : (simplitorial d (n - k) : 𝕂) ≠ 0 :=
    Nat.cast_ne_zero.mpr (simplitorial_pos d (n - k)).ne'
  have hhb : algebraMap ℚ 𝕂 (hoggattBinom d n k) =
      (simplitorial d n : 𝕂) / ((simplitorial d k : 𝕂) * (simplitorial d (n - k) : 𝕂)) := by
    rw [hoggattBinom_of_le hkn, map_div₀, map_mul, map_natCast, map_natCast, map_natCast]
  rw [map_mul, hhb, eq_ratCast, mul_pow]
  calc ((hypergeomBernoulliNum d m k : 𝕂) * t ^ k / (simplitorial d k : 𝕂)) *
        (x ^ (n - k) * t ^ (n - k) / (simplitorial d (n - k) : 𝕂))
      = ((hypergeomBernoulliNum d m k : 𝕂) /
          ((simplitorial d k : 𝕂) * (simplitorial d (n - k) : 𝕂))) *
          x ^ (n - k) * (t ^ k * t ^ (n - k)) := by ring
    _ = ((simplitorial d n : 𝕂) / ((simplitorial d k : 𝕂) * (simplitorial d (n - k) : 𝕂)) *
          (hypergeomBernoulliNum d m k : 𝕂) * x ^ (n - k)) * t ^ n /
          (simplitorial d n : 𝕂) := by
          rw [ht_pow]; field_simp [hsn, hsk, hsnk]

/-- Complex analytic generating-series convergence for the $\mathrm{S}_d$-hypergeometric Bernoulli
polynomials: for $d \ge 1$, $z \in \mathbb{C}$, and $\|t\| < \frac{1}{2}$,
$\sum_{n=0}^{\infty} B_{d, n}(m; z) \frac{t^n}{\langle n \rangle_d!} =
\frac{\exp_d(z t)}{{}_1\sigma_1^d(1; m + 1; t)}$. -/
theorem hasSum_complex_hypergeomBernoulliPoly {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (z : ℂ) {t : ℂ}
    (ht : ‖t‖ < 1 / 2) :
    HasSum (fun n : ℕ ↦ hypergeomBernoulliPolyEval d m n z * t ^ n / (simplitorial d n : ℂ))
      (complexSimplicialExp d (z * t) / simplicialHypergeom d ![1] ![(m : ℂ) + 1] t) := by
  have hs1 := summable_norm_hypergeomBernoulliNum_term d m ht
  have hs2 := summable_norm_complexSimplicialExp_term hd (z * t)
  have hcauchy := (hasSum_sum_range_mul_of_summable_norm hs1 hs2).congr_fun
    fun n ↦ (cauchy_bernoulliNum_mul_exp d m n z t).symm
  rw [(hasSum_complex_hypergeomBernoulliNum hd m ht).tsum_eq,
    (hasSum_complexSimplicialExp hd (z * t)).tsum_eq, one_div_mul_eq_div] at hcauchy
  exact hcauchy

/-- Real analytic generating-series convergence for the $\mathrm{S}_d$-hypergeometric Bernoulli
polynomials: for $d \ge 1$, $x \in \mathbb{R}$, and $|t| < \frac{1}{2}$,
$\sum_{n=0}^{\infty} B_{d, n}(m; x) \frac{t^n}{\langle n \rangle_d!} =
\frac{\exp_d(x t)}{{}_1\sigma_1^d(1; m + 1; t)}$. -/
theorem hasSum_real_hypergeomBernoulliPoly {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (x : ℝ) {t : ℝ}
    (ht : |t| < 1 / 2) :
    HasSum (fun n : ℕ ↦ hypergeomBernoulliPolyEval d m n x * t ^ n / (simplitorial d n : ℝ))
      (realSimplicialExp d (x * t) / simplicialHypergeom d ![1] ![(m : ℝ) + 1] t) := by
  have hs1 := summable_norm_hypergeomBernoulliNum_term d m (t := t) (by simpa using ht)
  have hs2 := summable_norm_realSimplicialExp_term hd (x * t)
  have hcauchy := (hasSum_sum_range_mul_of_summable_norm hs1 hs2).congr_fun
    fun n ↦ (cauchy_bernoulliNum_mul_exp d m n x t).symm
  rw [(hasSum_real_hypergeomBernoulliNum hd m ht).tsum_eq,
    (hasSum_realSimplicialExp hd (x * t)).tsum_eq, one_div_mul_eq_div] at hcauchy
  exact hcauchy

/-- Exponential-tail quotient form of the real polynomial generating series
for $d \ge 1, m \ge 1, x \in \mathbb{R}$, and $0 < |t| < \frac{1}{2}$. -/
theorem hasSum_real_hypergeomBernoulliPoly_div_sub_partialSum {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (x : ℝ) {t : ℝ} (ht0 : t ≠ 0) (ht : |t| < 1 / 2) :
    HasSum (fun n : ℕ ↦ hypergeomBernoulliPolyEval d m n x * t ^ n / (simplitorial d n : ℝ))
      ((t ^ m * realSimplicialExp d (x * t) / (simplitorial d m : ℝ)) /
        (realSimplicialExp d t - simplicialExpPartialSum d (m - 1) t)) := by
  have h := hasSum_real_hypergeomBernoulliPoly hd m x ht
  have hne := real_simplicialHypergeom_one_natCast_succ_ne_zero_of_abs_lt hd m ht
  have htm : t ^ m ≠ 0 := pow_ne_zero m ht0
  have hsm : (simplitorial d m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d m).ne'
  rw [realSimplicialExp_sub_partialSum_eq_simplicialHypergeom hd hm t]
  exact h.trans_eq (by field_simp [hne, htm, hsm])

/-- Exponential-tail quotient form of the complex polynomial generating series for $d \ge 1, m
\ge 1, z \in \mathbb{C}$, and $0 < \|t\| < \frac{1}{2}$. -/
theorem hasSum_complex_hypergeomBernoulliPoly_div_sub_partialSum {d m : ℕ} (hd : 1 ≤ d)
    (hm : 1 ≤ m) (z : ℂ) {t : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1 / 2) :
    HasSum (fun n : ℕ ↦ hypergeomBernoulliPolyEval d m n z * t ^ n / (simplitorial d n : ℂ))
      ((t ^ m * complexSimplicialExp d (z * t) / (simplitorial d m : ℂ)) /
        (complexSimplicialExp d t - simplicialExpPartialSum d (m - 1) t)) := by
  have h := hasSum_complex_hypergeomBernoulliPoly hd m z ht
  have hne := complex_simplicialHypergeom_one_natCast_succ_ne_zero_of_norm_lt hd m ht
  have htm : t ^ m ≠ 0 := pow_ne_zero m ht0
  have hsm : (simplitorial d m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (simplitorial_pos d m).ne'
  rw [complexSimplicialExp_sub_partialSum_eq_simplicialHypergeom hd hm t]
  exact h.trans_eq (by field_simp [hne, htm, hsm])

/-! ### 4. $\mathrm{S}_d$-Bernoulli generating series and $m = 1$ specialization -/

/-- Divided-difference formal power series
$\frac{\exp_d(X) - 1}{X} = \sum_{k=0}^{\infty} \frac{X^k}{\langle k + 1 \rangle_d!}$
over a commutative $\mathbb{Q}$-algebra $R$. -/
@[expose] def simplicialExpQuotSeries {R : Type*} [CommRing R] [Algebra ℚ R] (d : ℕ) :
    PowerSeries R :=
  PowerSeries.mk fun k ↦ algebraMap ℚ R ((simplitorial d (k + 1) : ℚ)⁻¹)

/-- Definitional unfolding of `simplicialExpQuotSeries`. -/
theorem simplicialExpQuotSeries_def {R : Type*} [CommRing R] [Algebra ℚ R] (d : ℕ) :
    (simplicialExpQuotSeries d : PowerSeries R) =
      PowerSeries.mk fun k ↦ algebraMap ℚ R ((simplitorial d (k + 1) : ℚ)⁻¹) := rfl

@[simp, grind =]
theorem coeff_simplicialExpQuotSeries {R : Type*} [CommRing R] [Algebra ℚ R] (d k : ℕ) :
    PowerSeries.coeff k (simplicialExpQuotSeries d : PowerSeries R) =
      algebraMap ℚ R ((simplitorial d (k + 1) : ℚ)⁻¹) :=
  PowerSeries.coeff_mk _ _

@[simp, grind =]
theorem constantCoeff_simplicialExpQuotSeries {R : Type*} [CommRing R] [Algebra ℚ R] (d : ℕ) :
    PowerSeries.constantCoeff (simplicialExpQuotSeries d : PowerSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_simplicialExpQuotSeries,
    simplitorial_one_right, Nat.cast_one, inv_one, map_one]

/-- Exact equality between `simplicialExpQuotSeries d` and `simplicialHypergeomOneSeries d 1`. -/
theorem simplicialExpQuotSeries_eq_simplicialHypergeomOneSeries {R : Type*} [CommRing R]
    [Algebra ℚ R] (d : ℕ) :
    (simplicialExpQuotSeries d : PowerSeries R) = simplicialHypergeomOneSeries d 1 := by
  ext k
  rw [coeff_simplicialExpQuotSeries, coeff_simplicialHypergeomOneSeries]
  have hpoc := simplicialPochhammer_natCast_succ_mul_simplitorial (R := ℚ) d 1 k
  rw [simplitorial_one_right, Nat.cast_one, mul_one, Nat.add_comm 1 k] at hpoc
  rw [Nat.cast_one, hpoc]

/-- Formal identity
$\exp_d(X) - 1 = X \cdot \sum_{k=0}^{\infty} \frac{X^k}{\langle k + 1 \rangle_d!}$
in $R\llbracket X \rrbracket$. -/
theorem simplicialExpSeries_sub_one_eq_X_mul {R : Type*} [CommRing R] [Algebra ℚ R] (d : ℕ) :
    (simplicialExpSeries d : PowerSeries R) - 1 =
      PowerSeries.X * simplicialExpQuotSeries d := by
  have h := PowerSeries.sub_const_eq_X_mul_shift (simplicialExpSeries d : PowerSeries R)
  rw [constantCoeff_simplicialExpSeries, map_one] at h
  exact h.trans (congrArg (PowerSeries.X * ·) (by ext k; simp))

/-- Formal generating power series
$\frac{X}{\exp_d(X) - 1} =
\left(\sum_{k=0}^{\infty} \frac{X^k}{\langle k + 1 \rangle_d!}\right)^{-1}$
of the $\mathrm{S}_d$-Bernoulli numbers over a commutative $\mathbb{Q}$-algebra $R$. -/
@[expose] noncomputable def simplicialBernoulliNumSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (d : ℕ) : PowerSeries R :=
  PowerSeries.map (algebraMap ℚ R) ((simplicialExpQuotSeries d : PowerSeries ℚ)⁻¹)

/-- Definitional unfolding of `simplicialBernoulliNumSeries`. -/
theorem simplicialBernoulliNumSeries_def {R : Type*} [CommRing R] [Algebra ℚ R] (d : ℕ) :
    (simplicialBernoulliNumSeries d : PowerSeries R) =
      PowerSeries.map (algebraMap ℚ R) ((simplicialExpQuotSeries d : PowerSeries ℚ)⁻¹) := rfl

/-- Formal power series identity
$(\exp_d(X) - 1) \cdot \sum_{n=0}^{\infty} B_{d, n} \frac{X^n}{\langle n \rangle_d!} = X$ in
$R\llbracket X \rrbracket$. -/
theorem simplicialExpSeries_sub_one_mul_simplicialBernoulliNumSeries {R : Type*} [CommRing R]
    [Algebra ℚ R] (d : ℕ) :
    ((simplicialExpSeries d : PowerSeries R) - 1) * simplicialBernoulliNumSeries d =
      PowerSeries.X := by
  have hmap : (simplicialExpQuotSeries d : PowerSeries R) =
      PowerSeries.map (algebraMap ℚ R) (simplicialExpQuotSeries d : PowerSeries ℚ) := by
    ext k; simp
  have hne : PowerSeries.constantCoeff (simplicialExpQuotSeries d : PowerSeries ℚ) ≠ 0 := by simp
  rw [simplicialExpSeries_sub_one_eq_X_mul, mul_assoc, hmap, simplicialBernoulliNumSeries_def,
    ← map_mul, PowerSeries.mul_inv_cancel _ hne, map_one, mul_one]

/-- Exact equality between `simplicialBernoulliNumSeries d` and
`hypergeomBernoulliNumSeries d 1`. -/
theorem simplicialBernoulliNumSeries_eq_hypergeomBernoulliNumSeries_one {R : Type*} [CommRing R]
    [Algebra ℚ R] (d : ℕ) :
    (simplicialBernoulliNumSeries d : PowerSeries R) = hypergeomBernoulliNumSeries d 1 := by
  rw [simplicialBernoulliNumSeries_def, hypergeomBernoulliNumSeries_def,
    simplicialExpQuotSeries_eq_simplicialHypergeomOneSeries]

/-- The $\mathrm{S}_d$-Bernoulli number $B_{d, n} \in \mathbb{Q}$, defined directly from the
formal generating series $\frac{X}{\exp_d(X) - 1}$. -/
@[expose] noncomputable def simplicialBernoulliNum (d n : ℕ) : ℚ :=
  (simplitorial d n : ℚ) * PowerSeries.coeff n (simplicialBernoulliNumSeries d : PowerSeries ℚ)

/-- Definitional unfolding of `simplicialBernoulliNum`. -/
theorem simplicialBernoulliNum_def (d n : ℕ) :
    simplicialBernoulliNum d n =
      (simplitorial d n : ℚ) *
        PowerSeries.coeff n (simplicialBernoulliNumSeries d : PowerSeries ℚ) := rfl

/-- Specialization bridge $B_{d, n} = B_{d, n}(1)$. -/
theorem simplicialBernoulliNum_eq_hypergeomBernoulliNum_one (d n : ℕ) :
    simplicialBernoulliNum d n = hypergeomBernoulliNum d 1 n := by
  rw [simplicialBernoulliNum_def, hypergeomBernoulliNum_def,
    simplicialBernoulliNumSeries_eq_hypergeomBernoulliNumSeries_one]

@[simp, grind =]
theorem coeff_simplicialBernoulliNumSeries {R : Type*} [CommRing R] [Algebra ℚ R] (d n : ℕ) :
    PowerSeries.coeff n (simplicialBernoulliNumSeries d : PowerSeries R) =
      algebraMap ℚ R (simplicialBernoulliNum d n / (simplitorial d n : ℚ)) := by
  rw [simplicialBernoulliNumSeries_eq_hypergeomBernoulliNumSeries_one,
    coeff_hypergeomBernoulliNumSeries, simplicialBernoulliNum_eq_hypergeomBernoulliNum_one]

@[simp, grind =]
theorem simplicialBernoulliNum_zero (d : ℕ) : simplicialBernoulliNum d 0 = 1 := by
  rw [simplicialBernoulliNum_eq_hypergeomBernoulliNum_one, hypergeomBernoulliNum_zero]

/-- Formal generating power series $\frac{X \exp_d(x X)}{\exp_d(X) - 1}$ of the
$\mathrm{S}_d$-Bernoulli polynomials evaluated at $x \in R$. -/
@[expose] noncomputable def simplicialBernoulliPolySeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (d : ℕ) (x : R) : PowerSeries R :=
  simplicialBernoulliNumSeries d * PowerSeries.rescale x (simplicialExpSeries d)

/-- Definitional unfolding of `simplicialBernoulliPolySeries`. -/
theorem simplicialBernoulliPolySeries_def {R : Type*} [CommRing R] [Algebra ℚ R]
    (d : ℕ) (x : R) :
    simplicialBernoulliPolySeries d x =
      simplicialBernoulliNumSeries d * PowerSeries.rescale x (simplicialExpSeries d) := rfl

/-- Formal power series identity
$(\exp_d(X) - 1) \cdot \sum_{n=0}^{\infty} B_{d, n}(x) \frac{X^n}{\langle n \rangle_d!} =
X \exp_d(x X)$. -/
theorem simplicialExpSeries_sub_one_mul_simplicialBernoulliPolySeries {R : Type*} [CommRing R]
    [Algebra ℚ R] (d : ℕ) (x : R) :
    ((simplicialExpSeries d : PowerSeries R) - 1) * simplicialBernoulliPolySeries d x =
      PowerSeries.X * PowerSeries.rescale x (simplicialExpSeries d) := by
  rw [simplicialBernoulliPolySeries_def, ← mul_assoc,
    simplicialExpSeries_sub_one_mul_simplicialBernoulliNumSeries]

theorem simplicialBernoulliPolySeries_eq_hypergeomBernoulliPolySeries_one {R : Type*} [CommRing R]
    [Algebra ℚ R] (d : ℕ) (x : R) :
    simplicialBernoulliPolySeries d x = hypergeomBernoulliPolySeries d 1 x := by
  rw [simplicialBernoulliPolySeries_def, hypergeomBernoulliPolySeries_def,
    simplicialBernoulliNumSeries_eq_hypergeomBernoulliNumSeries_one]

/-- The $\mathrm{S}_d$-Bernoulli polynomial $B_{d, n}(X) \in \mathbb{Q}[X]$. -/
@[expose] noncomputable def simplicialBernoulliPoly (d n : ℕ) : ℚ[X] :=
  C (simplitorial d n : ℚ) *
    PowerSeries.coeff n (simplicialBernoulliPolySeries d (X : ℚ[X]))

/-- Definitional unfolding of `simplicialBernoulliPoly`. -/
theorem simplicialBernoulliPoly_def (d n : ℕ) :
    simplicialBernoulliPoly d n =
      C (simplitorial d n : ℚ) *
        PowerSeries.coeff n (simplicialBernoulliPolySeries d (X : ℚ[X])) := rfl

/-- Specialization bridge $B_{d, n}(X) = B_{d, n}(1; X)$. -/
theorem simplicialBernoulliPoly_eq_hypergeomBernoulliPoly_one (d n : ℕ) :
    simplicialBernoulliPoly d n = hypergeomBernoulliPoly d 1 n := by
  rw [simplicialBernoulliPoly_def, hypergeomBernoulliPoly_def,
    simplicialBernoulliPolySeries_eq_hypergeomBernoulliPolySeries_one]

/-- Evaluation $B_{d, n}(x) \in R$ of the $\mathrm{S}_d$-Bernoulli polynomial in any commutative
$\mathbb{Q}$-algebra $R$. -/
@[expose] noncomputable def simplicialBernoulliPolyEval {R : Type*} [CommRing R] [Algebra ℚ R]
    (d n : ℕ) (x : R) : R :=
  (simplitorial d n : R) * PowerSeries.coeff n (simplicialBernoulliPolySeries d x)

/-- Definitional unfolding of `simplicialBernoulliPolyEval`. -/
theorem simplicialBernoulliPolyEval_def {R : Type*} [CommRing R] [Algebra ℚ R]
    (d n : ℕ) (x : R) :
    simplicialBernoulliPolyEval d n x =
      (simplitorial d n : R) * PowerSeries.coeff n (simplicialBernoulliPolySeries d x) := rfl

/-- Specialization bridge $B_{d, n}(x) = B_{d, n}(1; x)$. -/
theorem simplicialBernoulliPolyEval_eq_hypergeomBernoulliPolyEval_one {R : Type*} [CommRing R]
    [Algebra ℚ R] (d n : ℕ) (x : R) :
    simplicialBernoulliPolyEval d n x = hypergeomBernoulliPolyEval d 1 n x := by
  rw [simplicialBernoulliPolyEval_def, hypergeomBernoulliPolyEval_def,
    simplicialBernoulliPolySeries_eq_hypergeomBernoulliPolySeries_one]

@[simp, grind =]
theorem aeval_simplicialBernoulliPoly {R : Type*} [CommRing R] [Algebra ℚ R] (d n : ℕ) (x : R) :
    Polynomial.aeval x (simplicialBernoulliPoly d n) = simplicialBernoulliPolyEval d n x := by
  rw [simplicialBernoulliPoly_eq_hypergeomBernoulliPoly_one,
    simplicialBernoulliPolyEval_eq_hypergeomBernoulliPolyEval_one, aeval_hypergeomBernoulliPoly]

@[simp, grind =]
theorem eval_simplicialBernoulliPoly (d n : ℕ) (x : ℚ) :
    (simplicialBernoulliPoly d n).eval x = simplicialBernoulliPolyEval d n x := by
  rw [← Polynomial.coe_aeval_eq_eval]
  exact aeval_simplicialBernoulliPoly d n x

@[simp, grind =]
theorem simplicialBernoulliPolyEval_zero_right {R : Type*} [CommRing R] [Algebra ℚ R] (d n : ℕ) :
    simplicialBernoulliPolyEval d n (0 : R) = algebraMap ℚ R (simplicialBernoulliNum d n) := by
  rw [simplicialBernoulliPolyEval_eq_hypergeomBernoulliPolyEval_one,
    hypergeomBernoulliPolyEval_zero_right, simplicialBernoulliNum_eq_hypergeomBernoulliNum_one]

@[simp, grind =]
theorem simplicialBernoulliPolyEval_zero_index {R : Type*} [CommRing R] [Algebra ℚ R]
    (d : ℕ) (x : R) : simplicialBernoulliPolyEval d 0 x = 1 := by
  rw [simplicialBernoulliPolyEval_eq_hypergeomBernoulliPolyEval_one,
    hypergeomBernoulliPolyEval_zero_index]

/-- Deformed umbral evaluation $B_{d, n}(x \oplus_d y)$ of the $\mathrm{S}_d$-Bernoulli
polynomial. -/
@[expose] noncomputable def simplicialBernoulliOplus {R : Type*} [CommRing R] [Algebra ℚ R]
    (d n : ℕ) (x y : R) : R :=
  (simplitorial d n : R) *
    PowerSeries.coeff n
      (simplicialBernoulliNumSeries d *
        (PowerSeries.rescale x (simplicialExpSeries d) *
          PowerSeries.rescale y (simplicialExpSeries d)))

/-- Definitional unfolding of `simplicialBernoulliOplus`. -/
theorem simplicialBernoulliOplus_def {R : Type*} [CommRing R] [Algebra ℚ R]
    (d n : ℕ) (x y : R) :
    simplicialBernoulliOplus d n x y =
      (simplitorial d n : R) *
        PowerSeries.coeff n
          (simplicialBernoulliNumSeries d *
            (PowerSeries.rescale x (simplicialExpSeries d) *
              PowerSeries.rescale y (simplicialExpSeries d))) := rfl

/-- Specialization bridge $B_{d, n}(x \oplus_d y) = B_{d, n}(1; x \oplus_d y)$. -/
theorem simplicialBernoulliOplus_eq_hypergeomBernoulliOplus_one {R : Type*} [CommRing R]
    [Algebra ℚ R] (d n : ℕ) (x y : R) :
    simplicialBernoulliOplus d n x y = hypergeomBernoulliOplus d 1 n x y := by
  rw [simplicialBernoulliOplus_def, hypergeomBernoulliOplus_def,
    simplicialBernoulliNumSeries_eq_hypergeomBernoulliNumSeries_one]

@[simp, grind =]
theorem simplicialBernoulliOplus_zero_right {R : Type*} [CommRing R] [Algebra ℚ R]
    (d n : ℕ) (x : R) :
    simplicialBernoulliOplus d n x 0 = simplicialBernoulliPolyEval d n x := by
  rw [simplicialBernoulliOplus_eq_hypergeomBernoulliOplus_one, hypergeomBernoulliOplus_zero_right,
    simplicialBernoulliPolyEval_eq_hypergeomBernoulliPolyEval_one]

@[simp, grind =]
theorem simplicialBernoulliOplus_zero_left {R : Type*} [CommRing R] [Algebra ℚ R]
    (d n : ℕ) (y : R) :
    simplicialBernoulliOplus d n 0 y = simplicialBernoulliPolyEval d n y := by
  rw [simplicialBernoulliOplus_eq_hypergeomBernoulliOplus_one, hypergeomBernoulliOplus_zero_left,
    simplicialBernoulliPolyEval_eq_hypergeomBernoulliPolyEval_one]

/-- Real analytic generating-series convergence: for $d \ge 1$ and
$0 < |t| < \frac{1}{2}$,
$\sum_{n=0}^{\infty} B_{d, n} \frac{t^n}{\langle n \rangle_d!} = \frac{t}{\exp_d(t) - 1}$. -/
theorem hasSum_real_simplicialBernoulliNum {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht0 : t ≠ 0)
    (ht : |t| < 1 / 2) :
    HasSum (fun n : ℕ ↦ (simplicialBernoulliNum d n : ℝ) * t ^ n / (simplitorial d n : ℝ))
      (t / (realSimplicialExp d t - 1)) := by
  have h := hasSum_real_hypergeomBernoulliNum_div_sub_partialSum hd le_rfl ht0 ht
  simp only [pow_one, simplitorial_one_right, Nat.cast_one, div_one, Nat.sub_self,
    simplicialExpPartialSum_zero_index] at h
  exact h.congr_fun fun n ↦ by rw [simplicialBernoulliNum_eq_hypergeomBernoulliNum_one]

/-- Complex analytic generating-series convergence: for $d \ge 1$ and
$0 < \|t\| < \frac{1}{2}$,
$\sum_{n=0}^{\infty} B_{d, n} \frac{t^n}{\langle n \rangle_d!} = \frac{t}{\exp_d(t) - 1}$. -/
theorem hasSum_complex_simplicialBernoulliNum {d : ℕ} (hd : 1 ≤ d) {t : ℂ} (ht0 : t ≠ 0)
    (ht : ‖t‖ < 1 / 2) :
    HasSum (fun n : ℕ ↦ (simplicialBernoulliNum d n : ℂ) * t ^ n / (simplitorial d n : ℂ))
      (t / (complexSimplicialExp d t - 1)) := by
  have h := hasSum_complex_hypergeomBernoulliNum_div_sub_partialSum hd le_rfl ht0 ht
  simp only [pow_one, simplitorial_one_right, Nat.cast_one, div_one, Nat.sub_self,
    simplicialExpPartialSum_zero_index] at h
  exact h.congr_fun fun n ↦ by rw [simplicialBernoulliNum_eq_hypergeomBernoulliNum_one]

/-- Real analytic generating-series convergence: for $d \ge 1$,
$x \in \mathbb{R}$, and $0 < |t| < \frac{1}{2}$,
$\sum_{n=0}^{\infty} B_{d, n}(x) \frac{t^n}{\langle n \rangle_d!} =
\frac{t \exp_d(x t)}{\exp_d(t) - 1}$. -/
theorem hasSum_real_simplicialBernoulliPoly {d : ℕ} (hd : 1 ≤ d) (x : ℝ) {t : ℝ} (ht0 : t ≠ 0)
    (ht : |t| < 1 / 2) :
    HasSum (fun n : ℕ ↦ simplicialBernoulliPolyEval d n x * t ^ n / (simplitorial d n : ℝ))
      (t * realSimplicialExp d (x * t) / (realSimplicialExp d t - 1)) := by
  have h := hasSum_real_hypergeomBernoulliPoly_div_sub_partialSum hd le_rfl x ht0 ht
  simp only [pow_one, simplitorial_one_right, Nat.cast_one, div_one, Nat.sub_self,
    simplicialExpPartialSum_zero_index] at h
  exact h.congr_fun fun n ↦ by rw [simplicialBernoulliPolyEval_eq_hypergeomBernoulliPolyEval_one]

/-- Complex analytic generating-series convergence: for $d \ge 1$,
$z \in \mathbb{C}$, and $0 < \|t\| < \frac{1}{2}$,
$\sum_{n=0}^{\infty} B_{d, n}(z) \frac{t^n}{\langle n \rangle_d!} =
\frac{t \exp_d(z t)}{\exp_d(t) - 1}$. -/
theorem hasSum_complex_simplicialBernoulliPoly {d : ℕ} (hd : 1 ≤ d) (z : ℂ) {t : ℂ} (ht0 : t ≠ 0)
    (ht : ‖t‖ < 1 / 2) :
    HasSum (fun n : ℕ ↦ simplicialBernoulliPolyEval d n z * t ^ n / (simplitorial d n : ℂ))
      (t * complexSimplicialExp d (z * t) / (complexSimplicialExp d t - 1)) := by
  have h := hasSum_complex_hypergeomBernoulliPoly_div_sub_partialSum hd le_rfl z ht0 ht
  simp only [pow_one, simplitorial_one_right, Nat.cast_one, div_one, Nat.sub_self,
    simplicialExpPartialSum_zero_index] at h
  exact h.congr_fun fun n ↦ by rw [simplicialBernoulliPolyEval_eq_hypergeomBernoulliPolyEval_one]

end Papers.arxiv_2603_28940
