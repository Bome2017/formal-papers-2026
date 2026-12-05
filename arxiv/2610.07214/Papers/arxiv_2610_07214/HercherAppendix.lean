module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shen Harman, Dana Paquin, "The One-Power
   Erdős Conjecture for Primes $p \equiv 7 \pmod{36}$", arXiv:2610.07214,
   https://arxiv.org/abs/2610.07214. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Appendix A: Correction to Hercher's Logarithmic Error Bound

Formalization of Appendix A (`sec:hercher` and `lem:herchercorrected`) of Shen Harman and Dana
Paquin, *"The One-Power Erdős Conjecture for Primes $p \equiv 7 \pmod{36}$"* (`arXiv:2610.07214`).

## Main declarations

- `hercherErr`, `hercherErr_def`, `hercherErr_zero`: The logarithmic approximation remainder
  $e(x) = \log(1 - kx) - k \log(1 - x) - \binom{k}{2} \log(1 - x^2)$.
- `hercherCoeff`, `hercherCoeff_def`, `hercherCoeff_nonneg`, `hercherCoeff_pos`,
  `hercherCoeff_mono_k`: The Taylor series coefficients $c_n(k)$ of $-e(x)$ for $n \ge 3$,
  together with nonnegativity, strict positivity for $k \ge 2, n \ge 3$, and monotonicity in $k$.
- `hasSum_neg_hercherErr`: Convergent power series expansion
  $-e(x) = \sum_{n \ge 3} c_n(k) x^n$ for $k \ge 2$ and $0 < x < 1/k$.
- `hercherErr_neg_and_cubed_lt`, `hercher_original_bound_false`, `hercher_original_lemma_false`:
  Positivity of $-e(x)$, the cubic lower bound $\frac{k^3 - k}{3} x^3 < |e(x)|$, and refutation
  of Hercher's claimed bound $|e(x)| < 18 x^3$ for all $k \ge 4$ (and $2660 x^3 < |e(x)|$ at
  $k = 20$).
- `abs_hercherErr_div_cube_mono`, `abs_hercherErr_at_20_inv_25`,
  `hercher_sup_sharp_and_display_erratum`, `hercher_corrected_bound`: Monotonicity of $|e(x)| / x^3$
  in both $k$ and $x$, tight enclosure $7636.79 < |e(1/25)| / (1/25)^3 < 7636.7901$ at $k = 20$,
  and the corrected uniform bound $|e(x)| < 7637 x^3$ for $2 \le k \le 20$ and $0 < x \le 1/25$.
- `hercherTailFactor`, `hercherTailFactor_def`, `hercherTailFactor_pos`,
  `summable_hercherErr_prime_gt`, `hercherTailFactor_eq_tprod`: The genuine Euler-product tail
  error factor $f(m, k) = \exp(\sum_{p > m} e(p^{-2})) = \prod_{p > m} \frac{1 - k p^{-2}}
  {(1 - p^{-2})^k (1 - p^{-4})^{\binom{k}{2}}}$.
- `tsum_prime_gt_inv_pow_six_lt`, `tsum_abs_hercherErr_prime_gt_lt`, `hercher_propagated_bound`:
  Telescoping bound $\sum_{p > m} p^{-6} < \frac{1}{5} m^{-5}$ over primes $p > m$ and propagation
  of the constant $7637$ to $|\log f(m, k)| < \frac{7637}{5} m^{-5} < 1530 m^{-5}$ (and
  $< 16 \cdot 10^{-33}$ at $m = 10^7$).

## Source correspondence

- Appendix A (`sec:hercher`), error definition and series expansion: `hercherErr`,
  `hercherCoeff`, `hasSum_neg_hercherErr`.
- Appendix A (`sec:hercher`), refutation of $|e(x)| < 18 x^3$: `hercherErr_neg_and_cubed_lt`,
  `hercher_original_bound_false`, `hercher_original_lemma_false`.
- Appendix A, `lem:herchercorrected`: `abs_hercherErr_div_cube_mono`, `abs_hercherErr_at_20_inv_25`,
  `hercher_sup_sharp_and_display_erratum`, `hercher_corrected_bound`.
- Appendix A (`sec:hercher`, Impact on Hercher's computation): `hercherTailFactor`,
  `hercherTailFactor_eq_tprod`, `tsum_prime_gt_inv_pow_six_lt`, `tsum_abs_hercherErr_prime_gt_lt`,
  `hercher_propagated_bound`.

## Formalization Notes

- In the proof of `lem:herchercorrected` (`Harman-Paquin-arXiv.tex`), the intermediate numerical
  evaluation of $25^3 \lvert \log \tfrac{1}{5} - 20 \log \tfrac{24}{25} -
  190 \log(1 - \tfrac{1}{625}) \rvert$ is printed as `7636.7967...`, whereas the exact value is
  `7636.7900359995...` (strictly below `7636.7901`, proved in
  `hercher_sup_sharp_and_display_erratum`). Both the lemma statement `7636.79...` and the bound
  `< 7637` remain true.
-/

namespace Papers.arxiv_2610_07214

@[expose] public section

/-- Remainder `e(x) = \log(1 - kx) - k \log(1 - x) - \binom{k}{2} \log(1 - x^2)` in the
logarithmic approximation of prime-argument Euler products. -/
noncomputable def hercherErr (k : ℕ) (x : ℝ) : ℝ :=
  Real.log (1 - k * x) - k * Real.log (1 - x) - (Nat.choose k 2 : ℝ) * Real.log (1 - x ^ 2)

/-- Definitional unfolding of `hercherErr`. -/
theorem hercherErr_def (k : ℕ) (x : ℝ) :
    hercherErr k x =
      Real.log (1 - k * x) - k * Real.log (1 - x) -
        (Nat.choose k 2 : ℝ) * Real.log (1 - x ^ 2) :=
  rfl

@[simp, grind =]
theorem hercherErr_zero (k : ℕ) : hercherErr k 0 = 0 := by
  simp [hercherErr_def]

/-- Series coefficient `c_n(k)` in `-e(x) = \sum_{n \ge 3} c_n(k) x^n`, equal to `(k^n - k) / n`
for odd `n` and `(k^n - k^2) / n` for even `n`. -/
noncomputable def hercherCoeff (k n : ℕ) : ℝ :=
  if Odd n then ((k : ℝ) ^ n - k) / n else ((k : ℝ) ^ n - k ^ 2) / n

/-- Definitional unfolding of `hercherCoeff`. -/
theorem hercherCoeff_def (k n : ℕ) :
    hercherCoeff k n =
      if Odd n then ((k : ℝ) ^ n - k) / n else ((k : ℝ) ^ n - k ^ 2) / n :=
  rfl

@[simp, grind =]
theorem hercherCoeff_zero (k : ℕ) : hercherCoeff k 0 = 0 := by
  simp [hercherCoeff_def]

@[simp, grind =]
theorem hercherCoeff_one (k : ℕ) : hercherCoeff k 1 = 0 := by
  simp [hercherCoeff_def]

@[simp, grind =]
theorem hercherCoeff_two (k : ℕ) : hercherCoeff k 2 = 0 := by
  simp [hercherCoeff_def]

@[simp, grind =]
theorem hercherCoeff_three (k : ℕ) : hercherCoeff k 3 = ((k : ℝ) ^ 3 - k) / 3 := by
  have h : Odd 3 := by decide
  simp [hercherCoeff_def, h]

/-- Every Taylor coefficient `hercherCoeff k n` is nonnegative for all `k, n : ℕ`. -/
theorem hercherCoeff_nonneg (k n : ℕ) : 0 ≤ hercherCoeff k n := by
  rw [hercherCoeff_def]
  split_ifs with hn
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp at hn
    · have hkn : (k : ℝ) ≤ (k : ℝ) ^ n := by exact_mod_cast Nat.le_self_pow hn0 k
      exact div_nonneg (sub_nonneg.mpr hkn) (Nat.cast_nonneg n)
  · rcases n with _ | _ | n
    · simp
    · simp at hn
    · have hk2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ (n + 2) := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp
        · exact_mod_cast Nat.pow_le_pow_right (Nat.pos_of_ne_zero hk0) (by omega)
      exact div_nonneg (sub_nonneg.mpr hk2) (Nat.cast_nonneg (n + 2))

/-- For `2 ≤ k` and `3 ≤ n`, the series coefficient `hercherCoeff k n` is strictly positive. -/
theorem hercherCoeff_pos {k n : ℕ} (hk : 2 ≤ k) (hn : 3 ≤ n) : 0 < hercherCoeff k n := by
  rw [hercherCoeff_def]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  split_ifs with hodd
  · have hknR : (k : ℝ) < (k : ℝ) ^ n := by
      simpa using pow_lt_pow_right₀ hk1 (by omega : 1 < n)
    exact div_pos (sub_pos.mpr hknR) hn0
  · have hk2R : (k : ℝ) ^ 2 < (k : ℝ) ^ n := pow_lt_pow_right₀ hk1 (by omega : 2 < n)
    exact div_pos (sub_pos.mpr hk2R) hn0

/-- For every `n : ℕ`, the series coefficient `hercherCoeff k n` is nondecreasing in `k`. -/
theorem hercherCoeff_mono_k {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (n : ℕ) :
    hercherCoeff k₁ n ≤ hercherCoeff k₂ n := by
  rw [hercherCoeff_def, hercherCoeff_def]
  split_ifs with hodd
  · rcases n with _ | n
    · simp at hodd
    · have h1 : k₁ ≤ k₁ ^ (n + 1) := Nat.le_self_pow (Nat.succ_ne_zero n) k₁
      have h2 : k₂ ≤ k₂ ^ (n + 1) := Nat.le_self_pow (Nat.succ_ne_zero n) k₂
      have hsub : k₁ ^ (n + 1) - k₁ ≤ k₂ ^ (n + 1) - k₂ := by
        have hm₁ : k₁ ^ (n + 1) - k₁ = k₁ * (k₁ ^ n - 1) := by
          rw [Nat.mul_sub_left_distrib, mul_one, Nat.mul_comm, ← Nat.pow_succ]
        have hm₂ : k₂ ^ (n + 1) - k₂ = k₂ * (k₂ ^ n - 1) := by
          rw [Nat.mul_sub_left_distrib, mul_one, Nat.mul_comm, ← Nat.pow_succ]
        rw [hm₁, hm₂]
        exact Nat.mul_le_mul hk (Nat.sub_le_sub_right (Nat.pow_le_pow_left hk _) 1)
      have hsubR : (k₁ : ℝ) ^ (n + 1) - k₁ ≤ (k₂ : ℝ) ^ (n + 1) - k₂ := by
        have hcast := (Nat.cast_le (α := ℝ)).2 hsub
        rwa [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_pow, Nat.cast_pow] at hcast
      exact div_le_div_of_nonneg_right hsubR (Nat.cast_nonneg (n + 1))
  · rcases n with _ | _ | n
    · simp
    · simp at hodd
    · have h1 : k₁ ^ 2 ≤ k₁ ^ (n + 2) := by
        rcases eq_or_ne k₁ 0 with rfl | hk0
        · simp
        · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hk0) (by omega)
      have h2 : k₂ ^ 2 ≤ k₂ ^ (n + 2) := by
        rcases eq_or_ne k₂ 0 with rfl | hk0
        · simp
        · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hk0) (by omega)
      have hsub : k₁ ^ (n + 2) - k₁ ^ 2 ≤ k₂ ^ (n + 2) - k₂ ^ 2 := by
        have hm₁ : k₁ ^ (n + 2) - k₁ ^ 2 = k₁ ^ 2 * (k₁ ^ n - 1) := by
          rw [Nat.mul_sub_left_distrib, mul_one, ← Nat.pow_add, add_comm 2 n]
        have hm₂ : k₂ ^ (n + 2) - k₂ ^ 2 = k₂ ^ 2 * (k₂ ^ n - 1) := by
          rw [Nat.mul_sub_left_distrib, mul_one, ← Nat.pow_add, add_comm 2 n]
        rw [hm₁, hm₂]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left hk 2)
          (Nat.sub_le_sub_right (Nat.pow_le_pow_left hk _) 1)
      have hsubR : (k₁ : ℝ) ^ (n + 2) - k₁ ^ 2 ≤ (k₂ : ℝ) ^ (n + 2) - k₂ ^ 2 := by
        have hcast := (Nat.cast_le (α := ℝ)).2 hsub
        rwa [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_pow, Nat.cast_pow,
          Nat.cast_pow, Nat.cast_pow] at hcast
      exact div_le_div_of_nonneg_right hsubR (Nat.cast_nonneg (n + 2))

/-- For `2 ≤ k` and `0 < x` with `(k : ℝ) * x < 1`, `-hercherErr k x` expands as the convergent
power series `∑_{n ≥ 0} hercherCoeff k (n + 3) * x ^ (n + 3)`. -/
theorem hasSum_neg_hercherErr {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx0 : 0 < x)
    (hxk : (k : ℝ) * x < 1) :
    HasSum (fun n : ℕ ↦ hercherCoeff k (n + 3) * x ^ (n + 3)) (-hercherErr k x) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hx1 : x < 1 := by nlinarith
  have habskx : |(k : ℝ) * x| < 1 := abs_lt.mpr ⟨by nlinarith, hxk⟩
  have habsx : |x| < 1 := abs_lt.mpr ⟨by linarith, hx1⟩
  have habsnegx : |-x| < 1 := by simpa using habsx
  have hS1 := Real.hasSum_pow_div_log_of_abs_lt_one habskx
  have hS2 := Real.hasSum_pow_div_log_of_abs_lt_one habsx
  have hS3 := Real.hasSum_pow_div_log_of_abs_lt_one habsnegx
  have h1subx : (0 : ℝ) < 1 - x := sub_pos.mpr hx1
  have h1addx : (0 : ℝ) < 1 + x := by linarith
  have hlog2 : -Real.log (1 - x) + -Real.log (1 - (-x)) = -Real.log (1 - x ^ 2) := by
    have hmul : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
    rw [sub_neg_eq_add, hmul, Real.log_mul h1subx.ne' h1addx.ne']
    ring
  have hS23 :
      HasSum (fun n : ℕ ↦ x ^ (n + 1) / (n + 1) + (-x) ^ (n + 1) / (n + 1))
        (-Real.log (1 - x ^ 2)) := by
    rw [← hlog2]
    exact hS2.add hS3
  have hComb := (hS1.sub (hS2.mul_left (k : ℝ))).sub (hS23.mul_left (Nat.choose k 2 : ℝ))
  have hTarget :
      -Real.log (1 - (k : ℝ) * x) - (k : ℝ) * -Real.log (1 - x) -
          (Nat.choose k 2 : ℝ) * -Real.log (1 - x ^ 2) =
        -hercherErr k x := by
    rw [hercherErr_def]
    ring
  have hTerm :
      ∀ n : ℕ,
        ((k : ℝ) * x) ^ (n + 1) / (n + 1) - (k : ℝ) * (x ^ (n + 1) / (n + 1)) -
            (Nat.choose k 2 : ℝ) * (x ^ (n + 1) / (n + 1) + (-x) ^ (n + 1) / (n + 1)) =
          hercherCoeff k (n + 1) * x ^ (n + 1) := by
    intro n
    rw [hercherCoeff_def, Nat.cast_choose_two]
    push_cast
    split_ifs with hodd
    · rw [hodd.neg_pow]
      ring
    · rw [(Nat.not_odd_iff_even.mp hodd).neg_pow]
      ring
  have hShifted :
      HasSum (fun n : ℕ ↦ hercherCoeff k (n + 1) * x ^ (n + 1)) (-hercherErr k x) := by
    simpa only [hTarget, hTerm] using hComb
  refine (hasSum_nat_add_iff (f := fun n : ℕ ↦ hercherCoeff k (n + 1) * x ^ (n + 1)) 2).mpr ?_
  simpa [Finset.sum_range_succ, add_assoc] using hShifted

/-- For `2 ≤ k` and `0 < x` with `(k : ℝ) * x < 1`, the remainder `hercherErr k x` is strictly
negative and satisfies `(((k : ℝ) ^ 3 - k) / 3) * x ^ 3 < |hercherErr k x|`. -/
theorem hercherErr_neg_and_cubed_lt {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx0 : 0 < x)
    (hxk : (k : ℝ) * x < 1) :
    hercherErr k x < 0 ∧ (((k : ℝ) ^ 3 - k) / 3) * x ^ 3 < |hercherErr k x| := by
  have hSum := hasSum_neg_hercherErr hk hx0 hxk
  have h1pos : 0 < hercherCoeff k 4 * x ^ 4 :=
    mul_pos (hercherCoeff_pos hk (by omega)) (pow_pos hx0 4)
  have hlt : hercherCoeff k 3 * x ^ 3 < -hercherErr k x :=
    lt_hasSum hSum 0
      (fun j hj ↦ mul_nonneg (hercherCoeff_nonneg k (j + 3)) (pow_nonneg hx0.le _))
      1 one_ne_zero h1pos
  have h0pos : 0 < (((k : ℝ) ^ 3 - k) / 3) * x ^ 3 := by
    have hc3 : 0 < hercherCoeff k 3 := hercherCoeff_pos hk (by omega)
    rw [hercherCoeff_three] at hc3
    exact mul_pos hc3 (pow_pos hx0 3)
  rw [hercherCoeff_three] at hlt
  have hneg : hercherErr k x < 0 := by linarith
  refine ⟨hneg, ?_⟩
  rwa [abs_of_neg hneg]

/-- Refutation of Hercher's claimed bound `|e(x)| < 18 * x ^ 3`: for every `4 ≤ k` and every
`0 < x` with `(k : ℝ) * x < 1`, we have `18 * x ^ 3 < |hercherErr k x|`, and at `k = 20` we have
`2660 * x ^ 3 < |hercherErr 20 x|` for all `0 < x < 1 / 20`. -/
theorem hercher_original_bound_false :
    (∀ {k : ℕ}, 4 ≤ k → ∀ {x : ℝ}, 0 < x → (k : ℝ) * x < 1 →
      18 * x ^ 3 < |hercherErr k x|) ∧
      (∀ {x : ℝ}, 0 < x → x < 1 / 20 → 2660 * x ^ 3 < |hercherErr 20 x|) := by
  refine ⟨?_, ?_⟩
  · intro k hk x hx0 hxk
    have hcub := (hercherErr_neg_and_cubed_lt (by omega : 2 ≤ k) hx0 hxk).2
    have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := by linarith
    have hk4 : (0 : ℝ) ≤ (k : ℝ) - 4 := by linarith
    have hfact : (k : ℝ) ^ 3 - k - 60 = ((k : ℝ) - 4) * ((k : ℝ) ^ 2 + 4 * k + 15) := by ring
    have hnonneg : 0 ≤ ((k : ℝ) - 4) * ((k : ℝ) ^ 2 + 4 * k + 15) := by positivity
    have hcoeff : (18 : ℝ) < ((k : ℝ) ^ 3 - k) / 3 := by linarith
    have hx3 : 0 < x ^ 3 := pow_pos hx0 3
    have hmul : (18 : ℝ) * x ^ 3 < (((k : ℝ) ^ 3 - k) / 3) * x ^ 3 :=
      mul_lt_mul_of_pos_right hcoeff hx3
    exact lt_trans hmul hcub
  · intro x hx0 hx20
    have hxk : (20 : ℝ) * x < 1 := by linarith
    have hcub := (hercherErr_neg_and_cubed_lt (by omega : 2 ≤ 20) hx0 hxk).2
    have h2660 : (2660 : ℝ) = ((20 : ℝ) ^ 3 - 20) / 3 := by norm_num
    linarith

/-- Explicit negation of Hercher's literal stated inequality `|e(x)| < 18 * x ^ 3` on the domain
`2 ≤ k ≤ 20`, `0 < x ≤ 1 / 9`, `(k : ℝ) * x ≤ 4 / 5`. -/
theorem hercher_original_lemma_false :
    ¬ (∀ k : ℕ, 2 ≤ k → k ≤ 20 → ∀ x : ℝ, 0 < x → x ≤ 1 / 9 → (k : ℝ) * x ≤ 4 / 5 →
      |hercherErr k x| < 18 * x ^ 3) := by
  intro h
  have h18 := h 20 (by omega) (by omega) (1 / 25) (by norm_num) (by norm_num) (by norm_num)
  have h2660 := hercher_original_bound_false.2 (x := 1 / 25) (by norm_num) (by norm_num)
  linarith

/-- Monotonicity of `|hercherErr k x| / x ^ 3` in both `k` and `x`: for `2 ≤ k₁ ≤ k₂` and
`0 < x₁ ≤ x₂` with `(k₂ : ℝ) * x₂ < 1`, we have
`|hercherErr k₁ x₁| / x₁ ^ 3 ≤ |hercherErr k₂ x₂| / x₂ ^ 3`. -/
theorem abs_hercherErr_div_cube_mono {k₁ k₂ : ℕ} (hk₁ : 2 ≤ k₁) (hk : k₁ ≤ k₂)
    {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx : x₁ ≤ x₂) (hxk₂ : (k₂ : ℝ) * x₂ < 1) :
    |hercherErr k₁ x₁| / x₁ ^ 3 ≤ |hercherErr k₂ x₂| / x₂ ^ 3 := by
  have hk₂ : 2 ≤ k₂ := le_trans hk₁ hk
  have hx₂ : 0 < x₂ := lt_of_lt_of_le hx₁ hx
  have hkR : (k₁ : ℝ) ≤ k₂ := by exact_mod_cast hk
  have hxk₁ : (k₁ : ℝ) * x₁ < 1 := by
    calc
      (k₁ : ℝ) * x₁ ≤ (k₂ : ℝ) * x₁ := mul_le_mul_of_nonneg_right hkR hx₁.le
      _ ≤ (k₂ : ℝ) * x₂ := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg k₂)
      _ < 1 := hxk₂
  have hSum₁ := (hasSum_neg_hercherErr hk₁ hx₁ hxk₁).div_const (x₁ ^ 3)
  have hSum₂ := (hasSum_neg_hercherErr hk₂ hx₂ hxk₂).div_const (x₂ ^ 3)
  have hneg₁ := (hercherErr_neg_and_cubed_lt hk₁ hx₁ hxk₁).1
  have hneg₂ := (hercherErr_neg_and_cubed_lt hk₂ hx₂ hxk₂).1
  have hTerm₁ :
      ∀ n : ℕ, hercherCoeff k₁ (n + 3) * x₁ ^ (n + 3) / x₁ ^ 3 =
        hercherCoeff k₁ (n + 3) * x₁ ^ n := by
    intro n
    have hx1ne : x₁ ≠ 0 := hx₁.ne'
    rw [pow_add]
    field_simp
  have hTerm₂ :
      ∀ n : ℕ, hercherCoeff k₂ (n + 3) * x₂ ^ (n + 3) / x₂ ^ 3 =
        hercherCoeff k₂ (n + 3) * x₂ ^ n := by
    intro n
    have hx2ne : x₂ ≠ 0 := hx₂.ne'
    rw [pow_add]
    field_simp
  simp_rw [hTerm₁] at hSum₁
  simp_rw [hTerm₂] at hSum₂
  rw [abs_of_neg hneg₁, abs_of_neg hneg₂]
  refine hasSum_le (fun n ↦ ?_) hSum₁ hSum₂
  exact mul_le_mul (hercherCoeff_mono_k hk (n + 3)) (pow_le_pow_left₀ hx₁.le hx n)
    (pow_nonneg hx₁.le n) (hercherCoeff_nonneg k₂ (n + 3))

/-- Exact logarithmic expression for `|hercherErr 20 (1 / 25)| / (1 / 25) ^ 3`. -/
theorem abs_hercherErr_at_20_inv_25 :
    |hercherErr 20 (1 / 25)| / (1 / 25 : ℝ) ^ 3 =
      25 ^ 3 * |Real.log (1 / 5) - 20 * Real.log (24 / 25) -
        190 * Real.log (1 - 1 / 625)| := by
  have hchoose : Nat.choose 20 2 = 190 := by decide
  rw [hercherErr_def, hchoose]
  have h1 : (1 : ℝ) - (20 : ℕ) * (1 / 25) = 1 / 5 := by norm_num
  have h2 : (1 : ℝ) - 1 / 25 = 24 / 25 := by norm_num
  have h3 : (1 : ℝ) - (1 / 25 : ℝ) ^ 2 = 1 - 1 / 625 := by norm_num
  have h4 : ((20 : ℕ) : ℝ) = 20 := by norm_num
  have h5 : ((190 : ℕ) : ℝ) = 190 := by norm_num
  rw [h1, h2, h3, h4, h5]
  ring

private lemma log_div_two_mul_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (n : ℕ) :
    2 * (∑ i ∈ Finset.range n, u ^ (2 * i + 1) / (2 * i + 1)) ≤ Real.log ((1 + u) / (1 - u)) ∧
      Real.log ((1 + u) / (1 - u)) ≤
        2 * (∑ i ∈ Finset.range n, u ^ (2 * i + 1) / (2 * i + 1)) +
          2 * (u ^ (2 * n + 1) / (1 - u ^ 2)) := by
  have hlo := Real.sum_range_le_log_div hu0 hu1 n
  have hhi := Real.log_div_le_sum_range_add hu0 hu1 n
  constructor <;> linarith

/-- Tight numerical enclosure `7636.79 < |hercherErr 20 (1 / 25)| / (1 / 25) ^ 3 < 7636.7901`
(and in particular `< 7636.7967`), proving sharpness of the bound `7637` and refuting the
intermediate display `7636.7967...` in the proof of the corrected lemma (true value
`7636.7900359995...`). -/
theorem hercher_sup_sharp_and_display_erratum :
    (7636.79 : ℝ) < |hercherErr 20 (1 / 25)| / (1 / 25 : ℝ) ^ 3 ∧
      |hercherErr 20 (1 / 25)| / (1 / 25 : ℝ) ^ 3 < 7636.7901 := by
  have hneg : hercherErr 20 (1 / 25) < 0 :=
    (hercherErr_neg_and_cubed_lt (by omega : 2 ≤ 20) (by norm_num) (by norm_num)).1
  have hchoose : Nat.choose 20 2 = 190 := by decide
  have hval :
      |hercherErr 20 (1 / 25)| / (1 / 25 : ℝ) ^ 3 =
        25 ^ 3 * (2 * Real.log 2 + Real.log (5 / 4) -
          20 * Real.log (25 / 24) - 190 * Real.log (625 / 624)) := by
    rw [abs_of_neg hneg, hercherErr_def, hchoose]
    have hlog15 :
        Real.log (1 - (20 : ℕ) * (1 / 25 : ℝ)) = -(2 * Real.log 2 + Real.log (5 / 4)) := by
      have h5 : (1 - (20 : ℕ) * (1 / 25 : ℝ)) = (5 : ℝ)⁻¹ := by norm_num
      rw [h5, Real.log_inv]
      have h5mul : (5 : ℝ) = 2 ^ 2 * (5 / 4) := by norm_num
      rw [h5mul, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      norm_num
    have hlog24 : Real.log (1 - (1 / 25 : ℝ)) = -Real.log (25 / 24) := by
      have h24 : (1 - (1 / 25 : ℝ)) = (25 / 24 : ℝ)⁻¹ := by norm_num
      rw [h24, Real.log_inv]
    have hlog624 : Real.log (1 - (1 / 25 : ℝ) ^ 2) = -Real.log (625 / 624) := by
      have h624 : (1 - (1 / 25 : ℝ) ^ 2) = (625 / 624 : ℝ)⁻¹ := by norm_num
      rw [h624, Real.log_inv]
    rw [hlog15, hlog24, hlog624]
    push_cast
    ring
  have hb2 := log_div_two_mul_bounds (u := 1 / 3) (by norm_num) (by norm_num) 11
  have hb54 := log_div_two_mul_bounds (u := 1 / 9) (by norm_num) (by norm_num) 5
  have hb25 := log_div_two_mul_bounds (u := 1 / 49) (by norm_num) (by norm_num) 3
  have hb625 := log_div_two_mul_bounds (u := 1 / 1249) (by norm_num) (by norm_num) 2
  have hu2 : (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 := by norm_num
  have hu54 : (1 + (1 / 9 : ℝ)) / (1 - 1 / 9) = 5 / 4 := by norm_num
  have hu25 : (1 + (1 / 49 : ℝ)) / (1 - 1 / 49) = 25 / 24 := by norm_num
  have hu625 : (1 + (1 / 1249 : ℝ)) / (1 - 1 / 1249) = 625 / 624 := by norm_num
  rw [hu2] at hb2
  rw [hu54] at hb54
  rw [hu25] at hb25
  rw [hu625] at hb625
  rw [hval]
  refine ⟨?_, ?_⟩
  · have hnum :
        (7636.79 : ℝ) <
          25 ^ 3 *
            (2 * (2 * ∑ i ∈ Finset.range 11, (1 / 3 : ℝ) ^ (2 * i + 1) / (2 * i + 1)) +
              (2 * ∑ i ∈ Finset.range 5, (1 / 9 : ℝ) ^ (2 * i + 1) / (2 * i + 1)) -
              20 * (2 * ∑ i ∈ Finset.range 3, (1 / 49 : ℝ) ^ (2 * i + 1) / (2 * i + 1) +
                2 * ((1 / 49 : ℝ) ^ (2 * 3 + 1) / (1 - (1 / 49 : ℝ) ^ 2))) -
              190 * (2 * ∑ i ∈ Finset.range 2, (1 / 1249 : ℝ) ^ (2 * i + 1) / (2 * i + 1) +
                2 * ((1 / 1249 : ℝ) ^ (2 * 2 + 1) / (1 - (1 / 1249 : ℝ) ^ 2)))) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb2.1, hb54.1, hb25.2, hb625.2]
  · have hnum :
        (25 : ℝ) ^ 3 *
            (2 * (2 * ∑ i ∈ Finset.range 11, (1 / 3 : ℝ) ^ (2 * i + 1) / (2 * i + 1) +
                2 * ((1 / 3 : ℝ) ^ (2 * 11 + 1) / (1 - (1 / 3 : ℝ) ^ 2))) +
              (2 * ∑ i ∈ Finset.range 5, (1 / 9 : ℝ) ^ (2 * i + 1) / (2 * i + 1) +
                2 * ((1 / 9 : ℝ) ^ (2 * 5 + 1) / (1 - (1 / 9 : ℝ) ^ 2))) -
              20 * (2 * ∑ i ∈ Finset.range 3, (1 / 49 : ℝ) ^ (2 * i + 1) / (2 * i + 1)) -
              190 * (2 * ∑ i ∈ Finset.range 2,
                (1 / 1249 : ℝ) ^ (2 * i + 1) / (2 * i + 1))) <
          7636.7901 := by
      norm_num [Finset.sum_range_succ]
    linarith [hb2.2, hb54.2, hb25.1, hb625.1]

/-- Corrected form of Hercher's logarithmic error bound: for integers `2 ≤ k ≤ 20` and real
`0 < x ≤ 1 / 25`, `|hercherErr k x| < 7637 * x ^ 3`. -/
theorem hercher_corrected_bound {k : ℕ} (hk₂ : 2 ≤ k) (hk₂₀ : k ≤ 20)
    {x : ℝ} (hx₀ : 0 < x) (hx₂₅ : x ≤ 1 / 25) :
    |hercherErr k x| < 7637 * x ^ 3 := by
  have hmono : |hercherErr k x| / x ^ 3 ≤ |hercherErr 20 (1 / 25)| / (1 / 25 : ℝ) ^ 3 :=
    abs_hercherErr_div_cube_mono hk₂ hk₂₀ hx₀ hx₂₅ (by norm_num)
  have hsup : |hercherErr 20 (1 / 25)| / (1 / 25 : ℝ) ^ 3 < 7636.7901 :=
    hercher_sup_sharp_and_display_erratum.2
  have hdiv : |hercherErr k x| / x ^ 3 < 7637 := by linarith
  exact (div_lt_iff₀ (pow_pos hx₀ 3)).mp hdiv

private lemma summable_shift_inv_pow_six (m : ℕ) (hm : 1 ≤ m) :
    Summable (fun k : ℕ ↦ ((k + m + 1 : ℕ) : ℝ)⁻¹ ^ 6) ∧
      ∑' k : ℕ, ((k + m + 1 : ℕ) : ℝ)⁻¹ ^ 6 < (1 / 5 : ℝ) * (m : ℝ)⁻¹ ^ 5 := by
  let g : ℕ → ℝ := fun k ↦ ((k + m : ℕ) : ℝ)⁻¹ ^ 5
  let h : ℕ → ℝ := fun k ↦ (1 / 5 : ℝ) * (g k - g (k + 1))
  let f : ℕ → ℝ := fun k ↦ ((k + m + 1 : ℕ) : ℝ)⁻¹ ^ 6
  have hgNonneg : ∀ k : ℕ, 0 ≤ g k - g (k + 1) := by
    intro k
    have hkmPos : (0 : ℝ) < ((k + m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkmLe : ((k + m : ℕ) : ℝ) ≤ ((k + 1 + m : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k + m ≤ k + 1 + m)
    have hgle : g (k + 1) ≤ g k := by
      dsimp [g]
      gcongr
    exact sub_nonneg.mpr hgle
  have hgTend : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have hcast :
        g = fun k : ℕ ↦ (((k : ℝ) + (m : ℝ))⁻¹) ^ 5 := by
      ext k
      simp [g, Nat.cast_add]
    rw [hcast]
    have h0 : ((0 : ℝ) ^ 5) = 0 := by norm_num
    rw [← h0]
    refine Filter.Tendsto.pow ?_ 5
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hSumDiff : HasSum (fun k : ℕ ↦ g k - g (k + 1)) ((m : ℝ)⁻¹ ^ 5) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hgNonneg]
    have hpartial :
        (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (g k - g (k + 1))) = fun N : ℕ ↦ g 0 - g N := by
      ext N
      exact Finset.sum_range_sub' g N
    rw [hpartial]
    have hg0 : g 0 = (m : ℝ)⁻¹ ^ 5 := by simp [g]
    simpa [hg0] using tendsto_const_nhds.sub hgTend
  have hSumH : HasSum h ((1 / 5 : ℝ) * (m : ℝ)⁻¹ ^ 5) := hSumDiff.mul_left (1 / 5)
  have hflt : ∀ k : ℕ, f k < h k := by
    intro k
    set a : ℝ := ((k + m : ℕ) : ℝ)
    have ha1 : (1 : ℝ) ≤ a := by
      dsimp [a]
      exact_mod_cast (by omega : 1 ≤ k + m)
    have haPos : 0 < a := by linarith
    have ha1Pos : 0 < a + 1 := by linarith
    have hfk : f k = (a + 1)⁻¹ ^ 6 := by
      have hcast : ((k + m + 1 : ℕ) : ℝ) = a + 1 := by
        simp [a, Nat.cast_add]
      dsimp [f]
      rw [hcast]
    have hhk : h k = (1 / 5 : ℝ) * (a⁻¹ ^ 5 - (a + 1)⁻¹ ^ 5) := by
      have hnat : k + 1 + m = k + m + 1 := by omega
      have hcast : ((k + 1 + m : ℕ) : ℝ) = a + 1 := by
        rw [hnat]
        simp [a, Nat.cast_add]
      dsimp [h, g]
      rw [hcast]
    rw [hfk, hhk]
    have hdiff :
        (1 / 5 : ℝ) * (a⁻¹ ^ 5 - (a + 1)⁻¹ ^ 5) - (a + 1)⁻¹ ^ 6 =
          (15 * a ^ 4 + 20 * a ^ 3 + 15 * a ^ 2 + 6 * a + 1) / (5 * a ^ 5 * (a + 1) ^ 6) := by
      field_simp
      ring
    have hpos :
        0 < (15 * a ^ 4 + 20 * a ^ 3 + 15 * a ^ 2 + 6 * a + 1) /
          (5 * a ^ 5 * (a + 1) ^ 6) := by
      positivity
    linarith
  have hSummF : Summable f :=
    Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ (hflt k).le) hSumH.summable
  refine ⟨hSummF, ?_⟩
  calc
    ∑' k : ℕ, f k < ∑' k : ℕ, h k :=
      Summable.tsum_lt_tsum (fun k ↦ (hflt k).le) (hflt 0) hSummF hSumH.summable
    _ = (1 / 5 : ℝ) * (m : ℝ)⁻¹ ^ 5 := hSumH.tsum_eq

private lemma summable_prime_gt_inv_pow_six (m : ℕ) (hm : 1 ≤ m) :
    Summable (fun p : {p : ℕ // p.Prime ∧ m < p} ↦ ((p : ℝ) ^ 6)⁻¹) := by
  have hSummF := (summable_shift_inv_pow_six m hm).1
  let e : {p : ℕ // p.Prime ∧ m < p} → ℕ := fun p ↦ p.1 - (m + 1)
  have he : Function.Injective e := by
    intro p q hpq
    dsimp [e] at hpq
    have hp : m + 1 ≤ p.1 := p.2.2
    have hq : m + 1 ≤ q.1 := q.2.2
    ext
    omega
  have hcomp :
      (fun p : {p : ℕ // p.Prime ∧ m < p} ↦ ((p : ℝ) ^ 6)⁻¹) =
        (fun k : ℕ ↦ ((k + m + 1 : ℕ) : ℝ)⁻¹ ^ 6) ∘ e := by
    ext p
    have hp : m + 1 ≤ p.1 := p.2.2
    have hpeq : e p + m + 1 = p.1 := by
      dsimp [e]
      omega
    dsimp [Function.comp_def]
    rw [← hpeq]
    push_cast
    rw [inv_pow]
  rw [hcomp]
  exact hSummF.comp_injective he

/-- For every `1 ≤ m`, the prime reciprocal sixth-power tail satisfies
`∑_{p > m} p^{-6} < (1 / 5) * m^{-5}`. -/
theorem tsum_prime_gt_inv_pow_six_lt {m : ℕ} (hm : 1 ≤ m) :
    ∑' p : {p : ℕ // p.Prime ∧ m < p}, ((p : ℝ) ^ 6)⁻¹ < (1 / 5 : ℝ) * (m : ℝ)⁻¹ ^ 5 := by
  obtain ⟨hSummF, hlt⟩ := summable_shift_inv_pow_six m hm
  have hSummP := summable_prime_gt_inv_pow_six m hm
  let e : {p : ℕ // p.Prime ∧ m < p} → ℕ := fun p ↦ p.1 - (m + 1)
  have he : Function.Injective e := by
    intro p q hpq
    dsimp [e] at hpq
    have hp : m + 1 ≤ p.1 := p.2.2
    have hq : m + 1 ≤ q.1 := q.2.2
    ext
    omega
  have hle :
      ∑' p : {p : ℕ // p.Prime ∧ m < p}, ((p : ℝ) ^ 6)⁻¹ ≤
        ∑' k : ℕ, ((k + m + 1 : ℕ) : ℝ)⁻¹ ^ 6 := by
    refine Summable.tsum_le_tsum_of_inj e he (fun k hk ↦ by positivity) (fun p ↦ ?_)
      hSummP hSummF
    have hp : m + 1 ≤ p.1 := p.2.2
    have hpeq : e p + m + 1 = p.1 := by
      dsimp [e]
      omega
    rw [← hpeq]
    push_cast
    rw [inv_pow]
  exact lt_of_le_of_lt hle hlt

/-- Summing `hercher_corrected_bound` at `x = p^{-2}` over all primes `p > m` for `5 ≤ m`
and `2 ≤ k ≤ 20`. -/
theorem tsum_abs_hercherErr_prime_gt_lt {m k : ℕ} (hm : 5 ≤ m) (hk₂ : 2 ≤ k) (hk₂₀ : k ≤ 20) :
    ∑' p : {p : ℕ // p.Prime ∧ m < p}, |hercherErr k ((p : ℝ)⁻¹ ^ 2)| <
      7637 * ∑' p : {p : ℕ // p.Prime ∧ m < p}, ((p : ℝ) ^ 6)⁻¹ := by
  have hSummP := summable_prime_gt_inv_pow_six m (by omega)
  have hSumm7637 :
      Summable (fun p : {p : ℕ // p.Prime ∧ m < p} ↦ (7637 : ℝ) * ((p : ℝ) ^ 6)⁻¹) :=
    hSummP.mul_left 7637
  have hpt :
      ∀ p : {p : ℕ // p.Prime ∧ m < p},
        |hercherErr k ((p : ℝ)⁻¹ ^ 2)| < (7637 : ℝ) * ((p : ℝ) ^ 6)⁻¹ := by
    intro p
    have hp6 : 6 ≤ p.1 := by omega
    have hpPos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr p.2.1.pos
    have hxPos : (0 : ℝ) < (p : ℝ)⁻¹ ^ 2 := by positivity
    have hxLe : (p : ℝ)⁻¹ ^ 2 ≤ 1 / 25 := by
      have hp25 : (25 : ℝ) ≤ (p : ℝ) ^ 2 := by
        have hpR : (6 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp6
        nlinarith
      rw [inv_pow, one_div]
      exact inv_anti₀ (by norm_num) hp25
    have hbound := hercher_corrected_bound hk₂ hk₂₀ hxPos hxLe
    have hpow : ((p : ℝ)⁻¹ ^ 2) ^ 3 = ((p : ℝ) ^ 6)⁻¹ := by
      rw [inv_pow, inv_pow, ← pow_mul]
    rwa [hpow] at hbound
  have hSummErr :
      Summable (fun p : {p : ℕ // p.Prime ∧ m < p} ↦ |hercherErr k ((p : ℝ)⁻¹ ^ 2)|) :=
    Summable.of_nonneg_of_le (fun p ↦ abs_nonneg _) (fun p ↦ (hpt p).le) hSumm7637
  obtain ⟨p₀, hp₀ge, hp₀prime⟩ := Nat.exists_infinite_primes (m + 1)
  let p₀Sub : {p : ℕ // p.Prime ∧ m < p} := ⟨p₀, hp₀prime, by omega⟩
  rw [← tsum_mul_left]
  exact Summable.tsum_lt_tsum (fun p ↦ (hpt p).le) (hpt p₀Sub) hSummErr hSumm7637

/-- The genuine Euler-product tail error factor
`f(m, k) = exp (∑' p > m, e(p^{-2}))` in Hercher's computation (`sec:hercher`). -/
noncomputable def hercherTailFactor (m k : ℕ) : ℝ :=
  Real.exp (∑' p : {p : ℕ // p.Prime ∧ m < p}, hercherErr k ((p : ℝ)⁻¹ ^ 2))

/-- Definitional equality for `hercherTailFactor`. -/
theorem hercherTailFactor_def (m k : ℕ) :
    hercherTailFactor m k =
      Real.exp (∑' p : {p : ℕ // p.Prime ∧ m < p}, hercherErr k ((p : ℝ)⁻¹ ^ 2)) :=
  rfl

/-- Positivity of the tail error factor `hercherTailFactor m k`. -/
theorem hercherTailFactor_pos (m k : ℕ) : 0 < hercherTailFactor m k :=
  Real.exp_pos _

/-- Summability of `hercherErr k (p^{-2})` over primes `p > m` for `5 ≤ m` and `2 ≤ k ≤ 20`. -/
theorem summable_hercherErr_prime_gt {m k : ℕ} (hm : 5 ≤ m) (hk₂ : 2 ≤ k) (hk₂₀ : k ≤ 20) :
    Summable (fun p : {p : ℕ // p.Prime ∧ m < p} ↦ hercherErr k ((p : ℝ)⁻¹ ^ 2)) := by
  have hSumm7637 :
      Summable (fun p : {p : ℕ // p.Prime ∧ m < p} ↦ (7637 : ℝ) * ((p : ℝ) ^ 6)⁻¹) :=
    (summable_prime_gt_inv_pow_six m (by omega)).mul_left 7637
  refine Summable.of_norm_bounded hSumm7637 (fun p ↦ ?_)
  have hp6 : 6 ≤ p.1 := by omega
  have hpPos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr p.2.1.pos
  have hxPos : (0 : ℝ) < (p : ℝ)⁻¹ ^ 2 := by positivity
  have hxLe : (p : ℝ)⁻¹ ^ 2 ≤ 1 / 25 := by
    have hp25 : (25 : ℝ) ≤ (p : ℝ) ^ 2 := by
      have hpR : (6 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp6
      nlinarith
    rw [inv_pow, one_div]
    exact inv_anti₀ (by norm_num) hp25
  have hbound := hercher_corrected_bound hk₂ hk₂₀ hxPos hxLe
  have hpow : ((p : ℝ)⁻¹ ^ 2) ^ 3 = ((p : ℝ) ^ 6)⁻¹ := by
    rw [inv_pow, inv_pow, ← pow_mul]
  rw [Real.norm_eq_abs, ← hpow]
  exact hbound.le

/-- Infinite-product representation of `hercherTailFactor m k` over primes `p > m`. -/
theorem hercherTailFactor_eq_tprod {m k : ℕ} (hm : 5 ≤ m) (hk₂ : 2 ≤ k) (hk₂₀ : k ≤ 20) :
    hercherTailFactor m k =
      ∏' p : {p : ℕ // p.Prime ∧ m < p},
        (1 - (k : ℝ) * (p : ℝ)⁻¹ ^ 2) /
          ((1 - (p : ℝ)⁻¹ ^ 2) ^ k * (1 - (p : ℝ)⁻¹ ^ 4) ^ Nat.choose k 2) := by
  have hSumm := summable_hercherErr_prime_gt hm hk₂ hk₂₀
  have hTerm :
      ∀ p : {p : ℕ // p.Prime ∧ m < p},
        Real.exp (hercherErr k ((p : ℝ)⁻¹ ^ 2)) =
          (1 - (k : ℝ) * (p : ℝ)⁻¹ ^ 2) /
            ((1 - (p : ℝ)⁻¹ ^ 2) ^ k * (1 - (p : ℝ)⁻¹ ^ 4) ^ Nat.choose k 2) := by
    intro p
    have hp6 : (6 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 6 ≤ p.1)
    have hinv_le : (p : ℝ)⁻¹ ≤ 1 / 6 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hp6
    have hx_pos : (0 : ℝ) < (p : ℝ)⁻¹ ^ 2 := by positivity
    have hx_le : (p : ℝ)⁻¹ ^ 2 ≤ 1 / 36 := by
      have hsq : (p : ℝ)⁻¹ ^ 2 ≤ (1 / 6 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hinv_le 2
      linarith [show (1 / 6 : ℝ) ^ 2 = 1 / 36 by norm_num]
    have hkR : (k : ℝ) ≤ 20 := by exact_mod_cast hk₂₀
    have h1 : 0 < 1 - (k : ℝ) * ((p : ℝ)⁻¹ ^ 2) := by nlinarith
    have h2 : 0 < 1 - (p : ℝ)⁻¹ ^ 2 := by linarith
    have h3 : 0 < 1 - ((p : ℝ)⁻¹ ^ 2) ^ 2 := by nlinarith
    have h4 : ((p : ℝ)⁻¹ ^ 2) ^ 2 = (p : ℝ)⁻¹ ^ 4 := by ring
    rw [hercherErr_def, sub_sub, Real.exp_sub, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log h1, Real.exp_log h2, Real.exp_log h3, h4]
  have hHasProd :
      HasProd
        (fun p : {p : ℕ // p.Prime ∧ m < p} ↦ Real.exp (hercherErr k ((p : ℝ)⁻¹ ^ 2)))
        (hercherTailFactor m k) := by
    rw [hercherTailFactor_def]
    change Filter.Tendsto
      (fun s : Finset {p : ℕ // p.Prime ∧ m < p} ↦
        ∏ p ∈ s, Real.exp (hercherErr k ((p : ℝ)⁻¹ ^ 2)))
      Filter.atTop (nhds (Real.exp (∑' p : {p : ℕ // p.Prime ∧ m < p},
        hercherErr k ((p : ℝ)⁻¹ ^ 2))))
    simp_rw [← Real.exp_sum]
    exact (Real.continuous_exp.tendsto _).comp hSumm.hasSum
  have hEqFun :
      (fun p : {p : ℕ // p.Prime ∧ m < p} ↦ Real.exp (hercherErr k ((p : ℝ)⁻¹ ^ 2))) =
        fun p : {p : ℕ // p.Prime ∧ m < p} ↦
          (1 - (k : ℝ) * (p : ℝ)⁻¹ ^ 2) /
            ((1 - (p : ℝ)⁻¹ ^ 2) ^ k * (1 - (p : ℝ)⁻¹ ^ 4) ^ Nat.choose k 2) :=
    funext hTerm
  rw [← hHasProd.tprod_eq, hEqFun]

/-- Propagated tail bound for Hercher's Euler-product error factor `hercherTailFactor m k`:
for `5 ≤ m` and `2 ≤ k ≤ 20`, we have
`|Real.log (hercherTailFactor m k)| < 7637 * ∑' p > m, p^{-6}`,
`|Real.log (hercherTailFactor m k)| < (7637 / 5) * m^{-5}`,
`|Real.log (hercherTailFactor m k)| < 1530 * m^{-5}`,
and at `m = 10 ^ 7`, `|Real.log (hercherTailFactor m k)| < 16 / 10 ^ 33`. -/
theorem hercher_propagated_bound {m k : ℕ} (hm : 5 ≤ m) (hk₂ : 2 ≤ k) (hk₂₀ : k ≤ 20) :
    |Real.log (hercherTailFactor m k)| <
        7637 * ∑' p : {p : ℕ // p.Prime ∧ m < p}, ((p : ℝ) ^ 6)⁻¹ ∧
      |Real.log (hercherTailFactor m k)| < (7637 / 5 : ℝ) * (m : ℝ)⁻¹ ^ 5 ∧
      |Real.log (hercherTailFactor m k)| < 1530 * (m : ℝ)⁻¹ ^ 5 ∧
      (m = 10 ^ 7 → |Real.log (hercherTailFactor m k)| < 16 / 10 ^ 33) := by
  have hSummAbs :
      Summable (fun p : {p : ℕ // p.Prime ∧ m < p} ↦ ‖hercherErr k ((p : ℝ)⁻¹ ^ 2)‖) := by
    simpa [Real.norm_eq_abs] using (summable_hercherErr_prime_gt hm hk₂ hk₂₀).abs
  have hlog :
      |Real.log (hercherTailFactor m k)| ≤
        ∑' p : {p : ℕ // p.Prime ∧ m < p}, |hercherErr k ((p : ℝ)⁻¹ ^ 2)| := by
    rw [hercherTailFactor_def, Real.log_exp]
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hSummAbs
  have h0 :
      |Real.log (hercherTailFactor m k)| <
        7637 * ∑' p : {p : ℕ // p.Prime ∧ m < p}, ((p : ℝ) ^ 6)⁻¹ :=
    lt_of_le_of_lt hlog (tsum_abs_hercherErr_prime_gt_lt hm hk₂ hk₂₀)
  have hprime :
      ∑' p : {p : ℕ // p.Prime ∧ m < p}, ((p : ℝ) ^ 6)⁻¹ < (1 / 5 : ℝ) * (m : ℝ)⁻¹ ^ 5 :=
    tsum_prime_gt_inv_pow_six_lt (by omega)
  have h1 : |Real.log (hercherTailFactor m k)| < (7637 / 5 : ℝ) * (m : ℝ)⁻¹ ^ 5 := by
    have hmul :
        7637 * ∑' p : {p : ℕ // p.Prime ∧ m < p}, ((p : ℝ) ^ 6)⁻¹ <
          (7637 / 5 : ℝ) * (m : ℝ)⁻¹ ^ 5 := by
      linarith
    exact lt_trans h0 hmul
  have hmPos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hpowPos : (0 : ℝ) < (m : ℝ)⁻¹ ^ 5 := by positivity
  have h2 : |Real.log (hercherTailFactor m k)| < 1530 * (m : ℝ)⁻¹ ^ 5 := by
    have hcmp : (7637 / 5 : ℝ) * (m : ℝ)⁻¹ ^ 5 < 1530 * (m : ℝ)⁻¹ ^ 5 := by
      nlinarith
    exact lt_trans h1 hcmp
  refine ⟨h0, h1, h2, ?_⟩
  rintro rfl
  have hnum : (1530 : ℝ) * ((10 ^ 7 : ℕ) : ℝ)⁻¹ ^ 5 < 16 / 10 ^ 33 := by
    norm_num
  exact lt_trans h2 hnum

end

end Papers.arxiv_2610_07214

