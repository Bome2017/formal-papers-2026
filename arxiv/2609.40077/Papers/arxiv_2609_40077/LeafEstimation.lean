module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marek Gałązka and Hanna Wdowicka, "Robust and Learned Online Matching in Growing Trees",
arXiv:2609.40077 (v1), https://arxiv.org/abs/2609.40077v1. Original paper copyright (c) 2026
Marek Gałązka and Hanna Wdowicka, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2609_40077.DegreeMoments
public import Papers.arxiv_2609_40077.LeafCalibration

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity

/-!
# Expected Leaf-Count Sensitivity, Inverse Estimators, and Rational Bisection

This module formalizes the derivative sensitivity lower bound of Lemma 6.1, the clipped inverse
leaf-count estimator, its computable rational bisection approximation, and the root-mean-square and
expected-absolute estimation error bounds of Corollary 6.2 in Section 6.1 of Gałązka and
Wdowicka, *Robust and Learned Online Matching in Growing Trees* (`arXiv:2609.40077v1`), building on
`Papers.arxiv_2609_40077.LeafCalibration` and `Papers.arxiv_2609_40077.DegreeMoments`.

## Main declarations

* `Papers.arxiv_2609_40077.expectedLeafCountDeriv`,
  `Papers.arxiv_2609_40077.hasDerivAt_expectedLeafCount`: explicit derivative recurrence for the
  expected leaf count `\ell_k(\theta)`.
* `Papers.arxiv_2609_40077.deriv_expectedLeafCount_ge_sub_harmonic`,
  `Papers.arxiv_2609_40077.sub_harmonic_ge_sub_three_div_eight`,
  `Papers.arxiv_2609_40077.deriv_expectedLeafCount_ge`,
  `Papers.arxiv_2609_40077.strictMonoOn_expectedLeafCount`: derivative lower bounds for
  `\ell'_k(\theta)` and strict monotonicity of `\ell_k` on `[0, 1]` for `k \ge 4`.
* `Papers.arxiv_2609_40077.clippedLeafEstimator`,
  `Papers.arxiv_2609_40077.abs_clippedLeafEstimator_sub_le`: ideal clipped inverse leaf-count
  estimator `\widetilde{\theta}_k` and Lipschitz stability bound.
* `Papers.arxiv_2609_40077.estErrorBound`,
  `Papers.arxiv_2609_40077.sqrt_expect_sq_sub_le_estErrorBound`,
  `Papers.arxiv_2609_40077.expect_sq_sub_le_estErrorBound_sq`,
  `Papers.arxiv_2609_40077.expect_abs_sub_le_estErrorBound`: root-mean-square, mean-square, and
  expected absolute parameter estimation error bounds for approximate clipped inverse estimators.
* `Papers.arxiv_2609_40077.bisectLeafEstimator`,
  `Papers.arxiv_2609_40077.abs_bisectLeafEstimator_sub_clippedLeafEstimator_le`,
  `Papers.arxiv_2609_40077.sqrt_expect_sq_bisectLeafEstimator_sub_le`,
  `Papers.arxiv_2609_40077.expect_abs_bisectLeafEstimator_sub_le`: computable rational bisection
  estimator `\widehat{\theta}_k`, accuracy guarantee `|\widehat{\theta}_k - \widetilde{\theta}_k|
  \le \eta`, and Corollary 6.2 error specializations.

## Source correspondence

* `\label{sec:learning}` (Section 6.1): `clippedLeafEstimator`, `bisectLeafEstimator`,
  `estErrorBound`.
* `\label{lem:leaves}` (Lemma 6.1, derivative and monotonicity parts), `\label{eq:derivative}`:
  `deriv_expectedLeafCount_ge_sub_harmonic`, `sub_harmonic_ge_sub_three_div_eight`,
  `deriv_expectedLeafCount_ge`, `strictMonoOn_expectedLeafCount`.
* `\label{eq:estimator}`: `clippedLeafEstimator`, `clippedLeafEstimator_of_le_zero`,
  `clippedLeafEstimator_of_one_le`, `expectedLeafCount_clippedLeafEstimator_of_mem`,
  `bisectLeafEstimator`, `abs_bisectLeafEstimator_sub_clippedLeafEstimator_le`.
* `\label{cor:estimation}`, `\label{eq:estimation-bound}` (Corollary 6.2):
  `estErrorBound`, `sqrt_expect_sq_sub_le_estErrorBound`, `expect_sq_sub_le_estErrorBound_sq`,
  `expect_abs_sub_le_estErrorBound`, `sqrt_expect_sq_clippedLeafEstimator_sub_le`,
  `expect_abs_clippedLeafEstimator_sub_le`, `sqrt_expect_sq_bisectLeafEstimator_sub_le`,
  `expect_abs_bisectLeafEstimator_sub_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_40077

/-! ### 1. Derivative sensitivity and strict monotonicity of expected leaf count -/

/-- Explicit recursive formula for the derivative `\ell'_k(\theta)` of `expectedLeafCount k` with
respect to `θ`. -/
noncomputable def expectedLeafCountDeriv : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | 2, _ => 0
  | s + 3, θ =>
    (1 - leafAttachProb (s + 2) θ) * expectedLeafCountDeriv (s + 2) θ +
      (((s + 2 : ℕ) : ℝ) - 2) / (2 * ((s + 2 : ℕ) : ℝ) * (((s + 2 : ℕ) : ℝ) - 1)) *
        expectedLeafCount (s + 2) θ

/-- At time `0`, `expectedLeafCountDeriv 0 θ` is `0`. -/
@[simp]
theorem expectedLeafCountDeriv_zero (θ : ℝ) : expectedLeafCountDeriv 0 θ = 0 := by
  unfold expectedLeafCountDeriv
  rfl

/-- At time `1`, `expectedLeafCountDeriv 1 θ` is `0`. -/
@[simp]
theorem expectedLeafCountDeriv_one (θ : ℝ) : expectedLeafCountDeriv 1 θ = 0 := by
  unfold expectedLeafCountDeriv
  rfl

/-- At time `2`, `expectedLeafCountDeriv 2 θ` is `0`. -/
@[simp]
theorem expectedLeafCountDeriv_two (θ : ℝ) : expectedLeafCountDeriv 2 θ = 0 := by
  unfold expectedLeafCountDeriv
  rfl

/-- For `t ≥ 2`, `expectedLeafCountDeriv` satisfies the linear recurrence. -/
theorem expectedLeafCountDeriv_succ {t : ℕ} (ht2 : 2 ≤ t) (θ : ℝ) :
    expectedLeafCountDeriv (t + 1) θ =
      (1 - leafAttachProb t θ) * expectedLeafCountDeriv t θ +
        ((t : ℝ) - 2) / (2 * (t : ℝ) * ((t : ℝ) - 1)) * expectedLeafCount t θ := by
  cases t with
  | zero => exact (Nat.not_succ_le_zero 1 ht2).elim
  | succ t => cases t with
    | zero => exact (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ ht2)).elim
    | succ s => rfl

/-- For `t ≥ 2` and any `θ : ℝ`, the function `1 - leafAttachProb t ·` has derivative
`((t : ℝ) - 2) / (2 * (t : ℝ) * ((t : ℝ) - 1))` at `θ`. -/
theorem hasDerivAt_one_sub_leafAttachProb {t : ℕ} (ht2 : 2 ≤ t) (θ : ℝ) :
    HasDerivAt (fun x ↦ 1 - leafAttachProb t x)
      (((t : ℝ) - 2) / (2 * (t : ℝ) * ((t : ℝ) - 1))) θ := by
  have ht : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  have hlin :
      HasDerivAt
        (fun x : ℝ ↦ (1 - 1 / (t : ℝ)) + (1 / (t : ℝ) - 1 / (2 * ((t : ℝ) - 1))) * x)
        ((1 / (t : ℝ) - 1 / (2 * ((t : ℝ) - 1))) * 1) θ :=
    ((hasDerivAt_id θ).const_mul (1 / (t : ℝ) - 1 / (2 * ((t : ℝ) - 1)))).const_add
      (1 - 1 / (t : ℝ))
  have hfun :
      (fun x ↦ (1 - 1 / (t : ℝ)) + (1 / (t : ℝ) - 1 / (2 * ((t : ℝ) - 1))) * x) =
        fun x ↦ 1 - leafAttachProb t x := by
    ext x
    rw [leafAttachProb_def]
    ring
  rw [hfun] at hlin
  refine hlin.congr_deriv ?_
  have ht0 : (t : ℝ) ≠ 0 := by linarith
  have ht1 : (t : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- For every `k : ℕ` and `θ : ℝ`, `expectedLeafCount k` has derivative
`expectedLeafCountDeriv k θ` at `θ`. -/
theorem hasDerivAt_expectedLeafCount (k : ℕ) (θ : ℝ) :
    HasDerivAt (expectedLeafCount k) (expectedLeafCountDeriv k θ) θ := by
  induction k with
  | zero =>
    have hfn : expectedLeafCount 0 = fun _ ↦ 0 := funext expectedLeafCount_zero
    rw [hfn, expectedLeafCountDeriv_zero]
    exact hasDerivAt_const θ 0
  | succ k ih => cases k with
    | zero =>
      have hfn : expectedLeafCount 1 = fun _ ↦ 0 := funext expectedLeafCount_one
      rw [hfn, expectedLeafCountDeriv_one]
      exact hasDerivAt_const θ 0
    | succ s => cases s with
      | zero =>
        have hfn : expectedLeafCount 2 = fun _ ↦ 2 := funext expectedLeafCount_two
        rw [hfn, expectedLeafCountDeriv_two]
        exact hasDerivAt_const θ 2
      | succ s' =>
        have ht2 : 2 ≤ s' + 2 := by omega
        have h1 := hasDerivAt_one_sub_leafAttachProb ht2 θ
        have hfn :
            expectedLeafCount (s' + 3) =
              fun x ↦ (1 - leafAttachProb (s' + 2) x) * expectedLeafCount (s' + 2) x + 1 :=
          funext (expectedLeafCount_succ ht2)
        rw [hfn]
        have hmul :
            HasDerivAt
              (fun x ↦ (1 - leafAttachProb (s' + 2) x) * expectedLeafCount (s' + 2) x + 1)
              ((((s' + 2 : ℕ) : ℝ) - 2) /
                  (2 * ((s' + 2 : ℕ) : ℝ) * (((s' + 2 : ℕ) : ℝ) - 1)) *
                  expectedLeafCount (s' + 2) θ +
                (1 - leafAttachProb (s' + 2) θ) * expectedLeafCountDeriv (s' + 2) θ) θ :=
          (h1.mul ih).add_const 1
        refine hmul.congr_deriv ?_
        rw [expectedLeafCountDeriv_succ ht2]
        ring

/-- For every `k : ℕ` and `θ : ℝ`, `deriv (expectedLeafCount k) θ` equals
`expectedLeafCountDeriv k θ`. -/
theorem deriv_expectedLeafCount (k : ℕ) (θ : ℝ) :
    deriv (expectedLeafCount k) θ = expectedLeafCountDeriv k θ :=
  (hasDerivAt_expectedLeafCount k θ).deriv

/-- At time `2`, the derivative `\ell'_2(\theta)` is identically `0`. -/
@[simp]
theorem deriv_expectedLeafCount_two (θ : ℝ) : deriv (expectedLeafCount 2) θ = 0 := by
  rw [deriv_expectedLeafCount, expectedLeafCountDeriv_two]

/-- For `t ≥ 2`, the derivative `\ell'_t(\theta)` satisfies the linear recurrence
`\ell'_{t+1}(\theta) = (1 - \alpha_t(\theta)) \ell'_t(\theta) +
\frac{t - 2}{2 t (t - 1)} \ell_t(\theta)`. -/
theorem deriv_expectedLeafCount_succ {t : ℕ} (ht2 : 2 ≤ t) (θ : ℝ) :
    deriv (expectedLeafCount (t + 1)) θ =
      (1 - leafAttachProb t θ) * deriv (expectedLeafCount t) θ +
        ((t : ℝ) - 2) / (2 * (t : ℝ) * ((t : ℝ) - 1)) * expectedLeafCount t θ := by
  rw [deriv_expectedLeafCount, deriv_expectedLeafCount, expectedLeafCountDeriv_succ ht2]

/-- For every `k : ℕ` and `θ ≥ 0`, the derivative `\ell'_k(\theta)` is nonnegative. -/
theorem deriv_expectedLeafCount_nonneg (k : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) :
    0 ≤ deriv (expectedLeafCount k) θ := by
  induction k with
  | zero => rw [deriv_expectedLeafCount, expectedLeafCountDeriv_zero]
  | succ t ih =>
    by_cases ht2 : 2 ≤ t
    · rw [deriv_expectedLeafCount_succ ht2]
      have hα1 : leafAttachProb t θ ≤ 1 := leafAttachProb_le_one ht2 hθ0
      have h1α : 0 ≤ 1 - leafAttachProb t θ := by linarith
      have ht : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
      have hden : 0 ≤ 2 * (t : ℝ) * ((t : ℝ) - 1) :=
        mul_nonneg (by linarith) (by linarith)
      have hcoef : 0 ≤ ((t : ℝ) - 2) / (2 * (t : ℝ) * ((t : ℝ) - 1)) :=
        div_nonneg (by linarith) hden
      have hell : 0 ≤ expectedLeafCount t θ :=
        le_trans (by linarith) (expectedLeafCount_ge_half ht2 hθ0)
      exact add_nonneg (mul_nonneg h1α ih) (mul_nonneg hcoef hell)
    · have hle : t ≤ 1 := Nat.lt_succ_iff.mp (lt_of_not_ge ht2)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
      · rw [deriv_expectedLeafCount, expectedLeafCountDeriv_one]
      · rw [deriv_expectedLeafCount, expectedLeafCountDeriv_two]

/-- Telescoped lower bound on `((k : ℝ) - 1) * deriv (expectedLeafCount k) θ` for `k ≥ 2` and
`θ ≥ 0`. -/
theorem mul_deriv_expectedLeafCount_ge {k : ℕ} (hk2 : 2 ≤ k) {θ : ℝ} (hθ0 : 0 ≤ θ) :
    ((k : ℝ) - 1) * ((k : ℝ) - 2) / 8 - (harmonic (k - 2) : ℝ) / 4 ≤
      ((k : ℝ) - 1) * deriv (expectedLeafCount k) θ := by
  induction k with
  | zero => omega
  | succ t ih =>
    rcases eq_or_lt_of_le hk2 with hEq | hlt
    · have ht1 : t = 1 := by omega
      subst ht1
      simp
    · have ht2 : 2 ≤ t := Nat.le_of_lt_succ hlt
      have hih := ih ht2
      have ht : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
      have hstep :
          ((t : ℝ) - 1) * deriv (expectedLeafCount t) θ +
              ((t : ℝ) - 1) / 4 - 1 / (4 * ((t : ℝ) - 1)) ≤
            (t : ℝ) * deriv (expectedLeafCount (t + 1)) θ := by
        rw [deriv_expectedLeafCount_succ ht2]
        have hJ : 0 ≤ deriv (expectedLeafCount t) θ :=
          deriv_expectedLeafCount_nonneg t hθ0
        have h1α : ((t : ℝ) - 1) / (t : ℝ) ≤ 1 - leafAttachProb t θ := by
          have hα := leafAttachProb_le_inv ht2 hθ0
          have hdiv : 1 - 1 / (t : ℝ) = ((t : ℝ) - 1) / (t : ℝ) := by
            have hne : (t : ℝ) ≠ 0 := by linarith
            field_simp
          linarith
        have hell := expectedLeafCount_ge_half ht2 hθ0
        have hcoef_nonneg : 0 ≤ ((t : ℝ) - 2) / (2 * (t : ℝ) * ((t : ℝ) - 1)) :=
          div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
        have hmul1 :
            ((t : ℝ) - 1) * deriv (expectedLeafCount t) θ ≤
              (t : ℝ) * ((1 - leafAttachProb t θ) * deriv (expectedLeafCount t) θ) := by
          have h1 := mul_le_mul_of_nonneg_right h1α hJ
          have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ (t : ℝ))
          have h3 : (t : ℝ) * (((t : ℝ) - 1) / (t : ℝ) * deriv (expectedLeafCount t) θ) =
              ((t : ℝ) - 1) * deriv (expectedLeafCount t) θ := by
            have hne : (t : ℝ) ≠ 0 := by linarith
            field_simp
          linarith
        have hmul2 :
            ((t : ℝ) - 1) / 4 - 1 / (4 * ((t : ℝ) - 1)) ≤
              (t : ℝ) * (((t : ℝ) - 2) / (2 * (t : ℝ) * ((t : ℝ) - 1)) *
                expectedLeafCount t θ) := by
          have h1 := mul_le_mul_of_nonneg_left hell hcoef_nonneg
          have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ (t : ℝ))
          have h3 : (t : ℝ) * (((t : ℝ) - 2) / (2 * (t : ℝ) * ((t : ℝ) - 1)) *
              ((t : ℝ) / 2)) =
              ((t : ℝ) - 1) / 4 - 1 / (4 * ((t : ℝ) - 1)) := by
            have hne0 : (t : ℝ) ≠ 0 := by linarith
            have hne1 : (t : ℝ) - 1 ≠ 0 := by linarith
            field_simp
            ring
          linarith
        linarith
      have hharm :
          (harmonic (t + 1 - 2) : ℝ) = (harmonic (t - 2) : ℝ) + ((t - 1 : ℕ) : ℝ)⁻¹ := by
        have hsub : t + 1 - 2 = (t - 2) + 1 := by omega
        have hnat : t - 2 + 1 = t - 1 := by omega
        rw [hsub, harmonic_succ, hnat]
        push_cast
        rfl
      have hcast_t1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hharm, hcast_t1]
      push_cast
      have hring :
          ((t : ℝ) + 1 - 1) * ((t : ℝ) + 1 - 2) / 8 -
              ((harmonic (t - 2) : ℝ) + ((t : ℝ) - 1)⁻¹) / 4 =
            (((t : ℝ) - 1) * ((t : ℝ) - 2) / 8 - (harmonic (t - 2) : ℝ) / 4) +
              ((t : ℝ) - 1) / 4 - 1 / (4 * ((t : ℝ) - 1)) := by
        have hne1 : (t : ℝ) - 1 ≠ 0 := by linarith
        field_simp
        ring
      linarith

/-- For every `k ≥ 4` and `θ ∈ [0, 1]`, the derivative of the expected leaf count satisfies
`\ell'_k(\theta) \ge \frac{k - 2}{8} - \frac{H_{k - 2}}{4(k - 1)}`. -/
theorem deriv_expectedLeafCount_ge_sub_harmonic {k : ℕ} (hk4 : 4 ≤ k) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (_hθ1 : θ ≤ 1) :
    ((k : ℝ) - 2) / 8 - (harmonic (k - 2) : ℝ) / (4 * ((k : ℝ) - 1)) ≤
      deriv (expectedLeafCount k) θ := by
  have hk2 : 2 ≤ k := by omega
  have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hmul := mul_deriv_expectedLeafCount_ge hk2 hθ0
  have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hk1_pos)
  have hlhs :
      (((k : ℝ) - 1) * ((k : ℝ) - 2) / 8 - (harmonic (k - 2) : ℝ) / 4) / ((k : ℝ) - 1) =
        ((k : ℝ) - 2) / 8 - (harmonic (k - 2) : ℝ) / (4 * ((k : ℝ) - 1)) := by
    have hne : (k : ℝ) - 1 ≠ 0 := ne_of_gt hk1_pos
    field_simp
  have hrhs :
      ((k : ℝ) - 1) * deriv (expectedLeafCount k) θ / ((k : ℝ) - 1) =
        deriv (expectedLeafCount k) θ :=
    mul_div_cancel_left₀ _ (ne_of_gt hk1_pos)
  linarith

/-- For every `m ≥ 2`, twice the harmonic number `H_m` satisfies `2 H_m ≤ m + 1`. -/
theorem two_mul_harmonic_le {m : ℕ} (hm : 2 ≤ m) :
    2 * (harmonic m : ℝ) ≤ (m : ℝ) + 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hm with hEq | hlt
    · have hm1 : m = 1 := by omega
      subst hm1
      rw [harmonic_succ, harmonic_succ, harmonic_zero]
      norm_num
    · have hm2 : 2 ≤ m := Nat.le_of_lt_succ hlt
      have hih := ih hm2
      rw [harmonic_succ]
      push_cast
      have hinv : 2 * (((m : ℝ) + 1))⁻¹ ≤ 1 := by
        have hpos : (2 : ℝ) ≤ (m : ℝ) + 1 := by
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
          linarith
        rw [← div_eq_mul_inv, div_le_one (by linarith)]
        exact hpos
      linarith

/-- For every `k ≥ 4`, `\frac{k - 3}{8} \le \frac{k - 2}{8} - \frac{H_{k - 2}}{4(k - 1)}`. -/
theorem sub_harmonic_ge_sub_three_div_eight {k : ℕ} (hk4 : 4 ≤ k) :
    ((k : ℝ) - 3) / 8 ≤ ((k : ℝ) - 2) / 8 - (harmonic (k - 2) : ℝ) / (4 * ((k : ℝ) - 1)) := by
  have hm : 2 ≤ k - 2 := by omega
  have hharm := two_mul_harmonic_le hm
  have hcast : ((k - 2 : ℕ) : ℝ) + 1 = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hcast] at hharm
  have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
  have hdiv : (harmonic (k - 2) : ℝ) / (4 * ((k : ℝ) - 1)) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

/-- For every `k ≥ 4` and `θ ∈ [0, 1]`, the derivative of the expected leaf count satisfies
`\ell'_k(\theta) \ge (k - 3) / 8`. -/
theorem deriv_expectedLeafCount_ge {k : ℕ} (hk4 : 4 ≤ k) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ((k : ℝ) - 3) / 8 ≤ deriv (expectedLeafCount k) θ :=
  le_trans (sub_harmonic_ge_sub_three_div_eight hk4)
    (deriv_expectedLeafCount_ge_sub_harmonic hk4 hθ0 hθ1)

/-- For every `k ≥ 4` and `0 ≤ θ₁ ≤ θ₂ ≤ 1`, the expected leaf count satisfies the quantitative
strong monotonicity bound
`\frac{k - 3}{8} (\theta_2 - \theta_1) \le \ell_k(\theta_2) - \ell_k(\theta_1)`. -/
theorem sub_le_expectedLeafCount_sub {k : ℕ} (hk4 : 4 ≤ k) {θ₁ θ₂ : ℝ}
    (h1 : θ₁ ∈ Set.Icc (0 : ℝ) 1) (h2 : θ₂ ∈ Set.Icc (0 : ℝ) 1) (hle : θ₁ ≤ θ₂) :
    ((k : ℝ) - 3) / 8 * (θ₂ - θ₁) ≤ expectedLeafCount k θ₂ - expectedLeafCount k θ₁ := by
  let g : ℝ → ℝ := fun θ ↦ expectedLeafCount k θ - ((k : ℝ) - 3) / 8 * θ
  have hg_deriv :
      ∀ θ : ℝ, HasDerivAt g (deriv (expectedLeafCount k) θ - ((k : ℝ) - 3) / 8) θ := by
    intro θ
    rw [deriv_expectedLeafCount]
    have h1 := hasDerivAt_expectedLeafCount k θ
    have h2 : HasDerivAt (fun x : ℝ ↦ ((k : ℝ) - 3) / 8 * x) (((k : ℝ) - 3) / 8 * 1) θ :=
      (hasDerivAt_id θ).const_mul (((k : ℝ) - 3) / 8)
    convert h1.sub h2 using 1
    ring
  have hmono : MonotoneOn g (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        have hmem : x ∈ Set.Icc (0 : ℝ) 1 := interior_subset hx
        rw [(hg_deriv x).deriv, sub_nonneg]
        exact deriv_expectedLeafCount_ge hk4 hmem.1 hmem.2)
  have hgle := hmono h1 h2 hle
  dsimp [g] at hgle
  linarith

/-- For every `k ≥ 4`, the expected leaf count function `expectedLeafCount k` is strictly
increasing on `[0, 1]`. -/
theorem strictMonoOn_expectedLeafCount {k : ℕ} (hk4 : 4 ≤ k) :
    StrictMonoOn (expectedLeafCount k) (Set.Icc 0 1) := by
  intro θ₁ h1 θ₂ h2 hlt
  have hle := sub_le_expectedLeafCount_sub hk4 h1 h2 (le_of_lt hlt)
  have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
  have hpos : 0 < ((k : ℝ) - 3) / 8 * (θ₂ - θ₁) :=
    mul_pos (by linarith) (sub_pos.mpr hlt)
  linarith

/-- For every `k ≥ 4`, the expected leaf count function `expectedLeafCount k` is monotone on
`[0, 1]`. -/
theorem monotoneOn_expectedLeafCount {k : ℕ} (hk4 : 4 ≤ k) :
    MonotoneOn (expectedLeafCount k) (Set.Icc 0 1) :=
  (strictMonoOn_expectedLeafCount hk4).monotoneOn

/-! ### 2. Clipped inverse leaf-count estimator and root-mean-square estimation bound -/

/-- The ideal clipped inverse leaf-count estimator `\widetilde{\theta}_k(L)` mapping an observed
leaf count `L` at time `k` to `0` if `L ≤ \ell_k(0)`, to `1` if `L ≥ \ell_k(1)`, and to the unique
inverse `\ell_k^{-1}(L) ∈ [0, 1]` otherwise. -/
noncomputable def clippedLeafEstimator (k : ℕ) (L : ℝ) : ℝ :=
  if L ≤ expectedLeafCount k 0 then 0
  else if expectedLeafCount k 1 ≤ L then 1
  else Function.invFunOn (expectedLeafCount k) (Set.Icc 0 1) L

/-- Definitional expansion of `clippedLeafEstimator`. -/
theorem clippedLeafEstimator_def (k : ℕ) (L : ℝ) :
    clippedLeafEstimator k L =
      if L ≤ expectedLeafCount k 0 then 0
      else if expectedLeafCount k 1 ≤ L then 1
      else Function.invFunOn (expectedLeafCount k) (Set.Icc 0 1) L := by
  unfold clippedLeafEstimator
  rfl

/-- When `L ≤ expectedLeafCount k 0`, the clipped inverse estimator returns `0`. -/
theorem clippedLeafEstimator_of_le_zero {k : ℕ} {L : ℝ} (hL : L ≤ expectedLeafCount k 0) :
    clippedLeafEstimator k L = 0 := by
  rw [clippedLeafEstimator_def]
  exact ite_eq_left_iff.mpr (fun hnot ↦ (hnot hL).elim)

/-- For `k ≥ 4`, when `expectedLeafCount k 1 ≤ L`, the clipped inverse estimator returns `1`. -/
theorem clippedLeafEstimator_of_one_le {k : ℕ} (hk4 : 4 ≤ k) {L : ℝ}
    (hL : expectedLeafCount k 1 ≤ L) :
    clippedLeafEstimator k L = 1 := by
  have hlt : expectedLeafCount k 0 < expectedLeafCount k 1 :=
    strictMonoOn_expectedLeafCount hk4
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one
  have hnot : ¬ (L ≤ expectedLeafCount k 0) := not_le.mpr (lt_of_lt_of_le hlt hL)
  rw [clippedLeafEstimator_def, ite_eq_right_iff.mpr (fun hmem ↦ (hnot hmem).elim),
    ite_eq_left_iff.mpr (fun hnot1 ↦ (hnot1 hL).elim)]

/-- Intermediate value existence of an exact preimage in `[0, 1]` for any `L` between
`expectedLeafCount k 0` and `expectedLeafCount k 1`. -/
theorem exists_expectedLeafCount_eq_of_mem {k : ℕ} {L : ℝ}
    (h0 : expectedLeafCount k 0 ≤ L) (h1 : L ≤ expectedLeafCount k 1) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1, expectedLeafCount k θ = L := by
  have hcont : ContinuousOn (expectedLeafCount k) (Set.Icc 0 1) :=
    fun x _ ↦ (hasDerivAt_expectedLeafCount k x).continuousAt.continuousWithinAt
  exact intermediate_value_Icc zero_le_one hcont ⟨h0, h1⟩

/-- For `k ≥ 4` and `expectedLeafCount k 0 < L < expectedLeafCount k 1`, the clipped inverse
estimator satisfies `\ell_k(\widetilde{\theta}_k(L)) = L`. -/
theorem expectedLeafCount_clippedLeafEstimator_of_mem {k : ℕ} {L : ℝ}
    (h0 : expectedLeafCount k 0 < L) (h1 : L < expectedLeafCount k 1) :
    expectedLeafCount k (clippedLeafEstimator k L) = L := by
  rw [clippedLeafEstimator_def,
    ite_eq_right_iff.mpr (fun hle ↦ (not_le.mpr h0 hle).elim),
    ite_eq_right_iff.mpr (fun hle ↦ (not_le.mpr h1 hle).elim)]
  exact Function.invFunOn_eq (exists_expectedLeafCount_eq_of_mem (le_of_lt h0) (le_of_lt h1))

/-- For every `k : ℕ` and `L : ℝ`, the clipped inverse estimator lies in `[0, 1]`. -/
theorem clippedLeafEstimator_mem_Icc (k : ℕ) (L : ℝ) :
    clippedLeafEstimator k L ∈ Set.Icc (0 : ℝ) 1 := by
  rw [clippedLeafEstimator_def]
  split_ifs with h0 h1
  · exact Set.left_mem_Icc.mpr zero_le_one
  · exact Set.right_mem_Icc.mpr zero_le_one
  · exact Function.invFunOn_mem
      (exists_expectedLeafCount_eq_of_mem (le_of_not_ge h0) (le_of_not_ge h1))

/-- For every `k : ℕ` and `L : ℝ`, `0 ≤ clippedLeafEstimator k L`. -/
theorem clippedLeafEstimator_nonneg (k : ℕ) (L : ℝ) :
    0 ≤ clippedLeafEstimator k L :=
  (clippedLeafEstimator_mem_Icc k L).1

/-- For every `k : ℕ` and `L : ℝ`, `clippedLeafEstimator k L ≤ 1`. -/
theorem clippedLeafEstimator_le_one (k : ℕ) (L : ℝ) :
    clippedLeafEstimator k L ≤ 1 :=
  (clippedLeafEstimator_mem_Icc k L).2

/-- Applying `expectedLeafCount k` to `clippedLeafEstimator k L` is a non-expansive projection onto
`[\ell_k(0), \ell_k(1)]`: for `k ≥ 4` and `θ ∈ [0, 1]`,
`|\ell_k(\widetilde{\theta}_k(L)) - \ell_k(\theta)| \le |L - \ell_k(\theta)|`. -/
theorem abs_expectedLeafCount_clippedLeafEstimator_sub_le {k : ℕ} (hk4 : 4 ≤ k) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (L : ℝ) :
    |expectedLeafCount k (clippedLeafEstimator k L) - expectedLeafCount k θ| ≤
      |L - expectedLeafCount k θ| := by
  have hmono := monotoneOn_expectedLeafCount hk4
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ0, hθ1⟩
  have h0_le : expectedLeafCount k 0 ≤ expectedLeafCount k θ :=
    hmono (Set.left_mem_Icc.mpr zero_le_one) hθ_mem hθ0
  have h_le1 : expectedLeafCount k θ ≤ expectedLeafCount k 1 :=
    hmono hθ_mem (Set.right_mem_Icc.mpr zero_le_one) hθ1
  by_cases hL0 : L ≤ expectedLeafCount k 0
  · rw [clippedLeafEstimator_of_le_zero hL0,
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · by_cases hL1 : expectedLeafCount k 1 ≤ L
    · rw [clippedLeafEstimator_of_one_le hk4 hL1,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [expectedLeafCount_clippedLeafEstimator_of_mem (lt_of_not_ge hL0) (lt_of_not_ge hL1)]

/-- Lipschitz stability of the clipped inverse estimator: for `k ≥ 4`, `θ ∈ [0, 1]`, and `L : ℝ`,
`|\widetilde{\theta}_k(L) - \theta| \le \frac{8}{k - 3} |L - \ell_k(\theta)|`. -/
theorem abs_clippedLeafEstimator_sub_le {k : ℕ} (hk4 : 4 ≤ k) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (L : ℝ) :
    |clippedLeafEstimator k L - θ| ≤
      8 / ((k : ℝ) - 3) * |L - expectedLeafCount k θ| := by
  have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
  have hk3_pos : (0 : ℝ) < (k : ℝ) - 3 := by linarith
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ0, hθ1⟩
  have hclip_mem : clippedLeafEstimator k L ∈ Set.Icc (0 : ℝ) 1 :=
    clippedLeafEstimator_mem_Icc k L
  have hlip :
      ((k : ℝ) - 3) / 8 * |clippedLeafEstimator k L - θ| ≤
        |expectedLeafCount k (clippedLeafEstimator k L) - expectedLeafCount k θ| := by
    rcases le_total θ (clippedLeafEstimator k L) with hle | hle
    · have h1 := sub_le_expectedLeafCount_sub hk4 hθ_mem hclip_mem hle
      have h2 : 0 ≤ expectedLeafCount k (clippedLeafEstimator k L) - expectedLeafCount k θ := by
        have : 0 ≤ ((k : ℝ) - 3) / 8 * (clippedLeafEstimator k L - θ) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      rw [abs_of_nonneg (by linarith), abs_of_nonneg h2]
      exact h1
    · have h1 := sub_le_expectedLeafCount_sub hk4 hclip_mem hθ_mem hle
      have h2 : expectedLeafCount k (clippedLeafEstimator k L) - expectedLeafCount k θ ≤ 0 := by
        have : 0 ≤ ((k : ℝ) - 3) / 8 * (θ - clippedLeafEstimator k L) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      rw [abs_of_nonpos (by linarith), abs_of_nonpos h2]
      linarith
  have hcomb := le_trans hlip (abs_expectedLeafCount_clippedLeafEstimator_sub_le hk4 hθ0 hθ1 L)
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 8 / ((k : ℝ) - 3))
  have hcancel :
      8 / ((k : ℝ) - 3) * (((k : ℝ) - 3) / 8 * |clippedLeafEstimator k L - θ|) =
        |clippedLeafEstimator k L - θ| := by
    have hne : (k : ℝ) - 3 ≠ 0 := ne_of_gt hk3_pos
    field_simp
  linarith

/-- Root-mean-square parameter estimation error bound
`\min\{1, \frac{4 \sqrt{k - 2}}{k - 3} + \eta\}` at pilot horizon `k` and numerical tolerance
`η`. -/
noncomputable def estErrorBound (k : ℕ) (η : ℝ) : ℝ :=
  min 1 (4 * Real.sqrt ((k : ℝ) - 2) / ((k : ℝ) - 3) + η)

/-- Definitional expansion of `estErrorBound`. -/
theorem estErrorBound_def (k : ℕ) (η : ℝ) :
    estErrorBound k η = min 1 (4 * Real.sqrt ((k : ℝ) - 2) / ((k : ℝ) - 3) + η) := by
  unfold estErrorBound
  rfl

/-- For `k ≥ 4` and `0 ≤ η`, `estErrorBound k η` is nonnegative. -/
theorem estErrorBound_nonneg {k : ℕ} (hk4 : 4 ≤ k) {η : ℝ} (hη : 0 ≤ η) :
    0 ≤ estErrorBound k η := by
  rw [estErrorBound_def]
  have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
  refine le_min zero_le_one (add_nonneg (div_nonneg (by positivity) (by linarith)) hη)

/-- Mean-square parameter estimation error bound for any `[0, 1]`-valued estimator `θhat` within
`η ≥ 0` of `clippedLeafEstimator k (leafCount h : ℝ)`. -/
theorem expect_sq_sub_le_estErrorBound_sq {k : ℕ} (hk4 : 4 ≤ k) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {η : ℝ} (hη : 0 ≤ η) (θhat : TreeHistory k → ℝ)
    (hθhat0 : ∀ h, 0 ≤ θhat h) (hθhat1 : ∀ h, θhat h ≤ 1)
    (happrox : ∀ h, |θhat h - clippedLeafEstimator k (leafCount h : ℝ)| ≤ η) :
    (mixtureLaw θ hθ0 hθ1).expect (fun h : TreeHistory k ↦ (θhat h - θ) ^ 2) ≤
      (estErrorBound k η) ^ 2 := by
  let P := mixtureLaw θ hθ0 hθ1
  have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
  have hk2_nonneg : (0 : ℝ) ≤ (k : ℝ) - 2 := by linarith
  have hk3_pos : (0 : ℝ) < (k : ℝ) - 3 := by linarith
  have hle_one : P.expect (fun h : TreeHistory k ↦ (θhat h - θ) ^ 2) ≤ 1 ^ 2 := by
    refine le_trans (expect_mono P (g := fun _ ↦ (1 : ℝ)) (fun h ↦ ?_)) (by simp)
    have h0 := hθhat0 h
    have h1 := hθhat1 h
    nlinarith
  let A : TreeHistory k → ℝ := fun h ↦ |clippedLeafEstimator k (leafCount h : ℝ) - θ|
  let S : ℝ := 4 * Real.sqrt ((k : ℝ) - 2) / ((k : ℝ) - 3)
  have hS_nonneg : 0 ≤ S := div_nonneg (by positivity) (le_of_lt hk3_pos)
  have hA_sq : P.expect (fun h ↦ (A h) ^ 2) ≤ S ^ 2 := by
    have hpoint : ∀ h : TreeHistory k,
        (A h) ^ 2 ≤
          (8 / ((k : ℝ) - 3)) ^ 2 * ((leafCount h : ℝ) - expectedLeafCount k θ) ^ 2 := by
      intro h
      have hlip := abs_clippedLeafEstimator_sub_le hk4 hθ0 hθ1 (leafCount h : ℝ)
      have hnonneg : 0 ≤ A h := abs_nonneg _
      have hsq := mul_self_le_mul_self hnonneg hlip
      calc
        (A h) ^ 2 = A h * A h := sq (A h)
        _ ≤ (8 / ((k : ℝ) - 3) * |(leafCount h : ℝ) - expectedLeafCount k θ|) *
              (8 / ((k : ℝ) - 3) * |(leafCount h : ℝ) - expectedLeafCount k θ|) := hsq
        _ = (8 / ((k : ℝ) - 3)) ^ 2 * |(leafCount h : ℝ) - expectedLeafCount k θ| ^ 2 := by ring
        _ = (8 / ((k : ℝ) - 3)) ^ 2 * ((leafCount h : ℝ) - expectedLeafCount k θ) ^ 2 := by
              rw [sq_abs]
    refine le_trans (expect_mono P hpoint) ?_
    rw [expect_const_mul]
    have hvar := expect_sq_leafCount_sub_le (by omega : 2 ≤ k) θ hθ0 hθ1
    refine le_trans (mul_le_mul_of_nonneg_left hvar (sq_nonneg _)) ?_
    dsimp [S]
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hk2_nonneg]
    have hne : (k : ℝ) - 3 ≠ 0 := ne_of_gt hk3_pos
    field_simp
    ring_nf
    exact le_rfl
  have hA_exp : P.expect A ≤ S := by
    refine le_trans (expect_le_sqrt_expect_sq P A) ?_
    rw [← Real.sqrt_sq hS_nonneg]
    exact Real.sqrt_le_sqrt hA_sq
  have hle_Sη : P.expect (fun h : TreeHistory k ↦ (θhat h - θ) ^ 2) ≤ (S + η) ^ 2 := by
    have hpoint : ∀ h : TreeHistory k,
        (θhat h - θ) ^ 2 ≤ (A h) ^ 2 + 2 * η * A h + η ^ 2 := by
      intro h
      have htri : |θhat h - θ| ≤ A h + η := by
        have h1 : |θhat h - θ| = |(θhat h - clippedLeafEstimator k (leafCount h : ℝ)) +
            (clippedLeafEstimator k (leafCount h : ℝ) - θ)| := by ring_nf
        rw [h1]
        exact le_trans (abs_add_le _ _) (by linarith [happrox h])
      have hsq := mul_self_le_mul_self (abs_nonneg (θhat h - θ)) htri
      calc
        (θhat h - θ) ^ 2 = |θhat h - θ| ^ 2 := (sq_abs _).symm
        _ = |θhat h - θ| * |θhat h - θ| := sq _
        _ ≤ (A h + η) * (A h + η) := hsq
        _ = (A h) ^ 2 + 2 * η * A h + η ^ 2 := by ring
    refine le_trans (expect_mono P hpoint) ?_
    rw [expect_add, expect_add, expect_const_mul, expect_const]
    nlinarith
  rw [estErrorBound_def]
  rcases min_cases 1 (S + η) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin]; exact hle_one
  · rw [hmin]; exact hle_Sη

/-- Root-mean-square parameter estimation error bound for any `[0, 1]`-valued estimator `θhat`
within `η ≥ 0` of `clippedLeafEstimator k (leafCount h : ℝ)`:
`\bigl(\mathbb{E}_\theta |\widehat{\theta}_k - \theta|^2\bigr)^{1/2} \le
\min\{1, \frac{4 \sqrt{k - 2}}{k - 3} + \eta\}`. -/
theorem sqrt_expect_sq_sub_le_estErrorBound {k : ℕ} (hk4 : 4 ≤ k) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {η : ℝ} (hη : 0 ≤ η) (θhat : TreeHistory k → ℝ)
    (hθhat0 : ∀ h, 0 ≤ θhat h) (hθhat1 : ∀ h, θhat h ≤ 1)
    (happrox : ∀ h, |θhat h - clippedLeafEstimator k (leafCount h : ℝ)| ≤ η) :
    Real.sqrt ((mixtureLaw θ hθ0 hθ1).expect (fun h : TreeHistory k ↦ |θhat h - θ| ^ 2)) ≤
      estErrorBound k η := by
  simp_rw [sq_abs]
  rw [← Real.sqrt_sq (estErrorBound_nonneg hk4 hη)]
  exact Real.sqrt_le_sqrt
    (expect_sq_sub_le_estErrorBound_sq hk4 θ hθ0 hθ1 hη θhat hθhat0 hθhat1 happrox)

/-- Expected absolute parameter estimation error bound for any `[0, 1]`-valued estimator `θhat`
within `η ≥ 0` of `clippedLeafEstimator k (leafCount h : ℝ)`:
`\mathbb{E}_\theta |\widehat{\theta}_k - \theta| \le
\min\{1, \frac{4 \sqrt{k - 2}}{k - 3} + \eta\}`. -/
theorem expect_abs_sub_le_estErrorBound {k : ℕ} (hk4 : 4 ≤ k) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {η : ℝ} (hη : 0 ≤ η) (θhat : TreeHistory k → ℝ)
    (hθhat0 : ∀ h, 0 ≤ θhat h) (hθhat1 : ∀ h, θhat h ≤ 1)
    (happrox : ∀ h, |θhat h - clippedLeafEstimator k (leafCount h : ℝ)| ≤ η) :
    (mixtureLaw θ hθ0 hθ1).expect (fun h : TreeHistory k ↦ |θhat h - θ|) ≤
      estErrorBound k η := by
  refine le_trans (expect_le_sqrt_expect_sq (mixtureLaw θ hθ0 hθ1) (fun h ↦ |θhat h - θ|)) ?_
  exact sqrt_expect_sq_sub_le_estErrorBound hk4 θ hθ0 hθ1 hη θhat hθhat0 hθhat1 happrox

/-- Exact clipped inverse estimator root-mean-square error bound (with tolerance `η = 0`). -/
theorem sqrt_expect_sq_clippedLeafEstimator_sub_le {k : ℕ} (hk4 : 4 ≤ k) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Real.sqrt ((mixtureLaw θ hθ0 hθ1).expect
      (fun h : TreeHistory k ↦ |clippedLeafEstimator k (leafCount h : ℝ) - θ| ^ 2)) ≤
      estErrorBound k 0 :=
  sqrt_expect_sq_sub_le_estErrorBound hk4 θ hθ0 hθ1 le_rfl
    (fun h ↦ clippedLeafEstimator k (leafCount h : ℝ))
    (fun h ↦ clippedLeafEstimator_nonneg k (leafCount h : ℝ))
    (fun h ↦ clippedLeafEstimator_le_one k (leafCount h : ℝ))
    (fun _ ↦ by simp)

/-- Exact clipped inverse estimator expected absolute error bound (with tolerance `η = 0`). -/
theorem expect_abs_clippedLeafEstimator_sub_le {k : ℕ} (hk4 : 4 ≤ k) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (mixtureLaw θ hθ0 hθ1).expect
        (fun h : TreeHistory k ↦ |clippedLeafEstimator k (leafCount h : ℝ) - θ|) ≤
      estErrorBound k 0 :=
  expect_abs_sub_le_estErrorBound hk4 θ hθ0 hθ1 le_rfl
    (fun h ↦ clippedLeafEstimator k (leafCount h : ℝ))
    (fun h ↦ clippedLeafEstimator_nonneg k (leafCount h : ℝ))
    (fun h ↦ clippedLeafEstimator_le_one k (leafCount h : ℝ))
    (fun _ ↦ by simp)

/-! ### 3. Computable rational bisection estimator -/

/-- Number of bisection steps `⌈log_2 ⌈1 / η⌉₊⌉` needed to reach rational accuracy `η > 0`. -/
def bisectSteps (η : ℚ) : ℕ :=
  if η ≤ 0 then 0 else Nat.clog 2 ⌈(1 / η : ℚ)⌉₊

/-- Definitional expansion of `bisectSteps`. -/
theorem bisectSteps_def (η : ℚ) :
    bisectSteps η = if η ≤ 0 then 0 else Nat.clog 2 ⌈(1 / η : ℚ)⌉₊ := by
  unfold bisectSteps
  rfl

/-- One rational bisection update step on `[a, b]` using `expectedLeafCountRat k`. -/
def bisectStep (k : ℕ) (L : ℚ) (ab : ℚ × ℚ) : ℚ × ℚ :=
  let mid := (ab.1 + ab.2) / 2
  if expectedLeafCountRat k mid ≤ L then (mid, ab.2) else (ab.1, mid)

/-- Definitional expansion of `bisectStep`. -/
theorem bisectStep_def (k : ℕ) (L : ℚ) (ab : ℚ × ℚ) :
    bisectStep k L ab =
      if expectedLeafCountRat k ((ab.1 + ab.2) / 2) ≤ L then
        ((ab.1 + ab.2) / 2, ab.2)
      else (ab.1, (ab.1 + ab.2) / 2) := by
  unfold bisectStep
  rfl

/-- Iterated rational bisection bracket `[a_m, b_m] ⊆ [0, 1]` after `m` steps starting from
`(0, 1)`. -/
def bisectInterval (k : ℕ) (L : ℚ) : ℕ → ℚ × ℚ
  | 0 => (0, 1)
  | m + 1 => bisectStep k L (bisectInterval k L m)

/-- Base case `bisectInterval k L 0 = (0, 1)`. -/
@[simp]
theorem bisectInterval_zero (k : ℕ) (L : ℚ) : bisectInterval k L 0 = (0, 1) := by
  unfold bisectInterval
  rfl

/-- Recursive step `bisectInterval k L (m + 1) = bisectStep k L (bisectInterval k L m)`. -/
@[simp]
theorem bisectInterval_succ (k : ℕ) (L : ℚ) (m : ℕ) :
    bisectInterval k L (m + 1) = bisectStep k L (bisectInterval k L m) := by
  rfl

/-- Computable rational bisection estimator `\widehat{\theta}_k(L, \eta) \in [0, 1]` obtained by
returning the left endpoint of `bisectInterval k L (bisectSteps η)`. -/
def bisectLeafEstimator (k : ℕ) (L : ℚ) (η : ℚ) : ℚ :=
  (bisectInterval k L (bisectSteps η)).1

/-- Definitional expansion of `bisectLeafEstimator`. -/
theorem bisectLeafEstimator_def (k : ℕ) (L η : ℚ) :
    bisectLeafEstimator k L η = (bisectInterval k L (bisectSteps η)).1 := by
  unfold bisectLeafEstimator
  rfl

/-- After `m` steps, `bisectInterval k L m = (a, b)` satisfies `0 ≤ a < b ≤ 1` and
`b - a = (1 / 2) ^ m`. -/
theorem bisectInterval_bounds_and_width (k : ℕ) (L : ℚ) (m : ℕ) :
    0 ≤ (bisectInterval k L m).1 ∧
      (bisectInterval k L m).1 < (bisectInterval k L m).2 ∧
      (bisectInterval k L m).2 ≤ 1 ∧
      (bisectInterval k L m).2 - (bisectInterval k L m).1 = (1 / 2 : ℚ) ^ m := by
  induction m with
  | zero =>
    rw [bisectInterval_zero]
    norm_num
  | succ m ih =>
    rcases ih with ⟨ha0, hab, hb1, hwidth⟩
    rw [bisectInterval_succ, bisectStep_def]
    split_ifs
    · refine ⟨by linarith, by linarith, hb1, ?_⟩
      dsimp only
      rw [pow_succ]
      linarith
    · refine ⟨ha0, by linarith, by linarith, ?_⟩
      dsimp only
      rw [pow_succ]
      linarith

/-- For `k ≥ 4`, the ideal clipped inverse estimator `clippedLeafEstimator k (L : ℝ)` remains
inside every rational bisection interval `bisectInterval k L m`. -/
theorem clippedLeafEstimator_mem_bisectInterval {k : ℕ} (hk4 : 4 ≤ k) (L : ℚ) (m : ℕ) :
    ((bisectInterval k L m).1 : ℝ) ≤ clippedLeafEstimator k (L : ℝ) ∧
      clippedLeafEstimator k (L : ℝ) ≤ ((bisectInterval k L m).2 : ℝ) := by
  induction m with
  | zero =>
    rw [bisectInterval_zero, Rat.cast_zero, Rat.cast_one]
    exact ⟨clippedLeafEstimator_nonneg k (L : ℝ), clippedLeafEstimator_le_one k (L : ℝ)⟩
  | succ m ih =>
    rcases ih with ⟨ha_le, hle_b⟩
    have hbw := bisectInterval_bounds_and_width k L m
    let a := (bisectInterval k L m).1
    let b := (bisectInterval k L m).2
    let mid := (a + b) / 2
    have hmid_pos : (0 : ℝ) < (mid : ℝ) := by
      have : (0 : ℚ) < mid := by dsimp [mid, a, b]; linarith [hbw.1, hbw.2.1]
      exact_mod_cast this
    have hmid_lt_one : (mid : ℝ) < 1 := by
      have : mid < 1 := by dsimp [mid, a, b]; linarith [hbw.2.1, hbw.2.2.1]
      exact_mod_cast this
    have hmid_mem : (mid : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_of_lt hmid_pos, le_of_lt hmid_lt_one⟩
    have hmono := strictMonoOn_expectedLeafCount hk4
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
    have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.mpr zero_le_one
    have h0_lt_mid : expectedLeafCount k 0 < expectedLeafCount k (mid : ℝ) :=
      hmono h0_mem hmid_mem hmid_pos
    have hmid_lt_1 : expectedLeafCount k (mid : ℝ) < expectedLeafCount k 1 :=
      hmono hmid_mem h1_mem hmid_lt_one
    have hclip_mem : clippedLeafEstimator k (L : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      clippedLeafEstimator_mem_Icc k (L : ℝ)
    rw [bisectInterval_succ, bisectStep_def]
    split_ifs with hle
    · refine ⟨?_, hle_b⟩
      have hmid_le_L : expectedLeafCount k (mid : ℝ) ≤ (L : ℝ) := by
        have hq : (expectedLeafCountRat k mid : ℝ) ≤ (L : ℝ) := by exact_mod_cast hle
        rwa [expectedLeafCountRat_cast] at hq
      by_cases hL1 : expectedLeafCount k 1 ≤ (L : ℝ)
      · rw [clippedLeafEstimator_of_one_le hk4 hL1]
        exact le_of_lt hmid_lt_one
      · have hL0 : expectedLeafCount k 0 < (L : ℝ) := lt_of_lt_of_le h0_lt_mid hmid_le_L
        have heq := expectedLeafCount_clippedLeafEstimator_of_mem hL0 (lt_of_not_ge hL1)
        by_contra hlt
        have hlt' : clippedLeafEstimator k (L : ℝ) < (mid : ℝ) := lt_of_not_ge hlt
        have hlt_val := hmono hclip_mem hmid_mem hlt'
        linarith
    · refine ⟨ha_le, ?_⟩
      have hL_lt_mid : (L : ℝ) < expectedLeafCount k (mid : ℝ) := by
        have hq : L < expectedLeafCountRat k mid := lt_of_not_ge hle
        have hr : (L : ℝ) < (expectedLeafCountRat k mid : ℝ) := by exact_mod_cast hq
        rwa [expectedLeafCountRat_cast] at hr
      by_cases hL0 : (L : ℝ) ≤ expectedLeafCount k 0
      · rw [clippedLeafEstimator_of_le_zero hL0]
        exact le_of_lt hmid_pos
      · have hL1 : (L : ℝ) < expectedLeafCount k 1 := lt_trans hL_lt_mid hmid_lt_1
        have heq := expectedLeafCount_clippedLeafEstimator_of_mem (lt_of_not_ge hL0) hL1
        by_contra hlt
        have hlt' : (mid : ℝ) < clippedLeafEstimator k (L : ℝ) := lt_of_not_ge hlt
        have hlt_val := hmono hmid_mem hclip_mem hlt'
        linarith

/-- For `η > 0`, the interval width `(1 / 2) ^ bisectSteps η` is at most `η`. -/
theorem bisectSteps_width_le {η : ℚ} (hη : 0 < η) :
    ((1 / 2 : ℚ) ^ bisectSteps η : ℝ) ≤ (η : ℝ) := by
  have hnot : ¬ η ≤ 0 := not_le.mpr hη
  rw [bisectSteps_def, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
  have hceil : (1 / η : ℚ) ≤ (⌈(1 / η : ℚ)⌉₊ : ℚ) := Nat.le_ceil (1 / η)
  have hpow : ⌈(1 / η : ℚ)⌉₊ ≤ 2 ^ Nat.clog 2 ⌈(1 / η : ℚ)⌉₊ :=
    Nat.le_pow_clog (by decide : 1 < 2) _
  have hpow_q : (1 / η : ℚ) ≤ (2 : ℚ) ^ Nat.clog 2 ⌈(1 / η : ℚ)⌉₊ := by
    have hpow' : (⌈(1 / η : ℚ)⌉₊ : ℚ) ≤ ((2 ^ Nat.clog 2 ⌈(1 / η : ℚ)⌉₊ : ℕ) : ℚ) := by
      exact_mod_cast hpow
    push_cast at hpow'
    exact le_trans hceil hpow'
  have hq : (1 / 2 : ℚ) ^ Nat.clog 2 ⌈(1 / η : ℚ)⌉₊ ≤ η := by
    have hpos : (0 : ℚ) < (2 : ℚ) ^ Nat.clog 2 ⌈(1 / η : ℚ)⌉₊ := by positivity
    rw [one_div, inv_pow, ← one_div, div_le_iff₀ hpos]
    have hmul := mul_le_mul_of_nonneg_left hpow_q (le_of_lt hη)
    rw [mul_one_div_cancel (ne_of_gt hη)] at hmul
    exact hmul
  exact_mod_cast hq

/-- For all `k`, `L`, and `η`, `0 ≤ bisectLeafEstimator k L η`. -/
theorem bisectLeafEstimator_nonneg (k : ℕ) (L η : ℚ) :
    0 ≤ bisectLeafEstimator k L η := by
  rw [bisectLeafEstimator_def]
  exact (bisectInterval_bounds_and_width k L (bisectSteps η)).1

/-- For all `k`, `L`, and `η`, `bisectLeafEstimator k L η ≤ 1`. -/
theorem bisectLeafEstimator_le_one (k : ℕ) (L η : ℚ) :
    bisectLeafEstimator k L η ≤ 1 := by
  rw [bisectLeafEstimator_def]
  have hbw := bisectInterval_bounds_and_width k L (bisectSteps η)
  linarith

/-- For `k ≥ 4`, rational leaf count `L : ℚ`, and tolerance `η > 0`, the computable rational
bisection estimator satisfies `|\widehat{\theta}_k(L, \eta) - \widetilde{\theta}_k(L)| \le \eta`.
-/
theorem abs_bisectLeafEstimator_sub_clippedLeafEstimator_le {k : ℕ} (hk4 : 4 ≤ k)
    (L : ℚ) {η : ℚ} (hη : 0 < η) :
    |(bisectLeafEstimator k L η : ℝ) - clippedLeafEstimator k (L : ℝ)| ≤ (η : ℝ) := by
  rw [bisectLeafEstimator_def]
  have hmem := clippedLeafEstimator_mem_bisectInterval hk4 L (bisectSteps η)
  have hbw := bisectInterval_bounds_and_width k L (bisectSteps η)
  have hw : ((bisectInterval k L (bisectSteps η)).2 : ℝ) -
      ((bisectInterval k L (bisectSteps η)).1 : ℝ) =
      ((1 / 2 : ℚ) ^ bisectSteps η : ℝ) := by
    rw [← Rat.cast_sub, hbw.2.2.2, Rat.cast_pow]
  rw [abs_of_nonpos (by linarith [hmem.1])]
  linarith [hmem.2, hw, bisectSteps_width_le hη]

/-- Computable rational bisection estimator root-mean-square error bound (Corollary 6.2). -/
theorem sqrt_expect_sq_bisectLeafEstimator_sub_le {k : ℕ} (hk4 : 4 ≤ k) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {η : ℚ} (hη : 0 < η) :
    Real.sqrt ((mixtureLaw θ hθ0 hθ1).expect
      (fun h : TreeHistory k ↦
        |(bisectLeafEstimator k (leafCount h : ℚ) η : ℝ) - θ| ^ 2)) ≤
      estErrorBound k (η : ℝ) := by
  refine sqrt_expect_sq_sub_le_estErrorBound hk4 θ hθ0 hθ1 (by exact_mod_cast le_of_lt hη)
    (fun h ↦ (bisectLeafEstimator k (leafCount h : ℚ) η : ℝ))
    (fun h ↦ by exact_mod_cast bisectLeafEstimator_nonneg k (leafCount h : ℚ) η)
    (fun h ↦ by exact_mod_cast bisectLeafEstimator_le_one k (leafCount h : ℚ) η)
    (fun h ↦ ?_)
  have hcast : ((leafCount h : ℚ) : ℝ) = (leafCount h : ℝ) := by push_cast; rfl
  rw [← hcast]
  exact abs_bisectLeafEstimator_sub_clippedLeafEstimator_le hk4 (leafCount h : ℚ) hη

/-- Computable rational bisection estimator expected absolute error bound (Corollary 6.2). -/
theorem expect_abs_bisectLeafEstimator_sub_le {k : ℕ} (hk4 : 4 ≤ k) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {η : ℚ} (hη : 0 < η) :
    (mixtureLaw θ hθ0 hθ1).expect
        (fun h : TreeHistory k ↦
          |(bisectLeafEstimator k (leafCount h : ℚ) η : ℝ) - θ|) ≤
      estErrorBound k (η : ℝ) := by
  refine expect_abs_sub_le_estErrorBound hk4 θ hθ0 hθ1 (by exact_mod_cast le_of_lt hη)
    (fun h ↦ (bisectLeafEstimator k (leafCount h : ℚ) η : ℝ))
    (fun h ↦ by exact_mod_cast bisectLeafEstimator_nonneg k (leafCount h : ℚ) η)
    (fun h ↦ by exact_mod_cast bisectLeafEstimator_le_one k (leafCount h : ℚ) η)
    (fun h ↦ ?_)
  have hcast : ((leafCount h : ℚ) : ℝ) = (leafCount h : ℝ) := by push_cast; rfl
  rw [← hcast]
  exact abs_bisectLeafEstimator_sub_clippedLeafEstimator_le hk4 (leafCount h : ℚ) hη

end Papers.arxiv_2609_40077

end
