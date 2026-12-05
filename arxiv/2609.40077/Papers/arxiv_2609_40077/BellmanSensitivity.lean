module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marek Gałązka and Hanna Wdowicka, "Robust and Learned Online Matching in Growing Trees",
arXiv:2609.40077 (v1), https://arxiv.org/abs/2609.40077v1. Original paper copyright (c) 2026
Marek Gałązka and Hanna Wdowicka, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2609_40077.Bellman

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity

/-!
# Bellman Price Sensitivity and Local Action Loss

This module formalizes Section 7.1 of Gałązka and Wdowicka, *Robust and Learned Online Matching in
Growing Trees* (`arXiv:2609.40077v1`).

We analyze the parameter sensitivity of the backward Bellman vertex prices under the
constant-parameter uniform--preferential attachment mixture forecast `mixtureForecast` and derive
one-step local action-loss bounds comparing a misspecified threshold rule against the true
Bellman-optimal action:

1. **Sensitivity factor `K_{s,n}`**: `sensitivityFactor s n` defines the multiplicative
   amplification factor `\prod_{r=s}^{n-1} (1 + \frac{1}{2(r - 1)}) - 1`, together with its
   backward recurrence step `sensitivityFactor_step` and square-root upper bounds
   `sensitivityFactor_le_sqrt` and `sensitivityFactor_succ_le_two_mul_sqrt`.
2. **Bellman price sensitivity and local action loss**: `mixtureBellmanB`, `acceptAdvantage`, and
   `localActionLoss` formalize the mixture Bellman vertex prices `b_s^\theta(d)`, acceptance
   advantage `\Delta_t(d; \theta)`, and one-step local suboptimality gap of the `\theta'`-threshold
   action under the true parameter `\theta`, proving the Lipschitz price-sensitivity bound
   `abs_mixtureBellmanB_sub_le` and local action-loss bound `localActionLoss_le`.

## Main declarations

* `Papers.arxiv_2609_40077.mixtureBellmanB`: Bellman vertex price `b_s^\theta(d)` under
  `mixtureForecast`.
* `Papers.arxiv_2609_40077.sensitivityFactor`: backward sensitivity amplification factor
  `K_{s,n}`.
* `Papers.arxiv_2609_40077.sensitivityFactor_step`,
  `Papers.arxiv_2609_40077.sensitivityFactor_le_sqrt`,
  `Papers.arxiv_2609_40077.sensitivityFactor_succ_le_two_mul_sqrt`: recurrence identity and
  square-root upper bounds for `sensitivityFactor`.
* `Papers.arxiv_2609_40077.mixtureForecast_kernel_le`,
  `Papers.arxiv_2609_40077.abs_mixtureForecast_kernel_sub_le`: uniform upper bound and parameter
  Lipschitz bound for the mixture attachment kernel.
* `Papers.arxiv_2609_40077.abs_mixtureBellmanB_sub_le`: Lipschitz bound
  `|b_s^\theta(d) - b_s^{\theta'}(d)| \le |\theta - \theta'| (d + 1) K_{s,n}`.
* `Papers.arxiv_2609_40077.acceptAdvantage`, `Papers.arxiv_2609_40077.localActionLoss`: true
  acceptance advantage `\Delta_t(d; \theta)` and one-step local action loss under a misspecified
  threshold.
* `Papers.arxiv_2609_40077.localActionLoss_le`,
  `Papers.arxiv_2609_40077.max_bellmanValue_sub_thresholdPolicy_eq_localActionLoss`: upper bound
  `|\theta - \theta'| (d + 4) K_{t+1,n}` and Bellman value-gap representation for `localActionLoss`.

## Source correspondence

* `\label{sec:epoch}` (Section 7, Section 7.1): `mixtureBellmanB`, `sensitivityFactor`,
  `acceptAdvantage`, `localActionLoss`.
* `\label{eq:sensitivity-factor}`: `sensitivityFactor`, `sensitivityFactor_of_le`,
  `sensitivityFactor_self`, `sensitivityFactor_step`.
* `\label{eq:factor-estimate}`: `sensitivityFactor_le_sqrt`,
  `sensitivityFactor_succ_le_two_mul_sqrt`.
* `\label{lem:sensitivity}` (Lemma 7.1): `mixtureForecast_kernel_le`,
  `abs_mixtureForecast_kernel_sub_le`, `abs_mixtureBellmanB_sub_le`, `localActionLoss_le`,
  `max_bellmanValue_sub_thresholdPolicy_eq_localActionLoss`.
* `\label{eq:price-sensitivity}`: `abs_mixtureBellmanB_sub_le`.
* `\label{eq:local-action-loss}`: `localActionLoss`, `localActionLoss_le`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_40077

/-! ### 1. Mixture Bellman prices and the sensitivity amplification factor `K_{s,n}` -/

/-- Backward Bellman vertex price `b_s^\theta(d)` under the constant-parameter uniform--preferential
attachment mixture forecast `mixtureForecast n θ hθ0 hθ1`. -/
noncomputable def mixtureBellmanB (n : ℕ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (s d : ℕ) : ℝ :=
  bellmanB (mixtureForecast n θ hθ0 hθ1) s d

/-- Unfolding lemma for `mixtureBellmanB`. -/
theorem mixtureBellmanB_def (n : ℕ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (s d : ℕ) :
    mixtureBellmanB n θ hθ0 hθ1 s d = bellmanB (mixtureForecast n θ hθ0 hθ1) s d := by
  unfold mixtureBellmanB; rfl

/-- The mixture Bellman vertex price vanishes at and beyond the horizon `n ≤ s`. -/
@[simp]
theorem mixtureBellmanB_of_le {n : ℕ} (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {s : ℕ} (hns : n ≤ s) (d : ℕ) :
    mixtureBellmanB n θ hθ0 hθ1 s d = 0 := by
  rw [mixtureBellmanB_def]
  exact bellmanB_of_le (mixtureForecast n θ hθ0 hθ1) hns d

/-- The mixture Bellman vertex price at the terminal time `n` is `0`. -/
theorem mixtureBellmanB_self (n : ℕ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (d : ℕ) :
    mixtureBellmanB n θ hθ0 hθ1 n d = 0 :=
  mixtureBellmanB_of_le θ hθ0 hθ1 le_rfl d

/-- One-step backward recurrence for `mixtureBellmanB` when `s < n`. -/
theorem mixtureBellmanB_of_lt {n : ℕ} (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {s : ℕ} (hsn : s < n) (d : ℕ) :
    mixtureBellmanB n θ hθ0 hθ1 s d =
      (1 - (mixtureForecast n θ hθ0 hθ1).kernel s d) *
          mixtureBellmanB n θ hθ0 hθ1 (s + 1) d +
        (mixtureForecast n θ hθ0 hθ1).kernel s d *
          max (mixtureBellmanB n θ hθ0 hθ1 (s + 1) (d + 1))
            (1 - mixtureBellmanB n θ hθ0 hθ1 (s + 1) 1) := by
  simp only [mixtureBellmanB_def]
  exact bellmanB_of_lt (mixtureForecast n θ hθ0 hθ1) hsn d

/-- Every mixture Bellman vertex price on a legal degree `1 ≤ d < s` is nonnegative. -/
theorem mixtureBellmanB_nonneg {n : ℕ} (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {s d : ℕ} (hs2 : 2 ≤ s) (hsn : s ≤ n) (hd1 : 1 ≤ d) (hds : d < s) :
    0 ≤ mixtureBellmanB n θ hθ0 hθ1 s d := by
  rw [mixtureBellmanB_def]
  exact bellmanB_nonneg (mixtureForecast n θ hθ0 hθ1) hs2 hsn hd1 hds

/-- Every mixture Bellman vertex price on a legal degree `1 ≤ d < s` is at most `1`. -/
theorem mixtureBellmanB_le_one {n : ℕ} (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {s d : ℕ} (hs2 : 2 ≤ s) (hsn : s ≤ n) (hd1 : 1 ≤ d) (hds : d < s) :
    mixtureBellmanB n θ hθ0 hθ1 s d ≤ 1 := by
  rw [mixtureBellmanB_def]
  exact bellmanB_le_one (mixtureForecast n θ hθ0 hθ1) hs2 hsn hd1 hds

/-- The mixture Bellman vertex price is nondecreasing in the vertex degree `d`. -/
theorem mixtureBellmanB_mono {n : ℕ} (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {s d₁ d₂ : ℕ} (hs2 : 2 ≤ s) (hsn : s ≤ n)
    (hd1 : 1 ≤ d₁) (hdd : d₁ ≤ d₂) (hd2 : d₂ < s) :
    mixtureBellmanB n θ hθ0 hθ1 s d₁ ≤ mixtureBellmanB n θ hθ0 hθ1 s d₂ := by
  simp only [mixtureBellmanB_def]
  exact bellmanB_mono (mixtureForecast n θ hθ0 hθ1) hs2 hsn hd1 hdd hd2

/-- Multiplicative Bellman sensitivity amplification factor
`K_{s,n} = \prod_{r=s}^{n-1} (1 + \frac{1}{2(r - 1)}) - 1`. -/
noncomputable def sensitivityFactor (s n : ℕ) : ℝ :=
  (∏ r ∈ Finset.Ico s n, (1 + 1 / (2 * ((r : ℝ) - 1)))) - 1

/-- Unfolding lemma for `sensitivityFactor`. -/
theorem sensitivityFactor_def (s n : ℕ) :
    sensitivityFactor s n =
      (∏ r ∈ Finset.Ico s n, (1 + 1 / (2 * ((r : ℝ) - 1)))) - 1 := by
  unfold sensitivityFactor; rfl

/-- The sensitivity factor `sensitivityFactor s n` vanishes whenever `n ≤ s`. -/
@[simp]
theorem sensitivityFactor_of_le {s n : ℕ} (hns : n ≤ s) :
    sensitivityFactor s n = 0 := by
  rw [sensitivityFactor_def, Finset.Ico_eq_empty_of_le hns]
  simp

/-- At the terminal time `s = n`, the sensitivity factor `K_{n,n}` equals `0`. -/
theorem sensitivityFactor_self (n : ℕ) :
    sensitivityFactor n n = 0 :=
  sensitivityFactor_of_le le_rfl

/-- For `2 ≤ s`, the sensitivity amplification factor `sensitivityFactor s n` is nonnegative. -/
theorem sensitivityFactor_nonneg {s n : ℕ} (hs : 2 ≤ s) :
    0 ≤ sensitivityFactor s n := by
  rw [sensitivityFactor_def]
  suffices hprod : 1 ≤ ∏ r ∈ Finset.Ico s n, (1 + 1 / (2 * ((r : ℝ) - 1))) by linarith
  refine Finset.prod_induction _ (fun x ↦ 1 ≤ x)
    (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl (fun r hr ↦ ?_)
  have hrs : 2 ≤ r := le_trans hs (Finset.mem_Ico.mp hr).1
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrs
  have hpos : 0 ≤ 1 / (2 * ((r : ℝ) - 1)) := div_nonneg zero_le_one (by linarith)
  linarith

/-- One-step backward recurrence for `sensitivityFactor`:
`(1 + \frac{1}{2(s - 1)}) K_{s+1,n} + \frac{1}{2(s - 1)} = K_{s,n}` for `s < n`. -/
theorem sensitivityFactor_step {s n : ℕ} (hsn : s < n) :
    (1 + 1 / (2 * ((s : ℝ) - 1))) * sensitivityFactor (s + 1) n +
      1 / (2 * ((s : ℝ) - 1)) = sensitivityFactor s n := by
  rw [sensitivityFactor_def, sensitivityFactor_def]
  have hIco : Finset.Ico s n = insert s (Finset.Ico (s + 1) n) := by
    ext r
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hnotMem : s ∉ Finset.Ico (s + 1) n := by simp
  rw [hIco, Finset.prod_insert hnotMem]
  ring

private lemma sq_one_add_inv_two_sub_one_le {r : ℕ} (hr3 : 3 ≤ r) :
    (1 + 1 / (2 * ((r : ℝ) - 1))) ^ 2 ≤ ((r : ℝ) - 1) / ((r : ℝ) - 2) := by
  have hr : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
  have hr1 : 0 < 2 * ((r : ℝ) - 1) := by linarith
  have hr2 : 0 < (r : ℝ) - 2 := by linarith
  have hEq : 1 + 1 / (2 * ((r : ℝ) - 1)) = (2 * (r : ℝ) - 1) / (2 * ((r : ℝ) - 1)) := by
    rw [one_add_div hr1.ne']
    ring
  rw [hEq, div_pow, div_le_div_iff₀ (pow_pos hr1 2) hr2]
  have hdiff :
      ((r : ℝ) - 1) * (2 * ((r : ℝ) - 1)) ^ 2 - (2 * (r : ℝ) - 1) ^ 2 * ((r : ℝ) - 2) =
        3 * ((r : ℝ) - 3) + 7 := by ring
  linarith

private lemma prod_Ico_sq_le_div {s n : ℕ} (hs3 : 3 ≤ s) (hsn : s ≤ n) :
    (∏ r ∈ Finset.Ico s n, (1 + 1 / (2 * ((r : ℝ) - 1)))) ^ 2 ≤
      ((n : ℝ) - 2) / ((s : ℝ) - 2) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hsn with hEq | hlt
    · subst hEq
      have hs : (3 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hs3
      have hne : ((m + 1 : ℕ) : ℝ) - 2 ≠ 0 := by linarith
      rw [Finset.Ico_self, Finset.prod_empty, one_pow, div_self hne]
    · have hsm : s ≤ m := Nat.le_of_lt_succ hlt
      have hm3 : 3 ≤ m := le_trans hs3 hsm
      have hm : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      have hs : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs3
      have hIco : Finset.Ico s (m + 1) = insert m (Finset.Ico s m) := by
        ext r
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hnotMem : m ∉ Finset.Ico s m := by simp
      rw [hIco, Finset.prod_insert hnotMem, mul_pow]
      have hstep := sq_one_add_inv_two_sub_one_le hm3
      have hih := ih hsm
      have hmul :
          (1 + 1 / (2 * ((m : ℝ) - 1))) ^ 2 *
            (∏ r ∈ Finset.Ico s m, (1 + 1 / (2 * ((r : ℝ) - 1)))) ^ 2 ≤
          (((m : ℝ) - 1) / ((m : ℝ) - 2)) * (((m : ℝ) - 2) / ((s : ℝ) - 2)) :=
        mul_le_mul hstep hih (sq_nonneg _) (div_nonneg (by linarith) (by linarith))
      have hcancel :
          (((m : ℝ) - 1) / ((m : ℝ) - 2)) * (((m : ℝ) - 2) / ((s : ℝ) - 2)) =
            (((m + 1 : ℕ) : ℝ) - 2) / ((s : ℝ) - 2) := by
        have hm2 : (m : ℝ) - 2 ≠ 0 := by linarith
        push_cast
        rw [div_mul_div_cancel₀ hm2]
        ring
      linarith

/-- Square-root upper bound `K_{s,n} \le \sqrt{(n - 2)/(s - 2)} - 1` for `3 ≤ s ≤ n`. -/
theorem sensitivityFactor_le_sqrt {s n : ℕ} (hs3 : 3 ≤ s) (hsn : s ≤ n) :
    sensitivityFactor s n ≤ Real.sqrt (((n : ℝ) - 2) / ((s : ℝ) - 2)) - 1 := by
  rw [sensitivityFactor_def]
  have hprod_nonneg : 0 ≤ ∏ r ∈ Finset.Ico s n, (1 + 1 / (2 * ((r : ℝ) - 1))) := by
    have hnonneg := sensitivityFactor_nonneg (s := s) (n := n) (by omega)
    rw [sensitivityFactor_def] at hnonneg
    linarith
  have hsq := prod_Ico_sq_le_div hs3 hsn
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq hprod_nonneg] at hsqrt
  linarith

/-- Coarse square-root bound `K_{t+1,n} \le 2 \sqrt{n / t}` for `4 ≤ t < n`. -/
theorem sensitivityFactor_succ_le_two_mul_sqrt {t n : ℕ} (ht4 : 4 ≤ t) (htn : t < n) :
    sensitivityFactor (t + 1) n ≤ 2 * Real.sqrt ((n : ℝ) / (t : ℝ)) := by
  have hs3 : 3 ≤ t + 1 := by omega
  have hsn : t + 1 ≤ n := Nat.succ_le_of_lt htn
  have hbase := sensitivityFactor_le_sqrt hs3 hsn
  have ht : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht4
  have hn : (t : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hsn
  have hdiv :
      (((n : ℝ) - 2) / (((t + 1 : ℕ) : ℝ) - 2)) ≤ (2 : ℝ) ^ 2 * ((n : ℝ) / (t : ℝ)) := by
    push_cast
    have h1 : 0 < (t : ℝ) + 1 - 2 := by linarith
    have h2 : 0 < (t : ℝ) := by linarith
    rw [← mul_div_assoc, div_le_div_iff₀ h1 h2]
    nlinarith
  have hsqrt := Real.sqrt_le_sqrt hdiv
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at hsqrt
  linarith

/-! ### 2. Mixture kernel estimates, Bellman price sensitivity, and local action loss -/

/-- For every `θ ∈ [0, 1]`, `s ≥ 2`, and `d ≥ 1`, the mixture attachment probability satisfies
`q_s^\theta(d) \le \frac{d + 1}{2(s - 1)}`. -/
theorem mixtureForecast_kernel_le {n : ℕ} (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {s d : ℕ} (hs2 : 2 ≤ s) (hd1 : 1 ≤ d) :
    (mixtureForecast n θ hθ0 hθ1).kernel s d ≤ ((d : ℝ) + 1) / (2 * ((s : ℝ) - 1)) := by
  rw [mixtureForecast_kernel]
  have hs : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
  have hd : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hs_pos : 0 < (s : ℝ) := by linarith
  have hs1_pos : 0 < 2 * ((s : ℝ) - 1) := by linarith
  have h1 : (1 - θ) / (s : ℝ) ≤ 2 * (1 - θ) / (2 * ((s : ℝ) - 1)) := by
    rw [div_le_div_iff₀ hs_pos hs1_pos]
    nlinarith
  have h2 : 2 * (1 - θ) / (2 * ((s : ℝ) - 1)) + θ * (d : ℝ) / (2 * ((s : ℝ) - 1)) ≤
      ((d : ℝ) + 1) / (2 * ((s : ℝ) - 1)) := by
    rw [← add_div, div_le_div_iff_of_pos_right hs1_pos]
    nlinarith
  linarith

/-- For every `θ, θ' ∈ [0, 1]`, `s ≥ 2`, and `d ≥ 1`, the mixture attachment kernel is Lipschitz in
the parameter with constant `\frac{d}{2(s - 1)}`:
`|q_s^\theta(d) - q_s^{\theta'}(d)| \le \frac{|\theta - \theta'| d}{2(s - 1)}`. -/
theorem abs_mixtureForecast_kernel_sub_le {n : ℕ} (θ θ' : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθ'0 : 0 ≤ θ') (hθ'1 : θ' ≤ 1)
    {s d : ℕ} (hs2 : 2 ≤ s) (hd1 : 1 ≤ d) :
    |(mixtureForecast n θ hθ0 hθ1).kernel s d -
        (mixtureForecast n θ' hθ'0 hθ'1).kernel s d| ≤
      |θ - θ'| * (d : ℝ) / (2 * ((s : ℝ) - 1)) := by
  rw [mixtureForecast_kernel, mixtureForecast_kernel]
  have hs : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
  have hd : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hs_pos : 0 < (s : ℝ) := by linarith
  have hs1_pos : 0 < 2 * ((s : ℝ) - 1) := by linarith
  have hdiff :
      (1 - θ) / (s : ℝ) + θ * (d : ℝ) / (2 * ((s : ℝ) - 1)) -
        ((1 - θ') / (s : ℝ) + θ' * (d : ℝ) / (2 * ((s : ℝ) - 1))) =
      (θ - θ') * ((d : ℝ) / (2 * ((s : ℝ) - 1)) - 1 / (s : ℝ)) := by ring
  rw [hdiff, abs_mul, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_le]
  constructor
  · have hle :
        1 / (s : ℝ) ≤
          (d : ℝ) / (2 * ((s : ℝ) - 1)) + (d : ℝ) / (2 * ((s : ℝ) - 1)) := by
      rw [← add_div, div_le_div_iff₀ hs_pos hs1_pos]
      nlinarith
    linarith
  · have hpos : 0 ≤ 1 / (s : ℝ) := div_nonneg zero_le_one hs_pos.le
    linarith

private lemma abs_max_sub_max_le (x₁ y₁ x₂ y₂ : ℝ) :
    |max x₁ y₁ - max x₂ y₂| ≤ max |x₁ - x₂| |y₁ - y₂| := by
  rw [abs_le]
  have h1 : x₁ - x₂ ≤ |x₁ - x₂| := le_abs_self _
  have h2 : y₁ - y₂ ≤ |y₁ - y₂| := le_abs_self _
  have h3 : x₂ - x₁ ≤ |x₁ - x₂| := by rw [abs_sub_comm]; exact le_abs_self _
  have h4 : y₂ - y₁ ≤ |y₁ - y₂| := by rw [abs_sub_comm]; exact le_abs_self _
  have hm1 : |x₁ - x₂| ≤ max |x₁ - x₂| |y₁ - y₂| := le_max_left _ _
  have hm2 : |y₁ - y₂| ≤ max |x₁ - x₂| |y₁ - y₂| := le_max_right _ _
  have hx2 : x₂ ≤ max x₂ y₂ := le_max_left _ _
  have hy2 : y₂ ≤ max x₂ y₂ := le_max_right _ _
  have hx1 : x₁ ≤ max x₁ y₁ := le_max_left _ _
  have hy1 : y₁ ≤ max x₁ y₁ := le_max_right _ _
  have hhi : max x₁ y₁ ≤ max x₂ y₂ + max |x₁ - x₂| |y₁ - y₂| :=
    max_le (by linarith) (by linarith)
  have hlo : max x₂ y₂ ≤ max x₁ y₁ + max |x₁ - x₂| |y₁ - y₂| :=
    max_le (by linarith) (by linarith)
  constructor <;> linarith

/-- Bellman price sensitivity bound
`|b_s^\theta(d) - b_s^{\theta'}(d)| \le |\theta - \theta'| (d + 1) K_{s,n}` for all
`θ, θ' ∈ [0, 1]`, `2 ≤ s ≤ n`, and `1 ≤ d < s`. -/
theorem abs_mixtureBellmanB_sub_le {n : ℕ} (θ θ' : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθ'0 : 0 ≤ θ') (hθ'1 : θ' ≤ 1)
    {s d : ℕ} (hs2 : 2 ≤ s) (hsn : s ≤ n) (hd1 : 1 ≤ d) (hds : d < s) :
    |mixtureBellmanB n θ hθ0 hθ1 s d - mixtureBellmanB n θ' hθ'0 hθ'1 s d| ≤
      |θ - θ'| * ((d : ℝ) + 1) * sensitivityFactor s n := by
  rcases eq_or_lt_of_le hsn with rfl | hlt
  · simp
  · rw [mixtureBellmanB_of_lt θ hθ0 hθ1 hlt d, mixtureBellmanB_of_lt θ' hθ'0 hθ'1 hlt d]
    set Qθ := mixtureForecast n θ hθ0 hθ1
    set Qθ' := mixtureForecast n θ' hθ'0 hθ'1
    set qθ := Qθ.kernel s d
    set qθ' := Qθ'.kernel s d
    set bθ_d := mixtureBellmanB n θ hθ0 hθ1 (s + 1) d
    set bθ'_d := mixtureBellmanB n θ' hθ'0 hθ'1 (s + 1) d
    set bθ_d1 := mixtureBellmanB n θ hθ0 hθ1 (s + 1) (d + 1)
    set bθ'_d1 := mixtureBellmanB n θ' hθ'0 hθ'1 (s + 1) (d + 1)
    set bθ_1 := mixtureBellmanB n θ hθ0 hθ1 (s + 1) 1
    set bθ'_1 := mixtureBellmanB n θ' hθ'0 hθ'1 (s + 1) 1
    set Fθ := max bθ_d1 (1 - bθ_1)
    set Fθ' := max bθ'_d1 (1 - bθ'_1)
    set K := sensitivityFactor (s + 1) n
    have hs2' : 2 ≤ s + 1 := Nat.le_succ_of_le hs2
    have hsn' : s + 1 ≤ n := Nat.succ_le_of_lt hlt
    have hih_d : |bθ_d - bθ'_d| ≤ |θ - θ'| * ((d : ℝ) + 1) * K :=
      abs_mixtureBellmanB_sub_le θ θ' hθ0 hθ1 hθ'0 hθ'1 hs2' hsn' hd1 (Nat.lt_succ_of_lt hds)
    have hih_d1 : |bθ_d1 - bθ'_d1| ≤ |θ - θ'| * (((d + 1 : ℕ) : ℝ) + 1) * K :=
      abs_mixtureBellmanB_sub_le θ θ' hθ0 hθ1 hθ'0 hθ'1 hs2' hsn' (by omega)
        (Nat.succ_lt_succ hds)
    have hih_1 : |bθ_1 - bθ'_1| ≤ |θ - θ'| * (((1 : ℕ) : ℝ) + 1) * K :=
      abs_mixtureBellmanB_sub_le θ θ' hθ0 hθ1 hθ'0 hθ'1 hs2' hsn' le_rfl (by omega)
    have hK_nonneg : 0 ≤ K := sensitivityFactor_nonneg hs2'
    have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hqθ_nonneg : 0 ≤ qθ := Qθ.kernel_nonneg hs2 hlt hd1 hds
    have hqθ_le_one : qθ ≤ 1 := Qθ.kernel_le_one hs2 hlt hd1 hds
    have hqθ_le : qθ ≤ ((d : ℝ) + 1) / (2 * ((s : ℝ) - 1)) :=
      mixtureForecast_kernel_le θ hθ0 hθ1 hs2 hd1
    have hq_diff : |qθ - qθ'| ≤ |θ - θ'| * (d : ℝ) / (2 * ((s : ℝ) - 1)) :=
      abs_mixtureForecast_kernel_sub_le θ θ' hθ0 hθ1 hθ'0 hθ'1 hs2 hd1
    have hFθ'_span : |Fθ' - bθ'_d| ≤ 1 := by
      have hb_lo : 0 ≤ bθ'_d :=
        mixtureBellmanB_nonneg θ' hθ'0 hθ'1 hs2' hsn' hd1 (Nat.lt_succ_of_lt hds)
      have hb_hi : bθ'_d ≤ 1 :=
        mixtureBellmanB_le_one θ' hθ'0 hθ'1 hs2' hsn' hd1 (Nat.lt_succ_of_lt hds)
      have hb1_lo : 0 ≤ bθ'_d1 :=
        mixtureBellmanB_nonneg θ' hθ'0 hθ'1 hs2' hsn' (by omega) (Nat.succ_lt_succ hds)
      have hb1_hi : bθ'_d1 ≤ 1 :=
        mixtureBellmanB_le_one θ' hθ'0 hθ'1 hs2' hsn' (by omega) (Nat.succ_lt_succ hds)
      have h1_lo : 0 ≤ bθ'_1 :=
        mixtureBellmanB_nonneg θ' hθ'0 hθ'1 hs2' hsn' le_rfl (by omega)
      have hF_lo : 0 ≤ Fθ' := le_trans hb1_lo (le_max_left _ _)
      have hF_hi : Fθ' ≤ 1 := max_le hb1_hi (by linarith)
      rw [abs_le]
      constructor <;> linarith
    have hF_diff : |Fθ - Fθ'| ≤ |θ - θ'| * ((d : ℝ) + 2) * K := by
      have hmax := abs_max_sub_max_le bθ_d1 (1 - bθ_1) bθ'_d1 (1 - bθ'_1)
      have h1_eq : |(1 - bθ_1) - (1 - bθ'_1)| = |bθ_1 - bθ'_1| := by
        rw [← abs_neg]
        congr 1
        ring
      rw [h1_eq] at hmax
      have hd1_bound : |bθ_d1 - bθ'_d1| ≤ |θ - θ'| * ((d : ℝ) + 2) * K := by
        push_cast at hih_d1
        linarith
      have h1_bound : |bθ_1 - bθ'_1| ≤ |θ - θ'| * ((d : ℝ) + 2) * K := by
        push_cast at hih_1
        have : |θ - θ'| * (1 + 1) * K ≤ |θ - θ'| * ((d : ℝ) + 2) * K :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)) hK_nonneg
        linarith
      exact le_trans hmax (max_le hd1_bound h1_bound)
    have hdecomp :
        ((1 - qθ) * bθ_d + qθ * Fθ) - ((1 - qθ') * bθ'_d + qθ' * Fθ') =
          (1 - qθ) * (bθ_d - bθ'_d) + (qθ - qθ') * (Fθ' - bθ'_d) + qθ * (Fθ - Fθ') := by
      ring
    rw [hdecomp]
    have htri1 :
        |(1 - qθ) * (bθ_d - bθ'_d) + (qθ - qθ') * (Fθ' - bθ'_d) + qθ * (Fθ - Fθ')| ≤
          |(1 - qθ) * (bθ_d - bθ'_d)| + |(qθ - qθ') * (Fθ' - bθ'_d)| +
            |qθ * (Fθ - Fθ')| := by
      refine le_trans (abs_add_le _ _) ?_
      linarith [abs_add_le ((1 - qθ) * (bθ_d - bθ'_d)) ((qθ - qθ') * (Fθ' - bθ'_d))]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - qθ),
      abs_of_nonneg hqθ_nonneg] at htri1
    have hterm1 : (1 - qθ) * |bθ_d - bθ'_d| ≤ (1 - qθ) * (|θ - θ'| * ((d : ℝ) + 1) * K) :=
      mul_le_mul_of_nonneg_left hih_d (by linarith)
    have hterm2 : |qθ - qθ'| * |Fθ' - bθ'_d| ≤ |θ - θ'| * (d : ℝ) / (2 * ((s : ℝ) - 1)) := by
      have : |qθ - qθ'| * |Fθ' - bθ'_d| ≤ |qθ - qθ'| * 1 :=
        mul_le_mul_of_nonneg_left hFθ'_span (abs_nonneg _)
      linarith
    have hterm3 : qθ * |Fθ - Fθ'| ≤ qθ * (|θ - θ'| * ((d : ℝ) + 2) * K) :=
      mul_le_mul_of_nonneg_left hF_diff hqθ_nonneg
    have hsum1 :
        (1 - qθ) * (|θ - θ'| * ((d : ℝ) + 1) * K) +
          |θ - θ'| * (d : ℝ) / (2 * ((s : ℝ) - 1)) +
          qθ * (|θ - θ'| * ((d : ℝ) + 2) * K) =
        |θ - θ'| * (((d : ℝ) + 1) * K + qθ * K + (d : ℝ) / (2 * ((s : ℝ) - 1))) := by ring
    have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
    have hd_div_le :
        (d : ℝ) / (2 * ((s : ℝ) - 1)) ≤ ((d : ℝ) + 1) / (2 * ((s : ℝ) - 1)) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hqK_le : qθ * K ≤ (((d : ℝ) + 1) / (2 * ((s : ℝ) - 1))) * K :=
      mul_le_mul_of_nonneg_right hqθ_le hK_nonneg
    have hstep := sensitivityFactor_step hlt
    have hbracket :
        ((d : ℝ) + 1) * K + qθ * K + (d : ℝ) / (2 * ((s : ℝ) - 1)) ≤
          ((d : ℝ) + 1) * sensitivityFactor s n := by
      calc
        ((d : ℝ) + 1) * K + qθ * K + (d : ℝ) / (2 * ((s : ℝ) - 1))
            ≤ ((d : ℝ) + 1) * K + (((d : ℝ) + 1) / (2 * ((s : ℝ) - 1))) * K +
                ((d : ℝ) + 1) / (2 * ((s : ℝ) - 1)) := by linarith
        _ = ((d : ℝ) + 1) *
              ((1 + 1 / (2 * ((s : ℝ) - 1))) * K + 1 / (2 * ((s : ℝ) - 1))) := by ring
        _ = ((d : ℝ) + 1) * sensitivityFactor s n := by rw [hstep]
    have hfinal :
        |θ - θ'| * (((d : ℝ) + 1) * K + qθ * K + (d : ℝ) / (2 * ((s : ℝ) - 1))) ≤
          |θ - θ'| * ((d : ℝ) + 1) * sensitivityFactor s n := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hbracket (abs_nonneg _)
    linarith
termination_by n - s

/-- True advantage `\Delta_t(d; \theta) = 1 - b_{t+1}^\theta(d + 1) - b_{t+1}^\theta(1)` of
accepting over rejecting a feasible arrival attached to an unmatched parent of degree `d` at
step `t`. -/
noncomputable def acceptAdvantage (n : ℕ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (t d : ℕ) : ℝ :=
  1 - mixtureBellmanB n θ hθ0 hθ1 (t + 1) (d + 1) - mixtureBellmanB n θ hθ0 hθ1 (t + 1) 1

/-- Unfolding lemma for `acceptAdvantage`. -/
theorem acceptAdvantage_def (n : ℕ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (t d : ℕ) :
    acceptAdvantage n θ hθ0 hθ1 t d =
      1 - mixtureBellmanB n θ hθ0 hθ1 (t + 1) (d + 1) -
        mixtureBellmanB n θ hθ0 hθ1 (t + 1) 1 := by
  unfold acceptAdvantage; rfl

/-- One-step local suboptimality loss
`\max\{0, \Delta_t(d; \theta)\} - \mathbf{1}_{\{\Delta_t(d; \theta') \ge 0\}} \Delta_t(d; \theta)`
incurred at an unmatched parent of degree `d` when acting according to the `θ'`-threshold rule
under true parameter `θ`. -/
noncomputable def localActionLoss (n : ℕ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (θ' : ℝ) (hθ'0 : 0 ≤ θ') (hθ'1 : θ' ≤ 1) (t d : ℕ) : ℝ :=
  max 0 (acceptAdvantage n θ hθ0 hθ1 t d) -
    (if 0 ≤ acceptAdvantage n θ' hθ'0 hθ'1 t d then 1 else 0) *
      acceptAdvantage n θ hθ0 hθ1 t d

/-- Unfolding lemma for `localActionLoss`. -/
theorem localActionLoss_def (n : ℕ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (θ' : ℝ) (hθ'0 : 0 ≤ θ') (hθ'1 : θ' ≤ 1) (t d : ℕ) :
    localActionLoss n θ hθ0 hθ1 θ' hθ'0 hθ'1 t d =
      max 0 (acceptAdvantage n θ hθ0 hθ1 t d) -
        (if 0 ≤ acceptAdvantage n θ' hθ'0 hθ'1 t d then 1 else 0) *
          acceptAdvantage n θ hθ0 hθ1 t d := by
  unfold localActionLoss; rfl

/-- The one-step local action loss `localActionLoss` is always nonnegative. -/
theorem localActionLoss_nonneg (n : ℕ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (θ' : ℝ) (hθ'0 : 0 ≤ θ') (hθ'1 : θ' ≤ 1) (t d : ℕ) :
    0 ≤ localActionLoss n θ hθ0 hθ1 θ' hθ'0 hθ'1 t d := by
  rw [localActionLoss_def]
  split_ifs
  · linarith [le_max_right 0 (acceptAdvantage n θ hθ0 hθ1 t d)]
  · linarith [le_max_left 0 (acceptAdvantage n θ hθ0 hθ1 t d)]

/-- For `2 ≤ t < n` and `1 ≤ d < t`, the one-step local action loss is at most `1`. -/
theorem localActionLoss_le_one {n : ℕ} (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (θ' : ℝ) (hθ'0 : 0 ≤ θ') (hθ'1 : θ' ≤ 1)
    {t d : ℕ} (ht2 : 2 ≤ t) (htn : t < n) (hd1 : 1 ≤ d) (hdt : d < t) :
    localActionLoss n θ hθ0 hθ1 θ' hθ'0 hθ'1 t d ≤ 1 := by
  simp only [localActionLoss_def, acceptAdvantage_def]
  have ht2' : 2 ≤ t + 1 := Nat.le_succ_of_le ht2
  have htn' : t + 1 ≤ n := Nat.succ_le_of_lt htn
  have h1_lo := mixtureBellmanB_nonneg θ hθ0 hθ1 ht2' htn' (by omega) (Nat.succ_lt_succ hdt)
  have h1_hi := mixtureBellmanB_le_one θ hθ0 hθ1 ht2' htn' (by omega) (Nat.succ_lt_succ hdt)
  have h2_lo := mixtureBellmanB_nonneg θ hθ0 hθ1 ht2' htn' le_rfl (by omega)
  have h2_hi := mixtureBellmanB_le_one θ hθ0 hθ1 ht2' htn' le_rfl (by omega)
  split_ifs <;>
    rcases le_total 0
      (1 - mixtureBellmanB n θ hθ0 hθ1 (t + 1) (d + 1) -
        mixtureBellmanB n θ hθ0 hθ1 (t + 1) 1) with hle | hle
  · rw [max_eq_right hle]; linarith
  · rw [max_eq_left hle]; linarith
  · rw [max_eq_right hle]; linarith
  · rw [max_eq_left hle]; linarith

/-- The one-step local action loss is bounded above by the absolute difference
`|\Delta_t(d; \theta) - \Delta_t(d; \theta')|` of the acceptance advantages. -/
theorem localActionLoss_le_abs_acceptAdvantage_sub (n : ℕ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (θ' : ℝ) (hθ'0 : 0 ≤ θ') (hθ'1 : θ' ≤ 1) (t d : ℕ) :
    localActionLoss n θ hθ0 hθ1 θ' hθ'0 hθ'1 t d ≤
      |acceptAdvantage n θ hθ0 hθ1 t d - acceptAdvantage n θ' hθ'0 hθ'1 t d| := by
  rw [localActionLoss_def]
  set Δθ := acceptAdvantage n θ hθ0 hθ1 t d
  set Δθ' := acceptAdvantage n θ' hθ'0 hθ'1 t d
  have habs1 : Δθ - Δθ' ≤ |Δθ - Δθ'| := le_abs_self _
  have habs2 : Δθ' - Δθ ≤ |Δθ - Δθ'| := by rw [abs_sub_comm]; exact le_abs_self _
  have habs0 : 0 ≤ |Δθ - Δθ'| := abs_nonneg _
  split_ifs with hθ' <;> rcases le_total 0 Δθ with hθ | hθ
  · rw [max_eq_right hθ]; linarith
  · rw [max_eq_left hθ]; linarith
  · rw [max_eq_right hθ]; linarith
  · rw [max_eq_left hθ]; linarith

/-- One-step local action-loss bound
`\mathrm{loss}_t(d; \theta, \theta') \le |\theta - \theta'| (d + 4) K_{t+1,n}` for all
`θ, θ' ∈ [0, 1]`, `2 ≤ t < n`, and `1 ≤ d < t`. -/
theorem localActionLoss_le {n : ℕ} (θ θ' : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθ'0 : 0 ≤ θ') (hθ'1 : θ' ≤ 1)
    {t d : ℕ} (ht2 : 2 ≤ t) (htn : t < n) (hd1 : 1 ≤ d) (hdt : d < t) :
    localActionLoss n θ hθ0 hθ1 θ' hθ'0 hθ'1 t d ≤
      |θ - θ'| * ((d : ℝ) + 4) * sensitivityFactor (t + 1) n := by
  refine le_trans (localActionLoss_le_abs_acceptAdvantage_sub n θ hθ0 hθ1 θ' hθ'0 hθ'1 t d) ?_
  simp only [acceptAdvantage_def]
  have hdiff :
      (1 - mixtureBellmanB n θ hθ0 hθ1 (t + 1) (d + 1) -
          mixtureBellmanB n θ hθ0 hθ1 (t + 1) 1) -
        (1 - mixtureBellmanB n θ' hθ'0 hθ'1 (t + 1) (d + 1) -
          mixtureBellmanB n θ' hθ'0 hθ'1 (t + 1) 1) =
      -(mixtureBellmanB n θ hθ0 hθ1 (t + 1) (d + 1) -
          mixtureBellmanB n θ' hθ'0 hθ'1 (t + 1) (d + 1)) +
        -(mixtureBellmanB n θ hθ0 hθ1 (t + 1) 1 -
          mixtureBellmanB n θ' hθ'0 hθ'1 (t + 1) 1) := by ring
  rw [hdiff]
  have htri := abs_add_le
    (-(mixtureBellmanB n θ hθ0 hθ1 (t + 1) (d + 1) -
        mixtureBellmanB n θ' hθ'0 hθ'1 (t + 1) (d + 1)))
    (-(mixtureBellmanB n θ hθ0 hθ1 (t + 1) 1 -
        mixtureBellmanB n θ' hθ'0 hθ'1 (t + 1) 1))
  rw [abs_neg, abs_neg] at htri
  have ht2' : 2 ≤ t + 1 := Nat.le_succ_of_le ht2
  have htn' : t + 1 ≤ n := Nat.succ_le_of_lt htn
  have hb_d1 := abs_mixtureBellmanB_sub_le θ θ' hθ0 hθ1 hθ'0 hθ'1 ht2' htn'
    (by omega : 1 ≤ d + 1) (Nat.succ_lt_succ hdt)
  have hb_1 := abs_mixtureBellmanB_sub_le θ θ' hθ0 hθ1 hθ'0 hθ'1 ht2' htn'
    le_rfl (by omega : 1 < t + 1)
  push_cast at hb_d1 hb_1
  linarith

/-- At any unmatched parent `v ∈ U`, the gap between the optimal one-step true-model Bellman
value under `θ` and the one-step Bellman value achieved by the `θ'`-threshold policy equals
`localActionLoss n θ hθ0 hθ1 θ' hθ'0 hθ'1 t (deg h v)`. -/
theorem max_bellmanValue_sub_thresholdPolicy_eq_localActionLoss {n : ℕ}
    (θ θ' : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθ'0 : 0 ≤ θ') (hθ'1 : θ' ≤ 1)
    {t : ℕ} (ht2 : 2 ≤ t) (h : TreeHistory t) (U : Finset (Fin t))
    {v : Fin t} (hv : v ∈ U) :
    max (1 + bellmanValue (mixtureForecast n θ hθ0 hθ1) (t + 1)
        (extendHistory h v) (acceptUnmatched U v))
      (bellmanValue (mixtureForecast n θ hθ0 hθ1) (t + 1)
        (extendHistory h v) (rejectUnmatched U)) -
    ((thresholdPolicy (mixtureForecast n θ' hθ'0 hθ'1)).acceptProb t h U v *
        (1 + bellmanValue (mixtureForecast n θ hθ0 hθ1) (t + 1)
          (extendHistory h v) (acceptUnmatched U v)) +
      (1 - (thresholdPolicy (mixtureForecast n θ' hθ'0 hθ'1)).acceptProb t h U v) *
        bellmanValue (mixtureForecast n θ hθ0 hθ1) (t + 1)
          (extendHistory h v) (rejectUnmatched U)) =
    localActionLoss n θ hθ0 hθ1 θ' hθ'0 hθ'1 t (deg h v) := by
  rw [thresholdPolicy_acceptProb,
    one_add_bellmanValue_extendHistory_accept_of_mem
      (mixtureForecast n θ hθ0 hθ1) ht2 h U hv,
    bellmanValue_extendHistory_reject_of_mem
      (mixtureForecast n θ hθ0 hθ1) ht2 h U hv]
  simp only [localActionLoss_def, acceptAdvantage_def, mixtureBellmanB_def]
  have hiff :
      bellmanB (mixtureForecast n θ' hθ'0 hθ'1) (t + 1) (deg h v + 1) +
          bellmanB (mixtureForecast n θ' hθ'0 hθ'1) (t + 1) 1 ≤ 1 ↔
        0 ≤ 1 - bellmanB (mixtureForecast n θ' hθ'0 hθ'1) (t + 1) (deg h v + 1) -
          bellmanB (mixtureForecast n θ' hθ'0 hθ'1) (t + 1) 1 := by
    constructor <;> intro hle <;> linarith
  have hite :
      (if bellmanB (mixtureForecast n θ' hθ'0 hθ'1) (t + 1) (deg h v + 1) +
          bellmanB (mixtureForecast n θ' hθ'0 hθ'1) (t + 1) 1 ≤ 1 then (1 : ℝ) else 0) =
      (if 0 ≤ 1 - bellmanB (mixtureForecast n θ' hθ'0 hθ'1) (t + 1) (deg h v + 1) -
          bellmanB (mixtureForecast n θ' hθ'0 hθ'1) (t + 1) 1 then (1 : ℝ) else 0) :=
    ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [hite]
  rcases le_total 0
      (1 - bellmanB (mixtureForecast n θ hθ0 hθ1) (t + 1) (deg h v + 1) -
        bellmanB (mixtureForecast n θ hθ0 hθ1) (t + 1) 1) with hθ | hθ
  · rw [max_eq_left (by linarith), max_eq_right hθ]
    ring
  · rw [max_eq_right (by linarith), max_eq_left hθ]
    ring

end Papers.arxiv_2609_40077

end
