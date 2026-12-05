module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kübra Benli, Cécile Dartyge, Charlotte
   Dombrowsky, Paul Pollack, Lola Thompson, "On the digits of the sum of proper divisors",
   arXiv:2607.18981, https://arxiv.org/abs/2607.18981. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18981.Defs
public import PaperLib.NumberTheory.ArithmeticFunction.ProperDivisors
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Digital Hits in the Last $k(x)$ Digits and Smooth-Part Auxiliaries

Formalization of Section 2 (Lemma 2.1, Theorem 2.2, Lemma 2.3, and Lemma 2.4) of
Benli–Dartyge–Dombrowsky–Pollack–Thompson, *On the digits of the sum of proper divisors*
(`arXiv:2607.18981`), proved under standard Lean axioms:

* `pollack_not_dvd_sigma_bound`: Pollack's uniform bound on $\#\{n \le x : q \nmid \sigma(n)\}$
  (Lemma 2.1).
* `thm_lastk` and `thm_lastk_density_one`: asymptotically $100\%$ of integers $n \le x$ have all
  base-$g$ digits appearing among the last $k(x)$ digits of $s(n)$ for every $g \ge 2$ and
  $k(x) \to \infty$ (Theorem 2.2), together with `erratum_thm_lastk_binary_counterexample`.
* `smoothModulus`, `leastPosMod`, `smoothPart`, `smoothModulus_le_four_pow_sq`, and `lem_n_to_nz`:
  $z$-smooth reduction modulo $M = \prod_{p \le z} p^z$ (Lemma 2.3).
* `lem_digit_count_diff`: $|m - r| < \log\log k(x)$ for all but $o(x)$ integers $n \le x$
  (Lemma 2.4).

The companion module `Papers.arxiv_2607_18981.DigitalHitsFirst` completes Section 2 with
Theorem 2.5 (`thm_firstk`, `thm_firstk_density_one`) and Theorem 1.1 (`thm_firstlastk`,
`thm_firstlastk_joint`).
-/

public section

namespace Papers.arxiv_2607_18981

open Finset Filter
open scoped Topology

/-! ### 0. Shared elementary analytic, density, and counting helpers -/

/-- Decidability of `hasAllDigitsInLastK g k n`. -/
instance instDecidableHasAllDigitsInLastK (g k n : ℕ) :
    Decidable (hasAllDigitsInLastK g k n) :=
  decidable_of_iff (∀ d ∈ Finset.range g, d ∈ lastKDigits g k n)
    (by simp [hasAllDigitsInLastK_iff])

/-- Decidability of `hasAllDigitsInFirstK g k n`. -/
instance instDecidableHasAllDigitsInFirstK (g k n : ℕ) :
    Decidable (hasAllDigitsInFirstK g k n) :=
  decidable_of_iff (∀ d ∈ Finset.range g, d ∈ firstKDigits g k n)
    (by simp [hasAllDigitsInFirstK_iff])

private lemma tendsto_floor_div_self_one :
    Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) / x) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlow : Tendsto (fun x : ℝ ↦ 1 - (1 : ℝ) / x) atTop (𝓝 1) := by
    simpa [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    have hlt : x - 1 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
    rw [show 1 - (1 : ℝ) / x = (x - 1) / x by field_simp [hx.ne']]
    exact div_le_div_of_nonneg_right hlt.le hx.le
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    exact (div_le_one hx).mpr (Nat.floor_le hx.le)

private lemma tendsto_filter_density_one_of_not_zero {P : ℝ → ℕ → Prop}
    [∀ x, DecidablePred (P x)] [∀ x, DecidablePred (fun n ↦ ¬ P x n)]
    (h0 : Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ P x n)).card : ℝ) / x) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ P x n)).card : ℝ) / x) atTop (𝓝 1) := by
  have hsub := tendsto_floor_div_self_one.sub h0
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x _
  have hadd : ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ P x n)).card +
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ P x n)).card = ⌊x⌋₊ := by
    simpa [Nat.card_Icc] using
      Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 ⌊x⌋₊) (P x)
  have hcast : (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ P x n)).card : ℝ) =
      (⌊x⌋₊ : ℝ) - (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ P x n)).card : ℝ) := by
    have : (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ P x n)).card : ℝ) +
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ P x n)).card : ℝ) = (⌊x⌋₊ : ℝ) := by
      exact_mod_cast hadd
    linarith
  rw [hcast, sub_div]

private lemma tendsto_filter_card_div_zero_of_imp_or {P Q R : ℝ → ℕ → Prop}
    [∀ x, DecidablePred (P x)] [∀ x, DecidablePred (Q x)] [∀ x, DecidablePred (R x)]
    (himp : ∀ᶠ x in atTop, ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, P x n → Q x n ∨ R x n)
    (hQ : Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (Q x)).card : ℝ) / x) atTop (𝓝 0))
    (hR : Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (R x)).card : ℝ) / x) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (P x)).card : ℝ) / x) atTop (𝓝 0) := by
  have hsum : Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (Q x)).card : ℝ) / x +
        (((Finset.Icc 1 ⌊x⌋₊).filter (R x)).card : ℝ) / x) atTop (𝓝 0) := by
    simpa [add_zero] using hQ.add hR
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    positivity
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), himp] with x hx himpx
    have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (P x) ⊆
        (Finset.Icc 1 ⌊x⌋₊).filter (Q x) ∪ (Finset.Icc 1 ⌊x⌋₊).filter (R x) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hP⟩
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases himpx n hnI hP with hq | hr
      · exact Or.inl ⟨hnI, hq⟩
      · exact Or.inr ⟨hnI, hr⟩
    have hcard : (((Finset.Icc 1 ⌊x⌋₊).filter (P x)).card : ℝ) ≤
        (((Finset.Icc 1 ⌊x⌋₊).filter (Q x)).card : ℝ) +
          (((Finset.Icc 1 ⌊x⌋₊).filter (R x)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [← add_div]
    exact div_le_div_of_nonneg_right hcard hx.le

private lemma tendsto_nat_floor_atTop {f : ℝ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun x : ℝ ↦ ⌊f x⌋₊) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨x₀, hx₀⟩ := Filter.tendsto_atTop_atTop.mp hf (b : ℝ)
  exact ⟨x₀, fun x hx ↦ Nat.le_floor (hx₀ x hx)⟩

private lemma tendsto_rpow_pos_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun u : ℝ ↦ u ^ α) atTop atTop := by
  have hexp : Tendsto (fun u : ℝ ↦ Real.exp (α * Real.log u)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop hα Real.tendsto_log_atTop)
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
  rw [Real.rpow_def_of_pos hu, mul_comm]

private lemma tendsto_mul_log_sub_atBot {A c : ℝ} (hA : 0 < A) (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ A * Real.log t - c * t) atTop atBot := by
  set ε : ℝ := c / (2 * A)
  have hε : 0 < ε := by positivity
  have hlin : Tendsto (fun t : ℝ ↦ -(c / 2) * t - A * (1 + Real.log ε)) atTop atBot :=
    (Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -(c / 2) < 0) tendsto_id).atBot_add
      tendsto_const_nhds
  refine Filter.tendsto_atBot_mono' atTop ?_ hlin
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  have hlog : Real.log t ≤ ε * t - 1 - Real.log ε := by
    have h1 := Real.log_le_sub_one_of_pos (mul_pos hε ht)
    rw [Real.log_mul hε.ne' ht.ne'] at h1
    linarith
  have hmul : A * Real.log t ≤ A * (ε * t - 1 - Real.log ε) :=
    mul_le_mul_of_nonneg_left hlog hA.le
  have hAε : A * ε = c / 2 := by
    dsimp only [ε]
    field_simp [hA.ne']
  nlinarith

private lemma tendsto_log_div_self_zero :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-Real.log x / 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)
        Real.tendsto_log_atTop).congr fun x ↦ by ring)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (Real.log_nonneg hx) (by linarith)
  · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    have hlog_pos : 0 < Real.log x := Real.log_pos hx
    have hx_pos : 0 < x := by linarith
    have h2 : Real.log x ≤ Real.exp (Real.log x / 2) := by
      have hsq : Real.log (Real.log x) ≤ Real.log x / 2 := by
        have hlt := Real.log_le_sub_one_of_pos (show 0 < Real.log x / 2 by linarith)
        rw [Real.log_div hlog_pos.ne' (by norm_num)] at hlt
        have hlog2 : Real.log 2 < 1 := by
          have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          calc Real.log (2 : ℝ) < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) he
            _ = 1 := Real.log_exp 1
        linarith
      calc Real.log x = Real.exp (Real.log (Real.log x)) := (Real.exp_log hlog_pos).symm
        _ ≤ Real.exp (Real.log x / 2) := Real.exp_le_exp.mpr hsq
    calc Real.log x / x
        ≤ Real.exp (Real.log x / 2) / Real.exp (Real.log x) := by
          rw [Real.exp_log hx_pos]
          exact div_le_div_of_nonneg_right h2 hx_pos.le
      _ = Real.exp (-Real.log x / 2) := by
          rw [← Real.exp_sub]; congr 1; ring

private lemma log_four_lt_two : Real.log (4 : ℝ) < 2 := by
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h4 : (4 : ℝ) < Real.exp 2 := by
    have : (4 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
    rwa [← Real.exp_add, one_add_one_eq_two] at this
  calc Real.log (4 : ℝ) < Real.log (Real.exp 2) := Real.log_lt_log (by norm_num) h4
    _ = 2 := Real.log_exp 2

private lemma card_Icc_mod_eq_le (N M r : ℕ) :
    ((Finset.Icc 1 N).filter (fun n ↦ n % M = r)).card ≤ N / M + 1 := by
  have hmaps : ∀ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n % M = r),
      n / M ∈ Finset.range (N / M + 1) := by
    intro n hn
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2)
  have hinj : Set.InjOn (fun n : ℕ ↦ n / M)
      ((Finset.Icc 1 N).filter (fun n ↦ n % M = r) : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    have hma : a % M = r := (Finset.mem_filter.mp ha).2
    have hmb : b % M = r := (Finset.mem_filter.mp hb).2
    calc a = M * (a / M) + a % M := (Nat.div_add_mod a M).symm
      _ = M * (b / M) + b % M := by rw [hab, hma, hmb]
      _ = b := Nat.div_add_mod b M
  calc ((Finset.Icc 1 N).filter (fun n ↦ n % M = r)).card
      ≤ (Finset.range (N / M + 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = N / M + 1 := Finset.card_range _

private lemma card_Icc_mod_interval_le (N M r : ℕ) (hM : 1 ≤ M) {a b : ℝ} (hab : a ≤ b) :
    (((Finset.Icc 1 N).filter
        (fun n ↦ n % M = r ∧ a ≤ (n : ℝ) ∧ (n : ℝ) < b)).card : ℝ) ≤
      (b - a) / (M : ℝ) + 1 := by
  set S := (Finset.Icc 1 N).filter (fun n ↦ n % M = r ∧ a ≤ (n : ℝ) ∧ (n : ℝ) < b)
  by_cases hS : S.Nonempty
  · set n₀ := S.min' hS
    set n₁ := S.max' hS
    have hn₀_mem : n₀ ∈ S := Finset.min'_mem S hS
    have hn₁_mem : n₁ ∈ S := Finset.max'_mem S hS
    have hmod₀ : n₀ % M = r := (Finset.mem_filter.mp hn₀_mem).2.1
    have hmaps : ∀ n ∈ S, (n - n₀) / M ∈ Finset.range ((n₁ - n₀) / M + 1) := by
      intro n hn
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le
        (Nat.div_le_div_right (Nat.sub_le_sub_right (Finset.le_max' S n hn) n₀))
    have hinj : Set.InjOn (fun n : ℕ ↦ (n - n₀) / M) (S : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hx0 : n₀ ≤ x := Finset.min'_le S x hx
      have hy0 : n₀ ≤ y := Finset.min'_le S y hy
      have hmx : x % M = r := (Finset.mem_filter.mp hx).2.1
      have hmy : y % M = r := (Finset.mem_filter.mp hy).2.1
      have hdx : M ∣ x - n₀ := (Nat.modEq_iff_dvd' hx0).mp (hmod₀.trans hmx.symm)
      have hdy : M ∣ y - n₀ := (Nat.modEq_iff_dvd' hy0).mp (hmod₀.trans hmy.symm)
      have hsub_eq : x - n₀ = y - n₀ := by
        calc x - n₀ = M * ((x - n₀) / M) := (Nat.mul_div_cancel' hdx).symm
          _ = M * ((y - n₀) / M) := by rw [hxy]
          _ = y - n₀ := Nat.mul_div_cancel' hdy
      omega
    have hcard_nat : S.card ≤ (n₁ - n₀) / M + 1 := by
      calc S.card ≤ (Finset.range ((n₁ - n₀) / M + 1)).card :=
            Finset.card_le_card_of_injOn _ hmaps hinj
        _ = (n₁ - n₀) / M + 1 := Finset.card_range _
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hdiv_le : (((n₁ - n₀) / M : ℕ) : ℝ) ≤ (b - a) / (M : ℝ) := by
      rw [le_div_iff₀ hM_pos]
      have hmul : (((n₁ - n₀) / M : ℕ) : ℝ) * (M : ℝ) ≤ ((n₁ - n₀ : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (n₁ - n₀) M
      have hdiff : ((n₁ - n₀ : ℕ) : ℝ) ≤ b - a := by
        rw [Nat.cast_sub (Finset.min'_le S n₁ hn₁_mem)]
        have ha0 : a ≤ (n₀ : ℝ) := (Finset.mem_filter.mp hn₀_mem).2.2.1
        have hb1 : (n₁ : ℝ) < b := (Finset.mem_filter.mp hn₁_mem).2.2.2
        linarith
      exact hmul.trans hdiff
    have hcast : (S.card : ℝ) ≤ (((n₁ - n₀) / M : ℕ) : ℝ) + 1 := by
      exact_mod_cast hcard_nat
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have : 0 ≤ (b - a) / (M : ℝ) := div_nonneg (sub_nonneg.mpr hab) hM_pos.le
    linarith

private lemma sum_Icc_inv_sq_le_inv (a N : ℕ) (ha : 1 ≤ a) :
    ∑ d ∈ Finset.Icc (a + 1) N, (1 / (d : ℝ) ^ 2) ≤ 1 / (a : ℝ) := by
  have hstep : ∀ d ∈ Finset.Icc (a + 1) N,
      (1 / (d : ℝ) ^ 2) ≤ 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) := by
    intro d hd
    have hd2 : 2 ≤ d := by have := (Finset.mem_Icc.mp hd).1; omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    have hdm1 : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      linarith
    have hsub : 1 / ((d : ℝ) - 1) - 1 / (d : ℝ) = 1 / (((d : ℝ) - 1) * (d : ℝ)) := by
      field_simp [hdm1.ne', hd_pos.ne']
      ring
    rw [hsub]
    exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
  have htel : ∑ d ∈ Finset.Icc (a + 1) N,
      (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) ≤ 1 / (a : ℝ) := by
    rcases lt_or_ge N (a + 1) with hN | hN
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      positivity
    · have hexact : ∀ m : ℕ, a + 1 ≤ m →
          ∑ d ∈ Finset.Icc (a + 1) m, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) =
            1 / (a : ℝ) - 1 / (m : ℝ) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => simp
        | succ j hj ihj =>
          rw [Finset.sum_Icc_succ_top (by omega), ihj]
          simp only [Nat.add_sub_cancel]
          ring
      rw [hexact N hN]
      have hpos : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
      linarith
  exact (Finset.sum_le_sum hstep).trans htel

private lemma card_Icc_dvd_le (N d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 N).filter (d ∣ ·)).card ≤ N / d := by
  have hmaps : ∀ n ∈ (Finset.Icc 1 N).filter (d ∣ ·), n / d ∈ Finset.Icc 1 (N / d) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hdn⟩
    rcases Finset.mem_Icc.mp hnI with ⟨hn1, hnN⟩
    rw [Finset.mem_Icc]
    exact ⟨Nat.div_pos (Nat.le_of_dvd hn1 hdn) hd, Nat.div_le_div_right hnN⟩
  have hinj : Set.InjOn (fun n : ℕ ↦ n / d) ((Finset.Icc 1 N).filter (d ∣ ·) : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    calc a = d * (a / d) := (Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2).symm
      _ = d * (b / d) := by rw [hab]
      _ = b := Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2
  calc ((Finset.Icc 1 N).filter (d ∣ ·)).card
      ≤ (Finset.Icc 1 (N / d)).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = N / d := by simp [Nat.card_Icc]

/-! ### 1. Pollack's divisor-sum divisibility bound (Lemma 2.1) -/

/-- Uniform upper bound on the number of integers $1 \le n \le x$ with $q \nmid \sigma_1(n)$
(Lemma 2.1 of Benli–Dartyge–Dombrowsky–Pollack–Thompson, citing Pollack). -/
theorem pollack_not_dvd_sigma_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 1 ≤ q → ∀ (x : ℝ), 3 ≤ x →
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ q ∣ ArithmeticFunction.sigma 1 n)).card : ℝ) ≤
        C * x / (Real.log x) ^ ((q.totient : ℝ)⁻¹) :=
  Nat.exists_card_not_dvd_sigma_le

/-! ### 2. All digits among the last $k(x)$ digits of $s(n)$ (Theorem 2.2) -/

private lemma tendsto_prime_or_one_div_zero :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n = 1 ∨ n.Prime)).card : ℝ) / x) atTop (𝓝 0) := by
  have hrough := Nat.tendsto_card_rough_div_zero Real.tendsto_log_atTop
  have hsum : Tendsto (fun x : ℝ ↦
      Real.log x / x +
        (((Finset.Icc 1 ⌊x⌋₊).filter
          (fun n : ℕ ↦ ∀ p ∈ n.primeFactors, Real.log x < (p : ℝ))).card : ℝ) / x)
      atTop (𝓝 0) := by
    simpa [add_zero] using tendsto_log_div_self_zero.add hrough
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    positivity
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n = 1 ∨ n.Prime) ⊆
        Finset.Icc 1 ⌊Real.log x⌋₊ ∪
          (Finset.Icc 1 ⌊x⌋₊).filter
            (fun n : ℕ ↦ ∀ p ∈ n.primeFactors, Real.log x < (p : ℝ)) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, rfl | hp⟩
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnI, by simp⟩)
      · by_cases hle : (n : ℝ) ≤ Real.log x
        · exact Finset.mem_union_left _
            (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnI).1,
              (Nat.le_floor_iff (Real.log_nonneg hx)).mpr hle⟩)
        · push Not at hle
          refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnI, fun p hpf ↦ ?_⟩)
          rw [hp.primeFactors, Finset.mem_singleton] at hpf
          rwa [hpf]
    have hcard : (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n = 1 ∨ n.Prime)).card : ℝ) ≤
        Real.log x + (((Finset.Icc 1 ⌊x⌋₊).filter
          (fun n : ℕ ↦ ∀ p ∈ n.primeFactors, Real.log x < (p : ℝ))).card : ℝ) := by
      have hnat := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hcast : (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n = 1 ∨ n.Prime)).card : ℝ) ≤
          (⌊Real.log x⌋₊ : ℝ) + (((Finset.Icc 1 ⌊x⌋₊).filter
            (fun n : ℕ ↦ ∀ p ∈ n.primeFactors, Real.log x < (p : ℝ))).card : ℝ) := by
        simpa [Nat.card_Icc] using (Nat.cast_le (α := ℝ)).mpr hnat
      linarith [Nat.floor_le (Real.log_nonneg hx)]
    rw [← add_div]
    exact div_le_div_of_nonneg_right hcard hx_pos.le

private noncomputable def lastKSlowCutoff (k : ℝ → ℕ) (x : ℝ) : ℕ :=
  min (k x) ⌊(Real.log (Real.log (Real.log x))) ^ (1 / 2 : ℝ)⌋₊

private lemma tendsto_lastk_aux {g : ℕ} (hg : 2 ≤ g) {k : ℝ → ℕ} (hk : Tendsto k atTop atTop) :
    Tendsto (lastKSlowCutoff k) atTop atTop ∧
      Tendsto (fun x : ℝ ↦ ((g : ℝ) ^ (2 * lastKSlowCutoff k x)) / x) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦
        (((Finset.Icc 1 ⌊x⌋₊).filter
          (fun n ↦ ¬ g ^ (lastKSlowCutoff k x) ∣ ArithmeticFunction.sigma 1 n)).card : ℝ) / x)
        atTop (𝓝 0) := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hlogg_pos : 0 < Real.log (g : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < g))
  have hll : Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hlll : Tendsto (fun x : ℝ ↦ Real.log (Real.log (Real.log x))) atTop atTop :=
    Real.tendsto_log_atTop.comp hll
  have hsqrt : Tendsto (fun x : ℝ ↦ (Real.log (Real.log (Real.log x))) ^ (1 / 2 : ℝ))
      atTop atTop :=
    (tendsto_rpow_pos_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlll
  have hfloor : Tendsto (fun x : ℝ ↦ ⌊(Real.log (Real.log (Real.log x))) ^ (1 / 2 : ℝ)⌋₊)
      atTop atTop :=
    tendsto_nat_floor_atTop hsqrt
  have hk₁ : Tendsto (lastKSlowCutoff k) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨x₁, hx₁⟩ := Filter.tendsto_atTop_atTop.mp hk b
    obtain ⟨x₂, hx₂⟩ := Filter.tendsto_atTop_atTop.mp hfloor b
    exact ⟨max x₁ x₂, fun x hx ↦
      le_min (hx₁ x ((le_max_left _ _).trans hx)) (hx₂ x ((le_max_right _ _).trans hx))⟩
  have hpow_zero : Tendsto (fun x : ℝ ↦ ((g : ℝ) ^ (2 * lastKSlowCutoff k x)) / x)
      atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * Real.log x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)
          Real.tendsto_log_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0 ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      positivity
    · have hdom : Tendsto (fun x : ℝ ↦
          (2 * Real.log (g : ℝ)) * Real.log (Real.log x) - (1 / 2 : ℝ) * Real.log x)
          atTop atBot :=
        (tendsto_mul_log_sub_atBot (by positivity) (by norm_num)).comp Real.tendsto_log_atTop
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ),
          hll.eventually (Filter.eventually_gt_atTop (0 : ℝ)),
          hlll.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
          hdom.eventually (Filter.eventually_le_atBot (0 : ℝ))] with x hx hll_pos hllx hdomx
      have hx_pos : 0 < x := by linarith
      have hpow_le : (g : ℝ) ^ (2 * lastKSlowCutoff k x) ≤ Real.exp ((1 / 2 : ℝ) * Real.log x) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hg_pos]
        refine Real.exp_le_exp.mpr ?_
        have hk₁_le : (lastKSlowCutoff k x : ℝ) ≤
            (Real.log (Real.log (Real.log x))) ^ (1 / 2 : ℝ) := by
          have h1 : lastKSlowCutoff k x ≤
              ⌊(Real.log (Real.log (Real.log x))) ^ (1 / 2 : ℝ)⌋₊ := min_le_right _ _
          exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
        have hsqrt_le : (Real.log (Real.log (Real.log x))) ^ (1 / 2 : ℝ) ≤
            Real.log (Real.log (Real.log x)) := by
          calc (Real.log (Real.log (Real.log x))) ^ (1 / 2 : ℝ)
              ≤ (Real.log (Real.log (Real.log x))) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hllx (by norm_num)
            _ = Real.log (Real.log (Real.log x)) := Real.rpow_one _
        have hlll_le : Real.log (Real.log (Real.log x)) ≤ Real.log (Real.log x) :=
          (Real.log_le_sub_one_of_pos hll_pos).trans (by linarith)
        push_cast
        have hle1 : (lastKSlowCutoff k x : ℝ) ≤ Real.log (Real.log x) :=
          hk₁_le.trans (hsqrt_le.trans hlll_le)
        nlinarith
      calc ((g : ℝ) ^ (2 * lastKSlowCutoff k x)) / x
          ≤ Real.exp ((1 / 2 : ℝ) * Real.log x) / Real.exp (Real.log x) := by
            rw [Real.exp_log hx_pos]
            exact div_le_div_of_nonneg_right hpow_le hx_pos.le
        _ = Real.exp (-(1 / 2 : ℝ) * Real.log x) := by
            rw [← Real.exp_sub]; congr 1; ring
  have hsig_zero : Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ ¬ g ^ (lastKSlowCutoff k x) ∣ ArithmeticFunction.sigma 1 n)).card : ℝ) / x)
      atTop (𝓝 0) := by
    obtain ⟨C, hC_pos, hPoll⟩ := pollack_not_dvd_sigma_bound
    have hratio : Tendsto (fun x : ℝ ↦
        Real.log (Real.log x) / ((g : ℝ) ^ (lastKSlowCutoff k x))) atTop atTop := by
      have hexp_top : Tendsto (fun x : ℝ ↦
          Real.exp (Real.log (Real.log (Real.log x)) -
            Real.log (g : ℝ) * (Real.log (Real.log (Real.log x))) ^ (1 / 2 : ℝ)))
          atTop atTop := by
        refine Real.tendsto_exp_atTop.comp ?_
        have hr12 := tendsto_rpow_pos_atTop (by norm_num : (0 : ℝ) < 1 / 2)
        have hprod : Tendsto (fun u : ℝ ↦ u ^ (1 / 2 : ℝ) * (u ^ (1 / 2 : ℝ) - Real.log (g : ℝ)))
            atTop atTop :=
          Filter.Tendsto.atTop_mul_atTop₀ hr12 (hr12.atTop_add tendsto_const_nhds)
        refine (hprod.comp hlll).congr' ?_
        filter_upwards [hlll.eventually (Filter.eventually_ge_atTop (0 : ℝ))] with x hx
        dsimp only [Function.comp_apply]
        have hsq : (Real.log (Real.log (Real.log x))) ^ (1 / 2 : ℝ) *
            (Real.log (Real.log (Real.log x))) ^ (1 / 2 : ℝ) =
            Real.log (Real.log (Real.log x)) := by
          rw [← Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num)]
          norm_num
        linarith
      refine Filter.tendsto_atTop_mono' atTop ?_ hexp_top
      filter_upwards [hll.eventually (Filter.eventually_gt_atTop (0 : ℝ)),
          hlll.eventually (Filter.eventually_ge_atTop (0 : ℝ))] with x hll_pos hlll_nn
      have hk₁_le : (lastKSlowCutoff k x : ℝ) ≤
          (Real.log (Real.log (Real.log x))) ^ (1 / 2 : ℝ) :=
        (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
      have hgk_le : (g : ℝ) ^ (lastKSlowCutoff k x) ≤
          Real.exp (Real.log (g : ℝ) * (Real.log (Real.log (Real.log x))) ^ (1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hg_pos]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk₁_le hlogg_pos.le)
      calc Real.exp (Real.log (Real.log (Real.log x)) -
              Real.log (g : ℝ) * (Real.log (Real.log (Real.log x))) ^ (1 / 2 : ℝ))
          = Real.log (Real.log x) /
              Real.exp (Real.log (g : ℝ) * (Real.log (Real.log (Real.log x))) ^ (1 / 2 : ℝ)) := by
            rw [Real.exp_sub, Real.exp_log hll_pos]
        _ ≤ Real.log (Real.log x) / ((g : ℝ) ^ (lastKSlowCutoff k x)) :=
            div_le_div_of_nonneg_left hll_pos.le (pow_pos hg_pos _) hgk_le
    have hub : Tendsto (fun x : ℝ ↦
        C / Real.exp (Real.log (Real.log x) / ((g : ℝ) ^ (lastKSlowCutoff k x)))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_exp_atTop.comp hratio)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      positivity
    · filter_upwards [Filter.eventually_ge_atTop (3 : ℝ),
          Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with x hx3 hlog1
      have hx_pos : 0 < x := by linarith
      have hlog_pos : 0 < Real.log x := by linarith
      have hq1 : 1 ≤ g ^ (lastKSlowCutoff k x) := Nat.one_le_pow _ _ (by omega)
      have hbound := hPoll (g ^ (lastKSlowCutoff k x)) hq1 x hx3
      have htot_le : ((g ^ (lastKSlowCutoff k x)).totient : ℝ) ≤
          (g : ℝ) ^ (lastKSlowCutoff k x) := by
        exact_mod_cast Nat.totient_le (g ^ (lastKSlowCutoff k x))
      have htot_pos : (0 : ℝ) < ((g ^ (lastKSlowCutoff k x)).totient : ℝ) :=
        Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
      have hinv_le : ((g : ℝ) ^ (lastKSlowCutoff k x))⁻¹ ≤
          ((g ^ (lastKSlowCutoff k x)).totient : ℝ)⁻¹ :=
        inv_anti₀ htot_pos htot_le
      have hrpow_ge : Real.exp (Real.log (Real.log x) / ((g : ℝ) ^ (lastKSlowCutoff k x))) ≤
          (Real.log x) ^ (((g ^ (lastKSlowCutoff k x)).totient : ℝ)⁻¹) := by
        rw [Real.rpow_def_of_pos hlog_pos]
        refine Real.exp_le_exp.mpr ?_
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hinv_le (Real.log_nonneg hlog1)
      have hrpow_pos : 0 < (Real.log x) ^ (((g ^ (lastKSlowCutoff k x)).totient : ℝ)⁻¹) :=
        Real.rpow_pos_of_pos hlog_pos _
      calc (((Finset.Icc 1 ⌊x⌋₊).filter
              (fun n ↦ ¬ g ^ (lastKSlowCutoff k x) ∣ ArithmeticFunction.sigma 1 n)).card : ℝ) / x
          ≤ (C * x / (Real.log x) ^ (((g ^ (lastKSlowCutoff k x)).totient : ℝ)⁻¹)) / x :=
            div_le_div_of_nonneg_right hbound hx_pos.le
        _ = C / (Real.log x) ^ (((g ^ (lastKSlowCutoff k x)).totient : ℝ)⁻¹) := by
            field_simp [hx_pos.ne', hrpow_pos.ne']
        _ ≤ C / Real.exp (Real.log (Real.log x) / ((g : ℝ) ^ (lastKSlowCutoff k x))) :=
            div_le_div_of_nonneg_left hC_pos.le (Real.exp_pos _) hrpow_ge
  exact ⟨hk₁, hpow_zero, hsig_zero⟩

/-- Theorem 2.2 (zero-density exception form): for every base $g \ge 2$ and every function
$k(x) \to \infty$, the proportion of integers $1 \le n \le x$ for which $s(n)$ fails to contain all
base-$g$ digits among its last $k(x)$ digits tends to $0$ as $x \to \infty$. -/
theorem thm_lastk {g : ℕ} (hg : 2 ≤ g) {k : ℝ → ℕ} (hk : Tendsto k atTop atTop) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ ¬ hasAllDigitsInLastK g (k x) (Nat.sumProperDivisors n))).card : ℝ) / x)
      atTop (𝓝 0) := by
  obtain ⟨hk₁, hpow_zero, hsig_zero⟩ := tendsto_lastk_aux hg hk
  have hsmall_zero : Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ Nat.sumProperDivisors n < g ^ (lastKSlowCutoff k x))).card : ℝ) / x)
      atTop (𝓝 0) := by
    refine tendsto_filter_card_div_zero_of_imp_or
      (Q := fun _ n ↦ n = 1 ∨ n.Prime)
      (R := fun x n ↦ n ≤ g ^ (2 * lastKSlowCutoff k x)) ?_ tendsto_prime_or_one_div_zero ?_
    · refine Filter.Eventually.of_forall fun x n hn hsn ↦ ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      by_cases h1 : n = 1 ∨ n.Prime
      · exact Or.inl h1
      · right
        push Not at h1
        have hsq := Nat.real_sqrt_le_sumProperDivisors_of_not_prime (by omega) h1.2
        have hlt : Real.sqrt (n : ℝ) < (g : ℝ) ^ (lastKSlowCutoff k x) :=
          lt_of_le_of_lt hsq (by exact_mod_cast hsn)
        have hn_le : (n : ℝ) ≤ ((g : ℝ) ^ (lastKSlowCutoff k x)) ^ 2 := by
          have := mul_le_mul hlt.le hlt.le (Real.sqrt_nonneg _) (by positivity)
          rwa [Real.mul_self_sqrt (Nat.cast_nonneg n), ← sq] at this
        have hn_le' : (n : ℝ) ≤ ((g ^ (2 * lastKSlowCutoff k x) : ℕ) : ℝ) := by
          simpa [pow_mul', sq] using hn_le
        exact_mod_cast hn_le'
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_zero ?_ ?_
      · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx; positivity
      · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
        have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n ≤ g ^ (2 * lastKSlowCutoff k x)) ⊆
            Finset.Icc 1 (g ^ (2 * lastKSlowCutoff k x)) := fun n hn ↦
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1,
            (Finset.mem_filter.mp hn).2⟩
        have hcard : (((Finset.Icc 1 ⌊x⌋₊).filter
            (fun n ↦ n ≤ g ^ (2 * lastKSlowCutoff k x))).card : ℝ) ≤
            (g : ℝ) ^ (2 * lastKSlowCutoff k x) := by
          simpa [Nat.card_Icc] using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)
        exact div_le_div_of_nonneg_right hcard hx.le
  have hmain_zero : Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        g ^ (lastKSlowCutoff k x) ≤ Nat.sumProperDivisors n ∧
          g ^ (lastKSlowCutoff k x) ∣ ArithmeticFunction.sigma 1 n ∧
          ¬ hasAllDigitsInLastK g (lastKSlowCutoff k x) (Nat.sumProperDivisors n))).card : ℝ) / x)
      atTop (𝓝 0) := by
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
    have hratio_lt1 : ((g - 1 : ℕ) : ℝ) / (g : ℝ) < 1 := by
      rw [div_lt_one hg_pos]
      exact_mod_cast (by omega : g - 1 < g)
    have hterm1 : Tendsto (fun x : ℝ ↦
        (g : ℝ) * (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ (lastKSlowCutoff k x)) atTop (𝓝 0) := by
      have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio_lt1).comp hk₁
      simpa [mul_zero] using (tendsto_const_nhds (x := (g : ℝ))).mul h0
    have hterm2 : Tendsto (fun x : ℝ ↦
        (g : ℝ) * (((g : ℝ) ^ (2 * lastKSlowCutoff k x)) / x)) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_const_nhds (x := (g : ℝ))).mul hpow_zero
    have hub : Tendsto (fun x : ℝ ↦
        (g : ℝ) * (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ (lastKSlowCutoff k x) +
          (g : ℝ) * (((g : ℝ) ^ (2 * lastKSlowCutoff k x)) / x)) atTop (𝓝 0) := by
      simpa [add_zero] using hterm1.add hterm2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_nonneg (Nat.cast_nonneg _) hx.le
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      set M := g ^ (lastKSlowCutoff k x)
      have hM_pos : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
      have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
      let F : ℕ → ℕ → Finset ℕ := fun _ B ↦
        (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n % M = (M - B) % M)
      have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
            M ≤ Nat.sumProperDivisors n ∧ M ∣ ArithmeticFunction.sigma 1 n ∧
              ¬ hasAllDigitsInLastK g (lastKSlowCutoff k x) (Nat.sumProperDivisors n)) ⊆
          (Finset.range g).biUnion fun a ↦
            (suffixDigitsFinset g ((Finset.range g).erase a)
              (lastKSlowCutoff k x)).biUnion (F a) := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnI, hge, hdvd, hmiss⟩
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
        obtain ⟨a, ha_lt, ha_miss⟩ := not_hasAllDigitsInLastK_iff.mp hmiss
        refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr ha_lt, ?_⟩
        set B := Nat.sumProperDivisors n % M
        have hB_mem : B ∈ suffixDigitsFinset g ((Finset.range g).erase a)
            (lastKSlowCutoff k x) := by
          refine mod_pow_mem_suffixDigitsFinset_of_digits_subset hg hge fun d hd ↦ ?_
          rw [Finset.mem_erase, Finset.mem_range]
          exact ⟨ha_miss d (by rwa [lastKDigits_def]),
            Nat.digits_lt_base (by omega) (List.mem_of_mem_take hd)⟩
        refine Finset.mem_biUnion.mpr ⟨B, hB_mem, Finset.mem_filter.mpr ⟨hnI, ?_⟩⟩
        have hsum_mod : (Nat.sumProperDivisors n + n) % M = 0 := by
          rw [Nat.sumProperDivisors_add_self hn1]
          exact Nat.mod_eq_zero_of_dvd hdvd
        have hB_lt : B < M := Nat.mod_lt _ hM_pos
        have hn_lt : n % M < M := Nat.mod_lt _ hM_pos
        have hadd_mod : (B + n % M) % M = 0 := by
          simpa [B, Nat.add_mod] using hsum_mod
        by_cases hB0 : B = 0
        · rw [hB0] at hadd_mod ⊢
          simpa [Nat.mod_eq_of_lt hn_lt] using hadd_mod
        · have hB_pos : 0 < B := Nat.pos_of_ne_zero hB0
          have hsum_eq : B + n % M = M := by
            rcases Nat.dvd_of_mod_eq_zero hadd_mod with ⟨t, ht⟩
            rcases t with _ | _ | t
            · simp at ht; omega
            · simpa using ht
            · exfalso; nlinarith
          have hnmod : n % M = M - B := by omega
          rw [hnmod, Nat.mod_eq_of_lt (by omega)]
      have hcard_le : (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
            M ≤ Nat.sumProperDivisors n ∧ M ∣ ArithmeticFunction.sigma 1 n ∧
              ¬ hasAllDigitsInLastK g (lastKSlowCutoff k x)
                (Nat.sumProperDivisors n))).card : ℝ) ≤
          (g : ℝ) * ((g - 1 : ℕ) : ℝ) ^ (lastKSlowCutoff k x) * (x / (M : ℝ) + 1) := by
        have h1 : ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
              M ≤ Nat.sumProperDivisors n ∧ M ∣ ArithmeticFunction.sigma 1 n ∧
                ¬ hasAllDigitsInLastK g (lastKSlowCutoff k x) (Nat.sumProperDivisors n))).card ≤
            ∑ a ∈ Finset.range g,
              ∑ B ∈ suffixDigitsFinset g ((Finset.range g).erase a) (lastKSlowCutoff k x),
                (F a B).card :=
          (Finset.card_le_card hsub).trans
            (Finset.card_biUnion_le.trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
        have hF_le : ∀ a B, ((F a B).card : ℝ) ≤ x / (M : ℝ) + 1 := fun a B ↦ by
          have hnat := card_Icc_mod_eq_le ⌊x⌋₊ M ((M - B) % M)
          have hdiv : ((⌊x⌋₊ / M : ℕ) : ℝ) ≤ x / (M : ℝ) := by
            rw [le_div_iff₀ hM_rpos]
            exact (by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ M :
              ((⌊x⌋₊ / M : ℕ) : ℝ) * (M : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx.le)
          have hcast : ((F a B).card : ℝ) ≤ ((⌊x⌋₊ / M : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
          linarith
        calc (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
                M ≤ Nat.sumProperDivisors n ∧ M ∣ ArithmeticFunction.sigma 1 n ∧
                  ¬ hasAllDigitsInLastK g (lastKSlowCutoff k x)
                    (Nat.sumProperDivisors n))).card : ℝ)
            ≤ ∑ a ∈ Finset.range g,
                ∑ B ∈ suffixDigitsFinset g ((Finset.range g).erase a) (lastKSlowCutoff k x),
                  ((F a B).card : ℝ) := by exact_mod_cast h1
          _ ≤ ∑ a ∈ Finset.range g,
                ∑ _B ∈ suffixDigitsFinset g ((Finset.range g).erase a) (lastKSlowCutoff k x),
                  (x / (M : ℝ) + 1) :=
              Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun B _ ↦ hF_le a B
          _ = ∑ a ∈ Finset.range g,
                ((g - 1 : ℕ) : ℝ) ^ (lastKSlowCutoff k x) * (x / (M : ℝ) + 1) := by
              refine Finset.sum_congr rfl fun a ha ↦ ?_
              rw [Finset.sum_const, nsmul_eq_mul,
                card_suffixDigitsFinset hg (Finset.erase_subset _ _),
                Finset.card_erase_of_mem ha, Finset.card_range]
              push_cast; rfl
          _ = (g : ℝ) * ((g - 1 : ℕ) : ℝ) ^ (lastKSlowCutoff k x) * (x / (M : ℝ) + 1) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
      have hgm1_le : ((g - 1 : ℕ) : ℝ) ^ (lastKSlowCutoff k x) ≤
          (g : ℝ) ^ (2 * lastKSlowCutoff k x) := by
        calc ((g - 1 : ℕ) : ℝ) ^ (lastKSlowCutoff k x)
            ≤ (g : ℝ) ^ (lastKSlowCutoff k x) :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.sub_le g 1) _
          _ ≤ (g : ℝ) ^ (2 * lastKSlowCutoff k x) :=
              pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ g)) (by omega)
      calc (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
              M ≤ Nat.sumProperDivisors n ∧ M ∣ ArithmeticFunction.sigma 1 n ∧
                ¬ hasAllDigitsInLastK g (lastKSlowCutoff k x)
                  (Nat.sumProperDivisors n))).card : ℝ) / x
          ≤ ((g : ℝ) * ((g - 1 : ℕ) : ℝ) ^ (lastKSlowCutoff k x) * (x / (M : ℝ) + 1)) / x :=
            div_le_div_of_nonneg_right hcard_le hx.le
        _ = (g : ℝ) * (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ (lastKSlowCutoff k x) +
              (g : ℝ) * (((g - 1 : ℕ) : ℝ) ^ (lastKSlowCutoff k x) / x) := by
            have hMcast : (M : ℝ) = (g : ℝ) ^ (lastKSlowCutoff k x) := by exact_mod_cast rfl
            rw [hMcast, div_pow]
            field_simp [hx.ne', pow_ne_zero (lastKSlowCutoff k x) hg_pos.ne']
        _ ≤ (g : ℝ) * (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ (lastKSlowCutoff k x) +
              (g : ℝ) * (((g : ℝ) ^ (2 * lastKSlowCutoff k x)) / x) := by
            gcongr
  refine tendsto_filter_card_div_zero_of_imp_or
    (Q := fun x n ↦ Nat.sumProperDivisors n < g ^ (lastKSlowCutoff k x))
    (R := fun x n ↦ ¬ g ^ (lastKSlowCutoff k x) ∣ ArithmeticFunction.sigma 1 n ∨
      (g ^ (lastKSlowCutoff k x) ≤ Nat.sumProperDivisors n ∧
        g ^ (lastKSlowCutoff k x) ∣ ArithmeticFunction.sigma 1 n ∧
        ¬ hasAllDigitsInLastK g (lastKSlowCutoff k x) (Nat.sumProperDivisors n)))
    ?_ hsmall_zero (tendsto_filter_card_div_zero_of_imp_or
      (Filter.Eventually.of_forall fun _ _ _ h ↦ h) hsig_zero hmain_zero)
  refine Filter.Eventually.of_forall fun x n _ hmiss ↦ ?_
  have hmiss₁ : ¬ hasAllDigitsInLastK g (lastKSlowCutoff k x) (Nat.sumProperDivisors n) :=
    fun h ↦ hmiss (hasAllDigitsInLastK_mono (min_le_left _ _) h)
  by_cases hlt : Nat.sumProperDivisors n < g ^ (lastKSlowCutoff k x)
  · exact Or.inl hlt
  · push Not at hlt
    by_cases hdvd : g ^ (lastKSlowCutoff k x) ∣ ArithmeticFunction.sigma 1 n
    · exact Or.inr (Or.inr ⟨hlt, hdvd, hmiss₁⟩)
    · exact Or.inr (Or.inl hdvd)

/-- Theorem 2.2 (density-one form): for every base $g \ge 2$ and every $k(x) \to \infty$,
asymptotically $100\%$ of integers $n \le x$ have all $g$ base-$g$ digits appearing among the
last $k(x)$ digits of $s(n)$. -/
theorem thm_lastk_density_one {g : ℕ} (hg : 2 ≤ g) {k : ℝ → ℕ} (hk : Tendsto k atTop atTop) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ hasAllDigitsInLastK g (k x) (Nat.sumProperDivisors n))).card : ℝ) / x)
      atTop (𝓝 1) :=
  tendsto_filter_density_one_of_not_zero (thm_lastk hg hk)

/-- Counterexample witnessing that for $g = 2$, missing a digit among the last $k$ binary digits
of $s(n)$ does not reduce solely to $s(n)$ having all binary digits equal to $1$: for $n = 12$,
$s(12) = 16 = (10000)_2$ misses the digit $1$ in its last $4$ binary digits, yet $16$ contains
the digit $0$ and therefore does not lie in $\mathcal{W}_{\{1\}}$. -/
theorem erratum_thm_lastk_binary_counterexample :
    Nat.sumProperDivisors 12 = 16 ∧
      ¬ hasAllDigitsInLastK 2 4 (Nat.sumProperDivisors 12) ∧
      Nat.sumProperDivisors 12 ∉ missingDigitsSet 2 {1} := by
  have hs12 : Nat.sumProperDivisors 12 = 16 := by
    rw [Nat.sumProperDivisors_eq_sum_properDivisors]
    decide
  refine ⟨hs12, ?_, ?_⟩
  · rw [hs12, hasAllDigitsInLastK_iff]
    intro h
    have h1 : 1 ∈ lastKDigits 2 4 16 := h 1 (by norm_num)
    rw [lastKDigits_def] at h1
    revert h1; decide
  · rw [hs12, mem_missingDigitsSet]
    rintro ⟨_, hdig⟩
    have h0 : (0 : ℕ) ∈ ({1} : Finset ℕ) := hdig 0 (by decide)
    revert h0; decide

/-! ### 3. Smooth-part reduction modulo $M = \prod_{p \le z} p^z$ (Lemma 2.3) -/

/-- The modulus $M(z) = \prod_{p \le z} p^z$ used in Section 2 to track the $z$-smooth part of $n$
across arithmetic progressions. -/
def smoothModulus (z : ℕ) : ℕ :=
  ∏ p ∈ Nat.primesLE z, p ^ z

/-- Definitional equation for `smoothModulus`. -/
theorem smoothModulus_def (z : ℕ) :
    smoothModulus z = ∏ p ∈ Nat.primesLE z, p ^ z := by
  rfl

/-- The least positive residue $n' \in (0, M]$ of $n$ modulo $M$. -/
def leastPosMod (M n : ℕ) : ℕ :=
  if n % M = 0 then M else n % M

/-- Definitional equation for `leastPosMod`. -/
theorem leastPosMod_def (M n : ℕ) :
    leastPosMod M n = if n % M = 0 then M else n % M := by
  rfl

/-- The $z$-smooth (friable) part $m_z = \prod_{p \mid m,\, p \le z} p^{\nu_p(m)}$ of $m$. -/
def smoothPart (z m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (· ≤ z), p ^ (m.factorization p)

/-- Definitional equation for `smoothPart`. -/
theorem smoothPart_def (z m : ℕ) :
    smoothPart z m = ∏ p ∈ m.primeFactors.filter (· ≤ z), p ^ (m.factorization p) := by
  rfl

/-- Chebyshev bound on `smoothModulus`: $(M(z) : \mathbb{R}) \le 4^{z^2}$ for all $z$. -/
theorem smoothModulus_le_four_pow_sq (z : ℕ) :
    (smoothModulus z : ℝ) ≤ (4 : ℝ) ^ (z ^ 2) := by
  have heq : smoothModulus z = (primorial z) ^ z := by
    rw [smoothModulus_def, primorial_eq_prod_primesLE, Finset.prod_pow]
  calc (smoothModulus z : ℝ)
      = ((primorial z : ℝ)) ^ z := by exact_mod_cast heq
    _ ≤ ((4 : ℝ) ^ z) ^ z :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_primorial_le_four_pow z) z
    _ = (4 : ℝ) ^ (z ^ 2) := by rw [← pow_mul, sq]

private lemma smoothModulus_pos (z : ℕ) : 1 ≤ smoothModulus z := by
  rw [smoothModulus_def]
  exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp ↦
    pow_ne_zero z (Nat.mem_primesLE.mp hp).2.ne_zero)

private lemma leastPosMod_mem_Icc {M : ℕ} (hM : 1 ≤ M) (n : ℕ) :
    leastPosMod M n ∈ Finset.Icc 1 M := by
  rw [leastPosMod_def, Finset.mem_Icc]
  split_ifs with h0
  · exact ⟨hM, le_rfl⟩
  · exact ⟨Nat.pos_of_ne_zero h0, (Nat.mod_lt n hM).le⟩

private lemma leastPosMod_mod_eq {M : ℕ} (hM : 1 ≤ M) (n : ℕ) :
    leastPosMod M n % M = n % M := by
  rw [leastPosMod_def]
  split_ifs with h0
  · simp [h0]
  · exact Nat.mod_eq_of_lt (Nat.mod_lt n hM)

private lemma smoothPart_pos (z m : ℕ) : 1 ≤ smoothPart z m := by
  rw [smoothPart_def]
  exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp ↦
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero)

private lemma finsupp_finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → ℕ →₀ ℕ) (q : ℕ) :
    (∑ i ∈ s, f i) q = ∑ i ∈ s, f i q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]

private lemma smoothPart_factorization (z m q : ℕ) :
    (smoothPart z m).factorization q = if q ≤ z then m.factorization q else 0 := by
  rw [smoothPart_def]
  have hprod_ne : ∀ p ∈ m.primeFactors.filter (· ≤ z), p ^ (m.factorization p) ≠ 0 :=
    fun p hp ↦ pow_ne_zero _
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
  rw [Nat.factorization_prod hprod_ne, finsupp_finset_sum_apply]
  split_ifs with hqz
  · by_cases hqm : q ∈ m.primeFactors
    · have hmem : q ∈ m.primeFactors.filter (· ≤ z) := Finset.mem_filter.mpr ⟨hqm, hqz⟩
      rw [Finset.sum_eq_single q]
      · rw [(Nat.prime_of_mem_primeFactors hqm).factorization_pow, Finsupp.single_eq_same]
      · intro p hp hpq
        rw [(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).factorization_pow,
          Finsupp.single_eq_of_ne hpq.symm]
      · intro hnot; exact absurd hmem hnot
    · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp
        (by rwa [Nat.support_factorization])]
      intro p hp
      have hpq : p ≠ q := fun heq ↦ hqm (heq ▸ (Finset.mem_filter.mp hp).1)
      rw [(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).factorization_pow,
        Finsupp.single_eq_of_ne hpq.symm]
  · rw [Finset.sum_eq_zero]
    intro p hp
    have hpq : p ≠ q := fun heq ↦ hqz (heq ▸ (Finset.mem_filter.mp hp).2)
    rw [(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).factorization_pow,
      Finsupp.single_eq_of_ne hpq.symm]

private lemma smoothPart_dvd (z : ℕ) {m : ℕ} (hm : 1 ≤ m) : smoothPart z m ∣ m := by
  rw [← Nat.factorization_le_iff_dvd (by have := smoothPart_pos z m; omega) (by omega)]
  intro q
  rw [smoothPart_factorization]
  split_ifs <;> omega

private lemma dvd_smoothPart_iff {z m d : ℕ} (hm : 1 ≤ m) (hd : d ∣ m) :
    d ∣ smoothPart z m ↔ ∀ q ∈ d.primeFactors, q ≤ z := by
  have hd_ne : d ≠ 0 := fun h0 ↦ by subst h0; simp at hd; omega
  have hle_m : d.factorization ≤ m.factorization :=
    (Nat.factorization_le_iff_dvd hd_ne (by omega)).mpr hd
  rw [← Nat.factorization_le_iff_dvd hd_ne (by have := smoothPart_pos z m; omega)]
  constructor
  · intro hle q hqd
    have hne : d.factorization q ≠ 0 :=
      Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
    have hsq := hle q
    rw [smoothPart_factorization] at hsq
    split_ifs at hsq with hqz
    · exact hqz
    · omega
  · intro hall q
    rw [smoothPart_factorization]
    split_ifs with hqz
    · exact hle_m q
    · by_cases hqd : q ∈ d.primeFactors
      · exact absurd (hall q hqd) hqz
      · exact le_of_eq (Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization]))

private lemma prime_pow_z_dvd_smoothModulus {z p : ℕ} (hp : p.Prime) (hpz : p ≤ z) :
    p ^ z ∣ smoothModulus z := by
  rw [smoothModulus_def]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primesLE.mpr ⟨hpz, hp⟩)

private lemma smoothPart_leastPosMod_eq_of_not_pow_dvd {z n : ℕ} (hn : 1 ≤ n)
    (hnpow : ∀ p ∈ Nat.primesLE z, ¬ p ^ z ∣ n) :
    smoothPart z (leastPosMod (smoothModulus z) n) = smoothPart z n := by
  set M := smoothModulus z
  set n' := leastPosMod M n
  have hM1 : 1 ≤ M := smoothModulus_pos z
  have hn'1 : 1 ≤ n' := (Finset.mem_Icc.mp (leastPosMod_mem_Icc hM1 n)).1
  apply Nat.eq_of_factorization_eq (by have := smoothPart_pos z n'; omega)
    (by have := smoothPart_pos z n; omega)
  intro p
  rw [smoothPart_factorization, smoothPart_factorization]
  split_ifs with hpz
  · by_cases hpp : p.Prime
    · have hpz_mem : p ∈ Nat.primesLE z := Nat.mem_primesLE.mpr ⟨hpz, hpp⟩
      have hv_lt : n.factorization p < z := by
        by_contra hge; push Not at hge
        exact hnpow p hpz_mem ((hpp.pow_dvd_iff_le_factorization (by omega)).mpr hge)
      set e := n.factorization p
      have hpe1_dvd_M : p ^ (e + 1) ∣ M :=
        (Nat.pow_dvd_pow p (by omega : e + 1 ≤ z)).trans (prime_pow_z_dvd_smoothModulus hpp hpz)
      have hmod_M : n' ≡ n [MOD M] := leastPosMod_mod_eq hM1 n
      have hmod_pe1 : n' ≡ n [MOD p ^ (e + 1)] := hmod_M.of_dvd hpe1_dvd_M
      have hpe_dvd_n : p ^ e ∣ n := Nat.ordProj_dvd n p
      have hpe_dvd_n' : p ^ e ∣ n' :=
        (Nat.ModEq.dvd_iff hmod_pe1.symm (Nat.pow_dvd_pow p (Nat.le_succ e))).mp hpe_dvd_n
      have hnpe1_n : ¬ p ^ (e + 1) ∣ n := by
        intro hd
        have := (hpp.pow_dvd_iff_le_factorization (by omega)).mp hd
        omega
      have hnpe1_n' : ¬ p ^ (e + 1) ∣ n' := fun hd ↦
        hnpe1_n ((Nat.ModEq.dvd_iff hmod_pe1 (dvd_refl _)).mp hd)
      have hle1 : e ≤ n'.factorization p :=
        (hpp.pow_dvd_iff_le_factorization (by omega)).mp hpe_dvd_n'
      have hlt2 : n'.factorization p < e + 1 := by
        by_contra hge; push Not at hge
        exact hnpe1_n' ((hpp.pow_dvd_iff_le_factorization (by omega)).mpr hge)
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hpp]
  · rfl

private noncomputable def divisorTailSum (z n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d : ℕ ↦ z < d), (d : ℝ)⁻¹

private lemma sumProperDivisors_sub_smoothPart_bounds {z n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (Nat.sumProperDivisors n : ℝ) / (n : ℝ) -
        (Nat.sumProperDivisors (smoothPart z n) : ℝ) / (smoothPart z n : ℝ) ∧
      (Nat.sumProperDivisors n : ℝ) / (n : ℝ) -
        (Nat.sumProperDivisors (smoothPart z n) : ℝ) / (smoothPart z n : ℝ) ≤
        divisorTailSum z n := by
  set nz := smoothPart z n
  have hnz1 : 1 ≤ nz := smoothPart_pos z n
  have hnz_dvd : nz ∣ n := smoothPart_dvd z hn
  rw [divisorTailSum, Nat.sumProperDivisors_div_self_eq_sum_inv hn,
    Nat.sumProperDivisors_div_self_eq_sum_inv hnz1]
  have hsub1 : nz.divisors.filter (1 < ·) ⊆ n.divisors.filter (1 < ·) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hd_nz, hd1⟩
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd_nz).trans hnz_dvd, by omega⟩, hd1⟩
  rw [← Finset.sum_sdiff hsub1, add_sub_cancel_right]
  refine ⟨Finset.sum_nonneg fun d _ ↦ by positivity, ?_⟩
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun d _ _ ↦ by positivity
  intro d hd
  rcases Finset.mem_sdiff.mp hd with ⟨hd_n, hd_not_nz⟩
  rcases Finset.mem_filter.mp hd_n with ⟨hd_div, hd1⟩
  refine Finset.mem_filter.mpr ⟨hd_div, ?_⟩
  have hnot_dvd : ¬ d ∣ nz := fun hdvd ↦
    hd_not_nz (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, hd1⟩)
  have hex : ∃ q ∈ d.primeFactors, ¬ q ≤ z := by
    by_contra hall; push Not at hall
    exact hnot_dvd ((dvd_smoothPart_iff hn (Nat.dvd_of_mem_divisors hd_div)).mpr hall)
  rcases hex with ⟨q, hqd, hqz⟩
  have hqd_le : q ≤ d := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hqd)
  omega

private lemma sum_Icc_sum_divisors_gt_le (x : ℝ) (hx : 0 ≤ x) {z : ℕ} (hz : 1 ≤ z) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, divisorTailSum z n ≤ x / (z : ℝ) := by
  set N := ⌊x⌋₊
  have hN_le : (N : ℝ) ≤ x := Nat.floor_le hx
  have hrew : ∑ n ∈ Finset.Icc 1 N, divisorTailSum z n =
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc (z + 1) N, if d ∣ n then (d : ℝ)⁻¹ else 0 := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    rw [divisorTailSum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    exact ⟨fun ⟨⟨hd, _⟩, hdz⟩ ↦ ⟨⟨by omega, (Nat.le_of_dvd hn1 hd).trans hnN⟩, hd⟩,
      fun ⟨⟨hdz, _⟩, hd⟩ ↦ ⟨⟨hd, by omega⟩, by omega⟩⟩
  rw [hrew, Finset.sum_comm]
  have hterm : ∀ d ∈ Finset.Icc (z + 1) N,
      (∑ n ∈ Finset.Icc 1 N, if d ∣ n then (d : ℝ)⁻¹ else 0) ≤ x * (1 / (d : ℝ) ^ 2) := by
    intro d hd
    have hd1 : 1 ≤ d := by have := (Finset.mem_Icc.mp hd).1; omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hnat := card_Icc_dvd_le N d hd1
    have hdiv : ((N / d : ℕ) : ℝ) ≤ x / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      exact (by exact_mod_cast Nat.div_mul_le_self N d :
        ((N / d : ℕ) : ℝ) * (d : ℝ) ≤ (N : ℝ)).trans hN_le
    calc ((((Finset.Icc 1 N).filter (d ∣ ·)).card : ℝ)) * (d : ℝ)⁻¹
        ≤ ((N / d : ℕ) : ℝ) * (d : ℝ)⁻¹ := by gcongr
      _ ≤ (x / (d : ℝ)) * (d : ℝ)⁻¹ := by gcongr
      _ = x * (1 / (d : ℝ) ^ 2) := by field_simp [hd_pos.ne']
  calc (∑ d ∈ Finset.Icc (z + 1) N, ∑ n ∈ Finset.Icc 1 N, if d ∣ n then (d : ℝ)⁻¹ else 0)
      ≤ ∑ d ∈ Finset.Icc (z + 1) N, x * (1 / (d : ℝ) ^ 2) := Finset.sum_le_sum hterm
    _ = x * ∑ d ∈ Finset.Icc (z + 1) N, (1 / (d : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
    _ ≤ x * (1 / (z : ℝ)) := mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le_inv z N hz) hx
    _ = x / (z : ℝ) := by ring

private lemma inv_prime_le_sumProperDivisors_div_self {m p : ℕ} (hp : p ∈ m.primeFactors) :
    (1 : ℝ) / (p : ℝ) ≤ (Nat.sumProperDivisors m : ℝ) / (m : ℝ) := by
  rcases Nat.mem_primeFactors.mp hp with ⟨hpp, hp_dvd, hm0⟩
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
  rw [Nat.sumProperDivisors_div_self_eq_sum_inv hm1, one_div]
  exact Finset.single_le_sum (f := fun d : ℕ ↦ (d : ℝ)⁻¹) (fun _ _ ↦ by positivity)
    (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hp_dvd, hm0⟩, hpp.one_lt⟩)

private def smoothParamZ (g : ℕ) (k : ℝ → ℕ) (x : ℝ) : ℕ :=
  g ^ (10 * k x)

private def reducedSmoothPart (g : ℕ) (k : ℝ → ℕ) (x : ℝ) (n : ℕ) : ℕ :=
  smoothPart (smoothParamZ g k x) (leastPosMod (smoothModulus (smoothParamZ g k x)) n)

private def isGoodSmoothApprox (g : ℕ) (k : ℝ → ℕ) (x : ℝ) (n : ℕ) : Prop :=
  0 ≤ (Nat.sumProperDivisors n : ℝ) / (n : ℝ) -
        (Nat.sumProperDivisors (reducedSmoothPart g k x n) : ℝ) /
          (reducedSmoothPart g k x n : ℝ) ∧
    (Nat.sumProperDivisors n : ℝ) / (n : ℝ) -
        (Nat.sumProperDivisors (reducedSmoothPart g k x n) : ℝ) /
          (reducedSmoothPart g k x n : ℝ) <
      (smoothParamZ g k x : ℝ) ^ (-(1 / 2 : ℝ)) ∧
    (1 : ℝ) / (k x : ℝ) ≤
      (Nat.sumProperDivisors (reducedSmoothPart g k x n) : ℝ) /
        (reducedSmoothPart g k x n : ℝ)

private lemma lem_n_to_nz_core {g : ℕ} (hg : 2 ≤ g) {k : ℝ → ℕ} (hk : Tendsto k atTop atTop)
    [∀ x, DecidablePred (fun n ↦ ¬ isGoodSmoothApprox g k x n)] :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ isGoodSmoothApprox g k x n)).card : ℝ) / x)
      atTop (𝓝 0) := by
  have hz_top : Tendsto (smoothParamZ g k) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨x₀, hx₀⟩ := Filter.tendsto_atTop_atTop.mp hk b
    refine ⟨x₀, fun x hx ↦ ?_⟩
    have hkx : b ≤ k x := hx₀ x hx
    calc b ≤ 10 * k x := by omega
      _ ≤ 2 ^ (10 * k x) := Nat.le_of_lt Nat.lt_two_pow_self
      _ ≤ g ^ (10 * k x) := Nat.pow_le_pow_left hg _
  have hex1 : Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ ∃ p ∈ Nat.primesLE (smoothParamZ g k x),
          p ^ (smoothParamZ g k x) ∣ n)).card : ℝ) / x) atTop (𝓝 0) := by
    have hub : Tendsto (fun x : ℝ ↦ (4 : ℝ) / (2 : ℝ) ^ (smoothParamZ g k x)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      exact tendsto_const_nhds.div_atTop (hpow.comp hz_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx; positivity
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
          hz_top.eventually (Filter.eventually_ge_atTop 2)] with x hx hzx
      set z := smoothParamZ g k x
      have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ∃ p ∈ Nat.primesLE z, p ^ z ∣ n) ⊆
          (Finset.Icc 2 z).biUnion fun m ↦
            (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ m ^ z ∣ n) := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnI, p, hpz, hdiv⟩
        rcases Nat.mem_primesLE.mp hpz with ⟨hp_le, hpp⟩
        exact Finset.mem_biUnion.mpr
          ⟨p, Finset.mem_Icc.mpr ⟨hpp.two_le, hp_le⟩, Finset.mem_filter.mpr ⟨hnI, hdiv⟩⟩
      have hcard_le : (((Finset.Icc 1 ⌊x⌋₊).filter
            (fun n ↦ ∃ p ∈ Nat.primesLE z, p ^ z ∣ n)).card : ℝ) ≤
          x * ((4 : ℝ) / (2 : ℝ) ^ z) := by
        have h1 : ((Finset.Icc 1 ⌊x⌋₊).filter
              (fun n ↦ ∃ p ∈ Nat.primesLE z, p ^ z ∣ n)).card ≤
            ∑ m ∈ Finset.Icc 2 z, ((Finset.Icc 1 ⌊x⌋₊).filter (m ^ z ∣ ·)).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        have hterm : ∀ m ∈ Finset.Icc 2 z,
            (((Finset.Icc 1 ⌊x⌋₊).filter (m ^ z ∣ ·)).card : ℝ) ≤
              x * ((4 : ℝ) / (2 : ℝ) ^ z) * (1 / (m : ℝ) ^ 2) := by
          intro m hm
          have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
          have hmpow1 : 1 ≤ m ^ z := Nat.one_le_pow _ _ (by omega)
          have hmpow_pos : (0 : ℝ) < ((m ^ z : ℕ) : ℝ) := Nat.cast_pos.mpr hmpow1
          have hnat := card_Icc_dvd_le ⌊x⌋₊ (m ^ z) hmpow1
          have hdiv : ((⌊x⌋₊ / m ^ z : ℕ) : ℝ) ≤ x / ((m : ℝ) ^ z) := by
            have hcast_pow : ((m ^ z : ℕ) : ℝ) = (m : ℝ) ^ z := by push_cast; rfl
            rw [← hcast_pow, le_div_iff₀ hmpow_pos]
            exact (by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ (m ^ z) :
              ((⌊x⌋₊ / m ^ z : ℕ) : ℝ) * ((m ^ z : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans
                (Nat.floor_le hx.le)
          have hm_pow_ge : (2 : ℝ) ^ (z - 2) * (m : ℝ) ^ 2 ≤ (m : ℝ) ^ z := by
            have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
            calc (2 : ℝ) ^ (z - 2) * (m : ℝ) ^ 2
                ≤ (m : ℝ) ^ (z - 2) * (m : ℝ) ^ 2 :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hm_ge2 _)
                    (by positivity)
              _ = (m : ℝ) ^ z := by rw [← pow_add, Nat.sub_add_cancel hzx]
          have h2eq : (2 : ℝ) ^ (z - 2) * 4 = (2 : ℝ) ^ z := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel hzx]
          have hinv : 1 / ((m : ℝ) ^ z) ≤
              ((4 : ℝ) / (2 : ℝ) ^ z) * (1 / (m : ℝ) ^ 2) := by
            have hrhs_eq : ((4 : ℝ) / (2 : ℝ) ^ z) * (1 / (m : ℝ) ^ 2) =
                1 / ((2 : ℝ) ^ (z - 2) * (m : ℝ) ^ 2) := by
              rw [← h2eq]; field_simp
            rw [hrhs_eq]
            exact one_div_le_one_div_of_le (by positivity) hm_pow_ge
          calc (((Finset.Icc 1 ⌊x⌋₊).filter (m ^ z ∣ ·)).card : ℝ)
              ≤ ((⌊x⌋₊ / m ^ z : ℕ) : ℝ) := by exact_mod_cast hnat
            _ ≤ x * (1 / ((m : ℝ) ^ z)) := by rw [← div_eq_mul_one_div]; exact hdiv
            _ ≤ x * (((4 : ℝ) / (2 : ℝ) ^ z) * (1 / (m : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_left hinv hx.le
            _ = x * ((4 : ℝ) / (2 : ℝ) ^ z) * (1 / (m : ℝ) ^ 2) := by ring
        have hsum_sq : ∑ m ∈ Finset.Icc 2 z, (1 / (m : ℝ) ^ 2) ≤ 1 := by
          simpa using sum_Icc_inv_sq_le_inv 1 z le_rfl
        calc (((Finset.Icc 1 ⌊x⌋₊).filter
                (fun n ↦ ∃ p ∈ Nat.primesLE z, p ^ z ∣ n)).card : ℝ)
            ≤ ∑ m ∈ Finset.Icc 2 z,
                (((Finset.Icc 1 ⌊x⌋₊).filter (m ^ z ∣ ·)).card : ℝ) := by exact_mod_cast h1
          _ ≤ ∑ m ∈ Finset.Icc 2 z,
                x * ((4 : ℝ) / (2 : ℝ) ^ z) * (1 / (m : ℝ) ^ 2) :=
              Finset.sum_le_sum hterm
          _ = x * ((4 : ℝ) / (2 : ℝ) ^ z) * ∑ m ∈ Finset.Icc 2 z, (1 / (m : ℝ) ^ 2) := by
              rw [← Finset.mul_sum]
          _ ≤ x * ((4 : ℝ) / (2 : ℝ) ^ z) * 1 :=
              mul_le_mul_of_nonneg_left hsum_sq (by positivity)
          _ = x * ((4 : ℝ) / (2 : ℝ) ^ z) := mul_one _
      calc (((Finset.Icc 1 ⌊x⌋₊).filter
              (fun n ↦ ∃ p ∈ Nat.primesLE z, p ^ z ∣ n)).card : ℝ) / x
          ≤ (x * ((4 : ℝ) / (2 : ℝ) ^ z)) / x := div_le_div_of_nonneg_right hcard_le hx.le
        _ = (4 : ℝ) / (2 : ℝ) ^ z := mul_div_cancel_left₀ _ hx.ne'
  have hex3 : Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n : ℕ ↦ ∀ p ∈ n.primeFactors, ((fun y : ℝ ↦ (k y : ℝ)) x) < (p : ℝ))).card : ℝ) / x)
      atTop (𝓝 0) :=
    Nat.tendsto_card_rough_div_zero (tendsto_natCast_atTop_atTop.comp hk)
  let instTail : ∀ x, DecidablePred (fun n ↦
      (smoothParamZ g k x : ℝ) ^ (-(1 / 2 : ℝ)) ≤ divisorTailSum (smoothParamZ g k x) n) :=
    fun _ _ ↦ Classical.dec _
  let instOr : ∀ x, DecidablePred (fun n ↦
      ((smoothParamZ g k x : ℝ) ^ (-(1 / 2 : ℝ)) ≤ divisorTailSum (smoothParamZ g k x) n) ∨
      ∀ p ∈ n.primeFactors, (k x : ℝ) < (p : ℝ)) :=
    fun _ _ ↦ Classical.dec _
  have hex2 : Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        (smoothParamZ g k x : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          divisorTailSum (smoothParamZ g k x) n)).card : ℝ) / x) atTop (𝓝 0) := by
    have hub : Tendsto (fun x : ℝ ↦ 1 / (smoothParamZ g k x : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_pos_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          (tendsto_natCast_atTop_atTop.comp hz_top))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_nonneg (Nat.cast_nonneg _) hx.le
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
          hz_top.eventually (Filter.eventually_ge_atTop 1)] with x hx hzx
      set z := smoothParamZ g k x
      set S := (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        (z : ℝ) ^ (-(1 / 2 : ℝ)) ≤ divisorTailSum z n)
      have hz_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hzx
      have hmarkov : (S.card : ℝ) * (z : ℝ) ^ (-(1 / 2 : ℝ)) ≤ x / (z : ℝ) := by
        calc (S.card : ℝ) * (z : ℝ) ^ (-(1 / 2 : ℝ))
            = ∑ _n ∈ S, (z : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ n ∈ S, divisorTailSum z n :=
              Finset.sum_le_sum fun n hn ↦ (Finset.mem_filter.mp hn).2
          _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, divisorTailSum z n :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
                Finset.sum_nonneg fun _ _ ↦ by positivity
          _ ≤ x / (z : ℝ) := sum_Icc_sum_divisors_gt_le x hx.le hzx
      have hcard_le : (S.card : ℝ) ≤ x * (1 / (z : ℝ) ^ (1 / 2 : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_right hmarkov
          (Real.rpow_nonneg hz_pos.le (1 / 2 : ℝ))
        have hr1 : (z : ℝ) ^ (-(1 / 2 : ℝ)) * (z : ℝ) ^ (1 / 2 : ℝ) = 1 := by
          rw [← Real.rpow_add hz_pos]; norm_num
        set r := (z : ℝ) ^ (1 / 2 : ℝ)
        have hr_pos : 0 < r := Real.rpow_pos_of_pos hz_pos _
        have hz_split : (z : ℝ) = r * r := by
          dsimp only [r]; rw [← Real.rpow_add hz_pos]; norm_num
        have hr2 : (x / (z : ℝ)) * r = x * (1 / r) := by
          rw [hz_split]; field_simp [hr_pos.ne']
        nlinarith
      calc (S.card : ℝ) / x
          ≤ (x * (1 / (z : ℝ) ^ (1 / 2 : ℝ))) / x := div_le_div_of_nonneg_right hcard_le hx.le
        _ = 1 / (z : ℝ) ^ (1 / 2 : ℝ) := mul_div_cancel_left₀ _ hx.ne'
  refine tendsto_filter_card_div_zero_of_imp_or
    (Q := fun x n ↦ ∃ p ∈ Nat.primesLE (smoothParamZ g k x), p ^ (smoothParamZ g k x) ∣ n)
    (R := fun x n ↦ ((smoothParamZ g k x : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        divisorTailSum (smoothParamZ g k x) n) ∨
      ∀ p ∈ n.primeFactors, (k x : ℝ) < (p : ℝ))
    ?_ hex1 (tendsto_filter_card_div_zero_of_imp_or
      (Filter.Eventually.of_forall fun _ _ _ h ↦ h) hex2 hex3)
  filter_upwards [hk.eventually (Filter.eventually_ge_atTop 1)] with x hkx n hn hfail
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  by_cases hpow : ∃ p ∈ Nat.primesLE (smoothParamZ g k x), p ^ (smoothParamZ g k x) ∣ n
  · exact Or.inl hpow
  · right
    push Not at hpow
    have hnz_eq : reducedSmoothPart g k x n = smoothPart (smoothParamZ g k x) n :=
      smoothPart_leastPosMod_eq_of_not_pow_dvd hn1 hpow
    obtain ⟨hdiff_nn, hdiff_le⟩ :=
      sumProperDivisors_sub_smoothPart_bounds (z := smoothParamZ g k x) hn1
    rw [← hnz_eq] at hdiff_nn hdiff_le
    by_cases htail : (smoothParamZ g k x : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        divisorTailSum (smoothParamZ g k x) n
    · exact Or.inl htail
    · right
      push Not at htail
      have hk_lt : (Nat.sumProperDivisors (reducedSmoothPart g k x n) : ℝ) /
          (reducedSmoothPart g k x n : ℝ) < (1 : ℝ) / (k x : ℝ) := by
        by_contra hge; push Not at hge
        exact hfail ⟨hdiff_nn, hdiff_le.trans_lt htail, hge⟩
      intro p hpn
      have hk_le_z : k x ≤ smoothParamZ g k x := by
        change k x ≤ g ^ (10 * k x)
        calc k x ≤ 10 * k x := by omega
          _ ≤ 2 ^ (10 * k x) := Nat.le_of_lt Nat.lt_two_pow_self
          _ ≤ g ^ (10 * k x) := Nat.pow_le_pow_left hg _
      by_contra hp_le_k; push Not at hp_le_k
      have hp_nat_le_k : p ≤ k x := by exact_mod_cast hp_le_k
      have hp_le_z : p ≤ smoothParamZ g k x := hp_nat_le_k.trans hk_le_z
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpn
      have hp_mem_nz : p ∈ (reducedSmoothPart g k x n).primeFactors := by
        rw [hnz_eq, ← Nat.support_factorization, Finsupp.mem_support_iff,
          smoothPart_factorization, ite_eq_left_iff.mpr fun h ↦ absurd hp_le_z h]
        exact Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
      have hinv_le := inv_prime_le_sumProperDivisors_div_self hp_mem_nz
      have hk_inv_le : (1 : ℝ) / (k x : ℝ) ≤ (1 : ℝ) / (p : ℝ) :=
        one_div_le_one_div_of_le (Nat.cast_pos.mpr hpp.pos) hp_le_k
      linarith

/-- Lemma 2.3: for every base $g \ge 2$ and every $k(x) \to \infty$, letting $z = g^{10 k(x)}$ and
$n_z$ be the $z$-smooth part of the least positive residue of $n$ modulo
$M = \prod_{p \le z} p^z$, all but $o(x)$ integers $1 \le n \le x$ satisfy
$0 \le s(n)/n - s(n_z)/n_z < z^{-1/2}$ and $s(n_z)/n_z \ge 1 / k(x)$. -/
theorem lem_n_to_nz {g : ℕ} (hg : 2 ≤ g) {k : ℝ → ℕ} (hk : Tendsto k atTop atTop) :
    let z : ℝ → ℕ := fun x ↦ g ^ (10 * k x)
    let nz : ℝ → ℕ → ℕ := fun x n ↦ smoothPart (z x) (leastPosMod (smoothModulus (z x)) n)
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        ¬ (0 ≤ (Nat.sumProperDivisors n : ℝ) / (n : ℝ) -
              (Nat.sumProperDivisors (nz x n) : ℝ) / (nz x n : ℝ) ∧
            (Nat.sumProperDivisors n : ℝ) / (n : ℝ) -
              (Nat.sumProperDivisors (nz x n) : ℝ) / (nz x n : ℝ) <
              (z x : ℝ) ^ (-(1 / 2 : ℝ)) ∧
            (1 : ℝ) / (k x : ℝ) ≤
              (Nat.sumProperDivisors (nz x n) : ℝ) / (nz x n : ℝ)))).card : ℝ) / x)
      atTop (𝓝 0) := by
  classical
  refine (lem_n_to_nz_core hg hk).congr fun x ↦ ?_
  congr 3
  ext n
  simp [isGoodSmoothApprox, smoothParamZ, reducedSmoothPart]

/-! ### 4. Digit-count difference $|m - r| < \log\log k(x)$ (Lemma 2.4) -/

private lemma pow_pred_length_digits_le {g m : ℕ} (hg : 2 ≤ g) (hm : 1 ≤ m) :
    g ^ ((Nat.digits g m).length - 1) ≤ m := by
  have hlen_pos : 1 ≤ (Nat.digits g m).length :=
    List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
  by_contra hlt; push Not at hlt
  have := (Nat.digits_length_le_iff (by omega) m).mpr hlt
  omega

private noncomputable def digitDiffThreshold (g : ℕ) (k : ℝ → ℕ) (x : ℝ) : ℝ :=
  (g : ℝ) ^ (Real.log (Real.log (k x : ℝ)) - 2)

/-- Lemma 2.4: for every base $g \ge 2$ and every $k(x) \to \infty$, all but $o(x)$ integers
$1 \le n \le x$ have the base-$g$ digit counts $m$ of $s(n)$ and $r$ of $n$ satisfying
$|m - r| < \log\log k(x)$. -/
theorem lem_digit_count_diff {g : ℕ} (hg : 2 ≤ g) {k : ℝ → ℕ} (hk : Tendsto k atTop atTop) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        Real.log (Real.log (k x : ℝ)) ≤
          |((Nat.digits g (Nat.sumProperDivisors n)).length : ℝ) -
            ((Nat.digits g n).length : ℝ)|)).card : ℝ) / x)
      atTop (𝓝 0) := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hlogg_pos : 0 < Real.log (g : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < g))
  have hllk : Tendsto (fun x : ℝ ↦ Real.log (Real.log (k x : ℝ))) atTop atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp
      (tendsto_natCast_atTop_atTop.comp hk)
  have hM₁_top : Tendsto (digitDiffThreshold g k) atTop atTop := by
    have hexp : Tendsto (fun x : ℝ ↦
        Real.exp (Real.log (g : ℝ) * (Real.log (Real.log (k x : ℝ)) - 2))) atTop atTop :=
      Real.tendsto_exp_atTop.comp
        (Filter.Tendsto.const_mul_atTop hlogg_pos (hllk.atTop_add tendsto_const_nhds))
    refine hexp.congr' ?_
    filter_upwards with x
    exact (Real.rpow_def_of_pos hg_pos _).symm
  have hex1 : Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n = 1)).card : ℝ) / x) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x) atTop (𝓝 0))
      ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx; positivity
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n = 1) ⊆ {1} := fun n hn ↦
        Finset.mem_singleton.mpr (Finset.mem_filter.mp hn).2
      have hcard : (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n = 1)).card : ℝ) ≤ 1 := by
        exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
      exact div_le_div_of_nonneg_right hcard hx.le
  have hex3 : Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n : ℕ ↦ ∀ p ∈ n.primeFactors, digitDiffThreshold g k x < (p : ℝ))).card : ℝ) / x)
      atTop (𝓝 0) :=
    Nat.tendsto_card_rough_div_zero hM₁_top
  let instEx2 : ∀ x, DecidablePred (fun n ↦
      digitDiffThreshold g k x ≤ (Nat.sumProperDivisors n : ℝ) / (n : ℝ)) :=
    fun _ _ ↦ Classical.dec _
  let instOr : ∀ x, DecidablePred (fun n ↦
      digitDiffThreshold g k x ≤ (Nat.sumProperDivisors n : ℝ) / (n : ℝ) ∨
      ∀ p ∈ n.primeFactors, digitDiffThreshold g k x < (p : ℝ)) :=
    fun _ _ ↦ Classical.dec _
  have hex2 : Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ digitDiffThreshold g k x ≤
          (Nat.sumProperDivisors n : ℝ) / (n : ℝ))).card : ℝ) / x)
      atTop (𝓝 0) := by
    have hub : Tendsto (fun x : ℝ ↦ (1 : ℝ) / digitDiffThreshold g k x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hM₁_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_nonneg (Nat.cast_nonneg _) hx.le
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
          hM₁_top.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with x hx hM₁_pos
      set S := (Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ digitDiffThreshold g k x ≤ (Nat.sumProperDivisors n : ℝ) / (n : ℝ))
      have hmarkov : (S.card : ℝ) * digitDiffThreshold g k x ≤ x := by
        calc (S.card : ℝ) * digitDiffThreshold g k x
            = ∑ _n ∈ S, digitDiffThreshold g k x := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ n ∈ S, (Nat.sumProperDivisors n : ℝ) / (n : ℝ) :=
              Finset.sum_le_sum fun n hn ↦ (Finset.mem_filter.mp hn).2
          _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Nat.sumProperDivisors n : ℝ) / (n : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
                by positivity
          _ ≤ x := Nat.sum_Icc_sumProperDivisors_div_le x hx.le
      have hcard_le : (S.card : ℝ) ≤ x / digitDiffThreshold g k x :=
        (le_div_iff₀ hM₁_pos).mpr hmarkov
      calc (S.card : ℝ) / x
          ≤ (x / digitDiffThreshold g k x) / x := div_le_div_of_nonneg_right hcard_le hx.le
        _ = (1 : ℝ) / digitDiffThreshold g k x := by field_simp [hx.ne', hM₁_pos.ne']
  refine tendsto_filter_card_div_zero_of_imp_or
    (Q := fun _ n ↦ n = 1)
    (R := fun x n ↦ digitDiffThreshold g k x ≤ (Nat.sumProperDivisors n : ℝ) / (n : ℝ) ∨
      ∀ p ∈ n.primeFactors, digitDiffThreshold g k x < (p : ℝ))
    ?_ hex1 (tendsto_filter_card_div_zero_of_imp_or
      (Filter.Eventually.of_forall fun _ _ _ h ↦ h) hex2 hex3)
  refine Filter.Eventually.of_forall fun x n hn habs ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  by_cases heq1 : n = 1
  · exact Or.inl heq1
  · right
    have hn2 : 2 ≤ n := by omega
    have hs1 : 1 ≤ Nat.sumProperDivisors n := Nat.sumProperDivisors_pos_of_two_le hn2
    set r := (Nat.digits g n).length
    set m := (Nat.digits g (Nat.sumProperDivisors n)).length
    have hr1 : 1 ≤ r := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
    have hm1 : 1 ≤ m := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
    have hn_lo : (g : ℝ) ^ ((r : ℝ) - 1) ≤ (n : ℝ) := by
      have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1, Nat.cast_one]
      rw [← hcast, Real.rpow_natCast]
      exact_mod_cast pow_pred_length_digits_le hg hn1
    have hn_hi : (n : ℝ) < (g : ℝ) ^ (r : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast (Nat.digits_length_le_iff (by omega) n).mp le_rfl
    have hs_lo : (g : ℝ) ^ ((m : ℝ) - 1) ≤ (Nat.sumProperDivisors n : ℝ) := by
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
      rw [← hcast, Real.rpow_natCast]
      exact_mod_cast pow_pred_length_digits_le hg hs1
    have hs_hi : (Nat.sumProperDivisors n : ℝ) < (g : ℝ) ^ (m : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast (Nat.digits_length_le_iff (by omega) (Nat.sumProperDivisors n)).mp le_rfl
    rcases le_abs.mp habs with hmr | hrm
    · left
      have hexp_le : Real.log (Real.log (k x : ℝ)) - 2 ≤ (m : ℝ) - 1 - (r : ℝ) := by linarith
      calc digitDiffThreshold g k x = (g : ℝ) ^ (Real.log (Real.log (k x : ℝ)) - 2) := rfl
        _ ≤ (g : ℝ) ^ ((m : ℝ) - 1 - (r : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ g)) hexp_le
        _ = (g : ℝ) ^ ((m : ℝ) - 1) / (g : ℝ) ^ (r : ℝ) := Real.rpow_sub hg_pos _ _
        _ ≤ (Nat.sumProperDivisors n : ℝ) / (n : ℝ) := by
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
            exact div_le_div₀ (Nat.cast_nonneg _) hs_lo hn_pos hn_hi.le
    · right
      have hexp_le : (m : ℝ) - ((r : ℝ) - 1) ≤ -(Real.log (Real.log (k x : ℝ)) - 2) := by
        linarith
      have hratio_lt : (Nat.sumProperDivisors n : ℝ) / (n : ℝ) <
          1 / digitDiffThreshold g k x := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        have hgr_pos : 0 < (g : ℝ) ^ ((r : ℝ) - 1) := Real.rpow_pos_of_pos hg_pos _
        calc (Nat.sumProperDivisors n : ℝ) / (n : ℝ)
            < (g : ℝ) ^ (m : ℝ) / (n : ℝ) := div_lt_div_of_pos_right hs_hi hn_pos
          _ ≤ (g : ℝ) ^ (m : ℝ) / (g : ℝ) ^ ((r : ℝ) - 1) :=
              div_le_div_of_nonneg_left (by positivity) hgr_pos hn_lo
          _ = (g : ℝ) ^ ((m : ℝ) - ((r : ℝ) - 1)) := (Real.rpow_sub hg_pos _ _).symm
          _ ≤ (g : ℝ) ^ (-(Real.log (Real.log (k x : ℝ)) - 2)) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ g)) hexp_le
          _ = 1 / digitDiffThreshold g k x := by
              rw [digitDiffThreshold, Real.rpow_neg hg_pos.le, one_div]
      intro p hpn
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpn
      have hinv_le := inv_prime_le_sumProperDivisors_div_self hpn
      have hlt_inv : 1 / (p : ℝ) < 1 / digitDiffThreshold g k x := hinv_le.trans_lt hratio_lt
      have hM₁_pos : 0 < digitDiffThreshold g k x := Real.rpow_pos_of_pos hg_pos _
      exact (one_div_lt_one_div (Nat.cast_pos.mpr hpp.pos) hM₁_pos).mp hlt_inv

end Papers.arxiv_2607_18981
