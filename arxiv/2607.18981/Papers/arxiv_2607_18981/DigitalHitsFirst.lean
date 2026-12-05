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
public import Papers.arxiv_2607_18981.DigitalHits
public import PaperLib.NumberTheory.ArithmeticFunction.ProperDivisors
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Digital Hits in the First $k(x)$ Digits of $s(n)$ and Theorem 1.1

Formalization of Theorem 2.5 and Theorem 1.1 of Benli–Dartyge–Dombrowsky–Pollack–Thompson,
*On the digits of the sum of proper divisors* (`arXiv:2607.18981`), proved under standard Lean
axioms:

* `thm_firstk` and `thm_firstk_density_one`: for every base $g \ge 2$ and every $k(x) \to \infty$,
  all $g$ base-$g$ digits appear among the first $k(x)$ digits of $s(n)$ for asymptotically
  $100\%$ of integers $1 \le n \le x$ (Theorem 2.5).
* `thm_firstlastk` and `thm_firstlastk_joint`: asymptotically $100\%$ of integers $1 \le n \le x$
  have all $g$ base-$g$ digits among the last $k(x)$ digits of $s(n)$, among the first $k(x)$
  digits of $s(n)$, and simultaneously in both positions (Theorem 1.1).
-/

public section

namespace Papers.arxiv_2607_18981

open Finset Filter
open scoped Topology

/-! ### 1. Elementary analytic, counting, and leading-digit helpers -/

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

private lemma sum_pow_range_le_two_mul {g : ℕ} (hg : 2 ≤ g) (B : ℕ) :
    ∑ j ∈ Finset.range (B + 1), (g : ℝ) ^ j ≤ 2 * (g : ℝ) ^ B := by
  have hg2 : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.sum_range_succ]
    have hpow_nn : (0 : ℝ) ≤ (g : ℝ) ^ B := by positivity
    calc ∑ j ∈ Finset.range (B + 1), (g : ℝ) ^ j + (g : ℝ) ^ (B + 1)
        ≤ 2 * (g : ℝ) ^ B + (g : ℝ) ^ (B + 1) := by linarith
      _ ≤ (g : ℝ) * (g : ℝ) ^ B + (g : ℝ) ^ (B + 1) := by
          gcongr
      _ = 2 * (g : ℝ) ^ (B + 1) := by rw [← pow_succ']; ring

private lemma sum_pow_Icc_le_two_mul {g : ℕ} (hg : 2 ≤ g) (a B : ℕ) :
    ∑ j ∈ Finset.Icc a B, (g : ℝ) ^ j ≤ 2 * (g : ℝ) ^ B := by
  have hsub : Finset.Icc a B ⊆ Finset.range (B + 1) := fun j hj ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
    (sum_pow_range_le_two_mul hg B)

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

private lemma pow_pred_length_digits_le {g m : ℕ} (hg : 2 ≤ g) (hm : 1 ≤ m) :
    g ^ ((Nat.digits g m).length - 1) ≤ m := by
  have hlen_pos : 1 ≤ (Nat.digits g m).length :=
    List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
  by_contra hlt; push Not at hlt
  have := (Nat.digits_length_le_iff (by omega) m).mpr hlt
  omega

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

private lemma leading_block_bounds {g k y : ℕ} (hg : 2 ≤ g) (hy : 1 ≤ y)
    (hk1 : 1 ≤ k) (hkm : k ≤ (Nat.digits g y).length) :
    let m := (Nat.digits g y).length
    let L := y / g ^ (m - k)
    g ^ (k - 1) ≤ L ∧ L < g ^ k ∧ (Nat.digits g L).length = k := by
  intro m L
  have hg_pos : 0 < g := by omega
  have hy_lo : g ^ (m - 1) ≤ y := pow_pred_length_digits_le hg hy
  have hy_hi : y < g ^ m := (Nat.digits_length_le_iff (by omega) y).mp le_rfl
  have hL_lo : g ^ (k - 1) ≤ L := by
    rw [Nat.le_div_iff_mul_le (pow_pos hg_pos (m - k)), ← pow_add,
      show k - 1 + (m - k) = m - 1 by omega]
    exact hy_lo
  have hL_hi : L < g ^ k := by
    apply Nat.div_lt_of_lt_mul
    rw [← pow_add, show m - k + k = m by omega]
    exact hy_hi
  have hlen_le : (Nat.digits g L).length ≤ k :=
    (Nat.digits_length_le_iff (by omega) L).mpr hL_hi
  have hlen_gt : k - 1 < (Nat.digits g L).length :=
    lt_length_digits_of_pow_le hg hL_lo
  exact ⟨hL_lo, hL_hi, by omega⟩

private lemma digits_reverse_leading_block {g k y : ℕ} (hg : 2 ≤ g) (hy : 1 ≤ y)
    (hk1 : 1 ≤ k) (hkm : k ≤ (Nat.digits g y).length) :
    (Nat.digits g (y / g ^ ((Nat.digits g y).length - k))).reverse = firstKDigits g k y := by
  set m := (Nat.digits g y).length
  set L := y / g ^ (m - k)
  obtain ⟨_, _, hlenL⟩ := leading_block_bounds hg hy hk1 hkm
  change (Nat.digits g L).length = k at hlenL
  rw [firstKDigits_def]
  apply List.ext_getElem
  · rw [List.length_reverse, hlenL, List.length_take, List.length_reverse, Nat.min_eq_left hkm]
  · intro i hi₁ hi₂
    have hi_k : i < k := by simpa [List.length_reverse, hlenL] using hi₁
    have hidxL : k - 1 - i < (Nat.digits g L).length := by omega
    have hidxY : m - 1 - i < (Nat.digits g y).length := by omega
    have hrevL : (Nat.digits g L).reverse[i] = (Nat.digits g L)[k - 1 - i] := by
      rw [List.getElem_reverse]
      congr 1; omega
    have htakeY : ((Nat.digits g y).reverse.take k)[i] = (Nat.digits g y)[m - 1 - i] := by
      rw [List.getElem_take, List.getElem_reverse]
    rw [hrevL, htakeY, nth_digits_eq_div_mod hg hidxL, nth_digits_eq_div_mod hg hidxY]
    dsimp only [L]
    rw [Nat.div_div_eq_div_mul, ← pow_add, show m - k + (k - 1 - i) = m - 1 - i by omega]

private lemma leading_block_mem_suffixDigitsFinset {g k y : ℕ} (hg : 2 ≤ g) (hy : 1 ≤ y)
    (hk1 : 1 ≤ k) (hkm : k ≤ (Nat.digits g y).length)
    (hmiss : ¬ hasAllDigitsInFirstK g k y) :
    ∃ a ∈ Finset.range g,
      y / g ^ ((Nat.digits g y).length - k) ∈
        suffixDigitsFinset g ((Finset.range g).erase a) k := by
  set m := (Nat.digits g y).length
  set L := y / g ^ (m - k)
  obtain ⟨_, hL_hi, hlenL⟩ := leading_block_bounds hg hy hk1 hkm
  change L < g ^ k at hL_hi
  change (Nat.digits g L).length = k at hlenL
  have hrev := digits_reverse_leading_block hg hy hk1 hkm
  rcases not_hasAllDigitsInFirstK_iff.mp hmiss with ⟨a, ha_lt, hne⟩
  refine ⟨a, Finset.mem_range.mpr ha_lt, mem_suffixDigitsFinset.mpr ⟨hL_hi, fun j hj ↦ ?_⟩⟩
  have hjL : j < (Nat.digits g L).length := by omega
  rw [← nth_digits_eq_div_mod hg hjL]
  have hmemL : (Nat.digits g L)[j] ∈ Nat.digits g L := List.getElem_mem hjL
  have hmem_first : (Nat.digits g L)[j] ∈ firstKDigits g k y := by
    rw [← hrev]; exact List.mem_reverse.mpr hmemL
  exact Finset.mem_erase.mpr
    ⟨hne _ hmem_first, Finset.mem_range.mpr (Nat.digits_lt_base (by omega) hmemL)⟩

/-! ### 2. Slow cutoff $k_1(x)$, modulus bounds, and Remark 1 -/

private noncomputable def firstKSlowCutoff (k : ℝ → ℕ) (x : ℝ) : ℕ :=
  min (k x) ⌊Real.log (Real.log (Real.log x))⌋₊

private lemma tendsto_firstKSlowCutoff {k : ℝ → ℕ} (hk : Tendsto k atTop atTop) :
    Tendsto (firstKSlowCutoff k) atTop atTop := by
  have hlll : Tendsto (fun x : ℝ ↦ Real.log (Real.log (Real.log x))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  have hfl : Tendsto (fun x : ℝ ↦ ⌊Real.log (Real.log (Real.log x))⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop hlll
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨x₁, hx₁⟩ := Filter.tendsto_atTop_atTop.mp hk b
  obtain ⟨x₂, hx₂⟩ := Filter.tendsto_atTop_atTop.mp hfl b
  exact ⟨max x₁ x₂, fun x hx ↦ le_min (hx₁ x (le_of_max_le_left hx))
    (hx₂ x (le_of_max_le_right hx))⟩

private lemma eventually_smoothModulus_le_sqrt {g : ℕ} (hg : 2 ≤ g) {k : ℝ → ℕ} :
    ∀ᶠ x : ℝ in atTop,
      (smoothModulus (g ^ (10 * firstKSlowCutoff k x)) : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hlogg_pos : 0 < Real.log (g : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < g))
  have hlog4_pos : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hll : Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hlll : Tendsto (fun x : ℝ ↦ Real.log (Real.log (Real.log x))) atTop atTop :=
    Real.tendsto_log_atTop.comp hll
  have hsub_bot : Tendsto (fun x : ℝ ↦
      (20 * Real.log (g : ℝ)) * Real.log (Real.log (Real.log x)) -
        1 * Real.log (Real.log x)) atTop atBot :=
    (tendsto_mul_log_sub_atBot (by positivity : 0 < 20 * Real.log (g : ℝ))
      (by norm_num : (0 : ℝ) < 1)).comp hll
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually (Filter.eventually_gt_atTop (0 : ℝ)),
      hll.eventually (Filter.eventually_gt_atTop (0 : ℝ)),
      hlll.eventually (Filter.eventually_ge_atTop (0 : ℝ)),
      hsub_bot.eventually
        (Filter.eventually_le_atBot (Real.log (1 / 2 : ℝ) - Real.log (Real.log (4 : ℝ))))]
    with x hx hlogx hllx hlllx hcmp
  set k₁ := firstKSlowCutoff k x
  set z := g ^ (10 * k₁)
  have hk₁_le : (k₁ : ℝ) ≤ Real.log (Real.log (Real.log x)) :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hlllx)
  have hzsq_eq : ((z ^ 2 : ℕ) : ℝ) = Real.exp (20 * Real.log (g : ℝ) * (k₁ : ℝ)) := by
    have hzsq_nat : z ^ 2 = g ^ (20 * k₁) := by
      dsimp only [z]
      rw [← pow_mul]
      congr 1; ring
    rw [hzsq_nat, Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hg_pos]
    congr 1; push_cast; ring
  have hlog4_mul_le : Real.log (4 : ℝ) * ((z ^ 2 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * Real.log x := by
    have hexp_le : Real.exp (Real.log (Real.log (4 : ℝ)) +
          20 * Real.log (g : ℝ) * Real.log (Real.log (Real.log x))) ≤
        Real.exp (Real.log (1 / 2 : ℝ) + Real.log (Real.log x)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_add, Real.exp_log hlog4_pos, Real.exp_add,
      Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2), Real.exp_log hlogx] at hexp_le
    calc Real.log (4 : ℝ) * ((z ^ 2 : ℕ) : ℝ)
        = Real.log (4 : ℝ) * Real.exp (20 * Real.log (g : ℝ) * (k₁ : ℝ)) := by rw [hzsq_eq]
      _ ≤ Real.log (4 : ℝ) *
            Real.exp (20 * Real.log (g : ℝ) * Real.log (Real.log (Real.log x))) := by
          gcongr
      _ ≤ (1 / 2 : ℝ) * Real.log x := hexp_le
  have h4pow : (4 : ℝ) ^ (z ^ 2) ≤ x ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
      Real.rpow_def_of_pos (by linarith : (0 : ℝ) < x)]
    apply Real.exp_le_exp.mpr
    linarith
  exact (smoothModulus_le_four_pow_sq z).trans h4pow

private lemma eventually_pow_cutoff_le_sqrt {g : ℕ} (hg : 2 ≤ g) {k : ℝ → ℕ}
    (hk : Tendsto k atTop atTop) :
    ∀ᶠ x : ℝ in atTop,
      (g : ℝ) ^ ((firstKSlowCutoff k x : ℝ) +
        2 * Real.log (Real.log (firstKSlowCutoff k x : ℝ))) ≤ x ^ (1 / 2 : ℝ) := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hlogg_pos : 0 < Real.log (g : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < g))
  have hk₁_top : Tendsto (firstKSlowCutoff k) atTop atTop := tendsto_firstKSlowCutoff hk
  have hll : Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hlll : Tendsto (fun x : ℝ ↦ Real.log (Real.log (Real.log x))) atTop atTop :=
    Real.tendsto_log_atTop.comp hll
  have hsub_bot : Tendsto (fun x : ℝ ↦
      (3 * Real.log (g : ℝ)) * Real.log (Real.log x) - (1 / 2 : ℝ) * Real.log x) atTop atBot :=
    (tendsto_mul_log_sub_atBot (by positivity : 0 < 3 * Real.log (g : ℝ))
      (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ),
      hk₁_top.eventually (Filter.eventually_ge_atTop 2),
      hll.eventually (Filter.eventually_gt_atTop (0 : ℝ)),
      hlll.eventually (Filter.eventually_ge_atTop (0 : ℝ)),
      hsub_bot.eventually (Filter.eventually_le_atBot (0 : ℝ))]
    with x hx hk₁_ge hllx hlllx hcmp
  set k₁ := firstKSlowCutoff k x
  have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogk₁_pos : 0 < Real.log (k₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k₁))
  have hlogk₁_le : Real.log (k₁ : ℝ) ≤ (k₁ : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hk₁_pos]
  have hllk₁_le : Real.log (Real.log (k₁ : ℝ)) ≤ (k₁ : ℝ) :=
    (by linarith [Real.log_le_sub_one_of_pos hlogk₁_pos] :
      Real.log (Real.log (k₁ : ℝ)) ≤ Real.log (k₁ : ℝ)).trans hlogk₁_le
  have hk₁_le_lll : (k₁ : ℝ) ≤ Real.log (Real.log (Real.log x)) :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hlllx)
  have hlll_le_ll : Real.log (Real.log (Real.log x)) ≤ Real.log (Real.log x) := by
    linarith [Real.log_le_sub_one_of_pos hllx]
  have hexp_le : Real.log (g : ℝ) * ((k₁ : ℝ) + 2 * Real.log (Real.log (k₁ : ℝ))) ≤
      Real.log x * (1 / 2 : ℝ) := by
    have h1 : (k₁ : ℝ) + 2 * Real.log (Real.log (k₁ : ℝ)) ≤ 3 * Real.log (Real.log x) := by
      linarith
    have h2 : Real.log (g : ℝ) * ((k₁ : ℝ) + 2 * Real.log (Real.log (k₁ : ℝ))) ≤
        3 * Real.log (g : ℝ) * Real.log (Real.log x) := by
      have := mul_le_mul_of_nonneg_left h1 hlogg_pos.le
      linarith
    linarith
  rw [Real.rpow_def_of_pos hg_pos, Real.rpow_def_of_pos (by linarith : (0 : ℝ) < x)]
  exact Real.exp_le_exp.mpr hexp_le

private lemma tendsto_remark_small_digits_zero {g : ℕ} (hg : 2 ≤ g) {k : ℝ → ℕ}
    (hk : Tendsto k atTop atTop) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦
        (g : ℝ) ^ (Nat.digits g n).length ≤
          x / (g : ℝ) ^ (Real.log (Real.log (k x : ℝ))))).card : ℝ) / x)
      atTop (𝓝 0) := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hlogg_pos : 0 < Real.log (g : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < g))
  have hllk : Tendsto (fun x : ℝ ↦ Real.log (Real.log (k x : ℝ))) atTop atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp
      (tendsto_natCast_atTop_atTop.comp hk)
  have hgpow_top : Tendsto (fun x : ℝ ↦ (g : ℝ) ^ (Real.log (Real.log (k x : ℝ))))
      atTop atTop := by
    have hexp : Tendsto (fun x : ℝ ↦
        Real.exp (Real.log (g : ℝ) * Real.log (Real.log (k x : ℝ)))) atTop atTop :=
      Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop hlogg_pos hllk)
    refine hexp.congr fun x ↦ (Real.rpow_def_of_pos hg_pos _).symm
  have hub : Tendsto (fun x : ℝ ↦ 1 / (g : ℝ) ^ (Real.log (Real.log (k x : ℝ))))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hgpow_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx; positivity
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    set B := x / (g : ℝ) ^ (Real.log (Real.log (k x : ℝ)))
    have hB_nn : 0 ≤ B := div_nonneg hx.le (Real.rpow_nonneg hg_pos.le _)
    have hsub : (Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ (g : ℝ) ^ (Nat.digits g n).length ≤ B) ⊆ Finset.Icc 1 ⌊B⌋₊ := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hle⟩
      refine Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnI).1, Nat.le_floor ?_⟩
      have hn_lt : (n : ℝ) < (g : ℝ) ^ (Nat.digits g n).length := by
        exact_mod_cast (Nat.digits_length_le_iff (by omega) n).mp le_rfl
      exact hn_lt.le.trans hle
    have hcard : (((Finset.Icc 1 ⌊x⌋₊).filter
          (fun n ↦ (g : ℝ) ^ (Nat.digits g n).length ≤ B)).card : ℝ) ≤ B := by
      have hnat : ((Finset.Icc 1 ⌊x⌋₊).filter
            (fun n ↦ (g : ℝ) ^ (Nat.digits g n).length ≤ B)).card ≤ ⌊B⌋₊ := by
        simpa [Nat.card_Icc] using Finset.card_le_card hsub
      exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hB_nn)
    calc (((Finset.Icc 1 ⌊x⌋₊).filter
            (fun n ↦ (g : ℝ) ^ (Nat.digits g n).length ≤ B)).card : ℝ) / x
        ≤ B / x := div_le_div_of_nonneg_right hcard hx.le
      _ = 1 / (g : ℝ) ^ (Real.log (Real.log (k x : ℝ))) := by
          dsimp only [B]
          have hpow_ne : (g : ℝ) ^ (Real.log (Real.log (k x : ℝ))) ≠ 0 :=
            (Real.rpow_pos_of_pos hg_pos _).ne'
          field_simp [hx.ne', hpow_ne]

private lemma tendsto_main_factor_zero {g : ℕ} (hg : 2 ≤ g) {k₁ : ℝ → ℕ}
    (hk₁ : Tendsto k₁ atTop atTop) :
    Tendsto (fun x : ℝ ↦
      12 * (g : ℝ) ^ 2 * (k₁ x : ℝ) * (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ (k₁ x) *
        (g : ℝ) ^ ⌊Real.log (Real.log (k₁ x : ℝ))⌋₊) atTop (𝓝 0) := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hlogg_pos : 0 < Real.log (g : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < g))
  set q : ℝ := ((g - 1 : ℕ) : ℝ) / (g : ℝ)
  have hq_pos : 0 < q := by
    have : (0 : ℝ) < ((g - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < g - 1)
    exact div_pos this hg_pos
  have hq_lt1 : q < 1 := (div_lt_one hg_pos).mpr (by exact_mod_cast (by omega : g - 1 < g))
  set c : ℝ := -Real.log q
  have hc_pos : 0 < c := neg_pos.mpr (Real.log_neg hq_pos hq_lt1)
  have hexp_zero : Tendsto (fun x : ℝ ↦
      12 * (g : ℝ) ^ 2 *
        Real.exp ((1 + Real.log (g : ℝ)) * Real.log (k₁ x : ℝ) - c * (k₁ x : ℝ)))
      atTop (𝓝 0) := by
    have hbot : Tendsto (fun x : ℝ ↦
        (1 + Real.log (g : ℝ)) * Real.log (k₁ x : ℝ) - c * (k₁ x : ℝ)) atTop atBot :=
      (tendsto_mul_log_sub_atBot (by linarith : 0 < 1 + Real.log (g : ℝ)) hc_pos).comp
        (tendsto_natCast_atTop_atTop.comp hk₁)
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hbot).const_mul (12 * (g : ℝ) ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero ?_ ?_
  · filter_upwards with x; positivity
  · filter_upwards [hk₁.eventually (Filter.eventually_ge_atTop 2)] with x hkx
    have hk_pos : (0 : ℝ) < (k₁ x : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogk_pos : 0 < Real.log (k₁ x : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < k₁ x))
    have hD_le : (⌊Real.log (Real.log (k₁ x : ℝ))⌋₊ : ℝ) ≤ Real.log (k₁ x : ℝ) := by
      by_cases hll : 0 ≤ Real.log (Real.log (k₁ x : ℝ))
      · exact (Nat.floor_le hll).trans (by linarith [Real.log_le_sub_one_of_pos hlogk_pos])
      · push Not at hll
        rw [Nat.floor_of_nonpos hll.le, Nat.cast_zero]
        exact hlogk_pos.le
    have hprod_le : (k₁ x : ℝ) * q ^ (k₁ x) * (g : ℝ) ^ ⌊Real.log (Real.log (k₁ x : ℝ))⌋₊ ≤
        Real.exp ((1 + Real.log (g : ℝ)) * Real.log (k₁ x : ℝ) - c * (k₁ x : ℝ)) := by
      have hq_eq : q ^ (k₁ x) = Real.exp (-(c * (k₁ x : ℝ))) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq_pos]
        congr 1; dsimp only [c]; ring
      have hgD_eq : (g : ℝ) ^ ⌊Real.log (Real.log (k₁ x : ℝ))⌋₊ =
          Real.exp (Real.log (g : ℝ) * (⌊Real.log (Real.log (k₁ x : ℝ))⌋₊ : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hg_pos]
      have hlhs_eq : (k₁ x : ℝ) * q ^ (k₁ x) * (g : ℝ) ^ ⌊Real.log (Real.log (k₁ x : ℝ))⌋₊ =
          Real.exp (Real.log (k₁ x : ℝ) + -(c * (k₁ x : ℝ)) +
            Real.log (g : ℝ) * (⌊Real.log (Real.log (k₁ x : ℝ))⌋₊ : ℝ)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hk_pos, ← hq_eq, ← hgD_eq]
      rw [hlhs_eq]
      apply Real.exp_le_exp.mpr
      have hmul : Real.log (g : ℝ) * (⌊Real.log (Real.log (k₁ x : ℝ))⌋₊ : ℝ) ≤
          Real.log (g : ℝ) * Real.log (k₁ x : ℝ) :=
        mul_le_mul_of_nonneg_left hD_le hlogg_pos.le
      linarith
    have hconst_nn : (0 : ℝ) ≤ 12 * (g : ℝ) ^ 2 := by positivity
    calc 12 * (g : ℝ) ^ 2 * (k₁ x : ℝ) * q ^ (k₁ x) *
            (g : ℝ) ^ ⌊Real.log (Real.log (k₁ x : ℝ))⌋₊
        = (12 * (g : ℝ) ^ 2) *
            ((k₁ x : ℝ) * q ^ (k₁ x) * (g : ℝ) ^ ⌊Real.log (Real.log (k₁ x : ℝ))⌋₊) := by ring
      _ ≤ (12 * (g : ℝ) ^ 2) *
            Real.exp ((1 + Real.log (g : ℝ)) * Real.log (k₁ x : ℝ) - c * (k₁ x : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_le hconst_nn

/-! ### 3. Interval dilation and fiber counting -/

private lemma k_mul_z_rpow_neg_half_le {g : ℕ} (hg : 2 ≤ g) (k : ℕ) :
    (k : ℝ) * ((g ^ (10 * k) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      ((g ^ (10 * k) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) := by
  set z := g ^ (10 * k)
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (by omega : 1 ≤ g)
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  have hk_le_z16 : (k : ℝ) ≤ (z : ℝ) ^ (1 / 6 : ℝ) := by
    have hk_le_pow : (k : ℝ) ≤ (g : ℝ) ^ k := by
      have h1 : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
      exact_mod_cast h1.trans (Nat.pow_le_pow_left hg k)
    have hpow_le : (g : ℝ) ^ (k : ℝ) ≤ (g : ℝ) ^ ((10 * (k : ℝ)) * (1 / 6 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hg1 (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hz_rpow : (z : ℝ) ^ (1 / 6 : ℝ) = (g : ℝ) ^ ((10 * (k : ℝ)) * (1 / 6 : ℝ)) := by
      dsimp only [z]
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hg_pos.le]
      push_cast; rfl
    have hk_le_rpow : (k : ℝ) ≤ (g : ℝ) ^ (k : ℝ) := by
      simpa [Real.rpow_natCast] using hk_le_pow
    rw [hz_rpow]
    exact hk_le_rpow.trans hpow_le
  calc (k : ℝ) * (z : ℝ) ^ (-(1 / 2 : ℝ))
      ≤ (z : ℝ) ^ (1 / 6 : ℝ) * (z : ℝ) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hk_le_z16 (Real.rpow_nonneg hz_pos.le _)
    _ = (z : ℝ) ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_add hz_pos]; norm_num

private lemma z_rpow_neg_third_mul_le_one {g k L : ℕ} (hg : 2 ≤ g) (hL : L < g ^ k) :
    ((g ^ (10 * k) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) * (L : ℝ) ≤ 1 := by
  set z := g ^ (10 * k)
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (by omega : 1 ≤ g)
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  have hL_le : (L : ℝ) ≤ (z : ℝ) ^ (1 / 3 : ℝ) := by
    have hL_pow : (L : ℝ) ≤ (g : ℝ) ^ (k : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hL.le
    have hz_rpow : (z : ℝ) ^ (1 / 3 : ℝ) = (g : ℝ) ^ ((10 * (k : ℝ)) * (1 / 3 : ℝ)) := by
      dsimp only [z]
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hg_pos.le]
      push_cast; rfl
    rw [hz_rpow]
    exact hL_pow.trans
      (Real.rpow_le_rpow_of_exponent_le hg1 (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  calc (z : ℝ) ^ (-(1 / 3 : ℝ)) * (L : ℝ)
      ≤ (z : ℝ) ^ (-(1 / 3 : ℝ)) * (z : ℝ) ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hL_le (Real.rpow_nonneg hz_pos.le _)
    _ = 1 := by rw [← Real.rpow_add hz_pos]; norm_num

private lemma nonexceptional_m_bounds {g k₁ M r m : ℕ} {x : ℝ} (hg : 2 ≤ g) (hx : 1 < x)
    (hM1 : 1 ≤ M) (hM_le : (M : ℝ) ≤ x ^ (1 / 2 : ℝ))
    (hcut_le : (g : ℝ) ^ ((k₁ : ℝ) + 2 * Real.log (Real.log (k₁ : ℝ))) ≤ x ^ (1 / 2 : ℝ))
    (hr_gt : x / (g : ℝ) ^ (Real.log (Real.log (k₁ : ℝ))) < (g : ℝ) ^ r)
    (hdiff : |(m : ℝ) - (r : ℝ)| < Real.log (Real.log (k₁ : ℝ))) :
    k₁ ≤ m ∧ (M : ℝ) ≤ (g : ℝ) ^ (m - k₁) := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hg1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 1 < g)
  set L := Real.log (Real.log (k₁ : ℝ))
  have hgL_pos : 0 < (g : ℝ) ^ L := Real.rpow_pos_of_pos hg_pos L
  have hg2L_pos : 0 < (g : ℝ) ^ (2 * L) := Real.rpow_pos_of_pos hg_pos (2 * L)
  have hrm : (r : ℝ) - L < (m : ℝ) := by
    have := (abs_lt.mp hdiff).1
    linarith
  have hgm_gt : x / (g : ℝ) ^ (2 * L) < (g : ℝ) ^ m := by
    have h1 : (g : ℝ) ^ ((r : ℝ) - L) < (g : ℝ) ^ (m : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hg1 hrm
    rw [Real.rpow_sub hg_pos, Real.rpow_natCast, Real.rpow_natCast] at h1
    have h2 : x / (g : ℝ) ^ (2 * L) = (x / (g : ℝ) ^ L) / (g : ℝ) ^ L := by
      rw [div_div, ← Real.rpow_add hg_pos, two_mul]
    rw [h2]
    exact (div_lt_div_of_pos_right hr_gt hgL_pos).trans h1
  have hprod_le : (M : ℝ) * (g : ℝ) ^ k₁ ≤ x / (g : ℝ) ^ (2 * L) := by
    rw [le_div_iff₀ hg2L_pos]
    have hmul : (M : ℝ) * (g : ℝ) ^ ((k₁ : ℝ) + 2 * L) ≤
        x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) :=
      mul_le_mul hM_le hcut_le (Real.rpow_nonneg hg_pos.le _) (Real.rpow_nonneg (by linarith) _)
    have hx_eq : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
      rw [← Real.rpow_add (by linarith : (0 : ℝ) < x)]; norm_num
    have hpow_eq : (g : ℝ) ^ ((k₁ : ℝ) + 2 * L) = (g : ℝ) ^ k₁ * (g : ℝ) ^ (2 * L) := by
      rw [Real.rpow_add hg_pos, Real.rpow_natCast]
    rw [hx_eq, hpow_eq] at hmul
    linarith
  have hM_mul_lt : (M : ℝ) * (g : ℝ) ^ k₁ < (g : ℝ) ^ m := hprod_le.trans_lt hgm_gt
  have hgk_lt : (g : ℝ) ^ k₁ < (g : ℝ) ^ m := by
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have : (g : ℝ) ^ k₁ ≤ (M : ℝ) * (g : ℝ) ^ k₁ := by nlinarith [pow_pos hg_pos k₁]
    exact this.trans_lt hM_mul_lt
  have hkm : k₁ ≤ m := by
    by_contra hlt; push Not at hlt
    have : (g : ℝ) ^ m ≤ (g : ℝ) ^ k₁ := pow_le_pow_right₀ hg1.le hlt.le
    linarith
  have hM_le_diff : (M : ℝ) ≤ (g : ℝ) ^ (m - k₁) := by
    have hsplit : (g : ℝ) ^ m = (g : ℝ) ^ (m - k₁) * (g : ℝ) ^ k₁ := by
      rw [← pow_add, Nat.sub_add_cancel hkm]
    rw [hsplit] at hM_mul_lt
    exact (lt_of_mul_lt_mul_right hM_mul_lt (pow_nonneg hg_pos.le k₁)).le
  exact ⟨hkm, hM_le_diff⟩

private lemma nonexceptional_interval_bounds {g k₁ m L n nz : ℕ} (hg : 2 ≤ g)
    (hk₁ : 1 ≤ k₁) (hn1 : 1 ≤ n) (hnz1 : 1 ≤ nz) (hL_lt : L < g ^ k₁)
    (hL_eq : Nat.sumProperDivisors n / g ^ (m - k₁) = L)
    (hdiff_nn : 0 ≤ (Nat.sumProperDivisors n : ℝ) / (n : ℝ) -
      (Nat.sumProperDivisors nz : ℝ) / (nz : ℝ))
    (hdiff_lt : (Nat.sumProperDivisors n : ℝ) / (n : ℝ) -
      (Nat.sumProperDivisors nz : ℝ) / (nz : ℝ) <
      ((g ^ (10 * k₁) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
    (hratio_ge : (1 : ℝ) / (k₁ : ℝ) ≤ (Nat.sumProperDivisors nz : ℝ) / (nz : ℝ)) :
    let δ := ((g ^ (10 * k₁) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))
    let R := (nz : ℝ) / (Nat.sumProperDivisors nz : ℝ)
    let tL' := R * (1 - δ) * ((L : ℝ) * (g : ℝ) ^ (m - k₁))
    let TL' := R * (((L : ℝ) + 1) * (g : ℝ) ^ (m - k₁))
    tL' ≤ (n : ℝ) ∧ (n : ℝ) < TL' ∧ tL' ≤ TL' ∧
      TL' - tL' ≤ 2 * (k₁ : ℝ) * (g : ℝ) ^ (m - k₁) := by
  intro δ R tL' TL'
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr hk₁
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hnz_pos : (0 : ℝ) < (nz : ℝ) := Nat.cast_pos.mpr hnz1
  have hsnz_div_pos : 0 < (Nat.sumProperDivisors nz : ℝ) / (nz : ℝ) :=
    lt_of_lt_of_le (by positivity) hratio_ge
  have hsnz_pos : (0 : ℝ) < (Nat.sumProperDivisors nz : ℝ) := by
    by_contra hle; push Not at hle
    have : (Nat.sumProperDivisors nz : ℝ) / (nz : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hle hnz_pos.le
    linarith
  have hR_pos : 0 < R := div_pos hnz_pos hsnz_pos
  have hR_le : R ≤ (k₁ : ℝ) := by
    dsimp only [R]
    rw [div_le_iff₀ hsnz_pos]
    have h1 := (div_le_div_iff₀ hk₁_pos hnz_pos).mp hratio_ge
    linarith
  have hR_mul_ratio : R * ((Nat.sumProperDivisors nz : ℝ) / (nz : ℝ)) = 1 := by
    dsimp only [R]; field_simp [hnz_pos.ne', hsnz_pos.ne']
  have hpow_pos : (0 : ℝ) < (g : ℝ) ^ (m - k₁) := pow_pos hg_pos _
  have ht_le_s : (L : ℝ) * (g : ℝ) ^ (m - k₁) ≤ (Nat.sumProperDivisors n : ℝ) := by
    have hnat : L * g ^ (m - k₁) ≤ Nat.sumProperDivisors n := by
      rw [← hL_eq]; exact Nat.div_mul_le_self _ _
    exact_mod_cast hnat
  have hs_lt_T : (Nat.sumProperDivisors n : ℝ) < ((L : ℝ) + 1) * (g : ℝ) ^ (m - k₁) := by
    have hnat : Nat.sumProperDivisors n < (L + 1) * g ^ (m - k₁) := by
      have hdiv_pos : 0 < g ^ (m - k₁) := pow_pos (by omega) _
      have hlt : Nat.sumProperDivisors n % g ^ (m - k₁) < g ^ (m - k₁) := Nat.mod_lt _ hdiv_pos
      have hmod := Nat.div_add_mod (Nat.sumProperDivisors n) (g ^ (m - k₁))
      rw [hL_eq] at hmod
      nlinarith
    exact_mod_cast hnat
  have hn_lt_T : (n : ℝ) < TL' := by
    have hsn_ge : (Nat.sumProperDivisors nz : ℝ) / (nz : ℝ) * (n : ℝ) ≤
        (Nat.sumProperDivisors n : ℝ) := by
      have h1 : (Nat.sumProperDivisors nz : ℝ) / (nz : ℝ) ≤
          (Nat.sumProperDivisors n : ℝ) / (n : ℝ) := by linarith
      exact (le_div_iff₀ hn_pos).mp h1
    have hn_le_Rs : (n : ℝ) ≤ R * (Nat.sumProperDivisors n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hsn_ge hR_pos.le
      calc (n : ℝ) = (R * ((Nat.sumProperDivisors nz : ℝ) / (nz : ℝ))) * (n : ℝ) := by
            rw [hR_mul_ratio, one_mul]
        _ = R * ((Nat.sumProperDivisors nz : ℝ) / (nz : ℝ) * (n : ℝ)) := by ring
        _ ≤ R * (Nat.sumProperDivisors n : ℝ) := h1
    exact hn_le_Rs.trans_lt (mul_lt_mul_of_pos_left hs_lt_T hR_pos)
  have hz_ge1 : (1 : ℝ) ≤ ((g ^ (10 * k₁) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow (10 * k₁) g (by omega)
  have hδ_nn : 0 ≤ δ := Real.rpow_nonneg (by linarith) _
  have hδ_le1 : δ ≤ 1 := by
    dsimp only [δ]
    calc ((g ^ (10 * k₁) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))
        ≤ ((g ^ (10 * k₁) : ℕ) : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hz_ge1 (by norm_num)
      _ = 1 := Real.rpow_zero _
  have ht_le_n : tL' ≤ (n : ℝ) := by
    have hup : (Nat.sumProperDivisors n : ℝ) / (n : ℝ) ≤
        (Nat.sumProperDivisors nz : ℝ) / (nz : ℝ) * (1 + δ) := by
      have h1 : (Nat.sumProperDivisors n : ℝ) / (n : ℝ) ≤
          (Nat.sumProperDivisors nz : ℝ) / (nz : ℝ) +
            ((g ^ (10 * k₁) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by linarith
      have h2 : R * ((g ^ (10 * k₁) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ δ :=
        (mul_le_mul_of_nonneg_right hR_le (Real.rpow_nonneg (by linarith) _)).trans
          (k_mul_z_rpow_neg_half_le hg k₁)
      have h3 : ((g ^ (10 * k₁) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          (Nat.sumProperDivisors nz : ℝ) / (nz : ℝ) * δ := by
        have := mul_le_mul_of_nonneg_left h2 hsnz_div_pos.le
        have hcancel : (Nat.sumProperDivisors nz : ℝ) / (nz : ℝ) *
            (R * ((g ^ (10 * k₁) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) =
            ((g ^ (10 * k₁) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
          calc (Nat.sumProperDivisors nz : ℝ) / (nz : ℝ) *
                  (R * ((g ^ (10 * k₁) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
              = (R * ((Nat.sumProperDivisors nz : ℝ) / (nz : ℝ))) *
                  ((g ^ (10 * k₁) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
            _ = ((g ^ (10 * k₁) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hR_mul_ratio, one_mul]
        linarith
      linarith
    have hs_le : (Nat.sumProperDivisors n : ℝ) ≤
        (Nat.sumProperDivisors nz : ℝ) / (nz : ℝ) * (1 + δ) * (n : ℝ) :=
      (div_le_iff₀ hn_pos).mp hup
    have hcoeff_nn : 0 ≤ R * (1 - δ) := mul_nonneg hR_pos.le (by linarith)
    calc tL' = R * (1 - δ) * ((L : ℝ) * (g : ℝ) ^ (m - k₁)) := rfl
      _ ≤ R * (1 - δ) * (Nat.sumProperDivisors n : ℝ) :=
          mul_le_mul_of_nonneg_left ht_le_s hcoeff_nn
      _ ≤ R * (1 - δ) * ((Nat.sumProperDivisors nz : ℝ) / (nz : ℝ) * (1 + δ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hs_le hcoeff_nn
      _ = (R * ((Nat.sumProperDivisors nz : ℝ) / (nz : ℝ))) * ((1 - δ ^ 2) * (n : ℝ)) := by ring
      _ = (1 - δ ^ 2) * (n : ℝ) := by rw [hR_mul_ratio, one_mul]
      _ ≤ (n : ℝ) := by nlinarith [sq_nonneg δ]
  have hdiff_eq : TL' - tL' = R * (g : ℝ) ^ (m - k₁) * (1 + δ * (L : ℝ)) := by
    dsimp only [tL', TL']; ring
  have hδL_le1 : δ * (L : ℝ) ≤ 1 := z_rpow_neg_third_mul_le_one hg hL_lt
  have hdiff_le : TL' - tL' ≤ 2 * (k₁ : ℝ) * (g : ℝ) ^ (m - k₁) := by
    rw [hdiff_eq]
    have h1 : R * (g : ℝ) ^ (m - k₁) * (1 + δ * (L : ℝ)) ≤
        (k₁ : ℝ) * (g : ℝ) ^ (m - k₁) * (1 + 1) := by
      gcongr
    linarith
  exact ⟨ht_le_n, hn_lt_T, ht_le_n.trans hn_lt_T.le, hdiff_le⟩

private def isNonExceptionalFirstK (g : ℕ) (k₁ : ℝ → ℕ) (x : ℝ) (n : ℕ) : Prop :=
  let z := g ^ (10 * k₁ x)
  let nz := smoothPart z (leastPosMod (smoothModulus z) n)
  n ≠ 1 ∧
    ¬ hasAllDigitsInFirstK g (k₁ x) (Nat.sumProperDivisors n) ∧
    x / (g : ℝ) ^ (Real.log (Real.log (k₁ x : ℝ))) < (g : ℝ) ^ (Nat.digits g n).length ∧
    |((Nat.digits g (Nat.sumProperDivisors n)).length : ℝ) - ((Nat.digits g n).length : ℝ)| <
      Real.log (Real.log (k₁ x : ℝ)) ∧
    0 ≤ (Nat.sumProperDivisors n : ℝ) / (n : ℝ) - (Nat.sumProperDivisors nz : ℝ) / (nz : ℝ) ∧
    (Nat.sumProperDivisors n : ℝ) / (n : ℝ) - (Nat.sumProperDivisors nz : ℝ) / (nz : ℝ) <
      (z : ℝ) ^ (-(1 / 2 : ℝ)) ∧
    (1 : ℝ) / (k₁ x : ℝ) ≤ (Nat.sumProperDivisors nz : ℝ) / (nz : ℝ)

private lemma card_fiber_rmL_le {g : ℕ} (hg : 2 ≤ g) {k₁ : ℝ → ℕ} {x : ℝ}
    (hx : 1 < x) (hk₁ : 1 ≤ k₁ x)
    (hM_le : (smoothModulus (g ^ (10 * k₁ x)) : ℝ) ≤ x ^ (1 / 2 : ℝ))
    (hcut_le : (g : ℝ) ^ ((k₁ x : ℝ) + 2 * Real.log (Real.log (k₁ x : ℝ))) ≤ x ^ (1 / 2 : ℝ))
    {r m L : ℕ} (hL_lt : L < g ^ (k₁ x))
    [DecidablePred (isNonExceptionalFirstK g k₁ x)] :
    ((((Finset.Icc 1 ⌊x⌋₊).filter (isNonExceptionalFirstK g k₁ x)).filter
      (fun n ↦ (Nat.digits g n).length = r ∧
        (Nat.digits g (Nat.sumProperDivisors n)).length = m ∧
        Nat.sumProperDivisors n / g ^ (m - k₁ x) = L)).card : ℝ) ≤
      3 * (k₁ x : ℝ) * (g : ℝ) ^ (m - k₁ x) := by
  classical
  set z := g ^ (10 * k₁ x)
  set M := smoothModulus z
  set S := (Finset.Icc 1 ⌊x⌋₊).filter (isNonExceptionalFirstK g k₁ x)
  set F := S.filter (fun n ↦ (Nat.digits g n).length = r ∧
    (Nat.digits g (Nat.sumProperDivisors n)).length = m ∧
    Nat.sumProperDivisors n / g ^ (m - k₁ x) = L)
  by_cases hF : F.Nonempty
  · obtain ⟨n₀, hn₀⟩ := hF
    rcases Finset.mem_filter.mp hn₀ with ⟨hn₀S, hr₀, hm₀, _⟩
    have hn₀P := (Finset.mem_filter.mp hn₀S).2
    have hM1 : 1 ≤ M := smoothModulus_pos z
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    have ⟨_, hM_le_g⟩ := nonexceptional_m_bounds hg hx hM1 hM_le hcut_le
      (hr₀ ▸ hn₀P.2.2.1) (hr₀ ▸ hm₀ ▸ hn₀P.2.2.2.1)
    have hsub : F ⊆ (Finset.Icc 1 M).biUnion
        (fun n' ↦ F.filter (fun n ↦ leastPosMod M n = n')) := by
      intro n hn
      exact Finset.mem_biUnion.mpr ⟨leastPosMod M n, leastPosMod_mem_Icc hM1 n,
        Finset.mem_filter.mpr ⟨hn, rfl⟩⟩
    have hG_le : ∀ n' ∈ Finset.Icc 1 M,
        ((F.filter (fun n ↦ leastPosMod M n = n')).card : ℝ) ≤
          2 * (k₁ x : ℝ) * (g : ℝ) ^ (m - k₁ x) / (M : ℝ) + 1 := by
      intro n' _
      set G := F.filter (fun n ↦ leastPosMod M n = n')
      by_cases hG : G.Nonempty
      · obtain ⟨n₁, hn₁⟩ := hG
        rcases Finset.mem_filter.mp hn₁ with ⟨hn₁F, hlpm₁⟩
        set nz := smoothPart z n'
        have hnz1 : 1 ≤ nz := smoothPart_pos z n'
        set δ := ((g ^ (10 * k₁ x) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))
        set R := (nz : ℝ) / (Nat.sumProperDivisors nz : ℝ)
        set tL' := R * (1 - δ) * ((L : ℝ) * (g : ℝ) ^ (m - k₁ x))
        set TL' := R * (((L : ℝ) + 1) * (g : ℝ) ^ (m - k₁ x))
        have hn₁S := (Finset.mem_filter.mp hn₁F).1
        have hn₁I := (Finset.mem_filter.mp hn₁S).1
        have hn₁P := (Finset.mem_filter.mp hn₁S).2
        have hn₁_hL : Nat.sumProperDivisors n₁ / g ^ (m - k₁ x) = L :=
          (Finset.mem_filter.mp hn₁F).2.2.2
        have hnz₁_eq : smoothPart z (leastPosMod M n₁) = nz := by rw [hlpm₁]
        have ⟨_, _, ht_le_T, hlen_le⟩ := nonexceptional_interval_bounds hg hk₁
          (Finset.mem_Icc.mp hn₁I).1 hnz1 hL_lt hn₁_hL
          (hnz₁_eq ▸ hn₁P.2.2.2.2.1) (hnz₁_eq ▸ hn₁P.2.2.2.2.2.1) (hnz₁_eq ▸ hn₁P.2.2.2.2.2.2)
        have hG_sub : G ⊆ (Finset.Icc 1 ⌊x⌋₊).filter
            (fun n ↦ n % M = n' % M ∧ tL' ≤ (n : ℝ) ∧ (n : ℝ) < TL') := by
          intro n hn
          rcases Finset.mem_filter.mp hn with ⟨hnF, hlpm⟩
          rcases Finset.mem_filter.mp hnF with ⟨hnS, _, _, hLn⟩
          rcases Finset.mem_filter.mp hnS with ⟨hnI, hnP⟩
          have hnz_eq : smoothPart z (leastPosMod M n) = nz := by rw [hlpm]
          have ⟨htn, hnT, _, _⟩ := nonexceptional_interval_bounds hg hk₁
            (Finset.mem_Icc.mp hnI).1 hnz1 hL_lt hLn
            (hnz_eq ▸ hnP.2.2.2.2.1) (hnz_eq ▸ hnP.2.2.2.2.2.1) (hnz_eq ▸ hnP.2.2.2.2.2.2)
          refine Finset.mem_filter.mpr ⟨hnI, ?_, htn, hnT⟩
          rw [← leastPosMod_mod_eq hM1 n, hlpm]
        have hcard1 : (G.card : ℝ) ≤ (TL' - tL') / (M : ℝ) + 1 :=
          (Nat.cast_le.mpr (Finset.card_le_card hG_sub)).trans
            (card_Icc_mod_interval_le ⌊x⌋₊ M (n' % M) hM1 ht_le_T)
        have hdiv_le : (TL' - tL') / (M : ℝ) ≤
            2 * (k₁ x : ℝ) * (g : ℝ) ^ (m - k₁ x) / (M : ℝ) :=
          div_le_div_of_nonneg_right hlen_le hM_pos.le
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hG, Finset.card_empty, Nat.cast_zero]
        positivity
    have hsum_nat : F.card ≤ ∑ n' ∈ Finset.Icc 1 M,
        (F.filter (fun n ↦ leastPosMod M n = n')).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hk₁_ge1 : (1 : ℝ) ≤ (k₁ x : ℝ) := by exact_mod_cast hk₁
    calc (F.card : ℝ)
        ≤ ∑ n' ∈ Finset.Icc 1 M, ((F.filter (fun n ↦ leastPosMod M n = n')).card : ℝ) := by
          exact_mod_cast hsum_nat
      _ ≤ ∑ _n' ∈ Finset.Icc 1 M, (2 * (k₁ x : ℝ) * (g : ℝ) ^ (m - k₁ x) / (M : ℝ) + 1) :=
          Finset.sum_le_sum hG_le
      _ = (M : ℝ) * (2 * (k₁ x : ℝ) * (g : ℝ) ^ (m - k₁ x) / (M : ℝ) + 1) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have : M + 1 - 1 = M := by omega
          rw [this]
      _ = 2 * (k₁ x : ℝ) * (g : ℝ) ^ (m - k₁ x) + (M : ℝ) := by
          field_simp [hM_pos.ne']
      _ ≤ 2 * (k₁ x : ℝ) * (g : ℝ) ^ (m - k₁ x) + (k₁ x : ℝ) * (g : ℝ) ^ (m - k₁ x) := by
          have : (M : ℝ) ≤ (k₁ x : ℝ) * (g : ℝ) ^ (m - k₁ x) :=
            hM_le_g.trans (by nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) g) (m - k₁ x)])
          linarith
      _ = 3 * (k₁ x : ℝ) * (g : ℝ) ^ (m - k₁ x) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.card_empty, Nat.cast_zero]
    positivity

private lemma card_nonexceptional_le {g : ℕ} (hg : 2 ≤ g) {k₁ : ℝ → ℕ} {x : ℝ}
    (hx : 2 ≤ x) (hk₁ : 1 ≤ k₁ x)
    (hM_le : (smoothModulus (g ^ (10 * k₁ x)) : ℝ) ≤ x ^ (1 / 2 : ℝ))
    (hcut_le : (g : ℝ) ^ ((k₁ x : ℝ) + 2 * Real.log (Real.log (k₁ x : ℝ))) ≤ x ^ (1 / 2 : ℝ))
    [DecidablePred (isNonExceptionalFirstK g k₁ x)] :
    (((Finset.Icc 1 ⌊x⌋₊).filter (isNonExceptionalFirstK g k₁ x)).card : ℝ) ≤
      12 * (g : ℝ) ^ 2 * (k₁ x : ℝ) * (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ (k₁ x) *
        (g : ℝ) ^ ⌊Real.log (Real.log (k₁ x : ℝ))⌋₊ * x := by
  classical
  have hx1 : 1 < x := by linarith
  have hfloor1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; linarith)
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  set S := (Finset.Icc 1 ⌊x⌋₊).filter (isNonExceptionalFirstK g k₁ x)
  set Rmax := (Nat.digits g ⌊x⌋₊).length
  set D := ⌊Real.log (Real.log (k₁ x : ℝ))⌋₊
  have hRmax1 : 1 ≤ Rmax :=
    List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
  have hgRmax_le : (g : ℝ) ^ Rmax ≤ (g : ℝ) * x := by
    have hpred : g ^ (Rmax - 1) ≤ ⌊x⌋₊ := pow_pred_length_digits_le hg hfloor1
    have hpow : g ^ Rmax = g * g ^ (Rmax - 1) := by
      conv_lhs => rw [show Rmax = Rmax - 1 + 1 by omega]
      rw [pow_succ']
    have hcast : (g : ℝ) ^ Rmax ≤ (g : ℝ) * (⌊x⌋₊ : ℝ) := by
      exact_mod_cast (hpow ▸ Nat.mul_le_mul_left g hpred)
    exact hcast.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) hg_pos.le)
  have hsub_r : S ⊆ (Finset.Icc 1 Rmax).biUnion
      (fun r ↦ S.filter (fun n ↦ (Nat.digits g n).length = r)) := by
    intro n hn
    have hnI := (Finset.mem_filter.mp hn).1
    rcases Finset.mem_Icc.mp hnI with ⟨hn1, hn_fl⟩
    refine Finset.mem_biUnion.mpr ⟨(Nat.digits g n).length, Finset.mem_Icc.mpr ⟨?_, ?_⟩,
      Finset.mem_filter.mpr ⟨hn, rfl⟩⟩
    · exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
    · have hfl_lt : ⌊x⌋₊ < g ^ Rmax := (Nat.digits_length_le_iff (by omega) ⌊x⌋₊).mp le_rfl
      exact (Nat.digits_length_le_iff (by omega) n).mpr (lt_of_le_of_lt hn_fl hfl_lt)
  have hSr_le : ∀ r ∈ Finset.Icc 1 Rmax,
      ((S.filter (fun n ↦ (Nat.digits g n).length = r)).card : ℝ) ≤
        6 * (g : ℝ) * (k₁ x : ℝ) * (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ (k₁ x) *
          (g : ℝ) ^ D * (g : ℝ) ^ r := by
    intro r _
    set Sr := S.filter (fun n ↦ (Nat.digits g n).length = r)
    have hsub_m : Sr ⊆ (Finset.Icc (k₁ x) (r + D)).biUnion
        (fun m ↦ Sr.filter (fun n ↦ (Nat.digits g (Nat.sumProperDivisors n)).length = m)) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnS, hnr⟩
      have hnP := (Finset.mem_filter.mp hnS).2
      have hM1 : 1 ≤ smoothModulus (g ^ (10 * k₁ x)) := smoothModulus_pos _
      have ⟨hkm, _⟩ := nonexceptional_m_bounds hg hx1 hM1 hM_le hcut_le
        (hnr ▸ hnP.2.2.1) (hnr ▸ hnP.2.2.2.1)
      have hm_le : (Nat.digits g (Nat.sumProperDivisors n)).length ≤ r + D := by
        have hlt1 : ((Nat.digits g (Nat.sumProperDivisors n)).length : ℝ) - (r : ℝ) <
            Real.log (Real.log (k₁ x : ℝ)) := by
          have := (abs_lt.mp (hnr ▸ hnP.2.2.2.1)).2
          linarith
        have hlt2 : Real.log (Real.log (k₁ x : ℝ)) < (D : ℝ) + 1 := Nat.lt_floor_add_one _
        have hlt3 : ((Nat.digits g (Nat.sumProperDivisors n)).length : ℝ) <
            ((r + D + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        have hnat : (Nat.digits g (Nat.sumProperDivisors n)).length < r + D + 1 :=
          Nat.cast_lt.mp hlt3
        omega
      exact Finset.mem_biUnion.mpr ⟨(Nat.digits g (Nat.sumProperDivisors n)).length,
        Finset.mem_Icc.mpr ⟨hkm, hm_le⟩, Finset.mem_filter.mpr ⟨hn, rfl⟩⟩
    have hSrm_le : ∀ m ∈ Finset.Icc (k₁ x) (r + D),
        ((Sr.filter (fun n ↦ (Nat.digits g (Nat.sumProperDivisors n)).length = m)).card : ℝ) ≤
          3 * (g : ℝ) * (k₁ x : ℝ) * (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ (k₁ x) * (g : ℝ) ^ m := by
      intro m hm
      have hkm : k₁ x ≤ m := (Finset.mem_Icc.mp hm).1
      set Srm := Sr.filter (fun n ↦ (Nat.digits g (Nat.sumProperDivisors n)).length = m)
      have hsub_aL : Srm ⊆ (Finset.range g).biUnion (fun a ↦
          (suffixDigitsFinset g ((Finset.range g).erase a) (k₁ x)).biUnion (fun L ↦
            Srm.filter (fun n ↦ Nat.sumProperDivisors n / g ^ (m - k₁ x) = L))) := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnSr, hnm⟩
        rcases Finset.mem_filter.mp hnSr with ⟨hnS, _⟩
        rcases Finset.mem_filter.mp hnS with ⟨hnI, hnP⟩
        have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.mp hnI).1; have := hnP.1; omega
        have hs1 : 1 ≤ Nat.sumProperDivisors n := Nat.sumProperDivisors_pos_of_two_le hn2
        obtain ⟨a, ha, hL_mem⟩ := leading_block_mem_suffixDigitsFinset hg hs1 hk₁
          (hnm.symm ▸ hkm) hnP.2.1
        rw [hnm] at hL_mem
        exact Finset.mem_biUnion.mpr ⟨a, ha,
          Finset.mem_biUnion.mpr ⟨Nat.sumProperDivisors n / g ^ (m - k₁ x), hL_mem,
            Finset.mem_filter.mpr ⟨hn, rfl⟩⟩⟩
      have hcard_aL : (Srm.card : ℝ) ≤ ∑ a ∈ Finset.range g,
          ∑ L ∈ suffixDigitsFinset g ((Finset.range g).erase a) (k₁ x),
            ((Srm.filter (fun n ↦ Nat.sumProperDivisors n / g ^ (m - k₁ x) = L)).card : ℝ) := by
        have hnat : Srm.card ≤ ∑ a ∈ Finset.range g,
            ∑ L ∈ suffixDigitsFinset g ((Finset.range g).erase a) (k₁ x),
              (Srm.filter (fun n ↦ Nat.sumProperDivisors n / g ^ (m - k₁ x) = L)).card :=
          (Finset.card_le_card hsub_aL).trans
            (Finset.card_biUnion_le.trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
        exact_mod_cast hnat
      have hterm_L : ∀ a ∈ Finset.range g,
          ∀ L ∈ suffixDigitsFinset g ((Finset.range g).erase a) (k₁ x),
            ((Srm.filter (fun n ↦ Nat.sumProperDivisors n / g ^ (m - k₁ x) = L)).card : ℝ) ≤
              3 * (k₁ x : ℝ) * (g : ℝ) ^ (m - k₁ x) := by
        intro a _ L hL
        have hL_lt : L < g ^ (k₁ x) := (mem_suffixDigitsFinset.mp hL).1
        have heq_filter : Srm.filter (fun n ↦ Nat.sumProperDivisors n / g ^ (m - k₁ x) = L) =
            S.filter (fun n ↦ (Nat.digits g n).length = r ∧
              (Nat.digits g (Nat.sumProperDivisors n)).length = m ∧
              Nat.sumProperDivisors n / g ^ (m - k₁ x) = L) := by
          ext n
          simp only [Srm, Sr, Finset.mem_filter]
          tauto
        rw [heq_filter]
        exact card_fiber_rmL_le hg hx1 hk₁ hM_le hcut_le hL_lt
      calc (Srm.card : ℝ)
          ≤ ∑ a ∈ Finset.range g,
              ∑ L ∈ suffixDigitsFinset g ((Finset.range g).erase a) (k₁ x),
                ((Srm.filter (fun n ↦ Nat.sumProperDivisors n / g ^ (m - k₁ x) = L)).card : ℝ) :=
            hcard_aL
        _ ≤ ∑ a ∈ Finset.range g,
              ∑ _L ∈ suffixDigitsFinset g ((Finset.range g).erase a) (k₁ x),
                (3 * (k₁ x : ℝ) * (g : ℝ) ^ (m - k₁ x)) :=
            Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun L hL ↦ hterm_L a ha L hL
        _ = ∑ _a ∈ Finset.range g,
              (((g - 1 : ℕ) : ℝ) ^ (k₁ x) * (3 * (k₁ x : ℝ) * (g : ℝ) ^ (m - k₁ x))) := by
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            rw [Finset.sum_const, nsmul_eq_mul,
              card_suffixDigitsFinset hg (Finset.erase_subset _ _),
              Finset.card_erase_of_mem ha, Finset.card_range]
            push_cast; rfl
        _ = (g : ℝ) * (((g - 1 : ℕ) : ℝ) ^ (k₁ x) * (3 * (k₁ x : ℝ) * (g : ℝ) ^ (m - k₁ x))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = 3 * (g : ℝ) * (k₁ x : ℝ) * (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ (k₁ x) * (g : ℝ) ^ m := by
            have hgm_split : (g : ℝ) ^ m = (g : ℝ) ^ (m - k₁ x) * (g : ℝ) ^ (k₁ x) := by
              rw [← pow_add, Nat.sub_add_cancel hkm]
            rw [hgm_split, div_pow]
            field_simp [pow_ne_zero (k₁ x) hg_pos.ne']
    have hcard_m : (Sr.card : ℝ) ≤ ∑ m ∈ Finset.Icc (k₁ x) (r + D),
        ((Sr.filter (fun n ↦ (Nat.digits g (Nat.sumProperDivisors n)).length = m)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub_m).trans Finset.card_biUnion_le
    calc (Sr.card : ℝ)
        ≤ ∑ m ∈ Finset.Icc (k₁ x) (r + D),
            (3 * (g : ℝ) * (k₁ x : ℝ) * (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ (k₁ x) * (g : ℝ) ^ m) :=
          hcard_m.trans (Finset.sum_le_sum hSrm_le)
      _ = (3 * (g : ℝ) * (k₁ x : ℝ) * (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ (k₁ x)) *
            ∑ m ∈ Finset.Icc (k₁ x) (r + D), (g : ℝ) ^ m := by
          rw [← Finset.mul_sum]
      _ ≤ (3 * (g : ℝ) * (k₁ x : ℝ) * (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ (k₁ x)) *
            (2 * (g : ℝ) ^ (r + D)) := by
          gcongr
          exact sum_pow_Icc_le_two_mul hg (k₁ x) (r + D)
      _ = 6 * (g : ℝ) * (k₁ x : ℝ) * (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ (k₁ x) *
            (g : ℝ) ^ D * (g : ℝ) ^ r := by
          rw [pow_add]; ring
  have hcard_r : (S.card : ℝ) ≤ ∑ r ∈ Finset.Icc 1 Rmax,
      ((S.filter (fun n ↦ (Nat.digits g n).length = r)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub_r).trans Finset.card_biUnion_le
  calc (S.card : ℝ)
      ≤ ∑ r ∈ Finset.Icc 1 Rmax,
          (6 * (g : ℝ) * (k₁ x : ℝ) * (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ (k₁ x) *
            (g : ℝ) ^ D * (g : ℝ) ^ r) :=
        hcard_r.trans (Finset.sum_le_sum hSr_le)
    _ = (6 * (g : ℝ) * (k₁ x : ℝ) * (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ (k₁ x) * (g : ℝ) ^ D) *
          ∑ r ∈ Finset.Icc 1 Rmax, (g : ℝ) ^ r := by
        rw [← Finset.mul_sum]
    _ ≤ (6 * (g : ℝ) * (k₁ x : ℝ) * (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ (k₁ x) * (g : ℝ) ^ D) *
          (2 * (g : ℝ) ^ Rmax) := by
        gcongr
        exact sum_pow_Icc_le_two_mul hg 1 Rmax
    _ ≤ (6 * (g : ℝ) * (k₁ x : ℝ) * (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ (k₁ x) * (g : ℝ) ^ D) *
          (2 * ((g : ℝ) * x)) := by
        gcongr
    _ = 12 * (g : ℝ) ^ 2 * (k₁ x : ℝ) * (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ (k₁ x) *
          (g : ℝ) ^ D * x := by ring

/-! ### 4. Main results: first $k(x)$ digits and joint first/last $k(x)$ digits -/

/-- For every base $g \ge 2$ and every $k(x) \to \infty$, the number of integers $1 \le n \le x$
whose sum of proper divisors $s(n)$ fails to contain all $g$ base-$g$ digits among its first
$k(x)$ (leftmost) digits is $o(x)$. -/
theorem thm_firstk {g : ℕ} (hg : 2 ≤ g) {k : ℝ → ℕ} (hk : Tendsto k atTop atTop) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ ¬ hasAllDigitsInFirstK g (k x) (Nat.sumProperDivisors n))).card : ℝ) / x)
      atTop (𝓝 0) := by
  classical
  set k₁ : ℝ → ℕ := firstKSlowCutoff k
  have hk₁ : Tendsto k₁ atTop atTop := tendsto_firstKSlowCutoff hk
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
  have hex2 := tendsto_remark_small_digits_zero hg hk₁
  have hex3 := lem_digit_count_diff hg hk₁
  have hex4 := lem_n_to_nz hg hk₁
  have hmain : Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (isNonExceptionalFirstK g k₁ x)).card : ℝ) / x)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_main_factor_zero hg hk₁) ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx; positivity
    · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ),
          hk₁.eventually (Filter.eventually_ge_atTop 1),
          eventually_smoothModulus_le_sqrt hg (k := k),
          eventually_pow_cutoff_le_sqrt hg hk]
        with x hx hk₁x hM_le hcut_le
      have hx_pos : 0 < x := by linarith
      have hcard := card_nonexceptional_le hg hx hk₁x hM_le hcut_le
      calc (((Finset.Icc 1 ⌊x⌋₊).filter (isNonExceptionalFirstK g k₁ x)).card : ℝ) / x
          ≤ (12 * (g : ℝ) ^ 2 * (k₁ x : ℝ) * (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ (k₁ x) *
              (g : ℝ) ^ ⌊Real.log (Real.log (k₁ x : ℝ))⌋₊ * x) / x :=
            div_le_div_of_nonneg_right hcard hx_pos.le
        _ = 12 * (g : ℝ) ^ 2 * (k₁ x : ℝ) * (((g - 1 : ℕ) : ℝ) / (g : ℝ)) ^ (k₁ x) *
              (g : ℝ) ^ ⌊Real.log (Real.log (k₁ x : ℝ))⌋₊ :=
            mul_div_cancel_right₀ _ hx_pos.ne'
  set P1 : ℝ → ℕ → Prop := fun _ n ↦ n = 1
  set P2 : ℝ → ℕ → Prop := fun x n ↦
    (g : ℝ) ^ (Nat.digits g n).length ≤ x / (g : ℝ) ^ (Real.log (Real.log (k₁ x : ℝ)))
  set P3 : ℝ → ℕ → Prop := fun x n ↦
    Real.log (Real.log (k₁ x : ℝ)) ≤
      |((Nat.digits g (Nat.sumProperDivisors n)).length : ℝ) - ((Nat.digits g n).length : ℝ)|
  set P4 : ℝ → ℕ → Prop := fun x n ↦
    let z := g ^ (10 * k₁ x)
    let nz := smoothPart z (leastPosMod (smoothModulus z) n)
    ¬ (0 ≤ (Nat.sumProperDivisors n : ℝ) / (n : ℝ) - (Nat.sumProperDivisors nz : ℝ) / (nz : ℝ) ∧
        (Nat.sumProperDivisors n : ℝ) / (n : ℝ) - (Nat.sumProperDivisors nz : ℝ) / (nz : ℝ) <
          (z : ℝ) ^ (-(1 / 2 : ℝ)) ∧
        (1 : ℝ) / (k₁ x : ℝ) ≤ (Nat.sumProperDivisors nz : ℝ) / (nz : ℝ))
  have h12 : Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ P1 x n ∨ P2 x n)).card : ℝ) / x) atTop (𝓝 0) :=
    tendsto_filter_card_div_zero_of_imp_or (Filter.Eventually.of_forall fun _ _ _ h ↦ h) hex1 hex2
  have h34 : Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ P3 x n ∨ P4 x n)).card : ℝ) / x) atTop (𝓝 0) :=
    tendsto_filter_card_div_zero_of_imp_or (Filter.Eventually.of_forall fun _ _ _ h ↦ h) hex3 hex4
  have h1234 : Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ (P1 x n ∨ P2 x n) ∨ (P3 x n ∨ P4 x n))).card : ℝ) / x) atTop (𝓝 0) :=
    tendsto_filter_card_div_zero_of_imp_or (Filter.Eventually.of_forall fun _ _ _ h ↦ h) h12 h34
  refine tendsto_filter_card_div_zero_of_imp_or
    (Q := fun x n ↦ (P1 x n ∨ P2 x n) ∨ (P3 x n ∨ P4 x n))
    (R := isNonExceptionalFirstK g k₁) ?_ h1234 hmain
  refine Filter.Eventually.of_forall fun x n _ hmiss ↦ ?_
  have hmiss₁ : ¬ hasAllDigitsInFirstK g (k₁ x) (Nat.sumProperDivisors n) :=
    fun h ↦ hmiss (hasAllDigitsInFirstK_mono (min_le_left _ _) h)
  by_cases h1 : P1 x n
  · exact Or.inl (Or.inl (Or.inl h1))
  by_cases h2 : P2 x n
  · exact Or.inl (Or.inl (Or.inr h2))
  by_cases h3 : P3 x n
  · exact Or.inl (Or.inr (Or.inl h3))
  by_cases h4 : P4 x n
  · exact Or.inl (Or.inr (Or.inr h4))
  right
  dsimp only [P1, P2, P3, P4] at h1 h2 h3 h4
  push Not at h2 h3 h4
  exact ⟨h1, hmiss₁, h2, h3, h4.1, h4.2.1, h4.2.2⟩

/-- Density-one form of `thm_firstk`: for every base $g \ge 2$ and every $k(x) \to \infty$,
asymptotically $100\%$ of integers $1 \le n \le x$ have all $g$ base-$g$ digits appearing among
the first $k(x)$ (leftmost) digits of $s(n)$. -/
theorem thm_firstk_density_one {g : ℕ} (hg : 2 ≤ g) {k : ℝ → ℕ} (hk : Tendsto k atTop atTop) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ hasAllDigitsInFirstK g (k x) (Nat.sumProperDivisors n))).card : ℝ) / x)
      atTop (𝓝 1) :=
  tendsto_filter_density_one_of_not_zero (thm_firstk hg hk)

/-- For every base $g \ge 2$ and every $k(x) \to \infty$, asymptotically $100\%$ of integers
$1 \le n \le x$ have all $g$ base-$g$ digits appearing among the last $k(x)$ digits of $s(n)$,
and the same holds for the first $k(x)$ digits of $s(n)$. -/
theorem thm_firstlastk {g : ℕ} (hg : 2 ≤ g) {k : ℝ → ℕ} (hk : Tendsto k atTop atTop) :
    (Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ hasAllDigitsInLastK g (k x) (Nat.sumProperDivisors n))).card : ℝ) / x)
      atTop (𝓝 1)) ∧
    (Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ hasAllDigitsInFirstK g (k x) (Nat.sumProperDivisors n))).card : ℝ) / x)
      atTop (𝓝 1)) :=
  ⟨thm_lastk_density_one hg hk, thm_firstk_density_one hg hk⟩

/-- Joint density-one form of `thm_firstlastk`: for every base $g \ge 2$ and every
$k(x) \to \infty$, asymptotically $100\%$ of integers $1 \le n \le x$ have all $g$ base-$g$ digits
simultaneously among the last $k(x)$ digits and among the first $k(x)$ digits of $s(n)$. -/
theorem thm_firstlastk_joint {g : ℕ} (hg : 2 ≤ g) {k : ℝ → ℕ} (hk : Tendsto k atTop atTop) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ hasAllDigitsInLastK g (k x) (Nat.sumProperDivisors n) ∧
          hasAllDigitsInFirstK g (k x) (Nat.sumProperDivisors n))).card : ℝ) / x)
      atTop (𝓝 1) := by
  refine tendsto_filter_density_one_of_not_zero ?_
  refine tendsto_filter_card_div_zero_of_imp_or
    (Q := fun x n ↦ ¬ hasAllDigitsInLastK g (k x) (Nat.sumProperDivisors n))
    (R := fun x n ↦ ¬ hasAllDigitsInFirstK g (k x) (Nat.sumProperDivisors n))
    (Filter.Eventually.of_forall fun _ _ _ h ↦ not_and_or.mp h)
    (thm_lastk hg hk) (thm_firstk hg hk)

end Papers.arxiv_2607_18981
