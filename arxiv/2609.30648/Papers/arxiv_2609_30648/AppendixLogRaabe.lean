module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamer Oraby, András Telcs, "Random walk in
   a non-homogeneous random environment on some random trees and the non-negative integers",
   arXiv:2609.30648, https://arxiv.org/abs/2609.30648. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Papers.arxiv_2609_30648.AppendixLimits

import PaperLib.Analysis.Asymptotics.Karamata
import PaperLib.Analysis.SpecificLimits.StolzCesaro
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Log

/-!
# Logarithmic Growth, Raabe Asymptotics, and Discrete Regular Variation

This module formalizes the second half of the Appendix of Oraby and Telcs (`arXiv:2609.30648v1`,
lines 694–878) under standard Lean axioms: finite and infinite logarithmic limit laws for
1-indexed partial sums $\widehat{S}_n = \sum_{k=1}^n X_k$ and remainders
$\widehat{R}_n = \sum_{k=n}^\infty X_k$, Raabe-type ratio asymptotics with counterexamples and
sharp repairs, power-weighted partial-sum and tail variants, and discrete Karamata regular
variation for partial sums.

## Main declarations

- `Papers.«arxiv-2609.30648».tendsto_partialSum1_of_summable`,
  `Papers.«arxiv-2609.30648».summable_of_eventually_eq_zero_or_log_div_le`: 1-indexed partial-sum
  and logarithmic summability primitives.
- `Papers.«arxiv-2609.30648».tendsto_partialSum1_atTop_and_log_div_of_gt_neg_one`,
  `Papers.«arxiv-2609.30648».ae_tendsto_partialSum1_atTop_and_log_div_of_gt_neg_one`,
  `Papers.«arxiv-2609.30648».summable_and_tendsto_log_tailSum1_div_of_lt_neg_one`,
  `Papers.«arxiv-2609.30648».ae_summable_and_tendsto_log_tailSum1_div_of_lt_neg_one`,
  `Papers.«arxiv-2609.30648».tendsto_log_partialSum1_div_of_eq_neg_one`,
  `Papers.«arxiv-2609.30648».ae_tendsto_log_partialSum1_div_of_eq_neg_one`: finite logarithmic
  limit laws (`\label{limitlaws3}`).
- `Papers.«arxiv-2609.30648».tendsto_partialSum1_atTop_and_log_div_atTop`,
  `Papers.«arxiv-2609.30648».ae_tendsto_partialSum1_atTop_and_log_div_atTop`,
  `Papers.«arxiv-2609.30648».summable_of_log_div_tendsto_atBot`,
  `Papers.«arxiv-2609.30648».summable_and_tendsto_log_tailSum1_div_atBot`,
  `Papers.«arxiv-2609.30648».ae_summable_and_tendsto_log_tailSum1_div_atBot`,
  `Papers.«arxiv-2609.30648».tendsto_partialSum1_atTop_and_log_div_of_gt_neg_one_ereal`,
  `Papers.«arxiv-2609.30648».summable_and_tendsto_log_tailSum1_div_of_lt_neg_one_ereal`: infinite
  and unified `EReal` logarithmic limit laws (`\label{limitlaws4}`).
- `Papers.«arxiv-2609.30648».not_tendsto_raabe_of_ratio_one_and_log_div`,
  `Papers.«arxiv-2609.30648».not_tendsto_mul_div_partialSum1_of_ratio_one_and_log_div`,
  `Papers.«arxiv-2609.30648».not_tendsto_mul_div_tailSum1_of_ratio_one_and_log_div`,
  `Papers.«arxiv-2609.30648».tendsto_ratio_one_and_log_div_of_raabe`,
  `Papers.«arxiv-2609.30648».tendsto_mul_div_partialSum1_of_raabe`,
  `Papers.«arxiv-2609.30648».summable_and_tendsto_mul_div_tailSum1_of_raabe`: counterexamples and
  sharp Raabe repairs (`\label{limitlaws5}`).
- `Papers.«arxiv-2609.30648».tendsto_rpow_one_add_mul_div_sum_Icc_of_raabe`,
  `Papers.«arxiv-2609.30648».tendsto_rpow_one_add_mul_div_sum_Icc_of_raabe_nonneg`,
  `Papers.«arxiv-2609.30648».tendsto_rpow_one_sub_mul_div_tsum_of_raabe`,
  `Papers.«arxiv-2609.30648».tendsto_rpow_one_sub_mul_div_tsum_of_raabe_nonneg`,
  `Papers.«arxiv-2609.30648».not_tendsto_inv_sq_tail_remark9_formula`: power-weighted Raabe
  asymptotics and sign counterexample.
- `Papers.«arxiv-2609.30648».tendsto_mul_div_partialSum1_rpow_mul_of_isSlowlyVarying`,
  `Papers.«arxiv-2609.30648».isRegularlyVarying_partialSum1_rpow_mul_of_isSlowlyVarying`,
  `Papers.«arxiv-2609.30648».tendsto_mul_div_partialSum1_of_isRegularlyVarying_natFloor`,
  `Papers.«arxiv-2609.30648».isRegularlyVarying_partialSum1_natFloor`,
  `Papers.«arxiv-2609.30648».isRegularlyVarying_partialSum1_natFloor_of_nonneg`: discrete
  Karamata regular variation for partial sums.

## Source correspondence

Corresponds to `main__1_.tex` (`arXiv:2609.30648v1`, lines
694–878): `\label{limitlaws3}` (lines 698–714), `\label{limitlaws4}` (lines 814–826),
`\label{limitlaws5}` (lines 851–858), and the two concluding remarks (lines 872–878).

## Formalization notes

- In `\label{limitlaws5}` (`main__1_.tex:851–858`), $a_{n+1} / a_n \to 1$ and
  $\log a_n / \log n \to L$ do not imply Raabe's limit $n (a_{n+1} / a_n - 1) \to L$ in part (a)
  (the proof applies `\label{limitlawsb3}` in reverse; disproved in
  `not_tendsto_raabe_of_ratio_one_and_log_div`), nor do they imply parts (b) or (c) without extra
  regularity (disproved by a dyadic sawtooth modulation in
  `not_tendsto_mul_div_partialSum1_of_ratio_one_and_log_div` and
  `not_tendsto_mul_div_tailSum1_of_ratio_one_and_log_div`). Conversely, Raabe's condition
  $n (a_{n+1} / a_n - 1) \to L$ implies $a_{n+1} / a_n \to 1$, $\log a_n / \log n \to L$
  (`tendsto_ratio_one_and_log_div_of_raabe`), and parts (b) and (c)
  (`tendsto_mul_div_partialSum1_of_raabe`, `summable_and_tendsto_mul_div_tailSum1_of_raabe`);
  Karamata regular variation also yields part (b) for $L > -1$
  (`tendsto_mul_div_partialSum1_of_isRegularlyVarying_natFloor`).
- In the remark at `main__1_.tex:873`, for $L < -1$ and $c \ge 0$ (or $L - c < -1$), the weighted
  tail limit under Raabe's condition is $-1 + c - L$ (`tendsto_rpow_one_sub_mul_div_tsum_of_raabe`)
  rather than $-1 - c - L$ (disproved for $a_n = n^{-2}$ and $c = 1$ in
  `not_tendsto_inv_sq_tail_remark9_formula`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology Asymptotics

namespace Papers.arxiv_2609_30648

/-! ### Preliminary helpers on 1-indexed sums and logarithmic power bounds -/

/-- If $\sum_{k=0}^\infty x_{k+1}$ is summable, then the 1-indexed partial sums `partialSum1 x`
converge to `tailSum1 x 1`. -/
theorem tendsto_partialSum1_of_summable {x : ℕ → ℝ}
    (hs : Summable (fun k : ℕ ↦ x (k + 1))) :
    Tendsto (partialSum1 x) atTop (𝓝 (tailSum1 x 1)) := by
  rw [tailSum1_apply]
  refine hs.hasSum.tendsto_sum_nat.congr fun n ↦ ?_
  rw [partialSum1_apply]
  refine Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ by simp at hk ⊢; omega)
    (fun _ _ _ _ h ↦ by omega) (fun m hm ↦ ⟨m - 1, by simp at hm ⊢; omega, by simp at hm; omega⟩)
    (fun _ _ ↦ rfl)

private lemma summable_shift_of_summable_succ {x : ℕ → ℝ}
    (hs : Summable (fun k : ℕ ↦ x (k + 1))) {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun k : ℕ ↦ x (k + n)) :=
  ((_root_.summable_nat_add_iff (n - 1)).mpr hs).congr fun k ↦ congrArg x (by omega)

private lemma eventually_pos_of_log_div_eventually_ne_zero {x : ℕ → ℝ}
    (hx_nonneg : ∀ n ≥ 1, 0 ≤ x n)
    (hne : ∀ᶠ n : ℕ in atTop, Real.log (x n) / Real.log n ≠ 0) :
    ∀ᶠ n : ℕ in atTop, 0 < x n := by
  filter_upwards [eventually_ge_atTop 1, hne] with n hn h0
  exact lt_of_le_of_ne (hx_nonneg n hn) fun hxz ↦ h0 (by simp [← hxz])

private lemma rpow_le_of_le_log_div {y a : ℝ} {k : ℕ} (hk : 2 ≤ k) (hy : 0 < y)
    (hle : a ≤ Real.log y / Real.log k) :
    (k : ℝ) ^ a ≤ y := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hlog : 0 < Real.log (k : ℝ) := Real.log_pos hk1
  rw [← Real.exp_log hy, Real.rpow_def_of_pos (zero_lt_one.trans hk1)]
  exact Real.exp_le_exp.mpr ((mul_comm (Real.log (k : ℝ)) a) ▸ (le_div_iff₀ hlog).mp hle)

private lemma le_rpow_of_log_div_le {y b : ℝ} {k : ℕ} (hk : 2 ≤ k) (hy : 0 < y)
    (hle : Real.log y / Real.log k ≤ b) :
    y ≤ (k : ℝ) ^ b := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hlog : 0 < Real.log (k : ℝ) := Real.log_pos hk1
  rw [← Real.exp_log hy, Real.rpow_def_of_pos (zero_lt_one.trans hk1)]
  exact Real.exp_le_exp.mpr ((mul_comm (Real.log (k : ℝ)) b) ▸ (div_le_iff₀ hlog).mp hle)

private lemma split_sum_Icc {N n : ℕ} (hNn : N ≤ n) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ k ∈ Finset.Icc 1 N, f k + ∑ k ∈ Finset.Ioc N n, f k := by
  rw [show Finset.Icc 1 n = Finset.Icc 1 N ∪ Finset.Ioc N n by ext k; simp; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by simp at hk1 hk2; omega)]

private lemma tendsto_atTop_and_log_add_sum_Icc_rpow_div {β : ℝ} (hβ : -1 < β) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c + ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ β) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ Real.log (c + ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ β) / Real.log n)
        atTop (𝓝 (β + 1)) := by
  have hβ1 : 0 < β + 1 := by linarith
  have hrpow_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (β + 1)) atTop atTop :=
    (tendsto_rpow_atTop hβ1).comp tendsto_natCast_atTop_atTop
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let g : ℕ → ℝ := fun n ↦ c + ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ β
  have hquot : Tendsto (fun n : ℕ ↦ g n / (n : ℝ) ^ (β + 1)) atTop (𝓝 (1 / (β + 1))) := by
    have hsum := ((tendsto_const_nhds (x := c)).div_atTop hrpow_top).add
      (tendsto_sum_Icc_rpow_div hβ)
    rw [zero_add] at hsum
    exact hsum.congr fun n ↦ (add_div c _ _).symm
  have hg_top : Tendsto g atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hrpow_top.const_mul_atTop (by positivity :
      0 < (1 / (β + 1)) / 2))
    filter_upwards [eventually_ge_atTop 1,
      hquot.eventually (lt_mem_nhds (half_lt_self (one_div_pos.mpr hβ1)))] with n hn hgt
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)).mp hgt.le
  refine ⟨hg_top, ?_⟩
  have hlog_q : Tendsto (fun n : ℕ ↦ Real.log (g n / (n : ℝ) ^ (β + 1)) / Real.log n + (β + 1))
      atTop (𝓝 (β + 1)) := by
    simpa [zero_add] using
      ((hquot.log (one_div_pos.mpr hβ1).ne').div_atTop hlog_top).add tendsto_const_nhds
  refine hlog_q.congr' ?_
  filter_upwards [eventually_ge_atTop 2,
    hquot.eventually (lt_mem_nhds (one_div_pos.mpr hβ1))] with n hn hqp
  have hn_pos : (0 : ℝ) < n := by positivity
  have hrp : 0 < (n : ℝ) ^ (β + 1) := Real.rpow_pos_of_pos hn_pos _
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_eq : Real.log (g n) = Real.log (g n / (n : ℝ) ^ (β + 1)) + (β + 1) * Real.log n := by
    have h := Real.log_mul hqp.ne' hrp.ne'
    rwa [div_mul_cancel₀ _ hrp.ne', Real.log_rpow hn_pos] at h
  have hgoal : Real.log (g n / (n : ℝ) ^ (β + 1)) / Real.log n + (β + 1) =
      Real.log (g n) / Real.log n := by
    rw [hlog_eq]
    field_simp [hlog_pos.ne']
  exact hgoal

private lemma tendsto_log_tsum_rpow_div {β : ℝ} (hβ : β < -1) :
    Tendsto (fun n : ℕ ↦ Real.log (∑' k : ℕ, ((k + n : ℕ) : ℝ) ^ β) / Real.log n)
      atTop (𝓝 (β + 1)) := by
  have hlim_pos : 0 < -1 / (β + 1) := div_pos_of_neg_of_neg neg_one_lt_zero (by linarith)
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let q : ℕ → ℝ := fun n ↦ (∑' k : ℕ, ((k + n : ℕ) : ℝ) ^ β) / (n : ℝ) ^ (β + 1)
  have hq : Tendsto q atTop (𝓝 (-1 / (β + 1))) := tendsto_tsum_rpow_div hβ
  have hlog_q : Tendsto (fun n : ℕ ↦ Real.log (q n) / Real.log n + (β + 1))
      atTop (𝓝 (β + 1)) := by
    simpa [zero_add] using ((hq.log hlim_pos.ne').div_atTop hlog_top).add tendsto_const_nhds
  refine hlog_q.congr' ?_
  filter_upwards [eventually_ge_atTop 2, hq.eventually (lt_mem_nhds hlim_pos)] with n hn hqp
  have hn_pos : (0 : ℝ) < n := by positivity
  have hrp : 0 < (n : ℝ) ^ (β + 1) := Real.rpow_pos_of_pos hn_pos _
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_eq : Real.log (∑' k : ℕ, ((k + n : ℕ) : ℝ) ^ β) =
      Real.log (q n) + (β + 1) * Real.log n := by
    have h := Real.log_mul hqp.ne' hrp.ne'
    rwa [div_mul_cancel₀ _ hrp.ne', Real.log_rpow hn_pos] at h
  rw [hlog_eq, add_div, mul_div_cancel_right₀ _ hlog_pos.ne']

private lemma eventually_add_sum_Icc_rpow_le_partialSum1 {x : ℕ → ℝ} {β : ℝ}
    (hx_pos : ∀ᶠ n : ℕ in atTop, 0 < x n)
    (hlo : ∀ᶠ n : ℕ in atTop, β ≤ Real.log (x n) / Real.log n) :
    ∃ c : ℝ, ∀ᶠ n : ℕ in atTop, c + ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ β ≤ partialSum1 x n := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hx_pos.and hlo)
  let N : ℕ := max N₀ 2
  refine ⟨partialSum1 x N - ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ β,
    (eventually_ge_atTop N).mono fun n hn ↦ ?_⟩
  simp only [partialSum1_apply]
  have hx := split_sum_Icc hn x
  have h1 := split_sum_Icc hn (fun k : ℕ ↦ (k : ℝ) ^ β)
  have h2 : ∑ k ∈ Finset.Ioc N n, (k : ℝ) ^ β ≤ ∑ k ∈ Finset.Ioc N n, x k :=
    Finset.sum_le_sum fun k hk ↦
      rpow_le_of_le_log_div ((le_max_right N₀ 2).trans (Finset.mem_Ioc.mp hk).1.le)
        (hN₀ k ((le_max_left N₀ 2).trans (Finset.mem_Ioc.mp hk).1.le)).1
        (hN₀ k ((le_max_left N₀ 2).trans (Finset.mem_Ioc.mp hk).1.le)).2
  linarith

private lemma eventually_partialSum1_le_add_sum_Icc_rpow {x : ℕ → ℝ} {β : ℝ}
    (hx_pos : ∀ᶠ n : ℕ in atTop, 0 < x n)
    (hhi : ∀ᶠ n : ℕ in atTop, Real.log (x n) / Real.log n ≤ β) :
    ∃ c : ℝ, ∀ᶠ n : ℕ in atTop, partialSum1 x n ≤ c + ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ β := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hx_pos.and hhi)
  let N : ℕ := max N₀ 2
  refine ⟨partialSum1 x N, (eventually_ge_atTop N).mono fun n hn ↦ ?_⟩
  simp only [partialSum1_apply]
  have hx := split_sum_Icc hn x
  have h1 := split_sum_Icc hn (fun k : ℕ ↦ (k : ℝ) ^ β)
  have h1_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ β := Finset.sum_nonneg fun k _ ↦ by positivity
  have h2 : ∑ k ∈ Finset.Ioc N n, x k ≤ ∑ k ∈ Finset.Ioc N n, (k : ℝ) ^ β :=
    Finset.sum_le_sum fun k hk ↦
      le_rpow_of_log_div_le ((le_max_right N₀ 2).trans (Finset.mem_Ioc.mp hk).1.le)
        (hN₀ k ((le_max_left N₀ 2).trans (Finset.mem_Ioc.mp hk).1.le)).1
        (hN₀ k ((le_max_left N₀ 2).trans (Finset.mem_Ioc.mp hk).1.le)).2
  linarith

private lemma eventually_tsum_rpow_le_tailSum1 {x : ℕ → ℝ} {β : ℝ}
    (hx_pos : ∀ᶠ n : ℕ in atTop, 0 < x n)
    (hx_sum : Summable (fun k : ℕ ↦ x (k + 1)))
    (hβ : β < -1)
    (hlo : ∀ᶠ n : ℕ in atTop, β ≤ Real.log (x n) / Real.log n) :
    ∀ᶠ n : ℕ in atTop, (∑' k : ℕ, ((k + n : ℕ) : ℝ) ^ β) ≤ tailSum1 x n := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hx_pos.and hlo)
  refine (eventually_ge_atTop (max N₀ 2)).mono fun n hn ↦ ?_
  have hn1 : 1 ≤ n := by have := le_max_right N₀ 2; omega
  rw [tailSum1_apply]
  refine (summable_shift_of_summable_succ (x := fun m : ℕ ↦ (m : ℝ) ^ β)
      (summable_nat_add_one_rpow hβ) hn1).tsum_le_tsum (fun k ↦ ?_)
      (summable_shift_of_summable_succ hx_sum hn1)
  have hkN₀ : N₀ ≤ k + n := ((le_max_left N₀ 2).trans hn).trans (Nat.le_add_left n k)
  have hk2 : 2 ≤ k + n := ((le_max_right N₀ 2).trans hn).trans (Nat.le_add_left n k)
  exact rpow_le_of_le_log_div hk2 (hN₀ (k + n) hkN₀).1 (hN₀ (k + n) hkN₀).2

private lemma eventually_tailSum1_le_tsum_rpow {x : ℕ → ℝ} {β : ℝ}
    (hx_pos : ∀ᶠ n : ℕ in atTop, 0 < x n)
    (hx_sum : Summable (fun k : ℕ ↦ x (k + 1)))
    (hβ : β < -1)
    (hhi : ∀ᶠ n : ℕ in atTop, Real.log (x n) / Real.log n ≤ β) :
    ∀ᶠ n : ℕ in atTop, tailSum1 x n ≤ ∑' k : ℕ, ((k + n : ℕ) : ℝ) ^ β := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hx_pos.and hhi)
  refine (eventually_ge_atTop (max N₀ 2)).mono fun n hn ↦ ?_
  have hn1 : 1 ≤ n := by have := le_max_right N₀ 2; omega
  rw [tailSum1_apply]
  refine (summable_shift_of_summable_succ hx_sum hn1).tsum_le_tsum (fun k ↦ ?_)
    (summable_shift_of_summable_succ (x := fun m : ℕ ↦ (m : ℝ) ^ β)
      (summable_nat_add_one_rpow hβ) hn1)
  have hkN₀ : N₀ ≤ k + n := ((le_max_left N₀ 2).trans hn).trans (Nat.le_add_left n k)
  have hk2 : 2 ≤ k + n := ((le_max_right N₀ 2).trans hn).trans (Nat.le_add_left n k)
  exact le_rpow_of_log_div_le hk2 (hN₀ (k + n) hkN₀).1 (hN₀ (k + n) hkN₀).2

/-! ### Lemma 9: Finite logarithmic limit laws for partial sums and remainders -/

/-- Deterministic Lemma 9(1): if $x_n > 0$ eventually and $\log x_n / \log n \to L > -1$, then
$\widehat{S}_n \to +\infty$ and $\log \widehat{S}_n / \log n \to L + 1$. Eventual strict positivity
guards against Lean's totalization `Real.log 0 = 0` at $L = 0$. -/
theorem tendsto_partialSum1_atTop_and_log_div_of_gt_neg_one {x : ℕ → ℝ} {L : ℝ}
    (hx_pos : ∀ᶠ n in atTop, 0 < x n)
    (hL : -1 < L)
    (hlim : Tendsto (fun n : ℕ ↦ Real.log (x n) / Real.log n) atTop (𝓝 L)) :
    Tendsto (partialSum1 x) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ Real.log (partialSum1 x n) / Real.log n) atTop (𝓝 (L + 1)) := by
  have h_div : Tendsto (partialSum1 x) atTop atTop := by
    obtain ⟨c₀, hc₀⟩ := eventually_add_sum_Icc_rpow_le_partialSum1 hx_pos
      ((hlim.eventually (lt_mem_nhds (by linarith : (L - 1) / 2 < L))).mono fun _ h ↦ h.le)
    exact tendsto_atTop_mono' atTop hc₀
      (tendsto_atTop_and_log_add_sum_Icc_rpow_div (by linarith : -1 < (L - 1) / 2) c₀).1
  refine ⟨h_div, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  let δ : ℝ := min (ε / 2) ((L + 1) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by linarith)
  have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hlo_gt : -1 < L - δ := by linarith [min_le_right (ε / 2) ((L + 1) / 2)]
  obtain ⟨cLo, h_le_lo⟩ := eventually_add_sum_Icc_rpow_le_partialSum1 hx_pos
    ((hlim.eventually (lt_mem_nhds (by linarith : L - δ < L))).mono fun _ h ↦ h.le)
  obtain ⟨cHi, h_le_hi⟩ := eventually_partialSum1_le_add_sum_Icc_rpow hx_pos
    ((hlim.eventually (gt_mem_nhds (by linarith : L < L + δ))).mono fun _ h ↦ h.le)
  obtain ⟨hLo_top, hLo_log⟩ := tendsto_atTop_and_log_add_sum_Icc_rpow_div hlo_gt cLo
  obtain ⟨_, hHi_log⟩ := tendsto_atTop_and_log_add_sum_Icc_rpow_div (by linarith : -1 < L + δ) cHi
  refine eventually_atTop.mp ?_
  filter_upwards [eventually_ge_atTop 2, h_le_lo, h_le_hi, hLo_top.eventually_gt_atTop 0,
    hLo_log.eventually (lt_mem_nhds (by linarith : L + 1 - ε < L - δ + 1)),
    hHi_log.eventually (gt_mem_nhds (by linarith : L + δ + 1 < L + 1 + ε))]
    with n hn hlo hhi hLo_pos hLo_lt hHi_gt
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hSn_pos : 0 < partialSum1 x n := hLo_pos.trans_le hlo
  have h1 := hLo_lt.trans_le (div_le_div_of_nonneg_right (Real.log_le_log hLo_pos hlo) hlog_pos.le)
  have h2 := (div_le_div_of_nonneg_right (Real.log_le_log hSn_pos hhi) hlog_pos.le).trans_lt hHi_gt
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Almost-sure Lemma 9(1): if $X_n > 0$ eventually a.s. and $\log X_n / \log n \to L > -1$ a.s.,
then $\widehat{S}_n \to +\infty$ a.s. and $\log \widehat{S}_n / \log n \to L + 1$ a.s. -/
theorem ae_tendsto_partialSum1_atTop_and_log_div_of_gt_neg_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {L : ℝ}
    (hX_pos : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, 0 < X n ω)
    (hL : -1 < L)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Real.log (X n ω) / Real.log n) atTop (𝓝 L)) :
    (∀ᵐ ω ∂P, Tendsto (partialSum1 (fun k ↦ X k ω)) atTop atTop) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Real.log (partialSum1 (fun k ↦ X k ω) n) / Real.log n)
        atTop (𝓝 (L + 1)) :=
  ⟨by filter_upwards [hX_pos, hlim] with ω hpos hl
      exact (tendsto_partialSum1_atTop_and_log_div_of_gt_neg_one hpos hL hl).1,
   by filter_upwards [hX_pos, hlim] with ω hpos hl
      exact (tendsto_partialSum1_atTop_and_log_div_of_gt_neg_one hpos hL hl).2⟩

/-- Summability from an eventual logarithmic upper bound $\log x_n / \log n \le \beta < -1$
(allowing $x_n = 0$ without strict positivity). -/
theorem summable_of_eventually_eq_zero_or_log_div_le {x : ℕ → ℝ} {β : ℝ}
    (hx_nonneg : ∀ n ≥ 1, 0 ≤ x n)
    (hβ : β < -1)
    (hle : ∀ᶠ n : ℕ in atTop, x n = 0 ∨ Real.log (x n) / Real.log n ≤ β) :
    Summable (fun k : ℕ ↦ x (k + 1)) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hle
  let N : ℕ := max N₀ 2
  have hN2 : 2 ≤ N := le_max_right N₀ 2
  have hN1 : 1 ≤ N := by omega
  have htail_rpow : Summable (fun k : ℕ ↦ ((k + N : ℕ) : ℝ) ^ β) :=
    summable_shift_of_summable_succ (x := fun m : ℕ ↦ (m : ℝ) ^ β)
      (summable_nat_add_one_rpow hβ) hN1
  have htail_x : Summable (fun k : ℕ ↦ x (k + N)) := by
    refine htail_rpow.of_nonneg_of_le (fun k ↦ hx_nonneg (k + N) (by omega)) fun k ↦ ?_
    rcases hN₀ (k + N) ((le_max_left N₀ 2).trans (Nat.le_add_left N k)) with hzero | hlog_le
    · rw [hzero]; positivity
    · rcases eq_or_lt_of_le (hx_nonneg (k + N) (by omega)) with hzero | hpos
      · rw [← hzero]; positivity
      · exact le_rpow_of_log_div_le (hN2.trans (Nat.le_add_left N k)) hpos hlog_le
  exact (_root_.summable_nat_add_iff (N - 1)).mp
    (htail_x.congr fun k ↦ congrArg x (by omega))

/-- Deterministic Lemma 9(2): if $x_n \ge 0$ for $n \ge 1$ and $\log x_n / \log n \to L < -1$,
then $\sum_{k=0}^\infty x_{k+1}$ is summable and $\log \widehat{R}_n / \log n \to L + 1$. -/
theorem summable_and_tendsto_log_tailSum1_div_of_lt_neg_one {x : ℕ → ℝ} {L : ℝ}
    (hx_nonneg : ∀ n ≥ 1, 0 ≤ x n)
    (hL : L < -1)
    (hlim : Tendsto (fun n : ℕ ↦ Real.log (x n) / Real.log n) atTop (𝓝 L)) :
    Summable (fun k : ℕ ↦ x (k + 1)) ∧
      Tendsto (fun n : ℕ ↦ Real.log (tailSum1 x n) / Real.log n) atTop (𝓝 (L + 1)) := by
  have hx_pos : ∀ᶠ n : ℕ in atTop, 0 < x n :=
    eventually_pos_of_log_div_eventually_ne_zero hx_nonneg
      (hlim.eventually_ne (by linarith : L ≠ 0))
  have hx_sum : Summable (fun k : ℕ ↦ x (k + 1)) :=
    summable_of_eventually_eq_zero_or_log_div_le hx_nonneg (by linarith : (L - 1) / 2 < -1)
      ((hlim.eventually (gt_mem_nhds (by linarith : L < (L - 1) / 2))).mono fun _ h ↦ Or.inr h.le)
  refine ⟨hx_sum, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  let δ : ℝ := min (ε / 2) ((-1 - L) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by linarith)
  have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hhi_lt : L + δ < -1 := by linarith [min_le_right (ε / 2) ((-1 - L) / 2)]
  have hlo_lt : L - δ < -1 := by linarith
  have h_le_lo := eventually_tsum_rpow_le_tailSum1 hx_pos hx_sum hlo_lt
    ((hlim.eventually (lt_mem_nhds (by linarith : L - δ < L))).mono fun _ h ↦ h.le)
  have h_le_hi := eventually_tailSum1_le_tsum_rpow hx_pos hx_sum hhi_lt
    ((hlim.eventually (gt_mem_nhds (by linarith : L < L + δ))).mono fun _ h ↦ h.le)
  refine eventually_atTop.mp ?_
  filter_upwards [eventually_ge_atTop 2, h_le_lo, h_le_hi,
    (tendsto_log_tsum_rpow_div hlo_lt).eventually
      (lt_mem_nhds (by linarith : L + 1 - ε < L - δ + 1)),
    (tendsto_log_tsum_rpow_div hhi_lt).eventually
      (gt_mem_nhds (by linarith : L + δ + 1 < L + 1 + ε))] with n hn hlo hhi hLo_lt hHi_gt
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hs_lo := summable_shift_of_summable_succ (x := fun m : ℕ ↦ (m : ℝ) ^ (L - δ))
    (summable_nat_add_one_rpow hlo_lt) (by omega : 1 ≤ n)
  have hts_pos : 0 < ∑' k : ℕ, ((k + n : ℕ) : ℝ) ^ (L - δ) := by
    have h0 := hs_lo.le_tsum 0 fun k _ ↦ by positivity
    rw [Nat.zero_add] at h0
    exact (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < n) _).trans_le h0
  have hRn_pos : 0 < tailSum1 x n := hts_pos.trans_le hlo
  have h1 := hLo_lt.trans_le (div_le_div_of_nonneg_right (Real.log_le_log hts_pos hlo) hlog_pos.le)
  have h2 := (div_le_div_of_nonneg_right (Real.log_le_log hRn_pos hhi) hlog_pos.le).trans_lt hHi_gt
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Almost-sure Lemma 9(2): if $X_n \ge 0$ for $n \ge 1$ a.s. and $\log X_n / \log n \to L < -1$
a.s., then $\sum_{k=0}^\infty X_{k+1}$ is summable a.s. and
$\log \widehat{R}_n / \log n \to L + 1$ a.s. -/
theorem ae_summable_and_tendsto_log_tailSum1_div_of_lt_neg_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {L : ℝ}
    (hX_nonneg : ∀ᵐ ω ∂P, ∀ n ≥ 1, 0 ≤ X n ω)
    (hL : L < -1)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Real.log (X n ω) / Real.log n) atTop (𝓝 L)) :
    (∀ᵐ ω ∂P, Summable (fun k : ℕ ↦ X (k + 1) ω)) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Real.log (tailSum1 (fun k ↦ X k ω) n) / Real.log n)
        atTop (𝓝 (L + 1)) :=
  ⟨by filter_upwards [hX_nonneg, hlim] with ω hnn hl
      exact (summable_and_tendsto_log_tailSum1_div_of_lt_neg_one hnn hL hl).1,
   by filter_upwards [hX_nonneg, hlim] with ω hnn hl
      exact (summable_and_tendsto_log_tailSum1_div_of_lt_neg_one hnn hL hl).2⟩

/-- Deterministic Lemma 9(3): if $x_n \ge 0$ for $n \ge 1$ and $\log x_n / \log n \to -1$, then
$\log \widehat{S}_n / \log n \to 0$. -/
theorem tendsto_log_partialSum1_div_of_eq_neg_one {x : ℕ → ℝ}
    (hx_nonneg : ∀ n ≥ 1, 0 ≤ x n)
    (hlim : Tendsto (fun n : ℕ ↦ Real.log (x n) / Real.log n) atTop (𝓝 (-1))) :
    Tendsto (fun n : ℕ ↦ Real.log (partialSum1 x n) / Real.log n) atTop (𝓝 0) := by
  have hx_pos : ∀ᶠ n : ℕ in atTop, 0 < x n :=
    eventually_pos_of_log_div_eventually_ne_zero hx_nonneg
      (hlim.eventually_ne (by norm_num : (-1 : ℝ) ≠ 0))
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hx_pos.and (eventually_ge_atTop 1))
  obtain ⟨hxm₀_pos, hm₀1⟩ := hm₀ m₀ le_rfl
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨cHi, h_le_hi⟩ := eventually_partialSum1_le_add_sum_Icc_rpow hx_pos
    ((hlim.eventually (gt_mem_nhds (by linarith : (-1 : ℝ) < -1 + ε / 2))).mono fun _ h ↦ h.le)
  have hLo_lim : Tendsto (fun n : ℕ ↦ Real.log (x m₀) / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  refine eventually_atTop.mp ?_
  filter_upwards [eventually_ge_atTop (max m₀ 2), h_le_hi,
    hLo_lim.eventually (lt_mem_nhds (neg_lt_zero.mpr hε)),
    (tendsto_atTop_and_log_add_sum_Icc_rpow_div (by linarith : -1 < -1 + ε / 2) cHi).2.eventually
      (gt_mem_nhds (by linarith : (-1 + ε / 2) + 1 < ε))] with n hn hhi hLo_lt hHi_gt
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by have := le_max_right m₀ 2; omega))
  have hSn_ge : x m₀ ≤ partialSum1 x n := by
    rw [partialSum1_apply]
    exact Finset.single_le_sum (fun k hk ↦ hx_nonneg k (Finset.mem_Icc.mp hk).1)
      (Finset.mem_Icc.mpr ⟨hm₀1, (le_max_left m₀ 2).trans hn⟩)
  have hSn_pos : 0 < partialSum1 x n := hxm₀_pos.trans_le hSn_ge
  have h1 := hLo_lt.trans_le (div_le_div_of_nonneg_right (Real.log_le_log hxm₀_pos hSn_ge)
    hlog_pos.le)
  have h2 := (div_le_div_of_nonneg_right (Real.log_le_log hSn_pos hhi) hlog_pos.le).trans_lt hHi_gt
  rw [Real.dist_eq, sub_zero]
  exact abs_lt.mpr ⟨h1, h2⟩

/-- Almost-sure Lemma 9(3): if $X_n \ge 0$ for $n \ge 1$ a.s. and $\log X_n / \log n \to -1$ a.s.,
then $\log \widehat{S}_n / \log n \to 0$ a.s. -/
theorem ae_tendsto_log_partialSum1_div_of_eq_neg_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX_nonneg : ∀ᵐ ω ∂P, ∀ n ≥ 1, 0 ≤ X n ω)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Real.log (X n ω) / Real.log n) atTop (𝓝 (-1))) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Real.log (partialSum1 (fun k ↦ X k ω) n) / Real.log n)
      atTop (𝓝 0) := by
  filter_upwards [hX_nonneg, hlim] with ω hnn hl
  exact tendsto_log_partialSum1_div_of_eq_neg_one hnn hl

/-! ### Lemma 10: Infinite and unified `EReal` logarithmic limit laws -/

private lemma tendsto_partialSum1_atTop_and_log_div_atTop_of_pos {x : ℕ → ℝ}
    (hx_pos : ∀ᶠ n : ℕ in atTop, 0 < x n)
    (hlim : Tendsto (fun n : ℕ ↦ Real.log (x n) / Real.log n) atTop atTop) :
    Tendsto (partialSum1 x) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ Real.log (partialSum1 x n) / Real.log n) atTop atTop := by
  have h_lower : ∀ B : ℝ, 0 < B →
      Tendsto (partialSum1 x) atTop atTop ∧
        ∀ᶠ n : ℕ in atTop, B ≤ Real.log (partialSum1 x n) / Real.log n := by
    intro B hB
    obtain ⟨c, hle_ev⟩ :=
      eventually_add_sum_Icc_rpow_le_partialSum1 hx_pos (hlim.eventually_ge_atTop B)
    obtain ⟨h_top, h_log⟩ :=
      tendsto_atTop_and_log_add_sum_Icc_rpow_div (by linarith : -1 < B) c
    refine ⟨tendsto_atTop_mono' atTop hle_ev h_top, ?_⟩
    filter_upwards [eventually_ge_atTop 2, hle_ev, h_top.eventually_gt_atTop 0,
      h_log.eventually (lt_mem_nhds (lt_add_one B))] with n hn hle hc_pos hgt
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    exact hgt.le.trans (div_le_div_of_nonneg_right (Real.log_le_log hc_pos hle) hlog_pos.le)
  refine ⟨(h_lower 1 zero_lt_one).1, tendsto_atTop.mpr fun M ↦ ?_⟩
  exact ((h_lower (max M 0 + 1) (by positivity)).2).mono fun _ hn ↦
    ((le_max_left M 0).trans (le_add_of_nonneg_right zero_le_one)).trans hn

/-- Deterministic Lemma 10(1): if $x_n \ge 0$ for $n \ge 1$ and $\log x_n / \log n \to +\infty$,
then $\widehat{S}_n \to +\infty$ and $\log \widehat{S}_n / \log n \to +\infty$. -/
theorem tendsto_partialSum1_atTop_and_log_div_atTop {x : ℕ → ℝ}
    (hx_nonneg : ∀ n ≥ 1, 0 ≤ x n)
    (hlim : Tendsto (fun n : ℕ ↦ Real.log (x n) / Real.log n) atTop atTop) :
    Tendsto (partialSum1 x) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ Real.log (partialSum1 x n) / Real.log n) atTop atTop :=
  tendsto_partialSum1_atTop_and_log_div_atTop_of_pos
    (eventually_pos_of_log_div_eventually_ne_zero hx_nonneg (hlim.eventually_ne_atTop 0)) hlim

/-- Almost-sure Lemma 10(1): if $X_n \ge 0$ for $n \ge 1$ a.s. and $\log X_n / \log n \to +\infty$
a.s., then $\widehat{S}_n \to +\infty$ a.s. and $\log \widehat{S}_n / \log n \to +\infty$ a.s. -/
theorem ae_tendsto_partialSum1_atTop_and_log_div_atTop {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX_nonneg : ∀ᵐ ω ∂P, ∀ n ≥ 1, 0 ≤ X n ω)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Real.log (X n ω) / Real.log n) atTop atTop) :
    (∀ᵐ ω ∂P, Tendsto (partialSum1 (fun k ↦ X k ω)) atTop atTop) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Real.log (partialSum1 (fun k ↦ X k ω) n) / Real.log n)
        atTop atTop :=
  ⟨by filter_upwards [hX_nonneg, hlim] with ω hnn hl
      exact (tendsto_partialSum1_atTop_and_log_div_atTop hnn hl).1,
   by filter_upwards [hX_nonneg, hlim] with ω hnn hl
      exact (tendsto_partialSum1_atTop_and_log_div_atTop hnn hl).2⟩

/-- Summability from $\log x_n / \log n \le -2$ (or $x_n = 0$) eventually. -/
theorem summable_of_log_div_tendsto_atBot {x : ℕ → ℝ}
    (hx_nonneg : ∀ n ≥ 1, 0 ≤ x n)
    (hle : ∀ᶠ n : ℕ in atTop, x n = 0 ∨ Real.log (x n) / Real.log n ≤ -2) :
    Summable (fun k : ℕ ↦ x (k + 1)) :=
  summable_of_eventually_eq_zero_or_log_div_le hx_nonneg (by norm_num : (-2 : ℝ) < -1) hle

/-- Deterministic Lemma 10(2): if $x_n \ge 0$ for $n \ge 1$ and $\log x_n / \log n \to -\infty$,
then $\sum_{k=0}^\infty x_{k+1}$ is summable and $\log \widehat{R}_n / \log n \to -\infty$. -/
theorem summable_and_tendsto_log_tailSum1_div_atBot {x : ℕ → ℝ}
    (hx_nonneg : ∀ n ≥ 1, 0 ≤ x n)
    (hlim : Tendsto (fun n : ℕ ↦ Real.log (x n) / Real.log n) atTop atBot) :
    Summable (fun k : ℕ ↦ x (k + 1)) ∧
      Tendsto (fun n : ℕ ↦ Real.log (tailSum1 x n) / Real.log n) atTop atBot := by
  have hx_pos : ∀ᶠ n : ℕ in atTop, 0 < x n :=
    eventually_pos_of_log_div_eventually_ne_zero hx_nonneg (hlim.eventually_ne_atBot 0)
  have hx_sum : Summable (fun k : ℕ ↦ x (k + 1)) :=
    summable_of_log_div_tendsto_atBot hx_nonneg
      ((hlim.eventually_le_atBot (-2)).mono fun _ h ↦ Or.inr h)
  refine ⟨hx_sum, tendsto_atBot.mpr fun B ↦ ?_⟩
  let β : ℝ := min B 0 - 2
  have hβ : β < -1 := by dsimp only [β]; linarith [min_le_right B 0]
  have hβ1_lt : β + 1 < B := by dsimp only [β]; linarith [min_le_left B 0]
  have h_le := eventually_tailSum1_le_tsum_rpow hx_pos hx_sum hβ (hlim.eventually_le_atBot β)
  filter_upwards [eventually_ge_atTop 2, hx_pos, h_le,
    (tendsto_log_tsum_rpow_div hβ).eventually (gt_mem_nhds hβ1_lt)] with n hn hxn hle hhi
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hs_x := summable_shift_of_summable_succ hx_sum (by omega : 1 ≤ n)
  have hRn_pos : 0 < tailSum1 x n := by
    rw [tailSum1_apply]
    have h0 := hs_x.le_tsum 0 fun k _ ↦ hx_nonneg (k + n) (by omega)
    rw [Nat.zero_add] at h0
    exact hxn.trans_le h0
  exact (div_le_div_of_nonneg_right (Real.log_le_log hRn_pos hle) hlog_pos.le).trans hhi.le

/-- Almost-sure Lemma 10(2): if $X_n \ge 0$ for $n \ge 1$ a.s. and $\log X_n / \log n \to -\infty$
a.s., then $\sum_{k=0}^\infty X_{k+1}$ is summable a.s. and
$\log \widehat{R}_n / \log n \to -\infty$ a.s. -/
theorem ae_summable_and_tendsto_log_tailSum1_div_atBot {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX_nonneg : ∀ᵐ ω ∂P, ∀ n ≥ 1, 0 ≤ X n ω)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Real.log (X n ω) / Real.log n) atTop atBot) :
    (∀ᵐ ω ∂P, Summable (fun k : ℕ ↦ X (k + 1) ω)) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Real.log (tailSum1 (fun k ↦ X k ω) n) / Real.log n)
        atTop atBot :=
  ⟨by filter_upwards [hX_nonneg, hlim] with ω hnn hl
      exact (summable_and_tendsto_log_tailSum1_div_atBot hnn hl).1,
   by filter_upwards [hX_nonneg, hlim] with ω hnn hl
      exact (summable_and_tendsto_log_tailSum1_div_atBot hnn hl).2⟩

/-- Unified `EReal` divergence law combining Lemmas 9(1) and 10(1): if $x_n > 0$ eventually and
`(Real.log (x n) / Real.log n : EReal) → α` with `-1 < α`, then $\widehat{S}_n \to +\infty$ and
`(Real.log (partialSum1 x n) / Real.log n : EReal) → α + 1`. -/
theorem tendsto_partialSum1_atTop_and_log_div_of_gt_neg_one_ereal {x : ℕ → ℝ} {α : EReal}
    (hx_pos : ∀ᶠ n in atTop, 0 < x n)
    (hα : (-1 : EReal) < α)
    (hlim : Tendsto (fun n : ℕ ↦ ((Real.log (x n) / Real.log n : ℝ) : EReal)) atTop (𝓝 α)) :
    Tendsto (partialSum1 x) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ ((Real.log (partialSum1 x n) / Real.log n : ℝ) : EReal))
        atTop (𝓝 (α + 1)) := by
  induction α using EReal.rec with
  | bot => exact absurd hα not_lt_bot
  | coe L =>
    have hL : -1 < L := EReal.coe_lt_coe_iff.mp (by simpa using hα)
    obtain ⟨h1, h2⟩ :=
      tendsto_partialSum1_atTop_and_log_div_of_gt_neg_one hx_pos hL (EReal.tendsto_coe.mp hlim)
    rw [show (L : EReal) + 1 = ((L + 1 : ℝ) : EReal) by norm_cast]
    exact ⟨h1, EReal.tendsto_coe.mpr h2⟩
  | top =>
    obtain ⟨h1, h2⟩ := tendsto_partialSum1_atTop_and_log_div_atTop_of_pos hx_pos
      (EReal.tendsto_coe_nhds_top_iff.mp hlim)
    rw [← EReal.coe_one, EReal.top_add_coe]
    exact ⟨h1, EReal.tendsto_coe_nhds_top_iff.mpr h2⟩

/-- Unified `EReal` summability and tail law combining Lemmas 9(2) and 10(2): if $x_n \ge 0$ for
$n \ge 1$ and `(Real.log (x n) / Real.log n : EReal) → α` with `α < -1`, then
$\sum_{k=0}^\infty x_{k+1}$ is summable and
`(Real.log (tailSum1 x n) / Real.log n : EReal) → α + 1`. -/
theorem summable_and_tendsto_log_tailSum1_div_of_lt_neg_one_ereal {x : ℕ → ℝ} {α : EReal}
    (hx_nonneg : ∀ n ≥ 1, 0 ≤ x n)
    (hα : α < (-1 : EReal))
    (hlim : Tendsto (fun n : ℕ ↦ ((Real.log (x n) / Real.log n : ℝ) : EReal)) atTop (𝓝 α)) :
    Summable (fun k : ℕ ↦ x (k + 1)) ∧
      Tendsto (fun n : ℕ ↦ ((Real.log (tailSum1 x n) / Real.log n : ℝ) : EReal))
        atTop (𝓝 (α + 1)) := by
  induction α using EReal.rec with
  | bot =>
    obtain ⟨h1, h2⟩ := summable_and_tendsto_log_tailSum1_div_atBot hx_nonneg
      (EReal.tendsto_coe_nhds_bot_iff.mp hlim)
    rw [EReal.bot_add]
    exact ⟨h1, EReal.tendsto_coe_nhds_bot_iff.mpr h2⟩
  | coe L =>
    have hL : L < -1 := EReal.coe_lt_coe_iff.mp (by simpa using hα)
    obtain ⟨h1, h2⟩ :=
      summable_and_tendsto_log_tailSum1_div_of_lt_neg_one hx_nonneg hL (EReal.tendsto_coe.mp hlim)
    rw [show (L : EReal) + 1 = ((L + 1 : ℝ) : EReal) by norm_cast]
    exact ⟨h1, EReal.tendsto_coe.mpr h2⟩
  | top => exact absurd hα not_top_lt

/-! ### Lemma 11: Discrepancy counterexamples and sharp Raabe repairs -/

/-- Counterexample to Lemma 11(a): $a_n = 1 + 1 / n$ for even $n$ and $a_n = 1$ for odd $n$
satisfies $a_n > 0$ for $n \ge 1$, $a_{n+1} / a_n \to 1$, and $\log a_n / \log n \to 0$, yet
$n (a_{n+1} / a_n - 1)$ does not converge to $0$. -/
theorem not_tendsto_raabe_of_ratio_one_and_log_div :
    let a : ℕ → ℝ := fun n ↦ if Even n then 1 + 1 / (n : ℝ) else 1
    (∀ n ≥ 1, 0 < a n) ∧
      Tendsto (fun n : ℕ ↦ a (n + 1) / a n) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ Real.log (a n) / Real.log n) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n : ℕ ↦ (n : ℝ) * (a (n + 1) / a n - 1)) atTop (𝓝 0) := by
  intro a
  have ha_pos : ∀ n ≥ 1, 0 < a n := fun n hn ↦ by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    by_cases he : Even n <;> simp only [a, he, ↓reduceIte] <;> positivity
  have ha_lim : Tendsto a atTop (𝓝 1) := by
    have hhi : Tendsto (fun n : ℕ ↦ 1 + 1 / (n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
      ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
      ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
    · by_cases he : Even n <;> simp only [a, he, ↓reduceIte]
      · linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
      · exact le_rfl
    · by_cases he : Even n <;> simp only [a, he, ↓reduceIte]
      · exact le_rfl
      · linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
  have hratio : Tendsto (fun n : ℕ ↦ a (n + 1) / a n) atTop (𝓝 1) := by
    have h := ((tendsto_add_atTop_iff_nat 1).mpr ha_lim).div ha_lim one_ne_zero
    rw [div_one] at h
    exact h.congr fun _ ↦ rfl
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (a n) / Real.log n) atTop (𝓝 0) := by
    have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    simpa using (ha_lim.log one_ne_zero).div_atTop hlog_top
  refine ⟨ha_pos, hratio, hlog, fun hbad ↦ ?_⟩
  have hsub := hbad.comp
    (tendsto_atTop.mpr fun M ↦ eventually_atTop.mpr ⟨M, fun k hk ↦ by omega⟩ :
      Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop)
  have hge : ∀ᶠ k : ℕ in atTop,
      (3 / 4 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) * (a (2 * k + 1 + 1) / a (2 * k + 1) - 1) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hnot_even : ¬ Even (2 * k + 1) := by rintro ⟨m, hm⟩; omega
    have heven_succ : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
    simp only [a, hnot_even, ↓reduceIte, heven_succ, div_one, add_sub_cancel_left]
    rw [mul_one_div, le_div_iff₀ (by positivity : (0 : ℝ) < (2 * k + 1 + 1 : ℕ))]
    push_cast
    have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  linarith [ge_of_tendsto hsub hge]

private noncomputable def dyadicSawtooth (n : ℕ) : ℝ :=
  if n = 0 then 1
  else if Even (Nat.log 2 n) then (n : ℝ) / (2 ^ Nat.log 2 n : ℝ)
  else 3 - (n : ℝ) / (2 ^ Nat.log 2 n : ℝ)

private lemma dyadicSawtooth_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ dyadicSawtooth n ∧ dyadicSawtooth n ≤ 2 := by
  have hn0 : n ≠ 0 := by omega
  have hpow_pos : (0 : ℝ) < (2 ^ Nat.log 2 n : ℝ) := by positivity
  have hq_lo : 1 ≤ (n : ℝ) / (2 ^ Nat.log 2 n : ℝ) :=
    (one_le_div hpow_pos).mpr (by exact_mod_cast Nat.pow_log_le_self 2 hn0)
  have hq_hi : (n : ℝ) / (2 ^ Nat.log 2 n : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hpow_pos]
    have hcast : (n : ℝ) < ((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two n
    push_cast [pow_succ] at hcast
    linarith
  by_cases he : Even (Nat.log 2 n) <;> simp only [dyadicSawtooth, hn0, ↓reduceIte, he]
  · exact ⟨hq_lo, hq_hi⟩
  · exact ⟨by linarith, by linarith⟩

private lemma dyadicSawtooth_abs_sub_succ {n : ℕ} (hn : 1 ≤ n) :
    |dyadicSawtooth (n + 1) - dyadicSawtooth n| ≤ 2 / (n : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have hn1_0 : n + 1 ≠ 0 := by omega
  set m : ℕ := Nat.log 2 n with hm_def
  have hlo : 2 ^ m ≤ n := Nat.pow_log_le_self 2 hn0
  have hhi : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  have hpow_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiff_eq : |dyadicSawtooth (n + 1) - dyadicSawtooth n| = 1 / (2 ^ m : ℝ) := by
    rcases lt_or_eq_of_le (by omega : n + 1 ≤ 2 ^ (m + 1)) with hlt | heq
    · have hlog_succ : Nat.log 2 (n + 1) = m :=
        (Nat.log_eq_iff (Or.inr ⟨one_lt_two, hn1_0⟩)).mpr ⟨by omega, hlt⟩
      by_cases he : Even m
      · simp only [dyadicSawtooth, hn1_0, hn0, ↓reduceIte, hlog_succ, ← hm_def, he]
        rw [show ((n + 1 : ℕ) : ℝ) / (2 ^ m : ℝ) - (n : ℝ) / (2 ^ m : ℝ) = 1 / (2 ^ m : ℝ) by
          push_cast; ring, abs_of_pos (by positivity)]
      · simp only [dyadicSawtooth, hn1_0, hn0, ↓reduceIte, hlog_succ, ← hm_def, he]
        rw [show (3 - ((n + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)) - (3 - (n : ℝ) / (2 ^ m : ℝ)) =
          -(1 / (2 ^ m : ℝ)) by push_cast; ring, abs_neg, abs_of_pos (by positivity)]
    · have hlog_succ : Nat.log 2 (n + 1) = m + 1 := by rw [heq, Nat.log_pow one_lt_two]
      have h1 : ((n + 1 : ℕ) : ℝ) = 2 * (2 ^ m : ℝ) := by
        have hcast : ((n + 1 : ℕ) : ℝ) = ((2 ^ (m + 1) : ℕ) : ℝ) := congrArg Nat.cast heq
        rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ] at hcast; linarith
      have hn_eq : (n : ℝ) = 2 * (2 ^ m : ℝ) - 1 := by push_cast at h1; linarith
      by_cases he : Even m
      · have hne_succ : ¬ Even (m + 1) := by rintro ⟨k, hk⟩; obtain ⟨j, hj⟩ := he; omega
        simp only [dyadicSawtooth, hn1_0, hn0, ↓reduceIte, hlog_succ, ← hm_def, he, hne_succ]
        rw [h1, hn_eq, pow_succ,
          show (3 - 2 * (2 ^ m : ℝ) / ((2 ^ m : ℝ) * 2)) - (2 * (2 ^ m : ℝ) - 1) / (2 ^ m : ℝ) =
            1 / (2 ^ m : ℝ) by field_simp [hpow_pos.ne']; ring, abs_of_pos (by positivity)]
      · have he_succ : Even (m + 1) := by
          rcases Nat.even_or_odd m with hm | ⟨k, hk⟩
          · exact absurd hm he
          · exact ⟨k + 1, by omega⟩
        simp only [dyadicSawtooth, hn1_0, hn0, ↓reduceIte, hlog_succ, ← hm_def, he, he_succ]
        rw [h1, hn_eq, pow_succ,
          show 2 * (2 ^ m : ℝ) / ((2 ^ m : ℝ) * 2) - (3 - (2 * (2 ^ m : ℝ) - 1) / (2 ^ m : ℝ)) =
            -(1 / (2 ^ m : ℝ)) by field_simp [hpow_pos.ne']; ring,
          abs_neg, abs_of_pos (by positivity)]
  rw [hdiff_eq, le_div_iff₀ hn_pos]
  have hlt : (n : ℝ) ≤ 2 * (2 ^ m : ℝ) := by
    have hcast : (n : ℝ) < ((2 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast hhi
    push_cast [pow_succ] at hcast; linarith
  calc 1 / (2 ^ m : ℝ) * (n : ℝ) ≤ 1 / (2 ^ m : ℝ) * (2 * (2 ^ m : ℝ)) :=
        mul_le_mul_of_nonneg_left hlt (by positivity)
    _ = 2 := by field_simp [hpow_pos.ne']

private lemma tendsto_dyadicSawtooth_ratio_and_log_div :
    Tendsto (fun n : ℕ ↦ dyadicSawtooth (n + 1) / dyadicSawtooth n) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ Real.log (dyadicSawtooth n) / Real.log n) atTop (𝓝 0) := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, ?_⟩
  · have h2 : Tendsto (fun n : ℕ ↦ 2 / (n : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
    refine eventually_atTop.mp ?_
    filter_upwards [eventually_ge_atTop 1, h2.eventually (gt_mem_nhds hε)] with n hn1 hlt
    have hlo := (dyadicSawtooth_bounds hn1).1
    have hpos : 0 < dyadicSawtooth n := zero_lt_one.trans_le hlo
    rw [Real.dist_eq, div_sub_one hpos.ne', abs_div, abs_of_pos hpos]
    calc |dyadicSawtooth (n + 1) - dyadicSawtooth n| / dyadicSawtooth n
        ≤ |dyadicSawtooth (n + 1) - dyadicSawtooth n| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hlo
      _ ≤ 2 / (n : ℝ) := by rw [div_one]; exact dyadicSawtooth_abs_sub_succ hn1
      _ < ε := hlt
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := Real.log 2)).div_atTop hlog_top)
      ((eventually_ge_atTop 2).mono fun n hn ↦ ?_) ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
    · exact div_nonneg (Real.log_nonneg (dyadicSawtooth_bounds (by omega)).1)
        (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).le
    · have hb := dyadicSawtooth_bounds (by omega : 1 ≤ n)
      exact div_le_div_of_nonneg_right (Real.log_le_log (zero_lt_one.trans_le hb.1) hb.2)
        (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).le

private lemma tendsto_two_pow_atTop : Tendsto (fun n : ℕ ↦ 2 ^ n) atTop atTop :=
  tendsto_atTop.mpr fun M ↦ eventually_atTop.mpr ⟨M, fun _ hn ↦ hn.trans Nat.lt_two_pow_self.le⟩

/-- Counterexample to Lemma 11(b) without Raabe's condition: there exists a positive sequence $a_n$
satisfying $a_{n+1} / a_n \to 1$ and $\log a_n / \log n \to 0 \ge -1$, yet
$n a_n / \widehat{S}_n$ does not converge to $1 + 0 = 1$. -/
theorem not_tendsto_mul_div_partialSum1_of_ratio_one_and_log_div :
    ∃ a : ℕ → ℝ, (∀ n ≥ 1, 0 < a n) ∧
      Tendsto (fun n : ℕ ↦ a (n + 1) / a n) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ Real.log (a n) / Real.log n) atTop (𝓝 0) ∧
      (-1 : ℝ) ≤ 0 ∧
      ¬ Tendsto (fun n : ℕ ↦ (n : ℝ) * a n / partialSum1 a n) atTop (𝓝 (1 + 0)) := by
  refine ⟨dyadicSawtooth, fun n hn ↦ zero_lt_one.trans_le (dyadicSawtooth_bounds hn).1,
    tendsto_dyadicSawtooth_ratio_and_log_div.1, tendsto_dyadicSawtooth_ratio_and_log_div.2,
    by norm_num, fun hbad ↦ ?_⟩
  let m : ℕ → ℕ := fun k ↦ 2 ^ (2 * k + 1)
  have hsub := hbad.comp (tendsto_two_pow_atTop.comp
    (tendsto_atTop.mpr fun M ↦ eventually_atTop.mpr ⟨M, fun k hk ↦ by omega⟩) :
      Tendsto m atTop atTop)
  have hge : ∀ᶠ k : ℕ in atTop,
      (16 / 15 : ℝ) ≤ (m k : ℝ) * dyadicSawtooth (m k) / partialSum1 dyadicSawtooth (m k) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hmk_pos : 0 < m k := by dsimp only [m]; positivity
    have hlog_mk : Nat.log 2 (m k) = 2 * k + 1 := Nat.log_pow one_lt_two (2 * k + 1)
    have hodd : ¬ Even (2 * k + 1) := by rintro ⟨j, hj⟩; omega
    have hval_mk : dyadicSawtooth (m k) = 2 := by
      simp only [dyadicSawtooth, hmk_pos.ne', ↓reduceIte, hlog_mk, hodd]
      dsimp only [m]; push_cast; rw [div_self (by positivity : (2 : ℝ) ^ (2 * k + 1) ≠ 0)]; norm_num
    let A : Finset ℕ := Finset.Ioc (2 ^ (2 * k)) (2 ^ (2 * k) + 2 ^ (2 * k - 1))
    have hA_sub : A ⊆ Finset.Icc 1 (m k) := fun j hj ↦ by
      rw [Finset.mem_Ioc] at hj
      have h1 : 1 ≤ 2 ^ (2 * k) := Nat.one_le_two_pow
      have hpow : 2 ^ (2 * k - 1) < 2 ^ (2 * k) := Nat.pow_lt_pow_right one_lt_two (by omega)
      have h2 : m k = 2 ^ (2 * k) + 2 ^ (2 * k) := by dsimp only [m]; rw [pow_succ]; ring
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsum_le : partialSum1 dyadicSawtooth (m k) ≤ (15 / 8 : ℝ) * (m k : ℝ) := by
      rw [partialSum1_apply, ← Finset.sum_sdiff hA_sub]
      have hA_bound : ∑ j ∈ A, dyadicSawtooth j ≤ (3 / 2 : ℝ) * (A.card : ℝ) := by
        calc ∑ j ∈ A, dyadicSawtooth j ≤ ∑ _j ∈ A, (3 / 2 : ℝ) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              rw [Finset.mem_Ioc] at hj
              have hj0 : j ≠ 0 := by have : 1 ≤ 2 ^ (2 * k) := Nat.one_le_two_pow; omega
              have hpow : 2 ^ (2 * k - 1) < 2 ^ (2 * k) :=
                Nat.pow_lt_pow_right one_lt_two (by omega)
              have hlj : Nat.log 2 j = 2 * k :=
                (Nat.log_eq_iff (Or.inr ⟨one_lt_two, hj0⟩)).mpr ⟨hj.1.le, by rw [pow_succ]; omega⟩
              have hev : Even (2 * k) := ⟨k, by ring⟩
              simp only [dyadicSawtooth, hj0, ↓reduceIte, hlj, hev]
              rw [div_le_iff₀ (by positivity)]
              have hj_real : (j : ℝ) ≤ (2 : ℝ) ^ (2 * k) + (2 : ℝ) ^ (2 * k - 1) := by
                exact_mod_cast hj.2
              have hp2 : (2 : ℝ) ^ (2 * k) = 2 * (2 : ℝ) ^ (2 * k - 1) := by
                conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ]
                ring
              linarith
          _ = (3 / 2 : ℝ) * (A.card : ℝ) := by simp [mul_comm]
      have hB_bound : ∑ j ∈ Finset.Icc 1 (m k) \ A, dyadicSawtooth j ≤
          2 * ((Finset.Icc 1 (m k) \ A).card : ℝ) := by
        calc ∑ j ∈ Finset.Icc 1 (m k) \ A, dyadicSawtooth j
            ≤ ∑ _j ∈ Finset.Icc 1 (m k) \ A, (2 : ℝ) :=
              Finset.sum_le_sum fun j hj ↦
                (dyadicSawtooth_bounds (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hj).1).1).2
          _ = 2 * ((Finset.Icc 1 (m k) \ A).card : ℝ) := by simp [mul_comm]
      have hcard_add : ((Finset.Icc 1 (m k) \ A).card : ℝ) + (A.card : ℝ) = (m k : ℝ) := by
        have hc := Finset.card_sdiff_add_card_eq_card hA_sub
        rw [Nat.card_Icc, Nat.add_sub_cancel] at hc; exact_mod_cast hc
      have hcard_A : (A.card : ℝ) = (m k : ℝ) / 4 := by
        rw [show A.card = 2 ^ (2 * k - 1) by simp [A]]; dsimp only [m]
        rw [show 2 * k + 1 = (2 * k - 1) + 2 by omega, pow_add]; push_cast; ring
      linarith
    have hSn_pos : 0 < partialSum1 dyadicSawtooth (m k) := by
      rw [partialSum1_apply]
      exact (zero_lt_one.trans_le (dyadicSawtooth_bounds le_rfl).1).trans_le
        (Finset.single_le_sum (fun j hj ↦
          (zero_lt_one.trans_le (dyadicSawtooth_bounds (Finset.mem_Icc.mp hj).1).1).le)
          (Finset.mem_Icc.mpr ⟨le_rfl, hmk_pos⟩))
    rw [hval_mk, le_div_iff₀ hSn_pos]
    have : (0 : ℝ) < m k := Nat.cast_pos.mpr hmk_pos
    nlinarith
  linarith [ge_of_tendsto hsub hge]

/-- Counterexample to Lemma 11(c) without Raabe's condition: there exists a positive sequence $b_n$
satisfying $b_{n+1} / b_n \to 1$ and $\log b_n / \log n \to -2 < -1$, yet
$n b_n / \widehat{R}_n$ does not converge to $-1 - (-2) = 1$. -/
theorem not_tendsto_mul_div_tailSum1_of_ratio_one_and_log_div :
    ∃ b : ℕ → ℝ, (∀ n ≥ 1, 0 < b n) ∧
      Tendsto (fun n : ℕ ↦ b (n + 1) / b n) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ Real.log (b n) / Real.log n) atTop (𝓝 (-2)) ∧
      (-2 : ℝ) < -1 ∧
      ¬ Tendsto (fun n : ℕ ↦ (n : ℝ) * b n / tailSum1 b n) atTop (𝓝 (-1 - (-2))) := by
  let b : ℕ → ℝ := fun n ↦ if n = 0 then 1 else dyadicSawtooth n / ((n : ℝ) ^ 2)
  have hb_pos : ∀ n ≥ 1, 0 < b n := fun n hn ↦ by
    have hn0 : n ≠ 0 := by omega
    simp only [b, hn0, ↓reduceIte]
    exact div_pos (zero_lt_one.trans_le (dyadicSawtooth_bounds hn).1)
      (pow_pos (Nat.cast_pos.mpr hn) 2)
  have hsq_ratio : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / (1 + 1 / (n : ℝ))) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))
        (by norm_num : (1 : ℝ) + 0 ≠ 0)
      rw [add_zero, div_one] at h; exact h.congr fun _ ↦ rfl
    have hsq := h1.pow 2; rw [one_pow] at hsq
    refine hsq.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hn_ne, hn1_ne]
  have hratio : Tendsto (fun n : ℕ ↦ b (n + 1) / b n) atTop (𝓝 1) := by
    have hprod := tendsto_dyadicSawtooth_ratio_and_log_div.1.mul hsq_ratio; rw [mul_one] at hprod
    refine hprod.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn0 : n ≠ 0 := by omega
    have hn1_0 : n + 1 ≠ 0 := by omega
    have hds_ne : dyadicSawtooth n ≠ 0 := (zero_lt_one.trans_le (dyadicSawtooth_bounds hn).1).ne'
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [b, hn0, hn1_0, ↓reduceIte]; field_simp [hds_ne, hn_ne, hn1_ne]
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (b n) / Real.log n) atTop (𝓝 (-2)) := by
    have hsub := tendsto_dyadicSawtooth_ratio_and_log_div.2.sub (tendsto_const_nhds (x := (2 : ℝ)))
    rw [zero_sub] at hsub
    refine hsub.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
    have hn0 : n ≠ 0 := by omega
    have hlp : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hds_pos : 0 < dyadicSawtooth n := zero_lt_one.trans_le (dyadicSawtooth_bounds (by omega)).1
    simp only [b, hn0, ↓reduceIte]
    rw [Real.log_div hds_pos.ne' (by positivity), Real.log_pow, sub_div]
    congr 1; push_cast; field_simp [hlp.ne']
  refine ⟨b, hb_pos, hratio, hlog, by norm_num, fun hbad ↦ ?_⟩
  have hb_sum := (summable_and_tendsto_log_tailSum1_div_of_lt_neg_one
    (fun n hn ↦ (hb_pos n hn).le) (by norm_num : (-2 : ℝ) < -1) hlog).1
  let m : ℕ → ℕ := fun k ↦ 2 ^ (2 * k + 2)
  have hsub := hbad.comp (tendsto_two_pow_atTop.comp
    (tendsto_atTop.mpr fun M ↦ eventually_atTop.mpr ⟨M, fun k hk ↦ by omega⟩) :
      Tendsto m atTop atTop)
  have hle : ∀ᶠ k : ℕ in atTop, (m k : ℝ) * b (m k) / tailSum1 b (m k) ≤ 64 / 67 := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    set M : ℕ := m k
    have hM_eq : M = 2 ^ (2 * k + 2) := rfl
    have hM_ge4 : 4 ≤ M :=
      hM_eq ▸ Nat.le_trans (by norm_num : 4 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hM0 : M ≠ 0 := by omega
    have hM_pos : (0 : ℝ) < M := by positivity
    have hM_cast : (M : ℝ) = (2 : ℝ) ^ (2 * k + 2) := by
      simpa using (congrArg Nat.cast hM_eq : (M : ℝ) = ((2 ^ (2 * k + 2) : ℕ) : ℝ))
    have hlog_M : Nat.log 2 M = 2 * k + 2 := by rw [hM_eq, Nat.log_pow one_lt_two]
    have hev_M : Even (2 * k + 2) := ⟨k + 1, by ring⟩
    have hb_M : (M : ℝ) * b M = 1 / (M : ℝ) := by
      simp only [b, hM0, ↓reduceIte, dyadicSawtooth, hlog_M, hev_M]
      rw [← hM_cast, div_self hM_pos.ne']; field_simp [hM_pos.ne']
    have hfin_le : ∑ d ∈ Finset.range (63 * M), b (d + M) ≤ tailSum1 b M := by
      rw [tailSum1_apply]
      exact (summable_shift_of_summable_succ hb_sum (by omega)).sum_le_tsum
        (Finset.range (63 * M)) fun d _ ↦ (hb_pos (d + M) (by omega)).le
    have hbase : (63 : ℝ) / (64 * (M : ℝ)) ≤
        ∑ d ∈ Finset.range (63 * M), 1 / ((d + M : ℕ) : ℝ) ^ 2 := by
      have htelesc : ∑ d ∈ Finset.range (63 * M),
          (1 / ((d + M : ℕ) : ℝ) - 1 / ((d + 1 + M : ℕ) : ℝ)) = 63 / (64 * (M : ℝ)) := by
        have h := Finset.sum_range_sub' (fun d : ℕ ↦ 1 / ((d + M : ℕ) : ℝ)) (63 * M)
        rw [Nat.zero_add] at h
        rw [h, show ((63 * M + M : ℕ) : ℝ) = 64 * (M : ℝ) by push_cast; ring]
        field_simp [hM_pos.ne']; ring
      rw [← htelesc]
      refine Finset.sum_le_sum fun d _ ↦ ?_
      have hd0 : (0 : ℝ) < (d + M : ℕ) := by positivity
      have hd1 : (0 : ℝ) < (d + 1 + M : ℕ) := by positivity
      rw [show 1 / ((d + M : ℕ) : ℝ) - 1 / ((d + 1 + M : ℕ) : ℝ) =
        1 / (((d + M : ℕ) : ℝ) * ((d + 1 + M : ℕ) : ℝ)) by
          field_simp [hd0.ne', hd1.ne']; push_cast; ring]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hle_succ : ((d + M : ℕ) : ℝ) ≤ ((d + 1 + M : ℕ) : ℝ) := by
        exact_mod_cast (by omega : d + M ≤ d + 1 + M)
      nlinarith
    let J : Finset ℕ := Finset.Ico (M / 2) M
    have hJ_sub : J ⊆ Finset.range (63 * M) := fun d hd ↦
      Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hd).2; omega)
    have hextra : (4 : ℝ) / (64 * (M : ℝ)) ≤
        ∑ d ∈ Finset.range (63 * M), (b (d + M) - 1 / ((d + M : ℕ) : ℝ) ^ 2) := by
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hJ_sub fun d _ _ ↦ ?_)
      · have heven_M2 : 2 * (M / 2) = M := by
          have : M = 2 * 2 ^ (2 * k + 1) := by rw [hM_eq, pow_succ]; ring
          omega
        have hcard_J : (J.card : ℝ) = (M : ℝ) / 2 := by
          rw [show J.card = M / 2 by simp [J]; omega]
          have hcast : (2 : ℝ) * ((M / 2 : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast heven_M2
          linarith
        calc (4 : ℝ) / (64 * (M : ℝ))
            = ((1 : ℝ) / (8 * (M : ℝ) ^ 2)) * (J.card : ℝ) := by
              rw [hcard_J]; field_simp [hM_pos.ne']; ring
          _ = ∑ _d ∈ J, (1 : ℝ) / (8 * (M : ℝ) ^ 2) := by simp [mul_comm]
          _ ≤ ∑ d ∈ J, (b (d + M) - 1 / ((d + M : ℕ) : ℝ) ^ 2) := by
              refine Finset.sum_le_sum fun d hd ↦ ?_
              rw [Finset.mem_Ico] at hd
              have hdM0 : d + M ≠ 0 := by omega
              have hdM_lt : d + M < 2 ^ (2 * k + 3) := by
                have : 2 ^ (2 * k + 3) = 2 * M := by rw [hM_eq, pow_succ]; ring
                omega
              have hlog_dM : Nat.log 2 (d + M) = 2 * k + 2 :=
                (Nat.log_eq_iff (Or.inr ⟨one_lt_two, hdM0⟩)).mpr ⟨by rw [← hM_eq]; omega, hdM_lt⟩
              simp only [b, hdM0, ↓reduceIte, dyadicSawtooth, hlog_dM, hev_M]
              have hhalf_le : (3 / 2 : ℝ) ≤ ((d + M : ℕ) : ℝ) / (2 ^ (2 * k + 2) : ℝ) := by
                rw [le_div_iff₀ (by positivity), ← hM_cast]
                have h2d_real : (3 : ℝ) * (M : ℝ) ≤ 2 * ((d + M : ℕ) : ℝ) := by
                  exact_mod_cast (show 3 * M ≤ 2 * (d + M) by omega)
                linarith
              have hdM_le_2M : ((d + M : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
                exact_mod_cast (by omega : d + M ≤ 2 * M)
              have hsq_le : ((d + M : ℕ) : ℝ) ^ 2 ≤ 4 * (M : ℝ) ^ 2 := by
                have : (0 : ℝ) ≤ ((d + M : ℕ) : ℝ) := by positivity
                nlinarith
              calc (1 : ℝ) / (8 * (M : ℝ) ^ 2) = (1 / 2 : ℝ) / (4 * (M : ℝ) ^ 2) := by ring
                _ ≤ (1 / 2 : ℝ) / ((d + M : ℕ) : ℝ) ^ 2 :=
                    div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_le
                _ ≤ (((d + M : ℕ) : ℝ) / (2 ^ (2 * k + 2) : ℝ) - 1) / ((d + M : ℕ) : ℝ) ^ 2 :=
                    div_le_div_of_nonneg_right (by linarith) (by positivity)
                _ = ((d + M : ℕ) : ℝ) / (2 ^ (2 * k + 2) : ℝ) / ((d + M : ℕ) : ℝ) ^ 2 -
                      1 / ((d + M : ℕ) : ℝ) ^ 2 := sub_div _ _ _
      · have hdM : d + M ≠ 0 := by omega
        simp only [b, hdM, ↓reduceIte]
        exact sub_nonneg.mpr (div_le_div_of_nonneg_right
          (dyadicSawtooth_bounds (by omega)).1 (by positivity))
    have htail_ge : (67 : ℝ) / (64 * (M : ℝ)) ≤ tailSum1 b M := by
      have hsum_split : ∑ d ∈ Finset.range (63 * M), b (d + M) =
          ∑ d ∈ Finset.range (63 * M), 1 / ((d + M : ℕ) : ℝ) ^ 2 +
            ∑ d ∈ Finset.range (63 * M), (b (d + M) - 1 / ((d + M : ℕ) : ℝ) ^ 2) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h67 : (67 : ℝ) / (64 * (M : ℝ)) =
          (63 : ℝ) / (64 * (M : ℝ)) + (4 : ℝ) / (64 * (M : ℝ)) := by ring
      linarith
    have htail_pos : 0 < tailSum1 b M :=
      (by positivity : (0 : ℝ) < 67 / (64 * M)).trans_le htail_ge
    change (M : ℝ) * b M / tailSum1 b M ≤ 64 / 67
    rw [hb_M, div_le_iff₀ htail_pos,
      show 1 / (M : ℝ) = (64 / 67 : ℝ) * ((67 : ℝ) / (64 * (M : ℝ))) by field_simp [hM_pos.ne']]
    exact mul_le_mul_of_nonneg_left htail_ge (by norm_num)
  rw [show (-1 : ℝ) - (-2 : ℝ) = 1 by norm_num] at hsub
  linarith [le_of_tendsto hsub hle]

private lemma div_one_add_le_log_one_add {x : ℝ} (hx : -1 < x) :
    x / (1 + x) ≤ Real.log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  have hsub : (1 + x)⁻¹ - 1 = -(x / (1 + x)) := by field_simp [hpos.ne']; ring
  linarith

/-- Converse of Lemma 11(a): if $a_n > 0$ for $n \ge 1$ and Raabe's limit
$n (a_{n+1} / a_n - 1) \to L$ holds, then $a_{n+1} / a_n \to 1$ and $\log a_n / \log n \to L$. -/
theorem tendsto_ratio_one_and_log_div_of_raabe {a : ℕ → ℝ} {L : ℝ}
    (ha : ∀ n ≥ 1, 0 < a n)
    (hraabe : Tendsto (fun n : ℕ ↦ (n : ℝ) * (a (n + 1) / a n - 1)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ a (n + 1) / a n) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ Real.log (a n) / Real.log n) atTop (𝓝 L) := by
  have hu_zero : Tendsto (fun n : ℕ ↦ a (n + 1) / a n - 1) atTop (𝓝 0) :=
    (hraabe.div_atTop tendsto_natCast_atTop_atTop).congr'
      ((eventually_ge_atTop 1).mono fun n hn ↦
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega)))
  have hratio : Tendsto (fun n : ℕ ↦ a (n + 1) / a n) atTop (𝓝 1) := by
    simpa using hu_zero.add (tendsto_const_nhds (x := (1 : ℝ)))
  refine ⟨hratio, ?_⟩
  have hnlog : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (a (n + 1) / a n)) atTop (𝓝 L) := by
    have hlo : Tendsto (fun n : ℕ ↦ ((n : ℝ) * (a (n + 1) / a n - 1)) / (a (n + 1) / a n))
        atTop (𝓝 L) := by
      have h := hraabe.div hratio one_ne_zero
      rw [div_one] at h
      exact h.congr fun _ ↦ rfl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hraabe
      ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    · have hq_pos : 0 < a (n + 1) / a n := div_pos (ha (n + 1) (by omega)) (ha n hn)
      have h1 := div_one_add_le_log_one_add (x := a (n + 1) / a n - 1) (by linarith)
      rw [add_sub_cancel] at h1
      calc ((n : ℝ) * (a (n + 1) / a n - 1)) / (a (n + 1) / a n)
          = (n : ℝ) * ((a (n + 1) / a n - 1) / (a (n + 1) / a n)) := mul_div_assoc _ _ _
        _ ≤ (n : ℝ) * Real.log (a (n + 1) / a n) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
    · exact mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (ha (n + 1) (by omega)) (ha n hn))) (Nat.cast_nonneg n)
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hconst : Tendsto (fun n : ℕ ↦ Real.log (a 1) / Real.log n) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := Real.log (a 1))).div_atTop hlog_top
  have hstep : Tendsto (fun n : ℕ ↦ Real.log (a (n + 1) / a n) / Real.log n) atTop (𝓝 0) := by
    simpa using (hratio.log one_ne_zero).div_atTop hlog_top
  have hcomb := (hconst.sub hstep).add (tendsto_sum_Icc_div_log hnlog)
  rw [sub_zero, zero_add] at hcomb
  refine hcomb.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
  have htelesc : ∀ m : ℕ,
      ∑ k ∈ Finset.Icc 1 m, Real.log (a (k + 1) / a k) =
        Real.log (a (m + 1)) - Real.log (a 1) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih,
        Real.log_div (ha (m + 2) (by omega)).ne' (ha (m + 1) (by omega)).ne']
      ring
  dsimp only
  rw [← sub_div, ← add_div, htelesc n,
    Real.log_div (ha (n + 1) (by omega)).ne' (ha n (by omega)).ne']
  congr 1; ring

private lemma tendsto_mul_zero_of_summable_eventually_le {a : ℕ → ℝ}
    (ha : ∀ n ≥ 1, 0 ≤ a n)
    (hsum : Summable (fun k : ℕ ↦ a (k + 1)))
    (hle : ∀ᶠ n : ℕ in atTop, a (n + 1) ≤ a n) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * a n) atTop (𝓝 0) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hle
  let N : ℕ := max N₀ 1
  have hanti : ∀ {k n : ℕ}, N ≤ k → k ≤ n → a n ≤ a k := by
    intro k n hNk hkn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
    clear hkn
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc]
      exact (hN₀ (k + d) ((le_max_left N₀ 1).trans (hNk.trans (Nat.le_add_right k d)))).trans ih
  have hS := tendsto_partialSum1_of_summable hsum
  have hdiv2 : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
    tendsto_atTop.mpr fun m ↦ eventually_atTop.mpr ⟨2 * m, fun n hn ↦ by omega⟩
  have hhi : Tendsto (fun n : ℕ ↦ 2 * (partialSum1 a n - partialSum1 a (n / 2))) atTop (𝓝 0) := by
    simpa using (hS.sub (hS.comp hdiv2)).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
    ((eventually_ge_atTop 1).mono fun n hn ↦ mul_nonneg (Nat.cast_nonneg n) (ha n hn))
    ((eventually_ge_atTop (2 * N)).mono fun n hn ↦ ?_)
  have hn2N : N ≤ n / 2 := by omega
  have hn1 : 1 ≤ n := by have := le_max_right N₀ 1; omega
  have hdiff : partialSum1 a n - partialSum1 a (n / 2) = ∑ k ∈ Finset.Ioc (n / 2) n, a k := by
    have hsp := split_sum_Icc (Nat.div_le_self n 2) a
    simp only [partialSum1_apply]; linarith
  have hcard_le : ((n - n / 2 : ℕ) : ℝ) * a n ≤ ∑ k ∈ Finset.Ioc (n / 2) n, a k := by
    calc ((n - n / 2 : ℕ) : ℝ) * a n = ∑ _k ∈ Finset.Ioc (n / 2) n, a n := by simp
      _ ≤ ∑ k ∈ Finset.Ioc (n / 2) n, a k :=
          Finset.sum_le_sum fun k hk ↦
            hanti (hn2N.trans (Finset.mem_Ioc.mp hk).1.le) (Finset.mem_Ioc.mp hk).2
  have hn_le : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 2 * (n - n / 2) by omega)
  calc (n : ℝ) * a n ≤ (2 * ((n - n / 2 : ℕ) : ℝ)) * a n :=
        mul_le_mul_of_nonneg_right hn_le (ha n hn1)
    _ = 2 * (((n - n / 2 : ℕ) : ℝ) * a n) := mul_assoc _ _ _
    _ ≤ 2 * (partialSum1 a n - partialSum1 a (n / 2)) := by
        rw [hdiff]; exact mul_le_mul_of_nonneg_left hcard_le zero_le_two

/-- Sharp Raabe repair for Lemma 11(b): if $a_n > 0$ for $n \ge 1$, $-1 \le L$, and
$n (a_{n+1} / a_n - 1) \to L$, then $n a_n / \widehat{S}_n \to 1 + L$. -/
theorem tendsto_mul_div_partialSum1_of_raabe {a : ℕ → ℝ} {L : ℝ}
    (ha : ∀ n ≥ 1, 0 < a n)
    (hL : -1 ≤ L)
    (hraabe : Tendsto (fun n : ℕ ↦ (n : ℝ) * (a (n + 1) / a n - 1)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * a n / partialSum1 a n) atTop (𝓝 (1 + L)) := by
  obtain ⟨hratio, hlog⟩ := tendsto_ratio_one_and_log_div_of_raabe ha hraabe
  have hstrict : StrictMono (partialSum1 a) :=
    strictMono_nat_of_lt_succ fun n ↦ by rw [partialSum1_succ]; linarith [ha (n + 1) (by omega)]
  by_cases hbdd : BddAbove (Set.range (partialSum1 a))
  · obtain ⟨B, hB⟩ := hbdd
    have hsum : Summable (fun k : ℕ ↦ a (k + 1)) := by
      refine summable_of_sum_range_le (c := B) (fun k ↦ (ha (k + 1) (by omega)).le) fun n ↦ ?_
      have heq : ∑ k ∈ Finset.range n, a (k + 1) = partialSum1 a n := by
        rw [partialSum1_apply]
        refine Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ by simp at hk ⊢; omega)
          (fun _ _ _ _ h ↦ by omega)
          (fun m hm ↦ ⟨m - 1, by simp at hm ⊢; omega, by simp at hm; omega⟩) (fun _ _ ↦ rfl)
      rw [heq]; exact hB (Set.mem_range_self n)
    have hL_le : L ≤ -1 := by
      by_contra hgt; push Not at hgt
      have htop := (tendsto_partialSum1_atTop_and_log_div_of_gt_neg_one
        ((eventually_ge_atTop 1).mono fun n hn ↦ ha n hn) hgt hlog).1
      obtain ⟨n, hn⟩ := eventually_atTop.mp (htop.eventually_gt_atTop B)
      linarith [hn n le_rfl, hB (Set.mem_range_self n)]
    have hL_eq : L = -1 := le_antisymm hL_le hL
    subst hL_eq
    have hle_ev : ∀ᶠ n : ℕ in atTop, a (n + 1) ≤ a n := by
      filter_upwards [eventually_ge_atTop 1,
        hraabe.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with n hn hneg
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsub_neg : a (n + 1) / a n - 1 < 0 := by nlinarith
      exact ((div_lt_one (ha n hn)).mp (by linarith)).le
    have hna_zero :=
      tendsto_mul_zero_of_summable_eventually_le (fun n hn ↦ (ha n hn).le) hsum hle_ev
    have hS_pos : 0 < tailSum1 a 1 := by
      rw [tailSum1_apply]
      have h0 := hsum.le_tsum 0 fun k _ ↦ (ha (k + 1) (by omega)).le
      rw [Nat.zero_add] at h0; exact (ha 1 le_rfl).trans_le h0
    have hdiv := hna_zero.div (tendsto_partialSum1_of_summable hsum) hS_pos.ne'
    rw [zero_div] at hdiv
    rw [show (1 : ℝ) + -1 = 0 by norm_num]
    exact hdiv
  · have htop : Tendsto (partialSum1 a) atTop atTop := by
      rw [tendsto_atTop]
      intro M
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ := not_bddAbove_iff.mp hbdd M
      exact eventually_atTop.mpr ⟨n, fun m hm ↦ hn.le.trans (hstrict.monotone hm)⟩
    let u : ℕ → ℝ := fun n ↦ (n : ℝ) * a n
    have hstep : Tendsto
        (fun n : ℕ ↦ (partialSum1 a (n + 1) - partialSum1 a n)⁻¹ • (u (n + 1) - u n))
        atTop (𝓝 (1 + L)) := by
      have hq : Tendsto
          (fun n : ℕ ↦ 1 + ((n : ℝ) * (a (n + 1) / a n - 1)) / (a (n + 1) / a n))
          atTop (𝓝 (1 + L)) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).add (hraabe.div hratio one_ne_zero)
        rw [div_one] at h
        exact h.congr fun _ ↦ rfl
      refine hq.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      have han : a n ≠ 0 := (ha n hn).ne'
      have han1 : a (n + 1) ≠ 0 := (ha (n + 1) (by omega)).ne'
      dsimp only [u, smul_eq_mul]
      rw [partialSum1_succ, add_sub_cancel_left]
      push_cast; field_simp [han, han1]; ring
    exact (Filter.tendsto_stolz_cesaro_atTop hstrict htop hstep).congr fun n ↦ by
      dsimp only [u, smul_eq_mul]; rw [div_eq_inv_mul]

/-- Sharp Raabe repair for Lemma 11(c): if $a_n > 0$ for $n \ge 1$, $L < -1$, and
$n (a_{n+1} / a_n - 1) \to L$, then $\sum_{k=0}^\infty a_{k+1}$ is summable and
$n a_n / \widehat{R}_n \to -1 - L$. -/
theorem summable_and_tendsto_mul_div_tailSum1_of_raabe {a : ℕ → ℝ} {L : ℝ}
    (ha : ∀ n ≥ 1, 0 < a n)
    (hL : L < -1)
    (hraabe : Tendsto (fun n : ℕ ↦ (n : ℝ) * (a (n + 1) / a n - 1)) atTop (𝓝 L)) :
    Summable (fun k : ℕ ↦ a (k + 1)) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * a n / tailSum1 a n) atTop (𝓝 (-1 - L)) := by
  obtain ⟨hratio, hlog⟩ := tendsto_ratio_one_and_log_div_of_raabe ha hraabe
  have hsum : Summable (fun k : ℕ ↦ a (k + 1)) :=
    (summable_and_tendsto_log_tailSum1_div_of_lt_neg_one (fun n hn ↦ (ha n hn).le) hL hlog).1
  refine ⟨hsum, ?_⟩
  have hle_ev : ∀ᶠ n : ℕ in atTop, a (n + 1) ≤ a n := by
    filter_upwards [eventually_ge_atTop 1,
      hraabe.eventually (gt_mem_nhds (by linarith : L < 0))] with n hn hneg
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsub_neg : a (n + 1) / a n - 1 < 0 := by nlinarith
    exact ((div_lt_one (ha n hn)).mp (by linarith)).le
  have hna_zero := tendsto_mul_zero_of_summable_eventually_le (fun n hn ↦ (ha n hn).le) hsum hle_ev
  let b : ℕ → ℝ := fun n ↦ tailSum1 a (n + 1)
  let u : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) * a (n + 1)
  have hb_diff : ∀ n : ℕ, b n - b (n + 1) = a (n + 1) := fun n ↦ by
    dsimp only [b]
    linarith [tailSum1_eq_add_succ (summable_shift_of_summable_succ hsum (by omega : 1 ≤ n + 1))]
  have hb_anti : StrictAnti b :=
    strictAnti_nat_of_succ_lt fun n ↦ by linarith [hb_diff n, ha (n + 1) (by omega)]
  have hb_zero : Tendsto b atTop (𝓝 0) :=
    (tendsto_sum_nat_add (fun m : ℕ ↦ a (m + 1))).congr fun n ↦ by
      dsimp only [b]; rw [tailSum1_apply]; exact tsum_congr fun k ↦ congrArg a (by omega)
  have hu_zero : Tendsto u atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).mpr hna_zero
  have hub : Tendsto (fun n : ℕ ↦ (b n - b (n + 1))⁻¹ • (u n - u (n + 1)))
      atTop (𝓝 (-1 - L)) := by
    refine (((tendsto_add_atTop_iff_nat 1).mpr hratio).neg.sub
      ((tendsto_add_atTop_iff_nat 1).mpr hraabe)).congr fun n ↦ ?_
    have han1 : a (n + 1) ≠ 0 := (ha (n + 1) (by omega)).ne'
    dsimp only [u, smul_eq_mul]; rw [hb_diff n]; push_cast; field_simp [han1]; ring
  rw [← tendsto_add_atTop_iff_nat 1]
  exact (Filter.tendsto_stolz_cesaro_zero hb_anti hb_zero hu_zero hub).2.congr fun n ↦ by
    dsimp only [b, u, smul_eq_mul]; rw [div_eq_inv_mul]

/-! ### Remark 9: Power-weighted partial-sum and tail variants with sign counterexample -/

private lemma tendsto_one_add_inv_rpow_sub_one_mul_real {p : ℝ} :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ((1 + (n : ℝ)⁻¹) ^ p - 1)) atTop (𝓝 p) := by
  have hderiv : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ p) p 0 := by
    have h0 := ((hasDerivAt_id' (0 : ℝ)).const_add (1 : ℝ)).rpow_const (p := p)
      (Or.inl (by norm_num))
    rwa [show 1 * p * (1 + (0 : ℝ)) ^ (p - 1) = p by simp] at h0
  have hslope : Tendsto (fun x : ℝ ↦ x⁻¹ * ((1 + x) ^ p - 1)) (𝓝[≠] 0) (𝓝 p) := by
    simpa [sub_zero, add_zero, Real.one_rpow] using hderiv.tendsto_slope_zero
  have hinv_nhds : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,
      (eventually_ge_atTop 1).mono fun n hn ↦ inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))⟩
  exact (hslope.comp hinv_nhds).congr fun n ↦ by dsimp only [Function.comp_apply]; rw [inv_inv]

private lemma tendsto_raabe_rpow_mul {a : ℕ → ℝ} {L p : ℝ}
    (ha : ∀ n ≥ 1, 0 < a n)
    (hraabe : Tendsto (fun n : ℕ ↦ (n : ℝ) * (a (n + 1) / a n - 1)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) * ((((n + 1 : ℕ) : ℝ) ^ p * a (n + 1)) / ((n : ℝ) ^ p * a n) - 1))
      atTop (𝓝 (p + L)) := by
  have hratio := (tendsto_ratio_one_and_log_div_of_raabe ha hraabe).1
  have hcomb := (tendsto_one_add_inv_rpow_sub_one_mul_real (p := p) |>.mul hratio).add hraabe
  rw [mul_one] at hcomb
  refine hcomb.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow_succ : ((n + 1 : ℕ) : ℝ) ^ p / (n : ℝ) ^ p = (1 + (n : ℝ)⁻¹) ^ p := by
    rw [← Real.div_rpow (by positivity) hn_pos.le]; congr 1; push_cast; field_simp [hn_pos.ne']
  dsimp only; rw [mul_div_mul_comm, hpow_succ]; ring

/-- Weighted partial-sum Raabe asymptotic: if $a_n > 0$ for $n \ge 1$, $-1 < c + L$, and
$n (a_{n+1} / a_n - 1) \to L$, then $n^{1+c} a_n / (\sum_{k=1}^n k^c a_k) \to 1 + c + L$. -/
theorem tendsto_rpow_one_add_mul_div_sum_Icc_of_raabe {a : ℕ → ℝ} {L c : ℝ}
    (ha : ∀ n ≥ 1, 0 < a n)
    (hcL : -1 < c + L)
    (hraabe : Tendsto (fun n : ℕ ↦ (n : ℝ) * (a (n + 1) / a n - 1)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 + c) * a n / (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ c * a k))
      atTop (𝓝 (1 + c + L)) := by
  let b : ℕ → ℝ := fun n ↦ (n : ℝ) ^ c * a n
  have h := tendsto_mul_div_partialSum1_of_raabe
    (fun n hn ↦ mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) c) (ha n hn))
    hcL.le (tendsto_raabe_rpow_mul ha hraabe)
  rw [show 1 + (c + L) = 1 + c + L by ring] at h
  refine h.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  dsimp only [b]
  rw [partialSum1_apply, Real.rpow_add (Nat.cast_pos.mpr hn), Real.rpow_one, mul_assoc]

/-- Specialization of `tendsto_rpow_one_add_mul_div_sum_Icc_of_raabe` for $-1 < L$ and $0 \le c$. -/
theorem tendsto_rpow_one_add_mul_div_sum_Icc_of_raabe_nonneg {a : ℕ → ℝ} {L c : ℝ}
    (ha : ∀ n ≥ 1, 0 < a n)
    (hL : -1 < L)
    (hc : 0 ≤ c)
    (hraabe : Tendsto (fun n : ℕ ↦ (n : ℝ) * (a (n + 1) / a n - 1)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 + c) * a n / (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ c * a k))
      atTop (𝓝 (1 + c + L)) :=
  tendsto_rpow_one_add_mul_div_sum_Icc_of_raabe ha (by linarith) hraabe

/-- Repaired weighted tail Raabe asymptotic: if $a_n > 0$ for $n \ge 1$, $L - c < -1$, and
$n (a_{n+1} / a_n - 1) \to L$, then $\sum_{k=0}^\infty (k + 1)^{-c} a_{k+1}$ is summable and
$n^{1-c} a_n / (\sum_{k=0}^\infty (k + n)^{-c} a_{k+n}) \to -1 + c - L$. -/
theorem tendsto_rpow_one_sub_mul_div_tsum_of_raabe {a : ℕ → ℝ} {L c : ℝ}
    (ha : ∀ n ≥ 1, 0 < a n)
    (hcL : L - c < -1)
    (hraabe : Tendsto (fun n : ℕ ↦ (n : ℝ) * (a (n + 1) / a n - 1)) atTop (𝓝 L)) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-c) * a (k + 1)) ∧
      Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (1 - c) * a n / (∑' k : ℕ, ((k + n : ℕ) : ℝ) ^ (-c) * a (k + n)))
        atTop (𝓝 (-1 + c - L)) := by
  let b : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-c) * a n
  obtain ⟨hsum, hlim⟩ := summable_and_tendsto_mul_div_tailSum1_of_raabe
    (fun n hn ↦ mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) (-c)) (ha n hn))
    (by linarith : -c + L < -1) (tendsto_raabe_rpow_mul ha hraabe)
  refine ⟨hsum, ?_⟩
  rw [show -1 - (-c + L) = -1 + c - L by ring] at hlim
  refine hlim.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  dsimp only [b]
  rw [tailSum1_apply, show (1 - c : ℝ) = 1 + -c by ring, Real.rpow_add (Nat.cast_pos.mpr hn),
    Real.rpow_one, mul_assoc]

/-- Specialization of `tendsto_rpow_one_sub_mul_div_tsum_of_raabe` for $L < -1$ and $0 \le c$. -/
theorem tendsto_rpow_one_sub_mul_div_tsum_of_raabe_nonneg {a : ℕ → ℝ} {L c : ℝ}
    (ha : ∀ n ≥ 1, 0 < a n)
    (hL : L < -1)
    (hc : 0 ≤ c)
    (hraabe : Tendsto (fun n : ℕ ↦ (n : ℝ) * (a (n + 1) / a n - 1)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (1 - c) * a n / (∑' k : ℕ, ((k + n : ℕ) : ℝ) ^ (-c) * a (k + n)))
      atTop (𝓝 (-1 + c - L)) :=
  (tendsto_rpow_one_sub_mul_div_tsum_of_raabe ha (by linarith) hraabe).2

/-- Counterexample to the sign $-1 - c - L$ in the weighted tail remark: for $a_n = n^{-2}$
($L = -2 < -1$) and $c = 1 \ge 0$, the quotient converges to $-1 + 1 - (-2) = 2$ and not to
$-1 - 1 - (-2) = 0$. -/
theorem not_tendsto_inv_sq_tail_remark9_formula :
    let a : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-2 : ℝ)
    (∀ n ≥ 1, 0 < a n) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (a (n + 1) / a n - 1)) atTop (𝓝 (-2)) ∧
      (-2 : ℝ) < -1 ∧
      (0 : ℝ) ≤ 1 ∧
      ¬ Tendsto (fun n : ℕ ↦
          (n : ℝ) ^ (1 - (1 : ℝ)) * a n /
            (∑' k : ℕ, ((k + n : ℕ) : ℝ) ^ (-(1 : ℝ)) * a (k + n)))
          atTop (𝓝 (-1 - 1 - (-2))) := by
  intro a
  have ha : ∀ n ≥ 1, 0 < a n := fun n hn ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) (-2)
  have hraabe : Tendsto (fun n : ℕ ↦ (n : ℝ) * (a (n + 1) / a n - 1)) atTop (𝓝 (-2)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) * ((1 : ℝ) / (1 : ℝ) - 1)) atTop (𝓝 0) := by simp
    have h := tendsto_raabe_rpow_mul (a := fun _ ↦ 1) (L := 0) (p := -2)
      (fun _ _ ↦ zero_lt_one) h0
    rw [add_zero] at h
    exact h.congr fun n ↦ by dsimp only [a]; simp
  refine ⟨ha, hraabe, by norm_num, by norm_num, fun hbad ↦ ?_⟩
  have htrue := tendsto_rpow_one_sub_mul_div_tsum_of_raabe_nonneg ha
    (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0 : ℝ) ≤ 1) hraabe
  have heq := tendsto_nhds_unique htrue hbad
  norm_num at heq

/-! ### Remark 10: Discrete Karamata regular variation for partial sums -/

private lemma isEquivalent_natFloor_id :
    (fun x : ℝ ↦ (⌊x⌋₊ : ℝ)) ~[atTop] id := by
  have hne : ∀ᶠ x : ℝ in atTop, id x ≠ 0 := (eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦ hx.ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one hne]
  have hlo : Tendsto (fun x : ℝ ↦ 1 - 1 / x) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ (div_le_one hx).mpr (Nat.floor_le hx.le))
  have hlt : x - 1 ≤ (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
  calc 1 - 1 / x = (x - 1) / x := by field_simp [hx.ne']
    _ ≤ (⌊x⌋₊ : ℝ) / id x := div_le_div_of_nonneg_right hlt hx.le

/-- Karamata regular-variation repair of Lemma 11(b): if $L : \mathbb{R} \to \mathbb{R}$ is slowly
varying and measurable and $-1 < \rho$, then for $a_n = n^\rho L(n)$ one has
$n a_n / \widehat{S}_n \to 1 + \rho$ without assuming Raabe's condition. -/
theorem tendsto_mul_div_partialSum1_rpow_mul_of_isSlowlyVarying {L : ℝ → ℝ} {ρ : ℝ}
    (hL : Asymptotics.IsSlowlyVarying L)
    (hmeas : Measurable L)
    (hρ : -1 < ρ) :
    let a : ℕ → ℝ := fun n ↦ (n : ℝ) ^ ρ * L n
    Tendsto (fun n : ℕ ↦ (n : ℝ) * a n / partialSum1 a n) atTop (𝓝 (1 + ρ)) := by
  intro a
  have hρ1 : 0 < ρ + 1 := by linarith
  have hL_pos_nat : ∀ᶠ n : ℕ in atTop, 0 < L n :=
    tendsto_natCast_atTop_atTop.eventually hL.eventually_pos
  have hrhs_ne : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (ρ + 1) * L n / (ρ + 1) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1, hL_pos_nat] with n hn hLp
    exact (div_pos (mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _) hLp) hρ1).ne'
  have hinv :=
    (((Asymptotics.isEquivalent_iff_tendsto_one hrhs_ne).mp
      (hL.isEquivalent_sum_Icc_rpow_mul hmeas hρ)).inv₀ one_ne_zero).const_mul (ρ + 1)
  rw [inv_one, mul_one] at hinv
  rw [show (1 : ℝ) + ρ = ρ + 1 by ring]
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hL_pos_nat] with n hn _
  have hrp : (n : ℝ) ^ (ρ + 1) = (n : ℝ) * (n : ℝ) ^ ρ := by
    rw [Real.rpow_add_one (Nat.cast_pos.mpr hn).ne', mul_comm]
  simp only [Pi.div_apply, partialSum1_apply, a]
  rw [hrp]; field_simp [hρ1.ne']

/-- If $L : \mathbb{R} \to \mathbb{R}$ is slowly varying and measurable and $-1 < \rho$, then for
$a_n = n^\rho L(n)$ the step partial-sum function $x \mapsto \widehat{S}_{\lfloor x \rfloor}$ is
regularly varying of index $\rho + 1$. -/
theorem isRegularlyVarying_partialSum1_rpow_mul_of_isSlowlyVarying {L : ℝ → ℝ} {ρ : ℝ}
    (hL : Asymptotics.IsSlowlyVarying L)
    (hmeas : Measurable L)
    (hρ : -1 < ρ) :
    let a : ℕ → ℝ := fun n ↦ (n : ℝ) ^ ρ * L n
    Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ partialSum1 a ⌊x⌋₊) (ρ + 1) := by
  intro a
  have hρ1 : 0 < ρ + 1 := by linarith
  have hfloor_eq : (fun x : ℝ ↦ partialSum1 a ⌊x⌋₊) ~[atTop]
      (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) ^ (ρ + 1) * L ⌊x⌋₊ / (ρ + 1)) := by
    simpa only [Function.comp_def, partialSum1_apply, a] using
      (hL.isEquivalent_sum_Icc_rpow_mul hmeas hρ).comp_tendsto tendsto_nat_floor_atTop
  have hL_floor : Tendsto (fun x : ℝ ↦ L ⌊x⌋₊ / L x) atTop (𝓝 1) := by
    have hunif := Metric.tendstoUniformlyOn_iff.mp
      (hL.tendstoUniformlyOn_div hmeas (a := 1 / 2) (b := 1) (by norm_num))
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hunif ε hε)
    refine ⟨max T 2, fun x hx ↦ ?_⟩
    have hx_pos : 0 < x := by linarith [le_of_max_le_right hx]
    have hc_mem : (⌊x⌋₊ : ℝ) / x ∈ Set.Icc (1 / 2 : ℝ) 1 := by
      refine ⟨?_, (div_le_one hx_pos).mpr (Nat.floor_le hx_pos.le)⟩
      rw [le_div_iff₀ hx_pos]; linarith [Nat.lt_floor_add_one x, le_of_max_le_right hx]
    have hspec := hT x (le_of_max_le_left hx) ((⌊x⌋₊ : ℝ) / x) hc_mem
    rw [div_mul_cancel₀ _ hx_pos.ne'] at hspec
    rwa [dist_comm] at hspec
  have hL_equiv : (fun x : ℝ ↦ L ⌊x⌋₊) ~[atTop] L :=
    (Asymptotics.isEquivalent_iff_tendsto_one hL.eventually_ne_zero).mpr hL_floor
  have hrpow_floor : (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) ^ (ρ + 1)) ~[atTop] (fun x : ℝ ↦ x ^ (ρ + 1)) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦ (Real.rpow_pos_of_pos hx _).ne')]
    have h1 := (Asymptotics.isEquivalent_iff_tendsto_one
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦ hx.ne')).mp isEquivalent_natFloor_id
    have hrp := h1.rpow_const (Or.inl one_ne_zero : (1 : ℝ) ≠ 0 ∨ 0 ≤ ρ + 1)
    rw [Real.one_rpow] at hrp
    refine hrp.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
    simp only [Pi.div_apply]
    rw [Real.div_rpow (by positivity) (by linarith)]
  have hprod_equiv : (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) ^ (ρ + 1) * L ⌊x⌋₊ / (ρ + 1)) ~[atTop]
      (fun x : ℝ ↦ x ^ (ρ + 1) * ((ρ + 1)⁻¹ * L x)) := by
    have hmul := (hrpow_floor.mul hL_equiv).mul
      (Asymptotics.IsEquivalent.refl (l := atTop) (u := fun _ : ℝ ↦ (ρ + 1)⁻¹))
    refine (hmul.congr_left (Eventually.of_forall fun _ ↦ ?_)).congr_right
      (Eventually.of_forall fun _ ↦ ?_)
    · simp only [Pi.mul_apply]; ring
    · simp only [Pi.mul_apply]; ring
  exact ((hL.const_mul (inv_pos.mpr hρ1)).rpow_mul (ρ + 1)).of_isEquivalent
    (hfloor_eq.trans hprod_equiv)

private lemma natFloor_slowlyVarying_decomp {a : ℕ → ℝ} {ρ : ℝ}
    (ha : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ a ⌊x⌋₊) ρ) :
    let L : ℝ → ℝ := fun x ↦ x ^ (-ρ) * a ⌊x⌋₊
    Asymptotics.IsSlowlyVarying L ∧ Measurable L ∧ ∀ k : ℕ, 1 ≤ k → (k : ℝ) ^ ρ * L k = a k := by
  refine ⟨Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp ha,
    (measurable_id.pow_const (-ρ)).mul
      ((measurable_of_countable a).comp (Monotone.measurable Nat.floor_mono)),
    fun k hk ↦ ?_⟩
  dsimp only
  rw [Nat.floor_natCast, ← mul_assoc, ← Real.rpow_add (Nat.cast_pos.mpr hk), add_neg_cancel,
    Real.rpow_zero, one_mul]

/-- Karamata ratio asymptotic for any sequence $a : \mathbb{N} \to \mathbb{R}$ whose step
extension $x \mapsto a_{\lfloor x \rfloor}$ is regularly varying of index $\rho > -1$:
$n a_n / \widehat{S}_n \to 1 + \rho$ (with no extra measurability assumption). -/
theorem tendsto_mul_div_partialSum1_of_isRegularlyVarying_natFloor {a : ℕ → ℝ} {ρ : ℝ}
    (ha : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ a ⌊x⌋₊) ρ)
    (hρ : -1 < ρ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * a n / partialSum1 a n) atTop (𝓝 (1 + ρ)) := by
  obtain ⟨hL, hmeas, ha_eq⟩ := natFloor_slowlyVarying_decomp ha
  have h := tendsto_mul_div_partialSum1_rpow_mul_of_isSlowlyVarying hL hmeas hρ
  dsimp only at h
  refine h.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hsum_eq :
      partialSum1 (fun k : ℕ ↦ (k : ℝ) ^ ρ * ((k : ℝ) ^ (-ρ) * a ⌊(k : ℝ)⌋₊)) n =
        partialSum1 a n := by
    simp only [partialSum1_apply]
    exact Finset.sum_congr rfl fun k hk ↦ ha_eq k (Finset.mem_Icc.mp hk).1
  rw [ha_eq n hn, hsum_eq]

/-- Discrete Karamata theorem for regularly varying sequences: if $x \mapsto a_{\lfloor x \rfloor}$
is regularly varying of index $\rho > -1$, then $x \mapsto \widehat{S}_{\lfloor x \rfloor}$ is
regularly varying of index $\rho + 1$. -/
theorem isRegularlyVarying_partialSum1_natFloor {a : ℕ → ℝ} {ρ : ℝ}
    (ha : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ a ⌊x⌋₊) ρ)
    (hρ : -1 < ρ) :
    Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ partialSum1 a ⌊x⌋₊) (ρ + 1) := by
  obtain ⟨hL, hmeas, ha_eq⟩ := natFloor_slowlyVarying_decomp ha
  have hrv := isRegularlyVarying_partialSum1_rpow_mul_of_isSlowlyVarying hL hmeas hρ
  dsimp only at hrv
  refine hrv.congr (Eventually.of_forall fun x ↦ ?_)
  simp only [partialSum1_apply]
  exact Finset.sum_congr rfl fun k hk ↦ ha_eq k (Finset.mem_Icc.mp hk).1

/-- Specialization of `isRegularlyVarying_partialSum1_natFloor` to $\rho \ge 0$ (`main__1_.tex`
lines 876–878). -/
theorem isRegularlyVarying_partialSum1_natFloor_of_nonneg {a : ℕ → ℝ} {ρ : ℝ}
    (ha : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ a ⌊x⌋₊) ρ)
    (hρ : 0 ≤ ρ) :
    Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ partialSum1 a ⌊x⌋₊) (ρ + 1) :=
  isRegularlyVarying_partialSum1_natFloor ha (by linarith)

end Papers.arxiv_2609_30648
