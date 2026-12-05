module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Evan Conway and James Harbour,
"The Area Asymptotics of (sn,n)-Dyck Paths", arXiv:2610.07671 (v1),
https://arxiv.org/abs/2610.07671v1. Original paper copyright (c) 2026 Evan Conway
and James Harbour, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2610_07671.BinomialBounds
public import Papers.arxiv_2610_07671.ExactArea
public import Papers.arxiv_2610_07671.RamanujanQ

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Total and Average Area Bounds and Asymptotics in $n$ and $s$

This module derives the non-asymptotic upper and lower bounds and asymptotic equivalences for the
total area $A^s_n$ and average area $A^s_n / F^s_n$ of $(sn, n)$-Dyck paths in both the
large-$n$ regime (fixed $s \ge 1$) and the large-$s$ regime (fixed $n \ge 1$) in Evan Conway and
James Harbour, *The Area Asymptotics of $(sn, n)$-Dyck Paths* (`arXiv:2610.07671v1`, Sections 5.3
and 6.2--6.3).

## Main declarations

- `Papers.arxiv_2610_07671.fussDyckTotalArea_gt_n`,
  `Papers.arxiv_2610_07671.fussDyckTotalArea_lt_n`,
  `Papers.arxiv_2610_07671.fussDyckTotalArea_bounds_n`: strict lower, upper, and combined
  bounds on $A^s_n$ for $s \ge 1$ and $n \ge 2$.
- `Papers.arxiv_2610_07671.isEquivalent_fussDyckTotalArea_n`: asymptotic equivalence
  $A^s_n \sim \frac{1}{4}\frac{s + 1}{s}\left(\frac{(s + 1)^{s + 1}}{s^s}\right)^n$ as
  $n \to \infty$.
- `Papers.arxiv_2610_07671.fussDyckAvgArea_gt_n`,
  `Papers.arxiv_2610_07671.fussDyckAvgArea_lt_n`,
  `Papers.arxiv_2610_07671.fussDyckAvgArea_bounds_n`: strict lower, upper, and combined bounds
  on $A^s_n / F^s_n$ for $s \ge 1$ and $n \ge 2$.
- `Papers.arxiv_2610_07671.isEquivalent_fussDyckAvgArea_n`,
  `Papers.arxiv_2610_07671.isEquivalent_fussDyckAvgArea_one_n`: asymptotic equivalence
  $A^s_n / F^s_n \sim \frac{1}{2}\sqrt{\frac{\pi}{2}}\sqrt{s(s + 1)}\,n^{3/2}$ as $n \to \infty$
  and its $s = 1$ specialization $A^1_n / F^1_n \sim \frac{\sqrt{\pi}}{2} n^{3/2}$.
- `Papers.arxiv_2610_07671.fussDyckTotalArea_bounds_s`,
  `Papers.arxiv_2610_07671.isEquivalent_fussDyckTotalArea_s`: large-$s$ bounds and fixed-$n$
  asymptotics $A^s_n \sim \frac{1}{2} s^n \left(\sum_{k=0}^{n} \frac{n^k}{k!} -
  \frac{n^n}{n!}\right)$ as $s \to \infty$.
- `Papers.arxiv_2610_07671.fussDyckAvgArea_bounds_s`,
  `Papers.arxiv_2610_07671.isEquivalent_fussDyckAvgArea_s`: large-$s$ bounds and fixed-$n$
  asymptotics $A^s_n / F^s_n \sim \frac{1}{2} s n \cdot Q(n)$ as $s \to \infty$.

## Source correspondence

- Section 5.3:
  - `\label{thm:total_area_bounds}`: `Papers.arxiv_2610_07671.fussDyckTotalArea_gt_n`,
    `Papers.arxiv_2610_07671.fussDyckTotalArea_lt_n`,
    `Papers.arxiv_2610_07671.fussDyckTotalArea_bounds_n`.
  - `\label{cor:total_n_asymp}`: `Papers.arxiv_2610_07671.isEquivalent_fussDyckTotalArea_n`.
  - `\label{thm:average_area_bounds}`: `Papers.arxiv_2610_07671.fussDyckAvgArea_gt_n`,
    `Papers.arxiv_2610_07671.fussDyckAvgArea_lt_n`,
    `Papers.arxiv_2610_07671.fussDyckAvgArea_bounds_n`.
  - `\label{cor:average_n_asymp}`: `Papers.arxiv_2610_07671.isEquivalent_fussDyckAvgArea_n`,
    `Papers.arxiv_2610_07671.isEquivalent_fussDyckAvgArea_one_n`.
- Section 6.2:
  `Papers.arxiv_2610_07671.fussDyckTotalArea_bounds_s`,
  `Papers.arxiv_2610_07671.isEquivalent_fussDyckTotalArea_s`.
- Section 6.3:
  `Papers.arxiv_2610_07671.fussDyckAvgArea_bounds_s`,
  `Papers.arxiv_2610_07671.isEquivalent_fussDyckAvgArea_s`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07671

open PaperLib
open Filter
open scoped Asymptotics Topology

/-! ### Helper estimates for binomial absorption and elementary constants -/

private lemma choose_sub_half_choose_succ_bounds {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) :
    0 < (((s + 1) * n).choose n : ℝ) - (1 / 2 : ℝ) * (((s + 1) * n + 1).choose n : ℝ) ∧
      (((s + 1) * n).choose n : ℝ) - (1 / 2 : ℝ) * (((s + 1) * n + 1).choose n : ℝ) <
        (1 / 2 : ℝ) * (((s + 1) * n).choose n : ℝ) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn_pos : (0 : ℝ) < (s : ℝ) * (n : ℝ) := mul_pos hs_pos hn_pos
  have hch_pos : (0 : ℝ) < (((s + 1) * n).choose n : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_mul_of_pos_left n (Nat.succ_pos s)))
  have habs := choose_succ_mul_add_one s n
  have hden_pos : (0 : ℝ) < (s : ℝ) * (n : ℝ) + 1 := by positivity
  have hratio_gt : (1 : ℝ) < (((s + 1) * n + 1 : ℝ) / ((s * n + 1 : ℝ))) := by
    rw [one_lt_div hden_pos]; linarith
  have hratio_lt : (((s + 1) * n + 1 : ℝ) / ((s * n + 1 : ℝ))) < 2 := by
    rw [div_lt_iff₀ hden_pos]
    have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
    have hge : (0 : ℝ) ≤ ((s : ℝ) - 1) * (n : ℝ) := mul_nonneg (by linarith) hn_pos.le
    linarith
  rw [habs]
  constructor
  · have hmul : (((s + 1) * n + 1 : ℝ) / ((s * n + 1 : ℝ))) * (((s + 1) * n).choose n : ℝ) <
        2 * (((s + 1) * n).choose n : ℝ) :=
      mul_lt_mul_of_pos_right hratio_lt hch_pos
    linarith
  · have hmul : 1 * (((s + 1) * n).choose n : ℝ) <
        (((s + 1) * n + 1 : ℝ) / ((s * n + 1 : ℝ))) * (((s + 1) * n).choose n : ℝ) :=
      mul_lt_mul_of_pos_right hratio_gt hch_pos
    linarith

private lemma sqrt_two_pi_mul_sqrt_div_lt_three {s : ℕ} (hs : 1 ≤ s) :
    Real.sqrt (2 * Real.pi) * Real.sqrt ((s : ℝ) / ((s : ℝ) + 1)) < 3 := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsq2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsq2pi_lt : Real.sqrt (2 * Real.pi) < 3 := by
    have hsq : Real.sqrt (2 * Real.pi) ^ 2 < 3 ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; linarith
    nlinarith
  have hratio_le : Real.sqrt ((s : ℝ) / ((s : ℝ) + 1)) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by rw [one_pow, div_le_one (by positivity)]; linarith⟩
  have hratio_nn : 0 ≤ Real.sqrt ((s : ℝ) / ((s : ℝ) + 1)) := Real.sqrt_nonneg _
  nlinarith

private lemma tendsto_one_div_sqrt_nat :
    Tendsto (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) atTop (𝓝 (0 : ℝ)) := by
  have hcomp : Tendsto (fun n : ℕ ↦ Real.sqrt (1 / (n : ℝ))) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [Real.sqrt_zero] at hcomp
  refine hcomp.congr fun n ↦ ?_
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one]

/-! ### Large-$n$ bounds and asymptotics (`thm:total_area_bounds` through `cor:average_n_asymp`) -/

/-- **Lower Bound on Total Area (`thm:total_area_bounds`)**: for all integers $s \ge 1$ and
$n \ge 2$,
$$\frac{1}{4\pi} \frac{s + 1}{s} \left(\frac{(s + 1)^{s + 1}}{s^s}\right)^n
  \left(\pi - \frac{5}{\sqrt{n}}\right) < A^s_n.$$ -/
theorem fussDyckTotalArea_gt_n {s n : ℕ} (hs : 1 ≤ s) (hn : 2 ≤ n) :
    (1 / (4 * Real.pi)) * (((s : ℝ) + 1) / s) *
        (((s : ℝ) + 1) ^ (s + 1) / (s : ℝ) ^ s) ^ n *
        (Real.pi - 5 / Real.sqrt n) <
      fussDyckTotalArea s n := by
  rw [fussDyckTotalArea_eq s n]
  have hsum := sum_choose_mul_choose_gt hs hn
  have hbin := (choose_sub_half_choose_succ_bounds hs (by omega : 1 ≤ n)).1
  have h1 :
      (1 / (4 * Real.pi)) * (((s : ℝ) + 1) / s) *
          (((s : ℝ) + 1) ^ (s + 1) / (s : ℝ) ^ s) ^ n *
          (Real.pi - 5 / Real.sqrt n) =
        (1 / 2 : ℝ) * ((1 / (2 * Real.pi)) * (((s : ℝ) + 1) / s) *
          (((s : ℝ) + 1) ^ (s + 1) / (s : ℝ) ^ s) ^ n *
          (Real.pi - 5 / Real.sqrt n)) := by
    ring
  rw [h1]
  linarith

/-- **Upper Bound on Total Area (`thm:total_area_bounds`)**: for all integers $s \ge 1$ and
$n \ge 2$,
$$A^s_n < \frac{1}{4\pi} \frac{s + 1}{s} \left(\frac{(s + 1)^{s + 1}}{s^s}\right)^n
  \left(\pi + \frac{1}{\sqrt{n}}\right).$$ -/
theorem fussDyckTotalArea_lt_n {s n : ℕ} (hs : 1 ≤ s) (hn : 2 ≤ n) :
    fussDyckTotalArea s n <
      (1 / (4 * Real.pi)) * (((s : ℝ) + 1) / s) *
        (((s : ℝ) + 1) ^ (s + 1) / (s : ℝ) ^ s) ^ n *
        (Real.pi + 1 / Real.sqrt n) := by
  rw [fussDyckTotalArea_eq s n]
  have hsum := sum_choose_mul_choose_lt hs hn
  have hbin := (choose_sub_half_choose_succ_bounds hs (by omega : 1 ≤ n)).2
  have hst := stanica_choose_lt hs (by omega : 1 ≤ n)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  set base : ℝ := ((s : ℝ) + 1) ^ (s + 1) / (s : ℝ) ^ s
  have hbase_pos : 0 < base := by dsimp only [base]; positivity
  have hsq_2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by positivity) Real.pi
  have hsq_div : Real.sqrt (((s : ℝ) + 1) / (s : ℝ)) =
      Real.sqrt ((s : ℝ) + 1) / Real.sqrt (s : ℝ) :=
    Real.sqrt_div (by positivity) (s : ℝ)
  have hsq_div' : Real.sqrt ((s : ℝ) / ((s : ℝ) + 1)) =
      Real.sqrt (s : ℝ) / Real.sqrt ((s : ℝ) + 1) :=
    Real.sqrt_div hs_pos.le ((s : ℝ) + 1)
  have hrewrite :
      (1 / 2 : ℝ) *
        ((1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (((s : ℝ) + 1) / (s : ℝ)) *
          (1 / Real.sqrt (n : ℝ)) * base ^ n) =
      (1 / (4 * Real.pi)) * (((s : ℝ) + 1) / (s : ℝ)) * base ^ n *
        ((Real.sqrt (2 * Real.pi) * Real.sqrt ((s : ℝ) / ((s : ℝ) + 1))) / Real.sqrt (n : ℝ)) := by
    rw [hsq_2pi, hsq_div, hsq_div']
    have hsq2_ne : Real.sqrt 2 ≠ 0 := by positivity
    have hsqpi_ne : Real.sqrt Real.pi ≠ 0 := by positivity
    have hsqs_ne : Real.sqrt (s : ℝ) ≠ 0 := by positivity
    have hsqs1_ne : Real.sqrt ((s : ℝ) + 1) ≠ 0 := by positivity
    have hsqn_ne : Real.sqrt (n : ℝ) ≠ 0 := by positivity
    have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqpi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi_pos.le
    have hsqs_sq : Real.sqrt (s : ℝ) ^ 2 = (s : ℝ) := Real.sq_sqrt hs_pos.le
    have hsqs1_sq : Real.sqrt ((s : ℝ) + 1) ^ 2 = (s : ℝ) + 1 := Real.sq_sqrt (by positivity)
    field_simp [hsq2_ne, hsqpi_ne, hsqs_ne, hsqs1_ne, hsqn_ne]
    rw [hsq2_sq, hsqpi_sq, hsqs_sq, hsqs1_sq]
    ring
  have hc_lt : Real.sqrt (2 * Real.pi) * Real.sqrt ((s : ℝ) / ((s : ℝ) + 1)) < 3 :=
    sqrt_two_pi_mul_sqrt_div_lt_three hs
  have hpref_pos : 0 < (1 / (4 * Real.pi)) * (((s : ℝ) + 1) / (s : ℝ)) * base ^ n := by positivity
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hcomb :
      (1 / (4 * Real.pi)) * (((s : ℝ) + 1) / (s : ℝ)) * base ^ n *
          (Real.pi - 2 / Real.sqrt (n : ℝ)) +
        (1 / 2 : ℝ) *
          ((1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (((s : ℝ) + 1) / (s : ℝ)) *
            (1 / Real.sqrt (n : ℝ)) * base ^ n) <
      (1 / (4 * Real.pi)) * (((s : ℝ) + 1) / (s : ℝ)) * base ^ n *
        (Real.pi + 1 / Real.sqrt (n : ℝ)) := by
    rw [hrewrite, ← mul_add]
    refine mul_lt_mul_of_pos_left ?_ hpref_pos
    have hdiv_lt :
        (Real.sqrt (2 * Real.pi) * Real.sqrt ((s : ℝ) / ((s : ℝ) + 1))) / Real.sqrt (n : ℝ) <
          3 / Real.sqrt (n : ℝ) :=
      div_lt_div_of_pos_right hc_lt hsqn_pos
    calc
      Real.pi - 2 / Real.sqrt (n : ℝ) +
          (Real.sqrt (2 * Real.pi) * Real.sqrt ((s : ℝ) / ((s : ℝ) + 1))) / Real.sqrt (n : ℝ)
          < Real.pi - 2 / Real.sqrt (n : ℝ) + 3 / Real.sqrt (n : ℝ) := by linarith
      _ = Real.pi + 1 / Real.sqrt (n : ℝ) := by ring
  have hhalf_eq :
      (1 / 2 : ℝ) *
          ((1 / (2 * Real.pi)) * (((s : ℝ) + 1) / (s : ℝ)) * base ^ n *
            (Real.pi - 2 / Real.sqrt (n : ℝ))) =
        (1 / (4 * Real.pi)) * (((s : ℝ) + 1) / (s : ℝ)) * base ^ n *
          (Real.pi - 2 / Real.sqrt (n : ℝ)) := by
    ring
  dsimp only [base] at hcomb hhalf_eq
  linarith

/-- **Two-Sided Bounds on Total Area (`thm:total_area_bounds`)**: for all integers $s \ge 1$ and
$n \ge 2$,
$$\frac{1}{4\pi} \frac{s + 1}{s} \left(\frac{(s + 1)^{s + 1}}{s^s}\right)^n
    \left(\pi - \frac{5}{\sqrt{n}}\right)
  < A^s_n <
  \frac{1}{4\pi} \frac{s + 1}{s} \left(\frac{(s + 1)^{s + 1}}{s^s}\right)^n
    \left(\pi + \frac{1}{\sqrt{n}}\right).$$ -/
theorem fussDyckTotalArea_bounds_n {s n : ℕ} (hs : 1 ≤ s) (hn : 2 ≤ n) :
    (1 / (4 * Real.pi)) * (((s : ℝ) + 1) / s) *
        (((s : ℝ) + 1) ^ (s + 1) / (s : ℝ) ^ s) ^ n *
        (Real.pi - 5 / Real.sqrt n) <
      fussDyckTotalArea s n ∧
    fussDyckTotalArea s n <
      (1 / (4 * Real.pi)) * (((s : ℝ) + 1) / s) *
        (((s : ℝ) + 1) ^ (s + 1) / (s : ℝ) ^ s) ^ n *
        (Real.pi + 1 / Real.sqrt n) :=
  ⟨fussDyckTotalArea_gt_n hs hn, fussDyckTotalArea_lt_n hs hn⟩

/-- **Total Area Asymptotics in $n$ (`cor:total_n_asymp`)**: for every integer $s \ge 1$, as
$n \to \infty$,
$$A^s_n \sim \frac{1}{4} \frac{s + 1}{s} \left(\frac{(s + 1)^{s + 1}}{s^s}\right)^n.$$ -/
theorem isEquivalent_fussDyckTotalArea_n {s : ℕ} (hs : 1 ≤ s) :
    (fun n : ℕ ↦ fussDyckTotalArea s n) ~[Filter.atTop]
      fun n : ℕ ↦ (1 / 4 : ℝ) * (((s : ℝ) + 1) / s) *
        (((s : ℝ) + 1) ^ (s + 1) / (s : ℝ) ^ s) ^ n := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have htend_low :
      Tendsto (fun n : ℕ ↦ 1 - (5 / Real.pi) * (1 / Real.sqrt (n : ℝ))) atTop (𝓝 (1 : ℝ)) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_sqrt_nat.const_mul (5 / Real.pi))
  have htend_upp :
      Tendsto (fun n : ℕ ↦ 1 + (1 / Real.pi) * (1 / Real.sqrt (n : ℝ))) atTop (𝓝 (1 : ℝ)) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_sqrt_nat.const_mul (1 / Real.pi))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_low htend_upp ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    set base : ℝ := ((s : ℝ) + 1) ^ (s + 1) / (s : ℝ) ^ s
    set M : ℝ := (1 / 4 : ℝ) * (((s : ℝ) + 1) / s) * base ^ n
    have hbase_pos : 0 < base := by dsimp only [base]; positivity
    have hM_pos : 0 < M := by dsimp only [M]; positivity
    have hgt := (fussDyckTotalArea_gt_n hs hn).le
    have hdiv := div_le_div_of_nonneg_right hgt hM_pos.le
    have hlhs :
        ((1 / (4 * Real.pi)) * (((s : ℝ) + 1) / (s : ℝ)) * base ^ n *
          (Real.pi - 5 / Real.sqrt (n : ℝ))) / M =
        1 - (5 / Real.pi) * (1 / Real.sqrt (n : ℝ)) := by
      dsimp only [M]
      have hbase_ne : base ^ n ≠ 0 := (pow_pos hbase_pos n).ne'
      have hs1_ne : (s : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hpi_pos.ne', hs_pos.ne', hs1_ne, hbase_ne]
    dsimp only [base] at hlhs
    rw [hlhs] at hdiv
    exact hdiv
  · filter_upwards [eventually_ge_atTop 2] with n hn
    set base : ℝ := ((s : ℝ) + 1) ^ (s + 1) / (s : ℝ) ^ s
    set M : ℝ := (1 / 4 : ℝ) * (((s : ℝ) + 1) / s) * base ^ n
    have hbase_pos : 0 < base := by dsimp only [base]; positivity
    have hM_pos : 0 < M := by dsimp only [M]; positivity
    have hlt := (fussDyckTotalArea_lt_n hs hn).le
    have hdiv := div_le_div_of_nonneg_right hlt hM_pos.le
    have hrhs :
        ((1 / (4 * Real.pi)) * (((s : ℝ) + 1) / (s : ℝ)) * base ^ n *
          (Real.pi + 1 / Real.sqrt (n : ℝ))) / M =
        1 + (1 / Real.pi) * (1 / Real.sqrt (n : ℝ)) := by
      dsimp only [M]
      have hbase_ne : base ^ n ≠ 0 := (pow_pos hbase_pos n).ne'
      have hs1_ne : (s : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hpi_pos.ne', hs_pos.ne', hs1_ne, hbase_ne]
    dsimp only [base] at hrhs
    rw [hrhs] at hdiv
    exact hdiv

private lemma fussDyckAvgArea_eq_mul_div_choose (s n : ℕ) :
    fussDyckAvgArea s n =
      fussDyckTotalArea s n * ((s : ℝ) * (n : ℝ) + 1) / (((s + 1) * n).choose n : ℝ) := by
  rw [fussDyckAvgArea_def]
  have hfc : ((s * n + 1 : ℕ) : ℝ) * (Nat.fussCatalan s n : ℝ) =
      (((s + 1) * n).choose n : ℝ) := by
    exact_mod_cast Nat.mul_fussCatalan_eq_choose s n
  have hfc_pos : (0 : ℝ) < (Nat.fussCatalan s n : ℝ) := Nat.cast_pos.mpr (Nat.fussCatalan_pos s n)
  have hch_pos : (0 : ℝ) < (((s + 1) * n).choose n : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_mul_of_pos_left n (Nat.succ_pos s)))
  rw [div_eq_div_iff hfc_pos.ne' hch_pos.ne', ← hfc]
  push_cast
  ring

/-- **Lower Bound on Average Area (`thm:average_area_bounds`)**: for all integers $s \ge 1$ and
$n \ge 2$,
$$\frac{1}{2\sqrt{2\pi}} \sqrt{\frac{s + 1}{s}} \left(\pi \sqrt{n} - 5\right)(s n + 1)
  < \frac{A^s_n}{F^s_n}.$$ -/
theorem fussDyckAvgArea_gt_n {s n : ℕ} (hs : 1 ≤ s) (hn : 2 ≤ n) :
    (1 / (2 * Real.sqrt (2 * Real.pi))) * Real.sqrt (((s : ℝ) + 1) / s) *
        (Real.pi * Real.sqrt n - 5) * ((s : ℝ) * n + 1) <
      fussDyckAvgArea s n := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have hpi_sq2 : Real.pi * Real.sqrt 2 < 5 := by
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have hsq2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsq_lt : (Real.pi * Real.sqrt 2) ^ 2 < 25 := by rw [mul_pow, hsq2]; nlinarith
      nlinarith [mul_nonneg hpi_pos.le hsq2_nn]
    have hneg :
        (1 / (2 * Real.sqrt (2 * Real.pi))) * Real.sqrt (((s : ℝ) + 1) / s) *
          (Real.pi * Real.sqrt ((2 : ℕ) : ℝ) - 5) * ((s : ℝ) * (2 : ℕ) + 1) < 0 := by
      have h1 : 0 < (1 / (2 * Real.sqrt (2 * Real.pi))) * Real.sqrt (((s : ℝ) + 1) / s) := by
        positivity
      have h2 : 0 < (s : ℝ) * (2 : ℕ) + 1 := by positivity
      have h3 : Real.pi * Real.sqrt ((2 : ℕ) : ℝ) - 5 < 0 := by
        norm_num at hpi_sq2 ⊢; linarith
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 h3) h2
    exact lt_of_lt_of_le hneg (fussDyckAvgArea_nonneg s 2)
  · have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn3
    have hn_pos : (0 : ℝ) < n := by linarith
    have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hpi_sqn_gt : 5 < Real.pi * Real.sqrt (n : ℝ) := by
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have hsq3 : (5 / 3 : ℝ) < Real.sqrt (n : ℝ) := by
        have hsq : (5 / 3 : ℝ) ^ 2 < Real.sqrt (n : ℝ) ^ 2 := by
          rw [Real.sq_sqrt hn_pos.le]; linarith
        nlinarith
      nlinarith
    have hnum_pos : 0 < Real.pi - 5 / Real.sqrt (n : ℝ) := by
      rw [sub_pos, div_lt_iff₀ hsqn_pos]; linarith
    rw [fussDyckAvgArea_eq_mul_div_choose]
    have hch_pos : (0 : ℝ) < (((s + 1) * n).choose n : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_mul_of_pos_left n (Nat.succ_pos s)))
    have htot_gt := fussDyckTotalArea_gt_n hs hn
    have hst_lt := stanica_choose_lt hs (by omega : 1 ≤ n)
    set base : ℝ := ((s : ℝ) + 1) ^ (s + 1) / (s : ℝ) ^ s
    have hbase_pos : 0 < base := by dsimp only [base]; positivity
    set R : ℝ := Real.sqrt (((s : ℝ) + 1) / (s : ℝ))
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
    have hR_sq : R ^ 2 = ((s : ℝ) + 1) / (s : ℝ) := Real.sq_sqrt (by positivity)
    have hsqn_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    have hupper_den_pos :
        0 < (1 / Real.sqrt (2 * Real.pi)) * R * (1 / Real.sqrt (n : ℝ)) * base ^ n := by
      positivity
    have hstep1 :
        ((1 / (4 * Real.pi)) * (((s : ℝ) + 1) / (s : ℝ)) * base ^ n *
          (Real.pi - 5 / Real.sqrt (n : ℝ)) * ((s : ℝ) * (n : ℝ) + 1)) /
        ((1 / Real.sqrt (2 * Real.pi)) * R * (1 / Real.sqrt (n : ℝ)) * base ^ n) <
        (fussDyckTotalArea s n * ((s : ℝ) * (n : ℝ) + 1)) /
          (((s + 1) * n).choose n : ℝ) := by
      have hnum_lt :
          (1 / (4 * Real.pi)) * (((s : ℝ) + 1) / (s : ℝ)) * base ^ n *
            (Real.pi - 5 / Real.sqrt (n : ℝ)) * ((s : ℝ) * (n : ℝ) + 1) <
          fussDyckTotalArea s n * ((s : ℝ) * (n : ℝ) + 1) :=
        mul_lt_mul_of_pos_right htot_gt (by positivity)
      have hnum_lhs_pos :
          0 < (1 / (4 * Real.pi)) * (((s : ℝ) + 1) / (s : ℝ)) * base ^ n *
            (Real.pi - 5 / Real.sqrt (n : ℝ)) * ((s : ℝ) * (n : ℝ) + 1) := by
        positivity
      rw [div_lt_div_iff₀ hupper_den_pos hch_pos]
      exact mul_lt_mul'' hnum_lt hst_lt hnum_lhs_pos.le hch_pos.le
    have hsimp :
        ((1 / (4 * Real.pi)) * (((s : ℝ) + 1) / (s : ℝ)) * base ^ n *
          (Real.pi - 5 / Real.sqrt (n : ℝ)) * ((s : ℝ) * (n : ℝ) + 1)) /
        ((1 / Real.sqrt (2 * Real.pi)) * R * (1 / Real.sqrt (n : ℝ)) * base ^ n) =
        (1 / (2 * Real.sqrt (2 * Real.pi))) * R *
          (Real.pi * Real.sqrt (n : ℝ) - 5) * ((s : ℝ) * (n : ℝ) + 1) := by
      have hbase_ne : base ^ n ≠ 0 := (pow_pos hbase_pos n).ne'
      have hsq2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsq_pi2 : Real.sqrt (Real.pi * 2) ^ 2 = Real.pi * 2 := Real.sq_sqrt (by positivity)
      rw [← hR_sq]
      field_simp [hpi_pos.ne', hsq2pi_ne, hR_pos.ne', hsqn_pos.ne', hbase_ne]
      rw [hsq_pi2]
      ring
    rw [hsimp] at hstep1
    exact hstep1

/-- **Upper Bound on Average Area (`thm:average_area_bounds`)**: for all integers $s \ge 1$ and
$n \ge 2$,
$$\frac{A^s_n}{F^s_n} <
  \frac{1}{2\sqrt{2\pi}} \sqrt{\frac{s + 1}{s}} \left(\pi \sqrt{n} + 2\right)(s n + 1).$$ -/
theorem fussDyckAvgArea_lt_n {s n : ℕ} (hs : 1 ≤ s) (hn : 2 ≤ n) :
    fussDyckAvgArea s n <
      (1 / (2 * Real.sqrt (2 * Real.pi))) * Real.sqrt (((s : ℝ) + 1) / s) *
        (Real.pi * Real.sqrt n + 2) * ((s : ℝ) * n + 1) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  rw [fussDyckAvgArea_eq_mul_div_choose]
  have hch_pos : (0 : ℝ) < (((s + 1) * n).choose n : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_mul_of_pos_left n (Nat.succ_pos s)))
  have htot_lt := fussDyckTotalArea_lt_n hs hn
  have hst_gt := stanica_choose_gt hs (by omega : 1 ≤ n)
  set base : ℝ := ((s : ℝ) + 1) ^ (s + 1) / (s : ℝ) ^ s
  have hbase_pos : 0 < base := by dsimp only [base]; positivity
  set R : ℝ := Real.sqrt (((s : ℝ) + 1) / (s : ℝ))
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = ((s : ℝ) + 1) / (s : ℝ) := Real.sq_sqrt (by positivity)
  have hsqn_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  set den : ℝ :=
    (1 / Real.sqrt (2 * Real.pi)) * R * (1 / Real.sqrt (n : ℝ)) * base ^ n *
      Real.exp (-1 / (8 * (n : ℝ)))
  have hden_pos : 0 < den := by dsimp only [den]; positivity
  have hstep1 :
      (fussDyckTotalArea s n * ((s : ℝ) * (n : ℝ) + 1)) / (((s + 1) * n).choose n : ℝ) <
      ((1 / (4 * Real.pi)) * (((s : ℝ) + 1) / (s : ℝ)) * base ^ n *
        (Real.pi + 1 / Real.sqrt (n : ℝ)) * ((s : ℝ) * (n : ℝ) + 1)) / den := by
    have hnum_lt :
        fussDyckTotalArea s n * ((s : ℝ) * (n : ℝ) + 1) <
        (1 / (4 * Real.pi)) * (((s : ℝ) + 1) / (s : ℝ)) * base ^ n *
          (Real.pi + 1 / Real.sqrt (n : ℝ)) * ((s : ℝ) * (n : ℝ) + 1) :=
      mul_lt_mul_of_pos_right htot_lt (by positivity)
    have hnum_nn : 0 ≤ fussDyckTotalArea s n * ((s : ℝ) * (n : ℝ) + 1) :=
      mul_nonneg (fussDyckTotalArea_nonneg s n) (by positivity)
    rw [div_lt_div_iff₀ hch_pos hden_pos]
    exact mul_lt_mul'' hnum_lt hst_gt hnum_nn hden_pos.le
  have hsimp :
      ((1 / (4 * Real.pi)) * (((s : ℝ) + 1) / (s : ℝ)) * base ^ n *
        (Real.pi + 1 / Real.sqrt (n : ℝ)) * ((s : ℝ) * (n : ℝ) + 1)) / den =
      (1 / (2 * Real.sqrt (2 * Real.pi))) * R *
        ((Real.pi * Real.sqrt (n : ℝ) + 1) * Real.exp (1 / (8 * (n : ℝ)))) *
        ((s : ℝ) * (n : ℝ) + 1) := by
    dsimp only [den]
    have hbase_ne : base ^ n ≠ 0 := (pow_pos hbase_pos n).ne'
    have hsq2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsq_pi2 : Real.sqrt (Real.pi * 2) ^ 2 = Real.pi * 2 := Real.sq_sqrt (by positivity)
    have hexp_inv : (Real.exp (-1 / (8 * (n : ℝ))))⁻¹ = Real.exp (1 / (8 * (n : ℝ))) := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [← hR_sq, div_eq_mul_inv]
    have hinv_split :
        ((1 / Real.sqrt (2 * Real.pi)) * R * (1 / Real.sqrt (n : ℝ)) * base ^ n *
          Real.exp (-1 / (8 * (n : ℝ))))⁻¹ =
        ((1 / Real.sqrt (2 * Real.pi)) * R * (1 / Real.sqrt (n : ℝ)) * base ^ n)⁻¹ *
          Real.exp (1 / (8 * (n : ℝ))) := by
      rw [mul_inv, hexp_inv]
    rw [hinv_split]
    field_simp [hpi_pos.ne', hsq2pi_ne, hR_pos.ne', hsqn_pos.ne', hbase_ne]
    rw [hsq_pi2]
    ring
  have hexp_bound :
      (Real.pi * Real.sqrt (n : ℝ) + 1) * Real.exp (1 / (8 * (n : ℝ))) <
        Real.pi * Real.sqrt (n : ℝ) + 2 := by
    have hu_pos : (0 : ℝ) < 1 / (8 * (n : ℝ)) := by positivity
    have h1u_pos : (0 : ℝ) < 1 - 1 / (8 * (n : ℝ)) := by
      have : 1 / (8 * (n : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    have hexp_gt : 1 - 1 / (8 * (n : ℝ)) < Real.exp (-1 / (8 * (n : ℝ))) := by
      have h := Real.add_one_lt_exp (show -1 / (8 * (n : ℝ)) ≠ 0 by
        have : (8 * (n : ℝ)) ≠ 0 := by positivity
        exact div_ne_zero (by norm_num) this)
      have hring : 1 - 1 / (8 * (n : ℝ)) = -1 / (8 * (n : ℝ)) + 1 := by ring
      linarith
    have hexp_lt : Real.exp (1 / (8 * (n : ℝ))) < 1 + 1 / (8 * (n : ℝ) - 1) := by
      have hinv_lt : (Real.exp (-1 / (8 * (n : ℝ))))⁻¹ < (1 - 1 / (8 * (n : ℝ)))⁻¹ :=
        inv_strictAnti₀ h1u_pos hexp_gt
      have hexp_eq : (Real.exp (-1 / (8 * (n : ℝ))))⁻¹ = Real.exp (1 / (8 * (n : ℝ))) := by
        rw [← Real.exp_neg]; congr 1; ring
      have h1u_eq : (1 - 1 / (8 * (n : ℝ)))⁻¹ = 1 + 1 / (8 * (n : ℝ) - 1) := by
        field_simp [hn_pos.ne', (show 8 * (n : ℝ) - 1 ≠ 0 by linarith)]
        ring
      linarith
    have hden_ge : Real.pi * Real.sqrt (n : ℝ) + 1 ≤ 8 * (n : ℝ) - 1 := by
      have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
      have hsq_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        have hsq : Real.sqrt (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
          rw [Real.sq_sqrt hn_pos.le]; nlinarith
        nlinarith
      nlinarith
    have hfrac_le : 1 / (8 * (n : ℝ) - 1) ≤ 1 / (Real.pi * Real.sqrt (n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hden_ge
    have ha_pos : 0 < Real.pi * Real.sqrt (n : ℝ) + 1 := by positivity
    calc
      (Real.pi * Real.sqrt (n : ℝ) + 1) * Real.exp (1 / (8 * (n : ℝ)))
          < (Real.pi * Real.sqrt (n : ℝ) + 1) * (1 + 1 / (8 * (n : ℝ) - 1)) :=
            mul_lt_mul_of_pos_left hexp_lt ha_pos
      _ ≤ (Real.pi * Real.sqrt (n : ℝ) + 1) * (1 + 1 / (Real.pi * Real.sqrt (n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (by linarith) ha_pos.le
      _ = Real.pi * Real.sqrt (n : ℝ) + 2 := by
            field_simp [ha_pos.ne']
            ring
  rw [hsimp] at hstep1
  refine hstep1.trans ?_
  have h1 : 0 < (1 / (2 * Real.sqrt (2 * Real.pi))) * R := by positivity
  have h2 : 0 < (s : ℝ) * (n : ℝ) + 1 := by positivity
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hexp_bound h1) h2

/-- **Two-Sided Bounds on Average Area (`thm:average_area_bounds`)**: for all integers $s \ge 1$
and $n \ge 2$,
$$\frac{1}{2\sqrt{2\pi}} \sqrt{\frac{s + 1}{s}} \left(\pi \sqrt{n} - 5\right)(s n + 1)
  < \frac{A^s_n}{F^s_n} <
  \frac{1}{2\sqrt{2\pi}} \sqrt{\frac{s + 1}{s}} \left(\pi \sqrt{n} + 2\right)(s n + 1).$$ -/
theorem fussDyckAvgArea_bounds_n {s n : ℕ} (hs : 1 ≤ s) (hn : 2 ≤ n) :
    (1 / (2 * Real.sqrt (2 * Real.pi))) * Real.sqrt (((s : ℝ) + 1) / s) *
        (Real.pi * Real.sqrt n - 5) * ((s : ℝ) * n + 1) <
      fussDyckAvgArea s n ∧
    fussDyckAvgArea s n <
      (1 / (2 * Real.sqrt (2 * Real.pi))) * Real.sqrt (((s : ℝ) + 1) / s) *
        (Real.pi * Real.sqrt n + 2) * ((s : ℝ) * n + 1) :=
  ⟨fussDyckAvgArea_gt_n hs hn, fussDyckAvgArea_lt_n hs hn⟩

/-- **Average Area Asymptotics in $n$ (`cor:average_n_asymp`)**: for every integer $s \ge 1$, as
$n \to \infty$,
$$\frac{A^s_n}{F^s_n} \sim
  \frac{1}{2} \sqrt{\frac{\pi}{2}} \sqrt{s(s + 1)} \cdot n^{\frac{3}{2}}.$$ -/
theorem isEquivalent_fussDyckAvgArea_n {s : ℕ} (hs : 1 ≤ s) :
    (fun n : ℕ ↦ fussDyckAvgArea s n) ~[Filter.atTop]
      fun n : ℕ ↦ (1 / 2 : ℝ) * Real.sqrt (Real.pi / 2) *
        Real.sqrt ((s : ℝ) * ((s : ℝ) + 1)) * (n : ℝ) ^ (3 / 2 : ℝ) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have htend_inv_n : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have htend_sn : Tendsto (fun n : ℕ ↦ 1 + 1 / ((s : ℝ) * (n : ℝ))) atTop (𝓝 (1 : ℝ)) := by
    have hmul : Tendsto (fun n : ℕ ↦ (1 / (s : ℝ)) * (1 / (n : ℝ))) atTop (𝓝 (0 : ℝ)) := by
      simpa using htend_inv_n.const_mul (1 / (s : ℝ))
    have hcongr : ∀ n : ℕ, 1 / ((s : ℝ) * (n : ℝ)) = (1 / (s : ℝ)) * (1 / (n : ℝ)) := by
      intro n; ring
    simp only [hcongr]
    simpa using tendsto_const_nhds.add hmul
  have htend_low :
      Tendsto (fun n : ℕ ↦
        (1 - (5 / Real.pi) * (1 / Real.sqrt (n : ℝ))) * (1 + 1 / ((s : ℝ) * (n : ℝ))))
        atTop (𝓝 (1 : ℝ)) := by
    have h1 :
        Tendsto (fun n : ℕ ↦ 1 - (5 / Real.pi) * (1 / Real.sqrt (n : ℝ))) atTop (𝓝 (1 : ℝ)) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_sqrt_nat.const_mul (5 / Real.pi))
    simpa using h1.mul htend_sn
  have htend_upp :
      Tendsto (fun n : ℕ ↦
        (1 + (2 / Real.pi) * (1 / Real.sqrt (n : ℝ))) * (1 + 1 / ((s : ℝ) * (n : ℝ))))
        atTop (𝓝 (1 : ℝ)) := by
    have h1 :
        Tendsto (fun n : ℕ ↦ 1 + (2 / Real.pi) * (1 / Real.sqrt (n : ℝ))) atTop (𝓝 (1 : ℝ)) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_sqrt_nat.const_mul (2 / Real.pi))
    simpa using h1.mul htend_sn
  have hmain_eq : ∀ {n : ℕ}, 2 ≤ n →
      (1 / 2 : ℝ) * Real.sqrt (Real.pi / 2) * Real.sqrt ((s : ℝ) * ((s : ℝ) + 1)) *
          (n : ℝ) ^ (3 / 2 : ℝ) =
        (1 / (2 * Real.sqrt (2 * Real.pi))) * Real.sqrt (((s : ℝ) + 1) / (s : ℝ)) *
          (Real.pi * Real.sqrt (n : ℝ)) * ((s : ℝ) * (n : ℝ)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hrpow : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
      have hsplit : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
      rw [hsplit, Real.rpow_add hn_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [hrpow, Real.sqrt_div hpi_pos.le 2, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2) Real.pi,
      Real.sqrt_mul hs_pos.le ((s : ℝ) + 1), Real.sqrt_div (by positivity) (s : ℝ)]
    have hsq2_ne : Real.sqrt 2 ≠ 0 := by positivity
    have hsqpi_ne : Real.sqrt Real.pi ≠ 0 := by positivity
    have hsqs_ne : Real.sqrt (s : ℝ) ≠ 0 := by positivity
    have hsqpi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi_pos.le
    have hsqs_sq : Real.sqrt (s : ℝ) ^ 2 = (s : ℝ) := Real.sq_sqrt hs_pos.le
    field_simp [hsq2_ne, hsqpi_ne, hsqs_ne]
    nlinarith [hsqpi_sq, hsqs_sq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_low htend_upp ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hM_pos : 0 < (1 / 2 : ℝ) * Real.sqrt (Real.pi / 2) *
        Real.sqrt ((s : ℝ) * ((s : ℝ) + 1)) * (n : ℝ) ^ (3 / 2 : ℝ) := by positivity
    have hgt := (fussDyckAvgArea_gt_n hs hn).le
    have hdiv := div_le_div_of_nonneg_right hgt hM_pos.le
    have hlhs :
        ((1 / (2 * Real.sqrt (2 * Real.pi))) * Real.sqrt (((s : ℝ) + 1) / (s : ℝ)) *
          (Real.pi * Real.sqrt (n : ℝ) - 5) * ((s : ℝ) * (n : ℝ) + 1)) /
        ((1 / (2 * Real.sqrt (2 * Real.pi))) * Real.sqrt (((s : ℝ) + 1) / (s : ℝ)) *
          (Real.pi * Real.sqrt (n : ℝ)) * ((s : ℝ) * (n : ℝ))) =
        (1 - (5 / Real.pi) * (1 / Real.sqrt (n : ℝ))) * (1 + 1 / ((s : ℝ) * (n : ℝ))) := by
      have hR_ne : Real.sqrt (((s : ℝ) + 1) / (s : ℝ)) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsq2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hpi_pos.ne', hsq2pi_ne, hR_ne, hsqn_pos.ne', hs_pos.ne', hn_pos.ne']
    change _ ≤ fussDyckAvgArea s n / _
    dsimp only
    rw [hmain_eq hn] at hdiv ⊢
    rw [← hlhs]
    exact hdiv
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hM_pos : 0 < (1 / 2 : ℝ) * Real.sqrt (Real.pi / 2) *
        Real.sqrt ((s : ℝ) * ((s : ℝ) + 1)) * (n : ℝ) ^ (3 / 2 : ℝ) := by positivity
    have hlt := (fussDyckAvgArea_lt_n hs hn).le
    have hdiv := div_le_div_of_nonneg_right hlt hM_pos.le
    have hrhs :
        ((1 / (2 * Real.sqrt (2 * Real.pi))) * Real.sqrt (((s : ℝ) + 1) / (s : ℝ)) *
          (Real.pi * Real.sqrt (n : ℝ) + 2) * ((s : ℝ) * (n : ℝ) + 1)) /
        ((1 / (2 * Real.sqrt (2 * Real.pi))) * Real.sqrt (((s : ℝ) + 1) / (s : ℝ)) *
          (Real.pi * Real.sqrt (n : ℝ)) * ((s : ℝ) * (n : ℝ))) =
        (1 + (2 / Real.pi) * (1 / Real.sqrt (n : ℝ))) * (1 + 1 / ((s : ℝ) * (n : ℝ))) := by
      have hR_ne : Real.sqrt (((s : ℝ) + 1) / (s : ℝ)) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsq2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hpi_pos.ne', hsq2pi_ne, hR_ne, hsqn_pos.ne', hs_pos.ne', hn_pos.ne']
    change fussDyckAvgArea s n / _ ≤ _
    dsimp only
    rw [hmain_eq hn] at hdiv ⊢
    rw [← hrhs]
    exact hdiv

/-- **Average Area Asymptotics for $(n, n)$-Dyck Paths** (Section 5.3 remark, $s = 1$): as
$n \to \infty$,
$$\frac{A^1_n}{F^1_n} \sim \frac{\sqrt{\pi}}{2} \cdot n^{\frac{3}{2}}.$$ -/
theorem isEquivalent_fussDyckAvgArea_one_n :
    (fun n : ℕ ↦ fussDyckAvgArea 1 n) ~[Filter.atTop]
      fun n : ℕ ↦ (Real.sqrt Real.pi / 2) * (n : ℝ) ^ (3 / 2 : ℝ) := by
  have h := isEquivalent_fussDyckAvgArea_n (s := 1) le_rfl
  refine h.congr_right (Eventually.of_forall fun n ↦ ?_)
  have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
  rw [Nat.cast_one, Real.sqrt_div hpi_nn 2]
  have h1 : (1 : ℝ) * (1 + 1) = 2 := by norm_num
  rw [h1]
  have hsq2_ne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hsq2_ne]

/-! ### Large-$s$ bounds and asymptotics (`lem:total_area_bounds_s` through
`cor:average_s_asymp`) -/

private lemma fussDyckTotalArea_intermediate_bounds_s (s n : ℕ) :
    (1 / 2 : ℝ) *
        ((s : ℝ) ^ n * (∑ k ∈ Finset.range (n + 1), (n : ℝ) ^ k / (k.factorial : ℝ)) -
          (((s + 1) * n + 1 : ℝ) / ((s * n + 1 : ℝ))) * (((s + 1) * n).choose n : ℝ)) ≤
      fussDyckTotalArea s n ∧
    fussDyckTotalArea s n ≤
      (1 / 2 : ℝ) *
        (((s : ℝ) + 1) ^ n * (∑ k ∈ Finset.range (n + 1), (n : ℝ) ^ k / (k.factorial : ℝ)) -
          (((s + 1) * n + 1 : ℝ) / ((s * n + 1 : ℝ))) * (((s + 1) * n).choose n : ℝ)) := by
  rw [fussDyckTotalArea_eq s n, choose_succ_mul_add_one s n]
  obtain ⟨hlow, hupp⟩ := sum_choose_mul_choose_bounds_s s n
  exact ⟨by linarith, by linarith⟩

/-- **Bounds on Total Area for Large $s$ (`lem:total_area_bounds_s`)**: for all integers
$s \ge 1$ and $n \ge 0$,
$$\frac{1}{2} \left(s^n \sum_{k=0}^{n} \frac{n^k}{k!}
    - \frac{s + 1}{s} (s + 1)^n \frac{n^n}{n!}\right)
  \le A^s_n \le
  \frac{1}{2} \left((s + 1)^n \sum_{k=0}^{n} \frac{n^k}{k!}
    - s^n \frac{n^n}{n!}\right).$$ -/
theorem fussDyckTotalArea_bounds_s (s n : ℕ) (hs : 1 ≤ s) :
    (1 / 2 : ℝ) *
        ((s : ℝ) ^ n * (∑ k ∈ Finset.range (n + 1), (n : ℝ) ^ k / (k.factorial : ℝ)) -
          (((s : ℝ) + 1) / s) * ((s : ℝ) + 1) ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ))) ≤
      fussDyckTotalArea s n ∧
    fussDyckTotalArea s n ≤
      (1 / 2 : ℝ) *
        (((s : ℝ) + 1) ^ n * (∑ k ∈ Finset.range (n + 1), (n : ℝ) ^ k / (k.factorial : ℝ)) -
          (s : ℝ) ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ))) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hden_pos : (0 : ℝ) < ((s * n + 1 : ℝ)) := by positivity
  obtain ⟨hlow_mid, hupp_mid⟩ := fussDyckTotalArea_intermediate_bounds_s s n
  obtain ⟨hch_low, hch_upp⟩ := choose_succ_mul_elementary_bounds s n
  have hch_nn : (0 : ℝ) ≤ (((s + 1) * n).choose n : ℝ) := Nat.cast_nonneg _
  have hrat_ge1 : (1 : ℝ) ≤ (((s + 1) * n + 1 : ℝ) / ((s * n + 1 : ℝ))) := by
    rw [one_le_div hden_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hrat_le : (((s + 1) * n + 1 : ℝ) / ((s * n + 1 : ℝ))) ≤ ((s : ℝ) + 1) / (s : ℝ) := by
    rw [div_le_div_iff₀ hden_pos hs_pos]; nlinarith
  have hterm_upp :
      (((s + 1) * n + 1 : ℝ) / ((s * n + 1 : ℝ))) * (((s + 1) * n).choose n : ℝ) ≤
        (((s : ℝ) + 1) / (s : ℝ)) * ((s : ℝ) + 1) ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ)) := by
    calc
      (((s + 1) * n + 1 : ℝ) / ((s * n + 1 : ℝ))) * (((s + 1) * n).choose n : ℝ)
          ≤ (((s : ℝ) + 1) / (s : ℝ)) * (((s + 1) * n).choose n : ℝ) :=
            mul_le_mul_of_nonneg_right hrat_le hch_nn
      _ ≤ (((s : ℝ) + 1) / (s : ℝ)) * (((s : ℝ) + 1) ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left hch_upp (by positivity)
      _ = (((s : ℝ) + 1) / (s : ℝ)) * ((s : ℝ) + 1) ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ)) := by
            ring
  have hterm_low :
      (s : ℝ) ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ)) ≤
        (((s + 1) * n + 1 : ℝ) / ((s * n + 1 : ℝ))) * (((s + 1) * n).choose n : ℝ) := by
    calc
      (s : ℝ) ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ))
          ≤ (((s + 1) * n).choose n : ℝ) := hch_low
      _ = 1 * (((s + 1) * n).choose n : ℝ) := (one_mul _).symm
      _ ≤ (((s + 1) * n + 1 : ℝ) / ((s * n + 1 : ℝ))) * (((s + 1) * n).choose n : ℝ) :=
            mul_le_mul_of_nonneg_right hrat_ge1 hch_nn
  exact ⟨by linarith, by linarith⟩

/-- **Total Area Asymptotics in $s$ (`cor:total_s_asymp`)**: for every fixed integer $n \ge 1$, as
$s \to \infty$,
$$A^s_n \sim \frac{1}{2} s^n \left(\sum_{k=0}^{n} \frac{n^k}{k!} - \frac{n^n}{n!}\right).$$ -/
theorem isEquivalent_fussDyckTotalArea_s {n : ℕ} (hn : 1 ≤ n) :
    (fun s : ℕ ↦ fussDyckTotalArea s n) ~[Filter.atTop]
      fun s : ℕ ↦ (1 / 2 : ℝ) * (s : ℝ) ^ n *
        ((∑ k ∈ Finset.range (n + 1), (n : ℝ) ^ k / (k.factorial : ℝ)) -
          (n : ℝ) ^ n / (n.factorial : ℝ)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  set S : ℝ := ∑ k ∈ Finset.range (n + 1), (n : ℝ) ^ k / (k.factorial : ℝ)
  set T : ℝ := (n : ℝ) ^ n / (n.factorial : ℝ)
  have hdiff_pos : 0 < S - T := by
    have hsplit : S = (∑ k ∈ Finset.range n, (n : ℝ) ^ k / (k.factorial : ℝ)) + T := by
      dsimp only [S, T]; rw [Finset.sum_range_succ]
    have h0_mem : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
    have h0_le : (1 : ℝ) ≤ ∑ k ∈ Finset.range n, (n : ℝ) ^ k / (k.factorial : ℝ) := by
      have hterm0 : (n : ℝ) ^ 0 / ((0 : ℕ).factorial : ℝ) = 1 := by simp
      rw [← hterm0]
      exact Finset.single_le_sum (f := fun k : ℕ ↦ (n : ℝ) ^ k / (k.factorial : ℝ))
        (fun _ _ ↦ by positivity) h0_mem
    linarith
  have htend_ratio : Tendsto (fun s : ℕ ↦ ((s : ℝ) + 1) / (s : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    have hcongr : Tendsto (fun s : ℕ ↦ 1 + 1 / (s : ℝ)) atTop (𝓝 (1 : ℝ)) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine hcongr.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with s hs
    have hs_ne : (s : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs).ne'
    field_simp [hs_ne]
  have htend_pow : Tendsto (fun s : ℕ ↦ (((s : ℝ) + 1) / (s : ℝ)) ^ n) atTop (𝓝 (1 : ℝ)) := by
    simpa using htend_ratio.pow n
  have htend_low :
      Tendsto (fun s : ℕ ↦
        (S - (((s : ℝ) + 1) / (s : ℝ)) * (((s : ℝ) + 1) / (s : ℝ)) ^ n * T) / (S - T))
        atTop (𝓝 (1 : ℝ)) := by
    have hnum : Tendsto (fun s : ℕ ↦
        S - (((s : ℝ) + 1) / (s : ℝ)) * (((s : ℝ) + 1) / (s : ℝ)) ^ n * T)
        atTop (𝓝 (S - T)) := by
      simpa using tendsto_const_nhds.sub ((htend_ratio.mul htend_pow).mul_const T)
    simpa [div_self hdiff_pos.ne'] using hnum.div_const (S - T)
  have htend_upp :
      Tendsto (fun s : ℕ ↦
        ((((s : ℝ) + 1) / (s : ℝ)) ^ n * S - T) / (S - T))
        atTop (𝓝 (1 : ℝ)) := by
    have hnum : Tendsto (fun s : ℕ ↦ (((s : ℝ) + 1) / (s : ℝ)) ^ n * S - T)
        atTop (𝓝 (S - T)) := by
      simpa using (htend_pow.mul_const S).sub tendsto_const_nhds
    simpa [div_self hdiff_pos.ne'] using hnum.div_const (S - T)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_low htend_upp ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with s hs
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    have hM_pos : 0 < (1 / 2 : ℝ) * (s : ℝ) ^ n * (S - T) := by positivity
    have hlow := (fussDyckTotalArea_bounds_s s n hs).1
    have hdiv := div_le_div_of_nonneg_right hlow hM_pos.le
    have hlhs :
        ((1 / 2 : ℝ) * ((s : ℝ) ^ n * S -
          (((s : ℝ) + 1) / (s : ℝ)) * ((s : ℝ) + 1) ^ n * T)) /
        ((1 / 2 : ℝ) * (s : ℝ) ^ n * (S - T)) =
        (S - (((s : ℝ) + 1) / (s : ℝ)) * (((s : ℝ) + 1) / (s : ℝ)) ^ n * T) / (S - T) := by
      have hsn_ne : (s : ℝ) ^ n ≠ 0 := (pow_pos hs_pos n).ne'
      rw [div_pow]
      field_simp [hsn_ne, hs_pos.ne', hdiff_pos.ne']
    rw [hlhs] at hdiv
    exact hdiv
  · filter_upwards [eventually_ge_atTop 1] with s hs
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    have hM_pos : 0 < (1 / 2 : ℝ) * (s : ℝ) ^ n * (S - T) := by positivity
    have hupp := (fussDyckTotalArea_bounds_s s n hs).2
    have hdiv := div_le_div_of_nonneg_right hupp hM_pos.le
    have hrhs :
        ((1 / 2 : ℝ) * (((s : ℝ) + 1) ^ n * S - (s : ℝ) ^ n * T)) /
        ((1 / 2 : ℝ) * (s : ℝ) ^ n * (S - T)) =
        ((((s : ℝ) + 1) / (s : ℝ)) ^ n * S - T) / (S - T) := by
      have hsn_ne : (s : ℝ) ^ n ≠ 0 := (pow_pos hs_pos n).ne'
      rw [div_pow]
      field_simp [hsn_ne, hs_pos.ne', hdiff_pos.ne']
    rw [hrhs] at hdiv
    exact hdiv

/-- **Bounds on Average Area for Large $s$ (`lem:average_area_bounds_s`)**: for all integers
$s \ge 1$ and $n \ge 0$,
$$\frac{1}{2}(s n + 1)\left(\frac{s}{s + 1}\right)^n (Q(n) + 1) - \frac{1}{2}((s + 1)n + 1)
  \le \frac{A^s_n}{F^s_n} \le
  \frac{1}{2}(s n + 1)\left(\frac{s + 1}{s}\right)^n (Q(n) + 1) - \frac{1}{2}((s + 1)n + 1).$$ -/
theorem fussDyckAvgArea_bounds_s (s n : ℕ) (hs : 1 ≤ s) :
    (1 / 2 : ℝ) * ((s : ℝ) * n + 1) * ((s : ℝ) / ((s : ℝ) + 1)) ^ n * (ramanujanQ n + 1) -
        (1 / 2 : ℝ) * (((s : ℝ) + 1) * n + 1) ≤
      fussDyckAvgArea s n ∧
    fussDyckAvgArea s n ≤
      (1 / 2 : ℝ) * ((s : ℝ) * n + 1) * (((s : ℝ) + 1) / (s : ℝ)) ^ n * (ramanujanQ n + 1) -
        (1 / 2 : ℝ) * (((s : ℝ) + 1) * n + 1) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hsn1_pos : (0 : ℝ) < ((s * n + 1 : ℝ)) := by positivity
  have hch_pos : (0 : ℝ) < (((s + 1) * n).choose n : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_mul_of_pos_left n (Nat.succ_pos s)))
  obtain ⟨hlow_mid, hupp_mid⟩ := fussDyckTotalArea_intermediate_bounds_s s n
  obtain ⟨hch_low, hch_upp⟩ := choose_succ_mul_elementary_bounds s n
  set S : ℝ := ∑ k ∈ Finset.range (n + 1), (n : ℝ) ^ k / (k.factorial : ℝ)
  have hS_pos : 0 < S := by
    have h0_mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
    have hterm0 : (n : ℝ) ^ 0 / ((0 : ℕ).factorial : ℝ) = 1 := by simp
    have h1 : (1 : ℝ) ≤ S := by
      rw [← hterm0]
      exact Finset.single_le_sum (f := fun k : ℕ ↦ (n : ℝ) ^ k / (k.factorial : ℝ))
        (fun _ _ ↦ by positivity) h0_mem
    linarith
  have hS_eq : S = ((n : ℝ) ^ n / (n.factorial : ℝ)) * (ramanujanQ n + 1) :=
    sum_pow_div_factorial_eq_mul_ramanujanQ_add_one n
  have havg_eq :
      fussDyckAvgArea s n =
        fussDyckTotalArea s n * ((s : ℝ) * (n : ℝ) + 1) / (((s + 1) * n).choose n : ℝ) :=
    fussDyckAvgArea_eq_mul_div_choose s n
  have hmid_div :
      (1 / 2 : ℝ) * (s : ℝ) ^ n * S * ((s : ℝ) * (n : ℝ) + 1) / (((s + 1) * n).choose n : ℝ) -
          (1 / 2 : ℝ) * (((s : ℝ) + 1) * (n : ℝ) + 1) ≤
        fussDyckAvgArea s n ∧
      fussDyckAvgArea s n ≤
        (1 / 2 : ℝ) * ((s : ℝ) + 1) ^ n * S * ((s : ℝ) * (n : ℝ) + 1) /
            (((s + 1) * n).choose n : ℝ) -
          (1 / 2 : ℝ) * (((s : ℝ) + 1) * (n : ℝ) + 1) := by
    rw [havg_eq]
    have h1 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlow_mid hsn1_pos.le) hch_pos.le
    have h2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hupp_mid hsn1_pos.le) hch_pos.le
    have hcancel_sub :
        ((1 / 2 : ℝ) *
            ((((s + 1) * n + 1 : ℝ) / ((s * n + 1 : ℝ))) * (((s + 1) * n).choose n : ℝ)) *
          ((s : ℝ) * (n : ℝ) + 1)) / (((s + 1) * n).choose n : ℝ) =
        (1 / 2 : ℝ) * (((s : ℝ) + 1) * (n : ℝ) + 1) := by
      field_simp [hsn1_pos.ne', hch_pos.ne']
    constructor
    · have hl :
          ((1 / 2 : ℝ) * ((s : ℝ) ^ n * S -
              (((s + 1) * n + 1 : ℝ) / ((s * n + 1 : ℝ))) * (((s + 1) * n).choose n : ℝ)) *
            ((s : ℝ) * (n : ℝ) + 1)) / (((s + 1) * n).choose n : ℝ) =
          (1 / 2 : ℝ) * (s : ℝ) ^ n * S * ((s : ℝ) * (n : ℝ) + 1) / (((s + 1) * n).choose n : ℝ) -
            (1 / 2 : ℝ) * (((s : ℝ) + 1) * (n : ℝ) + 1) := by
        rw [← hcancel_sub]; ring
      linarith
    · have hu :
          ((1 / 2 : ℝ) * (((s : ℝ) + 1) ^ n * S -
              (((s + 1) * n + 1 : ℝ) / ((s * n + 1 : ℝ))) * (((s + 1) * n).choose n : ℝ)) *
            ((s : ℝ) * (n : ℝ) + 1)) / (((s + 1) * n).choose n : ℝ) =
          (1 / 2 : ℝ) * ((s : ℝ) + 1) ^ n * S * ((s : ℝ) * (n : ℝ) + 1) /
              (((s + 1) * n).choose n : ℝ) -
            (1 / 2 : ℝ) * (((s : ℝ) + 1) * (n : ℝ) + 1) := by
        rw [← hcancel_sub]; ring
      linarith
  have hden_upp_pos :
      0 < ((s : ℝ) + 1) ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ)) := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      positivity
  have hden_low_pos :
      0 < (s : ℝ) ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ)) := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      positivity
  constructor
  · have hdiv_ge := div_le_div_of_nonneg_left
      (show 0 ≤ (1 / 2 : ℝ) * (s : ℝ) ^ n * S * ((s : ℝ) * (n : ℝ) + 1) by positivity)
      hch_pos hch_upp
    have hsimp_low :
        ((1 / 2 : ℝ) * (s : ℝ) ^ n * S * ((s : ℝ) * (n : ℝ) + 1)) /
          (((s : ℝ) + 1) ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ))) =
        (1 / 2 : ℝ) * ((s : ℝ) * (n : ℝ) + 1) * ((s : ℝ) / ((s : ℝ) + 1)) ^ n *
          (ramanujanQ n + 1) := by
      rw [hS_eq, div_pow]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [ramanujanQ_zero]
      · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
        have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hsn_ne : (s : ℝ) ^ n ≠ 0 := (pow_pos hs_pos n).ne'
        have hs1n_ne : ((s : ℝ) + 1) ^ n ≠ 0 := by positivity
        field_simp [hn_ne, hfac_ne, hsn_ne, hs1n_ne]
    linarith
  · have hdiv_le := div_le_div_of_nonneg_left
      (show 0 ≤ (1 / 2 : ℝ) * ((s : ℝ) + 1) ^ n * S * ((s : ℝ) * (n : ℝ) + 1) by positivity)
      hden_low_pos hch_low
    have hsimp_upp :
        ((1 / 2 : ℝ) * ((s : ℝ) + 1) ^ n * S * ((s : ℝ) * (n : ℝ) + 1)) /
          ((s : ℝ) ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ))) =
        (1 / 2 : ℝ) * ((s : ℝ) * (n : ℝ) + 1) * (((s : ℝ) + 1) / (s : ℝ)) ^ n *
          (ramanujanQ n + 1) := by
      rw [hS_eq, div_pow]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [ramanujanQ_zero]
      · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
        have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hsn_ne : (s : ℝ) ^ n ≠ 0 := (pow_pos hs_pos n).ne'
        have hs1n_ne : ((s : ℝ) + 1) ^ n ≠ 0 := by positivity
        field_simp [hn_ne, hfac_ne, hsn_ne, hs1n_ne]
    linarith

/-- **Average Area Asymptotics in $s$ (`cor:average_s_asymp`)**: for every fixed integer $n \ge 1$,
as $s \to \infty$,
$$\frac{A^s_n}{F^s_n} \sim \frac{1}{2} s n \cdot Q(n).$$ -/
theorem isEquivalent_fussDyckAvgArea_s {n : ℕ} (hn : 1 ≤ n) :
    (fun s : ℕ ↦ fussDyckAvgArea s n) ~[Filter.atTop]
      fun s : ℕ ↦ (1 / 2 : ℝ) * (s : ℝ) * (n : ℝ) * ramanujanQ n := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hQ_pos : 0 < ramanujanQ n := ramanujanQ_pos hn
  have htend_inv_s : Tendsto (fun s : ℕ ↦ 1 / (s : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have htend_s_div_s1 : Tendsto (fun s : ℕ ↦ (s : ℝ) / ((s : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
    have hsub : Tendsto (fun s : ℕ ↦ 1 - 1 / ((s : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
      have hs1 : Tendsto (fun s : ℕ ↦ 1 / ((s : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using tendsto_const_nhds.sub hs1
    refine hsub.congr fun s ↦ ?_
    have hs1_ne : (s : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hs1_ne]
    ring
  have htend_s1_div_s : Tendsto (fun s : ℕ ↦ ((s : ℝ) + 1) / (s : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    have hadd : Tendsto (fun s : ℕ ↦ 1 + 1 / (s : ℝ)) atTop (𝓝 (1 : ℝ)) := by
      simpa using tendsto_const_nhds.add htend_inv_s
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with s hs
    have hs_ne : (s : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs).ne'
    field_simp [hs_ne]
  have htend_low :
      Tendsto (fun s : ℕ ↦
        ((1 + 1 / ((s : ℝ) * (n : ℝ))) * ((s : ℝ) / ((s : ℝ) + 1)) ^ n * (ramanujanQ n + 1) -
          (1 + 1 / (s : ℝ) + 1 / ((s : ℝ) * (n : ℝ)))) / ramanujanQ n)
        atTop (𝓝 (1 : ℝ)) := by
    have hsn : Tendsto (fun s : ℕ ↦ 1 + 1 / ((s : ℝ) * (n : ℝ))) atTop (𝓝 (1 : ℝ)) := by
      have hmul : Tendsto (fun s : ℕ ↦ (1 / (n : ℝ)) * (1 / (s : ℝ))) atTop (𝓝 (0 : ℝ)) := by
        simpa using htend_inv_s.const_mul (1 / (n : ℝ))
      have hcongr : ∀ s : ℕ, 1 / ((s : ℝ) * (n : ℝ)) = (1 / (n : ℝ)) * (1 / (s : ℝ)) := by
        intro s; ring
      simp only [hcongr]
      simpa using tendsto_const_nhds.add hmul
    have hsub_lim : Tendsto (fun s : ℕ ↦ 1 + 1 / (s : ℝ) + 1 / ((s : ℝ) * (n : ℝ)))
        atTop (𝓝 (1 : ℝ)) := by
      have hsn0 : Tendsto (fun s : ℕ ↦ 1 / ((s : ℝ) * (n : ℝ))) atTop (𝓝 (0 : ℝ)) := by
        have hmul : Tendsto (fun s : ℕ ↦ (1 / (n : ℝ)) * (1 / (s : ℝ))) atTop (𝓝 (0 : ℝ)) := by
          simpa using htend_inv_s.const_mul (1 / (n : ℝ))
        have hcongr : (fun s : ℕ ↦ 1 / ((s : ℝ) * (n : ℝ))) =
            fun s : ℕ ↦ (1 / (n : ℝ)) * (1 / (s : ℝ)) := by ext s; ring
        rw [hcongr]; exact hmul
      simpa using (tendsto_const_nhds.add htend_inv_s).add hsn0
    have hnum : Tendsto (fun s : ℕ ↦
        (1 + 1 / ((s : ℝ) * (n : ℝ))) * ((s : ℝ) / ((s : ℝ) + 1)) ^ n * (ramanujanQ n + 1) -
          (1 + 1 / (s : ℝ) + 1 / ((s : ℝ) * (n : ℝ))))
        atTop (𝓝 (ramanujanQ n)) := by
      have h1 : Tendsto (fun s : ℕ ↦
          (1 + 1 / ((s : ℝ) * (n : ℝ))) * ((s : ℝ) / ((s : ℝ) + 1)) ^ n * (ramanujanQ n + 1))
          atTop (𝓝 (ramanujanQ n + 1)) := by
        simpa using (hsn.mul (htend_s_div_s1.pow n)).mul_const (ramanujanQ n + 1)
      simpa using h1.sub hsub_lim
    simpa [div_self hQ_pos.ne'] using hnum.div_const (ramanujanQ n)
  have htend_upp :
      Tendsto (fun s : ℕ ↦
        ((1 + 1 / ((s : ℝ) * (n : ℝ))) * (((s : ℝ) + 1) / (s : ℝ)) ^ n * (ramanujanQ n + 1) -
          (1 + 1 / (s : ℝ) + 1 / ((s : ℝ) * (n : ℝ)))) / ramanujanQ n)
        atTop (𝓝 (1 : ℝ)) := by
    have hsn : Tendsto (fun s : ℕ ↦ 1 + 1 / ((s : ℝ) * (n : ℝ))) atTop (𝓝 (1 : ℝ)) := by
      have hmul : Tendsto (fun s : ℕ ↦ (1 / (n : ℝ)) * (1 / (s : ℝ))) atTop (𝓝 (0 : ℝ)) := by
        simpa using htend_inv_s.const_mul (1 / (n : ℝ))
      have hcongr : ∀ s : ℕ, 1 / ((s : ℝ) * (n : ℝ)) = (1 / (n : ℝ)) * (1 / (s : ℝ)) := by
        intro s; ring
      simp only [hcongr]
      simpa using tendsto_const_nhds.add hmul
    have hsub_lim : Tendsto (fun s : ℕ ↦ 1 + 1 / (s : ℝ) + 1 / ((s : ℝ) * (n : ℝ)))
        atTop (𝓝 (1 : ℝ)) := by
      have hsn0 : Tendsto (fun s : ℕ ↦ 1 / ((s : ℝ) * (n : ℝ))) atTop (𝓝 (0 : ℝ)) := by
        have hmul : Tendsto (fun s : ℕ ↦ (1 / (n : ℝ)) * (1 / (s : ℝ))) atTop (𝓝 (0 : ℝ)) := by
          simpa using htend_inv_s.const_mul (1 / (n : ℝ))
        have hcongr : (fun s : ℕ ↦ 1 / ((s : ℝ) * (n : ℝ))) =
            fun s : ℕ ↦ (1 / (n : ℝ)) * (1 / (s : ℝ)) := by ext s; ring
        rw [hcongr]; exact hmul
      simpa using (tendsto_const_nhds.add htend_inv_s).add hsn0
    have hnum : Tendsto (fun s : ℕ ↦
        (1 + 1 / ((s : ℝ) * (n : ℝ))) * (((s : ℝ) + 1) / (s : ℝ)) ^ n * (ramanujanQ n + 1) -
          (1 + 1 / (s : ℝ) + 1 / ((s : ℝ) * (n : ℝ))))
        atTop (𝓝 (ramanujanQ n)) := by
      have h1 : Tendsto (fun s : ℕ ↦
          (1 + 1 / ((s : ℝ) * (n : ℝ))) * (((s : ℝ) + 1) / (s : ℝ)) ^ n * (ramanujanQ n + 1))
          atTop (𝓝 (ramanujanQ n + 1)) := by
        simpa using (hsn.mul (htend_s1_div_s.pow n)).mul_const (ramanujanQ n + 1)
      simpa using h1.sub hsub_lim
    simpa [div_self hQ_pos.ne'] using hnum.div_const (ramanujanQ n)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_low htend_upp ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with s hs
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    have hM_pos : 0 < (1 / 2 : ℝ) * (s : ℝ) * (n : ℝ) * ramanujanQ n := by positivity
    have hlow := (fussDyckAvgArea_bounds_s s n hs).1
    have hdiv := div_le_div_of_nonneg_right hlow hM_pos.le
    have hlhs :
        ((1 / 2 : ℝ) * ((s : ℝ) * (n : ℝ) + 1) * ((s : ℝ) / ((s : ℝ) + 1)) ^ n *
            (ramanujanQ n + 1) -
          (1 / 2 : ℝ) * (((s : ℝ) + 1) * (n : ℝ) + 1)) /
        ((1 / 2 : ℝ) * (s : ℝ) * (n : ℝ) * ramanujanQ n) =
        ((1 + 1 / ((s : ℝ) * (n : ℝ))) * ((s : ℝ) / ((s : ℝ) + 1)) ^ n * (ramanujanQ n + 1) -
          (1 + 1 / (s : ℝ) + 1 / ((s : ℝ) * (n : ℝ)))) / ramanujanQ n := by
      field_simp [hs_pos.ne', hn_pos.ne', hQ_pos.ne']
    rw [hlhs] at hdiv
    exact hdiv
  · filter_upwards [eventually_ge_atTop 1] with s hs
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    have hM_pos : 0 < (1 / 2 : ℝ) * (s : ℝ) * (n : ℝ) * ramanujanQ n := by positivity
    have hupp := (fussDyckAvgArea_bounds_s s n hs).2
    have hdiv := div_le_div_of_nonneg_right hupp hM_pos.le
    have hrhs :
        ((1 / 2 : ℝ) * ((s : ℝ) * (n : ℝ) + 1) * (((s : ℝ) + 1) / (s : ℝ)) ^ n *
            (ramanujanQ n + 1) -
          (1 / 2 : ℝ) * (((s : ℝ) + 1) * (n : ℝ) + 1)) /
        ((1 / 2 : ℝ) * (s : ℝ) * (n : ℝ) * ramanujanQ n) =
        ((1 + 1 / ((s : ℝ) * (n : ℝ))) * (((s : ℝ) + 1) / (s : ℝ)) ^ n * (ramanujanQ n + 1) -
          (1 + 1 / (s : ℝ) + 1 / ((s : ℝ) * (n : ℝ)))) / ramanujanQ n := by
      field_simp [hs_pos.ne', hn_pos.ne', hQ_pos.ne']
    rw [hrhs] at hdiv
    exact hdiv

end Papers.arxiv_2610_07671
