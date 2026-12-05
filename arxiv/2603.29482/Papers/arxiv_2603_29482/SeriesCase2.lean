module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berthold-Georg Englert, "Thomas-Fermi
   equation revisited: A variation on a theme by Majorana", arXiv:2603.29482 (v2),
   https://arxiv.org/abs/2603.29482v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29482.Basic
public import Papers.arxiv_2603_29482.MajoranaCase2
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Case (ii) Power Series Expansion around $s = 1$

Power series coefficients $b_n$ for $v(s) = s^2 + \sum_{n=1}^{\infty} b_n (1 - s)^n$, closed
forms for $b_1$ and $b_2$, auxiliary series coefficients $\tilde{b}_n$ for $V'(s)$ and $V(s)$,
algebraic membership in $\mathbb{Q}(\sqrt{73})$, formal power series and analytic identities on
$(0, 1)$, and endpoint boundary sums.

## Main declarations

- `Papers.arxiv_2603_29482.seriesB`, `Papers.arxiv_2603_29482.seriesB_two_eq_formula`,
  `Papers.arxiv_2603_29482.seriesB_two_eq_sqrt73`: Case (ii) power series coefficients $b_n$
  and closed forms $b_1 = \frac{2}{3}\sigma = \frac{1}{3}(\sqrt{73} + 7)$ and
  $b_2 = -(469 + 103\sqrt{73})/456$.
- `Papers.arxiv_2603_29482.seriesB_mem_qSqrt73`,
  `Papers.arxiv_2603_29482.seriesBTilde_mem_qSqrt73`: membership of all $b_n$ and
  $\tilde{b}_n$ in $\mathbb{Q}(\sqrt{73})$ (`Real.IsRatSqrt 73`).
- `Papers.arxiv_2603_29482.seriesBV_fps`, `Papers.arxiv_2603_29482.seriesBV_fps_ode`:
  formal power series representation of $v(1 - X)$ and its Case (ii) Majorana differential
  equation.
- `Papers.arxiv_2603_29482.seriesBTilde`, `Papers.arxiv_2603_29482.seriesBTilde_series_eq`:
  auxiliary sequence $\tilde{b}_n$ and formal power series algebraic identity for $V'(s)$.
- `Papers.arxiv_2603_29482.majoranaV_deriv_series_eq`,
  `Papers.arxiv_2603_29482.majoranaV_series_eq`: analytic series expansions of $V'(s)$ and
  $V(s)$ on $(0, 1)$.
- `Papers.arxiv_2603_29482.seriesB_boundary_sum_zero`,
  `Papers.arxiv_2603_29482.seriesB_boundary_sum_solution`,
  `Papers.arxiv_2603_29482.seriesBTilde_boundary_sum_one`,
  `Papers.arxiv_2603_29482.seriesBTilde_boundary_sum_log_alpha`: endpoint series sums
  $\frac{1}{432}\Lambda^2 = v(0) = \sum_{n=1}^{\infty} b_n$ and
  $\log(2/\alpha) = \frac{2\sigma}{3}\overline{V} = \sum_{n=1}^{\infty} \tilde{b}_n$.

## Source correspondence

- Compiled source `TFM-arXiv-v2.tex` (`arXiv:2603.29482v2`),
  Section 7 (`\label{sec:num2}`, `\label{eq:SB1}`--`\label{eq:SB3b}`).

## Formalization Notes

- None in Section 7.
-/

public section

namespace Papers.arxiv_2603_29482

open Filter Topology MeasureTheory

/-! ### Case (ii) Power Series Coefficients (`\label{eq:SB1}`--`\label{eq:SB2'}`) -/

/-- Case (ii) power series coefficients $b_n$ for $v(s) = s^2 + \sum_{n=1}^{\infty} b_n (1-s)^n$
with $b_0 = 0$, $b_1 = \frac{2}{3}\sigma$, and recurrence `\label{eq:SB2}` for $n \ge 2$. -/
noncomputable def seriesB : ℕ → ℝ
  | 0 => 0
  | 1 => (2 / 3 : ℝ) * sigma
  | n + 2 =>
    -((((n + 2 : ℕ) : ℝ) + 1) * seriesB 1 - (14 / 3 : ℝ))⁻¹ *
      ((14 / 3 : ℝ) * seriesB (n + 2 - 1) +
        (if n + 2 = 2 then (8 : ℝ) else 0) +
        (if n + 2 = 3 then (-8 : ℝ) else 0) +
        (if n + 2 = 4 then (8 / 3 : ℝ) else 0) +
        (1 / 2 : ℝ) * (((n + 2 : ℕ) : ℝ) + 1) *
          (Finset.Ico 2 (n + 2)).attach.sum
            (fun m => seriesB m.1 * seriesB (n + 2 + 1 - m.1)))
termination_by n => n
decreasing_by
  all_goals
    first
    | omega
    | (have := Finset.mem_Ico.mp m.2; omega)

@[simp]
lemma seriesB_zero : seriesB 0 = 0 := by
  simp [seriesB]

@[simp]
lemma seriesB_one_eq_sigma : seriesB 1 = (2 / 3 : ℝ) * sigma := by
  simp [seriesB]

lemma seriesB_one_eq_sqrt73 : seriesB 1 = (1 / 3 : ℝ) * (sqrt73 + 7) := by
  rw [seriesB_one_eq_sigma, sigma_def]
  ring

lemma seriesB_rec {n : ℕ} (hn : 2 ≤ n) :
    seriesB n =
      -(((n : ℝ) + 1) * seriesB 1 - (14 / 3 : ℝ))⁻¹ *
        ((14 / 3 : ℝ) * seriesB (n - 1) +
          (if n = 2 then (8 : ℝ) else 0) +
          (if n = 3 then (-8 : ℝ) else 0) +
          (if n = 4 then (8 / 3 : ℝ) else 0) +
          (1 / 2 : ℝ) * ((n : ℝ) + 1) *
            ∑ m ∈ Finset.Ico 2 n, seriesB m * seriesB (n + 1 - m)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 k]
  simp only [seriesB]
  rw [Finset.sum_attach (Finset.Ico 2 (k + 2))
    (fun m => seriesB m * seriesB (k + 2 + 1 - m))]

private lemma seriesB_denom_pos (n : ℕ) :
    0 < ((n : ℝ) + 1) * seriesB 1 - (14 / 3 : ℝ) := by
  have hb1 : 5 < seriesB 1 := by
    rw [seriesB_one_eq_sqrt73]
    linarith [sqrt73_gt_eight]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

private lemma seriesB_denom_ne_zero (n : ℕ) :
    ((n : ℝ) + 1) * seriesB 1 - (14 / 3 : ℝ) ≠ 0 :=
  (seriesB_denom_pos n).ne'

/-- First formula for $b_2$ in terms of $b_1$. -/
theorem seriesB_two_eq_formula :
    seriesB 2 = -(14 * seriesB 1 + 24) / (9 * seriesB 1 - 14) := by
  rw [seriesB_rec (le_refl 2)]
  have hico2 : ∑ m ∈ Finset.Ico 2 2, seriesB m * seriesB (2 + 1 - m) = 0 := by
    simp
  rw [hico2]
  simp only [Nat.cast_ofNat, ↓reduceIte, mul_zero, add_zero, show (2 : ℕ) - 1 = 1 by omega]
  have hden1 : ((2 : ℝ) + 1) * seriesB 1 - 14 / 3 ≠ 0 := by
    have h := seriesB_denom_ne_zero 2
    push_cast at h
    exact h
  have hden2 : 9 * seriesB 1 - 14 ≠ 0 := by
    intro h
    apply hden1
    linear_combination (1 / 3 : ℝ) * h
  field_simp [hden1, hden2]
  simp
  ring

/-- Closed form $b_2 = -(469 + 103\sqrt{73}) / 456$. -/
theorem seriesB_two_eq_sqrt73 :
    seriesB 2 = -(469 + 103 * sqrt73) / 456 := by
  rw [seriesB_two_eq_formula, seriesB_one_eq_sqrt73]
  have hden : 9 * ((1 / 3 : ℝ) * (sqrt73 + 7)) - 14 ≠ 0 := by
    linarith [sqrt73_gt_eight]
  rw [div_eq_iff hden]
  have hmul :
      -(14 * ((1 / 3 : ℝ) * (sqrt73 + 7)) + 24) * 456 =
        -(469 + 103 * sqrt73) * (9 * ((1 / 3 : ℝ) * (sqrt73 + 7)) - 14) := by
    calc
      -(14 * ((1 / 3 : ℝ) * (sqrt73 + 7)) + 24) * 456
        = -2128 * sqrt73 - 25840 := by ring
      _ = -2128 * sqrt73 - 25840 - 309 * (sqrt73 ^ 2 - 73) := by rw [sqrt73_sq]; ring
      _ = -(469 + 103 * sqrt73) * (9 * ((1 / 3 : ℝ) * (sqrt73 + 7)) - 14) := by ring
  linarith

/-! ### Membership in $\mathbb{Q}(\sqrt{73})$ -/

/-- Every Case (ii) coefficient $b_n$ lies in $\mathbb{Q}(\sqrt{73})$ (Section 7). -/
theorem seriesB_mem_qSqrt73 (n : ℕ) : Real.IsRatSqrt 73 (seriesB n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · rw [seriesB_zero]
      exact Real.isRatSqrt_zero 73
    · rw [seriesB_one_eq_sqrt73]
      have hthird : Real.IsRatSqrt 73 (1 / 3 : ℝ) := by
        simpa using Real.isRatSqrt_ratCast 73 (1 / 3)
      exact hthird.mul (isRatSqrt_sqrt73.add (Real.isRatSqrt_natCast 73 7))
    · set N := k + 2
      have hN : 2 ≤ N := by omega
      rw [seriesB_rec hN]
      have hb1 : Real.IsRatSqrt 73 (seriesB 1) := ih 1 (by omega)
      have h14_3 : Real.IsRatSqrt 73 (14 / 3 : ℝ) := by
        simpa using Real.isRatSqrt_ratCast 73 (14 / 3)
      have h8_3 : Real.IsRatSqrt 73 (8 / 3 : ℝ) := by
        simpa using Real.isRatSqrt_ratCast 73 (8 / 3)
      have hhalf : Real.IsRatSqrt 73 (1 / 2 : ℝ) := by
        simpa using Real.isRatSqrt_ratCast 73 (1 / 2)
      have hden_mem : Real.IsRatSqrt 73 (((N : ℝ) + 1) * seriesB 1 - (14 / 3 : ℝ)) :=
        (((Real.isRatSqrt_natCast 73 N).add (Real.isRatSqrt_one 73)).mul hb1).sub h14_3
      have hd2 : Real.IsRatSqrt 73 (if N = 2 then (8 : ℝ) else 0) := by
        split_ifs
        · exact Real.isRatSqrt_natCast 73 8
        · exact Real.isRatSqrt_zero 73
      have hd3 : Real.IsRatSqrt 73 (if N = 3 then (-8 : ℝ) else 0) := by
        split_ifs
        · exact (Real.isRatSqrt_natCast 73 8).neg
        · exact Real.isRatSqrt_zero 73
      have hd4 : Real.IsRatSqrt 73 (if N = 4 then (8 / 3 : ℝ) else 0) := by
        split_ifs
        · exact h8_3
        · exact Real.isRatSqrt_zero 73
      have hsum : Real.IsRatSqrt 73
          (∑ m ∈ Finset.Ico 2 N, seriesB m * seriesB (N + 1 - m)) := by
        refine isRatSqrt_sum 73 _ fun m hm => ?_
        rcases Finset.mem_Ico.mp hm with ⟨hm2, hmN⟩
        exact (ih m hmN).mul (ih (N + 1 - m) (by omega))
      have ht1 := h14_3.mul (ih (N - 1) (by omega))
      have ht2 := (hhalf.mul ((Real.isRatSqrt_natCast 73 N).add (Real.isRatSqrt_one 73))).mul hsum
      exact hden_mem.inv.neg.mul ((((ht1.add hd2).add hd3).add hd4).add ht2)

/-! ### Formal Power Series ODE for $v(s)$ -/

/-- Formal power series $B(X) = \sum_{n=0}^{\infty} b_n X^n \in \mathbb{R}\llbracket X \rrbracket$
with $b_0 = 0$. -/
noncomputable def seriesBSeries : PowerSeries ℝ :=
  PowerSeries.mk seriesB

/-- Formal power series $V_{\mathrm{fps}}(X) = (1 - X)^2 + \sum_{n=0}^{\infty} b_n X^n$
representing $v(1 - X)$. -/
noncomputable def seriesBV_fps : PowerSeries ℝ :=
  (1 - PowerSeries.X) ^ 2 + PowerSeries.mk seriesB

theorem seriesBSeries_def : seriesBSeries = PowerSeries.mk seriesB := by
  ext n
  simp [seriesBSeries]

theorem seriesBV_fps_def :
    seriesBV_fps = (1 - PowerSeries.X) ^ 2 + PowerSeries.mk seriesB := by
  ext n
  simp [seriesBV_fps]

@[simp]
lemma seriesBSeries_coeff (n : ℕ) : PowerSeries.coeff n seriesBSeries = seriesB n := by
  rw [seriesBSeries, PowerSeries.coeff_mk]

private lemma seriesBV_sub_sq_eq :
    seriesBV_fps - (1 - PowerSeries.X) ^ 2 = seriesBSeries := by
  rw [seriesBV_fps_def, seriesBSeries_def]
  ring

private lemma coeff_one_sub_X_mul_B (A : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.X) * A) =
      PowerSeries.coeff n A - (if 1 ≤ n then PowerSeries.coeff (n - 1) A else 0) := by
  have hdecomp : (1 - PowerSeries.X) * A = A - PowerSeries.X ^ 1 * A := by ring
  rw [hdecomp, map_sub, PowerSeries.coeff_X_pow_mul']

private lemma coeff_X_mul_one_sub_X_mul_B (A : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * (1 - PowerSeries.X) * A) =
      (if 1 ≤ n then PowerSeries.coeff (n - 1) A else 0) -
        (if 2 ≤ n then PowerSeries.coeff (n - 2) A else 0) := by
  have hdecomp : PowerSeries.X * (1 - PowerSeries.X) * A =
      PowerSeries.X ^ 1 * A - PowerSeries.X ^ 2 * A := by ring
  rw [hdecomp, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']

private lemma coeff_X_mul_one_sub_X_cube (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * (1 - PowerSeries.X) ^ 3) =
      (if n = 1 then (1 : ℝ) else 0) - 3 * (if n = 2 then (1 : ℝ) else 0) +
        3 * (if n = 3 then (1 : ℝ) else 0) - (if n = 4 then (1 : ℝ) else 0) := by
  have hdecomp : (PowerSeries.X * (1 - PowerSeries.X) ^ 3 : PowerSeries ℝ) =
      PowerSeries.X ^ 1 - (3 : ℝ) • PowerSeries.X ^ 2 +
        (3 : ℝ) • PowerSeries.X ^ 3 - PowerSeries.X ^ 4 := by
    simp only [Algebra.smul_def, map_ofNat]
    ring
  rw [hdecomp, map_sub, map_add, map_sub, map_smul, map_smul,
    PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_X_pow, smul_eq_mul, smul_eq_mul]

private lemma sum_range_symm_mul_sub_B (a : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), a m * a (N - m) * ((N - m : ℕ) : ℝ) =
      ((N : ℝ) / 2) * ∑ m ∈ Finset.range (N + 1), a m * a (N - m) := by
  have hrefl : ∑ m ∈ Finset.range (N + 1), a m * a (N - m) * ((N - m : ℕ) : ℝ) =
      ∑ m ∈ Finset.range (N + 1), a m * a (N - m) * (m : ℝ) := by
    conv_lhs =>
      rw [← Finset.sum_range_reflect (fun m => a m * a (N - m) * ((N - m : ℕ) : ℝ)) (N + 1)]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hsub : N - (N - m) = m := Nat.sub_sub_self hmN
    rw [Nat.add_sub_cancel, hsub]
    ring
  have hadd :
      (∑ m ∈ Finset.range (N + 1), a m * a (N - m) * ((N - m : ℕ) : ℝ)) +
        (∑ m ∈ Finset.range (N + 1), a m * a (N - m) * (m : ℝ)) =
      (N : ℝ) * ∑ m ∈ Finset.range (N + 1), a m * a (N - m) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hcast : ((N - m : ℕ) : ℝ) + (m : ℝ) = (N : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hmN
    calc
      a m * a (N - m) * ((N - m : ℕ) : ℝ) + a m * a (N - m) * (m : ℝ)
        = a m * a (N - m) * (((N - m : ℕ) : ℝ) + (m : ℝ)) := by ring
      _ = (N : ℝ) * (a m * a (N - m)) := by rw [hcast]; ring
  linarith

private lemma coeff_mul_derivative_B (A : PowerSeries ℝ) (r : ℕ) :
    PowerSeries.coeff r (A * PowerSeries.derivative A) =
      (((r + 1 : ℕ) : ℝ) / 2) *
        ∑ m ∈ Finset.range (r + 2), PowerSeries.coeff m A * PowerSeries.coeff (r + 1 - m) A := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i A * PowerSeries.coeff j (PowerSeries.derivative A)) r]
  have hterm :
      ∑ m ∈ Finset.range (r + 1),
        PowerSeries.coeff m A * PowerSeries.coeff (r - m) (PowerSeries.derivative A) =
      ∑ m ∈ Finset.range (r + 2),
        PowerSeries.coeff m A * PowerSeries.coeff (r + 1 - m) A * ((r + 1 - m : ℕ) : ℝ) := by
    rw [Finset.sum_range_succ
      (fun m => PowerSeries.coeff m A * PowerSeries.coeff (r + 1 - m) A * ((r + 1 - m : ℕ) : ℝ))
      (r + 1)]
    have hzero : PowerSeries.coeff (r + 1) A *
        PowerSeries.coeff (r + 1 - (r + 1)) A * ((r + 1 - (r + 1) : ℕ) : ℝ) = 0 := by
      simp
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hsub : r - m + 1 = r + 1 - m := by omega
    rw [PowerSeries.coeff_derivative, hsub]
    have hcast : ((r - m : ℕ) : ℝ) + 1 = ((r + 1 - m : ℕ) : ℝ) := by
      exact_mod_cast hsub
    linear_combination (PowerSeries.coeff m A * PowerSeries.coeff (r + 1 - m) A) * hcast
  rw [hterm, sum_range_symm_mul_sub_B (fun m => PowerSeries.coeff m A) (r + 1)]

private lemma sum_range_succ_split_B (f : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ Finset.range (N + 1), f m = f 0 + f N + ∑ m ∈ Finset.Ico 1 N, f m := by
  rw [Finset.sum_range_succ, Finset.range_eq_Ico]
  have h1 : ∑ m ∈ Finset.Ico 0 N, f m = f 0 + ∑ m ∈ Finset.Ico 1 N, f m := by
    rw [← Finset.sum_Ico_consecutive f (Nat.zero_le 1) hN]
    simp
  rw [h1]
  ring

private lemma sum_Ico_one_split_B (f : ℕ → ℝ) {N : ℕ} (hN : 2 ≤ N) :
    ∑ m ∈ Finset.Ico 1 N, f m = f 1 + ∑ m ∈ Finset.Ico 2 N, f m := by
  rw [← Finset.sum_Ico_consecutive f (by omega : 1 ≤ 2) hN]
  simp

private lemma seriesBSeries_mul_deriv_eq :
    seriesBSeries * PowerSeries.derivative seriesBSeries =
      (14 / 3 : ℝ) • ((1 - PowerSeries.X) * seriesBSeries) +
        (8 / 3 : ℝ) • (PowerSeries.X * (1 - PowerSeries.X) ^ 3) := by
  ext n
  rcases n with _ | _ | k
  · rw [coeff_mul_derivative_B, map_add, map_smul, map_smul, coeff_one_sub_X_mul_B,
      coeff_X_mul_one_sub_X_cube]
    simp only [seriesBSeries_coeff, ↓reduceIte, seriesB_zero,
      sub_self, zero_ne_one, OfNat.zero_ne_ofNat, smul_eq_mul, mul_zero, add_zero]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  · rw [coeff_mul_derivative_B, map_add, map_smul, map_smul, coeff_one_sub_X_mul_B,
      coeff_X_mul_one_sub_X_cube]
    simp only [seriesBSeries_coeff, le_refl, ↓reduceIte, Nat.sub_self, seriesB_zero, sub_zero,
      smul_eq_mul]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, seriesB_zero, zero_mul, mul_zero, zero_add, add_zero,
      show 2 - 1 = 1 by omega]
    push_cast
    have hb1_sq : seriesB 1 ^ 2 = (14 / 3 : ℝ) * seriesB 1 + (8 / 3 : ℝ) := by
      rw [seriesB_one_eq_sigma]
      have hsig := sigma_sq_eq
      linear_combination (4 / 9 : ℝ) * hsig
    nlinarith [hb1_sq]
  · set N := k + 2
    have hN : 2 ≤ N := by omega
    rw [coeff_mul_derivative_B, map_add, map_smul, map_smul, coeff_one_sub_X_mul_B,
      coeff_X_mul_one_sub_X_cube]
    simp only [seriesBSeries_coeff, show 1 ≤ N by omega, ↓reduceIte,
      show N ≠ 1 by omega, smul_eq_mul, zero_sub]
    have hsplit := sum_range_succ_split_B
      (fun m => seriesB m * seriesB (N + 1 - m)) (by omega : 1 ≤ N + 1)
    have hico1 := sum_Ico_one_split_B
      (fun m => seriesB m * seriesB (N + 1 - m)) (by omega : 2 ≤ N + 1)
    have hico_top :
        ∑ m ∈ Finset.Ico 2 (N + 1), seriesB m * seriesB (N + 1 - m) =
          (∑ m ∈ Finset.Ico 2 N, seriesB m * seriesB (N + 1 - m)) +
            seriesB N * seriesB 1 := by
      rw [Finset.sum_Ico_succ_top hN]
      simp
    simp only [Nat.sub_zero, Nat.sub_self, seriesB_zero, zero_mul, mul_zero, zero_add,
      show N + 1 - 1 = N by omega] at hsplit hico1
    rw [hsplit, hico1, hico_top]
    have hrec := seriesB_rec hN
    have hden := seriesB_denom_ne_zero N
    have hmul :
        (((N : ℝ) + 1) * seriesB 1 - (14 / 3 : ℝ)) * seriesB N =
          -((14 / 3 : ℝ) * seriesB (N - 1) +
            (if N = 2 then (8 : ℝ) else 0) +
            (if N = 3 then (-8 : ℝ) else 0) +
            (if N = 4 then (8 / 3 : ℝ) else 0) +
            (1 / 2 : ℝ) * ((N : ℝ) + 1) *
              ∑ m ∈ Finset.Ico 2 N, seriesB m * seriesB (N + 1 - m)) := by
      rw [hrec, neg_mul, mul_neg, neg_inj, mul_inv_cancel_left₀ hden]
    push_cast
    split_ifs at hmul ⊢
    all_goals
      ring_nf at hmul ⊢
      simp only [Nat.add_comm 1 N] at hmul ⊢
      linarith

private lemma derivative_one_sub_X_sq :
    PowerSeries.derivative ((1 - PowerSeries.X) ^ 2 : PowerSeries ℝ) =
      -(2 : ℝ) • (1 - PowerSeries.X) := by
  have hpoly : ((1 - PowerSeries.X) ^ 2 : PowerSeries ℝ) =
      1 - (2 : ℝ) • PowerSeries.X ^ 1 + PowerSeries.X ^ 2 := by
    simp only [Algebra.smul_def, map_ofNat]
    ring
  ext n
  rw [hpoly, PowerSeries.coeff_derivative, map_add, map_sub, map_smul, map_smul,
    PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  rcases n with _ | _ | k
  · simp [PowerSeries.coeff_one]
  · simp [PowerSeries.coeff_one]
    norm_num
  · simp [PowerSeries.coeff_one, PowerSeries.coeff_X]

/-- The formal power series $V_{\mathrm{fps}}(X) = (1 - X)^2 + \sum_{n=0}^{\infty} b_n X^n$
solves the Case (ii) Majorana differential equation in $\tau = 1 - s$:
$-(V_{\mathrm{fps}}(X) - (1 - X)^2) V'_{\mathrm{fps}}(X) =
-\frac{8}{3}\bigl((1 - X) V_{\mathrm{fps}}(X) - (1 - X)^4\bigr)$. -/
theorem seriesBV_fps_ode :
    -(seriesBV_fps - (1 - PowerSeries.X) ^ 2) * PowerSeries.derivative seriesBV_fps =
      -(8 / 3 : ℝ) • ((1 - PowerSeries.X) * seriesBV_fps - (1 - PowerSeries.X) ^ 4) := by
  rw [seriesBV_sub_sq_eq, seriesBV_fps_def, ← seriesBSeries_def, map_add,
    derivative_one_sub_X_sq, neg_mul, mul_add, seriesBSeries_mul_deriv_eq]
  simp only [Algebra.smul_def]
  have hc1 : algebraMap ℝ (PowerSeries ℝ) (-(2 : ℝ)) = -algebraMap ℝ (PowerSeries ℝ) 2 :=
    map_neg _ _
  have hc2 : algebraMap ℝ (PowerSeries ℝ) (-(8 / 3 : ℝ)) =
      -algebraMap ℝ (PowerSeries ℝ) (8 / 3) :=
    map_neg _ _
  have hc3 : algebraMap ℝ (PowerSeries ℝ) (14 / 3 : ℝ) -
      algebraMap ℝ (PowerSeries ℝ) 2 = algebraMap ℝ (PowerSeries ℝ) (8 / 3) := by
    rw [← map_sub]
    congr 1
    norm_num
  have hpoly : (1 - PowerSeries.X) * ((1 - PowerSeries.X) ^ 2 + seriesBSeries) -
      (1 - PowerSeries.X) ^ 4 =
      (1 - PowerSeries.X) * seriesBSeries + PowerSeries.X * (1 - PowerSeries.X) ^ 3 := by
    ring
  rw [hc1, hc2, hpoly]
  calc
    -(seriesBSeries * (-algebraMap ℝ (PowerSeries ℝ) 2 * (1 - PowerSeries.X)) +
        (algebraMap ℝ (PowerSeries ℝ) (14 / 3) * ((1 - PowerSeries.X) * seriesBSeries) +
          algebraMap ℝ (PowerSeries ℝ) (8 / 3) * (PowerSeries.X * (1 - PowerSeries.X) ^ 3)))
      = -(algebraMap ℝ (PowerSeries ℝ) (14 / 3) - algebraMap ℝ (PowerSeries ℝ) 2) *
          ((1 - PowerSeries.X) * seriesBSeries) -
          algebraMap ℝ (PowerSeries ℝ) (8 / 3) * (PowerSeries.X * (1 - PowerSeries.X) ^ 3) := by
        ring
    _ = -algebraMap ℝ (PowerSeries ℝ) (8 / 3) * ((1 - PowerSeries.X) * seriesBSeries) -
          algebraMap ℝ (PowerSeries ℝ) (8 / 3) * (PowerSeries.X * (1 - PowerSeries.X) ^ 3) := by
        rw [hc3]
    _ = -algebraMap ℝ (PowerSeries ℝ) (8 / 3) *
          ((1 - PowerSeries.X) * seriesBSeries + PowerSeries.X * (1 - PowerSeries.X) ^ 3) := by
        ring

/-! ### Auxiliary Sequence $\tilde{b}_n$ -/

/-- Auxiliary power series coefficients $\tilde{b}_n$ for $V(s)$, with
$\tilde{b}_0 = 0$, $\tilde{b}_1 = 1 + b_2 / b_1$, and
$n \tilde{b}_n = b_{n+1}/b_1 - \sum_{m=1}^{n-1} m \tilde{b}_m b_{n+1-m}/b_1$ for $n \ge 2$. -/
noncomputable def seriesBTilde : ℕ → ℝ
  | 0 => 0
  | 1 => 1 + seriesB 2 / seriesB 1
  | n + 2 =>
    (((n + 2 : ℕ) : ℝ))⁻¹ *
      (seriesB (n + 2 + 1) / seriesB 1 -
        (Finset.Ico 1 (n + 2)).attach.sum
          (fun m => (m.1 : ℝ) * seriesBTilde m.1 * seriesB (n + 2 + 1 - m.1) / seriesB 1))
termination_by n => n
decreasing_by
  have := Finset.mem_Ico.mp m.2
  omega

@[simp]
lemma seriesBTilde_zero : seriesBTilde 0 = 0 := by
  simp [seriesBTilde]

@[simp]
lemma seriesBTilde_one : seriesBTilde 1 = 1 + seriesB 2 / seriesB 1 := by
  simp [seriesBTilde]

lemma seriesBTilde_rec {n : ℕ} (hn : 2 ≤ n) :
    seriesBTilde n =
      (n : ℝ)⁻¹ *
        (seriesB (n + 1) / seriesB 1 -
          ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * seriesBTilde m * seriesB (n + 1 - m) / seriesB 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 k]
  simp only [seriesBTilde]
  rw [Finset.sum_attach (Finset.Ico 1 (k + 2))
    (fun m => (m : ℝ) * seriesBTilde m * seriesB (k + 2 + 1 - m) / seriesB 1)]

private lemma seriesB_one_ne_zero : seriesB 1 ≠ 0 := by
  rw [seriesB_one_eq_sigma]
  have hs := sigma_pos
  linarith

/-- Every auxiliary coefficient $\tilde{b}_n$ lies in $\mathbb{Q}(\sqrt{73})$ (Section 7). -/
theorem seriesBTilde_mem_qSqrt73 (n : ℕ) : Real.IsRatSqrt 73 (seriesBTilde n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · rw [seriesBTilde_zero]
      exact Real.isRatSqrt_zero 73
    · rw [seriesBTilde_one]
      exact (Real.isRatSqrt_one 73).add ((seriesB_mem_qSqrt73 2).div (seriesB_mem_qSqrt73 1))
    · set N := k + 2
      have hN : 2 ≤ N := by omega
      rw [seriesBTilde_rec hN]
      have hb1 : Real.IsRatSqrt 73 (seriesB 1) := seriesB_mem_qSqrt73 1
      have hs : Real.IsRatSqrt 73
          (∑ m ∈ Finset.Ico 1 N, (m : ℝ) * seriesBTilde m * seriesB (N + 1 - m) / seriesB 1) := by
        refine isRatSqrt_sum 73 _ fun m hm => ?_
        have hmN : m < N := (Finset.mem_Ico.mp hm).2
        exact (((Real.isRatSqrt_natCast 73 m).mul (ih m hmN)).mul
          (seriesB_mem_qSqrt73 (N + 1 - m))).div hb1
      exact (Real.isRatSqrt_natCast 73 N).inv.mul
        (((seriesB_mem_qSqrt73 (N + 1)).div hb1).sub hs)

/-- Formal power series algebraic identity for $V'(s)$:
$2\sigma X (1 - X) = 3(V_{\mathrm{fps}}(X) - (1 - X)^2)(1 - \sum_{n=1}^{\infty} n \tilde{b}_n X^n)$.
-/
theorem seriesBTilde_series_eq :
    (2 * sigma) • (PowerSeries.X * (1 - PowerSeries.X)) =
      (3 : ℝ) • ((seriesBV_fps - (1 - PowerSeries.X) ^ 2) *
        (1 - PowerSeries.mk (fun n => (n : ℝ) * seriesBTilde n))) := by
  rw [seriesBV_sub_sq_eq]
  set G : PowerSeries ℝ := 1 - PowerSeries.mk (fun n => (n : ℝ) * seriesBTilde n)
  have hG0 : PowerSeries.coeff 0 G = 1 := by
    simp [G]
  have hG1 : PowerSeries.coeff 1 G = -seriesBTilde 1 := by
    simp [G, PowerSeries.coeff_one]
  have hG_pos : ∀ m : ℕ, 1 ≤ m → PowerSeries.coeff m G = -((m : ℝ) * seriesBTilde m) := by
    intro m hm
    simp [G, PowerSeries.coeff_one, show m ≠ 0 by omega]
  have hleft : (2 * sigma) • (PowerSeries.X * (1 - PowerSeries.X)) =
      (2 * sigma) • (PowerSeries.X * (1 - PowerSeries.X) * (1 : PowerSeries ℝ)) := by
    rw [mul_one]
  rw [hleft]
  ext n
  rcases n with _ | _ | _ | k
  · rw [map_smul, map_smul, coeff_X_mul_one_sub_X_mul_B]
    simp [PowerSeries.coeff_mul]
  · rw [map_smul, map_smul, coeff_X_mul_one_sub_X_mul_B, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i seriesBSeries * PowerSeries.coeff j G) 1,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.not_ofNat_le_one, le_refl, ↓reduceIte, Nat.sub_self, PowerSeries.coeff_one,
      seriesBSeries_coeff, seriesB_zero, zero_mul, zero_add, hG0, mul_one, smul_eq_mul, sub_zero,
      seriesB_one_eq_sigma]
    ring
  · rw [map_smul, map_smul, coeff_X_mul_one_sub_X_mul_B, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i seriesBSeries * PowerSeries.coeff j G) 2,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [le_refl, Nat.reduceLeDiff, ↓reduceIte, Nat.sub_self, PowerSeries.coeff_one,
      one_ne_zero, seriesBSeries_coeff, seriesB_zero, zero_mul, zero_add,
      show 2 - 1 = 1 by omega, hG1, hG0, mul_one, smul_eq_mul, seriesBTilde_one]
    have hb1 : seriesB 1 ≠ 0 := seriesB_one_ne_zero
    have hmul : seriesB 1 * (1 + seriesB 2 / seriesB 1) = seriesB 1 + seriesB 2 := by
      field_simp [hb1]
    have hsig : 3 * seriesB 1 = 2 * sigma := by
      rw [seriesB_one_eq_sigma]
      ring
    linear_combination 3 * hmul + hsig
  · set N := k + 2
    have hN : 2 ≤ N := by omega
    rw [map_smul, map_smul, coeff_X_mul_one_sub_X_mul_B, PowerSeries.coeff_mul,
      ← Finset.Nat.sum_antidiagonal_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff j seriesBSeries * PowerSeries.coeff i G) (N + 1)]
    have hl : (if 1 ≤ N + 1 then PowerSeries.coeff (N + 1 - 1) (1 : PowerSeries ℝ) else 0) -
        (if 2 ≤ N + 1 then PowerSeries.coeff (N + 1 - 2) (1 : PowerSeries ℝ) else 0) = 0 := by
      simp only [PowerSeries.coeff_one, show 1 ≤ N + 1 by omega, show 2 ≤ N + 1 by omega,
        ↓reduceIte, show N + 1 - 1 ≠ 0 by omega, show N + 1 - 2 ≠ 0 by omega, sub_self]
    rw [hl, smul_eq_mul, mul_zero, smul_eq_mul]
    rw [Finset.sum_range_succ, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (by omega : 1 ≤ N + 1)]
    have h01 : Finset.Ico 0 1 = {0} := by decide
    rw [h01, Finset.sum_singleton]
    simp only [Nat.sub_self, seriesBSeries_coeff, seriesB_zero, zero_mul, Nat.sub_zero,
      hG0, mul_one]
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ N)]
    simp only [show N + 1 - N = 1 by omega, hG_pos N (by omega)]
    have hsum_ico :
        ∑ m ∈ Finset.Ico 1 N, seriesB (N + 1 - m) * PowerSeries.coeff m G =
          -∑ m ∈ Finset.Ico 1 N, (m : ℝ) * seriesBTilde m * seriesB (N + 1 - m) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      rcases Finset.mem_Ico.mp hm with ⟨hm1, _⟩
      rw [hG_pos m hm1]
      ring
    rw [hsum_ico]
    have hrec := seriesBTilde_rec hN
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb1 : seriesB 1 ≠ 0 := seriesB_one_ne_zero
    have hmul1 : (N : ℝ) * seriesBTilde N =
        seriesB (N + 1) / seriesB 1 -
          ∑ m ∈ Finset.Ico 1 N, (m : ℝ) * seriesBTilde m * seriesB (N + 1 - m) / seriesB 1 := by
      rw [hrec]
      field_simp [hNne]
    have hsum_mul :
        (∑ m ∈ Finset.Ico 1 N, (m : ℝ) * seriesBTilde m * seriesB (N + 1 - m) / seriesB 1) *
          seriesB 1 =
        ∑ m ∈ Finset.Ico 1 N, (m : ℝ) * seriesBTilde m * seriesB (N + 1 - m) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      exact div_mul_cancel₀ _ hb1
    have hmul2 : (N : ℝ) * seriesBTilde N * seriesB 1 =
        seriesB (N + 1) -
          ∑ m ∈ Finset.Ico 1 N, (m : ℝ) * seriesBTilde m * seriesB (N + 1 - m) := by
      have h := congr_arg (fun z => z * seriesB 1) hmul1
      rw [sub_mul, div_mul_cancel₀ _ hb1, hsum_mul] at h
      exact h
    linarith [hmul2]

/-! ### Analytic `\label{eq:SB2a}` Identities on $(0, 1)$ -/

private lemma abs_le_of_summable {c : ℕ → ℝ} (hc : Summable c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |c n| ≤ C := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc.tendsto_atTop_zero 1 zero_lt_one
  let B : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    (fun n => |c n|)
  refine ⟨max B 1, le_max_of_le_right zero_le_one, fun n => ?_⟩
  by_cases hn : n < N + 1
  · exact (Finset.le_sup' (fun k => |c k|) (Finset.mem_range.mpr hn)).trans (le_max_left _ _)
  · have hlt : dist (c n) 0 < 1 := hN n (by omega)
    rw [Real.dist_eq, sub_zero] at hlt
    exact hlt.le.trans (le_max_right _ _)

private lemma summable_powerSeries_deriv_bound {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * C * r ^ n) := by
  have h1 : Summable (fun n : ℕ => (n : ℝ) ^ 1 * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by simpa [Real.norm_of_nonneg hr0] using hr1)
  have h2 : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
  exact ((h1.add h2).mul_left C).congr fun n => by
    simp only [pow_one]
    push_cast
    ring

private lemma hasDerivAt_powerSeries_tail {c : ℕ → ℝ} (hc : Summable c) {r y : ℝ}
    (hr1 : r < 1) (hy : y ∈ Set.Ioo (-r) r) :
    HasDerivAt (fun z => ∑' n, c (n + 1) * z ^ (n + 1))
      (∑' n, ((n + 1 : ℕ) : ℝ) * c (n + 1) * y ^ n) y := by
  obtain ⟨C, hC0, hC⟩ := abs_le_of_summable hc
  have hr0 : 0 < r := by linarith [hy.1, hy.2]
  have hu := summable_powerSeries_deriv_bound (C := C) hr0.le hr1
  have hg : ∀ (n : ℕ) (z : ℝ), z ∈ Set.Ioo (-r) r →
      HasDerivAt (fun w => c (n + 1) * w ^ (n + 1))
        (((n + 1 : ℕ) : ℝ) * c (n + 1) * z ^ n) z := by
    intro n z _
    refine ((hasDerivAt_pow (n + 1) z).const_mul (c (n + 1))).congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    ring
  have hg' : ∀ (n : ℕ) (z : ℝ), z ∈ Set.Ioo (-r) r →
      ‖((n + 1 : ℕ) : ℝ) * c (n + 1) * z ^ n‖ ≤ ((n + 1 : ℕ) : ℝ) * C * r ^ n := by
    intro n z hz
    have hz_abs : |z| ≤ r := (abs_lt.mpr hz).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (n + 1))]
    have hpow : |z| ^ n ≤ r ^ n := pow_le_pow_left₀ (abs_nonneg z) hz_abs n
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hC (n + 1)) (Nat.cast_nonneg _))
      hpow (pow_nonneg (abs_nonneg z) n) (mul_nonneg (Nat.cast_nonneg _) hC0)
  have hy0 : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨neg_lt_zero.mpr hr0, hr0⟩
  have hg0 : Summable (fun n : ℕ => c (n + 1) * (0 : ℝ) ^ (n + 1)) := by
    simp only [zero_pow (Nat.succ_ne_zero _), mul_zero]
    exact summable_zero
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo (-r) r).isPreconnected
    hg hg' hy0 hg0 hy

private lemma majoranaV_integrand_continuousOn {v : ℝ → ℝ} {b : ℝ} (hb : b < 1)
    (hcont : ContinuousOn v (Set.Icc 0 1))
    (hgt : ∀ r ∈ Set.Ico 0 1, r ^ 2 < v r) :
    ContinuousOn (fun r => r / (v r - r ^ 2)) (Set.Icc 0 b) := by
  have hsub : Set.Icc 0 b ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_right hb.le
  refine continuousOn_id.div ((hcont.mono hsub).sub (continuousOn_id.pow 2)) ?_
  intro r hr
  have hr_ico : r ∈ Set.Ico 0 1 := ⟨hr.1, lt_of_le_of_lt hr.2 hb⟩
  exact (sub_pos.mpr (hgt r hr_ico)).ne'

/-- Analytic series identity for $V'(s)$ on $(0, 1)$ (`\label{eq:SB2a}`, line 1):
$\frac{s}{v(s) - s^2} = \frac{3}{2\sigma(1 - s)}
\left(1 - \sum_{n=1}^{\infty} n \tilde{b}_n (1 - s)^n\right)$. -/
theorem majoranaV_deriv_series_eq {v : ℝ → ℝ} {Lam s : ℝ}
    (hv_sol : IsMajoranaCase2Solution v Lam)
    (hb : Summable seriesB) (hbT : Summable seriesBTilde)
    (hv : ∀ r ∈ Set.Ioo (0 : ℝ) 1, v r = r ^ 2 + ∑' n, seriesB n * (1 - r) ^ n)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    s / (v s - s ^ 2) =
      (3 / (2 * sigma)) * (1 - s)⁻¹ *
        (1 - ∑' n, ((n + 1 : ℕ) : ℝ) * seriesBTilde (n + 1) * (1 - s) ^ (n + 1)) := by
  set y : ℝ := 1 - s
  have hy_pos : 0 < y := sub_pos.mpr hs.2
  have hy_lt1 : y < 1 := by dsimp [y]; linarith [hs.1]
  have h1s_ne : 1 - s ≠ 0 := sub_ne_zero.mpr hs.2.ne'
  have hsig : sigma ≠ 0 := sigma_pos.ne'
  have hv_sub_ne : v s - s ^ 2 ≠ 0 :=
    (sub_pos.mpr (hv_sol.gt_sq ⟨hs.1.le, hs.2⟩)).ne'
  obtain ⟨CB, hCB0, hCB⟩ := abs_le_of_summable hb
  obtain ⟨CT, hCT0, hCT⟩ := abs_le_of_summable hbT
  let G_ps : PowerSeries ℝ := 1 - PowerSeries.mk (fun n => (n : ℝ) * seriesBTilde n)
  have hG0 : PowerSeries.coeff 0 G_ps = 1 := by simp [G_ps]
  have hG_pos : ∀ m : ℕ, 1 ≤ m →
      PowerSeries.coeff m G_ps = -((m : ℝ) * seriesBTilde m) := by
    intro m hm
    simp [G_ps, PowerSeries.coeff_one, show m ≠ 0 by omega]
  have hB_norm : Summable (fun k => ‖PowerSeries.coeff k seriesBSeries * y ^ k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((summable_geometric_of_lt_one hy_pos.le hy_lt1).mul_left CB)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, seriesBSeries_coeff, abs_of_nonneg hy_pos.le]
    exact mul_le_mul_of_nonneg_right (hCB k) (pow_nonneg hy_pos.le k)
  have hG_norm : Summable (fun k => ‖PowerSeries.coeff k G_ps * y ^ k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (summable_powerSeries_deriv_bound (C := max 1 CT) hy_pos.le hy_lt1)
    rcases k with _ | m
    · rw [hG0, pow_zero, mul_one, Real.norm_eq_abs, abs_one]
      simp
    · rw [hG_pos (m + 1) (by omega), Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_pow,
        abs_of_nonneg (Nat.cast_nonneg (m + 1)), abs_of_nonneg hy_pos.le]
      have hm_le : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_succ (m + 1)
      have hc_le : |seriesBTilde (m + 1)| ≤ max 1 CT :=
        (hCT (m + 1)).trans (le_max_right 1 CT)
      have hmax0 : 0 ≤ max 1 CT := le_max_of_le_left zero_le_one
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hm_le hc_le (abs_nonneg _) (by positivity))
        (pow_nonneg hy_pos.le (m + 1))
  have hB_eq : v s - s ^ 2 = ∑' k, PowerSeries.coeff k seriesBSeries * y ^ k := by
    have hv_s := hv s hs
    have hsub : v s - s ^ 2 = ∑' k, seriesB k * (1 - s) ^ k := by linarith
    rw [hsub]
    refine tsum_congr fun k => ?_
    rw [seriesBSeries_coeff]
  have hG_sum : Summable (fun k => PowerSeries.coeff k G_ps * y ^ k) :=
    Summable.of_norm hG_norm
  have hG_eq : 1 - ∑' n, ((n + 1 : ℕ) : ℝ) * seriesBTilde (n + 1) * y ^ (n + 1) =
      ∑' k, PowerSeries.coeff k G_ps * y ^ k := by
    rw [hG_sum.tsum_eq_zero_add, hG0, pow_zero, mul_one, sub_eq_add_neg, ← tsum_neg]
    congr 1
    refine tsum_congr fun n => ?_
    rw [hG_pos (n + 1) (by omega)]
    ring
  have hprod : (v s - s ^ 2) *
      (1 - ∑' n, ((n + 1 : ℕ) : ℝ) * seriesBTilde (n + 1) * y ^ (n + 1)) =
      ∑' n, PowerSeries.coeff n (seriesBSeries * G_ps) * y ^ n := by
    rw [hB_eq, hG_eq, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hB_norm hG_norm]
    refine tsum_congr fun n => ?_
    have hcoeff : PowerSeries.coeff n (seriesBSeries * G_ps) =
        ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k seriesBSeries * PowerSeries.coeff (n - k) G_ps := by
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i seriesBSeries * PowerSeries.coeff j G_ps) n]
    rw [hcoeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc
      PowerSeries.coeff k seriesBSeries * y ^ k *
          (PowerSeries.coeff (n - k) G_ps * y ^ (n - k))
        = PowerSeries.coeff k seriesBSeries * PowerSeries.coeff (n - k) G_ps *
            (y ^ k * y ^ (n - k)) := by ring
      _ = PowerSeries.coeff k seriesBSeries * PowerSeries.coeff (n - k) G_ps * y ^ n := by
          rw [← pow_add, Nat.add_sub_of_le hkn]
  have hfps : (3 : ℝ) • (seriesBSeries * G_ps) =
      (2 * sigma) • (PowerSeries.X * (1 - PowerSeries.X)) := by
    rw [← seriesBV_sub_sq_eq]
    exact seriesBTilde_series_eq.symm
  have h3 : 3 * ((v s - s ^ 2) *
      (1 - ∑' n, ((n + 1 : ℕ) : ℝ) * seriesBTilde (n + 1) * y ^ (n + 1))) =
      2 * sigma * y * (1 - y) := by
    rw [hprod, ← tsum_mul_left]
    have hlhs : (∑' n, 3 * (PowerSeries.coeff n (seriesBSeries * G_ps) * y ^ n)) =
        ∑' n, PowerSeries.coeff n ((3 : ℝ) • (seriesBSeries * G_ps)) * y ^ n := by
      refine tsum_congr fun n => ?_
      rw [map_smul, smul_eq_mul]
      ring
    rw [hlhs, hfps]
    have hdecomp : (PowerSeries.X * (1 - PowerSeries.X) : PowerSeries ℝ) =
        PowerSeries.X ^ 1 - PowerSeries.X ^ 2 := by ring
    have hfin : ∀ n ∉ Finset.range 3,
        PowerSeries.coeff n ((2 * sigma) • (PowerSeries.X * (1 - PowerSeries.X))) * y ^ n =
          0 := by
      intro n hn
      have hn3 : 3 ≤ n := by simpa [Finset.mem_range] using hn
      simp only [map_smul, hdecomp, map_sub, PowerSeries.coeff_X_pow,
        show n ≠ 1 by omega, show n ≠ 2 by omega, ↓reduceIte, sub_self, smul_zero, zero_mul]
    rw [tsum_eq_sum hfin, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [map_smul, hdecomp, map_sub, PowerSeries.coeff_X_pow, smul_eq_mul]
    norm_num
    ring
  rw [show 1 - y = s by dsimp [y]; ring] at h3
  field_simp [hv_sub_ne, hsig, h1s_ne]
  linarith [h3]

private lemma seriesBTilde_tsum_shift (s : ℝ) :
    ∑' n, seriesBTilde (n + 1) * (1 - s) ^ (n + 1) =
      ∑' n, seriesBTilde n * (1 - s) ^ n := by
  by_cases hsum : Summable (fun n => seriesBTilde n * (1 - s) ^ n)
  · rw [← Summable.sum_add_tsum_nat_add 1 hsum]
    simp
  · have hsum1 : ¬ Summable (fun n => seriesBTilde (n + 1) * (1 - s) ^ (n + 1)) := by
      rwa [summable_nat_add_iff (f := fun n => seriesBTilde n * (1 - s) ^ n) 1]
    rw [tsum_eq_zero_of_not_summable hsum, tsum_eq_zero_of_not_summable hsum1]

private lemma tendsto_one_sub_nhdsWithin_Ioo_zero :
    Tendsto (fun s : ℝ => 1 - s) (nhdsWithin 0 (Set.Ioo 0 1)) (nhdsWithin 1 (Set.Iio 1)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hcont : ContinuousAt (fun s : ℝ => 1 - s) 0 :=
      (continuous_const.sub continuous_id).continuousAt
    have hlim : Tendsto (fun s : ℝ => 1 - s) (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (1 - 0)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hlim
  · filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Set.mem_Iio, sub_lt_self_iff]
    exact hs.1

private lemma nhdsWithin_zero_Ioo_neBot_case2 :
    Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)) := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
  simp

private lemma nhdsWithin_one_Iio_neBot_case2 :
    Filter.NeBot (nhdsWithin (1 : ℝ) (Set.Iio 1)) := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio]
  simp

private lemma nhdsWithin_one_Ioo_eq_Iio :
    nhdsWithin (1 : ℝ) (Set.Ioo 0 1) = nhdsWithin 1 (Set.Iio 1) := by
  apply le_antisymm
  · exact nhdsWithin_mono 1 (fun _ hs => hs.2)
  · rw [nhdsWithin_le_iff, mem_nhdsWithin_iff_eventually]
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with s hspos hlt
    exact ⟨hspos, hlt⟩

/-- Analytic series identity for $V(s)$ on $(0, 1)$ (`\label{eq:SB2a}`, line 2):
$V(s) = \frac{3}{2\sigma}\left(-\log(1 - s) + \sum_{n=1}^{\infty} \tilde{b}_n (1 - s)^n
- \sum_{n=1}^{\infty} \tilde{b}_n\right)$. -/
theorem majoranaV_series_eq {v : ℝ → ℝ} {Lam s : ℝ}
    (hv_sol : IsMajoranaCase2Solution v Lam)
    (hb : Summable seriesB) (hbT : Summable seriesBTilde)
    (hv : ∀ r ∈ Set.Ioo (0 : ℝ) 1, v r = r ^ 2 + ∑' n, seriesB n * (1 - r) ^ n)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    majoranaV v s = (3 / (2 * sigma)) *
      (-Real.log (1 - s) + ∑' n, seriesBTilde (n + 1) * (1 - s) ^ (n + 1) -
        ∑' n, seriesBTilde (n + 1)) := by
  let W : ℝ → ℝ := fun r => (3 / (2 * sigma)) *
    (-Real.log (1 - r) + ∑' n, seriesBTilde (n + 1) * (1 - r) ^ (n + 1) -
      ∑' n, seriesBTilde (n + 1))
  let F : ℝ → ℝ := fun r => majoranaV v r - W r
  have hF_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F 0 r := by
    intro r hr
    have hdV : HasDerivAt (majoranaV v) (r / (v r - r ^ 2)) r :=
      majoranaV_hasDerivAt hr hv_sol.continuousOn (fun t ht => hv_sol.gt_sq ht)
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr.2
    have h1r_ne : 1 - r ≠ 0 := h1r_pos.ne'
    have hd_sub : HasDerivAt (fun t : ℝ => 1 - t) (-1) r := by
      simpa using (hasDerivAt_id r).const_sub (1 : ℝ)
    have hd_log : HasDerivAt (fun t : ℝ => -Real.log (1 - t)) (-((1 - r)⁻¹ * (-1))) r :=
      ((Real.hasDerivAt_log h1r_ne).comp r hd_sub).neg
    set R : ℝ := (|1 - r| + 1) / 2
    have hy_abs : |1 - r| < 1 := by
      rw [abs_of_pos h1r_pos]
      linarith [hr.1]
    have hR1 : R < 1 := by dsimp [R]; linarith
    have hy_lt_R : |1 - r| < R := by dsimp [R]; linarith
    have hy_mem : 1 - r ∈ Set.Ioo (-R) R := abs_lt.mp hy_lt_R
    have hd_ps := hasDerivAt_powerSeries_tail hbT hR1 hy_mem
    have hd_tail :
        HasDerivAt (fun t : ℝ => ∑' n, seriesBTilde (n + 1) * (1 - t) ^ (n + 1))
          ((∑' n, ((n + 1 : ℕ) : ℝ) * seriesBTilde (n + 1) * (1 - r) ^ n) * (-1)) r :=
      hd_ps.comp r hd_sub
    have hd_W : HasDerivAt W (r / (v r - r ^ 2)) r := by
      have hcomb := ((hd_log.add hd_tail).sub
        (hasDerivAt_const r (∑' n, seriesBTilde (n + 1)))).const_mul (3 / (2 * sigma))
      refine hcomb.congr_deriv ?_
      have hmul : (1 - r) * ∑' n, ((n + 1 : ℕ) : ℝ) * seriesBTilde (n + 1) * (1 - r) ^ n =
          ∑' n, ((n + 1 : ℕ) : ℝ) * seriesBTilde (n + 1) * (1 - r) ^ (n + 1) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun n => ?_
        rw [pow_succ]
        ring
      have hshift :
          ∑' n, ((n + 1 : ℕ) : ℝ) * seriesBTilde (n + 1) * (1 - r) ^ n =
            (1 - r)⁻¹ *
              ∑' n, ((n + 1 : ℕ) : ℝ) * seriesBTilde (n + 1) * (1 - r) ^ (n + 1) := by
        rw [← hmul, inv_mul_cancel_left₀ h1r_ne]
      rw [hshift, majoranaV_deriv_series_eq hv_sol hb hbT hv hr]
      ring
    exact (hdV.sub hd_W).congr_deriv (sub_self _)
  have hF_diff : DifferentiableOn ℝ F (Set.Ioo 0 1) := fun r hr =>
    (hF_deriv r hr).differentiableAt.differentiableWithinAt
  have hF_deriv_zero : Set.EqOn (deriv F) 0 (Set.Ioo 0 1) := fun r hr =>
    (hF_deriv r hr).deriv
  have hF_const : ∀ r ∈ Set.Ioo (0 : ℝ) 1, F r = F s := fun r hr =>
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (0 : ℝ) 1).isPreconnected
      hF_diff hF_deriv_zero hr hs
  have hF_lim_s : Tendsto F (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (F s)) :=
    tendsto_const_nhds.congr'
      (by filter_upwards [self_mem_nhdsWithin] with r hr using (hF_const r hr).symm)
  have hV_lim0 : Tendsto (majoranaV v) (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) := by
    have hcont_int := majoranaV_integrand_continuousOn (by norm_num : (1 / 2 : ℝ) < 1)
      hv_sol.continuousOn (fun r hr => hv_sol.gt_sq hr)
    have hprim : ContinuousOn (majoranaV v) (Set.uIcc 0 (1 / 2)) :=
      intervalIntegral.continuousOn_primitive_interval'
        (hcont_int.intervalIntegrable_of_Icc (by norm_num)) Set.left_mem_uIcc
    rw [Set.uIcc_of_le (by norm_num)] at hprim
    have hc : Tendsto (majoranaV v) (nhdsWithin 0 (Set.Icc 0 (1 / 2))) (nhds 0) := by
      simpa [majoranaV_zero] using (hprim 0 ⟨le_rfl, by norm_num⟩).tendsto
    have hle : nhdsWithin (0 : ℝ) (Set.Ioo 0 1) ≤ nhdsWithin 0 (Set.Icc 0 (1 / 2)) := by
      rw [nhdsWithin_le_iff, mem_nhdsWithin_iff_eventually]
      filter_upwards [eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with r hr_lt hr_ioo
      exact ⟨hr_ioo.1.le, hr_lt.le⟩
    exact hc.mono_left hle
  have hW_lim0 : Tendsto W (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) := by
    have htsum_eq : ∑' n, seriesBTilde (n + 1) = ∑' n, seriesBTilde n := by
      rw [← Summable.sum_add_tsum_nat_add 1 hbT]
      simp
    have hrad : Tendsto (fun x : ℝ => ∑' n, seriesBTilde n * x ^ n)
        (nhdsWithin 1 (Set.Iio 1)) (nhds (∑' n, seriesBTilde n)) :=
      Real.tendsto_tsum_powerSeries_nhdsWithin_lt hbT.hasSum.tendsto_sum_nat
    have hcomp : Tendsto (fun r : ℝ => ∑' n, seriesBTilde (n + 1) * (1 - r) ^ (n + 1))
        (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (∑' n, seriesBTilde (n + 1))) := by
      rw [htsum_eq]
      exact (hrad.comp tendsto_one_sub_nhdsWithin_Ioo_zero).congr
        fun r => (seriesBTilde_tsum_shift r).symm
    have hlog : Tendsto (fun r : ℝ => -Real.log (1 - r))
        (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) := by
      have hcont : ContinuousAt (fun r : ℝ => -Real.log (1 - r)) (0 : ℝ) := by
        refine ((Real.continuousAt_log (by norm_num)).comp
          ((continuous_const.sub continuous_id).continuousAt)).neg
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hW := ((hlog.add hcomp).sub_const (∑' n, seriesBTilde (n + 1))).const_mul (3 / (2 * sigma))
    simpa only [zero_add, sub_self, mul_zero] using hW
  have hF_lim0 : Tendsto F (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) := by
    simpa only [sub_self] using hV_lim0.sub hW_lim0
  have : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)) := nhdsWithin_zero_Ioo_neBot_case2
  have hFs : F s = 0 := tendsto_nhds_unique hF_lim_s hF_lim0
  exact sub_eq_zero.mp hFs

/-! ### Endpoint Series Sums -/

/-- Endpoint boundary sum $\frac{1}{432}\Lambda^2 = v(0) = \sum_{n=0}^{\infty} b_n$ via Abel's
radial limit theorem for power series. -/
theorem seriesB_boundary_sum_zero {v : ℝ → ℝ} {Lam : ℝ}
    (hb : Summable seriesB)
    (hv0 : v 0 = (1 / 432 : ℝ) * Lam ^ 2)
    (hv_cont : ContinuousWithinAt v (Set.Icc 0 1) 0)
    (hv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, v s = s ^ 2 + ∑' n, seriesB n * (1 - s) ^ n) :
    (1 / 432 : ℝ) * Lam ^ 2 = v 0 ∧ v 0 = ∑' n, seriesB n := by
  have hrad : Tendsto (fun x : ℝ => ∑' n, seriesB n * x ^ n)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (∑' n, seriesB n)) :=
    Real.tendsto_tsum_powerSeries_nhdsWithin_lt hb.hasSum.tendsto_sum_nat
  have hcomp : Tendsto (fun s : ℝ => ∑' n, seriesB n * (1 - s) ^ n)
      (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (∑' n, seriesB n)) :=
    hrad.comp tendsto_one_sub_nhdsWithin_Ioo_zero
  have hsq : Tendsto (fun s : ℝ => s ^ 2) (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) := by
    have hc : ContinuousAt (fun s : ℝ => s ^ 2) 0 := (continuous_pow 2).continuousAt
    have ht : Tendsto (fun s : ℝ => s ^ 2) (nhdsWithin 0 (Set.Ioo 0 1)) (nhds ((0 : ℝ) ^ 2)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa using ht
  have hv_lim : Tendsto v (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (∑' n, seriesB n)) := by
    have hsum := hsq.add hcomp
    rw [zero_add] at hsum
    exact hsum.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs using (hv s hs).symm)
  have hv_lim0 : Tendsto v (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (v 0)) :=
    hv_cont.tendsto.mono_left (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
  have : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)) := nhdsWithin_zero_Ioo_neBot_case2
  exact ⟨hv0.symm, tendsto_nhds_unique hv_lim0 hv_lim⟩

/-- Endpoint boundary sum $\frac{2\sigma}{3}\overline{V} = \sum_{n=1}^{\infty} \tilde{b}_n$ via
the regularized limit $\overline{V} = \lim_{s \to 1^-}
\bigl(-\frac{3}{2\sigma}\log(1-s) - V(s)\bigr)$. -/
theorem seriesBTilde_boundary_sum_one {V : ℝ → ℝ} {VBar : ℝ}
    (hbT : Summable seriesBTilde)
    (hV : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      V s = (3 / (2 * sigma)) *
        (-Real.log (1 - s) +
          ∑' n, seriesBTilde (n + 1) * (1 - s) ^ (n + 1) - ∑' n, seriesBTilde (n + 1)))
    (hVBar : Tendsto (fun s => -(3 / (2 * sigma)) * Real.log (1 - s) - V s)
      (nhdsWithin 1 (Set.Iio 1)) (nhds VBar)) :
    (2 * sigma / 3) * VBar = ∑' n, seriesBTilde (n + 1) := by
  have hcont_ps : Tendsto (fun x : ℝ => ∑' n, seriesBTilde n * x ^ n) (nhds 0) (nhds 0) := by
    have hdom : Tendsto (fun x : ℝ => ∑' n, seriesBTilde n * x ^ n) (nhds 0)
        (nhds (∑' n, seriesBTilde n * (0 : ℝ) ^ n)) := by
      refine tendsto_tsum_of_dominated_convergence hbT.abs (fun n => ?_) ?_
      · exact ((continuous_pow n).const_mul (seriesBTilde n)).continuousAt.tendsto
      · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with x hx n
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        have hx1 : |x| ≤ 1 := by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
          exact hx.le
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx1)
    have h0 : ∑' n, seriesBTilde n * (0 : ℝ) ^ n = 0 := by
      rw [tsum_eq_single 0]
      · simp
      · intro n hn
        simp [hn]
    rwa [h0] at hdom
  have h1s : Tendsto (fun s : ℝ => 1 - s) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have hc : ContinuousAt (fun s : ℝ => 1 - s) 1 :=
      (continuous_const.sub continuous_id).continuousAt
    have ht : Tendsto (fun s : ℝ => 1 - s) (nhdsWithin 1 (Set.Iio 1)) (nhds (1 - 1)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa using ht
  have htail : Tendsto (fun s : ℝ => ∑' n, seriesBTilde (n + 1) * (1 - s) ^ (n + 1))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    refine (hcont_ps.comp h1s).congr fun s => (seriesBTilde_tsum_shift s).symm
  have hreg_lim :
      Tendsto (fun s => -(3 / (2 * sigma)) * Real.log (1 - s) - V s)
        (nhdsWithin 1 (Set.Iio 1)) (nhds ((3 / (2 * sigma)) * ∑' n, seriesBTilde (n + 1))) := by
    have h1 := ((tendsto_const_nhds (x := ∑' n, seriesBTilde (n + 1))).sub htail).const_mul
      (3 / (2 * sigma))
    rw [sub_zero] at h1
    refine h1.congr' ?_
    rw [← nhdsWithin_one_Ioo_eq_Iio]
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hV s hs]
    ring
  have : Filter.NeBot (nhdsWithin (1 : ℝ) (Set.Iio 1)) := nhdsWithin_one_Iio_neBot_case2
  have heq : VBar = (3 / (2 * sigma)) * ∑' n, seriesBTilde (n + 1) :=
    tendsto_nhds_unique hVBar hreg_lim
  have hsig : sigma ≠ 0 := sigma_pos.ne'
  rw [heq]
  field_simp [hsig]

/-- Endpoint boundary sum `\label{eq:SB3a}` for any Case (ii) Majorana solution $v$:
$\frac{1}{432}\Lambda^2 = v(0) = \sum_{n=0}^{\infty} b_n = \sum_{n=1}^{\infty} b_n$. -/
theorem seriesB_boundary_sum_solution {v : ℝ → ℝ} {Lam : ℝ}
    (hv_sol : IsMajoranaCase2Solution v Lam)
    (hb : Summable seriesB)
    (hv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, v s = s ^ 2 + ∑' n, seriesB n * (1 - s) ^ n) :
    (1 / 432 : ℝ) * Lam ^ 2 = v 0 ∧
      v 0 = ∑' n, seriesB n ∧ v 0 = ∑' n, seriesB (n + 1) := by
  have hrad : Tendsto (fun x : ℝ => ∑' n, seriesB n * x ^ n)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (∑' n, seriesB n)) :=
    Real.tendsto_tsum_powerSeries_nhdsWithin_lt hb.hasSum.tendsto_sum_nat
  have hcomp : Tendsto (fun s : ℝ => ∑' n, seriesB n * (1 - s) ^ n)
      (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (∑' n, seriesB n)) :=
    hrad.comp tendsto_one_sub_nhdsWithin_Ioo_zero
  have hsq : Tendsto (fun s : ℝ => s ^ 2) (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) := by
    have hc : ContinuousAt (fun s : ℝ => s ^ 2) 0 := (continuous_pow 2).continuousAt
    have ht : Tendsto (fun s : ℝ => s ^ 2) (nhdsWithin 0 (Set.Ioo 0 1)) (nhds ((0 : ℝ) ^ 2)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa using ht
  have hv_lim : Tendsto v (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (∑' n, seriesB n)) := by
    have hsum := hsq.add hcomp
    rw [zero_add] at hsum
    exact hsum.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs using (hv s hs).symm)
  have hv_lim0 : Tendsto v (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (v 0)) :=
    (hv_sol.continuousOn 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left
      (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
  have : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)) := nhdsWithin_zero_Ioo_neBot_case2
  have hv_sum : v 0 = ∑' n, seriesB n := tendsto_nhds_unique hv_lim0 hv_lim
  have htsum_succ : ∑' n, seriesB (n + 1) = ∑' n, seriesB n := by
    rw [← Summable.sum_add_tsum_nat_add 1 hb]
    simp
  exact ⟨hv_sol.at_zero.symm, hv_sum, hv_sum.trans htsum_succ.symm⟩

/-- Endpoint boundary sum `\label{eq:SB3b}` linking $\alpha$ and $\overline{V}$ for any
Case (ii) Majorana solution $v$:
$\log(2/\alpha) = \frac{2\sigma}{3}\overline{V} = \sum_{n=1}^{\infty} \tilde{b}_n$. -/
theorem seriesBTilde_boundary_sum_log_alpha {v : ℝ → ℝ} {Lam alpha : ℝ}
    (hv_sol : IsMajoranaCase2Solution v Lam)
    (hb : Summable seriesB) (hbT : Summable seriesBTilde)
    (hv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, v s = s ^ 2 + ∑' n, seriesB n * (1 - s) ^ n)
    (hint : IntervalIntegrable
      (fun s => 3 / (2 * sigma * (1 - s)) - s / (v s - s ^ 2)) volume 0 1)
    (halpha : alpha = 2 * Real.exp (-(2 * sigma / 3) * majoranaVBar v)) :
    Real.log (2 / alpha) = (2 * sigma / 3) * majoranaVBar v ∧
      (2 * sigma / 3) * majoranaVBar v = ∑' n, seriesBTilde (n + 1) := by
  refine ⟨log_alpha_eq_two_sigma_thirds_VBar halpha, ?_⟩
  have hV : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      majoranaV v s = (3 / (2 * sigma)) *
        (-Real.log (1 - s) +
          ∑' n, seriesBTilde (n + 1) * (1 - s) ^ (n + 1) - ∑' n, seriesBTilde (n + 1)) :=
    fun s hs => majoranaV_series_eq hv_sol hb hbT hv hs
  have hcont_prim : ContinuousOn
      (fun s => ∫ s' in (0 : ℝ)..s, (3 / (2 * sigma * (1 - s')) - s' / (v s' - s' ^ 2)))
      (Set.uIcc (0 : ℝ) 1) :=
    intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
  rw [Set.uIcc_of_le zero_le_one] at hcont_prim
  have ht_prim : Tendsto
      (fun s => ∫ s' in (0 : ℝ)..s, (3 / (2 * sigma * (1 - s')) - s' / (v s' - s' ^ 2)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (majoranaVBar v)) := by
    have hc : Tendsto
        (fun s => ∫ s' in (0 : ℝ)..s, (3 / (2 * sigma * (1 - s')) - s' / (v s' - s' ^ 2)))
        (nhdsWithin 1 (Set.Icc 0 1)) (nhds (majoranaVBar v)) := by
      rw [majoranaVBar_def]
      exact (hcont_prim 1 ⟨zero_le_one, le_rfl⟩).tendsto
    rw [← nhdsWithin_one_Ioo_eq_Iio]
    exact hc.mono_left (nhdsWithin_mono 1 Set.Ioo_subset_Icc_self)
  have hVBar : Tendsto (fun s => -(3 / (2 * sigma)) * Real.log (1 - s) - majoranaV v s)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (majoranaVBar v)) := by
    refine ht_prim.congr' ?_
    rw [← nhdsWithin_one_Ioo_eq_Iio]
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact regularized_majoranaV_eq hs hv_sol.continuousOn (fun r hr => hv_sol.gt_sq hr)
  exact seriesBTilde_boundary_sum_one hbT hV hVBar

end Papers.arxiv_2603_29482

end
