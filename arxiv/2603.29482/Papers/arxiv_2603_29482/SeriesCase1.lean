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
public import Papers.arxiv_2603_29482.MajoranaCase1
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Case (i) Power Series Expansion around $t = 1$ (Esposito's Method)

Power series coefficients $a_n$ for $u(t) = \sum_{n=0}^{\infty} a_n (1 - t)^n$, auxiliary series
coefficients $a'_k, a''_k, \tilde{a}_n$ for $U'(t)$ and $U(t)$, exponential expansion coefficients
$\overline{a}_n(\mu)$ for $\exp(-2\kappa U(t))$, algebraic membership in $\mathbb{Q}(\sqrt{73})$,
formal power series differential equations, analytic `\label{eq:SA2}` and `\label{eq:OA4}`
identities, and endpoint boundary sums.

## Main declarations

- `Papers.arxiv_2603_29482.espositoA`, `Papers.arxiv_2603_29482.espositoA_two_eq_sqrt73`:
  Esposito power series coefficients $a_n$ and exact closed form $a_2 = (6497 - 755\sqrt{73})/152$.
- `Papers.arxiv_2603_29482.espositoA_mem_qSqrt73`,
  `Papers.arxiv_2603_29482.espositoATilde_mem_qSqrt73`: membership of all $a_n$ and
  $\tilde{a}_n$ in $\mathbb{Q}(\sqrt{73})$ (`Real.IsRatSqrt 73`).
- `Papers.arxiv_2603_29482.espositoSeries_ode`: formal power series ODE for $u(1 - \tau)$.
- `Papers.arxiv_2603_29482.espositoATilde_series_eq`,
  `Papers.arxiv_2603_29482.majoranaU_deriv_series_eq`,
  `Papers.arxiv_2603_29482.majoranaU_series_eq`,
  `Papers.arxiv_2603_29482.espositoABar_series_ode`,
  `Papers.arxiv_2603_29482.espositoABar_exp_eq`,
  `Papers.arxiv_2603_29482.espositoABar_oa4_analytic`: formal power series and analytic
  identities for $U'(t)$, $U(t)$, and $\exp(-2\kappa U(t))$.
- `Papers.arxiv_2603_29482.espositoSeries_boundary_sum_zero`,
  `Papers.arxiv_2603_29482.espositoSeries_boundary_sum_solution`,
  `Papers.arxiv_2603_29482.espositoATilde_boundary_sum_one`,
  `Papers.arxiv_2603_29482.espositoATilde_boundary_sum_log_beta`: endpoint boundary sums at
  $t = 0$ and regularized $t \to 1^-$.

## Source correspondence

- Compiled source `TFM-arXiv-v2.tex` (`arXiv:2603.29482v2`),
  Section 6 (`\label{sec:num1}`, `\label{eq:SA1}`--`\label{eq:SA3b}`) and Section 8.

## Formalization Notes

- In `\label{eq:SA1''}`, the third sum was printed with $a_{n-1-m}$ instead of $a_{n+1-m}$
  (`espositoAPaper` vs. `espositoA`).
- In `\label{eq:SA2}`, $a''_1$ was printed as $(a_2 - 2a_1)/(2\gamma)$ omitting $+ a_0 = +1$
  (`espositoADoublePrimePaper` vs. `espositoADoublePrime`).
- In `\label{eq:OA4}`, the summand was printed with $\tilde{a}_m$ instead of $\tilde{a}_{n-m}$
  (`espositoABarPaper` vs. `espositoABar`).
-/

public section

namespace Papers.arxiv_2603_29482

open Filter Topology MeasureTheory

/-! ### Esposito Power Series Coefficients (`\label{eq:SA1}`--`\label{eq:SA1''}`) -/

/-- Repaired Esposito power series coefficients $a_n$ for $u(t) = \sum_{n=0}^{\infty} a_n
(1-t)^n$, with index $n + 1 - m$ in the third sum. -/
noncomputable def espositoA : ℕ → ℝ
  | 0 => 1
  | 1 => 9 - sqrt73
  | n + 2 =>
    ((2 * ((n + 2 : ℕ) : ℝ) + 16 - (((n + 2 : ℕ) : ℝ) + 1) * espositoA 1))⁻¹ *
      ((1 / 2 : ℝ) * (((n + 2 : ℕ) : ℝ) + 15) *
          (Finset.range (n + 2)).attach.sum
            (fun m => espositoA m.1 * espositoA (n + 2 - 1 - m.1)) -
        (((n + 2 : ℕ) : ℝ) + 8) *
          (Finset.Ico 1 (n + 2)).attach.sum
            (fun m => espositoA m.1 * espositoA (n + 2 - m.1)) +
        (1 / 2 : ℝ) * (((n + 2 : ℕ) : ℝ) + 1) *
          (Finset.Ico 2 (n + 2)).attach.sum
            (fun m => espositoA m.1 * espositoA (n + 2 + 1 - m.1)))
termination_by n => n
decreasing_by
  all_goals
    first
    | omega
    | (have := Finset.mem_range.mp m.2; omega)
    | (have := Finset.mem_Ico.mp m.2; omega)

/-- As-printed recurrence for $a_n$ from `\label{eq:SA1''}` with $a_{n-1-m}$ in the third sum. -/
noncomputable def espositoAPaper : ℕ → ℝ
  | 0 => 1
  | 1 => 9 - sqrt73
  | n + 2 =>
    ((2 * ((n + 2 : ℕ) : ℝ) + 16 - (((n + 2 : ℕ) : ℝ) + 1) * espositoAPaper 1))⁻¹ *
      ((1 / 2 : ℝ) * (((n + 2 : ℕ) : ℝ) + 15) *
          (Finset.range (n + 2)).attach.sum
            (fun m => espositoAPaper m.1 * espositoAPaper (n + 2 - 1 - m.1)) -
        (((n + 2 : ℕ) : ℝ) + 8) *
          (Finset.Ico 1 (n + 2)).attach.sum
            (fun m => espositoAPaper m.1 * espositoAPaper (n + 2 - m.1)) +
        (1 / 2 : ℝ) * (((n + 2 : ℕ) : ℝ) + 1) *
          (Finset.Ico 2 (n + 2)).attach.sum
            (fun m => espositoAPaper m.1 * espositoAPaper (n + 2 - 1 - m.1)))
termination_by n => n
decreasing_by
  all_goals
    first
    | omega
    | (have := Finset.mem_range.mp m.2; omega)
    | (have := Finset.mem_Ico.mp m.2; omega)

@[simp]
lemma espositoA_zero : espositoA 0 = 1 := by
  simp [espositoA]

@[simp]
lemma espositoA_one_eq_sqrt73 : espositoA 1 = 9 - sqrt73 := by
  simp [espositoA]

lemma espositoA_one_eq_gamma : espositoA 1 = 2 - 2 * gamma := by
  rw [espositoA_one_eq_sqrt73, gamma_def]
  ring

lemma espositoA_rec {n : ℕ} (hn : 2 ≤ n) :
    espositoA n =
      ((2 * (n : ℝ) + 16 - ((n : ℝ) + 1) * espositoA 1))⁻¹ *
        ((1 / 2 : ℝ) * ((n : ℝ) + 15) *
            ∑ m ∈ Finset.range n, espositoA m * espositoA (n - 1 - m) -
          ((n : ℝ) + 8) * ∑ m ∈ Finset.Ico 1 n, espositoA m * espositoA (n - m) +
          (1 / 2 : ℝ) * ((n : ℝ) + 1) *
            ∑ m ∈ Finset.Ico 2 n, espositoA m * espositoA (n + 1 - m)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 k]
  simp only [espositoA]
  rw [Finset.sum_attach (Finset.range (k + 2)) (fun m => espositoA m * espositoA (k + 2 - 1 - m)),
    Finset.sum_attach (Finset.Ico 1 (k + 2)) (fun m => espositoA m * espositoA (k + 2 - m)),
    Finset.sum_attach (Finset.Ico 2 (k + 2)) (fun m => espositoA m * espositoA (k + 2 + 1 - m))]

@[simp]
lemma espositoAPaper_zero : espositoAPaper 0 = 1 := by
  simp [espositoAPaper]

@[simp]
lemma espositoAPaper_one : espositoAPaper 1 = 9 - sqrt73 := by
  simp [espositoAPaper]

lemma espositoAPaper_rec {n : ℕ} (hn : 2 ≤ n) :
    espositoAPaper n =
      ((2 * (n : ℝ) + 16 - ((n : ℝ) + 1) * espositoAPaper 1))⁻¹ *
        ((1 / 2 : ℝ) * ((n : ℝ) + 15) *
            ∑ m ∈ Finset.range n, espositoAPaper m * espositoAPaper (n - 1 - m) -
          ((n : ℝ) + 8) * ∑ m ∈ Finset.Ico 1 n, espositoAPaper m * espositoAPaper (n - m) +
          (1 / 2 : ℝ) * ((n : ℝ) + 1) *
            ∑ m ∈ Finset.Ico 2 n, espositoAPaper m * espositoAPaper (n - 1 - m)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 k]
  simp only [espositoAPaper]
  rw [Finset.sum_attach (Finset.range (k + 2))
      (fun m => espositoAPaper m * espositoAPaper (k + 2 - 1 - m)),
    Finset.sum_attach (Finset.Ico 1 (k + 2))
      (fun m => espositoAPaper m * espositoAPaper (k + 2 - m)),
    Finset.sum_attach (Finset.Ico 2 (k + 2))
      (fun m => espositoAPaper m * espositoAPaper (k + 2 - 1 - m))]

private lemma espositoA_denom_pos (n : ℕ) :
    0 < 2 * (n : ℝ) + 16 - ((n : ℝ) + 1) * espositoA 1 := by
  have ha1 : espositoA 1 < 1 := by
    rw [espositoA_one_eq_sqrt73]
    linarith [sqrt73_gt_eight]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

private lemma espositoA_denom_ne_zero (n : ℕ) :
    2 * (n : ℝ) + 16 - ((n : ℝ) + 1) * espositoA 1 ≠ 0 :=
  (espositoA_denom_pos n).ne'

/-- First formula for $a_2$ in terms of $a_1$. -/
theorem espositoA_two_eq_formula :
    espositoA 2 = (17 - 10 * espositoA 1) / (20 - 3 * espositoA 1) * espositoA 1 := by
  rw [espositoA_rec (le_refl 2)]
  have hr2 : ∑ m ∈ Finset.range 2, espositoA m * espositoA (2 - 1 - m) = 2 * espositoA 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [mul_comm]
    ring
  have hico1 : ∑ m ∈ Finset.Ico 1 2, espositoA m * espositoA (2 - m) = espositoA 1 ^ 2 := by
    have hset : Finset.Ico 1 2 = {1} := by decide
    rw [hset, Finset.sum_singleton]
    ring
  have hico2 : ∑ m ∈ Finset.Ico 2 2, espositoA m * espositoA (2 + 1 - m) = 0 := by
    simp
  rw [hr2, hico1, hico2]
  push_cast
  have hden : 20 - 3 * espositoA 1 ≠ 0 := by
    have h := espositoA_denom_ne_zero 2
    push_cast at h
    norm_num at h
    rw [espositoA_one_eq_sqrt73]
    exact h
  field_simp [hden]
  ring

/-- Closed form $a_2 = (6497 - 755\sqrt{73}) / 152$. -/
theorem espositoA_two_eq_sqrt73 :
    espositoA 2 = (6497 - 755 * sqrt73) / 152 := by
  rw [espositoA_two_eq_formula, espositoA_one_eq_sqrt73]
  have hden : 20 - 3 * (9 - sqrt73) ≠ 0 := by linarith [sqrt73_gt_eight]
  field_simp [hden]
  rw [div_eq_iff (by linarith [sqrt73_gt_eight])]
  calc
    (9 - sqrt73) * (17 - 10 * (9 - sqrt73)) * 152
      = -99864 + 24776 * sqrt73 - 1520 * sqrt73 ^ 2 := by ring
    _ = -99864 + 24776 * sqrt73 - 1520 * 73 := by rw [sqrt73_sq]
    _ = (6497 - sqrt73 * 755) * (20 - (9 - sqrt73) * 3) + 2265 * (sqrt73 ^ 2 - 73) := by ring
    _ = (6497 - sqrt73 * 755) * (20 - (9 - sqrt73) * 3) := by rw [sqrt73_sq]; ring

/-! ### Membership in $\mathbb{Q}(\sqrt{73})$ -/

/-- Every Esposito coefficient $a_n$ lies in $\mathbb{Q}(\sqrt{73})$ (Section 6). -/
theorem espositoA_mem_qSqrt73 (n : ℕ) : Real.IsRatSqrt 73 (espositoA n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · rw [espositoA_zero]
      exact Real.isRatSqrt_one 73
    · rw [espositoA_one_eq_sqrt73]
      exact (Real.isRatSqrt_natCast 73 9).sub isRatSqrt_sqrt73
    · set N := k + 2
      have hN : 2 ≤ N := by omega
      rw [espositoA_rec hN]
      have ha1 : Real.IsRatSqrt 73 (espositoA 1) := ih 1 (by omega)
      have hden_mem : Real.IsRatSqrt 73 (2 * (N : ℝ) + 16 - ((N : ℝ) + 1) * espositoA 1) :=
        (((Real.isRatSqrt_natCast 73 2).mul (Real.isRatSqrt_natCast 73 N)).add
          (Real.isRatSqrt_natCast 73 16)).sub
            (((Real.isRatSqrt_natCast 73 N).add (Real.isRatSqrt_one 73)).mul ha1)
      have hs1 : Real.IsRatSqrt 73
          (∑ m ∈ Finset.range N, espositoA m * espositoA (N - 1 - m)) := by
        refine isRatSqrt_sum 73 _ fun m hm => ?_
        have hmN : m < N := Finset.mem_range.mp hm
        exact (ih m hmN).mul (ih (N - 1 - m) (by omega))
      have hs2 : Real.IsRatSqrt 73 (∑ m ∈ Finset.Ico 1 N, espositoA m * espositoA (N - m)) := by
        refine isRatSqrt_sum 73 _ fun m hm => ?_
        rcases Finset.mem_Ico.mp hm with ⟨hm1, hmN⟩
        exact (ih m hmN).mul (ih (N - m) (by omega))
      have hs3 : Real.IsRatSqrt 73
          (∑ m ∈ Finset.Ico 2 N, espositoA m * espositoA (N + 1 - m)) := by
        refine isRatSqrt_sum 73 _ fun m hm => ?_
        rcases Finset.mem_Ico.mp hm with ⟨hm2, hmN⟩
        exact (ih m hmN).mul (ih (N + 1 - m) (by omega))
      have hhalf : Real.IsRatSqrt 73 (1 / 2 : ℝ) := by
        simpa using Real.isRatSqrt_ratCast 73 (1 / 2)
      have ht1 :=
        (hhalf.mul ((Real.isRatSqrt_natCast 73 N).add (Real.isRatSqrt_natCast 73 15))).mul hs1
      have ht2 := ((Real.isRatSqrt_natCast 73 N).add (Real.isRatSqrt_natCast 73 8)).mul hs2
      have ht3 :=
        (hhalf.mul ((Real.isRatSqrt_natCast 73 N).add (Real.isRatSqrt_one 73))).mul hs3
      exact hden_mem.inv.mul ((ht1.sub ht2).add ht3)

/-! ### Formal Power Series ODE for $u(t)$ -/

/-- The formal power series
$A(X) = \sum_{n=0}^{\infty} a_n X^n \in \mathbb{R}\llbracket X \rrbracket$
representing $u(1 - X)$. -/
noncomputable def espositoSeries : PowerSeries ℝ :=
  PowerSeries.mk espositoA

theorem espositoSeries_def : espositoSeries = PowerSeries.mk espositoA := by
  ext n
  simp [espositoSeries]

@[simp]
lemma espositoSeries_coeff (n : ℕ) : PowerSeries.coeff n espositoSeries = espositoA n := by
  rw [espositoSeries, PowerSeries.coeff_mk]

private lemma coeff_one_sub_X_sq_mul (A : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.X) ^ 2 * A) =
      PowerSeries.coeff n A -
        2 * (if 1 ≤ n then PowerSeries.coeff (n - 1) A else 0) +
        (if 2 ≤ n then PowerSeries.coeff (n - 2) A else 0) := by
  have hdecomp : (1 - PowerSeries.X) ^ 2 * A =
      A - (2 : ℝ) • (PowerSeries.X ^ 1 * A) + PowerSeries.X ^ 2 * A := by
    rw [two_smul]
    ring
  rw [hdecomp, map_add, map_sub, map_smul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow_mul']
  simp

private lemma coeff_one_sub_X_mul (A : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.X) * A) =
      PowerSeries.coeff n A - (if 1 ≤ n then PowerSeries.coeff (n - 1) A else 0) := by
  have hdecomp : (1 - PowerSeries.X) * A = A - PowerSeries.X ^ 1 * A := by ring
  rw [hdecomp, map_sub, PowerSeries.coeff_X_pow_mul']

private lemma coeff_X_mul_one_sub_X_mul (A : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * (1 - PowerSeries.X) * A) =
      (if 1 ≤ n then PowerSeries.coeff (n - 1) A else 0) -
        (if 2 ≤ n then PowerSeries.coeff (n - 2) A else 0) := by
  have hdecomp : PowerSeries.X * (1 - PowerSeries.X) * A =
      PowerSeries.X ^ 1 * A - PowerSeries.X ^ 2 * A := by ring
  rw [hdecomp, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']

private lemma sum_range_symm_mul_sub (a : ℕ → ℝ) (N : ℕ) :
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

private lemma coeff_mul_derivative (A : PowerSeries ℝ) (r : ℕ) :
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
    rw [hcast]
    ring
  rw [hterm, sum_range_symm_mul_sub (fun m => PowerSeries.coeff m A) (r + 1)]

private lemma sum_range_succ_split (f : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ Finset.range (N + 1), f m = f 0 + f N + ∑ m ∈ Finset.Ico 1 N, f m := by
  rw [Finset.sum_range_succ, Finset.range_eq_Ico]
  have h1 : ∑ m ∈ Finset.Ico 0 N, f m = f 0 + ∑ m ∈ Finset.Ico 1 N, f m := by
    rw [← Finset.sum_Ico_consecutive f (Nat.zero_le 1) hN]
    simp
  rw [h1]
  ring

private lemma sum_Ico_one_split (f : ℕ → ℝ) {N : ℕ} (hN : 2 ≤ N) :
    ∑ m ∈ Finset.Ico 1 N, f m = f 1 + ∑ m ∈ Finset.Ico 2 N, f m := by
  rw [← Finset.sum_Ico_consecutive f (by omega : 1 ≤ 2) hN]
  simp

private lemma coeff_espositoSeries_sq (n : ℕ) :
    PowerSeries.coeff n (espositoSeries ^ 2) =
      ∑ m ∈ Finset.range (n + 1), espositoA m * espositoA (n - m) := by
  rw [sq, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i espositoSeries * PowerSeries.coeff j espositoSeries) n]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp

private lemma coeff_lhs_esposito_step (n : ℕ) (hn : 2 ≤ n) :
    PowerSeries.coeff n
      ((1 - PowerSeries.X) ^ 2 * espositoSeries * PowerSeries.derivative espositoSeries) =
    ((n : ℝ) + 1) * espositoA (n + 1) +
      (((n : ℝ) + 1) * espositoA 1 - 2 * (n : ℝ)) * espositoA n -
      (n : ℝ) * ∑ m ∈ Finset.Ico 1 n, espositoA m * espositoA (n - m) +
      (1 / 2 : ℝ) * ((n : ℝ) + 1) *
        ∑ m ∈ Finset.Ico 2 n, espositoA m * espositoA (n + 1 - m) +
      (1 / 2 : ℝ) * ((n : ℝ) - 1) *
        ∑ m ∈ Finset.range n, espositoA m * espositoA (n - 1 - m) := by
  rw [mul_assoc, coeff_one_sub_X_sq_mul]
  have hn1 : 1 ≤ n := by omega
  rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
  rw [coeff_mul_derivative, coeff_mul_derivative, coeff_mul_derivative]
  simp only [espositoSeries_coeff]
  have hsub1 : n - 1 + 1 = n := by omega
  have hsub2 : n - 1 + 2 = n + 1 := by omega
  have hsub3 : n - 2 + 1 = n - 1 := by omega
  have hsub4 : n - 2 + 2 = n := by omega
  rw [hsub1, hsub2, hsub3, hsub4]
  have hsplit_n1 := sum_range_succ_split
    (fun m => espositoA m * espositoA (n + 1 - m)) (by omega : 1 ≤ n + 1)
  have hico_n1 := sum_Ico_one_split
    (fun m => espositoA m * espositoA (n + 1 - m)) (by omega : 2 ≤ n + 1)
  have hico_top :
      ∑ m ∈ Finset.Ico 2 (n + 1), espositoA m * espositoA (n + 1 - m) =
        (∑ m ∈ Finset.Ico 2 n, espositoA m * espositoA (n + 1 - m)) +
          espositoA n * espositoA 1 := by
    rw [Finset.sum_Ico_succ_top hn]
    simp
  have hsplit_n := sum_range_succ_split
    (fun m => espositoA m * espositoA (n - m)) hn1
  simp only [Nat.sub_zero, Nat.sub_self, espositoA_zero, one_mul, mul_one,
    show n + 1 - 1 = n by omega] at hsplit_n1 hico_n1 hsplit_n
  rw [hsplit_n1, hico_n1, hico_top, hsplit_n]
  have hc1 : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; ring
  have hc2 : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn1]
    simp
  rw [hc1, hc2]
  ring

private lemma coeff_rhs_esposito_step (n : ℕ) (hn : 2 ≤ n) :
    PowerSeries.coeff n ((8 : ℝ) • (1 - (1 - PowerSeries.X) * espositoSeries ^ 2)) =
      -16 * espositoA n -
        8 * ∑ m ∈ Finset.Ico 1 n, espositoA m * espositoA (n - m) +
        8 * ∑ m ∈ Finset.range n, espositoA m * espositoA (n - 1 - m) := by
  have hn1 : 1 ≤ n := by omega
  have h1 : PowerSeries.coeff n (1 : PowerSeries ℝ) = 0 := by
    rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega)]
  rw [map_smul, map_sub, h1, zero_sub, coeff_one_sub_X_mul,
    ite_eq_left_iff.mpr (by omega), coeff_espositoSeries_sq, coeff_espositoSeries_sq,
    smul_eq_mul]
  have hsub : n - 1 + 1 = n := by omega
  rw [hsub, sum_range_succ_split (fun m => espositoA m * espositoA (n - m)) hn1]
  simp only [Nat.sub_zero, Nat.sub_self, espositoA_zero, one_mul, mul_one]
  ring

/-- The formal power series $A(X) = \sum_{n=0}^{\infty} a_n X^n$ solves Majorana's differential
equation in $\tau = 1 - t$:
$(1 - (1 - X)^2 A(X)) A'(X) = 8(1 - (1 - X) A(X)^2)$. -/
theorem espositoSeries_ode :
    (1 - (1 - PowerSeries.X) ^ 2 * espositoSeries) * PowerSeries.derivative espositoSeries =
      (8 : ℝ) • (1 - (1 - PowerSeries.X) * espositoSeries ^ 2) := by
  ext n
  rcases n with _ | _ | k
  · rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_derivative,
      espositoSeries_coeff, mul_assoc, coeff_one_sub_X_sq_mul]
    simp only [coeff_mul_derivative, espositoSeries_coeff, zero_add]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have hrhs0 :
        PowerSeries.coeff 0 ((8 : ℝ) • (1 - (1 - PowerSeries.X) * espositoSeries ^ 2)) = 0 := by
      rw [map_smul, map_sub, PowerSeries.coeff_one, coeff_one_sub_X_mul,
        coeff_espositoSeries_sq]
      simp
    rw [hrhs0]
    simp only [Nat.sub_zero, Nat.sub_self, espositoA_zero, one_mul, espositoA_one_eq_sqrt73,
      Nat.cast_one, Nat.cast_zero]
    norm_num
    ring
  · rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_derivative,
      espositoSeries_coeff, mul_assoc, coeff_one_sub_X_sq_mul]
    simp only [coeff_mul_derivative, espositoSeries_coeff, Nat.sub_self]
    have hsum3 : ∑ m ∈ Finset.range 3, espositoA m * espositoA (2 - m) =
        2 * espositoA 2 + espositoA 1 ^ 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.sub_zero, Nat.sub_self, espositoA_zero, one_mul, mul_one]
      ring
    have hsum2 : ∑ m ∈ Finset.range 2, espositoA m * espositoA (1 - m) = 2 * espositoA 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.sub_zero, Nat.sub_self, espositoA_zero, one_mul, mul_one]
      ring
    have hsum1 : ∑ m ∈ Finset.range 1, espositoA m * espositoA (0 - m) = 1 := by
      simp
    have h1 : PowerSeries.coeff 1 (1 : PowerSeries ℝ) = 0 := by
      rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega)]
    rw [map_smul, map_sub, h1, zero_sub, coeff_one_sub_X_mul,
      ite_eq_left_iff.mpr (by omega), coeff_espositoSeries_sq, coeff_espositoSeries_sq,
      smul_eq_mul]
    simp only [Nat.sub_self, le_refl, ↓reduceIte]
    rw [hsum3, hsum2, hsum1]
    push_cast
    have ha1_sq : espositoA 1 ^ 2 = 18 * espositoA 1 - 8 := by
      rw [espositoA_one_eq_sqrt73]
      calc
        (9 - sqrt73) ^ 2 = 81 - 18 * sqrt73 + sqrt73 ^ 2 := by ring
        _ = 81 - 18 * sqrt73 + 73 := by rw [sqrt73_sq]
        _ = 18 * (9 - sqrt73) - 8 := by ring
    nlinarith [ha1_sq]
  · set N := k + 2
    have hN : 2 ≤ N := by omega
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_derivative,
      espositoSeries_coeff, coeff_lhs_esposito_step N hN, coeff_rhs_esposito_step N hN]
    have hrec := espositoA_rec hN
    have hden := espositoA_denom_ne_zero N
    have hmul :
        (2 * (N : ℝ) + 16 - ((N : ℝ) + 1) * espositoA 1) * espositoA N =
          (1 / 2 : ℝ) * ((N : ℝ) + 15) *
              ∑ m ∈ Finset.range N, espositoA m * espositoA (N - 1 - m) -
            ((N : ℝ) + 8) * ∑ m ∈ Finset.Ico 1 N, espositoA m * espositoA (N - m) +
            (1 / 2 : ℝ) * ((N : ℝ) + 1) *
              ∑ m ∈ Finset.Ico 2 N, espositoA m * espositoA (N + 1 - m) := by
      rw [hrec]
      field_simp [hden]
    ring_nf at hmul ⊢
    simp only [Nat.add_comm 1 N] at hmul ⊢
    linear_combination hmul

/-! ### Auxiliary Sequences $a'_k, a''_k, \tilde{a}_n$ -/

/-- Auxiliary first-difference coefficients $a'_k$:
$a'_1 = 1 - a_1$ and $a'_k = a_{k-1} - a_k$ for $k > 1$. -/
noncomputable def espositoAPrime (k : ℕ) : ℝ :=
  if k ≤ 1 then 1 - espositoA 1 else espositoA (k - 1) - espositoA k

lemma espositoAPrime_of_le_one {k : ℕ} (hk : k ≤ 1) :
    espositoAPrime k = 1 - espositoA 1 :=
  ite_eq_left_iff.mpr fun h => absurd hk h

lemma espositoAPrime_of_gt_one {k : ℕ} (hk : 1 < k) :
    espositoAPrime k = espositoA (k - 1) - espositoA k :=
  ite_eq_right_iff.mpr fun h => absurd hk (not_lt.mpr h)

lemma espositoAPrime_eq_sub {k : ℕ} (hk : 1 ≤ k) :
    espositoAPrime k = espositoA (k - 1) - espositoA k := by
  rcases eq_or_lt_of_le hk with rfl | hgt
  · rw [espositoAPrime_of_le_one (le_refl 1), Nat.sub_self, espositoA_zero]
  · exact espositoAPrime_of_gt_one hgt

/-- Repaired auxiliary second-difference coefficients $a''_k$:
$a''_1 = (a_2 - 2a_1 + 1)/(2\gamma)$ and $a''_k = (a_{k+1} - 2a_k + a_{k-1})/(2\gamma)$ for $k > 1$.
-/
noncomputable def espositoADoublePrime (k : ℕ) : ℝ :=
  if k ≤ 1 then (espositoA 2 - 2 * espositoA 1 + 1) / (2 * gamma)
  else (espositoA (k + 1) - 2 * espositoA k + espositoA (k - 1)) / (2 * gamma)

/-- As-printed auxiliary second-difference coefficients $a''_k$, with
$a''_1 = (a_2 - 2a_1)/(2\gamma)$ omitting $+ a_0 = +1$. -/
noncomputable def espositoADoublePrimePaper (k : ℕ) : ℝ :=
  if k ≤ 1 then (espositoA 2 - 2 * espositoA 1) / (2 * gamma)
  else (espositoA (k + 1) - 2 * espositoA k + espositoA (k - 1)) / (2 * gamma)

lemma espositoADoublePrime_of_le_one {k : ℕ} (hk : k ≤ 1) :
    espositoADoublePrime k = (espositoA 2 - 2 * espositoA 1 + 1) / (2 * gamma) :=
  ite_eq_left_iff.mpr fun h => absurd hk h

lemma espositoADoublePrime_of_gt_one {k : ℕ} (hk : 1 < k) :
    espositoADoublePrime k =
      (espositoA (k + 1) - 2 * espositoA k + espositoA (k - 1)) / (2 * gamma) :=
  ite_eq_right_iff.mpr fun h => absurd hk (not_lt.mpr h)

lemma espositoADoublePrime_eq_sub {k : ℕ} (hk : 1 ≤ k) :
    espositoADoublePrime k =
      (espositoA (k + 1) - 2 * espositoA k + espositoA (k - 1)) / (2 * gamma) := by
  rcases eq_or_lt_of_le hk with rfl | hgt
  · rw [espositoADoublePrime_of_le_one (le_refl 1), Nat.sub_self, espositoA_zero]
  · exact espositoADoublePrime_of_gt_one hgt

lemma espositoADoublePrimePaper_of_le_one {k : ℕ} (hk : k ≤ 1) :
    espositoADoublePrimePaper k = (espositoA 2 - 2 * espositoA 1) / (2 * gamma) :=
  ite_eq_left_iff.mpr fun h => absurd hk h

lemma espositoADoublePrimePaper_of_gt_one {k : ℕ} (hk : 1 < k) :
    espositoADoublePrimePaper k =
      (espositoA (k + 1) - 2 * espositoA k + espositoA (k - 1)) / (2 * gamma) :=
  ite_eq_right_iff.mpr fun h => absurd hk (not_lt.mpr h)

/-- Power series coefficients $\tilde{a}_n$ for $U(t)$, with $\tilde{a}_0 = 0$
and $n \tilde{a}_n = a'_n - a''_n + \sum_{m=1}^{n-1} m \tilde{a}_m a''_{n-m}$ for $n \ge 1$. -/
noncomputable def espositoATilde : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    (((n + 1 : ℕ) : ℝ))⁻¹ *
      (espositoAPrime (n + 1) - espositoADoublePrime (n + 1) +
        (Finset.Ico 1 (n + 1)).attach.sum
          (fun m => (m.1 : ℝ) * espositoATilde m.1 * espositoADoublePrime (n + 1 - m.1)))
termination_by n => n
decreasing_by
  have := Finset.mem_Ico.mp m.2
  omega

@[simp]
lemma espositoATilde_zero : espositoATilde 0 = 0 := by
  simp [espositoATilde]

lemma espositoATilde_rec {n : ℕ} (hn : 1 ≤ n) :
    espositoATilde n =
      (n : ℝ)⁻¹ *
        (espositoAPrime n - espositoADoublePrime n +
          ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * espositoATilde m * espositoADoublePrime (n - m)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 k]
  simp only [espositoATilde]
  rw [Finset.sum_attach (Finset.Ico 1 (k + 1))
    (fun m => (m : ℝ) * espositoATilde m * espositoADoublePrime (k + 1 - m))]

lemma espositoAPrime_mem_qSqrt73 (k : ℕ) : Real.IsRatSqrt 73 (espositoAPrime k) := by
  by_cases hk : k ≤ 1
  · rw [espositoAPrime_of_le_one hk]
    exact (Real.isRatSqrt_one 73).sub (espositoA_mem_qSqrt73 1)
  · rw [espositoAPrime_of_gt_one (not_le.mp hk)]
    exact (espositoA_mem_qSqrt73 (k - 1)).sub (espositoA_mem_qSqrt73 k)

lemma espositoADoublePrime_mem_qSqrt73 (k : ℕ) : Real.IsRatSqrt 73 (espositoADoublePrime k) := by
  have h2g_mem : Real.IsRatSqrt 73 (2 * gamma) :=
    (Real.isRatSqrt_natCast 73 2).mul isRatSqrt_gamma
  by_cases hk : k ≤ 1
  · rw [espositoADoublePrime_of_le_one hk]
    exact (((espositoA_mem_qSqrt73 2).sub
      ((Real.isRatSqrt_natCast 73 2).mul (espositoA_mem_qSqrt73 1))).add
        (Real.isRatSqrt_one 73)).div h2g_mem
  · rw [espositoADoublePrime_of_gt_one (not_le.mp hk)]
    exact (((espositoA_mem_qSqrt73 (k + 1)).sub
      ((Real.isRatSqrt_natCast 73 2).mul (espositoA_mem_qSqrt73 k))).add
        (espositoA_mem_qSqrt73 (k - 1))).div h2g_mem

/-- Every coefficient $\tilde{a}_n$ lies in $\mathbb{Q}(\sqrt{73})$ (Section 6). -/
theorem espositoATilde_mem_qSqrt73 (n : ℕ) : Real.IsRatSqrt 73 (espositoATilde n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | k
    · rw [espositoATilde_zero]
      exact Real.isRatSqrt_zero 73
    · set N := k + 1
      have hN : 1 ≤ N := by omega
      rw [espositoATilde_rec hN]
      have hs : Real.IsRatSqrt 73
          (∑ m ∈ Finset.Ico 1 N, (m : ℝ) * espositoATilde m * espositoADoublePrime (N - m)) := by
        refine isRatSqrt_sum 73 _ fun m hm => ?_
        have hmN : m < N := (Finset.mem_Ico.mp hm).2
        exact ((Real.isRatSqrt_natCast 73 m).mul (ih m hmN)).mul
          (espositoADoublePrime_mem_qSqrt73 (N - m))
      exact (Real.isRatSqrt_natCast 73 N).inv.mul
        (((espositoAPrime_mem_qSqrt73 N).sub (espositoADoublePrime_mem_qSqrt73 N)).add hs)

private lemma coeff_one_sub_X_sq_espositoSeries_zero :
    PowerSeries.coeff 0 (1 - (1 - PowerSeries.X) ^ 2 * espositoSeries) = 0 := by
  rw [map_sub, PowerSeries.coeff_one, ite_eq_left_iff.mpr (by omega), coeff_one_sub_X_sq_mul]
  simp

private lemma coeff_one_sub_X_sq_espositoSeries_one :
    PowerSeries.coeff 1 (1 - (1 - PowerSeries.X) ^ 2 * espositoSeries) = 2 * gamma := by
  rw [map_sub, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega), coeff_one_sub_X_sq_mul]
  simp only [le_refl, ↓reduceIte, Nat.not_ofNat_le_one, espositoSeries_coeff, Nat.sub_self,
    espositoA_zero, espositoA_one_eq_gamma]
  ring

private lemma coeff_one_sub_X_sq_espositoSeries_succ {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.coeff (k + 1) (1 - (1 - PowerSeries.X) ^ 2 * espositoSeries) =
      -2 * gamma * espositoADoublePrime k := by
  rw [map_sub, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega), coeff_one_sub_X_sq_mul]
  simp only [show 1 ≤ k + 1 by omega, show 2 ≤ k + 1 by omega, ↓reduceIte,
    espositoSeries_coeff, Nat.add_sub_cancel]
  rw [espositoADoublePrime_eq_sub hk, show k + 1 - 2 = k - 1 by omega]
  have hg : gamma ≠ 0 := gamma_pos.ne'
  field_simp [hg]
  ring

/-- Formal power series algebraic identity for $U'(t)$:
$2\gamma X(1 - X) A(X) = (1 - (1 - X)^2 A(X))(1 - \sum_{n=1}^{\infty} n \tilde{a}_n X^n)$. -/
theorem espositoATilde_series_eq :
    (2 * gamma) • (PowerSeries.X * (1 - PowerSeries.X) * espositoSeries) =
      (1 - (1 - PowerSeries.X) ^ 2 * espositoSeries) *
        (1 - PowerSeries.mk (fun n => (n : ℝ) * espositoATilde n)) := by
  set F : PowerSeries ℝ := 1 - (1 - PowerSeries.X) ^ 2 * espositoSeries
  set G : PowerSeries ℝ := 1 - PowerSeries.mk (fun n => (n : ℝ) * espositoATilde n)
  have hG0 : PowerSeries.coeff 0 G = 1 := by
    simp [G]
  have hG_pos : ∀ m : ℕ, 1 ≤ m → PowerSeries.coeff m G = -((m : ℝ) * espositoATilde m) := by
    intro m hm
    simp [G, PowerSeries.coeff_one, show m ≠ 0 by omega]
  ext n
  rcases n with _ | _ | k
  · rw [map_smul, coeff_X_mul_one_sub_X_mul]
    simp [F, PowerSeries.coeff_mul]
  · rw [map_smul, coeff_X_mul_one_sub_X_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i F * PowerSeries.coeff j G) 1,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [F, coeff_one_sub_X_sq_espositoSeries_zero, coeff_one_sub_X_sq_espositoSeries_one, hG0]
  · set N := k + 1
    have hN : 1 ≤ N := by omega
    have hl : PowerSeries.coeff (N + 1)
        ((2 * gamma) • (PowerSeries.X * (1 - PowerSeries.X) * espositoSeries)) =
        -2 * gamma * espositoAPrime N := by
      rw [map_smul, coeff_X_mul_one_sub_X_mul]
      simp only [show 1 ≤ N + 1 by omega, show 2 ≤ N + 1 by omega, ↓reduceIte,
        espositoSeries_coeff, Nat.add_sub_cancel, smul_eq_mul]
      rw [espositoAPrime_eq_sub hN, show N + 1 - 2 = N - 1 by omega]
      ring
    rw [hl, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff j F * PowerSeries.coeff i G) (N + 1)]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Nat.sub_self, show N + 1 - N = 1 by omega]
    dsimp only [F]
    rw [coeff_one_sub_X_sq_espositoSeries_zero, coeff_one_sub_X_sq_espositoSeries_one, zero_mul,
      add_zero]
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hN]
    have h01 : Finset.Ico 0 1 = {0} := by decide
    rw [h01, Finset.sum_singleton]
    simp only [Nat.sub_zero, hG0, mul_one]
    rw [coeff_one_sub_X_sq_espositoSeries_succ hN, hG_pos N hN]
    have hsum_ico :
        ∑ m ∈ Finset.Ico 1 N,
          PowerSeries.coeff (N + 1 - m) (1 - (1 - PowerSeries.X) ^ 2 * espositoSeries) *
            PowerSeries.coeff m G =
          2 * gamma * ∑ m ∈ Finset.Ico 1 N,
            (m : ℝ) * espositoATilde m * espositoADoublePrime (N - m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rcases Finset.mem_Ico.mp hm with ⟨hm1, hmN⟩
      have hsub_ge : 1 ≤ N - m := by omega
      have hsub_eq : N + 1 - m = (N - m) + 1 := by omega
      rw [hsub_eq, coeff_one_sub_X_sq_espositoSeries_succ hsub_ge, hG_pos m hm1]
      ring
    rw [hsum_ico]
    have hrec := espositoATilde_rec hN
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : (N : ℝ) * espositoATilde N =
        espositoAPrime N - espositoADoublePrime N +
          ∑ m ∈ Finset.Ico 1 N, (m : ℝ) * espositoATilde m * espositoADoublePrime (N - m) := by
      rw [hrec]
      field_simp [hNne]
    linear_combination (2 * gamma) * hmul

/-! ### Exponential Series Coefficients $\overline{a}_n(\mu)$ -/

/-- Repaired expansion coefficients $\overline{a}_n(\mu)$ for
$\exp(-2\kappa U(t)) \propto (1-t)^{\mu}(1 - \sum_{n=1}^{\infty} \overline{a}_n(\mu)(1-t)^n)$,
with $\tilde{a}_{n-m}$ in the recurrence sum. -/
noncomputable def espositoABar (mu : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => mu * espositoATilde 1
  | n + 2 =>
    mu * espositoATilde (n + 2) -
      (((n + 2 : ℕ) : ℝ))⁻¹ * (Finset.Ico 1 (n + 2)).attach.sum
        (fun m => espositoABar mu m.1 * ((n + 2 - m.1 : ℕ) : ℝ) * mu *
          espositoATilde (n + 2 - m.1))
termination_by n => n
decreasing_by
  have := Finset.mem_Ico.mp m.2
  omega

/-- As-printed recurrence for $\overline{a}_n(\mu)$, with $\tilde{a}_m$ as the
last factor in the sum. -/
noncomputable def espositoABarPaper (mu : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => mu * espositoATilde 1
  | n + 2 =>
    mu * espositoATilde (n + 2) -
      (((n + 2 : ℕ) : ℝ))⁻¹ * (Finset.Ico 1 (n + 2)).attach.sum
        (fun m => espositoABarPaper mu m.1 * ((n + 2 - m.1 : ℕ) : ℝ) * mu *
          espositoATilde m.1)
termination_by n => n
decreasing_by
  have := Finset.mem_Ico.mp m.2
  omega

@[simp]
lemma espositoABar_zero (mu : ℝ) : espositoABar mu 0 = 0 := by
  simp [espositoABar]

@[simp]
lemma espositoABar_one (mu : ℝ) : espositoABar mu 1 = mu * espositoATilde 1 := by
  simp [espositoABar]

lemma espositoABar_rec (mu : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    espositoABar mu n =
      mu * espositoATilde n -
        (n : ℝ)⁻¹ * ∑ m ∈ Finset.Ico 1 n,
          espositoABar mu m * ((n - m : ℕ) : ℝ) * mu * espositoATilde (n - m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 k]
  simp only [espositoABar]
  rw [Finset.sum_attach (Finset.Ico 1 (k + 2))
    (fun m => espositoABar mu m * ((k + 2 - m : ℕ) : ℝ) * mu * espositoATilde (k + 2 - m))]

@[simp]
lemma espositoABarPaper_zero (mu : ℝ) : espositoABarPaper mu 0 = 0 := by
  simp [espositoABarPaper]

@[simp]
lemma espositoABarPaper_one (mu : ℝ) : espositoABarPaper mu 1 = mu * espositoATilde 1 := by
  simp [espositoABarPaper]

lemma espositoABarPaper_rec (mu : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    espositoABarPaper mu n =
      mu * espositoATilde n -
        (n : ℝ)⁻¹ * ∑ m ∈ Finset.Ico 1 n,
          espositoABarPaper mu m * ((n - m : ℕ) : ℝ) * mu * espositoATilde m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 k]
  simp only [espositoABarPaper]
  rw [Finset.sum_attach (Finset.Ico 1 (k + 2))
    (fun m => espositoABarPaper mu m * ((k + 2 - m : ℕ) : ℝ) * mu * espositoATilde m)]

/-- Formal power series differential equation for $1 - \sum_{n=1}^{\infty} \overline{a}_n(\mu) X^n$:
$\frac{d}{dX}\bigl(1 - \sum_{n=1}^{\infty} \overline{a}_n(\mu) X^n\bigr)
= -\mu \bigl(\sum_{k=0}^{\infty} (k+1)\tilde{a}_{k+1} X^k\bigr)
  \bigl(1 - \sum_{n=1}^{\infty} \overline{a}_n(\mu) X^n\bigr)$. -/
theorem espositoABar_series_ode (mu : ℝ) :
    PowerSeries.derivative (1 - PowerSeries.mk (espositoABar mu)) =
      (-mu) • (PowerSeries.mk (fun k => ((k + 1 : ℕ) : ℝ) * espositoATilde (k + 1)) *
        (1 - PowerSeries.mk (espositoABar mu))) := by
  set H : PowerSeries ℝ := 1 - PowerSeries.mk (espositoABar mu)
  set D : PowerSeries ℝ := PowerSeries.mk (fun k => ((k + 1 : ℕ) : ℝ) * espositoATilde (k + 1))
  have hH0 : PowerSeries.coeff 0 H = 1 := by
    simp [H]
  have hH_pos : ∀ m : ℕ, 1 ≤ m → PowerSeries.coeff m H = -espositoABar mu m := by
    intro m hm
    simp [H, PowerSeries.coeff_one, show m ≠ 0 by omega]
  ext r
  rw [PowerSeries.coeff_derivative, hH_pos (r + 1) (by omega), map_smul, PowerSeries.coeff_mul,
    ← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff j D * PowerSeries.coeff i H) r,
    smul_eq_mul]
  rcases r with _ | k
  · simp only [zero_add, Nat.cast_one, Finset.sum_range_one, Nat.sub_zero, hH0, mul_one,
      espositoABar_one, D, PowerSeries.coeff_mk]
    ring
  · set N := k + 2
    have hN : 2 ≤ N := by omega
    have hsub : (k + 1).succ = N := rfl
    rw [hsub, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (by omega : 1 ≤ N)]
    have h01 : Finset.Ico 0 1 = {0} := by decide
    rw [h01, Finset.sum_singleton]
    simp only [Nat.sub_zero, hH0, mul_one, show k + 1 = N - 1 by omega]
    have hD0 : PowerSeries.coeff (N - 1) D = (N : ℝ) * espositoATilde N := by
      simp only [D, PowerSeries.coeff_mk]
      have hN1 : N - 1 + 1 = N := by omega
      rw [hN1]
    rw [hD0]
    have hsum :
        ∑ m ∈ Finset.Ico 1 N, PowerSeries.coeff (N - 1 - m) D * PowerSeries.coeff m H =
          -∑ m ∈ Finset.Ico 1 N,
            espositoABar mu m * ((N - m : ℕ) : ℝ) * espositoATilde (N - m) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      rcases Finset.mem_Ico.mp hm with ⟨hm1, hmN⟩
      have hsub1 : N - 1 - m + 1 = N - m := by omega
      simp only [D, PowerSeries.coeff_mk, hsub1, hH_pos m hm1]
      ring
    rw [hsum]
    have hrec := espositoABar_rec mu hN
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : (N : ℝ) * espositoABar mu N =
        (N : ℝ) * (mu * espositoATilde N) -
          ∑ m ∈ Finset.Ico 1 N,
            espositoABar mu m * ((N - m : ℕ) : ℝ) * mu * espositoATilde (N - m) := by
      rw [hrec]
      field_simp [hNne]
    have hpull :
        ∑ m ∈ Finset.Ico 1 N,
          espositoABar mu m * ((N - m : ℕ) : ℝ) * mu * espositoATilde (N - m) =
        mu * ∑ m ∈ Finset.Ico 1 N,
          espositoABar mu m * ((N - m : ℕ) : ℝ) * espositoATilde (N - m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
      exact_mod_cast (show N - 1 + 1 = N by omega)
    rw [hN1]
    linarith [hmul, hpull]

/-! ### Analytic `\label{eq:OA4}` Exponential Series Identity on $(0, 1)$ -/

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

private lemma summable_powerSeries_deriv_bound {C r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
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

/-- Analytic exponential identity `\label{eq:OA4}` for $\overline{a}_n(\mu)$ on $(-1, 1)$:
$\exp\bigl(-\mu \sum_{n=1}^{\infty} \tilde{a}_n x^n\bigr) =
1 - \sum_{n=1}^{\infty} \overline{a}_n(\mu) x^n$. -/
theorem espositoABar_exp_eq (mu : ℝ) (haT : Summable espositoATilde)
    (haB : Summable (espositoABar mu)) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    Real.exp (-mu * ∑' n, espositoATilde (n + 1) * x ^ (n + 1)) =
      1 - ∑' n, espositoABar mu (n + 1) * x ^ (n + 1) := by
  let r : ℝ := (|x| + 1) / 2
  have hx_abs : |x| < 1 := abs_lt.mpr hx
  have hx_lt_r : |x| < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hr0 : 0 < r := lt_of_le_of_lt (abs_nonneg x) hx_lt_r
  have hx_mem : x ∈ Set.Ioo (-r) r := abs_lt.mp hx_lt_r
  have hy0_mem : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨neg_lt_zero.mpr hr0, hr0⟩
  obtain ⟨CT, hCT0, hCT⟩ := abs_le_of_summable haT
  obtain ⟨CB, hCB0, hCB⟩ := abs_le_of_summable haB
  let T : ℝ → ℝ := fun z => ∑' n, espositoATilde (n + 1) * z ^ (n + 1)
  let D : ℝ → ℝ := fun z => ∑' n, ((n + 1 : ℕ) : ℝ) * espositoATilde (n + 1) * z ^ n
  let H : ℝ → ℝ := fun z => 1 - ∑' n, espositoABar mu (n + 1) * z ^ (n + 1)
  let G : ℝ → ℝ := fun z => Real.exp (mu * T z) * H z
  let H_ps : PowerSeries ℝ := 1 - PowerSeries.mk (espositoABar mu)
  let D_ps : PowerSeries ℝ :=
    PowerSeries.mk (fun k => ((k + 1 : ℕ) : ℝ) * espositoATilde (k + 1))
  have hH0 : PowerSeries.coeff 0 H_ps = 1 := by simp [H_ps]
  have hH_pos : ∀ m : ℕ, 1 ≤ m → PowerSeries.coeff m H_ps = -espositoABar mu m := by
    intro m hm
    simp [H_ps, PowerSeries.coeff_one, show m ≠ 0 by omega]
  have hG_deriv : ∀ y ∈ Set.Ioo (-r) r, HasDerivAt G 0 y := by
    intro y hy
    have hy_abs : |y| ≤ r := (abs_lt.mpr hy).le
    have hdT : HasDerivAt T (D y) y := hasDerivAt_powerSeries_tail haT hr1 hy
    have hdH_sub := hasDerivAt_powerSeries_tail haB hr1 hy
    have hd_norm : Summable (fun k => ‖PowerSeries.coeff k D_ps * y ^ k‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        (summable_powerSeries_deriv_bound (C := CT) hr0.le hr1)
      simp only [D_ps, PowerSeries.coeff_mk, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_nonneg (Nat.cast_nonneg (k + 1) : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hCT (k + 1))
          (Nat.cast_nonneg (k + 1) : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)))
        (pow_le_pow_left₀ (abs_nonneg y) hy_abs k) (pow_nonneg (abs_nonneg y) k)
        (mul_nonneg (Nat.cast_nonneg _) hCT0)
    have hh_norm : Summable (fun l => ‖PowerSeries.coeff l H_ps * y ^ l‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => ?_)
        ((summable_geometric_of_lt_one hr0.le hr1).mul_left (max 1 CB))
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      have hc_le : |PowerSeries.coeff l H_ps| ≤ max 1 CB := by
        rcases l with _ | m
        · rw [hH0, abs_one]; exact le_max_left 1 CB
        · rw [hH_pos (m + 1) (by omega), abs_neg]
          exact (hCB (m + 1)).trans (le_max_right 1 CB)
      exact mul_le_mul hc_le (pow_le_pow_left₀ (abs_nonneg y) hy_abs l)
        (pow_nonneg (abs_nonneg y) l) (le_max_of_le_left zero_le_one)
    have hH_eq_sum : H y = ∑' l, PowerSeries.coeff l H_ps * y ^ l := by
      have hsum_h : Summable (fun l => PowerSeries.coeff l H_ps * y ^ l) :=
        Summable.of_norm hh_norm
      rw [hsum_h.tsum_eq_zero_add, hH0, pow_zero, mul_one]
      dsimp only [H]
      rw [sub_eq_add_neg, ← tsum_neg]
      congr 1
      refine tsum_congr fun m => ?_
      rw [hH_pos (m + 1) (by omega), neg_mul]
    have hDH : D y * H y =
        ∑' n, PowerSeries.coeff n (D_ps * H_ps) * y ^ n := by
      rw [hH_eq_sum]
      have hD_eq : D y = ∑' k, PowerSeries.coeff k D_ps * y ^ k := by
        refine tsum_congr fun k => ?_
        simp [D_ps]
      rw [hD_eq, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hd_norm hh_norm]
      refine tsum_congr fun n => ?_
      have hcoeff : PowerSeries.coeff n (D_ps * H_ps) =
          ∑ k ∈ Finset.range (n + 1),
            PowerSeries.coeff k D_ps * PowerSeries.coeff (n - k) H_ps := by
        rw [PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => PowerSeries.coeff i D_ps * PowerSeries.coeff j H_ps) n]
      rw [hcoeff, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      calc
        PowerSeries.coeff k D_ps * y ^ k * (PowerSeries.coeff (n - k) H_ps * y ^ (n - k))
          = PowerSeries.coeff k D_ps * PowerSeries.coeff (n - k) H_ps *
              (y ^ k * y ^ (n - k)) := by ring
        _ = PowerSeries.coeff k D_ps * PowerSeries.coeff (n - k) H_ps * y ^ n := by
            rw [← pow_add, Nat.add_sub_of_le hkn]
    have hH_deriv_eq : -(∑' n, ((n + 1 : ℕ) : ℝ) * espositoABar mu (n + 1) * y ^ n) =
        (-mu) * (D y * H y) := by
      have h_lhs : -(∑' n, ((n + 1 : ℕ) : ℝ) * espositoABar mu (n + 1) * y ^ n) =
          ∑' n, PowerSeries.coeff n (PowerSeries.derivative H_ps) * y ^ n := by
        rw [← tsum_neg]
        refine tsum_congr fun n => ?_
        rw [PowerSeries.coeff_derivative, hH_pos (n + 1) (by omega)]
        push_cast
        ring
      have h_rhs : (-mu) * (D y * H y) =
          ∑' n, PowerSeries.coeff n ((-mu) • (D_ps * H_ps)) * y ^ n := by
        rw [hDH, ← tsum_mul_left]
        refine tsum_congr fun n => ?_
        rw [map_smul, smul_eq_mul]
        ring
      rw [h_lhs, h_rhs, espositoABar_series_ode mu]
    have hdH : HasDerivAt H ((-mu) * (D y * H y)) y := by
      rw [← hH_deriv_eq]
      exact (hasDerivAt_const y (1 : ℝ)).sub hdH_sub |>.congr_deriv (by ring)
    have hdExp : HasDerivAt (fun z => Real.exp (mu * T z))
        (Real.exp (mu * T y) * (mu * D y)) y := (hdT.const_mul mu).exp
    refine (hdExp.mul hdH).congr_deriv ?_
    ring
  have hG_diff : DifferentiableOn ℝ G (Set.Ioo (-r) r) := fun y hy =>
    (hG_deriv y hy).differentiableAt.differentiableWithinAt
  have hG_eq : Set.EqOn (deriv G) 0 (Set.Ioo (-r) r) := fun y hy =>
    (hG_deriv y hy).deriv
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-r) r).isPreconnected
    hG_diff hG_eq hx_mem hy0_mem
  have hG0 : G 0 = 1 := by
    have hT0 : T 0 = 0 := by simp [T]
    have hH_0 : H 0 = 1 := by simp [H]
    simp [G, hT0, hH_0]
  rw [hG0] at hconst
  have hmul_eq : Real.exp (mu * T x) * H x = 1 := hconst
  have hexp_mul : Real.exp (-mu * T x) * Real.exp (mu * T x) = 1 := by
    rw [← Real.exp_add, show -mu * T x + mu * T x = 0 by ring, Real.exp_zero]
  calc
    Real.exp (-mu * ∑' n, espositoATilde (n + 1) * x ^ (n + 1))
      = Real.exp (-mu * T x) * (Real.exp (mu * T x) * H x) := by
          rw [hmul_eq, mul_one]
    _ = (Real.exp (-mu * T x) * Real.exp (mu * T x)) * H x := by ring
    _ = 1 - ∑' n, espositoABar mu (n + 1) * x ^ (n + 1) := by
          rw [hexp_mul, one_mul]

/-! ### Analytic `\label{eq:SA2}` Identities for $U'(t)$ and $U(t)$ on $(0, 1)$ -/

private lemma tendsto_one_sub_nhdsWithin_Ioo :
    Tendsto (fun t : ℝ => 1 - t) (nhdsWithin 0 (Set.Ioo 0 1)) (nhdsWithin 1 (Set.Iio 1)) := by
  rw [tendsto_nhdsWithin_iff]
  have hcont : ContinuousAt (fun t : ℝ => 1 - t) 0 :=
    (continuous_const.sub continuous_id).continuousAt
  refine ⟨by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Set.mem_Iio, sub_lt_self_iff]
  exact ht.1

private lemma nhdsWithin_zero_Ioo_neBot : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)) := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]; simp

private lemma nhdsWithin_one_Iio_neBot : Filter.NeBot (nhdsWithin (1 : ℝ) (Set.Iio 1)) := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio]; simp

private lemma nhdsWithin_one_Ioo_eq_Iio :
    nhdsWithin (1 : ℝ) (Set.Ioo 0 1) = nhdsWithin 1 (Set.Iio 1) := by
  refine le_antisymm (nhdsWithin_mono 1 fun _ ht => ht.2) ?_
  rw [nhdsWithin_le_iff, mem_nhdsWithin_iff_eventually]
  filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht0 ht1
  exact ⟨ht0, ht1⟩

private lemma summable_ite_sub_mul_pow {c : ℕ → ℝ} {y : ℝ}
    (hc : Summable (fun n : ℕ => c n * y ^ n)) (k : ℕ) :
    Summable (fun n : ℕ => (if k ≤ n then c (n - k) else 0) * y ^ n) := by
  rw [← summable_nat_add_iff k]
  refine (hc.mul_left (y ^ k)).congr fun n => ?_
  simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, pow_add]
  ring

private lemma tsum_ite_sub_mul_pow {c : ℕ → ℝ} {y : ℝ}
    (hc : Summable (fun n : ℕ => c n * y ^ n)) (k : ℕ) :
    ∑' n : ℕ, (if k ≤ n then c (n - k) else 0) * y ^ n =
      y ^ k * ∑' n : ℕ, c n * y ^ n := by
  rw [← (summable_ite_sub_mul_pow hc k).sum_add_tsum_nat_add k]
  have hzero : ∑ m ∈ Finset.range k, (if k ≤ m then c (m - k) else 0) * y ^ m = 0 :=
    Finset.sum_eq_zero fun m hm => by simp [Nat.not_le.mpr (Finset.mem_range.mp hm)]
  rw [hzero, zero_add, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, pow_add]
  ring

private lemma espositoATilde_tsum_shift (t : ℝ) :
    ∑' n, espositoATilde (n + 1) * (1 - t) ^ (n + 1) =
      ∑' n, espositoATilde n * (1 - t) ^ n := by
  by_cases hsum : Summable (fun n => espositoATilde n * (1 - t) ^ n)
  · rw [← Summable.sum_add_tsum_nat_add 1 hsum]; simp
  · have hsum1 : ¬ Summable (fun n => espositoATilde (n + 1) * (1 - t) ^ (n + 1)) := by
      rwa [summable_nat_add_iff (f := fun n => espositoATilde n * (1 - t) ^ n) 1]
    rw [tsum_eq_zero_of_not_summable hsum, tsum_eq_zero_of_not_summable hsum1]

/-- Analytic `\label{eq:SA2}` derivative series identity for $U'(t)$ on $(0, 1)$:
$\frac{t u(t)}{1 - t^2 u(t)} =
\frac{1}{2\gamma(1 - t)}\bigl(1 - \sum_{n=1}^{\infty} n \tilde{a}_n (1 - t)^n\bigr)$. -/
theorem majoranaU_deriv_series_eq {u : ℝ → ℝ} {B t : ℝ}
    (hu_sol : IsMajoranaCase1Solution u B)
    (ha : Summable espositoA)
    (haT : Summable espositoATilde)
    (hu : ∀ s ∈ Set.Ioo (0 : ℝ) 1, u s = ∑' n, espositoA n * (1 - s) ^ n)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    t * u t / (1 - t ^ 2 * u t) =
      (2 * gamma)⁻¹ * (1 - t)⁻¹ *
        (1 - ∑' n, ((n + 1 : ℕ) : ℝ) * espositoATilde (n + 1) * (1 - t) ^ (n + 1)) := by
  let y : ℝ := 1 - t
  have hy0 : 0 < y := sub_pos.mpr ht.2
  have hy1 : y < 1 := sub_lt_self 1 ht.1
  obtain ⟨CA, hCA0, hCA⟩ := abs_le_of_summable ha
  obtain ⟨CT, _, hCT⟩ := abs_le_of_summable haT
  have ha_norm : Summable (fun n : ℕ => ‖espositoA n * y ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one hy0.le hy1).mul_left CA)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hy0.le]
    exact mul_le_mul_of_nonneg_right (hCA n) (pow_nonneg hy0.le n)
  have ha_sum : Summable (fun n : ℕ => espositoA n * y ^ n) := Summable.of_norm ha_norm
  have hs0 : Summable (fun n : ℕ => (if n = 0 then (1 : ℝ) else 0) * y ^ n) :=
    summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun n hn => by
      simp [Finset.mem_singleton.not.mp hn]
  have hs1 := summable_ite_sub_mul_pow ha_sum 1
  have hs2 := summable_ite_sub_mul_pow ha_sum 2
  set F_ps : PowerSeries ℝ := 1 - (1 - PowerSeries.X) ^ 2 * espositoSeries
  set G_ps : PowerSeries ℝ := 1 - PowerSeries.mk (fun n => (n : ℝ) * espositoATilde n)
  set L_ps : PowerSeries ℝ := (2 * gamma) • (PowerSeries.X * (1 - PowerSeries.X) * espositoSeries)
  have hF_norm : Summable (fun n : ℕ => ‖PowerSeries.coeff n F_ps * y ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one hy0.le hy1).mul_left (1 + 4 * CA))
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hy0.le]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hy0.le n)
    dsimp only [F_ps]; rw [map_sub, PowerSeries.coeff_one, coeff_one_sub_X_sq_mul]
    simp only [espositoSeries_coeff]
    have h0 : |if n = 0 then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
    have hb : ∀ k, |if k ≤ n then espositoA (n - k) else 0| ≤ CA := fun k => by
      split_ifs; exacts [hCA _, by simp [hCA0]]
    have := abs_sub (if n = 0 then (1 : ℝ) else 0)
      (espositoA n - 2 * (if 1 ≤ n then espositoA (n - 1) else 0) +
        (if 2 ≤ n then espositoA (n - 2) else 0))
    have := abs_add_le (espositoA n - 2 * (if 1 ≤ n then espositoA (n - 1) else 0))
      (if 2 ≤ n then espositoA (n - 2) else 0)
    have := abs_sub (espositoA n) (2 * (if 1 ≤ n then espositoA (n - 1) else 0))
    rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at this
    linarith [hCA n, hb 1, hb 2]
  have hG_norm : Summable (fun n : ℕ => ‖PowerSeries.coeff n G_ps * y ^ n‖) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_powerSeries_deriv_bound (C := CT) hy0.le hy1).mul_right y)
    dsimp only [G_ps]
    rw [map_sub, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega), zero_sub,
      PowerSeries.coeff_mk, Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (n + 1)), abs_of_nonneg hy0.le, pow_succ, ← mul_assoc]
    gcongr
    exact hCT (n + 1)
  have hF_tsum : ∑' n, PowerSeries.coeff n F_ps * y ^ n = 1 - t ^ 2 * u t := by
    have hF_eq : (fun n : ℕ => PowerSeries.coeff n F_ps * y ^ n) = fun n =>
        (if n = 0 then (1 : ℝ) else 0) * y ^ n - (espositoA n * y ^ n -
          2 * ((if 1 ≤ n then espositoA (n - 1) else 0) * y ^ n) +
          (if 2 ≤ n then espositoA (n - 2) else 0) * y ^ n) := by
      ext n; dsimp only [F_ps]; rw [map_sub, PowerSeries.coeff_one, coeff_one_sub_X_sq_mul]
      simp only [espositoSeries_coeff]; ring
    rw [hF_eq, hs0.tsum_sub ((ha_sum.sub (hs1.mul_left 2)).add hs2),
      (ha_sum.sub (hs1.mul_left 2)).tsum_add hs2, ha_sum.tsum_sub (hs1.mul_left 2),
      tsum_mul_left, tsum_ite_sub_mul_pow ha_sum 1, tsum_ite_sub_mul_pow ha_sum 2,
      tsum_eq_single 0 (fun n hn => by simp [hn])]
    simp only [↓reduceIte, pow_zero, mul_one]
    dsimp only [y]; rw [← hu t ht]; ring
  have hG_tsum : ∑' n, PowerSeries.coeff n G_ps * y ^ n =
      1 - ∑' n, ((n + 1 : ℕ) : ℝ) * espositoATilde (n + 1) * (1 - t) ^ (n + 1) := by
    rw [(Summable.of_norm hG_norm).tsum_eq_zero_add,
      show PowerSeries.coeff 0 G_ps * y ^ 0 = 1 by simp [G_ps], sub_eq_add_neg, ← tsum_neg]
    congr 1; refine tsum_congr fun n => ?_
    dsimp only [G_ps, y]
    rw [map_sub, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega), zero_sub,
      PowerSeries.coeff_mk]; ring
  have hL_tsum : ∑' n, PowerSeries.coeff n L_ps * y ^ n = 2 * gamma * (1 - t) * t * u t := by
    have hL_eq : (fun n : ℕ => PowerSeries.coeff n L_ps * y ^ n) = fun n =>
        (2 * gamma) * ((if 1 ≤ n then espositoA (n - 1) else 0) * y ^ n -
          (if 2 ≤ n then espositoA (n - 2) else 0) * y ^ n) := by
      ext n; dsimp only [L_ps]; rw [map_smul, coeff_X_mul_one_sub_X_mul, smul_eq_mul]
      simp only [espositoSeries_coeff]; ring
    rw [hL_eq, tsum_mul_left, hs1.tsum_sub hs2, tsum_ite_sub_mul_pow ha_sum 1,
      tsum_ite_sub_mul_pow ha_sum 2]
    dsimp only [y]; rw [← hu t ht]; ring
  have hprod : (∑' i, PowerSeries.coeff i F_ps * y ^ i) *
      (∑' j, PowerSeries.coeff j G_ps * y ^ j) = ∑' n, PowerSeries.coeff n L_ps * y ^ n := by
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hF_norm hG_norm]
    refine tsum_congr fun n => ?_
    have hFG : L_ps = F_ps * G_ps := espositoATilde_series_eq
    have hcoeff : PowerSeries.coeff n L_ps = ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k F_ps * PowerSeries.coeff (n - k) G_ps := by
      rw [hFG, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i F_ps * PowerSeries.coeff j G_ps) n]
    rw [hcoeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc PowerSeries.coeff k F_ps * y ^ k * (PowerSeries.coeff (n - k) G_ps * y ^ (n - k))
        = PowerSeries.coeff k F_ps * PowerSeries.coeff (n - k) G_ps * (y ^ k * y ^ (n - k)) := by
            ring
      _ = PowerSeries.coeff k F_ps * PowerSeries.coeff (n - k) G_ps * y ^ n := by
            rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [hF_tsum, hG_tsum, hL_tsum] at hprod
  have hden : 1 - t ^ 2 * u t ≠ 0 := (hu_sol.denom_pos ⟨ht.1.le, ht.2⟩).ne'
  have hg : gamma ≠ 0 := gamma_pos.ne'
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
  field_simp [hden, hg, h1t]
  linarith [hprod]

/-- Analytic `\label{eq:SA2}` integral series representation for $U(t)$ on $(0, 1)$:
$U(t) = \frac{1}{2\gamma}\bigl(-\log(1-t) + \sum_{n=1}^{\infty} \tilde{a}_n (1-t)^n -
\sum_{n=1}^{\infty} \tilde{a}_n\bigr)$. -/
theorem majoranaU_series_eq {u : ℝ → ℝ} {B t : ℝ}
    (hu_sol : IsMajoranaCase1Solution u B)
    (ha : Summable espositoA)
    (haT : Summable espositoATilde)
    (hu : ∀ s ∈ Set.Ioo (0 : ℝ) 1, u s = ∑' n, espositoA n * (1 - s) ^ n)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    majoranaU u t =
      (2 * gamma)⁻¹ *
        (-Real.log (1 - t) + ∑' n, espositoATilde (n + 1) * (1 - t) ^ (n + 1) -
          ∑' n, espositoATilde (n + 1)) := by
  let g : ℝ → ℝ := fun s => (2 * gamma)⁻¹ *
    (-Real.log (1 - s) + ∑' n, espositoATilde (n + 1) * (1 - s) ^ (n + 1) -
      ∑' n, espositoATilde (n + 1))
  let D : ℝ → ℝ := fun s => majoranaU u s - g s
  have hD_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt D 0 s := by
    intro s hs
    have hdU := majoranaU_hasDerivAt hu_sol.continuousOn (fun _ hr => hu_sol.denom_pos hr) hs
    have hs1 : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
    have hd_sub : HasDerivAt (fun w : ℝ => 1 - w) (-1) s := (hasDerivAt_id s).const_sub (1 : ℝ)
    have hd_log : HasDerivAt (fun w : ℝ => -Real.log (1 - w)) (1 - s)⁻¹ s := by
      refine ((Real.hasDerivAt_log hs1).comp s hd_sub).neg.congr_deriv (by ring)
    let r : ℝ := ((1 - s) + 1) / 2
    have hr1 : r < 1 := by dsimp [r]; linarith [hs.1]
    have hy_mem : 1 - s ∈ Set.Ioo (-r) r := by
      dsimp [r]; exact ⟨by linarith [hs.1, hs.2], by linarith [hs.1]⟩
    have hdT := (hasDerivAt_powerSeries_tail haT hr1 hy_mem).comp s hd_sub
    have hdg : HasDerivAt g ((2 * gamma)⁻¹ *
        ((1 - s)⁻¹ - ∑' n, ((n + 1 : ℕ) : ℝ) * espositoATilde (n + 1) * (1 - s) ^ n)) s :=
      (((hd_log.add hdT).sub_const (∑' n, espositoATilde (n + 1))).const_mul
        (2 * gamma)⁻¹).congr_deriv (by ring)
    have hmul_sum :
        ∑' n, ((n + 1 : ℕ) : ℝ) * espositoATilde (n + 1) * (1 - s) ^ (n + 1) =
          (1 - s) * ∑' n, ((n + 1 : ℕ) : ℝ) * espositoATilde (n + 1) * (1 - s) ^ n := by
      rw [← tsum_mul_left]; refine tsum_congr fun n => by rw [pow_succ]; ring
    refine (hdU.sub hdg).congr_deriv ?_
    rw [majoranaU_deriv_series_eq hu_sol ha haT hu hs, hmul_sum]
    field_simp [hs1]; ring
  have hD_const : ∀ s ∈ Set.Ioo (0 : ℝ) 1, D s = D t := fun s hs =>
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 1).isPreconnected
      (fun w hw => (hD_deriv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hD_deriv w hw).deriv) hs ht
  have hint_half : IntervalIntegrable (fun s => s * u s / (1 - s ^ 2 * u s)) volume 0 (1 / 2) := by
    have hsub : Set.Icc (0 : ℝ) (1 / 2) ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_right (by norm_num)
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
      (((continuousOn_id.mul (hu_sol.continuousOn.mono hsub)).div
        (continuousOn_const.sub ((continuousOn_id.pow 2).mul (hu_sol.continuousOn.mono hsub)))
        fun s hs => (hu_sol.denom_pos ⟨hs.1, lt_of_le_of_lt hs.2 (by norm_num)⟩).ne'))
  have hU_lim : Tendsto (majoranaU u) (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval' hint_half
      (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨le_rfl, by norm_num⟩)
    rw [Set.uIcc_of_le (by norm_num)] at hprim
    have hU0 : Tendsto (majoranaU u) (nhdsWithin 0 (Set.Icc 0 (1 / 2))) (nhds 0) := by
      simpa [majoranaU_def, majoranaU_zero] using (hprim 0 ⟨le_rfl, by norm_num⟩).tendsto
    have hle : nhdsWithin (0 : ℝ) (Set.Ioo 0 1) ≤ nhdsWithin 0 (Set.Icc 0 (1 / 2)) := by
      rw [nhdsWithin_le_iff, mem_nhdsWithin_iff_eventually]
      filter_upwards [eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with s hs_lt hs_mem
      exact ⟨hs_mem.1.le, hs_lt.le⟩
    exact hU0.mono_left hle
  have hg_lim : Tendsto g (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) := by
    have htsum_eq : ∑' n, espositoATilde (n + 1) = ∑' n, espositoATilde n := by
      rw [← Summable.sum_add_tsum_nat_add 1 haT]; simp
    have hcomp := (Real.tendsto_tsum_powerSeries_nhdsWithin_lt
      haT.hasSum.tendsto_sum_nat).comp tendsto_one_sub_nhdsWithin_Ioo
    have hlog : Tendsto (fun s : ℝ => -Real.log (1 - s)) (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) := by
      have hc : ContinuousAt (fun s : ℝ => -Real.log (1 - s)) 0 :=
        ((Real.continuousAt_log (by norm_num : (1 - (0 : ℝ)) ≠ 0)).comp
          (continuous_const.sub continuous_id).continuousAt).neg
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hval :
        (2 * gamma)⁻¹ * (0 + ∑' n, espositoATilde n - ∑' n, espositoATilde (n + 1)) = 0 := by
      rw [← htsum_eq]; ring
    have h1 := ((hlog.add hcomp).sub_const (∑' n, espositoATilde (n + 1))).const_mul (2 * gamma)⁻¹
    rw [hval] at h1
    refine h1.congr fun s => ?_
    dsimp only [g, Function.comp_apply]
    rw [espositoATilde_tsum_shift]
  have hD_lim0 : Tendsto D (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) := by
    simpa only [sub_zero] using hU_lim.sub hg_lim
  have hD_limt : Tendsto D (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (D t)) :=
    tendsto_const_nhds.congr'
      (by filter_upwards [self_mem_nhdsWithin] with s hs using (hD_const s hs).symm)
  have : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)) := nhdsWithin_zero_Ioo_neBot
  exact sub_eq_zero.mp (tendsto_nhds_unique hD_limt hD_lim0)

/-! ### Endpoint Series Sums -/

/-- Endpoint boundary sum $u(0) = \sum_{n=0}^{\infty} a_n$ via Abel's radial
limit theorem for power series. -/
theorem espositoSeries_boundary_sum_zero {u : ℝ → ℝ}
    (ha : Summable espositoA)
    (hu : ∀ t ∈ Set.Ioo (0 : ℝ) 1, u t = ∑' n, espositoA n * (1 - t) ^ n)
    (hu_cont : ContinuousWithinAt u (Set.Icc 0 1) 0) :
    u 0 = ∑' n, espositoA n := by
  have hrad : Tendsto (fun x : ℝ => ∑' n, espositoA n * x ^ n)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (∑' n, espositoA n)) :=
    Real.tendsto_tsum_powerSeries_nhdsWithin_lt ha.hasSum.tendsto_sum_nat
  have hcomp : Tendsto (fun t : ℝ => ∑' n, espositoA n * (1 - t) ^ n)
      (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (∑' n, espositoA n)) :=
    hrad.comp tendsto_one_sub_nhdsWithin_Ioo
  have hu_lim : Tendsto u (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (∑' n, espositoA n)) :=
    hcomp.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using (hu t ht).symm)
  have hu_lim0 : Tendsto u (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (u 0)) :=
    hu_cont.tendsto.mono_left (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
  have : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)) := nhdsWithin_zero_Ioo_neBot
  exact tendsto_nhds_unique hu_lim0 hu_lim

/-- Endpoint boundary sum $2\gamma\overline{U} = \sum_{n=1}^{\infty} \tilde{a}_n$ via the
regularized limit $\overline{U} = \lim_{t \to 1^-}
\bigl(-\frac{1}{2\gamma}\log(1-t) - U(t)\bigr)$. -/
theorem espositoATilde_boundary_sum_one {U : ℝ → ℝ} {UBar : ℝ}
    (haT : Summable espositoATilde)
    (hU : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      U t = (2 * gamma)⁻¹ *
        (-Real.log (1 - t) +
          ∑' n, espositoATilde (n + 1) * (1 - t) ^ (n + 1) - ∑' n, espositoATilde (n + 1)))
    (hUBar : Tendsto (fun t => -(1 / (2 * gamma)) * Real.log (1 - t) - U t)
      (nhdsWithin 1 (Set.Iio 1)) (nhds UBar)) :
    2 * gamma * UBar = ∑' n, espositoATilde (n + 1) := by
  have hT_cont0 : Tendsto (fun z : ℝ => ∑' n, espositoATilde (n + 1) * z ^ (n + 1))
      (nhds 0) (nhds 0) := by
    simpa using (hasDerivAt_powerSeries_tail haT (by norm_num : (1 / 2 : ℝ) < 1)
      (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2))).continuousAt.tendsto
  have h1t : Tendsto (fun t : ℝ => 1 - t) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have hc : ContinuousAt (fun t : ℝ => 1 - t) 1 :=
      (continuous_const.sub continuous_id).continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hreg_lim :
      Tendsto (fun t => -(1 / (2 * gamma)) * Real.log (1 - t) - U t)
        (nhdsWithin 1 (Set.Iio 1)) (nhds ((2 * gamma)⁻¹ * ∑' n, espositoATilde (n + 1))) := by
    have h1 := ((tendsto_const_nhds (x := ∑' n, espositoATilde (n + 1))).sub
      (hT_cont0.comp h1t)).const_mul (2 * gamma)⁻¹
    rw [sub_zero] at h1
    refine h1.congr' ?_
    rw [← nhdsWithin_one_Ioo_eq_Iio]
    filter_upwards [self_mem_nhdsWithin] with t ht
    dsimp only [Function.comp_apply]
    rw [hU t ht, one_div]; ring
  have : Filter.NeBot (nhdsWithin (1 : ℝ) (Set.Iio 1)) := nhdsWithin_one_Iio_neBot
  have heq : UBar = (2 * gamma)⁻¹ * ∑' n, espositoATilde (n + 1) :=
    tendsto_nhds_unique hUBar hreg_lim
  have hg : gamma ≠ 0 := gamma_pos.ne'
  rw [heq]; field_simp [hg]

/-- Endpoint boundary sum `\label{eq:SA3a}` for any Case (i) Majorana solution $u$:
$\bigl(\frac{16}{3}\bigr)^{1/3} B = u(0) = \sum_{n=0}^{\infty} a_n$. -/
theorem espositoSeries_boundary_sum_solution {u : ℝ → ℝ} {B : ℝ}
    (hu_sol : IsMajoranaCase1Solution u B)
    (ha : Summable espositoA)
    (hu : ∀ t ∈ Set.Ioo (0 : ℝ) 1, u t = ∑' n, espositoA n * (1 - t) ^ n) :
    (16 / 3 : ℝ) ^ ((1 / 3 : ℝ)) * B = u 0 ∧ u 0 = ∑' n, espositoA n :=
  ⟨hu_sol.at_zero.symm,
    espositoSeries_boundary_sum_zero ha hu (hu_sol.continuousOn 0 ⟨le_rfl, zero_le_one⟩)⟩

/-- Endpoint boundary sum `\label{eq:SA3b}` linking $\beta$ and $\overline{U}$ for any Case (i)
Majorana solution $u$:
$\log\bigl(6 \cdot 12^{2\gamma/3} / \beta\bigr) = 2\gamma\overline{U} =
\sum_{n=1}^{\infty} \tilde{a}_n$. -/
theorem espositoATilde_boundary_sum_log_beta {u : ℝ → ℝ} {B beta : ℝ}
    (hu_sol : IsMajoranaCase1Solution u B)
    (ha : Summable espositoA)
    (haT : Summable espositoATilde)
    (hu : ∀ s ∈ Set.Ioo (0 : ℝ) 1, u s = ∑' n, espositoA n * (1 - s) ^ n)
    (hint : IntervalIntegrable
      (fun t => 1 / (2 * gamma * (1 - t)) - t * u t / (1 - t ^ 2 * u t)) volume 0 1)
    (hbeta : beta = 6 * (12 : ℝ) ^ (2 * gamma / 3) * Real.exp (-2 * gamma * majoranaUBar u)) :
    Real.log (6 * (12 : ℝ) ^ (2 * gamma / 3) / beta) = 2 * gamma * majoranaUBar u ∧
      2 * gamma * majoranaUBar u = ∑' n, espositoATilde (n + 1) := by
  refine ⟨log_beta_eq_two_gamma_UBar hbeta, ?_⟩
  let g : ℝ → ℝ := fun t => 1 / (2 * gamma * (1 - t)) - t * u t / (1 - t ^ 2 * u t)
  have hprim : ContinuousOn (fun t => ∫ t' in (0 : ℝ)..t, g t') (Set.uIcc 0 1) :=
    intervalIntegral.continuousOn_primitive_interval' hint
      (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)
  rw [Set.uIcc_of_le zero_le_one] at hprim
  have hint_lim : Tendsto (fun t => ∫ t' in (0 : ℝ)..t, g t')
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds (majoranaUBar u)) := by
    simpa [majoranaUBar_def, g] using (hprim 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_mono 1 Set.Ioo_subset_Icc_self)
  have hUBar_lim :
      Tendsto (fun t => -(1 / (2 * gamma)) * Real.log (1 - t) - majoranaU u t)
        (nhdsWithin 1 (Set.Iio 1)) (nhds (majoranaUBar u)) := by
    rw [← nhdsWithin_one_Ioo_eq_Iio]
    exact hint_lim.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using
      majoranaUBar_partial_integral hu_sol.continuousOn (fun _ hs => hu_sol.denom_pos hs) ht)
  exact espositoATilde_boundary_sum_one haT
    (fun t ht => majoranaU_series_eq hu_sol ha haT hu ht) hUBar_lim

/-! ### Full Analytic `\label{eq:OA4}` Identity for `majoranaU` -/

/-- Full analytic Case (i) expansion `\label{eq:OA4}` for $\exp(-2\kappa U(t))$ on $(0, 1)$
under convergence of the series for $a_n$, $\tilde{a}_n$, and $\overline{a}_n(\kappa/\gamma)$. -/
theorem espositoABar_oa4_analytic {u : ℝ → ℝ} {B beta kappa t : ℝ}
    (hu_sol : IsMajoranaCase1Solution u B)
    (ha : Summable espositoA)
    (haT : Summable espositoATilde)
    (haB : Summable (espositoABar (kappa / gamma)))
    (hu : ∀ s ∈ Set.Ioo (0 : ℝ) 1, u s = ∑' n, espositoA n * (1 - s) ^ n)
    (hint : IntervalIntegrable
      (fun s => 1 / (2 * gamma * (1 - s)) - s * u s / (1 - s ^ 2 * u s)) volume 0 1)
    (hbeta : beta = 6 * (12 : ℝ) ^ (2 * gamma / 3) * Real.exp (-2 * gamma * majoranaUBar u))
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Real.exp (-2 * kappa * majoranaU u t) =
      Real.exp (2 * kappa * majoranaUBar u) * (1 - t) ^ (kappa / gamma) *
        (1 - ∑' n, espositoABar (kappa / gamma) (n + 1) * (1 - t) ^ (n + 1)) ∧
    Real.exp (-2 * kappa * majoranaU u t) =
      (6 / beta) ^ (kappa / gamma) * (12 : ℝ) ^ (2 * kappa / 3) * (1 - t) ^ (kappa / gamma) *
        (1 - ∑' n, espositoABar (kappa / gamma) (n + 1) * (1 - t) ^ (n + 1)) := by
  have hg : gamma ≠ 0 := gamma_pos.ne'
  have h1t_mem : 1 - t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hU_eq := majoranaU_series_eq hu_sol ha haT hu ht
  rw [← (espositoATilde_boundary_sum_log_beta hu_sol ha haT hu hint hbeta).2] at hU_eq
  have hexp_arg : -2 * kappa * majoranaU u t =
      2 * kappa * majoranaUBar u + Real.log (1 - t) * (kappa / gamma) +
        -(kappa / gamma) * ∑' n, espositoATilde (n + 1) * (1 - t) ^ (n + 1) := by
    rw [hU_eq]; field_simp [hg]; ring
  have hfirst : Real.exp (-2 * kappa * majoranaU u t) =
      Real.exp (2 * kappa * majoranaUBar u) * (1 - t) ^ (kappa / gamma) *
        (1 - ∑' n, espositoABar (kappa / gamma) (n + 1) * (1 - t) ^ (n + 1)) := by
    rw [hexp_arg, Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos (sub_pos.mpr ht.2),
      espositoABar_exp_eq (kappa / gamma) haT haB h1t_mem]
  exact ⟨hfirst, by rw [hfirst, oa4_prefactor_eq kappa hbeta]⟩

end Papers.arxiv_2603_29482

end
