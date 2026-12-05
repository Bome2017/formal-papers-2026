module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Victor Feldman, "Anomalous Partial
   Quotients in the Continued Fraction of $\sqrt{\zeta(3)-S_N}$", arXiv:2607.04077,
   https://arxiv.org/abs/2607.04077v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Euler–Maclaurin Enclosure and General-Index Asymptotics for $\zeta(3) - S_N$

This module formalizes the analytic Euler–Maclaurin remainder enclosure and general-$N$
asymptotic expansions for the tail $R_N = \zeta(3) - S_N$ of Apéry's constant, where
$S_N = \sum_{j=1}^N j^{-3}$, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_04077.zeta3PartialSum`: the finite partial sum
  $S_N = \sum_{j=1}^N j^{-3}$.
* `Papers.arxiv_2607_04077.zeta3Tail`: the canonical tail
  $R_N = \mathrm{Re}\,\zeta(3) - S_N$, linked to Mathlib's `riemannZeta 3`
  (`riemannZeta_three_im`, `riemannZeta_three_eq_ofReal`) and the shifted real $p$-series
  $\sum_{m=0}^\infty (m + N + 1)^{-3}$ (`hasSum_zeta3`, `hasSum_zeta3Tail`,
  `zeta3Tail_eq_tsum`, `zeta3Tail_pos`, `strictAnti_zeta3Tail`, `zeta3Tail_lt_one`,
  `sqrt_zeta3Tail_lt_one`).
* `Papers.arxiv_2607_04077.emAntidiff`, `emDefect`, `emDefectNum`: the order-$j^{-18}$
  Euler–Maclaurin antidifference $\varphi(j)$ of $j^{-3}$, its backward-difference defect
  $D(j) = \varphi(j) - \varphi(j + 1) - j^{-3}$, and the degree-$15$ positive-coefficient
  numerator polynomial $\mathrm{Num}(j)$ satisfying
  $D(j) = -\mathrm{Num}(j) / (420\,j^{18}(j+1)^{18})$ (`emDefect_eq_neg_div`,
  `emDefectNum_pos`, `emDefect_neg`, `abs_emDefect_le_tight`, `abs_emDefect_le`).
* `Papers.arxiv_2607_04077.zeta3Tail_eq_emAntidiff_sub_tsum`,
  `zeta3Tail_enclosure_tight`, `zeta3Tail_enclosure`: exact telescoping representation
  $R_N = \varphi(N + 1) - \sum_{m=0}^\infty D(m + N + 1)$ (`tendsto_emAntidiff_atTop`,
  `hasSum_emAntidiff_sub`, `summable_emDefect`, `tsum_inv_pow_twentyOne_le_tight`,
  `tsum_inv_pow_twentyOne_le`) and two-sided rational enclosures of $R_N$, together with
  alternating-pair polynomial truncations (`emAntidiff_gt_trunc10`, `emAntidiff_lt_trunc8`).
* `Papers.arxiv_2607_04077.halfTailSqrt`, `invSqrtTwoTail`: the scaled square-root tail
  $g(N) = \sqrt{R_N / 2}$ and rational-series quantity $f(1/N) = 1 / \sqrt{2 R_N}$
  (`inv_sqrt_zeta3Tail_eq_sqrt_two_mul`, `inv_halfTailSqrt_eq_two_mul`), with sharp two-sided
  Laurent bounds (`two_mul_invSqrtTwoTail_bounds`), leading continued-fraction floors
  (`floor_halfTailSqrt`, `floor_inv_halfTailSqrt`, `floor_inv_sub_inv_halfTailSqrt`) for $N \ge 3$,
  and rational series approximation (`invSqrtTwoTail_series_approx`).
* `Papers.arxiv_2607_04077.pellTailApprox`, `pellInvSqrtApprox`: the Laurent expansions of
  $R_{N_k}$ and $1/\sqrt{R_{N_k}}$ in $M_k$ at Pell indices.

## Source correspondence

* Abstract (line 32): definitions of $S_N$ (`zeta3PartialSum`) and $R_N = \zeta(3) - S_N$
  (`zeta3Tail`).
* Section 2 (lines 174–213, 220–234): Euler–Maclaurin antidifference $\varphi(j)$
  (`emAntidiff`), rational defect $D(j)$ and numerator $\mathrm{Num}(j)$ (`emDefect`,
  `emDefectNum`, `emDefect_eq_neg_div`), defect sign and majorants (`emDefect_neg`,
  `abs_emDefect_le_tight`, `abs_emDefect_le`), telescoping identity and rational enclosures
  (`zeta3Tail_eq_emAntidiff_sub_tsum`, `zeta3Tail_enclosure_tight`, `zeta3Tail_enclosure`), and
  target Pell-index expansions (`pellTailApprox`, `pellInvSqrtApprox`).
* Section 4.2 (lines 420–431): $g(N) = \sqrt{R_N / 2}$ (`halfTailSqrt`) and rigorous leading
  floor determinations from `two_mul_invSqrtTwoTail_bounds`.
* Section 5.1 (lines 519–528): factorization $1/\sqrt{R_N} = \sqrt{2}\,f(1/N)$ and rational
  series approximation (`invSqrtTwoTail`, `inv_sqrt_zeta3Tail_eq_sqrt_two_mul`,
  `invSqrtTwoTail_series_approx`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Topology

namespace Papers.arxiv_2607_04077

/-! ### Canonical $\zeta(3)$ partial sums and tail $R_N = \zeta(3) - S_N$ -/

/-- The finite partial sum $S_N = \sum_{j=1}^N j^{-3}$ of the real $p$-series for $\zeta(3)$. -/
noncomputable def zeta3PartialSum (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ) ^ 3

/-- Definitional unfolding of `zeta3PartialSum`. -/
theorem zeta3PartialSum_def (N : ℕ) :
    zeta3PartialSum N = ∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ) ^ 3 := by rfl

/-- At $N = 0$, the partial sum $S_0$ over the empty interval $[1, 0]$ vanishes. -/
@[simp, grind =]
theorem zeta3PartialSum_zero : zeta3PartialSum 0 = 0 := by simp [zeta3PartialSum]

/-- Stepping $S_N$ to $S_{N+1}$ appends the term $(N + 1)^{-3}$. -/
theorem zeta3PartialSum_succ (N : ℕ) :
    zeta3PartialSum (N + 1) = zeta3PartialSum N + (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 3 := by
  unfold zeta3PartialSum
  exact Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)) _

/-- Every partial sum $S_N$ is nonnegative. -/
theorem zeta3PartialSum_nonneg (N : ℕ) : 0 ≤ zeta3PartialSum N :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma zeta3PartialSum_eq_sum_range (N : ℕ) :
    zeta3PartialSum N = ∑ m ∈ Finset.range N, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 3 := by
  induction N with
  | zero => simp
  | succ N ih => rw [zeta3PartialSum_succ, Finset.sum_range_succ, ih]

/-- The tail $R_N = \mathrm{Re}\,\zeta(3) - S_N$ of Apéry's constant $\zeta(3)$ after $N$ terms. -/
noncomputable def zeta3Tail (N : ℕ) : ℝ := (riemannZeta 3).re - zeta3PartialSum N

/-- Definitional unfolding of `zeta3Tail`. -/
theorem zeta3Tail_def (N : ℕ) : zeta3Tail N = (riemannZeta 3).re - zeta3PartialSum N := by rfl

/-- At $N = 0$, the tail $R_0$ equals $\mathrm{Re}\,\zeta(3)$. -/
@[simp, grind =]
theorem zeta3Tail_zero : zeta3Tail 0 = (riemannZeta 3).re := by simp [zeta3Tail]

private lemma riemannZeta_three_eq_ofReal_tsum :
    riemannZeta 3 = ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ) := by
  have hz := zeta_nat_eq_tsum_of_gt_one (k := 3) (by norm_num)
  rw [Nat.cast_ofNat] at hz
  rw [hz, Complex.ofReal_tsum]
  congr 1 with n; push_cast; rfl

/-- The imaginary part of $\zeta(3)$ vanishes. -/
@[simp, grind =]
theorem riemannZeta_three_im : (riemannZeta 3).im = 0 := by
  rw [riemannZeta_three_eq_ofReal_tsum, Complex.ofReal_im]

/-- As a complex number, $\zeta(3)$ coincides with the coercion of its real part. -/
theorem riemannZeta_three_eq_ofReal : riemannZeta 3 = ((riemannZeta 3).re : ℂ) := by
  rw [riemannZeta_three_eq_ofReal_tsum, Complex.ofReal_re]

/-- The real $p$-series $\sum_{m=0}^\infty (m + 1)^{-3}$ converges to $\mathrm{Re}\,\zeta(3)$. -/
theorem hasSum_zeta3 :
    HasSum (fun m : ℕ ↦ (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 3) (riemannZeta 3).re := by
  have hsum : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 3) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hre : (riemannZeta 3).re = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 3 := by
    rw [riemannZeta_three_eq_ofReal_tsum, Complex.ofReal_re]
  rw [hasSum_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 3) 1]
  simpa [hre] using hsum.hasSum

/-- For every $N$, the shifted real $p$-series $\sum_{m=0}^\infty (m + N + 1)^{-3}$ converges to
$R_N = \mathrm{Re}\,\zeta(3) - S_N$. -/
theorem hasSum_zeta3Tail (N : ℕ) :
    HasSum (fun m : ℕ ↦ (1 : ℝ) / ((m + N + 1 : ℕ) : ℝ) ^ 3) (zeta3Tail N) := by
  have h := (hasSum_nat_add_iff'
    (f := fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 3) N).mpr hasSum_zeta3
  rwa [← zeta3PartialSum_eq_sum_range, ← zeta3Tail_def] at h

/-- Representation of the tail $R_N$ as a real `tsum` over $m \ge 0$. -/
theorem zeta3Tail_eq_tsum (N : ℕ) :
    zeta3Tail N = ∑' m : ℕ, (1 : ℝ) / ((m + N + 1 : ℕ) : ℝ) ^ 3 :=
  (hasSum_zeta3Tail N).tsum_eq.symm

/-- Recurrence splitting off the leading term $(N + 1)^{-3}$ from $R_N$. -/
theorem zeta3Tail_succ (N : ℕ) :
    zeta3Tail N = (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 3 + zeta3Tail (N + 1) := by
  unfold zeta3Tail; rw [zeta3PartialSum_succ]; ring

/-- The tail $R_N$ is strictly positive for every $N \in \mathbb{N}$. -/
theorem zeta3Tail_pos (N : ℕ) : 0 < zeta3Tail N := by
  rw [zeta3Tail_eq_tsum]
  have h0 : (0 : ℝ) < (1 : ℝ) / ((0 + N + 1 : ℕ) : ℝ) ^ 3 := by positivity
  exact h0.trans_le <| (hasSum_zeta3Tail N).summable.le_tsum 0 fun m _ ↦ by positivity

/-- The sequence $N \mapsto R_N$ is strictly decreasing on $\mathbb{N}$. -/
theorem strictAnti_zeta3Tail : StrictAnti zeta3Tail :=
  strictAnti_nat_of_succ_lt fun N ↦ by
    have hterm : (0 : ℝ) < (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 3 := by positivity
    linarith [zeta3Tail_succ N]

private lemma zeta3Tail_one_le_half : zeta3Tail 1 ≤ 1 / 2 := by
  rw [zeta3Tail_eq_tsum]
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun K ↦ ?_
  let u : ℕ → ℝ := fun m ↦ 1 / (2 * ((m : ℝ) + 1))
  have hle : ∀ m ∈ Finset.range K,
      (1 : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) ^ 3 ≤ u m - u (m + 1) := by
    intro m _
    dsimp [u]
    have hc1 : ((m + 1 + 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
    have hc2 : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
    rw [hc1, hc2, div_sub_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hpoly : 0 ≤ 2 * (m : ℝ) ^ 3 + 8 * (m : ℝ) ^ 2 + 12 * (m : ℝ) + 8 := by positivity
    linarith [show (1 * (2 * ((m : ℝ) + 2)) - 2 * ((m : ℝ) + 1) * 1) * ((m : ℝ) + 2) ^ 3 -
        1 * (2 * ((m : ℝ) + 1) * (2 * ((m : ℝ) + 2))) =
        2 * (m : ℝ) ^ 3 + 8 * (m : ℝ) ^ 2 + 12 * (m : ℝ) + 8 by ring]
  calc
    ∑ m ∈ Finset.range K, (1 : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) ^ 3
        ≤ ∑ m ∈ Finset.range K, (u m - u (m + 1)) := Finset.sum_le_sum hle
    _ = u 0 - u K := Finset.sum_range_sub' u K
    _ ≤ 1 / 2 := by
      have huK : 0 ≤ u K := by dsimp [u]; positivity
      have hu0 : u 0 = 1 / 2 := by dsimp [u]; norm_num
      linarith

/-- For every $N \ge 1$, the tail $R_N$ is strictly less than $1$. -/
theorem zeta3Tail_lt_one {N : ℕ} (hN : 1 ≤ N) : zeta3Tail N < 1 :=
  lt_of_le_of_lt (strictAnti_zeta3Tail.antitone hN) (by linarith [zeta3Tail_one_le_half])

/-- For every $N \ge 1$, $\sqrt{R_N} < 1$. -/
theorem sqrt_zeta3Tail_lt_one {N : ℕ} (hN : 1 ≤ N) : Real.sqrt (zeta3Tail N) < 1 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (zeta3Tail_pos N).le (zeta3Tail_lt_one hN)

/-- For every $N \in \mathbb{N}$ (including $N = 0$), the tail $R_N$ is strictly less than $2$. -/
theorem zeta3Tail_lt_two (N : ℕ) : zeta3Tail N < 2 := by
  have h0 : zeta3Tail 0 ≤ 3 / 2 := by
    have hsucc := zeta3Tail_succ 0
    have h1 : (1 : ℝ) / ((0 + 1 : ℕ) : ℝ) ^ 3 = 1 := by norm_num
    linarith [zeta3Tail_one_le_half]
  linarith [strictAnti_zeta3Tail.antitone (Nat.zero_le N)]

/-! ### Euler–Maclaurin antidifference $\varphi(j)$, defect $D(j)$, and $\mathrm{Num}(j)$ -/

/-- The Euler–Maclaurin antidifference $\varphi(j)$ of $j^{-3}$ truncated at order $j^{-18}$. -/
noncomputable def emAntidiff (j : ℝ) : ℝ :=
  1 / (2 * j ^ 2) + 1 / (2 * j ^ 3) + 1 / (4 * j ^ 4) - 1 / (12 * j ^ 6) +
    1 / (12 * j ^ 8) - 3 / (20 * j ^ 10) + 5 / (12 * j ^ 12) - 691 / (420 * j ^ 14) +
    35 / (4 * j ^ 16) - 3617 / (60 * j ^ 18)

/-- Definitional unfolding of `emAntidiff`. -/
theorem emAntidiff_def (j : ℝ) :
    emAntidiff j =
      1 / (2 * j ^ 2) + 1 / (2 * j ^ 3) + 1 / (4 * j ^ 4) - 1 / (12 * j ^ 6) +
        1 / (12 * j ^ 8) - 3 / (20 * j ^ 10) + 5 / (12 * j ^ 12) - 691 / (420 * j ^ 14) +
        35 / (4 * j ^ 16) - 3617 / (60 * j ^ 18) := by rfl

/-- The backward-difference Euler–Maclaurin defect $D(j) = \varphi(j) - \varphi(j + 1) - j^{-3}$. -/
noncomputable def emDefect (j : ℝ) : ℝ := emAntidiff j - emAntidiff (j + 1) - 1 / j ^ 3

/-- Definitional unfolding of `emDefect`. -/
theorem emDefect_def (j : ℝ) : emDefect j = emAntidiff j - emAntidiff (j + 1) - 1 / j ^ 3 := by
  rfl

/-- The degree-$15$ polynomial $\mathrm{Num}(j)$ with positive integer coefficients appearing in the
rational form $D(j) = -\mathrm{Num}(j) / (420\,j^{18}(j + 1)^{18})$ of `emDefect`. -/
def emDefectNum (j : ℝ) : ℝ :=
  4386700 * j ^ 15 + 32900250 * j ^ 14 + 128519066 * j ^ 13 + 336386804 * j ^ 12 +
    647615118 * j ^ 11 + 959399980 * j ^ 10 + 1119835402 * j ^ 9 + 1041773850 * j ^ 8 +
    774825162 * j ^ 7 + 458881964 * j ^ 6 + 213946830 * j ^ 5 + 76914556 * j ^ 4 +
    20594154 * j ^ 3 + 3870132 * j ^ 2 + 455742 * j + 25319

/-- Definitional unfolding of `emDefectNum`. -/
theorem emDefectNum_def (j : ℝ) :
    emDefectNum j =
      4386700 * j ^ 15 + 32900250 * j ^ 14 + 128519066 * j ^ 13 + 336386804 * j ^ 12 +
        647615118 * j ^ 11 + 959399980 * j ^ 10 + 1119835402 * j ^ 9 + 1041773850 * j ^ 8 +
        774825162 * j ^ 7 + 458881964 * j ^ 6 + 213946830 * j ^ 5 + 76914556 * j ^ 4 +
        20594154 * j ^ 3 + 3870132 * j ^ 2 + 455742 * j + 25319 := by rfl

/-- Exact rational identity expressing the Euler–Maclaurin defect $D(j)$ as
$-\mathrm{Num}(j) / (420\,j^{18}(j + 1)^{18})$ away from the poles $j = 0$ and $j = -1$. -/
theorem emDefect_eq_neg_div {j : ℝ} (hj0 : j ≠ 0) (hj1 : j + 1 ≠ 0) :
    emDefect j = -emDefectNum j / (420 * j ^ 18 * (j + 1) ^ 18) := by
  unfold emDefect emAntidiff emDefectNum
  field_simp
  ring

/-- Because all sixteen coefficients of $\mathrm{Num}(j)$ are positive, $\mathrm{Num}(j) > 0$ for
all $j \ge 0$. -/
theorem emDefectNum_pos {j : ℝ} (hj : 0 ≤ j) : 0 < emDefectNum j := by
  unfold emDefectNum
  positivity

/-- For all $j \ge 1$, the Euler–Maclaurin defect $D(j)$ is strictly negative. -/
theorem emDefect_neg {j : ℝ} (hj : 1 ≤ j) : emDefect j < 0 := by
  have hj0 : (0 : ℝ) < j := by linarith
  have hj1 : (0 : ℝ) < j + 1 := by linarith
  rw [emDefect_eq_neg_div hj0.ne' hj1.ne']
  have hnum : 0 < emDefectNum j := emDefectNum_pos hj0.le
  have hden : 0 < 420 * j ^ 18 * (j + 1) ^ 18 := by positivity
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum) hden

/-- Sharp monomial majorant $|D(j)| \le 10445\,j^{-21}$ for $j \ge 1$, derived from the leading
ratio $4386700 / 420 \approx 10444.52$ via nonnegativity of all coefficients of
$10445 \cdot 420\,(j + 1)^{18} - j^3\,\mathrm{Num}(j)$. -/
theorem abs_emDefect_le_tight {j : ℝ} (hj : 1 ≤ j) :
    |emDefect j| ≤ 10445 / j ^ 21 := by
  have hj0 : (0 : ℝ) < j := by linarith
  have hj1 : (0 : ℝ) < j + 1 := by linarith
  rw [abs_of_neg (emDefect_neg hj), emDefect_eq_neg_div hj0.ne' hj1.ne', neg_div, neg_neg]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hdiff : 0 ≤ 10445 * (420 * (j + 1) ^ 18) - j ^ 3 * emDefectNum j := by
    have hid : 10445 * (420 * (j + 1) ^ 18) - j ^ 3 * emDefectNum j =
        4386900 + 78964200 * j + 671195700 * j ^ 2 + 3579685081 * j ^ 3 +
          13423458258 * j ^ 4 + 37583089068 * j ^ 5 + 81417817446 * j ^ 6 +
          139531791044 * j ^ 7 + 191748023370 * j ^ 8 + 212832196036 * j ^ 9 +
          191187145038 * j ^ 10 + 138566931750 * j ^ 11 + 80318576198 * j ^ 12 +
          36627559220 * j ^ 13 + 12776298882 * j ^ 14 + 3243323596 * j ^ 15 +
          542676634 * j ^ 16 + 46063950 * j ^ 17 + 200 * j ^ 18 := by
      unfold emDefectNum; ring
    rw [hid]; positivity
  have hmul : 0 ≤ j ^ 18 * (10445 * (420 * (j + 1) ^ 18) - j ^ 3 * emDefectNum j) :=
    mul_nonneg (by positivity) hdiff
  linarith [show emDefectNum j * j ^ 21 = j ^ 18 * (j ^ 3 * emDefectNum j) by ring,
    show 10445 * (420 * j ^ 18 * (j + 1) ^ 18) =
      j ^ 18 * (10445 * (420 * (j + 1) ^ 18)) by ring]

/-- Monomial majorant $|D(j)| \le 13858000\,j^{-21}$ for all $j \ge 1$. -/
theorem abs_emDefect_le {j : ℝ} (hj : 1 ≤ j) : |emDefect j| ≤ 13858000 / j ^ 21 :=
  (abs_emDefect_le_tight hj).trans <| by gcongr; norm_num

/-- Alternating-pair lower truncation of $\varphi(j)$ at degree $10$, valid for all $j \ge 3$. -/
theorem emAntidiff_gt_trunc10 {j : ℝ} (hj : 3 ≤ j) :
    1 / (2 * j ^ 2) + 1 / (2 * j ^ 3) + 1 / (4 * j ^ 4) - 1 / (12 * j ^ 6) +
        1 / (12 * j ^ 8) - 3 / (20 * j ^ 10) < emAntidiff j := by
  have hj0 : (0 : ℝ) < j := by linarith
  let t : ℝ := j - 3
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hsub : emAntidiff j -
      (1 / (2 * j ^ 2) + 1 / (2 * j ^ 3) + 1 / (4 * j ^ 4) - 1 / (12 * j ^ 6) +
        1 / (12 * j ^ 8) - 3 / (20 * j ^ 10)) =
      (79360 + 202572 * t + 178986 * t ^ 2 + 86208 * t ^ 3 + 22934 * t ^ 4 +
        3150 * t ^ 5 + 175 * t ^ 6) / (420 * j ^ 18) := by
    have hj_eq : j = 3 + t := by dsimp [t]; ring
    unfold emAntidiff; field_simp [hj0.ne']; rw [hj_eq]; ring
  have hpos : 0 < (79360 + 202572 * t + 178986 * t ^ 2 + 86208 * t ^ 3 + 22934 * t ^ 4 +
      3150 * t ^ 5 + 175 * t ^ 6) / (420 * j ^ 18) := by positivity
  linarith

/-- Alternating-pair upper truncation of $\varphi(j)$ at degree $8$, valid for all $j \ge 3$. -/
theorem emAntidiff_lt_trunc8 {j : ℝ} (hj : 3 ≤ j) :
    emAntidiff j <
      1 / (2 * j ^ 2) + 1 / (2 * j ^ 3) + 1 / (4 * j ^ 4) - 1 / (12 * j ^ 6) +
        1 / (12 * j ^ 8) := by
  have hj0 : (0 : ℝ) < j := by linarith
  let t : ℝ := j - 3
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hsub : (1 / (2 * j ^ 2) + 1 / (2 * j ^ 3) + 1 / (4 * j ^ 4) - 1 / (12 * j ^ 6) +
      1 / (12 * j ^ 8)) - emAntidiff j =
      (333983 + 899676 * t + 1106970 * t ^ 2 + 771096 * t ^ 3 + 334276 * t ^ 4 +
        92106 * t ^ 5 + 15701 * t ^ 6 + 1512 * t ^ 7 + 63 * t ^ 8) / (420 * j ^ 18) := by
    have hj_eq : j = 3 + t := by dsimp [t]; ring
    unfold emAntidiff; field_simp [hj0.ne']; rw [hj_eq]; ring
  have hpos : 0 < (333983 + 899676 * t + 1106970 * t ^ 2 + 771096 * t ^ 3 + 334276 * t ^ 4 +
      92106 * t ^ 5 + 15701 * t ^ 6 + 1512 * t ^ 7 + 63 * t ^ 8) / (420 * j ^ 18) := by positivity
  linarith

/-! ### Telescoping identity and two-sided rational enclosures -/

private lemma tendsto_const_div_const_mul_pow (a b : ℝ) {k : ℕ} (hk : k ≠ 0) :
    Filter.Tendsto (fun m : ℕ ↦ a / (b * (m : ℝ) ^ k)) Filter.atTop (𝓝 0) := by
  have h0 : Filter.Tendsto (fun m : ℕ ↦ (a / b) * ((m : ℝ)⁻¹ ^ k)) Filter.atTop
      (𝓝 ((a / b) * (0 ^ k))) :=
    tendsto_const_nhds.mul (tendsto_inv_atTop_nhds_zero_nat.pow k)
  rw [zero_pow hk, mul_zero] at h0
  exact h0.congr fun m ↦ by rw [inv_pow]; ring

/-- Because every term of $\varphi(m)$ has negative degree at least $2$, $\varphi(m) \to 0$ as
$m \to \infty$. -/
theorem tendsto_emAntidiff_atTop :
    Filter.Tendsto (fun m : ℕ ↦ emAntidiff (m : ℝ)) Filter.atTop (𝓝 0) := by
  unfold emAntidiff
  have h2 := tendsto_const_div_const_mul_pow 1 2 (k := 2) (by decide)
  have h3 := tendsto_const_div_const_mul_pow 1 2 (k := 3) (by decide)
  have h4 := tendsto_const_div_const_mul_pow 1 4 (k := 4) (by decide)
  have h6 := tendsto_const_div_const_mul_pow 1 12 (k := 6) (by decide)
  have h8 := tendsto_const_div_const_mul_pow 1 12 (k := 8) (by decide)
  have h10 := tendsto_const_div_const_mul_pow 3 20 (k := 10) (by decide)
  have h12 := tendsto_const_div_const_mul_pow 5 12 (k := 12) (by decide)
  have h14 := tendsto_const_div_const_mul_pow 691 420 (k := 14) (by decide)
  have h16 := tendsto_const_div_const_mul_pow 35 4 (k := 16) (by decide)
  have h18 := tendsto_const_div_const_mul_pow 3617 60 (k := 18) (by decide)
  simpa using ((((((((h2.add h3).add h4).sub h6).add h8).sub h10).add h12).sub h14).add h16).sub h18

/-- Summability of the shifted Euler–Maclaurin defect sequence $m \mapsto D(m + N + 1)$. -/
theorem summable_emDefect (N : ℕ) :
    Summable (fun m : ℕ ↦ emDefect (m + N + 1)) := by
  have hp : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 21) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hshift : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m + (N + 1) : ℕ) : ℝ) ^ 21) :=
    (summable_nat_add_iff (N + 1)).mpr hp
  have hmaj : Summable (fun m : ℕ ↦ (10445 : ℝ) * ((1 : ℝ) / ((m + N + 1 : ℕ) : ℝ) ^ 21)) := by
    refine (hshift.mul_left 10445).congr fun m ↦ ?_
    rw [Nat.add_assoc]
  refine Summable.of_norm_bounded hmaj fun m ↦ ?_
  rw [Real.norm_eq_abs, mul_one_div]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + (N : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) N]
  have hcast : ((m + N + 1 : ℕ) : ℝ) = (m : ℝ) + (N : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  exact abs_emDefect_le_tight hm1

/-- Telescoping convergence $\sum_{m=0}^\infty (\varphi(m + N + 1) - \varphi(m + N + 2)) =
\varphi(N + 1)$. -/
theorem hasSum_emAntidiff_sub (N : ℕ) :
    HasSum (fun m : ℕ ↦ emAntidiff (m + N + 1) - emAntidiff (m + N + 2))
      (emAntidiff (N + 1)) := by
  have hsum : Summable (fun m : ℕ ↦ emAntidiff (m + N + 1) - emAntidiff (m + N + 2)) := by
    refine ((hasSum_zeta3Tail N).summable.add (summable_emDefect N)).congr fun m ↦ ?_
    have hx : (m : ℝ) + (N : ℝ) + 1 + 1 = (m : ℝ) + (N : ℝ) + 2 := by ring
    have hc3 : (1 : ℝ) / ((m + N + 1 : ℕ) : ℝ) ^ 3 = 1 / ((m : ℝ) + (N : ℝ) + 1) ^ 3 := by
      push_cast; rfl
    have hd := emDefect_def ((m : ℝ) + (N : ℝ) + 1)
    rw [hx, ← hc3] at hd
    linarith
  rw [hsum.hasSum_iff_tendsto_nat]
  let h : ℕ → ℝ := fun m ↦ emAntidiff ((m + (N + 1) : ℕ) : ℝ)
  have hlim : Filter.Tendsto h Filter.atTop (𝓝 0) :=
    (Filter.tendsto_add_atTop_iff_nat (N + 1)).mpr tendsto_emAntidiff_atTop
  have hsub_lim : Filter.Tendsto (fun K : ℕ ↦ h 0 - h K) Filter.atTop (𝓝 (emAntidiff (N + 1))) := by
    have h0 : h 0 = emAntidiff (N + 1) := by dsimp [h]; congr 1; push_cast; ring
    simpa [h0] using tendsto_const_nhds.sub hlim
  refine hsub_lim.congr fun K ↦ ?_
  rw [← Finset.sum_range_sub' h K]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp [h]
  congr 2 <;> · push_cast; ring

/-- Exact Euler–Maclaurin telescoping identity
$R_N = \varphi(N + 1) - \sum_{m=0}^\infty D(m + N + 1)$. -/
theorem zeta3Tail_eq_emAntidiff_sub_tsum (N : ℕ) :
    zeta3Tail N = emAntidiff (N + 1) - ∑' m : ℕ, emDefect (m + N + 1) := by
  have hsub := (hasSum_emAntidiff_sub N).sub (summable_emDefect N).hasSum
  have hcongr : HasSum (fun m : ℕ ↦ (1 : ℝ) / ((m + N + 1 : ℕ) : ℝ) ^ 3)
      (emAntidiff (N + 1) - ∑' m : ℕ, emDefect (m + N + 1)) := by
    refine hsub.congr_fun fun m ↦ ?_
    have hx : (m : ℝ) + (N : ℝ) + 1 + 1 = (m : ℝ) + (N : ℝ) + 2 := by ring
    have hc3 : (1 : ℝ) / ((m + N + 1 : ℕ) : ℝ) ^ 3 = 1 / ((m : ℝ) + (N : ℝ) + 1) ^ 3 := by
      push_cast; rfl
    have hd := emDefect_def ((m : ℝ) + (N : ℝ) + 1)
    rw [hx, ← hc3] at hd
    linarith
  exact (hasSum_zeta3Tail N).unique hcongr

/-- Sharp telescoping bound $\sum_{m=0}^\infty (m + N + 1)^{-21} \le 1 / (20 N^{20})$ for all
$N \ge 1$. -/
theorem tsum_inv_pow_twentyOne_le_tight {N : ℕ} (hN : 1 ≤ N) :
    (∑' m : ℕ, (1 : ℝ) / ((m + N + 1 : ℕ) : ℝ) ^ 21) ≤ 1 / (20 * (N : ℝ) ^ 20) := by
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun K ↦ ?_
  let u : ℕ → ℝ := fun m ↦ 1 / (20 * ((m + N : ℕ) : ℝ) ^ 20)
  have hstep : ∀ m ∈ Finset.range K,
      (1 : ℝ) / ((m + N + 1 : ℕ) : ℝ) ^ 21 ≤ u m - u (m + 1) := by
    intro m _
    dsimp [u]
    set x : ℝ := ((m + N : ℕ) : ℝ)
    have hx1 : (1 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast le_trans hN (Nat.le_add_left N m)
    have hx0 : (0 : ℝ) < x := by linarith
    have hc1 : ((m + N + 1 : ℕ) : ℝ) = x + 1 := by dsimp [x]; push_cast; ring
    have hc2 : ((m + 1 + N : ℕ) : ℝ) = x + 1 := by dsimp [x]; push_cast; ring
    rw [hc1, hc2, div_sub_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hbinom : x ^ 20 + 20 * x ^ 19 ≤ (x + 1) ^ 20 := by
      have hid : (x + 1) ^ 20 - x ^ 20 - 20 * x ^ 19 =
          1 + 20 * x + 190 * x ^ 2 + 1140 * x ^ 3 + 4845 * x ^ 4 + 15504 * x ^ 5 +
            38760 * x ^ 6 + 77520 * x ^ 7 + 125970 * x ^ 8 + 167960 * x ^ 9 +
            184756 * x ^ 10 + 167960 * x ^ 11 + 125970 * x ^ 12 + 77520 * x ^ 13 +
            38760 * x ^ 14 + 15504 * x ^ 15 + 4845 * x ^ 16 + 1140 * x ^ 17 +
            190 * x ^ 18 := by ring
      have hpos : 0 ≤ (x + 1) ^ 20 - x ^ 20 - 20 * x ^ 19 := by rw [hid]; positivity
      linarith
    have hmul : 0 ≤ (x + 1) * ((x + 1) ^ 20 - x ^ 20) - 20 * x ^ 20 := by
      have h1 : (x + 1) * (20 * x ^ 19) ≤ (x + 1) * ((x + 1) ^ 20 - x ^ 20) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : 20 * x ^ 20 ≤ (x + 1) * (20 * x ^ 19) := by
        have : 0 ≤ 20 * x ^ 19 := by positivity
        nlinarith
      linarith
    have hprod : 0 ≤ 20 * (x + 1) ^ 20 * ((x + 1) * ((x + 1) ^ 20 - x ^ 20) - 20 * x ^ 20) :=
      mul_nonneg (by positivity) hmul
    linarith [show (1 * (20 * (x + 1) ^ 20) - 20 * x ^ 20 * 1) * (x + 1) ^ 21 -
        1 * (20 * x ^ 20 * (20 * (x + 1) ^ 20)) =
        20 * (x + 1) ^ 20 * ((x + 1) * ((x + 1) ^ 20 - x ^ 20) - 20 * x ^ 20) by ring]
  calc
    ∑ m ∈ Finset.range K, (1 : ℝ) / ((m + N + 1 : ℕ) : ℝ) ^ 21
        ≤ ∑ m ∈ Finset.range K, (u m - u (m + 1)) := Finset.sum_le_sum hstep
    _ = u 0 - u K := Finset.sum_range_sub' u K
    _ ≤ 1 / (20 * (N : ℝ) ^ 20) := by
      have huK : 0 ≤ u K := by dsimp [u]; positivity
      have hu0 : u 0 = 1 / (20 * (N : ℝ) ^ 20) := by dsimp [u]; simp
      linarith

/-- Telescoping bound $\sum_{m=0}^\infty (m + N + 1)^{-21} \le N^{-20}$ for all $N \ge 1$. -/
theorem tsum_inv_pow_twentyOne_le {N : ℕ} (hN : 1 ≤ N) :
    (∑' m : ℕ, (1 : ℝ) / ((m + N + 1 : ℕ) : ℝ) ^ 21) ≤ 1 / (N : ℝ) ^ 20 := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  refine (tsum_inv_pow_twentyOne_le_tight hN).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [show (0 : ℝ) ≤ 19 * (N : ℝ) ^ 20 by positivity]

private lemma tsum_neg_emDefect_pos (N : ℕ) :
    0 < ∑' m : ℕ, -emDefect (m + N + 1) := by
  have hsum : Summable (fun m : ℕ ↦ -emDefect (m + N + 1)) := (summable_emDefect N).neg
  have h0 : 0 < -emDefect ((0 : ℕ) + N + 1) := by
    have hm1 : (1 : ℝ) ≤ ((0 : ℕ) : ℝ) + (N : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) N]
    linarith [emDefect_neg hm1]
  refine h0.trans_le <| hsum.le_tsum 0 fun m _ ↦ ?_
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + (N : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) N]
  linarith [emDefect_neg hm1]

private lemma zeta3Tail_eq_emAntidiff_add_tsum_neg (N : ℕ) :
    zeta3Tail N = emAntidiff (N + 1) + ∑' m : ℕ, -emDefect (m + N + 1) := by
  rw [zeta3Tail_eq_emAntidiff_sub_tsum, tsum_neg]
  ring

/-- Sharp two-sided rational enclosure $\varphi(N + 1) < R_N \le \varphi(N + 1) + 523 / N^{20}$
valid for all $N \ge 1$. -/
theorem zeta3Tail_enclosure_tight {N : ℕ} (hN : 1 ≤ N) :
    emAntidiff (N + 1) < zeta3Tail N ∧
      zeta3Tail N ≤ emAntidiff (N + 1) + 523 / (N : ℝ) ^ 20 := by
  rw [zeta3Tail_eq_emAntidiff_add_tsum_neg]
  refine ⟨by linarith [tsum_neg_emDefect_pos N], ?_⟩
  have hp : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m + N + 1 : ℕ) : ℝ) ^ 21) := by
    have h0 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 21) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    exact ((summable_nat_add_iff (N + 1)).mpr h0).congr fun m ↦ by rw [Nat.add_assoc]
  have hle : (∑' m : ℕ, -emDefect (m + N + 1)) ≤
      ∑' m : ℕ, (10445 : ℝ) * ((1 : ℝ) / ((m + N + 1 : ℕ) : ℝ) ^ 21) := by
    refine (summable_emDefect N).neg.tsum_le_tsum (fun m ↦ ?_) (hp.mul_left 10445)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + (N : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) N]
    have hcast : ((m + N + 1 : ℕ) : ℝ) = (m : ℝ) + (N : ℝ) + 1 := by push_cast; ring
    rw [mul_one_div, hcast]
    exact (le_abs_self _).trans (by simpa [abs_neg] using abs_emDefect_le_tight hm1)
  rw [tsum_mul_left] at hle
  have hbound : (10445 : ℝ) * (∑' m : ℕ, (1 : ℝ) / ((m + N + 1 : ℕ) : ℝ) ^ 21) ≤
      523 / (N : ℝ) ^ 20 := by
    have ht := tsum_inv_pow_twentyOne_le_tight hN
    have hN0 : (0 : ℝ) < (N : ℝ) ^ 20 := by
      have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      positivity
    calc
      (10445 : ℝ) * (∑' m : ℕ, (1 : ℝ) / ((m + N + 1 : ℕ) : ℝ) ^ 21)
          ≤ 10445 * (1 / (20 * (N : ℝ) ^ 20)) := by gcongr
      _ = (10445 / 20) / (N : ℝ) ^ 20 := by ring
      _ ≤ 523 / (N : ℝ) ^ 20 := by gcongr; norm_num
  linarith

/-- Two-sided rational enclosure $\varphi(N + 1) < R_N \le \varphi(N + 1) + 13858000 / N^{20}$
for all $N \ge 3$. -/
theorem zeta3Tail_enclosure {N : ℕ} (hN : 3 ≤ N) :
    emAntidiff (N + 1) < zeta3Tail N ∧
      zeta3Tail N ≤ emAntidiff (N + 1) + 13858000 / (N : ℝ) ^ 20 := by
  have hN1 : 1 ≤ N := by omega
  rw [zeta3Tail_eq_emAntidiff_add_tsum_neg]
  refine ⟨by linarith [tsum_neg_emDefect_pos N], ?_⟩
  have hp : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m + N + 1 : ℕ) : ℝ) ^ 21) := by
    have h0 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 21) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    exact ((summable_nat_add_iff (N + 1)).mpr h0).congr fun m ↦ by rw [Nat.add_assoc]
  have hle : (∑' m : ℕ, -emDefect (m + N + 1)) ≤
      ∑' m : ℕ, (13858000 : ℝ) * ((1 : ℝ) / ((m + N + 1 : ℕ) : ℝ) ^ 21) := by
    refine (summable_emDefect N).neg.tsum_le_tsum (fun m ↦ ?_) (hp.mul_left 13858000)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + (N : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) N]
    have hcast : ((m + N + 1 : ℕ) : ℝ) = (m : ℝ) + (N : ℝ) + 1 := by push_cast; ring
    rw [mul_one_div, hcast]
    exact (le_abs_self _).trans (by simpa [abs_neg] using abs_emDefect_le hm1)
  rw [tsum_mul_left] at hle
  have ht := tsum_inv_pow_twentyOne_le hN1
  have hmul : (13858000 : ℝ) * (∑' m : ℕ, (1 : ℝ) / ((m + N + 1 : ℕ) : ℝ) ^ 21) ≤
      13858000 * (1 / (N : ℝ) ^ 20) := by gcongr
  linarith [show (13858000 : ℝ) * (1 / (N : ℝ) ^ 20) = 13858000 / (N : ℝ) ^ 20 by ring]

private lemma zeta3Tail_le_emAntidiff_add_succ_bound (N : ℕ) :
    zeta3Tail N ≤
      emAntidiff (N + 1) + 10445 / ((N : ℝ) + 1) ^ 21 + 523 / ((N : ℝ) + 1) ^ 20 := by
  rw [zeta3Tail_eq_emAntidiff_add_tsum_neg]
  have hsum : Summable (fun m : ℕ ↦ -emDefect (m + N + 1)) := (summable_emDefect N).neg
  rw [hsum.tsum_eq_zero_add]
  have h0 : -emDefect ((0 : ℕ) + N + 1) ≤ 10445 / ((N : ℝ) + 1) ^ 21 := by
    have hm1 : (1 : ℝ) ≤ ((0 : ℕ) : ℝ) + (N : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) N]
    have habs := abs_emDefect_le_tight hm1
    have hsimp : ((0 : ℕ) : ℝ) + (N : ℝ) + 1 = (N : ℝ) + 1 := by simp
    rw [hsimp] at habs ⊢
    exact (le_abs_self _).trans (by simpa [abs_neg] using habs)
  have htail : (∑' b : ℕ, -emDefect (((b + 1 : ℕ) : ℝ) + (N : ℝ) + 1)) ≤
      523 / ((N : ℝ) + 1) ^ 20 := by
    have henc := (zeta3Tail_enclosure_tight (N := N + 1) (by omega)).2
    rw [zeta3Tail_eq_emAntidiff_add_tsum_neg] at henc
    have heq : (∑' b : ℕ, -emDefect (((b + 1 : ℕ) : ℝ) + (N : ℝ) + 1)) =
        ∑' m : ℕ, -emDefect ((m : ℝ) + ((N : ℝ) + 1) + 1) := by
      refine tsum_congr fun m ↦ ?_
      congr 2; push_cast; ring
    have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    rw [heq]
    rw [hcast] at henc
    linarith
  linarith

private lemma zeta3Tail_gt_trunc10 {N : ℕ} (hN : 2 ≤ N) :
    let j : ℝ := (N : ℝ) + 1
    1 / (2 * j ^ 2) + 1 / (2 * j ^ 3) + 1 / (4 * j ^ 4) - 1 / (12 * j ^ 6) +
        1 / (12 * j ^ 8) - 3 / (20 * j ^ 10) < zeta3Tail N := by
  intro j
  have hj : 3 ≤ j := by
    dsimp [j]
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  exact (emAntidiff_gt_trunc10 hj).trans (zeta3Tail_enclosure_tight (by omega)).1

private lemma zeta3Tail_lt_trunc8 {N : ℕ} (hN : 2 ≤ N) :
    let j : ℝ := (N : ℝ) + 1
    zeta3Tail N <
      1 / (2 * j ^ 2) + 1 / (2 * j ^ 3) + 1 / (4 * j ^ 4) - 1 / (12 * j ^ 6) +
        1 / (12 * j ^ 8) := by
  intro j
  have hj : 3 ≤ j := by
    dsimp [j]
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hj0 : (0 : ℝ) < j := by linarith
  let t : ℝ := j - 3
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hstep := zeta3Tail_le_emAntidiff_add_succ_bound N
  have hdiff : (1 / (2 * j ^ 2) + 1 / (2 * j ^ 3) + 1 / (4 * j ^ 4) - 1 / (12 * j ^ 6) +
      1 / (12 * j ^ 8)) - (emAntidiff j + 10445 / j ^ 21 + 523 / j ^ 20) =
      (3971661 + 33089133 * t + 57185289 * t ^ 2 + 59138849 * t ^ 3 + 40707450 * t ^ 4 +
        19559148 * t ^ 5 + 6690369 * t ^ 6 + 1627981 * t ^ 7 + 275940 * t ^ 8 +
        31010 * t ^ 9 + 2079 * t ^ 10 + 63 * t ^ 11) / (420 * j ^ 21) := by
    have hj_eq : j = 3 + t := by dsimp [t]; ring
    unfold emAntidiff; field_simp [hj0.ne']; rw [hj_eq]; ring
  have hpos : 0 < (3971661 + 33089133 * t + 57185289 * t ^ 2 + 59138849 * t ^ 3 +
      40707450 * t ^ 4 + 19559148 * t ^ 5 + 6690369 * t ^ 6 + 1627981 * t ^ 7 +
      275940 * t ^ 8 + 31010 * t ^ 9 + 2079 * t ^ 10 + 63 * t ^ 11) / (420 * j ^ 21) := by
    positivity
  linarith

private lemma zeta3Tail_three_bounds :
    839277 / 20971520 < zeta3Tail 3 ∧ zeta3Tail 3 < 10491 / 262144 := by
  have hlo := zeta3Tail_gt_trunc10 (N := 3) (by omega)
  have hhi := zeta3Tail_lt_trunc8 (N := 3) (by omega)
  dsimp at hlo hhi
  constructor <;> linarith [show (1 : ℝ) / (2 * ((3 : ℝ) + 1) ^ 2) +
      1 / (2 * ((3 : ℝ) + 1) ^ 3) + 1 / (4 * ((3 : ℝ) + 1) ^ 4) -
      1 / (12 * ((3 : ℝ) + 1) ^ 6) + 1 / (12 * ((3 : ℝ) + 1) ^ 8) -
      3 / (20 * ((3 : ℝ) + 1) ^ 10) = 839277 / 20971520 by norm_num,
    show (1 : ℝ) / (2 * ((3 : ℝ) + 1) ^ 2) +
      1 / (2 * ((3 : ℝ) + 1) ^ 3) + 1 / (4 * ((3 : ℝ) + 1) ^ 4) -
      1 / (12 * ((3 : ℝ) + 1) ^ 6) + 1 / (12 * ((3 : ℝ) + 1) ^ 8) =
      10491 / 262144 by norm_num]

/-! ### General-$N$ asymptotics for $g(N) = \sqrt{R_N / 2}$ and $f(1 / N) = 1 / \sqrt{2 R_N}$ -/

/-- The scaled square-root tail $g(N) = \sqrt{R_N / 2}$. -/
noncomputable def halfTailSqrt (N : ℕ) : ℝ := Real.sqrt (zeta3Tail N / 2)

/-- Definitional unfolding of `halfTailSqrt`. -/
theorem halfTailSqrt_def (N : ℕ) : halfTailSqrt N = Real.sqrt (zeta3Tail N / 2) := by rfl

/-- For every $N \in \mathbb{N}$, $g(N) = \sqrt{R_N / 2} > 0$. -/
theorem halfTailSqrt_pos (N : ℕ) : 0 < halfTailSqrt N :=
  Real.sqrt_pos.mpr (half_pos (zeta3Tail_pos N))

/-- For every $N \in \mathbb{N}$ (including $N = 0$), $g(N) = \sqrt{R_N / 2} < 1$. -/
theorem halfTailSqrt_lt_one (N : ℕ) : halfTailSqrt N < 1 := by
  unfold halfTailSqrt
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (half_pos (zeta3Tail_pos N)).le (by linarith [zeta3Tail_lt_two N])

/-- The rational-series reciprocal quantity $f(1 / N) = 1 / \sqrt{2 R_N}$. -/
noncomputable def invSqrtTwoTail (N : ℕ) : ℝ := 1 / Real.sqrt (2 * zeta3Tail N)

/-- Definitional unfolding of `invSqrtTwoTail`. -/
theorem invSqrtTwoTail_def (N : ℕ) : invSqrtTwoTail N = 1 / Real.sqrt (2 * zeta3Tail N) := by rfl

/-- Positivity of $f(1 / N) = 1 / \sqrt{2 R_N}$. -/
theorem invSqrtTwoTail_pos (N : ℕ) : 0 < invSqrtTwoTail N := by
  unfold invSqrtTwoTail
  have h : 0 < Real.sqrt (2 * zeta3Tail N) :=
    Real.sqrt_pos.mpr (mul_pos zero_lt_two (zeta3Tail_pos N))
  positivity

/-- Exact factorization $1 / \sqrt{R_N} = \sqrt{2}\,f(1 / N)$ isolating the irrational factor
$\sqrt{2}$. -/
theorem inv_sqrt_zeta3Tail_eq_sqrt_two_mul (N : ℕ) :
    1 / Real.sqrt (zeta3Tail N) = Real.sqrt 2 * invSqrtTwoTail N := by
  unfold invSqrtTwoTail
  have hpos : 0 < zeta3Tail N := zeta3Tail_pos N
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsR : Real.sqrt (zeta3Tail N) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp

/-- Exact relation $1 / g(N) = 2\,f(1 / N)$ between `halfTailSqrt` and `invSqrtTwoTail`. -/
theorem inv_halfTailSqrt_eq_two_mul (N : ℕ) :
    1 / halfTailSqrt N = 2 * invSqrtTwoTail N := by
  unfold halfTailSqrt invSqrtTwoTail
  have hpos : 0 < zeta3Tail N := zeta3Tail_pos N
  rw [Real.sqrt_div (le_of_lt hpos), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsR : Real.sqrt (zeta3Tail N) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
  field_simp
  linarith [congrArg (· * Real.sqrt (zeta3Tail N)) hsq]

private lemma lt_one_div_sqrt_of_mul_sq_lt {a r : ℝ} (hr : 0 < r) (h : r * a ^ 2 < 1) :
    a < 1 / Real.sqrt r := by
  have hinv : 0 < 1 / Real.sqrt r := by
    have : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
    positivity
  rcases le_or_gt a 0 with ha | ha
  · exact ha.trans_lt hinv
  · refine lt_of_pow_lt_pow_left₀ 2 hinv.le ?_
    rw [div_pow, one_pow, Real.sq_sqrt hr.le, lt_div_iff₀ hr]
    linarith

private lemma one_div_sqrt_lt_of_one_lt_mul_sq {b r : ℝ} (hr : 0 < r) (hb : 0 ≤ b)
    (h : 1 < r * b ^ 2) :
    1 / Real.sqrt r < b := by
  refine lt_of_pow_lt_pow_left₀ 2 hb ?_
  rw [div_pow, one_pow, Real.sq_sqrt hr.le, div_lt_iff₀ hr]
  linarith

private lemma two_mul_invSqrtTwoTail_bounds_of_two_le {N : ℕ} (hN : 2 ≤ N) :
    let w : ℝ := 2 * (N : ℝ) + 1
    w + 1 / (2 * w) - 19 / (24 * w ^ 3) < 2 * invSqrtTwoTail N ∧
      2 * invSqrtTwoTail N < w + 1 / (2 * w) - 19 / (24 * w ^ 3) + 4 / w ^ 5 := by
  intro w
  rw [← inv_halfTailSqrt_eq_two_mul, halfTailSqrt_def]
  have hr : 0 < zeta3Tail N / 2 := half_pos (zeta3Tail_pos N)
  let j : ℝ := (N : ℝ) + 1
  let t : ℝ := (N : ℝ) - 2
  have ht : 0 ≤ t := by
    dsimp [t]
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hj0 : (0 : ℝ) < j := by dsimp [j]; positivity
  have hw0 : (0 : ℝ) < w := by dsimp [w]; positivity
  constructor
  · refine lt_one_div_sqrt_of_mul_sq_lt hr ?_
    have hhi : zeta3Tail N <
        1 / (2 * j ^ 2) + 1 / (2 * j ^ 3) + 1 / (4 * j ^ 4) - 1 / (12 * j ^ 6) +
          1 / (12 * j ^ 8) := zeta3Tail_lt_trunc8 hN
    set L : ℝ := w + 1 / (2 * w) - 19 / (24 * w ^ 3)
    have hcert : 1 - ((1 / (2 * j ^ 2) + 1 / (2 * j ^ 3) + 1 / (4 * j ^ 4) -
        1 / (12 * j ^ 6) + 1 / (12 * j ^ 8)) / 2) * L ^ 2 =
        (477133613 + 1366971384 * t + 1704726097 * t ^ 2 + 1207538808 * t ^ 3 +
          530732217 * t ^ 4 + 147963438 * t ^ 5 + 25495002 * t ^ 6 + 2474496 * t ^ 7 +
          103104 * t ^ 8) / (2 * 12 * j ^ 8 * (24 * w ^ 3) ^ 2) := by
      have hj_eq : j = 3 + t := by dsimp [j, t]; ring
      have hw_eq : w = 5 + 2 * t := by dsimp [w, t]; ring
      dsimp [L]; field_simp [hj0.ne', hw0.ne']; rw [hj_eq, hw_eq]; ring
    have hcert_pos : 0 < (477133613 + 1366971384 * t + 1704726097 * t ^ 2 +
        1207538808 * t ^ 3 + 530732217 * t ^ 4 + 147963438 * t ^ 5 + 25495002 * t ^ 6 +
        2474496 * t ^ 7 + 103104 * t ^ 8) / (2 * 12 * j ^ 8 * (24 * w ^ 3) ^ 2) := by positivity
    have hmul : (zeta3Tail N / 2) * L ^ 2 ≤
        ((1 / (2 * j ^ 2) + 1 / (2 * j ^ 3) + 1 / (4 * j ^ 4) - 1 / (12 * j ^ 6) +
          1 / (12 * j ^ 8)) / 2) * L ^ 2 := by gcongr
    linarith
  · set U : ℝ := w + 1 / (2 * w) - 19 / (24 * w ^ 3) + 4 / w ^ 5
    have hU_pos : 0 ≤ U := by
      have hw5 : (5 : ℝ) ≤ w := by dsimp [w, t] at *; linarith
      have h19 : 19 / (24 * w ^ 3) ≤ 1 / (2 * w) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 ≤ w * (24 * (w - 5) ^ 2 + 240 * (w - 5) + 562) :=
          mul_nonneg hw0.le (by positivity)
        linarith [show 1 * (24 * w ^ 3) - 19 * (2 * w) =
          w * (24 * (w - 5) ^ 2 + 240 * (w - 5) + 562) by ring]
      dsimp [U]
      have : 0 ≤ 4 / w ^ 5 := by positivity
      linarith
    refine one_div_sqrt_lt_of_one_lt_mul_sq hr hU_pos ?_
    have hlo : 1 / (2 * j ^ 2) + 1 / (2 * j ^ 3) + 1 / (4 * j ^ 4) - 1 / (12 * j ^ 6) +
        1 / (12 * j ^ 8) - 3 / (20 * j ^ 10) < zeta3Tail N := zeta3Tail_gt_trunc10 hN
    have hcert : ((1 / (2 * j ^ 2) + 1 / (2 * j ^ 3) + 1 / (4 * j ^ 4) -
        1 / (12 * j ^ 6) + 1 / (12 * j ^ 8) - 3 / (20 * j ^ 10)) / 2) * U ^ 2 - 1 =
        (5294307744846 + 23953938082770 * t + 49927959369458 * t ^ 2 +
          63523339393970 * t ^ 3 + 55108272605590 * t ^ 4 + 34491313703460 * t ^ 5 +
          16073447881133 * t ^ 6 + 5675058943030 * t ^ 7 + 1530023291302 * t ^ 8 +
          314957887200 * t ^ 9 + 49069318944 * t ^ 10 + 5660652960 * t ^ 11 +
          461424096 * t ^ 12 + 23961600 * t ^ 13 + 599040 * t ^ 14) /
          (2 * 60 * j ^ 10 * (24 * w ^ 5) ^ 2) := by
      have hj_eq : j = 3 + t := by dsimp [j, t]; ring
      have hw_eq : w = 5 + 2 * t := by dsimp [w, t]; ring
      dsimp [U]; field_simp [hj0.ne', hw0.ne']; rw [hj_eq, hw_eq]; ring
    have hcert_pos : 0 < (5294307744846 + 23953938082770 * t + 49927959369458 * t ^ 2 +
        63523339393970 * t ^ 3 + 55108272605590 * t ^ 4 + 34491313703460 * t ^ 5 +
        16073447881133 * t ^ 6 + 5675058943030 * t ^ 7 + 1530023291302 * t ^ 8 +
        314957887200 * t ^ 9 + 49069318944 * t ^ 10 + 5660652960 * t ^ 11 +
        461424096 * t ^ 12 + 23961600 * t ^ 13 + 599040 * t ^ 14) /
        (2 * 60 * j ^ 10 * (24 * w ^ 5) ^ 2) := by positivity
    have hmul : ((1 / (2 * j ^ 2) + 1 / (2 * j ^ 3) + 1 / (4 * j ^ 4) - 1 / (12 * j ^ 6) +
        1 / (12 * j ^ 8) - 3 / (20 * j ^ 10)) / 2) * U ^ 2 ≤
        (zeta3Tail N / 2) * U ^ 2 := by gcongr
    linarith

/-- Sharp two-sided expansion of $1 / g(N) = 2\,f(1 / N)$ in $w = 2 N + 1$ for all $N \ge 3$:
$w + \frac{1}{2 w} - \frac{19}{24 w^3} < 2\,f(1 / N) < w + \frac{1}{2 w} - \frac{19}{24 w^3} +
\frac{4}{w^5}$. -/
theorem two_mul_invSqrtTwoTail_bounds {N : ℕ} (hN : 3 ≤ N) :
    let w : ℝ := 2 * N + 1
    w + 1 / (2 * w) - 19 / (24 * w ^ 3) < 2 * invSqrtTwoTail N ∧
      2 * invSqrtTwoTail N < w + 1 / (2 * w) - 19 / (24 * w ^ 3) + 4 / w ^ 5 :=
  two_mul_invSqrtTwoTail_bounds_of_two_le (by omega)

/-- For every $N \in \mathbb{N}$, the integer part $\lfloor g(N) \rfloor$ vanishes. -/
theorem floor_halfTailSqrt (N : ℕ) : ⌊halfTailSqrt N⌋ = 0 :=
  Int.floor_eq_iff.mpr ⟨by simp [(halfTailSqrt_pos N).le], by simpa using halfTailSqrt_lt_one N⟩

private lemma sub_nineteen_div_twentyFour_pos {w : ℝ} (hw : 7 ≤ w) :
    0 < 1 / (2 * w) - 19 / (24 * w ^ 3) := by
  have hw0 : 0 < w := by linarith
  have ht : 0 ≤ w - 7 := by linarith
  rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hpos : 0 < w * (24 * (w - 7) ^ 2 + 336 * (w - 7) + 1138) := by positivity
  linarith [show 1 * (24 * w ^ 3) - 19 * (2 * w) =
    w * (24 * (w - 7) ^ 2 + 336 * (w - 7) + 1138) by ring]

/-- For every $N \ge 3$, the first partial quotient $\lfloor 1 / g(N) \rfloor$ equals $2 N + 1$. -/
theorem floor_inv_halfTailSqrt {N : ℕ} (hN : 3 ≤ N) :
    ⌊1 / halfTailSqrt N⌋ = (2 * N + 1 : ℤ) := by
  have hb := two_mul_invSqrtTwoTail_bounds hN
  dsimp at hb
  rw [inv_halfTailSqrt_eq_two_mul, Int.floor_eq_iff]
  set w : ℝ := 2 * (N : ℝ) + 1
  have hw7 : (7 : ℝ) ≤ w := by
    dsimp [w]
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hcast : ((2 * N + 1 : ℤ) : ℝ) = w := by dsimp [w]; push_cast; ring
  rw [hcast]
  refine ⟨by linarith [hb.1, sub_nineteen_div_twentyFour_pos hw7], ?_⟩
  have h1 : 1 / (2 * w) ≤ 1 / 14 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have h2 : 0 ≤ 19 / (24 * w ^ 3) := by positivity
  have h3 : 4 / w ^ 5 ≤ 4 / 7 ^ 5 := by gcongr
  linarith [hb.2]

/-- For every $N \ge 3$, the second partial quotient
$\lfloor 1 / (1 / g(N) - (2 N + 1)) \rfloor$ of $g(N) = \sqrt{R_N / 2}$ equals $4 N + 2$. -/
theorem floor_inv_sub_inv_halfTailSqrt {N : ℕ} (hN : 3 ≤ N) :
    ⌊1 / (1 / halfTailSqrt N - (2 * (N : ℝ) + 1))⌋ = (4 * N + 2 : ℤ) := by
  have hb := two_mul_invSqrtTwoTail_bounds hN
  dsimp at hb
  rw [inv_halfTailSqrt_eq_two_mul, Int.floor_eq_iff]
  set w : ℝ := 2 * (N : ℝ) + 1
  have hw7 : (7 : ℝ) ≤ w := by
    dsimp [w]
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hw0 : (0 : ℝ) < w := by linarith
  set d : ℝ := 2 * invSqrtTwoTail N - w
  have hd_lo : 1 / (2 * w) - 19 / (24 * w ^ 3) < d := by dsimp [d]; linarith [hb.1]
  have hd_hi : d < 1 / (2 * w) - 19 / (24 * w ^ 3) + 4 / w ^ 5 := by dsimp [d]; linarith [hb.2]
  have hd_pos : 0 < d := (sub_nineteen_div_twentyFour_pos hw7).trans hd_lo
  have hcast : ((4 * N + 2 : ℤ) : ℝ) = 2 * w := by dsimp [w]; push_cast; ring
  rw [hcast]
  constructor
  · rw [le_div_iff₀ hd_pos]
    have hid : 1 - 2 * w * (1 / (2 * w) - 19 / (24 * w ^ 3) + 4 / w ^ 5) =
        (19 * (w - 7) ^ 2 + 266 * (w - 7) + 835) / (12 * w ^ 4) := by
      field_simp [hw0.ne']; ring
    have ht : 0 ≤ w - 7 := by linarith
    have hpos : 0 < (19 * (w - 7) ^ 2 + 266 * (w - 7) + 835) / (12 * w ^ 4) := by positivity
    linarith [mul_lt_mul_of_pos_left hd_hi (by positivity : 0 < 2 * w)]
  · rw [div_lt_iff₀ hd_pos]
    let t : ℝ := w - 7
    have ht : 0 ≤ t := by dsimp [t]; linarith
    have hid : (2 * w + 1) * (1 / (2 * w) - 19 / (24 * w ^ 3)) - 1 =
        (12 * t ^ 2 + 130 * t + 303) / (24 * w ^ 3) := by
      have hw_eq : w = 7 + t := by dsimp [t]; ring
      field_simp [hw0.ne']; rw [hw_eq]; ring
    have hpos : 0 < (12 * t ^ 2 + 130 * t + 303) / (24 * w ^ 3) := by positivity
    linarith [mul_lt_mul_of_pos_left hd_lo (by positivity : 0 < 2 * w + 1)]

/-- Rational series approximation
$\bigl|f(1 / N) - (N + \tfrac{1}{2} + \tfrac{1}{8 N} - \tfrac{1}{16 N^2})\bigr| \le N^{-3}$
valid for every $N \ge 1$. -/
theorem invSqrtTwoTail_series_approx {N : ℕ} (hN : 1 ≤ N) :
    |invSqrtTwoTail N - ((N : ℝ) + 1 / 2 + 1 / (8 * (N : ℝ)) - 1 / (16 * (N : ℝ) ^ 2))| ≤
      1 / (N : ℝ) ^ 3 := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · rw [abs_le]
    have h3 := zeta3Tail_three_bounds
    have h1_eq : zeta3Tail 1 = 1 / 8 + (1 / 27 + zeta3Tail 3) := by
      rw [zeta3Tail_succ 1, zeta3Tail_succ 2]; norm_num
    have hr_pos : 0 < 2 * zeta3Tail 1 := mul_pos zero_lt_two (zeta3Tail_pos 1)
    have hlo : (9 : ℝ) / 16 < invSqrtTwoTail 1 := by
      rw [invSqrtTwoTail_def]
      exact lt_one_div_sqrt_of_mul_sq_lt hr_pos (by linarith [h3.2])
    have hhi : invSqrtTwoTail 1 < (41 : ℝ) / 16 := by
      rw [invSqrtTwoTail_def]
      exact one_div_sqrt_lt_of_one_lt_mul_sq hr_pos (by norm_num) (by linarith [h3.1])
    norm_num at hlo hhi ⊢
    constructor <;> linarith
  · have hb := two_mul_invSqrtTwoTail_bounds_of_two_le hN2
    dsimp at hb
    set x : ℝ := (N : ℝ)
    set w : ℝ := 2 * x + 1
    have hx0 : (0 : ℝ) < x := by dsimp [x]; exact_mod_cast hN
    have hw0 : (0 : ℝ) < w := by dsimp [w]; positivity
    rw [abs_le]
    constructor
    · have hcert : (w + 1 / (2 * w) - 19 / (24 * w ^ 3)) / 2 -
          (x + 1 / 2 + 1 / (8 * x) - 1 / (16 * x ^ 2) - 1 / x ^ 3) =
          (48 + 291 * x + 588 * x ^ 2 + 377 * x ^ 3) / (48 * w ^ 3 * x ^ 3) := by
        dsimp [w]; field_simp [hx0.ne', hw0.ne']; ring
      have hpos : 0 < (48 + 291 * x + 588 * x ^ 2 + 377 * x ^ 3) / (48 * w ^ 3 * x ^ 3) := by
        positivity
      linarith [hb.1]
    · have hcert : (x + 1 / 2 + 1 / (8 * x) - 1 / (16 * x ^ 2) + 1 / x ^ 3) -
          (w + 1 / (2 * w) - 19 / (24 * w ^ 3) + 4 / w ^ 5) / 2 =
          (48 + 477 * x + 1896 * x ^ 2 + 3691 * x ^ 3 + 3820 * x ^ 4 + 1564 * x ^ 5) /
            (48 * w ^ 5 * x ^ 3) := by
        dsimp [w]; field_simp [hx0.ne', hw0.ne']; ring
      have hpos : 0 < (48 + 477 * x + 1896 * x ^ 2 + 3691 * x ^ 3 + 3820 * x ^ 4 +
          1564 * x ^ 5) / (48 * w ^ 5 * x ^ 3) := by positivity
      linarith [hb.2]

/-! ### Laurent expansions at Pell indices -/

/-- The degree-$14$ Laurent expansion of the tail $R_{N_k}$ in $M_k = P_{2k+1}$:
$\frac{1}{M^2} + \frac{1}{3 M^6} - \frac{2}{3 M^8} + \frac{43}{15 M^{10}} -
\frac{52}{3 M^{12}} + \frac{5101}{35 M^{14}}$. -/
noncomputable def pellTailApprox (M : ℝ) : ℝ :=
  1 / M ^ 2 + 1 / (3 * M ^ 6) - 2 / (3 * M ^ 8) + 43 / (15 * M ^ 10) -
    52 / (3 * M ^ 12) + 5101 / (35 * M ^ 14)

/-- Definitional unfolding of `pellTailApprox`. -/
theorem pellTailApprox_def (M : ℝ) :
    pellTailApprox M =
      1 / M ^ 2 + 1 / (3 * M ^ 6) - 2 / (3 * M ^ 8) + 43 / (15 * M ^ 10) -
        52 / (3 * M ^ 12) + 5101 / (35 * M ^ 14) := by rfl

/-- The degree-$11$ Laurent expansion of $1 / \sqrt{R_{N_k}}$ in $M_k = P_{2k+1}$:
$M - \frac{1}{6 M^3} + \frac{1}{3 M^5} - \frac{167}{120 M^7} + \frac{17}{2 M^9} -
\frac{217727}{3024 M^{11}}$. -/
noncomputable def pellInvSqrtApprox (M : ℝ) : ℝ :=
  M - 1 / (6 * M ^ 3) + 1 / (3 * M ^ 5) - 167 / (120 * M ^ 7) +
    17 / (2 * M ^ 9) - 217727 / (3024 * M ^ 11)

/-- Definitional unfolding of `pellInvSqrtApprox`. -/
theorem pellInvSqrtApprox_def (M : ℝ) :
    pellInvSqrtApprox M =
      M - 1 / (6 * M ^ 3) + 1 / (3 * M ^ 5) - 167 / (120 * M ^ 7) +
        17 / (2 * M ^ 9) - 217727 / (3024 * M ^ 11) := by rfl

end Papers.arxiv_2607_04077
