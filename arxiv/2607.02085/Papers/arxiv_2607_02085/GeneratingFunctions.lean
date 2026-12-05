module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Chen, Wenxiang Zhu, "A Snail Race
   Problem", arXiv:2607.02085, https://arxiv.org/abs/2607.02085. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_02085/README.md.
-/

public import Papers.arxiv_2607_02085.FormalEGF
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic
public import TauCeti.RingTheory.PowerSeries.Radius

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Analytic Exponential Generating Functions on $\mathbb{R}$ (Section 3)

Analytic formalization of Theorem 7 (`\label{generating-function}`, `\eqref{gfm0}`, `\eqref{gfm1}`,
`\eqref{gfm}`) from Section 3 of Yu Chen and Wenxiang Zhu, *A Snail Race Problem*
(`arXiv:2607.02085`), establishing absolute convergence on $\sum_{i=1}^{m-1} |x|^i / i! < 1$,
`HasFPowerSeriesOnBall` on $(-\log 2, \log 2)$, `iteratedDeriv n g_{m,k} 0 = r_m(n, k)`, and the
`PowerSeries.radius` / `PowerSeries.OnOpenDisc` bridge for `snailRaceEGF ℝ m k`.

See `Papers.arxiv_2607_02085.FormalEGF` for the formal power series formulation in `R⟦X⟧`, and
`Papers.arxiv_2607_02085.GeneratingFunctionsExamples` for Remark 8 and Example 9 ($m = 3$).

## Main declarations

- `Papers.arxiv_2607_02085.expTaylorPoly`, `Papers.arxiv_2607_02085.snailRaceEGFFun`:
  analytic Taylor polynomial $T_d(x) = (\mathrm{expTaylor}\ \mathbb{R}\ d)(x)$ and generating
  function $g_{m,k}(x)$ on $\mathbb{R}$.
- `Papers.arxiv_2607_02085.hasSum_exp_real`, `Papers.arxiv_2607_02085.hasSum_exp_tail_real`,
  `Papers.arxiv_2607_02085.two_sub_expTaylorPoly_pos`,
  `Papers.arxiv_2607_02085.abs_sum_taylor_lt_one_of_lt_log_two`: exponential-series tail and
  positivity helpers shared with `GeneratingFunctionsExamples`.
- `Papers.arxiv_2607_02085.summable_norm_snailRaceEGFFun`: absolute summability on
  $\sum_{i=1}^{m-1} |x|^i / i! < 1$.
- `Papers.arxiv_2607_02085.hasSum_snailRaceEGFFun`,
  `Papers.arxiv_2607_02085.snailRaceEGFFun_eq`: Theorem 7,
  analytic `\eqref{gfm}`.
- `Papers.arxiv_2607_02085.hasFPowerSeriesOnBall_snailRaceEGFFun`,
  `Papers.arxiv_2607_02085.hasFPowerSeriesOnBall_snailRaceEGFFun_fun`,
  `Papers.arxiv_2607_02085.iteratedDeriv_snailRaceEGFFun_zero`,
  `Papers.arxiv_2607_02085.iteratedDeriv_snailRaceEGFFun_fun_zero`: power-series expansions and
  $n$-th derivative evaluations at $x = 0$.
- `Papers.arxiv_2607_02085.le_radius_snailRaceEGF`,
  `Papers.arxiv_2607_02085.onOpenDisc_snailRaceEGF`: convergence radius $\ge \log 2$ and
  `PowerSeries.OnOpenDisc` bridge for `snailRaceEGF ℝ m k`.

## Source correspondence

- `SnailRaceProblem_with_author_details.tex` (`arXiv:2607.02085`):
  - EGF definition (`lines 214–217`): `snailRaceEGFFun`.
  - Theorem 7 (`\label{generating-function}`, `lines 219–270`): `summable_norm_snailRaceEGFFun`,
    `hasSum_snailRaceEGFFun`, `snailRaceEGFFun_eq`, `hasFPowerSeriesOnBall_snailRaceEGFFun`,
    `hasFPowerSeriesOnBall_snailRaceEGFFun_fun`, `iteratedDeriv_snailRaceEGFFun_zero`,
    `iteratedDeriv_snailRaceEGFFun_fun_zero`, `le_radius_snailRaceEGF`, `onOpenDisc_snailRaceEGF`.

## Formalization notes

None.
-/

public section

open Finset Filter Topology

namespace Papers.arxiv_2607_02085

/-- The $d$-th order Taylor polynomial $T_d(x) = \sum_{n=0}^d x^n / n!$ of $e^x$ on $\mathbb{R}$. -/
noncomputable abbrev expTaylorPoly (d : ℕ) (x : ℝ) : ℝ :=
  (Polynomial.expTaylor ℝ d).eval x

/-- Closed-form sum expansion of `expTaylorPoly`. -/
theorem expTaylorPoly_def (d : ℕ) (x : ℝ) :
    expTaylorPoly d x = ∑ n ∈ Finset.range (d + 1), x ^ n / (n.factorial : ℝ) := by
  rw [expTaylorPoly, Polynomial.expTaylor_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    one_div, map_inv₀, map_natCast]
  rw [div_eq_mul_inv, mul_comm]

/-- Degree-zero specialization `expTaylorPoly 0 x = 1`. -/
@[simp]
theorem expTaylorPoly_zero (x : ℝ) : expTaylorPoly 0 x = 1 := by
  rw [expTaylorPoly, Polynomial.expTaylor_zero, Polynomial.eval_one]

/-- Analytic exponential generating function $g_{m, k}(x) = \sum_{n=0}^\infty r_m(n,k) x^n / n!$. -/
noncomputable def snailRaceEGFFun (m k : ℕ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, (snailRaceCount m n k : ℝ) * x ^ n / (n.factorial : ℝ)

theorem snailRaceEGFFun_def (m k : ℕ) (x : ℝ) :
    snailRaceEGFFun m k x = ∑' n : ℕ, (snailRaceCount m n k : ℝ) * x ^ n / (n.factorial : ℝ) := by
  rw [snailRaceEGFFun]

private lemma real_choose_div_factorial {n i : ℕ} (hi : i ≤ n) :
    (n.choose i : ℝ) / (n.factorial : ℝ) =
      (i.factorial : ℝ)⁻¹ * ((n - i).factorial : ℝ)⁻¹ := by
  have h1 : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) = (n.factorial : ℝ) :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hi0 : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hni0 : ((n - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hi0, hni0, hn0]
  linarith [h1]

/-- Exponential series `HasSum` on $\mathbb{R}$: $\sum_{n=0}^\infty x^n / n! = e^x$. -/
theorem hasSum_exp_real (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (Real.summable_pow_div_factorial x).hasSum

/-- Tail `HasSum` for the exponential series:
$\sum_{i=m}^\infty x^i / i! = e^x - T_{m-1}(x)$ for $m \ge 1$. -/
theorem hasSum_exp_tail_real {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    HasSum (fun i : ℕ ↦ if m ≤ i then x ^ i / (i.factorial : ℝ) else 0)
      (Real.exp x - expTaylorPoly (m - 1) x) := by
  rcases m with _ | m
  · omega
  · have hsplit : ∀ f : ℕ → ℝ, Summable f →
        HasSum (fun i ↦ if m + 1 ≤ i then f i else 0)
          ((∑' i, f i) - ∑ i ∈ Finset.range (m + 1), f i) := fun f hf ↦ by
      have hfin : HasSum (fun i ↦ if i < m + 1 then f i else 0)
          (∑ i ∈ Finset.range (m + 1), f i) := by
        have hs : (∑ i ∈ Finset.range (m + 1), if i < m + 1 then f i else 0) =
            ∑ i ∈ Finset.range (m + 1), f i :=
          Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_range.mp hi]
        rw [← hs]
        exact hasSum_sum_of_ne_finset_zero fun i hi ↦ by
          rw [Finset.mem_range, not_lt] at hi; simp [not_lt.mpr hi]
      have hsub := hf.hasSum.sub hfin
      refine hsub.congr_fun fun i ↦ ?_
      rcases le_or_gt (m + 1) i with hi | hi
      · simp [hi, not_lt.mpr hi]
      · simp [hi, not_le.mpr hi]
    have hexp := hasSum_exp_real x
    simpa [expTaylorPoly_def, hexp.tsum_eq] using
      hsplit (fun i ↦ x ^ i / (i.factorial : ℝ)) hexp.summable

private lemma expTaylorPoly_sub_one (m : ℕ) (x : ℝ) :
    expTaylorPoly (m - 1) x - 1 = ∑ i ∈ Finset.Icc 1 (m - 1), x ^ i / (i.factorial : ℝ) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [expTaylorPoly_def, Nat.add_sub_cancel]
    have h0 : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [h0, Finset.sum_insert (by simp)]
    simp

private lemma hasSum_poly_sub_one (m : ℕ) (x : ℝ) :
    HasSum (fun i : ℕ ↦ if 1 ≤ i ∧ i ≤ m - 1 then x ^ i / (i.factorial : ℝ) else 0)
      (expTaylorPoly (m - 1) x - 1) := by
  rw [expTaylorPoly_sub_one]
  have heq : ∑ i ∈ Finset.Icc 1 (m - 1), x ^ i / (i.factorial : ℝ) =
      ∑ i ∈ Finset.Icc 1 (m - 1),
        (if 1 ≤ i ∧ i ≤ m - 1 then x ^ i / (i.factorial : ℝ) else 0) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rcases Finset.mem_Icc.mp hi with ⟨h1, h2⟩
      simp only [h1, h2, and_self, ↓reduceIte]
  rw [heq]
  exact hasSum_sum_of_ne_finset_zero fun i hi ↦ by
    rw [Finset.mem_Icc] at hi; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]

private lemma cauchy_poly_sub_one_coeff (m k n : ℕ) (x : ℝ) :
    (∑ i ∈ Finset.range (n + 2),
        (if 1 ≤ i ∧ i ≤ m - 1 then x ^ i / (i.factorial : ℝ) else 0) *
          ((snailRaceCount m (n + 1 - i) k : ℝ) *
            x ^ (n + 1 - i) / ((n + 1 - i).factorial : ℝ))) =
      (∑ i ∈ Finset.Icc 1 (m - 1),
        ((n + 1).choose i * snailRaceCount m (n + 1 - i) k : ℕ) : ℝ) *
        x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hterm : ∀ i ∈ Finset.range (n + 2),
      (if 1 ≤ i ∧ i ≤ m - 1 then x ^ i / (i.factorial : ℝ) else 0) *
        ((snailRaceCount m (n + 1 - i) k : ℝ) *
          x ^ (n + 1 - i) / ((n + 1 - i).factorial : ℝ)) =
      if i ∈ Finset.Icc 1 (m - 1) then
        (((n + 1).choose i * snailRaceCount m (n + 1 - i) k : ℕ) : ℝ) *
          x ^ (n + 1) / ((n + 1).factorial : ℝ)
      else 0 := by
    intro i hi
    have hin : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hmem : i ∈ Finset.Icc 1 (m - 1)
    · rcases Finset.mem_Icc.mp hmem with ⟨h1, h2⟩
      simp only [h1, h2, and_self, ↓reduceIte, Finset.mem_Icc, Nat.cast_mul]
      have hpow : x ^ (n + 1 - i) * x ^ i = x ^ (n + 1) := by
        rw [← pow_add, Nat.sub_add_cancel hin]
      calc
        x ^ i / (i.factorial : ℝ) *
            ((snailRaceCount m (n + 1 - i) k : ℝ) * x ^ (n + 1 - i) / ((n + 1 - i).factorial : ℝ))
            = (snailRaceCount m (n + 1 - i) k : ℝ) * x ^ (n + 1) *
                ((i.factorial : ℝ)⁻¹ * ((n + 1 - i).factorial : ℝ)⁻¹) := by
              rw [← hpow]; ring
        _ = (snailRaceCount m (n + 1 - i) k : ℝ) * x ^ (n + 1) *
              (((n + 1).choose i : ℝ) / ((n + 1).factorial : ℝ)) := by
            rw [real_choose_div_factorial hin]
        _ = ((n + 1).choose i : ℝ) * (snailRaceCount m (n + 1 - i) k : ℝ) * x ^ (n + 1) /
              ((n + 1).factorial : ℝ) := by ring
    · rw [Finset.mem_Icc] at hmem; simp [hmem]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hsub :
      ∑ i ∈ (Finset.range (n + 2)).filter (· ∈ Finset.Icc 1 (m - 1)),
        (((n + 1).choose i * snailRaceCount m (n + 1 - i) k : ℕ) : ℝ) *
          x ^ (n + 1) / ((n + 1).factorial : ℝ) =
      ∑ i ∈ Finset.Icc 1 (m - 1),
        (((n + 1).choose i * snailRaceCount m (n + 1 - i) k : ℕ) : ℝ) *
          x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    refine Finset.sum_subset (fun _ h ↦ (Finset.mem_filter.mp h).2) fun i hi1 hi2 ↦ ?_
    rw [Finset.mem_filter, not_and] at hi2
    have hni : n + 1 < i := by
      by_contra hle
      exact hi2 (Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hle))) hi1
    rw [Nat.choose_eq_zero_of_lt hni]; simp
  rw [hsub]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]

private lemma cauchy_exp_tail_coeff (m k n : ℕ) (x : ℝ) :
    (∑ i ∈ Finset.range (n + 2),
        (if m ≤ i then x ^ i / (i.factorial : ℝ) else 0) *
          ((snailRaceCount m (n + 1 - i) k : ℝ) *
            x ^ (n + 1 - i) / ((n + 1 - i).factorial : ℝ))) =
      (∑ i ∈ Finset.Icc m (n + 1),
        ((n + 1).choose i * snailRaceCount m (n + 1 - i) k : ℕ) : ℝ) *
        x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hterm : ∀ i ∈ Finset.range (n + 2),
      (if m ≤ i then x ^ i / (i.factorial : ℝ) else 0) *
        ((snailRaceCount m (n + 1 - i) k : ℝ) *
          x ^ (n + 1 - i) / ((n + 1 - i).factorial : ℝ)) =
      if i ∈ Finset.Icc m (n + 1) then
        (((n + 1).choose i * snailRaceCount m (n + 1 - i) k : ℕ) : ℝ) *
          x ^ (n + 1) / ((n + 1).factorial : ℝ)
      else 0 := by
    intro i hi
    have hin : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hmem : i ∈ Finset.Icc m (n + 1)
    · rcases Finset.mem_Icc.mp hmem with ⟨h1, h2⟩
      simp only [h1, h2, and_self, ↓reduceIte, Finset.mem_Icc, Nat.cast_mul]
      have hpow : x ^ (n + 1 - i) * x ^ i = x ^ (n + 1) := by
        rw [← pow_add, Nat.sub_add_cancel hin]
      calc
        x ^ i / (i.factorial : ℝ) *
            ((snailRaceCount m (n + 1 - i) k : ℝ) * x ^ (n + 1 - i) / ((n + 1 - i).factorial : ℝ))
            = (snailRaceCount m (n + 1 - i) k : ℝ) * x ^ (n + 1) *
                ((i.factorial : ℝ)⁻¹ * ((n + 1 - i).factorial : ℝ)⁻¹) := by
              rw [← hpow]; ring
        _ = (snailRaceCount m (n + 1 - i) k : ℝ) * x ^ (n + 1) *
              (((n + 1).choose i : ℝ) / ((n + 1).factorial : ℝ)) := by
            rw [real_choose_div_factorial hin]
        _ = ((n + 1).choose i : ℝ) * (snailRaceCount m (n + 1 - i) k : ℝ) * x ^ (n + 1) /
              ((n + 1).factorial : ℝ) := by ring
    · rw [Finset.mem_Icc] at hmem
      have him : ¬ m ≤ i := fun h ↦ hmem ⟨h, hin⟩
      simp [him]
  have hfilt : (Finset.range (n + 2)).filter (· ∈ Finset.Icc m (n + 1)) =
      Finset.Icc m (n + 1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, hfilt]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]

private lemma partialSum_bound_recurrence {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 0 ≤ r)
    (k : ℕ)
    (hg : k = 0 ∨ Summable (fun n ↦ (snailRaceCount m n (k - 1) : ℝ) * r ^ n / (n.factorial : ℝ)))
    (N : ℕ) :
    let P := ∑ i ∈ Finset.Ico 1 m, r ^ i / (i.factorial : ℝ)
    let Q := Real.exp r - expTaylorPoly (m - 1) r
    (1 - P) * (∑ n ∈ Finset.range N, (snailRaceCount m n k : ℝ) * r ^ n / (n.factorial : ℝ)) ≤
      if k = 0 then 1
      else Q * ∑' n, (snailRaceCount m n (k - 1) : ℝ) * r ^ n / (n.factorial : ℝ) := by
  dsimp only
  let a : ℕ → ℕ → ℝ := fun k' n ↦ (snailRaceCount m n k' : ℝ) * r ^ n / (n.factorial : ℝ)
  let P := ∑ i ∈ Finset.Ico 1 m, r ^ i / (i.factorial : ℝ)
  let Q := Real.exp r - expTaylorPoly (m - 1) r
  have ha_nn : ∀ k' n, 0 ≤ a k' n := fun k' n ↦ by positivity
  have hterm1 : ∀ n ∈ Finset.Ico 1 N,
      (∑ i ∈ Finset.Icc 1 (m - 1), (n.choose i : ℝ) * (snailRaceCount m (n - i) k : ℝ)) *
          r ^ n / (n.factorial : ℝ) =
        ∑ i ∈ Finset.Ico 1 m, if i ≤ n then (r ^ i / (i.factorial : ℝ)) * a k (n - i) else 0 := by
    intro n _
    have hIcc : Finset.Icc 1 (m - 1) = Finset.Ico 1 m := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc, Finset.sum_mul, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← div_eq_mul_inv]
    by_cases hin : i ≤ n
    · simp only [hin, ↓reduceIte]
      have hr_fac := real_choose_div_factorial hin
      calc
        (n.choose i : ℝ) * (snailRaceCount m (n - i) k : ℝ) * r ^ n / (n.factorial : ℝ)
            = ((n.choose i : ℝ) / (n.factorial : ℝ)) *
                ((snailRaceCount m (n - i) k : ℝ) * r ^ n) := by ring
        _ = ((i.factorial : ℝ)⁻¹ * ((n - i).factorial : ℝ)⁻¹) *
              ((snailRaceCount m (n - i) k : ℝ) * r ^ (i + (n - i))) := by
            rw [hr_fac, Nat.add_sub_cancel' hin]
        _ = (r ^ i / (i.factorial : ℝ)) * a k (n - i) := by
            dsimp only [a]; rw [pow_add]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hin, Nat.choose_eq_zero_of_lt (not_le.mp hin)]
      simp
  have hsum1 :
      (∑ n ∈ Finset.Ico 1 N,
          ∑ i ∈ Finset.Ico 1 m, if i ≤ n then (r ^ i / (i.factorial : ℝ)) * a k (n - i) else 0) ≤
        P * (∑ n ∈ Finset.range N, a k n) := by
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    have hsplit_ite :
        ∑ n ∈ Finset.Ico 1 N, (if i ≤ n then (r ^ i / (i.factorial : ℝ)) * a k (n - i) else 0) =
          ∑ n ∈ (Finset.Ico 1 N).filter (i ≤ ·), (r ^ i / (i.factorial : ℝ)) * a k (n - i) := by
      rw [Finset.sum_filter]
    rw [hsplit_ite, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have himg : ((Finset.Ico 1 N).filter (i ≤ ·)).image (· - i) ⊆ Finset.range N := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨n, hn, rfl⟩
      rw [Finset.mem_filter, Finset.mem_Ico] at hn
      exact Finset.mem_range.mpr (by omega)
    calc
      ∑ n ∈ (Finset.Ico 1 N).filter (i ≤ ·), a k (n - i)
          = ∑ j ∈ ((Finset.Ico 1 N).filter (i ≤ ·)).image (· - i), a k j := by
            symm
            refine Finset.sum_image fun n₁ hn₁ n₂ hn₂ h ↦ ?_
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hn₁ hn₂
            omega
      _ ≤ ∑ j ∈ Finset.range N, a k j :=
            Finset.sum_le_sum_of_subset_of_nonneg himg fun j _ _ ↦ ha_nn k j
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
    split_ifs
    · norm_num
    · have hQ : 0 ≤ Q := (hasSum_exp_tail_real hm r).nonneg fun i ↦ by split_ifs <;> positivity
      exact mul_nonneg hQ (tsum_nonneg fun n ↦ ha_nn (k - 1) n)
  | succ N =>
    have hsplit_range : ∑ n ∈ Finset.range (N + 1), a k n =
        a k 0 + ∑ n ∈ Finset.Ico 1 (N + 1), a k n := by
      have hIco : Finset.range (N + 1) = insert 0 (Finset.Ico 1 (N + 1)) := by
        ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hIco, Finset.sum_insert (by simp)]
    cases k with
    | zero =>
      simp only [↓reduceIte]
      have ha0 : a 0 0 = 1 := by simp [a]
      have hrec : ∀ n ∈ Finset.Ico 1 (N + 1), a 0 n =
          ∑ i ∈ Finset.Ico 1 m, if i ≤ n then (r ^ i / (i.factorial : ℝ)) * a 0 (n - i) else 0 :=
        fun n hn ↦ by
          rw [Finset.mem_Ico] at hn
          dsimp only [a]
          rw [snailRaceCount_recurrence_zero hm hn.1, Nat.cast_sum]
          simpa [Nat.cast_mul] using hterm1 n (Finset.mem_Ico.mpr hn)
      have htot0 : ∑ n ∈ Finset.range (N + 1), a 0 n =
          1 + ∑ n ∈ Finset.Ico 1 (N + 1),
            ∑ i ∈ Finset.Ico 1 m,
              if i ≤ n then (r ^ i / (i.factorial : ℝ)) * a 0 (n - i) else 0 := by
        rw [hsplit_range, ha0, Finset.sum_congr rfl hrec]
      have hbound : ∑ n ∈ Finset.range (N + 1), a 0 n ≤
          1 + P * (∑ n ∈ Finset.range (N + 1), a 0 n) :=
        htot0.le.trans (add_le_add le_rfl hsum1)
      have hsub : (1 - P) * ∑ n ∈ Finset.range (N + 1), a 0 n =
          (∑ n ∈ Finset.range (N + 1), a 0 n) - P * (∑ n ∈ Finset.range (N + 1), a 0 n) := by ring
      linarith [hbound, hsub]
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hg' : Summable (fun n ↦ a k n) := hg.elim (fun h ↦ by contradiction) id
      have ha0 : a (k + 1) 0 = 0 := by simp [a]
      have hterm2 : ∀ n ∈ Finset.Ico 1 (N + 1),
          (∑ i ∈ Finset.Icc m n, (n.choose i : ℝ) * (snailRaceCount m (n - i) k : ℝ)) *
              r ^ n / (n.factorial : ℝ) =
            ∑ i ∈ Finset.Ico m (N + 1),
              if i ≤ n then (r ^ i / (i.factorial : ℝ)) * a k (n - i) else 0 := by
        intro n hn
        rw [Finset.mem_Ico] at hn
        rw [Finset.sum_mul, div_eq_mul_inv, Finset.sum_mul]
        have hsub_sum :
            (∑ i ∈ Finset.Icc m n,
                (n.choose i : ℝ) * (snailRaceCount m (n - i) k : ℝ) * r ^ n *
                  ((n.factorial : ℝ)⁻¹)) =
              ∑ i ∈ Finset.Icc m n, (r ^ i / (i.factorial : ℝ)) * a k (n - i) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          have hr_fac := real_choose_div_factorial hi.2
          calc
            (n.choose i : ℝ) * (snailRaceCount m (n - i) k : ℝ) * r ^ n * (n.factorial : ℝ)⁻¹
                = ((n.choose i : ℝ) / (n.factorial : ℝ)) *
                    ((snailRaceCount m (n - i) k : ℝ) * r ^ n) := by ring
            _ = ((i.factorial : ℝ)⁻¹ * ((n - i).factorial : ℝ)⁻¹) *
                  ((snailRaceCount m (n - i) k : ℝ) * r ^ (i + (n - i))) := by
                rw [hr_fac, Nat.add_sub_cancel' hi.2]
            _ = (r ^ i / (i.factorial : ℝ)) * a k (n - i) := by
                dsimp only [a]; rw [pow_add]; ring
        rw [hsub_sum]
        have hIcc_sub : Finset.Icc m n ⊆ Finset.Ico m (N + 1) := by
          intro i hi; rw [Finset.mem_Icc] at hi; exact Finset.mem_Ico.mpr ⟨hi.1, by omega⟩
        rw [← Finset.inter_eq_right.mpr hIcc_sub, ← Finset.sum_ite_mem]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_Ico] at hi
        by_cases hin : i ≤ n <;> simp [Finset.mem_Icc, hi.1, hin]
      have hrec : ∀ n ∈ Finset.Ico 1 (N + 1), a (k + 1) n =
          (∑ i ∈ Finset.Ico 1 m,
            if i ≤ n then (r ^ i / (i.factorial : ℝ)) * a (k + 1) (n - i) else 0) +
          (∑ i ∈ Finset.Ico m (N + 1),
            if i ≤ n then (r ^ i / (i.factorial : ℝ)) * a k (n - i) else 0) :=
        fun n hn ↦ by
          have hni := Finset.mem_Ico.mp hn
          dsimp only [a]
          rw [snailRaceCount_recurrence_succ hm hni.1 k, Nat.cast_add, add_mul, add_div,
            Nat.cast_sum, Nat.cast_sum]
          have e1 := hterm1 n hn
          have e2 := hterm2 n hn
          simp only [Nat.cast_mul] at e1 e2 ⊢
          rw [e1, e2]
      have hsum2 :
          (∑ n ∈ Finset.Ico 1 (N + 1),
              ∑ i ∈ Finset.Ico m (N + 1),
                if i ≤ n then (r ^ i / (i.factorial : ℝ)) * a k (n - i) else 0) ≤
            Q * ∑' n, a k n := by
        rw [Finset.sum_comm]
        have hterm_le : ∀ i ∈ Finset.Ico m (N + 1),
            (∑ n ∈ Finset.Ico 1 (N + 1),
                if i ≤ n then (r ^ i / (i.factorial : ℝ)) * a k (n - i) else 0) ≤
              (r ^ i / (i.factorial : ℝ)) * ∑' n, a k n := by
          intro i hi
          rw [Finset.mem_Ico] at hi
          rw [← Finset.sum_filter (p := fun n ↦ i ≤ n)
            (f := fun n ↦ (r ^ i / (i.factorial : ℝ)) * a k (n - i)), ← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have himg :
              ((Finset.Ico 1 (N + 1)).filter (i ≤ ·)).image (· - i) ⊆ Finset.range (N + 1) := by
            intro j hj
            rcases Finset.mem_image.mp hj with ⟨n, hn, rfl⟩
            rw [Finset.mem_filter, Finset.mem_Ico] at hn
            exact Finset.mem_range.mpr (by omega)
          have hsub_le :
              ∑ n ∈ (Finset.Ico 1 (N + 1)).filter (i ≤ ·), a k (n - i) ≤
                ∑ j ∈ Finset.range (N + 1), a k j := by
            calc
              ∑ n ∈ (Finset.Ico 1 (N + 1)).filter (i ≤ ·), a k (n - i)
                  = ∑ j ∈ ((Finset.Ico 1 (N + 1)).filter (i ≤ ·)).image (· - i), a k j := by
                    symm
                    refine Finset.sum_image fun n₁ hn₁ n₂ hn₂ h ↦ ?_
                    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hn₁ hn₂
                    omega
              _ ≤ ∑ j ∈ Finset.range (N + 1), a k j :=
                    Finset.sum_le_sum_of_subset_of_nonneg himg fun j _ _ ↦ ha_nn k j
          exact hsub_le.trans (hg'.sum_le_tsum (Finset.range (N + 1)) fun j _ ↦ ha_nn k j)
        refine (Finset.sum_le_sum hterm_le).trans ?_
        rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (tsum_nonneg fun j ↦ ha_nn k j)
        have hQsum := hasSum_exp_tail_real hm r
        have hle := hQsum.summable.sum_le_tsum (Finset.Ico m (N + 1)) fun i _ ↦ by
          split_ifs <;> positivity
        rw [hQsum.tsum_eq] at hle
        exact (Finset.sum_le_sum fun i hi ↦ by
          rw [Finset.mem_Ico] at hi; simp [hi.1]).trans hle
      have htot : ∑ n ∈ Finset.range (N + 1), a (k + 1) n =
          (∑ n ∈ Finset.Ico 1 (N + 1), ∑ i ∈ Finset.Ico 1 m,
            if i ≤ n then (r ^ i / (i.factorial : ℝ)) * a (k + 1) (n - i) else 0) +
          (∑ n ∈ Finset.Ico 1 (N + 1), ∑ i ∈ Finset.Ico m (N + 1),
            if i ≤ n then (r ^ i / (i.factorial : ℝ)) * a k (n - i) else 0) := by
        rw [hsplit_range, ha0, zero_add, Finset.sum_congr rfl hrec, Finset.sum_add_distrib]
      have hbound : ∑ n ∈ Finset.range (N + 1), a (k + 1) n ≤
          P * (∑ n ∈ Finset.range (N + 1), a (k + 1) n) + Q * ∑' n, a k n :=
        htot.le.trans (add_le_add hsum1 hsum2)
      have hsub : (1 - P) * ∑ n ∈ Finset.range (N + 1), a (k + 1) n =
          (∑ n ∈ Finset.range (N + 1), a (k + 1) n) -
            P * (∑ n ∈ Finset.range (N + 1), a (k + 1) n) := by
        ring
      linarith [hbound, hsub]

/-- Absolute summability of $g_{m, k}(x)$ whenever $\sum_{i=1}^{m-1} |x|^i / i! < 1$. -/
theorem summable_norm_snailRaceEGFFun {m : ℕ} (hm : 1 ≤ m) (k : ℕ) {x : ℝ}
    (hx : ∑ i ∈ Finset.Ico 1 m, |x| ^ i / (i.factorial : ℝ) < 1) :
    Summable fun n : ℕ ↦ ‖(snailRaceCount m n k : ℝ) * x ^ n / (n.factorial : ℝ)‖ := by
  have hnorm_eq :
      (fun n : ℕ ↦ ‖(snailRaceCount m n k : ℝ) * x ^ n / (n.factorial : ℝ)‖) =
        fun n ↦ (snailRaceCount m n k : ℝ) * |x| ^ n / (n.factorial : ℝ) := by
    ext n
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
  have hPpos : 0 < 1 - ∑ i ∈ Finset.Ico 1 m, |x| ^ i / (i.factorial : ℝ) := by linarith
  have hmain : ∀ k' : ℕ,
      Summable fun n : ℕ ↦ (snailRaceCount m n k' : ℝ) * |x| ^ n / (n.factorial : ℝ) := by
    intro k'
    induction k' with
    | zero =>
      refine summable_of_sum_range_le
        (c := 1 / (1 - ∑ i ∈ Finset.Ico 1 m, |x| ^ i / (i.factorial : ℝ)))
        (fun n ↦ by positivity) fun N ↦ ?_
      have hb := partialSum_bound_recurrence hm (abs_nonneg x) 0 (Or.inl rfl) N
      simp only [↓reduceIte] at hb
      exact (le_div_iff₀' hPpos).mpr hb
    | succ k' ih =>
      refine summable_of_sum_range_le
        (c := (Real.exp |x| - expTaylorPoly (m - 1) |x|) *
          (∑' n : ℕ, (snailRaceCount m n k' : ℝ) * |x| ^ n / (n.factorial : ℝ)) /
          (1 - ∑ i ∈ Finset.Ico 1 m, |x| ^ i / (i.factorial : ℝ)))
        (fun n ↦ by positivity) fun N ↦ ?_
      have hb := partialSum_bound_recurrence hm (abs_nonneg x) (k' + 1) (Or.inr ih) N
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hb
      exact (le_div_iff₀' hPpos).mpr hb
  rw [hnorm_eq]
  exact hmain k

/-- Positivity of $2 - T_{m-1}(x)$ whenever $\sum_{i=1}^{m-1} |x|^i / i! < 1$. -/
theorem two_sub_expTaylorPoly_pos {m : ℕ} {x : ℝ}
    (hx : ∑ i ∈ Finset.Ico 1 m, |x| ^ i / (i.factorial : ℝ) < 1) :
    0 < 2 - expTaylorPoly (m - 1) x := by
  have habs : |expTaylorPoly (m - 1) x - 1| ≤
      ∑ i ∈ Finset.Ico 1 m, |x| ^ i / (i.factorial : ℝ) := by
    rw [expTaylorPoly_sub_one]
    have hsub : ∑ i ∈ Finset.Icc 1 (m - 1), |x ^ i / (i.factorial : ℝ)| =
        ∑ i ∈ Finset.Ico 1 m, |x| ^ i / (i.factorial : ℝ) := by
      have hI : Finset.Icc 1 (m - 1) = Finset.Ico 1 m := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hI]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [abs_div, abs_pow, Nat.abs_cast]
    exact (Finset.abs_sum_le_sum_abs _ _).trans hsub.le
  linarith [le_abs_self (expTaylorPoly (m - 1) x - 1)]

/-- `HasSum` identity for the exponential generating function $g_{m, k}(x)$ whenever
$m \ge 1$, $k \ge 0$, and $\sum_{i=1}^{m-1} |x|^i / i! < 1$. -/
theorem hasSum_snailRaceEGFFun {m : ℕ} (hm : 1 ≤ m) (k : ℕ) {x : ℝ}
    (hx : ∑ i ∈ Finset.Ico 1 m, |x| ^ i / (i.factorial : ℝ) < 1) :
    HasSum (fun n : ℕ ↦ (snailRaceCount m n k : ℝ) * x ^ n / (n.factorial : ℝ))
      ((Real.exp x - expTaylorPoly (m - 1) x) ^ k / (2 - expTaylorPoly (m - 1) x) ^ (k + 1)) := by
  have hden : 2 - expTaylorPoly (m - 1) x ≠ 0 := (two_sub_expTaylorPoly_pos hx).ne'
  have hP_sum : Summable fun i : ℕ ↦
      ‖if 1 ≤ i ∧ i ≤ m - 1 then x ^ i / (i.factorial : ℝ) else 0‖ :=
    summable_of_ne_finset_zero (s := Finset.Icc 1 (m - 1)) fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; simp [hi]
  have hQ_sum : Summable fun i : ℕ ↦ ‖if m ≤ i then x ^ i / (i.factorial : ℝ) else 0‖ := by
    refine (hasSum_exp_tail_real hm |x|).summable.congr fun i ↦ ?_
    by_cases hi : m ≤ i
    · simp [hi, Real.norm_eq_abs]
    · simp [hi]
  induction k with
  | zero =>
    have hs := summable_norm_snailRaceEGFFun hm 0 hx
    have hmul := hasSum_sum_range_mul_of_summable_norm hP_sum hs
    rw [(hasSum_poly_sub_one m x).tsum_eq] at hmul
    have hcoeff0 : ∀ n,
        (∑ i ∈ Finset.range (n + 1),
            (if 1 ≤ i ∧ i ≤ m - 1 then x ^ i / (i.factorial : ℝ) else 0) *
              ((snailRaceCount m (n - i) 0 : ℝ) * x ^ (n - i) / ((n - i).factorial : ℝ))) =
          if n = 0 then 0 else (snailRaceCount m n 0 : ℝ) * x ^ n / (n.factorial : ℝ) := by
      intro n
      rcases n with _ | n
      · simp
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        rw [cauchy_poly_sub_one_coeff m 0 n x, ← Nat.cast_sum,
          ← snailRaceCount_recurrence_zero hm (by omega : 1 ≤ n + 1)]
    rw [funext hcoeff0] at hmul
    have hval : snailRaceEGFFun m 0 x = 1 +
        (expTaylorPoly (m - 1) x - 1) * snailRaceEGFFun m 0 x := by
      have h1 : HasSum (fun n ↦ (snailRaceCount m n 0 : ℝ) * x ^ n / (n.factorial : ℝ) -
          if n = 0 then 0 else (snailRaceCount m n 0 : ℝ) * x ^ n / (n.factorial : ℝ))
          (snailRaceEGFFun m 0 x - (expTaylorPoly (m - 1) x - 1) * snailRaceEGFFun m 0 x) :=
        hs.of_norm.hasSum.sub hmul
      have hsingle : (fun n : ℕ ↦ (snailRaceCount m n 0 : ℝ) * x ^ n / (n.factorial : ℝ) -
          if n = 0 then 0 else (snailRaceCount m n 0 : ℝ) * x ^ n / (n.factorial : ℝ)) =
          fun n ↦ if n = 0 then 1 else 0 := by
        ext n; cases n <;> simp
      rw [hsingle] at h1
      have hzero : HasSum (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) 1 := by
        simpa using hasSum_ite_eq 0 (1 : ℝ)
      linarith [HasSum.unique h1 hzero]
    have heq_val : snailRaceEGFFun m 0 x =
        (Real.exp x - expTaylorPoly (m - 1) x) ^ 0 / (2 - expTaylorPoly (m - 1) x) ^ (0 + 1) := by
      rw [pow_zero, pow_one, eq_div_iff hden]
      linarith
    rw [← heq_val]
    exact hs.of_norm.hasSum
  | succ k ih =>
    have hs := summable_norm_snailRaceEGFFun hm (k + 1) hx
    have hs_prev := summable_norm_snailRaceEGFFun hm k hx
    have hmulP := hasSum_sum_range_mul_of_summable_norm hP_sum hs
    have hmulQ := hasSum_sum_range_mul_of_summable_norm hQ_sum hs_prev
    rw [(hasSum_poly_sub_one m x).tsum_eq] at hmulP
    rw [(hasSum_exp_tail_real hm x).tsum_eq, ih.tsum_eq] at hmulQ
    have hadd := hmulP.add hmulQ
    have hcongr : ∀ n : ℕ,
        (∑ i ∈ Finset.range (n + 1),
            (if 1 ≤ i ∧ i ≤ m - 1 then x ^ i / (i.factorial : ℝ) else 0) *
              ((snailRaceCount m (n - i) (k + 1) : ℝ) *
                x ^ (n - i) / ((n - i).factorial : ℝ))) +
          (∑ i ∈ Finset.range (n + 1),
            (if m ≤ i then x ^ i / (i.factorial : ℝ) else 0) *
              ((snailRaceCount m (n - i) k : ℝ) *
                x ^ (n - i) / ((n - i).factorial : ℝ))) =
          (snailRaceCount m n (k + 1) : ℝ) * x ^ n / (n.factorial : ℝ) := by
      intro n
      rcases n with _ | n
      · have h0 : ¬ m ≤ 0 := by omega
        simp [h0]
      · rw [cauchy_poly_sub_one_coeff m (k + 1) n x, cauchy_exp_tail_coeff m k n x,
          ← add_div, ← add_mul, ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_add,
          ← snailRaceCount_recurrence_succ hm (by omega : 1 ≤ n + 1) k]
    rw [funext hcongr] at hadd
    have hval := HasSum.unique hs.of_norm.hasSum hadd
    rw [← snailRaceEGFFun_def] at hval
    have heq_target : snailRaceEGFFun m (k + 1) x =
        (Real.exp x - expTaylorPoly (m - 1) x) ^ (k + 1) /
          (2 - expTaylorPoly (m - 1) x) ^ (k + 2) := by
      have hlin : (2 - expTaylorPoly (m - 1) x) * snailRaceEGFFun m (k + 1) x =
          (Real.exp x - expTaylorPoly (m - 1) x) *
            ((Real.exp x - expTaylorPoly (m - 1) x) ^ k /
              (2 - expTaylorPoly (m - 1) x) ^ (k + 1)) := by
        linarith [hval]
      rw [eq_div_iff (pow_ne_zero _ hden)]
      calc
        snailRaceEGFFun m (k + 1) x * (2 - expTaylorPoly (m - 1) x) ^ (k + 2)
            = ((2 - expTaylorPoly (m - 1) x) * snailRaceEGFFun m (k + 1) x) *
                (2 - expTaylorPoly (m - 1) x) ^ (k + 1) := by ring
        _ = (Real.exp x - expTaylorPoly (m - 1) x) *
              (((Real.exp x - expTaylorPoly (m - 1) x) ^ k /
                (2 - expTaylorPoly (m - 1) x) ^ (k + 1)) *
                (2 - expTaylorPoly (m - 1) x) ^ (k + 1)) := by rw [hlin]; ring
        _ = (Real.exp x - expTaylorPoly (m - 1) x) ^ (k + 1) := by
            rw [div_mul_cancel₀ _ (pow_ne_zero _ hden)]; ring
    rw [← heq_target]
    exact hs.of_norm.hasSum

/-- Analytic generating-function formula on $\mathbb{R}$: for $m \ge 1$, $k \ge 0$, and
$\sum_{i=1}^{m-1} |x|^i / i! < 1$,
$$g_{m, k}(x) = \frac{(e^x - T_{m-1}(x))^k}{(2 - T_{m-1}(x))^{k+1}}.$$ -/
theorem snailRaceEGFFun_eq {m : ℕ} (hm : 1 ≤ m) (k : ℕ) {x : ℝ}
    (hx : ∑ i ∈ Finset.Ico 1 m, |x| ^ i / (i.factorial : ℝ) < 1) :
    snailRaceEGFFun m k x =
      (Real.exp x - expTaylorPoly (m - 1) x) ^ k / (2 - expTaylorPoly (m - 1) x) ^ (k + 1) :=
  (hasSum_snailRaceEGFFun hm k hx).tsum_eq

/-- Convergence criterion $\sum_{i=1}^{m-1} |x|^i / i! < 1$ on the interval $|x| < \log 2$. -/
theorem abs_sum_taylor_lt_one_of_lt_log_two {m : ℕ} {x : ℝ} (hx : |x| < Real.log 2) :
    ∑ i ∈ Finset.Ico 1 m, |x| ^ i / (i.factorial : ℝ) < 1 := by
  have hexp : Real.exp |x| < 2 := by
    calc Real.exp |x| < Real.exp (Real.log 2) := Real.exp_strictMono hx
    _ = 2 := Real.exp_log (by norm_num)
  have hsum_le : ∑ i ∈ Finset.Ico 1 m, |x| ^ i / (i.factorial : ℝ) ≤ Real.exp |x| - 1 := by
    have hexp_s := hasSum_exp_real |x|
    have h0_mem : 0 ∈ Finset.range (max 1 m) := Finset.mem_range.mpr (by omega)
    have hsub : Finset.Ico 1 m ⊆ (Finset.range (max 1 m)).erase 0 := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    have hle := hexp_s.summable.sum_le_tsum (Finset.range (max 1 m)) fun i _ ↦ by positivity
    rw [hexp_s.tsum_eq, ← Finset.add_sum_erase _ _ h0_mem, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one] at hle
    have hfin : ∑ i ∈ Finset.Ico 1 m, |x| ^ i / (i.factorial : ℝ) ≤
        ∑ i ∈ (Finset.range (max 1 m)).erase 0, |x| ^ i / (i.factorial : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ by positivity
    linarith
  linarith

/-- Analytic `HasFPowerSeriesOnBall` representation of $g_{m, k}$ on $(-\log 2, \log 2)$ for all
$m \ge 1$ and $k \ge 0$. -/
theorem hasFPowerSeriesOnBall_snailRaceEGFFun {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    HasFPowerSeriesOnBall
      (fun x : ℝ ↦
        (Real.exp x - expTaylorPoly (m - 1) x) ^ k / (2 - expTaylorPoly (m - 1) x) ^ (k + 1))
      (FormalMultilinearSeries.ofScalars ℝ
        fun n ↦ (snailRaceCount m n k : ℝ) / (n.factorial : ℝ))
      0 (ENNReal.ofReal (Real.log 2)) := by
  let c : ℕ → ℝ := fun n ↦ (snailRaceCount m n k : ℝ) / (n.factorial : ℝ)
  let p := FormalMultilinearSeries.ofScalars ℝ c
  have hR : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr_le : ENNReal.ofReal (Real.log 2) ≤ p.radius := by
    refine le_of_forall_lt_imp_le_of_dense fun r hr_lt ↦ ?_
    induction r with
    | top => exact absurd hr_lt (not_lt_of_ge le_top)
    | coe r =>
      have hrR : (r : ℝ) < Real.log 2 := by
        simpa only [ENNReal.coe_toReal, ENNReal.toReal_ofReal hR.le] using
          ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hr_lt
      have hconv := abs_sum_taylor_lt_one_of_lt_log_two (m := m) (x := (r : ℝ))
        (by simpa [abs_of_nonneg (NNReal.coe_nonneg r)] using hrR)
      have hsum := hasSum_snailRaceEGFFun hm k hconv
      have htend : Tendsto (fun n : ℕ ↦ ‖p n‖ * (r : ℝ) ^ n) atTop (𝓝 0) := by
        have h0 := hsum.summable.tendsto_atTop_zero
        have hnorm0 : Tendsto (fun n : ℕ ↦ ‖(snailRaceCount m n k : ℝ) * (r : ℝ) ^ n /
            (n.factorial : ℝ)‖) atTop (𝓝 0) := by simpa using h0.norm
        refine hnorm0.congr fun n ↦ ?_
        rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_div, abs_mul,
          abs_pow, Nat.abs_cast, Nat.abs_cast, abs_of_nonneg (NNReal.coe_nonneg r)]
        dsimp only [c]
        rw [Real.norm_eq_abs, abs_div, Nat.abs_cast, Nat.abs_cast]
        ring
      exact p.le_radius_of_tendsto htend
  refine ⟨hr_le, ENNReal.ofReal_pos.mpr hR, ?_⟩
  intro y hy
  have hy_abs : |y| < Real.log 2 := by
    have hy' : ‖y‖ < Real.log 2 := by
      simpa [Metric.mem_eball, edist_dist, dist_zero_right,
        ENNReal.ofReal_lt_ofReal_iff hR] using hy
    simpa [Real.norm_eq_abs] using hy'
  rw [zero_add]
  have hsum := hasSum_snailRaceEGFFun hm k (abs_sum_taylor_lt_one_of_lt_log_two hy_abs)
  refine hsum.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  ring

/-- Analytic `HasFPowerSeriesOnBall` representation of `snailRaceEGFFun m k` itself on
$(-\log 2, \log 2)$ for all $m \ge 1$ and $k \ge 0$. -/
theorem hasFPowerSeriesOnBall_snailRaceEGFFun_fun {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    HasFPowerSeriesOnBall (snailRaceEGFFun m k)
      (FormalMultilinearSeries.ofScalars ℝ
        fun n ↦ (snailRaceCount m n k : ℝ) / (n.factorial : ℝ))
      0 (ENNReal.ofReal (Real.log 2)) := by
  have hp := hasFPowerSeriesOnBall_snailRaceEGFFun hm k
  have hR : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨hp.r_le, hp.r_pos, fun {y} hy ↦ ?_⟩
  have hy_abs : |y| < Real.log 2 := by
    have hy' : ‖y‖ < Real.log 2 := by
      simpa [Metric.mem_eball, edist_dist, dist_zero_right,
        ENNReal.ofReal_lt_ofReal_iff hR] using hy
    simpa [Real.norm_eq_abs] using hy'
  rw [zero_add, snailRaceEGFFun_eq hm k (abs_sum_taylor_lt_one_of_lt_log_two hy_abs)]
  simpa [zero_add] using hp.hasSum hy

/-- The $n$-th derivative at $x = 0$ of $(e^x - T_{m-1}(x))^k / (2 - T_{m-1}(x))^{k+1}$ equals
$r_m(n, k)$ for all $m \ge 1$ and $k, n \ge 0$. -/
theorem iteratedDeriv_snailRaceEGFFun_zero {m : ℕ} (hm : 1 ≤ m) (k n : ℕ) :
    iteratedDeriv n (fun x : ℝ ↦
        (Real.exp x - expTaylorPoly (m - 1) x) ^ k / (2 - expTaylorPoly (m - 1) x) ^ (k + 1)) 0 =
      (snailRaceCount m n k : ℝ) := by
  have hp := hasFPowerSeriesOnBall_snailRaceEGFFun hm k
  have hfac := hp.factorial_smul 1 n
  rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul,
    ← iteratedDeriv_eq_iteratedFDeriv] at hfac
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← hfac]
  field_simp [hn0]

/-- The $n$-th derivative at $x = 0$ of `snailRaceEGFFun m k` equals $r_m(n, k)$ for all
$m \ge 1$ and $k, n \ge 0$. -/
theorem iteratedDeriv_snailRaceEGFFun_fun_zero {m : ℕ} (hm : 1 ≤ m) (k n : ℕ) :
    iteratedDeriv n (snailRaceEGFFun m k) 0 = (snailRaceCount m n k : ℝ) := by
  have hp := hasFPowerSeriesOnBall_snailRaceEGFFun_fun hm k
  have hfac := hp.factorial_smul 1 n
  rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul,
    ← iteratedDeriv_eq_iteratedFDeriv] at hfac
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← hfac]
  field_simp [hn0]

/-- The formal exponential generating function `snailRaceEGF ℝ m k` has convergence radius at
least $\log 2$ for every $m \ge 1$ and $k \ge 0$. -/
theorem le_radius_snailRaceEGF {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ENNReal.ofReal (Real.log 2) ≤ (snailRaceEGF ℝ m k).radius := by
  rw [PowerSeries.radius_eq_radius_ofScalars ℝ (snailRaceEGF ℝ m k)]
  have hcoeff : (fun n : ℕ ↦ PowerSeries.coeff n (snailRaceEGF ℝ m k)) =
      fun n : ℕ ↦ (snailRaceCount m n k : ℝ) / (n.factorial : ℝ) := by
    ext n
    simp [div_eq_mul_inv, mul_comm]
  rw [hcoeff]
  exact (hasFPowerSeriesOnBall_snailRaceEGFFun hm k).r_le

/-- The formal exponential generating function `snailRaceEGF ℝ m k` converges on the open disc
of radius $\log 2$ for every $m \ge 1$ and $k \ge 0$. -/
theorem onOpenDisc_snailRaceEGF {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (snailRaceEGF ℝ m k).OnOpenDisc (Real.log 2) := by
  rw [PowerSeries.onOpenDisc_iff]
  intro r hr0 hr
  refine PowerSeries.isRestricted_of_lt_radius ?_
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : ‖r‖ₑ < ENNReal.ofReal (Real.log 2) := by
    rw [Real.eNorm_of_nonneg hr0.le, ENNReal.ofReal_lt_ofReal_iff hlog]
    exact hr
  exact hlt.trans_le (le_radius_snailRaceEGF hm k)

end Papers.arxiv_2607_02085
