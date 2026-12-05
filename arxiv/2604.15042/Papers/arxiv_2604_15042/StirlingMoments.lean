module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Fung (Joshua) Lau, "On the number of
   prime factors of consecutive integers", arXiv:2604.15042 (v3),
   https://arxiv.org/abs/2604.15042, DOI: https://doi.org/10.1112/jlms.70761. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic

/-!
# Stirling Numbers of the Second Kind and Moment Expansion Bounds

This module proves Lemma `\label{lem:stirling_second_kind}` in
`main__1_.tex` (v3) together with the combinatorial moment
expansion identities and multinomial partition bounds used for prime-power moment estimates.

## Main declarations

- `Papers.arxiv_2604_15042.hasSum_stirlingSecond_mul_pow_div_factorial`: Touchard exponential
  generating function `\eqref{eqn:stirlingnumber_thirdeq}` for $M, z \ge 0$.
- `Papers.arxiv_2604_15042.stirlingSecond_le_div_log_pow`: explicit bound
  $\{s \atop t\} \le (s / \log s)^s$ (`\eqref{eqn:stirlingnumber_firsteq}`) for $s \ge 3$,
  $1 \le t \le s$.
- `Papers.arxiv_2604_15042.stirling_second_kind_bounds`: combined Lemma
  `\label{lem:stirling_second_kind}`.
- `Papers.arxiv_2604_15042.sum_stirlingSecond_mul_pow_le`: finite Touchard bound
  $\sum_{j=1}^q \{q \atop j\} M^j \le (e (M + q))^q$.
- `Papers.arxiv_2604_15042.sum_indicator_pow_eq_stirlingSecond`: expansion of indicator sum
  powers into subset indicators weighted by $\{s \atop j\} j!$.
- `Papers.arxiv_2604_15042.sum_partition_weight_le`: exponential generating function upper bound
  for multinomial partition sums.
- `Papers.arxiv_2604_15042.pow_sum_primePow_indicator_le`: multinomial prime-power moment
  expansion over injective prime tuples.
-/

public section

open Filter Finset
open scoped BigOperators

namespace Papers.arxiv_2604_15042

/-! ### 1. Touchard Exponential Generating Function -/

section GeneratingFunction

private lemma real_hasSum_exp (x : ℝ) :
    HasSum (fun q : ℕ ↦ x ^ q / (q.factorial : ℝ)) (Real.exp x) := by
  simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x

private lemma sum_neg_one_pow_choose_mul_pow (q j : ℕ) :
    (∑ k ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j - k) * (j.choose k : ℝ) * (k : ℝ) ^ q) =
      (j.factorial : ℝ) * (Nat.stirlingSecond q j : ℝ) := by
  induction q generalizing j with
  | zero =>
    have hpow :
        (∑ k ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j - k) * (j.choose k : ℝ) * (k : ℝ) ^ 0) =
          (1 + (-1 : ℝ)) ^ j := by
      rw [add_pow]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm, mul_left_comm]
    rw [hpow, add_neg_cancel]
    cases j with
    | zero => simp
    | succ m => simp [Nat.stirlingSecond_zero_succ]
  | succ q ih =>
    cases j with
    | zero => simp [Nat.stirlingSecond_succ_zero]
    | succ j =>
      have hrec :
          (∑ k ∈ Finset.range (j + 2),
              (-1 : ℝ) ^ (j + 1 - k) * ((j + 1).choose k : ℝ) * (k : ℝ) ^ (q + 1)) -
            ((j : ℝ) + 1) *
              (∑ k ∈ Finset.range (j + 2),
                (-1 : ℝ) ^ (j + 1 - k) * ((j + 1).choose k : ℝ) * (k : ℝ) ^ q) =
            ((j : ℝ) + 1) *
              (∑ k ∈ Finset.range (j + 1),
                (-1 : ℝ) ^ (j - k) * (j.choose k : ℝ) * (k : ℝ) ^ q) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ, Finset.mul_sum]
        have hlast :
            (-1 : ℝ) ^ (j + 1 - (j + 1)) * ((j + 1).choose (j + 1) : ℝ) *
                ((j + 1 : ℕ) : ℝ) ^ (q + 1) -
              ((j : ℝ) + 1) *
                ((-1 : ℝ) ^ (j + 1 - (j + 1)) * ((j + 1).choose (j + 1) : ℝ) *
                  ((j + 1 : ℕ) : ℝ) ^ q) = 0 := by
          rw [pow_succ]; push_cast; ring
        rw [hlast, add_zero]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hchoose : ((j + 1).choose k : ℝ) * ((j : ℝ) + 1 - (k : ℝ)) =
            ((j : ℝ) + 1) * (j.choose k : ℝ) := by
          have hcast : ((j.choose k * (j + 1) : ℕ) : ℝ) =
              (((j + 1).choose k * (j + 1 - k) : ℕ) : ℝ) := by
            exact_mod_cast Nat.choose_mul_succ_eq j k
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ j + 1)] at hcast
          push_cast at hcast; linarith
        have hsign : (-1 : ℝ) ^ (j + 1 - k) = -((-1 : ℝ) ^ (j - k)) := by
          rw [show j + 1 - k = (j - k) + 1 by omega, pow_succ]; ring
        rw [hsign, pow_succ]
        calc -((-1 : ℝ) ^ (j - k)) * ((j + 1).choose k : ℝ) * ((k : ℝ) ^ q * (k : ℝ)) -
              ((j : ℝ) + 1) * (-((-1 : ℝ) ^ (j - k)) * ((j + 1).choose k : ℝ) * (k : ℝ) ^ q)
            = (-1 : ℝ) ^ (j - k) * (((j + 1).choose k : ℝ) * ((j : ℝ) + 1 - (k : ℝ))) *
                (k : ℝ) ^ q := by ring
          _ = (-1 : ℝ) ^ (j - k) * (((j : ℝ) + 1) * (j.choose k : ℝ)) * (k : ℝ) ^ q := by
              rw [hchoose]
          _ = ((j : ℝ) + 1) * ((-1 : ℝ) ^ (j - k) * (j.choose k : ℝ) * (k : ℝ) ^ q) := by ring
      rw [ih (j + 1), ih j, Nat.factorial_succ] at hrec
      rw [Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
      push_cast at hrec ⊢
      change (∑ k ∈ Finset.range (j + 2), _) = _
      linarith

private lemma hasSum_stirlingSecond_col (j : ℕ) (z : ℝ) :
    HasSum (fun q : ℕ ↦ (Nat.stirlingSecond q j : ℝ) * (z ^ q / (q.factorial : ℝ)))
      ((Real.exp z - 1) ^ j / (j.factorial : ℝ)) := by
  have hexp_pow :
      (Real.exp z - 1) ^ j / (j.factorial : ℝ) =
        ∑ k ∈ Finset.range (j + 1),
          ((-1 : ℝ) ^ (j - k) * (j.choose k : ℝ) / (j.factorial : ℝ)) *
            Real.exp ((k : ℝ) * z) := by
    rw [sub_eq_add_neg, add_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Real.exp_nat_mul]; ring
  have hsum :
      HasSum (fun q : ℕ ↦
        ∑ k ∈ Finset.range (j + 1),
          ((-1 : ℝ) ^ (j - k) * (j.choose k : ℝ) / (j.factorial : ℝ)) *
            (((k : ℝ) * z) ^ q / (q.factorial : ℝ)))
        ((Real.exp z - 1) ^ j / (j.factorial : ℝ)) := by
    rw [hexp_pow]
    exact hasSum_sum fun k _ ↦ (real_hasSum_exp ((k : ℝ) * z)).mul_left _
  refine hsum.congr_fun fun q ↦ ?_
  have hjne : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  symm
  calc (∑ k ∈ Finset.range (j + 1),
          ((-1 : ℝ) ^ (j - k) * (j.choose k : ℝ) / (j.factorial : ℝ)) *
            (((k : ℝ) * z) ^ q / (q.factorial : ℝ)))
      = ((∑ k ∈ Finset.range (j + 1),
            (-1 : ℝ) ^ (j - k) * (j.choose k : ℝ) * (k : ℝ) ^ q) / (j.factorial : ℝ)) *
          (z ^ q / (q.factorial : ℝ)) := by
        rw [Finset.sum_div, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow]; ring
    _ = (Nat.stirlingSecond q j : ℝ) * (z ^ q / (q.factorial : ℝ)) := by
        rw [sum_neg_one_pow_choose_mul_pow, mul_div_cancel_left₀ _ hjne]

/-- Touchard exponential generating function for Stirling numbers of the second kind
(`lem:stirling_second_kind`, equation `\eqref{eqn:stirlingnumber_thirdeq}`): for `M, z ≥ 0`,
`∑_{q ≥ 0} (∑_{j=0}^q S(q, j) M^j) z^q / q! = exp(M * (exp z - 1))`. -/
theorem hasSum_stirlingSecond_mul_pow_div_factorial (M z : ℝ) (hM : 0 ≤ M) (hz : 0 ≤ z) :
    HasSum
      (fun q : ℕ ↦
        (∑ j ∈ Finset.range (q + 1), (Nat.stirlingSecond q j : ℝ) * M ^ j) *
          (z ^ q / (q.factorial : ℝ)))
      (Real.exp (M * (Real.exp z - 1))) := by
  let f : ℕ → ℕ → ℝ := fun q j ↦
    (Nat.stirlingSecond q j : ℝ) * M ^ j * (z ^ q / (q.factorial : ℝ))
  let g : ℕ → ℝ := fun j ↦ (M * (Real.exp z - 1)) ^ j / (j.factorial : ℝ)
  let h : ℕ → ℝ := fun q ↦ ∑ j ∈ Finset.range (q + 1), f q j
  have hf_nn : ∀ q j, 0 ≤ f q j := fun q j ↦ by dsimp only [f]; positivity
  have hg_nn : ∀ j, 0 ≤ g j := fun j ↦ by
    dsimp only [g]
    have h1 : 0 ≤ Real.exp z - 1 := sub_nonneg.mpr (Real.one_le_exp hz)
    positivity
  have hcol : ∀ j, HasSum (fun q ↦ f q j) (g j) := fun j ↦ by
    have h1 : HasSum (fun q ↦ M ^ j * ((Nat.stirlingSecond q j : ℝ) * (z ^ q / (q.factorial : ℝ))))
        (M ^ j * ((Real.exp z - 1) ^ j / (j.factorial : ℝ))) :=
      (hasSum_stirlingSecond_col j z).mul_left (M ^ j)
    have h2 : HasSum (fun q ↦ f q j) (M ^ j * ((Real.exp z - 1) ^ j / (j.factorial : ℝ))) :=
      h1.congr_fun fun q ↦ by dsimp only [f]; ring
    rwa [show M ^ j * ((Real.exp z - 1) ^ j / (j.factorial : ℝ)) = g j by
      dsimp only [g]; rw [mul_pow]; ring] at h2
  have hrow : HasSum g (Real.exp (M * (Real.exp z - 1))) := real_hasSum_exp (M * (Real.exp z - 1))
  have hh_eq : ∀ q,
      (∑ j ∈ Finset.range (q + 1), (Nat.stirlingSecond q j : ℝ) * M ^ j) *
        (z ^ q / (q.factorial : ℝ)) = h q := fun q ↦ by
    dsimp only [h, f]; rw [Finset.sum_mul]
  simp_rw [hh_eq]
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun q ↦ Finset.sum_nonneg fun j _ ↦ hf_nn q j)]
  let S : ℕ → ℝ := fun N ↦ ∑ q ∈ Finset.range N, h q
  have hS_mono : Monotone S := monotone_nat_of_le_succ fun N ↦ by
    dsimp only [S]; rw [Finset.sum_range_succ]
    have hN : 0 ≤ h N := Finset.sum_nonneg fun j _ ↦ hf_nn N j
    linarith
  have hS_le : ∀ N, S N ≤ Real.exp (M * (Real.exp z - 1)) := fun N ↦
    calc S N
        ≤ ∑ q ∈ Finset.range N, ∑ j ∈ Finset.range N, f q j :=
          Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hq)))
            (fun j _ _ ↦ hf_nn q j)
      _ = ∑ j ∈ Finset.range N, ∑ q ∈ Finset.range N, f q j := Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.range N, g j := Finset.sum_le_sum fun j _ ↦
          sum_le_hasSum (Finset.range N) (fun q _ ↦ hf_nn q j) (hcol j)
      _ ≤ Real.exp (M * (Real.exp z - 1)) :=
          sum_le_hasSum (Finset.range N) (fun j _ ↦ hg_nn j) hrow
  have hS_bdd : BddAbove (Set.range S) := ⟨Real.exp (M * (Real.exp z - 1)), by
    rintro _ ⟨N, rfl⟩; exact hS_le N⟩
  have hS_tend : Tendsto S atTop (nhds (⨆ N, S N)) := tendsto_atTop_ciSup hS_mono hS_bdd
  have hle_sup : Real.exp (M * (Real.exp z - 1)) ≤ ⨆ N, S N := by
    refine le_of_tendsto ((hasSum_iff_tendsto_nat_of_nonneg hg_nn _).mp hrow)
      (Eventually.of_forall fun J ↦ ?_)
    have hsumJ :
        HasSum (fun q ↦ ∑ j ∈ Finset.range J, f q j) (∑ j ∈ Finset.range J, g j) :=
      hasSum_sum fun j _ ↦ hcol j
    have htendJ := (hasSum_iff_tendsto_nat_of_nonneg
      (fun q ↦ Finset.sum_nonneg fun j _ ↦ hf_nn q j) _).mp hsumJ
    refine le_of_tendsto htendJ (Eventually.of_forall fun N ↦ ?_)
    have hleN : (∑ q ∈ Finset.range N, ∑ j ∈ Finset.range J, f q j) ≤ S N := by
      refine Finset.sum_le_sum fun q _ ↦ ?_
      have hsub : (∑ j ∈ Finset.range J, f q j) =
          ∑ j ∈ (Finset.range J).filter (fun j ↦ j ≤ q), f q j := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_
        have hgt : q < j := by
          simp only [Finset.mem_filter, not_and, not_le] at hnot; exact hnot hj
        dsimp only [f]; rw [Nat.stirlingSecond_eq_zero_of_lt hgt]; simp
      rw [hsub]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ ↦ hf_nn q j)
      exact fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
    exact hleN.trans (le_ciSup hS_bdd N)
  rwa [le_antisymm (ciSup_le hS_le) hle_sup] at hS_tend

end GeneratingFunction

/-! ### 2. Explicit Stirling Bounds -/

section StirlingBounds

private lemma two_mul_le_log_add_sub_log_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * u ≤ Real.log (1 + u) - Real.log (1 - u) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hderiv : ∀ t ∈ Set.Ioo 0 u, HasDerivAt g (1 / (1 + t) - -1 / (1 - t) - 2) t := by
    intro t ht
    have h1 : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa [one_div] using ((hasDerivAt_id' t).const_add 1).log (by linarith [ht.1])
    have h2 : HasDerivAt (fun x ↦ Real.log (1 - x)) (-1 / (1 - t)) t := by
      simpa [neg_div, one_div] using ((hasDerivAt_id' t).const_sub 1).log (by linarith [ht.2])
    have h3 : HasDerivAt (fun x ↦ 2 * x) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
    exact (h1.sub h2).sub h3
  have hmono : MonotoneOn g (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
    · refine ((ContinuousOn.sub ?_ ?_).sub (continuous_const.mul continuous_id).continuousOn)
      · exact ContinuousOn.log (continuousOn_const.add continuousOn_id) fun t ht ↦ by
          linarith [ht.1]
      · exact ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun t ht ↦ by
          linarith [ht.2]
    · intro t ht; rw [interior_Icc] at ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      rw [(hderiv t ht).deriv]
      have hp1 : 0 < 1 + t := by linarith [ht.1]
      have hp2 : 0 < 1 - t := by linarith [ht.2]
      rw [show 1 / (1 + t) - -1 / (1 - t) - 2 = 2 * t ^ 2 / ((1 + t) * (1 - t)) by
        field_simp [hp1.ne', hp2.ne']; ring]
      positivity
  have h0u := hmono (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
  dsimp only [g] at h0u
  simp only [add_zero, sub_zero, Real.log_one, mul_zero] at h0u
  linarith

private lemma factorial_le_exp_mul_sqrt_mul_div_exp_pow {s : ℕ} (hs : 1 ≤ s) :
    (s.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt s * ((s : ℝ) / Real.exp 1) ^ s := by
  induction s, hs using Nat.le_induction with
  | base => simp [Real.exp_ne_zero]
  | succ n hn ih =>
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    let u : ℝ := 1 / (2 * (n : ℝ) + 1)
    have hlog_ge := two_mul_le_log_add_sub_log_sub (u := u) (by positivity)
      (by dsimp only [u]; rw [div_lt_one (by linarith)]; linarith)
    have hratio : (1 + u) / (1 - u) = ((n : ℝ) + 1) / (n : ℝ) := by
      dsimp only [u]; field_simp [(by linarith : 2 * (n : ℝ) + 1 ≠ 0), hn0.ne']; ring
    have h1_le : (1 : ℝ) ≤ ((n : ℝ) + 1 / 2) * Real.log (((n : ℝ) + 1) / (n : ℝ)) := by
      rw [← hratio, Real.log_div (by dsimp only [u]; positivity)
        (sub_pos.mpr (by dsimp only [u]; rw [div_lt_one (by linarith)]; linarith)).ne']
      have hmul := mul_le_mul_of_nonneg_left hlog_ge (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1 / 2)
      have heq : ((n : ℝ) + 1 / 2) * (2 * u) = 1 := by
        dsimp only [u]; field_simp [(by linarith : 2 * (n : ℝ) + 1 ≠ 0)]
      linarith
    have hexp_le : Real.exp 1 ≤ (((n : ℝ) + 1) / (n : ℝ)) ^ ((n : ℝ) + 1 / 2) := by
      rw [← Real.exp_log (Real.rpow_pos_of_pos (div_pos hn1 hn0) _),
        Real.log_rpow (div_pos hn1 hn0)]
      exact Real.exp_le_exp.mpr h1_le
    have hpow_le : Real.exp 1 * Real.sqrt n * (n : ℝ) ^ n ≤
        Real.sqrt ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ n := by
      rw [Real.rpow_add (div_pos hn1 hn0), Real.rpow_natCast, ← Real.sqrt_eq_rpow,
        Real.sqrt_div hn1.le, div_pow] at hexp_le
      have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
      have hmul := mul_le_mul_of_nonneg_right hexp_le (mul_pos (pow_pos hn0 n) hsqrt_pos).le
      have hrhs :
          ((n : ℝ) + 1) ^ n / (n : ℝ) ^ n * (Real.sqrt ((n : ℝ) + 1) / Real.sqrt n) *
            ((n : ℝ) ^ n * Real.sqrt n) = Real.sqrt ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ n := by
        field_simp [(pow_pos hn0 n).ne', hsqrt_pos.ne']
      linarith
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc ((n : ℝ) + 1) * (n.factorial : ℝ)
        ≤ ((n : ℝ) + 1) * (Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n) :=
          mul_le_mul_of_nonneg_left ih hn1.le
      _ = ((n : ℝ) + 1) * (Real.exp 1 * Real.sqrt n * (n : ℝ) ^ n) / (Real.exp 1) ^ n := by
          rw [div_pow]; ring
      _ ≤ ((n : ℝ) + 1) * (Real.sqrt ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ n) / (Real.exp 1) ^ n :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hn1.le) (by positivity)
      _ = Real.exp 1 * Real.sqrt ((n : ℝ) + 1) * (((n : ℝ) + 1) / Real.exp 1) ^ (n + 1) := by
          rw [div_pow, pow_succ, pow_succ]; field_simp [(Real.exp_pos 1).ne']

private lemma stirlingSecond_small_le {s t : ℕ} (hs3 : 3 ≤ s) (hs10 : s ≤ 10)
    (ht1 : 1 ≤ t) (hts : t ≤ s) :
    (Nat.stirlingSecond s t : ℝ) ≤ ((s : ℝ) / Real.log s) ^ s := by
  have hst34 : ∀ s ∈ Finset.Icc 3 4, ∀ t ∈ Finset.Icc 1 s,
      3 ^ s * Nat.stirlingSecond s t ≤ (2 * s) ^ s := by decide
  have hst510 : ∀ s ∈ Finset.Icc 5 10, ∀ t ∈ Finset.Icc 1 s,
      5 ^ s * Nat.stirlingSecond s t ≤ (2 * s) ^ s := by decide
  have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hlogs_pos : 0 < Real.log (s : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < s))
  have he := Real.exp_one_gt_d9
  by_cases hs4 : s ≤ 4
  · have hlog_lt : Real.log (s : ℝ) ≤ 3 / 2 := by
      have hpow : (s : ℝ) ^ 2 ≤ (Real.exp 1) ^ 3 := by
        have hsR : (s : ℝ) ≤ 4 := by exact_mod_cast hs4
        nlinarith [sq_nonneg (Real.exp 1)]
      have h1 := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow, Real.log_exp] at h1; push_cast at h1; linarith
    have hnat := hst34 s (Finset.mem_Icc.mpr ⟨hs3, hs4⟩) t (Finset.mem_Icc.mpr ⟨ht1, hts⟩)
    have hreal : (Nat.stirlingSecond s t : ℝ) ≤ (2 * (s : ℝ) / 3) ^ s := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      have hcast : ((3 ^ s * Nat.stirlingSecond s t : ℕ) : ℝ) ≤ (((2 * s) ^ s : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast; linarith
    refine hreal.trans (pow_le_pow_left₀ (by positivity) ?_ s)
    rw [div_le_div_iff₀ (by norm_num) hlogs_pos]; nlinarith
  · have hlog_lt : Real.log (s : ℝ) ≤ 5 / 2 := by
      have hpow : (s : ℝ) ^ 2 ≤ (Real.exp 1) ^ 5 := by
        have hsR : (s : ℝ) ≤ 10 := by exact_mod_cast hs10
        have he2 : (7.38 : ℝ) ≤ (Real.exp 1) ^ 2 := by nlinarith
        have he4 : (54.4 : ℝ) ≤ (Real.exp 1) ^ 4 := by nlinarith
        have he5 : (147 : ℝ) ≤ (Real.exp 1) ^ 5 := by rw [pow_succ]; nlinarith
        nlinarith
      have h1 := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow, Real.log_exp] at h1; push_cast at h1; linarith
    have hnat := hst510 s (Finset.mem_Icc.mpr ⟨by omega, hs10⟩) t (Finset.mem_Icc.mpr ⟨ht1, hts⟩)
    have hreal : (Nat.stirlingSecond s t : ℝ) ≤ (2 * (s : ℝ) / 5) ^ s := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      have hcast : ((5 ^ s * Nat.stirlingSecond s t : ℕ) : ℝ) ≤ (((2 * s) ^ s : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast; linarith
    refine hreal.trans (pow_le_pow_left₀ (by positivity) ?_ s)
    rw [div_le_div_iff₀ (by norm_num) hlogs_pos]; nlinarith

/-- Explicit upper bound for Stirling numbers of the second kind (`lem:stirling_second_kind`,
equation `\eqref{eqn:stirlingnumber_firsteq}`): `{s \atop t} ≤ (s / log s)^s` for `s ≥ 3` and
`1 ≤ t ≤ s`. -/
theorem stirlingSecond_le_div_log_pow {s t : ℕ} (hs : 3 ≤ s) (ht1 : 1 ≤ t) (hts : t ≤ s) :
    (Nat.stirlingSecond s t : ℝ) ≤ ((s : ℝ) / Real.log s) ^ s := by
  by_cases hs10 : s ≤ 10
  · exact stirlingSecond_small_le hs hs10 ht1 hts
  have hsR : (11 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 11 ≤ s)
  have hs0 : (0 : ℝ) < (s : ℝ) := by linarith
  have hlogs_pos : 0 < Real.log (s : ℝ) := Real.log_pos (by linarith)
  let z : ℝ := (2 / 3 : ℝ) * Real.log (s : ℝ)
  have hz_pos : 0 < z := by dsimp only [z]; positivity
  have hS_le : (Nat.stirlingSecond s t : ℝ) ≤
      (s.factorial : ℝ) / z ^ s * Real.exp (Real.exp z - 1) := by
    have hhas := hasSum_stirlingSecond_mul_pow_div_factorial 1 z zero_le_one hz_pos.le
    have hle_sum := le_hasSum hhas s fun q _ ↦ by positivity
    have hinner : (Nat.stirlingSecond s t : ℝ) ≤
        ∑ j ∈ Finset.range (s + 1), (Nat.stirlingSecond s j : ℝ) * 1 ^ j := by
      simpa only [one_pow, mul_one] using
        Finset.single_le_sum (f := fun j ↦ (Nat.stirlingSecond s j : ℝ))
          (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hts))
    have hterm : (Nat.stirlingSecond s t : ℝ) * (z ^ s / (s.factorial : ℝ)) ≤
        Real.exp (Real.exp z - 1) := by
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right hinner (by positivity)).trans hle_sum
    have hfac_pos : (0 : ℝ) < (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hz_pos s)]
    have hmul := mul_le_mul_of_nonneg_right hterm hfac_pos.le
    have hsimp : (Nat.stirlingSecond s t : ℝ) * (z ^ s / (s.factorial : ℝ)) * (s.factorial : ℝ) =
        (Nat.stirlingSecond s t : ℝ) * z ^ s := by field_simp [hfac_pos.ne']
    linarith
  have hfac := factorial_le_exp_mul_sqrt_mul_div_exp_pow (by omega : 1 ≤ s)
  have hexpz : Real.exp z = (s : ℝ) ^ (2 / 3 : ℝ) := by
    dsimp only [z]; rw [Real.rpow_def_of_pos hs0, mul_comm]
  have hpref :
      Real.sqrt s * Real.exp ((s : ℝ) ^ (2 / 3 : ℝ)) * ((3 / 2 : ℝ) / Real.exp 1) ^ s ≤ 1 := by
    rw [← Real.log_le_log_iff (by positivity) zero_lt_one, Real.log_one,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt hs0.le, Real.log_exp, Real.log_pow,
      Real.log_div (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
    have hlog32 : Real.log (3 / 2 : ℝ) ≤ 3 / 7 := by
      have hpow : (3 / 2 : ℝ) ^ 7 ≤ (Real.exp 1) ^ 3 := by
        have he := Real.exp_one_gt_d9
        have he2 : (7.38 : ℝ) ≤ (Real.exp 1) ^ 2 := by nlinarith
        have he3 : (20 : ℝ) ≤ (Real.exp 1) ^ 3 := by rw [pow_succ]; nlinarith
        norm_num at *; linarith
      have h1 := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow, Real.log_exp] at h1; push_cast at h1; linarith
    let u : ℝ := (s : ℝ) ^ (1 / 3 : ℝ)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hs0 _
    have hu3 : u ^ 3 = (s : ℝ) := by
      dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
    have hu2 : u ^ 2 = (s : ℝ) ^ (2 / 3 : ℝ) := by
      dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
    have hu_ge : (11 / 5 : ℝ) ≤ u := by
      by_contra hlt; push Not at hlt
      have h3 := pow_lt_pow_left₀ hlt hu_pos.le (by norm_num : 3 ≠ 0)
      rw [hu3] at h3; norm_num at h3; linarith
    have hlog_u : Real.log (s : ℝ) ≤ 3 * Real.log 2 + (3 / 2 : ℝ) * u - 3 := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hu_pos (by norm_num : (0 : ℝ) < 2))
      rw [Real.log_div hu_pos.ne' (by norm_num)] at h1
      have h2 : Real.log (s : ℝ) = 3 * Real.log u := by
        rw [← hu3, Real.log_pow]; push_cast; ring
      linarith
    have hlog2 := Real.log_two_lt_d9
    have hpoly : (3 / 4 : ℝ) * u - 9 / 20 + u ^ 2 ≤ (4 / 7 : ℝ) * u ^ 3 := by
      nlinarith [sq_nonneg (u - 11 / 5), mul_nonneg (by linarith : 0 ≤ u - 11 / 5)
        (sq_nonneg (u - 11 / 5))]
    rw [← hu2]
    have hprod_le : (s : ℝ) * (Real.log (3 / 2 : ℝ) - 1) ≤ -(4 / 7 : ℝ) * u ^ 3 := by
      rw [hu3]; nlinarith
    linarith
  calc (Nat.stirlingSecond s t : ℝ)
      ≤ (s.factorial : ℝ) / z ^ s * Real.exp (Real.exp z - 1) := hS_le
    _ ≤ (Real.exp 1 * Real.sqrt s * ((s : ℝ) / Real.exp 1) ^ s) / z ^ s *
          Real.exp (Real.exp z - 1) := by gcongr
    _ = (Real.sqrt s * Real.exp ((s : ℝ) ^ (2 / 3 : ℝ)) * ((3 / 2 : ℝ) / Real.exp 1) ^ s) *
          ((s : ℝ) / Real.log s) ^ s := by
        rw [hexpz, Real.exp_sub]; dsimp only [z]
        simp only [div_pow, mul_pow]
        field_simp [(Real.exp_pos 1).ne', hlogs_pos.ne']
    _ ≤ 1 * ((s : ℝ) / Real.log s) ^ s := mul_le_mul_of_nonneg_right hpref (by positivity)
    _ = ((s : ℝ) / Real.log s) ^ s := one_mul _

/-- Combined statement of Lemma `\label{lem:stirling_second_kind}` in
`main__1_.tex` (v3). -/
theorem stirling_second_kind_bounds :
    (∀ {s t : ℕ}, 3 ≤ s → 1 ≤ t → t ≤ s →
      (Nat.stirlingSecond s t : ℝ) ≤ ((s : ℝ) / Real.log s) ^ s) ∧
    (∀ (M z : ℝ), 0 ≤ M → 0 ≤ z →
      HasSum
        (fun q : ℕ ↦
          (∑ j ∈ Finset.range (q + 1), (Nat.stirlingSecond q j : ℝ) * M ^ j) *
            (z ^ q / (q.factorial : ℝ)))
        (Real.exp (M * (Real.exp z - 1)))) :=
  ⟨fun hs ht1 hts ↦ stirlingSecond_le_div_log_pow hs ht1 hts,
   hasSum_stirlingSecond_mul_pow_div_factorial⟩

/-- Touchard finite upper bound: for `q ≥ 1` and `M > 0`,
`∑_{j=1}^q S(q, j) M^j ≤ (e * (M + q))^q`. -/
theorem sum_stirlingSecond_mul_pow_le {q : ℕ} (hq : 1 ≤ q) {M : ℝ} (hM : 0 < M) :
    ∑ j ∈ Finset.Icc 1 q, (Nat.stirlingSecond q j : ℝ) * M ^ j ≤
      (Real.exp 1 * (M + (q : ℝ))) ^ q := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let z : ℝ := (q : ℝ) / (M + (q : ℝ))
  have hz_pos : 0 < z := by dsimp only [z]; positivity
  have hz_lt1 : z < 1 := by dsimp only [z]; rw [div_lt_one (by linarith)]; linarith
  have hexp_le : Real.exp z ≤ (1 - z)⁻¹ := by
    have h2 : Real.exp z * (1 - z) ≤ 1 := by
      calc Real.exp z * (1 - z)
          ≤ Real.exp z * Real.exp (-z) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-z)]) (Real.exp_pos z).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [← one_div, le_div_iff₀ (by linarith)]; linarith
  have hMexp : M * (Real.exp z - 1) ≤ (q : ℝ) := by
    have hsub : Real.exp z - 1 ≤ z / (1 - z) := by
      rw [show z / (1 - z) = (1 - z)⁻¹ - 1 by field_simp [(by linarith : 1 - z ≠ 0)]; ring]
      linarith
    have hratio : M * (z / (1 - z)) = (q : ℝ) := by
      dsimp only [z]; field_simp [(by linarith : M + (q : ℝ) ≠ 0), hM.ne']; ring
    linarith [mul_le_mul_of_nonneg_left hsub hM.le]
  have hhas := hasSum_stirlingSecond_mul_pow_div_factorial M z hM.le hz_pos.le
  have hterm := le_hasSum hhas q fun n _ ↦ by positivity
  have hIcc_le :
      (∑ j ∈ Finset.Icc 1 q, (Nat.stirlingSecond q j : ℝ) * M ^ j) ≤
        ∑ j ∈ Finset.range (q + 1), (Nat.stirlingSecond q j : ℝ) * M ^ j :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2))
      (fun _ _ _ ↦ by positivity)
  have hfac_pos : (0 : ℝ) < (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
  have hfac_le : (q.factorial : ℝ) ≤ (q : ℝ) ^ q := by exact_mod_cast Nat.factorial_le_pow q
  have hmul_le :
      (∑ j ∈ Finset.Icc 1 q, (Nat.stirlingSecond q j : ℝ) * M ^ j) ≤
        (q.factorial : ℝ) / z ^ q * Real.exp (M * (Real.exp z - 1)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hz_pos q)]
    have h1 := (mul_le_mul_of_nonneg_right hIcc_le (by positivity)).trans hterm
    have h2 := mul_le_mul_of_nonneg_right h1 hfac_pos.le
    have hsimp :
        (∑ j ∈ Finset.Icc 1 q, (Nat.stirlingSecond q j : ℝ) * M ^ j) *
            (z ^ q / (q.factorial : ℝ)) * (q.factorial : ℝ) =
          (∑ j ∈ Finset.Icc 1 q, (Nat.stirlingSecond q j : ℝ) * M ^ j) * z ^ q := by
      field_simp [hfac_pos.ne']
    linarith
  calc ∑ j ∈ Finset.Icc 1 q, (Nat.stirlingSecond q j : ℝ) * M ^ j
      ≤ (q.factorial : ℝ) / z ^ q * Real.exp (M * (Real.exp z - 1)) := hmul_le
    _ ≤ ((q : ℝ) ^ q / z ^ q) * Real.exp (q : ℝ) :=
        mul_le_mul (div_le_div_of_nonneg_right hfac_le (by positivity))
          (Real.exp_le_exp.mpr hMexp) (Real.exp_pos _).le (by positivity)
    _ = (Real.exp 1 * (M + (q : ℝ))) ^ q := by
        dsimp only [z]; rw [div_pow, mul_pow, ← Real.exp_nat_mul, mul_one]
        field_simp [(pow_pos hq0 q).ne']

end StirlingBounds

/-! ### 3. Combinatorial Moment Expansions and Partition Bounds -/

section MomentExpansions

/-- Expansion of the `s`-th power of an indicator sum over a finset `S` into `j`-element subset
indicators weighted by `S(s, j) * j!`. -/
theorem sum_indicator_pow_eq_stirlingSecond {α : Type*} (S : Finset α)
    (P : α → Prop) [DecidablePred P] {s : ℕ} (hs : 1 ≤ s) :
    (∑ a ∈ S, if P a then (1 : ℝ) else 0) ^ s =
      ∑ j ∈ Finset.Icc 1 s, (Nat.stirlingSecond s j : ℝ) * (j.factorial : ℝ) *
        ∑ T ∈ S.powersetCard j, if ∀ a ∈ T, P a then (1 : ℝ) else 0 := by
  classical
  let A : Finset α := S.filter P
  have hlhs : (∑ a ∈ S, if P a then (1 : ℝ) else 0) = (A.card : ℝ) := by simp [A]
  have hsub : ∀ j : ℕ,
      (∑ T ∈ S.powersetCard j, if ∀ a ∈ T, P a then (1 : ℝ) else 0) = (A.card.choose j : ℝ) := by
    intro j
    rw [← Finset.card_powersetCard, Finset.sum_boole]
    congr 1; congr 1; ext T
    simp only [A, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff]
    exact ⟨fun ⟨⟨hsub, hcard⟩, hP⟩ ↦ ⟨fun a ha ↦ ⟨hsub ha, hP a ha⟩, hcard⟩,
      fun ⟨hsub, hcard⟩ ↦ ⟨⟨fun a ha ↦ (hsub ha).1, hcard⟩, fun a ha ↦ (hsub ha).2⟩⟩
  rw [hlhs]; simp_rw [hsub]
  have hnat : A.card ^ s =
      ∑ j ∈ Finset.Icc 1 s, Nat.stirlingSecond s j * j.factorial * A.card.choose j := by
    rw [Nat.pow_eq_sum_stirlingSecond_mul_descFactorial A.card s]
    have hsplit : Finset.range (s + 1) = insert 0 (Finset.Icc 1 s) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    rw [Nat.stirlingSecond_succ_zero, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.descFactorial_eq_factorial_mul_choose,
      mul_assoc]
  exact_mod_cast hnat

/-- Exponential generating function bound for multinomial partition sums: if `W ≥ 0`, `z > 0`, and
`∑_{m ≥ 1} W(m) z^m / m! ≤ B`, then the multinomial sum over all positive compositions of `s` is
bounded by `(s! / z^s) * exp B`. -/
theorem sum_partition_weight_le {s : ℕ} (_hs : 1 ≤ s) {W : ℕ → ℝ} (hW : ∀ m, 0 ≤ W m)
    {z B : ℝ} (hz : 0 < z)
    (hsum : Summable (fun m : ℕ ↦ W (m + 1) * z ^ (m + 1) / ((m + 1).factorial : ℝ)))
    (hB : ∑' m : ℕ, W (m + 1) * z ^ (m + 1) / ((m + 1).factorial : ℝ) ≤ B) :
    ∑ r ∈ Finset.Icc 1 s,
      ((r.factorial : ℝ)⁻¹ *
        ∑ b ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 s).filter
            (fun b ↦ ∑ i : Fin r, b i = s),
          ((s.factorial : ℝ) / ∏ i : Fin r, ((b i).factorial : ℝ)) *
            ∏ i : Fin r, W (b i)) ≤
      (s.factorial : ℝ) / z ^ s * Real.exp B := by
  let g : ℕ → ℝ := fun m ↦ W m * z ^ m / (m.factorial : ℝ)
  have hg_nn : ∀ m, 0 ≤ g m := fun m ↦ by dsimp only [g]; have := hW m; positivity
  have hB_nn : 0 ≤ B := (tsum_nonneg fun m ↦ hg_nn (m + 1)).trans hB
  have hfac_pos : (0 : ℝ) < (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
  have hzs_pos : 0 < z ^ s := pow_pos hz s
  have hscaled :
      (z ^ s / (s.factorial : ℝ)) *
        ∑ r ∈ Finset.Icc 1 s,
          ((r.factorial : ℝ)⁻¹ *
            ∑ b ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 s).filter
                (fun b ↦ ∑ i : Fin r, b i = s),
              ((s.factorial : ℝ) / ∏ i : Fin r, ((b i).factorial : ℝ)) *
                ∏ i : Fin r, W (b i)) ≤ Real.exp B := by
    rw [Finset.mul_sum]
    have hinner_le : ∀ r ∈ Finset.Icc 1 s,
        (z ^ s / (s.factorial : ℝ)) *
          ((r.factorial : ℝ)⁻¹ *
            ∑ b ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 s).filter
                (fun b ↦ ∑ i : Fin r, b i = s),
              ((s.factorial : ℝ) / ∏ i : Fin r, ((b i).factorial : ℝ)) *
                ∏ i : Fin r, W (b i)) ≤ B ^ r / (r.factorial : ℝ) := by
      intro r _
      rw [mul_left_comm, Finset.mul_sum]
      have hterm_eq : ∀ b ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 s).filter
          (fun b ↦ ∑ i : Fin r, b i = s),
          (z ^ s / (s.factorial : ℝ)) *
            (((s.factorial : ℝ) / ∏ i : Fin r, ((b i).factorial : ℝ)) * ∏ i : Fin r, W (b i)) =
          ∏ i : Fin r, g (b i) := by
        intro b hb
        have hprod_z : ∏ i : Fin r, z ^ b i = z ^ s := by
          rw [Finset.prod_pow_eq_pow_sum, (Finset.mem_filter.mp hb).2]
        have hprod_fac : (∏ i : Fin r, ((b i).factorial : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ ↦ by exact_mod_cast Nat.factorial_ne_zero (b i)
        dsimp only [g]; rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, hprod_z]
        field_simp [hfac_pos.ne', hprod_fac]
      rw [Finset.sum_congr rfl hterm_eq]
      have hdrop :
          (∑ b ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 s).filter
              (fun b ↦ ∑ i : Fin r, b i = s), ∏ i : Fin r, g (b i)) ≤
            (∑ m ∈ Finset.Icc 1 s, g m) ^ r :=
        calc _ ≤ ∑ b ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 1 s), ∏ i : Fin r, g (b i) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hg_nn _)
          _ = ∏ _i : Fin r, ∑ m ∈ Finset.Icc 1 s, g m := (Finset.prod_univ_sum _ _).symm
          _ = (∑ m ∈ Finset.Icc 1 s, g m) ^ r := by simp
      have hIcc_le_B : ∑ m ∈ Finset.Icc 1 s, g m ≤ B := by
        have hshift : ∑ m ∈ Finset.Icc 1 s, g m = ∑ m ∈ Finset.range s, g (m + 1) :=
          Finset.sum_bij (fun m _ ↦ m - 1)
            (fun m hm ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
            (fun m₁ hm₁ m₂ hm₂ h ↦ by
              have := Finset.mem_Icc.mp hm₁; have := Finset.mem_Icc.mp hm₂; omega)
            (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hm⟩, by omega⟩)
            (fun m hm ↦ by have := Finset.mem_Icc.mp hm; rw [show m - 1 + 1 = m by omega])
        rw [hshift]
        exact (hsum.sum_le_tsum (Finset.range s) (fun m _ ↦ hg_nn (m + 1))).trans hB
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left
        (hdrop.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun m _ ↦ hg_nn m) hIcc_le_B r))
        (by positivity)
    exact (Finset.sum_le_sum hinner_le).trans
      (sum_le_hasSum (Finset.Icc 1 s) (fun r _ ↦ by positivity) (real_hasSum_exp B))
  rw [div_mul_eq_mul_div, le_div_iff₀ hzs_pos]
  have hmul := mul_le_mul_of_nonneg_left hscaled hfac_pos.le
  have hsimp : (s.factorial : ℝ) * (z ^ s / (s.factorial : ℝ)) = z ^ s := by
    field_simp [hfac_pos.ne']
  rw [← mul_assoc, hsimp, mul_comm] at hmul; linarith

private lemma pow_sum_eq_sum_injective_multinomial {S : Finset ℕ} (a : ℕ → ℝ) {s : ℕ}
    (hs : 1 ≤ s) :
    (∑ p ∈ S, a p) ^ s =
      ∑ r ∈ Finset.Icc 1 s,
        ((r.factorial : ℝ)⁻¹ *
          ∑ b ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 s).filter
              (fun b ↦ ∑ i : Fin r, b i = s),
            ((s.factorial : ℝ) / ∏ i : Fin r, ((b i).factorial : ℝ)) *
              ∑ pvec ∈ (Fintype.piFinset fun _ : Fin r ↦ S).filter Function.Injective,
                ∏ i : Fin r, (a (pvec i)) ^ (b i)) := by
  classical
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  let supp : (ℕ → ℕ) → Finset ℕ := fun k ↦ S.filter (fun p ↦ k p ≠ 0)
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 s) (g := fun k ↦ (supp k).card)
      (fun k hk ↦ by
        have hksum : ∑ p ∈ S, k p = s := (Finset.mem_piAntidiag.mp hk).1
        refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · by_contra hle; push Not at hle
          have hemp : supp k = ∅ := Finset.card_eq_zero.mp (by omega)
          have h0 : ∑ p ∈ S, k p = 0 := Finset.sum_eq_zero fun p hp ↦ by
            by_contra hne
            exact Finset.notMem_empty p (hemp ▸ Finset.mem_filter.mpr ⟨hp, hne⟩)
          omega
        · calc (supp k).card = ∑ _p ∈ supp k, 1 := by simp
            _ ≤ ∑ p ∈ supp k, k p := Finset.sum_le_sum fun p hp ↦
                Nat.pos_of_ne_zero (Finset.mem_filter.mp hp).2
            _ ≤ ∑ p ∈ S, k p := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            _ = s := hksum)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hr_fac_ne : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  rw [eq_inv_mul_iff_mul_eq₀ hr_fac_ne]
  let B_r := (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 s).filter (fun b ↦ ∑ i : Fin r, b i = s)
  let P_r := (Fintype.piFinset fun _ : Fin r ↦ S).filter Function.Injective
  let K_r := (Finset.piAntidiag S s).filter (fun k ↦ (supp k).card = r)
  let toMulti : (Fin r → ℕ) × (Fin r → ℕ) → (ℕ → ℕ) :=
    fun x p ↦ ∑ i : Fin r, if x.2 i = p then x.1 i else 0
  have htoMulti_apply : ∀ (b pvec : Fin r → ℕ), Function.Injective pvec → ∀ i : Fin r,
      toMulti (b, pvec) (pvec i) = b i := fun b pvec hinj i ↦ by
    dsimp only [toMulti]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ ite_eq_right (fun h ↦ hji (hinj h)))
      (fun hi ↦ absurd (Finset.mem_univ i) hi), ite_eq_left rfl]
  have htoMulti_zero : ∀ (b pvec : Fin r → ℕ) {p : ℕ}, p ∉ Finset.univ.image pvec →
      toMulti (b, pvec) p = 0 := fun b pvec p hp ↦
    Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦
      hp (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
  have hmaps : ∀ x ∈ B_r ×ˢ P_r, toMulti x ∈ K_r := by
    rintro ⟨b, pvec⟩ hx
    rcases Finset.mem_product.mp hx with ⟨hb, hp⟩
    rcases Finset.mem_filter.mp hp with ⟨hpS, hp_inj⟩
    have hb1 : ∀ i, 1 ≤ b i := fun i ↦
      (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hb).1 i)).1
    have himg_sub : Finset.univ.image pvec ⊆ S := fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; exact Fintype.mem_piFinset.mp hpS i
    have hsupp_eq : supp (toMulti (b, pvec)) = Finset.univ.image pvec := by
      ext y; simp only [supp, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, hne⟩
        by_contra hnot
        exact hne (htoMulti_zero b pvec (by simpa using hnot))
      · rintro ⟨i, rfl⟩
        exact ⟨Fintype.mem_piFinset.mp hpS i,
          by rw [htoMulti_apply b pvec hp_inj i]; exact Nat.ne_of_gt (hb1 i)⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [← Finset.sum_subset himg_sub (fun y _ hy ↦ htoMulti_zero b pvec hy),
        Finset.sum_image (fun _ _ _ _ h ↦ hp_inj h)]
      simpa only [htoMulti_apply b pvec hp_inj] using (Finset.mem_filter.mp hb).2
    · intro y hy
      by_contra hnot
      exact hy (htoMulti_zero b pvec fun h ↦ hnot (himg_sub h))
    · rw [hsupp_eq, Finset.card_image_of_injective _ hp_inj, Finset.card_univ, Fintype.card_fin]
  have hterm_eq : ∀ x ∈ B_r ×ˢ P_r,
      ((s.factorial : ℝ) / ∏ i : Fin r, ((x.1 i).factorial : ℝ)) *
          (∏ i : Fin r, a (x.2 i) ^ x.1 i) =
        (Nat.multinomial S (toMulti x) : ℝ) * ∏ p ∈ S, a p ^ toMulti x p := by
    rintro ⟨b, pvec⟩ hx
    rcases Finset.mem_product.mp hx with ⟨hb, hp⟩
    rcases Finset.mem_filter.mp hp with ⟨hpS, hp_inj⟩
    have himg_sub : Finset.univ.image pvec ⊆ S := fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; exact Fintype.mem_piFinset.mp hpS i
    have hprod_a : ∏ p ∈ S, a p ^ toMulti (b, pvec) p = ∏ i : Fin r, a (pvec i) ^ b i := by
      rw [← Finset.prod_subset himg_sub (fun y _ hy ↦ by rw [htoMulti_zero b pvec hy, pow_zero]),
        Finset.prod_image (fun _ _ _ _ h ↦ hp_inj h)]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [htoMulti_apply b pvec hp_inj i]
    have hprod_fac : ∏ p ∈ S, (toMulti (b, pvec) p).factorial = ∏ i : Fin r, (b i).factorial := by
      rw [← Finset.prod_subset himg_sub (fun y _ hy ↦ by rw [htoMulti_zero b pvec hy]; rfl),
        Finset.prod_image (fun _ _ _ _ h ↦ hp_inj h)]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [htoMulti_apply b pvec hp_inj i]
    have hsum_eq : ∑ p ∈ S, toMulti (b, pvec) p = s :=
      (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp (hmaps _ hx)).1).1
    have hspec : (∏ i : Fin r, ((b i).factorial : ℝ)) * (Nat.multinomial S (toMulti (b,
      pvec)) : ℝ) =
        (s.factorial : ℝ) := by
      have hnat := Nat.multinomial_spec S (toMulti (b, pvec))
      rw [hprod_fac, hsum_eq] at hnat; exact_mod_cast hnat
    have hfac_ne : (∏ i : Fin r, ((b i).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ by exact_mod_cast Nat.factorial_ne_zero (b i)
    rw [hprod_a]; congr 1
    exact (div_eq_iff hfac_ne).mpr (by linarith)
  have hsum_prod :
      (∑ b ∈ B_r, ((s.factorial : ℝ) / ∏ i : Fin r, ((b i).factorial : ℝ)) *
          ∑ pvec ∈ P_r, ∏ i : Fin r, a (pvec i) ^ b i) =
        ∑ x ∈ B_r ×ˢ P_r, (Nat.multinomial S (toMulti x) : ℝ) * ∏ p ∈ S, a p ^ toMulti x p := by
    simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']; exact Finset.sum_congr rfl hterm_eq
  rw [hsum_prod, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hconst : ∀ x ∈ (B_r ×ˢ P_r).filter (fun x ↦ toMulti x = k),
      (Nat.multinomial S (toMulti x) : ℝ) * ∏ p ∈ S, a p ^ toMulti x p =
        (Nat.multinomial S k : ℝ) * ∏ p ∈ S, a p ^ k p := fun x hx ↦ by
    rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]; congr 1
  rcases Finset.mem_filter.mp hk with ⟨hk_anti, hk_card⟩
  let eU : Fin r ≃ {y : ℕ // y ∈ supp k} := (Fintype.equivFinOfCardEq (by simp [hk_card])).symm
  have hfiber_card :
      ((B_r ×ˢ P_r).filter (fun x ↦ toMulti x = k)).card =
        (Finset.univ : Finset (Equiv.Perm (Fin r))).card := by
    refine Finset.card_bij (fun x hx ↦ ?_) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · exact
        have hmem := (Finset.mem_filter.mp hx).1
        have heq := (Finset.mem_filter.mp hx).2
        have hb1 : ∀ i, 1 ≤ x.1 i := fun i ↦
          (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp
            (Finset.mem_product.mp hmem).1).1 i)).1
        have hpS := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).2).1
        have hp_inj := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).2).2
        have hmem_supp : ∀ i, x.2 i ∈ supp k := fun i ↦ Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mp hpS i, by
            rw [← heq, htoMulti_apply x.1 x.2 hp_inj i]; have := hb1 i; omega⟩
        Equiv.ofBijective (fun i ↦ eU.symm ⟨x.2 i, hmem_supp i⟩)
          (Finite.injective_iff_bijective.mp fun i j h ↦
            hp_inj (congrArg Subtype.val (eU.symm.injective h)))
    · intro x₁ hx₁ x₂ hx₂ hperm
      have hp₁_inj :=
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx₁).1).2).2
      have hp₂_inj :=
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx₂).1).2).2
      have hp_eq : x₁.2 = x₂.2 := funext fun i ↦ by
        simpa using congrArg (fun σ : Equiv.Perm (Fin r) ↦ (eU (σ i)).1) hperm
      have hb_eq : x₁.1 = x₂.1 := funext fun i ↦ by
        rw [← htoMulti_apply x₁.1 x₁.2 hp₁_inj i, (Finset.mem_filter.mp hx₁).2,
          ← (Finset.mem_filter.mp hx₂).2, hp_eq, htoMulti_apply x₂.1 x₂.2 hp₂_inj i]
      exact Prod.ext hb_eq hp_eq
    · intro σ _
      let pvec : Fin r → ℕ := fun i ↦ (eU (σ i)).1
      let b : Fin r → ℕ := fun i ↦ k (pvec i)
      have hp_inj : Function.Injective pvec :=
        fun i j h ↦ σ.injective (eU.injective (Subtype.ext h))
      have hp_mem : pvec ∈ P_r := Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
        (Finset.mem_filter.mp (eU (σ i)).2).1, hp_inj⟩
      have himg : Finset.univ.image pvec = supp k := by
        ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, pvec]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eU (σ i)).2, fun hy ↦ ⟨σ.symm (eU.symm ⟨y, hy⟩), by simp⟩⟩
      have hb_mem : b ∈ B_r := by
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ⟨?_, ?_⟩,
          ?_⟩
        · exact Nat.pos_of_ne_zero (Finset.mem_filter.mp (eU (σ i)).2).2
        · have hle := Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_filter.mp (eU (σ i)).2).1
          linarith [(Finset.mem_piAntidiag.mp hk_anti).1]
        · rw [← Finset.sum_image (f := k) (fun _ _ _ _ h ↦ hp_inj h), himg,
            Finset.sum_subset (Finset.filter_subset _ _) (fun y hy hnot ↦ by
              simp only [Finset.mem_filter, not_and, not_not] at hnot; exact hnot hy)]
          exact (Finset.mem_piAntidiag.mp hk_anti).1
      have hto : toMulti (b, pvec) = k := funext fun y ↦ by
        by_cases hy : y ∈ supp k
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hy)
          exact htoMulti_apply b pvec hp_inj i
        · rw [htoMulti_zero b pvec (himg.symm ▸ hy)]
          by_contra hne
          exact hy (Finset.mem_filter.mpr ⟨(Finset.mem_piAntidiag.mp hk_anti).2 y (Ne.symm hne),
            Ne.symm hne⟩)
      refine ⟨(b, pvec), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb_mem, hp_mem⟩, hto⟩, ?_⟩
      ext i; simp [pvec]
  rw [hfiber_card, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

private lemma pow_sum_primePow_indicator_le_single (p J m : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    (∑ j ∈ Finset.Icc 2 J, if p ^ j ∣ m then (1 : ℝ) else 0) ^ b ≤
      ∑ j ∈ Finset.Icc 2 J, ((j : ℝ) ^ b) * (if p ^ j ∣ m then (1 : ℝ) else 0) := by
  let A : Finset ℕ := (Finset.Icc 2 J).filter (fun j ↦ p ^ j ∣ m)
  rw [show (∑ j ∈ Finset.Icc 2 J, if p ^ j ∣ m then (1 : ℝ) else 0) = (A.card : ℝ) by simp [A]]
  by_cases hA : A.Nonempty
  · let j₀ : ℕ := A.max' hA
    rcases Finset.mem_filter.mp (Finset.max'_mem A hA) with ⟨hj₀I, hj₀dvd⟩
    have hcard_le : A.card ≤ j₀ :=
      (Finset.card_le_card (t := Finset.Icc 1 j₀) fun j hj ↦ Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1; omega,
          Finset.le_max' A j hj⟩).trans (by simp)
    have hsingle : (j₀ : ℝ) ^ b ≤
        ∑ j ∈ Finset.Icc 2 J, ((j : ℝ) ^ b) * (if p ^ j ∣ m then (1 : ℝ) else 0) := by
      rw [show (j₀ : ℝ) ^ b = ((j₀ : ℝ) ^ b) * (if p ^ j₀ ∣ m then (1 : ℝ) else 0) by
        rw [ite_eq_left hj₀dvd, mul_one]]
      exact Finset.single_le_sum
        (f := fun j : ℕ ↦ ((j : ℝ) ^ b) * (if p ^ j ∣ m then (1 : ℝ) else 0))
        (fun _ _ ↦ by split_ifs <;> positivity) hj₀I
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hcard_le) b).trans hsingle
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.card_empty, Nat.cast_zero,
      zero_pow (by omega)]
    exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

private lemma prod_dvd_of_pairwise_coprime {α : Type*} (s : Finset α) (f : α → ℕ) (m : ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j)) (hdvd : ∀ i ∈ s, f i ∣ m) :
    (∏ i ∈ s, f i) ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    have hca : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi ↦
        hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h ↦ has (h ▸ hi))
    exact hca.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun i hi j hj hij ↦
          hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
        (fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi)))

private lemma prod_primePow_indicator_eq_dvd {r m : ℕ} {pvec jvec : Fin r → ℕ}
    (hp_prime : ∀ i : Fin r, (pvec i).Prime) (hp_inj : Function.Injective pvec) :
    (∏ i : Fin r, if (pvec i) ^ (jvec i) ∣ m then (1 : ℝ) else 0) =
      if (∏ i : Fin r, (pvec i) ^ (jvec i)) ∣ m then (1 : ℝ) else 0 := by
  have hdvd_iff : (∏ i : Fin r, (pvec i) ^ (jvec i)) ∣ m ↔
      ∀ i : Fin r, (pvec i) ^ (jvec i) ∣ m :=
    ⟨fun h i ↦ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans h,
     fun h ↦ prod_dvd_of_pairwise_coprime Finset.univ (fun i ↦ (pvec i) ^ (jvec i)) m
       (fun i _ j _ hij ↦
         ((Nat.coprime_primes (hp_prime i) (hp_prime j)).mpr (hp_inj.ne hij)).pow _ _)
       (fun i _ ↦ h i)⟩
  by_cases hall : ∀ i : Fin r, (pvec i) ^ (jvec i) ∣ m
  · rw [ite_eq_left (hdvd_iff.mpr hall)]
    exact Finset.prod_eq_one fun i _ ↦ ite_eq_left (hall i)
  · rw [ite_eq_right (fun h ↦ hall (hdvd_iff.mp h))]
    push Not at hall; rcases hall with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Multinomial prime-power moment expansion for prime sets `S`: for `1 ≤ s`,
`(∑_{p ∈ S} ∑_{j=2}^J 1_{p^j ∣ m})^s` is bounded by the multinomial sum over positive compositions
`b` of `s`, injective prime tuples `pvec : Fin r → S`, and exponent tuples `jvec : Fin r → [2, J]`,
with exact product-divisibility indicators `1_{(∏ pvec_i ^ jvec_i) ∣ m}`. -/
theorem pow_sum_primePow_indicator_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {J s m : ℕ} (hs : 1 ≤ s) :
    (∑ p ∈ S, ∑ j ∈ Finset.Icc 2 J, if p ^ j ∣ m then (1 : ℝ) else 0) ^ s ≤
      ∑ r ∈ Finset.Icc 1 s,
        ((r.factorial : ℝ)⁻¹ *
          ∑ b ∈ (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 s).filter
              (fun b ↦ ∑ i : Fin r, b i = s),
            ((s.factorial : ℝ) / ∏ i : Fin r, ((b i).factorial : ℝ)) *
              ∑ pvec ∈ (Fintype.piFinset fun _ : Fin r ↦ S).filter Function.Injective,
                ∑ jvec ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 2 J),
                  (∏ i : Fin r, ((jvec i : ℝ) ^ (b i))) *
                    (if (∏ i : Fin r, (pvec i) ^ (jvec i)) ∣ m then (1 : ℝ) else 0)) := by
  let a : ℕ → ℝ := fun p ↦ ∑ j ∈ Finset.Icc 2 J, if p ^ j ∣ m then (1 : ℝ) else 0
  have ha_nn : ∀ p, 0 ≤ a p := fun p ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  rw [pow_sum_eq_sum_injective_multinomial a hs]
  refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b hb ↦
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun pvec hpvec ↦ ?_) (by positivity))
    (by positivity)
  have hb1 : ∀ i : Fin r, 1 ≤ b i := fun i ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp
    (Finset.mem_filter.mp hb).1 i)).1
  rcases Finset.mem_filter.mp hpvec with ⟨hpS, hp_inj⟩
  have hp_prime : ∀ i : Fin r, (pvec i).Prime := fun i ↦ hS (pvec i) (Fintype.mem_piFinset.mp hpS i)
  calc ∏ i : Fin r, (a (pvec i)) ^ (b i)
      ≤ ∏ i : Fin r, ∑ j ∈ Finset.Icc 2 J,
          ((j : ℝ) ^ (b i)) * (if (pvec i) ^ j ∣ m then (1 : ℝ) else 0) :=
        Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (ha_nn _) _) fun i _ ↦
          pow_sum_primePow_indicator_le_single (pvec i) J m (hb1 i)
    _ = ∑ jvec ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 2 J),
          ∏ i : Fin r, (((jvec i : ℝ) ^ (b i)) * (if (pvec i) ^ (jvec i) ∣ m then (1 : ℝ) else 0))
            :=
        Finset.prod_univ_sum _ _
    _ = ∑ jvec ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Icc 2 J),
          (∏ i : Fin r, ((jvec i : ℝ) ^ (b i))) *
            (if (∏ i : Fin r, (pvec i) ^ (jvec i)) ∣ m then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun jvec _ ↦ by
          rw [Finset.prod_mul_distrib, prod_primePow_indicator_eq_dvd hp_prime hp_inj]

end MomentExpansions

end Papers.arxiv_2604_15042
