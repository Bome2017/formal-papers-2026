module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatiana Belova, Yuriy Dementiev, Danil
   Sagunov, "Learning Augmented Exact Exponential Algorithms", arXiv:2606.18807,
   https://arxiv.org/abs/2606.18807. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18807.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic, Entropy, and Combinatorial Bounds

This module proves all real-analytic, entropy, and binomial-coefficient bounds in
Tatiana Belova, Yuriy Dementiev, and Danil Sagunov, *"Learning Augmented Exact Exponential
Algorithms"* (`arXiv:2606.18807`), Sections 2 and 3, unconditionally under standard Lean axioms.

## Main results

* `Papers.arxiv_2606_18807.sum_choose_le_two_rpow_shannonBinEntropy`:
  $\sum_{j=0}^r \binom{n}{j} \le 2^{n H(r/n)}$ for $r / n \le 1/2$ (`main.tex:611`).
* `Papers.arxiv_2606_18807.rpow_two_shannonBinEntropy_half_sub_le`:
  **Lemma 1** (`lemma:enthropy-near-half`, `main.tex:615-617`),
  $2^{H(1/2 - x)} \le 2 - \frac{11}{3} x^2$ for $x \in [0, 1/2]$.
* `Papers.arxiv_2606_18807.rpow_two_shannonBinEntropy_le_one_add_two_mul_logb`:
  **Lemma 5** (`lemma:1-2xlogx`, `main.tex:1022-1025`),
  $2^{H(x)} \le 1 + 2 x \log_2(1/x)$ for $x \in (0, 1/2]$.
* `Papers.arxiv_2606_18807.mls_first_part_bound_counterexample`,
  `Papers.arxiv_2606_18807.mls_first_part_bound_of_le_four_thirds`,
  `Papers.arxiv_2606_18807.mls_first_part_bound_of_ge_nine_fifths`,
  `Papers.arxiv_2606_18807.mls_first_part_bound_for_mls_rate`,
  `Papers.arxiv_2606_18807.mls_first_part_bound_repaired`:
  **Claim 1** (`claim:mls-first-part-bound`, `main.tex:1037-1053`), including a counterexample
  at $c = 3/2$ for the literal intermediate inequality $2^{H(0.05)} < 1 + (1 - 1/c)/2$, proofs
  on the valid ranges, the repaired bound for Algorithm 1's exact $\gamma(c)$ for all $c > 1$,
  and the literal inequality with $\gamma'(c) = 0.02$ for $c > 4/3$.
* `Papers.arxiv_2606_18807.rpow_neg_le_one_sub_half_log_mul`:
  **Lemma 6** (`lemma:c**-x`, `main.tex:1056-1059`),
  $c^{-x} \le 1 - \frac{\ln c}{2} x$ for $c > 1$ and $x \in [0, 1 / \ln c]$.
* `Papers.arxiv_2606_18807.exists_modified_local_search_bound`:
  **Lemma 7** (`lemma:modified-local-search-bound`, `main.tex:1074-1084`),
  existence of $t \le k$ with
  $\frac{\binom{n}{k} c_1^{k-t}}{\binom{n-t}{k-t} c_2^k} \le (n+1)(1 + c_2^{-1} - c_1^{-1})^n$.
* `Papers.arxiv_2606_18807.inv_log_inv_sq_gt` and `Papers.arxiv_2606_18807.mlsGamma_sq_gt`:
  the lower bound $\gamma(c)^2 > \frac{1}{400}(1 - 1/c)^3$ for $1 < c \le 4/3$
  (`main.tex:1118-1119`).
* `Papers.arxiv_2606_18807.two_sub_sq_div_four_ge_two_mul_exp`:
  $2 - \varepsilon^2 / 4 \ge 2 e^{-\varepsilon^2 / 2}$ for $\varepsilon \in [0, 1/2]$
  (`main.tex:1171`, `1196`).
-/

public section

namespace Papers.arxiv_2606_18807

/-! ### 1. Binomial Sum Entropy Upper Bound (`main.tex:611`) -/

section BinomialEntropy

/-- Upper bound on the partial binomial sum: for `n ≥ 1` and `r / n ≤ 1/2`,
`∑_{j ≤ r} C(n, j) ≤ 2 ^ (n * H(r / n))` (`main.tex:611`). -/
theorem sum_choose_le_two_rpow_shannonBinEntropy {n r : ℕ} (hn : 0 < n)
    (hr : (r : ℝ) / n ≤ 1 / 2) :
    (∑ j ∈ Finset.range (r + 1), (n.choose j : ℝ)) ≤
      (2 : ℝ) ^ ((n : ℝ) * shannonBinEntropy ((r : ℝ) / n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_le_n : r ≤ n := by
    have h1 : (r : ℝ) ≤ (n : ℝ) / 2 := by
      have := (div_le_iff₀ hn_pos).mp hr
      linarith
    have h2 : (r : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast h2
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp
  · set p : ℝ := (r : ℝ) / n
    have hp_pos : 0 < p := div_pos (Nat.cast_pos.mpr hr_pos) hn_pos
    have hp_le : p ≤ 1 / 2 := hr
    have h1mp_pos : 0 < 1 - p := by linarith
    have hratio_pos : 0 < p / (1 - p) := div_pos hp_pos h1mp_pos
    have hratio_le : p / (1 - p) ≤ 1 := by
      rw [div_le_one h1mp_pos]
      linarith
    have hterm : p ^ r * (1 - p) ^ (n - r) > 0 := by positivity
    have hsum_le :
        (∑ j ∈ Finset.range (r + 1), (n.choose j : ℝ)) * (p ^ r * (1 - p) ^ (n - r)) ≤ 1 := by
      rw [Finset.sum_mul]
      calc ∑ j ∈ Finset.range (r + 1), (n.choose j : ℝ) * (p ^ r * (1 - p) ^ (n - r))
          ≤ ∑ j ∈ Finset.range (r + 1), (n.choose j : ℝ) * (p ^ j * (1 - p) ^ (n - j)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hjn : j ≤ n := hjr.trans hr_le_n
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have hpow : (p / (1 - p)) ^ r ≤ (p / (1 - p)) ^ j :=
              pow_le_pow_of_le_one hratio_pos.le hratio_le hjr
            have hmul := mul_le_mul_of_nonneg_right hpow (pow_nonneg h1mp_pos.le n)
            rw [div_pow, div_mul_eq_mul_div] at hmul
            have hl : p ^ r * (1 - p) ^ n / (1 - p) ^ r = p ^ r * (1 - p) ^ (n - r) := by
              rw [mul_div_assoc, div_eq_mul_inv, ← pow_sub₀ _ h1mp_pos.ne' hr_le_n]
            have hr' : (p / (1 - p)) ^ j * (1 - p) ^ n = p ^ j * (1 - p) ^ (n - j) := by
              rw [div_pow, div_mul_eq_mul_div, mul_div_assoc, div_eq_mul_inv,
                ← pow_sub₀ _ h1mp_pos.ne' hjn]
            rw [hl, hr'] at hmul
            exact hmul
        _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (p ^ j * (1 - p) ^ (n - j)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Nat.succ_le_succ hr_le_n)) ?_
            intro j _ _
            positivity
        _ = (p + (1 - p)) ^ n := by
            rw [add_pow]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
        _ = 1 := by simp
    have hexp_eq : p ^ r * (1 - p) ^ (n - r) = Real.exp (-((n : ℝ) * Real.binEntropy p)) := by
      have hlog : Real.log (p ^ r * (1 - p) ^ (n - r)) = -((n : ℝ) * Real.binEntropy p) := by
        rw [Real.log_mul (pow_ne_zero _ hp_pos.ne') (pow_ne_zero _ h1mp_pos.ne'),
          Real.log_pow, Real.log_pow, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
        simp only [Real.negMulLog]
        have hsub : ((n - r : ℕ) : ℝ) = (n : ℝ) * (1 - p) := by
          rw [Nat.cast_sub hr_le_n]
          simp only [p]
          field_simp [hn_pos.ne']
        have hr_eq : (r : ℝ) = (n : ℝ) * p := by
          simp only [p]
          field_simp [hn_pos.ne']
        rw [hsub, hr_eq]
        ring
      rw [← Real.exp_log hterm, hlog]
    have hrhs_eq :
        (2 : ℝ) ^ ((n : ℝ) * shannonBinEntropy p) = Real.exp ((n : ℝ) * Real.binEntropy p) := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), rpow_two_shannonBinEntropy,
        ← Real.exp_mul, mul_comm]
    rw [hrhs_eq]
    rw [hexp_eq] at hsum_le
    have hmul := mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos ((n : ℝ) * Real.binEntropy p)).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hmul
    exact hmul

/-- Single binomial coefficient entropy upper bound: `C(n, r) ≤ 2 ^ (n * H(r / n))` for all
`n ≥ 1` and `r ≤ n` (`main.tex:611`). -/
theorem choose_le_two_rpow_shannonBinEntropy {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    (n.choose r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * shannonBinEntropy ((r : ℝ) / n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hhalf : (r : ℝ) / n ≤ 1 / 2
  · calc (n.choose r : ℝ)
        ≤ ∑ j ∈ Finset.range (r + 1), (n.choose j : ℝ) :=
          Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg _)
            (Finset.mem_range.mpr (Nat.lt_succ_self r))
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * shannonBinEntropy ((r : ℝ) / n)) :=
          sum_choose_le_two_rpow_shannonBinEntropy hn hhalf
  · push Not at hhalf
    have hsub_half : ((n - r : ℕ) : ℝ) / n ≤ 1 / 2 := by
      rw [Nat.cast_sub hr, sub_div, div_self hn_pos.ne']
      linarith
    have hsymm : shannonBinEntropy (((n - r : ℕ) : ℝ) / n) = shannonBinEntropy ((r : ℝ) / n) := by
      rw [Nat.cast_sub hr, sub_div, div_self hn_pos.ne', shannonBinEntropy_one_sub]
    rw [← Nat.choose_symm hr, ← hsymm]
    calc (n.choose (n - r) : ℝ)
        ≤ ∑ j ∈ Finset.range (n - r + 1), (n.choose j : ℝ) :=
          Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg _)
            (Finset.mem_range.mpr (Nat.lt_succ_self _))
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * shannonBinEntropy (((n - r : ℕ) : ℝ) / n)) :=
          sum_choose_le_two_rpow_shannonBinEntropy hn hsub_half

end BinomialEntropy

/-! ### 2. Lemma 1 (`lemma:enthropy-near-half`, `main.tex:615-617`) -/

section Lemma1

private lemma binEntropy_half_sub_eq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.binEntropy (1 / 2 - u / 2) =
      Real.log 2 - ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) / 2 := by
  have h1p : (0 : ℝ) < 1 + u := by linarith
  have h1m : (0 : ℝ) < 1 - u := by linarith
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog]
  have hsub : (1 : ℝ) - (1 / 2 - u / 2) = (1 + u) / 2 := by ring
  have hsub2 : (1 : ℝ) / 2 - u / 2 = (1 - u) / 2 := by ring
  rw [hsub, hsub2, Real.log_div h1m.ne' (by norm_num), Real.log_div h1p.ne' (by norm_num)]
  ring

private lemma aux_entropy_near_half_log {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    0 ≤ Real.log (1 - (11 / 24 : ℝ) * u ^ 2) +
      ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) / 2 := by
  let g : ℝ → ℝ := fun t ↦
    Real.log (1 - (11 / 24 : ℝ) * t ^ 2) +
      ((1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t)) / 2
  let g' : ℝ → ℝ := fun t ↦
    -(11 / 12 : ℝ) * t / (1 - (11 / 24 : ℝ) * t ^ 2) +
      (Real.log (1 + t) - Real.log (1 - t)) / 2
  have hdenom_pos : ∀ t ∈ Set.Icc (0 : ℝ) u, 0 < 1 - (11 / 24 : ℝ) * t ^ 2 := by
    intro t ⟨ht0, htu⟩
    have ht1 : t < 1 := lt_of_le_of_lt htu hu1
    nlinarith
  have h1p_pos : ∀ t ∈ Set.Icc (0 : ℝ) u, 0 < 1 + t := fun t ⟨ht0, _⟩ ↦ by linarith
  have h1m_pos : ∀ t ∈ Set.Icc (0 : ℝ) u, 0 < 1 - t :=
    fun t ⟨_, htu⟩ ↦ by linarith [lt_of_le_of_lt htu hu1]
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt g (g' t) t := by
    intro t ht
    have hd := (hdenom_pos t ht).ne'
    have hp := (h1p_pos t ht).ne'
    have hm := (h1m_pos t ht).ne'
    have h1 : HasDerivAt (fun s ↦ 1 - (11 / 24 : ℝ) * s ^ 2) (-(11 / 12 : ℝ) * t) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (11 / 24 : ℝ)).const_sub 1
      convert this using 1
      ring
    have hlog1 : HasDerivAt (fun s ↦ Real.log (1 - (11 / 24 : ℝ) * s ^ 2))
        (-(11 / 12 : ℝ) * t / (1 - (11 / 24 : ℝ) * t ^ 2)) t :=
      h1.log hd
    have h2 : HasDerivAt (fun s ↦ (1 + s) * Real.log (1 + s)) (Real.log (1 + t) + 1) t := by
      have hlin : HasDerivAt (fun s ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      have := hlin.mul (hlin.log hp)
      convert this using 1
      field_simp [hp]
    have h3 : HasDerivAt (fun s ↦ (1 - s) * Real.log (1 - s)) (-Real.log (1 - t) - 1) t := by
      have hlin : HasDerivAt (fun s ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
      have := hlin.mul (hlin.log hm)
      convert this using 1
      field_simp [hm]
      ring
    have h23 : HasDerivAt
        (fun s ↦ ((1 + s) * Real.log (1 + s) + (1 - s) * Real.log (1 - s)) / 2)
        ((Real.log (1 + t) - Real.log (1 - t)) / 2) t := by
      convert (h2.add h3).div_const 2 using 1
      ring
    exact hlog1.add h23
  have hg'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) u, 0 ≤ deriv g' t := by
    intro t ht
    have hd := hdenom_pos t ht
    have hp := h1p_pos t ht
    have hm := h1m_pos t ht
    have hnum : HasDerivAt (fun s ↦ -(11 / 12 : ℝ) * s) (-(11 / 12 : ℝ)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(11 / 12 : ℝ))
    have hden : HasDerivAt (fun s ↦ 1 - (11 / 24 : ℝ) * s ^ 2) (-(11 / 12 : ℝ) * t) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (11 / 24 : ℝ)).const_sub 1
      convert this using 1
      ring
    have hq := hnum.div hden hd.ne'
    have hlp : HasDerivAt (fun s ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log hp.ne'
    have hlm : HasDerivAt (fun s ↦ Real.log (1 - s)) (-1 / (1 - t)) t := by
      simpa using ((hasDerivAt_id t).const_sub 1).log hm.ne'
    have hdiff : HasDerivAt (fun s ↦ (Real.log (1 + s) - Real.log (1 - s)) / 2)
        ((1 / (1 + t) - (-1 / (1 - t))) / 2) t := (hlp.sub hlm).div_const 2
    have htot : HasDerivAt g'
        ((-(11 / 12 : ℝ) * (1 - (11 / 24 : ℝ) * t ^ 2) -
            -(11 / 12 : ℝ) * t * (-(11 / 12 : ℝ) * t)) /
            (1 - (11 / 24 : ℝ) * t ^ 2) ^ 2 +
          (1 / (1 + t) - (-1 / (1 - t))) / 2) t := hq.add hdiff
    rw [htot.deriv]
    have hprod_pos : 0 < (1 - (11 / 24 : ℝ) * t ^ 2) ^ 2 * ((1 + t) * (1 - t)) := by positivity
    have heq :
        (-(11 / 12 : ℝ) * (1 - (11 / 24 : ℝ) * t ^ 2) -
            -(11 / 12 : ℝ) * t * (-(11 / 12 : ℝ) * t)) /
            (1 - (11 / 24 : ℝ) * t ^ 2) ^ 2 +
          (1 / (1 + t) - -1 / (1 - t)) / 2 =
        (3 * (11 / 24 : ℝ) ^ 2 * (t ^ 2 - 1 / 3) ^ 2 + 23 / 1728) /
          ((1 - (11 / 24 : ℝ) * t ^ 2) ^ 2 * ((1 + t) * (1 - t))) := by
      set d : ℝ := 1 - (11 / 24 : ℝ) * t ^ 2
      have hd_ne : d ≠ 0 := hd.ne'
      field_simp [hd_ne, hp.ne', hm.ne']
      simp only [d]
      ring
    rw [heq]
    positivity
  have hg'_diff : ∀ t ∈ Set.Icc (0 : ℝ) u, DifferentiableAt ℝ g' t := by
    intro t ht
    have hd := (hdenom_pos t ht).ne'
    have hp := (h1p_pos t ht).ne'
    have hm := (h1m_pos t ht).ne'
    have h1 : DifferentiableAt ℝ (fun s ↦ -(11 / 12 : ℝ) * s / (1 - (11 / 24 : ℝ) * s ^ 2)) t :=
      ((differentiableAt_id.const_mul _).div
        ((differentiableAt_id.pow 2).const_mul _ |>.const_sub 1) hd)
    have h2 : DifferentiableAt ℝ (fun s ↦ (Real.log (1 + s) - Real.log (1 - s)) / 2) t :=
      (((differentiableAt_id.const_add 1).log hp).sub
        ((differentiableAt_id.const_sub 1).log hm)).div_const 2
    exact h1.add h2
  have hg'_mono : MonotoneOn g' (Set.Icc 0 u) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun t ht ↦ (hg'_diff t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg'_diff t (interior_subset ht)).differentiableWithinAt)
      (fun t ht ↦ hg'_deriv t (interior_subset ht))
  have hg'_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) u, 0 ≤ g' t := by
    intro t ht
    have h0 : g' 0 = 0 := by simp [g']
    rw [← h0]
    exact hg'_mono ⟨le_rfl, hu0⟩ ht ht.1
  have hg_mono : MonotoneOn g (Set.Icc 0 u) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hg_deriv t (interior_subset ht)).deriv]
        exact hg'_nonneg t (interior_subset ht))
  have hg0 : g 0 = 0 := by simp [g]
  simpa [g, hg0] using hg_mono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0

/-- **Lemma 1** (`lemma:enthropy-near-half`, `main.tex:615-617`):
For every `x ∈ [0, 1/2]`, `2 ^ H(1/2 - x) ≤ 2 - (11/3) * x ^ 2`. -/
theorem rpow_two_shannonBinEntropy_half_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (2 : ℝ) ^ shannonBinEntropy (1 / 2 - x) ≤ 2 - (11 / 3 : ℝ) * x ^ 2 := by
  rcases eq_or_lt_of_le hx1 with rfl | hx_lt
  · norm_num
  · set u : ℝ := 2 * x
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u < 1 := by linarith
    have hx_eq : x = u / 2 := by ring
    have hpos : 0 < 1 - (11 / 24 : ℝ) * u ^ 2 := by nlinarith
    have hlog_le : Real.binEntropy (1 / 2 - x) ≤ Real.log (2 * (1 - (11 / 24 : ℝ) * u ^ 2)) := by
      rw [hx_eq, binEntropy_half_sub_eq hu0 hu1, Real.log_mul (by norm_num) hpos.ne']
      linarith [aux_entropy_near_half_log hu0 hu1]
    rw [rpow_two_shannonBinEntropy]
    calc Real.exp (Real.binEntropy (1 / 2 - x))
        ≤ Real.exp (Real.log (2 * (1 - (11 / 24 : ℝ) * u ^ 2))) := Real.exp_le_exp.mpr hlog_le
      _ = 2 * (1 - (11 / 24 : ℝ) * u ^ 2) := Real.exp_log (by positivity)
      _ = 2 - (11 / 3 : ℝ) * x ^ 2 := by simp only [u]; ring

end Lemma1

/-! ### 3. Lemma 5 (`lemma:1-2xlogx`, `main.tex:1022-1025`) -/

section Lemma5

private lemma neg_one_sub_mul_log_le_neg_mul_log {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    -(1 - x) * Real.log (1 - x) ≤ -x * Real.log x := by
  let f : ℝ → ℝ := fun t ↦ t * Real.log t - (1 - t) * Real.log (1 - t)
  have hf_cont : ContinuousOn f (Set.Icc 0 (1 / 2)) := by
    refine Continuous.continuousOn ?_
    have h1 : Continuous fun t : ℝ ↦ t * Real.log t := Real.continuous_mul_log
    have h2 : Continuous fun t : ℝ ↦ (1 - t) * Real.log (1 - t) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    exact h1.sub h2
  have hf_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt f (Real.log t + Real.log (1 - t) + 2) t := by
    intro t ⟨ht0, ht1⟩
    have h1mt : 0 < 1 - t := by linarith
    have h1 : HasDerivAt (fun s ↦ s * Real.log s) (Real.log t + 1) t := by
      have := (hasDerivAt_id' t).fun_mul (Real.hasDerivAt_log ht0.ne')
      convert this using 1
      field_simp [ht0.ne']
    have h2 : HasDerivAt (fun s ↦ (1 - s) * Real.log (1 - s)) (-Real.log (1 - t) - 1) t := by
      have hlin : HasDerivAt (fun s ↦ 1 - s) (-1) t := (hasDerivAt_id' t).const_sub 1
      have := hlin.fun_mul (hlin.log h1mt.ne')
      convert this using 1
      field_simp [h1mt.ne']
      ring
    convert h1.sub h2 using 1
    ring
  have hf_deriv2_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 ≤ deriv (deriv f) t := by
    intro t ⟨ht0, ht1⟩
    have h1mt : 0 < 1 - t := by linarith
    have heq : deriv f =ᶠ[nhds t] fun s ↦ Real.log s + Real.log (1 - s) + 2 := by
      filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
      exact (hf_deriv s hs).deriv
    have hderiv_rhs :
        HasDerivAt (fun s ↦ Real.log s + Real.log (1 - s) + 2) (1 / t + (-1 / (1 - t))) t := by
      have h1 := Real.hasDerivAt_log ht0.ne'
      have h2 := ((hasDerivAt_id t).const_sub 1).log h1mt.ne'
      simpa using (h1.add h2).add_const 2
    rw [heq.deriv_eq, hderiv_rhs.deriv]
    have : 1 / t + -1 / (1 - t) = (1 - 2 * t) / (t * (1 - t)) := by
      field_simp [ht0.ne', h1mt.ne']
      ring
    rw [this]
    have hnum : 0 ≤ 1 - 2 * t := by linarith
    positivity
  have hf_convex : ConvexOn ℝ (Set.Icc 0 (1 / 2)) f := by
    refine convexOn_of_deriv2_nonneg (convex_Icc 0 (1 / 2)) hf_cont ?_ ?_ ?_
    · rw [interior_Icc]
      intro t ht
      exact (hf_deriv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ⟨ht0, ht1⟩
      have h1mt : 0 < 1 - t := by linarith
      have heq : deriv f =ᶠ[nhds t] fun s ↦ Real.log s + Real.log (1 - s) + 2 := by
        filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
        exact (hf_deriv s hs).deriv
      have hdiff : DifferentiableAt ℝ (fun s ↦ Real.log s + Real.log (1 - s) + 2) t :=
        ((differentiableAt_id.log ht0.ne').add
          ((differentiableAt_id.const_sub 1).log h1mt.ne')).add_const 2
      exact (heq.differentiableAt_iff.mpr hdiff).differentiableWithinAt
    · rw [interior_Icc]
      exact hf_deriv2_nonneg
  have hle := hf_convex.2 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
    (by linarith : 0 ≤ 1 - 2 * x) (by linarith : 0 ≤ 2 * x) (by ring : (1 - 2 * x) + 2 * x = 1)
  have hcomb : (1 - 2 * x) • (0 : ℝ) + (2 * x) • (1 / 2 : ℝ) = x := by
    simp only [smul_eq_mul]
    ring
  rw [hcomb] at hle
  have hf0 : f 0 = 0 := by simp [f]
  have hfhalf : f (1 / 2) = 0 := by
    simp only [f]
    have : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [this, sub_self]
  rw [hf0, hfhalf] at hle
  simp only [smul_eq_mul, mul_zero, add_zero] at hle
  dsimp only [f] at hle
  linarith

private lemma two_rpow_le_one_add {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (2 : ℝ) ^ t ≤ 1 + t := by
  have hconv : ConvexOn ℝ Set.univ (fun s : ℝ ↦ (2 : ℝ) ^ s) := by
    have heq : (fun s : ℝ ↦ (2 : ℝ) ^ s) = fun s ↦ Real.exp (Real.log 2 * s) := by
      ext s
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [heq]
    refine convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ (Real.log 2)) |>.subset
      (Set.subset_univ _) (convex_univ)
  have h := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by linarith : 0 ≤ 1 - t) ht0 (by ring : (1 - t) + t = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.rpow_zero, Real.rpow_one] at h
  linarith

/-- **Lemma 5** (`lemma:1-2xlogx`, `main.tex:1022-1025`):
For every `x ∈ (0, 1/2]`, `2 ^ H(x) ≤ 1 + 2 * x * log₂(1 / x)`. -/
theorem rpow_two_shannonBinEntropy_le_one_add_two_mul_logb {x : ℝ} (hx0 : 0 < x)
    (hx1 : x ≤ 1 / 2) :
    (2 : ℝ) ^ shannonBinEntropy x ≤ 1 + 2 * x * Real.logb 2 (1 / x) := by
  have hH0 : 0 ≤ shannonBinEntropy x := shannonBinEntropy_nonneg hx0.le (by linarith)
  have hH1 : shannonBinEntropy x ≤ 1 := shannonBinEntropy_le_one x
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hHle : shannonBinEntropy x ≤ 2 * x * Real.logb 2 (1 / x) := by
    rw [shannonBinEntropy_eq_div, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog, Real.logb, one_div, Real.log_inv]
    have hstep := neg_one_sub_mul_log_le_neg_mul_log hx0 hx1
    have hnum : -x * Real.log x + -(1 - x) * Real.log (1 - x) ≤ 2 * x * -Real.log x := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum hlog2.le
    calc (-x * Real.log x + -(1 - x) * Real.log (1 - x)) / Real.log 2
        ≤ (2 * x * -Real.log x) / Real.log 2 := hdiv
      _ = 2 * x * (-Real.log x / Real.log 2) := by ring
  exact (two_rpow_le_one_add hH0 hH1).trans (by linarith)

end Lemma5

/-! ### 4. Claim 1 (`claim:mls-first-part-bound`, `main.tex:1037-1053`) -/

section Claim1

private lemma log_twenty_gt : (2.97 : ℝ) < Real.log 20 := by
  have h20 : (20 : ℝ) = 2 ^ 4 * (5 / 4 : ℝ) := by norm_num
  have h54 : (1 / 5 : ℝ) ≤ Real.log (5 / 4) := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
    linarith
  rw [h20, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  have hlog2 := Real.log_two_gt_d9
  norm_num at *
  linarith

private lemma log_five_div_four_le : Real.log (5 / 4 : ℝ) ≤ 0.224 := by
  -- Use `log (1 + u) ≤ u - u^2 / 2 + u^3 / 3` via `log(5/4) = -log(4/5)` or direct calculus:
  -- Actually `log(5/4) = log(1 + 1/4)`, and `5/4 < exp(0.224)` since
  -- `exp(0.224) ≥ 1 + 0.224 + 0.224^2 / 2 + 0.224^3 / 6 > 1.2509 > 5/4`!
  have hexp : (5 / 4 : ℝ) ≤ Real.exp 0.224 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.224) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h ⊢
    linarith
  calc Real.log (5 / 4 : ℝ) ≤ Real.log (Real.exp 0.224) := Real.log_le_log (by norm_num) hexp
    _ = 0.224 := Real.log_exp 0.224

private lemma log_twenty_lt : Real.log 20 < 2.997 := by
  have h20 : (20 : ℝ) = 2 ^ 4 * (5 / 4 : ℝ) := by norm_num
  rw [h20, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  have hlog2 := Real.log_two_lt_d9
  have h54 := log_five_div_four_le
  norm_num at *
  linarith

private lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  have h1 : 0 < 1 - x := by linarith
  have h2 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  rw [Real.exp_neg] at h2
  exact (le_inv_comm₀ h1 (Real.exp_pos x)).mp h2

private lemma rpow_two_shannonBinEntropy_one_div_twenty_gt :
    (1.19 : ℝ) < (2 : ℝ) ^ shannonBinEntropy (1 / 20) := by
  rw [rpow_two_shannonBinEntropy, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog]
  have h1 : (1 : ℝ) - 1 / 20 = 19 / 20 := by norm_num
  rw [h1]
  have hlog1 : Real.log (1 / 20 : ℝ) = -Real.log 20 := by rw [one_div, Real.log_inv]
  have hlog2 : Real.log (19 / 20 : ℝ) = -Real.log (20 / 19 : ℝ) := by
    rw [← Real.log_inv]; norm_num
  have h2019 : (1 / 20 : ℝ) ≤ Real.log (20 / 19 : ℝ) := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 20 / 19)
    linarith
  have hbin : (0.19 : ℝ) < -(1 / 20 : ℝ) * Real.log (1 / 20) +
      -(19 / 20 : ℝ) * Real.log (19 / 20) := by
    rw [hlog1, hlog2]
    linarith [log_twenty_gt, h2019]
  have hexp := Real.add_one_le_exp
    (-(1 / 20 : ℝ) * Real.log (1 / 20) + -(19 / 20 : ℝ) * Real.log (19 / 20))
  linarith

private lemma rpow_two_shannonBinEntropy_one_div_twenty_lt :
    (2 : ℝ) ^ shannonBinEntropy (1 / 20) < 11 / 9 := by
  rw [rpow_two_shannonBinEntropy, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog]
  have h1 : (1 : ℝ) - 1 / 20 = 19 / 20 := by norm_num
  rw [h1]
  have hlog1 : Real.log (1 / 20 : ℝ) = -Real.log 20 := by rw [one_div, Real.log_inv]
  have hlog2 : Real.log (19 / 20 : ℝ) = -Real.log (20 / 19 : ℝ) := by
    rw [← Real.log_inv]; norm_num
  have h2019 : Real.log (20 / 19 : ℝ) ≤ 1 / 19 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 20 / 19)
    linarith
  have hbin : -(1 / 20 : ℝ) * Real.log (1 / 20) + -(19 / 20 : ℝ) * Real.log (19 / 20) < 0.2 := by
    rw [hlog1, hlog2]
    linarith [log_twenty_lt, h2019]
  have hexp_lt : Real.exp 0.2 < 11 / 9 := by
    have hneg : (9 / 11 : ℝ) < Real.exp (-0.2) := by
      have hbound := Real.exp_bound (x := (-0.2 : ℝ)) (by norm_num) (n := 4) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Nat.factorial] at hbound
      norm_num at hbound
      linarith [(abs_le.mp hbound).1]
    have hinv : Real.exp 0.2 = (Real.exp (-0.2))⁻¹ := by rw [Real.exp_neg, inv_inv]
    rw [hinv]
    calc (Real.exp (-0.2))⁻¹ < (9 / 11 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hneg
      _ = 11 / 9 := by norm_num
  exact (Real.exp_lt_exp.mpr hbin).trans hexp_lt

private lemma rpow_two_shannonBinEntropy_one_div_fifty_lt :
    (2 : ℝ) ^ shannonBinEntropy (1 / 50) < 9 / 8 := by
  rw [rpow_two_shannonBinEntropy, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog]
  have h1 : (1 : ℝ) - 1 / 50 = 49 / 50 := by norm_num
  rw [h1]
  have hlog1 : Real.log (1 / 50 : ℝ) = -Real.log 50 := by rw [one_div, Real.log_inv]
  have hlog2 : Real.log (49 / 50 : ℝ) = -Real.log (50 / 49 : ℝ) := by
    rw [← Real.log_inv]; norm_num
  have h50 : Real.log 50 < 4.03 := by
    have h50_eq : (50 : ℝ) = 2 ^ 5 * (25 / 16 : ℝ) := by norm_num
    rw [h50_eq, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    have h2516 : Real.log (25 / 16 : ℝ) ≤ 9 / 16 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 25 / 16)
      linarith
    have hl2 := Real.log_two_lt_d9
    norm_num at *
    linarith
  have h5049 : Real.log (50 / 49 : ℝ) ≤ 1 / 49 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 50 / 49)
    linarith
  have hbin : -(1 / 50 : ℝ) * Real.log (1 / 50) +
      -(49 / 50 : ℝ) * Real.log (49 / 50) < 0.11 := by
    rw [hlog1, hlog2]
    linarith
  calc Real.exp (-(1 / 50 : ℝ) * Real.log (1 / 50) + -(49 / 50 : ℝ) * Real.log (49 / 50))
      < Real.exp 0.11 := Real.exp_lt_exp.mpr hbin
    _ ≤ (1 - 0.11 : ℝ)⁻¹ := exp_le_inv_one_sub (by norm_num)
    _ < 9 / 8 := by norm_num

/-- **Counterexample to literal Claim 1** (`claim:mls-first-part-bound`, `main.tex:1037-1053`):
For `c = 3/2 > 4/3`, Algorithm 1 sets `γ = mlsGamma (3/2) = 1/20 = 0.05`, yet
`1 + (1 - 1/c)/2 = 7/6 < 2 ^ H(1/20)`. (Line 1043 of `main.tex` substitutes `3/4` for
`1 - 1/c` instead of `1/4`.) Theorem 2 itself remains valid with `γ = 0.05`; see
`mls_first_part_bound_for_mls_rate` and `mls_first_part_bound_repaired`. -/
theorem mls_first_part_bound_counterexample :
    (4 / 3 : ℝ) < 3 / 2 ∧
      mlsGamma (3 / 2) = 1 / 20 ∧
      1 + (1 - 1 / (3 / 2 : ℝ)) / 2 < (2 : ℝ) ^ shannonBinEntropy (mlsGamma (3 / 2)) := by
  have hγ : mlsGamma (3 / 2) = 1 / 20 := mlsGamma_of_gt (by norm_num)
  refine ⟨by norm_num, hγ, ?_⟩
  rw [hγ]
  have h := rpow_two_shannonBinEntropy_one_div_twenty_gt
  linarith

private lemma claim1_le_four_thirds_core {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 4 / 3) :
    (2 : ℝ) ^ shannonBinEntropy ((1 - 1 / c) / (20 * Real.log (c / (c - 1)))) <
      1 + (1 - 1 / c) / 2 := by
  set ρ : ℝ := c / (c - 1)
  have hρ4 : 4 ≤ ρ := by
    simp only [ρ]
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hρ_pos : 0 < ρ := by linarith
  have hlogρ_ge : Real.log 4 ≤ Real.log ρ := Real.log_le_log (by norm_num) hρ4
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]
    ring
  have hlogρ_pos : 0 < Real.log ρ := by linarith [hlogρ_ge, hlog4_eq]
  have h1mc : 1 - 1 / c = 1 / ρ := by
    simp only [ρ]
    field_simp [show c ≠ 0 by linarith, show c - 1 ≠ 0 by linarith]
  set γ : ℝ := (1 - 1 / c) / (20 * Real.log ρ)
  have hγ_pos : 0 < γ := by
    simp only [γ, h1mc]
    positivity
  have hγ_le_half : γ ≤ 1 / 2 := by
    have hlogρ_gt1 : 1 < Real.log ρ := by
      have := Real.log_two_gt_d9
      linarith [hlogρ_ge, hlog4_eq]
    simp only [γ, h1mc]
    rw [div_div]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hinvγ : 1 / γ = ρ * (20 * Real.log ρ) := by
    simp only [γ, h1mc]
    field_simp [hρ_pos.ne', hlogρ_pos.ne']
  have hstep1 := rpow_two_shannonBinEntropy_le_one_add_two_mul_logb hγ_pos hγ_le_half
  -- Show `log 20 + log (log ρ) < (5 * log 2 - 1) * log ρ` for all `u = log ρ ≥ log 4`.
  have hphi_lt : Real.log 20 + Real.log (Real.log ρ) < (5 * Real.log 2 - 1) * Real.log ρ := by
    set u : ℝ := Real.log ρ
    set u0 : ℝ := Real.log 4
    have hu0_le_u : u0 ≤ u := hlogρ_ge
    have hu0_pos : 0 < u0 := by rw [hlog4_eq]; positivity
    have hslope_pos : (2.4 : ℝ) < 5 * Real.log 2 - 1 := by linarith [Real.log_two_gt_d9]
    have hdiff_mono : (5 * Real.log 2 - 1) * u0 - Real.log u0 ≤
        (5 * Real.log 2 - 1) * u - Real.log u := by
      let φ : ℝ → ℝ := fun t ↦ (5 * Real.log 2 - 1) * t - Real.log t
      have hφ_deriv : ∀ t ∈ Set.Icc u0 u, HasDerivAt φ ((5 * Real.log 2 - 1) - 1 / t) t := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le hu0_pos ht.1
        have h1 : HasDerivAt (fun s ↦ (5 * Real.log 2 - 1) * s) (5 * Real.log 2 - 1) t := by
          simpa using (hasDerivAt_id t).const_mul (5 * Real.log 2 - 1)
        have h2 : HasDerivAt Real.log (1 / t) t := by
          simpa [one_div] using Real.hasDerivAt_log ht_pos.ne'
        exact h1.sub h2
      have hφ_mono : MonotoneOn φ (Set.Icc u0 u) :=
        monotoneOn_of_deriv_nonneg (convex_Icc u0 u)
          (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hφ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by
            have hti := interior_subset ht
            rw [(hφ_deriv t hti).deriv]
            have ht_gt1 : 1 < t := by
              have := Real.log_two_gt_d9
              have : 1 < u0 := by linarith [hlog4_eq]
              exact lt_of_lt_of_le this hti.1
            have hinv : 1 / t < 1 := by rw [div_lt_one (by linarith)]; exact ht_gt1
            linarith)
      exact hφ_mono ⟨le_rfl, hu0_le_u⟩ ⟨hu0_le_u, le_rfl⟩ hu0_le_u
    have hbase : Real.log 20 < (5 * Real.log 2 - 1) * u0 - Real.log u0 := by
      have hlogu0 : Real.log u0 ≤ u0 - 1 := Real.log_le_sub_one_of_pos hu0_pos
      have hl2_lo := Real.log_two_gt_d9
      have hl2_hi := Real.log_two_lt_d9
      have hu0_lo : (1.3862 : ℝ) < u0 := by rw [hlog4_eq]; linarith
      have hu0_hi : u0 < 1.3863 := by rw [hlog4_eq]; linarith
      have h20 := log_twenty_lt
      nlinarith
    linarith
  have hlogb_bound : Real.logb 2 (1 / γ) < 5 * Real.log ρ := by
    rw [hinvγ, Real.logb, div_lt_iff₀ hlog2_pos]
    rw [Real.log_mul hρ_pos.ne' (by positivity), Real.log_mul (by norm_num) hlogρ_pos.ne']
    linarith
  have h2γ_pos : 0 < 2 * γ := by positivity
  have hfinal : 2 * γ * Real.logb 2 (1 / γ) < (1 - 1 / c) / 2 := by
    calc 2 * γ * Real.logb 2 (1 / γ)
        < 2 * γ * (5 * Real.log ρ) := mul_lt_mul_of_pos_left hlogb_bound h2γ_pos
      _ = (1 - 1 / c) / 2 := by
          simp only [γ]
          field_simp [hlogρ_pos.ne']
          ring
  exact hstep1.trans_lt (by linarith)

/-- Second inequality of Claim 1 (`main.tex:1038`): for all `c > 1` and `ε ≤ 1/2`,
`1 + (1 - 1/c) / 2 ≤ 2 - 1/c - (1 - 1/c) * ε`. -/
theorem claim1_second_ineq {c ε : ℝ} (hc : 1 < c) (hε : ε ≤ 1 / 2) :
    1 + (1 - 1 / c) / 2 ≤ 2 - 1 / c - (1 - 1 / c) * ε := by
  have h1mc : 0 < 1 - 1 / c := by
    rw [sub_pos, div_lt_one (by linarith)]
    exact hc
  nlinarith

/-- **Claim 1 on `1 < c ≤ 4/3`** (`claim:mls-first-part-bound`, `main.tex:1037-1053`):
For `1 < c ≤ 4/3` and `ε ≤ 1/2`,
`2 ^ H(γ(c)) < 1 + (1 - 1/c) / 2 ≤ 2 - 1/c - (1 - 1/c) * ε`. -/
theorem mls_first_part_bound_of_le_four_thirds {c ε : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 4 / 3)
    (hε : ε ≤ 1 / 2) :
    (2 : ℝ) ^ shannonBinEntropy (mlsGamma c) < 1 + (1 - 1 / c) / 2 ∧
      1 + (1 - 1 / c) / 2 ≤ 2 - 1 / c - (1 - 1 / c) * ε := by
  refine ⟨?_, claim1_second_ineq hc1 hε⟩
  rw [mlsGamma_of_le hc2]
  exact claim1_le_four_thirds_core hc1 hc2

/-- **Claim 1 on `c ≥ 9/5`** (`claim:mls-first-part-bound`, `main.tex:1037-1053`):
For `c ≥ 9/5` and `ε ≤ 1/2`,
`2 ^ H(γ(c)) < 1 + (1 - 1/c) / 2 ≤ 2 - 1/c - (1 - 1/c) * ε`. -/
theorem mls_first_part_bound_of_ge_nine_fifths {c ε : ℝ} (hc : 9 / 5 ≤ c) (hε : ε ≤ 1 / 2) :
    (2 : ℝ) ^ shannonBinEntropy (mlsGamma c) < 1 + (1 - 1 / c) / 2 ∧
      1 + (1 - 1 / c) / 2 ≤ 2 - 1 / c - (1 - 1 / c) * ε := by
  have hc1 : 1 < c := by linarith
  refine ⟨?_, claim1_second_ineq hc1 hε⟩
  rw [mlsGamma_of_gt (by linarith)]
  have h1c : 1 / c ≤ 5 / 9 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hlt := rpow_two_shannonBinEntropy_one_div_twenty_lt
  linarith

/-- **Repaired Claim 1 for Algorithm 1's exact `mlsGamma c` for all `c > 1`**
(`claim:mls-first-part-bound`, `main.tex:1037-1053`):
For EVERY `c > 1` and `ε ∈ (0, 1/2]`, the exhaustive-search exponent base `2 ^ H(γ(c))` is
strictly smaller than the MLS second-part exponent base
`1 + (1 - 1/c) * (1 - γ(c)^2 * ε^2 / 4) = 2 - 1/c - (1 - 1/c) * (γ(c)^2 * ε^2 / 4)`.
This confirms Theorem 2 holds with Algorithm 1's exact `γ = 0.05` for `c > 4/3`. -/
theorem mls_first_part_bound_for_mls_rate {c ε : ℝ} (hc : 1 < c) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 2) :
    (2 : ℝ) ^ shannonBinEntropy (mlsGamma c) <
      2 - 1 / c - (1 - 1 / c) * ((mlsGamma c) ^ 2 * ε ^ 2 / 4) := by
  have h1mc : 0 < 1 - 1 / c := by
    rw [sub_pos, div_lt_one (by linarith)]
    exact hc
  by_cases hle : c ≤ 4 / 3
  · have h1 := (mls_first_part_bound_of_le_four_thirds hc hle hε1).1
    have hγ0 := mlsGamma_pos hc
    have hγ1 := mlsGamma_le_one_div_twenty hc
    have hγ2 : (mlsGamma c) ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by nlinarith
    have hε2 : ε ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
    have hsq : (mlsGamma c) ^ 2 * ε ^ 2 / 4 ≤ 1 / 2 := by nlinarith
    have h2 : 1 + (1 - 1 / c) / 2 ≤
        2 - 1 / c - (1 - 1 / c) * ((mlsGamma c) ^ 2 * ε ^ 2 / 4) := by nlinarith
    exact lt_of_lt_of_le h1 h2
  · push Not at hle
    rw [mlsGamma_of_gt hle]
    have hlt := rpow_two_shannonBinEntropy_one_div_twenty_lt
    have h1c : 1 / c < 3 / 4 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have h1mc_le : 1 - 1 / c ≤ 1 := by
      have : 0 < 1 / c := by positivity
      linarith
    have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith

/-- **Sharp repair of literal Claim 1 for all `c > 1`**: using `mlsGammaRepaired c` (which sets
`γ = 0.02 = 1/50` for `c > 4/3`), the literal Claim 1 inequalities
`2 ^ H(γ'(c)) < 1 + (1 - 1/c)/2 ≤ 2 - 1/c - (1 - 1/c) * ε` hold for ALL `c > 1` and
`ε ≤ 1/2`. -/
theorem mls_first_part_bound_repaired {c ε : ℝ} (hc : 1 < c) (hε : ε ≤ 1 / 2) :
    (2 : ℝ) ^ shannonBinEntropy (mlsGammaRepaired c) < 1 + (1 - 1 / c) / 2 ∧
      1 + (1 - 1 / c) / 2 ≤ 2 - 1 / c - (1 - 1 / c) * ε := by
  refine ⟨?_, claim1_second_ineq hc hε⟩
  by_cases hle : c ≤ 4 / 3
  · rw [mlsGammaRepaired_of_le hle]
    exact claim1_le_four_thirds_core hc hle
  · push Not at hle
    rw [mlsGammaRepaired_of_gt hle]
    have h1c : 1 / c < 3 / 4 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hlt := rpow_two_shannonBinEntropy_one_div_fifty_lt
    linarith

end Claim1

/-! ### 5. Lemma 6 (`lemma:c**-x`, `main.tex:1056-1059`) -/

section Lemma6

/-- Exponential form of Lemma 6: for every `u ∈ [0, 1]`, `exp (-u) ≤ 1 - u / 2`. -/
theorem exp_neg_le_one_sub_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp (-u) ≤ 1 - u / 2 := by
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.exp (-t)) :=
    convexOn_exp.comp_linearMap (-LinearMap.id) |>.subset (Set.subset_univ _) convex_univ
  have h := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by linarith : 0 ≤ 1 - u) hu0 (by ring : (1 - u) + u = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, neg_zero, Real.exp_zero] at h
  have hexp_inv : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.exp_one_gt_d9
    linarith
  nlinarith

/-- **Lemma 6** (`lemma:c**-x`, `main.tex:1056-1059`):
For every `c > 1` and `x ∈ [0, 1 / ln c]`, `c ^ (-x) ≤ 1 - (ln c / 2) * x`. -/
theorem rpow_neg_le_one_sub_half_log_mul {c x : ℝ} (hc : 1 < c) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1 / Real.log c) :
    c ^ (-x) ≤ 1 - Real.log c / 2 * x := by
  have hc0 : 0 < c := by linarith
  have hlogc : 0 < Real.log c := Real.log_pos hc
  have hu0 : 0 ≤ Real.log c * x := by positivity
  have hu1 : Real.log c * x ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hx1 hlogc.le
    rwa [mul_one_div_cancel hlogc.ne'] at this
  rw [Real.rpow_def_of_pos hc0]
  have heq : Real.log c * -x = -(Real.log c * x) := by ring
  rw [heq]
  have h := exp_neg_le_one_sub_half hu0 hu1
  linarith

end Lemma6

/-! ### 6. Lemma 7 (`lemma:modified-local-search-bound`, `main.tex:1074-1084`) -/

section Lemma7

/-- Unimodal mode lower bound for the binomial distribution: for `p ∈ (0, 1)` and `N : ℕ`,
if `j₀ ≤ N` satisfies `(N + 1) * p - 1 ≤ j₀` and `j₀ ≤ (N + 1) * p`, then
`1 / (N + 1) ≤ C(N, j₀) * p ^ j₀ * (1 - p) ^ (N - j₀)`. -/
private lemma binomial_mode_term_ge {N j₀ : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hj₀ : j₀ ≤ N) (hlo : ((N : ℝ) + 1) * p - 1 ≤ j₀) (hhi : (j₀ : ℝ) ≤ ((N : ℝ) + 1) * p) :
    (1 : ℝ) ≤ ((N : ℝ) + 1) * ((N.choose j₀ : ℝ) * p ^ j₀ * (1 - p) ^ (N - j₀)) := by
  let f : ℕ → ℝ := fun j ↦ (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j)
  have h1mp : 0 < 1 - p := by linarith
  have hratio : ∀ j < N,
      f (j + 1) * ((j : ℝ) + 1) * (1 - p) = f j * ((N : ℝ) - j) * p := by
    intro j hj
    have hchoose : ((N.choose (j + 1) : ℝ)) * ((j : ℝ) + 1) =
        (N.choose j : ℝ) * ((N : ℝ) - j) := by
      have hnat := Nat.choose_succ_right_eq N j
      have hcast : ((N.choose (j + 1) * (j + 1) : ℕ) : ℝ) =
          ((N.choose j * (N - j) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub hj.le] at hcast
      linarith
    have hpow : (1 - p) ^ (N - j) = (1 - p) ^ (N - (j + 1)) * (1 - p) := by
      have : N - j = (N - (j + 1)) + 1 := by omega
      rw [this, pow_succ]
    simp only [f, pow_succ, hpow]
    calc (N.choose (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (N - (j + 1)) * ((j : ℝ) + 1) *
            (1 - p)
        = ((N.choose (j + 1) : ℝ) * ((j : ℝ) + 1)) *
            (p ^ j * p * (1 - p) ^ (N - (j + 1)) * (1 - p)) := by ring
      _ = ((N.choose j : ℝ) * ((N : ℝ) - j)) *
            (p ^ j * p * (1 - p) ^ (N - (j + 1)) * (1 - p)) := by rw [hchoose]
      _ = (N.choose j : ℝ) * p ^ j * ((1 - p) ^ (N - (j + 1)) * (1 - p)) *
            ((N : ℝ) - j) * p := by ring
  have hinc : ∀ j < j₀, f j ≤ f (j + 1) := by
    intro j hj
    have hjN : j < N := lt_of_lt_of_le hj hj₀
    have hj1_le : ((j : ℝ) + 1) ≤ (j₀ : ℝ) := by exact_mod_cast hj
    have hstep : ((j : ℝ) + 1) * (1 - p) ≤ ((N : ℝ) - j) * p := by nlinarith
    have hmul : f j * (((j : ℝ) + 1) * (1 - p)) ≤ f (j + 1) * (((j : ℝ) + 1) * (1 - p)) := by
      have hfj : 0 ≤ f j := by simp only [f]; positivity
      calc f j * (((j : ℝ) + 1) * (1 - p))
          ≤ f j * (((N : ℝ) - j) * p) := mul_le_mul_of_nonneg_left hstep hfj
        _ = f (j + 1) * (((j : ℝ) + 1) * (1 - p)) := by linarith [hratio j hjN]
    exact le_of_mul_le_mul_right hmul (by positivity)
  have hdec : ∀ j, j₀ ≤ j → j < N → f (j + 1) ≤ f j := by
    intro j hj hjN
    have hj_ge : (j₀ : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hstep : ((N : ℝ) - j) * p ≤ ((j : ℝ) + 1) * (1 - p) := by nlinarith
    have hmul : f (j + 1) * (((j : ℝ) + 1) * (1 - p)) ≤ f j * (((j : ℝ) + 1) * (1 - p)) := by
      have hfj : 0 ≤ f j := by simp only [f]; positivity
      calc f (j + 1) * (((j : ℝ) + 1) * (1 - p))
          = f j * (((N : ℝ) - j) * p) := by linarith [hratio j hjN]
        _ ≤ f j * (((j : ℝ) + 1) * (1 - p)) := mul_le_mul_of_nonneg_left hstep hfj
    exact le_of_mul_le_mul_right hmul (by positivity)
  have hmax : ∀ j ∈ Finset.range (N + 1), f j ≤ f j₀ := by
    intro j hj
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases le_total j j₀ with hle | hge
    · have hleft : ∀ d, j + d ≤ j₀ → f j ≤ f (j + d) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          exact (ih (by omega)).trans (hinc (j + d) (by omega))
      have h := hleft (j₀ - j) (by omega)
      rwa [Nat.add_sub_of_le hle] at h
    · have hright : ∀ d, j₀ + d ≤ N → f (j₀ + d) ≤ f j₀ := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          exact (hdec (j₀ + d) (by omega) (by omega)).trans (ih (by omega))
      have h := hright (j - j₀) (by omega)
      rwa [Nat.add_sub_of_le hge] at h
  have hsum : ∑ j ∈ Finset.range (N + 1), f j = 1 := by
    have := add_pow p (1 - p) N
    rw [add_sub_cancel, one_pow] at this
    rw [this]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [f]
    ring
  calc (1 : ℝ) = ∑ j ∈ Finset.range (N + 1), f j := hsum.symm
    _ ≤ ∑ _j ∈ Finset.range (N + 1), f j₀ := Finset.sum_le_sum hmax
    _ = ((N : ℝ) + 1) * f j₀ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        rfl

/-- **Lemma 7** (`lemma:modified-local-search-bound`, `main.tex:1074-1084`):
For real constants `c₁ > c₂ ≥ 1` and integers `n ≥ k`, there exists `t ≤ k` such that
`(C(n, k) * c₁ ^ (k - t)) / (C(n - t, k - t) * c₂ ^ k) ≤ (n + 1) * (1 + 1/c₂ - 1/c₁) ^ n`. -/
theorem exists_modified_local_search_bound {c₁ c₂ : ℝ} (hc₂ : 1 ≤ c₂) (hc₁ : c₂ < c₁)
    {n k : ℕ} (hkn : k ≤ n) :
    ∃ t ≤ k,
      ((n.choose k : ℝ) * c₁ ^ (k - t)) / (((n - t).choose (k - t) : ℝ) * c₂ ^ k) ≤
        ((n : ℝ) + 1) * (1 + 1 / c₂ - 1 / c₁) ^ n := by
  have hc₁_gt1 : 1 < c₁ := lt_of_le_of_lt hc₂ hc₁
  have hc₁_pos : 0 < c₁ := by linarith
  have hc₂_pos : 0 < c₂ := by linarith
  have hbase_pos : 0 < 1 + 1 / c₂ - 1 / c₁ := by
    have : 1 / c₁ < 1 / c₂ := div_lt_div_of_pos_left one_pos hc₂_pos hc₁
    linarith
  by_cases hk_small : (k : ℝ) ≤ (n : ℝ) / c₁
  · refine ⟨0, Nat.zero_le k, ?_⟩
    simp only [Nat.sub_zero]
    have hch : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
    have hsimp : ((n.choose k : ℝ) * c₁ ^ k) / ((n.choose k : ℝ) * c₂ ^ k) = (c₁ / c₂) ^ k := by
      rw [div_pow]
      field_simp [hch.ne', hc₂_pos.ne']
    rw [hsimp]
    have hratio_gt1 : 1 < c₁ / c₂ := (one_lt_div hc₂_pos).mpr hc₁
    have hpow_le : (c₁ / c₂) ^ k ≤ ((c₁ / c₂) ^ (1 / c₁)) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      refine Real.rpow_le_rpow_of_exponent_le hratio_gt1.le ?_
      have : 1 / c₁ * (n : ℝ) = (n : ℝ) / c₁ := by ring
      linarith
    have hamgm : (c₁ / c₂) ^ (1 / c₁) ≤ 1 + 1 / c₂ - 1 / c₁ := by
      have hp0 : 0 ≤ 1 / c₁ := by positivity
      have hq0 : 0 ≤ 1 - 1 / c₁ := by
        rw [sub_nonneg, div_le_one hc₁_pos]
        exact hc₁_gt1.le
      have hsum1 : 1 / c₁ + (1 - 1 / c₁) = 1 := by ring
      have h := Real.geom_mean_le_arith_mean2_weighted hp0 hq0 (by positivity : 0 ≤ c₁ / c₂)
        zero_le_one hsum1
      simp only [Real.one_rpow, mul_one] at h
      have hmul : (1 / c₁) * (c₁ / c₂) = 1 / c₂ := by field_simp [hc₁_pos.ne', hc₂_pos.ne']
      linarith
    have h1n : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    calc (c₁ / c₂) ^ k
        ≤ ((c₁ / c₂) ^ (1 / c₁)) ^ n := hpow_le
      _ ≤ (1 + 1 / c₂ - 1 / c₁) ^ n := pow_le_pow_left₀ (by positivity) hamgm n
      _ ≤ ((n : ℝ) + 1) * (1 + 1 / c₂ - 1 / c₁) ^ n :=
          le_mul_of_one_le_left (pow_nonneg hbase_pos.le n) h1n
  · push Not at hk_small
    set p : ℝ := 1 / c₁
    have hp0 : 0 < p := by positivity
    have hp1 : p < 1 := by simp only [p]; exact (div_lt_one hc₁_pos).mpr hc₁_gt1
    have h1mp : 0 < 1 - p := by linarith
    set tReal : ℝ := ((k : ℝ) - (n : ℝ) * p) / (1 - p)
    have htReal_pos : 0 < tReal := by
      simp only [tReal, p]
      have : (n : ℝ) * (1 / c₁) = (n : ℝ) / c₁ := by ring
      rw [div_pos_iff_of_pos_right h1mp]
      linarith
    have htReal_le_k : tReal ≤ k := by
      simp only [tReal]
      rw [div_le_iff₀ h1mp]
      have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
      nlinarith
    set t : ℕ := Nat.ceil tReal
    have ht_le_k : t ≤ k := Nat.ceil_le.mpr htReal_le_k
    have ht_ge : tReal ≤ (t : ℝ) := Nat.le_ceil tReal
    have ht_lt : (t : ℝ) < tReal + 1 := Nat.ceil_lt_add_one htReal_pos.le
    refine ⟨t, ht_le_k, ?_⟩
    set N : ℕ := n - t
    set j₀ : ℕ := k - t
    have hj₀_le_N : j₀ ≤ N := Nat.sub_le_sub_right hkn t
    have ht_le_n : t ≤ n := ht_le_k.trans hkn
    have hN_cast : (N : ℝ) = (n : ℝ) - t := Nat.cast_sub ht_le_n
    have hj₀_cast : (j₀ : ℝ) = (k : ℝ) - t := Nat.cast_sub ht_le_k
    have hlo : ((N : ℝ) + 1) * p - 1 ≤ j₀ := by
      have h1 : (t : ℝ) * (1 - p) < ((k : ℝ) - (n : ℝ) * p) + (1 - p) := by
        have := mul_lt_mul_of_pos_right ht_lt h1mp
        have hsimp : (tReal + 1) * (1 - p) = ((k : ℝ) - (n : ℝ) * p) + (1 - p) := by
          simp only [tReal]
          field_simp [h1mp.ne']
        linarith
      rw [hN_cast, hj₀_cast]
      linarith
    have hhi : (j₀ : ℝ) ≤ ((N : ℝ) + 1) * p := by
      have h1 : (k : ℝ) - (n : ℝ) * p ≤ (t : ℝ) * (1 - p) := by
        have := mul_le_mul_of_nonneg_right ht_ge h1mp.le
        have hsimp : tReal * (1 - p) = (k : ℝ) - (n : ℝ) * p := by
          simp only [tReal]
          field_simp [h1mp.ne']
        linarith
      rw [hN_cast, hj₀_cast]
      nlinarith
    have hmode := binomial_mode_term_ge hp0 hp1 hj₀_le_N hlo hhi
    have hsub_eq : N - j₀ = n - k := by omega
    rw [hsub_eq] at hmode
    have hN_le_n : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le n t)
      linarith
    have hmode' : (1 : ℝ) ≤ ((n : ℝ) + 1) *
        ((N.choose j₀ : ℝ) * p ^ j₀ * (1 - p) ^ (n - k)) := by
      refine hmode.trans ?_
      exact mul_le_mul_of_nonneg_right hN_le_n (by positivity)
    have hchN_pos : (0 : ℝ) < (N.choose j₀ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj₀_le_N)
    have hbound1 :
        ((n.choose k : ℝ) * c₁ ^ j₀) / ((N.choose j₀ : ℝ) * c₂ ^ k) ≤
          ((n : ℝ) + 1) * ((n.choose k : ℝ) * (1 / c₂) ^ k * (1 - p) ^ (n - k)) := by
      rw [div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hmode'
        (by positivity : 0 ≤ (n.choose k : ℝ) * c₁ ^ j₀)
      have hrhs_eq :
          ((n : ℝ) + 1) * ((n.choose k : ℝ) * (1 / c₂) ^ k * (1 - p) ^ (n - k)) *
            ((N.choose j₀ : ℝ) * c₂ ^ k) =
          (n.choose k : ℝ) * c₁ ^ j₀ *
            (((n : ℝ) + 1) * ((N.choose j₀ : ℝ) * p ^ j₀ * (1 - p) ^ (n - k))) := by
        simp only [p, div_pow, one_pow]
        field_simp [hc₁_pos.ne', hc₂_pos.ne']
      linarith
    have hbinom : (n.choose k : ℝ) * (1 / c₂) ^ k * (1 - p) ^ (n - k) ≤
        (1 + 1 / c₂ - 1 / c₁) ^ n := by
      have hterm := Finset.single_le_sum
        (f := fun j ↦ (1 / c₂) ^ j * (1 - p) ^ (n - j) * (n.choose j : ℝ))
        (fun j _ ↦ by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
      rw [← add_pow] at hterm
      have heq : (1 / c₂ + (1 - p)) = 1 + 1 / c₂ - 1 / c₁ := by simp only [p]; ring
      rw [heq] at hterm
      linarith
    exact hbound1.trans (mul_le_mul_of_nonneg_left hbinom (by positivity))

end Lemma7

/-! ### 7. Auxiliary Bounds for Theorem 2 and Section 3 -/

section AuxiliaryBounds

/-- For every `x ∈ (0, 1)`, `x < 1 / (Real.log (1 / x)) ^ 2` (`main.tex:1119`). -/
theorem inv_log_inv_sq_gt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x < 1 / (Real.log (1 / x)) ^ 2 := by
  set u : ℝ := Real.log (1 / x)
  have hu : 0 < u := Real.log_pos ((one_lt_div hx0).mpr hx1)
  have hexp_eq : Real.exp u = 1 / x := Real.exp_log (by positivity)
  have hu2_lt_exp : u ^ 2 < Real.exp u := by
    have h := Real.sum_le_exp_of_nonneg hu.le 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h
    have hpoly : u ^ 2 < 1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by
      have hsq : 0 ≤ u * (u - 3 / 2) ^ 2 / 6 := by positivity
      linarith
    exact lt_of_lt_of_le hpoly h
  rw [hexp_eq] at hu2_lt_exp
  rw [lt_div_iff₀ (sq_pos_of_pos hu)]
  have := mul_lt_mul_of_pos_left hu2_lt_exp hx0
  rwa [mul_one_div_cancel hx0.ne'] at this

/-- Lower bound on `(mlsGamma c) ^ 2` for `1 < c ≤ 4/3` (`main.tex:1118-1119`):
`(mlsGamma c) ^ 2 > (1 / 400) * (1 - 1/c) ^ 3`. (Note: `main.tex:1118` wrote `<` as a typo for `>`,
since line 1119 invokes `1 / ln^2(1/x) > x` to lower-bound `γ^2`.) -/
theorem mlsGamma_sq_gt {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 4 / 3) :
    (1 / 400 : ℝ) * (1 - 1 / c) ^ 3 < (mlsGamma c) ^ 2 := by
  rw [mlsGamma_of_le hc2]
  set x : ℝ := 1 - 1 / c
  have hx0 : 0 < x := by
    simp only [x]
    rw [sub_pos, div_lt_one (by linarith)]
    exact hc1
  have hx1 : x < 1 := by
    simp only [x]
    have : 0 < 1 / c := by positivity
    linarith
  have hinvx : 1 / x = c / (c - 1) := by
    simp only [x]
    field_simp [show c ≠ 0 by linarith, show c - 1 ≠ 0 by linarith]
  have hlt := inv_log_inv_sq_gt hx0 hx1
  rw [hinvx] at hlt
  have hsq : (x / (20 * Real.log (c / (c - 1)))) ^ 2 =
      (1 / 400 : ℝ) * x ^ 2 * (1 / (Real.log (c / (c - 1))) ^ 2) := by ring
  rw [hsq]
  have hmul := mul_lt_mul_of_pos_left hlt (by positivity : 0 < (1 / 400 : ℝ) * x ^ 2)
  linarith

/-- Key inequality of Section 3 (`main.tex:1171`, `1196`, Figure 2):
For every `ε ∈ [0, 1/2]`, `2 * Real.exp (-ε ^ 2 / 2) ≤ 2 - ε ^ 2 / 4`. -/
theorem two_mul_exp_le_two_sub_sq_div_four {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    2 * Real.exp (-(ε ^ 2) / 2) ≤ 2 - ε ^ 2 / 4 := by
  have hu0 : 0 ≤ ε ^ 2 / 2 := by positivity
  have hu1 : ε ^ 2 / 2 ≤ 1 := by nlinarith
  have h := exp_neg_le_one_sub_half hu0 hu1
  have heq : -(ε ^ 2) / 2 = -(ε ^ 2 / 2) := by ring
  rw [heq]
  nlinarith

end AuxiliaryBounds

end Papers.arxiv_2606_18807
