module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anish Gupta, "Edges of the uniform random
   forest of $K_n$ are pairwise negatively correlated for every $n$", arXiv:2609.26134 (v1),
   https://arxiv.org/abs/2609.26134. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26134.Defs
public import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Robbins Stirling Bounds, Power Sums, and Verified Rational Enclosures

This module establishes the elementary analytic inequalities, power-sum majorants, and certified
one-sided rational enclosures for $e$, $e^{\pm x}$, $\pi$, $\sqrt{2\pi}$, and $\zeta(3/2)$,
together with the closed-form rational majorant certificates used across the asymptotic forest,
component-moment, degree-square, and correlation-gap estimates on $K_n$, proved under standard
Lean axioms.

## Main declarations

* `log_one_sub_le_neg_sub_sq_div_two`, `log_one_sub_le_neg`,
  `neg_sub_sq_div_two_one_sub_le_log_one_sub`: two-sided power-series inequalities for
  $\log(1 - x)$ on $[0, 1)$.
* `robbins_factorial_lower`, `robbins_factorial_upper`, `robbins_factorial_bounds`,
  `choose_le_stirling`: Robbins's sharpening of Stirling's formula for $s!$ ($s \ge 1$) and the
  resulting uniform upper bound on $\binom{n}{k}$ ($1 \le k \le n - 1$).
* `rpow_neg_five_halves_le_sub`, `sum_Ioc_rpow_neg_five_halves_le`,
  `sum_Ioc_rpow_neg_five_halves_le_head`, `tsum_rpow_neg_five_halves_tail_le`: mean-value
  telescoping upper bounds for finite and infinite sums of $m^{-5/2}$.
* `rpow_neg_three_halves_le_midpoint_diff`, `sum_Ioc_rpow_neg_three_halves_le_midpoint`,
  `sum_Ioc_rpow_neg_three_halves_le_two_div_sqrt`,
  `sum_Icc_rpow_neg_three_halves_le_sum_add_tail`, `tsum_rpow_neg_three_halves_le_sum_add_tail`:
  midpoint-convexity tail bounds for $\sum j^{-3/2}$ and $\zeta(3/2)$.
* `floorRat`, `ceilRat`, `eloRat`, `ehiRat`, `expFracLb`, `expFracUb`, `expPosLb`, `expPosUb`,
  `expNegLb`, `expNegUb`, `sqrtLo`, `sqrtHi`, `piLo`, `piHi`, `sqrtTwoPiLo`, `invSqrtTwoPiHi`,
  `zeta32Ub`, `tailPow52BoundedUb`, `tailPow52Ub`, `rpowFiveHalvesUb`: computable outward-rounded
  rational enclosures and their real soundness theorems.
* `thmUMiddleRat`, `thmUFarRat`, `limitKernelLb`, `limitKernelUb`, `thmMeanLowerRat`,
  `thmMeanHeadRat`, `thmMeanTailRat`, `lemC4HeadRat`, `lemC4M1Rat`, `lemC4M2Rat`, `lemC4M3Rat`,
  `lemC4FarRat`, `lemC4NegRat`, `assemblyDeltaBound_eq`, `exp_enclosure_grid_tight`: verified
  rational and real bounds for the analytic majorants and grid tightness.

## Source correspondence

* `arXiv:2609.26134v1`, Section 4 (logarithm inequalities, Lemmas 4.1–4.2, and the middle/far
  blocks of Theorem 4.7), Section 5 (analytic constants of Theorem 5.2), Section 6
  (discarded-block constant `\mathrm{NEG}` of Lemma 6.4), Section 7 (disjoint-orbit assembly
  margin), and Appendix A.1 (Remark A.1).
-/

public section

namespace Papers.arxiv_2609_26134

open scoped BigOperators

/-! ### Elementary logarithm bounds and Robbins / binomial estimates -/

/-- Quadratic upper bound $\log(1 - x) \le -x - x^2 / 2$ for $0 \le x < 1$ obtained by truncating
the power series $-\sum_{i \ge 1} x^i / i$ after two terms. -/
theorem log_one_sub_le_neg_sub_sq_div_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log (1 - x) ≤ -x - x ^ 2 / 2 := by
  have hsum := Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg hx0])
  have hle : ∑ n ∈ Finset.range 2, x ^ (n + 1) / ((n : ℝ) + 1) ≤ -Real.log (1 - x) := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.sum_le_tsum (Finset.range 2) fun _ _ ↦ by positivity
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, Nat.cast_one] at hle
  linarith

/-- Linear upper bound $\log(1 - x) \le -x$ for $0 \le x < 1$. -/
theorem log_one_sub_le_neg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log (1 - x) ≤ -x := by
  linarith [log_one_sub_le_neg_sub_sq_div_two hx0 hx1, sq_nonneg x]

/-- Geometric-tail lower bound $-x - \frac{x^2}{2(1 - x)} \le \log(1 - x)$ for $0 \le x < 1$. -/
theorem neg_sub_sq_div_two_one_sub_le_log_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    -x - x ^ 2 / (2 * (1 - x)) ≤ Real.log (1 - x) := by
  have habs : |x| < 1 := by rwa [abs_of_nonneg hx0]
  have hlog := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_pow_div_log_of_abs_lt_one habs)
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one] at hlog
  have hgeom : HasSum (fun n : ℕ ↦ (x ^ 2 / 2) * x ^ n) (x ^ 2 / (2 * (1 - x))) := by
    have hg := (hasSum_geometric_of_lt_one hx0 hx1).mul_left (x ^ 2 / 2)
    have hrew : x ^ 2 / 2 * (1 - x)⁻¹ = x ^ 2 / (2 * (1 - x)) := by
      field_simp [sub_ne_zero.mpr hx1.ne']
    rwa [hrew] at hg
  have hterm : ∀ n : ℕ, x ^ (n + 1 + 1) / ((n + 1 : ℕ) + 1 : ℝ) ≤ (x ^ 2 / 2) * x ^ n := by
    intro n
    have hden : (2 : ℝ) ≤ ((n + 1 : ℕ) + 1 : ℝ) := by norm_cast; omega
    have hdiv := div_le_div_of_nonneg_left (pow_nonneg hx0 (n + 2)) (by norm_num) hden
    exact hdiv.trans_eq (by ring)
  linarith [hasSum_le hterm hlog hgeom]

/-- Robbins lower bound $\sqrt{2\pi s}\,(s / e)^s e^{1/(12s + 1)} \le s!$ for $s \ge 1$. -/
theorem robbins_factorial_lower {s : ℕ} (hs : 1 ≤ s) :
    Real.sqrt (2 * Real.pi * (s : ℝ)) * ((s : ℝ) / Real.exp 1) ^ s *
      Real.exp (1 / (12 * (s : ℝ) + 1)) ≤ (s.factorial : ℝ) :=
  (Real.stirling_robbins_lt_factorial hs).le

/-- Robbins upper bound $s! \le \sqrt{2\pi s}\,(s / e)^s e^{1/(12s)}$ for $s \ge 1$. -/
theorem robbins_factorial_upper {s : ℕ} (hs : 1 ≤ s) :
    (s.factorial : ℝ) ≤
      Real.sqrt (2 * Real.pi * (s : ℝ)) * ((s : ℝ) / Real.exp 1) ^ s *
        Real.exp (1 / (12 * (s : ℝ))) :=
  (Real.factorial_lt_stirling_robbins hs).le

/-- Two-sided Robbins factorial inequality for $s \ge 1$. -/
theorem robbins_factorial_bounds {s : ℕ} (hs : 1 ≤ s) :
    Real.sqrt (2 * Real.pi * (s : ℝ)) * ((s : ℝ) / Real.exp 1) ^ s *
        Real.exp (1 / (12 * (s : ℝ) + 1)) ≤ (s.factorial : ℝ) ∧
      (s.factorial : ℝ) ≤
        Real.sqrt (2 * Real.pi * (s : ℝ)) * ((s : ℝ) / Real.exp 1) ^ s *
          Real.exp (1 / (12 * (s : ℝ))) :=
  ⟨robbins_factorial_lower hs, robbins_factorial_upper hs⟩

private theorem pow_mul_sqrt_eq_rpow_add_half {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) ^ m * Real.sqrt (m : ℝ) = (m : ℝ) ^ ((m : ℝ) + 1 / 2) := by
  rw [Real.rpow_add (Nat.cast_pos.mpr hm), Real.rpow_natCast, Real.sqrt_eq_rpow, one_div]

/-- Uniform Stirling–Robbins upper bound
$\binom{n}{k} \le \frac{n^{n + 1/2}}{\sqrt{2\pi}\, k^{k + 1/2} (n - k)^{n - k + 1/2}}$
for all integers $1 \le k \le n - 1$. -/
theorem choose_le_stirling {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (n.choose k : ℝ) ≤
      (n : ℝ) ^ ((n : ℝ) + 1 / 2) /
        (Real.sqrt (2 * Real.pi) * (k : ℝ) ^ ((k : ℝ) + 1 / 2) *
          ((n - k : ℕ) : ℝ) ^ (((n - k : ℕ) : ℝ) + 1 / 2)) := by
  have hn1 : 1 ≤ n := by omega
  have hkn_le : k ≤ n := by omega
  set m := n - k
  have hnk1 : 1 ≤ m := by omega
  have hchoose :
      (n.choose k : ℝ) * ((k.factorial : ℝ) * (m.factorial : ℝ)) = (n.factorial : ℝ) := by
    exact_mod_cast (mul_assoc (n.choose k) k.factorial m.factorial).symm.trans
      (Nat.choose_mul_factorial_mul_factorial hkn_le)
  have hprod_lo := mul_le_mul (robbins_factorial_lower hk1) (robbins_factorial_lower hnk1)
    (by positivity) (by positivity)
  have hexp_le_one :
      Real.exp (1 / (12 * (n : ℝ))) ≤
        Real.exp (1 / (12 * (k : ℝ) + 1)) * Real.exp (1 / (12 * (m : ℝ) + 1)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hkl : (k + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k < n)
    have hdiv := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 12 * (k : ℝ) + 1)
      (by linarith : 12 * (k : ℝ) + 1 ≤ 12 * (n : ℝ))
    linarith [show (0 : ℝ) ≤ 1 / (12 * (m : ℝ) + 1) by positivity]
  have hexp_pow : (Real.exp 1) ^ k * (Real.exp 1) ^ m = (Real.exp 1) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hkn_le]
  set B := (n : ℝ) ^ ((n : ℝ) + 1 / 2) /
    (Real.sqrt (2 * Real.pi) * (k : ℝ) ^ ((k : ℝ) + 1 / 2) * (m : ℝ) ^ ((m : ℝ) + 1 / 2))
  have halg : Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n =
      B * (Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k *
        (Real.sqrt (2 * Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m)) := by
    dsimp [B]
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    rw [Real.sqrt_mul h2pi (n : ℝ), Real.sqrt_mul h2pi (k : ℝ), Real.sqrt_mul h2pi (m : ℝ),
      ← pow_mul_sqrt_eq_rpow_add_half hn1, ← pow_mul_sqrt_eq_rpow_add_half hk1,
      ← pow_mul_sqrt_eq_rpow_add_half hnk1, div_pow, div_pow, div_pow]
    have he0 : (Real.exp 1) ^ n ≠ 0 := by positivity
    have hek : (Real.exp 1) ^ k ≠ 0 := by positivity
    have hem : (Real.exp 1) ^ m ≠ 0 := by positivity
    have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    have hks : (k : ℝ) ^ k * Real.sqrt (k : ℝ) ≠ 0 := by positivity
    have hms : (m : ℝ) ^ m * Real.sqrt (m : ℝ) ≠ 0 := by positivity
    field_simp
    rw [← hexp_pow]
  have hchain : (n.choose k : ℝ) * ((k.factorial : ℝ) * (m.factorial : ℝ)) ≤
      B * ((k.factorial : ℝ) * (m.factorial : ℝ)) := by
    calc
      (n.choose k : ℝ) * ((k.factorial : ℝ) * (m.factorial : ℝ)) = (n.factorial : ℝ) := hchoose
      _ ≤ Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n *
            Real.exp (1 / (12 * (n : ℝ))) := robbins_factorial_upper hn1
      _ ≤ Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n *
            (Real.exp (1 / (12 * (k : ℝ) + 1)) * Real.exp (1 / (12 * (m : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hexp_le_one (by positivity)
      _ = B * ((Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k *
            Real.exp (1 / (12 * (k : ℝ) + 1))) *
          (Real.sqrt (2 * Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m *
            Real.exp (1 / (12 * (m : ℝ) + 1)))) := by rw [halg]; ring
      _ ≤ B * ((k.factorial : ℝ) * (m.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_lo (by positivity)
  exact le_of_mul_le_mul_right hchain (by positivity)

/-! ### Power-sum integral and midpoint-convexity bounds -/

/-- Single-step antitone integral comparison
$m^{-5/2} \le \frac{2}{3}\big((m - 1)^{-3/2} - m^{-3/2}\big)$ for $m \ge 2$. -/
theorem rpow_neg_five_halves_le_sub {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ) ^ (-5 / 2 : ℝ) ≤
      (2 / 3 : ℝ) * (((m - 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) - (m : ℝ) ^ (-3 / 2 : ℝ)) := by
  set a : ℝ := ((m - 1 : ℕ) : ℝ)
  set b : ℝ := (m : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr (by omega)
  have hab : a < b := by change ((m - 1 : ℕ) : ℝ) < (m : ℝ); exact_mod_cast (by omega : m - 1 < m)
  have hsub : b - a = 1 := by simp [a, b, Nat.cast_sub (by omega : 1 ≤ m)]
  let g : ℝ → ℝ := fun x ↦ -(2 / 3 : ℝ) * x ^ (-3 / 2 : ℝ)
  have hg_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt g (x ^ (-5 / 2 : ℝ)) x := fun x hx ↦ by
    convert (Real.hasDerivAt_rpow_const (p := (-3 / 2 : ℝ))
      (Or.inl (ha_pos.trans hx.1).ne')).const_mul (-(2 / 3 : ℝ)) using 1
    ring_nf
  have hg_cont : ContinuousOn g (Set.Icc a b) := fun x hx ↦
    ((Real.continuousAt_rpow_const x (-3 / 2 : ℝ)
      (Or.inl (ha_pos.trans_le hx.1).ne')).const_mul (-(2 / 3 : ℝ))).continuousWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ x ^ (-5 / 2 : ℝ)) hab
    hg_cont hg_deriv
  have hmono := Real.rpow_le_rpow_of_nonpos (ha_pos.trans hc_mem.1) hc_mem.2.le
    (by norm_num : (-5 / 2 : ℝ) ≤ 0)
  rw [hc_eq, hsub, div_one] at hmono
  linarith [show g b - g a = (2 / 3 : ℝ) * (a ^ (-3 / 2 : ℝ) - b ^ (-3 / 2 : ℝ)) by dsimp [g]; ring]

/-- Finite telescoping bound
$\sum_{m = a + 1}^{b} m^{-5/2} \le \frac{2}{3}\big(a^{-3/2} - b^{-3/2}\big)$ for $1 \le a \le b$. -/
theorem sum_Ioc_rpow_neg_five_halves_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ m ∈ Finset.Ioc a b, (m : ℝ) ^ (-5 / 2 : ℝ) ≤
      (2 / 3 : ℝ) * ((a : ℝ) ^ (-3 / 2 : ℝ) - (b : ℝ) ^ (-3 / 2 : ℝ)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Ioc_succ_top hak]
    have hstep := rpow_neg_five_halves_le_sub (m := k + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    linarith

/-- Uniform tail bound $\sum_{m = a + 1}^{N} m^{-5/2} \le \frac{2}{3} a^{-3/2}$ for $a \ge 1$. -/
theorem sum_Ioc_rpow_neg_five_halves_le_head {a N : ℕ} (ha : 1 ≤ a) :
    ∑ m ∈ Finset.Ioc a N, (m : ℝ) ^ (-5 / 2 : ℝ) ≤
      (2 / 3 : ℝ) * (a : ℝ) ^ (-3 / 2 : ℝ) := by
  by_cases h : a ≤ N
  · linarith [sum_Ioc_rpow_neg_five_halves_le ha h,
      show (0 : ℝ) ≤ (N : ℝ) ^ (-3 / 2 : ℝ) by positivity]
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity

private theorem tsum_le_of_range_sum_le {f : ℕ → ℝ} {C : ℝ} (hf : ∀ n, 0 ≤ f n)
    (hC : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), f n ≤ C) : (∑' n, f n) ≤ C := by
  refine Real.tsum_le_of_sum_le hf fun u ↦ ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))) fun n _ _ ↦ hf n).trans (hC (u.sup id))

/-- Infinite tail bound $\sum_{m > a} m^{-5/2} \le \frac{2}{3} a^{-3/2}$ for $a \ge 1$. -/
theorem tsum_rpow_neg_five_halves_tail_le {a : ℕ} (ha : 1 ≤ a) :
    (∑' m : ℕ, if a < m then (m : ℝ) ^ (-5 / 2 : ℝ) else 0) ≤
      (2 / 3 : ℝ) * (a : ℝ) ^ (-3 / 2 : ℝ) := by
  refine tsum_le_of_range_sum_le (fun _ ↦ by split_ifs <;> positivity) fun N ↦ ?_
  have heq : (∑ m ∈ Finset.range (N + 1), if a < m then (m : ℝ) ^ (-5 / 2 : ℝ) else 0) =
      ∑ m ∈ Finset.Ioc a N, (m : ℝ) ^ (-5 / 2 : ℝ) := by
    rw [← Finset.sum_filter]; congr 1; ext m; simp [Finset.mem_Ioc, and_comm]
  exact heq.trans_le (sum_Ioc_rpow_neg_five_halves_le_head ha)

private theorem rpow_neg_three_halves_symmetric_nonneg {x t : ℝ} (ht : 0 < t) (hxt : 0 < x - t) :
    0 ≤ (x + t) ^ (-3 / 2 : ℝ) + (x - t) ^ (-3 / 2 : ℝ) - 2 * x ^ (-3 / 2 : ℝ) := by
  let f : ℝ → ℝ := fun u ↦ u ^ (-3 / 2 : ℝ)
  let f' : ℝ → ℝ := fun u ↦ (-3 / 2 : ℝ) * u ^ (-5 / 2 : ℝ)
  have hderiv : ∀ u : ℝ, 0 < u → HasDerivAt f (f' u) u := fun u hu ↦ by
    convert Real.hasDerivAt_rpow_const (x := u) (p := (-3 / 2 : ℝ)) (Or.inl hu.ne') using 1
    dsimp [f']; ring_nf
  have hcont : ∀ a b : ℝ, 0 < a → ContinuousOn f (Set.Icc a b) := fun a _ ha u hu ↦
    (Real.continuousAt_rpow_const u (-3 / 2 : ℝ) (Or.inl (ha.trans_le hu.1).ne')).continuousWithinAt
  obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : x - t < x)
    (hcont (x - t) x hxt) (fun u hu ↦ hderiv u (hxt.trans hu.1))
  obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : x < x + t)
    (hcont x (x + t) (by linarith)) (fun u hu ↦ hderiv u ((by linarith : 0 < x).trans hu.1))
  have hrpow := Real.rpow_le_rpow_of_nonpos (hxt.trans hc₁_mem.1)
    (hc₁_mem.2.le.trans hc₂_mem.1.le) (by norm_num : (-5 / 2 : ℝ) ≤ 0)
  have hf' : f' c₁ ≤ f' c₂ := by dsimp [f']; linarith
  rw [show x - (x - t) = t by ring, eq_div_iff ht.ne'] at hc₁_eq
  rw [show (x + t) - x = t by ring, eq_div_iff ht.ne'] at hc₂_eq
  have hmul := mul_le_mul_of_nonneg_left hf' ht.le
  dsimp [f] at hc₁_eq hc₂_eq
  linarith

/-- Midpoint convexity inequality
$j^{-3/2} \le 2\big((j - 1/2)^{-1/2} - (j + 1/2)^{-1/2}\big)$ for every integer $j \ge 1$. -/
theorem rpow_neg_three_halves_le_midpoint_diff {j : ℕ} (hj : 1 ≤ j) :
    (j : ℝ) ^ (-3 / 2 : ℝ) ≤
      2 * (((j : ℝ) - 1 / 2) ^ (-1 / 2 : ℝ) - ((j : ℝ) + 1 / 2) ^ (-1 / 2 : ℝ)) := by
  have hj_ge : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  let φ : ℝ → ℝ :=
    fun t ↦ -2 * ((j : ℝ) + t) ^ (-1 / 2 : ℝ) - (-2 * ((j : ℝ) - t) ^ (-1 / 2 : ℝ)) -
      2 * t * (j : ℝ) ^ (-3 / 2 : ℝ)
  let φ' : ℝ → ℝ :=
    fun t ↦ ((j : ℝ) + t) ^ (-3 / 2 : ℝ) + ((j : ℝ) - t) ^ (-3 / 2 : ℝ) -
      2 * (j : ℝ) ^ (-3 / 2 : ℝ)
  have hφ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt φ (φ' t) t := by
    intro t ht
    have hp1 : 0 < (j : ℝ) + t := by linarith [ht.1]
    have hp2 : 0 < (j : ℝ) - t := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s ↦ -2 * ((j : ℝ) + s) ^ (-1 / 2 : ℝ))
        (((j : ℝ) + t) ^ (-3 / 2 : ℝ)) t := by
      convert (((hasDerivAt_id t).const_add (j : ℝ)).rpow_const
        (p := (-1 / 2 : ℝ)) (Or.inl hp1.ne')).const_mul (-2 : ℝ) using 1
      · ext s; simp
      · simp; ring_nf
    have hd2 : HasDerivAt (fun s ↦ -2 * ((j : ℝ) - s) ^ (-1 / 2 : ℝ))
        (-(((j : ℝ) - t) ^ (-3 / 2 : ℝ))) t := by
      convert (((hasDerivAt_id t).const_sub (j : ℝ)).rpow_const
        (p := (-1 / 2 : ℝ)) (Or.inl hp2.ne')).const_mul (-2 : ℝ) using 1
      · ext s; simp
      · simp; ring_nf
    have hd3 : HasDerivAt (fun s ↦ 2 * s * (j : ℝ) ^ (-3 / 2 : ℝ))
        (2 * (j : ℝ) ^ (-3 / 2 : ℝ)) t := by
      simpa [mul_assoc, mul_comm] using
        (hasDerivAt_id t).const_mul (2 * (j : ℝ) ^ (-3 / 2 : ℝ))
    convert (hd1.sub hd2).sub hd3 using 1
    dsimp [φ']; ring
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) (1 / 2)) := fun t ht ↦ by
    have hc1 := ((Real.continuousAt_rpow_const ((j : ℝ) + t) (-1 / 2 : ℝ)
      (Or.inl (by linarith [ht.1] : (j : ℝ) + t ≠ 0))).const_mul (-2 : ℝ)).comp
      (continuous_const.add continuous_id).continuousAt
    have hc2 := ((Real.continuousAt_rpow_const ((j : ℝ) - t) (-1 / 2 : ℝ)
      (Or.inl (by linarith [ht.2] : (j : ℝ) - t ≠ 0))).const_mul (-2 : ℝ)).comp
      (continuous_const.sub continuous_id).continuousAt
    exact ((hc1.sub hc2).sub
      ((continuous_const.mul continuous_id).mul continuous_const).continuousAt).continuousWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' (by norm_num : (0 : ℝ) < 1 / 2)
    hφ_cont hφ_deriv
  have hφ'c : 0 ≤ φ' c := rpow_neg_three_halves_symmetric_nonneg (x := (j : ℝ)) hc_mem.1
    (by linarith [hc_mem.2])
  have hφ0 : φ 0 = 0 := by dsimp [φ]; ring_nf
  rw [hφ0, sub_zero, sub_zero] at hc_eq
  have hnonneg : 0 ≤ φ (1 / 2) := by linarith [show φ (1 / 2) = (1 / 2) * φ' c by rw [hc_eq]; ring]
  dsimp [φ] at hnonneg; linarith

/-- Telescoped midpoint bound on $\sum_{j = J + 1}^{N} j^{-3/2}$ for $J \le N$. -/
theorem sum_Ioc_rpow_neg_three_halves_le_midpoint {J N : ℕ} (hJN : J ≤ N) :
    ∑ j ∈ Finset.Ioc J N, (j : ℝ) ^ (-3 / 2 : ℝ) ≤
      2 * (((J : ℝ) + 1 / 2) ^ (-1 / 2 : ℝ) - ((N : ℝ) + 1 / 2) ^ (-1 / 2 : ℝ)) := by
  induction N, hJN using Nat.le_induction with
  | base => simp
  | succ k hJk ih =>
    rw [Finset.sum_Ioc_succ_top hJk]
    have hstep := rpow_neg_three_halves_le_midpoint_diff (j := k + 1) (by omega)
    rw [show ((k + 1 : ℕ) : ℝ) - 1 / 2 = (k : ℝ) + 1 / 2 by push_cast; ring] at hstep
    linarith

private theorem rpow_neg_one_half_eq_one_div_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-1 / 2 : ℝ) = 1 / Real.sqrt x := by
  rw [show (-1 / 2 : ℝ) = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg hx, ← Real.sqrt_eq_rpow,
    one_div]

/-- Uniform midpoint tail bound
$\sum_{j = J + 1}^{N} j^{-3/2} \le \frac{2}{\sqrt{J + 1/2}}$ for all $J, N \in \mathbb{N}$. -/
theorem sum_Ioc_rpow_neg_three_halves_le_two_div_sqrt (J N : ℕ) :
    ∑ j ∈ Finset.Ioc J N, (j : ℝ) ^ (-3 / 2 : ℝ) ≤
      2 / Real.sqrt ((J : ℝ) + 1 / 2) := by
  by_cases hJN : J ≤ N
  · have hsum := sum_Ioc_rpow_neg_three_halves_le_midpoint hJN
    rw [rpow_neg_one_half_eq_one_div_sqrt (by positivity), mul_sub, mul_one_div] at hsum
    linarith [show (0 : ℝ) ≤ ((N : ℝ) + 1 / 2) ^ (-1 / 2 : ℝ) by positivity]
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity

/-- Head-plus-midpoint-tail bound
$\sum_{j = 1}^{N} j^{-3/2} \le \sum_{j = 1}^{J} j^{-3/2} + \frac{2}{\sqrt{J + 1/2}}$ for all
$J, N \in \mathbb{N}$. -/
theorem sum_Icc_rpow_neg_three_halves_le_sum_add_tail (J N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ (-3 / 2 : ℝ) ≤
      (∑ j ∈ Finset.Icc 1 J, (j : ℝ) ^ (-3 / 2 : ℝ)) + 2 / Real.sqrt ((J : ℝ) + 1 / 2) := by
  by_cases hJN : J ≤ N
  · have hunion : Finset.Icc 1 N = Finset.Icc 1 J ∪ Finset.Ioc J N := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 J) (Finset.Ioc J N) := by
      rw [Finset.disjoint_left]
      intro j h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]
    linarith [sum_Ioc_rpow_neg_three_halves_le_two_div_sqrt J N]
  · have hsub : Finset.Icc 1 N ⊆ Finset.Icc 1 J := fun j hj ↦ by
      simp only [Finset.mem_Icc] at hj ⊢; omega
    linarith [Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : ℕ ↦ (j : ℝ) ^ (-3 / 2 : ℝ))
      hsub fun _ _ _ ↦ by positivity,
      show (0 : ℝ) ≤ 2 / Real.sqrt ((J : ℝ) + 1 / 2) by positivity]

private theorem sum_range_rpow_neg_three_halves (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), (j : ℝ) ^ (-3 / 2 : ℝ) =
      ∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ (-3 / 2 : ℝ) := by
  have hunion : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hunion, Finset.sum_insert (by simp), Nat.cast_zero,
    Real.zero_rpow (by norm_num : (-3 / 2 : ℝ) ≠ 0), zero_add]

/-- Infinite series midpoint bound
$\sum_{j = 0}^{\infty} j^{-3/2} \le \sum_{j = 1}^{J} j^{-3/2} + \frac{2}{\sqrt{J + 1/2}}$
(where $0^{-3/2} = 0$ in `ℝ`). -/
theorem tsum_rpow_neg_three_halves_le_sum_add_tail (J : ℕ) :
    (∑' j : ℕ, (j : ℝ) ^ (-3 / 2 : ℝ)) ≤
      (∑ j ∈ Finset.Icc 1 J, (j : ℝ) ^ (-3 / 2 : ℝ)) + 2 / Real.sqrt ((J : ℝ) + 1 / 2) :=
  tsum_le_of_range_sum_le (fun _ ↦ by positivity) fun N ↦
    (sum_range_rpow_neg_three_halves N).trans_le (sum_Icc_rpow_neg_three_halves_le_sum_add_tail J N)

/-! ### Computable outward-rounded rational enclosures -/

/-- Outward downward rational rounding $\lfloor q S \rfloor / S$ at positive integer scale $S$. -/
@[expose]
def floorRat (q : ℚ) (S : ℕ) : ℚ := (⌊q * (S : ℚ)⌋ : ℚ) / (S : ℚ)

theorem floorRat_def (q : ℚ) (S : ℕ) :
    floorRat q S = (⌊q * (S : ℚ)⌋ : ℚ) / (S : ℚ) := by rfl

/-- Outward upward rational rounding $\lceil q S \rceil / S$ at positive integer scale $S$. -/
@[expose]
def ceilRat (q : ℚ) (S : ℕ) : ℚ := (⌈q * (S : ℚ)⌉ : ℚ) / (S : ℚ)

theorem ceilRat_def (q : ℚ) (S : ℕ) :
    ceilRat q S = (⌈q * (S : ℚ)⌉ : ℚ) / (S : ℚ) := by rfl

/-- `floorRat q S` never exceeds `q` for `S > 0`. -/
theorem floorRat_le (q : ℚ) {S : ℕ} (hS : 0 < S) : floorRat q S ≤ q := by
  rw [floorRat_def, div_le_iff₀ (Nat.cast_pos.mpr hS)]; exact Int.floor_le (q * (S : ℚ))

/-- Real-cast lower soundness of `floorRat`. -/
theorem cast_floorRat_le (q : ℚ) {S : ℕ} (hS : 0 < S) : (floorRat q S : ℝ) ≤ (q : ℝ) := by
  exact_mod_cast floorRat_le q hS

/-- `ceilRat q S` is always at least `q` for `S > 0`. -/
theorem le_ceilRat (q : ℚ) {S : ℕ} (hS : 0 < S) : q ≤ ceilRat q S := by
  rw [ceilRat_def, le_div_iff₀ (Nat.cast_pos.mpr hS)]; exact Int.le_ceil (q * (S : ℚ))

/-- Real-cast upper soundness of `ceilRat`. -/
theorem le_cast_ceilRat (q : ℚ) {S : ℕ} (hS : 0 < S) : (q : ℝ) ≤ (ceilRat q S : ℝ) := by
  exact_mod_cast le_ceilRat q hS

/-- `floorRat` preserves nonnegativity. -/
theorem floorRat_nonneg {q : ℚ} (hq : 0 ≤ q) (S : ℕ) : 0 ≤ floorRat q S := by
  rw [floorRat_def]
  have hfl : (0 : ℤ) ≤ ⌊q * (S : ℚ)⌋ := Int.floor_nonneg.mpr (mul_nonneg hq (Nat.cast_nonneg S))
  exact div_nonneg (by exact_mod_cast hfl) (Nat.cast_nonneg S)

/-- `floorRat q S ≥ 1` whenever `1 ≤ q` and `S > 0`. -/
theorem one_le_floorRat {q : ℚ} (hq : 1 ≤ q) {S : ℕ} (hS : 0 < S) : 1 ≤ floorRat q S := by
  rw [floorRat_def, le_div_iff₀ (Nat.cast_pos.mpr hS), one_mul]
  exact_mod_cast Int.le_floor.mpr (by simpa using mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg S))

/-- Lower rational enclosure $E_{\mathrm{lo}} = \sum_{i = 0}^{19} 1 / i!$ for $e$. -/
@[expose]
def eloRat : ℚ := ∑ i ∈ Finset.range 20, (1 : ℚ) / (i.factorial : ℚ)

theorem eloRat_def : eloRat = ∑ i ∈ Finset.range 20, (1 : ℚ) / (i.factorial : ℚ) := by rfl

/-- Upper rational enclosure $E_{\mathrm{hi}} = E_{\mathrm{lo}} + 2 / 20!$ for $e$. -/
@[expose]
def ehiRat : ℚ := eloRat + 2 / ((20 : ℕ).factorial : ℚ)

theorem ehiRat_def : ehiRat = eloRat + 2 / ((20 : ℕ).factorial : ℚ) := by rfl

private theorem eloRat_eq_val : eloRat = 82666416490601 / 30411275102208 := by
  norm_num [eloRat_def]

private theorem ehiRat_eq_val : ehiRat = 64836405090667451 / 23851980472320000 := by
  norm_num [ehiRat_def, eloRat_eq_val]

/-- `1 ≤ eloRat`. -/
theorem one_le_eloRat : (1 : ℚ) ≤ eloRat := by rw [eloRat_eq_val]; norm_num

/-- Lower soundness $(E_{\mathrm{lo}} : \mathbb{R}) \le e$. -/
theorem eloRat_le_exp_one : (eloRat : ℝ) ≤ Real.exp 1 := by
  rw [eloRat_def]; push_cast
  simpa [one_pow] using Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 20

/-- Upper soundness $e \le (E_{\mathrm{hi}} : \mathbb{R})$. -/
theorem exp_one_le_ehiRat : Real.exp 1 ≤ (ehiRat : ℝ) := by
  have hb := Real.exp_bound' (x := (1 : ℝ)) zero_le_one le_rfl (n := 20) (by omega)
  rw [ehiRat_def, eloRat_def]; push_cast
  have htail : (1 : ℝ) ^ 20 * ((20 : ℝ) + 1) / (((20 : ℕ).factorial : ℝ) * 20) ≤
      2 / ((20 : ℕ).factorial : ℝ) := by
    rw [one_pow, one_mul, div_le_div_iff₀ (by positivity)
      (Nat.cast_pos.mpr (Nat.factorial_pos 20))]
    linarith
  have hsum : (∑ m ∈ Finset.range 20, (1 : ℝ) ^ m / (m.factorial : ℝ)) =
      ∑ i ∈ Finset.range 20, 1 / (i.factorial : ℝ) := by simp
  linarith

/-- Truncated 18-term Maclaurin lower bound for $e^s$ on $s \ge 0$. -/
@[expose]
def expFracLb (s : ℚ) : ℚ := ∑ i ∈ Finset.range 18, s ^ i / (i.factorial : ℚ)

theorem expFracLb_def (s : ℚ) :
    expFracLb s = ∑ i ∈ Finset.range 18, s ^ i / (i.factorial : ℚ) := by rfl

/-- Truncated 18-term Maclaurin upper bound with geometric remainder for $e^s$ on $[0, 1]$. -/
@[expose]
def expFracUb (s : ℚ) : ℚ :=
  expFracLb s + (s ^ 18 / ((18 : ℕ).factorial : ℚ)) * (19 / 18)

theorem expFracUb_def (s : ℚ) :
    expFracUb s = expFracLb s + (s ^ 18 / ((18 : ℕ).factorial : ℚ)) * (19 / 18) := by rfl

@[simp] theorem expFracLb_zero : expFracLb 0 = 1 := by norm_num [expFracLb_def]

@[simp] theorem expFracUb_zero : expFracUb 0 = 1 := by norm_num [expFracUb_def, expFracLb_zero]

private theorem one_le_expFracLb {s : ℚ} (hs0 : 0 ≤ s) : 1 ≤ expFracLb s := by
  rw [expFracLb_def]
  simpa using Finset.single_le_sum (f := fun i : ℕ ↦ s ^ i / (i.factorial : ℚ))
    (fun i _ ↦ by positivity) (by simp : (0 : ℕ) ∈ Finset.range 18)

/-- Lower soundness of `expFracLb` for nonnegative rational inputs. -/
theorem expFracLb_le_exp {s : ℚ} (hs0 : 0 ≤ s) : (expFracLb s : ℝ) ≤ Real.exp (s : ℝ) := by
  rw [expFracLb_def]; push_cast; exact Real.sum_le_exp_of_nonneg (by exact_mod_cast hs0) 18

/-- Upper soundness of `expFracUb` on $0 \le s \le 1$. -/
theorem exp_le_expFracUb {s : ℚ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.exp (s : ℝ) ≤ (expFracUb s : ℝ) := by
  have hb := Real.exp_bound' (x := (s : ℝ)) (by exact_mod_cast hs0) (by exact_mod_cast hs1)
    (n := 18) (by omega)
  rw [expFracUb_def, expFracLb_def]; push_cast; exact hb.trans_eq (by ring)

/-- Outward-rounded lower rational bound for $e^x$ ($x \ge 0$) at scale $10^{40}$. -/
@[expose]
def expPosLb (x : ℚ) : ℚ :=
  floorRat (eloRat ^ ⌊x⌋.toNat * expFracLb (x - ⌊x⌋)) (10 ^ 40)

theorem expPosLb_def (x : ℚ) :
    expPosLb x = floorRat (eloRat ^ ⌊x⌋.toNat * expFracLb (x - ⌊x⌋)) (10 ^ 40) := by rfl

/-- Outward-rounded upper rational bound for $e^x$ ($x \ge 0$) at scale $10^{40}$. -/
@[expose]
def expPosUb (x : ℚ) : ℚ :=
  ceilRat (ehiRat ^ ⌊x⌋.toNat * expFracUb (x - ⌊x⌋)) (10 ^ 40)

theorem expPosUb_def (x : ℚ) :
    expPosUb x = ceilRat (ehiRat ^ ⌊x⌋.toNat * expFracUb (x - ⌊x⌋)) (10 ^ 40) := by rfl

/-- Outward-rounded lower rational bound for $e^{-t}$ ($t \ge 0$) at scale $10^{40}$. -/
@[expose]
def expNegLb (t : ℚ) : ℚ := floorRat (1 / expPosUb t) (10 ^ 40)

theorem expNegLb_def (t : ℚ) : expNegLb t = floorRat (1 / expPosUb t) (10 ^ 40) := by rfl

/-- Outward-rounded upper rational bound $\mathrm{EU}(t)$ for $e^{-t}$ ($t \ge 0$) at scale
$10^{40}$. -/
@[expose]
def expNegUb (t : ℚ) : ℚ := ceilRat (1 / expPosLb t) (10 ^ 40)

theorem expNegUb_def (t : ℚ) : expNegUb t = ceilRat (1 / expPosLb t) (10 ^ 40) := by rfl

@[simp]
theorem expPosLb_natCast (k : ℕ) : expPosLb (k : ℚ) = floorRat (eloRat ^ k) (10 ^ 40) := by
  rw [expPosLb_def, Int.floor_natCast, Int.toNat_natCast, Int.cast_natCast, sub_self,
    expFracLb_zero, mul_one]

@[simp]
theorem expPosUb_natCast (k : ℕ) : expPosUb (k : ℚ) = ceilRat (ehiRat ^ k) (10 ^ 40) := by
  rw [expPosUb_def, Int.floor_natCast, Int.toNat_natCast, Int.cast_natCast, sub_self,
    expFracUb_zero, mul_one]

/-- `1 ≤ expPosLb x` for every rational `x`. -/
theorem one_le_expPosLb (x : ℚ) : 1 ≤ expPosLb x := by
  rw [expPosLb_def]
  have hp : 1 ≤ eloRat ^ ⌊x⌋.toNat := one_le_pow₀ one_le_eloRat
  have hf : 1 ≤ expFracLb (x - ⌊x⌋) := one_le_expFracLb (sub_nonneg.mpr (Int.floor_le x))
  exact one_le_floorRat (by nlinarith) (by positivity)

/-- Strict positivity `0 < expPosLb x` for every rational `x`. -/
theorem expPosLb_pos (x : ℚ) : 0 < expPosLb x :=
  zero_lt_one.trans_le (one_le_expPosLb x)

private theorem exp_split_floor {x : ℚ} (hx : 0 ≤ x) :
    Real.exp (x : ℝ) = (Real.exp 1) ^ ⌊x⌋.toNat * Real.exp ((x - ⌊x⌋ : ℚ) : ℝ) := by
  have hnat : ((⌊x⌋.toNat : ℕ) : ℤ) = ⌊x⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hx)
  have hsplit : (x : ℝ) = (⌊x⌋.toNat : ℝ) + ((x - ⌊x⌋ : ℚ) : ℝ) := by
    push_cast; rw [← Int.cast_natCast, hnat]; ring
  rw [hsplit, Real.exp_add, ← Real.exp_nat_mul, mul_one]

/-- Universal lower soundness `(expPosLb x : ℝ) ≤ Real.exp x` for `0 ≤ x`. -/
theorem expPosLb_le_exp {x : ℚ} (hx : 0 ≤ x) : (expPosLb x : ℝ) ≤ Real.exp (x : ℝ) := by
  rw [expPosLb_def]
  have hs0 : 0 ≤ x - (⌊x⌋ : ℚ) := sub_nonneg.mpr (Int.floor_le x)
  have h1 := cast_floorRat_le (eloRat ^ ⌊x⌋.toNat * expFracLb (x - ⌊x⌋))
    (S := 10 ^ 40) (by positivity)
  have helo_nn : (0 : ℝ) ≤ (eloRat : ℝ) := by exact_mod_cast zero_le_one.trans one_le_eloRat
  have hfrac_nn : (0 : ℝ) ≤ (expFracLb (x - ⌊x⌋) : ℝ) := by
    exact_mod_cast zero_le_one.trans (one_le_expFracLb hs0)
  calc
    (floorRat (eloRat ^ ⌊x⌋.toNat * expFracLb (x - ⌊x⌋)) (10 ^ 40) : ℝ) ≤
        ((eloRat ^ ⌊x⌋.toNat * expFracLb (x - ⌊x⌋) : ℚ) : ℝ) := h1
    _ = (eloRat : ℝ) ^ ⌊x⌋.toNat * (expFracLb (x - ⌊x⌋) : ℝ) := by push_cast; rfl
    _ ≤ (Real.exp 1) ^ ⌊x⌋.toNat * Real.exp ((x - ⌊x⌋ : ℚ) : ℝ) :=
        mul_le_mul (pow_le_pow_left₀ helo_nn eloRat_le_exp_one _) (expFracLb_le_exp hs0)
          hfrac_nn (by positivity)
    _ = Real.exp (x : ℝ) := (exp_split_floor hx).symm

/-- Universal upper soundness `Real.exp x ≤ (expPosUb x : ℝ)` for `0 ≤ x`. -/
theorem exp_le_expPosUb {x : ℚ} (hx : 0 ≤ x) : Real.exp (x : ℝ) ≤ (expPosUb x : ℝ) := by
  rw [expPosUb_def]
  have hs0 : 0 ≤ x - (⌊x⌋ : ℚ) := sub_nonneg.mpr (Int.floor_le x)
  have hs1 : x - (⌊x⌋ : ℚ) ≤ 1 := by linarith [Int.lt_floor_add_one x]
  have hceil := le_cast_ceilRat (ehiRat ^ ⌊x⌋.toNat * expFracUb (x - ⌊x⌋))
    (S := 10 ^ 40) (by positivity)
  have hehi_pow_nn : (0 : ℝ) ≤ (ehiRat : ℝ) ^ ⌊x⌋.toNat :=
    pow_nonneg ((Real.exp_pos 1).le.trans exp_one_le_ehiRat) _
  calc
    Real.exp (x : ℝ) = (Real.exp 1) ^ ⌊x⌋.toNat * Real.exp ((x - ⌊x⌋ : ℚ) : ℝ) :=
        exp_split_floor hx
    _ ≤ (ehiRat : ℝ) ^ ⌊x⌋.toNat * (expFracUb (x - ⌊x⌋) : ℝ) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) exp_one_le_ehiRat _)
          (exp_le_expFracUb hs0 hs1) (by positivity) hehi_pow_nn
    _ = ((ehiRat ^ ⌊x⌋.toNat * expFracUb (x - ⌊x⌋) : ℚ) : ℝ) := by push_cast; rfl
    _ ≤ (ceilRat (ehiRat ^ ⌊x⌋.toNat * expFracUb (x - ⌊x⌋)) (10 ^ 40) : ℝ) := hceil

/-- Nonnegativity `0 ≤ expNegLb t` for `0 ≤ t`. -/
theorem expNegLb_nonneg {t : ℚ} (ht : 0 ≤ t) : 0 ≤ expNegLb t := by
  rw [expNegLb_def]
  have hub_pos : 0 < expPosUb t := by
    exact_mod_cast (Real.exp_pos (t : ℝ)).trans_le (exp_le_expPosUb ht)
  exact floorRat_nonneg (by positivity) (10 ^ 40)

/-- Universal lower soundness `(expNegLb t : ℝ) ≤ Real.exp (-t)` for `0 ≤ t`. -/
theorem expNegLb_le_exp_neg {t : ℚ} (ht : 0 ≤ t) : (expNegLb t : ℝ) ≤ Real.exp (-(t : ℝ)) := by
  rw [expNegLb_def, Real.exp_neg]
  calc
    (floorRat (1 / expPosUb t) (10 ^ 40) : ℝ) ≤ ((1 / expPosUb t : ℚ) : ℝ) :=
      cast_floorRat_le (1 / expPosUb t) (S := 10 ^ 40) (by positivity)
    _ = ((expPosUb t : ℝ))⁻¹ := by push_cast; rw [one_div]
    _ ≤ (Real.exp (t : ℝ))⁻¹ := inv_anti₀ (Real.exp_pos _) (exp_le_expPosUb ht)

/-- Universal upper soundness `Real.exp (-t) ≤ (expNegUb t : ℝ)` for `0 ≤ t`. -/
theorem exp_neg_le_expNegUb {t : ℚ} (ht : 0 ≤ t) : Real.exp (-(t : ℝ)) ≤ (expNegUb t : ℝ) := by
  rw [expNegUb_def, Real.exp_neg]
  have hlb_pos : (0 : ℝ) < (expPosLb t : ℝ) := by exact_mod_cast expPosLb_pos t
  calc
    (Real.exp (t : ℝ))⁻¹ ≤ ((expPosLb t : ℝ))⁻¹ := inv_anti₀ hlb_pos (expPosLb_le_exp ht)
    _ = ((1 / expPosLb t : ℚ) : ℝ) := by push_cast; rw [one_div]
    _ ≤ (ceilRat (1 / expPosLb t) (10 ^ 40) : ℝ) :=
      le_cast_ceilRat (1 / expPosLb t) (S := 10 ^ 40) (by positivity)

/-! ### Rational square-root, $\pi$, $\sqrt{2\pi}$, and $\zeta(3/2)$ enclosures -/

/-- Rational lower enclosure for $\sqrt{q}$ ($q \ge 0$) at $16$ decimal digits ($S = 10^{16}$). -/
@[expose]
def sqrtLo (q : ℚ) : ℚ :=
  (Nat.sqrt (q.num.toNat * 10 ^ 32 * q.den) : ℚ) / ((q.den : ℚ) * 10 ^ 16)

theorem sqrtLo_def (q : ℚ) :
    sqrtLo q = (Nat.sqrt (q.num.toNat * 10 ^ 32 * q.den) : ℚ) / ((q.den : ℚ) * 10 ^ 16) := by
  rfl

/-- Rational upper enclosure for $\sqrt{q}$ defined by $q / \mathrm{sqrtLo}(q)$ for $q > 0$. -/
@[expose]
def sqrtHi (q : ℚ) : ℚ := if q ≤ 0 then 0 else q / sqrtLo q

theorem sqrtHi_def (q : ℚ) : sqrtHi q = if q ≤ 0 then 0 else q / sqrtLo q := by rfl

/-- `sqrtLo q` is always nonnegative. -/
theorem sqrtLo_nonneg (q : ℚ) : 0 ≤ sqrtLo q := by rw [sqrtLo_def]; positivity

/-- Strict positivity `0 < sqrtLo q` whenever `1 / 10 ^ 32 ≤ q`. -/
theorem sqrtLo_pos {q : ℚ} (hq : (1 : ℚ) / 10 ^ 32 ≤ q) : 0 < sqrtLo q := by
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr ((by norm_num : (0 : ℚ) < 1 / 10 ^ 32).trans_le hq)
  have htoNat : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg hnum_pos.le
  have hprod : 1 ≤ q.num.toNat * 10 ^ 32 * q.den :=
    le_mul_of_one_le_of_le (by omega) q.pos
  have hsq : 1 ≤ Nat.sqrt (q.num.toNat * 10 ^ 32 * q.den) := Nat.le_sqrt.mpr (by simpa using hprod)
  rw [sqrtLo_def]
  exact div_pos (by exact_mod_cast (by omega : 0 < Nat.sqrt (q.num.toNat * 10 ^ 32 * q.den)))
    (mul_pos (Nat.cast_pos.mpr q.pos) (by positivity))

/-- Square-bound `(sqrtLo q) ^ 2 ≤ q` for `0 ≤ q`. -/
theorem sqrtLo_sq_le {q : ℚ} (hq : 0 ≤ q) : (sqrtLo q) ^ 2 ≤ q := by
  rw [sqrtLo_def]
  have htoNat : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  have hden_pos : (0 : ℚ) < q.den := Nat.cast_pos.mpr q.pos
  have hsq_rat : ((Nat.sqrt (q.num.toNat * 10 ^ 32 * q.den) : ℚ)) ^ 2 ≤
      (q.num.toNat : ℚ) * 10 ^ 32 * (q.den : ℚ) := by exact_mod_cast Nat.sqrt_le' _
  rw [show (q.num.toNat : ℚ) = (q.num : ℚ) by rw [← Int.cast_natCast, htoNat]] at hsq_rat
  rw [div_pow, div_le_iff₀ (by positivity)]
  calc
    (Nat.sqrt (q.num.toNat * 10 ^ 32 * q.den) : ℚ) ^ 2 ≤
        (q.num : ℚ) * 10 ^ 32 * (q.den : ℚ) := hsq_rat
    _ = q * ((q.den : ℚ) * 10 ^ 16) ^ 2 := by rw [← Rat.mul_den_eq_num]; ring

/-- Lower soundness `(sqrtLo q : ℝ) ≤ Real.sqrt q` for `0 ≤ q`. -/
theorem sqrtLo_le_sqrt {q : ℚ} (hq : 0 ≤ q) : (sqrtLo q : ℝ) ≤ Real.sqrt (q : ℝ) :=
  Real.le_sqrt_of_sq_le (by exact_mod_cast sqrtLo_sq_le hq)

private theorem pos_of_sqrtLo_pos {q : ℚ} (hlo : 0 < sqrtLo q) : 0 < q := by
  by_contra hq; push Not at hq
  rw [sqrtLo_def, Int.toNat_of_nonpos (Rat.num_nonpos.mpr hq)] at hlo; simp at hlo

/-- Upper soundness `Real.sqrt q ≤ (sqrtHi q : ℝ)` whenever `0 < sqrtLo q`. -/
theorem sqrt_le_sqrtHi_of_pos {q : ℚ} (hlo : 0 < sqrtLo q) :
    Real.sqrt (q : ℝ) ≤ (sqrtHi q : ℝ) := by
  have hq : 0 < q := pos_of_sqrtLo_pos hlo
  rw [sqrtHi_def, ite_eq_right_iff.mpr fun hle ↦ absurd hq (not_lt.mpr hle), Rat.cast_div,
    le_div_iff₀ (by exact_mod_cast hlo)]
  exact (mul_le_mul_of_nonneg_left (sqrtLo_le_sqrt hq.le) (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (by exact_mod_cast hq.le))

/-- Upper soundness `Real.sqrt q ≤ (sqrtHi q : ℝ)` when `q = 0` or `0 < sqrtLo q`. -/
theorem sqrt_le_sqrtHi {q : ℚ} (hlo : q = 0 ∨ 0 < sqrtLo q) :
    Real.sqrt (q : ℝ) ≤ (sqrtHi q : ℝ) := by
  rcases hlo with rfl | hpos
  · rw [sqrtHi_def]; simp
  · exact sqrt_le_sqrtHi_of_pos hpos

/-- Rational upper bound $q^2 \, \mathrm{sqrtHi}(q)$ for $q^{5/2}$. -/
@[expose]
def rpowFiveHalvesUb (q : ℚ) : ℚ := q ^ 2 * sqrtHi q

theorem rpowFiveHalvesUb_def (q : ℚ) : rpowFiveHalvesUb q = q ^ 2 * sqrtHi q := by rfl

/-- Soundness `(q : ℝ) ^ (5 / 2 : ℝ) ≤ (rpowFiveHalvesUb q : ℝ)` whenever `0 < sqrtLo q`. -/
theorem rpow_five_halves_le_rpowFiveHalvesUb {q : ℚ} (hlo : 0 < sqrtLo q) :
    (q : ℝ) ^ (5 / 2 : ℝ) ≤ (rpowFiveHalvesUb q : ℝ) := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast pos_of_sqrtLo_pos hlo
  rw [show (5 / 2 : ℝ) = ((2 : ℕ) : ℝ) + 1 / 2 by norm_num, Real.rpow_add hq, Real.rpow_natCast,
    ← Real.sqrt_eq_rpow, rpowFiveHalvesUb_def]
  push_cast; exact mul_le_mul_of_nonneg_left (sqrt_le_sqrtHi_of_pos hlo) (by positivity)

/-- Rational upper bound on $\sum_{m = a + 1}^{b} m^{-5/2}$ via outward square-root enclosures. -/
@[expose]
def tailPow52BoundedUb (a b : ℕ) : ℚ :=
  (2 / 3 : ℚ) / ((a : ℚ) * sqrtLo (a : ℚ)) - (2 / 3 : ℚ) / ((b : ℚ) * sqrtHi (b : ℚ))

theorem tailPow52BoundedUb_def (a b : ℕ) :
    tailPow52BoundedUb a b =
      (2 / 3 : ℚ) / ((a : ℚ) * sqrtLo (a : ℚ)) - (2 / 3 : ℚ) / ((b : ℚ) * sqrtHi (b : ℚ)) := by
  rfl

/-- Rational upper bound on $\sum_{m > a} m^{-5/2}$ via outward square-root enclosures. -/
@[expose]
def tailPow52Ub (a : ℕ) : ℚ := (2 / 3 : ℚ) / ((a : ℚ) * sqrtLo (a : ℚ))

theorem tailPow52Ub_def (a : ℕ) :
    tailPow52Ub a = (2 / 3 : ℚ) / ((a : ℚ) * sqrtLo (a : ℚ)) := by rfl

private theorem rpow_neg_three_halves_eq_inv_mul_sqrt {a : ℕ} (ha : 1 ≤ a) :
    (a : ℝ) ^ (-3 / 2 : ℝ) = 1 / ((a : ℝ) * Real.sqrt (a : ℝ)) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  rw [show (-3 / 2 : ℝ) = -((1 : ℝ) + 1 / 2) by norm_num, Real.rpow_neg ha_pos.le,
    Real.rpow_add ha_pos, Real.rpow_one, Real.sqrt_eq_rpow, one_div, one_div]

/-- Soundness of `tailPow52Ub` on arbitrary finite intervals `Finset.Ioc a N`. -/
theorem sum_Ioc_rpow_neg_five_halves_le_tailPow52Ub {a N : ℕ} (ha : 1 ≤ a)
    (hloa : 0 < sqrtLo (a : ℚ)) :
    ∑ m ∈ Finset.Ioc a N, (m : ℝ) ^ (-5 / 2 : ℝ) ≤ (tailPow52Ub a : ℝ) := by
  have h1 := sum_Ioc_rpow_neg_five_halves_le_head (N := N) ha
  rw [rpow_neg_three_halves_eq_inv_mul_sqrt ha, mul_one_div] at h1
  rw [tailPow52Ub_def]; push_cast
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (mul_pos ha_pos (by exact_mod_cast hloa))
    (mul_le_mul_of_nonneg_left (sqrtLo_le_sqrt (Nat.cast_nonneg a)) ha_pos.le))

/-- Soundness of `tailPow52BoundedUb` on bounded intervals `Finset.Ioc a b`. -/
theorem sum_Ioc_rpow_neg_five_halves_le_tailPow52BoundedUb {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hloa : 0 < sqrtLo (a : ℚ)) (hlob : 0 < sqrtLo (b : ℚ)) :
    ∑ m ∈ Finset.Ioc a b, (m : ℝ) ^ (-5 / 2 : ℝ) ≤ (tailPow52BoundedUb a b : ℝ) := by
  have hb1 : 1 ≤ b := ha.trans hab
  have h1 := sum_Ioc_rpow_neg_five_halves_le ha hab
  rw [rpow_neg_three_halves_eq_inv_mul_sqrt ha, rpow_neg_three_halves_eq_inv_mul_sqrt hb1] at h1
  rw [tailPow52BoundedUb_def]; push_cast
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb1
  have hdiv_a : (2 / 3 : ℝ) * (1 / ((a : ℝ) * Real.sqrt (a : ℝ))) ≤
      (2 / 3 : ℝ) / ((a : ℝ) * (sqrtLo (a : ℚ) : ℝ)) := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos ha_pos (by exact_mod_cast hloa))
      (mul_le_mul_of_nonneg_left (sqrtLo_le_sqrt (Nat.cast_nonneg a)) ha_pos.le)
  have hdiv_b : (2 / 3 : ℝ) / ((b : ℝ) * (sqrtHi (b : ℚ) : ℝ)) ≤
      (2 / 3 : ℝ) * (1 / ((b : ℝ) * Real.sqrt (b : ℝ))) := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hb_pos (Real.sqrt_pos.mpr hb_pos))
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrtHi_of_pos hlob) hb_pos.le)
  linarith

/-- Lower 20-decimal rational enclosure for $\pi$. -/
@[expose]
def piLo : ℚ := 314159265358979323846 / 10 ^ 20

theorem piLo_def : piLo = 314159265358979323846 / 10 ^ 20 := by rfl

/-- Upper 20-decimal rational enclosure for $\pi$. -/
@[expose]
def piHi : ℚ := 314159265358979323847 / 10 ^ 20

theorem piHi_def : piHi = 314159265358979323847 / 10 ^ 20 := by rfl

/-- `(piLo : ℝ) < Real.pi`. -/
theorem piLo_lt_pi : (piLo : ℝ) < Real.pi := by
  have h := Real.pi_gt_d20; rw [piLo_def]; push_cast; linarith

/-- `Real.pi < (piHi : ℝ)`. -/
theorem pi_lt_piHi : Real.pi < (piHi : ℝ) := by
  have h := Real.pi_lt_d20; rw [piHi_def]; push_cast; linarith

/-- Rational lower enclosure for $\sqrt{2\pi}$. -/
@[expose]
def sqrtTwoPiLo : ℚ := sqrtLo (2 * piLo)

theorem sqrtTwoPiLo_def : sqrtTwoPiLo = sqrtLo (2 * piLo) := by rfl

/-- Rational upper enclosure for $1 / \sqrt{2\pi}$. -/
@[expose]
def invSqrtTwoPiHi : ℚ := 1 / sqrtTwoPiLo

theorem invSqrtTwoPiHi_def : invSqrtTwoPiHi = 1 / sqrtTwoPiLo := by rfl

private theorem sqrtTwoPiLo_eq_val :
    sqrtTwoPiLo = 313328534328875062801838840932193169 / 125000000000000000000000000000000000 := by
  norm_num [sqrtTwoPiLo_def, sqrtLo_def, piLo_def]

private theorem invSqrtTwoPiHi_eq_val :
    invSqrtTwoPiHi =
      125000000000000000000000000000000000 / 313328534328875062801838840932193169 := by
  norm_num [invSqrtTwoPiHi_def, sqrtTwoPiLo_eq_val]

/-- Strict positivity `0 < sqrtTwoPiLo`. -/
theorem sqrtTwoPiLo_pos : 0 < sqrtTwoPiLo := by
  rw [sqrtTwoPiLo_def]; exact sqrtLo_pos (by rw [piLo_def]; norm_num)

/-- Lower soundness `(sqrtTwoPiLo : ℝ) ≤ Real.sqrt (2 * Real.pi)`. -/
theorem sqrtTwoPiLo_le_sqrt_two_pi : (sqrtTwoPiLo : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
  rw [sqrtTwoPiLo_def]
  exact (sqrtLo_le_sqrt (by rw [piLo_def]; norm_num)).trans
    (Real.sqrt_le_sqrt (by push_cast; linarith [piLo_lt_pi]))

/-- Upper soundness `1 / Real.sqrt (2 * Real.pi) ≤ (invSqrtTwoPiHi : ℝ)`. -/
theorem one_div_sqrt_two_pi_le_invSqrtTwoPiHi :
    1 / Real.sqrt (2 * Real.pi) ≤ (invSqrtTwoPiHi : ℝ) := by
  rw [invSqrtTwoPiHi_def]; push_cast
  exact one_div_le_one_div_of_le (by exact_mod_cast sqrtTwoPiLo_pos) sqrtTwoPiLo_le_sqrt_two_pi

private theorem sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.Icc (1 : ℕ) N, f k = ∑ i ∈ Finset.range N, f (i + 1) := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- Outward integer numerator $\lceil 10^{28} / \lfloor \sqrt{j^3 \cdot 10^{28}} \rfloor \rceil$
bounding $10^{14} j^{-3/2}$ from above. -/
@[expose]
def zeta32HeadTermNat (j : ℕ) : ℕ :=
  let r := Nat.sqrt (j ^ 3 * 10 ^ 28)
  (10 ^ 28 + r - 1) / r

theorem zeta32HeadTermNat_def (j : ℕ) :
    zeta32HeadTermNat j =
      (10 ^ 28 + Nat.sqrt (j ^ 3 * 10 ^ 28) - 1) / Nat.sqrt (j ^ 3 * 10 ^ 28) := by rfl

/-- Rational upper enclosure for $\zeta(3/2) = \sum_{j \ge 1} j^{-3/2}$ via a $240$-term integer
partial sum at scale $10^{14}$ plus the midpoint tail $2 / \sqrt{240 + 1/2}$. -/
@[expose]
def zeta32Ub : ℚ :=
  ((∑ j ∈ Finset.Icc (1 : ℕ) 240, zeta32HeadTermNat j : ℕ) : ℚ) / 10 ^ 14 +
    2 / sqrtLo (481 / 2)

theorem zeta32Ub_def :
    zeta32Ub =
      ((∑ j ∈ Finset.Icc (1 : ℕ) 240, zeta32HeadTermNat j : ℕ) : ℚ) / 10 ^ 14 +
        2 / sqrtLo (481 / 2) := by rfl

private theorem rpow_neg_three_halves_le_zeta32HeadTermNat {j : ℕ} (hj : 1 ≤ j) :
    (j : ℝ) ^ (-3 / 2 : ℝ) ≤ (zeta32HeadTermNat j : ℝ) / 10 ^ 14 := by
  set r := Nat.sqrt (j ^ 3 * 10 ^ 28)
  have hr_ge : 1 ≤ r := Nat.le_sqrt.mpr (by have := Nat.one_le_pow 3 j hj; omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_ge
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hr_real : (r : ℝ) ≤ (j : ℝ) ^ (3 / 2 : ℝ) * 10 ^ 14 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hlhs : (r : ℝ) ^ 2 ≤ (j : ℝ) ^ 3 * 10 ^ 28 := by exact_mod_cast Nat.sqrt_le' _
    have hrhs : ((j : ℝ) ^ (3 / 2 : ℝ) * 10 ^ 14) ^ 2 = (j : ℝ) ^ 3 * 10 ^ 28 := by
      rw [mul_pow, ← Real.rpow_natCast ((j : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hj_pos.le]
      norm_num
    linarith
  have hstep1 : (j : ℝ) ^ (-3 / 2 : ℝ) ≤ (10 ^ 14 : ℝ) / (r : ℝ) := by
    rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg hj_pos.le,
      ← one_div, div_le_div_iff₀ (by positivity) hr_pos]
    linarith
  have hceil_nat : 10 ^ 28 ≤ r * ((10 ^ 28 + r - 1) / r) := by
    have hdm := Nat.div_add_mod (10 ^ 28 + r - 1) r
    have hlt := Nat.mod_lt (10 ^ 28 + r - 1) (by omega : 0 < r)
    omega
  have hceil_real : (10 ^ 14 : ℝ) / (r : ℝ) ≤ (zeta32HeadTermNat j : ℝ) / 10 ^ 14 := by
    rw [zeta32HeadTermNat_def, div_le_div_iff₀ hr_pos (by positivity)]
    change (10 ^ 14 : ℝ) * 10 ^ 14 ≤ (((10 ^ 28 + r - 1) / r : ℕ) : ℝ) * (r : ℝ)
    have hcast : ((10 ^ 28 : ℕ) : ℝ) ≤ ((r * ((10 ^ 28 + r - 1) / r) : ℕ) : ℝ) := by
      exact_mod_cast hceil_nat
    push_cast at hcast; linarith
  exact hstep1.trans hceil_real

/-- Soundness $\sum_{j = 1}^{N} j^{-3/2} \le \mathrm{zeta32Ub}$ for every $N \in \mathbb{N}$. -/
theorem sum_Icc_rpow_neg_three_halves_le_zeta32Ub (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ (-3 / 2 : ℝ) ≤ (zeta32Ub : ℝ) := by
  have hsplit := sum_Icc_rpow_neg_three_halves_le_sum_add_tail 240 N
  have hhead : ∑ j ∈ Finset.Icc (1 : ℕ) 240, (j : ℝ) ^ (-3 / 2 : ℝ) ≤
      (∑ j ∈ Finset.Icc (1 : ℕ) 240, (zeta32HeadTermNat j : ℝ)) / 10 ^ 14 := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun j hj ↦
      rpow_neg_three_halves_le_zeta32HeadTermNat (Finset.mem_Icc.mp hj).1
  have hlo_pos : (0 : ℚ) < sqrtLo (481 / 2) := sqrtLo_pos (by norm_num)
  have htail : 2 / Real.sqrt ((240 : ℝ) + 1 / 2) ≤ (2 : ℝ) / (sqrtLo (481 / 2) : ℝ) := by
    rw [show ((240 : ℝ) + 1 / 2) = ((481 / 2 : ℚ) : ℝ) by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hlo_pos)
      (sqrtLo_le_sqrt (by norm_num))
  rw [zeta32Ub_def]; push_cast; linarith

/-- Infinite series bound $\zeta(3/2) = \sum_{j = 0}^{\infty} j^{-3/2} \le \mathrm{zeta32Ub}$. -/
theorem tsum_rpow_neg_three_halves_le_zeta32Ub :
    (∑' j : ℕ, (j : ℝ) ^ (-3 / 2 : ℝ)) ≤ (zeta32Ub : ℝ) :=
  tsum_le_of_range_sum_le (fun _ ↦ by positivity) fun N ↦
    (sum_range_rpow_neg_three_halves N).trans_le (sum_Icc_rpow_neg_three_halves_le_zeta32Ub N)

private theorem zeta32Ub_eq_val :
    zeta32Ub = 2532055065659689936923233277 / 969253901204426412500000000 := by
  rw [zeta32Ub_def, sum_Icc_one_eq_sum_range]; norm_num [zeta32HeadTermNat_def, sqrtLo_def]

/-- Verified decimal bound `zeta32Ub ≤ 2.61237542`. -/
theorem zeta32Ub_le : zeta32Ub ≤ 261237542 / 10 ^ 8 := by rw [zeta32Ub_eq_val]; norm_num

/-! ### Verified rational and real majorant constants -/

private theorem two_rpow_three_halves_le_sqrtHi : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (sqrtHi 8 : ℝ) := by
  have heq : (2 : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt (8 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
      ← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact heq.trans_le (sqrt_le_sqrtHi_of_pos (q := 8) (sqrtLo_pos (by norm_num)))

private theorem two_rpow_five_halves_le_sqrtHi : (2 : ℝ) ^ (5 / 2 : ℝ) ≤ (sqrtHi 32 : ℝ) := by
  have heq : (2 : ℝ) ^ (5 / 2 : ℝ) = Real.sqrt (32 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num,
      ← Real.rpow_natCast (2 : ℝ) 5, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact heq.trans_le (sqrt_le_sqrtHi_of_pos (q := 32) (sqrtLo_pos (by norm_num)))

/-- Rational enclosure for the $n$-independent middle-block majorant of the forest upper bound. -/
@[expose]
def thmUMiddleRat : ℚ :=
  invSqrtTwoPiHi * sqrtHi 8 *
    ((5 / 2 : ℚ) * tailPow52BoundedUb 60 80 + (17 / 10 : ℚ) * tailPow52Ub 80)

theorem thmUMiddleRat_def :
    thmUMiddleRat =
      invSqrtTwoPiHi * sqrtHi 8 *
        ((5 / 2 : ℚ) * tailPow52BoundedUb 60 80 + (17 / 10 : ℚ) * tailPow52Ub 80) := by rfl

/-- Certificate `thmUMiddleRat ≤ 0.00320544`. -/
theorem thmUMiddleRat_le : thmUMiddleRat ≤ 320544 / 10 ^ 8 := by
  norm_num [thmUMiddleRat_def, invSqrtTwoPiHi_eq_val, tailPow52BoundedUb_def, tailPow52Ub_def,
    sqrtHi_def, sqrtLo_def]

/-- Real-valued middle-block bound for the forest recursion upper bound. -/
theorem thmUMiddle_real_le (N : ℕ) :
    (2 : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (2 * Real.pi) *
        ((5 / 2 : ℝ) * (∑ m ∈ Finset.Ioc (60 : ℕ) 80, (m : ℝ) ^ (-5 / 2 : ℝ)) +
          (17 / 10 : ℝ) * (∑ m ∈ Finset.Ioc (80 : ℕ) N, (m : ℝ) ^ (-5 / 2 : ℝ))) ≤
      (320544 : ℝ) / 10 ^ 8 := by
  have hpi := one_div_sqrt_two_pi_le_invSqrtTwoPiHi
  have hfac : (2 : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (2 * Real.pi) ≤
      (invSqrtTwoPiHi : ℝ) * (sqrtHi 8 : ℝ) := by
    rw [div_eq_mul_one_div, mul_comm ((2 : ℝ) ^ (3 / 2 : ℝ))]
    exact mul_le_mul hpi two_rpow_three_halves_le_sqrtHi (by positivity)
      ((by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (2 * Real.pi)).trans hpi)
  have hs1 := sum_Ioc_rpow_neg_five_halves_le_tailPow52BoundedUb (a := 60) (b := 80)
    (by omega) (by omega) (sqrtLo_pos (by norm_num)) (sqrtLo_pos (by norm_num))
  have hs2 := sum_Ioc_rpow_neg_five_halves_le_tailPow52Ub (a := 80) (N := N)
    (by omega) (sqrtLo_pos (by norm_num))
  have hsum_nn : 0 ≤ (5 / 2 : ℝ) * (∑ m ∈ Finset.Ioc (60 : ℕ) 80, (m : ℝ) ^ (-5 / 2 : ℝ)) +
      (17 / 10 : ℝ) * (∑ m ∈ Finset.Ioc (80 : ℕ) N, (m : ℝ) ^ (-5 / 2 : ℝ)) :=
    add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ by positivity))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ by positivity))
  have htot : (2 : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (2 * Real.pi) *
      ((5 / 2 : ℝ) * (∑ m ∈ Finset.Ioc (60 : ℕ) 80, (m : ℝ) ^ (-5 / 2 : ℝ)) +
        (17 / 10 : ℝ) * (∑ m ∈ Finset.Ioc (80 : ℕ) N, (m : ℝ) ^ (-5 / 2 : ℝ))) ≤
      (thmUMiddleRat : ℝ) := by
    rw [thmUMiddleRat_def]; push_cast
    exact mul_le_mul hfac (by linarith) hsum_nn
      ((div_nonneg (by positivity) (Real.sqrt_nonneg _)).trans hfac)
  have hrat : (thmUMiddleRat : ℝ) ≤ ((320544 / 10 ^ 8 : ℚ) : ℝ) := by
    exact_mod_cast thmUMiddleRat_le
  push_cast at hrat; exact htot.trans hrat

/-- Rational enclosure for the far-block majorant at $n = 500$ in the forest upper bound. -/
@[expose]
def thmUFarRat : ℚ := (17 / 10 : ℚ) * sqrtHi 32 * zeta32Ub * invSqrtTwoPiHi / 500

theorem thmUFarRat_def :
    thmUFarRat = (17 / 10 : ℚ) * sqrtHi 32 * zeta32Ub * invSqrtTwoPiHi / 500 := by rfl

/-- Certificate `thmUFarRat ≤ 0.020044700`. -/
theorem thmUFarRat_le : thmUFarRat ≤ 20044700 / 10 ^ 9 := by
  norm_num [thmUFarRat_def, zeta32Ub_eq_val, invSqrtTwoPiHi_eq_val, sqrtHi_def, sqrtLo_def]

/-- Real-valued far-block bound at $n = 500$ for the forest recursion upper bound. -/
theorem thmUFar_real_le (N : ℕ) :
    (17 / 10 : ℝ) * (2 : ℝ) ^ (5 / 2 : ℝ) *
        (∑ k ∈ Finset.Icc (1 : ℕ) N, (k : ℝ) ^ (-3 / 2 : ℝ)) / (Real.sqrt (2 * Real.pi) * 500) ≤
      (20044700 : ℝ) / 10 ^ 9 := by
  have hz := sum_Icc_rpow_neg_three_halves_le_zeta32Ub N
  have hz_nn : 0 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) N, (k : ℝ) ^ (-3 / 2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have h1 := mul_le_mul two_rpow_five_halves_le_sqrtHi hz hz_nn
    ((by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (5 / 2 : ℝ)).trans two_rpow_five_halves_le_sqrtHi)
  have h2 := mul_le_mul h1 one_div_sqrt_two_pi_le_invSqrtTwoPiHi (by positivity)
    ((mul_nonneg (by positivity) hz_nn).trans h1)
  have htot : (17 / 10 : ℝ) * (2 : ℝ) ^ (5 / 2 : ℝ) *
      (∑ k ∈ Finset.Icc (1 : ℕ) N, (k : ℝ) ^ (-3 / 2 : ℝ)) / (Real.sqrt (2 * Real.pi) * 500) ≤
      (thmUFarRat : ℝ) := by
    rw [thmUFarRat_def]; push_cast
    have hrew : (17 / 10 : ℝ) * (2 : ℝ) ^ (5 / 2 : ℝ) *
        (∑ k ∈ Finset.Icc (1 : ℕ) N, (k : ℝ) ^ (-3 / 2 : ℝ)) /
          (Real.sqrt (2 * Real.pi) * 500) =
        ((17 / 10 : ℝ) / 500) * ((2 : ℝ) ^ (5 / 2 : ℝ) *
          (∑ k ∈ Finset.Icc (1 : ℕ) N, (k : ℝ) ^ (-3 / 2 : ℝ)) *
            (1 / Real.sqrt (2 * Real.pi))) := by
      ring
    rw [hrew]; linarith [mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ (17 / 10 : ℝ) / 500)]
  have hrat : (thmUFarRat : ℝ) ≤ ((20044700 / 10 ^ 9 : ℚ) : ℝ) := by exact_mod_cast thmUFarRat_le
  push_cast at hrat; exact htot.trans hrat

/-- Computable lower rational enclosure for the limiting kernel $w_k = k^{k-2} e^{-k} / k!$. -/
@[expose]
def limitKernelLb (k : ℕ) : ℚ := (k : ℚ) ^ ((k : ℤ) - 2) * expNegLb (k : ℚ) / (k.factorial : ℚ)

theorem limitKernelLb_def (k : ℕ) :
    limitKernelLb k = (k : ℚ) ^ ((k : ℤ) - 2) * expNegLb (k : ℚ) / (k.factorial : ℚ) := by rfl

/-- Computable upper rational enclosure for the limiting kernel $w_k = k^{k-2} e^{-k} / k!$. -/
@[expose]
def limitKernelUb (k : ℕ) : ℚ := (k : ℚ) ^ ((k : ℤ) - 2) * expNegUb (k : ℚ) / (k.factorial : ℚ)

theorem limitKernelUb_def (k : ℕ) :
    limitKernelUb k = (k : ℚ) ^ ((k : ℤ) - 2) * expNegUb (k : ℚ) / (k.factorial : ℚ) := by rfl

/-- Soundness `(limitKernelLb k : ℝ) ≤ limitKernel k`. -/
theorem limitKernelLb_le_limitKernel (k : ℕ) :
    (limitKernelLb k : ℝ) ≤ limitKernel k := by
  rw [limitKernelLb_def, limitKernel_def]; push_cast
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (expNegLb_le_exp_neg (Nat.cast_nonneg k))
      (zpow_nonneg (Nat.cast_nonneg k) _)) (Nat.cast_nonneg _)

/-- Soundness `limitKernel k ≤ (limitKernelUb k : ℝ)`. -/
theorem limitKernel_le_limitKernelUb (k : ℕ) :
    limitKernel k ≤ (limitKernelUb k : ℝ) := by
  rw [limitKernelUb_def, limitKernel_def]; push_cast
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_neg_le_expNegUb (Nat.cast_nonneg k))
      (zpow_nonneg (Nat.cast_nonneg k) _)) (Nat.cast_nonneg _)

/-- Rational lower enclosure for the component-mean lower bound at $n_0 = 651$, $K = 40$. -/
@[expose]
def thmMeanLowerRat : ℚ :=
  1 + ((1647767 / 10 ^ 6 : ℚ) / (17 / 10)) *
    ((∑ k ∈ Finset.Icc (1 : ℕ) 40, limitKernelLb k) -
      (∑ k ∈ Finset.Icc (1 : ℕ) 40, (k : ℚ) * limitKernelUb k) / 651)

theorem thmMeanLowerRat_def :
    thmMeanLowerRat =
      1 + ((1647767 / 10 ^ 6 : ℚ) / (17 / 10)) *
        ((∑ k ∈ Finset.Icc (1 : ℕ) 40, limitKernelLb k) -
          (∑ k ∈ Finset.Icc (1 : ℕ) 40, (k : ℚ) * limitKernelUb k) / 651) := by rfl

/-- Certificate $\sum_{k = 1}^{40} k \, w_k^{\mathrm{ub}} \le 1$. -/
theorem sum_mul_limitKernelUb_le_one :
    ∑ k ∈ Finset.Icc (1 : ℕ) 40, (k : ℚ) * limitKernelUb k ≤ 1 := by
  rw [sum_Icc_one_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, limitKernelUb_def,
    expNegUb_def, expPosLb_natCast]
  norm_num [eloRat_eq_val, floorRat_def, ceilRat_def]

/-- Certificate `1.4819 ≤ thmMeanLowerRat`. -/
theorem thmMeanLowerRat_ge : (14819 / 10 ^ 4 : ℚ) ≤ thmMeanLowerRat := by
  rw [thmMeanLowerRat_def, sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, limitKernelLb_def,
    limitKernelUb_def, expNegLb_def, expNegUb_def, expPosUb_natCast, expPosLb_natCast]
  norm_num [eloRat_eq_val, ehiRat_eq_val, floorRat_def, ceilRat_def]

/-- Real bound $\sum_{k = 1}^{40} k \, w_k \le 1$. -/
theorem sum_Icc_mul_limitKernel_le_one :
    ∑ k ∈ Finset.Icc (1 : ℕ) 40, (k : ℝ) * limitKernel k ≤ 1 := by
  have hle : ∑ k ∈ Finset.Icc (1 : ℕ) 40, (k : ℝ) * limitKernel k ≤
      ((∑ k ∈ Finset.Icc (1 : ℕ) 40, (k : ℚ) * limitKernelUb k : ℚ) : ℝ) := by
    push_cast
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (limitKernel_le_limitKernelUb k) (Nat.cast_nonneg k)
  exact hle.trans (by exact_mod_cast sum_mul_limitKernelUb_le_one)

/-- Rational head enclosure for the component-mean upper bound at $n_0 = 651$, $K = 40$. -/
@[expose]
def thmMeanHeadRat : ℚ :=
  ((17 / 10 : ℚ) / (1647767 / 10 ^ 6)) *
    ∑ k ∈ Finset.Icc (1 : ℕ) 40,
      limitKernelUb k *
        expPosUb ((5 * (k : ℚ)) / (2 * 651) + (k : ℚ) ^ 3 / (2 * 651 ^ 2) +
          (k : ℚ) ^ 2 / 651 ^ 2)

theorem thmMeanHeadRat_def :
    thmMeanHeadRat =
      ((17 / 10 : ℚ) / (1647767 / 10 ^ 6)) *
        ∑ k ∈ Finset.Icc (1 : ℕ) 40,
          limitKernelUb k *
            expPosUb ((5 * (k : ℚ)) / (2 * 651) + (k : ℚ) ^ 3 / (2 * 651 ^ 2) +
              (k : ℚ) ^ 2 / 651 ^ 2) := by rfl

/-- Rational tail enclosure for the component-mean upper bound at $n_0 = 651$, $K = 40$. -/
@[expose]
def thmMeanTailRat : ℚ :=
  invSqrtTwoPiHi * (sqrtHi 8 * tailPow52Ub 40 + sqrtHi 32 * zeta32Ub / 651) *
    (5 / 2 : ℚ) / (1647767 / 10 ^ 6)

theorem thmMeanTailRat_def :
    thmMeanTailRat =
      invSqrtTwoPiHi * (sqrtHi 8 * tailPow52Ub 40 + sqrtHi 32 * zeta32Ub / 651) *
        (5 / 2 : ℚ) / (1647767 / 10 ^ 6) := by rfl

/-- Certificate `thmMeanHeadRat ≤ 0.518390291`. -/
theorem thmMeanHeadRat_le : thmMeanHeadRat ≤ 518390291 / 10 ^ 9 := by
  rw [thmMeanHeadRat_def, sum_Icc_one_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, limitKernelUb_def,
    expNegUb_def, expPosLb_natCast, expPosUb_def, expFracUb_def, expFracLb_def]
  norm_num [eloRat_eq_val, ehiRat_eq_val, floorRat_def, ceilRat_def]

/-- Certificate `thmMeanTailRat ≤ 0.018251379`. -/
theorem thmMeanTailRat_le : thmMeanTailRat ≤ 18251379 / 10 ^ 9 := by
  norm_num [thmMeanTailRat_def, invSqrtTwoPiHi_eq_val, zeta32Ub_eq_val, tailPow52Ub_def,
    sqrtHi_def, sqrtLo_def]

/-- Rational enclosure for $\mathrm{HEAD}$ in the discarded degree-square block at $n_1 = 500$. -/
@[expose]
def lemC4HeadRat : ℚ :=
  ∑ k ∈ Finset.Icc (1 : ℕ) 30,
    ((11 * (k : ℚ) - 6) * (k : ℚ) ^ ((k : ℤ) - 4) / ((k - 1).factorial : ℚ)) *
      expNegUb ((k : ℚ) * (498 - (k : ℚ)) / 500)

theorem lemC4HeadRat_def :
    lemC4HeadRat =
      ∑ k ∈ Finset.Icc (1 : ℕ) 30,
        ((11 * (k : ℚ) - 6) * (k : ℚ) ^ ((k : ℤ) - 4) / ((k - 1).factorial : ℚ)) *
          expNegUb ((k : ℚ) * (498 - (k : ℚ)) / 500) := by rfl

/-- Rational enclosure for $M_1$ ($30 < k \le 60$) in the discarded degree-square block. -/
@[expose]
def lemC4M1Rat : ℚ :=
  (11 * (17 / 10 : ℚ) * invSqrtTwoPiHi) * rpowFiveHalvesUb (500 / 440) *
    tailPow52BoundedUb 30 60

theorem lemC4M1Rat_def :
    lemC4M1Rat =
      (11 * (17 / 10 : ℚ) * invSqrtTwoPiHi) * rpowFiveHalvesUb (500 / 440) *
        tailPow52BoundedUb 30 60 := by rfl

/-- Rational enclosure for $M_2$ ($60 < k \le 100$) in the discarded degree-square block. -/
@[expose]
def lemC4M2Rat : ℚ :=
  (11 * (17 / 10 : ℚ) * invSqrtTwoPiHi) * rpowFiveHalvesUb (500 / 400) *
    tailPow52BoundedUb 60 100

theorem lemC4M2Rat_def :
    lemC4M2Rat =
      (11 * (17 / 10 : ℚ) * invSqrtTwoPiHi) * rpowFiveHalvesUb (500 / 400) *
        tailPow52BoundedUb 60 100 := by rfl

/-- Rational enclosure for $M_3$ ($k > 100$) in the discarded degree-square block. -/
@[expose]
def lemC4M3Rat : ℚ :=
  (11 * (17 / 10 : ℚ) * invSqrtTwoPiHi) * rpowFiveHalvesUb 2 * tailPow52Ub 100

theorem lemC4M3Rat_def :
    lemC4M3Rat =
      (11 * (17 / 10 : ℚ) * invSqrtTwoPiHi) * rpowFiveHalvesUb 2 * tailPow52Ub 100 := by rfl

/-- Rational enclosure for $\mathrm{FAR}$ ($n / 2 < k < 22n / 29$) at $n_1 = 500$ in the
discarded degree-square block. -/
@[expose]
def lemC4FarRat : ℚ :=
  ((11 * (17 / 10 : ℚ) * invSqrtTwoPiHi) / (500 * sqrtLo 500)) *
    (rpowFiveHalvesUb 5 * (1 / 10 + 1 / 500) +
      rpowFiveHalvesUb (50 / 9) * (1 / 10 + 1 / 500) +
      rpowFiveHalvesUb (290 / 49) * (17 / 290 + 1 / 500))

theorem lemC4FarRat_def :
    lemC4FarRat =
      ((11 * (17 / 10 : ℚ) * invSqrtTwoPiHi) / (500 * sqrtLo 500)) *
        (rpowFiveHalvesUb 5 * (1 / 10 + 1 / 500) +
          rpowFiveHalvesUb (50 / 9) * (1 / 10 + 1 / 500) +
          rpowFiveHalvesUb (290 / 49) * (17 / 290 + 1 / 500)) := by rfl

/-- Total rational enclosure $\mathrm{NEG} = \frac{17}{10}\mathrm{HEAD} + M_1 + M_2 + M_3 +
\mathrm{FAR}$ for the discarded degree-square block at $n_1 = 500$. -/
@[expose]
def lemC4NegRat : ℚ :=
  (17 / 10 : ℚ) * lemC4HeadRat + lemC4M1Rat + lemC4M2Rat + lemC4M3Rat + lemC4FarRat

theorem lemC4NegRat_def :
    lemC4NegRat =
      (17 / 10 : ℚ) * lemC4HeadRat + lemC4M1Rat + lemC4M2Rat + lemC4M3Rat + lemC4FarRat := by rfl

/-- Certificate `lemC4NegRat ≤ 5.37050`. -/
theorem lemC4NegRat_le : lemC4NegRat ≤ 537050 / 10 ^ 5 := by
  rw [lemC4NegRat_def, lemC4HeadRat_def, sum_Icc_one_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, expNegUb_def,
    expPosLb_def, expFracLb_def]
  norm_num [lemC4M1Rat_def, lemC4M2Rat_def, lemC4M3Rat_def, lemC4FarRat_def,
    invSqrtTwoPiHi_eq_val, rpowFiveHalvesUb_def, tailPow52BoundedUb_def, tailPow52Ub_def,
    sqrtHi_def, sqrtLo_def, eloRat_eq_val, floorRat_def, ceilRat_def]

private theorem mul_rpow_five_halves_sum_le {q S : ℚ} {s : Finset ℕ} (hq : 0 < sqrtLo q)
    (hS : ∑ k ∈ s, (k : ℝ) ^ (-5 / 2 : ℝ) ≤ (S : ℝ)) :
    (11 * (17 / 10 : ℝ) / Real.sqrt (2 * Real.pi)) * (q : ℝ) ^ (5 / 2 : ℝ) *
      (∑ k ∈ s, (k : ℝ) ^ (-5 / 2 : ℝ)) ≤
      (((11 * (17 / 10 : ℚ) * invSqrtTwoPiHi) * rpowFiveHalvesUb q * S : ℚ) : ℝ) := by
  have hlam : 11 * (17 / 10 : ℝ) / Real.sqrt (2 * Real.pi) ≤
      11 * (17 / 10 : ℝ) * (invSqrtTwoPiHi : ℝ) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left one_div_sqrt_two_pi_le_invSqrtTwoPiHi (by norm_num)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast pos_of_sqrtLo_pos hq
  have hp := rpow_five_halves_le_rpowFiveHalvesUb hq
  have h12 := mul_le_mul hlam hp (by positivity)
    ((div_nonneg (by norm_num) (Real.sqrt_nonneg _)).trans hlam)
  push_cast
  exact mul_le_mul h12 hS (Finset.sum_nonneg fun _ _ ↦ by positivity)
    ((mul_nonneg (by positivity) (by positivity)).trans h12)

/-- Real-valued bound for the discarded-block total majorant $\mathrm{NEG} \le 5.37050$ at
$n_1 = 500$ for arbitrary finite cutoff $N$. -/
theorem lemC4Neg_real_le (N : ℕ) :
    (17 / 10 : ℝ) *
        (∑ k ∈ Finset.Icc (1 : ℕ) 30,
          ((11 * (k : ℝ) - 6) * (k : ℝ) ^ ((k : ℤ) - 4) / ((k - 1).factorial : ℝ)) *
            Real.exp (-((k : ℝ) * (498 - (k : ℝ)) / 500))) +
      (11 * (17 / 10 : ℝ) / Real.sqrt (2 * Real.pi)) * (500 / 440 : ℝ) ^ (5 / 2 : ℝ) *
        (∑ k ∈ Finset.Ioc (30 : ℕ) 60, (k : ℝ) ^ (-5 / 2 : ℝ)) +
      (11 * (17 / 10 : ℝ) / Real.sqrt (2 * Real.pi)) * (500 / 400 : ℝ) ^ (5 / 2 : ℝ) *
        (∑ k ∈ Finset.Ioc (60 : ℕ) 100, (k : ℝ) ^ (-5 / 2 : ℝ)) +
      (11 * (17 / 10 : ℝ) / Real.sqrt (2 * Real.pi)) * (2 : ℝ) ^ (5 / 2 : ℝ) *
        (∑ k ∈ Finset.Ioc (100 : ℕ) N, (k : ℝ) ^ (-5 / 2 : ℝ)) +
      ((11 * (17 / 10 : ℝ) / Real.sqrt (2 * Real.pi)) / (500 : ℝ) ^ (3 / 2 : ℝ)) *
        ((5 : ℝ) ^ (5 / 2 : ℝ) * (1 / 10 + 1 / 500) +
          (50 / 9 : ℝ) ^ (5 / 2 : ℝ) * (1 / 10 + 1 / 500) +
          (290 / 49 : ℝ) ^ (5 / 2 : ℝ) * (17 / 290 + 1 / 500)) ≤
      (537050 : ℝ) / 10 ^ 5 := by
  have hhead : ∑ k ∈ Finset.Icc (1 : ℕ) 30,
      ((11 * (k : ℝ) - 6) * (k : ℝ) ^ ((k : ℤ) - 4) / ((k - 1).factorial : ℝ)) *
        Real.exp (-((k : ℝ) * (498 - (k : ℝ)) / 500)) ≤ (lemC4HeadRat : ℝ) := by
    rw [lemC4HeadRat_def]; push_cast; refine Finset.sum_le_sum fun k hk ↦ ?_
    obtain ⟨hk1, hk30⟩ := Finset.mem_Icc.mp hk
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have ht_nn : (0 : ℚ) ≤ (k : ℚ) * (498 - (k : ℚ)) / 500 := by
      have hk30_q : (k : ℚ) ≤ 30 := by exact_mod_cast hk30
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg k) (by linarith)) (by norm_num)
    have hexp := exp_neg_le_expNegUb ht_nn; push_cast at hexp
    exact mul_le_mul_of_nonneg_left hexp
      (div_nonneg (mul_nonneg (by linarith) (zpow_nonneg (Nat.cast_nonneg k) _))
        (Nat.cast_nonneg _))
  have hm1 : (11 * (17 / 10 : ℝ) / Real.sqrt (2 * Real.pi)) * (500 / 440 : ℝ) ^ (5 / 2 : ℝ) *
      (∑ k ∈ Finset.Ioc (30 : ℕ) 60, (k : ℝ) ^ (-5 / 2 : ℝ)) ≤ (lemC4M1Rat : ℝ) := by
    simpa only [← lemC4M1Rat_def, Rat.cast_div, Rat.cast_ofNat] using
      mul_rpow_five_halves_sum_le (q := 500 / 440) (sqrtLo_pos (by norm_num))
        (sum_Ioc_rpow_neg_five_halves_le_tailPow52BoundedUb (a := 30) (b := 60) (by omega)
          (by omega) (sqrtLo_pos (by norm_num)) (sqrtLo_pos (by norm_num)))
  have hm2 : (11 * (17 / 10 : ℝ) / Real.sqrt (2 * Real.pi)) * (500 / 400 : ℝ) ^ (5 / 2 : ℝ) *
      (∑ k ∈ Finset.Ioc (60 : ℕ) 100, (k : ℝ) ^ (-5 / 2 : ℝ)) ≤ (lemC4M2Rat : ℝ) := by
    simpa only [← lemC4M2Rat_def, Rat.cast_div, Rat.cast_ofNat] using
      mul_rpow_five_halves_sum_le (q := 500 / 400) (sqrtLo_pos (by norm_num))
        (sum_Ioc_rpow_neg_five_halves_le_tailPow52BoundedUb (a := 60) (b := 100) (by omega)
          (by omega) (sqrtLo_pos (by norm_num)) (sqrtLo_pos (by norm_num)))
  have hm3 : (11 * (17 / 10 : ℝ) / Real.sqrt (2 * Real.pi)) * (2 : ℝ) ^ (5 / 2 : ℝ) *
      (∑ k ∈ Finset.Ioc (100 : ℕ) N, (k : ℝ) ^ (-5 / 2 : ℝ)) ≤ (lemC4M3Rat : ℝ) := by
    simpa only [← lemC4M3Rat_def, Rat.cast_ofNat] using
      mul_rpow_five_halves_sum_le (q := 2) (sqrtLo_pos (by norm_num))
        (sum_Ioc_rpow_neg_five_halves_le_tailPow52Ub (a := 100) (N := N) (by omega)
          (sqrtLo_pos (by norm_num)))
  have hlam : 11 * (17 / 10 : ℝ) / Real.sqrt (2 * Real.pi) ≤
      11 * (17 / 10 : ℝ) * (invSqrtTwoPiHi : ℝ) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left one_div_sqrt_two_pi_le_invSqrtTwoPiHi (by norm_num)
  have h500 : (500 : ℝ) * (sqrtLo 500 : ℝ) ≤ (500 : ℝ) ^ (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_left (sqrtLo_le_sqrt (q := 500) (by norm_num)) (by norm_num)
  have hlo500 : (0 : ℝ) < (sqrtLo 500 : ℝ) := by
    exact_mod_cast (sqrtLo_pos (q := 500) (by norm_num))
  have hlam_div := (div_le_div_of_nonneg_right hlam (by positivity)).trans
    (div_le_div_of_nonneg_left ((div_nonneg (by norm_num) (Real.sqrt_nonneg _)).trans hlam)
      (mul_pos (by norm_num) hlo500) h500)
  have hpf1 := rpow_five_halves_le_rpowFiveHalvesUb (q := 5) (sqrtLo_pos (by norm_num))
  have hpf2 := rpow_five_halves_le_rpowFiveHalvesUb (q := 50 / 9) (sqrtLo_pos (by norm_num))
  have hpf3 := rpow_five_halves_le_rpowFiveHalvesUb (q := 290 / 49) (sqrtLo_pos (by norm_num))
  have hfar : ((11 * (17 / 10 : ℝ) / Real.sqrt (2 * Real.pi)) / (500 : ℝ) ^ (3 / 2 : ℝ)) *
      ((5 : ℝ) ^ (5 / 2 : ℝ) * (1 / 10 + 1 / 500) +
        (50 / 9 : ℝ) ^ (5 / 2 : ℝ) * (1 / 10 + 1 / 500) +
        (290 / 49 : ℝ) ^ (5 / 2 : ℝ) * (17 / 290 + 1 / 500)) ≤ (lemC4FarRat : ℝ) := by
    rw [lemC4FarRat_def]; push_cast at hpf1 hpf2 hpf3 ⊢
    exact mul_le_mul hlam_div (by linarith) (by positivity)
      ((div_nonneg (by positivity) (by positivity)).trans hlam_div)
  have hrat : (lemC4NegRat : ℝ) ≤ ((537050 / 10 ^ 5 : ℚ) : ℝ) := by
    exact_mod_cast lemC4NegRat_le
  rw [lemC4NegRat_def] at hrat; push_cast at hrat
  linarith

/-- Exact rational evaluation of the disjoint-orbit assembly margin
$-\frac{29}{2} + 2 + 9(1.4819) + (1.4819)^2 - 2.99 - \frac{22}{650}
= \frac{12065893}{1300000000} > 0$. -/
theorem assemblyDeltaBound_eq :
    (-29 / 2 : ℚ) + 2 + 9 * (14819 / 10 ^ 4) + (14819 / 10 ^ 4) ^ 2 - 299 / 100 - 22 / 650 =
      12065893 / 1300000000 := by norm_num

/-- Relative width below $10^{-12}$ of `expPosUb` / `expPosLb` and `expNegUb` / `expNegLb` on the
ten-point grid covering $0 \le x \le 60$. -/
theorem exp_enclosure_grid_tight :
    (∀ n ∈ ([0, 1, 3, 8, 17, 40, 121, 320, 400, 480] : List ℕ),
      expPosUb ((n : ℚ) / 8) / expPosLb ((n : ℚ) / 8) - 1 < 1 / 10 ^ 12) ∧
    (∀ n ∈ ([0, 1, 3, 8, 17, 40, 121, 320, 400, 480] : List ℕ),
      expNegUb ((n : ℚ) / 8) / expNegLb ((n : ℚ) / 8) - 1 < 1 / 10 ^ 12) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    expNegUb_def, expNegLb_def, expPosUb_def, expPosLb_def, expFracUb_def, expFracLb_def]
  norm_num [eloRat_eq_val, ehiRat_eq_val, floorRat_def, ceilRat_def]

end Papers.arxiv_2609_26134
