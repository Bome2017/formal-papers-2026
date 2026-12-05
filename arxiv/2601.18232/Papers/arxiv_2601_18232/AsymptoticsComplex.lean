module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Zhou, Pascal O. Vontobel,
   "Complex-Valued-Matrix Permanents: SPA-based Approximations and Double-Cover Analysis",
   arXiv:2601.18232 (v1), https://arxiv.org/abs/2601.18232. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2601_18232.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Order.Floor
import Papers.arxiv_2601_18232.Asymptotics

/-!
# Complex-Matrix Double-Cover Asymptotics for arXiv:2601.18232

This module formalizes the asymptotic expansions and ratio limits of Appendices I and J and
Corollary 4 of Zhou and Vontobel (`arXiv:2601.18232v1`), using only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_18232.corComplexConst`: the constant
  $C = -(a - 2b - c)/b - c/(b - c)$ from Corollary 4 and Appendix I.
* `Papers.arxiv_2601_18232.psiFun_one_asymptotic_pos`,
  `Papers.arxiv_2601_18232.psiFun_two_asymptotic_pos`,
  `Papers.arxiv_2601_18232.psiFun_one_asymptotic_zero`,
  `Papers.arxiv_2601_18232.psiFun_two_asymptotic_zero`: sharp repaired Appendix I expansions
  for $0 < c < b$ and $c = 0 < b$.
* `Papers.arxiv_2601_18232.psiFun_one_div_bn_tendsto`,
  `Papers.arxiv_2601_18232.psiFun_two_div_bn_sub_tendsto`: unified limit statements for
  $0 \le c < b$.
* `Papers.arxiv_2601_18232.appxI_lemma_sign_counterexample`,
  `Papers.arxiv_2601_18232.appxI_lemma_zero_c_counterexample`: counterexamples to the sign
  typo and $c = 0$ boundary error in the Appendix I lemma statement.
* `Papers.arxiv_2601_18232.psiFun_ratio_sub_tendsto`,
  `Papers.arxiv_2601_18232.psiFun_sqrt_ratio_isEquivalent`,
  `Papers.arxiv_2601_18232.psiFun_sqrt_ratio_stdComplexGaussian`: Corollary 4 ratio and
  square-root ratio asymptotics and the standard complex Gaussian specialization.
* `Papers.arxiv_2601_18232.PsiFun_two_div_bn_sub_tendsto`,
  `Papers.arxiv_2601_18232.PsiFun_three_div_bn_sub_tendsto`,
  `Papers.arxiv_2601_18232.PsiFun_three_two_ratio_sub_tendsto`,
  `Papers.arxiv_2601_18232.PsiFun_three_two_sqrt_ratio_isEquivalent`: Appendix J asymptotics
  for the constant-argument regime $\mu_{1,1} = |\mu_{2,0}| > 0$.
-/

namespace Papers.arxiv_2601_18232

public section

open Filter Topology
open scoped BigOperators

/-! ### Section 1: Exponential Partial-Sum Tail Bounds and Decay Helpers -/

/-- Partial sum $\sum_{j=0}^{n-1} x^j / j!$ of the real exponential series. -/
private noncomputable def expPartial (x : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, x ^ j / (j.factorial : ℝ)

private lemma hasSum_exp_real (x : ℝ) :
    HasSum (fun j : ℕ => x ^ j / (j.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private lemma abs_expPartial_le_exp_abs (x : ℝ) (n : ℕ) :
    |expPartial x n| ≤ Real.exp |x| := by
  calc |expPartial x n|
      ≤ ∑ j ∈ Finset.range n, |x ^ j / (j.factorial : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.range n, |x| ^ j / (j.factorial : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (j.factorial : ℝ))]
    _ ≤ Real.exp |x| := Real.sum_le_exp_of_nonneg (abs_nonneg x) n

private lemma factorial_mul_factorial_le_add (k n : ℕ) :
    k.factorial * n.factorial ≤ (k + n).factorial := by
  have hpos : 1 ≤ (k + n).choose k := Nat.choose_pos (Nat.le_add_right k n)
  have hmul := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k n)
  rw [Nat.add_sub_cancel_left] at hmul
  calc k.factorial * n.factorial
      = 1 * (k.factorial * n.factorial) := (one_mul _).symm
    _ ≤ (k + n).choose k * (k.factorial * n.factorial) := Nat.mul_le_mul_right _ hpos
    _ = (k + n).factorial := by linarith

private lemma abs_expPartial_sub_exp_le (x : ℝ) (n : ℕ) :
    |expPartial x n - Real.exp x| ≤ |x| ^ n / (n.factorial : ℝ) * Real.exp |x| := by
  have hsum : HasSum (fun j : ℕ => x ^ j / (j.factorial : ℝ)) (Real.exp x) :=
    hasSum_exp_real x
  have hsplit := hsum.summable.sum_add_tsum_nat_add n
  rw [hsum.tsum_eq] at hsplit
  have hdiff : expPartial x n - Real.exp x =
      -(∑' k : ℕ, x ^ (k + n) / ((k + n).factorial : ℝ)) := by
    dsimp [expPartial]
    linarith
  rw [hdiff, abs_neg]
  have hnorm_sum : Summable (fun k : ℕ => ‖x ^ (k + n) / ((k + n).factorial : ℝ)‖) := by
    have hbase : Summable (fun j : ℕ => |x| ^ j / (j.factorial : ℝ)) :=
      (hasSum_exp_real |x|).summable
    have hshift : Summable (fun k : ℕ => |x| ^ (k + n) / ((k + n).factorial : ℝ)) :=
      (summable_nat_add_iff n).mpr hbase
    refine hshift.congr fun k => ?_
    rw [Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < ((k + n).factorial : ℝ))]
  have hle1 : |∑' k : ℕ, x ^ (k + n) / ((k + n).factorial : ℝ)| ≤
      ∑' k : ℕ, |x| ^ (k + n) / ((k + n).factorial : ℝ) := by
    have h1 := norm_tsum_le_tsum_norm hnorm_sum
    rw [Real.norm_eq_abs] at h1
    refine h1.trans_eq (tsum_congr fun k => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < ((k + n).factorial : ℝ))]
  have hdom : Summable (fun k : ℕ => (|x| ^ n / (n.factorial : ℝ)) *
      (|x| ^ k / (k.factorial : ℝ))) :=
    (hasSum_exp_real |x|).summable.mul_left _
  have hle2 : ∑' k : ℕ, |x| ^ (k + n) / ((k + n).factorial : ℝ) ≤
      ∑' k : ℕ, (|x| ^ n / (n.factorial : ℝ)) * (|x| ^ k / (k.factorial : ℝ)) := by
    refine ((summable_nat_add_iff n).mpr (hasSum_exp_real |x|).summable).tsum_le_tsum
      (fun k => ?_) hdom
    have hfac : (k.factorial : ℝ) * (n.factorial : ℝ) ≤ ((k + n).factorial : ℝ) := by
      exact_mod_cast factorial_mul_factorial_le_add k n
    have hpos1 : (0 : ℝ) < (k.factorial : ℝ) * (n.factorial : ℝ) := by positivity
    rw [pow_add, mul_comm (|x| ^ k) (|x| ^ n), div_mul_div_comm, mul_comm (n.factorial : ℝ)]
    exact div_le_div_of_nonneg_left (by positivity) hpos1 hfac
  calc |∑' k : ℕ, x ^ (k + n) / ((k + n).factorial : ℝ)|
      ≤ ∑' k : ℕ, |x| ^ (k + n) / ((k + n).factorial : ℝ) := hle1
    _ ≤ ∑' k : ℕ, (|x| ^ n / (n.factorial : ℝ)) * (|x| ^ k / (k.factorial : ℝ)) := hle2
    _ = (|x| ^ n / (n.factorial : ℝ)) * Real.exp |x| := by
        rw [tsum_mul_left, (hasSum_exp_real |x|).tsum_eq]

private lemma mul_abs_expPartial_succ_sub_exp_le (x : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * |expPartial x (n + 1) - Real.exp x| ≤
      |x| * Real.exp |x| * (|x| ^ n / (n.factorial : ℝ)) := by
  have h := abs_expPartial_sub_exp_le x (n + 1)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc ((n : ℝ) + 1) * |expPartial x (n + 1) - Real.exp x|
      ≤ ((n : ℝ) + 1) * (|x| ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ) * Real.exp |x|) :=
        mul_le_mul_of_nonneg_left h hn1.le
    _ = |x| * Real.exp |x| * (|x| ^ n / (n.factorial : ℝ)) := by
        rw [Nat.factorial_succ, pow_succ']
        push_cast
        have hne : ((n : ℝ) + 1) ≠ 0 := hn1.ne'
        field_simp

private lemma abs_expPartial_succ_sub_exp_le (x : ℝ) (n : ℕ) :
    |expPartial x (n + 1) - Real.exp x| ≤
      |x| * Real.exp |x| * (|x| ^ n / (n.factorial : ℝ)) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  calc |expPartial x (n + 1) - Real.exp x|
      = 1 * |expPartial x (n + 1) - Real.exp x| := (one_mul _).symm
    _ ≤ ((n : ℝ) + 1) * |expPartial x (n + 1) - Real.exp x| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ ≤ |x| * Real.exp |x| * (|x| ^ n / (n.factorial : ℝ)) :=
        mul_abs_expPartial_succ_sub_exp_le x n

private lemma sum_j_mul_pow_div_factorial (x : ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 2), (j : ℝ) * (x ^ j / (j.factorial : ℝ)) =
      x * expPartial x (m + 1) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero, expPartial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.factorial_succ, pow_succ']
  push_cast
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp

private lemma sum_j_mul_sub_one_div_two_mul_pow_div_factorial (x : ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 3),
        (j : ℝ) * ((j : ℝ) - 1) / 2 * (x ^ j / (j.factorial : ℝ)) =
      (x ^ 2 / 2) * expPartial x (m + 1) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.zero_add, Nat.cast_zero, Nat.cast_one, sub_self, zero_mul, mul_zero, zero_div,
    add_zero, expPartial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.factorial_succ, Nat.factorial_succ, pow_succ', pow_succ']
  push_cast
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hk2 : ((k : ℝ) + 1 + 1) ≠ 0 := by positivity
  field_simp
  ring

private lemma isLittleO_pow_div_factorial_pow (A : ℝ) {r : ℝ} (hr : 0 < r) :
    (fun n : ℕ => A ^ n / (n.factorial : ℝ)) =o[atTop] (fun n : ℕ => r ^ n) := by
  rw [Asymptotics.isLittleO_iff_tendsto'
    (Eventually.of_forall fun n h => absurd h (pow_pos hr n).ne')]
  have hlim : Tendsto (fun n : ℕ => (A / r) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) :=
    FloorSemiring.tendsto_pow_div_factorial_atTop (A / r)
  refine hlim.congr fun n => ?_
  rw [div_pow, div_div, mul_comm (r ^ n), ← div_div]

private lemma tendsto_nat_mul_pow_div_factorial_zero (A : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (A ^ n / (n.factorial : ℝ))) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h : Tendsto (fun n : ℕ => A * (A ^ n / (n.factorial : ℝ))) atTop (𝓝 (A * 0)) :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop A).const_mul A
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  rw [Nat.factorial_succ, pow_succ']
  push_cast
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp

private lemma tendsto_nat_mul_pow_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) * q ^ n) atTop (𝓝 0) := by
  simpa using tendsto_pow_const_mul_const_pow_of_lt_one 1 hq0 hq1

private lemma sqrt_isEquivalent_of_sub_tendsto_zero {u v : ℕ → ℝ}
    (hsub : Tendsto (fun n => u n - v n) atTop (𝓝 0))
    (hv : Tendsto v atTop atTop) :
    Asymptotics.IsEquivalent atTop (fun n => Real.sqrt (u n)) (fun n => Real.sqrt (v n)) := by
  have hv_pos : ∀ᶠ n in atTop, 0 < v n := hv.eventually_gt_atTop 0
  have hsqrt_ne : ∀ᶠ n in atTop, Real.sqrt (v n) ≠ 0 :=
    hv_pos.mono fun n hn => (Real.sqrt_pos.mpr hn).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one hsqrt_ne]
  have hdiv_zero : Tendsto (fun n => (u n - v n) / v n) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n => (v n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hv
    simpa [div_eq_mul_inv] using hsub.mul hinv
  have hratio : Tendsto (fun n => u n / v n) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => (u n - v n) / v n + 1) atTop (𝓝 (0 + 1)) :=
      hdiv_zero.add tendsto_const_nhds
    rw [zero_add] at h1
    refine h1.congr' (hv_pos.mono fun n hn => ?_)
    field_simp [hn.ne']
    ring
  have hsqrt_ratio : Tendsto (fun n => Real.sqrt (u n / v n)) atTop (𝓝 1) := by
    have hcomp := (Real.continuous_sqrt.tendsto 1).comp hratio
    rw [Real.sqrt_one] at hcomp
    exact hcomp
  have hu_pos : ∀ᶠ n in atTop, 0 < u n := by
    have hhalf : ∀ᶠ n in atTop, (1 / 2 : ℝ) < u n / v n :=
      hratio.eventually (Ioi_mem_nhds (by norm_num))
    filter_upwards [hv_pos, hhalf] with n hvn hq
    have h1 : (1 / 2 : ℝ) * v n < u n := (lt_div_iff₀ hvn).mp hq
    linarith
  refine hsqrt_ratio.congr' ?_
  filter_upwards [hu_pos, hv_pos] with n hun hvn
  simp only [Pi.div_apply, Real.sqrt_div hun.le]

/-! ### Section 2: Appendix I Constant and Exact Decompositions -/

/-- Asymptotic shift constant $C = -(a - 2b - c)/b - c/(b - c)$ in the complex double-cover
ratio expansion. -/
noncomputable def corComplexConst (a b c : ℝ) : ℝ :=
  -(a - 2 * b - c) / b - c / (b - c)

/-- Defining formula for `corComplexConst`. -/
lemma corComplexConst_def (a b c : ℝ) :
    corComplexConst a b c = -(a - 2 * b - c) / b - c / (b - c) := by
  rfl

private lemma psiFun_one_decomp_pos {a b c : ℝ} (hc : 0 < c) (hcb : c < b) (n : ℕ) :
    psiFun n a b 1 c / (n.factorial : ℝ) ^ 2 -
        b ^ n * (1 - c / b)⁻¹ * Real.exp ((a - b - c) / b) =
      (b / (b - c)) * b ^ n * (expPartial ((a - b - c) / b) (n + 1) -
          Real.exp ((a - b - c) / b)) -
        (c / (b - c)) * c ^ n * expPartial ((a - b - c) / c) (n + 1) := by
  have hb : 0 < b := lt_trans hc hcb
  have hbc : b ≠ c := ne_of_gt hcb
  have hsub : b - c ≠ 0 := sub_ne_zero.mpr hbc
  rw [psiFun_one_div_sq_factorial n hbc]
  have hsplit : ∑ j ∈ Finset.range (n + 1),
      ((a - b - c) ^ j / (j.factorial : ℝ)) *
        ((b ^ (n - j + 1) - c ^ (n - j + 1)) / (b - c)) =
      (b / (b - c)) * b ^ n * expPartial ((a - b - c) / b) (n + 1) -
        (c / (b - c)) * c ^ n * expPartial ((a - b - c) / c) (n + 1) := by
    simp only [expPartial, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hbn : b ^ n = b ^ (n - j) * b ^ j := by rw [← pow_add, Nat.sub_add_cancel hjn]
    have hcn : c ^ n = c ^ (n - j) * c ^ j := by rw [← pow_add, Nat.sub_add_cancel hjn]
    have hbj : b ^ j ≠ 0 := (pow_pos hb j).ne'
    have hcj : c ^ j ≠ 0 := (pow_pos hc j).ne'
    rw [div_pow, div_pow, pow_succ, pow_succ, hbn, hcn]
    field_simp [hsub, hbj, hcj]
  rw [hsplit]
  have hinv : (1 - c / b)⁻¹ = b / (b - c) := by
    field_simp [hb.ne', hsub]
  rw [hinv]
  ring

private lemma psiFun_one_decomp_zero {a b : ℝ} (hb : 0 < b) (n : ℕ) :
    psiFun n a b 1 0 / (n.factorial : ℝ) ^ 2 - b ^ n * Real.exp ((a - b) / b) =
      b ^ n * (expPartial ((a - b) / b) (n + 1) - Real.exp ((a - b) / b)) := by
  have hb0 : b ≠ 0 := hb.ne'
  rw [psiFun_one_div_sq_factorial n hb0]
  have hsum : ∑ j ∈ Finset.range (n + 1),
      ((a - b - 0) ^ j / (j.factorial : ℝ)) *
        ((b ^ (n - j + 1) - (0 : ℝ) ^ (n - j + 1)) / (b - 0)) =
      b ^ n * expPartial ((a - b) / b) (n + 1) := by
    simp only [expPartial, Finset.mul_sum, sub_zero, zero_pow (Nat.succ_ne_zero _)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hbn : b ^ n = b ^ (n - j) * b ^ j := by rw [← pow_add, Nat.sub_add_cancel hjn]
    have hbj : b ^ j ≠ 0 := (pow_pos hb j).ne'
    rw [div_pow, pow_succ, hbn]
    field_simp [hb0, hbj]
  rw [hsum]
  ring

private lemma psiFun_two_decomp_pos {a b c : ℝ} (hc : 0 < c) (hcb : c < b) (m : ℕ) :
    let n := m + 1
    let x := (a - 2 * b - c) / b
    psiFun n a b 2 c / (n.factorial : ℝ) ^ 2 -
        b ^ n * (1 - c / b)⁻¹ * Real.exp x * ((n : ℝ) + 1 + corComplexConst a b c) =
      (b / (b - c)) * b ^ n * (((n : ℝ) + 1 - c / (b - c)) *
          (expPartial x (n + 1) - Real.exp x) -
        x * (expPartial x n - Real.exp x)) +
        (c ^ 2 / (b - c) ^ 2) * c ^ n * expPartial ((a - 2 * b - c) / c) (n + 1) := by
  intro n x
  have hb : 0 < b := lt_trans hc hcb
  have hbc : b ≠ c := ne_of_gt hcb
  have hsub : b - c ≠ 0 := sub_ne_zero.mpr hbc
  rw [psiFun_two_div_sq_factorial n hbc]
  have hsplit : ∑ j ∈ Finset.range (n + 1),
      ((a - 2 * b - c) ^ j / (j.factorial : ℝ)) *
        ((b / (b - c)) * (((n - j : ℕ) : ℝ) + 1) * b ^ (n - j) -
          (b * c / (b - c) ^ 2) * b ^ (n - j) +
          (c ^ 2 / (b - c) ^ 2) * c ^ (n - j)) =
      (b / (b - c)) * b ^ n * (((n : ℝ) + 1 - c / (b - c)) * expPartial x (n + 1) -
          ∑ j ∈ Finset.range (n + 1), (j : ℝ) * (x ^ j / (j.factorial : ℝ))) +
        (c ^ 2 / (b - c) ^ 2) * c ^ n * expPartial ((a - 2 * b - c) / c) (n + 1) := by
    simp only [expPartial, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcast : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub hjn
    have hbn : b ^ n = b ^ (n - j) * b ^ j := by rw [← pow_add, Nat.sub_add_cancel hjn]
    have hcn : c ^ n = c ^ (n - j) * c ^ j := by rw [← pow_add, Nat.sub_add_cancel hjn]
    have hbj : b ^ j ≠ 0 := (pow_pos hb j).ne'
    have hcj : c ^ j ≠ 0 := (pow_pos hc j).ne'
    rw [hcast]
    dsimp only [x]
    rw [div_pow, div_pow, hbn, hcn]
    field_simp [hsub, hbj, hcj]
    ring
  rw [hsplit]
  have hjsum : ∑ j ∈ Finset.range (n + 1), (j : ℝ) * (x ^ j / (j.factorial : ℝ)) =
      x * expPartial x n := sum_j_mul_pow_div_factorial x m
  rw [hjsum, corComplexConst_def]
  have hinv : (1 - c / b)⁻¹ = b / (b - c) := by
    field_simp [hb.ne', hsub]
  rw [hinv]
  dsimp only [x]
  ring

private lemma psiFun_two_decomp_zero {a b : ℝ} (hb : 0 < b) (m : ℕ) :
    let n := m + 1
    let x := (a - 2 * b) / b
    psiFun n a b 2 0 / (n.factorial : ℝ) ^ 2 -
        b ^ n * Real.exp x * (((n : ℝ) + 1) - x) =
      b ^ n * (((n : ℝ) + 1) * (expPartial x (n + 1) - Real.exp x) -
        x * (expPartial x n - Real.exp x)) := by
  intro n x
  have hb0 : b ≠ 0 := hb.ne'
  rw [psiFun_two_div_sq_factorial n hb0]
  have hsplit : ∑ j ∈ Finset.range (n + 1),
      ((a - 2 * b - 0) ^ j / (j.factorial : ℝ)) *
        ((b / (b - 0)) * (((n - j : ℕ) : ℝ) + 1) * b ^ (n - j) -
          (b * 0 / (b - 0) ^ 2) * b ^ (n - j) +
          ((0 : ℝ) ^ 2 / (b - 0) ^ 2) * (0 : ℝ) ^ (n - j)) =
      b ^ n * (((n : ℝ) + 1) * expPartial x (n + 1) -
          ∑ j ∈ Finset.range (n + 1), (j : ℝ) * (x ^ j / (j.factorial : ℝ))) := by
    simp only [expPartial, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib, sub_zero, mul_zero,
      zero_div, zero_mul, div_self hb0, one_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcast : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub hjn
    have hbn : b ^ n = b ^ (n - j) * b ^ j := by rw [← pow_add, Nat.sub_add_cancel hjn]
    have hbj : b ^ j ≠ 0 := (pow_pos hb j).ne'
    rw [hcast]
    dsimp only [x]
    rw [div_pow, hbn]
    field_simp [hbj]
    ring
  rw [hsplit]
  have hjsum : ∑ j ∈ Finset.range (n + 1), (j : ℝ) * (x ^ j / (j.factorial : ℝ)) =
      x * expPartial x n := sum_j_mul_pow_div_factorial x m
  rw [hjsum]
  ring

/-! ### Section 3: Sharp Repaired Appendix I Lemma -/

/-- Sharp asymptotic expansion for $\psi_n(a, b, 1, c) / (n!)^2$ with $O(c^n)$ remainder
when $0 < c < b$. -/
theorem psiFun_one_asymptotic_pos {a b c : ℝ} (hc : 0 < c) (hcb : c < b) :
    (fun n => psiFun n a b 1 c / (n.factorial : ℝ) ^ 2 -
        b ^ n * (1 - c / b)⁻¹ * Real.exp ((a - b - c) / b)) =O[atTop]
      (fun n => c ^ n) := by
  have hb : 0 < b := lt_trans hc hcb
  have hsub : 0 < b - c := sub_pos.mpr hcb
  set u := a - b - c
  have h1 : (fun n => (b / (b - c)) * b ^ n *
      (expPartial (u / b) (n + 1) - Real.exp (u / b))) =O[atTop] (fun n => c ^ n) := by
    have hbigO : (fun n => (b / (b - c)) * b ^ n *
        (expPartial (u / b) (n + 1) - Real.exp (u / b))) =O[atTop]
        (fun n => |u| ^ n / (n.factorial : ℝ)) := by
      refine Asymptotics.isBigO_iff.mpr ⟨(b / (b - c)) * (|u / b| * Real.exp |u / b|),
        Eventually.of_forall fun n => ?_⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (pow_nonneg (abs_nonneg u) n) (Nat.cast_nonneg _)),
        abs_mul, abs_mul, abs_of_pos (div_pos hb hsub), abs_of_pos (pow_pos hb n)]
      have hbd := abs_expPartial_succ_sub_exp_le (u / b) n
      calc (b / (b - c)) * b ^ n * |expPartial (u / b) (n + 1) - Real.exp (u / b)|
          ≤ (b / (b - c)) * b ^ n *
              (|u / b| * Real.exp |u / b| * (|u / b| ^ n / (n.factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = (b / (b - c)) * (|u / b| * Real.exp |u / b|) * (|u| ^ n / (n.factorial : ℝ)) := by
            rw [abs_div, abs_of_pos hb, div_pow]
            have hbn : b ^ n ≠ 0 := (pow_pos hb n).ne'
            field_simp [hbn]
    exact hbigO.trans (isLittleO_pow_div_factorial_pow |u| hc).isBigO
  have h2 : (fun n => (c / (b - c)) * c ^ n * expPartial (u / c) (n + 1)) =O[atTop]
      (fun n => c ^ n) := by
    refine Asymptotics.isBigO_iff.mpr ⟨(c / (b - c)) * Real.exp |u / c|,
      Eventually.of_forall fun n => ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hc n),
      abs_mul, abs_mul, abs_of_pos (div_pos hc hsub), abs_of_pos (pow_pos hc n)]
    calc (c / (b - c)) * c ^ n * |expPartial (u / c) (n + 1)|
        ≤ (c / (b - c)) * c ^ n * Real.exp |u / c| :=
          mul_le_mul_of_nonneg_left (abs_expPartial_le_exp_abs (u / c) (n + 1)) (by positivity)
      _ = (c / (b - c)) * Real.exp |u / c| * c ^ n := by ring
  exact (h1.sub h2).congr' (Eventually.of_forall fun n => (psiFun_one_decomp_pos hc hcb n).symm)
    EventuallyEq.rfl

/-- Sharp asymptotic expansion for $\psi_n(a, b, 2, c) / (n!)^2$ with $O(c^n)$ remainder
when $0 < c < b$. -/
theorem psiFun_two_asymptotic_pos {a b c : ℝ} (hc : 0 < c) (hcb : c < b) :
    (fun n => psiFun n a b 2 c / (n.factorial : ℝ) ^ 2 -
        b ^ n * (1 - c / b)⁻¹ * Real.exp ((a - 2 * b - c) / b) *
          ((n : ℝ) + 1 + corComplexConst a b c)) =O[atTop]
      (fun n => c ^ n) := by
  have hb : 0 < b := lt_trans hc hcb
  have hsub : 0 < b - c := sub_pos.mpr hcb
  set v := a - 2 * b - c
  set x := v / b
  let C₁ : ℝ := (b / (b - c)) * ((2 + c / (b - c)) * (|x| * Real.exp |x|))
  have h1 : (fun n : ℕ => (b / (b - c)) * b ^ n *
      (((n : ℝ) + 1 - c / (b - c)) * (expPartial x (n + 1) - Real.exp x) -
        x * (expPartial x n - Real.exp x))) =O[atTop] (fun n : ℕ => c ^ n) := by
    have hbigO : (fun n : ℕ => (b / (b - c)) * b ^ n *
        (((n : ℝ) + 1 - c / (b - c)) * (expPartial x (n + 1) - Real.exp x) -
          x * (expPartial x n - Real.exp x))) =O[atTop]
        (fun n : ℕ => |v| ^ n / (n.factorial : ℝ)) := by
      refine Asymptotics.isBigO_iff.mpr ⟨C₁, Eventually.of_forall fun n => ?_⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (pow_nonneg (abs_nonneg v) n) (Nat.cast_nonneg _)),
        abs_mul, abs_mul, abs_of_pos (div_pos hb hsub), abs_of_pos (pow_pos hb n)]
      have hterm1 : |((n : ℝ) + 1 - c / (b - c)) * (expPartial x (n + 1) - Real.exp x)| ≤
          (1 + c / (b - c)) * (|x| * Real.exp |x| * (|x| ^ n / (n.factorial : ℝ))) := by
        rw [abs_mul]
        have htri : |(n : ℝ) + 1 - c / (b - c)| ≤ ((n : ℝ) + 1) + c / (b - c) := by
          calc |(n : ℝ) + 1 - c / (b - c)|
              ≤ |(n : ℝ) + 1| + |c / (b - c)| := abs_sub _ _
            _ = ((n : ℝ) + 1) + c / (b - c) := by
                rw [abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1),
                  abs_of_pos (div_pos hc hsub)]
        calc |(n : ℝ) + 1 - c / (b - c)| * |expPartial x (n + 1) - Real.exp x|
            ≤ (((n : ℝ) + 1) + c / (b - c)) * |expPartial x (n + 1) - Real.exp x| :=
              mul_le_mul_of_nonneg_right htri (abs_nonneg _)
          _ = ((n : ℝ) + 1) * |expPartial x (n + 1) - Real.exp x| +
                (c / (b - c)) * |expPartial x (n + 1) - Real.exp x| := add_mul _ _ _
          _ ≤ |x| * Real.exp |x| * (|x| ^ n / (n.factorial : ℝ)) +
                (c / (b - c)) * (|x| * Real.exp |x| * (|x| ^ n / (n.factorial : ℝ))) :=
              add_le_add (mul_abs_expPartial_succ_sub_exp_le x n)
                (mul_le_mul_of_nonneg_left (abs_expPartial_succ_sub_exp_le x n)
                  (div_pos hc hsub).le)
          _ = (1 + c / (b - c)) * (|x| * Real.exp |x| * (|x| ^ n / (n.factorial : ℝ))) := by ring
      have hterm2 : |x * (expPartial x n - Real.exp x)| ≤
          |x| * Real.exp |x| * (|x| ^ n / (n.factorial : ℝ)) := by
        rw [abs_mul]
        calc |x| * |expPartial x n - Real.exp x|
            ≤ |x| * (|x| ^ n / (n.factorial : ℝ) * Real.exp |x|) :=
              mul_le_mul_of_nonneg_left (abs_expPartial_sub_exp_le x n) (abs_nonneg x)
          _ = |x| * Real.exp |x| * (|x| ^ n / (n.factorial : ℝ)) := by ring
      have hcomb : |((n : ℝ) + 1 - c / (b - c)) * (expPartial x (n + 1) - Real.exp x) -
          x * (expPartial x n - Real.exp x)| ≤
          (2 + c / (b - c)) * (|x| * Real.exp |x| * (|x| ^ n / (n.factorial : ℝ))) := by
        calc _ ≤ |((n : ℝ) + 1 - c / (b - c)) * (expPartial x (n + 1) - Real.exp x)| +
              |x * (expPartial x n - Real.exp x)| := abs_sub _ _
          _ ≤ _ := add_le_add hterm1 hterm2
          _ = _ := by ring
      calc (b / (b - c)) * b ^ n *
            |((n : ℝ) + 1 - c / (b - c)) * (expPartial x (n + 1) - Real.exp x) -
              x * (expPartial x n - Real.exp x)|
          ≤ (b / (b - c)) * b ^ n *
              ((2 + c / (b - c)) * (|x| * Real.exp |x| * (|x| ^ n / (n.factorial : ℝ)))) :=
            mul_le_mul_of_nonneg_left hcomb (by positivity)
        _ = C₁ * (|v| ^ n / (n.factorial : ℝ)) := by
            dsimp only [C₁, x]
            rw [abs_div, abs_of_pos hb, div_pow]
            have hbn : b ^ n ≠ 0 := (pow_pos hb n).ne'
            field_simp [hbn]
    exact hbigO.trans (isLittleO_pow_div_factorial_pow |v| hc).isBigO
  have h2 : (fun n => (c ^ 2 / (b - c) ^ 2) * c ^ n * expPartial (v / c) (n + 1)) =O[atTop]
      (fun n => c ^ n) := by
    refine Asymptotics.isBigO_iff.mpr ⟨(c ^ 2 / (b - c) ^ 2) * Real.exp |v / c|,
      Eventually.of_forall fun n => ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hc n),
      abs_mul, abs_mul, abs_of_pos (div_pos (pow_pos hc 2) (pow_pos hsub 2)),
      abs_of_pos (pow_pos hc n)]
    calc (c ^ 2 / (b - c) ^ 2) * c ^ n * |expPartial (v / c) (n + 1)|
        ≤ (c ^ 2 / (b - c) ^ 2) * c ^ n * Real.exp |v / c| :=
          mul_le_mul_of_nonneg_left (abs_expPartial_le_exp_abs (v / c) (n + 1)) (by positivity)
      _ = (c ^ 2 / (b - c) ^ 2) * Real.exp |v / c| * c ^ n := by ring
  refine (h1.add h2).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (psiFun_two_decomp_pos hc hcb m).symm

/-- Super-exponential remainder bound for $\psi_n(a, b, 1, 0) / (n!)^2$ when $0 < b$. -/
theorem psiFun_one_asymptotic_zero {a b : ℝ} (hb : 0 < b) :
    (fun n => psiFun n a b 1 0 / (n.factorial : ℝ) ^ 2 -
        b ^ n * Real.exp ((a - b) / b)) =O[atTop]
      (fun n => (|a - b| + 1) ^ n / (n.factorial : ℝ)) := by
  set u := a - b
  refine Asymptotics.isBigO_iff.mpr ⟨|u / b| * Real.exp |u / b|,
    Eventually.of_forall fun n => ?_⟩
  have hu1 : (0 : ℝ) ≤ |u| + 1 := by positivity
  rw [psiFun_one_decomp_zero hb n, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_of_pos (pow_pos hb n),
    abs_of_nonneg (div_nonneg (pow_nonneg hu1 n) (Nat.cast_nonneg _))]
  calc b ^ n * |expPartial (u / b) (n + 1) - Real.exp (u / b)|
      ≤ b ^ n * (|u / b| * Real.exp |u / b| * (|u / b| ^ n / (n.factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left (abs_expPartial_succ_sub_exp_le (u / b) n) (pow_pos hb n).le
    _ = |u / b| * Real.exp |u / b| * (|u| ^ n / (n.factorial : ℝ)) := by
        rw [abs_div, abs_of_pos hb, div_pow]
        have hbn : b ^ n ≠ 0 := (pow_pos hb n).ne'
        field_simp [hbn]
    _ ≤ |u / b| * Real.exp |u / b| * ((|u| + 1) ^ n / (n.factorial : ℝ)) := by
        gcongr
        linarith

/-- For every $r > 0$, the remainder for $\psi_n(a, b, 1, 0) / (n!)^2$ is $o(r^n)$. -/
theorem psiFun_one_asymptotic_zero_isLittleO {a b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    (fun n => psiFun n a b 1 0 / (n.factorial : ℝ) ^ 2 -
        b ^ n * Real.exp ((a - b) / b)) =o[atTop]
      (fun n => r ^ n) :=
  (psiFun_one_asymptotic_zero hb).trans_isLittleO
    (isLittleO_pow_div_factorial_pow (|a - b| + 1) hr)

/-- Super-exponential remainder bound for $\psi_n(a, b, 2, 0) / (n!)^2$ when $0 < b$. -/
theorem psiFun_two_asymptotic_zero {a b : ℝ} (hb : 0 < b) :
    (fun n => psiFun n a b 2 0 / (n.factorial : ℝ) ^ 2 -
        b ^ n * Real.exp ((a - 2 * b) / b) * (((n : ℝ) + 1) - (a - 2 * b) / b)) =O[atTop]
      (fun n => (|a - 2 * b| + 1) ^ n / (n.factorial : ℝ)) := by
  set v := a - 2 * b
  set x := v / b
  refine Asymptotics.isBigO_iff.mpr ⟨2 * (|x| * Real.exp |x|), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hv1 : (0 : ℝ) ≤ |v| + 1 := by positivity
  rw [psiFun_two_decomp_zero hb m, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_of_pos (pow_pos hb (m + 1)),
    abs_of_nonneg (div_nonneg (pow_nonneg hv1 (m + 1)) (Nat.cast_nonneg _))]
  have hterm1 : |(((m + 1 : ℕ) : ℝ) + 1) * (expPartial x (m + 1 + 1) - Real.exp x)| ≤
      |x| * Real.exp |x| * (|x| ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1)]
    exact mul_abs_expPartial_succ_sub_exp_le x (m + 1)
  have hterm2 : |x * (expPartial x (m + 1) - Real.exp x)| ≤
      |x| * Real.exp |x| * (|x| ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
    rw [abs_mul]
    calc |x| * |expPartial x (m + 1) - Real.exp x|
        ≤ |x| * (|x| ^ (m + 1) / ((m + 1).factorial : ℝ) * Real.exp |x|) :=
          mul_le_mul_of_nonneg_left (abs_expPartial_sub_exp_le x (m + 1)) (abs_nonneg x)
      _ = |x| * Real.exp |x| * (|x| ^ (m + 1) / ((m + 1).factorial : ℝ)) := by ring
  have hcomb : |(((m + 1 : ℕ) : ℝ) + 1) * (expPartial x (m + 1 + 1) - Real.exp x) -
      x * (expPartial x (m + 1) - Real.exp x)| ≤
      2 * (|x| * Real.exp |x| * (|x| ^ (m + 1) / ((m + 1).factorial : ℝ))) := by
    calc _ ≤ |(((m + 1 : ℕ) : ℝ) + 1) * (expPartial x (m + 1 + 1) - Real.exp x)| +
          |x * (expPartial x (m + 1) - Real.exp x)| := abs_sub _ _
      _ ≤ _ := add_le_add hterm1 hterm2
      _ = _ := by ring
  calc b ^ (m + 1) *
        |(((m + 1 : ℕ) : ℝ) + 1) * (expPartial x (m + 1 + 1) - Real.exp x) -
          x * (expPartial x (m + 1) - Real.exp x)|
      ≤ b ^ (m + 1) *
          (2 * (|x| * Real.exp |x| * (|x| ^ (m + 1) / ((m + 1).factorial : ℝ)))) :=
        mul_le_mul_of_nonneg_left hcomb (pow_pos hb _).le
    _ = 2 * (|x| * Real.exp |x|) * (|v| ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
        dsimp only [x]
        rw [abs_div, abs_of_pos hb, div_pow]
        have hbn : b ^ (m + 1) ≠ 0 := (pow_pos hb (m + 1)).ne'
        field_simp [hbn]
    _ ≤ 2 * (|x| * Real.exp |x|) * ((|v| + 1) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
        gcongr
        linarith

/-- For every $r > 0$, the remainder for $\psi_n(a, b, 2, 0) / (n!)^2$ is $o(r^n)$. -/
theorem psiFun_two_asymptotic_zero_isLittleO {a b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    (fun n => psiFun n a b 2 0 / (n.factorial : ℝ) ^ 2 -
        b ^ n * Real.exp ((a - 2 * b) / b) * (((n : ℝ) + 1) - (a - 2 * b) / b)) =o[atTop]
      (fun n => r ^ n) :=
  (psiFun_two_asymptotic_zero hb).trans_isLittleO
    (isLittleO_pow_div_factorial_pow (|a - 2 * b| + 1) hr)

/-- Geometric-rate bound for the normalized $m = 1$ remainder valid for all $0 \le c < b$. -/
private lemma psiFun_one_div_bn_sub_isBigO {a b c : ℝ} (hc : 0 ≤ c) (hcb : c < b) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      (fun n => psiFun n a b 1 c / ((n.factorial : ℝ) ^ 2 * b ^ n) -
          (1 - c / b)⁻¹ * Real.exp ((a - b - c) / b)) =O[atTop] (fun n => q ^ n) := by
  have hb : 0 < b := lt_of_le_of_lt hc hcb
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    have h0 := (psiFun_one_asymptotic_zero_isLittleO (a := a) hb (r :=
      b / 2) (by positivity)).isBigO
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp h0
    refine Asymptotics.isBigO_iff.mpr ⟨C, hC.mono fun n hn => ?_⟩
    have hbn : (0 : ℝ) < b ^ n := pow_pos hb n
    have hrew : psiFun n a b 1 0 / ((n.factorial : ℝ) ^ 2 * b ^ n) -
        (1 - 0 / b)⁻¹ * Real.exp ((a - b - 0) / b) =
        (psiFun n a b 1 0 / (n.factorial : ℝ) ^ 2 - b ^ n * Real.exp ((a - b) / b)) / b ^ n := by
      simp only [zero_div, sub_zero, inv_one, one_mul]
      field_simp [hbn.ne']
    rw [hrew, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hbn,
      abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (pow_pos (by positivity : 0 < b / 2) n)] at hn
    calc |psiFun n a b 1 0 / (n.factorial : ℝ) ^ 2 - b ^ n * Real.exp ((a - b) / b)| / b ^ n
        ≤ C * (b / 2) ^ n / b ^ n := div_le_div_of_nonneg_right hn hbn.le
      _ = C * (1 / 2 : ℝ) ^ n := by
          rw [div_pow, div_pow, one_pow]
          field_simp [hbn.ne']
  · refine ⟨c / b, div_nonneg hc hb.le, (div_lt_one hb).mpr hcb, ?_⟩
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (psiFun_one_asymptotic_pos (a := a) hcpos hcb)
    refine Asymptotics.isBigO_iff.mpr ⟨C, hC.mono fun n hn => ?_⟩
    have hbn : (0 : ℝ) < b ^ n := pow_pos hb n
    have hrew : psiFun n a b 1 c / ((n.factorial : ℝ) ^ 2 * b ^ n) -
        (1 - c / b)⁻¹ * Real.exp ((a - b - c) / b) =
        (psiFun n a b 1 c / (n.factorial : ℝ) ^ 2 -
          b ^ n * (1 - c / b)⁻¹ * Real.exp ((a - b - c) / b)) / b ^ n := by
      field_simp [hbn.ne']
    rw [hrew, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hbn,
      abs_of_pos (pow_pos (div_pos hcpos hb) n)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hcpos n)] at hn
    calc |psiFun n a b 1 c / (n.factorial : ℝ) ^ 2 -
            b ^ n * (1 - c / b)⁻¹ * Real.exp ((a - b - c) / b)| / b ^ n
        ≤ C * c ^ n / b ^ n := div_le_div_of_nonneg_right hn hbn.le
      _ = C * (c / b) ^ n := by rw [div_pow, mul_div_assoc]

/-- Unified normalized limit for $\psi_n(a, b, 1, c)$ for all $0 \le c < b$. -/
theorem psiFun_one_div_bn_tendsto {a b c : ℝ} (hc : 0 ≤ c) (hcb : c < b) :
    Tendsto (fun n => psiFun n a b 1 c / ((n.factorial : ℝ) ^ 2 * b ^ n))
      atTop (𝓝 ((1 - c / b)⁻¹ * Real.exp ((a - b - c) / b))) := by
  obtain ⟨q, hq0, hq1, hO⟩ := psiFun_one_div_bn_sub_isBigO (a := a) hc hcb
  have hzero : Tendsto (fun n => psiFun n a b 1 c / ((n.factorial : ℝ) ^ 2 * b ^ n) -
      (1 - c / b)⁻¹ * Real.exp ((a - b - c) / b)) atTop (𝓝 0) :=
    hO.trans_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
  simpa using hzero.add_const ((1 - c / b)⁻¹ * Real.exp ((a - b - c) / b))

/-- Unified normalized asymptotic difference for $\psi_n(a, b, 2, c)$ for all $0 \le c < b$. -/
theorem psiFun_two_div_bn_sub_tendsto {a b c : ℝ} (hc : 0 ≤ c) (hcb : c < b) :
    Tendsto (fun n => psiFun n a b 2 c / ((n.factorial : ℝ) ^ 2 * b ^ n) -
        (1 - c / b)⁻¹ * Real.exp ((a - 2 * b - c) / b) *
          ((n : ℝ) + 1 + corComplexConst a b c))
      atTop (𝓝 0) := by
  have hb : 0 < b := lt_of_le_of_lt hc hcb
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · have h0 := (psiFun_two_asymptotic_zero_isLittleO (a := a) hb (r :=
      b / 2) (by positivity)).isBigO
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp h0
    have hO : (fun n => psiFun n a b 2 0 / ((n.factorial : ℝ) ^ 2 * b ^ n) -
        (1 - 0 / b)⁻¹ * Real.exp ((a - 2 * b - 0) / b) *
          ((n : ℝ) + 1 + corComplexConst a b 0)) =O[atTop] (fun n => (1 / 2 : ℝ) ^ n) := by
      refine Asymptotics.isBigO_iff.mpr ⟨C, hC.mono fun n hn => ?_⟩
      have hbn : (0 : ℝ) < b ^ n := pow_pos hb n
      have hconst : corComplexConst a b 0 = -(a - 2 * b) / b := by
        simp [corComplexConst]
      have hrew : psiFun n a b 2 0 / ((n.factorial : ℝ) ^ 2 * b ^ n) -
          (1 - 0 / b)⁻¹ * Real.exp ((a - 2 * b - 0) / b) *
            ((n : ℝ) + 1 + corComplexConst a b 0) =
          (psiFun n a b 2 0 / (n.factorial : ℝ) ^ 2 -
            b ^ n * Real.exp ((a - 2 * b) / b) * (((n : ℝ) + 1) - (a - 2 * b) / b)) / b ^ n := by
        rw [hconst]
        simp only [zero_div, sub_zero, inv_one, one_mul]
        field_simp [hbn.ne']
        ring
      rw [hrew, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hbn,
        abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n)]
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (pow_pos (by positivity : 0 < b / 2) n)] at hn
      calc _ ≤ C * (b / 2) ^ n / b ^ n := div_le_div_of_nonneg_right hn hbn.le
        _ = C * (1 / 2 : ℝ) ^ n := by
            rw [div_pow, div_pow, one_pow]
            field_simp [hbn.ne']
    exact hO.trans_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  · obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (psiFun_two_asymptotic_pos (a := a) hcpos hcb)
    have hO : (fun n => psiFun n a b 2 c / ((n.factorial : ℝ) ^ 2 * b ^ n) -
        (1 - c / b)⁻¹ * Real.exp ((a - 2 * b - c) / b) *
          ((n : ℝ) + 1 + corComplexConst a b c)) =O[atTop] (fun n => (c / b) ^ n) := by
      refine Asymptotics.isBigO_iff.mpr ⟨C, hC.mono fun n hn => ?_⟩
      have hbn : (0 : ℝ) < b ^ n := pow_pos hb n
      have hrew : psiFun n a b 2 c / ((n.factorial : ℝ) ^ 2 * b ^ n) -
          (1 - c / b)⁻¹ * Real.exp ((a - 2 * b - c) / b) *
            ((n : ℝ) + 1 + corComplexConst a b c) =
          (psiFun n a b 2 c / (n.factorial : ℝ) ^ 2 -
            b ^ n * (1 - c / b)⁻¹ * Real.exp ((a - 2 * b - c) / b) *
              ((n : ℝ) + 1 + corComplexConst a b c)) / b ^ n := by
        field_simp [hbn.ne']
      rw [hrew, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hbn,
        abs_of_pos (pow_pos (div_pos hcpos hb) n)]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hcpos n)] at hn
      calc _ ≤ C * c ^ n / b ^ n := div_le_div_of_nonneg_right hn hbn.le
        _ = C * (c / b) ^ n := by rw [div_pow, mul_div_assoc]
    exact hO.trans_tendsto
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hc hb.le) ((div_lt_one hb).mpr hcb))

/-! ### Section 4: Counterexamples to the Published Appendix I Lemma Statement -/

/-- Counterexample to the sign error $-c/(c - b)$ (instead of $-c/(b - c)$) in the $m = 2$
asymptotic expansion at $(a, b, c) = (0, 2, 1)$. -/
theorem appxI_lemma_sign_counterexample :
    ¬ ((fun n : ℕ =>
        psiFun n 0 2 2 1 / (n.factorial : ℝ) ^ 2 -
          (2 : ℝ) ^ n * (1 - 1 / 2)⁻¹ * Real.exp ((0 - 2 * 2 - 1) / 2) *
            (((n : ℝ) + 1) - (0 - 2 * 2 - 1) / 2 - (1 : ℝ) / (1 - 2))) =O[atTop]
      (fun n : ℕ => (1 : ℝ) ^ n)) := by
  intro hwrong
  have htrue := psiFun_two_asymptotic_pos (a := 0) (b := 2) (c := 1) (by norm_num) (by norm_num)
  have hdiff := htrue.sub hwrong
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hdiff
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N, hN⟩ := hC
  have hpos : (0 : ℝ) < 4 * Real.exp (-(5 / 2 : ℝ)) := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (|C| / (4 * Real.exp (-(5 / 2 : ℝ))))
  let n := max N k
  have hbound := hN n (le_max_left N k)
  have hsim : (psiFun n 0 2 2 1 / (n.factorial : ℝ) ^ 2 -
        (2 : ℝ) ^ n * (1 - 1 / 2)⁻¹ * Real.exp ((0 - 2 * 2 - 1) / 2) *
          ((n : ℝ) + 1 + corComplexConst 0 2 1)) -
      (psiFun n 0 2 2 1 / (n.factorial : ℝ) ^ 2 -
        (2 : ℝ) ^ n * (1 - 1 / 2)⁻¹ * Real.exp ((0 - 2 * 2 - 1) / 2) *
          (((n : ℝ) + 1) - (0 - 2 * 2 - 1) / 2 - (1 : ℝ) / (1 - 2))) =
      4 * Real.exp (-(5 / 2 : ℝ)) * (2 : ℝ) ^ n := by
    rw [corComplexConst_def]
    norm_num
    ring
  rw [hsim, Real.norm_eq_abs, Real.norm_eq_abs, one_pow, abs_one, mul_one,
    abs_of_pos (mul_pos hpos (pow_pos (by norm_num) n))] at hbound
  have h2n : (k : ℝ) < (2 : ℝ) ^ n := by
    have hkn : k ≤ n := le_max_right N k
    have hlt : n < 2 ^ n := Nat.lt_two_pow_self
    exact_mod_cast lt_of_le_of_lt hkn hlt
  have hC_lt : |C| < 4 * Real.exp (-(5 / 2 : ℝ)) * (2 : ℝ) ^ n := by
    have h1 : |C| < 4 * Real.exp (-(5 / 2 : ℝ)) * (k : ℝ) := (div_lt_iff₀' hpos).mp hk
    exact h1.trans (mul_lt_mul_of_pos_left h2n hpos)
  linarith [le_abs_self C]

/-- Counterexample to the $O(c^n)$ remainder claim at the boundary $c = 0$ for the $m = 1$
asymptotic expansion at $(a, b, c) = (0, 1, 0)$. -/
theorem appxI_lemma_zero_c_counterexample :
    ¬ ((fun n : ℕ =>
        psiFun n 0 1 1 0 / (n.factorial : ℝ) ^ 2 -
          (1 : ℝ) ^ n * (1 - 0 / 1)⁻¹ * Real.exp ((0 - 1 - 0) / 1)) =O[atTop]
      (fun n : ℕ => (0 : ℝ) ^ n)) := by
  intro hbigO
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hbigO
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N, hN⟩ := hC
  let M := max N 1
  have hM1 : 1 ≤ M := le_max_right N 1
  have h0M : psiFun M 0 1 1 0 / (M.factorial : ℝ) ^ 2 = Real.exp (-1) := by
    have hle := hN M (le_max_left N 1)
    rw [zero_pow (by omega : M ≠ 0), norm_zero, mul_zero, norm_le_zero_iff] at hle
    norm_num at hle
    linarith
  have h0M1 : psiFun (M + 1) 0 1 1 0 / ((M + 1).factorial : ℝ) ^ 2 = Real.exp (-1) := by
    have hle := hN (M + 1) (le_trans (le_max_left N 1) (Nat.le_succ M))
    rw [zero_pow (Nat.succ_ne_zero M), norm_zero, mul_zero, norm_le_zero_iff] at hle
    norm_num at hle
    linarith
  have hpart : ∀ n : ℕ, psiFun n 0 1 1 0 / (n.factorial : ℝ) ^ 2 = expPartial (-1) (n + 1) := by
    intro n
    have h := psiFun_one_decomp_zero (a := 0) (b := 1) one_pos n
    norm_num at h
    linarith
  have heq : expPartial (-1) (M + 2) = expPartial (-1) (M + 1) := by
    rw [← hpart (M + 1), ← hpart M, h0M1, h0M]
  rw [expPartial, Finset.sum_range_succ, ← expPartial] at heq
  have hterm : (-1 : ℝ) ^ (M + 1) / ((M + 1).factorial : ℝ) = 0 := by linarith
  have hne : (-1 : ℝ) ^ (M + 1) / ((M + 1).factorial : ℝ) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  exact hne hterm

/-! ### Section 5: Corollary 4 Ratio Asymptotics -/

/-- Ratio difference limit $\psi_n(a, b, 2, c) / \psi_n(a, b, 1, c) - (n + 1 + C) / e \to 0$
for all $0 \le c < b$. -/
theorem psiFun_ratio_sub_tendsto {a b c : ℝ} (hc : 0 ≤ c) (hcb : c < b) :
    Tendsto (fun n => psiFun n a b 2 c / psiFun n a b 1 c -
        ((n : ℝ) + 1 + corComplexConst a b c) / Real.exp 1)
      atTop (𝓝 0) := by
  have hb : 0 < b := lt_of_le_of_lt hc hcb
  set L₁ := (1 - c / b)⁻¹ * Real.exp ((a - b - c) / b)
  set L₂ := (1 - c / b)⁻¹ * Real.exp ((a - 2 * b - c) / b)
  set K := corComplexConst a b c
  have hL₁_pos : 0 < L₁ := by
    have hinv : 0 < (1 - c / b)⁻¹ := by
      have : 0 < 1 - c / b := by
        rw [sub_pos, div_lt_one hb]
        exact hcb
      exact inv_pos.mpr this
    exact mul_pos hinv (Real.exp_pos _)
  have hL₂_eq : L₂ / L₁ = (Real.exp 1)⁻¹ := by
    dsimp only [L₁, L₂]
    have hinv_ne : (1 - c / b)⁻¹ ≠ 0 := by
      have : 0 < 1 - c / b := by rw [sub_pos, div_lt_one hb]; exact hcb
      exact (inv_pos.mpr this).ne'
    rw [mul_div_mul_left _ _ hinv_ne, ← Real.exp_sub, ← Real.exp_neg]
    congr 1
    field_simp [hb.ne']
    ring
  let A₁ : ℕ → ℝ := fun n => psiFun n a b 1 c / ((n.factorial : ℝ) ^ 2 * b ^ n)
  let A₂ : ℕ → ℝ := fun n => psiFun n a b 2 c / ((n.factorial : ℝ) ^ 2 * b ^ n)
  have hA₁ : Tendsto A₁ atTop (𝓝 L₁) := psiFun_one_div_bn_tendsto hc hcb
  have hA₂ : Tendsto (fun n : ℕ => A₂ n - L₂ * ((n : ℝ) + 1 + K)) atTop (𝓝 0) :=
    psiFun_two_div_bn_sub_tendsto hc hcb
  obtain ⟨q, hq0, hq1, hO₁⟩ := psiFun_one_div_bn_sub_isBigO (a := a) hc hcb
  have hlin_err : Tendsto (fun n : ℕ => ((n : ℝ) + 1 + K) * (L₁ - A₁ n)) atTop (𝓝 0) := by
    have hneg : (fun n : ℕ => L₁ - A₁ n) =O[atTop] (fun n : ℕ => q ^ n) := by
      simpa [A₁, L₁] using hO₁.neg_left
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (L₁ - A₁ n)) atTop (𝓝 0) := by
      have hmul : (fun n : ℕ => (n : ℝ) * (L₁ - A₁ n)) =O[atTop] (fun n : ℕ => (n : ℝ) * q ^ n) :=
        (Asymptotics.isBigO_refl (fun n : ℕ => (n : ℝ)) atTop).mul hneg
      exact hmul.trans_tendsto (tendsto_nat_mul_pow_zero hq0 hq1)
    have h2 : Tendsto (fun n : ℕ => (1 + K) * (L₁ - A₁ n)) atTop (𝓝 0) := by
      simpa using (hneg.trans_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)).const_mul
        (1 + K)
    simpa [add_mul, add_assoc] using h1.add h2
  have hterm1 : Tendsto (fun n : ℕ => (A₂ n - L₂ * ((n : ℝ) + 1 + K)) / A₁ n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, zero_mul] using hA₂.mul (hA₁.inv₀ hL₁_pos.ne')
  have hterm2 : Tendsto (fun n : ℕ => L₂ * (((n : ℝ) + 1 + K) * (L₁ - A₁ n)) / (A₁ n * L₁))
      atTop (𝓝 0) := by
    have hnum : Tendsto (fun n : ℕ => L₂ * (((n : ℝ) + 1 + K) * (L₁ - A₁ n))) atTop (𝓝 0) := by
      simpa using hlin_err.const_mul L₂
    have hden : Tendsto (fun n : ℕ => A₁ n * L₁) atTop (𝓝 (L₁ * L₁)) :=
      hA₁.mul tendsto_const_nhds
    simpa only [div_eq_mul_inv, zero_mul] using
      hnum.mul (hden.inv₀ (mul_pos hL₁_pos hL₁_pos).ne')
  have hcomb := hterm1.add hterm2
  rw [add_zero] at hcomb
  have hA₁_pos : ∀ᶠ n in atTop, 0 < A₁ n := hA₁.eventually (Ioi_mem_nhds hL₁_pos)
  refine hcomb.congr' (hA₁_pos.mono fun n hAn => ?_)
  have hfac_bn : (0 : ℝ) < (n.factorial : ℝ) ^ 2 * b ^ n := by positivity
  have hratio : psiFun n a b 2 c / psiFun n a b 1 c = A₂ n / A₁ n := by
    dsimp only [A₁, A₂]
    exact (div_div_div_cancel_right₀ hfac_bn.ne' _ _).symm
  dsimp only
  rw [hratio, div_eq_mul_inv ((n : ℝ) + 1 + K) (Real.exp 1), ← hL₂_eq]
  field_simp [hAn.ne', hL₁_pos.ne']
  ring

/-- Square-root ratio equivalence
$\sqrt{\psi_n(a, b, 2, c) / \psi_n(a, b, 1, c)} \sim \sqrt{(n + 1 + C) / e}$
for all $0 \le c < b$. -/
theorem psiFun_sqrt_ratio_isEquivalent {a b c : ℝ} (hc : 0 ≤ c) (hcb : c < b) :
    Asymptotics.IsEquivalent atTop
      (fun n => Real.sqrt (psiFun n a b 2 c / psiFun n a b 1 c))
      (fun n => Real.sqrt (((n : ℝ) + 1 + corComplexConst a b c) / Real.exp 1)) := by
  refine sqrt_isEquivalent_of_sub_tendsto_zero (psiFun_ratio_sub_tendsto hc hcb) ?_
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) + (1 + corComplexConst a b c)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + (1 + corComplexConst a b c)) / Real.exp 1)
      atTop atTop := by
    simpa [div_eq_mul_inv] using h1.atTop_mul_const (inv_pos.mpr (Real.exp_pos 1))
  exact h2.congr fun n => by ring

/-- For the standard complex Gaussian distribution ($\mu_{2,2} = 2$, $\mu_{1,1}^2 = 1$,
$|\mu_{2,0}|^2 = 0$), the asymptotic shift constant vanishes. -/
theorem corComplexConst_stdComplexGaussian : corComplexConst 2 1 0 = 0 := by
  rw [corComplexConst_def]
  norm_num

/-- Standard complex Gaussian specialization:
$\sqrt{\psi_n(2, 1, 2, 0) / \psi_n(2, 1, 1, 0)} \sim \sqrt{(n + 1) / e}$. -/
theorem psiFun_sqrt_ratio_stdComplexGaussian :
    Asymptotics.IsEquivalent atTop
      (fun n => Real.sqrt (psiFun n 2 1 2 0 / psiFun n 2 1 1 0))
      (fun n => Real.sqrt (((n : ℝ) + 1) / Real.exp 1)) := by
  simpa [corComplexConst_stdComplexGaussian] using
    psiFun_sqrt_ratio_isEquivalent (a := 2) (b := 1) (c := 0) le_rfl one_pos

/-! ### Section 6: Appendix J Asymptotics (Constant-Argument Case) -/

/-- Exact decomposition of $\Psi_n(a, b, 3) / ((n!)^2 b^n)$ around its asymptotic expansion. -/
private lemma PsiFun_three_div_bn_decomp {a b : ℝ} (hb : 0 < b) (m : ℕ) :
    let n := m + 2
    let x := (a - 3 * b) / b
    PsiFun n a b 3 / ((n.factorial : ℝ) ^ 2 * b ^ n) -
        Real.exp x * (((n : ℝ) + 2) * ((n : ℝ) + 1) / 2 -
          (a - 3 * b) * ((n : ℝ) + 1) / b + (a - 3 * b) ^ 2 / (2 * b ^ 2)) =
      (((n : ℝ) + 2) * ((n : ℝ) + 1) / 2) * (expPartial x (n + 1) - Real.exp x) -
        ((n : ℝ) + 1) * x * (expPartial x n - Real.exp x) +
        (x ^ 2 / 2) * (expPartial x (m + 1) - Real.exp x) := by
  intro n x
  have hbn : (0 : ℝ) < b ^ n := pow_pos hb n
  have hdiv : PsiFun n a b 3 / ((n.factorial : ℝ) ^ 2 * b ^ n) =
      (PsiFun n a b 3 / (n.factorial : ℝ) ^ 2) / b ^ n := by
    rw [div_div]
  rw [hdiv, PsiFun_div_sq_factorial]
  have hsum : (∑ j ∈ Finset.range (n + 1),
      ((a - 3 * b) ^ j / (j.factorial : ℝ)) * (b ^ (n - j) * genChoose 3 (n - j))) / b ^ n =
      (((n : ℝ) + 2) * ((n : ℝ) + 1) / 2) * expPartial x (n + 1) -
        ((n : ℝ) + 1) * ∑ j ∈ Finset.range (n + 1), (j : ℝ) * (x ^ j / (j.factorial : ℝ)) +
        ∑ j ∈ Finset.range (n + 1),
          (j : ℝ) * ((j : ℝ) - 1) / 2 * (x ^ j / (j.factorial : ℝ)) := by
    rw [Finset.sum_div]
    simp only [expPartial, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcast : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub hjn
    have hbn_eq : b ^ n = b ^ (n - j) * b ^ j := by rw [← pow_add, Nat.sub_add_cancel hjn]
    have hbj : b ^ j ≠ 0 := (pow_pos hb j).ne'
    rw [genChoose_three_left, hcast]
    dsimp only [x]
    rw [div_pow, hbn_eq]
    field_simp [hbj, (pow_pos hb (n - j)).ne']
    ring
  rw [hsum, sum_j_mul_pow_div_factorial x (m + 1),
    sum_j_mul_sub_one_div_two_mul_pow_div_factorial x m]
  dsimp only [x]
  field_simp [hb.ne']
  ring

/-- Normalized asymptotic expansion for $\Psi_n(a, b, 2) / ((n!)^2 b^n)$ when $0 < b$. -/
theorem PsiFun_two_div_bn_sub_tendsto {a b : ℝ} (hb : 0 < b) :
    Tendsto (fun n => PsiFun n a b 2 / ((n.factorial : ℝ) ^ 2 * b ^ n) -
        Real.exp ((a - 2 * b) / b) * (((n : ℝ) + 1) - (a - 2 * b) / b))
      atTop (𝓝 0) := by
  have h := psiFun_two_div_bn_sub_tendsto (a := a) (b := b) (c := 0) le_rfl hb
  refine h.congr fun n => ?_
  rw [PsiFun_eq_psiFun_zero, corComplexConst_def]
  simp only [zero_div, sub_zero, inv_one, one_mul]
  ring

/-- Normalized asymptotic expansion for $\Psi_n(a, b, 3) / ((n!)^2 b^n)$ when $0 < b$. -/
theorem PsiFun_three_div_bn_sub_tendsto {a b : ℝ} (hb : 0 < b) :
    Tendsto (fun n => PsiFun n a b 3 / ((n.factorial : ℝ) ^ 2 * b ^ n) -
        Real.exp ((a - 3 * b) / b) *
          (((n : ℝ) + 2) * ((n : ℝ) + 1) / 2 -
            (a - 3 * b) * ((n : ℝ) + 1) / b + (a - 3 * b) ^ 2 / (2 * b ^ 2)))
      atTop (𝓝 0) := by
  set x := (a - 3 * b) / b
  have h1 : Tendsto (fun m : ℕ =>
      ((((m + 2 : ℕ) : ℝ) + 2) * (((m + 2 : ℕ) : ℝ) + 1) / 2) *
        (expPartial x (m + 3) - Real.exp x)) atTop (𝓝 0) := by
    have hbd : ∀ m : ℕ,
        |((((m + 2 : ℕ) : ℝ) + 2) * (((m + 2 : ℕ) : ℝ) + 1) / 2) *
          (expPartial x (m + 3) - Real.exp x)| ≤
        ((|x| * Real.exp |x|) / 2) *
          ((((m + 2 : ℕ) : ℝ) * (|x| ^ (m + 2) / ((m + 2).factorial : ℝ))) +
            2 * (|x| ^ (m + 2) / ((m + 2).factorial : ℝ))) := by
      intro m
      rw [show ((((m + 2 : ℕ) : ℝ) + 2) * (((m + 2 : ℕ) : ℝ) + 1) / 2) *
            (expPartial x (m + 3) - Real.exp x) =
          ((((m + 2 : ℕ) : ℝ) + 2) / 2) *
            ((((m + 2 : ℕ) : ℝ) + 1) * (expPartial x (m + 2 + 1) - Real.exp x)) by ring]
      rw [abs_mul, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (((m + 2 : ℕ) : ℝ) + 2) / 2),
        abs_of_pos (by positivity : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) + 1)]
      calc ((((m + 2 : ℕ) : ℝ) + 2) / 2) *
            ((((m + 2 : ℕ) : ℝ) + 1) * |expPartial x (m + 2 + 1) - Real.exp x|)
          ≤ ((((m + 2 : ℕ) : ℝ) + 2) / 2) *
              (|x| * Real.exp |x| * (|x| ^ (m + 2) / ((m + 2).factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_abs_expPartial_succ_sub_exp_le x (m + 2)) (by positivity)
        _ = _ := by ring
    have hlim1 : Tendsto (fun m : ℕ =>
        ((m + 2 : ℕ) : ℝ) * (|x| ^ (m + 2) / ((m + 2).factorial : ℝ))) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 2).mpr (tendsto_nat_mul_pow_div_factorial_zero |x|)
    have hlim2 : Tendsto (fun m : ℕ =>
        2 * (|x| ^ (m + 2) / ((m + 2).factorial : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_add_atTop_iff_nat 2).mpr
        (FloorSemiring.tendsto_pow_div_factorial_atTop |x|)).const_mul 2
    have hlim : Tendsto (fun m : ℕ =>
        ((|x| * Real.exp |x|) / 2) *
          ((((m + 2 : ℕ) : ℝ) * (|x| ^ (m + 2) / ((m + 2).factorial : ℝ))) +
            2 * (|x| ^ (m + 2) / ((m + 2).factorial : ℝ)))) atTop (𝓝 0) := by
      simpa using (hlim1.add hlim2).const_mul ((|x| * Real.exp |x|) / 2)
    exact squeeze_zero_norm (fun m => by rw [Real.norm_eq_abs]; exact hbd m) hlim
  have h2 : Tendsto (fun m : ℕ =>
      (((m + 2 : ℕ) : ℝ) + 1) * x * (expPartial x (m + 2) - Real.exp x)) atTop (𝓝 0) := by
    have hbd : ∀ m : ℕ,
        |(((m + 2 : ℕ) : ℝ) + 1) * x * (expPartial x (m + 2) - Real.exp x)| ≤
        (|x| * Real.exp |x|) *
          ((((m + 2 : ℕ) : ℝ) * (|x| ^ (m + 2) / ((m + 2).factorial : ℝ))) +
            |x| ^ (m + 2) / ((m + 2).factorial : ℝ)) := by
      intro m
      rw [abs_mul, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) + 1)]
      calc (((m + 2 : ℕ) : ℝ) + 1) * |x| * |expPartial x (m + 2) - Real.exp x|
          ≤ (((m + 2 : ℕ) : ℝ) + 1) * |x| *
              (|x| ^ (m + 2) / ((m + 2).factorial : ℝ) * Real.exp |x|) :=
            mul_le_mul_of_nonneg_left (abs_expPartial_sub_exp_le x (m + 2)) (by positivity)
        _ = _ := by ring
    have hlim1 : Tendsto (fun m : ℕ =>
        ((m + 2 : ℕ) : ℝ) * (|x| ^ (m + 2) / ((m + 2).factorial : ℝ))) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 2).mpr (tendsto_nat_mul_pow_div_factorial_zero |x|)
    have hlim2 : Tendsto (fun m : ℕ =>
        |x| ^ (m + 2) / ((m + 2).factorial : ℝ)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 2).mpr (FloorSemiring.tendsto_pow_div_factorial_atTop |x|)
    have hlim : Tendsto (fun m : ℕ =>
        (|x| * Real.exp |x|) *
          ((((m + 2 : ℕ) : ℝ) * (|x| ^ (m + 2) / ((m + 2).factorial : ℝ))) +
            |x| ^ (m + 2) / ((m + 2).factorial : ℝ))) atTop (𝓝 0) := by
      simpa using (hlim1.add hlim2).const_mul (|x| * Real.exp |x|)
    exact squeeze_zero_norm (fun m => by rw [Real.norm_eq_abs]; exact hbd m) hlim
  have h3 : Tendsto (fun m : ℕ =>
      (x ^ 2 / 2) * (expPartial x (m + 1) - Real.exp x)) atTop (𝓝 0) := by
    have hbd : ∀ m : ℕ,
        |(x ^ 2 / 2) * (expPartial x (m + 1) - Real.exp x)| ≤
        (x ^ 2 / 2 * Real.exp |x|) * (|x| ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
      intro m
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 2 / 2)]
      calc (x ^ 2 / 2) * |expPartial x (m + 1) - Real.exp x|
          ≤ (x ^ 2 / 2) * (|x| ^ (m + 1) / ((m + 1).factorial : ℝ) * Real.exp |x|) :=
            mul_le_mul_of_nonneg_left (abs_expPartial_sub_exp_le x (m + 1)) (by positivity)
        _ = _ := by ring
    have hlim : Tendsto (fun m : ℕ =>
        (x ^ 2 / 2 * Real.exp |x|) * (|x| ^ (m + 1) / ((m + 1).factorial : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_add_atTop_iff_nat 1).mpr
        (FloorSemiring.tendsto_pow_div_factorial_atTop |x|)).const_mul (x ^ 2 / 2 * Real.exp |x|)
    exact squeeze_zero_norm (fun m => by rw [Real.norm_eq_abs]; exact hbd m) hlim
  rw [← tendsto_add_atTop_iff_nat 2]
  have hcomb := (h1.sub h2).add h3
  simp only [sub_zero, add_zero] at hcomb
  exact hcomb.congr fun m => (PsiFun_three_div_bn_decomp hb m).symm

/-- Ratio difference limit for $\Psi_n(a, b, 3) / \Psi_n(a, b, 2)$ against its rational
asymptotic approximation when $0 < b$. -/
theorem PsiFun_three_two_ratio_sub_tendsto {a b : ℝ} (hb : 0 < b) :
    Tendsto (fun n => PsiFun n a b 3 / PsiFun n a b 2 -
        (1 / Real.exp 1) *
          ((((n : ℝ) + 2) * ((n : ℝ) + 1) / 2 -
              (a - 3 * b) * ((n : ℝ) + 1) / b + (a - 3 * b) ^ 2 / (2 * b ^ 2)) /
            (((n : ℝ) + 1) - (a - 2 * b) / b)))
      atTop (𝓝 0) := by
  set x₂ := (a - 2 * b) / b
  set x₃ := (a - 3 * b) / b
  set e₂ := Real.exp x₂
  set e₃ := Real.exp x₃
  let P₂ : ℕ → ℝ := fun n => ((n : ℝ) + 1) - x₂
  let P₃ : ℕ → ℝ := fun n =>
    ((n : ℝ) + 2) * ((n : ℝ) + 1) / 2 - (a - 3 * b) * ((n : ℝ) + 1) / b +
      (a - 3 * b) ^ 2 / (2 * b ^ 2)
  let B₂ : ℕ → ℝ := fun n => PsiFun n a b 2 / ((n.factorial : ℝ) ^ 2 * b ^ n)
  let B₃ : ℕ → ℝ := fun n => PsiFun n a b 3 / ((n.factorial : ℝ) ^ 2 * b ^ n)
  let δ₂ : ℕ → ℝ := fun n => B₂ n - e₂ * P₂ n
  let δ₃ : ℕ → ℝ := fun n => B₃ n - e₃ * P₃ n
  have hδ₂ : Tendsto δ₂ atTop (𝓝 0) := PsiFun_two_div_bn_sub_tendsto hb
  have hδ₃ : Tendsto δ₃ atTop (𝓝 0) := PsiFun_three_div_bn_sub_tendsto hb
  have he₂_pos : 0 < e₂ := Real.exp_pos _
  have hinv_n : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hP₂_div : Tendsto (fun n : ℕ => P₂ n / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ => 1 - x₂ * ((n : ℝ) + 1)⁻¹) atTop (𝓝 (1 - x₂ * 0)) :=
      tendsto_const_nhds.sub (hinv_n.const_mul x₂)
    rw [mul_zero, sub_zero] at h
    refine h.congr fun n => ?_
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp only [P₂]
    field_simp [hn.ne']
  have hB₂_div : Tendsto (fun n : ℕ => B₂ n / ((n : ℝ) + 1)) atTop (𝓝 e₂) := by
    have hδ₂_div : Tendsto (fun n : ℕ => δ₂ n / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hδ₂.mul hinv_n
    have h := (hP₂_div.const_mul e₂).add hδ₂_div
    rw [mul_one, add_zero] at h
    refine h.congr fun n => ?_
    dsimp only [δ₂]
    ring
  have hP₃_div : Tendsto (fun n : ℕ => P₃ n / ((n : ℝ) + 1) ^ 2) atTop (𝓝 (1 / 2)) := by
    have h : Tendsto (fun n : ℕ =>
        (1 + ((n : ℝ) + 1)⁻¹) / 2 - x₃ * ((n : ℝ) + 1)⁻¹ +
          (a - 3 * b) ^ 2 / (2 * b ^ 2) * (((n : ℝ) + 1)⁻¹) ^ 2)
        atTop (𝓝 ((1 + 0) / 2 - x₃ * 0 + (a - 3 * b) ^ 2 / (2 * b ^ 2) * 0 ^ 2)) :=
      (((tendsto_const_nhds.add hinv_n).div_const 2).sub (hinv_n.const_mul x₃)).add
        ((hinv_n.pow 2).const_mul _)
    norm_num at h
    refine h.congr fun n => ?_
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp only [P₃, x₃]
    field_simp [hn.ne', hb.ne']
    ring
  have hP₂_atTop : Tendsto P₂ atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
  have hB₂_atTop : Tendsto B₂ atTop atTop := by
    have h : Tendsto (fun n => e₂ * P₂ n + δ₂ n) atTop atTop :=
      (Tendsto.const_mul_atTop he₂_pos hP₂_atTop).atTop_add hδ₂
    exact h.congr fun n => by dsimp only [δ₂]; ring
  have hterm1 : Tendsto (fun n => δ₃ n / B₂ n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hδ₃.mul (tendsto_inv_atTop_zero.comp hB₂_atTop)
  have hquot : Tendsto (fun n => P₃ n / (B₂ n * P₂ n)) atTop (𝓝 ((1 / 2) / (e₂ * 1))) := by
    have h := hP₃_div.div (hB₂_div.mul hP₂_div) (mul_ne_zero he₂_pos.ne' one_ne_zero)
    refine h.congr fun n => ?_
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp only [Pi.div_apply]
    field_simp [hn.ne']
  have hterm2 : Tendsto (fun n => (1 / Real.exp 1) * (P₃ n / (B₂ n * P₂ n)) * δ₂ n)
      atTop (𝓝 0) := by
    have h := (hquot.const_mul (1 / Real.exp 1)).mul hδ₂
    simpa using h
  have hcomb := hterm1.sub hterm2
  rw [sub_zero] at hcomb
  have hP₂_pos : ∀ᶠ n in atTop, 0 < P₂ n := hP₂_atTop.eventually_gt_atTop 0
  have hB₂_pos : ∀ᶠ n in atTop, 0 < B₂ n := hB₂_atTop.eventually_gt_atTop 0
  have heratio : e₃ / e₂ = 1 / Real.exp 1 := by
    dsimp only [e₂, e₃, x₂, x₃]
    rw [← Real.exp_sub, one_div, ← Real.exp_neg]
    congr 1
    field_simp [hb.ne']
    ring
  refine hcomb.congr' ?_
  filter_upwards [hP₂_pos, hB₂_pos] with n hPn hBn
  have hfac_bn : (0 : ℝ) < (n.factorial : ℝ) ^ 2 * b ^ n := by positivity
  have hratio : PsiFun n a b 3 / PsiFun n a b 2 = B₃ n / B₂ n := by
    dsimp only [B₂, B₃]
    exact (div_div_div_cancel_right₀ hfac_bn.ne' _ _).symm
  rw [hratio, ← heratio]
  change δ₃ n / B₂ n - (e₃ / e₂) * (P₃ n / (B₂ n * P₂ n)) * δ₂ n =
    B₃ n / B₂ n - (e₃ / e₂) * (P₃ n / P₂ n)
  dsimp only [δ₂, δ₃]
  field_simp [hBn.ne', hPn.ne', he₂_pos.ne']
  ring

/-- Square-root ratio equivalence for $\sqrt{\Psi_n(a, b, 3) / \Psi_n(a, b, 2)}$ in the
constant-argument regime $\mu_{1,1} = |\mu_{2,0}| > 0$. -/
theorem PsiFun_three_two_sqrt_ratio_isEquivalent {a b : ℝ} (hb : 0 < b) :
    Asymptotics.IsEquivalent atTop
      (fun n => Real.sqrt (PsiFun n a b 3 / PsiFun n a b 2))
      (fun n => Real.sqrt ((1 / Real.exp 1) *
        ((((n : ℝ) + 2) * ((n : ℝ) + 1) / 2 -
            (a - 3 * b) * ((n : ℝ) + 1) / b + (a - 3 * b) ^ 2 / (2 * b ^ 2)) /
          (((n : ℝ) + 1) - (a - 2 * b) / b)))) := by
  refine sqrt_isEquivalent_of_sub_tendsto_zero (PsiFun_three_two_ratio_sub_tendsto hb) ?_
  set x₂ := (a - 2 * b) / b
  set x₃ := (a - 3 * b) / b
  let P₂ : ℕ → ℝ := fun n => ((n : ℝ) + 1) - x₂
  let P₃ : ℕ → ℝ := fun n =>
    ((n : ℝ) + 2) * ((n : ℝ) + 1) / 2 - (a - 3 * b) * ((n : ℝ) + 1) / b +
      (a - 3 * b) ^ 2 / (2 * b ^ 2)
  have hinv_n : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hP₂_div : Tendsto (fun n : ℕ => P₂ n / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ => 1 - x₂ * ((n : ℝ) + 1)⁻¹) atTop (𝓝 (1 - x₂ * 0)) :=
      tendsto_const_nhds.sub (hinv_n.const_mul x₂)
    rw [mul_zero, sub_zero] at h
    refine h.congr fun n => ?_
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp only [P₂]
    field_simp [hn.ne']
  have hP₃_div : Tendsto (fun n : ℕ => P₃ n / ((n : ℝ) + 1) ^ 2) atTop (𝓝 (1 / 2)) := by
    have h : Tendsto (fun n : ℕ =>
        (1 + ((n : ℝ) + 1)⁻¹) / 2 - x₃ * ((n : ℝ) + 1)⁻¹ +
          (a - 3 * b) ^ 2 / (2 * b ^ 2) * (((n : ℝ) + 1)⁻¹) ^ 2)
        atTop (𝓝 ((1 + 0) / 2 - x₃ * 0 + (a - 3 * b) ^ 2 / (2 * b ^ 2) * 0 ^ 2)) :=
      (((tendsto_const_nhds.add hinv_n).div_const 2).sub (hinv_n.const_mul x₃)).add
        ((hinv_n.pow 2).const_mul _)
    norm_num at h
    refine h.congr fun n => ?_
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp only [P₃, x₃]
    field_simp [hn.ne', hb.ne']
    ring
  have hcoef : Tendsto (fun n : ℕ => (1 / Real.exp 1) * ((P₃ n / ((n : ℝ) + 1) ^ 2) /
      (P₂ n / ((n : ℝ) + 1)))) atTop (𝓝 ((1 / Real.exp 1) * ((1 / 2) / 1))) :=
    (hP₃_div.div hP₂_div one_ne_zero).const_mul (1 / Real.exp 1)
  have hcpos : (0 : ℝ) < (1 / Real.exp 1) * ((1 / 2) / 1) := by positivity
  have hn1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hprod : Tendsto (fun n : ℕ =>
      (1 / Real.exp 1) * ((P₃ n / ((n : ℝ) + 1) ^ 2) / (P₂ n / ((n : ℝ) + 1))) *
        ((n : ℝ) + 1)) atTop atTop :=
    hcoef.pos_mul_atTop hcpos hn1
  refine hprod.congr fun n => ?_
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  dsimp only [P₂, P₃]
  field_simp [hn.ne']

end

end Papers.arxiv_2601_18232
