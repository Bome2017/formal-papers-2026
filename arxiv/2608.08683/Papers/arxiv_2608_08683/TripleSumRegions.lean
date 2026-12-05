module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chu-hee Cho, Jin Bong Lee, Chan Woo Yang,
   "Sharp $L^2$ Estimates for $(2+1)$-dimensional oscillatory integral operators with
   homogeneous binomial phases", arXiv:2608.08683, https://arxiv.org/abs/2608.08683. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2608_08683.Defs

import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Geometric Summation Principles and Triple Sum Estimates in Regions I and III

This module develops the discrete dyadic geometric-sum estimates over $\mathbb{Z}$ and proves the
upper bounds for Region I ($A_{\ell,m,n} \le B_{\ell,m,n}, C_{\ell,m,n}$) and Region III
($C_{\ell,m,n} \le A_{\ell,m,n}, B_{\ell,m,n}$) of the dyadic triple sum $S(\lambda)$ from
Section 5 of Cho--Lee--Yang (`arXiv:2608.08683`).

## Main declarations

* `Papers.arxiv_2608_08683.sum_two_zpow_Icc_pos`, `sum_two_zpow_Icc_neg`,
  `sum_two_zpow_Icc_zero`, `tsum_two_zpow_Iic_pos`, `tsum_two_zpow_Ici_neg`: finite and infinite
  dyadic geometric-sum principles on $\mathbb{Z}$.
* `Papers.arxiv_2608_08683.one_le_logb_two`, `two_rpow_neg_mul_logb`,
  `logb_two_le_inv_log_two_mul_log`, `one_le_const_mul_log_pow`: base-$2$ logarithm identities.
* `Papers.arxiv_2608_08683.sum_linear_two_zpow_Icc`, `borderlineAExp`, `theta_geom_sum_bound`:
  linear-times-geometric finite sum estimate ($k_P = 1$) and shared $\theta$-geometric sum bound.
* `Papers.arxiv_2608_08683.regionASet`, `regionBSet`, `regionCSet`, `sumRegionA`, `sumRegionB`,
  `sumRegionC`, `sumRegionA_bound`, `sumRegionC_bound`: region partition of $\mathbb{Z}_{\le 0}^3$
  and sharp upper bounds in Regions I and III.

## Source correspondence

* `L2-estimate.tex`:
  * Section 5 geometric-sum principles (lines 1159--1183): `sum_two_zpow_Icc_pos`,
    `sum_two_zpow_Icc_neg`, `sum_two_zpow_Icc_zero`, `tsum_two_zpow_Iic_pos`,
    `tsum_two_zpow_Ici_neg`.
  * Section 5.1, `\label{eq:SA1_bound}`--`\label{eq:SA_final_rig}` (lines 1185--1315):
    `sumRegionA_bound`.
  * Section 5.2.2 & Section 5.3, `\label{eq:BA-sum-kgt}`, `\label{eq:SB_kgt2kP}`,
    `\label{eq:SC_geomsum}`, `\label{eq:SC_final_rig}` (lines 1420--1774):
    `sum_linear_two_zpow_Icc`, `theta_geom_sum_bound`, `sumRegionC_bound`.
-/

public section

noncomputable section

open Set Finset

namespace Papers.arxiv_2608_08683

/-! ### Finite and Infinite Dyadic Geometric Sums on $\mathbb{Z}$ -/

private lemma geom_sum_range_le_inv {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, q ^ i ≤ 1 / (1 - q) := by
  have hsub : 0 < 1 - q := sub_pos.mpr hq1
  rw [le_div_iff₀ hsub]
  have hid : (∑ i ∈ Finset.range n, q ^ i) * (1 - q) = 1 - q ^ n := by
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
  rw [hid]
  linarith [pow_nonneg hq0 n]

private lemma linear_geom_sum_range_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * q ^ i ≤ 1 / (1 - q) ^ 2 := by
  have hsub : 0 < 1 - q := sub_pos.mpr hq1
  have hid : (1 - q) * ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * q ^ i =
      (∑ i ∈ Finset.range n, q ^ i) - (n : ℝ) * q ^ n := by
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have hle1 : (1 - q) * ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * q ^ i ≤ 1 / (1 - q) := by
    have hnn : 0 ≤ (n : ℝ) * q ^ n := mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hq0 n)
    linarith [geom_sum_range_le_inv hq0 hq1 n]
  rw [le_div_iff₀ (sq_pos_of_pos hsub), sq, ← mul_assoc, mul_comm _ (1 - q)]
  linarith [(le_div_iff₀ hsub).mp hle1]

private lemma sum_Icc_int_eq_range_add {f : ℤ → ℝ} {a b : ℤ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc a b, f j = ∑ i ∈ Finset.range ((b - a).toNat + 1), f (a + (i : ℤ)) := by
  symm
  refine Finset.sum_bij (fun i _ ↦ a + (i : ℤ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
  · intro _ _ _ _ h; omega
  · intro j hj; rw [Finset.mem_Icc] at hj
    exact ⟨(j - a).toNat, Finset.mem_range.mpr (by omega), by omega⟩

private lemma sum_Icc_int_eq_range_sub {f : ℤ → ℝ} {a b : ℤ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc a b, f j = ∑ i ∈ Finset.range ((b - a).toNat + 1), f (b - (i : ℤ)) := by
  symm
  refine Finset.sum_bij (fun i _ ↦ b - (i : ℤ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
  · intro _ _ _ _ h; omega
  · intro j hj; rw [Finset.mem_Icc] at hj
    exact ⟨(b - j).toNat, Finset.mem_range.mpr (by omega), by omega⟩

/-- Finite dyadic geometric sum with positive exponent $\alpha > 0$, dominated by its upper
endpoint $b$. -/
theorem sum_two_zpow_Icc_pos {α : ℝ} (hα : 0 < α) (a b : ℤ) :
    ∑ j ∈ Finset.Icc a b, (2 : ℝ) ^ (α * (j : ℝ)) ≤
      ((2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1)) * (2 : ℝ) ^ (α * (b : ℝ)) := by
  have h2α : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have hsub : 0 < (2 : ℝ) ^ α - 1 := sub_pos.mpr h2α
  by_cases hab : a ≤ b
  · rw [sum_Icc_int_eq_range_sub hab]
    have hq0 : 0 ≤ (2 : ℝ) ^ (-α) := by positivity
    have hq1 : (2 : ℝ) ^ (-α) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hα)
    have hterm : ∀ i : ℕ, (2 : ℝ) ^ (α * ((b - (i : ℤ) : ℤ) : ℝ)) =
        (2 : ℝ) ^ (α * (b : ℝ)) * ((2 : ℝ) ^ (-α)) ^ i := fun i ↦ by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)) i, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1; push_cast; ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hconst : 1 / (1 - (2 : ℝ) ^ (-α)) = (2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1) := by
      have hmul : (2 : ℝ) ^ α * (2 : ℝ) ^ (-α) = 1 := by
        rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
      rw [div_eq_div_iff (sub_pos.mpr hq1).ne' hsub.ne']; linarith
    calc
      _ ≤ (2 : ℝ) ^ (α * (b : ℝ)) * (1 / (1 - (2 : ℝ) ^ (-α))) :=
          mul_le_mul_of_nonneg_left (geom_sum_range_le_inv hq0 hq1 _) (by positivity)
      _ = ((2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1)) * (2 : ℝ) ^ (α * (b : ℝ)) := by rw [hconst, mul_comm]
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty]; positivity

/-- Finite dyadic geometric sum with negative exponent $\alpha < 0$, dominated by its lower
endpoint $a$. -/
theorem sum_two_zpow_Icc_neg {α : ℝ} (hα : α < 0) (a b : ℤ) :
    ∑ j ∈ Finset.Icc a b, (2 : ℝ) ^ (α * (j : ℝ)) ≤
      (1 / (1 - (2 : ℝ) ^ α)) * (2 : ℝ) ^ (α * (a : ℝ)) := by
  have hq0 : 0 ≤ (2 : ℝ) ^ α := by positivity
  have hq1 : (2 : ℝ) ^ α < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hα
  have hsub : 0 < 1 - (2 : ℝ) ^ α := sub_pos.mpr hq1
  by_cases hab : a ≤ b
  · rw [sum_Icc_int_eq_range_add hab]
    have hterm : ∀ i : ℕ, (2 : ℝ) ^ (α * ((a + (i : ℤ) : ℤ) : ℝ)) =
        (2 : ℝ) ^ (α * (a : ℝ)) * ((2 : ℝ) ^ α) ^ i := fun i ↦ by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ α) i, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1; push_cast; ring
    simp_rw [hterm, ← Finset.mul_sum]
    calc
      _ ≤ (2 : ℝ) ^ (α * (a : ℝ)) * (1 / (1 - (2 : ℝ) ^ α)) :=
          mul_le_mul_of_nonneg_left (geom_sum_range_le_inv hq0 hq1 _) (by positivity)
      _ = (1 / (1 - (2 : ℝ) ^ α)) * (2 : ℝ) ^ (α * (a : ℝ)) := mul_comm _ _
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty]; positivity

/-- Cardinality bound for constant sums over `Finset.Icc a b` on $\mathbb{Z}$. -/
theorem sum_two_zpow_Icc_zero (a b : ℤ) :
    ∑ _j ∈ Finset.Icc a b, (1 : ℝ) ≤ max 0 ((b : ℝ) - (a : ℝ) + 1) := by
  by_cases hab : a ≤ b
  · rw [sum_Icc_int_eq_range_add hab, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have h1 : (((b - a).toNat : ℕ) : ℤ) = b - a := Int.toNat_of_nonneg (sub_nonneg.mpr hab)
    have h2 : (((b - a).toNat + 1 : ℕ) : ℤ) = b - a + 1 := by push_cast; omega
    have hcast : (((b - a).toNat + 1 : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) + 1 := by exact_mod_cast h2
    rw [hcast]; exact le_max_right _ _
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty]; exact le_max_left _ _

/-- Infinite dyadic geometric tail over $\{j \in \mathbb{Z} : j \le b\}$ for $\alpha > 0$. -/
theorem tsum_two_zpow_Iic_pos {α : ℝ} (hα : 0 < α) (b : ℤ) :
    Summable (fun j : {j : ℤ // j ≤ b} ↦ (2 : ℝ) ^ (α * (j.1 : ℝ))) ∧
      ∑' j : {j : ℤ // j ≤ b}, (2 : ℝ) ^ (α * (j.1 : ℝ)) ≤
        ((2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1)) * (2 : ℝ) ^ (α * (b : ℝ)) := by
  let e : ℕ ≃ {j : ℤ // j ≤ b} :=
    { toFun := fun n ↦ ⟨b - (n : ℤ), by omega⟩
      invFun := fun j ↦ (b - j.1).toNat
      left_inv := fun n ↦ by dsimp; omega
      right_inv := fun j ↦ by ext; dsimp; have := j.2; omega }
  have hq0 : 0 ≤ (2 : ℝ) ^ (-α) := by positivity
  have hq1 : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hα)
  have hcomp : (fun n : ℕ ↦ (2 : ℝ) ^ (α * ((e n).1 : ℝ))) =
      fun n : ℕ ↦ (2 : ℝ) ^ (α * (b : ℝ)) * ((2 : ℝ) ^ (-α)) ^ n := by
    ext n; change (2 : ℝ) ^ (α * ((b - (n : ℤ) : ℤ) : ℝ)) = _
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)) n, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num)]
    congr 1; push_cast; ring
  have hsum_nat : Summable (fun n : ℕ ↦ (2 : ℝ) ^ (α * ((e n).1 : ℝ))) := by
    rw [hcomp]; exact (summable_geometric_of_lt_one hq0 hq1).mul_left _
  refine ⟨e.summable_iff.mp hsum_nat, ?_⟩
  rw [← e.tsum_eq, hcomp, Summable.tsum_mul_left _ (summable_geometric_of_lt_one hq0 hq1),
    tsum_geometric_of_lt_one hq0 hq1]
  have hsub : 0 < (2 : ℝ) ^ α - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hα)
  have hmul : (2 : ℝ) ^ α * (2 : ℝ) ^ (-α) = 1 := by
    rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  have hconst : (1 - (2 : ℝ) ^ (-α))⁻¹ = (2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1) := by
    rw [← one_div, div_eq_div_iff (sub_pos.mpr hq1).ne' hsub.ne']; linarith
  rw [hconst, mul_comm]

/-- Infinite dyadic geometric tail over $\{j \in \mathbb{Z} : a \le j\}$ for $\alpha < 0$. -/
theorem tsum_two_zpow_Ici_neg {α : ℝ} (hα : α < 0) (a : ℤ) :
    Summable (fun j : {j : ℤ // a ≤ j} ↦ (2 : ℝ) ^ (α * (j.1 : ℝ))) ∧
      ∑' j : {j : ℤ // a ≤ j}, (2 : ℝ) ^ (α * (j.1 : ℝ)) ≤
        (1 / (1 - (2 : ℝ) ^ α)) * (2 : ℝ) ^ (α * (a : ℝ)) := by
  let e : ℕ ≃ {j : ℤ // a ≤ j} :=
    { toFun := fun n ↦ ⟨a + (n : ℤ), by omega⟩
      invFun := fun j ↦ (j.1 - a).toNat
      left_inv := fun n ↦ by dsimp; omega
      right_inv := fun j ↦ by ext; dsimp; have := j.2; omega }
  have hq0 : 0 ≤ (2 : ℝ) ^ α := by positivity
  have hq1 : (2 : ℝ) ^ α < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hα
  have hcomp : (fun n : ℕ ↦ (2 : ℝ) ^ (α * ((e n).1 : ℝ))) =
      fun n : ℕ ↦ (2 : ℝ) ^ (α * (a : ℝ)) * ((2 : ℝ) ^ α) ^ n := by
    ext n; change (2 : ℝ) ^ (α * ((a + (n : ℤ) : ℤ) : ℝ)) = _
    rw [← Real.rpow_natCast ((2 : ℝ) ^ α) n, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num)]
    congr 1; push_cast; ring
  have hsum_nat : Summable (fun n : ℕ ↦ (2 : ℝ) ^ (α * ((e n).1 : ℝ))) := by
    rw [hcomp]; exact (summable_geometric_of_lt_one hq0 hq1).mul_left _
  refine ⟨e.summable_iff.mp hsum_nat, ?_⟩
  rw [← e.tsum_eq, hcomp, Summable.tsum_mul_left _ (summable_geometric_of_lt_one hq0 hq1),
    tsum_geometric_of_lt_one hq0 hq1, ← one_div, mul_comm]

/-! ### Base-$2$ Logarithm and Summation-by-Parts Helpers -/

/-- For $\lambda \ge 2$, $L = \log_2 \lambda \ge 1$. -/
theorem one_le_logb_two {lam : ℝ} (hlam : 2 ≤ lam) : 1 ≤ Real.logb 2 lam := by
  rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num)), one_mul]
  exact Real.log_le_log (by norm_num) hlam

/-- Identity $2^{-c \log_2 \lambda} = \lambda^{-c}$ for $\lambda > 0$. -/
theorem two_rpow_neg_mul_logb {lam : ℝ} (hlam : 0 < lam) (c : ℝ) :
    (2 : ℝ) ^ (-c * Real.logb 2 lam) = lam ^ (-c) := by
  rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hlam]

/-- Bound $\log_2 \lambda \le \frac{1}{\log 2} \log \lambda$. -/
theorem logb_two_le_inv_log_two_mul_log (lam : ℝ) :
    Real.logb 2 lam ≤ (1 / Real.log 2) * Real.log lam := by
  rw [Real.logb, div_eq_inv_mul, one_div]

/-- Uniform lower bound $\max\{1, (\log 2)^{-1}\} (\log \lambda)^e \ge 1$ for $\lambda \ge 2$ and
$e \in \{0, 1\}$. -/
theorem one_le_const_mul_log_pow {lam : ℝ} (hlam : 2 ≤ lam) {e : ℕ} (he : e ≤ 1) :
    1 ≤ max 1 (1 / Real.log 2) * (Real.log lam) ^ e := by
  interval_cases e
  · simp
  · rw [pow_one]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog : Real.log 2 ≤ Real.log lam := Real.log_le_log (by norm_num) hlam
    calc
      (1 : ℝ) = (1 / Real.log 2) * Real.log 2 := by field_simp
      _ ≤ (1 / Real.log 2) * Real.log lam := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ max 1 (1 / Real.log 2) * Real.log lam :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (hlog2.le.trans hlog)

/-- Linear-times-geometric finite sum estimate for $k \ge 3$ and $L \ge 1$. -/
theorem sum_linear_two_zpow_Icc {k : ℕ} (hk : 3 ≤ k) {L : ℝ} (hL : 1 ≤ L) :
    ∑ j ∈ Finset.Icc (0 : ℤ) (Int.floor (L / ((k : ℝ) - 1))),
        (1 + L - ((k : ℝ) - 1) * (j : ℝ)) * (2 : ℝ) ^ (((k : ℝ) - 2) / 2 * (j : ℝ)) ≤
      ((k : ℝ) / (1 - (2 : ℝ) ^ (-(((k : ℝ) - 2) / 2))) ^ 2) *
        (2 : ℝ) ^ (((k : ℝ) - 2) / (2 * ((k : ℝ) - 1)) * L) := by
  have hk_r : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  set α : ℝ := ((k : ℝ) - 2) / 2
  have hα : 0 < α := by dsimp [α]; linarith
  set M : ℤ := Int.floor (L / ((k : ℝ) - 1))
  have hM0 : 0 ≤ M := Int.floor_nonneg.mpr (div_nonneg (by linarith) hk1_pos.le)
  have hM_le : (M : ℝ) ≤ L / ((k : ℝ) - 1) := Int.floor_le _
  have hL_lt : L < ((M : ℝ) + 1) * ((k : ℝ) - 1) :=
    (div_lt_iff₀ hk1_pos).mp (Int.lt_floor_add_one _)
  rw [sum_Icc_int_eq_range_sub hM0]
  have hq0 : 0 ≤ (2 : ℝ) ^ (-α) := by positivity
  have hq1 : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hα)
  have hterm : ∀ r ∈ Finset.range ((M - 0).toNat + 1),
      (1 + L - ((k : ℝ) - 1) * ((M - (r : ℤ) : ℤ) : ℝ)) *
          (2 : ℝ) ^ (α * ((M - (r : ℤ) : ℤ) : ℝ)) ≤
        (k : ℝ) * (2 : ℝ) ^ (α * (M : ℝ)) * (((r : ℝ) + 1) * ((2 : ℝ) ^ (-α)) ^ r) := by
    intro r _
    have hlin : 1 + L - ((k : ℝ) - 1) * ((M - (r : ℤ) : ℤ) : ℝ) ≤ (k : ℝ) * ((r : ℝ) + 1) := by
      push_cast; have : (0 : ℝ) ≤ r := Nat.cast_nonneg r; nlinarith
    have hpow : (2 : ℝ) ^ (α * ((M - (r : ℤ) : ℤ) : ℝ)) =
        (2 : ℝ) ^ (α * (M : ℝ)) * ((2 : ℝ) ^ (-α)) ^ r := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)) r, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1; push_cast; ring
    rw [hpow]
    calc
      _ ≤ ((k : ℝ) * ((r : ℝ) + 1)) * ((2 : ℝ) ^ (α * (M : ℝ)) * ((2 : ℝ) ^ (-α)) ^ r) :=
          mul_le_mul_of_nonneg_right hlin (by positivity)
      _ = (k : ℝ) * (2 : ℝ) ^ (α * (M : ℝ)) * (((r : ℝ) + 1) * ((2 : ℝ) ^ (-α)) ^ r) := by ring
  have hsum_le := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum_le
  have hM_rpow : (2 : ℝ) ^ (α * (M : ℝ)) ≤
      (2 : ℝ) ^ (((k : ℝ) - 2) / (2 * ((k : ℝ) - 1)) * L) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h1 := mul_le_mul_of_nonneg_left hM_le hα.le
    have heq : α * (L / ((k : ℝ) - 1)) = ((k : ℝ) - 2) / (2 * ((k : ℝ) - 1)) * L := by
      dsimp [α]; field_simp
    linarith
  calc
    _ ≤ (k : ℝ) * (2 : ℝ) ^ (α * (M : ℝ)) * (1 / (1 - (2 : ℝ) ^ (-α)) ^ 2) :=
        hsum_le.trans (mul_le_mul_of_nonneg_left
          (linear_geom_sum_range_le hq0 hq1 _) (by positivity))
    _ = ((k : ℝ) / (1 - (2 : ℝ) ^ (-α)) ^ 2) * (2 : ℝ) ^ (α * (M : ℝ)) := by ring
    _ ≤ ((k : ℝ) / (1 - (2 : ℝ) ^ (-α)) ^ 2) *
          (2 : ℝ) ^ (((k : ℝ) - 2) / (2 * ((k : ℝ) - 1)) * L) :=
        mul_le_mul_of_nonneg_left hM_rpow (by positivity)

/-! ### Reusable Subtype-Indicator and Product `tsum` Helpers -/

/-- Positive geometric-series constant associated to an exponent $\alpha \in \mathbb{R}$. -/
def geomConst (α : ℝ) : ℝ :=
  if 0 < α then (2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1)
  else if α < 0 then 1 / (1 - (2 : ℝ) ^ α)
  else 2 / Real.log 2

lemma geomConst_of_pos {α : ℝ} (hα : 0 < α) :
    geomConst α = (2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1) := by
  rw [geomConst]; simp only [hα, ↓reduceIte]

lemma geomConst_of_neg {α : ℝ} (hα : α < 0) :
    geomConst α = 1 / (1 - (2 : ℝ) ^ α) := by
  rw [geomConst]; simp only [not_lt.mpr hα.le, hα, ↓reduceIte]

lemma geomConst_zero : geomConst 0 = 2 / Real.log 2 := by
  rw [geomConst]; simp only [lt_irrefl, ↓reduceIte]

lemma geomConst_pos (α : ℝ) : 0 < geomConst α := by
  rcases lt_trichotomy α 0 with hneg | rfl | hpos
  · rw [geomConst_of_neg hneg]
    have : 0 < 1 - (2 : ℝ) ^ α :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hneg)
    positivity
  · rw [geomConst_zero]; have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
  · rw [geomConst_of_pos hpos]
    have : 0 < (2 : ℝ) ^ α - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hpos)
    positivity

/-- Upper bound for `tsum` of nonnegative indicator terms restricted to a finite integer interval
inside $\mathbb{Z}_{\le 0}$. -/
theorem tsum_nonpos_indicator_le_sum_Icc (S : Set {j : ℤ // j ≤ 0}) (g : ℤ → ℝ)
    (hg : ∀ j, 0 ≤ g j) (a b : ℤ)
    (hsupp : ∀ j ∈ S, a ≤ j.1 ∧ j.1 ≤ b) :
    Summable (S.indicator (fun j : {j : ℤ // j ≤ 0} ↦ g j.1)) ∧
      (∑' j : {j : ℤ // j ≤ 0}, S.indicator (fun j ↦ g j.1) j) ≤
        ∑ j ∈ Finset.Icc a b, g j := by
  let s : Finset {j : ℤ // j ≤ 0} := (Finset.Icc a b).subtype (fun j ↦ j ≤ 0)
  have hzero : ∀ j : {j : ℤ // j ≤ 0}, j ∉ s → S.indicator (fun j ↦ g j.1) j = 0 := by
    intro j hj
    refine Set.indicator_of_notMem (fun hp ↦ hj ?_) _
    simp only [s, Finset.mem_subtype, Finset.mem_Icc]
    exact hsupp j hp
  refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
  rw [tsum_eq_sum hzero]
  calc
    ∑ j ∈ s, S.indicator (fun j ↦ g j.1) j
      ≤ ∑ j ∈ s, g j.1 := Finset.sum_le_sum fun j _ ↦
          Set.indicator_le_self' (fun q _ ↦ hg q.1) j
    _ = ∑ j ∈ (Finset.Icc a b).filter (fun j ↦ j ≤ 0), g j := by
        simp only [s, Finset.sum_subtype_eq_sum_filter]
    _ ≤ ∑ j ∈ Finset.Icc a b, g j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ ↦ hg j)

/-- Geometric bound on $\{j \le 0\}$ restricted to $A \le j \le B$ for $\alpha > 0$. -/
theorem tsum_nonpos_indicator_le_rpow_pos (S : Set {j : ℤ // j ≤ 0}) {α : ℝ} (hα : 0 < α)
    (A B : ℝ) (hsupp : ∀ j ∈ S, A ≤ (j.1 : ℝ) ∧ (j.1 : ℝ) ≤ B) :
    (∑' j : {j : ℤ // j ≤ 0}, S.indicator (fun j ↦ (2 : ℝ) ^ (α * (j.1 : ℝ))) j) ≤
      ((2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1)) * (2 : ℝ) ^ (α * B) := by
  have h1 := (tsum_nonpos_indicator_le_sum_Icc S (fun j ↦ (2 : ℝ) ^ (α * (j : ℝ)))
    (fun _ ↦ by positivity) (Int.ceil A) (Int.floor B)
    (fun j hj ↦ ⟨Int.ceil_le.mpr (hsupp j hj).1, Int.le_floor.mpr (hsupp j hj).2⟩)).2
  have h2 := sum_two_zpow_Icc_pos hα (Int.ceil A) (Int.floor B)
  have h3 : (2 : ℝ) ^ (α * (Int.floor B : ℝ)) ≤ (2 : ℝ) ^ (α * B) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (Int.floor_le B) hα.le)
  have hsub : 0 < (2 : ℝ) ^ α - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hα)
  exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left h3 (by positivity))

/-- Geometric bound on $\{j \le 0\}$ restricted to $A \le j \le B$ for $\alpha < 0$. -/
theorem tsum_nonpos_indicator_le_rpow_neg (S : Set {j : ℤ // j ≤ 0}) {α : ℝ} (hα : α < 0)
    (A B : ℝ) (hsupp : ∀ j ∈ S, A ≤ (j.1 : ℝ) ∧ (j.1 : ℝ) ≤ B) :
    (∑' j : {j : ℤ // j ≤ 0}, S.indicator (fun j ↦ (2 : ℝ) ^ (α * (j.1 : ℝ))) j) ≤
      (1 / (1 - (2 : ℝ) ^ α)) * (2 : ℝ) ^ (α * A) := by
  have h1 := (tsum_nonpos_indicator_le_sum_Icc S (fun j ↦ (2 : ℝ) ^ (α * (j : ℝ)))
    (fun _ ↦ by positivity) (Int.ceil A) (Int.floor B)
    (fun j hj ↦ ⟨Int.ceil_le.mpr (hsupp j hj).1, Int.le_floor.mpr (hsupp j hj).2⟩)).2
  have h2 := sum_two_zpow_Icc_neg hα (Int.ceil A) (Int.floor B)
  have h3 : (2 : ℝ) ^ (α * (Int.ceil A : ℝ)) ≤ (2 : ℝ) ^ (α * A) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonpos_left (Int.le_ceil A) hα.le)
  have hsub : 0 < 1 - (2 : ℝ) ^ α :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hα)
  exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left h3 (by positivity))

/-- Length bound on $\{j \le 0\}$ restricted to $A \le j \le B$ for constant summand $1$. -/
theorem tsum_nonpos_indicator_one_le (S : Set {j : ℤ // j ≤ 0}) (A B : ℝ)
    (hsupp : ∀ j ∈ S, A ≤ (j.1 : ℝ) ∧ (j.1 : ℝ) ≤ B) :
    (∑' j : {j : ℤ // j ≤ 0}, S.indicator (fun _ ↦ (1 : ℝ)) j) ≤ max 0 (B - A + 1) := by
  have h1 := (tsum_nonpos_indicator_le_sum_Icc S (fun _ ↦ (1 : ℝ))
    (fun _ ↦ zero_le_one) (Int.ceil A) (Int.floor B)
    (fun j hj ↦ ⟨Int.ceil_le.mpr (hsupp j hj).1, Int.le_floor.mpr (hsupp j hj).2⟩)).2
  have h2 := sum_two_zpow_Icc_zero (Int.ceil A) (Int.floor B)
  have h3 : (Int.floor B : ℝ) - (Int.ceil A : ℝ) + 1 ≤ B - A + 1 := by
    linarith [Int.floor_le B, Int.le_ceil A]
  exact (h1.trans h2).trans (max_le_max_left 0 h3)

/-- Infinite lower-tail geometric bound on $\{j \le 0\}$ restricted to $j \le B$ for
$\alpha > 0$. -/
theorem tsum_nonpos_indicator_le_iic_pos (S : Set {j : ℤ // j ≤ 0}) {α : ℝ} (hα : 0 < α)
    (B : ℝ) (hsupp : ∀ j ∈ S, (j.1 : ℝ) ≤ B) :
    (∑' j : {j : ℤ // j ≤ 0}, S.indicator (fun j ↦ (2 : ℝ) ^ (α * (j.1 : ℝ))) j) ≤
      ((2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1)) * (2 : ℝ) ^ (α * B) := by
  have hsub : 0 < (2 : ℝ) ^ α - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hα)
  let e0 : ℕ ≃ {j : ℤ // j ≤ 0} :=
    { toFun := fun n ↦ ⟨-(n : ℤ), by omega⟩
      invFun := fun j ↦ (-j.1).toNat
      left_inv := fun n ↦ by dsimp; omega
      right_inv := fun j ↦ by ext; dsimp; have := j.2; omega }
  have he0_val : ∀ m : ℕ, ((e0 m).1 : ℝ) = -(m : ℝ) := fun m ↦ by
    change ((-(m : ℤ) : ℤ) : ℝ) = -(m : ℝ); push_cast; ring
  let g0 : {j : ℤ // j ≤ 0} → ℝ := fun j ↦ (2 : ℝ) ^ (α * (j.1 : ℝ))
  let F : ℕ → ℝ := fun n ↦ S.indicator g0 (e0 n)
  obtain ⟨hsum0, htsum0⟩ := tsum_two_zpow_Iic_pos hα 0
  have hbase_nat : Summable (g0 ∘ e0) := e0.summable_iff.mpr hsum0
  have hF_sum : Summable F := hbase_nat.of_nonneg_of_le
    (fun n ↦ Set.indicator_nonneg (fun _ _ ↦ by dsimp [g0]; positivity) (e0 n))
    (fun n ↦ Set.indicator_le_self' (fun _ _ ↦ by dsimp [g0]; positivity) (e0 n))
  rw [← e0.tsum_eq (S.indicator g0)]
  change ∑' n : ℕ, F n ≤ _
  by_cases hB : 0 ≤ B
  · calc
      ∑' n : ℕ, F n ≤ ∑' n : ℕ, (g0 ∘ e0) n :=
        hF_sum.tsum_le_tsum
          (fun n ↦ Set.indicator_le_self' (fun _ _ ↦ by dsimp [g0]; positivity) (e0 n)) hbase_nat
      _ = ∑' j : {j : ℤ // j ≤ 0}, g0 j := e0.tsum_eq g0
      _ ≤ ((2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1)) * (2 : ℝ) ^ (α * (0 : ℤ)) := htsum0
      _ ≤ ((2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1)) * (2 : ℝ) ^ (α * B) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; nlinarith)) (by positivity)
  · set b : ℤ := Int.floor B
    have hb_lt : b < 0 := Int.floor_lt.mpr (by push_cast; linarith)
    set N : ℕ := (-b).toNat
    have hNb : (N : ℤ) = -b := Int.toNat_of_nonneg (by omega)
    have hsplit := (hF_sum.sum_add_tsum_nat_add N).symm
    have hhead : ∑ i ∈ Finset.range N, F i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hgt : b < -(i : ℤ) := by omega
      have hgt_r : B < -(i : ℝ) := by
        have := Int.lt_floor_add_one B
        have h1 : (b : ℝ) + 1 ≤ (-(i : ℤ) : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        push_cast at h1; linarith
      refine Set.indicator_of_notMem (fun hp ↦ ?_) _
      have hle := hsupp (e0 i) hp
      rw [he0_val] at hle; linarith
    rw [hsplit, hhead, zero_add]
    have hq0 : 0 ≤ (2 : ℝ) ^ (-α) := by positivity
    have hq1 : (2 : ℝ) ^ (-α) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hα)
    have htail_le : ∀ k : ℕ, F (k + N) ≤ (2 : ℝ) ^ (α * (b : ℝ)) * ((2 : ℝ) ^ (-α)) ^ k := by
      intro k
      refine (Set.indicator_le_self' (fun _ _ ↦ by dsimp [g0]; positivity) _).trans (le_of_eq ?_)
      dsimp [g0]; rw [he0_val]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)) k, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1
      have hN_r : (N : ℝ) = -(b : ℝ) := by
        have : ((N : ℤ) : ℝ) = ((-b : ℤ) : ℝ) := by rw [hNb]
        push_cast at this; linarith
      push_cast; rw [hN_r]; ring
    have hmul : (2 : ℝ) ^ α * (2 : ℝ) ^ (-α) = 1 := by
      rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    have hconst : (1 - (2 : ℝ) ^ (-α))⁻¹ = (2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1) := by
      rw [← one_div, div_eq_div_iff (sub_pos.mpr hq1).ne' hsub.ne']; linarith
    calc
      ∑' k : ℕ, F (k + N)
        ≤ ∑' k : ℕ, (2 : ℝ) ^ (α * (b : ℝ)) * ((2 : ℝ) ^ (-α)) ^ k :=
          ((summable_nat_add_iff N).mpr hF_sum).tsum_le_tsum htail_le
            ((summable_geometric_of_lt_one hq0 hq1).mul_left _)
      _ = ((2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1)) * (2 : ℝ) ^ (α * (b : ℝ)) := by
          rw [Summable.tsum_mul_left _ (summable_geometric_of_lt_one hq0 hq1),
            tsum_geometric_of_lt_one hq0 hq1, hconst, mul_comm]
      _ ≤ ((2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1)) * (2 : ℝ) ^ (α * B) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (mul_le_mul_of_nonneg_left (Int.floor_le B) hα.le))
            (by positivity)

/-- Comparison principle for `tsum` when dominated by a summable upper bound. -/
theorem tsum_le_of_nonneg_of_le {ι : Type*} {f g : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hle : ∀ i, f i ≤ g i) (hg : Summable g) :
    ∑' i, f i ≤ ∑' i, g i :=
  (hg.of_nonneg_of_le hf hle).tsum_le_tsum hle hg

/-- Iterated triple `tsum` identity on `α × β × γ` in the default `(a, b, c)` order. -/
theorem tsum_triple_abc {α β γ : Type*} {F : α × β × γ → ℝ} (hF : Summable F) :
    (∑' p : α × β × γ, F p) = ∑' a : α, ∑' b : β, ∑' c : γ, F (a, b, c) := by
  rw [hF.tsum_prod' (fun a ↦ hF.prod_factor a)]
  refine tsum_congr fun a ↦ ?_
  have ha : Summable (fun q : β × γ ↦ F (a, q)) := hF.prod_factor a
  exact ha.tsum_prod' (fun b ↦ ha.prod_factor b)

/-- Iterated triple `tsum` identity on `α × β × γ` in the `(c, a, b)` order. -/
theorem tsum_triple_cab {α β γ : Type*} {F : α × β × γ → ℝ} (hF : Summable F) :
    (∑' p : α × β × γ, F p) = ∑' c : γ, ∑' a : α, ∑' b : β, F (a, b, c) := by
  let e : γ × α × β ≃ α × β × γ :=
    { toFun := fun q ↦ (q.2.1, q.2.2, q.1)
      invFun := fun p ↦ (p.2.2, p.1, p.2.1)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.tsum_eq]
  exact tsum_triple_abc (e.summable_iff.mpr hF)

/-- Iterated triple `tsum` identity on `α × β × γ` in the `(b, a, c)` order. -/
theorem tsum_triple_bac {α β γ : Type*} {F : α × β × γ → ℝ} (hF : Summable F) :
    (∑' p : α × β × γ, F p) = ∑' b : β, ∑' a : α, ∑' c : γ, F (a, b, c) := by
  let e : β × α × γ ≃ α × β × γ :=
    { toFun := fun q ↦ (q.2.1, q.1, q.2.2)
      invFun := fun p ↦ (p.2.1, p.1, p.2.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.tsum_eq]
  exact tsum_triple_abc (e.summable_iff.mpr hF)

/-- Iterated triple `tsum` identity on `α × β × γ` in the `(b, c, a)` order. -/
theorem tsum_triple_bca {α β γ : Type*} {F : α × β × γ → ℝ} (hF : Summable F) :
    (∑' p : α × β × γ, F p) = ∑' b : β, ∑' c : γ, ∑' a : α, F (a, b, c) := by
  let e : β × γ × α ≃ α × β × γ :=
    { toFun := fun q ↦ (q.2.2, q.1, q.2.1)
      invFun := fun p ↦ (p.2.1, p.2.2, p.1)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.tsum_eq]
  exact tsum_triple_abc (e.summable_iff.mpr hF)

/-- Summability of `dyadicA` over $\mathbb{Z}_{\le 0}^3$. -/
theorem summable_dyadicA_triple :
    Summable (fun p : {ℓ : ℤ // ℓ ≤ 0} × {m : ℤ // m ≤ 0} × {n : ℤ // n ≤ 0} ↦
      dyadicA p.1.1 p.2.1.1 p.2.2.1) := by
  have h1 : Summable (fun j : {j : ℤ // j ≤ 0} ↦ (2 : ℝ) ^ ((1 / 2 : ℝ) * (j.1 : ℝ))) :=
    (tsum_two_zpow_Iic_pos (by norm_num) 0).1
  have h2 := Summable.mul_of_nonneg h1 h1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have h3 := Summable.mul_of_nonneg h1 h2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine h3.congr fun p ↦ ?_
  rw [dyadicA_def, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  congr 1; push_cast; ring

/-! ### Additional Exponent, Dyadic Comparison, and $\theta$-Sum Identities -/

/-- Algebraic characterization $B_{\ell,m,n} \le A_{\ell,m,n} \iff
-\log_2 \lambda \le (k - k_P)\ell + k_P n$. -/
lemma dyadicB_le_dyadicA_iff (k kP : ℕ) {lam : ℝ} (hlam : 0 < lam) (ℓ m n : ℤ) :
    dyadicB k kP lam ℓ m n ≤ dyadicA ℓ m n ↔
      -Real.logb 2 lam ≤ ((k : ℝ) - kP) * ℓ + (kP : ℝ) * n := by
  rw [dyadicA_def, dyadicB_eq_rpow k kP hlam ℓ m n, Real.rpow_le_rpow_left_iff (by norm_num)]
  push_cast; constructor <;> intro h <;> linarith

/-- Algebraic characterization $C_{\ell,m,n} \le A_{\ell,m,n} \iff
-\log_2 \lambda \le (k - k_Q)m + k_Q n$. -/
lemma dyadicC_le_dyadicA_iff (k kQ : ℕ) {lam : ℝ} (hlam : 0 < lam) (ℓ m n : ℤ) :
    dyadicC k kQ lam ℓ m n ≤ dyadicA ℓ m n ↔
      -Real.logb 2 lam ≤ ((k : ℝ) - kQ) * m + (kQ : ℝ) * n := by
  rw [dyadicA_def, dyadicC_eq_rpow k kQ hlam ℓ m n, Real.rpow_le_rpow_left_iff (by norm_num)]
  push_cast; constructor <;> intro h <;> linarith

/-- Algebraic characterization $C_{\ell,m,n} \le B_{\ell,m,n} \iff
(k - k_P)\ell \le (k - k_Q)m + (k_Q - k_P)n$. -/
lemma dyadicC_le_dyadicB_iff (k kP kQ : ℕ) {lam : ℝ} (hlam : 0 < lam) (ℓ m n : ℤ) :
    dyadicC k kQ lam ℓ m n ≤ dyadicB k kP lam ℓ m n ↔
      ((k : ℝ) - kP) * ℓ ≤ ((k : ℝ) - kQ) * m + ((kQ : ℝ) - kP) * n := by
  rw [dyadicB_eq_rpow k kP hlam ℓ m n, dyadicC_eq_rpow k kQ hlam ℓ m n,
    Real.rpow_le_rpow_left_iff (by norm_num)]
  constructor <;> intro h <;> linarith

/-- Exponent relation $-\frac{1}{2} + \frac{\beta}{k_Q} = -\rho_2$ used in Regions II and III. -/
lemma neg_half_add_betaExp_div_eq_neg_rho2 {k kP kQ : ℕ} (hPQ : kP < kQ) (hQk : kQ < k) :
    -(1 / 2 : ℝ) + betaExp k kP kQ / (kQ : ℝ) = -rho2 k kP kQ := by
  have hkP : (0 : ℝ) < (k : ℝ) - kP := sub_pos.mpr (by exact_mod_cast hPQ.trans hQk)
  have hkQ : (0 : ℝ) < kQ := by exact_mod_cast Nat.zero_lt_of_lt hPQ
  rw [betaExp_def, rho2_eq k kP kQ hPQ hQk]; field_simp; ring

/-- Exponent relation $\frac{\theta}{k - k_Q} = \rho_1 - \rho_2$ used in Regions II and III. -/
lemma thetaExp_div_eq_rho1_sub_rho2 {k kP kQ : ℕ} (hPQ : kP < kQ) (hQk : kQ < k) :
    thetaExp k kP kQ / ((k : ℝ) - kQ) = rho1 k kP kQ - rho2 k kP kQ := by
  have hkQ_sub : (0 : ℝ) < (k : ℝ) - kQ := sub_pos.mpr (by exact_mod_cast hQk)
  have hkQ0 : (0 : ℝ) < kQ := by exact_mod_cast Nat.zero_lt_of_lt hPQ
  rw [rho1_sub_rho2 k kP kQ hPQ hQk, ← thetaExp_eq_borderline k kP kQ hPQ hQk]; field_simp

/-- Spatial $m$-exponent relation combining $\beta$ and $\theta$ in Regions II and III. -/
lemma regionBC_m_exp_eq_thetaExp {k kP kQ : ℕ} (hPQ : kP < kQ) (hQk : kQ < k) :
    (1 / 2 : ℝ) - ((k : ℝ) - kP - 1) / (2 * ((k : ℝ) - kP)) * ((k : ℝ) - kQ) +
      betaExp k kP kQ / (kQ : ℝ) * ((k : ℝ) - kQ) = thetaExp k kP kQ := by
  have hkP : (0 : ℝ) < (k : ℝ) - kP := sub_pos.mpr (by exact_mod_cast hPQ.trans hQk)
  have hkQ : (0 : ℝ) < kQ := by exact_mod_cast Nat.zero_lt_of_lt hPQ
  rw [betaExp_def, thetaExp_def]; field_simp; ring

/-- Indicator exponent $\mathbf{1}_{\{1 = \frac{k_P}{k - k_P} + \frac{k_Q}{k - k_Q}\}} \in \{0, 1\}$
governing logarithmic factors in the $\lambda^{-\rho_1}$ term. -/
def borderlineAExp (k kP kQ : ℕ) : ℕ := by
  classical
  exact if IsBorderlineA k kP kQ then 1 else 0

lemma borderlineAExp_of_pos {k kP kQ : ℕ} (h : IsBorderlineA k kP kQ) :
    borderlineAExp k kP kQ = 1 := by
  classical
  rw [borderlineAExp, ite_eq_left_of_eq_true _ _ (eq_true h)]

lemma borderlineAExp_of_neg {k kP kQ : ℕ} (h : ¬ IsBorderlineA k kP kQ) :
    borderlineAExp k kP kQ = 0 := by
  classical
  rw [borderlineAExp, ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- Shared $m$-summation bound $\lambda^{-\rho_2} \sum_{-L/(k - k_Q) \le m \le 0} 2^{\theta m}$
for Regions II and III. -/
theorem theta_geom_sum_bound {k kP kQ : ℕ} (hPQ : kP < kQ) (hQk : kQ < k)
    {lam : ℝ} (hlam : 2 ≤ lam) :
    lam ^ (-rho2 k kP kQ) *
        (∑' m : {m : ℤ // m ≤ 0},
          ({m : {m : ℤ // m ≤ 0} | -Real.logb 2 lam / ((k : ℝ) - kQ) ≤ (m.1 : ℝ)}).indicator
            (fun m ↦ (2 : ℝ) ^ (thetaExp k kP kQ * (m.1 : ℝ))) m) ≤
      geomConst (thetaExp k kP kQ) *
        max (lam ^ (-rho1 k kP kQ) * (Real.log lam) ^ (borderlineAExp k kP kQ))
          (lam ^ (-rho2 k kP kQ)) := by
  have hlam0 : 0 < lam := by linarith
  have hL1 : 1 ≤ Real.logb 2 lam := one_le_logb_two hlam
  have hK_pos : 0 < geomConst (thetaExp k kP kQ) := geomConst_pos _
  let Sm : Set {m : ℤ // m ≤ 0} := {m | -Real.logb 2 lam / ((k : ℝ) - kQ) ≤ (m.1 : ℝ)}
  rcases lt_trichotomy (thetaExp k kP kQ) 0 with hneg | hzero | hpos
  · have hm_geom := tsum_nonpos_indicator_le_rpow_neg Sm hneg
      (-Real.logb 2 lam / ((k : ℝ) - kQ)) 0 (fun m hm ↦ ⟨hm, by exact_mod_cast m.2⟩)
    have hnA : ¬ IsBorderlineA k kP kQ := by rw [← thetaExp_eq_zero_iff hPQ hQk]; exact hneg.ne
    have hexp : lam ^ (-rho2 k kP kQ) *
        (2 : ℝ) ^ (thetaExp k kP kQ * (-Real.logb 2 lam / ((k : ℝ) - kQ))) =
        lam ^ (-rho1 k kP kQ) := by
      rw [← two_rpow_neg_mul_logb hlam0 (rho2 k kP kQ),
        ← two_rpow_neg_mul_logb hlam0 (rho1 k kP kQ), ← Real.rpow_add (by norm_num)]
      congr 1; have hdiv := thetaExp_div_eq_rho1_sub_rho2 hPQ hQk
      calc
        -rho2 k kP kQ * Real.logb 2 lam +
            thetaExp k kP kQ * (-Real.logb 2 lam / ((k : ℝ) - kQ))
          = (-rho2 k kP kQ - thetaExp k kP kQ / ((k : ℝ) - kQ)) * Real.logb 2 lam := by ring
        _ = -rho1 k kP kQ * Real.logb 2 lam := by rw [hdiv]; ring
    calc
      _ ≤ lam ^ (-rho2 k kP kQ) * (geomConst (thetaExp k kP kQ) *
            (2 : ℝ) ^ (thetaExp k kP kQ * (-Real.logb 2 lam / ((k : ℝ) - kQ)))) := by
          rw [geomConst_of_neg hneg]; exact mul_le_mul_of_nonneg_left hm_geom (by positivity)
      _ = geomConst (thetaExp k kP kQ) *
            (lam ^ (-rho2 k kP kQ) *
              (2 : ℝ) ^ (thetaExp k kP kQ * (-Real.logb 2 lam / ((k : ℝ) - kQ)))) := by ring
      _ = geomConst (thetaExp k kP kQ) *
            (lam ^ (-rho1 k kP kQ) * (Real.log lam) ^ (borderlineAExp k kP kQ)) := by
          rw [hexp, borderlineAExp_of_neg hnA, pow_zero, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hK_pos.le
  · have hA : IsBorderlineA k kP kQ := (thetaExp_eq_zero_iff hPQ hQk).mp hzero
    have hr12 : rho1 k kP kQ = rho2 k kP kQ := (rho1_eq_rho2_iff hPQ hQk).mpr hA
    have hkQ_sub1 : (1 : ℝ) ≤ (k : ℝ) - kQ := by
      have : (kQ : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hQk
      linarith
    have hm_len : (∑' m : {m : ℤ // m ≤ 0},
        Sm.indicator (fun m ↦ (2 : ℝ) ^ (thetaExp k kP kQ * (m.1 : ℝ))) m) ≤
        geomConst (thetaExp k kP kQ) * Real.log lam := by
      simp_rw [hzero, zero_mul, Real.rpow_zero]
      have hlen := tsum_nonpos_indicator_one_le Sm
        (-Real.logb 2 lam / ((k : ℝ) - kQ)) 0 (fun m hm ↦ ⟨hm, by exact_mod_cast m.2⟩)
      have hdiv : Real.logb 2 lam / ((k : ℝ) - kQ) ≤ Real.logb 2 lam :=
        div_le_self (by linarith) hkQ_sub1
      have hsub_eq : 0 - (-Real.logb 2 lam / ((k : ℝ) - kQ)) + 1 =
          Real.logb 2 lam / ((k : ℝ) - kQ) + 1 := by ring
      have hmax : max 0 (0 - (-Real.logb 2 lam / ((k : ℝ) - kQ)) + 1) ≤
          2 * Real.logb 2 lam := by rw [hsub_eq]; exact max_le (by linarith) (by linarith)
      rw [geomConst_zero]
      calc
        _ ≤ 2 * Real.logb 2 lam := hlen.trans hmax
        _ ≤ 2 * ((1 / Real.log 2) * Real.log lam) :=
          mul_le_mul_of_nonneg_left (logb_two_le_inv_log_two_mul_log lam) (by norm_num)
        _ = 2 / Real.log 2 * Real.log lam := by ring
    calc
      _ ≤ lam ^ (-rho2 k kP kQ) * (geomConst (thetaExp k kP kQ) * Real.log lam) :=
          mul_le_mul_of_nonneg_left hm_len (by positivity)
      _ = geomConst (thetaExp k kP kQ) *
            (lam ^ (-rho1 k kP kQ) * (Real.log lam) ^ (borderlineAExp k kP kQ)) := by
          rw [← hr12, borderlineAExp_of_pos hA, pow_one]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hK_pos.le
  · have hm_geom := tsum_nonpos_indicator_le_rpow_pos Sm hpos
      (-Real.logb 2 lam / ((k : ℝ) - kQ)) 0 (fun m hm ↦ ⟨hm, by exact_mod_cast m.2⟩)
    rw [mul_zero, Real.rpow_zero] at hm_geom
    calc
      _ ≤ lam ^ (-rho2 k kP kQ) * (geomConst (thetaExp k kP kQ) * 1) := by
          rw [geomConst_of_pos hpos]; exact mul_le_mul_of_nonneg_left hm_geom (by positivity)
      _ = geomConst (thetaExp k kP kQ) * lam ^ (-rho2 k kP kQ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hK_pos.le

/-! ### Partition of $\mathbb{Z}_{\le 0}^3$ into Regions I, II, and III -/

/-- Region I index set: $\{(\ell, m, n) \in \mathbb{Z}_{\le 0}^3 : A \le B \text{ and } A \le C\}$.
-/
def regionASet (k kP kQ : ℕ) (lam : ℝ) :
    Set ({ℓ : ℤ // ℓ ≤ 0} × {m : ℤ // m ≤ 0} × {n : ℤ // n ≤ 0}) :=
  {p | dyadicA p.1.1 p.2.1.1 p.2.2.1 ≤ dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1 ∧
    dyadicA p.1.1 p.2.1.1 p.2.2.1 ≤ dyadicC k kQ lam p.1.1 p.2.1.1 p.2.2.1}

@[simp]
lemma mem_regionASet_iff (k kP kQ : ℕ) (lam : ℝ)
    (p : {ℓ : ℤ // ℓ ≤ 0} × {m : ℤ // m ≤ 0} × {n : ℤ // n ≤ 0}) :
    p ∈ regionASet k kP kQ lam ↔
      dyadicA p.1.1 p.2.1.1 p.2.2.1 ≤ dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1 ∧
        dyadicA p.1.1 p.2.1.1 p.2.2.1 ≤ dyadicC k kQ lam p.1.1 p.2.1.1 p.2.2.1 := by
  rw [regionASet]; rfl

/-- Region II index set: $\{(\ell, m, n) \in \mathbb{Z}_{\le 0}^3 : B \le A \text{ and } B \le C\}$.
-/
def regionBSet (k kP kQ : ℕ) (lam : ℝ) :
    Set ({ℓ : ℤ // ℓ ≤ 0} × {m : ℤ // m ≤ 0} × {n : ℤ // n ≤ 0}) :=
  {p | dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1 ≤ dyadicA p.1.1 p.2.1.1 p.2.2.1 ∧
    dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1 ≤ dyadicC k kQ lam p.1.1 p.2.1.1 p.2.2.1}

@[simp]
lemma mem_regionBSet_iff (k kP kQ : ℕ) (lam : ℝ)
    (p : {ℓ : ℤ // ℓ ≤ 0} × {m : ℤ // m ≤ 0} × {n : ℤ // n ≤ 0}) :
    p ∈ regionBSet k kP kQ lam ↔
      dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1 ≤ dyadicA p.1.1 p.2.1.1 p.2.2.1 ∧
        dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1 ≤ dyadicC k kQ lam p.1.1 p.2.1.1 p.2.2.1 := by
  rw [regionBSet]; rfl

/-- Region III index set:
$\{(\ell, m, n) \in \mathbb{Z}_{\le 0}^3 : C \le A \text{ and } C \le B\}$. -/
def regionCSet (k kP kQ : ℕ) (lam : ℝ) :
    Set ({ℓ : ℤ // ℓ ≤ 0} × {m : ℤ // m ≤ 0} × {n : ℤ // n ≤ 0}) :=
  {p | dyadicC k kQ lam p.1.1 p.2.1.1 p.2.2.1 ≤ dyadicA p.1.1 p.2.1.1 p.2.2.1 ∧
    dyadicC k kQ lam p.1.1 p.2.1.1 p.2.2.1 ≤ dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1}

@[simp]
lemma mem_regionCSet_iff (k kP kQ : ℕ) (lam : ℝ)
    (p : {ℓ : ℤ // ℓ ≤ 0} × {m : ℤ // m ≤ 0} × {n : ℤ // n ≤ 0}) :
    p ∈ regionCSet k kP kQ lam ↔
      dyadicC k kQ lam p.1.1 p.2.1.1 p.2.2.1 ≤ dyadicA p.1.1 p.2.1.1 p.2.2.1 ∧
        dyadicC k kQ lam p.1.1 p.2.1.1 p.2.2.1 ≤ dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1 := by
  rw [regionCSet]; rfl

/-- Region I partial triple sum $S_A(\lambda)$. -/
def sumRegionA (k kP kQ : ℕ) (lam : ℝ) : ℝ :=
  ∑' p : {ℓ : ℤ // ℓ ≤ 0} × {m : ℤ // m ≤ 0} × {n : ℤ // n ≤ 0},
    (regionASet k kP kQ lam).indicator (fun p ↦ dyadicA p.1.1 p.2.1.1 p.2.2.1) p

lemma sumRegionA_def (k kP kQ : ℕ) (lam : ℝ) :
    sumRegionA k kP kQ lam =
      ∑' p : {ℓ : ℤ // ℓ ≤ 0} × {m : ℤ // m ≤ 0} × {n : ℤ // n ≤ 0},
        (regionASet k kP kQ lam).indicator (fun p ↦ dyadicA p.1.1 p.2.1.1 p.2.2.1) p := by
  rw [sumRegionA]

/-- Region II partial triple sum $S_B(\lambda)$. -/
def sumRegionB (k kP kQ : ℕ) (lam : ℝ) : ℝ :=
  ∑' p : {ℓ : ℤ // ℓ ≤ 0} × {m : ℤ // m ≤ 0} × {n : ℤ // n ≤ 0},
    (regionBSet k kP kQ lam).indicator (fun p ↦ dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1) p

lemma sumRegionB_def (k kP kQ : ℕ) (lam : ℝ) :
    sumRegionB k kP kQ lam =
      ∑' p : {ℓ : ℤ // ℓ ≤ 0} × {m : ℤ // m ≤ 0} × {n : ℤ // n ≤ 0},
        (regionBSet k kP kQ lam).indicator
          (fun p ↦ dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1) p := by
  rw [sumRegionB]

/-- Region III partial triple sum $S_C(\lambda)$. -/
def sumRegionC (k kP kQ : ℕ) (lam : ℝ) : ℝ :=
  ∑' p : {ℓ : ℤ // ℓ ≤ 0} × {m : ℤ // m ≤ 0} × {n : ℤ // n ≤ 0},
    (regionCSet k kP kQ lam).indicator (fun p ↦ dyadicC k kQ lam p.1.1 p.2.1.1 p.2.2.1) p

lemma sumRegionC_def (k kP kQ : ℕ) (lam : ℝ) :
    sumRegionC k kP kQ lam =
      ∑' p : {ℓ : ℤ // ℓ ≤ 0} × {m : ℤ // m ≤ 0} × {n : ℤ // n ≤ 0},
        (regionCSet k kP kQ lam).indicator
          (fun p ↦ dyadicC k kQ lam p.1.1 p.2.1.1 p.2.2.1) p := by
  rw [sumRegionC]

/-- Summability of the Region I indicator summand. -/
theorem summable_regionA (k kP kQ : ℕ) (lam : ℝ) :
    Summable (fun p : {ℓ : ℤ // ℓ ≤ 0} × {m : ℤ // m ≤ 0} × {n : ℤ // n ≤ 0} ↦
      (regionASet k kP kQ lam).indicator (fun p ↦ dyadicA p.1.1 p.2.1.1 p.2.2.1) p) :=
  summable_dyadicA_triple.of_nonneg_of_le
    (fun p ↦ Set.indicator_nonneg (fun q _ ↦ (dyadicA_pos q.1.1 q.2.1.1 q.2.2.1).le) p)
    (fun p ↦ Set.indicator_le_self' (fun q _ ↦ (dyadicA_pos q.1.1 q.2.1.1 q.2.2.1).le) p)

/-- Summability of the Region II indicator summand for $\lambda > 0$. -/
theorem summable_regionB (k kP kQ : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    Summable (fun p : {ℓ : ℤ // ℓ ≤ 0} × {m : ℤ // m ≤ 0} × {n : ℤ // n ≤ 0} ↦
      (regionBSet k kP kQ lam).indicator
        (fun p ↦ dyadicB k kP lam p.1.1 p.2.1.1 p.2.2.1) p) := by
  refine summable_dyadicA_triple.of_nonneg_of_le
    (fun p ↦ Set.indicator_nonneg (fun q _ ↦ (dyadicB_pos k kP hlam q.1.1 q.2.1.1 q.2.2.1).le) p)
    fun p ↦ ?_
  by_cases hp : p ∈ regionBSet k kP kQ lam
  · rw [Set.indicator_of_mem hp]; exact ((mem_regionBSet_iff k kP kQ lam p).mp hp).1
  · rw [Set.indicator_of_notMem hp]; exact (dyadicA_pos p.1.1 p.2.1.1 p.2.2.1).le

/-- Summability of the Region III indicator summand for $\lambda > 0$. -/
theorem summable_regionC (k kP kQ : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    Summable (fun p : {ℓ : ℤ // ℓ ≤ 0} × {m : ℤ // m ≤ 0} × {n : ℤ // n ≤ 0} ↦
      (regionCSet k kP kQ lam).indicator
        (fun p ↦ dyadicC k kQ lam p.1.1 p.2.1.1 p.2.2.1) p) := by
  refine summable_dyadicA_triple.of_nonneg_of_le
    (fun p ↦ Set.indicator_nonneg (fun q _ ↦ (dyadicC_pos k kQ hlam q.1.1 q.2.1.1 q.2.2.1).le) p)
    fun p ↦ ?_
  by_cases hp : p ∈ regionCSet k kP kQ lam
  · rw [Set.indicator_of_mem hp]; exact ((mem_regionCSet_iff k kP kQ lam p).mp hp).1
  · rw [Set.indicator_of_notMem hp]; exact (dyadicA_pos p.1.1 p.2.1.1 p.2.2.1).le

/-! ### Region I Estimate (`sumRegionA_bound`) -/

private def regionAProfile (k kP kQ : ℕ) (L : ℝ) (n : {n : ℤ // n ≤ 0}) : ℝ :=
  (2 : ℝ) ^ ((n.1 : ℝ) / 2) *
    (2 : ℝ) ^ (-(1 / 2 : ℝ) * max ((L + (kP : ℝ) * n.1) / ((k : ℝ) - kP)) 0) *
    (2 : ℝ) ^ (-(1 / 2 : ℝ) * max ((L + (kQ : ℝ) * n.1) / ((k : ℝ) - kQ)) 0)

private lemma regionAProfile_nonneg (k kP kQ : ℕ) (L : ℝ) (n : {n : ℤ // n ≤ 0}) :
    0 ≤ regionAProfile k kP kQ L n := by rw [regionAProfile]; positivity

private lemma regionAProfile_le_base (k kP kQ : ℕ) (L : ℝ) (n : {n : ℤ // n ≤ 0}) :
    regionAProfile k kP kQ L n ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * (n.1 : ℝ)) := by
  rw [regionAProfile]
  have hm1 : (2 : ℝ) ^ (-(1 / 2 : ℝ) * max ((L + (kP : ℝ) * n.1) / ((k : ℝ) - kP)) 0) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (le_max_right _ _))
  have hm2 : (2 : ℝ) ^ (-(1 / 2 : ℝ) * max ((L + (kQ : ℝ) * n.1) / ((k : ℝ) - kQ)) 0) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (le_max_right _ _))
  calc
    _ ≤ (2 : ℝ) ^ ((n.1 : ℝ) / 2) * 1 * 1 := by gcongr
    _ = (2 : ℝ) ^ ((1 / 2 : ℝ) * (n.1 : ℝ)) := by rw [mul_one, mul_one]; congr 1; ring

private lemma summable_regionAProfile (k kP kQ : ℕ) (L : ℝ) :
    Summable (regionAProfile k kP kQ L) :=
  (tsum_two_zpow_Iic_pos (by norm_num : (0 : ℝ) < 1 / 2) 0).1.of_nonneg_of_le
    (regionAProfile_nonneg k kP kQ L) (regionAProfile_le_base k kP kQ L)

private lemma regionA_spatial_reduction {k kP kQ : ℕ} (hPQ : kP < kQ) (hQk : kQ < k)
    {lam : ℝ} (hlam : 0 < lam) :
    sumRegionA k kP kQ lam ≤
      geomConst (1 / 2) ^ 2 * ∑' n : {n : ℤ // n ≤ 0}, regionAProfile k kP kQ (Real.logb 2 lam) n
    := by
  have hkP_sub : (0 : ℝ) < (k : ℝ) - kP := sub_pos.mpr (by exact_mod_cast hPQ.trans hQk)
  have hkQ_sub : (0 : ℝ) < (k : ℝ) - kQ := sub_pos.mpr (by exact_mod_cast hQk)
  have hc0_eq : geomConst (1 / 2) = (2 : ℝ) ^ (1 / 2 : ℝ) / ((2 : ℝ) ^ (1 / 2 : ℝ) - 1) := by
    rw [geomConst]; simp only [show (0 : ℝ) < 1 / 2 by norm_num, ↓reduceIte]
  rw [sumRegionA_def, tsum_triple_cab (summable_regionA k kP kQ lam)]
  have hfiber : ∀ n : {n : ℤ // n ≤ 0},
      (∑' ℓ : {ℓ : ℤ // ℓ ≤ 0}, ∑' m : {m : ℤ // m ≤ 0},
        (regionASet k kP kQ lam).indicator (fun p ↦ dyadicA p.1.1 p.2.1.1 p.2.2.1) (ℓ, m, n)) ≤
      geomConst (1 / 2) ^ 2 * regionAProfile k kP kQ (Real.logb 2 lam) n := by
    intro n
    let Sℓ : Set {ℓ : ℤ // ℓ ≤ 0} := {ℓ | ((k : ℝ) - kP) * ℓ.1 + kP * n.1 ≤ -Real.logb 2 lam}
    let Sm : Set {m : ℤ // m ≤ 0} := {m | ((k : ℝ) - kQ) * m.1 + kQ * n.1 ≤ -Real.logb 2 lam}
    let cQ : ℝ := geomConst (1 / 2) *
      (2 : ℝ) ^ (-(1 / 2 : ℝ) * max ((Real.logb 2 lam + (kQ : ℝ) * n.1) / ((k : ℝ) - kQ)) 0)
    have hinner : ∀ ℓ : {ℓ : ℤ // ℓ ≤ 0},
        (∑' m : {m : ℤ // m ≤ 0},
          (regionASet k kP kQ lam).indicator (fun p ↦ dyadicA p.1.1 p.2.1.1 p.2.2.1) (ℓ, m, n)) ≤
        ((2 : ℝ) ^ ((n.1 : ℝ) / 2) * cQ) *
          Sℓ.indicator (fun ℓ ↦ (2 : ℝ) ^ ((1 / 2 : ℝ) * (ℓ.1 : ℝ))) ℓ := by
      intro ℓ
      by_cases hℓ : ℓ ∈ Sℓ
      · rw [Set.indicator_of_mem hℓ]
        have hrew : (fun m : {m : ℤ // m ≤ 0} ↦
            (regionASet k kP kQ lam).indicator (fun p ↦ dyadicA p.1.1 p.2.1.1 p.2.2.1)
              (ℓ, m, n)) =
            fun m : {m : ℤ // m ≤ 0} ↦
              ((2 : ℝ) ^ ((n.1 : ℝ) / 2) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (ℓ.1 : ℝ))) *
                Sm.indicator (fun m ↦ (2 : ℝ) ^ ((1 / 2 : ℝ) * (m.1 : ℝ))) m := by
          ext m
          by_cases hm : m ∈ Sm
          · have hmem : (ℓ, m, n) ∈ regionASet k kP kQ lam := by
              rw [mem_regionASet_iff, dyadicA_le_dyadicB_iff k kP hlam,
                dyadicA_le_dyadicC_iff k kQ hlam]
              exact ⟨hℓ, hm⟩
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hm, dyadicA_def,
              ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
            congr 1; push_cast; ring
          · have hnmem : (ℓ, m, n) ∉ regionASet k kP kQ lam := by
              rw [mem_regionASet_iff, dyadicA_le_dyadicC_iff k kQ hlam]
              exact fun h ↦ hm h.2
            rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hm, mul_zero]
        rw [hrew, tsum_mul_left]
        have hm_tail := tsum_nonpos_indicator_le_iic_pos Sm (by norm_num : (0 : ℝ) < 1 / 2)
          (-max ((Real.logb 2 lam + (kQ : ℝ) * n.1) / ((k : ℝ) - kQ)) 0) fun m hm ↦ by
            have hm0 : (m.1 : ℝ) ≤ 0 := by exact_mod_cast m.2
            have hm1 : (Real.logb 2 lam + (kQ : ℝ) * n.1) / ((k : ℝ) - kQ) ≤ -(m.1 : ℝ) := by
              rw [div_le_iff₀ hkQ_sub]; linarith [show ((k : ℝ) - kQ) * m.1 + kQ * n.1 ≤
                -Real.logb 2 lam from hm]
            linarith [max_le hm1 (neg_nonneg.mpr hm0)]
        have hm_cQ : geomConst (1 / 2) *
            (2 : ℝ) ^ ((1 / 2 : ℝ) *
              -max ((Real.logb 2 lam + (kQ : ℝ) * n.1) / ((k : ℝ) - kQ)) 0) = cQ := by
          dsimp [cQ]; congr 2; ring
        rw [← hc0_eq, hm_cQ] at hm_tail
        calc
          _ ≤ ((2 : ℝ) ^ ((n.1 : ℝ) / 2) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (ℓ.1 : ℝ))) * cQ :=
            mul_le_mul_of_nonneg_left hm_tail (by positivity)
          _ = ((2 : ℝ) ^ ((n.1 : ℝ) / 2) * cQ) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (ℓ.1 : ℝ)) := by ring
      · rw [Set.indicator_of_notMem hℓ, mul_zero]
        have hzero : ∀ m : {m : ℤ // m ≤ 0},
            (regionASet k kP kQ lam).indicator (fun p ↦ dyadicA p.1.1 p.2.1.1 p.2.2.1)
              (ℓ, m, n) = 0 := fun m ↦ Set.indicator_of_notMem (fun h ↦ hℓ
          ((dyadicA_le_dyadicB_iff k kP hlam _ _ _).mp ((mem_regionASet_iff _ _ _ _ _).mp h).1)) _
        simp only [hzero, tsum_zero, le_rfl]
    have hℓ_sum : Summable (Sℓ.indicator (fun ℓ : {ℓ : ℤ // ℓ ≤ 0} ↦
        (2 : ℝ) ^ ((1 / 2 : ℝ) * (ℓ.1 : ℝ)))) :=
      (tsum_two_zpow_Iic_pos (by norm_num : (0 : ℝ) < 1 / 2) 0).1.of_nonneg_of_le
        (fun ℓ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) ℓ)
        (fun ℓ ↦ Set.indicator_le_self' (fun _ _ ↦ by positivity) ℓ)
    have hℓ_tail := tsum_nonpos_indicator_le_iic_pos Sℓ (by norm_num : (0 : ℝ) < 1 / 2)
      (-max ((Real.logb 2 lam + (kP : ℝ) * n.1) / ((k : ℝ) - kP)) 0) fun ℓ hℓ ↦ by
        have hℓ0 : (ℓ.1 : ℝ) ≤ 0 := by exact_mod_cast ℓ.2
        have hℓ1 : (Real.logb 2 lam + (kP : ℝ) * n.1) / ((k : ℝ) - kP) ≤ -(ℓ.1 : ℝ) := by
          rw [div_le_iff₀ hkP_sub]; linarith [show ((k : ℝ) - kP) * ℓ.1 + kP * n.1 ≤
            -Real.logb 2 lam from hℓ]
        linarith [max_le hℓ1 (neg_nonneg.mpr hℓ0)]
    rw [← hc0_eq] at hℓ_tail
    calc
      _ ≤ ∑' ℓ : {ℓ : ℤ // ℓ ≤ 0},
          ((2 : ℝ) ^ ((n.1 : ℝ) / 2) * cQ) *
            Sℓ.indicator (fun ℓ ↦ (2 : ℝ) ^ ((1 / 2 : ℝ) * (ℓ.1 : ℝ))) ℓ :=
        tsum_le_of_nonneg_of_le
          (fun _ ↦ tsum_nonneg fun _ ↦ Set.indicator_nonneg
            (fun q _ ↦ (dyadicA_pos q.1.1 q.2.1.1 q.2.2.1).le) _)
          hinner (hℓ_sum.mul_left _)
      _ = ((2 : ℝ) ^ ((n.1 : ℝ) / 2) * cQ) *
          ∑' ℓ : {ℓ : ℤ // ℓ ≤ 0}, Sℓ.indicator (fun ℓ ↦ (2 : ℝ) ^ ((1 / 2 : ℝ) * (ℓ.1 : ℝ))) ℓ :=
        tsum_mul_left
      _ ≤ ((2 : ℝ) ^ ((n.1 : ℝ) / 2) * cQ) *
          (geomConst (1 / 2) *
            (2 : ℝ) ^ ((1 / 2 : ℝ) *
              -max ((Real.logb 2 lam + (kP : ℝ) * n.1) / ((k : ℝ) - kP)) 0)) :=
        mul_le_mul_of_nonneg_left hℓ_tail (by dsimp [cQ]; have := geomConst_pos (1 / 2); positivity)
      _ = geomConst (1 / 2) ^ 2 * regionAProfile k kP kQ (Real.logb 2 lam) n := by
        have heq : (1 / 2 : ℝ) * -max ((Real.logb 2 lam + (kP : ℝ) * n.1) / ((k : ℝ) - kP)) 0 =
            -(1 / 2 : ℝ) * max ((Real.logb 2 lam + (kP : ℝ) * n.1) / ((k : ℝ) - kP)) 0 := by ring
        rw [heq]; dsimp [cQ, regionAProfile]; ring
  calc
    _ ≤ ∑' n : {n : ℤ // n ≤ 0},
        geomConst (1 / 2) ^ 2 * regionAProfile k kP kQ (Real.logb 2 lam) n :=
      tsum_le_of_nonneg_of_le
        (fun _ ↦ tsum_nonneg fun _ ↦ tsum_nonneg fun _ ↦
          Set.indicator_nonneg (fun q _ ↦ (dyadicA_pos q.1.1 q.2.1.1 q.2.2.1).le) _)
        hfiber ((summable_regionAProfile k kP kQ _).mul_left _)
    _ = geomConst (1 / 2) ^ 2 *
        ∑' n : {n : ℤ // n ≤ 0}, regionAProfile k kP kQ (Real.logb 2 lam) n := tsum_mul_left

private lemma regionA_range1_bound {k kP kQ : ℕ} (hkP : 1 ≤ kP) (hPQ : kP < kQ) (hQk : kQ < k)
    {lam : ℝ} (hlam : 2 ≤ lam) :
    (∑' n : {n : ℤ // n ≤ 0},
      ({n : {n : ℤ // n ≤ 0} | -Real.logb 2 lam / (kQ : ℝ) ≤ (n.1 : ℝ)}).indicator
        (regionAProfile k kP kQ (Real.logb 2 lam)) n) ≤
      geomConst ((1 / 2 : ℝ) * (1 - (kP : ℝ) / ((k : ℝ) - kP) - (kQ : ℝ) / ((k : ℝ) - kQ))) *
        max (lam ^ (-rho1 k kP kQ) * (Real.log lam) ^ (borderlineAExp k kP kQ))
          (lam ^ (-rho2 k kP kQ)) := by
  have hkP_sub : (0 : ℝ) < (k : ℝ) - kP := sub_pos.mpr (by exact_mod_cast hPQ.trans hQk)
  have hkQ_sub : (0 : ℝ) < (k : ℝ) - kQ := sub_pos.mpr (by exact_mod_cast hQk)
  have hkQ0 : (0 : ℝ) < kQ := by exact_mod_cast Nat.zero_lt_of_lt hPQ
  have hlam0 : 0 < lam := by linarith
  have hL1 : 1 ≤ Real.logb 2 lam := one_le_logb_two hlam
  let S₁ : Set {n : ℤ // n ≤ 0} := {n | -Real.logb 2 lam / (kQ : ℝ) ≤ (n.1 : ℝ)}
  set α₁ : ℝ := (1 / 2 : ℝ) * (1 - (kP : ℝ) / ((k : ℝ) - kP) - (kQ : ℝ) / ((k : ℝ) - kQ))
  have hK_pos : 0 < geomConst α₁ := geomConst_pos α₁
  have hrew : ∀ n : {n : ℤ // n ≤ 0},
      S₁.indicator (regionAProfile k kP kQ (Real.logb 2 lam)) n =
        lam ^ (-rho1 k kP kQ) * S₁.indicator (fun n ↦ (2 : ℝ) ^ (α₁ * (n.1 : ℝ))) n := by
    intro n
    by_cases hn : n ∈ S₁
    · rw [Set.indicator_of_mem hn, Set.indicator_of_mem hn, regionAProfile]
      have hn0 : (n.1 : ℝ) ≤ 0 := by exact_mod_cast n.2
      have hLQ : 0 ≤ Real.logb 2 lam + (kQ : ℝ) * n.1 := by
        have := (div_le_iff₀ hkQ0).mp (by linarith [show -Real.logb 2 lam / (kQ : ℝ) ≤ n.1 from hn]
          : (-Real.logb 2 lam) / (kQ : ℝ) ≤ n.1)
        linarith
      have hLP : 0 ≤ Real.logb 2 lam + (kP : ℝ) * n.1 := by
        have hPQ_r : (kP : ℝ) ≤ kQ := by exact_mod_cast hPQ.le
        linarith [mul_le_mul_of_nonpos_right hPQ_r hn0]
      rw [max_eq_left (div_nonneg hLP hkP_sub.le), max_eq_left (div_nonneg hLQ hkQ_sub.le),
        ← two_rpow_neg_mul_logb hlam0 (rho1 k kP kQ),
        ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1; rw [rho1_def]; dsimp [α₁]; field_simp; ring
    · rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem hn, mul_zero]
  rw [tsum_congr hrew, tsum_mul_left]
  rcases lt_trichotomy α₁ 0 with hneg | hzero | hpos
  · have hsum := tsum_nonpos_indicator_le_rpow_neg S₁ hneg
      (-Real.logb 2 lam / (kQ : ℝ)) 0 (fun n hn ↦ ⟨hn, by exact_mod_cast n.2⟩)
    have hexp : lam ^ (-rho1 k kP kQ) * (2 : ℝ) ^ (α₁ * (-Real.logb 2 lam / (kQ : ℝ))) =
        lam ^ (-rho2 k kP kQ) := by
      rw [← two_rpow_neg_mul_logb hlam0 (rho1 k kP kQ),
        ← two_rpow_neg_mul_logb hlam0 (rho2 k kP kQ), ← Real.rpow_add (by norm_num)]
      congr 1; have hid := rho1_sub_rho2 k kP kQ hPQ hQk
      have hcoef : -rho1 k kP kQ - α₁ / (kQ : ℝ) = -rho2 k kP kQ := by
        have h2 : α₁ / (kQ : ℝ) = -(1 / (2 * (kQ : ℝ)) *
            ((kP : ℝ) / ((k : ℝ) - kP) + (kQ : ℝ) / ((k : ℝ) - kQ) - 1)) := by
          dsimp [α₁]; field_simp; ring
        linarith
      calc
        -rho1 k kP kQ * Real.logb 2 lam + α₁ * (-Real.logb 2 lam / (kQ : ℝ))
          = (-rho1 k kP kQ - α₁ / (kQ : ℝ)) * Real.logb 2 lam := by ring
        _ = -rho2 k kP kQ * Real.logb 2 lam := by rw [hcoef]
    calc
      _ ≤ lam ^ (-rho1 k kP kQ) * (geomConst α₁ *
            (2 : ℝ) ^ (α₁ * (-Real.logb 2 lam / (kQ : ℝ)))) := by
          rw [geomConst_of_neg hneg]; exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = geomConst α₁ * lam ^ (-rho2 k kP kQ) := by
          rw [← mul_assoc, mul_comm _ (geomConst α₁), mul_assoc, hexp]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hK_pos.le
  · have hA : IsBorderlineA k kP kQ := by rw [isBorderlineA_iff]; dsimp [α₁] at hzero; linarith
    have hkQ1 : (1 : ℝ) ≤ kQ := by exact_mod_cast (hkP.trans hPQ.le)
    have h1_sum : (∑' n : {n : ℤ // n ≤ 0},
        S₁.indicator (fun n ↦ (2 : ℝ) ^ (α₁ * (n.1 : ℝ))) n) ≤
        geomConst α₁ * Real.log lam := by
      simp_rw [hzero, zero_mul, Real.rpow_zero]
      have hlen := tsum_nonpos_indicator_one_le S₁ (-Real.logb 2 lam / (kQ : ℝ)) 0
        (fun n hn ↦ ⟨hn, by exact_mod_cast n.2⟩)
      have hdiv : Real.logb 2 lam / (kQ : ℝ) ≤ Real.logb 2 lam := div_le_self (by linarith) hkQ1
      have hsub_eq : 0 - (-Real.logb 2 lam / (kQ : ℝ)) + 1 = Real.logb 2 lam / (kQ : ℝ) + 1 := by
        ring
      have hmax : max 0 (0 - (-Real.logb 2 lam / (kQ : ℝ)) + 1) ≤ 2 * Real.logb 2 lam := by
        rw [hsub_eq]; exact max_le (by linarith) (by linarith)
      rw [geomConst_zero]
      calc
        _ ≤ 2 * Real.logb 2 lam := hlen.trans hmax
        _ ≤ 2 * ((1 / Real.log 2) * Real.log lam) :=
          mul_le_mul_of_nonneg_left (logb_two_le_inv_log_two_mul_log lam) (by norm_num)
        _ = 2 / Real.log 2 * Real.log lam := by ring
    calc
      _ ≤ lam ^ (-rho1 k kP kQ) * (geomConst α₁ * Real.log lam) :=
          mul_le_mul_of_nonneg_left h1_sum (by positivity)
      _ = geomConst α₁ * (lam ^ (-rho1 k kP kQ) * (Real.log lam) ^ (borderlineAExp k kP kQ)) := by
          rw [borderlineAExp_of_pos hA, pow_one]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hK_pos.le
  · have hnA : ¬ IsBorderlineA k kP kQ := by rw [isBorderlineA_iff]; dsimp [α₁] at hpos; linarith
    have hsum := tsum_nonpos_indicator_le_rpow_pos S₁ hpos
      (-Real.logb 2 lam / (kQ : ℝ)) 0 (fun n hn ↦ ⟨hn, by exact_mod_cast n.2⟩)
    rw [mul_zero, Real.rpow_zero] at hsum
    calc
      _ ≤ lam ^ (-rho1 k kP kQ) * (geomConst α₁ * 1) := by
          rw [geomConst_of_pos hpos]; exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = geomConst α₁ * (lam ^ (-rho1 k kP kQ) * (Real.log lam) ^ (borderlineAExp k kP kQ)) := by
          rw [borderlineAExp_of_neg hnA, pow_zero, mul_one]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hK_pos.le

private lemma regionA_range2_bound {k kP kQ : ℕ} (hkP : 1 ≤ kP) (hPQ : kP < kQ) (hQk : kQ < k)
    {lam : ℝ} (hlam : 2 ≤ lam) :
    (∑' n : {n : ℤ // n ≤ 0},
      ({n : {n : ℤ // n ≤ 0} | -Real.logb 2 lam / (kP : ℝ) ≤ (n.1 : ℝ) ∧
        (n.1 : ℝ) ≤ -Real.logb 2 lam / (kQ : ℝ)}).indicator
        (regionAProfile k kP kQ (Real.logb 2 lam)) n) ≤
      geomConst (((k : ℝ) - 2 * kP) / (2 * ((k : ℝ) - kP))) *
        (if k = 2 * kP then lam ^ (-rho3 kP) * Real.log lam
         else max (lam ^ (-rho2 k kP kQ)) (lam ^ (-rho3 kP))) := by
  have hkP_sub : (0 : ℝ) < (k : ℝ) - kP := sub_pos.mpr (by exact_mod_cast hPQ.trans hQk)
  have hkP0 : (0 : ℝ) < kP := by exact_mod_cast hkP
  have hkQ0 : (0 : ℝ) < kQ := by exact_mod_cast Nat.zero_lt_of_lt hPQ
  have hlam0 : 0 < lam := by linarith
  have hL1 : 1 ≤ Real.logb 2 lam := one_le_logb_two hlam
  set α₂ : ℝ := ((k : ℝ) - 2 * kP) / (2 * ((k : ℝ) - kP))
  let S₂ : Set {n : ℤ // n ≤ 0} :=
    {n | -Real.logb 2 lam / (kP : ℝ) ≤ (n.1 : ℝ) ∧ (n.1 : ℝ) ≤ -Real.logb 2 lam / (kQ : ℝ)}
  have hK_pos : 0 < geomConst α₂ := geomConst_pos α₂
  have hle_form : ∀ n : {n : ℤ // n ≤ 0},
      S₂.indicator (regionAProfile k kP kQ (Real.logb 2 lam)) n ≤
        (2 : ℝ) ^ (-Real.logb 2 lam / (2 * ((k : ℝ) - kP))) *
          S₂.indicator (fun n ↦ (2 : ℝ) ^ (α₂ * (n.1 : ℝ))) n := fun n ↦ by
    by_cases hn : n ∈ S₂
    · rw [Set.indicator_of_mem hn, Set.indicator_of_mem hn, regionAProfile]
      have hLP : 0 ≤ Real.logb 2 lam + (kP : ℝ) * n.1 := by
        linarith [(div_le_iff₀ hkP0).mp (by linarith [hn.1] : (-Real.logb 2 lam) / (kP : ℝ) ≤ n.1)]
      have hm2 : (2 : ℝ) ^ (-(1 / 2 : ℝ) *
          max ((Real.logb 2 lam + (kQ : ℝ) * n.1) / ((k : ℝ) - kQ)) 0) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (le_max_right _ _))
      rw [max_eq_left (div_nonneg hLP hkP_sub.le)]
      calc
        _ ≤ (2 : ℝ) ^ ((n.1 : ℝ) / 2) *
            (2 : ℝ) ^ (-(1 / 2 : ℝ) * ((Real.logb 2 lam + (kP : ℝ) * n.1) / ((k : ℝ) - kP))) *
              1 := by gcongr
        _ = (2 : ℝ) ^ (-Real.logb 2 lam / (2 * ((k : ℝ) - kP))) * (2 : ℝ) ^ (α₂ * (n.1 : ℝ)) := by
            rw [mul_one, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
            congr 1; dsimp [α₂]; field_simp; ring
    · rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem hn, mul_zero]
  have hsum_S2 := (tsum_nonpos_indicator_le_sum_Icc S₂ (fun j ↦ (2 : ℝ) ^ (α₂ * (j : ℝ)))
    (fun _ ↦ by positivity) (Int.ceil (-Real.logb 2 lam / (kP : ℝ)))
    (Int.floor (-Real.logb 2 lam / (kQ : ℝ)))
    (fun n hn ↦ ⟨Int.ceil_le.mpr hn.1, Int.le_floor.mpr hn.2⟩)).1
  have h1 := tsum_le_of_nonneg_of_le
    (fun n ↦ Set.indicator_nonneg (fun q _ ↦ regionAProfile_nonneg _ _ _ _ q) n)
    hle_form (hsum_S2.mul_left _)
  rw [tsum_mul_left] at h1
  split_ifs with h2k
  · have hα0 : α₂ = 0 := by
      dsimp [α₂]
      have hk_r : (k : ℝ) = 2 * kP := by exact_mod_cast h2k
      rw [hk_r, sub_self, zero_div]
    simp_rw [hα0, zero_mul, Real.rpow_zero] at h1
    have hlen := tsum_nonpos_indicator_one_le S₂ (-Real.logb 2 lam / (kP : ℝ))
      (-Real.logb 2 lam / (kQ : ℝ)) (fun _ h ↦ h)
    have hdivP : Real.logb 2 lam / (kP : ℝ) ≤ Real.logb 2 lam :=
      div_le_self (by linarith) (by exact_mod_cast hkP)
    have hdivQ : 0 ≤ Real.logb 2 lam / (kQ : ℝ) := div_nonneg (by linarith) hkQ0.le
    have hsub_eq : -Real.logb 2 lam / (kQ : ℝ) - (-Real.logb 2 lam / (kP : ℝ)) + 1 =
        Real.logb 2 lam / (kP : ℝ) - Real.logb 2 lam / (kQ : ℝ) + 1 := by ring
    have hmax : max 0 (-Real.logb 2 lam / (kQ : ℝ) - (-Real.logb 2 lam / (kP : ℝ)) + 1) ≤
        2 * Real.logb 2 lam := by rw [hsub_eq]; exact max_le (by linarith) (by linarith)
    have hpref : (2 : ℝ) ^ (-Real.logb 2 lam / (2 * ((k : ℝ) - kP))) = lam ^ (-rho3 kP) := by
      rw [← two_rpow_neg_mul_logb hlam0 (rho3 kP)]; congr 1
      have hk_eq : (k : ℝ) = 2 * kP := by exact_mod_cast h2k
      rw [hk_eq, rho3_def]; field_simp; ring
    calc
      _ ≤ lam ^ (-rho3 kP) * (2 * Real.logb 2 lam) := by
        rw [← hpref]; exact h1.trans (mul_le_mul_of_nonneg_left (hlen.trans hmax) (by positivity))
      _ ≤ lam ^ (-rho3 kP) * (geomConst α₂ * Real.log lam) := by
        rw [hα0, geomConst_zero]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc
          2 * Real.logb 2 lam ≤ 2 * ((1 / Real.log 2) * Real.log lam) :=
            mul_le_mul_of_nonneg_left (logb_two_le_inv_log_two_mul_log lam) (by norm_num)
          _ = 2 / Real.log 2 * Real.log lam := by ring
      _ = geomConst α₂ * (lam ^ (-rho3 kP) * Real.log lam) := by ring
  · rcases Nat.lt_or_gt_of_ne h2k with hlt | hgt
    · have hneg : α₂ < 0 := by
        dsimp [α₂]; have : (k : ℝ) < 2 * kP := by exact_mod_cast hlt
        exact div_neg_of_neg_of_pos (by linarith) (by positivity)
      have hsum := tsum_nonpos_indicator_le_rpow_neg S₂ hneg
        (-Real.logb 2 lam / (kP : ℝ)) (-Real.logb 2 lam / (kQ : ℝ)) (fun _ h ↦ h)
      have hexp : (2 : ℝ) ^ (-Real.logb 2 lam / (2 * ((k : ℝ) - kP))) *
          (2 : ℝ) ^ (α₂ * (-Real.logb 2 lam / (kP : ℝ))) = lam ^ (-rho3 kP) := by
        rw [← Real.rpow_add (by norm_num), ← two_rpow_neg_mul_logb hlam0 (rho3 kP)]
        congr 1; rw [rho3_def]; dsimp [α₂]; field_simp; ring
      calc
        _ ≤ (2 : ℝ) ^ (-Real.logb 2 lam / (2 * ((k : ℝ) - kP))) *
            (geomConst α₂ * (2 : ℝ) ^ (α₂ * (-Real.logb 2 lam / (kP : ℝ)))) := by
          rw [geomConst_of_neg hneg]
          exact h1.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
        _ = geomConst α₂ * lam ^ (-rho3 kP) := by
          rw [← mul_assoc, mul_comm _ (geomConst α₂), mul_assoc, hexp]
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hK_pos.le
    · have hpos : 0 < α₂ := by
        dsimp [α₂]; have : (2 * kP : ℝ) < k := by exact_mod_cast hgt
        exact div_pos (by linarith) (by positivity)
      have hsum := tsum_nonpos_indicator_le_rpow_pos S₂ hpos
        (-Real.logb 2 lam / (kP : ℝ)) (-Real.logb 2 lam / (kQ : ℝ)) (fun _ h ↦ h)
      have hexp : (2 : ℝ) ^ (-Real.logb 2 lam / (2 * ((k : ℝ) - kP))) *
          (2 : ℝ) ^ (α₂ * (-Real.logb 2 lam / (kQ : ℝ))) = lam ^ (-rho2 k kP kQ) := by
        rw [← Real.rpow_add (by norm_num), ← two_rpow_neg_mul_logb hlam0 (rho2 k kP kQ)]
        congr 1; rw [rho2_def]; dsimp [α₂]; field_simp; ring
      calc
        _ ≤ (2 : ℝ) ^ (-Real.logb 2 lam / (2 * ((k : ℝ) - kP))) *
            (geomConst α₂ * (2 : ℝ) ^ (α₂ * (-Real.logb 2 lam / (kQ : ℝ)))) := by
          rw [geomConst_of_pos hpos]
          exact h1.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
        _ = geomConst α₂ * lam ^ (-rho2 k kP kQ) := by
          rw [← mul_assoc, mul_comm _ (geomConst α₂), mul_assoc, hexp]
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hK_pos.le

/-- Upper bound for the Region I partial sum $S_A(\lambda)$. -/
theorem sumRegionA_bound {k kP kQ : ℕ} (hk : 3 ≤ k) (hkP : 1 ≤ kP)
    (hPQ : kP < kQ) (hQk : kQ < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 2 ≤ lam →
      sumRegionA k kP kQ lam ≤
        if k = 2 * kP then C * lam ^ (-rho3 kP) * Real.log lam
        else C * max (lam ^ (-rho1 k kP kQ) * (Real.log lam) ^ (borderlineAExp k kP kQ))
          (max (lam ^ (-rho2 k kP kQ)) (lam ^ (-rho3 kP))) := by
  have _ := hk
  set α₁ : ℝ := (1 / 2 : ℝ) * (1 - (kP : ℝ) / ((k : ℝ) - kP) - (kQ : ℝ) / ((k : ℝ) - kQ))
  set α₂ : ℝ := ((k : ℝ) - 2 * kP) / (2 * ((k : ℝ) - kP))
  have hc0_pos : 0 < geomConst (1 / 2) := geomConst_pos _
  have hK1_pos : 0 < geomConst α₁ := geomConst_pos _
  have hK2_pos : 0 < geomConst α₂ := geomConst_pos _
  set Mlog : ℝ := max 1 (1 / Real.log 2)
  have hMlog_pos : 0 < Mlog := lt_max_of_lt_left zero_lt_one
  refine ⟨geomConst (1 / 2) ^ 2 * (geomConst α₁ + geomConst α₂ + geomConst (1 / 2)) * Mlog,
    by positivity, fun lam hlam ↦ ?_⟩
  have hlam0 : 0 < lam := by linarith
  have hprof_sum := summable_regionAProfile k kP kQ (Real.logb 2 lam)
  let S₁ : Set {n : ℤ // n ≤ 0} := {n | -Real.logb 2 lam / (kQ : ℝ) ≤ (n.1 : ℝ)}
  let S₂ : Set {n : ℤ // n ≤ 0} :=
    {n | -Real.logb 2 lam / (kP : ℝ) ≤ (n.1 : ℝ) ∧ (n.1 : ℝ) ≤ -Real.logb 2 lam / (kQ : ℝ)}
  let S₃ : Set {n : ℤ // n ≤ 0} := {n | (n.1 : ℝ) ≤ -Real.logb 2 lam / (kP : ℝ)}
  let g₁ := S₁.indicator (regionAProfile k kP kQ (Real.logb 2 lam))
  let g₂ := S₂.indicator (regionAProfile k kP kQ (Real.logb 2 lam))
  let g₃ := S₃.indicator (regionAProfile k kP kQ (Real.logb 2 lam))
  have hg₁_sum : Summable g₁ := hprof_sum.of_nonneg_of_le
    (fun n ↦ Set.indicator_nonneg (fun q _ ↦ regionAProfile_nonneg _ _ _ _ q) n)
    (fun n ↦ Set.indicator_le_self' (fun q _ ↦ regionAProfile_nonneg _ _ _ _ q) n)
  have hg₂_sum : Summable g₂ := hprof_sum.of_nonneg_of_le
    (fun n ↦ Set.indicator_nonneg (fun q _ ↦ regionAProfile_nonneg _ _ _ _ q) n)
    (fun n ↦ Set.indicator_le_self' (fun q _ ↦ regionAProfile_nonneg _ _ _ _ q) n)
  have hg₃_sum : Summable g₃ := hprof_sum.of_nonneg_of_le
    (fun n ↦ Set.indicator_nonneg (fun q _ ↦ regionAProfile_nonneg _ _ _ _ q) n)
    (fun n ↦ Set.indicator_le_self' (fun q _ ↦ regionAProfile_nonneg _ _ _ _ q) n)
  have hg_split : (∑' n, regionAProfile k kP kQ (Real.logb 2 lam) n) ≤
      (∑' n, g₁ n) + (∑' n, g₂ n) + (∑' n, g₃ n) := by
    rw [← Summable.tsum_add hg₁_sum hg₂_sum, ← Summable.tsum_add (hg₁_sum.add hg₂_sum) hg₃_sum]
    refine hprof_sum.tsum_le_tsum (fun n ↦ ?_) ((hg₁_sum.add hg₂_sum).add hg₃_sum)
    have hg1_nn : 0 ≤ g₁ n := Set.indicator_nonneg (fun q _ ↦ regionAProfile_nonneg _ _ _ _ q) n
    have hg2_nn : 0 ≤ g₂ n := Set.indicator_nonneg (fun q _ ↦ regionAProfile_nonneg _ _ _ _ q) n
    have hg3_nn : 0 ≤ g₃ n := Set.indicator_nonneg (fun q _ ↦ regionAProfile_nonneg _ _ _ _ q) n
    by_cases h1 : n ∈ S₁
    · have eq1 : g₁ n = regionAProfile k kP kQ (Real.logb 2 lam) n := Set.indicator_of_mem h1 _
      linarith
    · by_cases h2 : -Real.logb 2 lam / (kP : ℝ) ≤ (n.1 : ℝ)
      · have hm2 : n ∈ S₂ := ⟨h2, le_of_not_ge h1⟩
        have eq2 : g₂ n = regionAProfile k kP kQ (Real.logb 2 lam) n := Set.indicator_of_mem hm2 _
        linarith
      · have hm3 : n ∈ S₃ := le_of_not_ge h2
        have eq3 : g₃ n = regionAProfile k kP kQ (Real.logb 2 lam) n := Set.indicator_of_mem hm3 _
        linarith
  have hg₃_bound : ∑' n, g₃ n ≤ geomConst (1 / 2) * lam ^ (-rho3 kP) := by
    have hrhs_sum : Summable (S₃.indicator (fun n : {n : ℤ // n ≤ 0} ↦
        (2 : ℝ) ^ ((1 / 2 : ℝ) * (n.1 : ℝ)))) :=
      (tsum_two_zpow_Iic_pos (by norm_num : (0 : ℝ) < 1 / 2) 0).1.of_nonneg_of_le
        (fun n ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) n)
        (fun n ↦ Set.indicator_le_self' (fun _ _ ↦ by positivity) n)
    calc
      ∑' n, g₃ n
        ≤ ∑' n : {n : ℤ // n ≤ 0}, S₃.indicator (fun n ↦ (2 : ℝ) ^ ((1 / 2 : ℝ) * (n.1 : ℝ))) n :=
          hg₃_sum.tsum_le_tsum
            (fun n ↦ Set.indicator_le_indicator (regionAProfile_le_base _ _ _ _ n)) hrhs_sum
      _ ≤ geomConst (1 / 2) * (2 : ℝ) ^ ((1 / 2 : ℝ) * (-Real.logb 2 lam / (kP : ℝ))) := by
          rw [geomConst_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          exact tsum_nonpos_indicator_le_iic_pos S₃ (by norm_num : (0 : ℝ) < 1 / 2)
            (-Real.logb 2 lam / (kP : ℝ)) (fun _ h ↦ h)
      _ = geomConst (1 / 2) * lam ^ (-rho3 kP) := by
          congr 1; rw [← two_rpow_neg_mul_logb hlam0 (rho3 kP)]; congr 1; rw [rho3_def]; ring
  have hg₁_bound : ∑' n, g₁ n ≤ geomConst α₁ *
      max (lam ^ (-rho1 k kP kQ) * (Real.log lam) ^ (borderlineAExp k kP kQ))
        (lam ^ (-rho2 k kP kQ)) := regionA_range1_bound hkP hPQ hQk hlam
  have hg₂_bound : ∑' n, g₂ n ≤ geomConst α₂ *
      (if k = 2 * kP then lam ^ (-rho3 kP) * Real.log lam
       else max (lam ^ (-rho2 k kP kQ)) (lam ^ (-rho3 kP))) :=
    regionA_range2_bound hkP hPQ hQk hlam
  have hred := regionA_spatial_reduction hPQ hQk hlam0
  have h1_Mlog : 1 ≤ Mlog := le_max_left _ _
  by_cases h2k : k = 2 * kP
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h2k)]
    rw [ite_eq_left_of_eq_true _ _ (eq_true h2k)] at hg₂_bound
    have hnA : ¬ IsBorderlineA k kP kQ := not_isBorderlineA_of_le_two_mul hPQ hQk h2k.le
    have hrStar := rhoStar_eq_rho3_of_le_two_mul hkP hPQ hQk h2k.le
    have hlam1 : 1 ≤ lam := by linarith
    have hpow1 : lam ^ (-rho1 k kP kQ) ≤ lam ^ (-rho3 kP) :=
      Real.rpow_le_rpow_of_exponent_le hlam1 (neg_le_neg (hrStar ▸ rhoStar_le_rho1 k kP kQ))
    have hpow2 : lam ^ (-rho2 k kP kQ) ≤ lam ^ (-rho3 kP) :=
      Real.rpow_le_rpow_of_exponent_le hlam1 (neg_le_neg (hrStar ▸ rhoStar_le_rho2 k kP kQ))
    have hlog1 := one_le_const_mul_log_pow hlam (le_rfl : 1 ≤ 1)
    rw [pow_one] at hlog1
    have hlog_nn : 0 ≤ Real.log lam := (Real.log_pos (by linarith)).le
    have hg₁_2k : ∑' n, g₁ n ≤ geomConst α₁ * Mlog * lam ^ (-rho3 kP) * Real.log lam := by
      have hmax_le : max (lam ^ (-rho1 k kP kQ) * (Real.log lam) ^ (borderlineAExp k kP kQ))
          (lam ^ (-rho2 k kP kQ)) ≤ lam ^ (-rho3 kP) := by
        rw [borderlineAExp_of_neg hnA, pow_zero, mul_one]; exact max_le hpow1 hpow2
      calc
        ∑' n, g₁ n ≤ geomConst α₁ * lam ^ (-rho3 kP) :=
          hg₁_bound.trans (mul_le_mul_of_nonneg_left hmax_le hK1_pos.le)
        _ ≤ geomConst α₁ * lam ^ (-rho3 kP) * (Mlog * Real.log lam) :=
          le_mul_of_one_le_right (by positivity) hlog1
        _ = geomConst α₁ * Mlog * lam ^ (-rho3 kP) * Real.log lam := by ring
    have hg₂_2k : ∑' n, g₂ n ≤ geomConst α₂ * Mlog * lam ^ (-rho3 kP) * Real.log lam := by
      calc
        ∑' n, g₂ n ≤ geomConst α₂ * 1 * (lam ^ (-rho3 kP) * Real.log lam) := by linarith [hg₂_bound]
        _ ≤ geomConst α₂ * Mlog * (lam ^ (-rho3 kP) * Real.log lam) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_Mlog hK2_pos.le)
            (mul_nonneg (by positivity) hlog_nn)
        _ = geomConst α₂ * Mlog * lam ^ (-rho3 kP) * Real.log lam := by ring
    have hg₃_2k : ∑' n, g₃ n ≤ geomConst (1 / 2) * Mlog * lam ^ (-rho3 kP) * Real.log lam := by
      calc
        ∑' n, g₃ n ≤ geomConst (1 / 2) * lam ^ (-rho3 kP) := hg₃_bound
        _ ≤ geomConst (1 / 2) * lam ^ (-rho3 kP) * (Mlog * Real.log lam) :=
          le_mul_of_one_le_right (by positivity) hlog1
        _ = geomConst (1 / 2) * Mlog * lam ^ (-rho3 kP) * Real.log lam := by ring
    calc
      sumRegionA k kP kQ lam
        ≤ geomConst (1 / 2) ^ 2 * ((∑' n, g₁ n) + (∑' n, g₂ n) + (∑' n, g₃ n)) :=
          hred.trans (mul_le_mul_of_nonneg_left hg_split (by positivity))
      _ ≤ geomConst (1 / 2) ^ 2 *
            (geomConst α₁ * Mlog * lam ^ (-rho3 kP) * Real.log lam +
              geomConst α₂ * Mlog * lam ^ (-rho3 kP) * Real.log lam +
              geomConst (1 / 2) * Mlog * lam ^ (-rho3 kP) * Real.log lam) := by gcongr
      _ = _ := by ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h2k)]
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2k)] at hg₂_bound
    set RHS : ℝ := max (lam ^ (-rho1 k kP kQ) * (Real.log lam) ^ (borderlineAExp k kP kQ))
      (max (lam ^ (-rho2 k kP kQ)) (lam ^ (-rho3 kP)))
    have hg₁_ne : ∑' n, g₁ n ≤ geomConst α₁ * RHS :=
      hg₁_bound.trans (mul_le_mul_of_nonneg_left
        (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))) hK1_pos.le)
    have hg₂_ne : ∑' n, g₂ n ≤ geomConst α₂ * RHS :=
      hg₂_bound.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hK2_pos.le)
    have hg₃_ne : ∑' n, g₃ n ≤ geomConst (1 / 2) * RHS :=
      hg₃_bound.trans (mul_le_mul_of_nonneg_left
        ((le_max_right _ _).trans (le_max_right _ _)) hc0_pos.le)
    have hRHS_nn : 0 ≤ RHS := le_trans (by positivity) ((le_max_right _ _).trans (le_max_right _ _))
    calc
      sumRegionA k kP kQ lam
        ≤ geomConst (1 / 2) ^ 2 * ((∑' n, g₁ n) + (∑' n, g₂ n) + (∑' n, g₃ n)) :=
          hred.trans (mul_le_mul_of_nonneg_left hg_split (by positivity))
      _ ≤ geomConst (1 / 2) ^ 2 *
            (geomConst α₁ * RHS + geomConst α₂ * RHS + geomConst (1 / 2) * RHS) := by gcongr
      _ = geomConst (1 / 2) ^ 2 * (geomConst α₁ + geomConst α₂ + geomConst (1 / 2)) * 1 * RHS := by
          ring
      _ ≤ geomConst (1 / 2) ^ 2 * (geomConst α₁ + geomConst α₂ + geomConst (1 / 2)) * Mlog * RHS :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_Mlog (by positivity)) hRHS_nn

/-! ### Region III Estimate (`sumRegionC_bound`) -/

/-- Upper bound for the Region III partial sum $S_C(\lambda)$. -/
theorem sumRegionC_bound {k kP kQ : ℕ} (hk : 3 ≤ k) (hkP : 1 ≤ kP)
    (hPQ : kP < kQ) (hQk : kQ < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 2 ≤ lam →
      sumRegionC k kP kQ lam ≤
        C * max (lam ^ (-rho1 k kP kQ) * (Real.log lam) ^ (borderlineAExp k kP kQ))
          (lam ^ (-rho2 k kP kQ)) := by
  have _ := hk
  have hkP_sub : (0 : ℝ) < (k : ℝ) - kP := sub_pos.mpr (by exact_mod_cast hPQ.trans hQk)
  have hkQ_sub : (0 : ℝ) < (k : ℝ) - kQ := sub_pos.mpr (by exact_mod_cast hQk)
  have hkQ0 : (0 : ℝ) < kQ := by exact_mod_cast Nat.zero_lt_of_lt hPQ
  have hβ_pos : 0 < betaExp k kP kQ := betaExp_pos hkP hPQ hQk
  have hc0_pos : 0 < geomConst (1 / 2) := geomConst_pos _
  have hcβ_pos : 0 < geomConst (-betaExp k kP kQ) := geomConst_pos _
  have hKθ_pos : 0 < geomConst (thetaExp k kP kQ) := geomConst_pos _
  have hc0_eq := geomConst_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have hcβ_eq := geomConst_of_neg (neg_lt_zero.mpr hβ_pos)
  refine ⟨geomConst (1 / 2) * geomConst (-betaExp k kP kQ) * geomConst (thetaExp k kP kQ),
    by positivity, fun lam hlam ↦ ?_⟩
  have hlam0 : 0 < lam := by linarith
  rw [sumRegionC_def, tsum_triple_bca (summable_regionC k kP kQ hlam0)]
  set a_m : ℝ := (1 / 2 : ℝ) - ((k : ℝ) - kP - 1) / (2 * ((k : ℝ) - kP)) * ((k : ℝ) - kQ)
  let Sn (m : {m : ℤ // m ≤ 0}) : Set {n : ℤ // n ≤ 0} :=
    {n | -Real.logb 2 lam ≤ ((k : ℝ) - kQ) * m.1 + (kQ : ℝ) * n.1}
  let Sm : Set {m : ℤ // m ≤ 0} := {m | -Real.logb 2 lam / ((k : ℝ) - kQ) ≤ (m.1 : ℝ)}
  -- Step 1: sum over ℓ (equivalent to u = -ℓ ≥ ((k - kQ)v + (kQ - kP)w) / (k - kP))
  have h_u_sum : ∀ (m : {m : ℤ // m ≤ 0}) (n : {n : ℤ // n ≤ 0}),
      (∑' ℓ : {ℓ : ℤ // ℓ ≤ 0},
        (regionCSet k kP kQ lam).indicator
          (fun p ↦ dyadicC k kQ lam p.1.1 p.2.1.1 p.2.2.1) (ℓ, m, n)) ≤
      ((geomConst (1 / 2) * (2 : ℝ) ^ (-Real.logb 2 lam / 2) * (2 : ℝ) ^ (a_m * m.1)) *
        (Sn m).indicator (fun n ↦ (2 : ℝ) ^ (-betaExp k kP kQ * n.1)) n) := by
    intro m n
    by_cases hCA : n ∈ Sn m
    · rw [Set.indicator_of_mem hCA]
      let Sℓ : Set {ℓ : ℤ // ℓ ≤ 0} :=
        {ℓ | ((k : ℝ) - kP) * ℓ.1 ≤ ((k : ℝ) - kQ) * m.1 + ((kQ : ℝ) - kP) * n.1}
      have hrew : (fun ℓ : {ℓ : ℤ // ℓ ≤ 0} ↦
          (regionCSet k kP kQ lam).indicator
            (fun p ↦ dyadicC k kQ lam p.1.1 p.2.1.1 p.2.2.1) (ℓ, m, n)) =
          fun ℓ : {ℓ : ℤ // ℓ ≤ 0} ↦
            (2 : ℝ) ^ ((-Real.logb 2 lam - ((k : ℝ) - kQ - 1) * m.1 - ((kQ : ℝ) - 1) * n.1) / 2) *
              Sℓ.indicator (fun ℓ ↦ (2 : ℝ) ^ ((1 / 2 : ℝ) * (ℓ.1 : ℝ))) ℓ := by
        ext ℓ
        by_cases hCB : ℓ ∈ Sℓ
        · have hmem : (ℓ, m, n) ∈ regionCSet k kP kQ lam := by
            rw [mem_regionCSet_iff, dyadicC_le_dyadicA_iff k kQ hlam0,
              dyadicC_le_dyadicB_iff k kP kQ hlam0]
            exact ⟨hCA, hCB⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hCB, dyadicC_eq_rpow k kQ hlam0,
            ← Real.rpow_add (by norm_num)]
          congr 1; ring
        · have hnmem : (ℓ, m, n) ∉ regionCSet k kP kQ lam := by
            rw [mem_regionCSet_iff, dyadicC_le_dyadicB_iff k kP kQ hlam0]
            exact fun h ↦ hCB h.2
          rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hCB, mul_zero]
      rw [hrew, tsum_mul_left]
      have htail := tsum_nonpos_indicator_le_iic_pos Sℓ (by norm_num : (0 : ℝ) < 1 / 2)
        ((((k : ℝ) - kQ) * m.1 + ((kQ : ℝ) - kP) * n.1) / ((k : ℝ) - kP))
        (fun ℓ hℓ ↦ (le_div_iff₀ hkP_sub).mpr (by linarith [show ((k : ℝ) - kP) * ℓ.1 ≤
          ((k : ℝ) - kQ) * m.1 + ((kQ : ℝ) - kP) * n.1 from hℓ]))
      rw [← hc0_eq] at htail
      calc
        _ ≤ (2 : ℝ) ^ ((-Real.logb 2 lam - ((k : ℝ) - kQ - 1) * m.1 - ((kQ : ℝ) - 1) * n.1) / 2) *
            (geomConst (1 / 2) * (2 : ℝ) ^ ((1 / 2 : ℝ) *
              ((((k : ℝ) - kQ) * m.1 + ((kQ : ℝ) - kP) * n.1) / ((k : ℝ) - kP)))) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
        _ = geomConst (1 / 2) *
            ((2 : ℝ) ^ ((-Real.logb 2 lam - ((k : ℝ) - kQ - 1) * m.1 - ((kQ : ℝ) - 1) * n.1) / 2) *
              (2 : ℝ) ^ ((1 / 2 : ℝ) *
                ((((k : ℝ) - kQ) * m.1 + ((kQ : ℝ) - kP) * n.1) / ((k : ℝ) - kP)))) := by ring
        _ = _ := by
          rw [← Real.rpow_add (by norm_num)]
          have hexp : (-Real.logb 2 lam - ((k : ℝ) - kQ - 1) * m.1 - ((kQ : ℝ) - 1) * n.1) / 2 +
              (1 / 2 : ℝ) * ((((k : ℝ) - kQ) * m.1 + ((kQ : ℝ) - kP) * n.1) / ((k : ℝ) - kP)) =
              -Real.logb 2 lam / 2 + a_m * m.1 + (-betaExp k kP kQ * n.1) := by
            rw [betaExp_def]; dsimp [a_m]; field_simp; ring
          rw [hexp, Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]; ring
    · rw [Set.indicator_of_notMem hCA, mul_zero]
      have hzero : ∀ ℓ : {ℓ : ℤ // ℓ ≤ 0},
          (regionCSet k kP kQ lam).indicator
            (fun p ↦ dyadicC k kQ lam p.1.1 p.2.1.1 p.2.2.1) (ℓ, m, n) = 0 := fun ℓ ↦
        Set.indicator_of_notMem (fun h ↦ hCA
          ((dyadicC_le_dyadicA_iff k kQ hlam0 _ _ _).mp ((mem_regionCSet_iff _ _ _ _ _).mp h).1)) _
      simp only [hzero, tsum_zero, le_rfl]
  have h_w_sum : ∀ m : {m : ℤ // m ≤ 0},
      (∑' n : {n : ℤ // n ≤ 0}, ∑' ℓ : {ℓ : ℤ // ℓ ≤ 0},
        (regionCSet k kP kQ lam).indicator
          (fun p ↦ dyadicC k kQ lam p.1.1 p.2.1.1 p.2.2.1) (ℓ, m, n)) ≤
      (geomConst (1 / 2) * geomConst (-betaExp k kP kQ) * lam ^ (-rho2 k kP kQ)) *
        Sm.indicator (fun m ↦ (2 : ℝ) ^ (thetaExp k kP kQ * (m.1 : ℝ))) m := fun m ↦ by
    by_cases hm : m ∈ Sm
    · rw [Set.indicator_of_mem hm]
      have hsupp_n : ∀ n ∈ Sn m,
          -(Real.logb 2 lam + ((k : ℝ) - kQ) * m.1) / (kQ : ℝ) ≤ (n.1 : ℝ) ∧ (n.1 : ℝ) ≤ 0 :=
        fun n hn ↦ ⟨(div_le_iff₀ hkQ0).mpr (by linarith [show -Real.logb 2 lam ≤
          ((k : ℝ) - kQ) * m.1 + (kQ : ℝ) * n.1 from hn]), by exact_mod_cast n.2⟩
      have hfin := (tsum_nonpos_indicator_le_sum_Icc (Sn m)
        (fun j ↦ (2 : ℝ) ^ (-betaExp k kP kQ * (j : ℝ))) (fun _ ↦ by positivity)
        (Int.ceil (-(Real.logb 2 lam + ((k : ℝ) - kQ) * m.1) / (kQ : ℝ))) (0 : ℤ)
        (fun n hn ↦ ⟨Int.ceil_le.mpr (hsupp_n n hn).1, n.2⟩)).1
      have h1 := tsum_le_of_nonneg_of_le
        (fun _ ↦ tsum_nonneg fun _ ↦ Set.indicator_nonneg
          (fun q _ ↦ (dyadicC_pos k kQ hlam0 q.1.1 q.2.1.1 q.2.2.1).le) _)
        (h_u_sum m) (hfin.mul_left _)
      rw [tsum_mul_left] at h1
      have hn_geom := tsum_nonpos_indicator_le_rpow_neg (Sn m) (neg_lt_zero.mpr hβ_pos)
        (-(Real.logb 2 lam + ((k : ℝ) - kQ) * m.1) / (kQ : ℝ)) 0 hsupp_n
      rw [← hcβ_eq] at hn_geom
      calc
        _ ≤ (geomConst (1 / 2) * (2 : ℝ) ^ (-Real.logb 2 lam / 2) * (2 : ℝ) ^ (a_m * m.1)) *
            (geomConst (-betaExp k kP kQ) * (2 : ℝ) ^ (-betaExp k kP kQ *
              (-(Real.logb 2 lam + ((k : ℝ) - kQ) * m.1) / (kQ : ℝ)))) :=
          h1.trans (mul_le_mul_of_nonneg_left hn_geom (by positivity))
        _ = geomConst (1 / 2) * geomConst (-betaExp k kP kQ) *
            ((2 : ℝ) ^ (-Real.logb 2 lam / 2) * (2 : ℝ) ^ (a_m * m.1) *
              (2 : ℝ) ^ (-betaExp k kP kQ *
                (-(Real.logb 2 lam + ((k : ℝ) - kQ) * m.1) / (kQ : ℝ)))) := by ring
        _ = _ := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          have hcomb : -Real.logb 2 lam / 2 + a_m * m.1 +
              -betaExp k kP kQ * (-(Real.logb 2 lam + ((k : ℝ) - kQ) * m.1) / (kQ : ℝ)) =
              (-rho2 k kP kQ * Real.logb 2 lam) + (thetaExp k kP kQ * (m.1 : ℝ)) := by
            have hlin : -Real.logb 2 lam / 2 + a_m * m.1 +
                -betaExp k kP kQ * (-(Real.logb 2 lam + ((k : ℝ) - kQ) * m.1) / (kQ : ℝ)) =
                (-(1 / 2 : ℝ) + betaExp k kP kQ / (kQ : ℝ)) * Real.logb 2 lam +
                  (a_m + betaExp k kP kQ / (kQ : ℝ) * ((k : ℝ) - kQ)) * m.1 := by ring
            rw [hlin, neg_half_add_betaExp_div_eq_neg_rho2 hPQ hQk]
            dsimp [a_m]; rw [regionBC_m_exp_eq_thetaExp hPQ hQk]
          rw [hcomb, Real.rpow_add (by norm_num), two_rpow_neg_mul_logb hlam0 (rho2 k kP kQ)]
          ring
    · rw [Set.indicator_of_notMem hm, mul_zero]
      have hzero : ∀ n : {n : ℤ // n ≤ 0}, (∑' ℓ : {ℓ : ℤ // ℓ ≤ 0},
          (regionCSet k kP kQ lam).indicator
            (fun p ↦ dyadicC k kQ lam p.1.1 p.2.1.1 p.2.2.1) (ℓ, m, n)) = 0 := fun n ↦ by
        have hnCA : n ∉ Sn m := fun hn ↦ by
          have hm_lt := (lt_div_iff₀ hkQ_sub).mp
            (by linarith [show ¬ -Real.logb 2 lam / ((k : ℝ) - kQ) ≤ m.1 from hm] :
              (m.1 : ℝ) < (-Real.logb 2 lam) / ((k : ℝ) - kQ))
          have hn_le : (kQ : ℝ) * n.1 ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hkQ0.le (by exact_mod_cast n.2)
          linarith [show -Real.logb 2 lam ≤ ((k : ℝ) - kQ) * m.1 + (kQ : ℝ) * n.1 from hn]
        have hle0 := h_u_sum m n
        rw [Set.indicator_of_notMem hnCA, mul_zero] at hle0
        exact le_antisymm hle0 (tsum_nonneg fun _ ↦ Set.indicator_nonneg
          (fun q _ ↦ (dyadicC_pos k kQ hlam0 q.1.1 q.2.1.1 q.2.2.1).le) _)
      simp only [hzero, tsum_zero, le_rfl]
  have hfin_m := (tsum_nonpos_indicator_le_sum_Icc Sm
    (fun j ↦ (2 : ℝ) ^ (thetaExp k kP kQ * (j : ℝ))) (fun _ ↦ by positivity)
    (Int.ceil (-Real.logb 2 lam / ((k : ℝ) - kQ))) (0 : ℤ)
    (fun m hm ↦ ⟨Int.ceil_le.mpr hm, m.2⟩)).1
  calc
    _ ≤ ∑' m : {m : ℤ // m ≤ 0},
          (geomConst (1 / 2) * geomConst (-betaExp k kP kQ) * lam ^ (-rho2 k kP kQ)) *
            Sm.indicator (fun m ↦ (2 : ℝ) ^ (thetaExp k kP kQ * (m.1 : ℝ))) m :=
        tsum_le_of_nonneg_of_le
          (fun _ ↦ tsum_nonneg fun _ ↦ tsum_nonneg fun _ ↦ Set.indicator_nonneg
            (fun q _ ↦ (dyadicC_pos k kQ hlam0 q.1.1 q.2.1.1 q.2.2.1).le) _)
          h_w_sum (hfin_m.mul_left _)
    _ = (geomConst (1 / 2) * geomConst (-betaExp k kP kQ)) *
          (lam ^ (-rho2 k kP kQ) * ∑' m : {m : ℤ // m ≤ 0},
            Sm.indicator (fun m ↦ (2 : ℝ) ^ (thetaExp k kP kQ * (m.1 : ℝ))) m) := by
        rw [tsum_mul_left]; ring
    _ ≤ (geomConst (1 / 2) * geomConst (-betaExp k kP kQ)) *
          (geomConst (thetaExp k kP kQ) *
            max (lam ^ (-rho1 k kP kQ) * (Real.log lam) ^ (borderlineAExp k kP kQ))
              (lam ^ (-rho2 k kP kQ))) :=
        mul_le_mul_of_nonneg_left (theta_geom_sum_bound hPQ hQk hlam) (by positivity)
    _ = _ := by ring

end Papers.arxiv_2608_08683
