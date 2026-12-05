module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kruchinin, Vladimir Kruchinin, "A
   Family of Generating Functions for Reciprocal Binomial Coefficients and Its Applications",
   arXiv:2602.07822, https://arxiv.org/abs/2602.07822. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07822.AnalyticParity

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Infinite Column Limits and Limit Transitions as $x \to 1^-$

Formalization of Section 3.4.4 (`subsec:limit-justification`, lines 616--630) and Sections
4.3.2--4.3.3 (`inf-col-A`, `inf-col-I`, `inf-col-A1`, lines 1097--1162) of Dmitry Kruchinin and
Vladimir Kruchinin, *"A Family of Generating Functions for Reciprocal Binomial Coefficients and Its
Applications"* (`arXiv:2602.07822`, `ReciprecalBinomial_26_AAM_v3_engl.tex`).

## Main declarations

- **Section 3.4.4 (limit transition justification as $x \to 1^-$)**:
  `recipBinom_le_factorial_div_mul`, `recipBinom_le_choose_two_inv`, `recipBinom_col_summable`,
  `recipBinom_col_sum_le_two`, `recipBinom_col_norm_sum_le_two`,
  `recipBinom_col_zero_not_summable`, `recipBinom_col_one_not_summable`,
  `recipBinom_col_tendsto_nhdsWithin_lt`, `recipBinom_col_tendstoUniformlyOn`.
- **Section 4.3.2 (`inf-col-A` and `inf-col-I`)**:
  `tsum_pow_eq_coeff`, `genFunA_second_deriv_y_hasSum`, `genFunA_second_deriv_y_tendsto_one`,
  `inf_col_A_hasSum`, `genFunI_second_deriv_y_hasSum`, `genFunI_second_deriv_y_tendsto_one`,
  `inf_col_I_hasSum`, `erratum_inf_col_I_lower_index`.
- **Section 4.3.3 (`inf-col-A1` with explicit closed-form $C_m$)**:
  `Papers.arxiv_2602_07822.evenRowColConst`, `evenRowColConst_def`, `evenRowColConst_two`,
  `evenRowColConst_three`, `alternating_col_tendsto`, `alternating_col_hasSum_conditional`,
  `alternating_col_hasSum`, `alternating_col_one_not_summable`,
  `genFunA₁_second_deriv_y_hasSum`, `genFunA₁_second_deriv_y_tendsto_one`, `inf_col_A1_hasSum`,
  `inf_col_A1_two`.

## Source correspondence & errata

- Section 3.4.4 (lines 616--630):
  `recipBinom_le_factorial_div_mul`..`recipBinom_col_tendstoUniformlyOn`.
- Section 4.3.2 (lines 1101--1145): `genFunA_second_deriv_y_hasSum`..`inf_col_I_hasSum`.
- Section 4.3.3 (lines 1151--1161): `evenRowColConst`..`inf_col_A1_two`.
- Erratum 12 (`erratum_inf_col_I_lower_index`, line 1127): equation `\eqref{inf-col-I}` prints
  the lower index $n = m$, where $\binom{m - 1}{m} = 0$ makes the formal denominator zero; the
  positive-denominator series starts at $n = m + 1$.
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2602_07822

/-! ### Section 3.4.4: Column Bounds, Summability, and Abel/Uniform Limits -/

section LimitJustification

/-- Factorial-decay bound on column `m` for `2 ≤ m ≤ n`:
$\binom{n}{m}^{-1} \le \frac{m!}{n(n - 1)}$. -/
theorem recipBinom_le_factorial_div_mul {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    (recipBinom n m : ℝ) ≤ (m.factorial : ℝ) / ((n : ℝ) * (n - 1)) := by
  have hn2 : 2 ≤ n := hm.trans hmn
  have hdesc : n * (n - 1) ≤ n.descFactorial m := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hm
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hn2
    subst hk; subst hj; rw [Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ]
    have hpos : 1 ≤ j.descFactorial k := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_pos (Nat.factorial_pos k) (Nat.choose_pos (by omega))
    simpa [Nat.add_sub_cancel] using Nat.mul_le_mul_left (j + 2) (Nat.mul_le_mul_left (j + 1) hpos)
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hdesc
  have hdescR : (n : ℝ) * ((n : ℝ) - 1) ≤ (m.factorial : ℝ) * (n.choose m : ℝ) := by
    have hcast := (Nat.cast_le (α := ℝ)).mpr hdesc
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hcast; exact hcast
  have hden : 0 < (n : ℝ) * (n - 1) := by
    nlinarith [show (2 : ℝ) ≤ n from by exact_mod_cast hn2]
  have hch : 0 < (n.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hmn
  rw [recipBinom_def]; push_cast; rw [le_div_iff₀ hden, inv_mul_le_iff₀' hch]; linarith

private lemma choose_two_le_of_le_half {n m : ℕ} (hm2 : 2 ≤ m) (hmh : m ≤ n / 2) :
    n.choose 2 ≤ n.choose m := by
  induction m, hm2 using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- Uniform quadratic bound on column `m` for `2 ≤ m` and `m + 2 ≤ n`:
$\binom{n}{m}^{-1} \le \frac{2}{n(n - 1)}$. -/
theorem recipBinom_le_choose_two_inv {n m : ℕ} (hm : 2 ≤ m) (hmn : m + 2 ≤ n) :
    (recipBinom n m : ℝ) ≤ 2 / ((n : ℝ) * (n - 1)) := by
  have hch_le : n.choose 2 ≤ n.choose m := by
    by_cases hm_half : m ≤ n / 2
    · exact choose_two_le_of_le_half hm hm_half
    · rw [← Nat.choose_symm (by omega : m ≤ n)]
      exact choose_two_le_of_le_half (by omega) (by omega)
  have hch2R : (n.choose 2 : ℝ) * 2 = (n : ℝ) * (n - 1) := by
    have hnat : n.choose 2 * 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
    have hcast : ((n.choose 2 * 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := congrArg Nat.cast hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hcast; exact hcast
  have hden : 0 < (n : ℝ) * (n - 1) := by
    nlinarith [show (2 : ℝ) ≤ n from by exact_mod_cast (by omega : 2 ≤ n)]
  have hch2_pos : 0 < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
  rw [recipBinom_def]; push_cast
  calc ((n.choose m : ℝ))⁻¹ ≤ ((n.choose 2 : ℝ))⁻¹ :=
        inv_anti₀ hch2_pos (by exact_mod_cast hch_le)
    _ = 2 / ((n : ℝ) * (n - 1)) := by rw [eq_div_iff hden.ne', ← hch2R]; field_simp [hch2_pos.ne']

/-- For every `2 ≤ m`, the column series $\sum_{n \ge 0} \binom{n}{m}^{-1}$ is `Summable` in
$\mathbb{R}$. -/
theorem recipBinom_col_summable {m : ℕ} (hm : 2 ≤ m) :
    Summable (fun n : ℕ ↦ (recipBinom n m : ℝ)) := by
  have hp : Summable (fun n : ℕ ↦ (2 * (m.factorial : ℝ)) * ((n : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left _
  refine hp.of_nonneg_of_le (fun n ↦ by exact_mod_cast recipBinom_nonneg n m) fun n ↦ ?_
  by_cases hmn : m ≤ n
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (hm.trans hmn)
    have hden : 0 < (n : ℝ) * (n - 1) := by nlinarith
    have hinv : ((n : ℝ) * (n - 1))⁻¹ ≤ 2 * ((n : ℝ) ^ 2)⁻¹ := by
      rw [← one_div, div_le_iff₀ hden]
      nlinarith [mul_inv_cancel₀ (by positivity : (n : ℝ) ^ 2 ≠ 0)]
    calc (recipBinom n m : ℝ)
        ≤ (m.factorial : ℝ) / ((n : ℝ) * (n - 1)) := recipBinom_le_factorial_div_mul hm hmn
      _ ≤ (m.factorial : ℝ) * (2 * ((n : ℝ) ^ 2)⁻¹) := by rw [div_eq_mul_inv]; gcongr
      _ = (2 * (m.factorial : ℝ)) * ((n : ℝ) ^ 2)⁻¹ := by ring
  · rw [recipBinom_of_lt (not_le.mp hmn), Rat.cast_zero]; positivity

private lemma hasSum_two_inv_mul_pred (m : ℕ) :
    HasSum (fun k : ℕ ↦ 2 * (((k + m + 1 : ℕ) : ℝ)⁻¹ - ((k + m + 2 : ℕ) : ℝ)⁻¹))
      (2 / ((m : ℝ) + 1)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ mul_nonneg (by norm_num) (sub_nonneg.mpr
    (inv_anti₀ (by positivity) (by exact_mod_cast (by omega : k + m + 1 ≤ k + m + 2))))]
  have hsum (N : ℕ) :
      (∑ k ∈ Finset.range N, 2 * (((k + m + 1 : ℕ) : ℝ)⁻¹ - ((k + m + 2 : ℕ) : ℝ)⁻¹)) =
        2 * (((m : ℝ) + 1)⁻¹ - ((N + m + 1 : ℕ) : ℝ)⁻¹) := by
    have htel := Finset.sum_range_sub' (fun k : ℕ ↦ ((m : ℝ) + 1 + (k : ℝ))⁻¹) N
    rw [← Finset.mul_sum, show (∑ k ∈ Finset.range N,
        (((k + m + 1 : ℕ) : ℝ)⁻¹ - ((k + m + 2 : ℕ) : ℝ)⁻¹)) =
      ∑ k ∈ Finset.range N, (((m : ℝ) + 1 + (k : ℝ))⁻¹ - ((m : ℝ) + 1 + ((k + 1 : ℕ) : ℝ))⁻¹)
      from Finset.sum_congr rfl fun k _ ↦ by push_cast; ring_nf, htel]
    push_cast; ring_nf
  simp_rw [hsum, show (2 : ℝ) / ((m : ℝ) + 1) = 2 * (((m : ℝ) + 1)⁻¹ - 0) by ring]
  refine Tendsto.const_mul 2 (tendsto_const_nhds.sub ?_)
  have ht : Tendsto (fun N : ℕ ↦ ((N : ℝ) + (m : ℝ) + 1)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (m : ℝ)))).atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)))
  exact (tendsto_inv_atTop_zero.comp ht).congr fun N ↦ by
    dsimp only [Function.comp_apply]; congr 1; push_cast; ring

/-- Uniform column-sum upper bound: for `2 ≤ m`, $\sum_{n \ge 0} \binom{n}{m}^{-1} \le 2$. -/
theorem recipBinom_col_sum_le_two {m : ℕ} (hm : 2 ≤ m) :
    ∑' n : ℕ, (recipBinom n m : ℝ) ≤ 2 := by
  have hsum := recipBinom_col_summable hm
  rw [← hsum.sum_add_tsum_nat_add (m + 2)]
  have hfin : (∑ n ∈ Finset.range (m + 2), (recipBinom n m : ℝ)) = 1 + ((m : ℝ) + 1)⁻¹ := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero (fun n hn ↦ by
      rw [recipBinom_of_lt (Finset.mem_range.mp hn), Rat.cast_zero]), zero_add, recipBinom_self,
      Rat.cast_one, recipBinom_def, show (m + 1).choose m = m + 1 by
        rw [← Nat.choose_symm (Nat.le_succ m), show m + 1 - m = 1 by omega, Nat.choose_one_right]]
    push_cast; rfl
  have htail_le (k : ℕ) : (recipBinom (k + (m + 2)) m : ℝ) ≤
      2 * (((k + m + 1 : ℕ) : ℝ)⁻¹ - ((k + m + 2 : ℕ) : ℝ)⁻¹) := by
    have hk1 : ((k + m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hk2 : ((k + m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    refine (recipBinom_le_choose_two_inv hm (by omega : m + 2 ≤ k + (m + 2))).trans_eq ?_
    push_cast
    rw [show (k : ℝ) + ((m : ℝ) + 2) - 1 = (k : ℝ) + (m : ℝ) + 1 by ring,
      show (k : ℝ) + ((m : ℝ) + 2) = (k : ℝ) + (m : ℝ) + 2 by ring]
    field_simp [hk1, hk2]; ring
  have htail_sum : (∑' k : ℕ, (recipBinom (k + (m + 2)) m : ℝ)) ≤ 2 / ((m : ℝ) + 1) :=
    (((summable_nat_add_iff (m + 2)).mpr hsum).tsum_le_tsum htail_le
      (hasSum_two_inv_mul_pred m).summable).trans_eq (hasSum_two_inv_mul_pred m).tsum_eq
  have h3le : 3 / ((m : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [show (2 : ℝ) ≤ m from by exact_mod_cast hm])
  linarith [show 1 + ((m : ℝ) + 1)⁻¹ + 2 / ((m : ℝ) + 1) = 1 + 3 / ((m : ℝ) + 1) by ring]

/-- Uniform weighted column-norm bound: for `2 ≤ m` and `|x| ≤ 1`,
$\sum_{n \ge 0} \|\binom{n}{m}^{-1} x^n\| \le 2$. -/
theorem recipBinom_col_norm_sum_le_two {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : |x| ≤ 1) :
    ∑' n : ℕ, ‖(recipBinom n m : ℝ) * x ^ n‖ ≤ 2 := by
  have hle (n : ℕ) : ‖(recipBinom n m : ℝ) * x ^ n‖ ≤ (recipBinom n m : ℝ) := by
    rw [Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_nonneg (Rat.cast_nonneg.mpr (recipBinom_nonneg n m))]
    exact mul_le_of_le_one_right (Rat.cast_nonneg.mpr (recipBinom_nonneg n m))
      (pow_le_one₀ (abs_nonneg x) hx)
  have hsum := recipBinom_col_summable hm
  exact ((hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle).tsum_le_tsum hle hsum).trans
    (recipBinom_col_sum_le_two hm)

/-- Divergence of the `m = 0` column series $\sum_{n \ge 0} \binom{n}{0}^{-1}$. -/
theorem recipBinom_col_zero_not_summable : ¬ Summable (fun n : ℕ ↦ (recipBinom n 0 : ℝ)) := by
  intro hs
  have h0 := hs.tendsto_atTop_zero
  simp only [recipBinom_zero_right, Rat.cast_one] at h0
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

/-- Divergence of the `m = 1` column series $\sum_{n \ge 0} \binom{n}{1}^{-1}$. -/
theorem recipBinom_col_one_not_summable : ¬ Summable (fun n : ℕ ↦ (recipBinom n 1 : ℝ)) := by
  intro hs; apply Real.not_summable_natCast_inv
  refine hs.congr fun n ↦ ?_; rw [recipBinom_def, Nat.choose_one_right]; push_cast; rfl

/-- Abel limit along $x \to 1^-$ for the column power series with `2 ≤ m`. -/
theorem recipBinom_col_tendsto_nhdsWithin_lt {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun x : ℝ ↦ ∑' n : ℕ, (recipBinom n m : ℝ) * x ^ n) (𝓝[<] 1)
      (𝓝 (∑' n : ℕ, (recipBinom n m : ℝ))) :=
  Real.tendsto_tsum_powerSeries_nhdsWithin_lt (recipBinom_col_summable hm).hasSum.tendsto_sum_nat

/-- Uniform convergence on `[0, 1]` for the column power series with `2 ≤ m`. -/
theorem recipBinom_col_tendstoUniformlyOn {m : ℕ} (hm : 2 ≤ m) :
    TendstoUniformlyOn (fun N x ↦ ∑ n ∈ Finset.range N, (recipBinom n m : ℝ) * x ^ n)
      (fun x ↦ ∑' n : ℕ, (recipBinom n m : ℝ) * x ^ n) atTop (Set.Icc (0 : ℝ) 1) := by
  refine tendstoUniformlyOn_tsum_nat (recipBinom_col_summable hm) fun n x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_nonneg (Rat.cast_nonneg.mpr (recipBinom_nonneg n m)), abs_of_nonneg hx.1]
  exact mul_le_of_le_one_right (Rat.cast_nonneg.mpr (recipBinom_nonneg n m))
    (pow_le_one₀ hx.1 hx.2)

end LimitJustification

/-! ### Power-Series Calculus & Coefficient Uniqueness Helpers -/

section PowerSeriesHelpers

private lemma summable_quad_mul_pow {r M : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun m : ℕ ↦ ((m : ℝ) + 2) * ((m : ℝ) + 1) * M * r ^ m) := by
  have hrnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have h2 := (hasSum_pow_mul_geometric_of_norm_lt_one 2 hrnorm).summable
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hrnorm).summable
  have h0 := summable_geometric_of_lt_one hr0 hr1
  exact (((h2.add (h1.mul_left 3)).add (h0.mul_left 2)).mul_left M).congr fun m ↦ by ring

private lemma summable_shift_bound {c : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hc : ∀ y ∈ Set.Ioo (-r) r, Summable (fun k : ℕ ↦ c k * y ^ k)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Set.Icc (-(r / 4)) (r / 4), ∀ k : ℕ,
      ‖c (k + 1) * y ^ k‖ ≤ M * (1 / 2 : ℝ) ^ k := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (hc (r / 2) ⟨by linarith, by linarith⟩).tendsto_atTop_zero 1 one_pos
  let M₀ : ℝ := max 1 (Finset.sup' (Finset.range (N + 1)) ⟨0, Finset.mem_range.mpr (by omega)⟩
    fun k ↦ ‖c k * (r / 2) ^ k‖)
  have hbd (k : ℕ) : ‖c k * (r / 2) ^ k‖ ≤ M₀ := by
    by_cases hk : k < N + 1
    · exact (Finset.le_sup' (fun j ↦ ‖c j * (r / 2) ^ j‖)
        (Finset.mem_range.mpr hk)).trans (le_max_right _ _)
    · exact (le_of_lt (by simpa [Real.dist_eq] using hN k (by omega))).trans (le_max_left _ _)
  have hr2_pos : 0 < r / 2 := by linarith
  have hM0 : 0 ≤ M₀ := le_trans zero_le_one (le_max_left _ _)
  refine ⟨M₀ * (r / 2)⁻¹, by positivity, fun y hy k ↦ ?_⟩
  have hk_bd : |c (k + 1)| * (r / 2) ^ (k + 1) ≤ M₀ := by
    have h := hbd (k + 1); rwa [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hr2_pos] at h
  have hdiv : |y| ^ k ≤ (r / 2) ^ (k + 1) * (r / 2)⁻¹ * (1 / 2 : ℝ) ^ k :=
    (pow_le_pow_left₀ (abs_nonneg y) (abs_le.mpr hy) k).trans_eq <| by
      rw [pow_succ, mul_assoc ((r / 2) ^ k), mul_inv_cancel₀ hr2_pos.ne', mul_one, ← mul_pow]; ring
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc |c (k + 1)| * |y| ^ k
      ≤ |c (k + 1)| * ((r / 2) ^ (k + 1) * (r / 2)⁻¹ * (1 / 2 : ℝ) ^ k) := by gcongr
    _ = (|c (k + 1)| * (r / 2) ^ (k + 1)) * (r / 2)⁻¹ * (1 / 2 : ℝ) ^ k := by ring
    _ ≤ M₀ * (r / 2)⁻¹ * (1 / 2 : ℝ) ^ k := by gcongr

/-- Coefficient uniqueness on a symmetric open interval `(-r, r)` for convergent real power
series. -/
theorem tsum_pow_eq_coeff {a b : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ y ∈ Set.Ioo (-r) r, Summable (fun m : ℕ ↦ a m * y ^ m))
    (hb : ∀ y ∈ Set.Ioo (-r) r, Summable (fun m : ℕ ↦ b m * y ^ m))
    (heq : ∀ y ∈ Set.Ioo (-r) r, (∑' m : ℕ, a m * y ^ m) = ∑' m : ℕ, b m * y ^ m) :
    ∀ m : ℕ, a m = b m := by
  intro m
  induction m generalizing a b r with
  | zero =>
    have h0 := heq 0 ⟨by linarith, hr⟩
    rw [tsum_eq_single (0 : ℕ) (fun k hk ↦ by simp [hk]),
      tsum_eq_single (0 : ℕ) (fun k hk ↦ by simp [hk])] at h0
    simpa using h0
  | succ m ih =>
    obtain ⟨Ma, _, hMa⟩ := summable_shift_bound hr ha
    obtain ⟨Mb, _, hMb⟩ := summable_shift_bound hr hb
    have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have ha_sub y (hy : y ∈ Set.Ioo (-(r / 4)) (r / 4)) :
        Summable (fun k : ℕ ↦ a (k + 1) * y ^ k) :=
      (hgeom.mul_left Ma).of_norm_bounded fun k ↦ hMa y (Set.Ioo_subset_Icc_self hy) k
    have hb_sub y (hy : y ∈ Set.Ioo (-(r / 4)) (r / 4)) :
        Summable (fun k : ℕ ↦ b (k + 1) * y ^ k) :=
      (hgeom.mul_left Mb).of_norm_bounded fun k ↦ hMb y (Set.Ioo_subset_Icc_self hy) k
    have ha0_eq : a 0 = b 0 := by
      have h0 := heq 0 ⟨by linarith, hr⟩
      rw [tsum_eq_single (0 : ℕ) (fun k hk ↦ by simp [hk]),
        tsum_eq_single (0 : ℕ) (fun k hk ↦ by simp [hk])] at h0
      simpa using h0
    have heq_nz y (hy : y ∈ Set.Ioo (-(r / 4)) (r / 4)) (hy0 : y ≠ 0) :
        (∑' k : ℕ, a (k + 1) * y ^ k) = ∑' k : ℕ, b (k + 1) * y ^ k := by
      have hy_r : y ∈ Set.Ioo (-r) r := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have h1' : (∑' k : ℕ, a (k + 1) * y ^ (k + 1)) = y * ∑' k : ℕ, a (k + 1) * y ^ k := by
        rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by rw [pow_succ']; ring
      have h2' : (∑' k : ℕ, b (k + 1) * y ^ (k + 1)) = y * ∑' k : ℕ, b (k + 1) * y ^ k := by
        rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by rw [pow_succ']; ring
      have heqy := heq y hy_r
      rw [(ha y hy_r).tsum_eq_zero_add, (hb y hy_r).tsum_eq_zero_add, pow_zero, mul_one, ha0_eq,
        h1', h2'] at heqy
      exact mul_left_cancel₀ hy0 (by linarith)
    have hcontA := continuousOn_tsum
      (fun k ↦ (continuous_const.mul (continuous_pow k)).continuousOn)
      (hgeom.mul_left Ma) fun k y hy ↦ hMa y hy k
    have hcontB := continuousOn_tsum
      (fun k ↦ (continuous_const.mul (continuous_pow k)).continuousOn)
      (hgeom.mul_left Mb) fun k y hy ↦ hMb y hy k
    have heq_sub y (hy : y ∈ Set.Ioo (-(r / 4)) (r / 4)) :
        (∑' k : ℕ, a (k + 1) * y ^ k) = ∑' k : ℕ, b (k + 1) * y ^ k := by
      by_cases hy0 : y = 0
      · subst hy0
        have hIcc : Set.Icc (-(r / 4)) (r / 4) ∈ 𝓝 (0 : ℝ) :=
          Icc_mem_nhds (by linarith) (by linarith)
        have hIoo : Set.Ioo (-(r / 4)) (r / 4) ∈ 𝓝 (0 : ℝ) :=
          Ioo_mem_nhds (by linarith) (by linarith)
        exact tendsto_nhds_unique
          ((hcontA.continuousAt hIcc).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
          (((hcontB.continuousAt hIcc).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).congr'
            (by filter_upwards [eventually_nhdsWithin_of_eventually_nhds hIoo, self_mem_nhdsWithin]
                  with w hw hne; exact (heq_nz w hw hne).symm))
      · exact heq_nz y hy hy0
    exact ih (by linarith : 0 < r / 4) ha_sub hb_sub heq_sub

private lemma hasDerivAt_tsum_powerSeries_step {c : ℕ → ℝ} {M r : ℝ} (hM : 0 ≤ M)
    (hc : ∀ m : ℕ, ‖c m‖ ≤ ((m : ℝ) + 1) * M) (hr0 : 0 < r) (hr1 : r < 1) :
    ∀ z ∈ Set.Ioo (-r) r,
      HasDerivAt (fun w : ℝ ↦ ∑' m : ℕ, c m * w ^ m)
        (∑' m : ℕ, ((m : ℝ) + 1) * c (m + 1) * z ^ m) z := by
  have hu : Summable (fun m : ℕ ↦ (m : ℝ) * ((m : ℝ) + 1) * M * r ^ (m - 1)) := by
    rw [← summable_nat_add_iff 1]
    exact (summable_quad_mul_pow (M := M) hr0.le hr1).congr fun m ↦ by push_cast; ring
  have hbound (m : ℕ) (z : ℝ) (hz : z ∈ Set.Ioo (-r) r) :
      ‖(m : ℝ) * c m * z ^ (m - 1)‖ ≤ (m : ℝ) * ((m : ℝ) + 1) * M * r ^ (m - 1) := by
    cases m with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]; push_cast
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
      have hz_le : |z| ≤ r := (abs_lt.mpr hz).le
      have hck : |c (k + 1)| ≤ ((k : ℝ) + 2) * M := by
        simpa [Real.norm_eq_abs, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
          using hc (k + 1)
      calc ((k : ℝ) + 1) * |c (k + 1)| * |z| ^ k
          ≤ ((k : ℝ) + 1) * (((k : ℝ) + 2) * M) * r ^ k := by gcongr
        _ = ((k : ℝ) + 1) * (((k : ℝ) + 1) + 1) * M * r ^ k := by ring
  intro z hz
  have htsum := hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-r) r) (y := z) (y₀ := 0)
    (g := fun m w ↦ c m * w ^ m) (g' := fun m w ↦ (m : ℝ) * c m * w ^ (m - 1))
    hu isOpen_Ioo isPreconnected_Ioo
    (fun m w _ ↦ by
      cases m with
      | zero => simpa using hasDerivAt_const w (c 0)
      | succ k =>
        simpa [Nat.cast_add, Nat.cast_one] using
          ((hasDerivAt_pow (k + 1) w).const_mul (c (k + 1))).congr_deriv (by push_cast; ring))
    hbound (by constructor <;> linarith)
    (summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
      simp only [Finset.mem_singleton] at hm; simp [hm]) hz
  have hshift : (∑' m : ℕ, (m : ℝ) * c m * z ^ (m - 1)) =
      ∑' m : ℕ, ((m : ℝ) + 1) * c (m + 1) * z ^ m := by
    rw [(hu.of_norm_bounded fun m ↦ hbound m z hz).tsum_eq_zero_add]
    simp [Nat.cast_add, Nat.cast_one]
  exact hshift ▸ htsum

private lemma second_deriv_hasSum_of_biv {c : ℕ → ℕ → ℝ} {f : ℝ → ℝ} {x y : ℝ}
    (hc : ∀ n m, ‖c n m‖ ≤ 1) (hx : |x| < 1) (hy : |y| < 1)
    (heq : ∀ᶠ z in 𝓝 y, f z = ∑' p : ℕ × ℕ, c p.1 p.2 * x ^ p.1 * z ^ p.2) :
    HasSum (fun m : ℕ ↦
      ((m + 2 : ℝ) * (m + 1 : ℝ) * ∑' n : ℕ, c n (m + 2) * x ^ n) * y ^ m)
      (deriv (deriv f) y) := by
  let r : ℝ := (1 + |y|) / 2
  have hr0 : 0 < r := by dsimp only [r]; linarith [abs_nonneg y]
  have hr1 : r < 1 := by dsimp only [r]; linarith [abs_lt.mp hy]
  have hy_mem : y ∈ Set.Ioo (-r) r := abs_lt.mp (by dsimp only [r]; linarith [abs_lt.mp hy])
  let B : ℕ → ℝ := fun m ↦ ∑' n : ℕ, c n m * x ^ n
  let M : ℝ := (1 - |x|)⁻¹
  have hM : 0 ≤ M := inv_nonneg.mpr (by linarith [abs_lt.mp hx])
  have hgeom : Summable (fun n : ℕ ↦ |x| ^ n) := summable_geometric_of_lt_one (abs_nonneg x) hx
  have hB (m : ℕ) : ‖B m‖ ≤ M := by
    have hnb (n : ℕ) : ‖c n m * x ^ n‖ ≤ |x| ^ n := by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_of_le_one_left (by positivity) (by simpa [Real.norm_eq_abs] using hc n m)
    have hs : Summable (fun n : ℕ ↦ ‖c n m * x ^ n‖) :=
      hgeom.of_norm_bounded fun n ↦ by simpa [norm_norm] using hnb n
    exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hnb hgeom).trans_eq
      (tsum_geometric_of_lt_one (abs_nonneg x) hx))
  have hd1 := hasDerivAt_tsum_powerSeries_step (c := B) hM (fun m ↦ (hB m).trans
    (le_mul_of_one_le_left hM (by linarith [Nat.cast_nonneg (α := ℝ) m]))) hr0 hr1
  have hd2 := hasDerivAt_tsum_powerSeries_step (c := fun m ↦ ((m : ℝ) + 1) * B (m + 1)) hM
    (fun m ↦ by
      have hBm : |B (m + 1)| ≤ M := by simpa [Real.norm_eq_abs] using hB (m + 1)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
      exact mul_le_mul_of_nonneg_left hBm (by positivity)) hr0 hr1
  have hcol_eq z (hz : z ∈ Set.Ioo (-r) r) :
      (∑' p : ℕ × ℕ, c p.1 p.2 * x ^ p.1 * z ^ p.2) = ∑' m : ℕ, B m * z ^ m := by
    have hprod_sum : Summable (fun p : ℕ × ℕ ↦ c p.1 p.2 * x ^ p.1 * z ^ p.2) :=
      (hgeom.mul_of_nonneg (summable_geometric_of_lt_one (abs_nonneg z)
        ((abs_lt.mpr hz).trans hr1)) (fun _ ↦ by positivity)
        (fun _ ↦ by positivity)).of_norm_bounded fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity)
          (by simpa [Real.norm_eq_abs] using hc p.1 p.2)) (by positivity)
    have hswap : (∑' p : ℕ × ℕ, c p.1 p.2 * x ^ p.1 * z ^ p.2) =
        ∑' p : ℕ × ℕ, c p.2 p.1 * x ^ p.2 * z ^ p.1 :=
      (Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ ↦ c p.2 p.1 * x ^ p.2 * z ^ p.1)
    have hswap_sum : Summable (fun p : ℕ × ℕ ↦ c p.2 p.1 * x ^ p.2 * z ^ p.1) :=
      ((Equiv.prodComm ℕ ℕ).summable_iff.mpr hprod_sum).congr fun p ↦ by simp
    rw [hswap, hswap_sum.tsum_prod]
    exact tsum_congr fun m ↦ by dsimp only [B]; rw [tsum_mul_right]
  have hf_ev : f =ᶠ[𝓝 y] (fun z ↦ ∑' m : ℕ, B m * z ^ m) := by
    filter_upwards [heq, isOpen_Ioo.mem_nhds hy_mem] with z hfz hz; exact hfz.trans (hcol_eq z hz)
  have hderiv_ev : deriv f =ᶠ[𝓝 y] (fun z ↦ ∑' m : ℕ, ((m : ℝ) + 1) * B (m + 1) * z ^ m) := by
    filter_upwards [hf_ev.eventuallyEq_nhds, isOpen_Ioo.mem_nhds hy_mem] with z hfz hz
    exact ((hd1 z hz).congr_of_eventuallyEq hfz).deriv
  have hd2_f : HasDerivAt (deriv f)
      (∑' m : ℕ, (((m : ℝ) + 2) * ((m : ℝ) + 1) * B (m + 2)) * y ^ m) y :=
    ((hd2 y hy_mem).congr_of_eventuallyEq hderiv_ev).congr_deriv
      (tsum_congr fun m ↦ by push_cast; ring)
  rw [hd2_f.deriv]
  refine ((summable_quad_mul_pow (M := M) hr0.le hr1).of_norm_bounded fun m ↦ ?_).hasSum
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 2),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
  have hy_le : |y| ≤ r := (abs_lt.mpr hy_mem).le
  have hBm : |B (m + 2)| ≤ M := by simpa [Real.norm_eq_abs] using hB (m + 2)
  gcongr

private lemma col_tsum_eq_of_second_deriv_limit {c : ℕ → ℕ → ℝ} {f : ℝ → ℝ → ℝ} {L : ℝ → ℝ}
    {b : ℕ → ℝ} (hc_sum : ∀ {m : ℕ}, 2 ≤ m → Summable (fun n : ℕ ↦ c n m))
    (hc_norm : ∀ {m : ℕ}, 2 ≤ m → ∀ {x : ℝ}, |x| ≤ 1 → ∑' n : ℕ, ‖c n m * x ^ n‖ ≤ 2)
    (hc_deriv : ∀ {x y : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 → y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) →
      HasSum (fun m : ℕ ↦ ((m + 2 : ℝ) * (m + 1 : ℝ) * ∑' n : ℕ, c n (m + 2) * x ^ n) * y ^ m)
        (deriv (deriv (f x)) y))
    (hlim : ∀ {y : ℝ}, y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) →
      Tendsto (fun x : ℝ ↦ deriv (deriv (f x)) y) (𝓝[<] 1) (𝓝 (L y)))
    (hb_sum : ∀ {y : ℝ}, y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) →
      HasSum (fun k : ℕ ↦ b k * y ^ k) (L y)) :
    ∀ k : ℕ, ((k : ℝ) + 2) * ((k : ℝ) + 1) * ∑' n : ℕ, c n (k + 2) = b k := by
  let a : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2) * ((k : ℝ) + 1) * ∑' n : ℕ, c n (k + 2)
  have hbound_sum : Summable (fun k : ℕ ↦ ((k : ℝ) + 2) * ((k : ℝ) + 1) * 2 * (1 / 2 : ℝ) ^ k) :=
    summable_quad_mul_pow (by norm_num) (by norm_num)
  have ha_sum y (hy : y ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) : Summable (fun k : ℕ ↦ a k * y ^ k) :=
    hbound_sum.of_norm_bounded fun k ↦ by
      dsimp only [a]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
      have hy_le : |y| ≤ 1 / 2 := (abs_lt.mpr hy).le
      have hts_le : |∑' n : ℕ, c n (k + 2)| ≤ 2 := by
        have hns : Summable (fun n : ℕ ↦ ‖c n (k + 2) * (1 : ℝ) ^ n‖) :=
          (hc_sum (m := k + 2) (by omega)).norm.congr fun n ↦ by simp only [one_pow, mul_one]
        simpa [Real.norm_eq_abs] using (norm_tsum_le_tsum_norm hns).trans
          (hc_norm (m := k + 2) (by omega) (x := 1) (by norm_num))
      gcongr
  have heq y (hy : y ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
      (∑' k : ℕ, a k * y ^ k) = ∑' k : ℕ, b k * y ^ k := by
    have hy' : y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hy.1], hy.2⟩
    have hdom : Tendsto (fun x : ℝ ↦ ∑' k : ℕ,
        (((k : ℝ) + 2) * ((k : ℝ) + 1) * ∑' n : ℕ, c n (k + 2) * x ^ n) * y ^ k)
        (𝓝[<] 1) (𝓝 (∑' k : ℕ, a k * y ^ k)) := by
      refine tendsto_tsum_of_dominated_convergence hbound_sum (fun k ↦
        ((Real.tendsto_tsum_powerSeries_nhdsWithin_lt
          (hc_sum (m := k + 2) (by omega)).hasSum.tendsto_sum_nat).const_mul
          (((k : ℝ) + 2) * ((k : ℝ) + 1))).mul_const (y ^ k)) ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx k
      have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2.le⟩
      have hy_le : |y| ≤ 1 / 2 := (abs_lt.mpr hy).le
      have hns : Summable (fun n : ℕ ↦ ‖c n (k + 2) * x ^ n‖) :=
        (hc_sum (m := k + 2) (by omega)).norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow]
          exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg x) hx_abs)
      have hnorm : ‖∑' n : ℕ, c n (k + 2) * x ^ n‖ ≤ 2 :=
        (norm_tsum_le_tsum_norm hns).trans (hc_norm (m := k + 2) (by omega) hx_abs)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
      change ((k : ℝ) + 2) * ((k : ℝ) + 1) * ‖∑' n : ℕ, c n (k + 2) * x ^ n‖ * |y| ^ k ≤ _
      gcongr
    have hdom' : Tendsto (fun x : ℝ ↦ deriv (deriv (f x)) y) (𝓝[<] 1) (𝓝 (∑' k : ℕ, a k * y ^ k)) :=
      hdom.congr' (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
                      exact (hc_deriv hx hy').tsum_eq)
    exact (tendsto_nhds_unique hdom' (hlim hy')).trans (hb_sum hy').tsum_eq.symm
  exact tsum_pow_eq_coeff (by norm_num : (0 : ℝ) < 1 / 2) ha_sum
    (fun y hy ↦ (hb_sum ⟨by linarith [hy.1], hy.2⟩).summable) heq

private lemma hasDerivAt_linear_pow (b a z : ℝ) (n : ℕ) :
    HasDerivAt (fun s : ℝ ↦ (b + a * s) ^ n) ((n : ℝ) * (b + a * z) ^ (n - 1) * a) z := by
  have hd : HasDerivAt (fun s : ℝ ↦ b + a * s) a z := by
    simpa using ((hasDerivAt_id z).const_mul a).const_add b
  exact (hd.pow n).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private lemma isOpen_bivDomain (x : ℝ) :
    IsOpen {z : ℝ | |z| < 1 ∧ |x * z| < 1 ∧ 1 + z - x * z ≠ 0} :=
  (isOpen_lt (by fun_prop : Continuous fun z : ℝ ↦ |z|)
    (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))).inter
    ((isOpen_lt (by fun_prop : Continuous fun z : ℝ ↦ |x * z|)
      (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))).inter
      (isOpen_ne.preimage (by fun_prop : Continuous fun z : ℝ ↦ 1 + z - x * z)))

private lemma isOpen_derivDomain (x : ℝ) :
    IsOpen {z : ℝ | 0 < 1 - x * z ∧ 1 + (1 - x) * z ≠ 0} :=
  (isOpen_lt (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
    (by fun_prop : Continuous fun z : ℝ ↦ 1 - x * z)).inter
    (isOpen_ne.preimage (by fun_prop : Continuous fun z : ℝ ↦ 1 + (1 - x) * z))

private lemma domain_deriv_bounds {x y : ℝ} (hx : |x| < 1)
    (hy : y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    0 < 1 - x ∧ 0 < 1 - x * y ∧ 1 + (1 - x) * y ≠ 0 := by
  have hy_abs : |y| < 1 / 2 := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hxy : |x * y| < 1 / 2 := by
    rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y, abs_lt.mp hx, abs_lt.mp hy_abs]
  have h1x : |1 - x| < 2 := by rw [abs_lt]; constructor <;> linarith [abs_lt.mp hx]
  have h1xy : |(1 - x) * y| < 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg (1 - x), abs_nonneg y, abs_lt.mp hy_abs]
  exact ⟨by linarith [(abs_lt.mp hx).2], by linarith [(abs_lt.mp hxy).2],
    by linarith [(abs_lt.mp h1xy).1]⟩

end PowerSeriesHelpers

/-! ### Section 4.3.2: Infinite Column Sums `inf-col-A` and `inf-col-I` -/

section InfColAAndI

private noncomputable def genFunADeriv₁ (x z : ℝ) : ℝ :=
  let a := 1 - x; let u := 1 + a * z; let v := 1 - x * z;
  -Real.log a * ((1 - a * z) / u ^ 3) - ((1 - a * z) / u ^ 3) * Real.log v +
    x * z * (3 - 2 * x * z + a * z) / (v ^ 2 * u ^ 2)

private noncomputable def genFunADeriv₂Rest (x z : ℝ) : ℝ :=
  let a := 1 - x; let u := 1 + a * z; let v := 1 - x * z;
  let P := 3 * x * z + x * (a - 2 * x) * z ^ 2;
  let P' := 3 * x + 2 * x * (a - 2 * x) * z;
  let Q := v ^ 2 * u ^ 2;
  let Q' := 2 * v * u * (a * v - x * u);
  -(a * (2 * a * z - 4) / u ^ 4) * Real.log v + ((1 - a * z) / u ^ 3) * (x / v) +
    (P' * Q - P * Q') / Q ^ 2

private noncomputable def genFunADeriv₂ (x z : ℝ) : ℝ :=
  let a := 1 - x; let u := 1 + a * z;
  -(a * Real.log a) * ((2 * a * z - 4) / u ^ 4) + genFunADeriv₂Rest x z

private lemma hasDerivAt_genFunAReal_twice {x z : ℝ} (ha : 0 < 1 - x) (hv : 0 < 1 - x * z)
    (hu : 1 + (1 - x) * z ≠ 0) :
    HasDerivAt (genFunAReal x) (genFunADeriv₁ x z) z ∧
    HasDerivAt (genFunADeriv₁ x) (genFunADeriv₂ x z) z := by
  let a := 1 - x
  have hu_d (w : ℝ) : HasDerivAt (fun s : ℝ ↦ 1 + a * s) a w := by
    simpa using ((hasDerivAt_id w).const_mul a).const_add 1
  have hv_d (w : ℝ) : HasDerivAt (fun s : ℝ ↦ 1 - x * s) (-x) w := by
    simpa using ((hasDerivAt_id w).const_mul x).const_sub 1
  have hu2 : HasDerivAt (fun s : ℝ ↦ (1 + a * s) ^ 2) (2 * (1 + a * z) * a) z := by
    simpa using (hasDerivAt_linear_pow 1 a z 2).congr_deriv (by ring)
  have h1 : HasDerivAt (fun s : ℝ ↦ s / (1 + a * s) ^ 2) ((1 - a * z) / (1 + a * z) ^ 3) z := by
    refine ((hasDerivAt_id z).div hu2 (pow_ne_zero 2 hu)).congr_deriv ?_
    dsimp only [id_eq]; field_simp [hu]; ring
  have hlogv : HasDerivAt (fun s : ℝ ↦ Real.log (1 - x * s)) (-x / (1 - x * z)) z := by
    simpa [div_eq_mul_inv] using (hv_d z).log hv.ne'
  have hrat : HasDerivAt (fun s : ℝ ↦ x * s ^ 2 / ((1 - x * s) * (1 + a * s)))
      (((2 * x * z) * ((1 - x * z) * (1 + a * z)) -
        x * z ^ 2 * (-x * (1 + a * z) + (1 - x * z) * a)) /
        ((1 - x * z) * (1 + a * z)) ^ 2) z := by
    have hnum : HasDerivAt (fun s : ℝ ↦ x * s ^ 2) (2 * x * z) z := by
      simpa [mul_assoc] using ((hasDerivAt_pow 2 z).const_mul x).congr_deriv (by ring)
    exact hnum.div ((hv_d z).mul (hu_d z)) (mul_ne_zero hv.ne' hu)
  have hd_A : HasDerivAt (genFunAReal x) (genFunADeriv₁ x z) z := by
    have hev : genFunAReal x =ᶠ[𝓝 z] (fun s : ℝ ↦ -Real.log a * (s / (1 + a * s) ^ 2) -
        (s / (1 + a * s) ^ 2) * Real.log (1 - x * s) +
        x * s ^ 2 / ((1 - x * s) * (1 + a * s)) + a⁻¹) := by
      filter_upwards [(isOpen_lt continuous_const
        (by fun_prop : Continuous fun s : ℝ ↦ 1 - x * s)).mem_nhds hv] with s hs
      rw [genFunAReal_def, Real.log_mul ha.ne' hs.ne']
      dsimp only [a]; rw [show 1 + s - x * s = 1 + (1 - x) * s by ring]; ring
    refine ((((h1.const_mul (-Real.log a)).sub (h1.mul hlogv)).add hrat).add_const a⁻¹
      |>.congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [genFunADeriv₁, a]; field_simp [hv.ne', hu]; ring
  have hterm1 : HasDerivAt (fun s : ℝ ↦ (1 - a * s) / (1 + a * s) ^ 3)
      (a * (2 * a * z - 4) / (1 + a * z) ^ 4) z := by
    have hnum : HasDerivAt (fun s : ℝ ↦ 1 - a * s) (-a) z := by
      simpa using ((hasDerivAt_id z).const_mul a).const_sub 1
    have hden : HasDerivAt (fun s : ℝ ↦ (1 + a * s) ^ 3) (3 * (1 + a * z) ^ 2 * a) z := by
      simpa using (hasDerivAt_linear_pow 1 a z 3).congr_deriv (by ring)
    refine (hnum.div hden (pow_ne_zero 3 hu)).congr_deriv ?_; field_simp [hu]; ring
  have hterm3 : HasDerivAt
      (fun s : ℝ ↦ x * s * (3 - 2 * x * s + a * s) / ((1 - x * s) ^ 2 * (1 + a * s) ^ 2))
      (((3 * x + 2 * x * (a - 2 * x) * z) * ((1 - x * z) ^ 2 * (1 + a * z) ^ 2) -
        (3 * x * z + x * (a - 2 * x) * z ^ 2) *
          (2 * (1 - x * z) * (1 + a * z) * (a * (1 - x * z) - x * (1 + a * z)))) /
        ((1 - x * z) ^ 2 * (1 + a * z) ^ 2) ^ 2) z := by
    have hp1 : HasDerivAt (fun s : ℝ ↦ 3 * x * s) (3 * x) z := by
      simpa using (hasDerivAt_id z).const_mul (3 * x)
    have hp2 : HasDerivAt (fun s : ℝ ↦ x * (a - 2 * x) * s ^ 2)
        (2 * x * (a - 2 * x) * z) z := by
      simpa [mul_assoc] using
        ((hasDerivAt_pow 2 z).const_mul (x * (a - 2 * x))).congr_deriv (by ring)
    have hv2 : HasDerivAt (fun s : ℝ ↦ (1 - x * s) ^ 2) (2 * (1 - x * z) * (-x)) z := by
      simpa [sub_eq_add_neg, neg_mul] using
        (hasDerivAt_linear_pow 1 (-x) z 2).congr_deriv (by ring)
    have hden_d : HasDerivAt (fun s : ℝ ↦ (1 - x * s) ^ 2 * (1 + a * s) ^ 2)
        (2 * (1 - x * z) * (1 + a * z) * (a * (1 - x * z) - x * (1 + a * z))) z :=
      (hv2.mul hu2).congr_deriv (by ring)
    refine ((hp1.add hp2).div hden_d (mul_ne_zero (pow_ne_zero 2 hv.ne') (pow_ne_zero 2 hu))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_))
    dsimp only [Pi.div_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; ring
  have hd_A1 : HasDerivAt (genFunADeriv₁ x) (genFunADeriv₂ x z) z := by
    refine (((hterm1.const_mul (-Real.log a)).sub (hterm1.mul hlogv)).add hterm3
      |>.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        dsimp only [genFunADeriv₁, Pi.add_apply, Pi.sub_apply, Pi.mul_apply])).congr_deriv ?_
    dsimp only [genFunADeriv₂, genFunADeriv₂Rest, a]; field_simp [hv.ne', hu]; ring
  exact ⟨hd_A, hd_A1⟩

private lemma genFunADeriv₂_eq_deriv_deriv {x y : ℝ} (ha : 0 < 1 - x) (hv : 0 < 1 - x * y)
    (hu : 1 + (1 - x) * y ≠ 0) :
    deriv (deriv (genFunAReal x)) y = genFunADeriv₂ x y := by
  have hev : deriv (genFunAReal x) =ᶠ[𝓝 y] genFunADeriv₁ x := by
    filter_upwards [(isOpen_derivDomain x).mem_nhds ⟨hv, hu⟩] with z hz
    exact (hasDerivAt_genFunAReal_twice ha hz.1 hz.2).1.deriv
  exact ((hasDerivAt_genFunAReal_twice ha hv hu).2.congr_of_eventuallyEq hev).deriv

private lemma continuousAt_genFunADeriv₂Rest {x y : ℝ} (hxy : 1 - x * y ≠ 0)
    (h1x : 1 + (1 - x) * y ≠ 0) :
    ContinuousAt (fun s : ℝ ↦ genFunADeriv₂Rest s y) x := by
  have h1q : ContinuousAt (fun s : ℝ ↦ -((1 - s) * (2 * (1 - s) * y - 4)) /
      (1 + (1 - s) * y) ^ 4) x :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 4 h1x)
  have hc1 : ContinuousAt (fun s : ℝ ↦ -((1 - s) * (2 * (1 - s) * y - 4) /
      (1 + (1 - s) * y) ^ 4) * Real.log (1 - s * y)) x :=
    (h1q.congr (Eventually.of_forall fun s ↦ by ring)).mul (ContinuousAt.log (by fun_prop) hxy)
  have h2a : ContinuousAt (fun s : ℝ ↦ (1 - (1 - s) * y) / (1 + (1 - s) * y) ^ 3) x :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 3 h1x)
  have h2b : ContinuousAt (fun s : ℝ ↦ s / (1 - s * y)) x :=
    ContinuousAt.div (by fun_prop) (by fun_prop) hxy
  have hc3 : ContinuousAt (fun s : ℝ ↦
      ((3 * s + 2 * s * (1 - s - 2 * s) * y) * ((1 - s * y) ^ 2 * (1 + (1 - s) * y) ^ 2) -
        (3 * s * y + s * (1 - s - 2 * s) * y ^ 2) * (2 * (1 - s * y) * (1 + (1 - s) * y) *
          ((1 - s) * (1 - s * y) - s * (1 + (1 - s) * y)))) /
        ((1 - s * y) ^ 2 * (1 + (1 - s) * y) ^ 2) ^ 2) x :=
    ContinuousAt.div (by fun_prop) (by fun_prop)
      (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero 2 hxy) (pow_ne_zero 2 h1x)))
  dsimp only [genFunADeriv₂Rest]
  exact ((hc1.add (h2a.mul h2b)).add hc3).congr
    (Eventually.of_forall fun s ↦ by dsimp only [Pi.add_apply, Pi.mul_apply])

private lemma tendsto_sub_one_log_mul :
    Tendsto (fun x : ℝ ↦ (1 - x) * Real.log (1 - x)) (𝓝[<] 1) (𝓝 0) := by
  have ht_sub : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_const.sub continuous_id).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds |>.trans_eq (by simp))
      (eventually_nhdsWithin_of_forall fun x hx ↦ sub_pos.mpr hx)
  exact ((tendsto_log_mul_rpow_nhdsGT_zero one_pos).comp ht_sub).congr fun x ↦ by
    dsimp only [Function.comp_apply]; simp [mul_comm]

/-- Second `y`-derivative power series of `genFunAReal` on `|x| < 1, |y| < 1, 1 + y - xy ≠ 0`. -/
theorem genFunA_second_deriv_y_hasSum {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1)
    (hd : 1 + y - x * y ≠ 0) :
    HasSum (fun m : ℕ ↦
      ((m + 2 : ℝ) * (m + 1 : ℝ) * ∑' n : ℕ, (recipBinom n (m + 2) : ℝ) * x ^ n) * y ^ m)
      (deriv (deriv (genFunAReal x)) y) := by
  have hxy : |x * y| < 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y, abs_lt.mp hx, abs_lt.mp hy]
  have hev : ∀ᶠ z in 𝓝 y, genFunAReal x z =
      ∑' p : ℕ × ℕ, (recipBinom p.1 p.2 : ℝ) * x ^ p.1 * z ^ p.2 := by
    filter_upwards [(isOpen_bivDomain x).mem_nhds ⟨hy, hxy, hd⟩] with z hz
    exact (genFunA_real_hasSum hx hz.2.1 hz.2.2).1.tsum_eq.symm
  refine second_deriv_hasSum_of_biv (c := fun n m ↦ (recipBinom n m : ℝ))
    (f := genFunAReal x) (fun n m ↦ ?_) hx hy hev
  rw [Real.norm_eq_abs, abs_of_nonneg (Rat.cast_nonneg.mpr (recipBinom_nonneg n m))]
  exact_mod_cast recipBinom_le_one n m

/-- Limit as $x \to 1^-$ of $\partial_y^2 A(x, y)$ for $y \in (-1/2, 1/2)$. -/
theorem genFunA_second_deriv_y_tendsto_one {y : ℝ} (hy : y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    Tendsto (fun x : ℝ ↦ deriv (deriv (genFunAReal x)) y) (𝓝[<] 1)
      (𝓝 ((-y ^ 2 + 3 * y - 4) / (y - 1) ^ 3)) := by
  have h1y : 0 < 1 - y := by linarith [hy.2]
  have hev : ∀ᶠ x : ℝ in 𝓝[<] 1, deriv (deriv (genFunAReal x)) y = genFunADeriv₂ x y := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with x hx
    have hbd := domain_deriv_bounds (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩) hy
    exact genFunADeriv₂_eq_deriv_deriv hbd.1 hbd.2.1 hbd.2.2
  rw [tendsto_congr' hev]
  have hlog : Tendsto (fun x : ℝ ↦ -((1 - x) * Real.log (1 - x)) *
      ((2 * (1 - x) * y - 4) / (1 + (1 - x) * y) ^ 4)) (𝓝[<] 1) (𝓝 0) := by
    have ht_fac : Tendsto (fun x : ℝ ↦ (2 * (1 - x) * y - 4) / (1 + (1 - x) * y) ^ 4)
        (𝓝[<] 1) (𝓝 (-4 : ℝ)) := by
      have hc : ContinuousAt (fun x : ℝ ↦ (2 * (1 - x) * y - 4) / (1 + (1 - x) * y) ^ 4) 1 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h0 := tendsto_sub_one_log_mul.neg.mul ht_fac; rw [neg_zero, zero_mul] at h0; exact h0
  have hrest : Tendsto (fun x : ℝ ↦ genFunADeriv₂Rest x y) (𝓝[<] 1)
      (𝓝 ((-y ^ 2 + 3 * y - 4) / (y - 1) ^ 3)) := by
    have hcont := continuousAt_genFunADeriv₂Rest (x := 1) (y := y) (by simp [h1y.ne']) (by simp)
    have hval : genFunADeriv₂Rest 1 y = (-y ^ 2 + 3 * y - 4) / (y - 1) ^ 3 := by
      dsimp only [genFunADeriv₂Rest]
      simp only [sub_self, zero_mul, add_zero, sub_zero, one_pow, mul_one, one_mul, div_one,
        neg_zero]
      field_simp [h1y.ne', (by linarith : y - 1 ≠ 0)]; ring
    exact hval ▸ (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  have hsum := hlog.add hrest; rw [zero_add] at hsum
  exact hsum.congr fun x ↦ by dsimp only [genFunADeriv₂]

/-- **Theorem `\eqref{inf-col-A}`** (lines 1101--1122): for all `2 ≤ m`,
$\sum_{n = m}^\infty \binom{n}{m}^{-1} = \frac{m}{m - 1}$. -/
theorem inf_col_A_hasSum {m : ℕ} (hm : 2 ≤ m) :
    HasSum (fun n : ℕ ↦ (recipBinom (n + m) m : ℝ)) ((m : ℝ) / ((m : ℝ) - 1)) ∧
    HasSum (fun n : ℕ ↦ (recipBinom n m : ℝ)) ((m : ℝ) / ((m : ℝ) - 1)) := by
  have hcoeff := col_tsum_eq_of_second_deriv_limit (c := fun n k ↦ (recipBinom n k : ℝ))
    (f := genFunAReal) (L := fun y ↦ (-y ^ 2 + 3 * y - 4) / (y - 1) ^ 3)
    (b := fun k ↦ ((k : ℝ) + 2) ^ 2)
    (fun hm' ↦ recipBinom_col_summable hm')
    (fun {_} hm' {_} hx' ↦ recipBinom_col_norm_sum_le_two hm' hx')
    (fun {x y} hx hy ↦ genFunA_second_deriv_y_hasSum (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩)
      (abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩) (by
        have h1x : 0 < 1 - x := by linarith [hx.2]
        have : 0 < 1 + (1 - x) * y := by nlinarith [hx.1, hy.1, hy.2]
        linarith))
    (fun hy ↦ genFunA_second_deriv_y_tendsto_one hy)
    (fun {y} hy ↦ by
      have hy_norm : ‖y‖ < 1 := by
        rw [Real.norm_eq_abs]; exact abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hfin : HasSum (fun k : ℕ ↦ ((k : ℝ) + 2) ^ 2 * y ^ k)
          ((∑ j ∈ Finset.range 3,
            (Nat.stirlingSecond 2 j : ℝ) * (j.factorial : ℝ) * y ^ j / (1 - y) ^ (j + 1)) +
            4 * (y / (1 - y) ^ 2) + 4 * (1 - y)⁻¹) :=
        (((hasSum_pow_mul_geometric_of_norm_lt_one 2 hy_norm).add
          ((hasSum_coe_mul_geometric_of_norm_lt_one hy_norm).mul_left 4)).add
          ((hasSum_geometric_of_norm_lt_one hy_norm).mul_left 4)).congr_fun fun k ↦ by ring
      refine hfin.trans_eq (congrArg 𝓝 ?_)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        show Nat.stirlingSecond 2 0 = 0 by decide, show Nat.stirlingSecond 2 1 = 1 by decide,
        show Nat.stirlingSecond 2 2 = 1 by decide]
      simp only [Nat.cast_zero, Nat.cast_one, Nat.factorial_zero, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat, pow_zero, pow_one, zero_mul, zero_div, zero_add,
        one_mul, show (1 : ℕ) + 1 = 2 by rfl, show (2 : ℕ) + 1 = 3 by rfl]
      have h1y : 1 - y ≠ 0 := by linarith [hy.2]
      rw [show (y - 1) ^ 3 = -((1 - y) ^ 3) by ring]; field_simp [h1y]; ring) (m - 2)
  have hm2_cast : ((m - 2 : ℕ) : ℝ) + 2 = (m : ℝ) := by exact_mod_cast (by omega : m - 2 + 2 = m)
  rw [hm2_cast, show ((m - 2 : ℕ) : ℝ) + 1 = (m : ℝ) - 1 by linarith,
    show m - 2 + 2 = m by omega] at hcoeff
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ m from by exact_mod_cast hm]
  have hts : (∑' n : ℕ, (recipBinom n m : ℝ)) = (m : ℝ) / ((m : ℝ) - 1) := by
    apply mul_left_cancel₀ (mul_ne_zero hm0 hm1)
    calc (m : ℝ) * ((m : ℝ) - 1) * (∑' n : ℕ, (recipBinom n m : ℝ)) = (m : ℝ) ^ 2 := hcoeff
      _ = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) / ((m : ℝ) - 1)) := by field_simp [hm1]
  have hfull : HasSum (fun n : ℕ ↦ (recipBinom n m : ℝ)) ((m : ℝ) / ((m : ℝ) - 1)) :=
    hts ▸ (recipBinom_col_summable hm).hasSum
  have hshift : HasSum (fun n : ℕ ↦ (recipBinom (n + m) m : ℝ)) ((m : ℝ) / ((m : ℝ) - 1)) := by
    have hz : ∑ i ∈ Finset.range m, (recipBinom i m : ℝ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [recipBinom_of_lt (Finset.mem_range.mp hi), Rat.cast_zero]
    rw [hasSum_nat_add_iff m (f := fun n : ℕ ↦ (recipBinom n m : ℝ)), hz, add_zero]; exact hfull
  exact ⟨hshift, hfull⟩

private lemma genFunI_col_summable {m : ℕ} (hm : 2 ≤ m) :
    Summable (fun n : ℕ ↦ ((bivCoeff n m genFunI : ℚ) : ℝ)) := by
  have hdom : ∀ n : ℕ, 0 ≤ ((bivCoeff n m genFunI : ℚ) : ℝ) ∧
      ((bivCoeff n m genFunI : ℚ) : ℝ) ≤ (recipBinom (n - 1) m : ℝ) := fun n ↦ by
    cases n with
    | zero =>
      simp only [Nat.zero_sub, bivCoeff_genFunI, ite_true, Rat.cast_zero,
        recipBinom_of_lt (by omega : 0 < m), le_refl, and_self]
    | succ k =>
      rw [bivCoeff_genFunI, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)),
        Nat.add_sub_cancel]; push_cast
      have hpos : (0 : ℝ) ≤ (recipBinom k m : ℝ) := by exact_mod_cast recipBinom_nonneg k m
      exact ⟨mul_nonneg (by positivity) hpos, mul_le_of_le_one_left hpos
        (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))⟩
  exact ((summable_nat_add_iff 1).mp (recipBinom_col_summable hm)).of_nonneg_of_le
    (fun n ↦ (hdom n).1) (fun n ↦ (hdom n).2)

private lemma genFunI_col_norm_sum_le_two {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : |x| ≤ 1) :
    ∑' n : ℕ, ‖((bivCoeff n m genFunI : ℚ) : ℝ) * x ^ n‖ ≤ 2 := by
  have hle (n : ℕ) : ‖((bivCoeff n m genFunI : ℚ) : ℝ) * x ^ n‖ ≤ (recipBinom (n - 1) m : ℝ) := by
    cases n with
    | zero => simp only [pow_zero, mul_one, Nat.zero_sub, bivCoeff_genFunI, ite_true,
        Rat.cast_zero, norm_zero, recipBinom_of_lt (by omega : 0 < m), le_refl]
    | succ k =>
      rw [bivCoeff_genFunI, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)),
        Nat.add_sub_cancel]; push_cast
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv,
        abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1),
        abs_of_nonneg (Rat.cast_nonneg.mpr (recipBinom_nonneg k m)), abs_pow]
      have hpos : (0 : ℝ) ≤ (recipBinom k m : ℝ) := Rat.cast_nonneg.mpr (recipBinom_nonneg k m)
      have h1 : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have h2 : |x| ^ (k + 1) ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
      simpa using mul_le_mul (mul_le_of_le_one_left hpos h1) h2 (by positivity) hpos
  have hshift : Summable (fun n : ℕ ↦ (recipBinom (n - 1) m : ℝ)) :=
    (summable_nat_add_iff 1).mp (recipBinom_col_summable hm)
  have hts : (∑' n : ℕ, (recipBinom (n - 1) m : ℝ)) = ∑' n : ℕ, (recipBinom n m : ℝ) := by
    rw [hshift.tsum_eq_zero_add, recipBinom_of_lt (by omega : 0 < m), Rat.cast_zero, zero_add]; rfl
  exact ((hshift.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle).tsum_le_tsum hle hshift).trans
    (hts ▸ recipBinom_col_sum_le_two hm)

/-- Second `y`-derivative power series of `genFunIReal` on `x ∈ [0, 1), y ∈ (-1, 1)`. -/
theorem genFunI_second_deriv_y_hasSum {x y : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    HasSum (fun m : ℕ ↦
      ((m + 2 : ℝ) * (m + 1 : ℝ) * ∑' n : ℕ, ((bivCoeff n (m + 2) genFunI : ℚ) : ℝ) * x ^ n) *
        y ^ m)
      (deriv (deriv (genFunIReal x)) y) := by
  have hx1 : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  have hy1 : |y| < 1 := abs_lt.mpr hy
  have hxy : |x * y| < 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y, abs_lt.mp hx1, abs_lt.mp hy1]
  have hd : 1 + y - x * y ≠ 0 := by
    have : 0 < 1 + (1 - x) * y := by nlinarith [hy.1, hx.1, (by linarith [hx.2] : 0 < 1 - x)]
    linarith
  have hev : ∀ᶠ z in 𝓝 y, genFunIReal x z =
      ∑' p : ℕ × ℕ, ((bivCoeff p.1 p.2 genFunI : ℚ) : ℝ) * x ^ p.1 * z ^ p.2 := by
    filter_upwards [(isOpen_bivDomain x).mem_nhds ⟨hy1, hxy, hd⟩] with z hz
    exact (genFunI_real_hasSum hx1 hz.2.1 hz.2.2).1.tsum_eq.symm
  refine second_deriv_hasSum_of_biv (c := fun n m ↦ ((bivCoeff n m genFunI : ℚ) : ℝ))
    (f := genFunIReal x) (fun n m ↦ ?_) hx1 hy1 hev
  cases n with
  | zero => simp
  | succ k =>
    rw [bivCoeff_genFunI, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)),
      Nat.add_sub_cancel]; push_cast
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1),
      abs_of_nonneg (Rat.cast_nonneg.mpr (recipBinom_nonneg k m))]
    exact (mul_le_of_le_one_left (Rat.cast_nonneg.mpr (recipBinom_nonneg k m))
      (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))).trans
      (by exact_mod_cast recipBinom_le_one k m)

private noncomputable def genFunIDeriv₁ (x z : ℝ) : ℝ :=
  let a := 1 - x; let u := 1 + a * z; let v := 1 - x * z;
  Real.log a * (a / u ^ 2) + x / (v * u) + a * Real.log v / u ^ 2

private noncomputable def genFunIDeriv₂Rest (x z : ℝ) : ℝ :=
  let a := 1 - x; let u := 1 + a * z; let v := 1 - x * z;
  x * (x * u - a * v) / (v ^ 2 * u ^ 2) - a * x / (v * u ^ 2) - 2 * a ^ 2 * Real.log v / u ^ 3

private noncomputable def genFunIDeriv₂ (x z : ℝ) : ℝ :=
  let a := 1 - x; let u := 1 + a * z;
  -(2 * a * (a * Real.log a) / u ^ 3) + genFunIDeriv₂Rest x z

private lemma hasDerivAt_genFunIReal_twice {x z : ℝ} (ha : 0 < 1 - x) (hv : 0 < 1 - x * z)
    (hu : 1 + (1 - x) * z ≠ 0) :
    HasDerivAt (genFunIReal x) (genFunIDeriv₁ x z) z ∧
    HasDerivAt (genFunIDeriv₁ x) (genFunIDeriv₂ x z) z := by
  let a := 1 - x
  have hu_d (w : ℝ) : HasDerivAt (fun s : ℝ ↦ 1 + a * s) a w := by
    simpa using ((hasDerivAt_id w).const_mul a).const_add 1
  have hv_d (w : ℝ) : HasDerivAt (fun s : ℝ ↦ 1 - x * s) (-x) w := by
    simpa using ((hasDerivAt_id w).const_mul x).const_sub 1
  have hinv_u : HasDerivAt (fun s : ℝ ↦ (1 + a * s)⁻¹) (-a / (1 + a * z) ^ 2) z :=
    ((hu_d z).inv hu).congr_deriv (by ring)
  have hlogv : HasDerivAt (fun s : ℝ ↦ Real.log (1 - x * s)) (-x / (1 - x * z)) z := by
    simpa [div_eq_mul_inv] using (hv_d z).log hv.ne'
  have hd_I : HasDerivAt (genFunIReal x) (genFunIDeriv₁ x z) z := by
    have hev : genFunIReal x =ᶠ[𝓝 z] (fun s : ℝ ↦ -Real.log a * (1 + a * s)⁻¹ -
        Real.log (1 - x * s) * (1 + a * s)⁻¹) := by
      filter_upwards [(isOpen_lt continuous_const
        (by fun_prop : Continuous fun s : ℝ ↦ 1 - x * s)).mem_nhds hv] with s hs
      rw [genFunIReal_def, Real.log_mul ha.ne' hs.ne',
        show (x - 1) * s - 1 = -(1 + a * s) by dsimp only [a]; ring, div_neg]
      dsimp only [a]; ring
    refine (((hinv_u.const_mul (-Real.log a)).sub (hlogv.mul hinv_u)).congr_of_eventuallyEq
      hev).congr_deriv ?_
    dsimp only [genFunIDeriv₁, a]; field_simp [hv.ne', hu]; ring
  have hinv_u2 : HasDerivAt (fun s : ℝ ↦ (1 + a * s) ^ 2) (2 * a * (1 + a * z)) z := by
    simpa using (hasDerivAt_linear_pow 1 a z 2).congr_deriv (by ring)
  have h1 : HasDerivAt (fun s : ℝ ↦ a / (1 + a * s) ^ 2) (-2 * a ^ 2 / (1 + a * z) ^ 3) z := by
    refine ((hasDerivAt_const z a).div hinv_u2 (pow_ne_zero 2 hu)).congr_deriv ?_
    field_simp [hu]; ring
  have h2 : HasDerivAt (fun s : ℝ ↦ x / ((1 - x * s) * (1 + a * s)))
      (x * (x * (1 + a * z) - a * (1 - x * z)) / ((1 - x * z) ^ 2 * (1 + a * z) ^ 2)) z := by
    have hq := (hasDerivAt_const z x).div ((hv_d z).mul (hu_d z)) (mul_ne_zero hv.ne' hu)
    refine (hq.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    dsimp only [Pi.mul_apply]; field_simp [hv.ne', hu]; ring
  have h3 : HasDerivAt (fun s : ℝ ↦ a * Real.log (1 - x * s) / (1 + a * s) ^ 2)
      (-a * x / ((1 - x * z) * (1 + a * z) ^ 2) -
        2 * a ^ 2 * Real.log (1 - x * z) / (1 + a * z) ^ 3) z := by
    refine ((hlogv.const_mul a).div hinv_u2 (pow_ne_zero 2 hu)).congr_deriv ?_
    field_simp [hv.ne', hu]
  have hd_I1 : HasDerivAt (genFunIDeriv₁ x) (genFunIDeriv₂ x z) z := by
    refine ((((h1.const_mul (Real.log a)).add h2).add h3).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by
        dsimp only [genFunIDeriv₁, Pi.add_apply, Pi.mul_apply])).congr_deriv ?_
    dsimp only [genFunIDeriv₂, genFunIDeriv₂Rest, a]; field_simp [hv.ne', hu]; ring
  exact ⟨hd_I, hd_I1⟩

/-- Limit as $x \to 1^-$ of $\partial_y^2 I(x, y)$ for $y \in (-1/2, 1/2)$. -/
theorem genFunI_second_deriv_y_tendsto_one {y : ℝ} (hy : y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    Tendsto (fun x : ℝ ↦ deriv (deriv (genFunIReal x)) y) (𝓝[<] 1) (𝓝 (1 / (1 - y) ^ 2)) := by
  have h1y : 0 < 1 - y := by linarith [hy.2]
  have hev : ∀ᶠ x : ℝ in 𝓝[<] 1, deriv (deriv (genFunIReal x)) y = genFunIDeriv₂ x y := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with x hx
    have hbd := domain_deriv_bounds (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩) hy
    have hder_ev : deriv (genFunIReal x) =ᶠ[𝓝 y] genFunIDeriv₁ x := by
      filter_upwards [(isOpen_derivDomain x).mem_nhds ⟨hbd.2.1, hbd.2.2⟩] with z hz
      exact (hasDerivAt_genFunIReal_twice hbd.1 hz.1 hz.2).1.deriv
    exact ((hasDerivAt_genFunIReal_twice hbd.1 hbd.2.1 hbd.2.2).2.congr_of_eventuallyEq
      hder_ev).deriv
  rw [tendsto_congr' hev]
  have hlog : Tendsto (fun x : ℝ ↦ -(2 * (1 - x) * ((1 - x) * Real.log (1 - x)) /
      (1 + (1 - x) * y) ^ 3)) (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ 2 * (1 - x) / (1 + (1 - x) * y) ^ 3) 1 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
    have hmul := ((by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x : ℝ ↦ 2 * (1 - x) / (1 + (1 - x) * y) ^ 3) (𝓝[<] 1) (𝓝 0)).mul
      tendsto_sub_one_log_mul).neg
    rw [mul_zero, neg_zero] at hmul; exact hmul.congr fun x ↦ by ring
  have hrest : Tendsto (fun x : ℝ ↦ genFunIDeriv₂Rest x y) (𝓝[<] 1) (𝓝 (1 / (1 - y) ^ 2)) := by
    have hc1 : ContinuousAt (fun x : ℝ ↦
        x * (x * (1 + (1 - x) * y) - (1 - x) * (1 - x * y)) /
          ((1 - x * y) ^ 2 * (1 + (1 - x) * y) ^ 2)) 1 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [h1y.ne'])
    have hc2 : ContinuousAt (fun x : ℝ ↦
        (1 - x) * x / ((1 - x * y) * (1 + (1 - x) * y) ^ 2)) 1 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [h1y.ne'])
    have hc3 : ContinuousAt (fun x : ℝ ↦
        2 * (1 - x) ^ 2 * Real.log (1 - x * y) / (1 + (1 - x) * y) ^ 3) 1 :=
      ContinuousAt.div ((by fun_prop : ContinuousAt (fun x : ℝ ↦ 2 * (1 - x) ^ 2) 1).mul
        (ContinuousAt.log (by fun_prop) (by simp [h1y.ne']))) (by fun_prop) (by simp)
    have hcont : ContinuousAt (fun x : ℝ ↦ genFunIDeriv₂Rest x y) 1 := by
      dsimp only [genFunIDeriv₂Rest]; exact (hc1.sub hc2).sub hc3
    have hval : genFunIDeriv₂Rest 1 y = 1 / (1 - y) ^ 2 := by
      dsimp only [genFunIDeriv₂Rest]
      simp only [sub_self, zero_mul, add_zero, one_pow, mul_one, one_mul, sub_zero, sq,
        div_eq_mul_inv]; ring
    exact hval ▸ (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  have hsum := hlog.add hrest; rw [zero_add] at hsum
  exact hsum.congr fun x ↦ by dsimp only [genFunIDeriv₂]

/-- **Theorem `\eqref{inf-col-I}`** (lines 1124--1145): for all `2 ≤ m`,
$\sum_{n = m + 1}^\infty \frac{1}{n \binom{n - 1}{m}} = \frac{1}{m}$. -/
theorem inf_col_I_hasSum {m : ℕ} (hm : 2 ≤ m) :
    HasSum (fun n : ℕ ↦ ((n + m + 1 : ℝ))⁻¹ * (recipBinom (n + m) m : ℝ)) ((m : ℝ)⁻¹) ∧
    HasSum (fun n : ℕ ↦ if n < m + 1 then 0 else (n : ℝ)⁻¹ * (recipBinom (n - 1) m : ℝ))
      ((m : ℝ)⁻¹) := by
  have hcoeff := col_tsum_eq_of_second_deriv_limit
    (c := fun n k ↦ ((bivCoeff n k genFunI : ℚ) : ℝ))
    (f := genFunIReal) (L := fun y ↦ 1 / (1 - y) ^ 2) (b := fun k ↦ (k : ℝ) + 1)
    (fun hm' ↦ genFunI_col_summable hm')
    (fun {_} hm' {_} hx' ↦ genFunI_col_norm_sum_le_two hm' hx')
    (fun hx hy ↦ genFunI_second_deriv_y_hasSum ⟨hx.1.le, hx.2⟩
      ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    (fun hy ↦ genFunI_second_deriv_y_tendsto_one hy)
    (fun {y} hy ↦ by
      have hy_norm : ‖y‖ < 1 := by
        rw [Real.norm_eq_abs]; exact abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hcomb : HasSum (fun k : ℕ ↦ ((k : ℝ) + 1) * y ^ k) (y / (1 - y) ^ 2 + (1 - y)⁻¹) :=
        ((hasSum_coe_mul_geometric_of_norm_lt_one hy_norm).add
          (hasSum_geometric_of_norm_lt_one hy_norm)).congr_fun fun k ↦ by ring
      refine hcomb.trans_eq (congrArg 𝓝 ?_)
      have h1y : 1 - y ≠ 0 := by linarith [hy.2]
      field_simp [h1y]; ring) (m - 2)
  have hm2_cast : ((m - 2 : ℕ) : ℝ) + 2 = (m : ℝ) := by exact_mod_cast (by omega : m - 2 + 2 = m)
  rw [hm2_cast, show ((m - 2 : ℕ) : ℝ) + 1 = (m : ℝ) - 1 by linarith,
    show m - 2 + 2 = m by omega] at hcoeff
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ m from by exact_mod_cast hm]
  have hts : (∑' n : ℕ, ((bivCoeff n m genFunI : ℚ) : ℝ)) = (m : ℝ)⁻¹ := by
    apply mul_left_cancel₀ (mul_ne_zero hm0 hm1)
    calc (m : ℝ) * ((m : ℝ) - 1) * (∑' n : ℕ, ((bivCoeff n m genFunI : ℚ) : ℝ)) =
          (m : ℝ) - 1 := hcoeff
      _ = (m : ℝ) * ((m : ℝ) - 1) * (m : ℝ)⁻¹ := by field_simp [hm0]
  have hfull : HasSum
      (fun n : ℕ ↦ if n < m + 1 then 0 else (n : ℝ)⁻¹ * (recipBinom (n - 1) m : ℝ))
      ((m : ℝ)⁻¹) := by
    refine (hts ▸ (genFunI_col_summable hm).hasSum).congr_fun fun n ↦ ?_
    by_cases hn : n < m + 1
    · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hn hc), bivCoeff_genFunI_zero_of_le (by omega),
        Rat.cast_zero]
    · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hn), bivCoeff_genFunI,
        ite_eq_right_iff.mpr (fun hc ↦ absurd hc (by omega : n ≠ 0))]; push_cast; rfl
  have hshift : HasSum (fun n : ℕ ↦ ((n + m + 1 : ℝ))⁻¹ * (recipBinom (n + m) m : ℝ))
      ((m : ℝ)⁻¹) := by
    have hz : ∑ i ∈ Finset.range (m + 1),
        (if i < m + 1 then (0 : ℝ) else (i : ℝ)⁻¹ * (recipBinom (i - 1) m : ℝ)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦
        ite_eq_left_iff.mpr (fun hc ↦ absurd (Finset.mem_range.mp hi) hc)
    have h' : HasSum (fun n : ℕ ↦
        if n + (m + 1) < m + 1 then (0 : ℝ)
        else ((n + (m + 1) : ℕ) : ℝ)⁻¹ * (recipBinom (n + (m + 1) - 1) m : ℝ)) ((m : ℝ)⁻¹) := by
      rw [hasSum_nat_add_iff (m + 1) (f := fun n : ℕ ↦
        if n < m + 1 then (0 : ℝ) else (n : ℝ)⁻¹ * (recipBinom (n - 1) m : ℝ)), hz, add_zero]
      exact hfull
    refine h'.congr_fun fun n ↦ ?_
    rw [ite_eq_right_iff.mpr (fun hc ↦ by omega)]; push_cast
    rw [show (n : ℝ) + ((m : ℝ) + 1) = (n : ℝ) + (m : ℝ) + 1 by ring,
      show n + (m + 1) - 1 = n + m by omega]
  exact ⟨hshift, hfull⟩

/-- **Erratum 12 (`\eqref{inf-col-I}`, line 1127)**: the printed lower index $n = m$
has $\binom{m - 1}{m} = 0$, making the literal denominator $m \binom{m - 1}{m}$ vanish; the
genuine positive-denominator sum begins at $n = m + 1$ and evaluates to $1/m$. -/
theorem erratum_inf_col_I_lower_index {m : ℕ} (hm : 2 ≤ m) :
    (m - 1).choose m = 0 ∧ (m : ℝ) * ((m - 1).choose m : ℝ) = 0 ∧
    HasSum (fun n : ℕ ↦ ((n + m + 1 : ℝ))⁻¹ * (recipBinom (n + m) m : ℝ)) ((m : ℝ)⁻¹) := by
  have h0 : (m - 1).choose m = 0 := Nat.choose_eq_zero_of_lt (by omega)
  exact ⟨h0, by simp [h0], (inf_col_I_hasSum hm).1⟩

end InfColAAndI

/-! ### Section 4.3.3: Even-Row Infinite Column Sum `inf-col-A1` -/

section InfColA1

/-- Explicit closed-form correction constant $C_m$ in `\eqref{inf-col-A1}` (line 1154):
$C_m = (-1)^m \left(m \cdot 2^{m - 2} \left(\log 2 - \sum_{r = 1}^{m - 1} \frac{1}{r 2^r}\right) -
\frac{m}{2(m - 1)}\right)$. -/
noncomputable def evenRowColConst (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m *
    ((m : ℝ) * 2 ^ (m - 2) *
        (Real.log 2 - ∑ r ∈ Finset.Icc 1 (m - 1), ((r : ℝ) * 2 ^ r)⁻¹) -
      (m : ℝ) / (2 * ((m : ℝ) - 1)))

/-- Definitional unfolding of `Papers.arxiv_2602_07822.evenRowColConst`. -/
theorem evenRowColConst_def (m : ℕ) :
    evenRowColConst m =
      (-1 : ℝ) ^ m *
        ((m : ℝ) * 2 ^ (m - 2) *
            (Real.log 2 - ∑ r ∈ Finset.Icc 1 (m - 1), ((r : ℝ) * 2 ^ r)⁻¹) -
          (m : ℝ) / (2 * ((m : ℝ) - 1))) := by rfl

/-- Explicit specialization $C_2 = 2 \log 2 - 2$. -/
theorem evenRowColConst_two : evenRowColConst 2 = 2 * Real.log 2 - 2 := by
  rw [evenRowColConst_def, show Finset.Icc 1 (2 - 1) = {1} by decide]; norm_num; ring

/-- Explicit specialization $C_3 = \frac{9}{2} - 6 \log 2$. -/
theorem evenRowColConst_three : evenRowColConst 3 = 9 / 2 - 6 * Real.log 2 := by
  rw [evenRowColConst_def, show Finset.Icc 1 (3 - 1) = {1, 2} by decide,
    Finset.sum_pair (by decide)]; norm_num; ring

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  have hint : ∀ t : Finset ι, (∀ i ∈ t, IntervalIntegrable (f i) volume a b) →
      IntervalIntegrable (fun x ↦ ∑ i ∈ t, f i x) volume a b ∧
      (∫ x in a..b, ∑ i ∈ t, f i x) = ∑ i ∈ t, ∫ x in a..b, f i x := fun t ht ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      obtain ⟨ih1, ih2⟩ := ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj)
      have hfi := ht i (Finset.mem_insert_self i t)
      simp only [Finset.sum_insert hi]
      exact ⟨hfi.add ih1, by rw [intervalIntegral.integral_add hfi ih1, ih2]⟩
  exact (hint s hf).2

private lemma recipBinom_eq_mul_betaIntegral {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (recipBinom (m + k) m : ℝ) = (m : ℝ) * ∫ t in (0 : ℝ)..1, t ^ (m - 1) * (1 - t) ^ k := by
  induction k with
  | zero =>
    rw [Nat.add_zero, recipBinom_self, Rat.cast_one]; simp only [pow_zero, mul_one, integral_pow]
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    rw [show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) from by exact_mod_cast (by omega : m - 1 + 1 = m),
      show m - 1 + 1 = m by omega, one_pow, zero_pow (by omega : m ≠ 0), sub_zero, one_div,
      mul_inv_cancel₀ hm_ne]
  | succ k ih =>
    let I : ℕ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..1, t ^ (m - 1) * (1 - t) ^ r
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hstep_ibp : I (k + 1) =
        ((k : ℝ) + 1) / (m : ℝ) * ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ k := by
      have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ s ^ m / (m : ℝ)) (t ^ (m - 1)) t := fun t _ ↦ by
        simpa [hm_ne] using ((hasDerivAt_pow m t).div_const (m : ℝ)).congr_deriv
          (by field_simp [hm_ne])
      have hv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (k + 1)) (-((k : ℝ) + 1) * (1 - t) ^ k) t :=
        fun t _ ↦ ((((by simpa using (hasDerivAt_id t).const_sub 1 :
          HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t).pow (k + 1)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by push_cast; ring))
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
        ((by fun_prop : Continuous fun t : ℝ ↦ t ^ (m - 1)).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun t : ℝ ↦ -((k : ℝ) + 1) * (1 - t) ^ k).intervalIntegrable
          0 1)
      have hbnd : (1 : ℝ) ^ m / (m : ℝ) * (1 - 1) ^ (k + 1) -
          (0 : ℝ) ^ m / (m : ℝ) * (1 - 0) ^ (k + 1) = 0 := by
        rw [sub_self, zero_pow (Nat.succ_ne_zero k), zero_pow (by omega : m ≠ 0)]; ring
      have hcongr : ∫ t in (0 : ℝ)..1, (t ^ m / (m : ℝ)) * (-((k : ℝ) + 1) * (1 - t) ^ k) =
          -(((k : ℝ) + 1) / (m : ℝ)) * ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ k := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      change I (k + 1) = _; dsimp only [I]; linarith
    have hsplit : (∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ k) = I k - I (k + 1) := by
      dsimp only [I]
      rw [← intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun t : ℝ ↦ t ^ (m - 1) * (1 - t) ^ k).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun t : ℝ ↦ t ^ (m - 1) * (1 - t) ^ (k + 1)).intervalIntegrable
          0 1)]
      exact intervalIntegral.integral_congr fun t _ ↦ by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
        ring
    have hmk_ne : (m : ℝ) + (k : ℝ) + 1 ≠ 0 := by positivity
    have hI_rel : I (k + 1) = ((k : ℝ) + 1) / ((m : ℝ) + (k : ℝ) + 1) * I k := by
      have hmI : (m : ℝ) * I (k + 1) = ((k : ℝ) + 1) * (I k - I (k + 1)) := by
        rw [← hsplit, hstep_ibp]; field_simp [hm_ne]
      apply mul_left_cancel₀ hmk_ne; field_simp [hmk_ne]; linarith
    have hch_rel : ((m + (k + 1)).choose m : ℝ) * ((k : ℝ) + 1) =
        ((m : ℝ) + (k : ℝ) + 1) * ((m + k).choose m : ℝ) := by
      exact_mod_cast (by
        have hf1 := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ m + k)
        have hf2 := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ m + (k + 1))
        rw [Nat.add_sub_cancel_left] at hf1 hf2
        apply mul_right_cancel₀ (mul_pos (Nat.factorial_pos m) (Nat.factorial_pos k)).ne'
        calc (m + (k + 1)).choose m * (k + 1) * (m.factorial * k.factorial)
            = (m + (k + 1)).choose m * m.factorial * (k + 1).factorial := by
                rw [Nat.factorial_succ]; ring
          _ = (m + k + 1) * (m + k).factorial := by
                rw [hf2, show m + (k + 1) = m + k + 1 by omega, Nat.factorial_succ]
          _ = (m + k + 1) * (m + k).choose m * (m.factorial * k.factorial) := by
                rw [← hf1]; ring :
        (m + (k + 1)).choose m * (k + 1) = (m + k + 1) * (m + k).choose m)
    have hch1 : 0 < ((m + k).choose m : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : m ≤ m + k)
    have hch2 : 0 < ((m + (k + 1)).choose m : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : m ≤ m + (k + 1))
    rw [recipBinom_def] at ih ⊢; push_cast at ih ⊢
    calc (((m + (k + 1)).choose m : ℝ))⁻¹
        = ((k : ℝ) + 1) / ((m : ℝ) + (k : ℝ) + 1) * (((m + k).choose m : ℝ))⁻¹ := by
          field_simp [hch1.ne', hch2.ne', hmk_ne]; linarith [hch_rel]
      _ = (m : ℝ) * I (k + 1) := by rw [ih, hI_rel]; ring

private lemma sum_range_succ_eq_Icc (f : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range k, f (j + 1) = ∑ r ∈ Finset.Icc 1 k, f r := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [Finset.sum_range_succ, ih, hIcc, Finset.sum_insert (by simp)]; ring

private lemma integral_pow_div_two_sub (m : ℕ) :
    (∫ t in (0 : ℝ)..1, t ^ (m - 1) / (2 - t)) =
      2 ^ (m - 1) * (Real.log 2 - ∑ r ∈ Finset.Icc 1 (m - 1), ((r : ℝ) * 2 ^ r)⁻¹) := by
  let k : ℕ := m - 1
  have hpoly (t : ℝ) : t ^ k =
      2 ^ k - (2 - t) * ∑ j ∈ Finset.range k, (2 : ℝ) ^ (k - 1 - j) * t ^ j := by
    have htel := Finset.sum_range_sub' (fun j ↦ (2 : ℝ) ^ (k - j) * t ^ j) k
    have hterm : ∀ j ∈ Finset.range k,
        (2 : ℝ) ^ (k - j) * t ^ j - (2 : ℝ) ^ (k - (j + 1)) * t ^ (j + 1) =
          (2 - t) * ((2 : ℝ) ^ (k - 1 - j) * t ^ j) := fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj
      have hpow1 : (2 : ℝ) ^ (k - j) = 2 * (2 : ℝ) ^ (k - 1 - j) := by
        rw [← pow_succ', show k - 1 - j + 1 = k - j by omega]
      rw [hpow1, show k - (j + 1) = k - 1 - j by omega, pow_succ]; ring
    rw [Finset.mul_sum, ← Finset.sum_congr rfl hterm, htel]
    simp only [Nat.sub_zero, pow_zero, mul_one, Nat.sub_self, one_mul]; ring
  have hcongr : ∫ t in (0 : ℝ)..1, t ^ k / (2 - t) = ∫ t in (0 : ℝ)..1,
      (2 ^ k / (2 - t) - ∑ j ∈ Finset.range k, (2 : ℝ) ^ (k - 1 - j) * t ^ j) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      rw [hpoly t]; field_simp [(by linarith [ht.2] : 2 - t ≠ 0)]
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ (2 : ℝ) ^ k / (2 - t)) volume 0 1 :=
    (ContinuousOn.div continuousOn_const (by fun_prop) fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht; linarith [ht.2]).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ ∑ j ∈ Finset.range k, (2 : ℝ) ^ (k - 1 - j) * t ^ j)
      volume 0 1 := (by fun_prop : Continuous fun t : ℝ ↦
    ∑ j ∈ Finset.range k, (2 : ℝ) ^ (k - 1 - j) * t ^ j).intervalIntegrable 0 1
  have hlog2 : ∫ t in (0 : ℝ)..1, (2 - t)⁻¹ = Real.log 2 := by
    rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u⁻¹) 2,
      show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) - 0 = 2 by norm_num,
      integral_inv_of_pos one_pos (by norm_num : (0 : ℝ) < 2), div_one]
  have hsum_int :
      (∫ t in (0 : ℝ)..1, ∑ j ∈ Finset.range k, (2 : ℝ) ^ (k - 1 - j) * t ^ j) =
        2 ^ k * ∑ r ∈ Finset.Icc 1 k, ((r : ℝ) * 2 ^ r)⁻¹ := by
    rw [intervalIntegral_finset_sum (Finset.range k) _ 0 1 fun j _ ↦
      (by fun_prop : Continuous fun t : ℝ ↦
        (2 : ℝ) ^ (k - 1 - j) * t ^ j).intervalIntegrable 0 1]
    have hj_eq : ∀ j ∈ Finset.range k, (∫ t in (0 : ℝ)..1, (2 : ℝ) ^ (k - 1 - j) * t ^ j) =
        2 ^ k * (((j + 1 : ℕ) : ℝ) * 2 ^ (j + 1))⁻¹ := fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj
      rw [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero j),
        sub_zero, one_div]
      have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1 - j) * (2 : ℝ) ^ (j + 1) := by
        rw [← pow_add, show k - 1 - j + (j + 1) = k by omega]
      have h2j : (2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
      rw [hpow, ← Nat.cast_add_one]; field_simp [h2j]
    rw [Finset.sum_congr rfl hj_eq, ← Finset.mul_sum,
      sum_range_succ_eq_Icc (fun r : ℕ ↦ ((r : ℝ) * 2 ^ r)⁻¹) k]
  change ∫ t in (0 : ℝ)..1, t ^ k / (2 - t) = _
  rw [hcongr, intervalIntegral.integral_sub hi1 hi2,
    show (∫ t in (0 : ℝ)..1, (2 : ℝ) ^ k / (2 - t)) = (2 : ℝ) ^ k * ∫ t in (0 : ℝ)..1, (2 - t)⁻¹
      from by simp_rw [div_eq_mul_inv, intervalIntegral.integral_const_mul], hlog2, hsum_int]
  dsimp only [k]; ring

/-- Conditional convergence of the alternating column series for all `1 ≤ m`:
$\sum_{k = 0}^{N - 1} (-1)^{m + k} \binom{m + k}{m}^{-1} \to
(-1)^m m 2^{m - 1}\left(\log 2 - \sum_{r = 1}^{m - 1} \frac{1}{r 2^r}\right)$. -/
theorem alternating_col_tendsto {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (-1 : ℝ) ^ (m + k) * (recipBinom (m + k) m : ℝ))
      atTop (𝓝 ((-1 : ℝ) ^ m * (m : ℝ) * 2 ^ (m - 1) *
        (Real.log 2 - ∑ r ∈ Finset.Icc 1 (m - 1), ((r : ℝ) * 2 ^ r)⁻¹))) := by
  have hgeom (M : ℕ) (t : ℝ) :
      (2 - t) * ∑ k ∈ Finset.range M, (-(1 - t)) ^ k = 1 - (-(1 - t)) ^ M := by
    induction M with
    | zero => simp
    | succ r ihr => rw [Finset.sum_range_succ, mul_add, ihr, pow_succ]; ring
  have hpart (N : ℕ) :
      (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * (recipBinom (m + k) m : ℝ)) =
        ((m : ℝ) * ∫ t in (0 : ℝ)..1, t ^ (m - 1) / (2 - t)) -
        ((m : ℝ) * ∫ t in (0 : ℝ)..1, t ^ (m - 1) * (-(1 - t)) ^ N / (2 - t)) := by
    have hbeta : ∀ k ∈ Finset.range N, (-1 : ℝ) ^ k * (recipBinom (m + k) m : ℝ) =
        ∫ t in (0 : ℝ)..1, (m : ℝ) * (t ^ (m - 1) * (-(1 - t)) ^ k) := fun k _ ↦ by
      rw [recipBinom_eq_mul_betaIntegral hm k, ← mul_assoc, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by
        rw [show -(1 - t) = (-1 : ℝ) * (1 - t) by ring, mul_pow]; ring
    rw [Finset.sum_congr rfl hbeta, ← intervalIntegral_finset_sum (Finset.range N) _ 0 1 fun k _ ↦
      (by fun_prop : Continuous fun t : ℝ ↦
        (m : ℝ) * (t ^ (m - 1) * (-(1 - t)) ^ k)).intervalIntegrable 0 1]
    have hsplit_int :
        (∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range N, (m : ℝ) * (t ^ (m - 1) * (-(1 - t)) ^ k)) =
          ∫ t in (0 : ℝ)..1, ((m : ℝ) * (t ^ (m - 1) / (2 - t)) -
            (m : ℝ) * (t ^ (m - 1) * (-(1 - t)) ^ N / (2 - t))) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le zero_le_one] at ht
        have h2t : 2 - t ≠ 0 := by linarith [ht.2]
        rw [← Finset.mul_sum, ← Finset.mul_sum]; apply mul_left_cancel₀ h2t
        field_simp [h2t]; rw [mul_assoc, mul_left_comm (2 - t), hgeom N t]
    have hiA : IntervalIntegrable (fun t : ℝ ↦ (m : ℝ) * (t ^ (m - 1) / (2 - t))) volume 0 1 :=
      (ContinuousOn.mul continuousOn_const (ContinuousOn.div (by fun_prop) (by fun_prop)
        fun t ht ↦ by rw [Set.uIcc_of_le zero_le_one] at ht; linarith [ht.2])).intervalIntegrable
    have hiB : IntervalIntegrable
        (fun t : ℝ ↦ (m : ℝ) * (t ^ (m - 1) * (-(1 - t)) ^ N / (2 - t))) volume 0 1 :=
      (ContinuousOn.mul continuousOn_const (ContinuousOn.div (by fun_prop) (by fun_prop)
        fun t ht ↦ by rw [Set.uIcc_of_le zero_le_one] at ht; linarith [ht.2])).intervalIntegrable
    rw [hsplit_int, intervalIntegral.integral_sub hiA hiB,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hrem_zero : Tendsto
      (fun N : ℕ ↦ (m : ℝ) * ∫ t in (0 : ℝ)..1, t ^ (m - 1) * (-(1 - t)) ^ N / (2 - t))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (g := fun N : ℕ ↦ (m : ℝ) * ((N : ℝ) + 1)⁻¹) (fun _ ↦ norm_nonneg _)
        (fun N ↦ ?_) ?_)
    · have hnorm_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖t ^ (m - 1) * (-(1 - t)) ^ N / (2 - t)‖ ≤ (1 - t) ^ N := fun t ht ↦ by
        have h1t_nn : 0 ≤ (1 - t) ^ N := pow_nonneg (by linarith [ht.2]) N
        have ht_nn : 0 ≤ t ^ (m - 1) := pow_nonneg ht.1 _
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow, abs_neg,
          abs_of_nonneg ht.1, abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t),
          abs_of_pos (by linarith [ht.2] : 0 < 2 - t)]
        have ht1 : t ^ (m - 1) ≤ 1 := pow_le_one₀ ht.1 ht.2
        have h2t : 1 ≤ 2 - t := by linarith [ht.2]
        calc t ^ (m - 1) * (1 - t) ^ N / (2 - t) ≤ (1 * (1 - t) ^ N) / 1 := by gcongr
          _ = (1 - t) ^ N := by ring
      have hbound := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (ae_of_all volume fun t ht ↦ hnorm_le t ⟨ht.1.le, ht.2⟩)
        ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ N).intervalIntegrable 0 1)
      have hint_1t : ∫ t in (0 : ℝ)..1, (1 - t) ^ N = ((N : ℝ) + 1)⁻¹ := by
        rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ N) 1]
        simp [integral_pow, one_div]
      rw [hint_1t] at hbound
      rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg m)]
      exact mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg m)
    · simpa using (tendsto_const_nhds (x := (m : ℝ))).mul (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  have hmain : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * (recipBinom (m + k) m : ℝ))
      atTop (𝓝 ((m : ℝ) * ∫ t in (0 : ℝ)..1, t ^ (m - 1) / (2 - t))) := by
    have ht := (tendsto_const_nhds (x := (m : ℝ) * ∫ t in (0 : ℝ)..1, t ^ (m - 1) / (2 - t))).sub
      hrem_zero
    rw [sub_zero] at ht; exact ht.congr fun N ↦ (hpart N).symm
  have hfull : Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (-1 : ℝ) ^ (m + k) * (recipBinom (m + k) m : ℝ))
      atTop (𝓝 ((-1 : ℝ) ^ m * ((m : ℝ) * ∫ t in (0 : ℝ)..1, t ^ (m - 1) / (2 - t)))) :=
    (hmain.const_mul ((-1 : ℝ) ^ m)).congr fun N ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_add]; ring
  refine hfull.trans_eq ?_
  rw [integral_pow_div_two_sub m]; simp only [mul_inv, ← inv_pow]; ring

/-- Conditional `HasSum` (over `SummationFilter.conditional ℕ`) for the alternating column
series for all `1 ≤ m`. -/
theorem alternating_col_hasSum_conditional {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ (m + k) * (recipBinom (m + k) m : ℝ))
      ((-1 : ℝ) ^ m * (m : ℝ) * 2 ^ (m - 1) *
        (Real.log 2 - ∑ r ∈ Finset.Icc 1 (m - 1), ((r : ℝ) * 2 ^ r)⁻¹))
      (SummationFilter.conditional ℕ) := by
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  exact alternating_col_tendsto hm

/-- Unconditional `HasSum` for the alternating column series for `2 ≤ m`. -/
theorem alternating_col_hasSum {m : ℕ} (hm : 2 ≤ m) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ (m + k) * (recipBinom (m + k) m : ℝ))
      ((-1 : ℝ) ^ m * (m : ℝ) * 2 ^ (m - 1) *
        (Real.log 2 - ∑ r ∈ Finset.Icc 1 (m - 1), ((r : ℝ) * 2 ^ r)⁻¹)) := by
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖(-1 : ℝ) ^ (m + k) * (recipBinom (m + k) m : ℝ)‖) :=
    ((summable_nat_add_iff m).mpr (recipBinom_col_summable hm)).congr fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Rat.cast_nonneg.mpr (recipBinom_nonneg (m + k) m)), add_comm m k]
  exact (hasSum_iff_tendsto_nat_of_summable_norm hnorm_sum).mpr (alternating_col_tendsto (by omega))

/-- At `m = 1`, the alternating column series (the alternating harmonic series) is only
conditionally convergent and fails unconditional `Summable`. -/
theorem alternating_col_one_not_summable :
    ¬ Summable (fun k : ℕ ↦ (-1 : ℝ) ^ (1 + k) * (recipBinom (1 + k) 1 : ℝ)) := by
  intro hs
  have hn : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ))⁻¹) := hs.norm.congr fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Rat.cast_nonneg.mpr (recipBinom_nonneg (1 + k) 1)), recipBinom_def,
      Nat.choose_one_right, add_comm 1 k]; push_cast; rfl
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1 (f := fun n : ℕ ↦ (n : ℝ)⁻¹)).mp hn)

private lemma hasSum_evenRow_col {m : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ((∑' n : ℕ, (recipBinom n m : ℝ) * (Real.sqrt x) ^ n) +
      (∑' n : ℕ, (recipBinom n m : ℝ) * (-Real.sqrt x) ^ n)) / 2 =
      ∑' n : ℕ, (recipBinom (2 * n) m : ℝ) * x ^ n := by
  have hux : |Real.sqrt x| < 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg x), Real.sqrt_lt' one_pos]; simpa using hx1
  have hs_pos : Summable (fun n : ℕ ↦ (recipBinom n m : ℝ) * (Real.sqrt x) ^ n) :=
    (summable_geometric_of_lt_one (abs_nonneg _) hux).of_norm_bounded fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_nonneg (Rat.cast_nonneg.mpr (recipBinom_nonneg n m))]
      exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast recipBinom_le_one n m)
  have hs_neg : Summable (fun n : ℕ ↦ (recipBinom n m : ℝ) * (-Real.sqrt x) ^ n) :=
    hs_pos.norm.of_norm_bounded fun n ↦ by simp [Real.norm_eq_abs]
  have hcomb : HasSum (fun k : ℕ ↦ if Even k then (recipBinom k m : ℝ) * (Real.sqrt x) ^ k else 0)
      (((∑' n : ℕ, (recipBinom n m : ℝ) * (Real.sqrt x) ^ n) +
        (∑' n : ℕ, (recipBinom n m : ℝ) * (-Real.sqrt x) ^ n)) / 2) := by
    refine ((hs_pos.hasSum.add hs_neg.hasSum).div_const 2).congr_fun fun k ↦ ?_
    rcases Nat.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd ⟨n, rfl⟩ hc), show n + n = 2 * n by omega,
        pow_mul (-Real.sqrt x) 2 n, neg_sq, pow_mul (Real.sqrt x) 2 n]; ring
    · rw [ite_eq_right_iff.mpr (fun ⟨r, hr⟩ ↦ by omega), neg_pow, Odd.neg_one_pow ⟨n, rfl⟩]; ring
  have hev := ((show Function.Injective (fun n : ℕ ↦ 2 * n) from fun _ _ h ↦ by
    dsimp only at h; omega).hasSum_iff (fun k hk ↦ ite_eq_right_iff.mpr (fun ⟨n, hn⟩ ↦
    False.elim (hk ⟨n, by dsimp only; omega⟩)))).mpr hcomb
  exact (hev.congr_fun fun n ↦ by
    rw [Function.comp_apply, ite_eq_left_iff.mpr (fun hc ↦ absurd (even_two_mul n) hc),
      pow_mul, Real.sq_sqrt hx0]).tsum_eq.symm

private lemma differentiableAt_genFunAReal_twice {u z : ℝ} (hu : |u| < 1)
    (hz : z ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    DifferentiableAt ℝ (genFunAReal u) z ∧ DifferentiableAt ℝ (deriv (genFunAReal u)) z := by
  have hbd := domain_deriv_bounds hu hz
  have hp := hasDerivAt_genFunAReal_twice hbd.1 hbd.2.1 hbd.2.2
  refine ⟨hp.1.differentiableAt, (hp.2.congr_of_eventuallyEq ?_).differentiableAt⟩
  filter_upwards [(isOpen_derivDomain u).mem_nhds ⟨hbd.2.1, hbd.2.2⟩] with w hw
  exact (hasDerivAt_genFunAReal_twice hbd.1 hw.1 hw.2).1.deriv

private lemma deriv_deriv_genFunA₁Real {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    deriv (deriv (genFunA₁Real x)) y =
      (deriv (deriv (genFunAReal (Real.sqrt x))) y +
        deriv (deriv (genFunAReal (-Real.sqrt x))) y) / 2 := by
  have hu_pos : |Real.sqrt x| < 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg x), Real.sqrt_lt' one_pos]; simpa using hx.2
  have hu_neg : |-Real.sqrt x| < 1 := by rwa [abs_neg]
  have hder1 : deriv (genFunA₁Real x) =ᶠ[𝓝 y] fun z ↦
      (deriv (genFunAReal (Real.sqrt x)) z + deriv (genFunAReal (-Real.sqrt x)) z) / 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    exact ((((differentiableAt_genFunAReal_twice hu_pos hz).1.hasDerivAt.add
      (differentiableAt_genFunAReal_twice hu_neg hz).1.hasDerivAt).div_const
      2).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by simp [genFunA₁Real_def])).deriv
  exact ((((differentiableAt_genFunAReal_twice hu_pos hy).2.hasDerivAt.add
    (differentiableAt_genFunAReal_twice hu_neg hy).2.hasDerivAt).div_const
    2).congr_of_eventuallyEq hder1).deriv

/-- Second `y`-derivative power series of `genFunA₁Real` on `x ∈ (0, 1), y ∈ (-1/2, 1/2)`. -/
theorem genFunA₁_second_deriv_y_hasSum {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    HasSum (fun m : ℕ ↦
      ((m + 2 : ℝ) * (m + 1 : ℝ) * ∑' n : ℕ, (recipBinom (2 * n) (m + 2) : ℝ) * x ^ n) *
        y ^ m)
      (deriv (deriv (genFunA₁Real x)) y) := by
  have hu_pos : |Real.sqrt x| < 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg x), Real.sqrt_lt' one_pos]; simpa using hx.2
  have hu_neg : |-Real.sqrt x| < 1 := by rwa [abs_neg]
  have hy_half : |y| < 1 / 2 := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hd_pos : 1 + y - Real.sqrt x * y ≠ 0 := by
    have : |Real.sqrt x * y| < 1 / 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg (Real.sqrt x), abs_nonneg y, abs_lt.mp hu_pos,
        abs_lt.mp hy_half]
    linarith [(abs_lt.mp this).2, hy.1]
  have hd_neg : 1 + y - (-Real.sqrt x) * y ≠ 0 := by
    have : |(-Real.sqrt x) * y| < 1 / 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg (-Real.sqrt x), abs_nonneg y, abs_lt.mp hu_neg,
        abs_lt.mp hy_half]
    linarith [(abs_lt.mp this).2, hy.1]
  have hy1 : |y| < 1 := hy_half.trans (by norm_num)
  rw [deriv_deriv_genFunA₁Real hx hy]
  refine (((genFunA_second_deriv_y_hasSum hu_pos hy1 hd_pos).add
    (genFunA_second_deriv_y_hasSum hu_neg hy1 hd_neg)).div_const 2).congr_fun fun m ↦ ?_
  rw [← hasSum_evenRow_col (m := m + 2) hx.1.le hx.2]; ring

/-- Limit as $x \to 1^-$ of $\partial_y^2 A_1(x, y)$ for $y \in (-1/2, 1/2)$. -/
theorem genFunA₁_second_deriv_y_tendsto_one {y : ℝ} (hy : y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    Tendsto (fun x : ℝ ↦ deriv (deriv (genFunA₁Real x)) y) (𝓝[<] 1)
      (𝓝 (((-y ^ 2 + 3 * y - 4) / (y - 1) ^ 3 + deriv (deriv (genFunAReal (-1))) y) / 2)) := by
  have hsqrt_lt : Tendsto Real.sqrt (𝓝[<] 1) (𝓝[<] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.trans_eq
        (by simp))
      (eventually_nhdsWithin_of_forall fun x hx ↦ (Real.sqrt_lt' one_pos).mpr (by simpa using hx))
  have ht1 := (genFunA_second_deriv_y_tendsto_one hy).comp hsqrt_lt
  have hneg_sqrt : Tendsto (fun x : ℝ ↦ -Real.sqrt x) (𝓝[<] 1) (𝓝 (-1 : ℝ)) := by
    have h : Tendsto Real.sqrt (𝓝[<] 1) (𝓝 1) :=
      (Real.continuous_sqrt.continuousAt (x := 1)).tendsto.mono_left
        (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Set.Iio 1)) |>.trans_eq
        (congrArg 𝓝 Real.sqrt_one)
    simpa using h.neg
  have ht2 : Tendsto (fun x : ℝ ↦ deriv (deriv (genFunAReal (-Real.sqrt x))) y) (𝓝[<] 1)
      (𝓝 (deriv (deriv (genFunAReal (-1))) y)) := by
    have h1y : 0 < 1 - (-1 : ℝ) * y := by linarith [hy.1]
    have h12y : 1 + (1 - (-1 : ℝ)) * y ≠ 0 := by linarith [hy.1]
    have hopen_u : IsOpen {u : ℝ | 0 < 1 - u ∧ 0 < 1 - u * y ∧ 1 + (1 - u) * y ≠ 0} :=
      (isOpen_lt (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
        (by fun_prop : Continuous fun u : ℝ ↦ 1 - u)).inter
        ((isOpen_lt (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
          (by fun_prop : Continuous fun u : ℝ ↦ 1 - u * y)).inter
          (isOpen_ne.preimage (by fun_prop : Continuous fun u : ℝ ↦ 1 + (1 - u) * y)))
    have hev_u : ∀ᶠ u in 𝓝 (-1 : ℝ), deriv (deriv (genFunAReal u)) y = genFunADeriv₂ u y := by
      filter_upwards [hopen_u.mem_nhds ⟨by norm_num, h1y, h12y⟩] with u hu
      exact genFunADeriv₂_eq_deriv_deriv hu.1 hu.2.1 hu.2.2
    have hval : deriv (deriv (genFunAReal (-1))) y = genFunADeriv₂ (-1) y :=
      genFunADeriv₂_eq_deriv_deriv (by norm_num) h1y h12y
    have hcont_u : ContinuousAt (fun u : ℝ ↦ genFunADeriv₂ u y) (-1) := by
      have hc0 : ContinuousAt (fun u : ℝ ↦ -((1 - u) * Real.log (1 - u)) *
          ((2 * (1 - u) * y - 4) / (1 + (1 - u) * y) ^ 4)) (-1) :=
        (((by fun_prop : ContinuousAt (fun u : ℝ ↦ 1 - u) (-1)).mul
          (ContinuousAt.log (by fun_prop) (by norm_num))).neg).mul
          (ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 4 h12y))
      exact (hc0.add (continuousAt_genFunADeriv₂Rest h1y.ne' h12y)).congr
        (Eventually.of_forall fun u ↦ by dsimp only [genFunADeriv₂]; rfl)
    exact ((hval ▸ hcont_u.tendsto).congr' (hev_u.mono fun _ h ↦ h.symm)).comp hneg_sqrt
  refine ((ht1.add ht2).div_const 2).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  exact (deriv_deriv_genFunA₁Real hx hy).symm

/-- **Theorem `\eqref{inf-col-A1}`** (lines 1151--1161): for all `2 ≤ m`,
$\sum_{n = \lceil m / 2 \rceil}^\infty \binom{2n}{m}^{-1} =
\frac{m}{m - 1} \cdot \frac{1 + (-1)^m}{2} + C_m$. -/
theorem inf_col_A1_hasSum {m : ℕ} (hm : 2 ≤ m) :
    HasSum (fun n : ℕ ↦ (recipBinom (2 * (n + (m + 1) / 2)) m : ℝ))
      ((m : ℝ) / ((m : ℝ) - 1) * ((1 + (-1 : ℝ) ^ m) / 2) + evenRowColConst m) ∧
    HasSum (fun n : ℕ ↦ (recipBinom (2 * n) m : ℝ))
      ((m : ℝ) / ((m : ℝ) - 1) * ((1 + (-1 : ℝ) ^ m) / 2) + evenRowColConst m) := by
  have halt_full : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (recipBinom n m : ℝ))
      ((-1 : ℝ) ^ m * (m : ℝ) * 2 ^ (m - 1) *
        (Real.log 2 - ∑ r ∈ Finset.Icc 1 (m - 1), ((r : ℝ) * 2 ^ r)⁻¹)) := by
    have hz : ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * (recipBinom i m : ℝ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [recipBinom_of_lt (Finset.mem_range.mp hi), Rat.cast_zero, mul_zero]
    have h_add := (hasSum_nat_add_iff m (f := fun n : ℕ ↦ (-1 : ℝ) ^ n * (recipBinom n m : ℝ))).mp
      ((alternating_col_hasSum hm).congr_fun fun k ↦ by rw [add_comm m k])
    rwa [hz, add_zero] at h_add
  have havg : HasSum (fun k : ℕ ↦ if Even k then (recipBinom k m : ℝ) else 0)
      ((m : ℝ) / ((m : ℝ) - 1) * ((1 + (-1 : ℝ) ^ m) / 2) + evenRowColConst m) := by
    have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ m from by exact_mod_cast hm]
    have hrhs : ((m : ℝ) / ((m : ℝ) - 1) + (-1 : ℝ) ^ m * (m : ℝ) * 2 ^ (m - 1) *
        (Real.log 2 - ∑ r ∈ Finset.Icc 1 (m - 1), ((r : ℝ) * 2 ^ r)⁻¹)) / 2 =
        (m : ℝ) / ((m : ℝ) - 1) * ((1 + (-1 : ℝ) ^ m) / 2) + evenRowColConst m := by
      rw [evenRowColConst_def, show (2 : ℝ) ^ (m - 1) = 2 * (2 : ℝ) ^ (m - 2) by
        rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]]; field_simp [hm1]; ring
    refine hrhs ▸ (((inf_col_A_hasSum hm).2.add halt_full).div_const 2).congr_fun fun k ↦ ?_
    rcases Nat.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd ⟨n, rfl⟩ hc), show n + n = 2 * n by omega,
        Even.neg_one_pow (even_two_mul n)]; ring
    · rw [ite_eq_right_iff.mpr (fun ⟨r, hr⟩ ↦ by omega), Odd.neg_one_pow ⟨n, rfl⟩]; ring
  have hfull : HasSum (fun n : ℕ ↦ (recipBinom (2 * n) m : ℝ))
      ((m : ℝ) / ((m : ℝ) - 1) * ((1 + (-1 : ℝ) ^ m) / 2) + evenRowColConst m) :=
    (((show Function.Injective (fun n : ℕ ↦ 2 * n) from fun _ _ h ↦ by
      dsimp only at h; omega).hasSum_iff (fun k hk ↦ ite_eq_right_iff.mpr (fun ⟨n, hn⟩ ↦
      False.elim (hk ⟨n, by dsimp only; omega⟩)))).mpr havg).congr_fun fun n ↦ by
      rw [Function.comp_apply, ite_eq_left_iff.mpr (fun hc ↦ absurd (even_two_mul n) hc)]
  have hshift : HasSum (fun n : ℕ ↦ (recipBinom (2 * (n + (m + 1) / 2)) m : ℝ))
      ((m : ℝ) / ((m : ℝ) - 1) * ((1 + (-1 : ℝ) ^ m) / 2) + evenRowColConst m) := by
    have hz : ∑ i ∈ Finset.range ((m + 1) / 2), (recipBinom (2 * i) m : ℝ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [recipBinom_of_lt (by have := Finset.mem_range.mp hi; omega : 2 * i < m), Rat.cast_zero]
    rw [hasSum_nat_add_iff ((m + 1) / 2) (f := fun n : ℕ ↦ (recipBinom (2 * n) m : ℝ)), hz,
      add_zero]; exact hfull
  exact ⟨hshift, hfull⟩

/-- Explicit specialization at $m = 2$: $\sum_{n = 0}^\infty \binom{2n}{2}^{-1} = 2 \log 2$. -/
theorem inf_col_A1_two : ∑' n : ℕ, (recipBinom (2 * n) 2 : ℝ) = 2 * Real.log 2 := by
  rw [(inf_col_A1_hasSum (m := 2) le_rfl).2.tsum_eq, evenRowColConst_two]; norm_num

end InfColA1

end Papers.arxiv_2602_07822
