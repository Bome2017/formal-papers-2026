module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snehasis Bera, Sourav Das, Abhijit
   Banerjee, "A new class of coherent states involving Fox-Wright functions and their
   generalization in the bicomplex framework", arXiv:2602.23764 (v1),
   https://arxiv.org/abs/2602.23764. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23764.FoxWrightAsymptotics
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.Racah

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries

/-!
# Convergence Classification and Special-Case Reductions of ${}_p\psi_q$

This module establishes the full convergence and divergence classification of the classical
Fox–Wright function ${}_p\psi_q$ along with its special-case reductions onto canonical upstream
functions:

- Entireness (`Differentiable ℂ`) and locally uniform absolute convergence on $\mathbb{C}$ when
  $\Delta = 1 + \sum_{r=1}^q B_r - \sum_{l=1}^p A_l > 0$.
- Convergence inside the open disk $|z| < \mathcal{V}$ and divergence outside $|z| > \mathcal{V}$
  when $\Delta = 0$, together with uniform and absolute convergence on the closed disk
  $|z| \le \mathcal{V}$ when $\mathrm{Re}(\lambda) > 1/2$.
- Divergence for every $z \neq 0$ when $\Delta < 0$.
- Exact reductions to `Hypergeometric.generalized` (${}_pF_q$ when $A_l = B_r = 1$),
  `Complex.mittagLeffler` ($p = q = 1, a_1 = A_1 = 1$), and `Complex.exp` ($p = q = 0$).

## Main declarations

- `Papers.arxiv_2602_23764.summable_norm_foxWrightTerm_of_delta_pos`,
  `Papers.arxiv_2602_23764.tendstoUniformlyOn_foxWright_of_delta_pos`,
  `Papers.arxiv_2602_23764.differentiable_foxWright_of_delta_pos`: entireness for $\Delta > 0$.
- `Papers.arxiv_2602_23764.summable_norm_foxWrightTerm_of_delta_zero_of_norm_lt`,
  `Papers.arxiv_2602_23764.not_summable_foxWrightTerm_of_delta_zero_of_norm_gt`,
  `Papers.arxiv_2602_23764.exists_summable_bound_foxWrightTerm_of_delta_zero_closedBall`,
  `Papers.arxiv_2602_23764.summable_norm_foxWrightTerm_of_delta_zero_of_norm_le`,
  `Papers.arxiv_2602_23764.tendstoUniformlyOn_foxWright_of_delta_zero_closedBall`:
  disk and boundary convergence when $\Delta = 0$.
- `Papers.arxiv_2602_23764.not_summable_foxWrightTerm_of_delta_neg`: divergence when $\Delta < 0$.
- `Papers.arxiv_2602_23764.foxWright_eq_hypergeometric_of_one`,
  `Papers.arxiv_2602_23764.foxWright_one_one_eq_mittagLeffler`,
  `Papers.arxiv_2602_23764.foxWright_zero_zero_eq_exp`: classical special-case reductions.

## Source correspondence

- `main.tex`: `\label{eq:vt5}`, Remark 2
  (lines 294–303), and the complex specialization of `\label{th:a5}`.

## Formalization Notes

None.
-/

public section

open Complex Real Filter Set Topology
open scoped BigOperators Nat

namespace Papers.arxiv_2602_23764

/-! ### Convergence and Divergence Classification -/

private lemma tendsto_nat_pow_mul_rpow_zero (N : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ N * r ^ k) atTop (𝓝 0) := by
  rcases eq_or_ne r 0 with rfl | hr_ne
  · refine tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk ↦ ?_
    simp [zero_pow (Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one hk))]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_ne)
    have hsum : Summable fun k : ℕ ↦ (k : ℝ) ^ N * r ^ k := by
      refine summable_of_ratio_test_tendsto_lt_one (l := r) hr1 ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
        have hkp : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hk)
        positivity
      · have hratio : ∀ᶠ k : ℕ in atTop,
            ‖((k + 1 : ℕ) : ℝ) ^ N * r ^ (k + 1)‖ / ‖(k : ℝ) ^ N * r ^ k‖ =
              ((1 + 1 / (k : ℝ)) ^ N) * r := by
          filter_upwards [Filter.eventually_ge_atTop 1] with k hk
          have hkp : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hk)
          rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
            Nat.cast_add, Nat.cast_one, pow_succ]
          have h1k : ((k : ℝ) + 1) / (k : ℝ) = 1 + 1 / (k : ℝ) := by
            field_simp [hkp.ne']
          rw [← h1k, div_pow]
          field_simp [hkp.ne', hr_pos.ne']
        refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm hratio) ?_
        have h1 :
            Tendsto (fun k : ℕ ↦ ((1 + 1 / (k : ℝ)) ^ N) * r) atTop (𝓝 (((1 + 0) ^ N) * r)) :=
          ((tendsto_const_nhds.add
            (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).pow N).mul_const r
        simpa using h1
    exact hsum.tendsto_atTop_zero

/-- When `Δ = 1 + ∑ B_r - ∑ A_l > 0`, the Fox–Wright series converges absolutely for every
`z : ℂ`. -/
theorem summable_norm_foxWrightTerm_of_delta_pos {p q : ℕ} {a : Fin p → ℂ} {A : Fin p → ℝ}
    {b : Fin q → ℂ} {B : Fin q → ℝ} (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (hnum : FoxWrightNumerNonPole a A) (hden : FoxWrightDenomNonPole b B)
    (hΔ : 0 < foxWrightDelta A B) (z : ℂ) :
    Summable fun k : ℕ ↦ ‖foxWrightTerm a A b B z k‖ := by
  obtain ⟨u, hu, hbound⟩ :=
    exists_summable_bound_foxWrightTerm_of_delta_pos hA hB hnum hden hΔ ‖z‖
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hbound z le_rfl) hu

private lemma tendstoUniformlyOn_range_of_summable_bound {f : ℂ → ℕ → ℂ} {u : ℕ → ℝ} {S : Set ℂ}
    (hu : Summable u) (hbound : ∀ z ∈ S, ∀ k : ℕ, ‖f z k‖ ≤ u k) :
    TendstoUniformlyOn (fun n : ℕ ↦ fun z : ℂ ↦ ∑ k ∈ Finset.range n, f z k)
      (fun z : ℂ ↦ ∑' k : ℕ, f z k) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu.hasSum.tendsto_sum_nat ε hε
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn z hz ↦ ?_⟩
  have hsum_z : Summable (f z) :=
    Summable.of_norm_bounded hu (hbound z hz)
  have htail_eq : (∑' k : ℕ, f z k) - (∑ k ∈ Finset.range n, f z k) = ∑' k : ℕ, f z (k + n) := by
    rw [← hsum_z.sum_add_tsum_nat_add n, add_sub_cancel_left]
  rw [dist_eq_norm, htail_eq]
  have hsum_tail_u : Summable (fun k : ℕ ↦ u (k + n)) :=
    hu.comp_injective (add_left_injective n)
  have hsum_tail_norm : Summable (fun k : ℕ ↦ ‖f z (k + n)‖) :=
    (hsum_z.comp_injective (add_left_injective n)).norm
  have htail_le : ‖∑' k : ℕ, f z (k + n)‖ ≤ ∑' k : ℕ, u (k + n) :=
    (norm_tsum_le_tsum_norm hsum_tail_norm).trans
      (hsum_tail_norm.tsum_mono hsum_tail_u fun k ↦ hbound z hz (k + n))
  have htail_u_eq : ∑' k : ℕ, u (k + n) = (∑' k : ℕ, u k) - ∑ k ∈ Finset.range n, u k := by
    rw [← hu.sum_add_tsum_nat_add n, add_sub_cancel_left]
  have hdist_u := hN n hn
  rw [Real.dist_eq, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (hu.sum_le_tsum (Finset.range n) fun k _ ↦
      (norm_nonneg (f z k)).trans (hbound z hz k)))] at hdist_u
  linarith

/-- When `Δ > 0`, the partial sums of `foxWright` converge uniformly on every closed disk
`Metric.closedBall 0 R`. -/
theorem tendstoUniformlyOn_foxWright_of_delta_pos {p q : ℕ} {a : Fin p → ℂ} {A : Fin p → ℝ}
    {b : Fin q → ℂ} {B : Fin q → ℝ} (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (hnum : FoxWrightNumerNonPole a A) (hden : FoxWrightDenomNonPole b B)
    (hΔ : 0 < foxWrightDelta A B) (R : ℝ) :
    TendstoUniformlyOn (fun n : ℕ ↦ fun z : ℂ ↦ ∑ k ∈ Finset.range n, foxWrightTerm a A b B z k)
      (foxWright a A b B) atTop (Metric.closedBall 0 R) := by
  obtain ⟨u, hu, hbound⟩ :=
    exists_summable_bound_foxWrightTerm_of_delta_pos hA hB hnum hden hΔ R
  have hlim :
      TendstoUniformlyOn (fun n : ℕ ↦ fun z : ℂ ↦ ∑ k ∈ Finset.range n, foxWrightTerm a A b B z k)
        (fun z : ℂ ↦ ∑' k : ℕ, foxWrightTerm a A b B z k) atTop (Metric.closedBall 0 R) :=
    tendstoUniformlyOn_range_of_summable_bound hu fun z hz k ↦
      hbound z (by have h := Metric.mem_closedBall.mp hz; rwa [dist_zero_right] at h) k
  refine hlim.congr_right fun z _ ↦ ?_
  exact (foxWright_def a A b B z).symm

/-- When `Δ = 1 + ∑ B_r - ∑ A_l > 0`, the classical Fox–Wright function is entire
(`Differentiable ℂ`) on `ℂ`. -/
theorem differentiable_foxWright_of_delta_pos {p q : ℕ} {a : Fin p → ℂ} {A : Fin p → ℝ}
    {b : Fin q → ℂ} {B : Fin q → ℝ} (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (hnum : FoxWrightNumerNonPole a A) (hden : FoxWrightDenomNonPole b B)
    (hΔ : 0 < foxWrightDelta A B) :
    Differentiable ℂ (foxWright a A b B) := by
  intro z₀
  obtain ⟨u, hu, hbound⟩ :=
    exists_summable_bound_foxWrightTerm_of_delta_pos hA hB hnum hden hΔ (‖z₀‖ + 1)
  have hdiffOn : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' k : ℕ, foxWrightTerm a A b B w k)
      (Metric.ball 0 (‖z₀‖ + 1)) := by
    refine differentiableOn_tsum_of_summable_norm hu (fun k ↦ Differentiable.differentiableOn ?_)
      Metric.isOpen_ball (fun k w hw ↦ hbound w
        (by have h := Metric.mem_closedBall.mp (Metric.ball_subset_closedBall hw)
            rwa [dist_zero_right] at h) k)
    intro w
    simp_rw [foxWrightTerm_def]
    fun_prop
  have heq : (fun w : ℂ ↦ ∑' k : ℕ, foxWrightTerm a A b B w k) = foxWright a A b B :=
    funext fun w ↦ (foxWright_def a A b B w).symm
  rw [heq] at hdiffOn
  exact hdiffOn.differentiableAt (Metric.isOpen_ball.mem_nhds
    (by simp [Metric.mem_ball, dist_zero_right]))

/-- When `Δ = 0` and `‖z‖ < foxWrightRadius A B`, the Fox–Wright series converges absolutely. -/
theorem summable_norm_foxWrightTerm_of_delta_zero_of_norm_lt {p q : ℕ} {a : Fin p → ℂ}
    {A : Fin p → ℝ} {b : Fin q → ℂ} {B : Fin q → ℝ} (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (hnum : FoxWrightNumerNonPole a A) (hden : FoxWrightDenomNonPole b B)
    (hΔ : foxWrightDelta A B = 0) {z : ℂ} (hz : ‖z‖ < foxWrightRadius A B) :
    Summable fun k : ℕ ↦ ‖foxWrightTerm a A b B z k‖ := by
  obtain ⟨K, c₁, c₂, hK1, hc1, hc2, hbounds⟩ := exists_foxWrightTerm_norm_bounds hA hB hnum hden
  have hups : foxWrightUpsilon A B + 1 = 0 := by
    have := (foxWrightDelta_eq_zero_iff A B).mp hΔ
    linarith
  have hrad_pos : 0 < foxWrightRadius A B := foxWrightRadius_pos hA hB
  set r : ℝ := ‖z‖ / foxWrightRadius A B
  have hr_nn : 0 ≤ r := div_nonneg (norm_nonneg z) hrad_pos.le
  have hr_lt : r < 1 := (div_lt_one hrad_pos).mpr hz
  set r' : ℝ := (r + 1) / 2
  have hr'_pos : 0 < r' := by dsimp [r']; linarith
  have hr'_lt : r' < 1 := by dsimp [r']; linarith
  set α : ℝ := -(foxWrightLambda a b).re - 1 / 2
  obtain ⟨N, hN⟩ := exists_nat_ge α
  have h_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ N * (r / r') ^ k) atTop (𝓝 0) :=
    tendsto_nat_pow_mul_rpow_zero N (div_nonneg hr_nn hr'_pos.le)
      ((div_lt_one hr'_pos).mpr (by dsimp [r']; linarith))
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp h_lim 1 zero_lt_one
  rw [← summable_nat_add_iff (max K K₁)]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (((summable_geometric_of_lt_one hr'_pos.le hr'_lt).comp_injective
      (add_left_injective (max K K₁))).mul_left c₂)
  have hkK : K ≤ k + max K K₁ := (le_max_left K K₁).trans (Nat.le_add_left _ _)
  have hkK1 : K₁ ≤ k + max K K₁ := (le_max_right K K₁).trans (Nat.le_add_left _ _)
  set n : ℕ := k + max K K₁
  have hk_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.zero_lt_of_lt hK1) hkK)
  have hk_ge_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (hK1.trans hkK)
  have hbase_eq : Real.exp (foxWrightUpsilon A B + 1) * ‖z‖ /
      (foxWrightRadius A B * (n : ℝ) ^ (foxWrightUpsilon A B + 1)) = r := by
    rw [hups, Real.exp_zero, Real.rpow_zero, one_mul, mul_one]
  have hpow_le : (n : ℝ) ^ α * r ^ n ≤ r' ^ n := by
    have h1 : (n : ℝ) ^ N * (r / r') ^ n ≤ 1 := by
      have hd := hK₁ n hkK1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
      exact hd.le
    have hr_split : r ^ n = (r / r') ^ n * r' ^ n := by
      rw [← mul_pow, div_mul_cancel₀ _ hr'_pos.ne']
    calc
      (n : ℝ) ^ α * r ^ n ≤ (n : ℝ) ^ (N : ℝ) * r ^ n :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hk_ge_one hN)
              (by positivity)
      _ = (n : ℝ) ^ N * ((r / r') ^ n * r' ^ n) := by rw [Real.rpow_natCast, hr_split]
      _ = ((n : ℝ) ^ N * (r / r') ^ n) * r' ^ n := by ring
      _ ≤ 1 * r' ^ n := by gcongr
      _ = r' ^ n := one_mul _
  calc
    ‖foxWrightTerm a A b B z n‖
        ≤ c₂ * (n : ℝ) ^ α *
            (Real.exp (foxWrightUpsilon A B + 1) * ‖z‖ /
              (foxWrightRadius A B * (n : ℝ) ^ (foxWrightUpsilon A B + 1))) ^ n :=
          (hbounds n z hkK).2
    _ = c₂ * ((n : ℝ) ^ α * r ^ n) := by rw [hbase_eq]; ring
    _ ≤ c₂ * r' ^ n := by gcongr

/-- When `Δ = 0` and `foxWrightRadius A B < ‖z‖`, the Fox–Wright series diverges (its terms do
not even converge to `0`). -/
theorem not_summable_foxWrightTerm_of_delta_zero_of_norm_gt {p q : ℕ} {a : Fin p → ℂ}
    {A : Fin p → ℝ} {b : Fin q → ℂ} {B : Fin q → ℝ} (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (hnum : FoxWrightNumerNonPole a A) (hden : FoxWrightDenomNonPole b B)
    (hΔ : foxWrightDelta A B = 0) {z : ℂ} (hz : foxWrightRadius A B < ‖z‖) :
    ¬ Summable fun k : ℕ ↦ foxWrightTerm a A b B z k := by
  intro hsum
  have hlim0 : Tendsto (fun k : ℕ ↦ ‖foxWrightTerm a A b B z k‖) atTop (𝓝 0) := by
    simpa using hsum.tendsto_atTop_zero.norm
  obtain ⟨K, c₁, c₂, hK1, hc1, hc2, hbounds⟩ := exists_foxWrightTerm_norm_bounds hA hB hnum hden
  have hups : foxWrightUpsilon A B + 1 = 0 := by
    have := (foxWrightDelta_eq_zero_iff A B).mp hΔ
    linarith
  have hrad_pos : 0 < foxWrightRadius A B := foxWrightRadius_pos hA hB
  set r : ℝ := ‖z‖ / foxWrightRadius A B
  have hr_gt : 1 < r := (one_lt_div hrad_pos).mpr hz
  set β : ℝ := -(foxWrightLambda a b).re - 1 / 2
  obtain ⟨N, hN⟩ := exists_nat_ge (-β)
  have h_inv_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ N * (r⁻¹) ^ k) atTop (𝓝 0) :=
    tendsto_nat_pow_mul_rpow_zero N (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hr_gt)
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp h_inv_lim (c₁ / 2) (half_pos hc1)
  set k : ℕ := max K K₁
  have hkK : K ≤ k := le_max_left K K₁
  have hkK1 : K₁ ≤ k := le_max_right K K₁
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.zero_lt_of_lt hK1) hkK)
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (hK1.trans hkK)
  have hbase_eq : Real.exp (foxWrightUpsilon A B + 1) * ‖z‖ /
      (foxWrightRadius A B * (k : ℝ) ^ (foxWrightUpsilon A B + 1)) = r := by
    rw [hups, Real.exp_zero, Real.rpow_zero, one_mul, mul_one]
  have h1 : (k : ℝ) ^ N * (r⁻¹) ^ k ≤ c₁ / 2 := by
    have hd := hK₁ k hkK1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    exact hd.le
  have h2 : 2 ≤ c₁ * (k : ℝ) ^ β * r ^ k := by
    have hpow_ge : ((k : ℝ) ^ N)⁻¹ ≤ (k : ℝ) ^ β := by
      rw [← Real.rpow_natCast (k : ℝ) N, ← Real.rpow_neg hk_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hk_ge_one (by linarith)
    have hpos_term : 0 < (k : ℝ) ^ N * (r⁻¹) ^ k := by positivity
    have hinv_ge : 2 / c₁ ≤ ((k : ℝ) ^ N * (r⁻¹) ^ k)⁻¹ := by
      rw [div_le_iff₀ hc1]
      have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos_term.le)
      rw [inv_mul_cancel₀ hpos_term.ne'] at this
      linarith
    have heq_inv : ((k : ℝ) ^ N * (r⁻¹) ^ k)⁻¹ = ((k : ℝ) ^ N)⁻¹ * r ^ k := by
      rw [mul_inv, inv_pow, inv_inv]
    rw [heq_inv] at hinv_ge
    have hmul := mul_le_mul_of_nonneg_left hinv_ge hc1.le
    rw [mul_div_cancel₀ _ hc1.ne'] at hmul
    calc
      2 ≤ c₁ * (((k : ℝ) ^ N)⁻¹ * r ^ k) := hmul
      _ ≤ c₁ * ((k : ℝ) ^ β * r ^ k) := by gcongr
      _ = c₁ * (k : ℝ) ^ β * r ^ k := by ring
  have hlow := (hbounds k z hkK).1
  rw [hbase_eq] at hlow
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hlim0 1 zero_lt_one
  set m : ℕ := max k K₂
  have hmK : K ≤ m := hkK.trans (le_max_left k K₂)
  have hmK1 : K₁ ≤ m := hkK1.trans (le_max_left k K₂)
  have hmK2 : K₂ ≤ m := le_max_right k K₂
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.zero_lt_of_lt hK1) hmK)
  have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (hK1.trans hmK)
  have h1m : (m : ℝ) ^ N * (r⁻¹) ^ m ≤ c₁ / 2 := by
    have hd := hK₁ m hmK1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    exact hd.le
  have h2m : 2 ≤ c₁ * (m : ℝ) ^ β * r ^ m := by
    have hpow_ge : ((m : ℝ) ^ N)⁻¹ ≤ (m : ℝ) ^ β := by
      rw [← Real.rpow_natCast (m : ℝ) N, ← Real.rpow_neg hm_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hm_ge_one (by linarith)
    have hpos_term : 0 < (m : ℝ) ^ N * (r⁻¹) ^ m := by positivity
    have hinv_ge : 2 / c₁ ≤ ((m : ℝ) ^ N * (r⁻¹) ^ m)⁻¹ := by
      rw [div_le_iff₀ hc1]
      have := mul_le_mul_of_nonneg_left h1m (inv_nonneg.mpr hpos_term.le)
      rw [inv_mul_cancel₀ hpos_term.ne'] at this
      linarith
    have heq_inv : ((m : ℝ) ^ N * (r⁻¹) ^ m)⁻¹ = ((m : ℝ) ^ N)⁻¹ * r ^ m := by
      rw [mul_inv, inv_pow, inv_inv]
    rw [heq_inv] at hinv_ge
    have hmul := mul_le_mul_of_nonneg_left hinv_ge hc1.le
    rw [mul_div_cancel₀ _ hc1.ne'] at hmul
    calc
      2 ≤ c₁ * (((m : ℝ) ^ N)⁻¹ * r ^ m) := hmul
      _ ≤ c₁ * ((m : ℝ) ^ β * r ^ m) := by gcongr
      _ = c₁ * (m : ℝ) ^ β * r ^ m := by ring
  have hlow_m := (hbounds m z hmK).1
  have hbase_eq_m : Real.exp (foxWrightUpsilon A B + 1) * ‖z‖ /
      (foxWrightRadius A B * (m : ℝ) ^ (foxWrightUpsilon A B + 1)) = r := by
    rw [hups, Real.exp_zero, Real.rpow_zero, one_mul, mul_one]
  rw [hbase_eq_m] at hlow_m
  have hsmall := hK₂ m hmK2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hsmall
  linarith

/-- Uniform Weierstrass M-test bound on the closed disk `‖z‖ ≤ foxWrightRadius A B` when `Δ = 0`
and `1 / 2 < (foxWrightLambda a b).re`. -/
theorem exists_summable_bound_foxWrightTerm_of_delta_zero_closedBall {p q : ℕ}
    {a : Fin p → ℂ} {A : Fin p → ℝ} {b : Fin q → ℂ} {B : Fin q → ℝ}
    (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (hnum : FoxWrightNumerNonPole a A) (hden : FoxWrightDenomNonPole b B)
    (hΔ : foxWrightDelta A B = 0) (hlam : (1 : ℝ) / 2 < (foxWrightLambda a b).re) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ z : ℂ, ‖z‖ ≤ foxWrightRadius A B → ∀ k : ℕ, ‖foxWrightTerm a A b B z k‖ ≤ u k := by
  obtain ⟨K, c₁, c₂, hK1, hc1, hc2, hbounds⟩ := exists_foxWrightTerm_norm_bounds hA hB hnum hden
  have hups : foxWrightUpsilon A B + 1 = 0 := by
    have := (foxWrightDelta_eq_zero_iff A B).mp hΔ
    linarith
  have hrad_pos : 0 < foxWrightRadius A B := foxWrightRadius_pos hA hB
  set R : ℝ := foxWrightRadius A B
  set C₀ : ℝ := ∑ k ∈ Finset.range K, ‖foxWrightTerm a A b B (R : ℂ) k‖
  set s : ℝ := (foxWrightLambda a b).re + 1 / 2
  have hs : 1 < s := by dsimp [s]; linarith
  refine ⟨fun k ↦ if k < K then C₀ else c₂ * ((k : ℝ) ^ s)⁻¹, ?_, fun z hz k ↦ ?_⟩
  · rw [← summable_nat_add_iff K]
    have htail : (fun k : ℕ ↦ if k + K < K then C₀ else c₂ * (((k + K : ℕ) : ℝ) ^ s)⁻¹) =
        fun k : ℕ ↦ c₂ * (((k + K : ℕ) : ℝ) ^ s)⁻¹ := by
      funext k
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]
    rw [htail]
    exact ((Real.summable_nat_rpow_inv.mpr hs).comp_injective (add_left_injective K)).mul_left c₂
  · dsimp only
    by_cases hk : k < K
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk))]
      have hterm_mono : ‖foxWrightTerm a A b B z k‖ ≤ ‖foxWrightTerm a A b B (R : ℂ) k‖ := by
        simp only [foxWrightTerm_def, norm_mul, norm_div, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hrad_pos.le]
        gcongr
      exact hterm_mono.trans
        (Finset.single_le_sum (fun i _ ↦ norm_nonneg _) (Finset.mem_range.mpr hk))
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hk h))]
      have hkK : K ≤ k := Nat.not_lt.mp hk
      have hk_pos : (0 : ℝ) < (k : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.zero_lt_of_lt hK1) hkK)
      have hbase_le : Real.exp (foxWrightUpsilon A B + 1) * ‖z‖ /
          (foxWrightRadius A B * (k : ℝ) ^ (foxWrightUpsilon A B + 1)) ≤ 1 := by
        rw [hups, Real.exp_zero, Real.rpow_zero, one_mul, mul_one]
        exact (div_le_one hrad_pos).mpr hz
      have hbase_nn : 0 ≤ Real.exp (foxWrightUpsilon A B + 1) * ‖z‖ /
          (foxWrightRadius A B * (k : ℝ) ^ (foxWrightUpsilon A B + 1)) := by
        positivity
      have hexp_eq : (k : ℝ) ^ (-(foxWrightLambda a b).re - 1 / 2) = ((k : ℝ) ^ s)⁻¹ := by
        rw [← Real.rpow_neg hk_pos.le]
        congr 1
        dsimp [s]
        ring
      calc
        ‖foxWrightTerm a A b B z k‖
            ≤ c₂ * (k : ℝ) ^ (-(foxWrightLambda a b).re - 1 / 2) *
                (Real.exp (foxWrightUpsilon A B + 1) * ‖z‖ /
                  (foxWrightRadius A B * (k : ℝ) ^ (foxWrightUpsilon A B + 1))) ^ k :=
              (hbounds k z hkK).2
        _ ≤ c₂ * (k : ℝ) ^ (-(foxWrightLambda a b).re - 1 / 2) * (1 : ℝ) ^ k := by
              gcongr
        _ = c₂ * ((k : ℝ) ^ s)⁻¹ := by rw [one_pow, mul_one, hexp_eq]

/-- When `Δ = 0` and `1 / 2 < (foxWrightLambda a b).re`, the Fox–Wright series converges
absolutely at every point of the closed disk `‖z‖ ≤ foxWrightRadius A B` (and in particular on
the boundary circle `‖z‖ = foxWrightRadius A B`). -/
theorem summable_norm_foxWrightTerm_of_delta_zero_of_norm_le {p q : ℕ}
    {a : Fin p → ℂ} {A : Fin p → ℝ} {b : Fin q → ℂ} {B : Fin q → ℝ}
    (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (hnum : FoxWrightNumerNonPole a A) (hden : FoxWrightDenomNonPole b B)
    (hΔ : foxWrightDelta A B = 0) (hlam : (1 : ℝ) / 2 < (foxWrightLambda a b).re)
    {z : ℂ} (hz : ‖z‖ ≤ foxWrightRadius A B) :
    Summable fun k : ℕ ↦ ‖foxWrightTerm a A b B z k‖ := by
  obtain ⟨u, hu, hbound⟩ :=
    exists_summable_bound_foxWrightTerm_of_delta_zero_closedBall hA hB hnum hden hΔ hlam
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hbound z hz) hu

/-- When `Δ = 0` and `1 / 2 < (foxWrightLambda a b).re`, the Fox–Wright series converges uniformly
and absolutely on the closed disk `Metric.closedBall 0 (foxWrightRadius A B)`. -/
theorem tendstoUniformlyOn_foxWright_of_delta_zero_closedBall {p q : ℕ}
    {a : Fin p → ℂ} {A : Fin p → ℝ} {b : Fin q → ℂ} {B : Fin q → ℝ}
    (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (hnum : FoxWrightNumerNonPole a A) (hden : FoxWrightDenomNonPole b B)
    (hΔ : foxWrightDelta A B = 0) (hlam : (1 : ℝ) / 2 < (foxWrightLambda a b).re) :
    TendstoUniformlyOn (fun n : ℕ ↦ fun z : ℂ ↦ ∑ k ∈ Finset.range n, foxWrightTerm a A b B z k)
      (foxWright a A b B) atTop (Metric.closedBall 0 (foxWrightRadius A B)) := by
  obtain ⟨u, hu, hbound⟩ :=
    exists_summable_bound_foxWrightTerm_of_delta_zero_closedBall hA hB hnum hden hΔ hlam
  have hlim :
      TendstoUniformlyOn (fun n : ℕ ↦ fun z : ℂ ↦ ∑ k ∈ Finset.range n, foxWrightTerm a A b B z k)
        (fun z : ℂ ↦ ∑' k : ℕ, foxWrightTerm a A b B z k) atTop
        (Metric.closedBall 0 (foxWrightRadius A B)) :=
    tendstoUniformlyOn_range_of_summable_bound hu fun z hz k ↦
      hbound z (by have h := Metric.mem_closedBall.mp hz; rwa [dist_zero_right] at h) k
  refine hlim.congr_right fun z _ ↦ ?_
  exact (foxWright_def a A b B z).symm

/-- When `Δ = 1 + ∑ B_r - ∑ A_l < 0`, the Fox–Wright series diverges for every `z ≠ 0`. -/
theorem not_summable_foxWrightTerm_of_delta_neg {p q : ℕ} {a : Fin p → ℂ} {A : Fin p → ℝ}
    {b : Fin q → ℂ} {B : Fin q → ℝ} (hA : ∀ l, 0 < A l) (hB : ∀ r, 0 < B r)
    (hnum : FoxWrightNumerNonPole a A) (hden : FoxWrightDenomNonPole b B)
    (hΔ : foxWrightDelta A B < 0) {z : ℂ} (hz : z ≠ 0) :
    ¬ Summable fun k : ℕ ↦ foxWrightTerm a A b B z k := by
  intro hsum
  have hlim0 : Tendsto (fun k : ℕ ↦ ‖foxWrightTerm a A b B z k‖) atTop (𝓝 0) := by
    simpa using hsum.tendsto_atTop_zero.norm
  obtain ⟨K, c₁, c₂, hK1, hc1, hc2, hbounds⟩ := exists_foxWrightTerm_norm_bounds hA hB hnum hden
  have hneg_exp : 0 < -(foxWrightUpsilon A B + 1) := by
    rw [foxWrightDelta_eq] at hΔ
    linarith
  have hrad_pos : 0 < foxWrightRadius A B := foxWrightRadius_pos hA hB
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h_base_lim : Tendsto (fun k : ℕ ↦
      Real.exp (foxWrightUpsilon A B + 1) * ‖z‖ /
        (foxWrightRadius A B * (k : ℝ) ^ (foxWrightUpsilon A B + 1))) atTop atTop := by
    have heq : (fun k : ℕ ↦
        Real.exp (foxWrightUpsilon A B + 1) * ‖z‖ /
          (foxWrightRadius A B * (k : ℝ) ^ (foxWrightUpsilon A B + 1))) =
        fun k : ℕ ↦ (Real.exp (foxWrightUpsilon A B + 1) * ‖z‖ / foxWrightRadius A B) *
          (k : ℝ) ^ (-(foxWrightUpsilon A B + 1)) := by
      funext k
      rcases eq_or_ne k 0 with rfl | hk0
      · have hne1 : foxWrightUpsilon A B + 1 ≠ 0 := by linarith
        have hne2 : -(foxWrightUpsilon A B + 1) ≠ 0 := by linarith
        rw [Nat.cast_zero, Real.zero_rpow hne1, Real.zero_rpow hne2, mul_zero, div_zero, mul_zero]
      · have hkp : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
        rw [Real.rpow_neg hkp.le]
        ring
    rw [heq]
    exact Filter.Tendsto.const_mul_atTop (by positivity)
      ((tendsto_rpow_atTop hneg_exp).comp tendsto_natCast_atTop_atTop)
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (h_base_lim.eventually_ge_atTop 2)
  set β : ℝ := -(foxWrightLambda a b).re - 1 / 2
  obtain ⟨N, hN⟩ := exists_nat_ge (-β)
  have h_inv_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ N * ((1 / 2 : ℝ)) ^ k) atTop (𝓝 0) :=
    tendsto_nat_pow_mul_rpow_zero N (by norm_num) (by norm_num)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp h_inv_lim (c₁ / 2) (half_pos hc1)
  obtain ⟨K₃, hK₃⟩ := Metric.tendsto_atTop.mp hlim0 1 zero_lt_one
  set m : ℕ := max (max K K₁) (max K₂ K₃)
  have hmK : K ≤ m := ((le_max_left K K₁).trans (le_max_left _ _))
  have hmK1 : K₁ ≤ m := ((le_max_right K K₁).trans (le_max_left _ _))
  have hmK2 : K₂ ≤ m := ((le_max_left K₂ K₃).trans (le_max_right _ _))
  have hmK3 : K₃ ≤ m := ((le_max_right K₂ K₃).trans (le_max_right _ _))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.zero_lt_of_lt hK1) hmK)
  have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (hK1.trans hmK)
  have hbase_ge2 : 2 ≤ Real.exp (foxWrightUpsilon A B + 1) * ‖z‖ /
      (foxWrightRadius A B * (m : ℝ) ^ (foxWrightUpsilon A B + 1)) := hK₁ m hmK1
  have h1m : (m : ℝ) ^ N * ((1 / 2 : ℝ)) ^ m ≤ c₁ / 2 := by
    have hd := hK₂ m hmK2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    exact hd.le
  have h2m : 2 ≤ c₁ * (m : ℝ) ^ β * (2 : ℝ) ^ m := by
    have hpow_ge : ((m : ℝ) ^ N)⁻¹ ≤ (m : ℝ) ^ β := by
      rw [← Real.rpow_natCast (m : ℝ) N, ← Real.rpow_neg hm_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hm_ge_one (by linarith)
    have hpos_term : 0 < (m : ℝ) ^ N * ((1 / 2 : ℝ)) ^ m := by positivity
    have hinv_ge : 2 / c₁ ≤ ((m : ℝ) ^ N * ((1 / 2 : ℝ)) ^ m)⁻¹ := by
      rw [div_le_iff₀ hc1]
      have := mul_le_mul_of_nonneg_left h1m (inv_nonneg.mpr hpos_term.le)
      rw [inv_mul_cancel₀ hpos_term.ne'] at this
      linarith
    have heq_inv : ((m : ℝ) ^ N * ((1 / 2 : ℝ)) ^ m)⁻¹ = ((m : ℝ) ^ N)⁻¹ * (2 : ℝ) ^ m := by
      rw [mul_inv, one_div, inv_pow, inv_inv]
    rw [heq_inv] at hinv_ge
    have hmul := mul_le_mul_of_nonneg_left hinv_ge hc1.le
    rw [mul_div_cancel₀ _ hc1.ne'] at hmul
    calc
      2 ≤ c₁ * (((m : ℝ) ^ N)⁻¹ * (2 : ℝ) ^ m) := hmul
      _ ≤ c₁ * ((m : ℝ) ^ β * (2 : ℝ) ^ m) := by gcongr
      _ = c₁ * (m : ℝ) ^ β * (2 : ℝ) ^ m := by ring
  have hlow := (hbounds m z hmK).1
  have hpow2 : (2 : ℝ) ^ m ≤
      (Real.exp (foxWrightUpsilon A B + 1) * ‖z‖ /
        (foxWrightRadius A B * (m : ℝ) ^ (foxWrightUpsilon A B + 1))) ^ m :=
    pow_le_pow_left₀ zero_le_two hbase_ge2 m
  have hsmall := hK₃ m hmK3
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hsmall
  have hprod_le : c₁ * (m : ℝ) ^ β * (2 : ℝ) ^ m ≤
      c₁ * (m : ℝ) ^ β *
        (Real.exp (foxWrightUpsilon A B + 1) * ‖z‖ /
          (foxWrightRadius A B * (m : ℝ) ^ (foxWrightUpsilon A B + 1))) ^ m := by
    gcongr
  linarith

/-! ### Classical Special-Case Reductions -/

/-- When `A_l = 1` and `B_r = 1` for all `l, r`, the Fox–Wright function reduces to the
generalized hypergeometric series `Hypergeometric.generalized` (${}_pF_q$) scaled by
$\prod_l \Gamma(a_l) / \prod_r \Gamma(b_r)$. -/
theorem foxWright_eq_hypergeometric_of_one {p q : ℕ} {a : Fin p → ℂ} {b : Fin q → ℂ}
    (ha : ∀ (l : Fin p) (m : ℕ), a l ≠ -(m : ℂ))
    (hb : ∀ (r : Fin q) (m : ℕ), b r ≠ -(m : ℂ)) (z : ℂ) :
    foxWright a (fun _ ↦ 1) b (fun _ ↦ 1) z =
      ((∏ l : Fin p, Complex.Gamma (a l)) / (∏ r : Fin q, Complex.Gamma (b r))) *
        Hypergeometric.generalized a b z := by
  rw [foxWright_def, Hypergeometric.generalized_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hA : ∀ l : Fin p,
      Complex.Gamma (a l + (k : ℂ) * ((1 : ℝ) : ℂ)) =
        Complex.Gamma (a l) * (ascPochhammer ℂ k).eval (a l) := by
    intro l
    rw [ofReal_one, mul_one, ← Complex.Gamma_add_nat_div_Gamma_eq (a l) (ha l),
      mul_div_cancel₀ _ (Complex.Gamma_ne_zero (ha l))]
  have hB : ∀ r : Fin q,
      Complex.Gamma (b r + (k : ℂ) * ((1 : ℝ) : ℂ)) =
        Complex.Gamma (b r) * (ascPochhammer ℂ k).eval (b r) := by
    intro r
    rw [ofReal_one, mul_one, ← Complex.Gamma_add_nat_div_Gamma_eq (b r) (hb r),
      mul_div_cancel₀ _ (Complex.Gamma_ne_zero (hb r))]
  simp only [foxWrightTerm_def, Hypergeometric.generalizedCoeff_def, hA, hB,
    Finset.prod_mul_distrib]
  ring

/-- Setting `p = q = 1` and `a_1 = A_1 = 1` reduces ${}_1\psi_1$ to the two-parameter
Mittag–Leffler function `Complex.mittagLeffler (B 0) (b 0) z`. -/
theorem foxWright_one_one_eq_mittagLeffler (b : Fin 1 → ℂ) (B : Fin 1 → ℝ) (z : ℂ) :
    foxWright (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) b B z =
      Complex.mittagLeffler (B 0 : ℂ) (b 0) z := by
  rw [foxWright_eq_genWright]
  have h1c : (fun _ : Fin 1 ↦ (1 : ℂ)) = ![1] := by ext i; fin_cases i; rfl
  have h1r : (fun _ : Fin 1 ↦ (1 : ℝ)) = ![1] := by ext i; fin_cases i; rfl
  have hb : b = ![b 0] := by ext i; fin_cases i; rfl
  have hB : B = ![B 0] := by ext i; fin_cases i; rfl
  rw [h1c, h1r, hb, hB]
  exact Complex.genWright_one_one_one_eq_mittagLeffler (B 0) (b 0) z

/-- Setting `p = q = 0` reduces ${}_0\psi_0$ to `Complex.exp z`. -/
theorem foxWright_zero_zero_eq_exp (z : ℂ) :
    foxWright Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 z = Complex.exp z := by
  rw [foxWright_def, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  refine tsum_congr fun k ↦ ?_
  simp [foxWrightTerm_def]

end Papers.arxiv_2602_23764
