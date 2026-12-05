module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamed El Morsalani and Mohammed Barkatou, "Non-Autonomous Return Dynamics for Nested Convex
Bodies: Cubic Tangency, Summable Geometric Variation, and Critical Regimes", arXiv:2604.09872 (v2),
https://arxiv.org/abs/2604.09872v2. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_09872.ParabolicComparison

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Higher-Order and Critical Logarithmic Regimes for Non-Autonomous Return Recurrences

This module establishes sharp asymptotic decay laws for non-autonomous scalar recurrences with
decaying cubic perturbations and higher-order (quintic or quartic) stabilizing terms, including
critical logarithmic regimes and their synthetic model recurrences.

## Main declarations

- `Papers.arxiv_2604_09872.quintic_constant_rate`: constant-rate quintic regime with
  `s k ~ (4 * γ_lim * k) ^ (-1 / 4)`.
- `Papers.arxiv_2604_09872.critical_quintic_log`: critical logarithmic quintic regime with
  `s k ~ (4 * c * Real.log k) ^ (-1 / 4)`.
- `Papers.arxiv_2604_09872.critical_quartic_log`: critical logarithmic quartic regime with
  `s k ~ (3 * c * Real.log k) ^ (-1 / 3)`.
- `Papers.arxiv_2604_09872.synthetic_quintic_critical_rate`: small-initial-value and explicit
  `s₀ = 1 / 2` critical logarithmic rates for `s (k + 1) = s k - (k + 1)⁻¹ * (s k) ^ 5`.
- `Papers.arxiv_2604_09872.synthetic_quartic_critical_rate`: small-initial-value and explicit
  `s₀ = 1 / 2` critical logarithmic rates for `s (k + 1) = s k - (k + 1)⁻¹ * (s k) ^ 4`.

## Source correspondence

Formalizes Sections 5.3–5.5 and 6.4–6.5 of
`cubic_Dynamics_v3.tex` (`arXiv:2604.09872v2`):
- `\label{thm:quintic-constant-rate}` → `Papers.arxiv_2604_09872.quintic_constant_rate`
- `\label{thm:critical-quintic-log}` → `Papers.arxiv_2604_09872.critical_quintic_log`
- `\label{thm:critical-quartic-log}` → `Papers.arxiv_2604_09872.critical_quartic_log`
- `\label{eq:synthetic-quintic-recurrence}`,
  `\label{eq:normalized-quintic}` → `Papers.arxiv_2604_09872.synthetic_quintic_critical_rate`
- `\label{eq:synthetic-quartic-recurrence}`,
  `\label{eq:normalized-quartic}` → `Papers.arxiv_2604_09872.synthetic_quartic_critical_rate`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_09872

open Filter Asymptotics
open scoped Topology

/-! ### Shared Auxiliary Lemmas and Linear Multiplicative Bootstrap -/

private lemma summable_nat_add_one_rpow_neg {p : ℝ} (hp : 1 < p) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-p)) := by
  have h : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-p)) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (-p)) 1).mpr
      (Real.summable_nat_rpow.mpr (by linarith))
  exact h.congr fun k ↦ by push_cast; rfl

private lemma tendsto_nat_add_one_rpow_neg_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-p)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hp).comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_log_mul_add_one_rpow_neg_zero {η : ℝ} (hη : 0 < η) :
    Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) * ((k : ℝ) + 1) ^ (-η)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ η) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hη).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine squeeze_zero' ?_ ?_ hlog
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hk)) (Real.rpow_nonneg (by positivity) _)
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (Real.log_le_log hk_pos (by linarith))
      (Real.rpow_nonneg (by positivity) _)

private lemma harmonicSum_tendsto_atTop :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1)) atTop atTop :=
  harmonicSum_isEquivalent_log.symm.tendsto_atTop
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma finite_prefix_control {step : ℕ → ℝ → ℝ} {K m : ℕ} (hm : 1 ≤ m)
    {r_init U_need : ℝ} (hr_pos : 0 < r_init) (hU_pos : 0 < U_need)
    (hinit : ∀ k < K, ∀ x, 0 < x → x ≤ r_init → x / 2 ≤ step k x ∧ step k x ≤ 2 * x) :
    ∃ δ > 0, ∀ s₀, 0 < s₀ → s₀ < δ →
      let s := parabolicRecurrence step s₀
      (∀ k ≤ K, 0 < s k) ∧ U_need ≤ ((s K) ^ m)⁻¹ := by
  set s_target : ℝ := min r_init (min 1 U_need⁻¹)
  have hst_pos : 0 < s_target := lt_min hr_pos (lt_min one_pos (inv_pos.mpr hU_pos))
  refine ⟨s_target / (2 : ℝ) ^ K, div_pos hst_pos (by positivity), fun s₀ hs₀_pos hs₀_lt ↦ ?_⟩
  set s := parabolicRecurrence step s₀
  have hprefix : ∀ k ≤ K, 0 < s k ∧ s k ≤ (2 : ℝ) ^ k * s₀ := by
    intro k
    induction k with
    | zero => intro _; exact ⟨hs₀_pos, by simp [s]⟩
    | succ k ih =>
      intro hk
      obtain ⟨hsk_pos, hsk_le⟩ := ih (Nat.le_of_succ_le hk)
      have hsk_le_r : s k ≤ r_init := le_of_lt <| calc
        s k ≤ (2 : ℝ) ^ k * s₀ := hsk_le
        _ ≤ (2 : ℝ) ^ K * s₀ := by
            gcongr
            · norm_num
            · exact Nat.le_of_succ_le hk
        _ < (2 : ℝ) ^ K * (s_target / (2 : ℝ) ^ K) := by gcongr
        _ = s_target := by field_simp
        _ ≤ r_init := min_le_left _ _
      obtain ⟨hlo, hhi⟩ := hinit k (Nat.lt_of_succ_le hk) (s k) hsk_pos hsk_le_r
      refine ⟨lt_of_lt_of_le (half_pos hsk_pos) hlo, ?_⟩
      calc s (k + 1) = step k (s k) := rfl
        _ ≤ 2 * s k := hhi
        _ ≤ 2 * ((2 : ℝ) ^ k * s₀) := by gcongr
        _ = (2 : ℝ) ^ (k + 1) * s₀ := by rw [pow_succ']; ring
  have hsK_lt : s K < s_target := calc
    s K ≤ (2 : ℝ) ^ K * s₀ := (hprefix K le_rfl).2
    _ < (2 : ℝ) ^ K * (s_target / (2 : ℝ) ^ K) := by gcongr
    _ = s_target := by field_simp
  have hsK_pos : 0 < s K := (hprefix K le_rfl).1
  have hsK_le_one : s K ≤ 1 := hsK_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsK_pow_le : (s K) ^ m ≤ U_need⁻¹ := calc
    (s K) ^ m ≤ (s K) ^ 1 := pow_le_pow_of_le_one hsK_pos.le hsK_le_one hm
    _ = s K := pow_one _
    _ ≤ U_need⁻¹ := hsK_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨fun k hk ↦ (hprefix k hk).1, ?_⟩
  rw [← inv_inv U_need]
  exact inv_anti₀ (pow_pos hsK_pos m) hsK_pow_le

private lemma prod_step_identity (a f : ℕ → ℝ) (u₀ : ℝ) {K k : ℕ} (hKk : K ≤ k) :
    (1 + a k) * ((∏ j ∈ Finset.Ico K k, (1 + a j)) * u₀ +
        ∑ j ∈ Finset.Ico K k, (∏ l ∈ Finset.Ico (j + 1) k, (1 + a l)) * f j) + f k =
      (∏ j ∈ Finset.Ico K (k + 1), (1 + a j)) * u₀ +
      ∑ j ∈ Finset.Ico K (k + 1), (∏ l ∈ Finset.Ico (j + 1) (k + 1), (1 + a l)) * f j := by
  rw [Finset.prod_Ico_succ_top hKk, Finset.sum_Ico_succ_top hKk, Finset.Ico_self,
    Finset.prod_empty, one_mul, mul_add, Finset.mul_sum]
  have hsum_eq : ∑ j ∈ Finset.Ico K k,
      (1 + a k) * ((∏ l ∈ Finset.Ico (j + 1) k, (1 + a l)) * f j) =
      ∑ j ∈ Finset.Ico K k,
        (∏ l ∈ Finset.Ico (j + 1) (k + 1), (1 + a l)) * f j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.prod_Ico_succ_top (Finset.mem_Ico.mp hj).2]; ring
  rw [hsum_eq]; ring

private lemma linear_mult_bootstrap {K : ℕ}
    {s u w b B d : ℕ → ℝ} {U p_lo p_hi : ℝ}
    (hw_nonneg : ∀ k, 0 ≤ w k) (hw_le : ∀ k ≥ K, w k ≤ 1 / 2)
    (hprod : ∀ i n : ℕ, K ≤ i → i ≤ n →
      p_lo ≤ ∏ j ∈ Finset.Ico i n, (1 - w j) ∧
      ∏ j ∈ Finset.Ico i n, (1 - w j) ≤ 1 ∧
      ∏ j ∈ Finset.Ico i n, (1 + w j) ≤ p_hi)
    (hp_lo_pos : 0 < p_lo)
    (hb_nonneg : ∀ k ≥ K, 0 ≤ b k) (hB_nonneg : ∀ k ≥ K, 0 ≤ B k)
    (hd_nonneg : ∀ k, 0 ≤ d k) (hd_sum : Summable d)
    (hsK_pos : 0 < s K) (huK_nonneg : 0 ≤ u K) (huK_big : U + ∑' j, d j ≤ p_lo * u K)
    (hstep : ∀ k ≥ K, 0 < s k → U ≤ u k →
      0 < s (k + 1) ∧
      (1 - w k) * u k + b k - d k ≤ u (k + 1) ∧
      u (k + 1) ≤ (1 + w k) * u k + B k + d k) :
    (∀ n ≥ K, 0 < s n) ∧
    (∀ n ≥ K, U ≤ u n) ∧
    (∀ n ≥ K, p_lo * u K + p_lo * ∑ j ∈ Finset.Ico K n, b j - ∑' j, d j ≤ u n) ∧
    (∀ n ≥ K, u n ≤ p_hi * u K + p_hi * ∑ j ∈ Finset.Ico K n, (B j + d j)) := by
  have hlow_from_prod : ∀ n ≥ K,
      (∏ j ∈ Finset.Ico K n, (1 - w j)) * u K +
        ∑ j ∈ Finset.Ico K n, (∏ l ∈ Finset.Ico (j + 1) n, (1 - w l)) * (b j - d j) ≤ u n →
      p_lo * u K + p_lo * ∑ j ∈ Finset.Ico K n, b j - ∑' j, d j ≤ u n := by
    intro n hn hle
    have hsum_lo : p_lo * ∑ j ∈ Finset.Ico K n, b j - ∑ j ∈ Finset.Ico K n, d j ≤
        ∑ j ∈ Finset.Ico K n, (∏ l ∈ Finset.Ico (j + 1) n, (1 - w l)) * (b j - d j) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      obtain ⟨hKj, hjn⟩ := Finset.mem_Ico.mp hj
      obtain ⟨hlo, hle1, _⟩ := hprod (j + 1) n (Nat.le_succ_of_le hKj) hjn
      have := mul_le_mul_of_nonneg_right hlo (hb_nonneg j hKj)
      have := mul_le_mul_of_nonneg_right hle1 (hd_nonneg j)
      linarith
    have := hd_sum.sum_le_tsum (Finset.Ico K n) (fun j _ ↦ hd_nonneg j)
    have := mul_le_mul_of_nonneg_right (hprod K n le_rfl hn).1 huK_nonneg
    linarith
  have hind : ∀ t : ℕ,
      0 < s (K + t) ∧
      (∏ j ∈ Finset.Ico K (K + t), (1 - w j)) * u K +
        ∑ j ∈ Finset.Ico K (K + t), (∏ l ∈ Finset.Ico (j + 1) (K + t), (1 - w l)) * (b j - d j) ≤
          u (K + t) ∧
      u (K + t) ≤ (∏ j ∈ Finset.Ico K (K + t), (1 + w j)) * u K +
        ∑ j ∈ Finset.Ico K (K + t),
          (∏ l ∈ Finset.Ico (j + 1) (K + t), (1 + w l)) * (B j + d j) := by
    intro t; induction t with
    | zero => simp [hsK_pos]
    | succ t ih =>
      obtain ⟨hsk_pos, hlo_t, hhi_t⟩ := ih
      set k := K + t
      have hKk : K ≤ k := Nat.le_add_right K t
      have huk_low := hlow_from_prod k hKk hlo_t
      have : 0 ≤ p_lo * ∑ j ∈ Finset.Ico K k, b j :=
        mul_nonneg hp_lo_pos.le (Finset.sum_nonneg fun j hj ↦ hb_nonneg j (Finset.mem_Ico.mp hj).1)
      obtain ⟨hsucc_pos, hsucc_lo, hsucc_hi⟩ := hstep k hKk hsk_pos (by linarith)
      have hlo_next : (∏ j ∈ Finset.Ico K (k + 1), (1 - w j)) * u K +
          ∑ j ∈ Finset.Ico K (k + 1),
            (∏ l ∈ Finset.Ico (j + 1) (k + 1), (1 - w l)) * (b j - d j) ≤ u (k + 1) := by
        have hmul := mul_le_mul_of_nonneg_left hlo_t (by linarith [hw_le k hKk] : 0 ≤ 1 - w k)
        have hrew := prod_step_identity (fun j ↦ -w j) (fun j ↦ b j - d j) (u K) hKk
        simp only [← sub_eq_add_neg] at hrew
        linarith
      have hhi_next : u (k + 1) ≤ (∏ j ∈ Finset.Ico K (k + 1), (1 + w j)) * u K +
          ∑ j ∈ Finset.Ico K (k + 1),
            (∏ l ∈ Finset.Ico (j + 1) (k + 1), (1 + w l)) * (B j + d j) := by
        have hmul := mul_le_mul_of_nonneg_left hhi_t (by linarith [hw_nonneg k] : 0 ≤ 1 + w k)
        have hrew := prod_step_identity w (fun j ↦ B j + d j) (u K) hKk
        linarith
      simpa only [Nat.add_assoc] using ⟨hsucc_pos, hlo_next, hhi_next⟩
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn; exact (hind t).1
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hlow := hlow_from_prod (K + t) (Nat.le_add_right K t) (hind t).2.1
    have : 0 ≤ p_lo * ∑ j ∈ Finset.Ico K (K + t), b j :=
      mul_nonneg hp_lo_pos.le (Finset.sum_nonneg fun j hj ↦ hb_nonneg j (Finset.mem_Ico.mp hj).1)
    linarith
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact hlow_from_prod (K + t) (Nat.le_add_right K t) (hind t).2.1
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hhi := (hind t).2.2
    have huK_mul := mul_le_mul_of_nonneg_right
      (hprod K (K + t) le_rfl (Nat.le_add_right K t)).2.2 huK_nonneg
    have hsum_hi : ∑ j ∈ Finset.Ico K (K + t),
        (∏ l ∈ Finset.Ico (j + 1) (K + t), (1 + w l)) * (B j + d j) ≤
        p_hi * ∑ j ∈ Finset.Ico K (K + t), (B j + d j) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
      obtain ⟨hKj, hjn⟩ := Finset.mem_Ico.mp hj
      exact mul_le_mul_of_nonneg_right
        (hprod (j + 1) (K + t) (Nat.le_succ_of_le hKj) hjn).2.2
        (add_nonneg (hB_nonneg j hKj) (hd_nonneg j))
    linarith

private lemma tendsto_zero_of_inv_pow_tendsto_atTop {m : ℕ} {s : ℕ → ℝ}
    (hs_pos : ∀ k, 0 < s k)
    (hu_atTop : Tendsto (fun k ↦ ((s k) ^ m)⁻¹) atTop atTop) :
    Tendsto s atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu_atTop.eventually_gt_atTop ((ε ^ m)⁻¹))
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (hs_pos k)]
  have hpow : (s k) ^ m < ε ^ m := by
    have h2 := inv_strictAnti₀ (inv_pos.mpr (pow_pos hε m)) (hN k hk)
    simpa only [inv_inv] using h2
  by_contra hge; push Not at hge
  exact not_lt_of_ge (pow_le_pow_left₀ hε.le hge m) hpow

private lemma log_regime_bounds_of_bootstrap {m K : ℕ}
    {s d : ℕ → ℝ} {c_lo c_hi p_lo p_hi : ℝ}
    (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi) (hp_lo : 0 < p_lo) (hp_hi : 0 < p_hi)
    (hs_pos : ∀ k, 0 < s k) (hd_nonneg : ∀ k, 0 ≤ d k) (hd_sum : Summable d)
    (hlow : ∀ n ≥ K, p_lo * ((s K) ^ m)⁻¹ +
        p_lo * ∑ j ∈ Finset.Ico K n, (c_lo / ((j : ℝ) + 1)) - ∑' j, d j ≤ ((s n) ^ m)⁻¹)
    (hhigh : ∀ n ≥ K, ((s n) ^ m)⁻¹ ≤ p_hi * ((s K) ^ m)⁻¹ +
        p_hi * ∑ j ∈ Finset.Ico K n, (c_hi / ((j : ℝ) + 1) + d j)) :
    Tendsto s atTop (𝓝 0) ∧
    ∃ A₁ > 0, ∀ᶠ n in atTop, ((s n) ^ m)⁻¹ ≤ A₁ * Real.log (n : ℝ) := by
  have hH_div := harmonicSum_tendsto_atTop
  have hu_atTop : Tendsto (fun n ↦ ((s n) ^ m)⁻¹) atTop atTop := by
    have htail : Tendsto (fun n ↦ p_lo * ((s K) ^ m)⁻¹ +
        p_lo * c_lo * (∑ j ∈ Finset.range n, (1 : ℝ) / ((j : ℝ) + 1) -
          ∑ j ∈ Finset.range K, (1 : ℝ) / ((j : ℝ) + 1)) - ∑' j, d j) atTop atTop :=
      (((hH_div.atTop_add (tendsto_const_nhds (x := -∑ j ∈ Finset.range K,
        (1 : ℝ) / ((j : ℝ) + 1)))).const_mul_atTop (mul_pos hp_lo hc_lo)).atTop_add
        (tendsto_const_nhds (x := p_lo * ((s K) ^ m)⁻¹ - ∑' j, d j))).congr fun n ↦ by ring
    refine tendsto_atTop_mono' atTop ?_ htail
    filter_upwards [eventually_ge_atTop K] with n hn
    have hsplit := Finset.sum_range_add_sum_Ico (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1)) hn
    have hmul : ∑ j ∈ Finset.Ico K n, (c_lo / ((j : ℝ) + 1)) =
        c_lo * ∑ j ∈ Finset.Ico K n, (1 : ℝ) / ((j : ℝ) + 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hlow_n := hlow n hn
    rw [hmul, show ∑ j ∈ Finset.Ico K n, (1 : ℝ) / ((j : ℝ) + 1) =
      ∑ j ∈ Finset.range n, (1 : ℝ) / ((j : ℝ) + 1) -
        ∑ j ∈ Finset.range K, (1 : ℝ) / ((j : ℝ) + 1) by linarith] at hlow_n
    linarith
  refine ⟨tendsto_zero_of_inv_pow_tendsto_atTop hs_pos hu_atTop, ?_⟩
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hH_le : ∀ᶠ n : ℕ in atTop,
      ∑ j ∈ Finset.range n, (1 : ℝ) / ((j : ℝ) + 1) ≤ 2 * Real.log (n : ℝ) := by
    have hratio := (isEquivalent_iff_tendsto_one
      ((hlog_atTop.eventually_gt_atTop 0).mono fun _ h ↦ h.ne')).mp harmonicSum_isEquivalent_log
    filter_upwards [hratio.eventually_lt_const (by norm_num : (1 : ℝ) < 2),
      hlog_atTop.eventually_gt_atTop 0] with n hlt hpos
    exact ((div_lt_iff₀ hpos).mp hlt).le
  set A₁ : ℝ := p_hi * ((s K) ^ m)⁻¹ + p_hi * (∑' j, d j) + 2 * p_hi * c_hi + 1
  have hpu_nonneg : 0 ≤ p_hi * ((s K) ^ m)⁻¹ :=
    mul_nonneg hp_hi.le (inv_pos.mpr (pow_pos (hs_pos K) m)).le
  have hpd_nonneg : 0 ≤ p_hi * (∑' j, d j) := mul_nonneg hp_hi.le (tsum_nonneg hd_nonneg)
  have hA₁_pos : 0 < A₁ := by
    have h2 : 0 ≤ 2 * p_hi * c_hi := by positivity
    dsimp only [A₁]; linarith
  refine ⟨A₁, hA₁_pos, ?_⟩
  filter_upwards [eventually_ge_atTop K, hH_le, hlog_atTop.eventually_ge_atTop 1] with
      n hn hHn hlog1
  have hsum_hi : ∑ j ∈ Finset.Ico K n, (c_hi / ((j : ℝ) + 1) + d j) ≤
      c_hi * (2 * Real.log (n : ℝ)) + ∑' j, d j := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ j ∈ Finset.Ico K n, (c_hi / ((j : ℝ) + 1)) ≤ c_hi * (2 * Real.log (n : ℝ)) := by
      have hmul : ∑ j ∈ Finset.Ico K n, (c_hi / ((j : ℝ) + 1)) =
          c_hi * ∑ j ∈ Finset.Ico K n, (1 : ℝ) / ((j : ℝ) + 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hmul]; refine mul_le_mul_of_nonneg_left ?_ hc_hi.le
      rw [← Finset.sum_range_add_sum_Ico (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1)) hn] at hHn
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range K) ↦
        (by positivity : 0 ≤ (1 : ℝ) / ((j : ℝ) + 1))]
    linarith [hd_sum.sum_le_tsum (Finset.Ico K n) (fun j _ ↦ hd_nonneg j)]
  have hbound : ((s n) ^ m)⁻¹ ≤ p_hi * ((s K) ^ m)⁻¹ +
      p_hi * (c_hi * (2 * Real.log (n : ℝ)) + ∑' j, d j) := by
    have := mul_le_mul_of_nonneg_left hsum_hi hp_hi.le; linarith [hhigh n hn]
  have hlog_ge : p_hi * ((s K) ^ m)⁻¹ + p_hi * (∑' j, d j) ≤
      (p_hi * ((s K) ^ m)⁻¹ + p_hi * (∑' j, d j)) * Real.log (n : ℝ) := by
    nlinarith [show (1 : ℝ) ≤ Real.log (n : ℝ) from hlog1]
  dsimp only [A₁]; nlinarith

private lemma isEquivalent_log_rpow_of_weighted_increment {m : ℕ} (hm : 1 ≤ m) {s : ℕ → ℝ} {L : ℝ}
    (hL_pos : 0 < L) (hs_pos : ∀ k, 0 < s k)
    (hinc : ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ k in atTop,
        |((s (k + 1)) ^ m)⁻¹ - ((s k) ^ m)⁻¹ - L * ((1 : ℝ) / ((k : ℝ) + 1))| ≤
          δ k * ((1 : ℝ) / ((k : ℝ) + 1))) :
    s ~[atTop] (fun k : ℕ ↦ (L * Real.log (k : ℝ)) ^ (-(1 : ℝ) / (m : ℝ))) := by
  have hlim_H := tendsto_sum_div_of_tendsto_weighted (a := fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1))
    (u := fun k ↦ ((s k) ^ m)⁻¹) (L := L) (fun k ↦ by positivity) harmonicSum_tendsto_atTop hinc
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hH_div_log : Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1)) / Real.log (n : ℝ)) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one
      ((hlog_atTop.eventually_gt_atTop 0).mono fun _ h ↦ h.ne')).mp harmonicSum_isEquivalent_log
  have hlim_log : Tendsto (fun n : ℕ ↦ ((s n) ^ m)⁻¹ / (L * Real.log (n : ℝ))) atTop (𝓝 1) := by
    have hprod := (hlim_H.div_const L).mul hH_div_log
    rw [div_self hL_pos.ne', one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [harmonicSum_tendsto_atTop.eventually_gt_atTop 0,
      hlog_atTop.eventually_gt_atTop 0] with n hH hlog
    field_simp [hH.ne', hlog.ne', hL_pos.ne']
  exact isEquivalent_rpow_neg_inv_of_tendsto_pow_inv hm hs_pos
    ((hlog_atTop.eventually_gt_atTop 0).mono fun _ hn ↦ mul_pos hL_pos hn) hlim_log

private lemma tendsto_mul_rpow_one_of_isEquivalent_neg {s B : ℕ → ℝ} {p : ℝ}
    (hB : ∀ᶠ n in atTop, 0 < B n)
    (hs : s ~[atTop] (fun n ↦ (B n) ^ (-p))) :
    Tendsto (fun n ↦ s n * (B n) ^ p) atTop (𝓝 1) := by
  have hdiv := (isEquivalent_iff_tendsto_one
    (hB.mono fun n hn ↦ (Real.rpow_pos_of_pos hn _).ne')).mp hs
  refine hdiv.congr' ?_
  filter_upwards [hB] with n hn
  simp only [Pi.div_apply]; rw [Real.rpow_neg hn.le, div_inv_eq_mul]

private lemma tendsto_zero_of_sq_tendsto_zero {f : ℕ → ℝ}
    (hf : Tendsto (fun k ↦ (f k) ^ 2) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hf ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hf (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun k hk ↦ ?_⟩
  have h1 := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
  rw [Real.dist_eq, sub_zero]
  by_contra hge; push Not at hge
  have hsq : ε ^ 2 ≤ |f k| ^ 2 := by gcongr
  rw [sq_abs] at hsq; linarith

private lemma abs_three_add_sq_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

private lemma pow_le_of_inv_pow_ge {m : ℕ} {x r : ℝ} (hr : 0 < r)
    (h : (r ^ m)⁻¹ ≤ (x ^ m)⁻¹) : x ^ m ≤ r ^ m := by
  have := inv_anti₀ (inv_pos.mpr (pow_pos hr m)) h; simpa only [inv_inv] using this

private lemma le_of_pow_le_pow {m : ℕ} (hm : 1 ≤ m) {x r : ℝ} (hr : 0 ≤ r)
    (h : x ^ m ≤ r ^ m) : x ≤ r := by
  by_contra hgt; push Not at hgt
  exact not_lt_of_ge h (pow_lt_pow_left₀ hgt hr (Nat.one_le_iff_ne_zero.mp hm))

private lemma poly_z_bound {m : ℕ} (hm3 : 3 ≤ m) {β g R_val C_β M_g C_R r₁ x : ℝ}
    (hC_β : 0 ≤ C_β) (hM_g : 0 ≤ M_g) (hC_R : 0 ≤ C_R)
    (hr₁_le_one : r₁ ≤ 1) (hr₁_bd : r₁ ≤ 1 / (2 * (C_β + M_g + C_R) + 2))
    (hx_pos : 0 < x) (hx_le : x ≤ r₁)
    (hβ : |β| ≤ C_β) (hg : |g| ≤ M_g) (hR : |R_val| ≤ C_R * x ^ (m + 2)) :
    |β * x ^ 2 + g * x ^ m + R_val / x| ≤ 1 / 2 := by
  have hx_le_one : x ≤ 1 := hx_le.trans hr₁_le_one
  have hRx : |R_val / x| ≤ C_R * x ^ (m + 1) := by
    rw [abs_div, abs_of_pos hx_pos, div_le_iff₀ hx_pos]
    simpa only [pow_succ, ← mul_assoc] using hR
  have htri : |β * x ^ 2 + g * x ^ m + R_val / x| ≤ |β| * x ^ 2 + |g| * x ^ m + |R_val / x| := by
    have h1 := abs_add_le (β * x ^ 2 + g * x ^ m) (R_val / x)
    have h2 := abs_add_le (β * x ^ 2) (g * x ^ m)
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx_pos.le 2),
      abs_of_nonneg (pow_nonneg hx_pos.le m)] at h2
    linarith
  have hxm : x ^ m ≤ x ^ 2 := pow_le_pow_of_le_one hx_pos.le hx_le_one (by omega)
  have hxm1 : x ^ (m + 1) ≤ x ^ 2 := pow_le_pow_of_le_one hx_pos.le hx_le_one (by omega)
  have hx2_le : x ^ 2 ≤ r₁ :=
    ((pow_le_pow_of_le_one hx_pos.le hx_le_one (by decide : 1 ≤ 2)).trans_eq (pow_one x)).trans
      hx_le
  have hdenom : 0 < 2 * (C_β + M_g + C_R) + 2 := by linarith
  calc |β * x ^ 2 + g * x ^ m + R_val / x|
      ≤ |β| * x ^ 2 + |g| * x ^ m + |R_val / x| := htri
    _ ≤ C_β * x ^ 2 + M_g * x ^ 2 + C_R * x ^ 2 := by
        have h1 : |β| * x ^ 2 ≤ C_β * x ^ 2 := by gcongr
        have h2 : |g| * x ^ m ≤ M_g * x ^ 2 :=
          (mul_le_mul_of_nonneg_right hg (pow_nonneg hx_pos.le m)).trans
            (mul_le_mul_of_nonneg_left hxm hM_g)
        have h3 : |R_val / x| ≤ C_R * x ^ 2 := hRx.trans (mul_le_mul_of_nonneg_left hxm1 hC_R)
        linarith
    _ = (C_β + M_g + C_R) * x ^ 2 := by ring
    _ ≤ (C_β + M_g + C_R) * (1 / (2 * (C_β + M_g + C_R) + 2)) :=
        mul_le_mul_of_nonneg_left (hx2_le.trans hr₁_bd) (by linarith)
    _ ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ hdenom]; linarith

private lemma poly_step_error {m p : ℕ} (hm4 : m ≤ 4) (hp1 : 1 ≤ p) (hpm : p ≤ m - 2)
    {β g R_val M_g C_R C_m x y : ℝ}
    (hC_m_nonneg : 0 ≤ C_m)
    (hC_m : ∀ z : ℝ, |z| ≤ 1 / 2 → |(1 + z)⁻¹ ^ m - (1 - (m : ℝ) * z)| ≤ C_m * z ^ 2)
    (hx_pos : 0 < x) (hx_le_one : x ≤ 1)
    (hg : |g| ≤ M_g) (hR : |R_val| ≤ C_R * x ^ (m + 1 + p))
    (hy : y = x + β * x ^ 3 + g * x ^ (m + 1) + R_val)
    (hz_bd : |β * x ^ 2 + g * x ^ m + R_val / x| ≤ 1 / 2) :
    |(y ^ m)⁻¹ - (x ^ m)⁻¹ - (-((m : ℝ) * g) - (m : ℝ) * β * (x ^ (m - 2))⁻¹)| ≤
      ((m : ℝ) * C_R + 3 * C_m * (M_g ^ 2 + C_R ^ 2)) * x ^ p + (3 * C_m) * β ^ 2 := by
  have hm2 : 2 ≤ m := by omega
  set z : ℝ := β * x ^ 2 + g * x ^ m + R_val / x
  have hfac : y = x * (1 + z) := by
    rw [hy]; dsimp only [z]; rw [pow_succ']; field_simp [hx_pos.ne']; ring
  have hxm_split : x ^ m = x ^ (m - 2) * x ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hm2]
  have hid : (y ^ m)⁻¹ - (x ^ m)⁻¹ - (-((m : ℝ) * g) - (m : ℝ) * β * (x ^ (m - 2))⁻¹) =
      (x ^ m)⁻¹ * ((1 + z)⁻¹ ^ m - (1 - (m : ℝ) * z)) - (m : ℝ) * (R_val / x ^ (m + 1)) := by
    have hym : (y ^ m)⁻¹ = (x ^ m)⁻¹ * (1 + z)⁻¹ ^ m := by
      rw [hfac, mul_pow, mul_inv, inv_pow]
    have h1 : (x ^ m)⁻¹ * x ^ 2 = (x ^ (m - 2))⁻¹ := by
      rw [hxm_split, mul_inv]; field_simp [hx_pos.ne']
    have h2 : (x ^ m)⁻¹ * x ^ m = 1 := inv_mul_cancel₀ (pow_pos hx_pos m).ne'
    have h3 : (x ^ m)⁻¹ * (R_val / x) = R_val / (x * x ^ m) := by field_simp [hx_pos.ne']
    have hxz : (x ^ m)⁻¹ * (-(m : ℝ) * z) =
        -(m : ℝ) * β * (x ^ (m - 2))⁻¹ - (m : ℝ) * g - (m : ℝ) * (R_val / x ^ (m + 1)) := by
      dsimp only [z]; rw [pow_succ']
      linear_combination -(m : ℝ) * β * h1 - (m : ℝ) * g * h2 - (m : ℝ) * h3
    rw [hym]; linear_combination hxz
  have hRx : |R_val / x| ≤ C_R * x ^ (m + p) := by
    rw [abs_div, abs_of_pos hx_pos, div_le_iff₀ hx_pos]
    simpa only [show m + 1 + p = m + p + 1 by omega, pow_succ, ← mul_assoc] using hR
  have htermR : |(m : ℝ) * (R_val / x ^ (m + 1))| ≤ (m : ℝ) * C_R * x ^ p := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hpow : 0 < x ^ (m + 1) := pow_pos hx_pos (m + 1)
    rw [abs_mul, abs_of_pos hm_pos, abs_div, abs_of_pos hpow, ← mul_div_assoc, div_le_iff₀ hpow]
    calc (m : ℝ) * |R_val| ≤ (m : ℝ) * (C_R * x ^ (m + 1 + p)) :=
          mul_le_mul_of_nonneg_left hR hm_pos.le
      _ = (m : ℝ) * C_R * x ^ p * x ^ (m + 1) := by
          rw [show m + 1 + p = p + (m + 1) by omega, pow_add]; ring
  have hz2 : z ^ 2 ≤ 3 * (β ^ 2 * x ^ 4 + M_g ^ 2 * x ^ (2 * m) +
      C_R ^ 2 * x ^ (2 * m + 2 * p)) := by
    have h3 := abs_three_add_sq_le (β * x ^ 2) (g * x ^ m) (R_val / x)
    have h1 : (β * x ^ 2) ^ 2 = β ^ 2 * x ^ 4 := by ring
    have h2 : (g * x ^ m) ^ 2 ≤ M_g ^ 2 * x ^ (2 * m) := by
      have hg2 : g ^ 2 ≤ M_g ^ 2 := by rw [← sq_abs g]; exact pow_le_pow_left₀ (abs_nonneg _) hg 2
      rw [mul_pow, ← pow_mul, mul_comm m 2]
      exact mul_le_mul_of_nonneg_right hg2 (pow_nonneg hx_pos.le _)
    have h4 : (R_val / x) ^ 2 ≤ C_R ^ 2 * x ^ (2 * m + 2 * p) := by
      have hsq : (R_val / x) ^ 2 ≤ (C_R * x ^ (m + p)) ^ 2 := by
        rw [← sq_abs (R_val / x)]; exact pow_le_pow_left₀ (abs_nonneg _) hRx 2
      have hpow : (x ^ (m + p)) ^ 2 = x ^ (2 * m + 2 * p) := by
        rw [← pow_mul]; congr 1; omega
      rw [mul_pow, hpow] at hsq; exact hsq
    dsimp only [z]; linarith
  have hxm_pos : 0 < (x ^ m)⁻¹ := inv_pos.mpr (pow_pos hx_pos m)
  have hxz2 : (x ^ m)⁻¹ * z ^ 2 ≤ 3 * β ^ 2 + 3 * (M_g ^ 2 + C_R ^ 2) * x ^ p := by
    have ht1 : (x ^ m)⁻¹ * (β ^ 2 * x ^ 4) ≤ β ^ 2 := by
      rw [show x ^ 4 = x ^ m * x ^ (4 - m) by rw [← pow_add, Nat.add_sub_of_le hm4],
        show (x ^ m)⁻¹ * (β ^ 2 * (x ^ m * x ^ (4 - m))) = β ^ 2 * x ^ (4 - m) by
          field_simp [hx_pos.ne']]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hx_pos.le hx_le_one)
    have ht2 : (x ^ m)⁻¹ * (M_g ^ 2 * x ^ (2 * m)) ≤ M_g ^ 2 * x ^ p := by
      rw [show x ^ (2 * m) = x ^ m * x ^ m by rw [two_mul, pow_add],
        show (x ^ m)⁻¹ * (M_g ^ 2 * (x ^ m * x ^ m)) = M_g ^ 2 * x ^ m by
          field_simp [hx_pos.ne']]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx_pos.le hx_le_one (by omega))
        (sq_nonneg _)
    have ht3 : (x ^ m)⁻¹ * (C_R ^ 2 * x ^ (2 * m + 2 * p)) ≤ C_R ^ 2 * x ^ p := by
      rw [show x ^ (2 * m + 2 * p) = x ^ m * x ^ (m + 2 * p) by rw [← pow_add]; congr 1; omega,
        show (x ^ m)⁻¹ * (C_R ^ 2 * (x ^ m * x ^ (m + 2 * p))) = C_R ^ 2 * x ^ (m + 2 * p) by
          field_simp [hx_pos.ne']]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx_pos.le hx_le_one (by omega))
        (sq_nonneg _)
    have hstep := mul_le_mul_of_nonneg_left hz2 hxm_pos.le
    linarith [show (x ^ m)⁻¹ * (3 * (β ^ 2 * x ^ 4 + M_g ^ 2 * x ^ (2 * m) +
        C_R ^ 2 * x ^ (2 * m + 2 * p))) =
        3 * ((x ^ m)⁻¹ * (β ^ 2 * x ^ 4) + (x ^ m)⁻¹ * (M_g ^ 2 * x ^ (2 * m)) +
          (x ^ m)⁻¹ * (C_R ^ 2 * x ^ (2 * m + 2 * p))) by ring,
      show 3 * (β ^ 2 + M_g ^ 2 * x ^ p + C_R ^ 2 * x ^ p) =
        3 * β ^ 2 + 3 * (M_g ^ 2 + C_R ^ 2) * x ^ p by ring]
  have htermQ : |(x ^ m)⁻¹ * ((1 + z)⁻¹ ^ m - (1 - (m : ℝ) * z))| ≤
      3 * C_m * (M_g ^ 2 + C_R ^ 2) * x ^ p + (3 * C_m) * β ^ 2 := by
    rw [abs_mul, abs_of_pos hxm_pos]
    calc (x ^ m)⁻¹ * |(1 + z)⁻¹ ^ m - (1 - (m : ℝ) * z)|
        ≤ C_m * ((x ^ m)⁻¹ * z ^ 2) := by
          have := mul_le_mul_of_nonneg_left (hC_m z hz_bd) hxm_pos.le; linarith
      _ ≤ C_m * (3 * β ^ 2 + 3 * (M_g ^ 2 + C_R ^ 2) * x ^ p) :=
          mul_le_mul_of_nonneg_left hxz2 hC_m_nonneg
      _ = 3 * C_m * (M_g ^ 2 + C_R ^ 2) * x ^ p + (3 * C_m) * β ^ 2 := by ring
  rw [hid]
  calc |(x ^ m)⁻¹ * ((1 + z)⁻¹ ^ m - (1 - (m : ℝ) * z)) - (m : ℝ) * (R_val / x ^ (m + 1))|
      ≤ |(x ^ m)⁻¹ * ((1 + z)⁻¹ ^ m - (1 - (m : ℝ) * z))| +
          |(m : ℝ) * (R_val / x ^ (m + 1))| := abs_sub _ _
    _ ≤ (3 * C_m * (M_g ^ 2 + C_R ^ 2) * x ^ p + (3 * C_m) * β ^ 2) + (m : ℝ) * C_R * x ^ p :=
        add_le_add htermQ htermR
    _ = ((m : ℝ) * C_R + 3 * C_m * (M_g ^ 2 + C_R ^ 2)) * x ^ p + (3 * C_m) * β ^ 2 := by ring

/-- Constant-rate quintic parabolic law: for
`s (k + 1) = s k + β k * (s k) ^ 3 + γ k * (s k) ^ 5 + R k (s k)` with `γ k → -γ_lim`
(`γ_lim > 0`), `|β k| ≤ C * (k + 1) ^ (-1 / 2 - η)` (`η > 0`), and `|R k s| ≤ C * |s| ^ 7` on
`(0, r]`, every sufficiently small positive initial value `s₀` generates a positive orbit converging
to `0` with `s k ~ (4 * γ_lim * k) ^ (-1 / 4)`. -/
theorem quintic_constant_rate {β γ : ℕ → ℝ} {R : ℕ → ℝ → ℝ} {γ_lim C η r : ℝ}
    (hγ_pos : 0 < γ_lim)
    (hγ_tendsto : Filter.Tendsto γ Filter.atTop (nhds (-γ_lim)))
    (hη_pos : 0 < η)
    (hβ : ∀ k : ℕ, |β k| ≤ C * ((k : ℝ) + 1) ^ (-(1 : ℝ) / 2 - η))
    (hr_pos : 0 < r)
    (hR : ∀ k : ℕ, ∀ s : ℝ, 0 < s → s ≤ r → |R k s| ≤ C * |s| ^ 7) :
    ∃ δ > 0, ∀ s₀ : ℝ, 0 < s₀ → s₀ < δ →
      let s := parabolicRecurrence (fun k x ↦ x + β k * x ^ 3 + γ k * x ^ 5 + R k x) s₀
      (∀ k, 0 < s k) ∧ Filter.Tendsto s Filter.atTop (nhds 0) ∧
        s ~[Filter.atTop] (fun k : ℕ ↦ (4 * γ_lim * (k : ℝ)) ^ (-(1 : ℝ) / 4)) := by
  have hC_nonneg : 0 ≤ C := by
    have h0 := hβ 0
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at h0
    exact (abs_nonneg _).trans h0
  have hβ_le_C : ∀ k : ℕ, |β k| ≤ C := fun k ↦ by
    have hrpow : ((k : ℝ) + 1) ^ (-(1 : ℝ) / 2 - η) ≤ 1 :=
      (Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (by linarith)).trans_eq (Real.one_rpow _)
    exact (hβ k).trans (by nlinarith)
  have hβ2_le : ∀ k : ℕ, (β k) ^ 2 ≤ C ^ 2 * ((k : ℝ) + 1) ^ (-(1 + 2 * η)) := fun k ↦ by
    have h1 : (β k) ^ 2 ≤ (C * ((k : ℝ) + 1) ^ (-(1 : ℝ) / 2 - η)) ^ 2 := by
      rw [← sq_abs (β k)]; exact pow_le_pow_left₀ (abs_nonneg _) (hβ k) 2
    have hrpow : (((k : ℝ) + 1) ^ (-(1 : ℝ) / 2 - η)) ^ 2 =
        ((k : ℝ) + 1) ^ (-(1 + 2 * η)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    rw [mul_pow, hrpow] at h1; exact h1
  have hβ2_sum : Summable (fun k ↦ (β k) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hβ2_le
      ((summable_nat_add_one_rpow_neg (by linarith)).mul_left (C ^ 2))
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hγ_tendsto 1 one_pos
  set M_γ : ℝ := max 1 (max (γ_lim + 1)
    (Finset.sup' (Finset.range (K₀ + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K₀)⟩
      (fun k ↦ |γ k|)))
  have hM_γ_ge_one : 1 ≤ M_γ := le_max_left _ _
  have hγ_abs_le : ∀ k, |γ k| ≤ M_γ := fun k ↦ by
    by_cases hk : k ≤ K₀
    · exact le_trans (Finset.le_sup' (f := fun j ↦ |γ j|)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
        ((le_max_right _ _).trans (le_max_right _ _))
    · have h1 := hK₀ k (Nat.le_of_not_ge hk)
      rw [Real.dist_eq, sub_neg_eq_add] at h1
      have h2 : |γ k| ≤ γ_lim + 1 := by
        have := abs_sub_abs_le_abs_add (γ k) γ_lim
        rw [abs_of_pos hγ_pos] at this; linarith
      exact h2.trans ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hγ_tendsto (γ_lim / 4) (by positivity)
  have hγ_neg : ∀ k ≥ K₁, (3 / 4) * γ_lim ≤ -γ k := fun k hk ↦ by
    have h1 := hK₁ k hk; rw [Real.dist_eq, sub_neg_eq_add] at h1
    linarith [(abs_lt.mp h1).2]
  set w : ℕ → ℝ := fun k ↦ (8 / γ_lim) * (β k) ^ 2
  have hw_nonneg : ∀ k, 0 ≤ w k := fun k ↦ by dsimp only [w]; positivity
  have hw_sum : Summable w := hβ2_sum.mul_left (8 / γ_lim)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hw_sum.tendsto_atTop_zero (1 / 2) (by norm_num)
  set K : ℕ := max K₁ K₂
  have hw_le : ∀ k ≥ K, w k ≤ 1 / 2 := fun k hk ↦ by
    have h1 := hK₂ k (le_trans (le_max_right _ _) hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hw_nonneg k)] at h1; exact h1.le
  set r₁ : ℝ := min r (min 1 (1 / (2 * (C + M_γ + C) + 2)))
  have hr₁_pos : 0 < r₁ := lt_min hr_pos (lt_min one_pos (by positivity))
  have hr₁_le_r : r₁ ≤ r := min_le_left _ _
  have hr₁_le_one : r₁ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hR_pow : ∀ k x, 0 < x → x ≤ r₁ → |R k x| ≤ C * x ^ (4 + 2) := fun k x hx hxr ↦ by
    have h1 := hR k x hx (hxr.trans hr₁_le_r)
    rw [abs_of_pos hx] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hx.le (hxr.trans hr₁_le_one) (by decide)) hC_nonneg)
  have hz_small : ∀ k x, 0 < x → x ≤ r₁ → |β k * x ^ 2 + γ k * x ^ 4 + R k x / x| ≤ 1 / 2 :=
    fun k x hx hx_le ↦ poly_z_bound (m := 4) (by decide) hC_nonneg (by linarith) hC_nonneg
      hr₁_le_one ((min_le_right _ _).trans (min_le_right _ _)) hx hx_le (hβ_le_C k)
      (hγ_abs_le k) (hR_pow k x hx hx_le)
  obtain ⟨C₄, hC₄_nonneg, hC₄_raw⟩ := abs_one_add_inv_pow_sub_le (m := 4) (by decide)
  have hC₄ : ∀ z : ℝ, |z| ≤ 1 / 2 → |(1 + z)⁻¹ ^ 4 - (1 - (4 : ℝ) * z)| ≤ C₄ * z ^ 2 := by
    simpa only [Nat.cast_ofNat] using hC₄_raw
  set C_E : ℝ := 4 * C + 3 * C₄ * (M_γ ^ 2 + C ^ 2)
  set C_β : ℝ := 3 * C₄
  have hC_E_nonneg : 0 ≤ C_E := by positivity
  set d : ℕ → ℝ := fun k ↦ C_β * (β k) ^ 2
  have hd_nonneg : ∀ k, 0 ≤ d k := fun k ↦ by dsimp only [d, C_β]; positivity
  have hd_sum : Summable d := hβ2_sum.mul_left C_β
  set thr : ℝ := γ_lim / (2 * (C_E + 1))
  have hthr_pos : 0 < thr := by positivity
  set U : ℝ := max ((r₁ ^ 4)⁻¹) ((thr ^ 2)⁻¹)
  have hU_pos : 0 < U := lt_of_lt_of_le (inv_pos.mpr (pow_pos hr₁_pos 4)) (le_max_left _ _)
  obtain ⟨p_lo, p_hi, hp_lo_pos, hp_lo_le, hprod⟩ :=
    exists_prod_bounds_of_summable hw_nonneg hw_sum hw_le
  have hp_hi_pos : 0 < p_hi := lt_of_lt_of_le hp_lo_pos hp_lo_le
  set step : ℕ → ℝ → ℝ := fun k x ↦ x + β k * x ^ 3 + γ k * x ^ 5 + R k x
  have hstep_factor : ∀ k x, 0 < x →
      step k x = x * (1 + (β k * x ^ 2 + γ k * x ^ 4 + R k x / x)) := fun k x hx ↦ by
    dsimp only [step]; field_simp [hx.ne']; ring
  have hinit : ∀ k < K, ∀ x, 0 < x → x ≤ r₁ → x / 2 ≤ step k x ∧ step k x ≤ 2 * x := by
    intro k _ x hx_pos hx_le; rw [hstep_factor k x hx_pos]
    have hz := abs_le.mp (hz_small k x hx_pos hx_le); exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := finite_prefix_control (step := step) (K := K) (m := 4)
    (by decide) hr₁_pos (div_pos (add_pos_of_pos_of_nonneg hU_pos (tsum_nonneg hd_nonneg))
      hp_lo_pos) hinit
  refine ⟨δ, hδ_pos, fun s₀ hs₀_pos hs₀_lt ↦ ?_⟩
  set s : ℕ → ℝ := parabolicRecurrence step s₀
  set u : ℕ → ℝ := fun k ↦ ((s k) ^ 4)⁻¹
  obtain ⟨hpos_le_K, huK_ge⟩ := hδ s₀ hs₀_pos hs₀_lt
  have hsK_pos : 0 < s K := hpos_le_K K le_rfl
  have huK_big : U + ∑' j, d j ≤ p_lo * u K := by
    have := (div_le_iff₀ hp_lo_pos).mp huK_ge; simpa only [u, mul_comm] using this
  have hE_bound : ∀ k, 0 < s k → s k ≤ r₁ →
      |u (k + 1) - u k - (-4 * γ k - 4 * β k * ((s k) ^ 2)⁻¹)| ≤
        C_E * (s k) ^ 2 + C_β * (β k) ^ 2 := fun k hsk_pos hsk_le ↦ by
    have hR7 : |R k (s k)| ≤ C * (s k) ^ (4 + 1 + 2) := by
      have h0 := hR k (s k) hsk_pos (hsk_le.trans hr₁_le_r); rwa [abs_of_pos hsk_pos] at h0
    have hstep_eq : s (k + 1) = s k + β k * (s k) ^ 3 + γ k * (s k) ^ (4 + 1) + R k (s k) := rfl
    have hpe := poly_step_error (m := 4) (p := 2) le_rfl (by decide) (by decide)
      hC₄_nonneg hC₄ hsk_pos (hsk_le.trans hr₁_le_one)
      (hγ_abs_le k) hR7 hstep_eq (hz_small k (s k) hsk_pos hsk_le)
    simpa only [Nat.cast_ofNat, neg_mul, show (4 : ℕ) - 2 = 2 by rfl] using hpe
  have hboot_step : ∀ k ≥ K, 0 < s k → U ≤ u k →
      0 < s (k + 1) ∧
      (1 - w k) * u k + 2 * γ_lim - d k ≤ u (k + 1) ∧
      u (k + 1) ≤ (1 + w k) * u k + (4 * M_γ + γ_lim) + d k := by
    intro k hk hsk_pos huk_ge
    have hsk_le : s k ≤ r₁ := le_of_pow_le_pow (by decide : 1 ≤ 4) hr₁_pos.le
      (pow_le_of_inv_pow_ge hr₁_pos ((le_max_left _ _).trans huk_ge))
    have hsk2_le : (s k) ^ 2 ≤ thr := by
      have h4 : (s k) ^ 4 ≤ thr ^ 2 := by
        have := inv_anti₀ (inv_pos.mpr (sq_pos_of_pos hthr_pos)) ((le_max_right _ _).trans huk_ge)
        simpa only [u, inv_inv] using this
      exact le_of_pow_le_pow (by decide : 1 ≤ 2) hthr_pos.le
        (by linarith [show ((s k) ^ 2) ^ 2 = (s k) ^ 4 by ring])
    have hCE_le : C_E * (s k) ^ 2 ≤ γ_lim / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hsk2_le hC_E_nonneg
      have h2 : C_E * thr ≤ γ_lim / 2 := by
        dsimp only [thr]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      linarith
    have hsucc_pos : 0 < s (k + 1) := by
      change 0 < step k (s k); rw [hstep_factor k (s k) hsk_pos]
      have hz := (abs_le.mp (hz_small k (s k) hsk_pos hsk_le)).1; nlinarith
    have hyoung : 4 * |β k| * ((s k) ^ 2)⁻¹ ≤ γ_lim / 2 + w k * u k := by
      have hsq : 0 ≤ (2 / γ_lim) * (γ_lim / 2 - 2 * |β k| * ((s k) ^ 2)⁻¹) ^ 2 :=
        mul_nonneg (by positivity) (sq_nonneg _)
      have hpow : (((s k) ^ 2)⁻¹) ^ 2 = u k := by dsimp only [u]; rw [← inv_pow, ← pow_mul, inv_pow]
      have hexp : (γ_lim / 2 - 2 * |β k| * ((s k) ^ 2)⁻¹) ^ 2 =
          γ_lim ^ 2 / 4 - 2 * γ_lim * |β k| * ((s k) ^ 2)⁻¹ + 4 * (β k) ^ 2 * u k := by
        calc (γ_lim / 2 - 2 * |β k| * ((s k) ^ 2)⁻¹) ^ 2
            = γ_lim ^ 2 / 4 - 2 * γ_lim * |β k| * ((s k) ^ 2)⁻¹ +
                4 * |β k| ^ 2 * (((s k) ^ 2)⁻¹) ^ 2 := by ring
          _ = _ := by rw [sq_abs, hpow]
      rw [hexp] at hsq
      have hid : (2 / γ_lim) * (γ_lim ^ 2 / 4 - 2 * γ_lim * |β k| * ((s k) ^ 2)⁻¹ +
          4 * (β k) ^ 2 * u k) = γ_lim / 2 + w k * u k - 4 * |β k| * ((s k) ^ 2)⁻¹ := by
        dsimp only [w]; field_simp [hγ_pos.ne']; ring
      linarith
    have hE := abs_le.mp (hE_bound k hsk_pos hsk_le)
    have hβ_abs : |4 * β k * ((s k) ^ 2)⁻¹| = 4 * |β k| * ((s k) ^ 2)⁻¹ := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos (inv_pos.mpr (sq_pos_of_pos hsk_pos))]
    have hβ_pm := abs_le.mp (hβ_abs.le.trans hyoung)
    have hγ_lo : (3 / 4) * γ_lim ≤ -γ k := hγ_neg k (le_trans (le_max_left _ _) hk)
    have hγ_hi : -γ k ≤ M_γ := by linarith [(abs_le.mp (hγ_abs_le k)).1]
    exact ⟨hsucc_pos, by dsimp only [d]; linarith [hE.1, hβ_pm.2],
      by dsimp only [d]; linarith [hE.2, hβ_pm.1]⟩
  obtain ⟨hpos_ge_K, hu_ge_U, hlow, hhigh⟩ := linear_mult_bootstrap (K := K) (s := s) (u := u)
    (w := w) (b := fun _ ↦ 2 * γ_lim) (B := fun _ ↦ 4 * M_γ + γ_lim) (d := d)
    (U := U) (p_lo := p_lo) (p_hi := p_hi)
    hw_nonneg hw_le hprod hp_lo_pos (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity)
    hd_nonneg hd_sum hsK_pos (inv_pos.mpr (pow_pos hsK_pos 4)).le huK_big hboot_step
  have hs_pos : ∀ k, 0 < s k := fun k ↦ by
    by_cases hk : k ≤ K
    · exact hpos_le_K k hk
    · exact hpos_ge_K k (Nat.le_of_not_ge hk)
  have hs_le_r₁ : ∀ k ≥ K, s k ≤ r₁ := fun k hk ↦
    le_of_pow_le_pow (by decide : 1 ≤ 4) hr₁_pos.le
      (pow_le_of_inv_pow_ge hr₁_pos ((le_max_left _ _).trans (hu_ge_U k hk)))
  have hu_atTop : Tendsto u atTop atTop := by
    have hlin : Tendsto (fun n : ℕ ↦ p_lo * u K +
        p_lo * (2 * γ_lim) * ((n : ℝ) - (K : ℝ)) - ∑' j, d j) atTop atTop := by
      have h1 := (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := -(K : ℝ)))).const_mul_atTop
        (by positivity : 0 < p_lo * (2 * γ_lim))
      have h2 := h1.atTop_add (tendsto_const_nhds (x := p_lo * u K - ∑' j, d j))
      exact h2.congr fun n ↦ by ring
    refine tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [eventually_ge_atTop K] with n hn
    have hsum : ∑ _ ∈ Finset.Ico K n, (2 * γ_lim) = (2 * γ_lim) * ((n : ℝ) - (K : ℝ)) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hn]; ring
    have := hlow n hn
    rw [hsum] at this; linarith
  have hs_zero : Tendsto s atTop (𝓝 0) := tendsto_zero_of_inv_pow_tendsto_atTop hs_pos hu_atTop
  set A₁ : ℝ := p_hi * u K + p_hi * (4 * M_γ + γ_lim) + p_hi * (∑' j, d j) + 1
  have hA₁_pos : 0 < A₁ := by
    have : 0 ≤ p_hi * u K := mul_nonneg hp_hi_pos.le (inv_pos.mpr (pow_pos hsK_pos 4)).le
    have : 0 ≤ p_hi * (∑' j, d j) := mul_nonneg hp_hi_pos.le (tsum_nonneg hd_nonneg)
    have : 0 ≤ p_hi * (4 * M_γ + γ_lim) := by positivity
    linarith
  have hu_upper : ∀ n ≥ K, u n ≤ A₁ * ((n : ℝ) + 1) := fun n hn ↦ by
    have hsum : ∑ j ∈ Finset.Ico K n, (4 * M_γ + γ_lim + d j) ≤
        (4 * M_γ + γ_lim) * (n : ℝ) + ∑' j, d j := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hn]
      have hd_ts := hd_sum.sum_le_tsum (Finset.Ico K n) (fun j _ ↦ hd_nonneg j)
      have hKn : (n : ℝ) - (K : ℝ) ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) K]
      have h1 : ((n : ℝ) - (K : ℝ)) * (4 * M_γ + γ_lim) ≤ (n : ℝ) * (4 * M_γ + γ_lim) :=
        mul_le_mul_of_nonneg_right hKn (by positivity)
      linarith
    have h1 := hhigh n hn
    have h2 : p_hi * ∑ j ∈ Finset.Ico K n, (4 * M_γ + γ_lim + d j) ≤
        p_hi * ((4 * M_γ + γ_lim) * (n : ℝ) + ∑' j, d j) :=
      mul_le_mul_of_nonneg_left hsum hp_hi_pos.le
    have hpu_nonneg : 0 ≤ p_hi * u K := mul_nonneg hp_hi_pos.le (inv_pos.mpr (pow_pos hsK_pos 4)).le
    have hpd_nonneg : 0 ≤ p_hi * (∑' j, d j) := mul_nonneg hp_hi_pos.le (tsum_nonneg hd_nonneg)
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp only [A₁]
    nlinarith
  have hβ_term_zero : Tendsto (fun k ↦ 4 * β k * ((s k) ^ 2)⁻¹) atTop (𝓝 0) := by
    refine tendsto_zero_of_sq_tendsto_zero ?_
    have hdom : Tendsto (fun k : ℕ ↦ 16 * C ^ 2 * A₁ * ((k : ℝ) + 1) ^ (-(2 * η)))
        atTop (𝓝 0) := by
      simpa using (tendsto_nat_add_one_rpow_neg_zero (p := 2 * η) (by positivity)).const_mul
        (16 * C ^ 2 * A₁)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ hdom
    filter_upwards [eventually_ge_atTop K] with k hk
    have hsq_eq : (4 * β k * ((s k) ^ 2)⁻¹) ^ 2 = 16 * (β k) ^ 2 * u k := by
      dsimp only [u]; rw [mul_pow, mul_pow, ← inv_pow, ← pow_mul]; norm_num
    rw [hsq_eq]
    have h1 : 16 * (β k) ^ 2 * u k ≤
        16 * (C ^ 2 * ((k : ℝ) + 1) ^ (-(1 + 2 * η))) * (A₁ * ((k : ℝ) + 1)) := by
      have hu_nonneg : 0 ≤ u k := (inv_pos.mpr (pow_pos (hs_pos k) 4)).le
      have hstep1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hβ2_le k) (by norm_num : (0 : ℝ) ≤ 16)) hu_nonneg
      have hstep2 := mul_le_mul_of_nonneg_left (hu_upper k hk)
        (by positivity : 0 ≤ 16 * (C ^ 2 * ((k : ℝ) + 1) ^ (-(1 + 2 * η))))
      exact hstep1.trans hstep2
    have hrpow : ((k : ℝ) + 1) ^ (-(1 + 2 * η)) * ((k : ℝ) + 1) =
        ((k : ℝ) + 1) ^ (-(2 * η)) := by
      rw [show (-(2 * η) : ℝ) = -(1 + 2 * η) + 1 by ring,
        Real.rpow_add_one (by positivity : ((k : ℝ) + 1) ≠ 0)]
    calc 16 * (β k) ^ 2 * u k
        ≤ 16 * (C ^ 2 * ((k : ℝ) + 1) ^ (-(1 + 2 * η))) * (A₁ * ((k : ℝ) + 1)) := h1
      _ = 16 * C ^ 2 * A₁ * (((k : ℝ) + 1) ^ (-(1 + 2 * η)) * ((k : ℝ) + 1)) := by ring
      _ = 16 * C ^ 2 * A₁ * ((k : ℝ) + 1) ^ (-(2 * η)) := by rw [hrpow]
  have hE_zero : Tendsto (fun k ↦ u (k + 1) - u k - (-4 * γ k - 4 * β k * ((s k) ^ 2)⁻¹))
      atTop (𝓝 0) := by
    have hdom : Tendsto (fun k ↦ C_E * (s k) ^ 2 + C_β * (β k) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ C_E * (s k) ^ 2) atTop (𝓝 0) := by
        simpa using (hs_zero.pow 2).const_mul C_E
      have h2 : Tendsto (fun k ↦ C_β * (β k) ^ 2) atTop (𝓝 0) := by
        simpa using hβ2_sum.tendsto_atTop_zero.const_mul C_β
      simpa using h1.add h2
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop K] with k hk
    simpa only [Real.norm_eq_abs] using hE_bound k (hs_pos k) (hs_le_r₁ k hk)
  have hu_inc : Tendsto (fun k ↦ u (k + 1) - u k) atTop (𝓝 (4 * γ_lim)) := by
    have hγ_lim : Tendsto (fun k ↦ -4 * γ k) atTop (𝓝 (4 * γ_lim)) := by
      simpa using hγ_tendsto.const_mul (-4 : ℝ)
    have hcomb := (hγ_lim.sub hβ_term_zero).add hE_zero
    simp only [sub_zero, add_zero] at hcomb
    exact hcomb.congr fun k ↦ by ring
  have hu_div : Tendsto (fun n : ℕ ↦ u n / (4 * γ_lim * (n : ℝ))) atTop (𝓝 1) := by
    have h1 := (tendsto_sum_div_of_increment_tendsto hu_inc).div_const (4 * γ_lim)
    rw [div_self (by positivity)] at h1
    exact h1.congr fun n ↦ by rw [div_div, mul_comm]
  exact ⟨hs_pos, hs_zero, isEquivalent_rpow_neg_inv_of_tendsto_pow_inv (m := 4) (by decide)
    hs_pos ((eventually_ge_atTop 1).mono fun n hn ↦ by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; positivity) hu_div⟩

/-! ### Critical Logarithmic Quintic and Quartic Regimes -/

private lemma critical_poly_log_core {m K : ℕ} (hm2 : 2 ≤ m)
    {β q d s u : ℕ → ℝ} {c C η r₁ thr U p_lo p_hi C_E C_β A_y : ℝ}
    (hc_pos : 0 < c) (hη_pos : 0 < η) (hC_nonneg : 0 ≤ C) (hr₁_pos : 0 < r₁)
    (hr₁_le_one : r₁ ≤ 1) (hthr_pos : 0 < thr)
    (hp_lo_pos : 0 < p_lo) (hp_hi_pos : 0 < p_hi)
    (hC_E_nonneg : 0 ≤ C_E) (hA_y_nonneg : 0 ≤ A_y) (hC_β_nonneg : 0 ≤ C_β)
    (hU_def : U = max ((r₁ ^ m)⁻¹) ((thr ^ m)⁻¹))
    (hCE_thr : C_E * thr ≤ (m : ℝ) * c / 2)
    (hAy_def : A_y = (m : ℝ) * C)
    (hd_def : ∀ k, d k = (A_y * (A_y + 1) ^ (m - 2) + C_β * C ^ 2) * q k)
    (hu_def : ∀ k, u k = ((s k) ^ m)⁻¹)
    (hq_def : ∀ k, q k = ((k : ℝ) + 1) ^ (-1 - η))
    (hq_pos : ∀ k, 0 < q k) (hq_le_half : ∀ k ≥ K, q k ≤ 1 / 2)
    (hprod : ∀ i n : ℕ, K ≤ i → i ≤ n →
      p_lo ≤ ∏ j ∈ Finset.Ico i n, (1 - q j) ∧
      ∏ j ∈ Finset.Ico i n, (1 - q j) ≤ 1 ∧
      ∏ j ∈ Finset.Ico i n, (1 + q j) ≤ p_hi)
    (hβ : ∀ k : ℕ, |β k| ≤ C * q k) (hβ2_le_q : ∀ k, (β k) ^ 2 ≤ C ^ 2 * q k)
    (hd_nonneg : ∀ k, 0 ≤ d k) (hd_sum : Summable d)
    (hpos_le_K : ∀ k ≤ K, 0 < s k) (huK_big : U + ∑' j, d j ≤ p_lo * u K)
    (hsucc_of_le : ∀ k, 0 < s k → s k ≤ r₁ → 0 < s (k + 1))
    (hE_bound : ∀ k, 0 < s k → s k ≤ r₁ →
      |u (k + 1) - u k - ((m : ℝ) * c / ((k : ℝ) + 1) - (m : ℝ) * β k * ((s k) ^ (m - 2))⁻¹)| ≤
        C_E * s k / ((k : ℝ) + 1) + C_β * (β k) ^ 2) :
    (∀ k, 0 < s k) ∧ Tendsto s atTop (nhds 0) ∧
      s ~[atTop] (fun k : ℕ ↦ ((m : ℝ) * c * Real.log (k : ℝ)) ^ (-(1 : ℝ) / (m : ℝ))) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hsK_pos : 0 < s K := hpos_le_K K le_rfl
  have hboot_step : ∀ k ≥ K, 0 < s k → U ≤ u k →
      0 < s (k + 1) ∧
      (1 - q k) * u k + ((m : ℝ) * c / 2) / ((k : ℝ) + 1) - d k ≤ u (k + 1) ∧
      u (k + 1) ≤ (1 + q k) * u k + (3 * (m : ℝ) * c / 2) / ((k : ℝ) + 1) + d k := by
    intro k _ hsk_pos huk_ge
    rw [hU_def] at huk_ge
    have huk_inv : ((s k) ^ m)⁻¹ = u k := (hu_def k).symm
    have hsk_le : s k ≤ r₁ := le_of_pow_le_pow hm1 hr₁_pos.le
      (pow_le_of_inv_pow_ge hr₁_pos (by rw [huk_inv]; exact (le_max_left _ _).trans huk_ge))
    have hsk_thr : s k ≤ thr := le_of_pow_le_pow hm1 hthr_pos.le
      (pow_le_of_inv_pow_ge hthr_pos (by rw [huk_inv]; exact (le_max_right _ _).trans huk_ge))
    have hCE_div : C_E * s k / ((k : ℝ) + 1) ≤ ((m : ℝ) * c / 2) / ((k : ℝ) + 1) :=
      div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hsk_thr hC_E_nonneg).trans hCE_thr) (by positivity)
    have hsucc_pos : 0 < s (k + 1) := hsucc_of_le k hsk_pos hsk_le
    have hyoung : (m : ℝ) * |β k| * ((s k) ^ (m - 2))⁻¹ ≤
        q k * u k + (A_y * (A_y + 1) ^ (m - 2)) * q k := by
      set t : ℝ := (s k)⁻¹
      have ht_pos : 0 < t := inv_pos.mpr hsk_pos
      have hpoly : A_y * t ^ (m - 2) ≤ t ^ m + A_y * (A_y + 1) ^ (m - 2) := by
        by_cases ht : t ≤ A_y + 1
        · have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_pos.le ht (m - 2)) hA_y_nonneg
          linarith [pow_nonneg ht_pos.le m]
        · push Not at ht
          have h1 : A_y * t ^ (m - 2) ≤ t ^ (m - 1) := by
            calc A_y * t ^ (m - 2) ≤ t * t ^ (m - 2) :=
                  mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ht_pos.le _)
              _ = t ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
          have h2 : t ^ (m - 1) ≤ t ^ m := pow_le_pow_right₀ (by linarith) (Nat.sub_le m 1)
          have h3 : 0 ≤ A_y * (A_y + 1) ^ (m - 2) := by positivity
          linarith
      have hinv1 : ((s k) ^ (m - 2))⁻¹ = t ^ (m - 2) := by dsimp only [t]; rw [inv_pow]
      have hinv2 : u k = t ^ m := by rw [hu_def]; dsimp only [t]; rw [inv_pow]
      calc (m : ℝ) * |β k| * ((s k) ^ (m - 2))⁻¹
          ≤ (m : ℝ) * (C * q k) * t ^ (m - 2) := by rw [hinv1]; gcongr; exact hβ k
        _ = q k * (A_y * t ^ (m - 2)) := by rw [hAy_def]; ring
        _ ≤ q k * (t ^ m + A_y * (A_y + 1) ^ (m - 2)) :=
            mul_le_mul_of_nonneg_left hpoly (hq_pos k).le
        _ = q k * u k + (A_y * (A_y + 1) ^ (m - 2)) * q k := by rw [hinv2]; ring
    have hE := abs_le.mp (hE_bound k hsk_pos hsk_le)
    have hβ_abs : |(m : ℝ) * β k * ((s k) ^ (m - 2))⁻¹| =
        (m : ℝ) * |β k| * ((s k) ^ (m - 2))⁻¹ := by
      rw [abs_mul, abs_mul, abs_of_pos hm_pos, abs_of_pos (inv_pos.mpr (pow_pos hsk_pos _))]
    have hβ_pm := abs_le.mp (hβ_abs.le.trans hyoung)
    have hCβ_le : C_β * (β k) ^ 2 ≤ C_β * C ^ 2 * q k := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hβ2_le_q k) hC_β_nonneg
    have hd_eq : (A_y * (A_y + 1) ^ (m - 2)) * q k + C_β * C ^ 2 * q k = d k := by
      rw [hd_def]; ring
    refine ⟨hsucc_pos, ?_, ?_⟩
    · have hE1 := sub_le_iff_le_add.mp (le_sub_iff_add_le'.mp hE.1)
      have h1 : -(q k * u k + A_y * (A_y + 1) ^ (m - 2) * q k) ≤
          -((m : ℝ) * β k * ((s k) ^ (m - 2))⁻¹) := neg_le_neg hβ_pm.2
      have h2 : -(((m : ℝ) * c / 2) / ((k : ℝ) + 1) + C_β * C ^ 2 * q k) ≤
          -(C_E * s k / ((k : ℝ) + 1) + C_β * (β k) ^ 2) := neg_le_neg (add_le_add hCE_div hCβ_le)
      have hstep : u k + ((m : ℝ) * c / ((k : ℝ) + 1) +
            -(q k * u k + A_y * (A_y + 1) ^ (m - 2) * q k)) +
          -(((m : ℝ) * c / 2) / ((k : ℝ) + 1) + C_β * C ^ 2 * q k) ≤
          u k + ((m : ℝ) * c / ((k : ℝ) + 1) + -((m : ℝ) * β k * ((s k) ^ (m - 2))⁻¹)) +
          -(C_E * s k / ((k : ℝ) + 1) + C_β * (β k) ^ 2) :=
        add_le_add (add_le_add (le_refl _) (add_le_add (le_refl _) h1)) h2
      calc (1 - q k) * u k + ((m : ℝ) * c / 2) / ((k : ℝ) + 1) - d k
          = u k + ((m : ℝ) * c / ((k : ℝ) + 1) + -(q k * u k + A_y * (A_y + 1) ^ (m - 2) * q k)) +
              -(((m : ℝ) * c / 2) / ((k : ℝ) + 1) + C_β * C ^ 2 * q k) := by
            rw [← hd_eq]; ring
        _ ≤ u k + ((m : ℝ) * c / ((k : ℝ) + 1) + -((m : ℝ) * β k * ((s k) ^ (m - 2))⁻¹)) +
              -(C_E * s k / ((k : ℝ) + 1) + C_β * (β k) ^ 2) := hstep
        _ ≤ u (k + 1) := by linarith only [hE1]
    · have hE2 := sub_le_iff_le_add.mp (sub_le_iff_le_add.mp hE.2)
      have h1 : -((m : ℝ) * β k * ((s k) ^ (m - 2))⁻¹) ≤
          q k * u k + A_y * (A_y + 1) ^ (m - 2) * q k := neg_le.mp hβ_pm.1
      have h2 : C_E * s k / ((k : ℝ) + 1) + C_β * (β k) ^ 2 ≤
          ((m : ℝ) * c / 2) / ((k : ℝ) + 1) + C_β * C ^ 2 * q k := add_le_add hCE_div hCβ_le
      have hstep : (C_E * s k / ((k : ℝ) + 1) + C_β * (β k) ^ 2) +
            (u k + ((m : ℝ) * c / ((k : ℝ) + 1) + -((m : ℝ) * β k * ((s k) ^ (m - 2))⁻¹))) ≤
          (((m : ℝ) * c / 2) / ((k : ℝ) + 1) + C_β * C ^ 2 * q k) +
            (u k + ((m : ℝ) * c / ((k : ℝ) + 1) +
              (q k * u k + A_y * (A_y + 1) ^ (m - 2) * q k))) :=
        add_le_add h2 (add_le_add (le_refl _) (add_le_add (le_refl _) h1))
      calc u (k + 1)
          ≤ (C_E * s k / ((k : ℝ) + 1) + C_β * (β k) ^ 2) +
              (u k + ((m : ℝ) * c / ((k : ℝ) + 1) + -((m : ℝ) * β k * ((s k) ^ (m - 2))⁻¹))) := by
            linarith only [hE2]
        _ ≤ (((m : ℝ) * c / 2) / ((k : ℝ) + 1) + C_β * C ^ 2 * q k) +
              (u k + ((m : ℝ) * c / ((k : ℝ) + 1) +
                (q k * u k + A_y * (A_y + 1) ^ (m - 2) * q k))) := hstep
        _ = (1 + q k) * u k + (3 * (m : ℝ) * c / 2) / ((k : ℝ) + 1) + d k := by
            rw [← hd_eq]; ring
  have huK_nonneg : 0 ≤ u K := by rw [hu_def]; exact (inv_pos.mpr (pow_pos hsK_pos m)).le
  obtain ⟨hpos_ge_K, hu_ge_U, hlow, hhigh⟩ := linear_mult_bootstrap (K := K) (s := s) (u := u)
    (w := q) (b := fun j ↦ ((m : ℝ) * c / 2) / ((j : ℝ) + 1))
    (B := fun j ↦ (3 * (m : ℝ) * c / 2) / ((j : ℝ) + 1)) (d := d)
    (U := U) (p_lo := p_lo) (p_hi := p_hi)
    (fun k ↦ (hq_pos k).le) hq_le_half hprod hp_lo_pos
    (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity)
    hd_nonneg hd_sum hsK_pos huK_nonneg huK_big hboot_step
  have hs_pos : ∀ k, 0 < s k := fun k ↦ by
    by_cases hk : k ≤ K
    · exact hpos_le_K k hk
    · exact hpos_ge_K k (Nat.le_of_not_ge hk)
  have hs_le_r₁ : ∀ k ≥ K, s k ≤ r₁ := fun k hk ↦ by
    have hge : (r₁ ^ m)⁻¹ ≤ ((s k) ^ m)⁻¹ := by
      rw [← hu_def]; exact (le_max_left _ _).trans (by rw [← hU_def]; exact hu_ge_U k hk)
    exact le_of_pow_le_pow hm1 hr₁_pos.le (pow_le_of_inv_pow_ge hr₁_pos hge)
  have hlow' : ∀ n ≥ K, p_lo * ((s K) ^ m)⁻¹ +
      p_lo * ∑ j ∈ Finset.Ico K n, (((m : ℝ) * c / 2) / ((j : ℝ) + 1)) - ∑' j, d j ≤
        ((s n) ^ m)⁻¹ := by simpa only [hu_def] using hlow
  have hhigh' : ∀ n ≥ K, ((s n) ^ m)⁻¹ ≤ p_hi * ((s K) ^ m)⁻¹ +
      p_hi * ∑ j ∈ Finset.Ico K n, ((3 * (m : ℝ) * c / 2) / ((j : ℝ) + 1) + d j) := by
    simpa only [hu_def] using hhigh
  obtain ⟨hs_zero, A₁, hA₁_pos, hu_log⟩ := log_regime_bounds_of_bootstrap (m := m) (K := K)
    (s := s) (d := d) (c_lo := (m : ℝ) * c / 2) (c_hi := 3 * (m : ℝ) * c / 2)
    (by positivity) (by positivity) hp_lo_pos hp_hi_pos hs_pos hd_nonneg hd_sum hlow' hhigh'
  refine ⟨hs_pos, hs_zero,
    isEquivalent_log_rpow_of_weighted_increment hm1 (by positivity) hs_pos ?_⟩
  refine ⟨fun k ↦ (m : ℝ) * C * A₁ * (Real.log (k : ℝ) * ((k : ℝ) + 1) ^ (-η)) +
      C_E * s k + C_β * C ^ 2 * ((k : ℝ) + 1) ^ (-(1 + 2 * η)), ?_, ?_⟩
  · have h1 : Tendsto (fun k : ℕ ↦ (m : ℝ) * C * A₁ *
        (Real.log (k : ℝ) * ((k : ℝ) + 1) ^ (-η))) atTop (𝓝 0) := by
      simpa using (tendsto_log_mul_add_one_rpow_neg_zero hη_pos).const_mul ((m : ℝ) * C * A₁)
    have h2 : Tendsto (fun k : ℕ ↦ C_E * s k) atTop (𝓝 0) := by
      simpa using hs_zero.const_mul C_E
    have h3 : Tendsto (fun k : ℕ ↦ C_β * C ^ 2 * ((k : ℝ) + 1) ^ (-(1 + 2 * η))) atTop (𝓝 0) := by
      simpa using (tendsto_nat_add_one_rpow_neg_zero (p := 1 + 2 * η) (by linarith)).const_mul
        (C_β * C ^ 2)
    simpa using (h1.add h2).add h3
  · filter_upwards [eventually_ge_atTop K, hu_log] with k hk huk_log
    have hsk_le : s k ≤ r₁ := hs_le_r₁ k hk
    have hinv_le_u : ((s k) ^ (m - 2))⁻¹ ≤ ((s k) ^ m)⁻¹ :=
      inv_anti₀ (pow_pos (hs_pos k) m)
        (pow_le_pow_of_le_one (hs_pos k).le (hsk_le.trans hr₁_le_one) (Nat.sub_le m 2))
    have hq_split : q k = ((k : ℝ) + 1) ^ (-η) * ((1 : ℝ) / ((k : ℝ) + 1)) := by
      rw [hq_def, show (-1 - η : ℝ) = -η + (-1) by ring,
        Real.rpow_add (by positivity : (0 : ℝ) < (k : ℝ) + 1), Real.rpow_neg_one, one_div]
    have hβ_term : |(m : ℝ) * β k * ((s k) ^ (m - 2))⁻¹| ≤
        (m : ℝ) * C * A₁ * (Real.log (k : ℝ) * ((k : ℝ) + 1) ^ (-η)) *
          ((1 : ℝ) / ((k : ℝ) + 1)) := by
      rw [abs_mul, abs_mul, abs_of_pos hm_pos, abs_of_pos (inv_pos.mpr (pow_pos (hs_pos k) _))]
      calc (m : ℝ) * |β k| * ((s k) ^ (m - 2))⁻¹
          ≤ (m : ℝ) * (C * q k) * (A₁ * Real.log (k : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hβ k) hm_pos.le) (hinv_le_u.trans huk_log)
              (inv_pos.mpr (pow_pos (hs_pos k) _)).le (mul_nonneg hm_pos.le
                (mul_nonneg hC_nonneg (hq_pos k).le))
        _ = (m : ℝ) * C * A₁ * (Real.log (k : ℝ) * ((k : ℝ) + 1) ^ (-η)) *
              ((1 : ℝ) / ((k : ℝ) + 1)) := by rw [hq_split]; ring
    have hβ2_term : C_β * (β k) ^ 2 ≤
        C_β * C ^ 2 * ((k : ℝ) + 1) ^ (-(1 + 2 * η)) * ((1 : ℝ) / ((k : ℝ) + 1)) := by
      have h1 : (β k) ^ 2 ≤ C ^ 2 * (q k) ^ 2 := by
        rw [← mul_pow, ← sq_abs (β k)]; exact pow_le_pow_left₀ (abs_nonneg _) (hβ k) 2
      have hq2 : (q k) ^ 2 = ((k : ℝ) + 1) ^ (-(1 + 2 * η)) * ((1 : ℝ) / ((k : ℝ) + 1)) := by
        rw [hq_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1),
          show (-1 - η) * (2 : ℕ) = -(1 + 2 * η) + (-1) by push_cast; ring,
          Real.rpow_add (by positivity : (0 : ℝ) < (k : ℝ) + 1), Real.rpow_neg_one, one_div]
      calc C_β * (β k) ^ 2 ≤ C_β * (C ^ 2 * (q k) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 hC_β_nonneg
        _ = C_β * C ^ 2 * ((k : ℝ) + 1) ^ (-(1 + 2 * η)) * ((1 : ℝ) / ((k : ℝ) + 1)) := by
            rw [hq2]; ring
    have hE := hE_bound k (hs_pos k) hsk_le
    rw [hu_def, hu_def] at hE
    have htri : |((s (k + 1)) ^ m)⁻¹ - ((s k) ^ m)⁻¹ - (m : ℝ) * c * ((1 : ℝ) / ((k : ℝ) + 1))| ≤
        |((s (k + 1)) ^ m)⁻¹ - ((s k) ^ m)⁻¹ - ((m : ℝ) * c / ((k : ℝ) + 1) -
          (m : ℝ) * β k * ((s k) ^ (m - 2))⁻¹)| +
        |(m : ℝ) * β k * ((s k) ^ (m - 2))⁻¹| := by
      rw [show ((s (k + 1)) ^ m)⁻¹ - ((s k) ^ m)⁻¹ - (m : ℝ) * c * ((1 : ℝ) / ((k : ℝ) + 1)) =
          (((s (k + 1)) ^ m)⁻¹ - ((s k) ^ m)⁻¹ - ((m : ℝ) * c / ((k : ℝ) + 1) -
            (m : ℝ) * β k * ((s k) ^ (m - 2))⁻¹)) -
          (m : ℝ) * β k * ((s k) ^ (m - 2))⁻¹ by ring]
      exact abs_sub _ _
    have hCE_eq : C_E * s k / ((k : ℝ) + 1) = (C_E * s k) * ((1 : ℝ) / ((k : ℝ) + 1)) := by ring
    calc |((s (k + 1)) ^ m)⁻¹ - ((s k) ^ m)⁻¹ - (m : ℝ) * c * ((1 : ℝ) / ((k : ℝ) + 1))|
        ≤ |((s (k + 1)) ^ m)⁻¹ - ((s k) ^ m)⁻¹ - ((m : ℝ) * c / ((k : ℝ) + 1) -
            (m : ℝ) * β k * ((s k) ^ (m - 2))⁻¹)| +
          |(m : ℝ) * β k * ((s k) ^ (m - 2))⁻¹| := htri
      _ ≤ (C_E * s k / ((k : ℝ) + 1) + C_β * (β k) ^ 2) +
            (m : ℝ) * C * A₁ * (Real.log (k : ℝ) * ((k : ℝ) + 1) ^ (-η)) *
              ((1 : ℝ) / ((k : ℝ) + 1)) := add_le_add hE hβ_term
      _ ≤ ((C_E * s k) * ((1 : ℝ) / ((k : ℝ) + 1)) +
            C_β * C ^ 2 * ((k : ℝ) + 1) ^ (-(1 + 2 * η)) * ((1 : ℝ) / ((k : ℝ) + 1))) +
            (m : ℝ) * C * A₁ * (Real.log (k : ℝ) * ((k : ℝ) + 1) ^ (-η)) *
              ((1 : ℝ) / ((k : ℝ) + 1)) := by rw [← hCE_eq]; gcongr
      _ = ((m : ℝ) * C * A₁ * (Real.log (k : ℝ) * ((k : ℝ) + 1) ^ (-η)) +
            C_E * s k + C_β * C ^ 2 * ((k : ℝ) + 1) ^ (-(1 + 2 * η))) *
            ((1 : ℝ) / ((k : ℝ) + 1)) := by ring

private lemma critical_poly_log {m : ℕ} (_hm3 : 3 ≤ m) (hm4 : m ≤ 4)
    {β : ℕ → ℝ} {R : ℕ → ℝ → ℝ} {c C η r : ℝ}
    (hc_pos : 0 < c) (hη_pos : 0 < η)
    (hβ : ∀ k : ℕ, |β k| ≤ C * ((k : ℝ) + 1) ^ (-1 - η))
    (hr_pos : 0 < r)
    (hR : ∀ k : ℕ, ∀ s : ℝ, 0 < s → s ≤ min r 1 →
      |R k s| ≤ (C / ((k : ℝ) + 1)) * |s| ^ (m + 2)) :
    ∃ δ > 0, ∀ s₀ : ℝ, 0 < s₀ → s₀ < δ →
      let s := parabolicRecurrence
        (fun k x ↦ x + β k * x ^ 3 - (c / ((k : ℝ) + 1)) * x ^ (m + 1) + R k x) s₀
      (∀ k, 0 < s k) ∧ Tendsto s atTop (nhds 0) ∧
        s ~[atTop] (fun k : ℕ ↦ ((m : ℝ) * c * Real.log (k : ℝ)) ^ (-(1 : ℝ) / (m : ℝ))) := by
  have hm3 : 3 ≤ m := _hm3
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hC_nonneg : 0 ≤ C := by
    have h0 := hβ 0; simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at h0
    exact (abs_nonneg _).trans h0
  set q : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ (-1 - η)
  have hq_pos : ∀ k, 0 < q k := fun k ↦ Real.rpow_pos_of_pos (by positivity) _
  have hq_le_one : ∀ k, q k ≤ 1 := fun k ↦
    (Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (by linarith)).trans_eq (Real.one_rpow _)
  have hq_sum : Summable q := (summable_nat_add_one_rpow_neg (p := 1 + η) (by linarith)).congr
    fun k ↦ by dsimp only [q]; congr 1; ring
  have hβ_le_C : ∀ k, |β k| ≤ C := fun k ↦
    (hβ k).trans (mul_le_of_le_one_right hC_nonneg (hq_le_one k))
  have hβ2_le_q : ∀ k, (β k) ^ 2 ≤ C ^ 2 * q k := fun k ↦ by
    have h1 : (β k) ^ 2 ≤ (C * q k) ^ 2 := by
      rw [← sq_abs (β k)]; exact pow_le_pow_left₀ (abs_nonneg _) (hβ k) 2
    rw [mul_pow] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (by nlinarith [hq_pos k, hq_le_one k]) (sq_nonneg C))
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hq_sum.tendsto_atTop_zero (1 / 2) (by norm_num)
  have hq_le_half : ∀ k ≥ K, q k ≤ 1 / 2 := fun k hk ↦ by
    have h1 := hK k hk; rw [Real.dist_eq, sub_zero, abs_of_pos (hq_pos k)] at h1; exact h1.le
  set r₁ : ℝ := min (min r 1) (1 / (2 * (C + c + C) + 2))
  have hr₁_pos : 0 < r₁ := lt_min (lt_min hr_pos one_pos) (by positivity)
  have hr₁_le_min : r₁ ≤ min r 1 := min_le_left _ _
  have hr₁_le_one : r₁ ≤ 1 := hr₁_le_min.trans (min_le_right _ _)
  have hz_small : ∀ k x, 0 < x → x ≤ r₁ →
      |β k * x ^ 2 - (c / ((k : ℝ) + 1)) * x ^ m + R k x / x| ≤ 1 / 2 := fun k x hx hx_le ↦ by
    have hk1_ge : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hg : |-(c / ((k : ℝ) + 1))| ≤ c := by
      rw [abs_neg, abs_of_pos (div_pos hc_pos (by positivity))]; exact div_le_self hc_pos.le hk1_ge
    have hR0 : |R k x| ≤ C * x ^ (m + 2) := by
      have h0 := hR k x hx (hx_le.trans hr₁_le_min); rw [abs_of_pos hx] at h0
      exact h0.trans (mul_le_mul_of_nonneg_right (div_le_self hC_nonneg hk1_ge) (by positivity))
    simpa only [neg_mul, ← sub_eq_add_neg] using poly_z_bound hm3 hC_nonneg hc_pos.le hC_nonneg
      hr₁_le_one (min_le_right _ _) hx hx_le (hβ_le_C k) hg hR0
  obtain ⟨C_m, hC_m_nonneg, hC_m⟩ := abs_one_add_inv_pow_sub_le hm1
  set C_E : ℝ := (m : ℝ) * C + 3 * C_m * (c ^ 2 + C ^ 2)
  set C_β : ℝ := 3 * C_m
  set A_y : ℝ := (m : ℝ) * C
  have hC_E_nonneg : 0 ≤ C_E := by positivity
  have hA_y_nonneg : 0 ≤ A_y := by positivity
  set D_c : ℝ := A_y * (A_y + 1) ^ (m - 2) + C_β * C ^ 2
  set d : ℕ → ℝ := fun k ↦ D_c * q k
  have hd_nonneg : ∀ k, 0 ≤ d k := fun k ↦ mul_nonneg (by positivity) (hq_pos k).le
  have hd_sum : Summable d := hq_sum.mul_left D_c
  set thr : ℝ := (m : ℝ) * c / (2 * (C_E + 1))
  have hthr_pos : 0 < thr := by positivity
  set U : ℝ := max ((r₁ ^ m)⁻¹) ((thr ^ m)⁻¹)
  have hU_pos : 0 < U := lt_of_lt_of_le (inv_pos.mpr (pow_pos hr₁_pos m)) (le_max_left _ _)
  obtain ⟨p_lo, p_hi, hp_lo_pos, hp_lo_le, hprod⟩ :=
    exists_prod_bounds_of_summable (fun k ↦ (hq_pos k).le) hq_sum hq_le_half
  have hp_hi_pos : 0 < p_hi := lt_of_lt_of_le hp_lo_pos hp_lo_le
  set step : ℕ → ℝ → ℝ := fun k x ↦ x + β k * x ^ 3 - (c / ((k : ℝ) + 1)) * x ^ (m + 1) + R k x
  have hstep_factor : ∀ k x, 0 < x →
      step k x = x * (1 + (β k * x ^ 2 - (c / ((k : ℝ) + 1)) * x ^ m + R k x / x)) := by
    intro k x hx; dsimp only [step]; rw [pow_succ']; field_simp [hx.ne']; ring
  have hinit : ∀ k < K, ∀ x, 0 < x → x ≤ r₁ → x / 2 ≤ step k x ∧ step k x ≤ 2 * x := by
    intro k _ x hx_pos hx_le; rw [hstep_factor k x hx_pos]
    have hz := abs_le.mp (hz_small k x hx_pos hx_le); exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := finite_prefix_control (step := step) (K := K) (m := m) hm1 hr₁_pos
    (div_pos (add_pos_of_pos_of_nonneg hU_pos (tsum_nonneg hd_nonneg)) hp_lo_pos) hinit
  refine ⟨δ, hδ_pos, fun s₀ hs₀_pos hs₀_lt ↦ ?_⟩
  obtain ⟨hpos_le_K, huK_ge⟩ := hδ s₀ hs₀_pos hs₀_lt
  have hCE_thr : C_E * thr ≤ (m : ℝ) * c / 2 := by
    dsimp only [thr]; rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (C_E + 1))]
    nlinarith
  have hsucc_of_le : ∀ k, 0 < parabolicRecurrence step s₀ k →
      parabolicRecurrence step s₀ k ≤ r₁ → 0 < parabolicRecurrence step s₀ (k + 1) := by
    intro k hsk_pos hsk_le
    change 0 < step k (parabolicRecurrence step s₀ k)
    rw [hstep_factor k _ hsk_pos]
    have hz := (abs_le.mp (hz_small k _ hsk_pos hsk_le)).1; nlinarith
  have hE_bound : ∀ k, 0 < parabolicRecurrence step s₀ k →
      parabolicRecurrence step s₀ k ≤ r₁ →
      |((parabolicRecurrence step s₀ (k + 1)) ^ m)⁻¹ -
          ((parabolicRecurrence step s₀ k) ^ m)⁻¹ -
          ((m : ℝ) * c / ((k : ℝ) + 1) -
            (m : ℝ) * β k * ((parabolicRecurrence step s₀ k) ^ (m - 2))⁻¹)| ≤
        C_E * parabolicRecurrence step s₀ k / ((k : ℝ) + 1) + C_β * (β k) ^ 2 := by
    intro k hsk_pos hsk_le
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hg : |-(c / ((k : ℝ) + 1))| ≤ c / ((k : ℝ) + 1) := by
      rw [abs_neg, abs_of_pos (div_pos hc_pos hk1_pos)]
    have hR0 : |R k (parabolicRecurrence step s₀ k)| ≤
        (C / ((k : ℝ) + 1)) * (parabolicRecurrence step s₀ k) ^ (m + 1 + 1) := by
      simpa only [abs_of_pos hsk_pos, show m + 1 + 1 = m + 2 by ring] using
        hR k _ hsk_pos (hsk_le.trans hr₁_le_min)
    have hstep_eq : parabolicRecurrence step s₀ (k + 1) =
        parabolicRecurrence step s₀ k + β k * (parabolicRecurrence step s₀ k) ^ 3 +
          -(c / ((k : ℝ) + 1)) * (parabolicRecurrence step s₀ k) ^ (m + 1) +
          R k (parabolicRecurrence step s₀ k) := by
      change step k (parabolicRecurrence step s₀ k) = _; dsimp only [step]; ring
    have hz0 : |β k * (parabolicRecurrence step s₀ k) ^ 2 +
        -(c / ((k : ℝ) + 1)) * (parabolicRecurrence step s₀ k) ^ m +
        R k (parabolicRecurrence step s₀ k) / parabolicRecurrence step s₀ k| ≤ 1 / 2 := by
      simpa only [neg_mul, ← sub_eq_add_neg] using hz_small k _ hsk_pos hsk_le
    have hpe := poly_step_error (m := m) (p := 1) hm4 le_rfl (by omega)
      hC_m_nonneg hC_m hsk_pos (hsk_le.trans hr₁_le_one) hg hR0 hstep_eq hz0
    have h1 : -((m : ℝ) * -(c / ((k : ℝ) + 1))) = (m : ℝ) * c / ((k : ℝ) + 1) := by ring
    have hC_div : ((m : ℝ) * (C / ((k : ℝ) + 1)) +
        3 * C_m * ((c / ((k : ℝ) + 1)) ^ 2 + (C / ((k : ℝ) + 1)) ^ 2)) *
        parabolicRecurrence step s₀ k ≤
        C_E * parabolicRecurrence step s₀ k / ((k : ℝ) + 1) := by
      have hk1_ge : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hinv2 : (c / ((k : ℝ) + 1)) ^ 2 ≤ c ^ 2 / ((k : ℝ) + 1) := by
        rw [div_pow, div_le_div_iff₀ (pow_pos hk1_pos 2) hk1_pos]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg c)
      have hinv2C : (C / ((k : ℝ) + 1)) ^ 2 ≤ C ^ 2 / ((k : ℝ) + 1) := by
        rw [div_pow, div_le_div_iff₀ (pow_pos hk1_pos 2) hk1_pos]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg C)
      have hcoef : (m : ℝ) * (C / ((k : ℝ) + 1)) +
          3 * C_m * ((c / ((k : ℝ) + 1)) ^ 2 + (C / ((k : ℝ) + 1)) ^ 2) ≤
          C_E / ((k : ℝ) + 1) := by
        have hsum2 := mul_le_mul_of_nonneg_left (add_le_add hinv2 hinv2C)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hC_m_nonneg)
        have hadd := add_le_add (le_refl ((m : ℝ) * (C / ((k : ℝ) + 1)))) hsum2
        have heq : (m : ℝ) * (C / ((k : ℝ) + 1)) +
            3 * C_m * (c ^ 2 / ((k : ℝ) + 1) + C ^ 2 / ((k : ℝ) + 1)) =
            C_E / ((k : ℝ) + 1) := by dsimp only [C_E]; ring
        exact hadd.trans_eq heq
      calc _ ≤ (C_E / ((k : ℝ) + 1)) * parabolicRecurrence step s₀ k :=
            mul_le_mul_of_nonneg_right hcoef hsk_pos.le
        _ = C_E * parabolicRecurrence step s₀ k / ((k : ℝ) + 1) := by ring
    rw [h1, pow_one] at hpe
    exact hpe.trans (add_le_add hC_div (by dsimp only [C_β]; rfl))
  have huK_big : U + ∑' j, d j ≤ p_lo * ((parabolicRecurrence step s₀ K) ^ m)⁻¹ := by
    have := (div_le_iff₀ hp_lo_pos).mp huK_ge; simpa only [mul_comm] using this
  exact critical_poly_log_core (by omega : 2 ≤ m) (s := parabolicRecurrence step s₀)
    (u := fun k ↦ ((parabolicRecurrence step s₀ k) ^ m)⁻¹)
    hc_pos hη_pos hC_nonneg hr₁_pos hr₁_le_one hthr_pos hp_lo_pos hp_hi_pos
    hC_E_nonneg hA_y_nonneg (by positivity : 0 ≤ C_β) rfl hCE_thr rfl (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) hq_pos hq_le_half hprod hβ hβ2_le_q hd_nonneg hd_sum
    hpos_le_K huK_big hsucc_of_le hE_bound

/-- Critical quintic logarithmic law: for
`s (k + 1) = s k + β k * (s k) ^ 3 - (c / (k + 1)) * (s k) ^ 5 + R k (s k)` with `c > 0`,
`|β k| ≤ C * (k + 1) ^ (-1 - η)` (`η > 0`), and `|R k s| ≤ (C / (k + 1)) * |s| ^ 7` on `(0, r]`,
every sufficiently small positive initial value `s₀` generates a positive orbit converging to `0`
with `s k ~ (4 * c * Real.log k) ^ (-1 / 4)`. -/
theorem critical_quintic_log {β : ℕ → ℝ} {R : ℕ → ℝ → ℝ} {c C η r : ℝ}
    (hc_pos : 0 < c)
    (hη_pos : 0 < η)
    (hβ : ∀ k : ℕ, |β k| ≤ C * ((k : ℝ) + 1) ^ (-1 - η))
    (hr_pos : 0 < r)
    (hR : ∀ k : ℕ, ∀ s : ℝ, 0 < s → s ≤ r → |R k s| ≤ (C / ((k : ℝ) + 1)) * |s| ^ 7) :
    ∃ δ > 0, ∀ s₀ : ℝ, 0 < s₀ → s₀ < δ →
      let s := parabolicRecurrence
        (fun k x ↦ x + β k * x ^ 3 - (c / ((k : ℝ) + 1)) * x ^ 5 + R k x) s₀
      (∀ k, 0 < s k) ∧ Filter.Tendsto s Filter.atTop (nhds 0) ∧
        s ~[Filter.atTop] (fun k : ℕ ↦ (4 * c * Real.log (k : ℝ)) ^ (-(1 : ℝ) / 4)) := by
  have hC_nonneg : 0 ≤ C := by
    have h0 := hβ 0; simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at h0
    exact (abs_nonneg _).trans h0
  have hR6 : ∀ k : ℕ, ∀ s : ℝ, 0 < s → s ≤ min r 1 →
      |R k s| ≤ (C / ((k : ℝ) + 1)) * |s| ^ (4 + 2) := fun k s hs hsr ↦
    (hR k s hs (hsr.trans (min_le_left _ _))).trans <|
      mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (abs_nonneg s)
          (by rw [abs_of_pos hs]; exact hsr.trans (min_le_right _ _)) (by decide)) (by positivity)
  simpa only [Nat.cast_ofNat] using
    critical_poly_log (m := 4) (by decide) (by decide) hc_pos hη_pos hβ hr_pos hR6

/-- Critical quartic logarithmic law: for
`s (k + 1) = s k + β k * (s k) ^ 3 - (c / (k + 1)) * (s k) ^ 4 + R k (s k)` with `c > 0`,
`|β k| ≤ C * (k + 1) ^ (-1 - η)` (`η > 0`), and `|R k s| ≤ (C / (k + 1)) * |s| ^ 5` on `(0, r]`,
every sufficiently small positive initial value `s₀` generates a positive orbit converging to `0`
with `s k ~ (3 * c * Real.log k) ^ (-1 / 3)`. -/
theorem critical_quartic_log {β : ℕ → ℝ} {R : ℕ → ℝ → ℝ} {c C η r : ℝ}
    (hc_pos : 0 < c)
    (hη_pos : 0 < η)
    (hβ : ∀ k : ℕ, |β k| ≤ C * ((k : ℝ) + 1) ^ (-1 - η))
    (hr_pos : 0 < r)
    (hR : ∀ k : ℕ, ∀ s : ℝ, 0 < s → s ≤ r → |R k s| ≤ (C / ((k : ℝ) + 1)) * |s| ^ 5) :
    ∃ δ > 0, ∀ s₀ : ℝ, 0 < s₀ → s₀ < δ →
      let s := parabolicRecurrence
        (fun k x ↦ x + β k * x ^ 3 - (c / ((k : ℝ) + 1)) * x ^ 4 + R k x) s₀
      (∀ k, 0 < s k) ∧ Filter.Tendsto s Filter.atTop (nhds 0) ∧
        s ~[Filter.atTop] (fun k : ℕ ↦ (3 * c * Real.log (k : ℝ)) ^ (-(1 : ℝ) / 3)) := by
  have hR5 : ∀ k : ℕ, ∀ s : ℝ, 0 < s → s ≤ min r 1 →
      |R k s| ≤ (C / ((k : ℝ) + 1)) * |s| ^ (3 + 2) := fun k s hs hsr ↦
    hR k s hs (hsr.trans (min_le_left _ _))
  simpa only [Nat.cast_ofNat] using
    critical_poly_log (m := 3) (by decide) (by decide) hc_pos hη_pos hβ hr_pos hR5

/-! ### Synthetic Critical Model Recurrences -/

private lemma synthetic_critical_half_rate {m : ℕ} (hm : 1 ≤ m) :
    let s := parabolicRecurrence (fun k x ↦ x - ((k : ℝ) + 1)⁻¹ * x ^ (m + 1)) (1 / 2)
    (∀ k, 0 < s k ∧ s k ≤ 1 / 2) ∧
    Tendsto s atTop (nhds 0) ∧
    s ~[atTop] (fun k : ℕ ↦ ((m : ℝ) * Real.log (k : ℝ)) ^ (-(1 : ℝ) / (m : ℝ))) ∧
    Tendsto (fun k : ℕ ↦ s k * ((m : ℝ) * Real.log (k : ℝ)) ^ ((1 : ℝ) / (m : ℝ)))
      atTop (nhds 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set step : ℕ → ℝ → ℝ := fun k x ↦ x - ((k : ℝ) + 1)⁻¹ * x ^ (m + 1)
  set s : ℕ → ℝ := parabolicRecurrence step (1 / 2)
  have hfac : ∀ k x, step k x = x * (1 - ((k : ℝ) + 1)⁻¹ * x ^ m) := fun k x ↦ by
    dsimp only [step]; rw [pow_succ']; ring
  have hstep_bd : ∀ k : ℕ, ∀ x : ℝ, 0 < x → x ≤ 1 / 2 →
      0 < ((k : ℝ) + 1)⁻¹ * x ^ m ∧ ((k : ℝ) + 1)⁻¹ * x ^ m ≤ 1 / 2 := fun k x hx hx2 ↦ by
    have hk1_le : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hxm_le : x ^ m ≤ 1 / 2 :=
      ((pow_le_pow_of_le_one hx.le (by linarith) hm).trans_eq (pow_one x)).trans hx2
    have hk1_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    exact ⟨mul_pos hk1_pos (pow_pos hx m), by nlinarith [pow_pos hx m]⟩
  have hs_mem : ∀ k, 0 < s k ∧ s k ≤ 1 / 2 := by
    intro k; induction k with
    | zero => exact ⟨by norm_num [s], by norm_num [s]⟩
    | succ k ih =>
      obtain ⟨hz_pos, hz_le⟩ := hstep_bd k (s k) ih.1 ih.2
      have hsucc : s (k + 1) = s k * (1 - ((k : ℝ) + 1)⁻¹ * (s k) ^ m) := hfac k (s k)
      exact ⟨by nlinarith, by nlinarith⟩
  have hs_pos : ∀ k, 0 < s k := fun k ↦ (hs_mem k).1
  have hs_anti : Antitone s := antitone_nat_of_succ_le fun k ↦ by
    obtain ⟨hz_pos, _⟩ := hstep_bd k (s k) (hs_mem k).1 (hs_mem k).2
    have hsucc : s (k + 1) = s k * (1 - ((k : ℝ) + 1)⁻¹ * (s k) ^ m) := hfac k (s k)
    nlinarith [hs_pos k]
  have hs_bdd : BddBelow (Set.range s) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (hs_pos k).le⟩
  set L := ⨅ k, s k
  have hL_lim : Tendsto s atTop (𝓝 L) := tendsto_atTop_ciInf hs_anti hs_bdd
  have hL_zero : L = 0 := by
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne (le_ciInf fun k ↦ (hs_pos k).le) (Ne.symm hne)
    have hsum_bdd : ∀ n, L ^ (m + 1) * ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / 2 := by
      intro n
      calc L ^ (m + 1) * ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1)
          = ∑ k ∈ Finset.range n, (((k : ℝ) + 1)⁻¹ * L ^ (m + 1)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by rw [one_div]; ring
        _ ≤ ∑ k ∈ Finset.range n, (s k - s (k + 1)) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hdrop : s k - s (k + 1) = ((k : ℝ) + 1)⁻¹ * (s k) ^ (m + 1) := by
              change s k - step k (s k) = _; dsimp only [step]; ring
            rw [hdrop]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hL_pos.le (ciInf_le hs_bdd k) (m + 1)) (by positivity)
        _ = s 0 - s n := Finset.sum_range_sub' s n
        _ ≤ 1 / 2 := by linarith [hs_pos n, show s 0 = 1 / 2 from rfl]
    obtain ⟨n, hn⟩ := eventually_atTop.mp
      (harmonicSum_tendsto_atTop.eventually_gt_atTop ((1 / 2) / L ^ (m + 1)))
    have hlt := (div_lt_iff₀' (pow_pos hL_pos (m + 1))).mp (hn n le_rfl)
    linarith [hsum_bdd n]
  have hs_zero : Tendsto s atTop (𝓝 0) := by rwa [hL_zero] at hL_lim
  obtain ⟨C_m, hC_m_nonneg, hC_m⟩ := abs_one_add_inv_pow_sub_le hm
  have hasymp : s ~[atTop] (fun k : ℕ ↦ ((m : ℝ) * Real.log (k : ℝ)) ^ (-(1 : ℝ) / (m : ℝ))) := by
    refine isEquivalent_log_rpow_of_weighted_increment hm hm_pos hs_pos
      ⟨fun k ↦ C_m * (s k) ^ m, ?_, Eventually.of_forall fun k ↦ ?_⟩
    · simpa [zero_pow (Nat.one_le_iff_ne_zero.mp hm)] using (hs_zero.pow m).const_mul C_m
    · set z : ℝ := -(((k : ℝ) + 1)⁻¹ * (s k) ^ m)
      obtain ⟨hz_pos, hz_le⟩ := hstep_bd k (s k) (hs_mem k).1 (hs_mem k).2
      have hz_abs : |z| ≤ 1 / 2 := by
        dsimp only [z]; rw [abs_neg, abs_of_pos hz_pos]; exact hz_le
      have hid : ((s (k + 1)) ^ m)⁻¹ - ((s k) ^ m)⁻¹ - (m : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1)) =
          ((s k) ^ m)⁻¹ * ((1 + z)⁻¹ ^ m - (1 - (m : ℝ) * z)) := by
        have hsucc : s (k + 1) = s k * (1 + z) := by
          rw [show s (k + 1) = step k (s k) from parabolicRecurrence_succ step (1 / 2) k,
            hfac k (s k)]
          dsimp only [z]; ring
        have hu : ((s (k + 1)) ^ m)⁻¹ = ((s k) ^ m)⁻¹ * (1 + z)⁻¹ ^ m := by
          rw [hsucc, mul_pow, mul_inv, inv_pow]
        have hlin : ((s k) ^ m)⁻¹ * (-(m : ℝ) * z) = (m : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1)) := by
          dsimp only [z]; rw [one_div]; field_simp [(pow_pos (hs_pos k) m).ne']
        rw [hu]; linear_combination hlin
      rw [hid, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos (hs_pos k) m))]
      have hz2 : ((s k) ^ m)⁻¹ * z ^ 2 ≤ (s k) ^ m * ((1 : ℝ) / ((k : ℝ) + 1)) := by
        have hk1 : ((k : ℝ) + 1)⁻¹ ^ 2 ≤ ((k : ℝ) + 1)⁻¹ := by
          have hle1 : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
          nlinarith [inv_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        have heq : ((s k) ^ m)⁻¹ * z ^ 2 = (s k) ^ m * ((k : ℝ) + 1)⁻¹ ^ 2 := by
          dsimp only [z]; rw [neg_sq, mul_pow]; field_simp [(pow_pos (hs_pos k) m).ne']
        rw [heq, one_div]; exact mul_le_mul_of_nonneg_left hk1 (pow_nonneg (hs_pos k).le m)
      calc ((s k) ^ m)⁻¹ * |(1 + z)⁻¹ ^ m - (1 - (m : ℝ) * z)|
          ≤ ((s k) ^ m)⁻¹ * (C_m * z ^ 2) :=
            mul_le_mul_of_nonneg_left (hC_m z hz_abs) (inv_pos.mpr (pow_pos (hs_pos k) m)).le
        _ = C_m * (((s k) ^ m)⁻¹ * z ^ 2) := by ring
        _ ≤ C_m * ((s k) ^ m * ((1 : ℝ) / ((k : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hz2 hC_m_nonneg
        _ = C_m * (s k) ^ m * ((1 : ℝ) / ((k : ℝ) + 1)) := by ring
  have hnorm : Tendsto (fun k : ℕ ↦ s k * ((m : ℝ) * Real.log (k : ℝ)) ^ ((1 : ℝ) / (m : ℝ)))
      atTop (𝓝 1) := by
    have hasymp' : s ~[atTop]
        (fun k : ℕ ↦ ((m : ℝ) * Real.log (k : ℝ)) ^ (-((1 : ℝ) / (m : ℝ)))) := by
      simpa only [neg_div] using hasymp
    exact tendsto_mul_rpow_one_of_isEquivalent_neg
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0 |>.mono
        fun _ hk ↦ mul_pos hm_pos hk) hasymp'
  exact ⟨hs_mem, hs_zero, hasymp, hnorm⟩

/-- Synthetic critical quintic recurrence `s (k + 1) = s k - (k + 1)⁻¹ * (s k) ^ 5`: establishes
both the small-initial-value consequence of `critical_quintic_log` and the explicit orbit behavior
at `s₀ = 1 / 2`, including convergence of the normalized quantity `s k * (4 * Real.log k) ^ (1 / 4)`
to `1`. -/
theorem synthetic_quintic_critical_rate :
    (∃ δ > 0, ∀ s₀ : ℝ, 0 < s₀ → s₀ < δ →
      let s := parabolicRecurrence (fun k x ↦ x - ((k : ℝ) + 1)⁻¹ * x ^ 5) s₀
      (∀ k, 0 < s k) ∧ Filter.Tendsto s Filter.atTop (nhds 0) ∧
        s ~[Filter.atTop] (fun k : ℕ ↦ (4 * Real.log (k : ℝ)) ^ (-(1 : ℝ) / 4))) ∧
    (let s := parabolicRecurrence (fun k x ↦ x - ((k : ℝ) + 1)⁻¹ * x ^ 5) (1 / 2);
      (∀ k, 0 < s k ∧ s k ≤ 1 / 2) ∧
      Filter.Tendsto s Filter.atTop (nhds 0) ∧
      s ~[Filter.atTop] (fun k : ℕ ↦ (4 * Real.log (k : ℝ)) ^ (-(1 : ℝ) / 4)) ∧
      Filter.Tendsto (fun k : ℕ ↦ s k * (4 * Real.log (k : ℝ)) ^ ((1 : ℝ) / 4))
        Filter.atTop (nhds 1)) := by
  refine ⟨?_, ?_⟩
  · have h := critical_quintic_log (β := fun _ ↦ 0) (R := fun _ _ ↦ 0) (c := 1) (C := 0) (η := 1)
      (r := 1) one_pos one_pos (fun _ ↦ by simp) one_pos (fun _ _ _ _ ↦ by simp)
    simpa only [zero_mul, add_zero, one_div, mul_one] using h
  · simpa only [Nat.cast_ofNat] using synthetic_critical_half_rate (m := 4) (by decide)

/-- Synthetic critical quartic recurrence `s (k + 1) = s k - (k + 1)⁻¹ * (s k) ^ 4`: establishes
both the small-initial-value consequence of `critical_quartic_log` and the explicit orbit behavior
at `s₀ = 1 / 2`, including convergence of the normalized quantity `s k * (3 * Real.log k) ^ (1 / 3)`
to `1`. -/
theorem synthetic_quartic_critical_rate :
    (∃ δ > 0, ∀ s₀ : ℝ, 0 < s₀ → s₀ < δ →
      let s := parabolicRecurrence (fun k x ↦ x - ((k : ℝ) + 1)⁻¹ * x ^ 4) s₀
      (∀ k, 0 < s k) ∧ Filter.Tendsto s Filter.atTop (nhds 0) ∧
        s ~[Filter.atTop] (fun k : ℕ ↦ (3 * Real.log (k : ℝ)) ^ (-(1 : ℝ) / 3))) ∧
    (let s := parabolicRecurrence (fun k x ↦ x - ((k : ℝ) + 1)⁻¹ * x ^ 4) (1 / 2);
      (∀ k, 0 < s k ∧ s k ≤ 1 / 2) ∧
      Filter.Tendsto s Filter.atTop (nhds 0) ∧
      s ~[Filter.atTop] (fun k : ℕ ↦ (3 * Real.log (k : ℝ)) ^ (-(1 : ℝ) / 3)) ∧
      Filter.Tendsto (fun k : ℕ ↦ s k * (3 * Real.log (k : ℝ)) ^ ((1 : ℝ) / 3))
        Filter.atTop (nhds 1)) := by
  refine ⟨?_, ?_⟩
  · have h := critical_quartic_log (β := fun _ ↦ 0) (R := fun _ _ ↦ 0) (c := 1) (C := 0) (η := 1)
      (r := 1) one_pos one_pos (fun _ ↦ by simp) one_pos (fun _ _ _ _ ↦ by simp)
    simpa only [zero_mul, add_zero, one_div, mul_one] using h
  · simpa only [Nat.cast_ofNat] using synthetic_critical_half_rate (m := 3) (by decide)

end Papers.arxiv_2604_09872
