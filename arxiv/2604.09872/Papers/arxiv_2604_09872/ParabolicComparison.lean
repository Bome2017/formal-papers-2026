module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamed El Morsalani and Mohammed Barkatou, "Non-Autonomous Return Dynamics for Nested Convex
Bodies: Cubic Tangency, Summable Geometric Variation, and Critical Regimes", arXiv:2604.09872 (v2),
https://arxiv.org/abs/2604.09872v2. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Weighted Parabolic Comparison and Abstract Cubic Regimes

This module develops asymptotic comparison tools for non-autonomous scalar parabolic recurrences
of the form `s (k + 1) = s k - a k * (s k) ^ (m + 1) + R k (s k)` with nonnegative divergent
weights `a k`, together with reusable Cesàro, harmonic, power-sum, and infinite-product estimates.

## Main declarations

- `Papers.arxiv_2604_09872.parabolicRecurrence`: orbit of a non-autonomous scalar recurrence.
- `Papers.arxiv_2604_09872.tendsto_sum_div_of_tendsto_weighted`: weighted Stolz–Cesàro limit
  theorem.
- `Papers.arxiv_2604_09872.tendsto_sum_div_of_isLittleO`: `IsLittleO` form of weighted
  Stolz–Cesàro.
- `Papers.arxiv_2604_09872.tendsto_sum_div_of_increment_tendsto`: standard Cesàro limit for
  increments.
- `Papers.arxiv_2604_09872.harmonicSum_isEquivalent_log`: asymptotic equivalence of harmonic sums
  and `Real.log`.
- `Papers.arxiv_2604_09872.powerSum_isEquivalent`: asymptotic equivalence of partial sums of
  `((k : ℝ) + 1) ^ (-θ)` for `0 ≤ θ < 1`.
- `Papers.arxiv_2604_09872.exists_prod_bounds_of_summable`: uniform positive lower and finite
  upper bounds for partial products `∏ (1 ± w j)` of a summable nonnegative sequence.
- `Papers.arxiv_2604_09872.abs_one_add_inv_pow_sub_le`: quadratic remainder estimate for
  `(1 + z)⁻¹ ^ m - (1 - m * z)`.
- `Papers.arxiv_2604_09872.isEquivalent_rpow_neg_inv_of_tendsto_pow_inv`: inversion from
  `((s n) ^ m)⁻¹ / B n → 1` to `s n ~ (B n) ^ (-1 / m)`.
- `Papers.arxiv_2604_09872.weighted_parabolic_comparison`: master weighted parabolic comparison
  theorem.
- `Papers.arxiv_2604_09872.cubic_parabolic_rate`: cubic (`m = 2`) specialization.
- `Papers.arxiv_2604_09872.cubic_parabolic_power_rate`: cubic power-law rate for
  `α k ~ c * (k + 1) ^ (-θ)`.
- `Papers.arxiv_2604_09872.cubic_parabolic_log_rate`: critical logarithmic cubic rate for
  `α k ~ c / (k + 1)`.

## Source correspondence

Formalizes the parabolic comparison principle and abstract cubic regimes from
`cubic_Dynamics_v3.tex` (`arXiv:2604.09872v2`):
- `\label{thm:weighted-parabolic-comparison}` →
  `Papers.arxiv_2604_09872.weighted_parabolic_comparison`
- `\label{cor:cubic-parabolic-rate}` → `Papers.arxiv_2604_09872.cubic_parabolic_rate`
- `\label{eq:cubic-power-rate}` → `Papers.arxiv_2604_09872.cubic_parabolic_power_rate`
- `\label{eq:cubic-log-rate}` → `Papers.arxiv_2604_09872.cubic_parabolic_log_rate`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_09872

open Filter Asymptotics
open scoped Topology

/-! ### Part A: Reusable Asymptotic & Product Helpers -/

/-- Orbit of the non-autonomous scalar recurrence `s (k + 1) = step k (s k)` starting at `s₀`. -/
@[expose] def parabolicRecurrence (step : ℕ → ℝ → ℝ) (s₀ : ℝ) : ℕ → ℝ :=
  Nat.rec s₀ (fun k x ↦ step k x)

theorem parabolicRecurrence_def (step : ℕ → ℝ → ℝ) (s₀ : ℝ) :
    parabolicRecurrence step s₀ = Nat.rec s₀ (fun k x ↦ step k x) :=
  rfl

@[simp]
theorem parabolicRecurrence_zero (step : ℕ → ℝ → ℝ) (s₀ : ℝ) :
    parabolicRecurrence step s₀ 0 = s₀ :=
  rfl

@[simp]
theorem parabolicRecurrence_succ (step : ℕ → ℝ → ℝ) (s₀ : ℝ) (k : ℕ) :
    parabolicRecurrence step s₀ (k + 1) = step k (parabolicRecurrence step s₀ k) :=
  rfl

/-- Weighted Stolz–Cesàro limit theorem: if `a k ≥ 0` has divergent partial sums and the
increments `u (k + 1) - u k - L * a k` are bounded by `δ k * a k` with `δ k → 0`, then
`u n / ∑ k < n, a k → L`. -/
theorem tendsto_sum_div_of_tendsto_weighted {a u : ℕ → ℝ} {L : ℝ}
    (ha : ∀ k, 0 ≤ a k)
    (hA : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, a k) atTop atTop)
    (hu : ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, |u (k + 1) - u k - L * a k| ≤ δ k * a k) :
    Tendsto (fun n ↦ u n / ∑ k ∈ Finset.range n, a k) atTop (𝓝 L) := by
  obtain ⟨δ, hδ, hbound⟩ := hu
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hbound
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hδ (ε / 2) (half_pos hε)
  set N := max N₁ N₂
  have hNbound : ∀ k ≥ N, |u (k + 1) - u k - L * a k| ≤ (ε / 2) * a k := fun k hk ↦ by
    have h2 : δ k ≤ ε / 2 := by
      have := hN₂ k (le_trans (le_max_right _ _) hk)
      rw [Real.dist_eq, sub_zero] at this; exact (le_abs_self _).trans this.le
    exact (hN₁ k (le_trans (le_max_left _ _) hk)).trans (mul_le_mul_of_nonneg_right h2 (ha k))
  set C := |u N - L * ∑ k ∈ Finset.range N, a k|
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp <|
    (hA.eventually_gt_atTop 0).and (hA.eventually_gt_atTop (C / (ε / 2)))
  refine ⟨max N N₃, fun n hn ↦ ?_⟩
  have hNn : N ≤ n := le_trans (le_max_left _ _) hn
  obtain ⟨hAn_pos, hAn_raw⟩ := hN₃ n (le_trans (le_max_right _ _) hn)
  have hAn_big : C < (ε / 2) * ∑ k ∈ Finset.range n, a k := (div_lt_iff₀' (half_pos hε)).mp hAn_raw
  have htelesc : u n - L * ∑ k ∈ Finset.range n, a k =
      (u N - L * ∑ k ∈ Finset.range N, a k) +
      ∑ k ∈ Finset.Ico N n, (u (k + 1) - u k - L * a k) := by
    rw [Finset.sum_sub_distrib, Finset.sum_Ico_sub (f := u) hNn, ← Finset.mul_sum,
      ← Finset.sum_range_add_sum_Ico a hNn]; ring
  have htail : |∑ k ∈ Finset.Ico N n, (u (k + 1) - u k - L * a k)| ≤
      (ε / 2) * ∑ k ∈ Finset.range n, a k := by
    calc |∑ k ∈ Finset.Ico N n, (u (k + 1) - u k - L * a k)|
        ≤ ∑ k ∈ Finset.Ico N n, |u (k + 1) - u k - L * a k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico N n, (ε / 2) * a k :=
          Finset.sum_le_sum fun k hk ↦ hNbound k (Finset.mem_Ico.mp hk).1
      _ = (ε / 2) * ∑ k ∈ Finset.Ico N n, a k := (Finset.mul_sum _ _ _).symm
      _ ≤ (ε / 2) * ∑ k ∈ Finset.range n, a k := mul_le_mul_of_nonneg_left
          (by rw [← Finset.sum_range_add_sum_Ico a hNn]
              exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ ↦ ha k)) (half_pos hε).le
  rw [Real.dist_eq, show u n / ∑ k ∈ Finset.range n, a k - L =
    (u n - L * ∑ k ∈ Finset.range n, a k) / ∑ k ∈ Finset.range n, a k by
    field_simp [hAn_pos.ne'], abs_div, abs_of_pos hAn_pos, div_lt_iff₀ hAn_pos]
  calc |u n - L * ∑ k ∈ Finset.range n, a k|
      ≤ C + |∑ k ∈ Finset.Ico N n, (u (k + 1) - u k - L * a k)| := by
        rw [htelesc]; exact abs_add_le _ _
    _ < (ε / 2) * ∑ k ∈ Finset.range n, a k + (ε / 2) * ∑ k ∈ Finset.range n, a k :=
        add_lt_add_of_lt_of_le hAn_big htail
    _ = ε * ∑ k ∈ Finset.range n, a k := by ring

/-- Weighted Stolz–Cesàro limit theorem in `IsLittleO` form: if `a k ≥ 0` has divergent partial
sums and `u (k + 1) - u k - L * a k = o(a k)`, then `u n / ∑ k < n, a k → L`. -/
theorem tendsto_sum_div_of_isLittleO {a u : ℕ → ℝ} {L : ℝ}
    (ha : ∀ k, 0 ≤ a k)
    (hA : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, a k) atTop atTop)
    (hu : (fun k ↦ u (k + 1) - u k - L * a k) =o[atTop] a) :
    Tendsto (fun n ↦ u n / ∑ k ∈ Finset.range n, a k) atTop (𝓝 L) := by
  have htel : ∀ n, u n - L * ∑ k ∈ Finset.range n, a k =
      u 0 + ∑ k ∈ Finset.range n, (u (k + 1) - u k - L * a k) := fun n ↦ by
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub u n, ← Finset.mul_sum]; ring
  have htot : (fun n ↦ u n - L * ∑ k ∈ Finset.range n, a k) =o[atTop]
      (fun n ↦ ∑ k ∈ Finset.range n, a k) := by
    simpa only [← htel] using (isLittleO_const_left (c := u 0).mpr
      (Or.inr (tendsto_norm_atTop_atTop.comp hA))).add (hu.sum_range ha hA)
  rw [← tendsto_sub_nhds_zero_iff]
  exact htot.tendsto_div_nhds_zero.congr' <| by
    filter_upwards [hA.eventually_gt_atTop 0] with n hn; field_simp [hn.ne']

/-- Standard Cesàro limit for sequences with convergent increments: if `u (k + 1) - u k → L`, then
`u n / n → L`. -/
theorem tendsto_sum_div_of_increment_tendsto {u : ℕ → ℝ} {L : ℝ}
    (hu : Tendsto (fun k ↦ u (k + 1) - u k) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ u n / (n : ℝ)) atTop (𝓝 L) := by
  have h := tendsto_sum_div_of_tendsto_weighted (a := fun _ ↦ (1 : ℝ)) (u := u) (L := L)
    (fun _ ↦ zero_le_one) (by simpa using tendsto_natCast_atTop_atTop)
    ⟨fun k ↦ |u (k + 1) - u k - L|,
      by simpa using (tendsto_sub_nhds_zero_iff.mpr hu).abs,
      Eventually.of_forall fun k ↦ by simp⟩
  simpa using h

private lemma log_succ_sub_log_le_inv (k : ℕ) :
    Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  rw [← Real.log_div hk2.ne' hk1.ne',
    show ((k : ℝ) + 2) / ((k : ℝ) + 1) = 1 + 1 / ((k : ℝ) + 1) by field_simp [hk1.ne']; ring]
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / ((k : ℝ) + 1) by positivity)]

private lemma inv_succ_le_log_succ_sub_log (k : ℕ) :
    1 / ((k : ℝ) + 2) ≤ Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hk1 hk2)
  rw [Real.log_div hk1.ne' hk2.ne'] at hlog
  have hsub : ((k : ℝ) + 1) / ((k : ℝ) + 2) - 1 = -(1 / ((k : ℝ) + 2)) := by
    field_simp [hk2.ne']; ring
  linarith

private lemma sum_log_succ_sub_log (n : ℕ) :
    ∑ k ∈ Finset.range n, (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) =
      Real.log ((n : ℝ) + 1) := by
  have h := Finset.sum_range_sub (fun k : ℕ ↦ Real.log ((k : ℝ) + 1)) n
  simp only [Nat.cast_zero, zero_add, Real.log_one, sub_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring]

/-- Harmonic partial sums are asymptotically equivalent to `Real.log n`. -/
theorem harmonicSum_isEquivalent_log :
    (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1)) ~[atTop]
      (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  have hlower : ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤
      ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) := fun n ↦ by
    rw [← sum_log_succ_sub_log n]
    exact Finset.sum_le_sum fun k _ ↦ log_succ_sub_log_le_inv k
  have hupper : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 + Real.log (n : ℝ) := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_add, div_one]
    have hsum : ∑ k ∈ Finset.range m, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ≤
        Real.log ((m : ℝ) + 1) := by
      rw [← sum_log_succ_sub_log m]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring]
      exact inv_succ_le_log_succ_sub_log k
    rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]; linarith
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  rw [isEquivalent_iff_tendsto_one ((hlog_atTop.eventually_gt_atTop 0).mono fun _ h ↦ h.ne')]
  have h1 : Tendsto (fun n : ℕ ↦ (1 + Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 1) := by
    have hadd := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlog_atTop).add
      (tendsto_const_nhds (x := (1 : ℝ)))
    simp only [zero_add] at hadd
    exact hadd.congr' <| (hlog_atTop.eventually_gt_atTop 0).mono fun n hn ↦ by field_simp [hn.ne']
  have hlow_lim : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / Real.log (n : ℝ)) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (by
        filter_upwards [hlog_atTop.eventually_gt_atTop 0, eventually_ge_atTop 2] with n hn _
        rw [one_le_div hn]; exact Real.log_le_log (by positivity) (by linarith))
      (by
        filter_upwards [hlog_atTop.eventually_gt_atTop 0, eventually_ge_atTop 1] with n hn h1n
        exact div_le_div_of_nonneg_right ((hlower n).trans (hupper n h1n)) hn.le)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim h1
    ((hlog_atTop.eventually_gt_atTop 0).mono fun n hn ↦ div_le_div_of_nonneg_right (hlower n) hn.le)
    (by
      filter_upwards [hlog_atTop.eventually_gt_atTop 0, eventually_ge_atTop 1] with n hn h1n
      exact div_le_div_of_nonneg_right (hupper n h1n) hn.le)

private lemma rpow_sub_rpow_bounds {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (k : ℕ) :
    ((k : ℝ) + 2) ^ (-θ) ≤
      (((k : ℝ) + 2) ^ (1 - θ) - ((k : ℝ) + 1) ^ (1 - θ)) / (1 - θ) ∧
    (((k : ℝ) + 2) ^ (1 - θ) - ((k : ℝ) + 1) ^ (1 - θ)) / (1 - θ) ≤
      ((k : ℝ) + 1) ^ (-θ) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hderiv : ∀ x ∈ Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 2),
      HasDerivAt (fun t : ℝ ↦ t ^ (1 - θ) / (1 - θ)) (x ^ (-θ)) x := by
    intro x hx
    have hd := (Real.hasDerivAt_rpow_const
      (Or.inl (lt_of_lt_of_le hk1 hx.1).ne') (p := 1 - θ)).div_const (1 - θ)
    have hsimp : (1 - θ) * x ^ (1 - θ - 1) / (1 - θ) = x ^ (-θ) := by
      rw [show 1 - θ - 1 = -θ by ring, mul_div_cancel_left₀ _ h1θ.ne']
    rwa [hsimp] at hd
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - θ) / (1 - θ))
    (fun t ↦ t ^ (-θ)) (by linarith : (k : ℝ) + 1 < (k : ℝ) + 2)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hderiv x (Set.Ioo_subset_Icc_self hx))
  rw [show ((k : ℝ) + 2) - ((k : ℝ) + 1) = 1 by ring, div_one, ← sub_div] at hmv
  rw [← hmv]
  exact ⟨Real.rpow_le_rpow_of_nonpos (lt_trans hk1 hc.1) hc.2.le (neg_nonpos.mpr hθ0),
    Real.rpow_le_rpow_of_nonpos hk1 hc.1.le (neg_nonpos.mpr hθ0)⟩

private lemma sum_rpow_sub_rpow (θ : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, ((((k : ℝ) + 2) ^ (1 - θ) - ((k : ℝ) + 1) ^ (1 - θ)) / (1 - θ)) =
      (((n : ℝ) + 1) ^ (1 - θ) - 1) / (1 - θ) := by
  have h := Finset.sum_range_sub (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (1 - θ) / (1 - θ)) n
  simp only [Nat.cast_zero, zero_add, Real.one_rpow] at h
  calc ∑ k ∈ Finset.range n, (((k : ℝ) + 2) ^ (1 - θ) - ((k : ℝ) + 1) ^ (1 - θ)) / (1 - θ)
      = ∑ k ∈ Finset.range n,
          ((((k + 1 : ℕ) : ℝ) + 1) ^ (1 - θ) / (1 - θ) - ((k : ℝ) + 1) ^ (1 - θ) / (1 - θ)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring, sub_div]
    _ = ((n : ℝ) + 1) ^ (1 - θ) / (1 - θ) - 1 / (1 - θ) := h
    _ = (((n : ℝ) + 1) ^ (1 - θ) - 1) / (1 - θ) := by rw [sub_div]

/-- Partial sums of `((k : ℝ) + 1) ^ (-θ)` for `0 ≤ θ < 1` are asymptotically equivalent to
`n ^ (1 - θ) / (1 - θ)`. -/
theorem powerSum_isEquivalent {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    (fun n : ℕ ↦ ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ (-θ)) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 - θ) / (1 - θ)) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hlower : ∀ n : ℕ, (((n : ℝ) + 1) ^ (1 - θ) - 1) / (1 - θ) ≤
      ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ (-θ) := fun n ↦ by
    rw [← sum_rpow_sub_rpow θ n]
    exact Finset.sum_le_sum fun k _ ↦ (rpow_sub_rpow_bounds hθ0 hθ1 k).2
  have hupper : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ (-θ) ≤
        1 + ((n : ℝ) ^ (1 - θ) - 1) / (1 - θ) := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, Real.one_rpow]
    have hsum : ∑ k ∈ Finset.range m, (((k + 1 : ℕ) : ℝ) + 1) ^ (-θ) ≤
        (((m : ℝ) + 1) ^ (1 - θ) - 1) / (1 - θ) := by
      rw [← sum_rpow_sub_rpow θ m]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring]
      exact (rpow_sub_rpow_bounds hθ0 hθ1 k).1
    rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
    linarith
  have hg_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - θ) / (1 - θ)) atTop atTop :=
    ((tendsto_rpow_atTop h1θ).comp tendsto_natCast_atTop_atTop).atTop_div_const h1θ
  rw [isEquivalent_iff_tendsto_one ((hg_atTop.eventually_gt_atTop 0).mono fun _ h ↦ h.ne')]
  have hshift : (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (1 - θ)) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 - θ)) :=
    (IsEquivalent.add_isLittleO IsEquivalent.refl
      (isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp
        tendsto_natCast_atTop_atTop)))).rpow (fun n ↦ Nat.cast_nonneg n)
  have hlow_lim : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1) ^ (1 - θ) - 1) / (1 - θ)) /
      ((n : ℝ) ^ (1 - θ) / (1 - θ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (1 - θ) / (n : ℝ) ^ (1 - θ)) atTop (𝓝 1) :=
      (isEquivalent_iff_tendsto_one ((eventually_ge_atTop 1).mono fun n hn ↦
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne')).mp hshift
    have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (1 - θ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop h1θ).comp tendsto_natCast_atTop_atTop)
    have hsub := h1.sub h2
    simp only [sub_zero] at hsub
    exact hsub.congr' <| (eventually_ge_atTop 1).mono fun n hn ↦ by
      have hpos : (0 : ℝ) < (n : ℝ) ^ (1 - θ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
      field_simp [h1θ.ne', hpos.ne']
  have hup_lim : Tendsto (fun n : ℕ ↦ (1 + ((n : ℝ) ^ (1 - θ) - 1) / (1 - θ)) /
      ((n : ℝ) ^ (1 - θ) / (1 - θ))) atTop (𝓝 1) := by
    have hadd := (tendsto_const_nhds (x := 1 - 1 / (1 - θ)).div_atTop hg_atTop).add
      (tendsto_const_nhds (x := (1 : ℝ)))
    simp only [zero_add] at hadd
    exact hadd.congr' <| (eventually_ge_atTop 1).mono fun n hn ↦ by
      have hpos : (0 : ℝ) < (n : ℝ) ^ (1 - θ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
      field_simp [h1θ.ne', hpos.ne']; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim
    ((hg_atTop.eventually_gt_atTop 0).mono fun n hn ↦ div_le_div_of_nonneg_right (hlower n) hn.le)
    (by filter_upwards [hg_atTop.eventually_gt_atTop 0, eventually_ge_atTop 1] with n hn h1n
        exact div_le_div_of_nonneg_right (hupper n h1n) hn.le)

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hpos : 0 < 1 - x := by linarith
  rw [← Real.le_log_iff_exp_le hpos]
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  have hbound : (1 - x)⁻¹ - 1 ≤ 2 * x := by
    rw [show (1 - x)⁻¹ - 1 = x / (1 - x) by field_simp [hpos.ne']; ring, div_le_iff₀ hpos]
    nlinarith
  linarith

/-- Uniform positive lower and finite upper bounds on partial products `∏ (1 - w j)` and
`∏ (1 + w j)` of a summable nonnegative sequence with `w k ≤ 1 / 2` for `k ≥ K`. -/
theorem exists_prod_bounds_of_summable {w : ℕ → ℝ} {K : ℕ}
    (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : Summable w) (hw_le : ∀ k ≥ K, w k ≤ 1 / 2) :
    ∃ p_lo p_hi : ℝ, 0 < p_lo ∧ p_lo ≤ p_hi ∧
      ∀ m n : ℕ, K ≤ m → m ≤ n →
        p_lo ≤ ∏ j ∈ Finset.Ico m n, (1 - w j) ∧
        ∏ j ∈ Finset.Ico m n, (1 - w j) ≤ 1 ∧
        ∏ j ∈ Finset.Ico m n, (1 + w j) ≤ p_hi := by
  set S := ∑' k, w k
  have hS_nonneg : 0 ≤ S := tsum_nonneg hw_nonneg
  refine ⟨Real.exp (-2 * S), Real.exp S, Real.exp_pos _,
    Real.exp_le_exp.mpr (by linarith), fun m n hm _ ↦ ?_⟩
  have hsum_le : ∑ j ∈ Finset.Ico m n, w j ≤ S :=
    hw_sum.sum_le_tsum (Finset.Ico m n) (fun j _ ↦ hw_nonneg j)
  refine ⟨?_, ?_, ?_⟩
  · calc Real.exp (-2 * S)
        ≤ Real.exp (-2 * ∑ j ∈ Finset.Ico m n, w j) := Real.exp_le_exp.mpr (by linarith)
      _ = ∏ j ∈ Finset.Ico m n, Real.exp (-2 * w j) := by rw [Finset.mul_sum, Real.exp_sum]
      _ ≤ ∏ j ∈ Finset.Ico m n, (1 - w j) :=
          Finset.prod_le_prod₀ (fun j _ ↦ (Real.exp_pos _).le) fun j hj ↦
            exp_neg_two_mul_le_one_sub (hw_nonneg j)
              (hw_le j (le_trans hm (Finset.mem_Ico.mp hj).1))
  · exact Finset.prod_le_one₀
      (fun j hj ↦ by linarith [hw_le j (le_trans hm (Finset.mem_Ico.mp hj).1)])
      (fun j _ ↦ by linarith [hw_nonneg j])
  · calc ∏ j ∈ Finset.Ico m n, (1 + w j)
        ≤ ∏ j ∈ Finset.Ico m n, Real.exp (w j) :=
          Finset.prod_le_prod₀ (fun j _ ↦ by linarith [hw_nonneg j])
            (fun j _ ↦ by linarith [Real.add_one_le_exp (w j)])
      _ = Real.exp (∑ j ∈ Finset.Ico m n, w j) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp S := Real.exp_le_exp.mpr hsum_le

/-- Quadratic remainder bound for `(1 + z)⁻¹ ^ m - (1 - m * z)` on `|z| ≤ 1 / 2`. -/
theorem abs_one_add_inv_pow_sub_le {m : ℕ} (hm : 1 ≤ m) :
    ∃ C_m : ℝ, 0 ≤ C_m ∧ ∀ z : ℝ, |z| ≤ 1 / 2 →
      |(1 + z)⁻¹ ^ m - (1 - (m : ℝ) * z)| ≤ C_m * z ^ 2 := by
  induction m with
  | zero => exact (Nat.not_succ_le_zero 0 hm).elim
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · refine ⟨2, by norm_num, fun z hz ↦ ?_⟩
      have h1z : (1 : ℝ) / 2 ≤ 1 + z := by linarith [(abs_le.mp hz).1]
      have h1z_pos : 0 < 1 + z := by linarith
      have hid : (1 + z)⁻¹ ^ 1 - (1 - ((0 + 1 : ℕ) : ℝ) * z) = z ^ 2 / (1 + z) := by
        simp only [pow_one]; push_cast; field_simp [h1z_pos.ne']; ring
      rw [hid, abs_div, abs_of_pos h1z_pos, abs_of_nonneg (sq_nonneg z), div_le_iff₀ h1z_pos]
      nlinarith [sq_nonneg z]
    · obtain ⟨Ck, hCk_nonneg, hCk⟩ := ih (Nat.one_le_iff_ne_zero.mpr hk)
      refine ⟨2 * Ck + 2 * (k : ℝ) + 2, by positivity, fun z hz ↦ ?_⟩
      have h1z : (1 : ℝ) / 2 ≤ 1 + z := by linarith [(abs_le.mp hz).1]
      have h1z_pos : 0 < 1 + z := by linarith
      have hinv_le : (1 + z)⁻¹ ≤ 2 := by rw [inv_le_comm₀ h1z_pos two_pos]; linarith
      have h1 : |(1 + z)⁻¹ - (1 - z)| ≤ 2 * z ^ 2 := by
        rw [show (1 + z)⁻¹ - (1 - z) = z ^ 2 / (1 + z) by field_simp [h1z_pos.ne']; ring,
          abs_div, abs_of_pos h1z_pos, abs_of_nonneg (sq_nonneg z), div_le_iff₀ h1z_pos]
        nlinarith [sq_nonneg z]
      have h1kz : |1 - (k : ℝ) * z| ≤ 1 + (k : ℝ) / 2 := by
        calc |1 - (k : ℝ) * z| ≤ |1| + |(k : ℝ) * z| := abs_sub _ _
          _ = 1 + (k : ℝ) * |z| := by rw [abs_one, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
          _ ≤ 1 + (k : ℝ) * (1 / 2) := by gcongr
          _ = 1 + (k : ℝ) / 2 := by ring
      rw [show (1 + z)⁻¹ ^ (k + 1) - (1 - ((k + 1 : ℕ) : ℝ) * z) =
          (1 + z)⁻¹ * ((1 + z)⁻¹ ^ k - (1 - (k : ℝ) * z)) +
          ((1 + z)⁻¹ - (1 - z)) * (1 - (k : ℝ) * z) + (k : ℝ) * z ^ 2 by
        push_cast; rw [pow_succ']; ring]
      have htri : |(1 + z)⁻¹ * ((1 + z)⁻¹ ^ k - (1 - (k : ℝ) * z)) +
          ((1 + z)⁻¹ - (1 - z)) * (1 - (k : ℝ) * z) + (k : ℝ) * z ^ 2| ≤
          |(1 + z)⁻¹ * ((1 + z)⁻¹ ^ k - (1 - (k : ℝ) * z))| +
          |((1 + z)⁻¹ - (1 - z)) * (1 - (k : ℝ) * z)| + |(k : ℝ) * z ^ 2| :=
        (abs_add_le _ _).trans <| add_le_add_left (abs_add_le _ _) _
      calc |(1 + z)⁻¹ * ((1 + z)⁻¹ ^ k - (1 - (k : ℝ) * z)) +
              ((1 + z)⁻¹ - (1 - z)) * (1 - (k : ℝ) * z) + (k : ℝ) * z ^ 2|
          ≤ (1 + z)⁻¹ * |(1 + z)⁻¹ ^ k - (1 - (k : ℝ) * z)| +
              |(1 + z)⁻¹ - (1 - z)| * |1 - (k : ℝ) * z| + (k : ℝ) * z ^ 2 := by
            simpa only [abs_mul, abs_of_pos (inv_pos.mpr h1z_pos),
              abs_of_nonneg (show (0 : ℝ) ≤ k from Nat.cast_nonneg k),
              abs_of_nonneg (sq_nonneg z)] using htri
        _ ≤ 2 * (Ck * z ^ 2) + (2 * z ^ 2) * (1 + (k : ℝ) / 2) + (k : ℝ) * z ^ 2 := by
            gcongr; exact hCk z hz
        _ = (2 * Ck + 2 * (k : ℝ) + 2) * z ^ 2 := by ring

/-- Inversion lemma for parabolic power asymptotics: if `s k > 0`, `B n > 0` eventually, and
`((s n) ^ m)⁻¹ / B n → 1`, then `s n ~ (B n) ^ (-1 / m)`. -/
theorem isEquivalent_rpow_neg_inv_of_tendsto_pow_inv {m : ℕ} (hm : 1 ≤ m) {s B : ℕ → ℝ}
    (hs : ∀ k, 0 < s k) (hB : ∀ᶠ n in atTop, 0 < B n)
    (hlim : Tendsto (fun n ↦ ((s n) ^ m)⁻¹ / B n) atTop (𝓝 1)) :
    s ~[atTop] (fun n ↦ (B n) ^ (-(1 : ℝ) / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [isEquivalent_iff_tendsto_one (hB.mono fun n hn ↦ (Real.rpow_pos_of_pos hn _).ne')]
  have hpow : Tendsto (fun n ↦ (((s n) ^ m)⁻¹ / B n) ^ (-(1 : ℝ) / (m : ℝ))) atTop (𝓝 1) := by
    have hcomp := (Real.continuousAt_rpow_const 1 (-(1 : ℝ) / (m : ℝ))
      (Or.inl one_ne_zero)).tendsto.comp hlim
    rwa [Real.one_rpow] at hcomp
  refine hpow.congr' ?_
  filter_upwards [hB] with n hBn
  have hsn : 0 < s n := hs n
  have hsm : 0 < (s n) ^ m := pow_pos hsn m
  change (((s n) ^ m)⁻¹ / B n) ^ (-(1 : ℝ) / (m : ℝ)) = s n / (B n) ^ (-(1 : ℝ) / (m : ℝ))
  rw [Real.div_rpow (inv_pos.mpr hsm).le hBn.le, Real.inv_rpow hsm.le, ← Real.rpow_neg hsm.le,
    neg_div, neg_neg, ← Real.rpow_natCast, ← Real.rpow_mul hsn.le,
    mul_one_div_cancel hm_pos.ne', Real.rpow_one]

/-! ### Part B: Weighted Parabolic Comparison & Abstract Cubic Regimes -/

private lemma parabolic_orbit_pos_and_tendsto_zero {m K : ℕ}
    {a η : ℕ → ℝ} {R : ℕ → ℝ → ℝ} {a_max r r₁ : ℝ}
    (ha_nonneg : ∀ k, 0 ≤ a k) (ha_le : ∀ k, a k ≤ a_max)
    (hA : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, a k) atTop atTop)
    (hr₁_pos : 0 < r₁) (hr₁_le_r : r₁ ≤ r)
    (hR : ∀ k s, 0 < s → s ≤ r → |R k s| ≤ η k * a k * s ^ (m + 1))
    (hη_le : ∀ k ≥ K, η k ≤ 1 / 2)
    (hsmall : (3 / 2 : ℝ) * a_max * r₁ ^ m ≤ 1 / 2)
    {s₀ : ℝ} (hs₀_pos : 0 < s₀)
    (hinit : ∀ k < K, ∀ x, 0 < x → x ≤ r₁ →
      x / 2 ≤ x - a k * x ^ (m + 1) + R k x ∧ x - a k * x ^ (m + 1) + R k x ≤ 2 * x)
    (hs₀_lt : s₀ < r₁ / (2 : ℝ) ^ K) :
    let s := parabolicRecurrence (fun k x ↦ x - a k * x ^ (m + 1) + R k x) s₀
    (∀ k, 0 < s k) ∧ (∀ k ≥ K, s k ≤ r₁) ∧ Tendsto s atTop (𝓝 0) := by
  set step : ℕ → ℝ → ℝ := fun k x ↦ x - a k * x ^ (m + 1) + R k x
  set s : ℕ → ℝ := parabolicRecurrence step s₀
  have hprefix : ∀ k ≤ K, 0 < s k ∧ s k ≤ (2 : ℝ) ^ k * s₀ := by
    intro k
    induction k with
    | zero => intro _; exact ⟨hs₀_pos, by simp [s]⟩
    | succ k ih =>
      intro hk
      obtain ⟨hsk_pos, hsk_le⟩ := ih (Nat.le_of_succ_le hk)
      have hsk_le_r₁ : s k ≤ r₁ := le_of_lt <| calc
        s k ≤ (2 : ℝ) ^ k * s₀ := hsk_le
        _ ≤ (2 : ℝ) ^ K * s₀ := by
            gcongr
            · norm_num
            · exact Nat.le_of_succ_le hk
        _ < (2 : ℝ) ^ K * (r₁ / (2 : ℝ) ^ K) := by gcongr
        _ = r₁ := by field_simp
      obtain ⟨hlo, hhi⟩ := hinit k (Nat.lt_of_succ_le hk) (s k) hsk_pos hsk_le_r₁
      refine ⟨lt_of_lt_of_le (half_pos hsk_pos) hlo, ?_⟩
      calc s (k + 1) = step k (s k) := rfl
        _ ≤ 2 * s k := hhi
        _ ≤ 2 * ((2 : ℝ) ^ k * s₀) := by gcongr
        _ = (2 : ℝ) ^ (k + 1) * s₀ := by rw [pow_succ']; ring
  have hsK_le : s K ≤ r₁ := le_of_lt <| calc
    s K ≤ (2 : ℝ) ^ K * s₀ := (hprefix K le_rfl).2
    _ < (2 : ℝ) ^ K * (r₁ / (2 : ℝ) ^ K) := by gcongr
    _ = r₁ := by field_simp
  have htail_step : ∀ k ≥ K, ∀ x, 0 < x → x ≤ r₁ →
      x / 2 ≤ step k x ∧ step k x ≤ x - (1 / 2) * a k * x ^ (m + 1) := by
    intro k hk x hx_pos hx_le
    have hR_bound : |R k x| ≤ (1 / 2) * a k * x ^ (m + 1) :=
      (hR k x hx_pos (hx_le.trans hr₁_le_r)).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hη_le k hk) (ha_nonneg k)) (pow_nonneg hx_pos.le _))
    have hR_abs := abs_le.mp hR_bound
    have hxm : x ^ m ≤ r₁ ^ m := pow_le_pow_left₀ hx_pos.le hx_le m
    refine ⟨?_, by dsimp only [step]; linarith [hR_abs.2]⟩
    have hsub : (3 / 2) * a k * x ^ (m + 1) ≤ x / 2 := by
      have ha_max_nonneg : 0 ≤ a_max := (ha_nonneg 0).trans (ha_le 0)
      calc (3 / 2) * a k * x ^ (m + 1)
          = x * ((3 / 2) * a k * x ^ m) := by rw [pow_succ']; ring
        _ ≤ x * ((3 / 2) * a_max * r₁ ^ m) := by gcongr; exact ha_le k
        _ ≤ x * (1 / 2) := by gcongr
        _ = x / 2 := by ring
    dsimp only [step]; linarith [hR_abs.1]
  have htail : ∀ j, 0 < s (K + j) ∧ s (K + j) ≤ r₁ := by
    intro j; induction j with
    | zero => exact ⟨(hprefix K le_rfl).1, hsK_le⟩
    | succ j ih =>
      obtain ⟨hlo, hhi⟩ := htail_step (K + j) (Nat.le_add_right K j) (s (K + j)) ih.1 ih.2
      have hterm : 0 ≤ (1 / 2) * a (K + j) * (s (K + j)) ^ (m + 1) := by
        have := ha_nonneg (K + j); have := ih.1; positivity
      rw [show s (K + (j + 1)) = step (K + j) (s (K + j)) by rw [← Nat.add_assoc]; rfl]
      exact ⟨lt_of_lt_of_le (half_pos ih.1) hlo, by linarith⟩
  have hs_pos : ∀ k, 0 < s k := fun k ↦ by
    by_cases hk : k ≤ K
    · exact (hprefix k hk).1
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hk); exact (htail j).1
  have hs_le_r₁ : ∀ k ≥ K, s k ≤ r₁ := fun k hk ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk; exact (htail j).2
  have hs_anti : Antitone (fun j ↦ s (K + j)) := antitone_nat_of_succ_le fun j ↦ by
    obtain ⟨_, hhi⟩ := htail_step (K + j) (Nat.le_add_right K j) (s (K + j))
      (htail j).1 (htail j).2
    have hterm : 0 ≤ (1 / 2) * a (K + j) * (s (K + j)) ^ (m + 1) := by
      have := ha_nonneg (K + j); have := (htail j).1; positivity
    rw [show s (K + (j + 1)) = step (K + j) (s (K + j)) by rw [← Nat.add_assoc]; rfl]; linarith
  have hs_bdd : BddBelow (Set.range (fun j ↦ s (K + j))) :=
    ⟨0, by rintro _ ⟨j, rfl⟩; exact (hs_pos (K + j)).le⟩
  set L := ⨅ j, s (K + j)
  have hL_lim : Tendsto (fun j ↦ s (K + j)) atTop (𝓝 L) := tendsto_atTop_ciInf hs_anti hs_bdd
  have hL_nonneg : 0 ≤ L := le_ciInf fun j ↦ (hs_pos (K + j)).le
  have hL_zero : L = 0 := by
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hne)
    have hdrop : ∀ j, (1 / 2) * a (K + j) * L ^ (m + 1) ≤ s (K + j) - s (K + (j + 1)) := by
      intro j
      obtain ⟨_, hhi⟩ := htail_step (K + j) (Nat.le_add_right K j) (s (K + j))
        (htail j).1 (htail j).2
      have hsucc : s (K + (j + 1)) = step (K + j) (s (K + j)) := by rw [← Nat.add_assoc]; rfl
      have hmul : (1 / 2) * a (K + j) * L ^ (m + 1) ≤
          (1 / 2) * a (K + j) * (s (K + j)) ^ (m + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL_nonneg (ciInf_le hs_bdd j) (m + 1))
          (mul_nonneg (by norm_num) (ha_nonneg (K + j)))
      linarith
    have hsum_bdd : ∀ n, (1 / 2) * L ^ (m + 1) * ∑ j ∈ Finset.range n, a (K + j) ≤ s K := by
      intro n
      calc (1 / 2) * L ^ (m + 1) * ∑ j ∈ Finset.range n, a (K + j)
          = ∑ j ∈ Finset.range n, ((1 / 2) * a (K + j) * L ^ (m + 1)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ ∑ j ∈ Finset.range n, (s (K + j) - s (K + (j + 1))) :=
            Finset.sum_le_sum fun j _ ↦ hdrop j
        _ = s K - s (K + n) := by simpa [Nat.add_zero] using Finset.sum_range_sub' (s <| K + ·) n
        _ ≤ s K := by linarith [hs_pos (K + n)]
    have htail_div : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, a (K + j)) atTop atTop := by
      refine ((hA.comp (tendsto_add_atTop_nat K)).atTop_add
        (tendsto_const_nhds (x := -∑ k ∈ Finset.range K, a k))).congr fun n ↦ ?_
      change (∑ k ∈ Finset.range (n + K), a k) + -(∑ k ∈ Finset.range K, a k) =
        ∑ j ∈ Finset.range n, a (K + j)
      rw [Nat.add_comm, Finset.sum_range_add]; ring
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
      (htail_div.eventually_gt_atTop (s K / ((1 / 2) * L ^ (m + 1))))
    have hpos_coef : 0 < (1 / 2) * L ^ (m + 1) := by positivity
    linarith [hsum_bdd n, (div_lt_iff₀' hpos_coef).mp (hn n le_rfl)]
  rw [hL_zero] at hL_lim
  exact ⟨hs_pos, hs_le_r₁, (tendsto_add_atTop_iff_nat K).mp
    (hL_lim.congr fun j ↦ by rw [Nat.add_comm])⟩

private lemma parabolic_inv_pow_increment_bound {m K : ℕ} (hm : 1 ≤ m)
    {a η s : ℕ → ℝ} {R : ℕ → ℝ → ℝ} {a_max r r₁ Cm : ℝ}
    (ha_nonneg : ∀ k, 0 ≤ a k) (ha_le : ∀ k, a k ≤ a_max)
    (hr₁_le_r : r₁ ≤ r) (hCm_nonneg : 0 ≤ Cm)
    (hCm : ∀ z : ℝ, |z| ≤ 1 / 2 → |(1 + z)⁻¹ ^ m - (1 - (m : ℝ) * z)| ≤ Cm * z ^ 2)
    (hR : ∀ k x, 0 < x → x ≤ r → |R k x| ≤ η k * a k * x ^ (m + 1))
    (hη_le : ∀ k ≥ K, η k ≤ 1 / 2)
    (hsmall : (3 / 2 : ℝ) * a_max * r₁ ^ m ≤ 1 / 2)
    (hs_pos : ∀ k, 0 < s k) (hs_le : ∀ k ≥ K, s k ≤ r₁)
    (hrec : ∀ k, s (k + 1) = s k - a k * (s k) ^ (m + 1) + R k (s k)) :
    ∀ k ≥ K, |((s (k + 1)) ^ m)⁻¹ - ((s k) ^ m)⁻¹ - (m : ℝ) * a k| ≤
      ((m : ℝ) * |η k| + Cm * (9 / 4) * a_max * (s k) ^ m) * a k := by
  intro k hk
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have ha_max_nonneg : 0 ≤ a_max := (ha_nonneg 0).trans (ha_le 0)
  have hsk_pos : 0 < s k := hs_pos k
  have hsk_le : s k ≤ r₁ := hs_le k hk
  have hsk_le_r : s k ≤ r := hsk_le.trans hr₁_le_r
  set z : ℝ := -a k * (s k) ^ m + R k (s k) / s k
  have hfactor : s (k + 1) = s k * (1 + z) := by
    rw [hrec k, pow_succ']; dsimp only [z]; field_simp [hsk_pos.ne']; ring
  have hR_le : |R k (s k)| ≤ |η k| * a k * (s k) ^ (m + 1) :=
    (hR k (s k) hsk_pos hsk_le_r).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) (ha_nonneg k)) (pow_nonneg hsk_pos.le _))
  have hz_abs : |z| ≤ (3 / 2) * a k * (s k) ^ m := by
    have hR_div : |R k (s k) / s k| ≤ (1 / 2) * a k * (s k) ^ m := by
      rw [abs_div, abs_of_pos hsk_pos, div_le_iff₀ hsk_pos]
      calc |R k (s k)| ≤ η k * a k * (s k) ^ (m + 1) := hR k (s k) hsk_pos hsk_le_r
        _ ≤ (1 / 2) * a k * (s k) ^ (m + 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hη_le k hk) (ha_nonneg k)) (pow_nonneg hsk_pos.le _)
        _ = (1 / 2) * a k * (s k) ^ m * s k := by rw [pow_succ]; ring
    calc |z| ≤ |-a k * (s k) ^ m| + |R k (s k) / s k| := abs_add_le _ _
      _ = a k * (s k) ^ m + |R k (s k) / s k| := by
          rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg (ha_nonneg k),
            abs_of_nonneg (pow_nonneg hsk_pos.le m)]
      _ ≤ (3 / 2) * a k * (s k) ^ m := by linarith
  have hquad := hCm z (hz_abs.trans ((by gcongr; exact ha_le k :
    (3 / 2) * a k * (s k) ^ m ≤ (3 / 2) * a_max * r₁ ^ m).trans hsmall))
  have hdiff_id : ((s (k + 1)) ^ m)⁻¹ - ((s k) ^ m)⁻¹ - (m : ℝ) * a k =
      ((s k) ^ m)⁻¹ * ((1 + z)⁻¹ ^ m - (1 - (m : ℝ) * z)) -
      (m : ℝ) * (R k (s k) / (s k) ^ (m + 1)) := by
    have hu_succ : ((s (k + 1)) ^ m)⁻¹ = ((s k) ^ m)⁻¹ * (1 + z)⁻¹ ^ m := by
      rw [hfactor, mul_pow, mul_inv, inv_pow]
    have huz : ((s k) ^ m)⁻¹ * (-(m : ℝ) * z) =
        (m : ℝ) * a k - (m : ℝ) * (R k (s k) / (s k) ^ (m + 1)) := by
      dsimp only [z]; rw [pow_succ']
      field_simp [(pow_pos hsk_pos m).ne', hsk_pos.ne']; ring
    rw [hu_succ]; linear_combination huz
  have hterm1 : |((s k) ^ m)⁻¹ * ((1 + z)⁻¹ ^ m - (1 - (m : ℝ) * z))| ≤
      Cm * (9 / 4) * a_max * (s k) ^ m * a k := by
    have hu_pos : 0 < ((s k) ^ m)⁻¹ := inv_pos.mpr (pow_pos hsk_pos m)
    rw [abs_mul, abs_of_pos hu_pos]
    have hz2 : z ^ 2 ≤ (9 / 4) * (a k) ^ 2 * ((s k) ^ m) ^ 2 := by
      have := sq_le_sq' (by linarith [abs_nonneg z, (abs_le.mp hz_abs).1]) (abs_le.mp hz_abs).2
      have hpow : ((3 / 2) * a k * (s k) ^ m) ^ 2 = (9 / 4) * (a k) ^ 2 * ((s k) ^ m) ^ 2 := by
        ring
      linarith
    calc ((s k) ^ m)⁻¹ * |(1 + z)⁻¹ ^ m - (1 - (m : ℝ) * z)|
        ≤ ((s k) ^ m)⁻¹ * (Cm * z ^ 2) := mul_le_mul_of_nonneg_left hquad hu_pos.le
      _ ≤ ((s k) ^ m)⁻¹ * (Cm * ((9 / 4) * (a k) ^ 2 * ((s k) ^ m) ^ 2)) := by gcongr
      _ = Cm * (9 / 4) * a k * (s k) ^ m * a k := by field_simp [(pow_pos hsk_pos m).ne']
      _ ≤ Cm * (9 / 4) * a_max * (s k) ^ m * a k := by
          have := ha_le k; have := ha_nonneg k
          have : 0 ≤ (s k) ^ m := pow_nonneg hsk_pos.le m; gcongr
  have hterm2 : |(m : ℝ) * (R k (s k) / (s k) ^ (m + 1))| ≤ (m : ℝ) * |η k| * a k := by
    have hpow_pos : 0 < (s k) ^ (m + 1) := pow_pos hsk_pos (m + 1)
    rw [abs_mul, abs_of_pos hm_pos, abs_div, abs_of_pos hpow_pos,
      ← mul_div_assoc, div_le_iff₀ hpow_pos]
    calc (m : ℝ) * |R k (s k)|
        ≤ (m : ℝ) * (|η k| * a k * (s k) ^ (m + 1)) := by gcongr
      _ = (m : ℝ) * |η k| * a k * (s k) ^ (m + 1) := by ring
  rw [hdiff_id]
  calc |((s k) ^ m)⁻¹ * ((1 + z)⁻¹ ^ m - (1 - (m : ℝ) * z)) -
          (m : ℝ) * (R k (s k) / (s k) ^ (m + 1))|
      ≤ |((s k) ^ m)⁻¹ * ((1 + z)⁻¹ ^ m - (1 - (m : ℝ) * z))| +
          |(m : ℝ) * (R k (s k) / (s k) ^ (m + 1))| := abs_sub _ _
    _ ≤ Cm * (9 / 4) * a_max * (s k) ^ m * a k + (m : ℝ) * |η k| * a k :=
        add_le_add hterm1 hterm2
    _ = ((m : ℝ) * |η k| + Cm * (9 / 4) * a_max * (s k) ^ m) * a k := by ring

/-- Master weighted parabolic comparison theorem: for `m ≥ 1`, bounded nonnegative weights `a k`
with divergent partial sums `A n = ∑ k < n, a k → ∞`, and relative remainder
`|R k s| ≤ η k * a k * s ^ (m + 1)` on `(0, r]` with `η k → 0`, every sufficiently small positive
initial value `s₀ > 0` generates a positive orbit converging to `0` with
`s n ~ (m * ∑ k < n, a k) ^ (-1 / m)`. -/
theorem weighted_parabolic_comparison {m : ℕ} (hm : 1 ≤ m) {a η : ℕ → ℝ} {R : ℕ → ℝ → ℝ}
    {a_max r : ℝ}
    (ha_nonneg : ∀ k, 0 ≤ a k) (ha_le : ∀ k, a k ≤ a_max)
    (hA : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, a k) atTop atTop)
    (hr : 0 < r)
    (hR : ∀ k s, 0 < s → s ≤ r → |R k s| ≤ η k * a k * s ^ (m + 1))
    (hη : Tendsto η atTop (nhds 0)) :
    ∃ δ > 0, ∀ s₀, 0 < s₀ → s₀ < δ →
      let s := parabolicRecurrence (fun k x ↦ x - a k * x ^ (m + 1) + R k x) s₀
      (∀ k, 0 < s k) ∧ Tendsto s atTop (nhds 0) ∧
        s ~[atTop] (fun n ↦ ((m : ℝ) * ∑ k ∈ Finset.range n, a k) ^ (-(1 : ℝ) / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have ha_max_nonneg : 0 ≤ a_max := (ha_nonneg 0).trans (ha_le 0)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hη (1 / 2) (by norm_num)
  have hη_le : ∀ k ≥ K, η k ≤ 1 / 2 := fun k hk ↦ by
    have := hK k hk; rw [Real.dist_eq, sub_zero] at this; exact (le_abs_self _).trans this.le
  set M_η : ℝ := Finset.sup' (Finset.range (K + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩
    (fun k ↦ max 0 (η k))
  have hM_η_nonneg : 0 ≤ M_η :=
    le_trans (le_max_left 0 (η 0))
      (Finset.le_sup' (f := fun k ↦ max 0 (η k)) (Finset.mem_range.mpr (Nat.zero_lt_succ K)))
  have hη_le_M : ∀ k < K, η k ≤ M_η := fun k hk ↦
    le_trans (le_max_right 0 (η k))
      (Finset.le_sup' (f := fun k ↦ max 0 (η k)) (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk)))
  set B : ℝ := 2 * (1 + M_η) * (a_max + 1) + 1
  have hB_pos : 0 < B := by positivity
  set r₁ : ℝ := min r (min 1 (1 / (4 * B)))
  have hr₁_pos : 0 < r₁ := lt_min hr (lt_min one_pos (by positivity))
  have hr₁_le_r : r₁ ≤ r := min_le_left _ _
  have hr₁_B : r₁ ≤ 1 / (4 * B) := (min_le_right _ _).trans (min_le_right _ _)
  have hr₁_pow_le : r₁ ^ m ≤ r₁ :=
    (pow_le_pow_of_le_one hr₁_pos.le ((min_le_right _ _).trans (min_le_left _ _)) hm).trans_eq
      (pow_one r₁)
  have hsmall : (3 / 2 : ℝ) * a_max * r₁ ^ m ≤ 1 / 2 := by
    have h2 : (3 / 2 : ℝ) * a_max ≤ 2 * B := by dsimp only [B]; nlinarith
    calc (3 / 2 : ℝ) * a_max * r₁ ^ m
        ≤ (2 * B) * (1 / (4 * B)) :=
          mul_le_mul h2 (hr₁_pow_le.trans hr₁_B) (pow_nonneg hr₁_pos.le m) (by positivity)
      _ = 1 / 2 := by field_simp [hB_pos.ne']; ring
  have hinit : ∀ k < K, ∀ x, 0 < x → x ≤ r₁ →
      x / 2 ≤ x - a k * x ^ (m + 1) + R k x ∧ x - a k * x ^ (m + 1) + R k x ≤ 2 * x := by
    intro k hk x hx_pos hx_le
    have hR_bound : |R k x| ≤ M_η * a_max * x ^ (m + 1) :=
      (hR k x hx_pos (hx_le.trans hr₁_le_r)).trans (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (hη_le_M k hk) (ha_nonneg k)).trans
          (mul_le_mul_of_nonneg_left (ha_le k) hM_η_nonneg)) (pow_nonneg hx_pos.le _))
    have hcoef : (1 + M_η) * a_max * x ^ m ≤ 1 / 2 := by
      have h1 : (1 + M_η) * a_max ≤ B / 2 := by dsimp only [B]; nlinarith
      calc (1 + M_η) * a_max * x ^ m
          ≤ (B / 2) * (1 / (4 * B)) :=
            mul_le_mul h1 (((pow_le_pow_left₀ hx_pos.le hx_le m).trans hr₁_pow_le).trans hr₁_B)
              (pow_nonneg hx_pos.le m) (by positivity)
        _ = 1 / 8 := by field_simp [hB_pos.ne']; ring
        _ ≤ 1 / 2 := by norm_num
    have hR_abs := abs_le.mp hR_bound
    have hbig : (1 + M_η) * a_max * x ^ (m + 1) ≤ x / 2 := by
      calc (1 + M_η) * a_max * x ^ (m + 1)
          = x * ((1 + M_η) * a_max * x ^ m) := by rw [pow_succ']; ring
        _ ≤ x * (1 / 2) := by gcongr
        _ = x / 2 := by ring
    have ha_le_x : a k * x ^ (m + 1) ≤ a_max * x ^ (m + 1) := by gcongr; exact ha_le k
    have ha_ge : 0 ≤ a k * x ^ (m + 1) := mul_nonneg (ha_nonneg k) (pow_nonneg hx_pos.le _)
    have hM_le : M_η * a_max * x ^ (m + 1) ≤ (1 + M_η) * a_max * x ^ (m + 1) := by
      have := pow_nonneg hx_pos.le (m + 1); nlinarith
    exact ⟨by linarith [hR_abs.1], by linarith [hR_abs.2]⟩
  refine ⟨r₁ / (2 : ℝ) ^ K, div_pos hr₁_pos (by positivity), fun s₀ hs₀_pos hs₀_lt ↦ ?_⟩
  obtain ⟨hs_pos, hs_le, hs_zero⟩ := parabolic_orbit_pos_and_tendsto_zero ha_nonneg ha_le hA
    hr₁_pos hr₁_le_r hR hη_le hsmall hs₀_pos hinit hs₀_lt
  set s := parabolicRecurrence (fun k x ↦ x - a k * x ^ (m + 1) + R k x) s₀
  obtain ⟨Cm, hCm_nonneg, hCm⟩ := abs_one_add_inv_pow_sub_le hm
  have hu_inc : ∃ δ_u : ℕ → ℝ, Tendsto δ_u atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, |((s (k + 1)) ^ m)⁻¹ - ((s k) ^ m)⁻¹ - (m : ℝ) * a k| ≤ δ_u k * a k := by
    refine ⟨fun k ↦ (m : ℝ) * |η k| + Cm * (9 / 4) * a_max * (s k) ^ m, ?_, ?_⟩
    · have h1 : Tendsto (fun k ↦ (m : ℝ) * |η k|) atTop (𝓝 0) := by
        simpa using (hη.abs).const_mul (m : ℝ)
      have h2 : Tendsto (fun k ↦ Cm * (9 / 4) * a_max * (s k) ^ m) atTop (𝓝 0) := by
        have hsm : Tendsto (fun k ↦ (s k) ^ m) atTop (𝓝 0) := by
          simpa [zero_pow (Nat.one_le_iff_ne_zero.mp hm)] using hs_zero.pow m
        simpa using hsm.const_mul (Cm * (9 / 4) * a_max)
      simpa using h1.add h2
    · filter_upwards [Filter.eventually_ge_atTop K] with k hk
      exact parabolic_inv_pow_increment_bound hm ha_nonneg ha_le hr₁_le_r hCm_nonneg hCm hR
        hη_le hsmall hs_pos hs_le (fun _ ↦ rfl) k hk
  have hu_lim := tendsto_sum_div_of_tendsto_weighted (u := fun k ↦ ((s k) ^ m)⁻¹) (L := (m : ℝ))
    ha_nonneg hA hu_inc
  have hu_div_m : Tendsto (fun n ↦ ((s n) ^ m)⁻¹ / ((m : ℝ) * ∑ k ∈ Finset.range n, a k))
      atTop (𝓝 1) := by
    have h1 := hu_lim.div_const (m : ℝ)
    rw [div_self hm_pos.ne'] at h1
    exact h1.congr fun n ↦ by rw [div_div, mul_comm]
  exact ⟨hs_pos, hs_zero, isEquivalent_rpow_neg_inv_of_tendsto_pow_inv hm hs_pos
    ((hA.eventually_gt_atTop 0).mono fun _ hn ↦ mul_pos hm_pos hn) hu_div_m⟩

/-- Cubic parabolic rate (`m = 2` specialization): under bounded nonnegative weights `α k` with
divergent partial sums and `|R k s| ≤ η k * α k * |s| ^ 3` on `(0, r]` with `η k → 0`, every
sufficiently small positive initial value yields a positive orbit converging to `0` with
`s n ~ (2 * ∑ k < n, α k) ^ (-1 / 2)`. -/
theorem cubic_parabolic_rate {α η : ℕ → ℝ} {R : ℕ → ℝ → ℝ} {r : ℝ}
    (hα_nonneg : ∀ k, 0 ≤ α k) (hα_bdd : BddAbove (Set.range α))
    (hA : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, α k) atTop atTop)
    (hr : 0 < r)
    (hR : ∀ k s, 0 < s → s ≤ r → |R k s| ≤ η k * α k * |s| ^ 3)
    (hη : Tendsto η atTop (nhds 0)) :
    ∃ δ > 0, ∀ s₀, 0 < s₀ → s₀ < δ →
      let s := parabolicRecurrence (fun k x ↦ x - α k * x ^ 3 + R k x) s₀
      (∀ k, 0 < s k) ∧ Tendsto s atTop (nhds 0) ∧
        s ~[atTop] (fun n ↦ (2 * ∑ k ∈ Finset.range n, α k) ^ (-(1 : ℝ) / 2)) := by
  obtain ⟨a_max, ha_max⟩ := hα_bdd
  have hR' : ∀ k s, 0 < s → s ≤ r → |R k s| ≤ η k * α k * s ^ (2 + 1) := fun k s hs hsr ↦ by
    simpa [abs_of_pos hs] using hR k s hs hsr
  simpa using weighted_parabolic_comparison (m := 2) (by decide) hα_nonneg
    (fun k ↦ ha_max (Set.mem_range_self k)) hA hr hR' hη

private lemma sum_range_isEquivalent_of_isEquivalent {α β : ℕ → ℝ}
    (hβ : ∀ k, 0 ≤ β k)
    (hB : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, β k) atTop atTop)
    (h : α ~[atTop] β) :
    (fun n ↦ ∑ k ∈ Finset.range n, α k) ~[atTop] (fun n ↦ ∑ k ∈ Finset.range n, β k) := by
  have hsum := h.isLittleO.sum_range hβ hB
  have heq : (fun n ↦ ∑ k ∈ Finset.range n, (α - β) k) =
      (fun n ↦ ∑ k ∈ Finset.range n, α k) - (fun n ↦ ∑ k ∈ Finset.range n, β k) := by
    ext n; exact Finset.sum_sub_distrib _ _
  rw [heq] at hsum
  exact hsum.isEquivalent

private lemma bddAbove_range_of_isEquivalent {α β : ℕ → ℝ} {M : ℝ}
    (hβ_nonneg : ∀ k, 0 ≤ β k) (hβ_le : ∀ k, β k ≤ M)
    (h : α ~[atTop] β) : BddAbove (Set.range α) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (isLittleO_iff.mp h.isLittleO (by norm_num : (0 : ℝ) < 1))
  set M_init : ℝ := Finset.sup' (Finset.range (N + 1))
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ α
  refine ⟨max M_init (2 * M), ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hk : k ≤ N
  · exact le_trans (Finset.le_sup' (f := α) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
      (le_max_left _ _)
  · have hbound := hN k (Nat.le_of_not_ge hk)
    rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (hβ_nonneg k)] at hbound
    exact le_trans (by linarith [(abs_le.mp hbound).2, hβ_le k]) (le_max_right _ _)

private lemma isEquivalent_const_mul {f g : ℕ → ℝ} (c : ℝ) (h : f ~[atTop] g) :
    (fun n ↦ c * f n) ~[atTop] (fun n ↦ c * g n) :=
  IsEquivalent.mul IsEquivalent.refl h

private lemma cubic_parabolic_rate_of_equiv {α β g η : ℕ → ℝ} {R : ℕ → ℝ → ℝ} {M r : ℝ}
    (hα_nonneg : ∀ k, 0 ≤ α k) (hβ_nonneg : ∀ k, 0 ≤ β k) (hβ_le : ∀ k, β k ≤ M)
    (hg_nonneg : ∀ n, 0 ≤ g n) (hα_asymp : α ~[atTop] β)
    (hsum_β : (fun n ↦ ∑ k ∈ Finset.range n, β k) ~[atTop] g)
    (hg_atTop : Tendsto g atTop atTop) (hr : 0 < r)
    (hR : ∀ k s, 0 < s → s ≤ r → |R k s| ≤ η k * α k * |s| ^ 3)
    (hη : Tendsto η atTop (nhds 0)) :
    ∃ δ > 0, ∀ s₀, 0 < s₀ → s₀ < δ →
      let s := parabolicRecurrence (fun k x ↦ x - α k * x ^ 3 + R k x) s₀
      (∀ k, 0 < s k) ∧ Tendsto s atTop (nhds 0) ∧
        s ~[atTop] (fun n ↦ (2 * g n) ^ (-(1 : ℝ) / 2)) := by
  have hsum_α : (fun n ↦ ∑ k ∈ Finset.range n, α k) ~[atTop] g :=
    (sum_range_isEquivalent_of_isEquivalent hβ_nonneg
      (hsum_β.symm.tendsto_atTop hg_atTop) hα_asymp).trans hsum_β
  obtain ⟨δ, hδ, hmain⟩ := cubic_parabolic_rate hα_nonneg
    (bddAbove_range_of_isEquivalent hβ_nonneg hβ_le hα_asymp)
    (hsum_α.symm.tendsto_atTop hg_atTop) hr hR hη
  refine ⟨δ, hδ, fun s₀ hs₀ hlt ↦ ?_⟩
  obtain ⟨hpos, hzero, hasymp⟩ := hmain s₀ hs₀ hlt
  exact ⟨hpos, hzero, hasymp.trans
    ((isEquivalent_const_mul 2 hsum_α).rpow (fun n ↦ mul_nonneg two_pos.le (hg_nonneg n)))⟩

/-- Power-law cubic specialization: if `α k ~ c * (k + 1) ^ (-θ)` with `c > 0` and `0 ≤ θ < 1`,
then every sufficiently small positive initial value yields a positive orbit converging to `0` with
`s n ~ ((2 * c / (1 - θ)) * n ^ (1 - θ)) ^ (-1 / 2)`. -/
theorem cubic_parabolic_power_rate {α η : ℕ → ℝ} {R : ℕ → ℝ → ℝ} {c θ r : ℝ}
    (hc : 0 < c) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hα_asymp : α ~[atTop] (fun k : ℕ ↦ c * ((k : ℝ) + 1) ^ (-θ)))
    (hα_nonneg : ∀ k, 0 ≤ α k) (hr : 0 < r)
    (hR : ∀ k s, 0 < s → s ≤ r → |R k s| ≤ η k * α k * |s| ^ 3)
    (hη : Tendsto η atTop (nhds 0)) :
    ∃ δ > 0, ∀ s₀, 0 < s₀ → s₀ < δ →
      let s := parabolicRecurrence (fun k x ↦ x - α k * x ^ 3 + R k x) s₀
      (∀ k, 0 < s k) ∧ Tendsto s atTop (nhds 0) ∧
        s ~[atTop] (fun n : ℕ ↦ ((2 * c / (1 - θ)) * (n : ℝ) ^ (1 - θ)) ^ (-(1 : ℝ) / 2)) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hsum_β : (fun n : ℕ ↦ ∑ k ∈ Finset.range n, c * ((k : ℝ) + 1) ^ (-θ)) ~[atTop]
      (fun n : ℕ ↦ (c / (1 - θ)) * (n : ℝ) ^ (1 - θ)) :=
    ((isEquivalent_const_mul c (powerSum_isEquivalent hθ0 hθ1)).congr_left
      (Eventually.of_forall fun n ↦ Finset.mul_sum _ _ _)).congr_right
      (Eventually.of_forall fun n ↦ by ring)
  obtain ⟨δ, hδ, hmain⟩ := cubic_parabolic_rate_of_equiv (M := c) hα_nonneg
    (fun k ↦ mul_nonneg hc.le (Real.rpow_nonneg (by positivity) _))
    (fun k ↦ by
      have h1 : ((k : ℝ) + 1) ^ (-θ) ≤ 1 :=
        (Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) k])
          (neg_nonpos.mpr hθ0)).trans_eq (Real.one_rpow _)
      nlinarith)
    (fun n ↦ by positivity) hα_asymp hsum_β
    (((tendsto_rpow_atTop h1θ).comp tendsto_natCast_atTop_atTop).const_mul_atTop (div_pos hc h1θ))
    hr hR hη
  refine ⟨δ, hδ, fun s₀ hs₀ hlt ↦ ?_⟩
  obtain ⟨hpos, hzero, hasymp⟩ := hmain s₀ hs₀ hlt
  exact ⟨hpos, hzero, hasymp.congr_right (Eventually.of_forall fun n ↦ by ring_nf)⟩

/-- Critical logarithmic cubic specialization: if `α k ~ c / (k + 1)` with `c > 0`, then every
sufficiently small positive initial value yields a positive orbit converging to `0` with
`s n ~ (2 * c * Real.log n) ^ (-1 / 2)`. -/
theorem cubic_parabolic_log_rate {α η : ℕ → ℝ} {R : ℕ → ℝ → ℝ} {c r : ℝ}
    (hc : 0 < c)
    (hα_asymp : α ~[atTop] (fun k : ℕ ↦ c / ((k : ℝ) + 1)))
    (hα_nonneg : ∀ k, 0 ≤ α k) (hr : 0 < r)
    (hR : ∀ k s, 0 < s → s ≤ r → |R k s| ≤ η k * α k * |s| ^ 3)
    (hη : Tendsto η atTop (nhds 0)) :
    ∃ δ > 0, ∀ s₀, 0 < s₀ → s₀ < δ →
      let s := parabolicRecurrence (fun k x ↦ x - α k * x ^ 3 + R k x) s₀
      (∀ k, 0 < s k) ∧ Tendsto s atTop (nhds 0) ∧
        s ~[atTop] (fun n : ℕ ↦ (2 * c * Real.log (n : ℝ)) ^ (-(1 : ℝ) / 2)) := by
  have hsum_β : (fun n : ℕ ↦ ∑ k ∈ Finset.range n, c / ((k : ℝ) + 1)) ~[atTop]
      (fun n : ℕ ↦ c * Real.log (n : ℝ)) := by
    refine (isEquivalent_const_mul c harmonicSum_isEquivalent_log).congr_left
      (Eventually.of_forall fun n ↦ ?_)
    dsimp only; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  obtain ⟨δ, hδ, hmain⟩ := cubic_parabolic_rate_of_equiv (M := c) hα_nonneg
    (fun k ↦ div_nonneg hc.le (by positivity))
    (fun k ↦ div_le_self hc.le (by linarith [Nat.cast_nonneg (α := ℝ) k]))
    (fun n ↦ mul_nonneg hc.le (Real.log_natCast_nonneg n)) hα_asymp hsum_β
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc) hr hR hη
  refine ⟨δ, hδ, fun s₀ hs₀ hlt ↦ ?_⟩
  obtain ⟨hpos, hzero, hasymp⟩ := hmain s₀ hs₀ hlt
  exact ⟨hpos, hzero, hasymp.congr_right (Eventually.of_forall fun n ↦ by ring_nf)⟩

end Papers.arxiv_2604_09872
