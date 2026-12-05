module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Diego Guevara, Sabrina Roscani, Piotr Rybka, and Vaughan Voller, "On the closed solution of a
problem coupling fluid infiltration with a hydration reaction", arXiv:2608.20189,
https://arxiv.org/abs/2608.20189. Original paper copyright (c) 2026 Diego Guevara, Sabrina
Roscani, Piotr Rybka, and Vaughan Voller, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2608_20189/README.md. -/

public import Papers.arxiv_2608_20189.ExplicitFront
public import Papers.arxiv_2608_20189.Model

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2608_20189.Solution

/-!
# Early-Time and Late-Time Crossover Asymptotics of the Free Boundary

Formalization of Section 4 (`Crossover behavior of the free boundary`) and the asymptotic regime
classification of Guevara, Roscani, Rybka, and Voller (`arXiv:2608.20189`, lines 349–450):

* **Universal early-time square-root regime (`t → 0⁺`)**: for every `φ > 0` and every `Y : ℝ`,
  `s(t) / √(t / φ) → 1` as `t → 0⁺`, matching the classical hydration-free infiltration law.
* **Late-time square-root regime (`φ > 0`, `φ + Y > 0`, `t → ∞`)**:
  `s(t) / √(t / (φ + Y)) → 1` as `t → ∞`, with smaller prefactor `1 / √(φ + Y) < 1 / √φ`
  when `Y > 0` (water consumption) and larger prefactor `1 / √(φ + Y) > 1 / √φ` when
  `-φ < Y < 0` (water release).
* **Critical linear late-time regime (`φ > 0`, `φ + Y = 0`, `t → ∞`)**:
  `s(t) / t → 1 / √(2 * φ)` as `t → ∞`.
* **Supercritical exponential late-time regime (`φ > 0`, `φ + Y < 0`, `t → ∞`)**:
  `s(t) / exp(-(1 + Y / φ) * t / 2) → √(-Y / (φ + Y) ^ 2)` and `log(s(t)) / t → -(1 + Y / φ) / 2`
  as `t → ∞`.

## Main declarations

* `Papers.arxiv_2608_20189.tendsto_explicitFront_div_sqrt_nhdsGT`
* `Papers.arxiv_2608_20189.tendsto_explicitFront_div_sqrt_atTop`
* `Papers.arxiv_2608_20189.tendsto_front_div_sqrt_nhdsGT_of_isDimensionlessSol`
* `Papers.arxiv_2608_20189.tendsto_front_div_sqrt_atTop_of_isDimensionlessSol`
* `Papers.arxiv_2608_20189.crossover_asymptotics_of_isDimensionlessSol`
* `Papers.arxiv_2608_20189.explicitFront_lt_of_hydration_pos`
* `Papers.arxiv_2608_20189.explicitFront_gt_of_hydration_neg`
* `Papers.arxiv_2608_20189.tendsto_explicitFront_div_id_atTop`
* `Papers.arxiv_2608_20189.tendsto_front_div_id_atTop_of_isDimensionlessSol`
* `Papers.arxiv_2608_20189.tendsto_explicitFront_div_exp_atTop`
* `Papers.arxiv_2608_20189.tendsto_front_div_exp_atTop_of_isDimensionlessSol`
* `Papers.arxiv_2608_20189.tendsto_log_explicitFront_div_id_atTop`

## Source correspondence

Corresponds to Section 4 and Section 5 (lines 349–450) of
`main__1_.tex` (`arXiv:2608.20189`):
* Theorem in Section 4 (lines 354–365):
  `Papers.arxiv_2608_20189.tendsto_front_div_sqrt_nhdsGT_of_isDimensionlessSol`,
  `Papers.arxiv_2608_20189.tendsto_front_div_sqrt_atTop_of_isDimensionlessSol`,
  `Papers.arxiv_2608_20189.crossover_asymptotics_of_isDimensionlessSol`.
* Regime comparisons and Figure 1 / Conclusions asymptotics (lines 393–449):
  `Papers.arxiv_2608_20189.explicitFront_lt_of_hydration_pos`,
  `Papers.arxiv_2608_20189.explicitFront_gt_of_hydration_neg`,
  `Papers.arxiv_2608_20189.tendsto_explicitFront_div_id_atTop`,
  `Papers.arxiv_2608_20189.tendsto_explicitFront_div_exp_atTop`,
  `Papers.arxiv_2608_20189.tendsto_log_explicitFront_div_id_atTop`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology

noncomputable section

namespace Papers.arxiv_2608_20189

/-! ### Early-time universal square-root asymptotics (`t → 0⁺`) -/

/-- Squared early-time ratio limit: for `0 < φ` and any `Y : ℝ`,
`explicitFrontSq φ Y t / (t / φ) → 1` as `t → 0⁺`. -/
theorem tendsto_explicitFrontSq_div_div_nhdsGT {φ : ℝ} (hφ : 0 < φ) (Y : ℝ) :
    Tendsto (fun t ↦ explicitFrontSq φ Y t / (t / φ)) (𝓝[>] 0) (𝓝 1) := by
  have hderiv : HasDerivAt (explicitFrontSq φ Y) (1 / φ) 0 := by
    simpa [explicitJ_zero] using hasDerivAt_explicitFrontSq hφ Y 0
  have hslope : Tendsto (slope (explicitFrontSq φ Y) 0) (𝓝[>] 0) (𝓝 (1 / φ)) :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  have hmul : Tendsto (fun t ↦ slope (explicitFrontSq φ Y) 0 t * φ) (𝓝[>] 0) (𝓝 ((1 / φ) * φ)) :=
    hslope.mul_const φ
  rw [one_div_mul_cancel hφ.ne'] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_ne : t ≠ 0 := ne_of_gt ht
  simp only [slope_def_field, explicitFrontSq_zero, sub_zero]
  field_simp

/-- Universal early-time square-root asymptotics (Section 4, part (i)): for `0 < φ` and any `Y : ℝ`,
`explicitFront φ Y t / √(t / φ) → 1` as `t → 0⁺`. -/
theorem tendsto_explicitFront_div_sqrt_nhdsGT {φ : ℝ} (hφ : 0 < φ) (Y : ℝ) :
    Tendsto (fun t ↦ explicitFront φ Y t / Real.sqrt (t / φ)) (𝓝[>] 0) (𝓝 1) := by
  have hsqrt : Tendsto (fun t ↦ Real.sqrt (explicitFrontSq φ Y t / (t / φ)))
      (𝓝[>] 0) (𝓝 (Real.sqrt 1)) :=
    (Real.continuous_sqrt.continuousAt (x := 1)).tendsto.comp
      (tendsto_explicitFrontSq_div_div_nhdsGT hφ Y)
  rw [Real.sqrt_one] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [explicitFront_def, Real.sqrt_div (explicitFrontSq_nonneg hφ Y ht.le)]

/-- Universal early-time square-root asymptotics stated for any dimensionless solution
`(s, p, Γ)` with `0 < φ`. -/
theorem tendsto_front_div_sqrt_nhdsGT_of_isDimensionlessSol {φ Y : ℝ} (hφ : 0 < φ)
    {s : ℝ → ℝ} {p Γ : ℝ → ℝ → ℝ} (h : IsDimensionlessSol φ Y s p Γ) :
    Tendsto (fun t ↦ s t / Real.sqrt (t / φ)) (𝓝[>] 0) (𝓝 1) := by
  refine (tendsto_explicitFront_div_sqrt_nhdsGT hφ Y).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [front_eq_explicitFront_of_isDimensionlessSol hφ h t ht.le]

/-! ### Late-time square-root crossover asymptotics (`φ > 0`, `φ + Y > 0`, `t → ∞`) -/

/-- Squared late-time ratio limit: for `0 < φ` and `0 < φ + Y`,
`explicitFrontSq φ Y t / (t / (φ + Y)) → 1` as `t → ∞`. -/
theorem tendsto_explicitFrontSq_div_div_atTop {φ Y : ℝ} (hφ : 0 < φ) (hsum : 0 < φ + Y) :
    Tendsto (fun t ↦ explicitFrontSq φ Y t / (t / (φ + Y))) atTop (𝓝 1) := by
  have hrate : 0 < 1 + Y / φ := by
    have h1 : 1 + Y / φ = (φ + Y) / φ := by field_simp [hφ.ne']
    rw [h1]
    exact div_pos hsum hφ
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(1 + Y / φ) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hrate))
  have hnum : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-(1 + Y / φ) * t)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hexp
  rw [sub_zero] at hnum
  have hquot : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-(1 + Y / φ) * t)) / t) atTop (𝓝 0) :=
    hnum.div_atTop tendsto_id
  have hlim : Tendsto (fun t : ℝ ↦ 1 + (Y / (φ + Y)) *
      ((1 - Real.exp (-(1 + Y / φ) * t)) / t)) atTop (𝓝 (1 + (Y / (φ + Y)) * 0)) :=
    tendsto_const_nhds.add (hquot.const_mul (Y / (φ + Y)))
  rw [mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [explicitFrontSq_of_sum_ne_zero hsum.ne']
  have hsum_ne : φ + Y ≠ 0 := hsum.ne'
  have ht_ne : t ≠ 0 := ht.ne'
  field_simp

/-- Late-time square-root crossover asymptotics (Section 4, part (ii)): for `0 < φ` and
`0 < φ + Y`, `explicitFront φ Y t / √(t / (φ + Y)) → 1` as `t → ∞`. -/
theorem tendsto_explicitFront_div_sqrt_atTop {φ Y : ℝ} (hφ : 0 < φ) (hsum : 0 < φ + Y) :
    Tendsto (fun t ↦ explicitFront φ Y t / Real.sqrt (t / (φ + Y))) atTop (𝓝 1) := by
  have hsqrt : Tendsto (fun t ↦ Real.sqrt (explicitFrontSq φ Y t / (t / (φ + Y))))
      atTop (𝓝 (Real.sqrt 1)) :=
    (Real.continuous_sqrt.continuousAt (x := 1)).tendsto.comp
      (tendsto_explicitFrontSq_div_div_atTop hφ hsum)
  rw [Real.sqrt_one] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [explicitFront_def, Real.sqrt_div (explicitFrontSq_nonneg hφ Y ht.le)]

/-- Late-time square-root crossover asymptotics stated for any dimensionless solution
`(s, p, Γ)` with `0 < φ` and `0 < φ + Y`. -/
theorem tendsto_front_div_sqrt_atTop_of_isDimensionlessSol {φ Y : ℝ} (hφ : 0 < φ)
    (hsum : 0 < φ + Y) {s : ℝ → ℝ} {p Γ : ℝ → ℝ → ℝ} (h : IsDimensionlessSol φ Y s p Γ) :
    Tendsto (fun t ↦ s t / Real.sqrt (t / (φ + Y))) atTop (𝓝 1) := by
  refine (tendsto_explicitFront_div_sqrt_atTop hφ hsum).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [front_eq_explicitFront_of_isDimensionlessSol hφ h t ht]

/-- Complete early- and late-time crossover theorem (Section 4, Theorem 2) for any dimensionless
solution `(s, p, Γ)` of `\eqref{dim-prob}`. -/
theorem crossover_asymptotics_of_isDimensionlessSol {φ Y : ℝ} {s : ℝ → ℝ} {p Γ : ℝ → ℝ → ℝ}
    (h : IsDimensionlessSol φ Y s p Γ) :
    (0 < φ → Tendsto (fun t ↦ s t / Real.sqrt (t / φ)) (𝓝[>] 0) (𝓝 1)) ∧
    (0 < φ → 0 < φ + Y → Tendsto (fun t ↦ s t / Real.sqrt (t / (φ + Y))) atTop (𝓝 1)) :=
  ⟨fun hφ ↦ tendsto_front_div_sqrt_nhdsGT_of_isDimensionlessSol hφ h,
   fun hφ hsum ↦ tendsto_front_div_sqrt_atTop_of_isDimensionlessSol hφ hsum h⟩

/-! ### Prefactor and pointwise ordering for consumption (`Y > 0`) vs. release (`Y < 0`) -/

/-- When hydration consumes water (`Y > 0`) and `0 < φ`, the late-time prefactor `1 / √(φ + Y)`
is strictly smaller than the early-time prefactor `1 / √φ`. -/
theorem late_prefactor_lt_early_prefactor {φ Y : ℝ} (hφ : 0 < φ) (hY : 0 < Y) :
    1 / Real.sqrt (φ + Y) < 1 / Real.sqrt φ :=
  one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hφ) (Real.sqrt_lt_sqrt hφ.le (by linarith))

/-- When hydration releases water with `φ + Y > 0` (`-φ < Y < 0`), the late-time prefactor
`1 / √(φ + Y)` is strictly larger than the early-time prefactor `1 / √φ`. -/
theorem early_prefactor_lt_late_prefactor {φ Y : ℝ} (hsum : 0 < φ + Y) (hY : Y < 0) :
    1 / Real.sqrt φ < 1 / Real.sqrt (φ + Y) :=
  one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hsum) (Real.sqrt_lt_sqrt hsum.le (by linarith))

/-- Pointwise retardation by hydration consumption: for `0 < φ`, `0 < Y`, and `0 < t`,
`explicitFront φ Y t < explicitFront φ 0 t` (`= √(t / φ)`). -/
theorem explicitFront_lt_of_hydration_pos {φ Y t : ℝ} (hφ : 0 < φ) (hY : 0 < Y) (ht : 0 < t) :
    explicitFront φ Y t < explicitFront φ 0 t := by
  have hsum : 0 < φ + Y := by linarith
  have hsq_lt : explicitFrontSq φ Y t < explicitFrontSq φ 0 t := by
    rw [explicitFrontSq_of_sum_ne_zero hsum.ne', explicitFrontSq_of_hydration_zero hφ]
    have ha : 0 < (1 + Y / φ) * t := by
      have h1 : 1 + Y / φ = (φ + Y) / φ := by field_simp [hφ.ne']
      rw [h1]
      exact mul_pos (div_pos hsum hφ) ht
    have hexp : -(1 + Y / φ) * t + 1 < Real.exp (-(1 + Y / φ) * t) :=
      Real.add_one_lt_exp (by linarith)
    have hsub : 1 - Real.exp (-(1 + Y / φ) * t) < (1 + Y / φ) * t := by linarith
    have hcoeff : 0 < Y / (φ + Y) ^ 2 := div_pos hY (sq_pos_of_pos hsum)
    have hmul : Y / (φ + Y) ^ 2 * (1 - Real.exp (-(1 + Y / φ) * t)) <
        Y / (φ + Y) ^ 2 * ((1 + Y / φ) * t) :=
      mul_lt_mul_of_pos_left hsub hcoeff
    have hid : t / (φ + Y) + Y / (φ + Y) ^ 2 * ((1 + Y / φ) * t) = t / φ := by
      have hφ0 : φ ≠ 0 := hφ.ne'
      have hsum0 : φ + Y ≠ 0 := hsum.ne'
      field_simp
    linarith
  rw [explicitFront_def, explicitFront_def]
  exact Real.sqrt_lt_sqrt (explicitFrontSq_nonneg hφ Y ht.le) hsq_lt

/-- Pointwise acceleration by hydration release: for `0 < φ`, `Y < 0`, and `0 < t`,
`explicitFront φ 0 t < explicitFront φ Y t`. -/
theorem explicitFront_gt_of_hydration_neg {φ Y t : ℝ} (hφ : 0 < φ) (hY : Y < 0) (ht : 0 < t) :
    explicitFront φ 0 t < explicitFront φ Y t := by
  have hsq_lt : explicitFrontSq φ 0 t < explicitFrontSq φ Y t := by
    rw [explicitFrontSq_of_hydration_zero hφ]
    by_cases hsum : φ + Y = 0
    · rw [explicitFrontSq_of_sum_eq_zero hsum]
      have hpos : 0 < t ^ 2 / (2 * φ) := div_pos (sq_pos_of_pos ht) (by positivity)
      linarith
    · rw [explicitFrontSq_of_sum_ne_zero hsum]
      have ha_ne : -(1 + Y / φ) * t ≠ 0 := by
        have h1 : 1 + Y / φ = (φ + Y) / φ := by field_simp [hφ.ne']
        rw [h1]
        exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hsum hφ.ne')) ht.ne'
      have hexp : -(1 + Y / φ) * t + 1 < Real.exp (-(1 + Y / φ) * t) :=
        Real.add_one_lt_exp ha_ne
      have hsub : 1 - Real.exp (-(1 + Y / φ) * t) < (1 + Y / φ) * t := by linarith
      have hcoeff : Y / (φ + Y) ^ 2 < 0 := div_neg_of_neg_of_pos hY (sq_pos_of_ne_zero hsum)
      have hmul : Y / (φ + Y) ^ 2 * ((1 + Y / φ) * t) <
          Y / (φ + Y) ^ 2 * (1 - Real.exp (-(1 + Y / φ) * t)) :=
        mul_lt_mul_of_neg_left hsub hcoeff
      have hid : t / (φ + Y) + Y / (φ + Y) ^ 2 * ((1 + Y / φ) * t) = t / φ := by
        have hφ0 : φ ≠ 0 := hφ.ne'
        field_simp
      linarith
  rw [explicitFront_def, explicitFront_def]
  exact Real.sqrt_lt_sqrt (explicitFrontSq_nonneg hφ 0 ht.le) hsq_lt

/-! ### Critical linear late-time regime (`φ > 0`, `φ + Y = 0`, `t → ∞`) -/

/-- Critical linear late-time asymptotics (Figure 1b and Conclusions): when `0 < φ` and
`φ + Y = 0` (`Y = -φ`), `explicitFront φ Y t / t → 1 / √(2 * φ)` as `t → ∞`. -/
theorem tendsto_explicitFront_div_id_atTop {φ Y : ℝ} (hφ : 0 < φ) (hsum : φ + Y = 0) :
    Tendsto (fun t ↦ explicitFront φ Y t / t) atTop (𝓝 (1 / Real.sqrt (2 * φ))) := by
  have hinv : Tendsto (fun t : ℝ ↦ 1 / (φ * t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hφ)
  have hlim_in : Tendsto (fun t : ℝ ↦ 1 / (φ * t) + 1 / (2 * φ)) atTop (𝓝 (0 + 1 / (2 * φ))) :=
    hinv.add tendsto_const_nhds
  rw [zero_add] at hlim_in
  have hlim : Tendsto (fun t : ℝ ↦ Real.sqrt (1 / (φ * t) + 1 / (2 * φ)))
      atTop (𝓝 (Real.sqrt (1 / (2 * φ)))) :=
    (Real.continuous_sqrt.continuousAt (x := 1 / (2 * φ))).tendsto.comp hlim_in
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [explicitFront_of_sum_eq_zero hsum]
  have ht_pos : 0 < t := ht
  have hsq : t / φ + t ^ 2 / (2 * φ) = (1 / (φ * t) + 1 / (2 * φ)) * t ^ 2 := by
    have hφ0 : φ ≠ 0 := hφ.ne'
    have ht0 : t ≠ 0 := ht_pos.ne'
    field_simp
  rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq ht_pos.le,
    mul_div_cancel_right₀ _ ht_pos.ne']

/-- Critical linear late-time asymptotics stated for any dimensionless solution `(s, p, Γ)`
with `0 < φ` and `φ + Y = 0`. -/
theorem tendsto_front_div_id_atTop_of_isDimensionlessSol {φ Y : ℝ} (hφ : 0 < φ)
    (hsum : φ + Y = 0) {s : ℝ → ℝ} {p Γ : ℝ → ℝ → ℝ} (h : IsDimensionlessSol φ Y s p Γ) :
    Tendsto (fun t ↦ s t / t) atTop (𝓝 (1 / Real.sqrt (2 * φ))) := by
  refine (tendsto_explicitFront_div_id_atTop hφ hsum).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [front_eq_explicitFront_of_isDimensionlessSol hφ h t ht]

/-! ### Supercritical exponential late-time regime (`φ > 0`, `φ + Y < 0`, `t → ∞`) -/

/-- Supercritical exponential late-time asymptotics (Figure 1b and Conclusions): when `0 < φ` and
`φ + Y < 0`, `explicitFront φ Y t / exp(-(1 + Y / φ) * t / 2) → √(-Y / (φ + Y) ^ 2)` as
`t → ∞`. -/
theorem tendsto_explicitFront_div_exp_atTop {φ Y : ℝ} (hφ : 0 < φ) (hsum : φ + Y < 0) :
    Tendsto (fun t ↦ explicitFront φ Y t / Real.exp (-(1 + Y / φ) * t / 2))
      atTop (𝓝 (Real.sqrt (-Y / (φ + Y) ^ 2))) := by
  let α : ℝ := -(1 + Y / φ)
  have hα : 0 < α := by
    have h1 : α = -(φ + Y) / φ := by
      dsimp only [α]
      field_simp [hφ.ne']
    rw [h1]
    exact div_pos (neg_pos.mpr hsum) hφ
  have hexp_neg : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hα))
  have hmul_exp : Tendsto (fun t : ℝ ↦ t * Real.exp (-α * t)) atTop (𝓝 0) := by
    have hpow := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hα)
    have hscaled := hpow.const_mul α⁻¹
    rw [mul_zero] at hscaled
    refine hscaled.congr fun t ↦ ?_
    simp only [Function.comp_apply, pow_one]
    rw [← neg_mul]
    calc α⁻¹ * (α * t * Real.exp (-α * t))
      _ = (α⁻¹ * α) * (t * Real.exp (-α * t)) := by ring
      _ = t * Real.exp (-α * t) := by rw [inv_mul_cancel₀ hα.ne', one_mul]
  have hterm1 : Tendsto (fun t : ℝ ↦ (1 / (φ + Y)) * (t * Real.exp (-α * t))) atTop (𝓝 0) := by
    simpa using hmul_exp.const_mul (1 / (φ + Y))
  have hterm2 : Tendsto (fun t : ℝ ↦ (Y / (φ + Y) ^ 2) * Real.exp (-α * t)) atTop (𝓝 0) := by
    simpa using hexp_neg.const_mul (Y / (φ + Y) ^ 2)
  have hsq_lim : Tendsto
      (fun t : ℝ ↦ -Y / (φ + Y) ^ 2 + (1 / (φ + Y)) * (t * Real.exp (-α * t)) +
        (Y / (φ + Y) ^ 2) * Real.exp (-α * t))
      atTop (𝓝 (-Y / (φ + Y) ^ 2 + 0 + 0)) :=
    (tendsto_const_nhds.add hterm1).add hterm2
  rw [add_zero, add_zero] at hsq_lim
  have hsqrt : Tendsto
      (fun t : ℝ ↦ Real.sqrt (-Y / (φ + Y) ^ 2 + (1 / (φ + Y)) * (t * Real.exp (-α * t)) +
        (Y / (φ + Y) ^ 2) * Real.exp (-α * t)))
      atTop (𝓝 (Real.sqrt (-Y / (φ + Y) ^ 2))) :=
    (Real.continuous_sqrt.continuousAt (x := -Y / (φ + Y) ^ 2)).tendsto.comp hsq_lim
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hexp_half_pos : 0 < Real.exp (-(1 + Y / φ) * t / 2) := Real.exp_pos _
  have hsq_eq : explicitFrontSq φ Y t =
      (-Y / (φ + Y) ^ 2 + (1 / (φ + Y)) * (t * Real.exp (-α * t)) +
        (Y / (φ + Y) ^ 2) * Real.exp (-α * t)) * Real.exp (-(1 + Y / φ) * t / 2) ^ 2 := by
    rw [explicitFrontSq_of_sum_ne_zero hsum.ne, ← Real.exp_nat_mul]
    have h2 : (2 : ℕ) * (-(1 + Y / φ) * t / 2) = α * t := by
      dsimp only [α]
      push_cast
      ring
    rw [h2]
    have hmul1 : Real.exp (-α * t) * Real.exp (α * t) = 1 := by
      rw [← Real.exp_add]
      simp
    calc t / (φ + Y) + Y / (φ + Y) ^ 2 * (1 - Real.exp (α * t))
      _ = -Y / (φ + Y) ^ 2 * Real.exp (α * t) + (1 / (φ + Y)) * t + Y / (φ + Y) ^ 2 := by ring
      _ = (-Y / (φ + Y) ^ 2 + (1 / (φ + Y)) * (t * Real.exp (-α * t)) +
            (Y / (φ + Y) ^ 2) * Real.exp (-α * t)) * Real.exp (α * t) := by
          calc -Y / (φ + Y) ^ 2 * Real.exp (α * t) + (1 / (φ + Y)) * t + Y / (φ + Y) ^ 2
            _ = -Y / (φ + Y) ^ 2 * Real.exp (α * t) +
                  (1 / (φ + Y)) * (t * (Real.exp (-α * t) * Real.exp (α * t))) +
                  (Y / (φ + Y) ^ 2) * (Real.exp (-α * t) * Real.exp (α * t)) := by
                rw [hmul1, mul_one, mul_one]
            _ = (-Y / (φ + Y) ^ 2 + (1 / (φ + Y)) * (t * Real.exp (-α * t)) +
                  (Y / (φ + Y) ^ 2) * Real.exp (-α * t)) * Real.exp (α * t) := by ring
  have hnonneg_base : 0 ≤ -Y / (φ + Y) ^ 2 + (1 / (φ + Y)) * (t * Real.exp (-α * t)) +
      (Y / (φ + Y) ^ 2) * Real.exp (-α * t) := by
    have hsq0 : 0 ≤ explicitFrontSq φ Y t := explicitFrontSq_nonneg hφ Y ht
    rw [hsq_eq] at hsq0
    exact nonneg_of_mul_nonneg_left hsq0 (sq_pos_of_pos hexp_half_pos)
  rw [explicitFront_def, hsq_eq, Real.sqrt_mul hnonneg_base,
    Real.sqrt_sq hexp_half_pos.le, mul_div_cancel_right₀ _ hexp_half_pos.ne']

/-- Supercritical exponential late-time asymptotics stated for any dimensionless solution
`(s, p, Γ)` with `0 < φ` and `φ + Y < 0`. -/
theorem tendsto_front_div_exp_atTop_of_isDimensionlessSol {φ Y : ℝ} (hφ : 0 < φ)
    (hsum : φ + Y < 0) {s : ℝ → ℝ} {p Γ : ℝ → ℝ → ℝ} (h : IsDimensionlessSol φ Y s p Γ) :
    Tendsto (fun t ↦ s t / Real.exp (-(1 + Y / φ) * t / 2))
      atTop (𝓝 (Real.sqrt (-Y / (φ + Y) ^ 2))) := by
  refine (tendsto_explicitFront_div_exp_atTop hφ hsum).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [front_eq_explicitFront_of_isDimensionlessSol hφ h t ht]

/-- Logarithmic growth rate `log(s(t)) / t → -(1 + Y / φ) / 2` in the supercritical regime
`0 < φ`, `φ + Y < 0` (Figure 1b). -/
theorem tendsto_log_explicitFront_div_id_atTop {φ Y : ℝ} (hφ : 0 < φ) (hsum : φ + Y < 0) :
    Tendsto (fun t ↦ Real.log (explicitFront φ Y t) / t)
      atTop (𝓝 (-(1 + Y / φ) / 2)) := by
  have hc_pos : 0 < Real.sqrt (-Y / (φ + Y) ^ 2) :=
    Real.sqrt_pos.mpr (div_pos (by linarith) (sq_pos_of_ne_zero hsum.ne))
  have hlog_quot : Tendsto
      (fun t ↦ Real.log (explicitFront φ Y t / Real.exp (-(1 + Y / φ) * t / 2)))
      atTop (𝓝 (Real.log (Real.sqrt (-Y / (φ + Y) ^ 2)))) :=
    (Real.continuousAt_log hc_pos.ne').tendsto.comp (tendsto_explicitFront_div_exp_atTop hφ hsum)
  have hdiv_t : Tendsto
      (fun t : ℝ ↦ Real.log (explicitFront φ Y t / Real.exp (-(1 + Y / φ) * t / 2)) / t)
      atTop (𝓝 0) :=
    hlog_quot.div_atTop tendsto_id
  have hlim : Tendsto
      (fun t : ℝ ↦ -(1 + Y / φ) / 2 +
        Real.log (explicitFront φ Y t / Real.exp (-(1 + Y / φ) * t / 2)) / t)
      atTop (𝓝 (-(1 + Y / φ) / 2 + 0)) :=
    tendsto_const_nhds.add hdiv_t
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hs_pos : 0 < explicitFront φ Y t := explicitFront_pos hφ Y ht
  rw [Real.log_div hs_pos.ne' (Real.exp_ne_zero _), Real.log_exp]
  have ht0 : t ≠ 0 := ht.ne'
  field_simp
  ring

end Papers.arxiv_2608_20189
