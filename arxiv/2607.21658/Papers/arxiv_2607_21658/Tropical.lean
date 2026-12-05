module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad F. Marashdeh, "A phase transition
   in the directional growth of lamplighter groups", arXiv:2607.21658 (v1),
   https://arxiv.org/abs/2607.21658v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21658.Constants
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Large-Lamp Tropical Limit and Growth Deficiency Asymptotics

Defines the piecewise-linear limiting profile `tropicalProfile β = min ((1 + |β|) / 3) (1 - |β|)`
and proves quantitative large-`r` asymptotics for `rho r`, `omega r`, `uCrit r`, `betaStar r`,
`betaBar r`, the uniform tropical convergence `I_r(β) / log r = T(β) + O(1 / log r)`, and the
unbounded growth deficiency
`log ω_r - log ρ_r = (1 / 6) log r + o(1) → ∞`.

## Main declarations

* `Papers.arxiv_2607_21658.tropicalProfile`,
  `Papers.arxiv_2607_21658.abs_tropicalProfile_sub_le`.
* `Papers.arxiv_2607_21658.rpow_third_lt_rho`,
  `Papers.arxiv_2607_21658.rho_lt_rpow_third_add`,
  `Papers.arxiv_2607_21658.rpow_half_lt_omega`,
  `Papers.arxiv_2607_21658.omega_lt_rpow_half_add_one`.
* `Papers.arxiv_2607_21658.betaStar_tendsto_half`,
  `Papers.arxiv_2607_21658.betaBar_tendsto_half`.
* `Papers.arxiv_2607_21658.exists_spectrum_div_log_sub_tropicalProfile_le`,
  `Papers.arxiv_2607_21658.sup_spectrum_div_log_sub_tropicalProfile_isBigO`.
* `Papers.arxiv_2607_21658.tendsto_log_omega_sub_log_rho_sub_sixth_log`,
  `Papers.arxiv_2607_21658.tendsto_log_omega_sub_log_rho_atTop`.

## Source correspondence

Corresponds to Corollary `\label{cor:gap}` (lines 134–135), Proposition `\label{prop:tropical}`
(lines 160–166), and the proof of Proposition `\label{prop:tropical}` (lines 413–421) of
`arXiv:2607.21658v1`.

## Formalization Notes

None for the results in this module.
-/

public section

open Filter Set
open scoped Topology Asymptotics

namespace Papers.arxiv_2607_21658

/-! ### 1. The Piecewise-Linear Tropical Profile -/

/-- The piecewise-linear tropical limiting profile
`T(β) = min ((1 + |β|) / 3) (1 - |β|)` on `ℝ`. -/
noncomputable def tropicalProfile (β : ℝ) : ℝ :=
  min ((1 + |β|) / 3) (1 - |β|)

/-- Definitional unfolding of `tropicalProfile`. -/
theorem tropicalProfile_def (β : ℝ) :
    tropicalProfile β = min ((1 + |β|) / 3) (1 - |β|) := by rfl

/-- `tropicalProfile` is an even function. -/
@[simp]
theorem tropicalProfile_neg (β : ℝ) : tropicalProfile (-β) = tropicalProfile β := by
  simp [tropicalProfile_def]

/-- `tropicalProfile 0 = 1 / 3`. -/
@[simp]
theorem tropicalProfile_zero : tropicalProfile 0 = 1 / 3 := by
  simp [tropicalProfile_def]
  norm_num

/-- `tropicalProfile 1 = 0`. -/
@[simp]
theorem tropicalProfile_one : tropicalProfile 1 = 0 := by
  simp [tropicalProfile_def]
  norm_num

/-- `tropicalProfile (1 / 2) = 1 / 2`. -/
theorem tropicalProfile_half : tropicalProfile (1 / 2) = 1 / 2 := by
  simp [tropicalProfile_def]
  norm_num

/-- On `|β| ≤ 1 / 2`, `tropicalProfile β = (1 + |β|) / 3`. -/
theorem tropicalProfile_of_abs_le_half {β : ℝ} (h : |β| ≤ 1 / 2) :
    tropicalProfile β = (1 + |β|) / 3 := by
  rw [tropicalProfile_def]
  exact min_eq_left (by linarith)

/-- On `1 / 2 ≤ |β|`, `tropicalProfile β = 1 - |β|`. -/
theorem tropicalProfile_of_half_le_abs {β : ℝ} (h : 1 / 2 ≤ |β|) :
    tropicalProfile β = 1 - |β| := by
  rw [tropicalProfile_def]
  exact min_eq_right (by linarith)

/-- `tropicalProfile β ≥ 0` for `β ∈ [-1, 1]`. -/
theorem tropicalProfile_nonneg {β : ℝ} (hβ : β ∈ Icc (-1 : ℝ) 1) :
    0 ≤ tropicalProfile β := by
  rw [tropicalProfile_def]
  have habs : |β| ≤ 1 := abs_le.mpr hβ
  exact le_min (by positivity) (by linarith)

/-- `tropicalProfile` is continuous everywhere on `ℝ`. -/
@[fun_prop]
theorem continuous_tropicalProfile : Continuous tropicalProfile := by
  have heq : tropicalProfile = fun β ↦ min ((1 + |β|) / 3) (1 - |β|) :=
    funext tropicalProfile_def
  rw [heq]
  fun_prop

private theorem abs_min_sub_min_le {a₁ b₁ a₂ b₂ d : ℝ}
    (ha : |a₁ - a₂| ≤ d) (hb : |b₁ - b₂| ≤ d) :
    |min a₁ b₁ - min a₂ b₂| ≤ d := by
  rw [abs_le] at ha hb ⊢
  constructor
  · rcases le_total a₁ b₁ with h₁ | h₁ <;>
      linarith [min_le_left a₂ b₂, min_le_right a₂ b₂, min_eq_left h₁, min_eq_right h₁]
  · rcases le_total a₂ b₂ with h₂ | h₂ <;>
      linarith [min_le_left a₁ b₁, min_le_right a₁ b₁, min_eq_left h₂, min_eq_right h₂]

/-- `tropicalProfile` is `1`-Lipschitz on `ℝ`. -/
theorem abs_tropicalProfile_sub_le (β₁ β₂ : ℝ) :
    |tropicalProfile β₁ - tropicalProfile β₂| ≤ |β₁ - β₂| := by
  rw [tropicalProfile_def, tropicalProfile_def]
  have h1 : |((1 + |β₁|) / 3) - ((1 + |β₂|) / 3)| ≤ |β₁ - β₂| := by
    have heq : (1 + |β₁|) / 3 - (1 + |β₂|) / 3 = (|β₁| - |β₂|) / 3 := by ring
    rw [heq, abs_div, show |(3 : ℝ)| = 3 by norm_num]
    have htri : abs (|β₁| - |β₂|) ≤ |β₁ - β₂| := abs_abs_sub_abs_le_abs_sub β₁ β₂
    have hnn : 0 ≤ abs (|β₁| - |β₂|) := abs_nonneg _
    linarith
  have h2 : |(1 - |β₁|) - (1 - |β₂|)| ≤ |β₁ - β₂| := by
    have heq : (1 - |β₁|) - (1 - |β₂|) = -(|β₁| - |β₂|) := by ring
    rw [heq, abs_neg]
    exact abs_abs_sub_abs_le_abs_sub β₁ β₂
  exact abs_min_sub_min_le h1 h2

/-! ### 2. Quantitative Bounds on `ρ_r` and `ω_r` -/

private theorem lt_of_cube_sub_lt {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : x ^ 3 - x < y ^ 3 - y) : x < y := by
  have hfac : (y ^ 3 - y) - (x ^ 3 - x) = (y - x) * (y ^ 2 + x * y + x ^ 2 - 1) := by ring
  have hpos : 0 < y ^ 2 + x * y + x ^ 2 - 1 := by nlinarith
  by_contra hle
  push Not at hle
  have hnonpos : (y - x) * (y ^ 2 + x * y + x ^ 2 - 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hpos.le
  linarith

/-- For every `r > 0`, `r ^ (1 / 3) < rho r`. -/
theorem rpow_third_lt_rho {r : ℝ} (hr : 0 < r) : r ^ (1 / 3 : ℝ) < rho r := by
  rcases le_or_gt r 1 with hr1 | hr1
  · exact (Real.rpow_le_one hr.le hr1 (by norm_num)).trans_lt (one_lt_rho hr)
  · have hge1 : 1 ≤ r ^ (1 / 3 : ℝ) := Real.one_le_rpow hr1.le (by norm_num)
    have hcube : (r ^ (1 / 3 : ℝ)) ^ 3 = r := by
      rw [← Real.rpow_mul_natCast hr.le]
      norm_num
    have hlt : (r ^ (1 / 3 : ℝ)) ^ 3 - r ^ (1 / 3 : ℝ) < rho r ^ 3 - rho r := by
      rw [hcube, rho_cube hr]
      have hpos : 0 < r ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hr _
      linarith
    exact lt_of_cube_sub_lt hge1 (one_lt_rho hr).le hlt

/-- For every `r > 0`, `rho r < r ^ (1 / 3) + r ^ (-1 / 3)`. -/
theorem rho_lt_rpow_third_add {r : ℝ} (hr : 0 < r) :
    rho r < r ^ (1 / 3 : ℝ) + r ^ (-1 / 3 : ℝ) := by
  set u : ℝ := r ^ (1 / 3 : ℝ)
  have hu : 0 < u := Real.rpow_pos_of_pos hr _
  have huinv : r ^ (-1 / 3 : ℝ) = u⁻¹ := by
    rw [show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by norm_num, Real.rpow_neg hr.le]
  have hcube : u ^ 3 = r := by
    change (r ^ (1 / 3 : ℝ)) ^ 3 = r
    rw [← Real.rpow_mul_natCast hr.le]
    norm_num
  have hge2 : 2 ≤ u + u⁻¹ := by
    have : u + u⁻¹ - 2 = (u - 1) ^ 2 / u := by field_simp [hu.ne']; ring
    linarith [div_nonneg (sq_nonneg (u - 1)) hu.le]
  have hz1 : 1 ≤ u + u⁻¹ := by linarith
  have hlt : rho r ^ 3 - rho r < (u + u⁻¹) ^ 3 - (u + u⁻¹) := by
    have hexp : (u + u⁻¹) ^ 3 - (u + u⁻¹) - r = 2 * u + 2 * u⁻¹ + (u⁻¹) ^ 3 := by
      rw [← hcube]
      field_simp [hu.ne']
      ring
    have hpos : 0 < 2 * u + 2 * u⁻¹ + (u⁻¹) ^ 3 := by positivity
    linarith [rho_cube hr]
  rw [huinv]
  exact lt_of_cube_sub_lt (one_lt_rho hr).le hz1 hlt

/-- For `r > 0`, `0 < log (rho r) - (1 / 3) * log r`. -/
theorem log_rho_sub_third_log_pos {r : ℝ} (hr : 0 < r) :
    0 < Real.log (rho r) - (1 / 3 : ℝ) * Real.log r := by
  have h1 : (1 / 3 : ℝ) * Real.log r = Real.log (r ^ (1 / 3 : ℝ)) := by
    rw [Real.log_rpow hr]
  rw [h1, sub_pos]
  exact Real.log_lt_log (Real.rpow_pos_of_pos hr _) (rpow_third_lt_rho hr)

/-- For `r > 0`, `log (rho r) - (1 / 3) * log r < r ^ (-2 / 3)`. -/
theorem log_rho_sub_third_log_lt {r : ℝ} (hr : 0 < r) :
    Real.log (rho r) - (1 / 3 : ℝ) * Real.log r < r ^ (-2 / 3 : ℝ) := by
  have hmul : r ^ (1 / 3 : ℝ) + r ^ (-1 / 3 : ℝ) =
      r ^ (1 / 3 : ℝ) * (1 + r ^ (-2 / 3 : ℝ)) := by
    rw [mul_add, mul_one, ← Real.rpow_add hr]
    norm_num
  have h1 : Real.log (rho r) < Real.log (r ^ (1 / 3 : ℝ) * (1 + r ^ (-2 / 3 : ℝ))) := by
    refine Real.log_lt_log (rho_pos hr) ?_
    rw [← hmul]
    exact rho_lt_rpow_third_add hr
  have hp1 : 0 < r ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hr _
  have hp2 : 0 < r ^ (-2 / 3 : ℝ) := Real.rpow_pos_of_pos hr _
  rw [Real.log_mul hp1.ne' (by positivity), Real.log_rpow hr] at h1
  have hlog : Real.log (1 + r ^ (-2 / 3 : ℝ)) ≤ r ^ (-2 / 3 : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + r ^ (-2 / 3 : ℝ))]
  linarith

/-- For every `r ≥ 0`, `r ^ (1 / 2) < omega r`. -/
theorem rpow_half_lt_omega {r : ℝ} (hr : 0 ≤ r) : r ^ (1 / 2 : ℝ) < omega r := by
  rw [omega_def, ← Real.sqrt_eq_rpow]
  have h1 : 2 * Real.sqrt r < Real.sqrt (1 + 4 * r) := by
    have h4 : 2 * Real.sqrt r = Real.sqrt (4 * r) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  linarith

/-- For every `r > 0`, `omega r < r ^ (1 / 2) + 1`. -/
theorem omega_lt_rpow_half_add_one {r : ℝ} (hr : 0 < r) :
    omega r < r ^ (1 / 2 : ℝ) + 1 := by
  rw [omega_def, ← Real.sqrt_eq_rpow]
  have h1 : Real.sqrt (1 + 4 * r) < 1 + 2 * Real.sqrt r := by
    have hsq : 1 + 4 * r < (1 + 2 * Real.sqrt r) ^ 2 := by
      have hs : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
      have hsp : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
      nlinarith
    exact (Real.sqrt_lt' (by positivity)).mpr hsq
  linarith

/-- For `r > 0`, `0 < log (omega r) - (1 / 2) * log r`. -/
theorem log_omega_sub_half_log_pos {r : ℝ} (hr : 0 < r) :
    0 < Real.log (omega r) - (1 / 2 : ℝ) * Real.log r := by
  rw [← Real.log_rpow hr, sub_pos]
  exact Real.log_lt_log (Real.rpow_pos_of_pos hr _) (rpow_half_lt_omega hr.le)

/-- For `r > 0`, `log (omega r) - (1 / 2) * log r < r ^ (-1 / 2)`. -/
theorem log_omega_sub_half_log_lt {r : ℝ} (hr : 0 < r) :
    Real.log (omega r) - (1 / 2 : ℝ) * Real.log r < r ^ (-1 / 2 : ℝ) := by
  have hmul : r ^ (1 / 2 : ℝ) + 1 = r ^ (1 / 2 : ℝ) * (1 + r ^ (-1 / 2 : ℝ)) := by
    rw [mul_add, mul_one, ← Real.rpow_add hr]
    norm_num
  have h1 : Real.log (omega r) < Real.log (r ^ (1 / 2 : ℝ) * (1 + r ^ (-1 / 2 : ℝ))) := by
    refine Real.log_lt_log (omega_pos hr) ?_
    rw [← hmul]
    exact omega_lt_rpow_half_add_one hr
  have hp1 : 0 < r ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hr _
  have hp2 : 0 < r ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos hr _
  rw [Real.log_mul hp1.ne' (by positivity), Real.log_rpow hr] at h1
  have hlog : Real.log (1 + r ^ (-1 / 2 : ℝ)) ≤ r ^ (-1 / 2 : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + r ^ (-1 / 2 : ℝ))]
  linarith

/-! ### 3. Asymptotics of `u_r`, `β*_r`, and `β̄_r` -/

/-- For `r ≥ 1`, `1 - uCrit r < 2 * r ^ (-2 / 3)`. -/
theorem one_sub_uCrit_lt {r : ℝ} (hr : 1 ≤ r) :
    1 - uCrit r < 2 * r ^ (-2 / 3 : ℝ) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rw [one_sub_uCrit hr0]
  have hlt1 : rho r / (r + rho r) < rho r / r :=
    div_lt_div_of_pos_left (rho_pos hr0) hr0 (by linarith [rho_pos hr0])
  have hlt2 : rho r / r < (r ^ (1 / 3 : ℝ) + r ^ (-1 / 3 : ℝ)) / r :=
    div_lt_div_of_pos_right (rho_lt_rpow_third_add hr0) hr0
  have heq : (r ^ (1 / 3 : ℝ) + r ^ (-1 / 3 : ℝ)) / r =
      r ^ (-2 / 3 : ℝ) + r ^ (-4 / 3 : ℝ) := by
    have h1 : r ^ (1 / 3 : ℝ) / r = r ^ (-2 / 3 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one r]
      rw [← Real.rpow_sub hr0]
      norm_num
    have h2 : r ^ (-1 / 3 : ℝ) / r = r ^ (-4 / 3 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one r]
      rw [← Real.rpow_sub hr0]
      norm_num
    rw [add_div, h1, h2]
  have hle : r ^ (-4 / 3 : ℝ) ≤ r ^ (-2 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  linarith

/-- For `r ≥ 1`, `betaStar r - 1 / 2 < r ^ (-2 / 3)`. -/
theorem betaStar_sub_half_lt {r : ℝ} (hr : 1 ≤ r) :
    betaStar r - 1 / 2 < r ^ (-2 / 3 : ℝ) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rw [betaStar_def]
  have hu0 : 0 < uCrit r := uCrit_pos hr0
  have hden : 0 < 2 * (1 + uCrit r) := by linarith
  have heq : 1 / (1 + uCrit r) - 1 / 2 = (1 - uCrit r) / (2 * (1 + uCrit r)) := by
    field_simp [hden.ne']
    ring
  rw [heq]
  have h1 : (1 - uCrit r) / (2 * (1 + uCrit r)) < (1 - uCrit r) / 2 := by
    refine div_lt_div_of_pos_left (sub_pos.mpr (uCrit_lt_one hr0)) (by norm_num) ?_
    linarith
  linarith [one_sub_uCrit_lt hr]

/-- `betaStar r - 1 / 2 = O(r ^ (-2 / 3))` as `r → ∞`. -/
theorem betaStar_sub_half_isBigO :
    (fun r : ℝ ↦ betaStar r - 1 / 2) =O[atTop] (fun r : ℝ ↦ r ^ (-2 / 3 : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hpos : 0 < betaStar r - 1 / 2 := sub_pos.mpr (half_lt_betaStar hr0)
  have hpow : 0 ≤ r ^ (-2 / 3 : ℝ) := Real.rpow_nonneg hr0.le _
  rw [Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg hpow, one_mul]
  exact (betaStar_sub_half_lt hr).le

/-- `betaStar r → 1 / 2` as `r → ∞`. -/
theorem betaStar_tendsto_half : Tendsto betaStar atTop (𝓝 (1 / 2 : ℝ)) := by
  have ht : Tendsto (fun r : ℝ ↦ r ^ (-2 / 3 : ℝ)) atTop (𝓝 0) := by
    simpa [neg_div] using tendsto_rpow_neg_atTop (y := (2 / 3 : ℝ)) (by norm_num)
  have h0 : Tendsto (fun r : ℝ ↦ betaStar r - 1 / 2) atTop (𝓝 0) :=
    betaStar_sub_half_isBigO.trans_tendsto ht
  simpa using h0.add_const (1 / 2 : ℝ)

/-- For `r > 0`, `0 < betaBar r - 1 / 2`. -/
theorem betaBar_sub_half_pos {r : ℝ} (hr : 0 < r) : 0 < betaBar r - 1 / 2 := by
  linarith [half_lt_betaStar hr, betaStar_lt_betaBar hr]

/-- For `r ≥ 1`, `betaBar r - 1 / 2 < r ^ (-1 / 2) / 4`. -/
theorem betaBar_sub_half_lt {r : ℝ} (hr : 1 ≤ r) :
    betaBar r - 1 / 2 < r ^ (-1 / 2 : ℝ) / 4 := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rw [betaBar_eq_omega_div hr0]
  have hω : 1 < omega r := one_lt_omega hr0
  have h2 : 0 < 2 * omega r - 1 := by linarith
  have heq : omega r / (2 * omega r - 1) - 1 / 2 = 1 / (2 * (2 * omega r - 1)) := by
    rw [div_sub_div _ _ h2.ne' two_ne_zero]
    ring
  rw [heq]
  have hlow : 2 * r ^ (1 / 2 : ℝ) < 2 * omega r - 1 := by
    have hrw := rpow_half_lt_omega hr0.le
    rw [omega_def, ← Real.sqrt_eq_rpow] at hrw ⊢
    have h1 : 2 * Real.sqrt r < Real.sqrt (1 + 4 * r) := by
      have h4 : 2 * Real.sqrt r = Real.sqrt (4 * r) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [h4]
      exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
    linarith [two_mul_omega_sub_one r]
  have hpos : 0 < r ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hr0 _
  have hdiv : 1 / (2 * (2 * omega r - 1)) < 1 / (4 * r ^ (1 / 2 : ℝ)) := by
    refine div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
  have hpow : 1 / (4 * r ^ (1 / 2 : ℝ)) = r ^ (-1 / 2 : ℝ) / 4 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hr0.le]
    ring
  linarith

/-- `betaBar r - 1 / 2 = O(r ^ (-1 / 2))` as `r → ∞`. -/
theorem betaBar_sub_half_isBigO :
    (fun r : ℝ ↦ betaBar r - 1 / 2) =O[atTop] (fun r : ℝ ↦ r ^ (-1 / 2 : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1 / 4, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hpos : 0 < betaBar r - 1 / 2 := betaBar_sub_half_pos hr0
  have hpow : 0 ≤ r ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hr0.le _
  rw [Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg hpow]
  linarith [betaBar_sub_half_lt hr]

/-- `betaBar r → 1 / 2` as `r → ∞`. -/
theorem betaBar_tendsto_half : Tendsto betaBar atTop (𝓝 (1 / 2 : ℝ)) := by
  have ht : Tendsto (fun r : ℝ ↦ r ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa [neg_div] using tendsto_rpow_neg_atTop (y := (1 / 2 : ℝ)) (by norm_num)
  have h0 : Tendsto (fun r : ℝ ↦ betaBar r - 1 / 2) atTop (𝓝 0) :=
    betaBar_sub_half_isBigO.trans_tendsto ht
  simpa using h0.add_const (1 / 2 : ℝ)

/-! ### 4. Uniform Tropical Convergence -/

private theorem rpow_neg_two_thirds_lt_div_log {r : ℝ} (hr : 1 < r) :
    r ^ (-2 / 3 : ℝ) < (3 / 2 : ℝ) / Real.log r := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hlog_pos : 0 < Real.log r := Real.log_pos hr
  have hp : 0 < r ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hr0 _
  have h1 : (2 / 3 : ℝ) * Real.log r < r ^ (2 / 3 : ℝ) := by
    rw [← Real.log_rpow hr0]
    linarith [Real.log_le_sub_one_of_pos hp]
  have h2 : r ^ (-2 / 3 : ℝ) = (r ^ (2 / 3 : ℝ))⁻¹ := by
    rw [show (-2 / 3 : ℝ) = -(2 / 3 : ℝ) by norm_num, Real.rpow_neg hr0.le]
  rw [h2, lt_div_iff₀ hlog_pos, inv_mul_lt_iff₀ hp]
  linarith

/-- Explicit uniform tropical error bound: for all `r > 1` and `β ∈ [-1, 1]`,
`|I_r(β) / log r - T(β)| ≤ 4 / log r`. -/
theorem spectrum_div_log_sub_tropicalProfile_le {r β : ℝ} (hr : 1 < r)
    (hβ : β ∈ Icc (-1 : ℝ) 1) :
    |spectrum r β / Real.log r - tropicalProfile β| ≤ 4 / Real.log r := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hlog : 0 < Real.log r := Real.log_pos hr
  have ha_le1 : |β| ≤ 1 := abs_le.mpr hβ
  have ha_nonneg : 0 ≤ |β| := abs_nonneg β
  have hrho_pos := log_rho_sub_third_log_pos hr0
  have hrho_lt := log_rho_sub_third_log_lt hr0
  have hrpow_le1 : r ^ (-2 / 3 : ℝ) ≤ 1 := by
    rw [show (-2 / 3 : ℝ) = -(2 / 3 : ℝ) by norm_num, Real.rpow_neg hr0.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hr.le (by norm_num))
  rcases le_or_gt (betaStar r) |β| with hball | hsub
  · have ha_half : 1 / 2 ≤ |β| := (half_lt_betaStar hr0).le.trans hball
    have ha_pos : 0 < |β| := lt_of_lt_of_le (by norm_num) ha_half
    rw [spectrum_of_betaStar_le_abs hr0 hball, tropicalProfile_of_half_le_abs ha_half,
      lampEntropy_def]
    set u : ℝ := (1 - |β|) / |β|
    have hu0 : 0 ≤ u := div_nonneg (by linarith) ha_pos.le
    have hu1 : u ≤ 1 := (div_le_one ha_pos).mpr (by linarith)
    have hmul : |β| * (Real.binEntropy u + u * Real.log r) / Real.log r - (1 - |β|) =
        |β| * Real.binEntropy u / Real.log r := by
      have hu_eq : |β| * u = 1 - |β| := mul_div_cancel₀ _ ha_pos.ne'
      rw [div_sub' hlog.ne']
      congr 1
      linear_combination Real.log r * hu_eq
    rw [hmul, abs_of_nonneg (div_nonneg (mul_nonneg ha_nonneg (Real.binEntropy_nonneg hu0 hu1))
      hlog.le)]
    refine div_le_div_of_nonneg_right ?_ hlog.le
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      |β| * Real.binEntropy u ≤ 1 * Real.log 2 :=
        mul_le_mul ha_le1 Real.binEntropy_le_log_two (Real.binEntropy_nonneg hu0 hu1) zero_le_one
      _ ≤ 4 := by linarith
  · rw [spectrum_of_abs_le hsub.le]
    have hsub_rho :
        |(1 + |β|) * Real.log (rho r) / Real.log r - (1 + |β|) / 3| ≤ 2 / Real.log r := by
      have heq : (1 + |β|) * Real.log (rho r) / Real.log r - (1 + |β|) / 3 =
          (1 + |β|) * (Real.log (rho r) - (1 / 3 : ℝ) * Real.log r) / Real.log r := by
        rw [div_sub_div _ _ hlog.ne' (by norm_num : (3 : ℝ) ≠ 0)]
        ring
      rw [heq, abs_of_nonneg (div_nonneg (mul_nonneg (by linarith) hrho_pos.le) hlog.le)]
      refine div_le_div_of_nonneg_right ?_ hlog.le
      nlinarith
    rcases le_or_gt |β| (1 / 2) with hle | hgt
    · rw [tropicalProfile_of_abs_le_half hle]
      exact hsub_rho.trans (div_le_div_of_nonneg_right (by norm_num) hlog.le)
    · rw [tropicalProfile_of_half_le_abs hgt.le]
      have htri :
          |(1 + |β|) * Real.log (rho r) / Real.log r - (1 - |β|)| ≤
            |(1 + |β|) * Real.log (rho r) / Real.log r - (1 + |β|) / 3| +
              |(1 + |β|) / 3 - (1 - |β|)| := abs_sub_le _ _ _
      have hgap : |(1 + |β|) / 3 - (1 - |β|)| < 2 / Real.log r := by
        have heq : (1 + |β|) / 3 - (1 - |β|) = (4 / 3 : ℝ) * (|β| - 1 / 2) := by ring
        rw [heq, abs_of_nonneg (mul_nonneg (by norm_num) (by linarith))]
        have hbt : |β| - 1 / 2 < r ^ (-2 / 3 : ℝ) := by linarith [betaStar_sub_half_lt hr.le]
        have hlt := rpow_neg_two_thirds_lt_div_log hr
        calc
          (4 / 3 : ℝ) * (|β| - 1 / 2) < (4 / 3 : ℝ) * r ^ (-2 / 3 : ℝ) := by linarith
          _ < (4 / 3 : ℝ) * ((3 / 2 : ℝ) / Real.log r) := by linarith
          _ = 2 / Real.log r := by ring
      have hsum : (2 : ℝ) / Real.log r + 2 / Real.log r = 4 / Real.log r := by ring
      linarith

/-- Proposition `\label{prop:tropical}` (uniform bound): there exists `C > 0` such that
eventually as `r → ∞`, `|I_r(β) / log r - T(β)| ≤ C / log r` for all `β ∈ [-1, 1]`. -/
theorem exists_spectrum_div_log_sub_tropicalProfile_le :
    ∃ C > 0, ∀ᶠ r in atTop, ∀ β ∈ Icc (-1 : ℝ) 1,
      |spectrum r β / Real.log r - tropicalProfile β| ≤ C / Real.log r := by
  refine ⟨4, by norm_num, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr β hβ
  exact spectrum_div_log_sub_tropicalProfile_le hr hβ

/-- Proposition `\label{prop:tropical}` (big-O supremum form):
`sup_{β ∈ [-1, 1]} |I_r(β) / log r - T(β)| = O(1 / log r)` as `r → ∞`. -/
theorem sup_spectrum_div_log_sub_tropicalProfile_isBigO :
    (fun r : ℝ ↦ ⨆ β ∈ Icc (-1 : ℝ) 1,
      |spectrum r β / Real.log r - tropicalProfile β|) =O[atTop] (fun r ↦ 1 / Real.log r) := by
  refine Asymptotics.isBigO_iff.mpr ⟨4, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
  have hlog : 0 < Real.log r := Real.log_pos hr
  have hinner : ∀ β,
      (⨆ (_ : β ∈ Icc (-1 : ℝ) 1), |spectrum r β / Real.log r - tropicalProfile β|) ≤
        4 / Real.log r := by
    intro β
    by_cases hβ : β ∈ Icc (-1 : ℝ) 1
    · have : Nonempty (β ∈ Icc (-1 : ℝ) 1) := ⟨hβ⟩
      rw [ciSup_const]
      exact spectrum_div_log_sub_tropicalProfile_le hr hβ
    · have hempty :
          (range fun (_ : β ∈ Icc (-1 : ℝ) 1) ↦
            |spectrum r β / Real.log r - tropicalProfile β|) = ∅ :=
        range_eq_empty_iff.mpr ⟨hβ⟩
      rw [iSup, hempty, Real.sSup_empty]
      positivity
  have hsup : (⨆ β ∈ Icc (-1 : ℝ) 1, |spectrum r β / Real.log r - tropicalProfile β|) ≤
      4 / Real.log r := ciSup_le hinner
  have hbdd : BddAbove (range fun β : ℝ ↦
      ⨆ (_ : β ∈ Icc (-1 : ℝ) 1), |spectrum r β / Real.log r - tropicalProfile β|) :=
    ⟨4 / Real.log r, forall_mem_range.mpr hinner⟩
  have hnonneg : 0 ≤ ⨆ β ∈ Icc (-1 : ℝ) 1,
      |spectrum r β / Real.log r - tropicalProfile β| := by
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    have hle0 : (0 : ℝ) ≤ ⨆ (_ : (0 : ℝ) ∈ Icc (-1 : ℝ) 1),
        |spectrum r 0 / Real.log r - tropicalProfile 0| := by
      have : Nonempty ((0 : ℝ) ∈ Icc (-1 : ℝ) 1) := ⟨h0⟩
      rw [ciSup_const]
      exact abs_nonneg _
    exact hle0.trans (le_ciSup hbdd 0)
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (one_div_nonneg.mpr hlog.le),
    show 4 * (1 / Real.log r) = 4 / Real.log r by ring]
  exact hsup

/-! ### 5. Large-`r` Growth Deficiency Asymptotics -/

/-- Corollary `\label{cor:gap}`: `log ω_r - log ρ_r - (1 / 6) log r → 0` as `r → ∞`. -/
theorem tendsto_log_omega_sub_log_rho_sub_sixth_log :
    Tendsto (fun r : ℝ ↦ Real.log (omega r) - Real.log (rho r) - (1 / 6 : ℝ) * Real.log r)
      atTop (𝓝 0) := by
  have hg : Tendsto (fun r : ℝ ↦ -(r ^ (-2 / 3 : ℝ))) atTop (𝓝 0) := by
    simpa [neg_div] using (tendsto_rpow_neg_atTop (y := (2 / 3 : ℝ)) (by norm_num)).neg
  have hh : Tendsto (fun r : ℝ ↦ r ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa [neg_div] using tendsto_rpow_neg_atTop (y := (1 / 2 : ℝ)) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg hh ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have h1 := log_omega_sub_half_log_pos hr
    have h2 := log_rho_sub_third_log_lt hr
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have h1 := log_omega_sub_half_log_lt hr
    have h2 := log_rho_sub_third_log_pos hr
    linarith

/-- Corollary `\label{cor:gap}`: the growth deficiency `log ω_r - log ρ_r` is unbounded (`→ ∞`)
as `r → ∞`. -/
theorem tendsto_log_omega_sub_log_rho_atTop :
    Tendsto (fun r : ℝ ↦ Real.log (omega r) - Real.log (rho r)) atTop atTop := by
  have heq : (fun r : ℝ ↦ Real.log (omega r) - Real.log (rho r)) =
      fun r : ℝ ↦
        (Real.log (omega r) - Real.log (rho r) - (1 / 6 : ℝ) * Real.log r) +
          (1 / 6 : ℝ) * Real.log r := by
    ext r
    ring
  rw [heq]
  have hlog : Tendsto (fun r : ℝ ↦ (1 / 6 : ℝ) * Real.log r) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) Real.tendsto_log_atTop
  exact Filter.Tendsto.add_atTop tendsto_log_omega_sub_log_rho_sub_sixth_log hlog

end Papers.arxiv_2607_21658
