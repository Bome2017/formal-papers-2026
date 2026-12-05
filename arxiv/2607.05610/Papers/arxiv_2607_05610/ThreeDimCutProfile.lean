/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Edoardo Proietti Lippi,
   Caterina Sportelli, Enrico Valdinoci, "A free boundary analysis of tumor invasion driven by
   angiogenesis", arXiv:2607.05610, https://arxiv.org/abs/2607.05610, DOI:
   https://doi.org/10.1016/j.nonrwa.2026.104782. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05610.ThreeDim
public import Papers.arxiv_2607_05610.VolumeIdentity

/-!
# Spatial Cutoff Test Profiles and Weak Parabolic Bounds for 3D Solutions

Constructs `C^{1,1}` boundary-cutoff spatial test profiles `r ↦ cutProfile a ρ c r` approximating
`r^2` on `[a, c]` while vanishing at both endpoints, together with weak parabolic
integration-by-parts identities, endpoint tail estimates, and spatial gradient flux bounds for the
extracted radial profile of classical three-dimensional solutions.

## Main declarations

* `Papers.arxiv_2607_05610.cutProfile`,
  `Papers.arxiv_2607_05610.cutProfileDeriv`,
  `Papers.arxiv_2607_05610.cutProfileDeriv2`: `C^{1,1}` boundary-cutoff spatial weight matching
  `r^2` away from `(a, a + ρ)` and `(c - ρ, c)` and vanishing at `a` and `c`.
* `Papers.arxiv_2607_05610.weak_ibp_cutProfile_3D`,
  `Papers.arxiv_2607_05610.cutProfile_spatial_lower_3D`: weak parabolic identity and single-time
  spatial flux lower bound for `extractedRadialProfile U`.
* `Papers.arxiv_2607_05610.cutProfile_slice_sub_le`,
  `Papers.arxiv_2607_05610.cutProfile_endpoint_tail_est`: uniform `L^1` stability under moving
  right endpoint and boundary-layer approximation bounds against `\int r^2 (v(r) - \overline u) dr`.

## Source correspondence

* **Section 6 (`JULY_31.tex`, `arXiv:2607.05610v2`)**: three-dimensional weak volume-identity
  localization supporting `\eqref{vycgiuobhIJNPCKL}` and Theorem `\label{main2}` (Theorem 1.5).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ContDiff

namespace Papers.arxiv_2607_05610

private def tailCube (t : ℝ) : ℝ := max 0 (1 - t) ^ 3

private theorem tailCube_nonneg (t : ℝ) : 0 ≤ tailCube t := pow_nonneg (le_max_left 0 _) 3

private theorem tailCube_eq_cube {t : ℝ} (ht1 : t ≤ 1) : tailCube t = (1 - t) ^ 3 := by
  unfold tailCube; rw [max_eq_right (sub_nonneg.mpr ht1)]

private theorem tailCube_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : tailCube t = 0 := by
  unfold tailCube; rw [max_eq_left (sub_nonpos.mpr ht)]; norm_num

private theorem tailCube_le_one_nonneg {t : ℝ} (ht : 0 ≤ t) : tailCube t ≤ 1 := by
  by_cases ht1 : t ≤ 1
  · rw [tailCube_eq_cube ht1]; exact pow_le_one₀ (by linarith) (by linarith)
  · rw [tailCube_zero_of_one_le (le_of_not_ge ht1)]; norm_num

private theorem tailCube_antitone {x y : ℝ} (hxy : x ≤ y) : tailCube y ≤ tailCube x :=
  pow_le_pow_left₀ (le_max_left 0 _) (max_le_max_left 0 (sub_le_sub_left hxy 1)) 3

private theorem tailCube_sub_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    tailCube x - tailCube y ≤ 3 * (y - x) := by
  rcases le_or_gt x 1 with hx1 | hx1
  · rcases le_or_gt y 1 with hy1 | hy1
    · rw [tailCube_eq_cube hx1, tailCube_eq_cube hy1]
      have hfac : (1 - x) ^ 3 - (1 - y) ^ 3 =
          (y - x) * ((1 - x) ^ 2 + (1 - x) * (1 - y) + (1 - y) ^ 2) := by ring
      have hsum : (1 - x) ^ 2 + (1 - x) * (1 - y) + (1 - y) ^ 2 ≤ 3 := by
        nlinarith [sq_nonneg (1 - x), sq_nonneg (1 - y)]
      rw [hfac]; nlinarith
    · rw [tailCube_eq_cube hx1, tailCube_zero_of_one_le hy1.le]; nlinarith [sq_nonneg (1 - x)]
  · rw [tailCube_zero_of_one_le hx1.le, tailCube_zero_of_one_le (hx1.le.trans hxy)]; linarith

private theorem hasDerivAt_max_sub_pow {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ max 0 (1 - x) ^ (n + 1)) (-((n + 1 : ℝ)) * max 0 (1 - t) ^ n) t := by
  have hp : ∀ x : ℝ, HasDerivAt (fun z : ℝ ↦ (1 - z) ^ (n + 1))
      (-((n + 1 : ℝ)) * (1 - x) ^ n) x := fun x ↦ by
    have h := ((hasDerivAt_id' x).const_sub 1).pow (n + 1)
    simp only [Nat.add_one_sub_one] at h; exact h.congr_deriv (by push_cast; ring)
  rcases lt_trichotomy t 1 with hlt | rfl | hgt
  · rw [max_eq_right (sub_nonneg.mpr hlt.le)]
    refine (hp t).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with x hx; rw [max_eq_right (sub_nonneg.mpr hx.le)]
  · rw [sub_self, max_self, zero_pow (by omega), mul_zero]
    have h1 : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ (n + 1)) 0 1 := by
      simpa [sub_self, zero_pow (by omega : n ≠ 0)] using hp 1
    have hL : HasDerivWithinAt (fun x : ℝ ↦ max 0 (1 - x) ^ (n + 1)) 0 (Iic 1) 1 :=
      h1.hasDerivWithinAt.congr (fun x hx ↦ by rw [max_eq_right (sub_nonneg.mpr hx)])
        (by rw [sub_self, max_self, zero_pow (Nat.succ_ne_zero n)])
    have hR : HasDerivWithinAt (fun x : ℝ ↦ max 0 (1 - x) ^ (n + 1)) 0 (Ici 1) 1 :=
      (hasDerivAt_const 1 (0 : ℝ)).hasDerivWithinAt.congr
        (fun x hx ↦ by rw [max_eq_left (sub_nonpos.mpr hx), zero_pow (Nat.succ_ne_zero n)])
        (by rw [sub_self, max_self, zero_pow (Nat.succ_ne_zero n)])
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (1 : ℝ))]; exact hL.union hR
  · rw [max_eq_left (sub_nonpos.mpr hgt.le), zero_pow (by omega), mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with x hx
    rw [max_eq_left (sub_nonpos.mpr hx.le), zero_pow (Nat.succ_ne_zero n)]

/-- Smooth `C^{1,1}` spatial cutoff weight coinciding with `r^2` on `[a + ρ, c - ρ]` and vanishing
at both endpoints `r = a` and `r = c`. -/
def cutProfile (a ρ c r : ℝ) : ℝ :=
  r ^ 2 - a ^ 2 * tailCube ((r - a) / ρ) - c ^ 2 * tailCube ((c - r) / ρ)

/-- Explicit formula for `cutProfile`. -/
theorem cutProfile_def (a ρ c r : ℝ) :
    cutProfile a ρ c r =
      r ^ 2 - a ^ 2 * max 0 (1 - (r - a) / ρ) ^ 3 - c ^ 2 * max 0 (1 - (c - r) / ρ) ^ 3 := by
  unfold cutProfile tailCube; rfl

/-- First spatial derivative of `cutProfile a ρ c`. -/
def cutProfileDeriv (a ρ c r : ℝ) : ℝ :=
  2 * r + 3 * (a ^ 2 / ρ) * max 0 (1 - (r - a) / ρ) ^ 2 -
    3 * (c ^ 2 / ρ) * max 0 (1 - (c - r) / ρ) ^ 2

/-- Explicit formula for `cutProfileDeriv`. -/
theorem cutProfileDeriv_def (a ρ c r : ℝ) :
    cutProfileDeriv a ρ c r =
      2 * r + 3 * (a ^ 2 / ρ) * max 0 (1 - (r - a) / ρ) ^ 2 -
        3 * (c ^ 2 / ρ) * max 0 (1 - (c - r) / ρ) ^ 2 := by
  unfold cutProfileDeriv; rfl

/-- Weak second spatial derivative of `cutProfile a ρ c`. -/
def cutProfileDeriv2 (a ρ c r : ℝ) : ℝ :=
  2 - 6 * (a ^ 2 / ρ ^ 2) * max 0 (1 - (r - a) / ρ) -
    6 * (c ^ 2 / ρ ^ 2) * max 0 (1 - (c - r) / ρ)

/-- Explicit formula for `cutProfileDeriv2`. -/
theorem cutProfileDeriv2_def (a ρ c r : ℝ) :
    cutProfileDeriv2 a ρ c r =
      2 - 6 * (a ^ 2 / ρ ^ 2) * max 0 (1 - (r - a) / ρ) -
        6 * (c ^ 2 / ρ ^ 2) * max 0 (1 - (c - r) / ρ) := by
  unfold cutProfileDeriv2; rfl

/-- Global continuity of `cutProfile a ρ c`. -/
theorem continuous_cutProfile (a ρ c : ℝ) : Continuous (cutProfile a ρ c) := by
  unfold cutProfile tailCube; fun_prop

/-- Global continuity of `cutProfileDeriv a ρ c`. -/
theorem continuous_cutProfileDeriv (a ρ c : ℝ) : Continuous (cutProfileDeriv a ρ c) := by
  unfold cutProfileDeriv; fun_prop

/-- Global continuity of `cutProfileDeriv2 a ρ c`. -/
theorem continuous_cutProfileDeriv2 (a ρ c : ℝ) : Continuous (cutProfileDeriv2 a ρ c) := by
  unfold cutProfileDeriv2; fun_prop

private theorem cutProfile_properties {a ρ c : ℝ} (hρ : 0 < ρ) (hac : a + 2 * ρ ≤ c) :
    (∀ r, HasDerivAt (cutProfile a ρ c) (cutProfileDeriv a ρ c r) r) ∧
      (∀ r, HasDerivAt (cutProfileDeriv a ρ c) (cutProfileDeriv2 a ρ c r) r) ∧
      cutProfile a ρ c a = 0 ∧ cutProfile a ρ c c = 0 ∧
      cutProfileDeriv a ρ c a = 2 * a + 3 * a ^ 2 / ρ ∧
      cutProfileDeriv a ρ c c = 2 * c - 3 * c ^ 2 / ρ := by
  have hd1 : ∀ r, HasDerivAt (cutProfile a ρ c) (cutProfileDeriv a ρ c r) r := fun r ↦ by
    have hL := (hasDerivAt_max_sub_pow (n := 2) (by omega) ((r - a) / ρ)).comp r
      (((hasDerivAt_id' r).sub_const a).div_const ρ)
    have hR := (hasDerivAt_max_sub_pow (n := 2) (by omega) ((c - r) / ρ)).comp r
      (((hasDerivAt_id' r).const_sub c).div_const ρ)
    change HasDerivAt (fun x ↦ x ^ 2 - a ^ 2 * max 0 (1 - (x - a) / ρ) ^ 3 -
      c ^ 2 * max 0 (1 - (c - x) / ρ) ^ 3) _ r
    refine (((hasDerivAt_pow 2 r).sub (hL.const_mul (a ^ 2))).sub
      (hR.const_mul (c ^ 2))).congr_deriv ?_
    dsimp only [cutProfileDeriv]; norm_num; field_simp [hρ.ne']; ring
  have hd2 : ∀ r, HasDerivAt (cutProfileDeriv a ρ c) (cutProfileDeriv2 a ρ c r) r := fun r ↦ by
    have hL := (hasDerivAt_max_sub_pow (n := 1) le_rfl ((r - a) / ρ)).comp r
      (((hasDerivAt_id' r).sub_const a).div_const ρ)
    have hR := (hasDerivAt_max_sub_pow (n := 1) le_rfl ((c - r) / ρ)).comp r
      (((hasDerivAt_id' r).const_sub c).div_const ρ)
    change HasDerivAt (fun x ↦ 2 * x + 3 * (a ^ 2 / ρ) * max 0 (1 - (x - a) / ρ) ^ 2 -
      3 * (c ^ 2 / ρ) * max 0 (1 - (c - x) / ρ) ^ 2) _ r
    refine ((((hasDerivAt_id' r).const_mul 2).add (hL.const_mul (3 * (a ^ 2 / ρ)))).sub
      (hR.const_mul (3 * (c ^ 2 / ρ)))).congr_deriv ?_
    dsimp only [cutProfileDeriv2]; norm_num; field_simp [hρ.ne']; ring
  have hge1 : 1 ≤ (c - a) / ρ := (one_le_div hρ).mpr (by linarith)
  refine ⟨hd1, hd2, ?_, ?_, ?_, ?_⟩
  · unfold cutProfile
    rw [sub_self, zero_div, tailCube_eq_cube zero_le_one, tailCube_zero_of_one_le hge1]; ring
  · unfold cutProfile
    rw [sub_self, zero_div, tailCube_eq_cube zero_le_one, tailCube_zero_of_one_le hge1]; ring
  · unfold cutProfileDeriv
    rw [sub_self, zero_div, sub_zero, max_eq_right zero_le_one,
      max_eq_left (sub_nonpos.mpr hge1)]; ring
  · unfold cutProfileDeriv
    rw [sub_self, zero_div, sub_zero, max_eq_right zero_le_one,
      max_eq_left (sub_nonpos.mpr hge1)]; ring

/-- Pointwise upper bound `cutProfile a ρ c r ≤ r^2`. -/
theorem cutProfile_le_sq (a ρ c r : ℝ) : cutProfile a ρ c r ≤ r ^ 2 := by
  unfold cutProfile
  nlinarith [sq_nonneg a, sq_nonneg c, tailCube_nonneg ((r - a) / ρ), tailCube_nonneg ((c - r) / ρ)]

/-- Pointwise nonnegativity `0 ≤ cutProfile a ρ c r` on `[a, c]` when `0 ≤ a` and
`a + 2 * ρ ≤ c`. -/
theorem cutProfile_nonneg {a ρ c : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ) (hac : a + 2 * ρ ≤ c)
    {r : ℝ} (hr : r ∈ Icc a c) : 0 ≤ cutProfile a ρ c r := by
  unfold cutProfile
  by_cases hrl : r ≤ a + ρ
  · rw [tailCube_zero_of_one_le (t := (c - r) / ρ) ((one_le_div hρ).mpr (by linarith)),
      mul_zero, sub_zero]
    have hL1 := tailCube_le_one_nonneg (div_nonneg (sub_nonneg.mpr hr.1) hρ.le)
    nlinarith [sq_nonneg a, show a ^ 2 ≤ r ^ 2 by nlinarith [hr.1]]
  · push Not at hrl
    rw [tailCube_zero_of_one_le (t := (r - a) / ρ) ((one_le_div hρ).mpr (by linarith)),
      mul_zero, sub_zero]
    by_cases hrr : c - ρ ≤ r
    · have hu0 : 0 ≤ (c - r) / ρ := div_nonneg (sub_nonneg.mpr hr.2) hρ.le
      have hu1 : (c - r) / ρ ≤ 1 := (div_le_one hρ).mpr (by linarith)
      have hcpos : 0 < c := by linarith
      have hq : tailCube ((c - r) / ρ) ≤ (1 - (c - r) / ρ) ^ 2 := by
        rw [tailCube_eq_cube hu1]; nlinarith [sq_nonneg (1 - (c - r) / ρ)]
      have hdiff : r / c - (1 - (c - r) / ρ) = (c - r) * (c - ρ) / (c * ρ) := by
        field_simp [hcpos.ne', hρ.ne']; ring
      have h1u : 1 - (c - r) / ρ ≤ r / c := by
        have hnn : 0 ≤ (c - r) * (c - ρ) / (c * ρ) :=
          div_nonneg (mul_nonneg (sub_nonneg.mpr hr.2) (by linarith)) (mul_pos hcpos hρ).le
        linarith
      have hsq : tailCube ((c - r) / ρ) ≤ (r / c) ^ 2 :=
        hq.trans (pow_le_pow_left₀ (sub_nonneg.mpr hu1) h1u 2)
      rw [div_pow] at hsq
      have h3 := mul_le_mul_of_nonneg_left hsq (sq_nonneg c)
      rw [mul_div_cancel₀ _ (sq_pos_of_pos hcpos).ne'] at h3; linarith
    · push Not at hrr
      rw [tailCube_zero_of_one_le ((one_le_div hρ).mpr (by linarith)), mul_zero, sub_zero]
      exact sq_nonneg r

/-- On the interior core `[a + ρ, c - ρ]`, `cutProfile a ρ c` coincides with `r ↦ r^2`. -/
theorem cutProfile_mid_eq {a ρ c r : ℝ} (hρ : 0 < ρ) (hr1 : a + ρ ≤ r) (hr2 : r ≤ c - ρ) :
    cutProfile a ρ c r = r ^ 2 := by
  unfold cutProfile
  rw [tailCube_zero_of_one_le (t := (r - a) / ρ) ((one_le_div hρ).mpr (by linarith)),
    tailCube_zero_of_one_le (t := (c - r) / ρ) ((one_le_div hρ).mpr (by linarith))]
  ring

private theorem cutProfile_l1_sub_on_tail_le {a ρ S_max c₁ c₂ : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ)
    (hc₁ : a + 2 * ρ ≤ c₁) (hc₁₂ : c₁ ≤ c₂) (hc₂ : c₂ ≤ S_max) :
    (∫ r in (c₁ - ρ)..c₁, |cutProfile a ρ c₂ r - cutProfile a ρ c₁ r|) +
        ∫ r in c₁..c₂, |cutProfile a ρ c₂ r| ≤ 6 * S_max ^ 2 * (c₂ - c₁) := by
  have hc₁_lt : a < c₁ := by linarith
  have hi_diff : IntervalIntegrable (fun r ↦ |cutProfile a ρ c₂ r - cutProfile a ρ c₁ r|)
      volume (c₁ - ρ) c₁ :=
    (((continuous_cutProfile a ρ c₂).sub (continuous_cutProfile a ρ c₁)).abs).intervalIntegrable _ _
  have hpart2 : (∫ r in (c₁ - ρ)..c₁, |cutProfile a ρ c₂ r - cutProfile a ρ c₁ r|) ≤
      5 * S_max ^ 2 * (c₂ - c₁) := by
    have hpt : ∀ r ∈ Icc (c₁ - ρ) c₁,
        |cutProfile a ρ c₂ r - cutProfile a ρ c₁ r| ≤
          (c₂ ^ 2 - c₁ ^ 2) + 3 * c₂ ^ 2 * ((c₂ - c₁) / ρ) := fun r hr ↦ by
      unfold cutProfile
      rw [show (r ^ 2 - a ^ 2 * tailCube ((r - a) / ρ) - c₂ ^ 2 * tailCube ((c₂ - r) / ρ)) -
            (r ^ 2 - a ^ 2 * tailCube ((r - a) / ρ) - c₁ ^ 2 * tailCube ((c₁ - r) / ρ)) =
          (c₁ ^ 2 - c₂ ^ 2) * tailCube ((c₁ - r) / ρ) +
            c₂ ^ 2 * (tailCube ((c₁ - r) / ρ) - tailCube ((c₂ - r) / ρ)) by ring]
      have h0 : 0 ≤ (c₁ - r) / ρ := div_nonneg (sub_nonneg.mpr hr.2) hρ.le
      have hle : (c₁ - r) / ρ ≤ (c₂ - r) / ρ := div_le_div_of_nonneg_right (by linarith) hρ.le
      have hq1_le := tailCube_le_one_nonneg h0
      have hq_diff := tailCube_sub_le h0 hle
      rw [show (c₂ - r) / ρ - (c₁ - r) / ρ = (c₂ - c₁) / ρ by ring] at hq_diff
      have hq_nn : 0 ≤ tailCube ((c₁ - r) / ρ) - tailCube ((c₂ - r) / ρ) :=
        sub_nonneg.mpr (tailCube_antitone hle)
      have htri := abs_add_le ((c₁ ^ 2 - c₂ ^ 2) * tailCube ((c₁ - r) / ρ))
        (c₂ ^ 2 * (tailCube ((c₁ - r) / ρ) - tailCube ((c₂ - r) / ρ)))
      have hsq_le : c₁ ^ 2 - c₂ ^ 2 ≤ 0 := by nlinarith [ha, hc₁, hc₁₂]
      rw [abs_mul, abs_mul, abs_of_nonneg (tailCube_nonneg _), abs_of_nonneg (sq_nonneg c₂),
        abs_of_nonneg hq_nn, abs_of_nonpos hsq_le] at htri
      have hm1 := mul_le_mul_of_nonneg_left hq1_le (neg_nonneg.mpr hsq_le)
      have hm2 := mul_le_mul_of_nonneg_left hq_diff (sq_nonneg c₂)
      linarith
    have hnorm := intervalIntegral.integral_mono_on (by linarith : c₁ - ρ ≤ c₁) hi_diff
      (continuous_const.intervalIntegrable (c₁ - ρ) c₁) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, show c₁ - (c₁ - ρ) = ρ by ring] at hnorm
    rw [show ρ * ((c₂ ^ 2 - c₁ ^ 2) + 3 * c₂ ^ 2 * ((c₂ - c₁) / ρ)) =
      ((c₂ + c₁) * ρ + 3 * c₂ ^ 2) * (c₂ - c₁) by field_simp [hρ.ne']; ring] at hnorm
    have hsum : (c₂ + c₁) * ρ + 3 * c₂ ^ 2 ≤ 5 * S_max ^ 2 := by
      have h1 : c₂ + c₁ ≤ 2 * S_max := by linarith
      have h2 : ρ ≤ S_max := by linarith
      nlinarith [sq_nonneg c₂, mul_le_mul h1 h2 hρ.le (by linarith),
        show c₂ ^ 2 ≤ S_max ^ 2 by nlinarith [ha, hc₁, hc₁₂, hc₂]]
    exact hnorm.trans (mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hc₁₂))
  have hpart3 : (∫ r in c₁..c₂, |cutProfile a ρ c₂ r|) ≤ S_max ^ 2 * (c₂ - c₁) := by
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := c₁) (b := c₂)
      (f := fun r ↦ |cutProfile a ρ c₂ r|) (C := S_max ^ 2) fun r hr ↦ by
      rw [uIoc_of_le hc₁₂] at hr; rw [Real.norm_eq_abs, abs_abs]
      have hrm : r ∈ Icc a c₂ := ⟨hc₁_lt.le.trans hr.1.le, hr.2⟩
      rw [abs_of_nonneg (cutProfile_nonneg ha hρ (by linarith) hrm)]
      exact (cutProfile_le_sq a ρ c₂ r).trans (by nlinarith [hrm.1, hrm.2])
    have hnn : 0 ≤ ∫ r in c₁..c₂, |cutProfile a ρ c₂ r| :=
      intervalIntegral.integral_nonneg (μ := volume) hc₁₂ fun _ _ ↦ abs_nonneg _
    rwa [Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hc₁₂)] at hn
  linarith

private theorem cutProfile_eq_left {a ρ c₁ c₂ r : ℝ} (hρ : 0 < ρ) (hr : r ≤ c₁ - ρ)
    (hc₁₂ : c₁ ≤ c₂) : cutProfile a ρ c₂ r = cutProfile a ρ c₁ r := by
  unfold cutProfile
  rw [tailCube_zero_of_one_le (t := (c₂ - r) / ρ) ((one_le_div hρ).mpr (by linarith)),
    tailCube_zero_of_one_le (t := (c₁ - r) / ρ) ((one_le_div hρ).mpr (by linarith))]; ring

/-- Uniform `L^1` sensitivity estimate for integrals weighted by `cutProfile a ρ c` under a
perturbation of the moving right endpoint `c`. -/
theorem cutProfile_slice_sub_le {a ρ S_max c₁ c₂ η_u : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ)
    (hc₁ : a + 2 * ρ ≤ c₁) (hc₂ : a + 2 * ρ ≤ c₂) (hcm1 : c₁ ≤ S_max) (hcm2 : c₂ ≤ S_max)
    (hη_nn : 0 ≤ η_u) {v : ℝ → ℝ} (hv_cont : ContinuousOn v (Icc a (max c₁ c₂)))
    (hv_bnd : ∀ r ∈ Icc (min c₁ c₂ - ρ) (max c₁ c₂), |v r| ≤ η_u) :
    |(∫ r in a..c₂, cutProfile a ρ c₂ r * v r) - ∫ r in a..c₁, cutProfile a ρ c₁ r * v r| ≤
      6 * S_max ^ 2 * |c₂ - c₁| * η_u := by
  wlog hc₁₂ : c₁ ≤ c₂ generalizing c₁ c₂
  · have h := this hc₂ hc₁ hcm2 hcm1 (by rwa [max_comm]) (by rwa [min_comm, max_comm])
      (le_of_not_ge hc₁₂)
    rwa [abs_sub_comm (∫ r in a..c₁, cutProfile a ρ c₁ r * v r), abs_sub_comm c₁ c₂] at h
  rw [max_eq_right hc₁₂] at hv_cont hv_bnd; rw [min_eq_left hc₁₂] at hv_bnd
  rw [abs_of_nonneg (sub_nonneg.mpr hc₁₂)]
  have hc₁_lt : a < c₁ := by linarith
  have hi_v : ∀ c₀ x y, a ≤ x → x ≤ y → y ≤ c₂ →
      IntervalIntegrable (fun r ↦ cutProfile a ρ c₀ r * v r) volume x y := fun c₀ x y hx hxy hy ↦
    (uIcc_of_le hxy ▸ ((continuous_cutProfile a ρ c₀).continuousOn.mul
      (hv_cont.mono (Icc_subset_Icc hx hy)))).intervalIntegrable
  have hi_1 := hi_v c₂ a c₁ le_rfl hc₁_lt.le hc₁₂
  have hi_2 := hi_v c₂ c₁ c₂ hc₁_lt.le hc₁₂ le_rfl
  have hi_c1 := hi_v c₁ a c₁ le_rfl hc₁_lt.le hc₁₂
  rw [(intervalIntegral.integral_add_adjacent_intervals hi_1 hi_2).symm, add_sub_right_comm,
    ← intervalIntegral.integral_sub hi_1 hi_c1]
  have hcon1 : (∫ r in a..c₁, cutProfile a ρ c₂ r * v r - cutProfile a ρ c₁ r * v r) =
      ∫ r in a..c₁, (cutProfile a ρ c₂ r - cutProfile a ρ c₁ r) * v r :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hi_d_a : IntervalIntegrable (fun r ↦ (cutProfile a ρ c₂ r - cutProfile a ρ c₁ r) * v r)
      volume a (c₁ - ρ) :=
    ((hi_v c₂ a (c₁ - ρ) le_rfl (by linarith) (by linarith)).sub
      (hi_v c₁ a (c₁ - ρ) le_rfl (by linarith) (by linarith))).congr fun _ _ ↦ by ring
  have hi_d_b : IntervalIntegrable (fun r ↦ (cutProfile a ρ c₂ r - cutProfile a ρ c₁ r) * v r)
      volume (c₁ - ρ) c₁ :=
    ((hi_v c₂ (c₁ - ρ) c₁ (by linarith) (by linarith) hc₁₂).sub
      (hi_v c₁ (c₁ - ρ) c₁ (by linarith) (by linarith) hc₁₂)).congr fun _ _ ↦ by ring
  have hzero : (∫ r in a..(c₁ - ρ), (cutProfile a ρ c₂ r - cutProfile a ρ c₁ r) * v r) = 0 := by
    rw [← intervalIntegral.integral_zero (a := a) (b := c₁ - ρ) (μ := volume)]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le (by linarith : a ≤ c₁ - ρ)] at hr
    rw [cutProfile_eq_left hρ hr.2 hc₁₂, sub_self, zero_mul]
  rw [hcon1, (intervalIntegral.integral_add_adjacent_intervals hi_d_a hi_d_b).symm, hzero, zero_add]
  have h_b : |∫ r in (c₁ - ρ)..c₁, (cutProfile a ρ c₂ r - cutProfile a ρ c₁ r) * v r| ≤
      (∫ r in (c₁ - ρ)..c₁, |cutProfile a ρ c₂ r - cutProfile a ρ c₁ r|) * η_u := by
    have hi_abs : IntervalIntegrable
        (fun r ↦ |cutProfile a ρ c₂ r - cutProfile a ρ c₁ r| * η_u) volume (c₁ - ρ) c₁ :=
      (((continuous_cutProfile a ρ c₂).sub
        (continuous_cutProfile a ρ c₁)).abs.mul continuous_const).intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on (by linarith : c₁ - ρ ≤ c₁) hi_d_b.abs hi_abs
      fun r hr ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hv_bnd r ⟨hr.1, hr.2.trans hc₁₂⟩) (abs_nonneg _)
    rw [intervalIntegral.integral_mul_const] at hmono
    exact (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans hmono
  have h_c : |∫ r in c₁..c₂, cutProfile a ρ c₂ r * v r| ≤
      (∫ r in c₁..c₂, |cutProfile a ρ c₂ r|) * η_u := by
    have hi_abs : IntervalIntegrable (fun r ↦ |cutProfile a ρ c₂ r| * η_u) volume c₁ c₂ :=
      (((continuous_cutProfile a ρ c₂).abs).mul continuous_const).intervalIntegrable c₁ c₂
    have hmono := intervalIntegral.integral_mono_on hc₁₂ hi_2.abs hi_abs fun r hr ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hv_bnd r ⟨by linarith [hr.1], hr.2⟩) (abs_nonneg _)
    rw [intervalIntegral.integral_mul_const] at hmono
    exact (intervalIntegral.abs_integral_le_integral_abs hc₁₂).trans hmono
  have htri := abs_add_le
    (∫ r in (c₁ - ρ)..c₁, (cutProfile a ρ c₂ r - cutProfile a ρ c₁ r) * v r)
    (∫ r in c₁..c₂, cutProfile a ρ c₂ r * v r)
  have hmul := mul_le_mul_of_nonneg_right (cutProfile_l1_sub_on_tail_le ha hρ hc₁ hc₁₂ hcm2) hη_nn
  linarith

/-- Exact boundary-layer kernel integrals `(3 * a^2) / ρ` and `(3 * c₀^2) / ρ` on `[a, c₀]`. -/
theorem cutProfile_ker_int_eq {a ρ c₀ : ℝ} (hρ : 0 < ρ) (hac : a + 2 * ρ ≤ c₀) :
    (∫ r in a..c₀, (a ^ 2 / ρ ^ 2) * (6 * max 0 (1 - (r - a) / ρ))) = 3 * a ^ 2 / ρ ∧
      (∫ r in a..c₀, (c₀ ^ 2 / ρ ^ 2) * (6 * max 0 (1 - (c₀ - r) / ρ))) = 3 * c₀ ^ 2 / ρ := by
  have hz : max 0 (1 - (c₀ - a) / ρ) = 0 :=
    max_eq_left (sub_nonpos.mpr ((one_le_div hρ).mpr (by linarith)))
  refine ⟨?_, ?_⟩
  · have hcont : Continuous (fun r ↦ (a ^ 2 / ρ ^ 2) * (6 * max 0 (1 - (r - a) / ρ))) := by
      fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := c₀)
      (f := fun r ↦ -3 * (a ^ 2 / ρ) * max 0 (1 - (r - a) / ρ) ^ 2) (fun r _ ↦
        (((hasDerivAt_max_sub_pow (n := 1) le_rfl ((r - a) / ρ)).comp r
          (((hasDerivAt_id' r).sub_const a).div_const ρ)).const_mul (-3 * (a ^ 2 / ρ))).congr_deriv
            (by norm_num; field_simp [hρ.ne']; ring))
      (hcont.intervalIntegrable a c₀)
    simp only [sub_self, zero_div, sub_zero, max_eq_right zero_le_one, one_pow, mul_one, hz,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_sub] at hftc
    rw [hftc]; ring
  · have hcont : Continuous (fun r ↦ (c₀ ^ 2 / ρ ^ 2) * (6 * max 0 (1 - (c₀ - r) / ρ))) := by
      fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := c₀)
      (f := fun r ↦ 3 * (c₀ ^ 2 / ρ) * max 0 (1 - (c₀ - r) / ρ) ^ 2) (fun r _ ↦
        (((hasDerivAt_max_sub_pow (n := 1) le_rfl ((c₀ - r) / ρ)).comp r
          (((hasDerivAt_id' r).const_sub c₀).div_const ρ)).const_mul (3 * (c₀ ^ 2 / ρ))).congr_deriv
            (by norm_num; field_simp [hρ.ne']; ring))
      (hcont.intervalIntegrable a c₀)
    simp only [sub_self, zero_div, sub_zero, max_eq_right zero_le_one, one_pow, mul_one, hz,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at hftc
    rw [hftc]; ring

/-- Moment identity for the left boundary-layer kernel on `[a, c₀]`. -/
theorem cutProfile_left_ker_moment_eq {a ρ c₀ : ℝ} (hρ : 0 < ρ) (hac : a + 2 * ρ ≤ c₀) :
    (∫ r in a..c₀, (a ^ 2 / ρ ^ 2) * (6 * max 0 (1 - (r - a) / ρ)) * (r - a)) = a ^ 2 := by
  have hcont :
      Continuous (fun r ↦ (a ^ 2 / ρ ^ 2) * (6 * max 0 (1 - (r - a) / ρ)) * (r - a)) := by
    fun_prop
  have ha1 : a ≤ a + ρ := by linarith
  have hb1 : a + ρ ≤ c₀ := by linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable a (a + ρ)) (hcont.intervalIntegrable (a + ρ) c₀)]
  have hz : (∫ r in (a + ρ)..c₀,
      (a ^ 2 / ρ ^ 2) * (6 * max 0 (1 - (r - a) / ρ)) * (r - a)) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun r hr ↦ ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le hb1] at hr
    rw [max_eq_left (sub_nonpos.mpr ((one_le_div hρ).mpr (by linarith [hr.1]))),
      mul_zero, mul_zero, zero_mul]
  let G : ℝ → ℝ := fun r ↦ (a ^ 2 / ρ ^ 2) * (3 * (r - a) ^ 2 - 2 * (r - a) ^ 3 / ρ)
  have hcongr : (∫ r in a..(a + ρ),
      (a ^ 2 / ρ ^ 2) * (6 * max 0 (1 - (r - a) / ρ)) * (r - a)) =
      ∫ r in a..(a + ρ), (a ^ 2 / ρ ^ 2) * (6 * (1 - (r - a) / ρ)) * (r - a) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le ha1] at hr
    rw [max_eq_right (sub_nonneg.mpr ((div_le_one hρ).mpr (by linarith [hr.2])))]
  have hd : ∀ r ∈ uIcc a (a + ρ), HasDerivAt G
      ((a ^ 2 / ρ ^ 2) * (6 * (1 - (r - a) / ρ)) * (r - a)) r := fun r _ ↦
    ((((hasDerivAt_id' r).sub_const a).pow 2 |>.const_mul 3).sub
      ((((hasDerivAt_id' r).sub_const a).pow 3 |>.const_mul 2).div_const ρ)).const_mul
        (a ^ 2 / ρ ^ 2) |>.congr_deriv (by norm_num; field_simp [hρ.ne']; ring)
  have hgi : IntervalIntegrable
      (fun r ↦ (a ^ 2 / ρ ^ 2) * (6 * (1 - (r - a) / ρ)) * (r - a)) volume a (a + ρ) :=
    (by fun_prop : Continuous fun r ↦
      (a ^ 2 / ρ ^ 2) * (6 * (1 - (r - a) / ρ)) * (r - a)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hgi
  rw [hcongr, hftc, hz, add_zero]
  dsimp only [G]; field_simp [hρ.ne']; ring

/-- Moment identity for the right boundary-layer kernel on `[a, c₀]`. -/
theorem cutProfile_right_ker_moment_eq {a ρ c₀ : ℝ} (hρ : 0 < ρ) (hac : a + 2 * ρ ≤ c₀) :
    (∫ r in a..c₀, (c₀ ^ 2 / ρ ^ 2) * (6 * max 0 (1 - (c₀ - r) / ρ)) * (c₀ - r)) = c₀ ^ 2 := by
  have hcont :
      Continuous (fun r ↦ (c₀ ^ 2 / ρ ^ 2) * (6 * max 0 (1 - (c₀ - r) / ρ)) * (c₀ - r)) := by
    fun_prop
  have ha1 : a ≤ c₀ - ρ := by linarith
  have hb1 : c₀ - ρ ≤ c₀ := by linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable a (c₀ - ρ)) (hcont.intervalIntegrable (c₀ - ρ) c₀)]
  have hz : (∫ r in a..(c₀ - ρ),
      (c₀ ^ 2 / ρ ^ 2) * (6 * max 0 (1 - (c₀ - r) / ρ)) * (c₀ - r)) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun r hr ↦ ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le ha1] at hr
    rw [max_eq_left (sub_nonpos.mpr ((one_le_div hρ).mpr (by linarith [hr.2]))),
      mul_zero, mul_zero, zero_mul]
  let G : ℝ → ℝ := fun r ↦ -(c₀ ^ 2 / ρ ^ 2) * (3 * (c₀ - r) ^ 2 - 2 * (c₀ - r) ^ 3 / ρ)
  have hcongr : (∫ r in (c₀ - ρ)..c₀,
      (c₀ ^ 2 / ρ ^ 2) * (6 * max 0 (1 - (c₀ - r) / ρ)) * (c₀ - r)) =
      ∫ r in (c₀ - ρ)..c₀, (c₀ ^ 2 / ρ ^ 2) * (6 * (1 - (c₀ - r) / ρ)) * (c₀ - r) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hb1] at hr
    rw [max_eq_right (sub_nonneg.mpr ((div_le_one hρ).mpr (by linarith [hr.1])))]
  have hd : ∀ r ∈ uIcc (c₀ - ρ) c₀, HasDerivAt G
      ((c₀ ^ 2 / ρ ^ 2) * (6 * (1 - (c₀ - r) / ρ)) * (c₀ - r)) r := fun r _ ↦
    ((((hasDerivAt_id' r).const_sub c₀).pow 2 |>.const_mul 3).sub
      ((((hasDerivAt_id' r).const_sub c₀).pow 3 |>.const_mul 2).div_const ρ)).const_mul
        (-(c₀ ^ 2 / ρ ^ 2)) |>.congr_deriv (by norm_num; field_simp [hρ.ne']; ring)
  have hgi : IntervalIntegrable
      (fun r ↦ (c₀ ^ 2 / ρ ^ 2) * (6 * (1 - (c₀ - r) / ρ)) * (c₀ - r)) volume (c₀ - ρ) c₀ :=
    (by fun_prop : Continuous fun r ↦
      (c₀ ^ 2 / ρ ^ 2) * (6 * (1 - (c₀ - r) / ρ)) * (c₀ - r)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hgi
  rw [hcongr, hftc, hz, zero_add]
  dsimp only [G]; field_simp [hρ.ne']; ring

/-- Single-time spatial lower bound controlling the weak parabolic second-derivative and source
pairing against `cutProfile P.ε ρ c₀` by the radial proliferation integral and inner-gradient
flux dissipation. -/
theorem cutProfile_spatial_lower_3D {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {ρ c₀ S_max sτ η η₂ B_grad : ℝ} {v : ℝ → ℝ}
    (hη : 0 < η) (hρ : 0 < ρ) (_hρ_le : 4 * ρ ≤ η) (hac : P.ε + 2 * ρ ≤ c₀) (hc₀_s : c₀ ≤ sτ)
    (hs_S : sτ ≤ S_max) (hs_ge : η ≤ sτ - P.ε) (hB : 0 ≤ B_grad) (_hη₂ : 0 ≤ η₂)
    (hv_cont : ContinuousOn v (Icc P.ε sτ)) (hv_lo : ∀ r ∈ Icc P.ε sτ, P.equilDensity ≤ v r)
    (hv_hi : ∀ r ∈ Icc P.ε sτ, v r ≤ P.uOver) (hv_ε : v P.ε = P.uUnder)
    (hv_lip : ∀ r ∈ Icc P.ε (P.ε + ρ), v r - P.uUnder ≤ B_grad * (r - P.ε))
    (hv_top : P.uOver - v c₀ ≤ η₂) :
    let h_vol : ℝ := (sτ ^ 3 - P.ε ^ 3) / 3
    let G_s : ℝ := ∫ r in P.ε..sτ, r ^ 2 * v r
    let C_flux : ℝ := B_grad / η +
      (1 / P.ε ^ 2) * (2 * P.uOver + 2 * P.ε * (P.uOver - P.uUnder) / η)
    let C_strip : ℝ := 2 * P.uOver + P.lam * S_max ^ 2 * P.uOver + P.Γ * P.uB * S_max ^ 2
    (-C_flux) * h_vol - P.lam * G_s + P.Γ * P.uB * h_vol -
        C_strip * (sτ - c₀) - (3 * S_max ^ 2 / ρ) * η₂ ≤
      -(cutProfileDeriv P.ε ρ c₀ c₀ * v c₀ - cutProfileDeriv P.ε ρ c₀ P.ε * v P.ε) +
        ∫ r in P.ε..c₀, (cutProfileDeriv2 P.ε ρ c₀ r * v r -
          P.lam * cutProfile P.ε ρ c₀ r * v r + P.Γ * P.uB * cutProfile P.ε ρ c₀ r) := by
  intro h_vol G_s C_flux C_strip
  have hεc : P.ε < c₀ := by linarith [P.ε_pos]
  have hv_c : ContinuousOn v (Icc P.ε c₀) := hv_cont.mono (Icc_subset_Icc_right hc₀_s)
  obtain ⟨_, _, _, _, hda, hdc⟩ := cutProfile_properties hρ hac
  have hi_of : ∀ f : ℝ → ℝ, Continuous f →
      IntervalIntegrable (fun r ↦ f r * v r) volume P.ε c₀ := fun f hf ↦
    (uIcc_of_le hεc.le ▸ (hf.continuousOn.mul hv_c)).intervalIntegrable
  have hi_ζv := hi_of (cutProfile P.ε ρ c₀) (continuous_cutProfile P.ε ρ c₀)
  have hi_ζ : IntervalIntegrable (cutProfile P.ε ρ c₀) volume P.ε c₀ :=
    (continuous_cutProfile P.ε ρ c₀).intervalIntegrable P.ε c₀
  have hi_ζ''v := hi_of (cutProfileDeriv2 P.ε ρ c₀) (continuous_cutProfileDeriv2 P.ε ρ c₀)
  have hi_int_split :
      (∫ r in P.ε..c₀, (cutProfileDeriv2 P.ε ρ c₀ r * v r -
        P.lam * cutProfile P.ε ρ c₀ r * v r + P.Γ * P.uB * cutProfile P.ε ρ c₀ r)) =
      (∫ r in P.ε..c₀, cutProfileDeriv2 P.ε ρ c₀ r * v r) -
        P.lam * (∫ r in P.ε..c₀, cutProfile P.ε ρ c₀ r * v r) +
        P.Γ * P.uB * (∫ r in P.ε..c₀, cutProfile P.ε ρ c₀ r) := by
    have hcongr : (∫ r in P.ε..c₀, (cutProfileDeriv2 P.ε ρ c₀ r * v r -
        P.lam * cutProfile P.ε ρ c₀ r * v r + P.Γ * P.uB * cutProfile P.ε ρ c₀ r)) =
        ∫ r in P.ε..c₀, (cutProfileDeriv2 P.ε ρ c₀ r * v r -
          P.lam * (cutProfile P.ε ρ c₀ r * v r) + P.Γ * P.uB * cutProfile P.ε ρ c₀ r) :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hcongr, intervalIntegral.integral_add (hi_ζ''v.sub (hi_ζv.const_mul P.lam))
        (hi_ζ.const_mul (P.Γ * P.uB)),
      intervalIntegral.integral_sub hi_ζ''v (hi_ζv.const_mul P.lam),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  let L_ker : ℝ → ℝ := fun r ↦ (P.ε ^ 2 / ρ ^ 2) * (6 * max 0 (1 - (r - P.ε) / ρ))
  let R_ker : ℝ → ℝ := fun r ↦ (c₀ ^ 2 / ρ ^ 2) * (6 * max 0 (1 - (c₀ - r) / ρ))
  have hL_c : Continuous L_ker := by dsimp only [L_ker]; fun_prop
  have hR_c : Continuous R_ker := by dsimp only [R_ker]; fun_prop
  have hi_2v := hi_of (fun _ ↦ 2) continuous_const
  have hi_Lv := hi_of L_ker hL_c
  have hi_Rv := hi_of R_ker hR_c
  have hζ''_split : (∫ r in P.ε..c₀, cutProfileDeriv2 P.ε ρ c₀ r * v r) =
      (∫ r in P.ε..c₀, 2 * v r) - (∫ r in P.ε..c₀, L_ker r * v r) -
        (∫ r in P.ε..c₀, R_ker r * v r) := by
    have hcongr : (∫ r in P.ε..c₀, cutProfileDeriv2 P.ε ρ c₀ r * v r) =
        ∫ r in P.ε..c₀, (2 * v r - L_ker r * v r - R_ker r * v r) :=
      intervalIntegral.integral_congr fun _ _ ↦ by
        dsimp only [cutProfileDeriv2, L_ker, R_ker]; ring
    rw [hcongr, intervalIntegral.integral_sub (hi_2v.sub hi_Lv) hi_Rv,
      intervalIntegral.integral_sub hi_2v hi_Lv]
  obtain ⟨hL_int, hR_int⟩ := cutProfile_ker_int_eq hρ hac
  have h_left_est :
      (3 * P.ε ^ 2 / ρ) * v P.ε - ∫ r in P.ε..c₀, L_ker r * v r ≥ -B_grad * P.ε ^ 2 := by
    have hL_sub : (∫ r in P.ε..c₀, L_ker r * v P.ε) - ∫ r in P.ε..c₀, L_ker r * v r =
        ∫ r in P.ε..c₀, L_ker r * (v P.ε - v r) := by
      rw [← intervalIntegral.integral_sub ((hL_c.intervalIntegrable P.ε c₀).mul_const _) hi_Lv]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hL_eq : (∫ r in P.ε..c₀, L_ker r) = 3 * P.ε ^ 2 / ρ := hL_int
    rw [intervalIntegral.integral_mul_const, hL_eq] at hL_sub
    have ha : P.ε ≤ P.ε + ρ := by linarith
    have hb : P.ε + ρ ≤ c₀ := by linarith
    have hi_diff : IntervalIntegrable (fun r ↦ L_ker r * (v P.ε - v r)) volume P.ε c₀ :=
      (((hL_c.intervalIntegrable P.ε c₀).mul_const (v P.ε)).sub hi_Lv).congr fun _ _ ↦ by ring
    have hi1 : IntervalIntegrable (fun r ↦ L_ker r * (v P.ε - v r)) volume P.ε (P.ε + ρ) :=
      hi_diff.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hεc.le ▸ ⟨ha, hb⟩))
    have hi2 : IntervalIntegrable (fun r ↦ L_ker r * (v P.ε - v r)) volume (P.ε + ρ) c₀ :=
      hi_diff.mono_set (uIcc_subset_uIcc_right (uIcc_of_le hεc.le ▸ ⟨ha, hb⟩))
    have hz : (∫ r in (P.ε + ρ)..c₀, L_ker r * (v P.ε - v r)) = 0 := by
      rw [← intervalIntegral.integral_zero (a := P.ε + ρ) (b := c₀) (μ := volume)]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hb] at hr; dsimp only [L_ker]
      rw [max_eq_left (sub_nonpos.mpr ((one_le_div hρ).mpr (by linarith [hr.1]))),
        mul_zero, mul_zero, zero_mul]
    have hpt_le : ∀ r ∈ Icc P.ε (P.ε + ρ),
        -B_grad * ((6 * P.ε ^ 2 / ρ ^ 2) * (r - P.ε) * (1 - (r - P.ε) / ρ)) ≤
          L_ker r * (v P.ε - v r) := fun r hr ↦ by
      have h1 : 0 ≤ 1 - (r - P.ε) / ρ := sub_nonneg.mpr ((div_le_one hρ).mpr (by linarith [hr.2]))
      rw [show L_ker r = (6 * P.ε ^ 2 / ρ ^ 2) * (1 - (r - P.ε) / ρ) by
        dsimp only [L_ker]; rw [max_eq_right h1]; ring]
      have h_ker_nn : 0 ≤ (6 * P.ε ^ 2 / ρ ^ 2) * (1 - (r - P.ε) / ρ) := by positivity
      have hm := mul_le_mul_of_nonneg_left
        (show -(B_grad * (r - P.ε)) ≤ v P.ε - v r by rw [hv_ε]; linarith [hv_lip r hr]) h_ker_nn
      linarith
    have hcont_kern : Continuous fun r ↦
        -B_grad * ((6 * P.ε ^ 2 / ρ ^ 2) * (r - P.ε) * (1 - (r - P.ε) / ρ)) := by fun_prop
    have hmono :=
      intervalIntegral.integral_mono_on ha (hcont_kern.intervalIntegrable _ _) hi1 hpt_le
    have hint_exact : (∫ r in P.ε..(P.ε + ρ),
          -B_grad * ((6 * P.ε ^ 2 / ρ ^ 2) * (r - P.ε) * (1 - (r - P.ε) / ρ))) =
        -B_grad * P.ε ^ 2 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := P.ε) (b := P.ε + ρ)
        (f := fun r ↦ -B_grad * (P.ε ^ 2 / ρ ^ 2) * (3 * (r - P.ε) ^ 2 - 2 * (r - P.ε) ^ 3 / ρ))
        (fun r _ ↦ ((((hasDerivAt_id' r).sub_const P.ε).pow 2 |>.const_mul 3).sub
          ((((hasDerivAt_id' r).sub_const P.ε).pow 3 |>.const_mul 2).div_const ρ)).const_mul
            (-B_grad * (P.ε ^ 2 / ρ ^ 2)) |>.congr_deriv (by
              norm_num; field_simp [hρ.ne']; ring))
        (hcont_kern.intervalIntegrable _ _)
      rw [hftc]; field_simp [hρ.ne']; ring
    rw [(intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm, hz, add_zero] at hL_sub
    linarith
  have h_right_est :
      (3 * c₀ ^ 2 / ρ) * v c₀ - ∫ r in P.ε..c₀, R_ker r * v r ≥ -(3 * S_max ^ 2 / ρ) * η₂ := by
    have hR_le := intervalIntegral.integral_mono_on hεc.le hi_Rv
      ((hR_c.intervalIntegrable P.ε c₀).mul_const _) fun r hr ↦ by
        have hR_nn : 0 ≤ R_ker r := by dsimp only [R_ker]; positivity
        exact mul_le_mul_of_nonneg_left (hv_hi r ⟨hr.1, hr.2.trans hc₀_s⟩) hR_nn
    have hR_eq : (∫ r in P.ε..c₀, R_ker r) = 3 * c₀ ^ 2 / ρ := hR_int
    rw [intervalIntegral.integral_mul_const, hR_eq] at hR_le
    have hdiv_le : 3 * c₀ ^ 2 / ρ ≤ 3 * S_max ^ 2 / ρ :=
      div_le_div_of_nonneg_right (by nlinarith [P.ε_pos, hc₀_s, hs_S]) hρ.le
    have hS_nn : 0 ≤ 3 * S_max ^ 2 / ρ :=
      div_nonneg (mul_nonneg (by norm_num) (sq_nonneg S_max)) hρ.le
    have hbound := mul_le_mul hdiv_le hv_top (by linarith [hv_hi c₀ ⟨hεc.le, hc₀_s⟩]) hS_nn
    linarith
  have h2v_nn : 0 ≤ ∫ r in P.ε..c₀, 2 * v r := intervalIntegral.integral_nonneg hεc.le fun r hr ↦
    mul_nonneg zero_le_two (P.equilDensity_pos.le.trans (hv_lo r ⟨hr.1, hr.2.trans hc₀_s⟩))
  have hbd_c₀ : 2 * c₀ * v c₀ ≤ 2 * P.uOver * sτ := by
    have hlo_c := P.equilDensity_pos.le.trans (hv_lo c₀ ⟨hεc.le, hc₀_s⟩)
    nlinarith [P.ε_pos, hc₀_s, hv_hi c₀ ⟨hεc.le, hc₀_s⟩]
  have hbd_flux : -B_grad * P.ε ^ 2 - 2 * P.uOver * sτ + 2 * P.ε * P.uUnder ≥ -C_flux * h_vol := by
    have hst : P.ε < sτ := by linarith
    have hone_le : 1 ≤ (sτ - P.ε) / η := (one_le_div hη).mpr hs_ge
    have hinner : B_grad * P.ε ^ 2 ≤ (P.ε ^ 2 * B_grad / η) * (sτ - P.ε) := by
      have h1 := le_mul_of_one_le_right (mul_nonneg (sq_nonneg P.ε) hB) hone_le
      have h2 : P.ε ^ 2 * B_grad * ((sτ - P.ε) / η) = (P.ε ^ 2 * B_grad / η) * (sτ - P.ε) := by
        ring
      linarith
    have hlin : 2 * P.uOver * sτ - 2 * P.ε * P.uUnder ≤
        (2 * P.uOver + 2 * P.ε * (P.uOver - P.uUnder) / η) * (sτ - P.ε) := by
      have h1 := le_mul_of_one_le_right
        (mul_nonneg (mul_nonneg zero_le_two P.ε_pos.le) hsurv.uOver_sub_uUnder_pos.le) hone_le
      have h2 : 2 * P.ε * (P.uOver - P.uUnder) * ((sτ - P.ε) / η) =
          (2 * P.ε * (P.uOver - P.uUnder) / η) * (sτ - P.ε) := by ring
      have h3 : 2 * P.uOver * sτ - 2 * P.ε * P.uUnder =
          2 * P.uOver * (sτ - P.ε) + 2 * P.ε * (P.uOver - P.uUnder) := by ring
      linarith
    have hsub_le : sτ - P.ε ≤ (1 / P.ε ^ 2) * h_vol := by
      have hprod := mul_le_mul_of_nonneg_right (by nlinarith [P.ε_pos, hst] :
        3 * P.ε ^ 2 ≤ sτ ^ 2 + sτ * P.ε + P.ε ^ 2) (sub_nonneg.mpr hst.le)
      rw [one_div_mul_eq_div, le_div_iff₀ (sq_pos_of_pos P.ε_pos)]; dsimp only [h_vol]
      linarith [show (sτ ^ 2 + sτ * P.ε + P.ε ^ 2) * (sτ - P.ε) = sτ ^ 3 - P.ε ^ 3 by ring]
    have hmul := mul_le_mul_of_nonneg_left hsub_le
      (by positivity [hη, P.ε_pos, P.uOver_pos, hB, hsurv.uOver_sub_uUnder_pos.le] :
        0 ≤ P.ε ^ 2 * B_grad / η + 2 * P.uOver + 2 * P.ε * (P.uOver - P.uUnder) / η)
    have hC_eq : (P.ε ^ 2 * B_grad / η + 2 * P.uOver + 2 * P.ε * (P.uOver - P.uUnder) / η) *
        ((1 / P.ε ^ 2) * h_vol) = C_flux * h_vol := by
      dsimp only [C_flux]; field_simp [P.ε_pos.ne']; ring
    rw [hC_eq] at hmul; linarith
  have h_src_est : -P.lam * (∫ r in P.ε..c₀, cutProfile P.ε ρ c₀ r * v r) +
      P.Γ * P.uB * (∫ r in P.ε..c₀, cutProfile P.ε ρ c₀ r) ≥
      -P.lam * G_s + P.Γ * P.uB * h_vol - C_strip * (sτ - c₀) := by
    have hr2v := hi_of (fun r ↦ r ^ 2) (continuous_pow 2)
    have hr2v_tail : IntervalIntegrable (fun r ↦ r ^ 2 * v r) volume c₀ sτ :=
      (uIcc_of_le hc₀_s ▸ ((continuous_pow 2).continuousOn.mul
        (hv_cont.mono (Icc_subset_Icc_left hεc.le)))).intervalIntegrable
    have hG_split : G_s = (∫ r in P.ε..c₀, r ^ 2 * v r) + ∫ r in c₀..sτ, r ^ 2 * v r :=
      (intervalIntegral.integral_add_adjacent_intervals hr2v hr2v_tail).symm
    have hvol_split : h_vol = (∫ r in P.ε..c₀, r ^ 2) + ∫ r in c₀..sτ, r ^ 2 := by
      rw [show h_vol = ∫ r in P.ε..sτ, r ^ 2 by dsimp only [h_vol]; rw [integral_pow]; norm_num]
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_pow 2).intervalIntegrable P.ε c₀)
        ((continuous_pow 2).intervalIntegrable c₀ sτ)).symm
    have hmain_ge : -P.lam * (∫ r in P.ε..c₀, cutProfile P.ε ρ c₀ r * v r) +
        P.Γ * P.uB * (∫ r in P.ε..c₀, cutProfile P.ε ρ c₀ r) ≥
        -P.lam * (∫ r in P.ε..c₀, r ^ 2 * v r) + P.Γ * P.uB * (∫ r in P.ε..c₀, r ^ 2) := by
      have hcon : ∀ (f : ℝ → ℝ), IntervalIntegrable (fun r ↦ f r * v r) volume P.ε c₀ →
          IntervalIntegrable f volume P.ε c₀ → -P.lam * (∫ r in P.ε..c₀, f r * v r) +
            P.Γ * P.uB * (∫ r in P.ε..c₀, f r) =
              ∫ r in P.ε..c₀, f r * (P.Γ * P.uB - P.lam * v r) := fun f hf hf0 ↦ by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (hf.const_mul (-P.lam)) (hf0.const_mul (P.Γ * P.uB))]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hcon _ hi_ζv hi_ζ, hcon _ hr2v ((continuous_pow 2).intervalIntegrable P.ε c₀)]
      refine intervalIntegral.integral_mono_on hεc.le
        ((((continuous_pow 2).intervalIntegrable P.ε c₀).mul_const (P.Γ * P.uB)).sub
          (hr2v.const_mul P.lam) |>.congr fun _ _ ↦ by ring)
        (((hi_ζ.mul_const (P.Γ * P.uB)).sub (hi_ζv.const_mul P.lam)).congr fun _ _ ↦ by ring)
        fun r hr ↦ by
          have hlo := hv_lo r ⟨hr.1, hr.2.trans hc₀_s⟩
          rw [AngiogenesisParams.equilDensity_def] at hlo
          exact mul_le_mul_of_nonpos_right (cutProfile_le_sq P.ε ρ c₀ r)
            (by linarith [(div_le_iff₀ P.lam_pos).mp hlo])
    have htail1 : (∫ r in c₀..sτ, r ^ 2 * v r) ≤ S_max ^ 2 * P.uOver * (sτ - c₀) := by
      have hm := intervalIntegral.integral_mono_on hc₀_s hr2v_tail
        (continuous_const.intervalIntegrable c₀ sτ) fun r hr ↦ by
        have hrm : r ∈ Icc P.ε sτ := ⟨hεc.le.trans hr.1, hr.2⟩
        exact mul_le_mul (pow_le_pow_left₀ (P.ε_pos.le.trans hrm.1) (hrm.2.trans hs_S) 2)
          (hv_hi r hrm) (P.equilDensity_pos.le.trans (hv_lo r hrm)) (sq_nonneg S_max)
      rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm (sτ - c₀)] at hm
    have htail2 : (∫ r in c₀..sτ, r ^ 2) ≤ S_max ^ 2 * (sτ - c₀) := by
      have hm := intervalIntegral.integral_mono_on hc₀_s
        ((continuous_pow 2).intervalIntegrable c₀ sτ)
        (continuous_const.intervalIntegrable (μ := volume) c₀ sτ) fun r hr ↦
          pow_le_pow_left₀ (P.ε_pos.le.trans (hεc.le.trans hr.1)) (hr.2.trans hs_S) 2
      rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm (sτ - c₀)] at hm
    have hlam_t := mul_le_mul_of_nonneg_left htail1 P.lam_pos.le
    have hgam_t := mul_le_mul_of_nonneg_left htail2 (mul_pos P.Γ_pos P.uB_pos).le
    have h_uu : 0 ≤ 2 * P.uOver * (sτ - c₀) :=
      mul_nonneg (mul_pos zero_lt_two P.uOver_pos).le (sub_nonneg.mpr hc₀_s)
    have hcs_eq : C_strip * (sτ - c₀) = 2 * P.uOver * (sτ - c₀) +
        P.lam * (S_max ^ 2 * P.uOver * (sτ - c₀)) + P.Γ * P.uB * (S_max ^ 2 * (sτ - c₀)) := by
      dsimp only [C_strip]; ring
    have hr_tail_nn : 0 ≤ P.lam * ∫ r in c₀..sτ, r ^ 2 * v r :=
      mul_nonneg P.lam_pos.le (intervalIntegral.integral_nonneg hc₀_s fun r hr ↦
        mul_nonneg (sq_nonneg r) (P.equilDensity_pos.le.trans (hv_lo r ⟨hεc.le.trans hr.1, hr.2⟩)))
    rw [hG_split, hvol_split] at *
    linarith [hmain_ge, hlam_t, hgam_t, h_uu, hcs_eq, hr_tail_nn]
  have hbd_expand :
      -((2 * c₀ - 3 * c₀ ^ 2 / ρ) * v c₀ - (2 * P.ε + 3 * P.ε ^ 2 / ρ) * v P.ε) =
        -2 * c₀ * v c₀ + (3 * c₀ ^ 2 / ρ) * v c₀ + 2 * P.ε * P.uUnder +
          (3 * P.ε ^ 2 / ρ) * v P.ε := by
    rw [hv_ε]; ring
  rw [hi_int_split, hζ''_split, hda, hdc, hbd_expand]
  linarith [h_left_est, h_right_est, h2v_nn, hbd_c₀, hbd_flux, h_src_est]

/-- Weak parabolic integration-by-parts identity tested against `cutProfile P.ε ρ c₀` on an interior
subinterval `[\tau_a, \tau_b]` where `c_0 \le s(\tau)`. -/
theorem weak_ibp_cutProfile_3D {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsClassical3DSolution P κ u₀ U s) {t : ℝ} (ht : 0 ≤ t)
    (hs_gt : ∀ τ ∈ Icc 0 t, P.ε < s τ) {ρ c₀ τa τb : ℝ} (hρ : 0 < ρ)
    (hac0 : P.ε + 2 * ρ ≤ c₀) (hτa : 0 < τa) (hτab : τa < τb) (hτb : τb ≤ t)
    (hc₀_s : ∀ τ ∈ Icc τa τb, c₀ ≤ s τ) :
    let u := extractedRadialProfile U
    κ * ((∫ r in P.ε..c₀, cutProfile P.ε ρ c₀ r * (u r τb - P.uOver)) -
        ∫ r in P.ε..c₀, cutProfile P.ε ρ c₀ r * (u r τa - P.uOver)) =
      ∫ τ in τa..τb,
        (-(cutProfileDeriv P.ε ρ c₀ c₀ * u c₀ τ - cutProfileDeriv P.ε ρ c₀ P.ε * u P.ε τ) +
          ∫ r in P.ε..c₀, (cutProfileDeriv2 P.ε ρ c₀ r * u r τ -
            P.lam * cutProfile P.ε ρ c₀ r * u r τ + P.Γ * P.uB * cutProfile P.ε ρ c₀ r)) := by
  intro u; have hac0_lt : P.ε < c₀ := by linarith
  obtain ⟨_, hu_cont, _, _, _, _, _, _⟩ := extractedRadialProfile_properties hsol ht hs_gt
  obtain ⟨hζ_d1, hζ_d2, hζ_a, hζ_b, _, _⟩ := cutProfile_properties hρ hac0
  have hibp := weak_parabolic_radial_ibp_3D hsol ht hs_gt le_rfl hac0_lt hτa hτab hτb hc₀_s
    (continuous_cutProfile P.ε ρ c₀).continuousOn
    (continuous_cutProfileDeriv P.ε ρ c₀).continuousOn
    (continuous_cutProfileDeriv2 P.ε ρ c₀).continuousOn
    (fun r _ ↦ hζ_d1 r) (fun r _ ↦ hζ_d2 r) hζ_a hζ_b
  simp only [weakRhs_apply] at hibp
  have hsub_pt : ∀ τ ∈ Icc τa τb, (∫ r in P.ε..c₀, cutProfile P.ε ρ c₀ r * (u r τ - P.uOver)) =
      (∫ r in P.ε..c₀, cutProfile P.ε ρ c₀ r * u r τ) -
        ∫ r in P.ε..c₀, cutProfile P.ε ρ c₀ r * P.uOver := fun τ hτ ↦ by
    have hu_r : ContinuousOn (fun r ↦ u r τ) (Icc P.ε c₀) :=
      hu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hr ↦
        ⟨⟨hτa.le.trans hτ.1, hτ.2.trans hτb⟩, hr.1, hr.2.trans (hc₀_s _ hτ)⟩
    have h1 : IntervalIntegrable (fun r ↦ cutProfile P.ε ρ c₀ r * u r τ) volume P.ε c₀ :=
      (uIcc_of_le hac0_lt.le ▸
        ((continuous_cutProfile P.ε ρ c₀).continuousOn.mul hu_r)).intervalIntegrable
    have h2 : IntervalIntegrable (fun r ↦ cutProfile P.ε ρ c₀ r * P.uOver) volume P.ε c₀ :=
      ((continuous_cutProfile P.ε ρ c₀).mul_const P.uOver).intervalIntegrable P.ε c₀
    rw [← intervalIntegral.integral_sub h1 h2]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hsub_pt τb (right_mem_Icc.mpr hτab.le), hsub_pt τa (left_mem_Icc.mpr hτab.le)]
  dsimp only [u] at hibp ⊢; linarith [hibp]

/-- Boundary-layer approximation error between `cutProfile P.ε ρ c₀` on `[\varepsilon, c_0]` and
the unweighted radial moment `r^2` on `[\varepsilon, s_\tau]`. -/
theorem cutProfile_endpoint_tail_est {P : AngiogenesisParams} {ρ c₀ S_max sτ : ℝ}
    {v : ℝ → ℝ} (hρ : 0 < ρ) (hac0 : P.ε + 2 * ρ ≤ c₀) (hc₀_s : c₀ ≤ sτ) (hs_S : sτ ≤ S_max)
    (hv_cont : ContinuousOn v (Icc P.ε sτ))
    (hv_lo : ∀ r ∈ Icc P.ε sτ, P.equilDensity ≤ v r)
    (hv_hi : ∀ r ∈ Icc P.ε sτ, v r ≤ P.uOver) :
    |(∫ r in P.ε..c₀, cutProfile P.ε ρ c₀ r * (v r - P.uOver)) -
        (∫ r in P.ε..sτ, r ^ 2 * (v r - P.uOver))| ≤
      2 * S_max ^ 2 * P.uOver * (ρ + (sτ - c₀)) := by
  have hεc : P.ε < c₀ := by linarith [P.ε_pos]
  have hv_bnd : ∀ r ∈ Icc P.ε sτ, |v r - P.uOver| ≤ P.uOver := fun r hr ↦ by
    have h1 := hv_hi r hr; have h2 := P.equilDensity_pos.le.trans (hv_lo r hr)
    rw [abs_le]; constructor <;> linarith
  have hi_v : ∀ (f : ℝ → ℝ), Continuous f → ∀ x y, P.ε ≤ x → x ≤ y → y ≤ sτ →
      IntervalIntegrable (fun r ↦ f r * (v r - P.uOver)) volume x y :=
    fun f hf x y hx hxy hy ↦ by
      have hc := hf.continuousOn.mul
        ((hv_cont.mono (Icc_subset_Icc hx hy)).sub (continuousOn_const (c := P.uOver)))
      rw [← uIcc_of_le hxy] at hc; exact hc.intervalIntegrable
  have hi1 := hi_v (fun r ↦ cutProfile P.ε ρ c₀ r - r ^ 2)
    ((continuous_cutProfile P.ε ρ c₀).sub (continuous_pow 2)) P.ε c₀ le_rfl hεc.le hc₀_s
  have hi2 := hi_v (fun r ↦ r ^ 2) (continuous_pow 2) c₀ sτ hεc.le hc₀_s le_rfl
  have hi_ζ := hi_v (cutProfile P.ε ρ c₀) (continuous_cutProfile P.ε ρ c₀) P.ε c₀ le_rfl
    hεc.le hc₀_s
  have hi_r2 := hi_v (fun r ↦ r ^ 2) (continuous_pow 2) P.ε c₀ le_rfl hεc.le hc₀_s
  rw [(intervalIntegral.integral_add_adjacent_intervals hi_r2 hi2).symm]
  have hrw : (∫ r in P.ε..c₀, cutProfile P.ε ρ c₀ r * (v r - P.uOver)) -
      ((∫ r in P.ε..c₀, r ^ 2 * (v r - P.uOver)) + ∫ r in c₀..sτ, r ^ 2 * (v r - P.uOver)) =
      (∫ r in P.ε..c₀, (cutProfile P.ε ρ c₀ r - r ^ 2) * (v r - P.uOver)) -
        ∫ r in c₀..sτ, r ^ 2 * (v r - P.uOver) := by
    have hcon := intervalIntegral.integral_congr (a := P.ε) (b := c₀) (μ := volume)
      (f := fun r ↦ cutProfile P.ε ρ c₀ r * (v r - P.uOver) - r ^ 2 * (v r - P.uOver))
      (g := fun r ↦ (cutProfile P.ε ρ c₀ r - r ^ 2) * (v r - P.uOver)) fun _ _ ↦ by ring
    rw [← hcon, intervalIntegral.integral_sub hi_ζ hi_r2]; ring
  rw [hrw]
  have hi_a : IntervalIntegrable (fun r ↦ (cutProfile P.ε ρ c₀ r - r ^ 2) * (v r - P.uOver))
      volume P.ε (P.ε + ρ) := hi1.mono_set (uIcc_subset_uIcc_left
    (by rw [uIcc_of_le hεc.le]; exact ⟨by linarith, by linarith⟩))
  have hi_mid : IntervalIntegrable (fun r ↦ (cutProfile P.ε ρ c₀ r - r ^ 2) * (v r - P.uOver))
      volume (P.ε + ρ) (c₀ - ρ) := by
    refine (hi1.mono_set (uIcc_subset_uIcc_right (by
      rw [uIcc_of_le hεc.le]; exact ⟨by linarith, by linarith⟩))).mono_set
      (uIcc_subset_uIcc_left ?_)
    rw [uIcc_of_le (by linarith : P.ε + ρ ≤ c₀)]; exact ⟨by linarith, by linarith⟩
  have hi_b : IntervalIntegrable (fun r ↦ (cutProfile P.ε ρ c₀ r - r ^ 2) * (v r - P.uOver))
      volume (c₀ - ρ) c₀ := hi1.mono_set (uIcc_subset_uIcc_right
    (by rw [uIcc_of_le hεc.le]; exact ⟨by linarith, by linarith⟩))
  have hi_am : IntervalIntegrable (fun r ↦ (cutProfile P.ε ρ c₀ r - r ^ 2) * (v r - P.uOver))
      volume P.ε (c₀ - ρ) := hi_a.trans hi_mid
  have hz_mid : (∫ r in (P.ε + ρ)..(c₀ - ρ),
      (cutProfile P.ε ρ c₀ r - r ^ 2) * (v r - P.uOver)) = 0 := by
    rw [← intervalIntegral.integral_zero (a := P.ε + ρ) (b := c₀ - ρ) (μ := volume)]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le (by linarith : P.ε + ρ ≤ c₀ - ρ)] at hr; unfold cutProfile
    rw [tailCube_zero_of_one_le (t := (r - P.ε) / ρ) ((one_le_div hρ).mpr (by linarith [hr.1])),
      tailCube_zero_of_one_le (t := (c₀ - r) / ρ) ((one_le_div hρ).mpr (by linarith [hr.2]))]
    ring
  have hb_side : ∀ {x y : ℝ}, P.ε ≤ x → x ≤ y → y ≤ c₀ →
      |∫ r in x..y, (cutProfile P.ε ρ c₀ r - r ^ 2) * (v r - P.uOver)| ≤
        S_max ^ 2 * P.uOver * (y - x) := fun {x y} hx hxy hy ↦ by
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y)
      (f := fun r ↦ (cutProfile P.ε ρ c₀ r - r ^ 2) * (v r - P.uOver)) (C := S_max ^ 2 * P.uOver)
      fun r hr ↦ by
      rw [uIoc_of_le hxy] at hr
      have hrm : r ∈ Icc P.ε c₀ := ⟨hx.trans hr.1.le, hr.2.trans hy⟩
      have h0 := cutProfile_nonneg P.ε_pos.le hρ hac0 hrm
      have h1 := cutProfile_le_sq P.ε ρ c₀ r
      have hdiff_le : |cutProfile P.ε ρ c₀ r - r ^ 2| ≤ S_max ^ 2 := by
        rw [abs_of_nonpos (by linarith), neg_sub]
        have hr2 : r ^ 2 ≤ S_max ^ 2 :=
          pow_le_pow_left₀ (P.ε_pos.le.trans hrm.1) (hrm.2.trans (hc₀_s.trans hs_S)) 2
        linarith
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hdiff_le (hv_bnd r ⟨hrm.1, hrm.2.trans hc₀_s⟩) (abs_nonneg _)
        (sq_nonneg S_max)
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] at hn
  have h_a := hb_side le_rfl (by linarith : P.ε ≤ P.ε + ρ) (by linarith)
  have h_b := hb_side (by linarith : P.ε ≤ c₀ - ρ) (by linarith) le_rfl
  have h_t : |∫ r in c₀..sτ, r ^ 2 * (v r - P.uOver)| ≤ S_max ^ 2 * P.uOver * (sτ - c₀) := by
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := c₀) (b := sτ)
      (f := fun r ↦ r ^ 2 * (v r - P.uOver)) (C := S_max ^ 2 * P.uOver) fun r hr ↦ by
      rw [uIoc_of_le hc₀_s] at hr; have hrm : r ∈ Icc P.ε sτ := ⟨hεc.le.trans hr.1.le, hr.2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg r)]
      exact mul_le_mul (pow_le_pow_left₀ (P.ε_pos.le.trans hrm.1) (hrm.2.trans hs_S) 2)
        (hv_bnd r hrm) (abs_nonneg _) (sq_nonneg S_max)
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hc₀_s)] at hn
  have h12 : (∫ r in P.ε..c₀, (cutProfile P.ε ρ c₀ r - r ^ 2) * (v r - P.uOver)) =
      (∫ r in P.ε..(P.ε + ρ), (cutProfile P.ε ρ c₀ r - r ^ 2) * (v r - P.uOver)) +
        ∫ r in (c₀ - ρ)..c₀, (cutProfile P.ε ρ c₀ r - r ^ 2) * (v r - P.uOver) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_am hi_b,
      ← intervalIntegral.integral_add_adjacent_intervals hi_a hi_mid, hz_mid, add_zero]
  rw [h12]
  have htri : |(∫ r in P.ε..(P.ε + ρ), (cutProfile P.ε ρ c₀ r - r ^ 2) * (v r - P.uOver)) +
      (∫ r in (c₀ - ρ)..c₀, (cutProfile P.ε ρ c₀ r - r ^ 2) * (v r - P.uOver)) -
      ∫ r in c₀..sτ, r ^ 2 * (v r - P.uOver)| ≤
      |∫ r in P.ε..(P.ε + ρ), (cutProfile P.ε ρ c₀ r - r ^ 2) * (v r - P.uOver)| +
      |∫ r in (c₀ - ρ)..c₀, (cutProfile P.ε ρ c₀ r - r ^ 2) * (v r - P.uOver)| +
      |∫ r in c₀..sτ, r ^ 2 * (v r - P.uOver)| :=
    (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hnonneg : 0 ≤ S_max ^ 2 * P.uOver * (sτ - c₀) :=
    mul_nonneg (mul_nonneg (sq_nonneg S_max) P.uOver_pos.le) (sub_nonneg.mpr hc₀_s)
  linarith [htri, h_a, h_b, h_t, hnonneg]

end Papers.arxiv_2607_05610
