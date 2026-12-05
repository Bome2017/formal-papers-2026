module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgia R. Weatherley, Adrianne L. Jenner,
   Michael C. Dallaston, "Invading and receding travelling waves of the Fisher-KPP equation with
   a mass-conserving, moving boundary", arXiv:2607.02779, https://arxiv.org/abs/2607.02779v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2607_02779.TravellingWaveExistence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Global Monotonicity, Continuity, Tangent Bounds, and Asymptotics of `U*(c)`

Formalizes the global regularity, strict anti-monotonicity, tangent-line lower bound
`1 - c < U*(c)`, exact derivative `U*'(0) = -1`, endpoint limits, and global bijection of the
front-density curve `c ↦ frontDensity c` (`U*(c)`) from Section 2.2 (Fig. 3c), Section 3, and
Section 6 Discussion of Georgia R. Weatherley, Adrianne L. Jenner, and Michael C. Dallaston,
*Invading and receding travelling waves of the Fisher-KPP equation with a mass-conserving, moving
boundary* (`arXiv:2607.02779`).

## Main declarations

* `one_sub_two_mul_lt_frontDensity`, `one_sub_lt_frontDensity`
* `strictAntiOn_frontDensity`, `continuousOn_frontDensity`, `hasDerivAt_frontDensity_zero`
* `tendsto_frontDensity_two_left`, `tendsto_frontDensity_atBot`,
  `tendsto_frontDensity_div_neg_atBot`, `bijOn_frontDensity`

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_2607_02779

private lemma tendsto_id_nhdsGT_zero : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma le_of_monotoneOn_Ioc_tendsto {g : ℝ → ℝ} {b L : ℝ} (hb : 0 < b)
    (hmono : MonotoneOn g (Ioc 0 b)) (hlim : Tendsto g (𝓝[>] 0) (𝓝 L)) : L ≤ g b :=
  le_of_tendsto_of_tendsto hlim tendsto_const_nhds
    (eventually_of_mem (Ioo_mem_nhdsGT hb) fun _ ht ↦ hmono ⟨ht.1, ht.2.le⟩ ⟨hb, le_rfl⟩ ht.2.le)

private lemma inv_phaseVelocity_le_self {c x₀ : ℝ} (hc0 : 0 < c) (hx₀_le1 : x₀ ≤ 1)
    {w : ℝ → ℝ} (hw : ODE.IsUnstableSaddleBranch invCutoff c w)
    (hx₀ : x₀ ∈ w '' ODE.saddleRisingDomain w) :
    ∀ t ∈ Ioc 0 x₀, ODE.phaseVelocityProfile w t ≤ t := by
  have hsub := ODE.Ioc_subset_image_saddleRisingDomain hw hx₀
  intro t ht
  have hanti :
      AntitoneOn (fun r ↦ ODE.phaseVelocityProfile w r ^ 2 / 2 - r ^ 2 / 2) (Ioc 0 t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 t)
      (fun r hr ↦ ((ODE.hasDerivAt_half_sq_phaseVelocityProfile hw.sol
        (hsub ⟨hr.1, hr.2.trans ht.2⟩)).continuousAt.sub
          ((continuousAt_id.pow 2).div_const 2)).continuousWithinAt)
      (fun r hr ↦ by
        have hr' : r ∈ Ioo 0 t := by simpa [interior_Ioc] using hr
        exact ((ODE.hasDerivAt_half_sq_phaseVelocityProfile hw.sol
          (hsub ⟨hr'.1, hr'.2.le.trans ht.2⟩)).sub
            (((hasDerivAt_pow 2 r).div_const 2).congr_deriv (by ring))).hasDerivWithinAt)
      (fun r hr ↦ by
        have hr' : r ∈ Ioo 0 t := by simpa [interior_Ioc] using hr
        rw [invCutoff_of_mem_Icc ⟨hr'.1.le, (hr'.2.le.trans ht.2).trans hx₀_le1⟩]
        nlinarith [ODE.phaseVelocityProfile_pos hw.sol.differentiable
          (hsub ⟨hr'.1, hr'.2.le.trans ht.2⟩), hr'.1])
  have hlim0 : Tendsto (fun r ↦ ODE.phaseVelocityProfile w r ^ 2 / 2 - r ^ 2 / 2)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((ODE.tendsto_phaseVelocityProfile_zero hw).pow 2 |>.div_const 2).sub
      ((tendsto_id_nhdsGT_zero.pow 2).div_const 2)
  have hle : ODE.phaseVelocityProfile w t ^ 2 / 2 - t ^ 2 / 2 ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim0
      (eventually_of_mem (Ioo_mem_nhdsGT ht.1) fun r hr ↦
        hanti ⟨hr.1, hr.2.le⟩ ⟨ht.1, le_rfl⟩ hr.2.le)
  nlinarith [ODE.phaseVelocityProfile_pos hw.sol.differentiable (hsub ht), ht.1]

/-- Extract the invading saddle branch `w`, full image `1 ∈ w '' saddleRisingDomain w`, and
matching condition `V(1 - U*(c)) = c * U*(c)` for `0 < c < 2`. -/
private lemma exists_invPhaseData {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2) :
    ∃ w : ℝ → ℝ, ODE.IsUnstableSaddleBranch invCutoff c w ∧
      (1 : ℝ) ∈ w '' ODE.saddleRisingDomain w ∧
      ODE.phaseVelocityProfile w (1 - frontDensity c) = c * frontDensity c := by
  obtain ⟨U, hU, _⟩ := exists_unique_profile_of_lt_two hc2
  have hU0 : frontDensity c = U 0 := frontDensity_eq_of_profile hc2 hU
  have hUflux := ((isNormalizedMassConservingProfile_iff c U).mp hU).2.2.1
  obtain ⟨w, hw, hw_eq, hdw_eq, hw_dom⟩ := exists_invBranch_of_profile hc0 hU
  obtain ⟨s₁, hs₁_eq, hs₁_dom⟩ := invBranch_hits_one hc0 hc2 hw
  refine ⟨w, hw, ⟨s₁, hs₁_dom, hs₁_eq⟩, ?_⟩
  calc ODE.phaseVelocityProfile w (1 - frontDensity c)
      = ODE.phaseVelocityProfile w (w 0) := by rw [hU0, hw_eq 0 le_rfl]
    _ = deriv w 0 := ODE.phaseVelocityProfile_eq_deriv hw.sol.differentiable hw_dom
    _ = c * frontDensity c := by rw [hdw_eq 0 le_rfl, hUflux, hU0]; ring

private lemma strictMonoOn_invShift {c : ℝ} {w : ℝ → ℝ}
    (hw : ODE.IsUnstableSaddleBranch invCutoff c w)
    (h1 : (1 : ℝ) ∈ w '' ODE.saddleRisingDomain w) :
    StrictMonoOn (fun t ↦ ODE.phaseVelocityProfile w t - c * (1 - t)) (Ioc 0 1) := by
  have hsub := ODE.Ioc_subset_image_saddleRisingDomain hw h1
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 1)
    (fun _ ht ↦ ((ODE.hasDerivAt_phaseVelocityProfile hw.sol (hsub ht)).continuousAt.sub
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))).continuousWithinAt)
    fun t ht ↦ by
      have ht' : t ∈ Ioo 0 1 := by simpa [interior_Ioc] using ht
      have hd : HasDerivAt (fun x ↦ ODE.phaseVelocityProfile w x - c * (1 - x))
          (t * (1 - t) / ODE.phaseVelocityProfile w t) t := by
        refine ((ODE.hasDerivAt_phaseVelocityProfile hw.sol (hsub ⟨ht'.1, ht'.2.le⟩)).sub
          (((hasDerivAt_id t).const_sub 1).const_mul c)).congr_deriv ?_
        rw [invCutoff_of_mem_Icc ⟨ht'.1.le, ht'.2.le⟩]; ring
      rw [hd.deriv]
      exact div_pos (mul_pos ht'.1 (sub_pos.mpr ht'.2))
        (ODE.phaseVelocityProfile_pos hw.sol.differentiable (hsub ⟨ht'.1, ht'.2.le⟩))

/-- Explicit lower bound for small positive speeds (`0 < c < 1 / 4`): `1 - 2 c < U*(c)`. -/
theorem one_sub_two_mul_lt_frontDensity {c : ℝ} (hc0 : 0 < c) (hc4 : c < 1 / 4) :
    1 - 2 * c < frontDensity c := by
  have hc2 : c < 2 := by linarith
  obtain ⟨w, hw, h1_img, hVx⟩ := exists_invPhaseData hc0 hc2
  have hsub := ODE.Ioc_subset_image_saddleRisingDomain hw h1_img
  have hpos := frontDensity_mem_Ioo_of_pos hc0 hc2
  set xStar := 1 - frontDensity c
  have hxStar : xStar ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hpos.2], by linarith [hpos.1]⟩
  by_contra hnot; push Not at hnot
  have h2c_le : 2 * c ≤ xStar := by dsimp [xStar]; linarith
  have hV_le_x := inv_phaseVelocity_le_self hc0 le_rfl hw h1_img
  have hmono_E : MonotoneOn (fun t ↦ ODE.phaseVelocityProfile w t ^ 2 / 2 -
      ((1 - c) * t ^ 2 / 2 - t ^ 3 / 3)) (Ioc 0 (2 * c)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 (2 * c))
      (fun t ht ↦ ((ODE.hasDerivAt_half_sq_phaseVelocityProfile hw.sol
        (hsub ⟨ht.1, (ht.2.trans h2c_le).trans hxStar.2.le⟩)).continuousAt.sub
          (((continuousAt_const.mul (continuousAt_id.pow 2)).div_const 2).sub
            ((continuousAt_id.pow 3).div_const 3))).continuousWithinAt)
      (f' := fun t ↦ (-c * ODE.phaseVelocityProfile w t - invCutoff t) - ((1 - c) * t - t ^ 2))
      (fun t ht ↦ by
        have ht' : t ∈ Ioo 0 (2 * c) := by simpa [interior_Ioc] using ht
        exact ((ODE.hasDerivAt_half_sq_phaseVelocityProfile hw.sol
          (hsub ⟨ht'.1, (ht'.2.le.trans h2c_le).trans hxStar.2.le⟩)).sub
            (((((hasDerivAt_pow 2 t).const_mul (1 - c)).div_const 2).sub
              ((hasDerivAt_pow 3 t).div_const 3)).congr_deriv (by ring))).hasDerivWithinAt)
      (fun t ht ↦ by
        have ht' : t ∈ Ioo 0 (2 * c) := by simpa [interior_Ioc] using ht
        have htm : t ∈ Ioc 0 1 := ⟨ht'.1, (ht'.2.le.trans h2c_le).trans hxStar.2.le⟩
        rw [invCutoff_of_mem_Icc ⟨htm.1.le, htm.2⟩]; nlinarith [hV_le_x t htm])
  have hlimE : Tendsto (fun t ↦ ODE.phaseVelocityProfile w t ^ 2 / 2 -
      ((1 - c) * t ^ 2 / 2 - t ^ 3 / 3)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((ODE.tendsto_phaseVelocityProfile_zero hw).pow 2 |>.div_const 2).sub
      ((((tendsto_const_nhds (x := 1 - c)).mul (tendsto_id_nhdsGT_zero.pow 2)).div_const 2).sub
        ((tendsto_id_nhdsGT_zero.pow 3).div_const 3))
  have hE2c : 0 ≤ ODE.phaseVelocityProfile w (2 * c) ^ 2 / 2 -
      ((1 - c) * (2 * c) ^ 2 / 2 - (2 * c) ^ 3 / 3) :=
    le_of_monotoneOn_Ioc_tendsto (b := 2 * c) (by linarith) hmono_E hlimE
  have hV2c_gt : c * (1 - 2 * c) < ODE.phaseVelocityProfile w (2 * c) := by
    nlinarith [ODE.phaseVelocityProfile_pos hw.sol.differentiable
      (hsub ⟨by linarith, h2c_le.trans hxStar.2.le⟩)]
  have hG := (strictMonoOn_invShift hw h1_img).monotoneOn
    ⟨by linarith, h2c_le.trans hxStar.2.le⟩ ⟨hxStar.1, hxStar.2.le⟩ h2c_le
  linarith [show 1 - xStar = frontDensity c by dsimp [xStar]; ring]

/-! ### 1. Strict Anti-Monotonicity, Continuity, Limits, and Bijection -/

private lemma phaseVelocity_sub_le_of_nonpos {f : ℝ → ℝ} {c₁ c₂ x₀ : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0) (hd0 : deriv f 0 < 0) (hc : c₁ < c₂)
    (hf_np : ∀ x ∈ Ioo 0 x₀, f x ≤ 0)
    (hu₁ : ODE.IsUnstableSaddleBranch f c₁ u₁) (hu₂ : ODE.IsUnstableSaddleBranch f c₂ u₂)
    (hx₁ : x₀ ∈ u₁ '' ODE.saddleRisingDomain u₁) (hx₂ : x₀ ∈ u₂ '' ODE.saddleRisingDomain u₂) :
    ∀ x ∈ Ioc 0 x₀,
      ODE.phaseVelocityProfile u₁ x - ODE.phaseVelocityProfile u₂ x ≤ (c₂ - c₁) * x := by
  have hsub₁ := ODE.Ioc_subset_image_saddleRisingDomain hu₁ hx₁
  have hsub₂ := ODE.Ioc_subset_image_saddleRisingDomain hu₂ hx₂
  have hlt := ODE.phaseVelocity_lt_of_damping_lt hf hf0 hd0 hc hu₁ hu₂ hx₁ hx₂
  let w : ℝ → ℝ := fun t ↦
    (ODE.phaseVelocityProfile u₁ t - ODE.phaseVelocityProfile u₂ t) - (c₂ - c₁) * t
  have hw_deriv : ∀ t ∈ Ioo 0 x₀, HasDerivAt w
      (f t * (ODE.phaseVelocityProfile u₁ t - ODE.phaseVelocityProfile u₂ t) /
        (ODE.phaseVelocityProfile u₁ t * ODE.phaseVelocityProfile u₂ t)) t := fun t ht ↦ by
    have ht1 := hsub₁ ⟨ht.1, ht.2.le⟩; have ht2 := hsub₂ ⟨ht.1, ht.2.le⟩
    have hp1 := ODE.phaseVelocityProfile_pos hu₁.sol.differentiable ht1
    have hp2 := ODE.phaseVelocityProfile_pos hu₂.sol.differentiable ht2
    refine (((ODE.hasDerivAt_phaseVelocityProfile hu₁.sol ht1).sub
      (ODE.hasDerivAt_phaseVelocityProfile hu₂.sol ht2)).sub
        ((hasDerivAt_id t).const_mul (c₂ - c₁))).congr_deriv ?_
    field_simp [hp1.ne', hp2.ne']; ring
  intro x hx
  have hw_lim : Tendsto w (𝓝[>] 0) (𝓝 0) := by
    simpa [w] using ((ODE.tendsto_phaseVelocityProfile_zero hu₁).sub
      (ODE.tendsto_phaseVelocityProfile_zero hu₂)).sub
        ((tendsto_const_nhds (x := c₂ - c₁)).mul tendsto_id_nhdsGT_zero)
  have hw_np : w x ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hw_lim
    (eventually_of_mem (Ioo_mem_nhdsGT hx.1) fun a ha ↦ by
      have hsub_ab : Icc a x ⊆ Ioc 0 x₀ := fun _ ht ↦ ⟨ha.1.trans_le ht.1, ht.2.trans hx.2⟩
      exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a x)
        (fun _ ht ↦ (((ODE.hasDerivAt_phaseVelocityProfile hu₁.sol
            (hsub₁ (hsub_ab ht))).continuousAt.sub
          (ODE.hasDerivAt_phaseVelocityProfile hu₂.sol (hsub₂ (hsub_ab ht))).continuousAt).sub
            (continuousAt_const.mul continuousAt_id)).continuousWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hw_deriv t ⟨ha.1.trans ht.1, ht.2.trans_le hx.2⟩).hasDerivWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          have htoo : t ∈ Ioo 0 x₀ := ⟨ha.1.trans ht.1, ht.2.trans_le hx.2⟩
          have hp1 :=
            ODE.phaseVelocityProfile_pos hu₁.sol.differentiable (hsub₁ ⟨htoo.1, htoo.2.le⟩)
          have hp2 :=
            ODE.phaseVelocityProfile_pos hu₂.sol.differentiable (hsub₂ ⟨htoo.1, htoo.2.le⟩)
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (hf_np t htoo)
              (sub_pos.mpr (hlt t ⟨htoo.1, htoo.2.le⟩)).le)
            (mul_pos hp1 hp2).le)
        (left_mem_Icc.mpr ha.2.le) (right_mem_Icc.mpr ha.2.le) ha.2.le)
  dsimp [w] at hw_np; linarith

/-- Combined strict anti-monotonicity and local Lipschitz bound on `(0, 2)`. -/
private lemma frontDensity_lt_and_sub_le_of_pos {c₁ c₂ : ℝ} (hc1 : 0 < c₁) (hlt : c₁ < c₂)
    (hc2 : c₂ < 2) :
    frontDensity c₂ < frontDensity c₁ ∧
      frontDensity c₁ - frontDensity c₂ ≤ (c₂ - c₁) / frontDensity c₂ := by
  have hc1_2 : c₁ < 2 := hlt.trans hc2; have hc2_0 : 0 < c₂ := hc1.trans hlt
  obtain ⟨w₁, hw₁, h1_img1, hV₁⟩ := exists_invPhaseData hc1 hc1_2
  obtain ⟨w₂, hw₂, h1_img2, hV₂⟩ := exists_invPhaseData hc2_0 hc2
  have hsub₂ := ODE.Ioc_subset_image_saddleRisingDomain hw₂ h1_img2
  have hU₁ := frontDensity_mem_Ioo_of_pos hc1 hc1_2
  have hU₂ := frontDensity_mem_Ioo_of_pos hc2_0 hc2
  set x₁ := 1 - frontDensity c₁; set x₂ := 1 - frontDensity c₂
  have hx₁ : x₁ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hU₁.2], by linarith [hU₁.1]⟩
  have hx₂ : x₂ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hU₂.2], by linarith [hU₂.1]⟩
  have hd0 : deriv invCutoff 0 < 0 := by rw [(hasDerivAt_invCutoff 0).deriv]; norm_num
  have hV_lt := ODE.phaseVelocity_lt_of_damping_lt contDiff_invCutoff invCutoff_zero
    hd0 hlt hw₁ hw₂ h1_img1 h1_img2 x₁ ⟨hx₁.1, hx₁.2.le⟩
  have hF₂_mono := strictMonoOn_invShift hw₂ h1_img2
  have hx₁_lt_x₂ : x₁ < x₂ := by
    by_contra hge
    have h1 := hF₂_mono.monotoneOn ⟨hx₂.1, hx₂.2.le⟩ ⟨hx₁.1, hx₁.2.le⟩ (not_lt.mp hge)
    nlinarith [hU₁.1]
  have hlip := phaseVelocity_sub_le_of_nonpos contDiff_invCutoff invCutoff_zero hd0 hlt
    (fun t ht ↦ by rw [invCutoff_of_mem_Icc ⟨ht.1.le, ht.2.le⟩]; nlinarith [ht.1, ht.2])
    hw₁ hw₂ h1_img1 h1_img2 x₁ ⟨hx₁.1, hx₁.2.le⟩
  have hV₂_le := inv_phaseVelocity_le_self hc2_0 le_rfl hw₂ h1_img2
  have hmono_diff : MonotoneOn (fun t ↦ (ODE.phaseVelocityProfile w₂ t - c₂ * (1 - t)) -
      frontDensity c₂ * t) (Icc x₁ x₂) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x₁ x₂)
      (fun _ ht ↦ (((ODE.hasDerivAt_phaseVelocityProfile hw₂.sol
        (hsub₂ ⟨hx₁.1.trans_le ht.1, ht.2.trans hx₂.2.le⟩)).continuousAt.sub
          (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))).sub
            (continuousAt_const.mul continuousAt_id)).continuousWithinAt)
      (f' := fun t ↦ t * (1 - t) / ODE.phaseVelocityProfile w₂ t - frontDensity c₂)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have htm : t ∈ Ioc 0 1 := ⟨hx₁.1.trans ht.1, ht.2.le.trans hx₂.2.le⟩
        refine (((ODE.hasDerivAt_phaseVelocityProfile hw₂.sol (hsub₂ htm)).sub
          (((hasDerivAt_id t).const_sub 1).const_mul c₂)).sub
            ((hasDerivAt_id t).const_mul (frontDensity c₂))).congr_deriv ?_ |>.hasDerivWithinAt
        rw [invCutoff_of_mem_Icc ⟨htm.1.le, htm.2⟩]; ring)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have htm : t ∈ Ioc 0 1 := ⟨hx₁.1.trans ht.1, ht.2.le.trans hx₂.2.le⟩
        have hVt := ODE.phaseVelocityProfile_pos hw₂.sol.differentiable (hsub₂ htm)
        rw [sub_nonneg, le_div_iff₀ hVt]
        nlinarith [hV₂_le t htm, ht.2, hU₂.1, show frontDensity c₂ = 1 - x₂ by dsimp [x₂]; ring])
  have hineq := hmono_diff (left_mem_Icc.mpr hx₁_lt_x₂.le) (right_mem_Icc.mpr hx₁_lt_x₂.le)
    hx₁_lt_x₂.le
  dsimp only at hineq
  refine ⟨by dsimp [x₁, x₂] at hx₁_lt_x₂; linarith, ?_⟩
  rw [le_div_iff₀ hU₂.1]
  nlinarith [show frontDensity c₁ - frontDensity c₂ = x₂ - x₁ by dsimp [x₁, x₂]; ring]

/-- Combined strict anti-monotonicity and local Lipschitz bound on `(-∞, 0)`. -/
private lemma frontDensity_lt_and_sub_le_of_neg {c₁ c₂ : ℝ} (hlt : c₁ < c₂) (hc2 : c₂ < 0) :
    frontDensity c₂ < frontDensity c₁ ∧
      frontDensity c₁ - frontDensity c₂ ≤
        (-c₁) * frontDensity c₂ / (frontDensity c₂ - 1) * (c₂ - c₁) := by
  have hc1 : c₁ < 0 := hlt.trans hc2
  obtain ⟨U₁, hU₁, _⟩ := exists_unique_profile_of_lt_two (hc1.trans two_pos)
  obtain ⟨U₂, hU₂, _⟩ := exists_unique_profile_of_lt_two (hc2.trans two_pos)
  rw [frontDensity_eq_of_profile (hc1.trans two_pos) hU₁,
    frontDensity_eq_of_profile (hc2.trans two_pos) hU₂]
  have hU₁flux := ((isNormalizedMassConservingProfile_iff c₁ U₁).mp hU₁).2.2.1
  have hU₂flux := ((isNormalizedMassConservingProfile_iff c₂ U₂).mp hU₂).2.2.1
  let M : ℝ := max (2 + 2 * (-c₁)) (max (U₁ 0) (U₂ 0))
  have hM : 0 < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hM1 : Real.sqrt 2 * (-c₁) < M := by
    have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
    exact (by nlinarith : Real.sqrt 2 * (-c₁) < 2 + 2 * (-c₁)).trans_le (le_max_left _ _)
  have hU₁M : U₁ 0 - 1 ≤ M := by
    linarith [le_max_right (2 + 2 * (-c₁)) (max (U₁ 0) (U₂ 0)), le_max_left (U₁ 0) (U₂ 0)]
  have hU₂M : U₂ 0 - 1 ≤ M := by
    linarith [le_max_right (2 + 2 * (-c₁)) (max (U₁ 0) (U₂ 0)), le_max_right (U₁ 0) (U₂ 0)]
  obtain ⟨w₁, hw₁, hw₁_eq, hdw₁_eq, hw₁_dom⟩ := exists_recBranch_of_profile hc1 hM hU₁ hU₁M
  obtain ⟨w₂, hw₂, hw₂_eq, hdw₂_eq, hw₂_dom⟩ := exists_recBranch_of_profile hc2 hM hU₂ hU₂M
  set x₁ := U₁ 0 - 1; set x₂ := U₂ 0 - 1
  have hx₁ : 0 < x₁ := sub_pos.mpr (profile_range_and_deriv_of_neg hc1 hU₁ 0 le_rfl).1
  have hx₂ : 0 < x₂ := sub_pos.mpr (profile_range_and_deriv_of_neg hc2 hU₂ 0 le_rfl).1
  have himg₁ := (recBranch_unique_truncation hc1 hM1 hw₁).1
  have himg₂ : x₂ ∈ w₂ '' ODE.saddleRisingDomain w₂ := ⟨0, hw₂_dom, hw₂_eq 0 le_rfl⟩
  have hV₁ : ODE.phaseVelocityProfile w₁ x₁ = (-c₁) * (1 + x₁) := by
    calc ODE.phaseVelocityProfile w₁ x₁
        = ODE.phaseVelocityProfile w₁ (w₁ 0) := by rw [hw₁_eq 0 le_rfl]
      _ = deriv w₁ 0 := ODE.phaseVelocityProfile_eq_deriv hw₁.sol.differentiable hw₁_dom
      _ = (-c₁) * (1 + x₁) := by rw [hdw₁_eq 0 le_rfl, hU₁flux]; dsimp [x₁]; ring
  have hV₂ : ODE.phaseVelocityProfile w₂ x₂ = (-c₂) * (1 + x₂) := by
    calc ODE.phaseVelocityProfile w₂ x₂
        = ODE.phaseVelocityProfile w₂ (w₂ 0) := by rw [hw₂_eq 0 le_rfl]
      _ = deriv w₂ 0 := ODE.phaseVelocityProfile_eq_deriv hw₂.sol.differentiable hw₂_dom
      _ = (-c₂) * (1 + x₂) := by rw [hdw₂_eq 0 le_rfl, hU₂flux]; dsimp [x₂]; ring
  have hd0M : deriv (recCutoff M) 0 < 0 := by
    rw [(hasDerivAt_recCutoff hM 0).deriv, show (projIcc (0 : ℝ) M hM.le 0 : ℝ) = 0 from
      congrArg Subtype.val (projIcc_left hM.le)]; norm_num
  have hVlt := ODE.phaseVelocity_lt_of_damping_lt (contDiff_recCutoff hM) (recCutoff_zero hM.le)
    hd0M hlt hw₁ hw₂ (himg₁ x₂ hx₂) himg₂ x₂ ⟨hx₂, le_rfl⟩
  have hlip := phaseVelocity_sub_le_of_nonpos (contDiff_recCutoff hM) (recCutoff_zero hM.le)
    hd0M hlt (fun _ hx ↦ (recCutoff_neg_of_pos hM hx.1).le) hw₁ hw₂ (himg₁ x₂ hx₂) himg₂ x₂
    ⟨hx₂, le_rfl⟩
  have hG₁_d : ∀ t ∈ Ioc 0 M, HasDerivAt (fun x ↦ ODE.phaseVelocityProfile w₁ x + c₁ * (1 + x))
      (t * (1 + t) / ODE.phaseVelocityProfile w₁ t) t := fun t ht ↦ by
    refine ((ODE.hasDerivAt_phaseVelocityProfile hw₁.sol (himg₁ t ht.1)).add
      (((hasDerivAt_id t).const_add 1).const_mul c₁)).congr_deriv ?_
    rw [recCutoff_of_mem_Icc ⟨ht.1.le, ht.2⟩]; ring
  have hG₁_mono :
      StrictMonoOn (fun x ↦ ODE.phaseVelocityProfile w₁ x + c₁ * (1 + x)) (Ioc 0 M) :=
    strictMonoOn_of_deriv_pos (convex_Ioc 0 M)
      (fun _ ht ↦ (hG₁_d _ ht).continuousAt.continuousWithinAt) fun t ht ↦ by
        have ht' : t ∈ Ioo 0 M := by simpa [interior_Ioc] using ht
        rw [(hG₁_d t ⟨ht'.1, ht'.2.le⟩).deriv]
        exact div_pos (mul_pos ht'.1 (by linarith [ht'.1]))
          (ODE.phaseVelocityProfile_pos hw₁.sol.differentiable (himg₁ t ht'.1))
  have hx₂_lt_x₁ : x₂ < x₁ := by
    by_contra hge
    linarith [hG₁_mono.monotoneOn ⟨hx₁, hU₁M⟩ ⟨hx₂, hU₂M⟩ (not_lt.mp hge)]
  have hmono_diff : MonotoneOn (fun t ↦ (ODE.phaseVelocityProfile w₁ t + c₁ * (1 + t)) -
      x₂ / (-c₁) * t) (Icc x₂ x₁) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x₂ x₁)
      (fun t ht ↦ ((hG₁_d t ⟨hx₂.trans_le ht.1, ht.2.trans hU₁M⟩).continuousAt.sub
        (continuousAt_const.mul continuousAt_id)).continuousWithinAt)
      (f' := fun t ↦ t * (1 + t) / ODE.phaseVelocityProfile w₁ t - x₂ / (-c₁))
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact ((hG₁_d t ⟨hx₂.trans ht.1, ht.2.le.trans hU₁M⟩).sub
          (((hasDerivAt_id t).const_mul (x₂ / (-c₁))).congr_deriv (by ring))).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht; have ht0 : 0 < t := hx₂.trans ht.1
        have hp := ODE.phaseVelocityProfile_pos hw₁.sol.differentiable (himg₁ t ht0)
        have hGt_np : ODE.phaseVelocityProfile w₁ t + c₁ * (1 + t) ≤ 0 := by
          have := hG₁_mono.monotoneOn ⟨ht0, ht.2.le.trans hU₁M⟩ ⟨hx₁, hU₁M⟩ ht.2.le; linarith
        rw [sub_nonneg, div_le_div_iff₀ (neg_pos.mpr hc1) hp]; nlinarith [ht.1])
  have hineq := hmono_diff (left_mem_Icc.mpr hx₂_lt_x₁.le) (right_mem_Icc.mpr hx₂_lt_x₁.le)
    hx₂_lt_x₁.le
  dsimp only at hineq
  have hbound : x₂ / (-c₁) * (x₁ - x₂) ≤ (c₂ - c₁) * (1 + x₂) := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hbound (div_nonneg (neg_pos.mpr hc1).le hx₂.le)
  have hL : (-c₁) / x₂ * (x₂ / (-c₁) * (x₁ - x₂)) = U₁ 0 - U₂ 0 := by
    rw [show (-c₁) / x₂ * (x₂ / (-c₁) * (x₁ - x₂)) = x₁ - x₂ by field_simp [hc1.ne, hx₂.ne']]
    dsimp [x₁, x₂]; ring
  have hR : (-c₁) / x₂ * ((c₂ - c₁) * (1 + x₂)) = (-c₁) * U₂ 0 / (U₂ 0 - 1) * (c₂ - c₁) := by
    rw [show 1 + x₂ = U₂ 0 by dsimp [x₂]; ring]; dsimp [x₂]; field_simp [hx₂.ne']
  exact ⟨by dsimp [x₁, x₂] at hx₂_lt_x₁; linarith, by linarith⟩

/-- **Strict anti-monotonicity of `frontDensity`** on `(-∞, 2)` (Section 2.2, Fig. 3c). -/
theorem strictAntiOn_frontDensity : StrictAntiOn frontDensity (Iio 2) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  rcases lt_trichotomy c₁ 0 with hc1_neg | rfl | hc1_pos
  · rcases lt_trichotomy c₂ 0 with hc2_neg | rfl | hc2_pos
    · exact (frontDensity_lt_and_sub_le_of_neg hlt hc2_neg).1
    · rw [frontDensity_zero]; exact one_lt_frontDensity_of_neg hc1_neg
    · exact (frontDensity_mem_Ioo_of_pos hc2_pos hc₂).2.trans (one_lt_frontDensity_of_neg hc1_neg)
  · rw [frontDensity_zero]; exact (frontDensity_mem_Ioo_of_pos hlt hc₂).2
  · exact (frontDensity_lt_and_sub_le_of_pos hc1_pos hlt hc₂).1

private lemma abs_sub_lt_of_anti_lip {f : ℝ → ℝ} {c x L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (hdist : |x - c| < ε / (2 * L))
    (hleft : x < c → 0 ≤ f x - f c ∧ f x - f c ≤ L * (c - x))
    (hright : c < x → 0 ≤ f c - f x ∧ f c - f x ≤ L * (x - c)) : |f x - f c| < ε := by
  rcases lt_trichotomy x c with hxc | rfl | hcx
  · obtain ⟨hnn, hle⟩ := hleft hxc; rw [abs_of_nonneg hnn]
    calc f x - f c ≤ L * (c - x) := hle
      _ < L * (ε / (2 * L)) := mul_lt_mul_of_pos_left (by linarith [(abs_lt.mp hdist).1]) hL
      _ = ε / 2 := by field_simp [hL.ne']
      _ < ε := half_lt_self hε
  · simp [hε]
  · obtain ⟨hnn, hle⟩ := hright hcx; rw [← abs_neg, neg_sub, abs_of_nonneg hnn]
    calc f c - f x ≤ L * (x - c) := hle
      _ < L * (ε / (2 * L)) := mul_lt_mul_of_pos_left (by linarith [(abs_lt.mp hdist).2]) hL
      _ = ε / 2 := by field_simp [hL.ne']
      _ < ε := half_lt_self hε

/-- **Continuity of `frontDensity`** on `(-∞, 2)`. -/
theorem continuousOn_frontDensity : ContinuousOn frontDensity (Iio 2) := by
  intro c hc; refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]; intro ε hε
  rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
  · let a := c / 2; have ha_neg : a < 0 := by dsimp [a]; linarith
    have hfa_gt1 := one_lt_frontDensity_of_neg ha_neg
    have hfc_pos : 0 < frontDensity c := zero_lt_one.trans (one_lt_frontDensity_of_neg hc_neg)
    have h2c_pos : 0 < -(2 * c) := by linarith
    let L := (-(2 * c)) * frontDensity c / (frontDensity a - 1)
    have hL : 0 < L := div_pos (mul_pos h2c_pos hfc_pos) (sub_pos.mpr hfa_gt1)
    refine ⟨min (-c / 2) (ε / (2 * L)), lt_min (by linarith) (by positivity), fun x hx ↦ ?_⟩
    rw [Real.dist_eq] at hx ⊢
    have hx_a : x < a := by
      dsimp [a]; linarith [(abs_lt.mp hx).2, min_le_left (-c / 2) (ε / (2 * L))]
    have hx_2c : 2 * c < x := by
      linarith [(abs_lt.mp hx).1, min_le_left (-c / 2) (ε / (2 * L))]
    have hseg_neg : ∀ {u v}, 2 * c < u → u < v → c ≤ v → v < a →
        0 ≤ frontDensity u - frontDensity v ∧ frontDensity u - frontDensity v ≤ L * (v - u) :=
      fun {u v} hu huv hcv hv ↦ by
        have hv0 : v < 0 := hv.trans ha_neg
        have hseg := frontDensity_lt_and_sub_le_of_neg huv hv0
        have hfv_le : frontDensity v ≤ frontDensity c :=
          strictAntiOn_frontDensity.antitoneOn (hc_neg.trans two_pos) (hv0.trans two_pos) hcv
        have hden : frontDensity a - 1 < frontDensity v - 1 := sub_lt_sub_right
          (strictAntiOn_frontDensity (hv0.trans two_pos) (ha_neg.trans two_pos) hv) 1
        have hcoef : (-u) * frontDensity v / (frontDensity v - 1) ≤ L :=
          (div_le_div_of_nonneg_right (mul_le_mul (by linarith) hfv_le
            (zero_lt_one.trans (one_lt_frontDensity_of_neg hv0)).le h2c_pos.le)
            (sub_pos.mpr (one_lt_frontDensity_of_neg hv0)).le).trans
            (div_le_div_of_nonneg_left (mul_pos h2c_pos hfc_pos).le (sub_pos.mpr hfa_gt1) hden.le)
        exact ⟨sub_nonneg.mpr hseg.1.le,
          hseg.2.trans (mul_le_mul_of_nonneg_right hcoef (sub_pos.mpr huv).le)⟩
    exact abs_sub_lt_of_anti_lip hL hε (hx.trans_le (min_le_right _ _))
      (fun hxc ↦ hseg_neg hx_2c hxc le_rfl (by dsimp [a]; linarith))
      (fun hcx ↦ hseg_neg (by linarith) hcx hcx.le hx_a)
  · refine ⟨min (1 / 4) (ε / 2), lt_min (by norm_num) (half_pos hε), fun x hx ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hx; rw [Real.dist_eq, frontDensity_zero]
    have hx4 : |x| < 1 / 4 := hx.trans_le (min_le_left _ _)
    have hxε : |x| < ε / 2 := hx.trans_le (min_le_right _ _)
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
      rw [abs_of_neg hx_neg] at hxε
      rw [abs_of_pos (sub_pos.mpr (one_lt_frontDensity_of_neg hx_neg))]
      nlinarith [frontDensity_lt_one_add_sqrt_two_mul_neg hx_neg]
    · simp [hε]
    · rw [abs_of_pos hx_pos] at hx4 hxε
      rw [abs_of_neg (sub_neg.mpr (frontDensity_mem_Ioo_of_pos hx_pos (by linarith)).2)]
      linarith [one_sub_two_mul_lt_frontDensity hx_pos hx4]
  · let b := (c + 2) / 2; have hb2 : b < 2 := by dsimp [b]; linarith [hc.out]
    have hc_lt_b : c < b := by dsimp [b]; linarith [hc.out]
    have hfb : 0 < frontDensity b := (frontDensity_mem_Ioo_of_pos (hc_pos.trans hc_lt_b) hb2).1
    let L := 1 / frontDensity b; have hL : 0 < L := one_div_pos.mpr hfb
    refine ⟨min (min (c / 2) ((2 - c) / 2)) (ε / (2 * L)),
      lt_min (lt_min (half_pos hc_pos) (half_pos (sub_pos.mpr hc))) (by positivity), fun x hx ↦ ?_⟩
    rw [Real.dist_eq] at hx ⊢
    have h1 : |x - c| < c / 2 := hx.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : |x - c| < (2 - c) / 2 := hx.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hx_pos : 0 < x := by linarith [(abs_lt.mp h1).1]
    have hx_b : x < b := by dsimp [b]; linarith [(abs_lt.mp h2).2]
    have hseg_pos : ∀ {u v}, 0 < u → u < v → v < b →
        0 ≤ frontDensity u - frontDensity v ∧ frontDensity u - frontDensity v ≤ L * (v - u) :=
      fun {u v} hu huv hv ↦ by
        have hseg := frontDensity_lt_and_sub_le_of_pos hu huv (hv.trans hb2)
        have hfv : frontDensity b < frontDensity v :=
          strictAntiOn_frontDensity (hv.trans hb2) hb2 hv
        refine ⟨sub_nonneg.mpr hseg.1.le, hseg.2.trans ?_⟩
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (sub_pos.mpr huv).le hfb hfv.le
    exact abs_sub_lt_of_anti_lip hL hε (hx.trans_le (min_le_right _ _))
      (fun hxc ↦ hseg_pos hx_pos hxc hc_lt_b) (fun hcx ↦ hseg_pos hc_pos hcx hx_b)

/-- **Limit at the invading speed barrier**: `U*(c) → 0` as `c → 2⁻`. -/
theorem tendsto_frontDensity_two_left : Tendsto frontDensity (𝓝[<] 2) (𝓝 0) := by
  have hupper : Tendsto (fun c : ℝ ↦ 1 - c ^ 2 / 4) (𝓝[<] 2) (𝓝 0) := by
    have hcont : Continuous (fun c : ℝ ↦ 1 - c ^ 2 / 4) :=
      continuous_const.sub ((continuous_id.pow 2).div_const 4)
    have h :=
      (hcont.continuousAt (x := (2 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 2))
    simpa [show (1 : ℝ) - 2 ^ 2 / 4 = 0 by norm_num] using h
  exact squeeze_zero' (eventually_of_mem (Ioo_mem_nhdsLT two_pos) fun _ hc ↦
      (frontDensity_mem_Ioo_of_pos hc.1 hc.2).1.le)
    (eventually_of_mem (Ioo_mem_nhdsLT two_pos) fun _ hc ↦
      (frontDensity_lt_one_sub_sq_div_four hc.1 hc.2).le) hupper

/-- **Large-receding divergence**: `U*(c) → +∞` as `c → -∞`. -/
theorem tendsto_frontDensity_atBot : Tendsto frontDensity atBot atTop := by
  refine tendsto_atTop_mono' atBot ((eventually_lt_atBot (0 : ℝ)).mono fun c hc ↦ ?_)
    tendsto_neg_atBot_atTop
  exact (Real.le_sqrt (neg_pos.mpr hc).le (by positivity) |>.mpr (by nlinarith)).trans
    (sqrt_two_mul_sq_add_one_lt_frontDensity hc).le

/-- **Exact asymptotic slope as `c → -∞`** (Section 2.2 & Section 2.3):
`U*(c) / (-c) → √2` as `c → -∞`. -/
theorem tendsto_frontDensity_div_neg_atBot :
    Tendsto (fun c ↦ frontDensity c / (-c)) atBot (𝓝 (Real.sqrt 2)) := by
  have hlo : Tendsto (fun c : ℝ ↦ Real.sqrt (2 + 1 / c ^ 2)) atBot (𝓝 (Real.sqrt 2)) := by
    have hsq : Tendsto (fun c : ℝ ↦ c ^ 2) atBot atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop).congr
        fun _ ↦ by simp
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).add
      ((tendsto_inv_atTop_zero.comp hsq).congr fun _ ↦ by simp)).sqrt
  have hhi : Tendsto (fun c : ℝ ↦ 1 / (-c) + Real.sqrt 2) atBot (𝓝 (Real.sqrt 2)) := by
    simpa [one_div] using
      (tendsto_inv_atTop_zero.comp tendsto_neg_atBot_atTop).add
        (tendsto_const_nhds (x := Real.sqrt 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    ((eventually_lt_atBot (0 : ℝ)).mono fun c hc ↦ ?_)
    ((eventually_lt_atBot (0 : ℝ)).mono fun c hc ↦ ?_)
  · have hpos : 0 < -c := neg_pos.mpr hc
    rw [show Real.sqrt (2 + 1 / c ^ 2) = Real.sqrt (2 * c ^ 2 + 1) / (-c) by
      rw [← Real.sqrt_sq hpos.le, ← Real.sqrt_div (by positivity)]; congr 1; field_simp [hc.ne]]
    exact div_le_div_of_nonneg_right (sqrt_two_mul_sq_add_one_lt_frontDensity hc).le hpos.le
  · have hpos : 0 < -c := neg_pos.mpr hc
    calc frontDensity c / (-c)
        ≤ (1 + Real.sqrt 2 * (-c)) / (-c) :=
          div_le_div_of_nonneg_right (frontDensity_lt_one_add_sqrt_two_mul_neg hc).le hpos.le
      _ = 1 / (-c) + Real.sqrt 2 := by rw [add_div, mul_div_cancel_right₀ _ hpos.ne']

/-- **Global one-to-one correspondence** (Section 6 Discussion): `frontDensity` is a bijection
from the admissible wave-speed interval `(-∞, 2)` onto all strictly positive front densities
`(0, ∞)`. -/
theorem bijOn_frontDensity : BijOn frontDensity (Iio 2) (Ioi 0) := by
  refine ⟨fun c hc ↦ ?_, strictAntiOn_frontDensity.injOn, fun u hu ↦ ?_⟩
  · rcases lt_trichotomy c 0 with hneg | rfl | hpos
    · exact zero_lt_one.trans (one_lt_frontDensity_of_neg hneg)
    · rw [frontDensity_zero]; exact zero_lt_one
    · exact (frontDensity_mem_Ioo_of_pos hpos hc).1
  · obtain ⟨c₂, hc₂_mem, hfc₂⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT two_pos)).and
      (tendsto_frontDensity_two_left.eventually (Iio_mem_nhds hu))).exists
    obtain ⟨c₁, hc₁_le, hfc₁⟩ := ((eventually_le_atBot c₂).and
      (tendsto_frontDensity_atBot.eventually (Ioi_mem_atTop u))).exists
    obtain ⟨c, hc_mem, hfc⟩ := intermediate_value_Icc' hc₁_le
      (continuousOn_frontDensity.mono fun _ ht ↦ ht.2.trans_lt hc₂_mem.2) ⟨hfc₂.le, hfc₁.le⟩
    exact ⟨c, hc_mem.2.trans_lt hc₂_mem.2, hfc⟩

/-! ### 2. Exact Tangent-Line Bound `1 - c < U*(c)` and Derivative `U*'(0) = -1` -/

/-- Shared ODE barrier lemma ruling out `η b ≤ 0` when `η(t) → 0` as `t → 0⁺` and
`η'(t) = (t (a - t) - η t) / V t` on `(0, b)` with `0 < b ≤ a`. -/
private lemma not_le_zero_of_tangent_ode {a b k : ℝ} (hb : 0 < b) (hba : b ≤ a) (hk : 0 < k)
    {V η : ℝ → ℝ} (hV_pos : ∀ t ∈ Ioc 0 b, 0 < V t) (hV_cont : ContinuousOn V (Ioc 0 b))
    (hη_cont : ContinuousOn η (Ioc 0 b)) (hη_lim : Tendsto η (𝓝[>] 0) (𝓝 0)) (hη_b : η b ≤ 0)
    (hη_deriv : ∀ t ∈ Ioo 0 b, HasDerivAt η ((t * (a - t) - η t) / V t) t)
    (hη_lower : ∀ t ∈ Ioo 0 b, η t ≤ 0 → (a - t) / k ≤ (t * (a - t) - η t) / V t) : False := by
  by_cases hA : ∃ t₀ ∈ Ioo 0 b, 0 < η t₀
  · obtain ⟨t₀, ht₀, hη₀⟩ := hA
    have hsub : Icc t₀ b ⊆ Ioc 0 b := fun _ ht ↦ ⟨ht₀.1.trans_le ht.1, ht.2⟩
    obtain ⟨tₘ, htₘ_mem, htₘ_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨t₀, left_mem_Icc.mpr ht₀.2.le⟩ (hV_cont.mono hsub)
    let m : ℝ := V tₘ
    have hm : 0 < m := hV_pos tₘ (hsub htₘ_mem)
    let L : ℝ := 1 / m
    let S : Set ℝ := {t ∈ Icc t₀ b | η t ≤ 0}
    have hS_closed : IsClosed S :=
      (hη_cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_ne : S.Nonempty := ⟨b, right_mem_Icc.mpr ht₀.2.le, hη_b⟩
    have hS_bdd : BddBelow S := ⟨t₀, fun _ h ↦ h.1.1⟩
    let t₁ : ℝ := sInf S
    have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h ↦ by linarith [h ▸ ht₁_mem.2]
    have hη_pos : ∀ t ∈ Ioo t₀ t₁, 0 < η t := fun t ht ↦ by
      by_contra hle
      exact (csInf_le hS_bdd ⟨⟨ht.1.le, ht.2.le.trans ht₁_mem.1.2⟩, not_lt.mp hle⟩).not_gt ht.2
    have hmono : MonotoneOn (fun t ↦ Real.exp (L * t) * η t) (Icc t₀ t₁) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ t₁)
        (((continuous_const.mul continuous_id).rexp.continuousOn).mul
          (hη_cont.mono fun _ ht ↦ ⟨ht₀.1.trans_le ht.1, ht.2.trans ht₁_mem.1.2⟩))
        (f' := fun t ↦ Real.exp (L * t) * (L * η t + (t * (a - t) - η t) / V t))
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          have ht_oo : t ∈ Ioo 0 b := ⟨ht₀.1.trans ht.1, ht.2.trans_le ht₁_mem.1.2⟩
          have he : HasDerivAt (fun s : ℝ ↦ Real.exp (L * s)) (Real.exp (L * t) * L) t := by
            simpa [Function.comp_def] using
              (((hasDerivAt_id t).const_mul L).congr_deriv (by ring)).exp
          exact ((he.mul (hη_deriv t ht_oo)).congr_deriv (by ring)).hasDerivWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          have ht_oo : t ∈ Ioo 0 b := ⟨ht₀.1.trans ht.1, ht.2.trans_le ht₁_mem.1.2⟩
          have hVt_pos : 0 < V t := hV_pos t ⟨ht_oo.1, ht_oo.2.le⟩
          have hm_le : m ≤ V t := htₘ_min ⟨ht.1.le, ht.2.le.trans ht₁_mem.1.2⟩
          have hinv : 1 / V t ≤ L := one_div_le_one_div_of_le hm hm_le
          have hsplit : L * η t + (t * (a - t) - η t) / V t =
              t * (a - t) / V t + (L - 1 / V t) * η t := by field_simp [hVt_pos.ne']; ring
          rw [hsplit]
          exact mul_nonneg (Real.exp_pos _).le (add_nonneg
            (div_nonneg (mul_nonneg ht_oo.1.le (by linarith [ht_oo.2])) hVt_pos.le)
            (mul_nonneg (sub_nonneg.mpr hinv) (hη_pos t ht).le)))
    have hineq := hmono (left_mem_Icc.mpr ht₀_lt.le) (right_mem_Icc.mpr ht₀_lt.le) ht₀_lt.le
    dsimp only at hineq
    have hpos0 : 0 < Real.exp (L * t₀) * η t₀ := mul_pos (Real.exp_pos _) hη₀
    have hnp1 : Real.exp (L * t₁) * η t₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (Real.exp_pos _).le ht₁_mem.2
    linarith
  · push Not at hA
    have hmono : MonotoneOn (fun t ↦ η t - (a * t - t ^ 2 / 2) / k) (Ioc 0 b) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 b)
        (hη_cont.sub ((((continuous_const.mul continuous_id).sub
          ((continuous_id.pow 2).div_const 2)).div_const k).continuousOn))
        (f' := fun t ↦ (t * (a - t) - η t) / V t - (a - t) / k)
        (fun t ht ↦ by
          have ht' : t ∈ Ioo 0 b := by simpa [interior_Ioc] using ht
          have hq : HasDerivAt (fun s : ℝ ↦ (a * s - s ^ 2 / 2) / k) ((a - t) / k) t :=
            ((((hasDerivAt_id t).const_mul a).sub
              ((hasDerivAt_pow 2 t).div_const 2)).div_const k).congr_deriv (by ring)
          exact ((hη_deriv t ht').sub hq).hasDerivWithinAt)
        (fun t ht ↦ by
          have ht' : t ∈ Ioo 0 b := by simpa [interior_Ioc] using ht
          exact sub_nonneg.mpr (hη_lower t ht' (hA t ht')))
    have hlim : Tendsto (fun t ↦ η t - (a * t - t ^ 2 / 2) / k) (𝓝[>] 0) (𝓝 0) := by
      simpa using hη_lim.sub ((((tendsto_const_nhds (x := a)).mul tendsto_id_nhdsGT_zero).sub
        ((tendsto_id_nhdsGT_zero.pow 2).div_const 2)).div_const k)
    have hge := le_of_monotoneOn_Ioc_tendsto hb hmono hlim
    have hquad_pos : 0 < (a * b - b ^ 2 / 2) / k := div_pos (by nlinarith) hk
    linarith

/-- **Strict global tangent-line lower bound** (Section 3 & Section 5): for every nonzero
admissible wave speed `c < 2`, the front-density curve lies strictly above its tangent line at
`c = 0`: `1 - c < U*(c)`. -/
theorem one_sub_lt_frontDensity {c : ℝ} (hc2 : c < 2) (hc0 : c ≠ 0) :
    1 - c < frontDensity c := by
  rcases lt_or_gt_of_ne hc0 with hc_neg | hc_pos
  · -- Receding case `c < 0`: let `a = -c > 0`, `x* = U*(c) - 1 > 0`.
    let a : ℝ := -c
    have ha : 0 < a := neg_pos.mpr hc_neg
    obtain ⟨U, hU, _⟩ := exists_unique_profile_of_lt_two hc2
    have hU0 : frontDensity c = U 0 := frontDensity_eq_of_profile hc2 hU
    have hUflux := ((isNormalizedMassConservingProfile_iff c U).mp hU).2.2.1
    set xStar : ℝ := frontDensity c - 1
    have hxStar_pos : 0 < xStar := sub_pos.mpr (one_lt_frontDensity_of_neg hc_neg)
    by_contra hnot; push Not at hnot
    have hxStar_le_a : xStar ≤ a := by dsimp [xStar, a]; linarith
    let M : ℝ := max (2 + 2 * a) (frontDensity c)
    have hM : 0 < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hM_gt : Real.sqrt 2 * (-c) < M := by
      have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
      exact (by dsimp [a]; nlinarith : Real.sqrt 2 * (-c) < 2 + 2 * a).trans_le (le_max_left _ _)
    have hU0_leM : U 0 - 1 ≤ M := by
      rw [← hU0]; linarith [le_max_right (2 + 2 * a) (frontDensity c)]
    obtain ⟨w, hw, hw_eq, hdw_eq, hw_dom⟩ := exists_recBranch_of_profile hc_neg hM hU hU0_leM
    have himg := (recBranch_unique_truncation hc_neg hM_gt hw).1
    let V : ℝ → ℝ := ODE.phaseVelocityProfile w
    have hVxStar : V xStar = a * (1 + xStar) := by
      calc V xStar = V (w 0) := by rw [hw_eq 0 le_rfl, ← hU0]
        _ = deriv w 0 := ODE.phaseVelocityProfile_eq_deriv hw.sol.differentiable hw_dom
        _ = a * (1 + xStar) := by rw [hdw_eq 0 le_rfl, hUflux, ← hU0]; dsimp [a, xStar]; ring
    let η : ℝ → ℝ := fun t ↦ (1 + a) * t - V t
    have hV_d : ∀ t ∈ Ioc 0 xStar, HasDerivAt V (-c - recCutoff M t / V t) t := fun t ht ↦
      ODE.hasDerivAt_phaseVelocityProfile hw.sol (himg t ht.1)
    have hV_pos : ∀ t ∈ Ioc 0 xStar, 0 < V t := fun t ht ↦
      ODE.phaseVelocityProfile_pos hw.sol.differentiable (himg t ht.1)
    have hV_cont : ContinuousOn V (Ioc 0 xStar) :=
      fun t ht ↦ (hV_d t ht).continuousAt.continuousWithinAt
    have hη_cont : ContinuousOn η (Ioc 0 xStar) :=
      (continuous_const.mul continuous_id).continuousOn.sub hV_cont
    have hη_lim : Tendsto η (𝓝[>] 0) (𝓝 0) := by
      simpa [η] using ((tendsto_const_nhds (x := 1 + a)).mul tendsto_id_nhdsGT_zero).sub
        (ODE.tendsto_phaseVelocityProfile_zero hw)
    have hη_b : η xStar ≤ 0 := by dsimp [η]; rw [hVxStar]; linarith
    have hη_d : ∀ t ∈ Ioo 0 xStar, HasDerivAt η ((t * (a - t) - η t) / V t) t := fun t ht ↦ by
      have hVt : 0 < V t := hV_pos t ⟨ht.1, ht.2.le⟩
      have hmem : t ∈ Icc (0 : ℝ) M :=
        ⟨ht.1.le, ht.2.le.trans (by dsimp [xStar]; linarith [hU0_leM, hU0])⟩
      refine (((hasDerivAt_id t).const_mul (1 + a)).sub (hV_d t ⟨ht.1, ht.2.le⟩)).congr_deriv ?_
      rw [recCutoff_of_mem_Icc hmem]; dsimp [η, a]; field_simp [hVt.ne']; ring
    exact not_le_zero_of_tangent_ode hxStar_pos hxStar_le_a (by linarith : (0 : ℝ) < 1 + a)
      hV_pos hV_cont hη_cont hη_lim hη_b hη_d fun t ht hηt ↦ by
        have hVt : 0 < V t := hV_pos t ⟨ht.1, ht.2.le⟩
        rw [div_le_div_iff₀ (by linarith) hVt]
        dsimp [η] at hηt ⊢; nlinarith [ht.1]
  · -- Invading case `0 < c < 2`:
    by_cases hc1 : 1 ≤ c
    · linarith [(frontDensity_mem_Ioo_of_pos hc_pos hc2).1]
    · push Not at hc1
      obtain ⟨w, hw, h1_img, hVx⟩ := exists_invPhaseData hc_pos hc2
      have hsub := ODE.Ioc_subset_image_saddleRisingDomain hw h1_img
      have hpos := frontDensity_mem_Ioo_of_pos hc_pos hc2
      set xStar : ℝ := 1 - frontDensity c
      have hxStar : xStar ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hpos.2], by linarith [hpos.1]⟩
      by_contra hnot; push Not at hnot
      have hc_le_xStar : c ≤ xStar := by dsimp [xStar]; linarith
      let V : ℝ → ℝ := ODE.phaseVelocityProfile w
      have hFc_le : V c - c * (1 - c) ≤ 0 := by
        have hmono := (strictMonoOn_invShift hw h1_img).monotoneOn
          ⟨hc_pos, hc1.le⟩ ⟨hxStar.1, hxStar.2.le⟩ hc_le_xStar
        dsimp [V] at hmono ⊢
        have h1x : 1 - xStar = frontDensity c := by dsimp [xStar]; ring
        linarith [hVx, h1x]
      let η : ℝ → ℝ := fun t ↦ V t - (1 - c) * t
      have hV_d : ∀ t ∈ Ioc 0 c, HasDerivAt V (-c - invCutoff t / V t) t := fun t ht ↦
        ODE.hasDerivAt_phaseVelocityProfile hw.sol (hsub ⟨ht.1, ht.2.trans hc1.le⟩)
      have hV_pos : ∀ t ∈ Ioc 0 c, 0 < V t := fun t ht ↦
        ODE.phaseVelocityProfile_pos hw.sol.differentiable (hsub ⟨ht.1, ht.2.trans hc1.le⟩)
      have hV_cont : ContinuousOn V (Ioc 0 c) :=
        fun t ht ↦ (hV_d t ht).continuousAt.continuousWithinAt
      have hη_cont : ContinuousOn η (Ioc 0 c) :=
        hV_cont.sub (continuous_const.mul continuous_id).continuousOn
      have hη_lim : Tendsto η (𝓝[>] 0) (𝓝 0) := by
        simpa [η] using (ODE.tendsto_phaseVelocityProfile_zero hw).sub
          ((tendsto_const_nhds (x := 1 - c)).mul tendsto_id_nhdsGT_zero)
      have hη_b : η c ≤ 0 := by dsimp [η]; linarith
      have hη_d : ∀ t ∈ Ioo 0 c, HasDerivAt η ((t * (c - t) - η t) / V t) t := fun t ht ↦ by
        have hVt : 0 < V t := hV_pos t ⟨ht.1, ht.2.le⟩
        refine ((hV_d t ⟨ht.1, ht.2.le⟩).sub ((hasDerivAt_id t).const_mul (1 - c))).congr_deriv ?_
        rw [invCutoff_of_mem_Icc ⟨ht.1.le, ht.2.le.trans hc1.le⟩]
        dsimp [η]; field_simp [hVt.ne']; ring
      exact not_le_zero_of_tangent_ode hc_pos le_rfl (sub_pos.mpr hc1)
        hV_pos hV_cont hη_cont hη_lim hη_b hη_d fun t ht hηt ↦ by
          have hVt : 0 < V t := hV_pos t ⟨ht.1, ht.2.le⟩
          rw [div_le_div_iff₀ (sub_pos.mpr hc1) hVt]
          dsimp [η] at hηt ⊢; nlinarith [ht.2, hc1]

/-- **Exact derivative at zero wave speed** (Section 3 & Section 5): `U*'(0) = -1`. -/
theorem hasDerivAt_frontDensity_zero : HasDerivAt frontDensity (-1) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hfun : (fun c : ℝ ↦ c⁻¹ • (frontDensity (0 + c) - frontDensity 0)) =
      fun c : ℝ ↦ (frontDensity c - 1) / c := by
    ext c; simp [smul_eq_mul, div_eq_inv_mul]
  rw [hfun]
  have hcompl : ({(0 : ℝ)}ᶜ : Set ℝ) = Iio 0 ∪ Ioi 0 := by
    ext x; exact ne_iff_lt_or_gt
  rw [hcompl, nhdsWithin_union, tendsto_sup]
  refine ⟨?_, ?_⟩
  · -- Left limit `c → 0⁻`: `-U*(c) < (U*(c) - 1) / c < -1`.
    have hlo : Tendsto (fun c : ℝ ↦ -frontDensity c) (𝓝[<] 0) (𝓝 (-1)) := by
      have hc0 := (continuousOn_frontDensity 0 (by norm_num : (0 : ℝ) ∈ Iio 2)).mono
        (s := Iio 0) (fun x (hx : x < 0) ↦ hx.trans two_pos)
      simpa [frontDensity_zero] using hc0.tendsto.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
      (eventually_of_mem self_mem_nhdsWithin fun c (hc : c < 0) ↦ ?_)
      (eventually_of_mem self_mem_nhdsWithin fun c (hc : c < 0) ↦ ?_)
    · have hw : 0 < frontDensity c - 1 := sub_pos.mpr (one_lt_frontDensity_of_neg hc)
      have hH := hamiltonian_bound_of_neg hc
      dsimp only at hH
      have hlin : frontDensity c - 1 < (-c) * frontDensity c := by
        have hsq : (frontDensity c - 1) ^ 2 < ((-c) * frontDensity c) ^ 2 := by nlinarith
        nlinarith [mul_pos (neg_pos.mpr hc) (zero_lt_one.trans (one_lt_frontDensity_of_neg hc))]
      rw [le_div_iff_of_neg hc]; nlinarith
    · have htan := one_sub_lt_frontDensity (hc.trans two_pos) hc.ne
      rw [div_le_iff_of_neg hc]; linarith
  · -- Right limit `c → 0⁺`: `-1 < (U*(c) - 1) / c < -1 / (1 + c)`.
    have hhi : Tendsto (fun c : ℝ ↦ -1 / (1 + c)) (𝓝[>] 0) (𝓝 (-1)) := by
      have hcont : ContinuousAt (fun c : ℝ ↦ -1 / (1 + c)) 0 :=
        continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
      (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun c hc ↦ ?_)
      (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun c hc ↦ ?_)
    · have htan := one_sub_lt_frontDensity (by linarith [hc.2]) hc.1.ne'
      rw [le_div_iff₀ hc.1]; linarith
    · have hmem := frontDensity_mem_Ioo_of_pos hc.1 (by linarith [hc.2])
      have hH := hamiltonian_bound_of_pos hc.1 (by linarith [hc.2])
      dsimp only at hH
      set δ := 1 - frontDensity c
      have hδ0 : 0 < δ := sub_pos.mpr hmem.2
      have hδ1 : δ < 1 := by dsimp [δ]; linarith [hmem.1]
      have hlin : c * (1 - δ) < δ := by
        have hsq : (c * (1 - δ)) ^ 2 < δ ^ 2 := by nlinarith
        nlinarith [mul_pos hc.1 (sub_pos.mpr hδ1)]
      rw [div_le_div_iff₀ hc.1 (by linarith [hc.1])]
      dsimp [δ] at hlin; nlinarith

end Papers.arxiv_2607_02779
