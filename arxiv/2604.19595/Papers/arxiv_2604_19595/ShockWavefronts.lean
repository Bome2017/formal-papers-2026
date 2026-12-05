module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Berti, Andrea Corli, Luisa Malaguti,
   "Shock wavefronts for parabolic equations with sign-changing diffusivity", arXiv:2604.19595,
   https://arxiv.org/abs/2604.19595. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19595.LeftSemiWavefront
public import Papers.arxiv_2604_19595.ShockNecessity

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Existence, Uniqueness, and Complete Classification of Shock Wavefronts (Theorem 1.1)

This module formalizes in Lean with standard axioms Section 5.2, Theorem 1.1,
Proposition 5.2, Remark 5.2, and the
introductory classification and speed-minimization corollaries for $u_t = P(u)_{xx} + g(u)$ under
`(R)`, `(P)`, and `(g)`.

## Main declarations

- `gluedShockProfile`: glued wavefront profile `\eqref{e:gluing}` formed from
  `rightSemiWavefrontShifted` (or constant `1`) on $(-\infty, \xi_s]$ and
  `leftSemiWavefrontShifted` (or constant `0`) on $(\xi_s, \infty)$.
- `lemma_converse`: Lemma 5.2, showing that `\eqref{e:hypo}` yields the
  unique (up to horizontal shift) shock wavefront with speed $c$ and single jump from $\varphi_r$
  to $\varphi_\ell$ at $\xi_s$.
- `prop_necess2`, `remark_struttura_I`: Proposition 5.2 and Remark 5.2.
- `theorem_main_part1`, `theorem_main_part2`, `theorem_main_part3`, `theorem_main`: Theorem 1.1,
  giving the complete existence, uniqueness, continuity/monotonicity of $c^*$,
  and exhaustive classification across $P(1) > P(0)$, $P(1) = P(0)$, and $P(1) < P(0)$.
- `exists_shockWavefront_zero_tail`, `exists_shockWavefront_one_head`,
  `not_isShockWavefront10_of_integral_diffusivity_neg`,
  `speed_eq_zero_and_ae_deriv_zero_of_integral_diffusivity_eq_zero`,
  `exists_minSpeed_shockWavefront`: Introduction remarks and `D`-integral reformulations.

## Source correspondence

- Gluing `\eqref{e:gluing}` and Lemma 5.2: `gluedShockProfile`,
  `isShockWavefront10_gluedShockProfile`, `lemma_converse`.
- Proposition 5.2 and Remark 5.2:
  `prop_necess2`, `remark_struttura_I`.
- Theorem 1.1: `theorem_main_part1`, `theorem_main_part2`,
  `theorem_main_part3`, `theorem_main`.
- Introduction remarks (`\label{f:hatcheck-rem}`, lines 399–474):
  `exists_shockWavefront_zero_tail`, `exists_shockWavefront_one_head`,
  `not_isShockWavefront10_of_integral_diffusivity_neg`,
  `speed_eq_zero_and_ae_deriv_zero_of_integral_diffusivity_eq_zero`,
  `exists_minSpeed_shockWavefront`.

## Formalization Notes

None in the statements and proofs formalized in this module.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Interval Pointwise Topology

namespace Papers.arxiv_2604_19595

noncomputable section

section GluedProfile

variable {P g : ℝ → ℝ} {α γ β φ_l φ_r c ξ_s : ℝ}

/-- Left-continuous glued shock profile `\eqref{e:gluing}` with jump from $\varphi_r \in
[\beta, 1]$ on $(-\infty, \xi_s]$ to $\varphi_\ell \in [0, \alpha]$ on $(\xi_s, \infty)$. -/
def gluedShockProfile (P g : ℝ → ℝ) (α β φ_l φ_r c ξ_s ξ : ℝ) : ℝ :=
  if ξ ≤ ξ_s then
    if φ_r = 1 then 1 else rightSemiWavefrontShifted P g β φ_r c ξ_s ξ
  else
    if φ_l = 0 then 0 else leftSemiWavefrontShifted P g α φ_l c ξ_s ξ

theorem gluedShockProfile_def (P g : ℝ → ℝ) (α β φ_l φ_r c ξ_s : ℝ) :
    gluedShockProfile P g α β φ_l φ_r c ξ_s = fun ξ ↦
      if ξ ≤ ξ_s then
        if φ_r = 1 then 1 else rightSemiWavefrontShifted P g β φ_r c ξ_s ξ
      else
        if φ_l = 0 then 0 else leftSemiWavefrontShifted P g α φ_l c ξ_s ξ := by
  rfl

@[simp, grind =]
theorem gluedShockProfile_apply (P g : ℝ → ℝ) (α β φ_l φ_r c ξ_s ξ : ℝ) :
    gluedShockProfile P g α β φ_l φ_r c ξ_s ξ =
      if ξ ≤ ξ_s then
        if φ_r = 1 then 1 else rightSemiWavefrontShifted P g β φ_r c ξ_s ξ
      else
        if φ_l = 0 then 0 else leftSemiWavefrontShifted P g α φ_l c ξ_s ξ := by
  rfl

theorem gluedShockProfile_of_le (P g : ℝ → ℝ) (α β φ_l φ_r c ξ_s : ℝ) {ξ : ℝ} (hξ : ξ ≤ ξ_s) :
    gluedShockProfile P g α β φ_l φ_r c ξ_s ξ =
      if φ_r = 1 then 1 else rightSemiWavefrontShifted P g β φ_r c ξ_s ξ :=
  ite_eq_left_iff.mpr fun h ↦ absurd hξ h

theorem gluedShockProfile_of_gt (P g : ℝ → ℝ) (α β φ_l φ_r c ξ_s : ℝ) {ξ : ℝ} (hξ : ξ_s < ξ) :
    gluedShockProfile P g α β φ_l φ_r c ξ_s ξ =
      if φ_l = 0 then 0 else leftSemiWavefrontShifted P g α φ_l c ξ_s ξ :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hξ.not_ge

theorem gluedShockProfile_one_zero_eq_oneJumpStepProfile (P g : ℝ → ℝ) (α β c ξ_s ξ : ℝ) :
    gluedShockProfile P g α β 0 1 c ξ_s ξ = oneJumpStepProfile ξ_s ξ := by
  simp [gluedShockProfile_apply, oneJumpStepProfile_apply]

theorem gluedShockProfile_shift (P g : ℝ → ℝ) (α β φ_l φ_r c ξ_s τ ξ : ℝ) :
    gluedShockProfile P g α β φ_l φ_r c (ξ_s + τ) ξ =
      gluedShockProfile P g α β φ_l φ_r c ξ_s (ξ - τ) := by
  by_cases h1 : ξ ≤ ξ_s + τ
  · have h2 : ξ - τ ≤ ξ_s := sub_le_iff_le_add.mpr h1
    rw [gluedShockProfile_of_le _ _ _ _ _ _ _ _ h1, gluedShockProfile_of_le _ _ _ _ _ _ _ _ h2]
    split_ifs
    · rfl
    · simp only [rightSemiWavefrontShifted_def]
      congr 1; ring
  · have h1' : ξ_s + τ < ξ := lt_of_not_ge h1
    have h2 : ξ_s < ξ - τ := lt_sub_iff_add_lt.mpr h1'
    rw [gluedShockProfile_of_gt _ _ _ _ _ _ _ _ h1',
      gluedShockProfile_of_gt _ _ _ _ _ _ _ _ h2]
    split_ifs
    · rfl
    · simp only [leftSemiWavefrontShifted_apply, rightSemiWavefrontShifted_def]
      congr 2; ring

private lemma rightSemiWavefrontShifted_self (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    (c a : ℝ) {σ : ℝ} (hσ : σ ∈ Ico β 1) :
    rightSemiWavefrontShifted P g β σ c a a = σ := by
  rcases hσ.1.eq_or_lt with rfl | hβσ
  · rw [rightSemiWavefrontShifted_beta, sub_self, rightSemiWavefrontProfile_def]
    dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl (0 : ℝ))]
  · let T := rightTravelTime P g β c
    have hTpos : 0 < T σ := rightTravelTime_pos hR hord hP hG c ⟨hβσ, hσ.2⟩
    let u : ℝ := (σ + 1) / 2
    have hu : u ∈ Ioo β 1 :=
      ⟨hβσ.trans (by dsimp [u]; linarith [hσ.2]), by dsimp [u]; linarith [hσ.2]⟩
    have hTu : T σ < T u :=
      strictMonoOn_rightTravelTime hR hord hP hG c hσ (Ioo_subset_Ico_self hu)
        (by dsimp [u]; linarith [hσ.2])
    have hm := rightSemiWavefrontProfile_mem_and_travelTime hR hord hP hG c (neg_lt_zero.mpr hTpos)
      ⟨u, Ioo_subset_Ico_self hu, by dsimp [T]; linarith⟩
    have heq : rightSemiWavefrontShifted P g β σ c a a =
        rightSemiWavefrontProfile P g β c (-T σ) := by
      rw [rightSemiWavefrontShifted_def]
      dsimp only
      congr 1; ring
    rw [heq]
    exact (strictMonoOn_rightTravelTime hR hord hP hG c).injOn
      (Ioo_subset_Ico_self hm.1) hσ (hm.2.trans (neg_neg (T σ)))

theorem gluedShockProfile_at_jump (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) {φ_r : ℝ} (hφr : φ_r ∈ Icc β 1)
    (φ_l c ξ_s : ℝ) :
    gluedShockProfile P g α β φ_l φ_r c ξ_s ξ_s = φ_r := by
  rw [gluedShockProfile_of_le _ _ _ _ _ _ _ _ le_rfl]
  split_ifs with hr1
  · exact hr1.symm
  · exact rightSemiWavefrontShifted_self hR hord hP hG c ξ_s ⟨hφr.1, lt_of_le_of_ne hφr.2 hr1⟩

theorem isRegularTravelingWave_congr {P g : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) {c : ℝ}
    {φ₁ φ₂ : ℝ → ℝ} (heq : EqOn φ₁ φ₂ I) (htw : IsRegularTravelingWave P g I c φ₁) :
    IsRegularTravelingWave P g I c φ₂ := by
  have hprof : IsWaveProfile I φ₂ := by
    have hrng : ∀ ξ ∈ I, φ₂ ξ ∈ Icc 0 1 := fun ξ hξ ↦ heq hξ ▸ htw.1.2.1.1 ξ hξ
    have hcont : ContinuousOn φ₂ I := htw.2.congr fun ξ hξ ↦ (heq hξ).symm
    have hjp : jumpPoints I φ₂ = ∅ := by
      ext ξ
      simp only [mem_jumpPoints_iff, mem_empty_iff_false, iff_false, not_and]
      intro hξ ⟨_, _, hne, hl, hr⟩
      have hca := (hcont.continuousAt (hI.mem_nhds hξ)).tendsto
      exact hne ((tendsto_nhds_unique hl (hca.mono_left nhdsWithin_le_nhds)).trans
        (tendsto_nhds_unique hr (hca.mono_left nhdsWithin_le_nhds)).symm)
    refine ⟨hrng, hjp ▸ finite_empty, fun ξ hξ ↦ hcont.continuousAt (hI.mem_nhds hξ.1),
      fun ξ hξ ↦ (hcont.continuousAt (hI.mem_nhds hξ)).tendsto.mono_left nhdsWithin_le_nhds⟩
  refine ⟨⟨htw.1.1, hprof, fun ψ hψd hψs hψI ↦ ?_⟩, htw.2.congr fun ξ hξ ↦ (heq hξ).symm⟩
  have h1 : (fun ξ ↦ P (φ₂ ξ) * iteratedDeriv 2 ψ ξ) =
      fun ξ ↦ P (φ₁ ξ) * iteratedDeriv 2 ψ ξ := by
    ext ξ
    by_cases hξ : ξ ∈ tsupport ψ
    · rw [heq (hψI hξ)]
    · rw [iteratedDeriv_succ, iteratedDeriv_one,
        deriv_of_notMem_tsupport fun h ↦ hξ (tsupport_deriv_subset h), mul_zero, mul_zero]
  have h2 : (fun ξ ↦ φ₂ ξ * deriv ψ ξ) = fun ξ ↦ φ₁ ξ * deriv ψ ξ := by
    ext ξ
    by_cases hξ : ξ ∈ tsupport ψ
    · rw [heq (hψI hξ)]
    · rw [deriv_of_notMem_tsupport hξ, mul_zero, mul_zero]
  have h3 : (fun ξ ↦ g (φ₂ ξ) * ψ ξ) = fun ξ ↦ g (φ₁ ξ) * ψ ξ := by
    ext ξ
    by_cases hξ : ξ ∈ tsupport ψ
    · rw [heq (hψI hξ)]
    · rw [image_eq_zero_of_notMem_tsupport hξ, mul_zero, mul_zero]
  rw [h1, h2, h3]
  exact htw.1.2.2 ψ hψd hψs hψI

theorem gluedShockProfile_isRegularTravelingWave_Iio (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    (φ_l : ℝ) {φ_r : ℝ} (hφr : φ_r ∈ Icc β 1) (c ξ_s : ℝ) :
    IsRegularTravelingWave P g (Iio ξ_s) c (gluedShockProfile P g α β φ_l φ_r c ξ_s) := by
  by_cases hr1 : φ_r = 1
  · have hconst : IsRegularTravelingWave P g (Iio ξ_s) c (fun _ ↦ (1 : ℝ)) :=
      (isRegularTravelingWave_const_iff (isOpenInterval_Iio ξ_s)
        (right_mem_Icc.mpr zero_le_one)).mpr hG.2.1
    exact isRegularTravelingWave_congr isOpen_Iio
      (fun ξ (hξ : ξ < ξ_s) ↦ ((gluedShockProfile_of_le _ _ _ _ _ _ _ _ hξ.le).trans
        (ite_eq_left hr1)).symm)
      hconst
  · have hsw := isRegularSemiWavefrontFrom1To_shifted hR hord hP hG
      (a := ξ_s) ⟨hφr.1, lt_of_le_of_ne hφr.2 hr1⟩ c
    exact isRegularTravelingWave_congr isOpen_Iio
      (fun ξ (hξ : ξ < ξ_s) ↦ ((gluedShockProfile_of_le _ _ _ _ _ _ _ _ hξ.le).trans
        (ite_eq_right hr1)).symm)
      hsw.1.1

theorem gluedShockProfile_isRegularTravelingWave_Ioi (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {φ_l : ℝ} (hφl : φ_l ∈ Icc 0 α) (φ_r c ξ_s : ℝ) :
    IsRegularTravelingWave P g (Ioi ξ_s) c (gluedShockProfile P g α β φ_l φ_r c ξ_s) := by
  by_cases hl0 : φ_l = 0
  · have hconst : IsRegularTravelingWave P g (Ioi ξ_s) c (fun _ ↦ (0 : ℝ)) :=
      (isRegularTravelingWave_const_iff (isOpenInterval_Ioi ξ_s)
        (left_mem_Icc.mpr zero_le_one)).mpr hG.1
    exact isRegularTravelingWave_congr isOpen_Ioi
      (fun ξ (hξ : ξ_s < ξ) ↦ ((gluedShockProfile_of_gt _ _ _ _ _ _ _ _ hξ).trans
        (ite_eq_left hl0)).symm)
      hconst
  · have hsw := isRegularSemiWavefrontTo0From_shifted hR hord hP hG
      (a := ξ_s) ⟨lt_of_le_of_ne' hφl.1 hl0, hφl.2⟩ c
    exact isRegularTravelingWave_congr isOpen_Ioi
      (fun ξ (hξ : ξ_s < ξ) ↦ ((gluedShockProfile_of_gt _ _ _ _ _ _ _ _ hξ).trans
        (ite_eq_right hl0)).symm)
      hsw.1.1

theorem tendsto_gluedShockProfile_nhdsLT (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) {φ_r : ℝ} (hφr : φ_r ∈ Icc β 1)
    (φ_l c ξ_s : ℝ) :
    Tendsto (gluedShockProfile P g α β φ_l φ_r c ξ_s) (𝓝[<] ξ_s) (𝓝 φ_r) := by
  by_cases hr1 : φ_r = 1
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ξ (hξ : ξ < ξ_s)
    rw [gluedShockProfile_of_le _ _ _ _ _ _ _ _ hξ.le, ite_eq_left hr1, hr1]
  · have hsw := isRegularSemiWavefrontFrom1To_shifted hR hord hP hG
      (a := ξ_s) ⟨hφr.1, lt_of_le_of_ne hφr.2 hr1⟩ c
    refine hsw.2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ξ (hξ : ξ < ξ_s)
    rw [gluedShockProfile_of_le _ _ _ _ _ _ _ _ hξ.le, ite_eq_right hr1]

theorem tendsto_gluedShockProfile_nhdsGT (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) {φ_l : ℝ} (hφl : φ_l ∈ Icc 0 α)
    (φ_r c ξ_s : ℝ) :
    Tendsto (gluedShockProfile P g α β φ_l φ_r c ξ_s) (𝓝[>] ξ_s) (𝓝 φ_l) := by
  by_cases hl0 : φ_l = 0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ξ (hξ : ξ_s < ξ)
    rw [gluedShockProfile_of_gt _ _ _ _ _ _ _ _ hξ, ite_eq_left hl0, hl0]
  · have hsw := isRegularSemiWavefrontTo0From_shifted hR hord hP hG
      (a := ξ_s) ⟨lt_of_le_of_ne' hφl.1 hl0, hφl.2⟩ c
    refine hsw.2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ξ (hξ : ξ_s < ξ)
    rw [gluedShockProfile_of_gt _ _ _ _ _ _ _ _ hξ, ite_eq_right hl0]

theorem tendsto_gluedShockProfile_atBot (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) {φ_r : ℝ} (hφr : φ_r ∈ Icc β 1)
    (φ_l c ξ_s : ℝ) :
    Tendsto (gluedShockProfile P g α β φ_l φ_r c ξ_s) atBot (𝓝 1) := by
  by_cases hr1 : φ_r = 1
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot ξ_s] with ξ hξ
    rw [gluedShockProfile_of_le _ _ _ _ _ _ _ _ hξ, ite_eq_left hr1]
  · have hsw := isRegularSemiWavefrontFrom1To_shifted hR hord hP hG
      (a := ξ_s) ⟨hφr.1, lt_of_le_of_ne hφr.2 hr1⟩ c
    refine hsw.1.2.2.2.congr' ?_
    filter_upwards [eventually_le_atBot ξ_s] with ξ hξ
    rw [gluedShockProfile_of_le _ _ _ _ _ _ _ _ hξ, ite_eq_right hr1]

theorem tendsto_gluedShockProfile_atTop (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) {φ_l : ℝ} (hφl : φ_l ∈ Icc 0 α)
    (φ_r c ξ_s : ℝ) :
    Tendsto (gluedShockProfile P g α β φ_l φ_r c ξ_s) atTop (𝓝 0) := by
  by_cases hl0 : φ_l = 0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ξ_s] with ξ hξ
    rw [gluedShockProfile_of_gt _ _ _ _ _ _ _ _ hξ, ite_eq_left hl0]
  · have hsw := isRegularSemiWavefrontTo0From_shifted hR hord hP hG
      (a := ξ_s) ⟨lt_of_le_of_ne' hφl.1 hl0, hφl.2⟩ c
    refine hsw.1.2.2.2.congr' ?_
    filter_upwards [eventually_gt_atTop ξ_s] with ξ hξ
    rw [gluedShockProfile_of_gt _ _ _ _ _ _ _ _ hξ, ite_eq_right hl0]

theorem antitone_gluedShockProfile (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) {φ_l φ_r : ℝ}
    (hφl : φ_l ∈ Icc 0 α) (hφr : φ_r ∈ Icc β 1) (c ξ_s : ℝ) :
    Antitone (gluedShockProfile P g α β φ_l φ_r c ξ_s) := by
  let φ := gluedShockProfile P g α β φ_l φ_r c ξ_s
  have hαβ : α < β := hord.2.1.trans hord.2.2.1
  have htw_l := gluedShockProfile_isRegularTravelingWave_Iio hR hord hP hG φ_l hφr c ξ_s
  have htw_r := gluedShockProfile_isRegularTravelingWave_Ioi hR hord hP hG hφl φ_r c ξ_s
  have hten_l := tendsto_gluedShockProfile_nhdsLT hR hord hP hG hφr φ_l c ξ_s
  have hten_r := tendsto_gluedShockProfile_nhdsGT hR hord hP hG hφl φ_r c ξ_s
  have hanti_l : AntitoneOn φ (Iio ξ_s) := by
    by_cases hr1 : φ_r = 1
    · intro x (hx : x < ξ_s) y (hy : y < ξ_s) _
      dsimp only [φ]
      rw [gluedShockProfile_of_le _ _ _ _ _ _ _ _ hx.le,
        gluedShockProfile_of_le _ _ _ _ _ _ _ _ hy.le]
      simp only [hr1, ↓reduceIte, le_rfl]
    · have hsw := isRegularSemiWavefrontFrom1To_shifted hR hord hP hG
        (a := ξ_s) ⟨hφr.1, lt_of_le_of_ne hφr.2 hr1⟩ c
      intro x (hx : x < ξ_s) y (hy : y < ξ_s) hxy
      dsimp only [φ]
      rw [gluedShockProfile_of_le _ _ _ _ _ _ _ _ hx.le,
        gluedShockProfile_of_le _ _ _ _ _ _ _ _ hy.le, ite_eq_right hr1, ite_eq_right hr1]
      exact hsw.1.antitoneOn hx hy hxy
  have hanti_r : AntitoneOn φ (Ioi ξ_s) := by
    by_cases hl0 : φ_l = 0
    · intro x (hx : ξ_s < x) y (hy : ξ_s < y) _
      dsimp only [φ]
      rw [gluedShockProfile_of_gt _ _ _ _ _ _ _ _ hx,
        gluedShockProfile_of_gt _ _ _ _ _ _ _ _ hy]
      simp only [hl0, ↓reduceIte, le_rfl]
    · have hsw := isRegularSemiWavefrontTo0From_shifted hR hord hP hG
        (a := ξ_s) ⟨lt_of_le_of_ne' hφl.1 hl0, hφl.2⟩ c
      intro x (hx : ξ_s < x) y (hy : ξ_s < y) hxy
      dsimp only [φ]
      rw [gluedShockProfile_of_gt _ _ _ _ _ _ _ _ hx,
        gluedShockProfile_of_gt _ _ _ _ _ _ _ _ hy, ite_eq_right hl0, ite_eq_right hl0]
      exact hsw.1.antitoneOn hx hy hxy
  have hge_l : ∀ x ≤ ξ_s, φ_r ≤ φ x := by
    intro x hx
    rcases hx.eq_or_lt with hxeq | hlt
    · rw [hxeq]
      exact (gluedShockProfile_at_jump hR hord hP hG hφr φ_l c ξ_s).ge
    · refine le_of_tendsto_of_tendsto hten_l tendsto_const_nhds ?_
      filter_upwards [Ioo_mem_nhdsLT hlt] with y hy
      exact hanti_l hlt hy.2 hy.1.le
  have hle_r : ∀ y > ξ_s, φ y ≤ φ_l := by
    intro y hy
    refine ge_of_tendsto hten_r ?_
    filter_upwards [Ioo_mem_nhdsGT hy] with x hx
    exact hanti_r hx.1 hy hx.2.le
  intro x y hxy
  rcases le_or_gt y ξ_s with hy_le | hy_gt
  · rcases hy_le.eq_or_lt with hyeq | hy_lt
    · rw [hyeq]
      exact le_trans (gluedShockProfile_at_jump hR hord hP hG hφr φ_l c ξ_s).le
        (hge_l x (hyeq ▸ hxy))
    · exact hanti_l (hxy.trans_lt hy_lt) hy_lt hxy
  · rcases le_or_gt x ξ_s with hx_le | hx_gt
    · exact (hle_r y hy_gt).trans ((hφl.2.trans_lt hαβ |>.trans_le hφr.1).le.trans (hge_l x hx_le))
    · exact hanti_r hx_gt hy_gt hxy

theorem jumpPoints_gluedShockProfile (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) {φ_l φ_r : ℝ}
    (hφl : φ_l ∈ Icc 0 α) (hφr : φ_r ∈ Icc β 1) (c ξ_s : ℝ) :
    jumpPoints univ (gluedShockProfile P g α β φ_l φ_r c ξ_s) = {ξ_s} := by
  let φ := gluedShockProfile P g α β φ_l φ_r c ξ_s
  have htw_l := gluedShockProfile_isRegularTravelingWave_Iio hR hord hP hG φ_l hφr c ξ_s
  have htw_r := gluedShockProfile_isRegularTravelingWave_Ioi hR hord hP hG hφl φ_r c ξ_s
  have hten_l := tendsto_gluedShockProfile_nhdsLT hR hord hP hG hφr φ_l c ξ_s
  have hten_r := tendsto_gluedShockProfile_nhdsGT hR hord hP hG hφl φ_r c ξ_s
  have hrl : φ_r ≠ φ_l := (hφl.2.trans_lt (hord.2.1.trans hord.2.2.1) |>.trans_le hφr.1).ne'
  ext x
  simp only [mem_jumpPoints_iff, mem_univ, true_and, mem_singleton_iff]
  refine ⟨fun ⟨l, r, hne, hl, hr⟩ ↦ ?_, ?_⟩
  · rcases lt_trichotomy x ξ_s with hlt | rfl | hgt
    · have hca := (htw_l.2.continuousAt (isOpen_Iio.mem_nhds hlt)).tendsto
      exact absurd ((tendsto_nhds_unique hl (hca.mono_left nhdsWithin_le_nhds)).trans
        (tendsto_nhds_unique hr (hca.mono_left nhdsWithin_le_nhds)).symm) hne
    · rfl
    · have hca := (htw_r.2.continuousAt (isOpen_Ioi.mem_nhds hgt)).tendsto
      exact absurd ((tendsto_nhds_unique hl (hca.mono_left nhdsWithin_le_nhds)).trans
        (tendsto_nhds_unique hr (hca.mono_left nhdsWithin_le_nhds)).symm) hne
  · rintro rfl; exact ⟨φ_r, φ_l, hrl, hten_l, hten_r⟩

theorem hasSingleJumpFromTo_gluedShockProfile (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {φ_l φ_r : ℝ} (hφl : φ_l ∈ Icc 0 α) (hφr : φ_r ∈ Icc β 1) (c ξ_s : ℝ) :
    HasSingleJumpFromTo (gluedShockProfile P g α β φ_l φ_r c ξ_s) φ_r φ_l :=
  ⟨ξ_s, jumpPoints_gluedShockProfile hR hord hP hG hφl hφr c ξ_s,
    leftLim_eq_of_tendsto (tendsto_gluedShockProfile_nhdsLT hR hord hP hG hφr φ_l c ξ_s),
    rightLim_eq_of_tendsto (tendsto_gluedShockProfile_nhdsGT hR hord hP hG hφl φ_r c ξ_s)⟩

theorem shiftEquiv_gluedShockProfile (P g : ℝ → ℝ) (α β φ_l φ_r c ξ_s ξ_s' : ℝ) :
    ShiftEquiv (gluedShockProfile P g α β φ_l φ_r c ξ_s)
      (gluedShockProfile P g α β φ_l φ_r c ξ_s') := by
  refine ⟨ξ_s' - ξ_s, fun ξ ↦ ?_⟩
  simpa [add_sub_cancel] using gluedShockProfile_shift P g α β φ_l φ_r c ξ_s (ξ_s' - ξ_s) ξ

theorem isWaveProfile_gluedShockProfile (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {φ_l φ_r : ℝ} (hφl : φ_l ∈ Icc 0 α) (hφr : φ_r ∈ Icc β 1) (c ξ_s : ℝ) :
    IsWaveProfile univ (gluedShockProfile P g α β φ_l φ_r c ξ_s) := by
  let φ := gluedShockProfile P g α β φ_l φ_r c ξ_s
  have htw_l := gluedShockProfile_isRegularTravelingWave_Iio hR hord hP hG φ_l hφr c ξ_s
  have htw_r := gluedShockProfile_isRegularTravelingWave_Ioi hR hord hP hG hφl φ_r c ξ_s
  have hten_l := tendsto_gluedShockProfile_nhdsLT hR hord hP hG hφr φ_l c ξ_s
  have hjp := jumpPoints_gluedShockProfile hR hord hP hG hφl hφr c ξ_s
  refine IsWaveProfile.of_antitoneOn isOpen_univ (fun ξ _ ↦ ?_)
    ((antitone_gluedShockProfile hR hord hP hG hφl hφr c ξ_s).antitoneOn univ)
    (by rw [hjp]; exact finite_singleton ξ_s) (fun ξ _ ↦ ?_)
  · rcases le_or_gt ξ ξ_s with hle | hgt
    · rcases hle.eq_or_lt with rfl | hlt
      · rw [gluedShockProfile_at_jump hR hord hP hG hφr φ_l c ξ]
        exact ⟨(hord.1.trans (hord.2.1.trans hord.2.2.1)).le.trans hφr.1, hφr.2⟩
      · exact htw_l.1.2.1.1 ξ hlt
    · exact htw_r.1.2.1.1 ξ hgt
  · rcases lt_trichotomy ξ ξ_s with hlt | rfl | hgt
    · exact (htw_l.2.continuousAt (isOpen_Iio.mem_nhds hlt)).tendsto.mono_left nhdsWithin_le_nhds
    · rw [gluedShockProfile_at_jump hR hord hP hG hφr φ_l c ξ]; exact hten_l
    · exact (htw_r.2.continuousAt (isOpen_Ioi.mem_nhds hgt)).tendsto.mono_left nhdsWithin_le_nhds

theorem leftLim_deriv_potential_comp_gluedShockProfile (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {φ_r : ℝ} (hφr : φ_r ∈ Icc β 1) (φ_l c ξ_s : ℝ) :
    leftLim (deriv (P ∘ gluedShockProfile P g α β φ_l φ_r c ξ_s)) ξ_s =
      rightFluxSol P g β c φ_r := by
  let φ := gluedShockProfile P g α β φ_l φ_r c ξ_s
  have ht : Tendsto (deriv (P ∘ φ)) (𝓝[<] ξ_s) (𝓝 (rightFluxSol P g β c φ_r)) := by
    by_cases hr1 : φ_r = 1
    · rw [hr1, rightFluxSol_one]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : x < ξ_s)
      have hev : (P ∘ φ) =ᶠ[𝓝 x] fun _ ↦ P 1 := by
        filter_upwards [isOpen_Iio.mem_nhds hx] with y (hy : y < ξ_s)
        dsimp only [Function.comp_apply, φ]
        rw [gluedShockProfile_of_le _ _ _ _ _ _ _ _ hy.le, ite_eq_left hr1]
      rw [hev.deriv_eq, deriv_const]
    · have hsw := isRegularSemiWavefrontFrom1To_shifted hR hord hP hG
        (a := ξ_s) ⟨hφr.1, lt_of_le_of_ne hφr.2 hr1⟩ c
      have hten := (hsw.extendedFluxProfile_eqOn_rightFluxSol hR hord hP hG
        ⟨hφr.1, lt_of_le_of_ne hφr.2 hr1⟩).2
      refine hten.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : x < ξ_s)
      have hev : (P ∘ rightSemiWavefrontShifted P g β φ_r c ξ_s) =ᶠ[𝓝 x] (P ∘ φ) := by
        filter_upwards [isOpen_Iio.mem_nhds hx] with y (hy : y < ξ_s)
        dsimp only [Function.comp_apply, φ]
        rw [gluedShockProfile_of_le _ _ _ _ _ _ _ _ hy.le, ite_eq_right hr1]
      exact hev.deriv_eq
  exact leftLim_eq_of_tendsto ht

theorem rightLim_deriv_potential_comp_gluedShockProfile (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {φ_l : ℝ} (hφl : φ_l ∈ Icc 0 α) (φ_r c ξ_s : ℝ) :
    rightLim (deriv (P ∘ gluedShockProfile P g α β φ_l φ_r c ξ_s)) ξ_s =
      leftFluxSol P g α c φ_l := by
  let φ := gluedShockProfile P g α β φ_l φ_r c ξ_s
  have ht : Tendsto (deriv (P ∘ φ)) (𝓝[>] ξ_s) (𝓝 (leftFluxSol P g α c φ_l)) := by
    by_cases hl0 : φ_l = 0
    · rw [hl0, leftFluxSol_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : ξ_s < x)
      have hev : (P ∘ φ) =ᶠ[𝓝 x] fun _ ↦ P 0 := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with y (hy : ξ_s < y)
        dsimp only [Function.comp_apply, φ]
        rw [gluedShockProfile_of_gt _ _ _ _ _ _ _ _ hy, ite_eq_left hl0]
      rw [hev.deriv_eq, deriv_const]
    · have hsw := isRegularSemiWavefrontTo0From_shifted hR hord hP hG
        (a := ξ_s) ⟨lt_of_le_of_ne' hφl.1 hl0, hφl.2⟩ c
      have hten := (hsw.extendedFluxProfile_eqOn_leftFluxSol hR hord hP hG
        ⟨lt_of_le_of_ne' hφl.1 hl0, hφl.2⟩).2
      refine hten.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : ξ_s < x)
      have hev : (P ∘ leftSemiWavefrontShifted P g α φ_l c ξ_s) =ᶠ[𝓝 x] (P ∘ φ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with y (hy : ξ_s < y)
        dsimp only [Function.comp_apply, φ]
        rw [gluedShockProfile_of_gt _ _ _ _ _ _ _ _ hy, ite_eq_right hl0]
      exact hev.deriv_eq
  exact rightLim_eq_of_tendsto ht

end GluedProfile

section LemmaConverseAndCharacterization

variable {P g : ℝ → ℝ} {α γ β c : ℝ}

private lemma eq_one_on_Iio_of_antitone_leftLim {φ : ℝ → ℝ} (hanti : Antitone φ)
    (hle1 : ∀ ξ : ℝ, φ ξ ≤ 1) {ξ_s : ℝ} (hl : Tendsto φ (𝓝[<] ξ_s) (𝓝 1)) :
    ∀ ξ < ξ_s, φ ξ = 1 := fun ξ hξ ↦
  le_antisymm (hle1 ξ) (le_of_tendsto hl (by
    filter_upwards [Ioo_mem_nhdsLT hξ] with y hy using hanti hy.1.le))

private lemma eq_zero_on_Ioi_of_antitone_rightLim {φ : ℝ → ℝ} (hanti : Antitone φ)
    (h0le : ∀ ξ : ℝ, 0 ≤ φ ξ) {ξ_s : ℝ} (hr : Tendsto φ (𝓝[>] ξ_s) (𝓝 0)) :
    ∀ ξ > ξ_s, φ ξ = 0 := fun ξ hξ ↦
  le_antisymm (ge_of_tendsto hr (by
    filter_upwards [Ioo_mem_nhdsGT hξ] with y hy using hanti hy.2.le)) (h0le ξ)

/-- Any shock wavefront connecting $1$ to $0$ with speed $c$ and single jump from
$\varphi_r \in [\beta, 1]$ to $\varphi_\ell \in [0, \alpha]$ is a horizontal shift of
`gluedShockProfile P g α β φ_l φ_r c ξ_s`. -/
theorem shiftEquiv_gluedShockProfile_of_isShockWavefront10 (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {φ_l φ_r c : ℝ} (hφl : φ_l ∈ Icc 0 α) (hφr : φ_r ∈ Icc β 1) (ξ_s : ℝ) {φ : ℝ → ℝ}
    (hwf : IsShockWavefront10 P g c φ) (hjump : HasSingleJumpFromTo φ φ_r φ_l) :
    ShiftEquiv (gluedShockProfile P g α β φ_l φ_r c ξ_s) φ := by
  obtain ⟨ξ₁, hjp_eq, hl_eq, hr_eq⟩ := hjump
  have hξ₁ : ξ₁ ∈ jumpPoints univ φ := by rw [hjp_eq]; exact mem_singleton ξ₁
  have hjp := (mem_jumpPoints_iff.mp hξ₁).2
  have hten_l : Tendsto φ (𝓝[<] ξ₁) (𝓝 φ_r) := hl_eq ▸ tendsto_leftLim_of_isJumpPoint hjp
  have hten_r : Tendsto φ (𝓝[>] ξ₁) (𝓝 φ_l) := hr_eq ▸ tendsto_rightLim_of_isJumpPoint hjp
  have hanti : Antitone φ := hwf.1.antitone
  have hleft_branch : ∀ ξ < ξ₁, φ ξ = gluedShockProfile P g α β φ_l φ_r c ξ₁ ξ := by
    intro ξ hξ
    rw [gluedShockProfile_of_le _ _ _ _ _ _ _ _ hξ.le]
    by_cases hr1 : φ_r = 1
    · rw [ite_eq_left hr1]
      exact eq_one_on_Iio_of_antitone_leftLim hanti (fun z ↦ (hwf.1.1.2.1.1 z (mem_univ z)).2)
        (hr1 ▸ hten_l) ξ hξ
    · rw [ite_eq_right hr1]
      have hsub_cl : Iio ξ₁ ⊆ contLocus univ φ := fun x hx ↦
        ⟨mem_univ x, fun h ↦ by rw [hjp_eq, mem_singleton_iff] at h; exact hx.ne h⟩
      have htw_l : IsRegularTravelingWave P g (Iio ξ₁) c φ :=
        ⟨hwf.1.1.mono (isOpenInterval_Iio ξ₁) (subset_univ _),
          hwf.1.1.2.1.continuousOn_contLocus.mono hsub_cl⟩
      have hr_lt1 : φ_r < 1 := lt_of_le_of_ne hφr.2 hr1
      have hnc_l : ∃ x₁ ∈ Iio ξ₁, ∃ x₂ ∈ Iio ξ₁, φ x₁ ≠ φ x₂ := by
        have hmid_lt : (φ_r + 1) / 2 < 1 := by linarith
        have hlt_mid : φ_r < (φ_r + 1) / 2 := by linarith
        obtain ⟨x₁, hx₁⟩ :=
          ((hwf.1.2.2.1.eventually (Ioi_mem_nhds hmid_lt)).and (eventually_lt_atBot ξ₁)).exists
        obtain ⟨x₂, hx₂⟩ :=
          ((hten_l.eventually (Iio_mem_nhds hlt_mid)).and (Ioo_mem_nhdsLT hx₁.2)).exists
        exact ⟨x₁, hx₁.2, x₂, hx₂.2.2, (hx₂.1.trans hx₁.1).ne'⟩
      have hsw_l : IsRegularSemiWavefrontFrom1To P g ξ₁ φ_r c φ :=
        ⟨⟨htw_l, Or.inr (fun _ _ _ _ hxy ↦ hanti hxy), hnc_l, hwf.1.2.2.1⟩, hten_l⟩
      exact eqOn_shifted_of_isRegularSemiWavefrontFrom1To hR hord hP hG ⟨hφr.1, hr_lt1⟩ hsw_l hξ
  have hright_branch : ∀ ξ > ξ₁, φ ξ = gluedShockProfile P g α β φ_l φ_r c ξ₁ ξ := by
    intro ξ hξ
    rw [gluedShockProfile_of_gt _ _ _ _ _ _ _ _ hξ]
    by_cases hl0 : φ_l = 0
    · rw [ite_eq_left hl0]
      exact eq_zero_on_Ioi_of_antitone_rightLim hanti (fun z ↦ (hwf.1.1.2.1.1 z (mem_univ z)).1)
        (hl0 ▸ hten_r) ξ hξ
    · rw [ite_eq_right hl0]
      have hsub_cl : Ioi ξ₁ ⊆ contLocus univ φ := fun x hx ↦
        ⟨mem_univ x, fun h ↦ by rw [hjp_eq, mem_singleton_iff] at h; exact hx.ne' h⟩
      have htw_r : IsRegularTravelingWave P g (Ioi ξ₁) c φ :=
        ⟨hwf.1.1.mono (isOpenInterval_Ioi ξ₁) (subset_univ _),
          hwf.1.1.2.1.continuousOn_contLocus.mono hsub_cl⟩
      have hl_pos : 0 < φ_l := lt_of_le_of_ne' hφl.1 hl0
      have hnc_r : ∃ x₁ ∈ Ioi ξ₁, ∃ x₂ ∈ Ioi ξ₁, φ x₁ ≠ φ x₂ := by
        obtain ⟨x₁, hx₁⟩ :=
          ((hwf.1.2.2.2.eventually (Iio_mem_nhds (half_pos hl_pos))).and
            (eventually_gt_atTop ξ₁)).exists
        obtain ⟨x₂, hx₂⟩ :=
          ((hten_r.eventually (Ioi_mem_nhds (half_lt_self hl_pos))).and
            (Ioo_mem_nhdsGT hx₁.2)).exists
        exact ⟨x₁, hx₁.2, x₂, hx₂.2.1, (hx₁.1.trans hx₂.1).ne⟩
      have hsw_r : IsRegularSemiWavefrontTo0From P g ξ₁ φ_l c φ :=
        ⟨⟨htw_r, Or.inr (fun _ _ _ _ hxy ↦ hanti hxy), hnc_r, hwf.1.2.2.2⟩, hten_r⟩
      exact eqOn_shifted_of_isRegularSemiWavefrontTo0From hR hord hP hG ⟨hl_pos, hφl.2⟩ hsw_r hξ
  refine ⟨ξ₁ - ξ_s, fun ξ ↦ ?_⟩
  have hshift := gluedShockProfile_shift P g α β φ_l φ_r c ξ_s (ξ₁ - ξ_s) ξ
  rw [add_sub_cancel] at hshift
  rw [← hshift]
  rcases lt_trichotomy ξ ξ₁ with hlt | rfl | hgt
  · exact hleft_branch ξ hlt
  · rw [gluedShockProfile_at_jump hR hord hP hG hφr φ_l c ξ, ← hl_eq,
      hwf.1.1.2.1.leftLim_eq_self (mem_univ ξ)]
  · exact hright_branch ξ hgt

private lemma hasCompactSupport_tsupport_subset_Ioo {ψ : ℝ → ℝ} (hψs : HasCompactSupport ψ)
    (ξ_s : ℝ) : ∃ a b : ℝ, a < ξ_s ∧ ξ_s < b ∧ tsupport ψ ⊆ Ioo a b := by
  by_cases hne : (tsupport ψ).Nonempty
  · have hbd_lo := hψs.isBounded.bddBelow
    have hbd_hi := hψs.isBounded.bddAbove
    refine ⟨min (sInf (tsupport ψ) - 1) (ξ_s - 1), max (sSup (tsupport ψ) + 1) (ξ_s + 1),
      (min_le_right _ _).trans_lt (by linarith),
      (by linarith : ξ_s < _).trans_le (le_max_right _ _), fun x hx ↦ ⟨?_, ?_⟩⟩
    · exact ((min_le_left _ _).trans_lt
        (by linarith : sInf (tsupport ψ) - 1 < sInf (tsupport ψ))).trans_le (csInf_le hbd_lo hx)
    · exact (le_csSup hbd_hi hx).trans_lt
        ((by linarith : sSup (tsupport ψ) < sSup (tsupport ψ) + 1).trans_le (le_max_left _ _))
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨ξ_s - 1, ξ_s + 1, by linarith, by linarith, by rw [hne]; exact empty_subset _⟩

private lemma piecewise_test_integral_formula (hR : IsConditionR P g) {ξ_s c φ_l φ_r z_l z_r : ℝ}
    {φ : ℝ → ℝ} (hprof : IsWaveProfile univ φ)
    (htw_l : IsRegularTravelingWave P g (Iio ξ_s) c φ)
    (htw_r : IsRegularTravelingWave P g (Ioi ξ_s) c φ)
    (hφr_01 : φ_r ∈ Icc 0 1) (hφl_01 : φ_l ∈ Icc 0 1)
    (hlim_r : Tendsto φ (𝓝[<] ξ_s) (𝓝 φ_r))
    (hlim_l : Tendsto φ (𝓝[>] ξ_s) (𝓝 φ_l))
    (hd_r : Tendsto (deriv (P ∘ φ)) (𝓝[<] ξ_s) (𝓝 z_r))
    (hd_l : Tendsto (deriv (P ∘ φ)) (𝓝[>] ξ_s) (𝓝 z_l))
    {ψ : ℝ → ℝ} (hψd : ContDiff ℝ ∞ ψ) (hψs : HasCompactSupport ψ) :
    ∫ ξ, (P (φ ξ) * iteratedDeriv 2 ψ ξ - c * φ ξ * deriv ψ ξ + g (φ ξ) * ψ ξ) =
      (P φ_r - P φ_l) * deriv ψ ξ_s - (z_r - z_l + c * (φ_r - φ_l)) * ψ ξ_s := by
  obtain ⟨a, b, ha_lt, hb_lt, hψIoo⟩ := hasCompactSupport_tsupport_subset_Ioo hψs ξ_s
  have hab : a < b := ha_lt.trans hb_lt
  let Ω : TopologicalSpace.Opens ℝ := ⟨univ, isOpen_univ⟩
  let ψ₂ : 𝓓(Ω, ℝ) := ⟨iteratedDeriv 2 ψ, by
      have heq : iteratedDeriv 2 ψ = deriv (deriv ψ) := by
        ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [heq]; exact (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hψd).2).2,
    by
      have heq : iteratedDeriv 2 ψ = deriv (deriv ψ) := by
        ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [heq]; exact hψs.deriv.deriv,
    subset_univ _⟩
  let ψ₁ : 𝓓(Ω, ℝ) := ⟨deriv ψ, (contDiff_infty_iff_deriv.mp hψd).2, hψs.deriv, subset_univ _⟩
  let ψ₀ : 𝓓(Ω, ℝ) := ⟨ψ, hψd, hψs, subset_univ _⟩
  have hiP : Integrable (fun ξ ↦ P (φ ξ) * iteratedDeriv 2 ψ ξ) := by
    have h := ψ₂.integrable_smul (hprof.locallyIntegrableOn_comp isOpen_univ hR.1.continuousOn)
    simpa only [ψ₂, TestFunction.coe_mk, Function.comp_apply, smul_eq_mul, mul_comm] using h
  have hiφ : Integrable (fun ξ ↦ c * φ ξ * deriv ψ ξ) := by
    have h0 : Integrable (fun ξ ↦ φ ξ * deriv ψ ξ) := by
      have h := ψ₁.integrable_smul (hprof.locallyIntegrableOn isOpen_univ)
      simpa only [ψ₁, TestFunction.coe_mk, smul_eq_mul, mul_comm] using h
    simpa only [mul_assoc] using h0.const_mul c
  have hig : Integrable (fun ξ ↦ g (φ ξ) * ψ ξ) := by
    have h := ψ₀.integrable_smul (hprof.locallyIntegrableOn_comp isOpen_univ hR.2.1)
    simpa only [ψ₀, TestFunction.coe_mk, Function.comp_apply, smul_eq_mul, mul_comm] using h
  let L : ℝ → ℝ := fun ξ ↦ P (φ ξ) * iteratedDeriv 2 ψ ξ - c * φ ξ * deriv ψ ξ + g (φ ξ) * ψ ξ
  have hiL : Integrable L := (hiP.sub hiφ).add hig
  have hL_univ_eq : ∫ ξ, L ξ = ∫ ξ in a..b, L ξ := by
    rw [intervalIntegral.integral_of_le hab.le]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ ?_).symm
    have hn : ξ ∉ tsupport ψ := fun hm ↦ hξ ⟨(hψIoo hm).1, (hψIoo hm).2.le⟩
    have hd1 : deriv ψ ξ = 0 := deriv_of_notMem_tsupport hn
    have hd2 : iteratedDeriv 2 ψ ξ = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact deriv_of_notMem_tsupport fun h ↦ hn (tsupport_deriv_subset h)
    have h0 : ψ ξ = 0 := image_eq_zero_of_notMem_tsupport hn
    simp [L, hd1, hd2, h0]
  have hiL_a : IntervalIntegrable L volume a ξ_s := hiL.intervalIntegrable
  have hiL_b : IntervalIntegrable L volume ξ_s b := hiL.intervalIntegrable
  have hψa : ψ a = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hψIoo h).1.ne rfl
  have hψb : ψ b = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hψIoo h).2.ne rfl
  have hdψa : deriv ψ a = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ (hψIoo (tsupport_deriv_subset h)).1.ne rfl
  have hdψb : deriv ψ b = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ (hψIoo (tsupport_deriv_subset h)).2.ne rfl
  have hψ_d1 : ContDiff ℝ 1 ψ := hψd.of_le (by simp)
  have hψ'_d1 : ContDiff ℝ 1 (deriv ψ) := (contDiff_infty_iff_deriv.mp hψd).2.of_le (by simp)
  -- Left half `(a, ξ_s)`
  have hint_left : ∫ ξ in a..ξ_s, L ξ =
      P φ_r * deriv ψ ξ_s - (z_r + c * φ_r) * ψ ξ_s := by
    obtain ⟨H_L, hH_cont, _, hH_eq, hH_da⟩ :=
      htw_l.1.exists_continuousOn_flux_add_convection hR.1 hR.2.1
    have hcl_l : contLocus (Iio ξ_s) φ = Iio ξ_s := contLocus_eq_of_isRegularTravelingWave htw_l
    have hPφ_c1 : ContDiffOn ℝ 1 (P ∘ φ) (Iio ξ_s) := by
      rw [← hcl_l]; exact htw_l.1.contDiffOn_potential_comp_contLocus hR.1 hR.2.1
    have hdPφ_cont : ContinuousOn (deriv (P ∘ φ)) (Iio ξ_s) := by
      rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio] at hPφ_c1
      simpa [contDiffOn_zero] using hPφ_c1.2.2
    have hPφ_cont : ContinuousOn (P ∘ φ) (Iio ξ_s) :=
      htw_l.1.continuousOn_potential_comp hR.1 hR.2.1
    have hax_val : ∀ x ∈ Ioo a ξ_s, ∫ ξ in a..x, L ξ = P (φ x) * deriv ψ x - H_L x * ψ x := by
      intro x hx
      have hsub : Icc a x ⊆ Iio ξ_s := fun t ht ↦ ht.2.trans_lt hx.2
      have hucc : [[a, x]] = Icc a x := uIcc_of_le hx.1.le
      have hibp1 : ∫ t in a..x, (deriv (P ∘ φ) t * deriv ψ t + P (φ t) * iteratedDeriv 2 ψ t) =
          P (φ x) * deriv ψ x - P (φ a) * deriv ψ a := by
        refine intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt (hucc ▸ hPφ_cont.mono hsub)
          hψ'_d1.continuous.continuousOn ?_ ?_ (hucc ▸ hdPφ_cont.mono hsub).intervalIntegrable
          ((hψ'_d1.continuous_deriv le_rfl).congr (fun t ↦ by
            rw [iteratedDeriv_succ, iteratedDeriv_one])).continuousOn.intervalIntegrable
        · intro t ht
          have ht_Icc : t ∈ Icc a x := Ioo_subset_Icc_self
            (by rwa [min_eq_left hx.1.le, max_eq_right hx.1.le] at ht)
          have ht_Iio : t ∈ Iio ξ_s := hsub ht_Icc
          exact ((hPφ_c1.differentiableOn one_ne_zero t ht_Iio).differentiableAt
            (isOpen_Iio.mem_nhds ht_Iio)).hasDerivAt
        · intro t _
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          exact ((hψ'_d1.differentiable one_ne_zero).differentiableAt).hasDerivAt
      have hgφ_cont : ContinuousOn (fun t ↦ g (φ t)) (Icc a x) :=
        hR.2.1.comp (htw_l.2.mono hsub) fun t ht ↦ htw_l.1.2.1.1 t (hsub ht)
      have hibp2 : ∫ t in a..x, (-g (φ t) * ψ t + H_L t * deriv ψ t) =
          H_L x * ψ x - H_L a * ψ a := by
        refine intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt (hucc ▸ hH_cont.mono hsub)
          hψ_d1.continuous.continuousOn ?_ ?_ (hucc ▸ hgφ_cont.neg).intervalIntegrable
          (hψ_d1.continuous_deriv le_rfl).continuousOn.intervalIntegrable
        · intro t ht
          have ht_Icc : t ∈ Icc a x := Ioo_subset_Icc_self
            (by rwa [min_eq_left hx.1.le, max_eq_right hx.1.le] at ht)
          exact hH_da t (by rw [hcl_l]; exact hsub ht_Icc)
        · intro t _
          exact ((hψ_d1.differentiable one_ne_zero).differentiableAt).hasDerivAt
      have hi1 : IntervalIntegrable (fun t ↦ deriv (P ∘ φ) t * deriv ψ t +
            P (φ t) * iteratedDeriv 2 ψ t) volume a x :=
        ((hucc ▸ hdPφ_cont.mono hsub).mul hψ'_d1.continuous.continuousOn).add
          ((hucc ▸ hPφ_cont.mono hsub).mul (hψ'_d1.continuous_deriv le_rfl |>.congr fun t ↦ by
            rw [iteratedDeriv_succ, iteratedDeriv_one]).continuousOn) |>.intervalIntegrable
      have hi2 : IntervalIntegrable (fun t ↦ -g (φ t) * ψ t + H_L t * deriv ψ t) volume a x :=
        ((hucc ▸ hgφ_cont.neg).mul hψ_d1.continuous.continuousOn).add
          ((hucc ▸ hH_cont.mono hsub).mul (hψ_d1.continuous_deriv le_rfl).continuousOn)
            |>.intervalIntegrable
      have hsub_int := intervalIntegral.integral_sub hi1 hi2
      have hcongr : ∫ t in a..x, ((deriv (P ∘ φ) t * deriv ψ t + P (φ t) * iteratedDeriv 2 ψ t) -
            (-g (φ t) * ψ t + H_L t * deriv ψ t)) = ∫ t in a..x, L t := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hx.1.le] at ht
        have hH := hH_eq (by rw [hcl_l]; exact hsub ht)
        dsimp only [L] at hH ⊢
        rw [hH]; ring
      rw [← hcongr, hsub_int, hibp1, hibp2, hψa, hdψa]
      ring
    have hten_int : Tendsto (fun x ↦ ∫ ξ in a..x, L ξ) (𝓝[<] ξ_s) (𝓝 (∫ ξ in a..ξ_s, L ξ)) := by
      have hprim := intervalIntegral.continuousOn_primitive_interval (a := a) (b := ξ_s)
        hiL.integrableOn
      have hten := (hprim ξ_s (by
        rw [uIcc_of_le ha_lt.le]; exact right_mem_Icc.mpr ha_lt.le)).tendsto
      refine hten.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_))
      filter_upwards [Ioo_mem_nhdsLT ha_lt] with x hx
      rw [uIcc_of_le ha_lt.le]; exact Ioo_subset_Icc_self hx
    have hten_φ_Icc : Tendsto φ (𝓝[<] ξ_s) (𝓝[Icc (0 : ℝ) 1] φ_r) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim_r, by
        filter_upwards [self_mem_nhdsWithin] with x _ using hprof.1 x (mem_univ x)⟩
    have hten_P : Tendsto (fun x ↦ P (φ x)) (𝓝[<] ξ_s) (𝓝 (P φ_r)) :=
      (hR.1.continuousOn φ_r hφr_01).tendsto.comp hten_φ_Icc
    have hten_H : Tendsto H_L (𝓝[<] ξ_s) (𝓝 (z_r + c * φ_r)) := by
      refine (hd_r.add ((tendsto_const_nhds (x := c)).mul hlim_r)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : x < ξ_s)
      exact (hH_eq (by rw [hcl_l]; exact hx)).symm
    have hten_rhs : Tendsto (fun x ↦ P (φ x) * deriv ψ x - H_L x * ψ x) (𝓝[<] ξ_s)
        (𝓝 (P φ_r * deriv ψ ξ_s - (z_r + c * φ_r) * ψ ξ_s)) :=
      (hten_P.mul ((hψ'_d1.continuous).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).sub
        (hten_H.mul (hψ_d1.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
    have hten_lhs := hten_rhs.congr' <| by
      filter_upwards [Ioo_mem_nhdsLT ha_lt] with x hx
      exact (hax_val x hx).symm
    exact tendsto_nhds_unique hten_int hten_lhs
  -- Right half `(ξ_s, b)`
  have hint_right : ∫ ξ in ξ_s..b, L ξ =
      -(P φ_l * deriv ψ ξ_s - (z_l + c * φ_l) * ψ ξ_s) := by
    obtain ⟨H_R, hH_cont, _, hH_eq, hH_da⟩ :=
      htw_r.1.exists_continuousOn_flux_add_convection hR.1 hR.2.1
    have hcl_r : contLocus (Ioi ξ_s) φ = Ioi ξ_s := contLocus_eq_of_isRegularTravelingWave htw_r
    have hPφ_c1 : ContDiffOn ℝ 1 (P ∘ φ) (Ioi ξ_s) := by
      rw [← hcl_r]; exact htw_r.1.contDiffOn_potential_comp_contLocus hR.1 hR.2.1
    have hdPφ_cont : ContinuousOn (deriv (P ∘ φ)) (Ioi ξ_s) := by
      rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at hPφ_c1
      simpa [contDiffOn_zero] using hPφ_c1.2.2
    have hPφ_cont : ContinuousOn (P ∘ φ) (Ioi ξ_s) :=
      htw_r.1.continuousOn_potential_comp hR.1 hR.2.1
    have hyb_val : ∀ y ∈ Ioo ξ_s b,
        ∫ ξ in y..b, L ξ = -(P (φ y) * deriv ψ y - H_R y * ψ y) := by
      intro y hy
      have hsub : Icc y b ⊆ Ioi ξ_s := fun t ht ↦ hy.1.trans_le ht.1
      have hucc : [[y, b]] = Icc y b := uIcc_of_le hy.2.le
      have hibp1 : ∫ t in y..b, (deriv (P ∘ φ) t * deriv ψ t + P (φ t) * iteratedDeriv 2 ψ t) =
          P (φ b) * deriv ψ b - P (φ y) * deriv ψ y := by
        refine intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt (hucc ▸ hPφ_cont.mono hsub)
          hψ'_d1.continuous.continuousOn ?_ ?_ (hucc ▸ hdPφ_cont.mono hsub).intervalIntegrable
          ((hψ'_d1.continuous_deriv le_rfl).congr (fun t ↦ by
            rw [iteratedDeriv_succ, iteratedDeriv_one])).continuousOn.intervalIntegrable
        · intro t ht
          have ht_Icc : t ∈ Icc y b := Ioo_subset_Icc_self
            (by rwa [min_eq_left hy.2.le, max_eq_right hy.2.le] at ht)
          have ht_Ioi : t ∈ Ioi ξ_s := hsub ht_Icc
          exact ((hPφ_c1.differentiableOn one_ne_zero t ht_Ioi).differentiableAt
            (isOpen_Ioi.mem_nhds ht_Ioi)).hasDerivAt
        · intro t _
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          exact ((hψ'_d1.differentiable one_ne_zero).differentiableAt).hasDerivAt
      have hgφ_cont : ContinuousOn (fun t ↦ g (φ t)) (Icc y b) :=
        hR.2.1.comp (htw_r.2.mono hsub) fun t ht ↦ htw_r.1.2.1.1 t (hsub ht)
      have hibp2 : ∫ t in y..b, (-g (φ t) * ψ t + H_R t * deriv ψ t) =
          H_R b * ψ b - H_R y * ψ y := by
        refine intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt (hucc ▸ hH_cont.mono hsub)
          hψ_d1.continuous.continuousOn ?_ ?_ (hucc ▸ hgφ_cont.neg).intervalIntegrable
          (hψ_d1.continuous_deriv le_rfl).continuousOn.intervalIntegrable
        · intro t ht
          have ht_Icc : t ∈ Icc y b := Ioo_subset_Icc_self
            (by rwa [min_eq_left hy.2.le, max_eq_right hy.2.le] at ht)
          exact hH_da t (by rw [hcl_r]; exact hsub ht_Icc)
        · intro t _
          exact ((hψ_d1.differentiable one_ne_zero).differentiableAt).hasDerivAt
      have hi1 : IntervalIntegrable (fun t ↦ deriv (P ∘ φ) t * deriv ψ t +
            P (φ t) * iteratedDeriv 2 ψ t) volume y b :=
        ((hucc ▸ hdPφ_cont.mono hsub).mul hψ'_d1.continuous.continuousOn).add
          ((hucc ▸ hPφ_cont.mono hsub).mul (hψ'_d1.continuous_deriv le_rfl |>.congr fun t ↦ by
            rw [iteratedDeriv_succ, iteratedDeriv_one]).continuousOn) |>.intervalIntegrable
      have hi2 : IntervalIntegrable (fun t ↦ -g (φ t) * ψ t + H_R t * deriv ψ t) volume y b :=
        ((hucc ▸ hgφ_cont.neg).mul hψ_d1.continuous.continuousOn).add
          ((hucc ▸ hH_cont.mono hsub).mul (hψ_d1.continuous_deriv le_rfl).continuousOn)
            |>.intervalIntegrable
      have hsub_int := intervalIntegral.integral_sub hi1 hi2
      have hcongr : ∫ t in y..b, ((deriv (P ∘ φ) t * deriv ψ t + P (φ t) * iteratedDeriv 2 ψ t) -
            (-g (φ t) * ψ t + H_R t * deriv ψ t)) = ∫ t in y..b, L t := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hy.2.le] at ht
        have hH := hH_eq (by rw [hcl_r]; exact hsub ht)
        dsimp only [L] at hH ⊢
        rw [hH]; ring
      rw [← hcongr, hsub_int, hibp1, hibp2, hψb, hdψb]
      ring
    have hten_int : Tendsto (fun y ↦ ∫ ξ in y..b, L ξ) (𝓝[>] ξ_s) (𝓝 (∫ ξ in ξ_s..b, L ξ)) := by
      have hprim := intervalIntegral.continuousOn_primitive_interval' hiL_b
        (show ξ_s ∈ uIcc ξ_s b by rw [uIcc_of_le hb_lt.le]; exact left_mem_Icc.mpr hb_lt.le)
      have hten := (hprim ξ_s (by
        rw [uIcc_of_le hb_lt.le]; exact left_mem_Icc.mpr hb_lt.le)).tendsto
      have hten0 : Tendsto (fun y ↦ ∫ ξ in ξ_s..y, L ξ) (𝓝[>] ξ_s) (𝓝 0) := by
        rw [intervalIntegral.integral_same] at hten
        refine hten.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_))
        filter_upwards [Ioo_mem_nhdsGT hb_lt] with y hy
        rw [uIcc_of_le hb_lt.le]; exact Ioo_subset_Icc_self hy
      have hsub_ten : Tendsto (fun y ↦ (∫ ξ in ξ_s..b, L ξ) - ∫ ξ in ξ_s..y, L ξ)
          (𝓝[>] ξ_s) (𝓝 (∫ ξ in ξ_s..b, L ξ)) := by
        simpa using (tendsto_const_nhds (x := ∫ ξ in ξ_s..b, L ξ)).sub hten0
      refine hsub_ten.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hb_lt] with y hy
      have h1 : IntervalIntegrable L volume ξ_s y := hiL.intervalIntegrable
      have h2 : IntervalIntegrable L volume y b := hiL.intervalIntegrable
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hten_φ_Icc : Tendsto φ (𝓝[>] ξ_s) (𝓝[Icc (0 : ℝ) 1] φ_l) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim_l, by
        filter_upwards [self_mem_nhdsWithin] with x _ using hprof.1 x (mem_univ x)⟩
    have hten_P : Tendsto (fun x ↦ P (φ x)) (𝓝[>] ξ_s) (𝓝 (P φ_l)) :=
      (hR.1.continuousOn φ_l hφl_01).tendsto.comp hten_φ_Icc
    have hten_H : Tendsto H_R (𝓝[>] ξ_s) (𝓝 (z_l + c * φ_l)) := by
      refine (hd_l.add ((tendsto_const_nhds (x := c)).mul hlim_l)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : ξ_s < x)
      exact (hH_eq (by rw [hcl_r]; exact hx)).symm
    have hten_rhs : Tendsto (fun y ↦ -(P (φ y) * deriv ψ y - H_R y * ψ y)) (𝓝[>] ξ_s)
        (𝓝 (-(P φ_l * deriv ψ ξ_s - (z_l + c * φ_l) * ψ ξ_s))) :=
      ((hten_P.mul ((hψ'_d1.continuous).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).sub
        (hten_H.mul (hψ_d1.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))).neg
    have hten_lhs := hten_rhs.congr' <| by
      filter_upwards [Ioo_mem_nhdsGT hb_lt] with y hy
      exact (hyb_val y hy).symm
    exact tendsto_nhds_unique hten_int hten_lhs
  have hadd := intervalIntegral.integral_add_adjacent_intervals hiL_a hiL_b
  rw [hL_univ_eq, ← hadd, hint_left, hint_right]
  ring

/-- Core sufficiency result for the glued profile `\eqref{e:gluing}`: if $(\varphi_\ell, \varphi_r)
\in [0, \alpha] \times [\beta, 1]$ satisfies $P(\varphi_\ell) = P(\varphi_r)$ and the flux–speed
Rankine–Hugoniot relation $z_c(\varphi_r) - z_c(\varphi_\ell) + c(\varphi_r - \varphi_\ell) = 0$,
then `gluedShockProfile P g α β φ_l φ_r c ξ_s` is a shock wavefront connecting $1$ to $0$ with
speed $c$ and single jump from $\varphi_r$ to $\varphi_\ell$ at $\xi_s$. -/
theorem isShockWavefront10_gluedShockProfile (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {φ_l φ_r : ℝ} (hφl : φ_l ∈ Icc 0 α) (hφr : φ_r ∈ Icc β 1) (hPeq : P φ_l = P φ_r)
    (c ξ_s : ℝ)
    (hRH : rightFluxSol P g β c φ_r - leftFluxSol P g α c φ_l + c * (φ_r - φ_l) = 0) :
    IsShockWavefront10 P g c (gluedShockProfile P g α β φ_l φ_r c ξ_s) ∧
      HasSingleJumpFromTo (gluedShockProfile P g α β φ_l φ_r c ξ_s) φ_r φ_l := by
  let φ := gluedShockProfile P g α β φ_l φ_r c ξ_s
  have hprof := isWaveProfile_gluedShockProfile hR hord hP hG hφl hφr c ξ_s
  have hanti := antitone_gluedShockProfile hR hord hP hG hφl hφr c ξ_s
  have hbot := tendsto_gluedShockProfile_atBot hR hord hP hG hφr φ_l c ξ_s
  have htop := tendsto_gluedShockProfile_atTop hR hord hP hG hφl φ_r c ξ_s
  have hjump := hasSingleJumpFromTo_gluedShockProfile hR hord hP hG hφl hφr c ξ_s
  have htw_l := gluedShockProfile_isRegularTravelingWave_Iio hR hord hP hG φ_l hφr c ξ_s
  have htw_r := gluedShockProfile_isRegularTravelingWave_Ioi hR hord hP hG hφl φ_r c ξ_s
  have hlim_r := tendsto_gluedShockProfile_nhdsLT hR hord hP hG hφr φ_l c ξ_s
  have hlim_l := tendsto_gluedShockProfile_nhdsGT hR hord hP hG hφl φ_r c ξ_s
  have hd_r : Tendsto (deriv (P ∘ φ)) (𝓝[<] ξ_s) (𝓝 (rightFluxSol P g β c φ_r)) := by
    rw [← leftLim_deriv_potential_comp_gluedShockProfile hR hord hP hG hφr φ_l c ξ_s]
    have h0 := leftLim_deriv_potential_comp_gluedShockProfile hR hord hP hG hφr φ_l c ξ_s
    by_cases hr1 : φ_r = 1
    · rw [h0, hr1, rightFluxSol_one]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : x < ξ_s)
      have hev : (P ∘ φ) =ᶠ[𝓝 x] fun _ ↦ P 1 := by
        filter_upwards [isOpen_Iio.mem_nhds hx] with y (hy : y < ξ_s)
        dsimp only [Function.comp_apply, φ]
        rw [gluedShockProfile_of_le _ _ _ _ _ _ _ _ hy.le, ite_eq_left hr1]
      rw [hev.deriv_eq, deriv_const]
    · have hsw := isRegularSemiWavefrontFrom1To_shifted hR hord hP hG
        (a := ξ_s) ⟨hφr.1, lt_of_le_of_ne hφr.2 hr1⟩ c
      have hten := (hsw.extendedFluxProfile_eqOn_rightFluxSol hR hord hP hG
        ⟨hφr.1, lt_of_le_of_ne hφr.2 hr1⟩).2
      rw [h0]
      refine hten.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : x < ξ_s)
      have hev : (P ∘ rightSemiWavefrontShifted P g β φ_r c ξ_s) =ᶠ[𝓝 x] (P ∘ φ) := by
        filter_upwards [isOpen_Iio.mem_nhds hx] with y (hy : y < ξ_s)
        dsimp only [Function.comp_apply, φ]
        rw [gluedShockProfile_of_le _ _ _ _ _ _ _ _ hy.le, ite_eq_right hr1]
      exact hev.deriv_eq
  have hd_l : Tendsto (deriv (P ∘ φ)) (𝓝[>] ξ_s) (𝓝 (leftFluxSol P g α c φ_l)) := by
    rw [← rightLim_deriv_potential_comp_gluedShockProfile hR hord hP hG hφl φ_r c ξ_s]
    have h0 := rightLim_deriv_potential_comp_gluedShockProfile hR hord hP hG hφl φ_r c ξ_s
    by_cases hl0 : φ_l = 0
    · rw [h0, hl0, leftFluxSol_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : ξ_s < x)
      have hev : (P ∘ φ) =ᶠ[𝓝 x] fun _ ↦ P 0 := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with y (hy : ξ_s < y)
        dsimp only [Function.comp_apply, φ]
        rw [gluedShockProfile_of_gt _ _ _ _ _ _ _ _ hy, ite_eq_left hl0]
      rw [hev.deriv_eq, deriv_const]
    · have hsw := isRegularSemiWavefrontTo0From_shifted hR hord hP hG
        (a := ξ_s) ⟨lt_of_le_of_ne' hφl.1 hl0, hφl.2⟩ c
      have hten := (hsw.extendedFluxProfile_eqOn_leftFluxSol hR hord hP hG
        ⟨lt_of_le_of_ne' hφl.1 hl0, hφl.2⟩).2
      rw [h0]
      refine hten.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : ξ_s < x)
      have hev : (P ∘ leftSemiWavefrontShifted P g α φ_l c ξ_s) =ᶠ[𝓝 x] (P ∘ φ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with y (hy : ξ_s < y)
        dsimp only [Function.comp_apply, φ]
        rw [gluedShockProfile_of_gt _ _ _ _ _ _ _ _ hy, ite_eq_right hl0]
      exact hev.deriv_eq
  have htw : IsTravelingWave P g univ c φ := by
    refine ⟨isOpenInterval_univ, hprof, fun ψ hψd hψs _ ↦ ?_⟩
    have hφr_01 : φ_r ∈ Icc (0 : ℝ) 1 :=
      ⟨(hord.1.trans (hord.2.1.trans hord.2.2.1)).le.trans hφr.1, hφr.2⟩
    have hφl_01 : φ_l ∈ Icc (0 : ℝ) 1 :=
      ⟨hφl.1, hφl.2.trans (hord.2.1.trans (hord.2.2.1.trans hord.2.2.2)).le⟩
    have hfor := piecewise_test_integral_formula hR hprof htw_l htw_r hφr_01 hφl_01
      hlim_r hlim_l hd_r hd_l hψd hψs
    rw [hPeq, sub_self, zero_mul, hRH, zero_mul, sub_self] at hfor
    let Ω : TopologicalSpace.Opens ℝ := ⟨univ, isOpen_univ⟩
    let ψ₂ : 𝓓(Ω, ℝ) := ⟨iteratedDeriv 2 ψ, by
        have heq : iteratedDeriv 2 ψ = deriv (deriv ψ) := by
          ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]
        rw [heq]; exact (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hψd).2).2,
      by
        have heq : iteratedDeriv 2 ψ = deriv (deriv ψ) := by
          ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]
        rw [heq]; exact hψs.deriv.deriv,
      subset_univ _⟩
    let ψ₁ : 𝓓(Ω, ℝ) := ⟨deriv ψ, (contDiff_infty_iff_deriv.mp hψd).2, hψs.deriv, subset_univ _⟩
    let ψ₀ : 𝓓(Ω, ℝ) := ⟨ψ, hψd, hψs, subset_univ _⟩
    have hiP : Integrable (fun ξ ↦ P (φ ξ) * iteratedDeriv 2 ψ ξ) := by
      have h := ψ₂.integrable_smul (hprof.locallyIntegrableOn_comp isOpen_univ hR.1.continuousOn)
      simpa only [ψ₂, TestFunction.coe_mk, Function.comp_apply, smul_eq_mul, mul_comm] using h
    have hiφ : Integrable (fun ξ ↦ φ ξ * deriv ψ ξ) := by
      have h := ψ₁.integrable_smul (hprof.locallyIntegrableOn isOpen_univ)
      simpa only [ψ₁, TestFunction.coe_mk, smul_eq_mul, mul_comm] using h
    have hig : Integrable (fun ξ ↦ g (φ ξ) * ψ ξ) := by
      have h := ψ₀.integrable_smul (hprof.locallyIntegrableOn_comp isOpen_univ hR.2.1)
      simpa only [ψ₀, TestFunction.coe_mk, Function.comp_apply, smul_eq_mul, mul_comm] using h
    have hi_cφ : Integrable (fun ξ ↦ c * (φ ξ * deriv ψ ξ)) := hiφ.const_mul c
    have hrew : (fun ξ ↦ P (φ ξ) * iteratedDeriv 2 ψ ξ - c * φ ξ * deriv ψ ξ + g (φ ξ) * ψ ξ) =
        fun ξ ↦ (P (φ ξ) * iteratedDeriv 2 ψ ξ - c * (φ ξ * deriv ψ ξ)) + g (φ ξ) * ψ ξ := by
      ext ξ; ring
    have heq_mul : ∫ ξ, c * (φ ξ * deriv ψ ξ) = c * ∫ ξ, φ ξ * deriv ψ ξ := integral_const_mul c _
    have hadd : ∫ ξ, (P (φ ξ) * iteratedDeriv 2 ψ ξ - c * (φ ξ * deriv ψ ξ) + g (φ ξ) * ψ ξ) =
        (∫ ξ, (P (φ ξ) * iteratedDeriv 2 ψ ξ - c * (φ ξ * deriv ψ ξ))) +
          ∫ ξ, g (φ ξ) * ψ ξ :=
      integral_add (hiP.sub hi_cφ) hig
    have hsub := integral_sub hiP hi_cφ
    rw [hrew] at hfor
    linarith [hfor, hadd, hsub, heq_mul]
  have hdiscont : ¬ Continuous φ := by
    intro hcont
    have hjp := jumpPoints_gluedShockProfile hR hord hP hG hφl hφr c ξ_s
    have hemp := (hprof.jumpPoints_eq_empty_iff_continuousOn isOpen_univ).mpr hcont.continuousOn
    rw [hjp] at hemp
    exact (singleton_ne_empty ξ_s) hemp
  exact ⟨⟨⟨htw, Or.inr hanti, hbot, htop⟩, hdiscont⟩, hjump⟩

/-- Lemma 5.2: if `φ = gluedShockProfile P g α β φ_l φ_r c ξ_s` satisfies
the Rankine–Hugoniot conditions `\eqref{e:hypo}`, namely $P(\varphi_r) - P(\varphi_\ell) = 0$ and
$c = -((P \circ \varphi)'(\xi_s^-) - (P \circ \varphi)'(\xi_s^+))/(\varphi_r - \varphi_\ell)$,
then $\varphi$ is the unique (up to horizontal shift) profile with speed $c$ of a shock wavefront
with a single jump from $\varphi_r$ to $\varphi_\ell$ at $\xi_s$. -/
theorem lemma_converse (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) {φ_l φ_r : ℝ}
    (hφl : φ_l ∈ Icc 0 α) (hφr : φ_r ∈ Icc β 1) (c ξ_s : ℝ)
    (hPeq : P φ_l = P φ_r)
    (hc : c = -(leftLim (deriv (P ∘ gluedShockProfile P g α β φ_l φ_r c ξ_s)) ξ_s -
        rightLim (deriv (P ∘ gluedShockProfile P g α β φ_l φ_r c ξ_s)) ξ_s) / (φ_r - φ_l)) :
    let φ := gluedShockProfile P g α β φ_l φ_r c ξ_s
    IsShockWavefront10 P g c φ ∧ HasSingleJumpFromTo φ φ_r φ_l ∧
      (∀ ψ : ℝ → ℝ, IsShockWavefront10 P g c ψ →
        HasSingleJumpFromTo ψ φ_r φ_l → ShiftEquiv φ ψ) := by
  have hrl_pos : 0 < φ_r - φ_l :=
    sub_pos.mpr (hφl.2.trans_lt (hord.2.1.trans hord.2.2.1) |>.trans_le hφr.1)
  have hL := leftLim_deriv_potential_comp_gluedShockProfile hR hord hP hG hφr φ_l c ξ_s
  have hR_lim := rightLim_deriv_potential_comp_gluedShockProfile hR hord hP hG hφl φ_r c ξ_s
  rw [hL, hR_lim] at hc
  have hRH : rightFluxSol P g β c φ_r - leftFluxSol P g α c φ_l + c * (φ_r - φ_l) = 0 := by
    have hmul := (eq_div_iff hrl_pos.ne').mp hc
    linarith
  obtain ⟨hwf, hjump⟩ :=
    isShockWavefront10_gluedShockProfile hR hord hP hG hφl hφr hPeq c ξ_s hRH
  exact ⟨hwf, hjump, fun ψ hwf' hjump' ↦
    shiftEquiv_gluedShockProfile_of_isShockWavefront10 hR hord hP hG hφl hφr ξ_s hwf' hjump'⟩

/-- Classification of any non-piecewise-constant shock wavefront connecting $1$ to $0$: if
$\varphi$ is a shock wavefront with $\varphi' \not\equiv 0$ a.e., then $P(0) < P(1)$, its jump
limits are $(\varphi_\ell, \eta(\varphi_\ell))$ for a unique $\varphi_\ell \in \mathcal{I}$, its
speed is $c^*(\varphi_\ell)$, and $\varphi$ is shift-equivalent to `gluedShockProfile`. -/
theorem classification_of_isShockWavefront10_not_ae_zero (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    {c : ℝ} {φ : ℝ → ℝ} (hwf : IsShockWavefront10 P g c φ)
    (hne_ae : ¬ ∀ᵐ ξ : ℝ, deriv φ ξ = 0) :
    P 0 < P 1 ∧ ∃ φ_l ∈ admissibleInterval P α β,
      c = shockSpeed P g α β φ_l ∧
      HasSingleJumpFromTo φ (admissibleMap P β φ_l) φ_l ∧
      ShiftEquiv
        (gluedShockProfile P g α β φ_l (admissibleMap P β φ_l) (shockSpeed P g α β φ_l) 0) φ := by
  obtain ⟨hP01, φ_l, φ_r, hjump, hadm, _⟩ := prop_necess hR hord hP hG hwf hne_ae
  have hαβ : α < β := hord.2.1.trans hord.2.2.1
  obtain ⟨hφl_mem, rfl⟩ := (isAdmissibleShockPair_iff_admissibleMap hR.1 hord.1 hαβ hP).mp hadm
  obtain ⟨ξ_s, hjp_eq, hl_eq, hr_eq⟩ := hjump
  have hξ_s : ξ_s ∈ jumpPoints univ φ := by rw [hjp_eq]; exact mem_singleton ξ_s
  have hjp := (mem_jumpPoints_iff.mp hξ_s).2
  have hten_r : Tendsto φ (𝓝[<] ξ_s) (𝓝 (admissibleMap P β φ_l)) :=
    hl_eq ▸ tendsto_leftLim_of_isJumpPoint hjp
  have hten_l : Tendsto φ (𝓝[>] ξ_s) (𝓝 φ_l) :=
    hr_eq ▸ tendsto_rightLim_of_isJumpPoint hjp
  have hanti : Antitone φ := hwf.1.antitone
  have hφr_Icc : admissibleMap P β φ_l ∈ Icc β 1 := admissibleMap_mem_Icc hφl_mem
  have hL_lim : leftLim (deriv (P ∘ φ)) ξ_s = rightFluxSol P g β c (admissibleMap P β φ_l) := by
    by_cases hr1 : admissibleMap P β φ_l = 1
    · rw [hr1, rightFluxSol_one]
      refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with x (hx : x < ξ_s)
      have h1 : ∀ y < ξ_s, φ y = 1 := eq_one_on_Iio_of_antitone_leftLim hanti
        (fun z ↦ (hwf.1.1.2.1.1 z (mem_univ z)).2) (hr1 ▸ hten_r)
      have hev : (P ∘ φ) =ᶠ[𝓝 x] fun _ ↦ P 1 := by
        filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
        change P (φ y) = P 1; rw [h1 y hy]
      rw [hev.deriv_eq, deriv_const]
    · have hsub_cl : Iio ξ_s ⊆ contLocus univ φ := fun x hx ↦
        ⟨mem_univ x, fun h ↦ by rw [hjp_eq, mem_singleton_iff] at h; exact hx.ne h⟩
      have htw_l : IsRegularTravelingWave P g (Iio ξ_s) c φ :=
        ⟨hwf.1.1.mono (isOpenInterval_Iio ξ_s) (subset_univ _),
          hwf.1.1.2.1.continuousOn_contLocus.mono hsub_cl⟩
      have hr_lt1 : admissibleMap P β φ_l < 1 := lt_of_le_of_ne hφr_Icc.2 hr1
      have hnc_l : ∃ x₁ ∈ Iio ξ_s, ∃ x₂ ∈ Iio ξ_s, φ x₁ ≠ φ x₂ := by
        have hmid_lt : (admissibleMap P β φ_l + 1) / 2 < 1 := by linarith
        have hlt_mid : admissibleMap P β φ_l < (admissibleMap P β φ_l + 1) / 2 := by linarith
        obtain ⟨x₁, hx₁⟩ :=
          ((hwf.1.2.2.1.eventually (Ioi_mem_nhds hmid_lt)).and (eventually_lt_atBot ξ_s)).exists
        obtain ⟨x₂, hx₂⟩ :=
          ((hten_r.eventually (Iio_mem_nhds hlt_mid)).and (Ioo_mem_nhdsLT hx₁.2)).exists
        exact ⟨x₁, hx₁.2, x₂, hx₂.2.2, (hx₂.1.trans hx₁.1).ne'⟩
      have hsw_l : IsRegularSemiWavefrontFrom1To P g ξ_s (admissibleMap P β φ_l) c φ :=
        ⟨⟨htw_l, Or.inr (fun _ _ _ _ hxy ↦ hanti hxy), hnc_l, hwf.1.2.2.1⟩, hten_r⟩
      exact leftLim_eq_of_tendsto
        (hsw_l.extendedFluxProfile_eqOn_rightFluxSol hR hord hP hG ⟨hφr_Icc.1, hr_lt1⟩).2
  have hR_lim : rightLim (deriv (P ∘ φ)) ξ_s = leftFluxSol P g α c φ_l := by
    by_cases hl0 : φ_l = 0
    · rw [hl0, leftFluxSol_zero]
      refine rightLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with x (hx : ξ_s < x)
      have h0 : ∀ y > ξ_s, φ y = 0 := eq_zero_on_Ioi_of_antitone_rightLim hanti
        (fun z ↦ (hwf.1.1.2.1.1 z (mem_univ z)).1) (hl0 ▸ hten_l)
      have hev : (P ∘ φ) =ᶠ[𝓝 x] fun _ ↦ P 0 := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
        change P (φ y) = P 0; rw [h0 y hy]
      rw [hev.deriv_eq, deriv_const]
    · have hsub_cl : Ioi ξ_s ⊆ contLocus univ φ := fun x hx ↦
        ⟨mem_univ x, fun h ↦ by rw [hjp_eq, mem_singleton_iff] at h; exact hx.ne' h⟩
      have htw_r : IsRegularTravelingWave P g (Ioi ξ_s) c φ :=
        ⟨hwf.1.1.mono (isOpenInterval_Ioi ξ_s) (subset_univ _),
          hwf.1.1.2.1.continuousOn_contLocus.mono hsub_cl⟩
      have hl_pos : 0 < φ_l := lt_of_le_of_ne' hφl_mem.1.1 hl0
      have hnc_r : ∃ x₁ ∈ Ioi ξ_s, ∃ x₂ ∈ Ioi ξ_s, φ x₁ ≠ φ x₂ := by
        obtain ⟨x₁, hx₁⟩ :=
          ((hwf.1.2.2.2.eventually (Iio_mem_nhds (half_pos hl_pos))).and
            (eventually_gt_atTop ξ_s)).exists
        obtain ⟨x₂, hx₂⟩ :=
          ((hten_l.eventually (Ioi_mem_nhds (half_lt_self hl_pos))).and
            (Ioo_mem_nhdsGT hx₁.2)).exists
        exact ⟨x₁, hx₁.2, x₂, hx₂.2.1, (hx₁.1.trans hx₂.1).ne⟩
      have hsw_r : IsRegularSemiWavefrontTo0From P g ξ_s φ_l c φ :=
        ⟨⟨htw_r, Or.inr (fun _ _ _ _ hxy ↦ hanti hxy), hnc_r, hwf.1.2.2.2⟩, hten_l⟩
      exact rightLim_eq_of_tendsto
        (hsw_r.extendedFluxProfile_eqOn_leftFluxSol hR hord hP hG ⟨hl_pos, hφl_mem.1.2⟩).2
  have hbal := hwf.1.1.leftLim_flux_add_convection_eq_rightLim hR.1 hR.2.1 hξ_s
  rw [hl_eq, hr_eq, hL_lim, hR_lim] at hbal
  have hF0 : shockMismatch P g α β c φ_l = 0 := by rw [shockMismatch_apply]; linarith
  have hc_eq := (shockMismatch_eq_zero_iff hR hord hP hG hφl_mem).mp hF0
  refine ⟨hP01, φ_l, hφl_mem, hc_eq, ⟨ξ_s, hjp_eq, hl_eq, hr_eq⟩, ?_⟩
  subst hc_eq
  exact shiftEquiv_gluedShockProfile_of_isShockWavefront10 hR hord hP hG hφl_mem.1 hφr_Icc 0 hwf
    ⟨ξ_s, hjp_eq, hl_eq, hr_eq⟩

end LemmaConverseAndCharacterization

section MainTheoremAndRemarks

variable {P g : ℝ → ℝ} {α γ β : ℝ}

/-- Proposition 5.2: when $P(1) > P(0)$, the admissible pairs
$(\varphi_\ell, \varphi_r)$ form the graph of $\eta = \mathrm{admissibleMap}\,P\,\beta$ on a
closed, nonempty interval $\mathcal{I} \subset [0, \alpha]$, where $\eta \in C^0(\mathcal{I}) \cap
C^1(\mathrm{int}(\mathcal{I}))$ satisfies $\dot{\eta} > 0$ on $\mathrm{int}(\mathcal{I})$. -/
theorem prop_necess2 (hP_reg : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α) (hαβ : α < β)
    (hβ : β < 1) (hP : IsConditionP P α β) (hP01 : P 0 < P 1) :
    (∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ α ∧ admissibleInterval P α β = Icc a b) ∧
      (∀ φ_l φ_r : ℝ, IsAdmissibleShockPair P α β φ_l φ_r ↔
        φ_l ∈ admissibleInterval P α β ∧ φ_r = admissibleMap P β φ_l) ∧
      ContinuousOn (admissibleMap P β) (admissibleInterval P α β) ∧
      ContDiffOn ℝ 1 (admissibleMap P β) (interior (admissibleInterval P α β)) ∧
      StrictMonoOn (admissibleMap P β) (admissibleInterval P α β) ∧
      (∀ φ_l ∈ interior (admissibleInterval P α β), 0 < deriv (admissibleMap P β) φ_l) :=
  ⟨exists_Icc_eq_admissibleInterval hP_reg hα hαβ hβ hP hP01,
    fun _ _ ↦ isAdmissibleShockPair_iff_admissibleMap hP_reg hα hαβ hP,
    continuousOn_admissibleMap hP_reg hα hαβ hβ hP,
    contDiffOn_admissibleMap_interior hP_reg hα hαβ hβ hP,
    strictMonoOn_admissibleMap hP_reg hα hαβ hβ hP,
    fun _ hφ ↦ deriv_admissibleMap_pos hP_reg hα hαβ hβ hP hφ⟩

/-- Remark 5.2: boundary-membership characterizations of $\mathcal{I}$
and $\eta(\mathcal{I})$ when $P(1) > P(0)$, including $\mathcal{I} = [0, \alpha]$ iff $P(\beta) \le
P(0) < P(1) \ge P(\alpha)$ and $\eta(\mathcal{I}) = [\beta, 1]$ iff $P(0) \le P(\beta)$ and
$P(1) \le P(\alpha)$. -/
theorem remark_struttura_I (hP_reg : ContDiffOn ℝ 2 P (Icc 0 1)) (hα : 0 < α) (hαβ : α < β)
    (hβ : β < 1) (hP : IsConditionP P α β) (hP01 : P 0 < P 1) :
    (0 ∈ admissibleInterval P α β ↔ P β ≤ P 0) ∧
      (α ∈ admissibleInterval P α β ↔ P α ≤ P 1) ∧
      (admissibleInterval P α β = Icc 0 α ↔ P β ≤ P 0 ∧ P α ≤ P 1) ∧
      (β ∈ admissibleRightInterval P α β ↔ P 0 ≤ P β) ∧
      (1 ∈ admissibleRightInterval P α β ↔ P 1 ≤ P α) ∧
      (admissibleRightInterval P α β = Icc β 1 ↔ P 0 ≤ P β ∧ P 1 ≤ P α) := by
  have h0 := zero_mem_admissibleInterval_iff hP_reg hα hαβ hβ hP hP01
  have hα_iff := alpha_mem_admissibleInterval_iff hP_reg hα hαβ hβ hP
  have hβ_iff := beta_mem_admissibleRightInterval_iff hP_reg hα hαβ hβ hP
  have h1 := one_mem_admissibleRightInterval_iff hP_reg hα hαβ hβ hP hP01
  have hI_iff : admissibleInterval P α β = Icc 0 α ↔ P β ≤ P 0 ∧ P α ≤ P 1 := by
    refine ⟨fun heq ↦ ?_, fun ⟨hPβ0, hPα1⟩ ↦ ?_⟩
    · refine ⟨h0.mp ?_, hα_iff.mp ?_⟩
      · rw [heq]; exact left_mem_Icc.mpr hα.le
      · rw [heq]; exact right_mem_Icc.mpr hα.le
    · refine Subset.antisymm (fun _ h ↦ h.1) fun u hu ↦ ?_
      exact (ordConnected_admissibleInterval hP_reg hα hαβ hβ hP).out (h0.mpr hPβ0)
        (hα_iff.mpr hPα1) hu
  have hJ_iff : admissibleRightInterval P α β = Icc β 1 ↔ P 0 ≤ P β ∧ P 1 ≤ P α := by
    refine ⟨fun heq ↦ ?_, fun ⟨hP0β, hP1α⟩ ↦ ?_⟩
    · refine ⟨hβ_iff.mp ?_, h1.mp ?_⟩
      · rw [heq]; exact left_mem_Icc.mpr hβ.le
      · rw [heq]; exact right_mem_Icc.mpr hβ.le
    · refine Subset.antisymm (fun _ h ↦ h.1) fun v hv ↦ ?_
      have hsub : admissibleRightInterval P α β =
          admissibleMap P β '' admissibleInterval P α β :=
        (image_admissibleMap hP_reg hα hαβ hP).symm
      rw [hsub]
      obtain ⟨b₀, hb₀_mem, hb₀_eq⟩ := (hβ_iff.mpr hP0β).2
      obtain ⟨b₁, hb₁_mem, hb₁_eq⟩ := (h1.mpr hP1α).2
      have hb₀_adm : b₀ ∈ admissibleInterval P α β := ⟨hb₀_mem, β, left_mem_Icc.mpr hβ.le, hb₀_eq⟩
      have hb₁_adm : b₁ ∈ admissibleInterval P α β := ⟨hb₁_mem, 1, right_mem_Icc.mpr hβ.le, hb₁_eq⟩
      have hmap₀ : admissibleMap P β b₀ = β :=
        ((isAdmissibleShockPair_iff_admissibleMap hP_reg hα hαβ hP).mp
          ⟨hb₀_mem, left_mem_Icc.mpr hβ.le, hb₀_eq⟩).2.symm
      have hmap₁ : admissibleMap P β b₁ = 1 :=
        ((isAdmissibleShockPair_iff_admissibleMap hP_reg hα hαβ hP).mp
          ⟨hb₁_mem, right_mem_Icc.mpr hβ.le, hb₁_eq⟩).2.symm
      have hb₀₁ : b₀ ≤ b₁ :=
        ((strictMonoOn_admissibleMap hP_reg hα hαβ hβ hP).le_iff_le hb₀_adm hb₁_adm).mp
          (by rw [hmap₀, hmap₁]; exact hβ.le)
      have hcont := (continuousOn_admissibleMap hP_reg hα hαβ hβ hP).mono
        (fun x hx ↦ (ordConnected_admissibleInterval hP_reg hα hαβ hβ hP).out hb₀_adm hb₁_adm hx)
      obtain ⟨u, hu, hu_eq⟩ :=
        intermediate_value_Icc hb₀₁ hcont ⟨hmap₀.symm ▸ hv.1, hmap₁.symm ▸ hv.2⟩
      exact ⟨u, (ordConnected_admissibleInterval hP_reg hα hαβ hβ hP).out hb₀_adm hb₁_adm hu,
        hu_eq⟩
  exact ⟨h0, hα_iff, hI_iff, hβ_iff, h1, hJ_iff⟩

/-- Theorem 1.1, part (1): when $P(1) > P(0)$, there exists a closed nonempty
interval $\mathcal{I} \subset [0, \alpha]$ such that for every $\varphi_\ell \in \mathcal{I}$,
there are unique $\varphi_r \in [\beta, 1]$ (with $P(\varphi_r) = P(\varphi_\ell)$) and $c^* \in
\mathbb{R}$ admitting a unique-up-to-shift shock wavefront connecting $1$ to $0$ with single jump
from $\varphi_r$ to $\varphi_\ell$; moreover $c^*$ is continuous and strictly decreasing on
$\mathcal{I}$, and no other shock wavefronts connecting $1$ to $0$ exist. -/
theorem theorem_main_part1 (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) (hP01 : P 0 < P 1) :
    IsClosed (admissibleInterval P α β) ∧
      (admissibleInterval P α β).Nonempty ∧
      admissibleInterval P α β ⊆ Icc 0 α ∧
      (∀ φ_l ∈ admissibleInterval P α β,
        (∃! p : ℝ × ℝ, p.1 ∈ Icc β 1 ∧ ∃ φ : ℝ → ℝ,
          IsShockWavefront10 P g p.2 φ ∧ HasSingleJumpFromTo φ p.1 φ_l) ∧
        IsShockWavefront10 P g (shockSpeed P g α β φ_l)
          (gluedShockProfile P g α β φ_l (admissibleMap P β φ_l)
            (shockSpeed P g α β φ_l) 0) ∧
        HasSingleJumpFromTo
          (gluedShockProfile P g α β φ_l (admissibleMap P β φ_l) (shockSpeed P g α β φ_l) 0)
          (admissibleMap P β φ_l) φ_l ∧
        P (admissibleMap P β φ_l) = P φ_l ∧
        (∀ ψ : ℝ → ℝ, IsShockWavefront10 P g (shockSpeed P g α β φ_l) ψ →
          HasSingleJumpFromTo ψ (admissibleMap P β φ_l) φ_l →
          ShiftEquiv
            (gluedShockProfile P g α β φ_l (admissibleMap P β φ_l)
              (shockSpeed P g α β φ_l) 0) ψ)) ∧
      ContinuousOn (shockSpeed P g α β) (admissibleInterval P α β) ∧
      StrictAntiOn (shockSpeed P g α β) (admissibleInterval P α β) ∧
      (∀ (c : ℝ) (φ : ℝ → ℝ), IsShockWavefront10 P g c φ →
        ∃ φ_l ∈ admissibleInterval P α β, c = shockSpeed P g α β φ_l ∧
          HasSingleJumpFromTo φ (admissibleMap P β φ_l) φ_l ∧
          ShiftEquiv
            (gluedShockProfile P g α β φ_l (admissibleMap P β φ_l)
              (shockSpeed P g α β φ_l) 0) φ) := by
  have hαβ : α < β := hord.2.1.trans hord.2.2.1
  have hcl := isClosed_admissibleInterval hR.1 hord.1 hαβ hord.2.2.2 hP
  have hne := admissibleInterval_nonempty hR.1 hord.1 hαβ hord.2.2.2 hP hP01
  have hnot_ae : ∀ {c : ℝ} {φ : ℝ → ℝ}, IsShockWavefront10 P g c φ →
      ¬ ∀ᵐ ξ : ℝ, deriv φ ξ = 0 := by
    intro c φ hwf hae
    rcases (remark_2jumps hR hord hG).mp ⟨hwf, hae⟩ with ⟨_, ⟨h01, _⟩ | ⟨h0γ, hγ1, _⟩⟩
    · exact hP01.ne h01
    · exact hP01.ne (h0γ.trans hγ1)
  have hclass : ∀ (c : ℝ) (φ : ℝ → ℝ), IsShockWavefront10 P g c φ →
      ∃ φ_l ∈ admissibleInterval P α β, c = shockSpeed P g α β φ_l ∧
        HasSingleJumpFromTo φ (admissibleMap P β φ_l) φ_l ∧
        ShiftEquiv
          (gluedShockProfile P g α β φ_l (admissibleMap P β φ_l)
            (shockSpeed P g α β φ_l) 0) φ :=
    fun c φ hwf ↦ (classification_of_isShockWavefront10_not_ae_zero hR hord hP hG hwf
      (hnot_ae hwf)).2
  refine ⟨hcl, hne, fun _ h ↦ h.1, fun φ_l hφl ↦ ?_,
    continuousOn_shockSpeed hR hord hP hG, strictAntiOn_shockSpeed hR hord hP hG, hclass⟩
  have hPeq := potential_admissibleMap hφl
  have hRH : rightFluxSol P g β (shockSpeed P g α β φ_l) (admissibleMap P β φ_l) -
      leftFluxSol P g α (shockSpeed P g α β φ_l) φ_l +
      shockSpeed P g α β φ_l * (admissibleMap P β φ_l - φ_l) = 0 := by
    simpa [shockMismatch_apply] using shockMismatch_shockSpeed hR hord hP hG hφl
  obtain ⟨hwf_g, hjump_g⟩ := isShockWavefront10_gluedShockProfile hR hord hP hG hφl.1
    (admissibleMap_mem_Icc hφl) hPeq.symm (shockSpeed P g α β φ_l) 0 hRH
  refine ⟨⟨(admissibleMap P β φ_l, shockSpeed P g α β φ_l),
      ⟨admissibleMap_mem_Icc hφl, _, hwf_g, hjump_g⟩, ?_⟩,
    hwf_g, hjump_g, hPeq, fun ψ hwf' hjump' ↦
      shiftEquiv_gluedShockProfile_of_isShockWavefront10 hR hord hP hG hφl.1
        (admissibleMap_mem_Icc hφl) 0 hwf' hjump'⟩
  rintro ⟨φ_r', c'⟩ ⟨_, φ', hwf', hjump'⟩
  obtain ⟨φ_l', hφl', rfl, hjump'', _⟩ := hclass c' φ' hwf'
  obtain ⟨ξ₁, hjp₁, hl₁, hr₁⟩ := hjump'
  obtain ⟨ξ₂, hjp₂, hl₂, hr₂⟩ := hjump''
  have hξeq : ξ₁ = ξ₂ := by
    have hmem : ξ₁ ∈ ({ξ₂} : Set ℝ) := by rw [← hjp₂, hjp₁]; exact mem_singleton ξ₁
    exact mem_singleton_iff.mp hmem
  subst hξeq
  have hl_eq : φ_l = φ_l' := hr₁.symm.trans hr₂
  subst hl_eq
  have hr_eq : φ_r' = admissibleMap P β φ_l := hl₁.symm.trans hl₂
  subst hr_eq
  rfl

/-- Theorem 1.1, part (2): when $P(1) = P(0)$, the equation admits the
1-jump piecewise-constant shock wavefront $(1, 0)$ with speed $c = 0$, also admits the 2-jump
$(1, \gamma, 0)$ shock wavefront with speed $c = 0$ if $P(\gamma) = P(0)$, and admits no other
shock wavefronts connecting $1$ to $0$. -/
theorem theorem_main_part2 (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) (hP10 : P 1 = P 0) :
    (∀ ξ₀ : ℝ, IsShockWavefront10 P g 0 (oneJumpStepProfile ξ₀) ∧
        HasSingleJumpFromTo (oneJumpStepProfile ξ₀) 1 0) ∧
      (P γ = P 0 → ∀ ξ₁ ξ₂ : ℝ, ξ₁ < ξ₂ →
        IsShockWavefront10 P g 0 (twoJumpStepProfile γ ξ₁ ξ₂) ∧
          jumpPoints univ (twoJumpStepProfile γ ξ₁ ξ₂) = {ξ₁, ξ₂}) ∧
      (∀ (c : ℝ) (φ : ℝ → ℝ), IsShockWavefront10 P g c φ →
        c = 0 ∧
          ((∃ ξ₀ : ℝ, ∀ ξ : ℝ, φ ξ = oneJumpStepProfile ξ₀ ξ) ∨
           (P γ = P 0 ∧ ∃ ξ₁ ξ₂ : ℝ, ξ₁ < ξ₂ ∧
              ∀ ξ : ℝ, φ ξ = twoJumpStepProfile γ ξ₁ ξ₂ ξ))) := by
  have h1 : ∀ ξ₀ : ℝ, IsShockWavefront10 P g 0 (oneJumpStepProfile ξ₀) := fun ξ₀ ↦
    ((remark_2jumps hR hord hG).mpr ⟨rfl, Or.inl ⟨hP10.symm, ξ₀, fun _ ↦ rfl⟩⟩).1
  have h2 : P γ = P 0 → ∀ ξ₁ ξ₂ : ℝ, ξ₁ < ξ₂ →
      IsShockWavefront10 P g 0 (twoJumpStepProfile γ ξ₁ ξ₂) := fun hPγ0 ξ₁ ξ₂ h12 ↦
    ((remark_2jumps hR hord hG).mpr
      ⟨rfl, Or.inr ⟨hPγ0.symm, hPγ0.trans hP10.symm, ξ₁, ξ₂, h12, fun _ ↦ rfl⟩⟩).1
  refine ⟨fun ξ₀ ↦ ⟨h1 ξ₀, hasSingleJumpFromTo_oneJumpStepProfile ξ₀⟩,
    fun hPγ0 ξ₁ ξ₂ h12 ↦ ⟨h2 hPγ0 ξ₁ ξ₂ h12,
      jumpPoints_twoJumpStepProfile (hord.1.trans hord.2.1) (hord.2.2.1.trans hord.2.2.2) h12⟩,
    fun c φ hwf ↦ ?_⟩
  have hae : ∀ᵐ ξ : ℝ, deriv φ ξ = 0 := by
    by_contra hne
    exact hP10.not_gt (prop_necess hR hord hP hG hwf hne).1
  rcases (remark_2jumps hR hord hG).mp ⟨hwf, hae⟩ with ⟨rfl, ⟨_, hex⟩ | ⟨h0γ, _, hex⟩⟩
  · exact ⟨rfl, Or.inl hex⟩
  · exact ⟨rfl, Or.inr ⟨h0γ.symm, hex⟩⟩

/-- Theorem 1.1, part (3): when $P(1) < P(0)$, equation \eqref{e:E} has no
shock wavefronts connecting $1$ to $0$. -/
theorem theorem_main_part3 (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) (hP10 : P 1 < P 0) (c : ℝ) (φ : ℝ → ℝ) :
    ¬ IsShockWavefront10 P g c φ := by
  intro hwf
  have hae : ∀ᵐ ξ : ℝ, deriv φ ξ = 0 := by
    by_contra hne
    exact hP10.not_gt (prop_necess hR hord hP hG hwf hne).1
  rcases (remark_2jumps hR hord hG).mp ⟨hwf, hae⟩ with ⟨_, ⟨h01, _⟩ | ⟨h0γ, hγ1, _⟩⟩
  · exact hP10.ne' h01
  · exact hP10.ne' (h0γ.trans hγ1)

/-- Theorem 1.1: full three-case dichotomy across $P(1) > P(0)$,
$P(1) = P(0)$, and $P(1) < P(0)$ under `(R)`, `(P)`, and `(g)`. -/
theorem theorem_main (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) :
    (P 0 < P 1 →
      IsClosed (admissibleInterval P α β) ∧
      (admissibleInterval P α β).Nonempty ∧
      admissibleInterval P α β ⊆ Icc 0 α ∧
      (∀ φ_l ∈ admissibleInterval P α β,
        (∃! p : ℝ × ℝ, p.1 ∈ Icc β 1 ∧ ∃ φ : ℝ → ℝ,
          IsShockWavefront10 P g p.2 φ ∧ HasSingleJumpFromTo φ p.1 φ_l) ∧
        IsShockWavefront10 P g (shockSpeed P g α β φ_l)
          (gluedShockProfile P g α β φ_l (admissibleMap P β φ_l)
            (shockSpeed P g α β φ_l) 0) ∧
        HasSingleJumpFromTo
          (gluedShockProfile P g α β φ_l (admissibleMap P β φ_l) (shockSpeed P g α β φ_l) 0)
          (admissibleMap P β φ_l) φ_l ∧
        P (admissibleMap P β φ_l) = P φ_l ∧
        (∀ ψ : ℝ → ℝ, IsShockWavefront10 P g (shockSpeed P g α β φ_l) ψ →
          HasSingleJumpFromTo ψ (admissibleMap P β φ_l) φ_l →
          ShiftEquiv
            (gluedShockProfile P g α β φ_l (admissibleMap P β φ_l)
              (shockSpeed P g α β φ_l) 0) ψ)) ∧
      ContinuousOn (shockSpeed P g α β) (admissibleInterval P α β) ∧
      StrictAntiOn (shockSpeed P g α β) (admissibleInterval P α β) ∧
      (∀ (c : ℝ) (φ : ℝ → ℝ), IsShockWavefront10 P g c φ →
        ∃ φ_l ∈ admissibleInterval P α β, c = shockSpeed P g α β φ_l ∧
          HasSingleJumpFromTo φ (admissibleMap P β φ_l) φ_l ∧
          ShiftEquiv
            (gluedShockProfile P g α β φ_l (admissibleMap P β φ_l)
              (shockSpeed P g α β φ_l) 0) φ)) ∧
    (P 1 = P 0 →
      (∀ ξ₀ : ℝ, IsShockWavefront10 P g 0 (oneJumpStepProfile ξ₀) ∧
          HasSingleJumpFromTo (oneJumpStepProfile ξ₀) 1 0) ∧
      (P γ = P 0 → ∀ ξ₁ ξ₂ : ℝ, ξ₁ < ξ₂ →
        IsShockWavefront10 P g 0 (twoJumpStepProfile γ ξ₁ ξ₂) ∧
          jumpPoints univ (twoJumpStepProfile γ ξ₁ ξ₂) = {ξ₁, ξ₂}) ∧
      (∀ (c : ℝ) (φ : ℝ → ℝ), IsShockWavefront10 P g c φ →
        c = 0 ∧
          ((∃ ξ₀ : ℝ, ∀ ξ : ℝ, φ ξ = oneJumpStepProfile ξ₀ ξ) ∨
           (P γ = P 0 ∧ ∃ ξ₁ ξ₂ : ℝ, ξ₁ < ξ₂ ∧
              ∀ ξ : ℝ, φ ξ = twoJumpStepProfile γ ξ₁ ξ₂ ξ)))) ∧
    (P 1 < P 0 → ∀ (c : ℝ) (φ : ℝ → ℝ), ¬ IsShockWavefront10 P g c φ) :=
  ⟨theorem_main_part1 hR hord hP hG,
    theorem_main_part2 hR hord hP hG,
    theorem_main_part3 hR hord hP hG⟩

/-- Introduction remark (`\label{f:hatcheck-rem}`, left): when $P(\beta) \le P(0) < P(1)$, equation
\eqref{e:E} admits a shock wavefront with $\varphi(\xi) = 0$ for all $\xi > \xi_s$. -/
theorem exists_shockWavefront_zero_tail (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    (hPβ0 : P β ≤ P 0) (hP01 : P 0 < P 1) (ξ_s : ℝ) :
    ∃ c : ℝ, ∃ φ : ℝ → ℝ,
      IsShockWavefront10 P g c φ ∧ HasSingleJumpFromTo φ (admissibleMap P β 0) 0 ∧
        ∀ ξ > ξ_s, φ ξ = 0 := by
  have hαβ : α < β := hord.2.1.trans hord.2.2.1
  have h0_mem := (zero_mem_admissibleInterval_iff hR.1 hord.1 hαβ hord.2.2.2 hP hP01).mpr hPβ0
  have ht1 := (theorem_main_part1 hR hord hP hG hP01).2.2.2.1 0 h0_mem
  let c := shockSpeed P g α β 0
  let φ := gluedShockProfile P g α β 0 (admissibleMap P β 0) c ξ_s
  have hPeq := potential_admissibleMap h0_mem
  have hRH : rightFluxSol P g β c (admissibleMap P β 0) - leftFluxSol P g α c 0 +
      c * (admissibleMap P β 0 - 0) = 0 := by
    simpa [shockMismatch_apply, c] using shockMismatch_shockSpeed hR hord hP hG h0_mem
  obtain ⟨hwf, hjump⟩ := isShockWavefront10_gluedShockProfile hR hord hP hG h0_mem.1
    (admissibleMap_mem_Icc h0_mem) hPeq.symm c ξ_s hRH
  exact ⟨c, φ, hwf, hjump, fun ξ hξ ↦ by
    dsimp only [φ]
    rw [gluedShockProfile_of_gt _ _ _ _ _ _ _ _ hξ, ite_eq_left rfl]⟩

/-- Introduction remark (`\label{f:hatcheck-rem}`, right): when $P(0) < P(1) \le P(\alpha)$,
equation \eqref{e:E} admits a shock wavefront with $\varphi(\xi) = 1$ for all $\xi \le \xi_s$. -/
theorem exists_shockWavefront_one_head (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    (hP01 : P 0 < P 1) (hP1α : P 1 ≤ P α) (ξ_s : ℝ) :
    ∃ φ_l ∈ admissibleInterval P α β, ∃ c : ℝ, ∃ φ : ℝ → ℝ,
      IsShockWavefront10 P g c φ ∧ HasSingleJumpFromTo φ 1 φ_l ∧ ∀ ξ ≤ ξ_s, φ ξ = 1 := by
  have hαβ : α < β := hord.2.1.trans hord.2.2.1
  have h1_mem := (one_mem_admissibleRightInterval_iff hR.1 hord.1 hαβ hord.2.2.2 hP hP01).mpr hP1α
  let φ_l := admissibleInvMap P α 1
  have hφl : φ_l ∈ admissibleInterval P α β := admissibleInvMap_mem h1_mem
  have hη1 : admissibleMap P β φ_l = 1 := admissibleMap_admissibleInvMap hR.1 hord.1 hαβ hP h1_mem
  let c := shockSpeed P g α β φ_l
  let φ := gluedShockProfile P g α β φ_l 1 c ξ_s
  have hPeq : P φ_l = P 1 := potential_admissibleInvMap h1_mem
  have hRH : rightFluxSol P g β c 1 - leftFluxSol P g α c φ_l + c * (1 - φ_l) = 0 := by
    have hsm := shockMismatch_shockSpeed hR hord hP hG hφl
    rw [shockMismatch_apply, hη1] at hsm
    exact hsm
  obtain ⟨hwf, hjump⟩ := isShockWavefront10_gluedShockProfile hR hord hP hG hφl.1
    (right_mem_Icc.mpr hord.2.2.2.le) hPeq c ξ_s hRH
  exact ⟨φ_l, hφl, c, φ, hwf, hjump, fun ξ hξ ↦ by
    dsimp only [φ]
    rw [gluedShockProfile_of_le _ _ _ _ _ _ _ _ hξ, ite_eq_left rfl]⟩

/-- Integral reformulation of Theorem 1.1(3) (Introduction, lines 472–474): if
$\int_0^1 D(u)\,du < 0$, then no shock wavefront connecting $1$ to $0$ exists. -/
theorem not_isShockWavefront10_of_integral_diffusivity_neg (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    (hint : ∫ u in (0 : ℝ)..1, diffusivity P u < 0) (c : ℝ) (φ : ℝ → ℝ) :
    ¬ IsShockWavefront10 P g c φ := by
  rw [integral_diffusivity_eq_sub hR.1 (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one), sub_neg] at hint
  exact theorem_main_part3 hR hord hP hG hint c φ

/-- Integral reformulation of Theorem 1.1(2) (Introduction, lines 473–474): if
$\int_0^1 D(u)\,du = 0$, then every shock wavefront connecting $1$ to $0$ has speed $c = 0$ and
satisfies $\varphi' = 0$ a.e. -/
theorem speed_eq_zero_and_ae_deriv_zero_of_integral_diffusivity_eq_zero (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    (hint : ∫ u in (0 : ℝ)..1, diffusivity P u = 0) {c : ℝ} {φ : ℝ → ℝ}
    (hwf : IsShockWavefront10 P g c φ) : c = 0 ∧ ∀ᵐ ξ : ℝ, deriv φ ξ = 0 := by
  rw [integral_diffusivity_eq_sub hR.1 (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one), sub_eq_zero] at hint
  have hae : ∀ᵐ ξ : ℝ, deriv φ ξ = 0 := by
    by_contra hne
    exact (prop_necess hR hord hP hG hwf hne).1.ne' hint
  exact ⟨(remark_2jumps hR hord hG).mp ⟨hwf, hae⟩ |>.1, hae⟩

/-- Minimal-speed shock wavefront criterion (Introduction, lines 450–468): when $P(0) < P(1)$, the
minimal shock speed over all shock wavefronts connecting $1$ to $0$ is attained at
$\varphi_\ell^* = \max \mathcal{I}$ (given explicitly by $\alpha$ if $P(\alpha) \le P(1)$ and
$\eta^{-1}(1)$ otherwise). -/
theorem exists_minSpeed_shockWavefront (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    (hP01 : P 0 < P 1) :
    let φ_star := minSpeedLeftState P α β
    let c_star := shockSpeed P g α β φ_star
    (φ_star = if P α ≤ P 1 then α else admissibleInvMap P α 1) ∧
      (∃ φ : ℝ → ℝ, IsShockWavefront10 P g c_star φ ∧
        HasSingleJumpFromTo φ (admissibleMap P β φ_star) φ_star) ∧
      (∀ (c : ℝ) (φ : ℝ → ℝ), IsShockWavefront10 P g c φ → c_star ≤ c) := by
  have hαβ : α < β := hord.2.1.trans hord.2.2.1
  have hmem := minSpeedLeftState_mem hR.1 hord.1 hαβ hord.2.2.2 hP hP01
  have hmain := theorem_main_part1 hR hord hP hG hP01
  have hstar := hmain.2.2.2.1 (minSpeedLeftState P α β) hmem
  refine ⟨minSpeedLeftState_eq_ite hR.1 hord.1 hαβ hord.2.2.2 hP hP01,
    ⟨_, hstar.2.1, hstar.2.2.1⟩, fun c φ hwf ↦ ?_⟩
  obtain ⟨φ_l, hφl, rfl, _, _⟩ := hmain.2.2.2.2.2.2 c φ hwf
  exact shockSpeed_minSpeedLeftState_le hR hord hP hG hP01 hφl

end MainTheoremAndRemarks

end

end Papers.arxiv_2604_19595
