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


public import Papers.arxiv_2604_19595.ExtendedFlux
public import Papers.arxiv_2604_19595.SingularFluxODE
public import Papers.arxiv_2604_19595.SpeedBounds

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Closure Continuity and Flux-ODE Identification for Semi-Wavefronts

This module formalizes in Lean with standard axioms Lemma 4.1,
Remark 4.1, Lemma 4.2, and the exact flux-ODE
identifications with `rightFluxSol` and `leftFluxSol`.

## Main declarations

- `IsRegularTravelingWave.continuousOn_extendedFluxProfile` (Lemma 4.1).
- `IsRegularTravelingWave.extendedFluxProfile_gamma_eq_zero_of_const_interval` (Remark 4.1).
- `IsRegularSemiWavefrontFrom1.extendedFluxProfile_one_eq_zero`,
  `IsRegularSemiWavefrontTo0.extendedFluxProfile_zero_eq_zero` (Lemma 4.2).
- `IsRegularSemiWavefrontFrom1To.extendedFluxProfile_eqOn_rightFluxSol`,
  `IsRegularSemiWavefrontTo0From.extendedFluxProfile_eqOn_leftFluxSol`.

## Source correspondence

- Lemma 4.1, Remark 4.1, Lemma 4.2,
  flux identifications.

## Formalization Notes

None in the statements and proofs formalized in this module.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Interval Pointwise Topology

namespace Papers.arxiv_2604_19595

noncomputable section

section FluxIdentification

variable {P g : ℝ → ℝ} {α γ β : ℝ} {I : Set ℝ} {c : ℝ} {φ : ℝ → ℝ}

private lemma exists_tendsto_nhdsLT_extendedFluxProfile
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hcondP : IsConditionP P α β) (hcondG : IsConditionG g γ)
    (hreg : IsRegularTravelingWave P g I c φ)
    (hmono : MonotoneOn φ I ∨ AntitoneOn φ I)
    {h k : ℝ} (hhk : h < k)
    (h0h : 0 ≤ h) (hk1 : k ≤ 1) (hIoo_sub : Ioo h k ⊆ φ '' I) :
    ∃ z_k : ℝ, Tendsto (extendedFluxProfile P g I c φ) (𝓝[<] k) (𝓝 z_k) := by
  let S : Finset ℝ := {0, α, γ, β, 1}
  let S' := S.filter (· < k)
  let m : ℝ := if hS : S'.Nonempty then max h (S'.max' hS) else h
  have hm_ge : h ≤ m := by
    dsimp [m]; split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hm_lt : m < k := by
    dsimp [m]; split_ifs with hS
    · exact max_lt hhk ((Finset.mem_filter.mp (Finset.max'_mem S' hS)).2)
    · exact hhk
  let σ₀ : ℝ := (m + k) / 2
  have hσ₀_gt_m : m < σ₀ := by dsimp [σ₀]; linarith
  have hσ₀_lt_k : σ₀ < k := by dsimp [σ₀]; linarith
  have hσ₀_gt_h : h < σ₀ := hm_ge.trans_lt hσ₀_gt_m
  have hsub_act : Ico σ₀ k ⊆ φ '' activeWaveLocus P γ I φ := by
    intro μ hμ
    obtain ⟨ξ, hξI, rfl⟩ := hIoo_sub ⟨hσ₀_gt_h.trans_le hμ.1, hμ.2⟩
    have hμ01 : φ ξ ∈ Ioo (0 : ℝ) 1 := ⟨h0h.trans_lt (hσ₀_gt_h.trans_le hμ.1), hμ.2.trans_le hk1⟩
    have hnot : φ ξ ∉ S := fun hin ↦ by
      have hin' : φ ξ ∈ S' := Finset.mem_filter.mpr ⟨hin, hμ.2⟩
      have hne : S'.Nonempty := ⟨φ ξ, hin'⟩
      have hle := Finset.le_max' S' (φ ξ) hin'
      have hm' : S'.max' hne ≤ m := by
        dsimp [m]; rw [dite_eq_left hne]; exact le_max_right _ _
      linarith [hμ.1]
    have hmem_fin : φ ξ ∈ S ↔ φ ξ = 0 ∨ φ ξ = α ∨ φ ξ = γ ∨ φ ξ = β ∨ φ ξ = 1 := by
      simp [S, Finset.mem_insert, Finset.mem_singleton]
    rw [hmem_fin] at hnot; push Not at hnot
    have hD_ne : diffusivity P (φ ξ) ≠ 0 := fun hD ↦ by
      rcases (diffusivity_eq_zero_iff_of_mem_Ioo hR.1 hord.1 (hord.2.1.trans hord.2.2.1)
        hord.2.2.2 hcondP hμ01).mp hD with rfl | rfl
      · exact hnot.2.1 rfl
      · exact hnot.2.2.2.1 rfl
    refine ⟨ξ, mem_activeWaveLocus_iff.mpr ⟨(mem_pos_union_neg_iff_mem_I_and_diffusivity_ne_zero
      hreg).mpr ⟨hξI, hD_ne⟩, fun hbad ↦ ?_⟩, rfl⟩
    rcases hbad.2 with h0 | hγ | h1
    · exact hnot.1 h0
    · exact hnot.2.2.1 hγ
    · exact hnot.2.2.2.2 h1
  let z := extendedFluxProfile P g I c φ
  have hz_eq_raw : ∀ μ ∈ Ico σ₀ k, z μ = rawFluxProfile P γ I φ μ := fun μ hμ ↦
    hreg.extendedFluxProfile_eq_rawFluxProfile hR hord hcondG hmono (hsub_act hμ)
  have hz_ne : ∀ μ ∈ Ico σ₀ k, z μ ≠ 0 := fun μ hμ ↦ by
    obtain ⟨ξ, hξ, rfl⟩ := hsub_act hμ
    rw [hz_eq_raw _ hμ]
    exact (hreg.rawFluxProfile_eq_deriv_potential hR hord hcondG hmono hξ).2
  have hz_cont : ContinuousOn z (Ico σ₀ k) :=
    (hreg.continuousOn_extendedFluxProfile_image hR.1 hR.2.1 hmono).mono
      (fun μ hμ ↦ hIoo_sub ⟨hσ₀_gt_h.trans_le hμ.1, hμ.2⟩)
  have hz_deriv : ∀ μ ∈ Ioo σ₀ k, HasDerivAt z (-c - diffusivity P μ * g μ / z μ) μ := by
    intro μ hμ
    have hraw := hreg.hasDerivAt_rawFluxProfile hR hord hcondG hmono
      (hsub_act (Ioo_subset_Ico_self hμ))
    have hev : z =ᶠ[𝓝 μ] rawFluxProfile P γ I φ := by
      filter_upwards [Ioo_mem_nhds hμ.1 hμ.2] with ν hν
      exact hz_eq_raw ν (Ioo_subset_Ico_self hν)
    have hval := hz_eq_raw μ (Ioo_subset_Ico_self hμ)
    exact (hraw.congr_of_eventuallyEq hev).congr_deriv (by rw [hval])
  let F : ℝ → ℝ := fun s ↦ diffusivity P s * g s / (-z s)
  have hF_ne : ∀ s ∈ Ico σ₀ k, F s ≠ 0 := fun s hs ↦ by
    obtain ⟨ξ, hξ, rfl⟩ := hsub_act hs
    have hD_ne : diffusivity P (φ ξ) ≠ 0 :=
      (mem_pos_union_neg_iff_mem_I_and_diffusivity_ne_zero hreg).mp
        (activeWaveLocus_subset_pos_union_neg hξ) |>.2
    have hg_ne : g (φ ξ) ≠ 0 := reaction_ne_zero_of_mem_activeWaveLocus hR hord hcondG hreg hξ
    exact div_ne_zero (mul_ne_zero hD_ne hg_ne) (neg_ne_zero.mpr (hz_ne _ hs))
  have hF_cont : ContinuousOn F (Ico σ₀ k) := by
    have hsub01 : Ico σ₀ k ⊆ Icc (0 : ℝ) 1 := fun μ hμ ↦
      ⟨h0h.trans (hσ₀_gt_h.trans_le hμ.1).le, hμ.2.le.trans hk1⟩
    exact (((continuousOn_diffusivity hR.1).mono hsub01).mul (hR.2.1.mono hsub01)).div
      hz_cont.neg fun s hs ↦ neg_ne_zero.mpr (hz_ne s hs)
  have hF_sign : (∀ s ∈ Ico σ₀ k, 0 ≤ F s) ∨ (∀ s ∈ Ico σ₀ k, F s ≤ 0) := by
    rcases lt_or_gt_of_ne (hF_ne σ₀ ⟨le_rfl, hσ₀_lt_k⟩) with hneg | hpos
    · refine Or.inr fun s hs ↦ ?_
      by_contra! hgt
      obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hs.1
        (hF_cont.mono (Icc_subset_Ico_right hs.2)) ⟨hneg.le, hgt.le⟩
      exact hF_ne r ⟨hr.1, hr.2.trans_lt hs.2⟩ hr0
    · refine Or.inl fun s hs ↦ ?_
      by_contra! hlt
      obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hs.1
        (hF_cont.mono (Icc_subset_Ico_right hs.2)) ⟨hlt.le, hpos.le⟩
      exact hF_ne r ⟨hr.1, hr.2.trans_lt hs.2⟩ hr0
  let J : ℝ → ℝ := fun η ↦ ∫ s in σ₀..η, F s
  have hJ_eq : ∀ η ∈ Ico σ₀ k, z η - z σ₀ + c * (η - σ₀) = J η := by
    intro η hη
    have hsub : Icc σ₀ η ⊆ Ico σ₀ k := Icc_subset_Ico_right hη.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s ↦ z s + c * s)
      hη.1 ((hz_cont.mono hsub).add (continuousOn_const.mul continuousOn_id))
      (fun s hs ↦ by
        have hsd := (hz_deriv s ⟨hs.1, hs.2.trans hη.2⟩).fun_add
          (by simpa using (hasDerivAt_id s).const_mul c)
        exact hsd.congr_deriv (by dsimp only [F]; rw [div_neg]; ring))
      ((hF_cont.mono hsub).intervalIntegrable_of_Icc hη.1)
    change ∫ s in σ₀..η, F s = (z η + c * η) - (z σ₀ + c * σ₀) at hftc
    dsimp [J]; linarith
  have hJ_diff : ∀ η₁ ∈ Ico σ₀ k, ∀ η₂ ∈ Ico σ₀ k, η₁ ≤ η₂ →
      J η₂ - J η₁ = ∫ s in η₁..η₂, F s := by
    intro η₁ hη₁ η₂ hη₂ h12
    have hi1 : IntervalIntegrable F volume σ₀ η₁ :=
      (hF_cont.mono (Icc_subset_Ico_right hη₁.2)).intervalIntegrable_of_Icc hη₁.1
    have hi2 : IntervalIntegrable F volume η₁ η₂ :=
      (hF_cont.mono (Icc_subset_Ico hη₁.1 hη₂.2)).intervalIntegrable_of_Icc h12
    dsimp [J]
    linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  obtain ⟨x₀, _, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, left_mem_Icc.mpr zero_le_one⟩ : (Icc (0 : ℝ) 1).Nonempty)
    ((continuousOn_diffusivity hR.1).mul hR.2.1).abs
  let M : ℝ := |diffusivity P x₀ * g x₀|
  have hM_bound : ∀ s ∈ Ico σ₀ k, |diffusivity P s * g s| ≤ M := fun s hs ↦
    hx₀_max ⟨h0h.trans (hσ₀_gt_h.trans_le hs.1).le, hs.2.le.trans hk1⟩
  have hJ_tend : ∃ L : ℝ, Tendsto J (𝓝[<] k) (𝓝 L) := by
    rcases hF_sign with hF_nn | hF_np
    · have hJ_mono : MonotoneOn J (Ico σ₀ k) := fun η₁ hη₁ η₂ hη₂ h12 ↦ by
        have hsub : J η₂ - J η₁ = ∫ s in η₁..η₂, F s := hJ_diff η₁ hη₁ η₂ hη₂ h12
        have hint : 0 ≤ ∫ s in η₁..η₂, F s :=
          intervalIntegral.integral_nonneg h12 fun s hs ↦
            hF_nn s ⟨hη₁.1.trans hs.1, hs.2.trans_lt hη₂.2⟩
        linarith
      have hJ_bdd : BddAbove (J '' Ioo σ₀ k) := by
        by_contra hnb
        obtain ⟨_, ⟨η₀, hη₀, rfl⟩, hη₀_big⟩ :=
          not_bddAbove_iff.mp hnb (M + |z σ₀| + |c| * (k - σ₀) + 1)
        have hη₀_Ico : η₀ ∈ Ico σ₀ k := Ioo_subset_Ico_self hη₀
        have h_ub : ∀ η ∈ Ioo σ₀ k, J η ≤ J η₀ + M * (k - η₀) := by
          intro η hη
          rcases le_total η η₀ with hle | hge
          · exact (hJ_mono (Ioo_subset_Ico_self hη) hη₀_Ico hle).trans
              (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hη₀.2.le)))
          · have hsub_J := hJ_diff η₀ hη₀_Ico η (Ioo_subset_Ico_self hη) hge
            have hle_int : ∫ s in η₀..η, F s ≤ ∫ _ in η₀..η, M := by
              refine intervalIntegral.integral_mono_on hge
                ((hF_cont.mono (Icc_subset_Ico hη₀.1.le hη.2)).intervalIntegrable_of_Icc hge)
                intervalIntegrable_const fun s hs ↦ ?_
              have hs_Ico : s ∈ Ico σ₀ k := ⟨hη₀.1.le.trans hs.1, hs.2.trans_lt hη.2⟩
              have hJ_ge : J η₀ ≤ J s := hJ_mono hη₀_Ico hs_Ico hs.1
              have hzs_eq : z s = z σ₀ - c * (s - σ₀) + J s := by linarith [hJ_eq s hs_Ico]
              have hcs_abs : |c * (s - σ₀)| ≤ |c| * (k - σ₀) := by
                rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs_Ico.1)]
                exact mul_le_mul_of_nonneg_left (by linarith [hs_Ico.2]) (abs_nonneg c)
              have hzs_gt1 : 1 < z s := by
                have hz0 : -|z σ₀| ≤ z σ₀ := neg_abs_le (z σ₀)
                have hc0 : -(|c| * (k - σ₀)) ≤ -(c * (s - σ₀)) := by
                  linarith [le_abs_self (c * (s - σ₀))]
                have hM0 : 0 ≤ M := abs_nonneg _
                linarith
              have hFs_le : F s ≤ M := by
                have habs_F : |F s| ≤ M := by
                  dsimp only [F]
                  rw [abs_div, abs_neg, abs_of_pos (by linarith : 0 < z s)]
                  exact div_le_of_le_mul₀ (by linarith) (abs_nonneg _)
                    ((hM_bound s hs_Ico).trans (le_mul_of_one_le_right (abs_nonneg _) hzs_gt1.le))
                exact (le_abs_self _).trans habs_F
              exact hFs_le
            rw [intervalIntegral.integral_const, smul_eq_mul] at hle_int
            have hk_le : M * (η - η₀) ≤ M * (k - η₀) :=
              mul_le_mul_of_nonneg_left (by linarith [hη.2]) (abs_nonneg _)
            linarith
        exact hnb ⟨J η₀ + M * (k - η₀), by rintro _ ⟨η, hη, rfl⟩; exact h_ub η hη⟩
      have hne : (J '' Ioo σ₀ k).Nonempty := (nonempty_Ioo.mpr hσ₀_lt_k).image J
      refine ⟨sSup (J '' Ioo σ₀ k), ?_⟩
      rw [tendsto_order]
      refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
      · obtain ⟨_, ⟨η₁, hη₁, rfl⟩, ha_lt⟩ := exists_lt_of_lt_csSup hne ha
        filter_upwards [Ioo_mem_nhdsLT hη₁.2] with η hη
        exact ha_lt.trans_le (hJ_mono (Ioo_subset_Ico_self hη₁)
          ⟨(hη₁.1.trans hη.1).le, hη.2⟩ hη.1.le)
      · filter_upwards [Ioo_mem_nhdsLT hσ₀_lt_k] with η hη
        exact (le_csSup hJ_bdd ⟨η, hη, rfl⟩).trans_lt hb
    · have hJ_anti : AntitoneOn J (Ico σ₀ k) := fun η₁ hη₁ η₂ hη₂ h12 ↦ by
        have hsub : J η₂ - J η₁ = ∫ s in η₁..η₂, F s := hJ_diff η₁ hη₁ η₂ hη₂ h12
        have hint : 0 ≤ ∫ s in η₁..η₂, -F s :=
          intervalIntegral.integral_nonneg h12 fun s hs ↦
            neg_nonneg.mpr (hF_np s ⟨hη₁.1.trans hs.1, hs.2.trans_lt hη₂.2⟩)
        rw [intervalIntegral.integral_neg] at hint
        linarith
      have hJ_bdd : BddBelow (J '' Ioo σ₀ k) := by
        by_contra hnb
        obtain ⟨_, ⟨η₀, hη₀, rfl⟩, hη₀_sm⟩ :=
          not_bddBelow_iff.mp hnb (-(M + |z σ₀| + |c| * (k - σ₀) + 1))
        have hη₀_Ico : η₀ ∈ Ico σ₀ k := Ioo_subset_Ico_self hη₀
        have h_lb : ∀ η ∈ Ioo σ₀ k, J η₀ - M * (k - η₀) ≤ J η := by
          intro η hη
          rcases le_total η η₀ with hle | hge
          · exact (sub_le_self _ (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hη₀.2.le))).trans
              (hJ_anti (Ioo_subset_Ico_self hη) hη₀_Ico hle)
          · have hsub_J := hJ_diff η₀ hη₀_Ico η (Ioo_subset_Ico_self hη) hge
            have hge_int : ∫ _ in η₀..η, (-M) ≤ ∫ s in η₀..η, F s := by
              refine intervalIntegral.integral_mono_on hge intervalIntegrable_const
                ((hF_cont.mono (Icc_subset_Ico hη₀.1.le hη.2)).intervalIntegrable_of_Icc hge)
                fun s hs ↦ ?_
              have hs_Ico : s ∈ Ico σ₀ k := ⟨hη₀.1.le.trans hs.1, hs.2.trans_lt hη.2⟩
              have hJ_le : J s ≤ J η₀ := hJ_anti hη₀_Ico hs_Ico hs.1
              have hzs_eq : z s = z σ₀ - c * (s - σ₀) + J s := by linarith [hJ_eq s hs_Ico]
              have hcs_abs : |c * (s - σ₀)| ≤ |c| * (k - σ₀) := by
                rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs_Ico.1)]
                exact mul_le_mul_of_nonneg_left (by linarith [hs_Ico.2]) (abs_nonneg c)
              have hnzs_gt1 : 1 < -z s := by
                have hz0 : z σ₀ ≤ |z σ₀| := le_abs_self (z σ₀)
                have hc0 : -(c * (s - σ₀)) ≤ |c| * (k - σ₀) := by
                  linarith [neg_abs_le (c * (s - σ₀))]
                have hM0 : 0 ≤ M := abs_nonneg _
                linarith
              have hFs_ge : -M ≤ F s := by
                have habs_F : |F s| ≤ M := by
                  dsimp only [F]
                  rw [abs_div, abs_of_pos (by linarith : 0 < -z s)]
                  exact div_le_of_le_mul₀ (by linarith) (abs_nonneg _)
                    ((hM_bound s hs_Ico).trans (le_mul_of_one_le_right (abs_nonneg _) hnzs_gt1.le))
                linarith [neg_abs_le (F s)]
              exact hFs_ge
            rw [intervalIntegral.integral_const, smul_eq_mul] at hge_int
            have hk_le : M * (η - η₀) ≤ M * (k - η₀) :=
              mul_le_mul_of_nonneg_left (by linarith [hη.2]) (abs_nonneg _)
            linarith
        exact hnb ⟨J η₀ - M * (k - η₀), by rintro _ ⟨η, hη, rfl⟩; exact h_lb η hη⟩
      have hne : (J '' Ioo σ₀ k).Nonempty := (nonempty_Ioo.mpr hσ₀_lt_k).image J
      refine ⟨sInf (J '' Ioo σ₀ k), ?_⟩
      rw [tendsto_order]
      refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
      · filter_upwards [Ioo_mem_nhdsLT hσ₀_lt_k] with η hη
        exact ha.trans_le (csInf_le hJ_bdd ⟨η, hη, rfl⟩)
      · obtain ⟨_, ⟨η₁, hη₁, rfl⟩, hlt_b⟩ := exists_lt_of_csInf_lt hne hb
        filter_upwards [Ioo_mem_nhdsLT hη₁.2] with η hη
        exact (hJ_anti (Ioo_subset_Ico_self hη₁)
          ⟨(hη₁.1.trans hη.1).le, hη.2⟩ hη.1.le).trans_lt hlt_b
  obtain ⟨L, hL⟩ := hJ_tend
  refine ⟨z σ₀ - c * (k - σ₀) + L, ?_⟩
  have hten_rhs : Tendsto (fun η ↦ z σ₀ - c * (η - σ₀) + J η) (𝓝[<] k)
      (𝓝 (z σ₀ - c * (k - σ₀) + L)) :=
    ((tendsto_const_nhds.sub (tendsto_const_nhds.mul
      ((tendsto_id.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds))).add hL)
  refine hten_rhs.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hσ₀_lt_k] with η hη
  linarith [hJ_eq η (Ioo_subset_Ico_self hη)]

/-- Lemma 4.1: for any monotone regular traveling-wave solution under
`(R)`, `(P)`, `(g)`, the reduced flux profile `extendedFluxProfile` is continuous on the
closure `closure (φ '' I)`. -/
theorem IsRegularTravelingWave.continuousOn_extendedFluxProfile
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hcondP : IsConditionP P α β) (hcondG : IsConditionG g γ)
    (hreg : IsRegularTravelingWave P g I c φ)
    (hmono : MonotoneOn φ I ∨ AntitoneOn φ I) :
    ContinuousOn (extendedFluxProfile P g I c φ) (closure (φ '' I)) := by
  have him_ne : (φ '' I).Nonempty := hreg.1.1.nonempty.image φ
  have him_sub : φ '' I ⊆ Icc (0 : ℝ) 1 := by
    rintro _ ⟨ξ, hξ, rfl⟩; exact hreg.1.2.1.1 ξ hξ
  have hbdd_lo : BddBelow (φ '' I) := ⟨0, fun _ hx ↦ (him_sub hx).1⟩
  have hbdd_hi : BddAbove (φ '' I) := ⟨1, fun _ hx ↦ (him_sub hx).2⟩
  set h := sInf (φ '' I)
  set k := sSup (φ '' I)
  have hh0 : 0 ≤ h := le_csInf him_ne fun _ hx ↦ (him_sub hx).1
  have hk1 : k ≤ 1 := csSup_le him_ne fun _ hx ↦ (him_sub hx).2
  have hle : h ≤ k := csInf_le_csSup him_ne hbdd_lo hbdd_hi
  rcases hle.eq_or_lt with heq | hlt
  · have him_eq : φ '' I = {k} := by
      ext μ
      refine ⟨fun hμ ↦ ?_, fun hμ ↦ ?_⟩
      · have h1 := csInf_le hbdd_lo hμ
        have h2 := le_csSup hbdd_hi hμ
        exact mem_singleton_iff.mpr (le_antisymm h2 (heq ▸ h1))
      · obtain rfl := mem_singleton_iff.mp hμ
        obtain ⟨μ₀, hμ₀⟩ := him_ne
        have h1 := csInf_le hbdd_lo hμ₀
        have h2 := le_csSup hbdd_hi hμ₀
        rwa [show k = μ₀ from le_antisymm (heq ▸ h1) h2]
    rw [him_eq, closure_singleton, ← him_eq]
    exact hreg.continuousOn_extendedFluxProfile_image hR.1 hR.2.1 hmono
  have him_Ioo : Ioo h k ⊆ φ '' I := by
    intro μ hμ
    obtain ⟨μ₁, hμ₁, hlt₁⟩ := exists_lt_of_csInf_lt him_ne hμ.1
    obtain ⟨μ₂, hμ₂, hlt₂⟩ := exists_lt_of_lt_csSup him_ne hμ.2
    obtain ⟨ξ₁, hξ₁, rfl⟩ := hμ₁
    obtain ⟨ξ₂, hξ₂, rfl⟩ := hμ₂
    have hmem_u : μ ∈ uIcc (φ ξ₁) (φ ξ₂) := by
      rw [uIcc_of_le (hlt₁.trans hlt₂).le]; exact ⟨hlt₁.le, hlt₂.le⟩
    have hcont : ContinuousOn φ (uIcc ξ₁ ξ₂) :=
      hreg.2.mono (hreg.1.1.ordConnected.uIcc_subset hξ₁ hξ₂)
    obtain ⟨ξ, hξ, hφξ⟩ := intermediate_value_uIcc hcont hmem_u
    exact ⟨ξ, hreg.1.1.ordConnected.uIcc_subset hξ₁ hξ₂ hξ, hφξ⟩
  have hsub_Icc : φ '' I ⊆ Icc h k := fun _ hμ ↦ ⟨csInf_le hbdd_lo hμ, le_csSup hbdd_hi hμ⟩
  have hcl_eq : closure (φ '' I) = Icc h k := by
    refine Subset.antisymm (closure_minimal hsub_Icc isClosed_Icc) ?_
    rw [← closure_Ioo hlt.ne]
    exact closure_mono him_Ioo
  rw [hcl_eq]
  obtain ⟨z_k, hzk⟩ := exists_tendsto_nhdsLT_extendedFluxProfile hR hord hcondP hcondG hreg hmono
    hlt hh0 hk1 him_Ioo
  have hzk_val : extendedFluxProfile P g I c φ k = z_k := by
    by_cases hk_mem : k ∈ φ '' I
    · have hcont_im := hreg.continuousOn_extendedFluxProfile_image hR.1 hR.2.1 hmono k hk_mem
      have hle_filt : 𝓝[<] k ≤ 𝓝[φ '' I] k := by
        refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
        filter_upwards [Ioo_mem_nhdsLT hlt] with μ hμ using him_Ioo hμ
      exact tendsto_nhds_unique (hcont_im.mono_left hle_filt) hzk
    · rw [extendedFluxProfile_eq_limUnder_of_notMem hR.1 hR.2.1 hreg hmono hk_mem]
      have hfilt_eq : 𝓝[φ '' I] k = 𝓝[<] k := by
        refine le_antisymm ?_ ?_
        · refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
          filter_upwards [self_mem_nhdsWithin] with μ hμ
          exact lt_of_le_of_ne (hsub_Icc hμ).2 (fun heq ↦ hk_mem (heq ▸ hμ))
        · refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
          filter_upwards [Ioo_mem_nhdsLT hlt] with μ hμ using him_Ioo hμ
      rw [hfilt_eq]
      exact hzk.limUnder_eq
  have hreg_ref := hreg.reflect
  have hmono_ref := mono_or_anti_reflectProfile hmono
  have him_ref_eq : reflectProfile φ '' (-I) = (fun u : ℝ ↦ 1 - u) '' (φ '' I) :=
    image_reflectProfile_neg_eq I φ
  have him_ref_Ioo : Ioo (1 - k) (1 - h) ⊆ reflectProfile φ '' (-I) := by
    intro μ hμ
    rw [him_ref_eq]
    exact ⟨1 - μ, him_Ioo ⟨by linarith [hμ.2], by linarith [hμ.1]⟩, by ring⟩
  obtain ⟨z_h, hzh_ref⟩ := exists_tendsto_nhdsLT_extendedFluxProfile hR.tilde hord.tilde
    (hcondP.tilde hord.1 (hord.2.1.trans hord.2.2.1) hord.2.2.2 hR.1) hcondG.tilde hreg_ref
    hmono_ref (by linarith) (sub_nonneg.mpr hk1) (sub_le_self 1 hh0) him_ref_Ioo
  have hzh : Tendsto (extendedFluxProfile P g I c φ) (𝓝[>] h) (𝓝 z_h) := by
    have hmap_sub : Tendsto (fun μ : ℝ ↦ 1 - μ) (𝓝[>] h) (𝓝[<] (1 - h)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(continuous_const.sub continuous_id).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hx ↦ sub_lt_sub_left hx 1⟩
    refine (hzh_ref.comp hmap_sub).congr fun μ ↦ ?_
    exact hreg.extendedFluxProfile_reflect hR.1 hR.2.1 hmono μ
  have hzh_val : extendedFluxProfile P g I c φ h = z_h := by
    by_cases hh_mem : h ∈ φ '' I
    · have hcont_im := hreg.continuousOn_extendedFluxProfile_image hR.1 hR.2.1 hmono h hh_mem
      have hle_filt : 𝓝[>] h ≤ 𝓝[φ '' I] h := by
        refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
        filter_upwards [Ioo_mem_nhdsGT hlt] with μ hμ using him_Ioo hμ
      exact tendsto_nhds_unique (hcont_im.mono_left hle_filt) hzh
    · rw [extendedFluxProfile_eq_limUnder_of_notMem hR.1 hR.2.1 hreg hmono hh_mem]
      have hfilt_eq : 𝓝[φ '' I] h = 𝓝[>] h := by
        refine le_antisymm ?_ ?_
        · refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
          filter_upwards [self_mem_nhdsWithin] with μ hμ
          exact lt_of_le_of_ne (hsub_Icc hμ).1 (fun heq ↦ hh_mem (heq.symm ▸ hμ))
        · refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
          filter_upwards [Ioo_mem_nhdsGT hlt] with μ hμ using him_Ioo hμ
      rw [hfilt_eq]
      exact hzh.limUnder_eq
  intro μ hμ
  rcases hμ.1.eq_or_lt with rfl | hhμ
  · rw [ContinuousWithinAt, hzh_val, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hzh ε hε
    refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩
    rcases hx.1.eq_or_lt with rfl | hx_gt
    · simpa [hzh_val] using hε
    · exact hδ_ball hx_gt hdist
  · rcases hμ.2.eq_or_lt with rfl | hμk
    · rw [ContinuousWithinAt, hzk_val, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hδ_ball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hzk ε hε
      refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩
      rcases hx.2.eq_or_lt with rfl | hx_lt
      · simpa [hzk_val] using hε
      · exact hδ_ball hx_lt hdist
    · have hcont_im :=
        hreg.continuousOn_extendedFluxProfile_image hR.1 hR.2.1 hmono μ (him_Ioo ⟨hhμ, hμk⟩)
      have hnhds : Ioo h k ∈ 𝓝 μ := Ioo_mem_nhds hhμ hμk
      have hca : ContinuousAt (extendedFluxProfile P g I c φ) μ :=
        hcont_im.continuousAt (Filter.mem_of_superset hnhds him_Ioo)
      exact hca.continuousWithinAt

/-- Remark 4.1: if $\varphi \equiv \gamma$ on a nondegenerate closed subinterval
$[a, b] \subseteq I$, then `extendedFluxProfile P g I c φ γ = 0`. -/
theorem IsRegularTravelingWave.extendedFluxProfile_gamma_eq_zero_of_const_interval
    (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hreg : IsRegularTravelingWave P g I c φ)
    (hmono : MonotoneOn φ I ∨ AntitoneOn φ I)
    {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ I)
    (hconst : ∀ ξ ∈ Icc a b, φ ξ = γ) :
    extendedFluxProfile P g I c φ γ = 0 := by
  have ha : φ a = γ := hconst a (left_mem_Icc.mpr hab.le)
  rw [← ha]
  exact hreg.extendedFluxProfile_eq_zero_of_const_interval hP hg hmono hab hsub fun ξ hξ ↦
    (hconst ξ hξ).trans ha.symm

/-- Lemma 4.2, part (1): if $\varphi$ is a regular semi-wavefront from $1$
on $(-\infty, a)$, then $z(1) = 0$. -/
theorem IsRegularSemiWavefrontFrom1.extendedFluxProfile_one_eq_zero
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hcondP : IsConditionP P α β) (hcondG : IsConditionG g γ)
    {a : ℝ} (hsw : IsRegularSemiWavefrontFrom1 P g a c φ) :
    extendedFluxProfile P g (Iio a) c φ 1 = 0 := by
  have hcont := hsw.1.continuousOn_extendedFluxProfile hR hord hcondP hcondG (Or.inr hsw.antitoneOn)
  have h1_cl : (1 : ℝ) ∈ closure (φ '' Iio a) := by
    refine mem_closure_of_tendsto hsw.2.2.2 ?_
    filter_upwards [eventually_lt_atBot a] with ξ hξ using mem_image_of_mem φ hξ
  have ht_comp : Tendsto (fun ξ ↦ extendedFluxProfile P g (Iio a) c φ (φ ξ)) atBot
      (𝓝 (extendedFluxProfile P g (Iio a) c φ 1)) := by
    refine (hcont 1 h1_cl).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hsw.2.2.2, ?_⟩)
    filter_upwards [eventually_lt_atBot a] with ξ hξ using subset_closure (mem_image_of_mem φ hξ)
  have ht_d : Tendsto (deriv (P ∘ φ)) atBot (𝓝 0) :=
    tendsto_deriv_potential_comp_zero_of_tendsto_atBot hR.1 hR.2.1 hsw.1
      (right_mem_Icc.mpr zero_le_one) hsw.2.2.2
  have heq_ev : (fun ξ ↦ extendedFluxProfile P g (Iio a) c φ (φ ξ)) =ᶠ[atBot]
      deriv (P ∘ φ) := by
    filter_upwards [eventually_lt_atBot a] with ξ hξ
    exact hsw.1.extendedFluxProfile_comp_eq_deriv_potential hR.1 hR.2.1 (Or.inr hsw.antitoneOn) hξ
  exact tendsto_nhds_unique (ht_comp.congr' heq_ev) ht_d

/-- Lemma 4.2, part (2): if $\varphi$ is a regular semi-wavefront to $0$ on
$(a, \infty)$, then $z(0) = 0$. -/
theorem IsRegularSemiWavefrontTo0.extendedFluxProfile_zero_eq_zero
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hcondP : IsConditionP P α β) (hcondG : IsConditionG g γ)
    {a : ℝ} (hsw : IsRegularSemiWavefrontTo0 P g a c φ) :
    extendedFluxProfile P g (Ioi a) c φ 0 = 0 := by
  have hsw' := isRegularSemiWavefrontTo0_iff_reflect.mp hsw
  have h1 := hsw'.extendedFluxProfile_one_eq_zero hR.tilde hord.tilde
    (hcondP.tilde hord.1 (hord.2.1.trans hord.2.2.1) hord.2.2.2 hR.1) hcondG.tilde
  have href := hsw.1.extendedFluxProfile_reflect hR.1 hR.2.1 (Or.inr hsw.antitoneOn) 0
  rw [sub_zero, Set.neg_Ioi] at href
  exact href.symm.trans h1

/-- Flux-ODE identification: for any regular semi-wavefront from $1$ to
$\sigma \in [\beta, 1)$ on $(-\infty, a)$, the continuous extension `extendedFluxProfile`
coincides with `rightFluxSol P g β c` on $[\sigma, 1]$, and $(P \circ \varphi)'(\xi) \to
z_c(\sigma)$ as $\xi \to a^-$. -/
theorem IsRegularSemiWavefrontFrom1To.extendedFluxProfile_eqOn_rightFluxSol
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hcondP : IsConditionP P α β) (hcondG : IsConditionG g γ)
    {a σ : ℝ} (hσ : σ ∈ Ico β 1)
    (hsw : IsRegularSemiWavefrontFrom1To P g a σ c φ) :
    EqOn (extendedFluxProfile P g (Iio a) c φ) (rightFluxSol P g β c) (Icc σ 1) ∧
      Tendsto (deriv (P ∘ φ)) (𝓝[<] a) (𝓝 (rightFluxSol P g β c σ)) := by
  have hanti : AntitoneOn φ (Iio a) := hsw.1.antitoneOn
  have him_sub : φ '' Iio a ⊆ Icc σ 1 := by
    rintro _ ⟨ξ, hξ, rfl⟩
    refine ⟨?_, (hsw.1.1.1.2.1.1 ξ hξ).2⟩
    refine le_of_tendsto_of_tendsto hsw.2 tendsto_const_nhds ?_
    filter_upwards [Ioo_mem_nhdsLT hξ] with x hx
    exact hanti hξ hx.2 hx.1.le
  have him_Ioo : Ioo σ 1 ⊆ φ '' Iio a := by
    intro μ hμ
    obtain ⟨ξ₁, hξ₁⟩ :=
      ((hsw.1.2.2.2.eventually (Ioi_mem_nhds hμ.2)).and (eventually_lt_atBot a)).exists
    obtain ⟨ξ₂, hξ₂⟩ :=
      ((hsw.2.eventually (Iio_mem_nhds hμ.1)).and (Ioo_mem_nhdsLT hξ₁.2)).exists
    have hcont : ContinuousOn φ (uIcc ξ₁ ξ₂) :=
      hsw.1.1.2.mono (isOpenInterval_Iio a |>.ordConnected.uIcc_subset hξ₁.2 hξ₂.2.2)
    have hmem : μ ∈ uIcc (φ ξ₁) (φ ξ₂) := by
      rw [uIcc_of_ge (hξ₂.1.trans hξ₁.1).le]
      exact ⟨hξ₂.1.le, hξ₁.1.le⟩
    obtain ⟨ξ, hξ, hφξ⟩ := intermediate_value_uIcc hcont hmem
    exact ⟨ξ, (isOpenInterval_Iio a).ordConnected.uIcc_subset hξ₁.2 hξ₂.2.2 hξ, hφξ⟩
  have hcl : closure (φ '' Iio a) = Icc σ 1 := by
    refine Subset.antisymm (closure_minimal him_sub isClosed_Icc) ?_
    rw [← closure_Ioo hσ.2.ne]
    exact closure_mono him_Ioo
  let z := extendedFluxProfile P g (Iio a) c φ
  have hz_cont : ContinuousOn z (Icc σ 1) := by
    rw [← hcl]
    exact hsw.1.1.continuousOn_extendedFluxProfile hR hord hcondP hcondG (Or.inr hanti)
  have hz_one : z 1 = 0 := hsw.1.extendedFluxProfile_one_eq_zero hR hord hcondP hcondG
  have hu_act : ∀ u ∈ Ioo σ 1, u ∈ φ '' activeWaveLocus P γ (Iio a) φ := by
    intro u hu
    obtain ⟨ξ, hξ, rfl⟩ := him_Ioo hu
    have hD_pos : 0 < diffusivity P (φ ξ) := hcondP.1 _ (Or.inr ⟨hσ.1.trans_lt hu.1, hu.2⟩)
    have hne : φ ξ ≠ 0 ∧ φ ξ ≠ γ ∧ φ ξ ≠ 1 :=
      ⟨(hord.1.trans (hord.2.1.trans hord.2.2.1) |>.trans_le hσ.1 |>.trans hu.1).ne',
       (hord.2.2.1.trans_le hσ.1 |>.trans hu.1).ne', hu.2.ne⟩
    refine ⟨ξ, mem_activeWaveLocus_iff.mpr ⟨(mem_pos_union_neg_iff_mem_I_and_diffusivity_ne_zero
      hsw.1.1).mpr ⟨hξ, hD_pos.ne'⟩, fun hbad ↦ ?_⟩, rfl⟩
    rcases hbad.2 with h0 | hγ | h1
    · exact hne.1 h0
    · exact hne.2.1 hγ
    · exact hne.2.2 h1
  have hz_neg : ∀ u ∈ Ioo σ 1, z u < 0 := by
    intro u hu
    obtain ⟨ξ, hξ, rfl⟩ := hu_act u hu
    have hz_eq := hsw.1.1.extendedFluxProfile_eq_rawFluxProfile hR hord hcondG (Or.inr hanti)
      (hu_act _ hu)
    have hne := (hsw.1.1.rawFluxProfile_eq_deriv_potential hR hord hcondG (Or.inr hanti) hξ).2
    have hsign := hsw.1.1.sign_rawFluxProfile_of_antitoneOn hR hord hcondG hanti hξ
    have hD_pos : 0 < diffusivity P (φ ξ) := hcondP.1 _ (Or.inr ⟨hσ.1.trans_lt hu.1, hu.2⟩)
    rw [Real.sign_of_pos hD_pos] at hsign
    rw [← hz_eq] at hne hsign
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt
    · rw [Real.sign_of_pos hgt] at hsign
      norm_num at hsign
  have hz_deriv : ∀ u ∈ Ioo σ 1, HasDerivAt z (-c - rightFluxKernel P g u / z u) u := by
    intro u hu
    have hraw := hsw.1.1.hasDerivAt_rawFluxProfile hR hord hcondG (Or.inr hanti) (hu_act u hu)
    have hz_eq := hsw.1.1.extendedFluxProfile_eq_rawFluxProfile hR hord hcondG (Or.inr hanti)
      (hu_act u hu)
    have hev : z =ᶠ[𝓝 u] rawFluxProfile P γ (Iio a) φ := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
      exact hsw.1.1.extendedFluxProfile_eq_rawFluxProfile hR hord hcondG (Or.inr hanti)
        (hu_act v hv)
    exact (hraw.congr_of_eventuallyEq hev).congr_deriv (by
      rw [rightFluxKernel_apply]; dsimp only [z]; rw [hz_eq])
  have hz_sol : IsSingularFluxBVPSol σ (rightFluxKernel P g) c z :=
    ⟨hz_cont, hz_one, hz_neg, hz_deriv⟩
  have hr_orig := isSingularFluxBVPSol_rightFluxSol hR hord hcondP hcondG c
  have hr_sub : IsSingularFluxBVPSol σ (rightFluxKernel P g) c (rightFluxSol P g β c) :=
    ⟨hr_orig.continuousOn.mono (Icc_subset_Icc_left hσ.1), hr_orig.at_one,
     fun u hu ↦ hr_orig.neg_of_mem_Ioo ⟨hσ.1.trans_lt hu.1, hu.2⟩,
     fun u hu ↦ hr_orig.hasDerivAt ⟨hσ.1.trans_lt hu.1, hu.2⟩⟩
  have heq : EqOn z (rightFluxSol P g β c) (Icc σ 1) :=
    hz_sol.unique (fun u hu ↦ (rightFluxKernel_pos hord hcondP hcondG u
      ⟨hσ.1.trans_lt hu.1, hu.2⟩).le) hr_sub
  refine ⟨heq, ?_⟩
  have hten_z : Tendsto (fun ξ ↦ z (φ ξ)) (𝓝[<] a) (𝓝 (z σ)) := by
    refine (hz_cont σ (left_mem_Icc.mpr hσ.2.le)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hsw.2, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with ξ hξ using him_sub ⟨ξ, hξ, rfl⟩
  rw [heq (left_mem_Icc.mpr hσ.2.le)] at hten_z
  refine hten_z.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  exact hsw.1.1.extendedFluxProfile_comp_eq_deriv_potential hR.1 hR.2.1 (Or.inr hanti) hξ

/-- Dual flux-ODE identification: for any regular semi-wavefront to $0$ from
$\sigma \in (0, \alpha]$ on $(a, \infty)$, `extendedFluxProfile` coincides with
`leftFluxSol P g α c` on $[0, \sigma]$, and $(P \circ \varphi)'(\xi) \to z_c(\sigma)$
as $\xi \to a^+$. -/
theorem IsRegularSemiWavefrontTo0From.extendedFluxProfile_eqOn_leftFluxSol
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hcondP : IsConditionP P α β) (hcondG : IsConditionG g γ)
    {a σ : ℝ} (hσ : σ ∈ Ioc 0 α)
    (hsw : IsRegularSemiWavefrontTo0From P g a σ c φ) :
    EqOn (extendedFluxProfile P g (Ioi a) c φ) (leftFluxSol P g α c) (Icc 0 σ) ∧
      Tendsto (deriv (P ∘ φ)) (𝓝[>] a) (𝓝 (leftFluxSol P g α c σ)) := by
  have hsw' := isRegularSemiWavefrontTo0From_iff_reflect.mp hsw
  have h1σ : 1 - σ ∈ Ico (1 - α) 1 := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  obtain ⟨heq', htend'⟩ := hsw'.extendedFluxProfile_eqOn_rightFluxSol hR.tilde hord.tilde
    (hcondP.tilde hord.1 (hord.2.1.trans hord.2.2.1) hord.2.2.2 hR.1) hcondG.tilde h1σ
  have heq : EqOn (extendedFluxProfile P g (Ioi a) c φ) (leftFluxSol P g α c) (Icc 0 σ) := by
    intro u hu
    have href := hsw.1.1.extendedFluxProfile_reflect hR.1 hR.2.1 (Or.inr hsw.1.antitoneOn) u
    rw [Set.neg_Ioi] at href
    rw [← href, heq' ⟨by linarith [hu.2], by linarith [hu.1]⟩,
      leftFluxSol_eq_rightFluxSol_tilde]
  refine ⟨heq, ?_⟩
  have hcomp : (fun ξ : ℝ ↦ deriv (tildeFun P ∘ reflectProfile φ) (-ξ)) =ᶠ[𝓝[>] a]
      deriv (P ∘ φ) := by
    filter_upwards [self_mem_nhdsWithin] with ξ hξ
    have hPφ_c1 : ContDiffOn ℝ 1 (P ∘ φ) (Ioi a) := by
      have hcl : contLocus (Ioi a) φ = Ioi a := contLocus_eq_of_isRegularTravelingWave hsw.1.1
      rw [← hcl]
      exact hsw.1.1.1.contDiffOn_potential_comp_contLocus hR.1 hR.2.1
    have hda : HasDerivAt (P ∘ φ) (deriv (P ∘ φ) ξ) (-(-ξ)) := by
      rw [neg_neg]
      exact ((hPφ_c1.differentiableOn one_ne_zero ξ hξ).differentiableAt
        (isOpen_Ioi.mem_nhds hξ)).hasDerivAt
    have hda_neg : HasDerivAt (fun x ↦ -(P ∘ φ) (-x)) (deriv (P ∘ φ) ξ) (-ξ) := by
      have hd1 : HasDerivAt (fun x ↦ (P ∘ φ) (-x)) (deriv (P ∘ φ) ξ * (-1)) (-ξ) :=
        hda.comp (-ξ) (hasDerivAt_neg (-ξ))
      simpa using hd1.fun_neg
    have hcomp_eq : (tildeFun P ∘ reflectProfile φ) = fun x ↦ -(P ∘ φ) (-x) := by
      ext x
      simp only [Function.comp_apply, tildeFun_apply, reflectProfile_apply]
      rw [show 1 - (1 - φ (-x)) = φ (-x) by ring]
    rw [hcomp_eq, hda_neg.deriv]
  have hmap_neg : Tendsto (fun ξ : ℝ ↦ -ξ) (𝓝[>] a) (𝓝[<] (-a)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hx ↦ neg_lt_neg hx⟩
  have hten := htend'.comp hmap_neg
  rw [← leftFluxSol_eq_rightFluxSol_tilde] at hten
  exact hten.congr' hcomp


end FluxIdentification

end

end Papers.arxiv_2604_19595
