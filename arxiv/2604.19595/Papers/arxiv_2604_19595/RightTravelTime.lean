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

public import Papers.arxiv_2604_19595.FluxIdentification
public import Papers.arxiv_2604_19595.Generalities

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Singular Travel-Time Integral and Canonical Semi-Wavefront Profile

This module defines the singular travel-time integral
$$T_\beta(u) := \int_\beta^u \frac{D(s)}{-z_c(s)}\,ds, \qquad u \in [\beta, 1),$$
along `rightFluxSol P g β c` and constructs the canonical profile
`rightSemiWavefrontProfile P g β c` on $(-\infty, 0)$, establishing its regularity, monotonicity,
asymptotic limits, and pointwise/IBP identities on the active travel-time domain.

## Main declarations

- `rightTravelTime`: travel-time integral $T_\beta(u)$ on $[\beta, 1)$.
- `rightSemiWavefrontProfile`: canonical profile inverting $T_\beta$ on $(-\infty, 0)$.
- `rightActiveDomain`: open subset of $(-\infty, 0)$ where $\varphi_0 < 1$.
- `continuousOn_rightTravelTime`, `strictMonoOn_rightTravelTime`, `hasDerivAt_rightTravelTime`.
- `continuousOn_rightSemiWavefrontProfile`, `hasDerivAt_rightSemiWavefrontProfile_active`.

## Source correspondence

- Travel-time inversion for regular semi-wavefronts in Proposition 4.1.

## Formalization Notes

None in the statements and proofs formalized in this module.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Interval Pointwise Topology

namespace Papers.arxiv_2604_19595

noncomputable section

section TravelTime

variable {P g : ℝ → ℝ} {α γ β c : ℝ}

/-- Singular travel-time integral $T_\beta(u) := \int_\beta^u \frac{D(s)}{-z_c(s)}\,ds$ from
$\beta$ to $u \in [\beta, 1)$ associated with `rightFluxSol P g β c`. -/
def rightTravelTime (P g : ℝ → ℝ) (β c u : ℝ) : ℝ :=
  ∫ s in β..u, diffusivity P s / (-rightFluxSol P g β c s)

theorem rightTravelTime_def (P g : ℝ → ℝ) (β c : ℝ) :
    rightTravelTime P g β c =
      fun u ↦ ∫ s in β..u, diffusivity P s / (-rightFluxSol P g β c s) := by rfl

theorem rightTravelTime_apply (P g : ℝ → ℝ) (β c u : ℝ) :
    rightTravelTime P g β c u =
      ∫ s in β..u, diffusivity P s / (-rightFluxSol P g β c s) := by rfl

theorem rightTravelTime_beta (P g : ℝ → ℝ) (β c : ℝ) :
    rightTravelTime P g β c β = 0 := by
  simp [rightTravelTime]

theorem intervalIntegrable_div_neg_rightFluxSol (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    (c : ℝ) {u : ℝ} (hu : u ∈ Ico β 1) :
    IntervalIntegrable (fun s ↦ diffusivity P s / (-rightFluxSol P g β c s)) volume β u := by
  have hsol := isSingularFluxBVPSol_rightFluxSol hR hord hP hG c
  have hK_nn : ∀ s ∈ Ioo β 1, 0 ≤ rightFluxKernel P g s := fun s hs ↦
    (rightFluxKernel_pos hord hP hG s hs).le
  have hint_K := hsol.intervalIntegrable_flux hK_nn (left_mem_Icc.mpr hord.2.2.2.le)
    (Ico_subset_Icc_self hu)
  have hg_pos : ∀ s ∈ [[β, u]], g s ≠ 0 := fun s hs ↦ by
    rw [uIcc_of_le hu.1] at hs
    exact (hG.2.2.2 s ⟨hord.2.2.1.trans_le hs.1, hs.2.trans_lt hu.2⟩).ne'
  have hsub01 : [[β, u]] ⊆ Icc (0 : ℝ) 1 := by
    rw [uIcc_of_le hu.1]
    exact Icc_subset_Icc (hord.1.trans (hord.2.1.trans hord.2.2.1)).le hu.2.le
  have hcont_inv : ContinuousOn (fun s ↦ (g s)⁻¹) [[β, u]] :=
    (hR.2.1.mono hsub01).inv₀ hg_pos
  have hint_mul := (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1).mp
    (hint_K.mul_continuousOn hcont_inv)
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1).mpr
    (hint_mul.congr_fun (fun s hs ↦ ?_) measurableSet_Ioc)
  have hs0 : g s ≠ 0 := hg_pos s (by rw [uIcc_of_le hu.1]; exact Ioc_subset_Icc_self hs)
  dsimp only
  rw [rightFluxKernel_apply]
  field_simp [hs0]

private lemma continuousOn_div_neg_rightFluxSol (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    (c : ℝ) {a b : ℝ} (hsub : Icc a b ⊆ Ioo β 1) :
    ContinuousOn (fun s ↦ diffusivity P s / (-rightFluxSol P g β c s)) (Icc a b) := by
  have hsub01 : Icc a b ⊆ Icc (0 : ℝ) 1 :=
    hsub.trans (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left
      (hord.1.trans (hord.2.1.trans hord.2.2.1)).le))
  have hsubβ1 : Icc a b ⊆ Icc β 1 := hsub.trans Ioo_subset_Icc_self
  exact ((continuousOn_diffusivity hR.1).mono hsub01).div
    ((continuousOn_rightFluxSol hR hord hP hG c).neg.mono hsubβ1)
    fun s hs ↦ neg_ne_zero.mpr (rightFluxSol_neg hR hord hP hG c s (hsub hs)).ne

theorem continuousOn_rightTravelTime (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    (c : ℝ) : ContinuousOn (rightTravelTime P g β c) (Ico β 1) := by
  intro u hu
  have hu' : (u + 1) / 2 ∈ Ico β 1 := ⟨by linarith [hu.1, hu.2], by linarith [hu.2]⟩
  have hint := intervalIntegrable_div_neg_rightFluxSol hR hord hP hG c hu'
  have hcont_seg : ContinuousOn (rightTravelTime P g β c) (Icc β ((u + 1) / 2)) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval' hint
      (left_mem_uIcc (a := β) (b := (u + 1) / 2))
    rwa [uIcc_of_le hu'.1] at hprim
  have hnhds : Icc β ((u + 1) / 2) ∈ 𝓝[Ico β 1] u := by
    refine Metric.mem_nhdsWithin_iff.mpr ⟨(u + 1) / 2 - u, by linarith [hu.2], fun v hv ↦ ?_⟩
    have hv1 := hv.1
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hv1
    exact ⟨hv.2.1, by linarith [hv1.2]⟩
  exact (hcont_seg u ⟨hu.1, by linarith [hu.2]⟩).mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hnhds))

theorem strictMonoOn_rightTravelTime (hR : IsConditionR P g)
    (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β) (hG : IsConditionG g γ)
    (c : ℝ) : StrictMonoOn (rightTravelTime P g β c) (Ico β 1) := by
  intro u hu v hv huv
  let F : ℝ → ℝ := fun s ↦ diffusivity P s / (-rightFluxSol P g β c s)
  let m : ℝ := (u + v) / 2
  have hm_gt : u < m := by dsimp [m]; linarith
  have hm_lt : m < v := by dsimp [m]; linarith
  have hm_mem : m ∈ Ioo β 1 := ⟨hu.1.trans_lt hm_gt, hm_lt.trans hv.2⟩
  have hi_u := intervalIntegrable_div_neg_rightFluxSol hR hord hP hG c hu
  have hi_m := intervalIntegrable_div_neg_rightFluxSol hR hord hP hG c (Ioo_subset_Ico_self hm_mem)
  have hi_v := intervalIntegrable_div_neg_rightFluxSol hR hord hP hG c hv
  have hi_uv : IntervalIntegrable F volume u v := hi_u.symm.trans hi_v
  have hi_um : IntervalIntegrable F volume u m := hi_u.symm.trans hi_m
  have hi_mv : IntervalIntegrable F volume m v := hi_m.symm.trans hi_v
  have hsub : rightTravelTime P g β c v - rightTravelTime P g β c u =
      (∫ s in u..m, F s) + (∫ s in m..v, F s) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals hi_u hi_uv
    have h2 := intervalIntegral.integral_add_adjacent_intervals hi_um hi_mv
    change (∫ s in β..v, F s) - ∫ s in β..u, F s = (∫ s in u..m, F s) + ∫ s in m..v, F s
    dsimp only [F] at h1 h2 ⊢
    linarith
  have hnn : 0 ≤ ∫ s in u..m, F s := by
    refine intervalIntegral.integral_nonneg hm_gt.le fun s hs ↦ ?_
    rcases (hu.1.trans hs.1).eq_or_lt with hβs | hβs
    · have hD0 : diffusivity P s = 0 := by
        rw [← hβs]
        exact diffusivity_beta_eq_zero hR.1 hord.1 (hord.2.1.trans hord.2.2.1) hord.2.2.2 hP
      dsimp only [F]; rw [hD0, zero_div]
    · have hs_Ioo : s ∈ Ioo β 1 := ⟨hβs, hs.2.trans_lt hm_mem.2⟩
      exact div_nonneg (hP.1 s (Or.inr hs_Ioo)).le
        (neg_pos.mpr (rightFluxSol_neg hR hord hP hG c s hs_Ioo)).le
  have hcont_mv : ContinuousOn F (Icc m v) :=
    continuousOn_div_neg_rightFluxSol hR hord hP hG c fun s hs ↦
      ⟨hm_mem.1.trans_le hs.1, hs.2.trans_lt hv.2⟩
  obtain ⟨s₀, hs₀, hs₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨m, left_mem_Icc.mpr hm_lt.le⟩
    hcont_mv
  have hs₀_Ioo : s₀ ∈ Ioo β 1 := ⟨hm_mem.1.trans_le hs₀.1, hs₀.2.trans_lt hv.2⟩
  have hFs₀_pos : 0 < F s₀ :=
    div_pos (hP.1 s₀ (Or.inr hs₀_Ioo)) (neg_pos.mpr (rightFluxSol_neg hR hord hP hG c s₀ hs₀_Ioo))
  have hpos : 0 < ∫ s in m..v, F s := by
    have hle := intervalIntegral.integral_mono_on hm_lt.le intervalIntegrable_const hi_mv
      fun s hs ↦ hs₀_min hs
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    exact (mul_pos (sub_pos.mpr hm_lt) hFs₀_pos).trans_le hle
  linarith

theorem rightTravelTime_pos (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) (c : ℝ) {u : ℝ} (hu : u ∈ Ioo β 1) :
    0 < rightTravelTime P g β c u := by
  rw [← rightTravelTime_beta P g β c]
  exact strictMonoOn_rightTravelTime hR hord hP hG c (left_mem_Ico.mpr hord.2.2.2)
    (Ioo_subset_Ico_self hu) hu.1

theorem rightTravelTime_nonneg (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) (c : ℝ) {u : ℝ} (hu : u ∈ Ico β 1) :
    0 ≤ rightTravelTime P g β c u := by
  rw [← rightTravelTime_beta P g β c]
  exact (strictMonoOn_rightTravelTime hR hord hP hG c).monotoneOn
    (left_mem_Ico.mpr hord.2.2.2) hu hu.1

theorem hasDerivAt_rightTravelTime (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hP : IsConditionP P α β) (hG : IsConditionG g γ) (c : ℝ) {u : ℝ} (hu : u ∈ Ioo β 1) :
    HasDerivAt (rightTravelTime P g β c) (diffusivity P u / (-rightFluxSol P g β c u)) u := by
  have hint := intervalIntegrable_div_neg_rightFluxSol hR hord hP hG c (Ioo_subset_Ico_self hu)
  have hsub : Icc ((β + u) / 2) ((u + 1) / 2) ⊆ Ioo β 1 := fun s hs ↦
    ⟨by linarith [hu.1, hs.1], by linarith [hu.2, hs.2]⟩
  have hcont_on := continuousOn_div_neg_rightFluxSol hR hord hP hG c hsub
  have hu_mem : u ∈ Ioo ((β + u) / 2) ((u + 1) / 2) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hcont_at : ∀ x ∈ Ioo ((β + u) / 2) ((u + 1) / 2),
      ContinuousAt (fun s ↦ diffusivity P s / (-rightFluxSol P g β c s)) x := fun x hx ↦
    hcont_on.continuousAt (Icc_mem_nhds hx.1 hx.2)
  exact intervalIntegral.integral_hasDerivAt_right hint
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hcont_at u hu_mem) (hcont_at u hu_mem)

end TravelTime

section CanonicalProfile

variable {P g : ℝ → ℝ} {α γ β c : ℝ}

/-- Canonical regular semi-wavefront profile from $1$ to $\beta$ on $(-\infty, 0)$, obtained by
inverting the singular travel-time integral `rightTravelTime` and padding with $1$ when $1$ is
attained in finite travel time, and $\beta$ for $\xi \ge 0$. -/
def rightSemiWavefrontProfile (P g : ℝ → ℝ) (β c ξ : ℝ) : ℝ := by
  classical
  exact if ξ < 0 then
    if ∃ u ∈ Ico β 1, -ξ < rightTravelTime P g β c u then
      sSup {u ∈ Ico β 1 | rightTravelTime P g β c u ≤ -ξ}
    else 1
  else β

theorem rightSemiWavefrontProfile_def (P g : ℝ → ℝ) (β c : ℝ) :
    rightSemiWavefrontProfile P g β c = fun ξ ↦ by
      classical
      exact if ξ < 0 then
        if ∃ u ∈ Ico β 1, -ξ < rightTravelTime P g β c u then
          sSup {u ∈ Ico β 1 | rightTravelTime P g β c u ≤ -ξ}
        else 1
      else β := by rfl

/-- Open active domain in $(-\infty, 0)$ where `rightSemiWavefrontProfile` takes values strictly
below $1$. -/
def rightActiveDomain (P g : ℝ → ℝ) (β c : ℝ) : Set ℝ :=
  {ξ : ℝ | ξ < 0 ∧ ∃ u ∈ Ico β 1, -ξ < rightTravelTime P g β c u}

theorem rightActiveDomain_def (P g : ℝ → ℝ) (β c : ℝ) :
    rightActiveDomain P g β c =
      {ξ : ℝ | ξ < 0 ∧ ∃ u ∈ Ico β 1, -ξ < rightTravelTime P g β c u} := by rfl

@[simp, grind =] theorem mem_rightActiveDomain_iff {P g : ℝ → ℝ} {β c ξ : ℝ} :
    ξ ∈ rightActiveDomain P g β c ↔ ξ < 0 ∧ ∃ u ∈ Ico β 1, -ξ < rightTravelTime P g β c u :=
  Iff.rfl

theorem isOpen_rightActiveDomain : IsOpen (rightActiveDomain P g β c) := by
  rw [isOpen_iff_mem_nhds]
  intro ξ ⟨hξ_neg, u, hu, hu_gt⟩
  have hlo : -rightTravelTime P g β c u < ξ := by linarith
  refine mem_of_superset (Ioo_mem_nhds hlo hξ_neg) fun η hη ↦ ?_
  exact ⟨hη.2, u, hu, by linarith [hη.1]⟩

theorem rightSemiWavefrontProfile_mem_and_travelTime
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β)
    (hG : IsConditionG g γ) (c : ℝ) {ξ : ℝ} (hξ : ξ < 0)
    (hex : ∃ u ∈ Ico β 1, -ξ < rightTravelTime P g β c u) :
    rightSemiWavefrontProfile P g β c ξ ∈ Ioo β 1 ∧
      rightTravelTime P g β c (rightSemiWavefrontProfile P g β c ξ) = -ξ := by
  obtain ⟨u, hu, hu_gt⟩ := hex
  let T := rightTravelTime P g β c
  have hT_cont := continuousOn_rightTravelTime hR hord hP hG c
  have hT_mono := strictMonoOn_rightTravelTime hR hord hP hG c
  have hTβ : T β = 0 := rightTravelTime_beta P g β c
  have hmem_T : -ξ ∈ Icc (T β) (T u) := ⟨by linarith, hu_gt.le⟩
  obtain ⟨v, hv_Icc, hv_eq⟩ :=
    intermediate_value_Icc hu.1 (hT_cont.mono (Icc_subset_Ico_right hu.2)) hmem_T
  have hv_Ioo : v ∈ Ioo β 1 := by
    have hv_gt_β : β < v := by
      rcases hv_Icc.1.eq_or_lt with rfl | hlt
      · linarith
      · exact hlt
    exact ⟨hv_gt_β, hv_Icc.2.trans_lt hu.2⟩
  have hset_eq : {w ∈ Ico β 1 | T w ≤ -ξ} = Icc β v := by
    ext w
    refine ⟨fun ⟨hw, hw_le⟩ ↦ ⟨hw.1, ?_⟩, fun hw ↦ ⟨⟨hw.1, hw.2.trans_lt hv_Ioo.2⟩, ?_⟩⟩
    · exact (hT_mono.le_iff_le hw (Ioo_subset_Ico_self hv_Ioo)).mp (hw_le.trans hv_eq.symm.le)
    · exact (hT_mono.monotoneOn ⟨hw.1, hw.2.trans_lt hv_Ioo.2⟩
        (Ioo_subset_Ico_self hv_Ioo) hw.2).trans hv_eq.le
  have hval : rightSemiWavefrontProfile P g β c ξ = v := by
    classical
    rw [rightSemiWavefrontProfile_def]
    dsimp only
    split_ifs with h2
    · change sSup {w ∈ Ico β 1 | T w ≤ -ξ} = v
      rw [hset_eq, csSup_Icc hv_Ioo.1.le]
    · exact absurd ⟨u, hu, hu_gt⟩ h2
  rw [hval]
  exact ⟨hv_Ioo, hv_eq⟩

theorem rightSemiWavefrontProfile_eq_one_of_not_ex
    {ξ : ℝ} (hξ : ξ < 0) (hnex : ¬ ∃ u ∈ Ico β 1, -ξ < rightTravelTime P g β c u) :
    rightSemiWavefrontProfile P g β c ξ = 1 := by
  classical
  rw [rightSemiWavefrontProfile_def]
  dsimp only
  split_ifs
  rfl

theorem rightSemiWavefrontProfile_mem_Ioc
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β)
    (hG : IsConditionG g γ) (c : ℝ) {ξ : ℝ} (hξ : ξ < 0) :
    rightSemiWavefrontProfile P g β c ξ ∈ Ioc β 1 := by
  by_cases hex : ∃ u ∈ Ico β 1, -ξ < rightTravelTime P g β c u
  · exact Ioo_subset_Ioc_self
      (rightSemiWavefrontProfile_mem_and_travelTime hR hord hP hG c hξ hex).1
  · rw [rightSemiWavefrontProfile_eq_one_of_not_ex hξ hex]
    exact ⟨hord.2.2.2, le_rfl⟩

theorem antitoneOn_rightSemiWavefrontProfile
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β)
    (hG : IsConditionG g γ) (c : ℝ) :
    AntitoneOn (rightSemiWavefrontProfile P g β c) (Iio 0) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ hle
  by_cases hex₁ : ∃ u ∈ Ico β 1, -ξ₁ < rightTravelTime P g β c u
  · have hm₁ := rightSemiWavefrontProfile_mem_and_travelTime hR hord hP hG c hξ₁ hex₁
    obtain ⟨u, hu, hu₁⟩ := hex₁
    have hex₂ : ∃ v ∈ Ico β 1, -ξ₂ < rightTravelTime P g β c v := ⟨u, hu, by linarith⟩
    have hm₂ := rightSemiWavefrontProfile_mem_and_travelTime hR hord hP hG c hξ₂ hex₂
    exact (strictMonoOn_rightTravelTime hR hord hP hG c).le_iff_le
      (Ioo_subset_Ico_self hm₂.1) (Ioo_subset_Ico_self hm₁.1) |>.mp (by linarith [hm₁.2, hm₂.2])
  · rw [rightSemiWavefrontProfile_eq_one_of_not_ex hξ₁ hex₁]
    exact (rightSemiWavefrontProfile_mem_Ioc hR hord hP hG c hξ₂).2

theorem tendsto_rightSemiWavefrontProfile_nhdsLT_zero
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β)
    (hG : IsConditionG g γ) (c : ℝ) :
    Tendsto (rightSemiWavefrontProfile P g β c) (𝓝[<] 0) (𝓝 β) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let u : ℝ := min (β + ε / 2) ((β + 1) / 2)
  have hu_Ioo : u ∈ Ioo β 1 :=
    ⟨lt_min (by linarith) (by linarith [hord.2.2.2]),
      (min_le_right _ _).trans_lt (by linarith [hord.2.2.2])⟩
  have hTu_pos := rightTravelTime_pos hR hord hP hG c hu_Ioo
  refine ⟨rightTravelTime P g β c u, hTu_pos, fun ξ hξ hdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_neg hξ] at hdist
  have hex : ∃ v ∈ Ico β 1, -ξ < rightTravelTime P g β c v :=
    ⟨u, Ioo_subset_Ico_self hu_Ioo, hdist⟩
  have hm := rightSemiWavefrontProfile_mem_and_travelTime hR hord hP hG c hξ hex
  have hlt_u : rightSemiWavefrontProfile P g β c ξ < u :=
    (strictMonoOn_rightTravelTime hR hord hP hG c).lt_iff_lt
      (Ioo_subset_Ico_self hm.1) (Ioo_subset_Ico_self hu_Ioo) |>.mp (by linarith [hm.2])
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hm.1.1)]
  linarith [hlt_u, min_le_left (β + ε / 2) ((β + 1) / 2)]

theorem tendsto_rightSemiWavefrontProfile_atBot
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β)
    (hG : IsConditionG g γ) (c : ℝ) :
    Tendsto (rightSemiWavefrontProfile P g β c) atBot (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_atBot]
  let u : ℝ := max (1 - ε / 2) ((β + 1) / 2)
  have hu_Ioo : u ∈ Ioo β 1 :=
    ⟨(by linarith [hord.2.2.2] : β < (β + 1) / 2).trans_le (le_max_right _ _),
      max_lt (by linarith) (by linarith [hord.2.2.2])⟩
  have hTu_pos := rightTravelTime_pos hR hord hP hG c hu_Ioo
  refine ⟨-(rightTravelTime P g β c u + 1), fun ξ hξ ↦ ?_⟩
  have hξ_neg : ξ < 0 := by linarith
  have hle1 := (rightSemiWavefrontProfile_mem_Ioc hR hord hP hG c hξ_neg).2
  have hu_le : u ≤ rightSemiWavefrontProfile P g β c ξ := by
    by_cases hex : ∃ v ∈ Ico β 1, -ξ < rightTravelTime P g β c v
    · have hm := rightSemiWavefrontProfile_mem_and_travelTime hR hord hP hG c hξ_neg hex
      exact ((strictMonoOn_rightTravelTime hR hord hP hG c).le_iff_le
        (Ioo_subset_Ico_self hu_Ioo) (Ioo_subset_Ico_self hm.1)).mp (by linarith [hm.2])
    · rw [rightSemiWavefrontProfile_eq_one_of_not_ex hξ_neg hex]
      exact hu_Ioo.2.le
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle1)]
  linarith [le_max_left (1 - ε / 2) ((β + 1) / 2)]

theorem continuousOn_rightSemiWavefrontProfile
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β)
    (hG : IsConditionG g γ) (c : ℝ) :
    ContinuousOn (rightSemiWavefrontProfile P g β c) (Iio 0) := by
  let φ₀ := rightSemiWavefrontProfile P g β c
  let T := rightTravelTime P g β c
  have hT_mono := strictMonoOn_rightTravelTime hR hord hP hG c
  intro ξ hξ
  refine (continuousWithinAt_iff_continuousAt (isOpen_Iio.mem_nhds hξ)).mpr ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  by_cases hex : ∃ u ∈ Ico β 1, -ξ < T u
  · have hm := rightSemiWavefrontProfile_mem_and_travelTime hR hord hP hG c hξ hex
    let u₁ : ℝ := max β (φ₀ ξ - ε / 2)
    let u₂ : ℝ := min 1 (φ₀ ξ + ε / 2)
    let v₁ : ℝ := (u₁ + φ₀ ξ) / 2
    let v₂ : ℝ := (φ₀ ξ + u₂) / 2
    have h1 : u₁ < φ₀ ξ := max_lt hm.1.1 (by linarith)
    have h2 : φ₀ ξ < u₂ := lt_min hm.1.2 (by linarith)
    have hv₁_lt : v₁ < φ₀ ξ := by dsimp [v₁]; linarith
    have hv₂_gt : φ₀ ξ < v₂ := by dsimp [v₂]; linarith
    have hv₁_Ioo : v₁ ∈ Ioo β 1 :=
      ⟨by dsimp [v₁]; linarith [le_max_left β (φ₀ ξ - ε / 2)], hv₁_lt.trans hm.1.2⟩
    have hv₂_Ioo : v₂ ∈ Ioo β 1 :=
      ⟨hm.1.1.trans hv₂_gt, by dsimp [v₂]; linarith [min_le_left 1 (φ₀ ξ + ε / 2)]⟩
    have hT1 : T v₁ < -ξ := by
      rw [← hm.2]
      exact hT_mono (Ioo_subset_Ico_self hv₁_Ioo) (Ioo_subset_Ico_self hm.1) hv₁_lt
    have hT2 : -ξ < T v₂ := by
      rw [← hm.2]
      exact hT_mono (Ioo_subset_Ico_self hm.1) (Ioo_subset_Ico_self hv₂_Ioo) hv₂_gt
    have hTv₁_pos := rightTravelTime_pos hR hord hP hG c hv₁_Ioo
    refine ⟨min (-ξ - T v₁) (T v₂ + ξ), lt_min (by linarith) (by linarith), fun η hη ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hη
    have hη_neg : η < 0 := by linarith [min_le_left (-ξ - T v₁) (T v₂ + ξ), hTv₁_pos]
    have hη_gt : T v₁ < -η := by linarith [min_le_left (-ξ - T v₁) (T v₂ + ξ)]
    have hη_lt : -η < T v₂ := by linarith [min_le_right (-ξ - T v₁) (T v₂ + ξ)]
    have hm_η := rightSemiWavefrontProfile_mem_and_travelTime hR hord hP hG c hη_neg
      ⟨v₂, Ioo_subset_Ico_self hv₂_Ioo, hη_lt⟩
    have h_lo : v₁ < φ₀ η :=
      (hT_mono.lt_iff_lt (Ioo_subset_Ico_self hv₁_Ioo) (Ioo_subset_Ico_self hm_η.1)).mp
        (hm_η.2.symm ▸ hη_gt)
    have h_hi : φ₀ η < v₂ :=
      (hT_mono.lt_iff_lt (Ioo_subset_Ico_self hm_η.1) (Ioo_subset_Ico_self hv₂_Ioo)).mp
        (hm_η.2.symm ▸ hη_lt)
    have h_lo' : φ₀ ξ - ε < φ₀ η := by
      have : φ₀ ξ - ε / 2 ≤ u₁ := le_max_right _ _
      dsimp [v₁] at h_lo; linarith
    have h_hi' : φ₀ η < φ₀ ξ + ε := by
      have : u₂ ≤ φ₀ ξ + ε / 2 := min_le_right _ _
      dsimp [v₂] at h_hi; linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · let u : ℝ := max (1 - ε / 2) ((β + 1) / 2)
    have hu_Ioo : u ∈ Ioo β 1 :=
      ⟨(by linarith [hord.2.2.2] : β < (β + 1) / 2).trans_le (le_max_right _ _),
        max_lt (by linarith) (by linarith [hord.2.2.2])⟩
    let v : ℝ := (u + 1) / 2
    have hv_Ioo : v ∈ Ioo β 1 :=
      ⟨hu_Ioo.1.trans (by dsimp [v]; linarith [hu_Ioo.2]), by dsimp [v]; linarith [hu_Ioo.2]⟩
    have hTuv := hT_mono (Ioo_subset_Ico_self hu_Ioo) (Ioo_subset_Ico_self hv_Ioo)
      (by dsimp [v]; linarith [hu_Ioo.2])
    have hTv_le : T v ≤ -ξ := not_lt.mp fun hlt ↦ hex ⟨v, Ioo_subset_Ico_self hv_Ioo, hlt⟩
    have hTu_pos := rightTravelTime_pos hR hord hP hG c hu_Ioo
    refine ⟨-ξ - T u, by linarith, fun η hη ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hη
    have hη_neg : η < 0 := by linarith
    have hTu_lt : T u < -η := by linarith
    have h1 : φ₀ ξ = 1 := rightSemiWavefrontProfile_eq_one_of_not_ex hξ hex
    have hle1 := (rightSemiWavefrontProfile_mem_Ioc hR hord hP hG c hη_neg).2
    have hu_le : u ≤ φ₀ η := by
      by_cases hex_η : ∃ w ∈ Ico β 1, -η < T w
      · have hm_η := rightSemiWavefrontProfile_mem_and_travelTime hR hord hP hG c hη_neg hex_η
        exact (hT_mono.le_iff_le (Ioo_subset_Ico_self hu_Ioo)
          (Ioo_subset_Ico_self hm_η.1)).mp (hm_η.2.symm ▸ hTu_lt.le)
      · change u ≤ rightSemiWavefrontProfile P g β c η
        rw [rightSemiWavefrontProfile_eq_one_of_not_ex hη_neg hex_η]
        exact hu_Ioo.2.le
    change dist (φ₀ η) (φ₀ ξ) < ε
    rw [h1, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle1)]
    linarith [le_max_left (1 - ε / 2) ((β + 1) / 2)]

theorem hasDerivAt_rightSemiWavefrontProfile_active
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β)
    (hG : IsConditionG g γ) (c : ℝ) {ξ : ℝ} (hξ : ξ ∈ rightActiveDomain P g β c) :
    HasDerivAt (rightSemiWavefrontProfile P g β c)
      (rightFluxSol P g β c (rightSemiWavefrontProfile P g β c ξ) /
        diffusivity P (rightSemiWavefrontProfile P g β c ξ)) ξ ∧
    HasDerivAt (P ∘ rightSemiWavefrontProfile P g β c)
      (rightFluxSol P g β c (rightSemiWavefrontProfile P g β c ξ)) ξ ∧
    HasDerivAt (fun η ↦ rightFluxSol P g β c (rightSemiWavefrontProfile P g β c η) +
        c * rightSemiWavefrontProfile P g β c η)
      (-g (rightSemiWavefrontProfile P g β c ξ)) ξ := by
  let φ₀ := rightSemiWavefrontProfile P g β c
  let z := rightFluxSol P g β c
  let T := rightTravelTime P g β c
  have hm := rightSemiWavefrontProfile_mem_and_travelTime hR hord hP hG c hξ.1 hξ.2
  have hD_pos : 0 < diffusivity P (φ₀ ξ) := hP.1 (φ₀ ξ) (Or.inr hm.1)
  have hz_neg : z (φ₀ ξ) < 0 := rightFluxSol_neg hR hord hP hG c (φ₀ ξ) hm.1
  have hT_deriv : HasDerivAt T (diffusivity P (φ₀ ξ) / (-z (φ₀ ξ))) (φ₀ ξ) :=
    hasDerivAt_rightTravelTime hR hord hP hG c hm.1
  have hT_ne : diffusivity P (φ₀ ξ) / (-z (φ₀ ξ)) ≠ 0 :=
    div_ne_zero hD_pos.ne' (neg_ne_zero.mpr hz_neg.ne)
  have hφ_cont : ContinuousAt φ₀ ξ :=
    (continuousOn_rightSemiWavefrontProfile hR hord hP hG c).continuousAt
      (isOpen_Iio.mem_nhds hξ.1)
  have hcomp_eq : T ∘ φ₀ =ᶠ[𝓝 ξ] fun η ↦ -η := by
    filter_upwards [isOpen_rightActiveDomain.mem_nhds hξ] with η hη
    exact (rightSemiWavefrontProfile_mem_and_travelTime hR hord hP hG c hη.1 hη.2).2
  have hφ_deriv0 := HasDerivAt.of_comp_left hφ_cont hT_deriv (hasDerivAt_neg ξ) hT_ne hcomp_eq
  have hslope_eq : (-1 : ℝ) / (diffusivity P (φ₀ ξ) / (-z (φ₀ ξ))) =
      z (φ₀ ξ) / diffusivity P (φ₀ ξ) := by
    field_simp [hD_pos.ne', hz_neg.ne]
  have hφ_deriv : HasDerivAt φ₀ (z (φ₀ ξ) / diffusivity P (φ₀ ξ)) ξ :=
    hφ_deriv0.congr_deriv hslope_eq
  have hP_deriv : HasDerivAt P (diffusivity P (φ₀ ξ)) (φ₀ ξ) :=
    hasDerivAt_potential_of_mem_Ioo hR.1
      ⟨(hord.1.trans (hord.2.1.trans hord.2.2.1)).trans hm.1.1, hm.1.2⟩
  have hPφ_deriv : HasDerivAt (P ∘ φ₀) (z (φ₀ ξ)) ξ := by
    refine (hP_deriv.comp ξ hφ_deriv).congr_deriv ?_
    change diffusivity P (φ₀ ξ) * (z (φ₀ ξ) / diffusivity P (φ₀ ξ)) = z (φ₀ ξ)
    field_simp [hD_pos.ne']
  have hz_deriv : HasDerivAt z (-c - diffusivity P (φ₀ ξ) * g (φ₀ ξ) / z (φ₀ ξ)) (φ₀ ξ) :=
    hasDerivAt_rightFluxSol hR hord hP hG c hm.1
  have hzφ_deriv : HasDerivAt (fun η ↦ z (φ₀ η) + c * φ₀ η) (-g (φ₀ ξ)) ξ := by
    refine ((hz_deriv.comp ξ hφ_deriv).fun_add
      ((hasDerivAt_const ξ c).fun_mul hφ_deriv)).congr_deriv ?_
    change (-c - diffusivity P (φ₀ ξ) * g (φ₀ ξ) / z (φ₀ ξ)) *
        (z (φ₀ ξ) / diffusivity P (φ₀ ξ)) + (0 * φ₀ ξ + c * (z (φ₀ ξ) / diffusivity P (φ₀ ξ))) =
        -g (φ₀ ξ)
    field_simp [hD_pos.ne', hz_neg.ne]
    ring
  exact ⟨hφ_deriv, hPφ_deriv, hzφ_deriv⟩

theorem intervalIntegral_active_ibp
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β) (hP : IsConditionP P α β)
    (hG : IsConditionG g γ) (c : ℝ) {ψ : ℝ → ℝ} (hψd : ContDiff ℝ ∞ ψ)
    {c₁ d₁ : ℝ} (hcd : c₁ ≤ d₁) (hsub : Icc c₁ d₁ ⊆ rightActiveDomain P g β c) :
    ∫ x in c₁..d₁, (P (rightSemiWavefrontProfile P g β c x) * iteratedDeriv 2 ψ x -
        c * rightSemiWavefrontProfile P g β c x * deriv ψ x +
        g (rightSemiWavefrontProfile P g β c x) * ψ x) =
      (P (rightSemiWavefrontProfile P g β c d₁) * deriv ψ d₁ -
          P (rightSemiWavefrontProfile P g β c c₁) * deriv ψ c₁) -
        ((rightFluxSol P g β c (rightSemiWavefrontProfile P g β c d₁) +
            c * rightSemiWavefrontProfile P g β c d₁) * ψ d₁ -
          (rightFluxSol P g β c (rightSemiWavefrontProfile P g β c c₁) +
            c * rightSemiWavefrontProfile P g β c c₁) * ψ c₁) := by
  let φ₀ := rightSemiWavefrontProfile P g β c
  let z := rightFluxSol P g β c
  have hsub_Iio : Icc c₁ d₁ ⊆ Iio 0 := fun x hx ↦ (hsub hx).1
  have hφ_cont : ContinuousOn φ₀ (Icc c₁ d₁) :=
    (continuousOn_rightSemiWavefrontProfile hR hord hP hG c).mono hsub_Iio
  have hφ_Icc : ∀ x ∈ Icc c₁ d₁, φ₀ x ∈ Icc β 1 := fun x hx ↦
    Ioo_subset_Icc_self (rightSemiWavefrontProfile_mem_and_travelTime hR hord hP hG c
      (hsub hx).1 (hsub hx).2).1
  have hφ_Icc01 : ∀ x ∈ Icc c₁ d₁, φ₀ x ∈ Icc (0 : ℝ) 1 := fun x hx ↦
    ⟨(hord.1.trans (hord.2.1.trans hord.2.2.1)).le.trans (hφ_Icc x hx).1, (hφ_Icc x hx).2⟩
  have hPφ_cont : ContinuousOn (P ∘ φ₀) (Icc c₁ d₁) := hR.1.continuousOn.comp hφ_cont hφ_Icc01
  have hzφ_cont : ContinuousOn (fun x ↦ z (φ₀ x)) (Icc c₁ d₁) :=
    (continuousOn_rightFluxSol hR hord hP hG c).comp hφ_cont hφ_Icc
  have hgφ_cont : ContinuousOn (fun x ↦ g (φ₀ x)) (Icc c₁ d₁) := hR.2.1.comp hφ_cont hφ_Icc01
  have hψ_d1 : ContDiff ℝ 1 ψ := hψd.of_le (by simp)
  have hψ'_d1 : ContDiff ℝ 1 (deriv ψ) := (contDiff_infty_iff_deriv.mp hψd).2.of_le (by simp)
  have hucc : [[c₁, d₁]] = Icc c₁ d₁ := uIcc_of_le hcd
  have hibp1 : ∫ x in c₁..d₁, (z (φ₀ x) * deriv ψ x + P (φ₀ x) * iteratedDeriv 2 ψ x) =
      P (φ₀ d₁) * deriv ψ d₁ - P (φ₀ c₁) * deriv ψ c₁ := by
    refine intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt (hucc ▸ hPφ_cont)
      hψ'_d1.continuous.continuousOn ?_ ?_ (hucc ▸ hzφ_cont).intervalIntegrable
      ((hψ'_d1.continuous_deriv le_rfl).congr (fun x ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_one])).continuousOn.intervalIntegrable
    · intro x hx
      have hx' : x ∈ Ioo c₁ d₁ := ⟨min_eq_left hcd ▸ hx.1, max_eq_right hcd ▸ hx.2⟩
      exact (hasDerivAt_rightSemiWavefrontProfile_active hR hord hP hG c
        (hsub (Ioo_subset_Icc_self hx'))).2.1
    · intro x _
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hψ'_d1.differentiable one_ne_zero).differentiableAt).hasDerivAt
  have hibp2 : ∫ x in c₁..d₁, (-g (φ₀ x) * ψ x + (z (φ₀ x) + c * φ₀ x) * deriv ψ x) =
      (z (φ₀ d₁) + c * φ₀ d₁) * ψ d₁ - (z (φ₀ c₁) + c * φ₀ c₁) * ψ c₁ := by
    refine intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
      (hucc ▸ (hzφ_cont.add (continuousOn_const.mul hφ_cont)))
      hψ_d1.continuous.continuousOn ?_ ?_ (hucc ▸ hgφ_cont.neg).intervalIntegrable
      (hψ_d1.continuous_deriv le_rfl).continuousOn.intervalIntegrable
    · intro x hx
      have hx' : x ∈ Ioo c₁ d₁ := ⟨min_eq_left hcd ▸ hx.1, max_eq_right hcd ▸ hx.2⟩
      exact (hasDerivAt_rightSemiWavefrontProfile_active hR hord hP hG c
        (hsub (Ioo_subset_Icc_self hx'))).2.2
    · intro x _
      exact ((hψ_d1.differentiable one_ne_zero).differentiableAt).hasDerivAt
  have hi1 : IntervalIntegrable (fun x ↦ z (φ₀ x) * deriv ψ x + P (φ₀ x) * iteratedDeriv 2 ψ x)
      volume c₁ d₁ :=
    ((hucc ▸ hzφ_cont).mul hψ'_d1.continuous.continuousOn).add
      ((hucc ▸ hPφ_cont).mul (hψ'_d1.continuous_deriv le_rfl |>.congr fun x ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_one]).continuousOn) |>.intervalIntegrable
  have hi2 : IntervalIntegrable (fun x ↦ -g (φ₀ x) * ψ x + (z (φ₀ x) + c * φ₀ x) * deriv ψ x)
      volume c₁ d₁ :=
    ((hucc ▸ hgφ_cont.neg).mul hψ_d1.continuous.continuousOn).add
      (((hucc ▸ (hzφ_cont.add (continuousOn_const.mul hφ_cont))).mul
        (hψ_d1.continuous_deriv le_rfl).continuousOn)) |>.intervalIntegrable
  have hdiff := intervalIntegral.integral_sub hi1 hi2
  have hcongr : ∫ x in c₁..d₁, ((z (φ₀ x) * deriv ψ x + P (φ₀ x) * iteratedDeriv 2 ψ x) -
        (-g (φ₀ x) * ψ x + (z (φ₀ x) + c * φ₀ x) * deriv ψ x)) =
      ∫ x in c₁..d₁, (P (φ₀ x) * iteratedDeriv 2 ψ x - c * φ₀ x * deriv ψ x + g (φ₀ x) * ψ x) :=
    intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [← hcongr, hdiff, hibp1, hibp2]

theorem intervalIntegral_const_one_ibp
    (hG : IsConditionG g γ) (c : ℝ) {ψ : ℝ → ℝ} (hψd : ContDiff ℝ ∞ ψ)
    {c₁ d₁ : ℝ} (hcd : c₁ ≤ d₁)
    (hconst : ∀ x ∈ Icc c₁ d₁, rightSemiWavefrontProfile P g β c x = 1) :
    ∫ x in c₁..d₁, (P (rightSemiWavefrontProfile P g β c x) * iteratedDeriv 2 ψ x -
        c * rightSemiWavefrontProfile P g β c x * deriv ψ x +
        g (rightSemiWavefrontProfile P g β c x) * ψ x) =
      (P 1 * deriv ψ d₁ - P 1 * deriv ψ c₁) - (c * ψ d₁ - c * ψ c₁) := by
  have hψ_d1 : ContDiff ℝ 1 ψ := hψd.of_le (by simp)
  have hψ'_d1 : ContDiff ℝ 1 (deriv ψ) := (contDiff_infty_iff_deriv.mp hψd).2.of_le (by simp)
  have hcongr : ∫ x in c₁..d₁, (P (rightSemiWavefrontProfile P g β c x) * iteratedDeriv 2 ψ x -
        c * rightSemiWavefrontProfile P g β c x * deriv ψ x +
        g (rightSemiWavefrontProfile P g β c x) * ψ x) =
      ∫ x in c₁..d₁, (P 1 * deriv (deriv ψ) x - c * deriv ψ x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hcd] at hx
    rw [hconst x hx, hG.2.1, zero_mul, add_zero, iteratedDeriv_succ, iteratedDeriv_one]
    ring
  have h1 : IntervalIntegrable (fun x ↦ P 1 * deriv (deriv ψ) x) volume c₁ d₁ :=
    (continuous_const.mul (hψ'_d1.continuous_deriv le_rfl)).continuousOn.intervalIntegrable
  have h2 : IntervalIntegrable (fun x ↦ c * deriv ψ x) volume c₁ d₁ :=
    (continuous_const.mul (hψ_d1.continuous_deriv le_rfl)).continuousOn.intervalIntegrable
  have hint1 : ∫ x in c₁..d₁, P 1 * deriv (deriv ψ) x = P 1 * deriv ψ d₁ - P 1 * deriv ψ c₁ := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_deriv_eq_sub
      (fun x _ ↦ (hψ'_d1.differentiable one_ne_zero).differentiableAt)
      ((hψ'_d1.continuous_deriv le_rfl).intervalIntegrable c₁ d₁)]
    ring
  have hint2 : ∫ x in c₁..d₁, c * deriv ψ x = c * ψ d₁ - c * ψ c₁ := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_deriv_eq_sub
      (fun x _ ↦ (hψ_d1.differentiable one_ne_zero).differentiableAt)
      ((hψ_d1.continuous_deriv le_rfl).intervalIntegrable c₁ d₁)]
    ring
  rw [hcongr, intervalIntegral.integral_sub h1 h2, hint1, hint2]

end CanonicalProfile

end

end Papers.arxiv_2604_19595
