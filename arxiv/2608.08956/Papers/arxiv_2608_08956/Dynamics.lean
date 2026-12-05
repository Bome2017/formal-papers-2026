module

/- Source paper attribution (adapted work):
   Adapted from: George Adu-Boahen, Troy Day, Michael J. Plank, and Amy Hurford,
   "Regional factors determine the feasibility of an elimination strategy",
   arXiv:2608.08956v1, https://arxiv.org/abs/2608.08956v1. Copyright (c) 2026
   George Adu-Boahen, Troy Day, Michael J. Plank, and Amy Hurford, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2608_08956.Defs

import PaperLib.Optimization.Control.MaximumPrinciple.Basic
import PaperLib.Optimization.Control.MaximumPrinciple.NeedleVariation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Epidemic Trajectory Integral Characterization, Regularity, and Qualitative Invariants

Integral characterization, piecewise-`C¹` ↔ Carathéodory equivalence, subinterval `C¹` regularity,
strict positivity, invariant upper/lower bounds, monotonicity, and outbreak-cost identities for
George Adu-Boahen, Troy Day, Michael J. Plank, and Amy Hurford, *"Regional factors determine
the feasibility of an elimination strategy"* (`arXiv:2608.08956v1`,
`BMB-draft.tex`).

## Main declarations

- **Integral characterization, piecewise-`C¹` equivalence, and subinterval regularity**:
  `Papers.arxiv_2608_08956.integrableOn_epidemicRates`,
  `Papers.arxiv_2608_08956.isCaratheodoryEpidemicTrajectory_iff_integral`,
  `Papers.arxiv_2608_08956.isEpidemicTrajectory_iff_isCaratheodoryEpidemicTrajectory`,
  `Papers.arxiv_2608_08956.contDiffOn_of_isCaratheodoryEpidemicTrajectory_of_continuousOn`.
- **Positivity, invariant bounds, monotonicity, and outbreak cost**:
  `Papers.arxiv_2608_08956.susceptible_pos_of_isCaratheodoryEpidemicTrajectory`,
  `Papers.arxiv_2608_08956.travellerInfected_pos_of_isCaratheodoryEpidemicTrajectory`,
  `Papers.arxiv_2608_08956.travellerInfected_le_of_isCaratheodoryEpidemicTrajectory`,
  `Papers.arxiv_2608_08956.communityInfected_pos_of_isCaratheodoryEpidemicTrajectory`,
  `Papers.arxiv_2608_08956.communityInfected_ge_exp_of_isCaratheodoryEpidemicTrajectory`,
  `Papers.arxiv_2608_08956.strictAntiOn_susceptible_of_isCaratheodoryEpidemicTrajectory`,
  `Papers.arxiv_2608_08956.susceptible_le_initial_of_isCaratheodoryEpidemicTrajectory`,
  `Papers.arxiv_2608_08956.strictAntiOn_susceptible_add_communityInfected`,
  `Papers.arxiv_2608_08956.communityInfected_le_of_isCaratheodoryEpidemicTrajectory`,
  `Papers.arxiv_2608_08956.monotoneOn_communityResource`,
  `Papers.arxiv_2608_08956.communityResource_nonneg`,
  `Papers.arxiv_2608_08956.communityResource_le_of_isCaratheodoryEpidemicTrajectory`,
  `Papers.arxiv_2608_08956.strictMonoOn_communityResource_of_eq_max`,
  `Papers.arxiv_2608_08956.communityResource_terminal_ge_of_eq_max`,
  `Papers.arxiv_2608_08956.monotoneOn_travellerResource`,
  `Papers.arxiv_2608_08956.travellerResource_nonneg`,
  `Papers.arxiv_2608_08956.travellerResource_le_of_isCaratheodoryEpidemicTrajectory`,
  `Papers.arxiv_2608_08956.outbreakCost_eq_sub_susceptible`,
  `Papers.arxiv_2608_08956.outbreakCost_pos_of_isCaratheodoryEpidemicTrajectory`,
  `Papers.arxiv_2608_08956.outbreakCost_lt_initial_of_isCaratheodoryEpidemicTrajectory`.

## Source correspondence

Anchored to `BMB-draft.tex`:
- Section 2.1 (`\label{sec:epi}`, Equations `\label{mm1}`, `\label{mm2}`, `\label{mm}`, line 162,
  `\label{eq:U2-}`), Section 2.2 (`\label{sec:constraints}`, Equation `\label{rc2}`), and
  Section 2.3 (`\label{sec:cost}`, Equation `\label{obj}`):
  `Papers.arxiv_2608_08956.isCaratheodoryEpidemicTrajectory_iff_integral`,
  `Papers.arxiv_2608_08956.isEpidemicTrajectory_iff_isCaratheodoryEpidemicTrajectory`,
  `Papers.arxiv_2608_08956.contDiffOn_of_isCaratheodoryEpidemicTrajectory_of_continuousOn`,
  positivity, monotonicity, invariant bounds, and
  `Papers.arxiv_2608_08956.outbreakCost_eq_sub_susceptible`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2608_08956

/-! ### 1. Integral characterization, piecewise-`C¹` equivalence, and subinterval regularity -/

section IntegralAndEquivalence

private lemma integrableOn_of_ae_abs_le {g : ℝ → ℝ} {a b : ℝ} (C : ℝ)
    (hm : AEStronglyMeasurable g (volume.restrict (Icc a b)))
    (hb : ∀ᵐ t ∂volume.restrict (Icc a b), |g t| ≤ C) :
    IntegrableOn g (Icc a b) :=
  (integrableOn_const (C := max C 0) (hs := measure_Icc_lt_top.ne)).mono' hm
    (hb.mono fun _ ht ↦ by
      rw [Real.norm_eq_abs]
      exact ht.trans (le_max_left C 0))

private lemma integrableOn_mul_continuousOn_right {w f : ℝ → ℝ} {a b : ℝ}
    (hw : IntegrableOn w (Icc a b)) (hf : ContinuousOn f (Icc a b)) :
    IntegrableOn (fun t ↦ w t * f t) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine (hw.norm.mul_const (max M 0)).mono'
    (hw.aestronglyMeasurable.mul (hf.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

private lemma integrableOn_controls_of_measurableAdmissible {u₁max u₂max T : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂) :
    IntegrableOn u₁ (Icc 0 T) ∧ IntegrableOn u₂ (Icc 0 T) := by
  rw [isMeasurableAdmissibleControl_iff] at hu
  rcases hu with ⟨hm₁, hm₂, hb₁, hb₂⟩
  refine ⟨integrableOn_of_ae_abs_le u₁max hm₁ (hb₁.mono fun t ht ↦ ?_),
    integrableOn_of_ae_abs_le u₂max hm₂ (hb₂.mono fun t ht ↦ ?_)⟩
  · rw [abs_of_nonneg ht.1]; exact ht.2
  · rw [abs_of_nonneg ht.1]; exact ht.2

/-- Integrability on `[0, T]` of all five epidemic ODE and resource rates along continuous
`(S, I₁, I₂)` and measurable admissible `(u₁, u₂)`. -/
theorem integrableOn_epidemicRates (β μ θ p γ : ℝ) {u₁max u₂max T : ℝ}
    {u₁ u₂ S I₁ I₂ : ℝ → ℝ}
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hS : ContinuousOn S (Icc 0 T)) (hI₁ : ContinuousOn I₁ (Icc 0 T))
    (hI₂ : ContinuousOn I₂ (Icc 0 T)) :
    IntegrableOn (fun s ↦ susceptibleRate β (S s) (I₁ s) (I₂ s)) (Icc 0 T) ∧
      IntegrableOn (fun s ↦ communityInfectedRate β μ (S s) (I₁ s) (I₂ s) (u₁ s)) (Icc 0 T) ∧
      IntegrableOn (fun s ↦ travellerInfectedRate θ p γ (I₂ s) (u₂ s)) (Icc 0 T) ∧
      IntegrableOn (fun s ↦ communityResourceRate (I₁ s) (u₁ s)) (Icc 0 T) ∧
      IntegrableOn (fun s ↦ travellerResourceRate θ (u₂ s)) (Icc 0 T) := by
  obtain ⟨hu₁, hu₂⟩ := integrableOn_controls_of_measurableAdmissible hu
  have h_foi : ContinuousOn (fun s ↦ β * S s * (I₁ s + I₂ s)) (Icc 0 T) :=
    (continuousOn_const.mul hS).mul (hI₁.add hI₂)
  have h_s : IntegrableOn (fun s ↦ susceptibleRate β (S s) (I₁ s) (I₂ s)) (Icc 0 T) := by
    have hc : ContinuousOn (fun s ↦ susceptibleRate β (S s) (I₁ s) (I₂ s)) (Icc 0 T) := by
      simp only [susceptibleRate_apply]
      exact ((continuousOn_const (c := -β)).mul hS).mul (hI₁.add hI₂)
    exact hc.integrableOn_Icc
  have h_u₁I₁ : IntegrableOn (fun s ↦ communityResourceRate (I₁ s) (u₁ s)) (Icc 0 T) := by
    simpa only [communityResourceRate_apply] using integrableOn_mul_continuousOn_right hu₁ hI₁
  have h_i₁ : IntegrableOn
      (fun s ↦ communityInfectedRate β μ (S s) (I₁ s) (I₂ s) (u₁ s)) (Icc 0 T) := by
    have hμu₁ : IntegrableOn (fun s ↦ μ + u₁ s) (Icc 0 T) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).add hu₁
    have hrem := integrableOn_mul_continuousOn_right hμu₁ hI₁
    exact (h_foi.integrableOn_Icc.sub hrem).congr
      (Eventually.of_forall fun s ↦ by simp [communityInfectedRate_apply])
  have h_i₂ : IntegrableOn (fun s ↦ travellerInfectedRate θ p γ (I₂ s) (u₂ s)) (Icc 0 T) := by
    have h1 : IntegrableOn (fun s ↦ p * θ * (1 - u₂ s)) (Icc 0 T) :=
      (((integrableOn_const (C := 1) (hs := measure_Icc_lt_top.ne)).sub hu₂).const_mul
        (p * θ)).congr (Eventually.of_forall fun s ↦ rfl)
    have h2 : IntegrableOn (fun s ↦ γ * I₂ s) (Icc 0 T) :=
      (continuousOn_const.mul hI₂).integrableOn_Icc
    exact (h1.sub h2).congr (Eventually.of_forall fun s ↦ by simp [travellerInfectedRate_apply])
  have h_u₂ : IntegrableOn (fun s ↦ travellerResourceRate θ (u₂ s)) (Icc 0 T) :=
    (hu₂.const_mul θ).congr (Eventually.of_forall fun s ↦ by simp [travellerResourceRate_apply])
  exact ⟨h_s, h_i₁, h_i₂, h_u₁I₁, h_u₂⟩

/-- Integral-equation characterization of `Papers.arxiv_2608_08956.IsCaratheodoryEpidemicTrajectory`
on `[0, T]` for `0 ≤ T` and any measurable admissible control pair `(u₁, u₂)`. -/
theorem isCaratheodoryEpidemicTrajectory_iff_integral
    {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (hT : 0 ≤ T) (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂) :
    IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂ ↔
      ContinuousOn S (Icc 0 T) ∧ ContinuousOn I₁ (Icc 0 T) ∧ ContinuousOn I₂ (Icc 0 T) ∧
      ContinuousOn U₁ (Icc 0 T) ∧ ContinuousOn U₂ (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T,
        S t = S₀ + ∫ s in (0 : ℝ)..t, susceptibleRate β (S s) (I₁ s) (I₂ s) ∧
        I₁ t = I₁₀ +
          ∫ s in (0 : ℝ)..t, communityInfectedRate β μ (S s) (I₁ s) (I₂ s) (u₁ s) ∧
        I₂ t = I₂₀ + ∫ s in (0 : ℝ)..t, travellerInfectedRate θ p γ (I₂ s) (u₂ s) ∧
        U₁ t = ∫ s in (0 : ℝ)..t, communityResourceRate (I₁ s) (u₁ s) ∧
        U₂ t = ∫ s in (0 : ℝ)..t, travellerResourceRate θ (u₂ s) := by
  rw [isCaratheodoryEpidemicTrajectory_iff]
  constructor
  · rintro ⟨hS0, hI₁0, hI₂0, hU₁0, hU₂0, hacS, hacI₁, hacI₂, hacU₁, hacU₂, hderiv⟩
    have hcS : ContinuousOn S (Icc 0 T) := uIcc_of_le hT ▸ hacS.continuousOn
    have hcI₁ : ContinuousOn I₁ (Icc 0 T) := uIcc_of_le hT ▸ hacI₁.continuousOn
    have hcI₂ : ContinuousOn I₂ (Icc 0 T) := uIcc_of_le hT ▸ hacI₂.continuousOn
    have hcU₁ : ContinuousOn U₁ (Icc 0 T) := uIcc_of_le hT ▸ hacU₁.continuousOn
    have hcU₂ : ContinuousOn U₂ (Icc 0 T) := uIcc_of_le hT ▸ hacU₂.continuousOn
    obtain ⟨hiS, hiI₁, hiI₂, hiU₁, hiU₂⟩ :=
      integrableOn_epidemicRates β μ θ p γ hu hcS hcI₁ hcI₂
    have heqS := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT hiS).mp ⟨hacS, hderiv.mono fun _ h ↦ h.1⟩
    have heqI₁ := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT hiI₁).mp ⟨hacI₁, hderiv.mono fun _ h ↦ h.2.1⟩
    have heqI₂ := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT hiI₂).mp ⟨hacI₂, hderiv.mono fun _ h ↦ h.2.2.1⟩
    have heqU₁ := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT hiU₁).mp ⟨hacU₁, hderiv.mono fun _ h ↦ h.2.2.2.1⟩
    have heqU₂ := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT hiU₂).mp ⟨hacU₂, hderiv.mono fun _ h ↦ h.2.2.2.2⟩
    refine ⟨hcS, hcI₁, hcI₂, hcU₁, hcU₂, fun t ht ↦ ?_⟩
    refine ⟨by simpa only [hS0] using heqS t ht,
      by simpa only [hI₁0] using heqI₁ t ht,
      by simpa only [hI₂0] using heqI₂ t ht,
      by simpa only [hU₁0, zero_add] using heqU₁ t ht,
      by simpa only [hU₂0, zero_add] using heqU₂ t ht⟩
  · rintro ⟨hcS, hcI₁, hcI₂, _, _, hint_eq⟩
    have h0_mem : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT
    have h0 := hint_eq 0 h0_mem
    simp only [intervalIntegral.integral_same, add_zero] at h0
    rcases h0 with ⟨hS0, hI₁0, hI₂0, hU₁0, hU₂0⟩
    obtain ⟨hiS, hiI₁, hiI₂, hiU₁, hiU₂⟩ :=
      integrableOn_epidemicRates β μ θ p γ hu hcS hcI₁ hcI₂
    obtain ⟨hacS, hdS⟩ :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (x := S) hT hiS).mpr fun t ht ↦ by rw [hS0]; exact (hint_eq t ht).1
    obtain ⟨hacI₁, hdI₁⟩ :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (x := I₁) hT hiI₁).mpr fun t ht ↦ by rw [hI₁0]; exact (hint_eq t ht).2.1
    obtain ⟨hacI₂, hdI₂⟩ :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (x := I₂) hT hiI₂).mpr fun t ht ↦ by rw [hI₂0]; exact (hint_eq t ht).2.2.1
    obtain ⟨hacU₁, hdU₁⟩ :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (x := U₁) hT hiU₁).mpr fun t ht ↦ by rw [hU₁0, zero_add]; exact (hint_eq t ht).2.2.2.1
    obtain ⟨hacU₂, hdU₂⟩ :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (x := U₂) hT hiU₂).mpr fun t ht ↦ by rw [hU₂0, zero_add]; exact (hint_eq t ht).2.2.2.2
    refine ⟨hS0, hI₁0, hI₂0, hU₁0, hU₂0, hacS, hacI₁, hacI₂, hacU₁, hacU₂, ?_⟩
    filter_upwards [hdS, hdI₁, hdI₂, hdU₁, hdU₂] with t h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩

private lemma eq_add_integral_of_hasDerivAt_off_finset {γ g : ℝ → ℝ} {T : ℝ} {F : Finset ℝ}
    (hc : ContinuousOn γ (Icc 0 T)) (hi : IntegrableOn g (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T \ (F : Set ℝ), HasDerivAt γ (g t) t) :
    ∀ t ∈ Icc 0 T, γ t = γ 0 + ∫ s in (0 : ℝ)..t, g s := by
  intro t ht
  have hii : IntervalIntegrable g volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hi.mono_set (Icc_subset_Icc_right ht.2))
  have hsub_u : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F)
    (hc.mono hsub_u)
    (fun s hs ↦ by
      rw [min_eq_left ht.1, max_eq_right ht.1] at hs
      exact hd s ⟨⟨hs.1.1, hs.1.2.trans_le ht.2⟩, hs.2⟩)
    hii
  linarith

private lemma hasDerivAt_of_eq_add_integral_open {γ g : ℝ → ℝ} {T t : ℝ} {V : Set ℝ}
    (hV_open : IsOpen V) (hV_sub : V ⊆ Icc 0 T) (htV : t ∈ V)
    (hi : IntegrableOn g (Icc 0 T)) (hcont : ContinuousOn g V)
    (heq : ∀ s ∈ Icc 0 T, γ s = γ 0 + ∫ r in (0 : ℝ)..s, g r) :
    HasDerivAt γ (g t) t := by
  have ht : t ∈ Icc 0 T := hV_sub htV
  have hii : IntervalIntegrable g volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hi.mono_set (Icc_subset_Icc_right ht.2))
  have hmeas : StronglyMeasurableAtFilter g (𝓝 t) volume :=
    hcont.stronglyMeasurableAtFilter hV_open t htV
  have hcat : ContinuousAt g t := (hcont t htV).continuousAt (hV_open.mem_nhds htV)
  have hd := (intervalIntegral.integral_hasStrictDerivAt_right hii hmeas hcat).hasDerivAt
  refine (hd.const_add (γ 0)).congr_of_eventuallyEq ?_
  filter_upwards [hV_open.mem_nhds htV] with s hs
  exact heq s (hV_sub hs)

/-- Equivalence of piecewise-differentiable (`IsEpidemicTrajectory`) and Carathéodory
(`IsCaratheodoryEpidemicTrajectory`) solutions on `[0, T]` (`0 ≤ T`) for any piecewise-continuous
admissible control pair `(u₁, u₂)`. -/
theorem isEpidemicTrajectory_iff_isCaratheodoryEpidemicTrajectory
    {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (hT : 0 ≤ T) (hu : IsAdmissibleControl u₁max u₂max T u₁ u₂) :
    IsEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂ ↔
      IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂ := by
  have hum : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂ :=
    hu.isMeasurableAdmissibleControl hT
  rw [isEpidemicTrajectory_iff, isCaratheodoryEpidemicTrajectory_iff_integral hT hum]
  constructor
  · rintro ⟨hS0, hI₁0, hI₂0, hU₁0, hU₂0, hcS, hcI₁, hcI₂, hcU₁, hcU₂, F, hd⟩
    obtain ⟨hiS, hiI₁, hiI₂, hiU₁, hiU₂⟩ :=
      integrableOn_epidemicRates β μ θ p γ hum hcS hcI₁ hcI₂
    have heqS := eq_add_integral_of_hasDerivAt_off_finset hcS hiS (fun t ht ↦ (hd t ht).1)
    have heqI₁ := eq_add_integral_of_hasDerivAt_off_finset hcI₁ hiI₁ (fun t ht ↦ (hd t ht).2.1)
    have heqI₂ := eq_add_integral_of_hasDerivAt_off_finset hcI₂ hiI₂ (fun t ht ↦ (hd t ht).2.2.1)
    have heqU₁ := eq_add_integral_of_hasDerivAt_off_finset hcU₁ hiU₁
      (fun t ht ↦ (hd t ht).2.2.2.1)
    have heqU₂ := eq_add_integral_of_hasDerivAt_off_finset hcU₂ hiU₂
      (fun t ht ↦ (hd t ht).2.2.2.2)
    refine ⟨hcS, hcI₁, hcI₂, hcU₁, hcU₂, fun t ht ↦ ?_⟩
    exact ⟨by simpa only [hS0] using heqS t ht,
      by simpa only [hI₁0] using heqI₁ t ht,
      by simpa only [hI₂0] using heqI₂ t ht,
      by simpa only [hU₁0, zero_add] using heqU₁ t ht,
      by simpa only [hU₂0, zero_add] using heqU₂ t ht⟩
  · classical
    rintro ⟨hcS, hcI₁, hcI₂, hcU₁, hcU₂, hint_eq⟩
    have h0 := hint_eq 0 (left_mem_Icc.mpr hT)
    simp only [intervalIntegral.integral_same, add_zero] at h0
    rcases h0 with ⟨hS0, hI₁0, hI₂0, hU₁0, hU₂0⟩
    obtain ⟨hiS, hiI₁, hiI₂, hiU₁, hiU₂⟩ :=
      integrableOn_epidemicRates β μ θ p γ hum hcS hcI₁ hcI₂
    have hu' := hu
    rw [isAdmissibleControl_iff] at hu'
    rcases hu' with ⟨hu₁_pw, hu₂_pw, _, _⟩
    rw [isPiecewiseContinuousOn_iff] at hu₁_pw hu₂_pw
    obtain ⟨F₁, hcu₁, _, _⟩ := hu₁_pw
    obtain ⟨F₂, hcu₂, _, _⟩ := hu₂_pw
    let F : Finset ℝ := F₁ ∪ F₂
    let V : Set ℝ := Ioo 0 T \ (F : Set ℝ)
    have hV_open : IsOpen V := isOpen_Ioo.sdiff F.finite_toSet.isClosed
    have hV_sub : V ⊆ Icc 0 T := sdiff_subset.trans Ioo_subset_Icc_self
    have hcS_V : ContinuousOn S V := hcS.mono hV_sub
    have hcI₁_V : ContinuousOn I₁ V := hcI₁.mono hV_sub
    have hcI₂_V : ContinuousOn I₂ V := hcI₂.mono hV_sub
    have hcu₁_V : ContinuousOn u₁ V := hcu₁.mono fun s hs ↦
      ⟨hs.1, fun hm ↦ hs.2 (Finset.mem_coe.mpr (Finset.mem_union_left F₂ hm))⟩
    have hcu₂_V : ContinuousOn u₂ V := hcu₂.mono fun s hs ↦
      ⟨hs.1, fun hm ↦ hs.2 (Finset.mem_coe.mpr (Finset.mem_union_right F₁ hm))⟩
    refine ⟨hS0, hI₁0, hI₂0, hU₁0, hU₂0, hcS, hcI₁, hcI₂, hcU₁, hcU₂, F, fun t ht ↦ ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hasDerivAt_of_eq_add_integral_open hV_open hV_sub ht hiS
        (by simp only [susceptibleRate_apply]
            exact (continuousOn_const.mul hcS_V).mul (hcI₁_V.add hcI₂_V))
        (fun s hs ↦ by rw [hS0]; exact (hint_eq s hs).1)
    · exact hasDerivAt_of_eq_add_integral_open hV_open hV_sub ht hiI₁
        (by simp only [communityInfectedRate_apply]
            exact ((continuousOn_const.mul hcS_V).mul (hcI₁_V.add hcI₂_V)).sub
              ((continuousOn_const.add hcu₁_V).mul hcI₁_V))
        (fun s hs ↦ by rw [hI₁0]; exact (hint_eq s hs).2.1)
    · exact hasDerivAt_of_eq_add_integral_open hV_open hV_sub ht hiI₂
        (by simp only [travellerInfectedRate_apply]
            exact (continuousOn_const.mul (continuousOn_const.sub hcu₂_V)).sub
              (continuousOn_const.mul hcI₂_V))
        (fun s hs ↦ by rw [hI₂0]; exact (hint_eq s hs).2.2.1)
    · exact hasDerivAt_of_eq_add_integral_open hV_open hV_sub ht hiU₁
        (by simp only [communityResourceRate_apply]; exact hcu₁_V.mul hcI₁_V)
        (fun s hs ↦ by rw [hU₁0, zero_add]; exact (hint_eq s hs).2.2.2.1)
    · exact hasDerivAt_of_eq_add_integral_open hV_open hV_sub ht hiU₂
        (by simp only [travellerResourceRate_apply]; exact continuousOn_const.mul hcu₂_V)
        (fun s hs ↦ by rw [hU₂0, zero_add]; exact (hint_eq s hs).2.2.2.2)

private lemma contDiffOn_and_hasDerivWithinAt_of_ac_and_ae_hasDerivAt
    {γ g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval γ a b) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt γ (g t) t) :
    ContDiffOn ℝ 1 γ (Icc a b) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt γ (g t) (Icc a b) t) ∧
      (∀ t ∈ Ioo a b, HasDerivAt γ (g t) t) := by
  have heq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hab hg.integrableOn_Icc).mp ⟨hac, hd⟩
  let g_map : C(Icc a b, ℝ) :=
    ⟨fun t ↦ g t.1, hg.comp_continuous continuous_subtype_val Subtype.prop⟩
  let g_ext : ℝ → ℝ := IccExtend hab g_map
  have hg_ext_cont : Continuous g_ext := g_map.continuous.Icc_extend'
  let F : ℝ → ℝ := fun t ↦ γ a + ∫ s in a..t, g_ext s
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (g_ext t) t := fun t ↦
    ((intervalIntegral.integral_hasStrictDerivAt_right (hg_ext_cont.intervalIntegrable a t)
      (hg_ext_cont.stronglyMeasurableAtFilter volume (𝓝 t))
      hg_ext_cont.continuousAt).hasDerivAt).const_add (γ a)
  have hF_c1 : ContDiff ℝ 1 F := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hF_deriv t).differentiableAt,
      hg_ext_cont.congr fun t ↦ ((hF_deriv t).deriv).symm⟩
  have hF_eq : ∀ t ∈ Icc a b, γ t = F t := fun t ht ↦ by
    rw [heq t ht]; dsimp only [F]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hsb : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
    exact (IccExtend_of_mem hab g_map hsb).symm
  have hcd : ContDiffOn ℝ 1 γ (Icc a b) := hF_c1.contDiffOn.congr hF_eq
  have hd_within : ∀ t ∈ Icc a b, HasDerivWithinAt γ (g t) (Icc a b) t := fun t ht ↦ by
    have hg_eq : g_ext t = g t := IccExtend_of_mem hab g_map ht
    exact (hg_eq ▸ (hF_deriv t).hasDerivWithinAt).congr hF_eq (hF_eq t ht)
  exact ⟨hcd, hd_within,
    fun t ht ↦ (hd_within t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

/-- On any subinterval `[a, b] ⊆ [0, T]` with `a < b` where `u₁` and `u₂` are continuous, all five
state and resource trajectories `(S, I₁, I₂, U₁, U₂)` of a Carathéodory epidemic trajectory are
`C¹` on `[a, b]`, have within-interval derivatives on `[a, b]`, and are differentiable on `(a, b)`.
-/
theorem contDiffOn_of_isCaratheodoryEpidemicTrajectory_of_continuousOn
    {β μ θ p γ T S₀ I₁₀ I₂₀ a b : ℝ} {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hab : a < b) (hsub : Icc a b ⊆ Icc 0 T)
    (hu₁ : ContinuousOn u₁ (Icc a b)) (hu₂ : ContinuousOn u₂ (Icc a b)) :
    ContDiffOn ℝ 1 S (Icc a b) ∧ ContDiffOn ℝ 1 I₁ (Icc a b) ∧
      ContDiffOn ℝ 1 I₂ (Icc a b) ∧ ContDiffOn ℝ 1 U₁ (Icc a b) ∧
      ContDiffOn ℝ 1 U₂ (Icc a b) ∧
      (∀ t ∈ Icc a b,
        HasDerivWithinAt S (susceptibleRate β (S t) (I₁ t) (I₂ t)) (Icc a b) t ∧
        HasDerivWithinAt I₁
          (communityInfectedRate β μ (S t) (I₁ t) (I₂ t) (u₁ t)) (Icc a b) t ∧
        HasDerivWithinAt I₂ (travellerInfectedRate θ p γ (I₂ t) (u₂ t)) (Icc a b) t ∧
        HasDerivWithinAt U₁ (communityResourceRate (I₁ t) (u₁ t)) (Icc a b) t ∧
        HasDerivWithinAt U₂ (travellerResourceRate θ (u₂ t)) (Icc a b) t) ∧
      (∀ t ∈ Ioo a b,
        HasDerivAt S (susceptibleRate β (S t) (I₁ t) (I₂ t)) t ∧
        HasDerivAt I₁ (communityInfectedRate β μ (S t) (I₁ t) (I₂ t) (u₁ t)) t ∧
        HasDerivAt I₂ (travellerInfectedRate θ p γ (I₂ t) (u₂ t)) t ∧
        HasDerivAt U₁ (communityResourceRate (I₁ t) (u₁ t)) t ∧
        HasDerivAt U₂ (travellerResourceRate θ (u₂ t)) t) := by
  rw [isCaratheodoryEpidemicTrajectory_iff] at htraj
  rcases htraj with ⟨_, _, _, _, _, hacS, hacI₁, hacI₂, hacU₁, hacU₂, hderiv⟩
  have hT : 0 ≤ T :=
    (hsub (left_mem_Icc.mpr hab.le)).1.trans (hab.le.trans (hsub (right_mem_Icc.mpr hab.le)).2)
  have hsub_u : uIcc a b ⊆ uIcc 0 T := by rwa [uIcc_of_le hab.le, uIcc_of_le hT]
  have hcS : ContinuousOn S (Icc a b) := (uIcc_of_le hT ▸ hacS.continuousOn).mono hsub
  have hcI₁ : ContinuousOn I₁ (Icc a b) := (uIcc_of_le hT ▸ hacI₁.continuousOn).mono hsub
  have hcI₂ : ContinuousOn I₂ (Icc a b) := (uIcc_of_le hT ▸ hacI₂.continuousOn).mono hsub
  have hd_ab := ae_restrict_of_ae_restrict_of_subset hsub hderiv
  obtain ⟨hcdS, hdwS, hdoS⟩ := contDiffOn_and_hasDerivWithinAt_of_ac_and_ae_hasDerivAt hab.le
    (hacS.mono hsub_u)
    (by simp only [susceptibleRate_apply]
        exact (continuousOn_const.mul hcS).mul (hcI₁.add hcI₂))
    (hd_ab.mono fun _ h ↦ h.1)
  obtain ⟨hcdI₁, hdwI₁, hdoI₁⟩ := contDiffOn_and_hasDerivWithinAt_of_ac_and_ae_hasDerivAt hab.le
    (hacI₁.mono hsub_u)
    (by simp only [communityInfectedRate_apply]
        exact ((continuousOn_const.mul hcS).mul (hcI₁.add hcI₂)).sub
          ((continuousOn_const.add hu₁).mul hcI₁))
    (hd_ab.mono fun _ h ↦ h.2.1)
  obtain ⟨hcdI₂, hdwI₂, hdoI₂⟩ := contDiffOn_and_hasDerivWithinAt_of_ac_and_ae_hasDerivAt hab.le
    (hacI₂.mono hsub_u)
    (by simp only [travellerInfectedRate_apply]
        exact (continuousOn_const.mul (continuousOn_const.sub hu₂)).sub
          (continuousOn_const.mul hcI₂))
    (hd_ab.mono fun _ h ↦ h.2.2.1)
  obtain ⟨hcdU₁, hdwU₁, hdoU₁⟩ := contDiffOn_and_hasDerivWithinAt_of_ac_and_ae_hasDerivAt hab.le
    (hacU₁.mono hsub_u)
    (by simp only [communityResourceRate_apply]; exact hu₁.mul hcI₁)
    (hd_ab.mono fun _ h ↦ h.2.2.2.1)
  obtain ⟨hcdU₂, hdwU₂, hdoU₂⟩ := contDiffOn_and_hasDerivWithinAt_of_ac_and_ae_hasDerivAt hab.le
    (hacU₂.mono hsub_u)
    (by simp only [travellerResourceRate_apply]; exact continuousOn_const.mul hu₂)
    (hd_ab.mono fun _ h ↦ h.2.2.2.2)
  exact ⟨hcdS, hcdI₁, hcdI₂, hcdU₁, hcdU₂,
    fun t ht ↦ ⟨hdwS t ht, hdwI₁ t ht, hdwI₂ t ht, hdwU₁ t ht, hdwU₂ t ht⟩,
    fun t ht ↦ ⟨hdoS t ht, hdoI₁ t ht, hdoI₂ t ht, hdoU₁ t ht, hdoU₂ t ht⟩⟩

end IntegralAndEquivalence

/-! ### 2. Strict positivity, invariant bounds, monotonicity, and outbreak cost identities -/

section QualitativeInvariants

private lemma integrating_factor_eq {y a_rate b_rhs : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hy : AbsolutelyContinuousOnInterval y 0 T)
    (ha : IntegrableOn a_rate (Icc 0 T))
    (hb : IntegrableOn b_rhs (Icc 0 T))
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt y (-a_rate t * y t + b_rhs t) t) :
    ∀ t ∈ Icc 0 T,
      y t * Real.exp (∫ s in (0 : ℝ)..t, a_rate s) =
        y 0 + ∫ s in (0 : ℝ)..t, b_rhs s * Real.exp (∫ r in (0 : ℝ)..s, a_rate r) := by
  have ha_i : IntervalIntegrable a_rate volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr ha
  let A : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, a_rate s
  have hA_ac : AbsolutelyContinuousOnInterval A 0 T :=
    ha_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hexp_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (A t)) 0 T :=
    hA_ac.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hΦ_ac : AbsolutelyContinuousOnInterval (fun t ↦ y t * Real.exp (A t)) 0 T :=
    (hy.mul hexp_ac).congr fun _ _ ↦ rfl
  have hexp_cont : ContinuousOn (fun t ↦ Real.exp (A t)) (Icc 0 T) :=
    uIcc_of_le hT ▸ hexp_ac.continuousOn
  have hrhs_int : IntegrableOn (fun s ↦ b_rhs s * Real.exp (A s)) (Icc 0 T) :=
    integrableOn_mul_continuousOn_right hb hexp_cont
  have hΦ_d : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun s ↦ y s * Real.exp (A s)) (b_rhs t * Real.exp (A t)) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hd, ha_i.ae_hasDerivAt_integral]
      with t hdy hdA ht
    have hdA' : HasDerivAt A (a_rate t) t := hdA (uIcc_of_le hT ▸ ht) 0 left_mem_uIcc
    exact ((hdy ht).mul hdA'.exp).congr_deriv (by ring)
  have heq :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := fun s ↦ y s * Real.exp (A s)) hT hrhs_int).mp ⟨hΦ_ac, hΦ_d⟩
  intro t ht
  simpa only [A, intervalIntegral.integral_same, Real.exp_zero, mul_one] using heq t ht

private lemma sub_eq_intervalIntegral_of_eq_add {f g : ℝ → ℝ} {T t₁ t₂ : ℝ}
    (hi : IntegrableOn g (Icc 0 T))
    (heq : ∀ t ∈ Icc 0 T, f t = f 0 + ∫ s in (0 : ℝ)..t, g s)
    (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (h12 : t₁ ≤ t₂) :
    f t₂ - f t₁ = ∫ s in t₁..t₂, g s := by
  have h1 : IntervalIntegrable g volume 0 t₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁.1).mpr
      (hi.mono_set (Icc_subset_Icc_right ht₁.2))
  have h2 : IntervalIntegrable g volume t₁ t₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h12).mpr
      (hi.mono_set (Icc_subset_Icc ht₁.1 ht₂.2))
  rw [heq t₂ ht₂, heq t₁ ht₁, ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  ring

private lemma monotoneOn_of_ac_and_ae_hasDerivAt_nonneg {f g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hac : AbsolutelyContinuousOnInterval f 0 T) (hi : IntegrableOn g (Icc 0 T))
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt f (g t) t)
    (hnn : ∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ g t) :
    MonotoneOn f (Icc 0 T) := by
  have heq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT hi).mp ⟨hac, hd⟩
  intro t₁ ht₁ t₂ ht₂ h12
  have hsub_eq := sub_eq_intervalIntegral_of_eq_add hi heq ht₁ ht₂ h12
  have hnn_sub : ∀ᵐ s ∂volume.restrict (Icc t₁ t₂), 0 ≤ g s :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ht₁.1 ht₂.2) hnn
  have hint_nn : 0 ≤ ∫ s in t₁..t₂, g s :=
    intervalIntegral.integral_nonneg_of_ae_restrict h12 hnn_sub
  linarith

private lemma strictMonoOn_of_ac_and_ae_hasDerivAt_ge_pos {f g h : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hac : AbsolutelyContinuousOnInterval f 0 T) (hi : IntegrableOn g (Icc 0 T))
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt f (g t) t)
    (hh_cont : ContinuousOn h (Icc 0 T)) (hh_pos : ∀ t ∈ Icc 0 T, 0 < h t)
    (hle : ∀ᵐ t ∂volume.restrict (Icc 0 T), h t ≤ g t) :
    StrictMonoOn f (Icc 0 T) := by
  have heq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT hi).mp ⟨hac, hd⟩
  intro t₁ ht₁ t₂ ht₂ h12
  have hsub : Icc t₁ t₂ ⊆ Icc 0 T := Icc_subset_Icc ht₁.1 ht₂.2
  have hsub_eq := sub_eq_intervalIntegral_of_eq_add hi heq ht₁ ht₂ h12.le
  have hh_int : IntervalIntegrable h volume t₁ t₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h12.le).mpr (hh_cont.mono hsub).integrableOn_Icc
  have hg_int : IntervalIntegrable g volume t₁ t₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h12.le).mpr (hi.mono_set hsub)
  have hpos : 0 < ∫ s in t₁..t₂, h s :=
    intervalIntegral.integral_pos h12 (hh_cont.mono hsub)
      (fun s hs ↦ (hh_pos s (hsub (Ioc_subset_Icc_self hs))).le)
      ⟨t₁, left_mem_Icc.mpr h12.le, hh_pos t₁ ht₁⟩
  have hmono : (∫ s in t₁..t₂, h s) ≤ ∫ s in t₁..t₂, g s :=
    intervalIntegral.integral_mono_ae_restrict h12.le hh_int hg_int
      (ae_restrict_of_ae_restrict_of_subset hsub hle)
  linarith

private lemma strictAntiOn_of_ac_and_ae_hasDerivAt_le_neg {f g h : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hac : AbsolutelyContinuousOnInterval f 0 T) (hi : IntegrableOn g (Icc 0 T))
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt f (g t) t)
    (hh_cont : ContinuousOn h (Icc 0 T)) (hh_pos : ∀ t ∈ Icc 0 T, 0 < h t)
    (hle : ∀ᵐ t ∂volume.restrict (Icc 0 T), g t ≤ -h t) :
    StrictAntiOn f (Icc 0 T) := by
  have hmono := strictMonoOn_of_ac_and_ae_hasDerivAt_ge_pos (f := fun t ↦ -f t)
    (g := fun t ↦ -g t) hT (hac.neg.congr fun _ _ ↦ rfl)
    (hi.neg.congr (Eventually.of_forall fun _ ↦ rfl))
    (hd.mono fun _ ht ↦ ht.neg) hh_cont hh_pos
    (hle.mono fun _ ht ↦ by linarith)
  intro t₁ ht₁ t₂ ht₂ h12
  have hlt := hmono ht₁ ht₂ h12
  dsimp only at hlt
  linarith

private lemma susceptible_eq_mul_exp {β μ θ p γ T S₀ I₁₀ I₂₀ : ℝ}
    {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hT : 0 ≤ T) :
    ∀ t ∈ Icc 0 T, S t = S₀ * Real.exp (-∫ s in (0 : ℝ)..t, β * (I₁ s + I₂ s)) := by
  rw [isCaratheodoryEpidemicTrajectory_iff] at htraj
  rcases htraj with ⟨hS0, _, _, _, _, hacS, hacI₁, hacI₂, _, _, hderiv⟩
  have hcI₁ : ContinuousOn I₁ (Icc 0 T) := uIcc_of_le hT ▸ hacI₁.continuousOn
  have hcI₂ : ContinuousOn I₂ (Icc 0 T) := uIcc_of_le hT ▸ hacI₂.continuousOn
  have ha_int : IntegrableOn (fun s ↦ β * (I₁ s + I₂ s)) (Icc 0 T) :=
    (continuousOn_const.mul (hcI₁.add hcI₂)).integrableOn_Icc
  have hif := integrating_factor_eq hT hacS ha_int (integrableOn_zero (μ := volume))
    (hderiv.mono fun t ht ↦ ht.1.congr_deriv (by simp only [susceptibleRate_apply]; ring))
  intro t ht
  have ht_eq := hif t ht
  simp only [hS0, zero_mul, intervalIntegral.integral_zero, add_zero] at ht_eq
  calc S t = (S t * Real.exp (∫ s in (0 : ℝ)..t, β * (I₁ s + I₂ s))) *
        Real.exp (-∫ s in (0 : ℝ)..t, β * (I₁ s + I₂ s)) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = S₀ * Real.exp (-∫ s in (0 : ℝ)..t, β * (I₁ s + I₂ s)) := by rw [ht_eq]

/-- Strict positivity of the susceptible population `S(t) > 0` on `[0, T]` along any Carathéodory
epidemic trajectory with `S₀ > 0`. -/
theorem susceptible_pos_of_isCaratheodoryEpidemicTrajectory
    {β μ θ p γ T S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hT : 0 ≤ T) (hS₀ : 0 < S₀) :
    ∀ t ∈ Icc 0 T, 0 < S t := fun t ht ↦ by
  rw [susceptible_eq_mul_exp htraj hT t ht]
  exact mul_pos hS₀ (Real.exp_pos _)

private lemma travellerInfected_mul_exp_eq {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ : ℝ}
    {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂) (hT : 0 ≤ T) :
    ∀ t ∈ Icc 0 T,
      I₂ t * Real.exp (γ * t) =
        I₂₀ + ∫ s in (0 : ℝ)..t, p * θ * (1 - u₂ s) * Real.exp (γ * s) := by
  rw [isCaratheodoryEpidemicTrajectory_iff] at htraj
  rcases htraj with ⟨_, _, hI₂0, _, _, _, _, hacI₂, _, _, hderiv⟩
  obtain ⟨_, hu₂⟩ := integrableOn_controls_of_measurableAdmissible hu
  have hb_int : IntegrableOn (fun s ↦ p * θ * (1 - u₂ s)) (Icc 0 T) :=
    (((integrableOn_const (C := 1) (hs := measure_Icc_lt_top.ne)).sub hu₂).const_mul
      (p * θ)).congr (Eventually.of_forall fun _ ↦ rfl)
  have hif := integrating_factor_eq (a_rate := fun _ ↦ γ) hT hacI₂
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) hb_int
    (hderiv.mono fun t ht ↦ ht.2.2.1.congr_deriv (by simp only [travellerInfectedRate_apply]; ring))
  intro t ht
  have ht_eq := hif t ht
  have hconst_int : ∀ r : ℝ, (∫ s in (0 : ℝ)..r, γ) = γ * r := fun r ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
  simpa only [hI₂0, hconst_int] using ht_eq

/-- Strict positivity of non-isolating infectious travellers `I₂(t) > 0` on `[0, T]` along any
Carathéodory epidemic trajectory with `I₂₀ > 0`, `0 ≤ p`, `0 ≤ θ`, and `u₂max ≤ 1`. -/
theorem travellerInfected_pos_of_isCaratheodoryEpidemicTrajectory
    {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hT : 0 ≤ T) (hp : 0 ≤ p) (hθ : 0 ≤ θ) (hu₂max : u₂max ≤ 1) (hI₂₀ : 0 < I₂₀) :
    ∀ t ∈ Icc 0 T, 0 < I₂ t := by
  have hif := travellerInfected_mul_exp_eq htraj hu hT
  rw [isMeasurableAdmissibleControl_iff] at hu
  rcases hu with ⟨_, _, _, hb₂⟩
  intro t ht
  have hnn : ∀ᵐ s ∂volume.restrict (Icc 0 t), 0 ≤ p * θ * (1 - u₂ s) * Real.exp (γ * s) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hb₂]
      with s hs
    exact mul_nonneg (mul_nonneg (mul_nonneg hp hθ) (sub_nonneg.mpr (hs.2.trans hu₂max)))
      (Real.exp_nonneg _)
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, p * θ * (1 - u₂ s) * Real.exp (γ * s) :=
    intervalIntegral.integral_nonneg_of_ae_restrict ht.1 hnn
  have hprod_pos : 0 < I₂ t * Real.exp (γ * t) := by
    rw [hif t ht]; linarith
  exact pos_of_mul_pos_left hprod_pos (Real.exp_nonneg _)

/-- Uniform upper bound `I₂(t) ≤ I₂₀ + p * θ * T` on `[0, T]` along any Carathéodory epidemic
trajectory with `0 ≤ p`, `0 ≤ θ`, `0 ≤ γ`, and `0 ≤ I₂₀`. -/
theorem travellerInfected_le_of_isCaratheodoryEpidemicTrajectory
    {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hT : 0 ≤ T) (hp : 0 ≤ p) (hθ : 0 ≤ θ) (hγ : 0 ≤ γ) (hI₂₀ : 0 ≤ I₂₀) :
    ∀ t ∈ Icc 0 T, I₂ t ≤ I₂₀ + p * θ * T := by
  have hif := travellerInfected_mul_exp_eq htraj hu hT
  obtain ⟨_, hu₂_int⟩ := integrableOn_controls_of_measurableAdmissible hu
  rw [isMeasurableAdmissibleControl_iff] at hu
  rcases hu with ⟨_, _, _, hb₂⟩
  have hb_int : IntegrableOn (fun s ↦ p * θ * (1 - u₂ s) * Real.exp (γ * s)) (Icc 0 T) :=
    integrableOn_mul_continuousOn_right
      ((((integrableOn_const (C := 1) (hs := measure_Icc_lt_top.ne)).sub hu₂_int).const_mul
        (p * θ)).congr (Eventually.of_forall fun _ ↦ rfl))
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  intro t ht
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hle_ae : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      p * θ * (1 - u₂ s) * Real.exp (γ * s) ≤ p * θ * Real.exp (γ * t) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hb₂,
      ae_restrict_mem measurableSet_Icc] with s hs hst
    have h1 : p * θ * (1 - u₂ s) ≤ p * θ := by
      nlinarith [mul_nonneg hp hθ, hs.1]
    have h2 : Real.exp (γ * s) ≤ Real.exp (γ * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst.2 hγ)
    exact mul_le_mul h1 h2 (Real.exp_nonneg _) (mul_nonneg hp hθ)
  have hint_le : (∫ s in (0 : ℝ)..t, p * θ * (1 - u₂ s) * Real.exp (γ * s)) ≤
      p * θ * t * Real.exp (γ * t) := by
    calc (∫ s in (0 : ℝ)..t, p * θ * (1 - u₂ s) * Real.exp (γ * s))
      _ ≤ ∫ _ in (0 : ℝ)..t, p * θ * Real.exp (γ * t) :=
          intervalIntegral.integral_mono_ae_restrict ht.1
            ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hb_int.mono_set hsub))
            intervalIntegrable_const hle_ae
      _ = p * θ * t * Real.exp (γ * t) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
  have hI₂₀_le : I₂₀ ≤ I₂₀ * Real.exp (γ * t) :=
    le_mul_of_one_le_right hI₂₀ (Real.one_le_exp (mul_nonneg hγ ht.1))
  have hprod_le : I₂ t * Real.exp (γ * t) ≤ (I₂₀ + p * θ * t) * Real.exp (γ * t) := by
    rw [hif t ht, add_mul]; exact add_le_add hI₂₀_le hint_le
  have ht_le : I₂ t ≤ I₂₀ + p * θ * t := le_of_mul_le_mul_right hprod_le (Real.exp_pos _)
  exact ht_le.trans (by nlinarith [mul_nonneg hp hθ, ht.2])

/-- Strict positivity of infectious community members `I₁(t) > 0` on `[0, T]` along any
Carathéodory epidemic trajectory with positive initial compartments. -/
theorem communityInfected_pos_of_isCaratheodoryEpidemicTrajectory
    {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hT : 0 ≤ T) (hβ : 0 ≤ β) (hp : 0 ≤ p) (hθ : 0 ≤ θ) (hu₂max : u₂max ≤ 1)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀) :
    ∀ t ∈ Icc 0 T, 0 < I₁ t := by
  have hS_pos := susceptible_pos_of_isCaratheodoryEpidemicTrajectory htraj hT hS₀
  have hI₂_pos :=
    travellerInfected_pos_of_isCaratheodoryEpidemicTrajectory htraj hu hT hp hθ hu₂max hI₂₀
  rw [isCaratheodoryEpidemicTrajectory_iff] at htraj
  rcases htraj with ⟨_, hI₁0, _, _, _, hacS, hacI₁, hacI₂, _, _, hderiv⟩
  have hcS : ContinuousOn S (Icc 0 T) := uIcc_of_le hT ▸ hacS.continuousOn
  have hcI₂ : ContinuousOn I₂ (Icc 0 T) := uIcc_of_le hT ▸ hacI₂.continuousOn
  obtain ⟨hu₁_int, _⟩ := integrableOn_controls_of_measurableAdmissible hu
  have ha_int : IntegrableOn (fun s ↦ μ + u₁ s - β * S s) (Icc 0 T) :=
    (((integrableOn_const (C := μ) (hs := measure_Icc_lt_top.ne)).add hu₁_int).sub
      (continuousOn_const.mul hcS).integrableOn_Icc).congr (Eventually.of_forall fun _ ↦ rfl)
  have hb_int : IntegrableOn (fun s ↦ β * S s * I₂ s) (Icc 0 T) :=
    ((continuousOn_const.mul hcS).mul hcI₂).integrableOn_Icc
  have hif := integrating_factor_eq hT hacI₁ ha_int hb_int
    (hderiv.mono fun t ht ↦ ht.2.1.congr_deriv (by simp only [communityInfectedRate_apply]; ring))
  intro t ht
  have hnn : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      0 ≤ β * S s * I₂ s * Real.exp (∫ r in (0 : ℝ)..s, (μ + u₁ r - β * S r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hst
    have hs : s ∈ Icc 0 T := ⟨hst.1, hst.2.trans ht.2⟩
    exact mul_nonneg (mul_nonneg (mul_nonneg hβ (hS_pos s hs).le) (hI₂_pos s hs).le)
      (Real.exp_nonneg _)
  have hint_nn := intervalIntegral.integral_nonneg_of_ae_restrict ht.1 hnn
  have hprod_pos : 0 < I₁ t * Real.exp (∫ s in (0 : ℝ)..t, (μ + u₁ s - β * S s)) := by
    rw [hif t ht, hI₁0]; linarith
  exact pos_of_mul_pos_left hprod_pos (Real.exp_nonneg _)

/-- Exponential lower bound `I₁₀ * exp (-(μ + u₁max) * t) ≤ I₁(t)` on `[0, T]` along any
Carathéodory epidemic trajectory. -/
theorem communityInfected_ge_exp_of_isCaratheodoryEpidemicTrajectory
    {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hT : 0 ≤ T) (hβ : 0 ≤ β) (hp : 0 ≤ p) (hθ : 0 ≤ θ) (hu₂max : u₂max ≤ 1)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀) :
    ∀ t ∈ Icc 0 T, I₁₀ * Real.exp (-(μ + u₁max) * t) ≤ I₁ t := by
  have hS_pos := susceptible_pos_of_isCaratheodoryEpidemicTrajectory htraj hT hS₀
  have hI₁_pos := communityInfected_pos_of_isCaratheodoryEpidemicTrajectory
    htraj hu hT hβ hp hθ hu₂max hS₀ hI₁₀ hI₂₀
  have hI₂_pos :=
    travellerInfected_pos_of_isCaratheodoryEpidemicTrajectory htraj hu hT hp hθ hu₂max hI₂₀
  obtain ⟨hu₁_int, _⟩ := integrableOn_controls_of_measurableAdmissible hu
  have hu' := hu; rw [isMeasurableAdmissibleControl_iff] at hu'
  rcases hu' with ⟨_, _, hb₁, _⟩
  rw [isCaratheodoryEpidemicTrajectory_iff] at htraj
  rcases htraj with ⟨_, hI₁0, _, _, _, hacS, hacI₁, hacI₂, _, _, hderiv⟩
  have hcS : ContinuousOn S (Icc 0 T) := uIcc_of_le hT ▸ hacS.continuousOn
  have hcI₁ : ContinuousOn I₁ (Icc 0 T) := uIcc_of_le hT ▸ hacI₁.continuousOn
  have hcI₂ : ContinuousOn I₂ (Icc 0 T) := uIcc_of_le hT ▸ hacI₂.continuousOn
  have ha_int : IntegrableOn (fun s ↦ μ + u₁ s) (Icc 0 T) :=
    ((integrableOn_const (C := μ) (hs := measure_Icc_lt_top.ne)).add hu₁_int).congr
      (Eventually.of_forall fun _ ↦ rfl)
  have hb_int : IntegrableOn (fun s ↦ β * S s * (I₁ s + I₂ s)) (Icc 0 T) :=
    ((continuousOn_const.mul hcS).mul (hcI₁.add hcI₂)).integrableOn_Icc
  have hif := integrating_factor_eq hT hacI₁ ha_int hb_int
    (hderiv.mono fun t ht ↦ ht.2.1.congr_deriv (by simp only [communityInfectedRate_apply]; ring))
  intro t ht
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hnn : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      0 ≤ β * S s * (I₁ s + I₂ s) * Real.exp (∫ r in (0 : ℝ)..s, (μ + u₁ r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hst
    have hs := hsub hst
    exact mul_nonneg (mul_nonneg (mul_nonneg hβ (hS_pos s hs).le)
      (add_nonneg (hI₁_pos s hs).le (hI₂_pos s hs).le)) (Real.exp_nonneg _)
  have hint_nn := intervalIntegral.integral_nonneg_of_ae_restrict ht.1 hnn
  have hge_I₁₀ : I₁₀ ≤ I₁ t * Real.exp (∫ s in (0 : ℝ)..t, (μ + u₁ s)) := by
    rw [hif t ht, hI₁0]; linarith
  have ha_le : (∫ s in (0 : ℝ)..t, (μ + u₁ s)) ≤ (μ + u₁max) * t := by
    calc (∫ s in (0 : ℝ)..t, (μ + u₁ s))
      _ ≤ ∫ _ in (0 : ℝ)..t, (μ + u₁max) :=
          intervalIntegral.integral_mono_ae_restrict ht.1
            ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (ha_int.mono_set hsub))
            intervalIntegrable_const
            ((ae_restrict_of_ae_restrict_of_subset hsub hb₁).mono fun _ hs ↦ by linarith [hs.2])
      _ = (μ + u₁max) * t := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
  calc I₁₀ * Real.exp (-(μ + u₁max) * t)
    _ ≤ I₁₀ * Real.exp (-∫ s in (0 : ℝ)..t, (μ + u₁ s)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hI₁₀.le
    _ ≤ (I₁ t * Real.exp (∫ s in (0 : ℝ)..t, (μ + u₁ s))) *
          Real.exp (-∫ s in (0 : ℝ)..t, (μ + u₁ s)) :=
        mul_le_mul_of_nonneg_right hge_I₁₀ (Real.exp_nonneg _)
    _ = I₁ t := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Strict decrease of the susceptible population `S` on `[0, T]` when `0 < β` and initial
compartments are positive. -/
theorem strictAntiOn_susceptible_of_isCaratheodoryEpidemicTrajectory
    {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hT : 0 ≤ T) (hβ : 0 < β) (hp : 0 ≤ p) (hθ : 0 ≤ θ) (hu₂max : u₂max ≤ 1)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀) :
    StrictAntiOn S (Icc 0 T) := by
  have hS_pos := susceptible_pos_of_isCaratheodoryEpidemicTrajectory htraj hT hS₀
  have hI₁_pos := communityInfected_pos_of_isCaratheodoryEpidemicTrajectory
    htraj hu hT hβ.le hp hθ hu₂max hS₀ hI₁₀ hI₂₀
  have hI₂_pos :=
    travellerInfected_pos_of_isCaratheodoryEpidemicTrajectory htraj hu hT hp hθ hu₂max hI₂₀
  rw [isCaratheodoryEpidemicTrajectory_iff] at htraj
  rcases htraj with ⟨_, _, _, _, _, hacS, hacI₁, hacI₂, _, _, hderiv⟩
  have hcS : ContinuousOn S (Icc 0 T) := uIcc_of_le hT ▸ hacS.continuousOn
  have hcI₁ : ContinuousOn I₁ (Icc 0 T) := uIcc_of_le hT ▸ hacI₁.continuousOn
  have hcI₂ : ContinuousOn I₂ (Icc 0 T) := uIcc_of_le hT ▸ hacI₂.continuousOn
  have hfoi_cont : ContinuousOn (fun s ↦ β * S s * (I₁ s + I₂ s)) (Icc 0 T) :=
    (continuousOn_const.mul hcS).mul (hcI₁.add hcI₂)
  have hrate_cont : ContinuousOn (fun s ↦ susceptibleRate β (S s) (I₁ s) (I₂ s)) (Icc 0 T) := by
    simp only [susceptibleRate_apply]
    exact ((continuousOn_const (c := -β)).mul hcS).mul (hcI₁.add hcI₂)
  exact strictAntiOn_of_ac_and_ae_hasDerivAt_le_neg hT hacS hrate_cont.integrableOn_Icc
    (hderiv.mono fun _ h ↦ h.1) hfoi_cont
    (fun s hs ↦ mul_pos (mul_pos hβ (hS_pos s hs)) (add_pos (hI₁_pos s hs) (hI₂_pos s hs)))
    (Eventually.of_forall fun s ↦ by simp only [susceptibleRate_apply]; linarith)

/-- Upper bound `S(t) ≤ S₀` on `[0, T]` along any Carathéodory epidemic trajectory. -/
theorem susceptible_le_initial_of_isCaratheodoryEpidemicTrajectory
    {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hT : 0 ≤ T) (hβ : 0 ≤ β) (hp : 0 ≤ p) (hθ : 0 ≤ θ) (hu₂max : u₂max ≤ 1)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀) :
    ∀ t ∈ Icc 0 T, S t ≤ S₀ := by
  have hI₁_pos := communityInfected_pos_of_isCaratheodoryEpidemicTrajectory
    htraj hu hT hβ hp hθ hu₂max hS₀ hI₁₀ hI₂₀
  have hI₂_pos :=
    travellerInfected_pos_of_isCaratheodoryEpidemicTrajectory htraj hu hT hp hθ hu₂max hI₂₀
  intro t ht
  rw [susceptible_eq_mul_exp htraj hT t ht]
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, β * (I₁ s + I₂ s) := by
    refine intervalIntegral.integral_nonneg ht.1 fun s hst ↦ ?_
    have hs : s ∈ Icc 0 T := ⟨hst.1, hst.2.trans ht.2⟩
    exact mul_nonneg hβ (add_nonneg (hI₁_pos s hs).le (hI₂_pos s hs).le)
  exact mul_le_of_le_one_right hS₀.le (Real.exp_le_one_iff.mpr (by linarith))

private lemma community_control_setup
    {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hT : 0 ≤ T) (hβ : 0 ≤ β) (hp : 0 ≤ p) (hθ : 0 ≤ θ) (hu₂max : u₂max ≤ 1)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀) :
    (∀ t ∈ Icc 0 T, 0 < I₁ t) ∧
      IntegrableOn u₁ (Icc 0 T) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), u₁ t ∈ Icc 0 u₁max) ∧
      ContinuousOn I₁ (Icc 0 T) := by
  have hI₁_pos := communityInfected_pos_of_isCaratheodoryEpidemicTrajectory
    htraj hu hT hβ hp hθ hu₂max hS₀ hI₁₀ hI₂₀
  obtain ⟨hu₁_int, _⟩ := integrableOn_controls_of_measurableAdmissible hu
  rw [isMeasurableAdmissibleControl_iff] at hu
  rw [isCaratheodoryEpidemicTrajectory_iff] at htraj
  exact ⟨hI₁_pos, hu₁_int, hu.2.2.1, uIcc_of_le hT ▸ htraj.2.2.2.2.2.2.1.continuousOn⟩

/-- Strict decrease of the combined community susceptible-and-infected population `S(t) + I₁(t)`
on `[0, T]` when `0 < μ` and initial compartments are positive. -/
theorem strictAntiOn_susceptible_add_communityInfected
    {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hT : 0 ≤ T) (hβ : 0 ≤ β) (hμ : 0 < μ) (hp : 0 ≤ p) (hθ : 0 ≤ θ) (hu₂max : u₂max ≤ 1)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀) :
    StrictAntiOn (fun t ↦ S t + I₁ t) (Icc 0 T) := by
  obtain ⟨hI₁_pos, hu₁_int, hb₁, hcI₁⟩ :=
    community_control_setup htraj hu hT hβ hp hθ hu₂max hS₀ hI₁₀ hI₂₀
  rw [isCaratheodoryEpidemicTrajectory_iff] at htraj
  rcases htraj with ⟨_, _, _, _, _, hacS, hacI₁, _, _, _, hderiv⟩
  have hg_int : IntegrableOn (fun s ↦ -(μ + u₁ s) * I₁ s) (Icc 0 T) :=
    (integrableOn_mul_continuousOn_right
      (((integrableOn_const (C := μ) (hs := measure_Icc_lt_top.ne)).add hu₁_int).congr
        (Eventually.of_forall fun _ ↦ rfl)) hcI₁).neg.congr
      (Eventually.of_forall fun _ ↦ by simp only [Pi.neg_apply, Pi.add_apply]; ring)
  exact strictAntiOn_of_ac_and_ae_hasDerivAt_le_neg (h := fun s ↦ μ * I₁ s) hT
    ((hacS.add hacI₁).congr fun _ _ ↦ rfl) hg_int
    (hderiv.mono fun t ht ↦ (ht.1.add ht.2.1).congr_deriv
      (by simp only [susceptibleRate_apply, communityInfectedRate_apply]; ring))
    (continuousOn_const.mul hcI₁)
    (fun s hs ↦ mul_pos hμ (hI₁_pos s hs))
    ((hb₁.and (ae_restrict_mem measurableSet_Icc)).mono fun s ⟨hs₁, hs⟩ ↦ by
      nlinarith [hs₁.1, (hI₁_pos s hs).le])

/-- Uniform upper bound `I₁(t) ≤ S₀ + I₁₀` on `[0, T]` along any Carathéodory epidemic trajectory.
-/
theorem communityInfected_le_of_isCaratheodoryEpidemicTrajectory
    {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hT : 0 ≤ T) (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hp : 0 ≤ p) (hθ : 0 ≤ θ) (hu₂max : u₂max ≤ 1)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀) :
    ∀ t ∈ Icc 0 T, I₁ t ≤ S₀ + I₁₀ := by
  have hS_pos := susceptible_pos_of_isCaratheodoryEpidemicTrajectory htraj hT hS₀
  obtain ⟨hI₁_pos, hu₁_int, hb₁, hcI₁⟩ :=
    community_control_setup htraj hu hT hβ hp hθ hu₂max hS₀ hI₁₀ hI₂₀
  rw [isCaratheodoryEpidemicTrajectory_iff] at htraj
  rcases htraj with ⟨hS0, hI₁0, _, _, _, hacS, hacI₁, _, _, _, hderiv⟩
  have hg_int : IntegrableOn (fun s ↦ (μ + u₁ s) * I₁ s) (Icc 0 T) :=
    integrableOn_mul_continuousOn_right
      (((integrableOn_const (C := μ) (hs := measure_Icc_lt_top.ne)).add hu₁_int).congr
        (Eventually.of_forall fun _ ↦ rfl)) hcI₁
  have hmono := monotoneOn_of_ac_and_ae_hasDerivAt_nonneg (f := fun t ↦ -(S t + I₁ t))
    hT (((hacS.add hacI₁).neg).congr fun _ _ ↦ rfl) hg_int
    (hderiv.mono fun t ht ↦ ((ht.1.add ht.2.1).neg).congr_deriv
      (by simp only [susceptibleRate_apply, communityInfectedRate_apply]; ring))
    ((hb₁.and (ae_restrict_mem measurableSet_Icc)).mono fun s ⟨hs₁, hs⟩ ↦
      mul_nonneg (add_nonneg hμ hs₁.1) (hI₁_pos s hs).le)
  intro t ht
  have hle := hmono (left_mem_Icc.mpr hT) ht ht.1
  dsimp only at hle
  linarith [hS0, hI₁0, hS_pos t ht]

/-- Monotonicity of cumulative community control resource consumption `U₁` on `[0, T]`. -/
theorem monotoneOn_communityResource
    {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hT : 0 ≤ T) (hβ : 0 ≤ β) (hp : 0 ≤ p) (hθ : 0 ≤ θ) (hu₂max : u₂max ≤ 1)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀) :
    MonotoneOn U₁ (Icc 0 T) := by
  obtain ⟨hI₁_pos, hu₁_int, hb₁, hcI₁⟩ :=
    community_control_setup htraj hu hT hβ hp hθ hu₂max hS₀ hI₁₀ hI₂₀
  rw [isCaratheodoryEpidemicTrajectory_iff] at htraj
  rcases htraj with ⟨_, _, _, _, _, _, _, _, hacU₁, _, hderiv⟩
  have hiU₁ : IntegrableOn (fun s ↦ communityResourceRate (I₁ s) (u₁ s)) (Icc 0 T) := by
    simpa only [communityResourceRate_apply] using integrableOn_mul_continuousOn_right hu₁_int hcI₁
  exact monotoneOn_of_ac_and_ae_hasDerivAt_nonneg hT hacU₁ hiU₁
    (hderiv.mono fun _ h ↦ h.2.2.2.1)
    ((hb₁.and (ae_restrict_mem measurableSet_Icc)).mono fun s ⟨hs₁, hs⟩ ↦ by
      simp only [communityResourceRate_apply]
      exact mul_nonneg hs₁.1 (hI₁_pos s hs).le)

/-- Nonnegativity `0 ≤ U₁(t)` on `[0, T]` along any Carathéodory epidemic trajectory. -/
theorem communityResource_nonneg
    {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hT : 0 ≤ T) (hβ : 0 ≤ β) (hp : 0 ≤ p) (hθ : 0 ≤ θ) (hu₂max : u₂max ≤ 1)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀) :
    ∀ t ∈ Icc 0 T, 0 ≤ U₁ t := by
  have hmono := monotoneOn_communityResource htraj hu hT hβ hp hθ hu₂max hS₀ hI₁₀ hI₂₀
  rw [isCaratheodoryEpidemicTrajectory_iff] at htraj
  intro t ht
  simpa only [htraj.2.2.2.1] using hmono (left_mem_Icc.mpr hT) ht ht.1

/-- Uniform upper bound `U₁(t) ≤ u₁max * (S₀ + I₁₀) * T` on `[0, T]` along any Carathéodory
epidemic trajectory. -/
theorem communityResource_le_of_isCaratheodoryEpidemicTrajectory
    {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hT : 0 ≤ T) (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hp : 0 ≤ p) (hθ : 0 ≤ θ)
    (hu₁max : 0 ≤ u₁max) (hu₂max : u₂max ≤ 1)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀) :
    ∀ t ∈ Icc 0 T, U₁ t ≤ u₁max * (S₀ + I₁₀) * T := by
  have hI₁_pos := communityInfected_pos_of_isCaratheodoryEpidemicTrajectory
    htraj hu hT hβ hp hθ hu₂max hS₀ hI₁₀ hI₂₀
  have hI₁_le := communityInfected_le_of_isCaratheodoryEpidemicTrajectory
    htraj hu hT hβ hμ hp hθ hu₂max hS₀ hI₁₀ hI₂₀
  obtain ⟨_, hcI₁, _, _, _, hint_eq⟩ :=
    (isCaratheodoryEpidemicTrajectory_iff_integral hT hu).mp htraj
  obtain ⟨hu₁_int, _⟩ := integrableOn_controls_of_measurableAdmissible hu
  rw [isMeasurableAdmissibleControl_iff] at hu
  rcases hu with ⟨_, _, hb₁, _⟩
  have hiU₁ : IntegrableOn (fun s ↦ communityResourceRate (I₁ s) (u₁ s)) (Icc 0 T) := by
    simpa only [communityResourceRate_apply] using integrableOn_mul_continuousOn_right hu₁_int hcI₁
  intro t ht
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  rw [(hint_eq t ht).2.2.2.1]
  have hle_ae : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      communityResourceRate (I₁ s) (u₁ s) ≤ u₁max * (S₀ + I₁₀) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hb₁,
      ae_restrict_mem measurableSet_Icc] with s hs₁ hst
    simp only [communityResourceRate_apply]
    exact mul_le_mul hs₁.2 (hI₁_le s (hsub hst)) (hI₁_pos s (hsub hst)).le hu₁max
  calc (∫ s in (0 : ℝ)..t, communityResourceRate (I₁ s) (u₁ s))
    _ ≤ ∫ _ in (0 : ℝ)..t, u₁max * (S₀ + I₁₀) :=
        intervalIntegral.integral_mono_ae_restrict ht.1
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hiU₁.mono_set hsub))
          intervalIntegrable_const hle_ae
    _ = u₁max * (S₀ + I₁₀) * t := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    _ ≤ u₁max * (S₀ + I₁₀) * T :=
        mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hu₁max (by linarith))

/-- Strict increase of `U₁` on `[0, T]` whenever `u₁ = u₁max > 0` almost everywhere on `[0, T]`. -/
theorem strictMonoOn_communityResource_of_eq_max
    {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hT : 0 ≤ T) (hβ : 0 ≤ β) (hp : 0 ≤ p) (hθ : 0 ≤ θ)
    (hu₁max : 0 < u₁max) (hu₂max : u₂max ≤ 1)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀)
    (hu₁_eq : u₁ =ᵐ[volume.restrict (Icc 0 T)] fun _ ↦ u₁max) :
    StrictMonoOn U₁ (Icc 0 T) := by
  have hI₁_pos := communityInfected_pos_of_isCaratheodoryEpidemicTrajectory
    htraj hu hT hβ hp hθ hu₂max hS₀ hI₁₀ hI₂₀
  obtain ⟨hu₁_int, _⟩ := integrableOn_controls_of_measurableAdmissible hu
  rw [isCaratheodoryEpidemicTrajectory_iff] at htraj
  rcases htraj with ⟨_, _, _, _, _, _, hacI₁, _, hacU₁, _, hderiv⟩
  have hcI₁ : ContinuousOn I₁ (Icc 0 T) := uIcc_of_le hT ▸ hacI₁.continuousOn
  have hiU₁ : IntegrableOn (fun s ↦ communityResourceRate (I₁ s) (u₁ s)) (Icc 0 T) := by
    simpa only [communityResourceRate_apply] using integrableOn_mul_continuousOn_right hu₁_int hcI₁
  exact strictMonoOn_of_ac_and_ae_hasDerivAt_ge_pos (h := fun s ↦ u₁max * I₁ s)
    hT hacU₁ hiU₁ (hderiv.mono fun _ h ↦ h.2.2.2.1)
    (continuousOn_const.mul hcI₁)
    (fun s hs ↦ mul_pos hu₁max (hI₁_pos s hs))
    (hu₁_eq.mono fun s hs ↦ by simp only [communityResourceRate_apply, hs]; exact le_rfl)

/-- Terminal lower bound `u₁max * I₁₀ * T * exp (-(μ + u₁max) * T) ≤ U₁(T)` when `u₁ = u₁max > 0`
almost everywhere on `[0, T]`. -/
theorem communityResource_terminal_ge_of_eq_max
    {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hT : 0 ≤ T) (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hp : 0 ≤ p) (hθ : 0 ≤ θ)
    (hu₁max : 0 < u₁max) (hu₂max : u₂max ≤ 1)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀)
    (hu₁_eq : u₁ =ᵐ[volume.restrict (Icc 0 T)] fun _ ↦ u₁max) :
    u₁max * I₁₀ * T * Real.exp (-(μ + u₁max) * T) ≤ U₁ T := by
  have hI₁_ge := communityInfected_ge_exp_of_isCaratheodoryEpidemicTrajectory
    htraj hu hT hβ hp hθ hu₂max hS₀ hI₁₀ hI₂₀
  obtain ⟨_, hcI₁, _, _, _, hint_eq⟩ :=
    (isCaratheodoryEpidemicTrajectory_iff_integral hT hu).mp htraj
  obtain ⟨hu₁_int, _⟩ := integrableOn_controls_of_measurableAdmissible hu
  have hiU₁ : IntegrableOn (fun s ↦ communityResourceRate (I₁ s) (u₁ s)) (Icc 0 T) := by
    simpa only [communityResourceRate_apply] using integrableOn_mul_continuousOn_right hu₁_int hcI₁
  rw [(hint_eq T (right_mem_Icc.mpr hT)).2.2.2.1]
  have hge_ae : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      u₁max * I₁₀ * Real.exp (-(μ + u₁max) * T) ≤ communityResourceRate (I₁ s) (u₁ s) := by
    filter_upwards [hu₁_eq, ae_restrict_mem measurableSet_Icc] with s hs₁ hs
    simp only [communityResourceRate_apply, hs₁]
    have hexp_le : Real.exp (-(μ + u₁max) * T) ≤ Real.exp (-(μ + u₁max) * s) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.2, hu₁max.le])
    calc u₁max * I₁₀ * Real.exp (-(μ + u₁max) * T)
      _ = u₁max * (I₁₀ * Real.exp (-(μ + u₁max) * T)) := by ring
      _ ≤ u₁max * (I₁₀ * Real.exp (-(μ + u₁max) * s)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_le hI₁₀.le) hu₁max.le
      _ ≤ u₁max * I₁ s := mul_le_mul_of_nonneg_left (hI₁_ge s hs) hu₁max.le
  calc u₁max * I₁₀ * T * Real.exp (-(μ + u₁max) * T)
    _ = ∫ _ in (0 : ℝ)..T, u₁max * I₁₀ * Real.exp (-(μ + u₁max) * T) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
    _ ≤ ∫ s in (0 : ℝ)..T, communityResourceRate (I₁ s) (u₁ s) :=
        intervalIntegral.integral_mono_ae_restrict hT intervalIntegrable_const
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hiU₁) hge_ae

/-- Monotonicity of cumulative traveller quarantine resource consumption `U₂` on `[0, T]`. -/
theorem monotoneOn_travellerResource
    {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hT : 0 ≤ T) (hθ : 0 ≤ θ) :
    MonotoneOn U₂ (Icc 0 T) := by
  obtain ⟨_, hu₂_int⟩ := integrableOn_controls_of_measurableAdmissible hu
  rw [isMeasurableAdmissibleControl_iff] at hu
  rcases hu with ⟨_, _, _, hb₂⟩
  rw [isCaratheodoryEpidemicTrajectory_iff] at htraj
  rcases htraj with ⟨_, _, _, _, _, _, _, _, _, hacU₂, hderiv⟩
  have hiU₂ : IntegrableOn (fun s ↦ travellerResourceRate θ (u₂ s)) (Icc 0 T) :=
    (hu₂_int.const_mul θ).congr (Eventually.of_forall fun _ ↦ by simp [travellerResourceRate_apply])
  exact monotoneOn_of_ac_and_ae_hasDerivAt_nonneg hT hacU₂ hiU₂
    (hderiv.mono fun _ h ↦ h.2.2.2.2)
    (hb₂.mono fun _ hs ↦ by simp only [travellerResourceRate_apply]; exact mul_nonneg hθ hs.1)

/-- Nonnegativity `0 ≤ U₂(t)` on `[0, T]` along any Carathéodory epidemic trajectory. -/
theorem travellerResource_nonneg
    {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hT : 0 ≤ T) (hθ : 0 ≤ θ) :
    ∀ t ∈ Icc 0 T, 0 ≤ U₂ t := by
  have hmono := monotoneOn_travellerResource htraj hu hT hθ
  rw [isCaratheodoryEpidemicTrajectory_iff] at htraj
  intro t ht
  simpa only [htraj.2.2.2.2.1] using hmono (left_mem_Icc.mpr hT) ht ht.1

/-- Uniform upper bound `U₂(t) ≤ θ * u₂max * T` on `[0, T]` along any Carathéodory epidemic
trajectory. -/
theorem travellerResource_le_of_isCaratheodoryEpidemicTrajectory
    {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hT : 0 ≤ T) (hθ : 0 ≤ θ) (hu₂max : 0 ≤ u₂max) :
    ∀ t ∈ Icc 0 T, U₂ t ≤ θ * u₂max * T := by
  obtain ⟨_, _, _, _, _, hint_eq⟩ := (isCaratheodoryEpidemicTrajectory_iff_integral hT hu).mp htraj
  obtain ⟨_, hu₂_int⟩ := integrableOn_controls_of_measurableAdmissible hu
  rw [isMeasurableAdmissibleControl_iff] at hu
  rcases hu with ⟨_, _, _, hb₂⟩
  have hiU₂ : IntegrableOn (fun s ↦ travellerResourceRate θ (u₂ s)) (Icc 0 T) :=
    (hu₂_int.const_mul θ).congr (Eventually.of_forall fun _ ↦ by simp [travellerResourceRate_apply])
  intro t ht
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  rw [(hint_eq t ht).2.2.2.2]
  calc (∫ s in (0 : ℝ)..t, travellerResourceRate θ (u₂ s))
    _ ≤ ∫ _ in (0 : ℝ)..t, θ * u₂max :=
        intervalIntegral.integral_mono_ae_restrict ht.1
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hiU₂.mono_set hsub))
          intervalIntegrable_const
          ((ae_restrict_of_ae_restrict_of_subset hsub hb₂).mono fun _ hs ↦ by
            simp only [travellerResourceRate_apply]; exact mul_le_mul_of_nonneg_left hs.2 hθ)
    _ = θ * u₂max * t := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    _ ≤ θ * u₂max * T := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hθ hu₂max)

/-- Conservation identity `outbreakCost β T S I₁ I₂ = S₀ - S(T)` along any Carathéodory epidemic
trajectory on `[0, T]` (`0 ≤ T`). -/
theorem outbreakCost_eq_sub_susceptible
    {β μ θ p γ T S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hT : 0 ≤ T) :
    outbreakCost β T S I₁ I₂ = S₀ - S T := by
  rw [isCaratheodoryEpidemicTrajectory_iff] at htraj
  rcases htraj with ⟨hS0, _, _, _, _, hacS, hacI₁, hacI₂, _, _, hderiv⟩
  have hcS : ContinuousOn S (Icc 0 T) := uIcc_of_le hT ▸ hacS.continuousOn
  have hcI₁ : ContinuousOn I₁ (Icc 0 T) := uIcc_of_le hT ▸ hacI₁.continuousOn
  have hcI₂ : ContinuousOn I₂ (Icc 0 T) := uIcc_of_le hT ▸ hacI₂.continuousOn
  have hiS : IntegrableOn (fun s ↦ susceptibleRate β (S s) (I₁ s) (I₂ s)) (Icc 0 T) := by
    have hc : ContinuousOn (fun s ↦ susceptibleRate β (S s) (I₁ s) (I₂ s)) (Icc 0 T) := by
      simp only [susceptibleRate_apply]
      exact ((continuousOn_const (c := -β)).mul hcS).mul (hcI₁.add hcI₂)
    exact hc.integrableOn_Icc
  have heqS := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT hiS).mp ⟨hacS, hderiv.mono fun _ h ↦ h.1⟩ T (right_mem_Icc.mpr hT)
  have hneg : (∫ s in (0 : ℝ)..T, susceptibleRate β (S s) (I₁ s) (I₂ s)) =
      -outbreakCost β T S I₁ I₂ := by
    rw [outbreakCost_apply, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ ↦ by simp only [susceptibleRate_apply]; ring
  rw [hS0, hneg] at heqS
  linarith

/-- Strict positivity `0 < outbreakCost β T S I₁ I₂` on a positive horizon `0 < T`. -/
theorem outbreakCost_pos_of_isCaratheodoryEpidemicTrajectory
    {β μ θ p γ u₁max u₂max T S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (hT : 0 < T) (hβ : 0 < β) (hp : 0 ≤ p) (hθ : 0 ≤ θ) (hu₂max : u₂max ≤ 1)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀) :
    0 < outbreakCost β T S I₁ I₂ := by
  have hanti := strictAntiOn_susceptible_of_isCaratheodoryEpidemicTrajectory
    htraj hu hT.le hβ hp hθ hu₂max hS₀ hI₁₀ hI₂₀
  have hlt : S T < S 0 := hanti (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le) hT
  rw [outbreakCost_eq_sub_susceptible htraj hT.le]
  rw [isCaratheodoryEpidemicTrajectory_iff] at htraj
  linarith [htraj.1]

/-- Strict upper bound `outbreakCost β T S I₁ I₂ < S₀` when `S₀ > 0` and `0 ≤ T`. -/
theorem outbreakCost_lt_initial_of_isCaratheodoryEpidemicTrajectory
    {β μ θ p γ T S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hT : 0 ≤ T) (hS₀ : 0 < S₀) :
    outbreakCost β T S I₁ I₂ < S₀ := by
  have hST_pos := susceptible_pos_of_isCaratheodoryEpidemicTrajectory htraj hT hS₀ T
    (right_mem_Icc.mpr hT)
  rw [outbreakCost_eq_sub_susceptible htraj hT]
  linarith

end QualitativeInvariants

end Papers.arxiv_2608_08956

end
