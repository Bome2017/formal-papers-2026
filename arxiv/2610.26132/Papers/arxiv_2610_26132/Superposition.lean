module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karolína Sehnalová, "On the Peak
   Estimation of Scalar Polynomial Systems via Integrability", arXiv:2610.26132,
   https://arxiv.org/abs/2610.26132. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2610_26132.Defs
public import Papers.arxiv_2610_26132.SuperpositionCoords

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Papers.arxiv_2610_26132.SuperpositionReparam
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Superposition Principle for Weighted Compactified Scalar Dynamics

This module completes the proof of Proposition 1 (`prop:compactified_superposition`) of
*On the Peak Estimation of Scalar Polynomial Systems via Integrability*: every triple of finite
nonnegative Borel measures `(η₀, ν, ηT)` satisfying the support, mass, and weighted continuity
constraints (`IsWeightedContinuitySolution`) is represented by a probability measure `η_path` on
stopped physical-time trajectories `(τ, γ)` of the compactified dynamics
(`StoppedCompactifiedTrajectory`).

## Main declarations

- `Papers.«arxiv-2610.26132».compactified_superposition_principle`: representation of any feasible
  weighted continuity solution `(η₀, ν, ηT)` as the pushforward/superposition of a probability
  measure on `StoppedCompactifiedTrajectory`.
- `Papers.«arxiv-2610.26132».IsWeightedContinuitySolution.integral_liouville_eq_of_contDiffOn`:
  extension of the global `C^1` weighted continuity equation to `C^1` functions on open
  neighborhoods of `𝒦`.

## Source correspondence

Corresponds to `root.tex` (`arXiv:2610.26132`, Section 4,
`\label{prop:compactified_superposition}`, equations `\label{eq:superposition_coordinate_liouville}`
through `\label{eq:compactified_superposition_formula}`).
-/

public section

open Filter MeasureTheory Polynomial Set Topology
open scoped ContDiff ENNReal

namespace Papers.arxiv_2610_26132

/-! ### Main Superposition Theorem (`prop:compactified_superposition`) -/

/-- **Proposition 1 (`prop:compactified_superposition`)**: every feasible solution `(η₀, ν, ηT)` of
the weighted continuity equation (`IsWeightedContinuitySolution`) is represented by a probability
measure `η_path` on stopped physical-time trajectories
`StoppedCompactifiedTrajectory f q T xMin xMax` such that `η₀ = (e_0)_# η_path`,
`ηT = (e_T)_# η_path`, and for every bounded Borel function `h` on `compactSpaceTime q T`,
`∫ Y, h Y ∂ν = ∫ s, (∫ t in 0..s.tau, h (t, s.gamma t) * (s.gamma t).2 ^ (-ρ)) ∂η_path`. -/
theorem compactified_superposition_principle {f : ℝ[X]} {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {T xMin xMax C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    {η₀ ν ηT : Measure (ℝ × ℝ × ℝ)}
    (hsol : IsWeightedContinuitySolution f q T xMin xMax C η₀ ν ηT) :
    ∃ η_path : Measure (StoppedCompactifiedTrajectory f q T xMin xMax),
      IsProbabilityMeasure η_path ∧
      η₀ = η_path.map (fun s ↦ (0, s.gamma 0)) ∧
      ηT = η_path.map (fun s ↦ (s.tau, s.gamma s.tau)) ∧
      ∀ (h : ℝ × ℝ × ℝ → ℝ) (B : ℝ),
        Measurable h →
        (∀ Y ∈ compactSpaceTime q T, |h Y| ≤ B) →
        ∫ Y, h Y ∂ν =
          ∫ s, (∫ t in (0 : ℝ)..s.tau,
            h (t, s.gamma t) * (s.gamma t).2 ^ (-(integrabilityExponent f.natDegree : ℤ)))
            ∂η_path := by
  classical
  have hsol' := hsol
  obtain ⟨h0_prob, h1_fin, h2_fin, h0_supp, h1_supp, h2_supp, -, -⟩ := hsol'
  obtain ⟨S, hCS, hexit⟩ := exists_uniform_exit_time f hq hq0 hT hC
  have hS_pos : 0 < S := lt_of_le_of_lt hC hCS
  let m₀ : Measure (ℝ × ℝ) := η₀.map angleChartInv
  let mν : Measure (ℝ × ℝ) := ν.map angleChartInv
  let mT : Measure (ℝ × ℝ) := ηT.map angleChartInv
  have hm₀_fin : IsFiniteMeasure m₀ := Measure.isFiniteMeasure_map _ _
  have hmν_fin : IsFiniteMeasure mν := Measure.isFiniteMeasure_map _ _
  have hmT_fin : IsFiniteMeasure mT := Measure.isFiniteMeasure_map _ _
  have hm₀_prob : IsProbabilityMeasure m₀ :=
    (Measure.isProbabilityMeasure_map_iff measurable_angleChartInv.aemeasurable).mpr h0_prob
  have hmT_prob : IsProbabilityMeasure mT := by
    have h1 := angle_continuity_equation hq hq0 hT hsol (contDiff_const (c := (1 : ℝ)))
    have h0_fd : ∀ p, fderiv ℝ (fun _ : ℝ × ℝ ↦ (1 : ℝ)) p (extArtField f q p) = 0 := fun p ↦ by
      rw [fderiv_const_apply]; rfl
    simp_rw [h0_fd] at h1
    simp only [integral_zero, integral_const, smul_eq_mul, mul_one, probReal_univ] at h1
    refine ⟨?_⟩
    have hfin := measure_ne_top mT univ
    have hreal : mT.real univ = 1 := by linarith
    rw [← ENNReal.ofReal_toReal hfin]
    change ENNReal.ofReal (mT.real univ) = 1
    rw [hreal, ENNReal.ofReal_one]
  let R_α := reachableAngleSet f q T xMin xMax S
  let D_α := characteristicAngleDomain f q T xMin xMax S
  obtain ⟨hR_comp, hmν_diff, hmT_diff⟩ :=
    superposition_concentration hq hq0 hT hC hCS hexit hsol
  have hB_comp : IsCompact (angleBox T) := isCompact_Icc.prod isCompact_Icc
  have hmν_box : mν (angleBox T)ᶜ = 0 := by
    dsimp [mν]
    rw [Measure.map_apply measurable_angleChartInv hB_comp.isClosed.isOpen_compl.measurableSet]
    refine measure_mono_null ?_ h1_supp
    intro Y hY hmem
    exact hY (angleChartInv_mem hmem)
  have hmT_box : mT (angleBox T)ᶜ = 0 := by
    dsimp [mT]
    rw [Measure.map_apply measurable_angleChartInv hB_comp.isClosed.isOpen_compl.measurableSet]
    refine measure_mono_null ?_ h2_supp
    intro Y hY hmem
    exact hY (angleChartInv_mem hmem)
  have hmν_R : mν R_αᶜ = 0 :=
    measure_mono_null (fun p hp ↦ by
      by_cases hB : p ∈ angleBox T
      · exact Or.inr ⟨hB, hp⟩
      · exact Or.inl hB)
      (measure_union_null hmν_box hmν_diff)
  have hmT_R : mT R_αᶜ = 0 :=
    measure_mono_null (fun p hp ↦ by
      by_cases hB : p ∈ angleBox T
      · exact Or.inr ⟨hB, hp⟩
      · exact Or.inl hB)
      (measure_union_null hmT_box hmT_diff)
  obtain ⟨hI0_comp, hI0_sub⟩ := initialAngleSet_isCompact_and_subset hq hq0 xMin xMax
  let K₀_α : Set (ℝ × ℝ) := {(0 : ℝ)} ×ˢ initialAngleSet q xMin xMax
  have hK₀_comp : IsCompact K₀_α := isCompact_singleton.prod hI0_comp
  have hm₀_K₀ : m₀ K₀_αᶜ = 0 := by
    dsimp [m₀]
    rw [Measure.map_apply measurable_angleChartInv hK₀_comp.isClosed.isOpen_compl.measurableSet]
    refine measure_mono_null ?_ h0_supp
    intro Y hY hinit
    rw [mem_compactInitialSpaceTime_iff] at hinit
    exact hY ⟨by rw [angleChartInv_fst, mem_singleton_iff]; exact hinit.1,
      ⟨Y.2, hinit.2, (angleChartInv_snd Y).symm⟩⟩
  have hK₀_sub_R : K₀_α ⊆ R_α := by
    rintro ⟨t₀, α₀⟩ ⟨rfl, hα₀⟩
    have hα_ioo := hI0_sub hα₀
    have hbox : (0, α₀) ∈ angleBox T := ⟨⟨le_rfl, hT.le⟩, ⟨hα_ioo.1.le, hα_ioo.2.le⟩⟩
    exact ⟨⟨(0, (0, α₀)), ⟨⟨le_rfl, hS_pos.le⟩, ⟨rfl, hα₀⟩⟩, artFlow_zero f q _⟩, hbox⟩
  have hm₀_R : m₀ R_αᶜ = 0 := measure_mono_null (compl_subset_compl.mpr hK₀_sub_R) hm₀_K₀
  obtain ⟨U, F_inv, hU_open, hR_sub_U, hFinv_meas, hFinv_cd, hFinv_left, hFinv_right⟩ :=
    exists_characteristic_inverse f hq hq0 hT
  obtain ⟨χ, hχ_cd, -, hχ_one, -, hχ_tsupp⟩ := hR_comp.exists_contDiff_cutoff hU_open hR_sub_U
  let ν_hat : Measure (ℝ × ℝ) := mν.map F_inv
  let η_hat_T : Measure (ℝ × ℝ) := mT.map F_inv
  let η_hat_0 : Measure (ℝ × ℝ) := m₀.map F_inv
  have hηT_hat_prob : IsProbabilityMeasure η_hat_T :=
    (Measure.isProbabilityMeasure_map_iff hFinv_meas.aemeasurable).mpr hmT_prob
  have hη0_hat_prob : IsProbabilityMeasure η_hat_0 :=
    (Measure.isProbabilityMeasure_map_iff hFinv_meas.aemeasurable).mpr hm₀_prob
  have hcoord_liouv : ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ 1 g →
      ∫ u, fderiv ℝ g u (0, 1) ∂ν_hat = (∫ u, g u ∂η_hat_T) - ∫ u, g u ∂η_hat_0 := by
    intro g hg
    let ψ : ℝ × ℝ → ℝ := fun p ↦ if p ∈ U then χ p * g (F_inv p) else 0
    have hψ_cd : ContDiff ℝ 1 ψ := by
      rw [contDiff_iff_contDiffAt]
      intro p
      by_cases hpU : p ∈ U
      · have hcd_U : ContDiffOn ℝ 1 (fun q ↦ χ q * g (F_inv q)) U :=
          ((hχ_cd.of_le (by simp)).contDiffOn).mul (hg.comp_contDiffOn hFinv_cd)
        exact ((hcd_U.contDiffAt (hU_open.mem_nhds hpU)).congr_of_eventuallyEq
          (Filter.mem_of_superset (hU_open.mem_nhds hpU) fun q hqU ↦ by
            change ψ q = χ q * g (F_inv q)
            simp only [ψ, hqU, ↓reduceIte]))
      · have hp_c : p ∈ (tsupport χ)ᶜ := fun hm ↦ hpU (hχ_tsupp hm)
        have hc_open : IsOpen (tsupport χ)ᶜ := (isClosed_tsupport χ).isOpen_compl
        exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          (Filter.mem_of_superset (hc_open.mem_nhds hp_c) fun q hq_c ↦ by
            change q ∉ tsupport χ at hq_c
            by_cases hqU : q ∈ U
            · simp [ψ, hqU, image_eq_zero_of_notMem_tsupport hq_c]
            · simp [ψ, hqU])
    have hψ_eq_R : ∀ p ∈ R_α,
        ψ p = g (F_inv p) ∧ fderiv ℝ ψ p (extArtField f q p) = fderiv ℝ g (F_inv p) (0, 1) := by
      intro p hpR
      let V := U ∩ interior (χ ⁻¹' {1})
      have hV_open : IsOpen V := hU_open.inter isOpen_interior
      have hpV : p ∈ V := ⟨hR_sub_U hpR, hχ_one hpR⟩
      have hev : ψ =ᶠ[𝓝 p] fun q ↦ g (F_inv q) := by
        filter_upwards [hV_open.mem_nhds hpV] with r hr
        have hχ1 : χ r = 1 := interior_subset hr.2
        simp [ψ, hr.1, hχ1]
      have hgF_diff : HasFDerivAt (fun q ↦ g (F_inv q))
          ((fderiv ℝ g (F_inv p)).comp (fderiv ℝ F_inv p)) p := by
        have hF_diff : HasFDerivAt F_inv (fderiv ℝ F_inv p) p :=
          ((hFinv_cd.differentiableOn one_ne_zero).differentiableAt
            (hU_open.mem_nhds (hR_sub_U hpR))).hasFDerivAt
        exact ((hg.differentiable one_ne_zero (F_inv p)).hasFDerivAt).comp p hF_diff
      have hψ_fd : fderiv ℝ ψ p = (fderiv ℝ g (F_inv p)).comp (fderiv ℝ F_inv p) :=
        (hgF_diff.congr_of_eventuallyEq hev).fderiv
      refine ⟨hev.eq_of_nhds, ?_⟩
      rw [hψ_fd, ContinuousLinearMap.comp_apply, (hFinv_right p hpR).2.2]
    have hcont_ψ := angle_continuity_equation hq hq0 hT hsol hψ_cd
    have hψ_d_cont : Continuous (fun p ↦ fderiv ℝ ψ p (extArtField f q p)) :=
      (hψ_cd.continuous_fderiv one_ne_zero).clm_apply (contDiff_extArtField f hq hq0).continuous
    have hg_d_cont : Continuous (fun u ↦ fderiv ℝ g u (0, 1)) :=
      (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hL_eq : ∫ u, fderiv ℝ g u (0, 1) ∂ν_hat =
        ∫ p, fderiv ℝ ψ p (extArtField f q p) ∂mν := by
      rw [integral_map hFinv_meas.aemeasurable hg_d_cont.aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [ae_iff.mpr hmν_R] with p hp
      exact (hψ_eq_R p hp).2.symm
    have hT_eq : ∫ u, g u ∂η_hat_T = ∫ p, ψ p ∂mT := by
      rw [integral_map hFinv_meas.aemeasurable hg.continuous.aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [ae_iff.mpr hmT_R] with p hp
      exact (hψ_eq_R p hp).1.symm
    have h0_eq : ∫ u, g u ∂η_hat_0 = ∫ p, ψ p ∂m₀ := by
      rw [integral_map hFinv_meas.aemeasurable hg.continuous.aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [ae_iff.mpr hm₀_R] with p hp
      exact (hψ_eq_R p hp).1.symm
    rw [hL_eq, hT_eq, h0_eq, hcont_ψ]
  have hD_comp : IsCompact D_α := by
    have hF_cont : Continuous (fun u : ℝ × ℝ ↦ artFlow f q u.2 (0, u.1)) :=
      (contDiff_artFlow f hq hq0).continuous.comp
        (continuous_snd.prodMk (continuous_const.prodMk continuous_fst))
    exact (hI0_comp.prod isCompact_Icc).inter_right (hB_comp.isClosed.preimage hF_cont)
  have hηT_hat_D : η_hat_T D_αᶜ = 0 := by
    dsimp [η_hat_T]
    rw [Measure.map_apply hFinv_meas hD_comp.isClosed.isOpen_compl.measurableSet]
    refine measure_mono_null ?_ hmT_R
    intro p hp hpR
    exact hp (hFinv_right p hpR).1
  have hη0_hat_init : η_hat_0 (initialAngleSet q xMin xMax ×ˢ {(0 : ℝ)})ᶜ = 0 := by
    dsimp [η_hat_0]
    have hclosed : IsClosed (initialAngleSet q xMin xMax ×ˢ {(0 : ℝ)}) :=
      hI0_comp.isClosed.prod isClosed_singleton
    rw [Measure.map_apply hFinv_meas hclosed.isOpen_compl.measurableSet]
    refine measure_mono_null ?_ hm₀_K₀
    intro p hp hpK₀
    obtain ⟨ht0, hα₀⟩ := hpK₀
    rw [mem_singleton_iff] at ht0
    have hp_eq : p = artFlow f q 0 (0, p.2) := by rw [artFlow_zero]; exact Prod.ext ht0 rfl
    have hu_D : (p.2, (0 : ℝ)) ∈ D_α := by
      refine ⟨⟨hα₀, ⟨le_rfl, hS_pos.le⟩⟩, ?_⟩
      rw [← hp_eq]
      have hα_ioo := hI0_sub hα₀
      exact ⟨⟨by rw [ht0], by rw [ht0]; exact hT.le⟩, ⟨hα_ioo.1.le, hα_ioo.2.le⟩⟩
    have hF := (hFinv_left (p.2, 0) hu_D).2
    rw [← hp_eq] at hF
    apply hp
    rw [hF]
    exact ⟨hα₀, rfl⟩
  have hm_eq_fst : η_hat_T.map Prod.fst = η_hat_0.map Prod.fst := by
    let My : ℝ := Real.pi / 2 + 1
    have hMy : 0 < My := by dsimp [My]; linarith [Real.pi_pos]
    have hT_supp : (η_hat_T.map Prod.fst) (Icc (-My) My)ᶜ = 0 := by
      rw [Measure.map_apply measurable_fst isCompact_Icc.isClosed.isOpen_compl.measurableSet]
      refine measure_mono_null ?_ hηT_hat_D
      intro u hu huD
      have hioo := hI0_sub huD.1.1
      dsimp [My] at hu
      exact hu ⟨by linarith [hioo.1], by linarith [hioo.2]⟩
    have h0_supp_y : (η_hat_0.map Prod.fst) (Icc (-My) My)ᶜ = 0 := by
      rw [Measure.map_apply measurable_fst isCompact_Icc.isClosed.isOpen_compl.measurableSet]
      refine measure_mono_null ?_ hη0_hat_init
      intro u hu hu_init
      have hioo := hI0_sub hu_init.1
      dsimp [My] at hu
      exact hu ⟨by linarith [hioo.1], by linarith [hioo.2]⟩
    refine measure_eq_of_integral_contDiff_1d hMy inferInstance inferInstance hT_supp h0_supp_y
      fun w hw ↦ ?_
    rw [integral_map measurable_fst.aemeasurable hw.continuous.aestronglyMeasurable,
      integral_map measurable_fst.aemeasurable hw.continuous.aestronglyMeasurable]
    have h1 := hcoord_liouv (fun u ↦ w u.1) (hw.comp contDiff_fst)
    have hfd0 : ∀ u : ℝ × ℝ, fderiv ℝ (fun v : ℝ × ℝ ↦ w v.1) u (0, 1) = 0 := fun u ↦ by
      have hfst : HasFDerivAt (fun v : ℝ × ℝ ↦ v.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) u :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      have hcomp : fderiv ℝ (fun v : ℝ × ℝ ↦ w v.1) u =
          (fderiv ℝ w u.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
        ((hw.differentiable one_ne_zero u.1).hasFDerivAt.comp u hfst).fderiv
      simp [hcomp]
    simp only [hfd0, integral_zero] at h1
    linarith
  have hD_ne : D_α.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h1 : η_hat_T univ = 0 := by
      rw [← compl_empty, ← hempty]
      exact hηT_hat_D
    simp at h1
  let uBase := hD_ne.some
  have huBase : uBase ∈ D_α := hD_ne.some_mem
  let sBase := reparametrizeAngleTrajectory f hq hq0 hT huBase
  let P : ℝ × ℝ → StoppedCompactifiedTrajectory f q T xMin xMax :=
    fun u ↦ if hu : u ∈ D_α then reparametrizeAngleTrajectory f hq hq0 hT hu else sBase
  have hP_meas : Measurable P := measurable_reparametrizeAngleTrajectory hq hq0 hT sBase
  let η_path : Measure (StoppedCompactifiedTrajectory f q T xMin xMax) := η_hat_T.map P
  have hη_path_prob : IsProbabilityMeasure η_path :=
    (Measure.isProbabilityMeasure_map_iff hP_meas.aemeasurable).mpr hηT_hat_prob
  have h0_eq_path : η₀ = η_path.map (fun s ↦ (0, s.gamma 0)) := by
    have hmeas_e0 : Measurable (fun s : StoppedCompactifiedTrajectory f q T xMin xMax ↦
        ((0 : ℝ), s.gamma 0)) := measurable_stoppedTrajectory_init f q T xMin xMax
    have he0_eq : (fun u ↦ ((0 : ℝ), (P u).gamma 0)) =ᵐ[η_hat_T]
        (fun u ↦ angleChartMap q (0, u.1)) := by
      filter_upwards [ae_iff.mpr hηT_hat_D] with u hu
      dsimp [P]
      rw [dite_eq_left hu]
      exact reparametrizeAngleTrajectory_init hq hq0 hT hu
    have hmap_fst_y : η_hat_T.map (fun u : ℝ × ℝ ↦ angleChartMap q (0, u.1)) =
        η_hat_0.map (fun u : ℝ × ℝ ↦ angleChartMap q (0, u.1)) := by
      have hc : Measurable (fun y : ℝ ↦ angleChartMap q (0, y)) :=
        ((contDiff_angleChartMap hq hq0).continuous.comp
          (continuous_const.prodMk continuous_id)).measurable
      rw [show (fun u : ℝ × ℝ ↦ angleChartMap q (0, u.1)) =
            (fun y : ℝ ↦ angleChartMap q (0, y)) ∘ Prod.fst from rfl,
        ← Measure.map_map hc measurable_fst, hm_eq_fst, Measure.map_map hc measurable_fst]
    have hback_0 : η_hat_0.map (fun u : ℝ × ℝ ↦ angleChartMap q (0, u.1)) = η₀ := by
      have h0_eq_map : ((fun u : ℝ × ℝ ↦ angleChartMap q (0, u.1)) ∘ F_inv) =ᵐ[m₀]
          angleChartMap q := by
        filter_upwards [ae_iff.mpr hm₀_K₀] with p hp
        obtain ⟨hp1, hp2⟩ := hp
        rw [mem_singleton_iff] at hp1
        have hp_eq : p = artFlow f q 0 (0, p.2) := by rw [artFlow_zero]; exact Prod.ext hp1 rfl
        have hu_D : (p.2, (0 : ℝ)) ∈ D_α := by
          refine ⟨⟨hp2, ⟨le_rfl, hS_pos.le⟩⟩, ?_⟩
          rw [← hp_eq]
          have hα_ioo := hI0_sub hp2
          exact ⟨⟨by rw [hp1], by rw [hp1]; exact hT.le⟩, ⟨hα_ioo.1.le, hα_ioo.2.le⟩⟩
        have hF := (hFinv_left (p.2, 0) hu_D).2
        rw [← hp_eq] at hF
        simp only [Function.comp_apply, hF]
        exact congrArg (angleChartMap q) (Prod.ext hp1.symm rfl)
      have hchart_id : (angleChartMap q ∘ angleChartInv) =ᵐ[η₀] id := by
        filter_upwards [ae_iff.mpr h0_supp] with Y hY
        rw [mem_compactInitialSpaceTime_iff, mem_compactInitialSet_iff] at hY
        have hY_st : Y ∈ compactSpaceTime q T := ⟨⟨hY.1.ge, hY.1.le.trans hT.le⟩, hY.2.1⟩
        exact angleChartMap_angleChartInv hq hq0 hY_st
      have hm_y : Measurable (fun u : ℝ × ℝ ↦ angleChartMap q (0, u.1)) :=
        ((contDiff_angleChartMap hq hq0).continuous.comp
          (continuous_const.prodMk continuous_fst)).measurable
      dsimp [η_hat_0, m₀]
      rw [Measure.map_map hm_y hFinv_meas, Measure.map_congr h0_eq_map,
        Measure.map_map (contDiff_angleChartMap hq hq0).continuous.measurable
          measurable_angleChartInv,
        Measure.map_congr hchart_id, Measure.map_id]
    dsimp [η_path]
    rw [Measure.map_map hmeas_e0 hP_meas]
    change η₀ = η_hat_T.map (fun u ↦ ((0 : ℝ), (P u).gamma 0))
    rw [Measure.map_congr he0_eq, hmap_fst_y, hback_0]
  have hT_eq_path : ηT = η_path.map (fun s ↦ (s.tau, s.gamma s.tau)) := by
    have hmeas_eT : Measurable (fun s : StoppedCompactifiedTrajectory f q T xMin xMax ↦
        (s.tau, s.gamma s.tau)) := measurable_stoppedTrajectory_term f q T xMin xMax
    have heT_eq : ((fun s : StoppedCompactifiedTrajectory f q T xMin xMax ↦ (s.tau, s.gamma s.tau))
        ∘ P ∘ F_inv) =ᵐ[mT] angleChartMap q := by
      filter_upwards [ae_iff.mpr hmT_R] with p hpR
      obtain ⟨huD, hflow, -⟩ := hFinv_right p hpR
      have huD' : F_inv p ∈ D_α := huD
      simp only [Function.comp_apply, P]
      rw [dite_eq_left huD']
      rw [reparametrizeAngleTrajectory_term hq hq0 hT huD, hflow]
    have hchart_id : (angleChartMap q ∘ angleChartInv) =ᵐ[ηT] id := by
      filter_upwards [ae_iff.mpr h2_supp] with Y hY
      exact angleChartMap_angleChartInv hq hq0 hY
    dsimp [η_path, η_hat_T]
    rw [Measure.map_map hmeas_eT hP_meas, Measure.map_map (hmeas_eT.comp hP_meas) hFinv_meas]
    change ηT = mT.map (((fun s : StoppedCompactifiedTrajectory f q T xMin xMax ↦
      (s.tau, s.gamma s.tau)) ∘ P ∘ F_inv))
    rw [Measure.map_congr heT_eq]
    dsimp [mT]
    rw [Measure.map_map (contDiff_angleChartMap hq hq0).continuous.measurable
        measurable_angleChartInv,
      Measure.map_congr hchart_id, Measure.map_id]
  have hvol_fin : IsFiniteMeasure (volume.restrict (Icc 0 S)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact isCompact_Icc.measure_lt_top
  let lam_sub : Measure (ℝ × (ℝ × ℝ)) :=
    ((volume.restrict (Icc 0 S)).prod η_hat_T).restrict {p | 0 ≤ p.1 ∧ p.1 ≤ p.2.2}
  let Φ_flow : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p ↦ artFlow f q p.1 (0, p.2.1)
  have hΦ_cont : Continuous Φ_flow :=
    (contDiff_artFlow f hq hq0).continuous.comp
      (continuous_fst.prodMk (continuous_const.prodMk (continuous_fst.comp continuous_snd)))
  let μ_occ_α : Measure (ℝ × ℝ) := lam_sub.map Φ_flow
  have hlam_fin : IsFiniteMeasure lam_sub := inferInstance
  have hμ_occ_fin : IsFiniteMeasure μ_occ_α := Measure.isFiniteMeasure_map _ _
  have hmν_eq_occ : mν = μ_occ_α := by
    let M_α : ℝ := max T (Real.pi / 2 + 1)
    have hM_α : 0 < M_α := by dsimp [M_α]; positivity
    have hB_sub_K : angleBox T ⊆ Icc (-M_α) M_α ×ˢ Icc (-M_α) M_α := fun p hp ↦
      ⟨⟨by linarith [hp.1.1, le_max_left T (Real.pi / 2 + 1)],
        hp.1.2.trans (le_max_left _ _)⟩,
       ⟨by linarith [hp.2.1, le_max_right T (Real.pi / 2 + 1)],
        by linarith [hp.2.2, le_max_right T (Real.pi / 2 + 1)]⟩⟩
    have hmν_K : mν (Icc (-M_α) M_α ×ˢ Icc (-M_α) M_α)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr hB_sub_K) hmν_box
    have hprod_supp : ((volume.restrict (Icc 0 S)).prod η_hat_T) (Icc 0 S ×ˢ D_α)ᶜ = 0 := by
      have heq : (Icc 0 S ×ˢ D_α)ᶜ = ((Icc 0 S)ᶜ ×ˢ univ) ∪ (univ ×ˢ D_αᶜ) := by
        ext p
        constructor <;> intro hp <;>
          simp only [mem_compl_iff, mem_prod, mem_union, mem_univ, and_true, true_and] at hp ⊢ <;>
          tauto
      rw [heq]
      refine measure_union_null ?_ ?_
      · rw [Measure.prod_prod]
        simp [Measure.restrict_apply isClosed_Icc.isOpen_compl.measurableSet]
      · rw [Measure.prod_prod, hηT_hat_D, mul_zero]
    have hlam_supp :
        lam_sub ({p : ℝ × (ℝ × ℝ) | p.1 ∈ Icc 0 S ∧ p.2 ∈ D_α ∧ p.1 ≤ p.2.2})ᶜ = 0 := by
      dsimp [lam_sub]
      rw [Measure.restrict_apply']
      · refine measure_mono_null (fun p hp ↦ ?_) hprod_supp
        rintro ⟨h1, h2⟩
        exact hp.1 ⟨h1, h2, hp.2.2⟩
      · exact (isClosed_le continuous_const continuous_fst).inter
          (isClosed_le continuous_fst (continuous_snd.comp continuous_snd)) |>.measurableSet
    have hμ_occ_K : μ_occ_α (Icc (-M_α) M_α ×ˢ Icc (-M_α) M_α)ᶜ = 0 := by
      dsimp [μ_occ_α]
      rw [Measure.map_apply hΦ_cont.measurable
        (isCompact_Icc.prod isCompact_Icc).isClosed.isOpen_compl.measurableSet]
      refine measure_mono_null ?_ hlam_supp
      intro p hp ⟨hp1, huD, hp2⟩
      apply hp
      refine hB_sub_K ?_
      obtain ⟨hI0, hθ_icc⟩ := huD.1
      have h0_mem : (0, p.2.1) ∈ angleBox T :=
        ⟨⟨le_rfl, hT.le⟩, ⟨(hI0_sub hI0).1.le, (hI0_sub hI0).2.le⟩⟩
      by_contra hnot
      exact artFlow_nonreturn f hq hq0 hT h0_mem hp1.1 hp2 hnot huD.2
    refine measure_eq_of_integral_contDiff_2d hM_α hmν_fin hμ_occ_fin hmν_K hμ_occ_K fun w hw ↦ ?_
    let g : ℝ × ℝ → ℝ := fun u ↦
      u.2 * ∫ s in (0 : ℝ)..1, w (artFlow f q (u.2 * s) (0, u.1))
    have hg_cd : ContDiff ℝ 1 g := contDiff_integral_flow hq hq0 hw
    have hg_liouv := hcoord_liouv g hg_cd
    have hg_0 : ∀ u : ℝ × ℝ, u.2 = 0 → g u = 0 := fun u hu2 ↦ by simp [g, hu2]
    have hint_0_zero : ∫ u, g u ∂η_hat_0 = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_iff.mpr hη0_hat_init] with u hu
      exact hg_0 u (mem_singleton_iff.mp hu.2)
    have hfd_g : ∀ u : ℝ × ℝ, fderiv ℝ g u (0, 1) = w (artFlow f q u.2 (0, u.1)) := fun u ↦ by
      have hg_line : (fun θ ↦ g (u.1, θ)) = fun θ ↦
          ∫ v in (0 : ℝ)..θ, w (artFlow f q v (0, u.1)) :=
        funext fun θ ↦ integral_flow_eq_interval w u.1 θ
      have hwc : Continuous (fun v ↦ w (artFlow f q v (0, u.1))) :=
        hw.continuous.comp ((contDiff_artFlow f hq hq0).continuous.comp
          (continuous_id.prodMk (continuous_const (y := ((0 : ℝ), u.1)))))
      have hd1 : HasDerivAt (fun θ ↦ g (u.1, θ)) (w (artFlow f q u.2 (0, u.1))) u.2 := by
        rw [hg_line]
        exact intervalIntegral.integral_hasDerivAt_right (hwc.intervalIntegrable 0 u.2)
          (hwc.stronglyMeasurableAtFilter _ _) hwc.continuousAt
      have hd2 : HasDerivAt (fun θ ↦ g (u.1, θ)) (fderiv ℝ g u (0, 1)) u.2 := by
        have hd := (hg_cd.differentiable one_ne_zero u).hasFDerivAt
        have hlin : HasDerivAt (fun s : ℝ ↦ (u.1, s)) ((0 : ℝ), (1 : ℝ)) u.2 :=
          (hasDerivAt_const u.2 u.1).prodMk (hasDerivAt_id u.2)
        exact hd.comp_hasDerivAt u.2 hlin
      exact hd2.unique hd1
    have hLHS : ∫ u, fderiv ℝ g u (0, 1) ∂ν_hat = ∫ p, w p ∂mν := by
      simp_rw [hfd_g]
      have hF_ae : AEStronglyMeasurable (fun u : ℝ × ℝ ↦ w (artFlow f q u.2 (0, u.1))) ν_hat :=
        (hw.continuous.comp ((contDiff_artFlow f hq hq0).continuous.comp
          (continuous_snd.prodMk ((continuous_const (y := (0 : ℝ))).prodMk
            continuous_fst)))).aestronglyMeasurable
      dsimp [ν_hat] at hF_ae ⊢
      rw [integral_map hFinv_meas.aemeasurable hF_ae]
      refine integral_congr_ae ?_
      filter_upwards [ae_iff.mpr hmν_R] with p hpR
      exact congrArg w (hFinv_right p hpR).2.1
    have hRHS : ∫ u, g u ∂η_hat_T = ∫ p, w p ∂μ_occ_α := by
      let F_int : ℝ × (ℝ × ℝ) → ℝ :=
        fun p ↦ if 0 ≤ p.1 ∧ p.1 ≤ p.2.2 then w (Φ_flow p) else 0
      have hF_meas : Measurable F_int := Measurable.ite
        ((measurableSet_le measurable_const measurable_fst).inter
          (measurableSet_le measurable_fst (measurable_snd.comp measurable_snd)))
        (hw.continuous.comp hΦ_cont).measurable measurable_const
      obtain ⟨M_w, hM_w⟩ := (isCompact_Icc.prod hD_comp).exists_bound_of_continuousOn
        (hw.continuous.comp hΦ_cont).continuousOn
      have hF_int_bdd : Integrable F_int ((volume.restrict (Icc 0 S)).prod η_hat_T) := by
        refine Integrable.mono' (integrable_const (max M_w 0)) hF_meas.aestronglyMeasurable ?_
        filter_upwards [ae_iff.mpr hprod_supp] with p hp
        dsimp [F_int]
        split_ifs
        · exact (hM_w p hp).trans (le_max_left _ _)
        · rw [abs_zero]; exact le_max_right _ _
      have hmeas_set : MeasurableSet {p : ℝ × (ℝ × ℝ) | 0 ≤ p.1 ∧ p.1 ≤ p.2.2} :=
        (measurableSet_le measurable_const measurable_fst).inter
          (measurableSet_le measurable_fst (measurable_snd.comp measurable_snd))
      have heq_F : {p : ℝ × (ℝ × ℝ) | 0 ≤ p.1 ∧ p.1 ≤ p.2.2}.indicator
          (fun p ↦ w (Φ_flow p)) = F_int := by
        ext p; simp [F_int, Set.indicator]
      have hocc_int : ∫ p, w p ∂μ_occ_α =
          ∫ p, F_int p ∂((volume.restrict (Icc 0 S)).prod η_hat_T) := by
        dsimp [μ_occ_α, lam_sub]
        rw [integral_map hΦ_cont.measurable.aemeasurable hw.continuous.aestronglyMeasurable,
          ← integral_indicator hmeas_set, heq_F]
      rw [hocc_int, integral_prod_symm _ hF_int_bdd]
      refine integral_congr_ae ?_
      filter_upwards [ae_iff.mpr hηT_hat_D] with u huD
      dsimp [g]
      rw [integral_flow_eq_interval w u.1 u.2, intervalIntegral.integral_of_le huD.1.2.1,
        ← integral_Icc_eq_integral_Ioc]
      have heq_ind : (fun v ↦ F_int (v, u)) = (Icc 0 u.2).indicator
          (fun v ↦ w (artFlow f q v (0, u.1))) := by
        ext v; simp [F_int, Φ_flow, Set.indicator]
      rw [heq_ind, setIntegral_indicator measurableSet_Icc,
        inter_eq_right.mpr (Icc_subset_Icc_right huD.1.2.2)]
    rw [hLHS, hint_0_zero, sub_zero, hRHS] at hg_liouv
    exact hg_liouv
  refine ⟨η_path, hη_path_prob, h0_eq_path, hT_eq_path, fun h B hm_h hB_h ↦ ?_⟩
  let ρ := integrabilityExponent f.natDegree
  have hL_ν : ∫ Y, h Y ∂ν =
      ∫ p, h (angleChartMap q p) ∂μ_occ_α := by
    have hmap_ν : ∫ Y, h Y ∂ν = ∫ p, h (angleChartMap q p) ∂mν := by
      have hm_comp : Measurable (fun p ↦ h (angleChartMap q p)) :=
        hm_h.comp (contDiff_angleChartMap hq hq0).continuous.measurable
      rw [integral_map measurable_angleChartInv.aemeasurable hm_comp.aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [ae_iff.mpr h1_supp] with Y hY
      rw [angleChartMap_angleChartInv hq hq0 hY]
    rw [hmap_ν, hmν_eq_occ]
  let H_prod : ℝ × (ℝ × ℝ) → ℝ := fun p ↦
    if 0 ≤ p.1 ∧ p.1 ≤ p.2.2 then h (angleChartMap q (Φ_flow p)) else 0
  have hH_meas : Measurable H_prod := Measurable.ite
    ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst (measurable_snd.comp measurable_snd)))
    (hm_h.comp ((contDiff_angleChartMap hq hq0).continuous.measurable.comp hΦ_cont.measurable))
    measurable_const
  have hprod_supp : ((volume.restrict (Icc 0 S)).prod η_hat_T) (Icc 0 S ×ˢ D_α)ᶜ = 0 := by
    have heq : (Icc 0 S ×ˢ D_α)ᶜ = ((Icc 0 S)ᶜ ×ˢ univ) ∪ (univ ×ˢ D_αᶜ) := by
      ext p
      constructor <;> intro hp <;>
        simp only [mem_compl_iff, mem_prod, mem_union, mem_univ, and_true, true_and] at hp ⊢ <;>
        tauto
    rw [heq]
    refine measure_union_null ?_ ?_
    · rw [Measure.prod_prod]
      simp [Measure.restrict_apply isClosed_Icc.isOpen_compl.measurableSet]
    · rw [Measure.prod_prod, hηT_hat_D, mul_zero]
  have hH_int : Integrable H_prod ((volume.restrict (Icc 0 S)).prod η_hat_T) := by
    refine Integrable.mono' (integrable_const (max B 0)) hH_meas.aestronglyMeasurable ?_
    filter_upwards [ae_iff.mpr hprod_supp] with p hp
    dsimp [H_prod]
    split_ifs with hp_le
    · have hbox_p : Φ_flow p ∈ angleBox T := by
        obtain ⟨hI0, hθ_icc⟩ := hp.2.1
        have h0_mem : (0, p.2.1) ∈ angleBox T :=
          ⟨⟨le_rfl, hT.le⟩, ⟨(hI0_sub hI0).1.le, (hI0_sub hI0).2.le⟩⟩
        by_contra hnot
        exact artFlow_nonreturn f hq hq0 hT h0_mem hp_le.1 hp_le.2 hnot hp.2.2
      exact (hB_h _ (angleChartMap_mem_compactSpaceTime hq hq0 hbox_p)).trans (le_max_left _ _)
    · rw [abs_zero]; exact le_max_right _ _
  have hL_fubini : ∫ p, h (angleChartMap q p) ∂μ_occ_α =
      ∫ u, (∫ v in (0 : ℝ)..u.2, h (angleChartMap q (artFlow f q v (0, u.1)))) ∂η_hat_T := by
    have hmeas_set : MeasurableSet {p : ℝ × (ℝ × ℝ) | 0 ≤ p.1 ∧ p.1 ≤ p.2.2} :=
      (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst (measurable_snd.comp measurable_snd))
    have heq_H : {p : ℝ × (ℝ × ℝ) | 0 ≤ p.1 ∧ p.1 ≤ p.2.2}.indicator
        (fun p ↦ h (angleChartMap q (Φ_flow p))) = H_prod := by
      ext p; simp [H_prod, Set.indicator]
    have hm_comp : AEStronglyMeasurable (fun p ↦ h (angleChartMap q p)) μ_occ_α :=
      (hm_h.comp (contDiff_angleChartMap hq hq0).continuous.measurable).aestronglyMeasurable
    dsimp [μ_occ_α] at hm_comp ⊢
    rw [integral_map hΦ_cont.measurable.aemeasurable hm_comp]
    dsimp [lam_sub]
    rw [← integral_indicator hmeas_set, heq_H, integral_prod_symm _ hH_int]
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr hηT_hat_D] with u huD
    rw [intervalIntegral.integral_of_le huD.1.2.1, ← integral_Icc_eq_integral_Ioc]
    have heq_ind : (fun v ↦ H_prod (v, u)) = (Icc 0 u.2).indicator
        (fun v ↦ h (angleChartMap q (artFlow f q v (0, u.1)))) := by
      ext v; simp [H_prod, Φ_flow, Set.indicator]
    rw [heq_ind, setIntegral_indicator measurableSet_Icc,
      inter_eq_right.mpr (Icc_subset_Icc_right huD.1.2.2)]
  have hcov_ae :
      (fun u : ℝ × ℝ ↦
        ∫ v in (0 : ℝ)..u.2, h (angleChartMap q (artFlow f q v (0, u.1)))) =ᵐ[η_hat_T]
      fun u ↦ ∫ t in (0 : ℝ)..(P u).tau,
        h (t, (P u).gamma t) * ((P u).gamma t).2 ^ (-(ρ : ℤ)) := by
    filter_upwards [ae_iff.mpr hηT_hat_D] with u huD
    dsimp [P]
    rw [dite_eq_left huD]
    let s := reparametrizeAngleTrajectory f hq hq0 hT huD
    rcases eq_or_lt_of_le huD.1.2.1 with hu0 | hu_pos
    · have hτ0 : s.tau = 0 := by
        rw [reparametrizeAngleTrajectory_tau, ← hu0, artFlow_zero]
      rw [← hu0, hτ0, intervalIntegral.integral_same, intervalIntegral.integral_same]
    · let tOf : ℝ → ℝ := fun v ↦ (artFlow f q v (0, u.1)).1
      let tOf' : ℝ → ℝ := fun v ↦ (angleParam q (artFlow f q v (0, u.1)).2).2 ^ ρ
      let g_t : ℝ → ℝ := fun t ↦ h (t, s.gamma t) * (s.gamma t).2 ^ (-(ρ : ℤ))
      have hα₀_ioo := hI0_sub huD.1.1
      have hbox : ∀ v ∈ Icc 0 u.2, artFlow f q v (0, u.1) ∈ angleBox T := by
        intro v hv
        have h0_mem : (0, u.1) ∈ angleBox T :=
          ⟨⟨le_rfl, hT.le⟩, ⟨hα₀_ioo.1.le, hα₀_ioo.2.le⟩⟩
        by_contra hnot
        exact artFlow_nonreturn f hq hq0 hT h0_mem hv.1 hv.2 hnot huD.2
      have ht_deriv : ∀ v ∈ Icc 0 u.2, HasDerivAt tOf (tOf' v) v := fun v hv ↦
        hasDerivAt_artFlow_fst_of_mem_Icc f hq hq0 (hbox v hv).2
      have ht_cont : ContinuousOn tOf (Set.uIcc 0 u.2) := by
        rw [uIcc_of_le hu_pos.le]
        exact fun v hv ↦ (ht_deriv v hv).continuousAt.continuousWithinAt
      have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g_t)
        ht_cont
        (fun v hv ↦ by
          rw [min_eq_left hu_pos.le, max_eq_right hu_pos.le] at hv
          exact ht_deriv v ⟨hv.1.le, hv.2.le⟩)
        (fun v hv ↦ by
          rw [min_eq_left hu_pos.le, max_eq_right hu_pos.le] at hv
          have hm := angleParam_mem_compactStateSpace hq hq0 (hbox v ⟨hv.1.le, hv.2.le⟩).2
          rw [mem_compactStateSpace_iff] at hm
          exact pow_nonneg hm.2 _)
      have ht0_eq : tOf 0 = 0 := by simp [tOf, artFlow_zero]
      have htu2_eq : tOf u.2 = s.tau := (reparametrizeAngleTrajectory_tau f hq hq0 hT huD).symm
      rw [ht0_eq, htu2_eq] at hcov
      rw [← hcov, intervalIntegral.integral_of_le hu_pos.le,
        intervalIntegral.integral_of_le hu_pos.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
      have hγ_eq : s.gamma (tOf v) = angleParam q (artFlow f q v (0, u.1)).2 :=
        reparametrizeAngleTrajectory_gamma_comp_fst hq hq0 hT huD hu_pos ⟨hv.1.le, hv.2.le⟩
      have hwv_pos : 0 < (angleParam q (artFlow f q v (0, u.1)).2).2 :=
        angleParam_snd_pos hq hq0
          (artFlow_snd_mem_Ioo_of_init f hq hq0 hα₀_ioo hbox ⟨hv.1.le, hv.2⟩)
      have hcancel : (angleParam q (artFlow f q v (0, u.1)).2).2 ^ (-(ρ : ℤ)) *
          (angleParam q (artFlow f q v (0, u.1)).2).2 ^ ρ = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ hwv_pos.ne', neg_add_cancel, zpow_zero]
      have hchart : (tOf v, angleParam q (artFlow f q v (0, u.1)).2) =
          angleChartMap q (artFlow f q v (0, u.1)) := by
        rw [angleChartMap_def]
      dsimp [Function.comp_def, g_t, tOf']
      rw [hγ_eq, hchart, mul_assoc, hcancel, mul_one]
  let G_join : StoppedCompactifiedTrajectory f q T xMin xMax × ℝ → ℝ × ℝ := fun p ↦
    if p.2 ∈ Ioc 0 p.1.tau then p.1.gamma p.2 else (0, 1)
  have hG_meas : Measurable G_join := by
    let approx : ℕ → StoppedCompactifiedTrajectory f q T xMin xMax × ℝ → ℝ × ℝ := fun n p ↦
      if p.2 ∈ Ioc 0 p.1.tau then
        p.1.gamma ((Nat.floor (max p.2 0 * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n)
      else (0, 1)
    have hIoc_meas : MeasurableSet
        {p : StoppedCompactifiedTrajectory f q T xMin xMax × ℝ | p.2 ∈ Ioc 0 p.1.tau} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd
          ((measurable_stoppedTrajectory_tau f q T xMin xMax).comp measurable_fst))
    have happrox_meas : ∀ n : ℕ, Measurable (approx n) := by
      intro n A hA
      let idx : StoppedCompactifiedTrajectory f q T xMin xMax × ℝ → ℕ :=
        fun p ↦ Nat.floor (max p.2 0 * (2 : ℝ) ^ n)
      have hidx_meas : Measurable idx :=
        Nat.measurable_floor.comp ((measurable_snd.max measurable_const).mul_const _)
      let piece : ℕ → StoppedCompactifiedTrajectory f q T xMin xMax × ℝ → ℝ × ℝ := fun k p ↦
        if p.2 ∈ Ioc 0 p.1.tau then p.1.gamma ((k : ℝ) / (2 : ℝ) ^ n) else (0, 1)
      have hpiece_meas : ∀ k : ℕ, Measurable (piece k) := fun k ↦
        Measurable.ite hIoc_meas
          ((measurable_stoppedTrajectory_eval f q T xMin xMax ((k : ℝ) / (2 : ℝ) ^ n)).comp
            measurable_fst) measurable_const
      have heq_set : approx n ⁻¹' A = ⋃ k : ℕ, (idx ⁻¹' {k}) ∩ (piece k ⁻¹' A) := by
        ext p
        simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, approx, piece, idx]
        constructor
        · intro hp
          exact ⟨Nat.floor (max p.2 0 * (2 : ℝ) ^ n), rfl, hp⟩
        · rintro ⟨k, rfl, hp⟩
          exact hp
      rw [heq_set]
      exact MeasurableSet.iUnion fun k ↦ (hidx_meas (measurableSet_singleton k)).inter
        ((hpiece_meas k) hA)
    refine measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr fun ⟨s, t⟩ ↦ ?_)
    by_cases ht : t ∈ Ioc 0 s.tau
    · have ht0 : 0 < t := ht.1
      have hmax : max t 0 = t := max_eq_left ht0.le
      let tSeq : ℕ → ℝ := fun n ↦ (Nat.floor (t * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n
      have htSeq_mem : ∀ n : ℕ, tSeq n ∈ Icc 0 s.tau := fun n ↦ by
        dsimp [tSeq]
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        refine ⟨div_nonneg (Nat.cast_nonneg _) h2pos.le, ?_⟩
        exact ((div_le_iff₀ h2pos).mpr (Nat.floor_le (mul_nonneg ht0.le h2pos.le))).trans ht.2
      have htSeq_tendsto : Tendsto tSeq atTop (𝓝[Icc 0 s.tau] t) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall htSeq_mem⟩
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
        refine ⟨N, fun n hn ↦ ?_⟩
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hle1 : tSeq n ≤ t :=
          (div_le_iff₀ h2pos).mpr (Nat.floor_le (mul_nonneg ht0.le h2pos.le))
        have hgt1 : t - (1 / 2 : ℝ) ^ n < tSeq n := by
          dsimp [tSeq]
          have hfl := Nat.lt_floor_add_one (t * (2 : ℝ) ^ n)
          rw [sub_lt_iff_lt_add, one_div_pow, ← add_div, lt_div_iff₀ h2pos]
          exact hfl
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle1)]
        have hpow_le : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) hn
        linarith
      have hga := (s.hcont t ⟨ht0.le, ht.2⟩).tendsto.comp htSeq_tendsto
      dsimp only [tSeq] at hga
      dsimp only [approx, G_join]
      simp only [ht, ↓reduceIte, hmax]
      exact hga
    · simp only [approx, G_join, ht, ↓reduceIte, tendsto_const_nhds]
  let F_outer : StoppedCompactifiedTrajectory f q T xMin xMax → ℝ := fun s ↦
    ∫ t in (0 : ℝ)..s.tau, h (t, s.gamma t) * (s.gamma t).2 ^ (-(ρ : ℤ))
  have hF_outer_sm : StronglyMeasurable F_outer := by
    let integrand : StoppedCompactifiedTrajectory f q T xMin xMax × ℝ → ℝ := fun p ↦
      if p.2 ∈ Ioc 0 p.1.tau then h (p.2, G_join p) * (G_join p).2 ^ (-(ρ : ℤ)) else 0
    have hIoc_meas : MeasurableSet
        {p : StoppedCompactifiedTrajectory f q T xMin xMax × ℝ | p.2 ∈ Ioc 0 p.1.tau} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd
          ((measurable_stoppedTrajectory_tau f q T xMin xMax).comp measurable_fst))
    have hzpow_meas : Measurable (fun x : ℝ ↦ x ^ (-(ρ : ℤ))) := by
      have heq : (fun x : ℝ ↦ x ^ (-(ρ : ℤ))) = fun x ↦ (x ^ ρ)⁻¹ := by
        ext x; rw [zpow_neg, zpow_natCast]
      rw [heq]
      exact (measurable_id.pow_const ρ).inv
    have hint_meas : Measurable integrand :=
      Measurable.ite hIoc_meas
        ((hm_h.comp (measurable_snd.prodMk hG_meas)).mul
          (hzpow_meas.comp (measurable_snd.comp hG_meas)))
        measurable_const
    have h_sm := hint_meas.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc 0 T))
    have heq_outer : (fun s ↦ ∫ t, integrand (s, t) ∂(volume.restrict (Ioc 0 T))) = F_outer := by
      ext s
      have hind_eq : (fun t ↦ integrand (s, t)) = (Ioc 0 s.tau).indicator
          (fun t ↦ h (t, s.gamma t) * (s.gamma t).2 ^ (-(ρ : ℤ))) := by
        ext t
        by_cases ht : t ∈ Ioc 0 s.tau
        · simp only [integrand, G_join, ht, ↓reduceIte, Set.indicator_of_mem ht]
        · simp only [integrand, ht, ↓reduceIte, Set.indicator_of_notMem ht]
      rw [hind_eq, setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr (Ioc_subset_Ioc_right s.htau.2),
        ← intervalIntegral.integral_of_le s.htau.1]
    rwa [heq_outer] at h_sm
  rw [hL_ν, hL_fubini, integral_congr_ae hcov_ae,
    ← integral_map hP_meas.aemeasurable hF_outer_sm.aestronglyMeasurable]

/-- **Weighted Continuity Extension to Neighborhood-`C¹` Test Functions**: any feasible
solution `(η₀, ν, ηT)` of the weighted continuity equation tested on global `C¹` functions
satisfies the same identity (`eq:compactified_liouville`) for every function `φ` that is `C¹`
on an open neighborhood `U` of `𝒦 = compactSpaceTime q T`. -/
theorem IsWeightedContinuitySolution.integral_liouville_eq_of_contDiffOn
    {f : ℝ[X]} {q : ℕ} (hq : Even q) (hq0 : 0 < q) {T xMin xMax C : ℝ} (hT : 0 ≤ T)
    {η₀ ν ηT : Measure (ℝ × ℝ × ℝ)}
    (hsol : IsWeightedContinuitySolution f q T xMin xMax C η₀ ν ηT)
    {U : Set (ℝ × ℝ × ℝ)} (hU_open : IsOpen U) (hK_sub : compactSpaceTime q T ⊆ U)
    {φ : ℝ × ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ U) :
    ∫ Y, liouvilleDifferential f q φ Y ∂ν = (∫ Y, φ Y ∂ηT) - ∫ Y, φ Y ∂η₀ := by
  classical
  obtain ⟨_, _, _, h0_supp, h1_supp, h2_supp, -, heq_global⟩ := hsol
  have hK_eq : compactSpaceTime q T = angleChartMap q '' angleBox T := by
    ext Y
    refine ⟨fun hY ↦ ⟨angleChartInv Y, ?_, angleChartMap_angleChartInv hq hq0 hY⟩, ?_⟩
    · rw [mem_angleBox_iff]
      exact angleChartInv_mem hY
    · rintro ⟨p, hp, rfl⟩
      rw [mem_angleBox_iff] at hp
      exact angleChartMap_mem_compactSpaceTime hq hq0 hp
  have hK_comp : IsCompact (compactSpaceTime q T) := by
    rw [hK_eq, angleBox_def]
    exact (isCompact_Icc.prod isCompact_Icc).image (contDiff_angleChartMap hq hq0).continuous
  obtain ⟨χ, hχ_cd, -, hχ_one, -, hχ_tsupp⟩ := hK_comp.exists_contDiff_cutoff hU_open hK_sub
  let ψ : ℝ × ℝ × ℝ → ℝ := fun Y ↦ if Y ∈ U then χ Y * φ Y else 0
  have hψ_cd : ContDiff ℝ 1 ψ := by
    rw [contDiff_iff_contDiffAt]
    intro Y
    by_cases hYU : Y ∈ U
    · have hcd_U : ContDiffOn ℝ 1 (fun Z ↦ χ Z * φ Z) U :=
        ((hχ_cd.of_le (by simp)).contDiffOn).mul hφ
      exact ((hcd_U.contDiffAt (hU_open.mem_nhds hYU)).congr_of_eventuallyEq
        (Filter.mem_of_superset (hU_open.mem_nhds hYU) fun Z hZU ↦ by
          change ψ Z = χ Z * φ Z
          simp only [ψ, hZU, ↓reduceIte]))
    · have hYc : Y ∈ (tsupport χ)ᶜ := fun hm ↦ hYU (hχ_tsupp hm)
      have hc_open : IsOpen (tsupport χ)ᶜ := (isClosed_tsupport χ).isOpen_compl
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.mem_of_superset (hc_open.mem_nhds hYc) fun Z hZc ↦ by
          change Z ∉ tsupport χ at hZc
          by_cases hZU : Z ∈ U
          · simp [ψ, hZU, image_eq_zero_of_notMem_tsupport hZc]
          · simp [ψ, hZU])
  have hψ_eq_K : ∀ Y ∈ compactSpaceTime q T,
      ψ Y = φ Y ∧ liouvilleDifferential f q ψ Y = liouvilleDifferential f q φ Y := by
    intro Y hYK
    let V := U ∩ interior (χ ⁻¹' {1})
    have hV_open : IsOpen V := hU_open.inter isOpen_interior
    have hYV : Y ∈ V := ⟨hK_sub hYK, hχ_one hYK⟩
    have hev : ψ =ᶠ[𝓝 Y] φ := by
      filter_upwards [hV_open.mem_nhds hYV] with Z hZ
      have hχ1 : χ Z = 1 := interior_subset hZ.2
      simp [ψ, hZ.1, hχ1]
    have hfd_φ : HasFDerivAt φ (fderiv ℝ φ Y) Y :=
      ((hφ.differentiableOn one_ne_zero).differentiableAt
        (hU_open.mem_nhds (hK_sub hYK))).hasFDerivAt
    have hfd : fderiv ℝ ψ Y = fderiv ℝ φ Y := (hfd_φ.congr_of_eventuallyEq hev).fderiv
    refine ⟨hev.eq_of_nhds, ?_⟩
    simp only [liouvilleDifferential_def, hfd]
  have hK0_sub : compactInitialSpaceTime q xMin xMax ⊆ compactSpaceTime q T := by
    intro Y hY
    rw [mem_compactInitialSpaceTime_iff, mem_compactInitialSet_iff] at hY
    rw [mem_compactSpaceTime_iff]
    exact ⟨⟨hY.1.ge, hY.1.le.trans hT⟩, hY.2.1⟩
  have h0_K : η₀ (compactSpaceTime q T)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hK0_sub) h0_supp
  have hL : ∫ Y, liouvilleDifferential f q ψ Y ∂ν = ∫ Y, liouvilleDifferential f q φ Y ∂ν :=
    integral_congr_ae (by filter_upwards [ae_iff.mpr h1_supp] with Y hY; exact (hψ_eq_K Y hY).2)
  have hT_int : ∫ Y, ψ Y ∂ηT = ∫ Y, φ Y ∂ηT :=
    integral_congr_ae (by filter_upwards [ae_iff.mpr h2_supp] with Y hY; exact (hψ_eq_K Y hY).1)
  have h0_int : ∫ Y, ψ Y ∂η₀ = ∫ Y, φ Y ∂η₀ :=
    integral_congr_ae (by filter_upwards [ae_iff.mpr h0_K] with Y hY; exact (hψ_eq_K Y hY).1)
  rw [← hL, ← hT_int, ← h0_int]
  exact heq_global ψ hψ_cd

end Papers.arxiv_2610_26132
