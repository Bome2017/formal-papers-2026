module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Cyril Aubin-Frankowski, Giacomo
   Enrico Sodini, Ulisse Stefanelli, "The Brezis-Ekeland-Nayroles principle in metric spaces:
   time-continuous setting", arXiv:2606.14432, https://arxiv.org/abs/2606.14432v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14432.BENPrinciple

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.L1Space.Dual
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Section 5 (Part 1): Lower Semicontinuity of the Action-Error Functional `𝓔`

This module formalizes Proposition 5.1 (`\label{prop:BBlsc}`) of Aubin-Frankowski, Sodini, and
Stefanelli (`arXiv:2606.14432`), establishing lower semicontinuity of the time-integrated
action-error functional `functionalEMeas` under weak `L^{p'}(0, T)` convergence of controls and
almost-everywhere convergence of curves with weakly `L¹(0, T)`-convergent speed bounds, proved in
Lean with standard axioms.

## Main declarations

* `Papers.«arxiv-2606.14432».functionalEMeas_le_liminf`:
  lower semicontinuity of `functionalEMeas` (Proposition 5.1, `\label{prop:BBlsc}`).

## Source correspondence

* `AFSS26.tex`, Section 5 (`\label{sec:minimization}`, lines
  914–963), Proposition 5.1 (`\label{prop:BBlsc}`): `functionalEMeas_le_liminf`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14432

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Interval

/-! ### Auxiliary Measurability, Truncation, and Energy-Bound Helpers -/

section Helpers

private lemma isFiniteMeasure_timeMeasure'' (T : ℝ) : IsFiniteMeasure (timeMeasure T) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩


/-- Coercion equality `x = (x.toReal : EReal)` for a finite `EReal` value. -/
lemma eReal_coe_eq_self {x : EReal} (htop : x ≠ ⊤) (hbot : x ≠ ⊥) :
    x = ((x.toReal : ℝ) : EReal) :=
  (EReal.coe_toReal htop hbot).symm

private lemma lowerSemicontinuous_toENNReal_of_lsc {X : Type*} [TopologicalSpace X]
    {f : X → EReal} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun x ↦ (f x).toENNReal) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  rcases eq_or_ne y ∞ with rfl | hy
  · have hset : (fun x ↦ (f x).toENNReal) ⁻¹' Iic ∞ = univ := by
      ext x; simp only [mem_preimage, mem_Iic, le_top, mem_univ]
    rw [hset]; exact isClosed_univ
  · have hset : (fun x ↦ (f x).toENNReal) ⁻¹' Iic y = {x : X | f x ≤ (y : EReal)} := by
      ext x; simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
      cases hfx : f x with
      | bot => simp
      | top => simp [hy]
      | coe r =>
        rw [EReal.real_coe_toENNReal, ← ENNReal.ofReal_toReal hy, EReal.coe_ennreal_ofReal,
          max_eq_left ENNReal.toReal_nonneg, EReal.coe_le_coe_iff]
        exact ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg
    rw [hset]; exact lowerSemicontinuous_iff_isClosed_preimage.1 hf (y : EReal)

private lemma measurable_toENNReal_of_lsc {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {f : X → EReal} (hf : LowerSemicontinuous f) :
    Measurable (fun x ↦ (f x).toENNReal) := by
  refine measurable_of_Iic fun y ↦ ?_
  exact (lowerSemicontinuous_iff_isClosed_preimage.1 (lowerSemicontinuous_toENNReal_of_lsc hf)
    y).measurableSet

private lemma measurable_toReal_of_lsc_nonneg {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {f : X → EReal} (hf : LowerSemicontinuous f) (hnn : ∀ x, 0 ≤ f x) :
    Measurable (fun x ↦ (f x).toReal) := by
  have heq : (fun x ↦ (f x).toReal) = fun x ↦ (f x).toENNReal.toReal := funext fun x ↦ by
    have h0 := hnn x
    cases hfx : f x with
    | bot => rw [hfx] at h0; exact absurd h0 (not_le_of_gt (EReal.bot_lt_coe 0))
    | top => simp
    | coe r =>
      rw [hfx] at h0
      rw [EReal.real_coe_toENNReal, ENNReal.toReal_ofReal (EReal.coe_nonneg.1 h0), EReal.toReal_coe]
  rw [heq]; exact ENNReal.measurable_toReal.comp (measurable_toENNReal_of_lsc hf)

/-- Bound on `∫⁻ t in Ioo 0 T, (φ (u t)).toENNReal` in terms of `functionalEMeas`, the
`L^{p'}` norm of `α`, and the trajectory distance bound from `u₀`. -/
lemma lintegral_toENNReal_le_of_functionalEMeas_le {U : Type*} [MetricSpace U]
    [MeasurableSpace U] [OpensMeasurableSpace U]
    {p p' q μ₀ T C M_α M_u : ℝ} {φ : U → EReal} {u₀ : U} {α : ℝ → ℝ} {u : ℝ → U}
    (hφ : IsDrivingEnergy φ) (hpp' : p.HolderConjugate p') (hq : 0 < q) (hμ₀ : 0 ≤ μ₀)
    (hT : 0 < T) (hC : 0 ≤ C) (hM_α : 0 ≤ M_α) (hM_u : 0 ≤ M_u)
    (hα_lp : MemLp α (ENNReal.ofReal p') (timeMeasure T))
    (hα_norm : eLpNorm α (ENNReal.ofReal p') (timeMeasure T) ≤ ENNReal.ofReal M_α)
    (hu_meas : AEMeasurable u (timeMeasure T))
    (hu_dist : ∀ t ∈ Icc 0 T, dist (u t) u₀ ≤ M_u)
    (hE : functionalEMeas q μ₀ φ T α u ≤ ENNReal.ofReal C) :
    ∫⁻ t in Ioo 0 T, (φ (u t)).toENNReal ≤
      ENNReal.ofReal (C + T ^ (1 - 1 / p') * M_α * (M_u + dist u₀ hφ.exists_eq_zero.choose) +
        T * (μ₀ * (M_u + dist u₀ hφ.exists_eq_zero.choose) ^ q)) := by
  have : IsFiniteMeasure (timeMeasure T) := isFiniteMeasure_timeMeasure'' T
  let u_star : U := hφ.exists_eq_zero.choose
  let D_star : ℝ := M_u + dist u₀ u_star
  have hD_nn : 0 ≤ D_star := add_nonneg hM_u dist_nonneg
  have hmeas_E : AEMeasurable (fun r ↦ reducedE q μ₀ φ (α r) (u r)) (timeMeasure T) :=
    (measurable_reducedE μ₀ hφ hq).comp_aemeasurable
      (hα_lp.aestronglyMeasurable.aemeasurable.prodMk hu_meas)
  have hae_α : ∀ᵐ r ∂timeMeasure T, 0 ≤ α r := by
    filter_upwards [ae_lt_top' hmeas_E (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE)] with r hr
    by_contra! hneg; rw [reducedE_of_neg q μ₀ φ hneg (u r)] at hr; exact (lt_irrefl ∞) hr
  have hpt : ∀ᵐ r ∂timeMeasure T,
      (φ (u r)).toENNReal ≤
        reducedE q μ₀ φ (α r) (u r) + ENNReal.ofReal (α r * D_star + μ₀ * D_star ^ q) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_α] with r hr hα_r
    have hd_r : dist (u r) u_star ≤ D_star :=
      (dist_triangle (u r) u₀ u_star).trans (add_le_add (hu_dist r (Ioo_subset_Icc_self hr)) le_rfl)
    refine (toENNReal_le_reducedE_add hφ hq hμ₀ hα_r (u r) hφ.exists_eq_zero.choose_spec).trans ?_
    gcongr
  have hp'_pos : 0 < p' := zero_lt_one.trans hpp'.symm.lt
  have hp'_enn : 1 ≤ ENNReal.ofReal p' := by simpa using ENNReal.ofReal_le_ofReal hpp'.symm.lt.le
  have hexp : 0 ≤ 1 - 1 / p' := sub_nonneg.2 ((div_le_one hp'_pos).2 hpp'.symm.lt.le)
  have hint_α : ∫⁻ r in Ioo 0 T, ENNReal.ofReal (α r * D_star) ≤
      ENNReal.ofReal (T ^ (1 - 1 / p') * M_α * D_star) := by
    have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp'_enn hα_lp.aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm hα_lp.aestronglyMeasurable, ENNReal.toReal_one, one_div_one,
      ENNReal.toReal_ofReal hp'_pos.le, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
      at hholder
    calc ∫⁻ r in Ioo 0 T, ENNReal.ofReal (α r * D_star)
        ≤ ∫⁻ r in Ioo 0 T, ‖α r‖ₑ * ENNReal.ofReal D_star := by
          refine lintegral_mono fun r ↦ ?_
          rw [ENNReal.ofReal_mul' hD_nn, Real.eNorm_eq_ofReal_abs]
          exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_abs_self _)) bot_le
      _ = (∫⁻ r in Ioo 0 T, ‖α r‖ₑ) * ENNReal.ofReal D_star :=
          lintegral_mul_const'' _ hα_lp.aestronglyMeasurable.eNorm
      _ ≤ (ENNReal.ofReal M_α * ENNReal.ofReal T ^ (1 - 1 / p')) * ENNReal.ofReal D_star :=
          mul_le_mul_of_nonneg_right (hholder.trans (mul_le_mul_of_nonneg_right hα_norm bot_le))
            bot_le
      _ = ENNReal.ofReal (T ^ (1 - 1 / p') * M_α * D_star) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hT.le hexp, ← ENNReal.ofReal_mul hM_α,
            ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hm_αD : AEMeasurable (fun r ↦ ENNReal.ofReal (α r * D_star)) (timeMeasure T) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (hα_lp.aestronglyMeasurable.aemeasurable.mul_const D_star)
  have hsplit : (fun r ↦ ENNReal.ofReal (α r * D_star + μ₀ * D_star ^ q)) =ᵐ[timeMeasure T]
      fun r ↦ ENNReal.ofReal (α r * D_star) + ENNReal.ofReal (μ₀ * D_star ^ q) :=
    hae_α.mono fun r hα_r ↦ ENNReal.ofReal_add (mul_nonneg hα_r hD_nn) (by positivity)
  calc ∫⁻ t in Ioo 0 T, (φ (u t)).toENNReal
      ≤ ∫⁻ r in Ioo 0 T,
          (reducedE q μ₀ φ (α r) (u r) + ENNReal.ofReal (α r * D_star + μ₀ * D_star ^ q)) :=
        lintegral_mono_ae hpt
    _ = functionalEMeas q μ₀ φ T α u +
          ((∫⁻ r in Ioo 0 T, ENNReal.ofReal (α r * D_star)) +
            ∫⁻ _ in Ioo 0 T, ENNReal.ofReal (μ₀ * D_star ^ q)) := by
        rw [lintegral_add_left' hmeas_E, lintegral_congr_ae hsplit, lintegral_add_left' hm_αD,
          functionalEMeas_def]
    _ ≤ ENNReal.ofReal C +
          (ENNReal.ofReal (T ^ (1 - 1 / p') * M_α * D_star) +
            ENNReal.ofReal (T * (μ₀ * D_star ^ q))) := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
          ← ENNReal.ofReal_mul (by positivity), mul_comm (μ₀ * D_star ^ q) T]; gcongr
    _ = ENNReal.ofReal (C + T ^ (1 - 1 / p') * M_α * D_star + T * (μ₀ * D_star ^ q)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add hC (by positivity), add_assoc]

private lemma integrable_toReal_of_lintegral_toENNReal_le {U : Type*} [TopologicalSpace U]
    [T2Space U] [MeasurableSpace U] [OpensMeasurableSpace U] {T B : ℝ} {φ : U → EReal} {w : ℝ → U}
    (hφ : IsDrivingEnergy φ) (hw_meas : AEMeasurable w (timeMeasure T))
    (hbound : ∫⁻ r in Ioo 0 T, (φ (w r)).toENNReal ≤ ENNReal.ofReal B) :
    (∀ᵐ r ∂timeMeasure T, w r ∈ effectiveDomain φ) ∧
      Integrable (fun r ↦ (φ (w r)).toReal) (timeMeasure T) ∧
      ENNReal.ofReal (∫ r, (φ (w r)).toReal ∂timeMeasure T) =
        ∫⁻ r in Ioo 0 T, (φ (w r)).toENNReal := by
  have hm_enn : AEMeasurable (fun r ↦ (φ (w r)).toENNReal) (timeMeasure T) :=
    (measurable_toENNReal_of_lsc hφ.lowerSemicontinuous).comp_aemeasurable hw_meas
  have hae_dom : ∀ᵐ r ∂timeMeasure T, w r ∈ effectiveDomain φ := by
    filter_upwards [ae_lt_top' hm_enn (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound)] with r hr
    rw [mem_effectiveDomain_iff]
    intro htop; rw [htop, EReal.toENNReal_top] at hr; exact (lt_irrefl ∞) hr
  have hm_real : AEMeasurable (fun r ↦ (φ (w r)).toReal) (timeMeasure T) :=
    (measurable_toReal_of_lsc_nonneg hφ.lowerSemicontinuous hφ.nonneg).comp_aemeasurable hw_meas
  have hae_eq : (fun r ↦ ‖(φ (w r)).toReal‖ₑ) =ᵐ[timeMeasure T] fun r ↦ (φ (w r)).toENNReal := by
    filter_upwards [hae_dom] with r hr
    have hφ_eq := eReal_coe_eq_self ((mem_effectiveDomain_iff φ (w r)).1 hr) (hφ.ne_bot _)
    have hnn : 0 ≤ (φ (w r)).toReal := EReal.coe_le_coe_iff.1 (hφ_eq ▸ hφ.nonneg _)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]
    conv_rhs => rw [hφ_eq, EReal.real_coe_toENNReal]
  have hint : Integrable (fun r ↦ (φ (w r)).toReal) (timeMeasure T) :=
    ⟨hm_real.aestronglyMeasurable, by
      rw [HasFiniteIntegral, lintegral_congr_ae hae_eq]
      exact lt_of_le_of_lt hbound ENNReal.ofReal_lt_top⟩
  have hofReal : ENNReal.ofReal (∫ r, (φ (w r)).toReal ∂timeMeasure T) =
      ∫⁻ r in Ioo 0 T, (φ (w r)).toENNReal := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun r ↦ by
      by_cases htop : φ (w r) = ⊤
      · simp [htop]
      · exact EReal.coe_le_coe_iff.1 ((eReal_coe_eq_self htop (hφ.ne_bot _)) ▸ hφ.nonneg _))]
    refine lintegral_congr_ae (hae_dom.mono fun r hr ↦ ?_)
    have hφ_eq := eReal_coe_eq_self ((mem_effectiveDomain_iff φ (w r)).1 hr) (hφ.ne_bot _)
    conv_rhs => dsimp only; rw [hφ_eq, EReal.real_coe_toENNReal]
  exact ⟨hae_dom, hint, hofReal⟩

end Helpers
/-! ### Proposition 5.1: Lower Semicontinuity of `functionalEMeas` -/

section ActionErrorLSC

private lemma functionalEMeas_le_ofReal_of_forall_le {U : Type*} [MetricSpace U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U] [MeasurableSpace U] [BorelSpace U]
    {p p' q μ₀ T C : ℝ} {φ : U → EReal} {α_seq : ℕ → ℝ → ℝ} {α : ℝ → ℝ}
    {u_seq : ℕ → ℝ → U} {u : ℝ → U} {η_seq : ℕ → ℝ → ℝ} {η : ℝ → ℝ}
    (hφ : IsDrivingEnergy φ) (hpp' : p.HolderConjugate p') (hq : 0 < q) (hμ₀ : 0 ≤ μ₀)
    (hT : 0 < T) (hC : 0 ≤ C) (hα : TendstoWeakLp p' T α_seq α)
    (hu_seq_meas : ∀ j, AEMeasurable (u_seq j) (timeMeasure T))
    (hu_meas : AEMeasurable u (timeMeasure T))
    (hu_ae : ∀ᵐ t ∂timeMeasure T, Tendsto (fun j ↦ u_seq j t) atTop (𝓝 (u t)))
    (hη : TendstoWeakLp 1 T η_seq η)
    (hdist : ∀ j ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ T →
      dist (u_seq j s) (u_seq j t) ≤ ∫ r in s..t, η_seq j r)
    (hE_le : ∀ j, functionalEMeas q μ₀ φ T (α_seq j) (u_seq j) ≤ ENNReal.ofReal C) :
    functionalEMeas q μ₀ φ T α u ≤ ENNReal.ofReal C := by
  have : IsFiniteMeasure (timeMeasure T) := isFiniteMeasure_timeMeasure'' T
  have hmeas_Ej : ∀ j,
      AEMeasurable (fun r ↦ reducedE q μ₀ φ (α_seq j r) (u_seq j r)) (timeMeasure T) :=
    fun j ↦ (measurable_reducedE μ₀ hφ hq).comp_aemeasurable
      ((hα.memLp_seq j).aestronglyMeasurable.aemeasurable.prodMk (hu_seq_meas j))
  have hae_αj : ∀ j, 0 ≤ᵐ[timeMeasure T] α_seq j := fun j ↦ by
    filter_upwards [ae_lt_top' (hmeas_Ej j)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hE_le j))] with r hr
    by_contra! hneg; rw [reducedE_of_neg q μ₀ φ hneg (u_seq j r)] at hr; exact (lt_irrefl ∞) hr
  have hae_α : 0 ≤ᵐ[timeMeasure T] α := hα.ae_nonneg_limit hae_αj
  have h_ex_t₀ : ∃ t₀ ∈ Ioo 0 T, Tendsto (fun j ↦ u_seq j t₀) atTop (𝓝 (u t₀)) := by
    by_contra! hnone
    have hvol : timeMeasure T univ = 0 := by
      have h1 : timeMeasure T
          {t | t ∈ Ioo 0 T ∧ Tendsto (fun j ↦ u_seq j t) atTop (𝓝 (u t))}ᶜ = 0 :=
        ae_iff.1 ((ae_restrict_mem measurableSet_Ioo).and hu_ae)
      have h2 : {t | t ∈ Ioo 0 T ∧ Tendsto (fun j ↦ u_seq j t) atTop (𝓝 (u t))}ᶜ = univ :=
        eq_univ_iff_forall.2 fun t ht ↦ hnone t ht.1 ht.2
      rwa [h2] at h1
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at hvol
    linarith
  obtain ⟨t₀, ht₀, ht₀_lim⟩ := h_ex_t₀
  obtain ⟨M_η, _, hM_η⟩ := hη.exists_intervalIntegral_le
  have hη_bound_all : ∀ j ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ T →
      dist (u_seq j s) (u_seq j t) ≤ M_η := fun j s t hs hst ht ↦ by
    have h1 := (hdist j hs hst ht).trans (hM_η j hs hst ht)
    have hexp : 1 - 1 / (1 : ℝ) = 0 := by norm_num
    rwa [hexp, Real.rpow_zero, one_mul] at h1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 ht₀_lim 1 zero_lt_one)
  obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image (Finset.range (N₀ + 1))
    (fun j ↦ dist (u_seq j t₀) (u t₀)) ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ _)⟩
  let D_t₀ : ℝ := 1 + dist (u_seq j₀ t₀) (u t₀)
  have hD_t₀_bound : ∀ j, dist (u_seq j t₀) (u t₀) ≤ D_t₀ := fun j ↦ by
    by_cases hj : j ≤ N₀
    · exact (hj₀_max j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))).trans
        (by dsimp [D_t₀]; linarith)
    · exact (hN₀ j (le_of_not_ge hj)).le.trans
        (by dsimp [D_t₀]; linarith [dist_nonneg (x := u_seq j₀ t₀) (y := u t₀)])
  let u_star : U := hφ.exists_eq_zero.choose
  let R : ℝ := M_η + D_t₀ + dist (u t₀) u_star
  have hR_nn : 0 ≤ R := by dsimp [R, D_t₀]; positivity
  have hdist_u_star : ∀ j, ∀ r ∈ Icc 0 T, dist (u_seq j r) u_star ≤ R := fun j r hr ↦ by
    have hrt₀ : dist (u_seq j r) (u_seq j t₀) ≤ M_η := by
      rcases le_total r t₀ with hle | hge
      · exact hη_bound_all j hr.1 hle ht₀.2.le
      · rw [dist_comm]; exact hη_bound_all j ht₀.1.le hge hr.2
    calc dist (u_seq j r) u_star
        ≤ dist (u_seq j r) (u_seq j t₀) + dist (u_seq j t₀) (u t₀) + dist (u t₀) u_star := by
          refine (dist_triangle _ (u t₀) _).trans ?_
          gcongr; exact dist_triangle _ (u_seq j t₀) _
      _ ≤ M_η + D_t₀ + dist (u t₀) u_star := add_le_add (add_le_add hrt₀ (hD_t₀_bound j)) le_rfl
  let R' : ℝ := 2 * R
  have hR'_nn : 0 ≤ R' := by positivity
  have hae_dist_u : ∀ j, ∀ᵐ r ∂timeMeasure T, dist (u_seq j r) (u r) ≤ R' := fun j ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hu_ae] with r hr hlim
    have hr_icc : r ∈ Icc 0 T := Ioo_subset_Icc_self hr
    have hu_r_star : dist (u r) u_star ≤ R := le_of_tendsto (hlim.dist tendsto_const_nhds)
      (Eventually.of_forall fun k ↦ hdist_u_star k r hr_icc)
    calc dist (u_seq j r) (u r)
        ≤ dist (u_seq j r) u_star + dist (u r) u_star := dist_triangle_right _ _ _
      _ ≤ R + R := add_le_add (hdist_u_star j r hr_icc) hu_r_star
      _ = R' := by ring
  obtain ⟨M_α, hM_α0, hM_α⟩ := hα.isBounded_eLpNorm
  set B_φ : ℝ := C + T ^ (1 - 1 / p') * M_α * (R + dist u_star u_star) +
    T * (μ₀ * (R + dist u_star u_star) ^ q)
  have hφ_int_seq : ∀ j,
      ∫⁻ r in Ioo 0 T, (φ (u_seq j r)).toENNReal ≤ ENNReal.ofReal B_φ := fun j ↦
    lintegral_toENNReal_le_of_functionalEMeas_le hφ hpp' hq hμ₀ hT hC hM_α0 hR_nn
      (hα.memLp_seq j) (hM_α j) (hu_seq_meas j) (fun r hr ↦ hdist_u_star j r hr) (hE_le j)
  have hfatou_lim : ∫⁻ r in Ioo 0 T, (φ (u r)).toENNReal ≤
      liminf (fun j ↦ ∫⁻ r in Ioo 0 T, (φ (u_seq j r)).toENNReal) atTop := by
    have hm_j : ∀ j, AEMeasurable (fun r ↦ (φ (u_seq j r)).toENNReal) (timeMeasure T) := fun j ↦
      (measurable_toENNReal_of_lsc hφ.lowerSemicontinuous).comp_aemeasurable (hu_seq_meas j)
    have hlsc_enn : LowerSemicontinuous (fun x ↦ (φ x).toENNReal) :=
      lowerSemicontinuous_toENNReal_of_lsc hφ.lowerSemicontinuous
    have hpt_lsc : ∀ᵐ r ∂timeMeasure T,
        (φ (u r)).toENNReal ≤ liminf (fun j ↦ (φ (u_seq j r)).toENNReal) atTop := by
      filter_upwards [hu_ae] with r hlim
      rw [le_liminf_iff]
      intro b hb
      exact hlim ((lowerSemicontinuous_iff_isOpen_preimage.1 hlsc_enn b).mem_nhds hb)
    calc ∫⁻ r in Ioo 0 T, (φ (u r)).toENNReal
        ≤ ∫⁻ r in Ioo 0 T, liminf (fun j ↦ (φ (u_seq j r)).toENNReal) atTop :=
          lintegral_mono_ae hpt_lsc
      _ ≤ liminf (fun j ↦ ∫⁻ r in Ioo 0 T, (φ (u_seq j r)).toENNReal) atTop :=
          lintegral_liminf_le' hm_j
  have hfatou_u : ∫⁻ r in Ioo 0 T, (φ (u r)).toENNReal ≤ ENNReal.ofReal B_φ :=
    hfatou_lim.trans (liminf_le_of_frequently_le (Frequently.of_forall hφ_int_seq))
  obtain ⟨hae_u_dom, hint_φu, heq_u_lint⟩ :=
    integrable_toReal_of_lintegral_toENNReal_le hφ hu_meas hfatou_u
  have hint_φuj_all : ∀ j,
      Integrable (fun r ↦ (φ (u_seq j r)).toReal) (timeMeasure T) ∧
      ENNReal.ofReal (∫ r, (φ (u_seq j r)).toReal ∂timeMeasure T) =
        ∫⁻ r in Ioo 0 T, (φ (u_seq j r)).toENNReal := fun j ↦
    (integrable_toReal_of_lintegral_toENNReal_le hφ (hu_seq_meas j) (hφ_int_seq j)).2
  obtain ⟨v_hat, hv_meas, hv_dom, hv_eq⟩ := exists_measurable_maximizer_barE hφ hq hμ₀
  let v : ℝ → U := fun r ↦ v_hat (⟨max (α r) 0, le_max_right _ _⟩, u r)
  have hv_aemeas : AEMeasurable v (timeMeasure T) := by
    have hmax : AEMeasurable (fun r ↦ (⟨max (α r) 0, le_max_right _ _⟩ : Ici (0 : ℝ)))
        (timeMeasure T) :=
      (hα.memLp_limit.aestronglyMeasurable.aemeasurable.max aemeasurable_const).subtype_mk
    exact hv_meas.comp_aemeasurable (hmax.prodMk hu_meas)
  have hae_v_props : ∀ᵐ r ∂timeMeasure T,
      0 ≤ α r ∧ u r ∈ effectiveDomain φ ∧
        ((reducedE q μ₀ φ (α r) (u r) : ℝ≥0∞) : EReal) = barE q μ₀ φ (α r) (u r) (v r) ∧
        0 ≤ (φ (v r)).toReal ∧ (φ (v r)).toReal ≤ (φ (u r)).toReal ∧
        α r * dist (u r) (v r) ≤ (φ (u r)).toReal ∧
        μ₀ * dist (u r) (v r) ^ q ≤ (φ (u r)).toReal := by
    filter_upwards [hae_α, hae_u_dom] with r hα_r hu_r
    have hproj : (⟨max (α r) 0, le_max_right (α r) 0⟩ : Ici (0 : ℝ)) = ⟨α r, hα_r⟩ := by
      ext; exact max_eq_left hα_r
    have hv_eq_r : ((reducedE q μ₀ φ (α r) (u r) : ℝ≥0∞) : EReal) =
        barE q μ₀ φ (α r) (u r) (v r) := by
      dsimp [v]; rw [hproj]; exact hv_eq (⟨α r, hα_r⟩, u r)
    have hφv_nn : 0 ≤ (φ (v r)).toReal := EReal.coe_le_coe_iff.1
      ((eReal_coe_eq_self ((mem_effectiveDomain_iff φ (v r)).1 (hv_dom _)) (hφ.ne_bot _)) ▸
        hφ.nonneg _)
    have hbar_nn : (0 : EReal) ≤ barE q μ₀ φ (α r) (u r) (v r) := by
      rw [← hv_eq_r]; exact EReal.coe_ennreal_nonneg _
    rw [barE_of_ne_top q μ₀ (α r) ((mem_effectiveDomain_iff φ (u r)).1 hu_r)
      ((mem_effectiveDomain_iff φ (v r)).1 (hv_dom _)), EReal.coe_nonneg] at hbar_nn
    have h1 : 0 ≤ α r * dist (u r) (v r) := mul_nonneg hα_r dist_nonneg
    have h2 : 0 ≤ μ₀ * dist (u r) (v r) ^ q := mul_nonneg hμ₀ (Real.rpow_nonneg dist_nonneg q)
    exact ⟨hα_r, hu_r, hv_eq_r, hφv_nn, by linarith, by linarith, by linarith⟩
  have hm_φ : ∀ {w : ℝ → U}, AEMeasurable w (timeMeasure T) →
      AEMeasurable (fun r ↦ (φ (w r)).toReal) (timeMeasure T) := fun hw ↦
    (measurable_toReal_of_lsc_nonneg hφ.lowerSemicontinuous hφ.nonneg).comp_aemeasurable hw
  have hint_q_of_bd : ∀ {w₁ w₂ : ℝ → U} {M : ℝ}, AEMeasurable w₁ (timeMeasure T) →
      AEMeasurable w₂ (timeMeasure T) → (∀ᵐ r ∂timeMeasure T, dist (w₁ r) (w₂ r) ≤ M) →
      Integrable (fun r ↦ μ₀ * dist (w₁ r) (w₂ r) ^ q) (timeMeasure T) :=
    fun {w₁ w₂ M} hw₁ hw₂ hbd ↦ by
      refine (integrable_const (μ₀ * max M 0 ^ q)).mono' ?_ (hbd.mono fun r hr ↦ ?_)
      · exact ((continuous_const.mul ((continuous_fst.dist continuous_snd).rpow_const
          fun _ ↦ Or.inr hq.le)).measurable.comp_aemeasurable (hw₁.prodMk hw₂)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg hμ₀ (Real.rpow_nonneg dist_nonneg q))]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow dist_nonneg (hr.trans (le_max_left M 0)) hq.le) hμ₀
  have htrunc_le : ∀ N : ℕ,
      ∫ r, (-(α r * dist (u r) (if dist (u r) (v r) ≤ (N : ℝ) then v r else u r)) +
        (φ (u r)).toReal - (φ (if dist (u r) (v r) ≤ (N : ℝ) then v r else u r)).toReal -
        μ₀ * dist (u r) (if dist (u r) (v r) ≤ (N : ℝ) then v r else u r) ^ q)
        ∂timeMeasure T ≤ C := by
    intro N
    let vN : ℝ → U := fun r ↦ if dist (u r) (v r) ≤ (N : ℝ) then v r else u r
    have hvN_meas : AEMeasurable vN (timeMeasure T) :=
      (Measurable.ite (measurableSet_le (measurable_fst.dist measurable_snd) measurable_const)
        measurable_snd measurable_fst).comp_aemeasurable (hu_meas.prodMk hv_aemeas)
    have hvN_dom : ∀ᵐ r ∂timeMeasure T, vN r ∈ effectiveDomain φ :=
      hae_u_dom.mono fun r hu_r ↦ by dsimp [vN]; split_ifs; exacts [hv_dom _, hu_r]
    have hd_vN_le : ∀ r, dist (u r) (vN r) ≤ (N : ℝ) := fun r ↦ by
      dsimp [vN]; split_ifs with hle; exacts [hle, by simp]
    have hd_vN_memLp : MemLp (fun r ↦ dist (u r) (vN r)) (ENNReal.ofReal p) (timeMeasure T) :=
      MemLp.of_bound ((continuous_fst.dist continuous_snd).measurable.comp_aemeasurable
        (hu_meas.prodMk hvN_meas)).aestronglyMeasurable (N : ℝ)
        (Eventually.of_forall fun r ↦ by rw [Real.norm_of_nonneg dist_nonneg]; exact hd_vN_le r)
    have hd_uj_vN_memLp : ∀ j,
        MemLp (fun r ↦ dist (u_seq j r) (vN r)) (ENNReal.ofReal p) (timeMeasure T) := fun j ↦ by
      refine MemLp.of_bound ((continuous_fst.dist continuous_snd).measurable.comp_aemeasurable
        ((hu_seq_meas j).prodMk hvN_meas)).aestronglyMeasurable (R' + (N : ℝ)) ?_
      filter_upwards [hae_dist_u j] with r hr
      rw [Real.norm_of_nonneg dist_nonneg]
      exact (dist_triangle (u_seq j r) (u r) (vN r)).trans (add_le_add hr (hd_vN_le r))
    have hd_strong : Tendsto (fun j ↦ eLpNorm ((fun r ↦ dist (u_seq j r) (vN r)) -
        (fun r ↦ dist (u r) (vN r))) (ENNReal.ofReal p) (timeMeasure T)) atTop (𝓝 0) := by
      let C_nn : ℝ≥0 := ⟨R', hR'_nn⟩
      have hC_nn : (C_nn : ℝ≥0∞) = ENNReal.ofReal R' := (ENNReal.ofReal_eq_coe_nnreal hR'_nn).symm
      refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.ofReal_ne_top
        (Eventually.of_forall fun j ↦ (hd_uj_vN_memLp j).aestronglyMeasurable)
        (memLp_const (1 : ℝ)) (C := C_nn) ?_ ?_
      · refine Eventually.of_forall fun j ↦ ?_
        filter_upwards [hae_dist_u j] with r hr
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_of_pos zero_lt_one,
          ENNReal.ofReal_one, mul_one, hC_nn]
        exact ENNReal.ofReal_le_ofReal ((abs_dist_sub_le _ _ (vN r)).trans hr)
      · filter_upwards [hu_ae] with r hlim; exact hlim.dist tendsto_const_nhds
    have hlim_pair : Tendsto (fun j ↦ ∫ r, α_seq j r * dist (u_seq j r) (vN r) ∂timeMeasure T)
        atTop (𝓝 (∫ r, α r * dist (u r) (vN r) ∂timeMeasure T)) :=
      hα.tendsto_integral_mul_of_strong hpp'.symm hd_uj_vN_memLp hd_vN_memLp hd_strong
    have hint_φvN : Integrable (fun r ↦ (φ (vN r)).toReal) (timeMeasure T) := by
      refine hint_φu.mono' (hm_φ hvN_meas).aestronglyMeasurable ?_
      filter_upwards [hae_v_props] with r ⟨_, _, _, hφv_nn, hφv_le, _, _⟩
      dsimp [vN]; split_ifs
      · rw [abs_of_nonneg hφv_nn]; exact hφv_le
      · rw [abs_of_nonneg (hφv_nn.trans hφv_le)]
    have hlim_q : Tendsto (fun j ↦ ∫ r, μ₀ * dist (u_seq j r) (vN r) ^ q ∂timeMeasure T)
        atTop (𝓝 (∫ r, μ₀ * dist (u r) (vN r) ^ q ∂timeMeasure T)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun _ : ℝ ↦ μ₀ * (R' + (N : ℝ)) ^ q)
        (fun j ↦ ((continuous_const.mul ((continuous_fst.dist continuous_snd).rpow_const
          fun _ ↦ Or.inr hq.le)).measurable.comp_aemeasurable
            ((hu_seq_meas j).prodMk hvN_meas)).aestronglyMeasurable)
        (integrable_const _) (fun j ↦ ?_) (hu_ae.mono fun r hlim ↦
          tendsto_const_nhds.mul ((hlim.dist tendsto_const_nhds).rpow_const (Or.inr hq.le)))
      filter_upwards [hae_dist_u j] with r hr
      rw [Real.norm_of_nonneg (mul_nonneg hμ₀ (Real.rpow_nonneg dist_nonneg q))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg
        ((dist_triangle (u_seq j r) (u r) (vN r)).trans (add_le_add hr (hd_vN_le r))) hq.le) hμ₀
    let I_u : ℝ := ∫ r, (φ (u r)).toReal ∂timeMeasure T
    let I_j : ℕ → ℝ := fun j ↦ ∫ r, (φ (u_seq j r)).toReal ∂timeMeasure T
    have hI_u_nn : 0 ≤ I_u := integral_nonneg fun r ↦ by
      by_cases htop : φ (u r) = ⊤
      · simp [htop]
      · exact EReal.coe_le_coe_iff.1 ((eReal_coe_eq_self htop (hφ.ne_bot _)) ▸ hφ.nonneg _)
    have hI_j_nn : ∀ j, 0 ≤ I_j j := fun j ↦ integral_nonneg fun r ↦ by
      by_cases htop : φ (u_seq j r) = ⊤
      · simp [htop]
      · exact EReal.coe_le_coe_iff.1 ((eReal_coe_eq_self htop (hφ.ne_bot _)) ▸ hφ.nonneg _)
    have hfatou_real : ENNReal.ofReal I_u ≤ liminf (fun j ↦ ENNReal.ofReal (I_j j)) atTop := by
      dsimp [I_u, I_j]; simp_rw [fun j ↦ (hint_φuj_all j).2]; rw [heq_u_lint]; exact hfatou_lim
    let A_j : ℕ → ℝ := fun j ↦ -(∫ r, α_seq j r * dist (u_seq j r) (vN r) ∂timeMeasure T) -
      (∫ r, (φ (vN r)).toReal ∂timeMeasure T) -
      (∫ r, μ₀ * dist (u_seq j r) (vN r) ^ q ∂timeMeasure T)
    let A_0 : ℝ := -(∫ r, α r * dist (u r) (vN r) ∂timeMeasure T) -
      (∫ r, (φ (vN r)).toReal ∂timeMeasure T) - (∫ r, μ₀ * dist (u r) (vN r) ^ q ∂timeMeasure T)
    have := hpp'.symm.ennrealOfReal
    have hAI_le : ∀ j, A_j j + I_j j ≤ C := fun j ↦ by
      have hae_Ej : ∀ᵐ r ∂timeMeasure T, reducedE q μ₀ φ (α_seq j r) (u_seq j r) < ∞ :=
        ae_lt_top' (hmeas_Ej j) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hE_le j))
      have hint_pair_j : Integrable (fun r ↦ -(α_seq j r * dist (u_seq j r) (vN r)))
          (timeMeasure T) :=
        ((hα.memLp_seq j).integrable_mul (hd_uj_vN_memLp j)).neg
      have hint_q_j := hint_q_of_bd (hu_seq_meas j) hvN_meas (M := R' + (N : ℝ))
        ((hae_dist_u j).mono fun r hr ↦
          (dist_triangle (u_seq j r) (u r) (vN r)).trans (add_le_add hr (hd_vN_le r)))
      have hint_E_j : Integrable (fun r ↦ (reducedE q μ₀ φ (α_seq j r) (u_seq j r)).toReal)
          (timeMeasure T) := by
        refine ⟨(ENNReal.measurable_toReal.comp_aemeasurable (hmeas_Ej j)).aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral,
          lintegral_congr_ae (g := fun r ↦ reducedE q μ₀ φ (α_seq j r) (u_seq j r)) ?_]
        · exact lt_of_le_of_lt (hE_le j) ENNReal.ofReal_lt_top
        · filter_upwards [hae_Ej] with r hr
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hr.ne]
      have hpt_bar : ∀ᵐ r ∂timeMeasure T,
          -(α_seq j r * dist (u_seq j r) (vN r)) + (φ (u_seq j r)).toReal -
            (φ (vN r)).toReal - μ₀ * dist (u_seq j r) (vN r) ^ q ≤
            (reducedE q μ₀ φ (α_seq j r) (u_seq j r)).toReal := by
        filter_upwards [hae_αj j, hae_Ej, hvN_dom] with r hα_r hE_r hv_r
        have hu_r := (reducedE_lt_top_iff hφ hq hμ₀ hα_r (u_seq j r)).1 hE_r
        have hle := barE_le_coe_reducedE μ₀ hφ hq hα_r (u_seq j r) hv_r
        rw [barE_of_ne_top q μ₀ (α_seq j r) ((mem_effectiveDomain_iff φ (u_seq j r)).1 hu_r)
          ((mem_effectiveDomain_iff φ (vN r)).1 hv_r),
          ← coe_reducedE_toReal hφ hq hμ₀ hα_r hu_r, EReal.coe_le_coe_iff] at hle
        linarith
      have hint_comb_j : Integrable (fun r ↦ -(α_seq j r * dist (u_seq j r) (vN r)) +
          (φ (u_seq j r)).toReal - (φ (vN r)).toReal - μ₀ * dist (u_seq j r) (vN r) ^ q)
          (timeMeasure T) :=
        ((hint_pair_j.add (hint_φuj_all j).1).sub hint_φvN).sub hint_q_j
      have hcomb_eq : A_j j + I_j j =
          ∫ r, (-(α_seq j r * dist (u_seq j r) (vN r)) + (φ (u_seq j r)).toReal -
            (φ (vN r)).toReal - μ₀ * dist (u_seq j r) (vN r) ^ q) ∂timeMeasure T := by
        dsimp [A_j, I_j]
        rw [← integral_neg]
        have h1 : (∫ r, -(α_seq j r * dist (u_seq j r) (vN r)) ∂timeMeasure T) -
            (∫ r, (φ (vN r)).toReal ∂timeMeasure T) =
            ∫ r, (-(α_seq j r * dist (u_seq j r) (vN r)) - (φ (vN r)).toReal) ∂timeMeasure T :=
          (integral_sub hint_pair_j hint_φvN).symm
        have h2 : (∫ r, (-(α_seq j r * dist (u_seq j r) (vN r)) -
              (φ (vN r)).toReal) ∂timeMeasure T) -
            (∫ r, μ₀ * dist (u_seq j r) (vN r) ^ q ∂timeMeasure T) =
            ∫ r, (-(α_seq j r * dist (u_seq j r) (vN r)) - (φ (vN r)).toReal -
              μ₀ * dist (u_seq j r) (vN r) ^ q) ∂timeMeasure T :=
          (integral_sub (hint_pair_j.sub hint_φvN) hint_q_j).symm
        have h3 : (∫ r, (-(α_seq j r * dist (u_seq j r) (vN r)) - (φ (vN r)).toReal -
              μ₀ * dist (u_seq j r) (vN r) ^ q) ∂timeMeasure T) +
            (∫ r, (φ (u_seq j r)).toReal ∂timeMeasure T) =
            ∫ r, ((-(α_seq j r * dist (u_seq j r) (vN r)) - (φ (vN r)).toReal -
              μ₀ * dist (u_seq j r) (vN r) ^ q) + (φ (u_seq j r)).toReal) ∂timeMeasure T :=
          (integral_add ((hint_pair_j.sub hint_φvN).sub hint_q_j) (hint_φuj_all j).1).symm
        rw [h1, h2, h3]
        exact integral_congr_ae (Eventually.of_forall fun r ↦ by dsimp only; ring)
      have hE_int_eq : (∫ r, (reducedE q μ₀ φ (α_seq j r) (u_seq j r)).toReal ∂timeMeasure T) =
          (functionalEMeas q μ₀ φ T (α_seq j) (u_seq j)).toReal := by
        have h1 := ofReal_integral_eq_lintegral_ofReal hint_E_j
          (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
        have h2 : (∫⁻ r, ENNReal.ofReal (reducedE q μ₀ φ (α_seq j r) (u_seq j r)).toReal
            ∂timeMeasure T) = functionalEMeas q μ₀ φ T (α_seq j) (u_seq j) := by
          rw [functionalEMeas_def]
          exact lintegral_congr_ae (hae_Ej.mono fun r hr ↦ ENNReal.ofReal_toReal hr.ne)
        rw [h2] at h1
        have h3 := congrArg ENNReal.toReal h1
        rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)] at h3
      rw [hcomb_eq]
      calc ∫ r, (-(α_seq j r * dist (u_seq j r) (vN r)) + (φ (u_seq j r)).toReal -
              (φ (vN r)).toReal - μ₀ * dist (u_seq j r) (vN r) ^ q) ∂timeMeasure T
          ≤ ∫ r, (reducedE q μ₀ φ (α_seq j r) (u_seq j r)).toReal ∂timeMeasure T :=
            integral_mono_ae hint_comb_j hint_E_j hpt_bar
        _ = (functionalEMeas q μ₀ φ T (α_seq j) (u_seq j)).toReal := hE_int_eq
        _ ≤ C := (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hE_le j)).trans_eq
            (ENNReal.toReal_ofReal hC)
    have hA0_Iu : A_0 + I_u ≤ C := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hev_A : ∀ᶠ j in atTop, A_0 - ε / 2 < A_j j :=
        (((hlim_pair.neg).sub tendsto_const_nhds).sub hlim_q).eventually (lt_mem_nhds (by linarith))
      have hev_I : ∀ᶠ j in atTop, I_u - ε / 2 ≤ I_j j := by
        rcases le_or_gt (I_u - ε / 2) 0 with hle | hm_pos
        · exact Eventually.of_forall fun j ↦ hle.trans (hI_j_nn j)
        · let m : ℝ := I_u - ε / 2
          have hIu_pos : 0 < I_u := by linarith [show 0 < I_u - ε / 2 from hm_pos]
          have hm_lt : ENNReal.ofReal m < ENNReal.ofReal I_u :=
            (ENNReal.ofReal_lt_ofReal_iff hIu_pos).2 (by dsimp [m]; linarith)
          exact (eventually_lt_of_lt_liminf (hm_lt.trans_le hfatou_real)
            ⟨0, by simp⟩).mono fun j hj ↦
              (lt_of_not_ge fun hle ↦ (ENNReal.ofReal_le_ofReal hle).not_gt hj).le
      obtain ⟨j, hjA, hjI⟩ := (hev_A.and hev_I).exists
      linarith [hAI_le j]
    have hint_pair_0 : Integrable (fun r ↦ -(α r * dist (u r) (vN r))) (timeMeasure T) :=
      (hα.memLp_limit.integrable_mul hd_vN_memLp).neg
    have hint_q_0 := hint_q_of_bd hu_meas hvN_meas (Eventually.of_forall hd_vN_le)
    have hA0_Iu_eq : A_0 + I_u =
        ∫ r, (-(α r * dist (u r) (vN r)) + (φ (u r)).toReal - (φ (vN r)).toReal -
          μ₀ * dist (u r) (vN r) ^ q) ∂timeMeasure T := by
      dsimp [A_0, I_u]
      rw [← integral_neg]
      have h1 : (∫ r, -(α r * dist (u r) (vN r)) ∂timeMeasure T) -
          (∫ r, (φ (vN r)).toReal ∂timeMeasure T) =
          ∫ r, (-(α r * dist (u r) (vN r)) - (φ (vN r)).toReal) ∂timeMeasure T :=
        (integral_sub hint_pair_0 hint_φvN).symm
      have h2 : (∫ r, (-(α r * dist (u r) (vN r)) - (φ (vN r)).toReal) ∂timeMeasure T) -
          (∫ r, μ₀ * dist (u r) (vN r) ^ q ∂timeMeasure T) =
          ∫ r, (-(α r * dist (u r) (vN r)) - (φ (vN r)).toReal -
            μ₀ * dist (u r) (vN r) ^ q) ∂timeMeasure T :=
        (integral_sub (hint_pair_0.sub hint_φvN) hint_q_0).symm
      have h3 : (∫ r, (-(α r * dist (u r) (vN r)) - (φ (vN r)).toReal -
            μ₀ * dist (u r) (vN r) ^ q) ∂timeMeasure T) +
          (∫ r, (φ (u r)).toReal ∂timeMeasure T) =
          ∫ r, ((-(α r * dist (u r) (vN r)) - (φ (vN r)).toReal -
            μ₀ * dist (u r) (vN r) ^ q) + (φ (u r)).toReal) ∂timeMeasure T :=
        (integral_add ((hint_pair_0.sub hint_φvN).sub hint_q_0) hint_φu).symm
      rw [h1, h2, h3]
      exact integral_congr_ae (Eventually.of_forall fun r ↦ by dsimp only; ring)
    rwa [hA0_Iu_eq] at hA0_Iu
  let g_N : ℕ → ℝ → ℝ := fun N r ↦
    -(α r * dist (u r) (if dist (u r) (v r) ≤ (N : ℝ) then v r else u r)) +
      (φ (u r)).toReal - (φ (if dist (u r) (v r) ≤ (N : ℝ) then v r else u r)).toReal -
      μ₀ * dist (u r) (if dist (u r) (v r) ≤ (N : ℝ) then v r else u r) ^ q
  let g_inf : ℝ → ℝ := fun r ↦
    -(α r * dist (u r) (v r)) + (φ (u r)).toReal - (φ (v r)).toReal - μ₀ * dist (u r) (v r) ^ q
  have hgN_meas : ∀ N, AEStronglyMeasurable (g_N N) (timeMeasure T) := fun N ↦ by
    let vN : ℝ → U := fun r ↦ if dist (u r) (v r) ≤ (N : ℝ) then v r else u r
    have hvN_meas : AEMeasurable vN (timeMeasure T) :=
      (Measurable.ite (measurableSet_le (measurable_fst.dist measurable_snd) measurable_const)
        measurable_snd measurable_fst).comp_aemeasurable (hu_meas.prodMk hv_aemeas)
    have hm1 : AEMeasurable (fun r ↦ -(α r * dist (u r) (vN r))) (timeMeasure T) :=
      (hα.memLp_limit.aestronglyMeasurable.aemeasurable.mul
        ((continuous_fst.dist continuous_snd).measurable.comp_aemeasurable
          (hu_meas.prodMk hvN_meas))).neg
    have hm4 : AEMeasurable (fun r ↦ μ₀ * dist (u r) (vN r) ^ q) (timeMeasure T) :=
      (continuous_const.mul ((continuous_fst.dist continuous_snd).rpow_const
        fun _ ↦ Or.inr hq.le)).measurable.comp_aemeasurable (hu_meas.prodMk hvN_meas)
    exact (((hm1.add (hm_φ hu_meas)).sub (hm_φ hvN_meas)).sub hm4).aestronglyMeasurable
  have hgN_bound : ∀ N, ∀ᵐ r ∂timeMeasure T, ‖g_N N r‖ ≤ 4 * (φ (u r)).toReal := fun N ↦ by
    filter_upwards [hae_v_props] with r ⟨hα_r, _, _, hφv_nn, hφv_le, hαd_le, hqd_le⟩
    dsimp [g_N]; split_ifs with hle
    · rw [abs_le]
      have h1 : 0 ≤ α r * dist (u r) (v r) := mul_nonneg hα_r dist_nonneg
      have h2 : 0 ≤ μ₀ * dist (u r) (v r) ^ q := mul_nonneg hμ₀ (Real.rpow_nonneg dist_nonneg q)
      have h3 : 0 ≤ (φ (u r)).toReal := hφv_nn.trans hφv_le
      constructor <;> linarith
    · simp only [dist_self, mul_zero, neg_zero, zero_add, Real.zero_rpow hq.ne', sub_self, abs_zero]
      have h3 : 0 ≤ (φ (u r)).toReal := hφv_nn.trans hφv_le
      linarith
  have hgN_lim : ∀ᵐ r ∂timeMeasure T, Tendsto (fun N ↦ g_N N r) atTop (𝓝 (g_inf r)) :=
    Eventually.of_forall fun r ↦ by
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge (dist (u r) (v r))
      exact tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ by
        simp [g_N, g_inf, hN₀.trans (Nat.cast_le.2 hN)]
  have hginf_int_le : ∫ r, g_inf r ∂timeMeasure T ≤ C := le_of_tendsto
    (MeasureTheory.tendsto_integral_of_dominated_convergence (fun r ↦ 4 * (φ (u r)).toReal)
      hgN_meas (hint_φu.const_mul 4) hgN_bound hgN_lim) (Eventually.of_forall htrunc_le)
  have hae_ginf_eq : g_inf =ᵐ[timeMeasure T] fun r ↦ (reducedE q μ₀ φ (α r) (u r)).toReal := by
    filter_upwards [hae_v_props] with r ⟨hα_r, hu_r, hv_eq_r, _, _, _, _⟩
    rw [← coe_reducedE_toReal hφ hq hμ₀ hα_r hu_r,
      barE_of_ne_top q μ₀ (α r) ((mem_effectiveDomain_iff φ (u r)).1 hu_r)
        ((mem_effectiveDomain_iff φ (v r)).1 (hv_dom _)), EReal.coe_eq_coe_iff] at hv_eq_r
    dsimp [g_inf]; linarith [hv_eq_r]
  have hE_int : Integrable (fun r ↦ (reducedE q μ₀ φ (α r) (u r)).toReal) (timeMeasure T) := by
    refine ((hint_φu.const_mul 4).mono' (aestronglyMeasurable_of_tendsto_ae atTop hgN_meas hgN_lim)
      ?_).congr hae_ginf_eq
    filter_upwards [ae_all_iff.2 hgN_bound, hgN_lim] with r hb hlim
    exact le_of_tendsto hlim.norm (Eventually.of_forall hb)
  have hae_E_fin : ∀ᵐ r ∂timeMeasure T, reducedE q μ₀ φ (α r) (u r) ≠ ∞ :=
    hae_v_props.mono fun r ⟨hα_r, hu_r, _, _, _, _, _⟩ ↦
      (reducedE_ne_top_iff hφ hq hμ₀ hα_r (u r)).2 hu_r
  have hE_eq_ofReal : functionalEMeas q μ₀ φ T α u =
      ENNReal.ofReal (∫ r, (reducedE q μ₀ φ (α r) (u r)).toReal ∂timeMeasure T) := by
    rw [functionalEMeas_def, ofReal_integral_eq_lintegral_ofReal hE_int
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
    exact lintegral_congr_ae (hae_E_fin.mono fun r hr ↦ (ENNReal.ofReal_toReal hr).symm)
  rw [hE_eq_ofReal, integral_congr_ae hae_ginf_eq.symm]
  exact ENNReal.ofReal_le_ofReal hginf_int_le

/-- Lower semicontinuity of the time-integrated action-error functional `𝓔` (Proposition 5.1,
`\label{prop:BBlsc}`). -/
theorem functionalEMeas_le_liminf {U : Type*} [MetricSpace U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U] [MeasurableSpace U] [BorelSpace U]
    {p p' q μ₀ T : ℝ} {φ : U → EReal} {α_seq : ℕ → ℝ → ℝ} {α : ℝ → ℝ}
    {u_seq : ℕ → ℝ → U} {u : ℝ → U} {η_seq : ℕ → ℝ → ℝ} {η : ℝ → ℝ}
    (hφ : IsDrivingEnergy φ) (hpp' : p.HolderConjugate p') (hq : 0 < q) (hμ₀ : 0 ≤ μ₀)
    (hT : 0 < T) (hα : TendstoWeakLp p' T α_seq α)
    (hu_seq_meas : ∀ j, AEMeasurable (u_seq j) (timeMeasure T))
    (hu_meas : AEMeasurable u (timeMeasure T))
    (hu_ae : ∀ᵐ t ∂timeMeasure T, Tendsto (fun j ↦ u_seq j t) atTop (𝓝 (u t)))
    (hη : TendstoWeakLp 1 T η_seq η)
    (hdist : ∀ j ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ T →
      dist (u_seq j s) (u_seq j t) ≤ ∫ r in s..t, η_seq j r) :
    functionalEMeas q μ₀ φ T α u ≤
      liminf (fun j ↦ functionalEMeas q μ₀ φ T (α_seq j) (u_seq j)) atTop := by
  set L : ℝ≥0∞ := liminf (fun j ↦ functionalEMeas q μ₀ φ T (α_seq j) (u_seq j)) atTop
  rcases eq_or_ne L ∞ with hL | hL
  · rw [hL]; exact le_top
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hlt : L < L + (ε : ℝ≥0∞) := ENNReal.lt_add_right hL (ENNReal.coe_ne_zero.2 hε.ne')
    obtain ⟨σ, hσ, hσ_lt⟩ := extraction_of_frequently_atTop
      (frequently_lt_of_liminf_lt (h := hlt))
    have hsum_fin : L + (ε : ℝ≥0∞) ≠ ∞ := ENNReal.add_ne_top.2 ⟨hL, ENNReal.coe_ne_top⟩
    let C : ℝ := (L + (ε : ℝ≥0∞)).toReal
    have hC_eq : ENNReal.ofReal C = L + (ε : ℝ≥0∞) := ENNReal.ofReal_toReal hsum_fin
    rw [← hC_eq]
    refine functionalEMeas_le_ofReal_of_forall_le hφ hpp' hq hμ₀ hT ENNReal.toReal_nonneg
      (hα.comp_subseq hσ) (fun k ↦ hu_seq_meas (σ k)) hu_meas
      (hu_ae.mono fun _ ht ↦ ht.comp hσ.tendsto_atTop) (hη.comp_subseq hσ)
      (fun k s t hs hst ht ↦ hdist (σ k) hs hst ht) (fun k ↦ ?_)
    rw [hC_eq]; exact (hσ_lt k).le

end ActionErrorLSC

end Papers.arxiv_2606_14432
