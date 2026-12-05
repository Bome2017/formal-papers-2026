module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Fischer, Kaja Krhač, Timo Reis,
   Alexander Wierzba, "Analysis of a coupled magneto-quasistatic--mechanical model of an eddy
   current brake", arXiv:2608.05606, https://arxiv.org/abs/2608.05606. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05606.CoupledOperators

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Restriction and Concatenation of Coupled Variation-of-Constants Solutions

Provides restriction (`CoupledVoCSolution.restrict`) and time-concatenation
(`CoupledVoCSolution.concat`) of solutions to the integrated variation-of-constants system
(`eq:coupled_voc_fixed_point`) used in Proposition `prop:local_solvability_integral_system`
(lines 2997–3048 of `paper_weak.tex`).

Source discrepancies: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2608_05606

open Filter MeasureTheory Metric Set TopologicalSpace
open TauCeti (EvolutionSpace)
open TauCeti.Semigroups (StronglyContinuousSemigroup ContractionSemigroup)
open scoped ENNReal InnerProductSpace NNReal Topology

private abbrev coupledForcing {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m) {δ : ℝ}
    (hδ : 0 < δ) (B : C(Icc 0 δ, MagneticEnergySpace b)) (L : C(Icc 0 δ, ℝ)) (τ : ℝ) :
    StrongDual ℝ (FiniteDissipationSpace b) :=
  emInputL b (inp.coilCurrent τ) + diskInputL b
    (diskVelocityCrossL b (L (Set.projIcc 0 δ hδ.le τ)) (B (Set.projIcc 0 δ hδ.le τ)))

private abbrev torqueIntegrand {m : ℕ} (b : EddyCurrentBrake m) {δ : ℝ} (hδ : 0 < δ)
    (B : C(Icc 0 δ, MagneticEnergySpace b))
    (v : Lp (FiniteDissipationSpace b) 2 (volume.restrict (Ioo 0 δ))) (τ : ℝ) : ℝ :=
  torqueMap b (B (Set.projIcc 0 δ hδ.le τ)) (diskCurrentObsL b (v τ))

private lemma intervalIntegrable_Ioo_mono {f : ℝ → ℝ} {a b c d : ℝ} (h : IntegrableOn f (Ioo a b))
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) : IntervalIntegrable f volume c d :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd).mpr (h.mono_set (Ioo_subset_Ioo hac hdb))

private lemma memLp_diskVelocityCross_comp {m : ℕ} (b : EddyCurrentBrake m) {δ : ℝ} (hδ : 0 < δ)
    (magCont : C(Icc 0 δ, MagneticEnergySpace b)) (angMom : C(Icc 0 δ, ℝ)) :
    MemLp (fun t : ℝ ↦ diskVelocityCrossL b (angMom (Set.projIcc 0 δ hδ.le t))
      (magCont (Set.projIcc 0 δ hδ.le t))) 2 (volume.restrict (Ioo 0 δ)) :=
  (Continuous.continuousOn
    (((diskVelocityCrossL b).continuous.comp
      (angMom.continuous.comp continuous_projIcc)).clm_apply
      (magCont.continuous.comp continuous_projIcc)) |>.memLp_top_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self).mono_exponent le_top

private lemma memLp_coupled_forcing {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m)
    {δ : ℝ} (hδ : 0 < δ) (magCont : C(Icc 0 δ, MagneticEnergySpace b)) (angMom : C(Icc 0 δ, ℝ)) :
    MemLp (coupledForcing b inp hδ magCont angMom) 2 (volume.restrict (Ioo 0 δ)) :=
  ((emInputL b).comp_memLp' (inp.coilCurrent_locL2 δ hδ)).add
    ((diskInputL b).comp_memLp' (memLp_diskVelocityCross_comp b hδ magCont angMom))

private lemma integrableOn_torque_comp {m : ℕ} (b : EddyCurrentBrake m) {δ : ℝ} (hδ : 0 < δ)
    (magVal : Lp (FiniteDissipationSpace b) 2 (volume.restrict (Ioo 0 δ)))
    (magCont : C(Icc 0 δ, MagneticEnergySpace b)) :
    IntegrableOn (torqueIntegrand b hδ magCont magVal) (Ioo 0 δ) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 δ)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  obtain ⟨c_T, hc_T, hbd⟩ := exists_torqueMap_bound b
  let gB : ℝ → MagneticEnergySpace b := fun τ ↦ magCont (Set.projIcc 0 δ hδ.le τ)
  have hgB : Continuous gB := magCont.continuous.comp continuous_projIcc
  obtain ⟨MB, hMB⟩ := isCompact_Icc.exists_bound_of_continuousOn hgB.continuousOn
  have hJd := (diskCurrentObsL b).comp_memLp' (Lp.memLp magVal)
  refine ((hJd.integrable one_le_two).norm.const_mul (c_T * max MB 0)).mono'
    ((((torqueMap b).continuous.comp continuous_fst).clm_apply
      continuous_snd).comp_aestronglyMeasurable
      (hgB.aestronglyMeasurable.prodMk hJd.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  rw [Real.norm_eq_abs]
  exact (hbd _ _).trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((hMB τ ⟨hτ.1.le, hτ.2.le⟩).trans (le_max_left _ _)) hc_T.le)
    (norm_nonneg _)

private lemma intervalIntegrable_extrapolated_realOperator {m : ℕ} (b : EddyCurrentBrake m)
    {T : ℝ} {f : ℝ → StrongDual ℝ (FiniteDissipationSpace b)}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) {a b' t : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b') (hb : b' ≤ T) :
    IntervalIntegrable (fun τ ↦
      (mqsExtrapolatedSemigroup b).toStronglyContinuousSemigroup.realOperator (t - τ) (f τ))
      volume a b' := by
  let S := (mqsExtrapolatedSemigroup b).toStronglyContinuousSemigroup
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hmeas : AEStronglyMeasurable (fun τ ↦ S.realOperator (t - τ) (f τ))
      (volume.restrict (Ioo 0 T)) :=
    hf.aestronglyMeasurable.apply_of_forall_of_continuousAt
      (g := fun τ ℓ ↦ S.realOperator (t - τ) ℓ)
      (fun ℓ ↦ ((S.continuous_realOperator_apply ℓ).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun τ ↦ (S.realOperator (t - τ)).continuous.continuousAt)
  have hint : IntegrableOn (fun τ ↦ S.realOperator (t - τ) (f τ)) (Ioo 0 T) :=
    (hf.integrable one_le_two).norm.mono' hmeas <| Eventually.of_forall fun τ ↦
      ((S.realOperator (t - τ)).le_opNorm _).trans <| by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          ((mqsExtrapolatedSemigroup b).contracting_real (t - τ)) (norm_nonneg _)
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
    (hint.mono_set (Ioo_subset_Ioo ha hb))

private lemma integral_sub_right_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (t₀ t : ℝ) : ∫ r in (0 : ℝ)..(t - t₀), f r = ∫ τ in t₀..t, f (τ - t₀) := by
  have h := intervalIntegral.integral_comp_sub_right f t₀ (a := t₀) (b := t)
  rw [sub_self t₀] at h; exact h.symm

section Glue
variable {X : Type*} [TopologicalSpace X] {t₀ δ : ℝ} (ht₀ : 0 < t₀) (hδ : 0 < δ)
  (f₁ : C(Icc 0 t₀, X)) (f₂ : C(Icc 0 δ, X))
  (hglue : f₁ ⟨t₀, right_mem_Icc.mpr ht₀.le⟩ = f₂ ⟨0, left_mem_Icc.mpr hδ.le⟩)

private def glueContinuousMap : C(Icc 0 (t₀ + δ), X) :=
  ⟨fun t ↦ if t.1 ≤ t₀ then f₁ (Set.projIcc 0 t₀ ht₀.le t.1)
    else f₂ (Set.projIcc 0 δ hδ.le (t.1 - t₀)),
    Continuous.if_le (f₁.continuous.comp (continuous_projIcc.comp continuous_subtype_val))
      (f₂.continuous.comp (continuous_projIcc.comp (continuous_subtype_val.sub continuous_const)))
      continuous_subtype_val continuous_const
      fun _ ht ↦ by simp only [ht, Set.projIcc_right, sub_self, Set.projIcc_left]; exact hglue⟩

private lemma glueContinuousMap_of_le (t : Icc 0 (t₀ + δ)) (ht : t.1 ≤ t₀) :
    glueContinuousMap ht₀ hδ f₁ f₂ hglue t = f₁ ⟨t.1, t.2.1, ht⟩ := by
  change (if t.1 ≤ t₀ then f₁ (Set.projIcc 0 t₀ ht₀.le t.1) else _) = _
  simp only [ht, ↓reduceIte, Set.projIcc_of_mem ht₀.le ⟨t.2.1, ht⟩]

private lemma glueContinuousMap_of_ge (t : Icc 0 (t₀ + δ)) (ht : t₀ ≤ t.1) :
    glueContinuousMap ht₀ hδ f₁ f₂ hglue t =
      f₂ ⟨t.1 - t₀, sub_nonneg.mpr ht, by linarith [t.2.2]⟩ := by
  change (if t.1 ≤ t₀ then f₁ (Set.projIcc 0 t₀ ht₀.le t.1)
    else f₂ (Set.projIcc 0 δ hδ.le (t.1 - t₀))) = _
  rcases eq_or_lt_of_le ht with hEq | hlt
  · simp only [hEq.symm.le, ↓reduceIte]
    have h1 : Set.projIcc 0 t₀ ht₀.le t.1 = ⟨t₀, right_mem_Icc.mpr ht₀.le⟩ := by
      rw [← hEq, Set.projIcc_right]
    have h2 : (⟨t.1 - t₀, sub_nonneg.mpr ht, by linarith [t.2.2]⟩ : Icc 0 δ) =
        ⟨0, left_mem_Icc.mpr hδ.le⟩ := Subtype.ext (by linarith)
    rw [h1, h2]; exact hglue
  · simp only [not_le.mpr hlt, ↓reduceIte,
      Set.projIcc_of_mem hδ.le ⟨sub_nonneg.mpr ht, by linarith [t.2.2]⟩]

private lemma glueContinuousMap_projIcc_le {τ : ℝ} (hτ : τ ∈ Icc 0 t₀) :
    glueContinuousMap ht₀ hδ f₁ f₂ hglue (Set.projIcc 0 (t₀ + δ) (add_pos ht₀ hδ).le τ) =
      f₁ (Set.projIcc 0 t₀ ht₀.le τ) := by
  have hτT : τ ∈ Icc 0 (t₀ + δ) := ⟨hτ.1, hτ.2.trans (by linarith)⟩
  rw [Set.projIcc_of_mem (add_pos ht₀ hδ).le hτT, Set.projIcc_of_mem ht₀.le hτ,
    glueContinuousMap_of_le ht₀ hδ f₁ f₂ hglue ⟨τ, hτT⟩ hτ.2]

private lemma glueContinuousMap_projIcc_ge {τ : ℝ} (hτ : τ ∈ Icc t₀ (t₀ + δ)) :
    glueContinuousMap ht₀ hδ f₁ f₂ hglue (Set.projIcc 0 (t₀ + δ) (add_pos ht₀ hδ).le τ) =
      f₂ (Set.projIcc 0 δ hδ.le (τ - t₀)) := by
  have hτT : τ ∈ Icc 0 (t₀ + δ) := ⟨ht₀.le.trans hτ.1, hτ.2⟩
  have hτδ : τ - t₀ ∈ Icc 0 δ := ⟨sub_nonneg.mpr hτ.1, by linarith [hτ.2]⟩
  rw [Set.projIcc_of_mem (add_pos ht₀ hδ).le hτT, Set.projIcc_of_mem hδ.le hτδ,
    glueContinuousMap_of_ge ht₀ hδ f₁ f₂ hglue ⟨τ, hτT⟩ hτ.1]
end Glue

private lemma restrict_Ioo_add_eq {t₀ δ : ℝ} (ht₀ : 0 < t₀) (hδ : 0 < δ) :
    volume.restrict (Ioo 0 (t₀ + δ)) =
      volume.restrict (Ioo 0 t₀) + volume.restrict (Ioo t₀ (t₀ + δ)) := by
  have hae : (Ioo 0 t₀ ∪ Ioo t₀ (t₀ + δ) : Set ℝ) =ᵐ[volume] Ioo 0 (t₀ + δ) := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun _ hx ↦ ?_) measure_empty,
      measure_mono_null (fun _ hx ↦ ?_) (measure_singleton t₀)⟩
    · rcases hx.1 with h1 | h2
      · exact absurd ⟨h1.1, h1.2.trans (by linarith)⟩ hx.2
      · exact absurd ⟨ht₀.trans h2.1, h2.2⟩ hx.2
    · rcases hx with ⟨⟨h0, hlt⟩, hnot⟩
      simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hnot
      rcases hnot with ⟨h1 | h2, h3 | h4⟩ <;> simp only [mem_singleton_iff] <;> linarith
  rw [← Measure.restrict_congr_set hae,
    Measure.restrict_union (s := Ioo 0 t₀) (t := Ioo t₀ (t₀ + δ))
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2.le h2.1) measurableSet_Ioo]

private lemma ae_of_measure_eq_add {μ μ₁ μ₂ : Measure ℝ} (h : μ = μ₁ + μ₂) {p : ℝ → Prop}
    (h1 : ∀ᵐ τ ∂μ₁, p τ) (h2 : ∀ᵐ τ ∂μ₂, p τ) : ∀ᵐ τ ∂μ, p τ := by
  rw [h, ae_add_measure_iff]; exact ⟨h1, h2⟩

private lemma measurePreserving_sub_Ioo (t₀ δ : ℝ) :
    MeasurePreserving (fun τ : ℝ ↦ τ - t₀) (volume.restrict (Ioo t₀ (t₀ + δ)))
      (volume.restrict (Ioo 0 δ)) := by
  have hpre : (fun τ : ℝ ↦ τ - t₀) ⁻¹' Ioo 0 δ = Ioo t₀ (t₀ + δ) := by
    ext τ; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
  simpa only [hpre] using (measurePreserving_sub_right (volume : Measure ℝ) t₀).restrict_preimage
    (s := Ioo 0 δ) measurableSet_Ioo

section RestrictSec
variable {m : ℕ} {b : EddyCurrentBrake m} {inp : BrakeInputs m} {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁)
  {hδ₂ : 0 < δ₂} (hδ₁₂ : δ₁ ≤ δ₂) {B₀ : MagneticEnergySpace b} {L₀ : ℝ}
  (sol : CoupledVoCSolution b inp hδ₂ B₀ L₀)

/-- Restricting a `CoupledVoCSolution` from $[0, \delta_2]$ to $[0, \delta_1]$. -/
def CoupledVoCSolution.restrict : CoupledVoCSolution b inp hδ₁ B₀ L₀ := by
  have hmem : MemLp (sol.magVal : ℝ → FiniteDissipationSpace b) 2 (volume.restrict (Ioo 0 δ₁)) :=
    (Lp.memLp sol.magVal).mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hδ₁₂) le_rfl)
  refine
    { magVal := hmem.toLp sol.magVal
      magCont := ⟨fun t ↦ sol.magCont ⟨t.1, t.2.1, t.2.2.trans hδ₁₂⟩,
        sol.magCont.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
      mag_compat := by
        filter_upwards [hmem.coeFn_toLp,
          ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hδ₁₂) le_rfl) sol.mag_compat,
          ae_restrict_mem measurableSet_Ioo] with _ h1 h2 hτ
        rw [h1, h2, Set.projIcc_of_mem hδ₁.le ⟨hτ.1.le, hτ.2.le⟩,
          Set.projIcc_of_mem hδ₂.le ⟨hτ.1.le, hτ.2.le.trans hδ₁₂⟩]; rfl
      angMom := ⟨fun t ↦ sol.angMom ⟨t.1, t.2.1, t.2.2.trans hδ₁₂⟩,
        sol.angMom.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
      voc_mag := fun t ↦ by
        change FiniteDissipationSpace.gelfandEmbedL b
          (sol.magCont ⟨t.1, t.2.1, t.2.2.trans hδ₁₂⟩) = _
        rw [sol.voc_mag ⟨t.1, t.2.1, t.2.2.trans hδ₁₂⟩]; congr 1
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le t.2.1] at hτ
        rw [Set.projIcc_of_mem hδ₁.le ⟨hτ.1, hτ.2.trans t.2.2⟩,
          Set.projIcc_of_mem hδ₂.le ⟨hτ.1, (hτ.2.trans t.2.2).trans hδ₁₂⟩]; rfl
      voc_angMom := fun t ↦ by
        change sol.angMom ⟨t.1, t.2.1, t.2.2.trans hδ₁₂⟩ = _
        rw [sol.voc_angMom ⟨t.1, t.2.1, t.2.2.trans hδ₁₂⟩]; congr 2
        rw [intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le t.2.1,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right t.2.2) le_rfl)
            hmem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with _ h1 hτ
        rw [h1, Set.projIcc_of_mem hδ₁.le ⟨hτ.1.le, hτ.2.le.trans t.2.2⟩,
          Set.projIcc_of_mem hδ₂.le ⟨hτ.1.le, (hτ.2.le.trans t.2.2).trans hδ₁₂⟩]; rfl }

/-- Continuous magnetic trajectory of `CoupledVoCSolution.restrict`. -/
theorem CoupledVoCSolution.restrict_magCont (t : Icc 0 δ₁) :
    (sol.restrict hδ₁ hδ₁₂).magCont t = sol.magCont ⟨t.1, t.2.1, t.2.2.trans hδ₁₂⟩ := by rfl

/-- Continuous angular momentum trajectory of `CoupledVoCSolution.restrict`. -/
theorem CoupledVoCSolution.restrict_angMom (t : Icc 0 δ₁) :
    (sol.restrict hδ₁ hδ₁₂).angMom t = sol.angMom ⟨t.1, t.2.1, t.2.2.trans hδ₁₂⟩ := by rfl
end RestrictSec

section ConcatHelpers
variable {m : ℕ} {b : EddyCurrentBrake m} {inp : BrakeInputs m} {t₀ δ : ℝ}
  (ht₀ : 0 < t₀) (hδ : 0 < δ) {B₀ : MagneticEnergySpace b} {L₀ : ℝ}
  (sol₁ : CoupledVoCSolution b inp ht₀ B₀ L₀)
  (sol₂ : CoupledVoCSolution b (inp.shift t₀ ht₀.le) hδ
    (sol₁.magCont ⟨t₀, right_mem_Icc.mpr ht₀.le⟩) (sol₁.angMom ⟨t₀, right_mem_Icc.mpr ht₀.le⟩))

private lemma mqs_gelfand_comm (s : ℝ) (x : MagneticEnergySpace b) :
    FiniteDissipationSpace.gelfandEmbedL b
        ((mqsSemigroup b).toStronglyContinuousSemigroup.realOperator s x) =
      (mqsExtrapolatedSemigroup b).toStronglyContinuousSemigroup.realOperator s
        (FiniteDissipationSpace.gelfandEmbedL b x) := by
  rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    mqsExtrapolatedSemigroup_gelfandEmbedL]

private lemma memLp_concat_vFun :
    MemLp (fun τ ↦ if τ < t₀ then sol₁.magVal τ else sol₂.magVal (τ - t₀))
      2 (volume.restrict (Ioo 0 (t₀ + δ))) := by
  have hv1 : (fun τ ↦ if τ < t₀ then sol₁.magVal τ else sol₂.magVal (τ - t₀)) =ᵐ[
      volume.restrict (Ioo 0 t₀)] sol₁.magVal :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hτ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hτ.2 h
  have hv2 : (fun τ ↦ if τ < t₀ then sol₁.magVal τ else sol₂.magVal (τ - t₀)) =ᵐ[
      volume.restrict (Ioo t₀ (t₀ + δ))] fun τ ↦ sol₂.magVal (τ - t₀) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hτ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h hτ.1.not_gt
  rw [restrict_Ioo_add_eq ht₀ hδ]
  exact ((Lp.memLp sol₁.magVal).ae_eq hv1.symm).add_measure
    (((Lp.memLp sol₂.magVal).comp_measurePreserving (measurePreserving_sub_Ioo t₀ δ)).ae_eq
      hv2.symm)

private def concatMagVal : Lp (FiniteDissipationSpace b) 2 (volume.restrict (Ioo 0 (t₀ + δ))) :=
  (memLp_concat_vFun ht₀ hδ sol₁ sol₂).toLp _

private def concatMagCont : C(Icc 0 (t₀ + δ), MagneticEnergySpace b) :=
  glueContinuousMap ht₀ hδ sol₁.magCont sol₂.magCont sol₂.mag_init.symm

private def concatAngMom : C(Icc 0 (t₀ + δ), ℝ) :=
  glueContinuousMap ht₀ hδ sol₁.angMom sol₂.angMom sol₂.angMom_init.symm

private lemma concatMagVal_ae_left :
    (concatMagVal ht₀ hδ sol₁ sol₂ : ℝ → FiniteDissipationSpace b) =ᵐ[
      volume.restrict (Ioo 0 t₀)] sol₁.magVal := by
  have hsub : Ioo (0 : ℝ) t₀ ⊆ Ioo 0 (t₀ + δ) := Ioo_subset_Ioo_right (by linarith)
  have h1 : (concatMagVal ht₀ hδ sol₁ sol₂ : ℝ → FiniteDissipationSpace b) =ᵐ[
      volume.restrict (Ioo 0 t₀)] fun τ ↦ if τ < t₀ then sol₁.magVal τ else sol₂.magVal (τ - t₀) :=
    ae_mono (Measure.restrict_mono hsub le_rfl) (memLp_concat_vFun ht₀ hδ sol₁ sol₂).coeFn_toLp
  have h2 : (fun τ ↦ if τ < t₀ then sol₁.magVal τ else sol₂.magVal (τ - t₀)) =ᵐ[
      volume.restrict (Ioo 0 t₀)] sol₁.magVal :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hτ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hτ.2 h
  exact Filter.EventuallyEq.trans h1 h2

private lemma concatMagVal_ae_right :
    (concatMagVal ht₀ hδ sol₁ sol₂ : ℝ → FiniteDissipationSpace b) =ᵐ[
      volume.restrict (Ioo t₀ (t₀ + δ))] fun τ ↦ sol₂.magVal (τ - t₀) := by
  have hsub : Ioo t₀ (t₀ + δ) ⊆ Ioo 0 (t₀ + δ) := Ioo_subset_Ioo_left ht₀.le
  have h1 : (concatMagVal ht₀ hδ sol₁ sol₂ : ℝ → FiniteDissipationSpace b) =ᵐ[
      volume.restrict (Ioo t₀ (t₀ + δ))]
      fun τ ↦ if τ < t₀ then sol₁.magVal τ else sol₂.magVal (τ - t₀) :=
    ae_mono (Measure.restrict_mono hsub le_rfl) (memLp_concat_vFun ht₀ hδ sol₁ sol₂).coeFn_toLp
  have h2 : (fun τ ↦ if τ < t₀ then sol₁.magVal τ else sol₂.magVal (τ - t₀)) =ᵐ[
      volume.restrict (Ioo t₀ (t₀ + δ))] fun τ ↦ sol₂.magVal (τ - t₀) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hτ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h hτ.1.not_gt
  exact Filter.EventuallyEq.trans h1 h2

private lemma concat_forcing_eq_left {τ : ℝ} (hτ : τ ∈ Icc 0 t₀) :
    coupledForcing b inp (add_pos ht₀ hδ) (concatMagCont ht₀ hδ sol₁ sol₂)
        (concatAngMom ht₀ hδ sol₁ sol₂) τ =
      coupledForcing b inp ht₀ sol₁.magCont sol₁.angMom τ :=
  congrArg (emInputL b (inp.coilCurrent τ) + diskInputL b ·) <|
    congrArg₂ (fun L B ↦ diskVelocityCrossL b L B)
      (glueContinuousMap_projIcc_le ht₀ hδ sol₁.angMom sol₂.angMom sol₂.angMom_init.symm hτ)
      (glueContinuousMap_projIcc_le ht₀ hδ sol₁.magCont sol₂.magCont sol₂.mag_init.symm hτ)

private lemma concat_forcing_eq_right {τ : ℝ} (hτ : τ ∈ Icc t₀ (t₀ + δ)) :
    coupledForcing b inp (add_pos ht₀ hδ) (concatMagCont ht₀ hδ sol₁ sol₂)
        (concatAngMom ht₀ hδ sol₁ sol₂) τ =
      coupledForcing b (inp.shift t₀ ht₀.le) hδ sol₂.magCont sol₂.angMom (τ - t₀) :=
  congrArg₂ (· + ·)
    (congrArg (emInputL b) (by rw [BrakeInputs.shift_coilCurrent, add_sub_cancel]))
    (congrArg (diskInputL b) <| congrArg₂ (fun L B ↦ diskVelocityCrossL b L B)
      (glueContinuousMap_projIcc_ge ht₀ hδ sol₁.angMom sol₂.angMom sol₂.angMom_init.symm hτ)
      (glueContinuousMap_projIcc_ge ht₀ hδ sol₁.magCont sol₂.magCont sol₂.mag_init.symm hτ))

private lemma concat_voc_mag_gt (t : Icc 0 (t₀ + δ)) (ht : t₀ < t.1) :
    FiniteDissipationSpace.gelfandEmbedL b (concatMagCont ht₀ hδ sol₁ sol₂ t) =
      FiniteDissipationSpace.gelfandEmbedL b
        ((mqsSemigroup b).toStronglyContinuousSemigroup.realOperator (t : ℝ) B₀) +
      ∫ τ in (0 : ℝ)..(t : ℝ),
        (mqsExtrapolatedSemigroup b).toStronglyContinuousSemigroup.realOperator ((t : ℝ) - τ)
          (coupledForcing b inp (add_pos ht₀ hδ) (concatMagCont ht₀ hδ sol₁ sol₂)
            (concatAngMom ht₀ hδ sol₁ sol₂) τ) := by
  have hT := add_pos ht₀ hδ
  let S := (mqsExtrapolatedSemigroup b).toStronglyContinuousSemigroup
  let Tsg := (mqsSemigroup b).toStronglyContinuousSemigroup
  let F := coupledForcing b inp hT
    (concatMagCont ht₀ hδ sol₁ sol₂) (concatAngMom ht₀ hδ sol₁ sol₂)
  let F₁ := coupledForcing b inp ht₀ sol₁.magCont sol₁.angMom
  let F₂ := coupledForcing b (inp.shift t₀ ht₀.le) hδ sol₂.magCont sol₂.angMom
  let s : ℝ := t.1 - t₀; have hs0 : 0 ≤ s := sub_nonneg.mpr ht.le
  have hsδ : s ≤ δ := by linarith [t.2.2]
  have hF_mem : MemLp F 2 (volume.restrict (Ioo 0 (t₀ + δ))) := memLp_coupled_forcing b inp hT
    (concatMagCont ht₀ hδ sol₁ sol₂) (concatAngMom ht₀ hδ sol₁ sol₂)
  have hcomm := (S.realOperator s).intervalIntegral_comp_comm <|
    intervalIntegrable_extrapolated_realOperator b
      (memLp_coupled_forcing b inp ht₀ sol₁.magCont sol₁.angMom) le_rfl ht₀.le le_rfl (t := t₀)
  have hsg : Tsg.realOperator s (Tsg.realOperator t₀ B₀) = Tsg.realOperator t.1 B₀ := by
    rw [← Tsg.realOperator_add_apply s t₀ hs0 ht₀.le B₀, show s + t₀ = t.1 by ring]
  have hterm1 : FiniteDissipationSpace.gelfandEmbedL b
        (Tsg.realOperator s (sol₁.magCont ⟨t₀, right_mem_Icc.mpr ht₀.le⟩)) =
      FiniteDissipationSpace.gelfandEmbedL b (Tsg.realOperator t.1 B₀) +
        ∫ τ in (0 : ℝ)..t₀, S.realOperator (t.1 - τ) (F τ) := by
    rw [mqs_gelfand_comm, sol₁.voc_mag ⟨t₀, right_mem_Icc.mpr ht₀.le⟩, map_add,
      ← mqs_gelfand_comm, hsg]
    refine congrArg (_ + ·) <| hcomm.symm.trans <| intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht₀.le] at hτ
    exact (S.realOperator_add_apply s (t₀ - τ) hs0 (sub_nonneg.mpr hτ.2) (F₁ τ)).symm.trans <| by
      rw [show s + (t₀ - τ) = t.1 - τ by ring]
      exact congrArg (S.realOperator (t.1 - τ)) (concat_forcing_eq_left ht₀ hδ sol₁ sol₂ hτ).symm
  have hterm2 : ∫ r in (0 : ℝ)..s, S.realOperator (s - r) (F₂ r) =
      ∫ τ in t₀..t.1, S.realOperator (t.1 - τ) (F τ) :=
    (integral_sub_right_zero (fun r ↦ S.realOperator (s - r) (F₂ r)) t₀ t.1).trans <|
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le ht.le] at hτ; rw [show s - (τ - t₀) = t.1 - τ by ring]
        exact congrArg (S.realOperator (t.1 - τ))
          (concat_forcing_eq_right ht₀ hδ sol₁ sol₂ ⟨hτ.1, hτ.2.trans t.2.2⟩).symm
  change FiniteDissipationSpace.gelfandEmbedL b
      (glueContinuousMap ht₀ hδ sol₁.magCont sol₂.magCont sol₂.mag_init.symm t) = _
  rw [glueContinuousMap_of_ge ht₀ hδ sol₁.magCont sol₂.magCont sol₂.mag_init.symm t ht.le]
  exact (sol₂.voc_mag ⟨s, hs0, hsδ⟩).trans <| by
    change FiniteDissipationSpace.gelfandEmbedL b
          (Tsg.realOperator s (sol₁.magCont ⟨t₀, right_mem_Icc.mpr ht₀.le⟩)) +
        ∫ r in (0 : ℝ)..s, S.realOperator (s - r) (F₂ r) = _
    have hIa := intervalIntegrable_extrapolated_realOperator b hF_mem le_rfl ht₀.le
      (by linarith) (t := t.1)
    have hIb :=
      intervalIntegrable_extrapolated_realOperator b hF_mem ht₀.le ht.le t.2.2 (t := t.1)
    rw [hterm1, hterm2, add_assoc, intervalIntegral.integral_add_adjacent_intervals hIa hIb]

private lemma concat_voc_mag (t : Icc 0 (t₀ + δ)) :
    FiniteDissipationSpace.gelfandEmbedL b (concatMagCont ht₀ hδ sol₁ sol₂ t) =
      FiniteDissipationSpace.gelfandEmbedL b
        ((mqsSemigroup b).toStronglyContinuousSemigroup.realOperator (t : ℝ) B₀) +
      ∫ τ in (0 : ℝ)..(t : ℝ),
        (mqsExtrapolatedSemigroup b).toStronglyContinuousSemigroup.realOperator ((t : ℝ) - τ)
          (coupledForcing b inp (add_pos ht₀ hδ) (concatMagCont ht₀ hδ sol₁ sol₂)
            (concatAngMom ht₀ hδ sol₁ sol₂) τ) := by
  rcases le_or_gt t.1 t₀ with ht | ht
  · change FiniteDissipationSpace.gelfandEmbedL b
        (glueContinuousMap ht₀ hδ sol₁.magCont sol₂.magCont sol₂.mag_init.symm t) = _
    rw [glueContinuousMap_of_le ht₀ hδ sol₁.magCont sol₂.magCont sol₂.mag_init.symm t ht,
      sol₁.voc_mag ⟨t.1, t.2.1, ht⟩]; congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le t.2.1] at hτ
    exact congrArg _ (concat_forcing_eq_left ht₀ hδ sol₁ sol₂ ⟨hτ.1, hτ.2.trans ht⟩).symm
  · exact concat_voc_mag_gt ht₀ hδ sol₁ sol₂ t ht

private lemma concat_voc_angMom (t : Icc 0 (t₀ + δ)) :
    concatAngMom ht₀ hδ sol₁ sol₂ t =
      L₀ + (∫ τ in (0 : ℝ)..(t : ℝ), torqueIntegrand b (add_pos ht₀ hδ)
          (concatMagCont ht₀ hδ sol₁ sol₂) (concatMagVal ht₀ hδ sol₁ sol₂) τ) +
      ∫ τ in (0 : ℝ)..(t : ℝ), inp.externalTorque τ := by
  have hT := add_pos ht₀ hδ
  let qT := torqueIntegrand b hT (concatMagCont ht₀ hδ sol₁ sol₂) (concatMagVal ht₀ hδ sol₁ sol₂)
  have hTq_le {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ t₀) :
      ∫ τ in (0 : ℝ)..u, torqueIntegrand b ht₀ sol₁.magCont sol₁.magVal τ =
        ∫ τ in (0 : ℝ)..u, qT τ := by
    rw [intervalIntegral.integral_of_le hu0, intervalIntegral.integral_of_le hu0,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hu) le_rfl)
        (concatMagVal_ae_left ht₀ hδ sol₁ sol₂), ae_restrict_mem measurableSet_Ioo] with τ hv hτ
    exact congrArg₂ (fun x y ↦ torqueMap b x (diskCurrentObsL b y))
      (glueContinuousMap_projIcc_le ht₀ hδ sol₁.magCont sol₂.magCont sol₂.mag_init.symm
        ⟨hτ.1.le, hτ.2.le.trans hu⟩).symm hv.symm
  rcases le_or_gt t.1 t₀ with ht | ht
  · change glueContinuousMap ht₀ hδ sol₁.angMom sol₂.angMom sol₂.angMom_init.symm t = _
    rw [glueContinuousMap_of_le ht₀ hδ sol₁.angMom sol₂.angMom sol₂.angMom_init.symm t ht,
      sol₁.voc_angMom ⟨t.1, t.2.1, ht⟩, hTq_le t.2.1 ht]
  · let s : ℝ := t.1 - t₀; have hs0 : 0 ≤ s := sub_nonneg.mpr ht.le
    have hsδ : s ≤ δ := by linarith [t.2.2]
    have hTq2 : ∫ r in (0 : ℝ)..s, torqueIntegrand b hδ sol₂.magCont sol₂.magVal r =
        ∫ τ in t₀..t.1, qT τ := by
      rw [integral_sub_right_zero (torqueIntegrand b hδ sol₂.magCont sol₂.magVal) t₀ t.1,
        intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right t.2.2) le_rfl)
          (concatMagVal_ae_right ht₀ hδ sol₁ sol₂),
        ae_restrict_mem measurableSet_Ioo] with τ hv hτ
      exact congrArg₂ (fun x y ↦ torqueMap b x (diskCurrentObsL b y))
        (glueContinuousMap_projIcc_ge ht₀ hδ sol₁.magCont sol₂.magCont sol₂.mag_init.symm
          ⟨hτ.1.le, hτ.2.le.trans t.2.2⟩).symm hv.symm
    have hExt2 : ∫ r in (0 : ℝ)..s, (inp.shift t₀ ht₀.le).externalTorque r =
        ∫ τ in t₀..t.1, inp.externalTorque τ := by
      simpa only [BrakeInputs.shift_externalTorque, add_sub_cancel] using
        integral_sub_right_zero (fun r ↦ inp.externalTorque (t₀ + r)) t₀ t.1
    have hT_int := integrableOn_torque_comp b hT (concatMagVal ht₀ hδ sol₁ sol₂)
      (concatMagCont ht₀ hδ sol₁ sol₂)
    have hM_int := inp.externalTorque_locL1 (t₀ + δ) hT
    have hTq_add := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_Ioo_mono hT_int le_rfl ht₀.le (by linarith))
      (intervalIntegrable_Ioo_mono hT_int ht₀.le ht.le t.2.2)
    have hExt_add := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_Ioo_mono hM_int le_rfl ht₀.le (by linarith))
      (intervalIntegrable_Ioo_mono hM_int ht₀.le ht.le t.2.2)
    have h1 := sol₁.voc_angMom ⟨t₀, right_mem_Icc.mpr ht₀.le⟩
    rw [hTq_le ht₀.le le_rfl] at h1
    have h2 : sol₂.angMom ⟨s, hs0, hsδ⟩ = sol₁.angMom ⟨t₀, right_mem_Icc.mpr ht₀.le⟩ +
        (∫ τ in t₀..t.1, qT τ) + ∫ τ in t₀..t.1, inp.externalTorque τ := by
      simpa only [hTq2, hExt2] using sol₂.voc_angMom ⟨s, hs0, hsδ⟩
    have hL := glueContinuousMap_of_ge ht₀ hδ sol₁.angMom sol₂.angMom sol₂.angMom_init.symm t ht.le
    change glueContinuousMap ht₀ hδ sol₁.angMom sol₂.angMom sol₂.angMom_init.symm t =
      L₀ + (∫ τ in (0 : ℝ)..t.1, qT τ) + ∫ τ in (0 : ℝ)..t.1, inp.externalTorque τ
    linarith

/-- Concatenating a `CoupledVoCSolution` on $[0, t_0]$ with a restarted `CoupledVoCSolution` on
$[0, \delta]$ for `inp.shift t₀` yields a `CoupledVoCSolution` on $[0, t_0 + \delta]$. -/
def CoupledVoCSolution.concat : CoupledVoCSolution b inp (add_pos ht₀ hδ) B₀ L₀ where
  magVal := concatMagVal ht₀ hδ sol₁ sol₂
  magCont := concatMagCont ht₀ hδ sol₁ sol₂
  mag_compat := by
    refine ae_of_measure_eq_add (restrict_Ioo_add_eq ht₀ hδ) ?_ ?_
    · filter_upwards [concatMagVal_ae_left ht₀ hδ sol₁ sol₂, sol₁.mag_compat,
        ae_restrict_mem measurableSet_Ioo] with τ h1 h2 hτ
      rw [h1, h2, ← glueContinuousMap_projIcc_le ht₀ hδ sol₁.magCont sol₂.magCont
        sol₂.mag_init.symm ⟨hτ.1.le, hτ.2.le⟩]; rfl
    · filter_upwards [concatMagVal_ae_right ht₀ hδ sol₁ sol₂,
        (measurePreserving_sub_Ioo t₀ δ).quasiMeasurePreserving.ae sol₂.mag_compat,
        ae_restrict_mem measurableSet_Ioo] with τ h1 h2 hτ
      have h2' : FiniteDissipationSpace.fieldL b (sol₂.magVal (τ - t₀)) =
          sol₂.magCont (Set.projIcc 0 δ hδ.le (τ - t₀)) := h2
      rw [h1, h2', ← glueContinuousMap_projIcc_ge ht₀ hδ sol₁.magCont sol₂.magCont
        sol₂.mag_init.symm ⟨hτ.1.le, hτ.2.le⟩]; rfl
  angMom := concatAngMom ht₀ hδ sol₁ sol₂
  voc_mag := concat_voc_mag ht₀ hδ sol₁ sol₂
  voc_angMom := concat_voc_angMom ht₀ hδ sol₁ sol₂

/-- Evaluation of `(CoupledVoCSolution.concat ...).magCont` on $[0, t_0]$. -/
theorem CoupledVoCSolution.concat_magCont_le (t : Icc 0 (t₀ + δ)) (ht : t.1 ≤ t₀) :
    (sol₁.concat ht₀ hδ sol₂).magCont t = sol₁.magCont ⟨t.1, t.2.1, ht⟩ :=
  glueContinuousMap_of_le ht₀ hδ sol₁.magCont sol₂.magCont sol₂.mag_init.symm t ht

/-- Evaluation of `(CoupledVoCSolution.concat ...).magCont` on $[t_0, t_0 + \delta]$. -/
theorem CoupledVoCSolution.concat_magCont_ge (t : Icc 0 (t₀ + δ)) (ht : t₀ ≤ t.1) :
    (sol₁.concat ht₀ hδ sol₂).magCont t =
      sol₂.magCont ⟨t.1 - t₀, sub_nonneg.mpr ht, by linarith [t.2.2]⟩ :=
  glueContinuousMap_of_ge ht₀ hδ sol₁.magCont sol₂.magCont sol₂.mag_init.symm t ht

/-- Evaluation of `(CoupledVoCSolution.concat ...).angMom` on $[0, t_0]$. -/
theorem CoupledVoCSolution.concat_angMom_le (t : Icc 0 (t₀ + δ)) (ht : t.1 ≤ t₀) :
    (sol₁.concat ht₀ hδ sol₂).angMom t = sol₁.angMom ⟨t.1, t.2.1, ht⟩ :=
  glueContinuousMap_of_le ht₀ hδ sol₁.angMom sol₂.angMom sol₂.angMom_init.symm t ht

/-- Evaluation of `(CoupledVoCSolution.concat ...).angMom` on $[t_0, t_0 + \delta]$. -/
theorem CoupledVoCSolution.concat_angMom_ge (t : Icc 0 (t₀ + δ)) (ht : t₀ ≤ t.1) :
    (sol₁.concat ht₀ hδ sol₂).angMom t =
      sol₂.angMom ⟨t.1 - t₀, sub_nonneg.mpr ht, by linarith [t.2.2]⟩ :=
  glueContinuousMap_of_ge ht₀ hδ sol₁.angMom sol₂.angMom sol₂.angMom_init.symm t ht
end ConcatHelpers

end Papers.arxiv_2608_05606
end
