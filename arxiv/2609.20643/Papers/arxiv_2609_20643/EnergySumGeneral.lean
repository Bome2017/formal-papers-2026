module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Vergara, "Normal-Direction Energy
   and Fourier Restriction for Convex Planar Curves", arXiv:2609.20643,
   https://arxiv.org/abs/2609.20643. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20643/README.md.
-/

public import Papers.arxiv_2609_20643.SumsetBiorthogonality

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.NonnegTestFunction

/-!
# General Energy–Sum Equivalence, Local $L^2$, and Ball $L^4$ Estimate

This module formalizes Section 3.2 (`30_direct_general_RGM-EN.tex:200-309`) of `arXiv:2609.20643`:

- `AdmissibleTerminalPartition.cutoff_asymp_of_doubling`: pointwise comparability of the global
  terminal scale and cutoff with cap lengths and angular widths on any admissible terminal
  partition under local doubling.
- `ConvexPlanarCurve.energy_sum_general` (Proposition `prop:energy-sum-general`).
- `exists_ballSchwartzCutoff` and `ConvexPlanarCurve.RotatedGraphChart.local_L2_general`
  (Lemma `lem:local-L2-general`).
- `ConvexPlanarCurve.direct_general_ball` (Theorem `thm:direct-general-ball`, both on a single
  working chart and globally across a compact convex $C^2$ curve $\Gamma$).

All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped Real ENNReal NNReal Topology InnerProductSpace FourierTransform Pointwise Convolution
open MeasureTheory Set Filter

namespace Papers.arxiv_2609_20643

/-! ### 1. Parameter-Space Pullbacks for `surfaceMeasure` and `generalEnergy` -/

private lemma lintegral_finset_sum_gl4 {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {f : ι → α → ℝ≥0∞} {μ : Measure α} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, AEMeasurable (f i) μ :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left' hfa, ih hfs]

private lemma lintegral_finset_sum_measure_gl4 {ι : Type*} (s : Finset ι)
    (ν : ι → Measure ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x, g x ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫⁻ x, g x ∂(ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, lintegral_add_measure, ih, Finset.sum_insert ha]

private lemma ennreal_mul_le_sq_add_sq_gl4 (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · calc a * b ≤ b * b := by gcongr
      _ = b ^ 2 := (sq b).symm
      _ ≤ a ^ 2 + b ^ 2 := le_add_self
  · calc a * b ≤ a * a := by gcongr
      _ = a ^ 2 := (sq a).symm
      _ ≤ a ^ 2 + b ^ 2 := le_self_add

private lemma lintegral_ofReal_norm_sq_eq_eLpNorm_sq_gl4
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℂ}
    (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ = (eLpNorm g 2 μ) ^ (2 : ℝ) := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hg
  rw [show ((2 : ℝ≥0) : ℝ≥0∞) = 2 by rfl, show ((2 : ℝ≥0) : ℝ) = 2 by rfl] at h
  rw [h]
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

private lemma continuous_normalVec_gl : Continuous normalVec := by
  rw [Metric.continuous_iff]
  intro θ ε hε
  refine ⟨ε, hε, fun φ hφ ↦ ?_⟩
  rw [dist_eq_norm, norm_normalVec_sub]
  have h1 : 2 * |Real.sin ((φ - θ) / 2)| ≤ 2 * |(φ - θ) / 2| :=
    mul_le_mul_of_nonneg_left Real.abs_sin_le_abs two_pos.le
  rw [abs_div, show |(2 : ℝ)| = 2 by norm_num] at h1
  rw [Real.dist_eq] at hφ
  linarith

namespace ConvexPlanarCurve

variable (Γ : ConvexPlanarCurve)

/-- Continuity of `Γ.normal` on `Γ.paramDomain`. -/
lemma continuousOn_normal : ContinuousOn Γ.normal Γ.paramDomain := by
  have heq : Γ.normal = normalVec ∘ Γ.angle := funext Γ.normal_def
  rw [heq]
  exact continuous_normalVec_gl.comp_continuousOn Γ.continuousOn_angle

/-- For every `R : ℝ`, `t ↦ Γ.terminalScale R (Γ.pos t)` (extended by `1` outside `[0, L]`) is
Borel measurable on `ℝ`. -/
lemma measurable_terminalScale_comp_pos (R : ℝ) :
    Measurable (fun t : ℝ ↦
      if t ∈ Set.Icc 0 Γ.length then Γ.terminalScale R (Γ.pos t) else 1) := by
  set fn : ℝ → ℝ := fun t ↦
    if t ∈ Set.Icc 0 Γ.length then Γ.terminalScale R (Γ.pos t) else 1
  set c_R : ℝ := (max R Γ.terminalThreshold)⁻¹
  refine measurable_of_Ici fun s ↦ ?_
  have hsplit : fn ⁻¹' Set.Ici s =
      ({t ∈ Set.Icc 0 Γ.length | s ≤ Γ.terminalScale R (Γ.pos t)}) ∪
        (if s ≤ 1 then (Set.Icc 0 Γ.length)ᶜ else ∅) := by
    ext t
    by_cases ht : t ∈ Set.Icc 0 Γ.length
    · simp only [fn, mem_preimage, mem_Ici, mem_union, mem_ofPred_eq, ht, ↓reduceIte, true_and]
      split_ifs
      · simp [ht]
      · simp
    · simp only [fn, mem_preimage, mem_Ici, mem_union, mem_ofPred_eq, ht, ↓reduceIte, false_and,
        false_or]
      split_ifs with hs
      · simp [hs, ht]
      · simp [hs]
  rw [hsplit]
  refine MeasurableSet.union ?_ (by
    split_ifs
    · exact measurableSet_Icc.compl
    · exact MeasurableSet.empty)
  rcases le_or_gt s 0 with hs0 | hs_pos
  · have heq : {t ∈ Set.Icc 0 Γ.length | s ≤ Γ.terminalScale R (Γ.pos t)} =
        Set.Icc 0 Γ.length := by
      ext t
      simp only [mem_ofPred_eq, and_iff_left_iff_imp]
      intro ht
      exact hs0.trans (Γ.terminalScale_pos R (by rw [carrier_def]; exact ⟨t, ht, rfl⟩)).le
    rw [heq]; exact measurableSet_Icc
  · rcases lt_or_ge Γ.structuralRadius s with hs_gt | hs_le
    · have heq : {t ∈ Set.Icc 0 Γ.length | s ≤ Γ.terminalScale R (Γ.pos t)} = ∅ := by
        ext t
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
        intro ht
        exact (Γ.terminalScale_le_structuralRadius R
          (by rw [carrier_def]; exact ⟨t, ht, rfl⟩)).trans_lt hs_gt
      rw [heq]; exact MeasurableSet.empty
    · let g : ℝ → ℝ := fun t ↦ s * (if Γ.isClosed then Γ.angle (t + s) - Γ.angle (t - s)
        else Γ.angle (min Γ.length (max 0 (t + s))) - Γ.angle (min Γ.length (max 0 (t - s))))
      have hg_cont : Continuous g := by
        dsimp [g]
        refine continuous_const.mul ?_
        by_cases hc : Γ.isClosed = true
        · simp only [hc, ↓reduceIte]
          have hdom : Γ.paramDomain = Set.univ := by simp [paramDomain_def, hc]
          have hang : Continuous Γ.angle :=
            continuousOn_univ.mp (hdom ▸ Γ.continuousOn_angle)
          exact (hang.comp (continuous_id.add continuous_const)).sub
            (hang.comp (continuous_id.sub continuous_const))
        · have hcf : Γ.isClosed = false := Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
          have hdom : Set.Icc 0 Γ.length ⊆ Γ.paramDomain := Γ.Icc_subset_paramDomain
          have hclamp : ∀ δ : ℝ, Continuous (fun t ↦ Γ.angle (min Γ.length (max 0 (t + δ)))) := by
            intro δ
            refine (Γ.continuousOn_angle.mono hdom).comp_continuous
              (continuous_const.min (continuous_const.max (continuous_id.add continuous_const)))
              fun t ↦ ⟨le_min Γ.length_pos.le (le_max_left _ _), min_le_left _ _⟩
          exact (hclamp s).sub (hclamp (-s))
      have heq_set : {t ∈ Set.Icc 0 Γ.length | s ≤ Γ.terminalScale R (Γ.pos t)} =
          Set.Icc 0 Γ.length ∩ {t : ℝ | g t ≤ c_R} := by
        ext t
        simp only [mem_ofPred_eq, mem_inter_iff]
        refine and_congr_right fun ht ↦ ?_
        have hξ : Γ.pos t ∈ Γ.carrier := by rw [carrier_def]; exact ⟨t, ht, rfl⟩
        have hg_eq : g t = Γ.terminalProd (Γ.pos t) s := by
          rw [terminalProd_def,
            Γ.turningMeasure_intrinsicBall_toReal_eq ht hs_pos.le (by linarith)]
          dsimp [g]
          split_ifs with hc
          · rfl
          · have h1 : max 0 (t + s) = t + s := max_eq_right (by linarith [ht.1])
            have h2 : min Γ.length (max 0 (t - s)) = max 0 (t - s) :=
              min_eq_right (max_le Γ.length_pos.le (by linarith [ht.2]))
            rw [h1, h2]
        rw [hg_eq]
        have hprod_eq : Γ.terminalProd (Γ.pos t) (Γ.terminalScale R (Γ.pos t)) = c_R := by
          dsimp only [c_R]
          rcases le_total Γ.terminalThreshold R with hge | hle
          · rw [max_eq_left hge, Γ.terminalProd_terminalScale_eq hge hξ]
          · rw [max_eq_right hle, Γ.terminalScale_eq_of_le_threshold hle,
              Γ.terminalProd_terminalScale_eq le_rfl hξ]
        have hstrict : StrictMonoOn (Γ.terminalProd (Γ.pos t))
            (Set.Icc 0 Γ.structuralRadius) :=
          (Γ.strictMonoOn_terminalProd hξ).mono
            (Set.Icc_subset_Icc_right (by linarith [Γ.structuralRadius_pos]))
        have hs_mem : s ∈ Set.Icc 0 Γ.structuralRadius := ⟨hs_pos.le, hs_le⟩
        have hr_mem : Γ.terminalScale R (Γ.pos t) ∈ Set.Icc 0 Γ.structuralRadius :=
          ⟨(Γ.terminalScale_pos R hξ).le, Γ.terminalScale_le_structuralRadius R hξ⟩
        rw [← hprod_eq]
        exact ⟨fun hle ↦ hstrict.monotoneOn hs_mem hr_mem hle, fun hle ↦ by
          by_contra hlt; rw [not_le] at hlt
          exact not_lt_of_ge hle (hstrict hr_mem hs_mem hlt)⟩
      rw [heq_set]
      exact measurableSet_Icc.inter (isClosed_le hg_cont continuous_const).measurableSet

/-- Any function `h : ℝ² → β` whose composition with `Γ.pos` is a.e.-measurable on `[0, L]` is
a.e.-measurable with respect to `Γ.surfaceMeasure`. -/
lemma aemeasurable_surfaceMeasure_of_comp_pos {β : Type*} [MeasurableSpace β] [Inhabited β]
    {h : EuclideanSpace ℝ (Fin 2) → β}
    (h_ae : AEMeasurable (fun t ↦ h (Γ.pos t)) Γ.arcLengthMeasure) :
    AEMeasurable h Γ.surfaceMeasure := by
  classical
  let U : Set ℝ := Set.Ioo 0 Γ.length
  have hU_sub_Icc : U ⊆ Set.Icc 0 Γ.length := Set.Ioo_subset_Icc_self
  have hU_sub_fund : U ⊆ Γ.fundDomain := fun t ht ↦ by
    rw [fundDomain_def]; split_ifs
    · exact ⟨ht.1.le, ht.2⟩
    · exact ⟨ht.1.le, ht.2.le⟩
  have hpos_cont_U : ContinuousOn Γ.pos U :=
    Γ.continuousOn_pos.mono (hU_sub_Icc.trans Γ.Icc_subset_paramDomain)
  have hpos_inj_U : Set.InjOn Γ.pos U := Γ.injOn_pos_fundDomain.mono hU_sub_fund
  have himg_U_meas : MeasurableSet (Γ.pos '' U) :=
    measurableSet_Ioo.image_of_continuousOn_injOn hpos_cont_U hpos_inj_U
  let hm : ℝ → β := h_ae.mk (fun t ↦ h (Γ.pos t))
  have hhm_meas : Measurable hm := h_ae.measurable_mk
  have hhm_ae : (fun t ↦ h (Γ.pos t)) =ᵐ[Γ.arcLengthMeasure] hm := h_ae.ae_eq_mk
  let h_tilde : EuclideanSpace ℝ (Fin 2) → β :=
    fun ξ ↦ if ξ ∈ Γ.pos '' U then hm (Γ.paramOf ξ) else default
  have htilde_meas : Measurable h_tilde := by
    intro W hW
    have hpre : h_tilde ⁻¹' W =
        Γ.pos '' (U ∩ hm ⁻¹' W) ∪
          (if (default : β) ∈ W then (Γ.pos '' U)ᶜ else ∅) := by
      ext ξ
      simp only [mem_preimage, mem_union, mem_image, mem_inter_iff]
      by_cases hξ : ξ ∈ Γ.pos '' U
      · have h_eval : h_tilde ξ = hm (Γ.paramOf ξ) := by
          dsimp only [h_tilde]; split_ifs; rfl
        rw [h_eval]
        have hnot : ξ ∉ (if (default : β) ∈ W then (Γ.pos '' U)ᶜ else ∅) := by
          split_ifs
          · simp [hξ]
          · simp
        rw [or_iff_left hnot]
        rcases hξ with ⟨t, htU, rfl⟩
        rw [Γ.paramOf_pos (hU_sub_fund htU)]
        exact ⟨fun hw ↦ ⟨t, ⟨htU, hw⟩, rfl⟩, fun ⟨s, ⟨hsU, hw⟩, hst⟩ ↦ by
          rwa [← hpos_inj_U hsU htU hst]⟩
      · have h_eval : h_tilde ξ = default := by
          dsimp only [h_tilde]; split_ifs; rfl
        rw [h_eval]
        have hnot : ¬∃ t, (t ∈ U ∧ hm t ∈ W) ∧ Γ.pos t = ξ := by
          rintro ⟨t, ⟨htU, _⟩, rfl⟩; exact hξ ⟨t, htU, rfl⟩
        rw [or_iff_right hnot]
        split_ifs with hd
        · simp [hd, hξ]
        · simp [hd]
    rw [hpre]
    refine ((measurableSet_Ioo.inter (hhm_meas hW)).image_of_continuousOn_injOn
      (hpos_cont_U.mono Set.inter_subset_left) (hpos_inj_U.mono Set.inter_subset_left)).union ?_
    split_ifs
    · exact himg_U_meas.compl
    · exact MeasurableSet.empty
  obtain ⟨M, hM_sub, hM_meas, hM_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hhm_ae)
  let Z : Set (EuclideanSpace ℝ (Fin 2)) := (Γ.pos '' U)ᶜ ∪ Γ.pos '' (U ∩ M)
  have hZ_meas : MeasurableSet Z :=
    himg_U_meas.compl.union ((measurableSet_Ioo.inter hM_meas).image_of_continuousOn_injOn
      (hpos_cont_U.mono Set.inter_subset_left) (hpos_inj_U.mono Set.inter_subset_left))
  have hZ_zero : Γ.surfaceMeasure Z = 0 := by
    rw [surfaceMeasure_def, Measure.map_apply_of_aemeasurable Γ.aemeasurable_pos hZ_meas]
    have hU_ae : ∀ᵐ t ∂Γ.arcLengthMeasure, t ∈ U := by
      rw [arcLengthMeasure_def, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      exact ae_restrict_mem measurableSet_Ioo
    have hsub_ae : Γ.pos ⁻¹' Z ≤ᵐ[Γ.arcLengthMeasure] M := by
      filter_upwards [hU_ae] with t htU htZ
      rcases htZ with hnot | ⟨s, ⟨hsU, hsM⟩, hst⟩
      · exact (hnot ⟨t, htU, rfl⟩).elim
      · rwa [← hpos_inj_U hsU htU hst]
    exact measure_mono_null_ae hsub_ae hM_zero
  have hae_eq : h =ᵐ[Γ.surfaceMeasure] h_tilde := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun ξ hne ↦ ?_) hZ_zero
    by_cases hξ : ξ ∈ Γ.pos '' U
    · right
      rcases hξ with ⟨t, htU, rfl⟩
      refine ⟨t, ⟨htU, hM_sub ?_⟩, rfl⟩
      intro heq
      apply hne
      change h (Γ.pos t) ≠ h_tilde (Γ.pos t) at hne
      dsimp [h_tilde]
      split_ifs with h
      · rw [Γ.paramOf_pos (hU_sub_fund htU)]
        exact heq
      · exact (h ⟨t, htU, rfl⟩).elim
    · exact Or.inl hξ
  exact htilde_meas.aemeasurable.congr hae_eq.symm

/-- Exact parameter-space pullback for Lebesgue `lintegral` with respect to `Γ.surfaceMeasure`. -/
lemma lintegral_surfaceMeasure_eq {h : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞}
    (h_ae : AEMeasurable (fun t ↦ h (Γ.pos t)) Γ.arcLengthMeasure) :
    ∫⁻ ξ, h ξ ∂Γ.surfaceMeasure = ∫⁻ t in Set.Icc 0 Γ.length, h (Γ.pos t) := by
  have hsurf : AEMeasurable h (Measure.map Γ.pos Γ.arcLengthMeasure) := by
    rw [← surfaceMeasure_def]
    exact Γ.aemeasurable_surfaceMeasure_of_comp_pos h_ae
  rw [surfaceMeasure_def, lintegral_map' hsurf Γ.aemeasurable_pos, arcLengthMeasure_def]

/-- Exact parameter-space double integral formula for `Γ.generalEnergy R f` when `f` is
`Γ.surfaceMeasure`-a.e. strongly measurable. -/
lemma generalEnergy_eq_param_lintegral {R : ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : AEStronglyMeasurable f Γ.surfaceMeasure) :
    Γ.generalEnergy R f =
      ∫⁻ t in Set.Icc 0 Γ.length, ∫⁻ s in Set.Icc 0 Γ.length,
        ENNReal.ofReal (‖f (Γ.pos t)‖ ^ 2 * ‖f (Γ.pos s)‖ ^ 2 /
          (‖Γ.normal t - Γ.normal s‖ +
            max (Γ.terminalCutoff R (Γ.pos t)) (Γ.terminalCutoff R (Γ.pos s)))) := by
  have hf_comp : AEStronglyMeasurable (fun t ↦ f (Γ.pos t)) Γ.arcLengthMeasure := by
    have hf' : AEStronglyMeasurable f (Measure.map Γ.pos Γ.arcLengthMeasure) := by
      rwa [← surfaceMeasure_def]
    exact hf'.comp_aemeasurable Γ.aemeasurable_pos
  let fm : ℝ → ℂ := hf_comp.mk (fun t ↦ f (Γ.pos t))
  have hfm_meas : Measurable fm := hf_comp.stronglyMeasurable_mk.measurable
  have hfm_ae : (fun t ↦ f (Γ.pos t)) =ᵐ[Γ.arcLengthMeasure] fm := hf_comp.ae_eq_mk
  let cm : ℝ → ℝ := fun t ↦
    R⁻¹ / (if t ∈ Set.Icc 0 Γ.length then Γ.terminalScale R (Γ.pos t) else 1)
  have hcm_meas : Measurable cm := measurable_const.div (Γ.measurable_terminalScale_comp_pos R)
  let nm : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Γ.normal (min Γ.length (max 0 t))
  have hnm_cont : Continuous nm :=
    (Γ.continuousOn_normal.mono Γ.Icc_subset_paramDomain).comp_continuous
      (continuous_const.min (continuous_const.max continuous_id))
      fun _ ↦ ⟨le_min Γ.length_pos.le (le_max_left _ _), min_le_left _ _⟩
  have hnm_eq : ∀ t ∈ Set.Icc 0 Γ.length, nm t = Γ.normal t := fun t ht ↦ by
    simp [nm, max_eq_right ht.1, min_eq_right ht.2]
  have hcm_eq : ∀ t ∈ Set.Icc 0 Γ.length, cm t = Γ.terminalCutoff R (Γ.pos t) := fun t ht ↦ by
    dsimp only [cm]; rw [terminalCutoff_def]; split_ifs; rfl
  let Km : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (‖fm p.1‖ ^ 2 * ‖fm p.2‖ ^ 2 /
      (‖nm p.1 - nm p.2‖ + max (cm p.1) (cm p.2)))
  have hKm_meas : Measurable Km := by
    refine Measurable.ennreal_ofReal (Measurable.div ?_ ?_)
    · exact ((hfm_meas.comp measurable_fst).norm.pow_const 2).mul
        ((hfm_meas.comp measurable_snd).norm.pow_const 2)
    · exact ((hnm_cont.measurable.comp measurable_fst).sub
        (hnm_cont.measurable.comp measurable_snd)).norm.add
        ((hcm_meas.comp measurable_fst).max (hcm_meas.comp measurable_snd))
  have hinner : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      ∫⁻ η, ENNReal.ofReal (‖f ξ‖ ^ 2 * ‖f η‖ ^ 2 /
          (‖Γ.gaussMap ξ - Γ.gaussMap η‖ +
            max (Γ.terminalCutoff R ξ) (Γ.terminalCutoff R η))) ∂Γ.surfaceMeasure =
        ∫⁻ s in Set.Icc 0 Γ.length,
          ENNReal.ofReal (‖f ξ‖ ^ 2 * ‖f (Γ.pos s)‖ ^ 2 /
            (‖Γ.gaussMap ξ - Γ.normal s‖ +
              max (Γ.terminalCutoff R ξ) (Γ.terminalCutoff R (Γ.pos s)))) := by
    intro ξ
    have hae_s : (fun s ↦ ENNReal.ofReal (‖f ξ‖ ^ 2 * ‖f (Γ.pos s)‖ ^ 2 /
          (‖Γ.gaussMap ξ - Γ.gaussMap (Γ.pos s)‖ +
            max (Γ.terminalCutoff R ξ) (Γ.terminalCutoff R (Γ.pos s))))) =ᵐ[Γ.arcLengthMeasure]
        fun s ↦ ENNReal.ofReal (‖f ξ‖ ^ 2 * ‖fm s‖ ^ 2 /
          (‖Γ.gaussMap ξ - nm s‖ + max (Γ.terminalCutoff R ξ) (cm s))) := by
      filter_upwards [hfm_ae,
        (by rw [arcLengthMeasure_def]; exact ae_restrict_mem measurableSet_Icc)] with s hfs hs
      rw [hfs, Γ.gaussMap_pos hs, hnm_eq s hs, hcm_eq s hs]
    have hm_s : Measurable (fun s ↦ ENNReal.ofReal (‖f ξ‖ ^ 2 * ‖fm s‖ ^ 2 /
        (‖Γ.gaussMap ξ - nm s‖ + max (Γ.terminalCutoff R ξ) (cm s)))) :=
      Measurable.ennreal_ofReal ((measurable_const.mul (hfm_meas.norm.pow_const 2)).div
        ((measurable_const.sub hnm_cont.measurable).norm.add (measurable_const.max hcm_meas)))
    rw [Γ.lintegral_surfaceMeasure_eq (hm_s.aemeasurable.congr hae_s.symm)]
    refine setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    rw [Γ.gaussMap_pos hs]
  rw [generalEnergy_def]
  simp_rw [hinner]
  have hae_outer : (fun t ↦ ∫⁻ s in Set.Icc 0 Γ.length,
        ENNReal.ofReal (‖f (Γ.pos t)‖ ^ 2 * ‖f (Γ.pos s)‖ ^ 2 /
          (‖Γ.gaussMap (Γ.pos t) - Γ.normal s‖ +
            max (Γ.terminalCutoff R (Γ.pos t)) (Γ.terminalCutoff R (Γ.pos s))))) =ᵐ[
        Γ.arcLengthMeasure]
      fun t ↦ ∫⁻ s in Set.Icc 0 Γ.length, Km (t, s) := by
    filter_upwards [hfm_ae,
      (by rw [arcLengthMeasure_def]; exact ae_restrict_mem measurableSet_Icc)] with t hft ht
    rw [Γ.gaussMap_pos ht]
    refine lintegral_congr_ae ?_
    filter_upwards [show (fun s ↦ f (Γ.pos s)) =ᵐ[volume.restrict (Set.Icc 0 Γ.length)] fm from
      by rwa [← arcLengthMeasure_def], ae_restrict_mem measurableSet_Icc] with s hfs hs
    dsimp only [Km]
    rw [hft, hfs, hnm_eq t ht, hnm_eq s hs, hcm_eq t ht, hcm_eq s hs]
  have hm_outer : Measurable (fun t ↦ ∫⁻ s in Set.Icc 0 Γ.length, Km (t, s)) :=
    hKm_meas.lintegral_prod_right'
  rw [Γ.lintegral_surfaceMeasure_eq (hm_outer.aemeasurable.congr hae_outer.symm)]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  rw [Γ.gaussMap_pos ht]

/-- Pullback of `$L^2$` cap mass `∫⁻ ξ, ‖1_{γ(I)} f(ξ)‖^2 dσ(ξ)` to `∫⁻ t in I, ‖f(γ(t))‖^2` for
any measurable subset `I ⊆ [0, L]`. -/
lemma lintegral_indicator_cap_sq_eq {I : Set ℝ} (hIm : MeasurableSet I)
    (hI : I ⊆ Set.Icc 0 Γ.length) {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : AEStronglyMeasurable f Γ.surfaceMeasure) :
    ∫⁻ ξ, ENNReal.ofReal (‖Set.indicator (Γ.pos '' I) f ξ‖ ^ 2) ∂Γ.surfaceMeasure =
      ∫⁻ t in I, ENNReal.ofReal (‖f (Γ.pos t)‖ ^ 2) := by
  have hf_comp : AEStronglyMeasurable (fun t ↦ f (Γ.pos t)) Γ.arcLengthMeasure := by
    have hf' : AEStronglyMeasurable f (Measure.map Γ.pos Γ.arcLengthMeasure) := by
      rwa [← surfaceMeasure_def]
    exact hf'.comp_aemeasurable Γ.aemeasurable_pos
  have hae_Ioo : ∀ᵐ t ∂Γ.arcLengthMeasure, t ∈ Set.Ioo 0 Γ.length := by
    rw [arcLengthMeasure_def, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  have hae_eq : (fun t ↦ ENNReal.ofReal (‖Set.indicator (Γ.pos '' I) f (Γ.pos t)‖ ^ 2)) =ᵐ[
      Γ.arcLengthMeasure]
      I.indicator (fun t ↦ ENNReal.ofReal (‖f (Γ.pos t)‖ ^ 2)) := by
    filter_upwards [hae_Ioo] with t ht
    by_cases htI : t ∈ I
    · have hmem : Γ.pos t ∈ Γ.pos '' I := ⟨t, htI, rfl⟩
      simp [Set.indicator_of_mem hmem, Set.indicator_of_mem htI]
    · have hnot : Γ.pos t ∉ Γ.pos '' I := by
        rwa [Γ.pos_mem_image_iff_of_mem_Ioo hI ht]
      simp [Set.indicator_of_notMem hnot, Set.indicator_of_notMem htI]
  have hm_ind : AEMeasurable (I.indicator (fun t ↦ ENNReal.ofReal (‖f (Γ.pos t)‖ ^ 2)))
      Γ.arcLengthMeasure :=
    ((hf_comp.norm.pow 2).aemeasurable.ennreal_ofReal).indicator hIm
  rw [Γ.lintegral_surfaceMeasure_eq (hm_ind.congr hae_eq.symm),
    ← arcLengthMeasure_def, lintegral_congr_ae hae_eq, lintegral_indicator hIm,
    arcLengthMeasure_def, Measure.restrict_restrict hIm, Set.inter_eq_left.mpr hI]

end ConvexPlanarCurve

/-! ### 2. General Energy–Sum Equivalence (`prop:energy-sum-general`) -/

namespace AdmissibleTerminalPartition

/-- Under local doubling, on any admissible terminal partition `P` of `[a₀, b₀]`, the cap length
`capLen j` and angular width `alpha Γ j` are uniformly comparable to `terminalScale R (Γ.pos t)`
and `terminalCutoff R (Γ.pos t)` throughout `capIcc j` (and to `rho Γ R j`). -/
lemma cutoff_asymp_of_doubling {Γ : ConvexPlanarCurve} {D a₀ b₀ : ℝ}
    {P : ℝ → OrderedCapPartition a₀ b₀}
    (hD : Γ.IsLocallyDoubling D) (adm : AdmissibleTerminalPartition Γ a₀ b₀ P) :
    ∃ c_cut > 0, ∃ C_cut > 0, ∀ {R : ℝ}, 1 ≤ R → ∀ j < (P R).n,
      (c_cut * (P R).rho Γ R j ≤ (P R).alpha Γ j ∧
        (P R).alpha Γ j ≤ C_cut * (P R).rho Γ R j) ∧
      ∀ t ∈ (P R).capIcc j,
        (c_cut * Γ.terminalScale R (Γ.pos t) ≤ (P R).capLen j ∧
          (P R).capLen j ≤ C_cut * Γ.terminalScale R (Γ.pos t)) ∧
        (c_cut * Γ.terminalCutoff R (Γ.pos t) ≤ (P R).alpha Γ j ∧
          (P R).alpha Γ j ≤ C_cut * Γ.terminalCutoff R (Γ.pos t)) := by
  have hsr_pos : 0 < Γ.structuralRadius := Γ.structuralRadius_pos
  have hc_prod_pos := adm.c_prod_pos
  have hC_prod_pos := adm.C_prod_pos
  have hT_ge1 := Γ.one_le_terminalThreshold
  have hT_pos : 0 < Γ.terminalThreshold := by linarith
  have hab : a₀ < b₀ := (P 1).lt_endpoints
  have hL₀_pos : 0 < b₀ - a₀ := sub_pos.mpr hab
  obtain ⟨m_sr, hm_sr_pos, hm_sr⟩ := Γ.exists_pos_le_terminalProd
    (r := Γ.structuralRadius / 2) (by positivity) (by linarith)
  set M_tot := (Γ.turningMeasure Set.univ).toReal
  have hM_tot_pos : 0 < M_tot := by
    have h0 := Γ.pos_mem_carrier_of_paramDomain (adm.sub_domain ⟨le_rfl, hab.le⟩)
    exact ENNReal.toReal_pos
      (lt_of_lt_of_le (Γ.turningMeasure_intrinsicBall_pos_of_pos h0 hsr_pos)
        (measure_mono (Set.subset_univ _))).ne' (Γ.turningMeasure_ne_top _)
  set c_α_sr := 4 * m_sr / (Real.pi * Γ.structuralRadius)
  have hc_α_sr_pos : 0 < c_α_sr := by positivity
  set R_big := max 1 (adm.C_prod / (2 * Γ.structuralRadius * c_α_sr))
  have hR_big_ge1 : 1 ≤ R_big := le_max_left _ _
  have hR_big_pos : 0 < R_big := by linarith
  set r_min_big := (max R_big Γ.terminalThreshold * M_tot)⁻¹
  have hr_min_big_pos : 0 < r_min_big := by positivity
  obtain ⟨c_L, hc_L_def⟩ : ∃ x : ℝ, x = min 1 adm.c_prod := ⟨_, rfl⟩
  have hc_L_pos : 0 < c_L := hc_L_def ▸ by positivity
  obtain ⟨C_L, hC_L_def⟩ : ∃ x : ℝ, x =
      max 2 (max ((Real.pi * adm.C_prod * Γ.terminalThreshold) / 2) ((b₀ - a₀) / r_min_big)) :=
    ⟨_, rfl⟩
  have hC_L_ge2 : 2 ≤ C_L := hC_L_def ▸ le_max_left _ _
  have hC_L_pos : 0 < C_L := by linarith
  have hmid_L : ∀ {R : ℝ}, 1 ≤ R → ∀ j < (P R).n,
      let mid := ((P R).knot j + (P R).knot (j + 1)) / 2
      c_L * Γ.terminalScale R (Γ.pos mid) ≤ (P R).capLen j ∧
        (P R).capLen j ≤ C_L * Γ.terminalScale R (Γ.pos mid) := by
    intro R hR j hj
    dsimp only
    have hRpos : 0 < R := by linarith
    have hδ_pos : 0 < R⁻¹ := inv_pos.mpr hRpos
    set mid := ((P R).knot j + (P R).knot (j + 1)) / 2
    have hlt_j := (P R).knot_strictMono j hj
    have hmid_cap : mid ∈ (P R).capIcc j := by
      rw [OrderedCapPartition.capIcc_def]; dsimp [mid]
      exact ⟨by linarith, by linarith⟩
    have hsub_j : (P R).capIcc j ⊆ Γ.paramDomain :=
      ((P R).capIcc_subset_Icc hj).trans adm.sub_domain
    have hmid_car : Γ.pos mid ∈ Γ.carrier := Γ.pos_mem_carrier_of_paramDomain (hsub_j hmid_cap)
    set r_mid := Γ.terminalScale R (Γ.pos mid)
    have hr_mid_pos : 0 < r_mid := Γ.terminalScale_pos R hmid_car
    have hr_mid_le : r_mid ≤ Γ.structuralRadius := Γ.terminalScale_le_structuralRadius R hmid_car
    have hprod_j := adm.terminal_prod hR j hj
    rcases le_or_gt ((P R).capLen j) (2 * Γ.structuralRadius) with hsmall | hbig
    · set ρ₀ := (P R).capLen j / 2
      have hρ₀_pos : 0 < ρ₀ := div_pos ((P R).capLen_pos hj) two_pos
      have hsub_ab : Set.Icc ((P R).knot j) ((P R).knot (j + 1)) ⊆ Γ.paramDomain := by
        rwa [← OrderedCapPartition.capIcc_def]
      have hturn_mid := Γ.turningMeasure_ball_midpoint_paramDomain hsub_ab hlt_j.le
        (by rw [← OrderedCapPartition.capLen_def]; linarith)
      rw [← OrderedCapPartition.capLen_def] at hturn_mid
      have hdiam := Γ.normal_diam_bounds hsub_ab hlt_j.le (by
        have hmono := Γ.strictMonoOn_angle.monotoneOn
        have h1 := hmono (adm.sub_domain ⟨le_rfl, hab.le⟩) (hsub_ab ⟨le_rfl, hlt_j.le⟩)
          (((P R).capIcc_subset_Icc hj
            (by rw [OrderedCapPartition.capIcc_def]; exact ⟨le_rfl, hlt_j.le⟩)).1)
        have h2 := hmono (hsub_ab ⟨hlt_j.le, le_rfl⟩) (adm.sub_domain ⟨hab.le, le_rfl⟩)
          (((P R).capIcc_subset_Icc hj
            (by rw [OrderedCapPartition.capIcc_def]; exact ⟨hlt_j.le, le_rfl⟩)).2)
        linarith [adm.angle_range, Real.pi_pos])
      rw [← OrderedCapPartition.capIcc_def, ← OrderedCapPartition.alpha_def] at hdiam
      have htp_lo : (adm.c_prod / 2) * R⁻¹ ≤ Γ.terminalProd (Γ.pos mid) ρ₀ := by
        rw [ConvexPlanarCurve.terminalProd_def, hturn_mid.2]
        calc (adm.c_prod / 2) * R⁻¹ = ((1 : ℝ) / 2) * (adm.c_prod * R⁻¹) := by ring
          _ ≤ ((1 : ℝ) / 2) * ((P R).capLen j * (P R).alpha Γ j) :=
              mul_le_mul_of_nonneg_left hprod_j.1 (by norm_num)
          _ = ρ₀ * (P R).alpha Γ j := by dsimp [ρ₀]; ring
          _ ≤ ρ₀ * (Γ.angle ((P R).knot (j + 1)) - Γ.angle ((P R).knot j)) :=
              mul_le_mul_of_nonneg_left hdiam.2 hρ₀_pos.le
      have htp_hi : Γ.terminalProd (Γ.pos mid) ρ₀ ≤ (Real.pi * adm.C_prod / 4) * R⁻¹ := by
        rw [ConvexPlanarCurve.terminalProd_def, hturn_mid.2]
        have hang_le : Γ.angle ((P R).knot (j + 1)) - Γ.angle ((P R).knot j) ≤
            (Real.pi / 2) * (P R).alpha Γ j := by
          have hm := mul_le_mul_of_nonneg_left hdiam.1 (show 0 ≤ Real.pi / 2 by positivity)
          have hc : (Real.pi / 2) * (2 / Real.pi) = 1 := by field_simp
          rwa [← mul_assoc, hc, one_mul] at hm
        calc ρ₀ * (Γ.angle ((P R).knot (j + 1)) - Γ.angle ((P R).knot j))
            ≤ ρ₀ * ((Real.pi / 2) * (P R).alpha Γ j) :=
              mul_le_mul_of_nonneg_left hang_le hρ₀_pos.le
          _ = (Real.pi / 4) * ((P R).capLen j * (P R).alpha Γ j) := by dsimp [ρ₀]; ring
          _ ≤ (Real.pi / 4) * (adm.C_prod * R⁻¹) :=
              mul_le_mul_of_nonneg_left hprod_j.2 (by positivity)
          _ = (Real.pi * adm.C_prod / 4) * R⁻¹ := by ring
      have htp_rmid := Γ.terminalProd_terminalScale_asymp hR hmid_car
      rcases le_or_gt ρ₀ r_mid with hle | hgt
      · have hmu_le : (Γ.turningMeasure (Γ.intrinsicBall (Γ.pos mid) ρ₀)).toReal ≤
            (Γ.turningMeasure (Γ.intrinsicBall (Γ.pos mid) r_mid)).toReal :=
          ENNReal.toReal_mono (Γ.turningMeasure_ne_top _)
            (measure_mono (Γ.intrinsicBall_mono hle))
        have hcross : r_mid * Γ.terminalProd (Γ.pos mid) ρ₀ ≤
            ρ₀ * Γ.terminalProd (Γ.pos mid) r_mid := by
          rw [ConvexPlanarCurve.terminalProd_def, ConvexPlanarCurve.terminalProd_def]
          calc r_mid * (ρ₀ * (Γ.turningMeasure (Γ.intrinsicBall (Γ.pos mid) ρ₀)).toReal)
              = (r_mid * ρ₀) * (Γ.turningMeasure (Γ.intrinsicBall (Γ.pos mid) ρ₀)).toReal := by ring
            _ ≤ (r_mid * ρ₀) * (Γ.turningMeasure (Γ.intrinsicBall (Γ.pos mid) r_mid)).toReal :=
                mul_le_mul_of_nonneg_left hmu_le (mul_nonneg hr_mid_pos.le hρ₀_pos.le)
            _ = ρ₀ * (r_mid * (Γ.turningMeasure (Γ.intrinsicBall (Γ.pos mid) r_mid)).toReal) := by
                ring
        have h1 : (r_mid * (adm.c_prod / 2)) * R⁻¹ ≤ ρ₀ * R⁻¹ := by
          calc (r_mid * (adm.c_prod / 2)) * R⁻¹
              = r_mid * ((adm.c_prod / 2) * R⁻¹) := by ring
            _ ≤ r_mid * Γ.terminalProd (Γ.pos mid) ρ₀ :=
                mul_le_mul_of_nonneg_left htp_lo hr_mid_pos.le
            _ ≤ ρ₀ * Γ.terminalProd (Γ.pos mid) r_mid := hcross
            _ ≤ ρ₀ * R⁻¹ := mul_le_mul_of_nonneg_left htp_rmid.2 hρ₀_pos.le
        have h2 : r_mid * (adm.c_prod / 2) ≤ ρ₀ := le_of_mul_le_mul_right h1 hδ_pos
        refine ⟨?_, ?_⟩
        · calc c_L * r_mid ≤ adm.c_prod * r_mid :=
              mul_le_mul_of_nonneg_right (hc_L_def ▸ min_le_right _ _) hr_mid_pos.le
            _ ≤ (P R).capLen j := by dsimp [ρ₀] at h2; linarith
        · calc (P R).capLen j ≤ 2 * r_mid := by dsimp [ρ₀] at hle; linarith
            _ ≤ C_L * r_mid := mul_le_mul_of_nonneg_right hC_L_ge2 hr_mid_pos.le
      · have hmu_le : (Γ.turningMeasure (Γ.intrinsicBall (Γ.pos mid) r_mid)).toReal ≤
            (Γ.turningMeasure (Γ.intrinsicBall (Γ.pos mid) ρ₀)).toReal :=
          ENNReal.toReal_mono (Γ.turningMeasure_ne_top _)
            (measure_mono (Γ.intrinsicBall_mono hgt.le))
        have hcross : ρ₀ * Γ.terminalProd (Γ.pos mid) r_mid ≤
            r_mid * Γ.terminalProd (Γ.pos mid) ρ₀ := by
          rw [ConvexPlanarCurve.terminalProd_def, ConvexPlanarCurve.terminalProd_def]
          calc ρ₀ * (r_mid * (Γ.turningMeasure (Γ.intrinsicBall (Γ.pos mid) r_mid)).toReal)
              = (ρ₀ * r_mid) * (Γ.turningMeasure (Γ.intrinsicBall (Γ.pos mid) r_mid)).toReal := by
                ring
            _ ≤ (ρ₀ * r_mid) * (Γ.turningMeasure (Γ.intrinsicBall (Γ.pos mid) ρ₀)).toReal :=
                mul_le_mul_of_nonneg_left hmu_le (mul_nonneg hρ₀_pos.le hr_mid_pos.le)
            _ = r_mid * (ρ₀ * (Γ.turningMeasure (Γ.intrinsicBall (Γ.pos mid) ρ₀)).toReal) := by ring
        have h1 : (ρ₀ * Γ.terminalThreshold⁻¹) * R⁻¹ ≤
            (r_mid * (Real.pi * adm.C_prod / 4)) * R⁻¹ := by
          calc (ρ₀ * Γ.terminalThreshold⁻¹) * R⁻¹
              = ρ₀ * (Γ.terminalThreshold⁻¹ * R⁻¹) := by ring
            _ ≤ ρ₀ * Γ.terminalProd (Γ.pos mid) r_mid :=
                mul_le_mul_of_nonneg_left htp_rmid.1 hρ₀_pos.le
            _ ≤ r_mid * Γ.terminalProd (Γ.pos mid) ρ₀ := hcross
            _ ≤ r_mid * ((Real.pi * adm.C_prod / 4) * R⁻¹) :=
                mul_le_mul_of_nonneg_left htp_hi hr_mid_pos.le
            _ = (r_mid * (Real.pi * adm.C_prod / 4)) * R⁻¹ := by ring
        have h2 : ρ₀ * Γ.terminalThreshold⁻¹ ≤ r_mid * (Real.pi * adm.C_prod / 4) :=
          le_of_mul_le_mul_right h1 hδ_pos
        have h3 : (P R).capLen j ≤
            ((Real.pi * adm.C_prod * Γ.terminalThreshold) / 2) * r_mid := by
          have hm := mul_le_mul_of_nonneg_left h2 (mul_nonneg two_pos.le hT_pos.le)
          have hL_eq : (2 * Γ.terminalThreshold) * (ρ₀ * Γ.terminalThreshold⁻¹) =
              (P R).capLen j := by
            dsimp [ρ₀]; field_simp [hT_pos.ne']
          rw [hL_eq] at hm
          exact hm.trans_eq (by ring)
        refine ⟨?_, ?_⟩
        · calc c_L * r_mid ≤ 1 * r_mid :=
              mul_le_mul_of_nonneg_right (hc_L_def ▸ min_le_left _ _) hr_mid_pos.le
            _ ≤ (P R).capLen j := by dsimp [ρ₀] at hgt; linarith
        · exact h3.trans (mul_le_mul_of_nonneg_right
            (hC_L_def ▸ (le_max_left _ _).trans (le_max_right _ _)) hr_mid_pos.le)
    · -- Large cap `2 * r_* < capLen j`: forces `R ≤ R_big`.
      set b_sr := (P R).knot j + Γ.structuralRadius
      have hb_sr_le : b_sr ≤ (P R).knot (j + 1) := by
        rw [OrderedCapPartition.capLen_def] at hbig; dsimp [b_sr]; linarith
      have hsub_sr : Set.Icc ((P R).knot j) b_sr ⊆ Γ.paramDomain :=
        (Set.Icc_subset_Icc le_rfl hb_sr_le).trans
          (by rw [← OrderedCapPartition.capIcc_def]; exact hsub_j)
      have hmid_sr := Γ.turningMeasure_ball_midpoint_paramDomain hsub_sr
        (by dsimp [b_sr]; linarith) (by dsimp [b_sr]; linarith)
      have hrad_sr : (b_sr - (P R).knot j) / 2 = Γ.structuralRadius / 2 := by dsimp [b_sr]; ring
      rw [hrad_sr] at hmid_sr
      have hm := hm_sr _ hmid_sr.1
      rw [ConvexPlanarCurve.terminalProd_def, hmid_sr.2] at hm
      have hang_sr : 2 * m_sr / Γ.structuralRadius ≤
          Γ.angle b_sr - Γ.angle ((P R).knot j) := by
        have h1 : m_sr / (Γ.structuralRadius / 2) ≤
            Γ.angle b_sr - Γ.angle ((P R).knot j) :=
          (div_le_iff₀' (by positivity)).mpr hm
        rwa [show m_sr / (Γ.structuralRadius / 2) = 2 * m_sr / Γ.structuralRadius by ring] at h1
      have hα_ge : c_α_sr ≤ (P R).alpha Γ j := by
        have hsub_ab : Set.Icc ((P R).knot j) ((P R).knot (j + 1)) ⊆ Γ.paramDomain := by
          rwa [← OrderedCapPartition.capIcc_def]
        have hd := (Γ.normal_diam_bounds hsub_ab hlt_j.le (by
          have hmono := Γ.strictMonoOn_angle.monotoneOn
          have h1 := hmono (adm.sub_domain ⟨le_rfl, hab.le⟩) (hsub_ab ⟨le_rfl, hlt_j.le⟩)
            (((P R).capIcc_subset_Icc hj
              (by rw [OrderedCapPartition.capIcc_def]; exact ⟨le_rfl, hlt_j.le⟩)).1)
          have h2 := hmono (hsub_ab ⟨hlt_j.le, le_rfl⟩) (adm.sub_domain ⟨hab.le, le_rfl⟩)
            (((P R).capIcc_subset_Icc hj
              (by rw [OrderedCapPartition.capIcc_def]; exact ⟨hlt_j.le, le_rfl⟩)).2)
          linarith [adm.angle_range, Real.pi_pos])).1
        rw [← OrderedCapPartition.capIcc_def, ← OrderedCapPartition.alpha_def] at hd
        have hang_mono : Γ.angle b_sr ≤ Γ.angle ((P R).knot (j + 1)) :=
          Γ.strictMonoOn_angle.monotoneOn (hsub_ab ⟨by dsimp [b_sr]; linarith, hb_sr_le⟩)
            (hsub_ab ⟨hlt_j.le, le_rfl⟩) hb_sr_le
        calc c_α_sr = (2 / Real.pi) * (2 * m_sr / Γ.structuralRadius) := by dsimp [c_α_sr]; ring
          _ ≤ (2 / Real.pi) * (Γ.angle b_sr - Γ.angle ((P R).knot j)) :=
              mul_le_mul_of_nonneg_left hang_sr (by positivity)
          _ ≤ (2 / Real.pi) * (Γ.angle ((P R).knot (j + 1)) - Γ.angle ((P R).knot j)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ ≤ (P R).alpha Γ j := hd
      have hR_le_big : R ≤ R_big := by
        have h1 : (2 * Γ.structuralRadius) * c_α_sr ≤ adm.C_prod * R⁻¹ :=
          (mul_le_mul hbig.le hα_ge hc_α_sr_pos.le ((P R).capLen_pos hj).le).trans hprod_j.2
        have h2 : R ≤ adm.C_prod / (2 * Γ.structuralRadius * c_α_sr) := by
          rw [le_div_iff₀ (by positivity)]
          have hm := mul_le_mul_of_nonneg_left h1 hRpos.le
          rw [show R * (adm.C_prod * R⁻¹) = adm.C_prod * (R * R⁻¹) by ring,
            mul_inv_cancel₀ hRpos.ne', mul_one] at hm
          linarith [hm]
        exact h2.trans (le_max_right _ _)
      have hr_ge_min : r_min_big ≤ r_mid :=
        (Γ.terminalScale_ge_inv_mul R_big hmid_car).trans
          (Γ.terminalScale_antitone hmid_car hR_le_big)
      have hlen_le_tot : (P R).capLen j ≤ b₀ - a₀ := by
        have hk0 := (P R).knot_zero.symm.le.trans ((P R).knot_mono_on (Nat.zero_le j) hj.le)
        have hk1 := ((P R).knot_mono_on (Nat.succ_le_of_lt hj) le_rfl).trans (P R).knot_last.le
        rw [OrderedCapPartition.capLen_def]; linarith
      refine ⟨?_, ?_⟩
      · calc c_L * r_mid ≤ 1 * r_mid :=
            mul_le_mul_of_nonneg_right (hc_L_def ▸ min_le_left _ _) hr_mid_pos.le
          _ ≤ (P R).capLen j := by linarith
      · calc (P R).capLen j ≤ b₀ - a₀ := hlen_le_tot
          _ = ((b₀ - a₀) / r_min_big) * r_min_big := by field_simp [hr_min_big_pos.ne']
          _ ≤ ((b₀ - a₀) / r_min_big) * r_mid :=
              mul_le_mul_of_nonneg_left hr_ge_min (by positivity)
          _ ≤ C_L * r_mid := mul_le_mul_of_nonneg_right
              (hC_L_def ▸ (le_max_right _ _).trans (le_max_right _ _)) hr_mid_pos.le
  -- Step 2: apply `slow_variation_terminalScale` with `A = C_L / 2 ≥ 1`.
  obtain ⟨C_sv, hCsv_pos, hsv⟩ := Γ.slow_variation_terminalScale hD (A := C_L / 2) (by linarith)
  obtain ⟨c_cut, hc_cut_def⟩ : ∃ x : ℝ, x =
      min (c_L / C_sv) ((adm.c_prod / C_L) / C_sv) := ⟨_, rfl⟩
  have hc_cut_pos : 0 < c_cut := hc_cut_def ▸ by positivity
  obtain ⟨C_cut, hC_cut_def⟩ : ∃ x : ℝ, x =
      max (C_L * C_sv) ((adm.C_prod / c_L) * C_sv) := ⟨_, rfl⟩
  have hC_cut_pos : 0 < C_cut := hC_cut_def ▸ by positivity
  have hpt : ∀ {R : ℝ}, 1 ≤ R → ∀ j < (P R).n, ∀ t ∈ (P R).capIcc j,
      (c_cut * Γ.terminalScale R (Γ.pos t) ≤ (P R).capLen j ∧
        (P R).capLen j ≤ C_cut * Γ.terminalScale R (Γ.pos t)) ∧
      (c_cut * Γ.terminalCutoff R (Γ.pos t) ≤ (P R).alpha Γ j ∧
        (P R).alpha Γ j ≤ C_cut * Γ.terminalCutoff R (Γ.pos t)) := by
    intro R hR j hj t ht
    have hRpos : 0 < R := by linarith
    set mid := ((P R).knot j + (P R).knot (j + 1)) / 2
    have hlt_j := (P R).knot_strictMono j hj
    have hmid_cap : mid ∈ (P R).capIcc j := by
      rw [OrderedCapPartition.capIcc_def]; dsimp [mid]
      exact ⟨by linarith, by linarith⟩
    have hsub_j : (P R).capIcc j ⊆ Γ.paramDomain :=
      ((P R).capIcc_subset_Icc hj).trans adm.sub_domain
    have hmid_car := Γ.pos_mem_carrier_of_paramDomain (hsub_j hmid_cap)
    have ht_car := Γ.pos_mem_carrier_of_paramDomain (hsub_j ht)
    have hmL := hmid_L hR j hj
    set r_mid := Γ.terminalScale R (Γ.pos mid)
    have hr_mid_pos := Γ.terminalScale_pos R hmid_car
    have hr_t_pos := Γ.terminalScale_pos R ht_car
    have hρ_mid_pos := Γ.terminalCutoff_pos hRpos hmid_car
    have hρ_t_pos := Γ.terminalCutoff_pos hRpos ht_car
    have hdist : Γ.intrinsicDist (Γ.pos mid) (Γ.pos t) ≤ (C_L / 2) * r_mid := by
      have ht_k := ht; rw [OrderedCapPartition.capIcc_def] at ht_k
      have habs : |mid - t| ≤ (P R).capLen j / 2 := by
        rw [OrderedCapPartition.capLen_def, abs_le]; dsimp [mid]
        exact ⟨by linarith [ht_k.2], by linarith [ht_k.1]⟩
      calc Γ.intrinsicDist (Γ.pos mid) (Γ.pos t)
          ≤ |mid - t| := Γ.intrinsicDist_pos_le_abs (hsub_j hmid_cap) (hsub_j ht)
        _ ≤ (P R).capLen j / 2 := habs
        _ ≤ (C_L * r_mid) / 2 := div_le_div_of_nonneg_right hmL.2 two_pos.le
        _ = (C_L / 2) * r_mid := by ring
    have hb_sv := hsv hR (Γ.pos mid) hmid_car (Γ.pos t) ht_car hdist
    have hprod_j := adm.terminal_prod hR j hj
    have hlen_pos := (P R).capLen_pos hj
    have hRinv_eq : R⁻¹ = r_mid * Γ.terminalCutoff R (Γ.pos mid) := by
      rw [ConvexPlanarCurve.terminalCutoff_def, mul_div_cancel₀ _ hr_mid_pos.ne']
    have hα_lo_mid : (adm.c_prod / C_L) * Γ.terminalCutoff R (Γ.pos mid) ≤ (P R).alpha Γ j := by
      have h1 : adm.c_prod * (r_mid * Γ.terminalCutoff R (Γ.pos mid)) ≤
          (P R).capLen j * (P R).alpha Γ j := by
        rw [← hRinv_eq]; exact hprod_j.1
      have h2 : adm.c_prod * (r_mid * Γ.terminalCutoff R (Γ.pos mid)) ≤
          (C_L * r_mid) * (P R).alpha Γ j :=
        h1.trans (mul_le_mul_of_nonneg_right hmL.2 (adm.alpha_bounds R hj).1.le)
      have h3 : (adm.c_prod * Γ.terminalCutoff R (Γ.pos mid)) * r_mid ≤
          (C_L * (P R).alpha Γ j) * r_mid := by linarith
      have h4 := le_of_mul_le_mul_right h3 hr_mid_pos
      calc (adm.c_prod / C_L) * Γ.terminalCutoff R (Γ.pos mid)
          = (adm.c_prod * Γ.terminalCutoff R (Γ.pos mid)) / C_L := by ring
        _ ≤ (C_L * (P R).alpha Γ j) / C_L := div_le_div_of_nonneg_right h4 hC_L_pos.le
        _ = (P R).alpha Γ j := mul_div_cancel_left₀ _ hC_L_pos.ne'
    have hα_hi_mid : (P R).alpha Γ j ≤ (adm.C_prod / c_L) * Γ.terminalCutoff R (Γ.pos mid) := by
      have h1 : (c_L * r_mid) * (P R).alpha Γ j ≤
          adm.C_prod * (r_mid * Γ.terminalCutoff R (Γ.pos mid)) := by
        rw [← hRinv_eq]
        exact (mul_le_mul_of_nonneg_right hmL.1 (adm.alpha_bounds R hj).1.le).trans hprod_j.2
      have h2 : (c_L * (P R).alpha Γ j) * r_mid ≤
          (adm.C_prod * Γ.terminalCutoff R (Γ.pos mid)) * r_mid := by linarith
      have h3 := le_of_mul_le_mul_right h2 hr_mid_pos
      calc (P R).alpha Γ j = (c_L * (P R).alpha Γ j) / c_L := by field_simp [hc_L_pos.ne']
        _ ≤ (adm.C_prod * Γ.terminalCutoff R (Γ.pos mid)) / c_L :=
            div_le_div_of_nonneg_right h3 hc_L_pos.le
        _ = (adm.C_prod / c_L) * Γ.terminalCutoff R (Γ.pos mid) := by ring
    have hr_t_le : Γ.terminalScale R (Γ.pos t) ≤ C_sv * r_mid := hb_sv.1.2
    have hr_mid_le_t : r_mid ≤ C_sv * Γ.terminalScale R (Γ.pos t) := by
      have hm := mul_le_mul_of_nonneg_left hb_sv.1.1 hCsv_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hCsv_pos.ne', one_mul] at hm
    have hρ_t_le : Γ.terminalCutoff R (Γ.pos t) ≤ C_sv * Γ.terminalCutoff R (Γ.pos mid) :=
      hb_sv.2.2
    have hρ_mid_le_t : Γ.terminalCutoff R (Γ.pos mid) ≤ C_sv * Γ.terminalCutoff R (Γ.pos t) := by
      have hm := mul_le_mul_of_nonneg_left hb_sv.2.1 hCsv_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hCsv_pos.ne', one_mul] at hm
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · calc c_cut * Γ.terminalScale R (Γ.pos t)
          ≤ (c_L / C_sv) * (C_sv * r_mid) :=
            mul_le_mul (hc_cut_def ▸ min_le_left _ _) hr_t_le hr_t_pos.le (by positivity)
        _ = c_L * r_mid := by field_simp [hCsv_pos.ne']
        _ ≤ (P R).capLen j := hmL.1
    · calc (P R).capLen j ≤ C_L * r_mid := hmL.2
        _ ≤ C_L * (C_sv * Γ.terminalScale R (Γ.pos t)) :=
            mul_le_mul_of_nonneg_left hr_mid_le_t hC_L_pos.le
        _ = (C_L * C_sv) * Γ.terminalScale R (Γ.pos t) := by ring
        _ ≤ C_cut * Γ.terminalScale R (Γ.pos t) :=
            mul_le_mul_of_nonneg_right (hC_cut_def ▸ le_max_left _ _) hr_t_pos.le
    · calc c_cut * Γ.terminalCutoff R (Γ.pos t)
          ≤ ((adm.c_prod / C_L) / C_sv) * (C_sv * Γ.terminalCutoff R (Γ.pos mid)) :=
            mul_le_mul (hc_cut_def ▸ min_le_right _ _) hρ_t_le hρ_t_pos.le (by positivity)
        _ = (adm.c_prod / C_L) * Γ.terminalCutoff R (Γ.pos mid) := by field_simp [hCsv_pos.ne']
        _ ≤ (P R).alpha Γ j := hα_lo_mid
    · calc (P R).alpha Γ j ≤ (adm.C_prod / c_L) * Γ.terminalCutoff R (Γ.pos mid) := hα_hi_mid
        _ ≤ (adm.C_prod / c_L) * (C_sv * Γ.terminalCutoff R (Γ.pos t)) :=
            mul_le_mul_of_nonneg_left hρ_mid_le_t (by positivity)
        _ = ((adm.C_prod / c_L) * C_sv) * Γ.terminalCutoff R (Γ.pos t) := by ring
        _ ≤ C_cut * Γ.terminalCutoff R (Γ.pos t) :=
            mul_le_mul_of_nonneg_right (hC_cut_def ▸ le_max_right _ _) hρ_t_pos.le
  refine ⟨c_cut, hc_cut_pos, C_cut, hC_cut_pos, fun {R} hR j hj ↦ ⟨?_, hpt hR j hj⟩⟩
  have hrep := (hpt hR j hj ((P R).rep j)
    (by rw [OrderedCapPartition.capIcc_def]; exact (P R).rep_mem j hj)).2
  rwa [← OrderedCapPartition.rho_def] at hrep

end AdmissibleTerminalPartition

namespace ConvexPlanarCurve

/-- Proposition `prop:energy-sum-general`: for any admissible terminal partition `P` of a working
chart subinterval `[a₀, b₀] ⊆ [0, Γ.length]` under local doubling, and any `f` supported in
`Γ.pos '' [a₀, b₀]`, `Γ.generalEnergy R f` is uniformly comparable to the diagonal-plus-neighbor
cap sum plus the non-neighbor transverse normal-separation sum. -/
theorem energy_sum_general (Γ : ConvexPlanarCurve) {D a₀ b₀ : ℝ}
    {P : ℝ → OrderedCapPartition a₀ b₀}
    (hD : Γ.IsLocallyDoubling D)
    (adm : AdmissibleTerminalPartition Γ a₀ b₀ P)
    (hab_Icc : Set.Icc a₀ b₀ ⊆ Set.Icc 0 Γ.length) :
    ∃ c_es > 0, ∃ C_es > 0, ∀ {R : ℝ}, 1 ≤ R →
      ∀ {f : EuclideanSpace ℝ (Fin 2) → ℂ},
        AEStronglyMeasurable f Γ.surfaceMeasure →
        (∀ ξ, ξ ∉ Γ.pos '' Set.Icc a₀ b₀ → f ξ = 0) →
        let diagSum : ℝ≥0∞ := ∑ i ∈ Finset.range (P R).n,
          (∫⁻ ξ, ENNReal.ofReal (‖Set.indicator (Γ.pos '' (P R).capIcc i) f ξ‖ ^ 2)
            ∂Γ.surfaceMeasure) ^ 2 / ENNReal.ofReal ((P R).rho Γ R i)
        let offSum : ℝ≥0∞ :=
          ∑ p ∈ (Finset.range (P R).n ×ˢ Finset.range (P R).n).filter
              (fun p ↦ adm.n_nb < Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ))),
            ∫⁻ u in (P R).capIcc p.1, ∫⁻ v in (P R).capIcc p.2,
              ENNReal.ofReal (‖f (Γ.pos u)‖ ^ 2 * ‖f (Γ.pos v)‖ ^ 2 /
                ‖Γ.normal u - Γ.normal v‖)
        ENNReal.ofReal c_es * (diagSum + offSum) ≤ Γ.generalEnergy R f ∧
          Γ.generalEnergy R f ≤ ENNReal.ofReal C_es * (diagSum + offSum) := by
  obtain ⟨c_cut, hc_cut_pos, C_cut, hC_cut_pos, hcut⟩ := adm.cutoff_asymp_of_doubling hD
  have hc_sep_pos : 0 < adm.c_sep := adm.c_sep_pos
  obtain ⟨c_es, hc_es_def⟩ : ∃ x : ℝ, x =
      min (1 / (C_cut + C_cut / c_cut)) (1 / (1 + 1 / (c_cut * adm.c_sep))) := ⟨_, rfl⟩
  have hc_es_pos : 0 < c_es := hc_es_def ▸ by positivity
  obtain ⟨C_es, hC_es_def⟩ : ∃ x : ℝ, x =
      max (2 * ((2 * adm.n_nb + 1 : ℕ) : ℝ) * (C_cut / c_cut)) 1 := ⟨_, rfl⟩
  have hC_es_pos : 0 < C_es := hC_es_def ▸ by positivity
  refine ⟨c_es, hc_es_pos, C_es, hC_es_pos, fun {R} hR {f} hf hf_supp ↦ ?_⟩
  dsimp only
  have hRpos : 0 < R := by linarith
  set n := (P R).n
  have hf_comp : AEStronglyMeasurable (fun t ↦ f (Γ.pos t)) Γ.arcLengthMeasure := by
    have hf' : AEStronglyMeasurable f (Measure.map Γ.pos Γ.arcLengthMeasure) := by
      rwa [← surfaceMeasure_def]
    exact hf'.comp_aemeasurable Γ.aemeasurable_pos
  let fm : ℝ → ℂ := hf_comp.mk (fun t ↦ f (Γ.pos t))
  have hfm_meas : Measurable fm := hf_comp.stronglyMeasurable_mk.measurable
  have hfm_ae : (fun t ↦ f (Γ.pos t)) =ᵐ[Γ.arcLengthMeasure] fm := hf_comp.ae_eq_mk
  let cm : ℝ → ℝ := fun t ↦
    R⁻¹ / (if t ∈ Set.Icc 0 Γ.length then Γ.terminalScale R (Γ.pos t) else 1)
  have hcm_meas : Measurable cm := measurable_const.div (Γ.measurable_terminalScale_comp_pos R)
  let nm : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Γ.normal (min Γ.length (max 0 t))
  have hnm_cont : Continuous nm :=
    (Γ.continuousOn_normal.mono Γ.Icc_subset_paramDomain).comp_continuous
      (continuous_const.min (continuous_const.max continuous_id))
      fun _ ↦ ⟨le_min Γ.length_pos.le (le_max_left _ _), min_le_left _ _⟩
  let Km : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (‖fm p.1‖ ^ 2 * ‖fm p.2‖ ^ 2 /
      (‖nm p.1 - nm p.2‖ + max (cm p.1) (cm p.2)))
  have hKm_meas : Measurable Km :=
    Measurable.ennreal_ofReal (((hfm_meas.comp measurable_fst).norm.pow_const 2 |>.mul
      ((hfm_meas.comp measurable_snd).norm.pow_const 2)).div
      (((hnm_cont.measurable.comp measurable_fst).sub
        (hnm_cont.measurable.comp measurable_snd)).norm.add
        ((hcm_meas.comp measurable_fst).max (hcm_meas.comp measurable_snd))))
  let K : ℝ → ℝ → ℝ≥0∞ := fun u v ↦
    ENNReal.ofReal (‖f (Γ.pos u)‖ ^ 2 * ‖f (Γ.pos v)‖ ^ 2 /
      (‖Γ.normal u - Γ.normal v‖ +
        max (Γ.terminalCutoff R (Γ.pos u)) (Γ.terminalCutoff R (Γ.pos v))))
  have hmeas_cap_sum : volume.restrict (Set.Icc a₀ b₀) =
      ∑ i ∈ Finset.range n, volume.restrict ((P R).capIcc i) := by
    have hind : ∀ s : Finset ℕ, (↑s : Set ℕ).PairwiseDisjoint (P R).cap →
        volume.restrict (⋃ i ∈ s, (P R).cap i) =
          ∑ i ∈ s, volume.restrict ((P R).capIcc i) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert k s hk ih =>
        have hdisj_ks : Disjoint ((P R).cap k) (⋃ i ∈ s, (P R).cap i) :=
          Set.disjoint_iUnion₂_right.mpr fun i hi ↦
            hs (Finset.mem_coe.mpr (Finset.mem_insert_self k s))
              (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi))
              (fun h ↦ hk (h ▸ hi))
        have hmeas_s : MeasurableSet (⋃ i ∈ s, (P R).cap i) :=
          s.measurableSet_biUnion fun i _ ↦ (P R).measurableSet_cap i
        rw [Finset.set_biUnion_insert, Measure.restrict_union hdisj_ks hmeas_s,
          Finset.sum_insert hk, Measure.restrict_congr_set ((P R).cap_ae_eq_capIcc k),
          ih (hs.subset (Finset.coe_subset.mpr (Finset.subset_insert k s)))]
    rw [← (P R).biUnion_cap, hind (Finset.range n) (P R).pairwiseDisjoint_cap]
  have hcap_sub : ∀ i < n, (P R).capIcc i ⊆ Set.Icc 0 Γ.length :=
    fun i hi ↦ ((P R).capIcc_subset_Icc hi).trans hab_Icc
  have hfm_cap : ∀ i < n, (fun u ↦ f (Γ.pos u)) =ᵐ[volume.restrict ((P R).capIcc i)] fm := by
    intro i hi
    have h1 : (fun u ↦ f (Γ.pos u)) =ᵐ[volume.restrict (Set.Icc 0 Γ.length)] fm := by
      rwa [← ConvexPlanarCurve.arcLengthMeasure_def]
    exact ae_restrict_of_ae_restrict_of_subset (hcap_sub i hi) h1
  have hK_eq_Km : ∀ i < n, ∀ j < n,
      (∫⁻ u in (P R).capIcc i, ∫⁻ v in (P R).capIcc j, K u v) =
        ∫⁻ u in (P R).capIcc i, ∫⁻ v in (P R).capIcc j, Km (u, v) := by
    intro i hi j hj
    refine lintegral_congr_ae ?_
    filter_upwards [hfm_cap i hi, ae_restrict_mem ((P R).measurableSet_capIcc i)] with u hfu hu
    have hu0 : u ∈ Set.Icc 0 Γ.length := hcap_sub i hi hu
    refine lintegral_congr_ae ?_
    filter_upwards [hfm_cap j hj, ae_restrict_mem ((P R).measurableSet_capIcc j)] with v hfv hv
    have hv0 : v ∈ Set.Icc 0 Γ.length := hcap_sub j hj hv
    dsimp only [K, Km, nm, cm]
    rw [hfu, hfv, max_eq_right hu0.1, min_eq_right hu0.2, max_eq_right hv0.1, min_eq_right hv0.2]
    simp [hu0, hv0, ConvexPlanarCurve.terminalCutoff_def]
  have hE_decomp : Γ.generalEnergy R f =
      ∑ p ∈ Finset.range n ×ˢ Finset.range n,
        ∫⁻ u in (P R).capIcc p.1, ∫⁻ v in (P R).capIcc p.2, K u v := by
    rw [Γ.generalEnergy_eq_param_lintegral hf]
    have hae_Ioo : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 Γ.length)), t ∈ Set.Ioo 0 Γ.length := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      exact ae_restrict_mem measurableSet_Ioo
    have hinner_ab : ∀ u ∈ Set.Icc a₀ b₀,
        (∫⁻ v in Set.Icc 0 Γ.length, K u v) = ∫⁻ v in Set.Icc a₀ b₀, K u v := by
      intro u _
      have hae_v : (fun v ↦ K u v) =ᵐ[volume.restrict (Set.Icc 0 Γ.length)]
          (Set.Icc a₀ b₀).indicator (fun v ↦ K u v) := by
        filter_upwards [hae_Ioo] with v hv
        by_cases hv_in : v ∈ Set.Icc a₀ b₀
        · simp [Set.indicator_of_mem hv_in]
        · have hnot : Γ.pos v ∉ Γ.pos '' Set.Icc a₀ b₀ := by
            rwa [Γ.pos_mem_image_iff_of_mem_Ioo hab_Icc hv]
          simp [K, Set.indicator_of_notMem hv_in, hf_supp _ hnot]
      rw [lintegral_congr_ae hae_v, lintegral_indicator measurableSet_Icc,
        Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr hab_Icc]
    have hae_u : (fun u ↦ ∫⁻ v in Set.Icc 0 Γ.length, K u v) =ᵐ[
        volume.restrict (Set.Icc 0 Γ.length)]
        (Set.Icc a₀ b₀).indicator (fun u ↦ ∫⁻ v in Set.Icc a₀ b₀, K u v) := by
      filter_upwards [hae_Ioo] with u hu
      by_cases hu_in : u ∈ Set.Icc a₀ b₀
      · rw [Set.indicator_of_mem hu_in, hinner_ab u hu_in]
      · have hnot : Γ.pos u ∉ Γ.pos '' Set.Icc a₀ b₀ := by
          rwa [Γ.pos_mem_image_iff_of_mem_Ioo hab_Icc hu]
        rw [Set.indicator_of_notMem hu_in]
        have hzero : ∀ v, K u v = 0 := fun v ↦ by simp [K, hf_supp _ hnot]
        simp [hzero]
    rw [lintegral_congr_ae hae_u, lintegral_indicator measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr hab_Icc]
    have houter_eq : (∫⁻ u in Set.Icc a₀ b₀, ∫⁻ v in Set.Icc a₀ b₀, K u v) =
        ∑ i ∈ Finset.range n, ∫⁻ u in (P R).capIcc i, ∫⁻ v in Set.Icc a₀ b₀, K u v := by
      let F : ℝ → ℝ≥0∞ := fun u ↦ ∫⁻ v in Set.Icc a₀ b₀, K u v
      change (∫⁻ u, F u ∂(volume.restrict (Set.Icc a₀ b₀))) =
        ∑ i ∈ Finset.range n, ∫⁻ u, F u ∂(volume.restrict ((P R).capIcc i))
      rw [hmeas_cap_sum, lintegral_finset_sum_measure_gl4]
    rw [houter_eq]
    have hrow_eq : ∀ i ∈ Finset.range n,
        (∫⁻ u in (P R).capIcc i, ∫⁻ v in Set.Icc a₀ b₀, K u v) =
        ∑ j ∈ Finset.range n, ∫⁻ u in (P R).capIcc i, ∫⁻ v in (P R).capIcc j, K u v := by
      intro i hi
      replace hi := Finset.mem_range.mp hi
      have hfn : ∀ u, (∫⁻ v in Set.Icc a₀ b₀, K u v) =
          ∑ j ∈ Finset.range n, ∫⁻ v in (P R).capIcc j, K u v := fun u ↦ by
        rw [hmeas_cap_sum, lintegral_finset_sum_measure_gl4]
      simp_rw [hfn]
      have hae_sum : (fun u ↦ ∑ j ∈ Finset.range n, ∫⁻ v in (P R).capIcc j, K u v) =ᵐ[
          volume.restrict ((P R).capIcc i)]
          fun u ↦ ∑ j ∈ Finset.range n, ∫⁻ v in (P R).capIcc j, Km (u, v) := by
        filter_upwards [hfm_cap i hi, ae_restrict_mem ((P R).measurableSet_capIcc i)] with u hfu hu
        have hu0 : u ∈ Set.Icc 0 Γ.length := hcap_sub i hi hu
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        replace hj := Finset.mem_range.mp hj
        refine lintegral_congr_ae ?_
        filter_upwards [hfm_cap j hj, ae_restrict_mem ((P R).measurableSet_capIcc j)] with v hfv hv
        have hv0 : v ∈ Set.Icc 0 Γ.length := hcap_sub j hj hv
        dsimp only [K, Km, nm, cm]
        rw [hfu, hfv, max_eq_right hu0.1, min_eq_right hu0.2, max_eq_right hv0.1,
          min_eq_right hv0.2]
        simp [hu0, hv0, ConvexPlanarCurve.terminalCutoff_def]
      rw [lintegral_congr_ae hae_sum,
        lintegral_finset_sum_gl4 _ fun j _ ↦ hKm_meas.lintegral_prod_right'.aemeasurable]
      exact Finset.sum_congr rfl fun j hj ↦ (hK_eq_Km i hi j (Finset.mem_range.mp hj)).symm
    rw [Finset.sum_congr rfl hrow_eq, ← Finset.sum_product']
  -- Split `Finset.range n ×ˢ Finset.range n` into neighbors `S_nb` and non-neighbors `S_far`:
  set S_far := (Finset.range n ×ˢ Finset.range n).filter
    fun p ↦ adm.n_nb < Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ))
  set S_nb := (Finset.range n ×ˢ Finset.range n).filter
    fun p ↦ ¬ adm.n_nb < Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ))
  have hsplit_sum : Γ.generalEnergy R f =
      (∑ p ∈ S_nb, ∫⁻ u in (P R).capIcc p.1, ∫⁻ v in (P R).capIcc p.2, K u v) +
      (∑ p ∈ S_far, ∫⁻ u in (P R).capIcc p.1, ∫⁻ v in (P R).capIcc p.2, K u v) := by
    rw [hE_decomp, ← Finset.sum_filter_add_sum_filter_not (Finset.range n ×ˢ Finset.range n)
      (fun p ↦ adm.n_nb < Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ))), add_comm]
  let m : ℕ → ℝ≥0∞ := fun i ↦ ∫⁻ u in (P R).capIcc i, ENNReal.ofReal (‖f (Γ.pos u)‖ ^ 2)
  have hm_eq : ∀ i < n,
      (∫⁻ ξ, ENNReal.ofReal (‖Set.indicator (Γ.pos '' (P R).capIcc i) f ξ‖ ^ 2)
        ∂Γ.surfaceMeasure) = m i :=
    fun i hi ↦ Γ.lintegral_indicator_cap_sq_eq ((P R).measurableSet_capIcc i) (hcap_sub i hi) hf
  have hm_meas : ∀ i < n,
      AEMeasurable (fun u ↦ ENNReal.ofReal (‖f (Γ.pos u)‖ ^ 2))
        (volume.restrict ((P R).capIcc i)) := fun i hi ↦
    ((hfm_meas.norm.pow_const 2).ennreal_ofReal).aemeasurable.congr
      (by filter_upwards [hfm_cap i hi] with u hfu; rw [hfu])
  have hprod_m : ∀ i < n, ∀ j < n, ∀ D₀ : ℝ, 0 < D₀ →
      (∫⁻ u in (P R).capIcc i, ∫⁻ v in (P R).capIcc j,
        ENNReal.ofReal (‖f (Γ.pos u)‖ ^ 2 * ‖f (Γ.pos v)‖ ^ 2 / D₀)) =
        (m i * m j) / ENNReal.ofReal D₀ := by
    intro i hi j hj D₀ hD₀
    have hcongr : ∀ u, (∫⁻ v in (P R).capIcc j,
        ENNReal.ofReal (‖f (Γ.pos u)‖ ^ 2 * ‖f (Γ.pos v)‖ ^ 2 / D₀)) =
        ENNReal.ofReal (D₀⁻¹) * ENNReal.ofReal (‖f (Γ.pos u)‖ ^ 2) * m j := by
      intro u
      have hv_eq : (fun v ↦ ENNReal.ofReal (‖f (Γ.pos u)‖ ^ 2 * ‖f (Γ.pos v)‖ ^ 2 / D₀)) =
          fun v ↦ (ENNReal.ofReal (D₀⁻¹) * ENNReal.ofReal (‖f (Γ.pos u)‖ ^ 2)) *
            ENNReal.ofReal (‖f (Γ.pos v)‖ ^ 2) := by
        ext v
        rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
      rw [hv_eq, lintegral_const_mul'' _ (hm_meas j hj)]
    simp_rw [hcongr]
    have hu_eq : (fun u ↦ ENNReal.ofReal D₀⁻¹ * ENNReal.ofReal (‖f (Γ.pos u)‖ ^ 2) * m j) =
        fun u ↦ ENNReal.ofReal (‖f (Γ.pos u)‖ ^ 2) * (m j * ENNReal.ofReal D₀⁻¹) := by
      ext u; ring
    rw [hu_eq, lintegral_mul_const'' _ (hm_meas i hi), ← mul_assoc,
      ENNReal.ofReal_inv_of_pos hD₀, div_eq_mul_inv]
  have hρ_pos : ∀ i < n, 0 < (P R).rho Γ R i := fun i hi ↦ by
    rw [OrderedCapPartition.rho_def]
    exact Γ.terminalCutoff_pos hRpos
      (Γ.pos_mem_carrier_of_paramDomain (adm.sub_domain
        ((P R).capIcc_subset_Icc hi
          (by rw [OrderedCapPartition.capIcc_def]; exact (P R).rep_mem i hi))))
  rw [hsplit_sum]
  constructor
  · -- Lower bound: `c_es * (diagSum + offSum) ≤ ∑_{S_nb} + ∑_{S_far}`!
    have hdiag_le : ENNReal.ofReal c_es *
        (∑ i ∈ Finset.range n,
          (∫⁻ ξ, ENNReal.ofReal (‖Set.indicator (Γ.pos '' (P R).capIcc i) f ξ‖ ^ 2)
            ∂Γ.surfaceMeasure) ^ 2 / ENNReal.ofReal ((P R).rho Γ R i)) ≤
        ∑ p ∈ S_nb, ∫⁻ u in (P R).capIcc p.1, ∫⁻ v in (P R).capIcc p.2, K u v := by
      rw [Finset.mul_sum]
      let diagEmb : ℕ ↪ ℕ × ℕ := ⟨fun i ↦ (i, i), fun a b h ↦ (Prod.mk.inj h).1⟩
      have hmap_sub : (Finset.range n).map diagEmb ⊆ S_nb := by
        intro p hp
        rcases Finset.mem_map.mp hp with ⟨i, hi, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hi⟩, ?_⟩
        change ¬ adm.n_nb < Int.natAbs ((i : ℤ) - (i : ℤ))
        simp
      refine (Finset.sum_le_sum fun i hi ↦ ?_).trans
        ((Finset.sum_map (Finset.range n) diagEmb
          (fun p ↦ ∫⁻ u in (P R).capIcc p.1, ∫⁻ v in (P R).capIcc p.2, K u v)).symm.le.trans
          (Finset.sum_le_sum_of_subset hmap_sub))
      have hi_lt := Finset.mem_range.mp hi
      rw [hm_eq i hi_lt]
      set D_i := (C_cut + C_cut / c_cut) * (P R).rho Γ R i
      have hρi_pos := hρ_pos i hi_lt
      have hDi_pos : 0 < D_i := by positivity
      have hK_ge : ∫⁻ u in (P R).capIcc i, ∫⁻ v in (P R).capIcc i,
          ENNReal.ofReal (‖f (Γ.pos u)‖ ^ 2 * ‖f (Γ.pos v)‖ ^ 2 / D_i) ≤
          ∫⁻ u in (P R).capIcc i, ∫⁻ v in (P R).capIcc i, K u v := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem ((P R).measurableSet_capIcc i)] with u hu
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem ((P R).measurableSet_capIcc i)] with v hv
        dsimp only [K]
        refine ENNReal.ofReal_le_ofReal ?_
        have hbdd : Bornology.IsBounded (Γ.normal '' (P R).capIcc i) := by
          rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
          exact ⟨1, fun _ ⟨_, _, h⟩ ↦ by rw [← h]; simp [ConvexPlanarCurve.normal_def]⟩
        have hnorm_le : ‖Γ.normal u - Γ.normal v‖ ≤ (P R).alpha Γ i := by
          rw [OrderedCapPartition.alpha_def, ← dist_eq_norm]
          exact Metric.dist_le_diam_of_mem hbdd ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
        have hci := hcut hR i hi_lt
        have hcut_u : Γ.terminalCutoff R (Γ.pos u) ≤ (C_cut / c_cut) * (P R).rho Γ R i := by
          have h1 := (hci.2 u hu).2.1
          have h2 := hci.1.2
          have hm := (le_div_iff₀' hc_cut_pos).mpr (h1.trans h2)
          exact hm.trans_eq (by ring)
        have hcut_v : Γ.terminalCutoff R (Γ.pos v) ≤ (C_cut / c_cut) * (P R).rho Γ R i := by
          have h1 := (hci.2 v hv).2.1
          have h2 := hci.1.2
          have hm := (le_div_iff₀' hc_cut_pos).mpr (h1.trans h2)
          exact hm.trans_eq (by ring)
        have hden_pos : 0 < ‖Γ.normal u - Γ.normal v‖ +
            max (Γ.terminalCutoff R (Γ.pos u)) (Γ.terminalCutoff R (Γ.pos v)) := by
          have hcu_pos := Γ.terminalCutoff_pos hRpos
            (Γ.pos_mem_carrier_of_paramDomain (adm.sub_domain ((P R).capIcc_subset_Icc hi_lt hu)))
          have hm_ge := le_max_left (Γ.terminalCutoff R (Γ.pos u)) (Γ.terminalCutoff R (Γ.pos v))
          linarith [norm_nonneg (Γ.normal u - Γ.normal v), hm_ge]
        have hden_le : ‖Γ.normal u - Γ.normal v‖ +
            max (Γ.terminalCutoff R (Γ.pos u)) (Γ.terminalCutoff R (Γ.pos v)) ≤ D_i := by
          dsimp [D_i]
          have hm_le : max (Γ.terminalCutoff R (Γ.pos u)) (Γ.terminalCutoff R (Γ.pos v)) ≤
              (C_cut / c_cut) * (P R).rho Γ R i := max_le hcut_u hcut_v
          linarith [hnorm_le, hci.1.2]
        exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      rw [hprod_m i hi_lt i hi_lt D_i hDi_pos, ← sq] at hK_ge
      refine le_trans ?_ hK_ge
      have hc_le : c_es ≤ (C_cut + C_cut / c_cut)⁻¹ := by
        rw [hc_es_def, one_div]; exact min_le_left _ _
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm (ENNReal.ofReal c_es), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr
        (by positivity)).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
      exact ENNReal.ofReal_le_ofReal hc_le
    have hoff_le : ENNReal.ofReal c_es *
        (∑ p ∈ S_far, ∫⁻ u in (P R).capIcc p.1, ∫⁻ v in (P R).capIcc p.2,
          ENNReal.ofReal (‖f (Γ.pos u)‖ ^ 2 * ‖f (Γ.pos v)‖ ^ 2 / ‖Γ.normal u - Γ.normal v‖)) ≤
        ∑ p ∈ S_far, ∫⁻ u in (P R).capIcc p.1, ∫⁻ v in (P R).capIcc p.2, K u v := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      obtain ⟨hp_prod, hfar⟩ := Finset.mem_filter.mp hp
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp_prod
      replace hi := Finset.mem_range.mp hi
      replace hj := Finset.mem_range.mp hj
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem ((P R).measurableSet_capIcc p.1)] with u hu
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem ((P R).measurableSet_capIcc p.2)] with v hv
      dsimp only [K]
      rw [← ENNReal.ofReal_mul hc_es_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsep := adm.angular_separation hR p.1 hi p.2 hj hfar u hu v hv
      have hαi_pos := (adm.alpha_bounds R hi).1
      have hαj_pos := (adm.alpha_bounds R hj).1
      have hnorm_pos : 0 < ‖Γ.normal u - Γ.normal v‖ :=
        lt_of_lt_of_le (by positivity) hsep
      have hcu := ((hcut hR p.1 hi).2 u hu).2.1
      have hcv := ((hcut hR p.2 hj).2 v hv).2.1
      have hmax_le : max (Γ.terminalCutoff R (Γ.pos u)) (Γ.terminalCutoff R (Γ.pos v)) ≤
          (1 / (c_cut * adm.c_sep)) * ‖Γ.normal u - Γ.normal v‖ := by
        have hm1 : max (Γ.terminalCutoff R (Γ.pos u)) (Γ.terminalCutoff R (Γ.pos v)) ≤
            ((P R).alpha Γ p.1 + (P R).alpha Γ p.2) / c_cut := by
          refine max_le ?_ ?_
          · exact (le_div_iff₀' hc_cut_pos).mpr (hcu.trans (by linarith))
          · exact (le_div_iff₀' hc_cut_pos).mpr (hcv.trans (by linarith))
        calc max (Γ.terminalCutoff R (Γ.pos u)) (Γ.terminalCutoff R (Γ.pos v))
            ≤ ((P R).alpha Γ p.1 + (P R).alpha Γ p.2) / c_cut := hm1
          _ ≤ (‖Γ.normal u - Γ.normal v‖ / adm.c_sep) / c_cut :=
              div_le_div_of_nonneg_right ((le_div_iff₀' hc_sep_pos).mpr hsep) hc_cut_pos.le
          _ = (1 / (c_cut * adm.c_sep)) * ‖Γ.normal u - Γ.normal v‖ := by ring
      have hc_le : c_es ≤ (1 + 1 / (c_cut * adm.c_sep))⁻¹ := by
        rw [hc_es_def, one_div, one_div]; exact min_le_right _ _
      calc c_es * (‖f (Γ.pos u)‖ ^ 2 * ‖f (Γ.pos v)‖ ^ 2 / ‖Γ.normal u - Γ.normal v‖)
          ≤ (1 + 1 / (c_cut * adm.c_sep))⁻¹ *
              (‖f (Γ.pos u)‖ ^ 2 * ‖f (Γ.pos v)‖ ^ 2 / ‖Γ.normal u - Γ.normal v‖) :=
            mul_le_mul_of_nonneg_right hc_le (by positivity)
        _ = ‖f (Γ.pos u)‖ ^ 2 * ‖f (Γ.pos v)‖ ^ 2 /
              ((1 + 1 / (c_cut * adm.c_sep)) * ‖Γ.normal u - Γ.normal v‖) := by
            field_simp [hnorm_pos.ne']
        _ ≤ ‖f (Γ.pos u)‖ ^ 2 * ‖f (Γ.pos v)‖ ^ 2 /
              (‖Γ.normal u - Γ.normal v‖ +
                max (Γ.terminalCutoff R (Γ.pos u)) (Γ.terminalCutoff R (Γ.pos v))) := by
            refine div_le_div_of_nonneg_left (by positivity) ?_ (by linarith)
            have hm_ge := le_max_left (Γ.terminalCutoff R (Γ.pos u)) (Γ.terminalCutoff R (Γ.pos v))
            have hcu_pos := Γ.terminalCutoff_pos hRpos (Γ.pos_mem_carrier_of_paramDomain
              (adm.sub_domain ((P R).capIcc_subset_Icc hi hu)))
            linarith [hm_ge, hcu_pos]
    rw [mul_add]
    exact add_le_add hdiag_le hoff_le
  · -- Upper bound: `∑_{S_nb} + ∑_{S_far} ≤ C_es * (diagSum + offSum)`!
    have hnb_ub : (∑ p ∈ S_nb, ∫⁻ u in (P R).capIcc p.1, ∫⁻ v in (P R).capIcc p.2, K u v) ≤
        ENNReal.ofReal C_es *
          (∑ i ∈ Finset.range n,
            (∫⁻ ξ, ENNReal.ofReal (‖Set.indicator (Γ.pos '' (P R).capIcc i) f ξ‖ ^ 2)
              ∂Γ.surfaceMeasure) ^ 2 / ENNReal.ofReal ((P R).rho Γ R i)) := by
      have hterm : ∀ p ∈ S_nb,
          (∫⁻ u in (P R).capIcc p.1, ∫⁻ v in (P R).capIcc p.2, K u v) ≤
            ENNReal.ofReal (C_cut / c_cut) *
              (m p.1 ^ 2 / ENNReal.ofReal ((P R).rho Γ R p.1) +
                m p.2 ^ 2 / ENNReal.ofReal ((P R).rho Γ R p.2)) := by
        intro p hp
        obtain ⟨hp_prod, _⟩ := Finset.mem_filter.mp hp
        obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp_prod
        replace hi := Finset.mem_range.mp hi
        replace hj := Finset.mem_range.mp hj
        set D_ij := (c_cut / C_cut) * max ((P R).rho Γ R p.1) ((P R).rho Γ R p.2)
        have hρ1 := hρ_pos p.1 hi
        have hρ2 := hρ_pos p.2 hj
        have hDij_pos : 0 < D_ij :=
          mul_pos (by positivity) (lt_of_lt_of_le hρ1 (le_max_left _ _))
        have hK_le : (∫⁻ u in (P R).capIcc p.1, ∫⁻ v in (P R).capIcc p.2, K u v) ≤
            ∫⁻ u in (P R).capIcc p.1, ∫⁻ v in (P R).capIcc p.2,
              ENNReal.ofReal (‖f (Γ.pos u)‖ ^ 2 * ‖f (Γ.pos v)‖ ^ 2 / D_ij) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem ((P R).measurableSet_capIcc p.1)] with u hu
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem ((P R).measurableSet_capIcc p.2)] with v hv
          dsimp only [K]
          refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity) hDij_pos ?_)
          have hc1 := hcut hR p.1 hi
          have hc2 := hcut hR p.2 hj
          have hcu_ge : (c_cut / C_cut) * (P R).rho Γ R p.1 ≤
              Γ.terminalCutoff R (Γ.pos u) := by
            calc (c_cut / C_cut) * (P R).rho Γ R p.1
                = (c_cut * (P R).rho Γ R p.1) / C_cut := by ring
              _ ≤ Γ.terminalCutoff R (Γ.pos u) :=
                (div_le_iff₀' hC_cut_pos).mpr (hc1.1.1.trans ((hc1.2 u hu).2.2))
          have hcv_ge : (c_cut / C_cut) * (P R).rho Γ R p.2 ≤
              Γ.terminalCutoff R (Γ.pos v) := by
            calc (c_cut / C_cut) * (P R).rho Γ R p.2
                = (c_cut * (P R).rho Γ R p.2) / C_cut := by ring
              _ ≤ Γ.terminalCutoff R (Γ.pos v) :=
                (div_le_iff₀' hC_cut_pos).mpr (hc2.1.1.trans ((hc2.2 v hv).2.2))
          have hmax_ge : D_ij ≤
              max (Γ.terminalCutoff R (Γ.pos u)) (Γ.terminalCutoff R (Γ.pos v)) := by
            dsimp [D_ij]
            rcases max_cases ((P R).rho Γ R p.1) ((P R).rho Γ R p.2) with ⟨hm, _⟩ | ⟨hm, _⟩
            · rw [hm]; exact hcu_ge.trans (le_max_left _ _)
            · rw [hm]; exact hcv_ge.trans (le_max_right _ _)
          linarith [norm_nonneg (Γ.normal u - Γ.normal v)]
        rw [hprod_m p.1 hi p.2 hj D_ij hDij_pos] at hK_le
        refine hK_le.trans ?_
        set rmax := max ((P R).rho Γ R p.1) ((P R).rho Γ R p.2)
        have hrmax_pos : 0 < rmax := lt_of_lt_of_le hρ1 (le_max_left _ _)
        have hinv_eq : (ENNReal.ofReal D_ij)⁻¹ =
            ENNReal.ofReal (C_cut / c_cut) * (ENNReal.ofReal rmax)⁻¹ := by
          dsimp [D_ij]
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
              (Or.inl ENNReal.ofReal_ne_top),
            ← ENNReal.ofReal_inv_of_pos (by positivity), inv_div]
        rw [div_eq_mul_inv, hinv_eq, ← mul_assoc, mul_comm (m p.1 * m p.2), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        calc (m p.1 * m p.2) * (ENNReal.ofReal rmax)⁻¹
            ≤ (m p.1 ^ 2 + m p.2 ^ 2) * (ENNReal.ofReal rmax)⁻¹ :=
              mul_le_mul_of_nonneg_right (ennreal_mul_le_sq_add_sq_gl4 _ _) zero_le
          _ = m p.1 ^ 2 / ENNReal.ofReal rmax + m p.2 ^ 2 / ENNReal.ofReal rmax := by
              rw [add_mul, div_eq_mul_inv, div_eq_mul_inv]
          _ ≤ m p.1 ^ 2 / ENNReal.ofReal ((P R).rho Γ R p.1) +
                m p.2 ^ 2 / ENNReal.ofReal ((P R).rho Γ R p.2) := by
              refine add_le_add ?_ ?_
              · exact ENNReal.div_le_div_left
                  (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _
              · exact ENNReal.div_le_div_left
                  (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _
      let term : ℕ → ℝ≥0∞ := fun i ↦ m i ^ 2 / ENNReal.ofReal ((P R).rho Γ R i)
      have hsum_fst : ∑ p ∈ S_nb, term p.1 ≤
          ((2 * adm.n_nb + 1 : ℕ) : ℝ≥0∞) * ∑ i ∈ Finset.range n, term i := by
        have hsub : S_nb ⊆ (Finset.range n).biUnion
            (fun i ↦ ((Finset.range n).filter
              (fun j : ℕ ↦ ¬ adm.n_nb < Int.natAbs ((i : ℤ) - (j : ℤ)))).map
              ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
          intro p hp
          obtain ⟨hp_prod, hnb⟩ := Finset.mem_filter.mp hp
          obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp_prod
          rw [Finset.mem_biUnion]
          exact ⟨p.1, hi, Finset.mem_map.mpr ⟨p.2, Finset.mem_filter.mpr ⟨hj, hnb⟩, rfl⟩⟩
        calc ∑ p ∈ S_nb, term p.1
            ≤ ∑ p ∈ (Finset.range n).biUnion
                (fun i ↦ ((Finset.range n).filter
                  (fun j : ℕ ↦ ¬ adm.n_nb < Int.natAbs ((i : ℤ) - (j : ℤ)))).map
                  ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩), term p.1 :=
              Finset.sum_le_sum_of_subset hsub
          _ = ∑ i ∈ Finset.range n,
                ∑ j ∈ (Finset.range n).filter
                  (fun j : ℕ ↦ ¬ adm.n_nb < Int.natAbs ((i : ℤ) - (j : ℤ))), term i := by
              rw [Finset.sum_biUnion]
              · refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.sum_map]; rfl
              · intro i _ i' _ hii'
                dsimp only [Function.onFun]
                rw [Finset.disjoint_left]
                intro p hp1 hp2
                rcases Finset.mem_map.mp hp1 with ⟨_, _, rfl⟩
                rcases Finset.mem_map.mp hp2 with ⟨_, _, heq⟩
                exact hii' (Prod.mk.inj heq).1.symm
          _ ≤ ∑ i ∈ Finset.range n, ((2 * adm.n_nb + 1 : ℕ) : ℝ≥0∞) * term i := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [Finset.sum_const, nsmul_eq_mul]
              have hcard : ((Finset.range n).filter
                  (fun j : ℕ ↦ ¬ adm.n_nb < Int.natAbs ((i : ℤ) - (j : ℤ)))).card ≤
                  2 * adm.n_nb + 1 := by
                have h1 := adm.card_neighbors_le R i
                refine (Finset.card_le_card fun j hj ↦ ?_).trans h1
                obtain ⟨hj_r, hle⟩ := Finset.mem_filter.mp hj
                exact Finset.mem_filter.mpr ⟨hj_r, not_lt.mp hle⟩
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) zero_le
          _ = ((2 * adm.n_nb + 1 : ℕ) : ℝ≥0∞) * ∑ i ∈ Finset.range n, term i := by
              rw [← Finset.mul_sum]
      have hsum_snd : ∑ p ∈ S_nb, term p.2 ≤
          ((2 * adm.n_nb + 1 : ℕ) : ℝ≥0∞) * ∑ i ∈ Finset.range n, term i := by
        let swapEmb : ℕ × ℕ ↪ ℕ × ℕ := ⟨Prod.swap, Prod.swap_injective⟩
        have hswap_eq : S_nb.map swapEmb = S_nb := by
          ext p
          simp only [Finset.mem_map, swapEmb, Function.Embedding.coeFn_mk, S_nb, Finset.mem_filter,
            Finset.mem_product]
          constructor
          · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hnb⟩, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact ⟨⟨hb, ha⟩, by omega⟩
          · rintro ⟨⟨ha, hb⟩, hnb⟩
            exact ⟨(p.2, p.1), ⟨⟨hb, ha⟩, by omega⟩, rfl⟩
        have heq_s : ∑ p ∈ S_nb, term p.2 = ∑ p ∈ S_nb, term p.1 := by
          conv_rhs => rw [← hswap_eq, Finset.sum_map]
          rfl
        rw [heq_s]; exact hsum_fst
      have hdiag_eq : (∑ i ∈ Finset.range n,
          (∫⁻ ξ, ENNReal.ofReal (‖Set.indicator (Γ.pos '' (P R).capIcc i) f ξ‖ ^ 2)
            ∂Γ.surfaceMeasure) ^ 2 / ENNReal.ofReal ((P R).rho Γ R i)) =
          ∑ i ∈ Finset.range n, term i :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hm_eq i (Finset.mem_range.mp hi)]
      rw [hdiag_eq]
      calc ∑ p ∈ S_nb, ∫⁻ u in (P R).capIcc p.1, ∫⁻ v in (P R).capIcc p.2, K u v
          ≤ ∑ p ∈ S_nb, ENNReal.ofReal (C_cut / c_cut) * (term p.1 + term p.2) :=
            Finset.sum_le_sum hterm
        _ = ENNReal.ofReal (C_cut / c_cut) *
              ((∑ p ∈ S_nb, term p.1) + ∑ p ∈ S_nb, term p.2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ ENNReal.ofReal (C_cut / c_cut) *
              (((2 * adm.n_nb + 1 : ℕ) : ℝ≥0∞) * ∑ i ∈ Finset.range n, term i +
                ((2 * adm.n_nb + 1 : ℕ) : ℝ≥0∞) * ∑ i ∈ Finset.range n, term i) :=
            mul_le_mul_of_nonneg_left (add_le_add hsum_fst hsum_snd) zero_le
        _ = ENNReal.ofReal (2 * ((2 * adm.n_nb + 1 : ℕ) : ℝ) * (C_cut / c_cut)) *
              ∑ i ∈ Finset.range n, term i := by
            have hnat : ((2 * adm.n_nb + 1 : ℕ) : ℝ≥0∞) =
                ENNReal.ofReal ((2 * adm.n_nb + 1 : ℕ) : ℝ) := by
              rw [ENNReal.ofReal_natCast]
            rw [← two_mul, hnat, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
              ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            ring_nf
        _ ≤ ENNReal.ofReal C_es * ∑ i ∈ Finset.range n, term i :=
            mul_le_mul_of_nonneg_right
              (ENNReal.ofReal_le_ofReal (hC_es_def ▸ le_max_left _ _)) zero_le
    have hfar_ub : (∑ p ∈ S_far, ∫⁻ u in (P R).capIcc p.1, ∫⁻ v in (P R).capIcc p.2, K u v) ≤
        ENNReal.ofReal C_es *
          (∑ p ∈ S_far, ∫⁻ u in (P R).capIcc p.1, ∫⁻ v in (P R).capIcc p.2,
            ENNReal.ofReal (‖f (Γ.pos u)‖ ^ 2 * ‖f (Γ.pos v)‖ ^ 2 / ‖Γ.normal u - Γ.normal v‖)) :=
      by
        have h1 : (∑ p ∈ S_far, ∫⁻ u in (P R).capIcc p.1, ∫⁻ v in (P R).capIcc p.2, K u v) ≤
            1 * ∑ p ∈ S_far, ∫⁻ u in (P R).capIcc p.1, ∫⁻ v in (P R).capIcc p.2,
              ENNReal.ofReal (‖f (Γ.pos u)‖ ^ 2 * ‖f (Γ.pos v)‖ ^ 2 /
                ‖Γ.normal u - Γ.normal v‖) := by
          rw [one_mul]
          refine Finset.sum_le_sum fun p hp ↦ ?_
          obtain ⟨hp_prod, hfar⟩ := Finset.mem_filter.mp hp
          obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp_prod
          replace hi := Finset.mem_range.mp hi
          replace hj := Finset.mem_range.mp hj
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem ((P R).measurableSet_capIcc p.1)] with u hu
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem ((P R).measurableSet_capIcc p.2)] with v hv
          dsimp only [K]
          have hsep := adm.angular_separation hR p.1 hi p.2 hj hfar u hu v hv
          have hα1 := (adm.alpha_bounds R hi).1
          have hα2 := (adm.alpha_bounds R hj).1
          have hnorm_pos : 0 < ‖Γ.normal u - Γ.normal v‖ := lt_of_lt_of_le (by positivity) hsep
          have hcu_pos := Γ.terminalCutoff_pos hRpos
            (Γ.pos_mem_carrier_of_paramDomain (adm.sub_domain ((P R).capIcc_subset_Icc hi hu)))
          have hm_ge := le_max_left (Γ.terminalCutoff R (Γ.pos u)) (Γ.terminalCutoff R (Γ.pos v))
          exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity) hnorm_pos
            (by linarith [hm_ge]))
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hC_es_def ▸ le_max_right _ _)
    rw [mul_add]
    exact add_le_add hnb_ub hfar_ub

end ConvexPlanarCurve

end Papers.arxiv_2609_20643
