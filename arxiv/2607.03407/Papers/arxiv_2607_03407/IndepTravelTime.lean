module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Valyou, Jeremy Brandman, Sanghyun
   Lee, "Optimal mean-time path planning for unmanned underwater vehicles: a Hamilton-Jacobi
   approach", arXiv:2607.03407 (v1), https://arxiv.org/abs/2607.03407v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03407.MaxSpeedAndProjection
public import Papers.arxiv_2607_03407.UnitSpeedPaths

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time-Independent Travel Time, Trajectory Realization, and Optimality

Formalization of the time-independent travel time along piecewise-$C^1$ arc-length paths under
uniformly subcritical ocean currents, trajectory reparameterization into the control-direction
and UUV transport ODEs, straight-line optimality under constant currents, and directional and
tail-arc derivative limits for Jonathan Valyou, Jeremy Brandman, and Sanghyun Lee,
*Optimal mean-time path planning for unmanned underwater vehicles: a Hamilton-Jacobi approach*
(`arXiv:2607.03407v1`), verified under standard Lean axioms.

## Main declarations

- **Time-independent travel time**: `Papers.arxiv_2607_03407.indepTravelTime`,
  `Papers.arxiv_2607_03407.indepTravelTime_def`,
  `Papers.arxiv_2607_03407.indepTravelTime_trivial`,
  `Papers.arxiv_2607_03407.continuousAt_inv_maxGroundSpeed_comp`,
  `Papers.arxiv_2607_03407.intervalIntegrable_inv_maxGroundSpeed`,
  `Papers.arxiv_2607_03407.indepTravelTime_nonneg`,
  `Papers.arxiv_2607_03407.indepTravelTime_bounds`,
  `Papers.arxiv_2607_03407.indepTravelTime_concat`,
  `Papers.arxiv_2607_03407.indepTravelTime_take`.
- **Trajectory realization**: `Papers.arxiv_2607_03407.exists_transport_of_indepTravelTime`.
- **Constant-current straight-line optimality**:
  `Papers.arxiv_2607_03407.indepTravelTime_straight_eq`,
  `Papers.arxiv_2607_03407.indepTravelTime_straight_self`,
  `Papers.arxiv_2607_03407.indepTravelTime_constant_straight_le`.
- **Directional and tail derivative limits**:
  `Papers.arxiv_2607_03407.tendsto_indepTravelTime_straight_div_of_seg`,
  `Papers.arxiv_2607_03407.tendsto_indepTravelTime_straight_div`,
  `Papers.arxiv_2607_03407.tendsto_indepTravelTime_tail_div`.

## Source correspondence

Anchored to `SpringerJournal/revision_v1_nocolor_nocomments.tex`
(`arXiv:2607.03407v1`): time-independent travel-time integral, transport reparameterization,
constant-current straight-line optimality, and path-differentiation limits used in the
Hamilton-Jacobi derivation.

## Formalization Notes

None.
-/

public section

open InnerProductSpace ProbabilityTheory

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2607_03407

/-! ### 1. Time-independent travel time and basic properties -/

section IndepTravelTime

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- Travel time of a `Papers.arxiv_2607_03407.UnitSpeedPath` `γ` under a time-independent
current `vc₀` and maximum propulsion speed `sMax`:
`∫ s in 0..γ.len, (maxGroundSpeed (γ.angle s) (vc₀ (γ.curve s)) sMax)⁻¹`. -/
noncomputable def indepTravelTime (vc₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (γ : UnitSpeedPath Ω) : ℝ :=
  ∫ s in (0 : ℝ)..γ.len, (maxGroundSpeed (γ.angle s) (vc₀ (γ.curve s)) sMax)⁻¹

/-- Definitional unfolding of `Papers.arxiv_2607_03407.indepTravelTime`. -/
theorem indepTravelTime_def (vc₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (γ : UnitSpeedPath Ω) :
    indepTravelTime vc₀ sMax γ =
      ∫ s in (0 : ℝ)..γ.len, (maxGroundSpeed (γ.angle s) (vc₀ (γ.curve s)) sMax)⁻¹ := (rfl)

/-- Travel time along a zero-length trivial path vanishes. -/
@[simp, grind =]
theorem indepTravelTime_trivial
    (vc₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ Ω) :
    indepTravelTime vc₀ sMax (UnitSpeedPath.trivial x hx) = 0 := by
  rw [indepTravelTime_def, UnitSpeedPath.trivial_len, intervalIntegral.integral_same]

/-- Continuity of the reciprocal ground speed along a `UnitSpeedPath` away from its breakpoints
whenever the current field `v` is continuous on `Ω` and uniformly bounded below `sMax`. -/
theorem continuousAt_inv_maxGroundSpeed_comp (γ : UnitSpeedPath Ω)
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {sMax r s : ℝ} (hv_cont : ContinuousOn v Ω) (hr : r < sMax)
    (hv_bound : ∀ x ∈ Ω, ‖v x‖ ≤ r) (hs : s ∈ Ioo 0 γ.len \ (γ.breaks : Set ℝ)) :
    ContinuousAt (fun σ ↦ (maxGroundSpeed (γ.angle σ) (v (γ.curve σ)) sMax)⁻¹) s := by
  have hv_cw : ContinuousWithinAt (fun σ ↦ v (γ.curve σ)) (Icc 0 γ.len) s :=
    (hv_cont (γ.curve s) (γ.mem_domain s (Ioo_subset_Icc_self hs.1))).comp
      (γ.continuousOn_curve s (Ioo_subset_Icc_self hs.1)) fun σ hσ ↦ γ.mem_domain σ hσ
  have hspd_pos : 0 < maxGroundSpeed (γ.angle s) (v (γ.curve s)) sMax :=
    maxGroundSpeed_pos_of_norm_lt _
      ((hv_bound _ (γ.mem_domain s (Ioo_subset_Icc_self hs.1))).trans_lt hr)
  exact ((continuous_maxGroundSpeed sMax).continuousAt.comp
    ((γ.continuousAt_angle_off_breaks s hs).prodMk
      (hv_cw.continuousAt (Icc_mem_nhds hs.1.1 hs.1.2)))).inv₀ hspd_pos.ne'

private lemma intervalIntegrable_mono_Icc {f : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) :
    IntervalIntegrable f volume c d :=
  hf.mono_set (by rw [uIcc_of_le hab]; exact uIcc_subset_Icc hc hd)

private lemma continuousOn_integral_of_intervalIntegrable {f : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : IntervalIntegrable f volume 0 b) :
    ContinuousOn (fun s ↦ ∫ σ in (0 : ℝ)..s, f σ) (Icc 0 b) := by
  have hint : IntegrableOn f (uIcc 0 b) := by
    rw [uIcc_of_le hb]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mp hf
  have h := intervalIntegral.continuousOn_primitive_interval hint
  rwa [uIcc_of_le hb] at h

/-- Interval integrability of `(maxGroundSpeed (γ.angle s) (vc₀ (γ.curve s)) sMax)⁻¹` along a
`UnitSpeedPath` `γ` when `vc₀` is continuous on `Ω` and uniformly bounded below `sMax`. -/
theorem intervalIntegrable_inv_maxGroundSpeed
    {vc₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {sMax r : ℝ}
    (γ : UnitSpeedPath Ω) (hvc_cont : ContinuousOn vc₀ Ω)
    (hr : r < sMax) (hvc_bound : ∀ x ∈ Ω, ‖vc₀ x‖ ≤ r) :
    IntervalIntegrable
      (fun s ↦ (maxGroundSpeed (γ.angle s) (vc₀ (γ.curve s)) sMax)⁻¹) volume 0 γ.len := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le γ.len_nonneg]
  have hmeas := UnitSpeedPath.aestronglyMeasurable_of_continuousAt_off_finset
    γ.breaks fun s hs ↦ continuousAt_inv_maxGroundSpeed_comp γ hvc_cont hr hvc_bound hs
  refine (integrableOn_const (C := (sMax - r)⁻¹) (hs := measure_Icc_lt_top.ne)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hb := inv_maxGroundSpeed_bounds (θ := γ.angle s) hr (hvc_bound _ (γ.mem_domain s hs))
  rw [Real.norm_of_nonneg (inv_pos.mpr hb.2.1 |>.le.trans hb.2.2.1)]
  exact hb.2.2.2

/-- Nonnegativity of `Papers.arxiv_2607_03407.indepTravelTime` when `‖vc₀ x‖ < sMax` on `Ω`. -/
theorem indepTravelTime_nonneg {vc₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {sMax : ℝ} (γ : UnitSpeedPath Ω) (hvc : ∀ x ∈ Ω, ‖vc₀ x‖ < sMax) :
    0 ≤ indepTravelTime vc₀ sMax γ := by
  rw [indepTravelTime_def]
  exact intervalIntegral.integral_nonneg γ.len_nonneg fun s hs ↦ inv_nonneg.mpr
    (maxGroundSpeed_pos_of_norm_lt (γ.angle s) (hvc (γ.curve s) (γ.mem_domain s hs))).le

private lemma integral_inv_maxGroundSpeed_bounds {γ : UnitSpeedPath Ω}
    {g : ℝ → EuclideanSpace ℝ (Fin 2)} {sMax r : ℝ}
    (hr : r < sMax) (hg : ∀ s ∈ Icc 0 γ.len, ‖g s‖ ≤ r)
    (hint : IntervalIntegrable
      (fun s ↦ (maxGroundSpeed (γ.angle s) (g s) sMax)⁻¹) volume 0 γ.len) :
    γ.len / (sMax + r) ≤
        ∫ s in (0 : ℝ)..γ.len, (maxGroundSpeed (γ.angle s) (g s) sMax)⁻¹ ∧
      ∫ s in (0 : ℝ)..γ.len, (maxGroundSpeed (γ.angle s) (g s) sMax)⁻¹ ≤
        γ.len / (sMax - r) :=
  ⟨by simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← div_eq_mul_inv] using
      intervalIntegral.integral_mono_on γ.len_nonneg intervalIntegrable_const hint
        fun s hs ↦ (inv_maxGroundSpeed_bounds hr (hg s hs)).2.2.1,
    by simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← div_eq_mul_inv] using
      intervalIntegral.integral_mono_on γ.len_nonneg hint intervalIntegrable_const
        fun s hs ↦ (inv_maxGroundSpeed_bounds hr (hg s hs)).2.2.2⟩

/-- Two-sided uniform travel-time bounds:
`γ.len / (sMax + r) ≤ indepTravelTime vc₀ sMax γ ≤ γ.len / (sMax - r)`. -/
theorem indepTravelTime_bounds {vc₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {sMax r : ℝ} (γ : UnitSpeedPath Ω) (hvc_cont : ContinuousOn vc₀ Ω)
    (hr : r < sMax) (hvc_bound : ∀ x ∈ Ω, ‖vc₀ x‖ ≤ r) :
    γ.len / (sMax + r) ≤ indepTravelTime vc₀ sMax γ ∧
      indepTravelTime vc₀ sMax γ ≤ γ.len / (sMax - r) :=
  integral_inv_maxGroundSpeed_bounds hr (fun s hs ↦ hvc_bound _ (γ.mem_domain s hs))
    (intervalIntegrable_inv_maxGroundSpeed γ hvc_cont hr hvc_bound)

/-- Additivity of `Papers.arxiv_2607_03407.indepTravelTime` under path concatenation. -/
theorem indepTravelTime_concat {vc₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {sMax r : ℝ} (γ₁ γ₂ : UnitSpeedPath Ω) (hjoin : γ₁.curve γ₁.len = γ₂.curve 0)
    (hvc_cont : ContinuousOn vc₀ Ω) (hr : r < sMax) (hvc_bound : ∀ x ∈ Ω, ‖vc₀ x‖ ≤ r) :
    indepTravelTime vc₀ sMax (γ₁.concat γ₂ hjoin) =
      indepTravelTime vc₀ sMax γ₁ + indepTravelTime vc₀ sMax γ₂ := by
  let γ := γ₁.concat γ₂ hjoin
  let f : ℝ → ℝ := fun s ↦ (maxGroundSpeed (γ.angle s) (vc₀ (γ.curve s)) sMax)⁻¹
  have hint := intervalIntegrable_inv_maxGroundSpeed γ hvc_cont hr hvc_bound
  have hcat_len : γ.len = γ₁.len + γ₂.len := UnitSpeedPath.concat_len γ₁ γ₂ hjoin
  have hmid : γ₁.len ∈ Icc 0 γ.len := by
    rw [hcat_len]
    exact ⟨γ₁.len_nonneg, le_add_of_nonneg_right γ₂.len_nonneg⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_mono_Icc γ.len_nonneg hint (left_mem_Icc.mpr γ.len_nonneg) hmid)
    (intervalIntegrable_mono_Icc γ.len_nonneg hint hmid (right_mem_Icc.mpr γ.len_nonneg))
  change ∫ s in (0 : ℝ)..γ.len, f s = indepTravelTime vc₀ sMax γ₁ + indepTravelTime vc₀ sMax γ₂
  rw [← hsplit]; congr 1
  · rw [indepTravelTime_def]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le γ₁.len_nonneg] at hs
    simp only [UnitSpeedPath.concat_angle_left γ₁ γ₂ hjoin hs.2,
      UnitSpeedPath.concat_curve_left γ₁ γ₂ hjoin hs.2, γ]
  · rw [indepTravelTime_def]
    have hshift : ∫ s in γ₁.len..γ.len, f s =
        ∫ σ in (0 : ℝ)..γ₂.len, f (γ₁.len + σ) := by
      rw [hcat_len]
      simpa only [add_zero] using
        (intervalIntegral.integral_comp_add_left f γ₁.len (a := 0) (b := γ₂.len)).symm
    rw [hshift]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun σ hσ ↦ ?_)
    rw [uIoc_of_le γ₂.len_nonneg] at hσ
    simp only [f, γ,
      UnitSpeedPath.concat_angle_right γ₁ γ₂ hjoin (lt_add_of_pos_right γ₁.len hσ.1),
      UnitSpeedPath.concat_curve_add γ₁ γ₂ hjoin hσ.1.le, add_sub_cancel_left]

/-- Prefix truncation formula for `Papers.arxiv_2607_03407.indepTravelTime`. -/
theorem indepTravelTime_take (vc₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (γ : UnitSpeedPath Ω) (t : ℝ) (ht₀ : 0 ≤ t) (htlen : t ≤ γ.len) :
    indepTravelTime vc₀ sMax (γ.take t ht₀ htlen) =
      ∫ s in (0 : ℝ)..t, (maxGroundSpeed (γ.angle s) (vc₀ (γ.curve s)) sMax)⁻¹ := by
  rw [indepTravelTime_def, UnitSpeedPath.take_len]
  simp only [UnitSpeedPath.take_angle, UnitSpeedPath.take_curve]

end IndepTravelTime

/-! ### 2. Trajectory realization -/

section TrajectoryRealization

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- Reparameterization of a smooth (`breaks = ∅`) positive-length `UnitSpeedPath` `γ` by its
cumulative travel-time function `τ(s) = ∫ σ in 0..s, (maxGroundSpeed ... sMax)⁻¹` yields a
trajectory `y` and heading control `θ` satisfying `IsControlDirectionTrajOn`,
`IsUUVTransportOn` via `optPropulsion`, `y (indepTravelTime vc₀ sMax γ) = γ.curve γ.len`, and
`y t ∈ Ω` on `[0, indepTravelTime vc₀ sMax γ]`. -/
theorem exists_transport_of_indepTravelTime
    {vc₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {sMax r : ℝ}
    (γ : UnitSpeedPath Ω) (hbreaks : γ.breaks = ∅) (hlen : 0 < γ.len)
    (hvc_cont : ContinuousOn vc₀ Ω) (hr : r < sMax) (hvc_bound : ∀ x ∈ Ω, ‖vc₀ x‖ ≤ r) :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin 2), ∃ θ : ℝ → ℝ,
      IsControlDirectionTrajOn (fun x _ ↦ vc₀ x) sMax (γ.curve 0)
        (indepTravelTime vc₀ sMax γ) y θ ∧
      IsUUVTransportOn (fun x _ ↦ vc₀ x) sMax (γ.curve 0)
        (indepTravelTime vc₀ sMax γ) y
        (fun t ↦ optPropulsion (θ t) (vc₀ (y t)) sMax) ∧
      y (indepTravelTime vc₀ sMax γ) = γ.curve γ.len ∧
      (∀ t ∈ Icc 0 (indepTravelTime vc₀ sMax γ), y t ∈ Ω) := by
  let φ : ℝ → ℝ := fun s ↦ (maxGroundSpeed (γ.angle s) (vc₀ (γ.curve s)) sMax)⁻¹
  let τ : ℝ → ℝ := fun s ↦ ∫ σ in (0 : ℝ)..s, φ σ
  set Tf : ℝ := indepTravelTime vc₀ sMax γ
  have hr0 : 0 ≤ r :=
    (norm_nonneg _).trans (hvc_bound _ (γ.mem_domain 0 ⟨le_rfl, γ.len_nonneg⟩))
  have hadd_pos : 0 < sMax + r := by linarith
  have hφ_int := intervalIntegrable_inv_maxGroundSpeed γ hvc_cont hr hvc_bound
  have hTf_pos : 0 < Tf :=
    lt_of_lt_of_le (div_pos hlen hadd_pos) (indepTravelTime_bounds γ hvc_cont hr hvc_bound).1
  have hτ_cont : ContinuousOn τ (Icc 0 γ.len) :=
    continuousOn_integral_of_intervalIntegrable γ.len_nonneg hφ_int
  have hτ_zero : τ 0 = 0 := intervalIntegral.integral_same
  have hτ_len : τ γ.len = Tf := by simp only [Tf, indepTravelTime_def, τ, φ]
  have hτ_strict : StrictMonoOn τ (Icc 0 γ.len) := fun s₁ hs₁ s₂ hs₂ hs_lt ↦ by
    have hint1 :=
      intervalIntegrable_mono_Icc γ.len_nonneg hφ_int (left_mem_Icc.mpr γ.len_nonneg) hs₁
    have hint2 := intervalIntegrable_mono_Icc γ.len_nonneg hφ_int hs₁ hs₂
    have hdiff : τ s₂ - τ s₁ = ∫ σ in s₁..s₂, φ σ := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      dsimp only [τ]; linarith
    have hmono := intervalIntegral.integral_mono_on hs_lt.le intervalIntegrable_const hint2
      fun σ hσ ↦ (inv_maxGroundSpeed_bounds hr
        (hvc_bound _ (γ.mem_domain σ ⟨hs₁.1.trans hσ.1, hσ.2.trans hs₂.2⟩))).2.2.1
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith [mul_pos (sub_pos.mpr hs_lt) (inv_pos.mpr hadd_pos)]
  have hφ_cont_Ioo : ContinuousOn φ (Ioo 0 γ.len) := continuousOn_of_forall_continuousAt
    fun s hs ↦ continuousAt_inv_maxGroundSpeed_comp γ hvc_cont hr hvc_bound
      (by rw [hbreaks, Finset.coe_empty, Set.sdiff_empty]; exact hs)
  have hτ_deriv : ∀ s ∈ Ioo 0 γ.len, HasDerivAt τ (φ s) s := fun s hs ↦
    intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_mono_Icc γ.len_nonneg hφ_int (left_mem_Icc.mpr γ.len_nonneg)
        (Ioo_subset_Icc_self hs))
      (hφ_cont_Ioo.stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (hφ_cont_Ioo.continuousAt (Ioo_mem_nhds hs.1 hs.2))
  have himg_Icc : τ '' Icc 0 γ.len = Icc 0 Tf := by
    simpa only [hτ_zero, hτ_len] using
      hτ_cont.image_Icc_of_monotoneOn γ.len_nonneg hτ_strict.monotoneOn
  have hbij : Set.BijOn τ (Icc 0 γ.len) (Icc 0 Tf) :=
    ⟨fun s hs ↦ himg_Icc ▸ mem_image_of_mem τ hs, hτ_strict.injOn, fun t ht ↦ himg_Icc.symm ▸ ht⟩
  have : CompactSpace (Icc 0 γ.len) := isCompact_iff_compactSpace.mp isCompact_Icc
  have he_cont : Continuous (hbij.equiv τ) :=
    Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hτ_cont) _
  let he : Icc 0 γ.len ≃ₜ Icc 0 Tf := he_cont.homeoOfEquivCompactToT2
  let σ : ℝ → ℝ := IccExtend hTf_pos.le (fun t : Icc 0 Tf ↦ (he.symm t : ℝ))
  have hσ_cont : Continuous σ := (continuous_subtype_val.comp he.symm.continuous).Icc_extend'
  have hσ_mem : ∀ {t : ℝ}, t ∈ Icc 0 Tf → σ t ∈ Icc 0 γ.len := fun {t} ht ↦ by
    simp only [σ, IccExtend_of_mem hTf_pos.le _ ht]; exact (he.symm ⟨t, ht⟩).2
  have hτσ : ∀ {t : ℝ}, t ∈ Icc 0 Tf → τ (σ t) = t := fun {t} ht ↦ by
    simp only [σ, IccExtend_of_mem hTf_pos.le _ ht]
    exact congrArg Subtype.val (he.apply_symm_apply ⟨t, ht⟩)
  have hστ : ∀ {s : ℝ}, s ∈ Icc 0 γ.len → σ (τ s) = s := fun {s} hs ↦ by
    simp only [σ, IccExtend_of_mem hTf_pos.le _ (hbij.mapsTo hs)]
    exact congrArg Subtype.val (he.symm_apply_apply ⟨s, hs⟩)
  have hσ_Ioo : ∀ {t : ℝ}, t ∈ Ioo 0 Tf → σ t ∈ Ioo 0 γ.len := fun {t} ht ↦ by
    have hm := hσ_mem (Ioo_subset_Icc_self ht)
    refine ⟨hm.1.lt_of_ne' fun h0 ↦ ht.1.ne' ?_, hm.2.lt_of_ne fun hlen' ↦ ht.2.ne ?_⟩
    · rw [← hτσ (Ioo_subset_Icc_self ht), h0, hτ_zero]
    · rw [← hτσ (Ioo_subset_Icc_self ht), hlen', hτ_len]
  have hσ_deriv : ∀ {t : ℝ}, t ∈ Ioo 0 Tf →
      HasDerivAt σ (maxGroundSpeed (γ.angle (σ t)) (vc₀ (γ.curve (σ t))) sMax) t :=
    fun {t} ht ↦ by
      have hspd_pos : 0 < maxGroundSpeed (γ.angle (σ t)) (vc₀ (γ.curve (σ t))) sMax :=
        maxGroundSpeed_pos_of_norm_lt _
          ((hvc_bound _ (γ.mem_domain _ (Ioo_subset_Icc_self (hσ_Ioo ht)))).trans_lt hr)
      simpa only [φ, inv_inv] using (hτ_deriv (σ t) (hσ_Ioo ht)).of_local_left_inverse
        hσ_cont.continuousAt (inv_pos.mpr hspd_pos).ne'
        (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun u hu ↦
          hτσ (Ioo_subset_Icc_self hu))
  let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ γ.curve (σ t)
  let θ : ℝ → ℝ := fun t ↦ γ.angle (σ t)
  have hctrl : IsControlDirectionTrajOn (fun x _ ↦ vc₀ x) sMax (γ.curve 0) Tf y θ := by
    rw [isControlDirectionTrajOn_iff]
    refine ⟨hTf_pos, by simpa [y, hτ_zero] using congrArg γ.curve (hστ ⟨le_rfl, γ.len_nonneg⟩),
      γ.continuousOn_curve.comp hσ_cont.continuousOn fun t ht ↦ hσ_mem ht, fun t ht ↦ ?_⟩
    have hσ_off : σ t ∈ Ioo 0 γ.len \ (γ.breaks : Set ℝ) := by
      rw [hbreaks, Finset.coe_empty, Set.sdiff_empty]; exact hσ_Ioo ht
    simpa only [Function.comp_def, y, θ] using
      (γ.hasDerivAt_off_breaks (σ t) hσ_off).scomp t (hσ_deriv ht)
  exact ⟨y, θ, hctrl, isUUVTransportOn_optPropulsion_of_isControlDirectionTrajOn hctrl
    fun t ht ↦ (hvc_bound (y t) (γ.mem_domain (σ t) (hσ_mem ht))).trans hr.le,
    by simpa [y, hτ_len] using congrArg γ.curve (hστ ⟨γ.len_nonneg, le_rfl⟩),
    fun t ht ↦ γ.mem_domain (σ t) (hσ_mem ht)⟩

end TrajectoryRealization

/-! ### 3. Straight-line optimality in constant subcritical currents -/

section ConstantCurrentOptimality

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- Closed-form travel time along a straight segment in a constant current `v₀`:
`‖x₁ - x₀‖ / maxGroundSpeed (UnitSpeedPath.straightAngle x₀ x₁) v₀ sMax`. -/
theorem indepTravelTime_straight_eq (v₀ : EuclideanSpace ℝ (Fin 2)) (sMax : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin 2)) (hseg : segment ℝ x₀ x₁ ⊆ Ω) :
    indepTravelTime (fun _ ↦ v₀) sMax (UnitSpeedPath.straight x₀ x₁ hseg) =
      ‖x₁ - x₀‖ / maxGroundSpeed (UnitSpeedPath.straightAngle x₀ x₁) v₀ sMax := by
  rw [indepTravelTime_def, UnitSpeedPath.straight_len]
  simp only [UnitSpeedPath.straight_angle, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero, div_eq_mul_inv]

/-- Travel time along a zero-length straight segment `(x₀, x₀)` in a constant current is `0`. -/
theorem indepTravelTime_straight_self (v₀ : EuclideanSpace ℝ (Fin 2)) (sMax : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (hseg : segment ℝ x₀ x₀ ⊆ Ω) :
    indepTravelTime (fun _ ↦ v₀) sMax (UnitSpeedPath.straight x₀ x₀ hseg) = 0 := by
  simp [indepTravelTime_straight_eq]

/-- Straight-line optimality for arbitrary piecewise-$C^1$ paths in any subcritical constant
current `‖v₀‖ < sMax`: the straight segment from `x₀` to `x₁` minimizes
`Papers.arxiv_2607_03407.indepTravelTime` among all paths `γ : UnitSpeedPath Ω` connecting `x₀`
to `x₁`. -/
theorem indepTravelTime_constant_straight_le
    {v₀ : EuclideanSpace ℝ (Fin 2)} {sMax : ℝ} (hv₀ : ‖v₀‖ < sMax)
    {x₀ x₁ : EuclideanSpace ℝ (Fin 2)} (hseg : segment ℝ x₀ x₁ ⊆ Ω)
    (γ : UnitSpeedPath Ω) (hγ₀ : γ.curve 0 = x₀) (hγ₁ : γ.curve γ.len = x₁) :
    indepTravelTime (fun _ ↦ v₀) sMax (UnitSpeedPath.straight x₀ x₁ hseg) ≤
      indepTravelTime (fun _ ↦ v₀) sMax γ := by
  by_cases hx : x₁ = x₀
  · subst hx
    rw [indepTravelTime_straight_self]
    exact indepTravelTime_nonneg γ fun _ _ ↦ hv₀
  · let θ₀ := UnitSpeedPath.straightAngle x₀ x₁
    let w := optPropulsion θ₀ v₀ sMax
    have hperp_lt : ⟪v₀, polarTanVec θ₀⟫_ℝ ^ 2 < sMax ^ 2 := lt_of_le_of_lt
      (by
        linarith [sq_nonneg ⟪v₀, polarUnitVec θ₀⟫_ℝ,
          inner_polarUnitVec_sq_add_polarTanVec_sq v₀ θ₀])
      (sq_lt_sq' (by linarith [norm_nonneg v₀]) hv₀)
    have hrad_pos : 0 < Real.sqrt (sMax ^ 2 - ⟪v₀, polarTanVec θ₀⟫_ℝ ^ 2) :=
      Real.sqrt_pos.mpr (sub_pos.mpr hperp_lt)
    have hw_unit : ⟪w, polarUnitVec θ₀⟫_ℝ = Real.sqrt (sMax ^ 2 - ⟪v₀, polarTanVec θ₀⟫_ℝ ^ 2) := by
      simp only [w, optPropulsion_apply, inner_sub_left, inner_smul_left, conj_trivial,
        real_inner_self_eq_norm_sq, norm_polarUnitVec, one_pow, mul_one,
        inner_polarTanVec_polarUnitVec, mul_zero, sub_zero]
    have hw_unit_pos : 0 < ⟪w, polarUnitVec θ₀⟫_ℝ := hw_unit.symm ▸ hrad_pos
    have hm₀_pos : 0 < maxGroundSpeed θ₀ v₀ sMax := maxGroundSpeed_pos_of_norm_lt θ₀ hv₀
    let D : ℝ := maxGroundSpeed θ₀ v₀ sMax * ⟪w, polarUnitVec θ₀⟫_ℝ
    have hD_pos : 0 < D := mul_pos hm₀_pos hw_unit_pos
    have hw_norm : ‖w‖ = sMax := norm_optPropulsion_eq θ₀ hv₀
    have hD_eq : D = sMax ^ 2 + ⟪w, v₀⟫_ℝ := by
      have hadd := optPropulsion_add_current θ₀ v₀ sMax
      have h_in := congrArg (fun z ↦ ⟪w, z⟫_ℝ) hadd
      simp only [w, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
        hw_norm] at h_in
      simpa only [D] using h_in.symm
    let c : EuclideanSpace ℝ (Fin 2) := D⁻¹ • w
    have h_pt : ∀ θ : ℝ, ⟪c, polarUnitVec θ⟫_ℝ ≤ (maxGroundSpeed θ v₀ sMax)⁻¹ := fun θ ↦ by
      have hm_pos : 0 < maxGroundSpeed θ v₀ sMax := maxGroundSpeed_pos_of_norm_lt θ hv₀
      have h_in := congrArg (fun z ↦ ⟪w, z⟫_ℝ) (optPropulsion_add_current θ v₀ sMax)
      simp only [inner_add_right, inner_smul_right] at h_in
      have hcs : ⟪w, optPropulsion θ v₀ sMax⟫_ℝ ≤ sMax ^ 2 := by
        have h1 := real_inner_le_norm w (optPropulsion θ v₀ sMax)
        rwa [hw_norm, norm_optPropulsion_eq θ hv₀, ← sq] at h1
      have hmul_le : maxGroundSpeed θ v₀ sMax * ⟪w, polarUnitVec θ⟫_ℝ ≤ D := by
        rw [hD_eq, ← h_in]; linarith [hcs]
      rw [show ⟪c, polarUnitVec θ⟫_ℝ = D⁻¹ * ⟪w, polarUnitVec θ⟫_ℝ by
        simp only [c, inner_smul_left, conj_trivial]]
      refine le_of_mul_le_mul_right ?_ (mul_pos hm_pos hD_pos)
      calc
        D⁻¹ * ⟪w, polarUnitVec θ⟫_ℝ * (maxGroundSpeed θ v₀ sMax * D)
            = (D⁻¹ * D) * (maxGroundSpeed θ v₀ sMax * ⟪w, polarUnitVec θ⟫_ℝ) := by ring
        _ = maxGroundSpeed θ v₀ sMax * ⟪w, polarUnitVec θ⟫_ℝ := by
            rw [inv_mul_cancel₀ hD_pos.ne', one_mul]
        _ ≤ D := hmul_le
        _ = (maxGroundSpeed θ v₀ sMax)⁻¹ * (maxGroundSpeed θ v₀ sMax * D) := by
            rw [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
    have h_int_left : IntervalIntegrable (fun s ↦ ⟪c, polarUnitVec (γ.angle s)⟫_ℝ) volume 0 γ.len :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le γ.len_nonneg).mpr
        ((innerSL ℝ c).integrable_comp
          ((intervalIntegrable_iff_integrableOn_Icc_of_le γ.len_nonneg).mp
            γ.intervalIntegrable_polarUnitVec))
    have h_int_right : IntervalIntegrable
        (fun s ↦ (maxGroundSpeed (γ.angle s) v₀ sMax)⁻¹) volume 0 γ.len :=
      intervalIntegrable_inv_maxGroundSpeed γ continuousOn_const hv₀ fun _ _ ↦ le_rfl
    have h_int_mono := intervalIntegral.integral_mono_on γ.len_nonneg h_int_left h_int_right
      fun s _ ↦ h_pt (γ.angle s)
    have h_int_eval : ∫ s in (0 : ℝ)..γ.len, ⟪c, polarUnitVec (γ.angle s)⟫_ℝ =
        ‖x₁ - x₀‖ / maxGroundSpeed θ₀ v₀ sMax := by
      have hcomm := (innerSL ℝ c).intervalIntegral_comp_comm γ.intervalIntegrable_polarUnitVec
      simp only [innerSL_apply_apply] at hcomm
      rw [hcomm, γ.integral_polarUnitVec_eq_sub, hγ₀, hγ₁]
      have hdiff : x₁ - x₀ = ‖x₁ - x₀‖ • polarUnitVec θ₀ := by
        have hnorm_ne : ‖x₁ - x₀‖ ≠ 0 := (norm_pos_iff.mpr (sub_ne_zero.mpr hx)).ne'
        rw [UnitSpeedPath.polarUnitVec_straightAngle hx, smul_smul, mul_inv_cancel₀ hnorm_ne,
          one_smul]
      nth_rw 1 [hdiff]
      rw [inner_smul_left, inner_smul_right, conj_trivial]
      calc
        D⁻¹ * (‖x₁ - x₀‖ * ⟪w, polarUnitVec θ₀⟫_ℝ)
            = ‖x₁ - x₀‖ * (maxGroundSpeed θ₀ v₀ sMax)⁻¹ *
                (⟪w, polarUnitVec θ₀⟫_ℝ * (⟪w, polarUnitVec θ₀⟫_ℝ)⁻¹) := by
              simp only [D, mul_inv]; ring
        _ = ‖x₁ - x₀‖ / maxGroundSpeed θ₀ v₀ sMax := by
              rw [mul_inv_cancel₀ hw_unit_pos.ne', mul_one, div_eq_mul_inv]
    rw [indepTravelTime_straight_eq, ← h_int_eval]
    exact h_int_mono

end ConstantCurrentOptimality

/-! ### 4. Directional and tail derivative limits -/

section DerivativeLimits

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- Directional derivative limit of `Papers.arxiv_2607_03407.indepTravelTime` along straight
segments `x - δ • polarUnitVec θ ↦ x` as `δ → 0+`, given an explicit segment family on `(0, δ₀]`. -/
theorem tendsto_indepTravelTime_straight_div_of_seg
    {vc₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {sMax r δ₀ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (θ : ℝ) (hδ₀ : 0 < δ₀)
    (hseg : ∀ δ ∈ Ioc 0 δ₀, segment ℝ (x - δ • polarUnitVec θ) x ⊆ Ω)
    (hvc_cont : ContinuousOn vc₀ Ω) (hr : r < sMax) (hvc_bound : ∀ y ∈ Ω, ‖vc₀ y‖ ≤ r) :
    Filter.Tendsto (fun δ : ℝ ↦
      if h : δ ∈ Ioc 0 δ₀ then
        indepTravelTime vc₀ sMax (UnitSpeedPath.straight (x - δ • polarUnitVec θ) x (hseg δ h)) / δ
      else 0) (𝓝[>] 0) (𝓝 (maxGroundSpeed θ (vc₀ x) sMax)⁻¹) := by
  have hx : x ∈ Ω := hseg δ₀ ⟨hδ₀, le_rfl⟩ (right_mem_segment ℝ _ x)
  let L : ℝ := (maxGroundSpeed θ (vc₀ x) sMax)⁻¹
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ (maxGroundSpeed θ v sMax)⁻¹
  have hm_pos : 0 < maxGroundSpeed θ (vc₀ x) sMax :=
    maxGroundSpeed_pos_of_norm_lt θ ((hvc_bound x hx).trans_lt hr)
  have hg_cont : ContinuousAt g (vc₀ x) :=
    ((continuous_maxGroundSpeed sMax).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).inv₀ hm_pos.ne'
  have hcomp_cwa : ContinuousWithinAt (fun y ↦ g (vc₀ y)) Ω x :=
    hg_cont.comp_continuousWithinAt (hvc_cont x hx)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨η, hη, hη_bound⟩ := Metric.continuousWithinAt_iff.mp hcomp_cwa (ε / 2) (half_pos hε)
  refine ⟨min δ₀ η, lt_min hδ₀ hη, fun δ hδ_gt hδ_lt ↦ ?_⟩
  simp only [Real.dist_eq, sub_zero] at hδ_lt
  rw [abs_of_pos hδ_gt] at hδ_lt
  have hmem : δ ∈ Ioc 0 δ₀ := ⟨hδ_gt, hδ_lt.le.trans (min_le_left _ _)⟩
  have hδ_eta : δ < η := lt_of_lt_of_le hδ_lt (min_le_right _ _)
  split_ifs
  let γ := UnitSpeedPath.straight (x - δ • polarUnitVec θ) x (hseg δ hmem)
  have hγ_len : γ.len = δ := UnitSpeedPath.straight_sub_smul_len x θ hδ_gt.le (hseg δ hmem)
  have hint : IntervalIntegrable
      (fun s ↦ (maxGroundSpeed (γ.angle s) (vc₀ (γ.curve s)) sMax)⁻¹) volume 0 δ := by
    simpa only [hγ_len] using intervalIntegrable_inv_maxGroundSpeed γ hvc_cont hr hvc_bound
  have h_pt : ∀ s ∈ Icc 0 δ,
      |(maxGroundSpeed (γ.angle s) (vc₀ (γ.curve s)) sMax)⁻¹ - L| < ε / 2 := fun s hs ↦ by
    have hspd_eq : maxGroundSpeed (γ.angle s) (vc₀ (γ.curve s)) sMax =
        maxGroundSpeed θ (vc₀ (γ.curve s)) sMax := by
      apply maxGroundSpeed_eq_of_polarUnitVec_eq
      rw [UnitSpeedPath.straight_angle]
      exact UnitSpeedPath.straightAngle_sub_smul_polarUnitVec x θ hδ_gt
    rw [hspd_eq]
    have hdist : dist (γ.curve s) x < η := by
      rw [UnitSpeedPath.straight_sub_smul_curve x θ hδ_gt (hseg δ hmem) s, dist_eq_norm,
        sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2),
        norm_polarUnitVec, mul_one]
      linarith [hs.1, hδ_eta]
    have hdom : γ.curve s ∈ Ω := γ.mem_domain s (by simpa only [hγ_len] using hs)
    simpa only [Real.dist_eq, g, L] using hη_bound hdom hdist
  have hlo : δ * (L - ε / 2) ≤ indepTravelTime vc₀ sMax γ := by
    have hm := intervalIntegral.integral_mono_on hδ_gt.le
      (intervalIntegrable_const (c := L - ε / 2)) hint
      fun s hs ↦ by linarith [(abs_lt.mp (h_pt s hs)).1]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
    rwa [indepTravelTime_def, hγ_len]
  have hhi : indepTravelTime vc₀ sMax γ ≤ δ * (L + ε / 2) := by
    have hm := intervalIntegral.integral_mono_on hδ_gt.le hint
      (intervalIntegrable_const (c := L + ε / 2))
      fun s hs ↦ by linarith [(abs_lt.mp (h_pt s hs)).2]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
    rwa [indepTravelTime_def, hγ_len]
  have hdiv_lo : L - ε / 2 ≤ indepTravelTime vc₀ sMax γ / δ := by
    rw [le_div_iff₀ hδ_gt]; linarith
  have hdiv_hi : indepTravelTime vc₀ sMax γ / δ ≤ L + ε / 2 := by
    rw [div_le_iff₀ hδ_gt]; linarith
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith, by linarith⟩) (half_lt_self hε)

/-- Directional derivative limit of `Papers.arxiv_2607_03407.indepTravelTime` along straight
segments `x - δ • polarUnitVec θ ↦ x` as `δ → 0+` when `Ω ∈ 𝓝 x`. -/
theorem tendsto_indepTravelTime_straight_div
    {vc₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {sMax r : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (θ : ℝ)
    (hΩ : Ω ∈ 𝓝 x) (hvc_cont : ContinuousOn vc₀ Ω)
    (hr : r < sMax) (hvc_bound : ∀ y ∈ Ω, ‖vc₀ y‖ ≤ r) :
    ∃ δ₀ > 0, ∃ hseg : ∀ δ ∈ Ioc 0 δ₀, segment ℝ (x - δ • polarUnitVec θ) x ⊆ Ω,
      Filter.Tendsto (fun δ : ℝ ↦
        if h : δ ∈ Ioc 0 δ₀ then
          indepTravelTime vc₀ sMax
            (UnitSpeedPath.straight (x - δ • polarUnitVec θ) x (hseg δ h)) / δ
        else 0) (𝓝[>] 0) (𝓝 (maxGroundSpeed θ (vc₀ x) sMax)⁻¹) := by
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhds_iff.mp hΩ
  have hx : x ∈ Metric.ball x δ₁ := Metric.mem_ball_self hδ₁
  have hseg : ∀ δ ∈ Ioc 0 (δ₁ / 2), segment ℝ (x - δ • polarUnitVec θ) x ⊆ Ω := fun δ hδ ↦ by
    refine ((convex_ball x δ₁).segment_subset ?_ hx).trans hball
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hδ.1.le, norm_polarUnitVec, mul_one]
    linarith [hδ.2, hδ₁]
  exact ⟨δ₁ / 2, half_pos hδ₁, hseg,
    tendsto_indepTravelTime_straight_div_of_seg θ (half_pos hδ₁) hseg hvc_cont hr hvc_bound⟩

/-- Left derivative of `Papers.arxiv_2607_03407.indepTravelTime` along a positive-length
`UnitSpeedPath` `γ` at `γ.len` when `γ.angle` approaches `θ_star` from the left. -/
theorem tendsto_indepTravelTime_tail_div
    {vc₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {sMax r θ_star : ℝ} (γ : UnitSpeedPath Ω) (hlen : 0 < γ.len)
    (hvc_cont : ContinuousOn vc₀ Ω) (hr : r < sMax) (hvc_bound : ∀ y ∈ Ω, ‖vc₀ y‖ ≤ r)
    (hθ : Filter.Tendsto γ.angle (𝓝[<] γ.len) (𝓝 θ_star)) :
    Filter.Tendsto (fun s : ℝ ↦
      if hs : s ∈ Icc 0 γ.len then
        (indepTravelTime vc₀ sMax γ -
          indepTravelTime vc₀ sMax (γ.take s hs.1 hs.2)) / (γ.len - s)
      else 0) (𝓝[<] γ.len) (𝓝 (maxGroundSpeed θ_star (vc₀ (γ.curve γ.len)) sMax)⁻¹) := by
  let φ : ℝ → ℝ := fun σ ↦ (maxGroundSpeed (γ.angle σ) (vc₀ (γ.curve σ)) sMax)⁻¹
  let L : ℝ := (maxGroundSpeed θ_star (vc₀ (γ.curve γ.len)) sMax)⁻¹
  have hφ_int : IntervalIntegrable φ volume 0 γ.len :=
    intervalIntegrable_inv_maxGroundSpeed γ hvc_cont hr hvc_bound
  have hcurve_tendsto : Filter.Tendsto γ.curve (𝓝[<] γ.len) (𝓝 (γ.curve γ.len)) :=
    (γ.continuousOn_curve γ.len ⟨hlen.le, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hlen) Ioo_subset_Icc_self))
  have hcurve_within : Filter.Tendsto γ.curve (𝓝[<] γ.len) (𝓝[Ω] (γ.curve γ.len)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ.curve hcurve_tendsto
      (Filter.mem_of_superset (Ioo_mem_nhdsLT hlen) fun σ hσ ↦
        γ.mem_domain σ (Ioo_subset_Icc_self hσ))
  have hvc_tendsto : Filter.Tendsto (fun σ ↦ vc₀ (γ.curve σ)) (𝓝[<] γ.len)
      (𝓝 (vc₀ (γ.curve γ.len))) :=
    (hvc_cont (γ.curve γ.len) (γ.mem_domain γ.len ⟨hlen.le, le_rfl⟩)).tendsto.comp hcurve_within
  have hm_pos : 0 < maxGroundSpeed θ_star (vc₀ (γ.curve γ.len)) sMax :=
    maxGroundSpeed_pos_of_norm_lt θ_star
      ((hvc_bound _ (γ.mem_domain γ.len ⟨hlen.le, le_rfl⟩)).trans_lt hr)
  have hg_cont : ContinuousAt
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (maxGroundSpeed p.1 p.2 sMax)⁻¹)
      (θ_star, vc₀ (γ.curve γ.len)) :=
    ((continuous_maxGroundSpeed sMax).continuousAt).inv₀ hm_pos.ne'
  have hφ_tendsto : Filter.Tendsto φ (𝓝[<] γ.len) (𝓝 L) :=
    hg_cont.tendsto.comp (hθ.prodMk_nhds hvc_tendsto)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s₀, hs₀_lt, hs₀_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (Filter.inter_mem (Ioo_mem_nhdsLT hlen) (hφ_tendsto (Metric.ball_mem_nhds L (half_pos hε))))
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨Ioo s₀ γ.len, Ioo_mem_nhdsLT hs₀_lt, fun s hs ↦ ?_⟩
  have hs_Ioo0 : s ∈ Ioo 0 γ.len := (hs₀_sub hs).1
  have hs_Icc : s ∈ Icc 0 γ.len := Ioo_subset_Icc_self hs_Ioo0
  split_ifs
  have hint1 : IntervalIntegrable φ volume 0 s :=
    intervalIntegrable_mono_Icc γ.len_nonneg hφ_int (left_mem_Icc.mpr γ.len_nonneg) hs_Icc
  have hint2 : IntervalIntegrable φ volume s γ.len :=
    intervalIntegrable_mono_Icc γ.len_nonneg hφ_int hs_Icc (right_mem_Icc.mpr γ.len_nonneg)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hsub_eq :
      indepTravelTime vc₀ sMax γ - indepTravelTime vc₀ sMax (γ.take s hs_Icc.1 hs_Icc.2) =
        ∫ σ in s..γ.len, φ σ := by
    rw [indepTravelTime_def, indepTravelTime_take, ← hsplit]
    ring
  let φ' : ℝ → ℝ := fun σ ↦ if σ = γ.len then L else φ σ
  have h_ae : ∀ᵐ σ ∂volume, σ ≠ γ.len := by
    rw [MeasureTheory.ae_iff]
    simp [MeasureTheory.measure_singleton]
  have h_ae_eq : ∀ᵐ σ ∂volume, φ σ = φ' σ :=
    h_ae.mono fun σ hne ↦ by simp only [φ', ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  have h_int_eq : ∫ σ in s..γ.len, φ σ = ∫ σ in s..γ.len, φ' σ :=
    intervalIntegral.integral_congr_ae
      (h_ae.mono fun σ hne _ ↦ by simp only [φ', ite_eq_right_iff.mpr fun h ↦ absurd h hne])
  have hint2' : IntervalIntegrable φ' volume s γ.len := hint2.congr_ae (ae_restrict_of_ae h_ae_eq)
  have h_pt : ∀ σ ∈ Icc s γ.len, |φ' σ - L| ≤ ε / 2 := fun σ hσ ↦ by
    by_cases hσ_eq : σ = γ.len
    · simp only [φ', ite_eq_left_iff.mpr fun h ↦ absurd hσ_eq h, sub_self, abs_zero]
      exact (half_pos hε).le
    · have hσ_Ioo : σ ∈ Ioo s₀ γ.len := ⟨hs.1.trans_le hσ.1, lt_of_le_of_ne hσ.2 hσ_eq⟩
      have hdist := (hs₀_sub hσ_Ioo).2
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hdist
      simp only [φ', ite_eq_right_iff.mpr fun h ↦ absurd h hσ_eq]
      exact hdist.le
  have h_len_pos : 0 < γ.len - s := sub_pos.mpr hs.2
  have hlo : (γ.len - s) * (L - ε / 2) ≤ ∫ σ in s..γ.len, φ' σ := by
    have hm := intervalIntegral.integral_mono_on hs.2.le
      (intervalIntegrable_const (c := L - ε / 2)) hint2'
      fun σ hσ ↦ by linarith [(abs_le.mp (h_pt σ hσ)).1]
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hm
  have hhi : ∫ σ in s..γ.len, φ' σ ≤ (γ.len - s) * (L + ε / 2) := by
    have hm := intervalIntegral.integral_mono_on hs.2.le hint2'
      (intervalIntegrable_const (c := L + ε / 2))
      fun σ hσ ↦ by linarith [(abs_le.mp (h_pt σ hσ)).2]
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hm
  rw [hsub_eq, h_int_eq]
  have hdiv_lo : L - ε / 2 ≤ (∫ σ in s..γ.len, φ' σ) / (γ.len - s) := by
    rw [le_div_iff₀ h_len_pos]; linarith
  have hdiv_hi : (∫ σ in s..γ.len, φ' σ) / (γ.len - s) ≤ L + ε / 2 := by
    rw [div_le_iff₀ h_len_pos]; linarith
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith, by linarith⟩) (half_lt_self hε)

end DerivativeLimits

end Papers.arxiv_2607_03407
