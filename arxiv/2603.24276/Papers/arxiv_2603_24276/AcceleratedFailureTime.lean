module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xijia Liu, "Rethinking Individual Risk and
   Aggregation in Survival Analysis: A Latent Mechanism Framework", arXiv:2603.24276 (v1),
   https://arxiv.org/abs/2603.24276. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2603_24276.Representation

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mechanism-Based Generative Structure of Accelerated Failure Time Models

Formalization of Section 4.3 and Appendix D of Xijia Liu, `arXiv:2603.24276v1`: accelerated
failure time (AFT) models as time-scaling compressions onto a single reference hazard orbit,
multiplicative event-time factorization `T | X = x =_d a(x) U T₀`, logarithmic error law
`ε = log T₀`, and an explicit log-linear exponential-reference AFT instantiation.

## Main declarations
- `Papers.arxiv_2603_24276.referenceCumHazard`, `Papers.arxiv_2603_24276.referenceSurvival`,
  `Papers.arxiv_2603_24276.aftScaleHazard`, `Papers.arxiv_2603_24276.aftHazardOrbit`,
  `Papers.arxiv_2603_24276.aftMechanism`: reference cumulative hazard `H₀`, survival `S₀`,
  time-scaled hazard `c⁻¹ h₀(t / c)`, scaling orbit, and AFT mechanism `Θ = (X, U)`.
- `Papers.arxiv_2603_24276.aftMechanism_individualCumHazard_eq`,
  `Papers.arxiv_2603_24276.aftMechanism_individualSurvival_eq`,
  `Papers.arxiv_2603_24276.exists_reference_survival_rv`,
  `Papers.arxiv_2603_24276.aft_scaled_survival_eq`,
  `Papers.arxiv_2603_24276.aft_groupSurvival_eq_integral`,
  `Papers.arxiv_2603_24276.aft_cond_distrib_eq_product_mul`,
  `Papers.arxiv_2603_24276.aft_log_time_decomp`, `Papers.arxiv_2603_24276.aft_log_distrib_eq`,
  `Papers.arxiv_2603_24276.aft_error_cdf_eq`,
  `Papers.arxiv_2603_24276.aft_error_unique_of_reference`: generative AFT decomposition,
  conditional product law, and error distribution uniqueness.
- `Papers.arxiv_2603_24276.expAFTSpaceMeasure`, `Papers.arxiv_2603_24276.expAFTT₀`,
  `Papers.arxiv_2603_24276.expAFTMechanism`, `Papers.arxiv_2603_24276.expAFTExample`:
  log-linear AFT instantiation on `EuclideanSpace ℝ (Fin d)` with Gumbel error CDF.

## Source correspondence
- `M0_arXiv_v1_afterSS.tex:698-726`, `1193-1340` (`\label{sec:aft}`, `\label{app:aft-mechanism}`,
  `\label{prop:aft-mechanism-conditional}`, `\label{rem:aft-compression}`).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2603_24276

/-! ### 1. Reference hazard, reference survival, and time-scaled AFT mechanisms -/

section ReferenceHazard
/-- Reference cumulative hazard `H₀(t) = ∫ s in 0..t, h₀(s)` for `t ≥ 0`, and `0` for `t < 0`. -/
noncomputable def referenceCumHazard (h0 : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then ∫ s in (0 : ℝ)..t, h0 s else 0
theorem referenceCumHazard_def (h0 : ℝ → ℝ) (t : ℝ) :
    referenceCumHazard h0 t = if 0 ≤ t then ∫ s in (0 : ℝ)..t, h0 s else 0 := by rfl
theorem referenceCumHazard_of_nonneg (h0 : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    referenceCumHazard h0 t = ∫ s in (0 : ℝ)..t, h0 s := by
  rw [referenceCumHazard_def, ite_eq_left ht]
theorem referenceCumHazard_of_neg (h0 : ℝ → ℝ) {t : ℝ} (ht : t < 0) :
    referenceCumHazard h0 t = 0 := by rw [referenceCumHazard_def, ite_eq_right (not_le.mpr ht)]
/-- Nonnegativity of `referenceCumHazard h0` when `h0 ≥ 0` on `[0, ∞)`. -/
theorem referenceCumHazard_nonneg {h0 : ℝ → ℝ} (hh0 : ∀ ⦃s : ℝ⦄, 0 ≤ s → 0 ≤ h0 s) (t : ℝ) :
    0 ≤ referenceCumHazard h0 t := by
  by_cases ht : 0 ≤ t
  · rw [referenceCumHazard_of_nonneg h0 ht]
    exact intervalIntegral.integral_nonneg ht fun _ hs ↦ hh0 hs.1
  · rw [referenceCumHazard_of_neg h0 (not_le.mp ht)]
/-- Monotonicity of `referenceCumHazard h0` on `ℝ` for nonnegative locally integrable `h0`. -/
theorem monotone_referenceCumHazard {h0 : ℝ → ℝ} (hh0 : ∀ ⦃s : ℝ⦄, 0 ≤ s → 0 ≤ h0 s)
    (hh0_int : ∀ ⦃t : ℝ⦄, 0 ≤ t → IntervalIntegrable h0 volume 0 t) :
    Monotone (referenceCumHazard h0) := by
  intro a b hab; by_cases hb : 0 ≤ b
  · by_cases ha : 0 ≤ a
    · rw [referenceCumHazard_of_nonneg h0 ha, referenceCumHazard_of_nonneg h0 hb,
        ← intervalIntegral.integral_add_adjacent_intervals (hh0_int ha) ((hh0_int hb).mono_set
          (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le ha hab)))]
      linarith [intervalIntegral.integral_nonneg (μ := volume) hab fun _ hs ↦ hh0 (ha.trans hs.1)]
    · rw [referenceCumHazard_of_neg h0 (not_le.mp ha)]; exact referenceCumHazard_nonneg hh0 b
  · rw [referenceCumHazard_of_neg h0 (hab.trans_lt (not_le.mp hb)),
      referenceCumHazard_of_neg h0 (not_le.mp hb)]
/-- Continuity of `referenceCumHazard h0` on `ℝ` for locally integrable `h0`. -/
@[fun_prop] theorem continuous_referenceCumHazard {h0 : ℝ → ℝ}
    (hh0_int : ∀ ⦃t : ℝ⦄, 0 ≤ t → IntervalIntegrable h0 volume 0 t) :
    Continuous (referenceCumHazard h0) := by
  have hcont_Ici : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, h0 s) (Set.Ici 0) := fun t ht ↦ by
    have hT : 0 ≤ t + 1 := by linarith [show 0 ≤ t from ht]
    refine ((intervalIntegral.continuousOn_primitive_interval' (hh0_int hT) left_mem_uIcc) t
      (Set.mem_uIcc_of_le ht (by linarith))).mono_of_mem_nhdsWithin ?_
    rw [Set.uIcc_of_le hT]; exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Set.Iio (t + 1), isOpen_Iio.mem_nhds (by simp), fun _ hx ↦ ⟨hx.2, hx.1.le⟩⟩
  exact continuous_if_le continuous_const continuous_id hcont_Ici continuousOn_const
    fun _ ht ↦ by subst ht; simp
/-- Reference survival function `S₀(t) = exp(-H₀(t))` induced by a reference hazard `h₀`. -/
noncomputable def referenceSurvival (h0 : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-referenceCumHazard h0 t)
theorem referenceSurvival_def (h0 : ℝ → ℝ) (t : ℝ) :
    referenceSurvival h0 t = Real.exp (-referenceCumHazard h0 t) := by rfl
theorem referenceSurvival_of_nonneg (h0 : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    referenceSurvival h0 t = Real.exp (-∫ s in (0 : ℝ)..t, h0 s) := by
  rw [referenceSurvival_def, referenceCumHazard_of_nonneg h0 ht]
theorem referenceSurvival_of_neg (h0 : ℝ → ℝ) {t : ℝ} (ht : t < 0) :
    referenceSurvival h0 t = 1 := by
  rw [referenceSurvival_def, referenceCumHazard_of_neg h0 ht, neg_zero, Real.exp_zero]
/-- Strict positivity of `referenceSurvival h0 t` for all `t : ℝ`. -/
theorem referenceSurvival_pos (h0 : ℝ → ℝ) (t : ℝ) : 0 < referenceSurvival h0 t := by
  exact Real.exp_pos _
/-- Upper bound `referenceSurvival h0 t ≤ 1` when `h0 ≥ 0` on `[0, ∞)`. -/
theorem referenceSurvival_le_one {h0 : ℝ → ℝ} (hh0 : ∀ ⦃s : ℝ⦄, 0 ≤ s → 0 ≤ h0 s) (t : ℝ) :
    referenceSurvival h0 t ≤ 1 := by
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (referenceCumHazard_nonneg hh0 t))
/-- Antitonicity of `referenceSurvival h0` on `ℝ` for nonnegative locally integrable `h0`. -/
theorem antitone_referenceSurvival {h0 : ℝ → ℝ} (hh0 : ∀ ⦃s : ℝ⦄, 0 ≤ s → 0 ≤ h0 s)
    (hh0_int : ∀ ⦃t : ℝ⦄, 0 ≤ t → IntervalIntegrable h0 volume 0 t) :
    Antitone (referenceSurvival h0) := by
  intro _ _ hab
  exact Real.exp_le_exp.mpr (neg_le_neg (monotone_referenceCumHazard hh0 hh0_int hab))
/-- Continuity of `referenceSurvival h0` on `ℝ` for locally integrable `h0`. -/
@[fun_prop] theorem continuous_referenceSurvival {h0 : ℝ → ℝ}
    (hh0_int : ∀ ⦃t : ℝ⦄, 0 ≤ t → IntervalIntegrable h0 volume 0 t) :
    Continuous (referenceSurvival h0) := by
  exact Real.continuous_exp.comp (continuous_referenceCumHazard hh0_int).neg
/-- Measurability of `referenceSurvival h0` on `ℝ` for locally integrable `h0`. -/
@[fun_prop] theorem measurable_referenceSurvival {h0 : ℝ → ℝ}
    (hh0_int : ∀ ⦃t : ℝ⦄, 0 ≤ t → IntervalIntegrable h0 volume 0 t) :
    Measurable (referenceSurvival h0) := by
  exact (continuous_referenceSurvival hh0_int).measurable
end ReferenceHazard

section AFTHazardOrbit
/-- Time-scaled AFT hazard trajectory `(1 / c) * h₀(t / c)` for `0 < c` and `0 ≤ t`, guarded to
`0` outside `[0, ∞)` or when `c ≤ 0`. -/
noncomputable def aftScaleHazard (h0 : ℝ → ℝ) (c t : ℝ) : ℝ :=
  if 0 < c ∧ 0 ≤ t then (1 / c) * h0 (t / c) else 0
theorem aftScaleHazard_def (h0 : ℝ → ℝ) (c t : ℝ) :
    aftScaleHazard h0 c t = if 0 < c ∧ 0 ≤ t then (1 / c) * h0 (t / c) else 0 := by rfl
theorem aftScaleHazard_of_pos (h0 : ℝ → ℝ) {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    aftScaleHazard h0 c t = (1 / c) * h0 (t / c) := by rw [aftScaleHazard_def, ite_eq_left ⟨hc, ht⟩]
theorem aftScaleHazard_of_nonpos_scale (h0 : ℝ → ℝ) {c : ℝ} (hc : c ≤ 0) (t : ℝ) :
    aftScaleHazard h0 c t = 0 := by rw [aftScaleHazard_def, ite_eq_right (fun h ↦ hc.not_gt h.1)]
/-- Nonnegativity of `aftScaleHazard h0 c t` whenever `h0 ≥ 0` on `[0, ∞)`. -/
theorem aftScaleHazard_nonneg {h0 : ℝ → ℝ} (hh0 : ∀ ⦃s : ℝ⦄, 0 ≤ s → 0 ≤ h0 s) (c t : ℝ) :
    0 ≤ aftScaleHazard h0 c t := by
  by_cases h : 0 < c ∧ 0 ≤ t
  · rw [aftScaleHazard_of_pos h0 h.1 h.2]
    exact mul_nonneg (one_div_nonneg.mpr h.1.le) (hh0 (div_nonneg h.2 h.1.le))
  · rw [aftScaleHazard_def, ite_eq_right h]
/-- Local integrability of `aftScaleHazard h0 c` on `[0, t]` for all `c : ℝ` and `t ≥ 0`. -/
theorem intervalIntegrable_aftScaleHazard {h0 : ℝ → ℝ}
    (hh0_int : ∀ ⦃t : ℝ⦄, 0 ≤ t → IntervalIntegrable h0 volume 0 t) (c : ℝ) {t : ℝ}
    (ht : 0 ≤ t) : IntervalIntegrable (aftScaleHazard h0 c) volume 0 t := by
  by_cases hc : 0 < c
  · have hcomp : IntervalIntegrable (fun s ↦ h0 (s / c)) volume 0 t := by
      simpa [div_eq_mul_inv, mul_assoc, hc.ne'] using
        (hh0_int (div_nonneg ht hc.le)).comp_mul_right (c := c⁻¹)
    exact (hcomp.const_mul (1 / c)).congr fun _ hs ↦
      (aftScaleHazard_of_pos h0 hc (Set.uIoc_of_le ht ▸ hs).1.le).symm
  · exact (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 t).congr
      fun s _ ↦ (aftScaleHazard_of_nonpos_scale h0 (not_lt.mp hc) s).symm
/-- Change-of-variables cumulative hazard identity for `aftScaleHazard` (`0 < c`, `0 ≤ t`). -/
theorem referenceCumHazard_aftScaleHazard {h0 : ℝ → ℝ} {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, aftScaleHazard h0 c s = referenceCumHazard h0 (t / c) := by
  rw [intervalIntegral.integral_congr fun _ hs ↦
      aftScaleHazard_of_pos h0 hc (Set.uIcc_of_le ht ▸ hs).1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div h0 hc.ne', zero_div,
    smul_eq_mul, one_div, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul,
    referenceCumHazard_of_nonneg h0 (div_nonneg ht hc.le)]
/-- One-dimensional AFT time-scaling orbit generated by a reference hazard `h₀`. -/
def aftHazardOrbit (h0 : ℝ → ℝ) : Set (ℝ → ℝ) := {f | ∃ u : ℝ, 0 < u ∧ f = aftScaleHazard h0 u}
@[simp] theorem mem_aftHazardOrbit_iff (h0 : ℝ → ℝ) (f : ℝ → ℝ) :
    f ∈ aftHazardOrbit h0 ↔ ∃ u : ℝ, 0 < u ∧ f = aftScaleHazard h0 u := by rfl
end AFTHazardOrbit

section AFTMechanism
variable {Ω XSpace : Type*} [MeasurableSpace Ω] [MeasurableSpace XSpace]
  (X : Ω → XSpace) (U : Ω → ℝ) (a : XSpace → ℝ) (h0 : ℝ → ℝ)
  (hX : Measurable X) (hU : Measurable U) (ha : Measurable a) (hh0_meas : Measurable h0)
  (hh0_nonneg : ∀ ⦃s : ℝ⦄, 0 ≤ s → 0 ≤ h0 s)
  (hh0_int : ∀ ⦃t : ℝ⦄, 0 ≤ t → IntervalIntegrable h0 volume 0 t)
/-- Time-scaled AFT individual hazard mechanism `Θ = (X, U)` with hazard trajectory
`h_{(x, u)}(t) = (u * a x)⁻¹ h₀(t / (u * a x))` for `0 < u * a x` and `0 ≤ t`. -/
noncomputable def aftMechanism : IndividualHazardMechanism Ω (XSpace × ℝ) where
  mech ω := (X ω, U ω)
  hazard p t := aftScaleHazard h0 (p.2 * a p.1) t
  measurable_mech := hX.prodMk hU
  measurable_hazard := by
    have hscale : Measurable (fun p : (XSpace × ℝ) × ℝ ↦ p.1.2 * a p.1.1) :=
      (measurable_snd.comp measurable_fst).mul (ha.comp (measurable_fst.comp measurable_fst))
    change Measurable (fun p : (XSpace × ℝ) × ℝ ↦ if 0 < p.1.2 * a p.1.1 ∧ 0 ≤ p.2 then
      (1 / (p.1.2 * a p.1.1)) * h0 (p.2 / (p.1.2 * a p.1.1)) else 0)
    exact Measurable.ite ((measurableSet_lt measurable_const hscale).inter
        (measurableSet_le measurable_const measurable_snd))
      ((measurable_const.div hscale).mul (hh0_meas.comp (measurable_snd.div hscale)))
      measurable_const
  hazard_nonneg p _ _ := aftScaleHazard_nonneg hh0_nonneg (p.2 * a p.1) _
  hazard_intervalIntegrable p _ ht := intervalIntegrable_aftScaleHazard hh0_int (p.2 * a p.1) ht
@[simp, grind =] theorem aftMechanism_mech (ω : Ω) :
    (aftMechanism X U a h0 hX hU ha hh0_meas hh0_nonneg hh0_int).mech ω = (X ω, U ω) := by rfl
@[simp, grind =] theorem aftMechanism_hazard (x : XSpace) (u t : ℝ) :
    (aftMechanism X U a h0 hX hU ha hh0_meas hh0_nonneg hh0_int).hazard (x, u) t =
      aftScaleHazard h0 (u * a x) t := by rfl
/-- Every realized hazard trajectory `(x, u)` with `0 < u` and `0 < a x` lies on the
one-dimensional AFT scaling orbit generated by `h₀`. -/
theorem aftMechanism_mem_orbit {x : XSpace} {u : ℝ} (hu : 0 < u) (ha_pos : 0 < a x) :
    (aftMechanism X U a h0 hX hU ha hh0_meas hh0_nonneg hh0_int).hazard (x, u) ∈
      aftHazardOrbit h0 := by
  exact ⟨u * a x, mul_pos hu ha_pos, funext fun _ ↦ by rw [aftMechanism_hazard]⟩
/-- Individual cumulative hazard under `aftMechanism`: `H_{(x, u)}(t) = H₀(t / (u * a x))` for
`0 < u`, `0 < a x`, and `0 ≤ t`. -/
theorem aftMechanism_individualCumHazard_eq {x : XSpace} {u : ℝ} (hu : 0 < u) (ha_pos : 0 < a x)
    {t : ℝ} (ht : 0 ≤ t) :
    (aftMechanism X U a h0 hX hU ha hh0_meas hh0_nonneg hh0_int).individualCumHazard (x, u) t =
      referenceCumHazard h0 (t / (u * a x)) := by
  rw [IndividualHazardMechanism.individualCumHazard_of_nonneg _ _ ht,
    intervalIntegral.integral_congr fun s _ ↦ aftMechanism_hazard _ _ _ _ _ _ _ _ _ _ x u s]
  exact referenceCumHazard_aftScaleHazard (mul_pos hu ha_pos) ht
/-- Individual survival curve under `aftMechanism`: `S_{(x, u)}(t) = S₀(t / (u * a x))` for
`0 < u`, `0 < a x`, and `0 ≤ t`. -/
theorem aftMechanism_individualSurvival_eq {x : XSpace} {u : ℝ} (hu : 0 < u) (ha_pos : 0 < a x)
    {t : ℝ} (ht : 0 ≤ t) :
    (aftMechanism X U a h0 hX hU ha hh0_meas hh0_nonneg hh0_int).individualSurvival (x, u) t =
      referenceSurvival h0 (t / (u * a x)) := by
  rw [IndividualHazardMechanism.individualSurvival_def,
    aftMechanism_individualCumHazard_eq _ _ _ _ _ _ _ _ _ _ hu ha_pos ht, referenceSurvival_def]
/-- Mechanism sufficiency `T ⟂ X | (X, U)` holds automatically for any measurable event time `T`
on a finite measure space because `X` factors through `M.mech = (X, U)`. -/
theorem aftMechanism_sufficiency {T : Ω → ℝ≥0∞} (hT : Measurable T) (P : Measure Ω)
    [IsFiniteMeasure P] :
    MechanismSufficiency (aftMechanism X U a h0 hX hU ha hh0_meas hh0_nonneg hh0_int) T X P := by
  set M := aftMechanism X U a h0 hX hU ha hh0_meas hh0_nonneg hh0_int
  rw [mechanismSufficiency_def]; intro A hA B hB
  have hsm_B : StronglyMeasurable[MeasurableSpace.comap M.mech inferInstance]
      ((X ⁻¹' B).indicator fun _ ↦ (1 : ℝ)) := (stronglyMeasurable_const (b := (1 : ℝ))).indicator
    ⟨B ×ˢ Set.univ, hB.prod MeasurableSet.univ, by ext ω; simp [M]⟩
  have hinter : (T ⁻¹' A ∩ X ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) = fun ω ↦
      (T ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω * (X ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω; by_cases h1 : ω ∈ T ⁻¹' A <;> by_cases h2 : ω ∈ X ⁻¹' B <;> simp [h1, h2]
  have hint_AB : Integrable (fun ω ↦ (T ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω *
      (X ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω) P := by
    rw [← hinter]; exact (integrable_const (1 : ℝ)).indicator ((hT hA).inter (hX hB))
  rw [hinter]
  exact (condExp_mul_of_stronglyMeasurable_right hsm_B hint_AB
    ((integrable_const (1 : ℝ)).indicator (hT hA))).trans (by
      rw [condExp_of_stronglyMeasurable M.measurable_mech.comap_le hsm_B
        ((integrable_const (μ := P) (1 : ℝ)).indicator (hX hB))])
private lemma ae_eq_of_cond_singleton (P : Measure Ω) {X : Ω → XSpace} (hX : Measurable X)
    {x : XSpace} (hx_meas : MeasurableSet ({x} : Set XSpace)) :
    ∀ᵐ ω ∂(P[|X ⁻¹' {x}]), X ω = x := by
  rw [ae_iff, cond_apply (hX hx_meas),
    show X ⁻¹' {x} ∩ {ω | ¬X ω = x} = ∅ by ext; simp, measure_empty, mul_zero]
/-- Conditional distribution of `M.mech = (X, U)` given `X = x` equals the pushforward of the
conditional law of `U` along `u ↦ (x, u)`. -/
theorem condMechanismLaw_aftMechanism (P : Measure Ω) {x : XSpace}
    (hx_meas : MeasurableSet ({x} : Set XSpace)) :
    condMechanismLaw (aftMechanism X U a h0 hX hU ha hh0_meas hh0_nonneg hh0_int) X P x =
      ((P[|X ⁻¹' {x}]).map U).map (fun u ↦ (x, u)) := by
  have hae : (aftMechanism X U a h0 hX hU ha hh0_meas hh0_nonneg hh0_int).mech =ᵐ[P[|X ⁻¹' {x}]]
      (fun u ↦ (x, u)) ∘ U :=
    (ae_eq_of_cond_singleton P hX hx_meas).mono fun _ hXω ↦ by rw [aftMechanism_mech, comp, hXω]
  have hcomp : Measurable (fun u : ℝ ↦ (x, u)) := measurable_const.prodMk measurable_id
  rw [condMechanismLaw_def, Measure.map_congr hae, ← Measure.map_map hcomp hU]
end AFTMechanism

/-! ### 2. Reference survival realization, conditional product law, and error distribution -/

section ConditionalRepresentation
/-- Any nonnegative locally integrable reference hazard `h₀` whose reference survival decays to `0`
admits a strictly positive reference event-time variable `T₀` on `Unit × ℝ` with law determined by
`referenceSurvival h0`. -/
theorem exists_reference_survival_rv {h0 : ℝ → ℝ} (hh0_meas : Measurable h0)
    (hh0_nonneg : ∀ ⦃s : ℝ⦄, 0 ≤ s → 0 ≤ h0 s)
    (hh0_int : ∀ ⦃t : ℝ⦄, 0 ≤ t → IntervalIntegrable h0 volume 0 t)
    (hh0_tail : Tendsto (referenceSurvival h0) atTop (𝓝 0)) :
    ∃ (T₀ : Unit × ℝ → ℝ), Measurable T₀ ∧ (∀ p, 0 < T₀ p) ∧ (∀ ⦃t : ℝ⦄, 0 ≤ t →
        ((Measure.dirac ()).prod (expMeasure 1)).real {p | t < T₀ p} = referenceSurvival h0 t) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → ProbabilityTheory.survivalFun
        (((Measure.dirac ()).prod (expMeasure 1)).map T₀) t = referenceSurvival h0 t) := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  set P₀ : Measure (Unit × ℝ) := (Measure.dirac ()).prod (expMeasure 1)
  let M₀ : IndividualHazardMechanism Unit Unit :=
    { mech := id, hazard := fun _ t ↦ if 0 ≤ t then h0 t else 0, measurable_mech := measurable_id
      measurable_hazard := Measurable.ite (measurableSet_le measurable_const measurable_snd)
        (hh0_meas.comp measurable_snd) measurable_const
      hazard_nonneg := fun _ _ ht ↦ by simp [ht, hh0_nonneg ht]
      hazard_intervalIntegrable := fun _ _ ht ↦ (hh0_int ht).congr fun _ hs ↦ by
        rw [ite_eq_left (Set.uIoc_of_le ht ▸ hs).1.le] }
  have hM₀_surv : ∀ t : ℝ, M₀.individualSurvival () t = referenceSurvival h0 t := fun t ↦ by
    by_cases ht : 0 ≤ t
    · rw [IndividualHazardMechanism.individualSurvival_of_nonneg _ _ ht,
        referenceSurvival_of_nonneg h0 ht]; congr 2
      exact intervalIntegral.integral_congr fun _ hs ↦ ite_eq_left (Set.uIcc_of_le ht ▸ hs).1
    · rw [IndividualHazardMechanism.individualSurvival_of_neg _ _ (not_le.mp ht),
        referenceSurvival_of_neg h0 (not_le.mp ht)]
  obtain ⟨hdet, _⟩ := canonicalEventTime_realizes_mechanism M₀
    (X := fun _ : Unit ↦ ()) measurable_const (Measure.dirac ())
  set T_canon := canonicalEventTime M₀
  have hcanon_surv : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      P₀.real {p | ENNReal.ofReal t < T_canon p} = referenceSurvival h0 t := fun t ht ↦ by
    simpa [Set.preimage_univ, Set.univ_inter, hM₀_surv t] using
      ((mechanismDeterminesSurvival_def M₀.prodFst T_canon P₀).mp hdet).2 ht MeasurableSet.univ
  have htop_null : P₀ {p | T_canon p = ⊤} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top P₀ _)).mp (le_antisymm
      (le_of_tendsto_of_tendsto' tendsto_const_nhds (hh0_tail.comp tendsto_natCast_atTop_atTop)
        fun n ↦ (measureReal_mono (show {p | T_canon p = ⊤} ⊆
            {p | ENNReal.ofReal (n : ℝ) < T_canon p} from fun p (hp : T_canon p = ⊤) ↦ by
              change ENNReal.ofReal (n : ℝ) < T_canon p; rw [hp]; exact ENNReal.ofReal_lt_top)
            (measure_ne_top P₀ _)).trans_eq (hcanon_surv (Nat.cast_nonneg n))) measureReal_nonneg)
  let T₀ : Unit × ℝ → ℝ :=
    fun p ↦ if 0 < T_canon p ∧ T_canon p < ⊤ then (T_canon p).toReal else 1
  have hT₀_meas : Measurable T₀ := Measurable.ite ((measurableSet_lt measurable_const
      (measurable_canonicalEventTime M₀)).inter (measurableSet_lt (measurable_canonicalEventTime M₀)
      measurable_const)) (ENNReal.measurable_toReal.comp (measurable_canonicalEventTime M₀))
    measurable_const
  have hae_fin : ∀ᵐ p ∂P₀, 0 < T_canon p ∧ T_canon p < ⊤ :=
    ((ae_iff.mpr (by simpa using measure_eq_ofReal_zero M₀.prodFst P₀ hdet le_rfl)).and
      (ae_iff.mpr (by simpa using htop_null))).mono
      fun _ hp ↦ ⟨pos_iff_ne_zero.mpr hp.1, lt_top_iff_ne_top.mpr hp.2⟩
  have hsurv_real : ∀ ⦃t : ℝ⦄, 0 ≤ t → P₀.real {p | t < T₀ p} = referenceSurvival h0 t := by
    intro t ht; have hset_ae : {p | t < T₀ p} =ᵐ[P₀] {p | ENNReal.ofReal t < T_canon p} :=
      hae_fin.mono fun p hp ↦ by
        simp only [Set.mem_ofPred_eq, T₀, ite_eq_left hp]
        rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht, ENNReal.ofReal_toReal hp.2.ne]
    rw [measureReal_def, measure_congr hset_ae, ← measureReal_def, hcanon_surv ht]
  refine ⟨T₀, hT₀_meas, fun p ↦ ?_, hsurv_real, fun t ht ↦ ?_⟩
  · by_cases hp : 0 < T_canon p ∧ T_canon p < ⊤
    · simpa [T₀, hp] using ENNReal.toReal_pos hp.1.ne' hp.2.ne
    · simp [T₀, hp]
  · let _ : IsProbabilityMeasure (P₀.map T₀) :=
      (Measure.isProbabilityMeasure_map_iff hT₀_meas.aemeasurable).mpr inferInstance
    rw [ProbabilityTheory.survivalFun_eq_measureReal_Ioi,
      map_measureReal_apply hT₀_meas measurableSet_Ioi]; exact hsurv_real ht
/-- Time-scaling survival identity: if `T₀` has reference survival law `S₀`, then `c * T₀` has
survival probability `S₀(t / c)` for all `c > 0` and `t ≥ 0`. -/
theorem aft_scaled_survival_eq {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    {h0 : ℝ → ℝ} {T₀ : Ω₀ → ℝ}
    (hsurv₀ : ∀ ⦃s : ℝ⦄, 0 ≤ s → P₀.real {ω₀ | s < T₀ ω₀} = referenceSurvival h0 s)
    {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    P₀.real {ω₀ | t < c * T₀ ω₀} = referenceSurvival h0 (t / c) := by
  rw [show {ω₀ | t < c * T₀ ω₀} = {ω₀ | t / c < T₀ ω₀} from
    Set.ext fun _ ↦ (div_lt_iff₀' hc).symm]; exact hsurv₀ (div_nonneg ht hc.le)
/-- For `t < 0` and positive `c` and `T₀`, the scaled event `t < c * T₀` has probability `1`. -/
theorem aft_scaled_survival_of_neg {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {T₀ : Ω₀ → ℝ} (hT₀_pos : ∀ ω₀, 0 < T₀ ω₀)
    {c t : ℝ} (hc : 0 < c) (ht : t < 0) : P₀.real {ω₀ | t < c * T₀ ω₀} = 1 := by
  rw [show {ω₀ | t < c * T₀ ω₀} = Set.univ from
    Set.eq_univ_of_forall fun ω₀ ↦ ht.trans (mul_pos hc (hT₀_pos ω₀)), probReal_univ]

section GroupAndLogarithmic
variable {Ω XSpace : Type*} [MeasurableSpace Ω] [MeasurableSpace XSpace]
  (X : Ω → XSpace) (U : Ω → ℝ) (a : XSpace → ℝ) (h0 : ℝ → ℝ)
  (hX : Measurable X) (hU : Measurable U) (ha : Measurable a) (hh0_meas : Measurable h0)
  (hh0_nonneg : ∀ ⦃s : ℝ⦄, 0 ≤ s → 0 ≤ h0 s)
  (hh0_int : ∀ ⦃t : ℝ⦄, 0 ≤ t → IntervalIntegrable h0 volume 0 t)
/-- Group-level AFT survival integral: `S(t | x) = ∫ S₀(t / (U(ω) a(x))) dP(ω | X = x)` for
`t ≥ 0`. -/
theorem aft_groupSurvival_eq_integral {T : Ω → ℝ≥0∞} (P : Measure Ω) [IsProbabilityMeasure P]
    (hdet : MechanismDeterminesSurvival
      (aftMechanism X U a h0 hX hU ha hh0_meas hh0_nonneg hh0_int) T P)
    (hsuff : MechanismSufficiency
      (aftMechanism X U a h0 hX hU ha hh0_meas hh0_nonneg hh0_int) T X P)
    (hU_pos : ∀ ω, 0 < U ω) {x : XSpace} (hx_meas : MeasurableSet ({x} : Set XSpace))
    (hx : P (X ⁻¹' {x}) ≠ 0) (ha_pos : 0 < a x) {t : ℝ} (ht : 0 ≤ t) :
    groupSurvival P T X x t =
      ∫ ω, referenceSurvival h0 (t / (U ω * a x)) ∂(P[|X ⁻¹' {x}]) := by
  set M := aftMechanism X U a h0 hX hU ha hh0_meas hh0_nonneg hh0_int
  rw [groupSurvival_eq_cond_integral M P hdet hsuff hX hx_meas hx ht]
  refine integral_congr_ae ((ae_eq_of_cond_singleton P hX hx_meas).mono fun ω hXω ↦ ?_)
  dsimp only; rw [aftMechanism_mech, hXω]
  exact aftMechanism_individualSurvival_eq _ _ _ _ _ _ _ _ _ _ (hU_pos ω) ha_pos ht
/-- Exact conditional product law for AFT event times: conditional on `X = x`, `T_real` has the
same probability distribution on `ℝ` as `a(x) * U * T₀` under `(P[|X = x]) × P₀`. -/
theorem aft_cond_distrib_eq_product_mul {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {T : Ω → ℝ≥0∞} {T_real : Ω → ℝ} (hT_real : Measurable T_real) (hT_pos : ∀ ω, 0 < T_real ω)
    (P : Measure Ω) [IsProbabilityMeasure P] (hT_ae : T =ᵐ[P] fun ω ↦ ENNReal.ofReal (T_real ω))
    (hdet : MechanismDeterminesSurvival
      (aftMechanism X U a h0 hX hU ha hh0_meas hh0_nonneg hh0_int) T P)
    (hsuff : MechanismSufficiency
      (aftMechanism X U a h0 hX hU ha hh0_meas hh0_nonneg hh0_int) T X P)
    (hU_pos : ∀ ω, 0 < U ω) {x : XSpace} (hx_meas : MeasurableSet ({x} : Set XSpace))
    (hx : P (X ⁻¹' {x}) ≠ 0) (ha_pos : 0 < a x) (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {T₀ : Ω₀ → ℝ} (hT₀ : Measurable T₀) (hT₀_pos : ∀ ω₀, 0 < T₀ ω₀)
    (hsurv₀ : ∀ ⦃s : ℝ⦄, 0 ≤ s → P₀.real {ω₀ | s < T₀ ω₀} = referenceSurvival h0 s) :
    (P[|X ⁻¹' {x}]).map T_real =
      ((P[|X ⁻¹' {x}]).prod P₀).map (fun p ↦ a x * U p.1 * T₀ p.2) := by
  set Px := P[|X ⁻¹' {x}]; have _ : IsProbabilityMeasure Px := cond_isProbabilityMeasure hx
  let f : Ω × Ω₀ → ℝ := fun p ↦ a x * U p.1 * T₀ p.2
  have hf_meas : Measurable f :=
    (measurable_const.mul (hU.comp measurable_fst)).mul (hT₀.comp measurable_snd)
  have _ : IsProbabilityMeasure (Px.map T_real) :=
    (Measure.isProbabilityMeasure_map_iff hT_real.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure ((Px.prod P₀).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf_meas.aemeasurable).mpr inferInstance
  refine (ProbabilityTheory.survivalFun_eq_iff (Px.map T_real) ((Px.prod P₀).map f)).mp fun t ↦ ?_
  rw [ProbabilityTheory.survivalFun_eq_measureReal_Ioi,
    ProbabilityTheory.survivalFun_eq_measureReal_Ioi,
    map_measureReal_apply hT_real measurableSet_Ioi,
    map_measureReal_apply hf_meas measurableSet_Ioi]
  by_cases ht : 0 ≤ t
  · have hset_lhs : T_real ⁻¹' Set.Ioi t =ᵐ[Px] {ω | ENNReal.ofReal t < T ω} :=
      (ae_iff.mpr (cond_absolutelyContinuous (ae_iff.mp hT_ae))).mono fun _ hω ↦ by
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq, hω,
          ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht]
    have hslice : ∀ ω : Ω, P₀ (Prod.mk ω ⁻¹' (f ⁻¹' Set.Ioi t)) =
        ENNReal.ofReal (referenceSurvival h0 (t / (U ω * a x))) := fun ω ↦ by
      rw [show Prod.mk ω ⁻¹' (f ⁻¹' Set.Ioi t) = {ω₀ : Ω₀ | t < (a x * U ω) * T₀ ω₀} by
          ext; simp [f, mul_assoc],
        ← ENNReal.ofReal_toReal (measure_ne_top P₀ _), ← measureReal_def,
        aft_scaled_survival_eq P₀ hsurv₀ (mul_pos ha_pos (hU_pos ω)) ht, mul_comm (a x) (U ω)]
    rw [show Px.real (T_real ⁻¹' Set.Ioi t) = groupSurvival P T X x t by
        rw [groupSurvival_def, measureReal_def, measure_congr hset_lhs, ← measureReal_def],
      aft_groupSurvival_eq_integral _ _ _ _ _ _ _ _ _ _ P hdet hsuff hU_pos hx_meas hx ha_pos ht,
      measureReal_def, Measure.prod_apply (hf_meas measurableSet_Ioi)]
    simp_rw [hslice]
    have hint_surv : Measurable (fun ω ↦
        ENNReal.ofReal (referenceSurvival h0 (t / (U ω * a x)))) :=
      ENNReal.measurable_ofReal.comp ((measurable_referenceSurvival hh0_int).comp
        (measurable_const.div (hU.mul measurable_const)))
    rw [← integral_toReal hint_surv.aemeasurable
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact (integral_congr_ae (Eventually.of_forall fun _ ↦
      ENNReal.toReal_ofReal (referenceSurvival_pos h0 _).le)).symm
  · have ht' : t < 0 := not_le.mp ht
    rw [show T_real ⁻¹' Set.Ioi t = Set.univ from
        Set.eq_univ_of_forall fun ω ↦ ht'.trans (hT_pos ω),
      show f ⁻¹' Set.Ioi t = Set.univ from Set.eq_univ_of_forall fun p ↦
        ht'.trans (mul_pos (mul_pos ha_pos (hU_pos p.1)) (hT₀_pos p.2)),
      probReal_univ, probReal_univ]
/-- Additive logarithmic time decomposition: `log (a * u * t₀) = log a + log u + log t₀` for
positive `a`, `u`, and `t₀`. -/
theorem aft_log_time_decomp {a u t₀ : ℝ} (ha : 0 < a) (hu : 0 < u) (ht₀ : 0 < t₀) :
    Real.log (a * u * t₀) = Real.log a + Real.log u + Real.log t₀ := by
  rw [Real.log_mul (mul_pos ha hu).ne' ht₀.ne', Real.log_mul ha.ne' hu.ne']
/-- Logarithmic AFT distribution identity: conditional on `X = x`, `log T_real` has the same law
as `log a(x) + log U + log T₀`. -/
theorem aft_log_distrib_eq {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {T : Ω → ℝ≥0∞} {T_real : Ω → ℝ} (hT_real : Measurable T_real) (hT_pos : ∀ ω, 0 < T_real ω)
    (P : Measure Ω) [IsProbabilityMeasure P] (hT_ae : T =ᵐ[P] fun ω ↦ ENNReal.ofReal (T_real ω))
    (hdet : MechanismDeterminesSurvival
      (aftMechanism X U a h0 hX hU ha hh0_meas hh0_nonneg hh0_int) T P)
    (hsuff : MechanismSufficiency
      (aftMechanism X U a h0 hX hU ha hh0_meas hh0_nonneg hh0_int) T X P)
    (hU_pos : ∀ ω, 0 < U ω) {x : XSpace} (hx_meas : MeasurableSet ({x} : Set XSpace))
    (hx : P (X ⁻¹' {x}) ≠ 0) (ha_pos : 0 < a x) (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {T₀ : Ω₀ → ℝ} (hT₀ : Measurable T₀) (hT₀_pos : ∀ ω₀, 0 < T₀ ω₀)
    (hsurv₀ : ∀ ⦃s : ℝ⦄, 0 ≤ s → P₀.real {ω₀ | s < T₀ ω₀} = referenceSurvival h0 s) :
    (P[|X ⁻¹' {x}]).map (fun ω ↦ Real.log (T_real ω)) = ((P[|X ⁻¹' {x}]).prod P₀).map
      (fun p ↦ Real.log (a x) + Real.log (U p.1) + Real.log (T₀ p.2)) := by
  have hmap := congrArg (Measure.map Real.log) (aft_cond_distrib_eq_product_mul _ _ _ _ _ _ _ _ _ _
    hT_real hT_pos P hT_ae hdet hsuff hU_pos hx_meas hx ha_pos P₀ hT₀ hT₀_pos hsurv₀)
  have hf_meas : Measurable (fun p : Ω × Ω₀ ↦ a x * U p.1 * T₀ p.2) :=
    (measurable_const.mul (hU.comp measurable_fst)).mul (hT₀.comp measurable_snd)
  rw [Measure.map_map Real.measurable_log hT_real, Measure.map_map Real.measurable_log hf_meas]
    at hmap
  refine hmap.trans ?_; congr 1; ext p; exact aft_log_time_decomp ha_pos (hU_pos p.1) (hT₀_pos p.2)
end GroupAndLogarithmic

section ErrorDistribution
/-- Survival function of the induced AFT error `ε = log T₀` at any `z : ℝ` equals `S₀(exp z)`. -/
theorem aft_error_survivalFun_eq {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {h0 : ℝ → ℝ} {T₀ : Ω₀ → ℝ} (hT₀ : Measurable T₀)
    (hT₀_pos : ∀ ω₀, 0 < T₀ ω₀)
    (hsurv₀ : ∀ ⦃s : ℝ⦄, 0 ≤ s → P₀.real {ω₀ | s < T₀ ω₀} = referenceSurvival h0 s) (z : ℝ) :
    ProbabilityTheory.survivalFun (P₀.map (Real.log ∘ T₀)) z =
      referenceSurvival h0 (Real.exp z) := by
  have hε : Measurable (Real.log ∘ T₀) := Real.measurable_log.comp hT₀
  have _ : IsProbabilityMeasure (P₀.map (Real.log ∘ T₀)) :=
    (Measure.isProbabilityMeasure_map_iff hε.aemeasurable).mpr inferInstance
  rw [ProbabilityTheory.survivalFun_eq_measureReal_Ioi,
    map_measureReal_apply hε measurableSet_Ioi, show (Real.log ∘ T₀) ⁻¹' Set.Ioi z =
      {ω₀ | Real.exp z < T₀ ω₀} from Set.ext fun ω₀ ↦ Real.lt_log_iff_exp_lt (hT₀_pos ω₀)]
  exact hsurv₀ (Real.exp_pos z).le
/-- Cumulative distribution function of `ε = log T₀` at any `z : ℝ` equals `1 - S₀(exp z)`. -/
theorem aft_error_cdf_eq {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {h0 : ℝ → ℝ} {T₀ : Ω₀ → ℝ} (hT₀ : Measurable T₀)
    (hT₀_pos : ∀ ω₀, 0 < T₀ ω₀)
    (hsurv₀ : ∀ ⦃s : ℝ⦄, 0 ≤ s → P₀.real {ω₀ | s < T₀ ω₀} = referenceSurvival h0 s) (z : ℝ) :
    ProbabilityTheory.cdf (P₀.map (Real.log ∘ T₀)) z = 1 - referenceSurvival h0 (Real.exp z) := by
  have h := aft_error_survivalFun_eq P₀ hT₀ hT₀_pos hsurv₀ z
  rw [ProbabilityTheory.survivalFun_def] at h; linarith
/-- Uniqueness of the AFT error law: any two positive reference variables with survival function
`referenceSurvival h0` induce the exact same probability measure on `ℝ` for `log T₀`. -/
theorem aft_error_unique_of_reference {Ω₀ Ω₀' : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω₀'] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (P₀' : Measure Ω₀')
    [IsProbabilityMeasure P₀'] {h0 : ℝ → ℝ} {T₀ : Ω₀ → ℝ} {T₀' : Ω₀' → ℝ}
    (hT₀ : Measurable T₀) (hT₀_pos : ∀ ω₀, 0 < T₀ ω₀)
    (hsurv₀ : ∀ ⦃s : ℝ⦄, 0 ≤ s → P₀.real {ω₀ | s < T₀ ω₀} = referenceSurvival h0 s)
    (hT₀' : Measurable T₀') (hT₀'_pos : ∀ ω₀', 0 < T₀' ω₀')
    (hsurv₀' : ∀ ⦃s : ℝ⦄, 0 ≤ s → P₀'.real {ω₀' | s < T₀' ω₀'} = referenceSurvival h0 s) :
    P₀.map (Real.log ∘ T₀) = P₀'.map (Real.log ∘ T₀') := by
  have _ : IsProbabilityMeasure (P₀.map (Real.log ∘ T₀)) :=
    (Measure.isProbabilityMeasure_map_iff (Real.measurable_log.comp hT₀).aemeasurable).mpr
      inferInstance
  have _ : IsProbabilityMeasure (P₀'.map (Real.log ∘ T₀')) :=
    (Measure.isProbabilityMeasure_map_iff (Real.measurable_log.comp hT₀').aemeasurable).mpr
      inferInstance
  refine (ProbabilityTheory.survivalFun_eq_iff _ _).mp fun z ↦ ?_
  rw [aft_error_survivalFun_eq P₀ hT₀ hT₀_pos hsurv₀ z,
    aft_error_survivalFun_eq P₀' hT₀' hT₀'_pos hsurv₀' z]
end ErrorDistribution
end ConditionalRepresentation

/-! ### 3. Concrete log-linear exponential-reference AFT instantiation -/

section ConcreteExample
/-- Two-point covariate distribution on `EuclideanSpace ℝ (Fin d)` supported on `{x₀, x₁}`. -/
noncomputable def expAFTCovMeasure {d : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac x₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac x₁
/-- Non-degenerate two-point scaling distribution on `ℝ` putting equal mass `1 / 2` on `1` and
`2`. -/
noncomputable def expAFTMixingMeasure : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (2 : ℝ)
/-- Joint product probability measure `(expAFTCovMeasure x₀ x₁ ×ˢ expAFTMixingMeasure) ×ˢ exp r`
for the concrete log-linear AFT model. -/
noncomputable def expAFTSpaceMeasure {d : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Measure ((EuclideanSpace ℝ (Fin d) × ℝ) × ℝ) :=
  ((expAFTCovMeasure x₀ x₁).prod expAFTMixingMeasure).prod (expMeasure r)
/-- Positive reference time variable `T₀(e) = if 0 < e then e else 1` realizing exponential
reference survival under `expMeasure r`. -/
noncomputable def expAFTT₀ (e : ℝ) : ℝ := if 0 < e then e else 1
private lemma referenceSurvival_const {r t : ℝ} (ht : 0 ≤ t) :
    referenceSurvival (fun _ ↦ r) t = Real.exp (-(r * t)) := by
  rw [referenceSurvival_of_nonneg _ ht]; simp [mul_comm]
private lemma expMeasure_real_Ioi_expAFTT₀ {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    (expMeasure r).real {e | t < expAFTT₀ e} = referenceSurvival (fun _ ↦ r) t := by
  have hae : {e | t < expAFTT₀ e} =ᵐ[expMeasure r] Set.Ioi t :=
    (TauCeti.Probability.ae_pos_expMeasure r).mono fun e he ↦ by simp [expAFTT₀, he]
  rw [measureReal_def, measure_congr hae, ← measureReal_def,
    TauCeti.Probability.measureReal_Ioi_expMeasure hr t, ite_eq_left ht, referenceSurvival_const ht]
private lemma measurable_expAFTU {d : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin d))] :
    Measurable (fun ω : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦ if 0 < ω.1.2 then ω.1.2 else 1) :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_snd.comp measurable_fst))
    (measurable_snd.comp measurable_fst) measurable_const
private lemma measurable_expAFTScale {d : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    [BorelSpace (EuclideanSpace ℝ (Fin d))] (β : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (inner ℝ β x)) :=
  (Real.continuous_exp.comp (Continuous.inner continuous_const continuous_id)).measurable
/-- Log-linear AFT mechanism on `EuclideanSpace ℝ (Fin d)` with covariates `X`, positive two-point
scaling `U`, scale function `a x = exp ⟪β, x⟫`, and constant reference hazard `r`. -/
noncomputable def expAFTMechanism {d : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    [BorelSpace (EuclideanSpace ℝ (Fin d))] (β : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    IndividualHazardMechanism ((EuclideanSpace ℝ (Fin d) × ℝ) × ℝ)
      (EuclideanSpace ℝ (Fin d) × ℝ) :=
  aftMechanism (fun ω ↦ ω.1.1) (fun ω ↦ if 0 < ω.1.2 then ω.1.2 else 1)
    (fun x ↦ Real.exp (inner ℝ β x)) (fun _ ↦ r) (measurable_fst.comp measurable_fst)
    measurable_expAFTU (measurable_expAFTScale β) measurable_const (fun _ _ ↦ hr.le)
    (fun _ _ ↦ intervalIntegrable_const)
/-- Joint verification of `MechanismDeterminesSurvival`, `MechanismSufficiency`, covariate fiber
positivity, non-degenerate conditional scaling law, exact group survival, and Gumbel error CDF
on the concrete log-linear exponential-reference AFT model. -/
theorem expAFTExample {d : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    [BorelSpace (EuclideanSpace ℝ (Fin d))] (β x₀ x₁ : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) :
    let P := expAFTSpaceMeasure x₀ x₁ r; let M := expAFTMechanism β hr
    let X : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ → EuclideanSpace ℝ (Fin d) := fun ω ↦ ω.1.1
    let U : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ → ℝ := fun ω ↦ if 0 < ω.1.2 then ω.1.2 else 1
    let T_real : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ → ℝ :=
      fun ω ↦ Real.exp (inner ℝ β (X ω)) * U ω * expAFTT₀ ω.2
    let T : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (T_real ω)
    MechanismDeterminesSurvival M T P ∧ MechanismSufficiency M T X P ∧
      P (X ⁻¹' {x₀}) ≠ 0 ∧ (P[|X ⁻¹' {x₀}]).map U = expAFTMixingMeasure ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → groupSurvival P T X x₀ t =
        (1 / 2 : ℝ) * Real.exp (-(r * t / Real.exp (inner ℝ β x₀))) +
          (1 / 2 : ℝ) * Real.exp (-(r * t / (2 * Real.exp (inner ℝ β x₀))))) ∧
      (∀ z : ℝ, ProbabilityTheory.cdf ((expMeasure r).map (Real.log ∘ expAFTT₀)) z =
        1 - Real.exp (-r * Real.exp z)) := by
  intro P M X U T_real T
  let _ : IsProbabilityMeasure (expAFTCovMeasure x₀ x₁) :=
    ⟨by simp [expAFTCovMeasure, ENNReal.inv_two_add_inv_two]⟩
  let _ : IsProbabilityMeasure expAFTMixingMeasure :=
    ⟨by simp [expAFTMixingMeasure, ENNReal.inv_two_add_inv_two]⟩
  let _ := isProbabilityMeasure_expMeasure hr
  let _ : IsProbabilityMeasure P := by dsimp [P, expAFTSpaceMeasure]; infer_instance
  have hX_meas : Measurable X := measurable_fst.comp measurable_fst
  have hU_meas : Measurable U := measurable_expAFTU
  have hU_pos : ∀ ω, 0 < U ω := fun ω ↦ by dsimp [U]; split_ifs with h <;> [exact h; exact one_pos]
  have hT₀_meas : Measurable expAFTT₀ :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_id measurable_const
  have hT_meas : Measurable T := ENNReal.measurable_ofReal.comp
    ((((measurable_expAFTScale β).comp hX_meas).mul hU_meas).mul (hT₀_meas.comp measurable_snd))
  have hdet : MechanismDeterminesSurvival M T P := by
    refine (mechanismDeterminesSurvival_def M T P).mpr ⟨hT_meas, fun t ht C hC ↦ ?_⟩
    let φ : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) × ℝ :=
      fun p ↦ (p.1, if 0 < p.2 then p.2 else 1)
    have hφ_meas : Measurable φ := measurable_fst.prodMk
      (Measurable.ite (measurableSet_lt measurable_const measurable_snd)
        measurable_snd measurable_const)
    have hC₀ : MeasurableSet (φ ⁻¹' C) := hφ_meas hC
    have hmeasS : MeasurableSet (M.mech ⁻¹' C ∩ {ω | ENNReal.ofReal t < T ω}) :=
      (M.measurable_mech hC).inter (hT_meas measurableSet_Ioi)
    dsimp only [P, expAFTSpaceMeasure]; rw [measureReal_def, Measure.prod_apply hmeasS]
    have hslice : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ,
        expMeasure r (Prod.mk p ⁻¹' (M.mech ⁻¹' C ∩ {ω | ENNReal.ofReal t < T ω})) =
          (φ ⁻¹' C).indicator (fun q ↦ ENNReal.ofReal (M.individualSurvival (φ q) t)) p := by
      intro p; by_cases hp : p ∈ φ ⁻¹' C
      · have hu_pos : 0 < (φ p).2 := by dsimp [φ]; split_ifs with h <;> [exact h; exact one_pos]
        have hpre : Prod.mk p ⁻¹' (M.mech ⁻¹' C ∩ {ω | ENNReal.ofReal t < T ω}) =
            {e : ℝ | t / ((φ p).2 * Real.exp (inner ℝ β p.1)) < expAFTT₀ e} := by
          ext e; have hpC : φ p ∈ C := hp
          simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, M, expAFTMechanism,
            aftMechanism_mech, T, T_real, X, U, φ, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht, hpC,
            true_and]
          rw [div_lt_iff₀' (mul_pos hu_pos (Real.exp_pos _)), mul_comm (if 0 < p.2 then p.2 else 1)]
        rw [Set.indicator_of_mem hp, hpre,
          ← ENNReal.ofReal_toReal (measure_ne_top (expMeasure r) _), ← measureReal_def,
          expMeasure_real_Ioi_expAFTT₀ hr (div_nonneg ht (mul_pos hu_pos (Real.exp_pos _)).le),
          ← aftMechanism_individualSurvival_eq X U (fun x ↦ Real.exp (inner ℝ β x)) (fun _ ↦ r)
            hX_meas hU_meas (measurable_expAFTScale β) measurable_const (fun _ _ ↦ hr.le)
            (fun _ _ ↦ intervalIntegrable_const) hu_pos (Real.exp_pos _) ht]; rfl
      · have hpre : Prod.mk p ⁻¹' (M.mech ⁻¹' C ∩ {ω | ENNReal.ofReal t < T ω}) = ∅ := by
          ext e; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_empty_iff_false,
            iff_false, not_and]; exact fun hmem _ ↦ hp hmem
        rw [hpre, measure_empty, Set.indicator_of_notMem hp]
    have hind_meas : Measurable (fun q ↦ ENNReal.ofReal (M.individualSurvival (φ q) t)) :=
      ENNReal.measurable_ofReal.comp ((M.measurable_individualSurvival t).comp hφ_meas)
    simp_rw [hslice]
    rw [lintegral_indicator hC₀,
      ← integral_toReal hind_meas.aemeasurable (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      show M.mech ⁻¹' C = (φ ⁻¹' C) ×ˢ (Set.univ : Set ℝ) by ext ω; simp [M, expAFTMechanism, φ],
      show (fun ω ↦ M.individualSurvival (M.mech ω) t) =
        fun ω ↦ M.individualSurvival (φ ω.1) t * (1 : ℝ) by ext ω; simp [M, expAFTMechanism, φ],
      MeasureTheory.setIntegral_prod_mul (ν := expMeasure r)
        (fun q ↦ M.individualSurvival (φ q) t) (fun _ : ℝ ↦ (1 : ℝ)) (φ ⁻¹' C) Set.univ]
    simp only [Measure.restrict_univ, integral_const, smul_eq_mul, mul_one, probReal_univ]
    exact setIntegral_congr_fun hC₀ fun _ _ ↦
      ENNReal.toReal_ofReal (M.individualSurvival_pos _ t).le
  have hsuff : MechanismSufficiency M T X P :=
    aftMechanism_sufficiency _ _ _ _ _ _ _ _ _ _ hT_meas P
  have hx₀_pos : expAFTCovMeasure x₀ x₁ {x₀} ≠ 0 := by simp [expAFTCovMeasure]
  have hpreX : X ⁻¹' {x₀} = (({x₀} : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.univ) ×ˢ Set.univ := by
    ext ω; simp [X]
  have hx_ne : P (X ⁻¹' {x₀}) ≠ 0 := by
    dsimp [P, expAFTSpaceMeasure]; rw [hpreX, Measure.prod_prod, Measure.prod_prod]
    simpa using hx₀_pos
  have hU_law : (P[|X ⁻¹' {x₀}]).map U = expAFTMixingMeasure := by
    ext s hs; rw [Measure.map_apply hU_meas hs, cond_apply (hX_meas (measurableSet_singleton x₀))]
    have hinter : X ⁻¹' {x₀} ∩ U ⁻¹' s =
        (({x₀} : Set (EuclideanSpace ℝ (Fin d))) ×ˢ {u : ℝ | (if 0 < u then u else 1) ∈ s}) ×ˢ
          Set.univ := by ext ω; simp [X, U]
    dsimp [P, expAFTSpaceMeasure]
    rw [hinter, hpreX, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      measure_univ, measure_univ, mul_one, mul_one, mul_one, ← mul_assoc,
      ENNReal.inv_mul_cancel hx₀_pos (measure_ne_top _ _), one_mul]
    have hdir : ∀ u : ℝ, 0 < u →
        (Measure.dirac u) {v : ℝ | (if 0 < v then v else 1) ∈ s} = s.indicator 1 u := fun u hu ↦ by
      have hm : MeasurableSet {v : ℝ | (if 0 < v then v else 1) ∈ s} :=
        (Measurable.ite (measurableSet_lt measurable_const measurable_id)
          measurable_id measurable_const) hs
      rw [Measure.dirac_apply' _ hm]
      by_cases hus : u ∈ s <;> simp [Set.indicator, hus, ite_eq_left hu]
    simp [expAFTMixingMeasure, hdir 1 one_pos, hdir 2 two_pos, hs]
  have hgroup : ∀ ⦃t : ℝ⦄, 0 ≤ t → groupSurvival P T X x₀ t =
      (1 / 2 : ℝ) * Real.exp (-(r * t / Real.exp (inner ℝ β x₀))) +
        (1 / 2 : ℝ) * Real.exp (-(r * t / (2 * Real.exp (inner ℝ β x₀)))) := fun t ht ↦ by
    rw [aft_groupSurvival_eq_integral _ _ _ _ _ _ _ _ _ _ P hdet hsuff hU_pos
      (measurableSet_singleton x₀) hx_ne (Real.exp_pos _) ht]
    have hint_g : Integrable (fun u : ℝ ↦
        referenceSurvival (fun _ ↦ r) (t / (u * Real.exp (inner ℝ β x₀))))
        expAFTMixingMeasure := Integrable.of_mem_Icc 0 1
      ((measurable_referenceSurvival (fun _ _ ↦ intervalIntegrable_const)).comp
        (measurable_const.div (measurable_id.mul measurable_const))).aemeasurable
      (Eventually.of_forall fun _ ↦
        ⟨(referenceSurvival_pos _ _).le, referenceSurvival_le_one (fun _ _ ↦ hr.le) _⟩)
    have hint_m : Integrable (fun u : ℝ ↦
        referenceSurvival (fun _ ↦ r) (t / (u * Real.exp (inner ℝ β x₀))))
        ((P[|X ⁻¹' {x₀}]).map U) := by rwa [hU_law]
    rw [← integral_map hU_meas.aemeasurable hint_m.aestronglyMeasurable, hU_law,
      expAFTMixingMeasure, integral_add_measure
        (hint_g.mono_measure (Measure.le_add_right le_rfl))
        (hint_g.mono_measure (Measure.le_add_left le_rfl)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      smul_eq_mul, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div,
      referenceSurvival_const (div_nonneg ht (mul_pos one_pos (Real.exp_pos _)).le),
      referenceSurvival_const (div_nonneg ht (mul_pos two_pos (Real.exp_pos _)).le), one_mul]
    simp only [mul_div_assoc]
  have hcdf : ∀ z : ℝ, ProbabilityTheory.cdf ((expMeasure r).map (Real.log ∘ expAFTT₀)) z =
      1 - Real.exp (-r * Real.exp z) := fun z ↦ by
    rw [aft_error_cdf_eq (expMeasure r) hT₀_meas
      (fun e ↦ by dsimp [expAFTT₀]; split_ifs with h <;> [exact h; exact one_pos])
      (fun s hs ↦ expMeasure_real_Ioi_expAFTT₀ hr hs) z,
      referenceSurvival_const (Real.exp_pos z).le, neg_mul]
  exact ⟨hdet, hsuff, hx_ne, hU_law, hgroup, hcdf⟩
end ConcreteExample

end Papers.arxiv_2603_24276
