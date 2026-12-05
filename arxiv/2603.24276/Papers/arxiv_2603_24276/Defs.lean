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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Individual Hazard Mechanisms and Deterministic Survival Trajectories

Formalization of Section 2.1 of Xijia Liu, `arXiv:2603.24276v1`: individual hazard mechanisms,
hierarchical `(C, Φ)` and constant-rate instantiations, cumulative hazard `H_θ`, and individual
survival trajectories `S_θ(t) = exp(-H_θ(t))`.

## Main declarations

- `Papers.arxiv_2603_24276.IndividualHazardMechanism`: latent random mechanism `Θ : Ω → ΘSpace`
  paired with a jointly measurable nonnegative locally integrable hazard map `ΘSpace → ℝ → ℝ`.
- `Papers.arxiv_2603_24276.IndividualHazardMechanism.hierarchical`,
  `Papers.arxiv_2603_24276.IndividualHazardMechanism.ofRate`: hierarchical class-parameter
  `(C, Φ)` mechanisms and constant-rate exponential mechanisms.
- `Papers.arxiv_2603_24276.IndividualHazardMechanism.individualCumHazard`,
  `Papers.arxiv_2603_24276.IndividualHazardMechanism.individualSurvival`: deterministic
  cumulative hazard `H_θ(t) = ∫ u in 0..t, h_θ(u)` and survival trajectory `S_θ(t) = exp(-H_θ(t))`,
  with positivity, antitonicity, continuity, measurability, and FTC derivative identities.

## Source correspondence

- `M0_arXiv_v1_afterSS.tex:225-239`: Definition (Individual hazard mechanism).
- `M0_arXiv_v1_afterSS.tex:241-290`: Remarks on mechanism space versus function space,
  hierarchical `(C, Φ)` representation, cumulative hazard `H_Θ`, conditional survival `S_Θ`,
  and mechanism stability.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2603_24276

/-- An individual hazard mechanism on a measurable space `Ω` with mechanism space `ΘSpace`: a
measurable random element `mech : Ω → ΘSpace` together with a jointly measurable mapping
`hazard : ΘSpace → ℝ → ℝ` whose trajectories `hazard θ` are nonnegative and locally integrable on
`[0, ∞)`. -/
@[ext]
structure IndividualHazardMechanism (Ω ΘSpace : Type*) [MeasurableSpace Ω]
    [MeasurableSpace ΘSpace] where
  /-- Latent mechanism random element `Θ : Ω → ΘSpace`. -/
  mech : Ω → ΘSpace
  /-- Deterministic hazard-trajectory generator `ℋ : ΘSpace → (ℝ → ℝ)`. -/
  hazard : ΘSpace → ℝ → ℝ
  /-- Measurability of the latent mechanism `Θ`. -/
  measurable_mech : Measurable mech
  /-- Joint measurability of `(θ, t) ↦ h_θ(t)`. -/
  measurable_hazard : Measurable (Function.uncurry hazard)
  /-- Nonnegativity of every induced hazard trajectory on `[0, ∞)`. -/
  hazard_nonneg : ∀ θ : ΘSpace, ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ hazard θ t
  /-- Local integrability of every induced hazard trajectory on `[0, t]` for `t ≥ 0`. -/
  hazard_intervalIntegrable :
    ∀ θ : ΘSpace, ∀ ⦃t : ℝ⦄, 0 ≤ t → IntervalIntegrable (hazard θ) volume 0 t

variable {Ω ΘSpace : Type*} [MeasurableSpace Ω] [MeasurableSpace ΘSpace]

/-- Evaluation of `hazard` at a fixed time `t` is measurable on the mechanism space. -/
@[fun_prop]
theorem IndividualHazardMechanism.measurable_hazard_apply
    (M : IndividualHazardMechanism Ω ΘSpace) (t : ℝ) :
    Measurable (fun θ ↦ M.hazard θ t) := by
  exact M.measurable_hazard.comp (Measurable.prodMk measurable_id measurable_const)

/-- For each fixed mechanism `θ`, the trajectory `t ↦ M.hazard θ t` is Borel measurable. -/
@[fun_prop]
theorem IndividualHazardMechanism.measurable_hazard_time
    (M : IndividualHazardMechanism Ω ΘSpace) (θ : ΘSpace) :
    Measurable (M.hazard θ) := by
  exact M.measurable_hazard.comp (Measurable.prodMk measurable_const measurable_id)

/-- The generator `M.hazard : ΘSpace → (ℝ → ℝ)` is measurable into the product σ-algebra. -/
@[fun_prop]
theorem IndividualHazardMechanism.measurable_hazard_pi
    (M : IndividualHazardMechanism Ω ΘSpace) :
    Measurable M.hazard := by
  exact measurable_pi_iff.mpr M.measurable_hazard_apply

/-- The random hazard value `ω ↦ M.hazard (M.mech ω) t` at fixed `t` is measurable on `Ω`. -/
@[fun_prop]
theorem IndividualHazardMechanism.measurable_hazard_comp_mech
    (M : IndividualHazardMechanism Ω ΘSpace) (t : ℝ) :
    Measurable (fun ω ↦ M.hazard (M.mech ω) t) := by
  exact (M.measurable_hazard_apply t).comp M.measurable_mech

/-- Hierarchical two-component hazard mechanism `Θ = (C, Φ)` where `C` selects a qualitative hazard
class and `Φ` specifies within-class parameters, inducing `h_{(c, φ)}(t) = h c φ t`. -/
def IndividualHazardMechanism.hierarchical {CSpace ΦSpace : Type*}
    [MeasurableSpace CSpace] [MeasurableSpace ΦSpace]
    (C : Ω → CSpace) (Φ : Ω → ΦSpace) (h : CSpace → ΦSpace → ℝ → ℝ)
    (hC : Measurable C) (hΦ : Measurable Φ)
    (hh : Measurable (fun p : (CSpace × ΦSpace) × ℝ ↦ h p.1.1 p.1.2 p.2))
    (hnonneg : ∀ (c : CSpace) (φ : ΦSpace), ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ h c φ t)
    (hint : ∀ (c : CSpace) (φ : ΦSpace), ∀ ⦃t : ℝ⦄, 0 ≤ t →
      IntervalIntegrable (h c φ) volume 0 t) :
    IndividualHazardMechanism Ω (CSpace × ΦSpace) where
  mech ω := (C ω, Φ ω)
  hazard p t := h p.1 p.2 t
  measurable_mech := hC.prodMk hΦ
  measurable_hazard := hh
  hazard_nonneg p _ ht := hnonneg p.1 p.2 ht
  hazard_intervalIntegrable p _ ht := hint p.1 p.2 ht

@[simp, grind =]
theorem IndividualHazardMechanism.hierarchical_mech {CSpace ΦSpace : Type*}
    [MeasurableSpace CSpace] [MeasurableSpace ΦSpace]
    (C : Ω → CSpace) (Φ : Ω → ΦSpace) (h : CSpace → ΦSpace → ℝ → ℝ)
    (hC : Measurable C) (hΦ : Measurable Φ)
    (hh : Measurable (fun p : (CSpace × ΦSpace) × ℝ ↦ h p.1.1 p.1.2 p.2))
    (hnonneg : ∀ (c : CSpace) (φ : ΦSpace), ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ h c φ t)
    (hint : ∀ (c : CSpace) (φ : ΦSpace), ∀ ⦃t : ℝ⦄, 0 ≤ t →
      IntervalIntegrable (h c φ) volume 0 t) (ω : Ω) :
    (IndividualHazardMechanism.hierarchical C Φ h hC hΦ hh hnonneg hint).mech ω = (C ω, Φ ω) := by
  rfl

@[simp, grind =]
theorem IndividualHazardMechanism.hierarchical_hazard {CSpace ΦSpace : Type*}
    [MeasurableSpace CSpace] [MeasurableSpace ΦSpace]
    (C : Ω → CSpace) (Φ : Ω → ΦSpace) (h : CSpace → ΦSpace → ℝ → ℝ)
    (hC : Measurable C) (hΦ : Measurable Φ)
    (hh : Measurable (fun p : (CSpace × ΦSpace) × ℝ ↦ h p.1.1 p.1.2 p.2))
    (hnonneg : ∀ (c : CSpace) (φ : ΦSpace), ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ h c φ t)
    (hint : ∀ (c : CSpace) (φ : ΦSpace), ∀ ⦃t : ℝ⦄, 0 ≤ t →
      IntervalIntegrable (h c φ) volume 0 t) (c : CSpace) (φ : ΦSpace) (t : ℝ) :
    (IndividualHazardMechanism.hierarchical C Φ h hC hΦ hh hnonneg hint).hazard (c, φ) t =
      h c φ t := by
  rfl

/-- Constant-rate individual hazard mechanism `h_θ(t) = rate θ` for a measurable nonnegative rate
map `rate : ΘSpace → ℝ`. -/
def IndividualHazardMechanism.ofRate (Θ : Ω → ΘSpace) (rate : ΘSpace → ℝ)
    (hΘ : Measurable Θ) (hrate : Measurable rate) (hnonneg : ∀ θ, 0 ≤ rate θ) :
    IndividualHazardMechanism Ω ΘSpace where
  mech := Θ
  hazard θ _ := rate θ
  measurable_mech := hΘ
  measurable_hazard := hrate.comp measurable_fst
  hazard_nonneg θ _ _ := hnonneg θ
  hazard_intervalIntegrable _ _ _ := intervalIntegrable_const

@[simp, grind =]
theorem IndividualHazardMechanism.ofRate_mech (Θ : Ω → ΘSpace) (rate : ΘSpace → ℝ)
    (hΘ : Measurable Θ) (hrate : Measurable rate) (hnonneg : ∀ θ, 0 ≤ rate θ) :
    (IndividualHazardMechanism.ofRate Θ rate hΘ hrate hnonneg).mech = Θ := by
  rfl

@[simp, grind =]
theorem IndividualHazardMechanism.ofRate_hazard (Θ : Ω → ΘSpace) (rate : ΘSpace → ℝ)
    (hΘ : Measurable Θ) (hrate : Measurable rate) (hnonneg : ∀ θ, 0 ≤ rate θ)
    (θ : ΘSpace) (t : ℝ) :
    (IndividualHazardMechanism.ofRate Θ rate hΘ hrate hnonneg).hazard θ t = rate θ := by
  rfl

/-- Cumulative hazard `H_θ(t) = ∫ u in 0..t, h_θ(u)` for `t ≥ 0` (and `0` for `t < 0`). -/
noncomputable def IndividualHazardMechanism.individualCumHazard
    (M : IndividualHazardMechanism Ω ΘSpace) (θ : ΘSpace) (t : ℝ) : ℝ :=
  if 0 ≤ t then ∫ u in (0 : ℝ)..t, M.hazard θ u else 0

theorem IndividualHazardMechanism.individualCumHazard_def
    (M : IndividualHazardMechanism Ω ΘSpace) (θ : ΘSpace) (t : ℝ) :
    M.individualCumHazard θ t = if 0 ≤ t then ∫ u in (0 : ℝ)..t, M.hazard θ u else 0 := by
  rfl

theorem IndividualHazardMechanism.individualCumHazard_of_nonneg
    (M : IndividualHazardMechanism Ω ΘSpace) (θ : ΘSpace) {t : ℝ} (ht : 0 ≤ t) :
    M.individualCumHazard θ t = ∫ u in (0 : ℝ)..t, M.hazard θ u := by
  rw [individualCumHazard_def, ite_eq_left ht]

theorem IndividualHazardMechanism.individualCumHazard_of_neg
    (M : IndividualHazardMechanism Ω ΘSpace) (θ : ΘSpace) {t : ℝ} (ht : t < 0) :
    M.individualCumHazard θ t = 0 := by
  rw [individualCumHazard_def, ite_eq_right (not_le.mpr ht)]

@[simp, grind =]
theorem IndividualHazardMechanism.individualCumHazard_zero
    (M : IndividualHazardMechanism Ω ΘSpace) (θ : ΘSpace) :
    M.individualCumHazard θ 0 = 0 := by
  simp [IndividualHazardMechanism.individualCumHazard]

@[simp, grind =]
theorem IndividualHazardMechanism.individualCumHazard_ofRate
    (Θ : Ω → ΘSpace) (rate : ΘSpace → ℝ) (hΘ : Measurable Θ) (hrate : Measurable rate)
    (hnonneg : ∀ θ, 0 ≤ rate θ) (θ : ΘSpace) {t : ℝ} (ht : 0 ≤ t) :
    (IndividualHazardMechanism.ofRate Θ rate hΘ hrate hnonneg).individualCumHazard θ t =
      rate θ * t := by
  rw [individualCumHazard_of_nonneg _ _ ht]
  simp [mul_comm]

/-- Cumulative hazard is everywhere nonnegative on `ℝ`. -/
theorem IndividualHazardMechanism.individualCumHazard_nonneg
    (M : IndividualHazardMechanism Ω ΘSpace) (θ : ΘSpace) (t : ℝ) :
    0 ≤ M.individualCumHazard θ t := by
  by_cases ht : 0 ≤ t
  · rw [M.individualCumHazard_of_nonneg θ ht]
    exact intervalIntegral.integral_nonneg ht fun u hu ↦ M.hazard_nonneg θ hu.1
  · rw [M.individualCumHazard_of_neg θ (not_le.mp ht)]

/-- Cumulative hazard `t ↦ H_θ(t)` is monotone on `ℝ`. -/
theorem IndividualHazardMechanism.monotone_individualCumHazard
    (M : IndividualHazardMechanism Ω ΘSpace) (θ : ΘSpace) :
    Monotone (M.individualCumHazard θ) := by
  intro s t hst
  by_cases ht : 0 ≤ t
  · by_cases hs : 0 ≤ s
    · have hs_mem : s ∈ Set.uIcc 0 t := Set.mem_uIcc_of_le hs hst
      rw [M.individualCumHazard_of_nonneg θ hs, M.individualCumHazard_of_nonneg θ ht,
        ← intervalIntegral.integral_add_adjacent_intervals (M.hazard_intervalIntegrable θ hs)
          ((M.hazard_intervalIntegrable θ ht).mono_set (Set.uIcc_subset_uIcc_right hs_mem))]
      have hsub : 0 ≤ ∫ u in s..t, M.hazard θ u :=
        intervalIntegral.integral_nonneg hst fun u hu ↦ M.hazard_nonneg θ (hs.trans hu.1)
      linarith
    · rw [M.individualCumHazard_of_neg θ (not_le.mp hs)]
      exact M.individualCumHazard_nonneg θ t
  · have ht' : t < 0 := not_le.mp ht
    rw [M.individualCumHazard_of_neg θ (hst.trans_lt ht'), M.individualCumHazard_of_neg θ ht']

/-- Cumulative hazard `t ↦ H_θ(t)` is continuous on `ℝ`. -/
@[fun_prop]
theorem IndividualHazardMechanism.continuous_individualCumHazard
    (M : IndividualHazardMechanism Ω ΘSpace) (θ : ΘSpace) :
    Continuous (M.individualCumHazard θ) := by
  have hcont_Ici : ContinuousOn (fun t ↦ ∫ u in (0 : ℝ)..t, M.hazard θ u) (Set.Ici 0) := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have hT : 0 ≤ t + 1 := by linarith
    have hint : IntervalIntegrable (M.hazard θ) volume 0 (t + 1) :=
      M.hazard_intervalIntegrable θ hT
    have hcont_uIcc := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    have hmem : t ∈ Set.uIcc 0 (t + 1) := Set.mem_uIcc_of_le ht0 (by linarith)
    have hnhds : Set.uIcc 0 (t + 1) ∈ 𝓝[Set.Ici 0] t := by
      rw [Set.uIcc_of_le hT]
      exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Set.Iio (t + 1), isOpen_Iio.mem_nhds (Set.mem_Iio.mpr (by linarith)),
          fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
    exact (hcont_uIcc t hmem).mono_of_mem_nhdsWithin hnhds
  exact continuous_if_le continuous_const continuous_id hcont_Ici continuousOn_const
    (fun t ht ↦ by subst ht; simp)

/-- At fixed `t`, the cumulative hazard `θ ↦ H_θ(t)` is measurable on `ΘSpace`. -/
@[fun_prop]
theorem IndividualHazardMechanism.measurable_individualCumHazard
    (M : IndividualHazardMechanism Ω ΘSpace) (t : ℝ) :
    Measurable (fun θ ↦ M.individualCumHazard θ t) := by
  by_cases ht : 0 ≤ t
  · have heq : (fun θ ↦ M.individualCumHazard θ t) =
        fun θ ↦ ∫ u in Set.Ioc 0 t, M.hazard θ u := by
      ext θ
      rw [M.individualCumHazard_of_nonneg θ ht, intervalIntegral.integral_of_le ht]
    rw [heq]
    exact M.measurable_hazard.stronglyMeasurable.integral_prod_right'.measurable
  · have heq : (fun θ ↦ M.individualCumHazard θ t) = fun _ ↦ 0 := by
      ext θ; exact M.individualCumHazard_of_neg θ (not_le.mp ht)
    rw [heq]
    exact measurable_const

/-- Deterministic individual survival curve `S_θ(t) = exp(-H_θ(t))`. -/
noncomputable def IndividualHazardMechanism.individualSurvival
    (M : IndividualHazardMechanism Ω ΘSpace) (θ : ΘSpace) (t : ℝ) : ℝ :=
  Real.exp (-M.individualCumHazard θ t)

theorem IndividualHazardMechanism.individualSurvival_def
    (M : IndividualHazardMechanism Ω ΘSpace) (θ : ΘSpace) (t : ℝ) :
    M.individualSurvival θ t = Real.exp (-M.individualCumHazard θ t) := by
  rfl

theorem IndividualHazardMechanism.individualSurvival_of_nonneg
    (M : IndividualHazardMechanism Ω ΘSpace) (θ : ΘSpace) {t : ℝ} (ht : 0 ≤ t) :
    M.individualSurvival θ t = Real.exp (-∫ u in (0 : ℝ)..t, M.hazard θ u) := by
  rw [individualSurvival_def, M.individualCumHazard_of_nonneg θ ht]

theorem IndividualHazardMechanism.individualSurvival_of_neg
    (M : IndividualHazardMechanism Ω ΘSpace) (θ : ΘSpace) {t : ℝ} (ht : t < 0) :
    M.individualSurvival θ t = 1 := by
  rw [individualSurvival_def, M.individualCumHazard_of_neg θ ht, neg_zero, Real.exp_zero]

@[simp, grind =]
theorem IndividualHazardMechanism.individualSurvival_zero
    (M : IndividualHazardMechanism Ω ΘSpace) (θ : ΘSpace) :
    M.individualSurvival θ 0 = 1 := by
  simp [IndividualHazardMechanism.individualSurvival]

@[simp, grind =]
theorem IndividualHazardMechanism.individualSurvival_ofRate
    (Θ : Ω → ΘSpace) (rate : ΘSpace → ℝ) (hΘ : Measurable Θ) (hrate : Measurable rate)
    (hnonneg : ∀ θ, 0 ≤ rate θ) (θ : ΘSpace) {t : ℝ} (ht : 0 ≤ t) :
    (IndividualHazardMechanism.ofRate Θ rate hΘ hrate hnonneg).individualSurvival θ t =
      Real.exp (-(rate θ * t)) := by
  rw [individualSurvival_def, individualCumHazard_ofRate _ _ _ _ _ _ ht]

/-- Every individual survival value `S_θ(t)` is strictly positive. -/
theorem IndividualHazardMechanism.individualSurvival_pos
    (M : IndividualHazardMechanism Ω ΘSpace) (θ : ΘSpace) (t : ℝ) :
    0 < M.individualSurvival θ t := by
  exact Real.exp_pos _

/-- Every individual survival value `S_θ(t)` is bounded above by `1`. -/
theorem IndividualHazardMechanism.individualSurvival_le_one
    (M : IndividualHazardMechanism Ω ΘSpace) (θ : ΘSpace) (t : ℝ) :
    M.individualSurvival θ t ≤ 1 := by
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (M.individualCumHazard_nonneg θ t))

/-- Every individual survival trajectory `t ↦ S_θ(t)` is antitone on `ℝ`. -/
theorem IndividualHazardMechanism.antitone_individualSurvival
    (M : IndividualHazardMechanism Ω ΘSpace) (θ : ΘSpace) :
    Antitone (M.individualSurvival θ) := by
  intro _ _ hst
  exact Real.exp_le_exp.mpr (neg_le_neg (M.monotone_individualCumHazard θ hst))

/-- Every individual survival trajectory `t ↦ S_θ(t)` is continuous on `ℝ`. -/
@[fun_prop]
theorem IndividualHazardMechanism.continuous_individualSurvival
    (M : IndividualHazardMechanism Ω ΘSpace) (θ : ΘSpace) :
    Continuous (M.individualSurvival θ) := by
  exact Real.continuous_exp.comp (M.continuous_individualCumHazard θ).neg

/-- At fixed `t`, `θ ↦ S_θ(t)` is measurable on `ΘSpace`. -/
@[fun_prop]
theorem IndividualHazardMechanism.measurable_individualSurvival
    (M : IndividualHazardMechanism Ω ΘSpace) (t : ℝ) :
    Measurable (fun θ ↦ M.individualSurvival θ t) := by
  exact Real.continuous_exp.measurable.comp (M.measurable_individualCumHazard t).neg

/-- On any finite measure `ν` on `ΘSpace`, `θ ↦ S_θ(t)` is integrable. -/
theorem IndividualHazardMechanism.integrable_individualSurvival
    (M : IndividualHazardMechanism Ω ΘSpace) (ν : Measure ΘSpace) [IsFiniteMeasure ν] (t : ℝ) :
    Integrable (fun θ ↦ M.individualSurvival θ t) ν := by
  refine Integrable.of_mem_Icc 0 1 (M.measurable_individualSurvival t).aemeasurable
    (Eventually.of_forall fun θ ↦
      ⟨(M.individualSurvival_pos θ t).le, M.individualSurvival_le_one θ t⟩)

/-- On any finite measure `P` on `Ω`, `ω ↦ S_{Θ(ω)}(t)` is integrable. -/
theorem IndividualHazardMechanism.integrable_individualSurvival_comp
    (M : IndividualHazardMechanism Ω ΘSpace) (P : Measure Ω) [IsFiniteMeasure P] (t : ℝ) :
    Integrable (fun ω ↦ M.individualSurvival (M.mech ω) t) P := by
  refine Integrable.of_mem_Icc 0 1
    ((M.measurable_individualSurvival t).comp M.measurable_mech).aemeasurable
    (Eventually.of_forall fun ω ↦
      ⟨(M.individualSurvival_pos (M.mech ω) t).le, M.individualSurvival_le_one (M.mech ω) t⟩)

/-- Fundamental theorem of calculus for `H_θ`: at any `t > 0` where `M.hazard θ` is continuous,
`H_θ` has derivative `M.hazard θ t`. -/
theorem IndividualHazardMechanism.hasDerivAt_individualCumHazard
    (M : IndividualHazardMechanism Ω ΘSpace) (θ : ΘSpace) {t : ℝ} (ht : 0 < t)
    (hcont : ContinuousAt (M.hazard θ) t) :
    HasDerivAt (M.individualCumHazard θ) (M.hazard θ t) t := by
  have hderiv : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, M.hazard θ s) (M.hazard θ t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (M.hazard_intervalIntegrable θ ht.le)
      (M.measurable_hazard_time θ).stronglyMeasurable.stronglyMeasurableAtFilter hcont
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
  exact M.individualCumHazard_of_nonneg θ (mem_Ioi.mp hu).le

/-- Chain rule for `S_θ`: at any `t > 0` where `M.hazard θ` is continuous,
`d/dt S_θ(t) = -h_θ(t) S_θ(t)`. -/
theorem IndividualHazardMechanism.hasDerivAt_individualSurvival
    (M : IndividualHazardMechanism Ω ΘSpace) (θ : ΘSpace) {t : ℝ} (ht : 0 < t)
    (hcont : ContinuousAt (M.hazard θ) t) :
    HasDerivAt (M.individualSurvival θ) (-M.hazard θ t * M.individualSurvival θ t) t := by
  have h := ((M.hasDerivAt_individualCumHazard θ ht hcont).neg).exp
  exact h.congr_deriv (by rw [M.individualSurvival_def, Pi.neg_apply]; ring)

/-- Right-hand derivative of `S_θ` at any `t ≥ 0` where `M.hazard θ` is right-continuous:
`d⁺/dt S_θ(t) = -h_θ(t) S_θ(t)`. -/
theorem IndividualHazardMechanism.hasDerivWithinAt_individualSurvival_Ici
    (M : IndividualHazardMechanism Ω ΘSpace) (θ : ΘSpace) {t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousWithinAt (M.hazard θ) (Set.Ici t) t) :
    HasDerivWithinAt (M.individualSurvival θ)
      (-M.hazard θ t * M.individualSurvival θ t) (Set.Ici t) t := by
  have hmeas : StronglyMeasurableAtFilter (M.hazard θ) (𝓝[Set.Ioi t] t) volume :=
    (M.measurable_hazard_time θ).stronglyMeasurable.stronglyMeasurableAtFilter
  have hIci_int : HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, M.hazard θ s)
      (M.hazard θ t) (Set.Ici t) t :=
    intervalIntegral.integral_hasDerivWithinAt_right
      (M.hazard_intervalIntegrable θ ht) hmeas (hcont.mono Set.Ioi_subset_Ici_self)
  have hH : HasDerivWithinAt (M.individualCumHazard θ) (M.hazard θ t) (Set.Ici t) t :=
    hIci_int.congr (fun u hu ↦ M.individualCumHazard_of_nonneg θ (ht.trans hu))
      (M.individualCumHazard_of_nonneg θ ht)
  exact hH.neg.exp.congr_deriv (by rw [M.individualSurvival_def, Pi.neg_apply]; ring)

end Papers.arxiv_2603_24276
