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

public import PaperLib.Statistics.Survival.Defs
public import PaperLib.Statistics.Survival.HazardAging
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2603_24276.Defs

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Observable Information, Mechanism Sufficiency, and Group-Level Survival Functionals

Formalization of Section 2.2.1 and the observable/mechanism-level survival and hazard functionals of
Xijia Liu, `arXiv:2603.24276v1` (Sections 2.2–2.3), together with canonical bridges to
`ProbabilityTheory.survivalFun`, `ProbabilityTheory.cumHazardFun`, `ProbabilityTheory.hazardRate`,
and `ProbabilityTheory.CondIndepFun`, plus the universal Cox–Meyer canonical event-time realization.

## Main declarations

- `Papers.arxiv_2603_24276.condMechanismKernel`,
  `Papers.arxiv_2603_24276.condMechanismLaw`: regular conditional mechanism kernel
  `ProbabilityTheory.condDistrib` and fiber conditional mechanism distribution given `X = x`.
- `Papers.arxiv_2603_24276.MechanismDeterminesSurvival`,
  `Papers.arxiv_2603_24276.MechanismSufficiency`: conditional survival law
  `ℙ(T > t | Θ = θ) = S_θ(t)` and conditional independence `T ⟂ X | Θ` (with equivalence to
  `ProbabilityTheory.CondIndepFun` on standard Borel spaces).
- `Papers.arxiv_2603_24276.popSurvival`, `Papers.arxiv_2603_24276.groupSurvival`,
  `Papers.arxiv_2603_24276.observableHazard`, `Papers.arxiv_2603_24276.riskSetCondLaw`,
  `Papers.arxiv_2603_24276.riskSetHazardExpectation`,
  `Papers.arxiv_2603_24276.mechanismAvgHazard`: population/group survival, observable hazard,
  risk-set posterior law, and mechanism-level average hazard, bridged to
  `ProbabilityTheory.survivalFun`, `ProbabilityTheory.cumHazardFun`, and
  `ProbabilityTheory.hazardRate`.
- `Papers.arxiv_2603_24276.canonicalEventTime`,
  `Papers.arxiv_2603_24276.canonicalEventTime_realizes_mechanism`: universal Cox–Meyer
  event-time construction proving joint satisfiability of `MechanismDeterminesSurvival` and
  `MechanismSufficiency` for any individual hazard mechanism and observable covariate.

## Source correspondence

- `M0_arXiv_v1_afterSS.tex:306-364`: Definition (Observable information), regular conditional
  mechanism distribution, and mechanism sufficiency `T ⟂ X | Θ`.
- `M0_arXiv_v1_afterSS.tex:371-428`: `\label{thm:representation}` and `\label{eq:mechanism-average}`
  population/group survival and hazard functionals.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2603_24276

/-! ### 1. Observable information, conditional mechanism laws, and mechanism sufficiency -/

section ObservableInformationMeasurable

variable {Ω ΘSpace XSpace : Type*} [MeasurableSpace Ω] [MeasurableSpace ΘSpace]
  [MeasurableSpace XSpace]

/-- Regular conditional mechanism distribution `ℙ_Θ(· | X)` as a Markov kernel from covariate space
`XSpace` to mechanism space `ΘSpace` (`ProbabilityTheory.condDistrib M.mech X P`). -/
noncomputable def condMechanismKernel [StandardBorelSpace ΘSpace] [Nonempty ΘSpace]
    (M : IndividualHazardMechanism Ω ΘSpace) (X : Ω → XSpace)
    (P : Measure Ω) [IsFiniteMeasure P] : Kernel XSpace ΘSpace :=
  ProbabilityTheory.condDistrib M.mech X P

theorem condMechanismKernel_def [StandardBorelSpace ΘSpace] [Nonempty ΘSpace]
    (M : IndividualHazardMechanism Ω ΘSpace) (X : Ω → XSpace)
    (P : Measure Ω) [IsFiniteMeasure P] :
    condMechanismKernel M X P = ProbabilityTheory.condDistrib M.mech X P := by
  rfl

end ObservableInformationMeasurable

section FiberConditioning

variable {Ω ΘSpace XSpace : Type*} [MeasurableSpace Ω] [MeasurableSpace ΘSpace]

/-- Conditional mechanism distribution `ℙ_Θ(· | X = x)` on the covariate fiber `{X = x}`. -/
noncomputable def condMechanismLaw (M : IndividualHazardMechanism Ω ΘSpace)
    (X : Ω → XSpace) (P : Measure Ω) (x : XSpace) : Measure ΘSpace :=
  (P[|X ⁻¹' {x}]).map M.mech

theorem condMechanismLaw_def (M : IndividualHazardMechanism Ω ΘSpace)
    (X : Ω → XSpace) (P : Measure Ω) (x : XSpace) :
    condMechanismLaw M X P x = (P[|X ⁻¹' {x}]).map M.mech := by
  rfl

/-- Whenever `P (X ⁻¹' {x}) ≠ 0` on a finite measure space, `condMechanismLaw M X P x` is a
probability measure on `ΘSpace`. -/
theorem isProbabilityMeasure_condMechanismLaw (M : IndividualHazardMechanism Ω ΘSpace)
    (X : Ω → XSpace) (P : Measure Ω) [IsFiniteMeasure P] {x : XSpace}
    (hx : P (X ⁻¹' {x}) ≠ 0) :
    IsProbabilityMeasure (condMechanismLaw M X P x) := by
  have _ : IsProbabilityMeasure (P[|X ⁻¹' {x}]) := cond_isProbabilityMeasure hx
  exact (Measure.isProbabilityMeasure_map_iff M.measurable_mech.aemeasurable).mpr inferInstance

end FiberConditioning

section MechanismLaws

variable {Ω ΘSpace XSpace : Type*} [MeasurableSpace Ω] [MeasurableSpace ΘSpace]
  [MeasurableSpace XSpace]

/-- On standard Borel mechanism spaces and covariate spaces with measurable singletons, the regular
conditional kernel `condMechanismKernel` agrees with `condMechanismLaw` at every covariate value `x`
with `P (X ⁻¹' {x}) ≠ 0`. -/
theorem condMechanismKernel_apply_eq_condMechanismLaw
    [StandardBorelSpace ΘSpace] [Nonempty ΘSpace] [MeasurableSingletonClass XSpace]
    (M : IndividualHazardMechanism Ω ΘSpace) {X : Ω → XSpace} (hX : Measurable X)
    (P : Measure Ω) [IsFiniteMeasure P] {x : XSpace} (hx : P (X ⁻¹' {x}) ≠ 0) :
    condMechanismKernel M X P x = condMechanismLaw M X P x := by
  have hx_map : P.map X {x} ≠ 0 := by rwa [Measure.map_apply hX (measurableSet_singleton x)]
  ext s hs
  rw [condMechanismKernel_def,
    ProbabilityTheory.condDistrib_apply_of_ne_zero hX M.measurable_mech x hx_map s,
    condMechanismLaw_def, Measure.map_apply M.measurable_mech hs,
    Measure.map_apply hX (measurableSet_singleton x),
    Measure.map_apply (hX.prodMk M.measurable_mech) ((measurableSet_singleton x).prod hs),
    cond_apply (hX (measurableSet_singleton x))]
  rfl

/-- Conditional survival specification `ℙ(T > t | Θ = θ) = S_θ(t)`: `T : Ω → ℝ≥0∞` is measurable
and for every `t ≥ 0` and measurable mechanism event `C ⊆ ΘSpace`,
`P.real (Θ ⁻¹' C ∩ {T > t}) = ∫ ω in Θ ⁻¹' C, S_{Θ(ω)}(t) ∂P`. -/
def MechanismDeterminesSurvival (M : IndividualHazardMechanism Ω ΘSpace)
    (T : Ω → ℝ≥0∞) (P : Measure Ω) : Prop :=
  Measurable T ∧ ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃C : Set ΘSpace⦄, MeasurableSet C →
    P.real (M.mech ⁻¹' C ∩ {ω | ENNReal.ofReal t < T ω}) =
      ∫ ω in M.mech ⁻¹' C, M.individualSurvival (M.mech ω) t ∂P

theorem mechanismDeterminesSurvival_def (M : IndividualHazardMechanism Ω ΘSpace)
    (T : Ω → ℝ≥0∞) (P : Measure Ω) :
    MechanismDeterminesSurvival M T P ↔
      Measurable T ∧ ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃C : Set ΘSpace⦄, MeasurableSet C →
        P.real (M.mech ⁻¹' C ∩ {ω | ENNReal.ofReal t < T ω}) =
          ∫ ω in M.mech ⁻¹' C, M.individualSurvival (M.mech ω) t ∂P := by
  rfl

/-- Characterization of `MechanismDeterminesSurvival` via `MeasureTheory.condExp` on `σ(Θ)`. -/
theorem mechanismDeterminesSurvival_iff_condExp (M : IndividualHazardMechanism Ω ΘSpace)
    (T : Ω → ℝ≥0∞) (P : Measure Ω) [IsFiniteMeasure P] :
    MechanismDeterminesSurvival M T P ↔
      Measurable T ∧ ∀ ⦃t : ℝ⦄, 0 ≤ t →
        P⟦{ω | ENNReal.ofReal t < T ω} | MeasurableSpace.comap M.mech ‹_›⟧ =ᵐ[P]
          fun ω ↦ M.individualSurvival (M.mech ω) t := by
  refine and_congr_right fun hT ↦ ⟨fun h t ht ↦ ?_, fun h t ht C hC ↦ ?_⟩
  · have hmeasE : MeasurableSet {ω | ENNReal.ofReal t < T ω} := hT measurableSet_Ioi
    have hsm : StronglyMeasurable[MeasurableSpace.comap M.mech ‹_›]
        (fun ω ↦ M.individualSurvival (M.mech ω) t) :=
      (M.measurable_individualSurvival t).stronglyMeasurable.comp_measurable
        (Measurable.of_comap_le le_rfl)
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq M.measurable_mech.comap_le
      ((integrable_const (1 : ℝ)).indicator hmeasE)
      (fun _ _ _ ↦ (M.integrable_individualSurvival_comp P t).integrableOn) ?_
      hsm.aestronglyMeasurable
    rintro _ ⟨C, hC, rfl⟩ _
    rw [setIntegral_indicator hmeasE, setIntegral_const, smul_eq_mul, mul_one]
    exact (h ht hC).symm
  · have hmeasE : MeasurableSet {ω | ENNReal.ofReal t < T ω} := hT measurableSet_Ioi
    have hcond := h ht
    have hC_comap : MeasurableSet[MeasurableSpace.comap M.mech ‹_›] (M.mech ⁻¹' C) :=
      ⟨C, hC, rfl⟩
    have hint : Integrable (Set.indicator {ω | ENNReal.ofReal t < T ω} fun _ ↦ (1 : ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator hmeasE
    have heq := setIntegral_condExp M.measurable_mech.comap_le hint hC_comap
    have hrhs : ∫ x in M.mech ⁻¹' C,
        Set.indicator {ω | ENNReal.ofReal t < T ω} (fun _ ↦ (1 : ℝ)) x ∂P =
        P.real (M.mech ⁻¹' C ∩ {ω | ENNReal.ofReal t < T ω}) := by
      rw [setIntegral_indicator hmeasE, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
    rw [hrhs] at heq
    rw [← heq]
    exact setIntegral_congr_ae (M.measurable_mech hC) (hcond.mono fun _ hω _ ↦ hω)

/-- Mechanism sufficiency `T ⟂ X | Θ`: conditional on the σ-algebra generated by `Θ`, the event
time `T` and observable information `X` are conditionally independent. -/
def MechanismSufficiency (M : IndividualHazardMechanism Ω ΘSpace)
    (T : Ω → ℝ≥0∞) (X : Ω → XSpace) (P : Measure Ω) : Prop :=
  ∀ ⦃A : Set ℝ≥0∞⦄, MeasurableSet A → ∀ ⦃B : Set XSpace⦄, MeasurableSet B →
    P⟦T ⁻¹' A ∩ X ⁻¹' B | MeasurableSpace.comap M.mech ‹_›⟧ =ᵐ[P]
      P⟦T ⁻¹' A | MeasurableSpace.comap M.mech ‹_›⟧ *
        P⟦X ⁻¹' B | MeasurableSpace.comap M.mech ‹_›⟧

theorem mechanismSufficiency_def (M : IndividualHazardMechanism Ω ΘSpace)
    (T : Ω → ℝ≥0∞) (X : Ω → XSpace) (P : Measure Ω) :
    MechanismSufficiency M T X P ↔
      ∀ ⦃A : Set ℝ≥0∞⦄, MeasurableSet A → ∀ ⦃B : Set XSpace⦄, MeasurableSet B →
        P⟦T ⁻¹' A ∩ X ⁻¹' B | MeasurableSpace.comap M.mech ‹_›⟧ =ᵐ[P]
          P⟦T ⁻¹' A | MeasurableSpace.comap M.mech ‹_›⟧ *
            P⟦X ⁻¹' B | MeasurableSpace.comap M.mech ‹_›⟧ := by
  rfl

/-- On standard Borel probability spaces, `MechanismSufficiency` is equivalent to Mathlib's
canonical conditional independence `T ⟂ᵢ[M.mech, M.measurable_mech; P] X`
(`ProbabilityTheory.CondIndepFun`). -/
@[simp]
theorem mechanismSufficiency_iff_condIndepFun [StandardBorelSpace Ω]
    (M : IndividualHazardMechanism Ω ΘSpace) {T : Ω → ℝ≥0∞} {X : Ω → XSpace}
    (hT : Measurable T) (hX : Measurable X) (P : Measure Ω) [IsFiniteMeasure P] :
    MechanismSufficiency M T X P ↔ (T ⟂ᵢ[M.mech, M.measurable_mech; P] X) := by
  rw [ProbabilityTheory.condIndepFun_iff_condExp_inter_preimage_eq_mul
    (hm' := M.measurable_mech.comap_le) hT hX, mechanismSufficiency_def]
  exact ⟨fun h s t hs ht ↦ h hs ht, fun h s hs t ht ↦ h s t hs ht⟩

end MechanismLaws

/-! ### 2. Population and group-level survival and hazard functionals -/

section SurvivalFunctionals

variable {Ω ΘSpace XSpace : Type*} [MeasurableSpace Ω] [MeasurableSpace ΘSpace]

/-- Population-level survival function `S(t) = ℙ(T > t)` (`M0_arXiv_v1_afterSS.tex:380`). -/
noncomputable def popSurvival (P : Measure Ω) (T : Ω → ℝ≥0∞) (t : ℝ) : ℝ :=
  P.real {ω | ENNReal.ofReal t < T ω}

theorem popSurvival_def (P : Measure Ω) (T : Ω → ℝ≥0∞) (t : ℝ) :
    popSurvival P T t = P.real {ω | ENNReal.ofReal t < T ω} := by
  rfl

/-- Group-level survival function `S(t | x) = ℙ(T > t | X = x)` (`M0_arXiv_v1_afterSS.tex:394`). -/
noncomputable def groupSurvival (P : Measure Ω) (T : Ω → ℝ≥0∞)
    (X : Ω → XSpace) (x : XSpace) (t : ℝ) : ℝ :=
  (P[|X ⁻¹' {x}]).real {ω | ENNReal.ofReal t < T ω}

theorem groupSurvival_def (P : Measure Ω) (T : Ω → ℝ≥0∞)
    (X : Ω → XSpace) (x : XSpace) (t : ℝ) :
    groupSurvival P T X x t = (P[|X ⁻¹' {x}]).real {ω | ENNReal.ofReal t < T ω} := by
  rfl

/-- Group-level (observable) hazard `h_obs(t | x) = -(d⁺/dt) log S(t | x)`
(`M0_arXiv_v1_afterSS.tex:105-107, 401-403`). -/
noncomputable def observableHazard (P : Measure Ω) (T : Ω → ℝ≥0∞)
    (X : Ω → XSpace) (x : XSpace) (t : ℝ) : ℝ :=
  -derivWithin (fun u ↦ Real.log (groupSurvival P T X x u)) (Set.Ici t) t

theorem observableHazard_def (P : Measure Ω) (T : Ω → ℝ≥0∞)
    (X : Ω → XSpace) (x : XSpace) (t : ℝ) :
    observableHazard P T X x t =
      -derivWithin (fun u ↦ Real.log (groupSurvival P T X x u)) (Set.Ici t) t := by
  rfl

/-- Risk-set conditional mechanism distribution `ℙ(Θ ∈ · | T ≥ t, X = x)`
(`M0_arXiv_v1_afterSS.tex:951`). -/
noncomputable def riskSetCondLaw (M : IndividualHazardMechanism Ω ΘSpace)
    (P : Measure Ω) (T : Ω → ℝ≥0∞) (X : Ω → XSpace) (x : XSpace) (t : ℝ) : Measure ΘSpace :=
  (P[|{ω | ENNReal.ofReal t ≤ T ω} ∩ X ⁻¹' {x}]).map M.mech

theorem riskSetCondLaw_def (M : IndividualHazardMechanism Ω ΘSpace)
    (P : Measure Ω) (T : Ω → ℝ≥0∞) (X : Ω → XSpace) (x : XSpace) (t : ℝ) :
    riskSetCondLaw M P T X x t =
      (P[|{ω | ENNReal.ofReal t ≤ T ω} ∩ X ⁻¹' {x}]).map M.mech := by
  rfl

/-- Risk-set conditional expectation `𝔼[h_Θ(t) | T ≥ t, X = x]` (`M0_arXiv_v1_afterSS.tex:405`). -/
noncomputable def riskSetHazardExpectation (M : IndividualHazardMechanism Ω ΘSpace)
    (P : Measure Ω) (T : Ω → ℝ≥0∞) (X : Ω → XSpace) (x : XSpace) (t : ℝ) : ℝ :=
  ∫ ω, M.hazard (M.mech ω) t ∂(P[|{ω | ENNReal.ofReal t ≤ T ω} ∩ X ⁻¹' {x}])

theorem riskSetHazardExpectation_def (M : IndividualHazardMechanism Ω ΘSpace)
    (P : Measure Ω) (T : Ω → ℝ≥0∞) (X : Ω → XSpace) (x : XSpace) (t : ℝ) :
    riskSetHazardExpectation M P T X x t =
      ∫ ω, M.hazard (M.mech ω) t ∂(P[|{ω | ENNReal.ofReal t ≤ T ω} ∩ X ⁻¹' {x}]) := by
  rfl

/-- Conditional mechanism-level average hazard `h̄(t | x) = ∫ h_θ(t) ℙ_Θ(dθ | X = x)`
(`M0_arXiv_v1_afterSS.tex:422-426`, `\label{eq:mechanism-average}`). -/
noncomputable def mechanismAvgHazard (M : IndividualHazardMechanism Ω ΘSpace)
    (P : Measure Ω) (X : Ω → XSpace) (x : XSpace) (t : ℝ) : ℝ :=
  ∫ θ, M.hazard θ t ∂(condMechanismLaw M X P x)

theorem mechanismAvgHazard_def (M : IndividualHazardMechanism Ω ΘSpace)
    (P : Measure Ω) (X : Ω → XSpace) (x : XSpace) (t : ℝ) :
    mechanismAvgHazard M P X x t = ∫ θ, M.hazard θ t ∂(condMechanismLaw M X P x) := by
  rfl

/-- Equivalence of the mechanism-space integral and the conditional expectation `𝔼[h_Θ(t) | X = x]`
in `\label{eq:mechanism-average}`. -/
theorem mechanismAvgHazard_eq_cond_integral (M : IndividualHazardMechanism Ω ΘSpace)
    (P : Measure Ω) (X : Ω → XSpace) (x : XSpace) (t : ℝ) :
    mechanismAvgHazard M P X x t = ∫ ω, M.hazard (M.mech ω) t ∂(P[|X ⁻¹' {x}]) := by
  rw [mechanismAvgHazard_def, condMechanismLaw_def,
    integral_map M.measurable_mech.aemeasurable
      (M.measurable_hazard_apply t).aestronglyMeasurable]

/-! ### 3. Bridges to canonical `ProbabilityTheory.survivalFun`, `cumHazardFun`, `hazardRate` -/

/-- For any real-valued event time `T_real : Ω → ℝ` embedded via `ENNReal.ofReal`, `popSurvival`
at `t ≥ 0` agrees with `ProbabilityTheory.survivalFun (P.map T_real) t`. -/
theorem popSurvival_ofReal_eq_survivalFun (P : Measure Ω) [IsProbabilityMeasure P]
    {T_real : Ω → ℝ} (hT : Measurable T_real) {t : ℝ} (ht : 0 ≤ t) :
    popSurvival P (fun ω ↦ ENNReal.ofReal (T_real ω)) t =
      ProbabilityTheory.survivalFun (P.map T_real) t := by
  have hset : {ω | ENNReal.ofReal t < ENNReal.ofReal (T_real ω)} = T_real ⁻¹' Set.Ioi t := by
    ext ω
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht
  have _ : IsProbabilityMeasure (P.map T_real) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  rw [popSurvival_def, hset, ProbabilityTheory.survivalFun_def, ProbabilityTheory.cdf_eq_real,
    ← Set.compl_Iic, Set.preimage_compl, measureReal_compl (hT measurableSet_Iic), probReal_univ,
    map_measureReal_apply hT measurableSet_Iic]

/-- For any real-valued event time `T_real : Ω → ℝ` embedded via `ENNReal.ofReal`, `groupSurvival`
at `t ≥ 0` on a positive-probability fiber `{X = x}` agrees with
`ProbabilityTheory.survivalFun ((P[|X ⁻¹' {x}]).map T_real) t`. -/
theorem groupSurvival_ofReal_eq_survivalFun (P : Measure Ω) [IsFiniteMeasure P]
    {T_real : Ω → ℝ} (hT : Measurable T_real) {X : Ω → XSpace} {x : XSpace}
    (hx : P (X ⁻¹' {x}) ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    groupSurvival P (fun ω ↦ ENNReal.ofReal (T_real ω)) X x t =
      ProbabilityTheory.survivalFun ((P[|X ⁻¹' {x}]).map T_real) t := by
  have _ : IsProbabilityMeasure (P[|X ⁻¹' {x}]) := cond_isProbabilityMeasure hx
  exact popSurvival_ofReal_eq_survivalFun (P[|X ⁻¹' {x}]) hT ht

/-- For every `t ≥ 0` on a positive-probability fiber `{X = x}`, `observableHazard` agrees
unconditionally with `ProbabilityTheory.hazardRate ((P[|X ⁻¹' {x}]).map T_real) t`. -/
theorem observableHazard_ofReal_eq_hazardRate (P : Measure Ω) [IsFiniteMeasure P]
    {T_real : Ω → ℝ} (hT : Measurable T_real) {X : Ω → XSpace} {x : XSpace}
    (hx : P (X ⁻¹' {x}) ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    observableHazard P (fun ω ↦ ENNReal.ofReal (T_real ω)) X x t =
      ProbabilityTheory.hazardRate ((P[|X ⁻¹' {x}]).map T_real) t := by
  set μx := (P[|X ⁻¹' {x}]).map T_real
  have hcongr : Set.EqOn
      (fun u ↦ Real.log (groupSurvival P (fun ω ↦ ENNReal.ofReal (T_real ω)) X x u))
      (fun u ↦ -ProbabilityTheory.cumHazardFun μx u) (Set.Ici t) := fun u hu ↦ by
    dsimp only
    rw [groupSurvival_ofReal_eq_survivalFun P hT hx (ht.trans hu),
      ProbabilityTheory.cumHazardFun_def, neg_neg]
  rw [observableHazard_def, ProbabilityTheory.hazardRate_def,
    derivWithin_congr hcongr (hcongr self_mem_Ici)]
  by_cases hd : DifferentiableWithinAt ℝ (ProbabilityTheory.cumHazardFun μx) (Set.Ici t) t
  · have hdn : derivWithin (fun u ↦ -ProbabilityTheory.cumHazardFun μx u) (Set.Ici t) t =
        -derivWithin (ProbabilityTheory.cumHazardFun μx) (Set.Ici t) t :=
      (hd.hasDerivWithinAt.neg).derivWithin (uniqueDiffWithinAt_Ici t)
    rw [hdn, neg_neg]
  · have hd' : ¬ DifferentiableWithinAt ℝ
        (fun u ↦ -ProbabilityTheory.cumHazardFun μx u) (Set.Ici t) t := by
      intro h; apply hd
      simpa using h.neg
    rw [derivWithin_zero_of_not_differentiableWithinAt hd,
      derivWithin_zero_of_not_differentiableWithinAt hd', neg_zero]

end SurvivalFunctionals

/-! ### 4. Universal Cox–Meyer canonical event-time realization (joint non-vacuity) -/

section CanonicalRealization

variable {Ω ΘSpace XSpace : Type*} [MeasurableSpace Ω] [MeasurableSpace ΘSpace]
  [MeasurableSpace XSpace]

/-- Canonical Cox–Meyer event time `T(ω, e) = ⨆ (q : ℚ) (_ : 0 ≤ q ∧ H_{Θ(ω)}(q) < e), ofReal q`
on the product space `Ω × ℝ` equipped with `P.prod (expMeasure 1)`. -/
noncomputable def canonicalEventTime (M : IndividualHazardMechanism Ω ΘSpace)
    (p : Ω × ℝ) : ℝ≥0∞ :=
  ⨆ (q : {q : ℚ // (0 : ℝ) ≤ q}),
    if M.individualCumHazard (M.mech p.1) (q : ℝ) < p.2 then ENNReal.ofReal (q : ℝ) else 0

/-- Lifted individual hazard mechanism on `Ω × ℝ` projecting through `Prod.fst`. -/
def IndividualHazardMechanism.prodFst (M : IndividualHazardMechanism Ω ΘSpace) :
    IndividualHazardMechanism (Ω × ℝ) ΘSpace where
  mech p := M.mech p.1
  hazard := M.hazard
  measurable_mech := M.measurable_mech.comp measurable_fst
  measurable_hazard := M.measurable_hazard
  hazard_nonneg := M.hazard_nonneg
  hazard_intervalIntegrable := M.hazard_intervalIntegrable

@[simp, grind =]
theorem IndividualHazardMechanism.prodFst_mech (M : IndividualHazardMechanism Ω ΘSpace)
    (p : Ω × ℝ) : M.prodFst.mech p = M.mech p.1 := by
  rfl

@[simp, grind =]
theorem IndividualHazardMechanism.prodFst_hazard (M : IndividualHazardMechanism Ω ΘSpace) :
    M.prodFst.hazard = M.hazard := by
  rfl

@[simp, grind =]
theorem IndividualHazardMechanism.prodFst_individualSurvival
    (M : IndividualHazardMechanism Ω ΘSpace) (θ : ΘSpace) (t : ℝ) :
    M.prodFst.individualSurvival θ t = M.individualSurvival θ t := by
  simp [IndividualHazardMechanism.individualSurvival_def,
    IndividualHazardMechanism.individualCumHazard_def]

private theorem ofReal_lt_canonicalEventTime_iff (M : IndividualHazardMechanism Ω ΘSpace)
    (p : Ω × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal t < canonicalEventTime M p ↔
      M.individualCumHazard (M.mech p.1) t < p.2 := by
  rw [canonicalEventTime, lt_iSup_iff]
  constructor
  · rintro ⟨⟨q, _⟩, hlt⟩
    split_ifs at hlt with hqe
    · have htq : t < (q : ℝ) := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mp hlt
      exact (M.monotone_individualCumHazard (M.mech p.1) htq.le).trans_lt hqe
    · exact (not_lt_zero hlt).elim
  · intro hte
    have hcont : ContinuousAt (M.individualCumHazard (M.mech p.1)) t :=
      (M.continuous_individualCumHazard (M.mech p.1)).continuousAt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (p.2 -
      M.individualCumHazard (M.mech p.1) t) (sub_pos.mpr hte)
    obtain ⟨q, htq, _⟩ := exists_rat_btwn (lt_add_of_pos_right t hδ)
    have hq_nonneg : (0 : ℝ) ≤ q := ht.trans htq.le
    have hdist : dist (q : ℝ) t < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htq)]
      linarith
    have hqe : M.individualCumHazard (M.mech p.1) (q : ℝ) < p.2 := by
      have hd := abs_lt.mp (Real.dist_eq _ _ ▸ hball hdist)
      linarith
    refine ⟨⟨q, hq_nonneg⟩, ?_⟩
    rw [ite_eq_left hqe]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mpr htq

/-- `canonicalEventTime M` is Borel measurable on `Ω × ℝ`. -/
@[fun_prop]
theorem measurable_canonicalEventTime (M : IndividualHazardMechanism Ω ΘSpace) :
    Measurable (canonicalEventTime M) := by
  refine Measurable.iSup fun q ↦ Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_lt
    ((M.measurable_individualCumHazard (q : ℝ)).comp (M.measurable_mech.comp measurable_fst))
    measurable_snd

/-- Every `IndividualHazardMechanism` and measurable covariate `X` admit a canonical probability
space realization `(Ω × ℝ, P.prod (expMeasure 1))` simultaneously satisfying
`MechanismDeterminesSurvival` and `MechanismSufficiency`. -/
theorem canonicalEventTime_realizes_mechanism (M : IndividualHazardMechanism Ω ΘSpace)
    {X : Ω → XSpace} (hX : Measurable X) (P : Measure Ω) [IsProbabilityMeasure P] :
    MechanismDeterminesSurvival M.prodFst (canonicalEventTime M)
        (P.prod (ProbabilityTheory.expMeasure 1)) ∧
      MechanismSufficiency M.prodFst (canonicalEventTime M) (fun p ↦ X p.1)
        (P.prod (ProbabilityTheory.expMeasure 1)) := by
  set Q := ProbabilityTheory.expMeasure 1
  have _ : IsProbabilityMeasure Q :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  have hdet : MechanismDeterminesSurvival M.prodFst (canonicalEventTime M) (P.prod Q) := by
    refine ⟨measurable_canonicalEventTime M, fun t ht C hC ↦ ?_⟩
    have hset : M.prodFst.mech ⁻¹' C ∩ {p | ENNReal.ofReal t < canonicalEventTime M p} =
        {p : Ω × ℝ | p.1 ∈ M.mech ⁻¹' C ∧ M.individualCumHazard (M.mech p.1) t < p.2} := by
      ext p
      simp [ofReal_lt_canonicalEventTime_iff M p ht]
    have hmeasS : MeasurableSet
        {p : Ω × ℝ | p.1 ∈ M.mech ⁻¹' C ∧ M.individualCumHazard (M.mech p.1) t < p.2} :=
      ((M.measurable_mech hC).preimage measurable_fst).inter
        (measurableSet_lt
          ((M.measurable_individualCumHazard t).comp (M.measurable_mech.comp measurable_fst))
          measurable_snd)
    rw [hset, measureReal_def, Measure.prod_apply hmeasS]
    have hslice : ∀ ω : Ω,
        Q (Prod.mk ω ⁻¹'
          {p : Ω × ℝ | p.1 ∈ M.mech ⁻¹' C ∧ M.individualCumHazard (M.mech p.1) t < p.2}) =
          (M.mech ⁻¹' C).indicator
            (fun ω' ↦ ENNReal.ofReal (M.individualSurvival (M.mech ω') t)) ω := by
      intro ω
      by_cases hω : ω ∈ M.mech ⁻¹' C
      · have hω' : M.mech ω ∈ C := hω
        have hpre : Prod.mk ω ⁻¹'
            {p : Ω × ℝ | p.1 ∈ M.mech ⁻¹' C ∧ M.individualCumHazard (M.mech p.1) t < p.2} =
            Set.Ioi (M.individualCumHazard (M.mech ω) t) := by
          ext e
          simp [hω']
        rw [hpre, Set.indicator_of_mem hω]
        have hsurv : Q.real (Set.Ioi (M.individualCumHazard (M.mech ω) t)) =
            M.individualSurvival (M.mech ω) t := by
          have hH := M.individualCumHazard_nonneg (M.mech ω) t
          rw [TauCeti.Probability.measureReal_Ioi_expMeasure (by norm_num : (0 : ℝ) < 1),
            ite_eq_left hH, one_mul,
            IndividualHazardMechanism.individualSurvival_def]
        rw [measureReal_def] at hsurv
        rw [← hsurv, ENNReal.ofReal_toReal (measure_ne_top Q _)]
      · have hω' : M.mech ω ∉ C := hω
        have hpre : Prod.mk ω ⁻¹'
            {p : Ω × ℝ | p.1 ∈ M.mech ⁻¹' C ∧ M.individualCumHazard (M.mech p.1) t < p.2} = ∅ := by
          ext e
          simp [hω']
        rw [hpre, measure_empty, Set.indicator_of_notMem hω]
    simp_rw [hslice]
    have h_ind_meas : Measurable (fun ω ↦
        ENNReal.ofReal (M.individualSurvival (M.mech ω) t)) :=
      ENNReal.measurable_ofReal.comp ((M.measurable_individualSurvival t).comp M.measurable_mech)
    rw [lintegral_indicator (M.measurable_mech hC),
      ← integral_toReal h_ind_meas.aemeasurable
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hprod_int : ∫ p in M.prodFst.mech ⁻¹' C, M.prodFst.individualSurvival
        (M.prodFst.mech p) t ∂(P.prod Q) =
        ∫ ω in M.mech ⁻¹' C, M.individualSurvival (M.mech ω) t ∂P := by
      have heq : M.prodFst.mech ⁻¹' C = (M.mech ⁻¹' C) ×ˢ (Set.univ : Set ℝ) := by ext p; simp
      have hmul : (fun p : Ω × ℝ ↦ M.prodFst.individualSurvival (M.prodFst.mech p) t) =
          fun p : Ω × ℝ ↦ M.individualSurvival (M.mech p.1) t * (1 : ℝ) := by
        ext p; simp
      rw [heq, hmul]
      have hsp := MeasureTheory.setIntegral_prod_mul (μ := P) (ν := Q)
        (fun ω : Ω ↦ M.individualSurvival (M.mech ω) t) (fun _ : ℝ ↦ (1 : ℝ))
        (M.mech ⁻¹' C) (Set.univ : Set ℝ)
      rw [hsp]
      simp [probReal_univ]
    rw [hprod_int]
    refine setIntegral_congr_fun (M.measurable_mech hC) fun ω _ ↦ ?_
    exact ENNReal.toReal_ofReal (M.individualSurvival_pos (M.mech ω) t).le
  refine ⟨hdet, fun A hA B hB ↦ ?_⟩
  have hmΘ : MeasurableSpace.comap M.prodFst.mech ‹_› ≤ _ :=
    M.prodFst.measurable_mech.comap_le
  set gT : ΘSpace → ℝ := fun θ ↦ Q.real {e : ℝ |
    (⨆ (q : {q : ℚ // (0 : ℝ) ≤ q}),
      if M.individualCumHazard θ (q : ℝ) < e then ENNReal.ofReal (q : ℝ) else 0) ∈ A}
  have hgT_meas : Measurable gT := by
    have h_inner : Measurable (fun p : ΘSpace × ℝ ↦
        ⨆ (q : {q : ℚ // (0 : ℝ) ≤ q}),
          if M.individualCumHazard p.1 (q : ℝ) < p.2 then ENNReal.ofReal (q : ℝ) else 0) :=
      Measurable.iSup fun q ↦ Measurable.ite
        (measurableSet_lt ((M.measurable_individualCumHazard (q : ℝ)).comp measurable_fst)
          measurable_snd)
        measurable_const measurable_const
    have hsetA : MeasurableSet {p : ΘSpace × ℝ |
        (⨆ (q : {q : ℚ // (0 : ℝ) ≤ q}),
          if M.individualCumHazard p.1 (q : ℝ) < p.2 then ENNReal.ofReal (q : ℝ) else 0) ∈ A} :=
      h_inner hA
    exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hsetA)
  have hsm_gT : StronglyMeasurable[MeasurableSpace.comap M.prodFst.mech ‹_›]
      (fun p : Ω × ℝ ↦ gT (M.prodFst.mech p)) :=
    hgT_meas.stronglyMeasurable.comp_measurable
      (Measurable.of_comap_le (m₁ := MeasurableSpace.comap M.prodFst.mech ‹_›) le_rfl)
  have hint_gT : Integrable (fun p : Ω × ℝ ↦ gT (M.prodFst.mech p)) (P.prod Q) :=
    Integrable.of_mem_Icc 0 1 (hgT_meas.comp M.prodFst.measurable_mech).aemeasurable
      (Eventually.of_forall fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
  have hcondT : (P.prod Q)⟦canonicalEventTime M ⁻¹' A |
      MeasurableSpace.comap M.prodFst.mech ‹_›⟧ =ᵐ[P.prod Q]
      fun p ↦ gT (M.prodFst.mech p) := by
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hmΘ
      ((integrable_const (1 : ℝ)).indicator ((measurable_canonicalEventTime M) hA))
      (fun _ _ _ ↦ hint_gT.integrableOn) ?_ hsm_gT.aestronglyMeasurable
    rintro _ ⟨C, hC, rfl⟩ _
    rw [setIntegral_indicator ((measurable_canonicalEventTime M) hA), setIntegral_const,
      smul_eq_mul, mul_one]
    have hmeas_inter : MeasurableSet (M.prodFst.mech ⁻¹' C ∩ canonicalEventTime M ⁻¹' A) :=
      (M.prodFst.measurable_mech hC).inter ((measurable_canonicalEventTime M) hA)
    rw [measureReal_def, Measure.prod_apply hmeas_inter]
    have hsliceA : ∀ ω : Ω,
        Q (Prod.mk ω ⁻¹' (M.prodFst.mech ⁻¹' C ∩ canonicalEventTime M ⁻¹' A)) =
          (M.mech ⁻¹' C).indicator (fun ω' ↦ ENNReal.ofReal (gT (M.mech ω'))) ω := by
      intro ω
      by_cases hω : ω ∈ M.mech ⁻¹' C
      · have hω' : M.mech ω ∈ C := hω
        rw [Set.indicator_of_mem hω]
        have hpre : Prod.mk ω ⁻¹' (M.prodFst.mech ⁻¹' C ∩ canonicalEventTime M ⁻¹' A) =
            {e : ℝ | (⨆ (q : {q : ℚ // (0 : ℝ) ≤ q}),
              if M.individualCumHazard (M.mech ω) (q : ℝ) < e then
                ENNReal.ofReal (q : ℝ) else 0) ∈ A} := by
          ext e
          simp [canonicalEventTime, hω']
        rw [hpre]
        dsimp only [gT]
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top Q _)]
      · have hω' : M.mech ω ∉ C := hω
        have hpre : Prod.mk ω ⁻¹' (M.prodFst.mech ⁻¹' C ∩ canonicalEventTime M ⁻¹' A) = ∅ := by
          ext e
          simp [hω']
        rw [hpre, measure_empty, Set.indicator_of_notMem hω]
    simp_rw [hsliceA]
    have hgT_enn : Measurable (fun ω ↦ ENNReal.ofReal (gT (M.mech ω))) :=
      ENNReal.measurable_ofReal.comp (hgT_meas.comp M.measurable_mech)
    rw [lintegral_indicator (M.measurable_mech hC),
      ← integral_toReal hgT_enn.aemeasurable (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hprod_gT : ∫ p in M.prodFst.mech ⁻¹' C, gT (M.prodFst.mech p) ∂(P.prod Q) =
        ∫ ω in M.mech ⁻¹' C, gT (M.mech ω) ∂P := by
      have heq : M.prodFst.mech ⁻¹' C = (M.mech ⁻¹' C) ×ˢ (Set.univ : Set ℝ) := by ext p; simp
      have hmul : (fun p : Ω × ℝ ↦ gT (M.prodFst.mech p)) =
          fun p : Ω × ℝ ↦ gT (M.mech p.1) * (1 : ℝ) := by
        ext p; simp
      rw [heq, hmul]
      have hsp := MeasureTheory.setIntegral_prod_mul (μ := P) (ν := Q)
        (fun ω : Ω ↦ gT (M.mech ω)) (fun _ : ℝ ↦ (1 : ℝ))
        (M.mech ⁻¹' C) (Set.univ : Set ℝ)
      rw [hsp]
      simp [probReal_univ]
    rw [hprod_gT]
    exact (setIntegral_congr_fun (M.measurable_mech hC) fun ω _ ↦
      ENNReal.toReal_ofReal measureReal_nonneg).symm
  have hint_X : Integrable (Set.indicator ((fun p : Ω × ℝ ↦ X p.1) ⁻¹' B) fun _ ↦ (1 : ℝ))
      (P.prod Q) :=
    (integrable_const (1 : ℝ)).indicator (hX.comp measurable_fst hB)
  have hint_prod : Integrable
      (fun p : Ω × ℝ ↦ gT (M.prodFst.mech p) *
        Set.indicator ((fun p' : Ω × ℝ ↦ X p'.1) ⁻¹' B) (fun _ ↦ (1 : ℝ)) p) (P.prod Q) := by
    refine Integrable.of_mem_Icc 0 1
      ((hgT_meas.comp M.prodFst.measurable_mech).mul
        (measurable_const.indicator (hX.comp measurable_fst hB))).aemeasurable
      (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ (fun p' : Ω × ℝ ↦ X p'.1) ⁻¹' B
    · rw [Set.indicator_of_mem hp, mul_one]
      exact ⟨measureReal_nonneg, measureReal_le_one⟩
    · simp [hp]
  have hpull : (P.prod Q)[fun p : Ω × ℝ ↦ gT (M.prodFst.mech p) *
      Set.indicator ((fun p' : Ω × ℝ ↦ X p'.1) ⁻¹' B) (fun _ ↦ (1 : ℝ)) p |
        MeasurableSpace.comap M.prodFst.mech ‹_›] =ᵐ[P.prod Q]
      (fun p ↦ gT (M.prodFst.mech p)) *
        (P.prod Q)⟦(fun p' : Ω × ℝ ↦ X p'.1) ⁻¹' B |
          MeasurableSpace.comap M.prodFst.mech ‹_›⟧ :=
    condExp_mul_of_stronglyMeasurable_left hsm_gT hint_prod hint_X
  have hmeas_AB : MeasurableSet
      (canonicalEventTime M ⁻¹' A ∩ (fun p : Ω × ℝ ↦ X p.1) ⁻¹' B) :=
    ((measurable_canonicalEventTime M) hA).inter (hX.comp measurable_fst hB)
  have hlhs : (P.prod Q)⟦canonicalEventTime M ⁻¹' A ∩ (fun p : Ω × ℝ ↦ X p.1) ⁻¹' B |
      MeasurableSpace.comap M.prodFst.mech ‹_›⟧ =ᵐ[P.prod Q]
      (P.prod Q)[fun p : Ω × ℝ ↦ gT (M.prodFst.mech p) *
        Set.indicator ((fun p' : Ω × ℝ ↦ X p'.1) ⁻¹' B) (fun _ ↦ (1 : ℝ)) p |
          MeasurableSpace.comap M.prodFst.mech ‹_›] := by
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hmΘ
      ((integrable_const (1 : ℝ)).indicator hmeas_AB)
      (fun _ _ _ ↦ integrable_condExp.integrableOn) ?_
      stronglyMeasurable_condExp.aestronglyMeasurable
    rintro _ ⟨C, hC, rfl⟩ _
    rw [setIntegral_condExp hmΘ hint_prod ⟨C, hC, rfl⟩,
      setIntegral_indicator hmeas_AB, setIntegral_const, smul_eq_mul, mul_one]
    have hmeas_inter3 : MeasurableSet
        (M.prodFst.mech ⁻¹' C ∩
          (canonicalEventTime M ⁻¹' A ∩ (fun p : Ω × ℝ ↦ X p.1) ⁻¹' B)) :=
      (M.prodFst.measurable_mech hC).inter hmeas_AB
    rw [measureReal_def, Measure.prod_apply hmeas_inter3]
    set D : Set Ω := M.mech ⁻¹' C ∩ X ⁻¹' B
    have hD : MeasurableSet D := (M.measurable_mech hC).inter (hX hB)
    have hslice3 : ∀ ω : Ω,
        Q (Prod.mk ω ⁻¹'
          (M.prodFst.mech ⁻¹' C ∩
            (canonicalEventTime M ⁻¹' A ∩ (fun p : Ω × ℝ ↦ X p.1) ⁻¹' B))) =
          D.indicator (fun ω' ↦ ENNReal.ofReal (gT (M.mech ω'))) ω := by
      intro ω
      by_cases hω : ω ∈ D
      · have hωC : M.mech ω ∈ C := hω.1
        have hωB : X ω ∈ B := hω.2
        rw [Set.indicator_of_mem hω]
        have hpre : Prod.mk ω ⁻¹'
            (M.prodFst.mech ⁻¹' C ∩
              (canonicalEventTime M ⁻¹' A ∩ (fun p : Ω × ℝ ↦ X p.1) ⁻¹' B)) =
            {e : ℝ | (⨆ (q : {q : ℚ // (0 : ℝ) ≤ q}),
              if M.individualCumHazard (M.mech ω) (q : ℝ) < e then
                ENNReal.ofReal (q : ℝ) else 0) ∈ A} := by
          ext e
          simp [canonicalEventTime, hωC, hωB]
        rw [hpre]
        dsimp only [gT]
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top Q _)]
      · have hpre : Prod.mk ω ⁻¹'
            (M.prodFst.mech ⁻¹' C ∩
              (canonicalEventTime M ⁻¹' A ∩ (fun p : Ω × ℝ ↦ X p.1) ⁻¹' B)) = ∅ := by
          ext e
          simp only [Set.mem_preimage, Set.mem_inter_iff, IndividualHazardMechanism.prodFst_mech,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro h1 _ h3
          exact hω ⟨h1, h3⟩
        rw [hpre, measure_empty, Set.indicator_of_notMem hω]
    simp_rw [hslice3]
    have hgT_enn : Measurable (fun ω ↦ ENNReal.ofReal (gT (M.mech ω))) :=
      ENNReal.measurable_ofReal.comp (hgT_meas.comp M.measurable_mech)
    rw [lintegral_indicator hD,
      ← integral_toReal hgT_enn.aemeasurable
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hprod_D : ∫ p in M.prodFst.mech ⁻¹' C,
        gT (M.prodFst.mech p) *
          Set.indicator ((fun p' : Ω × ℝ ↦ X p'.1) ⁻¹' B) (fun _ ↦ (1 : ℝ)) p ∂(P.prod Q) =
        ∫ ω in D, gT (M.mech ω) ∂P := by
      have h_ind_eq : (fun p : Ω × ℝ ↦ Set.indicator (M.prodFst.mech ⁻¹' C)
            (fun q ↦ gT (M.prodFst.mech q) *
              Set.indicator ((fun p' : Ω × ℝ ↦ X p'.1) ⁻¹' B) (fun _ ↦ (1 : ℝ)) q) p) =
          Set.indicator (D ×ˢ (Set.univ : Set ℝ))
            (fun q : Ω × ℝ ↦ gT (M.mech q.1) * (1 : ℝ)) := by
        ext p
        by_cases hpC : p.1 ∈ M.mech ⁻¹' C <;> by_cases hpB : p.1 ∈ X ⁻¹' B
        · have hpC' : M.mech p.1 ∈ C := hpC
          have hpB' : X p.1 ∈ B := hpB
          have hpD : p ∈ D ×ˢ (Set.univ : Set ℝ) := ⟨⟨hpC, hpB⟩, trivial⟩
          simp [hpC', hpB', hpD]
        · have hpB' : X p.1 ∉ B := hpB
          have hpD : p ∉ D ×ˢ (Set.univ : Set ℝ) := fun h ↦ hpB h.1.2
          simp [hpB', hpD]
        · have hpC' : M.mech p.1 ∉ C := hpC
          have hpD : p ∉ D ×ˢ (Set.univ : Set ℝ) := fun h ↦ hpC h.1.1
          simp [hpC', hpD]
        · have hpC' : M.mech p.1 ∉ C := hpC
          have hpD : p ∉ D ×ˢ (Set.univ : Set ℝ) := fun h ↦ hpC h.1.1
          simp [hpC', hpD]
      rw [← integral_indicator (M.prodFst.measurable_mech hC), h_ind_eq,
        integral_indicator (hD.prod MeasurableSet.univ)]
      have hsp := MeasureTheory.setIntegral_prod_mul (μ := P) (ν := Q)
        (fun ω : Ω ↦ gT (M.mech ω)) (fun _ : ℝ ↦ (1 : ℝ))
        D (Set.univ : Set ℝ)
      rw [hsp]
      simp [probReal_univ]
    rw [hprod_D]
    exact (setIntegral_congr_fun hD fun ω _ ↦ ENNReal.toReal_ofReal measureReal_nonneg).symm
  refine hlhs.trans (hpull.trans ?_)
  exact Filter.EventuallyEq.mul hcondT.symm Filter.EventuallyEq.rfl

end CanonicalRealization

end Papers.arxiv_2603_24276
