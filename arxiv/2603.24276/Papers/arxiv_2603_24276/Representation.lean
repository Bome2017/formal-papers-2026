module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xijia Liu, "Rethinking Individual Risk and
   Aggregation in Survival Analysis: A Latent Mechanism Framework", arXiv:2603.24276 (v1),
   https://arxiv.org/abs/2603.24276. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2603_24276.ObservableInfo

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Representation of Observable Survival and Hazard and Mechanism-Level Averages

Sections 2.2.2–2.3 and Appendix A of Xijia Liu (`arXiv:2603.24276v1`): survival representations,
Bayesian risk-set updating, observable hazard, domination counterexample, and mechanism averages.

## Main declarations
- `joint_mech_cov_gt_eq_setIntegral`, `measure_eq_ofReal_zero`, `joint_mech_cov_ge_eq_setIntegral`,
  `condExp_gt_eq_condExp_individualSurvival`: joint survival and conditional expectation identities.
- `popSurvival_eq_expectation`, `popSurvival_pos`, `groupSurvival_eq_integral_condMechanismLaw`,
  `groupSurvival_pos`: population and group-level survival representations and positivity.
- `riskSetCondLaw_eq_withDensity`, `riskSetHazardExpectation_eq_div`,
  `observableHazard_eq_riskSetHazardExpectation`,
  `exists_differentiable_groupSurvival_observableHazard_ne`: Bayesian update, observable hazard, and
  domination counterexample.
- `observableHazard_eq_mechanismAvgHazard_of_dirac`, `twoRateMechanism`,
  `observableHazard_lt_mechanismAvgHazard_of_twoRate`: mechanism-level average comparisons.

## Source correspondence
- `M0_arXiv_v1_afterSS.tex:371-450`, `890-963` (`\label{thm:representation}`,
  `\label{eq:mechanism-average}`, `\label{proof:thm_representation}`).

## Formalization notes
- `M0_arXiv_v1_afterSS.tex:399-406`, `934` (`\label{thm:representation}`(iii)): Differentiability
  of `S(t | x)` alone does not justify interchanging differentiation and expectation;
  `exists_differentiable_groupSurvival_observableHazard_ne` gives `h_{\mathrm{obs}}(1 | x) = 2 / 31`
  with `𝔼[h_Θ(1) | T ≥ 1, X = x] = 0`, repaired in `observableHazard_eq_riskSetHazardExpectation`.
-/
public section
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2603_24276

/-! ### 1. Joint survival and risk-set probability identities -/
section JointIdentities
variable {Ω ΘSpace XSpace : Type*} [MeasurableSpace Ω] [MeasurableSpace ΘSpace]
  [MeasurableSpace XSpace] (M : IndividualHazardMechanism Ω ΘSpace) {T : Ω → ℝ≥0∞}
  {X : Ω → XSpace} (P : Measure Ω) [IsFiniteMeasure P] (hdet : MechanismDeterminesSurvival M T P)
include hdet
/-- Joint probability of `Θ ∈ C`, `T > t`, and `X ∈ B` as the set integral of `S_Θ(t)`. -/
theorem joint_mech_cov_gt_eq_setIntegral (hsuff : MechanismSufficiency M T X P) (hX : Measurable X)
    {t : ℝ} (ht : 0 ≤ t) {C : Set ΘSpace} (hC : MeasurableSet C) {B : Set XSpace}
    (hB : MeasurableSet B) : P.real (M.mech ⁻¹' C ∩ ({ω | ENNReal.ofReal t < T ω} ∩ X ⁻¹' B)) =
      ∫ ω in M.mech ⁻¹' C ∩ X ⁻¹' B, M.individualSurvival (M.mech ω) t ∂P := by
  obtain ⟨hT, hcondT_all⟩ := (mechanismDeterminesSurvival_iff_condExp M T P).mp hdet
  have hint_mul : Integrable (fun ω ↦ M.individualSurvival (M.mech ω) t *
      (X ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω) P := Integrable.of_mem_Icc 0 1
    (((M.measurable_individualSurvival t).comp M.measurable_mech).mul
      (measurable_const.indicator (hX hB))).aemeasurable (Eventually.of_forall fun ω ↦ by
      by_cases hω : ω ∈ X ⁻¹' B
      · rw [Set.indicator_of_mem hω, mul_one]
        exact ⟨(M.individualSurvival_pos _ t).le, M.individualSurvival_le_one _ t⟩
      · simp [hω])
  have hpull := condExp_mul_of_stronglyMeasurable_left
    ((M.measurable_individualSurvival t).stronglyMeasurable.comp_measurable
      (Measurable.of_comap_le le_rfl)) hint_mul
    ((integrable_const (μ := P) (1 : ℝ)).indicator (hX hB))
  have hae := (((mechanismSufficiency_def M T X P).mp hsuff)
    (measurableSet_Ioi (a := ENNReal.ofReal t)) hB).trans
    ((EventuallyEq.mul (hcondT_all ht) EventuallyEq.rfl).trans hpull.symm)
  have hmeas_TB : MeasurableSet ({ω | ENNReal.ofReal t < T ω} ∩ X ⁻¹' B) :=
    (hT measurableSet_Ioi).inter (hX hB)
  have hlhs := setIntegral_condExp M.measurable_mech.comap_le
    ((integrable_const (μ := P) (1 : ℝ)).indicator hmeas_TB) ⟨C, hC, rfl⟩
  rw [setIntegral_indicator hmeas_TB, setIntegral_const, smul_eq_mul, mul_one] at hlhs
  have hfun : (fun ω ↦ M.individualSurvival (M.mech ω) t *
      (X ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω) =
      (X ⁻¹' B).indicator (fun ω ↦ M.individualSurvival (M.mech ω) t) :=
    funext fun ω ↦ by by_cases hω : ω ∈ X ⁻¹' B <;> simp [hω]
  rw [← hlhs, ← setIntegral_indicator (hX hB), ← hfun,
    ← setIntegral_condExp M.measurable_mech.comap_le hint_mul ⟨C, hC, rfl⟩]
  exact setIntegral_congr_ae (M.measurable_mech hC) (hae.mono fun _ hω _ ↦ hω)
/-- Under `MechanismDeterminesSurvival`, `T` has zero mass at `ENNReal.ofReal t` (`t ≥ 0`). -/
theorem measure_eq_ofReal_zero {t : ℝ} (ht : 0 ≤ t) : P {ω | T ω = ENNReal.ofReal t} = 0 := by
  obtain ⟨hT, hdet_int⟩ := (mechanismDeterminesSurvival_def M T P).mp hdet
  have hgt : ∀ ⦃s : ℝ⦄, 0 ≤ s → P.real {ω | ENNReal.ofReal s < T ω} =
      ∫ ω, M.individualSurvival (M.mech ω) s ∂P := fun s hs ↦ by
    simpa [Set.preimage_univ, Set.univ_inter] using hdet_int hs MeasurableSet.univ
  rcases ht.eq_or_lt with rfl | ht_pos
  · have h0 : P.real {ω | 0 < T ω} = P.real Set.univ := by simpa using hgt le_rfl
    have hset : {ω | T ω = ENNReal.ofReal 0} = Set.univ \ {ω | 0 < T ω} := by
      ext ω; simp [pos_iff_ne_zero]
    exact (measureReal_eq_zero_iff (h := measure_ne_top P _)).mp (by
      rw [hset, measureReal_sdiff (Set.subset_univ _)
        (show MeasurableSet {ω | 0 < T ω} from hT measurableSet_Ioi), h0, sub_self])
  · let tn : ℕ → ℝ := fun n ↦ max 0 (t - 1 / ((n : ℝ) + 1))
    have htn_lt : ∀ n, tn n < t := fun n ↦ max_lt ht_pos
      (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    have htn_mono : Monotone tn := fun m n hmn ↦ max_le_max le_rfl (sub_le_sub_left
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)) t)
    have hsub := tendsto_const_nhds (x := t).sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at hsub
    have htn_tendsto : Tendsto tn atTop (𝓝 t) := by
      simpa [tn, Function.comp_def, max_eq_right ht_pos.le] using ((continuous_const :
        Continuous fun _ : ℝ ↦ (0 : ℝ)).max continuous_id).continuousAt.tendsto.comp hsub
    let E : ℕ → Set Ω := fun n ↦ {ω | ENNReal.ofReal (tn n) < T ω}
    have hE_inter : (⋂ n, E n) = {ω | ENNReal.ofReal t ≤ T ω} := by
      ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq, E]
      exact ⟨fun hω ↦ le_of_tendsto'
          (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htn_tendsto) fun n ↦ (hω n).le,
        fun hω n ↦ ((ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr (htn_lt n)).trans_le hω⟩
    have hP := tendsto_measure_iInter_atTop
      (fun n ↦ (show MeasurableSet (E n) from hT measurableSet_Ioi).nullMeasurableSet)
      (fun _ _ hmn _ hω ↦ (ENNReal.ofReal_le_ofReal (htn_mono hmn)).trans_lt hω)
      ⟨0, measure_ne_top P _⟩
    rw [hE_inter] at hP
    have hP_real : Tendsto (fun n ↦ P.real (E n)) atTop
        (𝓝 (P.real {ω | ENNReal.ofReal t ≤ T ω})) := by
      simp_rw [measureReal_def]; exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp hP
    have hint_lim : Tendsto (fun n ↦ P.real (E n)) atTop
        (𝓝 (P.real {ω | ENNReal.ofReal t < T ω})) := by
      rw [show (fun n ↦ P.real (E n)) = fun n ↦ ∫ ω, M.individualSurvival (M.mech ω) (tn n) ∂P
        from funext fun n ↦ hgt (le_max_left _ _), hgt ht_pos.le]
      exact tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ (1 : ℝ))
        (fun n ↦ ((M.measurable_individualSurvival (tn n)).comp
          M.measurable_mech).aestronglyMeasurable) (integrable_const 1)
        (fun n ↦ Eventually.of_forall fun _ ↦ (Real.norm_of_nonneg
          (M.individualSurvival_pos _ _).le).trans_le (M.individualSurvival_le_one _ _))
        (Eventually.of_forall fun ω ↦
          (M.continuous_individualSurvival (M.mech ω)).continuousAt.tendsto.comp htn_tendsto)
    have hdiff : {ω | T ω = ENNReal.ofReal t} =
        {ω | ENNReal.ofReal t ≤ T ω} \ {ω | ENNReal.ofReal t < T ω} := by
      ext ω; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
      exact ⟨fun h ↦ ⟨h.ge, h.le⟩, fun h ↦ le_antisymm h.2 h.1⟩
    exact (measureReal_eq_zero_iff (h := measure_ne_top P _)).mp (by
      rw [hdiff, measureReal_sdiff
        (show {ω | ENNReal.ofReal t < T ω} ⊆ {ω | ENNReal.ofReal t ≤ T ω} from
          fun _ (h : ENNReal.ofReal t < _) ↦ h.le)
        (show MeasurableSet {ω | ENNReal.ofReal t < T ω} from hT measurableSet_Ioi),
        tendsto_nhds_unique hP_real hint_lim, sub_self])
/-- Replacing `T > t` by `T ≥ t` preserves the joint set-integral identity for all `t ≥ 0`. -/
theorem joint_mech_cov_ge_eq_setIntegral (hsuff : MechanismSufficiency M T X P) (hX : Measurable X)
    {t : ℝ} (ht : 0 ≤ t) {C : Set ΘSpace} (hC : MeasurableSet C) {B : Set XSpace}
    (hB : MeasurableSet B) : P.real (M.mech ⁻¹' C ∩ ({ω | ENNReal.ofReal t ≤ T ω} ∩ X ⁻¹' B)) =
      ∫ ω in M.mech ⁻¹' C ∩ X ⁻¹' B, M.individualSurvival (M.mech ω) t ∂P := by
  set S_ge := M.mech ⁻¹' C ∩ ({ω | ENNReal.ofReal t ≤ T ω} ∩ X ⁻¹' B)
  set S_gt := M.mech ⁻¹' C ∩ ({ω | ENNReal.ofReal t < T ω} ∩ X ⁻¹' B)
  have hP_eq : P S_ge = P S_gt := le_antisymm (calc
      P S_ge ≤ P (S_gt ∪ {ω | T ω = ENNReal.ofReal t}) := measure_mono fun ω hω ↦ by
        rcases (show ENNReal.ofReal t ≤ T ω from hω.2.1).eq_or_lt with heq | hlt
        · exact Or.inr heq.symm
        · exact Or.inl ⟨hω.1, hlt, hω.2.2⟩
      _ ≤ P S_gt + P {ω | T ω = ENNReal.ofReal t} := measure_union_le _ _
      _ = P S_gt := by rw [measure_eq_ofReal_zero M P hdet ht, add_zero])
    (measure_mono fun _ hω ↦ ⟨hω.1, (show ENNReal.ofReal t < T _ from hω.2.1).le, hω.2.2⟩)
  rw [measureReal_def, hP_eq, ← measureReal_def]
  exact joint_mech_cov_gt_eq_setIntegral M P hdet hsuff hX ht hC hB
/-- Conditional expectation identity `P⟦T > t | σ(X)⟧ =ᵐ[P] P[S_Θ(t) | σ(X)]` for `t ≥ 0`. -/
theorem condExp_gt_eq_condExp_individualSurvival (hsuff : MechanismSufficiency M T X P)
    (hX : Measurable X) {t : ℝ} (ht : 0 ≤ t) :
    P⟦{ω | ENNReal.ofReal t < T ω} | MeasurableSpace.comap X ‹_›⟧ =ᵐ[P]
      P[fun ω ↦ M.individualSurvival (M.mech ω) t | MeasurableSpace.comap X ‹_›] := by
  have hmeasE : MeasurableSet {ω | ENNReal.ofReal t < T ω} :=
    ((mechanismDeterminesSurvival_def M T P).mp hdet).1 measurableSet_Ioi
  symm; refine ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le
    ((integrable_const (μ := P) (1 : ℝ)).indicator hmeasE)
    (fun _ _ _ ↦ integrable_condExp.integrableOn) ?_ stronglyMeasurable_condExp.aestronglyMeasurable
  rintro _ ⟨B, hB, rfl⟩ _
  rw [setIntegral_condExp hX.comap_le (M.integrable_individualSurvival_comp P t) ⟨B, hB, rfl⟩,
    setIntegral_indicator hmeasE, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
  simpa [Set.preimage_univ, Set.univ_inter] using
    (joint_mech_cov_gt_eq_setIntegral M P hdet hsuff hX ht MeasurableSet.univ hB).symm
end JointIdentities

/-! ### 2. Population and group-level survival, Bayesian risk-set updating, and observable hazard -/

section PopulationSurvival
variable {Ω ΘSpace : Type*} [MeasurableSpace Ω] [MeasurableSpace ΘSpace]
  (M : IndividualHazardMechanism Ω ΘSpace) {T : Ω → ℝ≥0∞} (P : Measure Ω)
/-- Population survival representation `S(t) = 𝔼[S_Θ(t)]` for `t ≥ 0`. -/
theorem popSurvival_eq_expectation
    (hdet : MechanismDeterminesSurvival M T P) {t : ℝ} (ht : 0 ≤ t) :
    popSurvival P T t = ∫ ω, M.individualSurvival (M.mech ω) t ∂P := by
  rw [popSurvival_def]; simpa [Set.preimage_univ, Set.univ_inter] using
    ((mechanismDeterminesSurvival_def M T P).mp hdet).2 ht MeasurableSet.univ
/-- Population survival as an integral `∫ S_θ(t) ℙ_Θ(dθ)` over `P.map M.mech`. -/
theorem popSurvival_eq_integral_map
    (hdet : MechanismDeterminesSurvival M T P) {t : ℝ} (ht : 0 ≤ t) :
    popSurvival P T t = ∫ θ, M.individualSurvival θ t ∂(P.map M.mech) := by
  rw [popSurvival_eq_expectation M P hdet ht, integral_map M.measurable_mech.aemeasurable
    (M.measurable_individualSurvival t).aestronglyMeasurable]
/-- Population survival `S(t)` is strictly positive for every `t ≥ 0`. -/
theorem popSurvival_pos [IsProbabilityMeasure P] (hdet : MechanismDeterminesSurvival M T P) {t : ℝ}
    (ht : 0 ≤ t) : 0 < popSurvival P T t := by
  have hsupp : Function.support (fun ω ↦ M.individualSurvival (M.mech ω) t) = Set.univ :=
    Set.eq_univ_of_forall fun ω ↦ (M.individualSurvival_pos (M.mech ω) t).ne'
  rw [popSurvival_eq_expectation M P hdet ht, integral_pos_iff_support_of_nonneg
    (fun ω ↦ (M.individualSurvival_pos (M.mech ω) t).le)
    (M.integrable_individualSurvival_comp P t), hsupp, measure_univ]; exact one_pos
end PopulationSurvival

section GroupAndObservableHazard
variable {Ω ΘSpace XSpace : Type*} [MeasurableSpace Ω] [MeasurableSpace ΘSpace]
  [MeasurableSpace XSpace]
private lemma integral_cond_eq_inv_mul_setIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : Measure Ω) {s : Set Ω} (f : Ω → E) :
    ∫ ω, f ω ∂(P[|s]) = (P.real s)⁻¹ • ∫ ω in s, f ω ∂P := by
  rw [ProbabilityTheory.cond, integral_smul_measure, measureReal_def, ENNReal.toReal_inv]
private lemma dist_individualSurvival_le_of_hazard_le (M : IndividualHazardMechanism Ω ΘSpace)
    (θ : ΘSpace) {b u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hle : u₁ ≤ u₂)
    (hbound : ∀ w ∈ Set.Icc u₁ u₂, M.hazard θ w ≤ b) :
    dist (M.individualSurvival θ u₁) (M.individualSurvival θ u₂) ≤ |b| * dist u₁ u₂ := by
  set d := M.individualCumHazard θ u₂ - M.individualCumHazard θ u₁
  have hd_nonneg : 0 ≤ d := sub_nonneg.mpr (M.monotone_individualCumHazard θ hle)
  have hint : IntervalIntegrable (M.hazard θ) volume u₁ u₂ :=
    (M.hazard_intervalIntegrable θ (hu₁.trans hle)).mono_set
      (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hu₁ hle))
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (M.hazard_intervalIntegrable θ hu₁) hint
  have hd_eq : d = ∫ w in u₁..u₂, M.hazard θ w := by
    simp only [d, M.individualCumHazard_of_nonneg θ hu₁,
      M.individualCumHazard_of_nonneg θ (hu₁.trans hle)]; linarith
  have hmono := intervalIntegral.integral_mono_on hle hint intervalIntegrable_const hbound
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hmono
  have hd_le := (hd_eq ▸ hmono).trans
    (mul_le_mul_of_nonneg_right (le_abs_self b) (sub_nonneg.mpr hle))
  have h1 : Real.exp (-M.individualCumHazard θ u₁) ≤ 1 :=
    M.individualSurvival_def θ u₁ ▸ M.individualSurvival_le_one θ u₁
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (M.antitone_individualSurvival θ hle)),
    Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, M.individualSurvival_def,
    M.individualSurvival_def, show -M.individualCumHazard θ u₂ = -M.individualCumHazard θ u₁ + -d
      by grind, Real.exp_add]
  have hm := mul_le_mul h1 (show 1 - Real.exp (-d) ≤ d by linarith [Real.add_one_le_exp (-d)])
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd_nonneg))) zero_le_one; linarith
variable (M : IndividualHazardMechanism Ω ΘSpace) {T : Ω → ℝ≥0∞} {X : Ω → XSpace}
  (P : Measure Ω) [IsProbabilityMeasure P] (hdet : MechanismDeterminesSurvival M T P)
  (hsuff : MechanismSufficiency M T X P) (hX : Measurable X) {x : XSpace}
  (hx_meas : MeasurableSet ({x} : Set XSpace)) (hx : P (X ⁻¹' {x}) ≠ 0)
include hdet hsuff hX hx_meas hx
/-- Group-level survival `S(t | x) = 𝔼[S_Θ(t) | X = x]` on `{X = x}` (`P(X = x) ≠ 0`). -/
theorem groupSurvival_eq_cond_integral {t : ℝ} (ht : 0 ≤ t) :
    groupSurvival P T X x t = ∫ ω, M.individualSurvival (M.mech ω) t ∂(P[|X ⁻¹' {x}]) := by
  have hx_real : P.real (X ⁻¹' {x}) ≠ 0 := (ENNReal.toReal_pos hx (measure_ne_top P _)).ne'
  apply mul_left_cancel₀ hx_real
  rw [groupSurvival_def, measureReal_def (μ := P[|X ⁻¹' {x}]), cond_apply (hX hx_meas),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, ← mul_assoc,
    mul_inv_cancel₀ hx_real, one_mul, integral_cond_eq_inv_mul_setIntegral, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hx_real, one_mul]
  simpa [Set.preimage_univ, Set.univ_inter, Set.inter_comm] using
    joint_mech_cov_gt_eq_setIntegral M P hdet hsuff hX ht MeasurableSet.univ hx_meas
/-- Group-level survival as an integral `∫ S_θ(t) ℙ_Θ(dθ | X = x)` against `condMechanismLaw`. -/
theorem groupSurvival_eq_integral_condMechanismLaw {t : ℝ} (ht : 0 ≤ t) :
    groupSurvival P T X x t = ∫ θ, M.individualSurvival θ t ∂(condMechanismLaw M X P x) := by
  rw [groupSurvival_eq_cond_integral M P hdet hsuff hX hx_meas hx ht, condMechanismLaw_def,
    integral_map M.measurable_mech.aemeasurable
      (M.measurable_individualSurvival t).aestronglyMeasurable]
/-- Group-level survival `S(t | x)` is strictly positive for every `t ≥ 0` when `P(X = x) ≠ 0`. -/
theorem groupSurvival_pos {t : ℝ} (ht : 0 ≤ t) : 0 < groupSurvival P T X x t := by
  let _ := isProbabilityMeasure_condMechanismLaw M X P hx
  have hsupp : Function.support (fun θ ↦ M.individualSurvival θ t) = Set.univ :=
    Set.eq_univ_of_forall fun θ ↦ (M.individualSurvival_pos θ t).ne'
  rw [groupSurvival_eq_integral_condMechanismLaw M P hdet hsuff hX hx_meas hx ht,
    integral_pos_iff_support_of_nonneg (fun θ ↦ (M.individualSurvival_pos θ t).le)
      (M.integrable_individualSurvival (condMechanismLaw M X P x) t), hsupp, measure_univ]
  exact one_pos
private lemma measureReal_riskSet_inter_eq {t : ℝ} (ht : 0 ≤ t) :
    P.real ({ω | ENNReal.ofReal t ≤ T ω} ∩ X ⁻¹' {x}) =
      P.real (X ⁻¹' {x}) * groupSurvival P T X x t := by
  have hx_real : P.real (X ⁻¹' {x}) ≠ 0 := (ENNReal.toReal_pos hx (measure_ne_top P _)).ne'
  have hge := joint_mech_cov_ge_eq_setIntegral M P hdet hsuff hX ht MeasurableSet.univ hx_meas
  rw [Set.preimage_univ, Set.univ_inter, Set.univ_inter] at hge
  rw [hge, groupSurvival_eq_cond_integral M P hdet hsuff hX hx_meas hx ht,
    integral_cond_eq_inv_mul_setIntegral, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hx_real,
    one_mul]
/-- The risk-set fiber `{T ≥ t} ∩ {X = x}` has nonzero probability whenever `P(X = x) ≠ 0`. -/
theorem riskSet_inter_ne_zero {t : ℝ} (ht : 0 ≤ t) :
    P ({ω | ENNReal.ofReal t ≤ T ω} ∩ X ⁻¹' {x}) ≠ 0 := by
  have hpos : 0 < P.real ({ω | ENNReal.ofReal t ≤ T ω} ∩ X ⁻¹' {x}) := by
    rw [measureReal_riskSet_inter_eq M P hdet hsuff hX hx_meas hx ht]
    exact mul_pos (ENNReal.toReal_pos hx (measure_ne_top P _))
      (groupSurvival_pos M P hdet hsuff hX hx_meas hx ht)
  intro hzero; simp [measureReal_def, hzero] at hpos
/-- Evaluation of the risk-set posterior mechanism law `ℙ(Θ ∈ C | T ≥ t, X = x)` via Bayes' rule. -/
theorem riskSetCondLaw_real_apply {t : ℝ} (ht : 0 ≤ t) {C : Set ΘSpace} (hC : MeasurableSet C) :
    (riskSetCondLaw M P T X x t).real C =
      (∫ θ in C, M.individualSurvival θ t ∂(condMechanismLaw M X P x)) /
        groupSurvival P T X x t := by
  set R := {ω | ENNReal.ofReal t ≤ T ω} ∩ X ⁻¹' {x}
  have hR_meas : MeasurableSet R :=
    (((mechanismDeterminesSurvival_def M T P).mp hdet).1 measurableSet_Ici).inter (hX hx_meas)
  have hx_real : P.real (X ⁻¹' {x}) ≠ 0 := (ENNReal.toReal_pos hx (measure_ne_top P _)).ne'
  rw [riskSetCondLaw_def, map_measureReal_apply M.measurable_mech hC, measureReal_def,
    cond_apply hR_meas, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
    ← measureReal_def, Set.inter_comm R,
    show M.mech ⁻¹' C ∩ R = M.mech ⁻¹' C ∩ ({ω | ENNReal.ofReal t ≤ T ω} ∩ X ⁻¹' {x}) by rfl,
    joint_mech_cov_ge_eq_setIntegral M P hdet hsuff hX ht hC hx_meas,
    show P.real R = P.real (X ⁻¹' {x}) * groupSurvival P T X x t from
      measureReal_riskSet_inter_eq M P hdet hsuff hX hx_meas hx ht,
    condMechanismLaw_def, setIntegral_map hC
      (M.measurable_individualSurvival t).aestronglyMeasurable M.measurable_mech.aemeasurable,
    ProbabilityTheory.cond, Measure.restrict_smul, Measure.restrict_restrict (M.measurable_mech hC),
    integral_smul_measure, smul_eq_mul, measureReal_def, ENNReal.toReal_inv, ← measureReal_def]
  field_simp [hx_real]
/-- Bayesian risk-set update: `riskSetCondLaw` has density `S_θ(t) / S(t | x)`. -/
theorem riskSetCondLaw_eq_withDensity {t : ℝ} (ht : 0 ≤ t) :
    riskSetCondLaw M P T X x t = (condMechanismLaw M X P x).withDensity
      (fun θ ↦ ENNReal.ofReal (M.individualSurvival θ t / groupSurvival P T X x t)) := by
  let _ := cond_isProbabilityMeasure (riskSet_inter_ne_zero M P hdet hsuff hX hx_meas hx ht)
  let _ : IsProbabilityMeasure (riskSetCondLaw M P T X x t) := by
    rw [riskSetCondLaw_def]
    exact (Measure.isProbabilityMeasure_map_iff M.measurable_mech.aemeasurable).mpr inferInstance
  let _ := isProbabilityMeasure_condMechanismLaw M X P hx
  have hS_pos := groupSurvival_pos M P hdet hsuff hX hx_meas hx ht
  ext C hC
  rw [← ENNReal.ofReal_toReal (measure_ne_top (riskSetCondLaw M P T X x t) C), ← measureReal_def,
    riskSetCondLaw_real_apply M P hdet hsuff hX hx_meas hx ht hC, ← integral_div,
    withDensity_apply _ hC]
  exact ofReal_integral_eq_lintegral_ofReal
    (((M.integrable_individualSurvival (condMechanismLaw M X P x) t).div_const _).integrableOn)
    (Eventually.of_forall fun θ ↦ div_nonneg (M.individualSurvival_pos θ t).le hS_pos.le)
/-- Unconditional ratio formula for `𝔼[h_Θ(t) | T ≥ t, X = x]` for all `t ≥ 0`. -/
theorem riskSetHazardExpectation_eq_div {t : ℝ} (ht : 0 ≤ t) :
    riskSetHazardExpectation M P T X x t =
      (∫ θ, M.hazard θ t * M.individualSurvival θ t ∂(condMechanismLaw M X P x)) /
        groupSurvival P T X x t := by
  have hS_pos := groupSurvival_pos M P hdet hsuff hX hx_meas hx ht
  have hf_meas : Measurable (fun θ ↦
      ENNReal.ofReal (M.individualSurvival θ t / groupSurvival P T X x t)) :=
    ENNReal.measurable_ofReal.comp ((M.measurable_individualSurvival t).div_const _)
  rw [riskSetHazardExpectation_def, ← integral_map M.measurable_mech.aemeasurable
      (M.measurable_hazard_apply t).aestronglyMeasurable, ← riskSetCondLaw_def,
    riskSetCondLaw_eq_withDensity M P hdet hsuff hX hx_meas hx ht,
    integral_withDensity_eq_integral_toReal_smul hf_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_); dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (M.individualSurvival_pos θ t).le hS_pos.le), smul_eq_mul]
  ring
/-- Derivative of `S(· | x)` and `h_{\mathrm{obs}}(t | x) = 𝔼[h_Θ(t) | T ≥ t, X = x]` under local
domination at `t > 0`. -/
theorem hasDerivAt_groupSurvival_and_observableHazard_eq {t : ℝ} (ht : 0 < t)
    (hcont : ∀ θ, ContinuousAt (M.hazard θ) t) {bound : ΘSpace → ℝ}
    (hbound_int : Integrable bound (condMechanismLaw M X P x))
    (hdom : ∀ᶠ u in 𝓝 t, ∀ θ, M.hazard θ u ≤ bound θ) : HasDerivAt (groupSurvival P T X x)
        (-(∫ θ, M.hazard θ t * M.individualSurvival θ t ∂(condMechanismLaw M X P x))) t ∧
      DifferentiableAt ℝ (groupSurvival P T X x) t ∧
      observableHazard P T X x t = riskSetHazardExpectation M P T X x t := by
  set μ := condMechanismLaw M X P x
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_condMechanismLaw M X P hx
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr ht)) hdom)
  have hlip : ∀ θ : ΘSpace,
      LipschitzOnWith (Real.nnabs (bound θ)) (M.individualSurvival θ) (Metric.ball t ε) := by
    intro θ; rw [lipschitzOnWith_iff_dist_le_mul]; intro u₁ hu₁ u₂ hu₂; rw [Real.coe_nnabs]
    have hIcc : ∀ {a b w : ℝ}, a ∈ Metric.ball t ε → b ∈ Metric.ball t ε →
        w ∈ Set.Icc a b → w ∈ Metric.ball t ε := fun ha hb hw ↦ by
      rw [Real.ball_eq_Ioo] at ha hb ⊢; exact ⟨lt_of_lt_of_le ha.1 hw.1, lt_of_le_of_lt hw.2 hb.2⟩
    rcases le_total u₁ u₂ with hle | hle
    · exact dist_individualSurvival_le_of_hazard_le M θ (hε_sub hu₁).1.le hle
        fun w hw ↦ (hε_sub (hIcc hu₁ hu₂ hw)).2 θ
    · rw [dist_comm, dist_comm u₁ u₂]; exact dist_individualSurvival_le_of_hazard_le M θ
        (hε_sub hu₂).1.le hle fun w hw ↦ (hε_sub (hIcc hu₂ hu₁ hw)).2 θ
  obtain ⟨_, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_lip
    (Metric.ball_mem_nhds t hε_pos)
    (Eventually.of_forall fun u ↦ (M.measurable_individualSurvival u).aestronglyMeasurable)
    (M.integrable_individualSurvival μ t) ((((M.measurable_hazard_apply t).neg).mul
      (M.measurable_individualSurvival t)).aestronglyMeasurable) (Eventually.of_forall hlip)
    hbound_int (Eventually.of_forall fun θ ↦ M.hasDerivAt_individualSurvival θ ht (hcont θ))
  have hev : (fun u ↦ ∫ θ, M.individualSurvival θ u ∂μ) =ᶠ[𝓝 t] groupSurvival P T X x := by
    filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr ht)] with u (hu : 0 < u)
    exact (groupSurvival_eq_integral_condMechanismLaw M P hdet hsuff hX hx_meas hx hu.le).symm
  have hderiv_S : HasDerivAt (groupSurvival P T X x)
      (-(∫ θ, M.hazard θ t * M.individualSurvival θ t ∂μ)) t :=
    (hderiv_int.congr_deriv (by simp_rw [neg_mul]; exact integral_neg _)).congr_of_eventuallyEq
      hev.symm
  have hlog := hderiv_S.log (groupSurvival_pos M P hdet hsuff hX hx_meas hx ht.le).ne'
  refine ⟨hderiv_S, hderiv_S.differentiableAt, ?_⟩
  rw [observableHazard_def, hlog.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t),
    neg_div, neg_neg, riskSetHazardExpectation_eq_div M P hdet hsuff hX hx_meas hx ht.le]
/-- Right-hand derivative of `S(· | x)` and `h_{\mathrm{obs}}(t | x) = 𝔼[h_Θ(t) | T ≥ t, X = x]`
under local domination on `[t, t + ε)` for every `t ≥ 0`. -/
theorem hasDerivWithinAt_groupSurvival_Ici_and_observableHazard_eq {t : ℝ} (ht : 0 ≤ t)
    (hcont : ∀ θ, ContinuousWithinAt (M.hazard θ) (Set.Ici t) t) {bound : ΘSpace → ℝ}
    (hbound_int : Integrable bound (condMechanismLaw M X P x))
    (hdom : ∀ᶠ u in 𝓝[Set.Ici t] t, ∀ θ, M.hazard θ u ≤ bound θ) :
    HasDerivWithinAt (groupSurvival P T X x)
        (-(∫ θ, M.hazard θ t * M.individualSurvival θ t ∂(condMechanismLaw M X P x)))
        (Set.Ici t) t ∧
      observableHazard P T X x t = riskSetHazardExpectation M P T X x t := by
  set μ := condMechanismLaw M X P x
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_condMechanismLaw M X P hx
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhdsWithin_iff.mp hdom
  let F : ℝ → ℝ := fun u ↦ ∫ θ, M.individualSurvival θ u ∂μ
  have hF_slope : ∀ u : ℝ, slope F t u = ∫ θ, slope (M.individualSurvival θ) t u ∂μ := fun u ↦ by
    simp only [slope_def_field, F]
    rw [← integral_sub (M.integrable_individualSurvival μ u) (M.integrable_individualSurvival μ t),
      integral_div]
  have hIci : Set.Ici t \ {t} = Set.Ioi t := by ext u; simp [lt_iff_le_and_ne]
  have hF_deriv : HasDerivWithinAt F
      (-(∫ θ, M.hazard θ t * M.individualSurvival θ t ∂μ)) (Set.Ici t) t := by
    rw [hasDerivWithinAt_iff_tendsto_slope, hIci,
      show slope F t = fun u ↦ ∫ θ, slope (M.individualSurvival θ) t u ∂μ from funext hF_slope]
    have h_meas : ∀ᶠ u in 𝓝[Set.Ioi t] t,
        AEStronglyMeasurable (fun θ ↦ slope (M.individualSurvival θ) t u) μ :=
      Eventually.of_forall fun u ↦ by
        simpa only [slope_def_field, Pi.sub_apply] using (((M.measurable_individualSurvival u).sub
          (M.measurable_individualSurvival t)).div_const (u - t)).aestronglyMeasurable
    have h_bound : ∀ᶠ u in 𝓝[Set.Ioi t] t,
        ∀ᵐ θ ∂μ, ‖slope (M.individualSurvival θ) t u‖ ≤ ‖bound θ‖ := by
      refine eventually_nhdsWithin_iff.mpr ?_
      filter_upwards [Metric.ball_mem_nhds t hε_pos] with u hu (hu_gt : t < u)
      refine Eventually.of_forall fun θ ↦ ?_
      rw [slope_def_field, Real.norm_eq_abs, abs_div, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr hu_gt), div_le_iff₀ (sub_pos.mpr hu_gt)]
      have hdist := dist_individualSurvival_le_of_hazard_le M θ ht hu_gt.le fun w hw ↦
        (hε_sub ⟨by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hw.1)]
          refine (sub_le_sub_right hw.2 t).trans_lt ?_
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hu_gt)] at hu; exact hu,
          hw.1⟩) θ
      rw [Real.dist_eq, abs_sub_comm, Real.dist_eq, abs_sub_comm t u,
        abs_of_nonneg (sub_nonneg.mpr hu_gt.le)] at hdist
      exact hdist
    have h_lim : ∀ᵐ θ ∂μ, Tendsto (fun u ↦ slope (M.individualSurvival θ) t u)
        (𝓝[Set.Ioi t] t) (𝓝 (-M.hazard θ t * M.individualSurvival θ t)) :=
      Eventually.of_forall fun θ ↦ by
        have hd := M.hasDerivWithinAt_individualSurvival_Ici θ ht (hcont θ)
        rwa [hasDerivWithinAt_iff_tendsto_slope, hIci] at hd
    simpa [neg_mul, integral_neg] using tendsto_integral_filter_of_dominated_convergence
      (fun θ ↦ ‖bound θ‖) h_meas h_bound hbound_int.norm h_lim
  have hev : Set.EqOn F (groupSurvival P T X x) (Set.Ici t) := fun u (hu : t ≤ u) ↦
    (groupSurvival_eq_integral_condMechanismLaw M P hdet hsuff hX hx_meas hx (ht.trans hu)).symm
  have hderiv_S : HasDerivWithinAt (groupSurvival P T X x)
      (-(∫ θ, M.hazard θ t * M.individualSurvival θ t ∂μ)) (Set.Ici t) t :=
    hF_deriv.congr (fun u hu ↦ (hev hu).symm) (hev self_mem_Ici).symm
  have hlog := hderiv_S.log (groupSurvival_pos M P hdet hsuff hX hx_meas hx ht).ne'
  refine ⟨hderiv_S, ?_⟩
  rw [observableHazard_def, hlog.derivWithin (uniqueDiffWithinAt_Ici t), neg_div, neg_neg,
    riskSetHazardExpectation_eq_div M P hdet hsuff hX hx_meas hx ht]
/-- Observable hazard `h_{\mathrm{obs}}(t | x) = 𝔼[h_Θ(t) | T ≥ t, X = x]` at `t > 0`. -/
theorem observableHazard_eq_riskSetHazardExpectation {t : ℝ} (ht : 0 < t)
    (hcont : ∀ θ, ContinuousAt (M.hazard θ) t) {bound : ΘSpace → ℝ}
    (hbound_int : Integrable bound (condMechanismLaw M X P x))
    (hdom : ∀ᶠ u in 𝓝 t, ∀ θ, M.hazard θ u ≤ bound θ) :
    observableHazard P T X x t = riskSetHazardExpectation M P T X x t :=
  (hasDerivAt_groupSurvival_and_observableHazard_eq M P hdet hsuff hX hx_meas hx ht hcont
    hbound_int hdom).2.2
/-- Observable hazard `h_{\mathrm{obs}}(t | x) = 𝔼[h_Θ(t) | T ≥ t, X = x]` for all `t ≥ 0`
under right-continuity and right-sided local domination. -/
theorem observableHazard_eq_riskSetHazardExpectation_of_nonneg {t : ℝ} (ht : 0 ≤ t)
    (hcont : ∀ θ, ContinuousWithinAt (M.hazard θ) (Set.Ici t) t) {bound : ΘSpace → ℝ}
    (hbound_int : Integrable bound (condMechanismLaw M X P x))
    (hdom : ∀ᶠ u in 𝓝[Set.Ici t] t, ∀ θ, M.hazard θ u ≤ bound θ) :
    observableHazard P T X x t = riskSetHazardExpectation M P T X x t :=
  (hasDerivWithinAt_groupSurvival_Ici_and_observableHazard_eq M P hdet hsuff hX hx_meas hx ht
    hcont hbound_int hdom).2
end GroupAndObservableHazard

/-! ### 3. Counterexample without local integrable domination -/

section DominationCounterexample
private noncomputable def errataS (n : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (1 + 3 * (16 : ℝ) ^ n * (t - 1) ^ 2)
private noncomputable def errataR (n : ℕ) (t : ℝ) : ℝ := (t - 1) / errataS n t
private noncomputable def errataRDeriv (n : ℕ) (t : ℝ) : ℝ := 1 / (errataS n t) ^ 3
private noncomputable def errataD (n : ℕ) (t : ℝ) : ℝ :=
  (errataR n t - errataR n 0) - (errataR (n + 1) t - errataR (n + 1) 0)
private noncomputable def errataDF (n : ℕ) (t : ℝ) : ℝ := errataRDeriv n t - errataRDeriv (n + 1) t
private noncomputable def errataSurvRaw (n : ℕ) (t : ℝ) : ℝ :=
  1 - (1 / 16 : ℝ) * (2 : ℝ) ^ (n + 1) * errataD n t
private noncomputable def errataHazard (n : ℕ) (t : ℝ) : ℝ :=
  ((1 / 16 : ℝ) * (2 : ℝ) ^ (n + 1) * errataDF n t) / errataSurvRaw n t
private lemma errataS_pos (n : ℕ) (t : ℝ) : 0 < errataS n t := Real.sqrt_pos.mpr (by positivity)
private lemma hasDerivAt_errataR (n : ℕ) (t : ℝ) : HasDerivAt (errataR n) (errataRDeriv n t) t := by
  have hd_sub : HasDerivAt (fun u : ℝ ↦ u - 1) 1 t := (hasDerivAt_id t).sub_const 1
  have hd_sq : HasDerivAt (fun u : ℝ ↦ (u - 1) ^ 2) (2 * (t - 1)) t :=
    (hd_sub.pow 2).congr_deriv (by ring)
  have hd_s : HasDerivAt (errataS n) ((3 * (16 : ℝ) ^ n * (2 * (t - 1))) / (2 * errataS n t)) t :=
    ((hd_sq.const_mul (3 * (16 : ℝ) ^ n)).const_add 1).sqrt
      (ne_of_gt (show (0 : ℝ) < 1 + 3 * (16 : ℝ) ^ n * (t - 1) ^ 2 by positivity))
  have hs_ne : errataS n t ≠ 0 := (errataS_pos n t).ne'
  refine (hd_sub.div hd_s hs_ne).congr_deriv ?_
  have h1 : 1 = (errataS n t) ^ 2 - 3 * (16 : ℝ) ^ n * (t - 1) ^ 2 := by
    linarith [show (errataS n t) ^ 2 = 1 + 3 * (16 : ℝ) ^ n * (t - 1) ^ 2 from
      Real.sq_sqrt (by positivity)]
  unfold errataRDeriv; conv_rhs => rw [h1]
  field_simp [hs_ne]
private lemma abs_errataR_le (n : ℕ) (t : ℝ) : |errataR n t| ≤ ((4 : ℝ) ^ n)⁻¹ := by
  have hs_pos := errataS_pos n t
  have hle : (4 : ℝ) ^ n * |t - 1| ≤ errataS n t := Real.le_sqrt_of_sq_le (calc
    ((4 : ℝ) ^ n * |t - 1|) ^ 2 = ((4 : ℝ) ^ 2) ^ n * (t - 1) ^ 2 := by
      rw [mul_pow, sq_abs, ← pow_mul, mul_comm n 2, pow_mul]
    _ = (16 : ℝ) ^ n * (t - 1) ^ 2 := by norm_num
    _ ≤ 1 + 3 * (16 : ℝ) ^ n * (t - 1) ^ 2 := by
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) n, sq_nonneg (t - 1)])
  unfold errataR; rw [abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos]
  have hm := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ n))
  rwa [inv_mul_cancel_left₀ (by positivity)] at hm
private lemma half_le_errataSurvRaw (n : ℕ) (t : ℝ) : 1 / 2 ≤ errataSurvRaw n t := by
  have hD : errataD n t ≤ 4 * ((4 : ℝ) ^ n)⁻¹ := by
    have b_succ : ((4 : ℝ) ^ (n + 1))⁻¹ ≤ ((4 : ℝ) ^ n)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right n 1))
    unfold errataD
    linarith [le_abs_self (errataR n t), neg_le_abs (errataR n 0), neg_le_abs (errataR (n + 1) t),
      le_abs_self (errataR (n + 1) 0), abs_errataR_le n t, abs_errataR_le n 0,
      abs_errataR_le (n + 1) t, abs_errataR_le (n + 1) 0]
  have hmul : (1 / 16 : ℝ) * (2 : ℝ) ^ (n + 1) * errataD n t ≤
      (1 / 2 : ℝ) * ((2 : ℝ) ^ n / (4 : ℝ) ^ n) :=
    (mul_le_mul_of_nonneg_left hD (by positivity)).trans_eq (by rw [pow_succ]; ring)
  have hpow : (2 : ℝ) ^ n / (4 : ℝ) ^ n ≤ 1 :=
    (div_le_one (by positivity)).mpr (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
  unfold errataSurvRaw; linarith
private lemma errataDF_nonneg (n : ℕ) (t : ℝ) : 0 ≤ errataDF n t := by
  have hs_le : errataS n t ≤ errataS (n + 1) t := Real.sqrt_le_sqrt (by
    have : (16 : ℝ) ^ n ≤ (16 : ℝ) ^ (n + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_add_right n 1)
    nlinarith [sq_nonneg (t - 1)])
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (pow_pos (errataS_pos n t) 3)
    (pow_le_pow_left₀ (errataS_pos n t).le hs_le 3))
private lemma continuous_errataHazard (n : ℕ) : Continuous (errataHazard n) := by
  have hcS : ∀ k, Continuous (errataS k) := fun k ↦ by unfold errataS; fun_prop
  have hcR : ∀ k, Continuous (errataR k) := fun k ↦
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_errataR k t).continuousAt
  have hcRD : ∀ k, Continuous (errataRDeriv k) := fun k ↦
    continuous_const.div ((hcS k).pow 3) fun t ↦ pow_ne_zero 3 (errataS_pos k t).ne'
  have hcSurv : Continuous (errataSurvRaw n) := continuous_const.sub (continuous_const.mul
    (((hcR n).sub continuous_const).sub ((hcR (n + 1)).sub continuous_const)))
  exact (continuous_const.mul ((hcRD n).sub (hcRD (n + 1)))).div hcSurv fun t ↦ by
    linarith [half_le_errataSurvRaw n t]
private noncomputable def errataMech : IndividualHazardMechanism ℕ ℕ :=
  ⟨id, errataHazard, measurable_id, (stronglyMeasurable_uncurry_of_countable fun n ↦
    (continuous_errataHazard n).stronglyMeasurable).measurable,
    fun n t _ ↦ div_nonneg (mul_nonneg (by positivity) (errataDF_nonneg n t))
      (by linarith [half_le_errataSurvRaw n t]),
    fun n t _ ↦ (continuous_errataHazard n).intervalIntegrable 0 t⟩
private lemma errataMech_individualSurvival_eq (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    errataMech.individualSurvival n t = errataSurvRaw n t := by
  rw [IndividualHazardMechanism.individualSurvival_of_nonneg _ _ ht]
  have hderiv : ∀ u ∈ Set.uIcc 0 t,
      HasDerivAt (fun s ↦ -Real.log (errataSurvRaw n s)) (errataHazard n u) u := fun u _ ↦ by
    have hD_d : HasDerivAt (errataD n) (errataDF n u) u :=
      ((hasDerivAt_errataR n u).sub_const _).sub ((hasDerivAt_errataR (n + 1) u).sub_const _)
    have hS_d : HasDerivAt (errataSurvRaw n)
        (-((1 / 16 : ℝ) * (2 : ℝ) ^ (n + 1) * errataDF n u)) u :=
      (hD_d.const_mul ((1 / 16 : ℝ) * (2 : ℝ) ^ (n + 1))).const_sub (1 : ℝ)
    exact (hS_d.log (by linarith [half_le_errataSurvRaw n u])).neg.congr_deriv
      (by unfold errataHazard; ring)
  change Real.exp (-∫ u in (0 : ℝ)..t, errataHazard n u) = errataSurvRaw n t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_errataHazard n).intervalIntegrable 0 t),
    show errataSurvRaw n 0 = 1 by simp [errataSurvRaw, errataD], Real.log_one, neg_zero, sub_zero,
    neg_neg, Real.exp_log (by linarith [half_le_errataSurvRaw n t])]
private noncomputable def errataGeomMeasure : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.dirac n
private lemma isProbabilityMeasure_errataGeomMeasure : IsProbabilityMeasure errataGeomMeasure := ⟨by
  rw [errataGeomMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one, one_div]
  rw [ENNReal.tsum_geometric_add_one, ENNReal.sub_eq_of_eq_add (by simp)
    ENNReal.inv_two_add_inv_two.symm, ENNReal.mul_inv_cancel (by simp) (by simp)]⟩
/-- Counterexample without local domination: continuous mechanism `M`, event time `T`, and `X`
satisfying `MechanismDeterminesSurvival` and `MechanismSufficiency` where `S(· | x)` is
differentiable at `1` with `h_{\mathrm{obs}}(1 | x) = 2 / 31 ≠ 0 = 𝔼[h_Θ(1) | T ≥ 1, X = x]`. -/
theorem exists_differentiable_groupSurvival_observableHazard_ne :
    ∃ (P : Measure (ℕ × ℝ)) (_ : IsProbabilityMeasure P)
      (M : IndividualHazardMechanism (ℕ × ℝ) ℕ) (T : ℕ × ℝ → ℝ≥0∞) (X : ℕ × ℝ → Unit),
      MechanismDeterminesSurvival M T P ∧ MechanismSufficiency M T X P ∧ Measurable X ∧
      P (X ⁻¹' {()}) ≠ 0 ∧ (∀ θ, Continuous (M.hazard θ)) ∧
      DifferentiableOn ℝ (groupSurvival P T X ()) (Set.Ioi 0) ∧
      DifferentiableAt ℝ (groupSurvival P T X ()) 1 ∧ observableHazard P T X () 1 = 2 / 31 ∧
      riskSetHazardExpectation M P T X () 1 = 0 ∧
      observableHazard P T X () 1 ≠ riskSetHazardExpectation M P T X () 1 := by
  let _ : IsProbabilityMeasure errataGeomMeasure := isProbabilityMeasure_errataGeomMeasure
  let _ := ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  let P : Measure (ℕ × ℝ) := errataGeomMeasure.prod (ProbabilityTheory.expMeasure 1)
  let M : IndividualHazardMechanism (ℕ × ℝ) ℕ := errataMech.prodFst
  let T : ℕ × ℝ → ℝ≥0∞ := canonicalEventTime errataMech; let X : ℕ × ℝ → Unit := fun _ ↦ ()
  obtain ⟨hdet, hsuff⟩ := canonicalEventTime_realizes_mechanism errataMech
    (X := fun _ : ℕ ↦ ()) measurable_const errataGeomMeasure
  have hx_ne : P (X ⁻¹' {()}) ≠ 0 := by simp [X]
  have hlaw : condMechanismLaw M X P () = errataGeomMeasure := by
    rw [condMechanismLaw_def, show X ⁻¹' {()} = Set.univ by ext; simp [X], cond_univ,
      show M.mech = Prod.fst by ext p; simp [M, errataMech], Measure.map_fst_prod, measure_univ,
      one_smul]
  have hcont : ∀ n : ℕ, Continuous (M.hazard n) := fun n ↦ by
    rw [IndividualHazardMechanism.prodFst_hazard]; exact continuous_errataHazard n
  have hh1 : ∀ n : ℕ, M.hazard n 1 = 0 := fun n ↦ by
    rw [IndividualHazardMechanism.prodFst_hazard]
    change errataHazard n 1 = 0; simp [errataHazard, errataDF, errataRDeriv, errataS]
  have hrisk1 : riskSetHazardExpectation M P T X () 1 = 0 := by
    rw [riskSetHazardExpectation_eq_div M P hdet hsuff measurable_const (measurableSet_singleton ())
      hx_ne zero_le_one]
    simp [hh1]
  have hR_lim : ∀ u : ℝ, Tendsto (fun N : ℕ ↦ errataR (N + 1) u) atTop (𝓝 0) := fun u ↦ by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds ?_ (fun _ ↦ norm_nonneg _) fun N ↦ abs_errataR_le (N + 1) u)
    exact ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (4 : ℝ)⁻¹)
      (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)).congr fun N ↦ by simp [inv_pow]
  have hS_closed : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      groupSurvival P T X () t = 1 - (1 / 16 : ℝ) * (errataR 0 t - errataR 0 0) := fun t ht0 ↦ by
    rw [groupSurvival_eq_integral_condMechanismLaw M P hdet hsuff measurable_const
      (measurableSet_singleton ()) hx_ne ht0, hlaw]
    have hhasSum := hasSum_integral_measure (μ := fun n : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (n + 1)) •
      Measure.dirac n) (M.integrable_individualSurvival errataGeomMeasure t)
    rw [show (fun n : ℕ ↦ ∫ k, M.individualSurvival k t
        ∂(((1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.dirac n)) =
        fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * errataSurvRaw n t from funext fun n ↦ by
      rw [integral_smul_measure, integral_dirac, smul_eq_mul,
        IndividualHazardMechanism.prodFst_individualSurvival,
        errataMech_individualSurvival_eq n ht0]; congr 1; norm_num] at hhasSum
    have hsumD : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), errataD k t =
        (errataR 0 t - errataR 0 0) - (errataR (N + 1) t - errataR (N + 1) 0) := fun N ↦ by
      induction N with
      | zero => simp [errataD]
      | succ m ih => rw [Finset.sum_range_succ, ih]; unfold errataD; ring
    have hrewrite : ∀ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * errataSurvRaw k t =
        (1 / 2 : ℝ) ^ (k + 1) - (1 / 16 : ℝ) * errataD k t := fun k ↦ by
      have hpow : (1 / 2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
      unfold errataSurvRaw; linear_combination -(1 / 16 : ℝ) * errataD k t * hpow
    have hmul := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_left (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 by norm_num] at hmul
    have hgeom : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (k + 1)) atTop
        (𝓝 1) := (hmul.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun N ↦
      Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
    have hsubD := tendsto_const_nhds (x := errataR 0 t - errataR 0 0).sub
      ((hR_lim t).sub (hR_lim 0))
    rw [sub_self, sub_zero] at hsubD
    have hlim_val : Tendsto
        (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (k + 1) * errataSurvRaw k t) atTop
        (𝓝 (1 - (1 / 16 : ℝ) * (errataR 0 t - errataR 0 0))) := by
      simp_rw [hrewrite, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumD]
      exact hgeom.sub (hsubD.const_mul _)
    unfold errataGeomMeasure
    exact tendsto_nhds_unique (hhasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)) hlim_val
  have hderiv_S_pos : ∀ ⦃t : ℝ⦄, 0 < t →
      HasDerivAt (groupSurvival P T X ()) (-(1 / 16 : ℝ) * errataRDeriv 0 t) t := fun t ht ↦ by
    refine (((((hasDerivAt_errataR 0 t).sub_const (errataR 0 0)).const_mul
      (1 / 16 : ℝ)).const_sub (1 : ℝ)).congr_deriv (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u (hu : 0 < u) using hS_closed hu.le
  have hderiv_S1 : HasDerivAt (groupSurvival P T X ()) (-1 / 16 : ℝ) 1 := by
    have hd1 : errataRDeriv 0 1 = 1 := by simp [errataRDeriv, errataS]
    exact (hderiv_S_pos one_pos).congr_deriv (by rw [hd1]; ring)
  have hs4 : errataS 0 0 = 2 := by
    unfold errataS
    rw [show 1 + 3 * (16 : ℝ) ^ 0 * ((0 : ℝ) - 1) ^ 2 = (2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hS1_val : groupSurvival P T X () 1 = 31 / 32 := by
    rw [hS_closed zero_le_one]; unfold errataR; rw [hs4]; norm_num
  have hobs1 : observableHazard P T X () 1 = 2 / 31 := by
    rw [observableHazard_def, (((hderiv_S1.log (by rw [hS1_val]; norm_num)).congr_deriv
      (by rw [hS1_val]; norm_num :
        (-1 / 16 : ℝ) / groupSurvival P T X () 1 = -2 / 31)).hasDerivWithinAt).derivWithin
      (uniqueDiffWithinAt_Ici 1)]
    norm_num
  exact ⟨P, inferInstance, M, T, X, hdet, hsuff, measurable_const, hx_ne, hcont,
    fun t ht ↦ (hderiv_S_pos ht).differentiableAt.differentiableWithinAt,
    hderiv_S1.differentiableAt, hobs1, hrisk1, by rw [hobs1, hrisk1]; norm_num⟩
end DominationCounterexample

/-! ### 4. Mechanism-level average hazard vs. observable hazard -/

section MechanismAverageComparison
variable {Ω ΘSpace XSpace : Type*} [MeasurableSpace Ω] [MeasurableSpace ΘSpace]
  [MeasurableSpace XSpace]
/-- Point-mass case: when `ℙ_Θ(· | X = x) = δ_{θ₀}`, `h_{\mathrm{obs}} = \bar{h} = h_{θ₀}`. -/
theorem observableHazard_eq_mechanismAvgHazard_of_dirac (M : IndividualHazardMechanism Ω ΘSpace)
    {T : Ω → ℝ≥0∞} {X : Ω → XSpace} (P : Measure Ω) [IsProbabilityMeasure P]
    (hdet : MechanismDeterminesSurvival M T P) (hsuff : MechanismSufficiency M T X P)
    (hX : Measurable X) {x : XSpace} (hx_meas : MeasurableSet ({x} : Set XSpace))
    (hx : P (X ⁻¹' {x}) ≠ 0) {θ₀ : ΘSpace} (hdirac : condMechanismLaw M X P x = Measure.dirac θ₀)
    {t : ℝ} (ht : 0 < t) (hcont : ContinuousAt (M.hazard θ₀) t) :
    observableHazard P T X x t = M.hazard θ₀ t ∧ mechanismAvgHazard M P X x t = M.hazard θ₀ t := by
  have hev : (fun u ↦ Real.log (groupSurvival P T X x u)) =ᶠ[𝓝 t]
      fun u ↦ -M.individualCumHazard θ₀ u := by
    filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr ht)] with u (hu : 0 < u)
    rw [groupSurvival_eq_integral_condMechanismLaw M P hdet hsuff hX hx_meas hx hu.le, hdirac,
      integral_dirac' _ θ₀ (M.measurable_individualSurvival u).stronglyMeasurable,
      M.individualSurvival_def, Real.log_exp]
  have hd := (M.hasDerivAt_individualCumHazard θ₀ ht hcont).neg.congr_of_eventuallyEq hev
  exact ⟨by rw [observableHazard_def, hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t),
    neg_neg], by rw [mechanismAvgHazard_def, hdirac,
    integral_dirac' _ θ₀ (M.measurable_hazard_apply t).stronglyMeasurable]⟩
/-- Two-rate constant-hazard mechanism on `Bool` with rates `r₁` (`false`) and `r₂` (`true`). -/
def twoRateMechanism (Θ : Ω → Bool) (r₁ r₂ : ℝ) (hΘ : Measurable Θ) (hr₁ : 0 ≤ r₁)
    (hr₂ : 0 ≤ r₂) : IndividualHazardMechanism Ω Bool :=
  IndividualHazardMechanism.ofRate Θ (fun b ↦ if b then r₂ else r₁) hΘ
    Measurable.of_discrete fun b ↦ by cases b <;> simp [hr₁, hr₂]
/-- Strict dynamic-selection inequality `h_{\mathrm{obs}}(t | x) < \bar{h}(t | x)` (`t > 0`). -/
theorem observableHazard_lt_mechanismAvgHazard_of_twoRate {Θ : Ω → Bool} (hΘ : Measurable Θ)
    {r₁ r₂ p : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂) (hp₀ : 0 < p) (hp₁ : p < 1) {T : Ω → ℝ≥0∞}
    {X : Ω → XSpace} (P : Measure Ω) [IsProbabilityMeasure P]
    (hdet : MechanismDeterminesSurvival (twoRateMechanism Θ r₁ r₂ hΘ hr₁ (hr₁.trans hr.le)) T P)
    (hsuff : MechanismSufficiency (twoRateMechanism Θ r₁ r₂ hΘ hr₁ (hr₁.trans hr.le)) T X P)
    (hX : Measurable X) {x : XSpace} (hx_meas : MeasurableSet ({x} : Set XSpace))
    (hx : P (X ⁻¹' {x}) ≠ 0)
    (hlaw : condMechanismLaw (twoRateMechanism Θ r₁ r₂ hΘ hr₁ (hr₁.trans hr.le)) X P x =
      ENNReal.ofReal p • Measure.dirac false + ENNReal.ofReal (1 - p) • Measure.dirac true)
    {t : ℝ} (ht : 0 < t) : observableHazard P T X x t <
      mechanismAvgHazard (twoRateMechanism Θ r₁ r₂ hΘ hr₁ (hr₁.trans hr.le)) P X x t := by
  set M := twoRateMechanism Θ r₁ r₂ hΘ hr₁ (hr₁.trans hr.le)
  have hcont : ∀ b : Bool, ContinuousAt (M.hazard b) t := fun b ↦ by
    rw [show M.hazard b = fun _ ↦ if b then r₂ else r₁ from
      funext fun _ ↦ by simp [M, twoRateMechanism]]; exact continuousAt_const
  have hdom : ∀ᶠ u in 𝓝 t, ∀ b : Bool, M.hazard b u ≤ r₂ :=
    Eventually.of_forall fun _ b ↦ by cases b <;> simp [M, twoRateMechanism, hr.le]
  let _ := isProbabilityMeasure_condMechanismLaw M X P hx
  rw [observableHazard_eq_riskSetHazardExpectation M P hdet hsuff hX hx_meas hx ht hcont
      (integrable_const r₂) hdom, riskSetHazardExpectation_eq_div M P hdet hsuff hX hx_meas hx
      ht.le, groupSurvival_eq_integral_condMechanismLaw M P hdet hsuff hX hx_meas hx ht.le,
    mechanismAvgHazard_def]
  have hint_two : ∀ g : Bool → ℝ,
      ∫ b, g b ∂(condMechanismLaw M X P x) = p * g false + (1 - p) * g true := fun g ↦ by
    have hg : Integrable g (condMechanismLaw M X P x) := Integrable.of_finite; rw [hlaw] at hg ⊢
    rw [integral_add_measure (hg.mono_measure (Measure.le_add_right le_rfl))
        (hg.mono_measure (Measure.le_add_left le_rfl)), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_ofReal hp₀.le, ENNReal.toReal_ofReal (sub_nonneg.mpr hp₁.le)]
  rw [hint_two, hint_two, hint_two]
  simp only [M, twoRateMechanism, IndividualHazardMechanism.ofRate_hazard, Bool.false_eq_true,
    ↓reduceIte, IndividualHazardMechanism.individualSurvival_ofRate _ _ _ _ _ _ ht.le]
  set s₁ := Real.exp (-(r₁ * t)); set s₂ := Real.exp (-(r₂ * t))
  have hs_lt : s₂ < s₁ := by rw [Real.exp_lt_exp]; nlinarith
  rw [div_lt_iff₀ (add_pos (mul_pos hp₀ (Real.exp_pos _)) (mul_pos (sub_pos.mpr hp₁)
    (Real.exp_pos _)))]
  have hgap : (p * r₁ + (1 - p) * r₂) * (p * s₁ + (1 - p) * s₂) -
      (p * (r₁ * s₁) + (1 - p) * (r₂ * s₂)) = p * (1 - p) * (r₂ - r₁) * (s₁ - s₂) := by ring
  linarith [mul_pos (mul_pos (mul_pos hp₀ (sub_pos.mpr hp₁)) (sub_pos.mpr hr)) (sub_pos.mpr hs_lt)]
/-- Non-vacuous probability-space realization of `observableHazard_lt_mechanismAvgHazard_of_twoRate`
for arbitrary rates `0 ≤ r₁ < r₂` and mixing weight `p ∈ (0, 1)`. -/
theorem exists_twoRate_observableHazard_lt_mechanismAvgHazard {r₁ r₂ p : ℝ} (hr₁ : 0 ≤ r₁)
    (hr : r₁ < r₂) (hp₀ : 0 < p) (hp₁ : p < 1) : ∃ (P : Measure (Bool × ℝ))
      (_ : IsProbabilityMeasure P) (M : IndividualHazardMechanism (Bool × ℝ) Bool)
      (T : Bool × ℝ → ℝ≥0∞) (X : Bool × ℝ → Unit),
      MechanismDeterminesSurvival M T P ∧ MechanismSufficiency M T X P ∧ Measurable X ∧
      P (X ⁻¹' {()}) ≠ 0 ∧
      ∀ ⦃t : ℝ⦄, 0 < t → observableHazard P T X () t < mechanismAvgHazard M P X () t := by
  let P₀ : Measure Bool :=
    ENNReal.ofReal p • Measure.dirac false + ENNReal.ofReal (1 - p) • Measure.dirac true
  have _ : IsProbabilityMeasure P₀ := ⟨by
    simp only [P₀, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one,
      ← ENNReal.ofReal_add hp₀.le (sub_nonneg.mpr hp₁.le), add_sub_cancel, ENNReal.ofReal_one]⟩
  let _ := ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  let M₀ := twoRateMechanism (id : Bool → Bool) r₁ r₂ measurable_id hr₁ (hr₁.trans hr.le)
  let P := P₀.prod (ProbabilityTheory.expMeasure 1)
  let M := twoRateMechanism (Prod.fst : Bool × ℝ → Bool) r₁ r₂ measurable_fst hr₁ (hr₁.trans hr.le)
  obtain ⟨hdet0, hsuff0⟩ := canonicalEventTime_realizes_mechanism M₀
    (X := fun _ : Bool ↦ ()) measurable_const P₀
  rw [show M₀.prodFst = M by ext q <;> simp [M, M₀, twoRateMechanism]] at hdet0 hsuff0
  have hx_ne : P ((fun _ : Bool × ℝ ↦ ()) ⁻¹' {()}) ≠ 0 := by simp
  have hlaw : condMechanismLaw M (fun _ : Bool × ℝ ↦ ()) P () = P₀ := by
    rw [condMechanismLaw_def, show (fun _ : Bool × ℝ ↦ ()) ⁻¹' {()} = Set.univ by ext; simp,
      cond_univ, show M.mech = Prod.fst from IndividualHazardMechanism.ofRate_mech _ _ _ _ _,
      Measure.map_fst_prod, measure_univ, one_smul]
  exact ⟨P, inferInstance, M, canonicalEventTime M₀, fun _ ↦ (), hdet0, hsuff0, measurable_const,
    hx_ne, fun t ht ↦ observableHazard_lt_mechanismAvgHazard_of_twoRate measurable_fst hr₁ hr hp₀
      hp₁ P hdet0 hsuff0 measurable_const (measurableSet_singleton ()) hx_ne hlaw ht⟩
end MechanismAverageComparison

end Papers.arxiv_2603_24276
