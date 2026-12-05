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
public import Papers.arxiv_2603_24276.CoxModel
public import Papers.arxiv_2603_24276.Identifiability

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Counterexamples for Marginal Cox Proportional Hazards and Mechanism Non-Uniqueness

Section 4.1 and Appendix C (`\label{prop:mechanismPH}`) counterexamples for Xijia Liu
(`arXiv:2603.24276v1`): dynamic risk-set reweighting prevents marginal proportional hazards from
forcing individual hazard proportionality (`\label{prop:mechanismPH}`), even when the risk-set
weight matrix `W(t)` is invertible for all `t ≥ 0` or when proportional hazards holds across all
`x ∈ ℝ¹`, and neither `(h₀, β)` nor `ℙ_Θ(· | X = x)` is uniquely determined.

## Main declarations
- `exists_cox_nonproportional_individual_hazards`: finite-support counterexample (`β ≠ 0`, `K = 2`)
  with invertible `x`-varying `W(t)` and non-proportional individual hazards (no sign assumption on
  candidate scale vector `c`, for all `t ≥ 0`).
- `exists_all_covariates_cox_nonproportional_mechanisms`: all-covariates (`β = 0`, `K = 3`)
  counterexample with non-proportional individual hazards for all `t ≥ 0` and non-null varying
  conditional mechanism and risk-set posterior laws.
- `cox_nonunique_baseline_mechanisms`: non-uniqueness of `(h₀, β)` and conditional mechanism
  laws under identical marginal Cox survival.

## Source correspondence
- `M0_arXiv_v1_afterSS.tex:668-675`, `1083-1191` (`\label{sec:cox}`, `\label{prop:mechanismPH}`).

## Formalization notes
- `M0_arXiv_v1_afterSS.tex:1083-1170` (`\label{prop:mechanismPH}`): risk-set weights `w_k(t, x)`
  vary with `t`, so `IsCoxProportionalHazards` with `x`-varying posterior weights neither forces
  individual proportionality nor unique `(h₀, β)` or `condMechanismLaw`. See
  `README.md#formalization-notes` Item 3.
-/

public section
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2603_24276

/-! ### 1. Finite-mixture and kernel setup helpers -/

section CounterexampleHelpers
private lemma condMechanismLaw_prodFst {Ω ΘSpace XSpace : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ΘSpace] (M₀ : IndividualHazardMechanism Ω ΘSpace) (P₀ : Measure Ω)
    [IsFiniteMeasure P₀] (Q : Measure ℝ) [IsProbabilityMeasure Q] {X₀ : Ω → XSpace} (x : XSpace) :
    condMechanismLaw M₀.prodFst (fun p : Ω × ℝ ↦ X₀ p.1) (P₀.prod Q) x =
      (P₀[|X₀ ⁻¹' {x}]).map M₀.mech := by
  have hpre : (fun p : Ω × ℝ ↦ X₀ p.1) ⁻¹' {x} = (X₀ ⁻¹' {x}) ×ˢ Set.univ := by ext ⟨_, _⟩; simp
  rw [condMechanismLaw_def, ProbabilityTheory.cond, ProbabilityTheory.cond, hpre,
    Measure.prod_prod, measure_univ, mul_one,
    show (P₀.prod Q).restrict ((X₀ ⁻¹' {x}) ×ˢ Set.univ) = (P₀.restrict (X₀ ⁻¹' {x})).prod Q by
      rw [← Measure.prod_restrict, Measure.restrict_univ],
    Measure.map_smul, Measure.map_smul, show M₀.prodFst.mech = M₀.mech ∘ Prod.fst by
      ext p; exact M₀.prodFst_mech p,
    ← Measure.map_map M₀.measurable_mech measurable_fst, Measure.map_fst_prod, measure_univ,
    one_smul]
  · exact M₀.measurable_mech.aemeasurable
  · exact M₀.prodFst.measurable_mech.aemeasurable

private lemma condMechanismLaw_prodFst_const {Ω ΘSpace XSpace : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ΘSpace] (M₀ : IndividualHazardMechanism Ω ΘSpace) (P₀ : Measure Ω)
    [IsProbabilityMeasure P₀] (Q : Measure ℝ) [IsProbabilityMeasure Q] (x : XSpace) :
    condMechanismLaw M₀.prodFst (fun _ : Ω × ℝ ↦ x) (P₀.prod Q) x = P₀.map M₀.mech := by
  rw [condMechanismLaw_prodFst M₀ P₀ Q (X₀ := fun _ ↦ x) x,
    show (fun _ : Ω ↦ x) ⁻¹' {x} = Set.univ by ext; simp, cond_univ]

private lemma isProbabilityMeasure_ofReal_sum {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (w : ι → ℝ) (θ : ι → α) (hw : ∀ k ∈ s, 0 ≤ w k) (hsum : ∑ k ∈ s, w k = 1) :
    IsProbabilityMeasure (∑ k ∈ s, ENNReal.ofReal (w k) • Measure.dirac (θ k)) := ⟨by
  classical
  have h : ∀ t : Finset ι, (∑ k ∈ t, ENNReal.ofReal (w k) • Measure.dirac (θ k)) Set.univ =
      ∑ k ∈ t, ENNReal.ofReal (w k) := fun t ↦ by
    induction t using Finset.induction_on with | empty => simp | @insert a t ha ih =>
      simp [Finset.sum_insert ha, ih]
  rw [h s, ← ENNReal.ofReal_sum_of_nonneg hw, hsum, ENNReal.ofReal_one]⟩

private lemma integral_ofReal_sum {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (w : ι → ℝ) (θ : ι → α) (hw : ∀ k ∈ s, 0 ≤ w k)
    (f : α → ℝ) (hf : Measurable f) :
    ∫ z, f z ∂(∑ k ∈ s, ENNReal.ofReal (w k) • Measure.dirac (θ k)) =
      ∑ k ∈ s, w k * f (θ k) := by
  classical
  have hi (k : ι) : Integrable f (ENNReal.ofReal (w k) • Measure.dirac (θ k)) :=
    (integrable_dirac' hf.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  suffices h : ∀ t : Finset ι, (∀ k ∈ t, 0 ≤ w k) →
      Integrable f (∑ k ∈ t, ENNReal.ofReal (w k) • Measure.dirac (θ k)) ∧
      ∫ z, f z ∂(∑ k ∈ t, ENNReal.ofReal (w k) • Measure.dirac (θ k)) =
        ∑ k ∈ t, w k * f (θ k) from (h s hw).2
  intro t ht; induction t using Finset.induction_on with | empty => simp | @insert a t ha ih =>
    obtain ⟨ht_int, ht_eq⟩ := ih fun k hk ↦ ht k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; refine ⟨(hi a).add_measure ht_int, ?_⟩
    rw [integral_add_measure (hi a) ht_int, ht_eq, integral_smul_measure,
      integral_dirac' _ _ hf.stronglyMeasurable, smul_eq_mul,
      ENNReal.toReal_ofReal (ht a (Finset.mem_insert_self a t))]

private lemma integral_two_ofReal {α : Type*} [MeasurableSpace α] (a b : α) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (f : α → ℝ) (hf : Measurable f) :
    ∫ z, f z ∂(ENNReal.ofReal p • Measure.dirac a + ENNReal.ofReal q • Measure.dirac b) =
      p * f a + q * f b := by
  simpa [Fin.sum_univ_two] using integral_ofReal_sum (Finset.univ : Finset (Fin 2))
    (fun i ↦ if i = 0 then p else q) (fun i ↦ if i = 0 then a else b)
    (fun i _ ↦ by fin_cases i <;> assumption) f hf
end CounterexampleHelpers

/-! ### 2. Dynamic-selection Cox counterexamples and non-uniqueness -/

section CoxCounterexamples
private noncomputable def coxCounterHazard₀ (t : ℝ) : ℝ :=
  (3 - 2 * Real.exp (-t)) / (3 - Real.exp (-t))
private noncomputable def coxCounterSurv₀ (t : ℝ) : ℝ :=
  (3 / 2 : ℝ) * Real.exp (-t) - (1 / 2 : ℝ) * Real.exp (-2 * t)
private lemma coxCounterDenom_pos {t : ℝ} (ht : 0 ≤ t) : 0 < 3 - Real.exp (-t) := by
  linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)]
private lemma coxCounter_mix_surv (t : ℝ) :
    (2 / 3 : ℝ) * coxCounterSurv₀ t + (1 / 3 : ℝ) * Real.exp (-2 * t) = Real.exp (-t) := by
  dsimp [coxCounterSurv₀]; ring

private noncomputable def coxCounterMech₃ : IndividualHazardMechanism (Fin 3) (Fin 3) where
  mech := id
  hazard k t := if k = 0 then (if 0 ≤ t then coxCounterHazard₀ t else 0) else if k = 1 then 2 else 1
  measurable_mech := measurable_id
  measurable_hazard := Measurable.ite (measurable_fst (measurableSet_singleton 0))
    ((Measurable.ite measurableSet_Ici (by unfold coxCounterHazard₀; fun_prop)
      measurable_const).comp measurable_snd)
    (Measurable.ite (measurable_fst (measurableSet_singleton 1)) measurable_const measurable_const)
  hazard_nonneg k t ht := by
    fin_cases k
    · change 0 ≤ if 0 ≤ t then coxCounterHazard₀ t else 0; rw [ite_eq_left ht]
      exact div_nonneg (by linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)])
        (coxCounterDenom_pos ht).le
    · change 0 ≤ (2 : ℝ); norm_num
    · change 0 ≤ (1 : ℝ); norm_num
  hazard_intervalIntegrable k t ht := by
    fin_cases k
    · exact ((ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hu ↦
        (coxCounterDenom_pos (Set.uIcc_of_le ht ▸ hu).1).ne' :
        ContinuousOn coxCounterHazard₀ (Set.uIcc 0 t)).intervalIntegrable).congr
        fun u hu ↦ by simp [(Set.uIoc_of_le ht ▸ hu).1.le, coxCounterHazard₀]
    · exact intervalIntegrable_const
    · exact intervalIntegrable_const

private lemma coxCounterMech₃_surv₀ {t : ℝ} (ht : 0 ≤ t) :
    coxCounterMech₃.individualSurvival 0 t = coxCounterSurv₀ t := by
  have hS_pos {s : ℝ} (hs : 0 ≤ s) : 0 < coxCounterSurv₀ s := by
    have h1 := Real.exp_pos (-s); have h2 := Real.exp_le_one_iff.mpr (by linarith : -s ≤ 0)
    dsimp [coxCounterSurv₀]
    rw [show Real.exp (-2 * s) = Real.exp (-s) * Real.exp (-s) by rw [← Real.exp_add]; ring_nf]
    nlinarith
  have hderiv : ∀ u ∈ Set.uIcc 0 t, HasDerivAt (fun s ↦ -Real.log (coxCounterSurv₀ s))
      (coxCounterMech₃.hazard 0 u) u := fun u hu ↦ by
    rw [Set.uIcc_of_le ht] at hu
    have hd : HasDerivAt coxCounterSurv₀ (-(3 / 2 : ℝ) * Real.exp (-u) + Real.exp (-2 * u)) u :=
      ((((hasDerivAt_neg u).exp).const_mul (3 / 2 : ℝ)).sub
        (((hasDerivAt_id u).const_mul (-2 : ℝ)).exp.const_mul (1 / 2 : ℝ))).congr_deriv
        (by simp; ring)
    refine (hd.log (hS_pos hu.1).ne').neg.congr_deriv ?_
    change -((-(3 / 2 : ℝ) * Real.exp (-u) + Real.exp (-2 * u)) / coxCounterSurv₀ u) =
      if 0 ≤ u then coxCounterHazard₀ u else 0
    rw [ite_eq_left hu.1]; dsimp [coxCounterSurv₀, coxCounterHazard₀]
    rw [show Real.exp (-2 * u) = Real.exp (-u) * Real.exp (-u) by rw [← Real.exp_add]; ring_nf]
    field_simp [(Real.exp_pos (-u)).ne', (coxCounterDenom_pos hu.1).ne']; ring
  rw [coxCounterMech₃.individualSurvival_of_nonneg 0 ht]
  change Real.exp (-∫ u in (0 : ℝ)..t, coxCounterMech₃.hazard 0 u) = coxCounterSurv₀ t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (coxCounterMech₃.hazard_intervalIntegrable 0 ht),
    show coxCounterSurv₀ 0 = 1 by simp [coxCounterSurv₀]; norm_num, Real.log_one, neg_zero,
    sub_zero, neg_neg, Real.exp_log (hS_pos ht)]

private lemma coxCounterMech₃_surv₁ {t : ℝ} (ht : 0 ≤ t) :
    coxCounterMech₃.individualSurvival 1 t = Real.exp (-2 * t) := by
  rw [coxCounterMech₃.individualSurvival_of_nonneg 1 ht]
  change Real.exp (-∫ _ in (0 : ℝ)..t, (2 : ℝ)) = _; simp [mul_comm]

private lemma coxCounterMech₃_surv₂ {t : ℝ} (ht : 0 ≤ t) :
    coxCounterMech₃.individualSurvival 2 t = Real.exp (-t) := by
  rw [coxCounterMech₃.individualSurvival_of_nonneg 2 ht]
  change Real.exp (-∫ _ in (0 : ℝ)..t, (1 : ℝ)) = _; simp

private noncomputable def coxCounterMech₂ : IndividualHazardMechanism (Fin 3) (Fin 2) where
  mech i := if i = 0 then 0 else 1; hazard k t := coxCounterMech₃.hazard k.castSucc t
  measurable_mech := measurable_of_countable _
  measurable_hazard := coxCounterMech₃.measurable_hazard.comp
    ((measurable_of_countable Fin.castSucc).prodMap measurable_id)
  hazard_nonneg _ _ ht := coxCounterMech₃.hazard_nonneg _ ht
  hazard_intervalIntegrable _ _ ht := coxCounterMech₃.hazard_intervalIntegrable _ ht

private lemma coxCounterMech₂_surv (k : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    coxCounterMech₂.individualSurvival k t = coxCounterMech₃.individualSurvival k.castSucc t := by
  rw [coxCounterMech₂.individualSurvival_of_nonneg k ht,
    coxCounterMech₃.individualSurvival_of_nonneg _ ht]; rfl

private lemma coxCounter₃_mix_surv {t : ℝ} (ht : 0 ≤ t) :
    ∫ θ, coxCounterMech₃.prodFst.individualSurvival θ t
      ∂(ENNReal.ofReal (2 / 3) • Measure.dirac 0 + ENNReal.ofReal (1 / 3) • Measure.dirac 1) =
      Real.exp (-t) := by
  rw [integral_two_ofReal 0 1 (by norm_num) (by norm_num) _
    (coxCounterMech₃.prodFst.measurable_individualSurvival t)]
  simp_rw [IndividualHazardMechanism.prodFst_individualSurvival, coxCounterMech₃_surv₀ ht,
    coxCounterMech₃_surv₁ ht]; exact coxCounter_mix_surv t

private lemma not_proportional_coxCounterHazard₀_two :
    ¬ ∃ (h_star : ℝ → ℝ) (c₀ c₁ : ℝ), ∀ ⦃t : ℝ⦄, 0 ≤ t →
      coxCounterMech₃.hazard 0 t = c₀ * h_star t ∧ coxCounterMech₃.hazard 1 t = c₁ * h_star t := by
  rintro ⟨h_star, c₀, c₁, hprop⟩; obtain ⟨h0_0, h1_0⟩ := hprop le_rfl
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); obtain ⟨h0_l, h1_l⟩ := hprop hlog2
  have hv0 : coxCounterMech₃.hazard 0 0 = 1 / 2 := by
    simp [coxCounterMech₃, coxCounterHazard₀]; norm_num
  have hvl0 : coxCounterMech₃.hazard 0 (Real.log 2) = 4 / 5 := by
    simp only [coxCounterMech₃, coxCounterHazard₀, ↓reduceIte, hlog2, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hv1 : ∀ t, coxCounterMech₃.hazard 1 t = 2 := fun _ ↦ rfl
  rw [hv0] at h0_0; rw [hv1 0] at h1_0; rw [hvl0] at h0_l; rw [hv1 _] at h1_l
  have hc2 : c₁ * (4 / 5 : ℝ) = c₀ * 2 := by linear_combination c₁ * h0_l - c₀ * h1_l
  have hc₁ : c₁ = 0 := by
    linarith [show c₁ * (1 / 2 : ℝ) = c₀ * 2 by linear_combination c₁ * h0_0 - c₀ * h1_0]
  rw [hc₁, zero_mul] at h1_0; norm_num at h1_0

private noncomputable def fin3BaseP₀ : Measure (Fin 3) :=
  ENNReal.ofReal (1 / 3) • Measure.dirac 0 + ENNReal.ofReal (1 / 6) • Measure.dirac 1 +
    ENNReal.ofReal (1 / 2) • Measure.dirac 2

private lemma fin3_condLaw_setup {ΘSpace XSpace : Type*} [MeasurableSpace ΘSpace]
    [MeasurableSpace XSpace] [MeasurableSingletonClass XSpace]
    (M₀ : IndividualHazardMechanism (Fin 3) ΘSpace) {x₀ x₁ : XSpace} (hx01 : x₀ ≠ x₁)
    (θ₀ θ₁ θ₂ : ΘSpace) (hM0 : M₀.mech 0 = θ₀) (hM1 : M₀.mech 1 = θ₁) (hM2 : M₀.mech 2 = θ₂) :
    let X₀ : Fin 3 → XSpace := fun i ↦ if i = 2 then x₁ else x₀
    let P := fin3BaseP₀.prod (ProbabilityTheory.expMeasure 1)
    let M := M₀.prodFst; let T := canonicalEventTime M₀
    let X : Fin 3 × ℝ → XSpace := fun p ↦ X₀ p.1
    IsProbabilityMeasure P ∧ MechanismDeterminesSurvival M T P ∧
      MechanismSufficiency M T X P ∧ Measurable X ∧
      P (X ⁻¹' {x₀}) ≠ 0 ∧ P (X ⁻¹' {x₁}) ≠ 0 ∧
      (∀ x : XSpace, P (X ⁻¹' {x}) ≠ 0 → x = x₀ ∨ x = x₁) ∧
      condMechanismLaw M X P x₀ =
        ENNReal.ofReal (2 / 3) • Measure.dirac θ₀ + ENNReal.ofReal (1 / 3) • Measure.dirac θ₁ ∧
      condMechanismLaw M X P x₁ = Measure.dirac θ₂ := by
  intro X₀ P M T X
  have hp0 : IsProbabilityMeasure fin3BaseP₀ := ⟨by
    rw [fin3BaseP₀, add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, measure_univ, measure_univ, measure_univ, mul_one, mul_one,
      mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hQ := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have hX : Measurable X := (measurable_of_countable X₀).comp measurable_fst
  obtain ⟨hdet, hsuff⟩ :=
    canonicalEventTime_realizes_mechanism M₀ (measurable_of_countable X₀) fin3BaseP₀
  have hP₀ (A : Set (Fin 3)) : fin3BaseP₀ A =
      (3⁻¹ : ℝ≥0∞) * A.indicator 1 0 + 6⁻¹ * A.indicator 1 1 + 2⁻¹ * A.indicator 1 2 := by
    simp [fin3BaseP₀]
  have h36 : (3⁻¹ : ℝ≥0∞) + 6⁻¹ = 2⁻¹ := by
    rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨by simp, by simp⟩) (by simp),
      ENNReal.toReal_add (by simp) (by simp)]
    norm_num
  have hm0 : fin3BaseP₀ (X₀ ⁻¹' {x₀}) = 2⁻¹ := by rw [hP₀]; simp [X₀, hx01.symm, h36]
  have hm1 : fin3BaseP₀ (X₀ ⁻¹' {x₁}) = 2⁻¹ := by rw [hP₀]; simp [X₀, hx01]
  have hPpre (x) : P (X ⁻¹' {x}) = fin3BaseP₀ (X₀ ⁻¹' {x}) := by
    rw [show X ⁻¹' {x} = (X₀ ⁻¹' {x}) ×ˢ Set.univ by ext ⟨i, _⟩; simp [X],
      Measure.prod_prod, measure_univ, mul_one]
  refine ⟨inferInstance, hdet, hsuff, hX, by rw [hPpre, hm0]; simp, by rw [hPpre, hm1]; simp,
    fun x hx ↦ by
      by_contra hnot; push Not at hnot; apply hx
      rw [show X ⁻¹' {x} = ∅ by ext ⟨i, _⟩; fin_cases i <;> simp [X, X₀, hnot.1.symm, hnot.2.symm],
        measure_empty], ?_, ?_⟩
  · rw [condMechanismLaw_prodFst]; ext s hs
    rw [Measure.map_apply M₀.measurable_mech hs,
      cond_apply ((measurable_of_countable X₀) (measurableSet_singleton x₀)), hm0, inv_inv, hP₀]
    have h23 : (2 : ℝ≥0∞) * 3⁻¹ = ENNReal.ofReal (2 / 3) := by
      rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (by simp) (by simp)) (by simp),
        ENNReal.toReal_mul]
      norm_num
    have h13 : (2 : ℝ≥0∞) * 6⁻¹ = ENNReal.ofReal (1 / 3) := by
      rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (by simp) (by simp)) (by simp),
        ENNReal.toReal_mul]
      norm_num
    by_cases h0 : θ₀ ∈ s <;> by_cases h1 : θ₁ ∈ s <;>
      simp [X₀, hx01.symm, hM0, hM1, h0, h1, Measure.dirac_apply' _ hs, mul_add, h23, h13]
  · rw [condMechanismLaw_prodFst]; ext s hs
    rw [Measure.map_apply M₀.measurable_mech hs,
      cond_apply ((measurable_of_countable X₀) (measurableSet_singleton x₁)), hm1, inv_inv, hP₀]
    by_cases h2 : θ₂ ∈ s <;>
      simp [X₀, hx01, hM2, h2, Measure.dirac_apply' _ hs, ENNReal.mul_inv_cancel]

private lemma coxCounter₃_constX_cox (μ₀ : Measure (Fin 3)) [IsProbabilityMeasure μ₀]
    (x : EuclideanSpace ℝ (Fin 1))
    (hobs : ∀ ⦃t : ℝ⦄, 0 ≤ t → observationOperator coxCounterMech₃ μ₀ t = Real.exp (-t)) :
    let P := μ₀.prod (ProbabilityTheory.expMeasure 1)
    let M := coxCounterMech₃.prodFst; let T := canonicalEventTime coxCounterMech₃
    let X : Fin 3 × ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ x
    MechanismDeterminesSurvival M T P ∧ MechanismSufficiency M T X P ∧ P (X ⁻¹' {x}) ≠ 0 ∧
      condMechanismLaw M X P x = μ₀ ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → groupSurvival P T X x t = Real.exp (-t)) ∧
      IsCoxProportionalHazards P T X (fun _ ↦ 1) 0 ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → observableHazard P T X x t = 1) := by
  intro P M T X
  have hQ := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  obtain ⟨hdet, hsuff⟩ := canonicalEventTime_realizes_mechanism coxCounterMech₃
    (X := fun _ : Fin 3 ↦ x) measurable_const μ₀
  have hlaw : condMechanismLaw M X P x = μ₀ := by
    rw [condMechanismLaw_prodFst_const, show coxCounterMech₃.mech = id from rfl, Measure.map_id]
  have hx_ne : P (X ⁻¹' {x}) ≠ 0 := by simp [X]
  have hS : ∀ ⦃t : ℝ⦄, 0 ≤ t → groupSurvival P T X x t = Real.exp (-t) := fun t ht ↦ by
    rw [groupSurvival_eq_integral_condMechanismLaw M P hdet hsuff measurable_const
      (measurableSet_singleton x) hx_ne ht, hlaw]
    simp_rw [show M = coxCounterMech₃.prodFst from rfl,
      IndividualHazardMechanism.prodFst_individualSurvival]
    simpa [observationOperator_def] using hobs ht
  have hcox : IsCoxProportionalHazards P T X (fun _ ↦ 1) 0 :=
    isCoxProportionalHazards_of_exp_groupSurvival P 1 0 fun y hy t ht ↦ by
      have hyx : y = x := by
        by_contra hne; apply hy
        rw [show X ⁻¹' {y} = ∅ by ext; simp [X, Ne.symm hne], measure_empty]
      simpa [hyx] using hS ht
  refine ⟨hdet, hsuff, hx_ne, hlaw, hS, hcox, fun t ht ↦ ?_⟩
  have hcx := (isCoxProportionalHazards_iff _ _ _ _ _).mp hcox ht x hx_ne
  simpa using hcx

/-- Finite-support counterexample (`β ≠ 0`, `ΘSpace = Fin 2`) where `IsCoxProportionalHazards`,
observable hazard agreement for all `t ≥ 0`, and risk-set hazard agreement hold with an
invertible `x`-varying `2 × 2` posterior matrix `W(t)`, yet individual hazards are non-proportional
(even without positivity constraints on the scale factors). -/
theorem exists_cox_nonproportional_individual_hazards :
    ∃ (P : Measure (Fin 3 × ℝ)) (_ : IsProbabilityMeasure P)
      (M : IndividualHazardMechanism (Fin 3 × ℝ) (Fin 2)) (T : Fin 3 × ℝ → ℝ≥0∞)
      (X : Fin 3 × ℝ → EuclideanSpace ℝ (Fin 1)) (h0 : ℝ → ℝ) (β : EuclideanSpace ℝ (Fin 1)),
      MechanismDeterminesSurvival M T P ∧ MechanismSufficiency M T X P ∧ Measurable X ∧ β ≠ 0 ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → h0 t = 1) ∧
      let x₀ : EuclideanSpace ℝ (Fin 1) := 0; let x₁ : _ := EuclideanSpace.single 0 1
      P (X ⁻¹' {x₀}) ≠ 0 ∧ P (X ⁻¹' {x₁}) ≠ 0 ∧ IsCoxProportionalHazards P T X h0 β ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → observableHazard P T X x₀ t = 1 * Real.exp (inner ℝ β x₀) ∧
        observableHazard P T X x₁ t = 1 * Real.exp (inner ℝ β x₁)) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → riskSetHazardExpectation M P T X x₀ t = 1 * Real.exp (inner ℝ β x₀) ∧
        riskSetHazardExpectation M P T X x₁ t = 1 * Real.exp (inner ℝ β x₁)) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j k ↦
          (riskSetCondLaw M P T X (if j = 0 then x₀ else x₁) t).real {k}
        IsUnit W.det ∧ W 0 ≠ W 1) ∧
      (¬ ∃ (h_star : ℝ → ℝ) (c : Fin 2 → ℝ),
        ∀ k, ∀ ⦃t : ℝ⦄, 0 ≤ t → M.hazard k t = c k * h_star t) := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hx01 : x₀ ≠ x₁ := fun h ↦ by simpa [x₀, x₁] using congrArg (· 0) h
  let β : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (Real.log 2)
  let h0 : ℝ → ℝ := fun _ ↦ 1
  obtain ⟨hP, hdet, hsuff, hX, hx₀_ne, hx₁_ne, hsupp, hlaw₀, hlaw₁⟩ :=
    fin3_condLaw_setup coxCounterMech₂ hx01 (0 : Fin 2) 1 1 rfl rfl rfl
  let X₀ : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun i ↦ if i = 2 then x₁ else x₀
  let P := fin3BaseP₀.prod (ProbabilityTheory.expMeasure 1); let M := coxCounterMech₂.prodFst
  let T := canonicalEventTime coxCounterMech₂; let X : Fin 3 × ℝ → _ := fun p ↦ X₀ p.1
  have hs0 {t : ℝ} (ht : 0 ≤ t) : M.individualSurvival 0 t = coxCounterSurv₀ t := by
    rw [show M = coxCounterMech₂.prodFst from rfl,
      IndividualHazardMechanism.prodFst_individualSurvival, coxCounterMech₂_surv 0 ht,
      Fin.castSucc_zero, coxCounterMech₃_surv₀ ht]
  have hs1 {t : ℝ} (ht : 0 ≤ t) : M.individualSurvival 1 t = Real.exp (-2 * t) := by
    rw [show M = coxCounterMech₂.prodFst from rfl,
      IndividualHazardMechanism.prodFst_individualSurvival, coxCounterMech₂_surv 1 ht,
      Fin.castSucc_one, coxCounterMech₃_surv₁ ht]
  have hS₀ {t : ℝ} (ht : 0 ≤ t) : groupSurvival P T X x₀ t = Real.exp (-t) := by
    rw [groupSurvival_eq_integral_condMechanismLaw M P hdet hsuff hX (measurableSet_singleton x₀)
      hx₀_ne ht, hlaw₀, integral_two_ofReal 0 1 (by norm_num) (by norm_num) _
      (M.measurable_individualSurvival t), hs0 ht, hs1 ht]; exact coxCounter_mix_surv t
  have hS₁ {t : ℝ} (ht : 0 ≤ t) : groupSurvival P T X x₁ t = Real.exp (-2 * t) := by
    rw [groupSurvival_eq_integral_condMechanismLaw M P hdet hsuff hX (measurableSet_singleton x₁)
        hx₁_ne ht, hlaw₁, integral_dirac' (fun θ ↦ M.individualSurvival θ t) 1
        (M.measurable_individualSurvival t).stronglyMeasurable, hs1 ht]
  have hin₀ : Real.exp (inner ℝ β x₀) = 1 := by simp [x₀]
  have hin₁ : Real.exp (inner ℝ β x₁) = 2 := by
    rw [show inner ℝ β x₁ = Real.log 2 by simp [β, x₁, EuclideanSpace.inner_single_right],
      Real.exp_log (by norm_num)]
  have hcox := isCoxProportionalHazards_of_exp_groupSurvival P 1 β fun x hx t ht ↦ by
    rcases hsupp x hx with rfl | rfl <;> [simpa [hin₀] using hS₀ ht; simpa [hin₁] using hS₁ ht]
  have hrisk₀ {t : ℝ} (ht : 0 ≤ t) :
      riskSetHazardExpectation M P T X x₀ t = 1 * Real.exp (inner ℝ β x₀) := by
    rw [riskSetHazardExpectation_eq_div M P hdet hsuff hX (measurableSet_singleton x₀) hx₀_ne ht,
      hS₀ ht, hin₀, mul_one, hlaw₀, integral_two_ofReal 0 1 (by norm_num) (by norm_num)
        (fun θ ↦ M.hazard θ t * M.individualSurvival θ t)
        ((M.measurable_hazard_apply t).mul (M.measurable_individualSurvival t)),
      hs0 ht, hs1 ht, show M = coxCounterMech₂.prodFst from rfl,
      IndividualHazardMechanism.prodFst_hazard,
      show coxCounterMech₂.hazard 0 t = coxCounterHazard₀ t from ite_eq_left ht,
      show coxCounterMech₂.hazard 1 t = 2 from rfl]
    dsimp [coxCounterHazard₀, coxCounterSurv₀]
    rw [show Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) by rw [← Real.exp_add]; ring_nf]
    field_simp [(Real.exp_pos (-t)).ne', (coxCounterDenom_pos ht).ne']; ring
  have hrisk₁ {t : ℝ} (ht : 0 ≤ t) :
      riskSetHazardExpectation M P T X x₁ t = 1 * Real.exp (inner ℝ β x₁) := by
    rw [riskSetHazardExpectation_eq_div M P hdet hsuff hX (measurableSet_singleton x₁) hx₁_ne ht,
      hS₁ ht, hin₁, one_mul, hlaw₁,
      integral_dirac' (fun θ ↦ M.hazard θ t * M.individualSurvival θ t) 1
        ((M.measurable_hazard_apply t).mul (M.measurable_individualSurvival t)).stronglyMeasurable,
      hs1 ht, show M = coxCounterMech₂.prodFst from rfl,
      IndividualHazardMechanism.prodFst_hazard, show coxCounterMech₂.hazard 1 t = 2 from rfl]
    field_simp [(Real.exp_pos (-2 * t)).ne']
  have hW_props : ∀ ⦃t : ℝ⦄, 0 ≤ t → let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j k ↦
        (riskSetCondLaw M P T X (if j = 0 then x₀ else x₁) t).real {k}
      IsUnit W.det ∧ W 0 ≠ W 1 := fun t ht ↦ by
    dsimp only
    set W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j k ↦
      (riskSetCondLaw M P T X (if j = 0 then x₀ else x₁) t).real {k}
    have hw {x} (hx : P (X ⁻¹' {x}) ≠ 0) (k : Fin 2) :
        (riskSetCondLaw M P T X x t).real {k} =
          (∫ θ, Set.indicator {k} (fun θ ↦ M.individualSurvival θ t) θ
            ∂condMechanismLaw M X P x) / groupSurvival P T X x t := by
      rw [riskSetCondLaw_real_apply M P hdet hsuff hX (measurableSet_singleton x) hx ht
        (measurableSet_singleton k), integral_indicator (measurableSet_singleton k)]
    have hm (k : Fin 2) : Measurable (Set.indicator ({k} : Set (Fin 2))
        fun θ ↦ M.individualSurvival θ t) :=
      (M.measurable_individualSurvival t).indicator (measurableSet_singleton k)
    have hw00 : W 0 0 = 1 - (1 / 3 : ℝ) * Real.exp (-t) := by
      rw [show W 0 0 = (riskSetCondLaw M P T X x₀ t).real {0} from rfl, hw hx₀_ne 0, hS₀ ht,
        hlaw₀, integral_two_ofReal 0 1 (by norm_num) (by norm_num) _ (hm 0)]
      simp only [Set.indicator_of_mem (Set.mem_singleton (0 : Fin 2)),
        Set.indicator_of_notMem (by decide : (1 : Fin 2) ∉ ({0} : Set (Fin 2))), mul_zero,
        add_zero, hs0 ht]; dsimp [coxCounterSurv₀]
      rw [show Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) by rw [← Real.exp_add]; ring_nf]
      field_simp [(Real.exp_pos (-t)).ne']
    have hw10 : W 1 0 = 0 := by
      rw [show W 1 0 = (riskSetCondLaw M P T X x₁ t).real {0} from rfl, hw hx₁_ne 0, hlaw₁,
        integral_dirac' _ 1 (hm 0).stronglyMeasurable]; simp
    have hw11 : W 1 1 = 1 := by
      rw [show W 1 1 = (riskSetCondLaw M P T X x₁ t).real {1} from rfl, hw hx₁_ne 1, hS₁ ht,
        hlaw₁, integral_dirac' _ 1 (hm 1).stronglyMeasurable]; simp [hs1 ht]
    have hdetW : W.det = 1 - (1 / 3 : ℝ) * Real.exp (-t) := by
      rw [Matrix.det_fin_two, hw00, hw10, hw11, mul_one, mul_zero, sub_zero]
    have hexp := Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)
    refine ⟨isUnit_iff_ne_zero.mpr (by linarith : 0 < W.det).ne', fun hrow ↦ ?_⟩
    have hv := congrFun hrow 0; rw [hw00, hw10] at hv; linarith
  have hobs₀ : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      observableHazard P T X x₀ t = 1 * Real.exp (inner ℝ β x₀) := fun t ht ↦ by
    have hcx := (isCoxProportionalHazards_iff _ _ _ _ _).mp hcox ht x₀ hx₀_ne
    dsimp only [T, X, X₀]; simpa using hcx
  have hobs₁ : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      observableHazard P T X x₁ t = 1 * Real.exp (inner ℝ β x₁) := fun t ht ↦ by
    have hcx := (isCoxProportionalHazards_iff _ _ _ _ _).mp hcox ht x₁ hx₁_ne
    dsimp only [T, X, X₀]; simpa using hcx
  exact ⟨P, hP, M, T, X, h0, β, hdet, hsuff, hX, fun h ↦ by
      have hv := congrArg (· 0) h; simp [β] at hv
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)],
    fun _ _ ↦ rfl, hx₀_ne, hx₁_ne, hcox, fun t ht ↦ ⟨hobs₀ ht, hobs₁ ht⟩,
    fun t ht ↦ ⟨hrisk₀ ht, hrisk₁ ht⟩, hW_props, fun ⟨h_star, c, hc⟩ ↦
      not_proportional_coxCounterHazard₀_two ⟨h_star, c 0, c 1, fun t ht ↦
        ⟨by simpa [M, coxCounterMech₂] using hc 0 ht,
         by simpa [M, coxCounterMech₂] using hc 1 ht⟩⟩⟩

/-- All-covariates `β = 0` 3-mechanism counterexample: for EVERY `x : EuclideanSpace ℝ (Fin 1)`,
`κ x = ((2/3) f x) δ₀ + ((1/3) f x) δ₁ + (1 - f x) δ₂` (`f x = (1 + cos (x 0)) / 2`) yields
`exp(-t)` survival and Cox hazard `1` on all `t ≥ 0`, while conditional mechanism laws vary with
`x`, joint risk-set laws differ across covariates, and individual hazards are non-proportional. -/
theorem exists_all_covariates_cox_nonproportional_mechanisms :
    ∃ (M₀ : IndividualHazardMechanism (Fin 3) (Fin 3))
      (κ : EuclideanSpace ℝ (Fin 1) → Measure (Fin 3)) (h0 : ℝ → ℝ),
      (∀ ⦃t : ℝ⦄, 0 ≤ t → h0 t = 1) ∧
      κ 0 ≠ κ (EuclideanSpace.single 0 Real.pi) ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), IsProbabilityMeasure (κ x)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), ∀ ⦃t : ℝ⦄, 0 ≤ t →
        observationOperator M₀ (κ x) t = Real.exp (-t)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 1),
        let Px := (κ x).prod (ProbabilityTheory.expMeasure 1)
        let Mx := M₀.prodFst; let Tx := canonicalEventTime M₀
        let Xx : Fin 3 × ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ x
        MechanismDeterminesSurvival Mx Tx Px ∧ MechanismSufficiency Mx Tx Xx Px ∧
        condMechanismLaw Mx Xx Px x = κ x ∧ IsCoxProportionalHazards Px Tx Xx h0 0 ∧
        (∀ ⦃t : ℝ⦄, 0 ≤ t → observableHazard Px Tx Xx x t =
          1 * Real.exp (inner ℝ (0 : EuclideanSpace ℝ (Fin 1)) x))) ∧
      (∃ (P : Measure (Fin 3 × ℝ)) (_ : IsProbabilityMeasure P)
        (X : Fin 3 × ℝ → EuclideanSpace ℝ (Fin 1)),
        let M := M₀.prodFst; let T := canonicalEventTime M₀
        MechanismDeterminesSurvival M T P ∧ MechanismSufficiency M T X P ∧ Measurable X ∧
        P (X ⁻¹' {0}) ≠ 0 ∧ P (X ⁻¹' {EuclideanSpace.single 0 Real.pi}) ≠ 0 ∧
        condMechanismLaw M X P 0 = κ 0 ∧
        condMechanismLaw M X P (EuclideanSpace.single 0 Real.pi) =
          κ (EuclideanSpace.single 0 Real.pi) ∧
        IsCoxProportionalHazards P T X h0 0 ∧
        (∀ ⦃t : ℝ⦄, 0 ≤ t →
          observableHazard P T X 0 t =
            1 * Real.exp (inner ℝ (0 : EuclideanSpace ℝ (Fin 1)) 0) ∧
          observableHazard P T X (EuclideanSpace.single 0 Real.pi) t =
            1 * Real.exp (inner ℝ (0 : EuclideanSpace ℝ (Fin 1))
              (EuclideanSpace.single 0 Real.pi))) ∧
        (∀ ⦃t : ℝ⦄, 0 ≤ t → riskSetCondLaw M P T X 0 t ≠
          riskSetCondLaw M P T X (EuclideanSpace.single 0 Real.pi) t)) ∧
      (¬ ∃ (h_star : ℝ → ℝ) (c : Fin 3 → ℝ),
        ∀ k, ∀ ⦃t : ℝ⦄, 0 ≤ t → M₀.hazard k t = c k * h_star t) := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 + Real.cos (x 0)) / 2
  have hf (x) : 0 ≤ f x ∧ f x ≤ 1 := by
    dsimp [f]; constructor <;> linarith [Real.neg_one_le_cos (x 0), Real.cos_le_one (x 0)]
  let w : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ :=
    fun x i ↦ if i = 0 then (2 / 3 : ℝ) * f x else if i = 1 then (1 / 3 : ℝ) * f x else 1 - f x
  let κ : EuclideanSpace ℝ (Fin 1) → Measure (Fin 3) :=
    fun x ↦ ∑ k : Fin 3, ENNReal.ofReal (w x k) • Measure.dirac k
  have hw_nn (x) (k : Fin 3) : 0 ≤ w x k := by
    obtain ⟨hf0, hf1⟩ := hf x; fin_cases k <;> simp [w] <;> linarith
  let h0 : ℝ → ℝ := fun _ ↦ 1
  let xπ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 Real.pi
  have hf0 : f 0 = 1 := by simp [f]
  have hfπ : f xπ = 0 := by simp [f, xπ]
  have hκ0 : κ 0 = ENNReal.ofReal (2 / 3) • Measure.dirac 0 +
      ENNReal.ofReal (1 / 3) • Measure.dirac 1 := by
    simp [κ, Fin.sum_univ_three, w, hf0]
  have hκπ : κ xπ = Measure.dirac 2 := by
    simp [κ, Fin.sum_univ_three, w, hfπ]
  have hκ_ne : κ 0 ≠ κ xπ := fun h ↦ by
    have hv := congrArg (fun ν : Measure (Fin 3) ↦ ν {2}) h
    rw [hκ0, hκπ] at hv; simp at hv
  have hκp (x) : IsProbabilityMeasure (κ x) := isProbabilityMeasure_ofReal_sum Finset.univ
    (w x) (fun k ↦ k) (fun k _ ↦ hw_nn x k) (by simp [w, Fin.sum_univ_three]; ring)
  have hκo : ∀ x : EuclideanSpace ℝ (Fin 1), ∀ ⦃t : ℝ⦄, 0 ≤ t →
      observationOperator coxCounterMech₃ (κ x) t = Real.exp (-t) := fun x t ht ↦ by
    rw [observationOperator_def]; dsimp only [κ]
    rw [integral_ofReal_sum Finset.univ (w x) (fun k ↦ k) (fun k _ ↦ hw_nn x k) _
      (coxCounterMech₃.measurable_individualSurvival t), Fin.sum_univ_three]
    simp only [w, ↓reduceIte, Fin.isValue, Fin.reduceEq]
    rw [coxCounterMech₃_surv₀ ht, coxCounterMech₃_surv₁ ht, coxCounterMech₃_surv₂ ht]
    linear_combination f x * coxCounter_mix_surv t
  have hfiber : ∀ x : EuclideanSpace ℝ (Fin 1),
      let Px := (κ x).prod (ProbabilityTheory.expMeasure 1)
      let Mx := coxCounterMech₃.prodFst; let Tx := canonicalEventTime coxCounterMech₃
      let Xx : Fin 3 × ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ x
      MechanismDeterminesSurvival Mx Tx Px ∧ MechanismSufficiency Mx Tx Xx Px ∧
      condMechanismLaw Mx Xx Px x = κ x ∧ IsCoxProportionalHazards Px Tx Xx h0 0 ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → observableHazard Px Tx Xx x t =
        1 * Real.exp (inner ℝ (0 : EuclideanSpace ℝ (Fin 1)) x)) := fun x ↦ by
    have hk := hκp x
    obtain ⟨hdet, hsuff, -, hlaw, -, hcox, hobs⟩ := coxCounter₃_constX_cox (κ x) x (hκo x)
    exact ⟨hdet, hsuff, hlaw, hcox, fun t ht ↦ by simpa using hobs ht⟩
  have hjoint : ∃ (P : Measure (Fin 3 × ℝ)) (_ : IsProbabilityMeasure P)
      (X : Fin 3 × ℝ → EuclideanSpace ℝ (Fin 1)),
      let M := coxCounterMech₃.prodFst; let T := canonicalEventTime coxCounterMech₃
      MechanismDeterminesSurvival M T P ∧ MechanismSufficiency M T X P ∧ Measurable X ∧
      P (X ⁻¹' {0}) ≠ 0 ∧ P (X ⁻¹' {xπ}) ≠ 0 ∧
      condMechanismLaw M X P 0 = κ 0 ∧ condMechanismLaw M X P xπ = κ xπ ∧
      IsCoxProportionalHazards P T X h0 0 ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t →
        observableHazard P T X 0 t =
          1 * Real.exp (inner ℝ (0 : EuclideanSpace ℝ (Fin 1)) 0) ∧
        observableHazard P T X xπ t =
          1 * Real.exp (inner ℝ (0 : EuclideanSpace ℝ (Fin 1)) xπ)) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → riskSetCondLaw M P T X 0 t ≠ riskSetCondLaw M P T X xπ t) := by
    have h0π : (0 : EuclideanSpace ℝ (Fin 1)) ≠ xπ := fun h ↦ by
      have hv := congrArg (· 0) h; simp [xπ] at hv; exact Real.pi_ne_zero hv.symm
    obtain ⟨hP, hdet, hsuff, hX, hne0, hneπ, hsupp, hlaw0_raw, hlawπ_raw⟩ :=
      fin3_condLaw_setup coxCounterMech₃ h0π (0 : Fin 3) 1 2 rfl rfl rfl
    let X₀ : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun i ↦ if i = 2 then xπ else 0
    let P := fin3BaseP₀.prod (ProbabilityTheory.expMeasure 1); let M := coxCounterMech₃.prodFst
    let T := canonicalEventTime coxCounterMech₃; let X : Fin 3 × ℝ → _ := fun p ↦ X₀ p.1
    have hsurv (x) (hx : P (X ⁻¹' {x}) ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
        groupSurvival P T X x t = Real.exp (-t) := by
      rw [groupSurvival_eq_integral_condMechanismLaw M P hdet hsuff hX (measurableSet_singleton x)
        hx ht]
      rcases hsupp x hx with rfl | rfl
      · rw [hlaw0_raw]; exact coxCounter₃_mix_surv ht
      · rw [hlawπ_raw, integral_dirac' (fun θ ↦ M.individualSurvival θ t) 2
          (M.measurable_individualSurvival t).stronglyMeasurable,
          show M = coxCounterMech₃.prodFst from rfl,
          IndividualHazardMechanism.prodFst_individualSurvival, coxCounterMech₃_surv₂ ht]
    have hcox : IsCoxProportionalHazards P T X h0 0 :=
      isCoxProportionalHazards_of_exp_groupSurvival P 1 0
        (fun x hx t ht ↦ by simpa using hsurv x hx ht)
    refine ⟨P, hP, X, hdet, hsuff, hX, hne0, hneπ, hlaw0_raw.trans hκ0.symm,
      hlawπ_raw.trans hκπ.symm, hcox,
      fun t ht ↦ ⟨by simpa [h0] using (isCoxProportionalHazards_iff _ _ _ _ _).mp hcox ht 0 hne0,
        by simpa [h0] using (isCoxProportionalHazards_iff _ _ _ _ _).mp hcox ht xπ hneπ⟩,
      fun t ht hEq ↦ ?_⟩
    have hval := congrArg (fun ν : Measure (Fin 3) ↦ ν.real {2}) hEq
    have hm2 : Measurable (Set.indicator ({2} : Set (Fin 3)) fun θ ↦ M.individualSurvival θ t) :=
      (M.measurable_individualSurvival t).indicator (measurableSet_singleton 2)
    rw [riskSetCondLaw_real_apply M P hdet hsuff hX (measurableSet_singleton 0) hne0 ht
        (measurableSet_singleton 2),
      riskSetCondLaw_real_apply M P hdet hsuff hX (measurableSet_singleton xπ) hneπ ht
        (measurableSet_singleton 2), hsurv 0 hne0 ht, hsurv xπ hneπ ht, hlaw0_raw, hlawπ_raw,
      ← integral_indicator (measurableSet_singleton 2),
      ← integral_indicator (measurableSet_singleton 2),
      integral_two_ofReal 0 1 (by norm_num) (by norm_num) _ hm2,
      integral_dirac' _ 2 hm2.stronglyMeasurable] at hval
    simp [show M = coxCounterMech₃.prodFst from rfl,
      IndividualHazardMechanism.prodFst_individualSurvival, coxCounterMech₃_surv₂ ht] at hval
  exact ⟨coxCounterMech₃, κ, h0, fun _ _ ↦ rfl, hκ_ne, hκp, hκo, hfiber, hjoint,
    fun ⟨h_star, c, hc⟩ ↦
      not_proportional_coxCounterHazard₀_two ⟨h_star, c 0, c 1, fun t ht ↦ ⟨hc 0 ht, hc 1 ht⟩⟩⟩

/-- Non-uniqueness of `(h₀, β)` and conditional mechanism laws under identical Cox survival. -/
theorem cox_nonunique_baseline_mechanisms :
    (∃ (P : Measure (Bool × ℝ)) (_ : IsProbabilityMeasure P)
        (M : IndividualHazardMechanism (Bool × ℝ) Unit) (T : Bool × ℝ → ℝ≥0∞)
        (X : Bool × ℝ → EuclideanSpace ℝ (Fin 2)) (h0₁ h0₂ : ℝ → ℝ)
        (β₁ β₂ : EuclideanSpace ℝ (Fin 2)),
        MechanismDeterminesSurvival M T P ∧ MechanismSufficiency M T X P ∧ Measurable X ∧
        (∃ x₀ x₁, x₀ ≠ x₁ ∧ P (X ⁻¹' {x₀}) ≠ 0 ∧ P (X ⁻¹' {x₁}) ≠ 0) ∧
        h0₁ ≠ h0₂ ∧ β₁ ≠ β₂ ∧
        IsCoxProportionalHazards P T X h0₁ β₁ ∧ IsCoxProportionalHazards P T X h0₂ β₂) ∧
    (∃ (P₁ P₂ : Measure (Fin 3 × ℝ)) (_ : IsProbabilityMeasure P₁) (_ : IsProbabilityMeasure P₂)
        (M : IndividualHazardMechanism (Fin 3 × ℝ) (Fin 3)) (T : Fin 3 × ℝ → ℝ≥0∞)
        (X : Fin 3 × ℝ → EuclideanSpace ℝ (Fin 1)) (h0 : ℝ → ℝ),
        MechanismDeterminesSurvival M T P₁ ∧ MechanismSufficiency M T X P₁ ∧
        MechanismDeterminesSurvival M T P₂ ∧ MechanismSufficiency M T X P₂ ∧
        P₁ (X ⁻¹' {0}) ≠ 0 ∧ P₂ (X ⁻¹' {0}) ≠ 0 ∧
        condMechanismLaw M X P₁ 0 ≠ condMechanismLaw M X P₂ 0 ∧
        (∀ ⦃t : ℝ⦄, 0 ≤ t → groupSurvival P₁ T X 0 t = groupSurvival P₂ T X 0 t) ∧
        IsCoxProportionalHazards P₁ T X h0 0 ∧ IsCoxProportionalHazards P₂ T X h0 0) := by
  have hQ := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos; constructor
  · let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
    let X₀ : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦ if b then x₁ else x₀
    let M₀ := IndividualHazardMechanism.ofRate (fun _ : Bool ↦ ()) (fun _ ↦ 1)
      measurable_const measurable_const (fun _ ↦ zero_le_one)
    let P₀ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false +
      (1 / 2 : ℝ≥0∞) • Measure.dirac true
    have hP₀ : IsProbabilityMeasure P₀ := ⟨by simp [P₀, ENNReal.inv_two_add_inv_two]⟩
    let P := P₀.prod (ProbabilityTheory.expMeasure 1); let M := M₀.prodFst
    let T := canonicalEventTime M₀; let X : Bool × ℝ → _ := fun p ↦ X₀ p.1
    have hX : Measurable X := (measurable_of_countable X₀).comp measurable_fst
    obtain ⟨hdet, hsuff⟩ := canonicalEventTime_realizes_mechanism M₀ (measurable_of_countable X₀) P₀
    have hx_ne (b : Bool) : P (X ⁻¹' {X₀ b}) ≠ 0 := by
      have hm := measure_mono (μ := P) (show ({b} : Set Bool) ×ˢ Set.univ ⊆ X ⁻¹' {X₀ b} from
        fun ⟨b', _⟩ hb' ↦ by simp_all [X])
      intro h0; rw [h0, Measure.prod_prod] at hm; cases b <;> simp [P₀] at hm
    let h0₁ : ℝ → ℝ := fun _ ↦ 1
    let h0₂ : ℝ → ℝ := fun _ ↦ Real.exp 1
    let β₁ : EuclideanSpace ℝ (Fin 2) := 0
    let β₂ : EuclideanSpace ℝ (Fin 2) := -EuclideanSpace.single 0 1
    have hsupp (x : EuclideanSpace ℝ (Fin 2)) (hx : P (X ⁻¹' {x}) ≠ 0) : x = x₀ ∨ x = x₁ := by
      by_contra hnot; push Not at hnot; apply hx
      rw [show X ⁻¹' {x} = ∅ by ext ⟨b, _⟩; cases b <;> simp [X, X₀, hnot.1.symm, hnot.2.symm],
        measure_empty]
    have hS (x : EuclideanSpace ℝ (Fin 2)) (hx : P (X ⁻¹' {x}) ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
        groupSurvival P T X x t = Real.exp (-t) := by
      have hpx := isProbabilityMeasure_condMechanismLaw M X P hx
      rw [groupSurvival_eq_integral_condMechanismLaw M P hdet hsuff hX (measurableSet_singleton x)
        hx ht]; simp [M, M₀, ht]
    refine ⟨P, inferInstance, M, T, X, h0₁, h0₂, β₁, β₂, hdet, hsuff, hX,
      ⟨x₀, x₁, fun h ↦ by simpa [x₀, x₁] using congrArg (· 1) h,
        by simpa [X₀] using hx_ne false, by simpa [X₀] using hx_ne true⟩,
      fun h ↦ by have hv := congrFun h 0; dsimp [h0₁, h0₂] at hv
                 linarith [Real.add_one_le_exp (1 : ℝ)],
      fun h ↦ by simpa [β₁, β₂] using congrArg (· 0) h,
      isCoxProportionalHazards_of_exp_groupSurvival P 1 β₁
        (fun x hx t ht ↦ by simpa [β₁] using hS x hx ht),
      isCoxProportionalHazards_of_exp_groupSurvival P (Real.exp 1) β₂ (fun x hx t ht ↦ by
        rw [hS x hx ht]; congr 1; rcases hsupp x hx with rfl | rfl
        · simp [β₂, x₀, ← Real.exp_add]
        · have hin : inner ℝ β₂ x₁ = -1 := by
            simp [β₂, x₁, inner_add_right, EuclideanSpace.inner_single_right]
          simp [hin, ← Real.exp_add])⟩
  · let P₀₁ : Measure (Fin 3) := Measure.dirac 2
    let P₀₂ : Measure (Fin 3) :=
      ENNReal.ofReal (2 / 3) • Measure.dirac 0 + ENNReal.ofReal (1 / 3) • Measure.dirac 1
    have hP₀₂ : IsProbabilityMeasure P₀₂ := ⟨by
      rw [show P₀₂ = ENNReal.ofReal (2 / 3) • Measure.dirac 0 +
          ENNReal.ofReal (1 / 3) • Measure.dirac 1 from rfl,
        add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        measure_univ, measure_univ, mul_one, mul_one,
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num⟩
    have hobs₁ : ∀ ⦃t : ℝ⦄, 0 ≤ t → observationOperator coxCounterMech₃ P₀₁ t = Real.exp (-t) :=
      fun t ht ↦ by rw [observationOperator_dirac, coxCounterMech₃_surv₂ ht]
    have hobs₂ : ∀ ⦃t : ℝ⦄, 0 ≤ t → observationOperator coxCounterMech₃ P₀₂ t = Real.exp (-t) :=
      fun t ht ↦ by
        rw [observationOperator_def, integral_two_ofReal 0 1 (by norm_num) (by norm_num) _
          (coxCounterMech₃.measurable_individualSurvival t), coxCounterMech₃_surv₀ ht,
          coxCounterMech₃_surv₁ ht]; exact coxCounter_mix_surv t
    obtain ⟨hdet₁, hsuff₁, hx₁, hlaw₁, hS₁, hcox₁, -⟩ := coxCounter₃_constX_cox P₀₁ 0 hobs₁
    obtain ⟨hdet₂, hsuff₂, hx₂, hlaw₂, hS₂, hcox₂, -⟩ := coxCounter₃_constX_cox P₀₂ 0 hobs₂
    exact ⟨_, _, inferInstance, inferInstance, _, _, _, _, hdet₁, hsuff₁, hdet₂, hsuff₂, hx₁, hx₂,
      fun h ↦ by have hv := congrArg (fun ν : Measure (Fin 3) ↦ ν {2}) h
                 rw [hlaw₁, hlaw₂] at hv; simp [P₀₁, P₀₂] at hv,
      fun t ht ↦ (hS₁ ht).trans (hS₂ ht).symm, hcox₁, hcox₂⟩
end CoxCounterexamples

end Papers.arxiv_2603_24276
