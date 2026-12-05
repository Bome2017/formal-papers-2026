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
public import Papers.arxiv_2603_24276.Identifiability
public import Papers.arxiv_2603_24276.Representation

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Multiplicative Frailty Models and Discrete Survival Clustering

Sections 4.2 and 4.4 of Xijia Liu (`arXiv:2603.24276v1`): multiplicative frailty mechanisms
`h_{(z, x)}(t) = z h₀(t) exp⟨β, x⟩`, conditional and independent-frailty Laplace survival
representations, two-point frailty selection attenuation, and finite discrete survival-clustering
mixtures (`∑_k π_k(x) δ_{θ_k}`).

## Main declarations
- `frailtyMechanism`, `frailty_individualSurvival_eq`, `frailty_groupSurvival_eq_laplace`,
  `frailty_cond_law_eq_map_of_indepFun`, `frailty_groupSurvival_eq_laplace_of_indepFun`,
  `twoPointFrailty_observableHazard_decreasing`.
- `discreteMechanismMixture`, `isProbabilityMeasure_discreteMechanismMixture`,
  `observationOperator_discreteMechanismMixture`, `groupSurvival_discreteMechanismMixture`,
  `discreteMechanismMixture_nonidentifiable`.

## Source correspondence
- `M0_arXiv_v1_afterSS.tex:677-696` (Section 4.2, Frailty Models).
- `M0_arXiv_v1_afterSS.tex:728-756` (Section 4.4, Discrete Mechanism Representations and Survival
  Clustering).
-/

public section
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2603_24276

/-! ### 1. Local probability and calculus helpers -/

section Helpers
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

private lemma observableHazard_eq_of_eventuallyEq {Ω XSpace : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T : Ω → ℝ≥0∞) (X : Ω → XSpace) (x : XSpace) {t : ℝ} (ht : 0 < t)
    {S : ℝ → ℝ} (hS_pos : S t ≠ 0) {d : ℝ} (hd : HasDerivAt S d t)
    (hev : ∀ ⦃u : ℝ⦄, 0 ≤ u → groupSurvival P T X x u = S u) :
    observableHazard P T X x t = -(d / S t) := by
  have h : (fun u ↦ Real.log (groupSurvival P T X x u)) =ᶠ[𝓝 t] (fun u ↦ Real.log (S u)) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu; rw [hev (mem_Ioi.mp hu).le]
  rw [observableHazard_def,
    ((hd.log hS_pos).congr_of_eventuallyEq h).hasDerivWithinAt.derivWithin
      (uniqueDiffWithinAt_Ici t)]
end Helpers

/-! ### 2. Multiplicative frailty models (`M0_arXiv_v1_afterSS.tex:677-696`) -/

section FrailtyModels
section FrailtyVars
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
  (Z : Ω → ℝ) (X : Ω → EuclideanSpace ℝ (Fin d)) (h0 : ℝ → ℝ) (β : EuclideanSpace ℝ (Fin d))
  (hZ : Measurable Z) (hX : Measurable X) (hh0_meas : Measurable h0)
  (hh0_nonneg : ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ h0 t)
  (hh0_int : ∀ ⦃t : ℝ⦄, 0 ≤ t → IntervalIntegrable h0 volume 0 t)

/-- Multiplicative frailty individual hazard mechanism with
`h_{(z, x)}(t) = max z 0 * h₀(t) exp⟨β, x⟩`. -/
noncomputable def frailtyMechanism :
    IndividualHazardMechanism Ω (ℝ × EuclideanSpace ℝ (Fin d)) where
  mech ω := (Z ω, X ω); hazard p t := max p.1 0 * h0 t * Real.exp (inner ℝ β p.2)
  measurable_mech := hZ.prodMk hX
  measurable_hazard :=
    (((measurable_fst.comp measurable_fst).max measurable_const).mul
      (hh0_meas.comp measurable_snd)).mul
      ((Real.continuous_exp.comp (Continuous.inner continuous_const continuous_id)).measurable.comp
        (measurable_snd.comp measurable_fst))
  hazard_nonneg p _ ht :=
    mul_nonneg (mul_nonneg (le_max_right p.1 0) (hh0_nonneg ht)) (Real.exp_pos _).le
  hazard_intervalIntegrable p _ ht :=
    ((hh0_int ht).const_mul (max p.1 0)).mul_const (Real.exp (inner ℝ β p.2))

@[simp, grind =] theorem frailtyMechanism_mech (ω : Ω) :
    (frailtyMechanism Z X h0 β hZ hX hh0_meas hh0_nonneg hh0_int).mech ω = (Z ω, X ω) := by rfl

@[simp, grind =] theorem frailtyMechanism_hazard (z : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (frailtyMechanism Z X h0 β hZ hX hh0_meas hh0_nonneg hh0_int).hazard (z, x) t =
      max z 0 * h0 t * Real.exp (inner ℝ β x) := by rfl

/-- Individual survival trajectory `S_{(z, x)}(t) = exp(-(z * exp⟨β, x⟩ * ∫ u in 0..t, h₀(u)))`. -/
theorem frailty_individualSurvival_eq {z : ℝ} (hz : 0 ≤ z)
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) :
    (frailtyMechanism Z X h0 β hZ hX hh0_meas hh0_nonneg hh0_int).individualSurvival (z, x) t =
      Real.exp (-(z * Real.exp (inner ℝ β x) * ∫ u in (0 : ℝ)..t, h0 u)) := by
  rw [IndividualHazardMechanism.individualSurvival_of_nonneg _ _ ht,
    show (frailtyMechanism Z X h0 β hZ hX hh0_meas hh0_nonneg hh0_int).hazard (z, x) =
      fun u ↦ (z * Real.exp (inner ℝ β x)) * h0 u by
      ext u; rw [frailtyMechanism_hazard, max_eq_left hz]; ring,
    intervalIntegral.integral_const_mul]

/-- Conditional Laplace transform representation of group-level survival under frailty. -/
theorem frailty_groupSurvival_eq_laplace (hZ_nonneg : ∀ ω : Ω, 0 ≤ Z ω) {T : Ω → ℝ≥0∞}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hdet : MechanismDeterminesSurvival
      (frailtyMechanism Z X h0 β hZ hX hh0_meas hh0_nonneg hh0_int) T P)
    (hsuff : MechanismSufficiency
      (frailtyMechanism Z X h0 β hZ hX hh0_meas hh0_nonneg hh0_int) T X P)
    {x : EuclideanSpace ℝ (Fin d)} (hx : P (X ⁻¹' {x}) ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    groupSurvival P T X x t =
      ∫ ω, Real.exp (-(Z ω * Real.exp (inner ℝ β x) * ∫ u in (0 : ℝ)..t, h0 u))
        ∂(P[|X ⁻¹' {x}]) := by
  set M := frailtyMechanism Z X h0 β hZ hX hh0_meas hh0_nonneg hh0_int
  rw [groupSurvival_eq_cond_integral M P hdet hsuff hX (measurableSet_singleton x) hx ht]
  have hae : ∀ᵐ ω ∂(P[|X ⁻¹' {x}]), X ω = x := by
    rw [ae_iff, cond_apply (hX (measurableSet_singleton x)),
      show X ⁻¹' {x} ∩ {ω | ¬X ω = x} = ∅ by ext; simp, measure_empty, mul_zero]
  refine integral_congr_ae (hae.mono fun ω hXω ↦ ?_)
  dsimp [M]; rw [frailtyMechanism_mech, hXω]
  exact frailty_individualSurvival_eq Z X h0 β hZ hX hh0_meas hh0_nonneg hh0_int
    (hZ_nonneg ω) x ht

include hZ hX in
/-- Under `ProbabilityTheory.IndepFun Z X P`, the conditional law of the frailty `Z` given
`X = x` agrees with the marginal law `P.map Z`. -/
theorem frailty_cond_law_eq_map_of_indepFun (P : Measure Ω) [IsFiniteMeasure P]
    (hZX : ProbabilityTheory.IndepFun Z X P) {x : EuclideanSpace ℝ (Fin d)}
    (hx : P (X ⁻¹' {x}) ≠ 0) : (P[|X ⁻¹' {x}]).map Z = P.map Z := by
  ext s hs
  have hx_meas : MeasurableSet ({x} : Set (EuclideanSpace ℝ (Fin d))) := measurableSet_singleton x
  rw [Measure.map_apply hZ hs, Measure.map_apply hZ hs, cond_apply (hX hx_meas),
    Set.inter_comm (X ⁻¹' {x}) (Z ⁻¹' s),
    hZX.measure_inter_preimage_eq_mul s {x} hs hx_meas,
    mul_comm (P (Z ⁻¹' s)) (P (X ⁻¹' {x})), ← mul_assoc,
    ENNReal.inv_mul_cancel hx (measure_ne_top P _), one_mul]

/-- Unconditional Laplace transform representation of `S(t | x)` when `Z` and `X` are
independent (`ProbabilityTheory.IndepFun Z X P`). -/
theorem frailty_groupSurvival_eq_laplace_of_indepFun (hZ_nonneg : ∀ ω : Ω, 0 ≤ Z ω)
    {T : Ω → ℝ≥0∞} (P : Measure Ω) [IsProbabilityMeasure P]
    (hZX : ProbabilityTheory.IndepFun Z X P)
    (hdet : MechanismDeterminesSurvival
      (frailtyMechanism Z X h0 β hZ hX hh0_meas hh0_nonneg hh0_int) T P)
    (hsuff : MechanismSufficiency
      (frailtyMechanism Z X h0 β hZ hX hh0_meas hh0_nonneg hh0_int) T X P)
    {x : EuclideanSpace ℝ (Fin d)} (hx : P (X ⁻¹' {x}) ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    groupSurvival P T X x t =
      ∫ ω, Real.exp (-(Z ω * Real.exp (inner ℝ β x) * ∫ u in (0 : ℝ)..t, h0 u)) ∂P := by
  let g : ℝ → ℝ := fun z ↦ Real.exp (-(z * Real.exp (inner ℝ β x) * ∫ u in (0 : ℝ)..t, h0 u))
  have hg : AEStronglyMeasurable g ((P[|X ⁻¹' {x}]).map Z) :=
    (Real.continuous_exp.comp (((continuous_id.mul continuous_const).mul
      continuous_const).neg)).measurable.aestronglyMeasurable
  have hgP : AEStronglyMeasurable g (P.map Z) := by
    rwa [← frailty_cond_law_eq_map_of_indepFun Z X hZ hX P hZX hx]
  rw [frailty_groupSurvival_eq_laplace Z X h0 β hZ hX hh0_meas hh0_nonneg hh0_int hZ_nonneg P
      hdet hsuff hx ht,
    show (fun ω ↦ Real.exp (-(Z ω * Real.exp (inner ℝ β x) * ∫ u in (0 : ℝ)..t, h0 u))) =
      fun ω ↦ g (Z ω) from rfl,
    ← integral_map hZ.aemeasurable hg,
    frailty_cond_law_eq_map_of_indepFun Z X hZ hX P hZX hx,
    integral_map hZ.aemeasurable hgP]
end FrailtyVars

/-- Concrete two-point frailty (`Z ∈ {1, 2}`, `h₀ ≡ 1`, `β = 0`): constant individual hazards yet
strictly decreasing observable hazard `1 + 1 / (1 + exp t) < 3 / 2 = mechanismAvgHazard`. -/
theorem twoPointFrailty_observableHazard_decreasing {d : ℕ} :
    ∃ (P : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P)
      (M : IndividualHazardMechanism (ℝ × ℝ) (ℝ × EuclideanSpace ℝ (Fin d)))
      (T : ℝ × ℝ → ℝ≥0∞) (X : ℝ × ℝ → EuclideanSpace ℝ (Fin d)),
      MechanismDeterminesSurvival M T P ∧ MechanismSufficiency M T X P ∧ Measurable X ∧
      P (X ⁻¹' {0}) ≠ 0 ∧ (∀ ω (t₁ t₂ : ℝ), M.hazard (M.mech ω) t₁ = M.hazard (M.mech ω) t₂) ∧
      (∀ ⦃t : ℝ⦄, 0 < t → observableHazard P T X 0 t = 1 + 1 / (1 + Real.exp t)) ∧
      StrictAntiOn (observableHazard P T X 0) (Set.Ioi 0) ∧
      (∀ ⦃t : ℝ⦄, 0 < t → observableHazard P T X 0 t < mechanismAvgHazard M P X 0 t) := by
  let P₀ : Measure ℝ := ENNReal.ofReal (1 / 2) • Measure.dirac 1 +
    ENNReal.ofReal (1 / 2) • Measure.dirac 2
  have hP₀ : IsProbabilityMeasure P₀ := ⟨by simp [P₀, ENNReal.inv_two_add_inv_two]⟩
  have hQ := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  let Z₀ : ℝ → ℝ := fun z ↦ if z = 2 then 2 else 1
  have hZ₀ : Measurable Z₀ :=
    Measurable.ite (measurableSet_singleton 2) measurable_const measurable_const
  let X₀ : ℝ → EuclideanSpace ℝ (Fin d) := fun _ ↦ 0
  let M₀ := frailtyMechanism Z₀ X₀ (fun _ ↦ 1) (0 : EuclideanSpace ℝ (Fin d)) hZ₀
    measurable_const measurable_const (fun _ _ ↦ zero_le_one) (fun _ _ ↦ intervalIntegrable_const)
  let P := P₀.prod (ProbabilityTheory.expMeasure 1); let M := M₀.prodFst
  let T := canonicalEventTime M₀; let X : ℝ × ℝ → EuclideanSpace ℝ (Fin d) := fun _ ↦ 0
  obtain ⟨hdet, hsuff⟩ := canonicalEventTime_realizes_mechanism M₀ (X := X₀) measurable_const P₀
  have hx_ne : P (X ⁻¹' {0}) ≠ 0 := by simp [X]
  have hlaw : condMechanismLaw M X P 0 = P₀.map (fun z ↦ (Z₀ z, (0 : EuclideanSpace ℝ (Fin d)))) :=
    condMechanismLaw_prodFst_const M₀ P₀ (ProbabilityTheory.expMeasure 1) 0
  have hS : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      groupSurvival P T X 0 t = (1 / 2 : ℝ) * Real.exp (-t) + (1 / 2 : ℝ) * Real.exp (-2 * t) :=
    fun t ht ↦ by
      have hfi (z : ℝ) (hz : 0 ≤ z) : M.individualSurvival (z, 0) t = Real.exp (-(z * t)) := by
        rw [show M = M₀.prodFst from rfl, IndividualHazardMechanism.prodFst_individualSurvival]
        simpa [mul_comm t] using frailty_individualSurvival_eq Z₀ X₀ (fun _ ↦ 1) 0 hZ₀
          measurable_const measurable_const (fun _ _ ↦ zero_le_one)
          (fun _ _ ↦ intervalIntegrable_const) hz 0 ht
      rw [groupSurvival_eq_integral_condMechanismLaw M P hdet hsuff measurable_const
          (measurableSet_singleton 0) hx_ne ht, hlaw,
        integral_map (hZ₀.prodMk measurable_const).aemeasurable
          (M.measurable_individualSurvival t).aestronglyMeasurable,
        show P₀ = _ from rfl, integral_two_ofReal 1 2 (by norm_num) (by norm_num)
          (fun z ↦ M.individualSurvival (Z₀ z, 0) t)
          ((M.measurable_individualSurvival t).comp (hZ₀.prodMk measurable_const))]
      dsimp only [Z₀]; rw [ite_eq_right (by norm_num : (1 : ℝ) ≠ 2), ite_eq_left rfl,
        hfi 1 zero_le_one, hfi 2 (by norm_num)]; simp [mul_comm]
  have hobs : ∀ ⦃t : ℝ⦄, 0 < t → observableHazard P T X 0 t = 1 + 1 / (1 + Real.exp t) :=
    fun t ht ↦ by
      let S : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * Real.exp (-u) + (1 / 2 : ℝ) * Real.exp (-2 * u)
      have hd : HasDerivAt S (-((1 / 2 : ℝ) * Real.exp (-t) + Real.exp (-2 * t))) t :=
        ((((hasDerivAt_neg t).exp).const_mul (1 / 2 : ℝ)).add
          (((hasDerivAt_id t).const_mul (-2 : ℝ)).exp.const_mul (1 / 2 : ℝ))).congr_deriv
          (by simp; ring)
      rw [observableHazard_eq_of_eventuallyEq P T X 0 ht (by positivity) hd hS]
      dsimp [S]; rw [Real.exp_neg, show Real.exp (-2 * t) = (Real.exp t)⁻¹ * (Real.exp t)⁻¹ by
        rw [← Real.exp_neg, ← Real.exp_add]; ring_nf]
      field_simp [(Real.exp_pos t).ne', (by positivity : 0 < 1 + Real.exp t).ne']; ring
  have havg {t : ℝ} (_ : 0 < t) : mechanismAvgHazard M P X 0 t = 3 / 2 := by
    rw [mechanismAvgHazard_def, hlaw, integral_map (hZ₀.prodMk measurable_const).aemeasurable
        (M.measurable_hazard_apply t).aestronglyMeasurable,
      show P₀ = _ from rfl, integral_two_ofReal 1 2 (by norm_num) (by norm_num)
        (fun z ↦ M.hazard (Z₀ z, 0) t)
        ((M.measurable_hazard_apply t).comp (hZ₀.prodMk measurable_const))]
    simp [M, M₀, Z₀]; norm_num
  refine ⟨P, inferInstance, M, T, X, hdet, hsuff, measurable_const, hx_ne,
    fun ω t₁ t₂ ↦ by simp [M, M₀], hobs, fun t₁ ht₁ t₂ ht₂ hlt ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hobs ht₁, hobs ht₂]
    linarith [one_div_lt_one_div_of_lt (by positivity : 0 < 1 + Real.exp t₁)
      (by linarith [Real.exp_lt_exp.mpr hlt] : 1 + Real.exp t₁ < 1 + Real.exp t₂)]
  · rw [hobs ht, havg ht]; linarith [one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2)
      (by linarith [Real.one_lt_exp_iff.mpr ht] : (2 : ℝ) < 1 + Real.exp t)]
end FrailtyModels

/-! ### 3. Discrete mechanism mixtures and survival clustering (`M0_arXiv_v1_afterSS.tex:728-756`)
-/

section DiscreteMixtures
/-- Finite discrete mechanism mixture `∑_{k=1}^K π_k δ_{θ_k}` used in survival clustering. -/
noncomputable def discreteMechanismMixture {ΘSpace : Type*} [MeasurableSpace ΘSpace] {K : ℕ}
    (π : Fin K → ℝ) (θ_rep : Fin K → ΘSpace) : Measure ΘSpace :=
  ∑ k : Fin K, ENNReal.ofReal (π k) • Measure.dirac (θ_rep k)

/-- Definitional expansion of `discreteMechanismMixture`. -/
theorem discreteMechanismMixture_def {ΘSpace : Type*} [MeasurableSpace ΘSpace] {K : ℕ}
    (π : Fin K → ℝ) (θ_rep : Fin K → ΘSpace) :
    discreteMechanismMixture π θ_rep =
      ∑ k : Fin K, ENNReal.ofReal (π k) • Measure.dirac (θ_rep k) := by rfl

/-- Any discrete mixture with nonnegative weights summing to `1` is a probability measure. -/
theorem isProbabilityMeasure_discreteMechanismMixture {ΘSpace : Type*} [MeasurableSpace ΘSpace]
    {K : ℕ} (π : Fin K → ℝ) (θ_rep : Fin K → ΘSpace)
    (hπ_nonneg : ∀ k : Fin K, 0 ≤ π k) (hπ_sum : ∑ k : Fin K, π k = 1) :
    IsProbabilityMeasure (discreteMechanismMixture π θ_rep) :=
  isProbabilityMeasure_ofReal_sum Finset.univ π θ_rep (fun k _ ↦ hπ_nonneg k) hπ_sum

/-- Aggregation operator evaluated on a nonnegative discrete mechanism mixture. -/
theorem observationOperator_discreteMechanismMixture {Ω ΘSpace : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ΘSpace] (M : IndividualHazardMechanism Ω ΘSpace) {K : ℕ}
    (π : Fin K → ℝ) (θ_rep : Fin K → ΘSpace) (hπ_nonneg : ∀ k : Fin K, 0 ≤ π k) (t : ℝ) :
    observationOperator M (discreteMechanismMixture π θ_rep) t =
      ∑ k : Fin K, π k * M.individualSurvival (θ_rep k) t := by
  rw [observationOperator_def, discreteMechanismMixture_def]
  exact integral_ofReal_sum Finset.univ π θ_rep (fun k _ ↦ hπ_nonneg k) _
    (M.measurable_individualSurvival t)

/-- Group survival curve induced by a finite discrete conditional mechanism mixture
`condMechanismLaw M X P x = ∑_k π_k(x) δ_{θ_k}`. -/
theorem groupSurvival_discreteMechanismMixture {Ω ΘSpace XSpace : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ΘSpace] [MeasurableSpace XSpace] {K : ℕ}
    (M : IndividualHazardMechanism Ω ΘSpace) (P : Measure Ω)
    [IsProbabilityMeasure P] {T : Ω → ℝ≥0∞} {X : Ω → XSpace}
    (hdet : MechanismDeterminesSurvival M T P) (hsuff : MechanismSufficiency M T X P)
    (hX : Measurable X) {x : XSpace} (hx_meas : MeasurableSet ({x} : Set XSpace))
    (hx : P (X ⁻¹' {x}) ≠ 0) (π : XSpace → Fin K → ℝ) (θ_rep : Fin K → ΘSpace)
    (hπ_nonneg : ∀ k : Fin K, 0 ≤ π x k)
    (hlaw : condMechanismLaw M X P x = discreteMechanismMixture (π x) θ_rep)
    {t : ℝ} (ht : 0 ≤ t) :
    groupSurvival P T X x t = ∑ k : Fin K, π x k * M.individualSurvival (θ_rep k) t := by
  rw [groupSurvival_eq_integral_condMechanismLaw M P hdet hsuff hX hx_meas hx ht, hlaw,
    ← observationOperator_def,
    observationOperator_discreteMechanismMixture M (π x) θ_rep hπ_nonneg t]

/-- Distinct non-degenerate discrete mechanism mixtures (`discreteMechanismMixture`) produce
distinct mechanism laws and survival-path distributions while inducing the exact same observable
survival curve. -/
theorem discreteMechanismMixture_nonidentifiable :
    ∃ (K₁ K₂ : ℕ) (π₁ : Fin K₁ → ℝ) (θ₁ : Fin K₁ → Set.Ioo (-1 / 2 : ℝ) (1 / 2))
      (π₂ : Fin K₂ → ℝ) (θ₂ : Fin K₂ → Set.Ioo (-1 / 2 : ℝ) (1 / 2)),
      (∀ k, 0 ≤ π₁ k) ∧ (∑ k, π₁ k = 1) ∧ (∀ k, 0 ≤ π₂ k) ∧ (∑ k, π₂ k = 1) ∧
      (∀ i j, θ₁ i ≠ θ₂ j) ∧
      let μ₁ := discreteMechanismMixture π₁ θ₁
      let μ₂ := discreteMechanismMixture π₂ θ₂
      IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
      IsNonDegenerateMeasure μ₁ ∧ IsNonDegenerateMeasure μ₂ ∧ μ₁ ≠ μ₂ ∧
      μ₁.map smoothLocalRichnessMechanism.individualSurvival ≠
        μ₂.map smoothLocalRichnessMechanism.individualSurvival ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → observationOperator smoothLocalRichnessMechanism μ₁ t =
        observationOperator smoothLocalRichnessMechanism μ₂ t ∧
        observationOperator smoothLocalRichnessMechanism μ₁ t = Real.exp (-2 * t)) := by
  let θ₁ : Fin 2 → Set.Ioo (-1 / 2 : ℝ) (1 / 2) := fun i ↦
    if i = 0 then ⟨-1 / 4, by norm_num⟩ else ⟨1 / 4, by norm_num⟩
  let θ₂ : Fin 2 → Set.Ioo (-1 / 2 : ℝ) (1 / 2) := fun i ↦
    if i = 0 then ⟨-1 / 8, by norm_num⟩ else ⟨1 / 8, by norm_num⟩
  let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let μ₁ := discreteMechanismMixture π θ₁; let μ₂ := discreteMechanismMixture π θ₂
  have hπ_nn : ∀ k : Fin 2, 0 ≤ π k := fun _ ↦ by norm_num [π]
  have hπ_sum : ∑ k : Fin 2, π k = 1 := by norm_num [π, Fin.sum_univ_two]
  have hnd (θ : Fin 2 → Set.Ioo (-1 / 2 : ℝ) (1 / 2)) (hne : θ 0 ≠ θ 1) :
      IsNonDegenerateMeasure (discreteMechanismMixture π θ) :=
    (isNonDegenerateMeasure_iff _).mpr fun z hz ↦ by
      have hpos (i : Fin 2) : 0 < (discreteMechanismMixture π θ) {θ i} := by
        rw [discreteMechanismMixture_def, Fin.sum_univ_two, add_apply, smul_apply, smul_apply,
          smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
          Measure.dirac_apply' _ (measurableSet_singleton _)]
        fin_cases i <;> [exact lt_of_lt_of_le (by simp [π]) le_self_add;
          exact lt_of_lt_of_le (by simp [π]) le_add_self]
      by_cases hz0 : z = θ 0
      · have h1 := hpos 1; rw [hz, hz0, Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.indicator_of_notMem (by simpa using hne)] at h1; exact lt_irrefl 0 h1
      · have h0 := hpos 0; rw [hz, Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.indicator_of_notMem (by simpa using hz0)] at h0; exact lt_irrefl 0 h0
  have hmap_ne : μ₁.map smoothLocalRichnessMechanism.individualSurvival ≠
      μ₂.map smoothLocalRichnessMechanism.individualSurvival := by
    intro hmap
    let E : Set (ℝ → ℝ) := {S | S 1 = smoothLocalRichnessMechanism.individualSurvival (θ₁ 1) 1}
    have hE : MeasurableSet E := measurable_pi_apply 1 (measurableSet_singleton _)
    have hpre := smoothLocalRichnessMechanism.measurable_individualSurvival_pi hE
    have hval := congrArg (fun ν : Measure (ℝ → ℝ) ↦ ν E) hmap
    rw [Measure.map_apply smoothLocalRichnessMechanism.measurable_individualSurvival_pi hE,
      Measure.map_apply smoothLocalRichnessMechanism.measurable_individualSurvival_pi hE] at hval
    have hne (i : Fin 2) : θ₂ i ∉ smoothLocalRichnessMechanism.individualSurvival ⁻¹' E := by
      intro h; simp only [Set.mem_preimage, Set.mem_ofPred_eq, E,
        smoothLocalRichnessMechanism_individualSurvival _ zero_le_one] at h
      have hv : ((θ₂ i).1 - (θ₁ 1).1) * (Real.exp (-3) - Real.exp (-2)) = 0 := by linarith
      rcases mul_eq_zero.mp hv with h0 | h0
      · fin_cases i <;> norm_num [θ₁, θ₂] at h0
      · linarith [Real.exp_lt_exp.mpr (by norm_num : (-3 : ℝ) < -2)]
    have hlhs : 0 < μ₁ (smoothLocalRichnessMechanism.individualSurvival ⁻¹' E) := by
      rw [show μ₁ = discreteMechanismMixture π θ₁ from rfl, discreteMechanismMixture_def,
        Fin.sum_univ_two, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ hpre, Measure.dirac_apply' _ hpre,
        Set.indicator_of_mem (show θ₁ 1 ∈ _ from rfl), Pi.one_apply, mul_one]
      exact lt_of_lt_of_le (by simp [π]) le_add_self
    have hrhs : μ₂ (smoothLocalRichnessMechanism.individualSurvival ⁻¹' E) = 0 := by
      rw [show μ₂ = discreteMechanismMixture π θ₂ from rfl, discreteMechanismMixture_def,
        Fin.sum_univ_two, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ hpre, Measure.dirac_apply' _ hpre,
        Set.indicator_of_notMem (hne 0), Set.indicator_of_notMem (hne 1)]; simp
    rw [hrhs] at hval; rw [hval] at hlhs; exact lt_irrefl 0 hlhs
  have hobs : ∀ ⦃t : ℝ⦄, 0 ≤ t → observationOperator smoothLocalRichnessMechanism μ₁ t =
        observationOperator smoothLocalRichnessMechanism μ₂ t ∧
      observationOperator smoothLocalRichnessMechanism μ₁ t = Real.exp (-2 * t) := fun t ht ↦ by
    have hev (θ : Fin 2 → Set.Ioo (-1 / 2 : ℝ) (1 / 2)) (hsum : (θ 0).1 + (θ 1).1 = 0) :
        observationOperator smoothLocalRichnessMechanism (discreteMechanismMixture π θ) t =
          Real.exp (-2 * t) := by
      rw [observationOperator_discreteMechanismMixture smoothLocalRichnessMechanism π θ hπ_nn t,
        Fin.sum_univ_two, smoothLocalRichnessMechanism_individualSurvival (θ 0) ht,
        smoothLocalRichnessMechanism_individualSurvival (θ 1) ht]
      linear_combination (1 / 2 : ℝ) * (Real.exp (-3 * t) - Real.exp (-2 * t)) * hsum
    have h1 := hev θ₁ (by norm_num [θ₁]); have h2 := hev θ₂ (by norm_num [θ₂])
    exact ⟨h1.trans h2.symm, h1⟩
  have hdisj : ∀ i j : Fin 2, θ₁ i ≠ θ₂ j := fun i j h ↦ by
    have hv := congrArg Subtype.val h; fin_cases i <;> fin_cases j <;> norm_num [θ₁, θ₂] at hv
  exact ⟨2, 2, π, θ₁, π, θ₂, hπ_nn, hπ_sum, hπ_nn, hπ_sum, hdisj,
    isProbabilityMeasure_discreteMechanismMixture π θ₁ hπ_nn hπ_sum,
    isProbabilityMeasure_discreteMechanismMixture π θ₂ hπ_nn hπ_sum,
    hnd θ₁ (fun h ↦ by have hv := congrArg Subtype.val h; norm_num [θ₁] at hv),
    hnd θ₂ (fun h ↦ by have hv := congrArg Subtype.val h; norm_num [θ₂] at hv),
    fun h ↦ hmap_ne (congrArg (Measure.map smoothLocalRichnessMechanism.individualSurvival) h),
    hmap_ne, hobs⟩
end DiscreteMixtures

end Papers.arxiv_2603_24276
