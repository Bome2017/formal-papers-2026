module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Bekerman, Anurag Mehta, Rebecca E.
   Hasson, Leah E. Robinson, Dylan S. Small, Colin B. Fogarty, "Powerful Multivariate
   Sensitivity Analysis via Sample Splitting in an Observational Study of the Effects of Poverty
   on Cardiovascular Disease Risk Factors", arXiv:2606.04416 (v1),
   https://arxiv.org/abs/2606.04416. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2606_04416.SimplexUniform
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sample Splitting Finite-Sample Validity and Closed-Testing FWER Control

Formalization of disjoint matched-set partition independence, finite-sample Type I error control
under sample splitting (Proposition 1, ), standard Gaussian quantile calibration
of the split-sample standardized deviate test, and strong family-wise error rate (FWER) and
simultaneous false-discovery bound coverage via closed testing from Sections 3.1, 4.1, and
Appendix A.3 of Bekerman, Mehta, Hasson, Robinson, Small, and Fogarty (`arXiv:2606.04416v1`),
proved under standard Lean axioms.

## Main declarations

- **Disjoint matched-set partition independence and sample-splitting validity (Proposition 1)**
  (`indepFun_restrict_of_disjoint`, `sampleSplitting_level_alpha`,
  `sampleSplitting_partition_level_alpha`, `sampleSplitting_adaptive_pValue_valid`,
  `sampleSplitting_adaptive_pValue_valid_le`): independence of planning and analysis subsamples
  across disjoint matched-set strata, unconditional level-$\alpha$ validity via product-measure
  Fubini disintegration, and validity under data-adaptive planned significance thresholds.
- **Split-sample standardized deviate test and Gaussian quantile calibration**
  (`directionalDeviate`, `splitSensitivityStat`, `isOpen_lt_splitSensitivityStat`,
  `splitSensitivityTest_level_alpha`, `splitSensitivityTest_gaussianQuantile_level_alpha`):
  measurability and level-$\alpha$ validity of the worst-case standardized deviate test over a
  compact sensitivity region calibrated at the standard Gaussian quantile $z_{1 - \alpha}$.
- **Strong FWER control and FDP bounds via closed testing**
  (`sampleSplitting_closedTesting_fwer`, `closedTestingInfStat`,
  `sampleSplitting_closedTesting_infStat_fwer`, `sampleSplitting_closedTesting_fdp_coverage`):
  strong FWER control and simultaneous false-discovery bound coverage bridging to
  `Statistics.closedTestingBound_coverage`.

## Source correspondence

- `main.tex` (`arXiv:2606.04416v1`):
  - Section 4.1 (`\eqref{p1}`–`\eqref{p2}` and `Proposition \ref{validity}`, lines 327--362):
    `indepFun_restrict_of_disjoint`, `sampleSplitting_level_alpha`,
    `sampleSplitting_partition_level_alpha`, `directionalDeviate`, `splitSensitivityStat`,
    `splitSensitivityTest_level_alpha`, `splitSensitivityTest_gaussianQuantile_level_alpha`.
  - Appendix A.3, adaptive significance level (line 633):
    `sampleSplitting_adaptive_pValue_valid`, `sampleSplitting_adaptive_pValue_valid_le`.
  - Section 3.1, Section 4.1, and Appendix A.3, closed testing (lines 251--252, 357--361, 637):
    `sampleSplitting_closedTesting_fwer`, `closedTestingInfStat`,
    `sampleSplitting_closedTesting_infStat_fwer`, `sampleSplitting_closedTesting_fdp_coverage`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Statistics

def supersetFinset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) : Finset (Finset ι) :=
  Finset.univ.filter fun U : Finset ι ↦ A ⊆ U

theorem supersetFinset_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) : (supersetFinset A).Nonempty :=
  ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, Finset.Subset.rfl⟩⟩

def IsLocalTestFamily {ι : Type*} (φ : Finset ι → ℕ) : Prop :=
  ∀ U : Finset ι, φ U ≤ 1

theorem IsLocalTestFamily.inf'_supersetFinset_eq_one_iff
    {ι : Type*} [Fintype ι] [DecidableEq ι] {φ : Finset ι → ℕ}
    (hφ : IsLocalTestFamily φ) {A : Finset ι} :
    (supersetFinset A).inf' (supersetFinset_nonempty A) φ = 1 ↔
      ∀ U : Finset ι, A ⊆ U → φ U = 1 := by
  constructor
  · intro h U hAU
    have hle : 1 ≤ φ U := by
      rw [← h]
      exact Finset.inf'_le φ (Finset.mem_filter.mpr ⟨Finset.mem_univ U, hAU⟩)
    exact le_antisymm (hφ U) hle
  · intro h
    refine le_antisymm ?_ ?_
    · calc (supersetFinset A).inf' (supersetFinset_nonempty A) φ
          ≤ φ A := Finset.inf'_le φ
            (Finset.mem_filter.mpr ⟨Finset.mem_univ A, Finset.Subset.rfl⟩)
        _ = 1 := h A Finset.Subset.rfl
    · rw [Finset.le_inf'_iff]
      intro U hU
      exact (h U (Finset.mem_filter.mp hU).2).ge

def closedTestingBound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : Finset ι → ℕ) (S : Finset ι) : ℕ :=
  (S.powerset.filter fun A ↦
    (supersetFinset A).inf' (supersetFinset_nonempty A) φ = 0).sup Finset.card

theorem closedTestingBound_coverage
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (H_true : Finset ι) (α : ℝ) (φ : Ω → Finset ι → ℕ)
    (herr : P.real {ω | φ ω H_true ≠ 0} ≤ α) :
    1 - α ≤ P.real {ω | ∀ S : Finset ι,
      (S ∩ H_true).card ≤ closedTestingBound (φ ω) S} := by
  have huniv : Set.univ ⊆ {ω | φ ω H_true ≠ 0} ∪
      {ω | ∀ S : Finset ι, (S ∩ H_true).card ≤ closedTestingBound (φ ω) S} := by
    intro ω _
    by_cases h : φ ω H_true ≠ 0
    · exact Or.inl h
    · right
      intro S
      have h0 : φ ω H_true = 0 := not_not.mp h
      have hmem : S ∩ H_true ∈ S.powerset.filter fun A ↦
          (supersetFinset A).inf' (supersetFinset_nonempty A) (φ ω) = 0 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_left, ?_⟩
        exact Nat.eq_zero_of_le_zero (h0 ▸ Finset.inf'_le (φ ω)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ H_true, Finset.inter_subset_right⟩))
      exact Finset.le_sup (f := Finset.card) hmem
  have h1 : (1 : ℝ) ≤ P.real {ω | φ ω H_true ≠ 0} +
      P.real {ω | ∀ S : Finset ι, (S ∩ H_true).card ≤ closedTestingBound (φ ω) S} := by
    have hprob : P.real Set.univ = 1 := by simp [MeasureTheory.Measure.real]
    rw [← hprob]
    exact (MeasureTheory.measureReal_mono huniv).trans
      (MeasureTheory.measureReal_union_le _ _)
  linarith

end Statistics

end

namespace Papers.arxiv_2606_04416

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Finset RealInnerProductSpace

private lemma measurable_decide_of_measurableSet {α : Type*} [MeasurableSpace α]
    {p : α → Prop} [DecidablePred p] (hp : MeasurableSet {a | p a}) :
    Measurable (fun a ↦ decide (p a)) := by
  have heq : (fun a ↦ decide (p a)) = fun a ↦ if p a then true else false := by
    ext a
    by_cases h : p a <;> simp [h]
  rw [heq]
  exact Measurable.ite hp measurable_const measurable_const

/-! ### 1. Finite-Sample Level-$\alpha$ Validity of Sample Splitting -/

section SampleSplittingValidity

/-- **Disjoint matched-set partition independence**: if matched-set random elements `W i` are
mutually independent across strata (`iIndepFun W P`) and the planning and analysis index sets
`S_p, S_a : Finset ι` are disjoint, then the planning subsample `(fun ω (i : S_p) ↦ W i.1 ω)` and
the analysis subsample `(fun ω (i : S_a) ↦ W i.1 ω)` are independent. -/
theorem indepFun_restrict_of_disjoint
    {Ω ι : Type*} [MeasurableSpace Ω] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {P : Measure Ω} {W : ∀ i : ι, Ω → β i}
    (hind : iIndepFun W P) (hmeas : ∀ i, Measurable (W i))
    {S_p S_a : Finset ι} (hdisj : Disjoint S_p S_a) :
    IndepFun (fun ω (i : S_p) ↦ W i.1 ω) (fun ω (i : S_a) ↦ W i.1 ω) P :=
  hind.indepFun_finset S_p S_a hdisj hmeas

private lemma probReal_comp_pair_eq_integral
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Xp Xa : Type*} [MeasurableSpace Xp] [MeasurableSpace Xa]
    {Xp_rv : Ω → Xp} {Xa_rv : Ω → Xa}
    (hXp : Measurable Xp_rv) (hXa : Measurable Xa_rv)
    (hind : IndepFun Xp_rv Xa_rv P)
    {E : Set (Xp × Xa)} (hE : MeasurableSet E) :
    P.real {ω | (Xp_rv ω, Xa_rv ω) ∈ E} =
      ∫ x, P.real {ω | (x, Xa_rv ω) ∈ E} ∂(P.map Xp_rv) := by
  set μp : Measure Xp := P.map Xp_rv
  set μa : Measure Xa := P.map Xa_rv
  have hμp : IsProbabilityMeasure μp :=
    (Measure.isProbabilityMeasure_map_iff hXp.aemeasurable).mpr inferInstance
  have hμa : IsProbabilityMeasure μa :=
    (Measure.isProbabilityMeasure_map_iff hXa.aemeasurable).mpr inferInstance
  have hpair_eq : {ω | (Xp_rv ω, Xa_rv ω) ∈ E} = (fun ω ↦ (Xp_rv ω, Xa_rv ω)) ⁻¹' E := rfl
  rw [hpair_eq, ← map_measureReal_apply (hXp.prodMk hXa) hE,
    hind.map_prod_eq_prod_map_map hXp.aemeasurable hXa.aemeasurable, ← integral_indicator_one hE]
  have hint : Integrable (fun z : Xp × Xa ↦ E.indicator (1 : Xp × Xa → ℝ) z) (μp.prod μa) :=
    (integrable_const (1 : ℝ)).indicator hE
  rw [integral_prod (fun z ↦ E.indicator (1 : Xp × Xa → ℝ) z) hint]
  refine integral_congr_ae (ae_of_all μp fun x ↦ ?_)
  have hsec : (fun y ↦ E.indicator (1 : Xp × Xa → ℝ) (x, y)) =
      (Prod.mk x ⁻¹' E).indicator (1 : Xa → ℝ) := by
    ext y
    by_cases hy : (x, y) ∈ E <;> simp [hy]
  have hEx : MeasurableSet (Prod.mk x ⁻¹' E) := measurable_prodMk_left hE
  dsimp only
  rw [hsec, integral_indicator_one hEx, map_measureReal_apply hXa hEx]
  rfl

private lemma integrable_probReal_section
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Xp Xa : Type*} [MeasurableSpace Xp] [MeasurableSpace Xa]
    {Xp_rv : Ω → Xp} {Xa_rv : Ω → Xa}
    (hXp : Measurable Xp_rv) (hXa : Measurable Xa_rv)
    {E : Set (Xp × Xa)} (hE : MeasurableSet E) :
    Integrable (fun x ↦ P.real {ω | (x, Xa_rv ω) ∈ E}) (P.map Xp_rv) := by
  set μp : Measure Xp := P.map Xp_rv
  set μa : Measure Xa := P.map Xa_rv
  have hμp : IsProbabilityMeasure μp :=
    (Measure.isProbabilityMeasure_map_iff hXp.aemeasurable).mpr inferInstance
  have hμa : IsProbabilityMeasure μa :=
    (Measure.isProbabilityMeasure_map_iff hXa.aemeasurable).mpr inferInstance
  have hint : Integrable (E.indicator (1 : Xp × Xa → ℝ)) (μp.prod μa) :=
    (integrable_const (1 : ℝ)).indicator hE
  refine hint.integral_prod_left.congr (ae_of_all μp fun x ↦ ?_)
  have hsec : (fun y ↦ E.indicator (1 : Xp × Xa → ℝ) (x, y)) =
      (Prod.mk x ⁻¹' E).indicator (1 : Xa → ℝ) := by
    ext y
    by_cases hy : (x, y) ∈ E <;> simp [hy]
  have hEx : MeasurableSet (Prod.mk x ⁻¹' E) := measurable_prodMk_left hE
  dsimp only
  rw [hsec, integral_indicator_one hEx, map_measureReal_apply hXa hEx]
  rfl

/-- **Finite-sample level-$\alpha$ validity of sample splitting**: when planning data `Xp_rv` and
analysis data `Xa_rv` are independent measurable random elements, `planRule` is a measurable
decision rule, `analReject` is a jointly measurable rejection rule, and for every fixed decision
`d : D` the conditional Type I error on the analysis sample is at most `α`, the unconditional
Type I error of the two-stage split procedure is at most `α`. -/
theorem sampleSplitting_level_alpha
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Xp Xa D : Type*} [MeasurableSpace Xp] [MeasurableSpace Xa] [MeasurableSpace D]
    {Xp_rv : Ω → Xp} {Xa_rv : Ω → Xa}
    (hXp : Measurable Xp_rv) (hXa : Measurable Xa_rv)
    (hind : IndepFun Xp_rv Xa_rv P)
    {planRule : Xp → D} (hplan : Measurable planRule)
    {analReject : D → Xa → Bool} (hanal : Measurable (Function.uncurry analReject))
    {α : ℝ} (hlevel : ∀ d : D, P.real {ω | analReject d (Xa_rv ω) = true} ≤ α) :
    P.real {ω | analReject (planRule (Xp_rv ω)) (Xa_rv ω) = true} ≤ α := by
  let E : Set (Xp × Xa) := {p | analReject (planRule p.1) p.2 = true}
  have hcomp : Measurable (fun p : Xp × Xa ↦ analReject (planRule p.1) p.2) :=
    hanal.comp ((hplan.comp measurable_fst).prodMk measurable_snd)
  have hE : MeasurableSet E := hcomp (measurableSet_singleton true)
  have hμp : IsProbabilityMeasure (P.map Xp_rv) :=
    (Measure.isProbabilityMeasure_map_iff hXp.aemeasurable).mpr inferInstance
  rw [show {ω | analReject (planRule (Xp_rv ω)) (Xa_rv ω) = true} =
      {ω | (Xp_rv ω, Xa_rv ω) ∈ E} from rfl,
    probReal_comp_pair_eq_integral P hXp hXa hind hE]
  have hintL := integrable_probReal_section P hXp hXa hE
  have hintR : Integrable (fun _ : Xp ↦ α) (P.map Xp_rv) := integrable_const α
  calc
    ∫ x, P.real {ω | (x, Xa_rv ω) ∈ E} ∂(P.map Xp_rv)
        ≤ ∫ _x : Xp, α ∂(P.map Xp_rv) :=
          integral_mono hintL hintR fun x ↦ hlevel (planRule x)
    _ = α := by simp [probReal_univ]

/-- **Partition-form finite-sample level-$\alpha$ validity**: given mutually independent
matched-set random elements `W : ∀ i : ι, Ω → β i` and disjoint planning and analysis strata
`S_p, S_a : Finset ι`, selecting a decision on `(W i)_{i ∈ S_p}` and testing on `(W i)_{i ∈ S_a}`
controls unconditional Type I error at level `α`. -/
theorem sampleSplitting_partition_level_alpha
    {Ω ι D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {W : ∀ i : ι, Ω → β i} (hind : iIndepFun W P) (hmeas : ∀ i, Measurable (W i))
    {S_p S_a : Finset ι} (hdisj : Disjoint S_p S_a)
    {planRule : (∀ i : S_p, β i.1) → D} (hplan : Measurable planRule)
    {analReject : D → (∀ i : S_a, β i.1) → Bool}
    (hanal : Measurable (Function.uncurry analReject))
    {α : ℝ}
    (hlevel : ∀ d : D, P.real {ω | analReject d (fun i : S_a ↦ W i.1 ω) = true} ≤ α) :
    P.real {ω | analReject (planRule (fun i : S_p ↦ W i.1 ω))
      (fun i : S_a ↦ W i.1 ω) = true} ≤ α :=
  sampleSplitting_level_alpha P
    (Measurable.of_eval fun i : S_p ↦ hmeas i.1)
    (Measurable.of_eval fun i : S_a ↦ hmeas i.1)
    (indepFun_restrict_of_disjoint hind hmeas hdisj)
    hplan hanal hlevel

/-- **Validity of sample splitting with a data-adaptive significance level**: when both the
analysis decision `planRule : Xp → D` and a measurable significance threshold `alphaPlan : Xp → ℝ`
taking values in `[0, 1]` are selected on the planning sample `Xp_rv`, and `pAnal : D → Xa → ℝ`
is jointly measurable and conditionally super-uniform on the independent analysis sample `Xa_rv`,
the unconditional rejection probability is bounded above by `∫ x, alphaPlan x ∂(P.map Xp_rv)`. -/
theorem sampleSplitting_adaptive_pValue_valid
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Xp Xa D : Type*} [MeasurableSpace Xp] [MeasurableSpace Xa] [MeasurableSpace D]
    {Xp_rv : Ω → Xp} {Xa_rv : Ω → Xa}
    (hXp : Measurable Xp_rv) (hXa : Measurable Xa_rv)
    (hind : IndepFun Xp_rv Xa_rv P)
    {planRule : Xp → D} (hplan : Measurable planRule)
    {alphaPlan : Xp → ℝ} (halpha_meas : Measurable alphaPlan)
    (halpha_mem : ∀ x : Xp, alphaPlan x ∈ Set.Icc (0 : ℝ) 1)
    {pAnal : D → Xa → ℝ} (hp : Measurable (Function.uncurry pAnal))
    (hunif : ∀ d : D, ∀ u ∈ Set.Icc (0 : ℝ) 1, P.real {ω | pAnal d (Xa_rv ω) ≤ u} ≤ u) :
    P.real {ω | pAnal (planRule (Xp_rv ω)) (Xa_rv ω) ≤ alphaPlan (Xp_rv ω)} ≤
      ∫ x, alphaPlan x ∂(P.map Xp_rv) := by
  let E : Set (Xp × Xa) := {p | pAnal (planRule p.1) p.2 ≤ alphaPlan p.1}
  have hcomp : Measurable (fun p : Xp × Xa ↦ pAnal (planRule p.1) p.2) :=
    hp.comp ((hplan.comp measurable_fst).prodMk measurable_snd)
  have hE : MeasurableSet E := measurableSet_le hcomp (halpha_meas.comp measurable_fst)
  have hμp : IsProbabilityMeasure (P.map Xp_rv) :=
    (Measure.isProbabilityMeasure_map_iff hXp.aemeasurable).mpr inferInstance
  rw [show {ω | pAnal (planRule (Xp_rv ω)) (Xa_rv ω) ≤ alphaPlan (Xp_rv ω)} =
      {ω | (Xp_rv ω, Xa_rv ω) ∈ E} from rfl,
    probReal_comp_pair_eq_integral P hXp hXa hind hE]
  have hintL := integrable_probReal_section P hXp hXa hE
  have hintR : Integrable alphaPlan (P.map Xp_rv) := by
    refine Integrable.of_bound halpha_meas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(halpha_mem x).1], (halpha_mem x).2⟩
  exact integral_mono hintL hintR fun x ↦ hunif (planRule x) (alphaPlan x) (halpha_mem x)

/-- **Uniform level-$\alpha$ bound for adaptive sample-split $p$-values**: if the adaptive planned
threshold `alphaPlan` additionally satisfies `∀ x, alphaPlan x ≤ α`, then the unconditional
rejection probability is at most `α`. -/
theorem sampleSplitting_adaptive_pValue_valid_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Xp Xa D : Type*} [MeasurableSpace Xp] [MeasurableSpace Xa] [MeasurableSpace D]
    {Xp_rv : Ω → Xp} {Xa_rv : Ω → Xa}
    (hXp : Measurable Xp_rv) (hXa : Measurable Xa_rv)
    (hind : IndepFun Xp_rv Xa_rv P)
    {planRule : Xp → D} (hplan : Measurable planRule)
    {alphaPlan : Xp → ℝ} (halpha_meas : Measurable alphaPlan)
    (halpha_mem : ∀ x : Xp, alphaPlan x ∈ Set.Icc (0 : ℝ) 1)
    {α : ℝ} (halpha_le : ∀ x : Xp, alphaPlan x ≤ α)
    {pAnal : D → Xa → ℝ} (hp : Measurable (Function.uncurry pAnal))
    (hunif : ∀ d : D, ∀ u ∈ Set.Icc (0 : ℝ) 1, P.real {ω | pAnal d (Xa_rv ω) ≤ u} ≤ u) :
    P.real {ω | pAnal (planRule (Xp_rv ω)) (Xa_rv ω) ≤ alphaPlan (Xp_rv ω)} ≤ α := by
  have hμp : IsProbabilityMeasure (P.map Xp_rv) :=
    (Measure.isProbabilityMeasure_map_iff hXp.aemeasurable).mpr inferInstance
  have hint_alpha : Integrable alphaPlan (P.map Xp_rv) := by
    refine Integrable.of_bound halpha_meas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(halpha_mem x).1], (halpha_mem x).2⟩
  calc
    P.real {ω | pAnal (planRule (Xp_rv ω)) (Xa_rv ω) ≤ alphaPlan (Xp_rv ω)}
        ≤ ∫ x, alphaPlan x ∂(P.map Xp_rv) :=
          sampleSplitting_adaptive_pValue_valid P hXp hXa hind hplan halpha_meas halpha_mem hp hunif
    _ ≤ ∫ _x : Xp, α ∂(P.map Xp_rv) :=
          integral_mono hint_alpha (integrable_const α) halpha_le
    _ = α := by simp [probReal_univ]

/-! #### Specialization to the Split-Sample Standardized Deviate Test -/

/-- Every element of `probSimplex K` is nonzero. -/
theorem ne_zero_of_mem_probSimplex {K : ℕ} {w : EuclideanSpace ℝ (Fin K)}
    (hw : w ∈ probSimplex K) : w ≠ 0 := by
  intro h0
  have hsum := (mem_probSimplex_iff.mp hw).2
  simp [h0] at hsum

/-- Positive-part standardized directional deviate
$\max\{0, \langle w, t - \mu \rangle / \sqrt{\langle w, S w \rangle}\}$ for weight vector `w`,
observed statistic vector `t`, mean vector `μ`, and covariance matrix `S`. -/
noncomputable def directionalDeviate {K : ℕ} (w t μ : EuclideanSpace ℝ (Fin K))
    (S : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  max 0 (⟪w, t - μ⟫ / Real.sqrt ⟪w, S.toEuclideanLin w⟫)

/-- Definitional equality for `directionalDeviate`. -/
theorem directionalDeviate_def {K : ℕ} (w t μ : EuclideanSpace ℝ (Fin K))
    (S : Matrix (Fin K) (Fin K) ℝ) :
    directionalDeviate w t μ S = max 0 (⟪w, t - μ⟫ / Real.sqrt ⟪w, S.toEuclideanLin w⟫) :=
  rfl

/-- `directionalDeviate` is always nonnegative. -/
theorem directionalDeviate_nonneg {K : ℕ} (w t μ : EuclideanSpace ℝ (Fin K))
    (S : Matrix (Fin K) (Fin K) ℝ) : 0 ≤ directionalDeviate w t μ S :=
  le_max_left 0 _

/-- At weight vector `w = 0`, `directionalDeviate` vanishes. -/
@[simp, grind =]
theorem directionalDeviate_zero_left {K : ℕ} (t μ : EuclideanSpace ℝ (Fin K))
    (S : Matrix (Fin K) (Fin K) ℝ) : directionalDeviate 0 t μ S = 0 := by
  simp [directionalDeviate]

/-- Worst-case split-sample standardized deviate over the sensitivity region `P_Gamma`:
$\inf_{\varrho \in P_\Gamma} \max\{0, \langle w, t - \mu(\varrho) \rangle /
\sqrt{\langle w, S(\varrho) w \rangle}\}$. -/
noncomputable def splitSensitivityStat {K : ℕ} {R : Type*}
    (w t : EuclideanSpace ℝ (Fin K)) (P_Gamma : Set R)
    (μAnal : R → EuclideanSpace ℝ (Fin K)) (SAnal : R → Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  sInf ((fun ϱ ↦ directionalDeviate w t (μAnal ϱ) (SAnal ϱ)) '' P_Gamma)

/-- Definitional equality for `splitSensitivityStat`. -/
theorem splitSensitivityStat_def {K : ℕ} {R : Type*}
    (w t : EuclideanSpace ℝ (Fin K)) (P_Gamma : Set R)
    (μAnal : R → EuclideanSpace ℝ (Fin K)) (SAnal : R → Matrix (Fin K) (Fin K) ℝ) :
    splitSensitivityStat w t P_Gamma μAnal SAnal =
      sInf ((fun ϱ ↦ directionalDeviate w t (μAnal ϱ) (SAnal ϱ)) '' P_Gamma) :=
  rfl

/-- When `P_Gamma` is nonempty, `splitSensitivityStat` is nonnegative. -/
theorem splitSensitivityStat_nonneg {K : ℕ} {R : Type*}
    (w t : EuclideanSpace ℝ (Fin K)) {P_Gamma : Set R} (hP : P_Gamma.Nonempty)
    (μAnal : R → EuclideanSpace ℝ (Fin K)) (SAnal : R → Matrix (Fin K) (Fin K) ℝ) :
    0 ≤ splitSensitivityStat w t P_Gamma μAnal SAnal := by
  refine le_csInf (hP.image _) ?_
  rintro _ ⟨ϱ, _, rfl⟩
  exact directionalDeviate_nonneg w t (μAnal ϱ) (SAnal ϱ)

/-- Every feasible parameter `ϱ ∈ P_Gamma` upper-bounds `splitSensitivityStat`. -/
theorem splitSensitivityStat_le_of_mem {K : ℕ} {R : Type*}
    (w t : EuclideanSpace ℝ (Fin K)) (P_Gamma : Set R)
    (μAnal : R → EuclideanSpace ℝ (Fin K)) (SAnal : R → Matrix (Fin K) (Fin K) ℝ)
    {ϱ : R} (hϱ : ϱ ∈ P_Gamma) :
    splitSensitivityStat w t P_Gamma μAnal SAnal ≤
      directionalDeviate w t (μAnal ϱ) (SAnal ϱ) := by
  refine csInf_le ⟨0, ?_⟩ ⟨ϱ, hϱ, rfl⟩
  rintro _ ⟨ϱ', _, rfl⟩
  exact directionalDeviate_nonneg w t (μAnal ϱ') (SAnal ϱ')

/-- Squaring `splitSensitivityStat` recovers the infimum of squared standardized deviates over
nonempty `P_Gamma`. -/
theorem sq_splitSensitivityStat_eq {K : ℕ} {R : Type*}
    (w t : EuclideanSpace ℝ (Fin K)) {P_Gamma : Set R} (hP : P_Gamma.Nonempty)
    (μAnal : R → EuclideanSpace ℝ (Fin K)) (SAnal : R → Matrix (Fin K) (Fin K) ℝ) :
    (splitSensitivityStat w t P_Gamma μAnal SAnal) ^ 2 =
      sInf ((fun ϱ ↦ (directionalDeviate w t (μAnal ϱ) (SAnal ϱ)) ^ 2) '' P_Gamma) := by
  have hstat_nonneg := splitSensitivityStat_nonneg w t hP μAnal SAnal
  have hsq_nonneg : BddBelow ((fun ϱ ↦ (directionalDeviate w t (μAnal ϱ) (SAnal ϱ)) ^ 2) ''
      P_Gamma) :=
    ⟨0, by rintro _ ⟨ϱ, _, rfl⟩; exact sq_nonneg _⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf (hP.image _) ?_
    rintro _ ⟨ϱ, hϱ, rfl⟩
    exact pow_le_pow_left₀ hstat_nonneg
      (splitSensitivityStat_le_of_mem w t P_Gamma μAnal SAnal hϱ) 2
  · set M := sInf ((fun ϱ ↦ (directionalDeviate w t (μAnal ϱ) (SAnal ϱ)) ^ 2) '' P_Gamma)
    have hM : 0 ≤ M := by
      refine le_csInf (hP.image _) ?_
      rintro _ ⟨ϱ, _, rfl⟩
      exact sq_nonneg _
    have hsqrt_le : Real.sqrt M ≤ splitSensitivityStat w t P_Gamma μAnal SAnal := by
      refine le_csInf (hP.image _) ?_
      rintro _ ⟨ϱ, hϱ, rfl⟩
      have hle : M ≤ (directionalDeviate w t (μAnal ϱ) (SAnal ϱ)) ^ 2 :=
        csInf_le hsq_nonneg ⟨ϱ, hϱ, rfl⟩
      simpa [Real.sqrt_sq (directionalDeviate_nonneg w t (μAnal ϱ) (SAnal ϱ))] using
        Real.sqrt_le_sqrt hle
    calc
      M = (Real.sqrt M) ^ 2 := (Real.sq_sqrt hM).symm
      _ ≤ (splitSensitivityStat w t P_Gamma μAnal SAnal) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg M) hsqrt_le 2

private lemma inner_toEuclideanLin_eq_sum {K : ℕ} (w : EuclideanSpace ℝ (Fin K))
    (S : Matrix (Fin K) (Fin K) ℝ) :
    ⟪w, S.toEuclideanLin w⟫ = ∑ i : Fin K, ∑ j : Fin K, w i * S i j * w j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_inner_toEuclideanLin {K : ℕ} {Y : Type*} [TopologicalSpace Y]
    {w : Y → EuclideanSpace ℝ (Fin K)} (hw : Continuous w)
    {S : Y → Matrix (Fin K) (Fin K) ℝ} (hS : Continuous S) :
    Continuous (fun y ↦ ⟪w y, (S y).toEuclideanLin (w y)⟫) := by
  simp_rw [inner_toEuclideanLin_eq_sum]
  refine continuous_finset_sum' _ _ fun i _ ↦ continuous_finset_sum' _ _ fun j _ ↦ ?_
  exact (((PiLp.continuous_apply 2 (fun _ : Fin K ↦ ℝ) i).comp hw).mul
    ((continuous_apply j).comp ((continuous_apply i).comp hS))).mul
    ((PiLp.continuous_apply 2 (fun _ : Fin K ↦ ℝ) j).comp hw)

private lemma inner_toEuclideanLin_pos_of_posDef {K : ℕ} {w : EuclideanSpace ℝ (Fin K)}
    (hw : w ≠ 0) {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef) :
    0 < ⟪w, S.toEuclideanLin w⟫ := by
  have hofLp : w.ofLp ≠ 0 := fun h ↦ hw (by simpa using congrArg (WithLp.toLp 2) h)
  have heq : ⟪w, S.toEuclideanLin w⟫ = dotProduct w.ofLp (S.mulVec w.ofLp) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, mul_comm]
  exact heq ▸ hS.dotProduct_mulVec_pos hofLp

private lemma isOpen_lt_splitSensitivityStat_nonneg {K : ℕ} {R : Type*} [TopologicalSpace R]
    {P_Gamma : Set R} (hP : IsCompact P_Gamma) (hPne : P_Gamma.Nonempty)
    {μAnal : R → EuclideanSpace ℝ (Fin K)} (hμ : Continuous μAnal)
    {SAnal : R → Matrix (Fin K) (Fin K) ℝ} (hS : Continuous SAnal)
    (hS_pd : ∀ ϱ ∈ P_Gamma, (SAnal ϱ).PosDef) {c : ℝ} (hc : 0 ≤ c) :
    IsOpen {p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) |
      c < splitSensitivityStat p.1 p.2 P_Gamma μAnal SAnal} := by
  have hquad_cont :
      Continuous (fun q : (EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K)) × R ↦
        ⟪q.1.1, (SAnal q.2).toEuclideanLin q.1.1⟫) :=
    continuous_inner_toEuclideanLin (continuous_fst.comp continuous_fst) (hS.comp continuous_snd)
  let W : Set ((EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K)) × R) :=
    {q | 0 < ⟪q.1.1, (SAnal q.2).toEuclideanLin q.1.1⟫}
  have hW_open : IsOpen W := isOpen_lt continuous_const hquad_cont
  let f : (EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K)) × R → ℝ :=
    fun q ↦ directionalDeviate q.1.1 q.1.2 (μAnal q.2) (SAnal q.2)
  have hf_cont : ContinuousOn f W := by
    refine continuousOn_const.sup ?_
    refine ContinuousOn.div ?_ ?_ fun q hq ↦ Real.sqrt_ne_zero'.mpr hq
    · exact ((continuous_fst.comp continuous_fst).inner
        ((continuous_snd.comp continuous_fst).sub (hμ.comp continuous_snd))).continuousOn
    · exact hquad_cont.sqrt.continuousOn
  have hG_open : IsOpen (W ∩ f ⁻¹' Set.Ioi c) :=
    hf_cont.isOpen_inter_preimage hW_open isOpen_Ioi
  rw [isOpen_iff_mem_nhds]
  intro p₀ hp₀
  have hw₀ : p₀.1 ≠ 0 := by
    intro h0
    obtain ⟨ϱ₀, hϱ₀⟩ := hPne
    have hle := splitSensitivityStat_le_of_mem p₀.1 p₀.2 P_Gamma μAnal SAnal hϱ₀
    rw [h0, directionalDeviate_zero_left] at hle
    have hlt : c < splitSensitivityStat 0 p₀.2 P_Gamma μAnal SAnal := h0 ▸ hp₀
    linarith
  have hsub : ({p₀} : Set (EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K))) ×ˢ P_Gamma ⊆
      W ∩ f ⁻¹' Set.Ioi c := by
    rintro ⟨p, ϱ⟩ ⟨hp_eq, hϱ⟩
    dsimp at hp_eq hϱ
    rw [Set.mem_singleton_iff] at hp_eq
    subst hp_eq
    refine ⟨inner_toEuclideanLin_pos_of_posDef hw₀ (hS_pd ϱ hϱ), ?_⟩
    exact hp₀.trans_le (splitSensitivityStat_le_of_mem p.1 p.2 P_Gamma μAnal SAnal hϱ)
  obtain ⟨u, v, hu_open, _, hp₀u, hPv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hP hG_open hsub
  refine Filter.mem_of_superset (hu_open.mem_nhds (by simpa using hp₀u)) fun p hp ↦ ?_
  have hf_p_cont : ContinuousOn (fun ϱ ↦ f (p, ϱ)) P_Gamma :=
    hf_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun ϱ hϱ ↦ (huv ⟨hp, hPv hϱ⟩).1
  obtain ⟨ϱ_min, hϱ_min, hmin⟩ := hP.exists_isMinOn hPne hf_p_cont
  have hlt_min : c < f (p, ϱ_min) := (huv ⟨hp, hPv hϱ_min⟩).2
  refine hlt_min.trans_le (le_csInf (hPne.image _) ?_)
  rintro _ ⟨ϱ, hϱ, rfl⟩
  exact hmin hϱ

/-- For a compact nonempty sensitivity set `P_Gamma` with continuous mean and positive-definite
covariance parameterizations, the upper excursion set `{p | c < splitSensitivityStat p.1 p.2 ...}`
is open in `EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K)`. -/
theorem isOpen_lt_splitSensitivityStat {K : ℕ} {R : Type*} [TopologicalSpace R]
    {P_Gamma : Set R} (hP : IsCompact P_Gamma) (hPne : P_Gamma.Nonempty)
    {μAnal : R → EuclideanSpace ℝ (Fin K)} (hμ : Continuous μAnal)
    {SAnal : R → Matrix (Fin K) (Fin K) ℝ} (hS : Continuous SAnal)
    (hS_pd : ∀ ϱ ∈ P_Gamma, (SAnal ϱ).PosDef) (c : ℝ) :
    IsOpen {p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) |
      c < splitSensitivityStat p.1 p.2 P_Gamma μAnal SAnal} := by
  rcases lt_or_ge c 0 with hc | hc
  · have huniv : {p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) |
        c < splitSensitivityStat p.1 p.2 P_Gamma μAnal SAnal} = Set.univ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact hc.trans_le (splitSensitivityStat_nonneg p.1 p.2 hPne μAnal SAnal)
    rw [huniv]
    exact isOpen_univ
  · exact isOpen_lt_splitSensitivityStat_nonneg hP hPne hμ hS hS_pd hc

/-- **Level-$\alpha$ validity of the split-sample standardized deviate test**: under independent
planning and analysis samples, if the true assignment parameter `ϱ_true` lies in `P_Gamma` and the
critical value `c` controls the single-direction standardized deviate at `ϱ_true` at level `α`,
then rejecting when `c < splitSensitivityStat (wPlan (Xp_rv ω)) (tAnal (Xa_rv ω)) ...` has Type I
error at most `α`. -/
theorem splitSensitivityTest_level_alpha
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Xp Xa R : Type*} [MeasurableSpace Xp] [MeasurableSpace Xa] [TopologicalSpace R]
    {Xp_rv : Ω → Xp} {Xa_rv : Ω → Xa}
    (hXp : Measurable Xp_rv) (hXa : Measurable Xa_rv)
    (hind : IndepFun Xp_rv Xa_rv P)
    {K : ℕ} {wPlan : Xp → EuclideanSpace ℝ (Fin K)} (hw : Measurable wPlan)
    {tAnal : Xa → EuclideanSpace ℝ (Fin K)} (ht : Measurable tAnal)
    {P_Gamma : Set R} (hP : IsCompact P_Gamma) (hPne : P_Gamma.Nonempty)
    {μAnal : R → EuclideanSpace ℝ (Fin K)} (hμ : Continuous μAnal)
    {SAnal : R → Matrix (Fin K) (Fin K) ℝ} (hS : Continuous SAnal)
    (hS_pd : ∀ ϱ ∈ P_Gamma, (SAnal ϱ).PosDef)
    {ϱ_true : R} (hϱ : ϱ_true ∈ P_Gamma)
    {c α : ℝ}
    (hcrit : ∀ w : EuclideanSpace ℝ (Fin K),
      P.real {ω | c < directionalDeviate w (tAnal (Xa_rv ω)) (μAnal ϱ_true) (SAnal ϱ_true)} ≤ α) :
    P.real {ω | c < splitSensitivityStat (wPlan (Xp_rv ω)) (tAnal (Xa_rv ω))
      P_Gamma μAnal SAnal} ≤ α := by
  classical
  let analReject : EuclideanSpace ℝ (Fin K) → Xa → Bool :=
    fun w y ↦ decide (c < splitSensitivityStat w (tAnal y) P_Gamma μAnal SAnal)
  have hopen := isOpen_lt_splitSensitivityStat hP hPne hμ hS hS_pd c
  have hmeas_set : MeasurableSet {p : EuclideanSpace ℝ (Fin K) × Xa |
      c < splitSensitivityStat p.1 (tAnal p.2) P_Gamma μAnal SAnal} :=
    (measurable_fst.prodMk (ht.comp measurable_snd)) hopen.measurableSet
  have hanal : Measurable (Function.uncurry analReject) :=
    measurable_decide_of_measurableSet hmeas_set
  have hlevel : ∀ w : EuclideanSpace ℝ (Fin K),
      P.real {ω | analReject w (Xa_rv ω) = true} ≤ α := by
    intro w
    have hsub : {ω | analReject w (Xa_rv ω) = true} ⊆
        {ω | c < directionalDeviate w (tAnal (Xa_rv ω)) (μAnal ϱ_true) (SAnal ϱ_true)} := by
      intro ω hω
      simp only [analReject, decide_eq_true_eq, Set.mem_ofPred_eq] at hω ⊢
      exact hω.trans_le
        (splitSensitivityStat_le_of_mem w (tAnal (Xa_rv ω)) P_Gamma μAnal SAnal hϱ)
    exact (measureReal_mono hsub).trans (hcrit w)
  have hsplit := sampleSplitting_level_alpha P hXp hXa hind hw hanal hlevel
  simpa [analReject] using hsplit

private lemma splitSensitivityTest_gaussian_level_alpha_of_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Xp Xa R : Type*} [MeasurableSpace Xp] [MeasurableSpace Xa] [TopologicalSpace R]
    {Xp_rv : Ω → Xp} {Xa_rv : Ω → Xa}
    (hXp : Measurable Xp_rv) (hXa : Measurable Xa_rv)
    (hind : IndepFun Xp_rv Xa_rv P)
    {K : ℕ} {wPlan : Xp → EuclideanSpace ℝ (Fin K)} (hw : Measurable wPlan)
    {tAnal : Xa → EuclideanSpace ℝ (Fin K)} (ht : Measurable tAnal)
    {P_Gamma : Set R} (hP : IsCompact P_Gamma) (hPne : P_Gamma.Nonempty)
    {μAnal : R → EuclideanSpace ℝ (Fin K)} (hμ : Continuous μAnal)
    {SAnal : R → Matrix (Fin K) (Fin K) ℝ} (hS : Continuous SAnal)
    (hS_pd : ∀ ϱ ∈ P_Gamma, (SAnal ϱ).PosDef)
    {ϱ_true : R} (hϱ : ϱ_true ∈ P_Gamma)
    {c α : ℝ} (hc : 0 ≤ c) (hquantile : 1 - cdf (gaussianReal 0 1) c ≤ α)
    (hgauss : ∀ w : EuclideanSpace ℝ (Fin K), w ≠ 0 →
      HasLaw (fun ω ↦ ⟪w, tAnal (Xa_rv ω) - μAnal ϱ_true⟫ /
        Real.sqrt ⟪w, (SAnal ϱ_true).toEuclideanLin w⟫) (gaussianReal 0 1) P) :
    P.real {ω | c < splitSensitivityStat (wPlan (Xp_rv ω)) (tAnal (Xa_rv ω))
      P_Gamma μAnal SAnal} ≤ α := by
  refine splitSensitivityTest_level_alpha P hXp hXa hind hw ht hP hPne hμ hS hS_pd hϱ
    (fun w ↦ ?_)
  by_cases hw0 : w = 0
  · subst hw0
    have hempty : {ω | c < directionalDeviate (0 : EuclideanSpace ℝ (Fin K))
        (tAnal (Xa_rv ω)) (μAnal ϱ_true) (SAnal ϱ_true)} = ∅ := by
      ext ω
      simp [hc.not_gt]
    rw [hempty, measureReal_empty]
    exact (sub_nonneg.mpr (cdf_le_one _ c)).trans hquantile
  · let Z : Ω → ℝ := fun ω ↦
      ⟪w, tAnal (Xa_rv ω) - μAnal ϱ_true⟫ / Real.sqrt ⟪w, (SAnal ϱ_true).toEuclideanLin w⟫
    have hZ : HasLaw Z (gaussianReal 0 1) P := hgauss w hw0
    have heq : {ω | c < directionalDeviate w (tAnal (Xa_rv ω)) (μAnal ϱ_true) (SAnal ϱ_true)} =
        Z ⁻¹' Set.Ioi c := by
      ext ω
      simp only [directionalDeviate_def, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi,
        lt_max_iff, hc.not_gt, false_or, Z]
    rw [heq, ← map_measureReal_apply_of_aemeasurable hZ.aemeasurable measurableSet_Ioi,
      hZ.map_eq, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero c]
    have harg : ((0 : ℝ) - c) / Real.sqrt 1 = -c := by simp
    rw [NNReal.coe_one, harg, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    exact hquantile

/-- **Standard Gaussian quantile calibration of the split-sample standardized deviate test**: for
any nominal level `α ∈ (0, 1 / 2]`, if for every nonzero direction `w` the standardized analysis
deviate at `ϱ_true ∈ P_Gamma` has law `gaussianReal 0 1`, then calibrating the critical value at
the upper standard Gaussian quantile $z_{1 - \alpha} = \Phi^{-1}(1 - \alpha)$ controls the
unconditional Type I error of the split-sample procedure at level `α`. -/
theorem splitSensitivityTest_gaussianQuantile_level_alpha
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Xp Xa R : Type*} [MeasurableSpace Xp] [MeasurableSpace Xa] [TopologicalSpace R]
    {Xp_rv : Ω → Xp} {Xa_rv : Ω → Xa}
    (hXp : Measurable Xp_rv) (hXa : Measurable Xa_rv)
    (hind : IndepFun Xp_rv Xa_rv P)
    {K : ℕ} {wPlan : Xp → EuclideanSpace ℝ (Fin K)} (hw : Measurable wPlan)
    {tAnal : Xa → EuclideanSpace ℝ (Fin K)} (ht : Measurable tAnal)
    {P_Gamma : Set R} (hP : IsCompact P_Gamma) (hPne : P_Gamma.Nonempty)
    {μAnal : R → EuclideanSpace ℝ (Fin K)} (hμ : Continuous μAnal)
    {SAnal : R → Matrix (Fin K) (Fin K) ℝ} (hS : Continuous SAnal)
    (hS_pd : ∀ ϱ ∈ P_Gamma, (SAnal ϱ).PosDef)
    {ϱ_true : R} (hϱ : ϱ_true ∈ P_Gamma)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hgauss : ∀ w : EuclideanSpace ℝ (Fin K), w ≠ 0 →
      HasLaw (fun ω ↦ ⟪w, tAnal (Xa_rv ω) - μAnal ϱ_true⟫ /
        Real.sqrt ⟪w, (SAnal ϱ_true).toEuclideanLin w⟫) (gaussianReal 0 1) P) :
    P.real {ω | (gaussianReal 0 1).quantile (1 - α) <
      splitSensitivityStat (wPlan (Xp_rv ω)) (tAnal (Xa_rv ω)) P_Gamma μAnal SAnal} ≤ α := by
  have h1lt : 1 - α < 1 := by linarith [hα.1]
  have hcdf_q : 1 - α ≤ cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (1 - α)) :=
    (gaussianReal 0 1).le_cdf_quantile h1lt
  have hq_nonneg : 0 ≤ (gaussianReal 0 1).quantile (1 - α) := by
    by_contra hneg
    have hlt := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (not_le.mp hneg)
    rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hlt
    linarith [hα.2]
  exact splitSensitivityTest_gaussian_level_alpha_of_le P hXp hXa hind hw ht hP hPne hμ hS hS_pd
    hϱ hq_nonneg (by linarith) hgauss

end SampleSplittingValidity

/-! ### 2. Strong FWER Control via Closed Testing -/

section ClosedTestingFWER

/-- **Strong FWER control of sample-split closed testing**: given a true null index subset
`H_true : Finset (Fin K)` and a family of sample-split local intersection tests
`φ : Xp → Xa → Finset (Fin K) → ℕ` (where `φ x y U = 1` indicates local rejection of `H_U`)
that is jointly measurable at `H_true` and controls local Type I error at level `α ≥ 0` when
`H_true.Nonempty`, the closed-testing adjusted procedure (rejecting `S` iff every superset `U ⊇ S`
satisfies `φ x y U = 1`) strongly controls the family-wise error rate at level `α`. -/
theorem sampleSplitting_closedTesting_fwer
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Xp Xa : Type*} [MeasurableSpace Xp] [MeasurableSpace Xa]
    {Xp_rv : Ω → Xp} {Xa_rv : Ω → Xa}
    (hXp : Measurable Xp_rv) (hXa : Measurable Xa_rv)
    (hind : IndepFun Xp_rv Xa_rv P)
    (K : ℕ) (H_true : Finset (Fin K))
    (φ : Xp → Xa → Finset (Fin K) → ℕ)
    (hφ_meas : Measurable (fun p : Xp × Xa ↦ φ p.1 p.2 H_true))
    {α : ℝ} (hα : 0 ≤ α)
    (hlevel : H_true.Nonempty → ∀ x : Xp, P.real {ω | φ x (Xa_rv ω) H_true ≠ 0} ≤ α) :
    P.real {ω | ∃ S : Finset (Fin K), S.Nonempty ∧ S ⊆ H_true ∧
      ∀ U : Finset (Fin K), S ⊆ U → φ (Xp_rv ω) (Xa_rv ω) U = 1} ≤ α := by
  classical
  by_cases hne : H_true.Nonempty
  · let analReject : Xp → Xa → Bool := fun x y ↦ decide (φ x y H_true ≠ 0)
    have hanal : Measurable (Function.uncurry analReject) :=
      measurable_decide_of_measurableSet (hφ_meas (measurableSet_singleton 0)).compl
    have hsplit := sampleSplitting_level_alpha P hXp hXa hind measurable_id hanal
      fun d ↦ by simpa [analReject] using hlevel hne d
    have hsub : {ω | ∃ S : Finset (Fin K), S.Nonempty ∧ S ⊆ H_true ∧
        ∀ U : Finset (Fin K), S ⊆ U → φ (Xp_rv ω) (Xa_rv ω) U = 1} ⊆
        {ω | analReject (Xp_rv ω) (Xa_rv ω) = true} := by
      rintro ω ⟨S, _, hSH, hU⟩
      simp only [analReject, decide_eq_true_eq, Set.mem_ofPred_eq]
      rw [hU H_true hSH]
      exact one_ne_zero
    exact (measureReal_mono hsub).trans hsplit
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    have hempty : {ω | ∃ S : Finset (Fin K), S.Nonempty ∧ S ⊆ (∅ : Finset (Fin K)) ∧
        ∀ U : Finset (Fin K), S ⊆ U → φ (Xp_rv ω) (Xa_rv ω) U = 1} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro S hSne hSempty _
      exact hSne.ne_empty (Finset.subset_empty.mp hSempty)
    rw [hempty, measureReal_empty]
    exact hα

/-- Minimum local test indicator `(Statistics.supersetFinset S).inf' ... φ` over all supersets
`U ⊇ S`. For a binary local test family (`Statistics.IsLocalTestFamily φ`), this equals `1` if
and only if `S` is rejected by closed testing. -/
def closedTestingInfStat {K : ℕ} (φ : Finset (Fin K) → ℕ) (S : Finset (Fin K)) : ℕ :=
  (Statistics.supersetFinset S).inf' (Statistics.supersetFinset_nonempty S) φ

/-- Definitional equality for `closedTestingInfStat`. -/
theorem closedTestingInfStat_def {K : ℕ} (φ : Finset (Fin K) → ℕ) (S : Finset (Fin K)) :
    closedTestingInfStat φ S =
      (Statistics.supersetFinset S).inf' (Statistics.supersetFinset_nonempty S) φ :=
  rfl

/-- Equivalence between `closedTestingInfStat φ S = 1` and universal superset rejection for a
binary local test family `φ`. -/
@[grind =]
theorem closedTestingInfStat_eq_one_iff {K : ℕ} {φ : Finset (Fin K) → ℕ}
    (hφ : Statistics.IsLocalTestFamily φ) (S : Finset (Fin K)) :
    closedTestingInfStat φ S = 1 ↔ ∀ U : Finset (Fin K), S ⊆ U → φ U = 1 :=
  hφ.inf'_supersetFinset_eq_one_iff

/-- **Strong FWER control via `closedTestingInfStat`**: when `φ x y` is a binary local test family
(`Statistics.IsLocalTestFamily`), rejecting `S` whenever `closedTestingInfStat (φ x y) S = 1`
strongly controls FWER at level `α`. -/
theorem sampleSplitting_closedTesting_infStat_fwer
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Xp Xa : Type*} [MeasurableSpace Xp] [MeasurableSpace Xa]
    {Xp_rv : Ω → Xp} {Xa_rv : Ω → Xa}
    (hXp : Measurable Xp_rv) (hXa : Measurable Xa_rv)
    (hind : IndepFun Xp_rv Xa_rv P)
    (K : ℕ) (H_true : Finset (Fin K))
    (φ : Xp → Xa → Finset (Fin K) → ℕ)
    (hlocal : ∀ x : Xp, ∀ y : Xa, Statistics.IsLocalTestFamily (φ x y))
    (hφ_meas : Measurable (fun p : Xp × Xa ↦ φ p.1 p.2 H_true))
    {α : ℝ} (hα : 0 ≤ α)
    (hlevel : H_true.Nonempty → ∀ x : Xp, P.real {ω | φ x (Xa_rv ω) H_true ≠ 0} ≤ α) :
    P.real {ω | ∃ S : Finset (Fin K), S.Nonempty ∧ S ⊆ H_true ∧
      closedTestingInfStat (φ (Xp_rv ω) (Xa_rv ω)) S = 1} ≤ α := by
  simp_rw [closedTestingInfStat_eq_one_iff (hlocal _ _)]
  exact sampleSplitting_closedTesting_fwer P hXp hXa hind K H_true φ hφ_meas hα hlevel

/-- **Simultaneous false-discovery bound coverage for sample-split closed testing**: bridging to
`Statistics.closedTestingBound_coverage`, `Statistics.closedTestingBound (φ (Xp_rv ω) (Xa_rv ω)) S`
simultaneously upper-bounds `#(S ∩ H_true)` over all subsets `S : Finset (Fin K)` with
probability at least `1 - α`. -/
theorem sampleSplitting_closedTesting_fdp_coverage
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Xp Xa : Type*} [MeasurableSpace Xp] [MeasurableSpace Xa]
    {Xp_rv : Ω → Xp} {Xa_rv : Ω → Xa}
    (hXp : Measurable Xp_rv) (hXa : Measurable Xa_rv)
    (hind : IndepFun Xp_rv Xa_rv P)
    (K : ℕ) (H_true : Finset (Fin K))
    (φ : Xp → Xa → Finset (Fin K) → ℕ)
    (hφ_meas : Measurable (fun p : Xp × Xa ↦ φ p.1 p.2 H_true))
    {α : ℝ} (hα : 0 ≤ α)
    (hlevel : H_true.Nonempty → ∀ x : Xp, P.real {ω | φ x (Xa_rv ω) H_true ≠ 0} ≤ α) :
    1 - α ≤ P.real {ω | ∀ S : Finset (Fin K),
      #(S ∩ H_true) ≤ Statistics.closedTestingBound (φ (Xp_rv ω) (Xa_rv ω)) S} := by
  classical
  by_cases hne : H_true.Nonempty
  · let analReject : Xp → Xa → Bool := fun x y ↦ decide (φ x y H_true ≠ 0)
    have hanal : Measurable (Function.uncurry analReject) :=
      measurable_decide_of_measurableSet (hφ_meas (measurableSet_singleton 0)).compl
    have herr : P.real {ω | φ (Xp_rv ω) (Xa_rv ω) H_true ≠ 0} ≤ α := by
      simpa [analReject] using
        sampleSplitting_level_alpha P hXp hXa hind measurable_id hanal
          fun d ↦ by simpa [analReject] using hlevel hne d
    exact Statistics.closedTestingBound_coverage P H_true α (fun ω ↦ φ (Xp_rv ω) (Xa_rv ω)) herr
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    have huniv : {ω | ∀ S : Finset (Fin K), #(S ∩ (∅ : Finset (Fin K))) ≤
        Statistics.closedTestingBound (φ (Xp_rv ω) (Xa_rv ω)) S} = Set.univ := by
      ext ω
      simp
    rw [huniv, probReal_univ]
    linarith

end ClosedTestingFWER

end

end Papers.arxiv_2606_04416
