module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Beck-Tiefenbach, Robin Kaiser,
   "Stochastic Sandpiles with Uniform Toppling Rule on the Line", arXiv:2603.16304,
   https://arxiv.org/abs/2603.16304. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16304.Trichotomy
public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.Probability.Kernel.ClosedClass.Basic
public import TauCeti.Probability.Kernel.ClosedClass.Invariance
public import TauCeti.Probability.MarkovChain.Recurrence
public import TauCeti.Probability.Process.MarkovChain

import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Kernel.PMF
import TauCeti.Probability.MarkovChain.ClosedClass
import TauCeti.Probability.MarkovChain.Transient.Occupation

/-!
# Stochastic Sandpile Markov Chain, Recurrent Configurations, and Translation Invariance

Constructs the stochastic sandpile Markov chain `η_{n+1} = (η_n + δ_{X_n})^\circ` on the space
of stable configurations on a finite integer interval `[[a, b]]`, characterizes its exact set of
recurrent states, derives the finite stationary balance equations, and establishes spatial
translation invariance between `C_{b - a + 1} = [[1, b - a + 1]]` and `[[a, b]]`, all under
standard Lean axioms.

## Main declarations

* `StableConfig`, `fullStable`, `vacantStable`, `recurrentSet`, `recurrentFinset`: stable sandpile
  configurations and the candidate recurrent set
  `R_{a,b} = {𝟙_{[[a,b]]}} ∪ {𝟙_{[[a,b]]} - δ_j : j ∈ [[a,b]]}`.
* `uniformSitePMF`, `uniformSiteMeasure`, `stabilizeStable`, `sandpileStepMeasure`,
  `sandpileKernel`, `sandpileChainLaw`, `transProb`: the one-step transition kernel, exact
  transition probability formulas, and canonical Markov chain path law.
* `isClosedSet_recurrentSet`, `reaches_fullStable`, `pos_sandpileKernel_full_vacant`,
  `communicates_of_mem_recurrentSet`, `isRecurrent_iff_mem_recurrentSet`: exact characterization
  of the recurrent states as `R_{a,b}`.
* `invariant_apply_singleton_eq_zero_of_notMem`, `invariant_apply_compl_recurrentSet`,
  `invariant_sum_recurrent_real`, `invariant_balance_real`, `invariant_of_balance_on_recurrent`:
  support localization and finite stationary equations on `R_{a,b}`.
* `shiftStable`, `sandpileKernel_apply_singleton_shiftStable`, `sandpileKernel_shiftStable`,
  `invariant_map_shiftStable_iff`, `invariant_map_shiftStable_symm_iff`: spatial translation
  invariance of the transition kernel and stationary measures.

## Source correspondence

* `paper.tex`:
  * Section 2 (`\label{sec:prelim}`, "Stochastic Sandpile Markov Chain"): `sandpileKernel`,
    `sandpileChainLaw`, `recurrentSet`, `isRecurrent_iff_mem_recurrentSet`.
  * Section 3: `transProb`, `shiftStable`,
    `sandpileKernel_shiftStable`, `invariant_map_shiftStable_iff`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2603_16304

/-! ### 1. Stable Configurations and Recurrent Set `R_{a,b}` -/

section StableAndRecurrent

/-- The type of stable sandpile configurations `η : [[a, b]] → ℤ` with `η v ≤ 1` everywhere. -/
abbrev StableConfig (a b : ℤ) : Type := {η : Config a b // IsStable η}

/-- The full configuration `𝟙_{[[a, b]]}` as a stable configuration. -/
def fullStable (a b : ℤ) : StableConfig a b :=
  ⟨fullConfig a b, isStable_fullConfig a b⟩

/-- Definitional expansion of `fullStable`. -/
theorem fullStable_def (a b : ℤ) :
    fullStable a b = ⟨fullConfig a b, isStable_fullConfig a b⟩ := by rfl

/-- Underlying configuration of `fullStable a b`. -/
@[simp] theorem fullStable_val (a b : ℤ) : (fullStable a b).1 = fullConfig a b := by rfl

/-- The single-vacancy configuration `𝟙_{[[a, b]]} - δ_j` as a stable configuration. -/
def vacantStable (a b : ℤ) (j : ℤ) : StableConfig a b :=
  ⟨fullConfig a b - deltaConfig a b j, isStable_fullConfig_sub_deltaConfig a b j⟩

/-- Definitional expansion of `vacantStable`. -/
theorem vacantStable_def (a b j : ℤ) :
    vacantStable a b j =
      ⟨fullConfig a b - deltaConfig a b j, isStable_fullConfig_sub_deltaConfig a b j⟩ := by rfl

/-- Underlying configuration of `vacantStable a b j`. -/
@[simp] theorem vacantStable_val (a b j : ℤ) :
    (vacantStable a b j).1 = fullConfig a b - deltaConfig a b j := by rfl

/-- The full configuration differs from every single-vacancy configuration in `StableConfig a b`. -/
theorem fullStable_ne_vacantStable {a b : ℤ} (j : IntervalSite a b) :
    fullStable a b ≠ vacantStable a b j.1 := fun h ↦
  fullConfig_ne_fullConfig_sub_delta j (congrArg Subtype.val h)

/-- Single-vacancy configurations `vacantStable a b j.1` determine the vacant site uniquely. -/
theorem vacantStable_inj {a b : ℤ} {j₁ j₂ : IntervalSite a b}
    (h : vacantStable a b j₁.1 = vacantStable a b j₂.1) : j₁ = j₂ :=
  fullConfig_sub_delta_inj (congrArg Subtype.val h)

/-- The set `R_{a,b} = {𝟙_{[[a,b]]}} ∪ {𝟙_{[[a,b]]} - δ_j : j ∈ [[a,b]]}` of recurrent
configurations on `[[a, b]]`. -/
def recurrentSet (a b : ℤ) : Set (StableConfig a b) :=
  {fullStable a b} ∪ {η | ∃ j : IntervalSite a b, η = vacantStable a b j.1}

/-- The finite set of recurrent configurations on `[[a, b]]`. -/
def recurrentFinset (a b : ℤ) : Finset (StableConfig a b) :=
  insert (fullStable a b)
    (Finset.univ.image (fun j : IntervalSite a b ↦ vacantStable a b j.1))

/-- Membership characterization for `recurrentSet`. -/
theorem mem_recurrentSet_iff {a b : ℤ} {η : StableConfig a b} :
    η ∈ recurrentSet a b ↔
      η = fullStable a b ∨ ∃ j : IntervalSite a b, η = vacantStable a b j.1 :=
  Iff.rfl

/-- Membership in `recurrentSet` expressed on underlying configurations. -/
theorem mem_recurrentSet_val_iff {a b : ℤ} {η : StableConfig a b} :
    η ∈ recurrentSet a b ↔
      η.1 = fullConfig a b ∨
        ∃ j : IntervalSite a b, η.1 = fullConfig a b - deltaConfig a b j.1 := by
  rw [mem_recurrentSet_iff]
  constructor
  · rintro (rfl | ⟨j, rfl⟩)
    · exact Or.inl (fullStable_val a b)
    · exact Or.inr ⟨j, vacantStable_val a b j.1⟩
  · rintro (h | ⟨j, h⟩)
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr ⟨j, Subtype.ext h⟩

/-- Coercion of `recurrentFinset a b` to `Set (StableConfig a b)` equals `recurrentSet a b`. -/
@[simp] theorem coe_recurrentFinset (a b : ℤ) :
    (recurrentFinset a b : Set (StableConfig a b)) = recurrentSet a b := by
  ext η
  simp only [recurrentFinset, Finset.coe_insert, Finset.coe_image, Finset.coe_univ,
    Set.image_univ, Set.mem_insert_iff, Set.mem_range, mem_recurrentSet_iff, eq_comm]

/-- `recurrentSet a b` is finite. -/
theorem finite_recurrentSet (a b : ℤ) : (recurrentSet a b).Finite := by
  rw [← coe_recurrentFinset]
  exact (recurrentFinset a b).finite_toSet

/-- `recurrentSet a b` is measurable. -/
theorem measurableSet_recurrentSet (a b : ℤ) : MeasurableSet (recurrentSet a b) :=
  (finite_recurrentSet a b).measurableSet

/-- `fullStable a b` belongs to `recurrentSet a b`. -/
@[simp] theorem fullStable_mem_recurrentSet (a b : ℤ) :
    fullStable a b ∈ recurrentSet a b :=
  Or.inl rfl

/-- Every single-vacancy configuration `vacantStable a b j.1` belongs to `recurrentSet a b`. -/
@[simp] theorem vacantStable_mem_recurrentSet {a b : ℤ} (j : IntervalSite a b) :
    vacantStable a b j.1 ∈ recurrentSet a b :=
  Or.inr ⟨j, rfl⟩

end StableAndRecurrent

/-! ### 2. Stochastic Sandpile Markov Kernel and Chain -/

section SandpileKernel

/-- The uniform probability mass function on `IntervalSite a b` for `a ≤ b`. -/
noncomputable def uniformSitePMF {a b : ℤ} (hab : a ≤ b) : PMF (IntervalSite a b) :=
  PMF.ofFintype
    (fun _ ↦ ((Fintype.card (IntervalSite a b) : ℝ≥0∞))⁻¹)
    (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (card_intervalSite_pos hab).ne')
          (ENNReal.natCast_ne_top _)])

/-- Evaluation of `uniformSitePMF hab` at any site `x ∈ [[a, b]]`. -/
@[simp] theorem uniformSitePMF_apply {a b : ℤ} (hab : a ≤ b) (x : IntervalSite a b) :
    uniformSitePMF hab x = ((Fintype.card (IntervalSite a b) : ℝ≥0∞))⁻¹ := by
  simp [uniformSitePMF]

/-- The uniform probability measure on `IntervalSite a b` for `a ≤ b`. -/
noncomputable def uniformSiteMeasure {a b : ℤ} (hab : a ≤ b) : Measure (IntervalSite a b) :=
  (uniformSitePMF hab).toMeasure

/-- Definitional expansion of `uniformSiteMeasure`. -/
theorem uniformSiteMeasure_def {a b : ℤ} (hab : a ≤ b) :
    uniformSiteMeasure hab = (uniformSitePMF hab).toMeasure := by rfl

instance instIsProbabilityMeasureUniformSiteMeasure {a b : ℤ} (hab : a ≤ b) :
    IsProbabilityMeasure (uniformSiteMeasure hab) :=
  PMF.toMeasure.isProbabilityMeasure (uniformSitePMF hab)

/-- Singleton measure under `uniformSiteMeasure hab`. -/
@[simp] theorem uniformSiteMeasure_singleton {a b : ℤ} (hab : a ≤ b) (x : IntervalSite a b) :
    uniformSiteMeasure hab {x} = ((Fintype.card (IntervalSite a b) : ℝ≥0∞))⁻¹ := by
  rw [uniformSiteMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    uniformSitePMF_apply]

/-- Stabilized configuration valued in `StableConfig a b`, defaulting to `fullStable a b` on the
null set where stabilization does not terminate. -/
noncomputable def stabilizeStable (a b : ℤ) (η₀ : Config a b) (ω : StackSpace a b) :
    StableConfig a b :=
  if h : IsStable (stabilizeConfig a b η₀ ω) then
    ⟨stabilizeConfig a b η₀ ω, h⟩
  else
    fullStable a b

/-- Definitional expansion of `stabilizeStable`. -/
theorem stabilizeStable_def (a b : ℤ) (η₀ : Config a b) (ω : StackSpace a b) :
    stabilizeStable a b η₀ ω =
      if h : IsStable (stabilizeConfig a b η₀ ω) then
        ⟨stabilizeConfig a b η₀ ω, h⟩
      else
        fullStable a b := by rfl

/-- `stabilizeStable a b η₀` is measurable on `StackSpace a b`. -/
theorem measurable_stabilizeStable (a b : ℤ) (η₀ : Config a b) :
    Measurable (stabilizeStable a b η₀) := by
  have hcomp : stabilizeStable a b η₀ =
      (fun η : Config a b ↦ if h : IsStable η then ⟨η, h⟩ else fullStable a b) ∘
        stabilizeConfig a b η₀ := by
    funext ω
    rfl
  rw [hcomp]
  exact (measurable_of_countable _).comp (measurable_stabilizeConfig a b η₀)

/-- Whenever `stabilizeConfig a b η₀ ω` is stable, `stabilizeStable` wraps it directly. -/
theorem stabilizeStable_of_isStable {a b : ℤ} {η₀ : Config a b} {ω : StackSpace a b}
    (h : IsStable (stabilizeConfig a b η₀ ω)) :
    stabilizeStable a b η₀ ω = ⟨stabilizeConfig a b η₀ ω, h⟩ := by
  simp only [stabilizeStable_def, h, ↓reduceDIte]

/-- Almost surely under `stackMeasure a b`, `(stabilizeStable a b η₀ ω).1` agrees with
`stabilizeConfig a b η₀ ω`. -/
theorem ae_stabilizeStable_val {a b : ℤ} (hab : a ≤ b) (η₀ : Config a b) :
    ∀ᵐ ω ∂(stackMeasure a b), (stabilizeStable a b η₀ ω).1 = stabilizeConfig a b η₀ ω := by
  filter_upwards [ae_isStable_stabilizeConfig a b hab η₀] with ω hω
  rw [stabilizeStable_of_isStable hω]

private theorem measurable_sandpileStepFun {a b : ℤ} (η : StableConfig a b) :
    Measurable (fun p : IntervalSite a b × StackSpace a b ↦
      stabilizeStable a b (η.1 + deltaConfig a b p.1.1) p.2) := by
  intro s hs
  have hpre :
      (fun p : IntervalSite a b × StackSpace a b ↦
          stabilizeStable a b (η.1 + deltaConfig a b p.1.1) p.2) ⁻¹' s =
        ⋃ x : IntervalSite a b,
          ({x} : Set (IntervalSite a b)) ×ˢ
            (stabilizeStable a b (η.1 + deltaConfig a b x.1) ⁻¹' s) := by
    ext ⟨x, ω⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨x, rfl, h⟩, fun ⟨_, h, hw⟩ ↦ h ▸ hw⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun x ↦
    (measurableSet_singleton x).prod (measurable_stabilizeStable a b _ hs)

/-- One-step transition distribution of the stochastic sandpile Markov chain from `η`. -/
noncomputable def sandpileStepMeasure {a b : ℤ} (hab : a ≤ b) (η : StableConfig a b) :
    Measure (StableConfig a b) :=
  ((uniformSiteMeasure hab).prod (stackMeasure a b)).map
    (fun p ↦ stabilizeStable a b (η.1 + deltaConfig a b p.1.1) p.2)

/-- Definitional expansion of `sandpileStepMeasure`. -/
theorem sandpileStepMeasure_def {a b : ℤ} (hab : a ≤ b) (η : StableConfig a b) :
    sandpileStepMeasure hab η =
      ((uniformSiteMeasure hab).prod (stackMeasure a b)).map
        (fun p ↦ stabilizeStable a b (η.1 + deltaConfig a b p.1.1) p.2) := by rfl

instance instIsProbabilityMeasureSandpileStepMeasure {a b : ℤ} (hab : a ≤ b)
    (η : StableConfig a b) : IsProbabilityMeasure (sandpileStepMeasure hab η) :=
  ⟨by
    rw [sandpileStepMeasure_def,
      Measure.map_apply (measurable_sandpileStepFun η) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- The Markov transition kernel of the stochastic sandpile Markov chain on `[[a, b]]`. -/
noncomputable def sandpileKernel {a b : ℤ} (hab : a ≤ b) :
    Kernel (StableConfig a b) (StableConfig a b) :=
  Kernel.ofFunOfCountable (sandpileStepMeasure hab)

/-- Evaluation of `sandpileKernel hab` at a stable configuration `η`. -/
@[simp] theorem sandpileKernel_apply {a b : ℤ} (hab : a ≤ b) (η : StableConfig a b) :
    sandpileKernel hab η = sandpileStepMeasure hab η := by rfl

instance instIsMarkovKernelSandpileKernel {a b : ℤ} (hab : a ≤ b) :
    IsMarkovKernel (sandpileKernel hab) :=
  ⟨fun η ↦ by rw [sandpileKernel_apply]; infer_instance⟩

/-- Exact `ℝ≥0∞`-valued one-step transition probability of `sandpileKernel hab`. -/
theorem sandpileKernel_apply_singleton {a b : ℤ} (hab : a ≤ b) (η η' : StableConfig a b) :
    sandpileKernel hab η {η'} =
      ((Fintype.card (IntervalSite a b) : ℝ≥0∞))⁻¹ *
        ∑ x : IntervalSite a b,
          stackMeasure a b {ω | stabilizeConfig a b (η.1 + deltaConfig a b x.1) ω = η'.1} := by
  rw [sandpileKernel_apply, sandpileStepMeasure_def,
    Measure.map_apply (measurable_sandpileStepFun η) (measurableSet_singleton η')]
  have hpre :
      (fun p : IntervalSite a b × StackSpace a b ↦
          stabilizeStable a b (η.1 + deltaConfig a b p.1.1) p.2) ⁻¹' {η'} =
        ⋃ x : IntervalSite a b,
          ({x} : Set (IntervalSite a b)) ×ˢ
            {ω : StackSpace a b | stabilizeStable a b (η.1 + deltaConfig a b x.1) ω = η'} := by
    ext ⟨x, ω⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_prod,
      Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨x, rfl, h⟩, fun ⟨_, h, hw⟩ ↦ h ▸ hw⟩
  have hdisj : Pairwise fun x y : IntervalSite a b ↦
      Disjoint
        (({x} : Set (IntervalSite a b)) ×ˢ
          {ω : StackSpace a b | stabilizeStable a b (η.1 + deltaConfig a b x.1) ω = η'})
        (({y} : Set (IntervalSite a b)) ×ˢ
          {ω : StackSpace a b | stabilizeStable a b (η.1 + deltaConfig a b y.1) ω = η'}) := by
    intro x y hxy
    rw [Set.disjoint_left]
    rintro ⟨z, _⟩ ⟨hx, _⟩ ⟨hy, _⟩
    exact hxy ((Set.mem_singleton_iff.mp hx).symm.trans (Set.mem_singleton_iff.mp hy))
  have hmeas : ∀ x : IntervalSite a b,
      MeasurableSet (({x} : Set (IntervalSite a b)) ×ˢ
        {ω : StackSpace a b | stabilizeStable a b (η.1 + deltaConfig a b x.1) ω = η'}) :=
    fun x ↦ (measurableSet_singleton x).prod
      (measurable_stabilizeStable a b _ (measurableSet_singleton η'))
  rw [hpre, measure_iUnion hdisj hmeas, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.prod_prod, uniformSiteMeasure_singleton]
  congr 1
  refine measure_congr ?_
  filter_upwards [ae_stabilizeStable_val hab (η.1 + deltaConfig a b x.1)] with ω hω
  exact ⟨fun h ↦ hω.symm.trans (congrArg Subtype.val h),
    fun h ↦ Subtype.ext (hω.trans h)⟩

/-- Exact real-valued one-step transition probability of `sandpileKernel hab`. -/
theorem sandpileKernel_real_apply_singleton {a b : ℤ} (hab : a ≤ b)
    (η η' : StableConfig a b) :
    (sandpileKernel hab η).real {η'} =
      (1 / (Fintype.card (IntervalSite a b) : ℝ)) *
        ∑ x : IntervalSite a b,
          (stackMeasure a b).real
            {ω | stabilizeConfig a b (η.1 + deltaConfig a b x.1) ω = η'.1} := by
  rw [Measure.real, sandpileKernel_apply_singleton, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, one_div, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  rfl

/-- Canonical path law on `ℕ → StableConfig a b` of the stochastic sandpile Markov chain
starting from `η₀`. -/
noncomputable def sandpileChainLaw {a b : ℤ} (hab : a ≤ b) (η₀ : StableConfig a b) :
    Measure (ℕ → StableConfig a b) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac η₀) (sandpileKernel hab)

/-- Definitional expansion of `sandpileChainLaw`. -/
theorem sandpileChainLaw_def {a b : ℤ} (hab : a ≤ b) (η₀ : StableConfig a b) :
    sandpileChainLaw hab η₀ =
      TauCeti.Probability.markovChainLaw (Measure.dirac η₀) (sandpileKernel hab) := by rfl

instance instIsProbabilityMeasureSandpileChainLaw {a b : ℤ} (hab : a ≤ b)
    (η₀ : StableConfig a b) : IsProbabilityMeasure (sandpileChainLaw hab η₀) := by
  rw [sandpileChainLaw_def]
  infer_instance

/-- One-step transition probability `P_n(η, η')` of the stochastic sandpile Markov chain on
`C_n = [[1, n]]`. -/
noncomputable def transProb (n : ℕ) (hn : 1 ≤ n) (η η' : StableConfig 1 (n : ℤ)) : ℝ :=
  (sandpileKernel (by omega : (1 : ℤ) ≤ n) η).real {η'}

/-- Definitional expansion of `transProb`. -/
theorem transProb_def (n : ℕ) (hn : 1 ≤ n) (η η' : StableConfig 1 (n : ℤ)) :
    transProb n hn η η' = (sandpileKernel (by omega : (1 : ℤ) ≤ n) η).real {η'} := by rfl

/-- Exact average formula for `transProb n hn η η'` over the `n` drop sites of `C_n`. -/
theorem transProb_eq_avg (n : ℕ) (hn : 1 ≤ n) (η η' : StableConfig 1 (n : ℤ)) :
    transProb n hn η η' =
      (1 / (n : ℝ)) *
        ∑ x : IntervalSite 1 (n : ℤ),
          (stackMeasure 1 (n : ℤ)).real
            {ω | stabilizeConfig 1 (n : ℤ) (η.1 + deltaConfig 1 (n : ℤ) x.1) ω = η'.1} := by
  rw [transProb_def, sandpileKernel_real_apply_singleton]
  have hcard : Fintype.card (IntervalSite 1 (n : ℤ)) = n := by
    have h := card_intervalSite_int (by omega : (1 : ℤ) ≤ n)
    omega
  rw [hcard]

end SandpileKernel

/-! ### 3. Exact Characterization of Recurrent Configurations and Stationary Equations -/

section RecurrenceAndStationarity

/-- The set `recurrentSet a b` is closed under one-step transitions of `sandpileKernel hab`. -/
theorem isClosedSet_recurrentSet {a b : ℤ} (hab : a ≤ b) :
    (sandpileKernel hab).IsClosedSet (recurrentSet a b) := by
  rw [Kernel.isClosedSet_def]
  intro η hη
  rw [sandpileKernel_apply, sandpileStepMeasure_def,
    Measure.map_apply (measurable_sandpileStepFun η) (measurableSet_recurrentSet a b).compl]
  have hempty :
      (fun p : IntervalSite a b × StackSpace a b ↦
          stabilizeStable a b (η.1 + deltaConfig a b p.1.1) p.2) ⁻¹' (recurrentSet a b)ᶜ = ∅ := by
    ext ⟨x, ω⟩
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
    by_cases hstab : IsStable (stabilizeConfig a b (η.1 + deltaConfig a b x.1) ω)
    · rw [mem_recurrentSet_val_iff, stabilizeStable_of_isStable hstab]
      exact stabilizeConfig_mem_recurrent (mem_recurrentSet_val_iff.mp hη) x ω hstab
    · simp only [stabilizeStable_def, hstab, ↓reduceDIte, fullStable_mem_recurrentSet]
  rw [hempty, measure_empty]

/-- Every stable configuration `η : StableConfig a b` can reach `fullStable a b` in finitely many
steps of `sandpileKernel hab`. -/
theorem reaches_fullStable {a b : ℤ} (hab : a ≤ b) (η : StableConfig a b) :
    (sandpileKernel hab).Reaches η (fullStable a b) := by
  suffices h : ∀ (d : ℕ) (η : StableConfig a b),
      ∑ v : IntervalSite a b, (1 - η.1 v).toNat = d →
        (sandpileKernel hab).Reaches η (fullStable a b) from
    h _ η rfl
  intro d
  induction d with
  | zero =>
    intro η hsum
    have hfull : η = fullStable a b := by
      ext v
      have hv0 : (1 - η.1 v).toNat = 0 :=
        (Finset.sum_eq_zero_iff.mp hsum) v (Finset.mem_univ v)
      have hv_le : η.1 v ≤ 1 := (isStable_def η.1).mp η.2 v
      rw [fullStable_val, fullConfig_apply]
      omega
    rw [hfull]
    exact Kernel.Reaches.refl _
  | succ d ih =>
    intro η hsum
    have hex : ∃ v : IntervalSite a b, 0 < (1 - η.1 v).toNat := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ v : IntervalSite a b, (1 - η.1 v).toNat = 0 :=
        Finset.sum_eq_zero fun v _ ↦ Nat.le_zero.mp (hnone v)
      omega
    obtain ⟨v, hv_pos⟩ := hex
    have hv_le0 : η.1 v ≤ 0 := by omega
    have hstab' : IsStable (η.1 + deltaConfig a b v.1) := by
      rw [isStable_def]
      intro w
      have hw_le : η.1 w ≤ 1 := (isStable_def η.1).mp η.2 w
      simp only [Pi.add_apply, deltaConfig_apply]
      split_ifs with hwv
      · have hweq : w = v := Subtype.ext hwv
        subst hweq
        omega
      · omega
    let η' : StableConfig a b := ⟨η.1 + deltaConfig a b v.1, hstab'⟩
    have hstep_pos : 0 < sandpileKernel hab η {η'} := by
      rw [sandpileKernel_apply_singleton]
      have hprob_v :
          stackMeasure a b {ω | stabilizeConfig a b (η.1 + deltaConfig a b v.1) ω = η'.1} = 1 := by
        have huniv :
            {ω : StackSpace a b | stabilizeConfig a b (η.1 + deltaConfig a b v.1) ω = η'.1} =
              Set.univ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          rw [stabilizeConfig_def, stabilizeState_of_isStable hstab' ω]
        rw [huniv, measure_univ]
      have hsum_ge :
          (1 : ℝ≥0∞) ≤
            ∑ x : IntervalSite a b,
              stackMeasure a b {ω | stabilizeConfig a b (η.1 + deltaConfig a b x.1) ω = η'.1} := by
        rw [← hprob_v]
        exact Finset.single_le_sum (f := fun x : IntervalSite a b ↦
          stackMeasure a b {ω | stabilizeConfig a b (η.1 + deltaConfig a b x.1) ω = η'.1})
          (fun _ _ ↦ zero_le) (Finset.mem_univ v)
      have hinv_pos : (0 : ℝ≥0∞) < ((Fintype.card (IntervalSite a b) : ℝ≥0∞))⁻¹ :=
        ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
      exact lt_of_lt_of_le (by rw [mul_one]; exact hinv_pos) (mul_le_mul_right hsum_ge _)
    have hsum' : ∑ w : IntervalSite a b, (1 - η'.1 w).toNat = d := by
      have hdiff :
          ∑ w : IntervalSite a b, (1 - η'.1 w).toNat + 1 =
            ∑ w : IntervalSite a b, (1 - η.1 w).toNat := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
          ← Finset.add_sum_erase Finset.univ (fun w ↦ (1 - η.1 w).toNat) (Finset.mem_univ v)]
        have hrest :
            ∑ w ∈ Finset.univ.erase v, (1 - η'.1 w).toNat =
              ∑ w ∈ Finset.univ.erase v, (1 - η.1 w).toNat := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          have hwv : w.1 ≠ v.1 := fun h ↦ (Finset.mem_erase.mp hw).1 (Subtype.ext h)
          simp only [η', Pi.add_apply, deltaConfig_apply, hwv, ↓reduceIte, add_zero]
        rw [hrest]
        have hv_eq : (1 - η'.1 v).toNat + 1 = (1 - η.1 v).toNat := by
          simp only [η', Pi.add_apply, deltaConfig_apply, ↓reduceIte]
          omega
        rw [add_right_comm, hv_eq]
      omega
    exact (Kernel.reaches_of_pos hstep_pos).trans (ih η' hsum')

private theorem stackMeasure_eq_infinitePi (a b : ℤ) :
    stackMeasure a b = Measure.infinitePi (fun _ : IntervalSite a b × ℕ ↦ topplingDirMeasure) :=
  rfl

private theorem exists_left_sweep {a b : ℤ} (ω : StackSpace a b) (η_base : Config a b)
    (j : IntervalSite a b) :
    ∀ (n : ℕ) (k : ℤ) (u : Odom a b),
      a - 1 ≤ k → k < j.1 → (k - (a - 1)).toNat = n →
      (∀ v : IntervalSite a b, v.1 ≤ k → η_base v = 1 ∧ u v = 0 ∧ ω (v, 0) = .left) →
      ∃ α : List (IntervalSite a b),
        IsLegalFrom a b ω (η_base + deltaConfig a b k, u) α ∧
        (runFrom a b ω (η_base + deltaConfig a b k, u) α).1 = η_base ∧
        ∀ v : IntervalSite a b, k < v.1 →
          (runFrom a b ω (η_base + deltaConfig a b k, u) α).2 v = u v := by
  intro n
  induction n with
  | zero =>
    intro k u hk1 _ hkn _
    have hnotmem : k ∉ Finset.Icc a b := by simp only [Finset.mem_Icc]; omega
    refine ⟨[], trivial, ?_, fun _ _ ↦ rfl⟩
    rw [runFrom_nil, deltaConfig_eq_zero_of_notMem hnotmem, add_zero]
  | succ n ih =>
    intro k u hk1 hkj hkn hinv
    have hj_le : j.1 ≤ b := (Finset.mem_Icc.mp j.2).2
    let v₀ : IntervalSite a b := ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    obtain ⟨hηv₀, huv₀, hωv₀⟩ := hinv v₀ le_rfl
    have hunst : IsUnstableAt (η_base + deltaConfig a b k) v₀ := by
      rw [isUnstableAt_def, Pi.add_apply, hηv₀, deltaConfig_apply]
      simp [v₀]
    let u' : Odom a b := u + Pi.single v₀ 1
    have htop :
        toppleOne a b ω (η_base + deltaConfig a b k, u) v₀ =
          (η_base + deltaConfig a b (k - 1), u') := by
      rw [toppleOne_def]
      dsimp only
      rw [huv₀, hωv₀, TopplingDir.vec_left]
      ext x
      · simp only [Pi.add_apply, Pi.sub_apply, v₀]; ring
      · rfl
    have hinv' : ∀ v : IntervalSite a b, v.1 ≤ k - 1 →
        η_base v = 1 ∧ u' v = 0 ∧ ω (v, 0) = .left := by
      intro v hv
      obtain ⟨h1, h2, h3⟩ := hinv v (by omega)
      have hne : v ≠ v₀ := fun h ↦ by have : v.1 = k := congrArg Subtype.val h; omega
      exact ⟨h1, by dsimp only [u']; rw [Pi.add_apply, Pi.single_eq_of_ne hne, h2, add_zero], h3⟩
    obtain ⟨α, hleg, hcfg, hodom⟩ := ih (k - 1) u' (by omega) (by omega) (by omega) hinv'
    refine ⟨v₀ :: α, ?_, ?_, ?_⟩
    · rw [isLegalFrom_cons, htop]; exact ⟨hunst, hleg⟩
    · rw [runFrom_cons, htop]; exact hcfg
    · intro v hv
      rw [runFrom_cons, htop, hodom v (by omega)]
      have hne : v ≠ v₀ := fun h ↦ by have : v.1 = k := congrArg Subtype.val h; omega
      dsimp only [u']
      rw [Pi.add_apply, Pi.single_eq_of_ne hne, add_zero]

private theorem exists_right_sweep {a b : ℤ} (ω : StackSpace a b) (η_base : Config a b)
    (j : IntervalSite a b) :
    ∀ (n : ℕ) (k : ℤ) (u : Odom a b),
      j.1 < k → k ≤ b + 1 → (b + 1 - k).toNat = n →
      (∀ v : IntervalSite a b, k ≤ v.1 → η_base v = 1 ∧ u v = 0 ∧ ω (v, 0) = .right) →
      ∃ α : List (IntervalSite a b),
        IsLegalFrom a b ω (η_base + deltaConfig a b k, u) α ∧
        (runFrom a b ω (η_base + deltaConfig a b k, u) α).1 = η_base := by
  intro n
  induction n with
  | zero =>
    intro k u _ hk2 hkn _
    have hnotmem : k ∉ Finset.Icc a b := by simp only [Finset.mem_Icc]; omega
    refine ⟨[], trivial, ?_⟩
    rw [runFrom_nil, deltaConfig_eq_zero_of_notMem hnotmem, add_zero]
  | succ n ih =>
    intro k u hjk hk2 hkn hinv
    have hj_ge : a ≤ j.1 := (Finset.mem_Icc.mp j.2).1
    let v₀ : IntervalSite a b := ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    obtain ⟨hηv₀, huv₀, hωv₀⟩ := hinv v₀ le_rfl
    have hunst : IsUnstableAt (η_base + deltaConfig a b k) v₀ := by
      rw [isUnstableAt_def, Pi.add_apply, hηv₀, deltaConfig_apply]
      simp [v₀]
    let u' : Odom a b := u + Pi.single v₀ 1
    have htop :
        toppleOne a b ω (η_base + deltaConfig a b k, u) v₀ =
          (η_base + deltaConfig a b (k + 1), u') := by
      rw [toppleOne_def]
      dsimp only
      rw [huv₀, hωv₀, TopplingDir.vec_right]
      ext x
      · simp only [Pi.add_apply, Pi.sub_apply, v₀]; ring
      · rfl
    have hinv' : ∀ v : IntervalSite a b, k + 1 ≤ v.1 →
        η_base v = 1 ∧ u' v = 0 ∧ ω (v, 0) = .right := by
      intro v hv
      obtain ⟨h1, h2, h3⟩ := hinv v (by omega)
      have hne : v ≠ v₀ := fun h ↦ by have : v.1 = k := congrArg Subtype.val h; omega
      exact ⟨h1, by dsimp only [u']; rw [Pi.add_apply, Pi.single_eq_of_ne hne, h2, add_zero], h3⟩
    obtain ⟨α, hleg, hcfg⟩ := ih (k + 1) u' (by omega) (by omega) (by omega) hinv'
    refine ⟨v₀ :: α, ?_, ?_⟩
    · rw [isLegalFrom_cons, htop]; exact ⟨hunst, hleg⟩
    · rw [runFrom_cons, htop]; exact hcfg

/-- From `fullStable a b`, every single-vacancy configuration `vacantStable a b j.1` has strictly
positive one-step transition probability. -/
theorem pos_sandpileKernel_full_vacant {a b : ℤ} (hab : a ≤ b) (j : IntervalSite a b) :
    0 < sandpileKernel hab (fullStable a b) {vacantStable a b j.1} := by
  let targetDir : IntervalSite a b → TopplingDir :=
    fun v ↦ if v.1 = j.1 then .both else if v.1 < j.1 then .left else .right
  let idx : Finset (IntervalSite a b × ℕ) := Finset.univ.image (fun v : IntervalSite a b ↦ (v, 0))
  let C : Set (StackSpace a b) := (idx : Set (IntervalSite a b × ℕ)).pi (fun p ↦ {targetDir p.1})
  have hC_pos : 0 < stackMeasure a b C := by
    rw [stackMeasure_eq_infinitePi, Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]
    have hprod : ∏ p ∈ idx, topplingDirMeasure {targetDir p.1} =
        (1 / 3 : ℝ≥0∞) ^ idx.card := by
      simp
    rw [hprod]
    exact ENNReal.pow_pos (by norm_num) _
  have hC_sub :
      C ⊆ {ω : StackSpace a b |
        stabilizeConfig a b (fullConfig a b + deltaConfig a b j.1) ω =
          (vacantStable a b j.1).1} := by
    intro ω hω
    have hω_at : ∀ v : IntervalSite a b, ω (v, 0) = targetDir v := fun v ↦
      Set.mem_singleton_iff.mp (hω (v, 0) (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩))
    have hω_j : ω (j, 0) = .both := by simp only [hω_at j, targetDir, ↓reduceIte]
    have hω_lt : ∀ v : IntervalSite a b, v.1 < j.1 → ω (v, 0) = .left := fun v hv ↦ by
      have hne : v.1 ≠ j.1 := ne_of_lt hv
      simp only [hω_at v, targetDir, hne, hv, ↓reduceIte]
    have hω_gt : ∀ v : IntervalSite a b, j.1 < v.1 → ω (v, 0) = .right := fun v hv ↦ by
      have hne : v.1 ≠ j.1 := ne_of_gt hv
      have hnlt : ¬ v.1 < j.1 := not_lt.mpr (le_of_lt hv)
      simp only [hω_at v, targetDir, hne, hnlt, ↓reduceIte]
    have hj_icc := Finset.mem_Icc.mp j.2
    have hunst_j : IsUnstableAt (fullConfig a b + deltaConfig a b j.1) j := by
      rw [isUnstableAt_def, Pi.add_apply, fullConfig_apply, deltaConfig_apply]
      simp
    let η_baseL : Config a b :=
      fullConfig a b - deltaConfig a b j.1 + deltaConfig a b (j.1 + 1)
    let u₁ : Odom a b := (0 : Odom a b) + Pi.single j 1
    have hstep0 :
        toppleOne a b ω (fullConfig a b + deltaConfig a b j.1, 0) j =
          (η_baseL + deltaConfig a b (j.1 - 1), u₁) := by
      rw [toppleOne_def]
      dsimp only
      change (fullConfig a b + deltaConfig a b j.1 + (ω (j, 0)).vec a b j, u₁) = _
      rw [hω_j, TopplingDir.vec_both]
      ext x
      · simp only [η_baseL, Pi.add_apply, Pi.sub_apply, two_nsmul]; ring
      · rfl
    have hinvL : ∀ v : IntervalSite a b, v.1 ≤ j.1 - 1 →
        η_baseL v = 1 ∧ u₁ v = 0 ∧ ω (v, 0) = .left := fun v hv ↦ by
      have hne1 : v.1 ≠ j.1 := by omega
      have hne2 : v.1 ≠ j.1 + 1 := by omega
      have hnev : v ≠ j := fun h ↦ hne1 (congrArg Subtype.val h)
      exact ⟨by simp [η_baseL, hne1, hne2], by simp [u₁, Pi.single_eq_of_ne hnev],
        hω_lt v (by omega)⟩
    obtain ⟨αL, hlegL, hcfgL, hodomL⟩ := exists_left_sweep ω η_baseL j
      ((j.1 - 1 - (a - 1)).toNat) (j.1 - 1) u₁ (by omega) (by omega) rfl hinvL
    set u₂ := (runFrom a b ω (η_baseL + deltaConfig a b (j.1 - 1), u₁) αL).2
    have hinvR : ∀ v : IntervalSite a b, j.1 + 1 ≤ v.1 →
        (fullConfig a b - deltaConfig a b j.1) v = 1 ∧ u₂ v = 0 ∧ ω (v, 0) = .right :=
      fun v hv ↦ by
        have hne1 : v.1 ≠ j.1 := by omega
        have hnev : v ≠ j := fun h ↦ hne1 (congrArg Subtype.val h)
        exact ⟨by simp [hne1], by rw [hodomL v (by omega)]; simp [u₁, Pi.single_eq_of_ne hnev],
          hω_gt v (by omega)⟩
    obtain ⟨αR, hlegR, hcfgR⟩ := exists_right_sweep ω (fullConfig a b - deltaConfig a b j.1) j
      ((b + 1 - (j.1 + 1)).toNat) (j.1 + 1) u₂ (by omega) (by omega) rfl hinvR
    have hstL : runFrom a b ω (η_baseL + deltaConfig a b (j.1 - 1), u₁) αL = (η_baseL, u₂) :=
      Prod.ext hcfgL rfl
    have hstab_word :
        IsStabilizingFrom a b ω (fullConfig a b + deltaConfig a b j.1, 0) (j :: (αL ++ αR)) := by
      refine ⟨?_, ?_⟩
      · rw [isLegalFrom_cons, hstep0, isLegalFrom_append, hstL]
        exact ⟨hunst_j, hlegL, hlegR⟩
      · rw [runFrom_cons, hstep0, runFrom_append, hstL, hcfgR]
        exact isStable_fullConfig_sub_deltaConfig a b j.1
    dsimp only [Set.mem_ofPred_eq]
    rw [stabilizeConfig_eq_of_isStabilizingFrom hstab_word, runFrom_cons, hstep0,
      runFrom_append, hstL, hcfgR, vacantStable_val]
  rw [sandpileKernel_apply_singleton]
  have hprob_pos :
      0 < stackMeasure a b
        {ω | stabilizeConfig a b ((fullStable a b).1 + deltaConfig a b j.1) ω =
          (vacantStable a b j.1).1} :=
    lt_of_lt_of_le hC_pos (measure_mono hC_sub)
  have hsum_pos :
      0 < ∑ x : IntervalSite a b,
        stackMeasure a b
          {ω | stabilizeConfig a b ((fullStable a b).1 + deltaConfig a b x.1) ω =
            (vacantStable a b j.1).1} :=
    lt_of_lt_of_le hprob_pos (Finset.single_le_sum (f := fun x : IntervalSite a b ↦
      stackMeasure a b
        {ω | stabilizeConfig a b ((fullStable a b).1 + deltaConfig a b x.1) ω =
          (vacantStable a b j.1).1}) (fun _ _ ↦ zero_le) (Finset.mem_univ j))
  have hinv_pos : (0 : ℝ≥0∞) < ((Fintype.card (IntervalSite a b) : ℝ≥0∞))⁻¹ :=
    ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  exact ENNReal.mul_pos hinv_pos.ne' hsum_pos.ne'

/-- Any two configurations in `recurrentSet a b` communicate under `sandpileKernel hab`. -/
theorem communicates_of_mem_recurrentSet {a b : ℤ} (hab : a ≤ b)
    {η₁ η₂ : StableConfig a b} (h₁ : η₁ ∈ recurrentSet a b) (h₂ : η₂ ∈ recurrentSet a b) :
    (sandpileKernel hab).Communicates η₁ η₂ := by
  have hfrom_full : ∀ {η : StableConfig a b}, η ∈ recurrentSet a b →
      (sandpileKernel hab).Reaches (fullStable a b) η := by
    intro η hη
    rcases mem_recurrentSet_iff.mp hη with rfl | ⟨j, rfl⟩
    · exact Kernel.Reaches.refl _
    · exact Kernel.reaches_of_pos (pos_sandpileKernel_full_vacant hab j)
  rw [Kernel.communicates_def]
  exact ⟨(reaches_fullStable hab η₁).trans (hfrom_full h₂),
    (reaches_fullStable hab η₂).trans (hfrom_full h₁)⟩

/-- **Exact Recurrent Set Characterization**: a stable configuration `η : StableConfig a b` is
recurrent for `sandpileKernel hab` if and only if `η ∈ recurrentSet a b`. -/
theorem isRecurrent_iff_mem_recurrentSet {a b : ℤ} (hab : a ≤ b) (η : StableConfig a b) :
    (sandpileKernel hab).IsRecurrent η ↔ η ∈ recurrentSet a b := by
  have hR_meas : MeasurableSet (recurrentSet a b) := measurableSet_recurrentSet a b
  have hR_closed : (sandpileKernel hab).IsClosedSet (recurrentSet a b) :=
    isClosedSet_recurrentSet hab
  constructor
  · intro hrec
    have hback : (sandpileKernel hab).Reaches (fullStable a b) η :=
      hrec.reaches_of_reaches (reaches_fullStable hab η)
    exact hR_closed.mem_of_reaches hR_meas (fullStable_mem_recurrentSet a b) hback
  · intro hη
    have : IsMarkovKernel ((sandpileKernel hab).subtype hR_meas) :=
      (Kernel.isMarkovKernel_subtype_iff_isClosedSet hR_meas).mpr hR_closed
    have : Finite (recurrentSet a b) := (finite_recurrentSet a b).to_subtype
    have : Kernel.IsIrreducible Measure.count ((sandpileKernel hab).subtype hR_meas) :=
      (Kernel.isIrreducible_subtype_iff hR_meas hR_closed).mpr
        fun _ hx _ hy ↦ communicates_of_mem_recurrentSet hab hx hy
    exact (Kernel.isRecurrent_subtype_iff (sandpileKernel hab) hR_meas ⟨η, hη⟩).mp
      (Kernel.isRecurrent_of_finite (κ := (sandpileKernel hab).subtype hR_meas) ⟨η, hη⟩)

/-- Any finite invariant measure of `sandpileKernel hab` assigns zero mass to every transient
configuration outside `recurrentSet a b`. -/
theorem invariant_apply_singleton_eq_zero_of_notMem {a b : ℤ} (hab : a ≤ b)
    {μ : Measure (StableConfig a b)} [IsFiniteMeasure μ]
    (hμ : (sandpileKernel hab).Invariant μ) {η : StableConfig a b}
    (hη : η ∉ recurrentSet a b) :
    μ {η} = 0 := by
  by_contra hne
  exact hη ((isRecurrent_iff_mem_recurrentSet hab η).mp
    (hμ.isRecurrent_of_apply_singleton_ne_zero hne))

/-- Any finite invariant measure of `sandpileKernel hab` is supported on `recurrentSet a b`. -/
theorem invariant_apply_compl_recurrentSet {a b : ℤ} (hab : a ≤ b)
    {μ : Measure (StableConfig a b)} [IsFiniteMeasure μ]
    (hμ : (sandpileKernel hab).Invariant μ) :
    μ (recurrentSet a b)ᶜ = 0 := by
  rw [← Set.biUnion_of_singleton (recurrentSet a b)ᶜ,
    measure_biUnion_null_iff (Set.to_countable _)]
  intro η hη
  exact invariant_apply_singleton_eq_zero_of_notMem hab hμ hη

private theorem sum_recurrentFinset {a b : ℤ} {M : Type*} [AddCommMonoid M]
    (f : StableConfig a b → M) :
    ∑ η ∈ recurrentFinset a b, f η =
      f (fullStable a b) + ∑ j : IntervalSite a b, f (vacantStable a b j.1) := by
  have hnotmem :
      fullStable a b ∉ Finset.univ.image (fun j : IntervalSite a b ↦ vacantStable a b j.1) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j h
    exact fullStable_ne_vacantStable j h.symm
  rw [recurrentFinset, Finset.sum_insert hnotmem,
    Finset.sum_image (fun _ _ _ _ h ↦ vacantStable_inj h)]

/-- Normalization equation for any invariant probability measure on `recurrentSet a b`. -/
theorem invariant_sum_recurrent_real {a b : ℤ} (hab : a ≤ b)
    {μ : Measure (StableConfig a b)} [IsProbabilityMeasure μ]
    (hμ : (sandpileKernel hab).Invariant μ) :
    μ.real {fullStable a b} + ∑ j : IntervalSite a b, μ.real {vacantStable a b j.1} = 1 := by
  have hcompl : μ (recurrentSet a b)ᶜ = 0 := invariant_apply_compl_recurrentSet hab hμ
  have hR_one : μ (recurrentSet a b) = 1 := by
    have hadd := measure_add_measure_compl (μ := μ) (measurableSet_recurrentSet a b)
    rw [hcompl, add_zero, measure_univ] at hadd
    exact hadd
  have hfin_sum : ∑ η ∈ recurrentFinset a b, μ {η} = 1 := by
    rw [← measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun x _ ↦ measurableSet_singleton x)]
    have hunion : (⋃ η ∈ recurrentFinset a b, ({η} : Set (StableConfig a b))) =
        recurrentSet a b := by
      rw [← coe_recurrentFinset]
      exact Set.biUnion_of_singleton (recurrentFinset a b : Set (StableConfig a b))
    rw [hunion, hR_one]
  rw [sum_recurrentFinset] at hfin_sum
  have hreal := congrArg ENNReal.toReal hfin_sum
  rw [ENNReal.toReal_add (measure_ne_top μ _)
      (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _),
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ _), ENNReal.toReal_one] at hreal
  exact hreal

/-- Finite stationary balance equation for any invariant probability measure of
`sandpileKernel hab`. -/
theorem invariant_balance_real {a b : ℤ} (hab : a ≤ b)
    {μ : Measure (StableConfig a b)} [IsProbabilityMeasure μ]
    (hμ : (sandpileKernel hab).Invariant μ) (η' : StableConfig a b) :
    μ.real {η'} =
      μ.real {fullStable a b} * (sandpileKernel hab (fullStable a b)).real {η'} +
      ∑ j : IntervalSite a b,
        μ.real {vacantStable a b j.1} *
          (sandpileKernel hab (vacantStable a b j.1)).real {η'} := by
  have hbal := (Kernel.invariant_iff_singleton.mp hμ) η'
  have htsum :
      ∑' η : StableConfig a b, μ {η} * sandpileKernel hab η {η'} =
        ∑ η ∈ recurrentFinset a b, μ {η} * sandpileKernel hab η {η'} := by
    refine tsum_eq_sum fun η hη ↦ ?_
    have hnot : η ∉ recurrentSet a b := by rwa [← coe_recurrentFinset, Finset.mem_coe]
    rw [invariant_apply_singleton_eq_zero_of_notMem hab hμ hnot, zero_mul]
  rw [htsum, sum_recurrentFinset] at hbal
  have hreal := congrArg ENNReal.toReal hbal.symm
  rw [ENNReal.toReal_add
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (ENNReal.sum_ne_top.mpr fun _ _ ↦
        ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
    ENNReal.toReal_mul,
    ENNReal.toReal_sum (fun _ _ ↦
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))] at hreal
  simpa only [Measure.real, ENNReal.toReal_mul] using hreal

/-- Converse finite stationary criterion: a probability measure supported on `recurrentSet a b`
satisfying the finite real balance equations on `recurrentSet a b` is invariant for
`sandpileKernel hab`. -/
theorem invariant_of_balance_on_recurrent {a b : ℤ} (hab : a ≤ b)
    {μ : Measure (StableConfig a b)} [IsProbabilityMeasure μ]
    (hsupp : μ (recurrentSet a b)ᶜ = 0)
    (hbal : ∀ η' ∈ recurrentSet a b,
      μ.real {η'} =
        μ.real {fullStable a b} * (sandpileKernel hab (fullStable a b)).real {η'} +
        ∑ j : IntervalSite a b,
          μ.real {vacantStable a b j.1} *
            (sandpileKernel hab (vacantStable a b j.1)).real {η'}) :
    (sandpileKernel hab).Invariant μ := by
  rw [Kernel.invariant_iff_singleton]
  have hzero_out : ∀ η : StableConfig a b, η ∉ recurrentSet a b → μ {η} = 0 := fun η hη ↦
    le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hη)).trans hsupp.le) zero_le
  intro η'
  have htsum :
      ∑' η : StableConfig a b, μ {η} * sandpileKernel hab η {η'} =
        μ {fullStable a b} * sandpileKernel hab (fullStable a b) {η'} +
        ∑ j : IntervalSite a b,
          μ {vacantStable a b j.1} * sandpileKernel hab (vacantStable a b j.1) {η'} := by
    rw [tsum_eq_sum (s := recurrentFinset a b), sum_recurrentFinset]
    intro η hη
    have hnot : η ∉ recurrentSet a b := by rwa [← coe_recurrentFinset, Finset.mem_coe]
    rw [hzero_out η hnot, zero_mul]
  rw [htsum]
  by_cases hη' : η' ∈ recurrentSet a b
  · have hlhs_fin :
        μ {fullStable a b} * sandpileKernel hab (fullStable a b) {η'} +
        ∑ j : IntervalSite a b,
          μ {vacantStable a b j.1} * sandpileKernel hab (vacantStable a b j.1) {η'} ≠ ⊤ :=
      ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _),
          ENNReal.sum_ne_top.mpr fun _ _ ↦
            ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)⟩
    rw [← ENNReal.toReal_eq_toReal_iff' hlhs_fin (measure_ne_top μ {η'})]
    rw [ENNReal.toReal_add
        (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
        (ENNReal.sum_ne_top.mpr fun _ _ ↦
          ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
      ENNReal.toReal_mul,
      ENNReal.toReal_sum (fun _ _ ↦
        ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
    simpa only [Measure.real, ENNReal.toReal_mul] using (hbal η' hη').symm
  · have hclosed := (Kernel.isClosedSet_def _ _).mp (isClosedSet_recurrentSet hab)
    have hker0 : ∀ η ∈ recurrentSet a b, sandpileKernel hab η {η'} = 0 := fun η hη ↦
      le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hη')).trans (hclosed η hη).le)
        zero_le
    rw [hzero_out η' hη', hker0 (fullStable a b) (fullStable_mem_recurrentSet a b), mul_zero,
      zero_add]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [hker0 (vacantStable a b j.1) (vacantStable_mem_recurrentSet j), mul_zero]

end RecurrenceAndStationarity

/-! ### 4. Spatial Translation Invariance between `C_{b - a + 1}` and `[[a, b]]` -/

section TranslationInvariance

/-- Translation equivalence between stable configurations on `C_{b - a + 1} = [[1, b - a + 1]]`
and stable configurations on `[[a, b]]`. -/
def shiftStable (a b : ℤ) : StableConfig 1 (b - a + 1) ≃ StableConfig a b where
  toFun η := ⟨η.1 ∘ (shiftSite a b).symm, (isStable_comp_shiftSite a b η.1).mpr η.2⟩
  invFun η := ⟨η.1 ∘ shiftSite a b, fun k ↦ η.2 (shiftSite a b k)⟩
  left_inv η := by ext k; simp [Function.comp_apply]
  right_inv η := by ext v; simp [Function.comp_apply]

/-- Underlying configuration of `shiftStable a b η`. -/
@[simp] theorem shiftStable_val (a b : ℤ) (η : StableConfig 1 (b - a + 1)) :
    (shiftStable a b η).1 = η.1 ∘ (shiftSite a b).symm := by rfl

/-- Underlying configuration of `(shiftStable a b).symm η`. -/
@[simp] theorem shiftStable_symm_val (a b : ℤ) (η : StableConfig a b) :
    ((shiftStable a b).symm η).1 = η.1 ∘ shiftSite a b := by rfl

/-- `shiftStable a b` maps `fullStable 1 (b - a + 1)` to `fullStable a b`. -/
@[simp] theorem shiftStable_fullStable (a b : ℤ) :
    shiftStable a b (fullStable 1 (b - a + 1)) = fullStable a b := by
  ext v
  simp

/-- `shiftStable a b` maps single-vacancy configurations on `C_{b - a + 1}` to single-vacancy
configurations on `[[a, b]]`. -/
@[simp] theorem shiftStable_vacantStable (a b : ℤ) (k : IntervalSite 1 (b - a + 1)) :
    shiftStable a b (vacantStable 1 (b - a + 1) k.1) =
      vacantStable a b (shiftSite a b k).1 := by
  ext v
  simp only [shiftStable_val, Function.comp_apply, vacantStable_val, Pi.sub_apply,
    fullConfig_apply, deltaConfig_apply, shiftSite_symm_apply_val, shiftSite_apply_val]
  congr 1
  split_ifs <;> omega

/-- Translation invariance of `sandpileKernel` transition probabilities in `ℝ≥0∞`. -/
theorem sandpileKernel_apply_singleton_shiftStable {a b : ℤ} (hab : a ≤ b)
    (η η' : StableConfig 1 (b - a + 1)) :
    sandpileKernel hab (shiftStable a b η) {shiftStable a b η'} =
      sandpileKernel (by omega : (1 : ℤ) ≤ b - a + 1) η {η'} := by
  rw [sandpileKernel_apply_singleton, sandpileKernel_apply_singleton]
  have hcard : Fintype.card (IntervalSite a b) = Fintype.card (IntervalSite 1 (b - a + 1)) :=
    Fintype.card_congr (shiftSite a b).symm
  rw [hcard]
  congr 1
  rw [← Equiv.sum_comp (shiftSite a b)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hadd_eq :
      (shiftStable a b η).1 + deltaConfig a b (shiftSite a b k).1 =
        (η.1 + deltaConfig 1 (b - a + 1) k.1) ∘ (shiftSite a b).symm := by
    funext v
    simp only [shiftStable_val, Function.comp_apply, Pi.add_apply, deltaConfig_apply,
      shiftSite_apply_val, shiftSite_symm_apply_val]
    congr 1
    split_ifs <;> omega
  have hset_meas : MeasurableSet
      {ω : StackSpace a b |
        stabilizeConfig a b ((shiftStable a b η).1 + deltaConfig a b (shiftSite a b k).1) ω =
          (shiftStable a b η').1} :=
    measurable_stabilizeConfig a b _ (measurableSet_singleton _)
  rw [← map_shiftStackToInterval a b,
    Measure.map_apply (measurable_shiftStackToInterval a b) hset_meas]
  refine measure_congr ?_
  filter_upwards [ae_isStable_stabilizeConfig 1 (b - a + 1) (by omega)
      (η.1 + deltaConfig 1 (b - a + 1) k.1)] with ω hstab
  have hcfg :
      stabilizeConfig a b ((shiftStable a b η).1 + deltaConfig a b (shiftSite a b k).1)
          (shiftStackToInterval a b ω) =
        (stabilizeConfig 1 (b - a + 1) (η.1 + deltaConfig 1 (b - a + 1) k.1) ω) ∘
          (shiftSite a b).symm := by
    rw [hadd_eq, stabilizeConfig_def, stabilizeState_comp_shiftSite a b ω _ hstab]
  change (stabilizeConfig a b ((shiftStable a b η).1 + deltaConfig a b (shiftSite a b k).1)
      (shiftStackToInterval a b ω) = (shiftStable a b η').1) ↔
    (stabilizeConfig 1 (b - a + 1) (η.1 + deltaConfig 1 (b - a + 1) k.1) ω = η'.1)
  rw [hcfg, shiftStable_val]
  exact ⟨fun h ↦ funext fun x ↦ by
    have hx := congrFun h (shiftSite a b x)
    simpa [Function.comp_apply] using hx, fun h ↦ by rw [h]⟩

/-- Translation invariance of real-valued `sandpileKernel` transition probabilities. -/
theorem sandpileKernel_shiftStable {a b : ℤ} (hab : a ≤ b)
    (η η' : StableConfig 1 (b - a + 1)) :
    (sandpileKernel hab (shiftStable a b η)).real {shiftStable a b η'} =
      (sandpileKernel (by omega : (1 : ℤ) ≤ b - a + 1) η).real {η'} := by
  simp only [Measure.real, sandpileKernel_apply_singleton_shiftStable]

/-- Pushing forward a measure along `shiftStable a b` preserves and reflects invariance. -/
theorem invariant_map_shiftStable_iff {a b : ℤ} (hab : a ≤ b)
    (μ : Measure (StableConfig 1 (b - a + 1))) :
    (sandpileKernel hab).Invariant (μ.map (shiftStable a b)) ↔
      (sandpileKernel (by omega : (1 : ℤ) ≤ b - a + 1)).Invariant μ := by
  have hmap_sing : ∀ η : StableConfig 1 (b - a + 1),
      (μ.map (shiftStable a b)) {shiftStable a b η} = μ {η} := fun η ↦ by
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have hpre : (shiftStable a b) ⁻¹' {shiftStable a b η} = {η} := by
      ext x
      simp [(shiftStable a b).injective.eq_iff]
    rw [hpre]
  rw [Kernel.invariant_iff_singleton, Kernel.invariant_iff_singleton]
  constructor
  · intro h η'
    have h' := h (shiftStable a b η')
    rw [← (shiftStable a b).tsum_eq] at h'
    simpa only [hmap_sing, sandpileKernel_apply_singleton_shiftStable hab] using h'
  · intro h y
    obtain ⟨η', rfl⟩ := (shiftStable a b).surjective y
    rw [← (shiftStable a b).tsum_eq]
    simpa only [hmap_sing, sandpileKernel_apply_singleton_shiftStable hab] using h η'

/-- Pulling back a measure along `(shiftStable a b).symm` preserves and reflects invariance. -/
theorem invariant_map_shiftStable_symm_iff {a b : ℤ} (hab : a ≤ b)
    (μ : Measure (StableConfig a b)) :
    (sandpileKernel (by omega : (1 : ℤ) ≤ b - a + 1)).Invariant
        (μ.map (shiftStable a b).symm) ↔
      (sandpileKernel hab).Invariant μ := by
  rw [← invariant_map_shiftStable_iff hab (μ.map (shiftStable a b).symm),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Equiv.self_comp_symm, Measure.map_id]

end TranslationInvariance

end Papers.arxiv_2603_16304
