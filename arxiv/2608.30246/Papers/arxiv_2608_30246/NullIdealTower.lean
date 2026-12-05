module

/- Source paper attribution (adapted work):
   Adapted from: Mateus Jesus de Arruda Campos, Gabriel Fernandes, and Vinicius de Oliveira
   Rodrigues, "A Borel Concept Class of VC Dimension One with a Non-PAC Consistent Learner
   in ZFC", arXiv:2608.30246v1, https://arxiv.org/abs/2608.30246v1. Copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.SetTheory.Cardinal.Continuum

import Mathlib.Analysis.Real.Cardinality
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Adapted Borel Null Towers and Outer-Measure Powers on the Unit Interval

This module formalizes, under standard Lean axioms, the measure-theoretic and
cardinal-characteristic machinery on the closed unit interval $I = [0, 1]$ underlying the
construction of a Borel concept class of VC dimension one with a non-PAC consistent learning rule:

1. The Lebesgue null ideal $\mathcal{N} = \{A \subseteq I : \lambda^*(A) = 0\}$ on $I = [0, 1]$
   and its additivity cardinal $\mathrm{add}(\mathcal{N})$, together with the bounds
   $\aleph_1 \le \mathrm{add}(\mathcal{N}) \le \mathfrak{c}$ and closure of $\mathcal{N}$ under
   unions of cardinality strictly less than $\mathrm{add}(\mathcal{N})$.
2. Transfinite construction of an increasing $\mathrm{add}(\mathcal{N})$-indexed tower of Borel
   subsets of $I$ and an adapted Borel probability measure $\mu$ on $I$ under which every stage of
   the tower has measure zero while the union of the tower has outer measure one.
3. Tonelli's theorem on $I \times I^m$ for finite product probability measures on $I$, and the
   consequence that any subset $Y \subseteq I$ of outer probability one satisfies
   $(\mu^{\otimes n})^*(Y^n) = 1$ for every $n \ge 1$.

## Main declarations

* `Papers.arxiv_2608_30246.card_unitInterval`: the unit interval $I = [0, 1]$ has cardinality
  $\mathfrak{c}$ (`Cardinal.continuum`).
* `Papers.arxiv_2608_30246.unitIntervalNullIdeal`: the Lebesgue null ideal $\mathcal{N}$ on $I$.
* `Papers.arxiv_2608_30246.addNullIdeal`: the additivity cardinal $\mathrm{add}(\mathcal{N})$ of
  the Lebesgue null ideal on $I$.
* `Papers.arxiv_2608_30246.exists_family_card_eq_addNullIdeal`,
  `Papers.arxiv_2608_30246.sUnion_mem_unitIntervalNullIdeal_of_card_lt_addNullIdeal`,
  `Papers.arxiv_2608_30246.iUnion_mem_unitIntervalNullIdeal_of_card_lt_addNullIdeal`: witness
  existence and small-union closure for `addNullIdeal`.
* `Papers.arxiv_2608_30246.aleph_one_le_addNullIdeal`,
  `Papers.arxiv_2608_30246.addNullIdeal_le_continuum`:
  $\aleph_1 \le \mathrm{add}(\mathcal{N}) \le \mathfrak{c}$.
* `Papers.arxiv_2608_30246.exists_borel_superset_measure_eq`: existence of a Borel hull of equal
  measure for any subset of $I$ under a Borel probability measure.
* `Papers.arxiv_2608_30246.nullGeneratorFamily`, `Papers.arxiv_2608_30246.adaptedNullTower`,
  `Papers.arxiv_2608_30246.adaptedNullEnvelope`, `Papers.arxiv_2608_30246.adaptedNullMeasure`:
  explicit transfinite Borel null tower $\langle C_\alpha : \alpha < \mathrm{add}(\mathcal{N})
  \rangle$, Borel envelope $G$, and rescaled Borel probability measure $\mu$ on $I$.
* `Papers.arxiv_2608_30246.adaptedNullMeasure_adaptedNullTower`,
  `Papers.arxiv_2608_30246.outerMeasure_iUnion_adaptedNullTower`,
  `Papers.arxiv_2608_30246.adaptedNullMeasure_iUnion_adaptedNullTower`,
  `Papers.arxiv_2608_30246.adaptedNullMeasure_real_iUnion_adaptedNullTower`,
  `Papers.arxiv_2608_30246.exists_adapted_null_tower`: $\mu(C_\alpha) = 0$ for all
  $\alpha < \mathrm{add}(\mathcal{N})$ and $\mu^*(\bigcup_\alpha C_\alpha) = 1$.
* `Papers.arxiv_2608_30246.measurable_lintegral_unitInterval_pi`,
  `Papers.arxiv_2608_30246.lintegral_unitInterval_pi_cons`,
  `Papers.arxiv_2608_30246.tonelli_unitInterval_pi`,
  `Papers.arxiv_2608_30246.lintegral_pi_succ_eq_lintegral_cons`: Tonelli's theorem for finite
  powers of a Borel probability measure on $I$.
* `Papers.arxiv_2608_30246.outerMeasure_pi_const_eq_one_nat`,
  `Papers.arxiv_2608_30246.outerMeasure_pi_const_eq_one`,
  `Papers.arxiv_2608_30246.measureReal_pi_const_eq_one`: full outer product measure
  $(\mu^{\otimes n})^*(Y^n) = 1$ whenever $\mu^*(Y) = 1$.

## Source correspondence

* `sections/03-zfc-counterexample.tex` (lines 11–28): Lebesgue null ideal $\mathcal{N}$,
  $\mathrm{add}(\mathcal{N})$, $\aleph_1 \le \mathrm{add}(\mathcal{N}) \le \mathfrak{c}$, and
  Borel measurable hulls (`unitIntervalNullIdeal`, `addNullIdeal`, `aleph_one_le_addNullIdeal`,
  `addNullIdeal_le_continuum`, `exists_borel_superset_measure_eq`).
* `\label{lem:adapted-null-tower}` (`sections/03-zfc-counterexample.tex`, lines 30–91):
  `adaptedNullTower`, `adaptedNullMeasure`, `adaptedNullMeasure_adaptedNullTower`,
  `outerMeasure_iUnion_adaptedNullTower`, `exists_adapted_null_tower`.
* `\label{thm:tonelli}` (`sections/03-zfc-counterexample.tex`, lines 96–109):
  `measurable_lintegral_unitInterval_pi`, `lintegral_unitInterval_pi_cons`,
  `tonelli_unitInterval_pi`.
* `\label{lem:full-outer-powers}` (`sections/03-zfc-counterexample.tex`, lines 113–145):
  `outerMeasure_pi_const_eq_one_nat`, `outerMeasure_pi_const_eq_one`,
  `measureReal_pi_const_eq_one`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Cardinal Ordinal
open scoped unitInterval Cardinal ENNReal

namespace Papers.arxiv_2608_30246

/-! ### 1. Cardinality and the Lebesgue null ideal on $I = [0, 1]$ -/

/-- The closed unit interval $I = [0, 1]$ has the cardinality of the continuum $\mathfrak{c}$. -/
theorem card_unitInterval : #I = Cardinal.continuum :=
  Cardinal.mk_unitInterval

/-- The Lebesgue null ideal $\mathcal{N} = \{A \subseteq I : \lambda^*(A) = 0\}$ on the closed
unit interval $I = [0, 1]$, consisting of all subsets of outer Lebesgue measure zero. -/
def unitIntervalNullIdeal : Set (Set I) :=
  {A : Set I | (volume : Measure I).toOuterMeasure A = 0}

/-- Explicit set-comprehension characterization of `unitIntervalNullIdeal`. -/
theorem unitIntervalNullIdeal_def :
    unitIntervalNullIdeal = {A : Set I | (volume : Measure I).toOuterMeasure A = 0} :=
  rfl

/-- A subset of $I$ belongs to `unitIntervalNullIdeal` if and only if its outer Lebesgue measure
is zero. -/
@[simp, grind =]
theorem mem_unitIntervalNullIdeal_iff {A : Set I} :
    A ∈ unitIntervalNullIdeal ↔ (volume : Measure I).toOuterMeasure A = 0 :=
  Iff.rfl

/-- The empty subset of $I$ belongs to `unitIntervalNullIdeal`. -/
theorem empty_mem_unitIntervalNullIdeal : (∅ : Set I) ∈ unitIntervalNullIdeal := by
  simp

/-- Every singleton subset of $I$ belongs to `unitIntervalNullIdeal`. -/
theorem singleton_mem_unitIntervalNullIdeal (x : I) : ({x} : Set I) ∈ unitIntervalNullIdeal := by
  simp

/-- The Lebesgue null ideal on $I$ is downward closed under set inclusion. -/
theorem subset_mem_unitIntervalNullIdeal {A B : Set I} (hAB : A ⊆ B)
    (hB : B ∈ unitIntervalNullIdeal) : A ∈ unitIntervalNullIdeal := by
  rw [mem_unitIntervalNullIdeal_iff, Measure.toOuterMeasure_apply] at hB ⊢
  exact measure_mono_null hAB hB

/-- The Lebesgue null ideal on $I$ is closed under binary unions. -/
theorem union_mem_unitIntervalNullIdeal {A B : Set I}
    (hA : A ∈ unitIntervalNullIdeal) (hB : B ∈ unitIntervalNullIdeal) :
    A ∪ B ∈ unitIntervalNullIdeal := by
  rw [mem_unitIntervalNullIdeal_iff, Measure.toOuterMeasure_apply] at hA hB ⊢
  exact measure_union_null hA hB

/-- The whole unit interval $I$ does not belong to `unitIntervalNullIdeal`. -/
theorem not_univ_mem_unitIntervalNullIdeal : (Set.univ : Set I) ∉ unitIntervalNullIdeal := by
  simp

/-- Any countable union of sets in `unitIntervalNullIdeal` belongs to `unitIntervalNullIdeal`. -/
theorem sUnion_mem_unitIntervalNullIdeal_of_countable {𝒜 : Set (Set I)} (hcount : 𝒜.Countable)
    (h𝒜 : 𝒜 ⊆ unitIntervalNullIdeal) : ⋃₀ 𝒜 ∈ unitIntervalNullIdeal := by
  rw [mem_unitIntervalNullIdeal_iff, Measure.toOuterMeasure_apply, sUnion_eq_biUnion]
  refine (measure_biUnion_null_iff hcount).mpr fun A hA ↦ ?_
  simpa using h𝒜 hA

/-- The additivity cardinal $\mathrm{add}(\mathcal{N})$ of the Lebesgue null ideal on $I = [0, 1]$,
defined as the least cardinality of a family of Lebesgue-null subsets of $I$ whose union is not
Lebesgue-null. -/
def addNullIdeal : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} |
    ∃ 𝒜 : Set (Set I), 𝒜 ⊆ unitIntervalNullIdeal ∧ ⋃₀ 𝒜 ∉ unitIntervalNullIdeal ∧ #𝒜 = κ}

/-- Explicit set-infimum definition of `addNullIdeal`. -/
theorem addNullIdeal_def :
    addNullIdeal = sInf {κ : Cardinal.{0} |
      ∃ 𝒜 : Set (Set I), 𝒜 ⊆ unitIntervalNullIdeal ∧ ⋃₀ 𝒜 ∉ unitIntervalNullIdeal ∧ #𝒜 = κ} :=
  rfl

private theorem singleton_cover_mem_null_noncovering :
    ∃ 𝒜 : Set (Set I),
      𝒜 ⊆ unitIntervalNullIdeal ∧ ⋃₀ 𝒜 ∉ unitIntervalNullIdeal ∧ #𝒜 = Cardinal.continuum := by
  refine ⟨Set.range (fun x : I ↦ ({x} : Set I)), ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact singleton_mem_unitIntervalNullIdeal x
  · have huniv : ⋃₀ Set.range (fun x : I ↦ ({x} : Set I)) = (Set.univ : Set I) := by
      ext x
      exact ⟨fun _ ↦ mem_univ x, fun _ ↦ ⟨{x}, ⟨x, rfl⟩, rfl⟩⟩
    rw [huniv]
    exact not_univ_mem_unitIntervalNullIdeal
  · rw [Cardinal.mk_range_eq _ Set.singleton_injective, card_unitInterval]

/-- There exists a family $\mathcal{A} \subseteq \mathcal{N}$ of cardinality `addNullIdeal` whose
union does not belong to $\mathcal{N}$. -/
theorem exists_family_card_eq_addNullIdeal :
    ∃ 𝒜 : Set (Set I),
      𝒜 ⊆ unitIntervalNullIdeal ∧ ⋃₀ 𝒜 ∉ unitIntervalNullIdeal ∧ #𝒜 = addNullIdeal := by
  let S : Set Cardinal.{0} :=
    {κ : Cardinal.{0} |
      ∃ 𝒜 : Set (Set I), 𝒜 ⊆ unitIntervalNullIdeal ∧ ⋃₀ 𝒜 ∉ unitIntervalNullIdeal ∧ #𝒜 = κ}
  have hne : S.Nonempty := ⟨Cardinal.continuum, singleton_cover_mem_null_noncovering⟩
  exact csInf_mem hne

/-- Any family of Lebesgue-null subsets of $I$ of cardinality strictly less than `addNullIdeal`
has Lebesgue-null union. -/
theorem sUnion_mem_unitIntervalNullIdeal_of_card_lt_addNullIdeal {𝒜 : Set (Set I)}
    (h𝒜 : 𝒜 ⊆ unitIntervalNullIdeal) (hcard : #𝒜 < addNullIdeal) :
    ⋃₀ 𝒜 ∈ unitIntervalNullIdeal := by
  by_contra hnot
  have hle : addNullIdeal ≤ #𝒜 :=
    csInf_le (OrderBot.bddBelow _) ⟨𝒜, h𝒜, hnot, rfl⟩
  exact (not_le_of_gt hcard) hle

/-- Any indexed union of Lebesgue-null subsets of $I$ over an index type of cardinality strictly
less than `addNullIdeal` belongs to `unitIntervalNullIdeal`. -/
theorem iUnion_mem_unitIntervalNullIdeal_of_card_lt_addNullIdeal {ι : Type} {f : ι → Set I}
    (hf : ∀ i, f i ∈ unitIntervalNullIdeal) (hcard : #ι < addNullIdeal) :
    (⋃ i, f i) ∈ unitIntervalNullIdeal := by
  rw [← sUnion_range]
  refine sUnion_mem_unitIntervalNullIdeal_of_card_lt_addNullIdeal ?_
    (Cardinal.mk_range_le.trans_lt hcard)
  rintro _ ⟨i, rfl⟩
  exact hf i

/-- The additivity of the Lebesgue null ideal on $I$ is uncountable:
$\aleph_1 \le \mathrm{add}(\mathcal{N})$. -/
theorem aleph_one_le_addNullIdeal : Cardinal.aleph 1 ≤ addNullIdeal := by
  obtain ⟨𝒜, h𝒜, hnot, hcard⟩ := exists_family_card_eq_addNullIdeal
  have hgt : ℵ₀ < addNullIdeal := by
    by_contra! hle
    rw [← hcard, Cardinal.le_aleph0_iff_set_countable] at hle
    exact hnot (sUnion_mem_unitIntervalNullIdeal_of_countable hle h𝒜)
  simpa [Order.succ_le_iff] using hgt

/-- The additivity of the Lebesgue null ideal on $I$ is bounded above by the continuum:
$\mathrm{add}(\mathcal{N}) \le \mathfrak{c}$. -/
theorem addNullIdeal_le_continuum : addNullIdeal ≤ Cardinal.continuum :=
  csInf_le (OrderBot.bddBelow _) singleton_cover_mem_null_noncovering

/-- For any Borel probability measure $\mu$ on $I$ and any subset $A \subseteq I$, there exists a
Borel superset $B \supseteq A$ with $\mu(B) = \mu^*(A)$. -/
theorem exists_borel_superset_measure_eq (μ : Measure I) [IsProbabilityMeasure μ] (A : Set I) :
    ∃ B : Set I, MeasurableSet B ∧ A ⊆ B ∧ μ B = μ.toOuterMeasure A := by
  refine ⟨toMeasurable μ A, measurableSet_toMeasurable μ A, subset_toMeasurable μ A, ?_⟩
  have h := Measure.measure_toMeasurable_inter MeasurableSet.univ (measure_ne_top μ A)
  rwa [inter_univ, inter_univ, ← Measure.toOuterMeasure_apply] at h

/-! ### 2. Transfinite Borel null tower and adapted probability measure -/

/-- The initial-ordinal carrier `addNullIdeal.ord.ToType` indexing the adapted null tower is
nonempty. -/
instance instNonemptyAddNullIdealOrdToType : Nonempty addNullIdeal.ord.ToType := by
  rw [Ordinal.nonempty_toType_iff, ne_eq, Cardinal.ord_eq_zero]
  have hpos : (0 : Cardinal.{0}) < addNullIdeal :=
    (Cardinal.aleph_pos (o := 1)).trans_le aleph_one_le_addNullIdeal
  exact hpos.ne'

/-- Every proper initial segment of `addNullIdeal.ord.ToType` has cardinality strictly smaller than
`addNullIdeal`. -/
theorem card_Iio_addNullIdeal_lt (α : addNullIdeal.ord.ToType) :
    #(Set.Iio α) < addNullIdeal := by
  have hord : Cardinal.ord #addNullIdeal.ord.ToType = typeLT addNullIdeal.ord.ToType := by
    rw [Cardinal.mk_ord_toType, Ordinal.type_toType]
  simpa [Cardinal.mk_ord_toType] using Cardinal.mk_Iio_lt α hord

/-- Witness family $\langle A_\xi : \xi < \mathrm{add}(\mathcal{N}) \rangle$ of Lebesgue-null
subsets of $I$ whose union is not Lebesgue-null. -/
def nullGeneratorFamily : addNullIdeal.ord.ToType → Set I :=
  let hcard : #addNullIdeal.ord.ToType = #↥exists_family_card_eq_addNullIdeal.choose := by
    rw [Cardinal.mk_ord_toType, exists_family_card_eq_addNullIdeal.choose_spec.2.2]
  let e := Classical.choice (Cardinal.eq.mp hcard)
  fun ξ ↦ (e ξ : Set I)

/-- Every set in `nullGeneratorFamily` belongs to `unitIntervalNullIdeal`. -/
theorem nullGeneratorFamily_mem_unitIntervalNullIdeal (ξ : addNullIdeal.ord.ToType) :
    nullGeneratorFamily ξ ∈ unitIntervalNullIdeal := by
  dsimp only [nullGeneratorFamily]
  exact exists_family_card_eq_addNullIdeal.choose_spec.1 (Subtype.prop _)

/-- The union of `nullGeneratorFamily` over all $\xi < \mathrm{add}(\mathcal{N})$ does not belong
to `unitIntervalNullIdeal`. -/
theorem iUnion_nullGeneratorFamily_notMem_unitIntervalNullIdeal :
    (⋃ ξ, nullGeneratorFamily ξ) ∉ unitIntervalNullIdeal := by
  have hcard : #addNullIdeal.ord.ToType = #↥exists_family_card_eq_addNullIdeal.choose := by
    rw [Cardinal.mk_ord_toType, exists_family_card_eq_addNullIdeal.choose_spec.2.2]
  let e := Classical.choice (Cardinal.eq.mp hcard)
  have heq : (⋃ ξ, nullGeneratorFamily ξ) = ⋃₀ exists_family_card_eq_addNullIdeal.choose := by
    ext x
    simp only [mem_iUnion, nullGeneratorFamily, mem_sUnion]
    refine ⟨fun ⟨ξ, hξ⟩ ↦ ⟨(e ξ : Set I), (e ξ).2, hξ⟩, fun ⟨A, hA, hx⟩ ↦ ?_⟩
    refine ⟨e.symm ⟨A, hA⟩, ?_⟩
    simpa [e] using hx
  rw [heq]
  exact exists_family_card_eq_addNullIdeal.choose_spec.2.1

/-- Transfinitely defined increasing family $\langle C_\alpha : \alpha < \mathrm{add}(\mathcal{N})
\rangle$ of Borel Lebesgue-null subsets of $I$ whose union has positive outer Lebesgue measure. -/
def adaptedNullTower : addNullIdeal.ord.ToType → Set I :=
  WellFoundedLT.fix fun α rec ↦
    toMeasurable (volume : Measure I)
      (nullGeneratorFamily α ∪ ⋃ β : {β : addNullIdeal.ord.ToType // β < α}, rec β.1 β.2)

/-- Recursive unfolding equation for `adaptedNullTower` at stage $\alpha$. -/
theorem adaptedNullTower_def (α : addNullIdeal.ord.ToType) :
    adaptedNullTower α =
      toMeasurable (volume : Measure I)
        (nullGeneratorFamily α ∪
          ⋃ β : {β : addNullIdeal.ord.ToType // β < α}, adaptedNullTower β.1) :=
  WellFoundedLT.fix_eq _ α

/-- Every stage `adaptedNullTower α` is a Borel measurable subset of $I$. -/
@[measurability]
theorem measurableSet_adaptedNullTower (α : addNullIdeal.ord.ToType) :
    MeasurableSet (adaptedNullTower α) := by
  rw [adaptedNullTower_def]
  exact measurableSet_toMeasurable _ _

/-- Stage $\alpha$ of `adaptedNullTower` contains the $\alpha$-th generator
`nullGeneratorFamily α`. -/
theorem nullGeneratorFamily_subset_adaptedNullTower (α : addNullIdeal.ord.ToType) :
    nullGeneratorFamily α ⊆ adaptedNullTower α := by
  rw [adaptedNullTower_def]
  exact subset_union_left.trans (subset_toMeasurable _ _)

/-- The family `adaptedNullTower` is monotone with respect to the well-order on
`addNullIdeal.ord.ToType`. -/
theorem monotone_adaptedNullTower : Monotone adaptedNullTower := by
  intro β α hβα
  rcases eq_or_lt_of_le hβα with rfl | hlt
  · exact Subset.rfl
  · rw [adaptedNullTower_def α]
    exact (subset_iUnion (fun γ : {γ : addNullIdeal.ord.ToType // γ < α} ↦ adaptedNullTower γ.1)
      ⟨β, hlt⟩).trans (subset_union_right.trans (subset_toMeasurable _ _))

/-- Every stage `adaptedNullTower α` belongs to the Lebesgue null ideal on $I$. -/
theorem adaptedNullTower_mem_unitIntervalNullIdeal (α : addNullIdeal.ord.ToType) :
    adaptedNullTower α ∈ unitIntervalNullIdeal := by
  refine WellFoundedLT.induction
      (motive := fun γ ↦ adaptedNullTower γ ∈ unitIntervalNullIdeal) α fun γ ih ↦ ?_
  have hpre : (⋃ β : {β : addNullIdeal.ord.ToType // β < γ}, adaptedNullTower β.1) ∈
      unitIntervalNullIdeal :=
    iUnion_mem_unitIntervalNullIdeal_of_card_lt_addNullIdeal (fun β ↦ ih β.1 β.2)
      (card_Iio_addNullIdeal_lt γ)
  have hunion :
      nullGeneratorFamily γ ∪
          (⋃ β : {β : addNullIdeal.ord.ToType // β < γ}, adaptedNullTower β.1) ∈
        unitIntervalNullIdeal :=
    union_mem_unitIntervalNullIdeal (nullGeneratorFamily_mem_unitIntervalNullIdeal γ) hpre
  rw [adaptedNullTower_def, mem_unitIntervalNullIdeal_iff, Measure.toOuterMeasure_apply,
    measure_toMeasurable]
  simpa using hunion

/-- The union of `adaptedNullTower` over all stages has strictly positive outer Lebesgue measure. -/
theorem volume_iUnion_adaptedNullTower_pos :
    0 < (volume : Measure I).toOuterMeasure (⋃ α, adaptedNullTower α) := by
  have hne : (volume : Measure I).toOuterMeasure (⋃ α, adaptedNullTower α) ≠ 0 := by
    intro hzero
    apply iUnion_nullGeneratorFamily_notMem_unitIntervalNullIdeal
    refine subset_mem_unitIntervalNullIdeal ?_ (mem_unitIntervalNullIdeal_iff.mpr hzero)
    exact iUnion_mono nullGeneratorFamily_subset_adaptedNullTower
  exact pos_iff_ne_zero.mpr hne

/-- The union of `adaptedNullTower` over all stages has finite outer Lebesgue measure. -/
theorem volume_iUnion_adaptedNullTower_ne_top :
    (volume : Measure I).toOuterMeasure (⋃ α, adaptedNullTower α) ≠ ⊤ := by
  rw [Measure.toOuterMeasure_apply]
  exact measure_ne_top (volume : Measure I) _

/-- Borel measurable hull $G \supseteq \bigcup_\alpha C_\alpha$ of the union of `adaptedNullTower`
with respect to Lebesgue measure on $I$. -/
def adaptedNullEnvelope : Set I :=
  toMeasurable (volume : Measure I) (⋃ α, adaptedNullTower α)

/-- Explicit unfolding of `adaptedNullEnvelope`. -/
theorem adaptedNullEnvelope_def :
    adaptedNullEnvelope = toMeasurable (volume : Measure I) (⋃ α, adaptedNullTower α) :=
  rfl

/-- The envelope `adaptedNullEnvelope` is Borel measurable. -/
@[measurability]
theorem measurableSet_adaptedNullEnvelope : MeasurableSet adaptedNullEnvelope :=
  measurableSet_toMeasurable _ _

/-- The union of `adaptedNullTower` is contained in `adaptedNullEnvelope`. -/
theorem iUnion_adaptedNullTower_subset_adaptedNullEnvelope :
    (⋃ α, adaptedNullTower α) ⊆ adaptedNullEnvelope :=
  subset_toMeasurable _ _

/-- The Lebesgue measure of `adaptedNullEnvelope` equals the outer Lebesgue measure of
$\bigcup_\alpha C_\alpha$. -/
theorem volume_adaptedNullEnvelope_eq :
    (volume : Measure I) adaptedNullEnvelope =
      (volume : Measure I).toOuterMeasure (⋃ α, adaptedNullTower α) :=
  measure_toMeasurable _

/-- The Lebesgue measure of `adaptedNullEnvelope` is strictly positive. -/
theorem volume_adaptedNullEnvelope_pos : 0 < (volume : Measure I) adaptedNullEnvelope := by
  rw [volume_adaptedNullEnvelope_eq]
  exact volume_iUnion_adaptedNullTower_pos

/-- The Lebesgue measure of `adaptedNullEnvelope` is finite. -/
theorem volume_adaptedNullEnvelope_ne_top : (volume : Measure I) adaptedNullEnvelope ≠ ⊤ :=
  measure_ne_top (volume : Measure I) adaptedNullEnvelope

/-- The Borel probability measure $\mu(B) = \lambda(B \cap G) / \lambda(G)$ on $I$ adapted to
`adaptedNullTower`, assigning measure zero to each stage and outer measure one to their union. -/
def adaptedNullMeasure : Measure I :=
  ((volume : Measure I) adaptedNullEnvelope)⁻¹ •
    (volume : Measure I).restrict adaptedNullEnvelope

/-- Explicit unfolding of `adaptedNullMeasure`. -/
theorem adaptedNullMeasure_def :
    adaptedNullMeasure =
      ((volume : Measure I) adaptedNullEnvelope)⁻¹ •
        (volume : Measure I).restrict adaptedNullEnvelope :=
  rfl

/-- `adaptedNullMeasure` is a Borel probability measure on $I$. -/
instance instIsProbabilityMeasureAdaptedNullMeasure :
    IsProbabilityMeasure adaptedNullMeasure where
  measure_univ := by
    rw [adaptedNullMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel volume_adaptedNullEnvelope_pos.ne'
      volume_adaptedNullEnvelope_ne_top

/-- Every stage `adaptedNullTower α` has measure zero under `adaptedNullMeasure`. -/
@[simp, grind =]
theorem adaptedNullMeasure_adaptedNullTower (α : addNullIdeal.ord.ToType) :
    adaptedNullMeasure (adaptedNullTower α) = 0 := by
  have hvol : (volume : Measure I) (adaptedNullTower α) = 0 := by
    simpa using adaptedNullTower_mem_unitIntervalNullIdeal α
  rw [adaptedNullMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_adaptedNullEnvelope,
    measure_mono_null inter_subset_left hvol, mul_zero]

/-- The union of `adaptedNullTower` has measure one (as outer measure evaluation) under
`adaptedNullMeasure`. -/
@[simp, grind =]
theorem adaptedNullMeasure_iUnion_adaptedNullTower :
    adaptedNullMeasure (⋃ α, adaptedNullTower α) = 1 := by
  have hvol : (volume : Measure I) (⋃ α, adaptedNullTower α) =
      (volume : Measure I) adaptedNullEnvelope :=
    (measure_toMeasurable _).symm
  rw [adaptedNullMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_adaptedNullEnvelope,
    inter_eq_left.mpr iUnion_adaptedNullTower_subset_adaptedNullEnvelope, hvol]
  exact ENNReal.inv_mul_cancel volume_adaptedNullEnvelope_pos.ne'
    volume_adaptedNullEnvelope_ne_top

/-- The union of `adaptedNullTower` has outer measure one under `adaptedNullMeasure`. -/
@[grind =]
theorem outerMeasure_iUnion_adaptedNullTower :
    adaptedNullMeasure.toOuterMeasure (⋃ α, adaptedNullTower α) = 1 :=
  adaptedNullMeasure_iUnion_adaptedNullTower

/-- The union of `adaptedNullTower` has real-valued outer measure one under
`adaptedNullMeasure`. -/
@[simp, grind =]
theorem adaptedNullMeasure_real_iUnion_adaptedNullTower :
    adaptedNullMeasure.real (⋃ α, adaptedNullTower α) = 1 := by
  simp [Measure.real]

/-- There exist a monotone $\mathrm{add}(\mathcal{N})$-indexed family of Borel subsets of $I$ and a
Borel probability measure $\mu$ on $I$ assigning measure zero to every member of the family and
outer measure one to their union. -/
theorem exists_adapted_null_tower :
    ∃ (C : addNullIdeal.ord.ToType → Set I) (μ : Measure I),
      Monotone C ∧ (∀ α, MeasurableSet (C α)) ∧ IsProbabilityMeasure μ ∧
        (∀ α, μ (C α) = 0) ∧ μ.toOuterMeasure (⋃ α, C α) = 1 :=
  ⟨adaptedNullTower, adaptedNullMeasure, monotone_adaptedNullTower,
    measurableSet_adaptedNullTower, inferInstance, adaptedNullMeasure_adaptedNullTower,
    outerMeasure_iUnion_adaptedNullTower⟩

/-! ### 3. Tonelli's theorem for finite product probability measures on $I$ -/

/-- Integrating a Borel measurable nonnegative function on $I^{n+1}$ against $\mu^{\otimes (n+1)}$
decomposes via `Fin.cons` into an iterated integral over $I$ and $I^n$. -/
theorem lintegral_pi_succ_eq_lintegral_cons (μ : Measure I) [IsProbabilityMeasure μ] (n : ℕ)
    {g : (Fin (n + 1) → I) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w : Fin (n + 1) → I, g w ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ) =
      ∫⁻ x : I, ∫⁻ z : Fin n → I, g (Fin.cons x z) ∂Measure.pi (fun _ : Fin n ↦ μ) ∂μ := by
  let e : (Fin (n + 1) → I) ≃ᵐ I × (Fin n → I) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ I) 0
  have he : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) ↦ μ)
      (μ.prod (Measure.pi fun _ : Fin n ↦ μ)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0
  let f : I × (Fin n → I) → ℝ≥0∞ := fun p ↦ g (Fin.cons p.1 p.2)
  have hf : Measurable f := hg.comp_finCons
  have hcomp : (fun w : Fin (n + 1) → I ↦ f (e w)) = g := by
    ext w
    have hsymm : e.symm (e w) = Fin.cons (e w).1 (e w).2 :=
      MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons (e w).1 (e w).2
    simpa [f] using congrArg g hsymm.symm
  have hlhs :
      ∫⁻ w : Fin (n + 1) → I, g w ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ) =
        ∫⁻ w : Fin (n + 1) → I, f (e w) ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ) := by
    rw [hcomp]
  rw [hlhs, he.lintegral_comp hf, lintegral_prod f hf.aemeasurable]

/-- For a Borel probability measure $\mu$ on $I$, $m \ge 1$, and a Borel measurable function
$f : I \times I^m \to [0, \infty]$, the section integral $x \mapsto \int_{I^m} f(x, z)\,
d\mu^{\otimes m}(z)$ is Borel measurable on $I$. -/
theorem measurable_lintegral_unitInterval_pi (μ : Measure I) [IsProbabilityMeasure μ] (m : ℕ+)
    {f : I × (Fin m → I) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun x : I ↦ ∫⁻ z : Fin m → I, f (x, z) ∂Measure.pi (fun _ : Fin m ↦ μ)) :=
  hf.lintegral_prod_right'

/-- For a Borel probability measure $\mu$ on $I$, $m \ge 1$, and a Borel measurable function
$f : I \times I^m \to [0, \infty]$, the integral of $(w_0, \mathrm{tail}(w)) \mapsto
f(w_0, \mathrm{tail}(w))$ over $I^{m+1}$ equals the iterated integral over $I$ and $I^m$. -/
theorem lintegral_unitInterval_pi_cons (μ : Measure I) [IsProbabilityMeasure μ] (m : ℕ+)
    {f : I × (Fin m → I) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w : Fin ((m : ℕ) + 1) → I,
        f (w 0, Fin.tail w) ∂Measure.pi (fun _ : Fin ((m : ℕ) + 1) ↦ μ) =
      ∫⁻ x : I, ∫⁻ z : Fin m → I, f (x, z) ∂Measure.pi (fun _ : Fin m ↦ μ) ∂μ := by
  have hg : Measurable (fun w : Fin ((m : ℕ) + 1) → I ↦ f (w 0, Fin.tail w)) :=
    hf.comp ((measurable_pi_apply 0).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.succ))
  rw [lintegral_pi_succ_eq_lintegral_cons μ (m : ℕ) hg]
  simp

/-- Tonelli's theorem on $I \times I^m$ for a Borel probability measure $\mu$ on $I$ and $m \ge 1$,
combining Borel measurability of the fibre integral and the iterated-integral identity. -/
theorem tonelli_unitInterval_pi (μ : Measure I) [IsProbabilityMeasure μ] (m : ℕ+)
    {f : I × (Fin m → I) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun x : I ↦ ∫⁻ z : Fin m → I, f (x, z) ∂Measure.pi (fun _ : Fin m ↦ μ)) ∧
      ∫⁻ w : Fin ((m : ℕ) + 1) → I,
          f (w 0, Fin.tail w) ∂Measure.pi (fun _ : Fin ((m : ℕ) + 1) ↦ μ) =
        ∫⁻ x : I, ∫⁻ z : Fin m → I, f (x, z) ∂Measure.pi (fun _ : Fin m ↦ μ) ∂μ :=
  ⟨measurable_lintegral_unitInterval_pi μ m hf, lintegral_unitInterval_pi_cons μ m hf⟩

/-! ### 4. Full outer measure of finite Cartesian powers -/

/-- For any Borel probability measure $\mu$ on $I$, any subset $Y \subseteq I$ with
$\mu^*(Y) = 1$, and any natural number $n \in \mathbb{N}$, the Cartesian power $Y^n$ has outer
product measure $(\mu^{\otimes n})^*(Y^n) = 1$. -/
theorem outerMeasure_pi_const_eq_one_nat (μ : Measure I) [IsProbabilityMeasure μ] {Y : Set I}
    (hY : μ.toOuterMeasure Y = 1) (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ μ).toOuterMeasure (Set.univ.pi fun _ : Fin n ↦ Y) = 1 := by
  induction n with
  | zero =>
    have huniv : (Set.univ.pi fun _ : Fin 0 ↦ Y) = Set.univ := by
      ext w
      simp
    rw [huniv, Measure.toOuterMeasure_apply, measure_univ]
  | succ n ih =>
    let μn : Measure (Fin n → I) := Measure.pi fun _ : Fin n ↦ μ
    let μsucc : Measure (Fin (n + 1) → I) := Measure.pi fun _ : Fin (n + 1) ↦ μ
    change μsucc.toOuterMeasure (Set.univ.pi fun _ : Fin (n + 1) ↦ Y) = 1
    rw [Measure.toOuterMeasure_apply]
    refine le_antisymm prob_le_one ?_
    let B : Set (Fin (n + 1) → I) := toMeasurable μsucc (Set.univ.pi fun _ : Fin (n + 1) ↦ Y)
    have hB_meas : MeasurableSet B := measurableSet_toMeasurable _ _
    have hB_sub : (Set.univ.pi fun _ : Fin (n + 1) ↦ Y) ⊆ B := subset_toMeasurable _ _
    rw [← measure_toMeasurable (Set.univ.pi fun _ : Fin (n + 1) ↦ Y)]
    change 1 ≤ μsucc B
    have hcons_meas :
        Measurable (fun p : I × (Fin n → I) ↦ Fin.cons (α := fun _ ↦ I) p.1 p.2) :=
      (measurable_id (α := Fin (n + 1) → I)).comp_finCons
    have hsec_meas : ∀ x : I, MeasurableSet {z : Fin n → I | Fin.cons x z ∈ B} := fun x ↦
      (hcons_meas.comp measurable_prodMk_left) hB_meas
    let g : I → ℝ≥0∞ := fun x ↦ μn {z : Fin n → I | Fin.cons x z ∈ B}
    have hg_eq : ∀ x : I,
        g x = ∫⁻ z : Fin n → I, B.indicator 1 (Fin.cons x z) ∂μn := by
      intro x
      have hind : (fun z : Fin n → I ↦ B.indicator (1 : (Fin (n + 1) → I) → ℝ≥0∞) (Fin.cons x z)) =
          {z : Fin n → I | Fin.cons x z ∈ B}.indicator 1 := by
        ext z
        by_cases hz : Fin.cons x z ∈ B <;> simp [hz]
      rw [hind, lintegral_indicator_one (hsec_meas x)]
    have hg_meas : Measurable g := by
      have hfun : g = fun x : I ↦ ∫⁻ z : Fin n → I, B.indicator 1 (Fin.cons x z) ∂μn :=
        funext hg_eq
      rw [hfun]
      exact ((measurable_const.indicator hB_meas).comp hcons_meas).lintegral_prod_right'
    let E : Set I := {x : I | g x = 1}
    have hE_meas : MeasurableSet E := hg_meas (measurableSet_singleton 1)
    have hYE : Y ⊆ E := by
      intro x hx
      change μn {z : Fin n → I | Fin.cons x z ∈ B} = 1
      refine le_antisymm prob_le_one ?_
      have hsub : (Set.univ.pi fun _ : Fin n ↦ Y) ⊆ {z : Fin n → I | Fin.cons x z ∈ B} := by
        intro z hz
        apply hB_sub
        intro i _
        refine Fin.cases ?_ ?_ i
        · simpa using hx
        · intro j
          simpa using hz j (mem_univ j)
      calc
        1 = μn (Set.univ.pi fun _ : Fin n ↦ Y) := ih.symm
        _ ≤ μn {z : Fin n → I | Fin.cons x z ∈ B} := measure_mono hsub
    have hμE : μ E = 1 := by
      refine le_antisymm prob_le_one ?_
      calc
        1 = μ Y := hY.symm
        _ ≤ μ E := measure_mono hYE
    calc
      1 = μ E := hμE.symm
      _ = ∫⁻ _ in E, (1 : ℝ≥0∞) ∂μ := by simp
      _ = ∫⁻ x in E, g x ∂μ :=
        setLIntegral_congr_fun hE_meas fun x hx ↦ Eq.symm hx
      _ ≤ ∫⁻ x, g x ∂μ := setLIntegral_le_lintegral E g
      _ = ∫⁻ x, ∫⁻ z, B.indicator 1 (Fin.cons x z) ∂μn ∂μ := by
        congr with x
        exact hg_eq x
      _ = ∫⁻ w, B.indicator 1 w ∂μsucc :=
        (lintegral_pi_succ_eq_lintegral_cons μ n (measurable_const.indicator hB_meas)).symm
      _ = μsucc B := lintegral_indicator_one hB_meas

/-- For any Borel probability measure $\mu$ on $I$, any subset $Y \subseteq I$ with
$\mu^*(Y) = 1$, and any $n \ge 1$, the Cartesian power $Y^n$ has outer product measure
$(\mu^{\otimes n})^*(Y^n) = 1$. -/
theorem outerMeasure_pi_const_eq_one (μ : Measure I) [IsProbabilityMeasure μ] {Y : Set I}
    (hY : μ.toOuterMeasure Y = 1) (n : ℕ+) :
    (Measure.pi fun _ : Fin n ↦ μ).toOuterMeasure (Set.univ.pi fun _ : Fin n ↦ Y) = 1 :=
  outerMeasure_pi_const_eq_one_nat μ hY n

/-- For any Borel probability measure $\mu$ on $I$, any subset $Y \subseteq I$ with
$\mu^*(Y) = 1$, and any $n \ge 1$, the Cartesian power $Y^n$ has real-valued outer product measure
$(\mu^{\otimes n})^*(Y^n) = 1$. -/
theorem measureReal_pi_const_eq_one (μ : Measure I) [IsProbabilityMeasure μ] {Y : Set I}
    (hY : μ.toOuterMeasure Y = 1) (n : ℕ+) :
    (Measure.pi fun _ : Fin n ↦ μ).real (Set.univ.pi fun _ : Fin n ↦ Y) = 1 := by
  rw [Measure.real, ← Measure.toOuterMeasure_apply, outerMeasure_pi_const_eq_one μ hY n,
    ENNReal.toReal_one]

end Papers.arxiv_2608_30246
end
