module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Deshpande, "Kolmogorov's 0-1 law as
   false-truth law", arXiv:2609.05048v1, https://arxiv.org/abs/2609.05048, DOI:
   https://doi.org/10.1007/s13171-026-00445-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.ZeroOne

/-!
# Finite-Choice Event Independence, Tail Fields, and Kolmogorov's 0-1 Law

This module formalizes the foundational definitions and main probability theorem of A. Deshpande's
article *Kolmogorov's 0-1 law as false-truth law* (*Sankhya*, 2026, DOI
`10.1007/s13171-026-00445-w`, `arXiv:2609.05048v1`):

- `Papers.arxiv_2609_05048.IsFiniteChoiceIndep`: mutual independence of a family of measurable
  events `A : ι → Set Ω` formulated via finite injective choices `α : Fin j ↪ ι` (`1 ≤ j`)
  multiplying under `μ`, together with its full equivalence to `ProbabilityTheory.iIndepSet A μ`
  on a probability space.
- `Papers.arxiv_2609_05048.tailGenSigma` and `Papers.arxiv_2609_05048.eventTailField`: the shifted
  tail generating `σ`-algebra `σ(A_{k+1}, A_{k+2}, ...)` and the tail field
  `τ = ⨅ k ≥ n, σ(A_{k+1}, A_{k+2}, ...)`, identified with the `Filter.limsup` `σ`-algebra in
  `CompleteLattice (MeasurableSpace Ω)`.
- `Papers.arxiv_2609_05048.measure_eq_zero_or_one_of_measurableSet_eventTailField` and
  `Papers.arxiv_2609_05048.measureReal_eq_zero_or_one_of_measurableSet_eventTailField`:
  Kolmogorov's 0-1 law for `Papers.arxiv_2609_05048.eventTailField`, proved directly via Mathlib's
  `ProbabilityTheory.measure_zero_or_one_of_measurableSet_limsup_atTop` (see
  `Papers/arxiv_2609_05048/README.md` and `Papers.arxiv_2609_05048.BernoulliWitnesses` for analysis
  of the bracket-class proof argument in Section 3 of the source).

## Main declarations

- `Papers.arxiv_2609_05048.IsFiniteChoiceIndep`: finite-choice mutual independence of events.
- `Papers.arxiv_2609_05048.isFiniteChoiceIndep_iff_iIndepSet`: equivalence with
  `ProbabilityTheory.iIndepSet` under `[IsProbabilityMeasure μ]`.
- `Papers.arxiv_2609_05048.tailGenSigma`: tail generating `σ`-algebra starting at index `k + 1`.
- `Papers.arxiv_2609_05048.eventTailField`: tail `σ`-algebra starting from threshold `n`.
- `Papers.arxiv_2609_05048.eventTailField_eq_limsup`: identification of `eventTailField A n` with
  `Filter.limsup (fun i ↦ MeasurableSpace.generateFrom {A i}) Filter.atTop`.
- `Papers.arxiv_2609_05048.indep_prefix_eventTailField`: independence of any prefix `σ`-algebra
  `σ(A₀, ..., Aₘ)` from `eventTailField A n`.
- `Papers.arxiv_2609_05048.measure_eq_zero_or_one_of_measurableSet_eventTailField`: every event in
  `eventTailField A n` of a mutually independent sequence has measure `0` or `1`.

## Source correspondence

- `arXiv:2609.05048v1`, Section 1:
  - Eq. (1): `Papers.arxiv_2609_05048.IsFiniteChoiceIndep`,
    `Papers.arxiv_2609_05048.isFiniteChoiceIndep_def`,
    `Papers.arxiv_2609_05048.isFiniteChoiceIndep_iff`,
    `Papers.arxiv_2609_05048.isFiniteChoiceIndep_iff_iIndepSet`.
  - Definition 1.1 (Eq. (2)): `Papers.arxiv_2609_05048.tailGenSigma`,
    `Papers.arxiv_2609_05048.tailGenSigma_def`, `Papers.arxiv_2609_05048.eventTailField`,
    `Papers.arxiv_2609_05048.eventTailField_def`,
    `Papers.arxiv_2609_05048.measurableSet_eventTailField_iff`,
    `Papers.arxiv_2609_05048.eventTailField_eq_limsup`,
    `Papers.arxiv_2609_05048.eventTailField_eq_zero`.
  - Theorem 1:
    `Papers.arxiv_2609_05048.measure_eq_zero_or_one_of_measurableSet_eventTailField`,
    `Papers.arxiv_2609_05048.measureReal_eq_zero_or_one_of_measurableSet_eventTailField`.
-/

public section

open Filter MeasurableSpace MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2609_05048

section FiniteChoiceIndep

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : ι → Set Ω}

/-- Mutual independence of a family of measurable events `A : ι → Set Ω` with respect to a measure
`μ`, defined by product factorization of intersections over all finite injective choices
`α : Fin j ↪ ι` with `1 ≤ j`. -/
def IsFiniteChoiceIndep (μ : Measure Ω) (A : ι → Set Ω) : Prop :=
  (∀ i, MeasurableSet (A i)) ∧
    ∀ {j : ℕ}, 1 ≤ j → ∀ α : Fin j ↪ ι,
      μ (⋂ r, A (α r)) = ∏ r, μ (A (α r))

/-- Definitional equality unfolding `Papers.arxiv_2609_05048.IsFiniteChoiceIndep`. -/
lemma isFiniteChoiceIndep_def (μ : Measure Ω) (A : ι → Set Ω) :
    IsFiniteChoiceIndep μ A =
      ((∀ i, MeasurableSet (A i)) ∧
        ∀ {j : ℕ}, 1 ≤ j → ∀ α : Fin j ↪ ι,
          μ (⋂ r, A (α r)) = ∏ r, μ (A (α r))) := by
  rfl

/-- Logical characterization of `Papers.arxiv_2609_05048.IsFiniteChoiceIndep`. -/
@[simp, grind =]
lemma isFiniteChoiceIndep_iff {μ : Measure Ω} {A : ι → Set Ω} :
    IsFiniteChoiceIndep μ A ↔
      (∀ i, MeasurableSet (A i)) ∧
        ∀ {j : ℕ}, 1 ≤ j → ∀ α : Fin j ↪ ι,
          μ (⋂ r, A (α r)) = ∏ r, μ (A (α r)) := by
  rfl

/-- Every event in a `Papers.arxiv_2609_05048.IsFiniteChoiceIndep` family is measurable. -/
lemma IsFiniteChoiceIndep.measurableSet (hA : IsFiniteChoiceIndep μ A) (i : ι) :
    MeasurableSet (A i) :=
  hA.1 i

/-- Product factorization along any nonempty finite injective selection `α : Fin j ↪ ι`. -/
lemma IsFiniteChoiceIndep.meas_iInter_emb (hA : IsFiniteChoiceIndep μ A)
    {j : ℕ} (hj : 1 ≤ j) (α : Fin j ↪ ι) :
    μ (⋂ r, A (α r)) = ∏ r, μ (A (α r)) :=
  hA.2 hj α

/-- Product factorization over any nonempty finite subset `s : Finset ι`. -/
lemma IsFiniteChoiceIndep.meas_biInter_nonempty (hA : IsFiniteChoiceIndep μ A)
    {s : Finset ι} (hs : s.Nonempty) :
    μ (⋂ i ∈ s, A i) = ∏ i ∈ s, μ (A i) := by
  classical
  let e : s ≃ Fin s.card := s.equivFin
  let α : Fin s.card ↪ ι :=
    ⟨fun r ↦ (e.symm r).1, fun r₁ r₂ h ↦ e.symm.injective (Subtype.ext h)⟩
  have hα : ∀ x : s, α (e x) = x.1 := fun x ↦
    congrArg Subtype.val (e.symm_apply_apply x)
  have hinter : (⋂ i ∈ s, A i) = ⋂ r, A (α r) := by
    ext ω
    simp only [mem_iInter]
    refine ⟨fun h r ↦ h _ (e.symm r).2, fun h i hi ↦ ?_⟩
    simpa [hα ⟨i, hi⟩] using h (e ⟨i, hi⟩)
  have hprod : (∏ i ∈ s, μ (A i)) = ∏ r, μ (A (α r)) := by
    rw [← Finset.prod_coe_sort s (fun i ↦ μ (A i))]
    exact Fintype.prod_equiv e (fun x ↦ μ (A x.1)) (fun r ↦ μ (A (α r)))
      fun x ↦ by simp [hα x]
  rw [hinter, hprod]
  exact hA.meas_iInter_emb hs.card_pos α

/-- Product factorization over any finite subset `s : Finset ι` on a probability space. -/
lemma IsFiniteChoiceIndep.meas_biInter [IsProbabilityMeasure μ]
    (hA : IsFiniteChoiceIndep μ A) (s : Finset ι) :
    μ (⋂ i ∈ s, A i) = ∏ i ∈ s, μ (A i) := by
  by_cases hs : s.Nonempty
  · exact hA.meas_biInter_nonempty hs
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

/-- On a probability space, finite-choice event independence
`Papers.arxiv_2609_05048.IsFiniteChoiceIndep` is equivalent to `ProbabilityTheory.iIndepSet`
paired with event measurability. -/
theorem isFiniteChoiceIndep_iff_iIndepSet [IsProbabilityMeasure μ] :
    IsFiniteChoiceIndep μ A ↔ (∀ i, MeasurableSet (A i)) ∧ iIndepSet A μ := by
  refine ⟨fun hA ↦ ⟨hA.measurableSet, ?_⟩, fun ⟨hm, hi⟩ ↦ ⟨hm, fun {j} _ α ↦ ?_⟩⟩
  · exact (iIndepSet_iff_meas_biInter hA.measurableSet).mpr hA.meas_biInter
  · have hm_comp : ∀ r : Fin j, MeasurableSet (A (α r)) := fun r ↦ hm (α r)
    have hcomp : iIndepSet (fun r ↦ A (α r)) μ := hi.precomp α.injective
    simpa using (iIndepSet_iff_meas_biInter hm_comp).mp hcomp Finset.univ

/-- A `Papers.arxiv_2609_05048.IsFiniteChoiceIndep` family on a probability space satisfies
`ProbabilityTheory.iIndepSet`. -/
lemma IsFiniteChoiceIndep.iIndepSet [IsProbabilityMeasure μ]
    (hA : IsFiniteChoiceIndep μ A) : iIndepSet A μ :=
  (isFiniteChoiceIndep_iff_iIndepSet.mp hA).2

/-- Preservation of `Papers.arxiv_2609_05048.IsFiniteChoiceIndep` under injective reindexing. -/
lemma IsFiniteChoiceIndep.comp_injective (hA : IsFiniteChoiceIndep μ A)
    {κ : Type*} {φ : κ → ι} (hφ : Function.Injective φ) :
    IsFiniteChoiceIndep μ (fun k ↦ A (φ k)) :=
  ⟨fun k ↦ hA.measurableSet (φ k),
    fun {_} hj α ↦ hA.meas_iInter_emb hj (α.trans ⟨φ, hφ⟩)⟩

/-- Bijective reindexing invariance of `Papers.arxiv_2609_05048.IsFiniteChoiceIndep`. -/
lemma isFiniteChoiceIndep_comp_equiv {κ : Type*} (e : κ ≃ ι) :
    IsFiniteChoiceIndep μ (fun k ↦ A (e k)) ↔ IsFiniteChoiceIndep μ A :=
  ⟨fun h ↦ by
    simpa only [Equiv.apply_symm_apply] using h.comp_injective e.symm.injective,
    fun h ↦ h.comp_injective e.injective⟩

/-- Sub-`σ`-algebras generated by disjoint subcollections of a `IsFiniteChoiceIndep` family are
independent. -/
theorem IsFiniteChoiceIndep.indep_generateFrom_of_disjoint [IsProbabilityMeasure μ]
    (hA : IsFiniteChoiceIndep μ A) (S T : Set ι) (hST : Disjoint S T) :
    Indep (MeasurableSpace.generateFrom {t | ∃ i ∈ S, A i = t})
      (MeasurableSpace.generateFrom {t | ∃ i ∈ T, A i = t}) μ :=
  hA.iIndepSet.indep_generateFrom_of_disjoint hA.measurableSet S T hST

end FiniteChoiceIndep

section TailField

variable {Ω : Type*}

/-- The tail generating `σ`-algebra `σ(A_{k+1}, A_{k+2}, ...)` for a sequence of sets
`A : ℕ → Set Ω`. -/
@[instance_reducible]
def tailGenSigma (A : ℕ → Set Ω) (k : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom {s | ∃ i, k + 1 ≤ i ∧ A i = s}

/-- Definitional equality unfolding `Papers.arxiv_2609_05048.tailGenSigma`. -/
lemma tailGenSigma_def (A : ℕ → Set Ω) (k : ℕ) :
    tailGenSigma A k = MeasurableSpace.generateFrom {s | ∃ i, k + 1 ≤ i ∧ A i = s} := by
  rfl

/-- `tailGenSigma A k` equals the supremum `⨆ i ≥ k + 1, generateFrom {A i}` in
`CompleteLattice (MeasurableSpace Ω)`. -/
lemma tailGenSigma_eq_iSup (A : ℕ → Set Ω) (k : ℕ) :
    tailGenSigma A k = ⨆ (i : ℕ) (_ : k + 1 ≤ i), MeasurableSpace.generateFrom {A i} := by
  refine le_antisymm ?_ ?_
  · rw [tailGenSigma_def]
    refine MeasurableSpace.generateFrom_le ?_
    rintro s ⟨i, hi, rfl⟩
    have hle : MeasurableSpace.generateFrom {A i} ≤
        ⨆ (j : ℕ) (_ : k + 1 ≤ j), MeasurableSpace.generateFrom {A j} :=
      le_iSup₂ (f := fun j (_ : k + 1 ≤ j) ↦ MeasurableSpace.generateFrom {A j}) i hi
    exact hle (A i) (MeasurableSpace.measurableSet_generateFrom (mem_singleton _))
  · refine iSup₂_le fun i hi ↦ MeasurableSpace.generateFrom_le ?_
    rintro s rfl
    rw [tailGenSigma_def]
    exact MeasurableSpace.measurableSet_generateFrom ⟨i, hi, rfl⟩

/-- `tailGenSigma A` is antitone in the starting index. -/
lemma tailGenSigma_antitone (A : ℕ → Set Ω) : Antitone (tailGenSigma A) := by
  intro m n hmn
  rw [tailGenSigma_def, tailGenSigma_def]
  exact MeasurableSpace.generateFrom_mono fun s ⟨i, hi, hsi⟩ ↦
    ⟨i, le_trans (Nat.add_le_add_right hmn 1) hi, hsi⟩

/-- If every `A i` is measurable in `mΩ`, then every `tailGenSigma A k` is bounded by `mΩ`. -/
lemma tailGenSigma_le [mΩ : MeasurableSpace Ω] {A : ℕ → Set Ω}
    (hA : ∀ i, MeasurableSet[mΩ] (A i)) (k : ℕ) :
    tailGenSigma A k ≤ mΩ := by
  rw [tailGenSigma_def]
  exact MeasurableSpace.generateFrom_le fun s ⟨i, _, hsi⟩ ↦ hsi ▸ hA i

/-- The tail `σ`-algebra `τ = ⨅ k ≥ n, σ(A_{k+1}, A_{k+2}, ...)` of a sequence of sets
`A : ℕ → Set Ω`. -/
@[instance_reducible]
def eventTailField (A : ℕ → Set Ω) (n : ℕ) : MeasurableSpace Ω :=
  ⨅ (k : ℕ) (_ : n ≤ k), tailGenSigma A k

/-- Definitional equality unfolding `Papers.arxiv_2609_05048.eventTailField`. -/
lemma eventTailField_def (A : ℕ → Set Ω) (n : ℕ) :
    eventTailField A n = ⨅ (k : ℕ) (_ : n ≤ k), tailGenSigma A k := by
  rfl

/-- Membership characterization for `Papers.arxiv_2609_05048.eventTailField`. -/
lemma measurableSet_eventTailField_iff (A : ℕ → Set Ω) (n : ℕ) (E : Set Ω) :
    MeasurableSet[eventTailField A n] E ↔ ∀ k, n ≤ k → MeasurableSet[tailGenSigma A k] E := by
  rw [eventTailField_def]
  simp only [MeasurableSpace.measurableSet_iInf]

/-- `eventTailField A n` coincides with `Filter.limsup (fun i ↦ generateFrom {A i}) atTop` in
`CompleteLattice (MeasurableSpace Ω)`, independently of the threshold `n`. -/
theorem eventTailField_eq_limsup (A : ℕ → Set Ω) (n : ℕ) :
    eventTailField A n =
      Filter.limsup (fun i ↦ MeasurableSpace.generateFrom {A i}) Filter.atTop := by
  rw [eventTailField_def, Filter.limsup_eq_iInf_iSup_of_nat]
  simp_rw [tailGenSigma_eq_iSup]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun m ↦ ?_
    refine iInf₂_le_of_le (max n m) (le_max_left n m) ?_
    exact iSup₂_mono' fun i hi ↦ ⟨i, by omega, le_rfl⟩
  · refine le_iInf₂ fun k _ ↦ iInf_le_of_le (k + 1) le_rfl

/-- `eventTailField A n` is independent of the starting threshold `n`. -/
lemma eventTailField_eq_zero (A : ℕ → Set Ω) (n : ℕ) :
    eventTailField A n = eventTailField A 0 := by
  rw [eventTailField_eq_limsup, eventTailField_eq_limsup]

/-- If every `A i` is measurable in `mΩ`, then `eventTailField A n ≤ mΩ`. -/
lemma eventTailField_le [mΩ : MeasurableSpace Ω] {A : ℕ → Set Ω}
    (hA : ∀ i, MeasurableSet[mΩ] (A i)) (n : ℕ) :
    eventTailField A n ≤ mΩ := by
  rw [eventTailField_def]
  exact iInf₂_le_of_le n le_rfl (tailGenSigma_le hA n)

/-- The event `Filter.limsup A Filter.atTop` (infinitely many `A i` occur) is measurable with
respect to `eventTailField A n`. -/
theorem measurableSet_eventTailField_limsup (A : ℕ → Set Ω) (n : ℕ) :
    MeasurableSet[eventTailField A n] (Filter.limsup A Filter.atTop) := by
  rw [measurableSet_eventTailField_iff]
  intro k _
  let t : Set Ω := ⋂ m : ℕ, ⋂ (_ : k + 1 ≤ m), ⋃ i : ℕ, ⋃ (_ : m ≤ i), A i
  have ht_eq : Filter.limsup A Filter.atTop = t := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    ext ω
    simp only [iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion, exists_prop, t]
    refine ⟨fun h m _ ↦ h m, fun h m ↦ ?_⟩
    obtain ⟨i, him, hi⟩ := h (max m (k + 1)) (le_max_right m (k + 1))
    exact ⟨i, le_trans (le_max_left m (k + 1)) him, hi⟩
  rw [ht_eq]
  let : MeasurableSpace Ω := tailGenSigma A k
  refine MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun hm ↦ ?_
  refine MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun hi ↦ ?_
  rw [tailGenSigma_def]
  exact MeasurableSpace.measurableSet_generateFrom ⟨i, hm.trans hi, rfl⟩

/-- Any prefix `σ`-algebra `σ(A₀, ..., Aₘ)` is independent of the tail field `eventTailField A n`
whenever `A` is finite-choice independent. -/
theorem indep_prefix_eventTailField [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : ℕ → Set Ω} (hA : IsFiniteChoiceIndep μ A) (m n : ℕ) :
    Indep (MeasurableSpace.generateFrom {s | ∃ i ≤ m, A i = s})
      (eventTailField A n) μ := by
  have hdisj : Disjoint (Set.Iic m) (Set.Ici (max n m + 1)) := by
    rw [Set.disjoint_iff]
    intro i ⟨hi1, hi2⟩
    have h1 : i ≤ m := hi1
    have h2 : max n m + 1 ≤ i := hi2
    omega
  have hind := hA.indep_generateFrom_of_disjoint (Set.Iic m) (Set.Ici (max n m + 1)) hdisj
  refine indep_of_indep_of_le_right hind ?_
  rw [eventTailField_def]
  refine iInf₂_le_of_le (max n m) (le_max_left n m) ?_
  rw [tailGenSigma_def]
  exact MeasurableSpace.generateFrom_mono fun s ⟨i, hi, hsi⟩ ↦ ⟨i, hi, hsi⟩

/-- The tail field `eventTailField A n` of a finite-choice independent sequence is independent
of itself. -/
theorem indep_self_eventTailField [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : ℕ → Set Ω} (hA : IsFiniteChoiceIndep μ A) (n : ℕ) :
    Indep (eventTailField A n) (eventTailField A n) μ := by
  rw [eventTailField_eq_limsup]
  exact indep_limsup_atTop_self
    (fun i ↦ MeasurableSpace.generateFrom_le fun s hs ↦ hs ▸ hA.measurableSet i)
    (iIndepSet_iff_iIndep A μ |>.mp hA.iIndepSet)

end TailField

section KolmogorovZeroOne

/-- **Kolmogorov's 0-1 law** for `Papers.arxiv_2609_05048.eventTailField`: if `A : ℕ → Set Ω` is a
sequence of finite-choice independent measurable events on a probability space `(Ω, μ)`, then every
event `E` in `eventTailField A n` has measure `0` or `1`. -/
theorem measure_eq_zero_or_one_of_measurableSet_eventTailField
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : ℕ → Set Ω} (hA : IsFiniteChoiceIndep μ A) {n : ℕ}
    {E : Set Ω} (hE : MeasurableSet[eventTailField A n] E) :
    μ E = 0 ∨ μ E = 1 := by
  rw [eventTailField_eq_limsup] at hE
  exact measure_zero_or_one_of_measurableSet_limsup_atTop
    (fun i ↦ MeasurableSpace.generateFrom_le fun s hs ↦ hs ▸ hA.measurableSet i)
    (iIndepSet_iff_iIndep A μ |>.mp hA.iIndepSet) hE

/-- Real-measure form of Kolmogorov's 0-1 law for `Papers.arxiv_2609_05048.eventTailField`: every
event `E` in `eventTailField A n` of a finite-choice independent sequence satisfies
`μ.real E = 0 ∨ μ.real E = 1`. -/
theorem measureReal_eq_zero_or_one_of_measurableSet_eventTailField
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : ℕ → Set Ω} (hA : IsFiniteChoiceIndep μ A) {n : ℕ}
    {E : Set Ω} (hE : MeasurableSet[eventTailField A n] E) :
    μ.real E = 0 ∨ μ.real E = 1 := by
  rcases measure_eq_zero_or_one_of_measurableSet_eventTailField hA hE with h0 | h1
  · left
    simp [measureReal_def, h0]
  · right
    simp [measureReal_def, h1]

end KolmogorovZeroOne

end Papers.arxiv_2609_05048
