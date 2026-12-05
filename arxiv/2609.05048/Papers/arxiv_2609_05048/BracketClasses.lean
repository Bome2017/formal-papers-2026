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

public import Papers.arxiv_2609_05048.TailEvents

/-!
# Independence Relation and Bracket Classes

This module formalizes the independence relation `R`, bracket classes `[A]`, and general
equivalence-class partition results of A. Deshpande's article *Kolmogorov's 0-1 law as false-truth
law* (*Sankhya*, 2026, DOI `10.1007/s13171-026-00445-w`, `arXiv:2609.05048v1`):

- `Papers.arxiv_2609_05048.indepEventRel` and `Papers.arxiv_2609_05048.indepEventSet`: the binary
  relation `R` on measurable events defined by `μ (A ∩ B) = μ A * μ B`.
- `Papers.arxiv_2609_05048.symmetric_indepEventRel`, `Papers.arxiv_2609_05048.indepEventRel_comm`,
  and `Papers.arxiv_2609_05048.mem_indepEventSet_comm`: unconditional symmetry of `R`.
- `Papers.arxiv_2609_05048.indepEventRel_of_isFiniteChoiceIndep`,
  `Papers.arxiv_2609_05048.indepEventSet_pairs_of_three_indep`, and exact transitivity
  characterizations (`Papers.arxiv_2609_05048.transitive_indepEventRel_iff`,
  `Papers.arxiv_2609_05048.transitive_on_range_indepEventRel_iff`,
  `Papers.arxiv_2609_05048.forall_measure_zero_or_one_of_pairwise_distinct_indepEventRel`):
  separating the valid pairwise-independence conclusion for mutually independent triples from
  global transitivity of `R`, which holds on a probability space (or even on the range of an
  independent family) if and only if every relevant event has probability `0` or `1` (explicit
  Bernoulli counterexamples are proved in `Papers.arxiv_2609_05048.BernoulliWitnesses`; see
  `Papers/arxiv_2609_05048/README.md`).
- `Papers.arxiv_2609_05048.bracketClass` and `Papers.arxiv_2609_05048.eventBracketClass`: the
  bracket class `[a] = {x ∈ F | x R a}`, together with its absorption lemma
  `Papers.arxiv_2609_05048.bracketClass_eq_of_mem` and dichotomy
  `Papers.arxiv_2609_05048.bracketClass_eq_or_inter_empty` (`[a] = [b] ∨ [a] ∩ [b] = ∅`).

## Main declarations

- `Papers.arxiv_2609_05048.indepEventRel`: pairwise event independence relation on `Set Ω`.
- `Papers.arxiv_2609_05048.indepEventSet`: pair-set representation `R ⊆ F × F`.
- `Papers.arxiv_2609_05048.symmetric_indepEventRel`: symmetry of `indepEventRel μ`.
- `Papers.arxiv_2609_05048.indepEventRel_of_isFiniteChoiceIndep`: distinct events in a
  finite-choice independent family are `indepEventRel`-related.
- `Papers.arxiv_2609_05048.indepEventSet_pairs_of_three_indep`: mutually independent triples yield
  pairs in `indepEventSet μ`.
- `Papers.arxiv_2609_05048.transitive_indepEventRel_iff`: `IsTrans (Set Ω) (indepEventRel μ)` holds
  iff every measurable event has measure `0` or `1`.
- `Papers.arxiv_2609_05048.transitive_on_range_indepEventRel_iff`: transitivity restricted to the
  range of an independent family holds iff every event in the family has measure `0` or `1`.
- `Papers.arxiv_2609_05048.bracketClass`: general bracket class `{x ∈ F | R x a}`.
- `Papers.arxiv_2609_05048.eventBracketClass`: event bracket class on `{E | MeasurableSet E}`.
- `Papers.arxiv_2609_05048.bracketClass_eq_of_mem`: `a ∈ [b] → [a] = [b]` for symmetric transitive
  `R`.
- `Papers.arxiv_2609_05048.bracketClass_eq_or_inter_empty`: `[a] = [b] ∨ [a] ∩ [b] = ∅` for
  symmetric transitive `R`.

## Source correspondence

- `arXiv:2609.05048v1`, Section 3:
  - Definition 3.1: `Papers.arxiv_2609_05048.indepEventRel`,
    `Papers.arxiv_2609_05048.indepEventRel_def`, `Papers.arxiv_2609_05048.indepEventRel_iff`,
    `Papers.arxiv_2609_05048.indepEventSet`, `Papers.arxiv_2609_05048.indepEventSet_def`,
    `Papers.arxiv_2609_05048.mem_indepEventSet_iff`.
  - Lemma 1: `Papers.arxiv_2609_05048.symmetric_indepEventRel`,
    `Papers.arxiv_2609_05048.indepEventRel_comm`, `Papers.arxiv_2609_05048.mem_indepEventSet_comm`.
  - Lemma 2 and Remark (repaired):
    `Papers.arxiv_2609_05048.indepEventRel_of_isFiniteChoiceIndep`,
    `Papers.arxiv_2609_05048.indepEventSet_pairs_of_three_indep`,
    `Papers.arxiv_2609_05048.indepEventRel_self_of_transitive_on`,
    `Papers.arxiv_2609_05048.transitive_indepEventRel_iff`,
    `Papers.arxiv_2609_05048.transitive_on_range_indepEventRel_iff`,
    `Papers.arxiv_2609_05048.forall_measure_zero_or_one_of_pairwise_distinct_indepEventRel`.
  - Definition 3.2 (Eq. (3)): `Papers.arxiv_2609_05048.bracketClass`,
    `Papers.arxiv_2609_05048.bracketClass_def`, `Papers.arxiv_2609_05048.mem_bracketClass_iff`,
    `Papers.arxiv_2609_05048.eventBracketClass`, `Papers.arxiv_2609_05048.eventBracketClass_def`,
    `Papers.arxiv_2609_05048.mem_eventBracketClass_iff`.
  - Lemma 3: `Papers.arxiv_2609_05048.bracketClass_eq_of_mem`,
    `Papers.arxiv_2609_05048.bracketClass_eq_of_mem_on`,
    `Papers.arxiv_2609_05048.eventBracketClass_eq_of_mem`.
  - Theorem 2: `Papers.arxiv_2609_05048.bracketClass_eq_or_inter_empty`,
    `Papers.arxiv_2609_05048.bracketClass_eq_or_disjoint`,
    `Papers.arxiv_2609_05048.bracketClass_eq_or_inter_empty_on`,
    `Papers.arxiv_2609_05048.eventBracketClass_eq_or_inter_empty`.
-/

public section

open MeasurableSpace MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2609_05048

section IndependenceRelation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The independence relation between sets `A, B : Set Ω` with respect to `μ`: both `A` and `B`
are measurable and `μ (A ∩ B) = μ A * μ B`. -/
def indepEventRel (μ : Measure Ω) (A B : Set Ω) : Prop :=
  MeasurableSet A ∧ MeasurableSet B ∧ μ (A ∩ B) = μ A * μ B

/-- Definitional equality unfolding `Papers.arxiv_2609_05048.indepEventRel`. -/
lemma indepEventRel_def (μ : Measure Ω) (A B : Set Ω) :
    indepEventRel μ A B = (MeasurableSet A ∧ MeasurableSet B ∧ μ (A ∩ B) = μ A * μ B) := by
  rfl

/-- Logical equivalence characterizing `Papers.arxiv_2609_05048.indepEventRel`. -/
@[simp, grind =]
lemma indepEventRel_iff {μ : Measure Ω} {A B : Set Ω} :
    indepEventRel μ A B ↔ MeasurableSet A ∧ MeasurableSet B ∧ μ (A ∩ B) = μ A * μ B := by
  rfl

/-- Left measurability projection of `Papers.arxiv_2609_05048.indepEventRel`. -/
lemma indepEventRel.measurableSet_left {μ : Measure Ω} {A B : Set Ω}
    (h : indepEventRel μ A B) : MeasurableSet A :=
  h.1

/-- Right measurability projection of `Papers.arxiv_2609_05048.indepEventRel`. -/
lemma indepEventRel.measurableSet_right {μ : Measure Ω} {A B : Set Ω}
    (h : indepEventRel μ A B) : MeasurableSet B :=
  h.2.1

/-- Measure factorization projection of `Papers.arxiv_2609_05048.indepEventRel`. -/
lemma indepEventRel.measure_inter_eq_mul {μ : Measure Ω} {A B : Set Ω}
    (h : indepEventRel μ A B) : μ (A ∩ B) = μ A * μ B :=
  h.2.2

/-- The subset `R ⊆ F × F` of pairs of measurable events satisfying
`Papers.arxiv_2609_05048.indepEventRel`. -/
def indepEventSet (μ : Measure Ω) : Set (Set Ω × Set Ω) :=
  {p | indepEventRel μ p.1 p.2}

/-- Definitional equality unfolding `Papers.arxiv_2609_05048.indepEventSet`. -/
lemma indepEventSet_def (μ : Measure Ω) :
    indepEventSet μ = {p | indepEventRel μ p.1 p.2} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2609_05048.indepEventSet`. -/
@[simp, grind =]
lemma mem_indepEventSet_iff {μ : Measure Ω} {p : Set Ω × Set Ω} :
    p ∈ indepEventSet μ ↔ indepEventRel μ p.1 p.2 := by
  rfl

/-- Every pair in `Papers.arxiv_2609_05048.indepEventSet` consists of two measurable sets. -/
lemma indepEventSet_subset_measurable {μ : Measure Ω} :
    indepEventSet μ ⊆ {A | MeasurableSet A} ×ˢ {B | MeasurableSet B} := by
  rintro ⟨A, B⟩ h
  rw [mem_indepEventSet_iff] at h
  exact ⟨h.measurableSet_left, h.measurableSet_right⟩

/-- Equivalence between `Papers.arxiv_2609_05048.indepEventRel` and Mathlib's
`ProbabilityTheory.IndepSet` for measurable events under `[IsZeroOrProbabilityMeasure μ]`. -/
theorem indepEventRel_iff_indepSet {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ]
    {A B : Set Ω} :
    indepEventRel μ A B ↔ MeasurableSet A ∧ MeasurableSet B ∧ IndepSet A B μ :=
  ⟨fun h ↦ ⟨h.1, h.2.1, (indepSet_iff_measure_inter_eq_mul h.1 h.2.1 μ).mpr h.2.2⟩,
    fun ⟨hA, hB, hAB⟩ ↦ ⟨hA, hB, hAB.measure_inter_eq_mul⟩⟩

/-- Any measurable set `A` stands in `indepEventRel μ` to `∅`. -/
lemma indepEventRel_empty_right {μ : Measure Ω} {A : Set Ω} (hA : MeasurableSet A) :
    indepEventRel μ A ∅ :=
  ⟨hA, MeasurableSet.empty, by simp⟩

/-- `∅` stands in `indepEventRel μ` to any measurable set `B`. -/
lemma indepEventRel_empty_left {μ : Measure Ω} {B : Set Ω} (hB : MeasurableSet B) :
    indepEventRel μ ∅ B :=
  ⟨MeasurableSet.empty, hB, by simp⟩

/-- Any measurable set `A` stands in `indepEventRel μ` to `Set.univ` on a probability space. -/
lemma indepEventRel_univ_right {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Set Ω}
    (hA : MeasurableSet A) : indepEventRel μ A univ :=
  ⟨hA, MeasurableSet.univ, by simp⟩

/-- `Set.univ` stands in `indepEventRel μ` to any measurable set `B` on a probability space. -/
lemma indepEventRel_univ_left {μ : Measure Ω} [IsProbabilityMeasure μ] {B : Set Ω}
    (hB : MeasurableSet B) : indepEventRel μ univ B :=
  ⟨MeasurableSet.univ, hB, by simp⟩

/-- A measurable event `E` on a finite measure space satisfies `indepEventRel μ E E` if and only
if `μ E = 0 ∨ μ E = 1`. -/
theorem indepEventRel_self_iff {μ : Measure Ω} [IsFiniteMeasure μ] {E : Set Ω}
    (hE : MeasurableSet E) :
    indepEventRel μ E E ↔ μ E = 0 ∨ μ E = 1 := by
  refine ⟨fun h ↦ ?_, fun h01 ↦ ⟨hE, hE, ?_⟩⟩
  · have hmul : μ E = μ E * μ E := by simpa [Set.inter_self] using h.2.2
    by_cases h0 : μ E = 0
    · exact Or.inl h0
    · right
      have htop : μ E ≠ ⊤ := measure_ne_top μ E
      have hmul' : 1 * μ E = μ E * μ E := by simpa using hmul
      exact ((ENNReal.mul_left_inj h0 htop).mp hmul').symm
  · rcases h01 with h0 | h1
    · simp [h0]
    · simp [h1]

/-- On a probability space, a measurable event `E` is `indepEventRel`-related to its complement
`Eᶜ` if and only if `μ E = 0 ∨ μ E = 1`. -/
theorem indepEventRel_self_compl_iff {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Set Ω}
    (hE : MeasurableSet E) :
    indepEventRel μ E Eᶜ ↔ μ E = 0 ∨ μ E = 1 := by
  rw [indepEventRel_iff]
  have hsum : μ E + μ Eᶜ = 1 := by
    rw [← measure_union disjoint_compl_right hE.compl, Set.union_compl_self, measure_univ]
  have hc0 : μ Eᶜ = 0 ↔ μ E = 1 := by
    refine ⟨fun hc ↦ ?_, fun h1 ↦ ?_⟩
    · simpa [hc] using hsum
    · simpa [h1] using hsum
  rw [Set.inter_compl_self, measure_empty, eq_comm, mul_eq_zero, hc0]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hE, hE.compl, h⟩⟩

/-- Any measurable null event `A` (`μ A = 0`) is `indepEventRel`-related to every measurable
event `B`. -/
lemma indepEventRel_of_measure_eq_zero {μ : Measure Ω} {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (h0 : μ A = 0) :
    indepEventRel μ A B :=
  ⟨hA, hB, by rw [measure_mono_null Set.inter_subset_left h0, h0, zero_mul]⟩

/-- On a probability space, any measurable full-measure event `B` (`μ B = 1`) is
`indepEventRel`-related to every measurable event `A`. -/
lemma indepEventRel_of_measure_eq_one {μ : Measure Ω} [IsProbabilityMeasure μ] {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (h1 : μ B = 1) :
    indepEventRel μ A B := by
  refine ⟨hA, hB, ?_⟩
  have hBc : μ Bᶜ = 0 := by
    have hsum : μ B + μ Bᶜ = 1 := by
      rw [← measure_union disjoint_compl_right hB.compl, Set.union_compl_self, measure_univ]
    simpa [h1] using hsum
  have hdiff : μ (A \ B) = 0 := measure_mono_null (Set.sdiff_subset_compl A B) hBc
  have hadd := measure_inter_add_sdiff (μ := μ) A hB
  rw [hdiff, add_zero] at hadd
  rw [hadd, h1, mul_one]

/-- **Symmetry of the independence relation**: `indepEventRel μ` is unconditionally symmetric on
any measurable space and measure. -/
theorem symmetric_indepEventRel (μ : Measure Ω) : Std.Symm (indepEventRel μ) :=
  ⟨fun _ _ ⟨hA, hB, h⟩ ↦ ⟨hB, hA, by rw [Set.inter_comm, h, mul_comm]⟩⟩

/-- Commutativity equivalence for `Papers.arxiv_2609_05048.indepEventRel`. -/
lemma indepEventRel_comm {μ : Measure Ω} {A B : Set Ω} :
    indepEventRel μ A B ↔ indepEventRel μ B A :=
  ⟨fun h ↦ (symmetric_indepEventRel μ).symm _ _ h,
    fun h ↦ (symmetric_indepEventRel μ).symm _ _ h⟩

/-- Commutativity equivalence for membership in `Papers.arxiv_2609_05048.indepEventSet`. -/
lemma mem_indepEventSet_comm {μ : Measure Ω} {A B : Set Ω} :
    (A, B) ∈ indepEventSet μ ↔ (B, A) ∈ indepEventSet μ :=
  indepEventRel_comm

/-- Distinct members `A i`, `A j` of a finite-choice independent family satisfy
`indepEventRel μ (A i) (A j)`. -/
theorem indepEventRel_of_isFiniteChoiceIndep {ι : Type*} {μ : Measure Ω} {A : ι → Set Ω}
    (hA : IsFiniteChoiceIndep μ A) {i j : ι} (hij : i ≠ j) :
    indepEventRel μ (A i) (A j) := by
  refine ⟨hA.measurableSet i, hA.measurableSet j, ?_⟩
  let α : Fin 2 ↪ ι :=
    ⟨![i, j], by
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact False.elim (hij hab)
      · exact False.elim (hij hab.symm)
      · rfl⟩
  have h0 : α 0 = i := rfl
  have h1 : α 1 = j := rfl
  have h2 := hA.meas_iInter_emb (by decide : 1 ≤ 2) α
  have hinter : (⋂ r : Fin 2, A (α r)) = A i ∩ A j := by
    ext ω
    simp [Fin.forall_fin_two, h0, h1]
  rw [hinter, Fin.prod_univ_two, h0, h1] at h2
  exact h2

/-- Any triple `A, B, C` that is mutually independent in the sense of
`Papers.arxiv_2609_05048.IsFiniteChoiceIndep` contributes the pairs `(A, B)`, `(B, C)`, and
`(A, C)` to `Papers.arxiv_2609_05048.indepEventSet μ`. -/
theorem indepEventSet_pairs_of_three_indep {μ : Measure Ω} {A B C : Set Ω}
    (h : IsFiniteChoiceIndep μ ![A, B, C]) :
    (A, B) ∈ indepEventSet μ ∧ (B, C) ∈ indepEventSet μ ∧ (A, C) ∈ indepEventSet μ :=
  ⟨indepEventRel_of_isFiniteChoiceIndep h (by decide : (0 : Fin 3) ≠ 1),
    indepEventRel_of_isFiniteChoiceIndep h (by decide : (1 : Fin 3) ≠ 2),
    indepEventRel_of_isFiniteChoiceIndep h (by decide : (0 : Fin 3) ≠ 2)⟩

/-- If `indepEventRel μ` is transitive on a collection `C` of measurable sets containing `∅`,
then every `E ∈ C` is `indepEventRel`-related to itself. -/
theorem indepEventRel_self_of_transitive_on {μ : Measure Ω} {C : Set (Set Ω)}
    (hC : ∀ E ∈ C, MeasurableSet E) (h0 : ∅ ∈ C)
    (hTrans : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C,
      indepEventRel μ a b → indepEventRel μ b c → indepEventRel μ a c)
    {E : Set Ω} (hE : E ∈ C) :
    indepEventRel μ E E :=
  hTrans E hE ∅ h0 E hE
    (indepEventRel_empty_right (hC E hE))
    (indepEventRel_empty_left (hC E hE))

/-- **Exact transitivity criterion on a probability space**: `indepEventRel μ` is transitive across
all sets if and only if every measurable set has probability `0` or `1`. -/
theorem transitive_indepEventRel_iff {μ : Measure Ω} [IsProbabilityMeasure μ] :
    IsTrans (Set Ω) (indepEventRel μ) ↔ ∀ E : Set Ω, MeasurableSet E → μ E = 0 ∨ μ E = 1 := by
  refine ⟨fun hTrans E hE ↦ ?_, fun h01 ↦ ⟨fun A B C hAB hBC ↦ ?_⟩⟩
  · have hEE : indepEventRel μ E E :=
      hTrans.trans _ _ _ (indepEventRel_empty_right hE) (indepEventRel_empty_left hE)
    exact (indepEventRel_self_iff hE).mp hEE
  · refine ⟨hAB.1, hBC.2.1, ?_⟩
    rcases h01 A hAB.1 with hA0 | hA1
    · rw [measure_mono_null Set.inter_subset_left hA0, hA0, zero_mul]
    · have hc : indepEventRel μ C A := indepEventRel_of_measure_eq_one hBC.2.1 hAB.1 hA1
      exact ((symmetric_indepEventRel μ).symm _ _ hc).measure_inter_eq_mul

/-- **Exact transitivity criterion on an independent family**: for any `Nontrivial ι` and
finite-choice independent family `A : ι → Set Ω`, `indepEventRel μ` is transitive on `Set.range A`
if and only if every event `A i` has probability `0` or `1`. -/
theorem transitive_on_range_indepEventRel_iff {ι : Type*} [Nontrivial ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : ι → Set Ω} (hA : IsFiniteChoiceIndep μ A) :
    (∀ a ∈ Set.range A, ∀ b ∈ Set.range A, ∀ c ∈ Set.range A,
      indepEventRel μ a b → indepEventRel μ b c → indepEventRel μ a c) ↔
      ∀ i : ι, μ (A i) = 0 ∨ μ (A i) = 1 := by
  refine ⟨fun hTrans i ↦ ?_, fun h01 a ha b hb c hc hAB hBC ↦ ?_⟩
  · obtain ⟨j, hij⟩ := exists_ne i
    have hij_rel : indepEventRel μ (A i) (A j) :=
      indepEventRel_of_isFiniteChoiceIndep hA hij.symm
    have hji_rel : indepEventRel μ (A j) (A i) := (symmetric_indepEventRel μ).symm _ _ hij_rel
    have hii_rel : indepEventRel μ (A i) (A i) :=
      hTrans (A i) ⟨i, rfl⟩ (A j) ⟨j, rfl⟩ (A i) ⟨i, rfl⟩ hij_rel hji_rel
    exact (indepEventRel_self_iff (hA.measurableSet i)).mp hii_rel
  · obtain ⟨i, rfl⟩ := ha
    obtain ⟨k, rfl⟩ := hc
    rcases h01 i with hi0 | hi1
    · exact indepEventRel_of_measure_eq_zero hAB.1 hBC.2.1 hi0
    · exact (symmetric_indepEventRel μ).symm _ _
        (indepEventRel_of_measure_eq_one hBC.2.1 hAB.1 hi1)

/-- Even if every pair of *distinct* measurable events on a probability space is
`indepEventRel`-related, every measurable event must already have probability `0` or `1` (test
`E` against `Eᶜ`). -/
theorem forall_measure_zero_or_one_of_pairwise_distinct_indepEventRel
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h : ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B → A ≠ B → indepEventRel μ A B)
    {E : Set Ω} (hE : MeasurableSet E) :
    μ E = 0 ∨ μ E = 1 := by
  have hne : E ≠ Eᶜ := by
    intro heq
    have huniv : (univ : Set Ω) = ∅ := by
      calc (univ : Set Ω) = E ∪ Eᶜ := (Set.union_compl_self E).symm
        _ = E ∪ E := by rw [← heq]
        _ = E := Set.union_self E
        _ = E ∩ E := (Set.inter_self E).symm
        _ = E ∩ Eᶜ := by nth_rw 2 [heq]
        _ = ∅ := Set.inter_compl_self E
    have h01 := measure_univ (μ := μ)
    rw [huniv, measure_empty] at h01
    exact zero_ne_one h01
  exact (indepEventRel_self_compl_iff hE).mp (h E Eᶜ hE hE.compl hne)

end IndependenceRelation

section BracketClasses

variable {α Ω : Type*}

/-- The bracket class `[a] = {x ∈ F | R x a}` of an element `a` relative to a family `F` and a
binary relation `R`. -/
def bracketClass (F : Set α) (R : α → α → Prop) (a : α) : Set α :=
  {x ∈ F | R x a}

/-- Definitional equality unfolding `Papers.arxiv_2609_05048.bracketClass`. -/
lemma bracketClass_def (F : Set α) (R : α → α → Prop) (a : α) :
    bracketClass F R a = {x ∈ F | R x a} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2609_05048.bracketClass`. -/
@[simp, grind =]
lemma mem_bracketClass_iff {F : Set α} {R : α → α → Prop} {a x : α} :
    x ∈ bracketClass F R a ↔ x ∈ F ∧ R x a := by
  rfl

/-- Every bracket class `bracketClass F R a` is contained in `F`. -/
lemma bracketClass_subset (F : Set α) (R : α → α → Prop) (a : α) :
    bracketClass F R a ⊆ F :=
  fun _ hx ↦ hx.1

/-- The bracket class `[A] = {E : Set Ω | MeasurableSet E ∧ R E A}` on the measurable events of
`[MeasurableSpace Ω]`. -/
def eventBracketClass [MeasurableSpace Ω] (R : Set Ω → Set Ω → Prop) (A : Set Ω) : Set (Set Ω) :=
  bracketClass {E | MeasurableSet E} R A

/-- Definitional equality unfolding `Papers.arxiv_2609_05048.eventBracketClass`. -/
lemma eventBracketClass_def [MeasurableSpace Ω] (R : Set Ω → Set Ω → Prop) (A : Set Ω) :
    eventBracketClass R A = bracketClass {E | MeasurableSet E} R A := by
  rfl

/-- Membership characterization for `Papers.arxiv_2609_05048.eventBracketClass`. -/
@[simp, grind =]
lemma mem_eventBracketClass_iff [MeasurableSpace Ω] {R : Set Ω → Set Ω → Prop} {A E : Set Ω} :
    E ∈ eventBracketClass R A ↔ MeasurableSet E ∧ R E A := by
  rfl

/-- **Bracket-class absorption** for a symmetric and transitive relation `R`: if `a ∈ [b]`, then
`[a] = [b]`. -/
theorem bracketClass_eq_of_mem {F : Set α} {R : α → α → Prop}
    (hSymm : Std.Symm R) (hTrans : IsTrans α R)
    {a b : α} (ha : a ∈ bracketClass F R b) :
    bracketClass F R a = bracketClass F R b := by
  have hab : R a b := (mem_bracketClass_iff.mp ha).2
  have hba : R b a := hSymm.symm _ _ hab
  ext x
  simp only [mem_bracketClass_iff]
  exact ⟨fun ⟨hx, hxa⟩ ↦ ⟨hx, hTrans.trans _ _ _ hxa hab⟩,
    fun ⟨hx, hxb⟩ ↦ ⟨hx, hTrans.trans _ _ _ hxb hba⟩⟩

/-- **Bracket-class absorption** when symmetry and transitivity of `R` are assumed on `F`
and `b ∈ F`: if `a ∈ [b]`, then `[a] = [b]`. -/
theorem bracketClass_eq_of_mem_on {F : Set α} {R : α → α → Prop}
    (hSymm : ∀ ⦃x y⦄, x ∈ F → y ∈ F → R x y → R y x)
    (hTrans : ∀ ⦃x y z⦄, x ∈ F → y ∈ F → z ∈ F → R x y → R y z → R x z)
    {a b : α} (hb : b ∈ F) (ha : a ∈ bracketClass F R b) :
    bracketClass F R a = bracketClass F R b := by
  obtain ⟨haF, hab⟩ := mem_bracketClass_iff.mp ha
  have hba : R b a := hSymm haF hb hab
  ext x
  simp only [mem_bracketClass_iff]
  exact ⟨fun ⟨hx, hxa⟩ ↦ ⟨hx, hTrans hx haF hb hxa hab⟩,
    fun ⟨hx, hxb⟩ ↦ ⟨hx, hTrans hx hb haF hxb hba⟩⟩

/-- **Event bracket-class absorption**: if `R` is symmetric and transitive on measurable events,
`MeasurableSet B`, and `A ∈ eventBracketClass R B`, then
`eventBracketClass R A = eventBracketClass R B`. -/
theorem eventBracketClass_eq_of_mem [MeasurableSpace Ω] {R : Set Ω → Set Ω → Prop}
    (hSymm : ∀ ⦃x y : Set Ω⦄, MeasurableSet x → MeasurableSet y → R x y → R y x)
    (hTrans : ∀ ⦃x y z : Set Ω⦄, MeasurableSet x → MeasurableSet y → MeasurableSet z →
      R x y → R y z → R x z)
    {A B : Set Ω} (hB : MeasurableSet B) (hA : A ∈ eventBracketClass R B) :
    eventBracketClass R A = eventBracketClass R B :=
  bracketClass_eq_of_mem_on hSymm hTrans hB hA

/-- **Bracket-class partition dichotomy**: for any symmetric and transitive relation `R`, any two
bracket classes `[a]` and `[b]` are either equal or have empty intersection. -/
theorem bracketClass_eq_or_inter_empty {R : α → α → Prop}
    (hSymm : Std.Symm R) (hTrans : IsTrans α R) (F : Set α) (a b : α) :
    bracketClass F R a = bracketClass F R b ∨ bracketClass F R a ∩ bracketClass F R b = ∅ := by
  by_cases hne : (bracketClass F R a ∩ bracketClass F R b).Nonempty
  · left
    obtain ⟨y, hya, hyb⟩ := hne
    rw [← bracketClass_eq_of_mem hSymm hTrans hya, ← bracketClass_eq_of_mem hSymm hTrans hyb]
  · right
    exact Set.not_nonempty_iff_eq_empty.mp hne

/-- `Set.Disjoint` formulation of `Papers.arxiv_2609_05048.bracketClass_eq_or_inter_empty`. -/
lemma bracketClass_eq_or_disjoint {R : α → α → Prop}
    (hSymm : Std.Symm R) (hTrans : IsTrans α R) (F : Set α) (a b : α) :
    bracketClass F R a = bracketClass F R b ∨
      Disjoint (bracketClass F R a) (bracketClass F R b) := by
  simpa only [Set.disjoint_iff_inter_eq_empty] using
    bracketClass_eq_or_inter_empty hSymm hTrans F a b

/-- **Bracket-class partition dichotomy** when symmetry and transitivity of `R` are assumed on `F`
and `a, b ∈ F`. -/
theorem bracketClass_eq_or_inter_empty_on {F : Set α} {R : α → α → Prop}
    (hSymm : ∀ ⦃x y⦄, x ∈ F → y ∈ F → R x y → R y x)
    (hTrans : ∀ ⦃x y z⦄, x ∈ F → y ∈ F → z ∈ F → R x y → R y z → R x z)
    {a b : α} (ha : a ∈ F) (hb : b ∈ F) :
    bracketClass F R a = bracketClass F R b ∨ bracketClass F R a ∩ bracketClass F R b = ∅ := by
  by_cases hne : (bracketClass F R a ∩ bracketClass F R b).Nonempty
  · left
    obtain ⟨y, hya, hyb⟩ := hne
    rw [← bracketClass_eq_of_mem_on hSymm hTrans ha hya,
      ← bracketClass_eq_of_mem_on hSymm hTrans hb hyb]
  · right
    exact Set.not_nonempty_iff_eq_empty.mp hne

/-- **Event bracket-class partition dichotomy**: for any relation `R` symmetric and transitive on
measurable events, any two measurable sets `A, B` satisfy `[A] = [B] ∨ [A] ∩ [B] = ∅`. -/
theorem eventBracketClass_eq_or_inter_empty [MeasurableSpace Ω] {R : Set Ω → Set Ω → Prop}
    (hSymm : ∀ ⦃x y : Set Ω⦄, MeasurableSet x → MeasurableSet y → R x y → R y x)
    (hTrans : ∀ ⦃x y z : Set Ω⦄, MeasurableSet x → MeasurableSet y → MeasurableSet z →
      R x y → R y z → R x z)
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    eventBracketClass R A = eventBracketClass R B ∨
      eventBracketClass R A ∩ eventBracketClass R B = ∅ :=
  bracketClass_eq_or_inter_empty_on hSymm hTrans hA hB

end BracketClasses

section TailBracketInteraction

variable {Ω : Type*} [MeasurableSpace Ω]

/-- On a probability space, if a measurable event `A` has probability `0` or `1`, its independence
bracket class `eventBracketClass (indepEventRel μ) A` equals the entire `σ`-algebra
`{E | MeasurableSet E}`. -/
theorem eventBracketClass_indepEventRel_eq_measurable_of_zero_or_one
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Set Ω}
    (hAm : MeasurableSet A) (hA : μ A = 0 ∨ μ A = 1) :
    eventBracketClass (indepEventRel μ) A = {E | MeasurableSet E} := by
  ext E
  simp only [mem_eventBracketClass_iff, mem_ofPred_eq]
  refine ⟨fun h ↦ h.1, fun hEm ↦ ⟨hEm, ?_⟩⟩
  rcases hA with h0 | h1
  · exact (symmetric_indepEventRel μ).symm _ _ (indepEventRel_of_measure_eq_zero hAm hEm h0)
  · exact indepEventRel_of_measure_eq_one hEm hAm h1

/-- For any finite-choice independent sequence `A : ℕ → Set Ω` on a probability space and any tail
event `E` in `eventTailField A n`, the independence bracket class of `E` is the whole
`σ`-algebra `{S | MeasurableSet S}`. -/
theorem eventBracketClass_indepEventRel_eq_measurable_of_eventTailField
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ℕ → Set Ω}
    (hA : IsFiniteChoiceIndep μ A) {n : ℕ} {E : Set Ω}
    (hE : MeasurableSet[eventTailField A n] E) :
    eventBracketClass (indepEventRel μ) E = {S | MeasurableSet S} :=
  eventBracketClass_indepEventRel_eq_measurable_of_zero_or_one
    (eventTailField_le hA.measurableSet n E hE)
    (measure_eq_zero_or_one_of_measurableSet_eventTailField hA hE)

/-- On a probability space, any prefix event `B ∈ σ(A₀, ..., Aₘ)` is `indepEventRel`-related to
any tail event `E ∈ eventTailField A n` of a finite-choice independent sequence `A`. -/
theorem indepEventRel_mem_prefix_eventTailField
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ℕ → Set Ω}
    (hA : IsFiniteChoiceIndep μ A) {m n : ℕ} {B E : Set Ω}
    (hB : MeasurableSet[MeasurableSpace.generateFrom {s | ∃ i ≤ m, A i = s}] B)
    (hE : MeasurableSet[eventTailField A n] E) :
    indepEventRel μ B E := by
  have hBm : MeasurableSet B := by
    have hle : MeasurableSpace.generateFrom {s | ∃ i ≤ m, A i = s} ≤
        (inferInstance : MeasurableSpace Ω) :=
      MeasurableSpace.generateFrom_le fun s ⟨i, _, hsi⟩ ↦ hsi ▸ hA.measurableSet i
    exact hle B hB
  have hEm : MeasurableSet E := eventTailField_le hA.measurableSet n E hE
  have hind := (indep_prefix_eventTailField hA m n).indepSet_of_measurableSet hB hE
  exact (indepEventRel_iff_indepSet).mpr ⟨hBm, hEm, hind⟩

end TailBracketInteraction

end Papers.arxiv_2609_05048
