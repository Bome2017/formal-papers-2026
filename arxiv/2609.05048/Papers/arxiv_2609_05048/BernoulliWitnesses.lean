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

public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2609_05048.BracketClasses

/-!
# Fair Coin Witnesses and Discrepancy Counterexamples

This module constructs genuine fair coin probability spaces—both the two-coin product space
`(Bool × Bool, twoCoinMeasure)` and the infinite fair coin sequence space
`(ℕ → Bool, fairCoinPiMeasure)`—to witness the non-vacuity of the main definitions and
Kolmogorov's 0-1 law, and to provide explicit, un-degenerated counterexamples to the two proof steps
discussed in `Papers/arxiv_2609_05048/README.md`:

- **Intended-domain witness for Kolmogorov's 0-1 law**: the infinitely-often heads tail event
  `Papers.arxiv_2609_05048.tailInfTrueEvent = Filter.limsup fairCoinEvent Filter.atTop` is
  measurable in `Papers.arxiv_2609_05048.eventTailField fairCoinEvent n`, is nonempty and proper
  (`≠ Set.univ`), and has measure `1` by Borel–Cantelli II.
- **Refutation of global/range transitivity of `indepEventRel`**: `indepEventRel` is neither
  globally transitive on `(Bool × Bool, twoCoinMeasure)` or `(ℕ → Bool, fairCoinPiMeasure)`, nor
  transitive on `Set.range fairCoinEvent`, and even fails across triples `A, B, C` of pairwise
  distinct measurable events (`A ≠ B`, `B ≠ C`, `A ≠ C`).
- **Refutation of the bracket-class steps in the proof of Kolmogorov's 0-1 law**: on the fair coin
  sequence `(ℕ → Bool, fairCoinPiMeasure)`, `fairCoinEvent 0` is independent of
  `tailInfTrueEvent`, yet their bracket classes differ (`[tailInfTrueEvent] ≠ [fairCoinEvent 0]`);
  moreover, for every tail event `E ∈ eventTailField fairCoinEvent n`, its bracket class equals
  the full `σ`-algebra `{S | MeasurableSet S}`, so `[E] ≠ {∅, Set.univ, E, Eᶜ}`.

## Main declarations

- `Papers.arxiv_2609_05048.fairCoinMeasure`: fair `Ber(true, false, 1/2)` probability measure on
  `Bool`.
- `Papers.arxiv_2609_05048.twoCoinMeasure`: product fair-coin measure on `Bool × Bool`.
- `Papers.arxiv_2609_05048.fairCoinPiMeasure`: infinite product fair-coin measure on `ℕ → Bool`.
- `Papers.arxiv_2609_05048.fairCoinEvent`: the event `{ω | ω n = true}` at toss `n`.
- `Papers.arxiv_2609_05048.isFiniteChoiceIndep_fairCoinEvent`: mutual independence of
  `fairCoinEvent`.
- `Papers.arxiv_2609_05048.tailInfTrueEvent`: non-trivial tail event
  `Filter.limsup fairCoinEvent atTop`.
- `Papers.arxiv_2609_05048.fairCoinPiMeasure_tailInfTrueEvent`:
  `fairCoinPiMeasure tailInfTrueEvent = 1`.
- `Papers.arxiv_2609_05048.not_isTrans_indepEventRel_twoCoin`,
  `Papers.arxiv_2609_05048.exists_distinct_triple_indepEventRel_twoCoin`,
  `Papers.arxiv_2609_05048.not_isTrans_indepEventRel_fairCoinPi`,
  `Papers.arxiv_2609_05048.not_transitive_on_range_indepEventRel_fairCoinPi`,
  `Papers.arxiv_2609_05048.exists_distinct_triple_indepEventRel_fairCoinPi`: counterexamples to
  transitivity of `indepEventRel` (even on distinct triples and independent ranges).
- `Papers.arxiv_2609_05048.exists_tail_and_prefix_indep_bracketClass_ne`,
  `Papers.arxiv_2609_05048.forall_tail_eventBracketClass_eq_measurable`,
  `Papers.arxiv_2609_05048.forall_tail_eventBracketClass_ne_four_set`: counterexamples to the
  bracket-class identities claimed in the Section 3 proof of Theorem 1.

## Source correspondence

- `arXiv:2609.05048v1`:
  - Section 1, Theorem 1 (non-trivial intended-domain witness):
    `Papers.arxiv_2609_05048.tailInfTrueEvent`,
    `Papers.arxiv_2609_05048.tailInfTrueEvent_measurableSet_eventTailField`,
    `Papers.arxiv_2609_05048.tailInfTrueEvent_nonempty`,
    `Papers.arxiv_2609_05048.tailInfTrueEvent_ne_univ`,
    `Papers.arxiv_2609_05048.fairCoinPiMeasure_tailInfTrueEvent`.
  - Section 3, Lemma 2 and Remark (counterexamples):
    `Papers.arxiv_2609_05048.not_isTrans_indepEventRel_twoCoin`,
    `Papers.arxiv_2609_05048.exists_distinct_triple_indepEventRel_twoCoin`,
    `Papers.arxiv_2609_05048.not_isTrans_indepEventRel_fairCoinPi`,
    `Papers.arxiv_2609_05048.not_transitive_on_range_indepEventRel_fairCoinPi`,
    `Papers.arxiv_2609_05048.exists_distinct_triple_indepEventRel_fairCoinPi`.
  - Section 3, Proof of Theorem 1 (counterexamples):
    `Papers.arxiv_2609_05048.exists_tail_and_prefix_indep_bracketClass_ne`,
    `Papers.arxiv_2609_05048.forall_tail_eventBracketClass_eq_measurable`,
    `Papers.arxiv_2609_05048.forall_tail_eventBracketClass_ne_four_set`.
-/

public section

open Filter MeasurableSpace MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal

namespace Papers.arxiv_2609_05048

section FairCoins

/-- The fair coin-toss parameter `1 / 2` in `unitInterval`. -/
noncomputable def halfUnitInterval : unitInterval :=
  ⟨1 / 2, by norm_num⟩

/-- Definitional equality unfolding `Papers.arxiv_2609_05048.halfUnitInterval`. -/
lemma halfUnitInterval_def :
    halfUnitInterval = ⟨1 / 2, by norm_num⟩ := by
  rfl

/-- The fair Bernoulli probability measure on `Bool`, assigning mass `1 / 2` to `true` and `1 / 2`
to `false`. -/
noncomputable def fairCoinMeasure : Measure Bool :=
  bernoulliMeasure true false halfUnitInterval

/-- Definitional equality unfolding `Papers.arxiv_2609_05048.fairCoinMeasure`. -/
lemma fairCoinMeasure_def :
    fairCoinMeasure = bernoulliMeasure true false halfUnitInterval := by
  rfl

/-- Probability measure instance for `Papers.arxiv_2609_05048.fairCoinMeasure`. -/
instance instIsProbabilityMeasureFairCoinMeasure : IsProbabilityMeasure fairCoinMeasure := by
  rw [fairCoinMeasure_def]
  infer_instance

private lemma coe_halfUnitInterval_toNNReal :
    (unitInterval.toNNReal halfUnitInterval : ℝ≥0∞) = 1 / 2 := by
  have h : unitInterval.toNNReal halfUnitInterval = (1 / 2 : ℝ≥0) := by
    ext
    simp [halfUnitInterval]
  rw [h]
  norm_num

private lemma coe_symm_halfUnitInterval_toNNReal :
    (unitInterval.toNNReal (unitInterval.symm halfUnitInterval) : ℝ≥0∞) = 1 / 2 := by
  have h : unitInterval.toNNReal (unitInterval.symm halfUnitInterval) = (1 / 2 : ℝ≥0) := by
    ext
    simp [halfUnitInterval]
    norm_num
  rw [h]
  norm_num

/-- Measure of `{true}` under `Papers.arxiv_2609_05048.fairCoinMeasure`. -/
@[simp]
lemma fairCoinMeasure_singleton_true : fairCoinMeasure {true} = 1 / 2 := by
  rw [fairCoinMeasure_def,
    bernoulliMeasure_apply_of_mem_of_notMem _ (MeasurableSet.singleton true)
      (mem_singleton true) (by simp)]
  exact coe_halfUnitInterval_toNNReal

/-- Measure of `{false}` under `Papers.arxiv_2609_05048.fairCoinMeasure`. -/
@[simp]
lemma fairCoinMeasure_singleton_false : fairCoinMeasure {false} = 1 / 2 := by
  rw [fairCoinMeasure_def,
    bernoulliMeasure_apply_of_notMem_of_mem _ (MeasurableSet.singleton false)
      (by simp) (mem_singleton false)]
  exact coe_symm_halfUnitInterval_toNNReal

end FairCoins

section TwoCoinCounterexamples

/-- The product probability measure of two independent fair coin tosses on `Bool × Bool`. -/
noncomputable def twoCoinMeasure : Measure (Bool × Bool) :=
  fairCoinMeasure.prod fairCoinMeasure

/-- Definitional equality unfolding `Papers.arxiv_2609_05048.twoCoinMeasure`. -/
lemma twoCoinMeasure_def :
    twoCoinMeasure = fairCoinMeasure.prod fairCoinMeasure := by
  rfl

/-- Probability measure instance for `Papers.arxiv_2609_05048.twoCoinMeasure`. -/
instance instIsProbabilityMeasureTwoCoinMeasure : IsProbabilityMeasure twoCoinMeasure := by
  rw [twoCoinMeasure_def]
  infer_instance

/-- The event `{p : Bool × Bool | p.1 = true}` on the two-coin sample space. -/
def firstCoinTrue : Set (Bool × Bool) :=
  {p | p.1 = true}

/-- Definitional equality unfolding `Papers.arxiv_2609_05048.firstCoinTrue`. -/
lemma firstCoinTrue_def :
    firstCoinTrue = {p : Bool × Bool | p.1 = true} := by
  rfl

/-- The event `{p : Bool × Bool | p.2 = true}` on the two-coin sample space. -/
def secondCoinTrue : Set (Bool × Bool) :=
  {p | p.2 = true}

/-- Definitional equality unfolding `Papers.arxiv_2609_05048.secondCoinTrue`. -/
lemma secondCoinTrue_def :
    secondCoinTrue = {p : Bool × Bool | p.2 = true} := by
  rfl

/-- The event `{p : Bool × Bool | p.1 = false}` on the two-coin sample space. -/
def firstCoinFalse : Set (Bool × Bool) :=
  {p | p.1 = false}

/-- Definitional equality unfolding `Papers.arxiv_2609_05048.firstCoinFalse`. -/
lemma firstCoinFalse_def :
    firstCoinFalse = {p : Bool × Bool | p.1 = false} := by
  rfl

private lemma firstCoinTrue_eq_prod : firstCoinTrue = ({true} : Set Bool) ×ˢ univ := by
  ext ⟨a, b⟩
  simp [firstCoinTrue]

private lemma secondCoinTrue_eq_prod : secondCoinTrue = univ ×ˢ ({true} : Set Bool) := by
  ext ⟨a, b⟩
  simp [secondCoinTrue]

private lemma firstCoinFalse_eq_prod : firstCoinFalse = ({false} : Set Bool) ×ˢ univ := by
  ext ⟨a, b⟩
  simp [firstCoinFalse]

private lemma firstCoinTrue_measurableSet : MeasurableSet firstCoinTrue := by
  rw [firstCoinTrue_eq_prod]
  exact (MeasurableSet.singleton true).prod MeasurableSet.univ

private lemma secondCoinTrue_measurableSet : MeasurableSet secondCoinTrue := by
  rw [secondCoinTrue_eq_prod]
  exact MeasurableSet.univ.prod (MeasurableSet.singleton true)

private lemma firstCoinFalse_measurableSet : MeasurableSet firstCoinFalse := by
  rw [firstCoinFalse_eq_prod]
  exact (MeasurableSet.singleton false).prod MeasurableSet.univ

private lemma twoCoinMeasure_firstCoinTrue : twoCoinMeasure firstCoinTrue = 1 / 2 := by
  rw [twoCoinMeasure_def, firstCoinTrue_eq_prod, Measure.prod_prod,
    fairCoinMeasure_singleton_true, measure_univ, mul_one]

private lemma twoCoinMeasure_secondCoinTrue : twoCoinMeasure secondCoinTrue = 1 / 2 := by
  rw [twoCoinMeasure_def, secondCoinTrue_eq_prod, Measure.prod_prod,
    measure_univ, fairCoinMeasure_singleton_true, one_mul]

private lemma twoCoinMeasure_firstCoinFalse : twoCoinMeasure firstCoinFalse = 1 / 2 := by
  rw [twoCoinMeasure_def, firstCoinFalse_eq_prod, Measure.prod_prod,
    fairCoinMeasure_singleton_false, measure_univ, mul_one]

private lemma indepEventRel_firstCoinTrue_secondCoinTrue :
    indepEventRel twoCoinMeasure firstCoinTrue secondCoinTrue := by
  rw [indepEventRel_iff]
  refine ⟨firstCoinTrue_measurableSet, secondCoinTrue_measurableSet, ?_⟩
  have hinter : firstCoinTrue ∩ secondCoinTrue = ({true} : Set Bool) ×ˢ ({true} : Set Bool) := by
    ext ⟨a, b⟩
    simp [firstCoinTrue, secondCoinTrue]
  rw [hinter, twoCoinMeasure_def, Measure.prod_prod, fairCoinMeasure_singleton_true,
    ← twoCoinMeasure_def, twoCoinMeasure_firstCoinTrue, twoCoinMeasure_secondCoinTrue]

private lemma indepEventRel_secondCoinTrue_firstCoinFalse :
    indepEventRel twoCoinMeasure secondCoinTrue firstCoinFalse := by
  rw [indepEventRel_iff]
  refine ⟨secondCoinTrue_measurableSet, firstCoinFalse_measurableSet, ?_⟩
  have hinter : secondCoinTrue ∩ firstCoinFalse = ({false} : Set Bool) ×ˢ ({true} : Set Bool) := by
    ext ⟨a, b⟩
    simp [secondCoinTrue, firstCoinFalse, and_comm]
  rw [hinter, twoCoinMeasure_def, Measure.prod_prod, fairCoinMeasure_singleton_false,
    fairCoinMeasure_singleton_true, ← twoCoinMeasure_def, twoCoinMeasure_secondCoinTrue,
    twoCoinMeasure_firstCoinFalse]

private lemma not_indepEventRel_firstCoinTrue_firstCoinFalse :
    ¬ indepEventRel twoCoinMeasure firstCoinTrue firstCoinFalse := by
  intro h
  have hinter : firstCoinTrue ∩ firstCoinFalse = ∅ := by
    ext ⟨a, b⟩
    simp [firstCoinTrue, firstCoinFalse]
  have hm := h.measure_inter_eq_mul
  rw [hinter, measure_empty, twoCoinMeasure_firstCoinTrue, twoCoinMeasure_firstCoinFalse] at hm
  have hpos : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) :=
    ENNReal.mul_pos (by norm_num) (by norm_num)
  exact hpos.ne hm

/-- **Transitivity counterexample (two-coin space)**: `indepEventRel twoCoinMeasure` is not
transitive on `Set (Bool × Bool)`. -/
theorem not_isTrans_indepEventRel_twoCoin :
    ¬ IsTrans (Set (Bool × Bool)) (indepEventRel twoCoinMeasure) := by
  intro hTrans
  rw [transitive_indepEventRel_iff] at hTrans
  rcases hTrans firstCoinTrue firstCoinTrue_measurableSet with h0 | h1
  · rw [twoCoinMeasure_firstCoinTrue] at h0
    norm_num at h0
  · rw [twoCoinMeasure_firstCoinTrue] at h1
    norm_num at h1

/-- **Distinct-triple transitivity counterexample (two-coin space)**: there exist three pairwise
distinct measurable events `A, B, C : Set (Bool × Bool)` such that
`indepEventRel twoCoinMeasure A B` and `indepEventRel twoCoinMeasure B C`, yet
`¬ indepEventRel twoCoinMeasure A C`. -/
theorem exists_distinct_triple_indepEventRel_twoCoin :
    ∃ A B C : Set (Bool × Bool),
      A ≠ B ∧ B ≠ C ∧ A ≠ C ∧
        indepEventRel twoCoinMeasure A B ∧
        indepEventRel twoCoinMeasure B C ∧
        ¬ indepEventRel twoCoinMeasure A C := by
  refine ⟨firstCoinTrue, secondCoinTrue, firstCoinFalse, ?_, ?_, ?_,
    indepEventRel_firstCoinTrue_secondCoinTrue,
    indepEventRel_secondCoinTrue_firstCoinFalse,
    not_indepEventRel_firstCoinTrue_firstCoinFalse⟩
  · intro h
    have hmem : (true, false) ∈ firstCoinTrue := by simp [firstCoinTrue]
    rw [h] at hmem
    simp [secondCoinTrue] at hmem
  · intro h
    have hmem : (true, true) ∈ secondCoinTrue := by simp [secondCoinTrue]
    rw [h] at hmem
    simp [firstCoinFalse] at hmem
  · intro h
    have hmem : (true, true) ∈ firstCoinTrue := by simp [firstCoinTrue]
    rw [h] at hmem
    simp [firstCoinFalse] at hmem

end TwoCoinCounterexamples

section InfiniteCoinWitnesses

/-- The infinite product probability measure of i.i.d. fair coin tosses on `ℕ → Bool`. -/
noncomputable def fairCoinPiMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ fairCoinMeasure

/-- Definitional equality unfolding `Papers.arxiv_2609_05048.fairCoinPiMeasure`. -/
lemma fairCoinPiMeasure_def :
    fairCoinPiMeasure = Measure.infinitePi fun _ : ℕ ↦ fairCoinMeasure := by
  rfl

/-- Probability measure instance for `Papers.arxiv_2609_05048.fairCoinPiMeasure`. -/
instance instIsProbabilityMeasureFairCoinPiMeasure : IsProbabilityMeasure fairCoinPiMeasure := by
  rw [fairCoinPiMeasure_def]
  infer_instance

/-- The event that the `n`-th fair coin toss returns `true`. -/
def fairCoinEvent (n : ℕ) : Set (ℕ → Bool) :=
  {ω | ω n = true}

/-- Definitional equality unfolding `Papers.arxiv_2609_05048.fairCoinEvent`. -/
lemma fairCoinEvent_def (n : ℕ) :
    fairCoinEvent n = {ω | ω n = true} := by
  rfl

/-- Measurability of `Papers.arxiv_2609_05048.fairCoinEvent n`. -/
lemma fairCoinEvent_measurableSet (n : ℕ) : MeasurableSet (fairCoinEvent n) :=
  (MeasurableSet.singleton true).preimage (measurable_pi_apply n)

/-- Every single toss event `Papers.arxiv_2609_05048.fairCoinEvent n` has probability `1 / 2`. -/
@[simp]
lemma fairCoinPiMeasure_fairCoinEvent (n : ℕ) :
    fairCoinPiMeasure (fairCoinEvent n) = 1 / 2 := by
  have hpre : fairCoinEvent n = Function.eval n ⁻¹' ({true} : Set Bool) := by
    ext ω
    simp [fairCoinEvent]
  rw [fairCoinPiMeasure_def, hpre,
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ fairCoinMeasure) n).measure_preimage
      (MeasurableSet.singleton true).nullMeasurableSet,
    fairCoinMeasure_singleton_true]

/-- Mutual independence of the fair coin-toss events `Papers.arxiv_2609_05048.fairCoinEvent` in
the sense of `Papers.arxiv_2609_05048.IsFiniteChoiceIndep`. -/
theorem isFiniteChoiceIndep_fairCoinEvent :
    IsFiniteChoiceIndep fairCoinPiMeasure fairCoinEvent := by
  refine isFiniteChoiceIndep_iff_iIndepSet.mpr ⟨fairCoinEvent_measurableSet, ?_⟩
  refine (iIndepSet_iff_meas_biInter fairCoinEvent_measurableSet).mpr fun s ↦ ?_
  have hpi : (⋂ i ∈ s, fairCoinEvent i) = (s : Set ℕ).pi fun _ ↦ ({true} : Set Bool) := by
    ext ω
    simp [fairCoinEvent]
  rw [hpi, fairCoinPiMeasure_def,
    Measure.infinitePi_pi (fun _ : ℕ ↦ fairCoinMeasure)
      fun _ _ ↦ MeasurableSet.singleton true]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← fairCoinPiMeasure_def, fairCoinPiMeasure_fairCoinEvent i, fairCoinMeasure_singleton_true]

/-- The tail event that infinitely many fair coin tosses return `true`. -/
def tailInfTrueEvent : Set (ℕ → Bool) :=
  Filter.limsup fairCoinEvent Filter.atTop

/-- Definitional equality unfolding `Papers.arxiv_2609_05048.tailInfTrueEvent`. -/
lemma tailInfTrueEvent_def :
    tailInfTrueEvent = Filter.limsup fairCoinEvent Filter.atTop := by
  rfl

/-- `Papers.arxiv_2609_05048.tailInfTrueEvent` belongs to `Papers.arxiv_2609_05048.eventTailField`
for every starting index `n`. -/
theorem tailInfTrueEvent_measurableSet_eventTailField (n : ℕ) :
    MeasurableSet[eventTailField fairCoinEvent n] tailInfTrueEvent := by
  rw [tailInfTrueEvent_def]
  exact measurableSet_eventTailField_limsup fairCoinEvent n

/-- `Papers.arxiv_2609_05048.tailInfTrueEvent` is nonempty (witnessed by the all-`true`
sequence). -/
theorem tailInfTrueEvent_nonempty : tailInfTrueEvent.Nonempty := by
  refine ⟨fun _ ↦ true, ?_⟩
  rw [tailInfTrueEvent_def, Filter.limsup_eq_iInf_iSup_of_nat]
  simp only [ge_iff_le, iSup_eq_iUnion, iInf_eq_iInter, mem_iInter, mem_iUnion, exists_prop]
  exact fun i ↦ ⟨i, le_rfl, rfl⟩

/-- `Papers.arxiv_2609_05048.tailInfTrueEvent` is a proper subset of `Set.univ` (the all-`false`
sequence lies outside it). -/
theorem tailInfTrueEvent_ne_univ : tailInfTrueEvent ≠ Set.univ := by
  intro h
  have hmem : (fun _ : ℕ ↦ false) ∈ tailInfTrueEvent := by
    rw [h]
    trivial
  rw [tailInfTrueEvent_def, Filter.limsup_eq_iInf_iSup_of_nat] at hmem
  simp [fairCoinEvent] at hmem

/-- **Intended-domain witness for Kolmogorov's 0-1 law**: the infinitely-often heads event on fair
i.i.d. Bernoulli coin tosses has measure `1` (by the second Borel–Cantelli lemma). -/
theorem fairCoinPiMeasure_tailInfTrueEvent :
    fairCoinPiMeasure tailInfTrueEvent = 1 := by
  rw [tailInfTrueEvent_def]
  refine measure_limsup_eq_one fairCoinEvent_measurableSet
    isFiniteChoiceIndep_fairCoinEvent.iIndepSet ?_
  simp only [fairCoinPiMeasure_fairCoinEvent]
  exact ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)

/-- **Transitivity counterexample (infinite coin space)**: `indepEventRel fairCoinPiMeasure` is
not globally transitive on `Set (ℕ → Bool)`. -/
theorem not_isTrans_indepEventRel_fairCoinPi :
    ¬ IsTrans (Set (ℕ → Bool)) (indepEventRel fairCoinPiMeasure) := by
  intro hTrans
  rw [transitive_indepEventRel_iff] at hTrans
  rcases hTrans (fairCoinEvent 0) (fairCoinEvent_measurableSet 0) with h0 | h1
  · rw [fairCoinPiMeasure_fairCoinEvent] at h0
    norm_num at h0
  · rw [fairCoinPiMeasure_fairCoinEvent] at h1
    norm_num at h1

/-- **Range-transitivity counterexample (independent family)**: `indepEventRel fairCoinPiMeasure`
is not transitive even when restricted to `Set.range fairCoinEvent`. -/
theorem not_transitive_on_range_indepEventRel_fairCoinPi :
    ¬ ∀ a ∈ Set.range fairCoinEvent,
        ∀ b ∈ Set.range fairCoinEvent,
        ∀ c ∈ Set.range fairCoinEvent,
          indepEventRel fairCoinPiMeasure a b →
          indepEventRel fairCoinPiMeasure b c →
          indepEventRel fairCoinPiMeasure a c := by
  intro hTrans
  have h01 := (transitive_on_range_indepEventRel_iff isFiniteChoiceIndep_fairCoinEvent).mp hTrans 0
  rcases h01 with h0 | h1
  · rw [fairCoinPiMeasure_fairCoinEvent] at h0
    norm_num at h0
  · rw [fairCoinPiMeasure_fairCoinEvent] at h1
    norm_num at h1

/-- **Distinct-triple transitivity counterexample (infinite coin space)**: there exist three
pairwise distinct measurable events `A, B, C : Set (ℕ → Bool)` such that
`indepEventRel fairCoinPiMeasure A B` and `indepEventRel fairCoinPiMeasure B C`, yet
`¬ indepEventRel fairCoinPiMeasure A C`. -/
theorem exists_distinct_triple_indepEventRel_fairCoinPi :
    ∃ A B C : Set (ℕ → Bool),
      A ≠ B ∧ B ≠ C ∧ A ≠ C ∧
        indepEventRel fairCoinPiMeasure A B ∧
        indepEventRel fairCoinPiMeasure B C ∧
        ¬ indepEventRel fairCoinPiMeasure A C := by
  let A := fairCoinEvent 0
  let B := fairCoinEvent 1
  let C := (fairCoinEvent 0)ᶜ
  have hAB : indepEventRel fairCoinPiMeasure A B :=
    indepEventRel_of_isFiniteChoiceIndep isFiniteChoiceIndep_fairCoinEvent (by decide : (0 : ℕ) ≠ 1)
  have hCmeas : MeasurableSet C := (fairCoinEvent_measurableSet 0).compl
  have hCmeas_val : fairCoinPiMeasure C = 1 / 2 := by
    have hpre : C = Function.eval 0 ⁻¹' ({false} : Set Bool) := by
      ext ω
      simp [C, fairCoinEvent]
    rw [fairCoinPiMeasure_def, hpre,
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ fairCoinMeasure) 0).measure_preimage
        (MeasurableSet.singleton false).nullMeasurableSet,
      fairCoinMeasure_singleton_false]
  have hBC : indepEventRel fairCoinPiMeasure B C := by
    rw [indepEventRel_iff]
    refine ⟨fairCoinEvent_measurableSet 1, hCmeas, ?_⟩
    have hpi : B ∩ C = (({0, 1} : Finset ℕ) : Set ℕ).pi
        (fun i ↦ if i = 0 then ({false} : Set Bool) else ({true} : Set Bool)) := by
      ext ω
      simp only [B, C, fairCoinEvent, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_ofPred_eq, Bool.not_eq_true, Set.mem_pi, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun ⟨h1, h0⟩ i hi ↦ ?_, fun h ↦ ?_⟩
      · rcases hi with rfl | rfl
        · simp [h0]
        · simp [h1]
      · refine ⟨?_, ?_⟩
        · have h1 := h 1 (Or.inr rfl)
          simpa using h1
        · have h0 := h 0 (Or.inl rfl)
          simpa using h0
    rw [hpi]
    conv_lhs => rw [fairCoinPiMeasure_def]
    rw [Measure.infinitePi_pi]
    · have h01 : (0 : ℕ) ∉ ({1} : Finset ℕ) := by decide
      rw [Finset.prod_insert h01, Finset.prod_singleton]
      have hBval : fairCoinPiMeasure B = 1 / 2 := fairCoinPiMeasure_fairCoinEvent 1
      rw [hBval, hCmeas_val]
      simp [fairCoinMeasure_singleton_false, fairCoinMeasure_singleton_true]
    · intro i _
      split_ifs <;> simp
  have hnotAC : ¬ indepEventRel fairCoinPiMeasure A C := by
    intro hAC
    have h01 := (indepEventRel_self_compl_iff (fairCoinEvent_measurableSet 0)).mp hAC
    rcases h01 with h0 | h1
    · rw [fairCoinPiMeasure_fairCoinEvent 0] at h0
      norm_num at h0
    · rw [fairCoinPiMeasure_fairCoinEvent 0] at h1
      norm_num at h1
  refine ⟨A, B, C, ?_, ?_, ?_, hAB, hBC, hnotAC⟩
  · intro h
    have hmem : (fun i : ℕ ↦ decide (i = 0)) ∈ A := by simp [A, fairCoinEvent]
    rw [h] at hmem
    simp [B, fairCoinEvent] at hmem
  · intro h
    have hmem : (fun _ : ℕ ↦ true) ∈ B := by simp [B, fairCoinEvent]
    rw [h] at hmem
    simp [C, fairCoinEvent] at hmem
  · intro h
    have hmem : (fun _ : ℕ ↦ true) ∈ A := by simp [A, fairCoinEvent]
    rw [h] at hmem
    simp [C, fairCoinEvent] at hmem

/-- **Bracket-class counterexample (first step of Section 3 proof of Theorem 1)**: on the fair
i.i.d. coin sequence, `A = tailInfTrueEvent` is a tail event and `B = fairCoinEvent 0` is a prefix
event in `σ(fairCoinEvent 0)` satisfying `indepEventRel fairCoinPiMeasure B A` and
`B ∈ eventBracketClass (indepEventRel fairCoinPiMeasure) A`, yet `[A] ≠ [B]`. -/
theorem exists_tail_and_prefix_indep_bracketClass_ne (n : ℕ) :
    MeasurableSet[eventTailField fairCoinEvent n] tailInfTrueEvent ∧
      MeasurableSet[MeasurableSpace.generateFrom {s | ∃ i ≤ 0, fairCoinEvent i = s}]
        (fairCoinEvent 0) ∧
      indepEventRel fairCoinPiMeasure (fairCoinEvent 0) tailInfTrueEvent ∧
      fairCoinEvent 0 ∈ eventBracketClass (indepEventRel fairCoinPiMeasure) tailInfTrueEvent ∧
      eventBracketClass (indepEventRel fairCoinPiMeasure) tailInfTrueEvent ≠
        eventBracketClass (indepEventRel fairCoinPiMeasure) (fairCoinEvent 0) := by
  have hTail : MeasurableSet[eventTailField fairCoinEvent n] tailInfTrueEvent :=
    tailInfTrueEvent_measurableSet_eventTailField n
  have hPref : MeasurableSet[MeasurableSpace.generateFrom {s | ∃ i ≤ 0, fairCoinEvent i = s}]
      (fairCoinEvent 0) :=
    MeasurableSpace.measurableSet_generateFrom ⟨0, le_rfl, rfl⟩
  have hRel : indepEventRel fairCoinPiMeasure (fairCoinEvent 0) tailInfTrueEvent :=
    indepEventRel_mem_prefix_eventTailField isFiniteChoiceIndep_fairCoinEvent hPref hTail
  have hMem : fairCoinEvent 0 ∈
      eventBracketClass (indepEventRel fairCoinPiMeasure) tailInfTrueEvent :=
    mem_eventBracketClass_iff.mpr ⟨fairCoinEvent_measurableSet 0, hRel⟩
  have hNe : eventBracketClass (indepEventRel fairCoinPiMeasure) tailInfTrueEvent ≠
      eventBracketClass (indepEventRel fairCoinPiMeasure) (fairCoinEvent 0) := by
    intro heq
    have hIn : fairCoinEvent 0 ∈
        eventBracketClass (indepEventRel fairCoinPiMeasure) (fairCoinEvent 0) := by
      rw [← heq]
      exact hMem
    have h01 := (indepEventRel_self_iff (fairCoinEvent_measurableSet 0)).mp
      (mem_eventBracketClass_iff.mp hIn).2
    rcases h01 with h0 | h1
    · rw [fairCoinPiMeasure_fairCoinEvent 0] at h0
      norm_num at h0
    · rw [fairCoinPiMeasure_fairCoinEvent 0] at h1
      norm_num at h1
  exact ⟨hTail, hPref, hRel, hMem, hNe⟩

/-- On the fair i.i.d. coin sequence, every tail event `E` in `eventTailField fairCoinEvent n`
has bracket class equal to the entire `σ`-algebra `{S | MeasurableSet S}`. -/
theorem forall_tail_eventBracketClass_eq_measurable (n : ℕ) {E : Set (ℕ → Bool)}
    (hE : MeasurableSet[eventTailField fairCoinEvent n] E) :
    eventBracketClass (indepEventRel fairCoinPiMeasure) E = {S | MeasurableSet S} :=
  eventBracketClass_indepEventRel_eq_measurable_of_eventTailField
    isFiniteChoiceIndep_fairCoinEvent hE

/-- **Bracket-class counterexample (second step of Section 3 proof of Theorem 1)**: on the fair
i.i.d. coin sequence, every tail event `E` in `eventTailField fairCoinEvent n` satisfies
`eventBracketClass (indepEventRel fairCoinPiMeasure) E ≠ {∅, Set.univ, E, Eᶜ}`. -/
theorem forall_tail_eventBracketClass_ne_four_set (n : ℕ) {E : Set (ℕ → Bool)}
    (hE : MeasurableSet[eventTailField fairCoinEvent n] E) :
    eventBracketClass (indepEventRel fairCoinPiMeasure) E ≠
      ({∅, univ, E, Eᶜ} : Set (Set (ℕ → Bool))) := by
  intro heq
  have hmemAll : fairCoinEvent 0 ∈
      eventBracketClass (indepEventRel fairCoinPiMeasure) E := by
    rw [forall_tail_eventBracketClass_eq_measurable n hE]
    exact fairCoinEvent_measurableSet 0
  rw [heq] at hmemAll
  have hE01 : fairCoinPiMeasure E = 0 ∨ fairCoinPiMeasure E = 1 :=
    measure_eq_zero_or_one_of_measurableSet_eventTailField isFiniteChoiceIndep_fairCoinEvent hE
  have hEm : MeasurableSet E :=
    eventTailField_le (fun i ↦ fairCoinEvent_measurableSet i) n E hE
  have hEc01 : fairCoinPiMeasure Eᶜ = 0 ∨ fairCoinPiMeasure Eᶜ = 1 := by
    have hsum : fairCoinPiMeasure E + fairCoinPiMeasure Eᶜ = 1 := by
      rw [← measure_union disjoint_compl_right hEm.compl, Set.union_compl_self, measure_univ]
    rcases hE01 with h0 | h1
    · right
      simpa [h0] using hsum
    · left
      simpa [h1] using hsum
  have hHalf : fairCoinPiMeasure (fairCoinEvent 0) = 1 / 2 := fairCoinPiMeasure_fairCoinEvent 0
  simp only [mem_insert_iff, mem_singleton_iff] at hmemAll
  rcases hmemAll with h_empty | h_univ | h_eq | h_ceqs
  · rw [h_empty, measure_empty] at hHalf
    have hReal := congrArg ENNReal.toReal hHalf
    norm_num at hReal
  · rw [h_univ, measure_univ] at hHalf
    have hReal := congrArg ENNReal.toReal hHalf
    norm_num at hReal
  · rcases hE01 with h0 | h1
    · rw [← h_eq, hHalf] at h0
      have hReal := congrArg ENNReal.toReal h0
      norm_num at hReal
    · rw [← h_eq, hHalf] at h1
      have hReal := congrArg ENNReal.toReal h1
      norm_num at hReal
  · rcases hEc01 with h0 | h1
    · rw [← h_ceqs, hHalf] at h0
      have hReal := congrArg ENNReal.toReal h0
      norm_num at hReal
    · rw [← h_ceqs, hHalf] at h1
      have hReal := congrArg ENNReal.toReal h1
      norm_num at hReal

end InfiniteCoinWitnesses

end Papers.arxiv_2609_05048
