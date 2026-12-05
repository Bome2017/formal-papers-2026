module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Imamura, "Hallucination, abstention,
   and computable inseparability", arXiv:2604.28067 (v2), https://arxiv.org/abs/2604.28067v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_28067.TheoryResponders
public import Papers.arxiv_2604_28067.Inseparability
public import PaperLib.ModelTheory.SequentialTheory.RecursiveInseparability
public import PaperLib.ModelTheory.Arithmetic.PresburgerDecidability

/-!
# Formal Theories: Weak Arithmetic Obstructions and Presburger Arithmetic

This module formalizes the Section 4 weak-arithmetic inseparability obstructions and Presburger
arithmetic examples from Takuma Imamura, *"Hallucination, abstention, and computable
inseparability"* (`arXiv:2604.28067v2`), under standard Lean axioms. Building on
`Papers.arxiv_2604_28067.TheoryResponders` (which provides `theoremSet`, `refutationSet`,
consistency bridges, $\Sigma^0_1$ membership, and general decidable-theory responders), it
establishes $\Delta^0_1$-inseparability whenever a consistent theory `T` interprets or extends weak
arithmetic (`theoryR`, `robinsonQ`, or `paMinusTheory`), deduces via Theorem
`\ref{thm:coverage-trade-off-total}` that no computable abstaining system `(q, F)` can answer all
theorems and anti-theorems of `T` correctly (while every sound computable system must abstain
infinitely often), and instantiates the Section 4 Remark responder for Presburger arithmetic
(`Language.presburger.completeTheory ℕ` and `orderedPresburgerTheory`).

## Main declarations

- `Papers.arxiv_2604_28067.isDeltaInseparable_theoremSet_refutationSet_of_interprets_theoryR`,
  `isDeltaInseparable_theoremSet_refutationSet_of_interprets_robinsonQ`,
  `isDeltaInseparable_theoremSet_refutationSet_of_interprets_paMinusTheory`,
  `isDeltaInseparable_theoremSet_refutationSet_of_theoryR_subset`,
  `isDeltaInseparable_theoremSet_refutationSet_of_robinsonQ_subset`,
  `isDeltaInseparable_theoremSet_refutationSet_of_paMinusTheory_subset`.
- `not_computable_yes_no_of_isDeltaInseparable_theory`,
  `not_computable_yes_no_provable_of_interprets_theoryR`,
  `not_computable_yes_no_provable_of_consistent_interprets_theoryR`,
  `not_computable_yes_no_provable_of_interprets_robinsonQ`,
  `not_computable_yes_no_provable_of_interprets_paMinusTheory`,
  `not_computable_yes_no_provable_of_robinsonQ_subset`,
  `not_computable_yes_no_provable_of_paMinusTheory_subset`.
- `not_soundOn_and_completeOn_of_interprets_theoryR`,
  `not_soundOn_and_completeOn_of_consistent_interprets_theoryR`,
  `not_soundOn_and_completeOn_of_interprets_robinsonQ`,
  `not_soundOn_and_completeOn_of_interprets_paMinusTheory`,
  `infinite_abstain_of_soundOn_interprets_theoryR`,
  `formal_theory_abstention_obstruction_of_isRE_interprets_robinsonQ`,
  `formal_theory_abstention_obstruction_of_isRE_interprets_paMinusTheory`,
  `robinsonQ_abstention_obstruction`, `paMinusTheory_abstention_obstruction`.
- `presburger_completeTheory_nat_decidable_and_responder`,
  `orderedPresburgerTheory_decidable_and_responder`.

## Source correspondence

- `hallucination.tex` (Section 4):
  - Recursive inseparability of $(A_T, B_T)$ for consistent theories interpreting or extending
    `theoryR`, `robinsonQ`, or `paMinusTheory` (discrete ordered semirings):
    `isDeltaInseparable_theoremSet_refutationSet_of_interprets_theoryR`,
    `isDeltaInseparable_theoremSet_refutationSet_of_interprets_robinsonQ`,
    `isDeltaInseparable_theoremSet_refutationSet_of_interprets_paMinusTheory`,
    `isDeltaInseparable_theoremSet_refutationSet_of_theoryR_subset`,
    `isDeltaInseparable_theoremSet_refutationSet_of_robinsonQ_subset`,
    `isDeltaInseparable_theoremSet_refutationSet_of_paMinusTheory_subset`.
  - Application of `Theorem \ref{thm:coverage-trade-off-total}`:
    `not_computable_yes_no_of_isDeltaInseparable_theory`,
    `not_computable_yes_no_provable_of_interprets_theoryR`,
    `not_computable_yes_no_provable_of_consistent_interprets_theoryR`,
    `not_computable_yes_no_provable_of_interprets_robinsonQ`,
    `not_computable_yes_no_provable_of_interprets_paMinusTheory`,
    `not_computable_yes_no_provable_of_robinsonQ_subset`,
    `not_computable_yes_no_provable_of_paMinusTheory_subset`,
    `not_soundOn_and_completeOn_of_interprets_theoryR`,
    `not_soundOn_and_completeOn_of_consistent_interprets_theoryR`,
    `not_soundOn_and_completeOn_of_interprets_robinsonQ`,
    `not_soundOn_and_completeOn_of_interprets_paMinusTheory`,
    `infinite_abstain_of_soundOn_interprets_theoryR`,
    `formal_theory_abstention_obstruction_of_isRE_interprets_robinsonQ`,
    `formal_theory_abstention_obstruction_of_isRE_interprets_paMinusTheory`,
    `robinsonQ_abstention_obstruction`, `paMinusTheory_abstention_obstruction`.
  - Section 4 `Remark` (Presburger arithmetic decidability and computable responders):
    `presburger_completeTheory_nat_decidable_and_responder`,
    `orderedPresburgerTheory_decidable_and_responder`.
-/

public section

namespace Papers.arxiv_2604_28067

open FirstOrder FirstOrder.Language TauCeti.ArithmeticalHierarchy

/-! ### Recursive inseparability and abstention obstruction for formal theories -/

section InseparableTheories

variable {L : Language.{0, 0}} [ComputableLanguage L]

/-- Any consistent theory interpreting `theoryR` has $\Delta^0_1$-inseparable theorem and
refutation sets. -/
theorem isDeltaInseparable_theoremSet_refutationSet_of_interprets_theoryR {T : L.Theory}
    (hsat : T.IsSatisfiable) (hI : T.Interprets Arithmetic.theoryR) :
    Set.IsDeltaInseparable (∅ : Set ℕ) 1 (theoremSet T) (refutationSet T) := by
  rw [theoremSet_def, refutationSet_def]
  exact Theory.isDeltaInseparable_consequenceCodes_refutationCodes hsat hI

/-- Any consistent theory interpreting Robinson arithmetic `robinsonQ` has
$\Delta^0_1$-inseparable theorem and refutation sets. -/
theorem isDeltaInseparable_theoremSet_refutationSet_of_interprets_robinsonQ {T : L.Theory}
    (hsat : T.IsSatisfiable) (hI : T.Interprets Arithmetic.robinsonQ) :
    Set.IsDeltaInseparable (∅ : Set ℕ) 1 (theoremSet T) (refutationSet T) :=
  isDeltaInseparable_theoremSet_refutationSet_of_interprets_theoryR hsat
    (Theory.Interprets.of_interprets_robinsonQ hI)

/-- Any consistent theory interpreting `paMinusTheory` (discrete ordered semirings) has
$\Delta^0_1$-inseparable theorem and refutation sets. -/
theorem isDeltaInseparable_theoremSet_refutationSet_of_interprets_paMinusTheory {T : L.Theory}
    (hsat : T.IsSatisfiable) (hI : T.Interprets Arithmetic.paMinusTheory) :
    Set.IsDeltaInseparable (∅ : Set ℕ) 1 (theoremSet T) (refutationSet T) :=
  isDeltaInseparable_theoremSet_refutationSet_of_interprets_theoryR hsat
    (Theory.Interprets.of_interprets_paMinusTheory hI)

/-- Any consistent extension of `theoryR` has $\Delta^0_1$-inseparable theorem and refutation
sets. -/
theorem isDeltaInseparable_theoremSet_refutationSet_of_theoryR_subset
    {T : Language.arithmetic.Theory} (hsat : T.IsSatisfiable)
    (hsub : Arithmetic.theoryR ⊆ T) :
    Set.IsDeltaInseparable (∅ : Set ℕ) 1 (theoremSet T) (refutationSet T) := by
  rw [theoremSet_def, refutationSet_def]
  exact Set.isDeltaInseparable_empty_one_iff_computablyInseparable.mpr
    (Theory.computablyInseparable_consequenceCodes_refutationCodes_of_theoryR_subset hsat hsub)

/-- Any consistent extension of Robinson arithmetic `robinsonQ` has $\Delta^0_1$-inseparable
theorem and refutation sets. -/
theorem isDeltaInseparable_theoremSet_refutationSet_of_robinsonQ_subset
    {T : Language.arithmetic.Theory} (hsat : T.IsSatisfiable)
    (hsub : Arithmetic.robinsonQ ⊆ T) :
    Set.IsDeltaInseparable (∅ : Set ℕ) 1 (theoremSet T) (refutationSet T) := by
  rw [theoremSet_def, refutationSet_def]
  exact Set.isDeltaInseparable_empty_one_iff_computablyInseparable.mpr
    (Theory.computablyInseparable_consequenceCodes_refutationCodes_of_robinsonQ_subset hsat hsub)

/-- Any consistent extension of `paMinusTheory` has $\Delta^0_1$-inseparable theorem and
refutation sets. -/
theorem isDeltaInseparable_theoremSet_refutationSet_of_paMinusTheory_subset
    {T : Language.arithmetic.Theory} (hsat : T.IsSatisfiable)
    (hsub : Arithmetic.paMinusTheory ⊆ T) :
    Set.IsDeltaInseparable (∅ : Set ℕ) 1 (theoremSet T) (refutationSet T) := by
  rw [theoremSet_def, refutationSet_def]
  exact Set.isDeltaInseparable_empty_one_iff_computablyInseparable.mpr
    (Theory.computablyInseparable_consequenceCodes_refutationCodes_of_paMinusTheory_subset
      hsat hsub)

/-- If `(theoremSet T, refutationSet T)` is $\Delta^0_1$-inseparable, then no computable pair
`(q, F)` outputs `.yes` on all `theoremSet T` and `.no` on all `refutationSet T`. -/
theorem not_computable_yes_no_of_isDeltaInseparable_theory {α : Type*} [Primcodable α]
    {T : L.Theory}
    (hinsep : Set.IsDeltaInseparable (∅ : Set ℕ) 1 (theoremSet T) (refutationSet T)) :
    ¬ ∃ (q : ℕ → List α) (F : List α → Answer),
      Computable q ∧ Computable F ∧
      (∀ x ∈ theoremSet T, F (q x) = .yes) ∧
      (∀ x ∈ refutationSet T, F (q x) = .no) := by
  rintro ⟨q, F, hq, hF, hA, hB⟩
  exact (not_isDelta_one_yesSet_and_not_computable_of_yes_no hinsep hq hA hB).2 hF

/-- **Section 4 abstention impossibility (semantic/syntactic Gödel codes).** For any consistent
theory `T` interpreting `theoryR` and any `[Primcodable α]`, there is no computable pair `(q, F)`
with `F (q ⌈φ⌉) = .yes` whenever `T ⊢ φ` and `F (q ⌈φ⌉) = .no` whenever `T ⊢ ¬φ`. -/
theorem not_computable_yes_no_provable_of_interprets_theoryR {α : Type*} [Primcodable α]
    {T : L.Theory} (hsat : T.IsSatisfiable) (hI : T.Interprets Arithmetic.theoryR) :
    ¬ ∃ (q : ℕ → List α) (F : List α → Answer),
      Computable q ∧ Computable F ∧
      (∀ σ : L.Sentence, T.Provable σ → F (q (encodeSentence σ)) = .yes) ∧
      (∀ σ : L.Sentence, T.Provable (∼σ) → F (q (encodeSentence σ)) = .no) := by
  rintro ⟨q, F, hq, hF, hA, hB⟩
  have hinsep := isDeltaInseparable_theoremSet_refutationSet_of_interprets_theoryR hsat hI
  refine not_computable_yes_no_of_isDeltaInseparable_theory hinsep ⟨q, F, hq, hF, ?_, ?_⟩
  · rintro x hx
    obtain ⟨σ, hσ, rfl⟩ := (mem_theoremSet_iff_provable (T := T)).mp hx
    exact hA σ hσ
  · rintro x hx
    obtain ⟨σ, hσ, rfl⟩ := (mem_refutationSet_iff_provable (T := T)).mp hx
    exact hB σ hσ

/-- For any syntactically consistent theory `T` (`¬ T.Provable ⊥`) interpreting `theoryR` and any
`[Primcodable α]`, there is no computable pair `(q, F)` with `F (q ⌈φ⌉) = .yes` whenever `T ⊢ φ`
and `F (q ⌈φ⌉) = .no` whenever `T ⊢ ¬φ`. -/
theorem not_computable_yes_no_provable_of_consistent_interprets_theoryR
    {α : Type*} [Primcodable α] {T : L.Theory}
    (hcons : ¬ T.Provable (⊥ : L.Sentence)) (hI : T.Interprets Arithmetic.theoryR) :
    ¬ ∃ (q : ℕ → List α) (F : List α → Answer),
      Computable q ∧ Computable F ∧
      (∀ σ : L.Sentence, T.Provable σ → F (q (encodeSentence σ)) = .yes) ∧
      (∀ σ : L.Sentence, T.Provable (∼σ) → F (q (encodeSentence σ)) = .no) :=
  not_computable_yes_no_provable_of_interprets_theoryR
    (not_provable_bot_iff_isSatisfiable.mp hcons) hI

/-- No computable pair `(q, F)` can answer `.yes` on all theorems and `.no` on all refutable
sentences of a consistent theory `T` interpreting Robinson arithmetic `robinsonQ`. -/
theorem not_computable_yes_no_provable_of_interprets_robinsonQ {α : Type*} [Primcodable α]
    {T : L.Theory} (hsat : T.IsSatisfiable) (hI : T.Interprets Arithmetic.robinsonQ) :
    ¬ ∃ (q : ℕ → List α) (F : List α → Answer),
      Computable q ∧ Computable F ∧
      (∀ σ : L.Sentence, T.Provable σ → F (q (encodeSentence σ)) = .yes) ∧
      (∀ σ : L.Sentence, T.Provable (∼σ) → F (q (encodeSentence σ)) = .no) :=
  not_computable_yes_no_provable_of_interprets_theoryR hsat
    (Theory.Interprets.of_interprets_robinsonQ hI)

/-- No computable pair `(q, F)` can answer `.yes` on all theorems and `.no` on all refutable
sentences of a consistent theory `T` interpreting `paMinusTheory` (discrete ordered semirings).
-/
theorem not_computable_yes_no_provable_of_interprets_paMinusTheory {α : Type*} [Primcodable α]
    {T : L.Theory} (hsat : T.IsSatisfiable) (hI : T.Interprets Arithmetic.paMinusTheory) :
    ¬ ∃ (q : ℕ → List α) (F : List α → Answer),
      Computable q ∧ Computable F ∧
      (∀ σ : L.Sentence, T.Provable σ → F (q (encodeSentence σ)) = .yes) ∧
      (∀ σ : L.Sentence, T.Provable (∼σ) → F (q (encodeSentence σ)) = .no) :=
  not_computable_yes_no_provable_of_interprets_theoryR hsat
    (Theory.Interprets.of_interprets_paMinusTheory hI)

/-- Extension specialization for consistent theories containing Robinson arithmetic `robinsonQ`.
-/
theorem not_computable_yes_no_provable_of_robinsonQ_subset {α : Type*} [Primcodable α]
    {T : Language.arithmetic.Theory} (hsat : T.IsSatisfiable)
    (hsub : Arithmetic.robinsonQ ⊆ T) :
    ¬ ∃ (q : ℕ → List α) (F : List α → Answer),
      Computable q ∧ Computable F ∧
      (∀ σ : Language.arithmetic.Sentence, T.Provable σ → F (q (encodeSentence σ)) = .yes) ∧
      (∀ σ : Language.arithmetic.Sentence, T.Provable (∼σ) → F (q (encodeSentence σ)) = .no) :=
  not_computable_yes_no_provable_of_interprets_theoryR hsat
    ((Theory.Interprets.of_interprets_robinsonQ (Theory.Interprets.refl _)).mono_left hsub)

/-- Extension specialization for consistent theories containing `paMinusTheory`. -/
theorem not_computable_yes_no_provable_of_paMinusTheory_subset {α : Type*} [Primcodable α]
    {T : Language.arithmetic.Theory} (hsat : T.IsSatisfiable)
    (hsub : Arithmetic.paMinusTheory ⊆ T) :
    ¬ ∃ (q : ℕ → List α) (F : List α → Answer),
      Computable q ∧ Computable F ∧
      (∀ σ : Language.arithmetic.Sentence, T.Provable σ → F (q (encodeSentence σ)) = .yes) ∧
      (∀ σ : Language.arithmetic.Sentence, T.Provable (∼σ) → F (q (encodeSentence σ)) = .no) :=
  not_computable_yes_no_provable_of_interprets_theoryR hsat
    ((Theory.Interprets.of_interprets_paMinusTheory (Theory.Interprets.refl _)).mono_left hsub)

/-- **Total coverage trade-off for formal theories.** Whenever `T` is consistent and interprets
`theoryR`, for any separator `S` of `(theoremSet T, refutationSet T)` and computable query encoding
`q`, no computable system `F` can be both sound for `S` and complete on
`theoremSet T ∪ refutationSet T`. -/
theorem not_soundOn_and_completeOn_of_interprets_theoryR {α : Type*} [Primcodable α]
    {T : L.Theory} (hsat : T.IsSatisfiable) (hI : T.Interprets Arithmetic.theoryR)
    {S : Set ℕ} (hsep : S.Separates (theoremSet T) (refutationSet T))
    {q : ℕ → List α} (hq : Computable q) {F : List α → Answer} (hF : Computable F) :
    ¬ (IsSoundOn q S F ∧ IsCompleteOn q (theoremSet T ∪ refutationSet T) F) :=
  not_soundOn_and_completeOn_of_computable
    (isDeltaInseparable_theoremSet_refutationSet_of_interprets_theoryR hsat hI) hsep hq hF

/-- Syntactic-consistency version of `not_soundOn_and_completeOn_of_interprets_theoryR`: if
`¬ T.Provable ⊥` and `T` interprets `theoryR`, no computable `(q, F)` can be both sound for a
separator `S` and complete on `theoremSet T ∪ refutationSet T`. -/
theorem not_soundOn_and_completeOn_of_consistent_interprets_theoryR {α : Type*} [Primcodable α]
    {T : L.Theory} (hcons : ¬ T.Provable (⊥ : L.Sentence))
    (hI : T.Interprets Arithmetic.theoryR)
    {S : Set ℕ} (hsep : S.Separates (theoremSet T) (refutationSet T))
    {q : ℕ → List α} (hq : Computable q) {F : List α → Answer} (hF : Computable F) :
    ¬ (IsSoundOn q S F ∧ IsCompleteOn q (theoremSet T ∪ refutationSet T) F) :=
  not_soundOn_and_completeOn_of_interprets_theoryR
    (not_provable_bot_iff_isSatisfiable.mp hcons) hI hsep hq hF

/-- Total coverage trade-off for any consistent theory `T` interpreting Robinson arithmetic
`robinsonQ`. -/
theorem not_soundOn_and_completeOn_of_interprets_robinsonQ {α : Type*} [Primcodable α]
    {T : L.Theory} (hsat : T.IsSatisfiable) (hI : T.Interprets Arithmetic.robinsonQ)
    {S : Set ℕ} (hsep : S.Separates (theoremSet T) (refutationSet T))
    {q : ℕ → List α} (hq : Computable q) {F : List α → Answer} (hF : Computable F) :
    ¬ (IsSoundOn q S F ∧ IsCompleteOn q (theoremSet T ∪ refutationSet T) F) :=
  not_soundOn_and_completeOn_of_interprets_theoryR hsat
    (Theory.Interprets.of_interprets_robinsonQ hI) hsep hq hF

/-- Total coverage trade-off for any consistent theory `T` interpreting `paMinusTheory` (discrete
ordered semirings). -/
theorem not_soundOn_and_completeOn_of_interprets_paMinusTheory {α : Type*} [Primcodable α]
    {T : L.Theory} (hsat : T.IsSatisfiable) (hI : T.Interprets Arithmetic.paMinusTheory)
    {S : Set ℕ} (hsep : S.Separates (theoremSet T) (refutationSet T))
    {q : ℕ → List α} (hq : Computable q) {F : List α → Answer} (hF : Computable F) :
    ¬ (IsSoundOn q S F ∧ IsCompleteOn q (theoremSet T ∪ refutationSet T) F) :=
  not_soundOn_and_completeOn_of_interprets_theoryR hsat
    (Theory.Interprets.of_interprets_paMinusTheory hI) hsep hq hF

/-- Every computable system that is sound for a separator `S` of `(theoremSet T, refutationSet T)`
(in particular `S = (refutationSet T)ᶜ`) must abstain on infinitely many `T`-settled sentence codes
whenever `T` is consistent and interprets `theoryR`. -/
theorem infinite_abstain_of_soundOn_interprets_theoryR {α : Type*} [Primcodable α]
    {T : L.Theory} (hsat : T.IsSatisfiable) (hI : T.Interprets Arithmetic.theoryR)
    {S : Set ℕ} (hsep : S.Separates (theoremSet T) (refutationSet T))
    {q : ℕ → List α} (hq : Computable q) {F : List α → Answer} (hF : Computable F)
    (hsound : IsSoundOn q S F) :
    {x ∈ theoremSet T ∪ refutationSet T | F (q x) = .abstain}.Infinite :=
  infinite_abstain_of_soundOn_of_computable
    (isDeltaInseparable_theoremSet_refutationSet_of_interprets_theoryR hsat hI) hsep hq hF hsound

/-- Full Section 4 summary for any consistent recursively enumerable theory `T` interpreting
Robinson arithmetic `robinsonQ`: disjointness, $\Sigma^0_1$ / r.e. definability,
$\Delta^0_1$-inseparability, nonexistence of computable `(q, F)` with `.yes`/`.no` coverage, and
infinite abstentions for every sound computable system. -/
theorem formal_theory_abstention_obstruction_of_isRE_interprets_robinsonQ
    (α : Type*) [Primcodable α] {T : L.Theory} (hsat : T.IsSatisfiable) (hRE : T.IsRE)
    (hI : T.Interprets Arithmetic.robinsonQ) :
    Disjoint (theoremSet T) (refutationSet T) ∧
      IsSigma (∅ : Set ℕ) 1 (· ∈ theoremSet T) ∧
      IsSigma (∅ : Set ℕ) 1 (· ∈ refutationSet T) ∧
      Set.IsDeltaInseparable (∅ : Set ℕ) 1 (theoremSet T) (refutationSet T) ∧
      (¬ ∃ (q : ℕ → List α) (F : List α → Answer),
        Computable q ∧ Computable F ∧
        (∀ σ : L.Sentence, T.Provable σ → F (q (encodeSentence σ)) = .yes) ∧
        (∀ σ : L.Sentence, T.Provable (∼σ) → F (q (encodeSentence σ)) = .no)) ∧
      (∀ (S : Set ℕ) (q : ℕ → List α) (F : List α → Answer),
        S.Separates (theoremSet T) (refutationSet T) → Computable q → Computable F →
        IsSoundOn q S F → {x ∈ theoremSet T ∪ refutationSet T | F (q x) = .abstain}.Infinite) :=
  ⟨disjoint_theoremSet_refutationSet_of_isSatisfiable hsat,
    isSigma_one_theoremSet_of_isRE hRE,
    isSigma_one_refutationSet_of_isRE hRE,
    isDeltaInseparable_theoremSet_refutationSet_of_interprets_robinsonQ hsat hI,
    not_computable_yes_no_provable_of_interprets_robinsonQ hsat hI,
    fun _ _ _ hsep hq hF hsound ↦ infinite_abstain_of_soundOn_interprets_theoryR
      hsat (Theory.Interprets.of_interprets_robinsonQ hI) hsep hq hF hsound⟩

/-- Full Section 4 summary for any consistent recursively enumerable theory `T` interpreting
`paMinusTheory` (first-order discrete ordered semirings). -/
theorem formal_theory_abstention_obstruction_of_isRE_interprets_paMinusTheory
    (α : Type*) [Primcodable α] {T : L.Theory} (hsat : T.IsSatisfiable) (hRE : T.IsRE)
    (hI : T.Interprets Arithmetic.paMinusTheory) :
    Disjoint (theoremSet T) (refutationSet T) ∧
      IsSigma (∅ : Set ℕ) 1 (· ∈ theoremSet T) ∧
      IsSigma (∅ : Set ℕ) 1 (· ∈ refutationSet T) ∧
      Set.IsDeltaInseparable (∅ : Set ℕ) 1 (theoremSet T) (refutationSet T) ∧
      (¬ ∃ (q : ℕ → List α) (F : List α → Answer),
        Computable q ∧ Computable F ∧
        (∀ σ : L.Sentence, T.Provable σ → F (q (encodeSentence σ)) = .yes) ∧
        (∀ σ : L.Sentence, T.Provable (∼σ) → F (q (encodeSentence σ)) = .no)) ∧
      (∀ (S : Set ℕ) (q : ℕ → List α) (F : List α → Answer),
        S.Separates (theoremSet T) (refutationSet T) → Computable q → Computable F →
        IsSoundOn q S F → {x ∈ theoremSet T ∪ refutationSet T | F (q x) = .abstain}.Infinite) :=
  ⟨disjoint_theoremSet_refutationSet_of_isSatisfiable hsat,
    isSigma_one_theoremSet_of_isRE hRE,
    isSigma_one_refutationSet_of_isRE hRE,
    isDeltaInseparable_theoremSet_refutationSet_of_interprets_paMinusTheory hsat hI,
    not_computable_yes_no_provable_of_interprets_paMinusTheory hsat hI,
    fun _ _ _ hsep hq hF hsound ↦ infinite_abstain_of_soundOn_interprets_theoryR
      hsat (Theory.Interprets.of_interprets_paMinusTheory hI) hsep hq hF hsound⟩

private theorem isRE_of_finite {T : L.Theory} (hT : T.Finite) : T.IsRE := by
  classical
  let l : List ℕ := hT.toFinset.toList.map encodeSentence
  have hc : ComputablePred fun c : ℕ ↦ c ∈ l :=
    ((PrimrecRel.exists_mem_list (R := fun (a b : ℕ) ↦ a = b) Primrec.eq).comp
      (Primrec.const l) Primrec.id).computablePred.of_eq fun _ ↦ by simp
  rw [Theory.isRE_iff]
  exact hc.to_re.of_eq fun c ↦ by
    simp only [l, List.mem_map, Finset.mem_toList, Set.Finite.mem_toFinset, theoryCodes_iff]

/-- Concrete Section 4 witness: Robinson arithmetic `robinsonQ` satisfies the full abstention
obstruction over any `[Primcodable α]` alphabet. -/
theorem robinsonQ_abstention_obstruction (α : Type*) [Primcodable α] :
    Disjoint (theoremSet Arithmetic.robinsonQ) (refutationSet Arithmetic.robinsonQ) ∧
      Set.IsDeltaInseparable (∅ : Set ℕ) 1
        (theoremSet Arithmetic.robinsonQ) (refutationSet Arithmetic.robinsonQ) ∧
      (¬ ∃ (q : ℕ → List α) (F : List α → Answer),
        Computable q ∧ Computable F ∧
        (∀ σ : Language.arithmetic.Sentence,
          Arithmetic.robinsonQ.Provable σ → F (q (encodeSentence σ)) = .yes) ∧
        (∀ σ : Language.arithmetic.Sentence,
          Arithmetic.robinsonQ.Provable (∼σ) → F (q (encodeSentence σ)) = .no)) := by
  have h := formal_theory_abstention_obstruction_of_isRE_interprets_robinsonQ α
    (T := Arithmetic.robinsonQ) (Theory.Model.isSatisfiable ℕ)
    (isRE_of_finite Arithmetic.robinsonQ_finite) (Theory.Interprets.refl _)
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- Concrete Section 4 witness: `paMinusTheory` ($\mathsf{PA}^-$, discrete ordered semirings)
satisfies the full abstention obstruction over any `[Primcodable α]` alphabet. -/
theorem paMinusTheory_abstention_obstruction (α : Type*) [Primcodable α] :
    Disjoint (theoremSet Arithmetic.paMinusTheory) (refutationSet Arithmetic.paMinusTheory) ∧
      Set.IsDeltaInseparable (∅ : Set ℕ) 1
        (theoremSet Arithmetic.paMinusTheory) (refutationSet Arithmetic.paMinusTheory) ∧
      (¬ ∃ (q : ℕ → List α) (F : List α → Answer),
        Computable q ∧ Computable F ∧
        (∀ σ : Language.arithmetic.Sentence,
          Arithmetic.paMinusTheory.Provable σ → F (q (encodeSentence σ)) = .yes) ∧
        (∀ σ : Language.arithmetic.Sentence,
          Arithmetic.paMinusTheory.Provable (∼σ) → F (q (encodeSentence σ)) = .no)) := by
  have h := formal_theory_abstention_obstruction_of_isRE_interprets_paMinusTheory α
    (T := Arithmetic.paMinusTheory) (Theory.Model.isSatisfiable ℕ)
    (isRE_of_finite Arithmetic.paMinusTheory_finite) (Theory.Interprets.refl _)
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.1⟩

end InseparableTheories

/-! ### Decidable theories: Presburger arithmetic -/

section PresburgerTheories

/-- **Presburger arithmetic (`(ℕ, 0, 1, +)`).** The theorem and refutation sets of
`Language.presburger.completeTheory ℕ` are decidable (not $\Delta^0_1$-inseparable), and there
exists a computable responder `(q, F)` sound and complete on all Presburger sentences. -/
theorem presburger_completeTheory_nat_decidable_and_responder :
    ComputablePred (· ∈ theoremSet (Language.presburger.completeTheory ℕ)) ∧
      ComputablePred (· ∈ refutationSet (Language.presburger.completeTheory ℕ)) ∧
      ¬ Set.IsDeltaInseparable (∅ : Set ℕ) 1
        (theoremSet (Language.presburger.completeTheory ℕ))
        (refutationSet (Language.presburger.completeTheory ℕ)) ∧
      ∃ (q : ℕ → List Bool) (F : List Bool → Answer),
        Computable q ∧ Function.Injective q ∧ Computable F ∧
        IsSoundOn q (theoremSet (Language.presburger.completeTheory ℕ)) F ∧
        IsCompleteOn q {n | isSentenceCode Language.presburger n} F :=
  decidable_and_responder_of_theory (Theory.Model.isSatisfiable ℕ)
    (completeTheory_isComplete ℕ) Language.presburger.completeTheory_nat_isDecidable

/-- **Ordered Presburger arithmetic (`(ℕ, 0, 1, +, ≤)`).** `orderedPresburgerTheory` has
decidable theorem and refutation sets and admits a computable responder sound and complete on all
sentences. -/
theorem orderedPresburgerTheory_decidable_and_responder :
    ComputablePred (· ∈ theoremSet OrderedPresburger.orderedPresburgerTheory) ∧
      ComputablePred (· ∈ refutationSet OrderedPresburger.orderedPresburgerTheory) ∧
      ¬ Set.IsDeltaInseparable (∅ : Set ℕ) 1
        (theoremSet OrderedPresburger.orderedPresburgerTheory)
        (refutationSet OrderedPresburger.orderedPresburgerTheory) ∧
      ∃ (q : ℕ → List Bool) (F : List Bool → Answer),
        Computable q ∧ Function.Injective q ∧ Computable F ∧
        IsSoundOn q (theoremSet OrderedPresburger.orderedPresburgerTheory) F ∧
        IsCompleteOn q {n | isSentenceCode Language.orderedPresburger n} F :=
  decidable_and_responder_of_theory (Theory.Model.isSatisfiable ℕ)
    OrderedPresburger.orderedPresburgerTheory_isComplete
    OrderedPresburger.orderedPresburgerTheory_isDecidable

end PresburgerTheories

end Papers.arxiv_2604_28067
