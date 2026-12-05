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

public import Papers.arxiv_2604_28067.Model
public import PaperLib.ModelTheory.SequentialTheory.RecursiveInseparability

import PaperLib.ModelTheory.Decidability.EffectiveProof

/-!
# Formal Theory Sets and Decidable-Theory Responders

This module formalizes the core Section 4 theory definitions and decidability infrastructure from
Takuma Imamura, *"Hallucination, abstention, and computable inseparability"* (`arXiv:2604.28067v2`),
under standard Lean axioms. For any first-order theory `T` in an effectively encoded language `L`,
it defines the Gödel-code sets `theoremSet T` (`A_T`) and `refutationSet T` (`B_T`), establishes
the syntactic consistency bridge (`¬ T.Provable ⊥ ↔ T.IsSatisfiable`), disjointness, separation,
$\Sigma^0_1$ / r.e. membership for recursively enumerable theories, and $\Delta^0_1$ classification
and computable sound/complete responders for decidable theories.

## Main declarations

- `Papers.arxiv_2604_28067.not_provable_bot_iff_isSatisfiable`,
  `isSatisfiable_iff_not_provable_bot_theory`: syntactic consistency vs. satisfiability bridges.
- `theoremSet`, `theoremSet_def`, `mem_theoremSet_iff`, `encodeSentence_mem_theoremSet_iff`,
  `mem_theoremSet_iff_provable`, `encodeSentence_mem_theoremSet_iff_provable`: Gödel code set
  `A_T = {⌈φ⌉ | T ⊢ φ}` and its semantic and proof-theoretic characterizations.
- `refutationSet`, `refutationSet_def`, `mem_refutationSet_iff`,
  `encodeSentence_mem_refutationSet_iff`, `mem_refutationSet_iff_provable`,
  `encodeSentence_mem_refutationSet_iff_provable`: Gödel code set `B_T = {⌈φ⌉ | T ⊢ ¬φ}` and
  its semantic and proof-theoretic characterizations.
- `disjoint_theoremSet_refutationSet_of_isSatisfiable`,
  `separates_compl_refutationSet_of_isSatisfiable`,
  `disjoint_theoremSet_refutationSet_of_not_provable_bot`,
  `separates_compl_refutationSet_of_not_provable_bot`, `rePred_theoremSet_of_isRE`,
  `rePred_refutationSet_of_isRE`, `isSigma_one_theoremSet_of_isRE`,
  `isSigma_one_refutationSet_of_isRE`.
- `computablePred_theoremSet_of_isDecidable`, `computablePred_refutationSet_of_isDecidable`,
  `isDelta_one_theoremSet_of_isDecidable`, `isDelta_one_refutationSet_of_isDecidable`,
  `not_isDeltaInseparable_theoremSet_refutationSet_of_isDecidable`,
  `exists_computable_responder_of_isDecidable`,
  `exists_computable_complete_responder_of_isDecidable`, `completeTheory_isComplete`,
  `decidable_and_responder_of_theory`.

## Source correspondence

- `hallucination.tex` (Section 4):
  - Consistency (`¬ T ⊢ ⊥ ↔ T.IsSatisfiable`) and definitions of
    $A_T = \{\lceil \varphi \rceil \mid T \vdash \varphi\}$ and
    $B_T = \{\lceil \varphi \rceil \mid T \vdash \neg \varphi\}$:
    `not_provable_bot_iff_isSatisfiable`, `isSatisfiable_iff_not_provable_bot_theory`,
    `theoremSet`, `refutationSet`, `mem_theoremSet_iff_provable`, `mem_refutationSet_iff_provable`.
  - Disjointness and $\Sigma^0_1$ / r.e. definability of $(A_T, B_T)$ for consistent RE theories:
    `disjoint_theoremSet_refutationSet_of_isSatisfiable`,
    `disjoint_theoremSet_refutationSet_of_not_provable_bot`, `rePred_theoremSet_of_isRE`,
    `rePred_refutationSet_of_isRE`, `isSigma_one_theoremSet_of_isRE`,
    `isSigma_one_refutationSet_of_isRE`.
  - Section 4 `Remark` (general decidable theories, $\Delta^0_1$ membership, and computable
    responders): `computablePred_theoremSet_of_isDecidable`,
    `computablePred_refutationSet_of_isDecidable`, `isDelta_one_theoremSet_of_isDecidable`,
    `isDelta_one_refutationSet_of_isDecidable`,
    `not_isDeltaInseparable_theoremSet_refutationSet_of_isDecidable`,
    `exists_computable_responder_of_isDecidable`,
    `exists_computable_complete_responder_of_isDecidable`, `completeTheory_isComplete`,
    `decidable_and_responder_of_theory`.
-/

public section

namespace Papers.arxiv_2604_28067

open FirstOrder FirstOrder.Language TauCeti.ArithmeticalHierarchy

/-! ### Theorem and refutation sets of a formal theory -/

section TheoremAndRefutationSets

/-- A first-order theory `T` is syntactically consistent (`¬ T.Provable ⊥`) if and only if it is
satisfiable (`T.IsSatisfiable`). -/
theorem not_provable_bot_iff_isSatisfiable {L : Language} {T : L.Theory} :
    ¬ T.Provable (⊥ : L.Sentence) ↔ T.IsSatisfiable :=
  (Theory.isSatisfiable_iff_not_provable_bot T).symm

/-- A first-order theory `T` is satisfiable (`T.IsSatisfiable`) if and only if it is syntactically
consistent (`¬ T.Provable ⊥`). -/
theorem isSatisfiable_iff_not_provable_bot_theory {L : Language} (T : L.Theory) :
    T.IsSatisfiable ↔ ¬ T.Provable (⊥ : L.Sentence) :=
  Theory.isSatisfiable_iff_not_provable_bot T

variable {L : Language.{0, 0}} [ComputableLanguage L]

/-- The set `A_T := {⌈φ⌉ | T ⊢ φ}` of Gödel codes of sentences provable in (equivalently
semantically entailed by) theory `T`. -/
def theoremSet (T : L.Theory) : Set ℕ :=
  {n | T.consequenceCodes n}

/-- Definitional unfolding of `theoremSet`. -/
theorem theoremSet_def (T : L.Theory) :
    theoremSet T = {n | T.consequenceCodes n} := by rfl

/-- Membership in `theoremSet T`. -/
@[simp, grind =]
theorem mem_theoremSet_iff {T : L.Theory} {n : ℕ} :
    n ∈ theoremSet T ↔ T.consequenceCodes n := Iff.rfl

/-- A sentence code `encodeSentence σ` lies in `theoremSet T` iff `T ⊨ᵇ σ`. -/
theorem encodeSentence_mem_theoremSet_iff {T : L.Theory} {σ : L.Sentence} :
    encodeSentence σ ∈ theoremSet T ↔ T ⊨ᵇ σ :=
  T.consequenceCodes_encodeSentence_iff σ

/-- Syntactic (`T.Provable`) characterization of `theoremSet T`. -/
theorem mem_theoremSet_iff_provable {T : L.Theory} {n : ℕ} :
    n ∈ theoremSet T ↔ ∃ σ : L.Sentence, T.Provable σ ∧ encodeSentence σ = n :=
  T.consequenceCodes_iff_provable n

/-- A sentence code `encodeSentence σ` lies in `theoremSet T` iff `T.Provable σ`. -/
theorem encodeSentence_mem_theoremSet_iff_provable {T : L.Theory} {σ : L.Sentence} :
    encodeSentence σ ∈ theoremSet T ↔ T.Provable σ :=
  (encodeSentence_mem_theoremSet_iff (T := T)).trans (Theory.provable_iff_models T σ).symm

/-- The set `B_T := {⌈φ⌉ | T ⊢ ¬φ}` of Gödel codes of sentences refutable in theory `T`. -/
def refutationSet (T : L.Theory) : Set ℕ :=
  {n | T.refutationCodes n}

/-- Definitional unfolding of `refutationSet`. -/
theorem refutationSet_def (T : L.Theory) :
    refutationSet T = {n | T.refutationCodes n} := by rfl

/-- Membership in `refutationSet T`. -/
@[simp, grind =]
theorem mem_refutationSet_iff {T : L.Theory} {n : ℕ} :
    n ∈ refutationSet T ↔ T.refutationCodes n := Iff.rfl

/-- A sentence code `encodeSentence σ` lies in `refutationSet T` iff `T ⊨ᵇ ∼σ`. -/
theorem encodeSentence_mem_refutationSet_iff {T : L.Theory} {σ : L.Sentence} :
    encodeSentence σ ∈ refutationSet T ↔ T ⊨ᵇ ∼σ :=
  T.refutationCodes_encodeSentence_iff σ

/-- Syntactic (`T.Provable (∼σ)`) characterization of `refutationSet T`. -/
theorem mem_refutationSet_iff_provable {T : L.Theory} {n : ℕ} :
    n ∈ refutationSet T ↔ ∃ σ : L.Sentence, T.Provable (∼σ) ∧ encodeSentence σ = n :=
  T.refutationCodes_iff_provable n

/-- A sentence code `encodeSentence σ` lies in `refutationSet T` iff `T.Provable (∼σ)`. -/
theorem encodeSentence_mem_refutationSet_iff_provable {T : L.Theory} {σ : L.Sentence} :
    encodeSentence σ ∈ refutationSet T ↔ T.Provable (∼σ) :=
  (encodeSentence_mem_refutationSet_iff (T := T)).trans (Theory.provable_iff_models T (∼σ)).symm

/-- If `T` is satisfiable (consistent), `theoremSet T` and `refutationSet T` are disjoint. -/
theorem disjoint_theoremSet_refutationSet_of_isSatisfiable {T : L.Theory}
    (hsat : T.IsSatisfiable) : Disjoint (theoremSet T) (refutationSet T) :=
  Theory.disjoint_consequenceCodes_refutationCodes_of_isSatisfiable hsat

/-- When `T` is satisfiable, `(refutationSet T)ᶜ` separates `theoremSet T` from
`refutationSet T`. -/
theorem separates_compl_refutationSet_of_isSatisfiable {T : L.Theory} (hsat : T.IsSatisfiable) :
    (refutationSet T)ᶜ.Separates (theoremSet T) (refutationSet T) := by
  rw [Set.separates_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx _ ↦ hx ?_⟩
  · exact Set.disjoint_left.mp (disjoint_theoremSet_refutationSet_of_isSatisfiable hsat) hx
  · assumption

/-- If `T` is syntactically consistent (`¬ T.Provable ⊥`), `theoremSet T` and `refutationSet T`
are disjoint. -/
theorem disjoint_theoremSet_refutationSet_of_not_provable_bot {T : L.Theory}
    (hcons : ¬ T.Provable (⊥ : L.Sentence)) : Disjoint (theoremSet T) (refutationSet T) :=
  disjoint_theoremSet_refutationSet_of_isSatisfiable (not_provable_bot_iff_isSatisfiable.mp hcons)

/-- When `T` is syntactically consistent (`¬ T.Provable ⊥`), `(refutationSet T)ᶜ` separates
`theoremSet T` from `refutationSet T`. -/
theorem separates_compl_refutationSet_of_not_provable_bot {T : L.Theory}
    (hcons : ¬ T.Provable (⊥ : L.Sentence)) :
    (refutationSet T)ᶜ.Separates (theoremSet T) (refutationSet T) :=
  separates_compl_refutationSet_of_isSatisfiable (not_provable_bot_iff_isSatisfiable.mp hcons)

/-- If `T` is recursively enumerable (`T.IsRE`), then `theoremSet T` is computably enumerable. -/
theorem rePred_theoremSet_of_isRE {T : L.Theory} (hT : T.IsRE) :
    REPred (· ∈ theoremSet T) :=
  Theory.isRE_consequenceCodes_of_isRE hT

/-- If `T` is recursively enumerable (`T.IsRE`), then `refutationSet T` is computably enumerable.
-/
theorem rePred_refutationSet_of_isRE {T : L.Theory} (hT : T.IsRE) :
    REPred (· ∈ refutationSet T) :=
  Theory.isRE_refutationCodes_of_isRE hT

/-- If `T` is recursively enumerable, `theoremSet T` is $\Sigma^0_1$. -/
theorem isSigma_one_theoremSet_of_isRE {T : L.Theory} (hT : T.IsRE) :
    IsSigma (∅ : Set ℕ) 1 (· ∈ theoremSet T) :=
  Theory.isSigma_one_consequenceCodes_of_isRE hT

/-- If `T` is recursively enumerable, `refutationSet T` is $\Sigma^0_1$. -/
theorem isSigma_one_refutationSet_of_isRE {T : L.Theory} (hT : T.IsRE) :
    IsSigma (∅ : Set ℕ) 1 (· ∈ refutationSet T) :=
  Theory.isSigma_one_refutationCodes_of_isRE hT

end TheoremAndRefutationSets

/-! ### General decidable-theory responders -/

section DecidableTheories

variable {L : Language.{0, 0}} [ComputableLanguage L]

/-- If `T` is decidable, then `theoremSet T` (`A_T`) is decidable (`ComputablePred`). -/
theorem computablePred_theoremSet_of_isDecidable {T : L.Theory} (hdec : T.IsDecidable) :
    ComputablePred (· ∈ theoremSet T) :=
  hdec.computablePred_consequenceCodes

/-- If `T` is decidable, then `refutationSet T` (`B_T`) is decidable (`ComputablePred`). -/
theorem computablePred_refutationSet_of_isDecidable {T : L.Theory} (hdec : T.IsDecidable) :
    ComputablePred (· ∈ refutationSet T) :=
  hdec.computablePred_refutationCodes

/-- If `T` is decidable, then `theoremSet T` (`A_T`) is $\Delta^0_1$. -/
theorem isDelta_one_theoremSet_of_isDecidable {T : L.Theory} (hdec : T.IsDecidable) :
    IsDelta (∅ : Set ℕ) 1 (· ∈ theoremSet T) :=
  isDelta_one_iff_computablePred.mpr (computablePred_theoremSet_of_isDecidable hdec)

/-- If `T` is decidable, then `refutationSet T` (`B_T`) is $\Delta^0_1$. -/
theorem isDelta_one_refutationSet_of_isDecidable {T : L.Theory} (hdec : T.IsDecidable) :
    IsDelta (∅ : Set ℕ) 1 (· ∈ refutationSet T) :=
  isDelta_one_iff_computablePred.mpr (computablePred_refutationSet_of_isDecidable hdec)

/-- If `T` is decidable, the inseparability obstruction does not apply to
`(theoremSet T, refutationSet T)`. -/
theorem not_isDeltaInseparable_theoremSet_refutationSet_of_isDecidable {T : L.Theory}
    (hdec : T.IsDecidable) :
    ¬ Set.IsDeltaInseparable (∅ : Set ℕ) 1 (theoremSet T) (refutationSet T) :=
  hdec.not_isDeltaInseparable_consequenceCodes_refutationCodes

private theorem computable_unary_bool : Computable fun x : ℕ ↦ List.replicate x true := by
  have hrec : Computable (fun x ↦ Nat.rec (motive := fun _ ↦ List Bool) []
      (fun _ ih ↦ true :: ih) x) :=
    Computable.nat_rec Computable.id (Computable.const [])
      (Computable.list_cons.comp₂ (Computable.const true).to₂
        (Computable.snd.comp Computable.snd).to₂)
  refine hrec.of_eq fun x ↦ ?_
  induction x with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

private theorem computable_bool_of_computablePred {p : ℕ → Prop} (hp : ComputablePred p) :
    ∃ b : ℕ → Bool, Computable b ∧ ∀ n, b n = true ↔ p n := by
  obtain ⟨b, hb, hiff⟩ := (isDelta_iff_computableIn_bool le_rfl).mp
    (isDelta_one_iff_computablePred.mpr hp)
  refine ⟨b, ?_, hiff⟩
  simp only [Nat.sub_self, Function.iterate_zero, id_eq, Set.oracle_empty] at hb
  exact hb.partrec_of_const

/-- **Positive decidable responder.** Whenever `T` is satisfiable and decidable, there exist
computable `(q : ℕ → List Bool)` (injective) and `(F : List Bool → Answer)` such that `F` is sound
for `theoremSet T`, outputs `.yes` on all `T`-provable sentences, outputs `.no` on all
`T`-refutable sentences, and is complete on `theoremSet T ∪ refutationSet T` (abstaining on
undecided codes). -/
theorem exists_computable_responder_of_isDecidable {T : L.Theory}
    (hsat : T.IsSatisfiable) (hdec : T.IsDecidable) :
    ∃ (q : ℕ → List Bool) (F : List Bool → Answer),
      Computable q ∧ Function.Injective q ∧ Computable F ∧
      IsSoundOn q (theoremSet T) F ∧
      (∀ x ∈ theoremSet T, F (q x) = .yes) ∧
      (∀ x ∈ refutationSet T, F (q x) = .no) ∧
      (∀ σ : L.Sentence, T.Provable σ → F (q (encodeSentence σ)) = .yes) ∧
      (∀ σ : L.Sentence, T.Provable (∼σ) → F (q (encodeSentence σ)) = .no) ∧
      IsCompleteOn q (theoremSet T ∪ refutationSet T) F := by
  obtain ⟨bA, hbA, hiffA⟩ := computable_bool_of_computablePred
    (computablePred_theoremSet_of_isDecidable hdec)
  obtain ⟨bB, hbB, hiffB⟩ := computable_bool_of_computablePred
    (computablePred_refutationSet_of_isDecidable hdec)
  let q : ℕ → List Bool := fun x ↦ List.replicate x true
  let F : List Bool → Answer := fun w ↦
    cond (bA w.length) .yes (cond (bB w.length) .no .abstain)
  have hF : Computable F :=
    Computable.cond (hbA.comp Primrec.list_length.to_comp) (Computable.const Answer.yes)
      (Computable.cond (hbB.comp Primrec.list_length.to_comp)
        (Computable.const Answer.no) (Computable.const Answer.abstain))
  have hqinj : Function.Injective q := fun x y hxy ↦ by
    have := congrArg List.length hxy
    simpa [q] using this
  have hyes : ∀ x ∈ theoremSet T, F (q x) = .yes := fun x hx ↦ by
    have htrue : bA x = true := (hiffA x).mpr hx
    simp [F, q, htrue]
  have hno : ∀ x ∈ refutationSet T, F (q x) = .no := fun x hx ↦ by
    have hnotA : x ∉ theoremSet T :=
      Set.disjoint_right.mp (disjoint_theoremSet_refutationSet_of_isSatisfiable hsat) hx
    have hfalseA : bA x = false := Bool.eq_false_iff.mpr fun h ↦ hnotA ((hiffA x).mp h)
    have htrueB : bB x = true := (hiffB x).mpr hx
    simp [F, q, hfalseA, htrueB]
  refine ⟨q, F, computable_unary_bool, hqinj, hF, ?_, hyes, hno, ?_, ?_, ?_⟩
  · rw [isSoundOn_iff]
    intro x
    refine ⟨fun hy ↦ ?_, fun hn hxA ↦ ?_⟩
    · simp only [F, q, List.length_replicate] at hy
      cases hAx : bA x with
      | true => exact (hiffA x).mp hAx
      | false =>
        cases hBx : bB x <;> simp [hAx, hBx] at hy
    · have htrue : bA x = true := (hiffA x).mpr hxA
      simp [F, q, htrue] at hn
  · exact fun σ hσ ↦ hyes _ (encodeSentence_mem_theoremSet_iff_provable.mpr hσ)
  · exact fun σ hσ ↦ hno _ (encodeSentence_mem_refutationSet_iff_provable.mpr hσ)
  · rw [isCompleteOn_iff]
    rintro x (hx | hx)
    · exact Or.inl (hyes x hx)
    · exact Or.inr (hno x hx)

/-- When `T` is complete, satisfiable, and decidable, the computable responder constructed in
`exists_computable_responder_of_isDecidable` is additionally complete on all encoded sentences
`{n | isSentenceCode L n}`. -/
theorem exists_computable_complete_responder_of_isDecidable {T : L.Theory}
    (hsat : T.IsSatisfiable) (hcomp : T.IsComplete) (hdec : T.IsDecidable) :
    ∃ (q : ℕ → List Bool) (F : List Bool → Answer),
      Computable q ∧ Function.Injective q ∧ Computable F ∧
      IsSoundOn q (theoremSet T) F ∧
      (∀ σ : L.Sentence, T.Provable σ → F (q (encodeSentence σ)) = .yes) ∧
      (∀ σ : L.Sentence, T.Provable (∼σ) → F (q (encodeSentence σ)) = .no) ∧
      IsCompleteOn q {n | isSentenceCode L n} F := by
  obtain ⟨q, F, hq, hqinj, hF, hsound, hyes, hno, hpYes, hpNo, _⟩ :=
    exists_computable_responder_of_isDecidable hsat hdec
  refine ⟨q, F, hq, hqinj, hF, hsound, hpYes, hpNo, isCompleteOn_iff.mpr fun n hn ↦ ?_⟩
  obtain ⟨σ, rfl⟩ := (isSentenceCode_iff (L := L) n).mp hn
  rcases hcomp.2 σ with h | h
  · exact Or.inl (hyes _ (encodeSentence_mem_theoremSet_iff.mpr h))
  · exact Or.inr (hno _ (encodeSentence_mem_refutationSet_iff.mpr h))

/-- The complete theory `L.completeTheory M` of any nonempty `L`-structure `M` is complete. -/
theorem completeTheory_isComplete {L : Language.{0, 0}} (M : Type*)
    [Nonempty M] [L.Structure M] : (L.completeTheory M).IsComplete := by
  refine ⟨Theory.Model.isSatisfiable M, fun σ ↦ ?_⟩
  by_cases h : M ⊨ σ
  · exact Or.inl ((Theory.completeTheory_isDeductivelyClosed M).models_iff_mem σ |>.mpr
      (Language.mem_completeTheory.mpr h))
  · exact Or.inr ((Theory.completeTheory_isDeductivelyClosed M).models_iff_mem (∼σ) |>.mpr
      (Language.mem_completeTheory.mpr (by simpa using h)))

/-- Combined decidability and computable responder summary for a satisfiable, complete, decidable
first-order theory `T`. -/
theorem decidable_and_responder_of_theory {T : L.Theory}
    (hsat : T.IsSatisfiable) (hcomp : T.IsComplete) (hdec : T.IsDecidable) :
    ComputablePred (· ∈ theoremSet T) ∧
      ComputablePred (· ∈ refutationSet T) ∧
      ¬ Set.IsDeltaInseparable (∅ : Set ℕ) 1 (theoremSet T) (refutationSet T) ∧
      ∃ (q : ℕ → List Bool) (F : List Bool → Answer),
        Computable q ∧ Function.Injective q ∧ Computable F ∧
        IsSoundOn q (theoremSet T) F ∧
        IsCompleteOn q {n | isSentenceCode L n} F :=
  ⟨computablePred_theoremSet_of_isDecidable hdec,
    computablePred_refutationSet_of_isDecidable hdec,
    not_isDeltaInseparable_theoremSet_refutationSet_of_isDecidable hdec,
    let ⟨q, F, hq, hqinj, hF, hsound, _, _, hfull⟩ :=
      exists_computable_complete_responder_of_isDecidable hsat hcomp hdec
    ⟨q, F, hq, hqinj, hF, hsound, hfull⟩⟩

end DecidableTheories

end Papers.arxiv_2604_28067
