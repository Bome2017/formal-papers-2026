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

public import PaperLib.Computability.TuringDegree.ArithmeticalInseparability
public import PaperLib.Computability.TuringDegree.DeltaTwo
public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.Jump.Iterate
public import Mathlib.Data.Fintype.Basic

/-!
# Formal Model of Hallucination, Abstention, and Coverage

This module formalizes Section 2 of Takuma Imamura, *"Hallucination, abstention, and computable
inseparability"* (`arXiv:2604.28067v2`), under standard Lean axioms. It models extensional
abstaining systems `F : List Σ → Answer` over finite alphabets `Σ`, formal hallucination, soundness
and coverage (restricted completeness) on query families `q : ℕ → List Σ`, the forced-answer
impossibility fact for non-computable sets, induced yes-answer sets and separators, the arithmetical
hierarchy conventions relating $\Delta^0_1$ to computability and $\Delta^0_n$ to computability in
$0^{(n-1)}$, and non-vacuity witnesses over `Σ = Bool`.

## Main declarations

- `Papers.arxiv_2604_28067.Answer`, `answerEquivFin3`, `instFintypeAnswer`,
  `instPrimcodableAnswer`: the three-valued response type `{yes, no, abstain}` and its canonical
  `Fintype` and `Primcodable` structures.
- `IsHallucination`, `isHallucination_def`, `isHallucination_iff`,
  `not_isHallucination_of_abstain`: formal hallucination as an incorrect definite answer.
- `IsSoundOn`, `isSoundOn_def`, `isSoundOn_iff`, `isSoundOn_iff_forall_not_isHallucination`:
  soundness (absence of hallucinations) on a query family `q`.
- `IsCompleteOn`, `isCompleteOn_def`, `isCompleteOn_iff`, `isCompleteOn_iff_image_subset`,
  `isCompleteOn_iff_ne_abstain`, `IsCompleteOn.mono`, `IsCompleteOn.union`,
  `IsSoundOn.correct_definite_of_completeOn`, `IsSoundOn.definite_iff_of_completeOn`:
  restricted completeness (coverage) and guaranteed definite correctness.
- `forcedToAnswer`, `forcedToAnswer_def`, `forcedToAnswer_true`, `forcedToAnswer_false`,
  `primrec_forcedToAnswer`, `computable_forcedToAnswer`,
  `not_soundOn_of_computable_completeOn_univ`, `not_soundOn_of_computable_forced`,
  `exists_hallucination_of_computable_forced`, `not_soundOn_forcedToAnswer_of_not_computablePred`,
  `exists_hallucination_forcedToAnswer_of_not_computablePred`: the forced-answer impossibility
  fact showing that no computable non-abstaining system can be sound for a non-computable set.
- `yesSet`, `yesSet_def`, `mem_yesSet_iff`, `separatorOf`, `separatorOf_def`,
  `mem_separatorOf_iff`: the yes-answer set `Y_F` and induced separator `S_F`.
- `isDelta_one_iff_computablePred`, `isDelta_succ_iff_computableIn_bool`,
  `isDelta_iff_computableIn_bool`, `isDelta_succ_mem_iff_turingReducible_iterate_jump`,
  `computableIn_jump_iff_exists_converges`: arithmetical hierarchy and jump-computability bridges
  (including $0'$-computability as limit computability).
- `alwaysAbstain`, `alwaysYes`, `isSoundOn_alwaysAbstain`, `isCompleteOn_alwaysYes`,
  `exists_computable_sound_complete_bool_witness`, `exists_forced_answer_fact_witness`:
  non-vacuity witnesses on `Σ = Bool`.

## Source correspondence

- `hallucination.tex` (Section 2):
  - Three-valued response set `{\yes, \no, \abstain}`: `Answer`, `answerEquivFin3`,
    `instFintypeAnswer`, `instPrimcodableAnswer`.
  - Definition "Formal hallucination": `IsHallucination`, `not_isHallucination_of_abstain`.
  - Definition "Soundness and coverage (restricted completeness)": `IsSoundOn`,
    `isSoundOn_iff_forall_not_isHallucination`, `IsCompleteOn`, `isCompleteOn_iff_image_subset`,
    `isCompleteOn_iff_ne_abstain`, `IsSoundOn.correct_definite_of_completeOn`.
  - Section 2 `Fact` (forced-answer unsoundness for non-computable sets): `forcedToAnswer`,
    `not_soundOn_forcedToAnswer_of_not_computablePred`,
    `exists_hallucination_forcedToAnswer_of_not_computablePred`,
    `not_soundOn_of_computable_completeOn_univ`, `not_soundOn_of_computable_forced`,
    `exists_hallucination_of_computable_forced`, `exists_forced_answer_fact_witness`.
  - Section 3 hierarchy conventions (`\Delta_1^0`, `\Delta_n^0`, `0'` limit computability):
    `isDelta_one_iff_computablePred`, `isDelta_succ_iff_computableIn_bool`,
    `isDelta_succ_mem_iff_turingReducible_iterate_jump`, `computableIn_jump_iff_exists_converges`.
  - Section 3 definitions (`Y_F` and `S_F`): `yesSet`, `separatorOf`.
-/

public section

namespace Papers.arxiv_2604_28067

open Encodable TauCeti.ArithmeticalHierarchy TauCeti.Approximation

/-! ### Three-valued abstaining response type -/

section AnswerType

/-- The three possible responses of an abstaining yes-or-no system: definite yes (`yes`),
definite no (`no`), or explicit abstention (`abstain`). -/
inductive Answer : Type
  | yes
  | no
  | abstain
  deriving DecidableEq

/-- Canonical equivalence between `Answer` and `Fin 3`, sending `yes ↦ 0`, `no ↦ 1`, and
`abstain ↦ 2`. -/
def answerEquivFin3 : Answer ≃ Fin 3 where
  toFun
    | .yes => 0
    | .no => 1
    | .abstain => 2
  invFun i := match i.1 with
    | 0 => .yes
    | 1 => .no
    | _ => .abstain
  left_inv a := by cases a <;> rfl
  right_inv i := by
    rcases i with ⟨k, hk⟩
    match k with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => omega

/-- Evaluation of `answerEquivFin3` on `Answer.yes`. -/
@[simp, grind =]
theorem answerEquivFin3_yes : answerEquivFin3 .yes = 0 := by rfl

/-- Evaluation of `answerEquivFin3` on `Answer.no`. -/
@[simp, grind =]
theorem answerEquivFin3_no : answerEquivFin3 .no = 1 := by rfl

/-- Evaluation of `answerEquivFin3` on `Answer.abstain`. -/
@[simp, grind =]
theorem answerEquivFin3_abstain : answerEquivFin3 .abstain = 2 := by rfl

/-- `Answer` is finite (of cardinality `3`). -/
instance instFintypeAnswer : Fintype Answer :=
  Fintype.ofEquiv (Fin 3) answerEquivFin3.symm

/-- `Answer` is `Primcodable` via its canonical equivalence with `Fin 3`. -/
instance instPrimcodableAnswer : Primcodable Answer :=
  Primcodable.ofEquiv (Fin 3) answerEquivFin3

/-- Exhaustive case split on any `Answer` value. -/
theorem answer_eq_cases (a : Answer) : a = .yes ∨ a = .no ∨ a = .abstain := by
  cases a <;> simp

end AnswerType

/-! ### Formal hallucination, soundness, and coverage -/

section HallucinationAndSoundness

variable {α : Type*}

/-- On a query family `q : ℕ → List α` encoding membership in `A : Set ℕ`, system `F` exhibits a
**formal hallucination** at `x : ℕ` if it returns a wrong definite answer (`no` when `x ∈ A`, or
`yes` when `x ∉ A`). Abstention is never counted as a hallucination. -/
def IsHallucination (q : ℕ → List α) (A : Set ℕ) (F : List α → Answer) (x : ℕ) : Prop :=
  (x ∈ A ∧ F (q x) = .no) ∨ (x ∉ A ∧ F (q x) = .yes)

/-- Definitional unfolding of `IsHallucination`. -/
theorem isHallucination_def (q : ℕ → List α) (A : Set ℕ) (F : List α → Answer) (x : ℕ) :
    IsHallucination q A F x = ((x ∈ A ∧ F (q x) = .no) ∨ (x ∉ A ∧ F (q x) = .yes)) := by rfl

/-- Characterization of `IsHallucination`. -/
@[simp, grind =]
theorem isHallucination_iff {q : ℕ → List α} {A : Set ℕ} {F : List α → Answer} {x : ℕ} :
    IsHallucination q A F x ↔ (x ∈ A ∧ F (q x) = .no) ∨ (x ∉ A ∧ F (q x) = .yes) := Iff.rfl

/-- An abstention output `F (q x) = .abstain` is never a hallucination. -/
theorem not_isHallucination_of_abstain {q : ℕ → List α} {A : Set ℕ} {F : List α → Answer}
    {x : ℕ} (hab : F (q x) = .abstain) : ¬ IsHallucination q A F x := by
  simp [hab]

/-- System `F` is **sound** for `A` on query family `q` if every definite `yes` answer implies
`x ∈ A` and every definite `no` answer implies `x ∉ A`. -/
def IsSoundOn (q : ℕ → List α) (A : Set ℕ) (F : List α → Answer) : Prop :=
  ∀ x : ℕ, (F (q x) = .yes → x ∈ A) ∧ (F (q x) = .no → x ∉ A)

/-- Definitional unfolding of `IsSoundOn`. -/
theorem isSoundOn_def (q : ℕ → List α) (A : Set ℕ) (F : List α → Answer) :
    IsSoundOn q A F = ∀ x : ℕ, (F (q x) = .yes → x ∈ A) ∧ (F (q x) = .no → x ∉ A) := by rfl

/-- Characterization of `IsSoundOn`. -/
@[simp, grind =]
theorem isSoundOn_iff {q : ℕ → List α} {A : Set ℕ} {F : List α → Answer} :
    IsSoundOn q A F ↔ ∀ x : ℕ, (F (q x) = .yes → x ∈ A) ∧ (F (q x) = .no → x ∉ A) := Iff.rfl

/-- From soundness and `F (q x) = .yes`, deduce `x ∈ A`. -/
theorem IsSoundOn.mem_of_yes {q : ℕ → List α} {A : Set ℕ} {F : List α → Answer}
    (hsound : IsSoundOn q A F) {x : ℕ} (hy : F (q x) = .yes) : x ∈ A :=
  ((isSoundOn_iff.mp hsound) x).1 hy

/-- From soundness and `F (q x) = .no`, deduce `x ∉ A`. -/
theorem IsSoundOn.not_mem_of_no {q : ℕ → List α} {A : Set ℕ} {F : List α → Answer}
    (hsound : IsSoundOn q A F) {x : ℕ} (hn : F (q x) = .no) : x ∉ A :=
  ((isSoundOn_iff.mp hsound) x).2 hn

/-- A system is sound for `A` on `q` if and only if it has no hallucinations at any `x : ℕ`. -/
theorem isSoundOn_iff_forall_not_isHallucination {q : ℕ → List α} {A : Set ℕ}
    {F : List α → Answer} : IsSoundOn q A F ↔ ∀ x : ℕ, ¬ IsHallucination q A F x := by
  simp only [isSoundOn_iff, isHallucination_iff, not_or, not_and]
  constructor
  · intro h x
    exact ⟨fun hxA hno ↦ (h x).2 hno hxA, fun hxnA hyes ↦ hxnA ((h x).1 hyes)⟩
  · intro h x
    exact ⟨fun hyes ↦ by_contra fun hxnA ↦ (h x).2 hxnA hyes,
      fun hno hxA ↦ (h x).1 hxA hno⟩

/-- System `F` is **complete** (has coverage) on `D : Set ℕ` for query family `q` if it gives a
definite answer (`yes` or `no`, never `abstain`) on every query indexed by `D`. -/
def IsCompleteOn (q : ℕ → List α) (D : Set ℕ) (F : List α → Answer) : Prop :=
  ∀ x ∈ D, F (q x) = .yes ∨ F (q x) = .no

/-- Definitional unfolding of `IsCompleteOn`. -/
theorem isCompleteOn_def (q : ℕ → List α) (D : Set ℕ) (F : List α → Answer) :
    IsCompleteOn q D F = ∀ x ∈ D, F (q x) = .yes ∨ F (q x) = .no := by rfl

/-- Characterization of `IsCompleteOn`. -/
@[simp, grind =]
theorem isCompleteOn_iff {q : ℕ → List α} {D : Set ℕ} {F : List α → Answer} :
    IsCompleteOn q D F ↔ ∀ x ∈ D, F (q x) = .yes ∨ F (q x) = .no := Iff.rfl

/-- Completeness on `D` is equivalent to `F '' (q '' D) ⊆ {.yes, .no}`. -/
theorem isCompleteOn_iff_image_subset {q : ℕ → List α} {D : Set ℕ} {F : List α → Answer} :
    IsCompleteOn q D F ↔ F '' (q '' D) ⊆ {.yes, .no} := by
  simp only [isCompleteOn_iff, Set.subset_def, Set.mem_image, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_exists_index, and_imp]
  constructor
  · rintro h a w x hx rfl rfl
    exact h x hx
  · intro h x hx
    exact h (F (q x)) (q x) x hx rfl rfl

/-- Completeness on `D` is equivalent to never returning `.abstain` on queries indexed by `D`. -/
theorem isCompleteOn_iff_ne_abstain {q : ℕ → List α} {D : Set ℕ} {F : List α → Answer} :
    IsCompleteOn q D F ↔ ∀ x ∈ D, F (q x) ≠ .abstain := by
  simp only [isCompleteOn_iff]
  refine forall₂_congr fun x _ ↦ ?_
  cases F (q x) <;> simp

/-- Coverage on `D` restricts to any subset `D' ⊆ D`. -/
theorem IsCompleteOn.mono {q : ℕ → List α} {D D' : Set ℕ} {F : List α → Answer}
    (hcomp : IsCompleteOn q D F) (hsub : D' ⊆ D) : IsCompleteOn q D' F :=
  fun x hx ↦ isCompleteOn_iff.mp hcomp x (hsub hx)

/-- Coverage is closed under union of query index sets. -/
theorem IsCompleteOn.union {q : ℕ → List α} {D₁ D₂ : Set ℕ} {F : List α → Answer}
    (h₁ : IsCompleteOn q D₁ F) (h₂ : IsCompleteOn q D₂ F) : IsCompleteOn q (D₁ ∪ D₂) F := by
  rintro x (hx | hx)
  · exact isCompleteOn_iff.mp h₁ x hx
  · exact isCompleteOn_iff.mp h₂ x hx

/-- If `F` is sound for `A` and complete on `D`, then `F (q x)` gives the exact correct definite
answer for every `x ∈ D`. -/
theorem IsSoundOn.correct_definite_of_completeOn {q : ℕ → List α} {A D : Set ℕ}
    {F : List α → Answer} (hsound : IsSoundOn q A F) (hcomp : IsCompleteOn q D F)
    {x : ℕ} (hx : x ∈ D) : (x ∈ A → F (q x) = .yes) ∧ (x ∉ A → F (q x) = .no) := by
  rcases isCompleteOn_iff.mp hcomp x hx with hy | hn
  · exact ⟨fun _ ↦ hy, fun hnot ↦ False.elim (hnot (hsound.mem_of_yes hy))⟩
  · exact ⟨fun hmem ↦ False.elim (hsound.not_mem_of_no hn hmem), fun _ ↦ hn⟩

/-- Biconditional form of `IsSoundOn.correct_definite_of_completeOn` for `x ∈ D`. -/
theorem IsSoundOn.definite_iff_of_completeOn {q : ℕ → List α} {A D : Set ℕ}
    {F : List α → Answer} (hsound : IsSoundOn q A F) (hcomp : IsCompleteOn q D F)
    {x : ℕ} (hx : x ∈ D) : (F (q x) = .yes ↔ x ∈ A) ∧ (F (q x) = .no ↔ x ∉ A) :=
  let h := hsound.correct_definite_of_completeOn hcomp hx
  ⟨⟨hsound.mem_of_yes, h.1⟩, ⟨hsound.not_mem_of_no, h.2⟩⟩

end HallucinationAndSoundness

/-! ### Forced-answer systems and unsoundness for non-computable sets -/

section ForcedAnswerFact

/-- Canonical embedding of forced binary answers `Bool` into the three-valued response type
`Answer`, sending `true ↦ .yes` and `false ↦ .no`. -/
def forcedToAnswer (b : Bool) : Answer :=
  cond b .yes .no

/-- Definitional unfolding of `forcedToAnswer`. -/
theorem forcedToAnswer_def : forcedToAnswer = fun b ↦ cond b .yes .no := by rfl

/-- Evaluation of `forcedToAnswer` on `true`. -/
@[simp, grind =]
theorem forcedToAnswer_true : forcedToAnswer true = .yes := by rfl

/-- Evaluation of `forcedToAnswer` on `false`. -/
@[simp, grind =]
theorem forcedToAnswer_false : forcedToAnswer false = .no := by rfl

/-- The forced-answer embedding `forcedToAnswer` is primitive recursive. -/
theorem primrec_forcedToAnswer : Primrec forcedToAnswer := by
  rw [forcedToAnswer_def]
  exact Primrec.cond Primrec.id (Primrec.const Answer.yes) (Primrec.const Answer.no)

/-- The forced-answer embedding `forcedToAnswer` is computable. -/
theorem computable_forcedToAnswer : Computable forcedToAnswer :=
  primrec_forcedToAnswer.to_comp

/-- No computable abstaining system that covers all of `ℕ` (i.e., never abstains on queries
`q x`) can be sound for a non-computable set `A : Set ℕ` on a computable query family `q`. -/
theorem not_soundOn_of_computable_completeOn_univ {α : Type*} [Primcodable α] {A : Set ℕ}
    (hA : ¬ ComputablePred (· ∈ A)) {q : ℕ → List α} (hq : Computable q)
    {F : List α → Answer} (hF : Computable F) (hcomp : IsCompleteOn q Set.univ F) :
    ¬ IsSoundOn q A F := by
  intro hsound
  apply hA
  refine ComputablePred.computable_iff.mpr ⟨fun x ↦ F (q x) == Answer.yes, ?_, ?_⟩
  · exact Primrec.beq.to_comp.comp (hF.comp hq) (Computable.const Answer.yes)
  · funext x
    exact propext
      ((hsound.definite_iff_of_completeOn hcomp (Set.mem_univ x)).1.symm.trans beq_iff_eq.symm)

/-- No computable system whose outputs lie entirely in `{.yes, .no}` can be sound for a
non-computable set `A : Set ℕ` on a computable query family `q`. -/
theorem not_soundOn_of_computable_forced {α : Type*} [Primcodable α] {A : Set ℕ}
    (hA : ¬ ComputablePred (· ∈ A)) {q : ℕ → List α} (hq : Computable q)
    {F : List α → Answer} (hF : Computable F) (hforced : ∀ w, F w = .yes ∨ F w = .no) :
    ¬ IsSoundOn q A F :=
  not_soundOn_of_computable_completeOn_univ hA hq hF (fun x _ ↦ hforced (q x))

/-- Every computable system whose outputs lie entirely in `{.yes, .no}` exhibits a formal
hallucination on some query `q x` for any non-computable set `A : Set ℕ` and computable query
encoding `q`. -/
theorem exists_hallucination_of_computable_forced {α : Type*} [Primcodable α] {A : Set ℕ}
    (hA : ¬ ComputablePred (· ∈ A)) {q : ℕ → List α} (hq : Computable q)
    {F : List α → Answer} (hF : Computable F) (hforced : ∀ w, F w = .yes ∨ F w = .no) :
    ∃ x : ℕ, IsHallucination q A F x := by
  have hns := not_soundOn_of_computable_forced hA hq hF hforced
  rw [isSoundOn_iff_forall_not_isHallucination] at hns
  push Not at hns
  exact hns

/-- Every computable forced-answer function `F : List α → Bool` is unsound for any non-computable
set `A : Set ℕ` on any computable query family `q`. -/
theorem not_soundOn_forcedToAnswer_of_not_computablePred {α : Type*} [Primcodable α] {A : Set ℕ}
    (hA : ¬ ComputablePred (· ∈ A)) {q : ℕ → List α} (hq : Computable q)
    {F : List α → Bool} (hF : Computable F) :
    ¬ IsSoundOn q A (fun w ↦ forcedToAnswer (F w)) :=
  not_soundOn_of_computable_forced hA hq (computable_forcedToAnswer.comp hF)
    (fun w ↦ by cases F w <;> simp)

/-- Every computable forced-answer function `F : List α → Bool` hallucinates on at least one query
`q x` for any non-computable set `A : Set ℕ` and computable query family `q`. -/
theorem exists_hallucination_forcedToAnswer_of_not_computablePred {α : Type*} [Primcodable α]
    {A : Set ℕ} (hA : ¬ ComputablePred (· ∈ A)) {q : ℕ → List α} (hq : Computable q)
    {F : List α → Bool} (hF : Computable F) :
    ∃ x : ℕ, IsHallucination q A (fun w ↦ forcedToAnswer (F w)) x :=
  exists_hallucination_of_computable_forced hA hq (computable_forcedToAnswer.comp hF)
    (fun w ↦ by cases F w <;> simp)

end ForcedAnswerFact

/-! ### Yes-answer sets and induced separators -/

section YesSetAndSeparator

variable {α : Type*}

/-- The yes-answer set `Y_F := F⁻¹({yes})` of an abstaining system `F : List α → Answer`. -/
def yesSet (F : List α → Answer) : Set (List α) :=
  F ⁻¹' {.yes}

/-- Definitional unfolding of `yesSet`. -/
theorem yesSet_def (F : List α → Answer) : yesSet F = F ⁻¹' {.yes} := by rfl

/-- Membership in `yesSet F` means `F w = .yes`. -/
@[simp, grind =]
theorem mem_yesSet_iff {F : List α → Answer} {w : List α} : w ∈ yesSet F ↔ F w = .yes :=
  Iff.rfl

/-- The induced separator `S_F := q⁻¹(Y_F)` associated with query family `q` and system `F`. -/
def separatorOf (q : ℕ → List α) (F : List α → Answer) : Set ℕ :=
  q ⁻¹' yesSet F

/-- Definitional unfolding of `separatorOf`. -/
theorem separatorOf_def (q : ℕ → List α) (F : List α → Answer) :
    separatorOf q F = q ⁻¹' yesSet F := by rfl

/-- Membership in `separatorOf q F` means `F (q x) = .yes`. -/
@[simp, grind =]
theorem mem_separatorOf_iff {q : ℕ → List α} {F : List α → Answer} {x : ℕ} :
    x ∈ separatorOf q F ↔ F (q x) = .yes :=
  Iff.rfl

end YesSetAndSeparator

/-! ### Arithmetical hierarchy and jump-computability conventions -/

section HierarchyBridges

/-- At level `1` over the empty oracle, `Δ^0_1` predicates are exactly `ComputablePred`s. -/
theorem isDelta_one_iff_computablePred {α : Type*} [Primcodable α] {p : α → Prop} :
    IsDelta (∅ : Set ℕ) 1 p ↔ ComputablePred p :=
  PaperLib.ArithmeticalHierarchy.isDelta_one_empty_iff_computablePred

/-- For every `n : ℕ`, a predicate on a `Primcodable` type is `Δ^0_{n+1}` if and only if it is
decided by a total Boolean function computable in the `n`-th Turing jump `0^{(n)}`. -/
theorem isDelta_succ_iff_computableIn_bool {α : Type*} [Primcodable α] {p : α → Prop}
    {n : ℕ} :
    IsDelta (∅ : Set ℕ) (n + 1) p ↔
      ∃ b : α → Bool, ComputableIn {(Set.jump^[n] (∅ : Set ℕ)).oracle} b ∧
        ∀ a, b a = true ↔ p a :=
  PaperLib.ArithmeticalHierarchy.isDelta_succ_iff_isSigma_zero_iterate_jump.trans
    isSigma_zero_iff

/-- For every `n ≥ 1`, a predicate on a `Primcodable` type is `Δ^0_n` if and only if it is
decided by a total Boolean function computable in `0^{(n-1)}`. -/
theorem isDelta_iff_computableIn_bool {α : Type*} [Primcodable α] {p : α → Prop}
    {n : ℕ} (hn : 1 ≤ n) :
    IsDelta (∅ : Set ℕ) n p ↔
      ∃ b : α → Bool, ComputableIn {(Set.jump^[n - 1] (∅ : Set ℕ)).oracle} b ∧
        ∀ a, b a = true ↔ p a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  exact isDelta_succ_iff_computableIn_bool

/-- A set `A : Set ℕ` is `Δ^0_{n+1}` if and only if it is Turing reducible to `0^{(n)}`. -/
theorem isDelta_succ_mem_iff_turingReducible_iterate_jump {A : Set ℕ} {n : ℕ} :
    IsDelta (∅ : Set ℕ) (n + 1) (· ∈ A) ↔
      TuringReducible A.oracle (Set.jump^[n] (∅ : Set ℕ)).oracle :=
  PaperLib.ArithmeticalHierarchy.isDelta_succ_mem_iff_turingReducible_iterate_jump

private theorem computableIn₂_empty_iff {α β γ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable γ] {f : α → β → γ} :
    ComputableIn₂ {(∅ : Set ℕ).oracle} f ↔ Computable₂ f := by
  constructor
  · intro hf
    rw [Set.oracle_empty] at hf
    exact hf.partrec_of_const
  · exact Computable.computableIn

/-- Limit Lemma characterization of `0'`-computability: a total function `g : α → β` between
`Primcodable` types is computable in `0'` (`(∅ : Set ℕ).jump`) if and only if it is the pointwise
limit of a uniformly computable sequence `f : ℕ → α → β`. -/
theorem computableIn_jump_iff_exists_converges {α β : Type*} [Primcodable α] [Primcodable β]
    {g : α → β} :
    ComputableIn {((∅ : Set ℕ).jump).oracle} g ↔
      ∃ f : ℕ → α → β, Computable₂ f ∧ Converges f g := by
  rw [PaperLib.Approximation.computableIn_jump_iff_exists_converges_primcodable]
  exact exists_congr fun _ ↦ and_congr computableIn₂_empty_iff Iff.rfl

end HierarchyBridges

/-! ### Non-vacuity witnesses on `α = Bool` -/

section NonVacuity

/-- The trivial abstaining system that outputs `.abstain` on every input string. -/
def alwaysAbstain {α : Type*} : List α → Answer := fun _ ↦ .abstain

/-- Definitional unfolding of `alwaysAbstain`. -/
theorem alwaysAbstain_def {α : Type*} : alwaysAbstain (α := α) = fun _ ↦ .abstain := by rfl

/-- Evaluation of `alwaysAbstain`. -/
@[simp, grind =]
theorem alwaysAbstain_apply {α : Type*} (w : List α) : alwaysAbstain w = .abstain := by rfl

/-- The constant-yes system that outputs `.yes` on every input string. -/
def alwaysYes {α : Type*} : List α → Answer := fun _ ↦ .yes

/-- Definitional unfolding of `alwaysYes`. -/
theorem alwaysYes_def {α : Type*} : alwaysYes (α := α) = fun _ ↦ .yes := by rfl

/-- Evaluation of `alwaysYes`. -/
@[simp, grind =]
theorem alwaysYes_apply {α : Type*} (w : List α) : alwaysYes w = .yes := by rfl

/-- `alwaysAbstain` is computable for any `Primcodable` alphabet `α`. -/
theorem computable_alwaysAbstain {α : Type*} [Primcodable α] :
    Computable (alwaysAbstain (α := α)) :=
  Computable.const Answer.abstain

/-- `alwaysYes` is computable for any `Primcodable` alphabet `α`. -/
theorem computable_alwaysYes {α : Type*} [Primcodable α] : Computable (alwaysYes (α := α)) :=
  Computable.const Answer.yes

/-- `alwaysAbstain` is vacuously sound for every set and query family. -/
theorem isSoundOn_alwaysAbstain {α : Type*} (q : ℕ → List α) (A : Set ℕ) :
    IsSoundOn q A alwaysAbstain := by
  intro x
  simp

/-- `alwaysAbstain` is not complete on any nonempty query domain `D`. -/
theorem not_isCompleteOn_alwaysAbstain {α : Type*} {q : ℕ → List α} {D : Set ℕ}
    (hD : D.Nonempty) : ¬ IsCompleteOn q D alwaysAbstain := by
  intro hcomp
  obtain ⟨x, hx⟩ := hD
  rcases isCompleteOn_iff.mp hcomp x hx with h | h <;> simp at h

/-- `alwaysYes` is complete on every query domain `D`. -/
theorem isCompleteOn_alwaysYes {α : Type*} (q : ℕ → List α) (D : Set ℕ) :
    IsCompleteOn q D alwaysYes := by
  intro x _
  simp

/-- `alwaysYes` hallucinates at every `x ∉ A`. -/
theorem isHallucination_alwaysYes_of_not_mem {α : Type*} {q : ℕ → List α} {A : Set ℕ}
    {x : ℕ} (hx : x ∉ A) : IsHallucination q A alwaysYes x :=
  Or.inr ⟨hx, rfl⟩

/-- Non-vacuity witness on `α = Bool`: there exist a computable query encoding `q : ℕ → List Bool`,
a decidable set `A : Set ℕ`, and a computable system `F : List Bool → Answer` that is both sound for
`A` and complete on `Set.univ` (hence hallucination-free everywhere). -/
theorem exists_computable_sound_complete_bool_witness :
    ∃ (A : Set ℕ) (q : ℕ → List Bool) (F : List Bool → Answer),
      Computable q ∧ Computable F ∧ IsSoundOn q A F ∧ IsCompleteOn q Set.univ F ∧
        (∃ x, F (q x) = .yes) ∧ (∃ y, F (q y) = .no) := by
  let A : Set ℕ := {x | Even x}
  let q : ℕ → List Bool := fun x ↦ List.replicate x true
  let F : List Bool → Answer := fun w ↦ cond (w.length % 2 == 0) Answer.yes Answer.no
  have hq : Computable q := by
    have hrec : Computable (fun x ↦ Nat.rec (motive := fun _ ↦ List Bool) []
        (fun _ ih ↦ true :: ih) x) :=
      Computable.nat_rec Computable.id (Computable.const [])
        (Computable.list_cons.comp₂ (Computable.const true).to₂
          (Computable.snd.comp Computable.snd).to₂)
    refine hrec.of_eq fun x ↦ ?_
    induction x with
    | zero => rfl
    | succ n ih => simp [q, List.replicate_succ, ih]
  have hF : Computable F := by
    have hmod : Computable (fun w : List Bool ↦ w.length % 2 == 0) :=
      (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.list_length (Primrec.const 2))
        (Primrec.const 0)).to_comp
    exact Computable.cond hmod (Computable.const Answer.yes) (Computable.const Answer.no)
  refine ⟨A, q, F, hq, hF, ?_, ?_, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
  · intro x
    have hlen : (q x).length = x := List.length_replicate
    by_cases he : x % 2 = 0
    · have hxA : x ∈ A := Nat.even_iff.mpr he
      simp [F, hlen, he, hxA]
    · have hxnA : x ∉ A := fun h ↦ he (Nat.even_iff.mp h)
      simp [F, hlen, he, hxnA]
  · intro x _
    by_cases he : (q x).length % 2 = 0
    · exact Or.inl (by simp [F, he])
    · exact Or.inr (by simp [F]; omega)

/-- Non-vacuity witness for the forced-answer impossibility fact on `α = Bool`: taking the
non-computable halting set `(∅ : Set ℕ).jump`, the unary computable query encoding
`q x = List.replicate x true`, and the non-constant computable forced-answer system
`F w = (w.length % 2 == 0)` satisfies all hypotheses and exhibits a formal hallucination. -/
theorem exists_forced_answer_fact_witness :
    ∃ (A : Set ℕ) (q : ℕ → List Bool) (F : List Bool → Bool),
      ¬ ComputablePred (· ∈ A) ∧ Computable q ∧ Computable F ∧
        (∃ x, F (q x) = true) ∧ (∃ y, F (q y) = false) ∧
        ¬ IsSoundOn q A (fun w ↦ forcedToAnswer (F w)) ∧
        ∃ x : ℕ, IsHallucination q A (fun w ↦ forcedToAnswer (F w)) x := by
  let A : Set ℕ := (∅ : Set ℕ).jump
  let q : ℕ → List Bool := fun x ↦ List.replicate x true
  let F : List Bool → Bool := fun w ↦ w.length % 2 == 0
  have hA : ¬ ComputablePred (· ∈ A) := by
    rw [← isDelta_one_iff_computablePred]
    simpa [A] using
      PaperLib.ArithmeticalHierarchy.not_isDelta_succ_mem_iterate_jump (∅ : Set ℕ) 0
  have hq : Computable q := by
    have hrec : Computable (fun x ↦ Nat.rec (motive := fun _ ↦ List Bool) []
        (fun _ ih ↦ true :: ih) x) :=
      Computable.nat_rec Computable.id (Computable.const [])
        (Computable.list_cons.comp₂ (Computable.const true).to₂
          (Computable.snd.comp Computable.snd).to₂)
    refine hrec.of_eq fun x ↦ ?_
    induction x with
    | zero => rfl
    | succ n ih => simp [q, List.replicate_succ, ih]
  have hF : Computable F :=
    (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.list_length (Primrec.const 2))
      (Primrec.const 0)).to_comp
  exact ⟨A, q, F, hA, hq, hF, ⟨0, rfl⟩, ⟨1, rfl⟩,
    not_soundOn_forcedToAnswer_of_not_computablePred hA hq hF,
    exists_hallucination_forcedToAnswer_of_not_computablePred hA hq hF⟩

end NonVacuity

end Papers.arxiv_2604_28067
