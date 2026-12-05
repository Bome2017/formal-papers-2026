module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangyu Guo, Ajay Bansal, "CaVE: A
   Constraint Storage Approach to Handling Integrity Constraints", arXiv:2607.21207,
   https://arxiv.org/abs/2607.21207, DOI: https://doi.org/10.4204/EPTCS.450.32. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21207.CaVE
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Section 5.2.3: SEND+MORE=MONEY Cryptarithmetic Encoding in CaVE

Formalization of the `SEND + MORE = MONEY` cryptarithmetic encoding and query results in
Section 5.2.3 (`main.tex:731–786`) of Xiangyu Guo and Ajay Bansal, *"CaVE: A Constraint Storage
Approach to Handling Integrity Constraints"* (`arXiv:2607.21207`,
`main.tex`).

## Main definitions

- `CryptLetter`, `CryptPred`, `cryptArity`, `CryptVar`: typed signature and domain
  `CryptLetter ⊕ Fin 10` for the `letters`, `values`, `assign`, `free`, and `assigned` predicates
  (`main.tex:734–758`).
- `sendMoreProgram`: the grounded normal logic program (`main.tex:740–749`).
- `smUniqueValHandler`, `smInjectiveHandler`, `smTotalHandler`, `smEquationHandler`: the four
  CaVE constraint handlers listed in `main.tex:743–757`, plus `smNonzeroSHandler` and
  `smNonzeroMHandler` enforcing the no-leading-zero restriction stated in `main.tex:733`.
- `IsSendMoreSolution`, `IsStrictSendMoreSolution`, and `sendMoreCanonical`
  (`S=9, E=5, N=6, D=7, M=1, O=0, R=8, Y=2`).

## Main results

- `sendMoreProgram_isStableModel_iff`: unconstrained stable models correspond 1-to-1 with
  arbitrary relations `CryptLetter → Fin 10 → Prop`.
- `sendMoreProgram_cave_stableModel_iff`: constrained stable models under the four listed CaVE
  constraints correspond 1-to-1 with injective digit assignments satisfying `SEND + MORE = MONEY`.
- `sendMoreProgram_strict_cave_stableModel_iff`: adding the leading-zero constraints (`S ≠ 0`,
  `M ≠ 0`) restricts stable models 1-to-1 to `IsStrictSendMoreSolution`.
- `sendMore_canonical_valid` (Query 1, `main.tex:768–773`): `(9, 5, 6, 7, 1, 0, 8, 2)` is a valid
  strict solution (`9567 + 1085 = 10652`).
- `sendMore_m_eq_two_impossible` (Query 2, `main.tex:774–775`): no solution (even permitting
  leading zeros) assigns `M = 2`.
- `sendMore_unique_strict_solution` (Query 3, `main.tex:776–782`): `(9, 5, 6, 7, 1, 0, 8, 2)` is
  the unique strict solution (and hence the unique completion of `E = 5, N = 6`).
- `sendMore_leading_zero_solution_witness`: formalization-note witness showing that without the
  leading-zero constraints omitted from the listing (`main.tex:740–758`), `2817 + 0368 = 03185`
  satisfies all four listed constraints.
-/

public section

namespace Papers.arxiv_2607_21207

/-! ### Signature, arithmetic equation, and CaVE constraints (`main.tex:732–758`) -/

/-- The eight distinct letters `S, E, N, D, M, O, R, Y` of `SEND + MORE = MONEY`. -/
inductive CryptLetter : Type where
  | S | E | N | D | M | O | R | Y
  deriving DecidableEq

instance instFintypeCryptLetter : Fintype CryptLetter where
  elems := {.S, .E, .N, .D, .M, .O, .R, .Y}
  complete x := by cases x <;> simp

/-- The cryptarithmetic equation `SEND + MORE = MONEY` (`main.tex:755–757`). -/
def sendMoreEquation (f : CryptLetter → Fin 10) : Prop :=
  (f .S).1 * 1000 + (f .E).1 * 100 + (f .N).1 * 10 + (f .D).1 +
  ((f .M).1 * 1000 + (f .O).1 * 100 + (f .R).1 * 10 + (f .E).1) =
  (f .M).1 * 10000 + (f .O).1 * 1000 + (f .N).1 * 100 + (f .E).1 * 10 + (f .Y).1

/-- A solution to the four listed constraints (`main.tex:743–757`): an injective digit assignment
satisfying `SEND + MORE = MONEY`. -/
def IsSendMoreSolution (f : CryptLetter → Fin 10) : Prop :=
  Function.Injective f ∧ sendMoreEquation f

/-- A strict solution also obeying the prose leading-zero restriction `S ≠ 0` and `M ≠ 0`
(`main.tex:733`). -/
def IsStrictSendMoreSolution (f : CryptLetter → Fin 10) : Prop :=
  IsSendMoreSolution f ∧ f .S ≠ 0 ∧ f .M ≠ 0

/-- The unique strict solution `9567 + 1085 = 10652` (`main.tex:773`). -/
def sendMoreCanonical : CryptLetter → Fin 10
  | .S => 9 | .E => 5 | .N => 6 | .D => 7
  | .M => 1 | .O => 0 | .R => 8 | .Y => 2

/-- Predicate symbols for the `SEND + MORE = MONEY` encoding (`main.tex:740–758`). -/
inductive CryptPred : Type where
  | letters
  | values
  | assign
  | free
  | assigned
  deriving DecidableEq

/-- Predicate arities for `CryptPred`. -/
@[expose]
def cryptArity : CryptPred → ℕ
  | .letters => 1
  | .values => 1
  | .assign => 2
  | .free => 2
  | .assigned => 1

/-- Variables used in the `SEND + MORE = MONEY` CaVE constraints. -/
inductive CryptVar : Type where
  | l1 | v1 | l2 | v2 | s | e | n | d | m | o | r | y
  deriving DecidableEq

/-- Domain type combining letters (`Sum.inl`) and decimal digits (`Sum.inr`). -/
abbrev CryptDom : Type := CryptLetter ⊕ Fin 10

/-- 1-argument tuple helper. -/
@[expose]
def carg1 {α : Type*} (a : α) : Fin 1 → α := fun _ ↦ a

/-- 2-argument tuple helper. -/
@[expose]
def carg2 {α : Type*} (a b : α) : Fin 2 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

/-- Ground atom `letters(l)`. -/
def cLetters (l : CryptLetter) : GroundAtom CryptPred cryptArity CryptDom :=
  ⟨.letters, carg1 (.inl l)⟩

/-- Ground atom `values(v)`. -/
def cValues (v : Fin 10) : GroundAtom CryptPred cryptArity CryptDom :=
  ⟨.values, carg1 (.inr v)⟩

/-- Ground atom `assign(l, v)`. -/
def cAssign (l : CryptLetter) (v : Fin 10) : GroundAtom CryptPred cryptArity CryptDom :=
  ⟨.assign, carg2 (.inl l) (.inr v)⟩

/-- Ground atom `free(l, v)`. -/
def cFree (l : CryptLetter) (v : Fin 10) : GroundAtom CryptPred cryptArity CryptDom :=
  ⟨.free, carg2 (.inl l) (.inr v)⟩

/-- Ground atom `assigned(l)`. -/
def cAssigned (l : CryptLetter) : GroundAtom CryptPred cryptArity CryptDom :=
  ⟨.assigned, carg1 (.inl l)⟩

private lemma cLetters_inj {a b : CryptLetter} (h : cLetters a = cLetters b) : a = b := by
  have hargs : carg1 (Sum.inl (β := Fin 10) a) = carg1 (Sum.inl b) := by injection h
  exact Sum.inl.inj (congrFun hargs ⟨0, Nat.zero_lt_one⟩)

private lemma cValues_inj {a b : Fin 10} (h : cValues a = cValues b) : a = b := by
  have hargs : carg1 (Sum.inr (α := CryptLetter) a) = carg1 (Sum.inr b) := by injection h
  exact Sum.inr.inj (congrFun hargs ⟨0, Nat.zero_lt_one⟩)

private lemma cAssign_inj {l₁ l₂ : CryptLetter} {v₁ v₂ : Fin 10}
    (h : cAssign l₁ v₁ = cAssign l₂ v₂) : l₁ = l₂ ∧ v₁ = v₂ := by
  have hargs : carg2 (Sum.inl l₁) (Sum.inr v₁) = carg2 (Sum.inl l₂) (Sum.inr v₂) := by injection h
  exact ⟨Sum.inl.inj (congrFun hargs ⟨0, by decide⟩),
    Sum.inr.inj (congrFun hargs ⟨1, by decide⟩)⟩

private lemma cFree_inj {l₁ l₂ : CryptLetter} {v₁ v₂ : Fin 10}
    (h : cFree l₁ v₁ = cFree l₂ v₂) : l₁ = l₂ ∧ v₁ = v₂ := by
  have hargs : carg2 (Sum.inl l₁) (Sum.inr v₁) = carg2 (Sum.inl l₂) (Sum.inr v₂) := by injection h
  exact ⟨Sum.inl.inj (congrFun hargs ⟨0, by decide⟩),
    Sum.inr.inj (congrFun hargs ⟨1, by decide⟩)⟩

private lemma cAssigned_inj {a b : CryptLetter} (h : cAssigned a = cAssigned b) : a = b := by
  have hargs : carg1 (Sum.inl (β := Fin 10) a) = carg1 (Sum.inl b) := by injection h
  exact Sum.inl.inj (congrFun hargs ⟨0, Nat.zero_lt_one⟩)

/-- The grounded normal logic program for `SEND + MORE = MONEY` (`main.tex:740–749`). -/
def sendMoreProgram : NormalProgram (GroundAtom CryptPred cryptArity CryptDom) :=
  let letterFacts := Finset.univ.image fun l : CryptLetter ↦ ⟨cLetters l, [], []⟩
  let valueFacts := Finset.univ.image fun v : Fin 10 ↦ ⟨cValues v, [], []⟩
  let assignClauses := Finset.univ.image fun p : CryptLetter × Fin 10 ↦
    ⟨cAssign p.1 p.2, [cLetters p.1, cValues p.2], [cFree p.1 p.2]⟩
  let freeClauses := Finset.univ.image fun p : CryptLetter × Fin 10 ↦
    ⟨cFree p.1 p.2, [cLetters p.1, cValues p.2], [cAssign p.1 p.2]⟩
  let assignedClauses := Finset.univ.image fun p : CryptLetter × Fin 10 ↦
    ⟨cAssigned p.1, [cLetters p.1, cValues p.2, cAssign p.1 p.2], []⟩
  letterFacts ∪ valueFacts ∪ assignClauses ∪ freeClauses ∪ assignedClauses

/-- Constraint 1 (`main.tex:743–744`): no letter takes two distinct values. -/
def smUniqueValHandler : ConstraintHandler CryptPred cryptArity CryptDom CryptVar where
  posEmitters :=
    [⟨.assign, carg2 (.var .l1) (.var .v1)⟩, ⟨.assign, carg2 (.var .l2) (.var .v2)⟩]
  negEmitters := []
  posVerifiers := [Verifier.eq .l1 .l2]
  negVerifiers := [Verifier.eq .v1 .v2]

/-- Constraint 2 (`main.tex:745–746`): no digit is assigned to two distinct letters. -/
def smInjectiveHandler : ConstraintHandler CryptPred cryptArity CryptDom CryptVar where
  posEmitters :=
    [⟨.assign, carg2 (.var .l1) (.var .v1)⟩, ⟨.assign, carg2 (.var .l2) (.var .v2)⟩]
  negEmitters := []
  posVerifiers := [Verifier.eq .v1 .v2]
  negVerifiers := [Verifier.eq .l1 .l2]

/-- Constraint 3 (`main.tex:750`): every letter must be assigned a digit. -/
def smTotalHandler : ConstraintHandler CryptPred cryptArity CryptDom CryptVar where
  posEmitters := [⟨.letters, carg1 (.var .l1)⟩]
  negEmitters := [⟨.assigned, carg1 (.var .l2)⟩]
  posVerifiers := [Verifier.eq .l1 .l2]
  negVerifiers := []

/-- Extract the numeric digit value from a `CryptDom` element (defaulting to `0` on letters). -/
def cryptDomVal : CryptDom → ℕ
  | .inr d => d.1
  | .inl _ => 0

/-- Verifier checking `SEND + MORE = MONEY` (`main.tex:755–757`). -/
def smEquationVerifier : Verifier CryptDom CryptVar where
  vars := [.s, .e, .n, .d, .m, .o, .r, .y]
  check f :=
    let sv := cryptDomVal (f ⟨0, by decide⟩)
    let ev := cryptDomVal (f ⟨1, by decide⟩)
    let nv := cryptDomVal (f ⟨2, by decide⟩)
    let dv := cryptDomVal (f ⟨3, by decide⟩)
    let mv := cryptDomVal (f ⟨4, by decide⟩)
    let ov := cryptDomVal (f ⟨5, by decide⟩)
    let rv := cryptDomVal (f ⟨6, by decide⟩)
    let yv := cryptDomVal (f ⟨7, by decide⟩)
    decide (sv * 1000 + ev * 100 + nv * 10 + dv + (mv * 1000 + ov * 100 + rv * 10 + ev) =
      mv * 10000 + ov * 1000 + nv * 100 + ev * 10 + yv)

/-- Constraint 4 (`main.tex:752–757`): the assigned digits must satisfy `SEND + MORE = MONEY`. -/
def smEquationHandler : ConstraintHandler CryptPred cryptArity CryptDom CryptVar where
  posEmitters :=
    [⟨.assign, carg2 (.const (.inl .S)) (.var .s)⟩,
     ⟨.assign, carg2 (.const (.inl .E)) (.var .e)⟩,
     ⟨.assign, carg2 (.const (.inl .N)) (.var .n)⟩,
     ⟨.assign, carg2 (.const (.inl .D)) (.var .d)⟩,
     ⟨.assign, carg2 (.const (.inl .M)) (.var .m)⟩,
     ⟨.assign, carg2 (.const (.inl .O)) (.var .o)⟩,
     ⟨.assign, carg2 (.const (.inl .R)) (.var .r)⟩,
     ⟨.assign, carg2 (.const (.inl .Y)) (.var .y)⟩]
  negEmitters := []
  posVerifiers := []
  negVerifiers := [smEquationVerifier]

/-- Verifier checking whether a variable is bound to digit `0` (`main.tex:733`). -/
def smIsZeroVerifier (v : CryptVar) : Verifier CryptDom CryptVar where
  vars := [v]
  check f := decide (f ⟨0, Nat.zero_lt_one⟩ = .inr 0)

/-- Leading-zero constraint `S ≠ 0` (`main.tex:733`). -/
def smNonzeroSHandler : ConstraintHandler CryptPred cryptArity CryptDom CryptVar where
  posEmitters := [⟨.assign, carg2 (.const (.inl .S)) (.var .s)⟩]
  negEmitters := []
  posVerifiers := [smIsZeroVerifier .s]
  negVerifiers := []

/-- Leading-zero constraint `M ≠ 0` (`main.tex:733`). -/
def smNonzeroMHandler : ConstraintHandler CryptPred cryptArity CryptDom CryptVar where
  posEmitters := [⟨.assign, carg2 (.const (.inl .M)) (.var .m)⟩]
  negEmitters := []
  posVerifiers := [smIsZeroVerifier .m]
  negVerifiers := []

/-- Canonical Herbrand interpretation associated to a relation `R : CryptLetter → Fin 10 → Prop`. -/
def sendMoreModel (R : CryptLetter → Fin 10 → Prop) :
    Set (GroundAtom CryptPred cryptArity CryptDom) :=
  {a | match a with
    | ⟨.letters, args⟩ => ∃ l, args ⟨0, by decide⟩ = .inl l
    | ⟨.values, args⟩ => ∃ v, args ⟨0, by decide⟩ = .inr v
    | ⟨.assign, args⟩ =>
        ∃ l v, args ⟨0, by decide⟩ = .inl l ∧ args ⟨1, by decide⟩ = .inr v ∧ R l v
    | ⟨.free, args⟩ =>
        ∃ l v, args ⟨0, by decide⟩ = .inl l ∧ args ⟨1, by decide⟩ = .inr v ∧ ¬ R l v
    | ⟨.assigned, args⟩ =>
        ∃ l, args ⟨0, by decide⟩ = .inl l ∧ ∃ v, R l v}

/-! ### Exact stable-model characterization (`main.tex:740–758`) -/

private lemma mem_sendMoreProgram_cases
    {c : NormalClause (GroundAtom CryptPred cryptArity CryptDom)} (hc : c ∈ sendMoreProgram) :
    (∃ l, c = ⟨cLetters l, [], []⟩) ∨
    (∃ v, c = ⟨cValues v, [], []⟩) ∨
    (∃ l v, c = ⟨cAssign l v, [cLetters l, cValues v], [cFree l v]⟩) ∨
    (∃ l v, c = ⟨cFree l v, [cLetters l, cValues v], [cAssign l v]⟩) ∨
    (∃ l v, c = ⟨cAssigned l, [cLetters l, cValues v, cAssign l v], []⟩) := by
  unfold sendMoreProgram at hc
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hc
  rcases hc with ((((⟨l, rfl⟩ | ⟨v, rfl⟩) | ⟨⟨l, v⟩, rfl⟩) | ⟨⟨l, v⟩, rfl⟩) | ⟨⟨l, v⟩, rfl⟩)
  · exact Or.inl ⟨l, rfl⟩
  · exact Or.inr (Or.inl ⟨v, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨l, v, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨l, v, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨l, v, rfl⟩)))

private lemma letters_mem_smp (l : CryptLetter) : ⟨cLetters l, [], []⟩ ∈ sendMoreProgram := by
  unfold sendMoreProgram
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inl (Or.inl (Or.inl ⟨l, rfl⟩)))

private lemma values_mem_smp (v : Fin 10) : ⟨cValues v, [], []⟩ ∈ sendMoreProgram := by
  unfold sendMoreProgram
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨v, rfl⟩)))

private lemma assign_mem_smp (l : CryptLetter) (v : Fin 10) :
    ⟨cAssign l v, [cLetters l, cValues v], [cFree l v]⟩ ∈ sendMoreProgram := by
  unfold sendMoreProgram
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inl (Or.inr ⟨(l, v), rfl⟩))

private lemma free_mem_smp (l : CryptLetter) (v : Fin 10) :
    ⟨cFree l v, [cLetters l, cValues v], [cAssign l v]⟩ ∈ sendMoreProgram := by
  unfold sendMoreProgram
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inr ⟨(l, v), rfl⟩)

private lemma assigned_mem_smp (l : CryptLetter) (v : Fin 10) :
    ⟨cAssigned l, [cLetters l, cValues v, cAssign l v], []⟩ ∈ sendMoreProgram := by
  unfold sendMoreProgram
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inr ⟨(l, v), rfl⟩

/-- Unconstrained stable models of `sendMoreProgram` correspond 1-to-1 with arbitrary relations
`R : CryptLetter → Fin 10 → Prop`. -/
theorem sendMoreProgram_isStableModel_iff (M : Set (GroundAtom CryptPred cryptArity CryptDom)) :
    IsStableModel sendMoreProgram M ↔ ∃ R : CryptLetter → Fin 10 → Prop, M = sendMoreModel R := by
  constructor
  · intro hM
    let R : CryptLetter → Fin 10 → Prop := fun l v ↦ cAssign l v ∈ M
    have hLet : ∀ l, cLetters l ∈ M := fun l ↦
      hM.satisfies_clause (letters_mem_smp l) (by simp) (by simp)
    have hVal : ∀ v, cValues v ∈ M := fun v ↦
      hM.satisfies_clause (values_mem_smp v) (by simp) (by simp)
    have hFree : ∀ l v, cFree l v ∈ M ↔ ¬ R l v := by
      intro l v
      constructor
      · intro hf
        rcases hM.exists_support hf with ⟨c, hc, hhead, _, hneg⟩
        rcases mem_sendMoreProgram_cases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ |
          ⟨l', v', rfl⟩ | ⟨_, _, rfl⟩
        · cases hhead
        · cases hhead
        · cases hhead
        · rcases cFree_inj hhead with ⟨rfl, rfl⟩
          exact hneg (cAssign l' v') (by simp)
        · cases hhead
      · intro hnr
        refine hM.satisfies_clause (free_mem_smp l v) ?_ ?_
        · intro b hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact hLet l
          · exact hVal v
        · intro b hb
          simp only [List.mem_singleton] at hb
          subst hb
          exact hnr
    have hAssd : ∀ l, cAssigned l ∈ M ↔ ∃ v, R l v := by
      intro l
      constructor
      · intro ha
        rcases hM.exists_support ha with ⟨c, hc, hhead, hpos, _⟩
        rcases mem_sendMoreProgram_cases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ |
          ⟨_, _, rfl⟩ | ⟨l', v', rfl⟩
        · cases hhead
        · cases hhead
        · cases hhead
        · cases hhead
        · rcases cAssigned_inj hhead with rfl
          exact ⟨v', hpos (cAssign l' v') (by simp)⟩
      · rintro ⟨v, hv⟩
        refine hM.satisfies_clause (assigned_mem_smp l v) ?_ (by simp)
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · exact hLet l
        · exact hVal v
        · exact hv
    refine ⟨R, ?_⟩
    ext a
    rcases a with ⟨p, args⟩
    cases p with
    | letters =>
      cases h0 : args ⟨0, by decide⟩ with
      | inl l =>
        have ha : GroundAtom.mk CryptPred.letters args = cLetters l := by
          change GroundAtom.mk CryptPred.letters args = GroundAtom.mk CryptPred.letters (carg1 _)
          congr 1; funext ⟨k, hk⟩; match k, hk with | 0, _ => exact h0
        rw [ha]
        exact ⟨fun _ ↦ ⟨l, rfl⟩, fun _ ↦ hLet l⟩
      | inr d =>
        constructor
        · intro hm
          rcases hM.exists_support hm with ⟨c, hc, hhead, _, _⟩
          rcases mem_sendMoreProgram_cases hc with ⟨l, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ |
            ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
          · have hargs : carg1 (Sum.inl (β := Fin 10) l) = args := by injection hhead
            subst hargs; simp [carg1] at h0
          · cases hhead
          · cases hhead
          · cases hhead
          · cases hhead
        · rintro ⟨l, hl⟩; rw [h0] at hl; cases hl
    | values =>
      cases h0 : args ⟨0, by decide⟩ with
      | inr v =>
        have ha : GroundAtom.mk CryptPred.values args = cValues v := by
          change GroundAtom.mk CryptPred.values args = GroundAtom.mk CryptPred.values (carg1 _)
          congr 1; funext ⟨k, hk⟩; match k, hk with | 0, _ => exact h0
        rw [ha]
        exact ⟨fun _ ↦ ⟨v, rfl⟩, fun _ ↦ hVal v⟩
      | inl l =>
        constructor
        · intro hm
          rcases hM.exists_support hm with ⟨c, hc, hhead, _, _⟩
          rcases mem_sendMoreProgram_cases hc with ⟨_, rfl⟩ | ⟨v, rfl⟩ | ⟨_, _, rfl⟩ |
            ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
          · cases hhead
          · have hargs : carg1 (Sum.inr (α := CryptLetter) v) = args := by injection hhead
            subst hargs; simp [carg1] at h0
          · cases hhead
          · cases hhead
          · cases hhead
        · rintro ⟨v, hv⟩; rw [h0] at hv; cases hv
    | assign =>
      cases h0 : args ⟨0, by decide⟩ with
      | inr d =>
        constructor
        · intro hm
          rcases hM.exists_support hm with ⟨c, hc, hhead, _, _⟩
          rcases mem_sendMoreProgram_cases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨l, v, rfl⟩ |
            ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
          · cases hhead
          · cases hhead
          · have hargs : carg2 (Sum.inl l) (Sum.inr v) = args := by injection hhead
            subst hargs; simp [carg2] at h0
          · cases hhead
          · cases hhead
        · rintro ⟨l, _, hl, _, _⟩; rw [h0] at hl; cases hl
      | inl l =>
        cases h1 : args ⟨1, by decide⟩ with
        | inl l' =>
          constructor
          · intro hm
            rcases hM.exists_support hm with ⟨c, hc, hhead, _, _⟩
            rcases mem_sendMoreProgram_cases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨l0, v0, rfl⟩ |
              ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
            · cases hhead
            · cases hhead
            · have hargs : carg2 (Sum.inl l0) (Sum.inr v0) = args := by injection hhead
              subst hargs; simp [carg2] at h1
            · cases hhead
            · cases hhead
          · rintro ⟨_, v, _, hv, _⟩; rw [h1] at hv; cases hv
        | inr v =>
          have ha : GroundAtom.mk CryptPred.assign args = cAssign l v := by
            change GroundAtom.mk CryptPred.assign args = GroundAtom.mk CryptPred.assign (carg2 _ _)
            congr 1; funext ⟨k, hk⟩; match k, hk with | 0, _ => exact h0 | 1, _ => exact h1
          rw [ha]
          constructor
          · intro hm; exact ⟨l, v, rfl, rfl, hm⟩
          · rintro ⟨l', v', hl', hv', hr⟩
            rcases Sum.inl.inj hl' with rfl
            rcases Sum.inr.inj hv' with rfl
            exact hr
    | free =>
      cases h0 : args ⟨0, by decide⟩ with
      | inr d =>
        constructor
        · intro hm
          rcases hM.exists_support hm with ⟨c, hc, hhead, _, _⟩
          rcases mem_sendMoreProgram_cases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ |
            ⟨l, v, rfl⟩ | ⟨_, _, rfl⟩
          · cases hhead
          · cases hhead
          · cases hhead
          · have hargs : carg2 (Sum.inl l) (Sum.inr v) = args := by injection hhead
            subst hargs; simp [carg2] at h0
          · cases hhead
        · rintro ⟨l, _, hl, _, _⟩; rw [h0] at hl; cases hl
      | inl l =>
        cases h1 : args ⟨1, by decide⟩ with
        | inl l' =>
          constructor
          · intro hm
            rcases hM.exists_support hm with ⟨c, hc, hhead, _, _⟩
            rcases mem_sendMoreProgram_cases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ |
              ⟨l0, v0, rfl⟩ | ⟨_, _, rfl⟩
            · cases hhead
            · cases hhead
            · cases hhead
            · have hargs : carg2 (Sum.inl l0) (Sum.inr v0) = args := by injection hhead
              subst hargs; simp [carg2] at h1
            · cases hhead
          · rintro ⟨_, v, _, hv, _⟩; rw [h1] at hv; cases hv
        | inr v =>
          have ha : GroundAtom.mk CryptPred.free args = cFree l v := by
            change GroundAtom.mk CryptPred.free args = GroundAtom.mk CryptPred.free (carg2 _ _)
            congr 1; funext ⟨k, hk⟩; match k, hk with | 0, _ => exact h0 | 1, _ => exact h1
          rw [ha]
          constructor
          · intro hm; exact ⟨l, v, rfl, rfl, (hFree l v).mp hm⟩
          · rintro ⟨l', v', hl', hv', hnr⟩
            rcases Sum.inl.inj hl' with rfl
            rcases Sum.inr.inj hv' with rfl
            exact (hFree l v).mpr hnr
    | assigned =>
      cases h0 : args ⟨0, by decide⟩ with
      | inr d =>
        constructor
        · intro hm
          rcases hM.exists_support hm with ⟨c, hc, hhead, _, _⟩
          rcases mem_sendMoreProgram_cases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ |
            ⟨_, _, rfl⟩ | ⟨l, _, rfl⟩
          · cases hhead
          · cases hhead
          · cases hhead
          · cases hhead
          · have hargs : carg1 (Sum.inl (β := Fin 10) l) = args := by injection hhead
            subst hargs; simp [carg1] at h0
        · rintro ⟨l, hl, _⟩; rw [h0] at hl; cases hl
      | inl l =>
        have ha : GroundAtom.mk CryptPred.assigned args = cAssigned l := by
          change GroundAtom.mk CryptPred.assigned args = GroundAtom.mk CryptPred.assigned (carg1 _)
          congr 1; funext ⟨k, hk⟩; match k, hk with | 0, _ => exact h0
        rw [ha]
        constructor
        · intro hm; exact ⟨l, rfl, (hAssd l).mp hm⟩
        · rintro ⟨l', hl', hv⟩
          rcases Sum.inl.inj hl' with rfl
          exact (hAssd l).mpr hv
  · rintro ⟨R, rfl⟩
    let M := sendMoreModel R
    apply isStableModel_of_subset_leastModel_and_isDefiniteModel
    · intro a ha
      have hLetL : ∀ l, cLetters l ∈ leastModel (reduct sendMoreProgram M) := fun l ↦
        mem_leastModel_of_reduct (letters_mem_smp l) (by simp) (by simp)
      have hValL : ∀ v, cValues v ∈ leastModel (reduct sendMoreProgram M) := fun v ↦
        mem_leastModel_of_reduct (values_mem_smp v) (by simp) (by simp)
      have hAssL : ∀ l v, R l v → cAssign l v ∈ leastModel (reduct sendMoreProgram M) := by
        intro l v hrlv
        refine mem_leastModel_of_reduct (assign_mem_smp l v) ?_ ?_
        · intro b hb hmem
          simp only [List.mem_singleton] at hb
          subst hb
          rcases hmem with ⟨l', v', hl', hv', hnr⟩
          rcases Sum.inl.inj hl' with rfl
          rcases Sum.inr.inj hv' with rfl
          exact hnr hrlv
        · intro b hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact hLetL l
          · exact hValL v
      rcases a with ⟨p, args⟩
      cases p with
      | letters =>
        rcases ha with ⟨l, hl⟩
        have hEq : GroundAtom.mk CryptPred.letters args = cLetters l := by
          change GroundAtom.mk CryptPred.letters args = GroundAtom.mk CryptPred.letters (carg1 _)
          congr 1; funext ⟨k, hk⟩; match k, hk with | 0, _ => exact hl
        rw [hEq]; exact hLetL l
      | values =>
        rcases ha with ⟨v, hv⟩
        have hEq : GroundAtom.mk CryptPred.values args = cValues v := by
          change GroundAtom.mk CryptPred.values args = GroundAtom.mk CryptPred.values (carg1 _)
          congr 1; funext ⟨k, hk⟩; match k, hk with | 0, _ => exact hv
        rw [hEq]; exact hValL v
      | assign =>
        rcases ha with ⟨l, v, hl, hv, hrlv⟩
        have hEq : GroundAtom.mk CryptPred.assign args = cAssign l v := by
          change GroundAtom.mk CryptPred.assign args = GroundAtom.mk CryptPred.assign (carg2 _ _)
          congr 1; funext ⟨k, hk⟩; match k, hk with | 0, _ => exact hl | 1, _ => exact hv
        rw [hEq]; exact hAssL l v hrlv
      | free =>
        rcases ha with ⟨l, v, hl, hv, hnr⟩
        have hEq : GroundAtom.mk CryptPred.free args = cFree l v := by
          change GroundAtom.mk CryptPred.free args = GroundAtom.mk CryptPred.free (carg2 _ _)
          congr 1; funext ⟨k, hk⟩; match k, hk with | 0, _ => exact hl | 1, _ => exact hv
        rw [hEq]
        refine mem_leastModel_of_reduct (free_mem_smp l v) ?_ ?_
        · intro b hb hmem
          simp only [List.mem_singleton] at hb
          subst hb
          rcases hmem with ⟨l', v', hl', hv', hr⟩
          rcases Sum.inl.inj hl' with rfl
          rcases Sum.inr.inj hv' with rfl
          exact hnr hr
        · intro b hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact hLetL l
          · exact hValL v
      | assigned =>
        rcases ha with ⟨l, hl, v, hrlv⟩
        have hEq : GroundAtom.mk CryptPred.assigned args = cAssigned l := by
          change GroundAtom.mk CryptPred.assigned args = GroundAtom.mk CryptPred.assigned (carg1 _)
          congr 1; funext ⟨k, hk⟩; match k, hk with | 0, _ => exact hl
        rw [hEq]
        refine mem_leastModel_of_reduct (assigned_mem_smp l v) (by simp) ?_
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · exact hLetL l
        · exact hValL v
        · exact hAssL l v hrlv
    · rw [isDefiniteModel_reduct_iff]
      intro c hc hneg hbody
      rcases mem_sendMoreProgram_cases hc with ⟨l, rfl⟩ | ⟨v, rfl⟩ | ⟨l, v, rfl⟩ |
        ⟨l, v, rfl⟩ | ⟨l, v, rfl⟩
      · exact ⟨l, rfl⟩
      · exact ⟨v, rfl⟩
      · refine ⟨l, v, rfl, rfl, ?_⟩
        by_contra hnr
        exact hneg (cFree l v) (by simp) ⟨l, v, rfl, rfl, hnr⟩
      · refine ⟨l, v, rfl, rfl, ?_⟩
        intro hr
        exact hneg (cAssign l v) (by simp) ⟨l, v, rfl, rfl, hr⟩
      · rcases hbody (cAssign l v) (by simp) with ⟨l', v', hl', hv', hr⟩
        rcases Sum.inl.inj hl' with rfl
        rcases Sum.inr.inj hv' with rfl
        exact ⟨l, rfl, v, hr⟩

/-- Soundness and completeness of the four listed `SEND + MORE = MONEY` CaVE constraints
(`main.tex:740–758`): stable models of `sendMoreProgram` satisfying the four CaVE constraint
handlers correspond 1-to-1 with `IsSendMoreSolution f`. -/
theorem sendMoreProgram_cave_stableModel_iff
    (M : Set (GroundAtom CryptPred cryptArity CryptDom)) :
    (IsStableModel sendMoreProgram M ∧
      smUniqueValHandler.Satisfied M ∧
      smInjectiveHandler.Satisfied M ∧
      smTotalHandler.Satisfied M ∧
      smEquationHandler.Satisfied M) ↔
    ∃ f : CryptLetter → Fin 10,
      IsSendMoreSolution f ∧ M = sendMoreModel (fun l v ↦ f l = v) := by
  rw [sendMoreProgram_isStableModel_iff]
  constructor
  · rintro ⟨⟨R, rfl⟩, huniq, hinj, htot, heqn⟩
    rw [ConstraintHandler.satisfied_iff_not_violated,
      ConstraintHandler.violated_iff] at huniq hinj htot heqn
    have hR_tot : ∀ l : CryptLetter, ∃ v : Fin 10, R l v := by
      intro l
      by_contra hno
      apply htot
      let σ : CryptVar → CryptDom := fun _ ↦ .inl l
      refine ⟨σ, (ConstraintHandler.violatedAt_iff _ _ σ).mpr ⟨?_, ?_⟩⟩
      · rw [ConstraintHandler.emittersMatch_iff]
        refine ⟨?_, ?_⟩
        · intro e he
          simp only [smTotalHandler, List.mem_singleton] at he
          subst he
          exact ⟨l, by simp [carg1, σ]⟩
        · intro e he hmem
          simp only [smTotalHandler, List.mem_singleton] at he
          subst he
          rcases hmem with ⟨l', hl', hv⟩
          have hll : l' = l := by simpa [carg1, σ] using hl'.symm
          subst hll
          exact hno hv
      · rw [ConstraintHandler.verifiersHold_eq_true_iff]
        refine ⟨?_, by simp [smTotalHandler]⟩
        intro v hv
        simp only [smTotalHandler, List.mem_singleton] at hv
        subst hv
        exact (Verifier.eval_eq_iff .l1 .l2 σ).mpr rfl
    have hR_fun : ∀ l v₁ v₂, R l v₁ → R l v₂ → v₁ = v₂ := by
      intro l v₁ v₂ h1 h2
      by_contra hne
      apply huniq
      let σ : CryptVar → CryptDom
        | .l1 => .inl l | .v1 => .inr v₁ | .l2 => .inl l | .v2 => .inr v₂ | _ => .inl l
      refine ⟨σ, (ConstraintHandler.violatedAt_iff _ _ σ).mpr ⟨?_, ?_⟩⟩
      · rw [ConstraintHandler.emittersMatch_iff]
        refine ⟨?_, by simp [smUniqueValHandler]⟩
        intro e he
        simp only [smUniqueValHandler, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨l, v₁, by simp [carg2, σ], by simp [carg2, σ], h1⟩
        · exact ⟨l, v₂, by simp [carg2, σ], by simp [carg2, σ], h2⟩
      · rw [ConstraintHandler.verifiersHold_eq_true_iff]
        refine ⟨?_, ?_⟩
        · intro v hv
          simp only [smUniqueValHandler, List.mem_singleton] at hv
          subst hv
          exact (Verifier.eval_eq_iff .l1 .l2 σ).mpr rfl
        · intro v hv
          simp only [smUniqueValHandler, List.mem_singleton] at hv
          subst hv
          rw [Bool.eq_false_iff, ne_eq, Verifier.eval_eq_iff]
          exact fun h ↦ hne (Sum.inr.inj h)
    have hR_inj : ∀ l₁ l₂ v, R l₁ v → R l₂ v → l₁ = l₂ := by
      intro l₁ l₂ v h1 h2
      by_contra hne
      apply hinj
      let σ : CryptVar → CryptDom
        | .l1 => .inl l₁ | .v1 => .inr v | .l2 => .inl l₂ | .v2 => .inr v | _ => .inl l₁
      refine ⟨σ, (ConstraintHandler.violatedAt_iff _ _ σ).mpr ⟨?_, ?_⟩⟩
      · rw [ConstraintHandler.emittersMatch_iff]
        refine ⟨?_, by simp [smInjectiveHandler]⟩
        intro e he
        simp only [smInjectiveHandler, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨l₁, v, by simp [carg2, σ], by simp [carg2, σ], h1⟩
        · exact ⟨l₂, v, by simp [carg2, σ], by simp [carg2, σ], h2⟩
      · rw [ConstraintHandler.verifiersHold_eq_true_iff]
        refine ⟨?_, ?_⟩
        · intro v hv
          simp only [smInjectiveHandler, List.mem_singleton] at hv
          subst hv
          exact (Verifier.eval_eq_iff .v1 .v2 σ).mpr rfl
        · intro v hv
          simp only [smInjectiveHandler, List.mem_singleton] at hv
          subst hv
          rw [Bool.eq_false_iff, ne_eq, Verifier.eval_eq_iff]
          exact fun h ↦ hne (Sum.inl.inj h)
    classical
    let f : CryptLetter → Fin 10 := fun l ↦ Classical.choose (hR_tot l)
    have hf : ∀ l, R l (f l) := fun l ↦ Classical.choose_spec (hR_tot l)
    have hR_eq : R = fun l v ↦ f l = v := by
      funext l v
      exact propext ⟨fun h ↦ hR_fun l (f l) v (hf l) h, fun h ↦ h ▸ hf l⟩
    have hf_inj : Function.Injective f := fun l₁ l₂ heq ↦
      hR_inj l₁ l₂ (f l₁) (hf l₁) (heq ▸ hf l₂)
    have hf_eqn : sendMoreEquation f := by
      by_contra hneq
      apply heqn
      let σ : CryptVar → CryptDom
        | .s => .inr (f .S) | .e => .inr (f .E) | .n => .inr (f .N) | .d => .inr (f .D)
        | .m => .inr (f .M) | .o => .inr (f .O) | .r => .inr (f .R) | .y => .inr (f .Y)
        | _ => .inl .S
      refine ⟨σ, (ConstraintHandler.violatedAt_iff _ _ σ).mpr ⟨?_, ?_⟩⟩
      · rw [ConstraintHandler.emittersMatch_iff]
        refine ⟨?_, by simp [smEquationHandler]⟩
        intro e he
        simp only [smEquationHandler, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨.S, f .S, by simp [carg2, σ], by simp [carg2, σ], hf .S⟩
        · exact ⟨.E, f .E, by simp [carg2, σ], by simp [carg2, σ], hf .E⟩
        · exact ⟨.N, f .N, by simp [carg2, σ], by simp [carg2, σ], hf .N⟩
        · exact ⟨.D, f .D, by simp [carg2, σ], by simp [carg2, σ], hf .D⟩
        · exact ⟨.M, f .M, by simp [carg2, σ], by simp [carg2, σ], hf .M⟩
        · exact ⟨.O, f .O, by simp [carg2, σ], by simp [carg2, σ], hf .O⟩
        · exact ⟨.R, f .R, by simp [carg2, σ], by simp [carg2, σ], hf .R⟩
        · exact ⟨.Y, f .Y, by simp [carg2, σ], by simp [carg2, σ], hf .Y⟩
      · rw [ConstraintHandler.verifiersHold_eq_true_iff]
        refine ⟨by simp [smEquationHandler], ?_⟩
        intro v hv
        simp only [smEquationHandler, List.mem_singleton] at hv
        subst hv
        rw [Verifier.eval_eq_check]
        simp only [smEquationVerifier, List.get_eq_getElem, List.getElem_cons_zero,
          List.getElem_cons_succ, σ, cryptDomVal, decide_eq_false_iff_not]
        exact hneq
    exact ⟨f, ⟨hf_inj, hf_eqn⟩, by rw [hR_eq]⟩
  · rintro ⟨f, ⟨hf_inj, hf_eqn⟩, rfl⟩
    refine ⟨⟨fun l v ↦ f l = v, rfl⟩, ?_, ?_, ?_, ?_⟩
    · rw [ConstraintHandler.satisfied_iff_not_violated, ConstraintHandler.violated_iff]
      rintro ⟨σ, hvat⟩
      rcases (ConstraintHandler.violatedAt_iff _ _ σ).mp hvat with ⟨hmatch, hv⟩
      rcases (ConstraintHandler.emittersMatch_iff _ _ σ).mp hmatch with ⟨hpos, _⟩
      rw [ConstraintHandler.verifiersHold_eq_true_iff] at hv
      have hl : σ .l1 = σ .l2 :=
        (Verifier.eval_eq_iff .l1 .l2 σ).mp
          (hv.1 (Verifier.eq .l1 .l2) (by simp [smUniqueValHandler]))
      have hne : σ .v1 ≠ σ .v2 := by
        intro heq
        have h1 := (Verifier.eval_eq_iff .v1 .v2 σ).mpr heq
        have h2 := hv.2 (Verifier.eq .v1 .v2) (by simp [smUniqueValHandler])
        rw [h1] at h2; cases h2
      rcases hpos ⟨.assign, carg2 (.var .l1) (.var .v1)⟩ (by simp [smUniqueValHandler]) with
        ⟨l₁, v₁, hl1, hv1, hf1⟩
      rcases hpos ⟨.assign, carg2 (.var .l2) (.var .v2)⟩ (by simp [smUniqueValHandler]) with
        ⟨l₂, v₂, hl2, hv2, hf2⟩
      simp only [carg2, Term.eval_var] at hl1 hv1 hl2 hv2
      have hl12 : l₁ = l₂ := Sum.inl.inj (hl1.symm.trans (hl.trans hl2))
      subst hl12
      exact hne (hv1.trans (by rw [← hf1, hf2]; exact hv2.symm))
    · rw [ConstraintHandler.satisfied_iff_not_violated, ConstraintHandler.violated_iff]
      rintro ⟨σ, hvat⟩
      rcases (ConstraintHandler.violatedAt_iff _ _ σ).mp hvat with ⟨hmatch, hv⟩
      rcases (ConstraintHandler.emittersMatch_iff _ _ σ).mp hmatch with ⟨hpos, _⟩
      rw [ConstraintHandler.verifiersHold_eq_true_iff] at hv
      have hv12 : σ .v1 = σ .v2 :=
        (Verifier.eval_eq_iff .v1 .v2 σ).mp
          (hv.1 (Verifier.eq .v1 .v2) (by simp [smInjectiveHandler]))
      have hne : σ .l1 ≠ σ .l2 := by
        intro heq
        have h1 := (Verifier.eval_eq_iff .l1 .l2 σ).mpr heq
        have h2 := hv.2 (Verifier.eq .l1 .l2) (by simp [smInjectiveHandler])
        rw [h1] at h2; cases h2
      rcases hpos ⟨.assign, carg2 (.var .l1) (.var .v1)⟩ (by simp [smInjectiveHandler]) with
        ⟨l₁, v₁, hl1, hv1, hf1⟩
      rcases hpos ⟨.assign, carg2 (.var .l2) (.var .v2)⟩ (by simp [smInjectiveHandler]) with
        ⟨l₂, v₂, hl2, hv2, hf2⟩
      simp only [carg2, Term.eval_var] at hl1 hv1 hl2 hv2
      have hveq : v₁ = v₂ := Sum.inr.inj (hv1.symm.trans (hv12.trans hv2))
      have hleq : l₁ = l₂ := hf_inj (hf1.trans (hveq.trans hf2.symm))
      exact hne (hl1.trans (by rw [hleq]; exact hl2.symm))
    · rw [ConstraintHandler.satisfied_iff_not_violated, ConstraintHandler.violated_iff]
      rintro ⟨σ, hvat⟩
      rcases (ConstraintHandler.violatedAt_iff _ _ σ).mp hvat with ⟨hmatch, hv⟩
      rcases (ConstraintHandler.emittersMatch_iff _ _ σ).mp hmatch with ⟨hpos, hneg⟩
      rw [ConstraintHandler.verifiersHold_eq_true_iff] at hv
      have hl : σ .l1 = σ .l2 :=
        (Verifier.eval_eq_iff .l1 .l2 σ).mp
          (hv.1 (Verifier.eq .l1 .l2) (by simp [smTotalHandler]))
      rcases hpos ⟨.letters, carg1 (.var .l1)⟩ (by simp [smTotalHandler]) with ⟨l, hl1⟩
      simp only [carg1, Term.eval_var] at hl1
      apply hneg ⟨.assigned, carg1 (.var .l2)⟩ (by simp [smTotalHandler])
      exact ⟨l, by simpa [carg1, ← hl] using hl1, f l, rfl⟩
    · rw [ConstraintHandler.satisfied_iff_not_violated, ConstraintHandler.violated_iff]
      rintro ⟨σ, hvat⟩
      rcases (ConstraintHandler.violatedAt_iff _ _ σ).mp hvat with ⟨hmatch, hv⟩
      rcases (ConstraintHandler.emittersMatch_iff _ _ σ).mp hmatch with ⟨hpos, _⟩
      rw [ConstraintHandler.verifiersHold_eq_true_iff] at hv
      have hslot : ∀ (L : CryptLetter) (x : CryptVar),
          ⟨.assign, carg2 (.const (.inl L)) (.var x)⟩ ∈ smEquationHandler.posEmitters →
          σ x = .inr (f L) := by
        intro L x hx
        rcases hpos _ hx with ⟨l', v', hl', hv', hf'⟩
        simp only [carg2, Term.eval_const, Term.eval_var] at hl' hv'
        rcases Sum.inl.inj hl' with rfl
        rw [hv', hf']
      have hs : σ .s = .inr (f .S) := hslot .S .s (by simp [smEquationHandler])
      have he : σ .e = .inr (f .E) := hslot .E .e (by simp [smEquationHandler])
      have hn : σ .n = .inr (f .N) := hslot .N .n (by simp [smEquationHandler])
      have hd : σ .d = .inr (f .D) := hslot .D .d (by simp [smEquationHandler])
      have hm : σ .m = .inr (f .M) := hslot .M .m (by simp [smEquationHandler])
      have ho : σ .o = .inr (f .O) := hslot .O .o (by simp [smEquationHandler])
      have hr : σ .r = .inr (f .R) := hslot .R .r (by simp [smEquationHandler])
      have hy : σ .y = .inr (f .Y) := hslot .Y .y (by simp [smEquationHandler])
      have hfalse := hv.2 smEquationVerifier (by simp [smEquationHandler])
      rw [Verifier.eval_eq_check] at hfalse
      simp only [smEquationVerifier, List.get_eq_getElem, List.getElem_cons_zero,
        List.getElem_cons_succ, hs, he, hn, hd, hm, ho, hr, hy, cryptDomVal,
        decide_eq_false_iff_not] at hfalse
      exact hfalse hf_eqn

/-- Adding the leading-zero CaVE constraints `smNonzeroSHandler` and `smNonzeroMHandler`
(`main.tex:733`) restricts stable models 1-to-1 to strict solutions `IsStrictSendMoreSolution`. -/
theorem sendMoreProgram_strict_cave_stableModel_iff
    (M : Set (GroundAtom CryptPred cryptArity CryptDom)) :
    (IsStableModel sendMoreProgram M ∧
      smUniqueValHandler.Satisfied M ∧
      smInjectiveHandler.Satisfied M ∧
      smTotalHandler.Satisfied M ∧
      smEquationHandler.Satisfied M ∧
      smNonzeroSHandler.Satisfied M ∧
      smNonzeroMHandler.Satisfied M) ↔
    ∃ f : CryptLetter → Fin 10,
      IsStrictSendMoreSolution f ∧ M = sendMoreModel (fun l v ↦ f l = v) := by
  have haux :
      (IsStableModel sendMoreProgram M ∧
        smUniqueValHandler.Satisfied M ∧
        smInjectiveHandler.Satisfied M ∧
        smTotalHandler.Satisfied M ∧
        smEquationHandler.Satisfied M ∧
        smNonzeroSHandler.Satisfied M ∧
        smNonzeroMHandler.Satisfied M) ↔
      ((IsStableModel sendMoreProgram M ∧
        smUniqueValHandler.Satisfied M ∧
        smInjectiveHandler.Satisfied M ∧
        smTotalHandler.Satisfied M ∧
        smEquationHandler.Satisfied M) ∧
        smNonzeroSHandler.Satisfied M ∧
        smNonzeroMHandler.Satisfied M) := by tauto
  rw [haux, sendMoreProgram_cave_stableModel_iff]
  have hnz : ∀ (f : CryptLetter → Fin 10) (L : CryptLetter) (x : CryptVar),
      let H : ConstraintHandler CryptPred cryptArity CryptDom CryptVar :=
        { posEmitters := [⟨.assign, carg2 (.const (.inl L)) (.var x)⟩]
          negEmitters := []
          posVerifiers := [smIsZeroVerifier x]
          negVerifiers := [] }
      H.Satisfied (sendMoreModel (fun l v ↦ f l = v)) ↔ f L ≠ 0 := by
    intro f L x H
    rw [ConstraintHandler.satisfied_iff_not_violated, ConstraintHandler.violated_iff]
    constructor
    · intro hsat hz
      apply hsat
      let σ : CryptVar → CryptDom := fun _ ↦ .inr 0
      refine ⟨σ, (ConstraintHandler.violatedAt_iff _ _ σ).mpr ⟨?_, ?_⟩⟩
      · rw [ConstraintHandler.emittersMatch_iff]
        refine ⟨?_, by simp [H]⟩
        intro e he
        simp only [H, List.mem_singleton] at he
        subst he
        exact ⟨L, 0, by simp [carg2], by simp [carg2, σ], hz⟩
      · rw [ConstraintHandler.verifiersHold_eq_true_iff]
        refine ⟨?_, by simp [H]⟩
        intro v hv
        simp only [H, List.mem_singleton] at hv
        subst hv
        rw [Verifier.eval_eq_check]
        simp [smIsZeroVerifier, σ]
    · rintro hne ⟨σ, hvat⟩
      rcases (ConstraintHandler.violatedAt_iff _ _ σ).mp hvat with ⟨hmatch, hv⟩
      rcases (ConstraintHandler.emittersMatch_iff _ _ σ).mp hmatch with ⟨hpos, _⟩
      rw [ConstraintHandler.verifiersHold_eq_true_iff] at hv
      rcases hpos ⟨.assign, carg2 (.const (.inl L)) (.var x)⟩ (by simp [H]) with
        ⟨l', v', hl', hv', hf'⟩
      simp only [carg2, Term.eval_const, Term.eval_var] at hl' hv'
      rcases Sum.inl.inj hl' with rfl
      have htr := hv.1 (smIsZeroVerifier x) (by simp [H])
      rw [Verifier.eval_eq_check] at htr
      simp only [smIsZeroVerifier, List.get_eq_getElem, List.getElem_cons_zero,
        decide_eq_true_eq] at htr
      have hv0 : v' = 0 := Sum.inr.inj (hv'.symm.trans htr)
      exact hne (hf'.trans hv0)
  constructor
  · rintro ⟨⟨f, hsol, rfl⟩, hS, hM⟩
    exact ⟨f, ⟨hsol, (hnz f .S .s).mp hS, (hnz f .M .m).mp hM⟩, rfl⟩
  · rintro ⟨f, ⟨hsol, hS, hM⟩, rfl⟩
    exact ⟨⟨f, hsol, rfl⟩, (hnz f .S .s).mpr hS, (hnz f .M .m).mpr hM⟩

/-! ### Query verification, uniqueness, and leading-zero formalization note (`main.tex:767–785`) -/

/-- Query 1 verification (`main.tex:768–773`): `(9, 5, 6, 7, 1, 0, 8, 2)` is a strict solution
(`9567 + 1085 = 10652`). -/
theorem sendMore_canonical_valid : IsStrictSendMoreSolution sendMoreCanonical := by
  refine ⟨⟨?_, by unfold sendMoreEquation; decide⟩, by decide, by decide⟩
  intro a b hab
  cases a <;> cases b <;> first | rfl | cases hab

/-- Query 2 impossibility (`main.tex:774–775`): no solution (even permitting leading zeros) assigns
`M = 2`. -/
theorem sendMore_m_eq_two_impossible :
    ¬ ∃ f : CryptLetter → Fin 10, IsSendMoreSolution f ∧ f .M = 2 := by
  rintro ⟨f, ⟨_, heqn⟩, hm⟩
  unfold sendMoreEquation at heqn
  have hm' : (f .M).1 = 2 := congrArg Fin.val hm
  have hs := (f .S).2
  have he := (f .E).2
  have hn := (f .N).2
  have hd := (f .D).2
  have ho := (f .O).2
  have hr := (f .R).2
  have hy := (f .Y).2
  omega

/-- Uniqueness of `SEND + MORE = MONEY` under the leading-zero restriction (`main.tex:733,
768–782`): `(9, 5, 6, 7, 1, 0, 8, 2)` is the unique strict solution (and hence also the unique
strict completion of Query 3's partial assignment `E = 5, N = 6`). -/
theorem sendMore_unique_strict_solution (f : CryptLetter → Fin 10) :
    IsStrictSendMoreSolution f ↔ f = sendMoreCanonical := by
  constructor
  · rintro ⟨⟨hinj, heqn⟩, hS0, hM0⟩
    unfold sendMoreEquation at heqn
    have hS : (f .S).1 < 10 := (f .S).2
    have hE : (f .E).1 < 10 := (f .E).2
    have hN : (f .N).1 < 10 := (f .N).2
    have hD : (f .D).1 < 10 := (f .D).2
    have hM : (f .M).1 < 10 := (f .M).2
    have hO : (f .O).1 < 10 := (f .O).2
    have hR : (f .R).1 < 10 := (f .R).2
    have hY : (f .Y).1 < 10 := (f .Y).2
    have hne : ∀ a b : CryptLetter, a ≠ b → (f a).1 ≠ (f b).1 :=
      fun a b hab heq ↦ hab (hinj (Fin.ext heq))
    have hMpos : (f .M).1 ≠ 0 := fun h ↦ hM0 (Fin.ext h)
    have hM1 : (f .M).1 = 1 := by omega
    have hOM : (f .O).1 ≠ (f .M).1 := hne .O .M (by decide)
    have hO0 : (f .O).1 = 0 := by omega
    have hS9 : (f .S).1 = 9 := by omega
    have hEN : (f .E).1 ≠ (f .N).1 := hne .E .N (by decide)
    have hEM : (f .E).1 ≠ (f .M).1 := hne .E .M (by decide)
    have hEO : (f .E).1 ≠ (f .O).1 := hne .E .O (by decide)
    have hES : (f .E).1 ≠ (f .S).1 := hne .E .S (by decide)
    have hDM : (f .D).1 ≠ (f .M).1 := hne .D .M (by decide)
    have hDO : (f .D).1 ≠ (f .O).1 := hne .D .O (by decide)
    have hDS : (f .D).1 ≠ (f .S).1 := hne .D .S (by decide)
    have hRM : (f .R).1 ≠ (f .M).1 := hne .R .M (by decide)
    have hRO : (f .R).1 ≠ (f .O).1 := hne .R .O (by decide)
    have hRS : (f .R).1 ≠ (f .S).1 := hne .R .S (by decide)
    have hYM : (f .Y).1 ≠ (f .M).1 := hne .Y .M (by decide)
    have hYO : (f .Y).1 ≠ (f .O).1 := hne .Y .O (by decide)
    have hYS : (f .Y).1 ≠ (f .S).1 := hne .Y .S (by decide)
    have hNE : (f .N).1 = (f .E).1 + 1 := by omega
    have hR8 : (f .R).1 = 8 := by omega
    have hER : (f .E).1 ≠ (f .R).1 := hne .E .R (by decide)
    have hNR : (f .N).1 ≠ (f .R).1 := hne .N .R (by decide)
    have hDR : (f .D).1 ≠ (f .R).1 := hne .D .R (by decide)
    have hYR : (f .Y).1 ≠ (f .R).1 := hne .Y .R (by decide)
    have hED : (f .E).1 ≠ (f .D).1 := hne .E .D (by decide)
    have hND : (f .N).1 ≠ (f .D).1 := hne .N .D (by decide)
    have hEY : (f .E).1 ≠ (f .Y).1 := hne .E .Y (by decide)
    have hNY : (f .N).1 ≠ (f .Y).1 := hne .N .Y (by decide)
    have hDY : (f .D).1 ≠ (f .Y).1 := hne .D .Y (by decide)
    have hY2 : (f .Y).1 = 2 := by omega
    have hE5 : (f .E).1 = 5 := by omega
    have hN6 : (f .N).1 = 6 := by omega
    have hD7 : (f .D).1 = 7 := by omega
    funext l
    cases l <;> apply Fin.ext
    · exact hS9
    · exact hE5
    · exact hN6
    · exact hD7
    · exact hM1
    · exact hO0
    · exact hR8
    · exact hY2
  · rintro rfl
    exact sendMore_canonical_valid

/-- Formalization-note witness (`main.tex:733` vs `740–758`): the four constraints listed in
`main.tex:743–757` omit the prose's leading-zero restriction (`S ≠ 0`, `M ≠ 0`), and consequently
admit additional solutions with `M = 0` such as `2817 + 0368 = 03185`. -/
theorem sendMore_leading_zero_solution_witness :
    let f : CryptLetter → Fin 10
      | .S => 2 | .E => 8 | .N => 1 | .D => 7
      | .M => 0 | .O => 3 | .R => 6 | .Y => 5
    IsSendMoreSolution f ∧ f .M = 0 ∧ ¬ IsStrictSendMoreSolution f := by
  intro f
  refine ⟨⟨?_, by unfold sendMoreEquation; decide⟩, rfl, fun h ↦ h.2.2 rfl⟩
  intro a b hab
  cases a <;> cases b <;> first | rfl | cases hab

end Papers.arxiv_2607_21207

end
