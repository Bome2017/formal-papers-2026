module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Baris Basaran, "A Calculus of
   Apartness over Separoids: Effective Convex Representation, Stratified Conservativity, and the
   Complexity of Entailment", arXiv:2606.12676, https://arxiv.org/abs/2606.12676. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12676.Defs
public import Papers.arxiv_2606_12676.Representation
public import Papers.arxiv_2606_12676.Calculus
public import CslibFrontier.Computability.Complexity.Classes.NP.Witness
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Foundations.Syntax.PrefixParser
public import CslibFrontier.Logics.Propositional.CNF
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Complexity of Apartness Satisfiability, Validity, and Positive Entailment

This module formalizes Section 6 (Lemma 6.1 and Theorem 6.2) of Alpay and Basaran
(`arXiv:2606.12676`) using the multi-tape Turing machine complexity framework of `CslibFrontier`:

## Main definitions

* `RawAtom`, `ExpFormula`, `ExpKind`, `ExpToken`, `encExpFormula`: explicit prefix-token encoding
  of apartness formulas with explicitly listed sets of site identifiers (`List ℕ × List ℕ`).
* `ApartnessSAT`, `ApartnessVALID`: satisfiability and validity over apartness separoids
  (equivalently, over Euclidean scenes of rational polytopes).
* `PositiveSequent`, `encPositiveSequent`, `PositiveEntailment`: explicit positive entailment
  problem `Γ ⊢_0 φ`.
* `sortedSubset`, `decidePositiveEntailmentSorted`, `positiveEntailmentSortedSteps`: linear-time
  two-pointer decision procedure for sorted explicit encodings.

## Main results

* `extension_lemma` (Lemma 6.1, `lem:extension`): local subsumption/vacuity consistency of a
  partial valuation on a finite set `T ⊆ 𝒟(E)` is necessary and sufficient for realizability by
  an apartness separoid and by a scene of rational polytopes, with a verified `O(|T|^2 · ℓ)`
  sorted consistency check (`checkExtensionSorted`, `checkExtensionSorted_iff`,
  `extensionSortedSteps_le`).
* `mem_apartnessSAT_iff_exists_scene`, `mem_apartnessVALID_iff_forall_scene`: equivalence between
  `ApartnessSAT`/`ApartnessVALID` and finite-alphabet Euclidean scenes of rational polytopes.
* `apartnessSAT_npComplete` (Theorem 6.2, `thm:np`): `ApartnessSAT` is `NP`-complete.
* `apartnessVALID_coNPComplete` (Theorem 6.2, `thm:np`): `ApartnessVALID` is `coNP`-complete.
* `positiveEntailment_mem_P`, `decidePositiveEntailmentSorted_iff`, and
  `positiveEntailmentSortedSteps_le` (Theorem 6.2, `thm:np`): positive entailment is in `P` and
  decided in strict linear time `O(|Γ| + |φ|)` for sorted encodings.
-/

public section

namespace Papers.arxiv_2606_12676

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity Cslib.Logic.PL ComputableInPolyTime

/-! ### Lemma 6.1: Extension lemma (`lem:extension`) -/

/-- **Lemma 6.1 (Extension, `lem:extension`)**: a partial Boolean valuation `v` on a finite set
`T ⊆ 𝒟(E)` extends to an apartness separoid (equivalently, to a scene of rational polytopes) iff
every `0`-valued atom in `T` is bilateral and not dominated, directly or after a swap, by any
`1`-valued atom in `T`. -/
theorem extension_lemma {E : Type*} [Finite E] [Nonempty E]
    (T : Finset (DisjointPair E)) (v : DisjointPair E → Bool) :
    ((∃ S : ApartnessSeparoid E, ∀ p ∈ T, S.apart p ↔ v p = true) ↔
      ∀ p ∈ T, v p = false →
        p.IsBilateral ∧ ∀ q ∈ T, v q = true → ¬ p.dominates q ∧ ¬ p.dominates q.swap) ∧
    ((∃ (d : ℕ) (C : Scene E d), C.IsRationalPolytope ∧ ∀ p ∈ T, C.Apart p ↔ v p = true) ↔
      ∀ p ∈ T, v p = false →
        p.IsBilateral ∧ ∀ q ∈ T, v q = true → ¬ p.dominates q ∧ ¬ p.dominates q.swap) := by
  have h1 : (∃ S : ApartnessSeparoid E, ∀ p ∈ T, S.apart p ↔ v p = true) ↔
      ∀ p ∈ T, v p = false →
        p.IsBilateral ∧ ∀ q ∈ T, v q = true → ¬ p.dominates q ∧ ¬ p.dominates q.swap := by
    constructor
    · rintro ⟨S, hS⟩ p hp hvp
      have hnp : ¬ S.apart p := fun ha ↦ by
        have := (hS p hp).mp ha
        rw [hvp] at this
        cases this
      refine ⟨DisjointPair.isBilateral_iff_not_isVacuous.mpr
        (fun hvac ↦ hnp (S.apart_of_isVacuous hvac)), fun q hq hvq ↦ ?_⟩
      have hSq : S.apart q := (hS q hq).mpr hvq
      exact ⟨fun hdom ↦ hnp (S.subsumption hSq hdom),
        fun hdom ↦ hnp (S.subsumption (S.symm q hSq) hdom)⟩
    · intro hcond
      let Γ : Set (DisjointPair E) := {q | q ∈ T ∧ v q = true}
      refine ⟨closureSeparoid Γ, fun p hp ↦ ?_⟩
      rw [mem_closureSeparoid_iff]
      cases hvp : v p
      · simp only [Bool.false_eq_true, iff_false]
        rintro (hvac | ⟨q, ⟨hqT, hvq⟩, hdom | hdom⟩)
        · exact DisjointPair.isBilateral_iff_not_isVacuous.mp (hcond p hp hvp).1 hvac
        · exact ((hcond p hp hvp).2 q hqT hvq).1 hdom
        · exact ((hcond p hp hvp).2 q hqT hvq).2 hdom
      · simp only [iff_true]
        exact Or.inr ⟨p, ⟨hp, hvp⟩, Or.inl (DisjointPair.dominates_refl p)⟩
  have h2 : (∃ (d : ℕ) (C : Scene E d), C.IsRationalPolytope ∧ ∀ p ∈ T, C.Apart p ↔ v p = true) ↔
      ∃ S : ApartnessSeparoid E, ∀ p ∈ T, S.apart p ↔ v p = true := by
    constructor
    · rintro ⟨d, C, _, hC⟩
      exact ⟨C.toApartnessSeparoid, fun p hp ↦ (C.toApartnessSeparoid_apart p).trans (hC p hp)⟩
    · rintro ⟨S, hS⟩
      have := Fintype.ofFinite E
      classical
      refine ⟨S.maximalSeparations.card, effectiveScene S, effectiveScene_isRationalPolytope S,
        fun p hp ↦ ((Scene.realizes_iff _ _).mp (effective_representation S).1 p).trans (hS p hp)⟩
  exact ⟨h1, h2.trans h1⟩

/-! ### Explicit set-list encoding of formulas (`ExpFormula`) -/

/-- Explicit representation of an apartness atom `(A, B)` as two lists of site identifiers. -/
abbrev RawAtom : Type := List ℕ × List ℕ

/-- Framed binary encoding of a `RawAtom`. -/
abbrev encRawAtom : RawAtom ↪ List Bool :=
  encPair (encList encNat) (encList encNat)

/-- Boolean subset test `A ⊆ B` on explicit lists of site identifiers. -/
@[expose] def rawSubset (A B : List ℕ) : Bool :=
  A.all fun x ↦ B.contains x

/-- Boolean disjointness test `A ∩ B = ∅` on explicit lists of site identifiers. -/
@[expose] def rawDisjoint (A B : List ℕ) : Bool :=
  A.all fun x ↦ !B.contains x

/-- Boolean vacuity test `A = ∅ ∨ B = ∅` on an explicit atom. -/
@[expose] def rawIsVacuous (a : RawAtom) : Bool :=
  a.1.isEmpty || a.2.isEmpty

/-- Boolean domination test `(A, B) ⊑ (A', B')` on explicit atoms. -/
@[expose] def rawDominates (a b : RawAtom) : Bool :=
  rawSubset a.1 b.1 && rawSubset a.2 b.2

/-- Boolean direct-or-swapped domination test `(A, B) ⊑ (A', B') ∨ (A, B) ⊑ (B', A')`. -/
@[expose] def rawDominatesOrSwap (a b : RawAtom) : Bool :=
  rawDominates a b || rawDominates a (b.2, b.1)

private lemma rawSubset_eq_true_iff (A B : List ℕ) :
    rawSubset A B = true ↔ A.toFinset ⊆ B.toFinset := by
  simp only [rawSubset, List.all_eq_true, List.contains_iff_mem, Finset.subset_iff,
    List.mem_toFinset]

private lemma rawDisjoint_eq_true_iff (A B : List ℕ) :
    rawDisjoint A B = true ↔ Disjoint A.toFinset B.toFinset := by
  simp only [rawDisjoint, List.all_eq_true, Bool.not_eq_true', Finset.disjoint_left,
    List.mem_toFinset]
  refine forall₂_congr fun x _ ↦ ?_
  rw [Bool.eq_false_iff, ne_eq, List.contains_iff_mem]

private lemma rawIsVacuous_eq_true_iff (a : RawAtom) :
    rawIsVacuous a = true ↔ a.1.toFinset = ∅ ∨ a.2.toFinset = ∅ := by
  simp only [rawIsVacuous, Bool.or_eq_true, List.isEmpty_iff, List.toFinset_eq_empty_iff]

/-- Convert a well-formed `RawAtom` (with disjoint lists) to a `DisjointPair ℕ`. -/
def RawAtom.toDisjointPair (a : RawAtom) (h : rawDisjoint a.1 a.2 = true) : DisjointPair ℕ :=
  ⟨a.1.toFinset, a.2.toFinset, (rawDisjoint_eq_true_iff a.1 a.2).mp h⟩

private lemma rawDominates_iff_dominates {a b : RawAtom} (ha : rawDisjoint a.1 a.2 = true)
    (hb : rawDisjoint b.1 b.2 = true) :
    rawDominates a b = true ↔ (a.toDisjointPair ha).dominates (b.toDisjointPair hb) := by
  simp only [rawDominates, Bool.and_eq_true, rawSubset_eq_true_iff, DisjointPair.dominates_iff,
    RawAtom.toDisjointPair]

private lemma rawDominatesOrSwap_iff_dominates {a b : RawAtom} (ha : rawDisjoint a.1 a.2 = true)
    (hb : rawDisjoint b.1 b.2 = true) :
    rawDominatesOrSwap a b = true ↔
      (a.toDisjointPair ha).dominates (b.toDisjointPair hb) ∨
      (a.toDisjointPair ha).dominates (b.toDisjointPair hb).swap := by
  simp only [rawDominatesOrSwap, Bool.or_eq_true, rawDominates, Bool.and_eq_true,
    rawSubset_eq_true_iff, DisjointPair.dominates_iff, DisjointPair.swap_left,
    DisjointPair.swap_right, RawAtom.toDisjointPair]

private lemma rawIsVacuous_iff_isVacuous {a : RawAtom} (ha : rawDisjoint a.1 a.2 = true) :
    rawIsVacuous a = true ↔ (a.toDisjointPair ha).IsVacuous := by
  rw [rawIsVacuous_eq_true_iff, DisjointPair.isVacuous_iff]
  rfl

/-- Formulas of `𝓛_E` in the explicit encoding (Section 6), where each atom lists its two
component sets explicitly as lists of site identifiers (`ℕ`). -/
inductive ExpFormula : Type where
  /-- Explicit apartness atom `⟨A ‡ B⟩`. -/
  | atom (A B : List ℕ)
  /-- Negation `¬ φ`. -/
  | neg (φ : ExpFormula)
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : ExpFormula)
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : ExpFormula)
  /-- Implication `φ → ψ`. -/
  | imp (φ ψ : ExpFormula)
  deriving DecidableEq

/-- Node kinds for prefix-order tokenization of `ExpFormula`. -/
inductive ExpKind : Type where
  | atom | neg | and | or | imp
  deriving DecidableEq, Inhabited

instance : Fintype ExpKind :=
  ⟨{.atom, .neg, .and, .or, .imp}, fun k ↦ by cases k <;> simp⟩

/-- Unary index of an `ExpKind`. -/
@[expose] def expKindIndex : ExpKind → ℕ
  | .atom => 0
  | .neg => 1
  | .and => 2
  | .or => 3
  | .imp => 4

theorem expKindIndex_injective : Function.Injective expKindIndex := by
  intro a b h; cases a <;> cases b <;> simp_all [expKindIndex]

/-- Encoding of `ExpKind` in unary. -/
@[expose] def encExpKind : ExpKind ↪ List Bool :=
  ⟨fun k ↦ encUnary (expKindIndex k), encUnary.injective.comp expKindIndex_injective⟩

/-- Prefix token of an explicit formula: kind tag together with atom payload (empty on
connectives). -/
abbrev ExpToken : Type := ExpKind × RawAtom

/-- Encoding of an `ExpToken` as a framed pair. -/
abbrev encExpToken : ExpToken ↪ List Bool :=
  encPair encExpKind encRawAtom

namespace ExpFormula

/-- Prefix (Polish) token stream of an `ExpFormula`. -/
@[expose] def tokens : ExpFormula → List ExpToken
  | .atom A B => [(.atom, (A, B))]
  | .neg φ => (.neg, ([], [])) :: φ.tokens
  | .and φ ψ => (.and, ([], [])) :: (φ.tokens ++ ψ.tokens)
  | .or φ ψ => (.or, ([], [])) :: (φ.tokens ++ ψ.tokens)
  | .imp φ ψ => (.imp, ([], [])) :: (φ.tokens ++ ψ.tokens)

/-- Prefix parser step for `ExpFormula` tokens. -/
def readToken : ExpToken → Option (Cslib.PrefixParser.Step ExpFormula)
  | (.atom, (A, B)) => some (.atom (.atom A B))
  | (.neg, ([], [])) => some (.unary .neg)
  | (.and, ([], [])) => some (.binary .and)
  | (.or, ([], [])) => some (.binary .or)
  | (.imp, ([], [])) => some (.binary .imp)
  | _ => none

private lemma parseFuel_tokens (φ : ExpFormula) (rest : List ExpToken) (fuel : ℕ)
    (hf : φ.tokens.length ≤ fuel) :
    Cslib.PrefixParser.parseFuel readToken fuel (φ.tokens ++ rest) = some (φ, rest) := by
  induction φ generalizing fuel rest with
  | atom A B =>
    cases fuel <;> simp_all [tokens, Cslib.PrefixParser.parseFuel, readToken]
  | neg φ ih =>
    cases fuel with
    | zero => simp [tokens] at hf
    | succ fuel =>
      simp only [tokens, List.length_cons] at hf
      simp only [tokens, List.cons_append, Cslib.PrefixParser.parseFuel, readToken]
      rw [ih rest fuel (Nat.le_of_succ_le_succ hf)]
      rfl
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ | imp φ ψ ih₁ ih₂ =>
    cases fuel with
    | zero => simp [tokens] at hf
    | succ fuel =>
      simp only [tokens, List.length_cons, List.length_append] at hf
      simp only [tokens, List.cons_append, List.append_assoc,
        Cslib.PrefixParser.parseFuel, readToken]
      rw [ih₁ (ψ.tokens ++ rest) fuel
        ((Nat.le_add_right _ _).trans (Nat.le_of_succ_le_succ hf))]
      dsimp only [Bind.bind, Option.bind]
      rw [ih₂ rest fuel ((Nat.le_add_left _ _).trans (Nat.le_of_succ_le_succ hf))]
      rfl

theorem tokens_injective : Function.Injective tokens := fun φ ψ h ↦
  (Cslib.PrefixParser.append_injective parseFuel_tokens (rest := []) (rest' := [])
    (by simpa using h)).1

/-- An explicit formula is well-formed when every atom `(A, B)` has disjoint component sets. -/
@[expose] def WellFormed : ExpFormula → Prop
  | .atom A B => rawDisjoint A B = true
  | .neg φ => φ.WellFormed
  | .and φ ψ => φ.WellFormed ∧ ψ.WellFormed
  | .or φ ψ => φ.WellFormed ∧ ψ.WellFormed
  | .imp φ ψ => φ.WellFormed ∧ ψ.WellFormed

theorem wellFormed_iff_tokens (φ : ExpFormula) :
    φ.WellFormed ↔ ∀ t ∈ φ.tokens, rawDisjoint t.2.1 t.2.2 = true := by
  induction φ with
  | atom A B => simp [WellFormed, tokens]
  | neg φ ih => simp [WellFormed, tokens, ih, rawDisjoint]
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ | imp φ ψ ih₁ ih₂ =>
    simp only [WellFormed, tokens, List.mem_cons, List.mem_append, ih₁, ih₂]
    constructor
    · rintro ⟨h₁, h₂⟩ t (rfl | ht | ht)
      · rfl
      · exact h₁ t ht
      · exact h₂ t ht
    · intro h
      exact ⟨fun t ht ↦ h t (Or.inr (Or.inl ht)), fun t ht ↦ h t (Or.inr (Or.inr ht))⟩

instance : DecidablePred WellFormed := fun φ ↦
  decidable_of_iff (φ.tokens.all fun t ↦ rawDisjoint t.2.1 t.2.2) (by
    rw [List.all_eq_true, wellFormed_iff_tokens])

/-- Translate a well-formed `ExpFormula` into a `Formula ℕ`. -/
def toFormula : (φ : ExpFormula) → φ.WellFormed → Formula ℕ
  | .atom A B, h => Formula.atom (RawAtom.toDisjointPair (A, B) h)
  | .neg φ, h => Formula.neg (φ.toFormula h)
  | .and φ ψ, h => Formula.and (φ.toFormula h.1) (ψ.toFormula h.2)
  | .or φ ψ, h => Formula.or (φ.toFormula h.1) (ψ.toFormula h.2)
  | .imp φ ψ, h => Formula.imp (φ.toFormula h.1) (ψ.toFormula h.2)

/-- List of site identifiers appearing in an `ExpFormula`. -/
def sites : ExpFormula → List ℕ
  | .atom A B => A ++ B
  | .neg φ => φ.sites
  | .and φ ψ => φ.sites ++ ψ.sites
  | .or φ ψ => φ.sites ++ ψ.sites
  | .imp φ ψ => φ.sites ++ ψ.sites

/-- Boolean evaluation of an `ExpFormula` under an assignment `v : RawAtom → Bool`. -/
@[expose] def eval (v : RawAtom → Bool) : ExpFormula → Bool
  | .atom A B => v (A, B)
  | .neg φ => !φ.eval v
  | .and φ ψ => φ.eval v && ψ.eval v
  | .or φ ψ => φ.eval v || ψ.eval v
  | .imp φ ψ => !φ.eval v || ψ.eval v

/-- One step of the right-to-left stack evaluator on prefix tokens of `ExpFormula`. -/
@[expose] def evalStepAt (σ : RawAtom → Bool) : ExpKind → RawAtom → List Bool → List Bool
  | .atom, a, stack => σ a :: stack
  | .neg, _, stack => (!stack.headD false) :: stack.tail
  | .and, _, stack => (stack.headD false && stack.tail.headD false) :: stack.tail.tail
  | .or, _, stack => (stack.headD false || stack.tail.headD false) :: stack.tail.tail
  | .imp, _, stack => (!stack.headD false || stack.tail.headD false) :: stack.tail.tail

/-- Wrapper for right-to-left token stack evaluation. -/
@[expose] def evalStep (σ : RawAtom → Bool) (stack : List Bool) (t : ExpToken) : List Bool :=
  evalStepAt σ t.1 t.2 stack

theorem foldl_evalStep (φ : ExpFormula) (σ : RawAtom → Bool) (stack : List Bool) :
    φ.tokens.reverse.foldl (evalStep σ) stack = φ.eval σ :: stack := by
  induction φ generalizing stack with
  | atom A B => rfl
  | neg φ ih =>
    simp only [tokens, List.reverse_cons, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
    rfl
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ | imp φ ψ ih₁ ih₂ =>
    simp only [tokens, List.reverse_cons, List.reverse_append, List.foldl_append, ih₂, ih₁,
      List.foldl_cons, List.foldl_nil]
    rfl

private lemma eval_congr {φ : ExpFormula} {σ₁ σ₂ : RawAtom → Bool}
    (h : ∀ a, (.atom, a) ∈ φ.tokens → σ₁ a = σ₂ a) : φ.eval σ₁ = φ.eval σ₂ := by
  induction φ with
  | atom A B => exact h (A, B) (List.mem_singleton_self _)
  | neg φ ih =>
    simp only [eval]
    rw [ih fun a ha ↦ h a (List.mem_cons_of_mem _ ha)]
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ | imp φ ψ ih₁ ih₂ =>
    simp only [eval]
    rw [ih₁ fun a ha ↦ h a (List.mem_cons_of_mem _ (List.mem_append_left _ ha)),
      ih₂ fun a ha ↦ h a (List.mem_cons_of_mem _ (List.mem_append_right _ ha))]

private lemma toFormula_eval_iff_eval {φ : ExpFormula} (h : φ.WellFormed)
    (S : ApartnessSeparoid ℕ) (σ : RawAtom → Bool)
    (hσ : ∀ a (ha : rawDisjoint a.1 a.2 = true), (.atom, a) ∈ φ.tokens →
      (S.apart (a.toDisjointPair ha) ↔ σ a = true)) :
    S.Models (φ.toFormula h) ↔ φ.eval σ = true := by
  rw [ApartnessSeparoid.models_iff]
  induction φ with
  | atom A B => exact hσ (A, B) h (List.mem_singleton_self _)
  | neg φ ih =>
    have h1 := ih h fun a ha ht ↦ hσ a ha (List.mem_cons_of_mem _ ht)
    simp only [toFormula, Formula.eval_neg, eval, Bool.not_eq_true', Bool.eq_false_iff, h1]
  | and φ ψ ih₁ ih₂ =>
    have h1 := ih₁ h.1 fun a ha ht ↦ hσ a ha (List.mem_cons_of_mem _ (List.mem_append_left _ ht))
    have h2 := ih₂ h.2 fun a ha ht ↦ hσ a ha (List.mem_cons_of_mem _ (List.mem_append_right _ ht))
    simp only [toFormula, Formula.eval_and, eval, Bool.and_eq_true, h1, h2]
  | or φ ψ ih₁ ih₂ =>
    have h1 := ih₁ h.1 fun a ha ht ↦ hσ a ha (List.mem_cons_of_mem _ (List.mem_append_left _ ht))
    have h2 := ih₂ h.2 fun a ha ht ↦ hσ a ha (List.mem_cons_of_mem _ (List.mem_append_right _ ht))
    simp only [toFormula, Formula.eval_or, eval, Bool.or_eq_true, h1, h2]
  | imp φ ψ ih₁ ih₂ =>
    have h1 := ih₁ h.1 fun a ha ht ↦ hσ a ha (List.mem_cons_of_mem _ (List.mem_append_left _ ht))
    have h2 := ih₂ h.2 fun a ha ht ↦ hσ a ha (List.mem_cons_of_mem _ (List.mem_append_right _ ht))
    simp only [toFormula, Formula.eval_imp, eval, Bool.or_eq_true, Bool.not_eq_true', h1, h2]
    cases φ.eval σ <;> cases ψ.eval σ <;> simp

/-- Lift a well-formed `ExpFormula` into `Formula E` for any finite site alphabet `E` containing
all sites occurring in `φ`. -/
def toFinFormula {S : Finset ℕ} :
    (φ : ExpFormula) → φ.WellFormed → (∀ x ∈ φ.sites, x ∈ S) → Formula {x : ℕ // x ∈ S}
  | .atom A B, h, _ =>
    let A' : Finset {x : ℕ // x ∈ S} := S.attach.filter fun x ↦ x.1 ∈ A.toFinset
    let B' : Finset {x : ℕ // x ∈ S} := S.attach.filter fun x ↦ x.1 ∈ B.toFinset
    have hdisj : Disjoint A' B' := by
      rw [Finset.disjoint_filter]
      intro x _ hxA hxB
      exact Finset.disjoint_left.mp ((rawDisjoint_eq_true_iff A B).mp h) hxA hxB
    Formula.atom ⟨A', B', hdisj⟩
  | .neg φ, h, hS => Formula.neg (φ.toFinFormula h hS)
  | .and φ ψ, h, hS =>
    Formula.and (φ.toFinFormula h.1 fun x hx ↦ hS x (List.mem_append_left _ hx))
      (ψ.toFinFormula h.2 fun x hx ↦ hS x (List.mem_append_right _ hx))
  | .or φ ψ, h, hS =>
    Formula.or (φ.toFinFormula h.1 fun x hx ↦ hS x (List.mem_append_left _ hx))
      (ψ.toFinFormula h.2 fun x hx ↦ hS x (List.mem_append_right _ hx))
  | .imp φ ψ, h, hS =>
    Formula.imp (φ.toFinFormula h.1 fun x hx ↦ hS x (List.mem_append_left _ hx))
      (ψ.toFinFormula h.2 fun x hx ↦ hS x (List.mem_append_right _ hx))

private lemma map_toFinFormula {S : Finset ℕ} (φ : ExpFormula) (h : φ.WellFormed)
    (hS : ∀ x ∈ φ.sites, x ∈ S) :
    (φ.toFinFormula h hS).map (Function.Embedding.subtype (· ∈ S)) = φ.toFormula h := by
  induction φ with
  | atom A B =>
    simp only [toFinFormula, toFormula, Formula.map_atom]
    congr 1; apply DisjointPair.ext <;> ext x <;>
      simp only [DisjointPair.map_left, DisjointPair.map_right, Finset.mem_map, Finset.mem_filter,
        Finset.mem_attach, true_and, Function.Embedding.coe_subtype, RawAtom.toDisjointPair]
    · exact ⟨fun ⟨⟨_, _⟩, ha, rfl⟩ ↦ ha, fun hx ↦ ⟨⟨x, hS x (List.mem_append_left _
        (List.mem_toFinset.mp hx))⟩, hx, rfl⟩⟩
    · exact ⟨fun ⟨⟨_, _⟩, hb, rfl⟩ ↦ hb, fun hx ↦ ⟨⟨x, hS x (List.mem_append_right _
        (List.mem_toFinset.mp hx))⟩, hx, rfl⟩⟩
  | neg φ ih => simp [toFinFormula, toFormula, ih h hS]
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ | imp φ ψ ih₁ ih₂ =>
    simp [toFinFormula, toFormula, ih₁ h.1 _, ih₂ h.2 _]

end ExpFormula

/-- Explicit prefix-token encoding `encExpFormula : ExpFormula ↪ List Bool`. -/
@[expose] def encExpFormula : ExpFormula ↪ List Bool :=
  ⟨fun φ ↦ encList encExpToken φ.tokens,
    fun _ _ h ↦ ExpFormula.tokens_injective ((encList encExpToken).injective h)⟩

theorem encExpFormula_apply (φ : ExpFormula) :
    encExpFormula φ = encList encExpToken φ.tokens := rfl

/-! ### Satisfiability (`ApartnessSAT`) and Validity (`ApartnessVALID`) -/

/-- **Apartness Satisfiability**: well-formed explicit formulas satisfied by some apartness
separoid (equivalently, by some Euclidean scene of rational polytopes). -/
def ApartnessSAT : Set ExpFormula :=
  {φ | ∃ h : φ.WellFormed, ∃ S : ApartnessSeparoid ℕ, S.Models (φ.toFormula h)}

/-- **Apartness Validity**: well-formed explicit formulas satisfied by every apartness separoid
(equivalently, by every Euclidean scene). -/
def ApartnessVALID : Set ExpFormula :=
  {φ | ∃ h : φ.WellFormed, ∀ S : ApartnessSeparoid ℕ, S.Models (φ.toFormula h)}

/-- Equivalence of `ApartnessSAT` with satisfiability over finite-alphabet scenes of rational
polytopes (Remark 5.9 + Corollary 4.6). -/
theorem mem_apartnessSAT_iff_exists_scene (φ : ExpFormula) :
    φ ∈ ApartnessSAT ↔
      ∃ (h : φ.WellFormed) (E : Type) (_ : Fintype E) (_ : Nonempty E) (f : E ↪ ℕ)
        (φE : Formula E), φE.map f = φ.toFormula h ∧
          ∃ (d : ℕ) (C : Scene E d), C.IsRationalPolytope ∧ C.Models φE := by
  constructor
  · rintro ⟨h, S, hS⟩
    let Eset : Finset ℕ := insert 0 φ.sites.toFinset
    let E := {x : ℕ // x ∈ Eset}
    have hEne : Nonempty E := ⟨⟨0, Finset.mem_insert_self 0 _⟩⟩
    have hsub : ∀ x ∈ φ.sites, x ∈ Eset := fun x hx ↦
      Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx)
    let φE := φ.toFinFormula h hsub
    have hmap := φ.map_toFinFormula h hsub
    obtain ⟨SE, hSE⟩ := (satisfiable_map_iff (Function.Embedding.subtype (· ∈ Eset)) φE).mp
      ⟨S, hmap ▸ hS⟩
    refine ⟨h, E, inferInstance, hEne,
      Function.Embedding.subtype (· ∈ Eset), φE, hmap, SE.maximalSeparations.card,
      effectiveScene SE, effectiveScene_isRationalPolytope SE, ?_⟩
    rw [Scene.models_iff]; rw [ApartnessSeparoid.models_iff] at hSE
    have heq : (effectiveScene SE).Apart = SE.apart :=
      funext fun p ↦ propext ((Scene.realizes_iff _ _).mp (effective_representation SE).1 p)
    rwa [heq]
  · rintro ⟨h, E, _, _, f, φE, hmap, d, C, _, hC⟩
    have hSE : C.toApartnessSeparoid.Models φE := by
      rw [ApartnessSeparoid.models_iff]; rw [Scene.models_iff] at hC
      have heq : C.toApartnessSeparoid.apart = C.Apart :=
        funext fun p ↦ propext (C.toApartnessSeparoid_apart p)
      rwa [heq]
    obtain ⟨S, hS⟩ := (satisfiable_map_iff f φE).mpr ⟨C.toApartnessSeparoid, hSE⟩
    exact ⟨h, S, hmap ▸ hS⟩

/-- Equivalence of `ApartnessVALID` with validity over all finite-alphabet Euclidean scenes
(Remark 5.9 + Corollary 4.6). -/
theorem mem_apartnessVALID_iff_forall_scene (φ : ExpFormula) :
    φ ∈ ApartnessVALID ↔
      ∃ h : φ.WellFormed,
        ∀ (E : Type) [Fintype E] [Nonempty E] (f : E ↪ ℕ) (φE : Formula E),
          φE.map f = φ.toFormula h → ∀ (d : ℕ) (C : Scene E d), C.Models φE := by
  constructor
  · rintro ⟨h, hval⟩; refine ⟨h, fun E _ _ f φE hmap d C ↦ ?_⟩
    have hSE := ((valid_map_iff f φE).mp fun S ↦ hmap ▸ hval S) C.toApartnessSeparoid
    rw [Scene.models_iff]; rw [ApartnessSeparoid.models_iff] at hSE
    have heq : C.toApartnessSeparoid.apart = C.Apart :=
      funext fun p ↦ propext (C.toApartnessSeparoid_apart p)
    rwa [← heq]
  · rintro ⟨h, hgeo⟩; refine ⟨h, fun S ↦ ?_⟩
    let Eset : Finset ℕ := insert 0 φ.sites.toFinset
    let E := {x : ℕ // x ∈ Eset}
    have hEne : Nonempty E := ⟨⟨0, Finset.mem_insert_self 0 _⟩⟩
    have hsub : ∀ x ∈ φ.sites, x ∈ Eset := fun x hx ↦
      Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx)
    let φE := φ.toFinFormula h hsub
    have hmap := φ.map_toFinFormula h hsub
    have hsepE : EntailsSep (∅ : Set (Formula E)) φE := (entailsGeo_iff_entailsSep ∅ φE).mp
      (entailsGeo_iff.mpr fun d C _ ↦ hgeo E (Function.Embedding.subtype (· ∈ Eset)) φE hmap d C)
    rw [← hmap]
    exact (valid_map_iff (Function.Embedding.subtype (· ∈ Eset)) φE).mpr
      (fun SE ↦ entailsSep_iff.mp hsepE SE (by simp)) S

/-! ### Polynomial-time verification and NP / coNP membership -/

/-- Check Lemma 6.1 consistency of a candidate set `pos` of true atoms for an explicit formula:
every `b ∈ pos` occurs as an atom token of `φ`, and every atom token of `φ` outside `pos` is
non-vacuous and not dominated (directly or swapped) by any `b ∈ pos`. -/
@[expose] def checkAtomConsistency (φ : ExpFormula) (pos : List RawAtom) : Bool :=
  (pos.all fun b ↦ φ.tokens.any fun t ↦ decide (t.1 = .atom) && decide (t.2 = b)) &&
  (φ.tokens.all fun t ↦
    !decide (t.1 = .atom) || pos.contains t.2 ||
      (!rawIsVacuous t.2 && pos.all fun b ↦ !rawDominatesOrSwap t.2 b))

private lemma checkAtomConsistency_eq_true_iff (φ : ExpFormula) (pos : List RawAtom) :
    checkAtomConsistency φ pos = true ↔
      (∀ b ∈ pos, (.atom, b) ∈ φ.tokens) ∧
      (∀ a, (.atom, a) ∈ φ.tokens → a ∉ pos →
        rawIsVacuous a = false ∧ ∀ b ∈ pos, rawDominatesOrSwap a b = false) := by
  simp only [checkAtomConsistency, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    List.contains_iff_mem]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun b hb ↦ ?_, fun a ha hna ↦ ?_⟩
    · obtain ⟨⟨k, a⟩, ht, hk, rfl⟩ := h1 b hb; subst hk; exact ht
    · rcases h2 (.atom, a) ha with (hneq | hmem) | hok
      · exact absurd rfl hneq
      · exact absurd hmem hna
      · exact hok
  · rintro ⟨h1, h2⟩
    refine ⟨fun b hb ↦ ⟨(.atom, b), h1 b hb, rfl, rfl⟩, fun t ht ↦ ?_⟩
    by_cases hk : t.1 = .atom
    · by_cases hm : t.2 ∈ pos
      · exact Or.inl (Or.inr hm)
      · right; cases t; dsimp only at hk; subst hk; exact h2 _ ht hm
    · exact Or.inl (Or.inl hk)

private lemma apartnessSAT_eq_subsetWitness :
    ApartnessSAT =
      {φ : ExpFormula | ∃ S : Finset RawAtom, (∀ a ∈ S, a ∈ φ.tokens.map Prod.snd) ∧
        (φ.WellFormed ∧ (∀ b ∈ S, (.atom, b) ∈ φ.tokens) ∧
          (∀ a, (.atom, a) ∈ φ.tokens → a ∉ S →
            rawIsVacuous a = false ∧ ∀ b ∈ S, rawDominatesOrSwap a b = false) ∧
          φ.eval (fun a ↦ decide (a ∈ S)) = true)} := by
  ext φ; simp only [ApartnessSAT, Set.mem_ofPred_eq]; constructor
  · rintro ⟨hwf, Sep, hSep⟩; classical
    let σ : RawAtom → Bool := fun a ↦
      if h : rawDisjoint a.1 a.2 = true then decide (Sep.apart (a.toDisjointPair h)) else false
    let S : Finset RawAtom :=
      ((φ.tokens.filter fun t ↦ decide (t.1 = .atom) && σ t.2).map Prod.snd).toFinset
    have hmemS : ∀ a, a ∈ S ↔ (.atom, a) ∈ φ.tokens ∧ σ a = true := fun a ↦ by
      simp only [S, List.mem_toFinset, List.mem_map, List.mem_filter, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨by rintro ⟨⟨k, b⟩, ⟨ht, hk, hσ⟩, rfl⟩; dsimp only at hk hσ; subst hk; exact ⟨ht, hσ⟩,
        fun ⟨ht, hσ⟩ ↦ ⟨(.atom, a), ⟨ht, rfl, hσ⟩, rfl⟩⟩
    refine ⟨S, fun a ha ↦ List.mem_map.mpr ⟨(.atom, a), (hmemS a).mp ha |>.1, rfl⟩,
      hwf, fun b hb ↦ (hmemS b).mp hb |>.1, fun a ha hna ↦ ?_, ?_⟩
    · have hadisj : rawDisjoint a.1 a.2 = true := (φ.wellFormed_iff_tokens.mp hwf) (.atom, a) ha
      have hnotSep : ¬ Sep.apart (a.toDisjointPair hadisj) := fun hap ↦ hna ((hmemS a).mpr
        ⟨ha, by dsimp only [σ]; split_ifs; exact decide_eq_true hap⟩)
      refine ⟨Bool.eq_false_iff.mpr fun hvac ↦
        hnotSep (Sep.apart_of_isVacuous ((rawIsVacuous_iff_isVacuous hadisj).mp hvac)),
        fun b hb ↦ Bool.eq_false_iff.mpr fun hdom ↦ ?_⟩
      have hbt := (hmemS b).mp hb
      have hbdisj : rawDisjoint b.1 b.2 = true := (φ.wellFormed_iff_tokens.mp hwf) (.atom, b) hbt.1
      have hSepb : Sep.apart (b.toDisjointPair hbdisj) := by
        have hσb := hbt.2; dsimp only [σ] at hσb; split_ifs at hσb; exact of_decide_eq_true hσb
      rcases (rawDominatesOrSwap_iff_dominates hadisj hbdisj).mp hdom with hd | hd
      · exact hnotSep (Sep.subsumption hSepb hd)
      · exact hnotSep (Sep.subsumption (Sep.symm _ hSepb) hd)
    · refine (ExpFormula.toFormula_eval_iff_eval hwf Sep (fun a ↦ decide (a ∈ S)) ?_).mp hSep
      intro a ha htok; simp only [decide_eq_true_eq, hmemS a, htok, true_and, σ]; split_ifs; simp
  · rintro ⟨S, _, hwf, hStok, hcons, heval⟩
    let Γ : Set (DisjointPair ℕ) :=
      {q | ∃ b ∈ S, ∃ hb : rawDisjoint b.1 b.2 = true, q = b.toDisjointPair hb}
    refine ⟨hwf, closureSeparoid Γ, (ExpFormula.toFormula_eval_iff_eval hwf (closureSeparoid Γ)
      (fun a ↦ decide (a ∈ S)) ?_).mpr heval⟩
    intro a ha htok; simp only [mem_closureSeparoid_iff, decide_eq_true_eq]; constructor
    · rintro (hvac | ⟨q, ⟨b, hbS, hbdisj, rfl⟩, hdom | hdom⟩) <;> by_contra hna
      · have h1 := (rawIsVacuous_iff_isVacuous ha).mpr hvac
        rw [(hcons a htok hna).1] at h1; cases h1
      · have h1 := (rawDominatesOrSwap_iff_dominates ha hbdisj).mpr (Or.inl hdom)
        rw [(hcons a htok hna).2 b hbS] at h1; cases h1
      · have h1 := (rawDominatesOrSwap_iff_dominates ha hbdisj).mpr (Or.inr hdom)
        rw [(hcons a htok hna).2 b hbS] at h1; cases h1
    · intro haS
      exact Or.inr ⟨a.toDisjointPair ha, ⟨a, haS, ha, rfl⟩, Or.inl (DisjointPair.dominates_refl _)⟩

private lemma compl_apartnessVALID_eq_subsetWitness :
    ApartnessVALIDᶜ =
      {φ : ExpFormula | ∃ S : Finset RawAtom, (∀ a ∈ S, a ∈ φ.tokens.map Prod.snd) ∧
        (¬ φ.WellFormed ∨
          ((∀ b ∈ S, (.atom, b) ∈ φ.tokens) ∧
           (∀ a, (.atom, a) ∈ φ.tokens → a ∉ S →
             rawIsVacuous a = false ∧ ∀ b ∈ S, rawDominatesOrSwap a b = false) ∧
           φ.eval (fun a ↦ decide (a ∈ S)) = false))} := by
  ext φ; simp only [Set.mem_compl_iff, ApartnessVALID, Set.mem_ofPred_eq]; constructor
  · intro hnot; by_cases hwf : φ.WellFormed
    · have hnotall : ¬ ∀ S : ApartnessSeparoid ℕ, S.Models (φ.toFormula hwf) :=
        fun hall ↦ hnot ⟨hwf, hall⟩
      push Not at hnotall; obtain ⟨Sep, hSep⟩ := hnotall
      have hnegSat : φ.neg ∈ ApartnessSAT := ⟨hwf, Sep,
        (ApartnessSeparoid.models_iff Sep _).mpr fun hm ↦
          hSep ((ApartnessSeparoid.models_iff Sep _).mpr hm)⟩
      rw [apartnessSAT_eq_subsetWitness] at hnegSat
      obtain ⟨S, _, _, hStok, hcons, heval⟩ := hnegSat
      have hStok' : ∀ b ∈ S, (.atom, b) ∈ φ.tokens := fun b hb ↦ by
        simpa [ExpFormula.tokens] using hStok b hb
      refine ⟨S, fun a ha ↦ List.mem_map.mpr ⟨(.atom, a), hStok' a ha, rfl⟩, Or.inr ⟨hStok',
        fun a ha hna ↦ hcons a (List.mem_cons_of_mem _ ha) hna, ?_⟩⟩
      simpa [ExpFormula.eval] using heval
    · exact ⟨∅, by simp, Or.inl hwf⟩
  · rintro ⟨S, _, hnotwf | ⟨hStok, hcons, heval⟩⟩
    · rintro ⟨hwf, _⟩; exact hnotwf hwf
    · rintro ⟨hwf, hall⟩
      have hnegSat : φ.neg ∈ ApartnessSAT := by
        rw [apartnessSAT_eq_subsetWitness]
        refine ⟨S, fun a ha ↦ List.mem_map.mpr ⟨(.atom, a), List.mem_cons_of_mem _ (hStok a ha),
          rfl⟩, hwf, fun b hb ↦ List.mem_cons_of_mem _ (hStok b hb), fun a ha hna ↦ ?_, ?_⟩
        · simp only [ExpFormula.tokens, List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and,
            false_or] at ha
          exact hcons a ha hna
        · simp only [ExpFormula.eval, heval, Bool.not_false]
      obtain ⟨_, Sep, hSep⟩ := hnegSat
      exact ((ApartnessSeparoid.models_iff Sep _).mp hSep)
        ((ApartnessSeparoid.models_iff Sep _).mp (hall Sep))

/-! ### Polynomial-time combinators for `ExpFormula` -/

@[fun_prop]
private lemma pt_tokens :
    ComputableInPolyTime ExpFormula.tokens encExpFormula (encList encExpToken) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

private lemma pt_of_tokens {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ExpFormula} {l : γ → List ExpToken}
    (hl : ComputableInPolyTime l encIn (encList encExpToken)) (h : ∀ x, (f x).tokens = l x) :
    ComputableInPolyTime f encIn encExpFormula :=
  hl.of_enc_eq fun x ↦ by rw [encExpFormula_apply, h]

@[fun_prop]
private lemma pt_rawSubset {γ : Type} {encIn : γ ↪ List Bool} {A B : γ → List ℕ}
    (hA : ComputableInPolyTime A encIn (encList encNat))
    (hB : ComputableInPolyTime B encIn (encList encNat)) :
    ComputableInPolyTime (fun x ↦ rawSubset (A x) (B x)) encIn encBool := by
  unfold rawSubset; fun_prop

@[fun_prop]
private lemma pt_rawDisjoint {γ : Type} {encIn : γ ↪ List Bool} {A B : γ → List ℕ}
    (hA : ComputableInPolyTime A encIn (encList encNat))
    (hB : ComputableInPolyTime B encIn (encList encNat)) :
    ComputableInPolyTime (fun x ↦ rawDisjoint (A x) (B x)) encIn encBool := by
  unfold rawDisjoint; fun_prop

@[fun_prop]
private lemma pt_rawIsVacuous {γ : Type} {encIn : γ ↪ List Bool}
    {a : γ → RawAtom} (ha : ComputableInPolyTime a encIn encRawAtom) :
    ComputableInPolyTime (fun x ↦ rawIsVacuous (a x)) encIn encBool := by
  unfold rawIsVacuous; fun_prop

@[fun_prop]
private lemma pt_rawDominates {γ : Type} {encIn : γ ↪ List Bool} {a b : γ → RawAtom}
    (ha : ComputableInPolyTime a encIn encRawAtom)
    (hb : ComputableInPolyTime b encIn encRawAtom) :
    ComputableInPolyTime (fun x ↦ rawDominates (a x) (b x)) encIn encBool := by
  unfold rawDominates; fun_prop

@[fun_prop]
private lemma pt_rawDominatesOrSwap {γ : Type} {encIn : γ ↪ List Bool} {a b : γ → RawAtom}
    (ha : ComputableInPolyTime a encIn encRawAtom)
    (hb : ComputableInPolyTime b encIn encRawAtom) :
    ComputableInPolyTime (fun x ↦ rawDominatesOrSwap (a x) (b x)) encIn encBool := by
  unfold rawDominatesOrSwap; fun_prop

@[fun_prop]
private lemma pt_decide_wellFormed :
    ComputableInPolyTime (fun φ : ExpFormula ↦ decide φ.WellFormed) encExpFormula encBool := by
  have h : ∀ φ : ExpFormula, decide φ.WellFormed =
      φ.tokens.all fun t ↦ rawDisjoint t.2.1 t.2.2 := fun φ ↦ by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, ExpFormula.wellFormed_iff_tokens, List.all_eq_true]
  simp only [h]; fun_prop

@[fun_prop]
private lemma pt_checkAtomConsistency :
    ComputableInPolyTime (fun p : ExpFormula × List RawAtom ↦ checkAtomConsistency p.1 p.2)
      (encPair encExpFormula (encList encRawAtom)) encBool := by
  unfold checkAtomConsistency; fun_prop

private lemma pt_evalStep :
    ComputableInPolyTime (fun p : (List RawAtom × List Bool) × ExpToken ↦
      ExpFormula.evalStep (fun a ↦ p.1.1.contains a) p.1.2 p.2)
      (encPair (encPair (encList encRawAtom) (encList encBool)) encExpToken) (encList encBool) := by
  have heq : ∀ p : (List RawAtom × List Bool) × ExpToken,
      ExpFormula.evalStep (fun a ↦ p.1.1.contains a) p.1.2 p.2 =
      if p.2.1 = .atom then p.1.1.contains p.2.2 :: p.1.2
      else if p.2.1 = .neg then (!p.1.2.headD false) :: p.1.2.tail
      else if p.2.1 = .and then
        (p.1.2.headD false && p.1.2.tail.headD false) :: p.1.2.tail.tail
      else if p.2.1 = .or then
        (p.1.2.headD false || p.1.2.tail.headD false) :: p.1.2.tail.tail
      else (!p.1.2.headD false || p.1.2.tail.headD false) :: p.1.2.tail.tail := by
    rintro ⟨⟨_, _⟩, ⟨k, _⟩⟩; cases k <;> rfl
  simp only [heq]
  fun_prop

private lemma length_evalStep_le (σ : RawAtom → Bool) (stack : List Bool) (t : ExpToken) :
    (encList encBool (ExpFormula.evalStep σ stack t)).length ≤
      (encList encBool stack).length + 4 := by
  obtain ⟨k, a⟩ := t
  simp only [ExpFormula.evalStep]
  cases k <;> simp only [ExpFormula.evalStepAt] <;>
    rcases stack with _ | ⟨x, _ | ⟨y, stack⟩⟩ <;>
    simp only [encList_cons, List.length_append, length_frame, encList_nil, List.length_nil,
      List.headD_nil, List.headD_cons, List.tail_nil, List.tail_cons, encBool_apply,
      List.length_singleton] <;> omega

@[fun_prop]
private lemma pt_evalTokens :
    ComputableInPolyTime (fun p : ExpFormula × List RawAtom ↦
      (p.1.tokens.reverse.foldl (ExpFormula.evalStep fun a ↦ p.2.contains a) []).headD false)
      (encPair encExpFormula (encList encRawAtom)) encBool := by
  have hfold : ComputableInPolyTime (fun p : ExpFormula × List RawAtom ↦
      p.1.tokens.reverse.foldl (ExpFormula.evalStep fun a ↦ p.2.contains a) [])
      (encPair encExpFormula (encList encRawAtom)) (encList encBool) :=
    foldlWith_of_bounded_growth (encA := encExpToken) (encL := encList encExpToken)
      (step := fun (l : List RawAtom) ↦ ExpFormula.evalStep fun a ↦ l.contains a)
      (par := Prod.snd) (by fun_prop) (by fun_prop) (const []) pt_evalStep
      (growth := fun _ ↦ 4) (.const 4) fun _ stack t _ ↦ length_evalStep_le _ stack t
  fun_prop

/-- **Theorem 6.2 (NP membership, `thm:np`)**: `ApartnessSAT ∈ NP`. -/
theorem apartnessSAT_mem_NP : ApartnessSAT ∈ NP encExpFormula := by
  rw [apartnessSAT_eq_subsetWitness]
  refine mem_NP_of_subsetWitness (encγ := encRawAtom)
    (vs := fun φ : ExpFormula ↦ φ.tokens.map Prod.snd)
    (check := fun p : ExpFormula × List RawAtom ↦
      decide p.1.WellFormed && checkAtomConsistency p.1 p.2 &&
        (p.1.tokens.reverse.foldl (ExpFormula.evalStep fun a ↦ p.2.contains a) []).headD false)
    (by fun_prop) (by fun_prop) fun φ l _ _ ↦ ?_
  rw [ExpFormula.foldl_evalStep, List.headD_cons]
  simp only [Bool.and_eq_true, decide_eq_true_eq, checkAtomConsistency_eq_true_iff,
    List.mem_toFinset]
  have heval_eq : φ.eval (fun a ↦ l.contains a) = φ.eval (fun a ↦ decide (a ∈ l)) :=
    ExpFormula.eval_congr fun a _ ↦ by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, decide_eq_true_eq]
  rw [heval_eq]
  tauto

/-- **Theorem 6.2 (coNP membership, `thm:np`)**: `ApartnessVALID ∈ coNP`. -/
theorem apartnessVALID_mem_coNP : ApartnessVALID ∈ coNP encExpFormula := by
  rw [mem_coNP, compl_apartnessVALID_eq_subsetWitness]
  refine mem_NP_of_subsetWitness (encγ := encRawAtom)
    (vs := fun φ : ExpFormula ↦ φ.tokens.map Prod.snd)
    (check := fun p : ExpFormula × List RawAtom ↦
      !decide p.1.WellFormed ||
        (checkAtomConsistency p.1 p.2 &&
          !(p.1.tokens.reverse.foldl
              (ExpFormula.evalStep fun a ↦ p.2.contains a) []).headD false))
    (by fun_prop) (by fun_prop) fun φ l _ _ ↦ ?_
  rw [ExpFormula.foldl_evalStep, List.headD_cons]
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    checkAtomConsistency_eq_true_iff, List.mem_toFinset]
  have heval_eq : φ.eval (fun a ↦ l.contains a) = φ.eval (fun a ↦ decide (a ∈ l)) :=
    ExpFormula.eval_congr fun a _ ↦ by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, decide_eq_true_eq]
  rw [heval_eq]
  tauto

/-! ### Polynomial-time Cook–Levin reductions (`SAT → ApartnessSAT`, `UNSAT → ApartnessVALID`) -/

/-- Translate a CNF literal `(v, b)` into the singleton atom `⟨{2v} ‡ {2v + 1}⟩` (or its negation),
following the hardness reduction of Theorem 6.2 (`thm:np`). -/
def expOfLiteral (l : Literal ℕ) : ExpFormula :=
  if l.2 then .atom [2 * l.1] [2 * l.1 + 1]
  else .neg (.atom [2 * l.1] [2 * l.1 + 1])

/-- Translate a CNF clause into an explicit apartness disjunction, with falsum `¬⟨∅ ‡ ∅⟩` on
`[]`. -/
def expOfClause : Clause ℕ → ExpFormula
  | [] => .neg (.atom [] [])
  | l :: c => .or (expOfLiteral l) (expOfClause c)

/-- Translate a CNF formula into an explicit apartness conjunction, with verum `⟨∅ ‡ ∅⟩` on `[]`. -/
def expOfCNF : CNF ℕ → ExpFormula
  | [] => .atom [] []
  | c :: φ => .and (expOfClause c) (expOfCNF φ)

private lemma tokens_expOfLiteral (l : Literal ℕ) :
    (expOfLiteral l).tokens =
      if l.2 then [(.atom, ([2 * l.1], [2 * l.1 + 1]))]
      else [(.neg, ([], [])), (.atom, ([2 * l.1], [2 * l.1 + 1]))] := by
  cases l with | mk v b => cases b <;> rfl

private lemma tokens_expOfClause (c : Clause ℕ) :
    (expOfClause c).tokens =
      c.flatMap (fun l ↦ (.or, ([], [])) :: (expOfLiteral l).tokens) ++
        [(.neg, ([], [])), (.atom, ([], []))] := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    simp only [expOfClause, ExpFormula.tokens, ih, List.flatMap_cons, List.cons_append,
      List.append_assoc]

private lemma tokens_expOfCNF (φ : CNF ℕ) :
    (expOfCNF φ).tokens =
      φ.flatMap (fun c ↦ (.and, ([], [])) :: (expOfClause c).tokens) ++
        [(.atom, ([], []))] := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    simp only [expOfCNF, ExpFormula.tokens, ih, List.flatMap_cons, List.cons_append,
      List.append_assoc]

private lemma rawDisjoint_pair_even_odd (v : ℕ) : rawDisjoint [2 * v] [2 * v + 1] = true := by
  rw [rawDisjoint_eq_true_iff, Finset.disjoint_left]
  intro x hx1 hx2
  simp only [List.mem_toFinset, List.mem_singleton] at hx1 hx2
  omega

private lemma expOfLiteral_wellFormed (l : Literal ℕ) : (expOfLiteral l).WellFormed := by
  cases l with | mk v b =>
    cases b <;> exact rawDisjoint_pair_even_odd v

private lemma expOfClause_wellFormed (c : Clause ℕ) : (expOfClause c).WellFormed := by
  induction c with
  | nil => rfl
  | cons l c ih => exact ⟨expOfLiteral_wellFormed l, ih⟩

private lemma expOfCNF_wellFormed (φ : CNF ℕ) : (expOfCNF φ).WellFormed := by
  induction φ with
  | nil => rfl
  | cons c φ ih => exact ⟨expOfClause_wellFormed c, ih⟩

private lemma expOfCNF_mem_apartnessSAT_iff (φ : CNF ℕ) :
    expOfCNF φ ∈ ApartnessSAT ↔ φ ∈ SAT := by
  have hlit_eval : ∀ (σ : RawAtom → Bool) (w : ℕ → Bool) (l : Literal ℕ),
      (∀ v, σ ([2 * v], [2 * v + 1]) = w v) →
      (expOfLiteral l).eval σ = l.eval w := fun σ w ⟨v, b⟩ hσ ↦ by
    cases b <;> simp [expOfLiteral, ExpFormula.eval, Literal.eval, hσ v]
  have hclause_eval : ∀ (σ : RawAtom → Bool) (w : ℕ → Bool) (c : Clause ℕ),
      σ ([], []) = true → (∀ v, σ ([2 * v], [2 * v + 1]) = w v) →
      (expOfClause c).eval σ = c.eval w := by
    intro σ w c hemp hσ
    induction c with
    | nil => simp [expOfClause, ExpFormula.eval, Clause.eval, hemp]
    | cons l c ih =>
      simp only [expOfClause, ExpFormula.eval, Clause.eval, List.any_cons, hlit_eval σ w l hσ, ih]
  have hcnf_eval : ∀ (ψ : CNF ℕ) (σ : RawAtom → Bool) (w : ℕ → Bool),
      σ ([], []) = true → (∀ v, σ ([2 * v], [2 * v + 1]) = w v) →
      (expOfCNF ψ).eval σ = ψ.eval w := by
    intro ψ σ w hemp hσ
    induction ψ with
    | nil => simp [expOfCNF, ExpFormula.eval, CNF.eval, hemp]
    | cons c ψ ih =>
      simp only [expOfCNF, ExpFormula.eval, CNF.eval, List.all_cons,
        hclause_eval σ w c hemp hσ, ih]
  have hwf := expOfCNF_wellFormed φ
  constructor
  · rintro ⟨_, S, hS⟩
    classical
    let σ : RawAtom → Bool := fun a ↦
      if h : rawDisjoint a.1 a.2 = true then decide (S.apart (a.toDisjointPair h)) else false
    have hev : (expOfCNF φ).eval σ = true := by
      refine (ExpFormula.toFormula_eval_iff_eval hwf S σ fun a ha _ ↦ ?_).mp hS
      dsimp only [σ]
      split_ifs
      simp
    have hemp : σ ([], []) = true := by
      have h0 : rawDisjoint [] [] = true := rfl
      dsimp only [σ]
      split_ifs
      exact decide_eq_true (S.apart_of_isVacuous (DisjointPair.isVacuous_iff.mpr (Or.inl rfl)))
    let w : ℕ → Bool := fun v ↦ σ ([2 * v], [2 * v + 1])
    refine ⟨w, ?_⟩
    rw [← hcnf_eval φ σ w hemp (fun _ ↦ rfl)]
    exact hev
  · rintro ⟨w, hw⟩
    let Γ : Set (DisjointPair ℕ) :=
      {q | ∃ v : ℕ, w v = true ∧
        q = RawAtom.toDisjointPair ([2 * v], [2 * v + 1]) (rawDisjoint_pair_even_odd v)}
    let S : ApartnessSeparoid ℕ := closureSeparoid Γ
    have hSv : ∀ v : ℕ,
        S.apart (RawAtom.toDisjointPair ([2 * v], [2 * v + 1]) (rawDisjoint_pair_even_odd v)) ↔
          w v = true := by
      intro v; simp only [S, mem_closureSeparoid_iff]; constructor
      · rintro (hvac | ⟨q, ⟨u, hwu, rfl⟩, hdom | hdom⟩)
        · rw [DisjointPair.isVacuous_iff] at hvac
          rcases hvac with h | h
          · exact (Finset.notMem_empty (2 * v)
              (h ▸ List.mem_toFinset.mpr List.mem_cons_self)).elim
          · exact (Finset.notMem_empty (2 * v + 1)
              (h ▸ List.mem_toFinset.mpr List.mem_cons_self)).elim
        · have hL := DisjointPair.dominates_left hdom
            (List.mem_toFinset.mpr (List.mem_cons_self : 2 * v ∈ [2 * v]))
          simp only [RawAtom.toDisjointPair, List.mem_toFinset, List.mem_singleton] at hL
          have : v = u := by omega
          subst this; exact hwu
        · have hL := DisjointPair.dominates_left hdom
            (List.mem_toFinset.mpr (List.mem_cons_self : 2 * v ∈ [2 * v]))
          simp only [DisjointPair.swap_left, RawAtom.toDisjointPair, List.mem_toFinset,
            List.mem_singleton] at hL
          omega
      · intro hwv; exact Or.inr ⟨_, ⟨v, hwv, rfl⟩, Or.inl (DisjointPair.dominates_refl _)⟩
    refine ⟨hwf, S, ?_⟩
    let σ : RawAtom → Bool := fun a ↦
      if h : a.1 = [] ∧ a.2 = [] then true
      else match a with
        | ([x], [y]) => if y = x + 1 ∧ x % 2 = 0 then w (x / 2) else false
        | _ => false
    have htok_shape : ∀ (ψ : CNF ℕ) a, (.atom, a) ∈ (expOfCNF ψ).tokens →
        a = ([], []) ∨ ∃ v : ℕ, a = ([2 * v], [2 * v + 1]) := by
      have hcl : ∀ (c : Clause ℕ) a, (.atom, a) ∈ (expOfClause c).tokens →
          a = ([], []) ∨ ∃ v : ℕ, a = ([2 * v], [2 * v + 1]) := by
        intro c a; induction c with
        | nil => simpa [expOfClause, ExpFormula.tokens] using fun h ↦ Or.inl h
        | cons l c ih =>
          simp only [expOfClause, ExpFormula.tokens, List.mem_cons, List.mem_append, Prod.mk.injEq,
            reduceCtorEq, false_and, false_or]
          rintro (hl | hc)
          · rw [tokens_expOfLiteral] at hl
            rcases l with ⟨v, _ | _⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte,
              List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, reduceCtorEq, false_and,
              false_or, true_and] at hl <;> exact Or.inr ⟨v, hl⟩
          · exact ih hc
      intro ψ a; induction ψ with
      | nil => simpa [expOfCNF, ExpFormula.tokens] using fun h ↦ Or.inl h
      | cons c ψ ih =>
        simp only [expOfCNF, ExpFormula.tokens, List.mem_cons, List.mem_append, Prod.mk.injEq,
          reduceCtorEq, false_and, false_or]
        rintro (hc | hψ); exacts [hcl c a hc, ih hψ]
    have hσ_eq : ∀ v : ℕ, σ ([2 * v], [2 * v + 1]) = w v := fun v ↦ by
      have hne : ¬ ([2 * v] = ([] : List ℕ) ∧ [2 * v + 1] = ([] : List ℕ)) :=
        fun h ↦ List.cons_ne_nil _ _ h.1
      have hcond : 2 * v + 1 = 2 * v + 1 ∧ 2 * v % 2 = 0 := ⟨rfl, by omega⟩
      have hdiv : 2 * v / 2 = v := by omega
      dsimp only [σ]
      rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hne),
        ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), hdiv]
    have hσ0 : σ ([], []) = true := rfl
    refine (ExpFormula.toFormula_eval_iff_eval hwf S σ fun a ha htok ↦ ?_).mpr ?_
    · rcases htok_shape φ a htok with rfl | ⟨v, rfl⟩
      · simp only [hσ0, iff_true]
        exact S.apart_of_isVacuous (DisjointPair.isVacuous_iff.mpr (Or.inl rfl))
      · rw [hσ_eq v]; exact hSv v
    · rw [hcnf_eval φ σ w hσ0 hσ_eq]; exact hw

private lemma pt_expOfCNF :
    ComputableInPolyTime expOfCNF encCNF encExpFormula := by
  have hlit : ComputableInPolyTime (fun l : Literal ℕ ↦ (expOfLiteral l).tokens)
      (encPair encNat encBool) (encList encExpToken) := by
    have h1 : ∀ l : Literal ℕ, (expOfLiteral l).tokens =
        if l.2 then [(.atom, ([2 * l.1], [2 * l.1 + 1]))]
        else [(.neg, ([], [])), (.atom, ([2 * l.1], [2 * l.1 + 1]))] := tokens_expOfLiteral
    simp only [h1]
    have h2v : ComputableInPolyTime (fun l : Literal ℕ ↦ 2 * l.1)
        (encPair encNat encBool) encNat :=
      binary_mul.comp ((const 2).prod (fst encNat encBool))
    have h2v1 : ComputableInPolyTime (fun l : Literal ℕ ↦ 2 * l.1 + 1)
        (encPair encNat encBool) encNat :=
      binary_add' h2v (const 1)
    have htok : ComputableInPolyTime
        (fun l : Literal ℕ ↦ (ExpKind.atom, ([2 * l.1], [2 * l.1 + 1])))
        (encPair encNat encBool) encExpToken := by fun_prop
    fun_prop
  have hclause : ComputableInPolyTime (fun c : Clause ℕ ↦ (expOfClause c).tokens)
      (encList (encPair encNat encBool)) (encList encExpToken) := by
    have h1 : ∀ c : Clause ℕ, (expOfClause c).tokens =
        c.flatMap (fun l ↦ (.or, ([], [])) :: (expOfLiteral l).tokens) ++
          [(.neg, ([], [])), (.atom, ([], []))] := tokens_expOfClause
    simp only [h1]
    have hstep : ComputableInPolyTime
        (fun p : Clause ℕ × Literal ℕ ↦
          ((ExpKind.or, ([], [])) : ExpToken) :: (expOfLiteral p.2).tokens)
        (encPair (encList (encPair encNat encBool)) (encPair encNat encBool))
        (encList encExpToken) :=
      cons' (const (ExpKind.or, ([], [])))
        (hlit.comp (snd (encList (encPair encNat encBool)) (encPair encNat encBool)))
    have hfm : ComputableInPolyTime
        (fun c : Clause ℕ ↦ c.flatMap fun l ↦ (.or, ([], [])) :: (expOfLiteral l).tokens)
        (encList (encPair encNat encBool)) (encList encExpToken) :=
      flatMapWithInput id' hstep
    exact listAppend' hfm (const [(ExpKind.neg, ([], [])), (ExpKind.atom, ([], []))])
  refine pt_of_tokens (l := fun φ : CNF ℕ ↦
      φ.flatMap (fun c ↦ (.and, ([], [])) :: (expOfClause c).tokens) ++ [(.atom, ([], []))])
    ?_ tokens_expOfCNF
  unfold encCNF
  have hstep : ComputableInPolyTime
      (fun p : CNF ℕ × Clause ℕ ↦
        ((ExpKind.and, ([], [])) : ExpToken) :: (expOfClause p.2).tokens)
      (encPair (encList (encList (encPair encNat encBool))) (encList (encPair encNat encBool)))
      (encList encExpToken) :=
    cons' (const (ExpKind.and, ([], [])))
      (hclause.comp (snd (encList (encList (encPair encNat encBool)))
        (encList (encPair encNat encBool))))
  have hfm : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.flatMap fun c ↦ (.and, ([], [])) :: (expOfClause c).tokens)
      (encList (encList (encPair encNat encBool))) (encList encExpToken) :=
    flatMapWithInput id' hstep
  exact listAppend' hfm (const [(ExpKind.atom, ([], []))])

/-- Polynomial-time reduction `SAT ≤_p ApartnessSAT` (Theorem 6.2). -/
theorem sat_reducible_apartnessSAT :
    PolyTimeReducible encCNF encExpFormula SAT ApartnessSAT :=
  ⟨expOfCNF, pt_expOfCNF, fun φ ↦ (expOfCNF_mem_apartnessSAT_iff φ).symm⟩

/-- **Theorem 6.2 (NP-completeness of satisfiability, `thm:np`)**: satisfiability of formulas of
`𝓛_E` in the explicit encoding is NP-complete. -/
theorem apartnessSAT_npComplete : NPComplete encExpFormula ApartnessSAT :=
  ⟨apartnessSAT_mem_NP, CookLevin.SAT_npComplete.2.trans sat_reducible_apartnessSAT⟩

/-- Polynomial-time reduction `UNSAT ≤_p ApartnessVALID` via `φ ↦ ¬(expOfCNF φ)` (Theorem 6.2). -/
theorem unsat_reducible_apartnessVALID :
    PolyTimeReducible encCNF encExpFormula UNSAT ApartnessVALID := by
  refine ⟨fun φ ↦ (expOfCNF φ).neg, ?_, fun φ ↦ ?_⟩
  · refine pt_of_tokens (l := fun φ : CNF ℕ ↦ (.neg, ([], [])) :: (expOfCNF φ).tokens)
      (by
        have h : ComputableInPolyTime (fun φ : CNF ℕ ↦ (expOfCNF φ).tokens)
            encCNF (encList encExpToken) := pt_tokens.comp pt_expOfCNF
        fun_prop)
      (fun _ ↦ rfl)
  · rw [mem_UNSAT, ← mem_SAT, ← expOfCNF_mem_apartnessSAT_iff φ]
    simp only [ApartnessSAT, ApartnessVALID, Set.mem_ofPred_eq]
    have hwf := expOfCNF_wellFormed φ
    constructor
    · intro hnot
      refine ⟨hwf, fun S ↦ ?_⟩
      exact (ApartnessSeparoid.models_iff S _).mpr fun hS ↦
        hnot ⟨hwf, S, (ApartnessSeparoid.models_iff S _).mpr hS⟩
    · rintro ⟨_, hall⟩ ⟨_, S, hS⟩
      exact ((ApartnessSeparoid.models_iff S _).mp (hall S))
        ((ApartnessSeparoid.models_iff S _).mp hS)

/-- **Theorem 6.2 (coNP-completeness of validity, `thm:np`)**: validity of formulas of `𝓛_E` in
the explicit encoding is coNP-complete. -/
theorem apartnessVALID_coNPComplete : coNPComplete encExpFormula ApartnessVALID :=
  ⟨apartnessVALID_mem_coNP, CookLevin.UNSAT_coNPComplete.2.trans unsat_reducible_apartnessVALID⟩

/-! ### Positive entailment in `P` and strict linear time on sorted encodings -/

/-- Explicit positive sequent `(Γ, α)` with lists of site identifiers. -/
abbrev PositiveSequent : Type := List RawAtom × RawAtom

/-- Framed binary encoding of a positive sequent. -/
abbrev encPositiveSequent : PositiveSequent ↪ List Bool :=
  encPair (encList encRawAtom) encRawAtom

/-- Positive entailment decision problem `Γ ⊢_0 φ` on well-formed explicit positive sequents. -/
def PositiveEntailment : Set PositiveSequent :=
  {s | (∀ b ∈ s.1, rawDisjoint b.1 b.2 = true) ∧
       ∃ ha : rawDisjoint s.2.1 s.2.2 = true,
         SC0 {q | ∃ b ∈ s.1, ∃ hb : rawDisjoint b.1 b.2 = true, q = b.toDisjointPair hb}
           (s.2.toDisjointPair ha)}

/-- Boolean decider for explicit positive entailment using criterion (iv) of Theorem 5.2. -/
@[expose] def decidePositiveEntailment (s : PositiveSequent) : Bool :=
  s.1.all (fun b ↦ rawDisjoint b.1 b.2) &&
  rawDisjoint s.2.1 s.2.2 &&
  (rawIsVacuous s.2 || s.1.any fun b ↦ rawDominatesOrSwap s.2 b)

theorem decidePositiveEntailment_iff (s : PositiveSequent) :
    s ∈ PositiveEntailment ↔ decidePositiveEntailment s = true := by
  simp only [PositiveEntailment, Set.mem_ofPred_eq, decidePositiveEntailment, Bool.and_eq_true,
    Bool.or_eq_true, List.all_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨hΓ, ha, hsc⟩
    refine ⟨⟨hΓ, ha⟩, ?_⟩
    have hcrit := ((sc0_iff_subsumption _ _).1.trans (sc0_iff_subsumption _ _).2).mp hsc
    rcases hcrit with hvac | ⟨q, ⟨b, hb, hbdisj, rfl⟩, hdom⟩
    · exact Or.inl ((rawIsVacuous_iff_isVacuous ha).mpr hvac)
    · exact Or.inr ⟨b, hb, (rawDominatesOrSwap_iff_dominates ha hbdisj).mpr hdom⟩
  · rintro ⟨⟨hΓ, ha⟩, hcrit⟩
    refine ⟨hΓ, ha, ((sc0_iff_subsumption _ _).1.trans (sc0_iff_subsumption _ _).2).mpr ?_⟩
    rcases hcrit with hvac | ⟨b, hb, hdom⟩
    · exact Or.inl ((rawIsVacuous_iff_isVacuous ha).mp hvac)
    · exact Or.inr ⟨b.toDisjointPair (hΓ b hb), ⟨b, hb, hΓ b hb, rfl⟩,
        (rawDominatesOrSwap_iff_dominates ha (hΓ b hb)).mp hdom⟩

/-- **Theorem 6.2 (`PositiveEntailment ∈ P`, `thm:np`)**: positive entailment in the explicit
encoding is decidable in polynomial time. -/
theorem positiveEntailment_mem_P : PositiveEntailment ∈ P encPositiveSequent := by
  refine ⟨decidePositiveEntailment, ?_, decidePositiveEntailment_iff⟩
  unfold decidePositiveEntailment
  fun_prop

/-! ### Strict linear-time algorithm for sorted explicit encodings (Theorem 6.2 & Lemma 6.1) -/

/-- Two-pointer subset test `A ⊆ B` on strictly increasing lists `A, B : List ℕ`. Every recursive
step consumes the head of `B`, so the total comparison count is at most `B.length + 1`. -/
@[expose] def sortedSubset : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if x < y then false
    else if x = y then sortedSubset xs ys
    else sortedSubset (x :: xs) ys
termination_by _ B => B.length

/-- Exact comparison-step count of `sortedSubset`. -/
@[expose] def sortedSubsetSteps : List ℕ → List ℕ → ℕ
  | [], _ => 1
  | _ :: _, [] => 1
  | x :: xs, y :: ys =>
    if x < y then 1
    else if x = y then 1 + sortedSubsetSteps xs ys
    else 1 + sortedSubsetSteps (x :: xs) ys
termination_by _ B => B.length

/-- Step bound for `sortedSubset`: at most `B.length + 1` comparisons, independent of `A.length`. -/
theorem sortedSubsetSteps_le (A B : List ℕ) : sortedSubsetSteps A B ≤ B.length + 1 := by
  induction B generalizing A with
  | nil => cases A <;> simp [sortedSubsetSteps]
  | cons y ys ih =>
    cases A with
    | nil => simp [sortedSubsetSteps]
    | cons x xs =>
      simp only [sortedSubsetSteps, List.length_cons]
      split_ifs
      · omega
      · have := ih xs; omega
      · have := ih (x :: xs); omega

/-- Correctness of `sortedSubset` on strictly increasing lists. -/
theorem sortedSubset_iff_subset {A B : List ℕ}
    (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·)) :
    sortedSubset A B = true ↔ ∀ x ∈ A, x ∈ B := by
  induction B generalizing A with
  | nil =>
    cases A with
    | nil => simp [sortedSubset]
    | cons x xs =>
      simp only [sortedSubset, Bool.false_eq_true, false_iff, not_forall]
      exact ⟨x, List.mem_cons_self, List.not_mem_nil⟩
  | cons y ys ih =>
    cases A with
    | nil => simp [sortedSubset]
    | cons x xs =>
      rw [List.pairwise_cons] at hA hB
      simp only [sortedSubset]
      split_ifs with hlt heq
      · simp only [false_iff, not_forall]
        refine ⟨x, List.mem_cons_self, ?_⟩
        simp only [List.mem_cons, not_or]
        refine ⟨Nat.ne_of_lt hlt, fun hmem ↦ ?_⟩
        have hyx := hB.1 x hmem
        omega
      · subst heq
        rw [ih hA.2 hB.2]
        constructor
        · intro h z hz
          rcases List.mem_cons.mp hz with rfl | hzs
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (h z hzs)
        · intro h z hz
          have hmem := h z (List.mem_cons_of_mem _ hz)
          rcases List.mem_cons.mp hmem with rfl | hys
          · exact absurd (hA.1 z hz) (Nat.lt_irrefl z)
          · exact hys
      · have hgt : y < x := by omega
        rw [ih (List.pairwise_cons.mpr hA) hB.2]
        constructor
        · intro h z hz
          exact List.mem_cons_of_mem _ (h z hz)
        · intro h z hz
          have hmem := h z hz
          rcases List.mem_cons.mp hmem with rfl | hys
          · rcases List.mem_cons.mp hz with hxy | hxs
            · omega
            · have := hA.1 z hxs; omega
          · exact hys

/-- Sorted two-pointer direct-or-swapped domination test `a ⊑ b ∨ a ⊑ b.swap`. -/
@[expose] def sortedDominatesOrSwap (a b : RawAtom) : Bool :=
  (sortedSubset a.1 b.1 && sortedSubset a.2 b.2) ||
  (sortedSubset a.1 b.2 && sortedSubset a.2 b.1)

/-- Step count of `sortedDominatesOrSwap`. -/
@[expose] def sortedDominatesOrSwapSteps (a b : RawAtom) : ℕ :=
  sortedSubsetSteps a.1 b.1 + sortedSubsetSteps a.2 b.2 +
  sortedSubsetSteps a.1 b.2 + sortedSubsetSteps a.2 b.1

/-- Linear-time decider for positive entailment `Γ ⊢_0 a` on sorted explicit encodings. -/
@[expose] def decidePositiveEntailmentSorted (Γ : List RawAtom) (a : RawAtom) : Bool :=
  rawIsVacuous a || Γ.any fun b ↦ sortedDominatesOrSwap a b

/-- Exact comparison-step count of `decidePositiveEntailmentSorted`. -/
@[expose] def positiveEntailmentSortedSteps (Γ : List RawAtom) (a : RawAtom) : ℕ :=
  1 + (Γ.map fun b ↦ sortedDominatesOrSwapSteps a b).sum

/-- **Theorem 6.2 (Correctness on sorted encodings, `thm:np`)**: for well-formed sorted explicit
atoms, `decidePositiveEntailmentSorted Γ a = true ↔ (Γ, a) ∈ PositiveEntailment`. -/
theorem decidePositiveEntailmentSorted_iff {Γ : List RawAtom} {a : RawAtom}
    (hΓdisj : ∀ b ∈ Γ, rawDisjoint b.1 b.2 = true) (hadisj : rawDisjoint a.1 a.2 = true)
    (hΓsort : ∀ b ∈ Γ, b.1.Pairwise (· < ·) ∧ b.2.Pairwise (· < ·))
    (hasort : a.1.Pairwise (· < ·) ∧ a.2.Pairwise (· < ·)) :
    decidePositiveEntailmentSorted Γ a = true ↔ (Γ, a) ∈ PositiveEntailment := by
  rw [decidePositiveEntailment_iff]
  have hΓall : (Γ.all fun b ↦ rawDisjoint b.1 b.2) = true := List.all_eq_true.mpr hΓdisj
  simp only [decidePositiveEntailment, decidePositiveEntailmentSorted, hΓall, hadisj,
    Bool.true_and, Bool.or_eq_true, List.any_eq_true]
  refine or_congr_right (exists_congr fun b ↦ and_congr_right fun hb ↦ ?_)
  have hbs := hΓsort b hb
  simp only [sortedDominatesOrSwap, rawDominatesOrSwap, rawDominates, Bool.or_eq_true,
    Bool.and_eq_true, sortedSubset_iff_subset hasort.1 hbs.1,
    sortedSubset_iff_subset hasort.2 hbs.2, sortedSubset_iff_subset hasort.1 hbs.2,
    sortedSubset_iff_subset hasort.2 hbs.1, rawSubset_eq_true_iff, Finset.subset_iff,
    List.mem_toFinset]

/-- **Theorem 6.2 (Strict linear time bound on sorted encodings, `thm:np`)**: the total comparison
work of `decidePositiveEntailmentSorted Γ a` is at most
`1 + 2 * ∑ b ∈ Γ, (b.1.length + b.2.length + 2) = O(|Γ| + |a|)`. -/
theorem positiveEntailmentSortedSteps_le (Γ : List RawAtom) (a : RawAtom) :
    positiveEntailmentSortedSteps Γ a ≤
      1 + 2 * (Γ.map fun b ↦ b.1.length + b.2.length + 2).sum := by
  simp only [positiveEntailmentSortedSteps]
  have hsum : (Γ.map fun b ↦ sortedDominatesOrSwapSteps a b).sum ≤
      2 * (Γ.map fun b ↦ b.1.length + b.2.length + 2).sum := by
    induction Γ with
    | nil => simp
    | cons b Γ ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      have hhead : sortedDominatesOrSwapSteps a b ≤ 2 * (b.1.length + b.2.length + 2) := by
        dsimp only [sortedDominatesOrSwapSteps]
        have h1 := sortedSubsetSteps_le a.1 b.1
        have h2 := sortedSubsetSteps_le a.2 b.2
        have h3 := sortedSubsetSteps_le a.1 b.2
        have h4 := sortedSubsetSteps_le a.2 b.1
        omega
      omega
  omega

/-- Element-by-element equality check on lists of site identifiers. -/
@[expose] def rawListEq : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: xs, y :: ys => decide (x = y) && rawListEq xs ys
  | _, _ => false

/-- Exact element-comparison step count of `rawListEq`. -/
@[expose] def rawListEqSteps : List ℕ → List ℕ → ℕ
  | [], _ => 1
  | _ :: _, [] => 1
  | _ :: xs, _ :: ys => 1 + rawListEqSteps xs ys

theorem rawListEq_iff (A B : List ℕ) : rawListEq A B = true ↔ A = B := by
  induction A generalizing B with
  | nil => cases B <;> simp [rawListEq]
  | cons _ _ ih => cases B <;> simp [rawListEq, ih]

theorem rawListEqSteps_le (A B : List ℕ) : rawListEqSteps A B ≤ B.length + 1 := by
  induction A generalizing B with
  | nil => simp [rawListEqSteps]
  | cons _ _ ih =>
    cases B with
    | nil => simp [rawListEqSteps]
    | cons _ ys => simp only [rawListEqSteps, List.length_cons]; have := ih ys; omega

/-- Equality test on `RawAtom`s using `rawListEq`. -/
@[expose] def rawAtomEq (a b : RawAtom) : Bool :=
  rawListEq a.1 b.1 && rawListEq a.2 b.2

/-- Exact element-comparison step count of `rawAtomEq`. -/
@[expose] def rawAtomEqSteps (a b : RawAtom) : ℕ :=
  rawListEqSteps a.1 b.1 + rawListEqSteps a.2 b.2

theorem rawAtomEq_iff (a b : RawAtom) : rawAtomEq a b = true ↔ a = b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; simp [rawAtomEq, rawListEq_iff, Prod.ext_iff]

theorem rawAtomEqSteps_le (a b : RawAtom) : rawAtomEqSteps a b ≤ b.1.length + b.2.length + 2 := by
  have h1 := rawListEqSteps_le a.1 b.1; have h2 := rawListEqSteps_le a.2 b.2
  simp only [rawAtomEqSteps]; omega

/-- **Lemma 6.1 (`O(|T|^2 · ℓ)` check, `lem:extension`)**: sorted extension-consistency checker
testing membership in `pos` via `rawAtomEq`, non-vacuity, and sorted dominance against `pos`. -/
@[expose] def checkExtensionSorted (T pos : List RawAtom) : Bool :=
  T.all fun a ↦
    pos.any (rawAtomEq a) || (!rawIsVacuous a && pos.all fun b ↦ !sortedDominatesOrSwap a b)

/-- Total comparison-step count of `checkExtensionSorted`, accounting for the
`pos.any (rawAtomEq a)` lookup scan, the `rawIsVacuous` check, and the `pos.all`
sorted-domination scan. -/
@[expose] def extensionSortedSteps (T pos : List RawAtom) : ℕ :=
  (T.map fun a ↦
    1 + (pos.map fun b ↦ rawAtomEqSteps a b + sortedDominatesOrSwapSteps a b).sum).sum

private lemma sortedDominatesOrSwap_iff_dominates {a b : RawAtom}
    (ha : rawDisjoint a.1 a.2 = true) (hb : rawDisjoint b.1 b.2 = true)
    (has : a.1.Pairwise (· < ·) ∧ a.2.Pairwise (· < ·))
    (hbs : b.1.Pairwise (· < ·) ∧ b.2.Pairwise (· < ·)) :
    sortedDominatesOrSwap a b = true ↔
      (a.toDisjointPair ha).dominates (b.toDisjointPair hb) ∨
      (a.toDisjointPair ha).dominates (b.toDisjointPair hb).swap := by
  simp only [sortedDominatesOrSwap, Bool.or_eq_true, Bool.and_eq_true,
    sortedSubset_iff_subset has.1 hbs.1, sortedSubset_iff_subset has.2 hbs.2,
    sortedSubset_iff_subset has.1 hbs.2, sortedSubset_iff_subset has.2 hbs.1,
    DisjointPair.dominates_iff, DisjointPair.swap_left, DisjointPair.swap_right,
    RawAtom.toDisjointPair, Finset.subset_iff, List.mem_toFinset]

private lemma checkExtensionSorted_eq_true_iff (T pos : List RawAtom) :
    checkExtensionSorted T pos = true ↔
      ∀ a ∈ T, a ∉ pos →
        rawIsVacuous a = false ∧ ∀ b ∈ pos, sortedDominatesOrSwap a b = false := by
  simp only [checkExtensionSorted, List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
    rawAtomEq_iff, Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨fun h a haT hna ↦ (h a haT).resolve_left fun ⟨_, hx, he⟩ ↦ hna (he ▸ hx),
    fun h a haT ↦ if hm : a ∈ pos then Or.inl ⟨a, hm, rfl⟩ else Or.inr (h a haT hm)⟩

/-- **Lemma 6.1 (Correctness of `checkExtensionSorted`, `lem:extension`)**: for well-formed sorted
explicit atoms `T` and `1`-labeled subset `pos ⊆ T`, `checkExtensionSorted T pos = true` iff there
is an apartness separoid agreeing with `pos` on `T`. -/
theorem checkExtensionSorted_iff {T pos : List RawAtom}
    (hTdisj : ∀ a ∈ T, rawDisjoint a.1 a.2 = true)
    (hTsort : ∀ a ∈ T, a.1.Pairwise (· < ·) ∧ a.2.Pairwise (· < ·))
    (hpos_sub : ∀ b ∈ pos, b ∈ T) :
    checkExtensionSorted T pos = true ↔
      ∃ S : ApartnessSeparoid ℕ, ∀ a (ha : rawDisjoint a.1 a.2 = true), a ∈ T →
        (S.apart (a.toDisjointPair ha) ↔ a ∈ pos) := by
  rw [checkExtensionSorted_eq_true_iff]; constructor
  · intro hcond
    let Γ : Set (DisjointPair ℕ) :=
      {q | ∃ b ∈ pos, ∃ hb : rawDisjoint b.1 b.2 = true, q = b.toDisjointPair hb}
    refine ⟨closureSeparoid Γ, fun a ha haT ↦ ⟨?_, fun hap ↦ (mem_closureSeparoid_iff _ _).mpr
      (Or.inr ⟨a.toDisjointPair ha, ⟨a, hap, ha, rfl⟩, Or.inl (DisjointPair.dominates_refl _)⟩)⟩⟩
    rw [mem_closureSeparoid_iff]
    rintro (hvac | ⟨_, ⟨b, hb_pos, hb_disj, rfl⟩, hdom | hdom⟩) <;>
      by_contra hapos <;> have hc := hcond a haT hapos
    · have h1 := (rawIsVacuous_iff_isVacuous ha).mpr hvac; rw [hc.1] at h1; cases h1
    · have h1 := (sortedDominatesOrSwap_iff_dominates ha hb_disj (hTsort a haT)
        (hTsort b (hpos_sub b hb_pos))).mpr (Or.inl hdom)
      rw [hc.2 b hb_pos] at h1; cases h1
    · have h1 := (sortedDominatesOrSwap_iff_dominates ha hb_disj (hTsort a haT)
        (hTsort b (hpos_sub b hb_pos))).mpr (Or.inr hdom)
      rw [hc.2 b hb_pos] at h1; cases h1
  · rintro ⟨S, hS⟩ a haT hapos
    have ha := hTdisj a haT
    have hna : ¬ S.apart (a.toDisjointPair ha) := fun h ↦ hapos ((hS a ha haT).mp h)
    refine ⟨Bool.eq_false_iff.mpr fun hv ↦
        hna (S.apart_of_isVacuous ((rawIsVacuous_iff_isVacuous ha).mp hv)),
      fun b hb_pos ↦ Bool.eq_false_iff.mpr fun hd ↦ ?_⟩
    have hbT := hpos_sub b hb_pos; have hb := hTdisj b hbT
    have hSb := (hS b hb hbT).mpr hb_pos
    rcases (sortedDominatesOrSwap_iff_dominates ha hb (hTsort a haT) (hTsort b hbT)).mp hd with
      h | h
    · exact hna (S.subsumption hSb h)
    · exact hna (S.subsumption (S.symm _ hSb) h)

/-- **Lemma 6.1 (Geometric realizability via `checkExtensionSorted`, `lem:extension`)**:
over the finite site alphabet of `T`, `checkExtensionSorted T pos = true` iff a Euclidean scene
of rational polytopes realizes the partial valuation given by `pos` on `T`. -/
theorem checkExtensionSorted_iff_scene {T pos : List RawAtom}
    (hTdisj : ∀ a ∈ T, rawDisjoint a.1 a.2 = true)
    (hTsort : ∀ a ∈ T, a.1.Pairwise (· < ·) ∧ a.2.Pairwise (· < ·))
    (hpos_sub : ∀ b ∈ pos, b ∈ T) :
    let E := {x : ℕ // x ∈ insert 0 (T.flatMap fun a ↦ a.1 ++ a.2).toFinset}
    checkExtensionSorted T pos = true ↔
      ∃ (d : ℕ) (C : Scene E d), C.IsRationalPolytope ∧
        ∀ a ∈ T, ∀ (p : DisjointPair E) (ha : rawDisjoint a.1 a.2 = true),
          p.map (Function.Embedding.subtype _) = a.toDisjointPair ha →
          (C.Apart p ↔ a ∈ pos) := by
  intro E; let ι : E ↪ ℕ := Function.Embedding.subtype _; constructor
  · intro hchk
    have hEne : Nonempty E := ⟨⟨0, Finset.mem_insert_self 0 _⟩⟩
    obtain ⟨S, hS⟩ := (checkExtensionSorted_iff hTdisj hTsort hpos_sub).mp hchk
    let S_E : ApartnessSeparoid E :=
      { apartSet := {p | S.apart (p.map ι)}
        symm := fun p hp ↦ by
          change S.apart (p.swap.map ι)
          rw [← DisjointPair.map_swap]
          exact S.symm (p.map ι) hp
        subsumption := fun hq hpq ↦
          S.subsumption hq ((DisjointPair.map_dominates_map_iff ι).mpr hpq)
        vacuous_left := fun B ↦ S.apart_of_isVacuous
          (DisjointPair.isVacuous_iff.mpr (Or.inl (by simp [DisjointPair.map_left]))) }
    refine ⟨S_E.maximalSeparations.card, effectiveScene S_E, effectiveScene_isRationalPolytope S_E,
      fun a haT p ha hp ↦ ?_⟩
    rw [(Scene.realizes_iff _ _).mp (effective_representation S_E).1 p]
    exact (show S.apart (p.map ι) ↔ a ∈ pos from hp ▸ hS a ha haT)
  · rintro ⟨d, C, _, hC⟩
    rw [checkExtensionSorted_eq_true_iff]
    let lift : ∀ c ∈ T, ∀ (hc : rawDisjoint c.1 c.2 = true),
        {p : DisjointPair E // p.map ι = c.toDisjointPair hc} := fun c hcT hc ↦
      let supp := insert 0 (T.flatMap fun a ↦ a.1 ++ a.2).toFinset
      ⟨⟨supp.attach.filter (·.1 ∈ c.1.toFinset), supp.attach.filter (·.1 ∈ c.2.toFinset), by
          rw [Finset.disjoint_filter]
          exact fun x _ h1 h2 ↦
            Finset.disjoint_left.mp ((rawDisjoint_eq_true_iff _ _).mp hc) h1 h2⟩,
        DisjointPair.ext
          (by ext x
              simp only [DisjointPair.map_left, Finset.mem_map, Finset.mem_filter,
                List.mem_toFinset, RawAtom.toDisjointPair]
              exact ⟨fun ⟨⟨y, _⟩, ⟨_, hyc⟩, hyx⟩ ↦ hyx ▸ hyc, fun hx ↦ ⟨⟨x, Finset.mem_insert_of_mem
                (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c, hcT, List.mem_append_left _ hx⟩))⟩,
                ⟨Finset.mem_attach _ _, hx⟩, rfl⟩⟩)
          (by ext x
              simp only [DisjointPair.map_right, Finset.mem_map, Finset.mem_filter,
                List.mem_toFinset, RawAtom.toDisjointPair]
              exact ⟨fun ⟨⟨y, _⟩, ⟨_, hyc⟩, hyx⟩ ↦ hyx ▸ hyc, fun hx ↦ ⟨⟨x, Finset.mem_insert_of_mem
                (List.mem_toFinset.mpr
                  (List.mem_flatMap.mpr ⟨c, hcT, List.mem_append_right _ hx⟩))⟩,
                ⟨Finset.mem_attach _ _, hx⟩, rfl⟩⟩)⟩
    intro a haT hapos
    have ha := hTdisj a haT; obtain ⟨p, hp⟩ := lift a haT ha
    have hna : ¬ C.Apart p := fun h ↦ hapos ((hC a haT p ha hp).mp h)
    refine ⟨Bool.eq_false_iff.mpr fun hv ↦ ?_, fun b hb_pos ↦ Bool.eq_false_iff.mpr fun hd ↦ ?_⟩
    · have hvacE : p.IsVacuous := by
        rw [DisjointPair.isVacuous_iff]
        rcases DisjointPair.isVacuous_iff.mp ((rawIsVacuous_iff_isVacuous ha).mp hv) with hL | hR
        · left; apply Finset.map_eq_empty.mp
          rw [← DisjointPair.map_left ι p, hp]; exact hL
        · right; apply Finset.map_eq_empty.mp
          rw [← DisjointPair.map_right ι p, hp]; exact hR
      exact hna ((C.toApartnessSeparoid_apart p).mp
        (C.toApartnessSeparoid.apart_of_isVacuous hvacE))
    · have hbT := hpos_sub b hb_pos; have hb := hTdisj b hbT; obtain ⟨q, hq⟩ := lift b hbT hb
      have hCq : C.toApartnessSeparoid.apart q :=
        (C.toApartnessSeparoid_apart q).mpr ((hC b hbT q hb hq).mpr hb_pos)
      rcases (sortedDominatesOrSwap_iff_dominates ha hb (hTsort a haT) (hTsort b hbT)).mp hd with
        h | h
      · exact hna ((C.toApartnessSeparoid_apart p).mp (C.toApartnessSeparoid.subsumption hCq
          ((DisjointPair.map_dominates_map_iff ι).mp (by rwa [hp, hq]))))
      · exact hna ((C.toApartnessSeparoid_apart p).mp (C.toApartnessSeparoid.subsumption
          (C.toApartnessSeparoid.symm _ hCq)
          ((DisjointPair.map_dominates_map_iff ι).mp
            (by rw [hp, ← DisjointPair.map_swap, hq]; exact h))))

/-- **Lemma 6.1 (`O(|T|^2 · ℓ)` step bound, `lem:extension`)**: when every atom in `pos` has
total length `|A| + |B| ≤ ℓ`, the total comparison work (including `rawAtomEq` membership tests,
vacuity checks, and `sortedDominatesOrSwap` tests) is at most
`|T| · (|pos| · (3ℓ + 6) + 1) = O(|T|^2 · ℓ)`. -/
theorem extensionSortedSteps_le (T pos : List RawAtom) {ℓ : ℕ}
    (hℓ : ∀ b ∈ pos, b.1.length + b.2.length ≤ ℓ) :
    extensionSortedSteps T pos ≤ T.length * (pos.length * (3 * ℓ + 6) + 1) := by
  have hinner : ∀ a : RawAtom,
      1 + (pos.map fun b ↦ rawAtomEqSteps a b + sortedDominatesOrSwapSteps a b).sum ≤
        pos.length * (3 * ℓ + 6) + 1 := by
    intro a; induction pos with
    | nil => simp
    | cons b rest ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons]
      have hrest := ih fun c hc ↦ hℓ c (List.mem_cons_of_mem _ hc)
      have heq : rawAtomEqSteps a b ≤ ℓ + 2 :=
        (rawAtomEqSteps_le a b).trans (by have := hℓ b List.mem_cons_self; omega)
      have hdom : sortedDominatesOrSwapSteps a b ≤ 2 * ℓ + 4 := by
        dsimp only [sortedDominatesOrSwapSteps]
        have := sortedSubsetSteps_le a.1 b.1; have := sortedSubsetSteps_le a.2 b.2
        have := sortedSubsetSteps_le a.1 b.2; have := sortedSubsetSteps_le a.2 b.1
        have := hℓ b List.mem_cons_self; omega
      have hmul : (rest.length + 1) * (3 * ℓ + 6) + 1 =
          rest.length * (3 * ℓ + 6) + 1 + (3 * ℓ + 6) := by ring
      omega
  unfold extensionSortedSteps; induction T with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := hinner a
    have hmul : (rest.length + 1) * (pos.length * (3 * ℓ + 6) + 1) =
        rest.length * (pos.length * (3 * ℓ + 6) + 1) + (pos.length * (3 * ℓ + 6) + 1) := by ring
    omega

attribute [nolint defsWithUnderscore]
  ApartnessSAT ApartnessVALID ExpFormula.WellFormed ExpFormula.eval ExpFormula.evalStep
  ExpFormula.evalStepAt ExpFormula.instDecidablePredWellFormed ExpFormula.readToken
  ExpFormula.sites ExpFormula.toFinFormula ExpFormula.toFormula ExpFormula.tokens ExpToken
  PositiveEntailment PositiveSequent RawAtom RawAtom.toDisjointPair checkAtomConsistency
  checkExtensionSorted decidePositiveEntailment decidePositiveEntailmentSorted encExpFormula
  encExpKind encExpToken encPositiveSequent encRawAtom expKindIndex expOfCNF expOfClause
  expOfLiteral extensionSortedSteps instDecidableEqExpFormula instDecidableEqExpFormula.decEq
  instDecidableEqExpKind instFintypeExpKind instInhabitedExpKind instInhabitedExpKind.default
  positiveEntailmentSortedSteps rawAtomEq rawAtomEqSteps rawDisjoint rawDominates
  rawDominatesOrSwap rawIsVacuous rawListEq rawListEqSteps rawSubset sortedDominatesOrSwap
  sortedDominatesOrSwapSteps sortedSubset sortedSubsetSteps

end Papers.arxiv_2606_12676
