module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zena M. Ariola, Paul Downen, Hugo Herbelin,
   "Proving and Computing: The Infinite Pigeonhole Principle and Countable Choice",
   arXiv:2603.04006, https://arxiv.org/abs/2603.04006, DOI: https://doi.org/10.4204/EPTCS.441.1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Cslib.Logics.Propositional.NaturalDeduction.Basic
public import Mathlib.Computability.Ackermann
public import Mathlib.Data.Stream.Defs
public import Mathlib.Logic.Equiv.Defs

import Cslib.Logics.Propositional.NaturalDeduction.Lemmas
import Mathlib.Data.Stream.Init
import Mathlib.Tactic.Linarith

/-!
# Streams and Patterns of Corecursion (Sections 2–3)

Formalization of Sections 2 (`streamsRocq`, `main.tex:486-652`) and 3 (`patternsofcorec`,
`main.tex:654-945`) of Zena M. Ariola, Paul Downen, and Hugo Herbelin,
*"Proving and Computing: The Infinite Pigeonhole Principle and Countable Choice"*
(`arXiv:2603.04006`).

## Main definitions

- `streamEquivOmegaSequence`: canonical equivalence `Stream' α ≃ Cslib.ωSequence α`.
- `zeroes`, `always`, `repeatStream`, `countUp`, `countDown`, `countDown'`, `maps`, `append`,
  `append'`, `z`, `z'`, `takeStrict`: Section 2–3 stream constructions on `Mathlib`'s `Stream'`.
- `coiter`: stream coiteration (`Stream'.corec`).
- `corecM`: minimal corecursion (apomorphism) with early termination via `Stream' Y ⊕ X`.
- `peirceImpSumDerivation`: natural deduction derivation of `{¬S → X} ⊢ S ∨ X` from Peirce's
  law in `Cslib.Logic.PL.NaturalDeduction`.
- `ContTy`, `callcc`, `throw`, `corecC`, `countDown1`: classical continuation types, Peirce's
  law in `Type`, and classical corecursion.

## Main results

- `head_corecM`, `tail_corecM`, `corecM_unique`, `corecM_inr`: coalgebraic characterization
  and universal property of minimal corecursion.
- `countDown_eq_countDown'`, `countDownCorecM_eq_countDown`, `append'_eq_append`,
  `takeStrict_eq_take`: extensional equivalences among Section 2–3 stream definitions.
- `coiter_get_mem_range_base` and `corecM_escapes_range_base`: mathematical content of Remark 1
  (`main.tex:932-945`), separating `coiter` (even with classical `next`) from `corecM`/`corecC`.
-/

public section

namespace Papers.arxiv_2603_04006

universe u v w

/-! ### Section 2: Streams and Basic Examples -/

/-- Canonical equivalence between Mathlib's `Stream' α` and Cslib's `Cslib.ωSequence α`. -/
@[expose, simps]
def streamEquivOmegaSequence (α : Type u) : Stream' α ≃ Cslib.ωSequence α where
  toFun s := ⟨s⟩
  invFun s := s.get
  left_inv _ := rfl
  right_inv _ := rfl

/-- The infinite stream of zeroes (`main.tex:512`). -/
def zeroes : Stream' ℕ := Stream'.const 0

/-- The constant stream always returning `x` (`main.tex:523`). -/
def always {X : Type u} (x : X) : Stream' X := Stream'.const x

/-- The stream obtained by repeatedly applying `f` to `x` (`repeat` in `main.tex:530`). -/
def repeatStream {X : Type u} (f : X → X) (x : X) : Stream' X := Stream'.iterate f x

/-- The stream counting up from `n`: `n, n + 1, n + 2, ...` (`main.tex:545`). -/
def countUp (n : ℕ) : Stream' ℕ := Stream'.iterate (· + 1) n

/-- The stream counting down from `n` to `0`, then staying at `0` (`main.tex:546-548`). -/
def countDown (n : ℕ) : Stream' ℕ := fun k ↦ n - k

/-- Stream `z n` from the Intermezzo (`main.tex:570`), using Mathlib's `ack`. -/
def z (n : ℕ) : Stream' ℕ
  | 0 => n
  | _ + 1 => ack 4 4

/-- Stream `z' n` from the Intermezzo (`main.tex:646-648`), applying `ack` at every head. -/
def z' (n : ℕ) : Stream' ℕ := fun k ↦ ack (n - k) (n - k)

/-- Strict `take` with a dedicated `n = 1` case avoiding forcing the tail (`main.tex:629-634`). -/
def takeStrict {α : Type u} : ℕ → Stream' α → List α
  | 0, _ => []
  | 1, s => [s.head]
  | n + 2, s => s.head :: takeStrict (n + 1) s.tail

@[simp]
theorem get_zeroes (k : ℕ) : zeroes.get k = 0 := by
  simp [zeroes, Stream'.const, Stream'.get]

@[simp]
theorem get_always {X : Type u} (x : X) (k : ℕ) : (always x).get k = x := by
  simp [always, Stream'.const, Stream'.get]

@[simp]
theorem head_repeatStream {X : Type u} (f : X → X) (x : X) : (repeatStream f x).head = x := by
  simp [repeatStream, Stream'.head, Stream'.get, Stream'.iterate]

@[simp]
theorem tail_repeatStream {X : Type u} (f : X → X) (x : X) :
    (repeatStream f x).tail = repeatStream f (f x) := by
  exact Stream'.tail_iterate f x

/-- The `k`-th entry of `countUp n` is `n + k`. -/
@[simp]
theorem get_countUp (n k : ℕ) : (countUp n).get k = n + k := by
  induction k with
  | zero => simp [countUp, Stream'.get, Stream'.iterate]
  | succ k ih =>
    have hstep : (countUp n).get (k + 1) = (countUp n).get k + 1 := rfl
    omega

/-- The head of `countUp n` is `n`. -/
theorem head_countUp (n : ℕ) : (countUp n).head = n := by
  simp [Stream'.head]

/-- The tail of `countUp n` is `countUp (n + 1)`. -/
@[simp]
theorem tail_countUp (n : ℕ) : (countUp n).tail = countUp (n + 1) := by
  apply Stream'.ext
  intro k
  rw [Stream'.get_tail, get_countUp, get_countUp]
  omega

/-- The `k`-th entry of `countDown n` is `n - k`. -/
@[simp]
theorem get_countDown (n k : ℕ) : (countDown n).get k = n - k := by
  simp [countDown, Stream'.get]

/-- The head of `countDown n` is `n`. -/
theorem head_countDown (n : ℕ) : (countDown n).head = n := by
  simp [Stream'.head]

/-- The tail of `countDown n` is `zeroes` when `n = 0`, and `countDown (n - 1)` otherwise. -/
theorem tail_countDown (n : ℕ) :
    (countDown n).tail = if n == 0 then zeroes else countDown (n - 1) := by
  apply Stream'.ext
  intro k
  rw [Stream'.get_tail, get_countDown]
  cases n with
  | zero =>
    simp
  | succ m =>
    simp only [beq_iff_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, get_countDown]
    omega

/-- `takeStrict` is extensionally equal to `Stream'.take` (`main.tex:629-634`). -/
theorem takeStrict_eq_take {α : Type u} :
    ∀ (n : ℕ) (s : Stream' α), takeStrict n s = s.take n
  | 0, _ => by simp [takeStrict, Stream'.take]
  | 1, s => by simp [takeStrict, Stream'.take]
  | n + 2, s => by
    simp only [takeStrict, Stream'.take]
    exact congrArg (s.head :: ·) (takeStrict_eq_take (n + 1) s.tail)

/-! ### Section 3: Coiteration and Minimal Corecursion -/

/-- Stream coiteration (anamorphism), directly reusing `Stream'.corec` (`main.tex:672-675`). -/
abbrev coiter {X : Type u} {Y : Type v} (base : X → Y) (next : X → X) : X → Stream' Y :=
  Stream'.corec base next

@[simp]
theorem head_coiter {X : Type u} {Y : Type v} (base : X → Y) (next : X → X) (s : X) :
    (coiter base next s).head = base s := by
  simp [coiter, Stream'.corec, Stream'.head, Stream'.get, Stream'.map, Stream'.iterate]

@[simp]
theorem tail_coiter {X : Type u} {Y : Type v} (base : X → Y) (next : X → X) (s : X) :
    (coiter base next s).tail = coiter base next (next s) := by
  simpa [coiter, Stream'.corec] using
    (Stream'.tail_map base (Stream'.iterate next s)).trans
      (congrArg (Stream'.map base) (Stream'.tail_iterate next s))

/-- Mapping a function over a stream via coiteration (`main.tex:692`). -/
def maps {X : Type u} {Y : Type v} (f : X → Y) (xs : Stream' X) : Stream' Y :=
  coiter (fun s ↦ f s.head) Stream'.tail xs

/-- `countDown'` defined via coiteration (`main.tex:702`). -/
def countDown' (n : ℕ) : Stream' ℕ :=
  coiter id (fun x ↦ if x == 0 then 0 else x - 1) n

theorem always_eq_coiter {X : Type u} (x : X) :
    always x = coiter id id x := by
  apply Stream'.ext
  intro k
  induction k with
  | zero =>
    change (always x).head = (coiter id id x).head
    simp
  | succ k ih =>
    rw [Stream'.get_succ, Stream'.get_succ, tail_coiter]
    have htail : (always x).tail = always x := by
      apply Stream'.ext; intro j; simp [Stream'.get_tail]
    rw [htail]
    exact ih

theorem countUp_eq_coiter (n : ℕ) :
    countUp n = coiter id (· + 1) n := by
  apply Stream'.ext
  intro k
  induction k generalizing n with
  | zero =>
    change (countUp n).head = (coiter id (· + 1) n).head
    simp
  | succ k ih =>
    rw [Stream'.get_succ, tail_countUp, Stream'.get_succ, tail_coiter]
    exact ih (n + 1)

theorem maps_eq_map {X : Type u} {Y : Type v} (f : X → Y) (xs : Stream' X) :
    maps f xs = xs.map f := by
  apply Stream'.ext
  intro k
  induction k generalizing xs with
  | zero =>
    change (maps f xs).head = (xs.map f).head
    simp [maps]
  | succ k ih =>
    rw [Stream'.get_succ, Stream'.get_succ]
    change (coiter (fun s ↦ f s.head) Stream'.tail xs).tail.get k = (xs.map f).tail.get k
    rw [tail_coiter, Stream'.tail_map]
    exact ih xs.tail

/-- Extensional equivalence of `countDown` and `countDown'` (`main.tex:705-707`). -/
theorem countDown_eq_countDown' (n : ℕ) : countDown n = countDown' n := by
  apply Stream'.ext
  intro k
  induction k generalizing n with
  | zero =>
    change (countDown n).head = (countDown' n).head
    simp [countDown']
  | succ k ih =>
    rw [Stream'.get_succ, tail_countDown, Stream'.get_succ, countDown', tail_coiter]
    cases n with
    | zero =>
      simp only [beq_self_eq_true, ↓reduceIte]
      have h0 : countDown 0 = zeroes := by
        apply Stream'.ext
        intro j
        simp
      rw [← h0]
      exact ih 0
    | succ m =>
      have hne : ((m + 1 == 0) : Bool) = false := rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
      exact ih m

/-- Minimal corecursion (apomorphism) on streams (`main.tex:726-732`): at each step, `next s`
either terminates corecursion by returning a pre-built tail stream `Sum.inl s₀`, or continues
from a new state `Sum.inr x`. -/
def corecM {X : Type u} {Y : Type v} (base : X → Y) (next : X → Stream' Y ⊕ X) :
    X → Stream' Y
  | s, 0 => base s
  | s, n + 1 =>
    match next s with
    | Sum.inl s₀ => s₀.get n
    | Sum.inr x => corecM base next x n

@[simp]
theorem head_corecM {X : Type u} {Y : Type v} (base : X → Y) (next : X → Stream' Y ⊕ X) (s : X) :
    (corecM base next s).head = base s := by
  simp [corecM, Stream'.head, Stream'.get]

@[simp]
theorem tail_corecM {X : Type u} {Y : Type v} (base : X → Y) (next : X → Stream' Y ⊕ X) (s : X) :
    (corecM base next s).tail =
      match next s with
      | Sum.inl s₀ => s₀
      | Sum.inr x => corecM base next x := by
  apply Stream'.ext
  intro n
  rw [Stream'.get_tail]
  change corecM base next s (n + 1) = _
  cases h : next s <;> simp [corecM, h, Stream'.get]

/-- Universal property (uniqueness) of minimal corecursion `corecM`. -/
theorem corecM_unique {X : Type u} {Y : Type v} (base : X → Y) (next : X → Stream' Y ⊕ X)
    (f : X → Stream' Y) (hHead : ∀ s, (f s).head = base s)
    (hTail : ∀ s, (f s).tail = Sum.elim id f (next s)) :
    f = corecM base next := by
  funext s
  apply Stream'.ext
  intro n
  induction n generalizing s with
  | zero =>
    change (f s).head = (corecM base next s).head
    rw [hHead s, head_corecM]
  | succ n ih =>
    rw [Stream'.get_succ, hTail s, Stream'.get_succ, tail_corecM]
    cases h : next s with
    | inl s₀ => rfl
    | inr x => exact ih x

/-- Coiteration is the special case of minimal corecursion that never terminates early. -/
theorem corecM_inr {X : Type u} {Y : Type v} (base : X → Y) (next : X → X) :
    corecM base (fun s ↦ Sum.inr (next s)) = coiter base next := by
  symm
  apply corecM_unique
  · intro s; exact head_coiter base next s
  · intro s; exact tail_coiter base next s

/-- `countDown` formulated via minimal corecursion (`main.tex:739-743`). -/
def countDownCorecM (n : ℕ) : Stream' ℕ :=
  corecM id (fun x ↦ if x == 0 then Sum.inl zeroes else Sum.inr (x - 1)) n

/-- `countDownCorecM` agrees extensionally with `countDown`. -/
theorem countDownCorecM_eq_countDown (n : ℕ) : countDownCorecM n = countDown n := by
  have h : countDown = countDownCorecM := by
    apply corecM_unique
    · intro s; exact head_countDown s
    · intro s
      rw [tail_countDown]
      cases s <;> simp
  exact (congrFun h n).symm

/-- Direct list-to-stream `append` (`main.tex:751-759`). -/
@[expose]
def append {X : Type u} : List X → Stream' X → Stream' X
  | [], xs => xs
  | x :: y, xs => Stream'.cons x (append y xs)

/-- List-to-stream `append'` defined via minimal corecursion (`main.tex:766-769`). -/
def append' {X : Type u} (l : List X) (xs : Stream' X) : Stream' X :=
  corecM
    (fun m ↦ match m with | [] => xs.head | x :: _ => x)
    (fun m ↦ match m with | [] => Sum.inl xs.tail | _ :: y => Sum.inr y)
    l

theorem append_eq_appendStream' {X : Type u} (l : List X) (xs : Stream' X) :
    append l xs = Stream'.appendStream' l xs := by
  induction l with
  | nil => simp [append, Stream'.appendStream']
  | cons x y ih => simp [append, Stream'.appendStream', ih]

/-- `append'` via minimal corecursion equals `append` (`main.tex:762-770`). -/
theorem append'_eq_append {X : Type u} (l : List X) (xs : Stream' X) :
    append' l xs = append l xs := by
  have h : (fun m : List X ↦ append m xs) = fun m ↦ append' m xs := by
    apply corecM_unique
    · intro m
      cases m with
      | nil => simp [append]
      | cons x y => simp [append]
    · intro m
      cases m with
      | nil => simp [append]
      | cons x y => simp [append, Stream'.tail_cons]
  exact (congrFun h l).symm

/-! ### Section 3: Classical Corecursion and Peirce's Law -/

section NaturalDeduction

open Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction Cslib.Logic.PL.NaturalDeduction.Derivation
open Cslib.Logic.PL.Proposition

/-- Formal natural deduction proof of `¬S → X ⊢ S ∨ X` from Peirce's law
`(¬(S ∨ X) → S ∨ X) → S ∨ X`, directly matching the derivation tree in `main.tex:798-826`. -/
def peirceImpSumDerivation {Atom : Type u} [DecidableEq Atom]
    (S X : Proposition Atom) :
    Derivation (Peirce Atom) {imp (neg S) X} (or S X) :=
  let hPeirce :
      Derivation (Peirce Atom) {imp (neg S) X} (imp (imp (neg (or S X)) (or S X)) (or S X)) :=
    ax (mem_peirce (or S X) falsum)
  let Γ₁ : Ctx Atom := insert (neg (or S X)) {imp (neg S) X}
  let Γ₂ : Ctx Atom := insert S Γ₁
  let hNotOr : Derivation (Peirce Atom) Γ₂ (neg (or S X)) :=
    ass (A := neg (or S X)) (by simp [Γ₂, Γ₁])
  let hS : Derivation (Peirce Atom) Γ₂ S :=
    ass (A := S) (by simp [Γ₂])
  let hNotS : Derivation (Peirce Atom) Γ₁ (neg S) :=
    impI Γ₁ (impE hNotOr (orI₁ hS))
  let hImp : Derivation (Peirce Atom) Γ₁ (imp (neg S) X) :=
    ass (A := imp (neg S) X) (by simp [Γ₁])
  let hX : Derivation (Peirce Atom) Γ₁ X := impE hImp hNotS
  let hOr : Derivation (Peirce Atom) Γ₁ (or S X) := orI₂ hX
  impE hPeirce (impI {imp (neg S) X} hOr)

/-- Derivability statement corresponding to `peirceImpSumDerivation` (`main.tex:799`). -/
theorem peirce_derivable_imp_sum {Atom : Type u} [DecidableEq Atom]
    (S X : Proposition Atom) :
    Cslib.Logic.InferenceSystem.DerivableIn (ND (Peirce Atom))
      ((⟨{imp (neg S) X}, or S X⟩ : Sequent (Atom := Atom))) :=
  ⟨peirceImpSumDerivation S X⟩

end NaturalDeduction

/-- Continuation type `cont A := A → PEmpty` (`main.tex:863`), universe-polymorphic. -/
abbrev ContTy (α : Type u) : Type u := α → PEmpty.{u + 1}

/-- Type-level Peirce's law / `callcc : (cont A → A) → A` (`main.tex:864`), proved in Lean 4
under standard Lean axioms (`Classical.choice`). -/
noncomputable def callcc {α : Type u} (f : ContTy α → α) : α := by
  classical
  by_cases h : Nonempty α
  · exact Classical.choice h
  · exact f fun a ↦ (h ⟨a⟩).elim

/-- Throwing a value to a continuation `throw : cont A → A → B` (`main.tex:865`). -/
def throw {α : Type u} {β : Type v} (k : ContTy α) (a : α) : β :=
  PEmpty.elim (k a)

/-- Curry-Howard / `callcc` proof term for `(¬S → X) → S ⊕ X` (`main.tex:828-857`). -/
noncomputable def peirceContSum {S : Type u} {X : Type v} (next : ContTy S → X) : S ⊕ X :=
  callcc fun disjret ↦ Sum.inr (next fun ret ↦ PEmpty.elim (disjret (Sum.inl ret)))

/-- Classical corecursor `corecC` defined from `corecM` and `callcc` (`main.tex:866-868`). -/
noncomputable def corecC {X : Type u} {Y : Type v}
    (base : X → Y) (next : X → ContTy (Stream' Y) → X) : X → Stream' Y :=
  corecM base fun s ↦ callcc fun disjret ↦
    Sum.inr (next s fun ret ↦ PEmpty.elim (disjret (Sum.inl ret)))

@[simp]
theorem head_corecC {X : Type u} {Y : Type v}
    (base : X → Y) (next : X → ContTy (Stream' Y) → X) (s : X) :
    (corecC base next s).head = base s := by
  simp [corecC]

/-- Alternative `countDown1` typed via `corecC` (`main.tex:920-925`). Its operational behavior
under delimited control is proved in `Control.lean`. -/
noncomputable def countDown1 (n : ℕ) : Stream' ℕ :=
  corecC id (fun x k ↦ if x == 0 then throw k zeroes else x - 1) n

@[simp]
theorem head_countDown1 (n : ℕ) : (countDown1 n).head = n := by
  simp [countDown1]

/-! ### Remark 1: Expressiveness Barrier Between `coiter` and `corecM`/`corecC` -/

/-- **Remark 1 (range barrier for coiteration, `main.tex:932-945`)**: for any `base : X → Y`
and any state transition `next : X → X` (even one defined using `callcc : ContTy X → X`),
every element of `coiter base next s` lies in `Set.range base`. -/
theorem coiter_get_mem_range_base {X : Type u} {Y : Type v}
    (base : X → Y) (next : X → X) (s : X) (k : ℕ) :
    (coiter base next s).get k ∈ Set.range base :=
  ⟨Stream'.iterate next s k, rfl⟩

/-- **Remark 1 (separation witness)**: with `base : Unit → Bool := fun _ ↦ false`, no coiteration
`coiter base next ()` can ever emit `true`, whereas `corecM` (and operationally `corecC`, see
`Control.lean`) exits to `Stream'.const true` and emits `true` at index `1`. -/
theorem corecM_escapes_range_base :
    (∀ (next : Unit → Unit) (k : ℕ), (coiter (fun _ ↦ false) next ()).get k = false) ∧
    (corecM (fun _ : Unit ↦ false) (fun _ ↦ Sum.inl (Stream'.const true)) ()).get 1 = true := by
  constructor
  · intro next k
    rcases coiter_get_mem_range_base (fun _ : Unit ↦ false) next () k with ⟨⟨⟩, hk⟩
    exact hk.symm
  · simp [corecM, Stream'.get, Stream'.const]

end Papers.arxiv_2603_04006
