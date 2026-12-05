module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Kovalyov, "A natural
   axiomatization of Büchi Arithmetic", arXiv:2605.28408, https://arxiv.org/abs/2605.28408v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28408.ModelTheory
public import PaperLib.ModelTheory.Buchi.Automata

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Finite Automata, Base-$k$ Recognizability, and the Run Formula $W_{A, q_1}$

This module formalizes finite automata (`FiniteAutomaton`), deterministic finite automata (`DFA`
and `FiniteAutomaton.IsDFA`), base-$k$ word expansions (`isKExpansion`), Büchi languages
(`buchiLang`), $k$-recognizability (`isKRecognizable`), the standard operations on finite automata
(product `faProd`, projection `faProj` and trailing-zero-padded projection `faProjPad`, padding
`faPad`, complement `faCompl`, and determinization `faDet`) together with their formal language
identities, and the $\Delta_0$-formula `wFormula` ($W_{A, q_1}(\vec{x}, d)$) encoding runs of a
finite automaton in $\mathcal{L}_{\mathsf{BA}}$ along with its semantic predicate `mWRun` and base
characterization `mWRun_one_iff` at $d = \underline{1}$.

## Main declarations

- `FiniteAutomaton`, `FiniteAutomaton.toNFA`, `FiniteAutomaton.accepts`, `FiniteAutomaton.IsDFA`,
  `DFA.toFA`, `DFA.toFA_accepts`, `isLangRecognizable`, `isLangRecognizable_iff_isRegular`.
- `isKExpansion`, `isKExpansion_iff_evalTupleWord_eq`, `buchiLang`, `buchiLang_eq_buchiLanguage`,
  `isKRecognizable`, `isKRecognizable_iff_isPRecognizable`.
- `faProd`, `faProd_accepts`, `faProj`, `faProj_accepts`, `faPad`, `faPad_accepts`,
  `faPad_accepts_eq_zipWith`, `faCompl`, `faCompl_accepts_of_dfa`, `faDet`, `accepts_faDet`,
  `faProjPad`, `faDet_faProjPad_toFA`, `faProjPad_accepts_buchiLanguage`.
- `bdExLtN`, `isDelta0_bdExLtN`, `realize_bdExLtN`, `wFormula`, `isDelta0_wFormula`, `wFormulaApp`,
  `isDelta0_wFormulaApp`, `mWRun`, `realize_wFormula`, `realize_wFormulaApp`, `mWRun_one_iff`.

## Source correspondence

- `paper__1_.tex`: Section 2 (Preliminaries on finite automata,
  DFAs, $k$-expansions, $k$-recognizability, and automaton operations) and Section 3 (definition of
  the $\Delta_0$-formula $W_{A, q_1}(\vec{x}, d)$).

## Formalization Notes

None in the definitions and results formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2605_28408

open FirstOrder FirstOrder.Language Structure BoundedFormula

/-! ### 1. Finite Automata, Deterministic Finite Automata, and Base-$k$ Recognizability -/

section FiniteAutomata

/-- A finite automaton `A = (Σ, Q, q₀, F, Δ)` over alphabet `α` and state space `Q` with
transition relation `step`, initial state `start`, and accepting states `accept`. -/
structure FiniteAutomaton (α : Type*) (Q : Type*) where
  /-- Transition relation `step q a` giving the set of states reachable from `q` on symbol `a`. -/
  step : Q → α → Set Q
  /-- Initial state `q₀`. -/
  start : Q
  /-- Set of accepting states `F`. -/
  accept : Set Q

namespace FiniteAutomaton

variable {α Q : Type*}

/-- Two finite automata with the same alphabet and state space coincide iff their transition
relations, initial states, and accepting sets are equal. -/
@[ext]
theorem ext {A₁ A₂ : FiniteAutomaton α Q} (hstep : A₁.step = A₂.step)
    (hstart : A₁.start = A₂.start) (haccept : A₁.accept = A₂.accept) : A₁ = A₂ := by
  cases A₁; cases A₂; cases hstep; cases hstart; cases haccept; rfl

/-- Converts a `FiniteAutomaton` into a Mathlib `NFA` with singleton initial state `{A.start}`. -/
def toNFA (A : FiniteAutomaton α Q) : NFA α Q where
  step := A.step
  start := {A.start}
  accept := A.accept

/-- Definitional unfolding of `FiniteAutomaton.toNFA`. -/
theorem toNFA_def (A : FiniteAutomaton α Q) :
    A.toNFA = ⟨A.step, {A.start}, A.accept⟩ := rfl

@[simp, grind =] theorem toNFA_step (A : FiniteAutomaton α Q) : A.toNFA.step = A.step := rfl
@[simp, grind =] theorem toNFA_start (A : FiniteAutomaton α Q) : A.toNFA.start = {A.start} := rfl
@[simp, grind =] theorem toNFA_accept (A : FiniteAutomaton α Q) : A.toNFA.accept = A.accept := rfl

/-- The language `L(A)` recognized by a finite automaton `A`. -/
def accepts (A : FiniteAutomaton α Q) : Language α :=
  A.toNFA.accepts

/-- Definitional unfolding of `FiniteAutomaton.accepts`. -/
theorem accepts_def (A : FiniteAutomaton α Q) : A.accepts = A.toNFA.accepts := rfl

/-- Membership characterization for `FiniteAutomaton.accepts`. -/
theorem mem_accepts_iff (A : FiniteAutomaton α Q) (w : List α) :
    w ∈ A.accepts ↔ ∃ q ∈ A.accept, q ∈ A.toNFA.evalFrom {A.start} w := Iff.rfl

/-- Path characterization for `FiniteAutomaton.accepts`. -/
theorem mem_accepts_iff_path (A : FiniteAutomaton α Q) (w : List α) :
    w ∈ A.accepts ↔ ∃ q ∈ A.accept, Nonempty (A.toNFA.Path A.start q w) := by
  rw [mem_accepts_iff]
  simp only [NFA.mem_evalFrom_iff_nonempty_path]

/-- A finite automaton `A` is deterministic (`IsDFA`) when its transition relation is a total
function `Q × α → Q`. -/
def IsDFA (A : FiniteAutomaton α Q) : Prop :=
  ∀ q : Q, ∀ a : α, ∃! q' : Q, q' ∈ A.step q a

/-- Definitional unfolding of `FiniteAutomaton.IsDFA`. -/
theorem isDFA_def (A : FiniteAutomaton α Q) :
    A.IsDFA = (∀ q : Q, ∀ a : α, ∃! q' : Q, q' ∈ A.step q a) := rfl

/-- Equivalence characterization of `FiniteAutomaton.IsDFA`. -/
theorem isDFA_iff (A : FiniteAutomaton α Q) :
    A.IsDFA ↔ ∀ q : Q, ∀ a : α, ∃! q' : Q, q' ∈ A.step q a := Iff.rfl

end FiniteAutomaton

/-- Embeds a Mathlib `DFA α Q` into `FiniteAutomaton α Q` with singleton transitions
`{M.step q a}`. -/
def DFA.toFA {α Q : Type*} (M : DFA α Q) : FiniteAutomaton α Q where
  step q a := {M.step q a}
  start := M.start
  accept := M.accept

/-- Definitional unfolding of `DFA.toFA`. -/
theorem dfa_toFA_def {α Q : Type*} (M : DFA α Q) :
    DFA.toFA M = ⟨fun q a ↦ {M.step q a}, M.start, M.accept⟩ := rfl

@[simp, grind =] theorem dfa_toFA_toNFA {α Q : Type*} (M : DFA α Q) :
    (DFA.toFA M).toNFA = M.toNFA := rfl

/-- Every `DFA` embedded as a `FiniteAutomaton` satisfies `FiniteAutomaton.IsDFA`. -/
theorem dfa_toFA_isDFA {α Q : Type*} (M : DFA α Q) : (DFA.toFA M).IsDFA :=
  fun q a ↦ ⟨M.step q a, rfl, fun _ h ↦ h⟩

/-- The `FiniteAutomaton` embedding of a `DFA` recognizes the same language as `M`. -/
@[simp, grind =]
theorem dfa_toFA_accepts {α Q : Type*} (M : DFA α Q) :
    (DFA.toFA M).accepts = M.accepts := by
  rw [FiniteAutomaton.accepts_def, dfa_toFA_toNFA, DFA.toNFA_correct]

end FiniteAutomata

section Recognizability

/-- A language `L : Language α` is recognizable if there is a finite-state `FiniteAutomaton`
accepting `L`. -/
def isLangRecognizable {α : Type*} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (A : FiniteAutomaton α Q), A.accepts = L

/-- Definitional unfolding of `isLangRecognizable`. -/
theorem isLangRecognizable_def {α : Type*} (L : Language α) :
    isLangRecognizable L =
      (∃ (Q : Type) (_ : Fintype Q) (A : FiniteAutomaton α Q), A.accepts = L) := rfl

/-- A word `w : List (Fin m → Fin k)` is a base-`k` expansion of `xs : Fin m → ℕ` if
`∑ i < w.length, (w[i] j).val * k ^ i = xs j` for every coordinate `j`. -/
def isKExpansion (k m : ℕ) (w : List (Fin m → Fin k)) (xs : Fin m → ℕ) : Prop :=
  ∀ j : Fin m, ∑ i : Fin w.length, (w[i] j).val * k ^ i.val = xs j

/-- Definitional unfolding of `isKExpansion`. -/
theorem isKExpansion_def (k m : ℕ) (w : List (Fin m → Fin k)) (xs : Fin m → ℕ) :
    isKExpansion k m w xs =
      (∀ j : Fin m, ∑ i : Fin w.length, (w[i] j).val * k ^ i.val = xs j) := rfl

private lemma sum_fin_eq_evalTupleWord (k m : ℕ) (w : List (Fin m → Fin k)) (j : Fin m) :
    ∑ i : Fin w.length, (w[i] j).val * k ^ i.val = Nat.evalTupleWord k w j := by
  induction w with
  | nil => simp
  | cons a u ih =>
    change ∑ i : Fin (u.length + 1), ((a :: u)[i.1] j).val * k ^ i.1 = _
    rw [Fin.sum_univ_succ, Nat.evalTupleWord_cons, ← ih]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, List.getElem_cons_succ]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ', Nat.mul_left_comm]; rfl

/-- A word `w` is a base-`k` expansion of `xs` iff `Nat.evalTupleWord k w = xs`. -/
@[simp, grind =]
theorem isKExpansion_iff_evalTupleWord_eq (k m : ℕ) (w : List (Fin m → Fin k))
    (xs : Fin m → ℕ) :
    isKExpansion k m w xs ↔ Nat.evalTupleWord k w = xs := by
  rw [isKExpansion_def, funext_iff]
  refine forall_congr' fun j ↦ ?_
  rw [sum_fin_eq_evalTupleWord]

/-- The language `[S]_k` consisting of all base-`k` expansions of tuples in
`S : Set (Fin m → ℕ)`. -/
def buchiLang (k m : ℕ) (S : Set (Fin m → ℕ)) : Language (Fin m → Fin k) :=
  {w | ∃ xs ∈ S, isKExpansion k m w xs}

/-- Definitional unfolding of `buchiLang`. -/
theorem buchiLang_def (k m : ℕ) (S : Set (Fin m → ℕ)) :
    buchiLang k m S = {w | ∃ xs ∈ S, isKExpansion k m w xs} := rfl

/-- `buchiLang k m S` coincides with `Nat.buchiLanguage k S`. -/
theorem buchiLang_eq_buchiLanguage (k m : ℕ) (S : Set (Fin m → ℕ)) :
    buchiLang k m S = Nat.buchiLanguage k S := by
  ext w
  rw [buchiLang_def, Nat.mem_buchiLanguage_iff]
  simp only [isKExpansion_iff_evalTupleWord_eq]
  exact ⟨fun ⟨_, hxs, heq⟩ ↦ heq ▸ hxs, fun hw ↦ ⟨Nat.evalTupleWord k w, hw, rfl⟩⟩

@[simp, grind =] theorem mem_buchiLang_iff (k m : ℕ) (S : Set (Fin m → ℕ))
    (w : List (Fin m → Fin k)) :
    w ∈ buchiLang k m S ↔ Nat.evalTupleWord k w ∈ S := by
  rw [buchiLang_eq_buchiLanguage, Nat.mem_buchiLanguage_iff]

/-- A relation `S : Set (Fin m → ℕ)` is `k`-recognizable if `buchiLang k m S` is recognized by a
finite-state automaton. -/
def isKRecognizable (k m : ℕ) (S : Set (Fin m → ℕ)) : Prop :=
  isLangRecognizable (buchiLang k m S)

/-- Definitional unfolding of `isKRecognizable`. -/
theorem isKRecognizable_def (k m : ℕ) (S : Set (Fin m → ℕ)) :
    isKRecognizable k m S = isLangRecognizable (buchiLang k m S) := rfl

end Recognizability

/-! ### 2. Automaton Constructions and Formal Language Identities -/

section AutomatonConstructions

variable {α Q Q' : Type*}

/-- Synchronous product `A × A'` of two finite automata over the same alphabet `α`. -/
def faProd (A : FiniteAutomaton α Q) (A' : FiniteAutomaton α Q') :
    FiniteAutomaton α (Q × Q') where
  step p a := A.step p.1 a ×ˢ A'.step p.2 a
  start := (A.start, A'.start)
  accept := A.accept ×ˢ A'.accept

/-- Definitional unfolding of `faProd`. -/
theorem faProd_def (A : FiniteAutomaton α Q) (A' : FiniteAutomaton α Q') :
    faProd A A' =
      ⟨fun p a ↦ A.step p.1 a ×ˢ A'.step p.2 a, (A.start, A'.start), A.accept ×ˢ A'.accept⟩ := rfl

/-- Evaluation of `faProd A A'` decomposes as the Cartesian product of evaluations of `A` and
`A'`. -/
theorem faProd_evalFrom (A : FiniteAutomaton α Q) (A' : FiniteAutomaton α Q')
    (S : Set Q) (S' : Set Q') (w : List α) :
    (faProd A A').toNFA.evalFrom (S ×ˢ S') w =
      A.toNFA.evalFrom S w ×ˢ A'.toNFA.evalFrom S' w := by
  induction w generalizing S S' with
  | nil => simp
  | cons a w ih =>
    have hstep : (faProd A A').toNFA.stepSet (S ×ˢ S') a =
        A.toNFA.stepSet S a ×ˢ A'.toNFA.stepSet S' a := by
      ext ⟨r₁, r₂⟩
      simp only [NFA.mem_stepSet, FiniteAutomaton.toNFA_step, faProd_def, Set.mem_prod,
        Prod.exists]
      exact ⟨fun ⟨q, q', ⟨hq, hq'⟩, hr₁, hr₂⟩ ↦ ⟨⟨q, hq, hr₁⟩, ⟨q', hq', hr₂⟩⟩,
        fun ⟨⟨q, hq, hr₁⟩, ⟨q', hq', hr₂⟩⟩ ↦ ⟨q, q', ⟨hq, hq'⟩, hr₁, hr₂⟩⟩
    rw [NFA.evalFrom_cons, hstep, ih, NFA.evalFrom_cons, NFA.evalFrom_cons]

/-- `L(A × A') = L(A) ∩ L(A')`. -/
theorem faProd_accepts (A : FiniteAutomaton α Q) (A' : FiniteAutomaton α Q') :
    (faProd A A').accepts = A.accepts ⊓ A'.accepts := by
  ext w
  rw [FiniteAutomaton.accepts_def, NFA.mem_accepts, FiniteAutomaton.toNFA_start,
    FiniteAutomaton.toNFA_accept]
  have hstart : ({(A.start, A'.start)} : Set (Q × Q')) = {A.start} ×ˢ {A'.start} := by
    ext ⟨q, q'⟩; simp
  change (∃ p ∈ A.accept ×ˢ A'.accept, p ∈ (faProd A A').toNFA.evalFrom {(A.start, A'.start)} w)
    ↔ w ∈ A.accepts ∧ w ∈ A'.accepts
  rw [hstart, faProd_evalFrom]
  exact ⟨fun ⟨⟨q, q'⟩, ⟨ha, ha'⟩, ⟨he, he'⟩⟩ ↦ ⟨⟨q, ha, he⟩, ⟨q', ha', he'⟩⟩,
    fun ⟨⟨q, ha, he⟩, ⟨q', ha', he'⟩⟩ ↦ ⟨(q, q'), ⟨ha, ha'⟩, ⟨he, he'⟩⟩⟩

@[simp, grind =] theorem mem_faProd_accepts_iff (A : FiniteAutomaton α Q)
    (A' : FiniteAutomaton α Q') (w : List α) :
    w ∈ (faProd A A').accepts ↔ w ∈ A.accepts ∧ w ∈ A'.accepts := by
  rw [faProd_accepts, Language.mem_inf]

/-- The product of two deterministic finite automata is deterministic. -/
theorem faProd_isDFA {A : FiniteAutomaton α Q} {A' : FiniteAutomaton α Q'}
    (hA : A.IsDFA) (hA' : A'.IsDFA) : (faProd A A').IsDFA := by
  intro p a
  obtain ⟨q₁, hq₁, hq₁u⟩ := hA p.1 a
  obtain ⟨q₂, hq₂, hq₂u⟩ := hA' p.2 a
  exact ⟨(q₁, q₂), ⟨hq₁, hq₂⟩, fun r hr ↦ Prod.ext (hq₁u r.1 hr.1) (hq₂u r.2 hr.2)⟩

/-- Projection `pr(A)` obtained from `A` over `Fin (m + 1) → Fin k` by removing the last digit
`Fin.last m` from each transition label. -/
def faProj {k m : ℕ} {Q : Type*}
    (A : FiniteAutomaton (Fin (m + 1) → Fin k) Q) :
    FiniteAutomaton (Fin m → Fin k) Q where
  step q a := ⋃ b : Fin k, A.step q (Fin.snoc a b)
  start := A.start
  accept := A.accept

/-- Definitional unfolding of `faProj`. -/
theorem faProj_def {k m : ℕ} {Q : Type*}
    (A : FiniteAutomaton (Fin (m + 1) → Fin k) Q) :
    faProj A = ⟨fun q a ↦ ⋃ b : Fin k, A.step q (Fin.snoc a b), A.start, A.accept⟩ := rfl

/-- Reachability characterization for `faProj A`. -/
theorem faProj_evalFrom_singleton {k m : ℕ} {Q : Type*}
    (A : FiniteAutomaton (Fin (m + 1) → Fin k) Q)
    (q q' : Q) (u : List (Fin m → Fin k)) :
    q' ∈ (faProj A).toNFA.evalFrom {q} u ↔
      ∃ w : List (Fin (m + 1) → Fin k), w.map Fin.init = u ∧ q' ∈ A.toNFA.evalFrom {q} w := by
  induction u generalizing q with
  | nil =>
    simp only [NFA.evalFrom_nil, Set.mem_singleton_iff, List.map_eq_nil_iff]
    exact ⟨by rintro rfl; exact ⟨[], rfl, rfl⟩, by rintro ⟨_, rfl, h⟩; exact h⟩
  | cons a u ih =>
    rw [NFA.evalFrom_cons, NFA.stepSet_singleton, FiniteAutomaton.toNFA_step, faProj_def,
      NFA.mem_evalFrom_iff_exists]
    constructor
    · rintro ⟨s, hs, hs'⟩
      simp only [Set.mem_iUnion] at hs
      obtain ⟨b, hb⟩ := hs
      obtain ⟨w, hw, hw'⟩ := (ih s).mp hs'
      refine ⟨Fin.snoc a b :: w, by simp [hw], ?_⟩
      rw [NFA.evalFrom_cons, NFA.stepSet_singleton, FiniteAutomaton.toNFA_step,
        NFA.mem_evalFrom_iff_exists]
      exact ⟨s, hb, hw'⟩
    · rintro ⟨w, hw, hreach⟩
      rcases w with _ | ⟨a', w⟩
      · simp at hw
      · simp only [List.map_cons, List.cons.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        rw [NFA.evalFrom_cons, NFA.stepSet_singleton, FiniteAutomaton.toNFA_step,
          NFA.mem_evalFrom_iff_exists] at hreach
        obtain ⟨s, hs, hs'⟩ := hreach
        refine ⟨s, Set.mem_iUnion.mpr ⟨a' (Fin.last m), ?_⟩, (ih s).mpr ⟨w, rfl, hs'⟩⟩
        simpa [Fin.snoc_init_self] using hs

/-- `L(pr(A)) = {u | ∃ w ∈ L(A), u = pr(w)}`. -/
theorem faProj_accepts {k m : ℕ} {Q : Type*}
    (A : FiniteAutomaton (Fin (m + 1) → Fin k) Q) :
    (faProj A).accepts = {u | ∃ w ∈ A.accepts, u = w.map Fin.init} := by
  ext u
  change (∃ q ∈ A.accept, q ∈ (faProj A).toNFA.evalFrom {A.start} u) ↔
    ∃ w ∈ A.accepts, u = w.map Fin.init
  constructor
  · rintro ⟨q, hq, hreach⟩
    obtain ⟨w, rfl, hw⟩ := (faProj_evalFrom_singleton A A.start q u).mp hreach
    exact ⟨w, ⟨q, hq, hw⟩, rfl⟩
  · rintro ⟨w, ⟨q, hq, hw⟩, rfl⟩
    exact ⟨q, hq, (faProj_evalFrom_singleton A A.start q (w.map Fin.init)).mpr ⟨w, rfl, hw⟩⟩

/-- Membership characterization for `(faProj A).accepts`. -/
theorem mem_faProj_accepts_iff {k m : ℕ} {Q : Type*}
    (A : FiniteAutomaton (Fin (m + 1) → Fin k) Q) (u : List (Fin m → Fin k)) :
    u ∈ (faProj A).accepts ↔ ∃ w ∈ A.accepts, u = w.map Fin.init := by
  rw [faProj_accepts]; rfl

/-- Trailing-zero-padded projection of `A` from `Fin (m + 1) → Fin k` to `Fin m → Fin k`, whose
accepting states can reach `A.accept` along words of `(0, ..., 0, b)` symbols. -/
def faProjPad {k m : ℕ} {Q : Type*}
    (A : FiniteAutomaton (Fin (m + 1) → Fin k) Q) :
    FiniteAutomaton (Fin m → Fin k) Q where
  step q a := ⋃ b : Fin k, A.step q (Fin.snoc a b)
  start := A.start
  accept := {q | ∃ d : List (Fin k), ∃ q' ∈ A.accept,
    q' ∈ A.toNFA.evalFrom {q} (d.map fun b ↦ Fin.snoc (fun _ ↦ ⟨0, b.pos⟩) b)}

/-- Definitional unfolding of `faProjPad`. -/
theorem faProjPad_def {k m : ℕ} {Q : Type*}
    (A : FiniteAutomaton (Fin (m + 1) → Fin k) Q) :
    faProjPad A =
      ⟨fun q a ↦ ⋃ b : Fin k, A.step q (Fin.snoc a b), A.start,
        {q | ∃ d : List (Fin k), ∃ q' ∈ A.accept,
          q' ∈ A.toNFA.evalFrom {q} (d.map fun b ↦ Fin.snoc (fun _ ↦ ⟨0, b.pos⟩) b)}⟩ := rfl

/-- Characterization of `(faProjPad A).accept` using `Fin.snoc 0` when `[NeZero k]`. -/
theorem mem_faProjPad_accept_iff {k m : ℕ} [NeZero k] {Q : Type*}
    (A : FiniteAutomaton (Fin (m + 1) → Fin k) Q) (q : Q) :
    q ∈ (faProjPad A).accept ↔
      ∃ d : List (Fin k), ∃ q' ∈ A.accept,
        q' ∈ A.toNFA.evalFrom {q} (d.map (Fin.snoc (α := fun _ ↦ Fin k) 0)) := by
  have hz : (fun b : Fin k ↦ Fin.snoc (fun _ : Fin m ↦ (⟨0, b.pos⟩ : Fin k)) b) =
      Fin.snoc (α := fun _ ↦ Fin k) (0 : Fin m → Fin k) := by
    funext b i; rfl
  change (∃ d : List (Fin k), ∃ q' ∈ A.accept,
    q' ∈ A.toNFA.evalFrom {q} (d.map fun b ↦ Fin.snoc (fun _ ↦ ⟨0, b.pos⟩) b)) ↔ _
  rw [hz]

/-- Padding `A^{+n}` of `A` from `Fin m → Fin k` to `Fin (m + n) → Fin k`, ignoring the last `n`
coordinates on each transition. -/
def faPad {k m : ℕ} {Q : Type*}
    (A : FiniteAutomaton (Fin m → Fin k) Q) (n : ℕ) :
    FiniteAutomaton (Fin (m + n) → Fin k) Q where
  step q c := A.step q (fun i ↦ c (Fin.castAdd n i))
  start := A.start
  accept := A.accept

/-- Definitional unfolding of `faPad`. -/
theorem faPad_def {k m : ℕ} {Q : Type*}
    (A : FiniteAutomaton (Fin m → Fin k) Q) (n : ℕ) :
    faPad A n =
      ⟨fun q c ↦ A.step q (fun i ↦ c (Fin.castAdd n i)), A.start, A.accept⟩ := rfl

/-- Evaluation of `faPad A n` projects onto the first `m` coordinates. -/
theorem faPad_evalFrom {k m : ℕ} {Q : Type*}
    (A : FiniteAutomaton (Fin m → Fin k) Q) (n : ℕ)
    (S : Set Q) (w : List (Fin (m + n) → Fin k)) :
    (faPad A n).toNFA.evalFrom S w =
      A.toNFA.evalFrom S (w.map fun c i ↦ c (Fin.castAdd n i)) := by
  induction w generalizing S with
  | nil => simp
  | cons c w ih =>
    have hstep : (faPad A n).toNFA.stepSet S c =
        A.toNFA.stepSet S (fun i ↦ c (Fin.castAdd n i)) := rfl
    rw [NFA.evalFrom_cons, hstep, ih, List.map_cons, NFA.evalFrom_cons]

/-- `faPad A n` accepts a word iff its first `m` coordinates form a word in `L(A)`. -/
theorem faPad_accepts {k m : ℕ} {Q : Type*}
    (A : FiniteAutomaton (Fin m → Fin k) Q) (n : ℕ) :
    (faPad A n).accepts =
      {w | w.map (fun c i ↦ c (Fin.castAdd n i)) ∈ A.accepts} := by
  ext w
  change (∃ q ∈ A.accept, q ∈ (faPad A n).toNFA.evalFrom {A.start} w) ↔
    w.map (fun c i ↦ c (Fin.castAdd n i)) ∈ A.accepts
  rw [faPad_evalFrom]; rfl

@[simp, grind =] theorem mem_faPad_accepts_iff {k m : ℕ} {Q : Type*}
    (A : FiniteAutomaton (Fin m → Fin k) Q) (n : ℕ) (w : List (Fin (m + n) → Fin k)) :
    w ∈ (faPad A n).accepts ↔ w.map (fun c i ↦ c (Fin.castAdd n i)) ∈ A.accepts := by
  rw [faPad_accepts]; rfl

/-- Synchronous product characterization `L(A^{+n}) = L(A) × (Σ_k^n)^*`. -/
theorem faPad_accepts_eq_zipWith {k m : ℕ} {Q : Type*}
    (A : FiniteAutomaton (Fin m → Fin k) Q) (n : ℕ) :
    (faPad A n).accepts =
      {w | ∃ u ∈ A.accepts, ∃ v : List (Fin n → Fin k),
        u.length = v.length ∧ w = List.zipWith Fin.append u v} := by
  ext w
  change w ∈ (faPad A n).accepts ↔
    ∃ u ∈ A.accepts, ∃ v : List (Fin n → Fin k),
      u.length = v.length ∧ w = List.zipWith Fin.append u v
  rw [mem_faPad_accepts_iff]
  constructor
  · intro hw
    refine ⟨w.map (fun c i ↦ c (Fin.castAdd n i)), hw,
      w.map (fun c j ↦ c (Fin.natAdd m j)), by simp, ?_⟩
    clear hw
    induction w with
    | nil => rfl
    | cons c w ih =>
      simp only [List.map_cons, List.zipWith_cons_cons, List.cons.injEq]
      refine ⟨?_, ih⟩
      funext r
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
      · simp
      · simp
  · rintro ⟨u, hu, v, hlen, rfl⟩
    have hmap : (List.zipWith Fin.append u v).map (fun c i ↦ c (Fin.castAdd n i)) = u := by
      clear hu
      induction u generalizing v with
      | nil => simp
      | cons a u ih =>
        rcases v with _ | ⟨b, v⟩
        · simp at hlen
        · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          simp only [List.zipWith_cons_cons, List.map_cons, List.cons.injEq]
          refine ⟨?_, ih v hlen⟩
          funext i; simp
    rwa [hmap]

/-- Padding preserves determinism (`FiniteAutomaton.IsDFA`). -/
theorem faPad_isDFA {k m : ℕ} {Q : Type*}
    {A : FiniteAutomaton (Fin m → Fin k) Q} (hA : A.IsDFA) (n : ℕ) :
    (faPad A n).IsDFA :=
  fun q c ↦ hA q (fun i ↦ c (Fin.castAdd n i))

/-- Complement automaton `overline{A}` obtained by complementing the set of accepting states. -/
def faCompl (A : FiniteAutomaton α Q) : FiniteAutomaton α Q where
  step := A.step
  start := A.start
  accept := A.acceptᶜ

/-- Definitional unfolding of `faCompl`. -/
theorem faCompl_def (A : FiniteAutomaton α Q) :
    faCompl A = ⟨A.step, A.start, A.acceptᶜ⟩ := rfl

/-- Evaluation of `faCompl A` coincides with evaluation of `A`. -/
theorem faCompl_evalFrom (A : FiniteAutomaton α Q) (S : Set Q) (w : List α) :
    (faCompl A).toNFA.evalFrom S w = A.toNFA.evalFrom S w := by
  induction w generalizing S with
  | nil => rfl
  | cons a w ih =>
    have hstep : (faCompl A).toNFA.stepSet S a = A.toNFA.stepSet S a := rfl
    rw [NFA.evalFrom_cons, hstep, ih, NFA.evalFrom_cons]

private lemma isDFA_evalFrom_singleton {A : FiniteAutomaton α Q} (hA : A.IsDFA)
    (q : Q) (w : List α) : ∃ q' : Q, A.toNFA.evalFrom {q} w = {q'} := by
  induction w generalizing q with
  | nil => exact ⟨q, rfl⟩
  | cons a w ih =>
    obtain ⟨q₁, hq₁, hq₁u⟩ := hA q a
    have hstep : A.toNFA.stepSet {q} a = {q₁} := by
      rw [NFA.stepSet_singleton, FiniteAutomaton.toNFA_step]
      ext s; exact ⟨fun hs ↦ hq₁u s hs, fun hs ↦ hs ▸ hq₁⟩
    rw [NFA.evalFrom_cons, hstep]
    exact ih q₁

/-- If `A` is a DFA, then `L(overline{A}) = L(A)ᶜ`. -/
theorem faCompl_accepts_of_dfa {A : FiniteAutomaton α Q} (hA : A.IsDFA) :
    (faCompl A).accepts = A.acceptsᶜ := by
  ext w
  obtain ⟨q', hq'⟩ := isDFA_evalFrom_singleton hA A.start w
  change (∃ q ∈ A.acceptᶜ, q ∈ (faCompl A).toNFA.evalFrom {A.start} w) ↔
    ¬ (∃ r ∈ A.accept, r ∈ A.toNFA.evalFrom {A.start} w)
  simp only [faCompl_evalFrom, hq', Set.mem_singleton_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩ ⟨r, hr, hrq⟩; subst hrq; exact hq hr
  · intro hnot; refine ⟨q', fun hmem ↦ hnot ⟨q', hmem, rfl⟩, rfl⟩

/-- `faCompl` commutes with embedding a Mathlib `DFA`. -/
theorem faCompl_toFA_eq (M : DFA α Q) :
    faCompl (DFA.toFA M) = DFA.toFA Mᶜ := rfl

/-- Complementing the `FiniteAutomaton` embedding of a `DFA` complements its language. -/
theorem faCompl_toFA_accepts (M : DFA α Q) :
    (faCompl (DFA.toFA M)).accepts = (DFA.toFA M).acceptsᶜ :=
  faCompl_accepts_of_dfa (dfa_toFA_isDFA M)

/-- Subset-construction determinization `det(A)` of a `FiniteAutomaton` via `NFA.toDFA`. -/
def faDet (A : FiniteAutomaton α Q) : DFA α (Set Q) :=
  A.toNFA.toDFA

/-- Definitional unfolding of `faDet`. -/
theorem faDet_def (A : FiniteAutomaton α Q) : faDet A = A.toNFA.toDFA := rfl

@[simp, grind =] theorem faDet_start (A : FiniteAutomaton α Q) :
    (faDet A).start = {A.start} := rfl

@[simp, grind =] theorem faDet_step (A : FiniteAutomaton α Q) (H : Set Q) (a : α) :
    (faDet A).step H a = ⋃ q ∈ H, A.step q a := rfl

theorem faDet_accept (A : FiniteAutomaton α Q) :
    (faDet A).accept = {H | ∃ q ∈ H, q ∈ A.accept} := rfl

@[simp, grind =] theorem faDet_evalFrom (A : FiniteAutomaton α Q) (H : Set Q) (w : List α) :
    (faDet A).evalFrom H w = A.toNFA.evalFrom H w := rfl

/-- `L(det(A)) = L(A)`. -/
@[simp, grind =]
theorem accepts_faDet (A : FiniteAutomaton α Q) : (faDet A).accepts = A.accepts :=
  NFA.toDFA_correct

/-- A language is recognizable by a finite automaton iff it is regular (`Language.IsRegular`). -/
theorem isLangRecognizable_iff_isRegular (L : Language α) :
    isLangRecognizable L ↔ L.IsRegular := by
  constructor
  · rintro ⟨Q, _, A, rfl⟩
    exact Language.isRegular_iff.mpr ⟨Set Q, inferInstance, faDet A, accepts_faDet A⟩
  · rintro ⟨Q, _, M, rfl⟩
    exact ⟨Q, inferInstance, DFA.toFA M, dfa_toFA_accepts M⟩

/-- `S` is `k`-recognizable in the paper's FA sense iff `Nat.IsPRecognizable k S`. -/
theorem isKRecognizable_iff_isPRecognizable (k m : ℕ) (S : Set (Fin m → ℕ)) :
    isKRecognizable k m S ↔ Nat.IsPRecognizable k S := by
  rw [isKRecognizable_def, isLangRecognizable_iff_isRegular, buchiLang_eq_buchiLanguage,
    Nat.isPRecognizable_iff]

/-- Exact equality `faDet (faProjPad (DFA.toFA M)) = M.projectLast`. -/
theorem faDet_faProjPad_toFA {k m : ℕ} (M : DFA (Fin (m + 1) → Fin k) Q) :
    faDet (faProjPad (DFA.toFA M)) = M.projectLast := by
  refine DFA.ext ?_ rfl ?_
  · funext H a; ext s
    simp only [faDet_step, faProjPad_def, dfa_toFA_def, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun ⟨q, hq, b, hsb⟩ ↦ Set.mem_iUnion₂.mpr ⟨q, hq, b, hsb.symm⟩,
      fun hs ↦ by rcases Set.mem_iUnion₂.mp hs with ⟨q, hq, b, hsb⟩; exact ⟨q, hq, b, hsb.symm⟩⟩
  · ext H
    simp only [faDet_accept, faProjPad_def, dfa_toFA_toNFA, DFA.toNFA_evalFrom_match,
      Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨q, hqH, d, q', hq'acc, hq'eq⟩
      exact ⟨q, hqH, d, hq'eq ▸ hq'acc⟩
    · rintro ⟨q, hqH, d, hd⟩
      exact ⟨q, hqH, d, _, hd, rfl⟩

private lemma evalTupleWord_zipWith_snoc_append {k m : ℕ} [NeZero k]
    (u : List (Fin m → Fin k)) (ys d : List (Fin k)) (hlen : ys.length = u.length) :
    Nat.evalTupleWord k
        (List.zipWith Fin.snoc u ys ++
          d.map fun b ↦ Fin.snoc (fun _ ↦ ⟨0, b.pos⟩) b) =
      Fin.snoc (Nat.evalTupleWord k u) (Nat.evalDigitsWord k (ys ++ d)) := by
  let snoc : (Fin m → Fin k) → Fin k → Fin (m + 1) → Fin k := fun a b ↦ Fin.snoc a b
  have hzip_init : ∀ (u' : List (Fin m → Fin k)) (ys' : List (Fin k)),
      ys'.length = u'.length →
      ∀ i : Fin m, (List.zipWith snoc u' ys').map (· i.castSucc) = u'.map (· i) := by
    intro u' ys' hl i
    induction u' generalizing ys' with
    | nil => simp
    | cons a u' ih =>
      rcases ys' with _ | ⟨b, ys'⟩
      · simp at hl
      · simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
        simp [snoc, Fin.snoc_castSucc, ih ys' hl]
  have hzip_last : ∀ (u' : List (Fin m → Fin k)) (ys' : List (Fin k)),
      ys'.length = u'.length →
      (List.zipWith snoc u' ys').map (· (Fin.last m)) = ys' := by
    intro u' ys' hl
    induction u' generalizing ys' with
    | nil => rcases ys' with _ | _ <;> simp_all
    | cons a u' ih =>
      rcases ys' with _ | ⟨b, ys'⟩
      · simp at hl
      · simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
        simp [snoc, Fin.snoc_last, ih ys' hl]
  funext j
  cases j using Fin.lastCases with
  | last =>
    have hd : (d.map fun b ↦
        (Fin.snoc (fun _ : Fin m ↦ (⟨0, b.pos⟩ : Fin k)) b : Fin (m + 1) → Fin k)).map
        (· (Fin.last m)) = d := by
      simp [Function.comp_def]
    rw [Fin.snoc_last, Nat.evalTupleWord_def, List.map_append]
    change Nat.evalDigitsWord k ((List.zipWith snoc u ys).map (· (Fin.last m)) ++ _) = _
    rw [hzip_last u ys hlen, hd]
  | cast i =>
    have hd : (d.map fun b ↦
        (Fin.snoc (fun _ : Fin m ↦ (⟨0, b.pos⟩ : Fin k)) b : Fin (m + 1) → Fin k)).map
        (· i.castSucc) = List.replicate d.length (0 : Fin k) := by
      induction d with
      | nil => rfl
      | cons b d ih => simp only [List.map_cons, Fin.snoc_castSucc, ih]; rfl
    rw [Fin.snoc_castSucc, Nat.evalTupleWord_def, List.map_append]
    change Nat.evalDigitsWord k ((List.zipWith snoc u ys).map (· i.castSucc) ++ _) = _
    rw [hzip_init u ys hlen i, hd, Nat.evalDigitsWord_append_replicate_zero]; rfl

/-- Acceptance characterization for `faProjPad A`. -/
theorem mem_faProjPad_accepts_iff {k m : ℕ} {Q : Type*}
    (A : FiniteAutomaton (Fin (m + 1) → Fin k) Q) (u : List (Fin m → Fin k)) :
    u ∈ (faProjPad A).accepts ↔
      ∃ (ys d : List (Fin k)), ys.length = u.length ∧
        List.zipWith Fin.snoc u ys ++
          (d.map fun b ↦ Fin.snoc (fun _ ↦ ⟨0, b.pos⟩) b) ∈ A.accepts := by
  let snoc : (Fin m → Fin k) → Fin k → Fin (m + 1) → Fin k := fun a b ↦ Fin.snoc a b
  have heval_step : (faProjPad A).toNFA.evalFrom {A.start} u =
      (faProj A).toNFA.evalFrom {A.start} u := by
    clear * -
    have : ∀ S, (faProjPad A).toNFA.evalFrom S u = (faProj A).toNFA.evalFrom S u := by
      intro S
      induction u generalizing S with
      | nil => rfl
      | cons a u ih => exact ih _
    exact this {A.start}
  have hzip_map : ∀ (w : List (Fin (m + 1) → Fin k)),
      List.zipWith snoc (w.map Fin.init) (w.map (· (Fin.last m))) = w := by
    intro w
    induction w with
    | nil => rfl
    | cons a w ih => simp [snoc, Fin.snoc_init_self, ih]
  have hmap_zip : ∀ (u' : List (Fin m → Fin k)) (ys : List (Fin k)),
      ys.length = u'.length → (List.zipWith snoc u' ys).map Fin.init = u' := by
    intro u' ys hl
    induction u' generalizing ys with
    | nil => simp
    | cons a u' ih =>
      rcases ys with _ | ⟨b, ys⟩
      · simp at hl
      · simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
        simp [snoc, Fin.init_snoc, ih ys hl]
  have hstart : (faProjPad A).start = A.start := rfl
  rw [FiniteAutomaton.mem_accepts_iff, hstart, heval_step]
  simp only [faProjPad_def, Set.mem_ofPred_eq, faProj_evalFrom_singleton]
  constructor
  · rintro ⟨q, ⟨d, q', hq', hreach⟩, w, rfl, hw⟩
    refine ⟨w.map (· (Fin.last m)), d, by simp, q', hq', ?_⟩
    change q' ∈ A.toNFA.evalFrom {A.start} (List.zipWith snoc (w.map Fin.init) _ ++ _)
    rw [hzip_map, NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
    exact ⟨q, hw, hreach⟩
  · rintro ⟨ys, d, hlen, q', hq', hreach⟩
    change q' ∈ A.toNFA.evalFrom {A.start}
      (List.zipWith snoc u ys ++ d.map fun b ↦ Fin.snoc (fun _ ↦ ⟨0, b.pos⟩) b) at hreach
    rw [NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists] at hreach
    obtain ⟨q, hq, hq'reach⟩ := hreach
    exact ⟨q, ⟨d, q', hq', hq'reach⟩, List.zipWith snoc u ys, hmap_zip u ys hlen, hq⟩

/-- Under `2 ≤ k`, `faProjPad A` recognizes the existential projection of `S` whenever `A`
recognizes `Nat.buchiLanguage k S`. -/
theorem faProjPad_accepts_buchiLanguage {k m : ℕ} (hk : 2 ≤ k)
    (A : FiniteAutomaton (Fin (m + 1) → Fin k) Q) (S : Set (Fin (m + 1) → ℕ))
    (hA : A.accepts = Nat.buchiLanguage k S) :
    (faProjPad A).accepts =
      Nat.buchiLanguage k {x : Fin m → ℕ | ∃ y : ℕ, Fin.snoc x y ∈ S} := by
  let _ : NeZero k := ⟨by omega⟩
  ext u
  rw [mem_faProjPad_accepts_iff, Nat.mem_buchiLanguage_iff]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ys, d, hlen, hacc⟩
    rw [hA, Nat.mem_buchiLanguage_iff, evalTupleWord_zipWith_snoc_append u ys d hlen] at hacc
    exact ⟨Nat.evalDigitsWord k (ys ++ d), hacc⟩
  · rintro ⟨y, hy⟩
    have hk1 : 1 < k := lt_of_lt_of_le (by decide) hk
    have hlt : y < k ^ (u.length + (Nat.digits k y).length) :=
      (Nat.lt_base_pow_length_digits (m := y) hk1).trans_le
        (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))
    obtain ⟨v, hvlen, hveq⟩ := Nat.exists_evalDigitsWord_eq_of_lt_pow hk hlt
    refine ⟨v.take u.length, v.drop u.length, by simp [hvlen], ?_⟩
    rw [hA, Nat.mem_buchiLanguage_iff,
      evalTupleWord_zipWith_snoc_append u _ _ (by simp [hvlen]), List.take_append_drop, hveq]
    exact hy

end AutomatonConstructions

/-! ### 3. Bounded Existential Block `bdExLtN` and Run Formula `W_{A, q_1}` -/

section RunFormula

/-- Block of `r` strict bounded existential quantifiers `∃ w₀ < t, ..., ∃ w_{r-1} < t, φ`. -/
def bdExLtN {α : Type*} :
    ∀ {n : ℕ} (r : ℕ), L_BA.Term (α ⊕ Fin n) →
      L_BA.BoundedFormula α (n + r) → L_BA.BoundedFormula α n
  | _, 0, _, φ => φ
  | n, r + 1, t, φ =>
    bdExLt' t (bdExLtN r (liftTerm t) (φ.castLE (Nat.add_right_comm n 1 r).symm.le))

@[simp, grind =] theorem bdExLtN_zero {α : Type*} {n : ℕ} (t : L_BA.Term (α ⊕ Fin n))
    (φ : L_BA.BoundedFormula α (n + 0)) : bdExLtN 0 t φ = φ := rfl

@[simp, grind =] theorem bdExLtN_succ {α : Type*} {n r : ℕ} (t : L_BA.Term (α ⊕ Fin n))
    (φ : L_BA.BoundedFormula α (n + (r + 1))) :
    bdExLtN (r + 1) t φ =
      bdExLt' t (bdExLtN r (liftTerm t) (φ.castLE (Nat.add_right_comm n 1 r).symm.le)) := rfl

/-- `IsDelta0` is preserved by `BoundedFormula.castLE` between equal arities. -/
theorem isDelta0_castLE_of_eq {α : Type*} {m n : ℕ} {φ : L_BA.BoundedFormula α m}
    (hφ : IsDelta0 φ) (h : m = n) (h' : m ≤ n) : IsDelta0 (φ.castLE h') :=
  BoundedFormula.IsOrderDelta0.castLE_of_eq hφ h h'

/-- `bdExLtN` preserves `IsDelta0`. -/
theorem isDelta0_bdExLtN {α : Type*} :
    ∀ {n : ℕ} (r : ℕ) (t : L_BA.Term (α ⊕ Fin n)) {φ : L_BA.BoundedFormula α (n + r)},
      IsDelta0 φ → IsDelta0 (bdExLtN r t φ)
  | _, 0, _, _, hφ => hφ
  | n, r + 1, t, _, hφ =>
    isDelta0_bdExLt' t
      (isDelta0_bdExLtN r (liftTerm t)
        (isDelta0_castLE_of_eq hφ (Nat.add_right_comm n 1 r).symm _))

private lemma fin_append_snoc_cast {M : Type*} {n r : ℕ} (xs : Fin n → M) (y : M)
    (ws : Fin r → M) :
    (Fin.append (Fin.snoc xs y) ws) ∘ Fin.cast (Nat.add_right_comm n 1 r).symm =
      Fin.append xs (Fin.cons y ws) :=
  (Fin.append_right_cons xs y ws).symm

/-- Realization of `bdExLtN r t φ`. -/
@[simp, grind =]
theorem realize_bdExLtN {M : Type*} [L_BA.Structure M] {α : Type*} :
    ∀ {n : ℕ} (r : ℕ) (t : L_BA.Term (α ⊕ Fin n)) (φ : L_BA.BoundedFormula α (n + r))
      (v : α → M) (xs : Fin n → M),
      (bdExLtN r t φ).Realize v xs ↔
        ∃ ws : Fin r → M, (∀ i : Fin r, mLt M (ws i) (t.realize (Sum.elim v xs))) ∧
          φ.Realize v (Fin.append xs ws)
  | _, 0, _, φ, v, xs => by
    simp only [bdExLtN_zero]
    have happ : ∀ ws : Fin 0 → M, Fin.append xs ws = xs := fun ws ↦
      funext fun i ↦ by
        change Fin.append xs ws (Fin.castAdd 0 ⟨i.1, i.isLt⟩) = xs i
        rw [Fin.append_left]
        exact congrArg xs (Fin.ext rfl)
    exact ⟨fun h ↦ ⟨finZeroElim, fun i ↦ i.elim0, by rwa [happ]⟩,
      fun ⟨ws, _, h⟩ ↦ by rwa [happ] at h⟩
  | n, r + 1, t, φ, v, xs => by
    rw [bdExLtN_succ, realize_bdExLt'_mLt]
    simp only [realize_bdExLtN r (liftTerm t), realize_liftTerm]
    have hcast : ∀ y (ws : Fin r → M),
        (φ.castLE (Nat.add_right_comm n 1 r).symm.le).Realize v
            (Fin.append (Fin.snoc xs y) ws) ↔
          φ.Realize v (Fin.append xs (Fin.cons y ws)) := by
      intro y ws
      rw [BoundedFormula.realize_castLE_of_eq (Nat.add_right_comm n 1 r).symm,
        fin_append_snoc_cast]
    constructor
    · rintro ⟨y, hy, ws, hws, hφ⟩
      refine ⟨Fin.cons y ws, fun i ↦ Fin.cases hy hws i, (hcast y ws).mp hφ⟩
    · rintro ⟨ws, hws, hφ⟩
      refine ⟨ws 0, hws 0, Fin.tail ws, fun j ↦ hws j.succ, (hcast (ws 0) (Fin.tail ws)).mpr ?_⟩
      simpa [Fin.cons_self_tail] using hφ

/-- The $\Delta_0$-formula `W_{A, q₁}(x₁, ..., xₘ, d)` expressing that finite automaton `A` admits
an accepting run of length `log_k d` ending in state `q₁` on the base-`k` digits below `d` of
`x₁, ..., xₘ`. Bound variable `Fin.castSucc i` represents `x_i`, and `Fin.last m` represents
`d`. -/
noncomputable def wFormula (k m : ℕ) {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin m → Fin k) Q) (q₁ : Q) :
    L_BA.BoundedFormula Empty (m + 1) :=
  let r := Fintype.card Q
  let e := Fintype.equivFin Q
  let t_d : L_BA.Term (Empty ⊕ Fin (m + 1 + r)) := &(Fin.castAdd r (Fin.last m))
  let t_d' : L_BA.Term (Empty ⊕ Fin (m + 1 + r + 1)) := &(Fin.last (m + 1 + r))
  let row1 : L_BA.BoundedFormula Empty (m + 1 + r) :=
    BoundedFormula.bdAllLe t_d
      (pkFormula t_d' ⟹
        BoundedFormula.iSup fun q : Q ↦
          digitEq &(Fin.natAdd (m + 1) (e q)).castSucc t_d' 1 ⊓
            BoundedFormula.iInf fun q' : {q' : Q // q' ≠ q} ↦
              digitEq &(Fin.natAdd (m + 1) (e q'.1)).castSucc t_d' 0)
  let row2 : L_BA.BoundedFormula Empty (m + 1 + r) :=
    digitEq &(Fin.natAdd (m + 1) (e A.start)) termOne 1 ⊓
      digitEq &(Fin.natAdd (m + 1) (e q₁)) t_d 1
  let row3 : L_BA.BoundedFormula Empty (m + 1 + r) :=
    bdAllLt' t_d
      (pkFormula t_d' ⟹
        BoundedFormula.iInf fun q : Q ↦
          digitEq &(Fin.natAdd (m + 1) (e q)).castSucc t_d' 1 ⟹
            BoundedFormula.iSup
              fun tr : {p : (Fin m → Fin k) × Q // p.2 ∈ A.step q p.1} ↦
                digitEq &(Fin.natAdd (m + 1) (e tr.1.2)).castSucc (termMulNat k t_d') 1 ⊓
                  BoundedFormula.iInf fun i : Fin m ↦
                    digitEq &(Fin.castAdd r (Fin.castSucc i)).castSucc t_d'
                      (tr.1.1 i).val)
  pkFormula &(Fin.last m) ⊓
    bdExLtN r (termMulNat k &(Fin.last m)) (row1 ⊓ row2 ⊓ row3)

/-- Definitional unfolding of `wFormula`. -/
theorem wFormula_def (k m : ℕ) {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin m → Fin k) Q) (q₁ : Q) :
    wFormula k m A q₁ =
      let r := Fintype.card Q
      let e := Fintype.equivFin Q
      let t_d : L_BA.Term (Empty ⊕ Fin (m + 1 + r)) := &(Fin.castAdd r (Fin.last m))
      let t_d' : L_BA.Term (Empty ⊕ Fin (m + 1 + r + 1)) := &(Fin.last (m + 1 + r))
      let row1 := BoundedFormula.bdAllLe t_d
        (pkFormula t_d' ⟹
          BoundedFormula.iSup fun q : Q ↦
            digitEq &(Fin.natAdd (m + 1) (e q)).castSucc t_d' 1 ⊓
              BoundedFormula.iInf fun q' : {q' : Q // q' ≠ q} ↦
                digitEq &(Fin.natAdd (m + 1) (e q'.1)).castSucc t_d' 0)
      let row2 := digitEq &(Fin.natAdd (m + 1) (e A.start)) termOne 1 ⊓
        digitEq &(Fin.natAdd (m + 1) (e q₁)) t_d 1
      let row3 := bdAllLt' t_d
        (pkFormula t_d' ⟹
          BoundedFormula.iInf fun q : Q ↦
            digitEq &(Fin.natAdd (m + 1) (e q)).castSucc t_d' 1 ⟹
              BoundedFormula.iSup
                fun tr : {p : (Fin m → Fin k) × Q // p.2 ∈ A.step q p.1} ↦
                  digitEq &(Fin.natAdd (m + 1) (e tr.1.2)).castSucc (termMulNat k t_d') 1 ⊓
                    BoundedFormula.iInf fun i : Fin m ↦
                      digitEq &(Fin.castAdd r (Fin.castSucc i)).castSucc t_d'
                        (tr.1.1 i).val)
      pkFormula &(Fin.last m) ⊓
        bdExLtN r (termMulNat k &(Fin.last m)) (row1 ⊓ row2 ⊓ row3) := rfl

/-- `wFormula k m A q₁` is syntactically a $\Delta_0$-formula. -/
theorem isDelta0_wFormula (k m : ℕ) {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin m → Fin k) Q) (q₁ : Q) :
    IsDelta0 (wFormula k m A q₁) := by
  rw [wFormula_def]
  refine isDelta0_inf (isDelta0_pkFormula _) (isDelta0_bdExLtN _ _ ?_)
  refine isDelta0_inf (isDelta0_inf ?_ ?_) ?_
  · exact isDelta0_bdAllLe _ (isDelta0_imp (isDelta0_pkFormula _) (isDelta0_iSup fun _ ↦
      isDelta0_inf (isDelta0_digitEq _ _ _) (isDelta0_iInf fun _ ↦ isDelta0_digitEq _ _ _)))
  · exact isDelta0_inf (isDelta0_digitEq _ _ _) (isDelta0_digitEq _ _ _)
  · exact isDelta0_bdAllLt' _ (isDelta0_imp (isDelta0_pkFormula _) (isDelta0_iInf fun _ ↦
      isDelta0_imp (isDelta0_digitEq _ _ _) (isDelta0_iSup fun _ ↦
        isDelta0_inf (isDelta0_digitEq _ _ _) (isDelta0_iInf fun _ ↦ isDelta0_digitEq _ _ _))))

/-- Substitutes terms `ts` for `x₁, ..., xₘ` and `t_d` for `d` in `wFormula k m A q₁`. -/
noncomputable def wFormulaApp (k : ℕ) {m n : ℕ} {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin m → Fin k) Q) (q₁ : Q)
    (ts : Fin m → L_BA.Term (Empty ⊕ Fin n)) (t_d : L_BA.Term (Empty ⊕ Fin n)) :
    L_BA.BoundedFormula Empty n :=
  (wFormula k m A q₁).substBound (Fin.snoc ts t_d)

/-- Definitional unfolding of `wFormulaApp`. -/
theorem wFormulaApp_def (k : ℕ) {m n : ℕ} {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin m → Fin k) Q) (q₁ : Q)
    (ts : Fin m → L_BA.Term (Empty ⊕ Fin n)) (t_d : L_BA.Term (Empty ⊕ Fin n)) :
    wFormulaApp k A q₁ ts t_d = (wFormula k m A q₁).substBound (Fin.snoc ts t_d) := rfl

/-- `wFormulaApp k A q₁ ts t_d` is a $\Delta_0$-formula. -/
theorem isDelta0_wFormulaApp (k : ℕ) {m n : ℕ} {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin m → Fin k) Q) (q₁ : Q)
    (ts : Fin m → L_BA.Term (Empty ⊕ Fin n)) (t_d : L_BA.Term (Empty ⊕ Fin n)) :
    IsDelta0 (wFormulaApp k A q₁ ts t_d) :=
  isDelta0_substBound (isDelta0_wFormula k m A q₁) (Fin.snoc ts t_d)

/-- Semantic predicate `W_{A, q₁}(xs, d)` in an `L_BA`-structure `M`. -/
def mWRun (k : ℕ) {m : ℕ} (M : Type*) [L_BA.Structure M] {Q : Type}
    (A : FiniteAutomaton (Fin m → Fin k) Q) (q₁ : Q) (xs : Fin m → M) (d : M) : Prop :=
  mPk M d ∧ ∃ w : Q → M,
    (∀ q : Q, mLt M (w q) (mMulNat M k d)) ∧
    (∀ d' : M, mLe M d' d → mPk M d' →
      ∃ q : Q, mDigitEq M (w q) d' 1 ∧ ∀ q' : Q, q' ≠ q → mDigitEq M (w q') d' 0) ∧
    mDigitEq M (w A.start) (mOne M) 1 ∧
    mDigitEq M (w q₁) d 1 ∧
    (∀ d' : M, mLt M d' d → mPk M d' → ∀ q : Q, mDigitEq M (w q) d' 1 →
      ∃ (a : Fin m → Fin k) (q' : Q), q' ∈ A.step q a ∧
        mDigitEq M (w q') (mMulNat M k d') 1 ∧
        ∀ i : Fin m, mDigitEq M (xs i) d' (a i).val)

/-- Definitional unfolding of `mWRun`. -/
theorem mWRun_def (k : ℕ) {m : ℕ} (M : Type*) [L_BA.Structure M] {Q : Type}
    (A : FiniteAutomaton (Fin m → Fin k) Q) (q₁ : Q) (xs : Fin m → M) (d : M) :
    mWRun k M A q₁ xs d =
      (mPk M d ∧ ∃ w : Q → M,
        (∀ q : Q, mLt M (w q) (mMulNat M k d)) ∧
        (∀ d' : M, mLe M d' d → mPk M d' →
          ∃ q : Q, mDigitEq M (w q) d' 1 ∧ ∀ q' : Q, q' ≠ q → mDigitEq M (w q') d' 0) ∧
        mDigitEq M (w A.start) (mOne M) 1 ∧
        mDigitEq M (w q₁) d 1 ∧
        (∀ d' : M, mLt M d' d → mPk M d' → ∀ q : Q, mDigitEq M (w q) d' 1 →
          ∃ (a : Fin m → Fin k) (q' : Q), q' ∈ A.step q a ∧
            mDigitEq M (w q') (mMulNat M k d') 1 ∧
            ∀ i : Fin m, mDigitEq M (xs i) d' (a i).val)) := rfl

private lemma fin_append_castAdd {M : Type*} {m r : ℕ} (u : Fin m → M) (v : Fin r → M)
    (i : Fin m) : Fin.append u v (Fin.castAdd r i) = u i := by
  simp [Fin.append, Fin.addCases, i.isLt]

private lemma fin_append_natAdd {M : Type*} {m r : ℕ} (u : Fin m → M) (v : Fin r → M)
    (j : Fin r) : Fin.append u v (Fin.natAdd m j) = v j := by
  simp [Fin.append, Fin.addCases]

/-- Realization of `wFormula k m A q₁` in any `L_BA`-structure `M` coincides with `mWRun`. -/
@[simp, grind =]
theorem realize_wFormula {M : Type*} [L_BA.Structure M] (k m : ℕ) {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin m → Fin k) Q) (q₁ : Q) (xs : Fin m → M) (d : M) :
    (wFormula k m A q₁).Realize Empty.elim (Fin.snoc xs d) ↔ mWRun k M A q₁ xs d := by
  rw [wFormula_def, mWRun_def]
  simp only [realize_inf, realize_pkFormula, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    Fin.snoc_last, realize_bdExLtN, realize_termMulNat]
  refine and_congr Iff.rfl ?_
  simp only [realize_bdAllLe_mLe, realize_bdAllLt'_mLt, realize_imp, realize_pkFormula,
    realize_iSup, realize_inf, realize_digitEq, realize_iInf, realize_termOne, realize_termMulNat,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, fin_append_castAdd,
    fin_append_natAdd, Subtype.forall, Subtype.exists, Prod.exists, exists_prop]
  constructor
  · rintro ⟨ws, hbd, ⟨hrow1, hstart, hq1⟩, hrow3⟩
    refine ⟨ws ∘ Fintype.equivFin Q, fun q ↦ hbd _, hrow1, hstart, hq1, hrow3⟩
  · rintro ⟨w, hbd, hrow1, hstart, hq1, hrow3⟩
    refine ⟨w ∘ (Fintype.equivFin Q).symm, fun i ↦ hbd _, ⟨?_, ?_, ?_⟩, ?_⟩
    · simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hrow1
    · simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hstart
    · simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hq1
    · simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hrow3

/-- Realization of `wFormula k m A q₁` at an arbitrary `Fin (m + 1) → M` tuple. -/
theorem realize_wFormula_vec {M : Type*} [L_BA.Structure M] (k m : ℕ) {Q : Type} [Fintype Q]
    (A : FiniteAutomaton (Fin m → Fin k) Q) (q₁ : Q) (xs : Fin (m + 1) → M) :
    (wFormula k m A q₁).Realize Empty.elim xs ↔ mWRun k M A q₁ (Fin.init xs) (xs (Fin.last m)) := by
  conv_lhs => rw [← Fin.snoc_init_self xs]
  exact realize_wFormula k m A q₁ (Fin.init xs) (xs (Fin.last m))

/-- Realization of `wFormulaApp k A q₁ ts t_d` coincides with `mWRun`. -/
@[simp, grind =]
theorem realize_wFormulaApp {M : Type*} [L_BA.Structure M] (k : ℕ) {m n : ℕ} {Q : Type}
    [Fintype Q] (A : FiniteAutomaton (Fin m → Fin k) Q) (q₁ : Q)
    (ts : Fin m → L_BA.Term (Empty ⊕ Fin n)) (t_d : L_BA.Term (Empty ⊕ Fin n))
    (ys : Fin n → M) :
    (wFormulaApp k A q₁ ts t_d).Realize Empty.elim ys ↔
      mWRun k M A q₁ (fun i ↦ (ts i).realize (Sum.elim Empty.elim ys))
        (t_d.realize (Sum.elim Empty.elim ys)) := by
  rw [wFormulaApp_def, realize_substBound]
  have hsnoc : (fun i : Fin (m + 1) ↦
      (Fin.snoc (α := fun _ ↦ L_BA.Term (Empty ⊕ Fin n)) ts t_d i).realize
        (Sum.elim Empty.elim ys)) =
      Fin.snoc (fun i ↦ (ts i).realize (Sum.elim Empty.elim ys))
        (t_d.realize (Sum.elim Empty.elim ys)) := by
    funext i; refine Fin.lastCases (by simp) (fun _ ↦ by simp) i
  rw [hsnoc, realize_wFormula]

end RunFormula

/-! ### 4. Base Characterization `mWRun` at `d = \underline{1}` -/

section BaseOneRun

private lemma mDigitEq_mOne_mOne {k : ℕ} (M : Type*) [L_BA.Structure M] [M ⊨ T_k_base k] :
    mDigitEq M (mOne M) (mOne M) 1 := by
  refine ⟨mPk_one k M, mZero M, mZero_lt_mOne k M, mZero M, mZero_le k M _, ?_, Or.inl rfl⟩
  rw [mZero_add k M, mMulNat_one k M, mAdd_zero k M]

private lemma mDigitEq_mZero_mOne {k : ℕ} (M : Type*) [L_BA.Structure M] [M ⊨ T_k_base k] :
    mDigitEq M (mZero M) (mOne M) 0 := by
  refine ⟨mPk_one k M, mZero M, mZero_lt_mOne k M, mZero M, mZero_le k M _, ?_, Or.inl rfl⟩
  rw [mMulNat_zero, mAdd_zero k M, mAdd_zero k M]

private lemma eq_mZero_of_mLt_mOne {k : ℕ} (M : Type*) [L_BA.Structure M] [M ⊨ T_k_base k]
    {y : M} (hy : mLt M y (mOne M)) : y = mZero M := by
  by_contra h
  have hpos := (mZero_lt_iff_ne_zero k M y).mpr h
  have hle := (mLt_iff_mSucc_le k M (mZero M) y).mp hpos
  rw [← mOne_def] at hle
  exact hy.2 hle

private lemma eq_mOne_of_mLe_mOne_of_mPk {k : ℕ} (M : Type*) [L_BA.Structure M] [M ⊨ T_k_base k]
    {d : M} (hle : mLe M d (mOne M)) (hpk : mPk M d) : d = mOne M := by
  have hge : mLe M (mOne M) d := by
    rw [mOne_def, ← mLt_iff_mSucc_le k M]
    exact hpk.1
  exact mLe_antisymm k M hle hge

private lemma not_mDigitEq_mOne_zero_and_one {k : ℕ} (M : Type*) [L_BA.Structure M]
    [M ⊨ T_k_base k] {x : M} (h0 : mDigitEq M x (mOne M) 0)
    (h1 : mDigitEq M x (mOne M) 1) : False := by
  rcases h0 with ⟨_, y₀, hy₀, z₀, _, hx0, hz0⟩
  rcases h1 with ⟨_, y₁, hy₁, z₁, _, hx1, hz1⟩
  have hy0z : y₀ = mZero M := eq_mZero_of_mLt_mOne (k := k) M hy₀
  have hy1z : y₁ = mZero M := eq_mZero_of_mLt_mOne (k := k) M hy₁
  rw [hy0z, mMulNat_zero, mAdd_zero k M, mZero_add k M] at hx0
  rw [hy1z, mZero_add k M, mMulNat_one k M] at hx1
  rcases hz0 with rfl | hvp0
  · have hle := mLe_add_right k M (mOne M) z₁
    rw [← hx1, hx0] at hle
    exact (mZero_lt_mOne k M).2 hle
  · rcases hz1 with rfl | hvp1
    · rw [mAdd_zero k M] at hx1
      rw [hx0.symm.trans hx1, mVp_one k M] at hvp0
      exact mLt_irrefl M (mOne M) hvp0
    · have hz1ne : z₁ ≠ mZero M := by
        intro hz
        rw [hz, mVp_zero k M] at hvp1
        exact (mZero_lt_mOne k M).2 hvp1.1
      have hz1pos : mLt M (mZero M) z₁ := (mZero_lt_iff_ne_zero k M z₁).mpr hz1ne
      have hvplt : mLt M (mVp M (mOne M)) (mVp M z₁) := by
        rwa [mVp_one k M]
      have hvpadd : mVp M (mAdd M (mOne M) z₁) = mVp M (mOne M) :=
        mVp_add_of_lt k M (mZero_lt_mOne k M) hz1pos hvplt
      rw [mVp_one k M, ← hx1, hx0] at hvpadd
      rw [hvpadd] at hvp0
      exact mLt_irrefl M (mOne M) hvp0

/-- Base case `d = \underline{1}` of `W_{A, q₁}(xs, d)`: in any model of `T_k_base k` (`2 ≤ k`),
`mWRun k M A q₁ xs (mOne M)` holds if and only if `q₁ = A.start`. -/
theorem mWRun_one_iff {k m : ℕ} (hk : 2 ≤ k) (M : Type*) [L_BA.Structure M] [M ⊨ T_k_base k]
    {Q : Type} (A : FiniteAutomaton (Fin m → Fin k) Q) (q₁ : Q) (xs : Fin m → M) :
    mWRun k M A q₁ xs (mOne M) ↔ q₁ = A.start := by
  classical
  constructor
  · rintro ⟨_, w, _, huniq, hstart, hq1, _⟩
    obtain ⟨q, _, hothers⟩ := huniq (mOne M) (mLe_refl k M _) (mPk_one k M)
    by_contra hne
    by_cases hqs : q₁ = q
    · have hs_ne : A.start ≠ q := fun h ↦ hne (hqs.trans h.symm)
      exact not_mDigitEq_mOne_zero_and_one (k := k) M (hothers A.start hs_ne) hstart
    · exact not_mDigitEq_mOne_zero_and_one (k := k) M (hothers q₁ hqs) hq1
  · rintro rfl
    refine ⟨mPk_one k M, fun q ↦ if q = A.start then mOne M else mZero M, ?_, ?_, ?_, ?_, ?_⟩
    · intro q
      have h1k : mLt M (mOne M) (mMulNat M k (mOne M)) := by
        have h := mMulNat_lt_mulNat k M (by omega : 1 < k) (mZero_lt_mOne k M)
        rwa [mMulNat_one k M] at h
      dsimp only
      split_ifs
      · exact h1k
      · exact mLt_trans k M (mZero_lt_mOne k M) h1k
    · intro d' hd' hpk
      obtain rfl := eq_mOne_of_mLe_mOne_of_mPk (k := k) M hd' hpk
      refine ⟨A.start, ?_, fun q' hq' ↦ ?_⟩
      · simpa using mDigitEq_mOne_mOne M (k := k)
      · dsimp only
        rw [ite_eq_right (fun h ↦ absurd h hq')]
        exact mDigitEq_mZero_mOne M (k := k)
    · simpa using mDigitEq_mOne_mOne M (k := k)
    · simpa using mDigitEq_mOne_mOne M (k := k)
    · intro d' hd' hpk
      exfalso
      have hge : mLe M (mOne M) d' := by
        rw [mOne_def, ← mLt_iff_mSucc_le k M]
        exact hpk.1
      exact hd'.2 hge

end BaseOneRun

end Papers.arxiv_2605_28408
