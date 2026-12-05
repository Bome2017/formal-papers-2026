module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jana Schulz, "Parallel Communicating Finite
   Automata: The Non-Forgetting Model", arXiv:2606.26684, https://arxiv.org/abs/2606.26684, DOI:
   https://doi.org/10.4204/EPTCS.446.6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.Acceptors.Acceptor
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Computability.Language
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Relation

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Parallel Communicating Finite Automata: Core Definitions

Core definitions for Jana Schulz, *"Parallel Communicating Finite Automata: The Non-Forgetting
Model"* (`arXiv:2606.26684`, DOI `10.4204/EPTCS.446.6`).

## Main definitions

* `TapeSymbol`, `Move`, `headSym`, `advanceTape`: tape endmarker `◁` and one-way head movement
  `{↑, →}`.
* `CompState`, `NfPCFA`, `NfPCFAConfig`, `NfPCFA.Step`, `NfPCFA.language`: non-forgetting
  parallel communicating finite automata systems (`nfPCFA(k)`) in non-returning and returning
  modes (Definitions 1–5, `main.tex:185-309`).
* `PCFAState`, `PCFAInput`, `PCFA`, `PCFAConfig`, `PCFA.Step`, `PCFA.language`: classical
  (forgetting) parallel communicating finite automata systems (`PCFA(k)`) following Bordihn,
  Holzer, and Kutrib (2012).
* `MultiHeadFA`, `MultiHeadFAConfig`, `MultiHeadFA.Step`, `MultiHeadFA.language`: one-way
  multi-head finite automata (`k`-NFA and `k`-DFA, Section 3.2).
* Language families for all eight `nfPCFA(k)` variants, all eight `PCFA(k)` variants, and
  `k`-NFA / `k`-DFA, together with degree monotonicity lemmas.
-/

public section

namespace Papers.arxiv_2606_26684

universe u v

/-! ### Tape symbols and one-way head movements -/

/-- A symbol read from the input tape: either an input symbol `a ∈ α` or the end-of-input
marker `◁ ∉ α`. -/
inductive TapeSymbol (α : Type u) : Type u
  | sym (a : α)
  | eoi
  deriving DecidableEq, Repr

instance instFintypeTapeSymbol {α : Type u} [Fintype α] : Fintype (TapeSymbol α) :=
  Fintype.ofEquiv (Option α)
    { toFun := fun o => match o with | some a => .sym a | none => .eoi
      invFun := fun s => match s with | .sym a => some a | .eoi => none
      left_inv := fun o => by cases o <;> rfl
      right_inv := fun s => by cases s <;> rfl }

instance instFiniteTapeSymbol {α : Type u} [Finite α] : Finite (TapeSymbol α) := by
  classical
  have := Fintype.ofFinite α
  infer_instance

/-- One-way head movement direction: stationary (`↑`) or advance one cell right (`→`). -/
inductive Move : Type
  | stay
  | right
  deriving DecidableEq, Repr

instance instFintypeMove : Fintype Move :=
  Fintype.ofEquiv Bool
    { toFun := fun b => if b then .right else .stay
      invFun := fun m => match m with | .stay => false | .right => true
      left_inv := fun b => by cases b <;> rfl
      right_inv := fun m => by cases m <;> rfl }

/-- The tape symbol currently under a head whose unread tape suffix (before `◁`) is `xs`. -/
@[expose] def headSym {α : Type u} : List α → TapeSymbol α
  | [] => .eoi
  | a :: _ => .sym a

/-- Advance a head's unread suffix `xs` according to direction `d`. When `xs = []` (reading `◁`),
the head cannot move past `◁` and stays at `[]`. -/
@[expose] def advanceTape {α : Type u} : List α → Move → List α
  | xs, .stay => xs
  | [], .right => []
  | _ :: ys, .right => ys

@[simp]
theorem headSym_nil {α : Type u} : headSym ([] : List α) = .eoi := rfl

@[simp]
theorem headSym_cons {α : Type u} (a : α) (xs : List α) :
    headSym (a :: xs) = .sym a := rfl

@[simp]
theorem advanceTape_stay {α : Type u} (xs : List α) :
    advanceTape xs .stay = xs := rfl

@[simp]
theorem advanceTape_nil {α : Type u} (d : Move) :
    advanceTape ([] : List α) d = [] := by
  cases d <;> rfl

@[simp]
theorem advanceTape_cons_right {α : Type u} (a : α) (xs : List α) :
    advanceTape (a :: xs) .right = xs := rfl

/-- Head symbol of `w.drop p` as a function of `0`-based tape position `p`. -/
theorem headSym_drop {α : Type u} (w : List α) (p : ℕ) :
    headSym (w.drop p) =
      if h : p < w.length then .sym w[p] else .eoi := by
  by_cases h : p < w.length
  · rw [List.drop_eq_getElem_cons h, headSym_cons]
    simp [h]
  · rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt h), headSym_nil]
    simp [h]

/-- Advancing `w.drop p` along `d` yields `w.drop` at the updated clamped position. -/
theorem advanceTape_drop {α : Type u} (w : List α) (p : ℕ) (d : Move) :
    advanceTape (w.drop p) d =
      match d with
      | .stay => w.drop p
      | .right => w.drop (min (p + 1) w.length) := by
  cases d with
  | stay => rfl
  | right =>
    by_cases h : p < w.length
    · rw [List.drop_eq_getElem_cons h, advanceTape_cons_right,
        Nat.min_eq_left (Nat.succ_le_of_lt h)]
    · have hle : w.length ≤ p := Nat.le_of_not_lt h
      rw [List.drop_eq_nil_of_le hle, advanceTape_nil,
        Nat.min_eq_right (Nat.le_succ_of_le hle), List.drop_length]

/-- Length of `advanceTape xs d` never increases. -/
theorem length_advanceTape_le {α : Type u} (xs : List α) (d : Move) :
    (advanceTape xs d).length ≤ xs.length := by
  cases d <;> cases xs <;> simp

/-- `advanceTape xs .right` is `xs.tail`. -/
theorem advanceTape_right_eq_tail {α : Type u} (xs : List α) :
    advanceTape xs .right = xs.tail := by
  cases xs <;> rfl

/-- Clamped single-step position increment on a word of length `n`. -/
@[expose] def stepPos (n p : ℕ) (d : Move) : ℕ :=
  match d with
  | .stay => p
  | .right => min (p + 1) n

@[simp]
theorem stepPos_stay (n p : ℕ) : stepPos n p .stay = p := rfl

@[simp]
theorem stepPos_right (n p : ℕ) : stepPos n p .right = min (p + 1) n := rfl

theorem stepPos_le (n p : ℕ) (d : Move) (hp : p ≤ n) : stepPos n p d ≤ n := by
  cases d with
  | stay => exact hp
  | right => exact Nat.min_le_right _ _

theorem le_stepPos (n p : ℕ) (d : Move) (hp : p ≤ n) : p ≤ stepPos n p d := by
  cases d with
  | stay => exact le_rfl
  | right => exact Nat.le_min.mpr ⟨Nat.le_succ p, hp⟩

theorem stepPos_le_succ (n p : ℕ) (d : Move) : stepPos n p d ≤ p + 1 := by
  cases d with
  | stay => exact Nat.le_succ p
  | right => exact Nat.min_le_left _ _

theorem advanceTape_drop_eq_stepPos {α : Type u} (w : List α) (p : ℕ) (d : Move) :
    advanceTape (w.drop p) d = w.drop (stepPos w.length p d) := by
  cases d with
  | stay => rfl
  | right => exact advanceTape_drop w p .right

/-! ### Non-forgetting Parallel Communicating Finite Automata (`nfPCFA(k)`) -/

/-- State of component `i` in a configuration of an `nfPCFA(k)`: either an innate state
`s ∈ S_i` or a query state `(s, q_j)` with `j ≠ i` (Definition 1, `main.tex:185-204`). -/
inductive CompState (k : ℕ) (S : Type v) (i : Fin k) : Type v
  | innate (s : S)
  | query (s : S) (target : Fin k) (hne : target ≠ i)
  deriving DecidableEq

/-- The underlying innate state of a component state (either `s` itself or the retained innate
state `s` inside `(s, q_j)`). -/
@[expose] def CompState.innateState {k : ℕ} {S : Type v} {i : Fin k} : CompState k S i → S
  | .innate s => s
  | .query s _ _ => s

/-- Whether a component state is a query state `(s, q_j)`. -/
@[expose] def CompState.isQuery {k : ℕ} {S : Type v} {i : Fin k} : CompState k S i → Bool
  | .innate _ => false
  | .query _ _ _ => true

@[simp]
theorem CompState.innateState_innate {k : ℕ} {S : Type v} {i : Fin k} (s : S) :
    (CompState.innate s : CompState k S i).innateState = s := rfl

@[simp]
theorem CompState.innateState_query {k : ℕ} {S : Type v} {i : Fin k} (s : S)
    (j : Fin k) (hne : j ≠ i) :
    (CompState.query s j hne : CompState k S i).innateState = s := rfl

@[simp]
theorem CompState.isQuery_innate {k : ℕ} {S : Type v} {i : Fin k} (s : S) :
    (CompState.innate s : CompState k S i).isQuery = false := rfl

@[simp]
theorem CompState.isQuery_query {k : ℕ} {S : Type v} {i : Fin k} (s : S)
    (j : Fin k) (hne : j ≠ i) :
    (CompState.query s j hne : CompState k S i).isQuery = true := rfl

theorem CompState.eq_innate_of_isQuery_false {k : ℕ} {S : Type v} {i : Fin k}
    {st : CompState k S i} (h : st.isQuery = false) :
    st = .innate st.innateState := by
  cases st with
  | innate s => rfl
  | query s j hne => simp at h

instance instFiniteCompState {k : ℕ} {S : Type v} {i : Fin k} [Finite S] :
    Finite (CompState k S i) := by
  refine Finite.of_equiv (S ⊕ (S × { j : Fin k // j ≠ i })) ?_
  exact
    { toFun := fun x => match x with
        | .inl s => .innate s
        | .inr (s, ⟨j, hne⟩) => .query s j hne
      invFun := fun st => match st with
        | .innate s => .inl s
        | .query s j hne => .inr (s, ⟨j, hne⟩)
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun st => by cases st <;> rfl }

/-- A non-forgetting Parallel Communicating Finite Automata system of degree `k` (`nfPCFA(k)`),
formalizing Definition 1 (`\label{DefnfPCFA}`, `main.tex:185-204`). -/
structure NfPCFA (k : ℕ) (α : Type u) (S : Fin k → Type v) where
  /-- Component transition functions
  `δ_i : S_i × (Σ ∪ {◁}) → 2^{(S_i ∪ (S_i × (Q \ {q_i}))) × {↑, →}}`. -/
  δ : (i : Fin k) → S i → TapeSymbol α → Set (CompState k (S i) i × Move)
  /-- Component aggregation functions `κ_i : S_i × (⋃_j S_j) → 2^{S_i}`. -/
  κ : (i : Fin k) → S i → (j : Fin k) → S j → Set (S i)
  /-- Initial innate state `s_{0,i} ∈ S_i` of each component. -/
  init : (i : Fin k) → S i
  /-- Accepting innate state set `F_i ⊆ S_i` of each component. -/
  accept : (i : Fin k) → Set (S i)

/-- A configuration of an `nfPCFA(k)` (Definition 2, `\label{DefConfig}`, `main.tex:214-216`):
each component `i` carries its current state (innate or query) and unread tape suffix
`x_i ∈ Σ^* · {◁}` (represented as `tape i : List α` before `◁`). -/
@[ext]
structure NfPCFAConfig (k : ℕ) (α : Type u) (S : Fin k → Type v) where
  /-- Current state (innate or query) of each component. -/
  state : (i : Fin k) → CompState k (S i) i
  /-- Unread input suffix (before `◁`) of each component. -/
  tape : Fin k → List α

/-- All components in configuration `c` are currently in innate states. -/
def NfPCFAConfig.AllInnate {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (c : NfPCFAConfig k α S) : Prop :=
  ∀ i, (c.state i).isQuery = false

/-- Component `j` is being queried by at least one component `i` in configuration `c`. -/
def NfPCFAConfig.IsQueried {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (c : NfPCFAConfig k α S) (j : Fin k) : Prop :=
  ∃ (i : Fin k) (s : S i) (hne : j ≠ i), c.state i = .query s j hne

/-- The starting configuration `(s_{0,1} w◁, ..., s_{0,k} w◁)` on input word `w`
(`main.tex:217`). -/
@[expose, simps]
def NfPCFA.initConfig {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (A : NfPCFA k α S) (w : List α) : NfPCFAConfig k α S where
  state := fun i => .innate (A.init i)
  tape := fun _ => w

theorem NfPCFA.initConfig_allInnate {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (A : NfPCFA k α S) (w : List α) : (A.initConfig w).AllInnate :=
  fun _ => rfl

/-- The successor configuration relation `⊢` of an `nfPCFA(k)`: Definition 3
(`\label{DefSuccConfigRel}`, `main.tex:223-248`) when `ret = false` (non-returning), and
Definition 5 (`\label{DefnfRPCFA}`, `main.tex:306-309`) when `ret = true` (returning). -/
inductive NfPCFA.Step {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (A : NfPCFA k α S) (ret : Bool) :
    NfPCFAConfig k α S → NfPCFAConfig k α S → Prop
  | ordinary {c c' : NfPCFAConfig k α S}
      (hinn : c.AllInnate)
      (hstep : ∀ i, ∃ d : Move,
        (c'.state i, d) ∈ A.δ i (c.state i).innateState (headSym (c.tape i)) ∧
        c'.tape i = advanceTape (c.tape i) d) :
      A.Step ret c c'
  | comm {c c' : NfPCFAConfig k α S}
      (hq : ∃ i, (c.state i).isQuery = true)
      (htape : c'.tape = c.tape)
      (hstate : ∀ i, ∃ p : S i, c'.state i = .innate p ∧
        (ret = true ∧ c.IsQueried i → p = A.init i) ∧
        (¬ (ret = true ∧ c.IsQueried i) →
          match c.state i with
          | .innate s => p = s
          | .query t j _ => p ∈ A.κ i t j (c.state j).innateState)) :
      A.Step ret c c'

/-- A configuration `c` is accepting for `A` if all components are in innate states and some
component `i` is in an accepting state `p_i ∈ F_i` with `δ_i(p_i, a_i) = ∅`
(Definition 4, `main.tex:254-261`). -/
def NfPCFA.IsAcceptingConfig {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (A : NfPCFA k α S) (c : NfPCFAConfig k α S) : Prop :=
  c.AllInnate ∧
  ∃ i : Fin k, (c.state i).innateState ∈ A.accept i ∧
    A.δ i (c.state i).innateState (headSym (c.tape i)) = ∅

/-- Accepting configurations of an `nfPCFA(k)` have no successor configurations (they halt). -/
theorem NfPCFA.not_step_of_isAcceptingConfig {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (A : NfPCFA k α S) (ret : Bool) {c c' : NfPCFAConfig k α S}
    (hacc : A.IsAcceptingConfig c) : ¬ A.Step ret c c' := by
  rintro (⟨_, hstep⟩ | ⟨⟨i, hi⟩, _, _⟩)
  · rcases hacc.2 with ⟨i, _, hδ⟩
    rcases hstep i with ⟨d, hmem, _⟩
    rw [hδ] at hmem
    exact hmem
  · have := hacc.1 i
    rw [hi] at this
    exact Bool.noConfusion this

/-- Word `w` is accepted by `A` in mode `ret` (`false` = non-returning, `true` = returning). -/
def NfPCFA.Accepts {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (A : NfPCFA k α S) (ret : Bool) (w : List α) : Prop :=
  ∃ c, Relation.ReflTransGen (A.Step ret) (A.initConfig w) c ∧ A.IsAcceptingConfig c

/-- The language `L(A)` accepted by `A` in mode `ret` (Definition 4, `main.tex:254-261`). -/
def NfPCFA.language {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (A : NfPCFA k α S) (ret : Bool) : Language α :=
  { w | A.Accepts ret w }

theorem NfPCFA.mem_language_iff {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (A : NfPCFA k α S) (ret : Bool) (w : List α) :
    w ∈ A.language ret ↔ A.Accepts ret w := Iff.rfl

/-- An `nfPCFA(k)` has single-valued aggregation functions (`|κ_i(p, s)| ≤ 1`, Lemma 1 &
Remark 1, `main.tex:265-295`). -/
def NfPCFA.IsSingleValuedKappa {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (A : NfPCFA k α S) : Prop :=
  ∀ i p j s, (A.κ i p j s).Subsingleton

/-- An `nfPCFA(k)` is deterministic (`nfDPCFA(k)`, `main.tex:299`, Remark 1): every `δ_i(s, a)`
and every `κ_i(p, s)` has cardinality at most `1`. -/
def NfPCFA.IsDeterministic {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (A : NfPCFA k α S) : Prop :=
  (∀ i s a, (A.δ i s a).Subsingleton) ∧ A.IsSingleValuedKappa

/-- An `nfPCFA(k)` is centralized with querying component `c₀`: no component `i ≠ c₀` enters a
query state (`main.tex:301`). -/
def NfPCFA.IsCentralizedAt {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (A : NfPCFA k α S) (c₀ : Fin k) : Prop :=
  ∀ i, i ≠ c₀ → ∀ s a st d, (st, d) ∈ A.δ i s a → st.isQuery = false

/-- An `nfPCFA(k)` is centralized (`nfCPCFA(k)`, `main.tex:301`): at most one component can
initiate queries. -/
def NfPCFA.IsCentralized {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (A : NfPCFA k α S) : Prop :=
  ∃ c₀ : Fin k, A.IsCentralizedAt c₀

/-- In a deterministic `nfPCFA(k)`, the successor configuration relation is functional. -/
theorem NfPCFA.Step.deterministic {k : ℕ} {α : Type u} {S : Fin k → Type v}
    {A : NfPCFA k α S} (hdet : A.IsDeterministic) (ret : Bool)
    {c c₁ c₂ : NfPCFAConfig k α S}
    (h1 : A.Step ret c c₁) (h2 : A.Step ret c c₂) : c₁ = c₂ := by
  cases h1 with
  | ordinary hinn hstep1 =>
    cases h2 with
    | ordinary _ hstep2 =>
      apply NfPCFAConfig.ext
      · funext i
        rcases hstep1 i with ⟨d1, hm1, _⟩
        rcases hstep2 i with ⟨d2, hm2, _⟩
        exact congrArg Prod.fst (hdet.1 i _ _ hm1 hm2)
      · funext i
        rcases hstep1 i with ⟨d1, hm1, ht1⟩
        rcases hstep2 i with ⟨d2, hm2, ht2⟩
        have hd : d1 = d2 := congrArg Prod.snd (hdet.1 i _ _ hm1 hm2)
        rw [ht1, ht2, hd]
    | comm hq _ _ =>
      rcases hq with ⟨i, hi⟩
      have := hinn i
      rw [hi] at this
      exact Bool.noConfusion this
  | comm hq ht1 hs1 =>
    cases h2 with
    | ordinary hinn _ =>
      rcases hq with ⟨i, hi⟩
      have := hinn i
      rw [hi] at this
      exact Bool.noConfusion this
    | comm _ ht2 hs2 =>
      apply NfPCFAConfig.ext
      · funext i
        rcases hs1 i with ⟨p1, hp1, hy1, hn1⟩
        rcases hs2 i with ⟨p2, hp2, hy2, hn2⟩
        rw [hp1, hp2]
        congr 1
        by_cases hret : ret = true ∧ c.IsQueried i
        · exact (hy1 hret).trans (hy2 hret).symm
        · have hr1 := hn1 hret
          have hr2 := hn2 hret
          cases hsi : c.state i with
          | innate s =>
            rw [hsi] at hr1 hr2
            exact hr1.trans hr2.symm
          | query t j hne =>
            rw [hsi] at hr1 hr2
            exact hdet.2 i t j _ hr1 hr2
      · rw [ht1, ht2]

/-- Language family parameterized by determinism `det`, centralization `cent`, and returning
mode `ret` for degree-`k` non-forgetting PCFA systems over alphabet `α`. -/
def nfPCFAFamily (det cent ret : Bool) (k : ℕ) (α : Type u) : Set (Language α) :=
  { L | ∃ (S : Fin k → Type u) (_ : ∀ i, Finite (S i)) (A : NfPCFA k α S),
      (det = true → A.IsDeterministic) ∧
      (cent = true → A.IsCentralized) ∧
      A.language ret = L }

/-- `ℒ(nfPCFA(k))`: nondeterministic, non-centralized, non-returning. -/
abbrev nfPCFALang (k : ℕ) (α : Type u) : Set (Language α) :=
  nfPCFAFamily false false false k α

/-- `ℒ(nfCPCFA(k))`: nondeterministic, centralized, non-returning. -/
abbrev nfCPCFALang (k : ℕ) (α : Type u) : Set (Language α) :=
  nfPCFAFamily false true false k α

/-- `ℒ(nfRPCFA(k))`: nondeterministic, non-centralized, returning. -/
abbrev nfRPCFALang (k : ℕ) (α : Type u) : Set (Language α) :=
  nfPCFAFamily false false true k α

/-- `ℒ(nfRCPCFA(k))`: nondeterministic, centralized, returning. -/
abbrev nfRCPCFALang (k : ℕ) (α : Type u) : Set (Language α) :=
  nfPCFAFamily false true true k α

/-- `ℒ(nfDPCFA(k))`: deterministic, non-centralized, non-returning. -/
abbrev nfDPCFALang (k : ℕ) (α : Type u) : Set (Language α) :=
  nfPCFAFamily true false false k α

/-- `ℒ(nfDCPCFA(k))`: deterministic, centralized, non-returning. -/
abbrev nfDCPCFALang (k : ℕ) (α : Type u) : Set (Language α) :=
  nfPCFAFamily true true false k α

/-- `ℒ(nfDRPCFA(k))`: deterministic, non-centralized, returning. -/
abbrev nfDRPCFALang (k : ℕ) (α : Type u) : Set (Language α) :=
  nfPCFAFamily true false true k α

/-- `ℒ(nfDRCPCFA(k))`: deterministic, centralized, returning. -/
abbrev nfDRCPCFALang (k : ℕ) (α : Type u) : Set (Language α) :=
  nfPCFAFamily true true true k α

theorem nfPCFAFamily_mono_det {det₁ det₂ cent ret : Bool} (h : det₂ ≤ det₁)
    (k : ℕ) (α : Type u) :
    nfPCFAFamily det₁ cent ret k α ⊆ nfPCFAFamily det₂ cent ret k α := by
  rintro L ⟨S, hfin, A, hdet, hcent, hL⟩
  refine ⟨S, hfin, A, fun hd2 => hdet ?_, hcent, hL⟩
  cases det₁ <;> cases det₂ <;> cases hd2 <;> first | rfl | exact absurd h (by decide)

theorem nfPCFAFamily_mono_cent {det cent₁ cent₂ ret : Bool} (h : cent₂ ≤ cent₁)
    (k : ℕ) (α : Type u) :
    nfPCFAFamily det cent₁ ret k α ⊆ nfPCFAFamily det cent₂ ret k α := by
  rintro L ⟨S, hfin, A, hdet, hcent, hL⟩
  refine ⟨S, hfin, A, hdet, fun hc2 => hcent ?_, hL⟩
  cases cent₁ <;> cases cent₂ <;> cases hc2 <;> first | rfl | exact absurd h (by decide)

/-! ### Classical (forgetting) Parallel Communicating Finite Automata (`PCFA(k)`) -/

/-- State of component `i` in a classical (forgetting) `PCFA(k)`: either a non-query state
`s ∈ S` or a query state `q_j` with `j ≠ i`. -/
inductive PCFAState (k : ℕ) (S : Type v) (i : Fin k) : Type v
  | state (s : S)
  | query (target : Fin k) (hne : target ≠ i)
  deriving DecidableEq

/-- Whether a classical `PCFA(k)` component state is a query state. -/
@[expose] def PCFAState.isQuery {k : ℕ} {S : Type v} {i : Fin k} : PCFAState k S i → Bool
  | .state _ => false
  | .query _ _ => true

instance instFinitePCFAState {k : ℕ} {S : Type v} {i : Fin k} [Finite S] :
    Finite (PCFAState k S i) := by
  refine Finite.of_equiv (S ⊕ { j : Fin k // j ≠ i }) ?_
  exact
    { toFun := fun x => match x with | .inl s => .state s | .inr ⟨j, hne⟩ => .query j hne
      invFun := fun st => match st with | .state s => .inl s | .query j hne => .inr ⟨j, hne⟩
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun st => by cases st <;> rfl }

/-- Transition input for a classical `PCFA(k)`: either a tape symbol `a ∈ α ∪ {◁}` or the
empty word `λ` (for stationary `λ`-steps). -/
inductive PCFAInput (α : Type u) : Type u
  | sym (a : TapeSymbol α)
  | eps
  deriving DecidableEq, Repr

/-- A classical (forgetting) Parallel Communicating Finite Automata system of degree `k`
(`PCFA(k)`), following Bordihn, Holzer, and Kutrib (2012) as referenced in Section 1 and
Section 3.1 of Schulz (`arXiv:2606.26684`). -/
structure PCFA (k : ℕ) (α : Type u) (S : Type v) where
  /-- Component transition functions `δ_i : S × (Σ ∪ {◁, λ}) → 2^{S ∪ (Q \ {q_i})}`. -/
  δ : (i : Fin k) → S → PCFAInput α → Set (PCFAState k S i)
  /-- Initial non-query state `s_{0,i} ∈ S` of each component. -/
  init : Fin k → S
  /-- Accepting non-query state set `F_i ⊆ S` of each component. -/
  accept : Fin k → Set S

/-- Configuration of a classical `PCFA(k)`. -/
@[ext]
structure PCFAConfig (k : ℕ) (α : Type u) (S : Type v) where
  /-- Current state (non-query or query) of each component. -/
  state : (i : Fin k) → PCFAState k S i
  /-- Unread input suffix (before `◁`) of each component. -/
  tape : Fin k → List α

/-- Starting configuration of a classical `PCFA(k)` on input word `w`. -/
@[expose, simps]
def PCFA.initConfig {k : ℕ} {α : Type u} {S : Type v}
    (A : PCFA k α S) (w : List α) : PCFAConfig k α S where
  state := fun i => .state (A.init i)
  tape := fun _ => w

/-- In a classical `PCFA(k)` configuration `c`, component `j` is an answered query target if
`j` is in a non-query state and at least one component `i` is querying `q_j`. -/
def PCFAConfig.IsAnsweredTarget {k : ℕ} {α : Type u} {S : Type v}
    (c : PCFAConfig k α S) (j : Fin k) : Prop :=
  (∃ s : S, c.state j = .state s) ∧
  ∃ (i : Fin k) (hne : j ≠ i), c.state i = .query j hne

/-- Successor configuration relation of a classical `PCFA(k)` in non-returning (`ret = false`)
or returning (`ret = true`) mode. Cyclic queries with no answered target deadlock and halt. -/
inductive PCFA.Step {k : ℕ} {α : Type u} {S : Type v}
    (A : PCFA k α S) (ret : Bool) :
    PCFAConfig k α S → PCFAConfig k α S → Prop
  | ordinary {c c' : PCFAConfig k α S}
      (hinn : ∀ i, ∃ s : S, c.state i = .state s)
      (hstep : ∀ i, ∃ s : S, c.state i = .state s ∧
        ((c'.state i ∈ A.δ i s .eps ∧ c'.tape i = c.tape i) ∨
         (c'.state i ∈ A.δ i s (.sym (headSym (c.tape i))) ∧
          c'.tape i = advanceTape (c.tape i) .right))) :
      A.Step ret c c'
  | comm {c c' : PCFAConfig k α S}
      (hres : ∃ j, c.IsAnsweredTarget j)
      (htape : c'.tape = c.tape)
      (hstate : ∀ i,
        (ret = true ∧ c.IsAnsweredTarget i → c'.state i = .state (A.init i)) ∧
        (¬ (ret = true ∧ c.IsAnsweredTarget i) →
          match c.state i with
          | .state s => c'.state i = .state s
          | .query j hne =>
            match c.state j with
            | .state sj => c'.state i = .state sj
            | .query _ _ => c'.state i = .query j hne)) :
      A.Step ret c c'

/-- A configuration `c` of a classical `PCFA(k)` is accepting if all components are in
non-query states and some component `i` is in `F_i` with no enabled transitions. -/
def PCFA.IsAcceptingConfig {k : ℕ} {α : Type u} {S : Type v}
    (A : PCFA k α S) (c : PCFAConfig k α S) : Prop :=
  (∀ j, ∃ s : S, c.state j = .state s) ∧
  ∃ (i : Fin k) (s : S), c.state i = .state s ∧ s ∈ A.accept i ∧
    A.δ i s .eps = ∅ ∧ A.δ i s (.sym (headSym (c.tape i))) = ∅

/-- Word `w` is accepted by classical `PCFA(k)` `A` in mode `ret`. -/
def PCFA.Accepts {k : ℕ} {α : Type u} {S : Type v}
    (A : PCFA k α S) (ret : Bool) (w : List α) : Prop :=
  ∃ c, Relation.ReflTransGen (A.Step ret) (A.initConfig w) c ∧ A.IsAcceptingConfig c

/-- The language `L(A)` accepted by classical `PCFA(k)` `A` in mode `ret`. -/
def PCFA.language {k : ℕ} {α : Type u} {S : Type v}
    (A : PCFA k α S) (ret : Bool) : Language α :=
  { w | A.Accepts ret w }

/-- Determinism of a classical `PCFA(k)`: for every component `i`, state `s`, and tape symbol
`a ∈ α ∪ {◁}`, `|δ_i(s, λ)| + |δ_i(s, a)| ≤ 1`. -/
def PCFA.IsDeterministic {k : ℕ} {α : Type u} {S : Type v} (A : PCFA k α S) : Prop :=
  ∀ i s, (A.δ i s .eps).Subsingleton ∧
    (∀ a, (A.δ i s (.sym a)).Subsingleton) ∧
    (∀ a, (A.δ i s .eps).Nonempty → A.δ i s (.sym a) = ∅)

/-- Centralization of a classical `PCFA(k)` with querying component `c₀`. -/
def PCFA.IsCentralizedAt {k : ℕ} {α : Type u} {S : Type v}
    (A : PCFA k α S) (c₀ : Fin k) : Prop :=
  ∀ i, i ≠ c₀ → ∀ s x st, st ∈ A.δ i s x → st.isQuery = false

/-- Centralization of a classical `PCFA(k)`: at most one component can enter query states. -/
def PCFA.IsCentralized {k : ℕ} {α : Type u} {S : Type v} (A : PCFA k α S) : Prop :=
  ∃ c₀ : Fin k, A.IsCentralizedAt c₀

/-- Language family parameterized by determinism `det`, centralization `cent`, and returning
mode `ret` for degree-`k` classical (forgetting) PCFA systems over alphabet `α`. -/
def pcfaFamily (det cent ret : Bool) (k : ℕ) (α : Type u) : Set (Language α) :=
  { L | ∃ (S : Type u) (_ : Finite S) (A : PCFA k α S),
      (det = true → A.IsDeterministic) ∧
      (cent = true → A.IsCentralized) ∧
      A.language ret = L }

/-- `ℒ(PCFA(k))`: classical, nondeterministic, non-centralized, non-returning. -/
abbrev pcfaLang (k : ℕ) (α : Type u) : Set (Language α) :=
  pcfaFamily false false false k α

/-- `ℒ(CPCFA(k))`: classical, nondeterministic, centralized, non-returning. -/
abbrev cpcfaLang (k : ℕ) (α : Type u) : Set (Language α) :=
  pcfaFamily false true false k α

/-- `ℒ(RPCFA(k))`: classical, nondeterministic, non-centralized, returning. -/
abbrev rpcfaLang (k : ℕ) (α : Type u) : Set (Language α) :=
  pcfaFamily false false true k α

/-- `ℒ(RCPCFA(k))`: classical, nondeterministic, centralized, returning. -/
abbrev rcpcfaLang (k : ℕ) (α : Type u) : Set (Language α) :=
  pcfaFamily false true true k α

/-- `ℒ(DPCFA(k))`: classical, deterministic, non-centralized, non-returning. -/
abbrev dpcfaLang (k : ℕ) (α : Type u) : Set (Language α) :=
  pcfaFamily true false false k α

/-- `ℒ(DCPCFA(k))`: classical, deterministic, centralized, non-returning. -/
abbrev dcpcfaLang (k : ℕ) (α : Type u) : Set (Language α) :=
  pcfaFamily true true false k α

/-- `ℒ(DRPCFA(k))`: classical, deterministic, non-centralized, returning. -/
abbrev drpcfaLang (k : ℕ) (α : Type u) : Set (Language α) :=
  pcfaFamily true false true k α

/-- `ℒ(DRCPCFA(k))`: classical, deterministic, centralized, returning. -/
abbrev drcpcfaLang (k : ℕ) (α : Type u) : Set (Language α) :=
  pcfaFamily true true true k α

/-! ### One-way multi-head finite automata (`k`-NFA and `k`-DFA) -/

/-- A one-way `k`-head finite automaton (`k`-NFA; `k`-DFA when deterministic), following
Section 3.2 (`main.tex:380-382`). -/
structure MultiHeadFA (k : ℕ) (α : Type u) (S : Type v) where
  /-- Transition function `δ : S × (Σ ∪ {◁})^k → 2^{S × {↑, →}^k}`. -/
  δ : S → (Fin k → TapeSymbol α) → Set (S × (Fin k → Move))
  /-- Initial state `s_0 ∈ S`. -/
  init : S
  /-- Accepting state set `F ⊆ S`. -/
  accept : Set S

/-- Determinism of a `k`-head finite automaton: `|δ(s, a_1, ..., a_k)| ≤ 1`. -/
def MultiHeadFA.IsDeterministic {k : ℕ} {α : Type u} {S : Type v}
    (M : MultiHeadFA k α S) : Prop :=
  ∀ s a, (M.δ s a).Subsingleton

/-- A configuration of a `k`-head finite automaton. -/
@[ext]
structure MultiHeadFAConfig (k : ℕ) (α : Type u) (S : Type v) where
  /-- Current control state. -/
  state : S
  /-- Unread input suffix (before `◁`) of each of the `k` heads. -/
  tape : Fin k → List α

/-- Starting configuration `(s_0, w◁, ..., w◁)` of a `k`-head finite automaton on `w`. -/
@[expose, simps]
def MultiHeadFA.initConfig {k : ℕ} {α : Type u} {S : Type v}
    (M : MultiHeadFA k α S) (w : List α) : MultiHeadFAConfig k α S where
  state := M.init
  tape := fun _ => w

/-- One-step transition relation of a `k`-head finite automaton. -/
def MultiHeadFA.Step {k : ℕ} {α : Type u} {S : Type v}
    (M : MultiHeadFA k α S) (c c' : MultiHeadFAConfig k α S) : Prop :=
  ∃ d : Fin k → Move,
    (c'.state, d) ∈ M.δ c.state (fun i => headSym (c.tape i)) ∧
    ∀ i, c'.tape i = advanceTape (c.tape i) (d i)

/-- Accepting configuration of a `k`-head finite automaton: halting in an accepting state. -/
def MultiHeadFA.IsAcceptingConfig {k : ℕ} {α : Type u} {S : Type v}
    (M : MultiHeadFA k α S) (c : MultiHeadFAConfig k α S) : Prop :=
  c.state ∈ M.accept ∧ M.δ c.state (fun i => headSym (c.tape i)) = ∅

/-- Word `w` is accepted by `k`-head finite automaton `M`. -/
def MultiHeadFA.Accepts {k : ℕ} {α : Type u} {S : Type v}
    (M : MultiHeadFA k α S) (w : List α) : Prop :=
  ∃ c, Relation.ReflTransGen M.Step (M.initConfig w) c ∧ M.IsAcceptingConfig c

instance instAcceptorMultiHeadFA {k : ℕ} {α : Type u} {S : Type v} :
    Cslib.Automata.Acceptor (MultiHeadFA k α S) α where
  Accepts := MultiHeadFA.Accepts

/-- The language `L(M)` accepted by `k`-head finite automaton `M`, coinciding with
`Cslib.Automata.Acceptor.language M`. -/
def MultiHeadFA.language {k : ℕ} {α : Type u} {S : Type v}
    (M : MultiHeadFA k α S) : Language α :=
  Cslib.Automata.Acceptor.language M

theorem MultiHeadFA.mem_language_iff {k : ℕ} {α : Type u} {S : Type v}
    (M : MultiHeadFA k α S) (w : List α) :
    w ∈ M.language ↔ M.Accepts w := Iff.rfl

/-- In a deterministic `k`-head finite automaton, the step relation is functional. -/
theorem MultiHeadFA.Step.deterministic {k : ℕ} {α : Type u} {S : Type v}
    {M : MultiHeadFA k α S} (hdet : M.IsDeterministic)
    {c c₁ c₂ : MultiHeadFAConfig k α S} (h1 : M.Step c c₁) (h2 : M.Step c c₂) :
    c₁ = c₂ := by
  rcases h1 with ⟨d1, hm1, ht1⟩
  rcases h2 with ⟨d2, hm2, ht2⟩
  have heq := hdet _ _ hm1 hm2
  have hs : c₁.state = c₂.state := congrArg Prod.fst heq
  have hd : d1 = d2 := congrArg Prod.snd heq
  apply MultiHeadFAConfig.ext hs
  funext i
  rw [ht1 i, ht2 i, hd]

/-- `ℒ(k-NFA)`: languages accepted by one-way `k`-head nondeterministic finite automata. -/
def kNFALang (k : ℕ) (α : Type u) : Set (Language α) :=
  { L | ∃ (S : Type u) (_ : Finite S) (M : MultiHeadFA k α S), M.language = L }

/-- `ℒ(k-DFA)`: languages accepted by one-way `k`-head deterministic finite automata. -/
def kDFALang (k : ℕ) (α : Type u) : Set (Language α) :=
  { L | ∃ (S : Type u) (_ : Finite S) (M : MultiHeadFA k α S),
      M.IsDeterministic ∧ M.language = L }

theorem kDFALang_subset_kNFALang (k : ℕ) (α : Type u) :
    kDFALang k α ⊆ kNFALang k α := by
  rintro L ⟨S, hfin, M, _, hL⟩
  exact ⟨S, hfin, M, hL⟩

/-! ### Semantic characterization lemmas (`*_iff` API for module encapsulation) -/

theorem NfPCFAConfig.allInnate_iff {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (c : NfPCFAConfig k α S) :
    c.AllInnate ↔ ∀ i, (c.state i).isQuery = false := Iff.rfl

theorem NfPCFAConfig.isQueried_iff {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (c : NfPCFAConfig k α S) (j : Fin k) :
    c.IsQueried j ↔ ∃ (i : Fin k) (s : S i) (hne : j ≠ i), c.state i = .query s j hne := Iff.rfl

theorem NfPCFA.isAcceptingConfig_iff {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (A : NfPCFA k α S) (c : NfPCFAConfig k α S) :
    A.IsAcceptingConfig c ↔
      c.AllInnate ∧ ∃ i : Fin k, (c.state i).innateState ∈ A.accept i ∧
        A.δ i (c.state i).innateState (headSym (c.tape i)) = ∅ := Iff.rfl

theorem NfPCFA.accepts_iff {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (A : NfPCFA k α S) (ret : Bool) (w : List α) :
    A.Accepts ret w ↔
      ∃ c, Relation.ReflTransGen (A.Step ret) (A.initConfig w) c ∧ A.IsAcceptingConfig c := Iff.rfl

theorem NfPCFA.isSingleValuedKappa_iff {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (A : NfPCFA k α S) :
    A.IsSingleValuedKappa ↔ ∀ i p j s, (A.κ i p j s).Subsingleton := Iff.rfl

theorem NfPCFA.isDeterministic_iff {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (A : NfPCFA k α S) :
    A.IsDeterministic ↔ (∀ i s a, (A.δ i s a).Subsingleton) ∧ A.IsSingleValuedKappa := Iff.rfl

theorem NfPCFA.isCentralizedAt_iff {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (A : NfPCFA k α S) (c₀ : Fin k) :
    A.IsCentralizedAt c₀ ↔
      ∀ i, i ≠ c₀ → ∀ s a st d, (st, d) ∈ A.δ i s a → st.isQuery = false := Iff.rfl

theorem NfPCFA.isCentralized_iff {k : ℕ} {α : Type u} {S : Fin k → Type v}
    (A : NfPCFA k α S) :
    A.IsCentralized ↔ ∃ c₀ : Fin k, A.IsCentralizedAt c₀ := Iff.rfl

theorem mem_nfPCFAFamily_iff {det cent ret : Bool} {k : ℕ} {α : Type u} {L : Language α} :
    L ∈ nfPCFAFamily det cent ret k α ↔
      ∃ (S : Fin k → Type u) (_ : ∀ i, Finite (S i)) (A : NfPCFA k α S),
        (det = true → A.IsDeterministic) ∧
        (cent = true → A.IsCentralized) ∧
        A.language ret = L := Iff.rfl

theorem PCFAConfig.isAnsweredTarget_iff {k : ℕ} {α : Type u} {S : Type v}
    (c : PCFAConfig k α S) (j : Fin k) :
    c.IsAnsweredTarget j ↔
      (∃ s : S, c.state j = .state s) ∧
      ∃ (i : Fin k) (hne : j ≠ i), c.state i = .query j hne := Iff.rfl

theorem PCFA.isAcceptingConfig_iff {k : ℕ} {α : Type u} {S : Type v}
    (A : PCFA k α S) (c : PCFAConfig k α S) :
    A.IsAcceptingConfig c ↔
      (∀ j, ∃ s : S, c.state j = .state s) ∧
      ∃ (i : Fin k) (s : S), c.state i = .state s ∧ s ∈ A.accept i ∧
        A.δ i s .eps = ∅ ∧ A.δ i s (.sym (headSym (c.tape i))) = ∅ := Iff.rfl

theorem PCFA.accepts_iff {k : ℕ} {α : Type u} {S : Type v}
    (A : PCFA k α S) (ret : Bool) (w : List α) :
    A.Accepts ret w ↔
      ∃ c, Relation.ReflTransGen (A.Step ret) (A.initConfig w) c ∧ A.IsAcceptingConfig c := Iff.rfl

theorem PCFA.mem_language_iff {k : ℕ} {α : Type u} {S : Type v}
    (A : PCFA k α S) (ret : Bool) (w : List α) :
    w ∈ A.language ret ↔ A.Accepts ret w := Iff.rfl

theorem PCFA.isDeterministic_iff {k : ℕ} {α : Type u} {S : Type v}
    (A : PCFA k α S) :
    A.IsDeterministic ↔
      ∀ i s, (A.δ i s .eps).Subsingleton ∧
        (∀ a, (A.δ i s (.sym a)).Subsingleton) ∧
        (∀ a, (A.δ i s .eps).Nonempty → A.δ i s (.sym a) = ∅) := Iff.rfl

theorem PCFA.isCentralizedAt_iff {k : ℕ} {α : Type u} {S : Type v}
    (A : PCFA k α S) (c₀ : Fin k) :
    A.IsCentralizedAt c₀ ↔
      ∀ i, i ≠ c₀ → ∀ s x st, st ∈ A.δ i s x → st.isQuery = false := Iff.rfl

theorem PCFA.isCentralized_iff {k : ℕ} {α : Type u} {S : Type v}
    (A : PCFA k α S) :
    A.IsCentralized ↔ ∃ c₀ : Fin k, A.IsCentralizedAt c₀ := Iff.rfl

theorem mem_pcfaFamily_iff {det cent ret : Bool} {k : ℕ} {α : Type u} {L : Language α} :
    L ∈ pcfaFamily det cent ret k α ↔
      ∃ (S : Type u) (_ : Finite S) (A : PCFA k α S),
        (det = true → A.IsDeterministic) ∧
        (cent = true → A.IsCentralized) ∧
        A.language ret = L := Iff.rfl

theorem MultiHeadFA.isDeterministic_iff {k : ℕ} {α : Type u} {S : Type v}
    (M : MultiHeadFA k α S) :
    M.IsDeterministic ↔ ∀ s a, (M.δ s a).Subsingleton := Iff.rfl

theorem MultiHeadFA.step_iff {k : ℕ} {α : Type u} {S : Type v}
    (M : MultiHeadFA k α S) (c c' : MultiHeadFAConfig k α S) :
    M.Step c c' ↔
      ∃ d : Fin k → Move,
        (c'.state, d) ∈ M.δ c.state (fun i => headSym (c.tape i)) ∧
        ∀ i, c'.tape i = advanceTape (c.tape i) (d i) := Iff.rfl

theorem MultiHeadFA.isAcceptingConfig_iff {k : ℕ} {α : Type u} {S : Type v}
    (M : MultiHeadFA k α S) (c : MultiHeadFAConfig k α S) :
    M.IsAcceptingConfig c ↔
      c.state ∈ M.accept ∧ M.δ c.state (fun i => headSym (c.tape i)) = ∅ := Iff.rfl

theorem MultiHeadFA.accepts_iff {k : ℕ} {α : Type u} {S : Type v}
    (M : MultiHeadFA k α S) (w : List α) :
    M.Accepts w ↔
      ∃ c, Relation.ReflTransGen M.Step (M.initConfig w) c ∧ M.IsAcceptingConfig c := Iff.rfl

theorem mem_kNFALang_iff {k : ℕ} {α : Type u} {L : Language α} :
    L ∈ kNFALang k α ↔
      ∃ (S : Type u) (_ : Finite S) (M : MultiHeadFA k α S), M.language = L := Iff.rfl

theorem mem_kDFALang_iff {k : ℕ} {α : Type u} {L : Language α} :
    L ∈ kDFALang k α ↔
      ∃ (S : Type u) (_ : Finite S) (M : MultiHeadFA k α S),
        M.IsDeterministic ∧ M.language = L := Iff.rfl

/-! ### Degree monotonicity (adding idle components / heads) -/

/-- Lift a classical `PCFA(k)` to degree `k' ≥ k` by adding idle non-querying looping components
(requires `1 ≤ k` so `S` is inhabited by `A.init 0`). -/
def PCFA.liftDegree {k k' : ℕ} {α : Type u} {S : Type v}
    (hk : 1 ≤ k) (hkk' : k ≤ k') (A : PCFA k α S) : PCFA k' α S where
  δ i s x :=
    if h : i.val < k then
      (fun st : PCFAState k S ⟨i.val, h⟩ =>
        match st with
        | .state t => .state t
        | .query j hne =>
          .query ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkk'⟩
            (fun heq => hne (Fin.ext (by simpa using congrArg Fin.val heq)))) '' A.δ ⟨i.val, h⟩ s x
    else
      match x with
      | .eps => {.state s}
      | .sym _ => ∅
  init i := if h : i.val < k then A.init ⟨i.val, h⟩ else A.init ⟨0, hk⟩
  accept i := if h : i.val < k then A.accept ⟨i.val, h⟩ else ∅

private def liftPCFAConfig {k k' : ℕ} {α : Type u} {S : Type v}
    (hk : 1 ≤ k) (hkk' : k ≤ k') (A : PCFA k α S) (w : List α)
    (c : PCFAConfig k α S) : PCFAConfig k' α S where
  state i :=
    if h : i.val < k then
      match c.state ⟨i.val, h⟩ with
      | .state s => .state s
      | .query j hne =>
        .query ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkk'⟩
          (fun heq => hne (Fin.ext (by simpa using congrArg Fin.val heq)))
    else .state (A.init ⟨0, hk⟩)
  tape i := if h : i.val < k then c.tape ⟨i.val, h⟩ else w

private def projPCFAConfig {k k' : ℕ} {α : Type u} {S : Type v}
    (hkk' : k ≤ k') (c : PCFAConfig k' α S)
    (hbound : ∀ (i : Fin k) (j : Fin k') (hne : j ≠ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkk'⟩),
      c.state ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkk'⟩ = .query j hne → j.val < k) :
    PCFAConfig k α S where
  state i :=
    match hst : c.state ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkk'⟩ with
    | .state s => .state s
    | .query j hne =>
      .query ⟨j.val, hbound i j hne hst⟩
        (fun heq => hne (Fin.ext (by simpa using congrArg Fin.val heq)))
  tape i := c.tape ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkk'⟩

private theorem projPCFAConfig_state_eq_state {k k' : ℕ} {α : Type u} {S : Type v}
    {hkk' : k ≤ k'} {c : PCFAConfig k' α S} {hbound}
    {i : Fin k} {s : S}
    (h : c.state ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkk'⟩ = .state s) :
    (projPCFAConfig hkk' c hbound).state i = .state s := by
  unfold projPCFAConfig
  dsimp only
  split
  · rename_i s' hst; rw [h] at hst; exact congrArg PCFAState.state (PCFAState.state.inj hst.symm)
  · rename_i j hne hst; rw [h] at hst; cases hst

private theorem projPCFAConfig_state_eq_query {k k' : ℕ} {α : Type u} {S : Type v}
    {hkk' : k ≤ k'} {c : PCFAConfig k' α S} {hbound}
    {i : Fin k} {j : Fin k'} {hne : j ≠ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkk'⟩}
    (h : c.state ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkk'⟩ = .query j hne) :
    (projPCFAConfig hkk' c hbound).state i =
      .query ⟨j.val, hbound i j hne h⟩
        (fun heq => hne (Fin.ext (by simpa using congrArg Fin.val heq))) := by
  unfold projPCFAConfig
  dsimp only
  split
  · rename_i s' hst; rw [h] at hst; cases hst
  · rename_i j' hne' hst
    rw [h] at hst
    simp only [PCFAState.query.injEq]
    exact Fin.ext (congrArg Fin.val (PCFAState.query.inj hst)).symm

private theorem liftPCFAConfig_proj_state {k k' : ℕ} {α : Type u} {S : Type v}
    {hk : 1 ≤ k} {hkk' : k ≤ k'} {A : PCFA k α S} {w : List α}
    {c : PCFAConfig k' α S} {hbound} {i : Fin k'} (hi : i.val < k) :
    (liftPCFAConfig hk hkk' A w (projPCFAConfig hkk' c hbound)).state i = c.state i := by
  simp only [liftPCFAConfig, hi, ↓reduceDIte]
  cases hst : c.state ⟨i.val, Nat.lt_of_lt_of_le hi hkk'⟩ with
  | state s =>
    have hp := projPCFAConfig_state_eq_state (hkk' := hkk') (hbound := hbound)
      (i := ⟨i.val, hi⟩) hst
    rw [hp]
  | query j hne =>
    have hp := projPCFAConfig_state_eq_query (hkk' := hkk') (hbound := hbound)
      (i := ⟨i.val, hi⟩) hst
    rw [hp]

private theorem liftPCFAConfig_isAnsweredTarget {k k' : ℕ} {α : Type u} {S : Type v}
    (hk : 1 ≤ k) (hkk' : k ≤ k') (A : PCFA k α S) (w : List α)
    (c : PCFAConfig k α S) (j : Fin k') :
    (liftPCFAConfig hk hkk' A w c).IsAnsweredTarget j ↔
      ∃ hj : j.val < k, c.IsAnsweredTarget ⟨j.val, hj⟩ := by
  constructor
  · rintro ⟨⟨sj, hsj⟩, i, hne, hi⟩
    by_cases hik : i.val < k
    · simp only [liftPCFAConfig, hik, ↓reduceDIte] at hi
      cases hci : c.state ⟨i.val, hik⟩ with
      | state s => simp [hci] at hi
      | query jt hjt =>
        simp only [hci, PCFAState.query.injEq] at hi
        have hjval : jt.val = j.val := congrArg Fin.val hi
        have hjk : j.val < k := hjval ▸ jt.isLt
        refine ⟨hjk, ?_, ⟨i.val, hik⟩, ?_, ?_⟩
        · simp only [liftPCFAConfig, hjk, ↓reduceDIte] at hsj
          cases hcj : c.state ⟨j.val, hjk⟩ with
          | state s => exact ⟨s, rfl⟩
          | query _ _ => simp [hcj] at hsj
        · intro heq
          exact hne (Fin.ext (by simpa using congrArg Fin.val heq))
        · convert hci using 2
          exact Fin.ext hjval.symm
    · simp only [liftPCFAConfig, hik, ↓reduceDIte] at hi
      cases hi
  · rintro ⟨hjk, ⟨sj, hsj⟩, i, hne, hi⟩
    refine ⟨⟨sj, ?_⟩, ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkk'⟩, ?_, ?_⟩
    · simp [liftPCFAConfig, hjk, hsj]
    · intro heq
      exact hne (Fin.ext (by simpa using congrArg Fin.val heq))
    · simp only [liftPCFAConfig, i.isLt, ↓reduceDIte, hi]

private theorem liftPCFA_step_forward {k k' : ℕ} {α : Type u} {S : Type v}
    (hk : 1 ≤ k) (hkk' : k ≤ k') (A : PCFA k α S) (ret : Bool) (w : List α)
    {c₁ c₂ : PCFAConfig k α S} (hstep : A.Step ret c₁ c₂) :
    (A.liftDegree hk hkk').Step ret
      (liftPCFAConfig hk hkk' A w c₁) (liftPCFAConfig hk hkk' A w c₂) := by
  cases hstep with
  | ordinary hinn hs =>
    apply PCFA.Step.ordinary
    · intro i
      by_cases hi : i.val < k
      · rcases hinn ⟨i.val, hi⟩ with ⟨s, hsi⟩
        exact ⟨s, by simp [liftPCFAConfig, hi, hsi]⟩
      · exact ⟨A.init ⟨0, hk⟩, by simp [liftPCFAConfig, hi]⟩
    · intro i
      by_cases hi : i.val < k
      · rcases hs ⟨i.val, hi⟩ with ⟨s, hsi, hmove⟩
        refine ⟨s, by simp [liftPCFAConfig, hi, hsi], ?_⟩
        rcases hmove with ⟨hmem, htp⟩ | ⟨hmem, htp⟩
        · left
          refine ⟨?_, by simp [liftPCFAConfig, hi, htp]⟩
          simp only [PCFA.liftDegree, hi, ↓reduceDIte, liftPCFAConfig]
          exact ⟨c₂.state ⟨i.val, hi⟩, hmem, rfl⟩
        · right
          refine ⟨?_, by simp [liftPCFAConfig, hi, htp]⟩
          simp only [PCFA.liftDegree, hi, ↓reduceDIte, liftPCFAConfig]
          exact ⟨c₂.state ⟨i.val, hi⟩, hmem, rfl⟩
      · refine ⟨A.init ⟨0, hk⟩, by simp [liftPCFAConfig, hi], Or.inl ⟨?_, ?_⟩⟩
        · simp [PCFA.liftDegree, hi, liftPCFAConfig]
        · simp [liftPCFAConfig, hi]
  | comm hres htape hstate =>
    apply PCFA.Step.comm
    · rcases hres with ⟨j, hj⟩
      exact ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hkk'⟩,
        (liftPCFAConfig_isAnsweredTarget hk hkk' A w c₁ _).2 ⟨j.isLt, hj⟩⟩
    · funext i
      by_cases hi : i.val < k
      · simp [liftPCFAConfig, hi, htape]
      · simp [liftPCFAConfig, hi]
    · intro i
      by_cases hi : i.val < k
      · have htar := liftPCFAConfig_isAnsweredTarget hk hkk' A w c₁ i
        rcases hstate ⟨i.val, hi⟩ with ⟨hy, hn⟩
        constructor
        · rintro ⟨h1, h2⟩
          rcases htar.1 h2 with ⟨_, h2'⟩
          simp only [liftPCFAConfig, hi, ↓reduceDIte, PCFA.liftDegree, hy ⟨h1, h2'⟩]
        · intro hnot
          have hnot0 : ¬ (ret = true ∧ c₁.IsAnsweredTarget ⟨i.val, hi⟩) := fun ⟨h1, h2⟩ =>
            hnot ⟨h1, htar.2 ⟨hi, h2⟩⟩
          have hspec := hn hnot0
          simp only [liftPCFAConfig, hi, ↓reduceDIte]
          cases hci : c₁.state ⟨i.val, hi⟩ with
          | state s =>
            simp only [hci] at hspec
            simp [hspec]
          | query j hne =>
            simp only [hci] at hspec
            simp only [j.isLt, ↓reduceDIte]
            cases hcj : c₁.state j with
            | state sj =>
              simp only [hcj] at hspec
              simp [hspec]
            | query jt hjt =>
              simp only [hcj] at hspec
              simp [hspec]
      · constructor
        · rintro ⟨_, h2⟩
          rcases (liftPCFAConfig_isAnsweredTarget hk hkk' A w c₁ i).1 h2 with ⟨hi', _⟩
          exact absurd hi' hi
        · intro _
          simp [liftPCFAConfig, hi]

private theorem liftPCFA_step_backward {k k' : ℕ} {α : Type u} {S : Type v}
    (hk : 1 ≤ k) (hkk' : k ≤ k') (A : PCFA k α S) (ret : Bool) (w : List α)
    {c₁ : PCFAConfig k α S} {c' : PCFAConfig k' α S}
    (hstep : (A.liftDegree hk hkk').Step ret (liftPCFAConfig hk hkk' A w c₁) c') :
    ∃ c₂ : PCFAConfig k α S, c' = liftPCFAConfig hk hkk' A w c₂ ∧ A.Step ret c₁ c₂ := by
  cases hstep with
  | ordinary hinn hs =>
    have hbound : ∀ (i : Fin k) (j : Fin k')
        (hne : j ≠ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkk'⟩),
        c'.state ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkk'⟩ = .query j hne → j.val < k := by
      intro i j hne hq
      rcases hs ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkk'⟩ with ⟨s, _, hmv⟩
      have hmem : c'.state ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkk'⟩ ∈
          (A.liftDegree hk hkk').δ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkk'⟩ s .eps ∨
          c'.state ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkk'⟩ ∈
          (A.liftDegree hk hkk').δ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkk'⟩ s
            (.sym (headSym ((liftPCFAConfig hk hkk' A w c₁).tape
              ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkk'⟩))) := by
        rcases hmv with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl h1
        · exact Or.inr h1
      rcases hmem with h1 | h1 <;>
      · simp only [PCFA.liftDegree, i.isLt, ↓reduceDIte, Set.mem_image] at h1
        rcases h1 with ⟨st, _, hst⟩
        cases st with
        | state t => rw [hq] at hst; cases hst
        | query jt _ =>
          rw [hq] at hst
          have : jt.val = j.val := congrArg Fin.val (PCFAState.query.inj hst)
          exact this ▸ jt.isLt
    let c₂ : PCFAConfig k α S := projPCFAConfig hkk' c' hbound
    refine ⟨c₂, ?_, ?_⟩
    · apply PCFAConfig.ext
      · funext i
        by_cases hi : i.val < k
        · exact (liftPCFAConfig_proj_state hi).symm
        · rcases hs i with ⟨s, hsi, hmv⟩
          simp only [liftPCFAConfig, hi, ↓reduceDIte, PCFAState.state.injEq] at hsi
          rcases hmv with ⟨hmem, _⟩ | ⟨hmem, _⟩
          · simp only [PCFA.liftDegree, hi, ↓reduceDIte, Set.mem_singleton_iff] at hmem
            rw [hmem, ← hsi]
            simp [liftPCFAConfig, hi]
          · simp [PCFA.liftDegree, hi] at hmem
      · funext i
        by_cases hi : i.val < k
        · simp [liftPCFAConfig, hi, c₂, projPCFAConfig]
        · rcases hs i with ⟨s, _, hmv⟩
          rcases hmv with ⟨_, htp⟩ | ⟨hmem, _⟩
          · simp only [liftPCFAConfig, hi, ↓reduceDIte] at htp ⊢
            exact htp
          · simp [PCFA.liftDegree, hi] at hmem
    · apply PCFA.Step.ordinary
      · intro i
        rcases hinn ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkk'⟩ with ⟨s, hsi⟩
        simp only [liftPCFAConfig, i.isLt, ↓reduceDIte] at hsi
        cases hci : c₁.state i with
        | state t => exact ⟨t, rfl⟩
        | query _ _ => simp [hci] at hsi
      · intro i
        rcases hs ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkk'⟩ with ⟨s, hsi, hmv⟩
        simp only [liftPCFAConfig, i.isLt, ↓reduceDIte] at hsi hmv
        have hci : c₁.state i = .state s := by
          cases h : c₁.state i with
          | state t => simp only [h, PCFAState.state.injEq] at hsi; rw [hsi]
          | query _ _ => simp [h] at hsi
        refine ⟨s, hci, ?_⟩
        have extract : ∀ x, c'.state ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkk'⟩ ∈
            (A.liftDegree hk hkk').δ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkk'⟩ s x →
            c₂.state i ∈ A.δ i s x := by
          intro x hmem
          simp only [PCFA.liftDegree, i.isLt, ↓reduceDIte, Set.mem_image] at hmem
          rcases hmem with ⟨st, hst, heq⟩
          have hst_eq : c₂.state i = st := by
            cases st with
            | state t =>
              exact projPCFAConfig_state_eq_state heq.symm
            | query jt hjt =>
              exact projPCFAConfig_state_eq_query heq.symm
          rw [hst_eq]
          exact hst
        rcases hmv with ⟨hmem, htp⟩ | ⟨hmem, htp⟩
        · exact Or.inl ⟨extract .eps hmem, htp⟩
        · exact Or.inr ⟨extract (.sym (headSym (c₁.tape i))) hmem, htp⟩
  | comm hres htape hstate =>
    have hbound : ∀ (i : Fin k) (j : Fin k')
        (hne : j ≠ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkk'⟩),
        c'.state ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkk'⟩ = .query j hne → j.val < k := by
      intro i j hne hq
      rcases hstate ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkk'⟩ with ⟨hy, hn⟩
      by_cases hr : ret = true ∧
          (liftPCFAConfig hk hkk' A w c₁).IsAnsweredTarget
            ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkk'⟩
      · have := hy hr
        rw [hq] at this
        cases this
      · have hsi := hn hr
        simp only [liftPCFAConfig, i.isLt, ↓reduceDIte] at hsi
        cases hci : c₁.state i with
        | state s => simp [hci, hq] at hsi
        | query jt hjt =>
          simp only [hci, jt.isLt, ↓reduceDIte] at hsi
          cases hcj : c₁.state jt with
          | state sj => simp [hcj, hq] at hsi
          | query _ _ =>
            simp only [hcj] at hsi
            rw [hq] at hsi
            have : j.val = jt.val := congrArg Fin.val (PCFAState.query.inj hsi)
            exact this ▸ jt.isLt
    let c₂ : PCFAConfig k α S := projPCFAConfig hkk' c' hbound
    refine ⟨c₂, ?_, ?_⟩
    · apply PCFAConfig.ext
      · funext i
        by_cases hi : i.val < k
        · exact (liftPCFAConfig_proj_state hi).symm
        · rcases hstate i with ⟨_, hn⟩
          have hr : ¬ (ret = true ∧ (liftPCFAConfig hk hkk' A w c₁).IsAnsweredTarget i) := by
            rintro ⟨_, h2⟩
            rcases (liftPCFAConfig_isAnsweredTarget hk hkk' A w c₁ i).1 h2 with ⟨hi', _⟩
            exact hi hi'
          have hsi := hn hr
          simp only [liftPCFAConfig, hi, ↓reduceDIte] at hsi ⊢
          exact hsi
      · funext i
        by_cases hi : i.val < k
        · simp [liftPCFAConfig, hi, c₂, projPCFAConfig]
        · rw [htape]
          simp [liftPCFAConfig, hi]
    · apply PCFA.Step.comm
      · rcases hres with ⟨j, hj⟩
        rcases (liftPCFAConfig_isAnsweredTarget hk hkk' A w c₁ j).1 hj with ⟨hjk, hj'⟩
        exact ⟨⟨j.val, hjk⟩, hj'⟩
      · funext i
        simp only [c₂, projPCFAConfig, htape, liftPCFAConfig, i.isLt, ↓reduceDIte]
      · intro i
        rcases hstate ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkk'⟩ with ⟨hy, hn⟩
        have htar := liftPCFAConfig_isAnsweredTarget hk hkk' A w c₁
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkk'⟩
        constructor
        · rintro ⟨h1, h2⟩
          have hsi := hy ⟨h1, htar.2 ⟨i.isLt, h2⟩⟩
          simp only [PCFA.liftDegree, i.isLt, ↓reduceDIte] at hsi
          exact projPCFAConfig_state_eq_state hsi
        · intro hnot
          have hnot' : ¬ (ret = true ∧ (liftPCFAConfig hk hkk' A w c₁).IsAnsweredTarget
              ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkk'⟩) := by
            rintro ⟨h1, h2⟩
            rcases htar.1 h2 with ⟨_, h2'⟩
            exact hnot ⟨h1, h2'⟩
          have hsi := hn hnot'
          simp only [liftPCFAConfig, i.isLt, ↓reduceDIte] at hsi
          cases hci : c₁.state i with
          | state s =>
            simp only [hci] at hsi ⊢
            exact projPCFAConfig_state_eq_state hsi
          | query j hne =>
            simp only [hci, j.isLt, ↓reduceDIte] at hsi
            cases hcj : c₁.state j with
            | state sj =>
              simp only [hcj] at hsi ⊢
              exact projPCFAConfig_state_eq_state hsi
            | query _ _ =>
              simp only [hcj] at hsi ⊢
              exact projPCFAConfig_state_eq_query hsi

/-- Lifting a classical `PCFA(k)` to degree `k' ≥ k` preserves its accepted language. -/
theorem PCFA.language_liftDegree {k k' : ℕ} {α : Type u} {S : Type v}
    (hk : 1 ≤ k) (hkk' : k ≤ k') (A : PCFA k α S) (ret : Bool) :
    (A.liftDegree hk hkk').language ret = A.language ret := by
  ext w
  change (A.liftDegree hk hkk').Accepts ret w ↔ A.Accepts ret w
  have hinit : (A.liftDegree hk hkk').initConfig w =
      liftPCFAConfig hk hkk' A w (A.initConfig w) := by
    apply PCFAConfig.ext
    · funext i
      by_cases hi : i.val < k <;> simp [PCFA.initConfig, PCFA.liftDegree, liftPCFAConfig, hi]
    · funext i
      simp [PCFA.initConfig, liftPCFAConfig]
  constructor
  · rintro ⟨c', hreach, hacc⟩
    rw [hinit] at hreach
    have hback : ∀ c1 c2, Relation.ReflTransGen ((A.liftDegree hk hkk').Step ret) c1 c2 →
        ∀ c0, c1 = liftPCFAConfig hk hkk' A w c0 →
        ∃ c, c2 = liftPCFAConfig hk hkk' A w c ∧
          Relation.ReflTransGen (A.Step ret) c0 c := by
      intro c1 c2 hr
      induction hr with
      | refl => intro c0 h0; exact ⟨c0, h0, .refl⟩
      | tail _ hstep ih =>
        intro c0 h0
        rcases ih c0 h0 with ⟨cm, hm, hrcm⟩
        subst hm
        rcases liftPCFA_step_backward hk hkk' A ret w hstep with ⟨cn, hn, hsn⟩
        exact ⟨cn, hn, .tail hrcm hsn⟩
    rcases hback _ _ hreach (A.initConfig w) rfl with ⟨c, hc, hrc⟩
    subst hc
    refine ⟨c, hrc, ?_, ?_⟩
    · intro j
      rcases hacc.1 ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkk'⟩ with ⟨s, hs⟩
      simp only [liftPCFAConfig, j.isLt, ↓reduceDIte] at hs
      cases hcj : c.state j with
      | state t => exact ⟨t, rfl⟩
      | query _ _ => simp [hcj] at hs
    · rcases hacc.2 with ⟨i, s, hsi, hsacc, heps, hsym⟩
      by_cases hi : i.val < k
      · simp only [PCFA.liftDegree, hi, ↓reduceDIte, liftPCFAConfig] at hsi hsacc heps hsym
        have hci : c.state ⟨i.val, hi⟩ = .state s := by
          cases h : c.state ⟨i.val, hi⟩ with
          | state t => simp only [h, PCFAState.state.injEq] at hsi; rw [hsi]
          | query _ _ => simp [h] at hsi
        refine ⟨⟨i.val, hi⟩, s, hci, hsacc, ?_, ?_⟩
        · exact Set.image_eq_empty.mp heps
        · exact Set.image_eq_empty.mp hsym
      · simp [PCFA.liftDegree, hi] at hsacc
  · rintro ⟨c, hreach, hacc⟩
    have hfwd : ∀ c1 c2, Relation.ReflTransGen (A.Step ret) c1 c2 →
        Relation.ReflTransGen ((A.liftDegree hk hkk').Step ret)
          (liftPCFAConfig hk hkk' A w c1) (liftPCFAConfig hk hkk' A w c2) := by
      intro c1 c2 hr
      induction hr with
      | refl => exact .refl
      | tail _ hstep ih => exact .tail ih (liftPCFA_step_forward hk hkk' A ret w hstep)
    refine ⟨liftPCFAConfig hk hkk' A w c, ?_, ?_, ?_⟩
    · rw [hinit]
      exact hfwd _ _ hreach
    · intro j
      by_cases hj : j.val < k
      · rcases hacc.1 ⟨j.val, hj⟩ with ⟨s, hs⟩
        exact ⟨s, by simp [liftPCFAConfig, hj, hs]⟩
      · exact ⟨A.init ⟨0, hk⟩, by simp [liftPCFAConfig, hj]⟩
    · rcases hacc.2 with ⟨i, s, hsi, hsacc, heps, hsym⟩
      refine ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt hkk'⟩, s, ?_, ?_, ?_, ?_⟩
      · simp [liftPCFAConfig, hsi]
      · simp [PCFA.liftDegree, hsacc]
      · simp [PCFA.liftDegree, heps]
      · simp [PCFA.liftDegree, liftPCFAConfig, hsym]

theorem PCFA.isDeterministic_liftDegree {k k' : ℕ} {α : Type u} {S : Type v}
    (hk : 1 ≤ k) (hkk' : k ≤ k') {A : PCFA k α S} (hdet : A.IsDeterministic) :
    (A.liftDegree hk hkk').IsDeterministic := by
  intro i s
  by_cases hi : i.val < k
  · rcases hdet ⟨i.val, hi⟩ s with ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [PCFA.liftDegree, hi, ↓reduceDIte]
      exact h1.image _
    · intro a
      simp only [PCFA.liftDegree, hi, ↓reduceDIte]
      exact (h2 a).image _
    · intro a hne
      simp only [PCFA.liftDegree, hi, ↓reduceDIte] at hne ⊢
      rcases hne with ⟨_, st, hst, _⟩
      simp [h3 a ⟨st, hst⟩]
  · refine ⟨?_, ?_, ?_⟩
    · simp only [PCFA.liftDegree, hi, ↓reduceDIte]
      exact Set.subsingleton_singleton
    · intro a
      simp only [PCFA.liftDegree, hi, ↓reduceDIte]
      exact Set.subsingleton_empty
    · intro a _
      simp [PCFA.liftDegree, hi]

theorem PCFA.isCentralized_liftDegree {k k' : ℕ} {α : Type u} {S : Type v}
    (hk : 1 ≤ k) (hkk' : k ≤ k') {A : PCFA k α S} (hcent : A.IsCentralized) :
    (A.liftDegree hk hkk').IsCentralized := by
  rcases hcent with ⟨c₀, hc₀⟩
  refine ⟨⟨c₀.val, Nat.lt_of_lt_of_le c₀.isLt hkk'⟩, fun i hne s x st hmem => ?_⟩
  by_cases hi : i.val < k
  · simp only [PCFA.liftDegree, hi, ↓reduceDIte, Set.mem_image] at hmem
    rcases hmem with ⟨st₀, hst₀, rfl⟩
    have hne₀ : (⟨i.val, hi⟩ : Fin k) ≠ c₀ := fun heq =>
      hne (Fin.ext (by simpa using congrArg Fin.val heq))
    have hq := hc₀ ⟨i.val, hi⟩ hne₀ s x st₀ hst₀
    cases st₀ with
    | state _ => rfl
    | query _ _ => simp [PCFAState.isQuery] at hq
  · simp only [PCFA.liftDegree, hi, ↓reduceDIte] at hmem
    cases x with
    | eps =>
      rw [Set.mem_singleton_iff] at hmem
      rw [hmem]
      rfl
    | sym _ => exact False.elim hmem

/-- Monotonicity of classical `PCFA` language families in the degree `k ≥ 1`. -/
theorem pcfaFamily_mono_degree {det cent ret : Bool} {k k' : ℕ}
    (hk : 1 ≤ k) (hkk' : k ≤ k') (α : Type u) :
    pcfaFamily det cent ret k α ⊆ pcfaFamily det cent ret k' α := by
  rintro L ⟨S, hfin, A, hdet, hcent, hL⟩
  refine ⟨S, hfin, A.liftDegree hk hkk',
    fun hd => A.isDeterministic_liftDegree hk hkk' (hdet hd),
    fun hc => A.isCentralized_liftDegree hk hkk' (hcent hc),
    by rw [A.language_liftDegree hk hkk', hL]⟩

/-- Lift a `k`-head finite automaton to `k' ≥ k` heads by keeping the extra heads stationary. -/
def MultiHeadFA.liftDegree {k k' : ℕ} {α : Type u} {S : Type v}
    (hkk' : k ≤ k') (M : MultiHeadFA k α S) : MultiHeadFA k' α S where
  δ s a :=
    (fun p : S × (Fin k → Move) =>
      (p.1, fun i : Fin k' => if h : i.val < k then p.2 ⟨i.val, h⟩ else .stay)) ''
      M.δ s (fun i : Fin k => a ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkk'⟩)
  init := M.init
  accept := M.accept

theorem MultiHeadFA.language_liftDegree {k k' : ℕ} {α : Type u} {S : Type v}
    (hkk' : k ≤ k') (M : MultiHeadFA k α S) :
    (M.liftDegree hkk').language = M.language := by
  ext w
  change (M.liftDegree hkk').Accepts w ↔ M.Accepts w
  let liftCfg : MultiHeadFAConfig k α S → MultiHeadFAConfig k' α S := fun c =>
    { state := c.state, tape := fun i => if h : i.val < k then c.tape ⟨i.val, h⟩ else w }
  let projCfg : MultiHeadFAConfig k' α S → MultiHeadFAConfig k α S := fun c =>
    { state := c.state, tape := fun i => c.tape ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkk'⟩ }
  constructor
  · rintro ⟨c', hreach, hacc⟩
    refine ⟨projCfg c', ?_, hacc.1, ?_⟩
    · have hproj : ∀ c1 c2, Relation.ReflTransGen (M.liftDegree hkk').Step c1 c2 →
          Relation.ReflTransGen M.Step (projCfg c1) (projCfg c2) := by
        intro c1 c2 hr
        induction hr with
        | refl => exact .refl
        | tail _ hstep ih =>
          refine .tail ih ?_
          rcases hstep with ⟨d, hmem, htp⟩
          simp only [MultiHeadFA.liftDegree, Set.mem_image] at hmem
          rcases hmem with ⟨⟨s', d0⟩, hd0, hpair⟩
          rcases Prod.mk.inj hpair with ⟨hs', hd⟩
          refine ⟨d0, ?_, fun i => ?_⟩
          · rw [← hs']; exact hd0
          · have hdi : d ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkk'⟩ = d0 i := by
              rw [← hd]; simp [i.isLt]
            simpa [projCfg, hdi] using htp ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkk'⟩
      simpa [projCfg, MultiHeadFA.initConfig, MultiHeadFA.liftDegree] using hproj _ _ hreach
    · exact Set.image_eq_empty.mp hacc.2
  · rintro ⟨c, hreach, hacc⟩
    refine ⟨liftCfg c, ?_, hacc.1, ?_⟩
    · have hlift : ∀ c1 c2, Relation.ReflTransGen M.Step c1 c2 →
          Relation.ReflTransGen (M.liftDegree hkk').Step (liftCfg c1) (liftCfg c2) := by
        intro c1 c2 hr
        induction hr with
        | refl => exact .refl
        | @tail cm cn _ hstep ih =>
          refine .tail ih ?_
          rcases hstep with ⟨d0, hd0, htp⟩
          refine ⟨fun i => if h : i.val < k then d0 ⟨i.val, h⟩ else .stay, ?_, fun i => ?_⟩
          · simp only [MultiHeadFA.liftDegree, Set.mem_image]
            refine ⟨(cn.state, d0), ?_, rfl⟩
            simpa [liftCfg] using hd0
          · by_cases hi : i.val < k
            · simp [liftCfg, hi, htp ⟨i.val, hi⟩]
            · simp [liftCfg, hi]
      have hinit : liftCfg (M.initConfig w) = (M.liftDegree hkk').initConfig w := by
        apply MultiHeadFAConfig.ext
        · rfl
        · funext i
          simp [liftCfg, MultiHeadFA.initConfig]
      rw [← hinit]
      exact hlift _ _ hreach
    · simp only [MultiHeadFA.liftDegree, liftCfg]
      have : (fun i : Fin k => headSym (if h : i.val < k then c.tape ⟨i.val, h⟩ else w)) =
          (fun i : Fin k => headSym (c.tape i)) := by
        funext i; simp [i.isLt]
      rw [this, hacc.2, Set.image_empty]

theorem MultiHeadFA.isDeterministic_liftDegree {k k' : ℕ} {α : Type u} {S : Type v}
    (hkk' : k ≤ k') {M : MultiHeadFA k α S} (hdet : M.IsDeterministic) :
    (M.liftDegree hkk').IsDeterministic := by
  intro s a
  exact (hdet s _).image _

theorem kDFALang_mono_degree {k k' : ℕ} (hkk' : k ≤ k') (α : Type u) :
    kDFALang k α ⊆ kDFALang k' α := by
  rintro L ⟨S, hfin, M, hdet, hL⟩
  exact ⟨S, hfin, M.liftDegree hkk', M.isDeterministic_liftDegree hkk' hdet,
    by rw [M.language_liftDegree hkk', hL]⟩

theorem kNFALang_mono_degree {k k' : ℕ} (hkk' : k ≤ k') (α : Type u) :
    kNFALang k α ⊆ kNFALang k' α := by
  rintro L ⟨S, hfin, M, hL⟩
  exact ⟨S, hfin, M.liftDegree hkk', by rw [M.language_liftDegree hkk', hL]⟩

end Papers.arxiv_2606_26684
