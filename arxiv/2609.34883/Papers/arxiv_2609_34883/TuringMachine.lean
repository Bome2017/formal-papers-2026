module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ştefan Ciobâcă, Diana-Elena Gratie, and Dragoş-Irinel Rotariu, "The Formalization of two
Computational Models in Dafny", arXiv:2609.34883 (v1), https://arxiv.org/abs/2609.34883 (EPTCS 452,
2026, pp. 82-91, doi:10.4204/EPTCS.452.6). Original paper copyright (c) 2026 Ş. Ciobâcă,
D.E. Gratie, D.I. Rotariu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Basic

/-!
# Nondeterministic and Deterministic Turing Machines (`arXiv:2609.34883v1`, Section 3)

Formalization of the textbook 7-tuple Turing machine model and the Dafny mechanized
representations of nondeterministic and deterministic Turing machines from Section 3 of
Ciobâcă, Gratie, and Rotariu (`arXiv:2609.34883v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_34883.TuringMachine`, `Papers.arxiv_2609_34883.TuringMachine.WellFormed`,
  `Papers.arxiv_2609_34883.TuringMachine.IsDeterministic`: textbook 7-tuple
  $M = (Q, \Sigma, \Gamma, \delta, q_0, \_, F)$ and its alphabet/state invariants.
* `Papers.arxiv_2609_34883.Conclusion`, `Papers.arxiv_2609_34883.MachineControl`,
  `Papers.arxiv_2609_34883.TapeSymbol`, `Papers.arxiv_2609_34883.Configuration`:
  mechanized symbols, control locations with optional accept/reject conclusions, unbounded
  integer-indexed tapes, and machine configurations.
* `Papers.arxiv_2609_34883.Transitions`, `Papers.arxiv_2609_34883.DeterministicTransitions`,
  `Papers.arxiv_2609_34883.IsDeterministicTransitions`, `Papers.arxiv_2609_34883.ntmToDtm`,
  `Papers.arxiv_2609_34883.dtmToNtm`: nondeterministic and deterministic transition tables and
  their mutual translations and round-trip identities.
* `Papers.arxiv_2609_34883.isThereAClosedTransitionInNSteps`,
  `Papers.arxiv_2609_34883.isThereAClosedTransition`,
  `Papers.arxiv_2609_34883.isAcceptedInTM`, `Papers.arxiv_2609_34883.haltsInDTM`,
  `Papers.arxiv_2609_34883.traceExecution`, `Papers.arxiv_2609_34883.linkTransitions`:
  step-indexed reachability, halting, acceptance, rejection, deterministic multi-step tracing, and
  NTM-to-DTM behavioral equivalence theorems.

## Source correspondence

* `paper.tex`, Section 3 (, lines 133–215 and
  275–287).

## Formalization notes

* Unbounded tapes are indexed by `ℤ` so left and right head movements (`head - 1` and `head + 1`)
  are total without natural-number truncation at `0`.
-/

@[expose] public section

namespace Papers.arxiv_2609_34883

/-- Head movement direction $\{L, R\}$ of a single-tape Turing machine. -/
inductive HeadDir : Type
  /-- Move the tape head one cell to the left. -/
  | left : HeadDir
  /-- Move the tape head one cell to the right. -/
  | right : HeadDir
  deriving DecidableEq, Repr

/-- Signed integer displacement `-1` or `+1` induced by a head direction. -/
def HeadDir.offset : HeadDir → ℤ
  | .left => -1
  | .right => 1

@[simp]
theorem HeadDir.offset_left : HeadDir.left.offset = -1 := rfl

@[simp]
theorem HeadDir.offset_right : HeadDir.right.offset = 1 := rfl

/-- Textbook 7-tuple representation $M = (Q, \Sigma, \Gamma, \delta, q_0, \_, F)$ of a
nondeterministic Turing machine over control carrier `Q` and symbol carrier `Γ`. -/
structure TuringMachine (Q Γ : Type*) where
  /-- Finite set $Q$ of machine control locations. -/
  states : Finset Q
  /-- Finite set $\Sigma$ of input symbols. -/
  inputAlphabet : Finset Γ
  /-- Finite set $\Gamma$ of tape symbols. -/
  tapeAlphabet : Finset Γ
  /-- Transition function $\delta : Q \times \Gamma \to \mathcal{P}_{\mathrm{fin}}(Q \times \Gamma
  \times \{L, R\})$. -/
  delta : Q × Γ → Finset (Q × Γ × HeadDir)
  /-- Initial control location $q_0$. -/
  init : Q
  /-- Blank tape symbol $\_$. -/
  blank : Γ
  /-- Set $F$ of final control locations. -/
  accepting : Finset Q

/-- Well-formedness conditions on a textbook 7-tuple Turing machine: $Q$, $\Sigma$, and $\Gamma$
are nonempty, $\Sigma \subset \Gamma$, $q_0 \in Q$, $\_ \in \Gamma \setminus \Sigma$,
$F \subseteq Q$, and every transition stays within $Q \times \Gamma \times \{L, R\}$. -/
def TuringMachine.WellFormed {Q Γ : Type*} [DecidableEq Γ]
    (M : TuringMachine Q Γ) : Prop :=
  M.states.Nonempty ∧
    M.inputAlphabet.Nonempty ∧
    M.tapeAlphabet.Nonempty ∧
    M.inputAlphabet ⊂ M.tapeAlphabet ∧
    M.init ∈ M.states ∧
    M.blank ∈ M.tapeAlphabet \ M.inputAlphabet ∧
    M.accepting ⊆ M.states ∧
    ∀ q ∈ M.states, ∀ a ∈ M.tapeAlphabet, ∀ t ∈ M.delta (q, a),
      t.1 ∈ M.states ∧ t.2.1 ∈ M.tapeAlphabet

/-- A textbook Turing machine is deterministic when each `(q, a) ∈ Q × Γ` admits at most one
transition action. -/
def TuringMachine.IsDeterministic {Q Γ : Type*} (M : TuringMachine Q Γ) : Prop :=
  ∀ q ∈ M.states, ∀ a ∈ M.tapeAlphabet, (M.delta (q, a)).card ≤ 1

/-- Halting verdict (`Accept` or `Reject`) carried by a final control location in the mechanized
Turing machine representation. -/
inductive Conclusion : Type
  /-- Accepting halting verdict. -/
  | accept : Conclusion
  /-- Rejecting halting verdict. -/
  | reject : Conclusion
  deriving DecidableEq, Repr

/-- Mechanized control location pairing a string identifier with an optional halting conclusion
(`some .accept`, `some .reject`, or `none` for non-final control locations). -/
@[ext]
structure MachineControl where
  /-- Control location identifier. -/
  label : String
  /-- Optional halting verdict (`none` when non-final). -/
  conclusion : Option Conclusion
  deriving DecidableEq, Repr

/-- Whether a `MachineControl` carries a final halting conclusion (`Accept` or `Reject`). -/
def MachineControl.isFinal (q : MachineControl) : Bool :=
  q.conclusion.isSome

/-- Algebraic data type of tape cell symbols: either the dedicated blank cell or a non-blank
string-labeled symbol. -/
inductive TapeSymbol : Type
  /-- Empty tape cell symbol. -/
  | blank : TapeSymbol
  /-- Non-blank symbol wrapping a string label. -/
  | sym (name : String) : TapeSymbol
  deriving DecidableEq, Repr

/-- Finite set of input symbol labels (`Σ`). -/
abbrev InputSymbols : Type := Finset String

/-- Finite set of additional non-input tape symbol labels. -/
abbrev AdditionalTapeSymbols : Type := Finset String

/-- Embedded `Finset TapeSymbol` of input symbols obtained from `inputS`. -/
def inputSymbolSet (inputS : InputSymbols) : Finset TapeSymbol :=
  inputS.image TapeSymbol.sym

/-- Full `Finset TapeSymbol` of tape symbols `Γ = {_} ∪ Σ ∪ addTapeS`. -/
def tapeSymbolSet (inputS : InputSymbols) (addTapeS : AdditionalTapeSymbols) :
    Finset TapeSymbol :=
  insert TapeSymbol.blank (inputSymbolSet inputS ∪ addTapeS.image TapeSymbol.sym)

@[simp]
theorem blank_not_mem_inputSymbolSet (inputS : InputSymbols) :
    TapeSymbol.blank ∉ inputSymbolSet inputS := by
  simp [inputSymbolSet]

/-- The blank symbol always lies in `Γ \ Σ` for the mechanized tape alphabet construction. -/
theorem blank_mem_tapeSymbolSet_sdiff (inputS : InputSymbols)
    (addTapeS : AdditionalTapeSymbols) :
    TapeSymbol.blank ∈ tapeSymbolSet inputS addTapeS \ inputSymbolSet inputS := by
  simp [tapeSymbolSet]

/-- Whenever `inputS` is nonempty, `Σ` is a strict subset of `Γ` because `blank ∈ Γ \ Σ`. -/
theorem inputSymbolSet_ssubset_tapeSymbolSet (inputS : InputSymbols)
    (addTapeS : AdditionalTapeSymbols) :
    inputSymbolSet inputS ⊂ tapeSymbolSet inputS addTapeS := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro x hx
    simp [tapeSymbolSet, hx]
  · intro hEq
    have hBlank : TapeSymbol.blank ∈ tapeSymbolSet inputS addTapeS := by
      simp [tapeSymbolSet]
    rw [← hEq] at hBlank
    exact blank_not_mem_inputSymbolSet inputS hBlank

/-- Unbounded two-way Turing machine tape represented as a total function `ℤ → TapeSymbol`. -/
abbrev Tape : Type := ℤ → TapeSymbol

/-- Pointwise tape write updating cell `pos` to `s` and leaving all other cells unchanged. -/
def Tape.write (tape : Tape) (pos : ℤ) (s : TapeSymbol) : Tape :=
  fun i ↦ if i = pos then s else tape i

@[simp]
theorem Tape.write_same (tape : Tape) (pos : ℤ) (s : TapeSymbol) :
    Tape.write tape pos s pos = s := by
  simp [Tape.write]

@[simp]
theorem Tape.write_ne (tape : Tape) {pos i : ℤ} (s : TapeSymbol) (h : i ≠ pos) :
    Tape.write tape pos s i = tape i := by
  simp [Tape.write, h]

/-- Instantaneous configuration of a Turing machine storing the current control location, integer
head position, and unbounded tape. -/
@[ext]
structure Configuration where
  /-- Active control location. -/
  control : MachineControl
  /-- Current integer head index on the tape. -/
  head : ℤ
  /-- Current unbounded tape contents. -/
  tape : Tape

/-- Tape symbol currently under the head of configuration `conf`. -/
def Configuration.currentSymbol (conf : Configuration) : TapeSymbol :=
  conf.tape conf.head

/-- Transition lookup key `(control, currentSymbol)` extracted from `conf`. -/
def Configuration.key (conf : Configuration) : MachineControl × TapeSymbol :=
  (conf.control, conf.currentSymbol)

@[simp]
theorem Configuration.currentSymbol_mk (q : MachineControl) (h : ℤ) (t : Tape) :
    (Configuration.mk q h t).currentSymbol = t h := rfl

@[simp]
theorem Configuration.key_mk (q : MachineControl) (h : ℤ) (t : Tape) :
    (Configuration.mk q h t).key = (q, t h) := rfl

/-- Transition lookup key pairing a control location and read symbol. -/
abbrev TransitionKey : Type := MachineControl × TapeSymbol

/-- Single Turing machine transition action `(nextControl, writeSymbol, direction)`. -/
abbrev TransitionAction : Type := MachineControl × TapeSymbol × HeadDir

/-- Nondeterministic transition table mapping each `(control, symbol)` key to an ordered list of
available actions. -/
abbrev Transitions : Type := TransitionKey → List TransitionAction

/-- Deterministic transition partial function mapping each `(control, symbol)` key to an optional
single action. -/
abbrev DeterministicTransitions : Type := TransitionKey → Option TransitionAction

/-- Predicate testing whether a nondeterministic transition table `δ` has at most one action per
lookup key and therefore translates losslessly into a deterministic transition function. -/
def IsDeterministicTransitions (δ : Transitions) : Prop :=
  ∀ k : TransitionKey, (δ k).length ≤ 1

/-- Translate a nondeterministic transition table `δ` into a deterministic transition function by
taking the head action (if any) at each key. -/
def ntmToDtm (δ : Transitions) : DeterministicTransitions :=
  fun k ↦ (δ k).head?

/-- Embed a deterministic transition partial function `δd` into a nondeterministic transition
table with zero or one action per key. -/
def dtmToNtm (δd : DeterministicTransitions) : Transitions :=
  fun k ↦ (δd k).toList

/-- Every deterministic transition function embeds as a deterministic NTM transition table. -/
theorem dtmToNtm_isDeterministic (δd : DeterministicTransitions) :
    IsDeterministicTransitions (dtmToNtm δd) := by
  intro k
  cases h : δd k <;> simp [dtmToNtm, h]

/-- Translating a deterministic transition table to NTM and back is the identity. -/
@[simp]
theorem ntmToDtm_dtmToNtm (δd : DeterministicTransitions) :
    ntmToDtm (dtmToNtm δd) = δd := by
  funext k
  cases h : δd k <;> simp [ntmToDtm, dtmToNtm, h]

/-- Translating a deterministic NTM transition table to DTM and back recovers the exact table. -/
theorem dtmToNtm_ntmToDtm {δ : Transitions} (hDet : IsDeterministicTransitions δ) :
    dtmToNtm (ntmToDtm δ) = δ := by
  funext k
  have hk := hDet k
  cases hList : δ k with
  | nil =>
    simp [dtmToNtm, ntmToDtm, hList]
  | cons a rest =>
    have hRest : rest = [] := by
      rw [hList] at hk
      simpa using hk
    subst hRest
    simp [dtmToNtm, ntmToDtm, hList]

/-- Apply a single `TransitionAction` `(q', writeSym, dir)` to configuration `conf`: overwrite the
cell under the head, change control to `q'`, and shift the head by `dir.offset`. -/
def applyAction (conf : Configuration) (act : TransitionAction) : Configuration where
  control := act.1
  head := conf.head + act.2.2.offset
  tape := Tape.write conf.tape conf.head act.2.1

/-- Predicate checking that choice index `poz` selects an available nondeterministic branch at
`conf.key` in `δ`. -/
def isPozInTransitions (conf : Configuration) (δ : Transitions) (poz : ℕ) : Prop :=
  poz < (δ conf.key).length

/-- Execute one nondeterministic transition step from `conf` using branch index `poz`, returning
`none` if `poz` is out of range (including when `conf.key` has no transitions in `δ`). -/
def applyTransition (conf : Configuration) (δ : Transitions) (poz : ℕ) :
    Option Configuration :=
  ((δ conf.key)[poz]?).map (applyAction conf)

/-- Execute one deterministic transition step from `conf` under `δd`, returning `none` if
`conf.key` has no transition in `δd`. -/
def applyTransitionDTM (conf : Configuration) (δd : DeterministicTransitions) :
    Option Configuration :=
  (δd conf.key).map (applyAction conf)

/-- `applyTransition` returns `some` configuration if and only if `poz` is a valid branch index. -/
theorem applyTransition_isSome_iff (conf : Configuration) (δ : Transitions) (poz : ℕ) :
    (applyTransition conf δ poz).isSome ↔ isPozInTransitions conf δ poz := by
  simp [applyTransition, isPozInTransitions]

/-- Under `IsDeterministicTransitions δ`, taking some valid nondeterministic branch from `conf` is
equivalent to taking the unique deterministic step under `ntmToDtm δ`. -/
theorem exists_applyTransition_iff_applyTransitionDTM {δ : Transitions}
    (hDet : IsDeterministicTransitions δ) (conf conf' : Configuration) :
    (∃ poz : ℕ, isPozInTransitions conf δ poz ∧ applyTransition conf δ poz = some conf') ↔
      applyTransitionDTM conf (ntmToDtm δ) = some conf' := by
  have hk := hDet conf.key
  cases hList : δ conf.key with
  | nil =>
    simp [isPozInTransitions, applyTransition, applyTransitionDTM, ntmToDtm, hList]
  | cons act rest =>
    have hRest : rest = [] := by
      rw [hList] at hk
      simpa using hk
    subst hRest
    constructor
    · rintro ⟨poz, hPoz, hStep⟩
      have hZero : poz = 0 := by
        simpa [isPozInTransitions, hList] using hPoz
      subst hZero
      simpa [applyTransition, applyTransitionDTM, ntmToDtm, hList] using hStep
    · intro hStep
      refine ⟨0, ?_, ?_⟩
      · simp [isPozInTransitions, hList]
      · simpa [applyTransition, applyTransitionDTM, ntmToDtm, hList] using hStep

/-- Exact `n`-step transition predicate for nondeterministic Turing machines (`decreases n` in the
Dafny formalization). -/
def isThereAClosedTransitionInNSteps (δ : Transitions)
    (conf₁ conf₂ : Configuration) : ℕ → Prop
  | 0 => conf₁ = conf₂
  | n + 1 =>
    ∃ conf' : Configuration, ∃ poz : ℕ,
      isPozInTransitions conf₁ δ poz ∧
        applyTransition conf₁ δ poz = some conf' ∧
        isThereAClosedTransitionInNSteps δ conf' conf₂ n

@[simp]
theorem isThereAClosedTransitionInNSteps_zero (δ : Transitions)
    (conf₁ conf₂ : Configuration) :
    isThereAClosedTransitionInNSteps δ conf₁ conf₂ 0 ↔ conf₁ = conf₂ :=
  Iff.rfl

/-- Unbounded finite-path reachability predicate for nondeterministic Turing machines. -/
def isThereAClosedTransition (δ : Transitions)
    (conf₁ conf₂ : Configuration) : Prop :=
  ∃ n : ℕ, isThereAClosedTransitionInNSteps δ conf₁ conf₂ n

/-- Exact `n`-step transition predicate for deterministic Turing machines. -/
def isThereAClosedTransitionInNStepsForDTM (δd : DeterministicTransitions)
    (conf₁ conf₂ : Configuration) : ℕ → Prop
  | 0 => conf₁ = conf₂
  | n + 1 =>
    ∃ conf' : Configuration,
      applyTransitionDTM conf₁ δd = some conf' ∧
        isThereAClosedTransitionInNStepsForDTM δd conf' conf₂ n

@[simp]
theorem isThereAClosedTransitionInNStepsForDTM_zero (δd : DeterministicTransitions)
    (conf₁ conf₂ : Configuration) :
    isThereAClosedTransitionInNStepsForDTM δd conf₁ conf₂ 0 ↔ conf₁ = conf₂ :=
  Iff.rfl

/-- Unbounded finite-path reachability predicate for deterministic Turing machines. -/
def isThereAClosedTransitionDTM (δd : DeterministicTransitions)
    (conf₁ conf₂ : Configuration) : Prop :=
  ∃ n : ℕ, isThereAClosedTransitionInNStepsForDTM δd conf₁ conf₂ n

/-- Concatenate an `n`-step NTM transition path with an `m`-step NTM transition path. -/
theorem isThereAClosedTransitionInNSteps_append {δ : Transitions}
    {c₁ c₂ c₃ : Configuration} {n m : ℕ}
    (h₁ : isThereAClosedTransitionInNSteps δ c₁ c₂ n)
    (h₂ : isThereAClosedTransitionInNSteps δ c₂ c₃ m) :
    isThereAClosedTransitionInNSteps δ c₁ c₃ (n + m) := by
  induction n generalizing c₁ with
  | zero =>
    rcases h₁ with rfl
    simpa using h₂
  | succ n ih =>
    rcases h₁ with ⟨c', poz, hPoz, hStep, hRest⟩
    have hCombined := ih hRest
    rw [Nat.succ_add]
    exact ⟨c', poz, hPoz, hStep, hCombined⟩

/-- Concatenate an `n`-step DTM transition path with an `m`-step DTM transition path. -/
theorem isThereAClosedTransitionInNStepsForDTM_append {δd : DeterministicTransitions}
    {c₁ c₂ c₃ : Configuration} {n m : ℕ}
    (h₁ : isThereAClosedTransitionInNStepsForDTM δd c₁ c₂ n)
    (h₂ : isThereAClosedTransitionInNStepsForDTM δd c₂ c₃ m) :
    isThereAClosedTransitionInNStepsForDTM δd c₁ c₃ (n + m) := by
  induction n generalizing c₁ with
  | zero =>
    rcases h₁ with rfl
    simpa using h₂
  | succ n ih =>
    rcases h₁ with ⟨c', hStep, hRest⟩
    have hCombined := ih hRest
    rw [Nat.succ_add]
    exact ⟨c', hStep, hCombined⟩

/-- Append a single final deterministic step onto an `n`-step DTM transition path (`LinkTransitions`
in the Dafny development). -/
theorem linkTransitions {δd : DeterministicTransitions}
    {initCfg midCfg haltCfg : Configuration} {steps : ℕ}
    (hTrace : isThereAClosedTransitionInNStepsForDTM δd initCfg midCfg steps)
    (hLast : applyTransitionDTM midCfg δd = some haltCfg) :
    isThereAClosedTransitionInNStepsForDTM δd initCfg haltCfg (steps + 1) :=
  isThereAClosedTransitionInNStepsForDTM_append hTrace ⟨haltCfg, hLast, rfl⟩

/-- Executable `steps`-fold deterministic simulation (`TraceExecution` in the Dafny development),
returning `some midCfg` when `steps` transitions succeed from `conf`. -/
def traceExecution (δd : DeterministicTransitions) (conf : Configuration) :
    ℕ → Option Configuration
  | 0 => some conf
  | n + 1 =>
    match applyTransitionDTM conf δd with
    | some conf' => traceExecution δd conf' n
    | none => none

@[simp]
theorem traceExecution_zero (δd : DeterministicTransitions) (conf : Configuration) :
    traceExecution δd conf 0 = some conf := rfl

/-- `traceExecution` computes `some conf₂` in `n` steps if and only if
`isThereAClosedTransitionInNStepsForDTM δd conf₁ conf₂ n` holds. -/
theorem traceExecution_eq_some_iff (δd : DeterministicTransitions)
    (conf₁ conf₂ : Configuration) (n : ℕ) :
    traceExecution δd conf₁ n = some conf₂ ↔
      isThereAClosedTransitionInNStepsForDTM δd conf₁ conf₂ n := by
  induction n generalizing conf₁ with
  | zero =>
    simp [traceExecution, eq_comm]
  | succ n ih =>
    simp only [traceExecution, isThereAClosedTransitionInNStepsForDTM]
    cases hStep : applyTransitionDTM conf₁ δd with
    | none =>
      simp
    | some conf' =>
      simp [ih]

/-- Deterministic `n`-step reachability uniquely determines the resulting configuration. -/
theorem isThereAClosedTransitionInNStepsForDTM_unique {δd : DeterministicTransitions}
    {c c₁ c₂ : Configuration} {n : ℕ}
    (h₁ : isThereAClosedTransitionInNStepsForDTM δd c c₁ n)
    (h₂ : isThereAClosedTransitionInNStepsForDTM δd c c₂ n) :
    c₁ = c₂ := by
  rw [← traceExecution_eq_some_iff] at h₁ h₂
  exact Option.some.inj (h₁.symm.trans h₂)

/-- Initial tape placing `input[i]` at integer cell `i` for `0 ≤ i < input.length` and `blank` on
all other cells. -/
def initialTape (input : List String) : Tape :=
  fun pos ↦
    if 0 ≤ pos then
      match input[pos.toNat]? with
      | some s => TapeSymbol.sym s
      | none => TapeSymbol.blank
    else
      TapeSymbol.blank

@[simp]
theorem initialTape_neg (input : List String) {pos : ℤ} (hNeg : pos < 0) :
    initialTape input pos = TapeSymbol.blank := by
  have hNotNonneg : ¬ (0 ≤ pos) := not_le.mpr hNeg
  simp [initialTape, hNotNonneg]

@[simp]
theorem initialTape_of_lt (input : List String) {k : ℕ} (hk : k < input.length) :
    initialTape input (k : ℤ) = TapeSymbol.sym input[k] := by
  simp [initialTape, hk]

@[simp]
theorem initialTape_of_le (input : List String) {k : ℕ} (hk : input.length ≤ k) :
    initialTape input (k : ℤ) = TapeSymbol.blank := by
  have hNone : input[k]? = none := List.getElem?_eq_none hk
  simp [initialTape, hNone]

/-- Initial Turing machine configuration for `input` starting in control `q0` with head at `0`. -/
def initialConfiguration (input : List String) (q0 : MachineControl) : Configuration where
  control := q0
  head := 0
  tape := initialTape input

/-- Predicate checking that `conf` has reached a final halting control (`conclusion.isSome`). -/
def isConfHalted (conf : Configuration) : Prop :=
  conf.control.conclusion.isSome = true

/-- Predicate checking that `conf` is in an accepting final control (`some .accept`). -/
def isConfAccepted (conf : Configuration) : Prop :=
  conf.control.conclusion = some Conclusion.accept

/-- Predicate checking that `conf` is in a rejecting final control (`some .reject`). -/
def isConfRejected (conf : Configuration) : Prop :=
  conf.control.conclusion = some Conclusion.reject

/-- An accepting configuration is halted. -/
theorem isConfHalted_of_isConfAccepted {conf : Configuration} (h : isConfAccepted conf) :
    isConfHalted conf := by
  have hc : conf.control.conclusion = some Conclusion.accept := h
  rw [isConfHalted, hc]
  rfl

/-- A rejecting configuration is halted. -/
theorem isConfHalted_of_isConfRejected {conf : Configuration} (h : isConfRejected conf) :
    isConfHalted conf := by
  have hc : conf.control.conclusion = some Conclusion.reject := h
  rw [isConfHalted, hc]
  rfl

/-- Halting predicate for a nondeterministic Turing machine on `input`. -/
def haltsInTM (δ : Transitions) (q0 : MachineControl)
    (_inputS : InputSymbols) (_addTapeS : AdditionalTapeSymbols)
    (input : List String) : Prop :=
  ∃ conf : Configuration,
    isConfHalted conf ∧
      isThereAClosedTransition δ (initialConfiguration input q0) conf

/-- Acceptance predicate (`isAcceptedInTM`) for a nondeterministic Turing machine on `input`. -/
def isAcceptedInTM (δ : Transitions) (q0 : MachineControl)
    (_inputS : InputSymbols) (_addTapeS : AdditionalTapeSymbols)
    (input : List String) : Prop :=
  ∃ conf : Configuration,
    isConfAccepted conf ∧
      isThereAClosedTransition δ (initialConfiguration input q0) conf

/-- Rejection predicate for a nondeterministic Turing machine on `input`. -/
def isRejectedInTM (δ : Transitions) (q0 : MachineControl)
    (_inputS : InputSymbols) (_addTapeS : AdditionalTapeSymbols)
    (input : List String) : Prop :=
  ∃ conf : Configuration,
    isConfRejected conf ∧
      isThereAClosedTransition δ (initialConfiguration input q0) conf

/-- Halting predicate (`haltsInDTM`) for a deterministic Turing machine on `input`. -/
def haltsInDTM (δd : DeterministicTransitions) (q0 : MachineControl)
    (_inputS : InputSymbols) (_addTapeS : AdditionalTapeSymbols)
    (input : List String) : Prop :=
  ∃ conf : Configuration,
    isConfHalted conf ∧
      isThereAClosedTransitionDTM δd (initialConfiguration input q0) conf

/-- Acceptance predicate for a deterministic Turing machine on `input`. -/
def isAcceptedInDTM (δd : DeterministicTransitions) (q0 : MachineControl)
    (_inputS : InputSymbols) (_addTapeS : AdditionalTapeSymbols)
    (input : List String) : Prop :=
  ∃ conf : Configuration,
    isConfAccepted conf ∧
      isThereAClosedTransitionDTM δd (initialConfiguration input q0) conf

/-- Rejection predicate for a deterministic Turing machine on `input`. -/
def isRejectedInDTM (δd : DeterministicTransitions) (q0 : MachineControl)
    (_inputS : InputSymbols) (_addTapeS : AdditionalTapeSymbols)
    (input : List String) : Prop :=
  ∃ conf : Configuration,
    isConfRejected conf ∧
      isThereAClosedTransitionDTM δd (initialConfiguration input q0) conf

/-- Under `IsDeterministicTransitions δ`, `n`-step NTM reachability coincides with `n`-step DTM
reachability under `ntmToDtm δ`. -/
theorem isThereAClosedTransitionInNSteps_iff_dtm {δ : Transitions}
    (hDet : IsDeterministicTransitions δ)
    (conf₁ conf₂ : Configuration) (n : ℕ) :
    isThereAClosedTransitionInNSteps δ conf₁ conf₂ n ↔
      isThereAClosedTransitionInNStepsForDTM (ntmToDtm δ) conf₁ conf₂ n := by
  induction n generalizing conf₁ with
  | zero => rfl
  | succ n ih =>
    simp only [isThereAClosedTransitionInNSteps, isThereAClosedTransitionInNStepsForDTM]
    constructor
    · rintro ⟨conf', poz, hPoz, hStep, hRest⟩
      have hStepDtm :=
        (exists_applyTransition_iff_applyTransitionDTM hDet conf₁ conf').mp ⟨poz, hPoz, hStep⟩
      exact ⟨conf', hStepDtm, (ih conf').mp hRest⟩
    · rintro ⟨conf', hStepDtm, hRest⟩
      rcases (exists_applyTransition_iff_applyTransitionDTM hDet conf₁ conf').mpr hStepDtm with
        ⟨poz, hPoz, hStep⟩
      exact ⟨conf', poz, hPoz, hStep, (ih conf').mpr hRest⟩

/-- Under `IsDeterministicTransitions δ`, unbounded finite-path NTM reachability coincides with
DTM reachability under `ntmToDtm δ`. -/
theorem isThereAClosedTransition_iff_dtm {δ : Transitions}
    (hDet : IsDeterministicTransitions δ) (conf₁ conf₂ : Configuration) :
    isThereAClosedTransition δ conf₁ conf₂ ↔
      isThereAClosedTransitionDTM (ntmToDtm δ) conf₁ conf₂ :=
  exists_congr fun n ↦ isThereAClosedTransitionInNSteps_iff_dtm hDet conf₁ conf₂ n

/-- Equivalence of halting between a deterministic NTM `δ` and its translated DTM `ntmToDtm δ`. -/
theorem haltsInTM_iff_haltsInDTM {δ : Transitions}
    (hDet : IsDeterministicTransitions δ) (q0 : MachineControl)
    (inputS : InputSymbols) (addTapeS : AdditionalTapeSymbols) (input : List String) :
    haltsInTM δ q0 inputS addTapeS input ↔
      haltsInDTM (ntmToDtm δ) q0 inputS addTapeS input :=
  exists_congr fun conf ↦ and_congr_right fun _ ↦
    isThereAClosedTransition_iff_dtm hDet (initialConfiguration input q0) conf

/-- Equivalence of acceptance between a deterministic NTM `δ` and its translated DTM
`ntmToDtm δ`. -/
theorem isAcceptedInTM_iff_isAcceptedInDTM {δ : Transitions}
    (hDet : IsDeterministicTransitions δ) (q0 : MachineControl)
    (inputS : InputSymbols) (addTapeS : AdditionalTapeSymbols) (input : List String) :
    isAcceptedInTM δ q0 inputS addTapeS input ↔
      isAcceptedInDTM (ntmToDtm δ) q0 inputS addTapeS input :=
  exists_congr fun conf ↦ and_congr_right fun _ ↦
    isThereAClosedTransition_iff_dtm hDet (initialConfiguration input q0) conf

/-- Equivalence of rejection between a deterministic NTM `δ` and its translated DTM
`ntmToDtm δ`. -/
theorem isRejectedInTM_iff_isRejectedInDTM {δ : Transitions}
    (hDet : IsDeterministicTransitions δ) (q0 : MachineControl)
    (inputS : InputSymbols) (addTapeS : AdditionalTapeSymbols) (input : List String) :
    isRejectedInTM δ q0 inputS addTapeS input ↔
      isRejectedInDTM (ntmToDtm δ) q0 inputS addTapeS input :=
  exists_congr fun conf ↦ and_congr_right fun _ ↦
    isThereAClosedTransition_iff_dtm hDet (initialConfiguration input q0) conf

/-- Embed a mechanized Turing machine specification into the textbook 7-tuple carrier
`TuringMachine MachineControl TapeSymbol`. -/
def toTextbookTM (controls : Finset MachineControl) (inputS : InputSymbols)
    (addTapeS : AdditionalTapeSymbols) (δ : Transitions) (q0 : MachineControl) :
    TuringMachine MachineControl TapeSymbol where
  states := controls
  inputAlphabet := inputSymbolSet inputS
  tapeAlphabet := tapeSymbolSet inputS addTapeS
  delta := fun k ↦ (δ k).toFinset
  init := q0
  blank := TapeSymbol.blank
  accepting := controls.filter fun q ↦ q.isFinal

/-- A mechanized Turing machine with nonempty input alphabet, initial control in `controls`, and
closed transitions produces a well-formed textbook 7-tuple `TuringMachine`. -/
theorem toTextbookTM_wellFormed {controls : Finset MachineControl}
    {inputS : InputSymbols} {addTapeS : AdditionalTapeSymbols}
    {δ : Transitions} {q0 : MachineControl}
    (hInput : inputS.Nonempty) (hq0 : q0 ∈ controls)
    (hClosed : ∀ q ∈ controls, ∀ a ∈ tapeSymbolSet inputS addTapeS,
      ∀ act ∈ δ (q, a), act.1 ∈ controls ∧ act.2.1 ∈ tapeSymbolSet inputS addTapeS) :
    (toTextbookTM controls inputS addTapeS δ q0).WellFormed := by
  refine ⟨⟨q0, hq0⟩, ?_, ?_, inputSymbolSet_ssubset_tapeSymbolSet inputS addTapeS, hq0,
    blank_mem_tapeSymbolSet_sdiff inputS addTapeS, Finset.filter_subset _ _, ?_⟩
  · rcases hInput with ⟨s, hs⟩
    exact ⟨TapeSymbol.sym s, Finset.mem_image_of_mem _ hs⟩
  · exact ⟨TapeSymbol.blank, Finset.mem_insert_self _ _⟩
  · intro q hq a ha act hAct
    exact hClosed q hq a ha act (List.mem_toFinset.mp hAct)

/-- Any mechanized transition table satisfying `IsDeterministicTransitions` induces a
deterministic textbook 7-tuple `TuringMachine`. -/
theorem toTextbookTM_isDeterministic (controls : Finset MachineControl)
    (inputS : InputSymbols) (addTapeS : AdditionalTapeSymbols)
    {δ : Transitions} (hDet : IsDeterministicTransitions δ) (q0 : MachineControl) :
    (toTextbookTM controls inputS addTapeS δ q0).IsDeterministic := by
  intro q _ a _
  exact (List.toFinset_card_le (δ (q, a))).trans (hDet (q, a))

/-- Unfolding equation for `tapeSymbolSet`. -/
theorem tapeSymbolSet_def (inputS : InputSymbols) (addTapeS : AdditionalTapeSymbols) :
    tapeSymbolSet inputS addTapeS =
      insert TapeSymbol.blank (inputSymbolSet inputS ∪ addTapeS.image TapeSymbol.sym) := rfl

/-- Unfolding equation for `Configuration.currentSymbol`. -/
theorem Configuration.currentSymbol_def (conf : Configuration) :
    conf.currentSymbol = conf.tape conf.head := rfl

/-- Unfolding equation for `Configuration.key`. -/
theorem Configuration.key_def (conf : Configuration) :
    conf.key = (conf.control, conf.currentSymbol) := rfl

@[simp]
theorem ntmToDtm_apply (δ : Transitions) (k : TransitionKey) :
    ntmToDtm δ k = (δ k).head? := rfl

@[simp]
theorem applyAction_control (conf : Configuration) (act : TransitionAction) :
    (applyAction conf act).control = act.1 := rfl

@[simp]
theorem applyAction_head (conf : Configuration) (act : TransitionAction) :
    (applyAction conf act).head = conf.head + act.2.2.offset := rfl

@[simp]
theorem applyAction_tape (conf : Configuration) (act : TransitionAction) :
    (applyAction conf act).tape = Tape.write conf.tape conf.head act.2.1 := rfl

/-- Unfolding equation for `applyTransitionDTM`. -/
theorem applyTransitionDTM_def (conf : Configuration) (δd : DeterministicTransitions) :
    applyTransitionDTM conf δd = (δd conf.key).map (applyAction conf) := rfl

@[simp]
theorem traceExecution_succ (δd : DeterministicTransitions) (conf : Configuration) (n : ℕ) :
    traceExecution δd conf (n + 1) =
      match applyTransitionDTM conf δd with
      | some conf' => traceExecution δd conf' n
      | none => none := rfl

/-- Pointwise evaluation equation for `initialTape`. -/
theorem initialTape_apply (input : List String) (pos : ℤ) :
    initialTape input pos =
      if 0 ≤ pos then
        match input[pos.toNat]? with
        | some s => TapeSymbol.sym s
        | none => TapeSymbol.blank
      else
        TapeSymbol.blank := rfl

@[simp]
theorem initialConfiguration_control (input : List String) (q0 : MachineControl) :
    (initialConfiguration input q0).control = q0 := rfl

@[simp]
theorem initialConfiguration_head (input : List String) (q0 : MachineControl) :
    (initialConfiguration input q0).head = 0 := rfl

@[simp]
theorem initialConfiguration_tape (input : List String) (q0 : MachineControl) :
    (initialConfiguration input q0).tape = initialTape input := rfl

@[simp]
theorem initialConfiguration_currentSymbol (input : List String) (q0 : MachineControl) :
    (initialConfiguration input q0).currentSymbol = initialTape input 0 := rfl

@[simp]
theorem initialConfiguration_key (input : List String) (q0 : MachineControl) :
    (initialConfiguration input q0).key = (q0, initialTape input 0) := rfl

@[simp]
theorem isPozInTransitions_iff (conf : Configuration) (δ : Transitions) (poz : ℕ) :
    isPozInTransitions conf δ poz ↔ poz < (δ conf.key).length := Iff.rfl

@[simp]
theorem isConfHalted_iff (conf : Configuration) :
    isConfHalted conf ↔ conf.control.conclusion.isSome = true := Iff.rfl

@[simp]
theorem isConfAccepted_iff (conf : Configuration) :
    isConfAccepted conf ↔ conf.control.conclusion = some Conclusion.accept := Iff.rfl

@[simp]
theorem isConfRejected_iff (conf : Configuration) :
    isConfRejected conf ↔ conf.control.conclusion = some Conclusion.reject := Iff.rfl

/-- Zero-step closed transition from any configuration to itself in an NTM. -/
theorem isThereAClosedTransitionInNSteps_refl (δ : Transitions) (conf : Configuration) :
    isThereAClosedTransitionInNSteps δ conf conf 0 := rfl

/-- Reflexivity of `isThereAClosedTransition` on any configuration. -/
theorem isThereAClosedTransition_refl (δ : Transitions) (conf : Configuration) :
    isThereAClosedTransition δ conf conf := ⟨0, rfl⟩

/-- Reflexivity of `isThereAClosedTransitionDTM` on any configuration. -/
theorem isThereAClosedTransitionDTM_refl (δd : DeterministicTransitions) (conf : Configuration) :
    isThereAClosedTransitionDTM δd conf conf := ⟨0, rfl⟩

end Papers.arxiv_2609_34883

end
