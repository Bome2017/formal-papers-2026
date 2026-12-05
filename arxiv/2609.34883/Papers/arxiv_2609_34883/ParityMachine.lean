module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ştefan Ciobâcă, Diana-Elena Gratie, and Dragoş-Irinel Rotariu, "The Formalization of two
Computational Models in Dafny", arXiv:2609.34883 (v1), https://arxiv.org/abs/2609.34883 (EPTCS 452,
2026, pp. 82-91, doi:10.4204/EPTCS.452.6). Original paper copyright (c) 2026 Ş. Ciobâcă,
D.E. Gratie, D.I. Rotariu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic.Linarith
public import Papers.arxiv_2609_34883.TuringMachine

/-!
# Parity Turing Machine and Termination Proof (`arXiv:2609.34883v1`, Section 3, Figure 1)

Formalization of the Figure 1 parity-of-ones Turing machine, its NTM-to-DTM translation,
intermediate execution trace, `CorrectInputHalts` termination proof, even/odd acceptance and
rejection characterization, and polynomial-time step bound from Section 3 of Ciobâcă, Gratie, and
Rotariu (`arXiv:2609.34883v1`).

## Main declarations

* `Papers.arxiv_2609_34883.parityTransitions`, `Papers.arxiv_2609_34883.parityDTM`,
  `Papers.arxiv_2609_34883.parityTextbookTM`: the Figure 1 Turing machine in nondeterministic,
  deterministic, and textbook 7-tuple forms.
* `Papers.arxiv_2609_34883.parityTransitions_isDeterministic`,
  `Papers.arxiv_2609_34883.parityTextbookTM_wellFormed`: proofs that the Figure 1 transition
  table is deterministic and satisfies all textbook 7-tuple invariants.
* `Papers.arxiv_2609_34883.correctInputHalts`,
  `Papers.arxiv_2609_34883.parityDTM_halts_in_exact_steps`,
  `Papers.arxiv_2609_34883.parityDTM_accepts_iff_even`,
  `Papers.arxiv_2609_34883.parityDTM_rejects_iff_odd`: termination in `|input| + 1` steps and
  exact parity recognition for unary `"1"`-strings.
* `Papers.arxiv_2609_34883.HaltsInPolySteps`,
  `Papers.arxiv_2609_34883.parityDTM_haltsInPolySteps`: polynomial-time halting predicate and
  linear-time witness for the Figure 1 machine.

## Source correspondence

* `paper.tex`, Section 3 (, Figure 1 at lines
  217–247, polynomial-time discussion at lines 249–251, and `CorrectInputHalts` at lines 253–288).
-/

@[expose] public section

namespace Papers.arxiv_2609_34883

/-- Initial even-parity control location $q_0$ of Figure 1. -/
def q0Control : MachineControl := ⟨"q0", none⟩

/-- Odd-parity control location $q_1$ of Figure 1. -/
def q1Control : MachineControl := ⟨"q1", none⟩

/-- Accepting halting control location $q_{\mathrm{acc}}$ of Figure 1. -/
def qAccControl : MachineControl := ⟨"qacc", some Conclusion.accept⟩

/-- Rejecting halting control location $q_{\mathrm{rej}}$ of Figure 1. -/
def qRejControl : MachineControl := ⟨"qrej", some Conclusion.reject⟩

/-- Unary input symbol `"1"` on the tape. -/
def oneSymbol : TapeSymbol := TapeSymbol.sym "1"

/-- Finite control set $\{q_0, q_1, q_{\mathrm{acc}}, q_{\mathrm{rej}}\}$ of Figure 1. -/
def parityControls : Finset MachineControl :=
  {q0Control, q1Control, qAccControl, qRejControl}

/-- Input alphabet $\Sigma = \{\text{"1"}\}$ of the Figure 1 machine. -/
def parityInputS : InputSymbols := {"1"}

/-- Additional non-input non-blank tape symbols ($\emptyset$) of the Figure 1 machine. -/
def parityAddTapeS : AdditionalTapeSymbols := ∅

/-- Nondeterministic transition table of the Figure 1 Turing machine:
* $(q_0, \square) \to (q_{\mathrm{acc}}, \square, R)$,
* $(q_1, \square) \to (q_{\mathrm{rej}}, \square, R)$,
* $(q_0, 1) \to (q_1, \square, R)$,
* $(q_1, 1) \to (q_0, \square, R)$. -/
def parityTransitions : Transitions := fun key ↦
  if key = (q0Control, TapeSymbol.blank) then
    [(qAccControl, TapeSymbol.blank, HeadDir.right)]
  else if key = (q1Control, TapeSymbol.blank) then
    [(qRejControl, TapeSymbol.blank, HeadDir.right)]
  else if key = (q0Control, oneSymbol) then
    [(q1Control, TapeSymbol.blank, HeadDir.right)]
  else if key = (q1Control, oneSymbol) then
    [(q0Control, TapeSymbol.blank, HeadDir.right)]
  else
    []

/-- The Figure 1 nondeterministic transition table has at most one action per key and therefore
translates validly into `DeterministicTransitions`. -/
theorem parityTransitions_isDeterministic :
    IsDeterministicTransitions parityTransitions := by
  intro k
  unfold parityTransitions
  split_ifs <;> simp

/-- Deterministic transition function of the Figure 1 Turing machine obtained via `ntmToDtm`. -/
def parityDTM : DeterministicTransitions :=
  ntmToDtm parityTransitions

@[simp]
theorem parityDTM_q0_blank :
    parityDTM (q0Control, TapeSymbol.blank) =
      some (qAccControl, TapeSymbol.blank, HeadDir.right) := by
  decide

@[simp]
theorem parityDTM_q1_blank :
    parityDTM (q1Control, TapeSymbol.blank) =
      some (qRejControl, TapeSymbol.blank, HeadDir.right) := by
  decide

@[simp]
theorem parityDTM_q0_one :
    parityDTM (q0Control, oneSymbol) =
      some (q1Control, TapeSymbol.blank, HeadDir.right) := by
  decide

@[simp]
theorem parityDTM_q1_one :
    parityDTM (q1Control, oneSymbol) =
      some (q0Control, TapeSymbol.blank, HeadDir.right) := by
  decide

@[simp]
theorem parityDTM_qAcc (s : TapeSymbol) :
    parityDTM (qAccControl, s) = none := by
  have hq0 : qAccControl ≠ q0Control := by decide
  have hq1 : qAccControl ≠ q1Control := by decide
  simp [parityDTM, parityTransitions, hq0, hq1]

@[simp]
theorem parityDTM_qRej (s : TapeSymbol) :
    parityDTM (qRejControl, s) = none := by
  have hq0 : qRejControl ≠ q0Control := by decide
  have hq1 : qRejControl ≠ q1Control := by decide
  simp [parityDTM, parityTransitions, hq0, hq1]

/-- Textbook 7-tuple instantiation of the Figure 1 Turing machine. -/
def parityTextbookTM : TuringMachine MachineControl TapeSymbol :=
  toTextbookTM parityControls parityInputS parityAddTapeS parityTransitions q0Control

/-- The Figure 1 textbook 7-tuple satisfies all alphabet, blank, initial-control, final-control,
and transition-closure requirements of `TuringMachine.WellFormed`. -/
theorem parityTextbookTM_wellFormed : parityTextbookTM.WellFormed := by
  apply toTextbookTM_wellFormed
  · exact ⟨"1", by simp [parityInputS]⟩
  · simp [parityControls]
  · intro q hq a ha act hAct
    unfold parityTransitions at hAct
    split_ifs at hAct with h1 h2 h3 h4
    · simp only [List.mem_singleton] at hAct
      subst hAct
      simp [parityControls, tapeSymbolSet_def]
    · simp only [List.mem_singleton] at hAct
      subst hAct
      simp [parityControls, tapeSymbolSet_def]
    · simp only [List.mem_singleton] at hAct
      subst hAct
      simp [parityControls, tapeSymbolSet_def]
    · simp only [List.mem_singleton] at hAct
      subst hAct
      simp [parityControls, tapeSymbolSet_def]
    · simp at hAct

/-- The Figure 1 textbook 7-tuple is deterministic. -/
theorem parityTextbookTM_isDeterministic : parityTextbookTM.IsDeterministic :=
  toTextbookTM_isDeterministic parityControls parityInputS parityAddTapeS
    parityTransitions_isDeterministic q0Control

/-- Valid unary input predicate (`isInputCorrect`): every symbol in `input` equals `"1"`. -/
def isInputCorrect (input : List String) : Prop :=
  ∀ s ∈ input, s = "1"

/-- Replicating `"1"` `k` times yields a valid input for the Figure 1 machine. -/
theorem isInputCorrect_replicate (k : ℕ) :
    isInputCorrect (List.replicate k "1") := by
  intro s hs
  exact List.eq_of_mem_replicate hs

/-- Control location of the Figure 1 machine after scanning `k` ones: `q0` for even `k` and `q1`
for odd `k`. -/
def parityMidControl (k : ℕ) : MachineControl :=
  if k % 2 = 0 then q0Control else q1Control

/-- Tape contents of the Figure 1 machine after erasing the first `k` cells to `blank`. -/
def parityMidTape (input : List String) (k : ℕ) : Tape :=
  fun pos ↦ if pos < (k : ℤ) then TapeSymbol.blank else initialTape input pos

/-- Intermediate configuration of the Figure 1 machine after scanning `k` symbols of `input`. -/
def parityMidConfig (input : List String) (k : ℕ) : Configuration where
  control := parityMidControl k
  head := (k : ℤ)
  tape := parityMidTape input k

/-- Final halting configuration reached by the Figure 1 machine after `input.length + 1` steps. -/
def parityHaltConfig (input : List String) : Configuration where
  control := if input.length % 2 = 0 then qAccControl else qRejControl
  head := (input.length : ℤ) + 1
  tape := fun _ ↦ TapeSymbol.blank

private theorem parityMidConfig_zero (input : List String) :
    parityMidConfig input 0 = initialConfiguration input q0Control := by
  apply Configuration.ext
  · rfl
  · rfl
  · funext pos
    change (if pos < 0 then TapeSymbol.blank else initialTape input pos) = initialTape input pos
    split_ifs with hNeg
    · exact (initialTape_neg input hNeg).symm
    · rfl

private theorem parityStep_mid {input : List String} (hValid : isInputCorrect input)
    {k : ℕ} (hk : k < input.length) :
    applyTransitionDTM (parityMidConfig input k) parityDTM =
      some (parityMidConfig input (k + 1)) := by
  have hSym : input[k] = "1" := hValid input[k] (List.getElem_mem hk)
  have hRead : (parityMidConfig input k).currentSymbol = oneSymbol := by
    simp [Configuration.currentSymbol_def, parityMidConfig, parityMidTape, hk, hSym, oneSymbol]
  have hTape :
      Tape.write (parityMidTape input k) (k : ℤ) TapeSymbol.blank =
        parityMidTape input (k + 1) := by
    funext pos
    by_cases hEq : pos = (k : ℤ)
    · subst hEq
      have hLt : (k : ℤ) < ((k + 1 : ℕ) : ℤ) := by omega
      rw [Tape.write_same, parityMidTape, ite_eq_left hLt]
    · rw [Tape.write_ne _ _ hEq]
      by_cases hLt : pos < (k : ℤ)
      · have hLt' : pos < ((k + 1 : ℕ) : ℤ) := by omega
        rw [parityMidTape, ite_eq_left hLt, parityMidTape, ite_eq_left hLt']
      · have hNotLt' : ¬ pos < ((k + 1 : ℕ) : ℤ) := by omega
        rw [parityMidTape, ite_eq_right hLt, parityMidTape, ite_eq_right hNotLt']
  have hCtrl :
      (if k % 2 = 0 then q1Control else q0Control) = parityMidControl (k + 1) := by
    by_cases hEven : k % 2 = 0
    · have hOdd : (k + 1) % 2 ≠ 0 := by omega
      simp [parityMidControl, hEven, hOdd]
    · have hEven' : (k + 1) % 2 = 0 := by omega
      simp [parityMidControl, hEven, hEven']
  by_cases hEven : k % 2 = 0
  · have hKey : (parityMidConfig input k).key = (q0Control, oneSymbol) := by
      rw [Configuration.key_def, hRead]
      simp [parityMidConfig, parityMidControl, hEven]
    rw [applyTransitionDTM_def, hKey, parityDTM_q0_one]
    simp only [Option.map_some]
    congr 1
    apply Configuration.ext
    · simpa [parityMidConfig, parityMidControl, hEven] using hCtrl
    · simp [parityMidConfig]
    · exact hTape
  · have hKey : (parityMidConfig input k).key = (q1Control, oneSymbol) := by
      rw [Configuration.key_def, hRead]
      simp [parityMidConfig, parityMidControl, hEven]
    rw [applyTransitionDTM_def, hKey, parityDTM_q1_one]
    simp only [Option.map_some]
    congr 1
    apply Configuration.ext
    · simpa [parityMidConfig, parityMidControl, hEven] using hCtrl
    · simp [parityMidConfig]
    · exact hTape

/-- Tracing the Figure 1 deterministic machine for `k ≤ input.length` steps on a valid `"1"`-input
reaches `parityMidConfig input k`. -/
theorem traceExecution_parity_mid {input : List String} (hValid : isInputCorrect input)
    {k : ℕ} (hk : k ≤ input.length) :
    traceExecution parityDTM (initialConfiguration input q0Control) k =
      some (parityMidConfig input k) := by
  induction k with
  | zero =>
    simp [parityMidConfig_zero]
  | succ k ih =>
    have hkLt : k < input.length := Nat.lt_of_succ_le hk
    have hPrev :
        isThereAClosedTransitionInNStepsForDTM parityDTM
          (initialConfiguration input q0Control) (parityMidConfig input k) k :=
      (traceExecution_eq_some_iff _ _ _ _).mp (ih (Nat.le_of_lt hkLt))
    have hNext := linkTransitions hPrev (parityStep_mid hValid hkLt)
    exact (traceExecution_eq_some_iff _ _ _ _).mpr hNext

/-- From `parityMidConfig input input.length`, one final blank-reading transition enters
`parityHaltConfig input`. -/
theorem parityStep_final (input : List String) :
    applyTransitionDTM (parityMidConfig input input.length) parityDTM =
      some (parityHaltConfig input) := by
  have hRead :
      (parityMidConfig input input.length).currentSymbol = TapeSymbol.blank := by
    simp [Configuration.currentSymbol_def, parityMidConfig, parityMidTape]
  have hTape :
      Tape.write (parityMidTape input input.length) (input.length : ℤ) TapeSymbol.blank =
        fun _ ↦ TapeSymbol.blank := by
    funext pos
    by_cases hEq : pos = (input.length : ℤ)
    · subst hEq
      simp
    · rw [Tape.write_ne _ _ hEq]
      by_cases hLt : pos < (input.length : ℤ)
      · rw [parityMidTape, ite_eq_left hLt]
      · have hNonneg : 0 ≤ pos := by omega
        have hGe : input.length ≤ pos.toNat := by omega
        have hNone : input[pos.toNat]? = none := List.getElem?_eq_none hGe
        rw [parityMidTape, ite_eq_right hLt, initialTape_apply, ite_eq_left hNonneg, hNone]
  by_cases hEven : input.length % 2 = 0
  · have hKey :
        (parityMidConfig input input.length).key = (q0Control, TapeSymbol.blank) := by
      rw [Configuration.key_def, hRead]
      simp [parityMidConfig, parityMidControl, hEven]
    rw [applyTransitionDTM_def, hKey, parityDTM_q0_blank]
    simp only [Option.map_some]
    congr 1
    apply Configuration.ext
    · simp [parityHaltConfig, hEven]
    · simp [parityMidConfig, parityHaltConfig]
    · exact hTape
  · have hKey :
        (parityMidConfig input input.length).key = (q1Control, TapeSymbol.blank) := by
      rw [Configuration.key_def, hRead]
      simp [parityMidConfig, parityMidControl, hEven]
    rw [applyTransitionDTM_def, hKey, parityDTM_q1_blank]
    simp only [Option.map_some]
    congr 1
    apply Configuration.ext
    · simp [parityHaltConfig, hEven]
    · simp [parityMidConfig, parityHaltConfig]
    · exact hTape

/-- Exact `(input.length + 1)`-step transition path from `initialConfiguration input q0Control` to
`parityHaltConfig input` on every valid `"1"`-string. -/
theorem parityDTM_reaches_haltConfig {input : List String} (hValid : isInputCorrect input) :
    isThereAClosedTransitionInNStepsForDTM parityDTM
      (initialConfiguration input q0Control)
      (parityHaltConfig input)
      (input.length + 1) := by
  have hMid :
      isThereAClosedTransitionInNStepsForDTM parityDTM
        (initialConfiguration input q0Control)
        (parityMidConfig input input.length)
        input.length :=
    (traceExecution_eq_some_iff _ _ _ _).mp (traceExecution_parity_mid hValid le_rfl)
  exact linkTransitions hMid (parityStep_final input)

/-- `parityHaltConfig input` is always a halted configuration. -/
theorem parityHaltConfig_isHalted (input : List String) :
    isConfHalted (parityHaltConfig input) := by
  by_cases hEven : input.length % 2 = 0
  · simp [parityHaltConfig, qAccControl, hEven]
  · simp [parityHaltConfig, qRejControl, hEven]

/-- Mechanized termination theorem (`CorrectInputHalts` in the Dafny development): for every unary
input of `"1"`s, the deterministic Figure 1 Turing machine halts. -/
theorem correctInputHalts {input : List String} (hValid : isInputCorrect input) :
    haltsInDTM parityDTM q0Control parityInputS parityAddTapeS input :=
  ⟨parityHaltConfig input, parityHaltConfig_isHalted input,
    input.length + 1, parityDTM_reaches_haltConfig hValid⟩

/-- Nondeterministic counterpart of `correctInputHalts` obtained via `haltsInTM_iff_haltsInDTM`. -/
theorem correctInputHaltsNTM {input : List String} (hValid : isInputCorrect input) :
    haltsInTM parityTransitions q0Control parityInputS parityAddTapeS input :=
  (haltsInTM_iff_haltsInDTM parityTransitions_isDeterministic
    q0Control parityInputS parityAddTapeS input).mpr (correctInputHalts hValid)

/-- No outgoing deterministic transition exists from `parityHaltConfig input`. -/
theorem applyTransitionDTM_parityHaltConfig (input : List String) :
    applyTransitionDTM (parityHaltConfig input) parityDTM = none := by
  by_cases hEven : input.length % 2 = 0
  · simp [applyTransitionDTM_def, Configuration.key_def, parityHaltConfig, hEven]
  · simp [applyTransitionDTM_def, Configuration.key_def, parityHaltConfig, hEven]

/-- For any valid `"1"`-input, `input.length + 1` is the unique step count at which `parityDTM`
reaches a halted configuration, and `parityHaltConfig input` is that unique halted configuration. -/
theorem parityDTM_halts_in_exact_steps {input : List String} (hValid : isInputCorrect input)
    {conf : Configuration} {n : ℕ}
    (hSteps : isThereAClosedTransitionInNStepsForDTM parityDTM
      (initialConfiguration input q0Control) conf n)
    (hHalt : isConfHalted conf) :
    n = input.length + 1 ∧ conf = parityHaltConfig input := by
  rcases lt_trichotomy n (input.length + 1) with hLt | rfl | hGt
  · have hLe : n ≤ input.length := Nat.lt_succ_iff.mp hLt
    have hMid := (traceExecution_eq_some_iff _ _ _ _).mp (traceExecution_parity_mid hValid hLe)
    have hEq := isThereAClosedTransitionInNStepsForDTM_unique hSteps hMid
    subst hEq
    by_cases hEven : n % 2 = 0
    · simp [parityMidConfig, parityMidControl, q0Control, hEven] at hHalt
    · simp [parityMidConfig, parityMidControl, q1Control, hEven] at hHalt
  · exact ⟨rfl, isThereAClosedTransitionInNStepsForDTM_unique hSteps
      (parityDTM_reaches_haltConfig hValid)⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hGt
    have hTrace := (traceExecution_eq_some_iff _ _ _ _).mpr hSteps
    have hToHalt := (traceExecution_eq_some_iff _ _ _ _).mpr (parityDTM_reaches_haltConfig hValid)
    have hSplit :
        ∀ (c : Configuration) (m k : ℕ),
          traceExecution parityDTM c (m + k) =
            (traceExecution parityDTM c m).bind fun c' ↦ traceExecution parityDTM c' k := by
      intro c m k
      induction m generalizing c with
      | zero => simp
      | succ m ih =>
        simp only [Nat.succ_add, traceExecution_succ]
        cases applyTransitionDTM c parityDTM with
        | none => rfl
        | some c' => exact ih c'
    rw [Nat.add_assoc, hSplit _ (input.length + 1) (d + 1), hToHalt] at hTrace
    simp [Option.bind, applyTransitionDTM_parityHaltConfig] at hTrace

/-- On valid `"1"`-inputs, the deterministic Figure 1 machine accepts if and only if `input.length`
is even. -/
theorem parityDTM_accepts_iff_even {input : List String} (hValid : isInputCorrect input) :
    isAcceptedInDTM parityDTM q0Control parityInputS parityAddTapeS input ↔
      Even input.length := by
  rw [Nat.even_iff]
  constructor
  · rintro ⟨conf, hAcc, n, hSteps⟩
    obtain ⟨_, rfl⟩ :=
      parityDTM_halts_in_exact_steps hValid hSteps (isConfHalted_of_isConfAccepted hAcc)
    by_cases hEven : input.length % 2 = 0
    · exact hEven
    · simp [parityHaltConfig, qRejControl, hEven] at hAcc
  · intro hEven
    refine ⟨parityHaltConfig input, ?_, input.length + 1, parityDTM_reaches_haltConfig hValid⟩
    simp [parityHaltConfig, qAccControl, hEven]

/-- On valid `"1"`-inputs, the nondeterministic Figure 1 machine accepts if and only if
`input.length` is even. -/
theorem parityTM_accepts_iff_even {input : List String} (hValid : isInputCorrect input) :
    isAcceptedInTM parityTransitions q0Control parityInputS parityAddTapeS input ↔
      Even input.length :=
  (isAcceptedInTM_iff_isAcceptedInDTM parityTransitions_isDeterministic
    q0Control parityInputS parityAddTapeS input).trans (parityDTM_accepts_iff_even hValid)

/-- On valid `"1"`-inputs, the deterministic Figure 1 machine rejects if and only if `input.length`
is odd. -/
theorem parityDTM_rejects_iff_odd {input : List String} (hValid : isInputCorrect input) :
    isRejectedInDTM parityDTM q0Control parityInputS parityAddTapeS input ↔
      Odd input.length := by
  rw [Nat.odd_iff]
  constructor
  · rintro ⟨conf, hRej, n, hSteps⟩
    obtain ⟨_, rfl⟩ :=
      parityDTM_halts_in_exact_steps hValid hSteps (isConfHalted_of_isConfRejected hRej)
    by_cases hEven : input.length % 2 = 0
    · simp [parityHaltConfig, qAccControl, hEven] at hRej
    · omega
  · intro hOdd
    have hNotEven : input.length % 2 ≠ 0 := by omega
    refine ⟨parityHaltConfig input, ?_, input.length + 1, parityDTM_reaches_haltConfig hValid⟩
    simp [parityHaltConfig, qRejControl, hNotEven]

/-- On valid `"1"`-inputs, the nondeterministic Figure 1 machine rejects if and only if
`input.length` is odd. -/
theorem parityTM_rejects_iff_odd {input : List String} (hValid : isInputCorrect input) :
    isRejectedInTM parityTransitions q0Control parityInputS parityAddTapeS input ↔
      Odd input.length :=
  (isRejectedInTM_iff_isRejectedInDTM parityTransitions_isDeterministic
    q0Control parityInputS parityAddTapeS input).trans (parityDTM_rejects_iff_odd hValid)

/-- Polynomial-time halting predicate on inputs satisfying `domain`: there exist polynomial
constants `c, m : ℕ` such that every valid `input` reaches a halted configuration in at most
`c * input.length ^ m + c` deterministic steps. -/
def HaltsInPolySteps (δd : DeterministicTransitions) (q0 : MachineControl)
    (domain : List String → Prop) : Prop :=
  ∃ c m : ℕ, ∀ input : List String, domain input →
    ∃ conf : Configuration, ∃ n : ℕ,
      n ≤ c * input.length ^ m + c ∧
        isConfHalted conf ∧
        isThereAClosedTransitionInNStepsForDTM δd (initialConfiguration input q0) conf n

/-- The Figure 1 parity Turing machine halts in polynomial (indeed linear, `n = |input| + 1`) time
on all valid `"1"`-inputs. -/
theorem parityDTM_haltsInPolySteps :
    HaltsInPolySteps parityDTM q0Control isInputCorrect := by
  refine ⟨1, 1, fun input hValid ↦ ⟨parityHaltConfig input, input.length + 1, ?_,
    parityHaltConfig_isHalted input, parityDTM_reaches_haltConfig hValid⟩⟩
  simp

/-- Concrete witness: branch index `0` is valid from the empty-input initial configuration in
`parityTransitions`. -/
theorem parity_initial_isPozInTransitions :
    isPozInTransitions (initialConfiguration [] q0Control) parityTransitions 0 := by
  have hBlank : initialTape [] 0 = TapeSymbol.blank := initialTape_of_le [] (Nat.zero_le 0)
  simp [parityTransitions, hBlank]

/-- Concrete witness: `["1", "1"]` is accepted by the Figure 1 machine in both DTM and NTM forms. -/
theorem parity_accepts_two_ones :
    isAcceptedInDTM parityDTM q0Control parityInputS parityAddTapeS ["1", "1"] ∧
      isAcceptedInTM parityTransitions q0Control parityInputS parityAddTapeS ["1", "1"] := by
  have hValid : isInputCorrect ["1", "1"] := isInputCorrect_replicate 2
  have hEven : Even (["1", "1"] : List String).length := ⟨1, rfl⟩
  exact ⟨(parityDTM_accepts_iff_even hValid).mpr hEven,
    (parityTM_accepts_iff_even hValid).mpr hEven⟩

/-- Concrete witness: `["1"]` is rejected by the Figure 1 machine in both DTM and NTM forms. -/
theorem parity_rejects_single_one :
    isRejectedInDTM parityDTM q0Control parityInputS parityAddTapeS ["1"] ∧
      isRejectedInTM parityTransitions q0Control parityInputS parityAddTapeS ["1"] := by
  have hValid : isInputCorrect ["1"] := isInputCorrect_replicate 1
  have hOdd : Odd (["1"] : List String).length := ⟨0, rfl⟩
  exact ⟨(parityDTM_rejects_iff_odd hValid).mpr hOdd,
    (parityTM_rejects_iff_odd hValid).mpr hOdd⟩

/-- Concrete witness: the terminal configuration of Figure 1 on `[]` satisfies `isConfAccepted`. -/
theorem parityHaltConfig_empty_isAccepted :
    isConfAccepted (parityHaltConfig []) := rfl

/-- Concrete witness: the terminal configuration of Figure 1 on `["1"]` satisfies `isConfRejected`.
-/
theorem parityHaltConfig_single_isRejected :
    isConfRejected (parityHaltConfig ["1"]) := rfl

end Papers.arxiv_2609_34883

end
