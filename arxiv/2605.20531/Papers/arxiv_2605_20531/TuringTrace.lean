module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slim Barkallah, Luke Bailey, Kaiyue Wen,
   Mohammed Abouzaid, Tengyu Ma, "Pseudo-Formalization for Automatic Proof Verification",
   arXiv:2605.20531, https://arxiv.org/abs/2605.20531. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Machines.Turing.SingleTape.Deterministic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turing Machine Execution Traces and Telescoping Tape Invariants

This module bridges `Cslib.Turing.SingleTapeTM` executions with the finite Chain-of-Thought
token vocabulary `SimVocab` used by our decoder-only Transformer simulator.

## Main definitions

- `stackTapeGet` and `biTapeRead`: integer-indexed semantics of `Cslib.Turing.BiTape`.
- `SimVocab`: finite token vocabulary (`bos`, `inSym`, `stepTok`, `outSym`, `eos`) for
  simulating a fixed `SingleTapeTM`.
- `tmRun`, `tmHeadPos`, `tmTapeMem`: step-by-step configuration, absolute head coordinate,
  and absolute tape memory function of a `SingleTapeTM`.
- `fullTrace`: the exact prompt + CoT + output + EOS token sequence corresponding to a halting
  execution of `tm`.

## Main results

- `biTapeRead_tmRun`: the absolute tape memory at `tmHeadPos + k` equals `biTapeRead` at
  relative offset `k` for every step `t`.
- `ValidTrace.telescoping_tape_sum`: for any trace prefix and any tape cell `c : ℤ`, the sum of
  one-hot symbol deltas `e(new) - e(old)` over all strictly prior write positions targeting cell
  `c` telescopes identically to `e(tapeBefore) - e(none)`.
- `ValidTrace.trace_next_token_spec`: every post-prompt token in `fullTrace` is the deterministic
  function of the current state and the symbol read at the query cell.
-/

public section

namespace Papers.arxiv_2605_20531

open scoped BigOperators
open Cslib.Turing

section BiTapeSemantics

variable {Symbol : Type*}

/-- Read the `n`-th entry of a `StackTape` (`0` is `head`). -/
def stackTapeGet (s : StackTape Symbol) : ℕ → Option Symbol
  | 0 => s.head
  | n + 1 => stackTapeGet s.tail n

lemma stackTapeGet_nil (n : ℕ) : stackTapeGet (StackTape.nil : StackTape Symbol) n = none := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [stackTapeGet, StackTape.tail, StackTape.nil] using ih

lemma stackTapeGet_cons_zero (a : Option Symbol) (s : StackTape Symbol) :
    stackTapeGet (StackTape.cons a s) 0 = a := by
  simp [stackTapeGet]

lemma stackTapeGet_cons_succ (a : Option Symbol) (s : StackTape Symbol) (n : ℕ) :
    stackTapeGet (StackTape.cons a s) (n + 1) = stackTapeGet s n := by
  simp [stackTapeGet]

lemma stackTapeGet_mapSome (l : List Symbol) (n : ℕ) :
    stackTapeGet (StackTape.mapSome l) n = l[n]? := by
  induction l generalizing n with
  | nil =>
    have hnil : (StackTape.mapSome ([] : List Symbol)) = StackTape.nil := rfl
    rw [hnil, stackTapeGet_nil]
    rfl
  | cons hd tl ih =>
    cases n with
    | zero =>
      simp [stackTapeGet, StackTape.mapSome, StackTape.head]
    | succ n =>
      have htail : (StackTape.mapSome (hd :: tl)).tail = StackTape.mapSome tl := by
        rfl
      simp [stackTapeGet, htail, ih]

/-- Signed integer displacement of an optional Turing tape head movement. -/
def dirDelta : Option _root_.Turing.Dir → ℤ
  | none => 0
  | some .left => -1
  | some .right => 1

@[simp] lemma dirDelta_none : dirDelta none = 0 := by rfl
@[simp] lemma dirDelta_left : dirDelta (some .left) = -1 := by rfl
@[simp] lemma dirDelta_right : dirDelta (some .right) = 1 := by rfl

/-- Read the symbol at signed offset `k : ℤ` relative to the head of `t : BiTape Symbol`. -/
def biTapeRead (t : BiTape Symbol) : ℤ → Option Symbol
  | .ofNat 0 => t.head
  | .ofNat (n + 1) => stackTapeGet t.right n
  | .negSucc n => stackTapeGet t.left n

lemma biTapeRead_zero (t : BiTape Symbol) : biTapeRead t 0 = t.head := by
  change biTapeRead t (.ofNat 0) = t.head
  rfl

lemma biTapeRead_write (t : BiTape Symbol) (a : Option Symbol) (k : ℤ) :
    biTapeRead (t.write a) k = if k = 0 then a else biTapeRead t k := by
  cases k with
  | ofNat n =>
    cases n with
    | zero =>
      change biTapeRead (t.write a) 0 = if (0 : ℤ) = 0 then a else biTapeRead t 0
      simp [biTapeRead_zero, BiTape.write]
    | succ n =>
      have hne : (↑n + 1 : ℤ) ≠ 0 := by omega
      simp [biTapeRead, BiTape.write, hne]
  | negSucc n =>
    have hne : Int.negSucc n ≠ 0 := by omega
    simp [biTapeRead, BiTape.write, hne]

lemma biTapeRead_moveLeft (t : BiTape Symbol) (k : ℤ) :
    biTapeRead t.moveLeft k = biTapeRead t (k - 1) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero =>
      change biTapeRead t.moveLeft (.ofNat 0) = biTapeRead t (.negSucc 0)
      simp [biTapeRead, BiTape.moveLeft, stackTapeGet]
    | succ n =>
      cases n with
      | zero =>
        change biTapeRead t.moveLeft (.ofNat 1) = biTapeRead t (.ofNat 0)
        simp [biTapeRead, BiTape.moveLeft, stackTapeGet_cons_zero]
      | succ n =>
        have h : Int.ofNat (n + 1 + 1) - 1 = Int.ofNat (n + 1) := by
          simp only [Int.ofNat_eq_natCast]
          omega
        rw [h]
        simp [biTapeRead, BiTape.moveLeft, stackTapeGet_cons_succ]
  | negSucc n =>
    have h : Int.negSucc n - 1 = Int.negSucc (n + 1) := by omega
    rw [h]
    simp [biTapeRead, BiTape.moveLeft, stackTapeGet]

lemma biTapeRead_moveRight (t : BiTape Symbol) (k : ℤ) :
    biTapeRead t.moveRight k = biTapeRead t (k + 1) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero =>
      change biTapeRead t.moveRight (.ofNat 0) = biTapeRead t (.ofNat 1)
      simp [biTapeRead, BiTape.moveRight, stackTapeGet]
    | succ n =>
      change biTapeRead t.moveRight (.ofNat (n + 1)) = biTapeRead t (.ofNat (n + 2))
      simp [biTapeRead, BiTape.moveRight, stackTapeGet]
  | negSucc n =>
    cases n with
    | zero =>
      change biTapeRead t.moveRight (.negSucc 0) = biTapeRead t (.ofNat 0)
      simp [biTapeRead, BiTape.moveRight, stackTapeGet_cons_zero]
    | succ n =>
      have h : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
      rw [h]
      simp [biTapeRead, BiTape.moveRight, stackTapeGet_cons_succ]

lemma biTapeRead_optionMove (t : BiTape Symbol) (d : Option _root_.Turing.Dir) (k : ℤ) :
    biTapeRead (t.optionMove d) k = biTapeRead t (k + dirDelta d) := by
  cases d with
  | none => simp [BiTape.optionMove, dirDelta]
  | some dir =>
    cases dir with
    | left =>
      simpa [BiTape.optionMove, BiTape.move, dirDelta, sub_eq_add_neg] using
        biTapeRead_moveLeft t k
    | right =>
      simpa [BiTape.optionMove, BiTape.move, dirDelta] using biTapeRead_moveRight t k

lemma biTapeRead_mk₁ (l : List Symbol) (k : ℤ) :
    biTapeRead (BiTape.mk₁ l) k =
      match k with
      | .ofNat n => l[n]?
      | .negSucc _ => none := by
  cases l with
  | nil =>
    cases k with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ n => simpa [BiTape.mk₁, BiTape.nil, biTapeRead] using stackTapeGet_nil n
    | negSucc n =>
      simpa [BiTape.mk₁, BiTape.nil, biTapeRead] using stackTapeGet_nil n
  | cons hd tl =>
    cases k with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ n =>
        simpa [BiTape.mk₁, biTapeRead] using stackTapeGet_mapSome tl n
    | negSucc n =>
      simpa [BiTape.mk₁, biTapeRead] using stackTapeGet_nil n

end BiTapeSemantics

/-- Token vocabulary for autoregressive simulation of a single-tape Turing machine. -/
inductive SimVocab (Symbol State : Type) where
  /-- Beginning-of-sequence sentinel token (position `0`). -/
  | bos
  /-- Input tape symbol token at prompt position `1 + j`. -/
  | inSym (s : Symbol)
  /-- Chain-of-thought step token recording `(state, readSymbol)` at step `s`. -/
  | stepTok (q : State) (oldSym : Option Symbol)
  /-- Output tape symbol token emitted after halting. -/
  | outSym (s : Symbol)
  /-- End-of-sequence token emitted once the output string is complete. -/
  | eos
deriving DecidableEq

/-- Explicit equivalence witnessing finiteness of `SimVocab Symbol State`. -/
def simVocabEquiv (Symbol State : Type) :
    SimVocab Symbol State ≃ Unit ⊕ Symbol ⊕ (State × Option Symbol) ⊕ Symbol ⊕ Unit where
  toFun
    | .bos => .inl ()
    | .inSym s => .inr (.inl s)
    | .stepTok q a => .inr (.inr (.inl (q, a)))
    | .outSym s => .inr (.inr (.inr (.inl s)))
    | .eos => .inr (.inr (.inr (.inr ())))
  invFun
    | .inl () => .bos
    | .inr (.inl s) => .inSym s
    | .inr (.inr (.inl (q, a))) => .stepTok q a
    | .inr (.inr (.inr (.inl s))) => .outSym s
    | .inr (.inr (.inr (.inr ()))) => .eos
  left_inv v := by cases v <;> rfl
  right_inv v := by
    rcases v with ⟨⟩ | s | ⟨q, a⟩ | s | ⟨⟩ <;> rfl

instance instFintypeSimVocab {Symbol State : Type} [Fintype Symbol] [Fintype State] :
    Fintype (SimVocab Symbol State) :=
  Fintype.ofEquiv _ (simVocabEquiv Symbol State).symm

instance instInhabitedSimVocab {Symbol State : Type} : Inhabited (SimVocab Symbol State) :=
  ⟨.bos⟩

section TokenPredicates

variable {Symbol State : Type}

/-- Boolean test for `.bos`. -/
def tokIsBos : SimVocab Symbol State → Bool
  | .bos => true
  | _ => false

@[simp] lemma tokIsBos_bos : tokIsBos (.bos : SimVocab Symbol State) = true := by rfl
@[simp] lemma tokIsBos_inSym (s : Symbol) :
    tokIsBos (.inSym s : SimVocab Symbol State) = false := by rfl
@[simp] lemma tokIsBos_stepTok (q : State) (a : Option Symbol) :
    tokIsBos (.stepTok q a : SimVocab Symbol State) = false := by rfl
@[simp] lemma tokIsBos_outSym (s : Symbol) :
    tokIsBos (.outSym s : SimVocab Symbol State) = false := by rfl
@[simp] lemma tokIsBos_eos : tokIsBos (.eos : SimVocab Symbol State) = false := by rfl

/-- Boolean test for `.inSym _`. -/
def tokIsInSym : SimVocab Symbol State → Bool
  | .inSym _ => true
  | _ => false

@[simp] lemma tokIsInSym_bos : tokIsInSym (.bos : SimVocab Symbol State) = false := by rfl
@[simp] lemma tokIsInSym_inSym (s : Symbol) :
    tokIsInSym (.inSym s : SimVocab Symbol State) = true := by rfl
@[simp] lemma tokIsInSym_stepTok (q : State) (a : Option Symbol) :
    tokIsInSym (.stepTok q a : SimVocab Symbol State) = false := by rfl
@[simp] lemma tokIsInSym_outSym (s : Symbol) :
    tokIsInSym (.outSym s : SimVocab Symbol State) = false := by rfl
@[simp] lemma tokIsInSym_eos : tokIsInSym (.eos : SimVocab Symbol State) = false := by rfl

/-- Boolean test for `.stepTok _ _`. -/
def tokIsStepTok : SimVocab Symbol State → Bool
  | .stepTok _ _ => true
  | _ => false

@[simp] lemma tokIsStepTok_bos : tokIsStepTok (.bos : SimVocab Symbol State) = false := by rfl
@[simp] lemma tokIsStepTok_inSym (s : Symbol) :
    tokIsStepTok (.inSym s : SimVocab Symbol State) = false := by rfl
@[simp] lemma tokIsStepTok_stepTok (q : State) (a : Option Symbol) :
    tokIsStepTok (.stepTok q a : SimVocab Symbol State) = true := by rfl
@[simp] lemma tokIsStepTok_outSym (s : Symbol) :
    tokIsStepTok (.outSym s : SimVocab Symbol State) = false := by rfl
@[simp] lemma tokIsStepTok_eos : tokIsStepTok (.eos : SimVocab Symbol State) = false := by rfl

/-- Boolean test for `.outSym _`. -/
def tokIsOutSym : SimVocab Symbol State → Bool
  | .outSym _ => true
  | _ => false

@[simp] lemma tokIsOutSym_bos : tokIsOutSym (.bos : SimVocab Symbol State) = false := by rfl
@[simp] lemma tokIsOutSym_inSym (s : Symbol) :
    tokIsOutSym (.inSym s : SimVocab Symbol State) = false := by rfl
@[simp] lemma tokIsOutSym_stepTok (q : State) (a : Option Symbol) :
    tokIsOutSym (.stepTok q a : SimVocab Symbol State) = false := by rfl
@[simp] lemma tokIsOutSym_outSym (s : Symbol) :
    tokIsOutSym (.outSym s : SimVocab Symbol State) = true := by rfl
@[simp] lemma tokIsOutSym_eos : tokIsOutSym (.eos : SimVocab Symbol State) = false := by rfl

/-- Boolean test for `.eos`. -/
def tokIsEos : SimVocab Symbol State → Bool
  | .eos => true
  | _ => false

@[simp] lemma tokIsEos_bos : tokIsEos (.bos : SimVocab Symbol State) = false := by rfl
@[simp] lemma tokIsEos_inSym (s : Symbol) :
    tokIsEos (.inSym s : SimVocab Symbol State) = false := by rfl
@[simp] lemma tokIsEos_stepTok (q : State) (a : Option Symbol) :
    tokIsEos (.stepTok q a : SimVocab Symbol State) = false := by rfl
@[simp] lemma tokIsEos_outSym (s : Symbol) :
    tokIsEos (.outSym s : SimVocab Symbol State) = false := by rfl
@[simp] lemma tokIsEos_eos : tokIsEos (.eos : SimVocab Symbol State) = true := by rfl

/-- Whether a token represents a write to a tape cell (`inSym` or `stepTok`). -/
def tokIsWrite : SimVocab Symbol State → Bool
  | .inSym _ | .stepTok _ _ => true
  | .bos | .outSym _ | .eos => false

@[simp] lemma tokIsWrite_bos : tokIsWrite (.bos : SimVocab Symbol State) = false := by rfl
@[simp] lemma tokIsWrite_inSym (s : Symbol) :
    tokIsWrite (.inSym s : SimVocab Symbol State) = true := by rfl
@[simp] lemma tokIsWrite_stepTok (q : State) (a : Option Symbol) :
    tokIsWrite (.stepTok q a : SimVocab Symbol State) = true := by rfl
@[simp] lemma tokIsWrite_outSym (s : Symbol) :
    tokIsWrite (.outSym s : SimVocab Symbol State) = false := by rfl
@[simp] lemma tokIsWrite_eos : tokIsWrite (.eos : SimVocab Symbol State) = false := by rfl

/-- The previous symbol at the cell overwritten by this token (`none` for non-steps). -/
def tokOldSym : SimVocab Symbol State → Option Symbol
  | .stepTok _ a => a
  | .bos | .inSym _ | .outSym _ | .eos => none

/-- Deterministic next-token function of `(nextState, trueSymbol, isEOS)`. -/
def targetNextTok (q : Option State) (a : Option Symbol) (isEOS : Bool) :
    SimVocab Symbol State :=
  match q, a, isEOS with
  | some q', _, _ => .stepTok q' a
  | none, some s, false => .outSym s
  | none, _, _ => .eos

end TokenPredicates

section TokenMetadata

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]

/-- Head movement displacement encoded by a token of `SimVocab`. -/
def tokDelta (tm : SingleTapeTM Symbol) : SimVocab Symbol tm.State → ℤ
  | .stepTok q a => dirDelta (tm.tr q a).1.movement
  | .outSym _ => 1
  | .bos | .inSym _ | .eos => 0

@[simp] lemma tokDelta_bos (tm : SingleTapeTM Symbol) : tokDelta tm .bos = 0 := by rfl
@[simp] lemma tokDelta_inSym (tm : SingleTapeTM Symbol) (s : Symbol) :
    tokDelta tm (.inSym s) = 0 := by rfl
@[simp] lemma tokDelta_stepTok (tm : SingleTapeTM Symbol) (q : tm.State) (a : Option Symbol) :
    tokDelta tm (.stepTok q a) = dirDelta (tm.tr q a).1.movement := by rfl
@[simp] lemma tokDelta_outSym (tm : SingleTapeTM Symbol) (s : Symbol) :
    tokDelta tm (.outSym s) = 1 := by rfl
@[simp] lemma tokDelta_eos (tm : SingleTapeTM Symbol) : tokDelta tm .eos = 0 := by rfl

/-- The new symbol written by this token (`none` for non-write tokens). -/
def tokNewSym (tm : SingleTapeTM Symbol) : SimVocab Symbol tm.State → Option Symbol
  | .inSym s => some s
  | .stepTok q a => (tm.tr q a).1.symbol
  | .bos | .outSym _ | .eos => none

/-- The TM control state immediately after this token (`some q₀` after prompt tokens). -/
def tokNextState (tm : SingleTapeTM Symbol) : SimVocab Symbol tm.State → Option tm.State
  | .bos | .inSym _ => some tm.q₀
  | .stepTok q a => (tm.tr q a).2
  | .outSym _ | .eos => none

/-- One-hot real indicator for `Option Symbol`. -/
noncomputable def optSymOneHot (target a : Option Symbol) : ℝ := by
  classical
  exact if target = a then 1 else 0

omit [Inhabited Symbol] [Fintype Symbol] in
@[simp] lemma optSymOneHot_self (target : Option Symbol) : optSymOneHot target target = 1 := by
  classical simp [optSymOneHot]

omit [Inhabited Symbol] [Fintype Symbol] in
lemma optSymOneHot_of_ne {target a : Option Symbol} (h : target ≠ a) :
    optSymOneHot target a = 0 := by
  classical simp [optSymOneHot, h]

omit [Inhabited Symbol] in
lemma sum_optSymOneHot_sq (target : Option Symbol) :
    ∑ a : Option Symbol, (optSymOneHot target a) ^ 2 = 1 := by
  classical
  rw [Finset.sum_eq_single target]
  · simp
  · intro a _ hne; simp [optSymOneHot_of_ne hne.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- One-hot symbol change `e(newSym) - e(oldSym)` encoded by a token. -/
noncomputable def tokDeltaVec (tm : SingleTapeTM Symbol)
    (tok : SimVocab Symbol tm.State) (a : Option Symbol) : ℝ :=
  optSymOneHot (tokNewSym tm tok) a - optSymOneHot (tokOldSym tok) a

lemma tokDeltaVec_eq (tm : SingleTapeTM Symbol)
    (tok : SimVocab Symbol tm.State) (a : Option Symbol) :
    tokDeltaVec tm tok a = optSymOneHot (tokNewSym tm tok) a - optSymOneHot (tokOldSym tok) a := by
  rfl

omit [Inhabited Symbol] in
lemma sum_optSymOneHot (target : Option Symbol) :
    ∑ a : Option Symbol, optSymOneHot target a = 1 := by
  classical
  simp [optSymOneHot]

lemma sum_tokDeltaVec (tm : SingleTapeTM Symbol) (tok : SimVocab Symbol tm.State) :
    ∑ a : Option Symbol, tokDeltaVec tm tok a = 0 := by
  rw [show (∑ a : Option Symbol, tokDeltaVec tm tok a) =
      (∑ a : Option Symbol, optSymOneHot (tokNewSym tm tok) a) -
      (∑ a : Option Symbol, optSymOneHot (tokOldSym tok) a) from
        Finset.sum_sub_distrib _ _]
  rw [sum_optSymOneHot, sum_optSymOneHot, sub_self]

lemma tokDeltaVec_nonWrite (tm : SingleTapeTM Symbol)
    {tok : SimVocab Symbol tm.State} (h : tokIsWrite tok = false) (a : Option Symbol) :
    tokDeltaVec tm tok a = 0 := by
  cases tok <;> simp [tokIsWrite, tokDeltaVec, tokNewSym, tokOldSym] at h ⊢

end TokenMetadata

section DeterministicRun

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]

/-- Run `tm` deterministically for `t` steps from `tm.initCfg input` (stuttering once halted). -/
def tmRun (tm : SingleTapeTM Symbol) (input : List Symbol) : ℕ → tm.Cfg
  | 0 => tm.initCfg input
  | t + 1 =>
    match tm.step (tmRun tm input t) with
    | some c => c
    | none => tmRun tm input t

/-- Absolute integer head position of `tm` after `t` steps (starting at `0`). -/
def tmHeadPos (tm : SingleTapeTM Symbol) (input : List Symbol) : ℕ → ℤ
  | 0 => 0
  | t + 1 =>
    match (tmRun tm input t).state with
    | none => tmHeadPos tm input t
    | some q =>
      tmHeadPos tm input t + dirDelta (tm.tr q (tmRun tm input t).BiTape.head).1.movement

/-- Absolute integer-indexed tape memory function of `tm` after `t` steps. -/
def tmTapeMem (tm : SingleTapeTM Symbol) (input : List Symbol) : ℕ → ℤ → Option Symbol
  | 0 => fun k ↦
      match k with
      | .ofNat n => input[n]?
      | .negSucc _ => none
  | t + 1 => fun k ↦
      match (tmRun tm input t).state with
      | none => tmTapeMem tm input t k
      | some q =>
        if k = tmHeadPos tm input t then
          (tm.tr q (tmRun tm input t).BiTape.head).1.symbol
        else
          tmTapeMem tm input t k

lemma tmRun_step_of_isSome (tm : SingleTapeTM Symbol) (input : List Symbol) (t : ℕ)
    (q : tm.State) (hq : (tmRun tm input t).state = some q) :
    let res := tm.tr q (tmRun tm input t).BiTape.head
    tmRun tm input (t + 1) =
      ⟨res.2, ((tmRun tm input t).BiTape.write res.1.symbol).optionMove res.1.movement⟩ := by
  dsimp only
  have hstep :
      tm.step (tmRun tm input t) =
        some ⟨(tm.tr q (tmRun tm input t).BiTape.head).2,
          ((tmRun tm input t).BiTape.write
            (tm.tr q (tmRun tm input t).BiTape.head).1.symbol).optionMove
            (tm.tr q (tmRun tm input t).BiTape.head).1.movement⟩ := by
    cases hc : tmRun tm input t with
    | mk st tape =>
      simp only [hc] at hq
      cases hq
      rfl
  rw [tmRun, hstep]

lemma tmHeadPos_succ_of_state (tm : SingleTapeTM Symbol) (input : List Symbol) (t : ℕ)
    (q : tm.State) (hq : (tmRun tm input t).state = some q) :
    tmHeadPos tm input (t + 1) =
      tmHeadPos tm input t + dirDelta (tm.tr q (tmRun tm input t).BiTape.head).1.movement := by
  simp [tmHeadPos, hq]

lemma tm_initCfg_state (tm : SingleTapeTM Symbol) (s : List Symbol) :
    (tm.initCfg s).state = some tm.q₀ := rfl

lemma tm_initCfg_biTape (tm : SingleTapeTM Symbol) (s : List Symbol) :
    (tm.initCfg s).BiTape = BiTape.mk₁ s := rfl

lemma tm_haltCfg_state (tm : SingleTapeTM Symbol) (s : List Symbol) :
    (tm.haltCfg s).state = none := rfl

lemma tm_haltCfg_biTape (tm : SingleTapeTM Symbol) (s : List Symbol) :
    (tm.haltCfg s).BiTape = BiTape.mk₁ s := rfl

lemma tm_transitionRelation_iff (tm : SingleTapeTM Symbol) (c₁ c₂ : tm.Cfg) :
    tm.TransitionRelation c₁ c₂ ↔ tm.step c₁ = some c₂ := Iff.rfl

lemma tm_step_none (tm : SingleTapeTM Symbol) (t : BiTape Symbol) :
    tm.step ⟨none, t⟩ = none := rfl

lemma tm_step_some (tm : SingleTapeTM Symbol) (q : tm.State) (t : BiTape Symbol) :
    tm.step ⟨some q, t⟩ =
      some ⟨(tm.tr q t.head).2,
        (t.write (tm.tr q t.head).1.symbol).optionMove (tm.tr q t.head).1.movement⟩ := rfl

lemma biTapeRead_tmRun (tm : SingleTapeTM Symbol) (input : List Symbol) (t : ℕ) (k : ℤ) :
    biTapeRead (tmRun tm input t).BiTape k = tmTapeMem tm input t (tmHeadPos tm input t + k) := by
  induction t generalizing k with
  | zero =>
    simpa [tmRun, tm_initCfg_biTape, tmHeadPos, tmTapeMem] using biTapeRead_mk₁ input k
  | succ t ih =>
    cases hq : (tmRun tm input t).state with
    | none =>
      have hstep : tm.step (tmRun tm input t) = none := by
        cases hc : tmRun tm input t with
        | mk st tape =>
          simp only [hc] at hq
          cases hq
          rfl
      have hrun : tmRun tm input (t + 1) = tmRun tm input t := by
        rw [tmRun, hstep]
      rw [hrun]
      simp [tmHeadPos, tmTapeMem, hq, ih]
    | some q =>
      rw [tmRun_step_of_isSome tm input t q hq]
      simp only [biTapeRead_optionMove, biTapeRead_write, tmHeadPos, tmTapeMem, hq]
      set d := dirDelta (tm.tr q (tmRun tm input t).BiTape.head).1.movement
      have heq : (k + d = 0) ↔ (tmHeadPos tm input t + d + k = tmHeadPos tm input t) := by omega
      by_cases hk : k + d = 0
      · have hk' : tmHeadPos tm input t + d + k = tmHeadPos tm input t := heq.mp hk
        simp [hk, hk']
      · have hk' : tmHeadPos tm input t + d + k ≠ tmHeadPos tm input t := fun h ↦ hk (heq.mpr h)
        simp only [hk, ↓reduceIte, hk', ih]
        congr 1
        omega

lemma relatesInSteps_tmRun (tm : SingleTapeTM Symbol) (input : List Symbol) :
    ∀ {t : ℕ} {c : tm.Cfg},
      Relation.RelatesInSteps tm.TransitionRelation (tm.initCfg input) c t →
        tmRun tm input t = c ∧ ∀ s < t, (tmRun tm input s).state.isSome
  | 0, c, h => by
    cases h
    exact ⟨rfl, fun _ hs ↦ (Nat.not_lt_zero _ hs).elim⟩
  | t + 1, c, .tail _ _ _ _ hprev htr => by
    obtain ⟨hb, hsome⟩ := relatesInSteps_tmRun tm input hprev
    have hstep : tm.step (tmRun tm input t) = some c := by
      rw [hb]
      exact (tm_transitionRelation_iff tm _ _).mp htr
    have hbt : (tmRun tm input t).state.isSome := by
      cases hc : tmRun tm input t with
      | mk st tape =>
        cases st with
        | none =>
          rw [hc, tm_step_none] at hstep
          cases hstep
        | some _ => rfl
    refine ⟨?_, ?_⟩
    · rw [tmRun, hstep]
    · intro s hs
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
      · exact hsome s hlt
      · exact hbt

/-- The `s`-th Chain-of-Thought step token of `tm` on `input` (valid when `tmRun` has not yet
halted at step `s`). -/
@[expose] def cotTokAt (tm : SingleTapeTM Symbol) (input : List Symbol) (s : ℕ) :
    SimVocab Symbol tm.State :=
  match (tmRun tm input s).state with
  | some q => .stepTok q (tmRun tm input s).BiTape.head
  | none => .eos

/-- The list of `T` Chain-of-Thought step tokens of `tm` on `input`. -/
@[expose] def cotTokens (tm : SingleTapeTM Symbol) (input : List Symbol) (T : ℕ) :
    List (SimVocab Symbol tm.State) :=
  (List.range T).map (cotTokAt tm input)

lemma cotTokens_length (tm : SingleTapeTM Symbol) (input : List Symbol) (T : ℕ) :
    (cotTokens tm input T).length = T := by
  simp [cotTokens]

lemma mem_cotTokens_ne_outSym (tm : SingleTapeTM Symbol) (input : List Symbol) (T : ℕ)
    (a : Symbol) : SimVocab.outSym a ∉ cotTokens tm input T := by
  simp only [cotTokens, List.mem_map, List.mem_range, not_exists, not_and]
  intro s _
  unfold cotTokAt
  cases (tmRun tm input s).state <;> simp

lemma cotTokens_getElem? (tm : SingleTapeTM Symbol) (input : List Symbol) (T s : ℕ) :
    (cotTokens tm input T)[s]? = if s < T then some (cotTokAt tm input s) else none := by
  by_cases hs : s < T
  · simp [cotTokens, hs]
  · simp [cotTokens, hs]

/-- The full autoregressive sequence `[bos] ++ input.map inSym ++ cotTokens ++ output.map outSym
++ [eos]` for a halting `T`-step execution of `tm` mapping `input` to `output`. -/
@[expose] def fullTrace (tm : SingleTapeTM Symbol) (input output : List Symbol) (T : ℕ) :
    List (SimVocab Symbol tm.State) :=
  [.bos] ++ input.map .inSym ++ cotTokens tm input T ++ output.map .outSym ++ [.eos]

lemma fullTrace_eq_append (tm : SingleTapeTM Symbol) (input output : List Symbol) (T : ℕ) :
    fullTrace tm input output T =
      (.bos :: input.map .inSym) ++ (cotTokens tm input T ++ output.map .outSym ++ [.eos]) := by
  simp [fullTrace, List.append_assoc]

lemma fullTrace_length (tm : SingleTapeTM Symbol) (input output : List Symbol) (T : ℕ) :
    (fullTrace tm input output T).length = 1 + input.length + T + output.length + 1 := by
  simp [fullTrace, cotTokens_length]
  omega

/-- Safe total indexing into `fullTrace` (defaulting to `.eos` out of range). -/
@[expose] def traceTok (tm : SingleTapeTM Symbol) (input output : List Symbol) (T r : ℕ) :
    SimVocab Symbol tm.State :=
  (fullTrace tm input output T)[r]?.getD .eos

lemma traceTok_eq_getElem (tm : SingleTapeTM Symbol) (input output : List Symbol) (T r : ℕ)
    (hr : r < (fullTrace tm input output T).length) :
    traceTok tm input output T r = (fullTrace tm input output T)[r]'hr := by
  simp [traceTok, List.getElem?_eq_getElem hr]

lemma fullTrace_getElem?_eq (tm : SingleTapeTM Symbol) (input output : List Symbol) (T r : ℕ) :
    (fullTrace tm input output T)[r]? =
      if r = 0 then some .bos
      else if r ≤ input.length then (input[r - 1]?).map .inSym
      else if r ≤ input.length + T then some (cotTokAt tm input (r - input.length - 1))
      else if r ≤ input.length + T + output.length then
        (output[r - input.length - T - 1]?).map .outSym
      else if r = 1 + input.length + T + output.length then some .eos
      else none := by
  have hdef :
      fullTrace tm input output T =
        .bos :: (input.map .inSym ++
          (cotTokens tm input T ++ (output.map .outSym ++ [.eos]))) := by
    simp [fullTrace, List.append_assoc]
  rw [hdef]
  cases r with
  | zero => simp
  | succ k =>
    simp only [List.getElem?_cons_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    by_cases h1 : k + 1 ≤ input.length
    · have hlt : k < (input.map (SimVocab.inSym (State := tm.State))).length := by
        simp; omega
      simp only [h1, ↓reduceIte, List.getElem?_append_left hlt, List.getElem?_map]
    · have hge1 : (input.map (SimVocab.inSym (State := tm.State))).length ≤ k := by
        simp; omega
      simp only [h1, ↓reduceIte, List.getElem?_append_right hge1, List.length_map]
      by_cases h2 : k + 1 ≤ input.length + T
      · have hlt2 : k - input.length < (cotTokens tm input T).length := by
          rw [cotTokens_length]; omega
        have hlt2' : k - input.length < T := by omega
        simp only [h2, ↓reduceIte, List.getElem?_append_left hlt2, cotTokens_getElem?, hlt2']
        congr 2
        omega
      · have hge2 : (cotTokens tm input T).length ≤ k - input.length := by
          rw [cotTokens_length]; omega
        simp only [h2, ↓reduceIte, List.getElem?_append_right hge2, cotTokens_length]
        by_cases h3 : k + 1 ≤ input.length + T + output.length
        · have hlt3 : k - input.length - T <
              (output.map (SimVocab.outSym (State := tm.State))).length := by
            simp; omega
          have hsub : k + 1 - input.length - T - 1 = k - input.length - T := by omega
          simp only [h3, ↓reduceIte, List.getElem?_append_left hlt3, List.getElem?_map, hsub]
        · have hge3 : (output.map (SimVocab.outSym (State := tm.State))).length ≤
              k - input.length - T := by
            simp; omega
          simp only [h3, ↓reduceIte, List.getElem?_append_right hge3, List.length_map]
          by_cases h4 : k + 1 = 1 + input.length + T + output.length
          · have hz : k - input.length - T - output.length = 0 := by omega
            simp only [h4, ↓reduceIte, hz]
            rfl
          · simp only [h4, ↓reduceIte]
            exact List.getElem?_eq_none (by simp; omega)

lemma traceTok_zero (tm : SingleTapeTM Symbol) (input output : List Symbol) (T : ℕ) :
    traceTok tm input output T 0 = .bos := by
  simp [traceTok, fullTrace_getElem?_eq]

lemma traceTok_inSym (tm : SingleTapeTM Symbol) (input output : List Symbol) (T r : ℕ)
    (hr1 : 1 ≤ r) (hr2 : r ≤ input.length) :
    traceTok tm input output T r = .inSym (input[r - 1]'(by omega)) := by
  have hne : r ≠ 0 := by omega
  have hget := List.getElem?_eq_getElem (by omega : r - 1 < input.length)
  simp [traceTok, fullTrace_getElem?_eq, hne, hr2, hget]

lemma traceTok_cot (tm : SingleTapeTM Symbol) (input output : List Symbol) (T r : ℕ)
    (hr1 : input.length + 1 ≤ r) (hr2 : r ≤ input.length + T) :
    traceTok tm input output T r = cotTokAt tm input (r - input.length - 1) := by
  have hne : r ≠ 0 := by omega
  have hnot1 : ¬ r ≤ input.length := by omega
  simp [traceTok, fullTrace_getElem?_eq, hne, hnot1, hr2]

lemma traceTok_outSym (tm : SingleTapeTM Symbol) (input output : List Symbol) (T r : ℕ)
    (hr1 : input.length + T + 1 ≤ r) (hr2 : r ≤ input.length + T + output.length) :
    traceTok tm input output T r = .outSym (output[r - input.length - T - 1]'(by omega)) := by
  have hne : r ≠ 0 := by omega
  have hnot1 : ¬ r ≤ input.length := by omega
  have hnot2 : ¬ r ≤ input.length + T := by omega
  simp [traceTok, fullTrace_getElem?_eq, hne, hnot1, hnot2, hr2,
    List.getElem?_eq_getElem (by omega : r - input.length - T - 1 < output.length)]

lemma traceTok_eos (tm : SingleTapeTM Symbol) (input output : List Symbol) (T : ℕ) :
    traceTok tm input output T (1 + input.length + T + output.length) = .eos := by
  set r := 1 + input.length + T + output.length
  have hnot1 : ¬ r ≤ input.length := by omega
  have hnot2 : ¬ r ≤ input.length + T := by omega
  have hnot3 : ¬ r ≤ input.length + T + output.length := by omega
  simp [traceTok, fullTrace_getElem?_eq, hnot1, hnot2, hnot3, r]

/-- The absolute tape cell written at trace index `r` (`0` for non-write indices). -/
def traceWriteCell (tm : SingleTapeTM Symbol) (input : List Symbol) (T r : ℕ) : ℤ :=
  if r = 0 then 0
  else if r ≤ input.length then (r - 1 : ℕ)
  else if r ≤ input.length + T then tmHeadPos tm input (r - input.length - 1)
  else 0

/-- The absolute head coordinate strictly before position `r`'s movement (`∑_{j < r} delta`). -/
def traceHeadBefore (tm : SingleTapeTM Symbol) (input : List Symbol) (T r : ℕ) : ℤ :=
  if r ≤ input.length then 0
  else if r ≤ input.length + T then tmHeadPos tm input (r - input.length - 1)
  else tmHeadPos tm input T + ((r - (input.length + T + 1) : ℕ) : ℤ)

/-- The absolute tape cell queried at position `r` to determine token `r + 1`. -/
def traceQueryCell (tm : SingleTapeTM Symbol) (input : List Symbol) (T r : ℕ) : ℤ :=
  if r ≤ input.length then 0
  else if r ≤ input.length + T then tmHeadPos tm input (r - input.length)
  else tmHeadPos tm input T + ((r - (input.length + T) : ℕ) : ℤ)

/-- The tape memory snapshot strictly before position `r`'s write is applied. -/
def traceTapeBefore (tm : SingleTapeTM Symbol) (input : List Symbol) (T r : ℕ) (c : ℤ) :
    Option Symbol :=
  if r ≤ input.length then
    match c with
    | .ofNat n => if n + 1 < r then input[n]? else none
    | .negSucc _ => none
  else if r ≤ input.length + T then
    tmTapeMem tm input (r - input.length - 1) c
  else
    tmTapeMem tm input T c

/-- Bundled invariants of a valid halting `T`-step run of `tm` mapping `input` to `output`. -/
structure ValidTrace (tm : SingleTapeTM Symbol) (input output : List Symbol) (T : ℕ) : Prop where
  /-- All `T` steps execute from non-halting states. -/
  active : ∀ s < T, (tmRun tm input s).state.isSome
  /-- After `T` steps the machine reaches `tm.haltCfg output`. -/
  halted : tmRun tm input T = tm.haltCfg output

lemma validTrace_of_relatesInSteps (tm : SingleTapeTM Symbol) (input output : List Symbol) {T : ℕ}
    (h : Relation.RelatesInSteps tm.TransitionRelation (tm.initCfg input) (tm.haltCfg output) T) :
    ValidTrace tm input output T := by
  obtain ⟨h1, h2⟩ := relatesInSteps_tmRun tm input h
  exact ⟨h2, h1⟩

lemma ValidTrace.cotTokAt_eq {tm : SingleTapeTM Symbol} {input output : List Symbol} {T : ℕ}
    (hv : ValidTrace tm input output T) {s : ℕ} (hs : s < T) :
    ∃ q : tm.State, (tmRun tm input s).state = some q ∧
      cotTokAt tm input s = .stepTok q (tmRun tm input s).BiTape.head := by
  have hsome := hv.active s hs
  cases hq : (tmRun tm input s).state with
  | none => simp [hq] at hsome
  | some q => exact ⟨q, rfl, by simp [cotTokAt, hq]⟩

lemma ValidTrace.traceTok_isBos_iff {tm : SingleTapeTM Symbol} {input output : List Symbol} {T : ℕ}
    (hv : ValidTrace tm input output T) {r : ℕ}
    (hr : r < (fullTrace tm input output T).length) :
    tokIsBos (traceTok tm input output T r) = true ↔ r = 0 := by
  rw [fullTrace_length] at hr
  by_cases h0 : r = 0
  · subst h0; simp [traceTok_zero, tokIsBos]
  · simp only [h0, iff_false, Bool.not_eq_true]
    by_cases h1 : r ≤ input.length
    · rw [traceTok_inSym tm input output T r (by omega) h1]; rfl
    · by_cases h2 : r ≤ input.length + T
      · rw [traceTok_cot tm input output T r (by omega) h2]
        obtain ⟨q, _, hcot⟩ := hv.cotTokAt_eq (s := r - input.length - 1) (by omega)
        rw [hcot]; rfl
      · by_cases h3 : r ≤ input.length + T + output.length
        · rw [traceTok_outSym tm input output T r (by omega) h3]; rfl
        · have heq : r = 1 + input.length + T + output.length := by omega
          subst heq
          rw [traceTok_eos]; rfl

lemma ValidTrace.traceTok_isInSym_iff {tm : SingleTapeTM Symbol} {input output : List Symbol}
    {T : ℕ} (hv : ValidTrace tm input output T) {r : ℕ}
    (hr : r < (fullTrace tm input output T).length) :
    tokIsInSym (traceTok tm input output T r) = true ↔ 1 ≤ r ∧ r ≤ input.length := by
  rw [fullTrace_length] at hr
  by_cases h0 : r = 0
  · subst h0; simp [traceTok_zero, tokIsInSym]
  · by_cases h1 : r ≤ input.length
    · rw [traceTok_inSym tm input output T r (by omega) h1]
      simp only [tokIsInSym, true_iff]
      omega
    · simp only [h1, and_false, iff_false, Bool.not_eq_true]
      by_cases h2 : r ≤ input.length + T
      · rw [traceTok_cot tm input output T r (by omega) h2]
        obtain ⟨q, _, hcot⟩ := hv.cotTokAt_eq (s := r - input.length - 1) (by omega)
        rw [hcot]; rfl
      · by_cases h3 : r ≤ input.length + T + output.length
        · rw [traceTok_outSym tm input output T r (by omega) h3]; rfl
        · have heq : r = 1 + input.length + T + output.length := by omega
          subst heq
          rw [traceTok_eos]; rfl

lemma ValidTrace.traceTok_isWrite_iff {tm : SingleTapeTM Symbol} {input output : List Symbol}
    {T : ℕ} (hv : ValidTrace tm input output T) {r : ℕ}
    (hr : r < (fullTrace tm input output T).length) :
    tokIsWrite (traceTok tm input output T r) = true ↔ 1 ≤ r ∧ r ≤ input.length + T := by
  rw [fullTrace_length] at hr
  by_cases h0 : r = 0
  · subst h0; simp [traceTok_zero, tokIsWrite]
  · by_cases h1 : r ≤ input.length
    · rw [traceTok_inSym tm input output T r (by omega) h1]
      simp only [tokIsWrite, true_iff]
      omega
    · by_cases h2 : r ≤ input.length + T
      · rw [traceTok_cot tm input output T r (by omega) h2]
        obtain ⟨q, _, hcot⟩ := hv.cotTokAt_eq (s := r - input.length - 1) (by omega)
        rw [hcot]
        simp only [tokIsWrite, true_iff]
        omega
      · by_cases h3 : r ≤ input.length + T + output.length
        · rw [traceTok_outSym tm input output T r (by omega) h3]
          simp only [tokIsWrite, Bool.false_eq_true, false_iff]
          omega
        · have heq : r = 1 + input.length + T + output.length := by omega
          subst heq
          rw [traceTok_eos]
          simp only [tokIsWrite, Bool.false_eq_true, false_iff]
          omega

lemma ValidTrace.sum_bos_range {tm : SingleTapeTM Symbol} {input output : List Symbol} {T : ℕ}
    (hv : ValidTrace tm input output T) {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r < (fullTrace tm input output T).length) :
    ∑ j ∈ Finset.range r,
      (if tokIsBos (traceTok tm input output T j) = true then (1 : ℝ) else 0) = 1 := by
  rw [Finset.sum_eq_single 0]
  · simp [traceTok_zero, tokIsBos]
  · intro j hj hj0
    have hjlt : j < (fullTrace tm input output T).length :=
      Nat.lt_trans (Finset.mem_range.mp hj) hr2
    have hfalse : ¬ (tokIsBos (traceTok tm input output T j) = true) := by
      rw [hv.traceTok_isBos_iff hjlt]
      exact hj0
    simp [hfalse]
  · intro h0
    exact (h0 (Finset.mem_range.mpr hr1)).elim

lemma ValidTrace.sum_inSym_range {tm : SingleTapeTM Symbol} {input output : List Symbol} {T : ℕ}
    (hv : ValidTrace tm input output T) {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ input.length) :
    ∑ j ∈ Finset.range r,
      (if tokIsInSym (traceTok tm input output T j) = true then (1 : ℝ) else 0) = (r - 1 : ℕ) := by
  have hlen : r ≤ (fullTrace tm input output T).length := by
    rw [fullTrace_length]; omega
  have hcongr :
      ∑ j ∈ Finset.range r,
        (if tokIsInSym (traceTok tm input output T j) = true then (1 : ℝ) else 0) =
      ∑ j ∈ Finset.range r, (if 1 ≤ j then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < r := Finset.mem_range.mp hj
    have hjlen : j < (fullTrace tm input output T).length := Nat.lt_of_lt_of_le hjlt hlen
    have hle : j ≤ input.length := by omega
    by_cases hj1 : 1 ≤ j
    · have ht : tokIsInSym (traceTok tm input output T j) = true :=
        (hv.traceTok_isInSym_iff hjlen).mpr ⟨hj1, hle⟩
      simp [ht, hj1]
    · have hf : ¬ (tokIsInSym (traceTok tm input output T j) = true) := by
        rw [hv.traceTok_isInSym_iff hjlen]
        omega
      simp [hf, hj1]
  rw [hcongr]
  cases r with
  | zero => omega
  | succ k =>
    rw [Finset.sum_range_succ']
    simp

lemma ValidTrace.sum_delta_range {tm : SingleTapeTM Symbol} {input output : List Symbol} {T : ℕ}
    (hv : ValidTrace tm input output T) :
    ∀ {r : ℕ}, r < (fullTrace tm input output T).length →
      ∑ j ∈ Finset.range r, (tokDelta tm (traceTok tm input output T j) : ℝ) =
        (traceHeadBefore tm input T r : ℝ) := by
  intro r
  induction r with
  | zero =>
    intro _
    simp [traceHeadBefore]
  | succ r ih =>
    intro hr
    have hrprev : r < (fullTrace tm input output T).length := Nat.lt_of_succ_lt hr
    rw [Finset.sum_range_succ, ih hrprev]
    rw [fullTrace_length] at hr hrprev
    by_cases h0 : r = 0
    · subst h0
      rw [traceTok_zero]
      simp only [tokDelta, Int.cast_zero, add_zero, traceHeadBefore]
      by_cases hi : input.length = 0
      · cases T with
        | zero => simp [hi, tmHeadPos]
        | succ T' => simp [hi, tmHeadPos]
      · have hle : 1 ≤ input.length := by omega
        simp [hle]
    · by_cases h1 : r ≤ input.length
      · rw [traceTok_inSym tm input output T r (by omega) h1]
        simp only [tokDelta, Int.cast_zero, add_zero, traceHeadBefore, h1, ↓reduceIte]
        by_cases h1' : r + 1 ≤ input.length
        · simp [h1']
        · have heq : r = input.length := by omega
          subst heq
          by_cases hT : T = 0
          · simp [hT, tmHeadPos]
          · have hle : input.length + 1 ≤ input.length + T := by omega
            simp [hle, tmHeadPos]
      · by_cases h2 : r ≤ input.length + T
        · rw [traceTok_cot tm input output T r (by omega) h2]
          set s := r - input.length - 1
          have hs : s < T := by omega
          obtain ⟨q, hq, hcot⟩ := hv.cotTokAt_eq hs
          rw [hcot]
          have hstep : tmHeadPos tm input (s + 1) =
              tmHeadPos tm input s +
                dirDelta (tm.tr q (tmRun tm input s).BiTape.head).1.movement :=
            tmHeadPos_succ_of_state tm input s q hq
          have hnot1 : ¬ r ≤ input.length := h1
          have hnot1' : ¬ r + 1 ≤ input.length := by omega
          simp only [tokDelta, traceHeadBefore, hnot1, h2, hnot1', ↓reduceIte]
          by_cases h2' : r + 1 ≤ input.length + T
          · simp only [h2', ↓reduceIte]
            have hs' : r + 1 - input.length - 1 = s + 1 := by omega
            rw [hs', hstep]
            push_cast
            rfl
          · simp only [h2', ↓reduceIte]
            have hT : s + 1 = T := by omega
            have hz : r + 1 - (input.length + T + 1) = 0 := by omega
            rw [hz, ← hT, hstep]
            push_cast
            ring
        · have h3 : r ≤ input.length + T + output.length := by omega
          rw [traceTok_outSym tm input output T r (by omega) h3]
          have hnot1 : ¬ r ≤ input.length := h1
          have hnot2 : ¬ r ≤ input.length + T := h2
          have hnot1' : ¬ r + 1 ≤ input.length := by omega
          have hnot2' : ¬ r + 1 ≤ input.length + T := by omega
          simp only [tokDelta, Int.cast_one, traceHeadBefore, hnot1, hnot2, hnot1', hnot2',
            ↓reduceIte]
          have hd : r + 1 - (input.length + T + 1) = (r - (input.length + T + 1)) + 1 := by omega
          rw [hd]
          push_cast
          ring

/-- The set of strictly prior write positions `< r` that wrote to tape cell `c`. -/
def priorWrites (tm : SingleTapeTM Symbol) (input output : List Symbol) (T r : ℕ) (c : ℤ) :
    Finset ℕ :=
  (Finset.range r).filter fun j ↦
    tokIsWrite (traceTok tm input output T j) = true ∧ traceWriteCell tm input T j = c

/-- **Telescoping Tape Sum Invariant**: for every trace position `r` and every tape cell `c : ℤ`:
1. If no strictly prior write targeted cell `c`, then `traceTapeBefore ... r c = none`.
2. If at least one strictly prior write targeted cell `c`, then the sum of one-hot changes
   `e(newSym) - e(oldSym)` over all those writes telescopes exactly to
   `e(traceTapeBefore ... r c) - e(none)`. -/
theorem ValidTrace.telescoping_tape_sum {tm : SingleTapeTM Symbol} {input output : List Symbol}
    {T : ℕ} (hv : ValidTrace tm input output T) :
    ∀ {r : ℕ}, r < (fullTrace tm input output T).length →
      ∀ c : ℤ,
        ((priorWrites tm input output T r c = ∅ →
            traceTapeBefore tm input T r c = none) ∧
         (∀ a : Option Symbol,
            ∑ j ∈ priorWrites tm input output T r c,
              tokDeltaVec tm (traceTok tm input output T j) a =
            optSymOneHot (traceTapeBefore tm input T r c) a - optSymOneHot none a)) := by
  intro r
  induction r with
  | zero =>
    intro _ c
    constructor
    · intro _
      cases c with
      | ofNat n => simp [traceTapeBefore]
      | negSucc n => simp [traceTapeBefore]
    · intro a
      have htb : traceTapeBefore tm input T 0 c = none := by
        cases c with
        | ofNat n => simp [traceTapeBefore]
        | negSucc n => simp [traceTapeBefore]
      simp [priorWrites, htb]
  | succ r ih =>
    intro hr c
    have hrprev : r < (fullTrace tm input output T).length := Nat.lt_of_succ_lt hr
    obtain ⟨ihEmpty, ihSum⟩ := ih hrprev c
    have hfilt :
        priorWrites tm input output T (r + 1) c =
          if tokIsWrite (traceTok tm input output T r) = true ∧
              traceWriteCell tm input T r = c then
            insert r (priorWrites tm input output T r c)
          else
            priorWrites tm input output T r c := by
      simp only [priorWrites, Finset.range_add_one, Finset.filter_insert]
    have hrNotMem : r ∉ priorWrites tm input output T r c := by
      simp [priorWrites]
    rw [fullTrace_length] at hr hrprev
    by_cases h0 : r = 0
    · subst h0
      have hnw : ¬ (tokIsWrite (traceTok tm input output T 0) = true ∧
          traceWriteCell tm input T 0 = c) := by
        simp [traceTok_zero, tokIsWrite]
      have hpw : priorWrites tm input output T 1 c = priorWrites tm input output T 0 c := by
        simp only [hfilt, hnw, ↓reduceIte]
      have htb : traceTapeBefore tm input T 1 c = traceTapeBefore tm input T 0 c := by
        by_cases hi : input.length = 0
        · cases c with
          | ofNat n =>
            by_cases hT : T = 0 <;> simp [traceTapeBefore, hi, hT, tmTapeMem]
          | negSucc n =>
            by_cases hT : T = 0 <;> simp [traceTapeBefore, hi, hT, tmTapeMem]
        · have hle : 1 ≤ input.length := by omega
          cases c with
          | ofNat n => simp [traceTapeBefore, hle]
          | negSucc n => simp [traceTapeBefore, hle]
      rw [hpw, htb]
      exact ⟨ihEmpty, ihSum⟩
    · by_cases h1 : r ≤ input.length
      · have htok := traceTok_inSym tm input output T r (by omega) h1
        have hwc : traceWriteCell tm input T r = ((r - 1 : ℕ) : ℤ) := by
          simp [traceWriteCell, h0, h1]
        have htb_next : traceTapeBefore tm input T (r + 1) c =
            if c = ((r - 1 : ℕ) : ℤ) then some (input[r - 1]'(by omega))
            else traceTapeBefore tm input T r c := by
          by_cases h1' : r + 1 ≤ input.length
          · cases c with
            | ofNat n =>
              simp only [traceTapeBefore, h1, h1', ↓reduceIte, Int.ofNat_eq_natCast, Nat.cast_inj]
              by_cases hn : n = r - 1
              · subst hn
                have hlt1 : r - 1 + 1 < r + 1 := by omega
                simp [hlt1, List.getElem?_eq_getElem (by omega : r - 1 < input.length)]
              · have hiff : (n + 1 < r + 1) ↔ (n + 1 < r) := by omega
                simp [hn, hiff]
            | negSucc n =>
              simp [traceTapeBefore, h1, h1']
          · have heq : r = input.length := by omega
            subst heq
            cases c with
            | ofNat n =>
              have htb_r : traceTapeBefore tm input T input.length (.ofNat n) =
                  if n + 1 < input.length then input[n]? else none := by
                simp [traceTapeBefore]
              have htb_s : traceTapeBefore tm input T (input.length + 1) (.ofNat n) =
                  input[n]? := by
                by_cases hT : T = 0
                · simp [traceTapeBefore, hT, tmTapeMem]
                · have hle : input.length + 1 ≤ input.length + T := by omega
                  simp [traceTapeBefore, hle, tmTapeMem]
              rw [htb_s, htb_r]
              simp only [Int.ofNat_eq_natCast, Nat.cast_inj]
              by_cases hn : n = input.length - 1
              · subst hn
                simp [List.getElem?_eq_getElem (by omega : input.length - 1 < input.length)]
              · simp only [hn, ↓reduceIte]
                by_cases hlt : n + 1 < input.length
                · simp [hlt]
                · simp only [hlt, ↓reduceIte]
                  exact List.getElem?_eq_none (by omega)
            | negSucc n =>
              by_cases hT : T = 0
              · simp [traceTapeBefore, hT, tmTapeMem]
              · have hle : input.length + 1 ≤ input.length + T := by omega
                simp [traceTapeBefore, hle, tmTapeMem]
        by_cases hc : c = ((r - 1 : ℕ) : ℤ)
        · have hcond : tokIsWrite (traceTok tm input output T r) = true ∧
              traceWriteCell tm input T r = c := by
            simp [htok, tokIsWrite, hwc, hc]
          have hpw : priorWrites tm input output T (r + 1) c =
              insert r (priorWrites tm input output T r c) := by
            simp [hfilt, hcond]
          have htb_prev : traceTapeBefore tm input T r c = none := by
            have hnotlt : ¬ (r - 1 + 1 < r) := by omega
            rw [hc]
            simp [traceTapeBefore, h1, hnotlt]
          constructor
          · intro hemp
            rw [hpw] at hemp
            exact (Finset.insert_ne_empty r _ hemp).elim
          · intro a
            rw [hpw, Finset.sum_insert hrNotMem, ihSum a, htb_prev, htb_next, htok]
            simp only [hc, ↓reduceIte, tokDeltaVec, tokNewSym, tokOldSym]
            ring
        · have hcond : ¬ (tokIsWrite (traceTok tm input output T r) = true ∧
              traceWriteCell tm input T r = c) := by
            simp [hwc, Ne.symm hc]
          have hpw : priorWrites tm input output T (r + 1) c =
              priorWrites tm input output T r c := by
            simp only [hfilt, hcond, ↓reduceIte]
          rw [hpw, htb_next]
          simp only [hc, ↓reduceIte]
          exact ⟨ihEmpty, ihSum⟩
      · by_cases h2 : r ≤ input.length + T
        · set s := r - input.length - 1
          have hs : s < T := by omega
          obtain ⟨q, hq, hcot⟩ := hv.cotTokAt_eq hs
          have htok : traceTok tm input output T r = .stepTok q (tmRun tm input s).BiTape.head := by
            rw [traceTok_cot tm input output T r (by omega) h2, hcot]
          have hwc : traceWriteCell tm input T r = tmHeadPos tm input s := by
            simp [traceWriteCell, h0, h1, h2, s]
          have htb_r : traceTapeBefore tm input T r c = tmTapeMem tm input s c := by
            simp [traceTapeBefore, h1, h2, s]
          have htb_next : traceTapeBefore tm input T (r + 1) c = tmTapeMem tm input (s + 1) c := by
            have hnot1' : ¬ r + 1 ≤ input.length := by omega
            by_cases h2' : r + 1 ≤ input.length + T
            · simp only [traceTapeBefore, hnot1', h2', ↓reduceIte]
              have hs' : r + 1 - input.length - 1 = s + 1 := by omega
              rw [hs']
            · simp only [traceTapeBefore, hnot1', h2', ↓reduceIte]
              have hT : s + 1 = T := by omega
              rw [hT]
          have hhead : (tmRun tm input s).BiTape.head =
              tmTapeMem tm input s (tmHeadPos tm input s) := by
            simpa [biTapeRead_zero] using biTapeRead_tmRun tm input s 0
          by_cases hc : c = tmHeadPos tm input s
          · have hcond : tokIsWrite (traceTok tm input output T r) = true ∧
                traceWriteCell tm input T r = c := by
              simp [htok, tokIsWrite, hwc, hc]
            have hpw : priorWrites tm input output T (r + 1) c =
                insert r (priorWrites tm input output T r c) := by
              simp [hfilt, hcond]
            constructor
            · intro hemp
              rw [hpw] at hemp
              exact (Finset.insert_ne_empty r _ hemp).elim
            · intro a
              rw [hpw, Finset.sum_insert hrNotMem, ihSum a, htb_r, htb_next, htok]
              simp only [tokDeltaVec, tokNewSym, tokOldSym, tmTapeMem, hq, hc, ↓reduceIte, hhead]
              ring
          · have hcond : ¬ (tokIsWrite (traceTok tm input output T r) = true ∧
                traceWriteCell tm input T r = c) := by
              simp [hwc, Ne.symm hc]
            have hpw : priorWrites tm input output T (r + 1) c =
                priorWrites tm input output T r c := by
              simp only [hfilt, hcond, ↓reduceIte]
            have htb_eq : traceTapeBefore tm input T (r + 1) c =
                traceTapeBefore tm input T r c := by
              rw [htb_next, htb_r]
              simp [tmTapeMem, hq, hc]
            rw [hpw, htb_eq]
            exact ⟨ihEmpty, ihSum⟩
        · have h3 : r ≤ input.length + T + output.length := by omega
          have htok := traceTok_outSym tm input output T r (by omega) h3
          have hnw : ¬ (tokIsWrite (traceTok tm input output T r) = true ∧
              traceWriteCell tm input T r = c) := by
            simp [htok, tokIsWrite]
          have hpw : priorWrites tm input output T (r + 1) c =
              priorWrites tm input output T r c := by
            simp only [hfilt, hnw, ↓reduceIte]
          have hnot1' : ¬ r + 1 ≤ input.length := by omega
          have hnot2' : ¬ r + 1 ≤ input.length + T := by omega
          have htb_eq : traceTapeBefore tm input T (r + 1) c =
              traceTapeBefore tm input T r c := by
            simp [traceTapeBefore, h1, h2, hnot1', hnot2']
          rw [hpw, htb_eq]
          exact ⟨ihEmpty, ihSum⟩

/-- The true tape symbol at `traceQueryCell tm input T r` after token `r`'s own write. -/
def traceTrueSym (tm : SingleTapeTM Symbol) (input output : List Symbol) (T r : ℕ) :
    Option Symbol :=
  let tok := traceTok tm input output T r
  if tokIsBos tok then none
  else if tokIsInSym tok && decide (r = 1) then tokNewSym tm tok
  else if tokIsStepTok tok && decide (tokDelta tm tok = 0) then tokNewSym tm tok
  else traceTapeBefore tm input T r (traceQueryCell tm input T r)

/-- **Next-Token Exactness**: at every post-prompt position `r`
(`input.length ≤ r < fullTrace.length - 1`), the next token `traceTok ... (r + 1)` equals
`targetNextTok` applied to `(tokNextState, traceTrueSym, tokIsEos)`. -/
theorem ValidTrace.trace_next_token_spec {tm : SingleTapeTM Symbol} {input output : List Symbol}
    {T : ℕ} (hv : ValidTrace tm input output T) {r : ℕ}
    (hr1 : input.length ≤ r) (hr2 : r + 1 < (fullTrace tm input output T).length) :
    traceTok tm input output T (r + 1) =
      targetNextTok
        (tokNextState tm (traceTok tm input output T r))
        (traceTrueSym tm input output T r)
        (tokIsEos (traceTok tm input output T r)) := by
  have hr : r < (fullTrace tm input output T).length := Nat.lt_of_succ_lt hr2
  rw [fullTrace_length] at hr hr2
  have hnotEOS : tokIsEos (traceTok tm input output T r) = false := by
    by_cases h0 : r = 0
    · subst h0; rw [traceTok_zero]; rfl
    · by_cases h1 : r ≤ input.length
      · rw [traceTok_inSym tm input output T r (by omega) h1]; rfl
      · by_cases h2 : r ≤ input.length + T
        · rw [traceTok_cot tm input output T r (by omega) h2]
          obtain ⟨q, _, hcot⟩ := hv.cotTokAt_eq (s := r - input.length - 1) (by omega)
          rw [hcot]; rfl
        · rw [traceTok_outSym tm input output T r (by omega) (by omega)]; rfl
  rw [hnotEOS]
  by_cases hprompt : r = input.length
  · subst hprompt
    have hTpos : 0 < T := by
      by_contra hT0
      have hT : T = 0 := by omega
      have hhalted := hv.halted
      rw [hT] at hhalted
      have hst := congrArg SingleTapeTM.Cfg.state hhalted
      simp [tmRun, tm_initCfg_state, tm_haltCfg_state] at hst
    have hnext : traceTok tm input output T (input.length + 1) = cotTokAt tm input 0 := by
      simpa using traceTok_cot tm input output T (input.length + 1) (by omega) (by omega)
    have hcot0 : cotTokAt tm input 0 = .stepTok tm.q₀ (BiTape.mk₁ input).head := by
      simp [cotTokAt, tmRun, tm_initCfg_state, tm_initCfg_biTape]
    rw [hnext, hcot0]
    cases hlen : input.length with
    | zero =>
      have hnil : input = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      simp [traceTok_zero, tokIsBos, tokNextState, traceTrueSym, targetNextTok, BiTape.mk₁,
        BiTape.nil]
    | succ k =>
      have htok : traceTok tm input output T (k + 1) = .inSym (input[k]'(by omega)) := by
        simpa [hlen] using traceTok_inSym tm input output T (k + 1) (by omega) (by omega)
      have hstate : tokNextState tm (traceTok tm input output T (k + 1)) = some tm.q₀ := by
        rw [htok]; rfl
      have htrue : traceTrueSym tm input output T (k + 1) = (BiTape.mk₁ input).head := by
        have hhead : (BiTape.mk₁ input).head = some (input[0]'(by omega)) := by
          cases input with
          | nil => simp at hlen
          | cons hd tl => rfl
        rw [hhead]
        unfold traceTrueSym
        rw [htok]
        cases k with
        | zero => rfl
        | succ k' =>
          have hqc : traceQueryCell tm input T (k' + 1 + 1) = 0 := by
            simp [traceQueryCell, hlen]
          have hne : k' + 1 + 1 ≠ 1 := by omega
          simp only [tokIsBos, tokIsInSym, tokIsStepTok, Bool.false_eq_true, ↓reduceIte,
            Bool.true_and, decide_eq_true_eq, hne, Bool.false_and, hqc]
          simp [traceTapeBefore, hlen]
      rw [hstate, htrue]
      rfl
  · by_cases hcotPhase : r ≤ input.length + T
    · set s := r - input.length - 1
      have hs : s < T := by omega
      obtain ⟨q, hq, hcot⟩ := hv.cotTokAt_eq hs
      have htok : traceTok tm input output T r = .stepTok q (tmRun tm input s).BiTape.head := by
        rw [traceTok_cot tm input output T r (by omega) hcotPhase, hcot]
      have hstate : tokNextState tm (traceTok tm input output T r) =
          (tmRun tm input (s + 1)).state := by
        rw [htok, tmRun_step_of_isSome tm input s q hq]
        rfl
      have htrue : traceTrueSym tm input output T r = (tmRun tm input (s + 1)).BiTape.head := by
        have hhead' : (tmRun tm input (s + 1)).BiTape.head =
            tmTapeMem tm input (s + 1) (tmHeadPos tm input (s + 1)) := by
          simpa [biTapeRead_zero] using biTapeRead_tmRun tm input (s + 1) 0
        rw [hhead']
        have hqc : traceQueryCell tm input T r = tmHeadPos tm input (s + 1) := by
          have hnot1 : ¬ r ≤ input.length := by omega
          have hs1 : r - input.length = s + 1 := by omega
          simp [traceQueryCell, hnot1, hcotPhase, hs1]
        have htb : traceTapeBefore tm input T r (tmHeadPos tm input (s + 1)) =
            tmTapeMem tm input s (tmHeadPos tm input (s + 1)) := by
          have hnot1 : ¬ r ≤ input.length := by omega
          simp [traceTapeBefore, hnot1, hcotPhase, s]
        unfold traceTrueSym
        rw [htok]
        simp only [tokIsBos, tokIsInSym, tokIsStepTok, Bool.false_eq_true, ↓reduceIte,
          Bool.false_and, Bool.true_and, decide_eq_true_eq]
        by_cases hstay : tokDelta tm (.stepTok q (tmRun tm input s).BiTape.head) = 0
        · simp only [hstay, ↓reduceIte, tokNewSym]
          have hpos_eq : tmHeadPos tm input (s + 1) = tmHeadPos tm input s := by
            rw [tmHeadPos_succ_of_state tm input s q hq]
            simp only [tokDelta] at hstay
            omega
          simp [tmTapeMem, hq, hpos_eq]
        · simp only [hstay, ↓reduceIte, hqc, htb]
          have hpos_ne : tmHeadPos tm input (s + 1) ≠ tmHeadPos tm input s := by
            rw [tmHeadPos_succ_of_state tm input s q hq]
            simp only [tokDelta] at hstay
            omega
          simp [tmTapeMem, hq, hpos_ne]
      rw [hstate, htrue]
      by_cases hnextCot : r + 1 ≤ input.length + T
      · have hs1 : s + 1 < T := by omega
        obtain ⟨q', hq', hcot'⟩ := hv.cotTokAt_eq hs1
        have hnext : traceTok tm input output T (r + 1) = cotTokAt tm input (s + 1) := by
          have : r + 1 - input.length - 1 = s + 1 := by omega
          rw [traceTok_cot tm input output T (r + 1) (by omega) hnextCot, this]
        rw [hnext, hcot', hq']
        rfl
      · have hsT : s + 1 = T := by omega
        rw [hsT, hv.halted]
        simp only [tm_haltCfg_state, tm_haltCfg_biTape, targetNextTok]
        cases hout : output with
        | nil =>
          have hnext : traceTok tm input [] T (r + 1) = .eos := by
            have heq : r + 1 = 1 + input.length + T + ([] : List Symbol).length := by simp; omega
            rw [heq]
            exact traceTok_eos tm input [] T
          simp [hnext, BiTape.mk₁, BiTape.nil]
        | cons hd tl =>
          have hnext : traceTok tm input (hd :: tl) T (r + 1) = .outSym hd := by
            have hsub : r + 1 - input.length - T - 1 = 0 := by omega
            have hget := traceTok_outSym tm input (hd :: tl) T (r + 1) (by omega) (by simp; omega)
            simpa [hsub] using hget
          simp [hnext, BiTape.mk₁]
    · set k := r - input.length - T - 1
      have hk : k < output.length := by omega
      have htok := traceTok_outSym tm input output T r (by omega) (by omega)
      have hstate : tokNextState tm (traceTok tm input output T r) = none := by
        rw [htok]; rfl
      have htrue : traceTrueSym tm input output T r = output[k + 1]? := by
        have hnot1 : ¬ r ≤ input.length := by omega
        have hnot2 : ¬ r ≤ input.length + T := hcotPhase
        have hqc : traceQueryCell tm input T r = tmHeadPos tm input T + ((k + 1 : ℕ) : ℤ) := by
          have hk1 : r - (input.length + T) = k + 1 := by omega
          simp [traceQueryCell, hnot1, hnot2, hk1]
        have htb : traceTapeBefore tm input T r (tmHeadPos tm input T + ((k + 1 : ℕ) : ℤ)) =
            tmTapeMem tm input T (tmHeadPos tm input T + ((k + 1 : ℕ) : ℤ)) := by
          simp [traceTapeBefore, hnot1, hnot2]
        unfold traceTrueSym
        rw [htok]
        simp only [tokIsBos, tokIsInSym, tokIsStepTok, Bool.false_eq_true, ↓reduceIte,
          Bool.false_and, hqc, htb]
        rw [← biTapeRead_tmRun tm input T ((k + 1 : ℕ) : ℤ), hv.halted]
        simpa [tm_haltCfg_biTape] using biTapeRead_mk₁ output ((k + 1 : ℕ) : ℤ)
      rw [hstate, htrue]
      by_cases hk1 : k + 1 < output.length
      · have hnext : traceTok tm input output T (r + 1) = .outSym (output[k + 1]'hk1) := by
          have hsub : r + 1 - input.length - T - 1 = k + 1 := by omega
          have hget := traceTok_outSym tm input output T (r + 1) (by omega) (by omega)
          simpa [hsub] using hget
        rw [hnext, List.getElem?_eq_getElem hk1]
        rfl
      · have hnext : traceTok tm input output T (r + 1) = .eos := by
          have heq : r + 1 = 1 + input.length + T + output.length := by omega
          rw [heq]
          exact traceTok_eos tm input output T
        rw [hnext, List.getElem?_eq_none (by omega)]
        rfl

lemma ValidTrace.sum_inSym_range_general {tm : SingleTapeTM Symbol} {input output : List Symbol}
    {T : ℕ} (hv : ValidTrace tm input output T) {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r < (fullTrace tm input output T).length) :
    ∑ j ∈ Finset.range r,
      (if tokIsInSym (traceTok tm input output T j) = true then (1 : ℝ) else 0) =
        ((min (r - 1) input.length : ℕ) : ℝ) := by
  by_cases hle : r ≤ input.length
  · have hmin : min (r - 1) input.length = r - 1 := Nat.min_eq_left (by omega)
    rw [hmin]
    exact hv.sum_inSym_range hr1 hle
  · have hmin : min (r - 1) input.length = input.length := Nat.min_eq_right (by omega)
    rw [hmin]
    have hsplit : Finset.range r =
        Finset.range (input.length + 1) ∪ (Finset.Ico (input.length + 1) r) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range (input.length + 1)) (Finset.Ico (input.length + 1) r) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have h2 : ∑ j ∈ Finset.Ico (input.length + 1) r,
        (if tokIsInSym (traceTok tm input output T j) = true then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_Ico] at hj
      have hjlen : j < (fullTrace tm input output T).length := Nat.lt_trans hj.2 hr2
      have hfalse : ¬ (tokIsInSym (traceTok tm input output T j) = true) := by
        rw [hv.traceTok_isInSym_iff hjlen]; omega
      simp [hfalse]
    rw [h2, add_zero]
    by_cases hi : input.length = 0
    · rw [hi]
      simp [traceTok_zero]
    · rw [Finset.sum_range_succ, hv.sum_inSym_range (by omega) le_rfl]
      have hlen_i : input.length < (fullTrace tm input output T).length := by
        rw [fullTrace_length]; omega
      have ht : tokIsInSym (traceTok tm input output T input.length) = true :=
        (hv.traceTok_isInSym_iff hlen_i).mpr ⟨by omega, le_rfl⟩
      simp only [ht, ↓reduceIte]
      have : input.length - 1 + 1 = input.length := by omega
      exact_mod_cast this

lemma ValidTrace.traceWriteCell_inSym {tm : SingleTapeTM Symbol} {input output : List Symbol}
    {T : ℕ} (hv : ValidTrace tm input output T) {r : ℕ}
    (hr : r < (fullTrace tm input output T).length)
    (hin : tokIsInSym (traceTok tm input output T r) = true) :
    traceWriteCell tm input T r = ((min (r - 1) input.length : ℕ) : ℤ) := by
  have hrange := (hv.traceTok_isInSym_iff hr).mp hin
  have h0 : r ≠ 0 := by omega
  have hmin : min (r - 1) input.length = r - 1 := Nat.min_eq_left (by omega)
  simp [traceWriteCell, h0, hrange.2, hmin]

lemma ValidTrace.traceWriteCell_stepTok {tm : SingleTapeTM Symbol} {input output : List Symbol}
    {T : ℕ} (hv : ValidTrace tm input output T) {r : ℕ}
    (hr : r < (fullTrace tm input output T).length)
    (hst : tokIsStepTok (traceTok tm input output T r) = true) :
    traceWriteCell tm input T r = traceHeadBefore tm input T r := by
  have hw : tokIsWrite (traceTok tm input output T r) = true := by
    cases h : traceTok tm input output T r <;> simp [h] at hst ⊢
  have hwr := (hv.traceTok_isWrite_iff hr).mp hw
  have h0 : r ≠ 0 := by omega
  have hnotIn : ¬ (r ≤ input.length) := by
    intro hle
    have hin : tokIsInSym (traceTok tm input output T r) = true :=
      (hv.traceTok_isInSym_iff hr).mpr ⟨hwr.1, hle⟩
    cases h : traceTok tm input output T r <;> simp [h] at hst hin
  simp [traceWriteCell, traceHeadBefore, h0, hnotIn, hwr.2]

lemma ValidTrace.traceQueryCell_eq_zero_of_le {tm : SingleTapeTM Symbol} {input : List Symbol}
    {T r : ℕ} (hr : r ≤ input.length) :
    traceQueryCell tm input T r = 0 := by
  simp [traceQueryCell, hr]

lemma ValidTrace.traceHeadBefore_add_tokDelta {tm : SingleTapeTM Symbol}
    {input output : List Symbol} {T : ℕ} (hv : ValidTrace tm input output T) {r : ℕ}
    (hr : r < (fullTrace tm input output T).length)
    (hstep : tokIsStepTok (traceTok tm input output T r) = true ∨
      tokIsOutSym (traceTok tm input output T r) = true) :
    traceHeadBefore tm input T r + tokDelta tm (traceTok tm input output T r) =
      traceQueryCell tm input T r := by
  rw [fullTrace_length] at hr
  by_cases h0 : r = 0
  · subst h0; simp [traceTok_zero] at hstep
  · by_cases h1 : r ≤ input.length
    · rw [traceTok_inSym tm input output T r (by omega) h1] at hstep
      simp at hstep
    · by_cases h2 : r ≤ input.length + T
      · set s := r - input.length - 1
        obtain ⟨q, hq, hcot⟩ := hv.cotTokAt_eq (s := s) (by omega)
        have htok : traceTok tm input output T r = .stepTok q (tmRun tm input s).BiTape.head := by
          rw [traceTok_cot tm input output T r (by omega) h2, hcot]
        have hs1 : r - input.length = s + 1 := by omega
        simp only [traceHeadBefore, traceQueryCell, h1, h2, ↓reduceIte, htok, tokDelta_stepTok, hs1]
        exact (tmHeadPos_succ_of_state tm input s q hq).symm
      · by_cases h3 : r ≤ input.length + T + output.length
        · have htok := traceTok_outSym tm input output T r (by omega) h3
          simp only [traceHeadBefore, traceQueryCell, h1, h2, ↓reduceIte, htok, tokDelta_outSym]
          have hd : r - (input.length + T) = (r - (input.length + T + 1)) + 1 := by omega
          rw [hd]
          push_cast
          ring
        · have heq : r = 1 + input.length + T + output.length := by omega
          subst heq
          rw [traceTok_eos] at hstep
          simp at hstep

lemma traceTrueSym_eq (tm : SingleTapeTM Symbol) (input output : List Symbol) (T r : ℕ) :
    traceTrueSym tm input output T r =
      let tok := traceTok tm input output T r
      if tokIsBos tok then none
      else if tokIsInSym tok && decide (r = 1) then tokNewSym tm tok
      else if tokIsStepTok tok && decide (tokDelta tm tok = 0) then tokNewSym tm tok
      else traceTapeBefore tm input T r (traceQueryCell tm input T r) := by
  rfl

lemma mem_priorWrites (tm : SingleTapeTM Symbol) (input output : List Symbol) (T r j : ℕ) (c : ℤ) :
    j ∈ priorWrites tm input output T r c ↔
      j < r ∧ tokIsWrite (traceTok tm input output T j) = true ∧
        traceWriteCell tm input T j = c := by
  simp [priorWrites]

end DeterministicRun

end Papers.arxiv_2605_20531
