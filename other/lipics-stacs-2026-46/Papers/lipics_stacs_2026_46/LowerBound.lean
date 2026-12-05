module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Goncharov, Alexander S. Kulikov, and
   Georgie Levtsov, "Smaller Circuits for Bit Addition", lipics-stacs-2026-46, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2026.46. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2026_46.Blocks
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gate-Elimination Lower Bound for Increment and Bit Addition (Section 4)

Formalizes Section 4 (Theorem 2) and its impossibility corollaries:
- `SimpOutCircuit`: straight-line circuits with output constants and negation flags, preserving
  circuit complexity semantics.
- `incBits_size_ge`: `size(INC_n) ≥ 2n - 2` by induction via gate elimination.
- `addBitSig_size_ge`: `size(BA_{n+1}^{0,0,1,...,n-1}) ≥ 2n - 2` (Theorem 2).
- `alpha_impossibility` & `beta_impossibility`: impossibility of `5n - αm - O(1)` for `α > 3`
  and `4.5n - βm - O(1)` for `β > 2.5`.
-/

public section

namespace Papers.lipics_stacs_2026_46

open Cslib Cslib.Circuits

/-- A full-basis circuit whose outputs are `SimpWire`s (allowing output constants and negations
without adding extra gates). -/
structure SimpOutCircuit (n m : ℕ) where
  /-- Number of binary gates in the program. -/
  size : ℕ
  /-- Straight-line gate program. -/
  prog : Program (fullSignature 2 Bool) n size
  /-- Output wires (possibly constant or negated). -/
  outputs : Fin m → SimpWire n size

/-- Evaluate a `SimpOutCircuit` on an input assignment. -/
@[expose] def SimpOutCircuit.eval {n m : ℕ} (c : SimpOutCircuit n m) (x : BitString n) :
    BitString m :=
  fun j => (c.outputs j).eval c.prog x

/-- Embed an ordinary full-basis `Circuit` into `SimpOutCircuit` with the same gate count. -/
@[expose] def SimpOutCircuit.ofCircuit {n m : ℕ}
    (c : Circuit (fullSignature 2 Bool) n m) : SimpOutCircuit n m :=
  ⟨c.size, c.program, fun j => .wire (c.outputs j) false⟩

@[simp] theorem SimpOutCircuit.ofCircuit_eval {n m : ℕ}
    (c : Circuit (fullSignature 2 Bool) n m) (x : BitString n) :
    (SimpOutCircuit.ofCircuit c).eval x = c.eval fullBoolInterpretation x := by
  funext j
  simp [SimpOutCircuit.eval, SimpOutCircuit.ofCircuit, SimpWire.eval_wire, Circuit.eval]

/-! ### Unary-Folding Program Optimizer (`allowFlip = true`) -/

private structure OptRes (n' g' : ℕ) where
  added : ℕ
  added_le : added ≤ 1
  prog : Program (fullSignature 2 Bool) n' (g' + added)
  lift : SimpWire n' g' → SimpWire n' (g' + added)
  out : SimpWire n' (g' + added)

private def foldU {n' g' : ℕ} (h : Bool → Bool) (w : Wire n' g') : SimpWire n' g' :=
  if h false == h true then .const (h false) else .wire w (h false)

private theorem foldU_eval {n' g' : ℕ} (p : Program (fullSignature 2 Bool) n' g')
    (h : Bool → Bool) (w : Wire n' g') (y : Fin n' → Bool) :
    (foldU h w).eval p y = h (p.trace fullBoolInterpretation y w) := by
  unfold foldU
  by_cases hc : (h false == h true) = true
  · rw [ite_eq_left hc]
    cases h0 : h false <;> cases h1 : h true <;>
      cases hw : p.trace fullBoolInterpretation y w <;>
        simp_all [SimpWire.eval_const]
  · rw [ite_eq_right hc]
    cases h0 : h false <;> cases h1 : h true <;>
      cases hw : p.trace fullBoolInterpretation y w <;>
        simp_all [SimpWire.eval_wire]

private def applyFnOpt {n' g' : ℕ} (p : Program (fullSignature 2 Bool) n' g')
    (f : (Fin 2 → Bool) → Bool) (s0 s1 : SimpWire n' g') : OptRes n' g' :=
  match s0, s1 with
  | .const b0, .const b1 => ⟨0, Nat.zero_le 1, p, id, .const (f ![b0, b1])⟩
  | .const b0, .wire w1 fl1 =>
    ⟨0, Nat.zero_le 1, p, id, foldU (fun z => f ![b0, xor z fl1]) w1⟩
  | .wire w0 fl0, .const b1 =>
    ⟨0, Nat.zero_le 1, p, id, foldU (fun z => f ![xor z fl0, b1]) w0⟩
  | .wire w0 fl0, .wire w1 fl1 =>
    let f' : (Fin 2 → Bool) → Bool := fun v => f ![xor (v 0) fl0, xor (v 1) fl1]
    if w0 == w1 then
      ⟨0, Nat.zero_le 1, p, id, foldU (fun z => f' ![z, z]) w0⟩
    else
      let line' : Line (fullSignature 2 Bool) n' g' := ⟨.fn f', ![w0, w1]⟩
      ⟨1, le_rfl, p.gate line', SimpWire.castSucc, .wire (.gate (Fin.last g')) false⟩

private theorem applyFnOpt_eval {n' g' : ℕ} (p : Program (fullSignature 2 Bool) n' g')
    (f : (Fin 2 → Bool) → Bool) (s0 s1 : SimpWire n' g') (y : Fin n' → Bool) :
    (∀ sw, ((applyFnOpt p f s0 s1).lift sw).eval (applyFnOpt p f s0 s1).prog y =
      sw.eval p y) ∧
    (applyFnOpt p f s0 s1).out.eval (applyFnOpt p f s0 s1).prog y =
      f ![s0.eval p y, s1.eval p y] := by
  cases s0 with
  | const b0 =>
    cases s1 with
    | const b1 =>
      refine ⟨fun _ => rfl, ?_⟩
      simp [applyFnOpt, SimpWire.eval_const]
    | wire w1 fl1 =>
      refine ⟨fun _ => rfl, ?_⟩
      simpa [applyFnOpt, SimpWire.eval_const, SimpWire.eval_wire] using
        foldU_eval p (fun z => f ![b0, xor z fl1]) w1 y
  | wire w0 fl0 =>
    cases s1 with
    | const b1 =>
      refine ⟨fun _ => rfl, ?_⟩
      simpa [applyFnOpt, SimpWire.eval_const, SimpWire.eval_wire] using
        foldU_eval p (fun z => f ![xor z fl0, b1]) w0 y
    | wire w1 fl1 =>
      dsimp only [applyFnOpt]
      by_cases hw : (w0 == w1) = true
      · rw [ite_eq_left hw]
        refine ⟨fun _ => rfl, ?_⟩
        have hweq : w0 = w1 := beq_iff_eq.mp hw
        subst hweq
        simpa [SimpWire.eval_wire] using foldU_eval p (fun z => f ![xor z fl0, xor z fl1]) w0 y
      · rw [ite_eq_right hw]
        refine ⟨fun sw => SimpWire.eval_castSucc p _ y sw, ?_⟩
        simp only [SimpWire.eval_wire, Bool.xor_false]
        change (p.gate _).eval fullBoolInterpretation y (Fin.last g') = _
        rw [Program.eval_gate_last, line_eval_fullBool_fn]
        congr 1

private theorem lineCases {n g : ℕ} {motive : Line (fullSignature 2 Bool) n g → Prop}
    (con : ∀ (b : Bool) (wires : Fin ((fullSignature 2 Bool).Arity (.con b)) → Wire n g),
      motive ⟨.con b, wires⟩)
    (fn : ∀ (f : (Fin 2 → Bool) → Bool) (wires : Fin 2 → Wire n g), motive ⟨.fn f, wires⟩)
    (l : Line (fullSignature 2 Bool) n g) : motive l := by
  rcases l with ⟨op, wires⟩
  cases op with
  | con b => exact con b wires
  | fn f => exact fn f wires

private def compileOptGate {n' n g : ℕ} (init : Fin n → SimpWire n' 0)
    (st : SubstState n' n g) (line : Line (fullSignature 2 Bool) n g) :
    SubstState n' n (g + 1) :=
  match h : (line.op : FullOp 2 Bool) with
  | .con b =>
    ⟨st.g', st.prog, Fin.snoc st.gateWires (.const b), Nat.le_succ_of_le st.size_le⟩
  | .fn f =>
    let wires' : Fin 2 → Wire n g := fun i =>
      line.wires (Fin.cast (congrArg (fullSignature 2 Bool).Arity h).symm i)
    let s0 := st.lookup init (wires' 0)
    let s1 := st.lookup init (wires' 1)
    let res := applyFnOpt st.prog f s0 s1
    ⟨st.g' + res.added, res.prog, Fin.snoc (fun j => res.lift (st.gateWires j)) res.out,
      Nat.le_trans (Nat.add_le_add st.size_le res.added_le) le_rfl⟩

private def compileOpt {n' n : ℕ} (init : Fin n → SimpWire n' 0) :
    ∀ {g : ℕ}, Program (fullSignature 2 Bool) n g → SubstState n' n g
  | 0, .empty => ⟨0, .empty, Fin.elim0, le_rfl⟩
  | _ + 1, .gate p line => compileOptGate init (compileOpt init p) line

private theorem compileOpt_eval {n' n : ℕ} (init : Fin n → SimpWire n' 0)
    {g : ℕ} (p : Program (fullSignature 2 Bool) n g) (y : Fin n' → Bool) (x : Fin n → Bool)
    (hinit : ∀ i, (init i).eval Program.empty y = x i) (w : Wire n g) :
    ((compileOpt init p).lookup init w).eval (compileOpt init p).prog y =
      p.trace fullBoolInterpretation x w := by
  induction p with
  | empty =>
    cases w with
    | input i =>
      simp only [SubstState.lookup_input, compileOpt, SimpWire.eval_ofZero, Program.trace_input]
      exact hinit i
    | gate j => exact j.elim0
  | gate p line ih =>
    induction line using lineCases with
    | con b wires =>
      have hcg : compileOpt init (p.gate ⟨.con b, wires⟩) =
          ⟨(compileOpt init p).g', (compileOpt init p).prog,
            Fin.snoc (compileOpt init p).gateWires (.const b),
            Nat.le_succ_of_le (compileOpt init p).size_le⟩ := rfl
      cases w with
      | input i =>
        rw [hcg]
        simp only [SubstState.lookup_input, SimpWire.eval_ofZero, Program.trace_input]
        exact hinit i
      | gate j =>
        cases j using Fin.lastCases with
        | last =>
          rw [hcg]
          simp only [SubstState.lookup_gate, Fin.snoc_last, SimpWire.eval_const]
          change b = (p.gate ⟨.con b, wires⟩).eval fullBoolInterpretation x (Fin.last _)
          rw [Program.eval_gate_last]
          rfl
        | cast j =>
          rw [hcg]
          simp only [SubstState.lookup_gate, Fin.snoc_castSucc]
          change _ = (p.gate _).trace fullBoolInterpretation x (Wire.gate j).castSucc
          rw [Program.trace_gate_castSucc]
          exact ih (.gate j)
    | fn f wires =>
      let st := compileOpt init p
      let res := applyFnOpt st.prog f (st.lookup init (wires 0)) (st.lookup init (wires 1))
      have hcg : compileOpt init (p.gate ⟨.fn f, wires⟩) =
          ⟨st.g' + res.added, res.prog,
            Fin.snoc (fun j => res.lift (st.gateWires j)) res.out,
            Nat.le_trans (Nat.add_le_add st.size_le res.added_le) le_rfl⟩ := rfl
      have hstep := applyFnOpt_eval st.prog f (st.lookup init (wires 0))
        (st.lookup init (wires 1)) y
      rcases hstep with ⟨hlift, hout⟩
      cases w with
      | input i =>
        rw [hcg]
        simp only [SubstState.lookup_input, SimpWire.eval_ofZero, Program.trace_input]
        exact hinit i
      | gate j =>
        cases j using Fin.lastCases with
        | last =>
          rw [hcg]
          simp only [SubstState.lookup_gate, Fin.snoc_last]
          rw [hout]
          change _ = (p.gate ⟨.fn f, wires⟩).eval fullBoolInterpretation x (Fin.last _)
          rw [Program.eval_gate_last, line_eval_fullBool_fn]
          congr 1
          funext i
          fin_cases i
          · dsimp; exact ih (wires 0)
          · dsimp; exact ih (wires 1)
        | cast j =>
          rw [hcg]
          simp only [SubstState.lookup_gate, Fin.snoc_castSucc]
          rw [hlift]
          change _ = (p.gate _).trace fullBoolInterpretation x (Wire.gate j).castSucc
          rw [Program.trace_gate_castSucc]
          exact ih (.gate j)

private def evalSimpWireOpt {n' n g : ℕ} (init : Fin n → SimpWire n' 0)
    (st : SubstState n' n g) : SimpWire n g → SimpWire n' st.g'
  | .const b => .const b
  | .wire w fl =>
    match st.lookup init w with
    | .const b => .const (xor b fl)
    | .wire w' fl' => .wire w' (xor fl' fl)

private theorem evalSimpWireOpt_eval {n' n g : ℕ} (init : Fin n → SimpWire n' 0)
    (p : Program (fullSignature 2 Bool) n g) (y : Fin n' → Bool) (x : Fin n → Bool)
    (hinit : ∀ i, (init i).eval Program.empty y = x i) (sw : SimpWire n g) :
    (evalSimpWireOpt init (compileOpt init p) sw).eval (compileOpt init p).prog y =
      sw.eval p x := by
  cases sw with
  | const b => rfl
  | wire w fl =>
    have hev := compileOpt_eval init p y x hinit w
    dsimp only [evalSimpWireOpt]
    cases h : (compileOpt init p).lookup init w with
    | const b =>
      rw [h] at hev
      simp only [SimpWire.eval_const, SimpWire.eval_wire] at hev ⊢
      rw [← hev]
    | wire w' fl' =>
      rw [h] at hev
      simp only [SimpWire.eval_wire] at hev ⊢
      rw [← hev, Bool.xor_assoc]

/-! ### Input-Use Counting, Gate 0 Extraction, and Non-Use Invariance -/

private def usesInput {n : ℕ} (i : Fin n) {g : ℕ} (line : Line (fullSignature 2 Bool) n g) :
    Bool :=
  match h : (line.op : FullOp 2 Bool) with
  | .con _ => false
  | .fn _ =>
    let wires' : Fin 2 → Wire n g := fun k =>
      line.wires (Fin.cast (congrArg (fullSignature 2 Bool).Arity h).symm k)
    (wires' 0 == Wire.input i) || (wires' 1 == Wire.input i)

private def countUses {n : ℕ} (i : Fin n) :
    ∀ {g : ℕ}, Program (fullSignature 2 Bool) n g → ℕ
  | 0, .empty => 0
  | _ + 1, .gate p line => countUses i p + if usesInput i line then 1 else 0

private theorem countUses_subst_le {n' n : ℕ} (i : Fin n) (b : Bool)
    (init : Fin n → SimpWire n' 0) (hinit : init i = .const b) :
    ∀ {g : ℕ} (p : Program (fullSignature 2 Bool) n g),
      (compileOpt init p).g' + countUses i p ≤ g := by
  intro g p
  induction p with
  | empty => simp [compileOpt, countUses]
  | gate p line ih =>
    induction line using lineCases with
    | con c wires =>
      change (compileOpt init p).g' + (countUses i p + 0) ≤ _
      omega
    | fn f wires =>
      let st := compileOpt init p
      let s0 := st.lookup init (wires 0)
      let s1 := st.lookup init (wires 1)
      let res := applyFnOpt st.prog f s0 s1
      change (st.g' + res.added) + (countUses i p +
        if (wires 0 == Wire.input i) || (wires 1 == Wire.input i) then 1 else 0) ≤ _
      by_cases hu : ((wires 0 == Wire.input i) || (wires 1 == Wire.input i)) = true
      · rw [ite_eq_left hu]
        have hzero : res.added = 0 := by
          rcases Bool.or_eq_true _ _ |>.mp hu with h0 | h1
          · have hw0 : wires 0 = .input i := beq_iff_eq.mp h0
            have hs0 : s0 = .const b := by
              simp [s0, hw0, SubstState.lookup_input, hinit, SimpWire.ofZero_const]
            dsimp only [res, applyFnOpt]
            rw [hs0]
            cases s1 <;> rfl
          · have hw1 : wires 1 = .input i := beq_iff_eq.mp h1
            have hs1 : s1 = .const b := by
              simp [s1, hw1, SubstState.lookup_input, hinit, SimpWire.ofZero_const]
            dsimp only [res, applyFnOpt]
            rw [hs1]
            cases s0 <;> rfl
        dsimp only [st] at *
        omega
      · rw [ite_eq_right hu]
        have hle := res.added_le
        dsimp only [st] at *
        omega

private def firstGate {n : ℕ} :
    ∀ {g : ℕ}, Program (fullSignature 2 Bool) n (g + 1) → Line (fullSignature 2 Bool) n 0
  | 0, .gate .empty line => line
  | _ + 1, .gate p _ => firstGate p

private theorem countUses_firstGate {n : ℕ} (i : Fin n) {g : ℕ}
    (p : Program (fullSignature 2 Bool) n (g + 1)) (hu : usesInput i (firstGate p) = true) :
    1 ≤ countUses i p := by
  induction g with
  | zero =>
    cases p with
    | gate p0 line =>
      cases p0
      simp only [firstGate] at hu
      simp [countUses, hu]
  | succ g ih =>
    cases p with
    | gate p0 line =>
      have ih' := ih p0 hu
      simp only [countUses]
      omega

private def noLaterInputUse {n : ℕ} (i : Fin n) :
    ∀ {g : ℕ}, Program (fullSignature 2 Bool) n (g + 1) → Prop
  | 0, .gate _ _ => True
  | _ + 1, .gate p line => usesInput i line = false ∧ noLaterInputUse i p

private theorem noLaterInputUse_of_countUses_le_one {n : ℕ} (i : Fin n) {g : ℕ}
    (p : Program (fullSignature 2 Bool) n (g + 1))
    (hu : usesInput i (firstGate p) = true) (hc : countUses i p ≤ 1) :
    noLaterInputUse i p := by
  induction g with
  | zero =>
    cases p
    trivial
  | succ g ih =>
    cases p with
    | gate p0 line =>
      have hge := countUses_firstGate i p0 hu
      simp only [countUses] at hc
      have hfl : usesInput i line = false := by
        cases h : usesInput i line <;> simp_all
      exact ⟨hfl, ih p0 hu (by omega)⟩

private theorem usesInput_fn {n g : ℕ} (i : Fin n) (f : (Fin 2 → Bool) → Bool)
    (wires : Fin 2 → Wire n g) :
    usesInput i ⟨.fn f, wires⟩ = ((wires 0 == Wire.input i) || (wires 1 == Wire.input i)) := rfl

private theorem compileOptGate_fn_g' {n' n g : ℕ} (init : Fin n → SimpWire n' 0)
    (st : SubstState n' n g) (f : (Fin 2 → Bool) → Bool) (wires : Fin 2 → Wire n g) :
    (compileOptGate init st ⟨.fn f, wires⟩).g' =
      st.g' + (applyFnOpt st.prog f (st.lookup init (wires 0)) (st.lookup init (wires 1))).added :=
  rfl

private theorem program_eval_eq_of_noLaterInputUse {n : ℕ} (i j : Fin n) (x x' : BitString n)
    (hagree : ∀ k, k ≠ i → k ≠ j → x k = x' k) :
    ∀ {g : ℕ} (p : Program (fullSignature 2 Bool) n (g + 1)),
      noLaterInputUse i p → noLaterInputUse j p →
      p.eval fullBoolInterpretation x ⟨0, Nat.zero_lt_succ g⟩ =
        p.eval fullBoolInterpretation x' ⟨0, Nat.zero_lt_succ g⟩ →
      ∀ m : Fin (g + 1),
        p.eval fullBoolInterpretation x m = p.eval fullBoolInterpretation x' m := by
  intro g
  induction g with
  | zero =>
    intro p _ _ h0 m
    have hm : m = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    subst hm
    exact h0
  | succ g ih =>
    intro p hi hj h0 m
    cases p with
    | gate p0 line =>
      have h0' : p0.eval fullBoolInterpretation x ⟨0, Nat.zero_lt_succ g⟩ =
          p0.eval fullBoolInterpretation x' ⟨0, Nat.zero_lt_succ g⟩ := by
        rw [show (⟨0, Nat.zero_lt_succ (g + 1)⟩ : Fin (g + 2)) =
            (⟨0, Nat.zero_lt_succ g⟩ : Fin (g + 1)).castSucc from rfl] at h0
        rwa [Program.eval_gate_castSucc, Program.eval_gate_castSucc] at h0
      have ih_eq := ih p0 hi.2 hj.2 h0'
      cases m using Fin.lastCases with
      | last =>
        rw [Program.eval_gate_last, Program.eval_gate_last]
        induction line using lineCases with
        | con b wires => rfl
        | fn f wires =>
          rw [line_eval_fullBool_fn, line_eval_fullBool_fn]
          congr 1
          funext a
          have hw_eq : p0.trace fullBoolInterpretation x (wires a) =
              p0.trace fullBoolInterpretation x' (wires a) := by
            cases hw : wires a with
            | input k =>
              have hfl_i := hi.1
              have hfl_j := hj.1
              rw [usesInput_fn] at hfl_i hfl_j
              simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hfl_i hfl_j
              have hni : wires a ≠ .input i := by
                fin_cases a
                · exact hfl_i.1
                · exact hfl_i.2
              have hnj : wires a ≠ .input j := by
                fin_cases a
                · exact hfl_j.1
                · exact hfl_j.2
              have hki : k ≠ i := fun h => hni (by rw [hw, h])
              have hkj : k ≠ j := fun h => hnj (by rw [hw, h])
              simpa [hw] using hagree k hki hkj
            | gate g0 =>
              simpa [hw] using ih_eq g0
          exact hw_eq
      | cast m' =>
        rw [Program.eval_gate_castSucc, Program.eval_gate_castSucc]
        exact ih_eq m'

private theorem opt_strict_drop_of_first_redundant {n : ℕ}
    (init : Fin n → SimpWire n 0) (hinit : ∀ i, init i = .wire (.input i) false) :
    ∀ {g : ℕ} (p : Program (fullSignature 2 Bool) n (g + 1)),
      ((firstGate p).op = .con false ∨ (firstGate p).op = .con true ∨
        ∃ (f : (Fin 2 → Bool) → Bool) (wires : Fin 2 → Wire n 0),
          firstGate p = ⟨.fn f, wires⟩ ∧ wires 0 = wires 1) →
      (compileOpt init p).g' < g + 1 := by
  intro g
  induction g with
  | zero =>
    intro p hred
    cases p with
    | gate p0 line =>
      cases p0
      simp only [firstGate] at hred
      rcases hred with hc0 | hc1 | ⟨f, wires, hle_eq, hweq⟩
      · rcases line with ⟨op, wires⟩
        cases op <;> simp_all [compileOpt, compileOptGate]
      · rcases line with ⟨op, wires⟩
        cases op <;> simp_all [compileOpt, compileOptGate]
      · rw [hle_eq]
        change (compileOptGate init (compileOpt init .empty) ⟨.fn f, wires⟩).g' < 1
        rw [compileOptGate_fn_g']
        cases hw0 : wires 0 with
        | input i0 =>
          cases hw1 : wires 1 with
          | input i1 =>
            rw [hw0, hw1] at hweq
            injection hweq with hi
            subst hi
            simp only [compileOpt, SubstState.lookup_input, hinit, SimpWire.ofZero_wire_input,
              applyFnOpt]
            split_ifs with h
            · simp
            · exfalso
              apply h
              simp [BEq.beq]
              rfl
          | gate j1 => exact j1.elim0
        | gate j0 => exact j0.elim0
  | succ g ih =>
    intro p hred
    cases p with
    | gate p0 line =>
      have ih' := ih p0 hred
      induction line using lineCases with
      | con b wires =>
        change (compileOpt init p0).g' < g + 2
        omega
      | fn f wires =>
        let res := applyFnOpt (compileOpt init p0).prog f
          ((compileOpt init p0).lookup init (wires 0))
          ((compileOpt init p0).lookup init (wires 1))
        change (compileOpt init p0).g' + res.added < g + 2
        have hle := res.added_le
        omega

/-! ### Theorem 2: `size(INC_n) ≥ 2n - 2` and `size(BA_{n+1}^{0,0,1,...,n-1}) ≥ 2n - 2` -/

private theorem simpWire_not_xor_both {n g : ℕ} (p : Program (fullSignature 2 Bool) n g)
    (i j : Fin n) (hij : i ≠ j)
    (assign : Bool → Bool → BitString n)
    (ha_i : ∀ a b, assign a b i = a)
    (ha_j : ∀ a b, assign a b j = b)
    (ha_other : ∀ k, k ≠ i → k ≠ j → assign false false k = assign false true k ∧
      assign false false k = assign true false k ∧ assign false false k = assign true true k)
    (sw : SimpWire n g) (hout : ∀ a b, sw.eval p (assign a b) = xor a b) :
    ∃ g0 fl, sw = .wire (.gate g0) fl := by
  cases sw with
  | const c =>
    exfalso
    have h00 := hout false false
    have h01 := hout false true
    simp [SimpWire.eval_const] at h00 h01
    cases c <;> simp_all
  | wire w fl =>
    cases w with
    | input k =>
      exfalso
      by_cases hki : k = i
      · subst hki
        have h00 := hout false false
        have h01 := hout false true
        simp [SimpWire.eval_wire, ha_i] at h00 h01
        cases fl <;> simp_all
      · by_cases hkj : k = j
        · subst hkj
          have h00 := hout false false
          have h10 := hout true false
          simp [SimpWire.eval_wire, ha_j] at h00 h10
          cases fl <;> simp_all
        · have ho := ha_other k hki hkj
          have h00 := hout false false
          have h01 := hout false true
          simp [SimpWire.eval_wire, ho.1] at h00 h01
          cases fl <;> cases assign false true k <;> simp_all
    | gate g0 => exact ⟨g0, fl, rfl⟩

private theorem simpWire_not_and_both {n g : ℕ} (p : Program (fullSignature 2 Bool) n g)
    (i j : Fin n) (hij : i ≠ j)
    (assign : Bool → Bool → BitString n)
    (ha_i : ∀ a b, assign a b i = a)
    (ha_j : ∀ a b, assign a b j = b)
    (ha_other : ∀ k, k ≠ i → k ≠ j → assign false false k = assign false true k ∧
      assign false false k = assign true false k ∧ assign false false k = assign true true k)
    (sw : SimpWire n g) (hout : ∀ a b, sw.eval p (assign a b) = (a && b)) :
    ∃ g0 fl, sw = .wire (.gate g0) fl := by
  cases sw with
  | const c =>
    exfalso
    have h00 := hout false false
    have h11 := hout true true
    simp [SimpWire.eval_const] at h00 h11
    cases c <;> simp_all
  | wire w fl =>
    cases w with
    | input k =>
      exfalso
      by_cases hki : k = i
      · subst hki
        have h10 := hout true false
        have h11 := hout true true
        simp [SimpWire.eval_wire, ha_i] at h10 h11
        cases fl <;> simp_all
      · by_cases hkj : k = j
        · subst hkj
          have h01 := hout false true
          have h11 := hout true true
          simp [SimpWire.eval_wire, ha_j] at h01 h11
          cases fl <;> simp_all
        · have ho := ha_other k hki hkj
          have h00 := hout false false
          have h11 := hout true true
          simp [SimpWire.eval_wire, ho.2.2] at h00 h11
          cases fl <;> cases assign true true k <;> simp_all
    | gate g0 => exact ⟨g0, fl, rfl⟩

private theorem simpOutCircuit_incBits_size_ge :
    ∀ (n : ℕ) (S : ℕ) (c : SimpOutCircuit n (n + 1)),
      c.size ≤ S → (∀ x, c.eval x = incBits n x) → 2 * n - 2 ≤ c.size := by
  intro n
  induction n with
  | zero => intro _ c _ _; omega
  | succ n ih_n =>
    cases n with
    | zero => intro _ c _ _; omega
    | succ m =>
      intro S
      induction S using Nat.strong_induction_on with
      | ind S ih_S =>
        intro c hcS hcEval
        rcases c with ⟨_ | g, prog, outs⟩
        · exfalso
          let assign : Bool → Bool → BitString (m + 2) := fun a b k =>
            if k = 0 then a else if k = 1 then b else false
          have hai : ∀ a b, assign a b 0 = a := fun a b => rfl
          have haj : ∀ a b, assign a b 1 = b := fun a b => by simp [assign]
          have hao : ∀ k : Fin (m + 2), k ≠ 0 → k ≠ 1 →
              assign false false k = assign false true k ∧
              assign false false k = assign true false k ∧
              assign false false k = assign true true k := fun k h0 h1 => by
            simp [assign, h0, h1]
          let idx1 : Fin (m + 3) := ⟨1, by omega⟩
          have hout1 : ∀ a b, (outs idx1).eval prog (assign a b) = xor a b := by
            intro a b
            have he := congrFun (hcEval (assign a b)) idx1
            dsimp [SimpOutCircuit.eval] at he
            rw [he]
            have hp := (incBits_eq_xor_prefix (m + 2) (assign a b)).1 ⟨1, by omega⟩
            have hdec : decide (∀ k : Fin (m + 2), k.val < 1 → assign a b k = true) = a := by
              apply Bool.eq_iff_iff.mpr
              simp only [decide_eq_true_iff]
              constructor
              · intro h; exact h 0 Nat.zero_lt_one
              · intro ha k hk
                have hk0 : k = 0 := Fin.ext (Nat.lt_one_iff.mp hk)
                subst hk0
                exact ha
            have hidx_eq : idx1 = (⟨1, by omega⟩ : Fin (m + 2)).castSucc := rfl
            rw [hidx_eq]
            change incBits (m + 2) (assign a b) (⟨1, by omega⟩ : Fin (m + 2)).castSucc = _
            rw [hp, hdec]
            change xor (assign a b 1) a = xor a b
            rw [haj a b, Bool.xor_comm]
          have h01 : (0 : Fin (m + 2)) ≠ 1 := fun h => by
            have := congrArg Fin.val h
            simp [Nat.mod_eq_of_lt (by omega : 1 < m + 2)] at this
          have hex := simpWire_not_xor_both prog 0 1 h01 assign hai haj hao
            (outs idx1) hout1
          rcases hex with ⟨g0, _, _⟩
          exact g0.elim0
        · dsimp only at hcS ⊢
          let idInit : Fin (m + 2) → SimpWire (m + 2) 0 := fun i => .wire (.input i) false
          have hm_cases : ∀ line : Line (fullSignature 2 Bool) (m + 2) 0,
              (line.op = .con false ∨ line.op = .con true) ∨
              (∃ (f : (Fin 2 → Bool) → Bool) (wires : Fin 2 → Wire (m + 2) 0),
                line = ⟨.fn f, wires⟩ ∧ wires 0 = wires 1) ∨
              (∃ (f : (Fin 2 → Bool) → Bool) (i j : Fin (m + 2)),
                i ≠ j ∧ line = ⟨.fn f, ![Wire.input i, Wire.input j]⟩) := by
            intro line
            induction line using lineCases with
            | con b _ =>
              cases b
              · exact Or.inl (Or.inl rfl)
              · exact Or.inl (Or.inr rfl)
            | fn f wires =>
              cases hw0 : wires 0 with
              | gate j0 => exact j0.elim0
              | input i =>
                cases hw1 : wires 1 with
                | gate j1 => exact j1.elim0
                | input j =>
                  by_cases hij : i = j
                  · subst hij
                    right; left
                    exact ⟨f, wires, rfl, by rw [hw0, hw1]⟩
                  · right; right
                    refine ⟨f, i, j, hij, ?_⟩
                    congr 1
                    funext k
                    fin_cases k <;> simp [hw0, hw1]
          rcases hm_cases (firstGate prog) with hcon | hdup | ⟨f, i0, j0, hij, hfline⟩
          · let st := compileOpt idInit prog
            have hdrop : st.g' < g + 1 := by
              refine opt_strict_drop_of_first_redundant idInit (fun _ => rfl) prog ?_
              rcases hcon with h0 | h1
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
            let c' : SimpOutCircuit (m + 2) (m + 3) :=
              ⟨st.g', st.prog, fun j => evalSimpWireOpt idInit st (outs j)⟩
            have hc'Eval : ∀ x, c'.eval x = incBits (m + 2) x := fun x => by
              funext k
              change (evalSimpWireOpt idInit st (outs k)).eval st.prog x = _
              dsimp only [st]
              rw [evalSimpWireOpt_eval idInit prog x x (fun a => by
                simp [idInit, SimpWire.eval_wire])]
              exact congrFun (hcEval x) k
            have hih := ih_S st.g' (by omega) c' le_rfl hc'Eval
            dsimp only [c'] at hih
            omega
          · let st := compileOpt idInit prog
            have hdrop : st.g' < g + 1 :=
              opt_strict_drop_of_first_redundant idInit (fun _ => rfl) prog (Or.inr (Or.inr hdup))
            let c' : SimpOutCircuit (m + 2) (m + 3) :=
              ⟨st.g', st.prog, fun j => evalSimpWireOpt idInit st (outs j)⟩
            have hc'Eval : ∀ x, c'.eval x = incBits (m + 2) x := fun x => by
              funext k
              change (evalSimpWireOpt idInit st (outs k)).eval st.prog x = _
              dsimp only [st]
              rw [evalSimpWireOpt_eval idInit prog x x (fun a => by
                simp [idInit, SimpWire.eval_wire])]
              exact congrFun (hcEval x) k
            have hih := ih_S st.g' (by omega) c' le_rfl hc'Eval
            dsimp only [c'] at hih
            omega
          · by_cases hci : 2 ≤ countUses i0 prog
            · let subInit : Fin (m + 2) → SimpWire (m + 1) 0 :=
                i0.insertNth (.const true) (fun r => .wire (.input r) false)
              have hsub_i : subInit i0 = .const true := by simp [subInit]
              let st := compileOpt subInit prog
              have hdrop := countUses_subst_le i0 true subInit hsub_i prog
              let c' : SimpOutCircuit (m + 1) (m + 2) :=
                ⟨st.g', st.prog, fun j =>
                  evalSimpWireOpt subInit st (outs (i0.castSucc.succAbove j))⟩
              have hc'Eval : ∀ y : BitString (m + 1), c'.eval y = incBits (m + 1) y := fun y => by
                funext j
                change (evalSimpWireOpt subInit st (outs (i0.castSucc.succAbove j))).eval
                  st.prog y = _
                dsimp only [st]
                rw [evalSimpWireOpt_eval subInit prog y (Fin.insertNth i0 true y) (fun k => by
                  cases k using Fin.succAboveCases i0 with
                  | x => simp [subInit, SimpWire.eval_const]
                  | p r => simp [subInit, SimpWire.eval_wire])]
                have he := congrFun (hcEval (Fin.insertNth i0 true y)) (i0.castSucc.succAbove j)
                dsimp only [SimpOutCircuit.eval] at he
                rw [he, incBits_insertNth_true]
              have hih := ih_n st.g' c' le_rfl hc'Eval
              dsimp only [c', st] at hih hdrop ⊢
              omega
            · by_cases hcj : 2 ≤ countUses j0 prog
              · let subInit : Fin (m + 2) → SimpWire (m + 1) 0 :=
                  j0.insertNth (.const true) (fun r => .wire (.input r) false)
                have hsub_j : subInit j0 = .const true := by simp [subInit]
                let st := compileOpt subInit prog
                have hdrop := countUses_subst_le j0 true subInit hsub_j prog
                let c' : SimpOutCircuit (m + 1) (m + 2) :=
                  ⟨st.g', st.prog, fun j =>
                    evalSimpWireOpt subInit st (outs (j0.castSucc.succAbove j))⟩
                have hc'Eval : ∀ y : BitString (m + 1), c'.eval y = incBits (m + 1) y :=
                  fun y => by
                    funext j
                    change (evalSimpWireOpt subInit st (outs (j0.castSucc.succAbove j))).eval
                      st.prog y = _
                    dsimp only [st]
                    rw [evalSimpWireOpt_eval subInit prog y (Fin.insertNth j0 true y) (fun k => by
                      cases k using Fin.succAboveCases j0 with
                      | x => simp [subInit, SimpWire.eval_const]
                      | p r => simp [subInit, SimpWire.eval_wire])]
                    have he := congrFun (hcEval (Fin.insertNth j0 true y))
                      (j0.castSucc.succAbove j)
                    dsimp only [SimpOutCircuit.eval] at he
                    rw [he, incBits_insertNth_true]
                have hih := ih_n st.g' c' le_rfl hc'Eval
                dsimp only [c', st] at hih hdrop ⊢
                omega
              · exfalso
                have hui : usesInput i0 (firstGate prog) = true := by
                  rw [hfline]
                  change ((![Wire.input i0, Wire.input j0] 0 == Wire.input i0) ||
                    (![Wire.input i0, Wire.input j0] 1 == Wire.input i0)) = true
                  simp
                have huj : usesInput j0 (firstGate prog) = true := by
                  rw [hfline]
                  change ((![Wire.input i0, Wire.input j0] 0 == Wire.input j0) ||
                    (![Wire.input i0, Wire.input j0] 1 == Wire.input j0)) = true
                  simp
                have hnli := noLaterInputUse_of_countUses_le_one i0 prog hui (by omega)
                have hnlj := noLaterInputUse_of_countUses_le_one j0 prog huj (by omega)
                let i' : Fin (m + 2) := if i0.val < j0.val then i0 else j0
                let j' : Fin (m + 2) := if i0.val < j0.val then j0 else i0
                have hi'_lt : i'.val < j'.val := by
                  dsimp [i', j']
                  split_ifs with hlt
                  · exact hlt
                  · have := Fin.val_ne_of_ne hij; omega
                have hij' : i' ≠ j' := Fin.ne_of_lt (Fin.lt_def.mpr hi'_lt)
                have hnl_i' : noLaterInputUse i' prog := by
                  dsimp [i']; split_ifs <;> assumption
                have hnl_j' : noLaterInputUse j' prog := by
                  dsimp [j']; split_ifs <;> assumption
                let assign : Bool → Bool → BitString (m + 2) := fun a b k =>
                  if k = i' then a else if k = j' then b else decide (k.val < j'.val)
                have hai : ∀ a b, assign a b i' = a := fun a b => by simp [assign]
                have haj : ∀ a b, assign a b j' = b := fun a b => by
                  simp [assign, hij'.symm]
                have hao : ∀ k, k ≠ i' → k ≠ j' →
                    assign false false k = assign false true k ∧
                    assign false false k = assign true false k ∧
                    assign false false k = assign true true k := fun k hki hkj => by
                  simp [assign, hki, hkj]
                have hprefix_all : ∀ a b (k : Fin (m + 2)), k.val < j'.val →
                    k ≠ i' → assign a b k = true := by
                  intro a b k hk hki
                  have hkj : k ≠ j' := fun h => by subst h; omega
                  simp only [assign, hki, hkj, ↓reduceIte, decide_eq_true_iff]
                  exact hk
                let idx1 : Fin (m + 3) := j'.castSucc
                let idx2 : Fin (m + 3) := ⟨j'.val + 1, by omega⟩
                have hout1 : ∀ a b, (outs idx1).eval prog (assign a b) = xor a b := by
                  intro a b
                  have he := congrFun (hcEval (assign a b)) idx1
                  dsimp [SimpOutCircuit.eval] at he
                  rw [he]
                  have hp := (incBits_eq_xor_prefix (m + 2) (assign a b)).1 j'
                  have hdec : decide (∀ k : Fin (m + 2), k.val < j'.val → assign a b k = true) =
                      a := by
                    apply Bool.eq_iff_iff.mpr
                    simp only [decide_eq_true_iff]
                    constructor
                    · intro h; exact (hai a b) ▸ h i' hi'_lt
                    · intro ha k hk
                      by_cases hki : k = i'
                      · subst hki; rw [hai]; exact ha
                      · exact hprefix_all a b k hk hki
                  change incBits (m + 2) (assign a b) j'.castSucc = _ at *
                  rw [hp, hdec, haj a b, Bool.xor_comm]
                have hout2 : ∀ a b, (outs idx2).eval prog (assign a b) = (a && b) := by
                  intro a b
                  have he := congrFun (hcEval (assign a b)) idx2
                  dsimp [SimpOutCircuit.eval] at he
                  rw [he]
                  by_cases htop : j'.val + 1 = m + 2
                  · have hidx : idx2 = Fin.last (m + 2) := Fin.ext htop
                    rw [hidx, (incBits_eq_xor_prefix (m + 2) (assign a b)).2]
                    apply Bool.eq_iff_iff.mpr
                    simp only [decide_eq_true_iff, Bool.and_eq_true]
                    constructor
                    · intro h; exact ⟨(hai a b) ▸ h i', (haj a b) ▸ h j'⟩
                    · rintro ⟨ha, hb⟩ k
                      by_cases hki : k = i'
                      · subst hki; rw [hai]; exact ha
                      · by_cases hkj : k = j'
                        · subst hkj; rw [haj]; exact hb
                        · have hklt : k.val < j'.val := by
                            have := Fin.val_ne_of_ne hkj; omega
                          exact hprefix_all a b k hklt hki
                  · let j2 : Fin (m + 2) := ⟨j'.val + 1, by omega⟩
                    have hidx : idx2 = j2.castSucc := rfl
                    rw [hidx, (incBits_eq_xor_prefix (m + 2) (assign a b)).1 j2]
                    have hj2_val : assign a b j2 = false := by
                      have h1 : j2 ≠ i' := fun h => by
                        have hv := congrArg Fin.val h
                        dsimp [j2] at hv
                        omega
                      have h2 : j2 ≠ j' := fun h => by
                        have hv := congrArg Fin.val h
                        dsimp [j2] at hv
                        omega
                      simp only [assign, h1, h2, ↓reduceIte, decide_eq_false_iff_not]
                      dsimp [j2]
                      omega
                    have hdec :
                        decide (∀ k : Fin (m + 2), k.val < j2.val → assign a b k = true) =
                          (a && b) := by
                      apply Bool.eq_iff_iff.mpr
                      simp only [decide_eq_true_iff, Bool.and_eq_true]
                      constructor
                      · intro h
                        exact ⟨(hai a b) ▸ h i' (by simp [j2]; omega),
                          (haj a b) ▸ h j' (by simp [j2])⟩
                      · rintro ⟨ha, hb⟩ k hk
                        by_cases hki : k = i'
                        · subst hki; rw [hai]; exact ha
                        · by_cases hkj : k = j'
                          · subst hkj; rw [haj]; exact hb
                          · have hklt : k.val < j'.val := by
                              have := Fin.val_ne_of_ne hkj
                              simp only [j2] at hk
                              omega
                            exact hprefix_all a b k hklt hki
                    rw [hj2_val, hdec, Bool.false_xor]
                obtain ⟨g1, fl1, hsw1⟩ := simpWire_not_xor_both prog i' j' hij' assign hai haj
                  hao (outs idx1) hout1
                obtain ⟨g2, fl2, hsw2⟩ := simpWire_not_and_both prog i' j' hij' assign hai haj
                  hao (outs idx2) hout2
                have hcongr_pair : ∀ a1 b1 a2 b2 : Bool,
                    prog.eval fullBoolInterpretation (assign a1 b1) ⟨0, Nat.zero_lt_succ g⟩ =
                      prog.eval fullBoolInterpretation (assign a2 b2) ⟨0, Nat.zero_lt_succ g⟩ →
                    xor a1 b1 = xor a2 b2 ∧ (a1 && b1) = (a2 && b2) := by
                  intro a1 b1 a2 b2 h0eq
                  have hev_eq := program_eval_eq_of_noLaterInputUse i' j'
                    (assign a1 b1) (assign a2 b2)
                    (fun k hki hkj => by simp [assign, hki, hkj]) prog hnl_i' hnl_j' h0eq
                  have h1 := hout1 a1 b1
                  have h1' := hout1 a2 b2
                  have h2 := hout2 a1 b1
                  have h2' := hout2 a2 b2
                  rw [hsw1] at h1 h1'
                  rw [hsw2] at h2 h2'
                  simp only [SimpWire.eval_wire] at h1 h1' h2 h2'
                  change xor (prog.eval fullBoolInterpretation (assign a1 b1) g1) fl1 = _ at h1
                  change xor (prog.eval fullBoolInterpretation (assign a2 b2) g1) fl1 = _ at h1'
                  change xor (prog.eval fullBoolInterpretation (assign a1 b1) g2) fl2 = _ at h2
                  change xor (prog.eval fullBoolInterpretation (assign a2 b2) g2) fl2 = _ at h2'
                  rw [hev_eq g1] at h1
                  rw [hev_eq g2] at h2
                  exact ⟨h1.symm.trans h1', h2.symm.trans h2'⟩
                let v00 := prog.eval fullBoolInterpretation (assign false false) ⟨0,
                  Nat.zero_lt_succ g⟩
                let v01 := prog.eval fullBoolInterpretation (assign false true) ⟨0,
                  Nat.zero_lt_succ g⟩
                let v11 := prog.eval fullBoolInterpretation (assign true true) ⟨0,
                  Nat.zero_lt_succ g⟩
                cases hv00 : v00 <;> cases hv01 : v01 <;> cases hv11 : v11
                · have hc := hcongr_pair false false false true (hv00.trans hv01.symm); simp at hc
                · have hc := hcongr_pair false false false true (hv00.trans hv01.symm); simp at hc
                · have hc := hcongr_pair false false true true (hv00.trans hv11.symm); simp at hc
                · have hc := hcongr_pair false true true true (hv01.trans hv11.symm); simp at hc
                · have hc := hcongr_pair false true true true (hv01.trans hv11.symm); simp at hc
                · have hc := hcongr_pair false false true true (hv00.trans hv11.symm); simp at hc
                · have hc := hcongr_pair false false false true (hv00.trans hv01.symm); simp at hc
                · have hc := hcongr_pair false false false true (hv00.trans hv01.symm); simp at hc

/-- Gate-elimination lower bound for increment (Section 4): `size(INC_n) ≥ 2n - 2`. -/
theorem incBits_size_ge (n : ℕ) : 2 * n - 2 ≤ fullCircuitSize (incBits n) := by
  obtain ⟨c, hc, hsz⟩ :=
    exists_computes_size_eq_complexity (I := fullBoolInterpretation) (f := incBits n)
  rw [fullCircuitSize_eq, ← hsz]
  exact simpOutCircuit_incBits_size_ge n c.size (SimpOutCircuit.ofCircuit c) le_rfl (fun x => by
    simp [hc x])

private theorem geom_sum_fin_lb : ∀ m : ℕ, ∑ i : Fin m, 2 ^ i.val + 1 = 2 ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
    have ih := geom_sum_fin_lb m
    rw [pow_succ, Nat.mul_two]
    omega

private theorem activePositions_addBitSig_lb (n : ℕ) :
    activePositions (addBitSig n) = Finset.range (n + 1) := by
  ext k
  rw [mem_activePositions_iff_sum_ge, Finset.mem_range]
  have hgeom := geom_sum_fin_lb n
  have hsum_all : ∑ i : Fin (n + 1), 2 ^ addBitSig n i = 2 ^ n := by
    rw [Fin.sum_univ_succ]
    simp only [addBitSig_zero, addBitSig_succ, pow_zero]
    omega
  constructor
  · intro hle
    by_contra hge
    have hge' : n + 1 ≤ k := Nat.le_of_not_lt hge
    have hsub : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => addBitSig n i ≤ k),
        2 ^ addBitSig n i ≤ ∑ i : Fin (n + 1), 2 ^ addBitSig n i :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hlt : 2 ^ n < 2 ^ k := Nat.pow_lt_pow_right (by omega) hge'
    omega
  · intro hlt
    by_cases hkn : k = n
    · rw [hkn]
      have hf : Finset.univ.filter (fun i : Fin (n + 1) => addBitSig n i ≤ n) = Finset.univ := by
        ext i
        rw [Finset.mem_filter, iff_true_intro (Finset.mem_univ i), true_and, iff_true]
        cases i using Fin.cases with
        | zero => simp [addBitSig_zero]
        | succ i =>
          simp only [addBitSig_succ]
          exact Nat.le_of_lt i.isLt
      rw [hf, hsum_all]
    · have hk_lt : k < n := by omega
      have hterm : addBitSig n (Fin.succ ⟨k, hk_lt⟩) = k := by
        simp only [addBitSig_succ]
      have hmem : Fin.succ ⟨k, hk_lt⟩ ∈
          Finset.univ.filter (fun i : Fin (n + 1) => addBitSig n i ≤ k) := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [hterm]⟩
      calc 2 ^ k = 2 ^ addBitSig n (Fin.succ ⟨k, hk_lt⟩) := by rw [hterm]
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => addBitSig n i ≤ k),
            2 ^ addBitSig n i :=
          Finset.single_le_sum (f := fun i => 2 ^ addBitSig n i) (fun _ _ => Nat.zero_le _) hmem

private theorem outCount_addBitSig_lb (n : ℕ) : outCount (addBitSig n) = n + 1 := by
  rw [outCount_eq, activePositions_addBitSig_lb n, Finset.card_range]

private theorem outSig_addBitSig_lb (n : ℕ) (j : Fin (outCount (addBitSig n))) :
    outSig (addBitSig n) j = j.val := by
  suffices h : ∀ k : ℕ, ∀ hk : k < outCount (addBitSig n),
      outSig (addBitSig n) ⟨k, hk⟩ = k from h j.val j.isLt
  have hlt : ∀ i : Fin (outCount (addBitSig n)), outSig (addBitSig n) i < n + 1 := by
    intro i
    have hm := outSig_mem_activePositions (addBitSig n) i
    rw [activePositions_addBitSig_lb n, Finset.mem_range] at hm
    exact hm
  intro k
  suffices hd : ∀ d : ℕ, ∀ k : ℕ, ∀ hk : k < outCount (addBitSig n),
      outCount (addBitSig n) - k = d → outSig (addBitSig n) ⟨k, hk⟩ = k from
    fun hk => hd (outCount (addBitSig n) - k) k hk rfl
  intro d
  induction d with
  | zero => intro k hk _; omega
  | succ d ih =>
    intro k hk hd
    have hge : k ≤ outSig (addBitSig n) ⟨k, hk⟩ := by
      clear ih hd
      induction k with
      | zero => exact Nat.zero_le _
      | succ k' ihk =>
        have hk' : k' < outCount (addBitSig n) := by omega
        have hlt_s := strictMono_outSig (addBitSig n)
          (show (⟨k', hk'⟩ : Fin _) < ⟨k' + 1, hk⟩ from by simp)
        have := ihk hk'
        omega
    have hm_val := outCount_addBitSig_lb n
    have hlt_k := hlt ⟨k, hk⟩
    by_cases hlast : k + 1 = outCount (addBitSig n)
    · omega
    · have hk1 : k + 1 < outCount (addBitSig n) := by omega
      have ih1 := ih (k + 1) hk1 (by omega)
      have hmono := strictMono_outSig (addBitSig n)
        (show (⟨k, hk⟩ : Fin _) < ⟨k + 1, hk1⟩ from by simp)
      rw [ih1] at hmono
      omega

/-- Theorem 2 (Section 4): adding a bit to an `n`-bit number requires at least `2n - 2` gates:
`size(BA_{n+1}^{0,0,1,...,n-1}) ≥ 2n - 2`. -/
theorem addBitSig_size_ge (n : ℕ) : 2 * n - 2 ≤ fullCircuitSize (bitAdd (addBitSig n)) := by
  obtain ⟨c, hc, hsz⟩ :=
    exists_computes_size_eq_complexity (I := fullBoolInterpretation) (f := bitAdd (addBitSig n))
  rw [fullCircuitSize_eq, ← hsz]
  have hm := outCount_addBitSig_lb n
  let init : Fin (n + 1) → SimpWire n 0 :=
    Fin.cons (.const true) (fun i => .wire (.input i) false)
  let st := compileOpt init c.program
  let c' : SimpOutCircuit n (n + 1) :=
    ⟨st.g', st.prog,
      fun j => evalSimpWireOpt init st (.wire (c.outputs (Fin.cast hm.symm j)) false)⟩
  have hc'Eval : ∀ x : BitString n, c'.eval x = incBits n x := fun x => by
    funext j
    change (evalSimpWireOpt init st (.wire (c.outputs (Fin.cast hm.symm j)) false)).eval
      st.prog x = _
    dsimp only [st]
    rw [evalSimpWireOpt_eval init c.program x (Fin.cons true x) (fun k => by
      cases k using Fin.cases with
      | zero => simp [init, SimpWire.eval_const]
      | succ r => simp [init, SimpWire.eval_wire])]
    have hc_eq := congrFun (hc (Fin.cons true x)) (Fin.cast hm.symm j)
    change (SimpWire.wire (c.outputs (Fin.cast hm.symm j)) false).eval c.program
      (Fin.cons true x) = _
    simp only [SimpWire.eval_wire, Bool.xor_false]
    change c.eval fullBoolInterpretation (Fin.cons true x) (Fin.cast hm.symm j) = _
    rw [hc_eq, bitAdd_apply, outSig_addBitSig_lb, Fin.val_cast]
    simp only [incBits_apply, weightedSum_eq, Fin.sum_univ_succ, addBitSig_zero, addBitSig_succ,
      Fin.cons_zero, Fin.cons_succ, Bool.toNat_true, pow_zero, one_mul]
  have hge := simpOutCircuit_incBits_size_ge n st.g' c' le_rfl hc'Eval
  dsimp only [c'] at hge
  exact hge.trans st.size_le

/-! ### Impossibility of Stronger `m`-Coefficients (Section 4) -/

/-- No bound `size(BA_n^s) ≤ 5n - αm + K` can hold universally for any `α > 3` (Section 4). -/
theorem alpha_impossibility (α : ℝ) (hα : 3 < α) (K : ℝ) :
    ∃ (n : ℕ) (s : Fin n → ℕ),
      (5 * n - α * outCount s + K : ℝ) < fullCircuitSize (bitAdd s) := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((K + 7 - α) / (α - 3))
  refine ⟨k + 1, addBitSig k, ?_⟩
  have hge : (2 * (k : ℝ) - 2) ≤ fullCircuitSize (bitAdd (addBitSig k)) := by
    by_cases hk2 : 2 ≤ k
    · have hcast : ((2 * k - 2 : ℕ) : ℝ) ≤ fullCircuitSize (bitAdd (addBitSig k)) :=
        Nat.cast_le.mpr (addBitSig_size_ge k)
      rw [Nat.cast_sub (by omega)] at hcast
      push_cast at hcast ⊢
      exact hcast
    · have hk1 : k ≤ 1 := by omega
      have hnn : (0 : ℝ) ≤ fullCircuitSize (bitAdd (addBitSig k)) := Nat.cast_nonneg _
      have hk_le : (k : ℝ) ≤ 1 := by exact_mod_cast hk1
      linarith
  have hm : (outCount (addBitSig k) : ℝ) = k + 1 := by
    exact_mod_cast outCount_addBitSig_lb k
  rw [hm]
  push_cast
  have hdiv : K + 7 - α < (k : ℝ) * (α - 3) := (div_lt_iff₀ (by linarith)).mp hk
  linarith

/-- No bound `size(BA_n^s) ≤ 4.5n - βm + K` can hold universally for any `β > 2.5` (Section 4). -/
theorem beta_impossibility (β : ℝ) (hβ : 2.5 < β) (K : ℝ) :
    ∃ (n : ℕ) (s : Fin n → ℕ),
      (4.5 * n - β * outCount s + K : ℝ) < fullCircuitSize (bitAdd s) := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((K + 6.5 - β) / (β - 2.5))
  refine ⟨k + 1, addBitSig k, ?_⟩
  have hge : (2 * (k : ℝ) - 2) ≤ fullCircuitSize (bitAdd (addBitSig k)) := by
    by_cases hk2 : 2 ≤ k
    · have hcast : ((2 * k - 2 : ℕ) : ℝ) ≤ fullCircuitSize (bitAdd (addBitSig k)) :=
        Nat.cast_le.mpr (addBitSig_size_ge k)
      rw [Nat.cast_sub (by omega)] at hcast
      push_cast at hcast ⊢
      exact hcast
    · have hk1 : k ≤ 1 := by omega
      have hnn : (0 : ℝ) ≤ fullCircuitSize (bitAdd (addBitSig k)) := Nat.cast_nonneg _
      have hk_le : (k : ℝ) ≤ 1 := by exact_mod_cast hk1
      linarith
  have hm : (outCount (addBitSig k) : ℝ) = k + 1 := by
    exact_mod_cast outCount_addBitSig_lb k
  rw [hm]
  push_cast
  have hdiv : K + 6.5 - β < (k : ℝ) * (β - 2.5) := (div_lt_iff₀ (by linarith)).mp hk
  linarith

end Papers.lipics_stacs_2026_46
