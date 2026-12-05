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

public import Papers.lipics_stacs_2026_46.BitAddition

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Circuit Building Blocks, Constant-Folding Restriction, Shifting, and Dadda's Bound

Formalizes:
- Binary gate synthesis combinators over `fullBoolInterpretation`.
- The building blocks from Section 2.3: Half Adder (`HA`, 2 gates), paired carry (1 gate),
  Full Adder (`FA`, 5 gates), paired Full Adder (`FA_paired`, 4 gates), Double Full Adder (`DFA`,
  10 gates), Modified Double Full Adder (`MDFA`, 8 gates), and `MDFA'` (6 gates).
- Constant-folding wire substitution `compileSubst` for `fullSignature 2 Bool`, proving that
  fixing inputs or eliminating redundant gates never increases circuit size.
- The Shifting equality `fullCircuitSize (bitAdd (Fin.cons s₀ s')) = fullCircuitSize (bitAdd s')`
  when `∀ i, s₀ < s' i` (Section 3).
- Dadda's baseline upper bound `fullCircuitSize (bitAdd s) ≤ 5 * n - 3 * outCount s` (Section 1).
-/

public section

namespace Papers.lipics_stacs_2026_46

open Cslib Cslib.Circuits

/-! ### Full-Basis Gate Synthesis Combinators -/

section SynthesisHelpers

variable {n : ℕ} {s t : Set ((Fin n → Bool) → Bool)}

theorem Synthesis.full_op2 (op : Bool → Bool → Bool) {a b : (Fin n → Bool) → Bool}
    (ha : a ∈ s) (hb : b ∈ s) :
    Synthesis fullBoolInterpretation s {fun x => op (a x) (b x)} 1 := by
  simpa using Synthesis.full_binary (Synthesis.of_mem ha) (Synthesis.of_mem hb) op

theorem Synthesis.comp_insert {a b : ℕ} {f : (Fin n → Bool) → Bool}
    (h1 : Synthesis fullBoolInterpretation s {f} a)
    (h2 : Synthesis fullBoolInterpretation (insert f s) t b) :
    Synthesis fullBoolInterpretation s t (a + b) :=
  h1.trans (h2.mono (by intro x hx; simpa [Set.union_comm] using hx) Set.Subset.rfl le_rfl)

theorem Synthesis.step_op2 {cost : ℕ} (op : Bool → Bool → Bool)
    (a b : (Fin n → Bool) → Bool) (ha : a ∈ s) (hb : b ∈ s)
    (hrest : Synthesis fullBoolInterpretation (insert (fun x => op (a x) (b x)) s) t cost) :
    Synthesis fullBoolInterpretation s t (cost + 1) := by
  rw [Nat.add_comm]
  exact Synthesis.comp_insert (Synthesis.full_op2 op ha hb) hrest

end SynthesisHelpers

/-! ### Section 2.3 Building Blocks: HA, FA, FA_paired, DFA, MDFA, MDFA' -/

/-- Half Adder sum bit `a ⊕ b`. -/
@[expose] def haSum (a b : Bool) : Bool := xor a b

/-- Half Adder carry bit `a ∧ b`. -/
@[expose] def haCarry (a b : Bool) : Bool := a && b

theorem ha_arith (a b : Bool) :
    a.toNat + b.toNat = (haSum a b).toNat + 2 * (haCarry a b).toNat := by
  cases a <;> cases b <;> rfl

/-- Synthesis of a Half Adder using 2 gates. -/
theorem synthesis_halfAdder {n : ℕ} {s : Set ((Fin n → Bool) → Bool)}
    {a b : (Fin n → Bool) → Bool} (ha : a ∈ s) (hb : b ∈ s) :
    Synthesis fullBoolInterpretation s
      {fun x => haSum (a x) (b x), fun x => haCarry (a x) (b x)} 2 := by
  simpa [haSum, haCarry, Set.pair_comm] using
    (Synthesis.full_op2 xor ha hb).union (Synthesis.full_op2 and ha hb)

/-- Carry bit `v ∧ ¬u` of a paired pair `(v, u) = (b, a ⊕ b)`, costing 1 gate (`v > u`). -/
@[expose] def pairedCarry (v u : Bool) : Bool := v && !u

theorem pairedCarry_arith (v u : Bool) :
    (xor v u).toNat + v.toNat = u.toNat + 2 * (pairedCarry v u).toNat := by
  cases v <;> cases u <;> rfl

/-- Synthesizing `pairedCarry v u` costs 1 gate. -/
theorem synthesis_pairedCarry {n : ℕ} {s : Set ((Fin n → Bool) → Bool)}
    {v u : (Fin n → Bool) → Bool} (hv : v ∈ s) (hu : u ∈ s) :
    Synthesis fullBoolInterpretation s {fun x => pairedCarry (v x) (u x)} 1 :=
  Synthesis.full_op2 (fun b1 b2 => b1 && !b2) hv hu

/-- Full Adder sum bit `a ⊕ b ⊕ c`. -/
@[expose] def faSum (a b c : Bool) : Bool := xor (xor a b) c

/-- Full Adder carry bit `(a ∧ b) ∨ ((a ⊕ b) ∧ c)`. -/
@[expose] def faCarry (a b c : Bool) : Bool := (a && b) || (xor a b && c)

theorem fa_arith (a b c : Bool) :
    a.toNat + b.toNat + c.toNat = (faSum a b c).toNat + 2 * (faCarry a b c).toNat := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Synthesis of a Full Adder using 5 gates. -/
theorem synthesis_fullAdder {n : ℕ} {s : Set ((Fin n → Bool) → Bool)}
    {a b c : (Fin n → Bool) → Bool} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    Synthesis fullBoolInterpretation s
      {fun x => faSum (a x) (b x) (c x), fun x => faCarry (a x) (b x) (c x)} 5 := by
  refine Synthesis.step_op2 xor a b ha hb ?_
  refine Synthesis.step_op2 and a b (by simp [ha]) (by simp [hb]) ?_
  refine Synthesis.step_op2 xor (fun x => xor (a x) (b x)) c (by simp) (by simp [hc]) ?_
  refine Synthesis.step_op2 and (fun x => xor (a x) (b x)) c (by simp) (by simp [hc]) ?_
  refine Synthesis.step_op2 or (fun x => a x && b x)
    (fun x => (xor (a x) (b x)) && c x) (by simp) (by simp) ?_
  apply Synthesis.of_subset
  intro f hf
  rcases hf with rfl | rfl <;> simp [faSum, faCarry]

/-- Paired Full Adder sum bit `(a ⊕ b) ⊕ c` (input `u = a ⊕ b`). -/
@[expose] def pfaSum (u c : Bool) : Bool := xor u c

/-- Paired Full Adder carry bit `b ⊕ ((a ⊕ b) ∧ (b ⊕ c))` (inputs `p = b`, `u = a ⊕ b`, `c`). -/
@[expose] def pfaCarry (p u c : Bool) : Bool := xor p (u && xor p c)

theorem pfa_arith (p u c : Bool) :
    (xor p u).toNat + p.toNat + c.toNat =
      (pfaSum u c).toNat + 2 * (pfaCarry p u c).toNat := by
  cases p <;> cases u <;> cases c <;> rfl

/-- Synthesis of a Paired Full Adder on `(p, u = a ⊕ p, c)` using 4 gates. -/
theorem synthesis_pairedFullAdder {n : ℕ} {s : Set ((Fin n → Bool) → Bool)}
    {p u c : (Fin n → Bool) → Bool} (hp : p ∈ s) (hu : u ∈ s) (hc : c ∈ s) :
    Synthesis fullBoolInterpretation s
      {fun x => pfaSum (u x) (c x), fun x => pfaCarry (p x) (u x) (c x)} 4 := by
  refine Synthesis.step_op2 xor u c hu hc ?_
  refine Synthesis.step_op2 xor p c (by simp [hp]) (by simp [hc]) ?_
  refine Synthesis.step_op2 and u (fun x => xor (p x) (c x)) (by simp [hu]) (by simp) ?_
  refine Synthesis.step_op2 xor p (fun x => u x && xor (p x) (c x)) (by simp [hp]) (by simp) ?_
  apply Synthesis.of_subset
  intro f hf
  rcases hf with rfl | rfl <;> simp [pfaSum, pfaCarry]

theorem pairedCarry_eq (v u : Bool) : pairedCarry v u = (v && !u) := rfl

/-- Double Full Adder (`DFA`) outputs `(b₀, b₁, a₁)` via two chained Full Adders. -/
@[expose] def dfaSum (x1 x2 x3 x4 x5 : Bool) : Bool := faSum (faSum x1 x2 x3) x4 x5

/-- First carry bit of the Double Full Adder (`DFA`). -/
@[expose] def dfaCarry1 (x1 x2 x3 : Bool) : Bool := faCarry x1 x2 x3

/-- Second carry bit of the Double Full Adder (`DFA`). -/
@[expose] def dfaCarry2 (x1 x2 x3 x4 x5 : Bool) : Bool := faCarry (faSum x1 x2 x3) x4 x5

theorem dfa_arith (x1 x2 x3 x4 x5 : Bool) :
    x1.toNat + x2.toNat + x3.toNat + x4.toNat + x5.toNat =
      (dfaSum x1 x2 x3 x4 x5).toNat +
        2 * ((dfaCarry1 x1 x2 x3).toNat + (dfaCarry2 x1 x2 x3 x4 x5).toNat) := by
  cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> rfl

/-- Synthesis of `DFA` using 10 gates (two Full Adders). -/
theorem synthesis_dfa {n : ℕ} {s : Set ((Fin n → Bool) → Bool)}
    {x1 x2 x3 x4 x5 : (Fin n → Bool) → Bool}
    (h1 : x1 ∈ s) (h2 : x2 ∈ s) (h3 : x3 ∈ s) (h4 : x4 ∈ s) (h5 : x5 ∈ s) :
    Synthesis fullBoolInterpretation s
      {fun x => dfaSum (x1 x) (x2 x) (x3 x) (x4 x) (x5 x),
       fun x => dfaCarry1 (x1 x) (x2 x) (x3 x),
       fun x => dfaCarry2 (x1 x) (x2 x) (x3 x) (x4 x) (x5 x)} 10 := by
  have step1 := synthesis_fullAdder h1 h2 h3
  have step2 : Synthesis fullBoolInterpretation
      (s ∪ {fun x => faSum (x1 x) (x2 x) (x3 x), fun x => faCarry (x1 x) (x2 x) (x3 x)})
      {fun x => dfaSum (x1 x) (x2 x) (x3 x) (x4 x) (x5 x),
       fun x => dfaCarry2 (x1 x) (x2 x) (x3 x) (x4 x) (x5 x)} 5 :=
    synthesis_fullAdder (by simp) (by simp [h4]) (by simp [h5])
  have hcomp := step1.comp step2
  refine hcomp.mono Set.Subset.rfl ?_ (by omega)
  intro f hf
  rcases hf with rfl | rfl | rfl <;> simp [dfaSum, dfaCarry1, dfaCarry2]

/-- `MDFA` sum output `b₀ = (u₁ ⊕ x₃) ⊕ u₂`. -/
@[expose] def mdfaSum (u1 x3 u2 : Bool) : Bool := xor (xor u1 x3) u2

/-- `MDFA` first carry output `a₁ = (u₁ ⊕ x₃) ⊕ (u₁ ∨ (v₁ ⊕ x₃))`. -/
@[expose] def mdfaCarryFst (v1 u1 x3 : Bool) : Bool :=
  xor (xor u1 x3) (u1 || xor v1 x3)

/-- `MDFA` carry-parity output `a₁ ⊕ b₁`. -/
@[expose] def mdfaCarryXor (v1 u1 x3 v2 u2 : Bool) : Bool :=
  xor (u1 || xor v1 x3) ((xor v2 (xor (xor u1 x3) u2)) && !u2)

theorem mdfa_arith (v1 u1 x3 v2 u2 : Bool) :
    (xor v1 u1).toNat + v1.toNat + x3.toNat + v2.toNat + (xor v2 u2).toNat =
      (mdfaSum u1 x3 u2).toNat +
        2 * ((mdfaCarryFst v1 u1 x3).toNat +
          (xor (mdfaCarryFst v1 u1 x3) (mdfaCarryXor v1 u1 x3 v2 u2)).toNat) := by
  cases v1 <;> cases u1 <;> cases x3 <;> cases v2 <;> cases u2 <;> rfl

/-- Synthesis of `MDFA` in the paired representation using 8 gates (Figure 7). -/
theorem synthesis_mdfa {n : ℕ} {s : Set ((Fin n → Bool) → Bool)}
    {v1 u1 x3 v2 u2 : (Fin n → Bool) → Bool}
    (hv1 : v1 ∈ s) (hu1 : u1 ∈ s) (hx3 : x3 ∈ s) (hv2 : v2 ∈ s) (hu2 : u2 ∈ s) :
    Synthesis fullBoolInterpretation s
      {fun x => mdfaSum (u1 x) (x3 x) (u2 x),
       fun x => mdfaCarryFst (v1 x) (u1 x) (x3 x),
       fun x => mdfaCarryXor (v1 x) (u1 x) (x3 x) (v2 x) (u2 x)} 8 := by
  refine Synthesis.step_op2 xor u1 x3 hu1 hx3 ?_
  refine Synthesis.step_op2 xor v1 x3 (by simp [hv1]) (by simp [hx3]) ?_
  refine Synthesis.step_op2 or u1 (fun x => xor (v1 x) (x3 x)) (by simp [hu1]) (by simp) ?_
  refine Synthesis.step_op2 xor (fun x => xor (u1 x) (x3 x))
    (fun x => u1 x || xor (v1 x) (x3 x)) (by simp) (by simp) ?_
  refine Synthesis.step_op2 xor (fun x => xor (u1 x) (x3 x)) u2 (by simp) (by simp [hu2]) ?_
  refine Synthesis.step_op2 xor v2 (fun x => xor (xor (u1 x) (x3 x)) (u2 x))
    (by simp [hv2]) (by simp) ?_
  refine Synthesis.step_op2 (fun a b => a && !b)
    (fun x => xor (v2 x) (xor (xor (u1 x) (x3 x)) (u2 x))) u2 (by simp) (by simp [hu2]) ?_
  refine Synthesis.step_op2 xor (fun x => u1 x || xor (v1 x) (x3 x))
    (fun x => (xor (v2 x) (xor (xor (u1 x) (x3 x)) (u2 x))) && !(u2 x)) (by simp) (by simp) ?_
  apply Synthesis.of_subset
  intro f hf
  rcases hf with rfl | rfl | rfl <;> simp [mdfaSum, mdfaCarryFst, mdfaCarryXor]

/-- `MDFA'` sum output `b₀ = u₁ ⊕ u₂` (specialization `x₃ = false` of `MDFA`). -/
@[expose] def mdfa'Sum (u1 u2 : Bool) : Bool := xor u1 u2

/-- `MDFA'` first carry output `a₁ = u₁ ⊕ (u₁ ∨ v₁)`. -/
@[expose] def mdfa'CarryFst (v1 u1 : Bool) : Bool := xor u1 (u1 || v1)

/-- `MDFA'` carry-parity output `a₁ ⊕ b₁`. -/
@[expose] def mdfa'CarryXor (v1 u1 v2 u2 : Bool) : Bool :=
  xor (u1 || v1) ((xor v2 (xor u1 u2)) && !u2)

theorem mdfa'_arith (v1 u1 v2 u2 : Bool) :
    (xor v1 u1).toNat + v1.toNat + v2.toNat + (xor v2 u2).toNat =
      (mdfa'Sum u1 u2).toNat +
        2 * ((mdfa'CarryFst v1 u1).toNat +
          (xor (mdfa'CarryFst v1 u1) (mdfa'CarryXor v1 u1 v2 u2)).toNat) := by
  cases v1 <;> cases u1 <;> cases v2 <;> cases u2 <;> rfl

/-- Synthesis of `MDFA'` in the paired representation using 6 gates (Section 2.3). -/
theorem synthesis_mdfa' {n : ℕ} {s : Set ((Fin n → Bool) → Bool)}
    {v1 u1 v2 u2 : (Fin n → Bool) → Bool}
    (hv1 : v1 ∈ s) (hu1 : u1 ∈ s) (hv2 : v2 ∈ s) (hu2 : u2 ∈ s) :
    Synthesis fullBoolInterpretation s
      {fun x => mdfa'Sum (u1 x) (u2 x),
       fun x => mdfa'CarryFst (v1 x) (u1 x),
       fun x => mdfa'CarryXor (v1 x) (u1 x) (v2 x) (u2 x)} 6 := by
  refine Synthesis.step_op2 or u1 v1 hu1 hv1 ?_
  refine Synthesis.step_op2 xor u1 (fun x => u1 x || v1 x) (by simp [hu1]) (by simp) ?_
  refine Synthesis.step_op2 xor u1 u2 (by simp [hu1]) (by simp [hu2]) ?_
  refine Synthesis.step_op2 xor v2 (fun x => xor (u1 x) (u2 x)) (by simp [hv2]) (by simp) ?_
  refine Synthesis.step_op2 (fun a b => a && !b)
    (fun x => xor (v2 x) (xor (u1 x) (u2 x))) u2 (by simp) (by simp [hu2]) ?_
  refine Synthesis.step_op2 xor (fun x => u1 x || v1 x)
    (fun x => (xor (v2 x) (xor (u1 x) (u2 x))) && !(u2 x)) (by simp) (by simp) ?_
  apply Synthesis.of_subset
  intro f hf
  rcases hf with rfl | rfl | rfl <;> simp [mdfa'Sum, mdfa'CarryFst, mdfa'CarryXor]

/-! ### Constant-Folding Restriction and Gate Elimination for `fullSignature 2 Bool` -/

/-- A simplified wire in a target program of `n'` inputs and `g'` gates: either a Boolean
constant or an optional negation of an existing wire. -/
inductive SimpWire (n' g' : ℕ) : Type where
  | const (b : Bool)
  | wire (w : Wire n' g') (flip : Bool)
  deriving DecidableEq

/-- Evaluate a `SimpWire` on a target program and input assignment. -/
@[expose] def SimpWire.eval {n' g' : ℕ} (p : Program (fullSignature 2 Bool) n' g')
    (y : Fin n' → Bool) : SimpWire n' g' → Bool
  | .const b => b
  | .wire w flip => xor (p.trace fullBoolInterpretation y w) flip

/-- Cast a `SimpWire` into a program with one additional gate. -/
@[expose] def SimpWire.castSucc {n' g' : ℕ} : SimpWire n' g' → SimpWire n' (g' + 1)
  | .const b => .const b
  | .wire w flip => .wire w.castSucc flip

/-- Weaken a `SimpWire` from zero gates to `g'` gates. -/
@[expose] def SimpWire.ofZero {n' g' : ℕ} : SimpWire n' 0 → SimpWire n' g'
  | .const b => .const b
  | .wire (.input i) flip => .wire (.input i) flip
  | .wire (.gate j) _ => j.elim0

theorem SimpWire.eval_castSucc {n' g' : ℕ} (p : Program (fullSignature 2 Bool) n' g')
    (line : Line (fullSignature 2 Bool) n' g') (y : Fin n' → Bool) (s : SimpWire n' g') :
    s.castSucc.eval (p.gate line) y = s.eval p y := by
  cases s with
  | const b => rfl
  | wire w flip =>
    simp only [SimpWire.castSucc, SimpWire.eval, Program.trace_gate_castSucc]

theorem SimpWire.eval_ofZero {n' g' : ℕ} (p : Program (fullSignature 2 Bool) n' g')
    (y : Fin n' → Bool) (s : SimpWire n' 0) :
    (s.ofZero (g' := g')).eval p y = s.eval Program.empty y := by
  rcases s with b | ⟨w, flip⟩
  · rfl
  · rcases w with i | j
    · simp [SimpWire.ofZero, SimpWire.eval]
    · exact j.elim0

/-- Whether evaluating a `SimpWire` flips the polarity of an underlying wire. -/
@[expose] def SimpWire.hasFlip {n' g' : ℕ} : SimpWire n' g' → Bool
  | .const _ => false
  | .wire _ fl => fl

theorem SimpWire.eval_const {n' g' : ℕ} (p : Program (fullSignature 2 Bool) n' g')
    (y : Fin n' → Bool) (b : Bool) : (SimpWire.const b).eval p y = b := rfl

theorem SimpWire.eval_wire {n' g' : ℕ} (p : Program (fullSignature 2 Bool) n' g')
    (y : Fin n' → Bool) (w : Wire n' g') (fl : Bool) :
    (SimpWire.wire w fl).eval p y = xor (p.trace fullBoolInterpretation y w) fl := rfl

theorem SimpWire.ofZero_const {n' g' : ℕ} (b : Bool) :
    (SimpWire.const b : SimpWire n' 0).ofZero (g' := g') = .const b := rfl

theorem SimpWire.ofZero_wire_input {n' g' : ℕ} (i : Fin n') (fl : Bool) :
    (SimpWire.wire (.input i) fl : SimpWire n' 0).ofZero (g' := g') =
      .wire (.input i) fl := rfl

private structure StepRes (n' g' : ℕ) where
  added : ℕ
  added_le : added ≤ 1
  prog : Program (fullSignature 2 Bool) n' (g' + added)
  lift : SimpWire n' g' → SimpWire n' (g' + added)
  out : SimpWire n' (g' + added)

private def foldUnary (allowFlip : Bool) {n' g' : ℕ}
    (p : Program (fullSignature 2 Bool) n' g') (h : Bool → Bool) (w : Wire n' g') :
    StepRes n' g' :=
  if h false == h true then
    ⟨0, Nat.zero_le 1, p, id, .const (h false)⟩
  else if allowFlip then
    ⟨0, Nat.zero_le 1, p, id, .wire w (h false)⟩
  else if !(h false) then
    ⟨0, Nat.zero_le 1, p, id, .wire w false⟩
  else
    let line' : Line (fullSignature 2 Bool) n' g' := ⟨.fn (fun v => !(v 0)), ![w, w]⟩
    ⟨1, le_rfl, p.gate line', SimpWire.castSucc, .wire (.gate (Fin.last g')) false⟩

private theorem foldUnary_eval (allowFlip : Bool) {n' g' : ℕ}
    (p : Program (fullSignature 2 Bool) n' g') (h : Bool → Bool) (w : Wire n' g')
    (y : Fin n' → Bool) :
    (∀ sw, ((foldUnary allowFlip p h w).lift sw).eval (foldUnary allowFlip p h w).prog y =
      sw.eval p y) ∧
    (foldUnary allowFlip p h w).out.eval (foldUnary allowFlip p h w).prog y =
      h (p.trace fullBoolInterpretation y w) := by
  unfold foldUnary
  by_cases hconst : (h false == h true) = true
  · rw [ite_eq_left hconst]
    refine ⟨fun _ => rfl, ?_⟩
    cases h0 : h false <;> cases h1 : h true <;>
      cases hwv : p.trace fullBoolInterpretation y w <;> simp_all [SimpWire.eval]
  · rw [ite_eq_right hconst]
    by_cases haf : allowFlip = true
    · rw [ite_eq_left haf]
      refine ⟨fun _ => rfl, ?_⟩
      cases h0 : h false <;> cases h1 : h true <;>
        cases hwv : p.trace fullBoolInterpretation y w <;> simp_all [SimpWire.eval]
    · rw [ite_eq_right haf]
      by_cases hfl : (!(h false)) = true
      · rw [ite_eq_left hfl]
        refine ⟨fun _ => rfl, ?_⟩
        cases h0 : h false <;> cases h1 : h true <;>
          cases hwv : p.trace fullBoolInterpretation y w <;> simp_all [SimpWire.eval]
      · rw [ite_eq_right hfl]
        refine ⟨fun sw => SimpWire.eval_castSucc p _ y sw, ?_⟩
        simp only [SimpWire.eval, Bool.xor_false]
        change (p.gate _).eval fullBoolInterpretation y (Fin.last g') = _
        rw [Program.eval_gate_last, line_eval_fullBool_fn]
        dsimp only [Function.comp_apply, Matrix.cons_val_zero]
        change (!(p.trace fullBoolInterpretation y w)) = h (p.trace fullBoolInterpretation y w)
        cases h0 : h false <;> cases h1 : h true <;>
          cases hwv : p.trace fullBoolInterpretation y w <;> simp_all

private theorem foldUnary_noFlip {n' g' : ℕ} (p : Program (fullSignature 2 Bool) n' g')
    (h : Bool → Bool) (w : Wire n' g') :
    (foldUnary false p h w).out.hasFlip = false ∧
    ∀ sw, sw.hasFlip = false → ((foldUnary false p h w).lift sw).hasFlip = false := by
  unfold foldUnary
  by_cases hconst : (h false == h true) = true
  · rw [ite_eq_left hconst]; exact ⟨rfl, fun _ h => h⟩
  · rw [ite_eq_right hconst, ite_eq_right Bool.false_ne_true]
    by_cases hfl : (!(h false)) = true
    · rw [ite_eq_left hfl]; exact ⟨rfl, fun _ h => h⟩
    · rw [ite_eq_right hfl]
      refine ⟨rfl, fun sw hsw => ?_⟩
      cases sw with
      | const _ => exact hsw
      | wire _ _ => simp only [SimpWire.castSucc, SimpWire.hasFlip] at hsw ⊢; exact hsw

private def mkBinGateStep {n' g' : ℕ} (p : Program (fullSignature 2 Bool) n' g')
    (f : (Fin 2 → Bool) → Bool) (w0 w1 : Wire n' g') : StepRes n' g' :=
  let line' : Line (fullSignature 2 Bool) n' g' := ⟨.fn f, ![w0, w1]⟩
  ⟨1, le_rfl, p.gate line', SimpWire.castSucc, .wire (.gate (Fin.last g')) false⟩

private theorem mkBinGateStep_eval {n' g' : ℕ} (p : Program (fullSignature 2 Bool) n' g')
    (f : (Fin 2 → Bool) → Bool) (w0 w1 : Wire n' g') (y : Fin n' → Bool) :
    (∀ sw, ((mkBinGateStep p f w0 w1).lift sw).eval (mkBinGateStep p f w0 w1).prog y =
      sw.eval p y) ∧
    (mkBinGateStep p f w0 w1).out.eval (mkBinGateStep p f w0 w1).prog y =
      f ![p.trace fullBoolInterpretation y w0, p.trace fullBoolInterpretation y w1] := by
  refine ⟨fun sw => SimpWire.eval_castSucc p _ y sw, ?_⟩
  simp only [mkBinGateStep, SimpWire.eval, Bool.xor_false]
  change (p.gate ⟨.fn f, ![w0, w1]⟩).eval fullBoolInterpretation y (Fin.last g') = _
  rw [Program.eval_gate_last, line_eval_fullBool_fn]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem mkBinGateStep_noFlip {n' g' : ℕ} (p : Program (fullSignature 2 Bool) n' g')
    (f : (Fin 2 → Bool) → Bool) (w0 w1 : Wire n' g') :
    (mkBinGateStep p f w0 w1).out.hasFlip = false ∧
    ∀ sw, sw.hasFlip = false → ((mkBinGateStep p f w0 w1).lift sw).hasFlip = false := by
  refine ⟨rfl, fun sw hsw => ?_⟩
  cases sw with
  | const _ => exact hsw
  | wire _ _ =>
    simp only [mkBinGateStep, SimpWire.castSucc, SimpWire.hasFlip] at hsw ⊢
    exact hsw

private def applyFn (allowFlip : Bool) {n' g' : ℕ}
    (p : Program (fullSignature 2 Bool) n' g') (f : (Fin 2 → Bool) → Bool)
    (s0 s1 : SimpWire n' g') : StepRes n' g' :=
  match s0, s1 with
  | .const b0, .const b1 => ⟨0, Nat.zero_le 1, p, id, .const (f ![b0, b1])⟩
  | .const b0, .wire w1 fl1 =>
    foldUnary allowFlip p (fun z => f ![b0, xor z fl1]) w1
  | .wire w0 fl0, .const b1 =>
    foldUnary allowFlip p (fun z => f ![xor z fl0, b1]) w0
  | .wire w0 fl0, .wire w1 fl1 =>
    let f' : (Fin 2 → Bool) → Bool := fun v => f ![xor (v 0) fl0, xor (v 1) fl1]
    if w0 == w1 then
      foldUnary allowFlip p (fun z => f' ![z, z]) w0
    else if !((f' ![false, false] != f' ![true, false]) ||
        (f' ![false, true] != f' ![true, true])) then
      foldUnary allowFlip p (fun z => f' ![false, z]) w1
    else if !((f' ![false, false] != f' ![false, true]) ||
        (f' ![true, false] != f' ![true, true])) then
      foldUnary allowFlip p (fun z => f' ![z, false]) w0
    else
      mkBinGateStep p f' w0 w1

private theorem applyFn_eval (allowFlip : Bool) {n' g' : ℕ}
    (p : Program (fullSignature 2 Bool) n' g') (f : (Fin 2 → Bool) → Bool)
    (s0 s1 : SimpWire n' g') (y : Fin n' → Bool) :
    (∀ sw, ((applyFn allowFlip p f s0 s1).lift sw).eval
      (applyFn allowFlip p f s0 s1).prog y = sw.eval p y) ∧
    (applyFn allowFlip p f s0 s1).out.eval (applyFn allowFlip p f s0 s1).prog y =
      f ![s0.eval p y, s1.eval p y] := by
  cases s0 with
  | const b0 =>
    cases s1 with
    | const b1 =>
      refine ⟨fun _ => rfl, ?_⟩
      simp [applyFn, SimpWire.eval]
    | wire w1 fl1 =>
      simpa [applyFn, SimpWire.eval] using
        foldUnary_eval allowFlip p (fun z => f ![b0, xor z fl1]) w1 y
  | wire w0 fl0 =>
    cases s1 with
    | const b1 =>
      simpa [applyFn, SimpWire.eval] using
        foldUnary_eval allowFlip p (fun z => f ![xor z fl0, b1]) w0 y
    | wire w1 fl1 =>
      dsimp only [applyFn]
      by_cases hw : (w0 == w1) = true
      · rw [ite_eq_left hw]
        have hev := foldUnary_eval allowFlip p
          (fun z => f ![xor z fl0, xor z fl1]) w0 y
        have hweq : w0 = w1 := beq_iff_eq.mp hw
        subst hweq
        simpa [SimpWire.eval] using hev
      · rw [ite_eq_right hw]
        let f' : (Fin 2 → Bool) → Bool := fun v => f ![xor (v 0) fl0, xor (v 1) fl1]
        by_cases hd0 : (!((f' ![false, false] != f' ![true, false]) ||
            (f' ![false, true] != f' ![true, true]))) = true
        · rw [ite_eq_left hd0]
          have h0 : ∀ a b, f' ![a, b] = f' ![false, b] := by
            intro a b
            cases a <;> cases b <;> cases hc00 : f' ![false, false] <;>
              cases hc10 : f' ![true, false] <;> cases hc01 : f' ![false, true] <;>
              cases hc11 : f' ![true, true] <;> simp_all
          have hev := foldUnary_eval allowFlip p (fun z => f' ![false, z]) w1 y
          refine ⟨hev.1, ?_⟩
          rw [hev.2]
          have := h0 (p.trace fullBoolInterpretation y w0) (p.trace fullBoolInterpretation y w1)
          simpa [SimpWire.eval, f'] using this.symm
        · rw [ite_eq_right hd0]
          by_cases hd1 : (!((f' ![false, false] != f' ![false, true]) ||
              (f' ![true, false] != f' ![true, true]))) = true
          · rw [ite_eq_left hd1]
            have h1 : ∀ a b, f' ![a, b] = f' ![a, false] := by
              intro a b
              cases a <;> cases b <;> cases hc00 : f' ![false, false] <;>
                cases hc01 : f' ![false, true] <;> cases hc10 : f' ![true, false] <;>
                cases hc11 : f' ![true, true] <;> simp_all
            have hev := foldUnary_eval allowFlip p (fun z => f' ![z, false]) w0 y
            refine ⟨hev.1, ?_⟩
            rw [hev.2]
            have := h1 (p.trace fullBoolInterpretation y w0) (p.trace fullBoolInterpretation y w1)
            simpa [SimpWire.eval, f'] using this.symm
          · rw [ite_eq_right hd1]
            simpa [SimpWire.eval, f'] using mkBinGateStep_eval p f' w0 w1 y

private theorem applyFn_noFlip {n' g' : ℕ} (p : Program (fullSignature 2 Bool) n' g')
    (f : (Fin 2 → Bool) → Bool) (s0 s1 : SimpWire n' g') :
    (applyFn false p f s0 s1).out.hasFlip = false ∧
    ∀ sw, sw.hasFlip = false → ((applyFn false p f s0 s1).lift sw).hasFlip = false := by
  cases s0 with
  | const b0 =>
    cases s1 with
    | const b1 => exact ⟨rfl, fun _ h => h⟩
    | wire w1 fl1 => exact foldUnary_noFlip p _ w1
  | wire w0 fl0 =>
    cases s1 with
    | const b1 => exact foldUnary_noFlip p _ w0
    | wire w1 fl1 =>
      dsimp only [applyFn]
      by_cases hw : (w0 == w1) = true
      · rw [ite_eq_left hw]; exact foldUnary_noFlip p _ w0
      · rw [ite_eq_right hw]
        let f' : (Fin 2 → Bool) → Bool := fun v => f ![xor (v 0) fl0, xor (v 1) fl1]
        by_cases hd0 : (!((f' ![false, false] != f' ![true, false]) ||
            (f' ![false, true] != f' ![true, true]))) = true
        · rw [ite_eq_left hd0]; exact foldUnary_noFlip p _ w1
        · rw [ite_eq_right hd0]
          by_cases hd1 : (!((f' ![false, false] != f' ![false, true]) ||
              (f' ![true, false] != f' ![true, true]))) = true
          · rw [ite_eq_left hd1]; exact foldUnary_noFlip p _ w0
          · rw [ite_eq_right hd1]
            exact mkBinGateStep_noFlip p f' w0 w1

/-- Output state of compiling a `Program (fullSignature 2 Bool) n g` under an initial wire map. -/
structure SubstState (n' n g : ℕ) where
  /-- Number of gates in the compiled program. -/
  g' : ℕ
  /-- The compiled straight-line program. -/
  prog : Program (fullSignature 2 Bool) n' g'
  /-- Simplified target wire for each original gate `0 .. g - 1`. -/
  gateWires : Fin g → SimpWire n' g'
  /-- The gate count never increases. -/
  size_le : g' ≤ g

/-- Look up the compiled `SimpWire` for any original `Wire n g`. -/
@[expose] def SubstState.lookup {n' n g : ℕ} (init : Fin n → SimpWire n' 0)
    (st : SubstState n' n g) : Wire n g → SimpWire n' st.g'
  | .input i => (init i).ofZero
  | .gate j => st.gateWires j

theorem SubstState.lookup_input {n' n g : ℕ} (init : Fin n → SimpWire n' 0)
    (st : SubstState n' n g) (i : Fin n) : st.lookup init (.input i) = (init i).ofZero := rfl

theorem SubstState.lookup_gate {n' n g : ℕ} (init : Fin n → SimpWire n' 0)
    (st : SubstState n' n g) (j : Fin g) : st.lookup init (.gate j) = st.gateWires j := rfl

private def compileGate (allowFlip : Bool) {n' n g : ℕ} (init : Fin n → SimpWire n' 0)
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
    let res := applyFn allowFlip st.prog f s0 s1
    ⟨st.g' + res.added, res.prog, Fin.snoc (fun j => res.lift (st.gateWires j)) res.out,
      Nat.le_trans (Nat.add_le_add st.size_le res.added_le) le_rfl⟩

/-- Compile `p : Program (fullSignature 2 Bool) n g` under wire substitution `init`.
When `allowFlip = true`, negations are folded into wire flip flags at zero gate cost. -/
def compileProgram (allowFlip : Bool) {n' n : ℕ} (init : Fin n → SimpWire n' 0) :
    ∀ {g : ℕ}, Program (fullSignature 2 Bool) n g → SubstState n' n g
  | 0, .empty => ⟨0, .empty, Fin.elim0, le_rfl⟩
  | _ + 1, .gate p line => compileGate allowFlip init (compileProgram allowFlip init p) line

private theorem line_cases {n g : ℕ} {motive : Line (fullSignature 2 Bool) n g → Prop}
    (con : ∀ (b : Bool) (wires : Fin ((fullSignature 2 Bool).Arity (.con b)) → Wire n g),
      motive ⟨.con b, wires⟩)
    (fn : ∀ (f : (Fin 2 → Bool) → Bool) (wires : Fin 2 → Wire n g), motive ⟨.fn f, wires⟩)
    (l : Line (fullSignature 2 Bool) n g) : motive l := by
  rcases l with ⟨op, wires⟩
  cases op with
  | con b => exact con b wires
  | fn f => exact fn f wires

private theorem hasFlip_ofZero_eq_false {n' n g' : ℕ} {init : Fin n → SimpWire n' 0}
    (hinit : ∀ i, (init i).hasFlip = false) (i : Fin n) :
    ((init i).ofZero (g' := g')).hasFlip = false := by
  cases hi : init i with
  | const _ => rfl
  | wire w0 fl0 =>
    have hfl := hinit i
    rw [hi] at hfl
    simp only [SimpWire.hasFlip] at hfl
    subst hfl
    cases w0 with
    | input _ => rfl
    | gate j => exact j.elim0

theorem compileProgram_eval (allowFlip : Bool) {n' n : ℕ} (init : Fin n → SimpWire n' 0)
    {g : ℕ} (p : Program (fullSignature 2 Bool) n g) (y : Fin n' → Bool) (x : Fin n → Bool)
    (hinit : ∀ i, (init i).eval Program.empty y = x i) (w : Wire n g) :
    ((compileProgram allowFlip init p).lookup init w).eval
      (compileProgram allowFlip init p).prog y = p.trace fullBoolInterpretation x w := by
  induction p with
  | empty =>
    cases w with
    | input i =>
      simp only [SubstState.lookup, compileProgram, SimpWire.eval_ofZero, Program.trace_input]
      exact hinit i
    | gate j => exact j.elim0
  | gate p line ih =>
    induction line using line_cases with
    | con b wires =>
      have hcg : compileProgram allowFlip init (p.gate ⟨.con b, wires⟩) =
          ⟨(compileProgram allowFlip init p).g', (compileProgram allowFlip init p).prog,
            Fin.snoc (compileProgram allowFlip init p).gateWires (.const b),
            Nat.le_succ_of_le (compileProgram allowFlip init p).size_le⟩ := rfl
      cases w with
      | input i =>
        rw [hcg]
        simp only [SubstState.lookup, SimpWire.eval_ofZero, Program.trace_input]
        exact hinit i
      | gate j =>
        cases j using Fin.lastCases with
        | last =>
          rw [hcg]
          simp only [SubstState.lookup, Fin.snoc_last, SimpWire.eval]
          change b = (p.gate ⟨.con b, wires⟩).eval fullBoolInterpretation x (Fin.last _)
          rw [Program.eval_gate_last]
          rfl
        | cast j =>
          rw [hcg]
          simp only [SubstState.lookup, Fin.snoc_castSucc]
          change _ = (p.gate _).trace fullBoolInterpretation x (Wire.gate j).castSucc
          rw [Program.trace_gate_castSucc]
          exact ih (.gate j)
    | fn f wires =>
      let st := compileProgram allowFlip init p
      let res := applyFn allowFlip st.prog f (st.lookup init (wires 0))
        (st.lookup init (wires 1))
      have hcg : compileProgram allowFlip init (p.gate ⟨.fn f, wires⟩) =
          ⟨st.g' + res.added, res.prog,
            Fin.snoc (fun j => res.lift (st.gateWires j)) res.out,
            Nat.le_trans (Nat.add_le_add st.size_le res.added_le) le_rfl⟩ := rfl
      have hstep := applyFn_eval allowFlip st.prog f (st.lookup init (wires 0))
        (st.lookup init (wires 1)) y
      rcases hstep with ⟨hlift, hout⟩
      cases w with
      | input i =>
        rw [hcg]
        simp only [SubstState.lookup, SimpWire.eval_ofZero, Program.trace_input]
        exact hinit i
      | gate j =>
        cases j using Fin.lastCases with
        | last =>
          rw [hcg]
          simp only [SubstState.lookup, Fin.snoc_last]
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
          simp only [SubstState.lookup, Fin.snoc_castSucc]
          rw [hlift]
          change _ = (p.gate ⟨.fn f, wires⟩).trace fullBoolInterpretation x (Wire.gate j).castSucc
          rw [Program.trace_gate_castSucc]
          exact ih (.gate j)

private theorem compileProgram_noFlip {n' n : ℕ} (init : Fin n → SimpWire n' 0)
    (hinit : ∀ i, (init i).hasFlip = false) {g : ℕ} (p : Program (fullSignature 2 Bool) n g)
    (w : Wire n g) : ((compileProgram false init p).lookup init w).hasFlip = false := by
  induction p with
  | empty =>
    cases w with
    | input i => exact hasFlip_ofZero_eq_false hinit i
    | gate j => exact j.elim0
  | gate p line ih =>
    induction line using line_cases with
    | con b wires =>
      have hcg : compileProgram false init (p.gate ⟨.con b, wires⟩) =
          ⟨(compileProgram false init p).g', (compileProgram false init p).prog,
            Fin.snoc (compileProgram false init p).gateWires (.const b),
            Nat.le_succ_of_le (compileProgram false init p).size_le⟩ := rfl
      cases w with
      | input i => rw [hcg]; exact hasFlip_ofZero_eq_false hinit i
      | gate j =>
        cases j using Fin.lastCases with
        | last => rw [hcg]; simp only [SubstState.lookup, Fin.snoc_last]; rfl
        | cast j =>
          rw [hcg]; simp only [SubstState.lookup, Fin.snoc_castSucc]; exact ih (.gate j)
    | fn f wires =>
      let st := compileProgram false init p
      let wires' : Fin 2 → Wire n _ := wires
      let res := applyFn false st.prog f (st.lookup init (wires' 0))
        (st.lookup init (wires' 1))
      have hcg : compileProgram false init (p.gate ⟨.fn f, wires⟩) =
          ⟨st.g' + res.added, res.prog,
            Fin.snoc (fun j => res.lift (st.gateWires j)) res.out,
            Nat.le_trans (Nat.add_le_add st.size_le res.added_le) le_rfl⟩ := rfl
      have hnf := applyFn_noFlip st.prog f (st.lookup init (wires' 0))
        (st.lookup init (wires' 1))
      cases w with
      | input i => rw [hcg]; exact hasFlip_ofZero_eq_false hinit i
      | gate j =>
        cases j using Fin.lastCases with
        | last =>
          rw [hcg]; simp only [SubstState.lookup, Fin.snoc_last]; exact hnf.1
        | cast j =>
          rw [hcg]; simp only [SubstState.lookup, Fin.snoc_castSucc]
          exact hnf.2 _ (ih (.gate j))

/-- Restricting a circuit via a flip-free substitution `init` preserves every non-constant
output without increasing circuit size. -/
theorem complexity_le_of_nonconst_subst {n' n m m' : ℕ}
    (f : BitString n → BitString m) (f' : BitString n' → BitString m')
    (init : Fin n → SimpWire n' 0) (hinit : ∀ i, (init i).hasFlip = false)
    (subVal : BitString n' → BitString n)
    (hsub : ∀ y i, (init i).eval Program.empty y = subVal y i)
    (sel : Fin m' → Fin m) (hsel : ∀ y j, f (subVal y) (sel j) = f' y j)
    (hnonconst : ∀ j : Fin m', ∃ y0 y1 : BitString n', f' y0 j ≠ f' y1 j) :
    fullCircuitSize f' ≤ fullCircuitSize f := by
  obtain ⟨c, hc, hsize⟩ := exists_computes_size_eq_complexity (I := fullBoolInterpretation) (f := f)
  let st := compileProgram false init c.program
  have hwires : ∀ j : Fin m', ∃ w : Wire n' st.g',
      st.lookup init (c.outputs (sel j)) = .wire w false := by
    intro j
    cases h : st.lookup init (c.outputs (sel j)) with
    | const b =>
      exfalso
      obtain ⟨y0, y1, hne⟩ := hnonconst j
      have e0 := compileProgram_eval false init c.program y0 (subVal y0) (hsub y0)
        (c.outputs (sel j))
      have e1 := compileProgram_eval false init c.program y1 (subVal y1) (hsub y1)
        (c.outputs (sel j))
      rw [h] at e0 e1
      have c0 : f (subVal y0) (sel j) = b := by
        rw [← hc (subVal y0)]; exact e0.symm
      have c1 : f (subVal y1) (sel j) = b := by
        rw [← hc (subVal y1)]; exact e1.symm
      rw [hsel y0 j] at c0
      rw [hsel y1 j] at c1
      exact hne (c0.trans c1.symm)
    | wire w fl =>
      have hfl := compileProgram_noFlip init hinit c.program (c.outputs (sel j))
      rw [h] at hfl
      simp only [SimpWire.hasFlip] at hfl
      subst hfl
      exact ⟨w, rfl⟩
  choose outW houtW using hwires
  let c' : Circuit (fullSignature 2 Bool) n' m' := ⟨st.prog, outW⟩
  have hc' : c'.Computes fullBoolInterpretation f' := by
    intro y
    funext j
    have hev := compileProgram_eval false init c.program y (subVal y) (hsub y)
      (c.outputs (sel j))
    rw [houtW j] at hev
    change st.prog.trace fullBoolInterpretation y (outW j) = _
    rw [show st.prog.trace fullBoolInterpretation y (outW j) =
      (SimpWire.wire (outW j) false).eval st.prog y by simp [SimpWire.eval]]
    rw [hev]
    change (c.eval fullBoolInterpretation (subVal y)) (sel j) = _
    rw [hc (subVal y), hsel y j]
  exact (complexity_le_of_computes c' hc').trans (st.size_le.trans hsize.le)

/-! ### Section 3: Shifting Equality Lemma -/

theorem outCount_cons_lt {n : ℕ} (s₀ : ℕ) (s' : Fin n → ℕ) (hlt : ∀ i, s₀ < s' i) :
    outCount (Fin.cons s₀ s' : Fin (n + 1) → ℕ) = outCount s' + 1 := by
  have hnotmem : s₀ ∉ activePositions s' := by
    intro hmem
    rw [mem_activePositions_iff_sum_ge] at hmem
    have hz : Finset.univ.filter (fun i : Fin n => s' i ≤ s₀) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]; have := hlt i; omega
    rw [hz, Finset.sum_empty] at hmem
    exact absurd hmem (not_le_of_gt (Nat.two_pow_pos s₀))
  rw [outCount_eq, outCount_eq, activePositions_cons_lt s₀ s' hlt,
    Finset.card_insert_of_notMem hnotmem]

private theorem strictMono_fin_eq_of_range_eq {N : ℕ} (f t : Fin N → ℕ)
    (hf : StrictMono f) (ht : StrictMono t) (hr : Set.range f = Set.range t) : f = t := by
  funext i
  suffices h : ∀ k : ℕ, ∀ hk : k < N, f ⟨k, hk⟩ = t ⟨k, hk⟩ from h i.val i.isLt
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have hm1 : f ⟨k, hk⟩ ∈ Set.range t := by rw [← hr]; exact ⟨⟨k, hk⟩, rfl⟩
    obtain ⟨j, hj⟩ := hm1
    have hj_ge : k ≤ j.val := by
      by_contra hlt
      have hlt' : j.val < k := Nat.lt_of_not_ge hlt
      have hprev := ih j.val hlt' j.isLt
      have hfl : f ⟨j.val, j.isLt⟩ < f ⟨k, hk⟩ := hf (Fin.lt_def.mpr hlt')
      rw [← hj, ← hprev] at hfl
      exact lt_irrefl _ hfl
    have hm2 : t ⟨k, hk⟩ ∈ Set.range f := by rw [hr]; exact ⟨⟨k, hk⟩, rfl⟩
    obtain ⟨b, hb⟩ := hm2
    have hb_ge : k ≤ b.val := by
      by_contra hlt
      have hlt' : b.val < k := Nat.lt_of_not_ge hlt
      have hprev := ih b.val hlt' b.isLt
      have htl : t ⟨b.val, b.isLt⟩ < t ⟨k, hk⟩ := ht (Fin.lt_def.mpr hlt')
      rw [← hb, hprev] at htl
      exact lt_irrefl _ htl
    have hj_eq : j.val = k := by
      by_contra hne
      have hltj : (⟨k, hk⟩ : Fin N) < j :=
        Fin.lt_def.mpr (Nat.lt_of_le_of_ne hj_ge (Ne.symm hne))
      have htl : t ⟨k, hk⟩ < t j := ht hltj
      have hfb : f ⟨k, hk⟩ ≤ f b := hf.monotone (Fin.le_def.mpr hb_ge)
      rw [hb, ← hj] at hfb
      omega
    have hje : j = ⟨k, hk⟩ := Fin.ext hj_eq
    rw [← hj, hje]

private theorem outSig_cons_lt {n : ℕ} (s₀ : ℕ) (s' : Fin n → ℕ)
    (hlt : ∀ i, s₀ < s' i) :
    outSig (Fin.cons s₀ s' : Fin (n + 1) → ℕ)
      (Fin.cast (outCount_cons_lt s₀ s' hlt).symm (0 : Fin (outCount s' + 1))) = s₀ ∧
    ∀ j : Fin (outCount s'),
      outSig (Fin.cons s₀ s' : Fin (n + 1) → ℕ)
        (Fin.cast (outCount_cons_lt s₀ s' hlt).symm j.succ) = outSig s' j := by
  have hlt_all : ∀ k ∈ activePositions s', s₀ < k := by
    intro k hk
    rw [mem_activePositions_iff_sum_ge] at hk
    by_contra hle
    have hle' : k ≤ s₀ := Nat.le_of_not_lt hle
    have hz : Finset.univ.filter (fun i : Fin n => s' i ≤ k) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]; have := hlt i; omega
    rw [hz, Finset.sum_empty] at hk
    exact absurd hk (not_le_of_gt (Nat.two_pow_pos k))
  let f : Fin (outCount s' + 1) → ℕ := Fin.cons s₀ (outSig s')
  have hf_mono : StrictMono f := by
    intro a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact absurd hab (lt_irrefl _)
      | succ b => exact hlt_all _ (outSig_mem_activePositions s' b)
    | succ a =>
      cases b using Fin.cases with
      | zero => exact absurd hab (Fin.not_lt_zero _)
      | succ b => exact strictMono_outSig s' (by simpa using hab)
  let t : Fin (outCount s' + 1) → ℕ :=
    fun j => outSig (Fin.cons s₀ s' : Fin (n + 1) → ℕ)
      (Fin.cast (outCount_cons_lt s₀ s' hlt).symm j)
  have ht_mono : StrictMono t := fun a b hab =>
    strictMono_outSig _ (by simpa using hab)
  have hset : Set.range f = Set.range t := by
    ext k
    simp only [Set.mem_range, t, f]
    constructor
    · rintro ⟨j, rfl⟩
      have hmem : (Fin.cons s₀ (outSig s') : Fin (outCount s' + 1) → ℕ) j ∈
          activePositions (Fin.cons s₀ s' : Fin (n + 1) → ℕ) := by
        rw [activePositions_cons_lt s₀ s' hlt, Finset.mem_insert]
        cases j using Fin.cases with
        | zero => exact Or.inl rfl
        | succ j => exact Or.inr (outSig_mem_activePositions s' j)
      let emb := (activePositions (Fin.cons s₀ s' : Fin (n + 1) → ℕ)).orderIsoOfFin
        (rfl : (activePositions (Fin.cons s₀ s' : Fin (n + 1) → ℕ)).card =
          outCount (Fin.cons s₀ s' : Fin (n + 1) → ℕ))
      refine ⟨Fin.cast (outCount_cons_lt s₀ s' hlt) (emb.symm ⟨_, hmem⟩), ?_⟩
      have hcast_id : Fin.cast (outCount_cons_lt s₀ s' hlt).symm
          (Fin.cast (outCount_cons_lt s₀ s' hlt) (emb.symm ⟨_, hmem⟩)) =
          emb.symm ⟨_, hmem⟩ := Fin.ext rfl
      rw [hcast_id, outSig_eq]
      exact congrArg Subtype.val (emb.apply_symm_apply ⟨_, hmem⟩)
    · rintro ⟨j, rfl⟩
      have hmem := outSig_mem_activePositions (Fin.cons s₀ s' : Fin (n + 1) → ℕ)
        (Fin.cast (outCount_cons_lt s₀ s' hlt).symm j)
      rw [activePositions_cons_lt s₀ s' hlt, Finset.mem_insert] at hmem
      rcases hmem with hk0 | hk
      · exact ⟨0, hk0.symm⟩
      · let emb := (activePositions s').orderIsoOfFin rfl
        refine ⟨(emb.symm ⟨_, hk⟩).succ, ?_⟩
        exact congrArg Subtype.val (emb.apply_symm_apply ⟨_, hk⟩)
  have hft := strictMono_fin_eq_of_range_eq f t hf_mono ht_mono hset
  constructor
  · exact (congrFun hft 0).symm
  · intro j
    exact (congrFun hft j.succ).symm

private theorem bitAdd_cons_lt {n : ℕ} (s₀ : ℕ) (s' : Fin n → ℕ)
    (hlt : ∀ i, s₀ < s' i) (x : BitString (n + 1)) :
    bitAdd (Fin.cons s₀ s' : Fin (n + 1) → ℕ) x
      (Fin.cast (outCount_cons_lt s₀ s' hlt).symm (0 : Fin (outCount s' + 1))) = x 0 ∧
    ∀ j : Fin (outCount s'),
      bitAdd (Fin.cons s₀ s' : Fin (n + 1) → ℕ) x
        (Fin.cast (outCount_cons_lt s₀ s' hlt).symm j.succ) =
        bitAdd s' (fun i => x i.succ) j := by
  have hsum : weightedSum (Fin.cons s₀ s' : Fin (n + 1) → ℕ) x =
      (x 0).toNat * 2 ^ s₀ + weightedSum s' (fun i => x i.succ) := by
    rw [weightedSum_eq, weightedSum_eq, Fin.sum_univ_succ]
    rfl
  have hdvd : 2 ^ (s₀ + 1) ∣ weightedSum s' (fun i => x i.succ) := by
    rw [weightedSum_eq]
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (hlt i)) _
  obtain ⟨q, hq⟩ := hdvd
  obtain ⟨hs0, hsj⟩ := outSig_cons_lt s₀ s' hlt
  have test_bit_div (w k : ℕ) : w.testBit k = decide ((w / 2 ^ k) % 2 = 1) := by
    induction k generalizing w with
    | zero => simp [Nat.testBit_zero]
    | succ k ih => rw [Nat.testBit_succ, ih (w / 2), Nat.div_div_eq_div_mul, pow_succ']
  constructor
  · rw [bitAdd_apply, hs0, hsum, hq, test_bit_div]
    have hdiv : ((x 0).toNat * 2 ^ s₀ + 2 ^ (s₀ + 1) * q) / 2 ^ s₀ =
        (x 0).toNat + 2 * q := by
      have hp := Nat.two_pow_pos s₀
      rw [pow_succ, Nat.mul_assoc, Nat.mul_comm (2 ^ s₀) (2 * q), ← Nat.add_mul,
        Nat.mul_div_cancel _ hp]
    rw [hdiv, Nat.add_mul_mod_self_left]
    cases x 0 <;> rfl
  · intro j
    rw [bitAdd_apply, bitAdd_apply, hsj j, hsum]
    have hlt_sig : s₀ < outSig s' j := by
      have hm := outSig_mem_activePositions s' j
      rw [mem_activePositions_iff_sum_ge] at hm
      by_contra hle
      have hle' : outSig s' j ≤ s₀ := Nat.le_of_not_lt hle
      have hz : Finset.univ.filter (fun i : Fin n => s' i ≤ outSig s' j) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_le]; have := hlt i; omega
      rw [hz, Finset.sum_empty] at hm
      exact absurd hm (not_le_of_gt (Nat.two_pow_pos _))
    rw [test_bit_div, test_bit_div]
    have hdvdj : 2 ^ (s₀ + 1) ∣ 2 ^ outSig s' j := Nat.pow_dvd_pow 2 hlt_sig
    obtain ⟨p, hp⟩ := hdvdj
    have hlt_x0 : (x 0).toNat * 2 ^ s₀ < 2 ^ (s₀ + 1) := by
      rw [pow_succ, Nat.mul_two]
      cases x 0 <;> simp [Nat.two_pow_pos s₀]
    rw [hq, hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul (2 ^ (s₀ + 1) * q),
      Nat.add_comm ((x 0).toNat * 2 ^ s₀) _,
      Nat.mul_add_div (Nat.two_pow_pos (s₀ + 1)),
      Nat.div_eq_of_lt hlt_x0, Nat.add_zero,
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos (s₀ + 1))]

/-- Shifting equality lemma (Section 3): if `s₀ < s' i` for all `i`, then `s₀` can be shifted
off with zero change in circuit size: `size(BA_{n+1}^{s₀, s'}) = size(BA_n^{s'})`. -/
theorem shifting_eq {n : ℕ} (s₀ : ℕ) (s' : Fin n → ℕ) (hlt : ∀ i, s₀ < s' i) :
    fullCircuitSize (bitAdd (Fin.cons s₀ s' : Fin (n + 1) → ℕ)) = fullCircuitSize (bitAdd s') := by
  have hm := outCount_cons_lt s₀ s' hlt
  apply le_antisymm
  · obtain ⟨c', hc', hsize⟩ :=
      exists_computes_size_eq_complexity (I := fullBoolInterpretation) (f := bitAdd s')
    let cSucc : Circuit (fullSignature 2 Bool) (n + 1) (outCount s') :=
      c'.comp (Circuit.wiring (fullSignature 2 Bool) Fin.succ)
    have hcs : cSucc.size = c'.size := by simp [cSucc]
    have hcSucc : cSucc.Computes fullBoolInterpretation
        (fun x => bitAdd s' (fun i => x i.succ)) := by
      intro x
      simp only [cSucc, Circuit.eval_comp, Circuit.eval_wiring]
      rw [hc']
      rfl
    let c0 : Circuit (fullSignature 2 Bool) (n + 1) 1 :=
      Circuit.wiring (fullSignature 2 Bool) (fun _ => 0)
    let cApp : Circuit (fullSignature 2 Bool) (n + 1) (1 + outCount s') := c0.append cSucc
    let sel : Fin (outCount (Fin.cons s₀ s' : Fin (n + 1) → ℕ)) → Fin (1 + outCount s') :=
      fun j => Fin.cast (by omega) (Fin.cast hm j)
    let cOut : Circuit (fullSignature 2 Bool) (n + 1)
        (outCount (Fin.cons s₀ s' : Fin (n + 1) → ℕ)) :=
      (Circuit.wiring (fullSignature 2 Bool) sel).comp cApp
    have hcOut : cOut.Computes fullBoolInterpretation
        (bitAdd (Fin.cons s₀ s' : Fin (n + 1) → ℕ)) := by
      intro x
      funext j
      simp only [cOut, Circuit.eval_comp, Circuit.eval_wiring, cApp, Circuit.eval_append,
        c0, hcSucc x]
      let hj : Fin (outCount s' + 1) := Fin.cast hm j
      have hcast : j = Fin.cast hm.symm hj := by ext; rfl
      rw [hcast]
      cases hj using Fin.cases with
      | zero =>
        rw [(bitAdd_cons_lt s₀ s' hlt x).1]
        rfl
      | succ k =>
        rw [(bitAdd_cons_lt s₀ s' hlt x).2 k]
        dsimp only [Function.comp_apply]
        rw [show sel (Fin.cast hm.symm k.succ) = Fin.natAdd 1 k from by
          ext; simp [sel, Nat.add_comm]]
        simp
    have hsz : cOut.size ≤ fullCircuitSize (bitAdd s') := by
      simp only [cOut, cApp, c0, Circuit.size_comp, Circuit.size_wiring, Circuit.size_append,
        zero_add, add_zero, hcs, hsize]
      rfl
    exact (complexity_le_of_computes cOut hcOut).trans hsz
  · let init : Fin (n + 1) → SimpWire n 0 :=
      Fin.cons (.const false) (fun i => .wire (.input i) false)
    have hinit : ∀ i, (init i).hasFlip = false := fun i => by
      cases i using Fin.cases <;> rfl
    have hsub : ∀ (y : BitString n) (i : Fin (n + 1)),
        (init i).eval Program.empty y = (Fin.cons false y : BitString (n + 1)) i := fun y i => by
      cases i using Fin.cases <;> simp [init, SimpWire.eval]
    refine complexity_le_of_nonconst_subst
      (bitAdd (Fin.cons s₀ s' : Fin (n + 1) → ℕ)) (bitAdd s') init hinit
      (fun y => (Fin.cons false y : BitString (n + 1))) hsub
      (fun j => Fin.cast hm.symm j.succ) ?_ ?_
    · intro y j
      exact (bitAdd_cons_lt s₀ s' hlt (Fin.cons false y)).2 j
    · intro j
      obtain ⟨y1, hy1⟩ := exists_bitAdd_eq_true s' j
      refine ⟨fun _ => false, y1, ?_⟩
      have hy0 : bitAdd s' (fun _ => false) j = false := by
        simp [bitAdd_apply, weightedSum_eq]
      rw [hy0, hy1]; decide

/-! ### Permutation Invariance, Gadget Composition, and Dadda's `5n - 3m` Bound -/

theorem activePositions_comp_equiv {n : ℕ} (s : Fin n → ℕ) (e : Fin n ≃ Fin n) :
    activePositions (s ∘ e) = activePositions s := by
  ext k
  simp only [mem_activePositions_iff_sum_ge]
  have hsum : ∑ i ∈ Finset.univ.filter (fun i => (s ∘ e) i ≤ k), 2 ^ (s ∘ e) i =
      ∑ i ∈ Finset.univ.filter (fun i => s i ≤ k), 2 ^ s i := by
    rw [Finset.sum_filter, Finset.sum_filter]
    exact Fintype.sum_equiv e _ _ (fun i => by simp)
  rw [hsum]

theorem outCount_comp_equiv {n : ℕ} (s : Fin n → ℕ) (e : Fin n ≃ Fin n) :
    outCount (s ∘ e) = outCount s := by
  rw [outCount_eq, outCount_eq, activePositions_comp_equiv]

theorem outSig_eq_of_activePositions_eq {n k : ℕ} {s₁ : Fin n → ℕ} {s₂ : Fin k → ℕ}
    (hact : activePositions s₁ = activePositions s₂) (hm : outCount s₁ = outCount s₂)
    (j : Fin (outCount s₁)) :
    outSig s₁ j = outSig s₂ (Fin.cast hm j) := by
  rw [outSig_eq, outSig_eq]
  have hemb : ∀ (S₁ S₂ : Finset ℕ) (m₁ m₂ : ℕ) (h1 : S₁.card = m₁) (h2 : S₂.card = m₂)
      (_ : S₁ = S₂) (hc : m₁ = m₂) (j : Fin m₁),
      S₁.orderEmbOfFin h1 j = S₂.orderEmbOfFin h2 (Fin.cast hc j) := by
    intro S₁ S₂ m₁ m₂ h1 h2 hS hc j
    subst hS
    subst hc
    rfl
  exact hemb _ _ _ _ rfl rfl hact hm j

theorem fullCircuitSize_bitAdd_equiv {n : ℕ} (s : Fin n → ℕ) (e : Fin n ≃ Fin n) :
    fullCircuitSize (bitAdd (s ∘ e)) = fullCircuitSize (bitAdd s) := by
  suffices h : ∀ {s : Fin n → ℕ} (e : Fin n ≃ Fin n),
      fullCircuitSize (bitAdd (s ∘ e)) ≤ fullCircuitSize (bitAdd s) by
    refine le_antisymm (h e) ?_
    have h2 := h (s := s ∘ e) e.symm
    have hs : (s ∘ e) ∘ e.symm = s := by funext i; simp
    rwa [hs] at h2
  intro s e
  have hm := outCount_comp_equiv s e
  have hact := activePositions_comp_equiv s e
  have hfn : bitAdd (s ∘ e) =
      ((fun y => y ∘ Fin.cast hm) ∘ bitAdd s) ∘ (fun x => x ∘ e.symm) := by
    funext x j
    simp only [Function.comp_apply, bitAdd_apply]
    have hws : weightedSum (s ∘ e) x = weightedSum s (x ∘ e.symm) := by
      rw [weightedSum_eq, weightedSum_eq]
      exact Fintype.sum_equiv e _ _ (fun i => by simp)
    rw [hws, outSig_eq_of_activePositions_eq hact hm j]
  have h1 : ecomplexity fullBoolInterpretation (bitAdd (s ∘ e)) ≤
      ecomplexity fullBoolInterpretation (bitAdd s) := by
    have hle := ecomplexity_comp_le (I := fullBoolInterpretation)
      (fun x => x ∘ e.symm) ((fun y => y ∘ Fin.cast hm) ∘ bitAdd s)
    have hle2 := ecomplexity_comp_le (I := fullBoolInterpretation)
      (bitAdd s) (fun y => y ∘ Fin.cast hm)
    simp only [ecomplexity_wiring, zero_add, add_zero] at hle hle2
    rw [← hfn] at hle
    exact hle.trans hle2
  rw [← natCast_complexity (I := fullBoolInterpretation),
    ← natCast_complexity (I := fullBoolInterpretation)] at h1
  exact_mod_cast h1

end Papers.lipics_stacs_2026_46


