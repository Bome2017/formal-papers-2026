module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carmosino, Ngu Dang, Tim Jackman,
   "Convergent Gate Elimination and Constructive Circuit Lower Bounds", arXiv:2602.17942,
   https://arxiv.org/abs/2602.17942. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17942.BasesAndEquivalence
public import Cslib.Foundations.Relation.Defs
import Mathlib.Tactic.SplitIfs

/-!
# Syntactic `U_2` and `B_2` Gate-Elimination Rewriting Systems

This module formalizes the purely syntactic local gate-elimination rewriting systems over `U_2`
and `B_2` from Section 4 (`04-U2-B2-Simp.tex`) of Carmosino, Dang, and Jackman:
1. Constant-capable wires `ConstWire n b`, indexed DAG circuits `U2DAG n` and `B2DAG n`, and
   exact operator folding / negation-absorption helpers for Tables 1–3 and `XOR`/`XNOR`.
2. Purely syntactic local simplification steps `U2Step` and `B2Step` covering constant folding,
   duplicate/negated-duplicate folding, trivial/dead gate deletion, pushing internal negations up
   into consumers (Table 2 + `⊕ ↔ ⊙`), and pushing negations down into sole-fanout producers
   (Table 3).
3. `U2Step.toB2Step`: every `U_2` step lifts directly to a `B_2` step.
4. Gate-and-wire isomorphisms (`U2DAGIso`, `B2DAGIso`) and formula-unrolling bisimilarity
   (`U2Bisimilar`, `B2Bisimilar`) used in `U2B2NonConfluence` to prove Observation
   `\label{obs:u2-b2-not-confluent}`.
-/

public section

namespace Papers.arxiv_2602_17942

open Cslib

/-! ## 1. Constant-Capable Wires and Gate-Deletion Redirection -/

/-- A wire inside a DAG with `n` primary inputs and `bound` earlier gates, allowing explicit
Boolean constants created by input restrictions `x_i ← b`. -/
inductive ConstWire (n bound : ℕ) : Type
  /-- Constant Boolean wire `0` or `1`. -/
  | const (b : Bool) : ConstWire n bound
  /-- Primary input wire `x_i`. -/
  | input (i : Fin n) : ConstWire n bound
  /-- Reference to an earlier gate `j < bound`. -/
  | gate (j : Fin bound) : ConstWire n bound
  deriving DecidableEq

/-- Evaluate a `ConstWire` under assignment `x` and earlier gate values `prev`. -/
@[expose] def ConstWire.evalWith {n bound : ℕ} (x : BitString n) (prev : Fin bound → Bool) :
    ConstWire n bound → Bool
  | .const b => b
  | .input i => x i
  | .gate j => prev j

/-- Constant wire evaluation. -/
@[simp] theorem ConstWire.evalWith_const {n bound : ℕ} (x : BitString n) (prev : Fin bound → Bool)
    (b : Bool) : (ConstWire.const b).evalWith x prev = b := rfl

/-- Input wire evaluation. -/
@[simp] theorem ConstWire.evalWith_input {n bound : ℕ} (x : BitString n) (prev : Fin bound → Bool)
    (i : Fin n) : (ConstWire.input i).evalWith x prev = x i := rfl

/-- Gate wire evaluation. -/
@[simp] theorem ConstWire.evalWith_gate {n bound : ℕ} (x : BitString n) (prev : Fin bound → Bool)
    (j : Fin bound) : (ConstWire.gate j).evalWith x prev = prev j := rfl

/-- Widen the gate-index bound of a `ConstWire`. -/
@[expose] def ConstWire.castLE {n a b : ℕ} (h : a ≤ b) : ConstWire n a → ConstWire n b
  | .const c => .const c
  | .input i => .input i
  | .gate j => .gate ⟨j.val, Nat.lt_of_lt_of_le j.isLt h⟩

/-- Casting a constant wire leaves it unchanged. -/
@[simp] theorem ConstWire.castLE_const {n a b : ℕ} (h : a ≤ b) (c : Bool) :
    (ConstWire.const c : ConstWire n a).castLE h = .const c := rfl

/-- Casting an input wire leaves it unchanged. -/
@[simp] theorem ConstWire.castLE_input {n a b : ℕ} (h : a ≤ b) (i : Fin n) :
    (ConstWire.input i : ConstWire n a).castLE h = .input i := rfl

/-- Casting a gate wire preserves its gate index value. -/
@[simp] theorem ConstWire.castLE_gate {n a b : ℕ} (h : a ≤ b) (j : Fin a) :
    (ConstWire.gate j : ConstWire n a).castLE h = .gate ⟨j.val, Nat.lt_of_lt_of_le j.isLt h⟩ := rfl

/-- Check whether a `ConstWire` reads gate index `d`. -/
@[expose] def ConstWire.readsGate {n b : ℕ} (w : ConstWire n b) (d : ℕ) : Bool :=
  match w with
  | .gate j => decide (j.val = d)
  | _ => false

/-- Constant wires never read a gate. -/
@[simp] theorem ConstWire.readsGate_const {n b : ℕ} (c : Bool) (d : ℕ) :
    (ConstWire.const c : ConstWire n b).readsGate d = false := rfl

/-- Input wires never read a gate. -/
@[simp] theorem ConstWire.readsGate_input {n b : ℕ} (i : Fin n) (d : ℕ) :
    (ConstWire.input i : ConstWire n b).readsGate d = false := rfl

/-- Gate wire `j` reads gate `d` iff `j.val = d`. -/
@[simp] theorem ConstWire.readsGate_gate {n b : ℕ} (j : Fin b) (d : ℕ) :
    (ConstWire.gate j : ConstWire n b).readsGate d = decide (j.val = d) := rfl

/-- Any wire bounded by `b ≤ d` cannot read gate index `d`. -/
theorem ConstWire.readsGate_eq_false_of_le {n b : ℕ} (w : ConstWire n b) {d : ℕ} (hd : b ≤ d) :
    w.readsGate d = false := by
  cases w with
  | const _ => rfl
  | input _ => rfl
  | gate j =>
    have hj : j.val ≠ d := by have := j.isLt; omega
    simp [hj]

/-- Check whether a `ConstWire` is a constant wire `.const _`. -/
@[expose] def ConstWire.isConst {n b : ℕ} : ConstWire n b → Bool
  | .const _ => true
  | _ => false

/-- Map gate indices across a function `f : Fin a → Fin b`. -/
@[expose] def ConstWire.mapGate {n a b : ℕ} (f : Fin a → Fin b) :
    ConstWire n a → ConstWire n b
  | .const c => .const c
  | .input i => .input i
  | .gate j => .gate (f j)

/-- Index map skipping gate `g : Fin N` when deleting `g` from an `N`-gate DAG. -/
@[expose] def skipFinIdx {N : ℕ} (g : Fin N) (k : Fin (N - 1)) : Fin N :=
  ⟨if k.val < g.val then k.val else k.val + 1, by
    have := g.isLt; have := k.isLt; split_ifs <;> omega⟩

/-- Underlying natural-number value of `skipFinIdx`. -/
theorem skipFinIdx_val {N : ℕ} (g : Fin N) (k : Fin (N - 1)) :
    (skipFinIdx g k).val = if k.val < g.val then k.val else k.val + 1 := rfl

/-- `skipFinIdx g k` never equals the deleted index `g`. -/
theorem skipFinIdx_ne {N : ℕ} (g : Fin N) (k : Fin (N - 1)) : skipFinIdx g k ≠ g := by
  intro h
  have hv := congrArg Fin.val h
  rw [skipFinIdx_val] at hv
  split_ifs at hv <;> omega

/-- Shifting any index `j ≠ g` down and re-applying `skipFinIdx g` recovers `j`. -/
theorem skipFinIdx_shift_eq {N : ℕ} (g j : Fin N) (hne : j.val ≠ g.val)
    (hlt : (if j.val < g.val then j.val else j.val - 1) < N - 1) :
    skipFinIdx g ⟨if j.val < g.val then j.val else j.val - 1, hlt⟩ = j := by
  apply Fin.ext
  rw [skipFinIdx_val]
  dsimp only
  split_ifs <;> omega

/-- Gate-index bound after shifting indices around deleted gate `g`. -/
theorem skipFinIdx_shift_lt {N : ℕ} (g : Fin N) (k : Fin (N - 1)) (j : ℕ)
    (hj : j < (skipFinIdx g k).val) (hne : j ≠ g.val) :
    (if j < g.val then j else j - 1) < k.val := by
  dsimp only [skipFinIdx] at hj
  split_ifs at hj ⊢ <;> omega

/-- Bound justifying redirecting references to `g` into replacement wire `repl : ConstWire n g.val`.
-/
theorem skipFinIdx_repl_bound {N : ℕ} (g : Fin N) (k : Fin (N - 1)) :
    g.val ≤ k.val ∨ (skipFinIdx g k).val ≤ g.val := by
  dsimp only [skipFinIdx]
  split_ifs <;> omega

/-- Output-wire index bound after deleting gate `g`. -/
theorem out_shift_lt {N : ℕ} (g : Fin N) (j : ℕ) (hj : j < N) (hne : j ≠ g.val) :
    (if j < g.val then j else j - 1) < N - 1 := by
  have := g.isLt
  split_ifs <;> omega

/-- Redirect references to deleted gate `g_val` to `repl` and shift higher gate indices down by `1`.
-/
@[expose] def redirectConstWire {n g_val oldB newB : ℕ} (repl : ConstWire n g_val)
    (h_lt : ∀ j : ℕ, j < oldB → j ≠ g_val → (if j < g_val then j else j - 1) < newB)
    (h_repl : g_val ≤ newB ∨ oldB ≤ g_val) : ConstWire n oldB → ConstWire n newB
  | .const c => .const c
  | .input i => .input i
  | .gate j =>
    if hj : j.val = g_val then
      if hle : g_val ≤ newB then repl.castLE hle
      else False.elim (by
        rcases h_repl with h1 | h2
        · exact hle h1
        · have := j.isLt; omega)
    else
      .gate ⟨if j.val < g_val then j.val else j.val - 1, h_lt j.val j.isLt hj⟩

/-- Redirecting a gate wire matching `g_val` yields `repl.castLE`. -/
theorem redirectConstWire_gate_eq {n g_val oldB newB : ℕ} (repl : ConstWire n g_val)
    (h_lt : ∀ j : ℕ, j < oldB → j ≠ g_val → (if j < g_val then j else j - 1) < newB)
    (h_repl : g_val ≤ newB ∨ oldB ≤ g_val) (j : Fin oldB) (hj : j.val = g_val)
    (hle : g_val ≤ newB) :
    redirectConstWire repl h_lt h_repl (.gate j) = repl.castLE hle := by
  dsimp only [redirectConstWire]
  simp only [hj, hle, ↓reduceDIte]

/-- Redirecting a gate wire distinct from `g_val` shifts indices above `g_val` down by `1`. -/
theorem redirectConstWire_gate_ne {n g_val oldB newB : ℕ} (repl : ConstWire n g_val)
    (h_lt : ∀ j : ℕ, j < oldB → j ≠ g_val → (if j < g_val then j else j - 1) < newB)
    (h_repl : g_val ≤ newB ∨ oldB ≤ g_val) (j : Fin oldB) (hj : j.val ≠ g_val) :
    redirectConstWire repl h_lt h_repl (.gate j) =
      .gate ⟨if j.val < g_val then j.val else j.val - 1, h_lt j.val j.isLt hj⟩ := by
  dsimp only [redirectConstWire]
  simp only [hj, ↓reduceDIte]

/-! ## 2. Operator Folding & Negation-Absorption Helpers for `U_2` and `B_2` -/

/-- Embedding `U_2 ↪ B_2` is injective. -/
theorem u2Op_toB2Op_injective : Function.Injective U2Op.toB2Op := by
  intro a b hab
  cases a <;> cases b <;> first | rfl | cases hab

/-- `U2Op.toB2Op` commutes with `negate`. -/
theorem U2Op.toB2Op_negate (op : U2Op) : op.negate.toB2Op = op.toB2Op.negate := by
  cases op <;> rfl

/-- Fold a left Boolean constant `b` into any `U2Op`, producing an improper unary/constant `U2Op`.
-/
@[expose] def U2Op.foldConstLeft (op : U2Op) (b : Bool) : U2Op :=
  match op.eval b true, op.eval b false with
  | true, true => .op1_true
  | false, false => .op2_false
  | true, false => .op5_snd
  | false, true => .op6_notSnd

/-- Fold a right Boolean constant `b` into any `U2Op`, producing an improper unary/constant `U2Op`.
-/
@[expose] def U2Op.foldConstRight (op : U2Op) (b : Bool) : U2Op :=
  match op.eval true b, op.eval false b with
  | true, true => .op1_true
  | false, false => .op2_false
  | true, false => .op3_fst
  | false, true => .op4_notFst

/-- Absorb a negated left input into a proper `B2Op`, returning `none` on improper operators
(matching `U2Op.absorbNegLeft` and extending Table 2 with `⊕ ↔ ⊙`). -/
@[expose] def B2Op.absorbNegLeftOpt (op : B2Op) : Option B2Op :=
  if op.isProper then some op.absorbNegLeft else none

/-- Absorb a negated right input into a proper `B2Op`, returning `none` on improper operators. -/
@[expose] def B2Op.absorbNegRightOpt (op : B2Op) : Option B2Op :=
  if op.isProper then some op.absorbNegRight else none

/-- Soundness of `B2Op.absorbNegLeftOpt`. -/
theorem B2Op.absorbNegLeftOpt_eval {op opNew : B2Op} (h : op.absorbNegLeftOpt = some opNew)
    (p q : Bool) : opNew.eval p q = op.eval (!p) q := by
  unfold B2Op.absorbNegLeftOpt at h
  split_ifs at h with _hp
  injection h with heq; subst heq; exact op.eval_absorbNegLeft p q

/-- Soundness of `B2Op.absorbNegRightOpt`. -/
theorem B2Op.absorbNegRightOpt_eval {op opNew : B2Op} (h : op.absorbNegRightOpt = some opNew)
    (p q : Bool) : opNew.eval p q = op.eval p (!q) := by
  unfold B2Op.absorbNegRightOpt at h
  split_ifs at h with _hp
  injection h with heq; subst heq; exact op.eval_absorbNegRight p q

/-- Compatibility of `U2Op.absorbNegLeft` and `B2Op.absorbNegLeftOpt`. -/
theorem U2Op.absorbNegLeft_toB2Op (op : U2Op) :
    op.absorbNegLeft.map U2Op.toB2Op = op.toB2Op.absorbNegLeftOpt := by
  cases op <;> rfl

/-- Compatibility of `U2Op.absorbNegRight` and `B2Op.absorbNegRightOpt`. -/
theorem U2Op.absorbNegRight_toB2Op (op : U2Op) :
    op.absorbNegRight.map U2Op.toB2Op = op.toB2Op.absorbNegRightOpt := by
  cases op <;> rfl

/-- Fold a left Boolean constant `b` into any `B2Op`. -/
@[expose] def B2Op.foldConstLeft (op : B2Op) (b : Bool) : B2Op :=
  let v1 := op.eval b true
  let v0 := op.eval b false
  ⟨v1, v0, v1, v0⟩

/-- Fold a right Boolean constant `b` into any `B2Op`. -/
@[expose] def B2Op.foldConstRight (op : B2Op) (b : Bool) : B2Op :=
  let v1 := op.eval true b
  let v0 := op.eval false b
  ⟨v1, v1, v0, v0⟩

/-- Fold duplicate inputs `op(u, u)` into an improper `B2Op`. -/
@[expose] def B2Op.foldDup (op : B2Op) : B2Op :=
  ⟨op.tt, op.tt, op.ff, op.ff⟩

/-- Fold `op(u, ¬u)` into an improper `B2Op`. -/
@[expose] def B2Op.foldNegDupRight (op : B2Op) : B2Op :=
  ⟨op.tf, op.tf, op.ft, op.ft⟩

/-- Fold `op(¬u, u)` into an improper `B2Op`. -/
@[expose] def B2Op.foldNegDupLeft (op : B2Op) : B2Op :=
  ⟨op.ft, op.tf, op.ft, op.tf⟩

/-- `B2Op.foldConstLeft` always produces an improper operator. -/
theorem B2Op.foldConstLeft_isProper (op : B2Op) (b : Bool) :
    (op.foldConstLeft b).isProper = false :=
  B2Op.isProper_of_indep_fst rfl rfl

/-- `B2Op.foldConstRight` always produces an improper operator. -/
theorem B2Op.foldConstRight_isProper (op : B2Op) (b : Bool) :
    (op.foldConstRight b).isProper = false :=
  B2Op.isProper_of_indep_snd rfl rfl

/-- `B2Op.foldDup` always produces an improper operator. -/
theorem B2Op.foldDup_isProper (op : B2Op) : op.foldDup.isProper = false :=
  B2Op.isProper_of_indep_snd rfl rfl

/-- `B2Op.foldNegDupRight` always produces an improper operator. -/
theorem B2Op.foldNegDupRight_isProper (op : B2Op) : op.foldNegDupRight.isProper = false :=
  B2Op.isProper_of_indep_snd rfl rfl

/-- `B2Op.foldNegDupLeft` always produces an improper operator. -/
theorem B2Op.foldNegDupLeft_isProper (op : B2Op) : op.foldNegDupLeft.isProper = false :=
  B2Op.isProper_of_indep_fst rfl rfl

/-- `U2Op.foldConstLeft` agrees with `B2Op.foldConstLeft`. -/
theorem U2Op.foldConstLeft_toB2Op (op : U2Op) (b : Bool) :
    (op.foldConstLeft b).toB2Op = op.toB2Op.foldConstLeft b := by
  cases op <;> cases b <;> rfl

/-- `U2Op.foldConstRight` agrees with `B2Op.foldConstRight`. -/
theorem U2Op.foldConstRight_toB2Op (op : U2Op) (b : Bool) :
    (op.foldConstRight b).toB2Op = op.toB2Op.foldConstRight b := by
  cases op <;> cases b <;> rfl

/-! ## 3. Syntactic Indexed DAG Circuits Over `U_2` and `B_2` -/

/-- A single gate in a `U_2` DAG with `n` inputs and `bound` preceding gates. -/
@[ext] structure U2Gate (n bound : ℕ) : Type where
  /-- Binary `U_2` gate operator. -/
  op : U2Op
  /-- Left input wire. -/
  lhs : ConstWire n bound
  /-- Right input wire. -/
  rhs : ConstWire n bound
  deriving DecidableEq

/-- Cast a `U2Gate` along an equality of gate-index bounds. -/
@[expose] def castU2GateEq {n a b : ℕ} (h : a = b) (g : U2Gate n a) : U2Gate n b :=
  match b, h with
  | _, rfl => g

/-- Indexed acyclic DAG circuit over `U_2` supporting constant wires after input restriction. -/
structure U2DAG (n : ℕ) : Type where
  /-- Number of gates. -/
  numGates : ℕ
  /-- Topological gate list: gate `g` reads inputs, constants, or earlier gates `< g`. -/
  gates : (g : Fin numGates) → U2Gate n g.val
  /-- Output wire. -/
  output : ConstWire n numGates

/-- Evaluate the first `k` gates of a `U2DAG` bottom-up. -/
def U2DAG.gateVals {n : ℕ} (C : U2DAG n) (x : BitString n) :
    (k : ℕ) → k ≤ C.numGates → Fin k → Bool :=
  Nat.rec
    (fun _ j ↦ j.elim0)
    (fun k ih hk ↦
      let prev := ih (Nat.le_of_succ_le hk)
      fun j ↦
        if hj : j.val < k then prev ⟨j.val, hj⟩
        else
          let g := C.gates ⟨k, hk⟩
          g.op.eval (g.lhs.evalWith x prev) (g.rhs.evalWith x prev))

/-- Boolean semantics of a `U2DAG`. -/
@[expose] def U2DAG.eval {n : ℕ} (C : U2DAG n) (x : BitString n) : Bool :=
  C.output.evalWith x (C.gateVals x C.numGates le_rfl)

/-- Unfolding equation for `U2DAG.gateVals` at any gate `g`. -/
theorem U2DAG.gateVals_eq {n : ℕ} (C : U2DAG n) (x : BitString n) (g : Fin C.numGates) :
    C.gateVals x C.numGates le_rfl g =
      (C.gates g).op.eval
        ((C.gates g).lhs.evalWith x (fun j : Fin g.val ↦
          C.gateVals x C.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt g.isLt⟩))
        ((C.gates g).rhs.evalWith x (fun j : Fin g.val ↦
          C.gateVals x C.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt g.isLt⟩)) := by
  have hstep : ∀ (k : ℕ) (hk : k + 1 ≤ C.numGates) (i : ℕ) (hi : i < k),
      C.gateVals x (k + 1) hk ⟨i, Nat.lt_succ_of_lt hi⟩ =
        C.gateVals x k (Nat.le_of_succ_le hk) ⟨i, hi⟩ := by
    intro k hk i hi; dsimp only [U2DAG.gateVals]; simp only [hi, ↓reduceDIte]
  have hle : ∀ {a b : ℕ} (hab : a ≤ b) (ha : a ≤ C.numGates) (hb : b ≤ C.numGates)
      (i : ℕ) (hia : i < a),
      C.gateVals x a ha ⟨i, hia⟩ = C.gateVals x b hb ⟨i, Nat.lt_of_lt_of_le hia hab⟩ := by
    intro a b hab
    induction b with
    | zero => intro _ _ i hia; omega
    | succ b ih =>
      intro ha hb i hia
      by_cases hab_le : a ≤ b
      · rw [ih hab_le ha (Nat.le_of_succ_le hb) i hia]
        exact (hstep b hb i (Nat.lt_of_lt_of_le hia hab_le)).symm
      · have heq : a = b + 1 := by omega
        subst heq; rfl
  rw [(hle g.isLt g.isLt le_rfl g.val (Nat.lt_succ_self g.val)).symm]
  dsimp only [U2DAG.gateVals]
  simp only [Nat.lt_irrefl, ↓reduceDIte]
  congr 1 <;> congr 1 <;> funext j <;>
    exact hle (Nat.le_of_succ_le g.isLt) (Nat.le_of_succ_le g.isLt) le_rfl j.val j.isLt

/-- A single gate in a `B_2` DAG with `n` inputs and `bound` preceding gates. -/
@[ext] structure B2Gate (n bound : ℕ) : Type where
  /-- Binary `B_2` gate operator. -/
  op : B2Op
  /-- Left input wire. -/
  lhs : ConstWire n bound
  /-- Right input wire. -/
  rhs : ConstWire n bound
  deriving DecidableEq

/-- Cast a `B2Gate` along an equality of gate-index bounds. -/
@[expose] def castB2GateEq {n a b : ℕ} (h : a = b) (g : B2Gate n a) : B2Gate n b :=
  match b, h with
  | _, rfl => g

/-- Casting a `B2Gate` along `rfl` is the identity. -/
@[simp] theorem castB2GateEq_rfl {n a : ℕ} (g : B2Gate n a) : castB2GateEq rfl g = g := rfl

/-- Indexed acyclic DAG circuit over `B_2 = U_2 ∪ {⊕, ⊙}` supporting constant wires. -/
structure B2DAG (n : ℕ) : Type where
  /-- Number of gates. -/
  numGates : ℕ
  /-- Topological gate list. -/
  gates : (g : Fin numGates) → B2Gate n g.val
  /-- Output wire. -/
  output : ConstWire n numGates

/-- Evaluate the first `k` gates of a `B2DAG` bottom-up. -/
def B2DAG.gateVals {n : ℕ} (C : B2DAG n) (x : BitString n) :
    (k : ℕ) → k ≤ C.numGates → Fin k → Bool :=
  Nat.rec
    (fun _ j ↦ j.elim0)
    (fun k ih hk ↦
      let prev := ih (Nat.le_of_succ_le hk)
      fun j ↦
        if hj : j.val < k then prev ⟨j.val, hj⟩
        else
          let g := C.gates ⟨k, hk⟩
          g.op.eval (g.lhs.evalWith x prev) (g.rhs.evalWith x prev))

/-- Boolean semantics of a `B2DAG`. -/
@[expose] def B2DAG.eval {n : ℕ} (C : B2DAG n) (x : BitString n) : Bool :=
  C.output.evalWith x (C.gateVals x C.numGates le_rfl)

/-- Evaluation of a `B2DAG` equals evaluation of its output wire on `gateVals`. -/
theorem B2DAG.eval_eq_output {n : ℕ} (C : B2DAG n) (x : BitString n) :
    C.eval x = C.output.evalWith x (C.gateVals x C.numGates le_rfl) := rfl

/-- Unfolding equation for `B2DAG.gateVals` at any gate `g`. -/
theorem B2DAG.gateVals_eq {n : ℕ} (C : B2DAG n) (x : BitString n) (g : Fin C.numGates) :
    C.gateVals x C.numGates le_rfl g =
      (C.gates g).op.eval
        ((C.gates g).lhs.evalWith x (fun j : Fin g.val ↦
          C.gateVals x C.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt g.isLt⟩))
        ((C.gates g).rhs.evalWith x (fun j : Fin g.val ↦
          C.gateVals x C.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt g.isLt⟩)) := by
  have hstep : ∀ (k : ℕ) (hk : k + 1 ≤ C.numGates) (i : ℕ) (hi : i < k),
      C.gateVals x (k + 1) hk ⟨i, Nat.lt_succ_of_lt hi⟩ =
        C.gateVals x k (Nat.le_of_succ_le hk) ⟨i, hi⟩ := by
    intro k hk i hi; dsimp only [B2DAG.gateVals]; simp only [hi, ↓reduceDIte]
  have hle : ∀ {a b : ℕ} (hab : a ≤ b) (ha : a ≤ C.numGates) (hb : b ≤ C.numGates)
      (i : ℕ) (hia : i < a),
      C.gateVals x a ha ⟨i, hia⟩ = C.gateVals x b hb ⟨i, Nat.lt_of_lt_of_le hia hab⟩ := by
    intro a b hab
    induction b with
    | zero => intro _ _ i hia; omega
    | succ b ih =>
      intro ha hb i hia
      by_cases hab_le : a ≤ b
      · rw [ih hab_le ha (Nat.le_of_succ_le hb) i hia]
        exact (hstep b hb i (Nat.lt_of_lt_of_le hia hab_le)).symm
      · have heq : a = b + 1 := by omega
        subst heq; rfl
  rw [(hle g.isLt g.isLt le_rfl g.val (Nat.lt_succ_self g.val)).symm]
  dsimp only [B2DAG.gateVals]
  simp only [Nat.lt_irrefl, ↓reduceDIte]
  congr 1 <;> congr 1 <;> funext j <;>
    exact hle (Nat.le_of_succ_le g.isLt) (Nat.le_of_succ_le g.isLt) le_rfl j.val j.isLt

/-- Canonical syntactic embedding `U2DAG n → B2DAG n`. -/
@[expose] def U2DAG.toB2DAG {n : ℕ} (C : U2DAG n) : B2DAG n where
  numGates := C.numGates
  gates := fun g ↦ ⟨(C.gates g).op.toB2Op, (C.gates g).lhs, (C.gates g).rhs⟩
  output := C.output

/-- `U2DAG.toB2DAG` preserves exact Boolean semantics. -/
theorem U2DAG.eval_toB2DAG {n : ℕ} (C : U2DAG n) : C.toB2DAG.eval = C.eval := by
  funext x
  have hgv : ∀ (m : ℕ) (hm : m < C.numGates),
      C.toB2DAG.gateVals x C.toB2DAG.numGates le_rfl ⟨m, hm⟩ =
        C.gateVals x C.numGates le_rfl ⟨m, hm⟩ := by
    intro m
    refine Nat.strong_induction_on m fun k ih hk ↦ ?_
    rw [B2DAG.gateVals_eq C.toB2DAG x ⟨k, hk⟩, U2DAG.gateVals_eq C x ⟨k, hk⟩]
    have hprev : (fun j : Fin k ↦
        C.toB2DAG.gateVals x C.toB2DAG.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt hk⟩) =
        (fun j : Fin k ↦ C.gateVals x C.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt hk⟩) := by
      funext j; exact ih j.val j.isLt (Nat.lt_trans j.isLt hk)
    rw [hprev]
    exact U2Op.eval_toB2Op _ _ _
  unfold B2DAG.eval U2DAG.eval
  change C.output.evalWith x (C.toB2DAG.gateVals x C.toB2DAG.numGates le_rfl) =
    C.output.evalWith x (C.gateVals x C.numGates le_rfl)
  congr 1; funext j; exact hgv j.val j.isLt

/-! ## 4. Fan-Out Counters, Local DAG Edits, and `U2Step` / `B2Step` -/

/-- Indicator (`1` or `0`) whether wire `w` references gate index `d`. -/
@[expose] def wireGateHits {n b : ℕ} (w : ConstWire n b) (d : ℕ) : ℕ :=
  if w.readsGate d then 1 else 0

/-- A gate wire with zero `wireGateHits` at `d` does not point to gate `d`. -/
theorem wireGateHits_eq_zero_ne {n b : ℕ} {j : Fin b} {d : ℕ}
    (h : wireGateHits (.gate j : ConstWire n b) d = 0) : j.val ≠ d := by
  intro heq
  simp [wireGateHits, heq] at h

/-- Number of references to gate `d` inside a `U2Gate`. -/
@[expose] def u2GateHits {n b : ℕ} (ug : U2Gate n b) (d : ℕ) : ℕ :=
  wireGateHits ug.lhs d + wireGateHits ug.rhs d

/-- Number of references to gate `d` inside a `B2Gate`. -/
@[expose] def b2GateHits {n b : ℕ} (bg : B2Gate n b) (d : ℕ) : ℕ :=
  wireGateHits bg.lhs d + wireGateHits bg.rhs d

/-- Gate hits decompose into left-wire hits plus right-wire hits. -/
theorem b2GateHits_eq_add {n b : ℕ} (bg : B2Gate n b) (d : ℕ) :
    b2GateHits bg d = wireGateHits bg.lhs d + wireGateHits bg.rhs d := rfl

/-- Total wire fan-out of gate `d` in a `U2DAG` (output wire + all consumer gate inputs). -/
@[expose] def u2Fanout {n : ℕ} (C : U2DAG n) (d : Fin C.numGates) : ℕ :=
  wireGateHits C.output d.val +
  ((List.finRange C.numGates).map fun k ↦ u2GateHits (C.gates k) d.val).sum

/-- Total wire fan-out of gate `d` in a `B2DAG`. -/
@[expose] def b2Fanout {n : ℕ} (C : B2DAG n) (d : Fin C.numGates) : ℕ :=
  wireGateHits C.output d.val +
  ((List.finRange C.numGates).map fun k ↦ b2GateHits (C.gates k) d.val).sum

/-- Fan-out in a `B2DAG` decomposes into output hits plus consumer gate hits. -/
theorem b2Fanout_eq_add {n : ℕ} (C : B2DAG n) (d : Fin C.numGates) :
    b2Fanout C d = wireGateHits C.output d.val +
      ((List.finRange C.numGates).map fun k ↦ b2GateHits (C.gates k) d.val).sum := rfl

/-- Number of proper binary gates (`*₇ .. *₁₄`) in a `U2DAG`. -/
@[expose] def U2DAG.properCount {n : ℕ} (C : U2DAG n) : ℕ :=
  ((List.finRange C.numGates).filter fun g ↦ (C.gates g).op.isProper).length

/-- Number of proper binary gates (`*₇ .. *₁₄`, `⊕`, `⊙`) in a `B2DAG`. -/
@[expose] def B2DAG.properCount {n : ℕ} (C : B2DAG n) : ℕ :=
  ((List.finRange C.numGates).filter fun g ↦ (C.gates g).op.isProper).length

/-- `U2DAG.toB2DAG` preserves `properCount`. -/
theorem U2DAG.properCount_toB2DAG {n : ℕ} (C : U2DAG n) :
    C.toB2DAG.properCount = C.properCount := by
  unfold B2DAG.properCount U2DAG.properCount
  dsimp only [U2DAG.toB2DAG]
  congr 1
  exact List.filter_congr fun g _ ↦ U2Op.toB2Op_isProper (C.gates g).op

/-- `U2DAG.properCount` is at most `numGates`. -/
theorem U2DAG.properCount_le {n : ℕ} (C : U2DAG n) : C.properCount ≤ C.numGates := by
  unfold U2DAG.properCount
  exact le_trans (List.length_filter_le _ _) (by simp)

/-- `B2DAG.properCount` is at most `numGates`. -/
theorem B2DAG.properCount_le {n : ℕ} (C : B2DAG n) : C.properCount ≤ C.numGates := by
  unfold B2DAG.properCount
  exact le_trans (List.length_filter_le _ _) (by simp)

/-- Relabel gate `g` of a `U2DAG` with a new operator `opNew`. -/
@[expose] def relabelU2GateOp {n : ℕ} (C : U2DAG n) (g : Fin C.numGates) (opNew : U2Op) :
    U2DAG n where
  numGates := C.numGates
  gates := fun idx ↦
    if h : idx = g then
      castU2GateEq (congrArg Fin.val h).symm ⟨opNew, (C.gates g).lhs, (C.gates g).rhs⟩
    else C.gates idx
  output := C.output

/-- Relabel gate `g` of a `B2DAG` with a new operator `opNew`. -/
@[expose] def relabelB2GateOp {n : ℕ} (C : B2DAG n) (g : Fin C.numGates) (opNew : B2Op) :
    B2DAG n where
  numGates := C.numGates
  gates := fun idx ↦
    if h : idx = g then
      castB2GateEq (congrArg Fin.val h).symm ⟨opNew, (C.gates g).lhs, (C.gates g).rhs⟩
    else C.gates idx
  output := C.output

/-- Gate lookup at the relabeled index `idx = g`. -/
theorem relabelB2GateOp_gates_eq {n : ℕ} (C : B2DAG n) (g : Fin C.numGates) (opNew : B2Op)
    {idx : Fin C.numGates} (h : idx = g) :
    (relabelB2GateOp C g opNew).gates idx =
      castB2GateEq (congrArg Fin.val h).symm ⟨opNew, (C.gates g).lhs, (C.gates g).rhs⟩ := by
  dsimp only [relabelB2GateOp]
  simp only [h, ↓reduceDIte]

/-- Gate lookup at the exact relabeled index `g`. -/
theorem relabelB2GateOp_gates_self {n : ℕ} (C : B2DAG n) (g : Fin C.numGates) (opNew : B2Op) :
    (relabelB2GateOp C g opNew).gates g = ⟨opNew, (C.gates g).lhs, (C.gates g).rhs⟩ := by
  rw [relabelB2GateOp_gates_eq C g opNew rfl, castB2GateEq_rfl]

/-- Gate lookup away from the relabeled index `g`. -/
theorem relabelB2GateOp_gates_ne {n : ℕ} (C : B2DAG n) (g : Fin C.numGates) (opNew : B2Op)
    {idx : Fin C.numGates} (h : idx ≠ g) :
    (relabelB2GateOp C g opNew).gates idx = C.gates idx := by
  dsimp only [relabelB2GateOp]
  simp only [h, ↓reduceDIte]

/-- Delete gate `g` from a `U2DAG` and redirect all references to `g` into `repl`. -/
@[expose] def deleteAndRedirectU2 {n : ℕ} (C : U2DAG n) (g : Fin C.numGates)
    (repl : ConstWire n g.val) : U2DAG n where
  numGates := C.numGates - 1
  gates := fun k ↦
    let orig := C.gates (skipFinIdx g k)
    let h_lt := skipFinIdx_shift_lt g k
    let h_rep := skipFinIdx_repl_bound g k
    ⟨orig.op, redirectConstWire repl h_lt h_rep orig.lhs,
      redirectConstWire repl h_lt h_rep orig.rhs⟩
  output :=
    redirectConstWire repl (out_shift_lt g) (Or.inl (by have := g.isLt; omega)) C.output

/-- Delete gate `g` from a `B2DAG` and redirect all references to `g` into `repl`. -/
@[expose] def deleteAndRedirectB2 {n : ℕ} (C : B2DAG n) (g : Fin C.numGates)
    (repl : ConstWire n g.val) : B2DAG n where
  numGates := C.numGates - 1
  gates := fun k ↦
    let orig := C.gates (skipFinIdx g k)
    let h_lt := skipFinIdx_shift_lt g k
    let h_rep := skipFinIdx_repl_bound g k
    ⟨orig.op, redirectConstWire repl h_lt h_rep orig.lhs,
      redirectConstWire repl h_lt h_rep orig.rhs⟩
  output :=
    redirectConstWire repl (out_shift_lt g) (Or.inl (by have := g.isLt; omega)) C.output

/-- Table 2 opcode update when absorbing a negated gate `g_val` into consumer `ug`. -/
@[expose] def absorbU2NegForGate (g_val : ℕ) {n b : ℕ} (ug : U2Gate n b) : Option U2Op :=
  match ug.lhs.readsGate g_val, ug.rhs.readsGate g_val with
  | false, false => some ug.op
  | true, false => ug.op.absorbNegLeft
  | false, true => ug.op.absorbNegRight
  | true, true => ug.op.absorbNegLeft.bind U2Op.absorbNegRight

/-- Extended Table 2 + `⊕ ↔ ⊙` opcode update when absorbing negated gate `g_val` into `bg`. -/
@[expose] def absorbB2NegForGate (g_val : ℕ) {n b : ℕ} (bg : B2Gate n b) : Option B2Op :=
  match bg.lhs.readsGate g_val, bg.rhs.readsGate g_val with
  | false, false => some bg.op
  | true, false => bg.op.absorbNegLeftOpt
  | false, true => bg.op.absorbNegRightOpt
  | true, true => bg.op.absorbNegLeftOpt.bind B2Op.absorbNegRightOpt

/-- Soundness of `absorbB2NegForGate`: flipping inputs that read `g_val` preserves evaluation. -/
theorem absorbB2NegForGate_eval {g_val n b : ℕ} {bg : B2Gate n b} {opNew : B2Op}
    (h : absorbB2NegForGate g_val bg = some opNew) (p q : Bool) :
    opNew.eval (if bg.lhs.readsGate g_val then !p else p)
      (if bg.rhs.readsGate g_val then !q else q) = bg.op.eval p q := by
  unfold absorbB2NegForGate at h
  cases hl : bg.lhs.readsGate g_val <;> cases hr : bg.rhs.readsGate g_val <;>
    simp only [hl, hr] at h
  · injection h with heq; subst heq; rfl
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [B2Op.absorbNegRightOpt_eval h, Bool.not_not]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [B2Op.absorbNegLeftOpt_eval h, Bool.not_not]
  · simp only [↓reduceIte]
    rcases Option.bind_eq_some_iff.mp h with ⟨opMid, hmid, hright⟩
    rw [B2Op.absorbNegRightOpt_eval hright, B2Op.absorbNegLeftOpt_eval hmid,
      Bool.not_not, Bool.not_not]

/-- Check whether internal negation gate `g` can be pushed up into all consumers in `U_2`. -/
@[expose] def canPushNegConsumersU2 {n : ℕ} (C : U2DAG n) (g : Fin C.numGates) : Bool :=
  !C.output.readsGate g.val &&
  (List.finRange C.numGates).all fun k ↦
    if g.val < k.val then (absorbU2NegForGate g.val (C.gates k)).isSome else true

/-- Check whether internal negation gate `g` can be pushed up into all consumers in `B_2`. -/
@[expose] def canPushNegConsumersB2 {n : ℕ} (C : B2DAG n) (g : Fin C.numGates) : Bool :=
  !C.output.readsGate g.val &&
  (List.finRange C.numGates).all fun k ↦
    if g.val < k.val then (absorbB2NegForGate g.val (C.gates k)).isSome else true

/-- Unpack the output and consumer-absorption conditions from `canPushNegConsumersB2`. -/
theorem canPushNegConsumersB2_elim {n : ℕ} {C : B2DAG n} {g : Fin C.numGates}
    (h : canPushNegConsumersB2 C g = true) :
    C.output.readsGate g.val = false ∧
    ∀ k : Fin C.numGates, g.val < k.val → (absorbB2NegForGate g.val (C.gates k)).isSome = true := by
  unfold canPushNegConsumersB2 at h
  rcases Bool.and_eq_true_iff.mp h with ⟨hout, hall⟩
  rw [List.all_eq_true] at hall
  refine ⟨Bool.not_eq_true' _ |>.mp hout, fun k hgk ↦ ?_⟩
  have hk := hall k (List.mem_finRange k)
  simpa only [hgk, ↓reduceIte] using hk

/-- Push internal negation gate `g` (`¬u`) up into all `U_2` consumers via Table 2 and delete `g`.
-/
@[expose] def pushNegConsumersU2 {n : ℕ} (C : U2DAG n) (g : Fin C.numGates)
    (u : ConstWire n g.val) : U2DAG n where
  numGates := C.numGates - 1
  gates := fun k ↦
    let origIdx := skipFinIdx g k
    let orig := C.gates origIdx
    let opNew :=
      if g.val < origIdx.val then (absorbU2NegForGate g.val orig).getD orig.op else orig.op
    let h_lt := skipFinIdx_shift_lt g k
    let h_rep := skipFinIdx_repl_bound g k
    ⟨opNew, redirectConstWire u h_lt h_rep orig.lhs, redirectConstWire u h_lt h_rep orig.rhs⟩
  output :=
    redirectConstWire u (out_shift_lt g) (Or.inl (by have := g.isLt; omega)) C.output

/-- Push internal negation gate `g` (`¬u`) up into all `B_2` consumers and delete `g`. -/
@[expose] def pushNegConsumersB2 {n : ℕ} (C : B2DAG n) (g : Fin C.numGates)
    (u : ConstWire n g.val) : B2DAG n where
  numGates := C.numGates - 1
  gates := fun k ↦
    let origIdx := skipFinIdx g k
    let orig := C.gates origIdx
    let opNew :=
      if g.val < origIdx.val then (absorbB2NegForGate g.val orig).getD orig.op else orig.op
    let h_lt := skipFinIdx_shift_lt g k
    let h_rep := skipFinIdx_repl_bound g k
    ⟨opNew, redirectConstWire u h_lt h_rep orig.lhs, redirectConstWire u h_lt h_rep orig.rhs⟩
  output :=
    redirectConstWire u (out_shift_lt g) (Or.inl (by have := g.isLt; omega)) C.output

/-- Push negation gate `g` down into sole-fanout (`u2Fanout C d = 1`) producer `d` via Table 3. -/
@[expose] def pushNegProducerU2 {n : ℕ} (C : U2DAG n) (d g : Fin C.numGates)
    (hdg : d.val < g.val) : U2DAG n :=
  deleteAndRedirectU2 (relabelU2GateOp C d (C.gates d).op.negate) g (.gate ⟨d.val, hdg⟩)

/-- Push negation gate `g` down into sole-fanout (`b2Fanout C d = 1`) producer `d`. -/
@[expose] def pushNegProducerB2 {n : ℕ} (C : B2DAG n) (d g : Fin C.numGates)
    (hdg : d.val < g.val) : B2DAG n :=
  deleteAndRedirectB2 (relabelB2GateOp C d (C.gates d).op.negate) g (.gate ⟨d.val, hdg⟩)

/-- Syntactic check that `ug` computes unary negation `¬u` (`*₄(u, _)` or `*₆(_, u)`). -/
@[expose] def isU2NegOf {n b : ℕ} (ug : U2Gate n b) (u : ConstWire n b) : Bool :=
  (decide (ug.op = .op4_notFst) && decide (ug.lhs = u)) ||
  (decide (ug.op = .op6_notSnd) && decide (ug.rhs = u))

/-- Syntactic check that `bg` computes unary negation `¬u`. -/
@[expose] def isB2NegOf {n b : ℕ} (bg : B2Gate n b) (u : ConstWire n b) : Bool :=
  (decide (bg.op = U2Op.op4_notFst.toB2Op) && decide (bg.lhs = u)) ||
  (decide (bg.op = U2Op.op6_notSnd.toB2Op) && decide (bg.rhs = u))

/-- A `U_2` gate with operator `*₄` (`¬lhs`) is recognized as a negation of its left input. -/
theorem isU2NegOf_of_op4_notFst {n b : ℕ} (u w : ConstWire n b) :
    isU2NegOf ⟨.op4_notFst, u, w⟩ u = true := by
  simp [isU2NegOf]

/-- A `B_2` gate with operator `*₄` (`¬lhs`) is recognized as a negation of its left input. -/
theorem isB2NegOf_of_notFst {n b : ℕ} (u w : ConstWire n b) :
    isB2NegOf ⟨U2Op.op4_notFst.toB2Op, u, w⟩ u = true := by
  simp [isB2NegOf]

/-- Evaluation semantics of `isB2NegOf`: a negation gate evaluates to `!(u.evalWith x prev)`. -/
theorem isB2NegOf_eval {n b : ℕ} {bg : B2Gate n b} {u : ConstWire n b}
    (hneg : isB2NegOf bg u = true) (x : BitString n) (prev : Fin b → Bool) :
    bg.op.eval (bg.lhs.evalWith x prev) (bg.rhs.evalWith x prev) = !(u.evalWith x prev) := by
  unfold isB2NegOf at hneg
  rcases Bool.or_eq_true_iff.mp hneg with h4 | h6
  · rcases Bool.and_eq_true_iff.mp h4 with ⟨hop, hlhs⟩
    rw [of_decide_eq_true hop, of_decide_eq_true hlhs, U2Op.eval_toB2Op]; rfl
  · rcases Bool.and_eq_true_iff.mp h6 with ⟨hop, hrhs⟩
    rw [of_decide_eq_true hop, of_decide_eq_true hrhs, U2Op.eval_toB2Op]; rfl

/-- A negation gate of `.gate j` reads gate `j` at least once. -/
theorem isB2NegOf_hits_ge_one {n b : ℕ} {bg : B2Gate n b} {j : Fin b}
    (hneg : isB2NegOf bg (.gate j) = true) : 1 ≤ b2GateHits bg j.val := by
  unfold isB2NegOf at hneg
  rcases Bool.or_eq_true_iff.mp hneg with h4 | h6
  · have hl := of_decide_eq_true (Bool.and_eq_true_iff.mp h4).2
    unfold b2GateHits; rw [hl]; simp [wireGateHits]
  · have hr := of_decide_eq_true (Bool.and_eq_true_iff.mp h6).2
    unfold b2GateHits; rw [hr]; simp [wireGateHits]

/-- A proper `B_2` gate is never a unary negation gate. -/
theorem isB2NegOf_eq_false_of_isProper {n b : ℕ} {bg : B2Gate n b} (hp : bg.op.isProper = true)
    (u : ConstWire n b) : isB2NegOf bg u = false := by
  unfold isB2NegOf
  have h4 : bg.op ≠ U2Op.op4_notFst.toB2Op := by intro heq; rw [heq] at hp; cases hp
  have h6 : bg.op ≠ U2Op.op6_notSnd.toB2Op := by intro heq; rw [heq] at hp; cases hp
  simp [h4, h6]

/-- Replacement wire for trivial constant/projection gates `*₁, *₂, *₃, *₅` in `U_2`. -/
@[expose] def trivialU2Repl {n b : ℕ} (ug : U2Gate n b) : Option (ConstWire n b) :=
  match ug.op with
  | .op1_true => some (.const true)
  | .op2_false => some (.const false)
  | .op3_fst => some ug.lhs
  | .op5_snd => some ug.rhs
  | _ => none

/-- Replacement wire for trivial constant/projection gates `*₁, *₂, *₃, *₅` in `B_2`. -/
@[expose] def trivialB2Repl {n b : ℕ} (bg : B2Gate n b) : Option (ConstWire n b) :=
  if bg.op = U2Op.op1_true.toB2Op then some (.const true)
  else if bg.op = U2Op.op2_false.toB2Op then some (.const false)
  else if bg.op = U2Op.op3_fst.toB2Op then some bg.lhs
  else if bg.op = U2Op.op5_snd.toB2Op then some bg.rhs
  else none

/-- A constant-`false` `B_2` gate (`*₂`) has trivial replacement `.const false`. -/
theorem trivialB2Repl_of_false {n b : ℕ} (u w : ConstWire n b) :
    trivialB2Repl ⟨U2Op.op2_false.toB2Op, u, w⟩ = some (.const false) := by
  unfold trivialB2Repl
  have hne : U2Op.op2_false.toB2Op ≠ U2Op.op1_true.toB2Op := by
    intro h; cases u2Op_toB2Op_injective h
  simp [hne]

/-- Soundness of `trivialB2Repl`: replacement wire matches the gate's Boolean evaluation. -/
theorem trivialB2Repl_eval {n b : ℕ} {bg : B2Gate n b} {repl : ConstWire n b}
    (htriv : trivialB2Repl bg = some repl) (x : BitString n) (prev : Fin b → Bool) :
    repl.evalWith x prev = bg.op.eval (bg.lhs.evalWith x prev) (bg.rhs.evalWith x prev) := by
  unfold trivialB2Repl at htriv
  split_ifs at htriv with h1 h2 h3 h5
  · injection htriv with hr; subst hr; rw [h1, U2Op.eval_toB2Op]; rfl
  · injection htriv with hr; subst hr; rw [h2, U2Op.eval_toB2Op]; rfl
  · injection htriv with hr; subst hr; rw [h3, U2Op.eval_toB2Op]; rfl
  · injection htriv with hr; subst hr; rw [h5, U2Op.eval_toB2Op]; rfl

/-- A proper `B_2` gate has no trivial replacement. -/
theorem trivialB2Repl_eq_none_of_isProper {n b : ℕ} {bg : B2Gate n b} (hp : bg.op.isProper = true) :
    trivialB2Repl bg = none := by
  unfold trivialB2Repl
  split_ifs with h1 h2 h3 h5
  · rw [h1] at hp; cases hp
  · rw [h2] at hp; cases hp
  · rw [h3] at hp; cases hp
  · rw [h5] at hp; cases hp
  · rfl

/-- Purely syntactic local gate-elimination step on `U_2` circuits (`04-U2-B2-Simp.tex`). -/
inductive U2Step {n : ℕ} : U2DAG n → U2DAG n → Prop
  /-- Fold a left constant input into a proper `U_2` gate. -/
  | foldProperConstLeft {C : U2DAG n} (g : Fin C.numGates) (b : Bool)
      (hprop : (C.gates g).op.isProper = true)
      (hlhs : (C.gates g).lhs = .const b) :
      U2Step C (relabelU2GateOp C g ((C.gates g).op.foldConstLeft b))
  /-- Fold a right constant input into a proper `U_2` gate. -/
  | foldProperConstRight {C : U2DAG n} (g : Fin C.numGates) (b : Bool)
      (hprop : (C.gates g).op.isProper = true)
      (hrhs : (C.gates g).rhs = .const b) :
      U2Step C (relabelU2GateOp C g ((C.gates g).op.foldConstRight b))
  /-- Eliminate a trivial constant or projection gate (`*₁, *₂, *₃, *₅`). -/
  | elimTrivialGate {C : U2DAG n} (g : Fin C.numGates) (repl : ConstWire n g.val)
      (htriv : trivialU2Repl (C.gates g) = some repl) :
      U2Step C (deleteAndRedirectU2 C g repl)
  /-- Garbage-collect a dead gate of fan-out `0`. -/
  | elimDeadGate {C : U2DAG n} (d : Fin C.numGates) (hdead : u2Fanout C d = 0) :
      U2Step C (deleteAndRedirectU2 C d (.const false))
  /-- Push an internal negation gate (`*₄` or `*₆`) up into all consumers via Table 2. -/
  | pushNegConsumer {C : U2DAG n} (g : Fin C.numGates) (u : ConstWire n g.val)
      (hneg : isU2NegOf (C.gates g) u = true)
      (hcan : canPushNegConsumersU2 C g = true) :
      U2Step C (pushNegConsumersU2 C g u)
  /-- Push a negation gate down into its sole-fanout proper producer via Table 3. -/
  | pushNegProducer {C : U2DAG n} (d g : Fin C.numGates) (hdg : d.val < g.val)
      (hd_prop : (C.gates d).op.isProper = true)
      (hfanout : u2Fanout C d = 1)
      (hneg : isU2NegOf (C.gates g) (.gate ⟨d.val, hdg⟩) = true) :
      U2Step C (pushNegProducerU2 C d g hdg)

/-- Purely syntactic local gate-elimination step on `B_2` circuits (`04-U2-B2-Simp.tex`),
operating genuinely across all 16 operators including `⊕` and `⊙`. -/
inductive B2Step {n : ℕ} : B2DAG n → B2DAG n → Prop
  /-- Fold a left constant input into a proper `B_2` gate. -/
  | foldProperConstLeft {C : B2DAG n} (g : Fin C.numGates) (b : Bool)
      (hprop : (C.gates g).op.isProper = true)
      (hlhs : (C.gates g).lhs = .const b) :
      B2Step C (relabelB2GateOp C g ((C.gates g).op.foldConstLeft b))
  /-- Fold a right constant input into a proper `B_2` gate. -/
  | foldProperConstRight {C : B2DAG n} (g : Fin C.numGates) (b : Bool)
      (hprop : (C.gates g).op.isProper = true)
      (hrhs : (C.gates g).rhs = .const b) :
      B2Step C (relabelB2GateOp C g ((C.gates g).op.foldConstRight b))
  /-- Fold duplicate inputs `op(u, u)` (including `u ⊕ u → 0` and `u ⊙ u → 1`). -/
  | foldProperDup {C : B2DAG n} (g : Fin C.numGates)
      (hprop : (C.gates g).op.isProper = true)
      (hdup : (C.gates g).lhs = (C.gates g).rhs) :
      B2Step C (relabelB2GateOp C g (C.gates g).op.foldDup)
  /-- Fold complementary inputs `op(w, ¬w)`. -/
  | foldProperNegDupRight {C : B2DAG n} (d g : Fin C.numGates) (hdg : d.val < g.val)
      (w : ConstWire n d.val)
      (hprop : (C.gates g).op.isProper = true)
      (hneg : isB2NegOf (C.gates d) w = true)
      (hlhs : (C.gates g).lhs = w.castLE (Nat.le_of_lt hdg))
      (hrhs : (C.gates g).rhs = .gate ⟨d.val, hdg⟩) :
      B2Step C (relabelB2GateOp C g (C.gates g).op.foldNegDupRight)
  /-- Fold complementary inputs `op(¬w, w)`. -/
  | foldProperNegDupLeft {C : B2DAG n} (d g : Fin C.numGates) (hdg : d.val < g.val)
      (w : ConstWire n d.val)
      (hprop : (C.gates g).op.isProper = true)
      (hneg : isB2NegOf (C.gates d) w = true)
      (hlhs : (C.gates g).lhs = .gate ⟨d.val, hdg⟩)
      (hrhs : (C.gates g).rhs = w.castLE (Nat.le_of_lt hdg)) :
      B2Step C (relabelB2GateOp C g (C.gates g).op.foldNegDupLeft)
  /-- Eliminate a trivial constant or projection gate. -/
  | elimTrivialGate {C : B2DAG n} (g : Fin C.numGates) (repl : ConstWire n g.val)
      (htriv : trivialB2Repl (C.gates g) = some repl) :
      B2Step C (deleteAndRedirectB2 C g repl)
  /-- Garbage-collect a dead gate of fan-out `0`. -/
  | elimDeadGate {C : B2DAG n} (d : Fin C.numGates) (hdead : b2Fanout C d = 0) :
      B2Step C (deleteAndRedirectB2 C d (.const false))
  /-- Push an internal negation gate up into all consumers (including `⊕ ↔ ⊙`). -/
  | pushNegConsumer {C : B2DAG n} (g : Fin C.numGates) (u : ConstWire n g.val)
      (hneg : isB2NegOf (C.gates g) u = true)
      (hcan : canPushNegConsumersB2 C g = true) :
      B2Step C (pushNegConsumersB2 C g u)
  /-- Push a negation gate down into its sole-fanout proper producer. -/
  | pushNegProducer {C : B2DAG n} (d g : Fin C.numGates) (hdg : d.val < g.val)
      (hd_prop : (C.gates d).op.isProper = true)
      (hfanout : b2Fanout C d = 1)
      (hneg : isB2NegOf (C.gates g) (.gate ⟨d.val, hdg⟩) = true) :
      B2Step C (pushNegProducerB2 C d g hdg)

/-! ## 5. Lifting `U2Step → B2Step` -/

/-- Extensionality helper for `B2DAG` with equal `numGates`. -/
theorem b2DAG_ext_eq {n N : ℕ} {g₁ g₂ : (g : Fin N) → B2Gate n g.val}
    {o₁ o₂ : ConstWire n N} (hg : ∀ k : Fin N, g₁ k = g₂ k) (ho : o₁ = o₂) :
    B2DAG.mk N g₁ o₁ = B2DAG.mk N g₂ o₂ := by
  have hfg : g₁ = g₂ := funext hg
  subst hfg; subst ho; rfl

/-- Extensionality helper for `U2DAG` with equal `numGates`. -/
theorem u2DAG_ext_eq {n N : ℕ} {g₁ g₂ : (g : Fin N) → U2Gate n g.val}
    {o₁ o₂ : ConstWire n N} (hg : ∀ k : Fin N, g₁ k = g₂ k) (ho : o₁ = o₂) :
    U2DAG.mk N g₁ o₁ = U2DAG.mk N g₂ o₂ := by
  have hfg : g₁ = g₂ := funext hg
  subst hfg; subst ho; rfl

private theorem isU2NegOf_toB2 {n b : ℕ} (ug : U2Gate n b) (u : ConstWire n b) :
    isB2NegOf ⟨ug.op.toB2Op, ug.lhs, ug.rhs⟩ u = isU2NegOf ug u := by
  rcases ug with ⟨op, _l, _r⟩
  simp [isB2NegOf, isU2NegOf, u2Op_toB2Op_injective.eq_iff]

private theorem relabelU2_gate_toB2 {n : ℕ} (C : U2DAG n) (d idx : Fin C.numGates) (op : U2Op) :
    (⟨((relabelU2GateOp C d op).gates idx).op.toB2Op,
      ((relabelU2GateOp C d op).gates idx).lhs,
      ((relabelU2GateOp C d op).gates idx).rhs⟩ : B2Gate n idx.val) =
    (relabelB2GateOp C.toB2DAG ⟨d.val, d.isLt⟩ op.toB2Op).gates ⟨idx.val, idx.isLt⟩ := by
  dsimp only [relabelU2GateOp, relabelB2GateOp, U2DAG.toB2DAG]
  by_cases h : idx = d
  · subst h; simp only [↓reduceDIte]; rfl
  · have h2 : (⟨idx.val, idx.isLt⟩ : Fin C.numGates) ≠ ⟨d.val, d.isLt⟩ := h
    simp only [h, ↓reduceDIte]

private theorem pushNegProducerU2_toB2 {n : ℕ} (C : U2DAG n)
    (d g : Fin C.numGates) (hdg : d.val < g.val) :
    (pushNegProducerU2 C d g hdg).toB2DAG =
      pushNegProducerB2 C.toB2DAG ⟨d.val, d.isLt⟩ ⟨g.val, g.isLt⟩ hdg := by
  refine b2DAG_ext_eq (fun k ↦ ?_) rfl
  let kFin : Fin (C.numGates - 1) := ⟨k.val, k.isLt⟩
  have hgate := relabelU2_gate_toB2 C d (skipFinIdx g kFin) (C.gates d).op.negate
  rw [U2Op.toB2Op_negate] at hgate
  have hop := congrArg B2Gate.op hgate
  have hlhs := congrArg B2Gate.lhs hgate
  have hrhs := congrArg B2Gate.rhs hgate
  dsimp only at hop hlhs hrhs
  exact B2Gate.ext hop
    (congrArg (redirectConstWire (.gate ⟨d.val, hdg⟩)
      (skipFinIdx_shift_lt g kFin) (skipFinIdx_repl_bound g kFin)) hlhs)
    (congrArg (redirectConstWire (.gate ⟨d.val, hdg⟩)
      (skipFinIdx_shift_lt g kFin) (skipFinIdx_repl_bound g kFin)) hrhs)

/-- Every syntactic `U2Step` lifts directly to a syntactic `B2Step` under `U2DAG.toB2DAG`. -/
theorem U2Step.toB2Step {n : ℕ} {C₁ C₂ : U2DAG n} (h : U2Step C₁ C₂) :
    B2Step C₁.toB2DAG C₂.toB2DAG := by
  have hrel_eq : ∀ {C' : U2DAG n} (g : Fin C'.numGates) (op : U2Op),
      (relabelU2GateOp C' g op).toB2DAG =
        relabelB2GateOp C'.toB2DAG ⟨g.val, g.isLt⟩ op.toB2Op := by
    intro C' g op
    dsimp only [U2DAG.toB2DAG, relabelU2GateOp, relabelB2GateOp]
    refine b2DAG_ext_eq (fun k ↦ ?_) rfl
    by_cases hkg : k = g
    · subst hkg; simp only [↓reduceDIte]; rfl
    · simp only [hkg, ↓reduceDIte]
  have hdel_eq : ∀ {C' : U2DAG n} (g : Fin C'.numGates) (repl : ConstWire n g.val),
      (deleteAndRedirectU2 C' g repl).toB2DAG =
        deleteAndRedirectB2 C'.toB2DAG ⟨g.val, g.isLt⟩ repl := by
    intro C' g repl; exact b2DAG_ext_eq (fun _ ↦ rfl) rfl
  cases h with
  | foldProperConstLeft g b hprop hlhs =>
    rw [hrel_eq, U2Op.foldConstLeft_toB2Op]
    have hprop_b2 : (C₁.toB2DAG.gates ⟨g.val, g.isLt⟩).op.isProper = true := by
      dsimp only [U2DAG.toB2DAG]; rw [U2Op.toB2Op_isProper]; exact hprop
    exact B2Step.foldProperConstLeft ⟨g.val, g.isLt⟩ b hprop_b2 hlhs
  | foldProperConstRight g b hprop hrhs =>
    rw [hrel_eq, U2Op.foldConstRight_toB2Op]
    have hprop_b2 : (C₁.toB2DAG.gates ⟨g.val, g.isLt⟩).op.isProper = true := by
      dsimp only [U2DAG.toB2DAG]; rw [U2Op.toB2Op_isProper]; exact hprop
    exact B2Step.foldProperConstRight ⟨g.val, g.isLt⟩ b hprop_b2 hrhs
  | elimTrivialGate g repl htriv =>
    rw [hdel_eq]
    refine B2Step.elimTrivialGate ⟨g.val, g.isLt⟩ repl ?_
    rcases hgate : C₁.gates g with ⟨op_g, lhs_g, rhs_g⟩
    rw [hgate] at htriv
    dsimp only [U2DAG.toB2DAG]
    rw [hgate]
    cases op_g <;>
      simp only [trivialU2Repl, trivialB2Repl, u2Op_toB2Op_injective.eq_iff,
        reduceCtorEq, Option.some.injEq, ↓reduceIte] at htriv ⊢ <;>
      subst htriv <;> rfl
  | elimDeadGate d hdead =>
    rw [hdel_eq]
    exact B2Step.elimDeadGate ⟨d.val, d.isLt⟩ hdead
  | pushNegConsumer g u hneg hcan =>
    let gB : Fin C₁.toB2DAG.numGates := ⟨g.val, g.isLt⟩
    have habs_eq : ∀ {b : ℕ} (ug : U2Gate n b),
        (absorbU2NegForGate g.val ug).map U2Op.toB2Op =
          absorbB2NegForGate g.val ⟨ug.op.toB2Op, ug.lhs, ug.rhs⟩ := by
      intro b ug
      dsimp only [absorbU2NegForGate, absorbB2NegForGate]
      cases ug.lhs.readsGate g.val <;> cases ug.rhs.readsGate g.val
      · rfl
      · exact U2Op.absorbNegRight_toB2Op ug.op
      · exact U2Op.absorbNegLeft_toB2Op ug.op
      · cases ug.op <;> rfl
    have hcan_b2 : canPushNegConsumersB2 C₁.toB2DAG gB = true := by
      unfold canPushNegConsumersU2 at hcan
      unfold canPushNegConsumersB2
      rcases Bool.and_eq_true_iff.mp hcan with ⟨hout_ok, hall_ok⟩
      refine Bool.and_eq_true_iff.mpr ⟨hout_ok, ?_⟩
      rw [List.all_eq_true] at hall_ok ⊢
      intro k _
      have hk_u2 := hall_ok ⟨k.val, k.isLt⟩ (List.mem_finRange _)
      by_cases hgk : g.val < k.val
      · change (if g.val < k.val then _ else true) = true
        simp only [hgk, ↓reduceIte] at hk_u2 ⊢
        have hm := congrArg Option.isSome (habs_eq (C₁.gates ⟨k.val, k.isLt⟩))
        dsimp only [U2DAG.toB2DAG]
        rw [Option.isSome_map] at hm
        exact hm.symm.trans hk_u2
      · change (if g.val < k.val then _ else true) = true
        simp only [hgk, ↓reduceIte]
    have hneg_b2 : isB2NegOf (C₁.toB2DAG.gates gB) u = true := by
      dsimp only [U2DAG.toB2DAG, gB]; rw [isU2NegOf_toB2]; exact hneg
    have hpush_eq : (pushNegConsumersU2 C₁ g u).toB2DAG =
        pushNegConsumersB2 C₁.toB2DAG gB u := by
      refine b2DAG_ext_eq (fun k ↦ ?_) rfl
      dsimp only [U2DAG.toB2DAG, pushNegConsumersU2, pushNegConsumersB2, gB]
      congr 1
      set origIdx := skipFinIdx g k
      by_cases hgo : g.val < origIdx.val
      · simp only [hgo, ↓reduceIte]
        have hm := habs_eq (C₁.gates origIdx)
        cases ha : absorbU2NegForGate g.val (C₁.gates origIdx) with
        | none => rw [ha] at hm; dsimp only [Option.map] at hm; rw [← hm]; rfl
        | some op2 => rw [ha] at hm; dsimp only [Option.map] at hm; rw [← hm]; rfl
      · simp only [hgo, ↓reduceIte]
    rw [hpush_eq]
    exact B2Step.pushNegConsumer gB u hneg_b2 hcan_b2
  | pushNegProducer d g hdg hd_prop hfanout hneg =>
    let dB : Fin C₁.toB2DAG.numGates := ⟨d.val, d.isLt⟩
    let gB : Fin C₁.toB2DAG.numGates := ⟨g.val, g.isLt⟩
    have hneg_b2 : isB2NegOf (C₁.toB2DAG.gates gB) (.gate ⟨dB.val, hdg⟩) = true := by
      dsimp only [U2DAG.toB2DAG, gB, dB]; rw [isU2NegOf_toB2]; exact hneg
    rw [pushNegProducerU2_toB2 C₁ d g hdg]
    have hd_prop_b2 : (C₁.toB2DAG.gates dB).op.isProper = true := by
      dsimp only [U2DAG.toB2DAG, dB]; rw [U2Op.toB2Op_isProper]; exact hd_prop
    exact B2Step.pushNegProducer dB gB hdg hd_prop_b2 hfanout hneg_b2


/-! ## 6. Gate-and-Wire Isomorphism and Formula-Unrolling Bisimilarity -/

/-- Full gate-and-wire isomorphism of `U2DAG`s: a bijection of gate indices preserving opcodes,
left and right input wires, and the output wire. -/
def U2DAGIso {n : ℕ} (C₁ C₂ : U2DAG n) : Prop :=
  ∃ e : Fin C₁.numGates ≃ Fin C₂.numGates,
    (∀ g : Fin C₁.numGates,
      (C₂.gates (e g)).op = (C₁.gates g).op ∧
      ConstWire.mapGate e ((C₁.gates g).lhs.castLE (Nat.le_of_lt g.isLt)) =
        (C₂.gates (e g)).lhs.castLE (Nat.le_of_lt (e g).isLt) ∧
      ConstWire.mapGate e ((C₁.gates g).rhs.castLE (Nat.le_of_lt g.isLt)) =
        (C₂.gates (e g)).rhs.castLE (Nat.le_of_lt (e g).isLt)) ∧
    ConstWire.mapGate e C₁.output = C₂.output

/-- Unfolding lemma for `U2DAGIso`. -/
theorem u2DAGIso_iff {n : ℕ} (C₁ C₂ : U2DAG n) :
    U2DAGIso C₁ C₂ ↔
      ∃ e : Fin C₁.numGates ≃ Fin C₂.numGates,
        (∀ g : Fin C₁.numGates,
          (C₂.gates (e g)).op = (C₁.gates g).op ∧
          ConstWire.mapGate e ((C₁.gates g).lhs.castLE (Nat.le_of_lt g.isLt)) =
            (C₂.gates (e g)).lhs.castLE (Nat.le_of_lt (e g).isLt) ∧
          ConstWire.mapGate e ((C₁.gates g).rhs.castLE (Nat.le_of_lt g.isLt)) =
            (C₂.gates (e g)).rhs.castLE (Nat.le_of_lt (e g).isLt)) ∧
        ConstWire.mapGate e C₁.output = C₂.output := Iff.rfl

/-- Full gate-and-wire isomorphism of `B2DAG`s. -/
def B2DAGIso {n : ℕ} (C₁ C₂ : B2DAG n) : Prop :=
  ∃ e : Fin C₁.numGates ≃ Fin C₂.numGates,
    (∀ g : Fin C₁.numGates,
      (C₂.gates (e g)).op = (C₁.gates g).op ∧
      ConstWire.mapGate e ((C₁.gates g).lhs.castLE (Nat.le_of_lt g.isLt)) =
        (C₂.gates (e g)).lhs.castLE (Nat.le_of_lt (e g).isLt) ∧
      ConstWire.mapGate e ((C₁.gates g).rhs.castLE (Nat.le_of_lt g.isLt)) =
        (C₂.gates (e g)).rhs.castLE (Nat.le_of_lt (e g).isLt)) ∧
    ConstWire.mapGate e C₁.output = C₂.output

/-- Unfolding lemma for `B2DAGIso`. -/
theorem b2DAGIso_iff {n : ℕ} (C₁ C₂ : B2DAG n) :
    B2DAGIso C₁ C₂ ↔
      ∃ e : Fin C₁.numGates ≃ Fin C₂.numGates,
        (∀ g : Fin C₁.numGates,
          (C₂.gates (e g)).op = (C₁.gates g).op ∧
          ConstWire.mapGate e ((C₁.gates g).lhs.castLE (Nat.le_of_lt g.isLt)) =
            (C₂.gates (e g)).lhs.castLE (Nat.le_of_lt (e g).isLt) ∧
          ConstWire.mapGate e ((C₁.gates g).rhs.castLE (Nat.le_of_lt g.isLt)) =
            (C₂.gates (e g)).rhs.castLE (Nat.le_of_lt (e g).isLt)) ∧
        ConstWire.mapGate e C₁.output = C₂.output := Iff.rfl

/-- Every `B2DAGIso` preserves exact Boolean semantics. -/
theorem B2DAGIso.eval_eq {n : ℕ} {C₁ C₂ : B2DAG n} (hiso : B2DAGIso C₁ C₂) :
    C₁.eval = C₂.eval := by
  rcases hiso with ⟨e, hgates, hout⟩
  funext x
  have hgv : ∀ (m : ℕ) (hm : m < C₂.numGates),
      C₂.gateVals x C₂.numGates le_rfl ⟨m, hm⟩ =
        C₁.gateVals x C₁.numGates le_rfl (e.symm ⟨m, hm⟩) := by
    intro m
    refine Nat.strong_induction_on m fun k ih hk ↦ ?_
    set g₁ : Fin C₁.numGates := e.symm ⟨k, hk⟩
    have heg : e g₁ = ⟨k, hk⟩ := e.apply_symm_apply ⟨k, hk⟩
    rcases hgates g₁ with ⟨hop, hlhs, hrhs⟩
    rw [← heg, B2DAG.gateVals_eq C₂ x (e g₁), B2DAG.gateVals_eq C₁ x g₁]
    have hwire : ∀ (w₁ : ConstWire n g₁.val) (w₂ : ConstWire n (e g₁).val),
        ConstWire.mapGate e (w₁.castLE (Nat.le_of_lt g₁.isLt)) =
          w₂.castLE (Nat.le_of_lt (e g₁).isLt) →
        w₂.evalWith x (fun j : Fin (e g₁).val ↦
          C₂.gateVals x C₂.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt (e g₁).isLt⟩) =
        w₁.evalWith x (fun j : Fin g₁.val ↦
          C₁.gateVals x C₁.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt g₁.isLt⟩) := by
      intro w₁ w₂ hweq
      cases w₁ with
      | const c₁ =>
        cases w₂ with
        | const c₂ => injection hweq with hc; subst hc; rfl
        | input _ => cases hweq
        | gate _ => cases hweq
      | input i₁ =>
        cases w₂ with
        | const _ => cases hweq
        | input i₂ => injection hweq with hi; subst hi; rfl
        | gate _ => cases hweq
      | gate j₁ =>
        cases w₂ with
        | const _ => cases hweq
        | input _ => cases hweq
        | gate j₂ =>
          dsimp only [ConstWire.mapGate, ConstWire.castLE] at hweq
          injection hweq with hfeq
          dsimp only [ConstWire.evalWith]
          have hj2_lt_k : j₂.val < k := by
            have := j₂.isLt; have hv : (e g₁).val = k := congrArg Fin.val heg; omega
          rw [ih j₂.val hj2_lt_k (Nat.lt_trans hj2_lt_k hk)]
          congr 1; rw [← hfeq, e.symm_apply_apply]
    rw [hop, hwire _ _ hlhs, hwire _ _ hrhs]
  unfold B2DAG.eval; rw [← hout]
  cases C₁.output with
  | const _ => rfl
  | input _ => rfl
  | gate j₁ =>
    dsimp only [ConstWire.mapGate, ConstWire.evalWith]
    rw [hgv (e j₁).val (e j₁).isLt, e.symm_apply_apply]

/-- Every `U2DAGIso` preserves exact Boolean semantics. -/
theorem U2DAGIso.eval_eq {n : ℕ} {C₁ C₂ : U2DAG n} (hiso : U2DAGIso C₁ C₂) :
    C₁.eval = C₂.eval := by
  rcases hiso with ⟨e, hgates, hout⟩
  have hb2 : B2DAGIso C₁.toB2DAG C₂.toB2DAG := by
    refine ⟨e, fun g ↦ ?_, hout⟩
    rcases hgates g with ⟨hop, hl, hr⟩
    exact ⟨congrArg U2Op.toB2Op hop, hl, hr⟩
  rw [← C₁.eval_toB2DAG, ← C₂.eval_toB2DAG]
  exact hb2.eval_eq

/-- Formula tree unrolling of a `U2DAG`. -/
inductive U2Term (n : ℕ) : Type
  /-- Constant leaf. -/
  | const (b : Bool) : U2Term n
  /-- Primary input leaf. -/
  | input (i : Fin n) : U2Term n
  /-- Binary `U_2` gate node. -/
  | node (op : U2Op) (l r : U2Term n) : U2Term n
  deriving DecidableEq

/-- Formula tree unrolling of a `B2DAG`. -/
inductive B2Term (n : ℕ) : Type
  /-- Constant leaf. -/
  | const (b : Bool) : B2Term n
  /-- Primary input leaf. -/
  | input (i : Fin n) : B2Term n
  /-- Binary `B_2` gate node. -/
  | node (op : B2Op) (l r : B2Term n) : B2Term n
  deriving DecidableEq

/-- Unroll gate `k` of a `U2DAG` into its formula tree `U2Term n`. -/
noncomputable def u2UnrollAt {n : ℕ} (C : U2DAG n) : ℕ → U2Term n :=
  WellFounded.fix Nat.lt_wfRel.wf fun k rec ↦
    if hk : k < C.numGates then
      let wt : ConstWire n k → U2Term n
        | .const b => .const b
        | .input i => .input i
        | .gate j => rec j.val j.isLt
      let g := C.gates ⟨k, hk⟩
      .node g.op (wt g.lhs) (wt g.rhs)
    else .const false

/-- Unroll a `U2DAG` from its output wire. -/
noncomputable def u2Unroll {n : ℕ} (C : U2DAG n) : U2Term n :=
  match C.output with
  | .const b => .const b
  | .input i => .input i
  | .gate j => u2UnrollAt C j.val

/-- Unfolding equation for `u2UnrollAt` at an in-bounds gate `k`. -/
theorem u2UnrollAt_lt {n : ℕ} (C : U2DAG n) {k : ℕ} (hk : k < C.numGates) :
    u2UnrollAt C k =
      let wt : ConstWire n k → U2Term n
        | .const b => .const b
        | .input i => .input i
        | .gate j => u2UnrollAt C j.val
      .node (C.gates ⟨k, hk⟩).op (wt (C.gates ⟨k, hk⟩).lhs) (wt (C.gates ⟨k, hk⟩).rhs) := by
  dsimp only [u2UnrollAt]
  rw [WellFounded.fix_eq Nat.lt_wfRel.wf _ k]
  simp only [hk, ↓reduceDIte]

/-- Bisimilarity (unrolling equivalence) of `U2DAG`s. -/
def U2Bisimilar {n : ℕ} (C₁ C₂ : U2DAG n) : Prop :=
  u2Unroll C₁ = u2Unroll C₂

/-- Unfolding lemma for `U2Bisimilar`. -/
theorem u2Bisimilar_iff {n : ℕ} (C₁ C₂ : U2DAG n) :
    U2Bisimilar C₁ C₂ ↔ u2Unroll C₁ = u2Unroll C₂ := Iff.rfl

/-- Unroll gate `k` of a `B2DAG` into its formula tree `B2Term n`. -/
noncomputable def b2UnrollAt {n : ℕ} (C : B2DAG n) : ℕ → B2Term n :=
  WellFounded.fix Nat.lt_wfRel.wf fun k rec ↦
    if hk : k < C.numGates then
      let wt : ConstWire n k → B2Term n
        | .const b => .const b
        | .input i => .input i
        | .gate j => rec j.val j.isLt
      let g := C.gates ⟨k, hk⟩
      .node g.op (wt g.lhs) (wt g.rhs)
    else .const false

/-- Unroll a `B2DAG` from its output wire. -/
noncomputable def b2Unroll {n : ℕ} (C : B2DAG n) : B2Term n :=
  match C.output with
  | .const b => .const b
  | .input i => .input i
  | .gate j => b2UnrollAt C j.val

/-- Unfolding equation for `b2UnrollAt` at an in-bounds gate `k`. -/
theorem b2UnrollAt_lt {n : ℕ} (C : B2DAG n) {k : ℕ} (hk : k < C.numGates) :
    b2UnrollAt C k =
      let wt : ConstWire n k → B2Term n
        | .const b => .const b
        | .input i => .input i
        | .gate j => b2UnrollAt C j.val
      .node (C.gates ⟨k, hk⟩).op (wt (C.gates ⟨k, hk⟩).lhs) (wt (C.gates ⟨k, hk⟩).rhs) := by
  dsimp only [b2UnrollAt]
  rw [WellFounded.fix_eq Nat.lt_wfRel.wf _ k]
  simp only [hk, ↓reduceDIte]

/-- Bisimilarity (unrolling equivalence) of `B2DAG`s. -/
def B2Bisimilar {n : ℕ} (C₁ C₂ : B2DAG n) : Prop :=
  b2Unroll C₁ = b2Unroll C₂

/-- Unfolding lemma for `B2Bisimilar`. -/
theorem b2Bisimilar_iff {n : ℕ} (C₁ C₂ : B2DAG n) :
    B2Bisimilar C₁ C₂ ↔ b2Unroll C₁ = b2Unroll C₂ := Iff.rfl

/-- Unfolding lemma for `u2Unroll` on a gate output wire. -/
theorem u2Unroll_gate {n : ℕ} (C : U2DAG n) (j : Fin C.numGates) (hout : C.output = .gate j) :
    u2Unroll C = u2UnrollAt C j.val := by
  unfold u2Unroll; rw [hout]

/-- Unfolding lemma for `b2Unroll` on a gate output wire. -/
theorem b2Unroll_gate {n : ℕ} (C : B2DAG n) (j : Fin C.numGates) (hout : C.output = .gate j) :
    b2Unroll C = b2UnrollAt C j.val := by
  unfold b2Unroll; rw [hout]

end Papers.arxiv_2602_17942
