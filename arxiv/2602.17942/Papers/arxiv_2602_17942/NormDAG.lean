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

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Boolean.BinaryCost
public import CslibFrontier.Computability.Circuit.Depth
import Mathlib.Tactic.SplitIfs

/-!
# Normalized Signed-Wire De Morgan DAGs, Garbage Collection, and 3-Gate Elimination

This module implements the constructive normalized circuit representation (`NormDAG`) used for:
1. Simultaneous size and depth equivalence between De Morgan circuits (with free `¬`, `0`, `1`)
   and `U_2` circuits (`lem:demorgan-u2-equivalence`, Appendix B).
2. Constructive single-variable restriction + `R_B` simplification + live-gate garbage collection
   (`restrictNormDAG`, `gcNormDAG`, Algorithm 1 & Section 5).
3. The Schnorr–CDJ 3-gate elimination lemma (`restrictNormDAG_three_gate_elimination`): if gate `0`
   and a later gate `f > 0` in a trim `NormDAG` both read input `x_p`, then fixing `x_p` to the
   absorbing value of `f` either collapses the circuit to `0` gates or eliminates at least `3`
   distinct binary gates.

All compilation theorems target canonical `Cslib.Circuits.Circuit Boolean.signature n 1` with
`Program.cost Boolean.binaryCost` and `Circuit.depthWith Boolean.binaryCost`.
-/

public section

namespace Papers.arxiv_2602_17942

open Cslib Cslib.Circuits

/-! ## 1. Index Compression / Insertion on Bitstrings -/

/-- Compress an index `i ≠ p` in `Fin (m + 1)` into `Fin m`. -/
@[expose] def compressFin {m : ℕ} (p i : Fin (m + 1)) (h : i ≠ p) : Fin m :=
  ⟨if i.val < p.val then i.val else i.val - 1, by
    have hi := i.isLt
    have hp := p.isLt
    have hne : i.val ≠ p.val := fun hv ↦ h (Fin.ext hv)
    split_ifs <;> omega⟩

/-- Value of `compressFin`. -/
theorem compressFin_val {m : ℕ} (p i : Fin (m + 1)) (h : i ≠ p) :
    (compressFin p i h).val = if i.val < p.val then i.val else i.val - 1 := rfl

/-- Expand an index `j : Fin m` into `Fin (m + 1)` skipping `p`. -/
@[expose] def expandFin {m : ℕ} (p : Fin (m + 1)) (j : Fin m) : Fin (m + 1) :=
  ⟨if j.val < p.val then j.val else j.val + 1, by
    have hj := j.isLt; split_ifs <;> omega⟩

/-- `expandFin p` is never equal to `p`. -/
theorem expandFin_ne {m : ℕ} (p : Fin (m + 1)) (j : Fin m) : expandFin p j ≠ p := by
  intro heq
  have hv := congrArg Fin.val heq
  dsimp only [expandFin] at hv
  split_ifs at hv <;> omega

/-- `compressFin p` is a left inverse to `expandFin p`. -/
theorem compressFin_expandFin {m : ℕ} (p : Fin (m + 1)) (j : Fin m) :
    compressFin p (expandFin p j) (expandFin_ne p j) = j := by
  apply Fin.ext
  dsimp only [compressFin, expandFin]
  split_ifs <;> omega

/-- `expandFin p` is a right inverse to `compressFin p`. -/
theorem expandFin_compressFin {m : ℕ} (p i : Fin (m + 1)) (h : i ≠ p) :
    expandFin p (compressFin p i h) = i := by
  apply Fin.ext
  have hne : i.val ≠ p.val := fun hv ↦ h (Fin.ext hv)
  dsimp only [expandFin, compressFin]
  split_ifs <;> omega

/-- Insert bit `b` at coordinate `p` into a bitstring `y : BitString m`. -/
@[expose] def insertBit {m : ℕ} (p : Fin (m + 1)) (b : Bool) (y : BitString m) :
    BitString (m + 1) :=
  fun i ↦ if h : i = p then b else y (compressFin p i h)

/-- Evaluating `insertBit p b y` at `p` yields `b`. -/
theorem insertBit_same {m : ℕ} (p : Fin (m + 1)) (b : Bool) (y : BitString m) :
    insertBit p b y p = b := by
  simp [insertBit]

/-- Evaluating `insertBit p b y` at `i ≠ p` yields `y (compressFin p i h)`. -/
theorem insertBit_ne {m : ℕ} (p i : Fin (m + 1)) (b : Bool) (y : BitString m) (h : i ≠ p) :
    insertBit p b y i = y (compressFin p i h) := by
  simp [insertBit, h]

/-- Evaluating `insertBit p b y` at `expandFin p j` yields `y j`. -/
theorem insertBit_expandFin {m : ℕ} (p : Fin (m + 1)) (b : Bool) (y : BitString m) (j : Fin m) :
    insertBit p b y (expandFin p j) = y j := by
  rw [insertBit_ne p (expandFin p j) b y (expandFin_ne p j), compressFin_expandFin]

/-! ## 2. Normalized Signed-Wire Binary DAGs (`NormDAG`) -/

/-- Non-constant wire reference in a normalized signed-wire binary DAG: either a primary input
`x_i` (`i : Fin n`) or an earlier binary gate `j : Fin bound`. -/
inductive NormRef (n bound : ℕ) : Type
  /-- Primary input `x_i`. -/
  | input (i : Fin n) : NormRef n bound
  /-- Earlier binary gate `j`. -/
  | gate (j : Fin bound) : NormRef n bound
  deriving DecidableEq

/-- Signed wire `(ref, neg)` where `neg = true` represents logical negation `¬ref`. -/
@[ext] structure NormLit (n bound : ℕ) : Type where
  /-- Underlying non-constant source wire. -/
  ref : NormRef n bound
  /-- Polarity flag (`true` = negated). -/
  neg : Bool
  deriving DecidableEq

/-- Output or intermediate normalized value: either a folded Boolean constant or a signed wire. -/
inductive NormVal (n bound : ℕ) : Type
  /-- Folded Boolean constant `0` or `1`. -/
  | constVal (b : Bool) : NormVal n bound
  /-- Signed wire literal. -/
  | lit (l : NormLit n bound) : NormVal n bound
  deriving DecidableEq

/-- Logical negation of a `NormVal` (pushes `¬` into constant/polarity with zero new gates). -/
@[expose] def NormVal.negate {n bound : ℕ} : NormVal n bound → NormVal n bound
  | .constVal b => .constVal (!b)
  | .lit l => .lit ⟨l.ref, !l.neg⟩

/-- Negating a constant value negates the Boolean constant. -/
@[simp] theorem NormVal.negate_constVal {n bound : ℕ} (b : Bool) :
    (NormVal.constVal b : NormVal n bound).negate = .constVal (!b) := rfl

/-- Negating a literal flips its polarity flag. -/
@[simp] theorem NormVal.negate_lit {n bound : ℕ} (l : NormLit n bound) :
    (NormVal.lit l).negate = .lit ⟨l.ref, !l.neg⟩ := rfl

/-- Widen a `NormRef` to a larger gate prefix bound. -/
@[expose] def NormRef.castLE {n a b : ℕ} (h : a ≤ b) : NormRef n a → NormRef n b
  | .input i => .input i
  | .gate j => .gate ⟨j.val, Nat.lt_of_lt_of_le j.isLt h⟩

/-- Casting an input reference leaves it unchanged. -/
@[simp] theorem NormRef.castLE_input {n a b : ℕ} (h : a ≤ b) (i : Fin n) :
    (NormRef.input i : NormRef n a).castLE h = .input i := rfl

/-- Casting a gate reference preserves its index value. -/
@[simp] theorem NormRef.castLE_gate {n a b : ℕ} (h : a ≤ b) (j : Fin a) :
    (NormRef.gate j : NormRef n a).castLE h = .gate ⟨j.val, Nat.lt_of_lt_of_le j.isLt h⟩ := rfl

/-- Widen a `NormLit` to a larger gate prefix bound. -/
@[expose] def NormLit.castLE {n a b : ℕ} (h : a ≤ b) (l : NormLit n a) : NormLit n b :=
  ⟨l.ref.castLE h, l.neg⟩

/-- Casting a `NormLit` casts its underlying reference and preserves polarity. -/
@[simp] theorem NormLit.castLE_mk {n a b : ℕ} (h : a ≤ b) (r : NormRef n a) (neg : Bool) :
    (NormLit.mk r neg).castLE h = ⟨r.castLE h, neg⟩ := rfl

/-- Widen a `NormVal` to a larger gate prefix bound. -/
@[expose] def NormVal.castLE {n a b : ℕ} (h : a ≤ b) : NormVal n a → NormVal n b
  | .constVal c => .constVal c
  | .lit l => .lit (l.castLE h)

/-- Casting a constant value leaves it unchanged. -/
@[simp] theorem NormVal.castLE_constVal {n a b : ℕ} (h : a ≤ b) (c : Bool) :
    (NormVal.constVal c : NormVal n a).castLE h = .constVal c := rfl

/-- Casting a literal value casts the underlying literal. -/
@[simp] theorem NormVal.castLE_lit {n a b : ℕ} (h : a ≤ b) (l : NormLit n a) :
    (NormVal.lit l).castLE h = .lit (l.castLE h) := rfl

/-- Normalized binary `{AND, OR}` gate (`isOr = false` for `AND`, `true` for `OR`) with
guaranteed distinct operand sources `lhs.ref ≠ rhs.ref` (no duplicate/tautology children,
no constants, no double negations). -/
structure NormGate (n bound : ℕ) : Type where
  /-- Operation selector (`false` = `∧`, `true` = `∨`). -/
  isOr : Bool
  /-- Left signed input literal. -/
  lhs : NormLit n bound
  /-- Right signed input literal. -/
  rhs : NormLit n bound
  /-- Operand sources are distinct (idempotence / tautology rules already reduced). -/
  distinct : lhs.ref ≠ rhs.ref

/-- Transport a `NormGate` across an equality of prefix bounds. -/
@[expose] def castNormGateEq {n a b : ℕ} (h : a = b) (g : NormGate n a) : NormGate n b :=
  match b, h with
  | _, rfl => g

/-- Transporting a `NormGate` along `rfl` is the identity. -/
@[simp] theorem castNormGateEq_rfl {n a : ℕ} (g : NormGate n a) : castNormGateEq rfl g = g := rfl

/-- Evaluate a binary `{AND, OR}` flag (`isOr = false` → `∧`, `true` → `∨`). -/
@[expose] def evalBinBool (isOr a b : Bool) : Bool :=
  if isOr then a || b else a && b

/-- `evalBinBool false` is conjunction. -/
@[simp] theorem evalBinBool_false (a b : Bool) : evalBinBool false a b = (a && b) := rfl

/-- `evalBinBool true` is disjunction. -/
@[simp] theorem evalBinBool_true (a b : Bool) : evalBinBool true a b = (a || b) := rfl

/-- Conditional form of `evalBinBool`. -/
theorem evalBinBool_eq_if (isOr a b : Bool) :
    evalBinBool isOr a b = if isOr then a || b else a && b := rfl

/-- Evaluate a `NormRef` given input assignment `x` and earlier gate values `vals`. -/
@[expose] def NormRef.evalWith {n bound : ℕ} (x : BitString n) (vals : Fin bound → Bool) :
    NormRef n bound → Bool
  | .input i => x i
  | .gate j => vals j

/-- Input reference evaluation. -/
@[simp] theorem NormRef.evalWith_input {n bound : ℕ} (x : BitString n) (vals : Fin bound → Bool)
    (i : Fin n) : (NormRef.input i : NormRef n bound).evalWith x vals = x i := rfl

/-- Gate reference evaluation. -/
@[simp] theorem NormRef.evalWith_gate {n bound : ℕ} (x : BitString n) (vals : Fin bound → Bool)
    (j : Fin bound) : (NormRef.gate j : NormRef n bound).evalWith x vals = vals j := rfl

/-- Evaluate a `NormLit` given input assignment `x` and earlier gate values `vals`. -/
@[expose] def NormLit.evalWith {n bound : ℕ} (x : BitString n) (vals : Fin bound → Bool)
    (l : NormLit n bound) : Bool :=
  xor (l.ref.evalWith x vals) l.neg

/-- Literal evaluation equals `xor` of its reference evaluation and polarity. -/
theorem NormLit.evalWith_eq {n bound : ℕ} (x : BitString n) (vals : Fin bound → Bool)
    (l : NormLit n bound) : l.evalWith x vals = xor (l.ref.evalWith x vals) l.neg := rfl

/-- Evaluate a `NormVal` given input assignment `x` and earlier gate values `vals`. -/
@[expose] def NormVal.evalWith {n bound : ℕ} (x : BitString n) (vals : Fin bound → Bool) :
    NormVal n bound → Bool
  | .constVal b => b
  | .lit l => l.evalWith x vals

/-- Constant value evaluation. -/
@[simp] theorem NormVal.evalWith_constVal {n bound : ℕ} (x : BitString n) (vals : Fin bound → Bool)
    (b : Bool) : (NormVal.constVal b : NormVal n bound).evalWith x vals = b := rfl

/-- Literal value evaluation. -/
@[simp] theorem NormVal.evalWith_lit {n bound : ℕ} (x : BitString n) (vals : Fin bound → Bool)
    (l : NormLit n bound) : (NormVal.lit l).evalWith x vals = l.evalWith x vals := rfl

/-- Evaluate a `NormGate` given input assignment `x` and earlier gate values `vals`. -/
@[expose] def NormGate.evalWith {n bound : ℕ} (x : BitString n) (vals : Fin bound → Bool)
    (g : NormGate n bound) : Bool :=
  evalBinBool g.isOr (g.lhs.evalWith x vals) (g.rhs.evalWith x vals)

/-- Gate evaluation equals `evalBinBool` of its operand literal evaluations. -/
theorem NormGate.evalWith_eq {n bound : ℕ} (x : BitString n) (vals : Fin bound → Bool)
    (g : NormGate n bound) :
    g.evalWith x vals = evalBinBool g.isOr (g.lhs.evalWith x vals) (g.rhs.evalWith x vals) := rfl

/-- Depth of a `NormRef` given earlier gate depths `ds` (`0` for primary inputs). -/
@[expose] def NormRef.depthWith {n bound : ℕ} (ds : Fin bound → ℕ) : NormRef n bound → ℕ
  | .input _ => 0
  | .gate j => ds j

/-- Input reference depth is `0`. -/
@[simp] theorem NormRef.depthWith_input {n bound : ℕ} (ds : Fin bound → ℕ) (i : Fin n) :
    (NormRef.input i : NormRef n bound).depthWith ds = 0 := rfl

/-- Gate reference depth is `ds j`. -/
@[simp] theorem NormRef.depthWith_gate {n bound : ℕ} (ds : Fin bound → ℕ) (j : Fin bound) :
    (NormRef.gate j : NormRef n bound).depthWith ds = ds j := rfl

/-- Depth of a `NormVal` given earlier gate depths `ds` (`0` for constants and inputs). -/
@[expose] def NormVal.depthWith {n bound : ℕ} (ds : Fin bound → ℕ) : NormVal n bound → ℕ
  | .constVal _ => 0
  | .lit l => l.ref.depthWith ds

/-- Constant value depth is `0`. -/
@[simp] theorem NormVal.depthWith_constVal {n bound : ℕ} (ds : Fin bound → ℕ) (b : Bool) :
    (NormVal.constVal b : NormVal n bound).depthWith ds = 0 := rfl

/-- Literal value depth equals its reference depth. -/
@[simp] theorem NormVal.depthWith_lit {n bound : ℕ} (ds : Fin bound → ℕ) (l : NormLit n bound) :
    (NormVal.lit l).depthWith ds = l.ref.depthWith ds := rfl

/-- Depth of a `NormGate` given earlier gate depths `ds` (`1 + max (depth lhs) (depth rhs)`). -/
@[expose] def NormGate.depthWith {n bound : ℕ} (ds : Fin bound → ℕ) (g : NormGate n bound) : ℕ :=
  max (g.lhs.ref.depthWith ds) (g.rhs.ref.depthWith ds) + 1

/-- Gate depth equals `max` of operand reference depths plus `1`. -/
theorem NormGate.depthWith_eq {n bound : ℕ} (ds : Fin bound → ℕ) (g : NormGate n bound) :
    g.depthWith ds = max (g.lhs.ref.depthWith ds) (g.rhs.ref.depthWith ds) + 1 := rfl

/-- Normalized signed-wire binary DAG over `n` inputs. -/
structure NormDAG (n : ℕ) : Type where
  /-- Number of binary `{AND, OR}` gates. -/
  numGates : ℕ
  /-- Topologically ordered normalized binary gates. -/
  gates : (g : Fin numGates) → NormGate n g.val
  /-- Circuit output value (constant or signed wire). -/
  output : NormVal n numGates

/-- Total bottom-up evaluation of the first `k ≤ D.numGates` gates of a `NormDAG`. -/
@[expose] def NormDAG.gateVals {n : ℕ} (D : NormDAG n) (x : BitString n) :
    (k : ℕ) → k ≤ D.numGates → Fin k → Bool :=
  Nat.rec
    (fun _ j ↦ j.elim0)
    (fun k ih hk ↦
      let prev : Fin k → Bool := ih (Nat.le_of_succ_le hk)
      fun j ↦
        if hj : j.val < k then
          prev ⟨j.val, hj⟩
        else
          (D.gates ⟨k, hk⟩).evalWith x prev)

/-- Evaluate a `NormDAG` on bitstring `x : BitString n`. -/
@[expose] def NormDAG.eval {n : ℕ} (D : NormDAG n) (x : BitString n) : Bool :=
  D.output.evalWith x (D.gateVals x D.numGates le_rfl)

/-- `NormDAG.eval` evaluates the output wire on `gateVals`. -/
theorem NormDAG.eval_eq_output {n : ℕ} (D : NormDAG n) (x : BitString n) :
    D.eval x = D.output.evalWith x (D.gateVals x D.numGates le_rfl) := rfl

/-- Earlier gate values in `NormDAG.gateVals` at `k + 1` agree with prefix `k`. -/
theorem NormDAG.gateVals_succ_castSucc {n : ℕ} (D : NormDAG n) (x : BitString n) (k : ℕ)
    (hk : k + 1 ≤ D.numGates) (j : Fin k) :
    D.gateVals x (k + 1) hk j.castSucc = D.gateVals x k (Nat.le_of_succ_le hk) j := by
  simp only [NormDAG.gateVals, Fin.val_castSucc, j.isLt, ↓reduceDIte]

/-- Last gate value in `NormDAG.gateVals` at `k + 1`. -/
theorem NormDAG.gateVals_succ_last {n : ℕ} (D : NormDAG n) (x : BitString n) (k : ℕ)
    (hk : k + 1 ≤ D.numGates) :
    D.gateVals x (k + 1) hk (Fin.last k) =
      (D.gates ⟨k, hk⟩).evalWith x (D.gateVals x k (Nat.le_of_succ_le hk)) := by
  simp only [NormDAG.gateVals, Fin.val_last, lt_irrefl, ↓reduceDIte]

/-- Total bottom-up binary depth computation for the first `k ≤ D.numGates` gates. -/
@[expose] def NormDAG.gateDepths {n : ℕ} (D : NormDAG n) :
    (k : ℕ) → k ≤ D.numGates → Fin k → ℕ :=
  Nat.rec
    (fun _ j ↦ j.elim0)
    (fun k ih hk ↦
      let prev : Fin k → ℕ := ih (Nat.le_of_succ_le hk)
      fun j ↦
        if hj : j.val < k then
          prev ⟨j.val, hj⟩
        else
          (D.gates ⟨k, hk⟩).depthWith prev)

/-- Binary gate depth of a `NormDAG` (number of binary gates on the longest path to output). -/
@[expose] def NormDAG.depth {n : ℕ} (D : NormDAG n) : ℕ :=
  D.output.depthWith (D.gateDepths D.numGates le_rfl)

/-- `NormDAG.gateVals` is independent of the prefix length `k > i`. -/
theorem NormDAG.gateVals_irrel {n : ℕ} (D : NormDAG n) (x : BitString n) :
    ∀ {k₁ k₂ : ℕ} (h₁ : k₁ ≤ D.numGates) (h₂ : k₂ ≤ D.numGates)
      (i : ℕ) (hi₁ : i < k₁) (hi₂ : i < k₂),
      D.gateVals x k₁ h₁ ⟨i, hi₁⟩ = D.gateVals x k₂ h₂ ⟨i, hi₂⟩ := by
  have hstep : ∀ (k : ℕ) (hk : k + 1 ≤ D.numGates) (i : ℕ) (hi : i < k),
      D.gateVals x (k + 1) hk ⟨i, Nat.lt_succ_of_lt hi⟩ =
        D.gateVals x k (Nat.le_of_succ_le hk) ⟨i, hi⟩ := by
    intro k hk i hi
    simp only [NormDAG.gateVals, hi, ↓reduceDIte]
  have hle : ∀ {a b : ℕ} (hab : a ≤ b) (ha : a ≤ D.numGates) (hb : b ≤ D.numGates)
      (i : ℕ) (hia : i < a),
      D.gateVals x a ha ⟨i, hia⟩ = D.gateVals x b hb ⟨i, Nat.lt_of_lt_of_le hia hab⟩ := by
    intro a b hab
    induction b with
    | zero =>
      intro ha _ i hia
      have ha0 : a = 0 := by omega
      subst ha0; omega
    | succ b ih =>
      intro ha hb i hia
      by_cases hab' : a ≤ b
      · rw [ih hab' ha (Nat.le_of_succ_le hb) i hia]
        exact (hstep b hb i (Nat.lt_of_lt_of_le hia hab')).symm
      · have heq : a = b + 1 := by omega
        subst heq; rfl
  intro k₁ k₂ h₁ h₂ i hi₁ hi₂
  by_cases hk : k₁ ≤ k₂
  · exact hle hk h₁ h₂ i hi₁
  · exact (hle (by omega : k₂ ≤ k₁) h₂ h₁ i hi₂).symm

/-- Unfolding equation for `NormDAG.gateVals` at any gate `g`. -/
theorem NormDAG.gateVals_eq {n : ℕ} (D : NormDAG n) (x : BitString n)
    (g : Fin D.numGates) :
    D.gateVals x D.numGates le_rfl g =
      (D.gates g).evalWith x (fun j : Fin g.val ↦
        D.gateVals x D.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt g.isLt⟩) := by
  have h1 := NormDAG.gateVals_irrel D x le_rfl g.isLt g.val g.isLt (Nat.lt_succ_self g.val)
  rw [h1]
  simp only [NormDAG.gateVals, lt_irrefl, ↓reduceDIte]
  congr 1
  funext j
  exact NormDAG.gateVals_irrel D x (Nat.le_of_succ_le g.isLt) le_rfl j.val j.isLt
    (Nat.lt_trans j.isLt g.isLt)

/-- `NormDAG.gateDepths` is independent of the prefix length `k > i`. -/
theorem NormDAG.gateDepths_irrel {n : ℕ} (D : NormDAG n) :
    ∀ {k₁ k₂ : ℕ} (h₁ : k₁ ≤ D.numGates) (h₂ : k₂ ≤ D.numGates)
      (i : ℕ) (hi₁ : i < k₁) (hi₂ : i < k₂),
      D.gateDepths k₁ h₁ ⟨i, hi₁⟩ = D.gateDepths k₂ h₂ ⟨i, hi₂⟩ := by
  have hstep : ∀ (k : ℕ) (hk : k + 1 ≤ D.numGates) (i : ℕ) (hi : i < k),
      D.gateDepths (k + 1) hk ⟨i, Nat.lt_succ_of_lt hi⟩ =
        D.gateDepths k (Nat.le_of_succ_le hk) ⟨i, hi⟩ := by
    intro k hk i hi
    simp only [NormDAG.gateDepths, hi, ↓reduceDIte]
  have hle : ∀ {a b : ℕ} (hab : a ≤ b) (ha : a ≤ D.numGates) (hb : b ≤ D.numGates)
      (i : ℕ) (hia : i < a),
      D.gateDepths a ha ⟨i, hia⟩ = D.gateDepths b hb ⟨i, Nat.lt_of_lt_of_le hia hab⟩ := by
    intro a b hab
    induction b with
    | zero =>
      intro ha _ i hia
      have ha0 : a = 0 := by omega
      subst ha0; omega
    | succ b ih =>
      intro ha hb i hia
      by_cases hab' : a ≤ b
      · rw [ih hab' ha (Nat.le_of_succ_le hb) i hia]
        exact (hstep b hb i (Nat.lt_of_lt_of_le hia hab')).symm
      · have heq : a = b + 1 := by omega
        subst heq; rfl
  intro k₁ k₂ h₁ h₂ i hi₁ hi₂
  by_cases hk : k₁ ≤ k₂
  · exact hle hk h₁ h₂ i hi₁
  · exact (hle (by omega : k₂ ≤ k₁) h₂ h₁ i hi₂).symm

/-- Unfolding equation for `NormDAG.gateDepths` at any gate `g`. -/
theorem NormDAG.gateDepths_eq {n : ℕ} (D : NormDAG n) (g : Fin D.numGates) :
    D.gateDepths D.numGates le_rfl g =
      (D.gates g).depthWith (fun j : Fin g.val ↦
        D.gateDepths D.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt g.isLt⟩) := by
  have h1 := NormDAG.gateDepths_irrel D le_rfl g.isLt g.val g.isLt (Nat.lt_succ_self g.val)
  rw [h1]
  simp only [NormDAG.gateDepths, lt_irrefl, ↓reduceDIte]
  congr 1
  funext j
  exact NormDAG.gateDepths_irrel D (Nat.le_of_succ_le g.isLt) le_rfl j.val j.isLt
    (Nat.lt_trans j.isLt g.isLt)

/-- Negating a `NormVal` negates its Boolean evaluation. -/
theorem NormVal.evalWith_negate {n bound : ℕ} (x : BitString n) (vals : Fin bound → Bool)
    (v : NormVal n bound) :
    v.negate.evalWith x vals = !(v.evalWith x vals) := by
  cases v with
  | constVal b => cases b <;> rfl
  | lit l =>
    rcases l with ⟨r, neg⟩
    cases hr : r.evalWith x vals <;> cases neg <;>
      simp [NormVal.negate, NormVal.evalWith, NormLit.evalWith, hr]

/-- Negating a `NormVal` preserves its depth. -/
theorem NormVal.depthWith_negate {n bound : ℕ} (ds : Fin bound → ℕ) (v : NormVal n bound) :
    v.negate.depthWith ds = v.depthWith ds := by
  cases v <;> rfl

/-! ## 3. Incremental `R_B` Smart Binary Gate Builder & `Cslib` Circuit Compiler -/

/-- Partial list of topologically ordered normalized gates (without output wire). -/
structure DAGPrefix (n : ℕ) : Type where
  /-- Current number of emitted binary gates. -/
  numGates : ℕ
  /-- Gate definitions indexed by topological order. -/
  gates : (g : Fin numGates) → NormGate n g.val

/-- Attach an output value to a `DAGPrefix` to form a `NormDAG`. -/
@[expose] def DAGPrefix.toNormDAG {n : ℕ} (P : DAGPrefix n) (out : NormVal n P.numGates) :
    NormDAG n :=
  ⟨P.numGates, P.gates, out⟩

/-- Gate count of `P.toNormDAG out`. -/
@[simp] theorem DAGPrefix.toNormDAG_numGates {n : ℕ} (P : DAGPrefix n)
    (out : NormVal n P.numGates) : (P.toNormDAG out).numGates = P.numGates := rfl

/-- Gates of `P.toNormDAG out`. -/
@[simp] theorem DAGPrefix.toNormDAG_gates {n : ℕ} (P : DAGPrefix n) (out : NormVal n P.numGates) :
    (P.toNormDAG out).gates = P.gates := rfl

/-- Output of `P.toNormDAG out`. -/
@[simp] theorem DAGPrefix.toNormDAG_output {n : ℕ} (P : DAGPrefix n) (out : NormVal n P.numGates) :
    (P.toNormDAG out).output = out := rfl

/-- Gate values of a `DAGPrefix` on input `x`. -/
@[expose] def DAGPrefix.gateVals {n : ℕ} (P : DAGPrefix n) (x : BitString n) :
    Fin P.numGates → Bool :=
  (P.toNormDAG (.constVal false)).gateVals x P.numGates le_rfl

/-- Gate depths of a `DAGPrefix`. -/
@[expose] def DAGPrefix.gateDepths {n : ℕ} (P : DAGPrefix n) : Fin P.numGates → ℕ :=
  (P.toNormDAG (.constVal false)).gateDepths P.numGates le_rfl

/-- Append one new normalized binary gate to a `DAGPrefix`. -/
@[expose] def DAGPrefix.appendGate {n : ℕ} (P : DAGPrefix n) (ng : NormGate n P.numGates) :
    DAGPrefix n where
  numGates := P.numGates + 1
  gates := fun g ↦
    if hg : g.val < P.numGates then
      P.gates ⟨g.val, hg⟩
    else
      castNormGateEq (by omega : P.numGates = g.val) ng

/-- Gate count of `P.appendGate ng`. -/
@[simp] theorem DAGPrefix.appendGate_numGates {n : ℕ} (P : DAGPrefix n)
    (ng : NormGate n P.numGates) : (P.appendGate ng).numGates = P.numGates + 1 := rfl

/-- Earlier gate lookup in `P.appendGate ng`. -/
theorem DAGPrefix.appendGate_gates_lt {n : ℕ} (P : DAGPrefix n) (ng : NormGate n P.numGates)
    {gv : ℕ} (h : gv < P.numGates) :
    (P.appendGate ng).gates ⟨gv, Nat.lt_succ_of_lt h⟩ = P.gates ⟨gv, h⟩ := by
  dsimp only [DAGPrefix.appendGate]; simp only [h, ↓reduceDIte]

/-- Last gate lookup in `P.appendGate ng`. -/
theorem DAGPrefix.appendGate_gates_last {n : ℕ} (P : DAGPrefix n) (ng : NormGate n P.numGates) :
    (P.appendGate ng).gates ⟨P.numGates, Nat.lt_succ_self _⟩ = ng := by
  dsimp only [DAGPrefix.appendGate]; simp only [lt_irrefl, ↓reduceDIte, castNormGateEq_rfl]

/-- Appending a gate preserves the values of all earlier gates. -/
theorem DAGPrefix.gateVals_append_old {n : ℕ} (P : DAGPrefix n) (ng : NormGate n P.numGates)
    (x : BitString n) (j : Fin P.numGates) :
    (P.appendGate ng).gateVals x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = P.gateVals x j := by
  have hind : ∀ (m : ℕ) (hm : m < P.numGates),
      (P.appendGate ng).gateVals x ⟨m, Nat.lt_succ_of_lt hm⟩ = P.gateVals x ⟨m, hm⟩ := by
    intro m
    refine Nat.strong_induction_on m fun k ih hk ↦ ?_
    let D₁ := (P.appendGate ng).toNormDAG (.constVal false)
    let D₀ := P.toNormDAG (.constVal false)
    change D₁.gateVals x D₁.numGates le_rfl ⟨k, Nat.lt_succ_of_lt hk⟩ =
      D₀.gateVals x D₀.numGates le_rfl ⟨k, hk⟩
    rw [NormDAG.gateVals_eq D₁, NormDAG.gateVals_eq D₀]
    have hg : D₁.gates ⟨k, Nat.lt_succ_of_lt hk⟩ = D₀.gates ⟨k, hk⟩ := by
      simp only [D₁, D₀, DAGPrefix.toNormDAG, DAGPrefix.appendGate, hk, ↓reduceDIte]
    rw [hg]
    congr 1
    funext i
    exact ih i.val i.isLt (Nat.lt_trans i.isLt hk)
  exact hind j.val j.isLt

/-- Value of the newly appended gate equals `ng.evalWith x (P.gateVals x)`. -/
theorem DAGPrefix.gateVals_append_last {n : ℕ} (P : DAGPrefix n) (ng : NormGate n P.numGates)
    (x : BitString n) :
    (P.appendGate ng).gateVals x ⟨P.numGates, Nat.lt_succ_self _⟩ =
      ng.evalWith x (P.gateVals x) := by
  let D₁ := (P.appendGate ng).toNormDAG (.constVal false)
  change D₁.gateVals x D₁.numGates le_rfl ⟨P.numGates, Nat.lt_succ_self _⟩ =
    ng.evalWith x (P.gateVals x)
  rw [NormDAG.gateVals_eq D₁]
  have hg : D₁.gates ⟨P.numGates, Nat.lt_succ_self _⟩ = ng := by
    simp only [D₁, DAGPrefix.toNormDAG, DAGPrefix.appendGate, lt_irrefl, ↓reduceDIte,
      castNormGateEq]
  rw [hg]
  congr 1
  funext j
  exact DAGPrefix.gateVals_append_old P ng x j

/-- Appending a gate preserves the depths of all earlier gates. -/
theorem DAGPrefix.gateDepths_append_old {n : ℕ} (P : DAGPrefix n) (ng : NormGate n P.numGates)
    (j : Fin P.numGates) :
    (P.appendGate ng).gateDepths ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = P.gateDepths j := by
  have hind : ∀ (m : ℕ) (hm : m < P.numGates),
      (P.appendGate ng).gateDepths ⟨m, Nat.lt_succ_of_lt hm⟩ = P.gateDepths ⟨m, hm⟩ := by
    intro m
    refine Nat.strong_induction_on m fun k ih hk ↦ ?_
    let D₁ := (P.appendGate ng).toNormDAG (.constVal false)
    let D₀ := P.toNormDAG (.constVal false)
    change D₁.gateDepths D₁.numGates le_rfl ⟨k, Nat.lt_succ_of_lt hk⟩ =
      D₀.gateDepths D₀.numGates le_rfl ⟨k, hk⟩
    rw [NormDAG.gateDepths_eq D₁, NormDAG.gateDepths_eq D₀]
    have hg : D₁.gates ⟨k, Nat.lt_succ_of_lt hk⟩ = D₀.gates ⟨k, hk⟩ := by
      simp only [D₁, D₀, DAGPrefix.toNormDAG, DAGPrefix.appendGate, hk, ↓reduceDIte]
    rw [hg]
    congr 1
    funext i
    exact ih i.val i.isLt (Nat.lt_trans i.isLt hk)
  exact hind j.val j.isLt

/-- Depth of the newly appended gate equals `ng.depthWith P.gateDepths`. -/
theorem DAGPrefix.gateDepths_append_last {n : ℕ} (P : DAGPrefix n) (ng : NormGate n P.numGates) :
    (P.appendGate ng).gateDepths ⟨P.numGates, Nat.lt_succ_self _⟩ =
      ng.depthWith P.gateDepths := by
  let D₁ := (P.appendGate ng).toNormDAG (.constVal false)
  change D₁.gateDepths D₁.numGates le_rfl ⟨P.numGates, Nat.lt_succ_self _⟩ =
    ng.depthWith P.gateDepths
  rw [NormDAG.gateDepths_eq D₁]
  have hg : D₁.gates ⟨P.numGates, Nat.lt_succ_self _⟩ = ng := by
    simp only [D₁, DAGPrefix.toNormDAG, DAGPrefix.appendGate, lt_irrefl, ↓reduceDIte,
      castNormGateEq]
  rw [hg]
  congr 1
  funext j
  exact DAGPrefix.gateDepths_append_old P ng j

/-- Output bundle of applying the `R_B` rules at a single binary `{AND, OR}` node. -/
structure SmartBinOut (n : ℕ) : Type where
  /-- Updated gate prefix. -/
  pref : DAGPrefix n
  /-- Resulting normalized value. -/
  val : NormVal n pref.numGates
  /-- Whether a fresh binary gate was emitted (`true`) or reduced away (`false`). -/
  emitted : Bool

/-- Constructive `R_B` binary-gate builder: applies Fixing, Passing, Idempotence, and
Tautology/Contradiction on the fly, emitting a binary gate only when `u, v` are non-constant
literals on distinct references. -/
@[expose] def smartBin {n : ℕ} (P : DAGPrefix n) (isOr : Bool)
    (u v : NormVal n P.numGates) : SmartBinOut n :=
  match u with
  | .constVal b =>
    if b = isOr then ⟨P, .constVal isOr, false⟩
    else ⟨P, v, false⟩
  | .lit lu =>
    match v with
    | .constVal b =>
      if b = isOr then ⟨P, .constVal isOr, false⟩
      else ⟨P, .lit lu, false⟩
    | .lit lv =>
      if h : lu.ref = lv.ref then
        if lu.neg = lv.neg then ⟨P, .lit lu, false⟩
        else ⟨P, .constVal isOr, false⟩
      else
        let P' := P.appendGate ⟨isOr, lu, lv, h⟩
        ⟨P', .lit ⟨.gate ⟨P.numGates, Nat.lt_succ_self _⟩, false⟩, true⟩

/-- `smartBin` on a left constant operand. -/
theorem smartBin_const_left {n : ℕ} (P : DAGPrefix n) (isOr b : Bool) (v : NormVal n P.numGates) :
    smartBin P isOr (.constVal b) v =
      if b = isOr then ⟨P, .constVal isOr, false⟩ else ⟨P, v, false⟩ := rfl

/-- `smartBin` on a literal and a right constant operand. -/
theorem smartBin_lit_const {n : ℕ} (P : DAGPrefix n) (isOr b : Bool) (lu : NormLit n P.numGates) :
    smartBin P isOr (.lit lu) (.constVal b) =
      if b = isOr then ⟨P, .constVal isOr, false⟩ else ⟨P, .lit lu, false⟩ := rfl

/-- `smartBin` on two literals sharing the same underlying reference. -/
theorem smartBin_same_ref {n : ℕ} (P : DAGPrefix n) (isOr : Bool)
    (r : NormRef n P.numGates) (n1 n2 : Bool) :
    smartBin P isOr (.lit ⟨r, n1⟩) (.lit ⟨r, n2⟩) =
      if n1 = n2 then ⟨P, .lit ⟨r, n1⟩, false⟩ else ⟨P, .constVal isOr, false⟩ := by
  simp only [smartBin, ↓reduceDIte]

/-- `smartBin` on two literals with distinct underlying references. -/
theorem smartBin_diff_ref {n : ℕ} (P : DAGPrefix n) (isOr : Bool)
    (lu lv : NormLit n P.numGates) (h : lu.ref ≠ lv.ref) :
    smartBin P isOr (.lit lu) (.lit lv) =
      ⟨P.appendGate ⟨isOr, lu, lv, h⟩,
       .lit ⟨.gate ⟨P.numGates, Nat.lt_succ_self _⟩, false⟩, true⟩ := by
  simp only [smartBin, h, ↓reduceDIte]

private theorem smartBin_prefix_cases {n : ℕ} (P : DAGPrefix n) (isOr : Bool)
    (u v : NormVal n P.numGates) :
    ((smartBin P isOr u v).pref = P ∧ (smartBin P isOr u v).emitted = false) ∨
    ∃ (lu lv : NormLit n P.numGates) (h : lu.ref ≠ lv.ref),
      smartBin P isOr u v =
        ⟨P.appendGate ⟨isOr, lu, lv, h⟩,
         .lit ⟨.gate ⟨P.numGates, Nat.lt_succ_self _⟩, false⟩, true⟩ := by
  cases u with
  | constVal b => left; cases b <;> cases isOr <;> exact ⟨rfl, rfl⟩
  | lit lu =>
    cases v with
    | constVal b => left; cases b <;> cases isOr <;> exact ⟨rfl, rfl⟩
    | lit lv =>
      rcases lu with ⟨ru, negu⟩; rcases lv with ⟨rv, negv⟩
      by_cases h : ru = rv
      · left; subst h; rw [smartBin_same_ref]; cases negu <;> cases negv <;> exact ⟨rfl, rfl⟩
      · right; exact ⟨⟨ru, negu⟩, ⟨rv, negv⟩, h, smartBin_diff_ref P isOr ⟨ru, negu⟩ ⟨rv, negv⟩ h⟩

/-- Gate-count transition for `smartBin`. -/
theorem smartBin_numGates {n : ℕ} (P : DAGPrefix n) (isOr : Bool)
    (u v : NormVal n P.numGates) :
    (smartBin P isOr u v).pref.numGates =
      P.numGates + (if (smartBin P isOr u v).emitted then 1 else 0) := by
  rcases smartBin_prefix_cases P isOr u v with ⟨hp, hem⟩ | ⟨lu, lv, h, heq⟩
  · rw [hp, hem]; rfl
  · rw [heq]; rfl

/-- `smartBin` preserves the values of all previously emitted gates. -/
theorem smartBin_old_gateVals {n : ℕ} (P : DAGPrefix n) (isOr : Bool)
    (u v : NormVal n P.numGates) (x : BitString n) (j : Fin P.numGates)
    (h_le : P.numGates ≤ (smartBin P isOr u v).pref.numGates) :
    (smartBin P isOr u v).pref.gateVals x ⟨j.val, Nat.lt_of_lt_of_le j.isLt h_le⟩ =
      P.gateVals x j := by
  rcases smartBin_prefix_cases P isOr u v with ⟨hp, _⟩ | ⟨lu, lv, h, heq⟩
  · revert h_le; rw [hp]; intro _; rfl
  · revert h_le; rw [heq]; intro _; exact DAGPrefix.gateVals_append_old P ⟨isOr, lu, lv, h⟩ x j

/-- `smartBin` preserves the depths of all previously emitted gates. -/
theorem smartBin_old_gateDepths {n : ℕ} (P : DAGPrefix n) (isOr : Bool)
    (u v : NormVal n P.numGates) (j : Fin P.numGates)
    (h_le : P.numGates ≤ (smartBin P isOr u v).pref.numGates) :
    (smartBin P isOr u v).pref.gateDepths ⟨j.val, Nat.lt_of_lt_of_le j.isLt h_le⟩ =
      P.gateDepths j := by
  rcases smartBin_prefix_cases P isOr u v with ⟨hp, _⟩ | ⟨lu, lv, h, heq⟩
  · revert h_le; rw [hp]; intro _; rfl
  · revert h_le; rw [heq]; intro _; exact DAGPrefix.gateDepths_append_old P ⟨isOr, lu, lv, h⟩ j

/-- Semantic soundness of `smartBin`. -/
theorem smartBin_eval {n : ℕ} (P : DAGPrefix n) (isOr : Bool)
    (u v : NormVal n P.numGates) (x : BitString n) :
    (smartBin P isOr u v).val.evalWith x ((smartBin P isOr u v).pref.gateVals x) =
      evalBinBool isOr (u.evalWith x (P.gateVals x)) (v.evalWith x (P.gateVals x)) := by
  cases u with
  | constVal b =>
    cases isOr <;> cases b <;> simp [smartBin, evalBinBool, NormVal.evalWith]
  | lit lu =>
    cases v with
    | constVal b =>
      cases isOr <;> cases b <;> simp [smartBin, evalBinBool, NormVal.evalWith]
    | lit lv =>
      rcases lu with ⟨ru, negu⟩
      rcases lv with ⟨rv, negv⟩
      by_cases h : ru = rv
      · subst h
        rw [smartBin_same_ref]
        cases isOr <;> cases negu <;> cases negv <;>
          simp [NormVal.evalWith, NormLit.evalWith, evalBinBool]
      · rw [smartBin_diff_ref P isOr ⟨ru, negu⟩ ⟨rv, negv⟩ h]
        simp only [NormVal.evalWith, NormLit.evalWith, NormRef.evalWith, Bool.xor_false]
        exact DAGPrefix.gateVals_append_last P ⟨isOr, ⟨ru, negu⟩, ⟨rv, negv⟩, h⟩ x

/-- Depth bound for `smartBin`: at most `max (depth u) (depth v) + 1`. -/
theorem smartBin_depth_le {n : ℕ} (P : DAGPrefix n) (isOr : Bool)
    (u v : NormVal n P.numGates) :
    (smartBin P isOr u v).val.depthWith (smartBin P isOr u v).pref.gateDepths ≤
      max (u.depthWith P.gateDepths) (v.depthWith P.gateDepths) + 1 := by
  cases u with
  | constVal b =>
    cases isOr <;> cases b
    · exact Nat.zero_le _
    · exact Nat.le_succ_of_le (le_max_right _ _)
    · exact Nat.le_succ_of_le (le_max_right _ _)
    · exact Nat.zero_le _
  | lit lu =>
    cases v with
    | constVal b =>
      cases isOr <;> cases b
      · exact Nat.zero_le _
      · exact Nat.le_succ_of_le (le_max_left _ _)
      · exact Nat.le_succ_of_le (le_max_left _ _)
      · exact Nat.zero_le _
    | lit lv =>
      rcases lu with ⟨ru, negu⟩
      rcases lv with ⟨rv, negv⟩
      by_cases h : ru = rv
      · subst h
        rw [smartBin_same_ref]
        cases negu <;> cases negv
        · exact Nat.le_succ_of_le (le_max_left _ _)
        · exact Nat.zero_le _
        · exact Nat.zero_le _
        · exact Nat.le_succ_of_le (le_max_left _ _)
      · rw [smartBin_diff_ref P isOr ⟨ru, negu⟩ ⟨rv, negv⟩ h]
        simp only [NormVal.depthWith, NormRef.depthWith, DAGPrefix.gateDepths_append_last,
          NormGate.depthWith, le_refl]

/-- Left constant operand never emits a new binary gate. -/
theorem smartBin_const_left_not_emitted {n : ℕ} (P : DAGPrefix n) (isOr b : Bool)
    (v : NormVal n P.numGates) :
    (smartBin P isOr (.constVal b) v).emitted = false := by
  cases isOr <;> cases b <;> rfl

/-- Right constant operand never emits a new binary gate. -/
theorem smartBin_const_right_not_emitted {n : ℕ} (P : DAGPrefix n) (isOr b : Bool)
    (u : NormVal n P.numGates) :
    (smartBin P isOr u (.constVal b)).emitted = false := by
  cases u with
  | constVal c => cases isOr <;> cases c <;> rfl
  | lit _ => cases isOr <;> cases b <;> rfl

/-- Absorbing constant on the left yields `.constVal isOr`. -/
theorem smartBin_absorb_left {n : ℕ} (P : DAGPrefix n) (isOr : Bool)
    (v : NormVal n P.numGates) :
    (smartBin P isOr (.constVal isOr) v).val = .constVal isOr := by
  cases isOr <;> rfl

/-- Absorbing constant on the right yields `.constVal isOr`. -/
theorem smartBin_absorb_right {n : ℕ} (P : DAGPrefix n) (isOr : Bool)
    (u : NormVal n P.numGates) :
    (smartBin P isOr u (.constVal isOr)).val = .constVal isOr := by
  cases u with
  | constVal c => cases isOr <;> cases c <;> rfl
  | lit _ => cases isOr <;> rfl

/-- Accumulator for bottom-up compilation of a `Cslib` De Morgan program into a `NormDAG`. -/
structure CompileAcc (n k : ℕ) : Type where
  /-- Current emitted binary-gate prefix. -/
  pref : DAGPrefix n
  /-- Mapping from original gate indices `< k` to normalized values. -/
  wireMap : Fin k → NormVal n pref.numGates

/-- Map a `Cslib.Circuits.Wire` through a compilation accumulator. -/
@[expose] def mapCslibWire {n k : ℕ} (st : CompileAcc n k) :
    Wire n k → NormVal n st.pref.numGates
  | .input i => .lit ⟨.input i, false⟩
  | .gate j => st.wireMap j

/-- Mapping an input wire through `mapCslibWire`. -/
@[simp] theorem mapCslibWire_input {n k : ℕ} (st : CompileAcc n k) (i : Fin n) :
    mapCslibWire st (.input i) = .lit ⟨.input i, false⟩ := rfl

/-- Mapping a gate wire through `mapCslibWire`. -/
@[simp] theorem mapCslibWire_gate {n k : ℕ} (st : CompileAcc n k) (j : Fin k) :
    mapCslibWire st (.gate j) = st.wireMap j := rfl

/-- Compile a single `Cslib` De Morgan gate line into `CompileAcc`. -/
@[expose] def compileLine {n k : ℕ} (st : CompileAcc n k) (line : Line Boolean.signature n k) :
    CompileAcc n (k + 1) :=
  match line with
  | ⟨.const b, _⟩ =>
    { pref := st.pref
      wireMap := Fin.lastCases (.constVal b) st.wireMap }
  | ⟨.not, w⟩ =>
    let v := (mapCslibWire st (w 0)).negate
    { pref := st.pref
      wireMap := Fin.lastCases v st.wireMap }
  | ⟨.and, w⟩ =>
    let sb := smartBin st.pref false (mapCslibWire st (w 0)) (mapCslibWire st (w 1))
    have hle : st.pref.numGates ≤ sb.pref.numGates := by
      rw [smartBin_numGates]; omega
    { pref := sb.pref
      wireMap := Fin.lastCases sb.val (fun j ↦ (st.wireMap j).castLE hle) }
  | ⟨.or, w⟩ =>
    let sb := smartBin st.pref true (mapCslibWire st (w 0)) (mapCslibWire st (w 1))
    have hle : st.pref.numGates ≤ sb.pref.numGates := by
      rw [smartBin_numGates]; omega
    { pref := sb.pref
      wireMap := Fin.lastCases sb.val (fun j ↦ (st.wireMap j).castLE hle) }

/-- Compiling a constant gate line. -/
theorem compileLine_const {n k : ℕ} (st : CompileAcc n k) (b : Bool) (w : Fin 0 → Wire n k) :
    compileLine st ⟨.const b, w⟩ =
      { pref := st.pref, wireMap := Fin.lastCases (.constVal b) st.wireMap } := rfl

/-- Compiling a negation gate line. -/
theorem compileLine_not {n k : ℕ} (st : CompileAcc n k) (w : Fin 1 → Wire n k) :
    compileLine st ⟨.not, w⟩ =
      { pref := st.pref, wireMap := Fin.lastCases (mapCslibWire st (w 0)).negate st.wireMap } := rfl

/-- Compiling an `AND` gate line. -/
theorem compileLine_and {n k : ℕ} (st : CompileAcc n k) (w : Fin 2 → Wire n k) :
    let sb := smartBin st.pref false (mapCslibWire st (w 0)) (mapCslibWire st (w 1))
    (compileLine st ⟨.and, w⟩).pref = sb.pref ∧
    (∀ j : Fin k, ∃ hle, (compileLine st ⟨.and, w⟩).wireMap j.castSucc =
      (st.wireMap j).castLE hle) ∧
    (compileLine st ⟨.and, w⟩).wireMap (Fin.last k) = sb.val :=
  ⟨rfl, fun j ↦ ⟨by dsimp only [compileLine]; rw [smartBin_numGates]; omega,
    by dsimp only [compileLine]; exact Fin.lastCases_castSucc j⟩,
    by dsimp only [compileLine]; exact Fin.lastCases_last⟩

/-- Compiling an `OR` gate line. -/
theorem compileLine_or {n k : ℕ} (st : CompileAcc n k) (w : Fin 2 → Wire n k) :
    let sb := smartBin st.pref true (mapCslibWire st (w 0)) (mapCslibWire st (w 1))
    (compileLine st ⟨.or, w⟩).pref = sb.pref ∧
    (∀ j : Fin k, ∃ hle, (compileLine st ⟨.or, w⟩).wireMap j.castSucc =
      (st.wireMap j).castLE hle) ∧
    (compileLine st ⟨.or, w⟩).wireMap (Fin.last k) = sb.val :=
  ⟨rfl, fun j ↦ ⟨by dsimp only [compileLine]; rw [smartBin_numGates]; omega,
    by dsimp only [compileLine]; exact Fin.lastCases_castSucc j⟩,
    by dsimp only [compileLine]; exact Fin.lastCases_last⟩

/-- Compile an entire `Cslib` De Morgan `Program` bottom-up into a `CompileAcc`. -/
@[expose] def compileProgram {n : ℕ} :
    ∀ {g : ℕ}, Program Boolean.signature n g → CompileAcc n g
  | _, .empty => { pref := ⟨0, fun j ↦ j.elim0⟩, wireMap := fun j ↦ j.elim0 }
  | _, .gate p line => compileLine (compileProgram p) line

/-- Compiling a gate-extended program applies `compileLine`. -/
@[simp] theorem compileProgram_gate {n g : ℕ} (p : Program Boolean.signature n g)
    (line : Line Boolean.signature n g) :
    compileProgram (p.gate line) = compileLine (compileProgram p) line := rfl

/-- Compile a canonical single-output `Cslib` De Morgan circuit `C` in one bottom-up pass into a
`NormDAG n` with `≤ C.program.cost Boolean.binaryCost` binary gates, binary depth
`≤ C.depthWith Boolean.binaryCost`, and identical semantics. -/
@[expose] def compileCircuitToNormDAG {n : ℕ} (C : Circuit Boolean.signature n 1) : NormDAG n :=
  let st := compileProgram C.program
  st.pref.toNormDAG (mapCslibWire st (C.outputs 0))

/-- Equation for `compileCircuitToNormDAG`. -/
theorem compileCircuitToNormDAG_eq {n : ℕ} (C : Circuit Boolean.signature n 1) :
    compileCircuitToNormDAG C =
      (compileProgram C.program).pref.toNormDAG
        (mapCslibWire (compileProgram C.program) (C.outputs 0)) := rfl

private theorem boolInterp_not (args : Fin 1 → Bool) :
    Boolean.interpretation .not args = !(args 0) := rfl

private theorem boolInterp_and (args : Fin 2 → Bool) :
    Boolean.interpretation .and args = (args 0 && args 1) := rfl

private theorem boolInterp_or (args : Fin 2 → Bool) :
    Boolean.interpretation .or args = (args 0 || args 1) := rfl

private theorem line_depthWith_bin_not {n k : ℕ} (w : Fin 1 → Wire n k) (ds : Wire n k → ℕ) :
    (⟨Boolean.Op.not, w⟩ : Line Boolean.signature n k).depthWith Boolean.binaryCost ds =
      ds (w 0) := by
  rw [Line.depthWith_eq_sup]
  simp only [Boolean.binaryCost_not, Nat.add_zero]
  exact le_antisymm
    (Finset.sup_le fun a _ ↦ by
      have ha : a = 0 := Subsingleton.elim a 0
      subst ha; exact le_rfl)
    (Finset.le_sup (f := fun a : Fin 1 ↦ ds (w a)) (Finset.mem_univ (0 : Fin 1)))

private theorem fin2_sup_eq (f : Fin 2 → ℕ) : Finset.univ.sup f = max (f 0) (f 1) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun a _ ↦ ?_
    have ha : a = 0 ∨ a = 1 := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp a.isLt with h0 | h1
      · exact Or.inl (Fin.ext (Nat.lt_one_iff.mp h0))
      · exact Or.inr (Fin.ext h1)
    rcases ha with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup (Finset.mem_univ (0 : Fin 2)))
      (Finset.le_sup (Finset.mem_univ (1 : Fin 2)))

private theorem line_depthWith_bin_and {n k : ℕ} (w : Fin 2 → Wire n k) (ds : Wire n k → ℕ) :
    (⟨Boolean.Op.and, w⟩ : Line Boolean.signature n k).depthWith Boolean.binaryCost ds =
      max (ds (w 0)) (ds (w 1)) + 1 := by
  rw [Line.depthWith_eq_sup, Boolean.binaryCost_and]
  exact congrArg (· + 1) (fin2_sup_eq (fun a ↦ ds (w a)))

private theorem line_depthWith_bin_or {n k : ℕ} (w : Fin 2 → Wire n k) (ds : Wire n k → ℕ) :
    (⟨Boolean.Op.or, w⟩ : Line Boolean.signature n k).depthWith Boolean.binaryCost ds =
      max (ds (w 0)) (ds (w 1)) + 1 := by
  rw [Line.depthWith_eq_sup, Boolean.binaryCost_or]
  exact congrArg (· + 1) (fin2_sup_eq (fun a ↦ ds (w a)))

/-- Specification of `compileCircuitToNormDAG`: preserves evaluation while bounding both binary
gate count (`Program.cost Boolean.binaryCost`) and binary depth
(`Circuit.depthWith Boolean.binaryCost`). -/
theorem compileCircuitToNormDAG_spec {n : ℕ} (C : Circuit Boolean.signature n 1) :
    (compileCircuitToNormDAG C).numGates ≤ C.program.cost Boolean.binaryCost ∧
    (compileCircuitToNormDAG C).depth ≤ C.depthWith Boolean.binaryCost ∧
    ∀ x : BitString n, (compileCircuitToNormDAG C).eval x = C.eval Boolean.interpretation x 0 := by
  have hcast_old : ∀ (P : DAGPrefix n) (isOr : Bool) (u v : NormVal n P.numGates)
      (val₀ : NormVal n P.numGates) (hle : P.numGates ≤ (smartBin P isOr u v).pref.numGates),
      (∀ x, (val₀.castLE hle).evalWith x ((smartBin P isOr u v).pref.gateVals x) =
        val₀.evalWith x (P.gateVals x)) ∧
      (val₀.castLE hle).depthWith (smartBin P isOr u v).pref.gateDepths =
        val₀.depthWith P.gateDepths := by
    intro P isOr u v val₀ hle
    cases val₀ with
    | constVal _ => exact ⟨fun _ ↦ rfl, rfl⟩
    | lit l =>
      rcases l with ⟨r, neg⟩
      cases r with
      | input _ => exact ⟨fun _ ↦ rfl, rfl⟩
      | gate j =>
        refine ⟨fun x ↦ ?_, ?_⟩
        · simp [NormVal.castLE, NormLit.castLE, NormRef.castLE, NormVal.evalWith,
            NormLit.evalWith, NormRef.evalWith, smartBin_old_gateVals P isOr u v x j hle]
        · simp [NormVal.castLE, NormLit.castLE, NormRef.castLE, NormVal.depthWith,
            NormRef.depthWith, smartBin_old_gateDepths P isOr u v j hle]
  have hprog : ∀ {g : ℕ} (p : Program Boolean.signature n g),
      let st := compileProgram p
      st.pref.numGates ≤ p.cost Boolean.binaryCost ∧
      (∀ (x : BitString n) (j : Fin g),
        (st.wireMap j).evalWith x (st.pref.gateVals x) = p.eval Boolean.interpretation x j) ∧
      (∀ j : Fin g, (st.wireMap j).depthWith st.pref.gateDepths ≤
        p.depthsWith Boolean.binaryCost j) := by
    intro g p
    induction p with
    | empty =>
      exact ⟨le_rfl, fun _ j ↦ j.elim0, fun j ↦ j.elim0⟩
    | @gate k p line ih =>
      rcases ih with ⟨hcnt, hev, hdep⟩
      dsimp only [compileProgram]
      set st₀ := compileProgram p
      have hwire_ev : ∀ (x : BitString n) (w : Wire n k),
          (mapCslibWire st₀ w).evalWith x (st₀.pref.gateVals x) =
            Wire.elim x (p.eval Boolean.interpretation x) w := by
        intro x w
        cases w with
        | input i => exact Bool.xor_false (x i)
        | gate j => exact hev x j
      have hwire_dep : ∀ (w : Wire n k),
          (mapCslibWire st₀ w).depthWith st₀.pref.gateDepths ≤
            p.wireDepthsWith Boolean.binaryCost w := by
        intro w
        cases w with
        | input _ => exact le_rfl
        | gate j => exact hdep j
      rcases line with ⟨op, w⟩
      cases op with
      | const b =>
        simp only [compileLine, Program.cost_gate, Boolean.binaryCost_const, Nat.add_zero]
        refine ⟨hcnt, fun x j ↦ ?_, fun j ↦ ?_⟩
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, Program.eval_gate_last]
            rfl
          · simp only [Fin.lastCases_castSucc, Program.eval_gate_castSucc]
            exact hev x j₀
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, NormVal.depthWith, Nat.zero_le]
          · simp only [Fin.lastCases_castSucc, Program.depthsWith_gate_castSucc]
            exact hdep j₀
      | not =>
        simp only [compileLine, Program.cost_gate, Boolean.binaryCost_not, Nat.add_zero]
        refine ⟨hcnt, fun x j ↦ ?_, fun j ↦ ?_⟩
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, Program.eval_gate_last, NormVal.evalWith_negate,
              Line.eval, boolInterp_not, Function.comp_apply, hwire_ev]
          · simp only [Fin.lastCases_castSucc, Program.eval_gate_castSucc]
            exact hev x j₀
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, Program.depthsWith_gate_last,
              NormVal.depthWith_negate, line_depthWith_bin_not]
            exact hwire_dep (w 0)
          · simp only [Fin.lastCases_castSucc, Program.depthsWith_gate_castSucc]
            exact hdep j₀
      | and =>
        simp only [compileLine, Program.cost_gate, Boolean.binaryCost_and]
        set sb := smartBin st₀.pref false (mapCslibWire st₀ (w 0)) (mapCslibWire st₀ (w 1))
        refine ⟨by rw [smartBin_numGates]; split_ifs <;> omega, fun x j ↦ ?_, fun j ↦ ?_⟩
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, Program.eval_gate_last, Line.eval,
              boolInterp_and, Function.comp_apply]
            rw [smartBin_eval, hwire_ev, hwire_ev]; rfl
          · simp only [Fin.lastCases_castSucc, Program.eval_gate_castSucc]
            rw [(hcast_old _ _ _ _ _ _).1 x]
            exact hev x j₀
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, Program.depthsWith_gate_last]
            rw [line_depthWith_bin_and]
            exact le_trans (smartBin_depth_le _ _ _ _)
              (Nat.add_le_add_right (max_le_max (hwire_dep (w 0)) (hwire_dep (w 1))) 1)
          · simp only [Fin.lastCases_castSucc, Program.depthsWith_gate_castSucc]
            rw [(hcast_old _ _ _ _ _ _).2]
            exact hdep j₀
      | or =>
        simp only [compileLine, Program.cost_gate, Boolean.binaryCost_or]
        set sb := smartBin st₀.pref true (mapCslibWire st₀ (w 0)) (mapCslibWire st₀ (w 1))
        refine ⟨by rw [smartBin_numGates]; split_ifs <;> omega, fun x j ↦ ?_, fun j ↦ ?_⟩
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, Program.eval_gate_last, Line.eval,
              boolInterp_or, Function.comp_apply]
            rw [smartBin_eval, hwire_ev, hwire_ev]; rfl
          · simp only [Fin.lastCases_castSucc, Program.eval_gate_castSucc]
            rw [(hcast_old _ _ _ _ _ _).1 x]
            exact hev x j₀
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, Program.depthsWith_gate_last]
            rw [line_depthWith_bin_or]
            exact le_trans (smartBin_depth_le _ _ _ _)
              (Nat.add_le_add_right (max_le_max (hwire_dep (w 0)) (hwire_dep (w 1))) 1)
          · simp only [Fin.lastCases_castSucc, Program.depthsWith_gate_castSucc]
            rw [(hcast_old _ _ _ _ _ _).2]
            exact hdep j₀
  rcases hprog C.program with ⟨hcnt, hev, hdep⟩
  refine ⟨hcnt, ?_, fun x ↦ ?_⟩
  · unfold compileCircuitToNormDAG NormDAG.depth
    dsimp only [DAGPrefix.toNormDAG]
    rw [Circuit.depthWith_eq_sup]
    refine le_trans ?_ (Finset.le_sup (f := fun j : Fin 1 ↦
      C.program.wireDepthsWith Boolean.binaryCost (C.outputs j)) (Finset.mem_univ (0 : Fin 1)))
    cases C.outputs 0 with
    | input _ => exact le_rfl
    | gate j => exact hdep j
  · unfold compileCircuitToNormDAG NormDAG.eval Circuit.eval
    dsimp only [DAGPrefix.toNormDAG, Function.comp_apply, Program.trace]
    cases C.outputs 0 with
    | input i => exact Bool.xor_false (x i)
    | gate j => exact hev x j

end Papers.arxiv_2602_17942
