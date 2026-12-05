module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "Truly
   Work-efficient Parallel Deterministic $(Δ+1)$-coloring and Maximal Independent Set",
   arXiv:2608.08296, https://arxiv.org/abs/2608.08296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Work-Depth COMMON CRCW and CREW PRAM Model

This module defines a concrete work-depth PRAM model (supporting both CREW and COMMON CRCW write
disciplines) with explicit `w`-bit machine words (`Θ(log n)` bits) and structured allocated arrays,
matching Section 2 of Hutton and Melrod (`arXiv:2608.08296`).

## Main definitions

- `PRAMMode`: `.crew` (exclusive write) and `.commonCRCW` (common concurrent write).
- `WExpr`: closed inductive syntax of constant-time word operations (`+`, `-`, `*`, `/`, `%`,
  bitwise `&`, `|`, `^`, shifts, comparisons, array load, conditional, and word width `w`).
- `PRAMProg`: uniform structured work-depth PRAM programs (`skip`, `setReg`, `copyArrReg`,
  `allocFill`, `parWrite`, `seq`, `ifNz`, `whileNz`, `forLoop`, `parFor`, `call`).
- `Eval`: big-step operational semantics tracking exact final state, total work, depth, read set,
  and write set, enforcing `w`-bit word bounds and CREW/COMMON-CRCW race freedom.

## Main results

- `Eval.unique`: operational semantics is deterministic.
- `Eval.toCommonCRCW`: every CREW execution is a valid COMMON CRCW execution.
- `Eval.mem_eq_of_not_writes`, `Eval.writes_arr_in_or_fresh`: frame and allocator invariants.
- `Eval.forLoop_of_inv`, `Eval.parFor_of_spec`, `Eval.whileNz_of_variant`: compositional rules.
-/

public section

namespace Papers.arxiv_2608_08296

/-- Shared-memory write discipline for the PRAM model (Section 2 of `arXiv:2608.08296`). -/
inductive PRAMMode where
  /-- Concurrent Read, Exclusive Write: distinct active writers cannot target the same cell. -/
  | crew
  /-- Common Concurrent Read, Concurrent Write: concurrent writers to a cell write equal values. -/
  | commonCRCW
  deriving DecidableEq, Repr

/-- Constant-time unary word operations. -/
inductive WordUnOp where
  /-- Returns `1` if the operand is `0`, and `0` otherwise. -/
  | isZero
  /-- Boolean negation on `{0, 1}` (same as `isZero`). -/
  | bnot
  deriving DecidableEq, Repr

/-- Constant-time binary word operations (`main.tex` L200–201). -/
inductive WordBinOp where
  /-- Natural-number addition. -/
  | add
  /-- Truncated natural-number subtraction. -/
  | sub
  /-- Natural-number multiplication. -/
  | mul
  /-- Euclidean quotient (requires nonzero divisor). -/
  | div
  /-- Euclidean remainder (requires nonzero divisor). -/
  | mod
  /-- Bitwise AND. -/
  | land
  /-- Bitwise OR. -/
  | lor
  /-- Bitwise XOR. -/
  | lxor
  /-- Bitwise left shift. -/
  | shl
  /-- Bitwise right shift. -/
  | shr
  /-- Equality comparison returning `1` if equal, `0` otherwise. -/
  | eq
  /-- Strict less-than comparison returning `1` if `<`, `0` otherwise. -/
  | lt
  /-- Less-than-or-equal comparison returning `1` if `≤`, `0` otherwise. -/
  | le
  deriving DecidableEq, Repr

/-- Structured array identifier; parallel threads use disjoint prefixes. -/
public abbrev ArrId := List ℕ

/-- Shared memory mapping each `(arrayId, index)` cell to a natural-number machine word. -/
public abbrev Mem := ArrId → ℕ → ℕ

/-- Closed syntax of constant-time word expressions evaluated by a PRAM processor. -/
inductive WExpr where
  /-- Literal word constant. -/
  | const (c : ℕ)
  /-- Machine word width `w`. -/
  | wordWidth
  /-- Local scalar register read. -/
  | reg (r : ℕ)
  /-- Shared-memory array read `arrEnv[arrReg][idx]`. -/
  | load (arrReg : ℕ) (idx : WExpr)
  /-- Unary word operation. -/
  | unop (op : WordUnOp) (e : WExpr)
  /-- Binary word operation. -/
  | binop (op : WordBinOp) (e₁ e₂ : WExpr)
  /-- Short-circuiting conditional `if cond ≠ 0 then t else f`. -/
  | ite (cond t f : WExpr)
  deriving DecidableEq, Repr

/-- Evaluate a unary word operation on `ℕ`. -/
@[expose] def WordUnOp.eval : WordUnOp → ℕ → ℕ
  | .isZero, x => if x = 0 then 1 else 0
  | .bnot, x => if x = 0 then 1 else 0

@[simp] theorem WordUnOp.eval_isZero (x : ℕ) : WordUnOp.isZero.eval x = if x = 0 then 1 else 0 :=
  rfl
@[simp] theorem WordUnOp.eval_bnot (x : ℕ) : WordUnOp.bnot.eval x = if x = 0 then 1 else 0 := rfl

/-- Evaluate a binary word operation on `ℕ`. -/
@[expose] def WordBinOp.eval : WordBinOp → ℕ → ℕ → ℕ
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => x / y
  | .mod, x, y => x % y
  | .land, x, y => x &&& y
  | .lor, x, y => x ||| y
  | .lxor, x, y => x ^^^ y
  | .shl, x, y => x <<< y
  | .shr, x, y => x >>> y
  | .eq, x, y => if x = y then 1 else 0
  | .lt, x, y => if x < y then 1 else 0
  | .le, x, y => if x ≤ y then 1 else 0

@[simp] theorem WordBinOp.eval_add (x y : ℕ) : WordBinOp.add.eval x y = x + y := rfl
@[simp] theorem WordBinOp.eval_sub (x y : ℕ) : WordBinOp.sub.eval x y = x - y := rfl
@[simp] theorem WordBinOp.eval_mul (x y : ℕ) : WordBinOp.mul.eval x y = x * y := rfl
@[simp] theorem WordBinOp.eval_div (x y : ℕ) : WordBinOp.div.eval x y = x / y := rfl
@[simp] theorem WordBinOp.eval_mod (x y : ℕ) : WordBinOp.mod.eval x y = x % y := rfl
@[simp] theorem WordBinOp.eval_land (x y : ℕ) : WordBinOp.land.eval x y = (x &&& y) := rfl
@[simp] theorem WordBinOp.eval_lor (x y : ℕ) : WordBinOp.lor.eval x y = (x ||| y) := rfl
@[simp] theorem WordBinOp.eval_lxor (x y : ℕ) : WordBinOp.lxor.eval x y = (x ^^^ y) := rfl
@[simp] theorem WordBinOp.eval_shl (x y : ℕ) : WordBinOp.shl.eval x y = (x <<< y) := rfl
@[simp] theorem WordBinOp.eval_shr (x y : ℕ) : WordBinOp.shr.eval x y = (x >>> y) := rfl
@[simp] theorem WordBinOp.eval_eq (x y : ℕ) :
    WordBinOp.eq.eval x y = if x = y then 1 else 0 := rfl
@[simp] theorem WordBinOp.eval_lt (x y : ℕ) :
    WordBinOp.lt.eval x y = if x < y then 1 else 0 := rfl
@[simp] theorem WordBinOp.eval_le (x y : ℕ) :
    WordBinOp.le.eval x y = if x ≤ y then 1 else 0 := rfl

/-- Total evaluation of a word expression against memory, array handles, and scalar registers. -/
@[expose] def WExpr.eval (w : ℕ) (mem : Mem) (arrEnv : ℕ → ArrId) (env : ℕ → ℕ) : WExpr → ℕ
  | .const c => c
  | .wordWidth => w
  | .reg r => env r
  | .load a idx => mem (arrEnv a) (idx.eval w mem arrEnv env)
  | .unop op e => op.eval (e.eval w mem arrEnv env)
  | .binop op e₁ e₂ => op.eval (e₁.eval w mem arrEnv env) (e₂.eval w mem arrEnv env)
  | .ite c t f =>
      if c.eval w mem arrEnv env ≠ 0 then t.eval w mem arrEnv env else f.eval w mem arrEnv env

@[simp] theorem WExpr.eval_const (w : ℕ) (mem : Mem) (arrEnv : ℕ → ArrId) (env : ℕ → ℕ) (c : ℕ) :
    (WExpr.const c).eval w mem arrEnv env = c := rfl
@[simp] theorem WExpr.eval_wordWidth (w : ℕ) (mem : Mem) (arrEnv : ℕ → ArrId) (env : ℕ → ℕ) :
    WExpr.wordWidth.eval w mem arrEnv env = w := rfl
@[simp] theorem WExpr.eval_reg (w : ℕ) (mem : Mem) (arrEnv : ℕ → ArrId) (env : ℕ → ℕ) (r : ℕ) :
    (WExpr.reg r).eval w mem arrEnv env = env r := rfl
@[simp] theorem WExpr.eval_load (w : ℕ) (mem : Mem) (arrEnv : ℕ → ArrId) (env : ℕ → ℕ)
    (a : ℕ) (idx : WExpr) :
    (WExpr.load a idx).eval w mem arrEnv env = mem (arrEnv a) (idx.eval w mem arrEnv env) := rfl
@[simp] theorem WExpr.eval_unop (w : ℕ) (mem : Mem) (arrEnv : ℕ → ArrId) (env : ℕ → ℕ)
    (op : WordUnOp) (e : WExpr) :
    (WExpr.unop op e).eval w mem arrEnv env = op.eval (e.eval w mem arrEnv env) := rfl
@[simp] theorem WExpr.eval_binop (w : ℕ) (mem : Mem) (arrEnv : ℕ → ArrId) (env : ℕ → ℕ)
    (op : WordBinOp) (e₁ e₂ : WExpr) :
    (WExpr.binop op e₁ e₂).eval w mem arrEnv env =
      op.eval (e₁.eval w mem arrEnv env) (e₂.eval w mem arrEnv env) := rfl
@[simp] theorem WExpr.eval_ite (w : ℕ) (mem : Mem) (arrEnv : ℕ → ArrId) (env : ℕ → ℕ)
    (c t f : WExpr) :
    (WExpr.ite c t f).eval w mem arrEnv env =
      if c.eval w mem arrEnv env ≠ 0 then t.eval w mem arrEnv env
      else f.eval w mem arrEnv env := rfl

/-- Operation cost (number of elementary AST nodes) of a word expression. -/
@[expose] def WExpr.cost : WExpr → ℕ
  | .const _ => 1
  | .wordWidth => 1
  | .reg _ => 1
  | .load _ idx => 1 + idx.cost
  | .unop _ e => 1 + e.cost
  | .binop _ e₁ e₂ => 1 + e₁.cost + e₂.cost
  | .ite c t f => 1 + c.cost + t.cost + f.cost

@[simp] theorem WExpr.cost_const (c : ℕ) : (WExpr.const c).cost = 1 := rfl
@[simp] theorem WExpr.cost_wordWidth : WExpr.wordWidth.cost = 1 := rfl
@[simp] theorem WExpr.cost_reg (r : ℕ) : (WExpr.reg r).cost = 1 := rfl
@[simp] theorem WExpr.cost_load (a : ℕ) (idx : WExpr) :
    (WExpr.load a idx).cost = 1 + idx.cost := rfl
@[simp] theorem WExpr.cost_unop (op : WordUnOp) (e : WExpr) :
    (WExpr.unop op e).cost = 1 + e.cost := rfl
@[simp] theorem WExpr.cost_binop (op : WordBinOp) (e₁ e₂ : WExpr) :
    (WExpr.binop op e₁ e₂).cost = 1 + e₁.cost + e₂.cost := rfl
@[simp] theorem WExpr.cost_ite (c t f : WExpr) :
    (WExpr.ite c t f).cost = 1 + c.cost + t.cost + f.cost := rfl

/-- Every expression has strictly positive operation cost. -/
theorem WExpr.cost_pos (e : WExpr) : 0 < e.cost := by
  cases e <;> simp [WExpr.cost]

/-- Word-width validity predicate: every subexpression evaluated fits in `[0, 2^w)` and no
division or modulo by zero occurs. -/
@[expose] def WExpr.Fits (w : ℕ) (mem : Mem) (arrEnv : ℕ → ArrId) (env : ℕ → ℕ) : WExpr → Prop
  | .const c => c < 2 ^ w
  | .wordWidth => w < 2 ^ w
  | .reg r => env r < 2 ^ w
  | .load a idx =>
      idx.Fits w mem arrEnv env ∧ mem (arrEnv a) (idx.eval w mem arrEnv env) < 2 ^ w
  | .unop op e =>
      e.Fits w mem arrEnv env ∧ op.eval (e.eval w mem arrEnv env) < 2 ^ w
  | .binop op e₁ e₂ =>
      e₁.Fits w mem arrEnv env ∧
      e₂.Fits w mem arrEnv env ∧
      ((op = .div ∨ op = .mod) → e₂.eval w mem arrEnv env ≠ 0) ∧
      op.eval (e₁.eval w mem arrEnv env) (e₂.eval w mem arrEnv env) < 2 ^ w
  | .ite c t f =>
      c.Fits w mem arrEnv env ∧
      if c.eval w mem arrEnv env ≠ 0 then t.Fits w mem arrEnv env else f.Fits w mem arrEnv env

/-- If `e.Fits w mem arrEnv env`, then its value fits in `w` bits. -/
theorem WExpr.eval_lt_of_fits {w : ℕ} {mem : Mem} {arrEnv : ℕ → ArrId} {env : ℕ → ℕ}
    {e : WExpr} (h : e.Fits w mem arrEnv env) : e.eval w mem arrEnv env < 2 ^ w := by
  induction e with
  | const c => exact h
  | wordWidth => exact h
  | reg r => exact h
  | load a idx _ => exact h.2
  | unop op e _ => exact h.2
  | binop op e₁ e₂ _ _ => exact h.2.2.2
  | ite c t f _ iht ihf =>
    simp only [WExpr.eval]
    split_ifs with hc
    · exact iht (by simpa [WExpr.Fits, hc] using h.2)
    · exact ihf (by simpa [WExpr.Fits, hc] using h.2)

/-- Memory cells read while evaluating a word expression. -/
@[expose] def WExpr.Reads (w : ℕ) (mem : Mem) (arrEnv : ℕ → ArrId) (env : ℕ → ℕ) :
    WExpr → ArrId × ℕ → Prop
  | .const _, _ => False
  | .wordWidth, _ => False
  | .reg _, _ => False
  | .load a idx, p =>
      idx.Reads w mem arrEnv env p ∨ p = (arrEnv a, idx.eval w mem arrEnv env)
  | .unop _ e, p => e.Reads w mem arrEnv env p
  | .binop _ e₁ e₂, p => e₁.Reads w mem arrEnv env p ∨ e₂.Reads w mem arrEnv env p
  | .ite c t f, p =>
      c.Reads w mem arrEnv env p ∨
      if c.eval w mem arrEnv env ≠ 0 then t.Reads w mem arrEnv env p
      else f.Reads w mem arrEnv env p

@[simp] theorem WExpr.reads_const (w : ℕ) (mem : Mem) (arrEnv : ℕ → ArrId) (env : ℕ → ℕ)
    (c : ℕ) : (WExpr.const c).Reads w mem arrEnv env = fun _ ↦ False := rfl
@[simp] theorem WExpr.reads_wordWidth (w : ℕ) (mem : Mem) (arrEnv : ℕ → ArrId) (env : ℕ → ℕ) :
    WExpr.wordWidth.Reads w mem arrEnv env = fun _ ↦ False := rfl
@[simp] theorem WExpr.reads_reg (w : ℕ) (mem : Mem) (arrEnv : ℕ → ArrId) (env : ℕ → ℕ) (r : ℕ) :
    (WExpr.reg r).Reads w mem arrEnv env = fun _ ↦ False := rfl
@[simp] theorem WExpr.reads_load (w : ℕ) (mem : Mem) (arrEnv : ℕ → ArrId) (env : ℕ → ℕ)
    (a : ℕ) (idx : WExpr) (p : ArrId × ℕ) :
    (WExpr.load a idx).Reads w mem arrEnv env p ↔
      idx.Reads w mem arrEnv env p ∨ p = (arrEnv a, idx.eval w mem arrEnv env) := Iff.rfl
@[simp] theorem WExpr.reads_unop (w : ℕ) (mem : Mem) (arrEnv : ℕ → ArrId) (env : ℕ → ℕ)
    (op : WordUnOp) (e : WExpr) :
    (WExpr.unop op e).Reads w mem arrEnv env = e.Reads w mem arrEnv env := rfl
@[simp] theorem WExpr.reads_binop (w : ℕ) (mem : Mem) (arrEnv : ℕ → ArrId) (env : ℕ → ℕ)
    (op : WordBinOp) (e₁ e₂ : WExpr) (p : ArrId × ℕ) :
    (WExpr.binop op e₁ e₂).Reads w mem arrEnv env p ↔
      e₁.Reads w mem arrEnv env p ∨ e₂.Reads w mem arrEnv env p := Iff.rfl
@[simp] theorem WExpr.reads_ite (w : ℕ) (mem : Mem) (arrEnv : ℕ → ArrId) (env : ℕ → ℕ)
    (c t f : WExpr) (p : ArrId × ℕ) :
    (WExpr.ite c t f).Reads w mem arrEnv env p ↔
      c.Reads w mem arrEnv env p ∨
      if c.eval w mem arrEnv env ≠ 0 then t.Reads w mem arrEnv env p
      else f.Reads w mem arrEnv env p := Iff.rfl

/-- Frame invariance of `WExpr.eval` under memory changes outside `Reads`. -/
theorem WExpr.eval_congr_mem {w : ℕ} {mem₁ mem₂ : Mem} {arrEnv : ℕ → ArrId} {env : ℕ → ℕ}
    {e : WExpr} (h : ∀ aid j, e.Reads w mem₁ arrEnv env (aid, j) → mem₂ aid j = mem₁ aid j) :
    e.eval w mem₂ arrEnv env = e.eval w mem₁ arrEnv env := by
  induction e with
  | const _ => rfl
  | wordWidth => rfl
  | reg _ => rfl
  | load a idx ih =>
    have hidx : idx.eval w mem₂ arrEnv env = idx.eval w mem₁ arrEnv env :=
      ih fun aid j hj ↦ h aid j (Or.inl hj)
    simp only [WExpr.eval, hidx]
    exact h (arrEnv a) (idx.eval w mem₁ arrEnv env) (Or.inr rfl)
  | unop op e ih =>
    simp only [WExpr.eval]
    rw [ih h]
  | binop op e₁ e₂ ih₁ ih₂ =>
    simp only [WExpr.eval]
    rw [ih₁ (fun aid j hj ↦ h aid j (Or.inl hj)), ih₂ (fun aid j hj ↦ h aid j (Or.inr hj))]
  | ite c t f ihc iht ihf =>
    have hc : c.eval w mem₂ arrEnv env = c.eval w mem₁ arrEnv env :=
      ihc fun aid j hj ↦ h aid j (Or.inl hj)
    simp only [WExpr.eval, hc]
    split_ifs with hne
    · exact iht fun aid j hj ↦ h aid j (Or.inr (by simp [hne, hj]))
    · exact ihf fun aid j hj ↦ h aid j (Or.inr (by simp [hne, hj]))

/-- Machine state of a work-depth PRAM computation. -/
@[ext]
structure PRAMState where
  /-- Shared array memory. -/
  mem : Mem
  /-- Local scalar register file. -/
  env : ℕ → ℕ
  /-- Local array-handle register file. -/
  arrEnv : ℕ → ArrId
  /-- Allocator scope prefix ensuring fresh array disjointness across threads and calls. -/
  scope : List ℕ
  /-- Next fresh array index in the current scope. -/
  nextArr : ℕ

/-- Update a single scalar register in a PRAM state. -/
@[expose] def PRAMState.setReg (s : PRAMState) (r v : ℕ) : PRAMState :=
  { s with env := Function.update s.env r v }

@[simp] theorem PRAMState.setReg_mem (s : PRAMState) (r v : ℕ) : (s.setReg r v).mem = s.mem := rfl
@[simp] theorem PRAMState.setReg_env (s : PRAMState) (r v : ℕ) :
    (s.setReg r v).env = Function.update s.env r v := rfl
@[simp] theorem PRAMState.setReg_arrEnv (s : PRAMState) (r v : ℕ) :
    (s.setReg r v).arrEnv = s.arrEnv := rfl
@[simp] theorem PRAMState.setReg_scope (s : PRAMState) (r v : ℕ) :
    (s.setReg r v).scope = s.scope := rfl
@[simp] theorem PRAMState.setReg_nextArr (s : PRAMState) (r v : ℕ) :
    (s.setReg r v).nextArr = s.nextArr := rfl

/-- Update a single array-handle register in a PRAM state. -/
@[expose] def PRAMState.setArr (s : PRAMState) (r : ℕ) (a : ArrId) : PRAMState :=
  { s with arrEnv := Function.update s.arrEnv r a }

@[simp] theorem PRAMState.setArr_mem (s : PRAMState) (r : ℕ) (a : ArrId) :
    (s.setArr r a).mem = s.mem := rfl
@[simp] theorem PRAMState.setArr_env (s : PRAMState) (r : ℕ) (a : ArrId) :
    (s.setArr r a).env = s.env := rfl
@[simp] theorem PRAMState.setArr_arrEnv (s : PRAMState) (r : ℕ) (a : ArrId) :
    (s.setArr r a).arrEnv = Function.update s.arrEnv r a := rfl
@[simp] theorem PRAMState.setArr_scope (s : PRAMState) (r : ℕ) (a : ArrId) :
    (s.setArr r a).scope = s.scope := rfl
@[simp] theorem PRAMState.setArr_nextArr (s : PRAMState) (r : ℕ) (a : ArrId) :
    (s.setArr r a).nextArr = s.nextArr := rfl

/-- Apply a list of `(register, value)` updates sequentially from left to right. -/
@[expose] def writeRegs {α : Type*} (f : ℕ → α) : List ℕ → List α → ℕ → α
  | [], _, r => f r
  | _ :: _, [], r => f r
  | k :: ks, v :: vs, r => writeRegs (Function.update f k v) ks vs r

@[simp] theorem writeRegs_nil_left {α : Type*} (f : ℕ → α) (vs : List α) :
    writeRegs f [] vs = f := rfl
@[simp] theorem writeRegs_nil_right {α : Type*} (f : ℕ → α) (k : ℕ) (ks : List ℕ) :
    writeRegs f (k :: ks) [] = f := rfl
@[simp] theorem writeRegs_cons {α : Type*} (f : ℕ → α) (k : ℕ) (ks : List ℕ) (v : α)
    (vs : List α) :
    writeRegs f (k :: ks) (v :: vs) = writeRegs (Function.update f k v) ks vs := rfl

/-- Uniform structured work-depth PRAM programs. -/
inductive PRAMProg where
  /-- No-op statement. -/
  | skip
  /-- Evaluate `e` and store result into local scalar register `r`. -/
  | setReg (r : ℕ) (e : WExpr)
  /-- Copy array handle `arrEnv[src]` into `arrEnv[dst]`. -/
  | copyArrReg (dst src : ℕ)
  /-- Allocate a fresh array of length `lenExpr`, filling index `i` with `initExpr` (`var ↦ i`). -/
  | allocFill (dstArr : ℕ) (var : ℕ) (lenExpr : WExpr) (initExpr : WExpr)
  /-- Synchronous parallel write by `countExpr` processors (`var ↦ tid`), guarded by `condExpr`. -/
  | parWrite (var : ℕ) (countExpr : WExpr) (condExpr : WExpr)
      (arrReg : ℕ) (idxExpr : WExpr) (valExpr : WExpr)
  /-- Sequential composition. -/
  | seq (p₁ p₂ : PRAMProg)
  /-- Conditional branch on scalar expression `cond ≠ 0`. -/
  | ifNz (cond : WExpr) (pThen pElse : PRAMProg)
  /-- Sequential while loop repeating `body` while `cond ≠ 0`. -/
  | whileNz (cond : WExpr) (body : PRAMProg)
  /-- Sequential loop running `body` for `var = 0, 1, ..., countExpr - 1`. -/
  | forLoop (var : ℕ) (countExpr : WExpr) (body : PRAMProg)
  /-- Fork-join parallel loop running `body` for `var = 0, ..., countExpr - 1` concurrently. -/
  | parFor (var : ℕ) (countExpr : WExpr) (body : PRAMProg)
  /-- Isolated subroutine call with scalar arguments, array handles, and return bindings. -/
  | call (argExprs : List WExpr) (arrArgs : List ℕ)
      (retRegs : List ℕ) (retArrs : List ℕ) (body : PRAMProg)
  deriving DecidableEq, Repr

/-- Big-step operational semantics of `PRAMProg` under write discipline `mode` and word width `w`,
recording final state, exact work, exact depth, read-cell predicate, and write-cell predicate. -/
inductive Eval (mode : PRAMMode) (w : ℕ) :
    PRAMProg → PRAMState → PRAMState → ℕ → ℕ →
    (ArrId × ℕ → Prop) → (ArrId × ℕ → Prop) → Prop where
  | skip (s : PRAMState) :
      Eval mode w .skip s s 0 0 (fun _ ↦ False) (fun _ ↦ False)
  | setReg {r : ℕ} {e : WExpr} {s : PRAMState}
      (hfit : e.Fits w s.mem s.arrEnv s.env) :
      Eval mode w (.setReg r e) s
        (s.setReg r (e.eval w s.mem s.arrEnv s.env))
        e.cost e.cost (e.Reads w s.mem s.arrEnv s.env) (fun _ ↦ False)
  | copyArrReg (dst src : ℕ) (s : PRAMState) :
      Eval mode w (.copyArrReg dst src) s
        (s.setArr dst (s.arrEnv src)) 1 1 (fun _ ↦ False) (fun _ ↦ False)
  | allocFill {dstArr var : ℕ} {lenExpr initExpr : WExpr} {s : PRAMState} {mem' : Mem}
      (hlen : lenExpr.Fits w s.mem s.arrEnv s.env)
      (hinit : ∀ i < lenExpr.eval w s.mem s.arrEnv s.env,
        i < 2 ^ w ∧ initExpr.Fits w s.mem s.arrEnv (Function.update s.env var i))
      (hwrite : ∀ i < lenExpr.eval w s.mem s.arrEnv s.env,
        mem' (s.nextArr :: s.scope) i =
          initExpr.eval w s.mem s.arrEnv (Function.update s.env var i))
      (hother : ∀ aid j,
        (aid ≠ s.nextArr :: s.scope ∨ lenExpr.eval w s.mem s.arrEnv s.env ≤ j) →
        mem' aid j = s.mem aid j) :
      Eval mode w (.allocFill dstArr var lenExpr initExpr) s
        { s with
          mem := mem'
          arrEnv := Function.update s.arrEnv dstArr (s.nextArr :: s.scope)
          nextArr := s.nextArr + 1 }
        (lenExpr.cost + max 1 (lenExpr.eval w s.mem s.arrEnv s.env) * (initExpr.cost + 1))
        (lenExpr.cost + initExpr.cost + 1)
        (fun p ↦ lenExpr.Reads w s.mem s.arrEnv s.env p ∨
          ∃ i < lenExpr.eval w s.mem s.arrEnv s.env,
            initExpr.Reads w s.mem s.arrEnv (Function.update s.env var i) p)
        (fun p ↦ p.1 = s.nextArr :: s.scope ∧ p.2 < lenExpr.eval w s.mem s.arrEnv s.env)
  | parWrite {var arrReg : ℕ} {countExpr condExpr idxExpr valExpr : WExpr}
      {s : PRAMState} {mem' : Mem}
      (hcnt : countExpr.Fits w s.mem s.arrEnv s.env)
      (hthreads : ∀ t < countExpr.eval w s.mem s.arrEnv s.env,
        t < 2 ^ w ∧
        condExpr.Fits w s.mem s.arrEnv (Function.update s.env var t) ∧
        (condExpr.eval w s.mem s.arrEnv (Function.update s.env var t) ≠ 0 →
          idxExpr.Fits w s.mem s.arrEnv (Function.update s.env var t) ∧
          valExpr.Fits w s.mem s.arrEnv (Function.update s.env var t)))
      (hmode : ∀ t₁ < countExpr.eval w s.mem s.arrEnv s.env,
        ∀ t₂ < countExpr.eval w s.mem s.arrEnv s.env,
        condExpr.eval w s.mem s.arrEnv (Function.update s.env var t₁) ≠ 0 →
        condExpr.eval w s.mem s.arrEnv (Function.update s.env var t₂) ≠ 0 →
        idxExpr.eval w s.mem s.arrEnv (Function.update s.env var t₁) =
          idxExpr.eval w s.mem s.arrEnv (Function.update s.env var t₂) →
        match mode with
        | .crew => t₁ = t₂
        | .commonCRCW =>
            valExpr.eval w s.mem s.arrEnv (Function.update s.env var t₁) =
              valExpr.eval w s.mem s.arrEnv (Function.update s.env var t₂))
      (hwrite : ∀ t < countExpr.eval w s.mem s.arrEnv s.env,
        condExpr.eval w s.mem s.arrEnv (Function.update s.env var t) ≠ 0 →
        mem' (s.arrEnv arrReg)
          (idxExpr.eval w s.mem s.arrEnv (Function.update s.env var t)) =
          valExpr.eval w s.mem s.arrEnv (Function.update s.env var t))
      (hother : ∀ aid j,
        (aid ≠ s.arrEnv arrReg ∨
          ∀ t < countExpr.eval w s.mem s.arrEnv s.env,
            condExpr.eval w s.mem s.arrEnv (Function.update s.env var t) ≠ 0 →
            idxExpr.eval w s.mem s.arrEnv (Function.update s.env var t) ≠ j) →
        mem' aid j = s.mem aid j) :
      Eval mode w (.parWrite var countExpr condExpr arrReg idxExpr valExpr) s
        { s with mem := mem' }
        (countExpr.cost + max 1 (countExpr.eval w s.mem s.arrEnv s.env) *
          (1 + condExpr.cost + idxExpr.cost + valExpr.cost))
        (countExpr.cost + 1 + condExpr.cost + idxExpr.cost + valExpr.cost)
        (fun p ↦ countExpr.Reads w s.mem s.arrEnv s.env p ∨
          ∃ t < countExpr.eval w s.mem s.arrEnv s.env,
            condExpr.Reads w s.mem s.arrEnv (Function.update s.env var t) p ∨
            (condExpr.eval w s.mem s.arrEnv (Function.update s.env var t) ≠ 0 ∧
              (idxExpr.Reads w s.mem s.arrEnv (Function.update s.env var t) p ∨
               valExpr.Reads w s.mem s.arrEnv (Function.update s.env var t) p)))
        (fun p ↦ p.1 = s.arrEnv arrReg ∧
          ∃ t < countExpr.eval w s.mem s.arrEnv s.env,
            condExpr.eval w s.mem s.arrEnv (Function.update s.env var t) ≠ 0 ∧
            idxExpr.eval w s.mem s.arrEnv (Function.update s.env var t) = p.2)
  | seq {p₁ p₂ : PRAMProg} {s₀ s₁ s₂ : PRAMState} {W₁ D₁ W₂ D₂ : ℕ}
      {R₁ T₁ R₂ T₂ : ArrId × ℕ → Prop}
      (h₁ : Eval mode w p₁ s₀ s₁ W₁ D₁ R₁ T₁)
      (h₂ : Eval mode w p₂ s₁ s₂ W₂ D₂ R₂ T₂) :
      Eval mode w (.seq p₁ p₂) s₀ s₂ (W₁ + W₂) (D₁ + D₂)
        (fun p ↦ R₁ p ∨ R₂ p) (fun p ↦ T₁ p ∨ T₂ p)
  | ifNz_true {cond : WExpr} {pThen pElse : PRAMProg} {s s' : PRAMState} {W D : ℕ}
      {R T : ArrId × ℕ → Prop}
      (hfit : cond.Fits w s.mem s.arrEnv s.env)
      (hne : cond.eval w s.mem s.arrEnv s.env ≠ 0)
      (hbody : Eval mode w pThen s s' W D R T) :
      Eval mode w (.ifNz cond pThen pElse) s s' (cond.cost + W) (cond.cost + D)
        (fun p ↦ cond.Reads w s.mem s.arrEnv s.env p ∨ R p) T
  | ifNz_false {cond : WExpr} {pThen pElse : PRAMProg} {s s' : PRAMState} {W D : ℕ}
      {R T : ArrId × ℕ → Prop}
      (hfit : cond.Fits w s.mem s.arrEnv s.env)
      (heq : cond.eval w s.mem s.arrEnv s.env = 0)
      (hbody : Eval mode w pElse s s' W D R T) :
      Eval mode w (.ifNz cond pThen pElse) s s' (cond.cost + W) (cond.cost + D)
        (fun p ↦ cond.Reads w s.mem s.arrEnv s.env p ∨ R p) T
  | whileNz_false {cond : WExpr} {body : PRAMProg} {s : PRAMState}
      (hfit : cond.Fits w s.mem s.arrEnv s.env)
      (heq : cond.eval w s.mem s.arrEnv s.env = 0) :
      Eval mode w (.whileNz cond body) s s cond.cost cond.cost
        (cond.Reads w s.mem s.arrEnv s.env) (fun _ ↦ False)
  | whileNz_true {cond : WExpr} {body : PRAMProg} {s₀ s₁ s₂ : PRAMState}
      {W₁ D₁ W₂ D₂ : ℕ} {R₁ T₁ R₂ T₂ : ArrId × ℕ → Prop}
      (hfit : cond.Fits w s₀.mem s₀.arrEnv s₀.env)
      (hne : cond.eval w s₀.mem s₀.arrEnv s₀.env ≠ 0)
      (hbody : Eval mode w body s₀ s₁ W₁ D₁ R₁ T₁)
      (hrest : Eval mode w (.whileNz cond body) s₁ s₂ W₂ D₂ R₂ T₂) :
      Eval mode w (.whileNz cond body) s₀ s₂ (cond.cost + W₁ + W₂) (cond.cost + D₁ + D₂)
        (fun p ↦ cond.Reads w s₀.mem s₀.arrEnv s₀.env p ∨ R₁ p ∨ R₂ p)
        (fun p ↦ T₁ p ∨ T₂ p)
  | forLoop {var : ℕ} {countExpr : WExpr} {body : PRAMProg} {s : PRAMState}
      (hfit : countExpr.Fits w s.mem s.arrEnv s.env)
      (st : ℕ → PRAMState) (W D : ℕ → ℕ) (R T : ℕ → ArrId × ℕ → Prop)
      (hstart : st 0 = s)
      (hidxFit : ∀ i < countExpr.eval w s.mem s.arrEnv s.env, i < 2 ^ w)
      (hstep : ∀ i < countExpr.eval w s.mem s.arrEnv s.env,
        Eval mode w body ((st i).setReg var i) (st (i + 1)) (W i) (D i) (R i) (T i)) :
      Eval mode w (.forLoop var countExpr body) s
        (st (countExpr.eval w s.mem s.arrEnv s.env))
        (countExpr.cost + 1 +
          ∑ i ∈ Finset.range (countExpr.eval w s.mem s.arrEnv s.env), W i)
        (countExpr.cost + 1 +
          ∑ i ∈ Finset.range (countExpr.eval w s.mem s.arrEnv s.env), D i)
        (fun p ↦ countExpr.Reads w s.mem s.arrEnv s.env p ∨
          ∃ i < countExpr.eval w s.mem s.arrEnv s.env, R i p)
        (fun p ↦ ∃ i < countExpr.eval w s.mem s.arrEnv s.env, T i p)
  | parFor {var : ℕ} {countExpr : WExpr} {body : PRAMProg} {s : PRAMState} {mem' : Mem}
      (hfit : countExpr.Fits w s.mem s.arrEnv s.env)
      (st : ℕ → PRAMState) (W D : ℕ → ℕ) (R T : ℕ → ArrId × ℕ → Prop)
      (hidxFit : ∀ t < countExpr.eval w s.mem s.arrEnv s.env, t < 2 ^ w)
      (hstep : ∀ t < countExpr.eval w s.mem s.arrEnv s.env,
        Eval mode w body
          { s with
            env := Function.update s.env var t
            scope := t :: s.nextArr :: s.scope
            nextArr := 0 }
          (st t) (W t) (D t) (R t) (T t))
      (hdisjW : ∀ t₁ < countExpr.eval w s.mem s.arrEnv s.env,
        ∀ t₂ < countExpr.eval w s.mem s.arrEnv s.env,
        t₁ ≠ t₂ → ∀ p, ¬ (T t₁ p ∧ T t₂ p))
      (hdisjRW : ∀ t₁ < countExpr.eval w s.mem s.arrEnv s.env,
        ∀ t₂ < countExpr.eval w s.mem s.arrEnv s.env,
        t₁ ≠ t₂ → ∀ p, ¬ (R t₁ p ∧ T t₂ p))
      (hwrite : ∀ t < countExpr.eval w s.mem s.arrEnv s.env,
        ∀ aid j, T t (aid, j) → mem' aid j = (st t).mem aid j)
      (hother : ∀ aid j,
        (∀ t < countExpr.eval w s.mem s.arrEnv s.env, ¬ T t (aid, j)) →
        mem' aid j = s.mem aid j) :
      Eval mode w (.parFor var countExpr body) s
        { s with mem := mem', nextArr := s.nextArr + 1 }
        (countExpr.cost + 1 +
          ∑ t ∈ Finset.range (countExpr.eval w s.mem s.arrEnv s.env), W t)
        (countExpr.cost + 1 +
          (Finset.range (countExpr.eval w s.mem s.arrEnv s.env)).sup D)
        (fun p ↦ countExpr.Reads w s.mem s.arrEnv s.env p ∨
          ∃ t < countExpr.eval w s.mem s.arrEnv s.env, R t p)
        (fun p ↦ ∃ t < countExpr.eval w s.mem s.arrEnv s.env, T t p)
  | call {argExprs : List WExpr} {arrArgs retRegs retArrs : List ℕ} {body : PRAMProg}
      {s sBody : PRAMState} {W D : ℕ} {R T : ArrId × ℕ → Prop}
      (hargs : ∀ e ∈ argExprs, e.Fits w s.mem s.arrEnv s.env)
      (hbody : Eval mode w body
        { mem := s.mem
          env := fun i ↦ (argExprs.map (WExpr.eval w s.mem s.arrEnv s.env)).getD i 0
          arrEnv := fun i ↦ s.arrEnv (arrArgs.getD i 0)
          scope := s.nextArr :: s.scope
          nextArr := 0 }
        sBody W D R T) :
      Eval mode w (.call argExprs arrArgs retRegs retArrs body) s
        { s with
          mem := sBody.mem
          env := writeRegs s.env retRegs
            ((List.range retRegs.length).map sBody.env)
          arrEnv := writeRegs s.arrEnv retArrs
            ((List.range retArrs.length).map sBody.arrEnv)
          nextArr := s.nextArr + 1 }
        (1 + (argExprs.map WExpr.cost).sum + W)
        (1 + (argExprs.map WExpr.cost).foldr max 0 + D)
        (fun p ↦ (∃ e ∈ argExprs, e.Reads w s.mem s.arrEnv s.env p) ∨ R p)
        T

/-- Memory cells outside the write set `T` are preserved by `Eval`. -/
theorem Eval.mem_eq_of_not_writes {mode : PRAMMode} {w : ℕ} {p : PRAMProg}
    {s s' : PRAMState} {W D : ℕ} {R T : ArrId × ℕ → Prop}
    (h : Eval mode w p s s' W D R T) {aid : ArrId} {j : ℕ} (hnw : ¬ T (aid, j)) :
    s'.mem aid j = s.mem aid j := by
  induction h generalizing aid j with
  | skip _ => rfl
  | setReg _ => rfl
  | copyArrReg _ _ _ => rfl
  | allocFill _ _ _ hother =>
    apply hother
    by_contra hcon
    push Not at hcon
    exact hnw hcon
  | parWrite _ _ _ _ hother =>
    apply hother
    by_contra hcon
    push Not at hcon
    rcases hcon with ⟨haid, t, ht, hact, hidx⟩
    exact hnw ⟨haid, t, ht, hact, hidx⟩
  | seq _ _ ih₁ ih₂ =>
    have h1 : ¬ _ := fun h ↦ hnw (Or.inl h)
    have h2 : ¬ _ := fun h ↦ hnw (Or.inr h)
    rw [ih₂ h2, ih₁ h1]
  | ifNz_true _ _ _ ih => exact ih hnw
  | ifNz_false _ _ _ ih => exact ih hnw
  | whileNz_false _ _ => rfl
  | whileNz_true _ _ _ _ ih₁ ih₂ =>
    rw [ih₂ (fun h ↦ hnw (Or.inr h)), ih₁ (fun h ↦ hnw (Or.inl h))]
  | @forLoop _ countExpr _ s _ st _ _ _ _ hstart _ _ ih =>
    set cnt := countExpr.eval w s.mem s.arrEnv s.env
    have haux : ∀ k ≤ cnt, (st k).mem aid j = s.mem aid j := by
      intro k hk
      induction k with
      | zero => rw [hstart]
      | succ k ihk =>
        have hklt : k < cnt := Nat.lt_of_succ_le hk
        have hnw' : ¬ _ := fun h ↦ hnw ⟨k, hklt, h⟩
        rw [ih k hklt hnw']
        exact ihk (Nat.le_of_lt hklt)
    exact haux cnt (le_refl cnt)
  | parFor _ _ _ _ _ _ _ _ _ _ _ hother _ =>
    apply hother
    intro t ht hwt
    exact hnw ⟨t, ht, hwt⟩
  | call _ _ ih => exact ih hnw

/-- Any CREW PRAM execution is also a valid COMMON CRCW PRAM execution with identical outcome. -/
theorem Eval.toCommonCRCW {w : ℕ} {p : PRAMProg} {s s' : PRAMState} {W D : ℕ}
    {R T : ArrId × ℕ → Prop} (h : Eval .crew w p s s' W D R T) :
    Eval .commonCRCW w p s s' W D R T := by
  induction h with
  | skip s => exact .skip s
  | setReg hfit => exact .setReg hfit
  | copyArrReg d src s => exact .copyArrReg d src s
  | allocFill hlen hinit hwrite hother => exact .allocFill hlen hinit hwrite hother
  | parWrite hcnt hth hmode hwrite hother =>
    refine .parWrite hcnt hth ?_ hwrite hother
    intro t₁ ht₁ t₂ ht₂ ha₁ ha₂ hidx
    have heq : t₁ = t₂ := hmode t₁ ht₁ t₂ ht₂ ha₁ ha₂ hidx
    subst heq
    rfl
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | ifNz_true hfit hne _ ih => exact .ifNz_true hfit hne ih
  | ifNz_false hfit heq _ ih => exact .ifNz_false hfit heq ih
  | whileNz_false hfit heq => exact .whileNz_false hfit heq
  | whileNz_true hfit hne _ _ ih₁ ih₂ => exact .whileNz_true hfit hne ih₁ ih₂
  | forLoop hfit st W D R T hstart hidxFit _ ih =>
    exact .forLoop hfit st W D R T hstart hidxFit ih
  | parFor hfit st W D R T hidxFit _ hdw hdrw hw ho ih =>
    exact .parFor hfit st W D R T hidxFit ih hdw hdrw hw ho
  | call hargs _ ih => exact .call hargs ih

/-- `Eval` preserves `scope` and only increases `nextArr`. -/
theorem Eval.scope_and_nextArr {mode : PRAMMode} {w : ℕ} {p : PRAMProg}
    {s s' : PRAMState} {W D : ℕ} {R T : ArrId × ℕ → Prop}
    (h : Eval mode w p s s' W D R T) :
    s'.scope = s.scope ∧ s.nextArr ≤ s'.nextArr := by
  induction h with
  | skip _ => exact ⟨rfl, le_refl _⟩
  | setReg _ => exact ⟨rfl, le_refl _⟩
  | copyArrReg _ _ _ => exact ⟨rfl, le_refl _⟩
  | allocFill _ _ _ _ => exact ⟨rfl, Nat.le_succ _⟩
  | parWrite _ _ _ _ _ => exact ⟨rfl, le_refl _⟩
  | seq _ _ ih₁ ih₂ => exact ⟨ih₂.1.trans ih₁.1, ih₁.2.trans ih₂.2⟩
  | ifNz_true _ _ _ ih => exact ih
  | ifNz_false _ _ _ ih => exact ih
  | whileNz_false _ _ => exact ⟨rfl, le_refl _⟩
  | whileNz_true _ _ _ _ ih₁ ih₂ => exact ⟨ih₂.1.trans ih₁.1, ih₁.2.trans ih₂.2⟩
  | @forLoop _ countExpr _ s _ st _ _ _ _ hstart _ _ ih =>
    set cnt := countExpr.eval w s.mem s.arrEnv s.env
    have haux : ∀ k ≤ cnt, (st k).scope = s.scope ∧ s.nextArr ≤ (st k).nextArr := by
      intro k hk
      induction k with
      | zero => rw [hstart]; exact ⟨rfl, le_refl _⟩
      | succ k ihk =>
        have hklt : k < cnt := Nat.lt_of_succ_le hk
        have hstep := ih k hklt
        have hprev := ihk (Nat.le_of_lt hklt)
        exact ⟨hstep.1.trans hprev.1, hprev.2.trans hstep.2⟩
    exact haux cnt (le_refl cnt)
  | parFor _ _ _ _ _ _ _ _ _ _ _ _ _ => exact ⟨rfl, Nat.le_succ _⟩
  | call _ _ _ => exact ⟨rfl, Nat.le_succ _⟩

/-- Determinism of the PRAM operational semantics. -/
theorem Eval.unique {mode : PRAMMode} {w : ℕ} {p : PRAMProg} {s s₁ s₂ : PRAMState}
    {W₁ D₁ W₂ D₂ : ℕ} {R₁ T₁ R₂ T₂ : ArrId × ℕ → Prop}
    (h₁ : Eval mode w p s s₁ W₁ D₁ R₁ T₁) (h₂ : Eval mode w p s s₂ W₂ D₂ R₂ T₂) :
    s₁ = s₂ ∧ W₁ = W₂ ∧ D₁ = D₂ ∧ R₁ = R₂ ∧ T₁ = T₂ := by
  induction h₁ generalizing s₂ W₂ D₂ R₂ T₂ with
  | skip _ =>
    cases h₂
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | setReg _ =>
    cases h₂
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | copyArrReg _ _ _ =>
    cases h₂
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | @allocFill dstArr var lenExpr initExpr s mem'₁ _ _ hw₁ ho₁ =>
    cases h₂ with
    | @allocFill _ _ _ _ _ mem'₂ _ _ hw₂ ho₂ =>
      have hmem : mem'₁ = mem'₂ := by
        funext aid j
        by_cases hcond : aid = s.nextArr :: s.scope ∧ j < lenExpr.eval w s.mem s.arrEnv s.env
        · rw [hcond.1, hw₁ j hcond.2, hw₂ j hcond.2]
        · have hdisj : aid ≠ s.nextArr :: s.scope ∨ lenExpr.eval w s.mem s.arrEnv s.env ≤ j := by
            by_cases ha : aid = s.nextArr :: s.scope
            · right
              have hnj : ¬ j < lenExpr.eval w s.mem s.arrEnv s.env := fun hj ↦ hcond ⟨ha, hj⟩
              omega
            · left; exact ha
          rw [ho₁ aid j hdisj, ho₂ aid j hdisj]
      refine ⟨?_, rfl, rfl, rfl, rfl⟩
      ext <;> simp [hmem]
  | @parWrite var arrReg countExpr condExpr idxExpr valExpr s mem'₁ _ _ _ hw₁ ho₁ =>
    cases h₂ with
    | @parWrite _ _ _ _ _ _ _ mem'₂ _ _ _ hw₂ ho₂ =>
      have hmem : mem'₁ = mem'₂ := by
        funext aid j
        by_cases hcond : ∃ t < countExpr.eval w s.mem s.arrEnv s.env,
            condExpr.eval w s.mem s.arrEnv (Function.update s.env var t) ≠ 0 ∧
            idxExpr.eval w s.mem s.arrEnv (Function.update s.env var t) = j
        · by_cases ha : aid = s.arrEnv arrReg
          · rcases hcond with ⟨t, ht, hact, hidx⟩
            rw [ha, ← hidx, hw₁ t ht hact, hw₂ t ht hact]
          · rw [ho₁ aid j (Or.inl ha), ho₂ aid j (Or.inl ha)]
        · have hdisj : aid ≠ s.arrEnv arrReg ∨
              ∀ t < countExpr.eval w s.mem s.arrEnv s.env,
                condExpr.eval w s.mem s.arrEnv (Function.update s.env var t) ≠ 0 →
                idxExpr.eval w s.mem s.arrEnv (Function.update s.env var t) ≠ j := by
            right
            intro t ht hact hidx
            exact hcond ⟨t, ht, hact, hidx⟩
          rw [ho₁ aid j hdisj, ho₂ aid j hdisj]
      refine ⟨?_, rfl, rfl, rfl, rfl⟩
      ext <;> simp [hmem]
  | seq _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq h₂a h₂b =>
      rcases ih₁ h₂a with ⟨rfl, rfl, rfl, rfl, rfl⟩
      rcases ih₂ h₂b with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | ifNz_true _ hne _ ih =>
    cases h₂ with
    | ifNz_true _ _ h₂b =>
      rcases ih h₂b with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | ifNz_false _ heq _ => exact absurd heq hne
  | ifNz_false _ heq _ ih =>
    cases h₂ with
    | ifNz_true _ hne _ => exact absurd heq hne
    | ifNz_false _ _ h₂b =>
      rcases ih h₂b with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | whileNz_false _ heq =>
    cases h₂ with
    | whileNz_false _ _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | whileNz_true _ hne _ _ => exact absurd heq hne
  | whileNz_true _ hne _ _ ih₁ ih₂ =>
    cases h₂ with
    | whileNz_false _ heq => exact absurd heq hne
    | whileNz_true _ _ h₂a h₂b =>
      rcases ih₁ h₂a with ⟨rfl, rfl, rfl, rfl, rfl⟩
      rcases ih₂ h₂b with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | @forLoop _ countExpr _ s _ st₁ W₁ D₁ R₁ T₁ hst₁ _ _ ih =>
    cases h₂ with
    | @forLoop _ _ _ _ _ st₂ W₂ D₂ R₂ T₂ hst₂ _ hstep₂ =>
      set cnt := countExpr.eval w s.mem s.arrEnv s.env
      have hstEq : ∀ k ≤ cnt, st₁ k = st₂ k := by
        intro k hk
        induction k with
        | zero => rw [hst₁, hst₂]
        | succ k ihk =>
          have hklt : k < cnt := Nat.lt_of_succ_le hk
          have hprev := ihk (Nat.le_of_lt hklt)
          have h2k := hstep₂ k hklt
          rw [← hprev] at h2k
          exact (ih k hklt h2k).1
      have hWDRT : ∀ k < cnt, W₁ k = W₂ k ∧ D₁ k = D₂ k ∧ R₁ k = R₂ k ∧ T₁ k = T₂ k := by
        intro k hk
        have hprev := hstEq k (Nat.le_of_lt hk)
        have h2k := hstep₂ k hk
        rw [← hprev] at h2k
        rcases ih k hk h2k with ⟨_, hW, hD, hR, hT⟩
        exact ⟨hW, hD, hR, hT⟩
      refine ⟨hstEq cnt (le_refl cnt), ?_, ?_, ?_, ?_⟩
      · congr 1
        exact Finset.sum_congr rfl fun k hk ↦ (hWDRT k (Finset.mem_range.mp hk)).1
      · congr 1
        exact Finset.sum_congr rfl fun k hk ↦ (hWDRT k (Finset.mem_range.mp hk)).2.1
      · funext p
        apply propext
        constructor
        · rintro (hr | ⟨k, hk, hRk⟩)
          · exact Or.inl hr
          · exact Or.inr ⟨k, hk, (hWDRT k hk).2.2.1 ▸ hRk⟩
        · rintro (hr | ⟨k, hk, hRk⟩)
          · exact Or.inl hr
          · exact Or.inr ⟨k, hk, (hWDRT k hk).2.2.1.symm ▸ hRk⟩
      · funext p
        apply propext
        constructor
        · rintro ⟨k, hk, hTk⟩; exact ⟨k, hk, (hWDRT k hk).2.2.2 ▸ hTk⟩
        · rintro ⟨k, hk, hTk⟩; exact ⟨k, hk, (hWDRT k hk).2.2.2.symm ▸ hTk⟩
  | @parFor _ countExpr _ s mem'₁ _ st₁ W₁ D₁ R₁ T₁ _ _ _ _ hw₁ ho₁ ih =>
    cases h₂ with
    | @parFor _ _ _ _ mem'₂ _ st₂ W₂ D₂ R₂ T₂ _ hstep₂ _ _ hw₂ ho₂ =>
      set cnt := countExpr.eval w s.mem s.arrEnv s.env
      have hall : ∀ t < cnt,
          st₁ t = st₂ t ∧ W₁ t = W₂ t ∧ D₁ t = D₂ t ∧ R₁ t = R₂ t ∧ T₁ t = T₂ t :=
        fun t ht ↦ ih t ht (hstep₂ t ht)
      have hmem : mem'₁ = mem'₂ := by
        funext aid j
        by_cases hex : ∃ t < cnt, T₁ t (aid, j)
        · rcases hex with ⟨t, ht, hT1⟩
          rcases hall t ht with ⟨hst, _, _, _, hTeq⟩
          rw [hw₁ t ht aid j hT1, hw₂ t ht aid j (hTeq ▸ hT1), hst]
        · push Not at hex
          have hex₂ : ∀ t < cnt, ¬ T₂ t (aid, j) := fun t ht ↦ by
            rw [← (hall t ht).2.2.2.2]
            exact hex t ht
          rw [ho₁ aid j hex, ho₂ aid j hex₂]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · ext <;> simp [hmem]
      · congr 1
        exact Finset.sum_congr rfl fun t ht ↦ (hall t (Finset.mem_range.mp ht)).2.1
      · congr 1
        exact Finset.sup_congr rfl fun t ht ↦ (hall t (Finset.mem_range.mp ht)).2.2.1
      · funext p
        apply propext
        constructor
        · rintro (hr | ⟨t, ht, hR⟩)
          · exact Or.inl hr
          · exact Or.inr ⟨t, ht, (hall t ht).2.2.2.1 ▸ hR⟩
        · rintro (hr | ⟨t, ht, hR⟩)
          · exact Or.inl hr
          · exact Or.inr ⟨t, ht, (hall t ht).2.2.2.1.symm ▸ hR⟩
      · funext p
        apply propext
        constructor
        · rintro ⟨t, ht, hT⟩; exact ⟨t, ht, (hall t ht).2.2.2.2 ▸ hT⟩
        · rintro ⟨t, ht, hT⟩; exact ⟨t, ht, (hall t ht).2.2.2.2.symm ▸ hT⟩
  | call _ _ ih =>
    cases h₂ with
    | call _ h₂b =>
      rcases ih h₂b with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Fresh-array suffix predicate: `aid` was allocated inside scope `(scope, nextMin)`. -/
def AllocUnder (scope : List ℕ) (nextMin : ℕ) (aid : ArrId) : Prop :=
  ∃ pre k, nextMin ≤ k ∧ aid = pre ++ k :: scope

/-- Characterization of `AllocUnder` via scope suffix. -/
theorem allocUnder_iff {scope : List ℕ} {nextMin : ℕ} {aid : ArrId} :
    AllocUnder scope nextMin aid ↔ ∃ pre k, nextMin ≤ k ∧ aid = pre ++ k :: scope :=
  Iff.rfl

/-- Allocator suffix disjointness for distinct child scopes `t₁ ≠ t₂`. -/
theorem not_allocUnder_both_of_ne {scope : List ℕ} {t₁ t₂ : ℕ} (hne : t₁ ≠ t₂)
    {aid : ArrId} :
    ¬ (AllocUnder (t₁ :: scope) 0 aid ∧ AllocUnder (t₂ :: scope) 0 aid) := by
  rintro ⟨⟨pre₁, k₁, _, h₁⟩, ⟨pre₂, k₂, _, h₂⟩⟩
  have hEq : pre₁ ++ k₁ :: t₁ :: scope = pre₂ ++ k₂ :: t₂ :: scope := h₁.symm.trans h₂
  have hLen : (pre₁ ++ [k₁, t₁]) ++ scope = (pre₂ ++ [k₂, t₂]) ++ scope := by
    simpa [List.append_assoc] using hEq
  have hPre : pre₁ ++ [k₁, t₁] = pre₂ ++ [k₂, t₂] := List.append_cancel_right hLen
  have hLast : t₁ = t₂ := by
    have h := congrArg List.getLast? hPre
    simpa using h
  exact hne hLast

/-- Constructive existence lemma for `allocFill` (builds the updated memory automatically). -/
theorem Eval.allocFill_exists {mode : PRAMMode} {w dstArr var : ℕ}
    {lenExpr initExpr : WExpr} {s : PRAMState}
    (hlen : lenExpr.Fits w s.mem s.arrEnv s.env)
    (hinit : ∀ i < lenExpr.eval w s.mem s.arrEnv s.env,
      i < 2 ^ w ∧ initExpr.Fits w s.mem s.arrEnv (Function.update s.env var i)) :
    ∃ mem' : Mem,
      Eval mode w (.allocFill dstArr var lenExpr initExpr) s
        { s with
          mem := mem'
          arrEnv := Function.update s.arrEnv dstArr (s.nextArr :: s.scope)
          nextArr := s.nextArr + 1 }
        (lenExpr.cost + max 1 (lenExpr.eval w s.mem s.arrEnv s.env) * (initExpr.cost + 1))
        (lenExpr.cost + initExpr.cost + 1)
        (fun p ↦ lenExpr.Reads w s.mem s.arrEnv s.env p ∨
          ∃ i < lenExpr.eval w s.mem s.arrEnv s.env,
            initExpr.Reads w s.mem s.arrEnv (Function.update s.env var i) p)
        (fun p ↦ p.1 = s.nextArr :: s.scope ∧ p.2 < lenExpr.eval w s.mem s.arrEnv s.env) ∧
      (∀ i < lenExpr.eval w s.mem s.arrEnv s.env,
        mem' (s.nextArr :: s.scope) i =
          initExpr.eval w s.mem s.arrEnv (Function.update s.env var i)) ∧
      (∀ aid j,
        (aid ≠ s.nextArr :: s.scope ∨ lenExpr.eval w s.mem s.arrEnv s.env ≤ j) →
        mem' aid j = s.mem aid j) := by
  classical
  let len := lenExpr.eval w s.mem s.arrEnv s.env
  let mem' : Mem := fun aid j ↦
    if aid = s.nextArr :: s.scope ∧ j < len then
      initExpr.eval w s.mem s.arrEnv (Function.update s.env var j)
    else s.mem aid j
  have hw : ∀ i < len, mem' (s.nextArr :: s.scope) i =
      initExpr.eval w s.mem s.arrEnv (Function.update s.env var i) := by
    intro i hi
    simp [mem', hi]
  have ho : ∀ aid j, (aid ≠ s.nextArr :: s.scope ∨ len ≤ j) → mem' aid j = s.mem aid j := by
    intro aid j h
    have hnot : ¬ (aid = s.nextArr :: s.scope ∧ j < len) := by
      rintro ⟨ha, hj⟩
      rcases h with hne | hle
      · exact hne ha
      · omega
    simp [mem', hnot]
  exact ⟨mem', .allocFill hlen hinit hw ho, hw, ho⟩

/-- Constructive existence lemma for `parWrite` (builds the updated memory automatically). -/
theorem Eval.parWrite_exists {mode : PRAMMode} {w var arrReg : ℕ}
    {countExpr condExpr idxExpr valExpr : WExpr} {s : PRAMState}
    (hcnt : countExpr.Fits w s.mem s.arrEnv s.env)
    (hthreads : ∀ t < countExpr.eval w s.mem s.arrEnv s.env,
      t < 2 ^ w ∧
      condExpr.Fits w s.mem s.arrEnv (Function.update s.env var t) ∧
      (condExpr.eval w s.mem s.arrEnv (Function.update s.env var t) ≠ 0 →
        idxExpr.Fits w s.mem s.arrEnv (Function.update s.env var t) ∧
        valExpr.Fits w s.mem s.arrEnv (Function.update s.env var t)))
    (hmode : ∀ t₁ < countExpr.eval w s.mem s.arrEnv s.env,
      ∀ t₂ < countExpr.eval w s.mem s.arrEnv s.env,
      condExpr.eval w s.mem s.arrEnv (Function.update s.env var t₁) ≠ 0 →
      condExpr.eval w s.mem s.arrEnv (Function.update s.env var t₂) ≠ 0 →
      idxExpr.eval w s.mem s.arrEnv (Function.update s.env var t₁) =
        idxExpr.eval w s.mem s.arrEnv (Function.update s.env var t₂) →
      match mode with
      | .crew => t₁ = t₂
      | .commonCRCW =>
          valExpr.eval w s.mem s.arrEnv (Function.update s.env var t₁) =
            valExpr.eval w s.mem s.arrEnv (Function.update s.env var t₂)) :
    ∃ mem' : Mem,
      Eval mode w (.parWrite var countExpr condExpr arrReg idxExpr valExpr) s
        { s with mem := mem' }
        (countExpr.cost + max 1 (countExpr.eval w s.mem s.arrEnv s.env) *
          (1 + condExpr.cost + idxExpr.cost + valExpr.cost))
        (countExpr.cost + 1 + condExpr.cost + idxExpr.cost + valExpr.cost)
        (fun p ↦ countExpr.Reads w s.mem s.arrEnv s.env p ∨
          ∃ t < countExpr.eval w s.mem s.arrEnv s.env,
            condExpr.Reads w s.mem s.arrEnv (Function.update s.env var t) p ∨
            (condExpr.eval w s.mem s.arrEnv (Function.update s.env var t) ≠ 0 ∧
              (idxExpr.Reads w s.mem s.arrEnv (Function.update s.env var t) p ∨
               valExpr.Reads w s.mem s.arrEnv (Function.update s.env var t) p)))
        (fun p ↦ p.1 = s.arrEnv arrReg ∧
          ∃ t < countExpr.eval w s.mem s.arrEnv s.env,
            condExpr.eval w s.mem s.arrEnv (Function.update s.env var t) ≠ 0 ∧
            idxExpr.eval w s.mem s.arrEnv (Function.update s.env var t) = p.2) ∧
      (∀ t < countExpr.eval w s.mem s.arrEnv s.env,
        condExpr.eval w s.mem s.arrEnv (Function.update s.env var t) ≠ 0 →
        mem' (s.arrEnv arrReg)
          (idxExpr.eval w s.mem s.arrEnv (Function.update s.env var t)) =
          valExpr.eval w s.mem s.arrEnv (Function.update s.env var t)) ∧
      (∀ aid j,
        (aid ≠ s.arrEnv arrReg ∨
          ∀ t < countExpr.eval w s.mem s.arrEnv s.env,
            condExpr.eval w s.mem s.arrEnv (Function.update s.env var t) ≠ 0 →
            idxExpr.eval w s.mem s.arrEnv (Function.update s.env var t) ≠ j) →
        mem' aid j = s.mem aid j) := by
  classical
  let cnt := countExpr.eval w s.mem s.arrEnv s.env
  let mem' : Mem := fun aid j ↦
    if h : aid = s.arrEnv arrReg ∧
        ∃ t < cnt, condExpr.eval w s.mem s.arrEnv (Function.update s.env var t) ≠ 0 ∧
          idxExpr.eval w s.mem s.arrEnv (Function.update s.env var t) = j then
      valExpr.eval w s.mem s.arrEnv (Function.update s.env var (Classical.choose h.2))
    else s.mem aid j
  have hw : ∀ t < cnt,
      condExpr.eval w s.mem s.arrEnv (Function.update s.env var t) ≠ 0 →
      mem' (s.arrEnv arrReg)
        (idxExpr.eval w s.mem s.arrEnv (Function.update s.env var t)) =
        valExpr.eval w s.mem s.arrEnv (Function.update s.env var t) := by
    intro t ht hact
    have hex : s.arrEnv arrReg = s.arrEnv arrReg ∧
        ∃ t' < cnt, condExpr.eval w s.mem s.arrEnv (Function.update s.env var t') ≠ 0 ∧
          idxExpr.eval w s.mem s.arrEnv (Function.update s.env var t') =
            idxExpr.eval w s.mem s.arrEnv (Function.update s.env var t) :=
      ⟨rfl, t, ht, hact, rfl⟩
    have hmemEq : mem' (s.arrEnv arrReg)
        (idxExpr.eval w s.mem s.arrEnv (Function.update s.env var t)) =
        valExpr.eval w s.mem s.arrEnv (Function.update s.env var (Classical.choose hex.2)) := by
      simp [mem', hex]
    rw [hmemEq]
    have hspec := Classical.choose_spec hex.2
    have hm := hmode (Classical.choose hex.2) hspec.1 t ht hspec.2.1 hact hspec.2.2
    cases mode with
    | crew => rw [hm]
    | commonCRCW => exact hm
  have ho : ∀ aid j,
      (aid ≠ s.arrEnv arrReg ∨
        ∀ t < cnt, condExpr.eval w s.mem s.arrEnv (Function.update s.env var t) ≠ 0 →
          idxExpr.eval w s.mem s.arrEnv (Function.update s.env var t) ≠ j) →
      mem' aid j = s.mem aid j := by
    intro aid j h
    have hnot : ¬ (aid = s.arrEnv arrReg ∧
        ∃ t < cnt, condExpr.eval w s.mem s.arrEnv (Function.update s.env var t) ≠ 0 ∧
          idxExpr.eval w s.mem s.arrEnv (Function.update s.env var t) = j) := by
      rintro ⟨ha, t, ht, hact, hidx⟩
      rcases h with hne | hall
      · exact hne ha
      · exact hall t ht hact hidx
    simp [mem', hnot]
  exact ⟨mem', .parWrite hcnt hthreads hmode hw ho, hw, ho⟩

/-- Compositional invariant rule for sequential `forLoop` execution. -/
theorem Eval.forLoop_of_inv {mode : PRAMMode} {w var : ℕ}
    {countExpr : WExpr} {body : PRAMProg} {s : PRAMState}
    (hfit : countExpr.Fits w s.mem s.arrEnv s.env)
    (Inv : ℕ → PRAMState → Prop)
    (Wbound Dbound : ℕ → ℕ)
    (Rbound Tbound : ℕ → ArrId × ℕ → Prop)
    (h0 : Inv 0 s)
    (hstep : ∀ i < countExpr.eval w s.mem s.arrEnv s.env, ∀ st, Inv i st →
      i < 2 ^ w ∧
      ∃ st' W D R T,
        Eval mode w body (st.setReg var i) st' W D R T ∧
        Inv (i + 1) st' ∧ W ≤ Wbound i ∧ D ≤ Dbound i ∧
        (∀ p, R p → Rbound i p) ∧ (∀ p, T p → Tbound i p)) :
    ∃ stFinal W D R T,
      Eval mode w (.forLoop var countExpr body) s stFinal W D R T ∧
      Inv (countExpr.eval w s.mem s.arrEnv s.env) stFinal ∧
      W ≤ countExpr.cost + 1 +
        ∑ i ∈ Finset.range (countExpr.eval w s.mem s.arrEnv s.env), Wbound i ∧
      D ≤ countExpr.cost + 1 +
        ∑ i ∈ Finset.range (countExpr.eval w s.mem s.arrEnv s.env), Dbound i ∧
      (∀ p, R p → countExpr.Reads w s.mem s.arrEnv s.env p ∨
        ∃ i < countExpr.eval w s.mem s.arrEnv s.env, Rbound i p) ∧
      (∀ p, T p → ∃ i < countExpr.eval w s.mem s.arrEnv s.env, Tbound i p) := by
  classical
  set cnt := countExpr.eval w s.mem s.arrEnv s.env
  have hbuild : ∀ k ≤ cnt,
      ∃ (st : ℕ → PRAMState) (W D : ℕ → ℕ) (R T : ℕ → ArrId × ℕ → Prop),
        st 0 = s ∧ Inv k (st k) ∧
        ∀ i < k, i < 2 ^ w ∧
          Eval mode w body ((st i).setReg var i) (st (i + 1)) (W i) (D i) (R i) (T i) ∧
          W i ≤ Wbound i ∧ D i ≤ Dbound i ∧
          (∀ p, R i p → Rbound i p) ∧ (∀ p, T i p → Tbound i p) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨fun _ ↦ s, fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ False, fun _ _ ↦ False,
        rfl, h0, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      rcases ih (Nat.le_of_lt hk) with ⟨st, W, D, R, T, hst0, hInvk, hprev⟩
      rcases hstep k hk (st k) hInvk with
        ⟨hklt, st', Wk, Dk, Rk, Tk, heval, hInvk1, hWk, hDk, hRk, hTk⟩
      refine ⟨fun j ↦ if j = k + 1 then st' else st j,
        fun j ↦ if j = k then Wk else W j,
        fun j ↦ if j = k then Dk else D j,
        fun j ↦ if j = k then Rk else R j,
        fun j ↦ if j = k then Tk else T j,
        ?_, ?_, ?_⟩
      · simp [hst0]
      · simp [hInvk1]
      · intro i hi
        by_cases hik : i = k
        · subst hik
          have hne : i ≠ i + 1 := Nat.ne_of_lt (Nat.lt_succ_self i)
          simp only [hne, ite_false, ite_true]
          exact ⟨hklt, heval, hWk, hDk, hRk, hTk⟩
        · have hilt : i < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hik
          have hne1 : i ≠ k + 1 := by omega
          have hne2 : i + 1 ≠ k + 1 := by omega
          simpa [hik, hne1, hne2] using hprev i hilt
  rcases hbuild cnt (le_refl cnt) with ⟨st, W, D, R, T, hst0, hInvc, hall⟩
  refine ⟨st cnt,
    countExpr.cost + 1 + ∑ i ∈ Finset.range cnt, W i,
    countExpr.cost + 1 + ∑ i ∈ Finset.range cnt, D i,
    fun p ↦ countExpr.Reads w s.mem s.arrEnv s.env p ∨ ∃ i < cnt, R i p,
    fun p ↦ ∃ i < cnt, T i p,
    .forLoop hfit st W D R T hst0 (fun i hi ↦ (hall i hi).1) (fun i hi ↦ (hall i hi).2.1),
    hInvc, ?_, ?_, ?_, ?_⟩
  · exact Nat.add_le_add_left
      (Finset.sum_le_sum fun i hi ↦ (hall i (Finset.mem_range.mp hi)).2.2.1) _
  · exact Nat.add_le_add_left
      (Finset.sum_le_sum fun i hi ↦ (hall i (Finset.mem_range.mp hi)).2.2.2.1) _
  · rintro p (hr | ⟨i, hi, hRi⟩)
    · exact Or.inl hr
    · exact Or.inr ⟨i, hi, (hall i hi).2.2.2.2.1 p hRi⟩
  · rintro p ⟨i, hi, hTi⟩
    exact ⟨i, hi, (hall i hi).2.2.2.2.2 p hTi⟩

/-- Compositional rule for fork-join `parFor` execution. -/
theorem Eval.parFor_of_spec {mode : PRAMMode} {w var : ℕ}
    {countExpr : WExpr} {body : PRAMProg} {s : PRAMState}
    (hfit : countExpr.Fits w s.mem s.arrEnv s.env)
    (Post : ℕ → PRAMState → Prop)
    (Wbound Dbound : ℕ → ℕ)
    (Rbound Tbound : ℕ → ArrId × ℕ → Prop)
    (hstep : ∀ t < countExpr.eval w s.mem s.arrEnv s.env,
      t < 2 ^ w ∧
      ∃ st' W D R T,
        Eval mode w body
          { s with
            env := Function.update s.env var t
            scope := t :: s.nextArr :: s.scope
            nextArr := 0 }
          st' W D R T ∧
        Post t st' ∧ W ≤ Wbound t ∧ D ≤ Dbound t ∧
        (∀ p, R p → Rbound t p) ∧ (∀ p, T p → Tbound t p))
    (hdisjW : ∀ t₁ < countExpr.eval w s.mem s.arrEnv s.env,
      ∀ t₂ < countExpr.eval w s.mem s.arrEnv s.env,
      t₁ ≠ t₂ → ∀ p, ¬ (Tbound t₁ p ∧ Tbound t₂ p))
    (hdisjRW : ∀ t₁ < countExpr.eval w s.mem s.arrEnv s.env,
      ∀ t₂ < countExpr.eval w s.mem s.arrEnv s.env,
      t₁ ≠ t₂ → ∀ p, ¬ (Rbound t₁ p ∧ Tbound t₂ p)) :
    ∃ (mem' : Mem) (st : ℕ → PRAMState) (W D : ℕ) (R T : ArrId × ℕ → Prop),
      Eval mode w (.parFor var countExpr body) s
        { s with mem := mem', nextArr := s.nextArr + 1 } W D R T ∧
      (∀ t < countExpr.eval w s.mem s.arrEnv s.env, Post t (st t)) ∧
      (∀ t < countExpr.eval w s.mem s.arrEnv s.env,
        ∀ aid j, Tbound t (aid, j) → mem' aid j = (st t).mem aid j) ∧
      (∀ aid j,
        (∀ t < countExpr.eval w s.mem s.arrEnv s.env, ¬ Tbound t (aid, j)) →
        mem' aid j = s.mem aid j) ∧
      W ≤ countExpr.cost + 1 +
        ∑ t ∈ Finset.range (countExpr.eval w s.mem s.arrEnv s.env), Wbound t ∧
      D ≤ countExpr.cost + 1 +
        (Finset.range (countExpr.eval w s.mem s.arrEnv s.env)).sup Dbound ∧
      (∀ p, R p → countExpr.Reads w s.mem s.arrEnv s.env p ∨
        ∃ t < countExpr.eval w s.mem s.arrEnv s.env, Rbound t p) ∧
      (∀ p, T p → ∃ t < countExpr.eval w s.mem s.arrEnv s.env, Tbound t p) := by
  classical
  set cnt := countExpr.eval w s.mem s.arrEnv s.env
  let pick (t : ℕ) :
      { q : PRAMState × ℕ × ℕ × (ArrId × ℕ → Prop) × (ArrId × ℕ → Prop) //
        t < cnt →
        Eval mode w body
          { s with
            env := Function.update s.env var t
            scope := t :: s.nextArr :: s.scope
            nextArr := 0 }
          q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 ∧
        Post t q.1 ∧ q.2.1 ≤ Wbound t ∧ q.2.2.1 ≤ Dbound t ∧
        (∀ p, q.2.2.2.1 p → Rbound t p) ∧ (∀ p, q.2.2.2.2 p → Tbound t p) } :=
    if ht : t < cnt then
      let hex := (hstep t ht).2
      ⟨(Classical.choose hex,
        Classical.choose (Classical.choose_spec hex),
        Classical.choose (Classical.choose_spec (Classical.choose_spec hex)),
        Classical.choose (Classical.choose_spec
          (Classical.choose_spec (Classical.choose_spec hex))),
        Classical.choose (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (Classical.choose_spec hex))))),
       fun _ ↦ Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
         (Classical.choose_spec (Classical.choose_spec hex))))⟩
    else
      ⟨(s, 0, 0, fun _ ↦ False, fun _ ↦ False), fun h ↦ absurd h ht⟩
  let st (t : ℕ) := (pick t).val.1
  let Wt (t : ℕ) := (pick t).val.2.1
  let Dt (t : ℕ) := (pick t).val.2.2.1
  let Rt (t : ℕ) := (pick t).val.2.2.2.1
  let Tt (t : ℕ) := (pick t).val.2.2.2.2
  have hspec : ∀ t < cnt,
      Eval mode w body
        { s with
          env := Function.update s.env var t
          scope := t :: s.nextArr :: s.scope
          nextArr := 0 }
        (st t) (Wt t) (Dt t) (Rt t) (Tt t) ∧
      Post t (st t) ∧ Wt t ≤ Wbound t ∧ Dt t ≤ Dbound t ∧
      (∀ p, Rt t p → Rbound t p) ∧ (∀ p, Tt t p → Tbound t p) :=
    fun t ht ↦ (pick t).property ht
  have hdw : ∀ t₁ < cnt, ∀ t₂ < cnt, t₁ ≠ t₂ → ∀ p, ¬ (Tt t₁ p ∧ Tt t₂ p) := by
    intro t₁ ht₁ t₂ ht₂ hne p ⟨h1, h2⟩
    exact hdisjW t₁ ht₁ t₂ ht₂ hne p
      ⟨(hspec t₁ ht₁).2.2.2.2.2 p h1, (hspec t₂ ht₂).2.2.2.2.2 p h2⟩
  have hdrw : ∀ t₁ < cnt, ∀ t₂ < cnt, t₁ ≠ t₂ → ∀ p, ¬ (Rt t₁ p ∧ Tt t₂ p) := by
    intro t₁ ht₁ t₂ ht₂ hne p ⟨h1, h2⟩
    exact hdisjRW t₁ ht₁ t₂ ht₂ hne p
      ⟨(hspec t₁ ht₁).2.2.2.2.1 p h1, (hspec t₂ ht₂).2.2.2.2.2 p h2⟩
  let mem' : Mem := fun aid j ↦
    if h : ∃ t < cnt, Tt t (aid, j) then (st (Classical.choose h)).mem aid j else s.mem aid j
  have hw : ∀ t < cnt, ∀ aid j, Tt t (aid, j) → mem' aid j = (st t).mem aid j := by
    intro t ht aid j hT
    have hex : ∃ t' < cnt, Tt t' (aid, j) := ⟨t, ht, hT⟩
    have hmemEq : mem' aid j = (st (Classical.choose hex)).mem aid j := by
      simp [mem', hex]
    rw [hmemEq]
    have hc := Classical.choose_spec hex
    by_cases heq : Classical.choose hex = t
    · rw [heq]
    · exact absurd ⟨hc.2, hT⟩ (hdw (Classical.choose hex) hc.1 t ht heq (aid, j))
  have ho : ∀ aid j, (∀ t < cnt, ¬ Tt t (aid, j)) → mem' aid j = s.mem aid j := by
    intro aid j h
    have hnot : ¬ ∃ t < cnt, Tt t (aid, j) := by
      rintro ⟨t, ht, hT⟩; exact h t ht hT
    simp [mem', hnot]
  have hwBound : ∀ t < cnt, ∀ aid j, Tbound t (aid, j) → mem' aid j = (st t).mem aid j := by
    intro t ht aid j hTb
    by_cases hT : Tt t (aid, j)
    · exact hw t ht aid j hT
    · have hnone : ∀ t' < cnt, ¬ Tt t' (aid, j) := by
        intro t' ht' hTt'
        by_cases heq : t' = t
        · exact hT (heq ▸ hTt')
        · exact hdisjW t' ht' t ht heq (aid, j) ⟨(hspec t' ht').2.2.2.2.2 _ hTt', hTb⟩
      rw [ho aid j hnone, Eval.mem_eq_of_not_writes (hspec t ht).1 hT]
  have hoBound : ∀ aid j, (∀ t < cnt, ¬ Tbound t (aid, j)) → mem' aid j = s.mem aid j := by
    intro aid j h
    exact ho aid j fun t ht hT ↦ h t ht ((hspec t ht).2.2.2.2.2 _ hT)
  refine ⟨mem', st,
    countExpr.cost + 1 + ∑ t ∈ Finset.range cnt, Wt t,
    countExpr.cost + 1 + (Finset.range cnt).sup Dt,
    fun p ↦ countExpr.Reads w s.mem s.arrEnv s.env p ∨ ∃ t < cnt, Rt t p,
    fun p ↦ ∃ t < cnt, Tt t p,
    .parFor hfit st Wt Dt Rt Tt (fun t ht ↦ (hstep t ht).1) (fun t ht ↦ (hspec t ht).1)
      hdw hdrw hw ho,
    fun t ht ↦ (hspec t ht).2.1,
    hwBound, hoBound, ?_, ?_, ?_, ?_⟩
  · exact Nat.add_le_add_left
      (Finset.sum_le_sum fun t ht ↦ (hspec t (Finset.mem_range.mp ht)).2.2.1) _
  · exact Nat.add_le_add_left
      (Finset.sup_mono_fun fun t ht ↦ (hspec t (Finset.mem_range.mp ht)).2.2.2.1) _
  · rintro p (hr | ⟨t, ht, hR⟩)
    · exact Or.inl hr
    · exact Or.inr ⟨t, ht, (hspec t ht).2.2.2.2.1 p hR⟩
  · rintro p ⟨t, ht, hT⟩
    exact ⟨t, ht, (hspec t ht).2.2.2.2.2 p hT⟩

/-- Every memory write performed by `Eval` targets either a pre-existing array handle reachable
from `arrEnv` or a freshly allocated array with suffix `k :: s.scope` (`s.nextArr ≤ k`). -/
theorem Eval.writes_arr_in_or_fresh {mode : PRAMMode} {w : ℕ} {p : PRAMProg}
    {s s' : PRAMState} {W D : ℕ} {R T : ArrId × ℕ → Prop}
    (h : Eval mode w p s s' W D R T) :
    (∀ r, (∃ r₀, s'.arrEnv r = s.arrEnv r₀) ∨ AllocUnder s.scope s.nextArr (s'.arrEnv r)) ∧
    (∀ aid j, T (aid, j) →
      (∃ r₀, aid = s.arrEnv r₀) ∨ AllocUnder s.scope s.nextArr aid) := by
  induction h with
  | skip _ => exact ⟨fun r ↦ Or.inl ⟨r, rfl⟩, fun _ _ h ↦ False.elim h⟩
  | setReg _ => exact ⟨fun r ↦ Or.inl ⟨r, rfl⟩, fun _ _ h ↦ False.elim h⟩
  | copyArrReg dst src s =>
    refine ⟨fun r ↦ ?_, fun _ _ h ↦ False.elim h⟩
    by_cases hr : r = dst
    · subst hr; exact Or.inl ⟨src, by simp [PRAMState.setArr]⟩
    · exact Or.inl ⟨r, by simp [PRAMState.setArr, hr]⟩
  | @allocFill dstArr _ _ _ s _ _ _ _ _ =>
    refine ⟨fun r ↦ ?_, fun aid j hT ↦ ?_⟩
    · by_cases hr : r = dstArr
      · subst hr; right; exact ⟨[], s.nextArr, le_refl _, by simp⟩
      · left; exact ⟨r, by simp [hr]⟩
    · right; exact ⟨[], s.nextArr, le_refl _, hT.1⟩
  | @parWrite _ arrReg _ _ _ _ s _ _ _ _ _ _ =>
    exact ⟨fun r ↦ Or.inl ⟨r, rfl⟩, fun aid j hT ↦ Or.inl ⟨arrReg, hT.1⟩⟩
  | seq h₁ _ ih₁ ih₂ =>
    have hsn₁ := Eval.scope_and_nextArr h₁
    refine ⟨fun r ↦ ?_, fun aid j hT ↦ ?_⟩
    · rcases ih₂.1 r with ⟨r₁, hr₁⟩ | ⟨pre, k, hk, haid⟩
      · rw [hr₁]; exact ih₁.1 r₁
      · right; exact ⟨pre, k, hsn₁.2.trans hk, by rwa [← hsn₁.1]⟩
    · rcases hT with hT₁ | hT₂
      · exact ih₁.2 aid j hT₁
      · rcases ih₂.2 aid j hT₂ with ⟨r₁, hr₁⟩ | ⟨pre, k, hk, haid⟩
        · rw [hr₁]; exact ih₁.1 r₁
        · right; exact ⟨pre, k, hsn₁.2.trans hk, by rwa [← hsn₁.1]⟩
  | ifNz_true _ _ _ ih => exact ih
  | ifNz_false _ _ _ ih => exact ih
  | whileNz_false _ _ => exact ⟨fun r ↦ Or.inl ⟨r, rfl⟩, fun _ _ h ↦ False.elim h⟩
  | whileNz_true _ _ h₁ _ ih₁ ih₂ =>
    have hsn₁ := Eval.scope_and_nextArr h₁
    refine ⟨fun r ↦ ?_, fun aid j hT ↦ ?_⟩
    · rcases ih₂.1 r with ⟨r₁, hr₁⟩ | ⟨pre, k, hk, haid⟩
      · rw [hr₁]; exact ih₁.1 r₁
      · right; exact ⟨pre, k, hsn₁.2.trans hk, by rwa [← hsn₁.1]⟩
    · rcases hT with hT₁ | hT₂
      · exact ih₁.2 aid j hT₁
      · rcases ih₂.2 aid j hT₂ with ⟨r₁, hr₁⟩ | ⟨pre, k, hk, haid⟩
        · rw [hr₁]; exact ih₁.1 r₁
        · right; exact ⟨pre, k, hsn₁.2.trans hk, by rwa [← hsn₁.1]⟩
  | @forLoop _ countExpr _ s _ st _ _ _ T hstart _ hstep ih =>
    set cnt := countExpr.eval w s.mem s.arrEnv s.env
    have haux : ∀ k ≤ cnt,
        ((st k).scope = s.scope ∧ s.nextArr ≤ (st k).nextArr) ∧
        (∀ r, (∃ r₀, (st k).arrEnv r = s.arrEnv r₀) ∨
          AllocUnder s.scope s.nextArr ((st k).arrEnv r)) ∧
        (∀ i < k, ∀ aid j, T i (aid, j) →
          (∃ r₀, aid = s.arrEnv r₀) ∨ AllocUnder s.scope s.nextArr aid) := by
      intro k hk
      induction k with
      | zero =>
        rw [hstart]
        exact ⟨⟨rfl, le_refl _⟩, fun r ↦ Or.inl ⟨r, rfl⟩, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
      | succ k ihk =>
        have hklt : k < cnt := Nat.lt_of_succ_le hk
        rcases ihk (Nat.le_of_lt hklt) with ⟨⟨hsc, hnx⟩, harrk, hTk⟩
        have hstep_sn := Eval.scope_and_nextArr (hstep k hklt)
        have hstep_ih := ih k hklt
        refine ⟨⟨hstep_sn.1.trans hsc, hnx.trans hstep_sn.2⟩, fun r ↦ ?_, fun i hi aid j hTi ↦ ?_⟩
        · rcases hstep_ih.1 r with ⟨r₁, hr₁⟩ | ⟨pre, m, hm, haid⟩
          · rw [hr₁]; exact harrk r₁
          · right; exact ⟨pre, m, hnx.trans hm, by rwa [← hsc]⟩
        · by_cases hik : i = k
          · subst hik
            rcases hstep_ih.2 aid j hTi with ⟨r₁, hr₁⟩ | ⟨pre, m, hm, haid⟩
            · rw [hr₁]; exact harrk r₁
            · right; exact ⟨pre, m, hnx.trans hm, by rwa [← hsc]⟩
          · exact hTk i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hik) aid j hTi
    rcases haux cnt (le_refl cnt) with ⟨_, harr, hTall⟩
    exact ⟨harr, fun aid j ⟨i, hi, hTi⟩ ↦ hTall i hi aid j hTi⟩
  | @parFor _ _ _ s _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    refine ⟨fun r ↦ Or.inl ⟨r, rfl⟩, fun aid j ⟨t, ht, hTt⟩ ↦ ?_⟩
    rcases (ih t ht).2 aid j hTt with ⟨r₀, hr₀⟩ | ⟨pre, k, _, haid⟩
    · exact Or.inl ⟨r₀, hr₀⟩
    · right
      refine ⟨pre ++ [k, t], s.nextArr, le_refl _, ?_⟩
      simpa [List.append_assoc] using haid
  | @call _ arrArgs _ retArrs _ s sBody _ _ _ _ _ _ ih =>
    have hwriteRegs_mem : ∀ (f : ℕ → ArrId) (ks : List ℕ) (vs : List ArrId) (r : ℕ),
        (∃ r₀, writeRegs f ks vs r = f r₀) ∨ writeRegs f ks vs r ∈ vs := by
      intro f ks vs
      induction ks generalizing f vs with
      | nil => intro r; exact Or.inl ⟨r, rfl⟩
      | cons k ks ihks =>
        cases vs with
        | nil => intro r; exact Or.inl ⟨r, rfl⟩
        | cons v vs =>
          intro r
          rcases ihks (Function.update f k v) vs r with ⟨r₀, hr₀⟩ | hmem
          · by_cases hEq : r₀ = k
            · subst hEq; right; simp [writeRegs, hr₀]
            · left; exact ⟨r₀, by simp [writeRegs, hr₀, hEq]⟩
          · right; exact List.mem_cons_of_mem v hmem
    have hfromCallee : ∀ aid,
        ((∃ r₀, aid = s.arrEnv (arrArgs.getD r₀ 0)) ∨ AllocUnder (s.nextArr :: s.scope) 0 aid) →
        (∃ r₀, aid = s.arrEnv r₀) ∨ AllocUnder s.scope s.nextArr aid := by
      intro aid h
      rcases h with ⟨r₀, hr₀⟩ | ⟨pre, k, _, haid⟩
      · exact Or.inl ⟨arrArgs.getD r₀ 0, hr₀⟩
      · right; refine ⟨pre ++ [k], s.nextArr, le_refl _, ?_⟩
        simpa [List.append_assoc] using haid
    refine ⟨fun r ↦ ?_, fun aid j hT ↦ hfromCallee aid (ih.2 aid j hT)⟩
    rcases hwriteRegs_mem s.arrEnv retArrs
      ((List.range retArrs.length).map sBody.arrEnv) r with ⟨r₀, hr₀⟩ | hmem
    · exact Or.inl ⟨r₀, hr₀⟩
    · rcases List.mem_map.mp hmem with ⟨k, _, hk⟩
      dsimp only
      rw [← hk]
      exact hfromCallee _ (ih.1 k)

/-- Compositional variant rule for `whileNz` terminating in at most `fuel` iterations. -/
theorem Eval.whileNz_of_variant {mode : PRAMMode} {w : ℕ}
    {cond : WExpr} {body : PRAMProg}
    (Inv : ℕ → PRAMState → Prop)
    (Wstep Dstep : ℕ)
    (Rbound Tbound : ArrId × ℕ → Prop)
    (hstep : ∀ k st, Inv k st →
      cond.Fits w st.mem st.arrEnv st.env ∧
      (∀ p, cond.Reads w st.mem st.arrEnv st.env p → Rbound p) ∧
      ((k = 0 → cond.eval w st.mem st.arrEnv st.env = 0) ∧
       (∀ k', k = k' + 1 →
         cond.eval w st.mem st.arrEnv st.env ≠ 0 ∧
         ∃ st' W D R T,
           Eval mode w body st st' W D R T ∧
           Inv k' st' ∧ W ≤ Wstep ∧ D ≤ Dstep ∧
           (∀ p, R p → Rbound p) ∧ (∀ p, T p → Tbound p)))) :
    ∀ k s, Inv k s →
      ∃ stFinal W D R T,
        Eval mode w (.whileNz cond body) s stFinal W D R T ∧
        Inv 0 stFinal ∧
        W ≤ (k + 1) * cond.cost + k * Wstep ∧
        D ≤ (k + 1) * cond.cost + k * Dstep ∧
        (∀ p, R p → Rbound p) ∧ (∀ p, T p → Tbound p) := by
  intro k
  induction k with
  | zero =>
    intro s hs
    rcases hstep 0 s hs with ⟨hfit, hrc, hz, _⟩
    exact ⟨s, cond.cost, cond.cost, cond.Reads w s.mem s.arrEnv s.env, fun _ ↦ False,
      .whileNz_false hfit (hz rfl), hs, by omega, by omega, hrc, fun _ h ↦ False.elim h⟩
  | succ k ih =>
    intro s hs
    rcases hstep (k + 1) s hs with ⟨hfit, hrc, _, hsucc⟩
    rcases hsucc k rfl with ⟨hne, s₁, W₁, D₁, R₁, T₁, hbody, hs₁, hW₁, hD₁, hR₁, hT₁⟩
    rcases ih s₁ hs₁ with ⟨s₂, W₂, D₂, R₂, T₂, hrest, hs₂, hW₂, hD₂, hR₂, hT₂⟩
    refine ⟨s₂, cond.cost + W₁ + W₂, cond.cost + D₁ + D₂,
      fun p ↦ cond.Reads w s.mem s.arrEnv s.env p ∨ R₁ p ∨ R₂ p,
      fun p ↦ T₁ p ∨ T₂ p,
      .whileNz_true hfit hne hbody hrest, hs₂, ?_, ?_, ?_, ?_⟩
    · have : (k + 1 + 1) * cond.cost + (k + 1) * Wstep =
          cond.cost + Wstep + ((k + 1) * cond.cost + k * Wstep) := by
        simp [Nat.add_mul]; omega
      omega
    · have : (k + 1 + 1) * cond.cost + (k + 1) * Dstep =
          cond.cost + Dstep + ((k + 1) * cond.cost + k * Dstep) := by
        simp [Nat.add_mul]; omega
      omega
    · rintro p (hc | h1 | h2)
      · exact hrc p hc
      · exact hR₁ p h1
      · exact hR₂ p h2
    · rintro p (h1 | h2)
      · exact hT₁ p h1
      · exact hT₂ p h2

/-- Sequential composition of a list of PRAM programs. -/
@[expose] def PRAMProg.seqList : List PRAMProg → PRAMProg
  | [] => .skip
  | [p] => p
  | p :: ps => .seq p (seqList ps)

/-- Helper constructor for binary addition in `WExpr`. -/
public abbrev WExpr.add (a b : WExpr) : WExpr := .binop .add a b
/-- Helper constructor for binary subtraction in `WExpr`. -/
public abbrev WExpr.sub (a b : WExpr) : WExpr := .binop .sub a b
/-- Helper constructor for binary multiplication in `WExpr`. -/
public abbrev WExpr.mul (a b : WExpr) : WExpr := .binop .mul a b
/-- Helper constructor for binary division in `WExpr`. -/
public abbrev WExpr.div (a b : WExpr) : WExpr := .binop .div a b
/-- Helper constructor for binary modulo in `WExpr`. -/
public abbrev WExpr.mod (a b : WExpr) : WExpr := .binop .mod a b
/-- Helper constructor for bitwise AND in `WExpr`. -/
public abbrev WExpr.land (a b : WExpr) : WExpr := .binop .land a b
/-- Helper constructor for bitwise OR in `WExpr`. -/
public abbrev WExpr.lor (a b : WExpr) : WExpr := .binop .lor a b
/-- Helper constructor for bitwise XOR in `WExpr`. -/
public abbrev WExpr.lxor (a b : WExpr) : WExpr := .binop .lxor a b
/-- Helper constructor for bitwise left shift in `WExpr`. -/
public abbrev WExpr.shl (a b : WExpr) : WExpr := .binop .shl a b
/-- Helper constructor for bitwise right shift in `WExpr`. -/
public abbrev WExpr.shr (a b : WExpr) : WExpr := .binop .shr a b
/-- Helper constructor for equality comparison in `WExpr`. -/
public abbrev WExpr.eq (a b : WExpr) : WExpr := .binop .eq a b
/-- Helper constructor for strict less-than comparison in `WExpr`. -/
public abbrev WExpr.lt (a b : WExpr) : WExpr := .binop .lt a b
/-- Helper constructor for less-than-or-equal comparison in `WExpr`. -/
public abbrev WExpr.le (a b : WExpr) : WExpr := .binop .le a b

end Papers.arxiv_2608_08296
