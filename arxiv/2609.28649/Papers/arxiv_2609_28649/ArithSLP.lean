module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bogdan Dumitru and Mihai Prunescu, "Straight-line programs for the solutions of Pell's equation",
arXiv:2609.28649, https://arxiv.org/abs/2609.28649. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Log

/-!
# Straight-Line Programs over Natural Numbers

This module defines the six-operation straight-line program (SLP) carrier over `ℕ` matching the
arithmetic basis `{+, ∸, *, ⌊/⌋, ^, mod}` with positive divisors, exact-subtraction verification,
exact operation count as a type index, intermediate-value bounds, compositional subroutine calls,
and binary digit length (`bitLen`).

## Main declarations

- **Operations, operands, and instructions**: `ArithOp`, `ArithOp.eval`, `Operand`, `Operand.eval`,
  `Operand.mapReg`, `Operand.subst`, `ArithInstr`, `ArithInstr.eval`, `ArithInstr.SafeDiv`,
  `ArithInstr.ExactSub`, `ArithInstr.subst`.
- **Straight-line programs**: `ArithSLP`, `ArithSLP.opCount`, `ArithSLP.step`, `ArithSLP.run`,
  `ArithSLP.evalAt`, `ArithSLP.evalPair`, `ArithSLP.SafeDiv`, `ArithSLP.ExactSub`,
  `ArithSLP.maxStepVal`, `ArithSLP.maxVal`, `ArithSLP.le_maxVal_run`,
  `ArithSLP.le_maxStepVal_run`, `ArithSLP.maxStepVal_le_iff`.
- **Compositional subroutine calls**: `liftWire`, `ArithSLP.call`, `ArithSLP.run_call_old`,
  `ArithSLP.run_call_new`, `ArithSLP.run_call_old_mk`, `ArithSLP.run_call_new_mk`,
  `ArithSLP.run_call_new_of_le`, `ArithSLP.safeDiv_call_iff`, `ArithSLP.exactSub_call_iff`,
  `ArithSLP.maxStepVal_call`, `ArithSLP.maxVal_call`.
- **Binary digit length**: `bitLen`, `bitLen_le_iff`, `bitLen_eq_of_le_lt`, `bitLen_two_pow`,
  `bitLen_mono`, `bitLen_max`, `bitLen_mul_le`, `bitLen_pow_le`, `bitLen_add_le`,
  `bitLen_two_pow_add_one_pow_two_mul`.
- **Non-vacuity examples**: `addOneSqProg`, `addOneSqTwiceProg` and their verified evaluation,
  safety, exact-subtraction, and maximum-value properties.

## Source correspondence

`mainnew_3.tex` (`arXiv:2609.28649`):
- Section `\label{sec:intro}` (lines 124–141): six-operation basis `{+, ∸, *, ⌊/⌋, ^, mod}` on
  `ℕ` with positive divisors, straight-line programs with costless constants and register reuse,
  and exact operation-count convention.
- Section `\label{sec:expanded-size}` (line 1423): exact binary digit length `4 * m ^ 2 + 1` of
  the binomial-extraction power `(2 ^ (2 * m) + 1) ^ (2 * m)` for `m ≥ 1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_28649.SLP

/-! ### Primitive arithmetic operations -/

/-- Primitive arithmetic operations over `ℕ` in the six-operation straight-line program basis:
addition, truncated subtraction, multiplication, integer division, exponentiation, and remainder. -/
inductive ArithOp : Type
  /-- Addition `u + v`. -/
  | add
  /-- Truncated subtraction `u ∸ v = max (u - v) 0`. -/
  | tsub
  /-- Multiplication `u * v`. -/
  | mul
  /-- Integer floor division `⌊u / v⌋`. -/
  | div
  /-- Exponentiation `u ^ v`. -/
  | pow
  /-- Remainder `u mod v`. -/
  | mod
  deriving DecidableEq, Repr

/-- Evaluate a primitive arithmetic operation on two natural numbers. -/
def ArithOp.eval : ArithOp → ℕ → ℕ → ℕ
  | .add, a, b => a + b
  | .tsub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .pow, a, b => a ^ b
  | .mod, a, b => a % b

@[simp, grind =] theorem ArithOp.eval_add (a b : ℕ) : ArithOp.add.eval a b = a + b := rfl
@[simp, grind =] theorem ArithOp.eval_tsub (a b : ℕ) : ArithOp.tsub.eval a b = a - b := rfl
@[simp, grind =] theorem ArithOp.eval_mul (a b : ℕ) : ArithOp.mul.eval a b = a * b := rfl
@[simp, grind =] theorem ArithOp.eval_div (a b : ℕ) : ArithOp.div.eval a b = a / b := rfl
@[simp, grind =] theorem ArithOp.eval_pow (a b : ℕ) : ArithOp.pow.eval a b = a ^ b := rfl
@[simp, grind =] theorem ArithOp.eval_mod (a b : ℕ) : ArithOp.mod.eval a b = a % b := rfl

/-! ### Operands -/

/-- An operand for a program state with `n` registers: a natural constant or a register index. -/
inductive Operand (n : ℕ) : Type
  /-- A constant natural number. -/
  | const (c : ℕ)
  /-- A reference to register `i`. -/
  | reg (i : Fin n)
  deriving DecidableEq, Repr

/-- Evaluate an operand against a register valuation `regs : Fin n → ℕ`. -/
def Operand.eval {n : ℕ} (regs : Fin n → ℕ) : Operand n → ℕ
  | .const c => c
  | .reg i => regs i

@[simp, grind =] theorem Operand.eval_const {n : ℕ} (regs : Fin n → ℕ) (c : ℕ) :
    (Operand.const c : Operand n).eval regs = c := rfl
@[simp, grind =] theorem Operand.eval_reg {n : ℕ} (regs : Fin n → ℕ) (i : Fin n) :
    (Operand.reg i).eval regs = regs i := rfl

/-- Reindex register references inside an operand along `f : Fin n → Fin m`. -/
def Operand.mapReg {n m : ℕ} (f : Fin n → Fin m) : Operand n → Operand m
  | .const c => .const c
  | .reg i => .reg (f i)

@[simp, grind =] theorem Operand.mapReg_const {n m : ℕ} (f : Fin n → Fin m) (c : ℕ) :
    (Operand.const c : Operand n).mapReg f = .const c := rfl
@[simp, grind =] theorem Operand.mapReg_reg {n m : ℕ} (f : Fin n → Fin m) (i : Fin n) :
    (Operand.reg i).mapReg f = .reg (f i) := rfl
@[simp, grind =] theorem Operand.eval_mapReg {n m : ℕ} (f : Fin n → Fin m) (regs : Fin m → ℕ)
    (o : Operand n) : (o.mapReg f).eval regs = o.eval (regs ∘ f) := by cases o <;> rfl

/-- Substitute each register reference `i : Fin n` in an operand by an operand `f i : Operand m`. -/
def Operand.subst {n m : ℕ} (f : Fin n → Operand m) : Operand n → Operand m
  | .const c => .const c
  | .reg i => f i

@[simp, grind =] theorem Operand.subst_const {n m : ℕ} (f : Fin n → Operand m) (c : ℕ) :
    (Operand.const c : Operand n).subst f = .const c := rfl
@[simp, grind =] theorem Operand.subst_reg {n m : ℕ} (f : Fin n → Operand m) (i : Fin n) :
    (Operand.reg i).subst f = f i := rfl
@[simp, grind =] theorem Operand.eval_subst {n m : ℕ} (f : Fin n → Operand m) (regs : Fin m → ℕ)
    (o : Operand n) : (o.subst f).eval regs = o.eval (fun i ↦ (f i).eval regs) := by
  cases o <;> rfl

/-! ### Instructions -/

/-- A single straight-line program instruction applying a primitive operation `op` to two operands
referencing up to `n` registers. -/
structure ArithInstr (n : ℕ) : Type where
  /-- The primitive arithmetic operation. -/
  op : ArithOp
  /-- The left-hand operand. -/
  lhs : Operand n
  /-- The right-hand operand. -/
  rhs : Operand n
  deriving DecidableEq, Repr

/-- Evaluate an instruction under register valuation `regs`. -/
def ArithInstr.eval {n : ℕ} (regs : Fin n → ℕ) (ins : ArithInstr n) : ℕ :=
  ins.op.eval (ins.lhs.eval regs) (ins.rhs.eval regs)

@[simp, grind =] theorem ArithInstr.eval_def {n : ℕ} (regs : Fin n → ℕ) (ins : ArithInstr n) :
    ins.eval regs = ins.op.eval (ins.lhs.eval regs) (ins.rhs.eval regs) := rfl

/-- Positive-divisor condition for a single instruction: if the operation is division or remainder,
the right-hand operand evaluates to a strictly positive natural number. -/
def ArithInstr.SafeDiv {n : ℕ} (regs : Fin n → ℕ) (ins : ArithInstr n) : Prop :=
  (ins.op = .div ∨ ins.op = .mod) → 0 < ins.rhs.eval regs

section ArithInstrPreds

variable {n : ℕ} (regs : Fin n → ℕ) (lhs rhs : Operand n)

@[simp, grind =] theorem ArithInstr.safeDiv_iff (ins : ArithInstr n) :
    ins.SafeDiv regs ↔ ((ins.op = .div ∨ ins.op = .mod) → 0 < ins.rhs.eval regs) := Iff.rfl
/-- Addition instructions satisfy `ArithInstr.SafeDiv`. -/
theorem ArithInstr.safeDiv_add : ArithInstr.SafeDiv regs ⟨.add, lhs, rhs⟩ := by simp
/-- Truncated-subtraction instructions satisfy `ArithInstr.SafeDiv`. -/
theorem ArithInstr.safeDiv_tsub : ArithInstr.SafeDiv regs ⟨.tsub, lhs, rhs⟩ := by simp
/-- Multiplication instructions satisfy `ArithInstr.SafeDiv`. -/
theorem ArithInstr.safeDiv_mul : ArithInstr.SafeDiv regs ⟨.mul, lhs, rhs⟩ := by simp
/-- Exponentiation instructions satisfy `ArithInstr.SafeDiv`. -/
theorem ArithInstr.safeDiv_pow : ArithInstr.SafeDiv regs ⟨.pow, lhs, rhs⟩ := by simp
theorem ArithInstr.safeDiv_div_iff : ArithInstr.SafeDiv regs ⟨.div, lhs, rhs⟩ ↔
    0 < rhs.eval regs := by simp
theorem ArithInstr.safeDiv_mod_iff : ArithInstr.SafeDiv regs ⟨.mod, lhs, rhs⟩ ↔
    0 < rhs.eval regs := by simp

end ArithInstrPreds

/-- Exact-subtraction condition for a single instruction: if the operation is truncated subtraction,
the right-hand operand evaluates to at most the left-hand operand. -/
def ArithInstr.ExactSub {n : ℕ} (regs : Fin n → ℕ) (ins : ArithInstr n) : Prop :=
  ins.op = .tsub → ins.rhs.eval regs ≤ ins.lhs.eval regs

section ArithInstrExactSub

variable {n : ℕ} (regs : Fin n → ℕ) (lhs rhs : Operand n)

@[simp, grind =] theorem ArithInstr.exactSub_iff (ins : ArithInstr n) :
    ins.ExactSub regs ↔ (ins.op = .tsub → ins.rhs.eval regs ≤ ins.lhs.eval regs) := Iff.rfl
/-- Addition instructions satisfy `ArithInstr.ExactSub`. -/
theorem ArithInstr.exactSub_add : ArithInstr.ExactSub regs ⟨.add, lhs, rhs⟩ := by simp
theorem ArithInstr.exactSub_tsub_iff : ArithInstr.ExactSub regs ⟨.tsub, lhs, rhs⟩ ↔
    rhs.eval regs ≤ lhs.eval regs := by simp
/-- Multiplication instructions satisfy `ArithInstr.ExactSub`. -/
theorem ArithInstr.exactSub_mul : ArithInstr.ExactSub regs ⟨.mul, lhs, rhs⟩ := by simp
/-- Division instructions satisfy `ArithInstr.ExactSub`. -/
theorem ArithInstr.exactSub_div : ArithInstr.ExactSub regs ⟨.div, lhs, rhs⟩ := by simp
/-- Exponentiation instructions satisfy `ArithInstr.ExactSub`. -/
theorem ArithInstr.exactSub_pow : ArithInstr.ExactSub regs ⟨.pow, lhs, rhs⟩ := by simp
/-- Remainder instructions satisfy `ArithInstr.ExactSub`. -/
theorem ArithInstr.exactSub_mod : ArithInstr.ExactSub regs ⟨.mod, lhs, rhs⟩ := by simp

end ArithInstrExactSub

/-- Substitute register references in both operands of an instruction along `f`. -/
def ArithInstr.subst {n m : ℕ} (f : Fin n → Operand m) (ins : ArithInstr n) : ArithInstr m where
  op := ins.op
  lhs := ins.lhs.subst f
  rhs := ins.rhs.subst f

section ArithInstrSubst

variable {n m : ℕ} (f : Fin n → Operand m) (regs : Fin m → ℕ) (ins : ArithInstr n)

@[simp, grind =] theorem ArithInstr.subst_op : (ins.subst f).op = ins.op := rfl
@[simp, grind =] theorem ArithInstr.subst_lhs : (ins.subst f).lhs = ins.lhs.subst f := rfl
@[simp, grind =] theorem ArithInstr.subst_rhs : (ins.subst f).rhs = ins.rhs.subst f := rfl
/-- Evaluating a substituted instruction equals evaluating `ins` on the substituted values. -/
theorem ArithInstr.eval_subst : (ins.subst f).eval regs = ins.eval (fun i ↦ (f i).eval regs) := by
  simp
theorem ArithInstr.safeDiv_subst_iff :
    (ins.subst f).SafeDiv regs ↔ ins.SafeDiv (fun i ↦ (f i).eval regs) := by simp
theorem ArithInstr.exactSub_subst_iff :
    (ins.subst f).ExactSub regs ↔ ins.ExactSub (fun i ↦ (f i).eval regs) := by simp

end ArithInstrSubst

/-! ### Straight-line programs -/

/-- A straight-line program with `k` input registers and `m` primitive arithmetic operations.
Each instruction appends one new register computed from previously available registers. -/
inductive ArithSLP (k : ℕ) : ℕ → Type
  /-- The empty straight-line program performing zero operations. -/
  | nil : ArithSLP k 0
  /-- Append one instruction `instr` to a program with `m` operations, producing a program with
  `m + 1` operations. -/
  | snoc {m : ℕ} (prog : ArithSLP k m) (instr : ArithInstr (k + m)) : ArithSLP k (m + 1)

/-- The exact number of primitive arithmetic operations in a straight-line program. -/
def ArithSLP.opCount {k m : ℕ} (_ : ArithSLP k m) : ℕ := m

@[simp, grind =] theorem ArithSLP.opCount_eq {k m : ℕ} (prog : ArithSLP k m) :
    prog.opCount = m := rfl

/-- Append a single instruction built from an operation and two operands. -/
def ArithSLP.step {k m : ℕ} (prog : ArithSLP k m) (op : ArithOp)
    (lhs rhs : Operand (k + m)) : ArithSLP k (m + 1) :=
  prog.snoc ⟨op, lhs, rhs⟩

@[simp, grind =] theorem ArithSLP.step_eq_snoc {k m : ℕ} (prog : ArithSLP k m) (op : ArithOp)
    (lhs rhs : Operand (k + m)) : prog.step op lhs rhs = prog.snoc ⟨op, lhs, rhs⟩ := rfl

/-- Execute a straight-line program on input tuple `inp : Fin k → ℕ`, returning the full register
file `Fin (k + m) → ℕ` containing the `k` inputs followed by the `m` computed register values. -/
def ArithSLP.run {k : ℕ} : ∀ {m : ℕ}, ArithSLP k m → (Fin k → ℕ) → Fin (k + m) → ℕ
  | _, .nil, inp => inp
  | _, .snoc prog ins, inp => Fin.snoc (prog.run inp) (ins.eval (prog.run inp))

@[simp, grind =] theorem ArithSLP.run_nil {k : ℕ} (inp : Fin k → ℕ) :
    (ArithSLP.nil : ArithSLP k 0).run inp = inp := rfl

section RunSnoc

variable {k m : ℕ} (prog : ArithSLP k m) (ins : ArithInstr (k + m)) (inp : Fin k → ℕ)

/-- Equation lemma for executing a `snoc`-extended program. -/
theorem ArithSLP.run_snoc :
    (prog.snoc ins).run inp = Fin.snoc (prog.run inp) (ins.eval (prog.run inp)) := rfl

@[simp, grind =] theorem ArithSLP.run_snoc_castSucc (i : Fin (k + m)) :
    (prog.snoc ins).run inp i.castSucc = prog.run inp i := Fin.snoc_castSucc _ _ _

@[simp, grind =] theorem ArithSLP.run_snoc_last :
    (prog.snoc ins).run inp (Fin.last (k + m)) = ins.eval (prog.run inp) := Fin.snoc_last _ _

@[simp] theorem ArithSLP.run_snoc_of_lt {i : ℕ} (hi : i < k + m) :
    (prog.snoc ins).run inp ⟨i, by omega⟩ = prog.run inp ⟨i, hi⟩ :=
  prog.run_snoc_castSucc ins inp ⟨i, hi⟩

@[simp] theorem ArithSLP.run_snoc_self :
    (prog.snoc ins).run inp ⟨k + m, by omega⟩ = ins.eval (prog.run inp) :=
  prog.run_snoc_last ins inp

theorem ArithSLP.run_snoc_apply (i : Fin (k + (m + 1))) :
    (prog.snoc ins).run inp i =
      if h : i.1 < k + m then prog.run inp ⟨i.1, h⟩ else ins.eval (prog.run inp) := by
  by_cases h : i.1 < k + m
  · rw [dite_eq_left h]
    exact prog.run_snoc_of_lt ins inp h
  · rw [dite_eq_right h]
    have heq : i = Fin.last (k + m) := by ext; simp only [Fin.val_last]; omega
    rw [heq, prog.run_snoc_last]

end RunSnoc

/-- Reading an input register `i < k` from `prog.run inp` always recovers `inp ⟨i, hi⟩`. -/
theorem ArithSLP.run_input {k m : ℕ} (prog : ArithSLP k m) (inp : Fin k → ℕ)
    {i : ℕ} (hi : i < k) : prog.run inp ⟨i, by omega⟩ = inp ⟨i, hi⟩ := by
  induction prog with
  | nil => rfl
  | snoc prog ins ih => rw [prog.run_snoc_of_lt ins inp (by omega)]; exact ih

/-- Evaluate a straight-line program and read the single output register `out`. -/
def ArithSLP.evalAt {k m : ℕ} (prog : ArithSLP k m) (out : Fin (k + m)) (inp : Fin k → ℕ) : ℕ :=
  prog.run inp out

@[simp, grind =] theorem ArithSLP.evalAt_def {k m : ℕ} (prog : ArithSLP k m) (out : Fin (k + m))
    (inp : Fin k → ℕ) : prog.evalAt out inp = prog.run inp out := rfl

/-- Evaluate a straight-line program and read a pair of output registers `(out₁, out₂)`. -/
def ArithSLP.evalPair {k m : ℕ} (prog : ArithSLP k m) (out₁ out₂ : Fin (k + m))
    (inp : Fin k → ℕ) : ℕ × ℕ :=
  (prog.run inp out₁, prog.run inp out₂)

@[simp, grind =] theorem ArithSLP.evalPair_def {k m : ℕ} (prog : ArithSLP k m)
    (out₁ out₂ : Fin (k + m)) (inp : Fin k → ℕ) :
    prog.evalPair out₁ out₂ inp = (prog.run inp out₁, prog.run inp out₂) := rfl

/-- Positive-divisor predicate for a straight-line program on input `inp`: every division or
remainder instruction executed during `prog.run inp` has a strictly positive divisor. -/
def ArithSLP.SafeDiv {k : ℕ} : ∀ {m : ℕ}, ArithSLP k m → (Fin k → ℕ) → Prop
  | _, .nil, _ => True
  | _, .snoc prog ins, inp => prog.SafeDiv inp ∧ ins.SafeDiv (prog.run inp)

@[simp] theorem ArithSLP.safeDiv_nil {k : ℕ} (inp : Fin k → ℕ) :
    (ArithSLP.nil : ArithSLP k 0).SafeDiv inp := trivial
@[simp, grind =] theorem ArithSLP.safeDiv_snoc {k m : ℕ} (prog : ArithSLP k m)
    (ins : ArithInstr (k + m)) (inp : Fin k → ℕ) :
    (prog.snoc ins).SafeDiv inp ↔ prog.SafeDiv inp ∧ ins.SafeDiv (prog.run inp) := Iff.rfl

/-- Exact-subtraction predicate for a straight-line program on input `inp`: every truncated
subtraction instruction executed during `prog.run inp` satisfies `rhs ≤ lhs`. -/
def ArithSLP.ExactSub {k : ℕ} : ∀ {m : ℕ}, ArithSLP k m → (Fin k → ℕ) → Prop
  | _, .nil, _ => True
  | _, .snoc prog ins, inp => prog.ExactSub inp ∧ ins.ExactSub (prog.run inp)

@[simp] theorem ArithSLP.exactSub_nil {k : ℕ} (inp : Fin k → ℕ) :
    (ArithSLP.nil : ArithSLP k 0).ExactSub inp := trivial
@[simp, grind =] theorem ArithSLP.exactSub_snoc {k m : ℕ} (prog : ArithSLP k m)
    (ins : ArithInstr (k + m)) (inp : Fin k → ℕ) :
    (prog.snoc ins).ExactSub inp ↔ prog.ExactSub inp ∧ ins.ExactSub (prog.run inp) := Iff.rfl

/-- Maximum value computed by any instruction step of a straight-line program (`0` for `nil`). -/
def ArithSLP.maxStepVal {k : ℕ} : ∀ {m : ℕ}, ArithSLP k m → (Fin k → ℕ) → ℕ
  | _, .nil, _ => 0
  | _, .snoc prog ins, inp => max (prog.maxStepVal inp) (ins.eval (prog.run inp))

@[simp, grind =] theorem ArithSLP.maxStepVal_nil {k : ℕ} (inp : Fin k → ℕ) :
    (ArithSLP.nil : ArithSLP k 0).maxStepVal inp = 0 := rfl
@[simp, grind =] theorem ArithSLP.maxStepVal_snoc {k m : ℕ} (prog : ArithSLP k m)
    (ins : ArithInstr (k + m)) (inp : Fin k → ℕ) :
    (prog.snoc ins).maxStepVal inp = max (prog.maxStepVal inp) (ins.eval (prog.run inp)) := rfl

/-- Maximum value held in any register (input or computed step) during `prog.run inp`. -/
def ArithSLP.maxVal {k m : ℕ} (prog : ArithSLP k m) (inp : Fin k → ℕ) : ℕ :=
  max (Finset.univ.sup inp) (prog.maxStepVal inp)

/-- Definitional unfolding of `ArithSLP.maxVal`. -/
theorem ArithSLP.maxVal_def {k m : ℕ} (prog : ArithSLP k m) (inp : Fin k → ℕ) :
    prog.maxVal inp = max (Finset.univ.sup inp) (prog.maxStepVal inp) := rfl

@[simp, grind =] theorem ArithSLP.maxVal_nil {k : ℕ} (inp : Fin k → ℕ) :
    (ArithSLP.nil : ArithSLP k 0).maxVal inp = Finset.univ.sup inp := by simp [ArithSLP.maxVal]
@[simp, grind =] theorem ArithSLP.maxVal_snoc {k m : ℕ} (prog : ArithSLP k m)
    (ins : ArithInstr (k + m)) (inp : Fin k → ℕ) :
    (prog.snoc ins).maxVal inp = max (prog.maxVal inp) (ins.eval (prog.run inp)) := by
  simp [ArithSLP.maxVal, max_assoc]

/-- Every register value produced by `prog.run inp` is bounded above by `prog.maxVal inp`. -/
theorem ArithSLP.le_maxVal_run {k m : ℕ} (prog : ArithSLP k m) (inp : Fin k → ℕ)
    (i : Fin (k + m)) : prog.run inp i ≤ prog.maxVal inp := by
  induction prog with
  | nil => simpa [ArithSLP.maxVal_nil] using Finset.le_sup (f := inp) (Finset.mem_univ i)
  | snoc prog ins ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [ArithSLP.run_snoc, Fin.snoc_last, prog.maxVal_snoc]; exact le_max_right _ _
    · rw [ArithSLP.run_snoc, Fin.snoc_castSucc, prog.maxVal_snoc]
      exact (ih j).trans (le_max_left _ _)

/-- `prog.maxStepVal inp ≤ B` holds if and only if every computed step register is at most `B`. -/
theorem ArithSLP.maxStepVal_le_iff {k m : ℕ} (prog : ArithSLP k m) (inp : Fin k → ℕ) (B : ℕ) :
    prog.maxStepVal inp ≤ B ↔ ∀ j : Fin m, prog.run inp ⟨k + j, by omega⟩ ≤ B := by
  induction prog with
  | nil => simp
  | @snoc m₀ prog ins ih =>
    rw [prog.maxStepVal_snoc, max_le_iff, ih]
    constructor
    · rintro ⟨hprev, hlast⟩ j
      refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · simpa [Fin.val_last] using hlast
      · simp only [Fin.val_castSucc]
        rw [prog.run_snoc_of_lt ins inp (i := k + j₀.1) (by omega)]
        exact hprev j₀
    · intro h
      refine ⟨fun j₀ ↦ ?_, ?_⟩
      · have hj := h j₀.castSucc
        simp only [Fin.val_castSucc] at hj
        rwa [prog.run_snoc_of_lt ins inp (i := k + j₀.1) (by omega)] at hj
      · simpa [Fin.val_last] using h (Fin.last m₀)

/-- Every computed step register of `prog.run inp` is bounded above by `prog.maxStepVal inp`. -/
theorem ArithSLP.le_maxStepVal_run {k m : ℕ} (prog : ArithSLP k m) (inp : Fin k → ℕ) (j : Fin m) :
    prog.run inp ⟨k + j, by omega⟩ ≤ prog.maxStepVal inp :=
  (prog.maxStepVal_le_iff inp _).mp le_rfl j

/-! ### Compositional subroutine calls -/

/-- Lift a wiring map `wire : Fin k' → Operand (k + m)` for a subroutine's `k'` inputs to all
`k' + j` registers after `j` subroutine steps, mapping subroutine inputs through `wire` and
subroutine step registers `k' + r` to host registers `k + m + r`. -/
def liftWire (k m k' j : ℕ) (wire : Fin k' → Operand (k + m)) :
    Fin (k' + j) → Operand (k + (m + j)) := fun i ↦
  if h : i.1 < k' then
    (wire ⟨i.1, h⟩).mapReg (Fin.castLE (by omega))
  else
    Operand.reg ⟨k + m + (i.1 - k'), by omega⟩

/-- Inline a subroutine `sub : ArithSLP k' m'` into a host program `prog : ArithSLP k m`, feeding
the `k'` subroutine inputs via `wire : Fin k' → Operand (k + m)` and appending `m'` translated
instructions. -/
def ArithSLP.call {k m k' : ℕ} (prog : ArithSLP k m) :
    ∀ {m' : ℕ}, ArithSLP k' m' → (Fin k' → Operand (k + m)) → ArithSLP k (m + m')
  | _, .nil, _ => prog
  | _, .snoc sub ins, wire => (prog.call sub wire).snoc (ins.subst (liftWire k m k' _ wire))

@[simp, grind =] theorem ArithSLP.call_nil {k m k' : ℕ} (prog : ArithSLP k m)
    (wire : Fin k' → Operand (k + m)) :
    prog.call (ArithSLP.nil : ArithSLP k' 0) wire = prog := rfl

/-- Equation lemma for calling a `snoc`-extended subroutine. -/
theorem ArithSLP.call_snoc {k m k' m' : ℕ} (prog : ArithSLP k m) (sub : ArithSLP k' m')
    (ins : ArithInstr (k' + m')) (wire : Fin k' → Operand (k + m)) :
    prog.call (sub.snoc ins) wire =
      (prog.call sub wire).snoc (ins.subst (liftWire k m k' m' wire)) := rfl

section CallComposition

variable {k m k' m' : ℕ} (prog : ArithSLP k m) (sub : ArithSLP k' m')
  (wire : Fin k' → Operand (k + m)) (inp : Fin k → ℕ)

/-- Calling a subroutine preserves all previously existing registers of the host program. -/
@[simp] theorem ArithSLP.run_call_old (i : Fin (k + m)) :
    (prog.call sub wire).run inp (Fin.castLE (by omega) i) = prog.run inp i := by
  induction sub with
  | nil => rfl
  | @snoc m₀ sub ins ih =>
    rw [prog.call_snoc]
    have hcast : (Fin.castLE (by omega) i : Fin (k + (m + (m₀ + 1)))) =
        (Fin.castLE (by omega) i : Fin (k + (m + m₀))).castSucc := by ext; simp
    rw [hcast, ArithSLP.run_snoc_castSucc, ih]

/-- Register-index form of `ArithSLP.run_call_old` for indices `i < k + m`. -/
@[simp] theorem ArithSLP.run_call_old_mk {i : ℕ} (hi : i < k + m) :
    (prog.call sub wire).run inp ⟨i, by omega⟩ = prog.run inp ⟨i, hi⟩ :=
  prog.run_call_old sub wire inp ⟨i, hi⟩

private theorem eval_liftWire_of_run
    (hnew : ∀ j : Fin m',
      (prog.call sub wire).run inp ⟨k + (m + j.1), by omega⟩ =
        sub.run (fun i ↦ (wire i).eval (prog.run inp)) ⟨k' + j.1, by omega⟩)
    (r : Fin (k' + m')) :
    (liftWire k m k' m' wire r).eval ((prog.call sub wire).run inp) =
      sub.run (fun i ↦ (wire i).eval (prog.run inp)) r := by
  unfold liftWire
  split_ifs with hr
  · rw [Operand.eval_mapReg]
    have hcomp : ((prog.call sub wire).run inp ∘ Fin.castLE (by omega)) = prog.run inp :=
      funext (prog.run_call_old sub wire inp)
    rw [hcomp, sub.run_input _ hr]
  · simp only [Operand.eval_reg]
    let j : Fin m' := ⟨r.1 - k', by omega⟩
    have h1 : (⟨k + m + (r.1 - k'), by omega⟩ : Fin (k + (m + m'))) =
        ⟨k + (m + j.1), by omega⟩ := by ext; dsimp [j]; omega
    have h2 : (⟨k' + j.1, by omega⟩ : Fin (k' + m')) = r := by ext; dsimp [j]; omega
    rw [h1, hnew j, h2]

/-- The `m'` new registers appended by `prog.call sub wire` agree with the `m'` computed registers
of `sub` evaluated on the wired input tuple `fun i ↦ (wire i).eval (prog.run inp)`. -/
@[simp] theorem ArithSLP.run_call_new (j : Fin m') :
    (prog.call sub wire).run inp ⟨k + (m + j.1), by omega⟩ =
      sub.run (fun i ↦ (wire i).eval (prog.run inp)) ⟨k' + j.1, by omega⟩ := by
  induction sub with
  | nil => exact Fin.elim0 j
  | @snoc m₀ sub ins ih =>
    rw [prog.call_snoc]
    refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · simp only [Fin.val_last, ArithSLP.run_snoc_self, ArithInstr.eval_subst]
      exact congrArg (fun f ↦ ins.eval f) (funext (eval_liftWire_of_run prog sub wire inp ih))
    · simp only [Fin.val_castSucc]
      rw [ArithSLP.run_snoc_of_lt _ _ _ (i := k + (m + j₀.1)) (by omega),
        ArithSLP.run_snoc_of_lt _ _ _ (i := k' + j₀.1) (by omega)]
      exact ih j₀

/-- Left-associated index form of `ArithSLP.run_call_new` for `j < m'`. -/
@[simp] theorem ArithSLP.run_call_new_mk {j : ℕ} (hj : j < m') :
    (prog.call sub wire).run inp ⟨k + m + j, by omega⟩ =
      sub.run (fun i ↦ (wire i).eval (prog.run inp)) ⟨k' + j, by omega⟩ := by
  have hidx : (⟨k + m + j, by omega⟩ : Fin (k + (m + m'))) =
      ⟨k + (m + (⟨j, hj⟩ : Fin m').1), by omega⟩ := by ext; dsimp; omega
  rw [hidx]; exact prog.run_call_new sub wire inp ⟨j, hj⟩

/-- General index form of `ArithSLP.run_call_new` for `k + m ≤ i < k + (m + m')`. -/
theorem ArithSLP.run_call_new_of_le {i : ℕ} (hlo : k + m ≤ i) (hhi : i < k + (m + m')) :
    (prog.call sub wire).run inp ⟨i, hhi⟩ =
      sub.run (fun r ↦ (wire r).eval (prog.run inp)) ⟨k' + (i - (k + m)), by omega⟩ := by
  have hidx : (⟨i, hhi⟩ : Fin (k + (m + m'))) = ⟨k + m + (i - (k + m)), by omega⟩ := by
    ext; dsimp; omega
  rw [hidx]; exact prog.run_call_new_mk sub wire inp (by omega)

private theorem eval_liftWire :
    (fun r ↦ (liftWire k m k' m' wire r).eval ((prog.call sub wire).run inp)) =
      sub.run (fun i ↦ (wire i).eval (prog.run inp)) :=
  funext (eval_liftWire_of_run prog sub wire inp (prog.run_call_new sub wire inp))

/-- Positive-divisor safety of `prog.call sub wire` decomposes into safety of `prog` on `inp` and
safety of `sub` on the wired inputs. -/
@[simp, grind =] theorem ArithSLP.safeDiv_call_iff :
    (prog.call sub wire).SafeDiv inp ↔
      prog.SafeDiv inp ∧ sub.SafeDiv (fun i ↦ (wire i).eval (prog.run inp)) := by
  induction sub with
  | nil => simp
  | snoc sub ins ih =>
    rw [prog.call_snoc, ArithSLP.safeDiv_snoc, ArithSLP.safeDiv_snoc, ih,
      ArithInstr.safeDiv_subst_iff, eval_liftWire, and_assoc]

/-- Exact-subtraction validity of `prog.call sub wire` decomposes into exactness of `prog` on `inp`
and exactness of `sub` on the wired inputs. -/
@[simp, grind =] theorem ArithSLP.exactSub_call_iff :
    (prog.call sub wire).ExactSub inp ↔
      prog.ExactSub inp ∧ sub.ExactSub (fun i ↦ (wire i).eval (prog.run inp)) := by
  induction sub with
  | nil => simp
  | snoc sub ins ih =>
    rw [prog.call_snoc, ArithSLP.exactSub_snoc, ArithSLP.exactSub_snoc, ih,
      ArithInstr.exactSub_subst_iff, eval_liftWire, and_assoc]

/-- The maximum step value of `prog.call sub wire` is the maximum of the host step bound and the
subroutine step bound on the wired inputs. -/
@[simp, grind =] theorem ArithSLP.maxStepVal_call :
    (prog.call sub wire).maxStepVal inp =
      max (prog.maxStepVal inp) (sub.maxStepVal (fun i ↦ (wire i).eval (prog.run inp))) := by
  induction sub with
  | nil => simp
  | snoc sub ins ih =>
    rw [prog.call_snoc, ArithSLP.maxStepVal_snoc, ArithSLP.maxStepVal_snoc, ih,
      ArithInstr.eval_subst, eval_liftWire, max_assoc]

/-- The maximum register value of `prog.call sub wire` is the maximum of `prog.maxVal inp` and the
subroutine step bound on the wired inputs. -/
@[simp, grind =] theorem ArithSLP.maxVal_call :
    (prog.call sub wire).maxVal inp =
      max (prog.maxVal inp) (sub.maxStepVal (fun i ↦ (wire i).eval (prog.run inp))) := by
  rw [ArithSLP.maxVal_def, ArithSLP.maxVal_def, prog.maxStepVal_call, max_assoc]

end CallComposition

/-! ### Binary digit length -/

/-- Binary digit length of a natural number: `0` for `0`, and `⌊log₂ n⌋ + 1` for `n ≥ 1`. -/
def bitLen (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.log 2 n + 1

/-- Definitional unfolding of `bitLen`. -/
theorem bitLen_def (n : ℕ) : bitLen n = if n = 0 then 0 else Nat.log 2 n + 1 := rfl

@[simp, grind =] theorem bitLen_zero : bitLen 0 = 0 := rfl
@[simp, grind =] theorem bitLen_one : bitLen 1 = 1 := by simp [bitLen]
@[simp, grind =] theorem bitLen_eq_zero_iff {n : ℕ} : bitLen n = 0 ↔ n = 0 := by
  by_cases hn : n = 0 <;> simp [bitLen, hn]
@[simp, grind =] theorem bitLen_pos_iff {n : ℕ} : 0 < bitLen n ↔ 0 < n := by
  by_cases hn : n = 0 <;> simp [bitLen, hn, Nat.pos_iff_ne_zero]

/-- `bitLen n ≤ b` holds if and only if `n < 2 ^ b`. -/
theorem bitLen_le_iff {n b : ℕ} : bitLen n ≤ b ↔ n < 2 ^ b := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Nat.pow_pos]
  · simp only [bitLen, hn, ↓reduceIte, Nat.add_one_le_iff]
    exact Nat.log_lt_iff_lt_pow (by decide) hn

/-- `b < bitLen n` holds if and only if `2 ^ b ≤ n`. -/
theorem lt_bitLen_iff {n b : ℕ} : b < bitLen n ↔ 2 ^ b ≤ n := by
  rw [← not_le, bitLen_le_iff, not_lt]

/-- Every natural number `n` is strictly less than `2 ^ bitLen n`. -/
theorem lt_two_pow_bitLen (n : ℕ) : n < 2 ^ bitLen n := bitLen_le_iff.mp le_rfl

/-- If `2 ^ b ≤ n < 2 ^ (b + 1)`, then `bitLen n = b + 1`. -/
theorem bitLen_eq_of_le_lt {n b : ℕ} (h1 : 2 ^ b ≤ n) (h2 : n < 2 ^ (b + 1)) :
    bitLen n = b + 1 := by
  have hlo : b < bitLen n := lt_bitLen_iff.mpr h1
  have hhi : bitLen n ≤ b + 1 := bitLen_le_iff.mpr h2
  omega

@[simp, grind =] theorem bitLen_two_pow (k : ℕ) : bitLen (2 ^ k) = k + 1 :=
  bitLen_eq_of_le_lt le_rfl (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))

/-- `bitLen` is monotone on `ℕ`. -/
theorem bitLen_mono : Monotone bitLen := fun _ _ h ↦
  bitLen_le_iff.mpr (lt_of_le_of_lt h (lt_two_pow_bitLen _))

/-- `gcongr` monotonicity lemma for `bitLen`. -/
@[gcongr] theorem bitLen_le_bitLen {a b : ℕ} (h : a ≤ b) : bitLen a ≤ bitLen b := bitLen_mono h

@[simp, grind =] theorem bitLen_max (a b : ℕ) : bitLen (max a b) = max (bitLen a) (bitLen b) :=
  bitLen_mono.map_max

/-- Binary digit length of a product is at most the sum of the binary digit lengths. -/
theorem bitLen_mul_le (a b : ℕ) : bitLen (a * b) ≤ bitLen a + bitLen b := by
  rw [bitLen_le_iff, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (lt_two_pow_bitLen a) (lt_two_pow_bitLen b)

/-- For `k ≥ 1`, the binary digit length of `a ^ k` is at most `k * bitLen a`. -/
theorem bitLen_pow_le {a k : ℕ} (hk : 1 ≤ k) : bitLen (a ^ k) ≤ k * bitLen a := by
  rw [bitLen_le_iff, Nat.mul_comm, Nat.pow_mul]
  exact Nat.pow_lt_pow_left (lt_two_pow_bitLen a) (by omega)

/-- For any exponent `k`, `bitLen (a ^ k) ≤ k * bitLen a + 1`. -/
theorem bitLen_pow_le_add_one (a k : ℕ) : bitLen (a ^ k) ≤ k * bitLen a + 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact (bitLen_pow_le hk).trans (Nat.le_succ _)

/-- Binary digit length of a sum is at most `max (bitLen a) (bitLen b) + 1`. -/
theorem bitLen_add_le (a b : ℕ) : bitLen (a + b) ≤ max (bitLen a) (bitLen b) + 1 := by
  rw [bitLen_le_iff, Nat.pow_succ, Nat.mul_two]
  have ha : a < 2 ^ max (bitLen a) (bitLen b) :=
    lt_of_lt_of_le (lt_two_pow_bitLen a) (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hb : b < 2 ^ max (bitLen a) (bitLen b) :=
    lt_of_lt_of_le (lt_two_pow_bitLen b) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  omega

private theorem two_mul_le_two_pow {n : ℕ} (hn : 1 ≤ n) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · decide
    · have h := ih (by omega); rw [Nat.pow_succ]; omega

private theorem sub_mul_add_one_pow_lt {b k : ℕ} (hk1 : 1 ≤ k) (hkb : k ≤ b) :
    (b - k) * (b + 1) ^ k < b ^ (k + 1) := by
  induction k with
  | zero => omega
  | succ j ih =>
    rcases j with _ | j
    · rcases b with _ | b'
      · omega
      · rw [Nat.pow_one, Nat.pow_succ, Nat.pow_one]
        simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    · have h1 : (b - (j + 1)) * (b + 1) ^ (j + 1) < b ^ (j + 2) := ih (by omega) (by omega)
      have h2 : (b - (j + 2)) * (b + 1) ≤ (b - (j + 1)) * b := by
        set r := b - (j + 2)
        have hbr : b = r + j + 2 := by omega
        have hsub : b - (j + 1) = r + 1 := by omega
        rw [hsub, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
      calc
        (b - (j + 2)) * (b + 1) ^ (j + 2)
            = ((b - (j + 2)) * (b + 1)) * (b + 1) ^ (j + 1) := by rw [Nat.pow_succ', Nat.mul_assoc]
        _ ≤ ((b - (j + 1)) * b) * (b + 1) ^ (j + 1) := Nat.mul_le_mul_right _ h2
        _ = b * ((b - (j + 1)) * (b + 1) ^ (j + 1)) := by
              rw [Nat.mul_comm (b - (j + 1)) b, Nat.mul_assoc]
        _ < b * b ^ (j + 2) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
        _ = b ^ (j + 3) := by rw [← Nat.pow_succ']

/-- For every `m ≥ 1`, the binomial-extraction power `(2 ^ (2 * m) + 1) ^ (2 * m)` has exact binary
digit length `4 * m ^ 2 + 1`. -/
theorem bitLen_two_pow_add_one_pow_two_mul {m : ℕ} (hm : 1 ≤ m) :
    bitLen ((2 ^ (2 * m) + 1) ^ (2 * m)) = 4 * m ^ 2 + 1 := by
  set n := 2 * m; set b := 2 ^ n
  have hn : 1 ≤ n := by omega
  have h2n : 2 * n ≤ b := two_mul_le_two_pow hn
  have hbn : b ^ n = 2 ^ (4 * m ^ 2) := by
    dsimp only [b, n]; rw [← Nat.pow_mul, Nat.mul_mul_mul_comm, Nat.pow_two]
  have hlo : 2 ^ (4 * m ^ 2) ≤ (b + 1) ^ n := by
    rw [← hbn]; exact Nat.pow_le_pow_left (Nat.le_succ b) n
  have hstrict : (b - n) * (b + 1) ^ n < b ^ (n + 1) := sub_mul_add_one_pow_lt hn (by omega)
  have hmul : b * (b + 1) ^ n < b * (2 * b ^ n) := by
    calc
      b * (b + 1) ^ n
          ≤ (2 * (b - n)) * (b + 1) ^ n := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * ((b - n) * (b + 1) ^ n) := Nat.mul_assoc _ _ _
      _ < 2 * b ^ (n + 1) := Nat.mul_lt_mul_of_pos_left hstrict (by omega)
      _ = b * (2 * b ^ n) := by
          rw [Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm 2 b, Nat.mul_assoc]
  have hhi : (b + 1) ^ n < 2 ^ (4 * m ^ 2 + 1) := by
    rw [Nat.pow_succ', ← hbn]; exact Nat.lt_of_mul_lt_mul_left hmul
  exact bitLen_eq_of_le_lt hlo hhi

/-! ### Non-vacuity and composition smoke tests -/

/-- A 2-operation straight-line program on one input computing `x ↦ (x + 1) ^ 2`. -/
def addOneSqProg : ArithSLP 1 2 :=
  (ArithSLP.nil.step .add (.reg 0) (.const 1)).step .pow (.reg 1) (.const 2)

/-- Executing `addOneSqProg` on `inp` produces `(inp 0 + 1) ^ 2` in output register `2`. -/
theorem addOneSqProg_run (inp : Fin 1 → ℕ) :
    addOneSqProg.run inp ⟨2, by omega⟩ = (inp 0 + 1) ^ 2 := by
  simp [addOneSqProg, ArithSLP.run_snoc_apply]

/-- `addOneSqProg` uses no division or remainder operations and therefore satisfies `SafeDiv`. -/
theorem addOneSqProg_safeDiv (inp : Fin 1 → ℕ) : addOneSqProg.SafeDiv inp := by
  simp [addOneSqProg]

/-- `addOneSqProg` uses no truncated subtractions and therefore satisfies `ExactSub`. -/
theorem addOneSqProg_exactSub (inp : Fin 1 → ℕ) : addOneSqProg.ExactSub inp := by
  simp [addOneSqProg]

/-- The maximum register value during `addOneSqProg.run inp` is `(inp 0 + 1) ^ 2`. -/
theorem addOneSqProg_maxVal (inp : Fin 1 → ℕ) :
    addOneSqProg.maxVal inp = (inp 0 + 1) ^ 2 := by
  have hle : inp 0 + 1 ≤ (inp 0 + 1) ^ 2 := Nat.le_self_pow (by decide) _
  simp [addOneSqProg, ArithSLP.run_snoc_apply, max_eq_right hle]

/-- Composing `addOneSqProg` with itself via `ArithSLP.call` gives a 4-operation straight-line
program computing `x ↦ ((x + 1) ^ 2 + 1) ^ 2`. -/
def addOneSqTwiceProg : ArithSLP 1 4 :=
  addOneSqProg.call addOneSqProg (fun _ ↦ .reg ⟨2, by omega⟩)

/-- Executing `addOneSqTwiceProg` on `inp` produces `((inp 0 + 1) ^ 2 + 1) ^ 2` in register `4`. -/
theorem addOneSqTwiceProg_run (inp : Fin 1 → ℕ) :
    addOneSqTwiceProg.run inp ⟨4, by omega⟩ = ((inp 0 + 1) ^ 2 + 1) ^ 2 := by
  unfold addOneSqTwiceProg
  rw [addOneSqProg.run_call_new_mk addOneSqProg _ inp (j := 1) (by omega)]
  have hwire : (fun _ : Fin 1 ↦ (Operand.reg ⟨2, by omega⟩).eval (addOneSqProg.run inp)) =
      fun _ ↦ (inp 0 + 1) ^ 2 := funext fun _ ↦ addOneSqProg_run inp
  rw [hwire]
  exact addOneSqProg_run (fun _ ↦ (inp 0 + 1) ^ 2)

/-- `addOneSqTwiceProg` satisfies `SafeDiv` via `ArithSLP.safeDiv_call_iff`. -/
theorem addOneSqTwiceProg_safeDiv (inp : Fin 1 → ℕ) : addOneSqTwiceProg.SafeDiv inp := by
  unfold addOneSqTwiceProg
  rw [ArithSLP.safeDiv_call_iff]
  exact ⟨addOneSqProg_safeDiv inp, addOneSqProg_safeDiv _⟩

/-- `addOneSqTwiceProg` satisfies `ExactSub` via `ArithSLP.exactSub_call_iff`. -/
theorem addOneSqTwiceProg_exactSub (inp : Fin 1 → ℕ) : addOneSqTwiceProg.ExactSub inp := by
  unfold addOneSqTwiceProg
  rw [ArithSLP.exactSub_call_iff]
  exact ⟨addOneSqProg_exactSub inp, addOneSqProg_exactSub _⟩

/-- The maximum register value of `addOneSqTwiceProg` on `inp` is `((inp 0 + 1) ^ 2 + 1) ^ 2`. -/
theorem addOneSqTwiceProg_maxVal (inp : Fin 1 → ℕ) :
    addOneSqTwiceProg.maxVal inp = ((inp 0 + 1) ^ 2 + 1) ^ 2 := by
  unfold addOneSqTwiceProg
  rw [ArithSLP.maxVal_call, addOneSqProg_maxVal]
  have hwire : (fun _ : Fin 1 ↦ (Operand.reg ⟨2, by omega⟩).eval (addOneSqProg.run inp)) =
      fun _ ↦ (inp 0 + 1) ^ 2 := funext fun _ ↦ addOneSqProg_run inp
  have hle : (inp 0 + 1) ^ 2 + 1 ≤ ((inp 0 + 1) ^ 2 + 1) ^ 2 := Nat.le_self_pow (by decide) _
  have hstep : addOneSqProg.maxStepVal (fun _ ↦ (inp 0 + 1) ^ 2) =
      ((inp 0 + 1) ^ 2 + 1) ^ 2 := by
    simp [addOneSqProg, ArithSLP.run_snoc_apply, max_eq_right hle]
  rw [hwire, hstep]
  exact max_eq_right ((Nat.le_succ _).trans hle)

end Papers.arxiv_2609_28649.SLP
