module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Giesbrecht, "Computing Smith Forms
   Modulo $p^2$ of Sparse Matrices Faster Than Matrix Multiplication", arXiv:2607.05800,
   https://arxiv.org/abs/2607.05800. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05800.GaloisRingSNF
public import Cslib.Algorithms.Lean.Query.FreeM
public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Exponent
public import Mathlib.Analysis.SpecificLimits.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.Synthesis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural Arithmetic Query Model, Fast Matrix Multiplication, and Randomized Analysis

This module defines the structural query/cost computational model built on `Cslib.FreeM` used
throughout the formalization of `arXiv:2607.05800`:

1. **Elementary field and black-box matrix query monads** (`FieldOpQuery`, `FieldBBQuery`,
   `FieldVecQuery`), with structural operation counts derived from `Cslib.FreeM.cost` (no trusted
   cost annotations).
2. **Compilation of arithmetic matrix-multiplication circuits** (`Cslib.Circuits.Circuit` with
   `ComputesMatMul`) into `FreeM (FieldOpQuery F)` (`runMatMulCircuit`), together with the
   unconditional schoolbook exponent `ω = 3` (`hasMatMulBound_three`, `hasUniformMatMulBound_three`)
   and the connection to `AdmissibleExponent`.
-/

public section

namespace Papers.arxiv_2607_05800

open Cslib Cslib.FreeM Cslib.Circuits Cslib.Circuits.Arithmetic.MatrixMultiplication
open Polynomial BigOperators

/-! ### Elementary field operation query monad -/

/-- Elementary field arithmetic queries over a carrier `F`, each charged unit cost. -/
inductive FieldOpQuery (F : Type) : Type → Type where
  /-- Field addition `a + b`. -/
  | add (a b : F) : FieldOpQuery F F
  /-- Field subtraction `a - b`. -/
  | sub (a b : F) : FieldOpQuery F F
  /-- Field negation `-a`. -/
  | neg (a : F) : FieldOpQuery F F
  /-- Field multiplication `a * b`. -/
  | mul (a b : F) : FieldOpQuery F F
  /-- Field inversion `a⁻¹`. -/
  | inv (a : F) : FieldOpQuery F F
  /-- Zero test `a == 0`. -/
  | isZero (a : F) : FieldOpQuery F Bool

/-- Canonical oracle evaluating elementary field operations over a field `F`. -/
def fieldOpOracle {F : Type} [Field F] [DecidableEq F] :
    {ι : Type} → FieldOpQuery F ι → ι
  | _, .add a b => a + b
  | _, .sub a b => a - b
  | _, .neg a => -a
  | _, .mul a b => a * b
  | _, .inv a => a⁻¹
  | _, .isZero a => decide (a = 0)

@[simp]
theorem fieldOpOracle_add {F : Type} [Field F] [DecidableEq F] (a b : F) :
    fieldOpOracle (.add a b) = a + b := by simp [fieldOpOracle]

@[simp]
theorem fieldOpOracle_sub {F : Type} [Field F] [DecidableEq F] (a b : F) :
    fieldOpOracle (.sub a b) = a - b := by simp [fieldOpOracle]

@[simp]
theorem fieldOpOracle_neg {F : Type} [Field F] [DecidableEq F] (a : F) :
    fieldOpOracle (.neg a) = -a := by simp [fieldOpOracle]

@[simp]
theorem fieldOpOracle_mul {F : Type} [Field F] [DecidableEq F] (a b : F) :
    fieldOpOracle (.mul a b) = a * b := by simp [fieldOpOracle]

@[simp]
theorem fieldOpOracle_inv {F : Type} [Field F] [DecidableEq F] (a : F) :
    fieldOpOracle (.inv a) = a⁻¹ := by simp [fieldOpOracle]

@[simp]
theorem fieldOpOracle_isZero {F : Type} [Field F] [DecidableEq F] (a : F) :
    fieldOpOracle (.isZero a) = decide (a = 0) := by simp [fieldOpOracle]

/-- Single field addition step in `FreeM (FieldOpQuery F)`. -/
def addM {F : Type} (a b : F) : FreeM (FieldOpQuery F) F :=
  FreeM.lift (.add a b)

/-- Single field subtraction step in `FreeM (FieldOpQuery F)`. -/
def subM {F : Type} (a b : F) : FreeM (FieldOpQuery F) F :=
  FreeM.lift (.sub a b)

/-- Single field negation step in `FreeM (FieldOpQuery F)`. -/
def negM {F : Type} (a : F) : FreeM (FieldOpQuery F) F :=
  FreeM.lift (.neg a)

/-- Single field multiplication step in `FreeM (FieldOpQuery F)`. -/
def mulM {F : Type} (a b : F) : FreeM (FieldOpQuery F) F :=
  FreeM.lift (.mul a b)

/-- Single field inversion step in `FreeM (FieldOpQuery F)`. -/
def invM {F : Type} (a : F) : FreeM (FieldOpQuery F) F :=
  FreeM.lift (.inv a)

/-- Single field zero-test step in `FreeM (FieldOpQuery F)`. -/
def isZeroM {F : Type} (a : F) : FreeM (FieldOpQuery F) Bool :=
  FreeM.lift (.isZero a)

@[simp]
theorem eval_addM {F : Type} [Field F] [DecidableEq F] (a b : F) :
    (addM a b).eval fieldOpOracle = a + b := by
  simp [addM, fieldOpOracle]

@[simp]
theorem eval_subM {F : Type} [Field F] [DecidableEq F] (a b : F) :
    (subM a b).eval fieldOpOracle = a - b := by
  simp [subM, fieldOpOracle]

@[simp]
theorem eval_negM {F : Type} [Field F] [DecidableEq F] (a : F) :
    (negM a).eval fieldOpOracle = -a := by
  simp [negM, fieldOpOracle]

@[simp]
theorem eval_mulM {F : Type} [Field F] [DecidableEq F] (a b : F) :
    (mulM a b).eval fieldOpOracle = a * b := by
  simp [mulM, fieldOpOracle]

@[simp]
theorem eval_invM {F : Type} [Field F] [DecidableEq F] (a : F) :
    (invM a).eval fieldOpOracle = a⁻¹ := by
  simp [invM, fieldOpOracle]

@[simp]
theorem eval_isZeroM {F : Type} [Field F] [DecidableEq F] (a : F) :
    (isZeroM a).eval fieldOpOracle = decide (a = 0) := by
  simp [isZeroM, fieldOpOracle]

@[simp]
theorem countQueries_addM {F : Type} [Field F] [DecidableEq F] (a b : F) :
    (addM a b).countQueries fieldOpOracle = 1 := by
  simp [addM, countQueries_eq_cost_one]

@[simp]
theorem countQueries_subM {F : Type} [Field F] [DecidableEq F] (a b : F) :
    (subM a b).countQueries fieldOpOracle = 1 := by
  simp [subM, countQueries_eq_cost_one]

@[simp]
theorem countQueries_negM {F : Type} [Field F] [DecidableEq F] (a : F) :
    (negM a).countQueries fieldOpOracle = 1 := by
  simp [negM, countQueries_eq_cost_one]

@[simp]
theorem countQueries_mulM {F : Type} [Field F] [DecidableEq F] (a b : F) :
    (mulM a b).countQueries fieldOpOracle = 1 := by
  simp [mulM, countQueries_eq_cost_one]

@[simp]
theorem countQueries_invM {F : Type} [Field F] [DecidableEq F] (a : F) :
    (invM a).countQueries fieldOpOracle = 1 := by
  simp [invM, countQueries_eq_cost_one]

@[simp]
theorem countQueries_isZeroM {F : Type} [Field F] [DecidableEq F] (a : F) :
    (isZeroM a).countQueries fieldOpOracle = 1 := by
  simp [isZeroM, countQueries_eq_cost_one]

universe v

/-! ### Structured loops over `Fin` inside `FreeM` -/

/-- Execute a family of monadic actions indexed by `Fin n` sequentially, collecting results. -/
def seqFinM {Q : Type → Type v} {α : Type} :
    {n : ℕ} → (Fin n → FreeM Q α) → FreeM Q (Fin n → α)
  | 0, _ => pure Fin.elim0
  | _ + 1, f => do
      let head ← f 0
      let tail ← seqFinM fun i => f i.succ
      pure (Fin.cons head tail)

/-- Evaluating `seqFinM` evaluates each coordinate independently. -/
theorem eval_seqFinM {Q : Type → Type v} {α : Type}
    (oracle : {ι : Type} → Q ι → ι) :
    ∀ {n : ℕ} (f : Fin n → FreeM Q α),
      (seqFinM f).eval oracle = fun i => (f i).eval oracle
  | 0, _ => by funext i; exact Fin.elim0 i
  | _ + 1, f => by
      simp only [seqFinM, eval_bind, eval_pure, eval_seqFinM oracle]
      funext i
      refine Fin.cases ?_ ?_ i <;> simp

/-- Cost of `seqFinM` is the sum of the coordinate costs. -/
theorem cost_seqFinM {Q : Type → Type v} {α : Type}
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℕ) :
    ∀ {n : ℕ} (f : Fin n → FreeM Q α),
      (seqFinM f).cost oracle weight = ∑ i : Fin n, (f i).cost oracle weight
  | 0, _ => by simp [seqFinM]
  | _ + 1, f => by
      simp only [seqFinM, cost_bind, cost_pure, add_zero, cost_seqFinM oracle weight,
        Fin.sum_univ_succ]

/-- Query count of `seqFinM` is the sum of coordinate query counts. -/
theorem countQueries_seqFinM {Q : Type → Type v} {α : Type}
    (oracle : {ι : Type} → Q ι → ι) {n : ℕ} (f : Fin n → FreeM Q α) :
    (seqFinM f).countQueries oracle = ∑ i : Fin n, (f i).countQueries oracle :=
  cost_seqFinM oracle (fun _ => 1) f

/-- Build an `m × n` matrix by executing an entrywise action in `FreeM Q`. -/
def buildMatrixM {Q : Type → Type v} {α : Type} {m n : ℕ}
    (f : Fin m → Fin n → FreeM Q α) : FreeM Q (Matrix (Fin m) (Fin n) α) := do
  let rows ← seqFinM fun i => seqFinM fun j => f i j
  pure (Matrix.of rows)

/-- Evaluating `buildMatrixM` computes the entrywise evaluation matrix. -/
theorem eval_buildMatrixM {Q : Type → Type v} {α : Type} {m n : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (f : Fin m → Fin n → FreeM Q α) :
    (buildMatrixM f).eval oracle = Matrix.of fun i j => (f i j).eval oracle := by
  simp only [buildMatrixM, eval_bind, eval_pure, eval_seqFinM]

/-- Cost of `buildMatrixM` is the double sum of entry costs. -/
theorem cost_buildMatrixM {Q : Type → Type v} {α : Type} {m n : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℕ)
    (f : Fin m → Fin n → FreeM Q α) :
    (buildMatrixM f).cost oracle weight =
      ∑ i : Fin m, ∑ j : Fin n, (f i j).cost oracle weight := by
  simp only [buildMatrixM, cost_bind, cost_pure, add_zero, cost_seqFinM]

/-- Sum `k` elements of `F` sequentially using `addM`. -/
def sumFinM {F : Type} [Zero F] : {k : ℕ} → (Fin k → F) → FreeM (FieldOpQuery F) F
  | 0, _ => pure 0
  | _ + 1, f => do
      let tail ← sumFinM fun i => f i.succ
      addM (f 0) tail

/-- `sumFinM` evaluates to `∑ i, f i`. -/
theorem eval_sumFinM {F : Type} [Field F] [DecidableEq F] :
    ∀ {k : ℕ} (f : Fin k → F), (sumFinM f).eval fieldOpOracle = ∑ i : Fin k, f i
  | 0, _ => by simp [sumFinM]
  | _ + 1, f => by
      simp only [sumFinM, eval_bind, eval_addM, eval_sumFinM, Fin.sum_univ_succ]

/-- `sumFinM` makes exactly `k` addition queries. -/
theorem countQueries_sumFinM {F : Type} [Field F] [DecidableEq F] :
    ∀ {k : ℕ} (f : Fin k → F), (sumFinM f).countQueries fieldOpOracle = k
  | 0, _ => by simp [sumFinM, countQueries]
  | k + 1, f => by
      have ih := countQueries_sumFinM (fun i : Fin k => f i.succ)
      simp only [sumFinM, countQueries_eq_cost_one, cost_bind, addM, cost_lift] at ih ⊢
      omega

/-- Compute the dot product `∑ i, u i * v i` in `2 * k` field operations. -/
def dotProdM {F : Type} [Zero F] {k : ℕ} (u v : Fin k → F) : FreeM (FieldOpQuery F) F := do
  let prods ← seqFinM fun i => mulM (u i) (v i)
  sumFinM prods

/-- `dotProdM` evaluates to `∑ i, u i * v i`. -/
theorem eval_dotProdM {F : Type} [Field F] [DecidableEq F] {k : ℕ} (u v : Fin k → F) :
    (dotProdM u v).eval fieldOpOracle = ∑ i : Fin k, u i * v i := by
  simp only [dotProdM, eval_bind, eval_seqFinM, eval_mulM, eval_sumFinM]

/-- `dotProdM` uses `2 * k` field operations. -/
theorem countQueries_dotProdM {F : Type} [Field F] [DecidableEq F] {k : ℕ} (u v : Fin k → F) :
    (dotProdM u v).countQueries fieldOpOracle = 2 * k := by
  have hsum := countQueries_sumFinM (F := F)
    ((seqFinM fun i => mulM (u i) (v i)).eval fieldOpOracle)
  simp only [dotProdM, countQueries_eq_cost_one, cost_bind, cost_seqFinM, mulM, cost_lift,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum ⊢
  omega

/-- Entrywise matrix addition in `m * n` field operations. -/
def matAddM {F : Type} {m n : ℕ} (A B : Matrix (Fin m) (Fin n) F) :
    FreeM (FieldOpQuery F) (Matrix (Fin m) (Fin n) F) :=
  buildMatrixM fun i j => addM (A i j) (B i j)

/-- `matAddM` evaluates to `A + B`. -/
theorem eval_matAddM {F : Type} [Field F] [DecidableEq F] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) F) :
    (matAddM A B).eval fieldOpOracle = A + B := by
  ext i j; simp [matAddM, eval_buildMatrixM]

/-- `matAddM` costs `m * n` field operations. -/
theorem countQueries_matAddM {F : Type} [Field F] [DecidableEq F] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) F) :
    (matAddM A B).countQueries fieldOpOracle = m * n := by
  simp [matAddM, countQueries_eq_cost_one, cost_buildMatrixM, addM]

/-- Entrywise matrix subtraction in `m * n` field operations. -/
def matSubM {F : Type} {m n : ℕ} (A B : Matrix (Fin m) (Fin n) F) :
    FreeM (FieldOpQuery F) (Matrix (Fin m) (Fin n) F) :=
  buildMatrixM fun i j => subM (A i j) (B i j)

/-- `matSubM` evaluates to `A - B`. -/
theorem eval_matSubM {F : Type} [Field F] [DecidableEq F] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) F) :
    (matSubM A B).eval fieldOpOracle = A - B := by
  ext i j; simp [matSubM, eval_buildMatrixM]

/-- `matSubM` costs `m * n` field operations. -/
theorem countQueries_matSubM {F : Type} [Field F] [DecidableEq F] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) F) :
    (matSubM A B).countQueries fieldOpOracle = m * n := by
  simp [matSubM, countQueries_eq_cost_one, cost_buildMatrixM, subM]

/-- Entrywise matrix negation in `m * n` field operations. -/
def matNegM {F : Type} {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    FreeM (FieldOpQuery F) (Matrix (Fin m) (Fin n) F) :=
  buildMatrixM fun i j => negM (A i j)

/-- `matNegM` evaluates to `-A`. -/
theorem eval_matNegM {F : Type} [Field F] [DecidableEq F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) :
    (matNegM A).eval fieldOpOracle = -A := by
  ext i j; simp [matNegM, eval_buildMatrixM]

/-- `matNegM` costs `m * n` field operations. -/
theorem countQueries_matNegM {F : Type} [Field F] [DecidableEq F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) :
    (matNegM A).countQueries fieldOpOracle = m * n := by
  simp [matNegM, countQueries_eq_cost_one, cost_buildMatrixM, negM]

/-- Entrywise scalar-matrix multiplication in `m * n` field operations. -/
def matScaleM {F : Type} {m n : ℕ} (c : F) (A : Matrix (Fin m) (Fin n) F) :
    FreeM (FieldOpQuery F) (Matrix (Fin m) (Fin n) F) :=
  buildMatrixM fun i j => mulM c (A i j)

/-- `matScaleM` evaluates to `c • A`. -/
theorem eval_matScaleM {F : Type} [Field F] [DecidableEq F] {m n : ℕ}
    (c : F) (A : Matrix (Fin m) (Fin n) F) :
    (matScaleM c A).eval fieldOpOracle = c • A := by
  ext i j; simp [matScaleM, eval_buildMatrixM]

/-- `matScaleM` costs `m * n` field operations. -/
theorem countQueries_matScaleM {F : Type} [Field F] [DecidableEq F] {m n : ℕ}
    (c : F) (A : Matrix (Fin m) (Fin n) F) :
    (matScaleM c A).countQueries fieldOpOracle = m * n := by
  simp [matScaleM, countQueries_eq_cost_one, cost_buildMatrixM, mulM]

/-- Test matrix equality `A = B` in `2 * m * n` field operations by subtracting and testing zero. -/
def matEqM {F : Type} {m n : ℕ} (A B : Matrix (Fin m) (Fin n) F) :
    FreeM (FieldOpQuery F) Bool := do
  let D ← matSubM A B
  let flags ← buildMatrixM fun i j => isZeroM (D i j)
  pure ((List.finRange m).all fun i => (List.finRange n).all fun j => flags i j)

/-- `matEqM` returns `true` iff `A = B`. -/
theorem eval_matEqM {F : Type} [Field F] [DecidableEq F] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) F) :
    (matEqM A B).eval fieldOpOracle = decide (A = B) := by
  simp only [matEqM, eval_bind, eval_matSubM, eval_buildMatrixM, eval_isZeroM, eval_pure]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_finRange, forall_const, Matrix.of_apply,
    decide_eq_true_eq, Matrix.sub_apply, sub_eq_zero]
  exact ⟨fun h => Matrix.ext h, fun h i j => congrFun (congrFun h i) j⟩

/-- `matEqM` costs `2 * m * n` field operations. -/
theorem countQueries_matEqM {F : Type} [Field F] [DecidableEq F] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) F) :
    (matEqM A B).countQueries fieldOpOracle = 2 * (m * n) := by
  have h1 := countQueries_matSubM A B
  simp only [matEqM, countQueries_eq_cost_one, cost_bind, cost_buildMatrixM, isZeroM, cost_lift,
    cost_pure, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one] at h1 ⊢
  omega

/-- Schoolbook matrix multiplication `A * B` in `2 * m * k * n` field operations. -/
def matMulSchoolbookM {F : Type} [Zero F] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (B : Matrix (Fin k) (Fin n) F) :
    FreeM (FieldOpQuery F) (Matrix (Fin m) (Fin n) F) :=
  buildMatrixM fun i j => dotProdM (fun l => A i l) (fun l => B l j)

/-- `matMulSchoolbookM` evaluates to `A * B`. -/
theorem eval_matMulSchoolbookM {F : Type} [Field F] [DecidableEq F] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (B : Matrix (Fin k) (Fin n) F) :
    (matMulSchoolbookM A B).eval fieldOpOracle = A * B := by
  ext i j
  simp [matMulSchoolbookM, eval_buildMatrixM, eval_dotProdM, Matrix.mul_apply]

/-- `matMulSchoolbookM` uses `2 * m * k * n` field operations. -/
theorem countQueries_matMulSchoolbookM {F : Type} [Field F] [DecidableEq F] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) F) (B : Matrix (Fin k) (Fin n) F) :
    (matMulSchoolbookM A B).countQueries fieldOpOracle = 2 * m * k * n := by
  simp only [matMulSchoolbookM, countQueries_eq_cost_one, cost_buildMatrixM]
  have hdot : ∀ (i : Fin m) (j : Fin n),
      (dotProdM (fun l => A i l) (fun l => B l j)).cost fieldOpOracle (fun _ => 1) = 2 * k :=
    fun i j => countQueries_dotProdM _ _
  simp only [hdot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-! ### Compiling `Cslib` arithmetic matrix-multiplication circuits into `FreeM` -/

private def runArithOp {F : Type} :
    (op : ArithOp F) → (Fin (ArithOp.arity F op) → F) → FreeM (FieldOpQuery F) F
  | .add, args => addM (args 0) (args 1)
  | .mul, args => mulM (args 0) (args 1)
  | .const c, _ => pure c

private theorem eval_runArithOp {F : Type} [Field F] [DecidableEq F]
    (op : ArithOp F) (args : Fin (ArithOp.arity F op) → F) :
    (runArithOp op args).eval fieldOpOracle = arithInterpretation F op args := by
  cases op <;> simp [runArithOp, arithInterpretation, arithInterpretationWith]

private theorem countQueries_runArithOp_le {F : Type} [Field F] [DecidableEq F]
    (op : ArithOp F) (args : Fin (ArithOp.arity F op) → F) :
    (runArithOp op args).countQueries fieldOpOracle ≤ 1 := by
  cases op <;> simp [runArithOp, countQueries_eq_cost_one, addM, mulM]

/-- Execute a straight-line arithmetic `Program` inside `FreeM (FieldOpQuery F)`. -/
def runArithProgram {F : Type} {inputCount : ℕ} :
    {gateCount : ℕ} → Program (arithSignature F) inputCount gateCount →
      (Fin inputCount → F) → FreeM (FieldOpQuery F) (Fin gateCount → F)
  | _, .empty, _ => pure Fin.elim0
  | _, .gate q line, x => do
      let prior ← runArithProgram q x
      let val ← runArithOp line.op (Wire.elim x prior ∘ line.wires)
      pure (Fin.lastCases val prior)

/-- `runArithProgram` evaluates identically to `Program.eval (arithInterpretation F)`. -/
theorem eval_runArithProgram {F : Type} [Field F] [DecidableEq F] {inputCount : ℕ} :
    ∀ {gateCount : ℕ} (p : Program (arithSignature F) inputCount gateCount)
      (x : Fin inputCount → F),
      (runArithProgram p x).eval fieldOpOracle = p.eval (arithInterpretation F) x
  | _, .empty, _ => rfl
  | _, .gate q line, x => by
      simp only [runArithProgram, eval_bind, eval_pure, eval_runArithProgram q x,
        eval_runArithOp, Program.eval, Line.eval]

/-- `runArithProgram` uses at most `gateCount` elementary field operations. -/
theorem countQueries_runArithProgram_le {F : Type} [Field F] [DecidableEq F] {inputCount : ℕ} :
    ∀ {gateCount : ℕ} (p : Program (arithSignature F) inputCount gateCount)
      (x : Fin inputCount → F),
      (runArithProgram p x).countQueries fieldOpOracle ≤ gateCount
  | 0, .empty, _ => le_rfl
  | k + 1, .gate q line, x => by
      have ih := countQueries_runArithProgram_le q x
      have hop := countQueries_runArithOp_le line.op
        (Wire.elim x ((runArithProgram q x).eval fieldOpOracle) ∘ line.wires)
      simp only [runArithProgram, countQueries_eq_cost_one, cost_bind, cost_pure, add_zero]
        at ih hop ⊢
      omega

/-- Compile any `s × s` arithmetic matrix-multiplication circuit into `FreeM (FieldOpQuery F)`. -/
def runMatMulCircuit {F : Type} {s : ℕ}
    (C : Circuit (arithSignature F) (s * s + s * s) (s * s))
    (A B : Matrix (Fin s) (Fin s) F) :
    FreeM (FieldOpQuery F) (Matrix (Fin s) (Fin s) F) := do
  let x := matrixInputs F A B
  let gates ← runArithProgram C.program x
  pure (Matrix.of fun i j => Wire.elim x gates (C.outputs (finProdFinEquiv (i, j))))

/-- If `C` satisfies `ComputesMatMul F C`, then `runMatMulCircuit C A B` evaluates to `A * B`. -/
theorem eval_runMatMulCircuit {F : Type} [Field F] [DecidableEq F] {s : ℕ}
    (C : Circuit (arithSignature F) (s * s + s * s) (s * s))
    (hC : ComputesMatMul F C) (A B : Matrix (Fin s) (Fin s) F) :
    (runMatMulCircuit C A B).eval fieldOpOracle = A * B := by
  ext i j
  simp only [runMatMulCircuit, eval_bind, eval_pure, eval_runArithProgram, Matrix.of_apply]
  have h1 := congrFun (hC A B) (finProdFinEquiv (i, j))
  simpa only [Circuit.eval, Program.trace, Function.comp_apply, entry,
    Equiv.symm_apply_apply] using h1

/-- `runMatMulCircuit C A B` performs at most `C.size` field operations. -/
theorem countQueries_runMatMulCircuit_le {F : Type} [Field F] [DecidableEq F] {s : ℕ}
    (C : Circuit (arithSignature F) (s * s + s * s) (s * s))
    (A B : Matrix (Fin s) (Fin s) F) :
    (runMatMulCircuit C A B).countQueries fieldOpOracle ≤ C.size := by
  simpa only [runMatMulCircuit, countQueries_eq_cost_one, cost_bind, cost_pure, add_zero] using
    countQueries_runArithProgram_le C.program (matrixInputs F A B)

/-! ### Matrix-multiplication exponent bounds -/

/-- Matrix multiplication over `F` admits arithmetic circuits of size at most `c * s ^ ω` for every
dimension `s ≥ 1`. -/
@[expose] def HasMatMulBound (F : Type) [CommSemiring F] (ω c : ℝ) : Prop :=
  0 < c ∧ ∀ s : ℕ, 1 ≤ s →
    ∃ C : Circuit (arithSignature F) (s * s + s * s) (s * s),
      ComputesMatMul F C ∧ (C.size : ℝ) ≤ c * (s : ℝ) ^ ω

/-- Any `AdmissibleExponent F τ` gives `HasMatMulBound F (τ + ε) c` for every `ε > 0`. -/
theorem hasMatMulBound_of_admissibleExponent {F : Type} [CommSemiring F] {τ ε : ℝ}
    (h : AdmissibleExponent F τ) (hε : 0 < ε) :
    ∃ c : ℝ, HasMatMulBound F (τ + ε) c :=
  h ε hε

/-- Explicit schoolbook arithmetic circuit for `s × s` matrix multiplication of size
`≤ 2 * s ^ 3 + 1` over any commutative semiring `F`. -/
theorem exists_schoolbook_matMul_circuit (F : Type) [CommSemiring F] (s : ℕ) :
    ∃ C : Circuit (arithSignature F) (s * s + s * s) (s * s),
      ComputesMatMul F C ∧ C.size ≤ 2 * s ^ 3 + 1 := by
  let leftM : (Fin (s * s + s * s) → F) → Matrix (Fin s) (Fin s) F :=
    fun x => Matrix.of fun i j => x (Fin.castAdd (s * s) (finProdFinEquiv (i, j)))
  let rightM : (Fin (s * s + s * s) → F) → Matrix (Fin s) (Fin s) F :=
    fun x => Matrix.of fun i j => x (Fin.natAdd (s * s) (finProdFinEquiv (i, j)))
  let prodFun : Fin (s * s) → (Fin (s * s + s * s) → F) → F :=
    fun t x => entry F (leftM x * rightM x) t
  have h0 : (fun _ : Fin (s * s + s * s) → F => (0 : F)) ∈
      inputs (s * s + s * s) ∪ {fun _ => (0 : F)} :=
    Set.mem_union_right _ rfl
  have hentry (t : Fin (s * s)) :
      Synthesis (arithInterpretation F) (inputs (s * s + s * s) ∪ {fun _ => (0 : F)})
        {prodFun t} (s * 2) := by
    have hsum := Synthesis.arith_sum (constant := id) (Finset.univ : Finset (Fin s))
      (fun j x => leftM x (finProdFinEquiv.symm t).1 j *
        rightM x j (finProdFinEquiv.symm t).2) (fun _ => 1) h0 fun j _ =>
      Synthesis.arith_mul
        (Set.mem_union_left _ ⟨Fin.castAdd (s * s)
          (finProdFinEquiv ((finProdFinEquiv.symm t).1, j)), rfl⟩)
        (Set.mem_union_left _ ⟨Fin.natAdd (s * s)
          (finProdFinEquiv (j, (finProdFinEquiv.symm t).2)), rfl⟩)
    refine hsum.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ?_) (by simp)
    funext x
    simp only [prodFun, entry, Matrix.mul_apply]
  have hsyn : Synthesis (arithInterpretation F) (inputs (s * s + s * s))
      (Set.range prodFun) (2 * s ^ 3 + 1) := by
    have hzero : Synthesis (arithInterpretation F) (inputs (s * s + s * s))
        {fun _ => (0 : F)} 1 :=
      Synthesis.arith_const (constant := id) (0 : F)
    have hfam := hzero.trans (Synthesis.family _ _ hentry)
    refine hfam.mono Set.Subset.rfl Set.Subset.rfl ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    nlinarith [Nat.zero_le s]
  obtain ⟨g, p, hg, _, hrange⟩ :=
    hsyn 0 .empty (fun _ hf => by rcases hf with ⟨i, rfl⟩; exact ⟨.input i, funext fun _ => rfl⟩)
  choose wires hw using fun t : Fin (s * s) => hrange ⟨t, rfl⟩
  refine ⟨⟨p, wires⟩, fun A B => funext fun t => ?_, by simpa using hg⟩
  have hval := congrFun (hw t) (matrixInputs F A B)
  have hL : leftM (matrixInputs F A B) = A := by
    ext i j
    simp only [leftM, Matrix.of_apply, matrixInputs, Fin.append_left, entry,
      Equiv.symm_apply_apply]
  have hR : rightM (matrixInputs F A B) = B := by
    ext i j
    simp only [rightM, Matrix.of_apply, matrixInputs, Fin.append_right, entry,
      Equiv.symm_apply_apply]
  simpa only [Circuit.eval, Program.wireFunction, Function.comp_apply, prodFun, hL, hR] using hval

/-- Unconditional classical matrix multiplication bound `ω = 3`, `c = 3` over every commutative
semiring `F`. -/
theorem hasMatMulBound_three (F : Type) [CommSemiring F] : HasMatMulBound F 3 3 := by
  refine ⟨by norm_num, fun s hs => ?_⟩
  obtain ⟨C, hC, hsize⟩ := exists_schoolbook_matMul_circuit F s
  refine ⟨C, hC, ?_⟩
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs3 : (1 : ℝ) ≤ (s : ℝ) ^ (3 : ℕ) := one_le_pow₀ hs1
  have hrpow : (s : ℝ) ^ (3 : ℝ) = (s : ℝ) ^ (3 : ℕ) := Real.rpow_natCast (s : ℝ) 3
  rw [hrpow]
  have hcast : (C.size : ℝ) ≤ 2 * (s : ℝ) ^ (3 : ℕ) + 1 := by exact_mod_cast hsize
  linarith

/-- Uniform matrix-multiplication exponent bound across all finite field extensions `ResField p f`
of `𝔽_p` (for a fixed prime `p`), with a single constant `c` independent of the extension degree. -/
@[expose] def HasUniformMatMulBound (p : ℕ) [Fact p.Prime] (ω c : ℝ) : Prop :=
  0 < c ∧ ∀ (f : ℤ[X]), f.Monic → Irreducible (f.map (Int.castRingHom (ZMod p))) →
    HasMatMulBound (ResField p f) ω c

/-- Unconditional classical uniform bound `ω = 3`, `c = 3` across all extensions of `𝔽_p`. -/
theorem hasUniformMatMulBound_three (p : ℕ) [Fact p.Prime] :
    HasUniformMatMulBound p 3 3 :=
  ⟨by norm_num, fun f _ _ => hasMatMulBound_three (ResField p f)⟩

/-- Execute fast `s × s` matrix multiplication inside `FreeM (FieldOpQuery F)` using a circuit
witnessed by `HasMatMulBound F ω c` (falling back to trivial empty multiplication for `s = 0`). -/
noncomputable def matMulFastM {F : Type} [Field F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {s : ℕ}
    (A B : Matrix (Fin s) (Fin s) F) :
    FreeM (FieldOpQuery F) (Matrix (Fin s) (Fin s) F) :=
  if hs : 1 ≤ s then
    runMatMulCircuit (hmm.2 s hs).choose A B
  else
    pure (Matrix.of fun i _ => (hs (Nat.pos_of_ne_zero (Fin.pos i).ne')).elim)

/-- `matMulFastM` computes `A * B`. -/
theorem eval_matMulFastM {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {s : ℕ} (A B : Matrix (Fin s) (Fin s) F) :
    (matMulFastM hmm A B).eval fieldOpOracle = A * B := by
  by_cases hs : 1 ≤ s
  · rw [matMulFastM, dite_eq_left hs]
    exact eval_runMatMulCircuit _ (hmm.2 s hs).choose_spec.1 A B
  · rw [matMulFastM, dite_eq_right hs]
    ext i j
    exact (hs (Nat.pos_of_ne_zero (Fin.pos i).ne')).elim

/-- For `s ≥ 1`, `matMulFastM` costs at most `c * s ^ ω` field operations. -/
theorem countQueries_matMulFastM_le {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {s : ℕ} (hs : 1 ≤ s) (A B : Matrix (Fin s) (Fin s) F) :
    ((matMulFastM hmm A B).countQueries fieldOpOracle : ℝ) ≤ c * (s : ℝ) ^ ω := by
  rw [matMulFastM, dite_eq_left hs]
  exact le_trans (by exact_mod_cast countQueries_runMatMulCircuit_le _ A B)
    (hmm.2 s hs).choose_spec.2

/-! ### Black-box matrix-block and matrix-vector query monads -/

/-- Query type for algorithms over a field `F` with black-box access to block products
`X ↦ M * X` for `X ∈ F^{m × s}`. -/
inductive FieldBBQuery (F : Type) (m s : ℕ) : Type → Type 1 where
  /-- An elementary field operation (unit cost). -/
  | fieldOp {ι : Type} (q : FieldOpQuery F ι) : FieldBBQuery F m s ι
  /-- One black-box matrix-block product `X ↦ M * X` (charged `L_blk`). -/
  | matBlock (X : Matrix (Fin m) (Fin s) F) :
      FieldBBQuery F m s (Matrix (Fin m) (Fin s) F)

/-- Canonical oracle answering `FieldBBQuery F m s` for a matrix `M ∈ F^{m × m}`. -/
def fieldBBOracle {F : Type} [Field F] [DecidableEq F] {m s : ℕ}
    (M : Matrix (Fin m) (Fin m) F) : {ι : Type} → FieldBBQuery F m s ι → ι
  | _, .fieldOp q => fieldOpOracle q
  | _, .matBlock X => M * X

/-- Cost weight for `FieldBBQuery F m s`: unit cost per field op, `L_blk` per block product. -/
def fieldBBWeight {F : Type} {m s : ℕ} (L_blk : ℕ) :
    {ι : Type} → FieldBBQuery F m s ι → ℕ
  | _, .fieldOp _ => 1
  | _, .matBlock _ => L_blk

@[simp]
theorem fieldBBWeight_fieldOp {F : Type} {m s : ℕ} (L_blk : ℕ) {ι : Type} (q : FieldOpQuery F ι) :
    fieldBBWeight (m := m) (s := s) L_blk (.fieldOp q) = 1 := by
  rfl

@[simp]
theorem fieldBBWeight_matBlock {F : Type} {m s : ℕ} (L_blk : ℕ) (X : Matrix (Fin m) (Fin s) F) :
    fieldBBWeight L_blk (.matBlock X) = L_blk := by
  rfl

/-- Embed a pure `FieldOpQuery F` program into `FieldBBQuery F m s`. -/
def liftFieldOp {F : Type} {m s : ℕ} {α : Type}
    (p : FreeM (FieldOpQuery F) α) : FreeM (FieldBBQuery F m s) α :=
  p.liftM fun q => FreeM.lift (.fieldOp q)

/-- Evaluating `liftFieldOp p` agrees with evaluating `p` under `fieldOpOracle`. -/
theorem eval_liftFieldOp {F : Type} [Field F] [DecidableEq F] {m s : ℕ} {α : Type}
    (M : Matrix (Fin m) (Fin m) F) (p : FreeM (FieldOpQuery F) α) :
    (liftFieldOp (m := m) (s := s) p).eval (fieldBBOracle M) = p.eval fieldOpOracle := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
      simpa only [liftFieldOp, FreeM.bind_eq_bind, FreeM.liftM_lift_bind, eval_bind, eval_lift,
        fieldBBOracle] using ih (fieldOpOracle op)

/-- Cost of `liftFieldOp p` equals its field-operation query count. -/
theorem cost_liftFieldOp {F : Type} [Field F] [DecidableEq F] {m s : ℕ} {α : Type}
    (M : Matrix (Fin m) (Fin m) F) (L_blk : ℕ) (p : FreeM (FieldOpQuery F) α) :
    (liftFieldOp (m := m) (s := s) p).cost (fieldBBOracle M) (fieldBBWeight L_blk) =
      p.countQueries fieldOpOracle := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
      simpa only [liftFieldOp, FreeM.bind_eq_bind, FreeM.liftM_lift_bind, cost_bind, cost_lift,
        eval_lift, fieldBBOracle, fieldBBWeight, countQueries_eq_cost_one] using
          congrArg (1 + ·) (ih (fieldOpOracle op))

/-- Single black-box matrix-block query `X ↦ M * X`. -/
def matBlockM {F : Type} {m s : ℕ} (X : Matrix (Fin m) (Fin s) F) :
    FreeM (FieldBBQuery F m s) (Matrix (Fin m) (Fin s) F) :=
  FreeM.lift (.matBlock X)

@[simp]
theorem eval_matBlockM {F : Type} [Field F] [DecidableEq F] {m s : ℕ}
    (M : Matrix (Fin m) (Fin m) F) (X : Matrix (Fin m) (Fin s) F) :
    (matBlockM X).eval (fieldBBOracle M) = M * X := by
  simp [matBlockM, fieldBBOracle]

@[simp]
theorem cost_matBlockM {F : Type} [Field F] [DecidableEq F] {m s : ℕ}
    (M : Matrix (Fin m) (Fin m) F) (L_blk : ℕ) (X : Matrix (Fin m) (Fin s) F) :
    (matBlockM X).cost (fieldBBOracle M) (fieldBBWeight L_blk) = L_blk := by
  simp [matBlockM, fieldBBWeight]

/-- Query type with black-box access to single matrix-vector products `v ↦ M *ᵥ v`. -/
inductive FieldVecQuery (F : Type) (m : ℕ) : Type → Type 1 where
  /-- An elementary field operation (unit cost). -/
  | fieldOp {ι : Type} (q : FieldOpQuery F ι) : FieldVecQuery F m ι
  /-- One black-box matrix-vector product `v ↦ M *ᵥ v` (charged `L_vec`). -/
  | matVec (v : Fin m → F) : FieldVecQuery F m (Fin m → F)

/-- Canonical oracle answering `FieldVecQuery F m` for `M ∈ F^{m × m}`. -/
def fieldVecOracle {F : Type} [Field F] [DecidableEq F] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) F) : {ι : Type} → FieldVecQuery F m ι → ι
  | _, .fieldOp q => fieldOpOracle q
  | _, .matVec v => M.mulVec v

/-- Cost weight for `FieldVecQuery F m`: unit cost per field op, `L_vec` per vector product. -/
def fieldVecWeight {F : Type} {m : ℕ} (L_vec : ℕ) :
    {ι : Type} → FieldVecQuery F m ι → ℕ
  | _, .fieldOp _ => 1
  | _, .matVec _ => L_vec

/-- Compile a block-query program into a vector-query program by applying `matVec` columnwise. -/
def compileBlockFromVec {F : Type} {m s : ℕ} {α : Type}
    (p : FreeM (FieldBBQuery F m s) α) : FreeM (FieldVecQuery F m) α :=
  p.liftM fun
    | .fieldOp q => FreeM.lift (.fieldOp q)
    | .matBlock X => do
        let cols ← seqFinM fun j : Fin s => FreeM.lift (.matVec fun i => X i j)
        pure (Matrix.of fun i j => cols j i)

/-- `compileBlockFromVec` preserves evaluation semantics. -/
theorem eval_compileBlockFromVec {F : Type} [Field F] [DecidableEq F] {m s : ℕ} {α : Type}
    (M : Matrix (Fin m) (Fin m) F) (p : FreeM (FieldBBQuery F m s) α) :
    (compileBlockFromVec p).eval (fieldVecOracle M) = p.eval (fieldBBOracle M) := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
      cases op with
      | fieldOp q =>
          simpa only [compileBlockFromVec, FreeM.bind_eq_bind, FreeM.liftM_lift_bind, eval_bind,
            eval_lift, fieldVecOracle, fieldBBOracle] using ih (fieldOpOracle q)
      | matBlock X =>
          have hcol : (do
              let cols ← seqFinM fun j : Fin s =>
                FreeM.lift (FieldVecQuery.matVec fun i => X i j)
              pure (Matrix.of fun i j => cols j i)).eval (fieldVecOracle M) = M * X := by
            ext i j
            simp [eval_seqFinM, fieldVecOracle, Matrix.mulVec, Matrix.mul_apply, dotProduct]
          simpa only [compileBlockFromVec, FreeM.bind_eq_bind, FreeM.liftM_lift_bind, eval_bind,
            eval_lift, fieldBBOracle, hcol] using ih (M * X)

/-- `compileBlockFromVec` incurs exactly the cost with `L_blk = s * L_vec`. -/
theorem cost_compileBlockFromVec {F : Type} [Field F] [DecidableEq F] {m s : ℕ} {α : Type}
    (M : Matrix (Fin m) (Fin m) F) (L_vec : ℕ) (p : FreeM (FieldBBQuery F m s) α) :
    (compileBlockFromVec p).cost (fieldVecOracle M) (fieldVecWeight L_vec) =
      p.cost (fieldBBOracle M) (fieldBBWeight (s * L_vec)) := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
      cases op with
      | fieldOp q =>
          simpa only [compileBlockFromVec, FreeM.bind_eq_bind, FreeM.liftM_lift_bind, cost_bind,
            cost_lift, eval_lift, fieldVecOracle, fieldVecWeight, fieldBBOracle, fieldBBWeight]
              using congrArg (1 + ·) (ih (fieldOpOracle q))
      | matBlock X =>
          have hcol : (do
              let cols ← seqFinM fun j : Fin s =>
                FreeM.lift (FieldVecQuery.matVec fun i => X i j)
              pure (Matrix.of fun i j => cols j i)).eval (fieldVecOracle M) = M * X := by
            ext i j
            simp [eval_seqFinM, fieldVecOracle, Matrix.mulVec, Matrix.mul_apply, dotProduct]
          have hcost : (do
              let cols ← seqFinM fun j : Fin s =>
                FreeM.lift (FieldVecQuery.matVec fun i => X i j)
              pure (Matrix.of fun i j => cols j i)).cost (fieldVecOracle M)
                (fieldVecWeight L_vec) = s * L_vec := by
            simp [cost_seqFinM, fieldVecWeight]
          simp only [compileBlockFromVec, FreeM.bind_eq_bind, FreeM.liftM_lift_bind, cost_bind,
            cost_lift, eval_lift, hcol, hcost, fieldBBOracle, fieldBBWeight]
          exact congrArg (s * L_vec + ·) (ih (M * X))

/-- Compile a `FieldBBQuery F m' s'` program into a `FieldBBQuery F m s` program using an
explicit block-product implementation `applySub`. -/
def compileBlockSub {F : Type} {m' s' m s : ℕ} {α : Type}
    (applySub : Matrix (Fin m') (Fin s') F →
      FreeM (FieldBBQuery F m s) (Matrix (Fin m') (Fin s') F))
    (p : FreeM (FieldBBQuery F m' s') α) : FreeM (FieldBBQuery F m s) α :=
  p.liftM fun
    | .fieldOp q => FreeM.lift (.fieldOp q)
    | .matBlock X => applySub X

/-- Evaluation soundness of `compileBlockSub`. -/
theorem eval_compileBlockSub {F : Type} [Field F] [DecidableEq F] {m' s' m s : ℕ} {α : Type}
    (N : Matrix (Fin m') (Fin m') F) (M : Matrix (Fin m) (Fin m) F)
    (applySub : Matrix (Fin m') (Fin s') F →
      FreeM (FieldBBQuery F m s) (Matrix (Fin m') (Fin s') F))
    (happly : ∀ X, (applySub X).eval (fieldBBOracle M) = N * X)
    (p : FreeM (FieldBBQuery F m' s') α) :
    (compileBlockSub applySub p).eval (fieldBBOracle M) = p.eval (fieldBBOracle N) := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
      cases op with
      | fieldOp q =>
          simpa only [compileBlockSub, FreeM.bind_eq_bind, FreeM.liftM_lift_bind, eval_bind,
            eval_lift, fieldBBOracle] using ih (fieldOpOracle q)
      | matBlock X =>
          simpa only [compileBlockSub, FreeM.bind_eq_bind, FreeM.liftM_lift_bind, eval_bind,
            eval_lift, happly, fieldBBOracle] using ih (N * X)

/-- Cost bound for `compileBlockSub`: replacing each `N`-block query by `applySub` of cost
at most `C_sub` bounds total cost by substituting `L_blk = C_sub`. -/
theorem cost_compileBlockSub_le {F : Type} [Field F] [DecidableEq F] {m' s' m s : ℕ} {α : Type}
    (N : Matrix (Fin m') (Fin m') F) (M : Matrix (Fin m) (Fin m) F)
    (L_blk C_sub : ℕ)
    (applySub : Matrix (Fin m') (Fin s') F →
      FreeM (FieldBBQuery F m s) (Matrix (Fin m') (Fin s') F))
    (happly : ∀ X, (applySub X).eval (fieldBBOracle M) = N * X)
    (hcost : ∀ X, (applySub X).cost (fieldBBOracle M) (fieldBBWeight L_blk) ≤ C_sub)
    (p : FreeM (FieldBBQuery F m' s') α) :
    (compileBlockSub applySub p).cost (fieldBBOracle M) (fieldBBWeight L_blk) ≤
      p.cost (fieldBBOracle N) (fieldBBWeight C_sub) := by
  induction p with
  | pure a => exact le_rfl
  | lift_bind op cont ih =>
      cases op with
      | fieldOp q =>
          simp only [compileBlockSub, FreeM.bind_eq_bind, FreeM.liftM_lift_bind, cost_bind,
            cost_lift, eval_lift, fieldBBOracle, fieldBBWeight]
          exact Nat.add_le_add_left (ih (fieldOpOracle q)) 1
      | matBlock X =>
          simp only [compileBlockSub, FreeM.bind_eq_bind, FreeM.liftM_lift_bind, cost_bind,
            cost_lift, eval_lift, happly, fieldBBOracle, fieldBBWeight]
          exact Nat.add_le_add (hcost X) (ih (N * X))

/-- General block-oracle answering `FieldBBQuery F m s` via an arbitrary (not necessarily linear)
block map `f : Matrix (Fin m) (Fin s) F → Matrix (Fin m) (Fin s) F`. Used for pointwise worst-case
cost bounds independent of oracle linearity (e.g., on rare failure branches). -/
@[expose] def fieldBBOracleFun {F : Type} [Field F] [DecidableEq F] {m s : ℕ}
    (f : Matrix (Fin m) (Fin s) F → Matrix (Fin m) (Fin s) F) :
    {ι : Type} → FieldBBQuery F m s ι → ι
  | _, .fieldOp q => fieldOpOracle q
  | _, .matBlock X => f X

/-- `fieldBBOracleFun` answers field-operation queries via `fieldOpOracle`. -/
theorem fieldBBOracleFun_fieldOp {F : Type} [Field F] [DecidableEq F] {m s : ℕ}
    (f : Matrix (Fin m) (Fin s) F → Matrix (Fin m) (Fin s) F) {ι : Type} (q : FieldOpQuery F ι) :
    fieldBBOracleFun f (.fieldOp q) = fieldOpOracle q :=
  rfl

/-- `fieldBBOracleFun` answers matrix-block queries via `f`. -/
theorem fieldBBOracleFun_matBlock {F : Type} [Field F] [DecidableEq F] {m s : ℕ}
    (f : Matrix (Fin m) (Fin s) F → Matrix (Fin m) (Fin s) F) (X : Matrix (Fin m) (Fin s) F) :
    fieldBBOracleFun f (.matBlock X) = f X :=
  rfl

/-- `fieldBBOracle M` coincides with `fieldBBOracleFun (M * ·)`. -/
theorem fieldBBOracle_eq_fun {F : Type} [Field F] [DecidableEq F] {m s : ℕ}
    (M : Matrix (Fin m) (Fin m) F) :
    (fun {ι} => fieldBBOracle (s := s) M (ι := ι)) =
      (fun {ι} => fieldBBOracleFun (M * ·) (ι := ι)) := by
  funext ι q
  cases q <;> rfl

/-- Evaluation of `liftFieldOp` under `fieldBBOracleFun`. -/
theorem eval_liftFieldOp_fun {F : Type} [Field F] [DecidableEq F] {m s : ℕ} {α : Type}
    (f : Matrix (Fin m) (Fin s) F → Matrix (Fin m) (Fin s) F) (p : FreeM (FieldOpQuery F) α) :
    (liftFieldOp (m := m) (s := s) p).eval (fieldBBOracleFun f) = p.eval fieldOpOracle := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
      simpa only [liftFieldOp, FreeM.bind_eq_bind, FreeM.liftM_lift_bind, eval_bind, eval_lift,
        fieldBBOracleFun] using ih (fieldOpOracle op)

/-- Cost of `liftFieldOp` under `fieldBBOracleFun`. -/
theorem cost_liftFieldOp_fun {F : Type} [Field F] [DecidableEq F] {m s : ℕ} {α : Type}
    (f : Matrix (Fin m) (Fin s) F → Matrix (Fin m) (Fin s) F) (L_blk : ℕ)
    (p : FreeM (FieldOpQuery F) α) :
    (liftFieldOp (m := m) (s := s) p).cost (fieldBBOracleFun f) (fieldBBWeight L_blk) =
      p.countQueries fieldOpOracle := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
      simpa only [liftFieldOp, FreeM.bind_eq_bind, FreeM.liftM_lift_bind, cost_bind, cost_lift,
        eval_lift, fieldBBOracleFun, fieldBBWeight, countQueries_eq_cost_one] using
          congrArg (1 + ·) (ih (fieldOpOracle op))

/-- Evaluation of `matBlockM` under `fieldBBOracleFun`. -/
theorem eval_matBlockM_fun {F : Type} [Field F] [DecidableEq F] {m s : ℕ}
    (f : Matrix (Fin m) (Fin s) F → Matrix (Fin m) (Fin s) F) (X : Matrix (Fin m) (Fin s) F) :
    (matBlockM X).eval (fieldBBOracleFun f) = f X := by
  simp [matBlockM, fieldBBOracleFun]

/-- Cost of `matBlockM` under `fieldBBOracleFun`. -/
theorem cost_matBlockM_fun {F : Type} [Field F] [DecidableEq F] {m s : ℕ}
    (f : Matrix (Fin m) (Fin s) F → Matrix (Fin m) (Fin s) F) (L_blk : ℕ)
    (X : Matrix (Fin m) (Fin s) F) :
    (matBlockM X).cost (fieldBBOracleFun f) (fieldBBWeight L_blk) = L_blk := by
  simp [matBlockM, fieldBBWeight]

/-- Cost bound for `compileBlockSub` against an arbitrary (possibly nonlinear) outer block oracle
`f_out`. -/
theorem cost_compileBlockSub_fun_le {F : Type} [Field F] [DecidableEq F] {m' s' m s : ℕ} {α : Type}
    (f_out : Matrix (Fin m) (Fin s) F → Matrix (Fin m) (Fin s) F)
    (L_blk C_sub : ℕ)
    (applySub : Matrix (Fin m') (Fin s') F →
      FreeM (FieldBBQuery F m s) (Matrix (Fin m') (Fin s') F))
    (hcost : ∀ X, (applySub X).cost (fieldBBOracleFun f_out) (fieldBBWeight L_blk) ≤ C_sub)
    (p : FreeM (FieldBBQuery F m' s') α) :
    (compileBlockSub applySub p).cost (fieldBBOracleFun f_out) (fieldBBWeight L_blk) ≤
      p.cost (fieldBBOracleFun fun X => (applySub X).eval (fieldBBOracleFun f_out))
        (fieldBBWeight C_sub) := by
  induction p with
  | pure a => exact le_rfl
  | lift_bind op cont ih =>
      cases op with
      | fieldOp q =>
          simp only [compileBlockSub, FreeM.bind_eq_bind, FreeM.liftM_lift_bind, cost_bind,
            cost_lift, eval_lift, fieldBBOracleFun, fieldBBWeight]
          exact Nat.add_le_add_left (ih (fieldOpOracle q)) 1
      | matBlock X =>
          simp only [compileBlockSub, FreeM.bind_eq_bind, FreeM.liftM_lift_bind, cost_bind,
            cost_lift, eval_lift, fieldBBOracleFun, fieldBBWeight]
          exact Nat.add_le_add (hcost X) (ih ((applySub X).eval (fieldBBOracleFun f_out)))

end Papers.arxiv_2607_05800

