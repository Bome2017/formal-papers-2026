module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wu, "Approximate Counting for Mixed
   $p$-Spin Glasses in Weak External Fields via Cluster Expansion", arXiv:2610.37630,
   https://arxiv.org/abs/2610.37630v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37630.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset

import Mathlib.Tactic.Linarith

/-!
# Exact Real-Arithmetic and Elementary-Function Computation

Step-counted computation framework under standard Lean axioms for Qiang Wu, *"Approximate Counting
for Mixed $p$-Spin Glasses in Weak External Fields via Cluster Expansion"* (`arXiv:2610.37630v1`),
formalizing the exact real-arithmetic and elementary-function operation-count semantics used across
the deterministic and randomized approximation algorithms:

- **Private-constructor computation and safe carriers**: `RealAlg`, `RealAlg.eval`, `RealAlg.ops`,
  `MemoVal`, `MemoTable`, and `SafeAlgCarrier`, tracking real inputs, constants, and branching
  through explicit step-counted primitives (`RealAlg.readInput`, `RealAlg.ofNat`, `RealAlg.ofInt`,
  `branchPos`, `branchLt`, `memoVal`, `readVal`, `buildTable`, `readTable`, `writeTable`). The
  projections `MemoVal.val` and `MemoTable.get` are specification accessors used solely in theorem
  statements and proofs (never invoked inside algorithm definitions).
- **Arithmetic, elementary functions, powers, and ceilings**: `negAlg`, `invAlg`, `expAlg`,
  `logAlg`, `sqrtAlg`, `coshAlg`, `tanhAlg`, `absAlg`, `addAlg`, `subAlg`, `mulAlg`, `divAlg`,
  `rpowAlg`, `powNatAlg`, and comparison-and-increment integer ceiling `ceilNatAlg`.
- **Memoization, tabulation, aggregations, and combinatorial enumeration**: `memoVal`, `readVal`,
  `buildTable`, `readTable`, `constZeroTable`, `writeTable`, `sumListAlg`, `prodListAlg`,
  `sumFinsetAlg`, `prodFinsetAlg`, `foldRangeAlg`, `reindexAlg`, fixed-cardinality subset recursion
  `subsetsCardAlg`, and row-by-row Pascal binomial tabulation `pascalChooseAlg`.

## Main declarations

- `Papers.arxiv_2610_37630.RealAlg`, `Papers.arxiv_2610_37630.SafeAlgCarrier`,
  `Papers.arxiv_2610_37630.MemoVal`, `Papers.arxiv_2610_37630.MemoTable`,
  `Papers.arxiv_2610_37630.branchPos`, `Papers.arxiv_2610_37630.branchLt`,
  `Papers.arxiv_2610_37630.ceilNatAlg`, `Papers.arxiv_2610_37630.buildTable`,
  `Papers.arxiv_2610_37630.sumFinsetAlg`, `Papers.arxiv_2610_37630.prodFinsetAlg`,
  `Papers.arxiv_2610_37630.foldRangeAlg`, `Papers.arxiv_2610_37630.subsetsCardAlg`,
  `Papers.arxiv_2610_37630.pascalChooseAlg`.

## Source correspondence

- `main.tex` (`arXiv:2610.37630v1`):
  - Section 1.2: exact real-arithmetic and elementary-function
    operation counting (`RealAlg`, `RealAlg.eval`, `RealAlg.ops`).
  - Section 1.4: positivity branching
    `branchPos` and elementary operations (`expAlg`, `logAlg`, `coshAlg`, `tanhAlg`, `rpowAlg`).
  - Section 3.2 and Section 4.4:
    fixed-cardinality subset enumeration `subsetsCardAlg` and Pascal binomial recurrence
    `pascalChooseAlg`.
  - Section 5.1: integer ceilings by comparisons and increments
    `ceilNatAlg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_37630

open Finset
open scoped BigOperators

section CoreComputation

/-- Step-counted exact real-arithmetic and elementary-function computation parameterized by an
input register type `ι` (`env : ι → ℝ`) and output type `α`. -/
@[nolint structureInType]
structure RealAlg (ι : Type*) (α : Type*) where
  private mk ::
  private run : (ι → ℝ) → α × ℕ

/-- Output value produced by executing `p` on input environment `env`. -/
def RealAlg.eval {ι α : Type*} (p : RealAlg ι α) (env : ι → ℝ) : α := (p.run env).1

/-- Exact operation count charged when executing `p` on input environment `env`. -/
def RealAlg.ops {ι α : Type*} (p : RealAlg ι α) (env : ι → ℝ) : ℕ := (p.run env).2

/-- Memoized real register value read back in unit cost via `readVal`. -/
@[nolint structureInType]
structure MemoVal where
  private mk ::
  private inner : ℝ

/-- Mathematical value stored inside a memoized real register `v`. -/
noncomputable def MemoVal.val (v : MemoVal) : ℝ := v.inner

/-- Memoized table of real values indexed by `κ`, read in unit cost per lookup via `readTable`. -/
@[nolint structureInType]
structure MemoTable (κ : Type*) where
  private mk ::
  private getFn : κ → ℝ

/-- Mathematical value stored at key `k` in a memoized real table `T`. -/
noncomputable def MemoTable.get {κ : Type*} (T : MemoTable κ) (k : κ) : ℝ := T.getFn k

/-- Marker class for discrete and memoized carriers eligible for zero-cost pure return and
sequential bind in `RealAlg`, excluding raw `ℝ`. -/
class SafeAlgCarrier (α : Type*) : Prop where
  private mk ::

/-- `PUnit` (including `Unit`) is a safe computation carrier. -/
instance instSafeAlgCarrierPUnit : SafeAlgCarrier PUnit := ⟨⟩
/-- `Bool` is a safe computation carrier. -/
instance instSafeAlgCarrierBool : SafeAlgCarrier Bool := ⟨⟩
/-- `ℕ` is a safe computation carrier. -/
instance instSafeAlgCarrierNat : SafeAlgCarrier ℕ := ⟨⟩
/-- `ℤ` is a safe computation carrier. -/
instance instSafeAlgCarrierInt : SafeAlgCarrier ℤ := ⟨⟩
/-- `Fin n` is a safe computation carrier. -/
instance instSafeAlgCarrierFin (n : ℕ) : SafeAlgCarrier (Fin n) := ⟨⟩
/-- `MemoVal` is a safe computation carrier. -/
instance instSafeAlgCarrierMemoVal : SafeAlgCarrier MemoVal := ⟨⟩
/-- `MemoTable κ` is a safe computation carrier. -/
instance instSafeAlgCarrierMemoTable (κ : Type*) : SafeAlgCarrier (MemoTable κ) := ⟨⟩
/-- `Option α` is a safe computation carrier whenever `α` is. -/
instance instSafeAlgCarrierOption (α : Type*) [h : SafeAlgCarrier α] :
    SafeAlgCarrier (Option α) := by
  cases h; exact ⟨⟩
/-- `α × β` is a safe computation carrier whenever `α` and `β` are. -/
instance instSafeAlgCarrierProd (α β : Type*) [hα : SafeAlgCarrier α] [hβ : SafeAlgCarrier β] :
    SafeAlgCarrier (α × β) := by
  cases hα; cases hβ; exact ⟨⟩
/-- `α ⊕ β` is a safe computation carrier whenever `α` and `β` are. -/
instance instSafeAlgCarrierSum (α β : Type*) [hα : SafeAlgCarrier α] [hβ : SafeAlgCarrier β] :
    SafeAlgCarrier (α ⊕ β) := by
  cases hα; cases hβ; exact ⟨⟩
/-- `List α` is a safe computation carrier whenever `α` is. -/
instance instSafeAlgCarrierList (α : Type*) [h : SafeAlgCarrier α] :
    SafeAlgCarrier (List α) := by
  cases h; exact ⟨⟩
/-- `Finset α` is a safe computation carrier whenever `α` is. -/
instance instSafeAlgCarrierFinset (α : Type*) [h : SafeAlgCarrier α] :
    SafeAlgCarrier (Finset α) := by
  cases h; exact ⟨⟩
/-- A subtype of a safe computation carrier is a safe computation carrier. -/
instance instSafeAlgCarrierSubtype (α : Type*) [h : SafeAlgCarrier α] (P : α → Prop) :
    SafeAlgCarrier { x : α // P x } := by
  cases h; exact ⟨⟩

/-- Pure zero-operation return of a safe discrete or memoized value `a`. -/
def RealAlg.ret {ι α : Type*} [h : SafeAlgCarrier α] (a : α) : RealAlg ι α := by
  cases h; exact ⟨fun _ ↦ (a, 0)⟩

@[simp] lemma RealAlg.ret_eval {ι α : Type*} [SafeAlgCarrier α] (a : α) (env : ι → ℝ) :
    (RealAlg.ret a : RealAlg ι α).eval env = a := by rfl

@[simp] lemma RealAlg.ret_ops {ι α : Type*} [SafeAlgCarrier α] (a : α) (env : ι → ℝ) :
    (RealAlg.ret a : RealAlg ι α).ops env = 0 := by rfl

/-- Charge `c` bookkeeping operations while returning `Unit.unit`. -/
def RealAlg.tick {ι : Type*} (c : ℕ) : RealAlg ι Unit := ⟨fun _ ↦ (⟨⟩, c)⟩

@[simp] lemma RealAlg.tick_eval {ι : Type*} (c : ℕ) (env : ι → ℝ) :
    (RealAlg.tick c : RealAlg ι Unit).eval env = ⟨⟩ := by rfl

@[simp] lemma RealAlg.tick_ops {ι : Type*} (c : ℕ) (env : ι → ℝ) :
    (RealAlg.tick c : RealAlg ι Unit).ops env = c := by rfl

/-- Sequential composition binding the output of a safe computation `p` into `f`. -/
def RealAlg.seqBind {ι α β : Type*} [h : SafeAlgCarrier α] (p : RealAlg ι α)
    (f : α → RealAlg ι β) : RealAlg ι β := by
  cases h
  exact ⟨fun env ↦ let r₁ := p.run env; let r₂ := (f r₁.1).run env; (r₂.1, r₁.2 + r₂.2)⟩

@[simp] lemma RealAlg.seqBind_eval {ι α β : Type*} [SafeAlgCarrier α] (p : RealAlg ι α)
    (f : α → RealAlg ι β) (env : ι → ℝ) :
    (p.seqBind f).eval env = (f (p.eval env)).eval env := by rfl

@[simp] lemma RealAlg.seqBind_ops {ι α β : Type*} [SafeAlgCarrier α] (p : RealAlg ι α)
    (f : α → RealAlg ι β) (env : ι → ℝ) :
    (p.seqBind f).ops env = p.ops env + (f (p.eval env)).ops env := by rfl

/-- Execute `p` followed by `q`, discarding `p`'s output and summing operation counts. -/
def RealAlg.andThen {ι α β : Type*} (p : RealAlg ι α) (q : RealAlg ι β) : RealAlg ι β :=
  ⟨fun env ↦ let r₁ := p.run env; let r₂ := q.run env; (r₂.1, r₁.2 + r₂.2)⟩

@[simp] lemma RealAlg.andThen_eval {ι α β : Type*} (p : RealAlg ι α) (q : RealAlg ι β)
    (env : ι → ℝ) : (p.andThen q).eval env = q.eval env := by rfl

@[simp] lemma RealAlg.andThen_ops {ι α β : Type*} (p : RealAlg ι α) (q : RealAlg ι β)
    (env : ι → ℝ) : (p.andThen q).ops env = p.ops env + q.ops env := by rfl

/-- Post-compose a safe computation `p` with a pure function `f` between safe carriers. -/
def RealAlg.mapSafe {ι α β : Type*} [SafeAlgCarrier α] [SafeAlgCarrier β]
    (p : RealAlg ι α) (f : α → β) : RealAlg ι β :=
  p.seqBind fun a ↦ RealAlg.ret (f a)

@[simp] lemma RealAlg.mapSafe_eval {ι α β : Type*} [SafeAlgCarrier α] [SafeAlgCarrier β]
    (p : RealAlg ι α) (f : α → β) (env : ι → ℝ) :
    (p.mapSafe f).eval env = f (p.eval env) := by simp [RealAlg.mapSafe]

@[simp] lemma RealAlg.mapSafe_ops {ι α β : Type*} [SafeAlgCarrier α] [SafeAlgCarrier β]
    (p : RealAlg ι α) (f : α → β) (env : ι → ℝ) :
    (p.mapSafe f).ops env = p.ops env := by simp [RealAlg.mapSafe]

/-- Pull back a computation `p : RealAlg ι α` along a register reindexing map `g : ι → ι'`. -/
def reindexAlg {ι ι' α : Type*} (g : ι → ι') (p : RealAlg ι α) : RealAlg ι' α :=
  ⟨fun env' ↦ p.run (env' ∘ g)⟩

@[simp] lemma reindexAlg_eval {ι ι' α : Type*} (g : ι → ι') (p : RealAlg ι α) (env' : ι' → ℝ) :
    (reindexAlg g p).eval env' = p.eval (env' ∘ g) := by rfl

@[simp] lemma reindexAlg_ops {ι ι' α : Type*} (g : ι → ι') (p : RealAlg ι α) (env' : ι' → ℝ) :
    (reindexAlg g p).ops env' = p.ops (env' ∘ g) := by rfl

end CoreComputation

section ArithmeticAndElementary

/-- Read real input register `i` in `1` operation. -/
def RealAlg.readInput {ι : Type*} (i : ι) : RealAlg ι ℝ := ⟨fun env ↦ (env i, 1)⟩

@[simp] lemma RealAlg.readInput_eval {ι : Type*} (i : ι) (env : ι → ℝ) :
    (RealAlg.readInput i).eval env = env i := by rfl

@[simp] lemma RealAlg.readInput_ops {ι : Type*} (i : ι) (env : ι → ℝ) :
    (RealAlg.readInput i).ops env = 1 := by rfl

/-- Load natural constant `(n : ℝ)` in `1` operation. -/
noncomputable def RealAlg.ofNat {ι : Type*} (n : ℕ) : RealAlg ι ℝ := ⟨fun _ ↦ ((n : ℝ), 1)⟩

@[simp] lemma RealAlg.ofNat_eval {ι : Type*} (n : ℕ) (env : ι → ℝ) :
    (RealAlg.ofNat n : RealAlg ι ℝ).eval env = (n : ℝ) := by rfl

@[simp] lemma RealAlg.ofNat_ops {ι : Type*} (n : ℕ) (env : ι → ℝ) :
    (RealAlg.ofNat n : RealAlg ι ℝ).ops env = 1 := by rfl

/-- Load integer constant `(z : ℝ)` in `1` operation. -/
noncomputable def RealAlg.ofInt {ι : Type*} (z : ℤ) : RealAlg ι ℝ := ⟨fun _ ↦ ((z : ℝ), 1)⟩

@[simp] lemma RealAlg.ofInt_eval {ι : Type*} (z : ℤ) (env : ι → ℝ) :
    (RealAlg.ofInt z : RealAlg ι ℝ).eval env = (z : ℝ) := by rfl

@[simp] lemma RealAlg.ofInt_ops {ι : Type*} (z : ℤ) (env : ι → ℝ) :
    (RealAlg.ofInt z : RealAlg ι ℝ).ops env = 1 := by rfl

/-- Load real constant `0` in `1` operation. -/
noncomputable def RealAlg.zero {ι : Type*} : RealAlg ι ℝ := RealAlg.ofNat 0

@[simp] lemma RealAlg.zero_eval {ι : Type*} (env : ι → ℝ) :
    (RealAlg.zero : RealAlg ι ℝ).eval env = 0 := by simp [RealAlg.zero]

@[simp] lemma RealAlg.zero_ops {ι : Type*} (env : ι → ℝ) :
    (RealAlg.zero : RealAlg ι ℝ).ops env = 1 := by simp [RealAlg.zero]

/-- Load real constant `1` in `1` operation. -/
noncomputable def RealAlg.one {ι : Type*} : RealAlg ι ℝ := RealAlg.ofNat 1

@[simp] lemma RealAlg.one_eval {ι : Type*} (env : ι → ℝ) :
    (RealAlg.one : RealAlg ι ℝ).eval env = 1 := by simp [RealAlg.one]

@[simp] lemma RealAlg.one_ops {ι : Type*} (env : ι → ℝ) :
    (RealAlg.one : RealAlg ι ℝ).ops env = 1 := by simp [RealAlg.one]

private noncomputable def unaryRealAlg {ι : Type*} (f : ℝ → ℝ) (x : RealAlg ι ℝ) : RealAlg ι ℝ :=
  ⟨fun env ↦ (f (x.eval env), x.ops env + 1)⟩

private noncomputable def binaryRealAlg {ι : Type*} (f : ℝ → ℝ → ℝ)
    (x y : RealAlg ι ℝ) : RealAlg ι ℝ :=
  ⟨fun env ↦ (f (x.eval env) (y.eval env), x.ops env + y.ops env + 1)⟩

/-- Negate a real computation (`+1` operation). -/
noncomputable def negAlg {ι : Type*} (x : RealAlg ι ℝ) : RealAlg ι ℝ := unaryRealAlg Neg.neg x
@[simp] lemma negAlg_eval {ι : Type*} (x : RealAlg ι ℝ) (env : ι → ℝ) :
    (negAlg x).eval env = -x.eval env := by rfl
@[simp] lemma negAlg_ops {ι : Type*} (x : RealAlg ι ℝ) (env : ι → ℝ) :
    (negAlg x).ops env = x.ops env + 1 := by rfl

/-- Reciprocal of a real computation (`+1` operation). -/
noncomputable def invAlg {ι : Type*} (x : RealAlg ι ℝ) : RealAlg ι ℝ := unaryRealAlg Inv.inv x
@[simp] lemma invAlg_eval {ι : Type*} (x : RealAlg ι ℝ) (env : ι → ℝ) :
    (invAlg x).eval env = (x.eval env)⁻¹ := by rfl
@[simp] lemma invAlg_ops {ι : Type*} (x : RealAlg ι ℝ) (env : ι → ℝ) :
    (invAlg x).ops env = x.ops env + 1 := by rfl

/-- Exponential `Real.exp` of a real computation (`+1` operation). -/
noncomputable def expAlg {ι : Type*} (x : RealAlg ι ℝ) : RealAlg ι ℝ := unaryRealAlg Real.exp x
@[simp] lemma expAlg_eval {ι : Type*} (x : RealAlg ι ℝ) (env : ι → ℝ) :
    (expAlg x).eval env = Real.exp (x.eval env) := by rfl
@[simp] lemma expAlg_ops {ι : Type*} (x : RealAlg ι ℝ) (env : ι → ℝ) :
    (expAlg x).ops env = x.ops env + 1 := by rfl

/-- Natural logarithm `Real.log` of a real computation (`+1` operation). -/
noncomputable def logAlg {ι : Type*} (x : RealAlg ι ℝ) : RealAlg ι ℝ := unaryRealAlg Real.log x
@[simp] lemma logAlg_eval {ι : Type*} (x : RealAlg ι ℝ) (env : ι → ℝ) :
    (logAlg x).eval env = Real.log (x.eval env) := by rfl
@[simp] lemma logAlg_ops {ι : Type*} (x : RealAlg ι ℝ) (env : ι → ℝ) :
    (logAlg x).ops env = x.ops env + 1 := by rfl

/-- Square root `Real.sqrt` of a real computation (`+1` operation). -/
noncomputable def sqrtAlg {ι : Type*} (x : RealAlg ι ℝ) : RealAlg ι ℝ := unaryRealAlg Real.sqrt x
@[simp] lemma sqrtAlg_eval {ι : Type*} (x : RealAlg ι ℝ) (env : ι → ℝ) :
    (sqrtAlg x).eval env = Real.sqrt (x.eval env) := by rfl
@[simp] lemma sqrtAlg_ops {ι : Type*} (x : RealAlg ι ℝ) (env : ι → ℝ) :
    (sqrtAlg x).ops env = x.ops env + 1 := by rfl

/-- Hyperbolic cosine `Real.cosh` of a real computation (`+1` operation). -/
noncomputable def coshAlg {ι : Type*} (x : RealAlg ι ℝ) : RealAlg ι ℝ := unaryRealAlg Real.cosh x
@[simp] lemma coshAlg_eval {ι : Type*} (x : RealAlg ι ℝ) (env : ι → ℝ) :
    (coshAlg x).eval env = Real.cosh (x.eval env) := by rfl
@[simp] lemma coshAlg_ops {ι : Type*} (x : RealAlg ι ℝ) (env : ι → ℝ) :
    (coshAlg x).ops env = x.ops env + 1 := by rfl

/-- Hyperbolic tangent `Real.tanh` of a real computation (`+1` operation). -/
noncomputable def tanhAlg {ι : Type*} (x : RealAlg ι ℝ) : RealAlg ι ℝ := unaryRealAlg Real.tanh x
@[simp] lemma tanhAlg_eval {ι : Type*} (x : RealAlg ι ℝ) (env : ι → ℝ) :
    (tanhAlg x).eval env = Real.tanh (x.eval env) := by rfl
@[simp] lemma tanhAlg_ops {ι : Type*} (x : RealAlg ι ℝ) (env : ι → ℝ) :
    (tanhAlg x).ops env = x.ops env + 1 := by rfl

/-- Absolute value of a real computation (`+1` operation). -/
noncomputable def absAlg {ι : Type*} (x : RealAlg ι ℝ) : RealAlg ι ℝ := unaryRealAlg abs x
@[simp] lemma absAlg_eval {ι : Type*} (x : RealAlg ι ℝ) (env : ι → ℝ) :
    (absAlg x).eval env = |x.eval env| := by rfl
@[simp] lemma absAlg_ops {ι : Type*} (x : RealAlg ι ℝ) (env : ι → ℝ) :
    (absAlg x).ops env = x.ops env + 1 := by rfl

/-- Sum of two real computations (`+1` operation). -/
noncomputable def addAlg {ι : Type*} (x y : RealAlg ι ℝ) : RealAlg ι ℝ :=
  binaryRealAlg HAdd.hAdd x y
@[simp] lemma addAlg_eval {ι : Type*} (x y : RealAlg ι ℝ) (env : ι → ℝ) :
    (addAlg x y).eval env = x.eval env + y.eval env := by rfl
@[simp] lemma addAlg_ops {ι : Type*} (x y : RealAlg ι ℝ) (env : ι → ℝ) :
    (addAlg x y).ops env = x.ops env + y.ops env + 1 := by rfl

/-- Difference of two real computations (`+1` operation). -/
noncomputable def subAlg {ι : Type*} (x y : RealAlg ι ℝ) : RealAlg ι ℝ :=
  binaryRealAlg HSub.hSub x y
@[simp] lemma subAlg_eval {ι : Type*} (x y : RealAlg ι ℝ) (env : ι → ℝ) :
    (subAlg x y).eval env = x.eval env - y.eval env := by rfl
@[simp] lemma subAlg_ops {ι : Type*} (x y : RealAlg ι ℝ) (env : ι → ℝ) :
    (subAlg x y).ops env = x.ops env + y.ops env + 1 := by rfl

/-- Product of two real computations (`+1` operation). -/
noncomputable def mulAlg {ι : Type*} (x y : RealAlg ι ℝ) : RealAlg ι ℝ :=
  binaryRealAlg HMul.hMul x y
@[simp] lemma mulAlg_eval {ι : Type*} (x y : RealAlg ι ℝ) (env : ι → ℝ) :
    (mulAlg x y).eval env = x.eval env * y.eval env := by rfl
@[simp] lemma mulAlg_ops {ι : Type*} (x y : RealAlg ι ℝ) (env : ι → ℝ) :
    (mulAlg x y).ops env = x.ops env + y.ops env + 1 := by rfl

/-- Quotient of two real computations (`+1` operation). -/
noncomputable def divAlg {ι : Type*} (x y : RealAlg ι ℝ) : RealAlg ι ℝ :=
  binaryRealAlg HDiv.hDiv x y
@[simp] lemma divAlg_eval {ι : Type*} (x y : RealAlg ι ℝ) (env : ι → ℝ) :
    (divAlg x y).eval env = x.eval env / y.eval env := by rfl
@[simp] lemma divAlg_ops {ι : Type*} (x y : RealAlg ι ℝ) (env : ι → ℝ) :
    (divAlg x y).ops env = x.ops env + y.ops env + 1 := by rfl

/-- Real power `(x : ℝ) ^ (y : ℝ)` (`Real.rpow`, `+1` operation). -/
noncomputable def rpowAlg {ι : Type*} (x y : RealAlg ι ℝ) : RealAlg ι ℝ :=
  binaryRealAlg HPow.hPow x y
@[simp] lemma rpowAlg_eval {ι : Type*} (x y : RealAlg ι ℝ) (env : ι → ℝ) :
    (rpowAlg x y).eval env = x.eval env ^ y.eval env := by rfl
@[simp] lemma rpowAlg_ops {ι : Type*} (x y : RealAlg ι ℝ) (env : ι → ℝ) :
    (rpowAlg x y).ops env = x.ops env + y.ops env + 1 := by rfl

/-- Store the result of `x` in a memoized real register (`+1` operation). -/
noncomputable def memoVal {ι : Type*} (x : RealAlg ι ℝ) : RealAlg ι MemoVal :=
  ⟨fun env ↦ (⟨x.eval env⟩, x.ops env + 1)⟩

@[simp] lemma val_memoVal_eval {ι : Type*} (x : RealAlg ι ℝ) (env : ι → ℝ) :
    ((memoVal x).eval env).val = x.eval env := by rfl

@[simp] lemma memoVal_ops {ι : Type*} (x : RealAlg ι ℝ) (env : ι → ℝ) :
    (memoVal x).ops env = x.ops env + 1 := by rfl

/-- Read a memoized real register `v` in `1` operation. -/
noncomputable def readVal {ι : Type*} (v : MemoVal) : RealAlg ι ℝ := ⟨fun _ ↦ (v.val, 1)⟩

@[simp] lemma readVal_eval {ι : Type*} (v : MemoVal) (env : ι → ℝ) :
    (readVal v : RealAlg ι ℝ).eval env = v.val := by rfl

@[simp] lemma readVal_ops {ι : Type*} (v : MemoVal) (env : ι → ℝ) :
    (readVal v : RealAlg ι ℝ).ops env = 1 := by rfl

private noncomputable def powMemoSuccAux {ι : Type*} (v : MemoVal) : ℕ → RealAlg ι ℝ
  | 0 => readVal v
  | k + 1 => mulAlg (powMemoSuccAux v k) (readVal v)

private lemma powMemoSuccAux_eval {ι : Type*} (v : MemoVal) (k : ℕ) (env : ι → ℝ) :
    (powMemoSuccAux v k : RealAlg ι ℝ).eval env = v.val ^ (k + 1) := by
  induction k with
  | zero => simp [powMemoSuccAux]
  | succ k ih => simp [powMemoSuccAux, ih, pow_succ]

private lemma powMemoSuccAux_ops {ι : Type*} (v : MemoVal) (k : ℕ) (env : ι → ℝ) :
    (powMemoSuccAux v k : RealAlg ι ℝ).ops env = 2 * k + 1 := by
  induction k with
  | zero => simp [powMemoSuccAux]
  | succ k ih => simp [powMemoSuccAux, ih]; omega

/-- Natural-number power `(x.eval env) ^ n` computed by memoizing `x` and multiplying repeatedly.
-/
noncomputable def powNatAlg {ι : Type*} (x : RealAlg ι ℝ) : ℕ → RealAlg ι ℝ
  | 0 => RealAlg.one
  | 1 => x
  | k + 2 => (memoVal x).seqBind fun vx ↦ powMemoSuccAux vx (k + 1)

@[simp] lemma powNatAlg_eval {ι : Type*} (x : RealAlg ι ℝ) (n : ℕ) (env : ι → ℝ) :
    (powNatAlg x n).eval env = x.eval env ^ n := by
  rcases n with _ | _ | k <;> simp [powNatAlg, powMemoSuccAux_eval]

/-- Evaluating `powNatAlg x n` uses at most `x.ops env + 2 * n + 1` operations. -/
lemma powNatAlg_ops_le {ι : Type*} (x : RealAlg ι ℝ) (n : ℕ) (env : ι → ℝ) :
    (powNatAlg x n).ops env ≤ x.ops env + 2 * n + 1 := by
  rcases n with _ | _ | k <;> simp [powNatAlg, powMemoSuccAux_ops] <;> omega

/-- Branch on `0 < x.eval env`, charging `1` comparison operation plus the taken branch's cost. -/
noncomputable def branchPos {ι α : Type*} (x : RealAlg ι ℝ)
    (posBranch nonposBranch : RealAlg ι α) : RealAlg ι α :=
  ⟨fun env ↦
    if 0 < x.eval env then (posBranch.eval env, x.ops env + 1 + posBranch.ops env)
    else (nonposBranch.eval env, x.ops env + 1 + nonposBranch.ops env)⟩

@[simp] lemma branchPos_eval {ι α : Type*} (x : RealAlg ι ℝ)
    (posBranch nonposBranch : RealAlg ι α) (env : ι → ℝ) :
    (branchPos x posBranch nonposBranch).eval env =
      if 0 < x.eval env then posBranch.eval env else nonposBranch.eval env := by
  dsimp only [branchPos, RealAlg.eval]
  exact apply_ite Prod.fst _ _ _

@[simp] lemma branchPos_ops {ι α : Type*} (x : RealAlg ι ℝ)
    (posBranch nonposBranch : RealAlg ι α) (env : ι → ℝ) :
    (branchPos x posBranch nonposBranch).ops env =
      x.ops env + 1 + if 0 < x.eval env then posBranch.ops env else nonposBranch.ops env := by
  by_cases h : 0 < x.eval env <;> simp [branchPos, RealAlg.ops, h]

/-- Worst-case operation bound for `branchPos` across both branches. -/
lemma branchPos_ops_le {ι α : Type*} (x : RealAlg ι ℝ)
    (posBranch nonposBranch : RealAlg ι α) (env : ι → ℝ) :
    (branchPos x posBranch nonposBranch).ops env ≤
      x.ops env + 1 + max (posBranch.ops env) (nonposBranch.ops env) := by
  rw [branchPos_ops]; split_ifs <;> omega

/-- Branch on `x.eval env < y.eval env`, charging `1` comparison operation plus the taken branch's
cost. -/
noncomputable def branchLt {ι α : Type*} (x y : RealAlg ι ℝ)
    (ltBranch geBranch : RealAlg ι α) : RealAlg ι α :=
  ⟨fun env ↦
    if x.eval env < y.eval env then
      (ltBranch.eval env, x.ops env + y.ops env + 1 + ltBranch.ops env)
    else
      (geBranch.eval env, x.ops env + y.ops env + 1 + geBranch.ops env)⟩

@[simp] lemma branchLt_eval {ι α : Type*} (x y : RealAlg ι ℝ)
    (ltBranch geBranch : RealAlg ι α) (env : ι → ℝ) :
    (branchLt x y ltBranch geBranch).eval env =
      if x.eval env < y.eval env then ltBranch.eval env else geBranch.eval env := by
  dsimp only [branchLt, RealAlg.eval]
  exact apply_ite Prod.fst _ _ _

@[simp] lemma branchLt_ops {ι α : Type*} (x y : RealAlg ι ℝ)
    (ltBranch geBranch : RealAlg ι α) (env : ι → ℝ) :
    (branchLt x y ltBranch geBranch).ops env =
      x.ops env + y.ops env + 1 +
        if x.eval env < y.eval env then ltBranch.ops env else geBranch.ops env := by
  by_cases h : x.eval env < y.eval env <;> simp [branchLt, RealAlg.ops, h]

/-- Worst-case operation bound for `branchLt` across both branches. -/
lemma branchLt_ops_le {ι α : Type*} (x y : RealAlg ι ℝ)
    (ltBranch geBranch : RealAlg ι α) (env : ι → ℝ) :
    (branchLt x y ltBranch geBranch).ops env ≤
      x.ops env + y.ops env + 1 + max (ltBranch.ops env) (geBranch.ops env) := by
  rw [branchLt_ops]; split_ifs <;> omega

private noncomputable def ceilSearchAux (r : ℝ) (k : ℕ) : ℕ × ℕ :=
  if h : (k : ℝ) < r then
    let res := ceilSearchAux r (k + 1)
    (res.1, 3 + res.2)
  else
    (k, 3)
termination_by ⌈r⌉₊ + 1 - k
decreasing_by
  have hk : k < ⌈r⌉₊ := Nat.lt_ceil.mpr h
  omega

private lemma ceilSearchAux_spec (r : ℝ) (k : ℕ) (hk : k ≤ ⌈r⌉₊) :
    ceilSearchAux r k = (⌈r⌉₊, 3 * (⌈r⌉₊ - k + 1)) := by
  obtain hlt | rfl := lt_or_eq_of_le hk
  · have hkr : (k : ℝ) < r := Nat.lt_ceil.mp hlt
    rw [ceilSearchAux]
    simp only [hkr, ↓reduceDIte, ceilSearchAux_spec r (k + 1) hlt]
    ext <;> dsimp
    omega
  · have hnlt : ¬ ((⌈r⌉₊ : ℝ) < r) := not_lt.mpr (Nat.le_ceil r)
    rw [ceilSearchAux]
    simp [hnlt]

/-- Compute the natural ceiling `⌈x.eval env⌉₊` by successive integer comparisons and increments
`k = 0, 1, 2, ...` until `x.eval env ≤ k`. -/
noncomputable def ceilNatAlg {ι : Type*} (x : RealAlg ι ℝ) : RealAlg ι ℕ :=
  ⟨fun env ↦ let res := ceilSearchAux (x.eval env) 0; (res.1, x.ops env + res.2)⟩

@[simp] lemma ceilNatAlg_eval {ι : Type*} (x : RealAlg ι ℝ) (env : ι → ℝ) :
    (ceilNatAlg x).eval env = ⌈x.eval env⌉₊ := by
  dsimp [ceilNatAlg, RealAlg.eval]
  rw [ceilSearchAux_spec _ 0 (Nat.zero_le _)]

/-- Evaluating `ceilNatAlg x` uses at most `x.ops env + 3 * (⌈x.eval env⌉₊ + 1)` operations. -/
lemma ceilNatAlg_ops_le {ι : Type*} (x : RealAlg ι ℝ) (env : ι → ℝ) :
    (ceilNatAlg x).ops env ≤ x.ops env + 3 * (⌈x.eval env⌉₊ + 1) := by
  dsimp [ceilNatAlg, RealAlg.ops]
  rw [ceilSearchAux_spec (x.eval env) 0 (Nat.zero_le _)]
  simp

end ArithmeticAndElementary

section TabulationAndLoops

/-- Tabulate a finite family `f : κ → RealAlg ι ℝ` into a `MemoTable κ`. -/
noncomputable def buildTable {ι κ : Type*} [Fintype κ] (f : κ → RealAlg ι ℝ) :
    RealAlg ι (MemoTable κ) :=
  ⟨fun env ↦ (⟨fun k ↦ (f k).eval env⟩, 1 + Fintype.card κ + ∑ k : κ, (f k).ops env)⟩

@[simp] lemma get_buildTable_eval {ι κ : Type*} [Fintype κ] (f : κ → RealAlg ι ℝ)
    (env : ι → ℝ) (k : κ) :
    ((buildTable f).eval env).get k = (f k).eval env := by rfl

/-- Tabulating `f : κ → RealAlg ι ℝ` uses at most `1 + Fintype.card κ + ∑ k, (f k).ops env`
operations. -/
lemma ops_buildTable_le {ι κ : Type*} [Fintype κ] (f : κ → RealAlg ι ℝ) (env : ι → ℝ) :
    (buildTable f).ops env ≤ 1 + Fintype.card κ + ∑ k : κ, (f k).ops env := by
  dsimp [buildTable, RealAlg.ops]; exact le_rfl

/-- Look up entry `k` of a `MemoTable κ` in `1` operation. -/
noncomputable def readTable {ι κ : Type*} (T : MemoTable κ) (k : κ) : RealAlg ι ℝ :=
  ⟨fun _ ↦ (T.get k, 1)⟩

@[simp] lemma readTable_eval {ι κ : Type*} (T : MemoTable κ) (k : κ) (env : ι → ℝ) :
    (readTable T k : RealAlg ι ℝ).eval env = T.get k := by rfl

@[simp] lemma readTable_ops {ι κ : Type*} (T : MemoTable κ) (k : κ) (env : ι → ℝ) :
    (readTable T k : RealAlg ι ℝ).ops env = 1 := by rfl

/-- Allocate a zero-initialized `MemoTable κ` on a finite key type `κ`. -/
noncomputable def constZeroTable {ι κ : Type*} [Fintype κ] : RealAlg ι (MemoTable κ) :=
  ⟨fun _ ↦ (⟨fun _ ↦ 0⟩, 1 + Fintype.card κ)⟩

@[simp] lemma get_constZeroTable_eval {ι κ : Type*} [Fintype κ] (env : ι → ℝ) (k : κ) :
    ((constZeroTable : RealAlg ι (MemoTable κ)).eval env).get k = 0 := by rfl

@[simp] lemma constZeroTable_ops {ι κ : Type*} [Fintype κ] (env : ι → ℝ) :
    (constZeroTable : RealAlg ι (MemoTable κ)).ops env = 1 + Fintype.card κ := by rfl

/-- Update entry `k` of a `MemoTable κ` with the result of `x` (`+1` operation). -/
noncomputable def writeTable {ι κ : Type*} [DecidableEq κ] (T : MemoTable κ) (k : κ)
    (x : RealAlg ι ℝ) : RealAlg ι (MemoTable κ) :=
  ⟨fun env ↦ (⟨Function.update T.get k (x.eval env)⟩, x.ops env + 1)⟩

@[simp] lemma get_writeTable_eval {ι κ : Type*} [DecidableEq κ] (T : MemoTable κ) (k : κ)
    (x : RealAlg ι ℝ) (env : ι → ℝ) (k' : κ) :
    ((writeTable T k x).eval env).get k' =
      if k' = k then x.eval env else T.get k' := by
  by_cases hk : k' = k <;> simp [writeTable, RealAlg.eval, MemoTable.get, hk]

@[simp] lemma writeTable_ops {ι κ : Type*} [DecidableEq κ] (T : MemoTable κ) (k : κ)
    (x : RealAlg ι ℝ) (env : ι → ℝ) :
    (writeTable T k x).ops env = x.ops env + 1 := by rfl

/-- Sequentially sum `f a` along a list `l : List α`. -/
noncomputable def sumListAlg {ι α : Type*} : List α → (α → RealAlg ι ℝ) → RealAlg ι ℝ
  | [], _ => RealAlg.zero
  | a :: l, f => addAlg (f a) (sumListAlg l f)

@[simp] lemma sumListAlg_eval {ι α : Type*} (l : List α) (f : α → RealAlg ι ℝ) (env : ι → ℝ) :
    (sumListAlg l f).eval env = (l.map fun a ↦ (f a).eval env).sum := by
  induction l with
  | nil => simp [sumListAlg]
  | cons a l ih => simp [sumListAlg, ih]

/-- Operation bound for summing `f` over a list `l`. -/
lemma sumListAlg_ops_le {ι α : Type*} (l : List α) (f : α → RealAlg ι ℝ) (env : ι → ℝ) :
    (sumListAlg l f).ops env ≤ 1 + 2 * l.length + (l.map fun a ↦ (f a).ops env).sum := by
  induction l with
  | nil => simp [sumListAlg]
  | cons a l ih =>
    simp only [sumListAlg, addAlg_ops, List.length_cons, List.map_cons, List.sum_cons]; omega

/-- Sequentially multiply `f a` along a list `l : List α`. -/
noncomputable def prodListAlg {ι α : Type*} : List α → (α → RealAlg ι ℝ) → RealAlg ι ℝ
  | [], _ => RealAlg.one
  | a :: l, f => mulAlg (f a) (prodListAlg l f)

@[simp] lemma prodListAlg_eval {ι α : Type*} (l : List α) (f : α → RealAlg ι ℝ) (env : ι → ℝ) :
    (prodListAlg l f).eval env = (l.map fun a ↦ (f a).eval env).prod := by
  induction l with
  | nil => simp [prodListAlg]
  | cons a l ih => simp [prodListAlg, ih]

/-- Operation bound for multiplying `f` over a list `l`. -/
lemma prodListAlg_ops_le {ι α : Type*} (l : List α) (f : α → RealAlg ι ℝ) (env : ι → ℝ) :
    (prodListAlg l f).ops env ≤ 1 + 2 * l.length + (l.map fun a ↦ (f a).ops env).sum := by
  induction l with
  | nil => simp [prodListAlg]
  | cons a l ih =>
    simp only [prodListAlg, mulAlg_ops, List.length_cons, List.map_cons, List.sum_cons]; omega

/-- Sum `f a` across a finite set `s : Finset α`, charging `1 + 2 * s.card` accumulation and loop
operations plus the subexpression operation counts. -/
noncomputable def sumFinsetAlg {ι α : Type*} (s : Finset α) (f : α → RealAlg ι ℝ) : RealAlg ι ℝ :=
  ⟨fun env ↦ (∑ a ∈ s, (f a).eval env, 1 + 2 * s.card + ∑ a ∈ s, (f a).ops env)⟩

@[simp] lemma sumFinsetAlg_eval {ι α : Type*} (s : Finset α) (f : α → RealAlg ι ℝ) (env : ι → ℝ) :
    (sumFinsetAlg s f).eval env = ∑ a ∈ s, (f a).eval env := by rfl

/-- Operation bound for summing `f` across `s : Finset α`. -/
lemma sumFinsetAlg_ops_le {ι α : Type*} (s : Finset α) (f : α → RealAlg ι ℝ) (env : ι → ℝ) :
    (sumFinsetAlg s f).ops env ≤ 1 + 2 * s.card + ∑ a ∈ s, (f a).ops env := by
  dsimp [sumFinsetAlg, RealAlg.ops]; exact le_rfl

/-- Multiply `f a` across a finite set `s : Finset α`, charging `1 + 2 * s.card` accumulation and
loop operations plus the subexpression operation counts. -/
noncomputable def prodFinsetAlg {ι α : Type*} (s : Finset α) (f : α → RealAlg ι ℝ) :
    RealAlg ι ℝ :=
  ⟨fun env ↦ (∏ a ∈ s, (f a).eval env, 1 + 2 * s.card + ∑ a ∈ s, (f a).ops env)⟩

@[simp] lemma prodFinsetAlg_eval {ι α : Type*} (s : Finset α) (f : α → RealAlg ι ℝ) (env : ι → ℝ) :
    (prodFinsetAlg s f).eval env = ∏ a ∈ s, (f a).eval env := by rfl

/-- Operation bound for multiplying `f` across `s : Finset α`. -/
lemma prodFinsetAlg_ops_le {ι α : Type*} (s : Finset α) (f : α → RealAlg ι ℝ) (env : ι → ℝ) :
    (prodFinsetAlg s f).ops env ≤ 1 + 2 * s.card + ∑ a ∈ s, (f a).ops env := by
  dsimp [prodFinsetAlg, RealAlg.ops]; exact le_rfl

/-- Iterate `step k acc` for `k = 0, 1, ..., m - 1` starting at `init`, charging `1` loop-control
operation per step on top of `(step k acc).ops`. -/
def foldRangeAlg {ι α : Type*} [SafeAlgCarrier α] :
    ℕ → α → (ℕ → α → RealAlg ι α) → RealAlg ι α
  | 0, init, _ => RealAlg.ret init
  | m + 1, init, step =>
    (foldRangeAlg m init step).seqBind fun acc ↦ (RealAlg.tick 1).andThen (step m acc)

@[simp] lemma foldRangeAlg_zero_eval {ι α : Type*} [SafeAlgCarrier α] (init : α)
    (step : ℕ → α → RealAlg ι α) (env : ι → ℝ) :
    (foldRangeAlg 0 init step).eval env = init := by simp [foldRangeAlg]

@[simp] lemma foldRangeAlg_zero_ops {ι α : Type*} [SafeAlgCarrier α] (init : α)
    (step : ℕ → α → RealAlg ι α) (env : ι → ℝ) :
    (foldRangeAlg 0 init step).ops env = 0 := by simp [foldRangeAlg]

@[simp] lemma foldRangeAlg_succ_eval {ι α : Type*} [SafeAlgCarrier α] (m : ℕ) (init : α)
    (step : ℕ → α → RealAlg ι α) (env : ι → ℝ) :
    (foldRangeAlg (m + 1) init step).eval env =
      (step m ((foldRangeAlg m init step).eval env)).eval env := by simp [foldRangeAlg]

@[simp] lemma foldRangeAlg_succ_ops {ι α : Type*} [SafeAlgCarrier α] (m : ℕ) (init : α)
    (step : ℕ → α → RealAlg ι α) (env : ι → ℝ) :
    (foldRangeAlg (m + 1) init step).ops env =
      (foldRangeAlg m init step).ops env + 1 +
        (step m ((foldRangeAlg m init step).eval env)).ops env := by
  simp [foldRangeAlg]; omega

/-- Loop-invariant induction principle for `foldRangeAlg`. -/
lemma foldRangeAlg_invariant {ι α : Type*} [SafeAlgCarrier α] (P : ℕ → α → Prop)
    (m : ℕ) (init : α) (step : ℕ → α → RealAlg ι α) (env : ι → ℝ) (h0 : P 0 init)
    (hstep : ∀ k < m, ∀ acc, P k acc → P (k + 1) ((step k acc).eval env)) :
    P m ((foldRangeAlg m init step).eval env) := by
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    rw [foldRangeAlg_succ_eval]
    exact hstep m (Nat.lt_succ_self m) _ (ih fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk))

/-- Uniform step-cost bound for `foldRangeAlg`. -/
lemma foldRangeAlg_ops_le {ι α : Type*} [SafeAlgCarrier α] (m B : ℕ) (init : α)
    (step : ℕ → α → RealAlg ι α) (env : ι → ℝ)
    (hB : ∀ k < m, ∀ acc, (step k acc).ops env ≤ B) :
    (foldRangeAlg m init step).ops env ≤ m * (B + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [foldRangeAlg_succ_ops, Nat.succ_mul]
    have h1 := ih fun k hk ↦ hB k (Nat.lt_succ_of_lt hk)
    have h2 := hB m (Nat.lt_succ_self m) ((foldRangeAlg m init step).eval env)
    omega

end TabulationAndLoops

section CombinatorialSubroutines

private def mapSubsetListAlg {ι : Type*} {n m : ℕ} (f : Finset (Fin n) → Finset (Fin m)) :
    List (Finset (Fin n)) → RealAlg ι (List (Finset (Fin m)))
  | [] => (RealAlg.tick 1).andThen (RealAlg.ret [])
  | S :: l =>
    (mapSubsetListAlg f l).seqBind fun rest ↦
      (RealAlg.tick (S.card + 1)).andThen (RealAlg.ret (f S :: rest))

private lemma mapSubsetListAlg_eval {ι : Type*} {n m : ℕ}
    (f : Finset (Fin n) → Finset (Fin m)) (l : List (Finset (Fin n))) (env : ι → ℝ) :
    (mapSubsetListAlg f l : RealAlg ι (List (Finset (Fin m)))).eval env = l.map f := by
  induction l with
  | nil => simp [mapSubsetListAlg]
  | cons S l ih => simp [mapSubsetListAlg, ih]

private lemma mapSubsetListAlg_ops_le {ι : Type*} {n m : ℕ}
    (f : Finset (Fin n) → Finset (Fin m)) (l : List (Finset (Fin n))) (env : ι → ℝ) :
    (mapSubsetListAlg f l : RealAlg ι (List (Finset (Fin m)))).ops env ≤
      l.length * (n + 1) + 1 := by
  induction l with
  | nil => simp [mapSubsetListAlg]
  | cons S l ih =>
    have hS : S.card ≤ n := by simpa using S.card_le_univ
    simp only [mapSubsetListAlg, RealAlg.seqBind_ops, RealAlg.andThen_ops, RealAlg.tick_ops,
      RealAlg.ret_ops, List.length_cons]
    nlinarith

private def appendSafeListAlg {ι α : Type*} [SafeAlgCarrier α] :
    List α → List α → RealAlg ι (List α)
  | [], l₂ => (RealAlg.tick 1).andThen (RealAlg.ret l₂)
  | a :: l₁, l₂ =>
    (appendSafeListAlg l₁ l₂).seqBind fun rest ↦ (RealAlg.tick 1).andThen (RealAlg.ret (a :: rest))

private lemma appendSafeListAlg_eval {ι α : Type*} [SafeAlgCarrier α]
    (l₁ l₂ : List α) (env : ι → ℝ) :
    (appendSafeListAlg l₁ l₂ : RealAlg ι (List α)).eval env = l₁ ++ l₂ := by
  induction l₁ with
  | nil => simp [appendSafeListAlg]
  | cons a l₁ ih => simp [appendSafeListAlg, ih]

private lemma appendSafeListAlg_ops {ι α : Type*} [SafeAlgCarrier α]
    (l₁ l₂ : List α) (env : ι → ℝ) :
    (appendSafeListAlg l₁ l₂ : RealAlg ι (List α)).ops env = l₁.length + 1 := by
  induction l₁ with
  | nil => simp [appendSafeListAlg]
  | cons a l₁ ih => simp [appendSafeListAlg, ih]

/-- Generate all `s`-element subsets of `Fin N` as a duplicate-free list by explicit fixed-size
subset recursion on `N` and `s`, charging step operations at every recursive call and vertex-list
copy (`|S| + 1` per subset). -/
def subsetsCardAlg {ι : Type*} : (N s : ℕ) → RealAlg ι (List (Finset (Fin N)))
  | _, 0 => (RealAlg.tick 1).andThen (RealAlg.ret [∅])
  | 0, _ + 1 => (RealAlg.tick 1).andThen (RealAlg.ret [])
  | n + 1, k + 1 =>
    if k + 1 > n + 1 then (RealAlg.tick 1).andThen (RealAlg.ret [])
    else
      (RealAlg.tick 1).andThen <|
        (subsetsCardAlg n (k + 1)).seqBind fun l₀ ↦
          (mapSubsetListAlg (fun S ↦ S.map Fin.castSuccEmb) l₀).seqBind fun l₀' ↦
            (subsetsCardAlg n k).seqBind fun l₁ ↦
              (mapSubsetListAlg (fun S ↦ insert (Fin.last n) (S.map Fin.castSuccEmb)) l₁).seqBind
                fun l₁' ↦ appendSafeListAlg l₀' l₁'

private lemma not_last_mem_map_castSucc {n : ℕ} (S : Finset (Fin n)) :
    Fin.last n ∉ S.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]

/-- Membership in `(subsetsCardAlg N s).eval env` characterizes `s`-subsets of `Fin N`. -/
@[simp] lemma mem_subsetsCardAlg_iff {ι : Type*} (N s : ℕ) (env : ι → ℝ) (S : Finset (Fin N)) :
    S ∈ ((subsetsCardAlg N s : RealAlg ι _).eval env) ↔ S.card = s := by
  induction N generalizing s with
  | zero =>
    rcases s with _ | k
    · simp [subsetsCardAlg]
    · simp only [subsetsCardAlg, RealAlg.andThen_eval, RealAlg.ret_eval, List.not_mem_nil,
        false_iff]
      have h0 : S.card = 0 := Nat.eq_zero_of_le_zero (by simpa using S.card_le_univ)
      omega
  | succ n ih =>
    rcases s with _ | k
    · simp [subsetsCardAlg]
    · simp only [subsetsCardAlg]
      split_ifs with hgt
      · simp only [RealAlg.andThen_eval, RealAlg.ret_eval, List.not_mem_nil, false_iff]
        have hle : S.card ≤ n + 1 := by simpa using S.card_le_univ
        omega
      · simp only [RealAlg.andThen_eval, RealAlg.seqBind_eval, appendSafeListAlg_eval,
          mapSubsetListAlg_eval, List.mem_append, List.mem_map]
        constructor
        · rintro (⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩)
          · rw [Finset.card_map, (ih (k + 1) T).mp hT]
          · rw [Finset.card_insert_of_notMem (not_last_mem_map_castSucc T), Finset.card_map,
              (ih k T).mp hT]
        · intro hcard
          let T : Finset (Fin n) := Finset.univ.filter fun i ↦ i.castSucc ∈ S
          have hTmap : T.map Fin.castSuccEmb = S.erase (Fin.last n) := by
            ext x; refine Fin.lastCases (by simp) (fun i ↦ by simp [T, Fin.castSucc_ne_last]) x
          by_cases hlast : Fin.last n ∈ S
          · right
            have hS : insert (Fin.last n) (T.map Fin.castSuccEmb) = S := by
              rw [hTmap, Finset.insert_erase hlast]
            refine ⟨T, (ih k T).mpr ?_, hS⟩
            have hc : S.card = T.card + 1 := by
              rw [← hS, Finset.card_insert_of_notMem (not_last_mem_map_castSucc T), Finset.card_map]
            omega
          · left
            have hS : T.map Fin.castSuccEmb = S := by
              rw [hTmap, Finset.erase_eq_of_notMem hlast]
            refine ⟨T, (ih (k + 1) T).mpr ?_, hS⟩
            rw [← Finset.card_map Fin.castSuccEmb, hS, hcard]

/-- The subset list returned by `subsetsCardAlg N s` has no duplicate subsets. -/
lemma subsetsCardAlg_nodup {ι : Type*} (N s : ℕ) (env : ι → ℝ) :
    ((subsetsCardAlg N s : RealAlg ι _).eval env).Nodup := by
  induction N generalizing s with
  | zero => rcases s with _ | k <;> simp [subsetsCardAlg]
  | succ n ih =>
    rcases s with _ | k
    · simp [subsetsCardAlg]
    · simp only [subsetsCardAlg]
      split_ifs with hgt
      · simp
      · simp only [RealAlg.andThen_eval, RealAlg.seqBind_eval, appendSafeListAlg_eval,
          mapSubsetListAlg_eval]
        refine List.nodup_append.mpr ⟨(ih (k + 1)).map (Finset.map_injective Fin.castSuccEmb),
          ?_, ?_⟩
        · refine (ih k).map fun T₁ T₂ hEq ↦ Finset.map_injective Fin.castSuccEmb ?_
          simpa [Finset.erase_insert (not_last_mem_map_castSucc _)] using
            congr_arg (fun U ↦ U.erase (Fin.last n)) hEq
        · intro S₀ hS₀ S₁ hS₁ hEq
          rcases List.mem_map.mp hS₀ with ⟨T₀, _, rfl⟩
          rcases List.mem_map.mp hS₁ with ⟨T₁, _, rfl⟩
          have hmem : Fin.last n ∈ T₀.map Fin.castSuccEmb := by
            rw [hEq]; exact Finset.mem_insert_self _ _
          exact not_last_mem_map_castSucc T₀ hmem

/-- Converting `(subsetsCardAlg N s).eval env` to a `Finset` yields `(Finset.univ).powersetCard s`.
-/
lemma subsetsCardAlg_toFinset {ι : Type*} (N s : ℕ) (env : ι → ℝ) :
    ((subsetsCardAlg N s : RealAlg ι _).eval env).toFinset =
      (Finset.univ : Finset (Fin N)).powersetCard s := by
  ext S; simp [mem_subsetsCardAlg_iff, Finset.mem_powersetCard]

/-- The length of `(subsetsCardAlg N s).eval env` equals `N.choose s`. -/
@[simp] lemma subsetsCardAlg_length {ι : Type*} (N s : ℕ) (env : ι → ℝ) :
    ((subsetsCardAlg N s : RealAlg ι _).eval env).length = Nat.choose N s := by
  rw [← List.toFinset_card_of_nodup (subsetsCardAlg_nodup N s env), subsetsCardAlg_toFinset,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma subsetsCardAlg_ops_aux {ι : Type*} (N s : ℕ) (env : ι → ℝ) :
    (subsetsCardAlg N s : RealAlg ι _).ops env ≤
      4 * (N + 1) * (N + 2) * Nat.choose N s + 1 := by
  induction N generalizing s with
  | zero => rcases s with _ | k <;> simp [subsetsCardAlg]
  | succ n ih =>
    rcases s with _ | k
    · simp [subsetsCardAlg]
    · simp only [subsetsCardAlg]
      split_ifs with hgt
      · simp
      · simp only [RealAlg.andThen_ops, RealAlg.tick_ops, RealAlg.seqBind_ops,
          appendSafeListAlg_ops, mapSubsetListAlg_eval, List.length_map,
          subsetsCardAlg_length]
        have hm0 := mapSubsetListAlg_ops_le (ι := ι)
          (fun S : Finset (Fin n) ↦ S.map Fin.castSuccEmb)
          ((subsetsCardAlg n (k + 1) : RealAlg ι _).eval env) env
        have hm1 := mapSubsetListAlg_ops_le (ι := ι)
          (fun S : Finset (Fin n) ↦ insert (Fin.last n) (S.map Fin.castSuccEmb))
          ((subsetsCardAlg n k : RealAlg ι _).eval env) env
        simp only [subsetsCardAlg_length] at hm0 hm1
        have hk : k ≤ n := by omega
        obtain hlt | hEq := lt_or_eq_of_le hk
        · have hA : 1 ≤ Nat.choose n (k + 1) := Nat.choose_pos hlt
          have hB : 1 ≤ Nat.choose n k := Nat.choose_pos (Nat.le_of_lt hlt)
          have ih0 := ih (k + 1); have ih1 := ih k
          rw [Nat.choose_succ_succ]; nlinarith
        · subst hEq
          have hzero : Nat.choose k (k + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)
          have ih0 := ih (k + 1); have ih1 := ih k
          rw [hzero] at ih0 hm0 ⊢
          simp only [Nat.choose_self, mul_one, mul_zero, zero_mul] at ih0 ih1 hm0 hm1 ⊢
          nlinarith

/-- For `s ≤ N`, generating all `s`-subsets of `Fin N` uses at most `16 * (N + 1) ^ 2 * N.choose s`
operations. -/
lemma subsetsCardAlg_ops_le {ι : Type*} {N s : ℕ} (hs : s ≤ N) (env : ι → ℝ) :
    (subsetsCardAlg N s : RealAlg ι _).ops env ≤ 16 * (N + 1) ^ 2 * Nat.choose N s := by
  have haux := subsetsCardAlg_ops_aux (ι := ι) N s env
  have hpos : 1 ≤ Nat.choose N s := Nat.choose_pos hs
  nlinarith

private noncomputable def pascalCellStep {ι : Type*} (N r : ℕ) (hr : r < N + 1)
    (c : ℕ) (U : MemoTable (Fin (N + 1) × Fin (N + 1))) :
    RealAlg ι (MemoTable (Fin (N + 1) × Fin (N + 1))) :=
  if hc : c < N + 1 then
    match r, hr, c, hc with
    | 0, hr0, c, hc0 => writeTable U (⟨0, hr0⟩, ⟨c, hc0⟩) RealAlg.one
    | r' + 1, hr', 0, hc0 => writeTable U (⟨r' + 1, hr'⟩, ⟨0, hc0⟩) RealAlg.one
    | r' + 1, hr', c' + 1, hc' =>
      writeTable U (⟨r' + 1, hr'⟩, ⟨c' + 1, hc'⟩)
        (addAlg (readTable U (⟨r', by omega⟩, ⟨c', by omega⟩))
          (readTable U (⟨r', by omega⟩, ⟨c' + 1, hc'⟩)))
  else
    RealAlg.ret U

private noncomputable def pascalRowStep {ι : Type*} (N r : ℕ)
    (T : MemoTable (Fin (N + 1) × Fin (N + 1))) :
    RealAlg ι (MemoTable (Fin (N + 1) × Fin (N + 1))) :=
  if hr : r < N + 1 then foldRangeAlg (r + 1) T (pascalCellStep N r hr) else RealAlg.ret T

/-- Precompute the binomial table `(Nat.choose i.1 j.1 : ℝ)` on `Fin (N + 1) × Fin (N + 1)` by
Pascal's recurrence row-by-row. -/
noncomputable def pascalChooseAlg {ι : Type*} (N : ℕ) :
    RealAlg ι (MemoTable (Fin (N + 1) × Fin (N + 1))) :=
  constZeroTable.seqBind fun T₀ ↦ foldRangeAlg (N + 1) T₀ (pascalRowStep N)

private lemma pascalCellStep_eval {ι : Type*} {N r c : ℕ} (hr : r < N + 1) (hc : c < r + 1)
    (U : MemoTable (Fin (N + 1) × Fin (N + 1))) (env : ι → ℝ)
    (hprev : ∀ b : Fin (N + 1), ∀ r' (hr' : r' < N + 1), r = r' + 1 →
      U.get (⟨r', hr'⟩, b) = (Nat.choose r' b.1 : ℝ)) :
    ∀ a b : Fin (N + 1),
      ((pascalCellStep N r hr c U : RealAlg ι _).eval env).get (a, b) =
        if a = ⟨r, hr⟩ ∧ b = ⟨c, by omega⟩ then (Nat.choose r c : ℝ) else U.get (a, b) := by
  intro a b
  have hcN : c < N + 1 := by omega
  unfold pascalCellStep
  simp only [hcN, ↓reduceDIte]
  rcases r with _ | r'
  · have hc0 : c = 0 := by omega
    subst hc0
    rw [get_writeTable_eval]
    simp [Prod.eq_iff_fst_eq_snd_eq]
  · rcases c with _ | c'
    · rw [get_writeTable_eval]
      simp [Prod.eq_iff_fst_eq_snd_eq]
    · rw [get_writeTable_eval]
      simp only [addAlg_eval, readTable_eval, Prod.eq_iff_fst_eq_snd_eq]
      rw [hprev ⟨c', by omega⟩ r' (by omega) rfl, hprev ⟨c' + 1, hcN⟩ r' (by omega) rfl]
      push_cast [Nat.choose_succ_succ]
      rfl

@[simp] lemma get_pascalChooseAlg_eval {ι : Type*} (N : ℕ) (env : ι → ℝ) (i j : Fin (N + 1)) :
    (((pascalChooseAlg N : RealAlg ι _).eval env).get (i, j)) = (Nat.choose i.1 j.1 : ℝ) := by
  unfold pascalChooseAlg
  rw [RealAlg.seqBind_eval]
  let P : ℕ → MemoTable (Fin (N + 1) × Fin (N + 1)) → Prop := fun m T ↦
    ∀ a b : Fin (N + 1), T.get (a, b) = if a.1 < m then (Nat.choose a.1 b.1 : ℝ) else 0
  suffices hP : P (N + 1) ((foldRangeAlg (N + 1)
      ((constZeroTable : RealAlg ι _).eval env) (pascalRowStep N)).eval env) by
    simpa [P, i.2] using hP i j
  refine foldRangeAlg_invariant P (N + 1) _ _ env (fun a b ↦ by simp) ?_
  intro r hr T hT
  unfold pascalRowStep
  simp only [hr, ↓reduceDIte]
  let Q : ℕ → MemoTable (Fin (N + 1) × Fin (N + 1)) → Prop := fun t U ↦
    (∀ a b : Fin (N + 1), a.1 ≠ r →
      U.get (a, b) = if a.1 < r then (Nat.choose a.1 b.1 : ℝ) else 0) ∧
    (∀ b : Fin (N + 1), U.get (⟨r, hr⟩, b) = if b.1 < t then (Nat.choose r b.1 : ℝ) else 0)
  have hQ : Q (r + 1) ((foldRangeAlg (r + 1) T (pascalCellStep N r hr)).eval env) := by
    refine foldRangeAlg_invariant Q (r + 1) T (pascalCellStep N r hr) env
      ⟨fun a b _ ↦ hT a b, fun b ↦ by simpa [Nat.lt_irrefl] using hT ⟨r, hr⟩ b⟩ ?_
    intro c hc U ⟨hUo, hUr⟩
    have hcell := pascalCellStep_eval hr hc U env (fun b r' hr' hEq ↦ by
      have h1 := hUo ⟨r', hr'⟩ b (by dsimp; omega)
      simpa [hEq] using h1)
    refine ⟨fun a b hne ↦ ?_, fun b ↦ ?_⟩
    · have hne' : a ≠ ⟨r, hr⟩ := fun h ↦ hne (congr_arg Fin.val h)
      simp [hcell a b, hne', hUo a b hne]
    · rw [hcell ⟨r, hr⟩ b]
      by_cases hb : b.1 = c
      · have hbeq : b = ⟨c, by omega⟩ := Fin.ext hb
        simp [hbeq]
      · have hbne : b ≠ ⟨c, by omega⟩ := fun h ↦ hb (congr_arg Fin.val h)
        have hlt_iff : b.1 < c + 1 ↔ b.1 < c := by omega
        simp [hbne, hlt_iff, hUr b]
  intro a b
  by_cases ha : a.1 = r
  · rw [show a = ⟨r, hr⟩ from Fin.ext ha]
    have hrow := hQ.2 b
    simp only [Nat.lt_succ_self, ↓reduceIte]
    by_cases hb : b.1 < r + 1
    · simpa [hb] using hrow
    · simpa [hb, Nat.choose_eq_zero_of_lt (show r < b.1 by omega)] using hrow
  · have hlt_iff : a.1 < r + 1 ↔ a.1 < r := by omega
    rw [hQ.1 a b ha, if_congr hlt_iff rfl rfl]

/-- Tabulating Pascal's triangle up to `N` uses at most `32 * (N + 1) ^ 2` operations. -/
lemma pascalChooseAlg_ops_le {ι : Type*} (N : ℕ) (env : ι → ℝ) :
    (pascalChooseAlg N : RealAlg ι _).ops env ≤ 32 * (N + 1) ^ 2 := by
  unfold pascalChooseAlg
  rw [RealAlg.seqBind_ops, constZeroTable_ops]
  have hcard : Fintype.card (Fin (N + 1) × Fin (N + 1)) = (N + 1) * (N + 1) := by simp
  have houter : (foldRangeAlg (N + 1) ((constZeroTable : RealAlg ι _).eval env)
      (pascalRowStep N)).ops env ≤ (N + 1) * (5 * (N + 1) + 1) := by
    refine foldRangeAlg_ops_le (N + 1) (5 * (N + 1)) _ _ env fun r hr T ↦ ?_
    unfold pascalRowStep
    simp only [hr, ↓reduceDIte]
    have hinner : (foldRangeAlg (r + 1) T (pascalCellStep N r hr)).ops env ≤ (r + 1) * 5 := by
      refine foldRangeAlg_ops_le (r + 1) 4 T _ env fun c hc U ↦ ?_
      have hcN : c < N + 1 := by omega
      unfold pascalCellStep
      simp only [hcN, ↓reduceDIte]
      rcases r with _ | r'
      · simp
      · rcases c with _ | c' <;> simp
    nlinarith
  rw [hcard]; nlinarith

end CombinatorialSubroutines

end Papers.arxiv_2610_37630
