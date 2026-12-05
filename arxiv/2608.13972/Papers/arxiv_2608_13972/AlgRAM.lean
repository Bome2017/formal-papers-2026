module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroshi Hirai, "Horospherically convex
   optimization for fractional subspace packing and its applications", arXiv:2608.13972,
   https://arxiv.org/abs/2608.13972. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import Cslib.Algorithms.Lean.Sort.Merge
public import CslibFrontier.Computability.RAM.Cost
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Defs
import Cslib.Algorithms.Lean.Query.Sort.LEQuery
import Cslib.Algorithms.Lean.Query.Sort.Merge.Defs
import Cslib.Algorithms.Lean.Query.Sort.Merge.Lemmas
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic RAM Cost Model, Comparison Sort, Bit-Length Bounds, and Continued Fractions

Implements Assumption (A) of Hiroshi Hirai, *Horospherically convex optimization for fractional
subspace packing and its applications* (`arXiv:2608.13972`, Section 1): an algebraic RAM over an
abstract field `K` equipped with unit-cost field operations (`+`, `-`, `*`, `/`, equality) and
rational arithmetic operations (`+`, `-`, `*`, `/`, order comparison, and Euclidean division).

Operations are modeled structurally using `Cslib.FreeM` (`Cslib.Algorithms.Lean.Query.FreeM`) so
that both field operation counts (`fieldOps`) and rational operation counts (`ratOps`) are derived
from the actual execution trace rather than unverified annotations.

## Main definitions

* `Papers.arxiv_2608_13972.AlgRAMQuery`: primitive field and rational operations.
* `Papers.arxiv_2608_13972.AlgRAM`: free monad of algebraic RAM programs over `K`.
* `Papers.arxiv_2608_13972.evalRAM`, `fieldOps`, `ratOps`, `totalOps`: honest evaluation and
  exact trace operation counts.
* `Papers.arxiv_2608_13972.ratBitLen`: bit-length of a rational number via `Cslib.RAM.bitLength`.
* `Papers.arxiv_2608_13972.mergeSortDescQ`: `O(n log n)` descending comparison sort over `ℚ`.
* `Papers.arxiv_2608_13972.cfRecoverProg`: executable continued-fraction rational recovery.

## Main results

* `Papers.arxiv_2608_13972.ratOps_mergeSortDescQ_le`: `mergeSortDescQ` uses at most
  `xs.length * Nat.clog 2 xs.length` rational operations and zero field operations.
* `Papers.arxiv_2608_13972.evalRAM_cfRecoverProg_eq`: Legendre/Schrijver exact rational recovery
  from an approximation within `1 / (2 B^2)`.
* `Papers.arxiv_2608_13972.ratOps_cfRecoverProg_le`: Euclidean continued-fraction step bound
  linear in `Cslib.RAM.bitLength α.den`.
-/

public section

namespace Papers.arxiv_2608_13972

open Cslib

/-! ### Algebraic RAM query interface -/

/-- Primitive algebraic-RAM queries over an abstract field `K` and `ℚ` (Assumption (A)). -/
inductive AlgRAMQuery (K : Type) : Type → Type where
  /-- Field addition in `K`. -/
  | addK (a b : K) : AlgRAMQuery K K
  /-- Field subtraction in `K`. -/
  | subK (a b : K) : AlgRAMQuery K K
  /-- Field multiplication in `K`. -/
  | mulK (a b : K) : AlgRAMQuery K K
  /-- Field division in `K`. -/
  | divK (a b : K) : AlgRAMQuery K K
  /-- Equality test in `K`. -/
  | eqK (a b : K) : AlgRAMQuery K Bool
  /-- Rational addition in `ℚ`. -/
  | addQ (a b : ℚ) : AlgRAMQuery K ℚ
  /-- Rational subtraction in `ℚ`. -/
  | subQ (a b : ℚ) : AlgRAMQuery K ℚ
  /-- Rational multiplication in `ℚ`. -/
  | mulQ (a b : ℚ) : AlgRAMQuery K ℚ
  /-- Rational division in `ℚ`. -/
  | divQ (a b : ℚ) : AlgRAMQuery K ℚ
  /-- Rational order comparison in `ℚ`. -/
  | leQ (a b : ℚ) : AlgRAMQuery K Bool
  /-- Euclidean quotient and remainder on `ℕ` (used for continued fractions and step sizes). -/
  | divModNat (a b : ℕ) : AlgRAMQuery K (ℕ × ℕ)

/-- An algebraic RAM program over `K` returning a value of type `α`. -/
abbrev AlgRAM (K : Type) (α : Type) : Type 1 := FreeM (AlgRAMQuery K) α

namespace AlgRAMQuery

/-- The honest oracle interpreting field and rational operations using standard arithmetic. -/
@[expose] def honest (K : Type) [Field K] [DecidableEq K] {ι : Type} : AlgRAMQuery K ι → ι
  | .addK a b => a + b
  | .subK a b => a - b
  | .mulK a b => a * b
  | .divK a b => a / b
  | .eqK a b => decide (a = b)
  | .addQ a b => a + b
  | .subQ a b => a - b
  | .mulQ a b => a * b
  | .divQ a b => a / b
  | .leQ a b => decide (a ≤ b)
  | .divModNat a b => (a / b, a % b)

/-- Weight function charging `1` per field operation in `K` and `0` for rational operations. -/
@[expose] def fieldWeight {K : Type} {ι : Type} : AlgRAMQuery K ι → ℕ
  | .addK _ _ => 1
  | .subK _ _ => 1
  | .mulK _ _ => 1
  | .divK _ _ => 1
  | .eqK _ _ => 1
  | .addQ _ _ => 0
  | .subQ _ _ => 0
  | .mulQ _ _ => 0
  | .divQ _ _ => 0
  | .leQ _ _ => 0
  | .divModNat _ _ => 0

/-- Weight function charging `1` per rational/integer operation and `0` for field operations. -/
@[expose] def ratWeight {K : Type} {ι : Type} : AlgRAMQuery K ι → ℕ
  | .addK _ _ => 0
  | .subK _ _ => 0
  | .mulK _ _ => 0
  | .divK _ _ => 0
  | .eqK _ _ => 0
  | .addQ _ _ => 1
  | .subQ _ _ => 1
  | .mulQ _ _ => 1
  | .divQ _ _ => 1
  | .leQ _ _ => 1
  | .divModNat _ _ => 1

theorem fieldWeight_add_ratWeight {K ι : Type} (q : AlgRAMQuery K ι) :
    fieldWeight q + ratWeight q = 1 := by
  cases q <;> rfl

end AlgRAMQuery

section Primitives

variable {K : Type}

/-- Lift field addition into `AlgRAM K`. -/
def doAddK (a b : K) : AlgRAM K K := FreeM.lift (.addK a b)
/-- Lift field subtraction into `AlgRAM K`. -/
def doSubK (a b : K) : AlgRAM K K := FreeM.lift (.subK a b)
/-- Lift field multiplication into `AlgRAM K`. -/
def doMulK (a b : K) : AlgRAM K K := FreeM.lift (.mulK a b)
/-- Lift field division into `AlgRAM K`. -/
def doDivK (a b : K) : AlgRAM K K := FreeM.lift (.divK a b)
/-- Lift field equality test into `AlgRAM K`. -/
def doEqK (a b : K) : AlgRAM K Bool := FreeM.lift (.eqK a b)
/-- Lift rational addition into `AlgRAM K`. -/
def doAddQ (a b : ℚ) : AlgRAM K ℚ := FreeM.lift (.addQ a b)
/-- Lift rational subtraction into `AlgRAM K`. -/
def doSubQ (a b : ℚ) : AlgRAM K ℚ := FreeM.lift (.subQ a b)
/-- Lift rational multiplication into `AlgRAM K`. -/
def doMulQ (a b : ℚ) : AlgRAM K ℚ := FreeM.lift (.mulQ a b)
/-- Lift rational division into `AlgRAM K`. -/
def doDivQ (a b : ℚ) : AlgRAM K ℚ := FreeM.lift (.divQ a b)
/-- Lift rational comparison `a ≤ b` into `AlgRAM K`. -/
def doLeQ (a b : ℚ) : AlgRAM K Bool := FreeM.lift (.leQ a b)
/-- Lift Euclidean division `(a / b, a % b)` into `AlgRAM K`. -/
def doDivModNat (a b : ℕ) : AlgRAM K (ℕ × ℕ) := FreeM.lift (.divModNat a b)

/-- Minimum of two rationals in `AlgRAM K` using 1 comparison. -/
def doMinQ (a b : ℚ) : AlgRAM K ℚ := do
  if ← doLeQ a b then return a else return b

/-- Maximum of two rationals in `AlgRAM K` using 1 comparison. -/
def doMaxQ (a b : ℚ) : AlgRAM K ℚ := do
  if ← doLeQ a b then return b else return a

/-- Monadic fold over a list in `AlgRAM K`. -/
def foldlRAM {γ δ : Type} (f : γ → δ → AlgRAM K γ) : γ → List δ → AlgRAM K γ
  | init, [] => pure init
  | init, x :: xs => do
    let init' ← f init x
    foldlRAM f init' xs

/-- Descending merge sort on key-value pairs `ℚ × α` using `List.mergeSortM` in `AlgRAM K`. -/
def mergeSortDescQ {α : Type} (xs : List (ℚ × α)) : AlgRAM K (List (ℚ × α)) :=
  List.mergeSortM xs fun a b => doLeQ b.1 a.1

private def liftLEQuery {α : Type} :
    {ι : Type} → Cslib.Query.LEQuery (ℚ × α) ι → AlgRAM K ι
  | _, .le a b => doLeQ b.1 a.1

private theorem liftLEQuery_eq_mergeSortDescQ {α : Type} (xs : List (ℚ × α)) :
    (Cslib.Query.mergeSort xs).liftM (liftLEQuery (K := K)) = mergeSortDescQ (K := K) xs := by
  have hhom : Cslib.IsMonadHom (FreeM (Cslib.Query.LEQuery (ℚ × α))) (AlgRAM K)
      (fun p => p.liftM (liftLEQuery (K := K))) :=
    FreeM.isMonadHom_liftM (liftLEQuery (K := K))
  have h := hhom.map_listMergeSortM xs (fun a b => Cslib.Query.LEQuery.ask a b)
  refine h.trans ?_
  unfold mergeSortDescQ
  congr 1

/-- Auxiliary Euclidean convergent loop for rational `A / D` with denominator cap `B`.
Maintains `(a, b, p_prev, q_prev, p_curr, q_curr)` with `A = a * p_curr + b * p_prev`,
`D = a * q_curr + b * q_prev`, and `|p_prev * q_curr - q_prev * p_curr| = 1`. -/
private def cfRecoverLoop (B : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → AlgRAM K (ℕ × ℕ)
  | a, b, p_prev, q_prev, p_curr, q_curr =>
    if b = 0 then
      pure (p_curr, q_curr)
    else do
      let qr ← doDivModNat a b
      let p_next := qr.1 * p_curr + p_prev
      let q_next := qr.1 * q_curr + q_prev
      if B < q_next then
        pure (p_curr, q_curr)
      else if qr.2 < b then
        cfRecoverLoop B b qr.2 p_curr q_curr p_next q_next
      else
        pure (p_curr, q_curr)
termination_by _ b _ _ _ _ => b

/-- Executable continued-fraction recovery in `AlgRAM K`: given a nonnegative rational `α` and a
denominator bound `B ≥ 1`, returns the last convergent of `α` with denominator at most `B`. -/
def cfRecoverProg (α : ℚ) (B : ℕ) : AlgRAM K ℚ := do
  let pq ← cfRecoverLoop (K := K) B α.num.natAbs α.den 0 1 1 0
  doDivQ (pq.1 : ℚ) (pq.2 : ℚ)

end Primitives

section Ops

variable {K : Type} [Field K] [DecidableEq K] {α β : Type}

/-- Evaluate an algebraic RAM program under the honest arithmetic oracle. -/
def evalRAM (p : AlgRAM K α) : α :=
  FreeM.eval (AlgRAMQuery.honest K) p

/-- Number of field operations in `K` executed by `p`. -/
def fieldOps (p : AlgRAM K α) : ℕ :=
  FreeM.cost (AlgRAMQuery.honest K) AlgRAMQuery.fieldWeight p

/-- Number of rational/integer operations executed by `p`. -/
def ratOps (p : AlgRAM K α) : ℕ :=
  FreeM.cost (AlgRAMQuery.honest K) AlgRAMQuery.ratWeight p

/-- Total number of algebraic RAM operations (field + rational) executed by `p`. -/
def totalOps (p : AlgRAM K α) : ℕ :=
  FreeM.countQueries (AlgRAMQuery.honest K) p

theorem totalOps_eq_fieldOps_add_ratOps (p : AlgRAM K α) :
    totalOps p = fieldOps p + ratOps p := by
  induction p with
  | pure a => rfl
  | liftBind op cont ih =>
    change 1 + totalOps (cont (AlgRAMQuery.honest K op)) =
      (AlgRAMQuery.fieldWeight op + fieldOps (cont (AlgRAMQuery.honest K op))) +
      (AlgRAMQuery.ratWeight op + ratOps (cont (AlgRAMQuery.honest K op)))
    rw [ih (AlgRAMQuery.honest K op)]
    have h := AlgRAMQuery.fieldWeight_add_ratWeight op
    omega

@[simp] theorem evalRAM_pure (a : α) : evalRAM (K := K) (pure a) = a := by rfl
@[simp] theorem evalRAM_bind (p : AlgRAM K α) (f : α → AlgRAM K β) :
    evalRAM (p >>= f) = evalRAM (f (evalRAM p)) := FreeM.eval_bind _ p f
@[simp] theorem evalRAM_map (p : AlgRAM K α) (f : α → β) :
    evalRAM (f <$> p) = f (evalRAM p) := FreeM.eval_map _ p f

@[simp] theorem fieldOps_pure (a : α) : fieldOps (K := K) (pure a) = 0 := by rfl
@[simp] theorem fieldOps_bind (p : AlgRAM K α) (f : α → AlgRAM K β) :
    fieldOps (p >>= f) = fieldOps p + fieldOps (f (evalRAM p)) := FreeM.cost_bind _ _ p f
@[simp] theorem fieldOps_map (p : AlgRAM K α) (f : α → β) :
    fieldOps (f <$> p) = fieldOps p := FreeM.cost_map _ _ p f

@[simp] theorem ratOps_pure (a : α) : ratOps (K := K) (pure a) = 0 := by rfl
@[simp] theorem ratOps_bind (p : AlgRAM K α) (f : α → AlgRAM K β) :
    ratOps (p >>= f) = ratOps p + ratOps (f (evalRAM p)) := FreeM.cost_bind _ _ p f
@[simp] theorem ratOps_map (p : AlgRAM K α) (f : α → β) :
    ratOps (f <$> p) = ratOps p := FreeM.cost_map _ _ p f

@[simp] theorem totalOps_pure (a : α) : totalOps (K := K) (pure a) = 0 := by rfl
@[simp] theorem totalOps_bind (p : AlgRAM K α) (f : α → AlgRAM K β) :
    totalOps (p >>= f) = totalOps p + totalOps (f (evalRAM p)) := FreeM.countQueries_bind _ p f
@[simp] theorem totalOps_map (p : AlgRAM K α) (f : α → β) :
    totalOps (f <$> p) = totalOps p := FreeM.countQueries_map _ p f

@[simp] theorem evalRAM_doAddK (a b : K) : evalRAM (doAddK a b) = a + b := by rfl
@[simp] theorem evalRAM_doSubK (a b : K) : evalRAM (doSubK a b) = a - b := by rfl
@[simp] theorem evalRAM_doMulK (a b : K) : evalRAM (doMulK a b) = a * b := by rfl
@[simp] theorem evalRAM_doDivK (a b : K) : evalRAM (doDivK a b) = a / b := by rfl
@[simp] theorem evalRAM_doEqK (a b : K) : evalRAM (doEqK a b) = decide (a = b) := by rfl
@[simp] theorem evalRAM_doAddQ (a b : ℚ) : evalRAM (doAddQ (K := K) a b) = a + b := by rfl
@[simp] theorem evalRAM_doSubQ (a b : ℚ) : evalRAM (doSubQ (K := K) a b) = a - b := by rfl
@[simp] theorem evalRAM_doMulQ (a b : ℚ) : evalRAM (doMulQ (K := K) a b) = a * b := by rfl
@[simp] theorem evalRAM_doDivQ (a b : ℚ) : evalRAM (doDivQ (K := K) a b) = a / b := by rfl
@[simp] theorem evalRAM_doLeQ (a b : ℚ) : evalRAM (doLeQ (K := K) a b) = decide (a ≤ b) := by rfl
@[simp] theorem evalRAM_doDivModNat (a b : ℕ) :
    evalRAM (doDivModNat (K := K) a b) = (a / b, a % b) := by rfl

@[simp] theorem fieldOps_doAddK (a b : K) : fieldOps (doAddK a b) = 1 := by rfl
@[simp] theorem fieldOps_doSubK (a b : K) : fieldOps (doSubK a b) = 1 := by rfl
@[simp] theorem fieldOps_doMulK (a b : K) : fieldOps (doMulK a b) = 1 := by rfl
@[simp] theorem fieldOps_doDivK (a b : K) : fieldOps (doDivK a b) = 1 := by rfl
@[simp] theorem fieldOps_doEqK (a b : K) : fieldOps (doEqK a b) = 1 := by rfl
@[simp] theorem fieldOps_doAddQ (a b : ℚ) : fieldOps (doAddQ (K := K) a b) = 0 := by rfl
@[simp] theorem fieldOps_doSubQ (a b : ℚ) : fieldOps (doSubQ (K := K) a b) = 0 := by rfl
@[simp] theorem fieldOps_doMulQ (a b : ℚ) : fieldOps (doMulQ (K := K) a b) = 0 := by rfl
@[simp] theorem fieldOps_doDivQ (a b : ℚ) : fieldOps (doDivQ (K := K) a b) = 0 := by rfl
@[simp] theorem fieldOps_doLeQ (a b : ℚ) : fieldOps (doLeQ (K := K) a b) = 0 := by rfl
@[simp] theorem fieldOps_doDivModNat (a b : ℕ) : fieldOps (doDivModNat (K := K) a b) = 0 := by rfl

@[simp] theorem ratOps_doAddK (a b : K) : ratOps (doAddK a b) = 0 := by rfl
@[simp] theorem ratOps_doSubK (a b : K) : ratOps (doSubK a b) = 0 := by rfl
@[simp] theorem ratOps_doMulK (a b : K) : ratOps (doMulK a b) = 0 := by rfl
@[simp] theorem ratOps_doDivK (a b : K) : ratOps (doDivK a b) = 0 := by rfl
@[simp] theorem ratOps_doEqK (a b : K) : ratOps (doEqK a b) = 0 := by rfl
@[simp] theorem ratOps_doAddQ (a b : ℚ) : ratOps (doAddQ (K := K) a b) = 1 := by rfl
@[simp] theorem ratOps_doSubQ (a b : ℚ) : ratOps (doSubQ (K := K) a b) = 1 := by rfl
@[simp] theorem ratOps_doMulQ (a b : ℚ) : ratOps (doMulQ (K := K) a b) = 1 := by rfl
@[simp] theorem ratOps_doDivQ (a b : ℚ) : ratOps (doDivQ (K := K) a b) = 1 := by rfl
@[simp] theorem ratOps_doLeQ (a b : ℚ) : ratOps (doLeQ (K := K) a b) = 1 := by rfl
@[simp] theorem ratOps_doDivModNat (a b : ℕ) : ratOps (doDivModNat (K := K) a b) = 1 := by rfl

@[simp] theorem evalRAM_doMinQ (a b : ℚ) : evalRAM (doMinQ (K := K) a b) = min a b := by
  simp only [doMinQ, evalRAM_bind, evalRAM_doLeQ]
  split_ifs with h
  · rw [evalRAM_pure, min_eq_left (of_decide_eq_true h)]
  · rw [evalRAM_pure, min_eq_right (le_of_not_ge (of_decide_eq_false (Bool.eq_false_iff.mpr h)))]

@[simp] theorem evalRAM_doMaxQ (a b : ℚ) : evalRAM (doMaxQ (K := K) a b) = max a b := by
  simp only [doMaxQ, evalRAM_bind, evalRAM_doLeQ]
  split_ifs with h
  · rw [evalRAM_pure, max_eq_right (of_decide_eq_true h)]
  · rw [evalRAM_pure, max_eq_left (le_of_not_ge (of_decide_eq_false (Bool.eq_false_iff.mpr h)))]

@[simp] theorem fieldOps_doMinQ (a b : ℚ) : fieldOps (doMinQ (K := K) a b) = 0 := by
  simp only [doMinQ, fieldOps_bind, fieldOps_doLeQ, evalRAM_doLeQ, zero_add]
  split_ifs <;> rfl

@[simp] theorem fieldOps_doMaxQ (a b : ℚ) : fieldOps (doMaxQ (K := K) a b) = 0 := by
  simp only [doMaxQ, fieldOps_bind, fieldOps_doLeQ, evalRAM_doLeQ, zero_add]
  split_ifs <;> rfl

@[simp] theorem ratOps_doMinQ (a b : ℚ) : ratOps (doMinQ (K := K) a b) = 1 := by
  simp only [doMinQ, ratOps_bind, ratOps_doLeQ, evalRAM_doLeQ]
  split_ifs <;> rfl

@[simp] theorem ratOps_doMaxQ (a b : ℚ) : ratOps (doMaxQ (K := K) a b) = 1 := by
  simp only [doMaxQ, ratOps_bind, ratOps_doLeQ, evalRAM_doLeQ]
  split_ifs <;> rfl

theorem evalRAM_foldlRAM {γ δ : Type} (f : γ → δ → AlgRAM K γ) (init : γ) (xs : List δ) :
    evalRAM (foldlRAM f init xs) = xs.foldl (fun acc x => evalRAM (f acc x)) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih => simp [foldlRAM, ih]

theorem fieldOps_foldlRAM_le {γ δ : Type} (f : γ → δ → AlgRAM K γ) (B : ℕ)
    (hB : ∀ acc x, fieldOps (f acc x) ≤ B) (init : γ) (xs : List δ) :
    fieldOps (foldlRAM f init xs) ≤ xs.length * B := by
  induction xs generalizing init with
  | nil => simp [foldlRAM]
  | cons x xs ih =>
    simp only [foldlRAM, fieldOps_bind, List.length_cons]
    have h1 := hB init x
    have h2 := ih (evalRAM (f init x))
    calc fieldOps (f init x) + fieldOps (foldlRAM f (evalRAM (f init x)) xs)
        ≤ B + xs.length * B := Nat.add_le_add h1 h2
      _ = (xs.length + 1) * B := by ring

theorem ratOps_foldlRAM_le {γ δ : Type} (f : γ → δ → AlgRAM K γ) (B : ℕ)
    (hB : ∀ acc x, ratOps (f acc x) ≤ B) (init : γ) (xs : List δ) :
    ratOps (foldlRAM f init xs) ≤ xs.length * B := by
  induction xs generalizing init with
  | nil => simp [foldlRAM]
  | cons x xs ih =>
    simp only [foldlRAM, ratOps_bind, List.length_cons]
    have h1 := hB init x
    have h2 := ih (evalRAM (f init x))
    calc ratOps (f init x) + ratOps (foldlRAM f (evalRAM (f init x)) xs)
        ≤ B + xs.length * B := Nat.add_le_add h1 h2
      _ = (xs.length + 1) * B := by ring

/-! ### `O(n log n)` descending comparison sort over `ℚ` -/

private def descOracle {α : Type} : {ι : Type} → Cslib.Query.LEQuery (ℚ × α) ι → ι
  | _, .le a b => decide (b.1 ≤ a.1)

private theorem eval_liftLEQuery {α β : Type} (p : FreeM (Cslib.Query.LEQuery (ℚ × α)) β) :
    evalRAM (K := K) (p.liftM (liftLEQuery (K := K))) = p.eval descOracle := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | le a b =>
      change evalRAM (doLeQ (K := K) b.1 a.1 >>= fun r =>
        (cont r).liftM (liftLEQuery (K := K))) =
        (cont (decide (b.1 ≤ a.1))).eval descOracle
      rw [evalRAM_bind, evalRAM_doLeQ]
      exact ih (decide (b.1 ≤ a.1))

private theorem fieldOps_liftLEQuery {α β : Type} (p : FreeM (Cslib.Query.LEQuery (ℚ × α)) β) :
    fieldOps (K := K) (p.liftM (liftLEQuery (K := K))) = 0 := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | le a b =>
      change fieldOps (doLeQ (K := K) b.1 a.1 >>= fun r =>
        (cont r).liftM (liftLEQuery (K := K))) = 0
      rw [fieldOps_bind, fieldOps_doLeQ, evalRAM_doLeQ, zero_add]
      exact ih (decide (b.1 ≤ a.1))

private theorem ratOps_liftLEQuery {α β : Type} (p : FreeM (Cslib.Query.LEQuery (ℚ × α)) β) :
    ratOps (K := K) (p.liftM (liftLEQuery (K := K))) = p.countQueries descOracle := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | le a b =>
      change ratOps (doLeQ (K := K) b.1 a.1 >>= fun r =>
        (cont r).liftM (liftLEQuery (K := K))) =
        1 + (cont (decide (b.1 ≤ a.1))).countQueries descOracle
      rw [ratOps_bind, ratOps_doLeQ, evalRAM_doLeQ]
      exact congrArg (1 + ·) (ih (decide (b.1 ≤ a.1)))

/-- Evaluating `mergeSortDescQ` yields `List.mergeSort` in descending order of the `ℚ` key. -/
theorem evalRAM_mergeSortDescQ {α : Type} (xs : List (ℚ × α)) :
    evalRAM (mergeSortDescQ (K := K) xs) = xs.mergeSort (fun a b => decide (b.1 ≤ a.1)) := by
  rw [← liftLEQuery_eq_mergeSortDescQ, eval_liftLEQuery, Cslib.Query.eval_mergeSort]
  rfl

/-- `mergeSortDescQ` outputs a permutation of its input list. -/
theorem mergeSortDescQ_perm {α : Type} (xs : List (ℚ × α)) :
    (evalRAM (mergeSortDescQ (K := K) xs)).Perm xs := by
  rw [evalRAM_mergeSortDescQ]
  exact List.mergeSort_perm xs _

/-- `mergeSortDescQ` outputs a list sorted in nonincreasing order of its `ℚ` keys. -/
theorem mergeSortDescQ_pairwise {α : Type} (xs : List (ℚ × α)) :
    (evalRAM (mergeSortDescQ (K := K) xs)).Pairwise (fun a b => b.1 ≤ a.1) := by
  rw [← liftLEQuery_eq_mergeSortDescQ, eval_liftLEQuery]
  have : Std.Total (fun a b : ℚ × α => b.1 ≤ a.1) := ⟨fun a b => le_total b.1 a.1⟩
  have : IsTrans (ℚ × α) (fun a b => b.1 ≤ a.1) := ⟨fun _ _ _ h1 h2 => le_trans h2 h1⟩
  exact Cslib.Query.mergeSort_sorted (fun a b : ℚ × α => b.1 ≤ a.1) descOracle (fun _ _ => rfl) xs

/-- `mergeSortDescQ` performs zero field operations in `K`. -/
@[simp] theorem fieldOps_mergeSortDescQ {α : Type} (xs : List (ℚ × α)) :
    fieldOps (mergeSortDescQ (K := K) xs) = 0 := by
  rw [← liftLEQuery_eq_mergeSortDescQ, fieldOps_liftLEQuery]

/-- `mergeSortDescQ` performs at most `xs.length * Nat.clog 2 xs.length` rational comparisons. -/
theorem ratOps_mergeSortDescQ_le {α : Type} (xs : List (ℚ × α)) :
    ratOps (mergeSortDescQ (K := K) xs) ≤ xs.length * Nat.clog 2 xs.length := by
  rw [← liftLEQuery_eq_mergeSortDescQ, ratOps_liftLEQuery]
  exact Cslib.Query.mergeSort_countQueries_le descOracle xs

/-! ### Rational bit-length bounds -/

/-- Bit-length of a rational number `q`, defined as the sum of the binary bit-lengths of its
reduced numerator magnitude and denominator (`Cslib.RAM.bitLength`). -/
@[expose]
def ratBitLen (q : ℚ) : ℕ :=
  Cslib.RAM.bitLength q.num.natAbs + Cslib.RAM.bitLength q.den

theorem ratBitLen_eq_add (q : ℚ) :
    ratBitLen q = Cslib.RAM.bitLength q.num.natAbs + Cslib.RAM.bitLength q.den := rfl

theorem ratBitLen_of_nonneg_le_of_dvd {q : ℚ} {M D : ℕ} (h0 : 0 ≤ q) (hM : q ≤ M)
    (hD : 0 < D) (hdvd : q.den ∣ D) :
    ratBitLen q ≤ Cslib.RAM.bitLength M + 2 * Cslib.RAM.bitLength D := by
  have hden_le : q.den ≤ D := Nat.le_of_dvd hD hdvd
  have hnum_le_rat : (q.num.natAbs : ℚ) ≤ (M : ℚ) * (D : ℚ) := by
    have hnum_nonneg : 0 ≤ q.num := Rat.num_nonneg.mpr h0
    have hnum_int : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hnum_nonneg
    have hnum_cast : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
      rw [← Int.cast_natCast, hnum_int]
    have hden_pos : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.den_pos
    have h1 : (q.num : ℚ) = q * (q.den : ℚ) := by
      have hq := Rat.num_div_den q
      calc (q.num : ℚ) = ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) :=
            (div_mul_cancel₀ _ hden_pos.ne').symm
        _ = q * (q.den : ℚ) := by rw [hq]
    rw [hnum_cast, h1]
    exact mul_le_mul hM (by exact_mod_cast hden_le) hden_pos.le (Nat.cast_nonneg M)
  have hnum_le : q.num.natAbs ≤ M * D := by exact_mod_cast hnum_le_rat
  have hb1 : Cslib.RAM.bitLength q.num.natAbs ≤ Cslib.RAM.bitLength M + Cslib.RAM.bitLength D :=
    (Cslib.RAM.bitLength_mono hnum_le).trans (Cslib.RAM.bitLength_mul_le M D)
  have hb2 : Cslib.RAM.bitLength q.den ≤ Cslib.RAM.bitLength D :=
    Cslib.RAM.bitLength_mono hden_le
  unfold ratBitLen
  omega

/-! ### Executable continued-fraction recovery (Schrijver, Corollary 6.3a) -/

private structure CFInv (A D a b p_prev q_prev p_curr q_curr : ℕ) : Prop where
  hA : a * p_curr + b * p_prev = A
  hD : a * q_curr + b * q_prev = D
  hunimod : (p_prev : ℤ) * q_curr - (q_prev : ℤ) * p_curr = 1 ∨
            (p_prev : ℤ) * q_curr - (q_prev : ℤ) * p_curr = -1

private theorem cfInv_step {A D a b p_prev q_prev p_curr q_curr : ℕ}
    (h : CFInv A D a b p_prev q_prev p_curr q_curr) :
    CFInv A D b (a % b) p_curr q_curr ((a / b) * p_curr + p_prev) ((a / b) * q_curr + q_prev) where
  hA := by
    have hdiv := Nat.div_add_mod a b
    have h1 : b * (a / b * p_curr + p_prev) + a % b * p_curr =
        (b * (a / b) + a % b) * p_curr + b * p_prev := by ring
    rw [h1, hdiv, h.hA]
  hD := by
    have hdiv := Nat.div_add_mod a b
    have h1 : b * (a / b * q_curr + q_prev) + a % b * q_curr =
        (b * (a / b) + a % b) * q_curr + b * q_prev := by ring
    rw [h1, hdiv, h.hD]
  hunimod := by
    rcases h.hunimod with h1 | h1
    · right; push_cast; linarith
    · left; push_cast; linarith

private theorem abs_div_sub_div_eq {a b c d : ℚ} (hb : 0 < b) (hd : 0 < d) :
    |a / b - c / d| = |d * a - b * c| / (b * d) := by
  have hsub : a / b - c / d = (d * a - b * c) / (b * d) := by
    rw [div_sub_div _ _ hb.ne' hd.ne']
    congr 1; ring
  rw [hsub, abs_div, abs_of_pos (mul_pos hb hd)]

private theorem legendre_step {A D a b p_prev q_prev p_curr q_curr B : ℕ}
    (hD_pos : 0 < D) (hB : 1 ≤ B) (hinv : CFInv A D a b p_prev q_prev p_curr q_curr)
    (hq_pos : 0 < q_prev) (hq_le : q_prev ≤ B) (hq_next : B < q_curr)
    {r : ℚ} (hr_den : r.den ≤ B)
    (hclose : |(A : ℚ) / D - r| < 1 / (2 * (B : ℚ) ^ 2)) :
    (p_prev : ℚ) / q_prev = r := by
  have hDq : (0 : ℚ) < D := Nat.cast_pos.mpr hD_pos
  have hBq : (0 : ℚ) < B := Nat.cast_pos.mpr hB
  have hqp : (0 : ℚ) < q_prev := Nat.cast_pos.mpr hq_pos
  have hry_pos : (0 : ℚ) < r.den := Nat.cast_pos.mpr r.den_pos
  set x : ℤ := r.num
  set y : ℤ := (r.den : ℤ)
  have hy_cast : (y : ℚ) = (r.den : ℚ) := by simp [y]
  have hy_pos : (0 : ℤ) < y := Int.natCast_pos.mpr r.den_pos
  have hy_le : y ≤ (B : ℤ) := Int.ofNat_le.mpr hr_den
  have hr_eq : r = (x : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
  -- Express `(x, y)` in the unimodular basis `(p_prev, q_prev), (p_curr, q_curr)`.
  set sgn : ℤ := (p_prev : ℤ) * q_curr - (q_prev : ℤ) * p_curr
  have hsgn_sq : sgn * sgn = 1 := by
    rcases hinv.hunimod with h1 | h1 <;> simp [sgn, h1]
  have hsgn_abs : |sgn| = 1 := by
    rcases hinv.hunimod with h1 | h1 <;> simp [sgn, h1]
  set u : ℤ := sgn * (x * q_curr - y * p_curr)
  set v : ℤ := sgn * (y * p_prev - x * q_prev)
  have hx_comb : u * p_prev + v * p_curr = x := by
    have h1 : (u * p_prev + v * p_curr : ℤ) = (sgn * sgn) * x := by
      simp only [u, v, sgn]; ring
    rw [h1, hsgn_sq, one_mul]
  have hy_comb : u * q_prev + v * q_curr = y := by
    have h1 : (u * q_prev + v * q_curr : ℤ) = (sgn * sgn) * y := by
      simp only [u, v, sgn]; ring
    rw [h1, hsgn_sq, one_mul]
  by_cases hv : v = 0
  · have hxy : y * p_prev = x * q_prev := by
      have h0 : sgn * v = 0 := by rw [hv, mul_zero]
      have h1 : sgn * v = (sgn * sgn) * (y * p_prev - x * q_prev) := by simp only [v]; ring
      rw [h1, hsgn_sq, one_mul] at h0
      linarith
    rw [hr_eq, div_eq_div_iff hqp.ne' hry_pos.ne']
    have hxyq : (y : ℚ) * (p_prev : ℚ) = (x : ℚ) * (q_prev : ℚ) := by exact_mod_cast hxy
    rw [hy_cast] at hxyq
    linarith
  · exfalso
    have hq_next_z : (B : ℤ) < q_curr := Int.ofNat_lt.mpr hq_next
    have hq_prev_z : (0 : ℤ) < q_prev := Int.natCast_pos.mpr hq_pos
    have hu_ne : u ≠ 0 := by
      intro hu
      rw [hu, zero_mul, zero_add] at hy_comb
      have hv_pos : 0 < v := by nlinarith
      nlinarith
    have huv_opp : (0 < u ∧ v < 0) ∨ (u < 0 ∧ 0 < v) := by
      rcases lt_or_gt_of_ne hu_ne with hu | hu <;> rcases lt_or_gt_of_ne hv with hv' | hv'
      · exfalso; nlinarith
      · exact Or.inr ⟨hu, hv'⟩
      · exact Or.inl ⟨hu, hv'⟩
      · exfalso; nlinarith
    have hA_z : (a : ℤ) * p_curr + (b : ℤ) * p_prev = A := by exact_mod_cast hinv.hA
    have hD_z : (a : ℤ) * q_curr + (b : ℤ) * q_prev = D := by exact_mod_cast hinv.hD
    have hdet_id : y * (A : ℤ) - x * (D : ℤ) = sgn * (v * (b : ℤ) - u * (a : ℤ)) := by
      rw [← hA_z, ← hD_z, ← hx_comb, ← hy_comb]; simp only [sgn]; ring
    have hprev_id : (q_prev : ℤ) * (A : ℤ) - (p_prev : ℤ) * (D : ℤ) = -sgn * (a : ℤ) := by
      rw [← hA_z, ← hD_z]; simp only [sgn]; ring
    have habs_ge : (a : ℤ) ≤ |y * (A : ℤ) - x * (D : ℤ)| := by
      rw [hdet_id, abs_mul, hsgn_abs, one_mul]
      rcases huv_opp with ⟨hu, hv'⟩ | ⟨hu, hv'⟩
      · have hvb : v * (b : ℤ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hv'.le (Int.natCast_nonneg b)
        have hua : (a : ℤ) ≤ u * (a : ℤ) :=
          le_mul_of_one_le_left (Int.natCast_nonneg a) (by omega)
        have hneg : v * (b : ℤ) - u * (a : ℤ) ≤ -(a : ℤ) := by omega
        rw [abs_of_nonpos (by omega : v * (b : ℤ) - u * (a : ℤ) ≤ 0)]
        omega
      · have hvb : 0 ≤ v * (b : ℤ) := mul_nonneg hv'.le (Int.natCast_nonneg b)
        have hua : u * (a : ℤ) ≤ -(a : ℤ) := by
          have := mul_le_mul_of_nonneg_right (show u ≤ -1 by omega) (Int.natCast_nonneg a)
          linarith
        have hpos : (a : ℤ) ≤ v * (b : ℤ) - u * (a : ℤ) := by omega
        rw [abs_of_nonneg (by omega : 0 ≤ v * (b : ℤ) - u * (a : ℤ))]
        exact hpos
    have hprev_abs : |(q_prev : ℤ) * (A : ℤ) - (p_prev : ℤ) * (D : ℤ)| = (a : ℤ) := by
      rw [hprev_id, abs_mul, abs_neg, hsgn_abs, one_mul, abs_of_nonneg (Int.natCast_nonneg a)]
    have h1_z : |(q_prev : ℤ) * (A : ℤ) - (p_prev : ℤ) * (D : ℤ)| ≤
        |y * (A : ℤ) - x * (D : ℤ)| := hprev_abs.le.trans habs_ge
    have h1_q : |(q_prev : ℚ) * (A : ℚ) - (D : ℚ) * (p_prev : ℚ)| ≤
        |(r.den : ℚ) * (A : ℚ) - (D : ℚ) * (x : ℚ)| := by
      have hcast := (Int.cast_le (R := ℚ)).mpr h1_z
      simp only [Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_natCast, hy_cast] at hcast
      rwa [mul_comm (p_prev : ℚ) D, mul_comm (x : ℚ) D] at hcast
    have hprev_err : |(A : ℚ) / D - (p_prev : ℚ) / q_prev| < 1 / (2 * (B : ℚ) * q_prev) := by
      have h2 := abs_div_sub_div_eq (a := (A : ℚ)) (b := (D : ℚ))
        (c := (p_prev : ℚ)) (d := (q_prev : ℚ)) hDq hqp
      have h3 := abs_div_sub_div_eq (a := (A : ℚ)) (b := (D : ℚ))
        (c := (x : ℚ)) (d := (r.den : ℚ)) hDq hry_pos
      rw [← hr_eq] at h3
      have h4 : |(r.den : ℚ) * (A : ℚ) - (D : ℚ) * (x : ℚ)| <
          (1 / (2 * (B : ℚ) ^ 2)) * (D * r.den) :=
        (div_lt_iff₀ (mul_pos hDq hry_pos)).mp (h3 ▸ hclose)
      have hyB : (r.den : ℚ) ≤ (B : ℚ) := Nat.cast_le.mpr hr_den
      have h5 : (1 / (2 * (B : ℚ) ^ 2)) * (D * r.den) ≤
          (1 / (2 * (B : ℚ) * q_prev)) * (D * q_prev) := by
        have hEq : (1 / (2 * (B : ℚ) * q_prev)) * (D * q_prev) =
            (1 / (2 * (B : ℚ) ^ 2)) * (D * B) := by field_simp
        rw [hEq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hyB hDq.le) (by positivity)
      rw [h2, div_lt_iff₀ (mul_pos hDq hqp)]
      exact h1_q.trans_lt (h4.trans_le h5)
    have hdiff_ge : 1 / ((B : ℚ) * q_prev) ≤ |r - (p_prev : ℚ) / q_prev| := by
      have hne_z : (q_prev : ℤ) * x - y * (p_prev : ℤ) ≠ 0 := by
        intro h0
        apply hv
        simp only [v]
        have : y * (p_prev : ℤ) - x * (q_prev : ℤ) = 0 := by linarith
        rw [this, mul_zero]
      have h1 : (1 : ℤ) ≤ |(q_prev : ℤ) * x - y * (p_prev : ℤ)| := Int.one_le_abs hne_z
      have h1q : (1 : ℚ) ≤ |(q_prev : ℚ) * (x : ℚ) - (r.den : ℚ) * (p_prev : ℚ)| := by
        have h1' : (1 : ℚ) ≤ |(q_prev : ℚ) * (x : ℚ) - (y : ℚ) * (p_prev : ℚ)| := by
          exact_mod_cast h1
        rwa [hy_cast] at h1'
      have h2 := abs_div_sub_div_eq (a := (x : ℚ)) (b := (r.den : ℚ))
        (c := (p_prev : ℚ)) (d := (q_prev : ℚ)) hry_pos hqp
      rw [← hr_eq] at h2
      have hyB : (r.den : ℚ) ≤ (B : ℚ) := Nat.cast_le.mpr hr_den
      rw [h2]
      calc 1 / ((B : ℚ) * q_prev)
          ≤ 1 / ((r.den : ℚ) * q_prev) :=
            one_div_le_one_div_of_le (mul_pos hry_pos hqp)
              (mul_le_mul_of_nonneg_right hyB hqp.le)
        _ ≤ |(q_prev : ℚ) * (x : ℚ) - (r.den : ℚ) * (p_prev : ℚ)| / ((r.den : ℚ) * q_prev) :=
            div_le_div_of_nonneg_right h1q (mul_pos hry_pos hqp).le
    have htri : |r - (p_prev : ℚ) / q_prev| ≤
        |(A : ℚ) / D - r| + |(A : ℚ) / D - (p_prev : ℚ) / q_prev| := by
      have h := abs_sub_le r ((A : ℚ) / D) ((p_prev : ℚ) / q_prev)
      rwa [abs_sub_comm r ((A : ℚ) / D)] at h
    have hlt : 1 / ((B : ℚ) * q_prev) < 1 / (2 * (B : ℚ) ^ 2) + 1 / (2 * (B : ℚ) * q_prev) :=
      hdiff_ge.trans_lt (htri.trans_lt (add_lt_add hclose hprev_err))
    have hq_le_q : (q_prev : ℚ) ≤ B := Nat.cast_le.mpr hq_le
    have hhalf : 1 / ((B : ℚ) * q_prev) =
        1 / (2 * (B : ℚ) * q_prev) + 1 / (2 * (B : ℚ) * q_prev) := by
      field_simp; ring
    have hge : 1 / (2 * (B : ℚ) ^ 2) ≤ 1 / (2 * (B : ℚ) * q_prev) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    linarith

private theorem cfRecoverLoop_correct_aux {A D B : ℕ} (hD : 0 < D) (hB : 1 ≤ B)
    {r : ℚ} (hr_den : r.den ≤ B)
    (hclose : |(A : ℚ) / D - r| < 1 / (2 * (B : ℚ) ^ 2)) :
    ∀ b a p_prev q_prev p_curr q_curr,
      CFInv A D a b p_prev q_prev p_curr q_curr →
      q_curr ≤ B →
      (q_curr = 0 → q_prev = 1) →
      (q_curr ≠ 0 → b < a) →
      let pq := evalRAM (cfRecoverLoop (K := K) B a b p_prev q_prev p_curr q_curr)
      (pq.1 : ℚ) / pq.2 = r := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro a p_prev q_prev p_curr q_curr hinv hle hinit hba
    unfold cfRecoverLoop
    by_cases hb : b = 0
    · simp only [hb, ↓reduceIte, evalRAM_pure]
      have ha_ne : a ≠ 0 := by
        intro ha
        have := hinv.hD
        rw [ha, hb] at this
        omega
      have hq_pos : 0 < q_curr := by
        have hD' := hinv.hD
        rw [hb, zero_mul, add_zero] at hD'
        by_contra h0
        have hq0 : q_curr = 0 := by omega
        rw [hq0, mul_zero] at hD'
        omega
      have hA_eq : A = a * p_curr := by have := hinv.hA; rw [hb] at this; omega
      have hD_eq : D = a * q_curr := by have := hinv.hD; rw [hb] at this; omega
      have hAD : (A : ℚ) / D = (p_curr : ℚ) / q_curr := by
        rw [hA_eq, hD_eq]
        push_cast
        have haq : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha_ne
        field_simp
      rw [← hAD]
      by_contra hne
      have hqp : (0 : ℚ) < q_curr := Nat.cast_pos.mpr hq_pos
      have hry : (0 : ℚ) < r.den := Nat.cast_pos.mpr r.den_pos
      have hr_eq : r = (r.num : ℚ) / r.den := (Rat.num_div_den r).symm
      have hnum_ne : (r.den : ℤ) * p_curr - (q_curr : ℤ) * r.num ≠ 0 := by
        intro h0
        apply hne
        rw [hAD, hr_eq, div_eq_div_iff hqp.ne' hry.ne']
        have h0q : (r.den : ℚ) * p_curr - (q_curr : ℚ) * r.num = 0 := by exact_mod_cast h0
        linarith
      have h1 : (1 : ℚ) ≤ |(r.den : ℚ) * p_curr - (q_curr : ℚ) * r.num| := by
        exact_mod_cast Int.one_le_abs hnum_ne
      have hdiff := abs_div_sub_div_eq (a := (p_curr : ℚ)) (b := (q_curr : ℚ))
        (c := (r.num : ℚ)) (d := (r.den : ℚ)) hqp hry
      rw [← hAD, ← hr_eq] at hdiff
      have hprod_le : (q_curr : ℚ) * r.den ≤ (B : ℚ) ^ 2 := by
        have h1' : (q_curr : ℚ) ≤ B := Nat.cast_le.mpr hle
        have h2' : (r.den : ℚ) ≤ B := Nat.cast_le.mpr hr_den
        nlinarith
      have hge : 1 / (B : ℚ) ^ 2 ≤ |(A : ℚ) / D - r| := by
        rw [hdiff]
        calc 1 / (B : ℚ) ^ 2
            ≤ 1 / ((q_curr : ℚ) * r.den) :=
              one_div_le_one_div_of_le (mul_pos hqp hry) hprod_le
          _ ≤ |(r.den : ℚ) * p_curr - (q_curr : ℚ) * r.num| / ((q_curr : ℚ) * r.den) :=
              div_le_div_of_nonneg_right h1 (mul_pos hqp hry).le
      have hBq : (0 : ℚ) < B := Nat.cast_pos.mpr hB
      have : 1 / (2 * (B : ℚ) ^ 2) < 1 / (B : ℚ) ^ 2 := by
        apply one_div_lt_one_div_of_lt (by positivity)
        nlinarith
      linarith
    · simp only [hb, ↓reduceIte, evalRAM_bind, evalRAM_doDivModNat]
      set q_next := a / b * q_curr + q_prev
      set p_next := a / b * p_curr + p_prev
      have hinv' := cfInv_step hinv
      have hrem : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
      by_cases hgt : B < q_next
      · simp only [hgt, ↓reduceIte, evalRAM_pure]
        have hq_pos : 0 < q_curr := by
          by_contra h0
          have hq0 : q_curr = 0 := by omega
          have hqp1 : q_prev = 1 := hinit hq0
          have : q_next = 1 := by simp [q_next, hq0, hqp1]
          omega
        exact legendre_step hD hB hinv' hq_pos hle hgt hr_den hclose
      · simp only [hgt, ↓reduceIte, hrem, ↓reduceIte]
        have hq_next_pos : 0 < q_next := by
          by_cases hq0 : q_curr = 0
          · have hqp1 : q_prev = 1 := hinit hq0
            simp [q_next, hq0, hqp1]
          · have hba' : b < a := hba hq0
            have hdiv_pos : 0 < a / b := Nat.div_pos hba'.le (Nat.pos_of_ne_zero hb)
            have : 0 < a / b * q_curr := Nat.mul_pos hdiv_pos (Nat.pos_of_ne_zero hq0)
            omega
        exact ih (a % b) hrem b p_curr q_curr p_next q_next hinv' (Nat.le_of_not_lt hgt)
          (fun h0 => by omega) (fun _ => hrem)

/-- **Legendre / Schrijver continued-fraction rational recovery**: if `r` has denominator at
most `B ≥ 1` and `|α - r| < 1 / (2 B^2)` with `α ≥ 0`, then `cfRecoverProg α B` returns `r`. -/
theorem evalRAM_cfRecoverProg_eq {α r : ℚ} {B : ℕ} (hα : 0 ≤ α)
    (hB : 1 ≤ B) (hr_den : r.den ≤ B) (hclose : |α - r| < 1 / (2 * (B : ℚ) ^ 2)) :
    evalRAM (cfRecoverProg (K := K) α B) = r := by
  unfold cfRecoverProg
  simp only [evalRAM_bind, evalRAM_doDivQ]
  have hα_eq : α = (α.num.natAbs : ℚ) / α.den := by
    have hnum0 : 0 ≤ α.num := Rat.num_nonneg.mpr hα
    have hnum_int : (α.num.natAbs : ℤ) = α.num := Int.natAbs_of_nonneg hnum0
    have hcast : (α.num.natAbs : ℚ) = (α.num : ℚ) := by
      rw [← Int.cast_natCast, hnum_int]
    rw [hcast, Rat.num_div_den]
  rw [hα_eq] at hclose
  have hinv0 : CFInv α.num.natAbs α.den α.num.natAbs α.den 0 1 1 0 :=
    ⟨by ring, by ring, Or.inr (by norm_num)⟩
  exact cfRecoverLoop_correct_aux (K := K) α.den_pos hB hr_den hclose
    α.den α.num.natAbs 0 1 1 0 hinv0 (Nat.zero_le B) (fun _ => rfl) (fun h => (h rfl).elim)

private theorem fieldOps_cfRecoverLoop (B : ℕ) :
    ∀ b a p_prev q_prev p_curr q_curr,
      fieldOps (cfRecoverLoop (K := K) B a b p_prev q_prev p_curr q_curr) = 0 := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro a p_prev q_prev p_curr q_curr
    unfold cfRecoverLoop
    by_cases hb : b = 0
    · simp [hb]
    · simp only [hb, ↓reduceIte, fieldOps_bind, fieldOps_doDivModNat, evalRAM_doDivModNat,
        zero_add]
      split_ifs with hgt hlt
      · rfl
      · exact ih (a % b) hlt b p_curr q_curr _ _
      · rfl

/-- `cfRecoverProg` performs zero field operations in `K`. -/
@[simp] theorem fieldOps_cfRecoverProg (α : ℚ) (B : ℕ) :
    fieldOps (cfRecoverProg (K := K) α B) = 0 := by
  simp [cfRecoverProg, fieldOps_cfRecoverLoop]

private theorem ratOps_cfRecoverLoop_le (B : ℕ) :
    ∀ b a p_prev q_prev p_curr q_curr,
      ratOps (cfRecoverLoop (K := K) B a b p_prev q_prev p_curr q_curr) ≤
        2 * Cslib.RAM.bitLength b + 1 := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro a p_prev q_prev p_curr q_curr
    unfold cfRecoverLoop
    by_cases hb : b = 0
    · simp [hb]
    · simp only [hb, ↓reduceIte, ratOps_bind, ratOps_doDivModNat, evalRAM_doDivModNat]
      have hr_lt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
      by_cases hgt : B < a / b * q_curr + q_prev
      · simp only [hgt, ↓reduceIte, ratOps_pure, add_zero]
        omega
      · simp only [hgt, ↓reduceIte, hr_lt, ↓reduceIte]
        set r := a % b
        by_cases hr0 : r = 0
        · unfold cfRecoverLoop
          simp only [hr0, ↓reduceIte, ratOps_pure, add_zero]
          omega
        · unfold cfRecoverLoop
          simp only [hr0, ↓reduceIte, ratOps_bind, ratOps_doDivModNat, evalRAM_doDivModNat]
          have hr'_lt : b % r < r := Nat.mod_lt b (Nat.pos_of_ne_zero hr0)
          by_cases hgt2 : B < b / r * (a / b * q_curr + q_prev) + q_curr
          · simp only [hgt2, ↓reduceIte, ratOps_pure, add_zero]
            have hbl : 1 ≤ Cslib.RAM.bitLength b := by
              have h0 := Cslib.RAM.bitLength_mono (Nat.zero_le b)
              rw [Cslib.RAM.bitLength_zero] at h0
              exact h0
            omega
          · simp only [hgt2, ↓reduceIte, hr'_lt, ↓reduceIte]
            set r' := b % r
            have h2r' : 2 * r' < b := by
              have hdiv : b / r ≥ 1 := Nat.div_pos hr_lt.le (Nat.pos_of_ne_zero hr0)
              have hEq := Nat.div_add_mod b r
              have : r * (b / r) ≥ r := Nat.le_mul_of_pos_right r hdiv
              omega
            have hbl_lt : Cslib.RAM.bitLength r' + 1 ≤ Cslib.RAM.bitLength b := by
              set k := Cslib.RAM.bitLength b
              have hk0 : k ≠ 0 := by
                have h0 := Cslib.RAM.bitLength_mono (Nat.zero_le b)
                rw [Cslib.RAM.bitLength_zero] at h0
                omega
              have hb_lt : b < 2 ^ k := (Cslib.RAM.bitLength_le_iff hk0).mp le_rfl
              by_cases hk1 : k = 1
              · rw [hk1] at hb_lt
                omega
              · have hk_pred : k - 1 ≠ 0 := by omega
                have hr'_bound : r' < 2 ^ (k - 1) := by
                  have hpow : 2 * 2 ^ (k - 1) = 2 ^ k := by
                    rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
                  omega
                have hle' := (Cslib.RAM.bitLength_le_iff hk_pred).mpr hr'_bound
                omega
            have hrec := ih r' (hr'_lt.trans hr_lt) r
              (a / b * p_curr + p_prev) (a / b * q_curr + q_prev)
              (b / r * (a / b * p_curr + p_prev) + p_curr)
              (b / r * (a / b * q_curr + q_prev) + q_curr)
            omega

/-- `cfRecoverProg` performs at most `2 * Cslib.RAM.bitLength α.den + 2` rational operations. -/
theorem ratOps_cfRecoverProg_le (α : ℚ) (B : ℕ) :
    ratOps (cfRecoverProg (K := K) α B) ≤ 2 * Cslib.RAM.bitLength α.den + 2 := by
  simp only [cfRecoverProg, ratOps_bind, ratOps_doDivQ]
  have h := ratOps_cfRecoverLoop_le (K := K) B α.den α.num.natAbs 0 1 1 0
  omega

end Ops

end Papers.arxiv_2608_13972
