module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Acharya, Auguste H. Gezalyan, David
   M. Mount, "Classifiers in High Dimensional Hilbert Metrics", arXiv:2601.13410,
   https://arxiv.org/abs/2601.13410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2601_13410.EllipsoidAnalysis
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
import CslibFrontier.Tactic.OptionMatch
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Polynomial-Time Linear Programming Feasibility (`LP ∈ P`) and Rational LP Solving

Certifies multi-tape Turing machine polynomial-time computability (`ComputableInPolyTime`) for the
fixed-point integer ellipsoid decider `lpFeasible` of `Papers.arxiv_2601_13410.EllipsoidLoewner`,
establishing unconditionally under standard Lean axioms that rational linear-programming feasibility
lies in `P` (`lpFeasibility_mem_P`).

Using self-reducibility (adding a basic-solution bounding box `|x_j| ≤ 2^solExp`, tightening active
constraints via `lpFeasible`, and solving the resulting equality system via exact Bareiss–Jordan
elimination `Cslib.LinearAlgebra.ratSolve`), this module also constructs a polynomial-time rational
LP solver `lpSolve` with exact soundness and completeness (`lpSolve_spec`).

## Main definitions

* `Papers.arxiv_2601_13410.encEllipParams`, `Papers.arxiv_2601_13410.encEllipState`:
  multi-tape binary encodings for ellipsoid parameters and states.
* `Papers.arxiv_2601_13410.boxConstraints`, `Papers.arxiv_2601_13410.tightenStep`,
  `Papers.arxiv_2601_13410.lpSolve`: self-reducible polynomial-time rational LP solver.

## Main results

* `Papers.arxiv_2601_13410.computableInPolyTime_lpFeasible`:
  `ComputableInPolyTime lpFeasible LPFeasibility.encSystem encBool`.
* `Papers.arxiv_2601_13410.lpFeasibility_mem_P`:
  `LPFeasibility ∈ Cslib.Complexity.P LPFeasibility.encSystem`.
* `Papers.arxiv_2601_13410.computableInPolyTime_lpSolve`:
  `ComputableInPolyTime lpSolve LPFeasibility.encSystem (encOption (encList encRat))`.
* `Papers.arxiv_2601_13410.lpSolve_spec`: exact soundness and completeness of `lpSolve`.
-/

public section

namespace Papers.arxiv_2601_13410

open Cslib Cslib.Complexity Cslib.LinearAlgebra Finset Matrix
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Mathlib.Tactic.Matrix

/-! ### Part 1: Encodings and Polynomial-Time Certification of `lpFeasible` (`LP ∈ P`) -/

/-- Structured unary encoding of `EllipParams`. -/
enc_structure encEllipParams : EllipParams where
  numVars : encUnary,
  sizeScale : encUnary,
  solExp : encUnary,
  radExp : encUnary,
  numIters : encUnary,
  precBits : encUnary,
  sqrtBits : encUnary

/-- Multi-tape binary encoding of `EllipState`. -/
abbrev encEllipState : EllipState ↪ List Bool :=
  encPair encBool (encPair (encList encIntBin) (encList (encList encIntBin)))

section PolyTimeEllipsoid

attribute [local irreducible] encRat encIntBin encNat encEllipParams encLinearInequality
  LinearSystemInput.enc LinearSolveResult.enc RatTable.enc

@[local fun_prop]
private theorem listDotProduct_poly {α : Type} {input : α ↪ List Bool} {n : α → ℕ}
    {l w : α → List ℤ} (hn : ComputableInPolyTime n input encUnary)
    (hl : ComputableInPolyTime l input (encList encIntBin))
    (hw : ComputableInPolyTime w input (encList encIntBin)) :
    ComputableInPolyTime (fun a => ListMatrix.dotProduct (n a) (l a) (w a)) input encIntBin :=
  listDotProduct.comp (hn.prod (hl.prod hw))

@[local fun_prop]
private theorem two_pow_int_poly {α : Type} {input : α ↪ List Bool} {k : α → ℕ}
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a => ((2 ^ k a : ℕ) : ℤ)) input encIntBin :=
  (intBin_natCast.comp binary_two_pow).comp hk

@[local fun_prop]
private theorem unary_max_poly {α : Type} {input : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a => max (f a) (g a)) input encUnary :=
  unary_max.comp (hf.prod hg)

@[local fun_prop]
private theorem intBin_natAbs_size_poly {α : Type} {input : α ↪ List Bool} {z : α → ℤ}
    (hz : ComputableInPolyTime z input encIntBin) :
    ComputableInPolyTime (fun a => (z a).natAbs.size) input encUnary :=
  (binary_size.comp intBin_natAbs).comp hz

@[local fun_prop]
private theorem intBin_natCast_poly {α : Type} {input : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n input encNat) :
    ComputableInPolyTime (fun a => (n a : ℤ)) input encIntBin :=
  intBin_natCast.comp hn

@[local fun_prop]
private theorem intBin_natCast_unary_poly {α : Type} {input : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun a => (n a : ℤ)) input encIntBin :=
  intBin_natCast_unary.comp hn

@[local fun_prop]
private theorem intBin_toNat_poly {α : Type} {input : α ↪ List Bool} {z : α → ℤ}
    (hz : ComputableInPolyTime z input encIntBin) :
    ComputableInPolyTime (fun a => (z a).toNat) input encNat :=
  intBin_toNat.comp hz

@[local fun_prop]
private theorem binary_two_pow_poly {α : Type} {input : α ↪ List Bool} {k : α → ℕ}
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a => 2 ^ k a) input encNat :=
  binary_two_pow.comp hk

@[local fun_prop]
private theorem intBin_lt_poly {α : Type} {input : α ↪ List Bool} {f g : α → ℤ}
    (hf : ComputableInPolyTime f input encIntBin)
    (hg : ComputableInPolyTime g input encIntBin) :
    ComputableInPolyTime (fun a => decide (f a < g a)) input encBool :=
  intBin_lt.comp (hf.prod hg)

@[local fun_prop]
private theorem intBin_le_poly {α : Type} {input : α ↪ List Bool} {f g : α → ℤ}
    (hf : ComputableInPolyTime f input encIntBin)
    (hg : ComputableInPolyTime g input encIntBin) :
    ComputableInPolyTime (fun a => decide (f a ≤ g a)) input encBool :=
  intBin_le.comp (hf.prod hg)

@[local fun_prop]
private theorem intBin_neg_poly {α : Type} {input : α ↪ List Bool} {f : α → ℤ}
    (hf : ComputableInPolyTime f input encIntBin) :
    ComputableInPolyTime (fun a => -(f a)) input encIntBin :=
  intBin_neg.comp hf

/-- Helper: every coefficient list in `C` has length at most `(LPFeasibility.encSystem C).length`.
-/
private theorem coeffs_length_le_encSystem (C : List LinearInequality) {c : LinearInequality}
    (hc : c ∈ C) : c.coeffs.length ≤ (LPFeasibility.encSystem C).length :=
  (length_le_length_encList _ _).trans
    ((encLinearInequality_coeffs_length_le c).trans (length_le_encList_of_mem _ hc))

/-- Helper: `lpNumVars` is computable in polynomial time. -/
@[local fun_prop]
private theorem computableInPolyTime_lpNumVars :
    ComputableInPolyTime lpNumVars LPFeasibility.encSystem encUnary := by
  have hfold : ComputableInPolyTime
      (fun C : List LinearInequality => C.foldl (fun acc c => max acc c.coeffs.length) 0)
      LPFeasibility.encSystem encUnary := by
    refine (foldl_spec (encA := encLinearInequality) (encB := encUnary)
      (list := fun C : List LinearInequality => C) (init := fun _ => 0)
      (step := fun acc c => max acc c.coeffs.length)
      id' (const 0) (by fun_prop)
      (fun C _ acc => acc ≤ (LPFeasibility.encSystem C).length)
      (fun _ => Nat.zero_le _)
      (fun C consumed state value hpre hinv => by
        exact max_le hinv (coeffs_length_le_encSystem C (hpre.subset (by simp))))
      (size := fun C => (LPFeasibility.encSystem C).length)
      PolyBounded.self
      (fun _ _ state _ hinv => by simpa only [encUnary_apply, List.length_replicate] using hinv)).1
  have : lpNumVars = fun C => max (C.foldl (fun acc c => max acc c.coeffs.length) 0) 2 := rfl
  rw [this]
  exact unary_max_poly hfold (const 2)

/-- Helper: maximum integer bit-size in a list of integers is computable in polynomial time. -/
private theorem computableInPolyTime_listMaxSize :
    ComputableInPolyTime (fun l : List ℤ => l.foldl (fun a z => max a z.natAbs.size) 0)
      (encList encIntBin) encUnary := by
  refine (foldl_spec (encA := encIntBin) (encB := encUnary)
    (list := fun l : List ℤ => l) (init := fun _ => 0)
    (step := fun a z => max a z.natAbs.size)
    id' (const 0) (by fun_prop)
    (fun l _ acc => acc ≤ (encList encIntBin l).length)
    (fun _ => Nat.zero_le _)
    (fun l consumed state value hpre hinv => by
      have h1 : value.natAbs.size ≤ (encIntBin value).length := by
        rw [length_encIntBin]; omega
      exact max_le hinv (h1.trans (length_le_encList_of_mem _ (hpre.subset (by simp)))))
    (size := fun l => (encList encIntBin l).length)
    PolyBounded.self
    (fun _ _ state _ hinv => by simpa only [encUnary_apply, List.length_replicate] using hinv)).1

/-- Helper: `l.foldl (fun a z => max a z.natAbs.size) 0 ≤ (encList encIntBin l).length`. -/
private theorem listMaxSize_le_length (l : List ℤ) :
    l.foldl (fun a z => max a z.natAbs.size) 0 ≤ (encList encIntBin l).length := by
  have hfold : ∀ (xs : List ℤ) (init : ℕ),
      (∀ z ∈ xs, z.natAbs.size ≤ (encList encIntBin l).length) →
      init ≤ (encList encIntBin l).length →
      xs.foldl (fun a z => max a z.natAbs.size) init ≤ (encList encIntBin l).length := by
    intro xs
    induction xs with
    | nil => intro init _ hi; exact hi
    | cons z zs ih =>
      intro init hzs hi
      exact ih (max init z.natAbs.size)
        (fun w hw => hzs w (List.mem_cons_of_mem _ hw))
        (max_le hi (hzs z List.mem_cons_self))
  refine hfold l 0 (fun z hz => ?_) (Nat.zero_le _)
  have h1 : z.natAbs.size ≤ (encIntBin z).length := by rw [length_encIntBin]; omega
  exact h1.trans (length_le_encList_of_mem _ hz)

/-- Helper: `lpCoeffBits` is computable in polynomial time. -/
@[local fun_prop]
private theorem computableInPolyTime_lpCoeffBits :
    ComputableInPolyTime lpCoeffBits LPFeasibility.encSystem encUnary := by
  have hstep : ComputableInPolyTime
      (fun p : ℕ × LinearInequality =>
        max p.1 (max p.2.bound.natAbs.size
          (p.2.coeffs.foldl (fun a z => max a z.natAbs.size) 0)))
      (encPair encUnary encLinearInequality) encUnary := by
    have hcoeff : ComputableInPolyTime
        (fun p : ℕ × LinearInequality =>
          p.2.coeffs.foldl (fun a z => max a z.natAbs.size) 0)
        (encPair encUnary encLinearInequality) encUnary :=
      computableInPolyTime_listMaxSize.comp (by fun_prop)
    exact unary_max_poly (by fun_prop) (unary_max_poly (by fun_prop) hcoeff)
  refine (foldl_spec (encA := encLinearInequality) (encB := encUnary)
    (list := fun C : List LinearInequality => C) (init := fun _ => 1)
    (step := fun acc c =>
      max acc (max c.bound.natAbs.size (c.coeffs.foldl (fun a z => max a z.natAbs.size) 0)))
    id' (const 1) hstep
    (fun C _ acc => acc ≤ (LPFeasibility.encSystem C).length + 1)
    (fun _ => by omega)
    (fun C consumed state value hpre hinv => by
      have hmem : value ∈ C := hpre.subset (by simp)
      have hb : value.bound.natAbs.size ≤ (LPFeasibility.encSystem C).length + 1 := by
        have h1 : value.bound.natAbs.size ≤ (encIntBin value.bound).length := by
          rw [length_encIntBin]; omega
        have h2 := h1.trans ((encLinearInequality_bound_length_le value).trans
          (length_le_encList_of_mem _ hmem))
        change value.bound.natAbs.size ≤ (encList encLinearInequality C).length + 1
        omega
      have hc : value.coeffs.foldl (fun a z => max a z.natAbs.size) 0 ≤
          (LPFeasibility.encSystem C).length + 1 := by
        have h1 := (listMaxSize_le_length value.coeffs).trans
          ((encLinearInequality_coeffs_length_le value).trans (length_le_encList_of_mem _ hmem))
        change value.coeffs.foldl (fun a z => max a z.natAbs.size) 0 ≤
          (encList encLinearInequality C).length + 1
        omega
      exact max_le hinv (max_le hb hc))
    (size := fun C => (LPFeasibility.encSystem C).length + 1)
    (PolyBounded.self.add (.const 1))
    (fun _ _ state _ hinv => by simpa only [encUnary_apply, List.length_replicate] using hinv)).1

/-- Helper: `ellipParamsOf` is computable in polynomial time. -/
@[local fun_prop]
private theorem computableInPolyTime_ellipParamsOf :
    ComputableInPolyTime ellipParamsOf LPFeasibility.encSystem encEllipParams := by
  have hrew : ellipParamsOf = fun C =>
      let n := lpNumVars C
      let L0 := C.length + n + lpCoeffBits C
      let E := 20 * (L0 + 2) ^ 2
      let rExp := E + L0 + 2
      let N := 3 * n * (n + 1) * (2 * E + 4 * L0 + 6) + 1
      let p := 2 * N + 5 * n + 14
      let rSqrt := p + N + 2 * rExp + L0 + n + 12
      ⟨n, L0, E, rExp, N, p, rSqrt⟩ := funext ellipParamsOf_eq_mk
  rw [hrew]
  have hn : ComputableInPolyTime lpNumVars LPFeasibility.encSystem encUnary :=
    computableInPolyTime_lpNumVars
  have hb : ComputableInPolyTime lpCoeffBits LPFeasibility.encSystem encUnary :=
    computableInPolyTime_lpCoeffBits
  have hL0 : ComputableInPolyTime (fun C => C.length + lpNumVars C + lpCoeffBits C)
      LPFeasibility.encSystem encUnary := by fun_prop
  have hE : ComputableInPolyTime
      (fun C => 20 * (C.length + lpNumVars C + lpCoeffBits C + 2) ^ 2)
      LPFeasibility.encSystem encUnary := by
    have hsq : ComputableInPolyTime
        (fun C => (C.length + lpNumVars C + lpCoeffBits C + 2) ^ 2)
        LPFeasibility.encSystem encUnary := (unary_pow 2).comp (by fun_prop)
    exact unary_mul' (const 20) hsq
  have hrExp : ComputableInPolyTime
      (fun C => 20 * (C.length + lpNumVars C + lpCoeffBits C + 2) ^ 2 +
        (C.length + lpNumVars C + lpCoeffBits C) + 2)
      LPFeasibility.encSystem encUnary := by fun_prop
  have hN : ComputableInPolyTime
      (fun C => 3 * lpNumVars C * (lpNumVars C + 1) *
        (2 * (20 * (C.length + lpNumVars C + lpCoeffBits C + 2) ^ 2) +
          4 * (C.length + lpNumVars C + lpCoeffBits C) + 6) + 1)
      LPFeasibility.encSystem encUnary := by fun_prop
  have hp : ComputableInPolyTime
      (fun C => 2 * (3 * lpNumVars C * (lpNumVars C + 1) *
        (2 * (20 * (C.length + lpNumVars C + lpCoeffBits C + 2) ^ 2) +
          4 * (C.length + lpNumVars C + lpCoeffBits C) + 6) + 1) +
        5 * lpNumVars C + 14)
      LPFeasibility.encSystem encUnary := by fun_prop
  have hrSqrt : ComputableInPolyTime
      (fun C => (2 * (3 * lpNumVars C * (lpNumVars C + 1) *
        (2 * (20 * (C.length + lpNumVars C + lpCoeffBits C + 2) ^ 2) +
          4 * (C.length + lpNumVars C + lpCoeffBits C) + 6) + 1) +
        5 * lpNumVars C + 14) +
        (3 * lpNumVars C * (lpNumVars C + 1) *
        (2 * (20 * (C.length + lpNumVars C + lpCoeffBits C + 2) ^ 2) +
          4 * (C.length + lpNumVars C + lpCoeffBits C) + 6) + 1) +
        2 * (20 * (C.length + lpNumVars C + lpCoeffBits C + 2) ^ 2 +
          (C.length + lpNumVars C + lpCoeffBits C) + 2) +
        (C.length + lpNumVars C + lpCoeffBits C) + lpNumVars C + 12)
      LPFeasibility.encSystem encUnary := by fun_prop
  exact encEllipParams_mk_polyTime hn hL0 hE hrExp hN hp hrSqrt

attribute [local irreducible] ellipParamsOf

/-- Helper: `unitIntVec` is computable in polynomial time. -/
@[local fun_prop]
private theorem computableInPolyTime_unitIntVec :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℤ => unitIntVec p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary encIntBin)) (encList encIntBin) := by
  have hrew : (fun p : ℕ × ℕ × ℤ => unitIntVec p.1 p.2.1 p.2.2) =
      fun p => (List.range p.1).map fun k => if (k == p.2.1) then p.2.2 else 0 := by
    funext p
    exact unitIntVec_eq_map_beq p.1 p.2.1 p.2.2
  rw [hrew]
  exact mapWithInput (unary_range' (by fun_prop))
    ((unary_beq (by fun_prop) (by fun_prop)).ite (by fun_prop) (const 0))

attribute [local irreducible] unitIntVec

/-- Helper: `ellipSepOracle` is computable in polynomial time. -/
@[local fun_prop]
private theorem computableInPolyTime_ellipSepOracle :
    ComputableInPolyTime
      (fun p : (List LinearInequality × EllipParams) × List ℤ =>
        ellipSepOracle p.1.1 p.1.2 p.2)
      (encPair (encPair LPFeasibility.encSystem encEllipParams) (encList encIntBin))
      (encOption (encList encIntBin)) := by
  have hrew : (fun p : (List LinearInequality × EllipParams) × List ℤ =>
        ellipSepOracle p.1.1 p.1.2 p.2) =
      fun p =>
        let C := p.1.1
        let P := p.1.2
        let u := p.2
        let powP : ℤ := (2 ^ P.precBits : ℕ)
        let boxLim : ℤ := (((2 ^ P.solExp : ℕ) : ℤ) + 1) * powP
        match (List.range P.numVars).find? (fun j => decide (boxLim < u.getD j 0)) with
        | some j => some (unitIntVec P.numVars j 1)
        | none =>
          match (List.range P.numVars).find? (fun j => decide (boxLim < -(u.getD j 0))) with
          | some j => some (unitIntVec P.numVars j (-1))
          | none =>
            let powR : ℤ := (2 ^ P.radExp : ℕ)
            match C.find? (fun c =>
                decide ((powR * c.bound + 1) * powP <
                  powR * ListMatrix.dotProduct P.numVars c.coeffs u)) with
            | some c => some ((List.range P.numVars).map fun j => c.coeffs.getD j 0)
            | none => none := funext fun p => ellipSepOracle_eq_find p.1.1 p.1.2 p.2
  rw [hrew]
  option_match_to_elim
  refine optionElimWithInput
    (findWithInput (unary_range' (by fun_prop)) (by fun_prop))
    (optionElimWithInput
      (findWithInput (unary_range' (by fun_prop)) (by fun_prop))
      (optionElimWithInput
        (findWithInput (by fun_prop) (by fun_prop))
        (const none)
        ((optionSome (encList encIntBin)).comp
          (mapWithInput (unary_range' (by fun_prop)) (by fun_prop))))
      ((optionSome (encList encIntBin)).comp (computableInPolyTime_unitIntVec.comp
        ((by fun_prop :
            ComputableInPolyTime
              (fun p : ((List LinearInequality × EllipParams) × List ℤ) × ℕ => p.1.1.2.numVars)
              (encPair
                (encPair (encPair LPFeasibility.encSystem encEllipParams) (encList encIntBin))
                encUnary) encUnary).prod
          ((by fun_prop :
              ComputableInPolyTime
                (fun p : ((List LinearInequality × EllipParams) × List ℤ) × ℕ => p.2)
                (encPair
                  (encPair (encPair LPFeasibility.encSystem encEllipParams) (encList encIntBin))
                  encUnary) encUnary).prod (const (-1 : ℤ)))))))
    ((optionSome (encList encIntBin)).comp (computableInPolyTime_unitIntVec.comp
      ((by fun_prop :
          ComputableInPolyTime
            (fun p : ((List LinearInequality × EllipParams) × List ℤ) × ℕ => p.1.1.2.numVars)
            (encPair
              (encPair (encPair LPFeasibility.encSystem encEllipParams) (encList encIntBin))
              encUnary) encUnary).prod
        ((by fun_prop :
            ComputableInPolyTime
              (fun p : ((List LinearInequality × EllipParams) × List ℤ) × ℕ => p.2)
              (encPair
                (encPair (encPair LPFeasibility.encSystem encEllipParams) (encList encIntBin))
                encUnary) encUnary).prod (const (1 : ℤ))))))

/-- Helper: `ellipInit` is computable in polynomial time. -/
@[local fun_prop]
private theorem computableInPolyTime_ellipInit :
    ComputableInPolyTime ellipInit encEllipParams encEllipState := by
  have hrew : ellipInit = fun P : EllipParams =>
      (false, (List.range P.numVars).map (fun _ => (0 : ℤ)),
        (List.range P.numVars).map fun i =>
          (List.range P.numVars).map fun j =>
            if (i == j) then ((2 ^ (P.precBits + 2 * P.radExp) : ℕ) : ℤ) else 0) :=
    funext ellipInit_eq_triple
  rw [hrew]
  refine (const false).prod ((mapWithInput (unary_range' (by fun_prop)) (const (0 : ℤ))).prod ?_)
  exact mapWithInput (unary_range' (by fun_prop))
    (mapWithInput (unary_range' (by fun_prop))
      ((unary_beq (by fun_prop) (by fun_prop)).ite (by fun_prop) (const (0 : ℤ))))

attribute [local irreducible] ellipSepOracle ellipInit

private def ellipCutV (n : ℕ) (S : List (List ℤ)) (a : List ℤ) : List ℤ :=
  (List.range n).map fun i => ListMatrix.dotProduct n (S.getD i []) a

private def ellipCutU (P : EllipParams) (u v : List ℤ) (s : ℕ) : List ℤ :=
  (List.range P.numVars).map fun i =>
    u.getD i 0 -
      (v.getD i 0 * ((2 ^ (P.precBits + P.sqrtBits) : ℕ) : ℤ)) /
        (((P.numVars + 1 : ℕ) : ℤ) * (s : ℤ))

private def ellipCutS (n : ℕ) (S : List (List ℤ)) (v : List ℤ) (q : ℤ) : List (List ℤ) :=
  let nZ : ℤ := (n : ℤ)
  let numM : ℤ := (16 * nZ * (nZ + 1) + 3) * (nZ * nZ)
  let denM : ℤ := 16 * nZ * (nZ + 1) * (nZ * nZ - 1)
  let sDen : ℤ := denM * (nZ + 1) * q
  (List.range n).map fun i =>
    let row := S.getD i []
    let vi := v.getD i 0
    (List.range n).map fun j =>
      (numM * ((nZ + 1) * q * row.getD j 0 - 2 * vi * v.getD j 0)) / sDen

private def ellipCutStep (P : EllipParams) (st : EllipState) (a : List ℤ) : EllipState :=
  let v := ellipCutV P.numVars st.2.2 a
  let q := ListMatrix.dotProduct P.numVars a v
  if decide (q ≤ 0) then st
  else
    let s := Nat.sqrt (q.toNat * 2 ^ (P.precBits + 2 * P.sqrtBits))
    if decide (s = 0) then st
    else (false, ellipCutU P st.2.1 v s, ellipCutS P.numVars st.2.2 v q)

private theorem ellipStep_eq_cut (C : List LinearInequality) (P : EllipParams) (st : EllipState) :
    ellipStep C P st =
      if st.1 then st
      else (ellipSepOracle C P st.2.1).elim (true, st.2.1, st.2.2) (ellipCutStep P st) := by
  by_cases h1 : st.1 = true
  · rw [ellipStep_of_found C P h1, ite_eq_left_iff.mpr fun h => (h h1).elim]
  · have h1F : st.1 = false := Bool.eq_false_iff.mpr h1
    rw [ellipStep_of_not_found C P h1F, ite_eq_right_iff.mpr fun h => (h1 h).elim]
    cases h : ellipSepOracle C P st.2.1 <;>
      simp [h, ellipCutStep, ellipCutV, ellipCutU, ellipCutS]

@[local fun_prop]
private theorem computableInPolyTime_ellipCutV :
    ComputableInPolyTime (fun p : ℕ × List (List ℤ) × List ℤ => ellipCutV p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList (encList encIntBin)) (encList encIntBin)))
      (encList encIntBin) := by
  unfold ellipCutV
  exact mapWithInput (unary_range' (by fun_prop)) (by fun_prop)

attribute [local irreducible] ellipCutV

@[local fun_prop]
private theorem computableInPolyTime_ellipCutU :
    ComputableInPolyTime
      (fun p : EllipParams × List ℤ × List ℤ × ℕ => ellipCutU p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encEllipParams (encPair (encList encIntBin) (encPair (encList encIntBin) encNat)))
      (encList encIntBin) := by
  unfold ellipCutU
  set enc0 := encPair encEllipParams
    (encPair (encList encIntBin) (encPair (encList encIntBin) encNat))
  set enc1 := encPair enc0 encUnary
  refine mapWithInput (unary_range' (by fun_prop)) ?_
  have hu : ComputableInPolyTime
      (fun y : (EllipParams × List ℤ × List ℤ × ℕ) × ℕ => y.1.2.1.getD y.2 0) enc1 encIntBin := by
    fun_prop
  have hv : ComputableInPolyTime
      (fun y : (EllipParams × List ℤ × List ℤ × ℕ) × ℕ => y.1.2.2.1.getD y.2 0)
      enc1 encIntBin := by fun_prop
  have hpow : ComputableInPolyTime
      (fun y : (EllipParams × List ℤ × List ℤ × ℕ) × ℕ =>
        ((2 ^ (y.1.1.precBits + y.1.1.sqrtBits) : ℕ) : ℤ)) enc1 encIntBin :=
    two_pow_int_poly (by fun_prop)
  have hn1 : ComputableInPolyTime
      (fun y : (EllipParams × List ℤ × List ℤ × ℕ) × ℕ => ((y.1.1.numVars + 1 : ℕ) : ℤ))
      enc1 encIntBin :=
    intBin_natCast_unary_poly (by fun_prop)
  have hs : ComputableInPolyTime
      (fun y : (EllipParams × List ℤ × List ℤ × ℕ) × ℕ => (y.1.2.2.2 : ℤ)) enc1 encIntBin :=
    intBin_natCast_poly (by fun_prop)
  exact intBin_sub' hu (intBin_div' (intBin_mul' hv hpow) (intBin_mul' hn1 hs))

attribute [local irreducible] ellipCutU

@[local fun_prop]
private theorem computableInPolyTime_ellipCutS :
    ComputableInPolyTime
      (fun p : ℕ × List (List ℤ) × List ℤ × ℤ => ellipCutS p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary
        (encPair (encList (encList encIntBin)) (encPair (encList encIntBin) encIntBin)))
      (encList (encList encIntBin)) := by
  unfold ellipCutS
  set enc0 := encPair encUnary
    (encPair (encList (encList encIntBin)) (encPair (encList encIntBin) encIntBin))
  refine mapWithInput (unary_range' (by fun_prop)) ?_
  refine mapWithInput (unary_range' (by fun_prop)) ?_
  set enc2 := encPair (encPair enc0 encUnary) encUnary
  have hnZ : ComputableInPolyTime
      (fun z : ((ℕ × List (List ℤ) × List ℤ × ℤ) × ℕ) × ℕ => (z.1.1.1 : ℤ)) enc2 encIntBin := by
    fun_prop
  have hq : ComputableInPolyTime
      (fun z : ((ℕ × List (List ℤ) × List ℤ × ℤ) × ℕ) × ℕ => z.1.1.2.2.2) enc2 encIntBin := by
    fun_prop
  have hvi : ComputableInPolyTime
      (fun z : ((ℕ × List (List ℤ) × List ℤ × ℤ) × ℕ) × ℕ => z.1.1.2.2.1.getD z.1.2 0)
      enc2 encIntBin := by fun_prop
  have hvj : ComputableInPolyTime
      (fun z : ((ℕ × List (List ℤ) × List ℤ × ℤ) × ℕ) × ℕ => z.1.1.2.2.1.getD z.2 0)
      enc2 encIntBin := by fun_prop
  have hrow : ComputableInPolyTime
      (fun z : ((ℕ × List (List ℤ) × List ℤ × ℤ) × ℕ) × ℕ =>
        (z.1.1.2.1.getD z.1.2 []).getD z.2 0) enc2 encIntBin := by fun_prop
  have hnumM := intBin_mul'
    (intBin_add' (intBin_mul' (intBin_mul' (const 16) hnZ) (intBin_add' hnZ (const 1))) (const 3))
    (intBin_mul' hnZ hnZ)
  have hdenM := intBin_mul'
    (intBin_mul' (intBin_mul' (const 16) hnZ) (intBin_add' hnZ (const 1)))
    (intBin_sub' (intBin_mul' hnZ hnZ) (const 1))
  have hsDen := intBin_mul' (intBin_mul' hdenM (intBin_add' hnZ (const 1))) hq
  exact intBin_div'
    (intBin_mul' hnumM
      (intBin_sub' (intBin_mul' (intBin_mul' (intBin_add' hnZ (const 1)) hq) hrow)
        (intBin_mul' (intBin_mul' (const 2) hvi) hvj)))
    hsDen

attribute [local irreducible] ellipCutS

@[local fun_prop]
private theorem computableInPolyTime_ellipCutStep :
    ComputableInPolyTime
      (fun p : EllipParams × EllipState × List ℤ => ellipCutStep p.1 p.2.1 p.2.2)
      (encPair encEllipParams (encPair encEllipState (encList encIntBin))) encEllipState := by
  unfold ellipCutStep
  set enc0 := encPair encEllipParams (encPair encEllipState (encList encIntBin))
  have hv : ComputableInPolyTime
      (fun p : EllipParams × EllipState × List ℤ => ellipCutV p.1.numVars p.2.1.2.2 p.2.2)
      enc0 (encList encIntBin) :=
    computableInPolyTime_ellipCutV.comp
      ((by fun_prop : ComputableInPolyTime
          (fun p : EllipParams × EllipState × List ℤ => p.1.numVars) enc0 encUnary).prod
        ((by fun_prop : ComputableInPolyTime
            (fun p : EllipParams × EllipState × List ℤ => p.2.1.2.2) enc0
            (encList (encList encIntBin))).prod
          (by fun_prop : ComputableInPolyTime
            (fun p : EllipParams × EllipState × List ℤ => p.2.2) enc0 (encList encIntBin))))
  have hq : ComputableInPolyTime
      (fun p : EllipParams × EllipState × List ℤ =>
        ListMatrix.dotProduct p.1.numVars p.2.2 (ellipCutV p.1.numVars p.2.1.2.2 p.2.2))
      enc0 encIntBin :=
    listDotProduct_poly (by fun_prop) (by fun_prop) hv
  have hs : ComputableInPolyTime
      (fun p : EllipParams × EllipState × List ℤ =>
        Nat.sqrt ((ListMatrix.dotProduct p.1.numVars p.2.2
          (ellipCutV p.1.numVars p.2.1.2.2 p.2.2)).toNat *
          2 ^ (p.1.precBits + 2 * p.1.sqrtBits)))
      enc0 encNat :=
    binary_sqrt' (binary_mul' (intBin_toNat_poly hq) (by fun_prop))
  have hs_zero : ComputableInPolyTime
      (fun p : EllipParams × EllipState × List ℤ =>
        decide (Nat.sqrt ((ListMatrix.dotProduct p.1.numVars p.2.2
          (ellipCutV p.1.numVars p.2.1.2.2 p.2.2)).toNat *
          2 ^ (p.1.precBits + 2 * p.1.sqrtBits)) = 0))
      enc0 encBool := by
    have hnot := bool_not.comp (binary_pos.comp hs)
    have hbool : ∀ k : ℕ, (!(decide (0 < k))) = decide (k = 0) := fun k => by cases k <;> rfl
    exact hnot.of_enc_eq fun x => congrArg encBool (hbool _).symm
  have hP : ComputableInPolyTime (fun p : EllipParams × EllipState × List ℤ => p.1)
      enc0 encEllipParams := by fun_prop
  have hN : ComputableInPolyTime (fun p : EllipParams × EllipState × List ℤ => p.1.numVars)
      enc0 encUnary := by fun_prop
  have hU : ComputableInPolyTime (fun p : EllipParams × EllipState × List ℤ => p.2.1.2.1)
      enc0 (encList encIntBin) := by fun_prop
  have hS0 : ComputableInPolyTime (fun p : EllipParams × EllipState × List ℤ => p.2.1.2.2)
      enc0 (encList (encList encIntBin)) := by fun_prop
  have hSt : ComputableInPolyTime (fun p : EllipParams × EllipState × List ℤ => p.2.1)
      enc0 encEllipState := by fun_prop
  have hu' : ComputableInPolyTime
      (fun p : EllipParams × EllipState × List ℤ =>
        ellipCutU p.1 p.2.1.2.1 (ellipCutV p.1.numVars p.2.1.2.2 p.2.2)
          (Nat.sqrt ((ListMatrix.dotProduct p.1.numVars p.2.2
            (ellipCutV p.1.numVars p.2.1.2.2 p.2.2)).toNat *
            2 ^ (p.1.precBits + 2 * p.1.sqrtBits))))
      enc0 (encList encIntBin) :=
    computableInPolyTime_ellipCutU.comp (hP.prod (hU.prod (hv.prod hs)))
  have hS' : ComputableInPolyTime
      (fun p : EllipParams × EllipState × List ℤ =>
        ellipCutS p.1.numVars p.2.1.2.2 (ellipCutV p.1.numVars p.2.1.2.2 p.2.2)
          (ListMatrix.dotProduct p.1.numVars p.2.2 (ellipCutV p.1.numVars p.2.1.2.2 p.2.2)))
      enc0 (encList (encList encIntBin)) :=
    computableInPolyTime_ellipCutS.comp (hN.prod (hS0.prod (hv.prod hq)))
  exact (intBin_le_poly hq (const 0)).ite hSt
    (hs_zero.ite hSt ((const false).prod (hu'.prod hS')))

attribute [local irreducible] ellipCutStep

/-- Helper: `ellipStep` is computable in polynomial time. -/
@[local fun_prop]
private theorem computableInPolyTime_ellipStep :
    ComputableInPolyTime
      (fun p : (List LinearInequality × EllipParams) × EllipState =>
        ellipStep p.1.1 p.1.2 p.2)
      (encPair (encPair LPFeasibility.encSystem encEllipParams) encEllipState) encEllipState := by
  have hrew : (fun p : (List LinearInequality × EllipParams) × EllipState =>
      ellipStep p.1.1 p.1.2 p.2) = fun p =>
      if p.2.1 then p.2
      else (ellipSepOracle p.1.1 p.1.2 p.2.2.1).elim (true, p.2.2.1, p.2.2.2)
        (ellipCutStep p.1.2 p.2) :=
    funext fun p => ellipStep_eq_cut p.1.1 p.1.2 p.2
  rw [hrew]
  set enc0 := encPair (encPair LPFeasibility.encSystem encEllipParams) encEllipState
  set enc1 := encPair enc0 (encList encIntBin)
  have hflag : ComputableInPolyTime
      (fun p : (List LinearInequality × EllipParams) × EllipState => p.2.1) enc0 encBool := by
    fun_prop
  have hst0 : ComputableInPolyTime
      (fun p : (List LinearInequality × EllipParams) × EllipState => p.2) enc0 encEllipState := by
    fun_prop
  have hcp : ComputableInPolyTime
      (fun p : (List LinearInequality × EllipParams) × EllipState => p.1)
      enc0 (encPair LPFeasibility.encSystem encEllipParams) := by fun_prop
  have hu0 : ComputableInPolyTime
      (fun p : (List LinearInequality × EllipParams) × EllipState => p.2.2.1)
      enc0 (encList encIntBin) := by fun_prop
  have hus : ComputableInPolyTime
      (fun p : (List LinearInequality × EllipParams) × EllipState => p.2.2)
      enc0 (encPair (encList encIntBin) (encList (encList encIntBin))) := by fun_prop
  have horacle : ComputableInPolyTime
      (fun p : (List LinearInequality × EllipParams) × EllipState =>
        ellipSepOracle p.1.1 p.1.2 p.2.2.1) enc0 (encOption (encList encIntBin)) :=
    computableInPolyTime_ellipSepOracle.comp (hcp.prod hu0)
  have hP1 : ComputableInPolyTime
      (fun q : ((List LinearInequality × EllipParams) × EllipState) × List ℤ => q.1.1.2)
      enc1 encEllipParams := by fun_prop
  have hS1 : ComputableInPolyTime
      (fun q : ((List LinearInequality × EllipParams) × EllipState) × List ℤ => q.1.2)
      enc1 encEllipState := by fun_prop
  have hA1 : ComputableInPolyTime
      (fun q : ((List LinearInequality × EllipParams) × EllipState) × List ℤ => q.2)
      enc1 (encList encIntBin) := by fun_prop
  refine hflag.ite hst0 ?_
  exact optionElimWithInput horacle ((const true).prod hus)
    (computableInPolyTime_ellipCutStep.comp (hP1.prod (hS1.prod hA1)))

attribute [local irreducible] ellipStep

/-- Helper: bound `(encIntBin z).length` when `|z| ≤ 2 ^ E`. -/
private theorem length_encIntBin_le_of_abs_le {z : ℤ} {E : ℕ}
    (h : |z| ≤ ((2 ^ E : ℕ) : ℤ)) : (encIntBin z).length ≤ E + 2 := by
  rw [length_encIntBin]
  have habs : z.natAbs ≤ 2 ^ E := by rw [Int.abs_eq_natAbs] at h; exact_mod_cast h
  have hlt : z.natAbs < 2 ^ (E + 1) :=
    habs.trans_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self E))
  have hsize : z.natAbs.size ≤ E + 1 := Nat.size_le.mpr hlt
  omega

/-- Helper: `ellipRun` is computable in polynomial time via `iterateWith` and
`ellipState_entry_bounds`. -/
theorem computableInPolyTime_ellipRun :
    ComputableInPolyTime ellipRun LPFeasibility.encSystem encEllipState := by
  have hrew : ellipRun = fun C =>
      (ellipStep C (ellipParamsOf C))^[(ellipParamsOf C).numIters]
        (ellipInit (ellipParamsOf C)) := rfl
  rw [hrew]
  have hpar : ComputableInPolyTime (fun C => (C, ellipParamsOf C))
      LPFeasibility.encSystem (encPair LPFeasibility.encSystem encEllipParams) :=
    id'.prod computableInPolyTime_ellipParamsOf
  have hcount : ComputableInPolyTime (fun C => (ellipParamsOf C).numIters)
      LPFeasibility.encSystem encUnary :=
    encEllipParams_numIters_polyTime computableInPolyTime_ellipParamsOf
  have hinit : ComputableInPolyTime (fun C => ellipInit (ellipParamsOf C))
      LPFeasibility.encSystem encEllipState :=
    computableInPolyTime_ellipInit.comp computableInPolyTime_ellipParamsOf
  have hPB_n : PolyBounded (fun C => (LPFeasibility.encSystem C).length)
      (fun C => (ellipParamsOf C).numVars) :=
    (encEllipParams_numVars_polyTime computableInPolyTime_ellipParamsOf).polyBounded
  have hPB_p : PolyBounded (fun C => (LPFeasibility.encSystem C).length)
      (fun C => (ellipParamsOf C).precBits) :=
    (encEllipParams_precBits_polyTime computableInPolyTime_ellipParamsOf).polyBounded
  have hPB_N : PolyBounded (fun C => (LPFeasibility.encSystem C).length)
      (fun C => (ellipParamsOf C).numIters) := hcount.polyBounded
  have hPB_r : PolyBounded (fun C => (LPFeasibility.encSystem C).length)
      (fun C => (ellipParamsOf C).radExp) :=
    (encEllipParams_radExp_polyTime computableInPolyTime_ellipParamsOf).polyBounded
  let E_st : List LinearInequality → ℕ := fun C =>
    (ellipParamsOf C).precBits + (ellipParamsOf C).numIters + 2 * (ellipParamsOf C).radExp + 4
  let B_u : List LinearInequality → ℕ := fun C =>
    (ellipParamsOf C).numVars * (2 * (E_st C + 2) + 1)
  let B_S : List LinearInequality → ℕ := fun C =>
    (ellipParamsOf C).numVars * (2 * B_u C + 1)
  let B_st : List LinearInequality → ℕ := fun C =>
    3 + (2 * B_u C + 1 + B_S C)
  have hPB_E : PolyBounded (fun C => (LPFeasibility.encSystem C).length) E_st :=
    ((hPB_p.add hPB_N).add ((PolyBounded.const 2).mul hPB_r)).add (.const 4)
  have hPB_u : PolyBounded (fun C => (LPFeasibility.encSystem C).length) B_u :=
    hPB_n.mul (((PolyBounded.const 2).mul (hPB_E.add (.const 2))).add (.const 1))
  have hPB_S : PolyBounded (fun C => (LPFeasibility.encSystem C).length) B_S :=
    hPB_n.mul (((PolyBounded.const 2).mul hPB_u).add (.const 1))
  have hPB_st : PolyBounded (fun C => (LPFeasibility.encSystem C).length) B_st :=
    (PolyBounded.const 3).add ((((PolyBounded.const 2).mul hPB_u).add (.const 1)).add hPB_S)
  refine iterateWith (step := fun p st => ellipStep p.1 p.2 st)
    hpar hcount hinit computableInPolyTime_ellipStep hPB_st (fun C i hi => ?_)
  obtain ⟨hu_len, hS_len, hS_row, hu_bd, hS_bd⟩ := ellipState_entry_bounds C hi
  set st := (ellipStep C (ellipParamsOf C))^[i] (ellipInit (ellipParamsOf C))
  have hu_enc : (encList encIntBin st.2.1).length ≤ B_u C := by
    refine (length_encList_le encIntBin st.2.1
      (fun z hz => length_encIntBin_le_of_abs_le (hu_bd z hz))).trans ?_
    rw [hu_len]
  have hS_enc : (encList (encList encIntBin) st.2.2).length ≤ B_S C := by
    refine (length_encList_le (encList encIntBin) st.2.2 (b := B_u C) fun r hr => ?_).trans ?_
    · refine (length_encList_le encIntBin r (b := E_st C + 2)
        (fun z hz => length_encIntBin_le_of_abs_le (hS_bd r hr z hz))).trans ?_
      rw [hS_row r hr]
    · rw [hS_len]
  simp only [encEllipState, length_encPair, encBool_apply, List.length_singleton]
  dsimp only [B_st]
  omega

/-- **Polynomial-time computability of the ellipsoid LP decider**:
`lpFeasible` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem computableInPolyTime_lpFeasible :
    ComputableInPolyTime lpFeasible LPFeasibility.encSystem encBool := by
  have hrew : lpFeasible = fun C => if C.isEmpty then true else (ellipRun C).1 :=
    funext lpFeasible_eq_ite
  rw [hrew]
  exact (listIsEmpty' encLinearInequality).ite (const true)
    ((fst encBool _).comp computableInPolyTime_ellipRun)

attribute [local irreducible] ellipRun lpFeasible

/-- **Khachiyan's Theorem (`LPFeasibility ∈ P`)**:
rational linear-programming feasibility lies in the deterministic polynomial-time complexity class
`Cslib.Complexity.P LPFeasibility.encSystem`, proved unconditionally under standard Lean axioms. -/
theorem lpFeasibility_mem_P : LPFeasibility ∈ Cslib.Complexity.P LPFeasibility.encSystem :=
  Cslib.Complexity.mem_P.mpr ⟨lpFeasible, computableInPolyTime_lpFeasible,
    fun C => (lpFeasible_eq_true_iff C).symm⟩

/-! ### Part 2: Polynomial-Time Rational LP Solver (`lpSolve`) via Self-Reducibility -/

/-- The `2 n` bounding-box inequalities `x_j ≤ M` and `-x_j ≤ M` (`j < n`). -/
@[expose] def boxConstraints (n : ℕ) (M : ℤ) : List LinearInequality :=
  ((List.range n).map fun j => ⟨unitIntVec n j 1, M⟩) ++
  ((List.range n).map fun j => ⟨unitIntVec n j (-1), M⟩)

/-- One self-reducibility tightening step: if enforcing `aᵀ x ≥ b` (i.e. `-aᵀ x ≤ -b`) keeps the
current system feasible, add `-aᵀ x ≤ -b` to the system and record `c` as an active equality. -/
@[expose] def tightenStep (acc : List LinearInequality × List LinearInequality)
    (c : LinearInequality) : List LinearInequality × List LinearInequality :=
  let negRow : LinearInequality := ⟨c.coeffs.map (- ·), -c.bound⟩
  if lpFeasible (negRow :: acc.1) then
    (negRow :: acc.1, c :: acc.2)
  else
    acc

/-- Build a rational linear system `A x = b` of width `n` from a list of integer rows. -/
@[expose] def linearSystemOfRows (n : ℕ) (rows : List LinearInequality) : LinearSystemInput :=
  ⟨⟨rows.length, n, rows.map fun c => (List.range n).map fun j => (c.coeffs.getD j 0 : ℚ)⟩,
    rows.map fun c => (c.bound : ℚ)⟩

/-- **Polynomial-time rational LP solver**: returns `none` if `C` is infeasible, and `some x` of
length `lpNumVars C` satisfying every inequality in `C` if `C` is feasible. -/
@[expose] def lpSolve (C : List LinearInequality) : Option (List ℚ) :=
  if !lpFeasible C then none
  else
    let P := ellipParamsOf C
    let n := P.numVars
    let M : ℤ := (2 ^ P.solExp : ℕ)
    let C0 := C ++ boxConstraints n M
    let eqRows := (C0.foldl tightenStep (C0, [])).2
    (ratSolve (linearSystemOfRows n eqRows)).solution

/-- Helper: `boxConstraints` is computable in polynomial time. -/
@[local fun_prop]
private theorem computableInPolyTime_boxConstraints :
    ComputableInPolyTime (fun p : ℕ × ℤ => boxConstraints p.1 p.2)
      (encPair encUnary encIntBin) LPFeasibility.encSystem := by
  unfold boxConstraints
  refine (listAppend encLinearInequality).comp ((mapWithInput (unary_range' (by fun_prop)) ?_).prod
    (mapWithInput (unary_range' (by fun_prop)) ?_))
  · refine encLinearInequality_mk_polyTime
      (computableInPolyTime_unitIntVec.comp
        ((by fun_prop :
            ComputableInPolyTime (fun p : (ℕ × ℤ) × ℕ => p.1.1)
              (encPair (encPair encUnary encIntBin) encUnary) encUnary).prod
          ((by fun_prop :
              ComputableInPolyTime (fun p : (ℕ × ℤ) × ℕ => p.2)
                (encPair (encPair encUnary encIntBin) encUnary) encUnary).prod
            (const (1 : ℤ)))))
      (by fun_prop)
  · refine encLinearInequality_mk_polyTime
      (computableInPolyTime_unitIntVec.comp
        ((by fun_prop :
            ComputableInPolyTime (fun p : (ℕ × ℤ) × ℕ => p.1.1)
              (encPair (encPair encUnary encIntBin) encUnary) encUnary).prod
          ((by fun_prop :
              ComputableInPolyTime (fun p : (ℕ × ℤ) × ℕ => p.2)
                (encPair (encPair encUnary encIntBin) encUnary) encUnary).prod
            (const (-1 : ℤ)))))
      (by fun_prop)

/-- Helper: `tightenStep` is computable in polynomial time. -/
@[local fun_prop]
private theorem computableInPolyTime_tightenStep :
    ComputableInPolyTime (fun p : (List LinearInequality × List LinearInequality) ×
        LinearInequality => tightenStep p.1 p.2)
      (encPair (encPair LPFeasibility.encSystem LPFeasibility.encSystem) encLinearInequality)
      (encPair LPFeasibility.encSystem LPFeasibility.encSystem) := by
  unfold tightenStep
  have hneg : ComputableInPolyTime
      (fun p : (List LinearInequality × List LinearInequality) × LinearInequality =>
        LinearInequality.mk (p.2.coeffs.map (- ·)) (-p.2.bound))
      (encPair (encPair LPFeasibility.encSystem LPFeasibility.encSystem) encLinearInequality)
      encLinearInequality :=
    encLinearInequality_mk_polyTime
      (mapWithInput (by fun_prop) (by fun_prop)) (by fun_prop)
  have hcons1 : ComputableInPolyTime
      (fun p : (List LinearInequality × List LinearInequality) × LinearInequality =>
        LinearInequality.mk (p.2.coeffs.map (- ·)) (-p.2.bound) :: p.1.1)
      (encPair (encPair LPFeasibility.encSystem LPFeasibility.encSystem) encLinearInequality)
      LPFeasibility.encSystem :=
    (ComputableInPolyTime.cons encLinearInequality).comp (hneg.prod (by fun_prop))
  have hcond : ComputableInPolyTime
      (fun p : (List LinearInequality × List LinearInequality) × LinearInequality =>
        lpFeasible (LinearInequality.mk (p.2.coeffs.map (- ·)) (-p.2.bound) :: p.1.1))
      (encPair (encPair LPFeasibility.encSystem LPFeasibility.encSystem) encLinearInequality)
      encBool := computableInPolyTime_lpFeasible.comp hcons1
  have hcons2 : ComputableInPolyTime
      (fun p : (List LinearInequality × List LinearInequality) × LinearInequality =>
        p.2 :: p.1.2)
      (encPair (encPair LPFeasibility.encSystem LPFeasibility.encSystem) encLinearInequality)
      LPFeasibility.encSystem := by
    have hp2 : ComputableInPolyTime
        (fun p : (List LinearInequality × List LinearInequality) × LinearInequality => p.2)
        (encPair (encPair LPFeasibility.encSystem LPFeasibility.encSystem) encLinearInequality)
        encLinearInequality := by fun_prop
    have hp12 : ComputableInPolyTime
        (fun p : (List LinearInequality × List LinearInequality) × LinearInequality => p.1.2)
        (encPair (encPair LPFeasibility.encSystem LPFeasibility.encSystem) encLinearInequality)
        LPFeasibility.encSystem := by fun_prop
    exact (ComputableInPolyTime.cons encLinearInequality).comp (hp2.prod hp12)
  exact hcond.ite (hcons1.prod hcons2) (by fun_prop)

/-- Helper: length growth of one `tightenStep` iteration. -/
private theorem length_tightenStep_le
    (state : List LinearInequality × List LinearInequality) (c : LinearInequality) :
    (encPair LPFeasibility.encSystem LPFeasibility.encSystem (tightenStep state c)).length ≤
      (encPair LPFeasibility.encSystem LPFeasibility.encSystem state).length +
        (6 * (encLinearInequality c).length + 3) := by
  have hneg_len : (encLinearInequality ⟨c.coeffs.map (- ·), -c.bound⟩).length =
      (encLinearInequality c).length := by
    have hcoeffs : (encList encIntBin (c.coeffs.map (- ·))).length =
        (encList encIntBin c.coeffs).length := by
      induction c.coeffs with
      | nil => rfl
      | cons z zs ih =>
        simp only [List.map_cons, encList_cons, List.length_append, length_frame, ih,
          length_encIntBin, Int.natAbs_neg]
    have hbound : (encIntBin (-c.bound)).length = (encIntBin c.bound).length := by
      simp only [length_encIntBin, Int.natAbs_neg]
    simp only [encLinearInequality_apply, length_encPair, hcoeffs, hbound]
  dsimp only [tightenStep]
  split_ifs
  · simp only [LPFeasibility.encSystem, length_encPair, encList_cons,
      List.length_append, length_frame, hneg_len]
    omega
  · omega

attribute [local irreducible] boxConstraints tightenStep

/-- Helper: `linearSystemOfRows` is computable in polynomial time. -/
@[local fun_prop]
private theorem computableInPolyTime_linearSystemOfRows :
    ComputableInPolyTime (fun p : ℕ × List LinearInequality => linearSystemOfRows p.1 p.2)
      (encPair encUnary LPFeasibility.encSystem) LinearSystemInput.enc := by
  unfold linearSystemOfRows
  have hrows : ComputableInPolyTime
      (fun p : ℕ × List LinearInequality =>
        p.2.map fun c => (List.range p.1).map fun j => (c.coeffs.getD j 0 : ℚ))
      (encPair encUnary LPFeasibility.encSystem) (encList (encList encRat)) :=
    mapWithInput (by fun_prop)
      (mapWithInput (unary_range' (by fun_prop)) (rat_intCast.comp (by fun_prop)))
  have hmat : ComputableInPolyTime
      (fun p : ℕ × List LinearInequality =>
        Cslib.RowTable.mk p.2.length p.1
          (p.2.map fun c => (List.range p.1).map fun j => (c.coeffs.getD j 0 : ℚ)))
      (encPair encUnary LPFeasibility.encSystem) RatTable.enc :=
    RatTable.enc_mk_polyTime (by fun_prop) (by fun_prop) hrows
  have hrhs : ComputableInPolyTime
      (fun p : ℕ × List LinearInequality => p.2.map fun c => (c.bound : ℚ))
      (encPair encUnary LPFeasibility.encSystem) (encList encRat) :=
    mapWithInput (by fun_prop) (rat_intCast.comp (by fun_prop))
  exact LinearSystemInput.enc_mk_polyTime hmat hrhs

private def lpBoundedSystem (C : List LinearInequality) : List LinearInequality :=
  C ++ boxConstraints (ellipParamsOf C).numVars ((2 ^ (ellipParamsOf C).solExp : ℕ) : ℤ)

private theorem lpSolve_eq_bounded (C : List LinearInequality) :
    lpSolve C =
      if !lpFeasible C then none
      else (ratSolve (linearSystemOfRows (ellipParamsOf C).numVars
        ((lpBoundedSystem C).foldl tightenStep (lpBoundedSystem C, [])).2)).solution := rfl

private theorem computableInPolyTime_lpBoundedSystem :
    ComputableInPolyTime lpBoundedSystem LPFeasibility.encSystem LPFeasibility.encSystem := by
  unfold lpBoundedSystem
  have h_nM : ComputableInPolyTime
      (fun C => ((ellipParamsOf C).numVars, ((2 ^ (ellipParamsOf C).solExp : ℕ) : ℤ)))
      LPFeasibility.encSystem (encPair encUnary encIntBin) :=
    (encEllipParams_numVars_polyTime computableInPolyTime_ellipParamsOf).prod
      (two_pow_int_poly (encEllipParams_solExp_polyTime computableInPolyTime_ellipParamsOf))
  exact (listAppend encLinearInequality).comp
    (id'.prod (computableInPolyTime_boxConstraints.comp h_nM))

attribute [local irreducible] linearSystemOfRows lpBoundedSystem

/-- **Polynomial-time computability of `lpSolve`**:
solving an integer linear inequality system over `ℚ` takes polynomial time on multi-tape Turing
machines. -/
@[fun_prop]
theorem computableInPolyTime_lpSolve :
    ComputableInPolyTime lpSolve LPFeasibility.encSystem (encOption (encList encRat)) := by
  have hrew : lpSolve = fun C =>
      if !lpFeasible C then none
      else (ratSolve (linearSystemOfRows (ellipParamsOf C).numVars
        ((lpBoundedSystem C).foldl tightenStep (lpBoundedSystem C, [])).2)).solution :=
    funext lpSolve_eq_bounded
  rw [hrew]
  have hC0 := computableInPolyTime_lpBoundedSystem
  have hfold : ComputableInPolyTime
      (fun C : List LinearInequality =>
        (lpBoundedSystem C).foldl tightenStep (lpBoundedSystem C, []))
      LPFeasibility.encSystem (encPair LPFeasibility.encSystem LPFeasibility.encSystem) := by
    set encState := encPair LPFeasibility.encSystem LPFeasibility.encSystem
    have hstep_f : ComputableInPolyTime
        (fun p : (Bool × (List LinearInequality × List LinearInequality)) × LinearInequality =>
          tightenStep p.1.2 p.2)
        (encPair (encPair encBool encState) encLinearInequality) encState := by
      have hacc : ComputableInPolyTime
          (fun p : (Bool × (List LinearInequality × List LinearInequality)) × LinearInequality =>
            p.1.2)
          (encPair (encPair encBool encState) encLinearInequality) encState := by fun_prop
      have hc : ComputableInPolyTime
          (fun p : (Bool × (List LinearInequality × List LinearInequality)) × LinearInequality =>
            p.2)
          (encPair (encPair encBool encState) encLinearInequality) encLinearInequality := by
        fun_prop
      exact computableInPolyTime_tightenStep.comp (hacc.prod hc)
    refine foldlWith_of_bounded_growth (encP := encBool) (encA := encLinearInequality)
      (encB := encState)
      (par := fun _ => false)
      (list := lpBoundedSystem)
      (init := fun C => (lpBoundedSystem C, []))
      (step := fun _ acc c => tightenStep acc c)
      (const false) hC0 (hC0.prod (const [])) hstep_f
      (growth := fun C => 6 * (LPFeasibility.encSystem (lpBoundedSystem C)).length + 3)
      (((PolyBounded.const 6).mul hC0.polyBounded_length).add (.const 3))
      (fun C state c hc => ?_)
    have hc_le : (encLinearInequality c).length ≤
        (LPFeasibility.encSystem (lpBoundedSystem C)).length :=
      length_le_encList_of_mem encLinearInequality hc
    have hstep_le := length_tightenStep_le state c
    dsimp only [encState]
    omega
  have heqRows : ComputableInPolyTime
      (fun C : List LinearInequality =>
        ((lpBoundedSystem C).foldl tightenStep (lpBoundedSystem C, [])).2)
      LPFeasibility.encSystem LPFeasibility.encSystem :=
    (snd LPFeasibility.encSystem LPFeasibility.encSystem).comp hfold
  have hsolve : ComputableInPolyTime
      (fun C : List LinearInequality =>
        (ratSolve (linearSystemOfRows (ellipParamsOf C).numVars
          ((lpBoundedSystem C).foldl tightenStep (lpBoundedSystem C, [])).2)).solution)
      LPFeasibility.encSystem (encOption (encList encRat)) :=
    LinearSolveResult.enc_solution_polyTime
      (ratSolve_computableInPolyTime.comp
        (computableInPolyTime_linearSystemOfRows.comp
          ((encEllipParams_numVars_polyTime computableInPolyTime_ellipParamsOf).prod heqRows)))
  exact (bool_not.comp computableInPolyTime_lpFeasible).ite (const none) hsolve

end PolyTimeEllipsoid

/-! ### Part 3: Exact Soundness and Completeness of `lpSolve` -/

/-- Helper: basic-solution bound over `ℚ`: if `C ∈ LPFeasibility`, there exists `x : Fin n → ℚ`
satisfying `C` and `|x j| ≤ 2 ^ (ellipParamsOf C).solExp`. -/
private theorem exists_bounded_rat_sol_of_mem {C : List LinearInequality} (hC : C ∈ LPFeasibility) :
    let P := ellipParamsOf C
    ∃ x : Fin P.numVars → ℚ,
      (LPFeasibility.matrix C P.numVars).map (Int.cast : ℤ → ℚ) *ᵥ x ≤
        (fun i => (LPFeasibility.rhs C i : ℚ)) ∧
      ∀ j : Fin P.numVars, |x j| ≤ ((2 ^ P.solExp : ℕ) : ℚ) := by
  set P := ellipParamsOf C
  have hrow : ∀ c ∈ C, c.coeffs.length ≤ P.numVars := fun c hc => length_le_lpNumVars hc
  obtain ⟨xq, hxq⟩ := (LPFeasibility.mem_iff_exists_mulVec_le hrow).mp hC
  have hA_bd : ∀ i j, |LPFeasibility.matrix C P.numVars i j| ≤ 2 ^ lpCoeffBits C := by
    intro i j
    simp only [LPFeasibility.matrix, of_apply]
    by_cases hj : (j : ℕ) < C[i.1].coeffs.length
    · exact abs_le_two_pow_lpCoeffBits (List.getElem_mem i.2)
        (Or.inl (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj))
    · rw [List.getD_eq_default _ _ (not_lt.mp hj), abs_zero]; positivity
  have hb_bd : ∀ i, |LPFeasibility.rhs C i| ≤ 2 ^ lpCoeffBits C := fun i =>
    abs_le_two_pow_lpCoeffBits (List.getElem_mem i.2) (Or.inr rfl)
  obtain ⟨d, p, hd, hAp, _, hpN⟩ := exists_int_mulVec_le hA_bd hb_bd hxq
  simp only [Fintype.card_fin] at hpN
  have hsol_nat :
      Nat.factorial (2 * P.numVars + C.length) *
        (C.length * (2 ^ lpCoeffBits C + 1) ^ 2 + 1) ^ (2 * P.numVars + C.length) ≤
      2 ^ P.solExp := by
    set L0 := P.sizeScale
    set T := 2 ^ (3 * L0 + 4)
    have hT1 : 1 ≤ T := Nat.one_le_two_pow
    have hk : 2 * P.numVars + C.length ≤ 3 * L0 := by
      rw [show L0 = P.sizeScale from rfl, ellipParamsOf_sizeScale, ellipParamsOf_numVars]; omega
    have hl : C.length ≤ L0 + 1 := by
      rw [show L0 = P.sizeScale from rfl, ellipParamsOf_sizeScale]; omega
    have hB : 2 ^ lpCoeffBits C ≤ 2 ^ L0 :=
      Nat.pow_le_pow_right (by norm_num)
        (by rw [show L0 = P.sizeScale from rfl, ellipParamsOf_sizeScale]; omega)
    have hkT : 2 * P.numVars + C.length ≤ T :=
      (by omega : 2 * P.numVars + C.length ≤ 3 * L0 + 4).trans Nat.lt_two_pow_self.le
    have hB1 : 2 ^ lpCoeffBits C + 1 ≤ 2 ^ (L0 + 1) := by
      have : 1 ≤ 2 ^ L0 := Nat.one_le_two_pow
      rw [pow_succ]; omega
    have hbase : C.length * (2 ^ lpCoeffBits C + 1) ^ 2 + 1 ≤ T := by
      have h1 : C.length * (2 ^ lpCoeffBits C + 1) ^ 2 + 1 ≤
          (C.length + 1) * (2 ^ lpCoeffBits C + 1) ^ 2 := by
        have : 1 ≤ (2 ^ lpCoeffBits C + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        nlinarith
      have h2 : C.length + 1 ≤ 2 ^ (L0 + 2) :=
        (by omega : C.length + 1 ≤ L0 + 2).trans Nat.lt_two_pow_self.le
      have h3 : (2 ^ lpCoeffBits C + 1) ^ 2 ≤ 2 ^ (2 * L0 + 2) :=
        (Nat.pow_le_pow_left hB1 2).trans_eq (by rw [← pow_mul]; ring_nf)
      calc C.length * (2 ^ lpCoeffBits C + 1) ^ 2 + 1
          ≤ (C.length + 1) * (2 ^ lpCoeffBits C + 1) ^ 2 := h1
        _ ≤ 2 ^ (L0 + 2) * 2 ^ (2 * L0 + 2) := Nat.mul_le_mul h2 h3
        _ = T := by rw [← pow_add]; congr 1; ring
    have hexp : (3 * L0 + 4) * (6 * L0) ≤ P.solExp := by
      dsimp only [L0, P]; rw [ellipParamsOf_solExp]; nlinarith
    calc Nat.factorial (2 * P.numVars + C.length) *
          (C.length * (2 ^ lpCoeffBits C + 1) ^ 2 + 1) ^ (2 * P.numVars + C.length)
        ≤ T ^ (2 * P.numVars + C.length) * T ^ (2 * P.numVars + C.length) :=
          Nat.mul_le_mul ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hkT _))
            (Nat.pow_le_pow_left hbase _)
      _ = T ^ (2 * (2 * P.numVars + C.length)) := by rw [← pow_add]; ring_nf
      _ ≤ T ^ (6 * L0) := Nat.pow_le_pow_right hT1 (by omega)
      _ = 2 ^ ((3 * L0 + 4) * (6 * L0)) := by rw [← pow_mul]
      _ ≤ 2 ^ P.solExp := Nat.pow_le_pow_right (by norm_num) hexp
  let x : Fin P.numVars → ℚ := fun j => (p j : ℚ) / (d : ℚ)
  have hdQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hd1 : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast (Int.add_one_le_iff.mpr hd)
  refine ⟨x, fun i => ?_, fun j => ?_⟩
  · have hi := hAp i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
    simp only [mulVec, dotProduct, map_apply, x]
    have hmul : (∑ j : Fin P.numVars, (LPFeasibility.matrix C P.numVars i j : ℚ) *
        ((p j : ℚ) / (d : ℚ))) * (d : ℚ) =
        ((∑ j : Fin P.numVars, LPFeasibility.matrix C P.numVars i j * p j : ℤ) : ℚ) := by
      rw [Finset.sum_mul, Int.cast_sum]
      refine Finset.sum_congr rfl fun j _ => by
        rw [Int.cast_mul, mul_assoc, div_mul_cancel₀ _ hdQ.ne']
    have hle : ((∑ j : Fin P.numVars, LPFeasibility.matrix C P.numVars i j * p j : ℤ) : ℚ) ≤
        (LPFeasibility.rhs C i : ℚ) * (d : ℚ) := by
      rw [mul_comm]; exact_mod_cast hi
    exact le_of_mul_le_mul_right (hmul ▸ hle) hdQ
  · simp only [x, abs_div, abs_of_pos hdQ]
    have hpQ : |(p j : ℚ)| ≤ ((2 ^ P.solExp : ℕ) : ℚ) := by
      exact_mod_cast (hpN j).trans (by exact_mod_cast hsol_nat)
    exact (div_le_self (abs_nonneg _) hd1).trans hpQ

/-- Helper: evaluate a linear inequality `c` with `c.coeffs.length ≤ n` on `x : Fin n → ℚ`. -/
private def evalIneq {n : ℕ} (c : LinearInequality) (x : Fin n → ℚ) : ℚ :=
  ∑ j : Fin n, (c.coeffs.getD j.val 0 : ℚ) * x j

private theorem evalIneq_eq_range {n : ℕ} {c : LinearInequality} (hc : c.coeffs.length ≤ n)
    (x : Fin n → ℚ) :
    evalIneq c x = ∑ j ∈ Finset.range c.coeffs.length,
      (c.coeffs.getD j 0 : ℚ) * (if h : j < n then x ⟨j, h⟩ else 0) := by
  simp only [evalIneq]
  have hrew : ∑ j : Fin n, (c.coeffs.getD j.val 0 : ℚ) * x j =
      ∑ j : Fin n, (c.coeffs.getD j.val 0 : ℚ) * (if h : j.val < n then x ⟨j.val, h⟩ else 0) :=
    Finset.sum_congr rfl fun j _ => by simp [j.isLt]
  rw [hrew, Fin.sum_univ_eq_sum_range (fun j =>
    (c.coeffs.getD j 0 : ℚ) * if h : j < n then x ⟨j, h⟩ else 0)]
  refine (Finset.sum_subset (Finset.range_mono hc) fun j _ hnot => ?_).symm
  have hge : c.coeffs.length ≤ j := not_lt.mp (by simpa [Finset.mem_range] using hnot)
  rw [List.getD_eq_default _ _ hge, Int.cast_zero, zero_mul]

private theorem evalIneq_negRow {n : ℕ} {c : LinearInequality} (x : Fin n → ℚ) :
    evalIneq ⟨c.coeffs.map (- ·), -c.bound⟩ x = -evalIneq c x := by
  simp only [evalIneq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j.val < c.coeffs.length
  · rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map,
      List.getD_eq_getElem _ _ hj, Int.cast_neg, neg_mul]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega),
      Int.cast_zero, zero_mul, neg_zero]

private theorem evalIneq_add {n : ℕ} (c : LinearInequality) (x y : Fin n → ℚ) :
    evalIneq c (x + y) = evalIneq c x + evalIneq c y := by
  simp only [evalIneq, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem evalIneq_sub {n : ℕ} (c : LinearInequality) (x y : Fin n → ℚ) :
    evalIneq c (x - y) = evalIneq c x - evalIneq c y := by
  simp only [evalIneq, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem evalIneq_smul {n : ℕ} (c : LinearInequality) (t : ℚ) (x : Fin n → ℚ) :
    evalIneq c (t • x) = t * evalIneq c x := by
  simp only [evalIneq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private theorem mem_LPFeasibility_iff_evalIneq {n : ℕ} {S : List LinearInequality}
    (hS : ∀ c ∈ S, c.coeffs.length ≤ n) :
    S ∈ LPFeasibility ↔ ∃ x : Fin n → ℚ, ∀ c ∈ S, evalIneq c x ≤ c.bound := by
  rw [LPFeasibility.mem_iff_exists_mulVec_le hS]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, fun c hc => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    simpa only [evalIneq, mulVec, dotProduct, map_apply, LPFeasibility.matrix, of_apply,
      LPFeasibility.rhs] using hx ⟨i, hi⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, fun i => ?_⟩
    simpa only [evalIneq, mulVec, dotProduct, map_apply, LPFeasibility.matrix, of_apply,
      LPFeasibility.rhs] using hx S[i.1] (List.getElem_mem i.2)

private theorem evalIneq_unitIntVec {n : ℕ} (j : Fin n) (s : ℤ) (b : ℤ) (x : Fin n → ℚ) :
    evalIneq ⟨unitIntVec n j.val s, b⟩ x = (s : ℚ) * x j := by
  simp only [evalIneq]
  rw [Finset.sum_eq_single j]
  · rw [unitIntVec_getD]; simp [j.isLt]
  · intro k _ hkj
    have hk : k.val ≠ j.val := fun h => hkj (Fin.ext h)
    rw [unitIntVec_getD]; simp [k.isLt, hk]
  · intro h; exact (h (Finset.mem_univ j)).elim

/-- **Soundness and completeness of `lpSolve`**:
- Whenever `lpSolve C = some x`, `x` has length `lpNumVars C` and satisfies every inequality in `C`.
- `lpSolve C = none ↔ C ∉ LPFeasibility`. -/
theorem lpSolve_spec (C : List LinearInequality) :
    (∀ x : List ℚ, lpSolve C = some x →
      x.length = lpNumVars C ∧
      ∀ c ∈ C, ∑ j ∈ Finset.range c.coeffs.length,
        (c.coeffs.getD j 0 : ℚ) * x.getD j 0 ≤ c.bound) ∧
    (lpSolve C = none ↔ C ∉ LPFeasibility) := by
  by_cases hC : C ∈ LPFeasibility
  · have hfeas : lpFeasible C = true := (lpFeasible_eq_true_iff C).mpr hC
    set P := ellipParamsOf C
    let n := P.numVars
    set M : ℤ := ((2 ^ P.solExp : ℕ) : ℤ)
    set C0 := C ++ boxConstraints n M
    have hC0_len : ∀ c ∈ C0, c.coeffs.length ≤ n := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact length_le_lpNumVars hc
      · simp only [boxConstraints, List.mem_append, List.mem_map, List.mem_range] at hc
        rcases hc with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ <;> simp [unitIntVec_length]
    have hC0_mem : C0 ∈ LPFeasibility := by
      rw [mem_LPFeasibility_iff_evalIneq hC0_len]
      obtain ⟨x, hx_feas, hx_box⟩ := exists_bounded_rat_sol_of_mem hC
      refine ⟨x, fun c hc => ?_⟩
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        simpa only [evalIneq, mulVec, dotProduct, map_apply, LPFeasibility.matrix, of_apply,
          LPFeasibility.rhs] using hx_feas ⟨i, hi⟩
      · simp only [boxConstraints, List.mem_append, List.mem_map, List.mem_range] at hc
        rcases hc with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
        · rw [evalIneq_unitIntVec ⟨j, hj⟩ 1 M x]
          simp only [Int.cast_one, one_mul, M, Int.cast_natCast]
          exact (abs_le.mp (hx_box ⟨j, hj⟩)).2
        · rw [evalIneq_unitIntVec ⟨j, hj⟩ (-1) M x]
          simp only [Int.cast_neg, Int.cast_one, neg_one_mul, M, Int.cast_natCast]
          linarith [(abs_le.mp (hx_box ⟨j, hj⟩)).1]
    -- Inductive invariant for `foldl tightenStep`.
    let Inv (pref : List LinearInequality)
        (st : List LinearInequality × List LinearInequality) : Prop :=
      st.1 ∈ LPFeasibility ∧
      (∀ c ∈ st.1, c.coeffs.length ≤ n) ∧
      (∀ c ∈ C0, c ∈ st.1) ∧
      (∀ c ∈ st.2, c ∈ C0 ∧ ⟨c.coeffs.map (- ·), -c.bound⟩ ∈ st.1) ∧
      (∀ c ∈ st.1, c ∈ C0 ∨ ∃ c' ∈ st.2, c = ⟨c'.coeffs.map (- ·), -c'.bound⟩) ∧
      (∀ c ∈ pref, c ∈ st.2 ∨ ⟨c.coeffs.map (- ·), -c.bound⟩ :: st.1 ∉ LPFeasibility)
    have hinv_init : Inv [] (C0, []) :=
      ⟨hC0_mem, hC0_len, fun _ h => h, fun _ h => by simp at h, fun _ h => Or.inl h,
        fun _ h => by simp at h⟩
    have hinv_step : ∀ (pref : List LinearInequality)
      (st : List LinearInequality × List LinearInequality)
        (c : LinearInequality), c ∈ C0 → Inv pref st → Inv (pref ++ [c]) (tightenStep st c) := by
      intro pref st c hc ⟨hmem, hlen, hsub, heq, hsrc, hdone⟩
      set negRow : LinearInequality := ⟨c.coeffs.map (- ·), -c.bound⟩
      have hneg_len : negRow.coeffs.length ≤ n := by
        simpa only [negRow, List.length_map] using hC0_len c hc
      dsimp only [tightenStep]
      change Inv (pref ++ [c])
        (if lpFeasible (negRow :: st.1) then (negRow :: st.1, c :: st.2) else st)
      by_cases hf : lpFeasible (negRow :: st.1) = true
      · simp only [hf, ↓reduceIte]
        have hf_mem : negRow :: st.1 ∈ LPFeasibility := (lpFeasible_eq_true_iff _).mp hf
        refine ⟨hf_mem, fun r hr => ?_, fun r hr => List.mem_cons_of_mem _ (hsub r hr),
          fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact hneg_len
          · exact hlen r hr
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact ⟨hc, List.mem_cons_self ..⟩
          · exact ⟨(heq r hr).1, List.mem_cons_of_mem _ (heq r hr).2⟩
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact Or.inr ⟨c, List.mem_cons_self .., rfl⟩
          · rcases hsrc r hr with h | ⟨c', hc', rfl⟩
            · exact Or.inl h
            · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', rfl⟩
        · rcases List.mem_append.mp hr with hr | hr
          · rcases hdone r hr with h | hnot
            · exact Or.inl (List.mem_cons_of_mem _ h)
            · refine Or.inr fun h' => hnot ?_
              obtain ⟨x, hx⟩ := h'
              exact ⟨x, fun u hu => hx u (by
                rcases List.mem_cons.mp hu with rfl | hu
                · exact List.mem_cons_self ..
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))⟩
          · simp only [List.mem_singleton] at hr; subst hr
            exact Or.inl (List.mem_cons_self ..)
      · have hfF : lpFeasible (negRow :: st.1) = false := Bool.eq_false_iff.mpr hf
        simp only [hfF, Bool.false_eq_true, ↓reduceIte]
        have hnot : negRow :: st.1 ∉ LPFeasibility := fun h => hf ((lpFeasible_eq_true_iff _).mpr h)
        refine ⟨hmem, hlen, hsub, heq, hsrc, fun r hr => ?_⟩
        rcases List.mem_append.mp hr with hr | hr
        · exact hdone r hr
        · simp only [List.mem_singleton] at hr; subst hr
          exact Or.inr hnot
    have hfold_inv : ∀ (rest pref : List LinearInequality)
        (st : List LinearInequality × List LinearInequality),
        (∀ c ∈ rest, c ∈ C0) → Inv pref st →
        Inv (pref ++ rest) (rest.foldl tightenStep st) := by
      intro rest
      induction rest with
      | nil => intro pref st _ h; simpa using h
      | cons c cs ih =>
        intro pref st hrest hinv
        have hc : c ∈ C0 := hrest c List.mem_cons_self
        have h1 := hinv_step pref st c hc hinv
        have h2 := ih (pref ++ [c]) (tightenStep st c)
          (fun r hr => hrest r (List.mem_cons_of_mem _ hr)) h1
        simpa [List.append_assoc] using h2
    have hfinal := hfold_inv C0 [] (C0, []) (fun _ h => h) hinv_init
    simp only [List.nil_append] at hfinal
    set stF := C0.foldl tightenStep (C0, [])
    obtain ⟨hmemF, hlenF, hsubF, heqF, hsrcF, hdoneF⟩ := hfinal
    obtain ⟨x0, hx0⟩ := (mem_LPFeasibility_iff_evalIneq hlenF).mp hmemF
    -- Every `c ∈ stF.2` holds with equality at `x0`.
    have hx0_eq : ∀ c ∈ stF.2, evalIneq c x0 = c.bound := by
      intro c hc
      have h1 : evalIneq c x0 ≤ c.bound := hx0 c (hsubF c (heqF c hc).1)
      have h2 : evalIneq ⟨c.coeffs.map (- ·), -c.bound⟩ x0 ≤ -c.bound := hx0 _ (heqF c hc).2
      rw [evalIneq_negRow] at h2
      linarith
    -- Every `c ∈ C0 \ stF.2` holds STRICTLY at `x0`.
    have hx0_strict : ∀ c ∈ C0, c ∉ stF.2 → evalIneq c x0 < c.bound := by
      intro c hc hnot_eq
      have hle : evalIneq c x0 ≤ c.bound := hx0 c (hsubF c hc)
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        have hno : ⟨c.coeffs.map (- ·), -c.bound⟩ :: stF.1 ∉ LPFeasibility :=
          (hdoneF c hc).resolve_left hnot_eq
        apply hno
        have hlen' : ∀ r ∈ ⟨c.coeffs.map (- ·), -c.bound⟩ :: stF.1, r.coeffs.length ≤ n := by
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · simpa only [List.length_map] using hC0_len c hc
          · exact hlenF r hr
        rw [mem_LPFeasibility_iff_evalIneq hlen']
        refine ⟨x0, fun r hr => ?_⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · rw [evalIneq_negRow, heq]; simp
        · exact hx0 r hr
    -- Bridge `linearSystemOfRows n stF.2` and `evalIneq`.
    set sys := linearSystemOfRows n stF.2
    have hsys_mulVec (x : Fin n → ℚ) :
        sys.matrix.toMatrix *ᵥ x = (fun i : Fin stF.2.length => sys.rhs.getD i.val 0) ↔
          ∀ c ∈ stF.2, evalIneq c x = c.bound := by
      have hrow_eq (i : Fin stF.2.length) :
          (sys.matrix.toMatrix *ᵥ x) i = evalIneq stF.2[i.1] x ∧
          sys.rhs.getD i.val 0 = (stF.2[i.1].bound : ℚ) := by
        constructor
        · simp only [mulVec, dotProduct, evalIneq]
          refine Finset.sum_congr rfl fun j _ => ?_
          change ((stF.2.map fun c => (List.range n).map fun k =>
              (c.coeffs.getD k 0 : ℚ)).getD i.val []).getD j.val 0 * x j = _
          have hj : j.val < n := j.isLt
          have h1 : (stF.2.map fun c => (List.range n).map fun k =>
              (c.coeffs.getD k 0 : ℚ)).getD i.val [] =
              (List.range n).map fun k => (stF.2[i.val].coeffs.getD k 0 : ℚ) := by
            rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map]
          have h2 : ((List.range n).map fun k =>
              (stF.2[i.val].coeffs.getD k 0 : ℚ)).getD j.val 0 =
              (stF.2[i.val].coeffs.getD j.val 0 : ℚ) := by
            rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
          rw [h1, h2]
        · simp only [sys, linearSystemOfRows]
          rw [List.getD_eq_getElem (stF.2.map _) 0 (by simp [i.isLt]), List.getElem_map]
      constructor
      · intro h c hc
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        have h1 := congrFun h ⟨i, hi⟩
        dsimp only at h1
        exact (hrow_eq ⟨i, hi⟩).1.symm.trans (h1.trans (hrow_eq ⟨i, hi⟩).2)
      · intro h
        funext i
        rw [(hrow_eq i).1, (hrow_eq i).2]
        exact h stF.2[i.1] (List.getElem_mem i.2)
    have hcons : ∃ x : Fin n → ℚ,
        sys.matrix.toMatrix *ᵥ x = (fun i : Fin stF.2.length => sys.rhs.getD i.val 0) :=
      ⟨x0, (hsys_mulVec x0).mpr hx0_eq⟩
    have hspec := ratSolve_spec sys
    have hnot_none : (ratSolve sys).solution ≠ none := fun h => hspec.2.mp h hcons
    obtain ⟨xList, hxList⟩ := Option.ne_none_iff_exists'.mp hnot_none
    obtain ⟨hxList_len, hxList_sol⟩ := hspec.1 xList hxList
    let x1 : Fin n → ℚ := fun j => xList.getD j.val 0
    have hx1_eq : ∀ c ∈ stF.2, evalIneq c x1 = c.bound := (hsys_mulVec x1).mp hxList_sol
    -- **Uniqueness**: `x1 = x0`, else the ray `x0 + t • (x1 - x0)` hits a strict constraint of
    -- `C0`.
    have hx1_eq_x0 : x1 = x0 := by
      by_contra hne
      obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hne
      let d : Fin n → ℚ := x1 - x0
      have hd_eq : ∀ c ∈ stF.2, evalIneq c d = 0 := by
        intro c hc
        rw [evalIneq_sub, hx1_eq c hc, hx0_eq c hc, sub_self]
      have hd_j0 : d j0 ≠ 0 := sub_ne_zero.mpr hj0
      let Spos : Finset LinearInequality :=
        C0.toFinset.filter fun c => c ∉ stF.2 ∧ 0 < evalIneq c d
      have hSpos_ne : Spos.Nonempty := by
        rcases lt_or_gt_of_ne hd_j0 with hneg | hpos
        · let c_neg : LinearInequality := ⟨unitIntVec n j0.val (-1), M⟩
          have hc_mem : c_neg ∈ C0 := by
            refine List.mem_append_right _ ?_
            simp only [boxConstraints, List.mem_append, List.mem_map, List.mem_range]
            exact Or.inr ⟨j0.val, j0.isLt, rfl⟩
          have hval : 0 < evalIneq c_neg d := by
            rw [evalIneq_unitIntVec j0 (-1) M d]; simp; linarith
          have hnot : c_neg ∉ stF.2 := fun h => by linarith [hd_eq c_neg h]
          exact ⟨c_neg, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hc_mem, hnot, hval⟩⟩
        · let c_pos : LinearInequality := ⟨unitIntVec n j0.val 1, M⟩
          have hc_mem : c_pos ∈ C0 := by
            refine List.mem_append_right _ ?_
            simp only [boxConstraints, List.mem_append, List.mem_map, List.mem_range]
            exact Or.inl ⟨j0.val, j0.isLt, rfl⟩
          have hval : 0 < evalIneq c_pos d := by
            rw [evalIneq_unitIntVec j0 1 M d]; simp; linarith
          have hnot : c_pos ∉ stF.2 := fun h => by linarith [hd_eq c_pos h]
          exact ⟨c_pos, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hc_mem, hnot, hval⟩⟩
      let stepT : LinearInequality → ℚ := fun c => (c.bound - evalIneq c x0) / evalIneq c d
      obtain ⟨cStar, hcStar_mem, hcStar_min⟩ := Finset.exists_min_image Spos stepT hSpos_ne
      obtain ⟨hcStar_C0, hcStar_not, hcStar_pos⟩ := Finset.mem_filter.mp hcStar_mem
      rw [List.mem_toFinset] at hcStar_C0
      set tStar : ℚ := stepT cStar
      have htStar_pos : 0 < tStar :=
        div_pos (sub_pos.mpr (hx0_strict cStar hcStar_C0 hcStar_not)) hcStar_pos
      let xStar : Fin n → ℚ := x0 + tStar • d
      have hxStar_C0 : ∀ c ∈ C0, evalIneq c xStar ≤ c.bound := by
        intro c hc
        rw [evalIneq_add, evalIneq_smul]
        by_cases hce : c ∈ stF.2
        · rw [hd_eq c hce, mul_zero, add_zero, hx0_eq c hce]
        · by_cases hpos : 0 < evalIneq c d
          · have hcS : c ∈ Spos :=
              Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hc, hce, hpos⟩
            have hle_t : tStar ≤ (c.bound - evalIneq c x0) / evalIneq c d := hcStar_min c hcS
            have hmul := (le_div_iff₀ hpos).mp hle_t
            linarith
          · push Not at hpos
            have hmul : tStar * evalIneq c d ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos htStar_pos.le hpos
            linarith [hx0 c (hsubF c hc)]
      have hxStar_hit : evalIneq cStar xStar = cStar.bound := by
        rw [evalIneq_add, evalIneq_smul, show tStar = (cStar.bound - evalIneq cStar x0) /
          evalIneq cStar d from rfl, div_mul_cancel₀ _ hcStar_pos.ne']
        ring
      have hno : ⟨cStar.coeffs.map (- ·), -cStar.bound⟩ :: stF.1 ∉ LPFeasibility :=
        (hdoneF cStar hcStar_C0).resolve_left hcStar_not
      apply hno
      have hlen' : ∀ r ∈ ⟨cStar.coeffs.map (- ·), -cStar.bound⟩ :: stF.1, r.coeffs.length ≤ n := by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · simpa only [List.length_map] using hC0_len cStar hcStar_C0
        · exact hlenF r hr
      rw [mem_LPFeasibility_iff_evalIneq hlen']
      refine ⟨xStar, fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · rw [evalIneq_negRow, hxStar_hit]; simp
      · rcases hsrcF r hr with h | ⟨c', hc', rfl⟩
        · exact hxStar_C0 r h
        · rw [evalIneq_negRow, evalIneq_add, evalIneq_smul,
            hd_eq c' hc', mul_zero, add_zero, hx0_eq c' hc']
          simp
    have hlpSolve_eq : lpSolve C = some xList := by
      simp only [lpSolve, hfeas, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact hxList
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [hlpSolve_eq, Option.some.injEq] at hx
      subst hx
      refine ⟨hxList_len, fun c hc => ?_⟩
      have hclen : c.coeffs.length ≤ n := length_le_lpNumVars hc
      have heval := hx0 c (hsubF c (List.mem_append_left _ hc))
      rw [← hx1_eq_x0, evalIneq_eq_range hclen] at heval
      refine (Finset.sum_congr rfl fun j hj => ?_).trans_le heval
      have hj_lt : j < n := (Finset.mem_range.mp hj).trans_le hclen
      simp [x1, hj_lt]
    · rw [hlpSolve_eq]
      simp [hC]
  · have hfeas : lpFeasible C = false :=
      Bool.eq_false_iff.mpr fun h => hC ((lpFeasible_eq_true_iff C).mp h)
    have hnone : lpSolve C = none := by
      simp [lpSolve, hfeas]
    exact ⟨fun x hx => by rw [hnone] at hx; simp at hx, by simp [hnone, hC]⟩

/-- Direct corollary of `lpSolve_spec` for feasible systems. -/
theorem lpSolve_eq_some_of_mem {C : List LinearInequality} (hC : C ∈ LPFeasibility) :
    ∃ x : List ℚ, lpSolve C = some x ∧ x.length = lpNumVars C ∧
      ∀ c ∈ C, ∑ j ∈ Finset.range c.coeffs.length,
        (c.coeffs.getD j 0 : ℚ) * x.getD j 0 ≤ c.bound := by
  have hspec := lpSolve_spec C
  have hne : lpSolve C ≠ none := fun h => hspec.2.mp h hC
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hne
  exact ⟨x, hx, hspec.1 x hx⟩

end Papers.arxiv_2601_13410
