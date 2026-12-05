module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Scheder, Johannes Tantow, "Solving
   Stackelberg Vertex Cover on trees using split and join", arXiv:2607.16078,
   https://arxiv.org/abs/2607.16078. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16078.CramerDet
public import Papers.arxiv_2607_16078.IntPrices
public import Papers.arxiv_2607_16078.LinearProgram
import CslibFrontier.Algorithms.Lean.Simplex.LinearProgram
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Polynomial-Time Cramer LP Solver for Bounded-Visibility Stackelberg Components

This module implements an exact polynomial-time rational Cramer basic-feasible-solution solver
`cramerSolveLP` for linear programs of the form
`max ∑_{j=0}^{k-1} x_j` subject to `x ≥ 0` and `∑_{j : mask.testBit j} x_j ≤ rhs[mask]`
(`0 ≤ mask < m`), given unary padding `budget ≥ (k + m) ^ k`.

Using `CramerDet.lean` (`boundedTuples`, `allPerms`, `listDet`), `cramerSolveLP` enumerates all
`k`-tuples of tight constraints (from the `k` non-negativity bounds and `m` subset inequalities),
solves each nonsingular `k × k` integer system exactly via Cramer's rule in `encIntBin`, verifies
feasibility in `ℤ`, maximizes the exact rational objective `num / den` by cross-multiplication,
and divides `best.1 / best.2` via `PolyTime.Nat.BinaryDiv`.

Exactness (`cramerBestFrac_spec` and `cramerSolveLP_eq_optRev_sold`) is proved by combining
`Cslib.Algorithms.Lean.Simplex.simplex_slackDictionary_spec`, `Matrix.mulVec_cramer`, and
`exists_int_opt_pricing` (`IntPrices.lean`).

## Main definitions

* `Papers.arxiv_2607_16078.rowCoeffInt`, `rowRhsInt`, `buildSubMatrix`, `buildSubRhs`,
  `replaceCol`, `evalCramerCandidate`, `maxFracList`, `cramerBestFrac`, `cramerSolveLP`.

## Main results

* `Papers.arxiv_2607_16078.computableInPolyTime_cramerSolveLP`.
* `Papers.arxiv_2607_16078.cramerBestFrac_spec`.
* `Papers.arxiv_2607_16078.cramerSolveLP_eq_optRev_sold`.
-/

public section

namespace Papers.arxiv_2607_16078

open scoped BigOperators ENNReal NNReal Matrix
open SimpleGraph Cslib.Algorithms.Lean.Simplex Turing.MultiTapeTM ComputableInPolyTime

section CramerDefs

/-- Coefficient `(r, j)` of the extended constraint system: rows `r < k` are unit vectors `e_r`
(for tight non-negativity `x_r = 0`); rows `r ≥ k` are indicator vectors of subset `r - k`. -/
@[expose] def rowCoeffInt (k r j : ℕ) : ℤ :=
  if decide (r < k) then (if j == r then 1 else 0)
  else if (r - k).testBit j then 1 else 0

/-- Right-hand side of row `r` in the extended constraint system. -/
@[expose] def rowRhsInt (k : ℕ) (rhs : List ℕ) (r : ℕ) : ℤ :=
  if decide (r < k) then 0 else (rhs.getD (r - k) 0 : ℤ)

/-- Build the `k × k` integer matrix whose `i`-th row is row `rows[i]`. -/
@[expose] def buildSubMatrix (k : ℕ) (rows : List ℕ) : List (List ℤ) :=
  rows.map fun r => (List.range k).map fun j => rowCoeffInt k r j

/-- Build the length-`k` integer right-hand side vector for `rows`. -/
@[expose] def buildSubRhs (k : ℕ) (rhs : List ℕ) (rows : List ℕ) : List ℤ :=
  rows.map fun r => rowRhsInt k rhs r

/-- Replace column `colIdx` of matrix `mat` with vector `colVec`. -/
@[expose] def replaceCol (mat : List (List ℤ)) (colVec : List ℤ) (colIdx : ℕ) : List (List ℤ) :=
  (mat.zip colVec).map fun p =>
    (p.1.zipIdx).map fun q => if q.2 == colIdx then p.2 else q.1

/-- Evaluate a single candidate `k`-tuple of constraint rows via Cramer's rule in `ℤ`, returning
`(objNum, den)` with `den > 0` if nonsingular and LP-feasible, or `(0, 1)` otherwise. -/
@[expose] def evalCramerCandidate (k : ℕ) (perms : List (List ℕ)) (rhs : List ℕ)
    (rows : List ℕ) : ℕ × ℕ :=
  let mat := buildSubMatrix k rows
  let vecB := buildSubRhs k rhs rows
  let detM := listDet k perms mat
  if detM == 0 then (0, 1)
  else
    let isNeg := decide (detM < 0)
    let denZ : ℤ := if isNeg then -detM else detM
    let posNums : List ℤ := (List.range k).map fun j =>
      let numJ := listDet k perms (replaceCol mat vecB j)
      if isNeg then -numJ else numJ
    let nonnegOk := posNums.all fun z => decide (0 ≤ z)
    let constrOk := (List.range rhs.length).all fun mask =>
      let lhs : ℤ := ((List.range k).map fun j =>
        if mask.testBit j then posNums.getD j 0 else 0).sum
      decide (lhs ≤ denZ * (rhs.getD mask 0 : ℤ))
    if nonnegOk && constrOk then (posNums.sum.toNat, denZ.toNat) else (0, 1)

/-- Pick the maximum rational `num / den` from a list of positive-denominator pairs `(num, den)`. -/
@[expose] def maxFracList (cands : List (ℕ × ℕ)) : ℕ × ℕ :=
  cands.foldl (fun best cur => if decide (best.1 * cur.2 < cur.1 * best.2) then cur else best)
    (0, 1)

/-- Maximum exact rational objective `(num, den)` over all Cramer candidates within `budget`. -/
@[expose] def cramerBestFrac (k : ℕ) (rhs : List ℕ) (budget : ℕ) : ℕ × ℕ :=
  let perms := allPerms k budget
  let rowTuples := boundedTuples (k + rhs.length) k budget
  maxFracList (rowTuples.map fun rows => evalCramerCandidate k perms rhs rows)

/-- Exact natural-number optimal objective computed by the Cramer LP solver (exact whenever the LP
optimum is an integer and `(k + rhs.length) ^ k ≤ budget`). -/
@[expose] def cramerSolveLP (k : ℕ) (rhs : List ℕ) (budget : ℕ) : ℕ :=
  let f := cramerBestFrac k rhs budget
  f.1 / f.2

end CramerDefs

section CramerPolyTime

private def encMatZ : List (List ℤ) ↪ List Bool := encList (encList encIntBin)

private def encPerms : List (List ℕ) ↪ List Bool := encList (encList encUnary)

private def encCandPar : ((ℕ × List (List ℕ)) × List ℕ) ↪ List Bool :=
  encPair (encPair encUnary encPerms) (encList encNat)

private lemma pt_andBool {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x => f x && g x) enc encBool :=
  (ComputableInPolyTime.ite' hf hg (ComputableInPolyTime.const false)).of_enc_eq fun x => by
    cases f x <;> rfl

private lemma pt_rowCoeffInt :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => rowCoeffInt p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encIntBin := by
  let encIn := encPair (encPair encUnary encUnary) encUnary
  have hk : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.fst _ encUnary)
  have hr : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.fst _ encUnary)
  have hj : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encIn encUnary :=
    ComputableInPolyTime.snd _ encUnary
  have hlt := ComputableInPolyTime.unary_lt' hr hk
  have heq := ComputableInPolyTime.unary_beq hj hr
  have hbit := ComputableInPolyTime.unary_testBit' (ComputableInPolyTime.unary_sub' hr hk) hj
  exact (ComputableInPolyTime.ite' hlt
    (ComputableInPolyTime.ite' heq (ComputableInPolyTime.const (1 : ℤ))
      (ComputableInPolyTime.const (0 : ℤ)))
    (ComputableInPolyTime.ite' hbit (ComputableInPolyTime.const (1 : ℤ))
      (ComputableInPolyTime.const (0 : ℤ)))).of_enc_eq fun _ => congrArg encIntBin rfl

private lemma pt_rowRhsInt :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => rowRhsInt p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encNat)) encUnary) encIntBin := by
  let encIn := encPair (encPair encUnary (encList encNat)) encUnary
  have hk : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary _).comp (ComputableInPolyTime.fst _ encUnary)
  have hrhs : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => p.1.2) encIn (encList encNat) :=
    (ComputableInPolyTime.snd encUnary _).comp (ComputableInPolyTime.fst _ encUnary)
  have hr : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => p.2) encIn encUnary :=
    ComputableInPolyTime.snd _ encUnary
  have hlt := ComputableInPolyTime.unary_lt' hr hk
  have hval := ComputableInPolyTime.intBin_natCast.comp
    (ComputableInPolyTime.listGetDWithInput hrhs (ComputableInPolyTime.unary_sub' hr hk) 0)
  exact (ComputableInPolyTime.ite' hlt (ComputableInPolyTime.const (0 : ℤ)) hval).of_enc_eq
    fun _ => congrArg encIntBin rfl

private lemma pt_buildSubMatrix :
    ComputableInPolyTime (fun p : ℕ × List ℕ => buildSubMatrix p.1 p.2)
      (encPair encUnary (encList encUnary)) encMatZ := by
  have hrow : ComputableInPolyTime
      (fun q : ℕ × ℕ => (List.range q.1).map fun j => rowCoeffInt q.1 q.2 j)
      (encPair encUnary encUnary) (encList encIntBin) :=
    ComputableInPolyTime.mapWith pt_rowCoeffInt
      (ComputableInPolyTime.id' (encIn := encPair encUnary encUnary))
      (ComputableInPolyTime.unary_range' (ComputableInPolyTime.fst encUnary encUnary))
  exact (ComputableInPolyTime.mapWith hrow (ComputableInPolyTime.fst encUnary _)
    (ComputableInPolyTime.snd encUnary _)).of_enc_eq fun _ => congrArg encMatZ rfl

private lemma pt_buildSubRhs :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => buildSubRhs p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encNat)) (encList encUnary)) (encList encIntBin) :=
  (ComputableInPolyTime.mapWith pt_rowRhsInt (ComputableInPolyTime.fst _ _)
    (ComputableInPolyTime.snd _ _)).of_enc_eq fun _ => congrArg (encList encIntBin) rfl

private lemma pt_replaceCol :
    ComputableInPolyTime (fun p : (List (List ℤ) × List ℤ) × ℕ => replaceCol p.1.1 p.1.2 p.2)
      (encPair (encPair encMatZ (encList encIntBin)) encUnary) encMatZ := by
  let encIn := encPair (encPair encMatZ (encList encIntBin)) encUnary
  have hzip : ComputableInPolyTime
      (fun p : (List (List ℤ) × List ℤ) × ℕ => p.1.1.zip p.1.2)
      encIn (encList (encPair (encList encIntBin) encIntBin)) :=
    (ComputableInPolyTime.zip (encList encIntBin) encIntBin).comp (ComputableInPolyTime.fst _ _)
  have hcell : ComputableInPolyTime
      (fun r : (ℕ × ℤ) × (ℤ × ℕ) => if r.2.2 == r.1.1 then r.1.2 else r.2.1)
      (encPair (encPair encUnary encIntBin) (encPair encIntBin encUnary)) encIntBin :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_beq
        ((ComputableInPolyTime.snd encIntBin encUnary).comp (ComputableInPolyTime.snd _ _))
        ((ComputableInPolyTime.fst encUnary encIntBin).comp (ComputableInPolyTime.fst _ _)))
      ((ComputableInPolyTime.snd encUnary encIntBin).comp (ComputableInPolyTime.fst _ _))
      ((ComputableInPolyTime.fst encIntBin encUnary).comp (ComputableInPolyTime.snd _ _))
  have hrow : ComputableInPolyTime
      (fun q : ℕ × (List ℤ × ℤ) =>
        (q.2.1.zipIdx).map fun r => if r.2 == q.1 then q.2.2 else r.1)
      (encPair encUnary (encPair (encList encIntBin) encIntBin)) (encList encIntBin) :=
    ComputableInPolyTime.mapWith hcell
      ((ComputableInPolyTime.fst encUnary _).prod
        ((ComputableInPolyTime.snd (encList encIntBin) encIntBin).comp
          (ComputableInPolyTime.snd encUnary _)))
      ((ComputableInPolyTime.zipIdx encIntBin).comp
        ((ComputableInPolyTime.fst (encList encIntBin) encIntBin).comp
          (ComputableInPolyTime.snd encUnary _)))
  exact (ComputableInPolyTime.mapWith hrow (ComputableInPolyTime.snd _ encUnary) hzip).of_enc_eq
    fun _ => congrArg encMatZ rfl

private lemma pt_evalCramer_posNums :
    ComputableInPolyTime
      (fun p : ((ℕ × List (List ℕ)) × (List (List ℤ) × List ℤ)) × Bool =>
        (List.range p.1.1.1).map fun j =>
          let numJ := listDet p.1.1.1 p.1.1.2 (replaceCol p.1.2.1 p.1.2.2 j)
          if p.2 then -numJ else numJ)
      (encPair (encPair (encPair encUnary encPerms) (encPair encMatZ (encList encIntBin))) encBool)
      (encList encIntBin) := by
  let encP := encPair (encPair (encPair encUnary encPerms) (encPair encMatZ (encList encIntBin)))
    encBool
  let encQ := encPair encP encUnary
  have hbody : ComputableInPolyTime
      (fun q : (((ℕ × List (List ℕ)) × (List (List ℤ) × List ℤ)) × Bool) × ℕ =>
        let numJ := listDet q.1.1.1.1 q.1.1.1.2 (replaceCol q.1.1.2.1 q.1.1.2.2 q.2)
        if q.1.2 then -numJ else numJ)
      encQ encIntBin := by
    have hp : ComputableInPolyTime (fun q : _ => q.1) encQ encP :=
      ComputableInPolyTime.fst encP encUnary
    have hj : ComputableInPolyTime (fun q : _ => q.2) encQ encUnary :=
      ComputableInPolyTime.snd encP encUnary
    have hkp : ComputableInPolyTime (fun q : _ => q.1.1.1) encQ (encPair encUnary encPerms) :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ encBool).comp hp)
    have hmv : ComputableInPolyTime (fun q : _ => q.1.1.2) encQ
        (encPair encMatZ (encList encIntBin)) :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ encBool).comp hp)
    have hneg : ComputableInPolyTime (fun q : _ => q.1.2) encQ encBool :=
      (ComputableInPolyTime.snd _ encBool).comp hp
    have hrep := pt_replaceCol.comp (hmv.prod hj)
    have hnum := computableInPolyTime_listDet.comp (hkp.prod hrep)
    exact ComputableInPolyTime.ite' hneg (ComputableInPolyTime.intBin_neg.comp hnum) hnum
  exact ComputableInPolyTime.mapWith hbody (ComputableInPolyTime.id' (encIn := encP))
    (ComputableInPolyTime.unary_range'
      ((ComputableInPolyTime.fst encUnary encPerms).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ encBool))))

private lemma pt_evalCramer_constrOk :
    ComputableInPolyTime
      (fun p : ((ℕ × List ℕ) × ℤ) × List ℤ =>
        (List.range p.1.1.2.length).all fun mask =>
          let lhs : ℤ := ((List.range p.1.1.1).map fun j =>
            if mask.testBit j then p.2.getD j 0 else 0).sum
          decide (lhs ≤ p.1.2 * (p.1.1.2.getD mask 0 : ℤ)))
      (encPair (encPair (encPair encUnary (encList encNat)) encIntBin) (encList encIntBin))
      encBool := by
  let encIn := encPair (encPair (encPair encUnary (encList encNat)) encIntBin) (encList encIntBin)
  let encQ := encPair encIn encUnary
  have hterm : ComputableInPolyTime
      (fun r : (List ℤ × ℕ) × ℕ => if r.1.2.testBit r.2 then r.1.1.getD r.2 0 else 0)
      (encPair (encPair (encList encIntBin) encUnary) encUnary) encIntBin :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_testBit'
        ((ComputableInPolyTime.snd (encList encIntBin) encUnary).comp
          (ComputableInPolyTime.fst _ encUnary))
        (ComputableInPolyTime.snd _ encUnary))
      (ComputableInPolyTime.listGetDWithInput
        ((ComputableInPolyTime.fst (encList encIntBin) encUnary).comp
          (ComputableInPolyTime.fst _ encUnary))
        (ComputableInPolyTime.snd _ encUnary) (0 : ℤ))
      (ComputableInPolyTime.const (0 : ℤ))
  have htest : ComputableInPolyTime
      (fun q : (((ℕ × List ℕ) × ℤ) × List ℤ) × ℕ =>
        let lhs : ℤ := ((List.range q.1.1.1.1).map fun j =>
          if q.2.testBit j then q.1.2.getD j 0 else 0).sum
        decide (lhs ≤ q.1.1.2 * (q.1.1.1.2.getD q.2 0 : ℤ)))
      encQ encBool := by
    have hq1 : ComputableInPolyTime (fun q : _ => q.1) encQ encIn :=
      ComputableInPolyTime.fst encIn encUnary
    have hmask : ComputableInPolyTime (fun q : _ => q.2) encQ encUnary :=
      ComputableInPolyTime.snd encIn encUnary
    have hk : ComputableInPolyTime (fun q : _ => q.1.1.1.1) encQ encUnary :=
      (ComputableInPolyTime.fst encUnary _).comp
        ((ComputableInPolyTime.fst _ encIntBin).comp ((ComputableInPolyTime.fst _ _).comp hq1))
    have hrhs : ComputableInPolyTime (fun q : _ => q.1.1.1.2) encQ (encList encNat) :=
      (ComputableInPolyTime.snd encUnary _).comp
        ((ComputableInPolyTime.fst _ encIntBin).comp ((ComputableInPolyTime.fst _ _).comp hq1))
    have hden : ComputableInPolyTime (fun q : _ => q.1.1.2) encQ encIntBin :=
      (ComputableInPolyTime.snd _ encIntBin).comp ((ComputableInPolyTime.fst _ _).comp hq1)
    have hnums : ComputableInPolyTime (fun q : _ => q.1.2) encQ (encList encIntBin) :=
      (ComputableInPolyTime.snd _ _).comp hq1
    have hlhs : ComputableInPolyTime
        (fun q : (((ℕ × List ℕ) × ℤ) × List ℤ) × ℕ =>
          ((List.range q.1.1.1.1).map fun j =>
            if q.2.testBit j then q.1.2.getD j 0 else 0).sum)
        encQ encIntBin :=
      ComputableInPolyTime.intBin_sum.comp
        (ComputableInPolyTime.mapWith hterm (hnums.prod hmask)
          (ComputableInPolyTime.unary_range' hk))
    have hbound := ComputableInPolyTime.intBin_mul' hden
      (ComputableInPolyTime.intBin_natCast.comp
        (ComputableInPolyTime.listGetDWithInput hrhs hmask 0))
    exact ComputableInPolyTime.intBin_le' hlhs hbound
  have hrhs0 : ComputableInPolyTime
      (fun p : ((ℕ × List ℕ) × ℤ) × List ℤ => p.1.1.2) encIn (encList encNat) :=
    (ComputableInPolyTime.snd encUnary _).comp
      ((ComputableInPolyTime.fst _ encIntBin).comp (ComputableInPolyTime.fst _ _))
  exact ComputableInPolyTime.allWithInput
    (test := fun (p : ((ℕ × List ℕ) × ℤ) × List ℤ) (mask : ℕ) =>
      let lhs : ℤ := ((List.range p.1.1.1).map fun j =>
        if mask.testBit j then p.2.getD j 0 else 0).sum
      decide (lhs ≤ p.1.2 * (p.1.1.2.getD mask 0 : ℤ)))
    (ComputableInPolyTime.unary_range' ((ComputableInPolyTime.length_list encNat).comp hrhs0))
    htest

private lemma pt_evalCramerCandidate :
    ComputableInPolyTime
      (fun p : ((ℕ × List (List ℕ)) × List ℕ) × List ℕ =>
        evalCramerCandidate p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair encCandPar (encList encUnary)) (encPair encNat encNat) := by
  let encIn := encPair encCandPar (encList encUnary)
  have hkp : ComputableInPolyTime (fun p : ((ℕ × List (List ℕ)) × List ℕ) × List ℕ => p.1.1)
      encIn (encPair encUnary encPerms) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst encCandPar _)
  have hk : ComputableInPolyTime (fun p : ((ℕ × List (List ℕ)) × List ℕ) × List ℕ => p.1.1.1)
      encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encPerms).comp hkp
  have hrhs : ComputableInPolyTime (fun p : ((ℕ × List (List ℕ)) × List ℕ) × List ℕ => p.1.2)
      encIn (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst encCandPar _)
  have hrows : ComputableInPolyTime (fun p : ((ℕ × List (List ℕ)) × List ℕ) × List ℕ => p.2)
      encIn (encList encUnary) :=
    ComputableInPolyTime.snd encCandPar _
  have hmat := pt_buildSubMatrix.comp (hk.prod hrows)
  have hvecB := pt_buildSubRhs.comp ((hk.prod hrhs).prod hrows)
  have hdet := computableInPolyTime_listDet.comp (hkp.prod hmat)
  have hzero := ComputableInPolyTime.intBin_isZero.comp hdet
  have hneg := ComputableInPolyTime.intBin_isNeg.comp hdet
  have hden := ComputableInPolyTime.ite' hneg (ComputableInPolyTime.intBin_neg.comp hdet) hdet
  have hposNums := pt_evalCramer_posNums.comp ((hkp.prod (hmat.prod hvecB)).prod hneg)
  have hnonneg : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℕ)) × List ℕ) × List ℕ =>
        ((List.range p.1.1.1).map fun j =>
          let numJ := listDet p.1.1.1 p.1.1.2
            (replaceCol (buildSubMatrix p.1.1.1 p.2) (buildSubRhs p.1.1.1 p.1.2 p.2) j)
          if decide (listDet p.1.1.1 p.1.1.2 (buildSubMatrix p.1.1.1 p.2) < 0) then -numJ
          else numJ).all fun z => decide (0 ≤ z))
      encIn encBool :=
    ComputableInPolyTime.allWithInput
      (test := fun (_ : ((ℕ × List (List ℕ)) × List ℕ) × List ℕ) (z : ℤ) => decide (0 ≤ z))
      hposNums
      (ComputableInPolyTime.intBin_le' (ComputableInPolyTime.const (0 : ℤ))
        (ComputableInPolyTime.snd encIn encIntBin))
  have hconstr := pt_evalCramer_constrOk.comp (((hk.prod hrhs).prod hden).prod hposNums)
  have hpair := (ComputableInPolyTime.intBin_toNat.comp
      (ComputableInPolyTime.intBin_sum.comp hposNums)).prod
    (ComputableInPolyTime.intBin_toNat.comp hden)
  have hres := ComputableInPolyTime.ite' hzero (ComputableInPolyTime.const (0, 1))
    (ComputableInPolyTime.ite' (pt_andBool hnonneg hconstr) hpair
      (ComputableInPolyTime.const (0, 1)))
  refine hres.of_enc_eq fun p => congrArg (encPair encNat encNat) ?_
  dsimp only [evalCramerCandidate]
  by_cases hz : listDet p.1.1.1 p.1.1.2 (buildSubMatrix p.1.1.1 p.2) = 0
  · simp [hz]
  · simp [hz]

private def encFrac : (ℕ × ℕ) ↪ List Bool := encPair encNat encNat

private def maxFracStep (best cur : ℕ × ℕ) : ℕ × ℕ :=
  if decide (best.1 * cur.2 < cur.1 * best.2) then cur else best

private lemma pt_maxFracStep :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => maxFracStep q.1 q.2)
      (encPair encFrac encFrac) encFrac := by
  have hb1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1)
      (encPair encFrac encFrac) encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.fst encFrac encFrac)
  have hb2 : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.2)
      (encPair encFrac encFrac) encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.fst encFrac encFrac)
  have hc1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2.1)
      (encPair encFrac encFrac) encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd encFrac encFrac)
  have hc2 : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2.2)
      (encPair encFrac encFrac) encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd encFrac encFrac)
  exact ComputableInPolyTime.ite'
    (ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.binary_mul' hb1 hc2) (ComputableInPolyTime.binary_mul' hc1 hb2))
    (ComputableInPolyTime.snd encFrac encFrac) (ComputableInPolyTime.fst encFrac encFrac)

private lemma pt_maxFracList :
    ComputableInPolyTime maxFracList (encList encFrac) encFrac := by
  have hbound : PolyBounded (fun l => (encList encFrac l).length)
      (fun l => (encList encFrac l).length + (encFrac (0, 1)).length) :=
    PolyBounded.self.add (PolyBounded.const _)
  have hfold := ComputableInPolyTime.foldl_spec
    (encIn := encList encFrac) (encB := encFrac) (encA := encFrac) (encL := encList encFrac)
    (list := id)
    (init := fun _ => (0, 1))
    (step := maxFracStep)
    (ComputableInPolyTime.id' (encIn := encList encFrac)) (ComputableInPolyTime.const (0, 1))
    pt_maxFracStep
    (invariant := fun l _ best => best = (0, 1) ∨ best ∈ l)
    (fun _ => Or.inl rfl)
    (fun l _ best cur hpref hinv => by
      dsimp only [maxFracStep]
      by_cases hlt : best.1 * cur.2 < cur.1 * best.2
      · simp only [hlt, decide_true, ↓reduceIte]
        exact Or.inr (hpref.subset (by simp))
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact hinv)
    hbound
    (fun l _ best _ hinv => by
      rcases hinv with rfl | hmem
      · omega
      · have := SizedListEncoding.length_elem_le (encA := encFrac) (encL := encList encFrac)
          l best hmem
        omega)
  exact hfold.1.of_enc_eq fun _ => congrArg encFrac rfl

/-- Polynomial-time computability of the exact rational Cramer LP solver `cramerSolveLP` on
`(k, rhs, budget)` with `k` and `budget` in unary and `rhs` in binary. -/
theorem computableInPolyTime_cramerSolveLP :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => cramerSolveLP p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encNat)) encUnary) encNat := by
  let encIn := encPair (encPair encUnary (encList encNat)) encUnary
  have hk : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary _).comp (ComputableInPolyTime.fst _ encUnary)
  have hrhs : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => p.1.2) encIn (encList encNat) :=
    (ComputableInPolyTime.snd encUnary _).comp (ComputableInPolyTime.fst _ encUnary)
  have hB : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => p.2) encIn encUnary :=
    ComputableInPolyTime.snd _ encUnary
  have hperms := computableInPolyTime_allPerms.comp (hk.prod hB)
  have htups := computableInPolyTime_boundedTuples.comp
    (((ComputableInPolyTime.unary_add' hk
      ((ComputableInPolyTime.length_list encNat).comp hrhs)).prod hk).prod hB)
  have hcands := ComputableInPolyTime.mapWith pt_evalCramerCandidate
    ((hk.prod hperms).prod hrhs) htups
  have hbest : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × ℕ => cramerBestFrac p.1.1 p.1.2 p.2)
      encIn (encPair encNat encNat) :=
    (pt_maxFracList.comp hcands).of_enc_eq fun _ => congrArg (encPair encNat encNat) rfl
  exact (ComputableInPolyTime.binary_div'
    ((ComputableInPolyTime.fst encNat encNat).comp hbest)
    ((ComputableInPolyTime.snd encNat encNat).comp hbest)).of_enc_eq fun _ => congrArg encNat rfl

end CramerPolyTime

section CramerExactness

private lemma maxFracList_spec (cands : List (ℕ × ℕ)) (hpos : ∀ p ∈ cands, 0 < p.2) :
    0 < (maxFracList cands).2 ∧
    ((maxFracList cands) = (0, 1) ∨ maxFracList cands ∈ cands) ∧
    ∀ p ∈ cands, (p.1 : ℝ) / (p.2 : ℝ) ≤
      ((maxFracList cands).1 : ℝ) / ((maxFracList cands).2 : ℝ) := by
  have hfold : ∀ (l : List (ℕ × ℕ)) (init : ℕ × ℕ),
      0 < init.2 → (∀ p ∈ l, 0 < p.2) →
      let res := l.foldl (fun best cur =>
        if decide (best.1 * cur.2 < cur.1 * best.2) then cur else best) init
      0 < res.2 ∧ (res = init ∨ res ∈ l) ∧
      (init.1 : ℝ) / (init.2 : ℝ) ≤ (res.1 : ℝ) / (res.2 : ℝ) ∧
      ∀ p ∈ l, (p.1 : ℝ) / (p.2 : ℝ) ≤ (res.1 : ℝ) / (res.2 : ℝ) := by
    intro l
    induction l with
    | nil => intro init h0 _; exact ⟨h0, Or.inl rfl, le_rfl, fun _ h => nomatch h⟩
    | cons a rest ih =>
      intro init h0 hl
      have haPos : 0 < a.2 := hl a List.mem_cons_self
      have hrestPos : ∀ p ∈ rest, 0 < p.2 := fun p hp => hl p (List.mem_cons_of_mem _ hp)
      set next := if decide (init.1 * a.2 < a.1 * init.2) then a else init
      have hnextPos : 0 < next.2 := by
        dsimp only [next]; split <;> assumption
      have hinitLe : (init.1 : ℝ) / (init.2 : ℝ) ≤ (next.1 : ℝ) / (next.2 : ℝ) := by
        dsimp only [next]
        by_cases hlt : init.1 * a.2 < a.1 * init.2
        · simp only [hlt, decide_true, ↓reduceIte]
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr h0) (Nat.cast_pos.mpr haPos)]
          exact_mod_cast le_of_lt hlt
        · simp [hlt]
      have haLe : (a.1 : ℝ) / (a.2 : ℝ) ≤ (next.1 : ℝ) / (next.2 : ℝ) := by
        dsimp only [next]
        by_cases hlt : init.1 * a.2 < a.1 * init.2
        · simp [hlt]
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr haPos) (Nat.cast_pos.mpr h0)]
          exact_mod_cast Nat.le_of_not_lt hlt
      obtain ⟨h1, h2, h3, h4⟩ := ih next hnextPos hrestPos
      refine ⟨h1, ?_, hinitLe.trans h3, fun p hp => ?_⟩
      · simp only [List.foldl_cons]
        rcases h2 with heq | hmem
        · change rest.foldl _ next = next at heq
          rw [heq]
          dsimp only [next]
          split
          · exact Or.inr List.mem_cons_self
          · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hmem)
      · rcases List.mem_cons.mp hp with rfl | hpRest
        · exact haLe.trans h3
        · exact h4 p hpRest
  obtain ⟨h1, h2, _, h4⟩ := hfold cands (0, 1) Nat.one_pos hpos
  exact ⟨h1, h2, h4⟩

private lemma replaceCol_getD {k : ℕ} {mat : List (List ℤ)} {vecB : List ℤ}
    (hlenM : mat.length = k) (hrowM : ∀ r ∈ mat, r.length = k) (hlenB : vecB.length = k)
    (colIdx : Fin k) (i j : Fin k) :
    ((replaceCol mat vecB colIdx.val).getD i.val []).getD j.val 0 =
      if j = colIdx then vecB.getD i.val 0 else (mat.getD i.val []).getD j.val 0 := by
  dsimp only [replaceCol]
  have hzipLen : (mat.zip vecB).length = k := by simp [hlenM, hlenB]
  have hiZ : i.val < ((mat.zip vecB).map fun p =>
      (p.1.zipIdx).map fun q => if q.2 == colIdx.val then p.2 else q.1).length := by
    simp [hzipLen]
  have hrowEq :
      ((mat.zip vecB).map fun p =>
        (p.1.zipIdx).map fun q => if q.2 == colIdx.val then p.2 else q.1).getD i.val [] =
      ((mat[i.val]'(by omega)).zipIdx).map fun q =>
        if q.2 == colIdx.val then (vecB[i.val]'(by omega)) else q.1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiZ, Option.getD_some,
      List.getElem_map, List.getElem_zip]
  rw [hrowEq]
  have hiM : i.val < mat.length := by omega
  have hiB : i.val < vecB.length := by omega
  have hriLen : mat[i.val].length = k := hrowM _ (List.getElem_mem hiM)
  have hjZ : j.val < ((mat[i.val].zipIdx).map fun q =>
      if q.2 == colIdx.val then vecB[i.val] else q.1).length := by
    simp [hriLen]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjZ, Option.getD_some,
    List.getElem_map, List.getElem_zipIdx]
  simp only [Nat.zero_add, beq_iff_eq]
  have hmatRow : mat.getD i.val [] = mat[i.val] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiM, Option.getD_some]
  rw [hmatRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiB, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j.val < mat[i.val].length),
    Option.getD_some]
  by_cases hjc : j = colIdx
  · subst hjc; simp
  · have hne : j.val ≠ colIdx.val := fun h => hjc (Fin.ext h)
    simp [hjc, hne]

private lemma evalCramerCandidate_pos_and_feasible (k budget : ℕ) (rhs rows : List ℕ) :
    let res := evalCramerCandidate k (allPerms k budget) rhs rows
    0 < res.2 ∧
    ∃ x : Fin k → ℝ, 0 ≤ x ∧
      (∀ mask : Fin rhs.length,
        ∑ j : Fin k, (if mask.val.testBit j.val then (1 : ℝ) else 0) * x j ≤
          (rhs.getD mask.val 0 : ℝ)) ∧
      (∑ j : Fin k, x j) = (res.1 : ℝ) / (res.2 : ℝ) := by
  dsimp only [evalCramerCandidate]
  have hzeroFeas : 0 < ((0, 1) : ℕ × ℕ).2 ∧
      ∃ x : Fin k → ℝ, 0 ≤ x ∧
        (∀ mask : Fin rhs.length,
          ∑ j : Fin k, (if mask.val.testBit j.val then (1 : ℝ) else 0) * x j ≤
            (rhs.getD mask.val 0 : ℝ)) ∧
        (∑ j : Fin k, x j) = (((0, 1) : ℕ × ℕ).1 : ℝ) / (((0, 1) : ℕ × ℕ).2 : ℝ) :=
    ⟨Nat.one_pos, 0, fun _ => le_rfl, fun mask => by simp, by simp⟩
  by_cases hz : listDet k (allPerms k budget) (buildSubMatrix k rows) = 0
  · rw [ite_eq_left (beq_iff_eq.mpr hz)]
    exact hzeroFeas
  · rw [ite_eq_right (by simpa [beq_iff_eq] using hz)]
    set mat := buildSubMatrix k rows
    set vecB := buildSubRhs k rhs rows
    set detM := listDet k (allPerms k budget) mat
    set isNeg := decide (detM < 0)
    set denZ : ℤ := if isNeg then -detM else detM
    set posNums : List ℤ := (List.range k).map fun j =>
      let numJ := listDet k (allPerms k budget) (replaceCol mat vecB j)
      if isNeg then -numJ else numJ
    set nonnegOk := posNums.all fun z => decide (0 ≤ z)
    set constrOk := (List.range rhs.length).all fun mask =>
      let lhs : ℤ := ((List.range k).map fun j =>
        if mask.testBit j then posNums.getD j 0 else 0).sum
      decide (lhs ≤ denZ * (rhs.getD mask 0 : ℤ))
    by_cases hok : (nonnegOk && constrOk) = true
    · rw [ite_eq_left hok]
      rw [Bool.and_eq_true] at hok
      obtain ⟨hnn, hcon⟩ := hok
      have hdenPos : 0 < denZ := by
        dsimp only [denZ, isNeg]
        by_cases hlt : detM < 0
        · simp [hlt]
        · simp [hlt]; omega
      have hdenNatPos : 0 < denZ.toNat := by omega
      have hdenCast : (denZ.toNat : ℤ) = denZ := Int.toNat_of_nonneg (le_of_lt hdenPos)
      have hdenCastR : (denZ.toNat : ℝ) = (denZ : ℝ) := by exact_mod_cast hdenCast
      have hposNumsLen : posNums.length = k := by simp [posNums]
      have hnnAll : ∀ j : Fin k, 0 ≤ posNums.getD j.val 0 := by
        intro j
        have hlt : j.val < posNums.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        have hmem := List.getElem_mem hlt
        have h1 := List.all_eq_true.mp hnn _ hmem
        exact of_decide_eq_true h1
      have hsumNonneg : 0 ≤ posNums.sum := by
        have h1 : ∀ l : List ℤ, (∀ z ∈ l, 0 ≤ z) → 0 ≤ l.sum := fun l => by
          induction l with
          | nil => intro _; simp
          | cons a rest ih =>
            intro h
            rw [List.sum_cons]
            exact add_nonneg (h a List.mem_cons_self)
              (ih fun z hz => h z (List.mem_cons_of_mem _ hz))
        exact h1 posNums fun z hz => of_decide_eq_true (List.all_eq_true.mp hnn z hz)
      have hsumCast : (posNums.sum.toNat : ℤ) = posNums.sum := Int.toNat_of_nonneg hsumNonneg
      let x : Fin k → ℝ := fun j => (posNums.getD j.val 0 : ℝ) / (denZ : ℝ)
      refine ⟨hdenNatPos, x, fun j => div_nonneg (by exact_mod_cast hnnAll j)
          (by exact_mod_cast le_of_lt hdenPos), fun mask => ?_, ?_⟩
      · have hmaskMem : mask.val ∈ List.range rhs.length := List.mem_range.mpr mask.isLt
        have hmaskOk := of_decide_eq_true (List.all_eq_true.mp hcon mask.val hmaskMem)
        have hsumEq :
            ∑ j : Fin k, (if mask.val.testBit j.val then (1 : ℝ) else 0) * x j =
            ((((List.range k).map fun j =>
              if mask.val.testBit j then posNums.getD j 0 else 0).sum : ℤ) : ℝ) / (denZ : ℝ) := by
          have hnd : (List.range k).Nodup := List.nodup_range
          rw [← List.sum_toFinset _ hnd]
          have hrf : (List.range k).toFinset = Finset.range k := by ext a; simp
          rw [hrf, ← Fin.sum_univ_eq_sum_range (fun j =>
            if mask.val.testBit j then posNums.getD j 0 else 0) k, Int.cast_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hb : mask.val.testBit j.val
          · simp [hb, x]
          · simp [hb]
        rw [hsumEq, div_le_iff₀ (Int.cast_pos.mpr hdenPos)]
        have hleR : ((((List.range k).map fun j =>
            if mask.val.testBit j then posNums.getD j 0 else 0).sum : ℤ) : ℝ) ≤
            (denZ : ℝ) * ((rhs.getD mask.val 0 : ℕ) : ℝ) := by
          exact_mod_cast hmaskOk
        linarith
      · rw [hdenCastR]
        have hsumX : ∑ j : Fin k, x j = (posNums.sum : ℝ) / (denZ : ℝ) := by
          dsimp only [x]
          rw [← Finset.sum_div]
          congr 1
          have h1 : posNums.sum = ∑ j : Fin k, posNums.getD j.val 0 := by
            have hget : posNums =
                (List.finRange k).map (fun j : Fin k => posNums.getD j.val 0) := by
              apply List.ext_getElem (by simp [hposNumsLen])
              intro i hi1 hi2
              simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some]
            conv_lhs => rw [hget]
            rw [← List.sum_toFinset _ (List.nodup_finRange k)]
            congr 1
            ext j; simp
          rw [h1, Int.cast_sum]
        rw [hsumX]
        congr 1
        exact_mod_cast hsumCast.symm
    · rw [ite_eq_right hok]
      exact hzeroFeas

private lemma simplex_dict_nonbasic_cramer {k m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) (b : Fin m → ℝ) (c : Fin k → ℝ)
    (hb : 0 ≤ b) (hBdd : BddAbove ((c ⬝ᵥ ·) '' {x | 0 ≤ x ∧ A *ᵥ x ≤ b})) :
    ∃ (rows : Fin k → Fin (k + m)) (xOpt : Fin k → ℝ),
      0 ≤ xOpt ∧ A *ᵥ xOpt ≤ b ∧
      IsGreatest ((c ⬝ᵥ ·) '' {x | 0 ≤ x ∧ A *ᵥ x ≤ b}) (c ⬝ᵥ xOpt) ∧
      let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
        if h : (rows i).val < k then (if j.val = (rows i).val then 1 else 0)
        else A ⟨(rows i).val - k, by omega⟩ j
      let vecB : Fin k → ℝ := fun i =>
        if h : (rows i).val < k then 0 else b ⟨(rows i).val - k, by omega⟩
      M.det ≠ 0 ∧ M *ᵥ xOpt = vecB := by
  set S := slackDictionary A b c
  rcases S.simplex_spec ((feasible_slackDictionary_iff A b c).2 hb) with
    ⟨D, _, hequiv, hD, hgreat⟩ | ⟨_, hunb⟩
  · rw [image_value_slackDictionary] at hgreat
    have hsolS : S.IsSolution D.basicSolution :=
      (hequiv.isSolution_iff _).2 D.isSolution_basicSolution
    have hz := eq_withSlack_of_isSolution A b c hsolS
    set xOpt : Fin k → ℝ := fun j => D.basicSolution (Fin.castAdd m j)
    have hmem : D.basicSolution ∈ S.feasibleSet :=
      (Dictionary.mem_feasibleSet _).2 ⟨hsolS, D.feasible_iff_nonneg_basicSolution.1 hD⟩
    rw [hz] at hmem
    obtain ⟨hx0, hAx⟩ := (withSlack_mem_feasibleSet_iff A b c _).1 hmem
    have hval : c ⬝ᵥ xOpt = D.objConst := by
      rw [← value_withSlack A b c, ← hz, hequiv.value_eq _ hsolS, D.value_basicSolution]
    -- Linear equivalence `(Fin k → ℝ) ≃ₗ[ℝ] (D.basisᶜ → ℝ)` via `(withSlack A 0 v)|_{D.basisᶜ}`.
    let L : (Fin k → ℝ) →ₗ[ℝ] ({r // r ∈ D.basisᶜ} → ℝ) :=
      { toFun := fun v r => withSlack A 0 v r.1
        map_add' := fun v₁ v₂ => by
          funext ⟨r, _⟩
          rcases Fin.addCases (motive := fun r =>
              withSlack A 0 (v₁ + v₂) r = withSlack A 0 v₁ r + withSlack A 0 v₂ r)
            (fun j => by simp [withSlack_castAdd])
            (fun i => by simp [withSlack_natAdd, Matrix.mulVec_add]; ring) r with h
          exact h
        map_smul' := fun a v => by
          funext ⟨r, _⟩
          rcases Fin.addCases (motive := fun r =>
              withSlack A 0 (a • v) r = a * withSlack A 0 v r)
            (fun j => by simp [withSlack_castAdd])
            (fun i => by simp [withSlack_natAdd, Matrix.mulVec_smul]) r with h
          exact h }
    have hwithSlack_add : ∀ v : Fin k → ℝ,
        D.basicSolution + withSlack A 0 v = withSlack A b (xOpt + v) := by
      intro v
      funext r
      rw [hz]
      refine Fin.addCases (motive := fun r =>
          withSlack A b xOpt r + withSlack A 0 v r = withSlack A b (xOpt + v) r)
        (fun j => by simp [withSlack_castAdd])
        (fun i => by simp [withSlack_natAdd, Matrix.mulVec_add]; ring) r
    have hLinj : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      have hv0 : ∀ r ∉ D.basis, withSlack A 0 v r = 0 := fun r hr =>
        congrFun hv ⟨r, Finset.mem_compl.mpr hr⟩
      have hsolZ : D.IsSolution (D.basicSolution + withSlack A 0 v) := by
        rw [hwithSlack_add v]
        exact (hequiv.isSolution_iff _).1 (isSolution_withSlack A b c (xOpt + v))
      have hzeroNB : ∀ r ∉ D.basis, (D.basicSolution + withSlack A 0 v) r = 0 := by
        intro r hr
        simp [Dictionary.basicSolution, hr, hv0 r hr]
      have heq := D.eq_basicSolution_of_isSolution hsolZ hzeroNB
      funext j
      have h1 := congrFun heq (Fin.castAdd m j)
      simp only [Pi.add_apply, withSlack_castAdd, add_eq_left] at h1
      exact h1
    have hLsurj : Function.Surjective L := by
      intro y
      let z : Fin (k + m) → ℝ := fun r =>
        if h : r ∈ D.basis then
          D.rhs r + ∑ j ∈ D.basisᶜ, D.coeff r j * (if hj : j ∈ D.basisᶜ then y ⟨j, hj⟩ else 0)
        else y ⟨r, Finset.mem_compl.mpr h⟩
      have hzSolD : D.IsSolution z := by
        intro i hi
        simp only [z, hi, ↓reduceDIte]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjNot : j ∉ D.basis := Finset.mem_compl.mp hj
        simp [hj, hjNot]
      have hzSolS : S.IsSolution z := (hequiv.isSolution_iff z).2 hzSolD
      have hzW : z = withSlack A b (fun j => z (Fin.castAdd m j)) :=
        eq_withSlack_of_isSolution A b c hzSolS
      let v : Fin k → ℝ := (fun j => z (Fin.castAdd m j)) - xOpt
      refine ⟨v, ?_⟩
      funext ⟨r, hr⟩
      have hrNot : r ∉ D.basis := Finset.mem_compl.mp hr
      have hdiff : withSlack A 0 v r = z r - D.basicSolution r := by
        have h1 := congrFun (hwithSlack_add v) r
        have hxv : xOpt + v = fun j => z (Fin.castAdd m j) := by
          funext j; dsimp only [v]; simp
        rw [hxv, ← hzW] at h1
        simp only [Pi.add_apply] at h1
        linarith
      dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hdiff]
      simp [Dictionary.basicSolution, z, hrNot]
    let eLin : (Fin k → ℝ) ≃ₗ[ℝ] ({r // r ∈ D.basisᶜ} → ℝ) :=
      LinearEquiv.ofBijective L ⟨hLinj, hLsurj⟩
    have hcard : Fintype.card {r // r ∈ D.basisᶜ} = k := by
      have hfr := eLin.finrank_eq
      rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card] at hfr
      exact hfr.symm
    let eIdx : Fin k ≃ {r // r ∈ D.basisᶜ} := (Fintype.equivFinOfCardEq hcard).symm
    let rows : Fin k → Fin (k + m) := fun i => (eIdx i).1
    let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
      if h : (rows i).val < k then (if j.val = (rows i).val then 1 else 0)
      else A ⟨(rows i).val - k, by omega⟩ j
    let vecB : Fin k → ℝ := fun i =>
      if h : (rows i).val < k then 0 else b ⟨(rows i).val - k, by omega⟩
    have hMulEq : ∀ (v : Fin k → ℝ) (i : Fin k),
        (M *ᵥ v) i =
          if (rows i).val < k then withSlack A 0 v (rows i) else -withSlack A 0 v (rows i) := by
      intro v i
      dsimp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply]
      by_cases hlt : (rows i).val < k
      · simp only [hlt, ↓reduceDIte, ↓reduceIte]
        have hcast : rows i = Fin.castAdd m ⟨(rows i).val, hlt⟩ := Fin.ext rfl
        rw [hcast, withSlack_castAdd]
        rw [Finset.sum_eq_single (⟨(rows i).val, hlt⟩ : Fin k)]
        · simp
        · intro j _ hj
          have hne : j.val ≠ (rows i).val := fun h => hj (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hlt, ↓reduceDIte, ↓reduceIte]
        have hnat : rows i = Fin.natAdd k ⟨(rows i).val - k, by omega⟩ := by
          ext; dsimp only [Fin.natAdd]; omega
        conv_rhs => rw [hnat, withSlack_natAdd]
        simp [Matrix.mulVec, dotProduct]
    have hMinj : Function.Injective M.mulVec := by
      intro v₁ v₂ h12
      have hv0 : M *ᵥ (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, h12, sub_self]
      have hL0 : L (v₁ - v₂) = 0 := by
        funext r
        have hi := congrFun hv0 (eIdx.symm r)
        rw [hMulEq (v₁ - v₂) (eIdx.symm r)] at hi
        dsimp only [rows] at hi
        simp only [Equiv.apply_symm_apply, Pi.zero_apply] at hi
        dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [Pi.zero_apply]
        split_ifs at hi
        · exact hi
        · linarith
      have hsub0 : v₁ - v₂ = 0 := hLinj (by rw [hL0, map_zero])
      exact sub_eq_zero.mp hsub0
    have hdetNe : M.det ≠ 0 := by
      have hu : IsUnit M := Matrix.mulVec_injective_iff_isUnit.mp hMinj
      exact (Matrix.isUnit_iff_isUnit_det M).mp hu |>.ne_zero
    have hMx : M *ᵥ xOpt = vecB := by
      funext i
      have hrNot : rows i ∉ D.basis := Finset.mem_compl.mp (eIdx i).2
      have hzero : D.basicSolution (rows i) = 0 := by simp [Dictionary.basicSolution, hrNot]
      rw [hz] at hzero
      dsimp only [M, vecB, Matrix.mulVec, dotProduct, Matrix.of_apply]
      by_cases hlt : (rows i).val < k
      · simp only [hlt, ↓reduceDIte]
        have hcast : rows i = Fin.castAdd m ⟨(rows i).val, hlt⟩ := Fin.ext rfl
        rw [hcast, withSlack_castAdd] at hzero
        rw [Finset.sum_eq_single (⟨(rows i).val, hlt⟩ : Fin k)]
        · simp [hzero]
        · intro j _ hj
          have hne : j.val ≠ (rows i).val := fun h => hj (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hlt, ↓reduceDIte]
        have hnat : rows i = Fin.natAdd k ⟨(rows i).val - k, by omega⟩ := by
          ext; dsimp only [Fin.natAdd]; omega
        rw [hnat, withSlack_natAdd] at hzero
        have : (A *ᵥ xOpt) ⟨(rows i).val - k, by omega⟩ = b ⟨(rows i).val - k, by omega⟩ := by
          linarith
        simpa [Matrix.mulVec, dotProduct] using this
    exact ⟨rows, xOpt, hx0, hAx, hval ▸ hgreat, hdetNe, hMx⟩
  · exfalso
    rw [image_value_slackDictionary] at hunb
    exact hunb hBdd

/-- **Exactness of `cramerBestFrac`**: whenever `(k + rhs.length) ^ k ≤ budget` and the LP
`max ∑ x_j` s.t. `x ≥ 0`, `∑_{j, mask.testBit j} x_j ≤ rhs[mask]` is bounded above,
`cramerBestFrac k rhs budget` returns a positive-denominator rational `(num, den)` equal to the
exact LP optimum. -/
theorem cramerBestFrac_spec (k : ℕ) (rhs : List ℕ) (budget : ℕ)
    (hcap : (k + rhs.length) ^ k ≤ budget)
    (hBdd : BddAbove ((fun x : Fin k → ℝ => ∑ j : Fin k, x j) ''
      {x : Fin k → ℝ | 0 ≤ x ∧ ∀ mask : Fin rhs.length,
        ∑ j : Fin k, (if mask.val.testBit j.val then (1 : ℝ) else 0) * x j ≤
          (rhs.getD mask.val 0 : ℝ)})) :
    let f := cramerBestFrac k rhs budget
    0 < f.2 ∧
    IsGreatest ((fun x : Fin k → ℝ => ∑ j : Fin k, x j) ''
      {x : Fin k → ℝ | 0 ≤ x ∧ ∀ mask : Fin rhs.length,
        ∑ j : Fin k, (if mask.val.testBit j.val then (1 : ℝ) else 0) * x j ≤
          (rhs.getD mask.val 0 : ℝ)}) ((f.1 : ℝ) / (f.2 : ℝ)) := by
  set m := rhs.length
  let A : Matrix (Fin m) (Fin k) ℝ := Matrix.of fun mask j =>
    if mask.val.testBit j.val then 1 else 0
  let b : Fin m → ℝ := fun mask => (rhs.getD mask.val 0 : ℝ)
  let c : Fin k → ℝ := fun _ => 1
  have hdot : ∀ x : Fin k → ℝ, c ⬝ᵥ x = ∑ j : Fin k, x j := fun x => by
    simp [c, dotProduct]
  have hAxIff : ∀ x : Fin k → ℝ, (A *ᵥ x ≤ b) ↔
      ∀ mask : Fin m, ∑ j : Fin k, (if mask.val.testBit j.val then (1 : ℝ) else 0) * x j ≤
        (rhs.getD mask.val 0 : ℝ) := fun x => by
    constructor <;> intro h mask <;> simpa [A, b, Matrix.mulVec, dotProduct] using h mask
  have hsetEq : ((c ⬝ᵥ ·) '' {x | 0 ≤ x ∧ A *ᵥ x ≤ b}) =
      ((fun x : Fin k → ℝ => ∑ j : Fin k, x j) ''
        {x : Fin k → ℝ | 0 ≤ x ∧ ∀ mask : Fin m,
          ∑ j : Fin k, (if mask.val.testBit j.val then (1 : ℝ) else 0) * x j ≤
            (rhs.getD mask.val 0 : ℝ)}) := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, hdot, hAxIff]
  have hb0 : 0 ≤ b := fun mask => Nat.cast_nonneg _
  have hBdd' : BddAbove ((c ⬝ᵥ ·) '' {x | 0 ≤ x ∧ A *ᵥ x ≤ b}) := hsetEq.symm ▸ hBdd
  obtain ⟨rowsFn, xOpt, hx0, hAx, hGreat, hdetNe, hMx⟩ :=
    simplex_dict_nonbasic_cramer A b c hb0 hBdd'
  have hkCap : k ^ k ≤ budget :=
    le_trans (Nat.pow_le_pow_left (Nat.le_add_right k m) k) hcap
  -- Evaluate `cramerBestFrac`.
  set cands := (boundedTuples (k + m) k budget).map
    fun rows => evalCramerCandidate k (allPerms k budget) rhs rows
  have hcandsPos : ∀ p ∈ cands, 0 < p.2 := by
    intro p hp
    rw [List.mem_map] at hp
    obtain ⟨rows, _, rfl⟩ := hp
    exact (evalCramerCandidate_pos_and_feasible k budget rhs rows).1
  obtain ⟨hfPos, hfMem, hfMax⟩ := maxFracList_spec cands hcandsPos
  have hfInSet : ((maxFracList cands).1 : ℝ) / ((maxFracList cands).2 : ℝ) ∈
      (c ⬝ᵥ ·) '' {x | 0 ≤ x ∧ A *ᵥ x ≤ b} := by
    rcases hfMem with h01 | hmem
    · rw [h01]
      refine ⟨0, ⟨fun _ => le_rfl, (hAxIff 0).mpr fun mask => by simp⟩, by simp [hdot]⟩
    · rw [List.mem_map] at hmem
      obtain ⟨rows, _, heq⟩ := hmem
      obtain ⟨_, x, hx0', hAx', hsum'⟩ := evalCramerCandidate_pos_and_feasible k budget rhs rows
      rw [← heq]
      exact ⟨x, ⟨hx0', (hAxIff x).mpr hAx'⟩, by dsimp only; rw [hdot, hsum']⟩
  -- Build the integer matrix `Mz` and RHS `vecBz` corresponding to `rowsFn`.
  let rowsList : List ℕ := (List.finRange k).map fun i => (rowsFn i).val
  have hrowsMem : rowsList ∈ boundedTuples (k + m) k budget := by
    rw [mem_boundedTuples_iff hcap]
    refine ⟨by simp [rowsList], fun r hr => ?_⟩
    simp only [rowsList, List.mem_map] at hr
    obtain ⟨i, _, rfl⟩ := hr
    exact (rowsFn i).isLt
  let Mz : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j =>
    rowCoeffInt k (rowsFn i).val j.val
  let vecBz : Fin k → ℤ := fun i => rowRhsInt k rhs (rowsFn i).val
  have hmatZ : ∀ i j : Fin k,
      ((buildSubMatrix k rowsList).getD i.val []).getD j.val 0 = Mz i j := by
    intro i j
    have hi : i.val < (buildSubMatrix k rowsList).length := by simp [buildSubMatrix, rowsList]
    have hrowEq : (buildSubMatrix k rowsList).getD i.val [] =
        (buildSubMatrix k rowsList)[i.val] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [hrowEq]
    simp only [buildSubMatrix, rowsList, List.getElem_map, List.getElem_finRange, Fin.cast_mk,
      Fin.eta]
    have hj : j.val < ((List.range k).map fun j' => rowCoeffInt k (rowsFn i).val j').length := by
      simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
      List.getElem_map, List.getElem_range]
    rfl
  have hvecBZ : ∀ i : Fin k, (buildSubRhs k rhs rowsList).getD i.val 0 = vecBz i := by
    intro i
    have hi : i.val < (buildSubRhs k rhs rowsList).length := by simp [buildSubRhs, rowsList]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    simp [buildSubRhs, rowsList, vecBz]
  have hMzCast : Mz.map (Int.cast : ℤ → ℝ) =
      Matrix.of fun i j =>
        if h : (rowsFn i).val < k then (if j.val = (rowsFn i).val then (1 : ℝ) else 0)
        else A ⟨(rowsFn i).val - k, by omega⟩ j := by
    ext i j
    simp only [Matrix.map_apply, Mz, Matrix.of_apply, rowCoeffInt, A]
    by_cases hlt : (rowsFn i).val < k
    · simp only [hlt, decide_true, ↓reduceIte, ↓reduceDIte, beq_iff_eq]
      split_ifs <;> simp
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      split_ifs <;> simp
  have hvecBCast : (fun i => (vecBz i : ℝ)) =
      fun i => if h : (rowsFn i).val < k then (0 : ℝ) else b ⟨(rowsFn i).val - k, by omega⟩ := by
    funext i
    simp only [vecBz, rowRhsInt, b]
    by_cases hlt : (rowsFn i).val < k
    · simp [hlt]
    · simp [hlt]
  have hdetEq : listDet k (allPerms k budget) (buildSubMatrix k rowsList) = Mz.det :=
    listDet_eq_matrix_det hkCap Mz _ hmatZ
  have hdetR : (Mz.det : ℝ) = (Mz.map (Int.cast : ℤ → ℝ)).det := by
    simpa [RingHom.mapMatrix_apply] using RingHom.map_det (Int.castRingHom ℝ) Mz
  have hMzDetNe : Mz.det ≠ 0 := by
    intro h0
    apply hdetNe
    rw [← hMzCast, ← hdetR, h0, Int.cast_zero]
  have hcramerX : ∀ j : Fin k,
      (Mz.det : ℝ) * xOpt j = ((Mz.updateCol j vecBz).det : ℝ) := by
    intro j
    have hM := Matrix.mulVec_cramer (Mz.map (Int.cast : ℤ → ℝ)) (fun i => (vecBz i : ℝ))
    have hM2 : (Mz.map (Int.cast : ℤ → ℝ)) *ᵥ ((Mz.map (Int.cast : ℤ → ℝ)).det • xOpt) =
        (Mz.map (Int.cast : ℤ → ℝ)).det • (fun i => (vecBz i : ℝ)) := by
      rw [Matrix.mulVec_smul, hMzCast, hvecBCast, hMx]
    have hMinj : Function.Injective (Mz.map (Int.cast : ℤ → ℝ)).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hMzCast.symm ▸ hdetNe)))
    have hEq := hMinj (hM2.trans hM.symm)
    have h1 := congrFun hEq j
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] at h1
    rw [← hdetR] at h1
    have hupd : ((Mz.map (Int.cast : ℤ → ℝ)).updateCol j fun i => (vecBz i : ℝ)) =
        (Mz.updateCol j vecBz).map (Int.cast : ℤ → ℝ) := by
      ext r c
      by_cases hc : c = j <;> simp [hc]
    have hdetU : ((Mz.updateCol j vecBz).map (Int.cast : ℤ → ℝ)).det =
        ((Mz.updateCol j vecBz).det : ℝ) := by
      simpa [RingHom.mapMatrix_apply] using
        (RingHom.map_det (Int.castRingHom ℝ) (Mz.updateCol j vecBz)).symm
    rw [hupd, hdetU] at h1
    exact h1
  have hnumEq : ∀ j : Fin k,
      listDet k (allPerms k budget)
        (replaceCol (buildSubMatrix k rowsList) (buildSubRhs k rhs rowsList) j.val) =
      (Mz.updateCol j vecBz).det := by
    intro j
    refine listDet_eq_matrix_det hkCap (Mz.updateCol j vecBz) _ fun r c => ?_
    rw [replaceCol_getD (by simp [buildSubMatrix, rowsList])
      (fun row hrow => by
        simp only [buildSubMatrix, List.mem_map] at hrow
        obtain ⟨_, _, rfl⟩ := hrow; simp)
      (by simp [buildSubRhs, rowsList]) j r c, hvecBZ r, hmatZ r c]
    by_cases hcj : c = j <;> simp [hcj]
  -- Show `evalCramerCandidate` on `rowsList` recovers `c ⬝ᵥ xOpt`.
  have hcandVal :
      let cand := evalCramerCandidate k (allPerms k budget) rhs rowsList
      c ⬝ᵥ xOpt = (cand.1 : ℝ) / (cand.2 : ℝ) := by
    dsimp only [evalCramerCandidate]
    rw [hdetEq]
    simp only [beq_iff_eq, hMzDetNe, ↓reduceIte]
    set isNeg := decide (Mz.det < 0)
    set denZ : ℤ := if isNeg then -Mz.det else Mz.det
    set posNums : List ℤ := (List.range k).map fun j =>
      let numJ := listDet k (allPerms k budget)
        (replaceCol (buildSubMatrix k rowsList) (buildSubRhs k rhs rowsList) j)
      if isNeg then -numJ else numJ
    have hdenPos : 0 < denZ := by
      dsimp only [denZ, isNeg]
      by_cases h : Mz.det < 0
      · simp [h]
      · simp [h]; omega
    have hdenRNonneg : (0 : ℝ) ≤ (denZ : ℝ) := by exact_mod_cast le_of_lt hdenPos
    have hposGet : ∀ j : Fin k, (posNums.getD j.val 0 : ℝ) = (denZ : ℝ) * xOpt j := by
      intro j
      have hj : j.val < posNums.length := by simp [posNums]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      simp only [posNums, List.getElem_map, List.getElem_range, hnumEq j]
      dsimp only [denZ, isNeg]
      by_cases hlt : Mz.det < 0
      · simp only [hlt, decide_true, ↓reduceIte, Int.cast_neg]
        linarith [hcramerX j]
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact (hcramerX j).symm
    have hnnTrue : (posNums.all fun z => decide (0 ≤ z)) = true := by
      rw [List.all_eq_true]
      intro z hz
      simp only [posNums, List.mem_map, List.mem_range] at hz
      obtain ⟨j, hj, rfl⟩ := hz
      rw [decide_eq_true_eq]
      have hge : (0 : ℝ) ≤ ((posNums.getD j 0 : ℤ) : ℝ) := by
        rw [hposGet ⟨j, hj⟩]
        exact mul_nonneg hdenRNonneg (hx0 ⟨j, hj⟩)
      have hj' : j < posNums.length := by simp [posNums, hj]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some] at hge
      simp only [posNums, List.getElem_map, List.getElem_range] at hge
      exact_mod_cast hge
    have hconTrue : ((List.range rhs.length).all fun mask =>
        let lhs : ℤ := ((List.range k).map fun j =>
          if mask.testBit j then posNums.getD j 0 else 0).sum
        decide (lhs ≤ denZ * (rhs.getD mask 0 : ℤ))) = true := by
      rw [List.all_eq_true]
      intro mask hmask
      rw [List.mem_range] at hmask
      rw [decide_eq_true_eq]
      have hAxM := (hAxIff xOpt).mp hAx ⟨mask, hmask⟩
      have hlhsR : ((((List.range k).map fun j =>
          if mask.testBit j then posNums.getD j 0 else 0).sum : ℤ) : ℝ) =
          (denZ : ℝ) * ∑ j : Fin k, (if mask.testBit j.val then (1 : ℝ) else 0) * xOpt j := by
        have hnd : (List.range k).Nodup := List.nodup_range
        rw [← List.sum_toFinset _ hnd]
        have hrf : (List.range k).toFinset = Finset.range k := by ext a; simp
        rw [hrf, ← Fin.sum_univ_eq_sum_range (fun j =>
          if mask.testBit j then posNums.getD j 0 else 0) k, Int.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hb : mask.testBit j.val
        · simp only [hb, ↓reduceIte, one_mul]
          exact hposGet j
        · simp [hb]
      have hleR : ((((List.range k).map fun j =>
          if mask.testBit j then posNums.getD j 0 else 0).sum : ℤ) : ℝ) ≤
          (denZ : ℝ) * ((rhs.getD mask 0 : ℕ) : ℝ) := by
        rw [hlhsR]
        exact mul_le_mul_of_nonneg_left hAxM hdenRNonneg
      exact_mod_cast hleR
    simp only [hnnTrue, hconTrue, Bool.and_self, ↓reduceIte]
    have hsumR : (posNums.sum : ℝ) = (denZ : ℝ) * (c ⬝ᵥ xOpt) := by
      rw [hdot, Finset.mul_sum]
      have hget : posNums = (List.finRange k).map (fun j : Fin k => posNums.getD j.val 0) := by
        apply List.ext_getElem (by simp [posNums])
        intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some]
      conv_lhs => rw [hget]
      rw [← List.sum_toFinset _ (List.nodup_finRange k)]
      have hu : (List.finRange k).toFinset = Finset.univ := by ext j; simp
      rw [hu, Int.cast_sum]
      exact Finset.sum_congr rfl fun j _ => hposGet j
    have hsumNN : 0 ≤ posNums.sum := by
      have : (0 : ℝ) ≤ (posNums.sum : ℝ) := by
        rw [hsumR, hdot]
        exact mul_nonneg hdenRNonneg (Finset.sum_nonneg fun j _ => hx0 j)
      exact_mod_cast this
    have hsumCast : (posNums.sum.toNat : ℝ) = (posNums.sum : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hsumNN
    have hdenCast : (denZ.toNat : ℝ) = (denZ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (le_of_lt hdenPos)
    rw [hsumCast, hdenCast, hsumR, mul_div_cancel_left₀ _ (ne_of_gt (Int.cast_pos.mpr hdenPos))]
  have hcandMem : evalCramerCandidate k (allPerms k budget) rhs rowsList ∈ cands :=
    List.mem_map.mpr ⟨rowsList, hrowsMem, rfl⟩
  have hoptLe : c ⬝ᵥ xOpt ≤ ((maxFracList cands).1 : ℝ) / ((maxFracList cands).2 : ℝ) :=
    hcandVal ▸ hfMax _ hcandMem
  have hleOpt : ((maxFracList cands).1 : ℝ) / ((maxFracList cands).2 : ℝ) ≤ c ⬝ᵥ xOpt :=
    hGreat.2 hfInSet
  have hEq : ((maxFracList cands).1 : ℝ) / ((maxFracList cands).2 : ℝ) = c ⬝ᵥ xOpt :=
    le_antisymm hleOpt hoptLe
  refine ⟨hfPos, ?_⟩
  change IsGreatest _ (((maxFracList cands).1 : ℝ) / ((maxFracList cands).2 : ℝ))
  rw [hEq, ← hsetEq]
  exact hGreat

/-- Subset of `Slist` selected by bitmask `mask` (`Q = S \ D`). -/
def maskComplementFinset {V : Type*} [DecidableEq V] (Slist : List V) (mask : ℕ) : Finset V :=
  (Slist.zipIdx.filter fun p => !(mask.testBit p.2)).map Prod.fst |>.toFinset

theorem mem_maskComplementFinset {V : Type*} [DecidableEq V] (Slist : List V) (mask : ℕ) (v : V) :
    v ∈ maskComplementFinset Slist mask ↔
      ∃ i : ℕ, ∃ hi : i < Slist.length, Slist[i] = v ∧ !(mask.testBit i) = true := by
  simp only [maskComplementFinset, List.mem_toFinset, List.mem_map, List.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, idx, ⟨hzip, hbit⟩, rfl⟩
    rw [List.mem_iff_getElem] at hzip
    obtain ⟨i, hi, hpair⟩ := hzip
    simp only [List.length_zipIdx, List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hi hpair
    exact ⟨i, hi, hpair.1, hpair.2 ▸ hbit⟩
  · rintro ⟨i, hi, rfl, hbit⟩
    refine ⟨Slist[i], i, ⟨?_, hbit⟩, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨i, by simpa using hi, by simp [List.getElem_zipIdx]⟩

/-- **Stackelberg VC exact-sold LP bridge**: on a bipartite graph `G` with independent priceable
set `P`, integer weights `w : V → ℕ`, sold subset `S ⊆ P` listed without duplicates by `Slist`,
and `rhs : List ℕ` of length `2 ^ Slist.length` storing `vcOpt(wQ(S \ D(mask))) - vcOpt(wQ(S))`,
`cramerSolveLP Slist.length rhs budget` equals `optRev G P w (exactSoldCommitment P S)` whenever
`(Slist.length + rhs.length) ^ Slist.length ≤ budget`. -/
theorem cramerSolveLP_eq_optRev_sold {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (hBip : G.IsBipartite) {P S : Finset V} (hSP : S ⊆ P)
    (hInd : G.IsIndepSet (P : Set V)) (w : V → ℕ)
    (Slist : List V) (hSnd : Slist.Nodup) (hStoF : Slist.toFinset = S)
    (vcBase : ℕ) (hBase : vcOpt G (wQ P S (fun v => (w v : ℝ≥0))) = (vcBase : ℝ≥0∞))
    (rhs : List ℕ) (hrhsLen : rhs.length = 2 ^ Slist.length)
    (hrhs : ∀ mask : Fin rhs.length,
      vcOpt G (wQ P (maskComplementFinset Slist mask.val) (fun v => (w v : ℝ≥0))) =
        ((vcBase + rhs.getD mask.val 0 : ℕ) : ℝ≥0∞))
    (budget : ℕ) (hcap : (Slist.length + rhs.length) ^ Slist.length ≤ budget) :
    optRev G P (fun v => (w v : ℝ≥0)) (exactSoldCommitment P S) =
      WithBot.some ((cramerSolveLP Slist.length rhs budget : ℕ) : ℝ≥0∞) := by
  classical
  have := Fintype.ofFinite V
  set k := Slist.length
  set wNN : V → ℝ≥0 := fun v => (w v : ℝ≥0)
  have hfinS : vcOpt G (wQ P S wNN) < ⊤ := by rw [hBase]; exact ENNReal.natCast_lt_top vcBase
  have hneTop : optRev G P wNN (exactSoldCommitment P S) ≠ WithBot.some (⊤ : ℝ≥0∞) := by
    intro htop
    have hle := optRev_le_sum_fixed_of_isIndepSet (w := wNN) (C := exactSoldCommitment P S) hInd
    rw [htop, WithBot.coe_le_coe] at hle
    exact ENNReal.coe_lt_top.not_ge hle
  -- Zero pricing on `S` is feasible for `exactSoldCommitment P S` since `rhs ≥ 0`.
  have hfeas0 : IsFeasiblePricing G P wNN (exactSoldCommitment P S)
      (fun u => if u ∈ S then (0 : ℝ≥0∞) else ⊤) := by
    refine (isLPFeasibleSold_iff_isFeasiblePricing hSP (p := fun _ => (0 : ℝ≥0))).mp
      (isLPFeasibleSold_iff.mpr ⟨hfinS, fun Q hQS => ?_⟩)
    simp only [ENNReal.coe_zero, Finset.sum_const_zero, zero_add]
    exact vcOpt_wQ_le_of_subset G hQS wNN
  have hneBot : optRev G P wNN (exactSoldCommitment P S) ≠ ⊥ := by
    intro hb
    exact (optRev_eq_bot_iff.mp hb) ⟨_, hfeas0⟩
  -- Integer optimal pricing exists by `exists_int_opt_pricing` (`IntPrices.lean`).
  obtain ⟨pInt, hpInt, hpIntFeas, hpIntOpt⟩ :=
    exists_int_opt_pricing hBip P w (exactSoldCommitment P S) hneBot hneTop
  obtain ⟨nOpt, hnOpt⟩ := exists_nat_revenue_of_isIntPricing hpInt
  have hOptEqN : optRev G P wNN (exactSoldCommitment P S) = WithBot.some ((nOpt : ℕ) : ℝ≥0∞) := by
    rw [hpIntOpt, hnOpt]; rfl
  -- Bijection between `Fin k` and `S` via `Slist`.
  have hSmem : ∀ j : Fin k, Slist[j.val] ∈ S := fun j => by
    rw [← hStoF, List.mem_toFinset]; exact List.getElem_mem j.isLt
  let eCol : Fin k ≃ S :=
    Equiv.ofBijective (fun j : Fin k => ⟨Slist[j.val], hSmem j⟩)
      ⟨fun j₁ j₂ h => Fin.ext ((List.Nodup.getElem_inj_iff hSnd).mp (congrArg Subtype.val h)),
       fun ⟨v, hv⟩ => by
         rw [← hStoF, List.mem_toFinset, List.mem_iff_getElem] at hv
         obtain ⟨i, hi, rfl⟩ := hv
         exact ⟨⟨i, hi⟩, rfl⟩⟩
  -- Relate `IsLPFeasibleSold` to the bitmask LP.
  have hmaskMem : ∀ (mask : ℕ) (j : Fin k),
      Slist[j.val] ∈ maskComplementFinset Slist mask ↔ !mask.testBit j.val := by
    intro mask j
    simp only [maskComplementFinset, List.mem_toFinset, List.mem_map, List.mem_filter,
      Prod.exists]
    constructor
    · rintro ⟨a, idx, ⟨hzip, hbit⟩, rfl⟩
      rw [List.mem_iff_getElem] at hzip
      obtain ⟨m, hm, hpair⟩ := hzip
      simp only [List.length_zipIdx, List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hm hpair
      rcases hpair with ⟨hEq1, rfl⟩
      have hmj : m = j.val := (List.Nodup.getElem_inj_iff hSnd).mp hEq1
      subst hmj
      exact hbit
    · intro hbit
      refine ⟨Slist[j.val], j.val, ⟨?_, hbit⟩, rfl⟩
      rw [List.mem_iff_getElem]
      exact ⟨j.val, by simp [k], by simp [List.getElem_zipIdx]⟩
  have hmaskSub : ∀ mask : ℕ, maskComplementFinset Slist mask ⊆ S := by
    intro mask v hv
    rw [← hStoF, List.mem_toFinset]
    simp only [maskComplementFinset, List.mem_toFinset, List.mem_map, List.mem_filter,
      Prod.exists] at hv
    obtain ⟨a, idx, ⟨hzip, _⟩, rfl⟩ := hv
    rw [List.mem_iff_getElem] at hzip
    obtain ⟨m, hm, hpair⟩ := hzip
    simp only [List.length_zipIdx, List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hm hpair
    rw [← hpair.1]
    exact List.getElem_mem hm
  have hsubToMask : ∀ Q : Finset V, Q ⊆ S →
      ∃ mask : Fin rhs.length, maskComplementFinset Slist mask.val = Q := by
    intro Q hQS
    let mVal : ℕ := ∑ j : Fin k, if Slist[j.val] ∉ Q then 2 ^ j.val else 0
    have hmLt : mVal < 2 ^ k := by
      have h1 : ∀ (n : ℕ) (f : ℕ → Bool),
          (∑ i ∈ Finset.range n, if f i = true then 2 ^ i else 0) < 2 ^ n := fun n f => by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, pow_succ]
          have := ih
          split_ifs <;> omega
      have hsum : mVal = ∑ i ∈ Finset.range k,
          if (if h : i < k then decide (Slist[i] ∉ Q) else false) = true then 2 ^ i else 0 := by
        dsimp only [mVal]
        rw [← Fin.sum_univ_eq_sum_range (fun i =>
          if (if h : i < k then decide (Slist[i] ∉ Q) else false) = true then 2 ^ i else 0) k]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hq : Slist[j.val] ∈ Q <;> simp [j.isLt, hq]
      rw [hsum]
      exact h1 k _
    have hmBit : ∀ j : Fin k, mVal.testBit j.val = decide (Slist[j.val] ∉ Q) := by
      intro j
      have hbitSum : ∀ (n : ℕ) (f : ℕ → Bool) (r : ℕ), r < n →
          (∑ i ∈ Finset.range n, if f i = true then 2 ^ i else 0).testBit r = f r := by
        intro n f
        induction n with
        | zero => intro r hr; omega
        | succ n ih =>
          intro r hr
          rw [Finset.sum_range_succ]
          have hltS : (∑ i ∈ Finset.range n, if f i = true then 2 ^ i else 0) < 2 ^ n := by
            clear ih r hr
            induction n with
            | zero => simp
            | succ m ihm =>
              rw [Finset.sum_range_succ, pow_succ]
              split_ifs <;> omega
          by_cases hfn : f n = true
          · simp only [hfn, ↓reduceIte]
            by_cases hrn : r = n
            · subst hrn
              have hdiv :
                  ((∑ i ∈ Finset.range r, if f i = true then 2 ^ i else 0) + 2 ^ r) / 2 ^ r =
                    1 := by
                have h1 : (∑ i ∈ Finset.range r, if f i = true then 2 ^ i else 0) + 2 ^ r =
                    (∑ i ∈ Finset.range r, if f i = true then 2 ^ i else 0) + 1 * 2 ^ r := by ring
                rw [h1, Nat.add_mul_div_right _ _ (Nat.two_pow_pos r),
                  Nat.div_eq_of_lt hltS]
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, hfn]
              rfl
            · have hrlt : r < n := by omega
              have hadd : ((∑ i ∈ Finset.range n, if f i = true then 2 ^ i else 0) + 2 ^ n) =
                  (∑ i ∈ Finset.range n, if f i = true then 2 ^ i else 0) +
                    2 ^ (n - r) * 2 ^ r := by
                rw [← pow_add, Nat.sub_add_cancel (le_of_lt hrlt)]
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hadd,
                Nat.add_mul_div_right _ _ (Nat.two_pow_pos r)]
              have heven : 2 ∣ 2 ^ (n - r) := dvd_pow_self 2 (by omega)
              obtain ⟨q, hq⟩ := heven
              rw [hq, Nat.and_comm, Nat.and_one_is_mod, Nat.add_mul_mod_self_left,
                ← Nat.and_one_is_mod, Nat.and_comm, ← Nat.shiftRight_eq_div_pow, ← Nat.testBit]
              exact ih r hrlt
          · have hfnF : f n = false := Bool.eq_false_iff.mpr hfn
            simp only [hfnF, Bool.false_eq_true, ↓reduceIte, add_zero]
            by_cases hrn : r = n
            · subst hrn
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hltS, hfnF]
              rfl
            · exact ih r (by omega)
      have hsum : mVal = ∑ i ∈ Finset.range k,
          if (if h : i < k then decide (Slist[i] ∉ Q) else false) = true then 2 ^ i else 0 := by
        dsimp only [mVal]
        rw [← Fin.sum_univ_eq_sum_range (fun i =>
          if (if h : i < k then decide (Slist[i] ∉ Q) else false) = true then 2 ^ i else 0) k]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hq : Slist[j.val] ∈ Q <;> simp [j.isLt, hq]
      rw [hsum, hbitSum k _ j.val j.isLt]
      simp [j.isLt]
    refine ⟨⟨mVal, by omega⟩, ?_⟩
    ext v
    constructor
    · intro hv
      have hvS : v ∈ S := hmaskSub mVal hv
      obtain ⟨j, hj⟩ := eCol.surjective ⟨v, hvS⟩
      have hvEq : Slist[j.val] = v := congrArg Subtype.val hj
      rw [← hvEq, hmaskMem mVal j, hmBit j] at hv
      by_contra hnotQ
      rw [← hvEq] at hnotQ
      simp [hnotQ] at hv
    · intro hvQ
      have hvS : v ∈ S := hQS hvQ
      obtain ⟨j, hj⟩ := eCol.surjective ⟨v, hvS⟩
      have hvEq : Slist[j.val] = v := congrArg Subtype.val hj
      rw [← hvEq, hmaskMem mVal j, hmBit j]
      rw [← hvEq] at hvQ
      simp [hvQ]
  -- Show the LP feasible set matches `IsLPFeasibleSold` and has greatest value `(nOpt : ℝ)`.
  let feasSet : Set (Fin k → ℝ) :=
    {x : Fin k → ℝ | 0 ≤ x ∧ ∀ mask : Fin rhs.length,
      ∑ j : Fin k, (if mask.val.testBit j.val then (1 : ℝ) else 0) * x j ≤
        (rhs.getD mask.val 0 : ℝ)}
  have hvecIff : ∀ (x : Fin k → ℝ) (hx0 : 0 ≤ x),
      (x ∈ feasSet ↔
        IsLPFeasibleSold G P S wNN
          (fun u => if h : u ∈ S then ⟨x (eCol.symm ⟨u, h⟩), hx0 _⟩ else 0)) := by
    intro x hx0
    let p : V → ℝ≥0 := fun u => if h : u ∈ S then ⟨x (eCol.symm ⟨u, h⟩), hx0 _⟩ else 0
    have hsumMask (mask : Fin rhs.length) :
        ∑ j : Fin k, (if mask.val.testBit j.val then (1 : ℝ) else 0) * x j =
        (∑ u ∈ S, (p u : ℝ)) - ∑ u ∈ maskComplementFinset Slist mask.val, (p u : ℝ) := by
      set Q := maskComplementFinset Slist mask.val
      have hQS : Q ⊆ S := hmaskSub mask.val
      rw [← Finset.sum_sdiff hQS, add_sub_cancel_right]
      have h1 : ∑ u ∈ S \ Q, (p u : ℝ) = ∑ u ∈ S, if u ∈ Q then (0 : ℝ) else (p u : ℝ) := by
        symm
        rw [← Finset.sum_subset Finset.sdiff_subset]
        · refine Finset.sum_congr rfl fun u hu => by simp [(Finset.mem_sdiff.mp hu).2]
        · intro u huS huNot
          have huQ : u ∈ Q := by by_contra h; exact huNot (Finset.mem_sdiff.mpr ⟨huS, h⟩)
          simp [huQ]
      rw [h1, ← Finset.sum_attach S]
      refine Fintype.sum_equiv eCol _ _ fun j => ?_
      have hmem : (eCol j).1 ∈ Q ↔ !mask.val.testBit j.val := hmaskMem mask.val j
      have hpj : (p (eCol j).1 : ℝ) = x j := by
        have he : eCol.symm ⟨(eCol j).1, (eCol j).2⟩ = j := by simp
        simp only [p, (eCol j).2, ↓reduceDIte, he]
        rfl
      rw [hpj]
      cases hb : mask.val.testBit j.val
      · have hq : (eCol j).1 ∈ Q := hmem.mpr (by simp [hb])
        simp [hq]
      · have hq : (eCol j).1 ∉ Q := fun h => by simpa [hb] using hmem.mp h
        simp [hq]
    constructor
    · intro hxFeas
      refine isLPFeasibleSold_iff.mpr ⟨hfinS, fun Q hQS => ?_⟩
      obtain ⟨mask, rfl⟩ := hsubToMask Q hQS
      have hle := hxFeas.2 mask
      rw [hsumMask mask] at hle
      rw [hBase, hrhs mask]
      have hcast : ∀ (T : Finset V), (∑ u ∈ T, (p u : ℝ≥0∞)) = (((∑ u ∈ T, p u : ℝ≥0) : ℝ≥0∞)) :=
        fun T => by push_cast; rfl
      rw [hcast S, hcast (maskComplementFinset Slist mask.val)]
      have hnn : (∑ u ∈ S, p u) + (vcBase : ℝ≥0) ≤
          (∑ u ∈ maskComplementFinset Slist mask.val, p u) +
            ((vcBase + rhs.getD mask.val 0 : ℕ) : ℝ≥0) := by
        rw [← NNReal.coe_le_coe]
        simp only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_sum, Nat.cast_add]
        linarith
      simpa only [ENNReal.coe_add, ENNReal.coe_natCast] using ENNReal.coe_le_coe.mpr hnn
    · intro hLP
      refine ⟨hx0, fun mask => ?_⟩
      rw [hsumMask mask]
      have h1 := (isLPFeasibleSold_iff.mp hLP).2 (maskComplementFinset Slist mask.val)
        (hmaskSub mask.val)
      rw [hBase, hrhs mask] at h1
      have hcast : ∀ (T : Finset V), (∑ u ∈ T, (p u : ℝ≥0∞)) = (((∑ u ∈ T, p u : ℝ≥0) : ℝ≥0∞)) :=
        fun T => by push_cast; rfl
      rw [hcast S, hcast (maskComplementFinset Slist mask.val)] at h1
      have hnn : (∑ u ∈ S, p u) + (vcBase : ℝ≥0) ≤
          (∑ u ∈ maskComplementFinset Slist mask.val, p u) +
          ((vcBase + rhs.getD mask.val 0 : ℕ) : ℝ≥0) :=
        ENNReal.coe_le_coe.mp (by simpa only [ENNReal.coe_add, ENNReal.coe_natCast] using h1)
      have hR := NNReal.coe_le_coe.mpr hnn
      simp only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_sum, Nat.cast_add] at hR
      linarith
  -- Show `(nOpt : ℝ)` is the greatest objective value over `feasSet`.
  have hGreatN : IsGreatest ((fun x : Fin k → ℝ => ∑ j : Fin k, x j) '' feasSet) (nOpt : ℝ) := by
    constructor
    · have hp_lt : ∀ u ∈ S, pInt u < ⊤ := fun u huS =>
        pricing_lt_top_of_mem_yes hpIntFeas (hSP huS) (by simpa using huS)
      have hp_top : ∀ u ∈ P, u ∉ S → pInt u = ⊤ := fun u huP huNotS =>
        pricing_eq_top_of_mem_no hpIntFeas huP (by simpa using Finset.mem_sdiff.mpr ⟨huP, huNotS⟩)
      let xInt : Fin k → ℝ := fun j => ((pInt (eCol j).1).toNNReal : ℝ)
      have hxInt0 : 0 ≤ xInt := fun j => NNReal.coe_nonneg _
      have hpIntEq : ∀ u ∈ P, pInt u =
          if u ∈ S then (((if h : u ∈ S then ⟨xInt (eCol.symm ⟨u, h⟩), hxInt0 _⟩ else (0 : ℝ≥0) :
            ℝ≥0) : ℝ≥0∞)) else ⊤ := by
        intro u huP
        by_cases huS : u ∈ S
        · simp only [huS, ↓reduceIte, ↓reduceDIte, xInt]
          have h1 : (⟨((pInt (eCol (eCol.symm ⟨u, huS⟩)).1).toNNReal : ℝ), hxInt0 _⟩ : ℝ≥0) =
              (pInt u).toNNReal := by
            ext; simp
          rw [h1, ENNReal.coe_toNNReal (hp_lt u huS).ne]
        · simp [huS, hp_top u huP huS]
      have hxFeas : xInt ∈ feasSet :=
        (hvecIff xInt hxInt0).mpr ((isLPFeasibleSold_iff_isFeasiblePricing hSP).mpr
          ((isFeasiblePricing_congr (fun _ _ => rfl) hpIntEq).mp hpIntFeas))
      refine ⟨xInt, hxFeas, ?_⟩
      have hrevEq : (revenue P pInt : ℝ) = ∑ j : Fin k, xInt j := by
        rw [revenue_eq_sum, NNReal.coe_sum, ← Finset.sum_subset hSP]
        · rw [← Finset.sum_attach S]
          refine (Fintype.sum_equiv eCol _ _ fun j => ?_).symm
          simp [xInt]
        · intro u huP huNotS; simp [hp_top u huP huNotS]
      dsimp only
      rw [← hrevEq, hnOpt]; simp
    · rintro val ⟨x, hxFeas, rfl⟩
      have hLP := (hvecIff x hxFeas.1).mp hxFeas
      let pNN : V → ℝ≥0 := fun u => if h : u ∈ S then ⟨x (eCol.symm ⟨u, h⟩), hxFeas.1 _⟩ else 0
      let pExt : Pricing V := fun u => if u ∈ S then (pNN u : ℝ≥0∞) else ⊤
      have hpExtFeas : IsFeasiblePricing G P wNN (exactSoldCommitment P S) pExt :=
        (isLPFeasibleSold_iff_isFeasiblePricing hSP).mp hLP
      have hrevExt : revenue P pExt = ∑ u ∈ S, pNN u := by
        rw [revenue_eq_sum, ← Finset.sum_subset hSP]
        · refine Finset.sum_congr rfl fun u hu => by simp [pExt, hu]
        · intro u _ huNot; simp [pExt, huNot]
      have hle := le_optRev_of_isFeasible hpExtFeas
      rw [hOptEqN, WithBot.coe_le_coe, hrevExt] at hle
      have hleNN : ∑ u ∈ S, pNN u ≤ (nOpt : ℝ≥0) := by
        exact ENNReal.coe_le_coe.mp (by simpa using hle)
      have hsumX : ∑ j : Fin k, x j = ((∑ u ∈ S, pNN u : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_sum, ← Finset.sum_attach S]
        refine Fintype.sum_equiv eCol _ _ fun j => ?_
        have he : eCol.symm ⟨(eCol j).1, (eCol j).2⟩ = j := by simp
        simp only [pNN, (eCol j).2, ↓reduceDIte, he]
        rfl
      dsimp only
      rw [hsumX]
      exact_mod_cast NNReal.coe_le_coe.mpr hleNN
  -- Combine `cramerBestFrac_spec` with `hGreatN`.
  obtain ⟨hfPos, hfGreat⟩ := cramerBestFrac_spec k rhs budget hcap hGreatN.bddAbove
  have hfracEq : ((cramerBestFrac k rhs budget).1 : ℝ) / ((cramerBestFrac k rhs budget).2 : ℝ) =
      (nOpt : ℝ) :=
    hfGreat.unique hGreatN
  have hmul : (cramerBestFrac k rhs budget).1 = nOpt * (cramerBestFrac k rhs budget).2 := by
    have hR : ((cramerBestFrac k rhs budget).1 : ℝ) =
        (nOpt : ℝ) * ((cramerBestFrac k rhs budget).2 : ℝ) :=
      (div_eq_iff (ne_of_gt (Nat.cast_pos.mpr hfPos))).mp hfracEq
    exact_mod_cast hR
  have hdiv : cramerSolveLP k rhs budget = nOpt := by
    dsimp only [cramerSolveLP]
    rw [hmul, Nat.mul_div_cancel _ hfPos]
  rw [hOptEqN, hdiv]

end CramerExactness

end Papers.arxiv_2607_16078
