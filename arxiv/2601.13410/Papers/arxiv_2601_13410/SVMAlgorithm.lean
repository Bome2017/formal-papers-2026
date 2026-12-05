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

public import Papers.arxiv_2601_13410.PolyTimeLP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Computable Polynomial-Time Hilbert & Funk SVM Algorithms

Defines the structured rational SVM instance encoding (`HilbertSVMInput`, `encSVMInput`), exact
rational denominator clearing (`ratSum`, `clearRatIneq`, `clearRatEq`), the dyadic logarithmic grid
`gridRho` representing `ρ = e^{2r}` (or `e^r` for Funk) up to `O(d B)` margin and `O(log(1/ε))`
fractional precision, the repaired dual LP builders (`buildHilbertLP`, `buildFunkLP`,
`buildStrictSepLP`), and the binary-search SVM algorithms (`hilbertSVMAlg`, `funkSVMAlg`), together
with unconditional multi-tape Turing machine polynomial-time computability certificates
(`ComputableInPolyTime`) under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2601_13410.HilbertSVMInput`, `Papers.arxiv_2601_13410.encSVMInput`,
  `Papers.arxiv_2601_13410.encHyperplane`: rational SVM input and hyperplane output encodings.
* `Papers.arxiv_2601_13410.gridRho`: dyadic logarithmic grid of rational ratios `ρ ≥ 1`.
* `Papers.arxiv_2601_13410.buildHilbertLP`, `Papers.arxiv_2601_13410.buildFunkLP`,
  `Papers.arxiv_2601_13410.buildStrictSepLP`: exact integer LP encodings of repaired Opt. (10),
  Remark 3.3 (`LP-funk`), and strict linear separation.
* `Papers.arxiv_2601_13410.hilbertSVMAlg`, `Papers.arxiv_2601_13410.funkSVMAlg`:
  polynomial-time binary-search SVM algorithms for Hilbert and Funk metrics.

## Main results

* `Papers.arxiv_2601_13410.computableInPolyTime_hilbertSVMAlg`:
  `ComputableInPolyTime hilbertSVMAlg encSVMInput (encOption encHyperplane)`.
* `Papers.arxiv_2601_13410.computableInPolyTime_funkSVMAlg`:
  `ComputableInPolyTime funkSVMAlg encSVMInput (encOption encHyperplane)`.
-/

public section

namespace Papers.arxiv_2601_13410

open Cslib Cslib.Complexity Cslib.LinearAlgebra
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Part 1: Rational SVM Input / Output Structures and Encodings -/

/-- Rational input instance for the Hilbert and Funk maximum-margin SVM problems (Theorem 1.1 and
Remark 3.3 of `arXiv:2601.13410`). -/
@[ext]
structure HilbertSVMInput where
  /-- Ambient Euclidean dimension `d`. -/
  dim : ℕ
  /-- Bounding hyperplanes `(w_j, c_j)` defining `Ω`. -/
  hyperplanes : List (List ℚ × ℚ)
  /-- Positive-class training points `P⁺`. -/
  posPoints : List (List ℚ)
  /-- Negative-class training points `P⁻`. -/
  negPoints : List (List ℚ)
  /-- Desired additive margin accuracy `ε > 0`. -/
  eps : ℚ
  deriving DecidableEq

/-- Multi-tape binary encoding of `HilbertSVMInput` (unary dimension `d`, framed rational lists,
and binary rational `ε`). -/
enc_structure encSVMInput : HilbertSVMInput where
  dim : encUnary,
  hyperplanes : (encList (encPair (encList encRat) encRat)),
  posPoints : (encList (encList encRat)),
  negPoints : (encList (encList encRat)),
  eps : encRat

/-- Multi-tape binary encoding of a rational separating hyperplane `(w, c)`. -/
abbrev encHyperplane : (List ℚ × ℚ) ↪ List Bool :=
  encPair (encList encRat) encRat

/-! ### Part 2: Exact Rational Helpers, Denominator Clearing, and Dyadic Grid -/

/-- Exact rational list sum computed via common denominator `rowDenomProd l` to keep intermediate
bit-lengths polynomial in `(encList encRat l).length`. -/
@[expose] def ratSum (l : List ℚ) : ℚ :=
  let d := rowDenomProd l
  Rat.divInt (l.map fun q => q.num * Int.ofNat (d / q.den)).sum (d : ℤ)

/-- Evaluate a rational hyperplane `(w, c)` at a rational point `p` in dimension `d`. -/
@[expose] def ratEval (d : ℕ) (plane : List ℚ × ℚ) (p : List ℚ) : ℚ :=
  ratSum ((List.range d).map fun t => plane.1.getD t 0 * p.getD t 0) + plane.2

/-- Clear denominators of a rational linear inequality `∑ row[j] x_j ≤ rhs` by multiplying by
`rowDenomProd (rhs :: row) > 0`. -/
@[expose] def clearRatIneq (row : List ℚ) (rhs : ℚ) : LinearInequality :=
  let d := rowDenomProd (rhs :: row)
  ⟨row.map fun q => q.num * Int.ofNat (d / q.den), rhs.num * Int.ofNat (d / rhs.den)⟩

/-- Clear denominators of a rational linear equality `∑ row[j] x_j = rhs` as two integer
inequalities `aᵀ x ≤ b` and `-aᵀ x ≤ -b`. -/
@[expose] def clearRatEq (row : List ℚ) (rhs : ℚ) : List LinearInequality :=
  let ineq := clearRatIneq row rhs
  [ineq, ⟨ineq.coeffs.map (- ·), -ineq.bound⟩]

/-- Bit-size of a single rational number `max q.num.natAbs.size q.den.size`. -/
@[expose] def ratBits (q : ℚ) : ℕ :=
  max q.num.natAbs.size q.den.size

/-- Maximum bit-size over a list of rationals. -/
@[expose] def ratListMaxBits (l : List ℚ) : ℕ :=
  l.foldl (fun acc q => max acc (ratBits q)) 0

/-- Maximum bit-size of all hyperplane and point coordinates in `I` (at least `1`). -/
@[expose] def inputMaxBits (I : HilbertSVMInput) : ℕ :=
  let bH := I.hyperplanes.foldl (fun acc pl => max acc (max (ratListMaxBits pl.1) (ratBits pl.2))) 1
  let bP := I.posPoints.foldl (fun acc p => max acc (ratListMaxBits p)) 1
  let bN := I.negPoints.foldl (fun acc p => max acc (ratListMaxBits p)) 1
  max bH (max bP bN)

/-- Unary grid fractional precision `t = I.eps.den.size + 2`, ensuring `2^(-t) < I.eps / 2`. -/
@[expose] def gridPrec (I : HilbertSVMInput) : ℕ :=
  I.eps.den.size + 2

/-- Unary grid exponent upper bound `K = 4 * (d + (2 d + 3) * B_in) + 4 = O(d B)`. -/
@[expose] def gridK (I : HilbertSVMInput) : ℕ :=
  4 * (I.dim + (2 * I.dim + 3) * inputMaxBits I) + 4

/-- Unary binary-search step count `steps = (gridK I).size + gridPrec I + 2`. -/
@[expose] def gridSteps (I : HilbertSVMInput) : ℕ :=
  (gridK I).size + gridPrec I + 2

/-- Dyadic logarithmic grid value
`ρ(K, t, idx) = ((2^t + (idx % 2^t)) * 2^(min K (idx / 2^t))) / 2^t`.
For `0 ≤ idx ≤ K * 2^t`, `ρ` increases strictly from `1` to `2^K` with consecutive ratio at most
`1 + 2^(-t)`. -/
@[expose] def gridRho (K t : ℕ) (idx : ℕ) : ℚ :=
  let P := 2 ^ t
  let q := min K (idx / P)
  let rem := idx % P
  (((P + rem : ℕ) : ℚ) * ((2 ^ q : ℕ) : ℚ)) / ((P : ℕ) : ℚ)

/-! ### Part 3: Repaired Dual LP Builders and Binary-Search SVM Algorithms -/

/-- Build the integer LP equivalent to repaired Opt. (10) (`RepairedDualLPFeasible`) at
`ρ = e^{2r}` (`ρ > 1`). Variables are `[w_0..w_{d-1}, c, yPos_{0,0,0}..., yNeg_{0,0,0}...]`. -/
@[expose] def buildHilbertLP (I : HilbertSVMInput) (ρ : ℚ) : List LinearInequality :=
  let d := I.dim
  let m := I.hyperplanes.length
  let nP := I.posPoints.length
  let nN := I.negPoints.length
  let M2 := m * m
  let numVars := d + 1 + (nP + nN) * M2
  let p0 := I.posPoints.getD 0 []
  let q0 := I.negPoints.getD 0 []
  let normEq := clearRatEq ((List.range d).map fun t => p0.getD t 0 - q0.getD t 0) 1
  let nonnegRows := (List.range ((nP + nN) * M2)).map fun idx =>
    LinearInequality.mk (unitIntVec numVars (d + 1 + idx) (-1)) 0
  let posRows := ((List.range nP).map fun i =>
    let p := I.posPoints.getD i []
    let evals := (List.range m).map fun j => ratEval d (I.hyperplanes.getD j ([], 0)) p
    let padLeft := (List.range (i * M2)).map (fun _ => (0 : ℚ))
    let normalEqs := ((List.range d).map fun t =>
      let wPart := (List.range d).map fun col => if col == t then (-1 : ℚ) else 0
      let yBlock := ((List.range m).map fun j =>
        (List.range m).map fun k =>
          if j == k then (0 : ℚ)
          else ρ * evals.getD k 0 * (I.hyperplanes.getD j ([], 0)).1.getD t 0 -
               evals.getD j 0 * (I.hyperplanes.getD k ([], 0)).1.getD t 0).flatten
      clearRatEq (wPart ++ (0 : ℚ) :: (padLeft ++ yBlock)) 0).flatten
    let offsetIneq :=
      let wPart := (List.range d).map (fun _ => (0 : ℚ))
      let yBlock := ((List.range m).map fun j =>
        (List.range m).map fun k =>
          if j == k then (0 : ℚ)
          else ρ * evals.getD k 0 * (I.hyperplanes.getD j ([], 0)).2 -
               evals.getD j 0 * (I.hyperplanes.getD k ([], 0)).2).flatten
      clearRatIneq (wPart ++ (-1 : ℚ) :: (padLeft ++ yBlock)) 0
    offsetIneq :: normalEqs).flatten
  let negRows := ((List.range nN).map fun i =>
    let p := I.negPoints.getD i []
    let evals := (List.range m).map fun j => ratEval d (I.hyperplanes.getD j ([], 0)) p
    let padLeft := (List.range ((nP + i) * M2)).map (fun _ => (0 : ℚ))
    let normalEqs := ((List.range d).map fun t =>
      let wPart := (List.range d).map fun col => if col == t then (1 : ℚ) else 0
      let yBlock := ((List.range m).map fun j =>
        (List.range m).map fun k =>
          if j == k then (0 : ℚ)
          else ρ * evals.getD k 0 * (I.hyperplanes.getD j ([], 0)).1.getD t 0 -
               evals.getD j 0 * (I.hyperplanes.getD k ([], 0)).1.getD t 0).flatten
      clearRatEq (wPart ++ (0 : ℚ) :: (padLeft ++ yBlock)) 0).flatten
    let offsetIneq :=
      let wPart := (List.range d).map (fun _ => (0 : ℚ))
      let yBlock := ((List.range m).map fun j =>
        (List.range m).map fun k =>
          if j == k then (0 : ℚ)
          else ρ * evals.getD k 0 * (I.hyperplanes.getD j ([], 0)).2 -
               evals.getD j 0 * (I.hyperplanes.getD k ([], 0)).2).flatten
      clearRatIneq (wPart ++ (1 : ℚ) :: (padLeft ++ yBlock)) 0
    offsetIneq :: normalEqs).flatten
  normEq ++ nonnegRows ++ posRows ++ negRows

/-- Build the integer LP equivalent to Remark 3.3 (`RepairedFunkDualLPFeasible`) at `ρ = e^r`
(`ρ > 1`). Multiplying each Funk-ball row by `ρ > 0` yields `(ρ w_j, ρ c_j - f_j(p_i))`. -/
@[expose] def buildFunkLP (I : HilbertSVMInput) (ρ : ℚ) : List LinearInequality :=
  let d := I.dim
  let m := I.hyperplanes.length
  let nP := I.posPoints.length
  let nN := I.negPoints.length
  let numVars := d + 1 + (nP + nN) * m
  let p0 := I.posPoints.getD 0 []
  let q0 := I.negPoints.getD 0 []
  let normEq := clearRatEq ((List.range d).map fun t => p0.getD t 0 - q0.getD t 0) 1
  let nonnegRows := (List.range ((nP + nN) * m)).map fun idx =>
    LinearInequality.mk (unitIntVec numVars (d + 1 + idx) (-1)) 0
  let posRows := ((List.range nP).map fun i =>
    let p := I.posPoints.getD i []
    let evals := (List.range m).map fun j => ratEval d (I.hyperplanes.getD j ([], 0)) p
    let padLeft := (List.range (i * m)).map (fun _ => (0 : ℚ))
    let normalEqs := ((List.range d).map fun t =>
      let wPart := (List.range d).map fun col => if col == t then (-1 : ℚ) else 0
      let yBlock := (List.range m).map fun j => ρ * (I.hyperplanes.getD j ([], 0)).1.getD t 0
      clearRatEq (wPart ++ (0 : ℚ) :: (padLeft ++ yBlock)) 0).flatten
    let offsetIneq :=
      let wPart := (List.range d).map (fun _ => (0 : ℚ))
      let yBlock := (List.range m).map fun j =>
        ρ * (I.hyperplanes.getD j ([], 0)).2 - evals.getD j 0
      clearRatIneq (wPart ++ (-1 : ℚ) :: (padLeft ++ yBlock)) 0
    offsetIneq :: normalEqs).flatten
  let negRows := ((List.range nN).map fun i =>
    let p := I.negPoints.getD i []
    let evals := (List.range m).map fun j => ratEval d (I.hyperplanes.getD j ([], 0)) p
    let padLeft := (List.range ((nP + i) * m)).map (fun _ => (0 : ℚ))
    let normalEqs := ((List.range d).map fun t =>
      let wPart := (List.range d).map fun col => if col == t then (1 : ℚ) else 0
      let yBlock := (List.range m).map fun j => ρ * (I.hyperplanes.getD j ([], 0)).1.getD t 0
      clearRatEq (wPart ++ (0 : ℚ) :: (padLeft ++ yBlock)) 0).flatten
    let offsetIneq :=
      let wPart := (List.range d).map (fun _ => (0 : ℚ))
      let yBlock := (List.range m).map fun j =>
        ρ * (I.hyperplanes.getD j ([], 0)).2 - evals.getD j 0
      clearRatIneq (wPart ++ (1 : ℚ) :: (padLeft ++ yBlock)) 0
    offsetIneq :: normalEqs).flatten
  normEq ++ nonnegRows ++ posRows ++ negRows

/-- Strict linear separation LP (`wᵀ p_i + c ≥ 1` for `p_i ∈ P⁺`, `wᵀ q_j + c ≤ -1` for
`q_j ∈ P⁻`), used when `optMargin < ε` so binary search terminates at `lo = 0`. -/
@[expose] def buildStrictSepLP (I : HilbertSVMInput) : List LinearInequality :=
  let d := I.dim
  let posRows := I.posPoints.map fun p =>
    clearRatIneq (((List.range d).map fun t => -(p.getD t 0)) ++ [(-1 : ℚ)]) (-1)
  let negRows := I.negPoints.map fun q =>
    clearRatIneq (((List.range d).map fun t => q.getD t 0) ++ [(1 : ℚ)]) (-1)
  posRows ++ negRows

/-- Extract the separating hyperplane `(w, c)` from a rational LP solution list of length
`≥ d + 1`. -/
@[expose] def extractHyperplane (d : ℕ) (sol : List ℚ) : List ℚ × ℚ :=
  ((List.range d).map fun t => sol.getD t 0, sol.getD d 0)

/-- One binary-search step on `[lo, hi]` using the Hilbert LP feasibility oracle. -/
@[expose] def hilbertBSearchStep (I : HilbertSVMInput) (K t : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  if decide (st.2 ≤ st.1 + 1) then st
  else
    let mid := (st.1 + st.2) / 2
    if lpFeasible (buildHilbertLP I (gridRho K t mid)) then (mid, st.2)
    else (st.1, mid)

/-- One binary-search step on `[lo, hi]` using the Funk LP feasibility oracle. -/
@[expose] def funkBSearchStep (I : HilbertSVMInput) (K t : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  if decide (st.2 ≤ st.1 + 1) then st
  else
    let mid := (st.1 + st.2) / 2
    if lpFeasible (buildFunkLP I (gridRho K t mid)) then (mid, st.2)
    else (st.1, mid)

/-- **Polynomial-time `(optMargin - ε)`-optimal Hilbert SVM algorithm (Theorem 1.1)**:
binary-searches over the dyadic logarithmic grid `[0, K * 2^t]` using `lpFeasible` and extracts an
exact rational separating hyperplane via `lpSolve`. -/
@[expose] def hilbertSVMAlg (I : HilbertSVMInput) : Option (List ℚ × ℚ) :=
  let K := gridK I
  let t := gridPrec I
  let steps := gridSteps I
  let hi0 := K * 2 ^ t
  let finalInterval := (hilbertBSearchStep I K t)^[steps] (0, hi0)
  let lo := finalInterval.1
  let sys := if decide (lo = 0) then buildStrictSepLP I else buildHilbertLP I (gridRho K t lo)
  (lpSolve sys).map (extractHyperplane I.dim)

/-- **Polynomial-time `(optFunkMargin - ε)`-optimal Funk SVM algorithm (Remark 3.3)**. -/
@[expose] def funkSVMAlg (I : HilbertSVMInput) : Option (List ℚ × ℚ) :=
  let K := gridK I
  let t := gridPrec I
  let steps := gridSteps I
  let hi0 := K * 2 ^ t
  let finalInterval := (funkBSearchStep I K t)^[steps] (0, hi0)
  let lo := finalInterval.1
  let sys := if decide (lo = 0) then buildStrictSepLP I else buildFunkLP I (gridRho K t lo)
  (lpSolve sys).map (extractHyperplane I.dim)

/-! #### Semantic API lemmas for rational SVM definitions -/

theorem ratSum_eq_divInt (l : List ℚ) :
    ratSum l =
      Rat.divInt (l.map fun q => q.num * Int.ofNat (rowDenomProd l / q.den)).sum
        (rowDenomProd l : ℤ) := rfl

theorem ratEval_eq_ratSum_add (d : ℕ) (plane : List ℚ × ℚ) (p : List ℚ) :
    ratEval d plane p =
      ratSum ((List.range d).map fun t => plane.1.getD t 0 * p.getD t 0) + plane.2 := rfl

theorem clearRatIneq_coeffs (row : List ℚ) (rhs : ℚ) :
    (clearRatIneq row rhs).coeffs =
      row.map fun q => q.num * Int.ofNat (rowDenomProd (rhs :: row) / q.den) := rfl

theorem clearRatIneq_bound (row : List ℚ) (rhs : ℚ) :
    (clearRatIneq row rhs).bound = rhs.num * Int.ofNat (rowDenomProd (rhs :: row) / rhs.den) := rfl

theorem clearRatIneq_coeffs_length (row : List ℚ) (rhs : ℚ) :
    (clearRatIneq row rhs).coeffs.length = row.length := by
  simp [clearRatIneq]

theorem clearRatEq_eq_pair (row : List ℚ) (rhs : ℚ) :
    clearRatEq row rhs =
      [clearRatIneq row rhs,
        ⟨(clearRatIneq row rhs).coeffs.map (- ·), -(clearRatIneq row rhs).bound⟩] := rfl

theorem clearRatEq_coeffs_length {row : List ℚ} {rhs : ℚ} {r : LinearInequality}
    (hr : r ∈ clearRatEq row rhs) : r.coeffs.length = row.length := by
  simp only [clearRatEq, clearRatIneq, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> simp

theorem gridPrec_eq_add (I : HilbertSVMInput) : gridPrec I = I.eps.den.size + 2 := rfl

theorem gridK_eq_formula (I : HilbertSVMInput) :
    gridK I = 4 * (I.dim + (2 * I.dim + 3) * inputMaxBits I) + 4 := rfl

theorem gridSteps_eq_add (I : HilbertSVMInput) :
    gridSteps I = (gridK I).size + gridPrec I + 2 := rfl

theorem gridRho_eq_div (K t idx : ℕ) :
    gridRho K t idx =
      (((2 ^ t + idx % 2 ^ t : ℕ) : ℚ) * ((2 ^ min K (idx / 2 ^ t) : ℕ) : ℚ)) /
        ((2 ^ t : ℕ) : ℚ) := rfl

theorem extractHyperplane_fst (d : ℕ) (sol : List ℚ) :
    (extractHyperplane d sol).1 = (List.range d).map fun t => sol.getD t 0 := rfl

theorem extractHyperplane_snd (d : ℕ) (sol : List ℚ) :
    (extractHyperplane d sol).2 = sol.getD d 0 := rfl

theorem extractHyperplane_fst_length (d : ℕ) (sol : List ℚ) :
    (extractHyperplane d sol).1.length = d := by
  simp [extractHyperplane]

theorem extractHyperplane_fst_getD (d : ℕ) (sol : List ℚ) {t : ℕ} (ht : t < d) :
    (extractHyperplane d sol).1.getD t 0 = sol.getD t 0 := by
  simp only [extractHyperplane]
  rw [List.getD_eq_getElem _ _ (by simp [ht]), List.getElem_map, List.getElem_range]

theorem buildHilbertLP_eq_append (I : HilbertSVMInput) (ρ : ℚ) :
    buildHilbertLP I ρ =
      let d := I.dim
      let m := I.hyperplanes.length
      let nP := I.posPoints.length
      let nN := I.negPoints.length
      let M2 := m * m
      let numVars := d + 1 + (nP + nN) * M2
      let p0 := I.posPoints.getD 0 []
      let q0 := I.negPoints.getD 0 []
      let normEq := clearRatEq ((List.range d).map fun t => p0.getD t 0 - q0.getD t 0) 1
      let nonnegRows := (List.range ((nP + nN) * M2)).map fun idx =>
        LinearInequality.mk (unitIntVec numVars (d + 1 + idx) (-1)) 0
      let posRows := ((List.range nP).map fun i =>
        let p := I.posPoints.getD i []
        let evals := (List.range m).map fun j => ratEval d (I.hyperplanes.getD j ([], 0)) p
        let padLeft := (List.range (i * M2)).map (fun _ => (0 : ℚ))
        let normalEqs := ((List.range d).map fun t =>
          let wPart := (List.range d).map fun col => if col == t then (-1 : ℚ) else 0
          let yBlock := ((List.range m).map fun j =>
            (List.range m).map fun k =>
              if j == k then (0 : ℚ)
              else ρ * evals.getD k 0 * (I.hyperplanes.getD j ([], 0)).1.getD t 0 -
                   evals.getD j 0 * (I.hyperplanes.getD k ([], 0)).1.getD t 0).flatten
          clearRatEq (wPart ++ (0 : ℚ) :: (padLeft ++ yBlock)) 0).flatten
        let offsetIneq :=
          let wPart := (List.range d).map (fun _ => (0 : ℚ))
          let yBlock := ((List.range m).map fun j =>
            (List.range m).map fun k =>
              if j == k then (0 : ℚ)
              else ρ * evals.getD k 0 * (I.hyperplanes.getD j ([], 0)).2 -
                   evals.getD j 0 * (I.hyperplanes.getD k ([], 0)).2).flatten
          clearRatIneq (wPart ++ (-1 : ℚ) :: (padLeft ++ yBlock)) 0
        offsetIneq :: normalEqs).flatten
      let negRows := ((List.range nN).map fun i =>
        let p := I.negPoints.getD i []
        let evals := (List.range m).map fun j => ratEval d (I.hyperplanes.getD j ([], 0)) p
        let padLeft := (List.range ((nP + i) * M2)).map (fun _ => (0 : ℚ))
        let normalEqs := ((List.range d).map fun t =>
          let wPart := (List.range d).map fun col => if col == t then (1 : ℚ) else 0
          let yBlock := ((List.range m).map fun j =>
            (List.range m).map fun k =>
              if j == k then (0 : ℚ)
              else ρ * evals.getD k 0 * (I.hyperplanes.getD j ([], 0)).1.getD t 0 -
                   evals.getD j 0 * (I.hyperplanes.getD k ([], 0)).1.getD t 0).flatten
          clearRatEq (wPart ++ (0 : ℚ) :: (padLeft ++ yBlock)) 0).flatten
        let offsetIneq :=
          let wPart := (List.range d).map (fun _ => (0 : ℚ))
          let yBlock := ((List.range m).map fun j =>
            (List.range m).map fun k =>
              if j == k then (0 : ℚ)
              else ρ * evals.getD k 0 * (I.hyperplanes.getD j ([], 0)).2 -
                   evals.getD j 0 * (I.hyperplanes.getD k ([], 0)).2).flatten
          clearRatIneq (wPart ++ (1 : ℚ) :: (padLeft ++ yBlock)) 0
        offsetIneq :: normalEqs).flatten
      normEq ++ nonnegRows ++ posRows ++ negRows := rfl

theorem buildFunkLP_eq_append (I : HilbertSVMInput) (ρ : ℚ) :
    buildFunkLP I ρ =
      let d := I.dim
      let m := I.hyperplanes.length
      let nP := I.posPoints.length
      let nN := I.negPoints.length
      let numVars := d + 1 + (nP + nN) * m
      let p0 := I.posPoints.getD 0 []
      let q0 := I.negPoints.getD 0 []
      let normEq := clearRatEq ((List.range d).map fun t => p0.getD t 0 - q0.getD t 0) 1
      let nonnegRows := (List.range ((nP + nN) * m)).map fun idx =>
        LinearInequality.mk (unitIntVec numVars (d + 1 + idx) (-1)) 0
      let posRows := ((List.range nP).map fun i =>
        let p := I.posPoints.getD i []
        let evals := (List.range m).map fun j => ratEval d (I.hyperplanes.getD j ([], 0)) p
        let padLeft := (List.range (i * m)).map (fun _ => (0 : ℚ))
        let normalEqs := ((List.range d).map fun t =>
          let wPart := (List.range d).map fun col => if col == t then (-1 : ℚ) else 0
          let yBlock := (List.range m).map fun j => ρ * (I.hyperplanes.getD j ([], 0)).1.getD t 0
          clearRatEq (wPart ++ (0 : ℚ) :: (padLeft ++ yBlock)) 0).flatten
        let offsetIneq :=
          let wPart := (List.range d).map (fun _ => (0 : ℚ))
          let yBlock := (List.range m).map fun j =>
            ρ * (I.hyperplanes.getD j ([], 0)).2 - evals.getD j 0
          clearRatIneq (wPart ++ (-1 : ℚ) :: (padLeft ++ yBlock)) 0
        offsetIneq :: normalEqs).flatten
      let negRows := ((List.range nN).map fun i =>
        let p := I.negPoints.getD i []
        let evals := (List.range m).map fun j => ratEval d (I.hyperplanes.getD j ([], 0)) p
        let padLeft := (List.range ((nP + i) * m)).map (fun _ => (0 : ℚ))
        let normalEqs := ((List.range d).map fun t =>
          let wPart := (List.range d).map fun col => if col == t then (1 : ℚ) else 0
          let yBlock := (List.range m).map fun j => ρ * (I.hyperplanes.getD j ([], 0)).1.getD t 0
          clearRatEq (wPart ++ (0 : ℚ) :: (padLeft ++ yBlock)) 0).flatten
        let offsetIneq :=
          let wPart := (List.range d).map (fun _ => (0 : ℚ))
          let yBlock := (List.range m).map fun j =>
            ρ * (I.hyperplanes.getD j ([], 0)).2 - evals.getD j 0
          clearRatIneq (wPart ++ (1 : ℚ) :: (padLeft ++ yBlock)) 0
        offsetIneq :: normalEqs).flatten
      normEq ++ nonnegRows ++ posRows ++ negRows := rfl

theorem buildStrictSepLP_eq_append (I : HilbertSVMInput) :
    buildStrictSepLP I =
      (I.posPoints.map fun p =>
        clearRatIneq (((List.range I.dim).map fun t => -(p.getD t 0)) ++ [(-1 : ℚ)]) (-1)) ++
      (I.negPoints.map fun q =>
        clearRatIneq (((List.range I.dim).map fun t => q.getD t 0) ++ [(1 : ℚ)]) (-1)) := rfl

theorem hilbertSVMAlg_eq_map (I : HilbertSVMInput) :
    hilbertSVMAlg I =
      let K := gridK I
      let t := gridPrec I
      let steps := gridSteps I
      let hi0 := K * 2 ^ t
      let lo := ((hilbertBSearchStep I K t)^[steps] (0, hi0)).1
      let sys := if decide (lo = 0) then buildStrictSepLP I else buildHilbertLP I (gridRho K t lo)
      (lpSolve sys).map (extractHyperplane I.dim) := rfl

theorem funkSVMAlg_eq_map (I : HilbertSVMInput) :
    funkSVMAlg I =
      let K := gridK I
      let t := gridPrec I
      let steps := gridSteps I
      let hi0 := K * 2 ^ t
      let lo := ((funkBSearchStep I K t)^[steps] (0, hi0)).1
      let sys := if decide (lo = 0) then buildStrictSepLP I else buildFunkLP I (gridRho K t lo)
      (lpSolve sys).map (extractHyperplane I.dim) := rfl

/-! ### Part 4: Polynomial-Time Computability Certificates (`ComputableInPolyTime`) -/

section PolyTimeSVM

attribute [local irreducible] encRat encIntBin encNat encSVMInput encLinearInequality
  lpFeasible lpSolve

@[local fun_prop]
private theorem unary_max_poly2 {α : Type} {input : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a => max (f a) (g a)) input encUnary :=
  unary_max.comp (hf.prod hg)

@[local fun_prop]
private theorem binary_two_pow_poly2 {α : Type} {input : α ↪ List Bool} {k : α → ℕ}
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a => 2 ^ k a) input encNat :=
  binary_two_pow.comp hk

@[local fun_prop]
private theorem intBin_natCast_poly2 {α : Type} {input : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n input encNat) :
    ComputableInPolyTime (fun a => (n a : ℤ)) input encIntBin :=
  intBin_natCast.comp hn

@[local fun_prop]
private theorem intBin_ofNat_poly {α : Type} {input : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n input encNat) :
    ComputableInPolyTime (fun a => Int.ofNat (n a)) input encIntBin :=
  intBin_natCast.comp hn

@[local fun_prop]
private theorem intBin_neg_poly2 {α : Type} {input : α ↪ List Bool} {f : α → ℤ}
    (hf : ComputableInPolyTime f input encIntBin) :
    ComputableInPolyTime (fun a => -(f a)) input encIntBin :=
  intBin_neg.comp hf

@[local fun_prop]
private theorem binary_size_poly {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f input encNat) :
    ComputableInPolyTime (fun a => (f a).size) input encUnary :=
  binary_size.comp hf

@[local fun_prop]
private theorem rat_natCast_poly {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f input encNat) :
    ComputableInPolyTime (fun a => (f a : ℚ)) input encRat :=
  rat_natCast.comp hf

/-- Helper: `rowDenomProd` is computable in polynomial time. -/
@[local fun_prop]
private theorem rowDenomProd_poly {α : Type} {encIn : α ↪ List Bool} {r : α → List ℚ}
    (hr : ComputableInPolyTime r encIn (encList encRat)) :
    ComputableInPolyTime (fun a => rowDenomProd (r a)) encIn encNat := by
  have hbase : ComputableInPolyTime rowDenomProd (encList encRat) encNat := by
    unfold rowDenomProd
    refine (foldlWith_spec
      (encP := encBool) (encA := encRat) (encB := encNat)
      (par := fun _ => false) (list := fun row => row) (init := fun _ => 1)
      (step := fun _ acc q => acc * q.den)
      (.const false) id' (.const 1) ?_
      (fun _ consumed acc => acc ≤ 2 ^ (encList encRat consumed).length)
      (fun _ => Nat.one_le_two_pow)
      (fun _ consumed state value _ hinv => ?_)
      (size := fun row => (encList encRat row).length + 1)
      (PolyBounded.self.add (.const 1))
      (fun row consumed state hpre hinv => ?_)).1
    · exact binary_mul' ((snd _ _).comp (fst _ _)) (rat_den.comp (snd _ _))
    · have hval : value.den ≤ 2 ^ (encRat value).length :=
        (den_lt_two_pow_length_encRat value).le
      have hlen : (encList encRat (consumed ++ [value])).length =
          (encList encRat consumed).length + (2 * (encRat value).length + 1) := by
        rw [encList_append, List.length_append, encList_cons, encList_nil,
          List.append_nil, length_frame]
      rw [hlen]
      have hpow : 2 ^ ((encList encRat consumed).length + (encRat value).length) ≤
          2 ^ ((encList encRat consumed).length + (2 * (encRat value).length + 1)) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact (Nat.mul_le_mul hinv hval).trans (by rw [← Nat.pow_add]; exact hpow)
    · have hpre_len : (encList encRat consumed).length ≤ (encList encRat row).length := by
        obtain ⟨rest, rfl⟩ := hpre
        simp only [encList_append, List.length_append, Nat.le_add_right]
      have hlt : state < 2 ^ ((encList encRat row).length + 1) :=
        (hinv.trans (Nat.pow_le_pow_right (by omega) hpre_len)).trans_lt
          (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))
      have hsize : state.size ≤ (encList encRat row).length + 1 := Nat.size_le.mpr hlt
      simpa only [encNat_apply, Nat.size_eq_bits_len] using hsize
  exact hbase.comp hr

attribute [local irreducible] rowDenomProd

@[local fun_prop]
private theorem ratSum_poly {α : Type} {encIn : α ↪ List Bool} {l : α → List ℚ}
    (hl : ComputableInPolyTime l encIn (encList encRat)) :
    ComputableInPolyTime (fun a => ratSum (l a)) encIn encRat := by
  have hbase : ComputableInPolyTime ratSum (encList encRat) encRat := by
    unfold ratSum
    refine rat_divInt' (intBin_sum.comp (mapWithInput id' ?_)) (by fun_prop)
    exact intBin_mul' (by fun_prop) (intBin_ofNat_poly (binary_div' (by fun_prop) (by fun_prop)))
  exact hbase.comp hl

attribute [local irreducible] ratSum

@[local fun_prop]
private theorem ratEval_poly {α : Type} {encIn : α ↪ List Bool}
    {d : α → ℕ} {pl : α → List ℚ × ℚ} {p : α → List ℚ}
    (hd : ComputableInPolyTime d encIn encUnary)
    (hpl : ComputableInPolyTime pl encIn (encPair (encList encRat) encRat))
    (hp : ComputableInPolyTime p encIn (encList encRat)) :
    ComputableInPolyTime (fun a => ratEval (d a) (pl a) (p a)) encIn encRat := by
  have hbase : ComputableInPolyTime
      (fun x : (ℕ × (List ℚ × ℚ)) × List ℚ => ratEval x.1.1 x.1.2 x.2)
      (encPair (encPair encUnary (encPair (encList encRat) encRat)) (encList encRat)) encRat := by
    unfold ratEval
    exact rat_add' (ratSum_poly (mapWithInput (unary_range' (by fun_prop))
      (rat_mul' (by fun_prop) (by fun_prop)))) (by fun_prop)
  exact hbase.comp ((hd.prod hpl).prod hp)

attribute [local irreducible] ratEval

@[local fun_prop]
private theorem clearRatIneq_poly {α : Type} {encIn : α ↪ List Bool}
    {row : α → List ℚ} {rhs : α → ℚ}
    (hrow : ComputableInPolyTime row encIn (encList encRat))
    (hrhs : ComputableInPolyTime rhs encIn encRat) :
    ComputableInPolyTime (fun a => clearRatIneq (row a) (rhs a)) encIn encLinearInequality := by
  have hbase : ComputableInPolyTime (fun p : List ℚ × ℚ => clearRatIneq p.1 p.2)
      (encPair (encList encRat) encRat) encLinearInequality := by
    unfold clearRatIneq
    have hd : ComputableInPolyTime (fun p : List ℚ × ℚ => rowDenomProd (p.2 :: p.1))
        (encPair (encList encRat) encRat) encNat :=
      rowDenomProd_poly ((cons encRat).comp
        ((snd (encList encRat) encRat).prod (fst (encList encRat) encRat)))
    have hcoeffs : ComputableInPolyTime
        (fun p : List ℚ × ℚ =>
          p.1.map fun q => q.num * Int.ofNat (rowDenomProd (p.2 :: p.1) / q.den))
        (encPair (encList encRat) encRat) (encList encIntBin) :=
      mapWithInput (fst (encList encRat) encRat)
        (intBin_mul' (by fun_prop)
          (intBin_ofNat_poly (binary_div'
            (hd.comp (fst (encPair (encList encRat) encRat) encRat)) (by fun_prop))))
    have hbnd : ComputableInPolyTime
        (fun p : List ℚ × ℚ => p.2.num * Int.ofNat (rowDenomProd (p.2 :: p.1) / p.2.den))
        (encPair (encList encRat) encRat) encIntBin :=
      intBin_mul' (by fun_prop) (intBin_ofNat_poly (binary_div' hd (by fun_prop)))
    exact encLinearInequality_mk_polyTime hcoeffs hbnd
  exact hbase.comp (hrow.prod hrhs)

attribute [local irreducible] clearRatIneq

@[local fun_prop]
private theorem clearRatEq_poly {α : Type} {encIn : α ↪ List Bool}
    {row : α → List ℚ} {rhs : α → ℚ}
    (hrow : ComputableInPolyTime row encIn (encList encRat))
    (hrhs : ComputableInPolyTime rhs encIn encRat) :
    ComputableInPolyTime (fun a => clearRatEq (row a) (rhs a)) encIn LPFeasibility.encSystem := by
  have hbase : ComputableInPolyTime (fun p : List ℚ × ℚ => clearRatEq p.1 p.2)
      (encPair (encList encRat) encRat) LPFeasibility.encSystem := by
    unfold clearRatEq
    have h1 : ComputableInPolyTime (fun p : List ℚ × ℚ => clearRatIneq p.1 p.2)
        (encPair (encList encRat) encRat) encLinearInequality :=
      clearRatIneq_poly (fst (encList encRat) encRat) (snd (encList encRat) encRat)
    have hneg : ComputableInPolyTime
        (fun p : List ℚ × ℚ =>
          let ineq := clearRatIneq p.1 p.2
          LinearInequality.mk (ineq.coeffs.map (- ·)) (-ineq.bound))
        (encPair (encList encRat) encRat) encLinearInequality :=
      encLinearInequality_mk_polyTime
        (mapWithInput (encLinearInequality_coeffs_polyTime h1) (by fun_prop))
        (intBin_neg_poly2 (encLinearInequality_bound_polyTime h1))
    exact (cons encLinearInequality).comp
      (h1.prod ((cons encLinearInequality).comp (hneg.prod (const []))))
  exact hbase.comp (hrow.prod hrhs)

attribute [local irreducible] clearRatEq

private theorem ratBits_le_length_encRat (q : ℚ) : ratBits q ≤ (encRat q).length := by
  simp only [ratBits, length_encRat]; omega

private theorem ratListMaxBits_le_length (l : List ℚ) :
    ratListMaxBits l ≤ (encList encRat l).length := by
  have hfold : ∀ (xs : List ℚ) (init : ℕ),
      (∀ q ∈ xs, ratBits q ≤ (encList encRat l).length) →
      init ≤ (encList encRat l).length →
      xs.foldl (fun acc q => max acc (ratBits q)) init ≤ (encList encRat l).length := by
    intro xs; induction xs with
    | nil => intro init _ hi; exact hi
    | cons q qs ih =>
      intro init hqs hi
      exact ih (max init (ratBits q)) (fun r hr => hqs r (List.mem_cons_of_mem _ hr))
        (max_le hi (hqs q List.mem_cons_self))
  exact hfold l 0 (fun q hq => (ratBits_le_length_encRat q).trans
    (length_le_encList_of_mem _ hq)) (Nat.zero_le _)

@[local fun_prop]
private theorem ratBits_poly {α : Type} {encIn : α ↪ List Bool} {q : α → ℚ}
    (hq : ComputableInPolyTime q encIn encRat) :
    ComputableInPolyTime (fun a => ratBits (q a)) encIn encUnary := by
  unfold ratBits
  exact unary_max_poly2 (binary_size_poly (intBin_natAbs.comp (rat_num.comp hq)))
    (binary_size_poly (rat_den.comp hq))

@[local fun_prop]
private theorem ratListMaxBits_poly {α : Type} {encIn : α ↪ List Bool} {l : α → List ℚ}
    (hl : ComputableInPolyTime l encIn (encList encRat)) :
    ComputableInPolyTime (fun a => ratListMaxBits (l a)) encIn encUnary := by
  have hbase : ComputableInPolyTime ratListMaxBits (encList encRat) encUnary := by
    unfold ratListMaxBits
    refine (foldl_spec (encA := encRat) (encB := encUnary)
      (list := fun l => l) (init := fun _ => 0) (step := fun acc q => max acc (ratBits q))
      id' (const 0) (by fun_prop)
      (fun l _ acc => acc ≤ (encList encRat l).length) (fun _ => Nat.zero_le _)
      (fun l _ state value hpre hinv => max_le hinv
        ((ratBits_le_length_encRat value).trans
          (length_le_encList_of_mem _ (hpre.subset (by simp)))))
      (size := fun l => (encList encRat l).length) PolyBounded.self
      (fun _ _ state _ hinv => by simpa only [encUnary_apply, List.length_replicate] using hinv)).1
  exact hbase.comp hl

@[local fun_prop]
private theorem inputMaxBits_poly :
    ComputableInPolyTime inputMaxBits encSVMInput encUnary := by
  unfold inputMaxBits
  have hbH : ComputableInPolyTime
      (fun I : HilbertSVMInput => I.hyperplanes.foldl
        (fun acc pl => max acc (max (ratListMaxBits pl.1) (ratBits pl.2))) 1)
      encSVMInput encUnary := by
    refine (foldl_spec (encA := encPair (encList encRat) encRat) (encB := encUnary)
      (list := fun I : HilbertSVMInput => I.hyperplanes) (init := fun _ => 1)
      (step := fun acc pl => max acc (max (ratListMaxBits pl.1) (ratBits pl.2)))
      (by fun_prop) (const 1) (by fun_prop)
      (fun I _ acc => acc ≤ (encSVMInput I).length + 1) (fun _ => by omega)
      (fun I _ state pl hpre hinv => by
        have hmem : pl ∈ I.hyperplanes := hpre.subset (by simp)
        have hpl : (encPair (encList encRat) encRat pl).length ≤ (encSVMInput I).length :=
          (length_le_encList_of_mem _ hmem).trans (encSVMInput_hyperplanes_length_le I)
        have h1 : ratListMaxBits pl.1 ≤ (encSVMInput I).length + 1 := by
          have := ratListMaxBits_le_length pl.1
          rw [length_encPair] at hpl; omega
        have h2 : ratBits pl.2 ≤ (encSVMInput I).length + 1 := by
          have := ratBits_le_length_encRat pl.2
          rw [length_encPair] at hpl; omega
        exact max_le hinv (max_le h1 h2))
      (size := fun I => (encSVMInput I).length + 1) (PolyBounded.self.add (.const 1))
      (fun _ _ state _ hinv => by simpa only [encUnary_apply, List.length_replicate] using hinv)).1
  have hbP : ComputableInPolyTime
      (fun I : HilbertSVMInput => I.posPoints.foldl (fun acc p => max acc (ratListMaxBits p)) 1)
      encSVMInput encUnary := by
    refine (foldl_spec (encA := encList encRat) (encB := encUnary)
      (list := fun I : HilbertSVMInput => I.posPoints) (init := fun _ => 1)
      (step := fun acc p => max acc (ratListMaxBits p))
      (by fun_prop) (const 1) (by fun_prop)
      (fun I _ acc => acc ≤ (encSVMInput I).length + 1) (fun _ => by omega)
      (fun I _ state p hpre hinv => by
        have hmem : p ∈ I.posPoints := hpre.subset (by simp)
        have hp : (encList encRat p).length ≤ (encSVMInput I).length :=
          (length_le_encList_of_mem _ hmem).trans (encSVMInput_posPoints_length_le I)
        have h1 := ratListMaxBits_le_length p
        exact max_le hinv (by omega))
      (size := fun I => (encSVMInput I).length + 1) (PolyBounded.self.add (.const 1))
      (fun _ _ state _ hinv => by simpa only [encUnary_apply, List.length_replicate] using hinv)).1
  have hbN : ComputableInPolyTime
      (fun I : HilbertSVMInput => I.negPoints.foldl (fun acc p => max acc (ratListMaxBits p)) 1)
      encSVMInput encUnary := by
    refine (foldl_spec (encA := encList encRat) (encB := encUnary)
      (list := fun I : HilbertSVMInput => I.negPoints) (init := fun _ => 1)
      (step := fun acc p => max acc (ratListMaxBits p))
      (by fun_prop) (const 1) (by fun_prop)
      (fun I _ acc => acc ≤ (encSVMInput I).length + 1) (fun _ => by omega)
      (fun I _ state p hpre hinv => by
        have hmem : p ∈ I.negPoints := hpre.subset (by simp)
        have hp : (encList encRat p).length ≤ (encSVMInput I).length :=
          (length_le_encList_of_mem _ hmem).trans (encSVMInput_negPoints_length_le I)
        have h1 := ratListMaxBits_le_length p
        exact max_le hinv (by omega))
      (size := fun I => (encSVMInput I).length + 1) (PolyBounded.self.add (.const 1))
      (fun _ _ state _ hinv => by simpa only [encUnary_apply, List.length_replicate] using hinv)).1
  exact unary_max_poly2 hbH (unary_max_poly2 hbP hbN)

@[local fun_prop]
private theorem gridPrec_poly : ComputableInPolyTime gridPrec encSVMInput encUnary := by
  unfold gridPrec; fun_prop

@[local fun_prop]
private theorem gridK_poly : ComputableInPolyTime gridK encSVMInput encUnary := by
  unfold gridK; fun_prop

@[local fun_prop]
private theorem gridSteps_poly : ComputableInPolyTime gridSteps encSVMInput encUnary := by
  have hKsize : ComputableInPolyTime (fun I => (gridK I).size) encSVMInput encUnary :=
    binary_size_poly (unary_to_binary.comp gridK_poly)
  unfold gridSteps
  exact unary_add' (unary_add' hKsize gridPrec_poly) (const 2)

@[local fun_prop]
private theorem gridRho_poly :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => gridRho p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encNat) encRat := by
  unfold gridRho
  have hP : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 2 ^ p.1.2)
      (encPair (encPair encUnary encUnary) encNat) encNat := by fun_prop
  have hq : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => min p.1.1 (p.2 / 2 ^ p.1.2))
      (encPair (encPair encUnary encUnary) encNat) encUnary :=
    binary_min_unary' (by fun_prop) (binary_div' (by fun_prop) hP)
  have hrem : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2 % 2 ^ p.1.2)
      (encPair (encPair encUnary encUnary) encNat) encNat :=
    binary_mod' (by fun_prop) hP
  exact rat_div'
    (rat_mul' (rat_natCast_poly (binary_add' hP hrem))
      (rat_natCast_poly (binary_two_pow_poly2 hq)))
    (rat_natCast_poly hP)

@[local fun_prop]
private theorem unitIntVec_poly2 {α : Type} {encIn : α ↪ List Bool}
    {n j : α → ℕ} {s : α → ℤ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary)
    (hs : ComputableInPolyTime s encIn encIntBin) :
    ComputableInPolyTime (fun a => unitIntVec (n a) (j a) (s a)) encIn (encList encIntBin) := by
  have hbase : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℤ => unitIntVec p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encIntBin) (encList encIntBin) := by
    have hrew : (fun p : (ℕ × ℕ) × ℤ => unitIntVec p.1.1 p.1.2 p.2) =
        fun p => (List.range p.1.1).map fun k => if (k == p.1.2) then p.2 else 0 := by
      funext p; exact unitIntVec_eq_map_beq p.1.1 p.1.2 p.2
    rw [hrew]
    exact mapWithInput (unary_range' (by fun_prop))
      ((unary_beq (by fun_prop) (by fun_prop)).ite (by fun_prop) (const 0))
  exact hbase.comp ((hn.prod hj).prod hs)

@[local fun_prop]
private theorem buildHilbertLP_poly :
    ComputableInPolyTime (fun p : HilbertSVMInput × ℚ => buildHilbertLP p.1 p.2)
      (encPair encSVMInput encRat) LPFeasibility.encSystem := by
  unfold buildHilbertLP
  have hnorm : ComputableInPolyTime
      (fun p : HilbertSVMInput × ℚ =>
        clearRatEq ((List.range p.1.dim).map fun t =>
          (p.1.posPoints.getD 0 []).getD t 0 - (p.1.negPoints.getD 0 []).getD t 0) 1)
      (encPair encSVMInput encRat) LPFeasibility.encSystem :=
    clearRatEq_poly (mapWithInput (unary_range' (by fun_prop))
      (rat_sub' (by fun_prop) (by fun_prop))) (const 1)
  have hnonneg : ComputableInPolyTime
      (fun p : HilbertSVMInput × ℚ =>
        let m := p.1.hyperplanes.length
        let nP := p.1.posPoints.length
        let nN := p.1.negPoints.length
        (List.range ((nP + nN) * (m * m))).map fun idx =>
          LinearInequality.mk
            (unitIntVec (p.1.dim + 1 + (nP + nN) * (m * m)) (p.1.dim + 1 + idx) (-1)) 0)
      (encPair encSVMInput encRat) LPFeasibility.encSystem :=
    mapWithInput (unary_range' (by fun_prop))
      (encLinearInequality_mk_polyTime
        (unitIntVec_poly2 (by fun_prop) (by fun_prop) (const (-1))) (const 0))
  have hside (sgn : ℚ) (useNeg : Bool) : ComputableInPolyTime
      (fun p : HilbertSVMInput × ℚ =>
        let d := p.1.dim
        let m := p.1.hyperplanes.length
        let nP := p.1.posPoints.length
        let nN := p.1.negPoints.length
        let M2 := m * m
        let pts := if useNeg then p.1.negPoints else p.1.posPoints
        let cnt := if useNeg then nN else nP
        ((List.range cnt).map fun i =>
          let pt := pts.getD i []
          let evals := (List.range m).map fun j => ratEval d (p.1.hyperplanes.getD j ([], 0)) pt
          let padLen := (if useNeg then nP + i else i) * M2
          let padLeft := (List.range padLen).map (fun _ => (0 : ℚ))
          let normalEqs := ((List.range d).map fun t =>
            let wPart := (List.range d).map fun col => if col == t then sgn else 0
            let yBlock := ((List.range m).map fun j =>
              (List.range m).map fun k =>
                if j == k then (0 : ℚ)
                else p.2 * evals.getD k 0 * (p.1.hyperplanes.getD j ([], 0)).1.getD t 0 -
                     evals.getD j 0 * (p.1.hyperplanes.getD k ([], 0)).1.getD t 0).flatten
            clearRatEq (wPart ++ (0 : ℚ) :: (padLeft ++ yBlock)) 0).flatten
          let offsetIneq :=
            let wPart := (List.range d).map (fun _ => (0 : ℚ))
            let yBlock := ((List.range m).map fun j =>
              (List.range m).map fun k =>
                if j == k then (0 : ℚ)
                else p.2 * evals.getD k 0 * (p.1.hyperplanes.getD j ([], 0)).2 -
                     evals.getD j 0 * (p.1.hyperplanes.getD k ([], 0)).2).flatten
            clearRatIneq (wPart ++ sgn :: (padLeft ++ yBlock)) 0
          offsetIneq :: normalEqs).flatten)
      (encPair encSVMInput encRat) LPFeasibility.encSystem := by
    refine (flatten encLinearInequality).comp
      (mapWithInput (unary_range' (by cases useNeg <;> fun_prop)) ?_)
    have hevals : ComputableInPolyTime
        (fun x : (HilbertSVMInput × ℚ) × ℕ =>
          let pt := (if useNeg then x.1.1.negPoints else x.1.1.posPoints).getD x.2 []
          (List.range x.1.1.hyperplanes.length).map fun j =>
            ratEval x.1.1.dim (x.1.1.hyperplanes.getD j ([], 0)) pt)
        (encPair (encPair encSVMInput encRat) encUnary) (encList encRat) :=
      mapWithInput (unary_range' (by fun_prop))
        (ratEval_poly (by fun_prop) (by fun_prop) (by cases useNeg <;> fun_prop))
    have hpad : ComputableInPolyTime
        (fun x : (HilbertSVMInput × ℚ) × ℕ =>
          (List.range ((if useNeg then x.1.1.posPoints.length + x.2 else x.2) *
            (x.1.1.hyperplanes.length * x.1.1.hyperplanes.length))).map (fun _ => (0 : ℚ)))
        (encPair (encPair encSVMInput encRat) encUnary) (encList encRat) :=
      mapWithInput (unary_range' (by cases useNeg <;> fun_prop)) (const 0)
    have hnormEqs : ComputableInPolyTime
        (fun x : (HilbertSVMInput × ℚ) × ℕ =>
          let pt := (if useNeg then x.1.1.negPoints else x.1.1.posPoints).getD x.2 []
          let evals := (List.range x.1.1.hyperplanes.length).map fun j =>
            ratEval x.1.1.dim (x.1.1.hyperplanes.getD j ([], 0)) pt
          let padLeft := (List.range ((if useNeg then x.1.1.posPoints.length + x.2 else x.2) *
            (x.1.1.hyperplanes.length * x.1.1.hyperplanes.length))).map (fun _ => (0 : ℚ))
          ((List.range x.1.1.dim).map fun t =>
            let wPart := (List.range x.1.1.dim).map fun col => if col == t then sgn else 0
            let yBlock := ((List.range x.1.1.hyperplanes.length).map fun j =>
              (List.range x.1.1.hyperplanes.length).map fun k =>
                if j == k then (0 : ℚ)
                else x.1.2 * evals.getD k 0 * (x.1.1.hyperplanes.getD j ([], 0)).1.getD t 0 -
                     evals.getD j 0 * (x.1.1.hyperplanes.getD k ([], 0)).1.getD t 0).flatten
            clearRatEq (wPart ++ (0 : ℚ) :: (padLeft ++ yBlock)) 0).flatten)
        (encPair (encPair encSVMInput encRat) encUnary) LPFeasibility.encSystem := by
      refine (flatten encLinearInequality).comp (mapWithInput (unary_range' (by fun_prop)) ?_)
      set encX := encPair (encPair encSVMInput encRat) encUnary
      set encY := encPair encX encUnary
      set encZ := encPair (encPair encY encUnary) encUnary
      have hwPart : ComputableInPolyTime
          (fun y : ((HilbertSVMInput × ℚ) × ℕ) × ℕ =>
            (List.range y.1.1.1.dim).map fun col => if col == y.2 then sgn else 0)
          encY (encList encRat) :=
        mapWithInput (unary_range' (by fun_prop))
          ((unary_beq (by fun_prop) (by fun_prop)).ite (const sgn) (const 0))
      have hyBlock : ComputableInPolyTime
          (fun y : ((HilbertSVMInput × ℚ) × ℕ) × ℕ =>
            let pt := (if useNeg then y.1.1.1.negPoints else y.1.1.1.posPoints).getD y.1.2 []
            let evals := (List.range y.1.1.1.hyperplanes.length).map fun j =>
              ratEval y.1.1.1.dim (y.1.1.1.hyperplanes.getD j ([], 0)) pt
            ((List.range y.1.1.1.hyperplanes.length).map fun j =>
              (List.range y.1.1.1.hyperplanes.length).map fun k =>
                if j == k then (0 : ℚ)
                else y.1.1.2 * evals.getD k 0 * (y.1.1.1.hyperplanes.getD j ([], 0)).1.getD y.2 0 -
                     evals.getD j 0 * (y.1.1.1.hyperplanes.getD k ([], 0)).1.getD y.2 0).flatten)
          encY (encList encRat) := by
        refine (flatten encRat).comp (mapWithInput (unary_range' (by fun_prop))
          (mapWithInput (unary_range' (by fun_prop)) ?_))
        have hev_k : ComputableInPolyTime
            (fun z : ((((HilbertSVMInput × ℚ) × ℕ) × ℕ) × ℕ) × ℕ =>
              let pts := if useNeg then z.1.1.1.1.1.negPoints else z.1.1.1.1.1.posPoints
              let pt := pts.getD z.1.1.1.2 []
              ((List.range z.1.1.1.1.1.hyperplanes.length).map fun j =>
                ratEval z.1.1.1.1.1.dim (z.1.1.1.1.1.hyperplanes.getD j ([], 0)) pt).getD z.2 0)
            encZ encRat :=
          listGetDWithInput (hevals.comp ((fst encX encUnary).comp
            ((fst encY encUnary).comp (fst (encPair encY encUnary) encUnary))))
            (snd (encPair encY encUnary) encUnary) 0
        have hev_j : ComputableInPolyTime
            (fun z : ((((HilbertSVMInput × ℚ) × ℕ) × ℕ) × ℕ) × ℕ =>
              let pts := if useNeg then z.1.1.1.1.1.negPoints else z.1.1.1.1.1.posPoints
              let pt := pts.getD z.1.1.1.2 []
              ((List.range z.1.1.1.1.1.hyperplanes.length).map fun j =>
                ratEval z.1.1.1.1.1.dim (z.1.1.1.1.1.hyperplanes.getD j ([], 0)) pt).getD z.1.2 0)
            encZ encRat :=
          listGetDWithInput (hevals.comp ((fst encX encUnary).comp
            ((fst encY encUnary).comp (fst (encPair encY encUnary) encUnary))))
            ((snd encY encUnary).comp (fst (encPair encY encUnary) encUnary)) 0
        exact (unary_beq (by fun_prop) (by fun_prop)).ite (const 0)
          (rat_sub' (rat_mul' (rat_mul' (by fun_prop) hev_k) (by fun_prop))
            (rat_mul' hev_j (by fun_prop)))
      exact clearRatEq_poly ((listAppend encRat).comp (hwPart.prod ((cons encRat).comp
        ((const 0).prod ((listAppend encRat).comp
          ((hpad.comp (fst encX encUnary)).prod hyBlock)))))) (const 0)
    have hoff : ComputableInPolyTime
        (fun x : (HilbertSVMInput × ℚ) × ℕ =>
          let pt := (if useNeg then x.1.1.negPoints else x.1.1.posPoints).getD x.2 []
          let evals := (List.range x.1.1.hyperplanes.length).map fun j =>
            ratEval x.1.1.dim (x.1.1.hyperplanes.getD j ([], 0)) pt
          let padLeft := (List.range ((if useNeg then x.1.1.posPoints.length + x.2 else x.2) *
            (x.1.1.hyperplanes.length * x.1.1.hyperplanes.length))).map (fun _ => (0 : ℚ))
          let wPart := (List.range x.1.1.dim).map (fun _ => (0 : ℚ))
          let yBlock := ((List.range x.1.1.hyperplanes.length).map fun j =>
            (List.range x.1.1.hyperplanes.length).map fun k =>
              if j == k then (0 : ℚ)
              else x.1.2 * evals.getD k 0 * (x.1.1.hyperplanes.getD j ([], 0)).2 -
                   evals.getD j 0 * (x.1.1.hyperplanes.getD k ([], 0)).2).flatten
          clearRatIneq (wPart ++ sgn :: (padLeft ++ yBlock)) 0)
        (encPair (encPair encSVMInput encRat) encUnary) encLinearInequality := by
      set encX := encPair (encPair encSVMInput encRat) encUnary
      have hwPart : ComputableInPolyTime
          (fun x : (HilbertSVMInput × ℚ) × ℕ => (List.range x.1.1.dim).map (fun _ => (0 : ℚ)))
          encX (encList encRat) := mapWithInput (unary_range' (by fun_prop)) (const 0)
      have hyBlock : ComputableInPolyTime
          (fun x : (HilbertSVMInput × ℚ) × ℕ =>
            let pt := (if useNeg then x.1.1.negPoints else x.1.1.posPoints).getD x.2 []
            let evals := (List.range x.1.1.hyperplanes.length).map fun j =>
              ratEval x.1.1.dim (x.1.1.hyperplanes.getD j ([], 0)) pt
            ((List.range x.1.1.hyperplanes.length).map fun j =>
              (List.range x.1.1.hyperplanes.length).map fun k =>
                if j == k then (0 : ℚ)
                else x.1.2 * evals.getD k 0 * (x.1.1.hyperplanes.getD j ([], 0)).2 -
                     evals.getD j 0 * (x.1.1.hyperplanes.getD k ([], 0)).2).flatten)
          encX (encList encRat) := by
        refine (flatten encRat).comp (mapWithInput (unary_range' (by fun_prop))
          (mapWithInput (unary_range' (by fun_prop)) ?_))
        have hev_k := listGetDWithInput
          (hevals.comp ((fst encX encUnary).comp (fst (encPair encX encUnary) encUnary)))
          (snd (encPair encX encUnary) encUnary) 0
        have hev_j := listGetDWithInput
          (hevals.comp ((fst encX encUnary).comp (fst (encPair encX encUnary) encUnary)))
          ((snd encX encUnary).comp (fst (encPair encX encUnary) encUnary)) 0
        exact (unary_beq (by fun_prop) (by fun_prop)).ite (const 0)
          (rat_sub' (rat_mul' (rat_mul' (by fun_prop) hev_k) (by fun_prop))
            (rat_mul' hev_j (by fun_prop)))
      exact clearRatIneq_poly ((listAppend encRat).comp (hwPart.prod ((cons encRat).comp
        ((const sgn).prod ((listAppend encRat).comp (hpad.prod hyBlock)))))) (const 0)
    exact (cons encLinearInequality).comp (hoff.prod hnormEqs)
  have hpos := hside (-1) false
  have hneg := hside 1 true
  simp only [Bool.false_eq_true, ↓reduceIte] at hpos hneg
  exact (listAppend encLinearInequality).comp
    (((listAppend encLinearInequality).comp
      (((listAppend encLinearInequality).comp (hnorm.prod hnonneg)).prod hpos)).prod hneg)

@[local fun_prop]
private theorem buildFunkLP_poly :
    ComputableInPolyTime (fun p : HilbertSVMInput × ℚ => buildFunkLP p.1 p.2)
      (encPair encSVMInput encRat) LPFeasibility.encSystem := by
  unfold buildFunkLP
  have hnorm : ComputableInPolyTime
      (fun p : HilbertSVMInput × ℚ =>
        clearRatEq ((List.range p.1.dim).map fun t =>
          (p.1.posPoints.getD 0 []).getD t 0 - (p.1.negPoints.getD 0 []).getD t 0) 1)
      (encPair encSVMInput encRat) LPFeasibility.encSystem :=
    clearRatEq_poly (mapWithInput (unary_range' (by fun_prop))
      (rat_sub' (by fun_prop) (by fun_prop))) (const 1)
  have hnonneg : ComputableInPolyTime
      (fun p : HilbertSVMInput × ℚ =>
        let m := p.1.hyperplanes.length
        let nP := p.1.posPoints.length
        let nN := p.1.negPoints.length
        (List.range ((nP + nN) * m)).map fun idx =>
          LinearInequality.mk
            (unitIntVec (p.1.dim + 1 + (nP + nN) * m) (p.1.dim + 1 + idx) (-1)) 0)
      (encPair encSVMInput encRat) LPFeasibility.encSystem :=
    mapWithInput (unary_range' (by fun_prop))
      (encLinearInequality_mk_polyTime
        (unitIntVec_poly2 (by fun_prop) (by fun_prop) (const (-1))) (const 0))
  have hside (sgn : ℚ) (useNeg : Bool) : ComputableInPolyTime
      (fun p : HilbertSVMInput × ℚ =>
        let d := p.1.dim
        let m := p.1.hyperplanes.length
        let nP := p.1.posPoints.length
        let nN := p.1.negPoints.length
        let pts := if useNeg then p.1.negPoints else p.1.posPoints
        let cnt := if useNeg then nN else nP
        ((List.range cnt).map fun i =>
          let pt := pts.getD i []
          let evals := (List.range m).map fun j => ratEval d (p.1.hyperplanes.getD j ([], 0)) pt
          let padLeft := (List.range ((if useNeg then nP + i else i) * m)).map (fun _ => (0 : ℚ))
          let normalEqs := ((List.range d).map fun t =>
            let wPart := (List.range d).map fun col => if col == t then sgn else 0
            let yBlock := (List.range m).map fun j =>
              p.2 * (p.1.hyperplanes.getD j ([], 0)).1.getD t 0
            clearRatEq (wPart ++ (0 : ℚ) :: (padLeft ++ yBlock)) 0).flatten
          let offsetIneq :=
            let wPart := (List.range d).map (fun _ => (0 : ℚ))
            let yBlock := (List.range m).map fun j =>
              p.2 * (p.1.hyperplanes.getD j ([], 0)).2 - evals.getD j 0
            clearRatIneq (wPart ++ sgn :: (padLeft ++ yBlock)) 0
          offsetIneq :: normalEqs).flatten)
      (encPair encSVMInput encRat) LPFeasibility.encSystem := by
    refine (flatten encLinearInequality).comp
      (mapWithInput (unary_range' (by cases useNeg <;> fun_prop)) ?_)
    have hevals : ComputableInPolyTime
        (fun x : (HilbertSVMInput × ℚ) × ℕ =>
          let pt := (if useNeg then x.1.1.negPoints else x.1.1.posPoints).getD x.2 []
          (List.range x.1.1.hyperplanes.length).map fun j =>
            ratEval x.1.1.dim (x.1.1.hyperplanes.getD j ([], 0)) pt)
        (encPair (encPair encSVMInput encRat) encUnary) (encList encRat) :=
      mapWithInput (unary_range' (by fun_prop))
        (ratEval_poly (by fun_prop) (by fun_prop) (by cases useNeg <;> fun_prop))
    have hpad : ComputableInPolyTime
        (fun x : (HilbertSVMInput × ℚ) × ℕ =>
          (List.range ((if useNeg then x.1.1.posPoints.length + x.2 else x.2) *
            x.1.1.hyperplanes.length)).map (fun _ => (0 : ℚ)))
        (encPair (encPair encSVMInput encRat) encUnary) (encList encRat) :=
      mapWithInput (unary_range' (by cases useNeg <;> fun_prop)) (const 0)
    have hnormEqs : ComputableInPolyTime
        (fun x : (HilbertSVMInput × ℚ) × ℕ =>
          let padLeft := (List.range ((if useNeg then x.1.1.posPoints.length + x.2 else x.2) *
            x.1.1.hyperplanes.length)).map (fun _ => (0 : ℚ))
          ((List.range x.1.1.dim).map fun t =>
            let wPart := (List.range x.1.1.dim).map fun col => if col == t then sgn else 0
            let yBlock := (List.range x.1.1.hyperplanes.length).map fun j =>
              x.1.2 * (x.1.1.hyperplanes.getD j ([], 0)).1.getD t 0
            clearRatEq (wPart ++ (0 : ℚ) :: (padLeft ++ yBlock)) 0).flatten)
        (encPair (encPair encSVMInput encRat) encUnary) LPFeasibility.encSystem := by
      refine (flatten encLinearInequality).comp (mapWithInput (unary_range' (by fun_prop)) ?_)
      set encX := encPair (encPair encSVMInput encRat) encUnary
      set encY := encPair encX encUnary
      have hwPart : ComputableInPolyTime
          (fun y : ((HilbertSVMInput × ℚ) × ℕ) × ℕ =>
            (List.range y.1.1.1.dim).map fun col => if col == y.2 then sgn else 0)
          encY (encList encRat) :=
        mapWithInput (unary_range' (by fun_prop))
          ((unary_beq (by fun_prop) (by fun_prop)).ite (const sgn) (const 0))
      have hyBlock : ComputableInPolyTime
          (fun y : ((HilbertSVMInput × ℚ) × ℕ) × ℕ =>
            (List.range y.1.1.1.hyperplanes.length).map fun j =>
              y.1.1.2 * (y.1.1.1.hyperplanes.getD j ([], 0)).1.getD y.2 0)
          encY (encList encRat) :=
        mapWithInput (unary_range' (by fun_prop)) (rat_mul' (by fun_prop) (by fun_prop))
      exact clearRatEq_poly ((listAppend encRat).comp (hwPart.prod ((cons encRat).comp
        ((const 0).prod ((listAppend encRat).comp
          ((hpad.comp (fst encX encUnary)).prod hyBlock)))))) (const 0)
    have hoff : ComputableInPolyTime
        (fun x : (HilbertSVMInput × ℚ) × ℕ =>
          let pt := (if useNeg then x.1.1.negPoints else x.1.1.posPoints).getD x.2 []
          let evals := (List.range x.1.1.hyperplanes.length).map fun j =>
            ratEval x.1.1.dim (x.1.1.hyperplanes.getD j ([], 0)) pt
          let padLeft := (List.range ((if useNeg then x.1.1.posPoints.length + x.2 else x.2) *
            x.1.1.hyperplanes.length)).map (fun _ => (0 : ℚ))
          let wPart := (List.range x.1.1.dim).map (fun _ => (0 : ℚ))
          let yBlock := (List.range x.1.1.hyperplanes.length).map fun j =>
            x.1.2 * (x.1.1.hyperplanes.getD j ([], 0)).2 - evals.getD j 0
          clearRatIneq (wPart ++ sgn :: (padLeft ++ yBlock)) 0)
        (encPair (encPair encSVMInput encRat) encUnary) encLinearInequality := by
      set encX := encPair (encPair encSVMInput encRat) encUnary
      have hwPart : ComputableInPolyTime
          (fun x : (HilbertSVMInput × ℚ) × ℕ => (List.range x.1.1.dim).map (fun _ => (0 : ℚ)))
          encX (encList encRat) := mapWithInput (unary_range' (by fun_prop)) (const 0)
      have hyBlock : ComputableInPolyTime
          (fun x : (HilbertSVMInput × ℚ) × ℕ =>
            let pt := (if useNeg then x.1.1.negPoints else x.1.1.posPoints).getD x.2 []
            let evals := (List.range x.1.1.hyperplanes.length).map fun j =>
              ratEval x.1.1.dim (x.1.1.hyperplanes.getD j ([], 0)) pt
            (List.range x.1.1.hyperplanes.length).map fun j =>
              x.1.2 * (x.1.1.hyperplanes.getD j ([], 0)).2 - evals.getD j 0)
          encX (encList encRat) :=
        mapWithInput (unary_range' (by fun_prop))
          (rat_sub' (rat_mul' (by fun_prop) (by fun_prop))
            (listGetDWithInput (hevals.comp (fst encX encUnary)) (snd encX encUnary) 0))
      exact clearRatIneq_poly ((listAppend encRat).comp (hwPart.prod ((cons encRat).comp
        ((const sgn).prod ((listAppend encRat).comp (hpad.prod hyBlock)))))) (const 0)
    exact (cons encLinearInequality).comp (hoff.prod hnormEqs)
  have hpos := hside (-1) false
  have hneg := hside 1 true
  simp only [Bool.false_eq_true, ↓reduceIte] at hpos hneg
  exact (listAppend encLinearInequality).comp
    (((listAppend encLinearInequality).comp
      (((listAppend encLinearInequality).comp (hnorm.prod hnonneg)).prod hpos)).prod hneg)

@[local fun_prop]
private theorem buildStrictSepLP_poly :
    ComputableInPolyTime buildStrictSepLP encSVMInput LPFeasibility.encSystem := by
  unfold buildStrictSepLP
  have hpos : ComputableInPolyTime
      (fun I : HilbertSVMInput => I.posPoints.map fun p =>
        clearRatIneq (((List.range I.dim).map fun t => -(p.getD t 0)) ++ [(-1 : ℚ)]) (-1))
      encSVMInput LPFeasibility.encSystem :=
    mapWithInput (by fun_prop)
      (clearRatIneq_poly ((listAppend encRat).comp
        ((mapWithInput (unary_range' (by fun_prop)) (rat_neg' (by fun_prop))).prod
          (const [(-1 : ℚ)]))) (const (-1)))
  have hneg : ComputableInPolyTime
      (fun I : HilbertSVMInput => I.negPoints.map fun q =>
        clearRatIneq (((List.range I.dim).map fun t => q.getD t 0) ++ [(1 : ℚ)]) (-1))
      encSVMInput LPFeasibility.encSystem :=
    mapWithInput (by fun_prop)
      (clearRatIneq_poly ((listAppend encRat).comp
        ((mapWithInput (unary_range' (by fun_prop)) (by fun_prop)).prod
          (const [(1 : ℚ)]))) (const (-1)))
  exact (listAppend encLinearInequality).comp (hpos.prod hneg)

@[local fun_prop]
private theorem extractHyperplane_poly :
    ComputableInPolyTime (fun p : ℕ × List ℚ => extractHyperplane p.1 p.2)
      (encPair encUnary (encList encRat)) encHyperplane := by
  unfold extractHyperplane
  exact (mapWithInput (unary_range' (by fun_prop)) (by fun_prop)).prod (by fun_prop)

private theorem bsearch_bounds {step : ℕ × ℕ → ℕ × ℕ} {hi0 : ℕ}
    (hstep : ∀ st, st.1 ≤ st.2 → st.2 ≤ hi0 → (step st).1 ≤ (step st).2 ∧ (step st).2 ≤ hi0) :
    ∀ i : ℕ, (step^[i] (0, hi0)).1 ≤ (step^[i] (0, hi0)).2 ∧ (step^[i] (0, hi0)).2 ≤ hi0 := by
  intro i
  induction i with
  | zero => exact ⟨Nat.zero_le _, le_rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact hstep _ ih.1 ih.2

attribute [local irreducible] gridPrec gridK gridSteps gridRho buildHilbertLP buildFunkLP
  buildStrictSepLP extractHyperplane

private def bsearchStep (buildLP : HilbertSVMInput → ℚ → List LinearInequality)
    (par : HilbertSVMInput × (ℕ × ℕ)) (st : ℕ × ℕ) : ℕ × ℕ :=
  if decide (st.2 ≤ st.1 + 1) then st
  else
    let mid := (st.1 + st.2) / 2
    if lpFeasible (buildLP par.1 (gridRho par.2.1 par.2.2 mid)) then (mid, st.2) else (st.1, mid)

private theorem bsearchStep_bounds (buildLP : HilbertSVMInput → ℚ → List LinearInequality)
    (par : HilbertSVMInput × (ℕ × ℕ)) {hi0 : ℕ} (st : ℕ × ℕ)
    (h1 : st.1 ≤ st.2) (h2 : st.2 ≤ hi0) :
    (bsearchStep buildLP par st).1 ≤ (bsearchStep buildLP par st).2 ∧
      (bsearchStep buildLP par st).2 ≤ hi0 := by
  dsimp only [bsearchStep]
  split_ifs <;> omega

private theorem bsearchStep_poly (buildLP : HilbertSVMInput → ℚ → List LinearInequality)
    (hbuild : ComputableInPolyTime (fun p : HilbertSVMInput × ℚ => buildLP p.1 p.2)
      (encPair encSVMInput encRat) LPFeasibility.encSystem) :
    ComputableInPolyTime
      (fun p : (HilbertSVMInput × (ℕ × ℕ)) × (ℕ × ℕ) => bsearchStep buildLP p.1 p.2)
      (encPair (encPair encSVMInput (encPair encUnary encUnary)) (encPair encNat encNat))
      (encPair encNat encNat) := by
  unfold bsearchStep
  set encPar := encPair encSVMInput (encPair encUnary encUnary)
  set encInt := encPair encNat encNat
  set encSt := encPair encPar encInt
  have hcond1 : ComputableInPolyTime
      (fun p : (HilbertSVMInput × (ℕ × ℕ)) × (ℕ × ℕ) => decide (p.2.2 ≤ p.2.1 + 1))
      encSt encBool := by
    have hlt : ComputableInPolyTime
        (fun p : (HilbertSVMInput × (ℕ × ℕ)) × (ℕ × ℕ) => decide (p.2.1 + 1 < p.2.2))
        encSt encBool :=
      binary_lt' (binary_add' (by fun_prop) (const 1)) (by fun_prop)
    refine (bool_not.comp hlt).of_enc_eq fun p => congrArg encBool ?_
    change decide (p.2.2 ≤ p.2.1 + 1) = !decide (p.2.1 + 1 < p.2.2)
    by_cases h : p.2.1 + 1 < p.2.2
    · simp [h, show ¬ p.2.2 ≤ p.2.1 + 1 by omega]
    · simp [h, show p.2.2 ≤ p.2.1 + 1 by omega]
  have hmid : ComputableInPolyTime
      (fun p : (HilbertSVMInput × (ℕ × ℕ)) × (ℕ × ℕ) => (p.2.1 + p.2.2) / 2) encSt encNat :=
    binary_div' (binary_add' (by fun_prop) (by fun_prop)) (const 2)
  have hKt : ComputableInPolyTime
      (fun p : (HilbertSVMInput × (ℕ × ℕ)) × (ℕ × ℕ) => p.1.2)
      encSt (encPair encUnary encUnary) :=
    (snd encSVMInput (encPair encUnary encUnary)).comp (fst encPar encInt)
  have hI : ComputableInPolyTime
      (fun p : (HilbertSVMInput × (ℕ × ℕ)) × (ℕ × ℕ) => p.1.1) encSt encSVMInput :=
    (fst encSVMInput (encPair encUnary encUnary)).comp (fst encPar encInt)
  have hrho : ComputableInPolyTime
      (fun p : (HilbertSVMInput × (ℕ × ℕ)) × (ℕ × ℕ) =>
        gridRho p.1.2.1 p.1.2.2 ((p.2.1 + p.2.2) / 2)) encSt encRat :=
    gridRho_poly.comp (hKt.prod hmid)
  have hfeas : ComputableInPolyTime
      (fun p : (HilbertSVMInput × (ℕ × ℕ)) × (ℕ × ℕ) =>
        lpFeasible (buildLP p.1.1 (gridRho p.1.2.1 p.1.2.2 ((p.2.1 + p.2.2) / 2))))
      encSt encBool :=
    computableInPolyTime_lpFeasible.comp (hbuild.comp (hI.prod hrho))
  have hlo1 : ComputableInPolyTime
      (fun p : (HilbertSVMInput × (ℕ × ℕ)) × (ℕ × ℕ) => p.2.1) encSt encNat := by fun_prop
  have hhi1 : ComputableInPolyTime
      (fun p : (HilbertSVMInput × (ℕ × ℕ)) × (ℕ × ℕ) => p.2.2) encSt encNat := by fun_prop
  exact hcond1.ite (snd encPar encInt) (hfeas.ite (hmid.prod hhi1) (hlo1.prod hmid))

private theorem svmAlg_eq_bsearch (buildLP : HilbertSVMInput → ℚ → List LinearInequality)
    (I : HilbertSVMInput) :
    (let K := gridK I
     let t := gridPrec I
     let steps := gridSteps I
     let hi0 := K * 2 ^ t
     let step := fun st : ℕ × ℕ =>
       if decide (st.2 ≤ st.1 + 1) then st
       else
         let mid := (st.1 + st.2) / 2
         if lpFeasible (buildLP I (gridRho K t mid)) then (mid, st.2) else (st.1, mid)
     let lo := (step^[steps] (0, hi0)).1
     let sys := if decide (lo = 0) then buildStrictSepLP I else buildLP I (gridRho K t lo)
     (lpSolve sys).map (extractHyperplane I.dim)) =
    (let lo := ((bsearchStep buildLP (I, (gridK I, gridPrec I)))^[gridSteps I]
       (0, gridK I * 2 ^ gridPrec I)).1
     let sys := if decide (lo = 0) then buildStrictSepLP I
       else buildLP I (gridRho (gridK I) (gridPrec I) lo)
     (lpSolve sys).map (extractHyperplane I.dim)) := rfl

attribute [local irreducible] bsearchStep

private theorem svmAlg_poly_aux (buildLP : HilbertSVMInput → ℚ → List LinearInequality)
    (hbuild : ComputableInPolyTime (fun p : HilbertSVMInput × ℚ => buildLP p.1 p.2)
      (encPair encSVMInput encRat) LPFeasibility.encSystem) :
    ComputableInPolyTime
      (fun I : HilbertSVMInput =>
        let K := gridK I
        let t := gridPrec I
        let steps := gridSteps I
        let hi0 := K * 2 ^ t
        let step := fun st : ℕ × ℕ =>
          if decide (st.2 ≤ st.1 + 1) then st
          else
            let mid := (st.1 + st.2) / 2
            if lpFeasible (buildLP I (gridRho K t mid)) then (mid, st.2) else (st.1, mid)
        let lo := (step^[steps] (0, hi0)).1
        let sys := if decide (lo = 0) then buildStrictSepLP I else buildLP I (gridRho K t lo)
        (lpSolve sys).map (extractHyperplane I.dim))
      encSVMInput (encOption encHyperplane) := by
  rw [funext (svmAlg_eq_bsearch buildLP)]
  set encPar := encPair encSVMInput (encPair encUnary encUnary)
  set encInt := encPair encNat encNat
  have hpar : ComputableInPolyTime (fun I : HilbertSVMInput => (I, (gridK I, gridPrec I)))
      encSVMInput encPar :=
    id'.prod (gridK_poly.prod gridPrec_poly)
  have hinit : ComputableInPolyTime (fun I : HilbertSVMInput => (0, gridK I * 2 ^ gridPrec I))
      encSVMInput encInt :=
    (const 0).prod
      (binary_mul' (unary_to_binary.comp gridK_poly) (binary_two_pow_poly2 gridPrec_poly))
  have hPB_K : PolyBounded (fun I => (encSVMInput I).length) gridK := gridK_poly.polyBounded
  have hPB_t : PolyBounded (fun I => (encSVMInput I).length) gridPrec := gridPrec_poly.polyBounded
  let B_st : HilbertSVMInput → ℕ := fun I => 3 * (gridK I + gridPrec I + 2) + 1
  have hPB_st : PolyBounded (fun I => (encSVMInput I).length) B_st :=
    ((PolyBounded.const 3).mul ((hPB_K.add hPB_t).add (.const 2))).add (.const 1)
  have hiter : ComputableInPolyTime
      (fun I : HilbertSVMInput =>
        (bsearchStep buildLP (I, (gridK I, gridPrec I)))^[gridSteps I]
          (0, gridK I * 2 ^ gridPrec I))
      encSVMInput encInt := by
    refine iterateWith (step := bsearchStep buildLP)
      hpar gridSteps_poly hinit (bsearchStep_poly buildLP hbuild) hPB_st (fun I i _ => ?_)
    have hbd := bsearch_bounds (step := bsearchStep buildLP (I, (gridK I, gridPrec I)))
      (hi0 := gridK I * 2 ^ gridPrec I)
      (fun st h1 h2 => bsearchStep_bounds buildLP _ st h1 h2) i
    have hlt_hi0 : gridK I * 2 ^ gridPrec I < 2 ^ (gridK I + gridPrec I + 2) := by
      have hK : gridK I < 2 ^ (gridK I) := Nat.lt_two_pow_self
      calc gridK I * 2 ^ gridPrec I < 2 ^ (gridK I) * 2 ^ gridPrec I :=
            Nat.mul_lt_mul_of_pos_right hK (Nat.two_pow_pos _)
        _ = 2 ^ (gridK I + gridPrec I) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (gridK I + gridPrec I + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hs1 : (encNat ((bsearchStep buildLP (I, (gridK I, gridPrec I)))^[i]
        (0, gridK I * 2 ^ gridPrec I)).1).length ≤ gridK I + gridPrec I + 2 := by
      simpa only [encNat_apply, Nat.size_eq_bits_len] using
        Nat.size_le.mpr ((hbd.1.trans hbd.2).trans_lt hlt_hi0)
    have hs2 : (encNat ((bsearchStep buildLP (I, (gridK I, gridPrec I)))^[i]
        (0, gridK I * 2 ^ gridPrec I)).2).length ≤ gridK I + gridPrec I + 2 := by
      simpa only [encNat_apply, Nat.size_eq_bits_len] using
        Nat.size_le.mpr (hbd.2.trans_lt hlt_hi0)
    simp only [encInt, length_encPair]
    dsimp only [B_st]
    omega
  have hlo : ComputableInPolyTime
      (fun I : HilbertSVMInput =>
        ((bsearchStep buildLP (I, (gridK I, gridPrec I)))^[gridSteps I]
          (0, gridK I * 2 ^ gridPrec I)).1)
      encSVMInput encNat := (fst encNat encNat).comp hiter
  have hlo0 : ComputableInPolyTime
      (fun I : HilbertSVMInput =>
        decide (((bsearchStep buildLP (I, (gridK I, gridPrec I)))^[gridSteps I]
          (0, gridK I * 2 ^ gridPrec I)).1 = 0))
      encSVMInput encBool := by
    have hbool : ∀ k : ℕ, (!(decide (0 < k))) = decide (k = 0) := fun k => by cases k <;> rfl
    exact (bool_not.comp (binary_pos.comp hlo)).of_enc_eq fun I => congrArg encBool (hbool _).symm
  have hsys : ComputableInPolyTime
      (fun I : HilbertSVMInput =>
        let lo := ((bsearchStep buildLP (I, (gridK I, gridPrec I)))^[gridSteps I]
          (0, gridK I * 2 ^ gridPrec I)).1
        if decide (lo = 0) then buildStrictSepLP I
        else buildLP I (gridRho (gridK I) (gridPrec I) lo))
      encSVMInput LPFeasibility.encSystem :=
    hlo0.ite buildStrictSepLP_poly
      (hbuild.comp (id'.prod (gridRho_poly.comp ((gridK_poly.prod gridPrec_poly).prod hlo))))
  have hsol : ComputableInPolyTime
      (fun I : HilbertSVMInput =>
        let lo := ((bsearchStep buildLP (I, (gridK I, gridPrec I)))^[gridSteps I]
          (0, gridK I * 2 ^ gridPrec I)).1
        lpSolve (if decide (lo = 0) then buildStrictSepLP I
          else buildLP I (gridRho (gridK I) (gridPrec I) lo)))
      encSVMInput (encOption (encList encRat)) :=
    computableInPolyTime_lpSolve.comp hsys
  have hdim : ComputableInPolyTime
      (fun p : HilbertSVMInput × List ℚ => p.1.dim)
      (encPair encSVMInput (encList encRat)) encUnary := by fun_prop
  have hbody : ComputableInPolyTime
      (fun p : HilbertSVMInput × List ℚ => some (extractHyperplane p.1.dim p.2))
      (encPair encSVMInput (encList encRat)) (encOption encHyperplane) :=
    (optionSome encHyperplane).comp
      (extractHyperplane_poly.comp (hdim.prod (snd encSVMInput (encList encRat))))
  refine (optionElimWithInput (body := fun I sol => some (extractHyperplane I.dim sol))
      hsol (const none) hbody).of_enc_eq ?_
  intro I
  dsimp only
  cases lpSolve _ <;> rfl

/-- **Polynomial-time computability of the Hilbert SVM algorithm (Theorem 1.1)**. -/
@[fun_prop]
theorem computableInPolyTime_hilbertSVMAlg :
    ComputableInPolyTime hilbertSVMAlg encSVMInput (encOption encHyperplane) :=
  svmAlg_poly_aux buildHilbertLP buildHilbertLP_poly

/-- **Polynomial-time computability of the Funk SVM algorithm (Remark 3.3)**. -/
@[fun_prop]
theorem computableInPolyTime_funkSVMAlg :
    ComputableInPolyTime funkSVMAlg encSVMInput (encOption encHyperplane) :=
  svmAlg_poly_aux buildFunkLP buildFunkLP_poly

end PolyTimeSVM

end Papers.arxiv_2601_13410
