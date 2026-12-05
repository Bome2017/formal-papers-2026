module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Omar Y. A. A. Taher,
   "Optimizing Proof-Search via Linearization for Gödel-Löb Logic with Tree-Hypersequents",
   arXiv:2606.03484, https://arxiv.org/abs/2606.03484, DOI:
   https://doi.org/10.4204/EPTCS.454.11. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Papers.arxiv_2606_03484.FormulaEncoding
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Fintype.Sum

/-!
# Depth-First Proof-Search Stack Machine and Polynomial-Time Step

This module implements the bit-level operations and explicit deterministic depth-first stack
machine (`dfProveInit`, `dfProveStep`) simulating `prove` over encoded modal formulas, together
with `Turing.FinTM2` polynomial-time computability (`Computability.ComputableInPolyTime`) of its
initial-state and single-step transition functions under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_03484.seqBits`, `Papers.arxiv_2606_03484.frameBits`: fixed-width line
  sequent and DFS stack-frame bit sizes.
- `Papers.arxiv_2606_03484.encodeUnary`, `Papers.arxiv_2606_03484.decodeUnary`: unary
  fixed-width label and rank encodings.
- `Papers.arxiv_2606_03484.dfProveInit`, `Papers.arxiv_2606_03484.dfProveStep`: initial-state
  and single-step transition functions of the depth-first proof-search stack machine.
- `Papers.arxiv_2606_03484.computableInPolyTime_dfProveInit`,
  `Papers.arxiv_2606_03484.computableInPolyTime_dfProveStep`: polynomial-time computability of
  `dfProveInit` and `dfProveStep`.

## Source correspondence

- `sec-proof-search.tex`:
  fixed-width matrix encoding and polynomial-time step transitions of the $\mathrm{PSPACE}$
  depth-first simulator for `prove`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_03484

open Computability

/-! ### 1. Fixed-Width Bit Layout, Unary Encoding, and Grid Indexing -/

/-- Total bits occupied by an encoded line sequent on `N` subformulas. -/
def seqBits (N : ℕ) : ℕ := N + 2 * ((N + 1) * N)

lemma seqBits_def (N : ℕ) : seqBits N = N + 2 * ((N + 1) * N) := by rfl

/-- Total bits occupied by a single DFS continuation stack frame on `N` subformulas. -/
def frameBits (N : ℕ) : ℕ := 1 + N + seqBits N

lemma frameBits_def (N : ℕ) : frameBits N = 1 + N + seqBits N := by rfl

/-- Unary `N`-bit encoding of `k ≤ N` as `k` `true` bits followed by `N - k` `false` bits. -/
def encodeUnary (N k : ℕ) : List Bool :=
  List.replicate k true ++ List.replicate (N - k) false

lemma encodeUnary_def (N k : ℕ) :
    encodeUnary N k = List.replicate k true ++ List.replicate (N - k) false := by rfl

theorem length_encodeUnary {N k : ℕ} (hk : k ≤ N) : (encodeUnary N k).length = N := by
  simp [encodeUnary]; omega

/-- Decodes a unary `N`-bit field starting at bit position `pos` in `bs`. -/
def decodeUnary (bs : List Bool) (pos N : ℕ) : ℕ :=
  ((List.range N).filter fun i ↦ bs.getD (pos + i) false).length

lemma decodeUnary_def (bs : List Bool) (pos N : ℕ) :
    decodeUnary bs pos N = ((List.range N).filter fun i ↦ bs.getD (pos + i) false).length := by rfl

theorem getD_append_slice (pre mid post : List Bool) {i : ℕ} (hi : i < mid.length) :
    (pre ++ mid ++ post).getD (pre.length + i) false = mid.getD i false := by
  rw [List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]

theorem slice_take_drop (pre mid post : List Bool) :
    (List.range mid.length).map (fun i ↦ (pre ++ mid ++ post).getD (pre.length + i) false) =
      mid := by
  refine List.ext_getElem (by simp) fun i _ hi₂ ↦ ?_
  rw [List.getElem_map, List.getElem_range, getD_append_slice pre mid post hi₂,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some]

theorem decodeUnary_encodeUnary {N k : ℕ} (hk : k ≤ N) (pre post : List Bool) :
    decodeUnary (pre ++ encodeUnary N k ++ post) pre.length N = k := by
  have hmid : ∀ i < N, (pre ++ encodeUnary N k ++ post).getD (pre.length + i) false =
      decide (i < k) := fun i hi ↦ by
    rw [getD_append_slice pre (encodeUnary N k) post (by rw [length_encodeUnary hk]; exact hi),
      List.getD_eq_getElem?_getD, encodeUnary]
    by_cases hik : i < k
    · rw [List.getElem?_append_left (by simp [hik]), List.getElem?_replicate,
        ite_eq_left_iff.mpr fun h ↦ (h hik).elim, Option.getD_some, decide_eq_true hik]
    · rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
        List.getElem?_replicate, ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim,
        Option.getD_some, decide_eq_false hik]
  rw [decodeUnary, List.filter_congr fun i hi ↦ hmid i (List.mem_range.mp hi)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have heq : ∀ m, (List.range (k + m)).filter (fun i ↦ decide (i < k)) = List.range k := fun m ↦ by
    induction m with
    | zero =>
      rw [Nat.add_zero]
      exact List.filter_eq_self.mpr fun i hi ↦ decide_eq_true (List.mem_range.mp hi)
    | succ m ih => rw [Nat.add_succ, List.range_succ, List.filter_append, ih]; simp
  rw [heq d, List.length_range]

/-! ### 2. Bit-Level Stack-Machine Primitives and Step Transition -/

/-- Reads the line length `k` of the encoded sequent at bit position `pos`. -/
def seqK (w s : List Bool) (pos : ℕ) : ℕ := decodeUnary s pos (numCanon w)

lemma seqK_def (w s : List Bool) (pos : ℕ) : seqK w s pos = decodeUnary s pos (numCanon w) := by rfl

/-- Reads the `(m, r)` antecedent membership bit of the encoded sequent at `pos`. -/
def seqAntBit (w s : List Bool) (pos m r : ℕ) : Bool :=
  let N := numCanon w; s.getD (pos + N + (m * N + r)) false

lemma seqAntBit_def (w s : List Bool) (pos m r : ℕ) :
    seqAntBit w s pos m r = s.getD (pos + numCanon w + (m * numCanon w + r)) false := by rfl

/-- Reads the `(m, r)` consequent membership bit of the encoded sequent at `pos`. -/
def seqConBit (w s : List Bool) (pos m r : ℕ) : Bool :=
  let N := numCanon w; s.getD (pos + N + (N + 1) * N + (m * N + r)) false

lemma seqConBit_def (w s : List Bool) (pos m r : ℕ) :
    seqConBit w s pos m r =
      s.getD (pos + numCanon w + (numCanon w + 1) * numCanon w + (m * numCanon w + r)) false := by
  rfl

/-- Bit-level check for `TreeSequent.IsInitial` on the encoded sequent at `pos`. -/
def isInitialAt (w s : List Bool) (pos : ℕ) : Bool :=
  let N := numCanon w
  (List.range ((seqK w s pos + 1) * N)).any fun idx ↦
    let m := idx / N; let r := idx % N
    let a := seqAntBit w s pos m r; let c := seqConBit w s pos m r
    ((isVarRank w r || isBoxRank w r) && a && c) || (isBotRank w r && a)

lemma isInitialAt_def (w s : List Bool) (pos : ℕ) :
    isInitialAt w s pos =
      (List.range ((seqK w s pos + 1) * numCanon w)).any fun idx ↦
        let m := idx / numCanon w; let r := idx % numCanon w
        let a := seqAntBit w s pos m r; let c := seqConBit w s pos m r
        ((isVarRank w r || isBoxRank w r) && a && c) || (isBotRank w r && a) := by rfl

/-- Bit-level predicate testing whether `(m, r)` is an active `impL` rule target. -/
def impLCandPred (w s : List Bool) (pos idx : ℕ) : Bool :=
  let N := numCanon w; let m := idx / N; let r := idx % N
  isImpRank w r && seqAntBit w s pos m r &&
    !(seqAntBit w s pos m (impRightRank w r)) && !(seqConBit w s pos m (impLeftRank w r))

lemma impLCandPred_def (w s : List Bool) (pos idx : ℕ) :
    impLCandPred w s pos idx =
      (let N := numCanon w; let m := idx / N; let r := idx % N
      isImpRank w r && seqAntBit w s pos m r &&
        !(seqAntBit w s pos m (impRightRank w r)) && !(seqConBit w s pos m (impLeftRank w r))) := by
  rfl

/-- Least index of an active `impL` rule target in the encoded sequent at `pos`. -/
def firstImpL (w s : List Bool) (pos : ℕ) : ℕ :=
  findFirst ((seqK w s pos + 1) * numCanon w) (impLCandPred w s pos)

lemma firstImpL_def (w s : List Bool) (pos : ℕ) :
    firstImpL w s pos =
      findFirst ((seqK w s pos + 1) * numCanon w) (impLCandPred w s pos) := by rfl

/-- Bit-level predicate testing whether `(m, r)` is an active `impR` rule target. -/
def impRCandPred (w s : List Bool) (pos idx : ℕ) : Bool :=
  let N := numCanon w; let m := idx / N; let r := idx % N
  isImpRank w r && seqConBit w s pos m r &&
    (!(seqAntBit w s pos m (impLeftRank w r)) || !(seqConBit w s pos m (impRightRank w r)))

lemma impRCandPred_def (w s : List Bool) (pos idx : ℕ) :
    impRCandPred w s pos idx =
      (let N := numCanon w; let m := idx / N; let r := idx % N
      isImpRank w r && seqConBit w s pos m r &&
        (!(seqAntBit w s pos m (impLeftRank w r)) ||
          !(seqConBit w s pos m (impRightRank w r)))) := by rfl

/-- Least index of an active `impR` rule target in the encoded sequent at `pos`. -/
def firstImpR (w s : List Bool) (pos : ℕ) : ℕ :=
  findFirst ((seqK w s pos + 1) * numCanon w) (impRCandPred w s pos)

lemma firstImpR_def (w s : List Bool) (pos : ℕ) :
    firstImpR w s pos =
      findFirst ((seqK w s pos + 1) * numCanon w) (impRCandPred w s pos) := by rfl

/-- Bit-level predicate testing whether `(m, r)` is an active `box4L` propagation target. -/
def box4LCandPred (w s : List Bool) (pos idx : ℕ) : Bool :=
  let N := numCanon w; let m := idx / N; let r := idx % N
  isBoxRank w r && seqAntBit w s pos m r &&
    (!(seqAntBit w s pos (m + 1) r) || !(seqAntBit w s pos (m + 1) (boxSubRank w r)))

lemma box4LCandPred_def (w s : List Bool) (pos idx : ℕ) :
    box4LCandPred w s pos idx =
      (let N := numCanon w; let m := idx / N; let r := idx % N
      isBoxRank w r && seqAntBit w s pos m r &&
        (!(seqAntBit w s pos (m + 1) r) || !(seqAntBit w s pos (m + 1) (boxSubRank w r)))) := by
  rfl

/-- Least index of an active `box4L` target in the encoded sequent at `pos`. -/
def firstBox4L (w s : List Bool) (pos : ℕ) : ℕ :=
  findFirst (seqK w s pos * numCanon w) (box4LCandPred w s pos)

lemma firstBox4L_def (w s : List Bool) (pos : ℕ) :
    firstBox4L w s pos = findFirst (seqK w s pos * numCanon w) (box4LCandPred w s pos) := by rfl

/-- Bit-level predicate testing whether rank `r ≥ nextR` is a box formula at the leaf. -/
def leafBoxPred (w s : List Bool) (pos nextR r : ℕ) : Bool :=
  decide (nextR ≤ r) && isBoxRank w r && seqConBit w s pos (seqK w s pos) r

lemma leafBoxPred_def (w s : List Bool) (pos nextR r : ℕ) :
    leafBoxPred w s pos nextR r =
      (decide (nextR ≤ r) && isBoxRank w r && seqConBit w s pos (seqK w s pos) r) := by rfl

/-- Least leaf box rank `≥ nextR` in the encoded sequent at `pos`. -/
def nextLeafBox (w s : List Bool) (pos nextR : ℕ) : ℕ :=
  findFirst (numCanon w) (leafBoxPred w s pos nextR)

lemma nextLeafBox_def (w s : List Bool) (pos nextR : ℕ) :
    nextLeafBox w s pos nextR = findFirst (numCanon w) (leafBoxPred w s pos nextR) := by rfl

/-- Extracts the `seqBits (numCanon w)`-bit sequent block at `pos` in `s`. -/
def seqSlice (w s : List Bool) (pos : ℕ) : List Bool :=
  (List.range (seqBits (numCanon w))).map fun i ↦ s.getD (pos + i) false

lemma seqSlice_def (w s : List Bool) (pos : ℕ) :
    seqSlice w s pos =
      (List.range (seqBits (numCanon w))).map fun i ↦ s.getD (pos + i) false := by rfl

/-- Sets antecedent bit `(m, r)` in an encoded sequent block `sq`. -/
def setSeqAntBit (w sq : List Bool) (m r : ℕ) : List Bool :=
  let N := numCanon w; sq.set (N + (m * N + r)) true

lemma setSeqAntBit_def (w sq : List Bool) (m r : ℕ) :
    setSeqAntBit w sq m r = sq.set (numCanon w + (m * numCanon w + r)) true := by rfl

/-- Sets consequent bit `(m, r)` in an encoded sequent block `sq`. -/
def setSeqConBit (w sq : List Bool) (m r : ℕ) : List Bool :=
  let N := numCanon w; sq.set (N + (N + 1) * N + (m * N + r)) true

lemma setSeqConBit_def (w sq : List Bool) (m r : ℕ) :
    setSeqConBit w sq m r =
      sq.set (numCanon w + (numCanon w + 1) * numCanon w + (m * numCanon w + r)) true := by rfl

/-- Appends a new leaf `k + 1` with `□ψ` in antecedent and `ψ` in consequent to `sq`. -/
def extendSeqBoxDB (w sq : List Bool) (k rBox : ℕ) : List Bool :=
  let N := numCanon w
  ((sq.set k true).set (N + ((k + 1) * N + rBox)) true).set
    (N + (N + 1) * N + ((k + 1) * N + boxSubRank w rBox)) true

lemma extendSeqBoxDB_def (w sq : List Bool) (k rBox : ℕ) :
    extendSeqBoxDB w sq k rBox =
      let N := numCanon w
      ((sq.set k true).set (N + ((k + 1) * N + rBox)) true).set
        (N + (N + 1) * N + ((k + 1) * N + boxSubRank w rBox)) true := by rfl

/-- Constructs a DFS stack continuation frame `(isOr, nextR, sq)`. -/
def mkFrame (N : ℕ) (isOr : Bool) (nextR : ℕ) (sq : List Bool) : List Bool :=
  isOr :: (encodeUnary N nextR ++ sq)

lemma mkFrame_def (N : ℕ) (isOr : Bool) (nextR : ℕ) (sq : List Bool) :
    mkFrame N isOr nextR sq = isOr :: (encodeUnary N nextR ++ sq) := by rfl

/-- Raw bitstring initial state for `dfProveInit`. -/
def dfProveInitRaw (w : List Bool) : List Bool :=
  let N := numCanon w; let z := List.replicate ((N + 1) * N) false
  [false, false] ++ (List.replicate N false ++ z ++ z.set 0 true)

lemma dfProveInitRaw_def (w : List Bool) :
    dfProveInitRaw w =
      let N := numCanon w; let z := List.replicate ((N + 1) * N) false
      [false, false] ++ (List.replicate N false ++ z ++ z.set 0 true) := by rfl

/-- Raw single-step DFS stack-machine transition on `(w, s)`. -/
def dfProveStepRaw (w s : List Bool) : List Bool :=
  let N := numCanon w; let S := seqBits N; let F := frameBits N
  let curSeq := seqSlice w s 2; let stk := s.drop (2 + S)
  if s.getD 0 false then
    if decide (stk.length < F) then [true, s.getD 1 false]
    else
      let fPos := 2 + S; let fSeq := seqSlice w s (fPos + 1 + N)
      let restStk := s.drop (2 + S + F)
      if !(s.getD fPos false) then
        if !(s.getD 1 false) then false :: true :: false :: curSeq ++ restStk
        else false :: false :: false :: fSeq ++ restStk
      else if s.getD 1 false then false :: true :: true :: curSeq ++ restStk
      else
        let r := nextLeafBox w s (fPos + 1 + N) (decodeUnary s (fPos + 1) N)
        if decide (r < N) then
          false :: false :: false ::
            extendSeqBoxDB w fSeq (seqK w s (fPos + 1 + N)) r ++
            mkFrame N true (r + 1) fSeq ++ restStk
        else false :: true :: false :: curSeq ++ restStk
  else
    let k := seqK w s 2
    if isInitialAt w s 2 then false :: true :: true :: curSeq ++ stk
    else
      let iL := firstImpL w s 2
      if decide (iL < (k + 1) * N) then
        let m := iL / N; let r := iL % N
        false :: false :: false :: setSeqAntBit w curSeq m (impRightRank w r) ++
          mkFrame N false 0 (setSeqConBit w curSeq m (impLeftRank w r)) ++ stk
      else
        let iR := firstImpR w s 2
        if decide (iR < (k + 1) * N) then
          let m := iR / N; let r := iR % N
          false :: false :: false ::
            setSeqConBit w (setSeqAntBit w curSeq m (impLeftRank w r)) m (impRightRank w r) ++ stk
        else
          let iB := firstBox4L w s 2
          if decide (iB < k * N) then
            let m := iB / N; let r := iB % N
            false :: false :: false ::
              setSeqAntBit w (setSeqAntBit w curSeq (m + 1) r) (m + 1) (boxSubRank w r) ++ stk
          else
            let r := nextLeafBox w s 2 0
            if decide (r < N) then
              false :: false :: false :: extendSeqBoxDB w curSeq k r ++
                mkFrame N true (r + 1) curSeq ++ stk
            else false :: true :: false :: curSeq ++ stk

lemma dfProveStepRaw_def (w s : List Bool) :
    dfProveStepRaw w s =
      let N := numCanon w; let S := seqBits N; let F := frameBits N
      let curSeq := seqSlice w s 2; let stk := s.drop (2 + S)
      if s.getD 0 false then
        if decide (stk.length < F) then [true, s.getD 1 false]
        else
          let fPos := 2 + S; let fSeq := seqSlice w s (fPos + 1 + N)
          let restStk := s.drop (2 + S + F)
          if !(s.getD fPos false) then
            if !(s.getD 1 false) then false :: true :: false :: curSeq ++ restStk
            else false :: false :: false :: fSeq ++ restStk
          else if s.getD 1 false then false :: true :: true :: curSeq ++ restStk
          else
            let r := nextLeafBox w s (fPos + 1 + N) (decodeUnary s (fPos + 1) N)
            if decide (r < N) then
              false :: false :: false ::
                extendSeqBoxDB w fSeq (seqK w s (fPos + 1 + N)) r ++
                mkFrame N true (r + 1) fSeq ++ restStk
            else false :: true :: false :: curSeq ++ restStk
      else
        let k := seqK w s 2
        if isInitialAt w s 2 then false :: true :: true :: curSeq ++ stk
        else
          let iL := firstImpL w s 2
          if decide (iL < (k + 1) * N) then
            let m := iL / N; let r := iL % N
            false :: false :: false :: setSeqAntBit w curSeq m (impRightRank w r) ++
              mkFrame N false 0 (setSeqConBit w curSeq m (impLeftRank w r)) ++ stk
          else
            let iR := firstImpR w s 2
            if decide (iR < (k + 1) * N) then
              let m := iR / N; let r := iR % N
              false :: false :: false ::
                setSeqConBit w (setSeqAntBit w curSeq m (impLeftRank w r)) m
                  (impRightRank w r) ++ stk
            else
              let iB := firstBox4L w s 2
              if decide (iB < k * N) then
                let m := iB / N; let r := iB % N
                false :: false :: false ::
                  setSeqAntBit w (setSeqAntBit w curSeq (m + 1) r) (m + 1)
                    (boxSubRank w r) ++ stk
              else
                let r := nextLeafBox w s 2 0
                if decide (r < N) then
                  false :: false :: false :: extendSeqBoxDB w curSeq k r ++
                    mkFrame N true (r + 1) curSeq ++ stk
                else false :: true :: false :: curSeq ++ stk := by rfl

/-- Initial configuration of the depth-first proof-search `while` loop on formula `φ`. -/
def dfProveInit (φ : Formula ℕ) : List Bool := dfProveInitRaw (encodeFormula φ)

lemma dfProveInit_def (φ : Formula ℕ) : dfProveInit φ = dfProveInitRaw (encodeFormula φ) := by
  rfl

/-- Single-step transition of the depth-first proof-search `while` loop on `(φ, state)`. -/
def dfProveStep (p : Formula ℕ × List Bool) : List Bool := dfProveStepRaw (encodeFormula p.1) p.2

lemma dfProveStep_def (p : Formula ℕ × List Bool) :
    dfProveStep p = dfProveStepRaw (encodeFormula p.1) p.2 := by rfl

section PolyTimeStep

private abbrev encWS : List Bool × List Bool → List (Bool ⊕ Bool) := encodeProdList encBits encBits
private abbrev encWSPos : (List Bool × List Bool) × ℕ → List ((Bool ⊕ Bool) ⊕ Unit) :=
  encodeProdList encWS unaryUnit
private abbrev encWSIdx : ((List Bool × List Bool) × ℕ) × ℕ →
    List (((Bool ⊕ Bool) ⊕ Unit) ⊕ Unit) := encodeProdList encWSPos unaryUnit

private lemma pt_wPos : ComputableInPolyTime encWSPos encBits (fun q ↦ q.1.1) :=
  (computableInPolyTime_fst encWS unaryUnit).comp (computableInPolyTime_fst encBits encBits)
private lemma pt_sPos : ComputableInPolyTime encWSPos encBits (fun q ↦ q.1.2) :=
  (computableInPolyTime_fst encWS unaryUnit).comp (computableInPolyTime_snd encBits encBits)
private lemma pt_wIdx : ComputableInPolyTime encWSIdx encBits (fun q ↦ q.1.1.1) :=
  (computableInPolyTime_fst encWSPos unaryUnit).comp pt_wPos
private lemma pt_sIdx : ComputableInPolyTime encWSIdx encBits (fun q ↦ q.1.1.2) :=
  (computableInPolyTime_fst encWSPos unaryUnit).comp pt_sPos
private lemma pt_pIdx : ComputableInPolyTime encWSIdx unaryUnit (fun q ↦ q.1.2) :=
  (computableInPolyTime_fst encWSPos unaryUnit).comp (computableInPolyTime_snd encWS unaryUnit)
private lemma pt_NIdx : ComputableInPolyTime encWSIdx unaryUnit (fun q ↦ numCanon q.1.1.1) :=
  pt_wIdx.comp computableInPolyTime_numCanon
private lemma pt_mIdx : ComputableInPolyTime encWSIdx unaryUnit (fun q ↦ q.2 / numCanon q.1.1.1) :=
  poly_div (computableInPolyTime_snd encWSPos unaryUnit) pt_NIdx
private lemma pt_rIdx : ComputableInPolyTime encWSIdx unaryUnit (fun q ↦ q.2 % numCanon q.1.1.1) :=
  poly_mod (computableInPolyTime_snd encWSPos unaryUnit) pt_NIdx

private lemma pt_decodeUnary {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {f : α → List Bool} {p n : α → ℕ}
    (hf : ComputableInPolyTime ea encBits f) (hp : ComputableInPolyTime ea unaryUnit p)
    (hn : ComputableInPolyTime ea unaryUnit n) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ decodeUnary (f x) (p x) (n x)) :=
  hn.count_lt (poly_getD ((computableInPolyTime_fst ea unaryUnit).comp hf)
    (poly_add ((computableInPolyTime_fst ea unaryUnit).comp hp)
      (computableInPolyTime_snd ea unaryUnit)))

private lemma pt_encodeUnary {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {n k : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit n) (hk : ComputableInPolyTime ea unaryUnit k) :
    ComputableInPolyTime ea encBits (fun x ↦ encodeUnary (n x) (k x)) :=
  poly_append (poly_replicate hk (poly_bool true))
    (poly_replicate (poly_sub hn hk) (poly_bool false))

private lemma pt_seqBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {n : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit n) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ seqBits (n x)) :=
  poly_add hn (poly_mul (poly_nat 2) (poly_mul (poly_add hn (poly_nat 1)) hn))

private lemma pt_antBit {α αΓ : Type} {ea : α → List αΓ}
    {w s : α → List Bool} {pos m r : α → ℕ}
    (hw : ComputableInPolyTime ea encBits w) (hs : ComputableInPolyTime ea encBits s)
    (hpos : ComputableInPolyTime ea unaryUnit pos) (hm : ComputableInPolyTime ea unaryUnit m)
    (hr : ComputableInPolyTime ea unaryUnit r) :
    ComputableInPolyTime ea encodeBool (fun x ↦ seqAntBit (w x) (s x) (pos x) (m x) (r x)) := by
  have hN := hw.comp computableInPolyTime_numCanon
  exact poly_getD hs (poly_add (poly_add hpos hN) (poly_add (poly_mul hm hN) hr))

private lemma pt_conBit {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {w s : α → List Bool} {pos m r : α → ℕ}
    (hw : ComputableInPolyTime ea encBits w) (hs : ComputableInPolyTime ea encBits s)
    (hpos : ComputableInPolyTime ea unaryUnit pos) (hm : ComputableInPolyTime ea unaryUnit m)
    (hr : ComputableInPolyTime ea unaryUnit r) :
    ComputableInPolyTime ea encodeBool (fun x ↦ seqConBit (w x) (s x) (pos x) (m x) (r x)) := by
  have hN := hw.comp computableInPolyTime_numCanon
  exact poly_getD hs (poly_add (poly_add (poly_add hpos hN)
    (poly_mul (poly_add hN (poly_nat 1)) hN)) (poly_add (poly_mul hm hN) hr))

private lemma pt_seqK : ComputableInPolyTime encWSPos unaryUnit (fun q ↦ seqK q.1.1 q.1.2 q.2) :=
  pt_decodeUnary pt_sPos (computableInPolyTime_snd encWS unaryUnit)
    (pt_wPos.comp computableInPolyTime_numCanon)

private lemma pt_seqSlice :
    ComputableInPolyTime encWSPos encBits (fun q ↦ seqSlice q.1.1 q.1.2 q.2) :=
  (pt_seqBits (pt_wPos.comp computableInPolyTime_numCanon)).build_bool_list
    (poly_getD pt_sIdx (poly_add pt_pIdx (computableInPolyTime_snd encWSPos unaryUnit)))

private lemma pt_isInitialAt :
    ComputableInPolyTime encWSPos encodeBool (fun q ↦ isInitialAt q.1.1 q.1.2 q.2) := by
  have ha := pt_antBit pt_wIdx pt_sIdx pt_pIdx pt_mIdx pt_rIdx
  have hc := pt_conBit pt_wIdx pt_sIdx pt_pIdx pt_mIdx pt_rIdx
  have hwr := pt_wIdx.prodMk pt_rIdx
  exact (poly_mul (poly_add pt_seqK (poly_nat 1))
    (pt_wPos.comp computableInPolyTime_numCanon)).exists_lt
    ((((hwr.comp computableInPolyTime_isVarRank).or
        (hwr.comp computableInPolyTime_isBoxRank)).and ha).and hc |>.or
      ((hwr.comp computableInPolyTime_isBotRank).and ha))

private lemma pt_firstImpL :
    ComputableInPolyTime encWSPos unaryUnit (fun q ↦ firstImpL q.1.1 q.1.2 q.2) := by
  have hwr := pt_wIdx.prodMk pt_rIdx
  exact poly_findFirst
    (poly_mul (poly_add pt_seqK (poly_nat 1)) (pt_wPos.comp computableInPolyTime_numCanon))
    ((((hwr.comp computableInPolyTime_isImpRank).and
        (pt_antBit pt_wIdx pt_sIdx pt_pIdx pt_mIdx pt_rIdx)).and
      (pt_antBit pt_wIdx pt_sIdx pt_pIdx pt_mIdx
        (hwr.comp computableInPolyTime_impRightRank)).not).and
      (pt_conBit pt_wIdx pt_sIdx pt_pIdx pt_mIdx
        (hwr.comp computableInPolyTime_impLeftRank)).not)

private lemma pt_firstImpR :
    ComputableInPolyTime encWSPos unaryUnit (fun q ↦ firstImpR q.1.1 q.1.2 q.2) := by
  have hwr := pt_wIdx.prodMk pt_rIdx
  exact poly_findFirst
    (poly_mul (poly_add pt_seqK (poly_nat 1)) (pt_wPos.comp computableInPolyTime_numCanon))
    (((hwr.comp computableInPolyTime_isImpRank).and
        (pt_conBit pt_wIdx pt_sIdx pt_pIdx pt_mIdx pt_rIdx)).and
      ((pt_antBit pt_wIdx pt_sIdx pt_pIdx pt_mIdx
          (hwr.comp computableInPolyTime_impLeftRank)).not.or
        (pt_conBit pt_wIdx pt_sIdx pt_pIdx pt_mIdx
          (hwr.comp computableInPolyTime_impRightRank)).not))

private lemma pt_firstBox4L :
    ComputableInPolyTime encWSPos unaryUnit (fun q ↦ firstBox4L q.1.1 q.1.2 q.2) := by
  have hwr := pt_wIdx.prodMk pt_rIdx
  exact poly_findFirst (poly_mul pt_seqK (pt_wPos.comp computableInPolyTime_numCanon))
    (((hwr.comp computableInPolyTime_isBoxRank).and
        (pt_antBit pt_wIdx pt_sIdx pt_pIdx pt_mIdx pt_rIdx)).and
      ((pt_antBit pt_wIdx pt_sIdx pt_pIdx (poly_add pt_mIdx (poly_nat 1)) pt_rIdx).not.or
        (pt_antBit pt_wIdx pt_sIdx pt_pIdx (poly_add pt_mIdx (poly_nat 1))
          (hwr.comp computableInPolyTime_boxSubRank)).not))

private lemma pt_nextLeafBox :
    ComputableInPolyTime encWSIdx unaryUnit
      (fun q ↦ nextLeafBox q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  have h1 := computableInPolyTime_fst encWSIdx unaryUnit
  have hr := computableInPolyTime_snd encWSIdx unaryUnit
  exact poly_findFirst pt_NIdx
    (((poly_le (h1.comp (computableInPolyTime_snd encWSPos unaryUnit)) hr).and
      (((h1.comp pt_wIdx).prodMk hr).comp computableInPolyTime_isBoxRank)).and
      (pt_conBit (h1.comp pt_wIdx) (h1.comp pt_sIdx) (h1.comp pt_pIdx)
        (h1.comp ((computableInPolyTime_fst encWSPos unaryUnit).comp pt_seqK)) hr))

private lemma pt_setSeqAntBit {w sq : List Bool × List Bool → List Bool}
    {m r : List Bool × List Bool → ℕ}
    (hw : ComputableInPolyTime encWS encBits w) (hsq : ComputableInPolyTime encWS encBits sq)
    (hm : ComputableInPolyTime encWS unaryUnit m) (hr : ComputableInPolyTime encWS unaryUnit r) :
    ComputableInPolyTime encWS encBits (fun p ↦ setSeqAntBit (w p) (sq p) (m p) (r p)) := by
  have hN := hw.comp computableInPolyTime_numCanon
  exact poly_set hsq (poly_add hN (poly_add (poly_mul hm hN) hr)) (poly_bool true)

private lemma pt_setSeqConBit {w sq : List Bool × List Bool → List Bool}
    {m r : List Bool × List Bool → ℕ}
    (hw : ComputableInPolyTime encWS encBits w) (hsq : ComputableInPolyTime encWS encBits sq)
    (hm : ComputableInPolyTime encWS unaryUnit m) (hr : ComputableInPolyTime encWS unaryUnit r) :
    ComputableInPolyTime encWS encBits (fun p ↦ setSeqConBit (w p) (sq p) (m p) (r p)) := by
  have hN := hw.comp computableInPolyTime_numCanon
  exact poly_set hsq (poly_add (poly_add hN (poly_mul (poly_add hN (poly_nat 1)) hN))
    (poly_add (poly_mul hm hN) hr)) (poly_bool true)

private lemma pt_extendSeqBoxDB {w sq : List Bool × List Bool → List Bool}
    {k rBox : List Bool × List Bool → ℕ}
    (hw : ComputableInPolyTime encWS encBits w) (hsq : ComputableInPolyTime encWS encBits sq)
    (hk : ComputableInPolyTime encWS unaryUnit k)
    (hr : ComputableInPolyTime encWS unaryUnit rBox) :
    ComputableInPolyTime encWS encBits (fun p ↦ extendSeqBoxDB (w p) (sq p) (k p) (rBox p)) := by
  have hN := hw.comp computableInPolyTime_numCanon
  have hsq2 := poly_set (poly_set hsq hk (poly_bool true))
    (poly_add hN (poly_add (poly_mul (poly_add hk (poly_nat 1)) hN) hr)) (poly_bool true)
  exact poly_set hsq2 (poly_add (poly_add hN (poly_mul (poly_add hN (poly_nat 1)) hN))
    (poly_add (poly_mul (poly_add hk (poly_nat 1)) hN)
      ((hw.prodMk hr).comp computableInPolyTime_boxSubRank))) (poly_bool true)

private lemma pt_mkFrame {n nextR : List Bool × List Bool → ℕ} {isOr : List Bool × List Bool → Bool}
    {sq : List Bool × List Bool → List Bool}
    (hn : ComputableInPolyTime encWS unaryUnit n) (hor : ComputableInPolyTime encWS encodeBool isOr)
    (hnext : ComputableInPolyTime encWS unaryUnit nextR)
    (hsq : ComputableInPolyTime encWS encBits sq) :
    ComputableInPolyTime encWS encBits (fun p ↦ mkFrame (n p) (isOr p) (nextR p) (sq p)) :=
  poly_cons hor (poly_append (pt_encodeUnary hn hnext) hsq)

private lemma pt_emit (b1 b2 b3 : Bool) {sq tl : List Bool × List Bool → List Bool}
    (hsq : ComputableInPolyTime encWS encBits sq) (htl : ComputableInPolyTime encWS encBits tl) :
    ComputableInPolyTime encWS encBits (fun p ↦ b1 :: b2 :: b3 :: sq p ++ tl p) :=
  poly_append (poly_cons (poly_bool b1) (poly_cons (poly_bool b2) (poly_cons (poly_bool b3) hsq)))
    htl

/-- `dfProveInit` is computable in polynomial time on `encodeFormula`. -/
theorem computableInPolyTime_dfProveInit :
    ComputableInPolyTime encodeFormula (id : List Bool → List Bool) dfProveInit := by
  have hN := computableInPolyTime_numCanon
  have hz := poly_replicate (poly_mul (poly_add hN (poly_nat 1)) hN) (poly_bool false)
  have hraw : ComputableInPolyTime encBits encBits dfProveInitRaw :=
    poly_append (poly_bits [false, false])
      (poly_append (poly_append (poly_replicate hN (poly_bool false)) hz)
        (poly_set hz (poly_nat 0) (poly_bool true)))
  exact hraw.reencode fun _ ↦ rfl

private theorem computableInPolyTime_dfProveStepRaw :
    ComputableInPolyTime encWS encBits (fun p ↦ dfProveStepRaw p.1 p.2) := by
  have hid := computableInPolyTime_id encWS
  have hw := computableInPolyTime_fst encBits encBits
  have hs := computableInPolyTime_snd encBits encBits
  have hN := hw.comp computableInPolyTime_numCanon
  have hS := pt_seqBits hN; have hF := poly_add (poly_add (poly_nat 1) hN) hS
  have hp2 := hid.prodMk (poly_nat 2); have hcur := hp2.comp pt_seqSlice
  have hfPos := poly_add (poly_nat 2) hS; have hstk := poly_drop hs hfPos
  have hfSeqPos := poly_add (poly_add hfPos (poly_nat 1)) hN
  have hfSeq := (hid.prodMk hfSeqPos).comp pt_seqSlice
  have hrest := poly_drop hs (poly_add hfPos hF)
  have hretV := poly_getD hs (poly_nat 1)
  have hrOr := ((hid.prodMk hfSeqPos).prodMk
    (pt_decodeUnary hs (poly_add hfPos (poly_nat 1)) hN)).comp pt_nextLeafBox
  have hret := ComputableInPolyTime.ite (poly_lt (poly_len hstk) hF)
    (poly_cons (poly_bool true) (poly_cons hretV (poly_bits [])))
    (ComputableInPolyTime.ite (poly_getD hs hfPos).not
      (ComputableInPolyTime.ite hretV.not (pt_emit false true false hcur hrest)
        (pt_emit false false false hfSeq hrest))
      (ComputableInPolyTime.ite hretV (pt_emit false true true hcur hrest)
        (ComputableInPolyTime.ite (poly_lt hrOr hN)
          (poly_append (pt_emit false false false
            (pt_extendSeqBoxDB hw hfSeq ((hid.prodMk hfSeqPos).comp pt_seqK) hrOr)
            (pt_mkFrame hN (poly_bool true) (poly_add hrOr (poly_nat 1)) hfSeq)) hrest)
          (pt_emit false true false hcur hrest))))
  have hk := hp2.comp pt_seqK
  have hiL := hp2.comp pt_firstImpL; have hmL := poly_div hiL hN; have hrL := poly_mod hiL hN
  have hiR := hp2.comp pt_firstImpR; have hmR := poly_div hiR hN; have hrR := poly_mod hiR hN
  have hiB := hp2.comp pt_firstBox4L; have hmB := poly_div hiB hN; have hrB := poly_mod hiB hN
  have hrLeaf := (hp2.prodMk (poly_nat 0)).comp pt_nextLeafBox
  have heval := ComputableInPolyTime.ite (hp2.comp pt_isInitialAt)
    (pt_emit false true true hcur hstk)
    (ComputableInPolyTime.ite (poly_lt hiL (poly_mul (poly_add hk (poly_nat 1)) hN))
      (poly_append (pt_emit false false false
        (pt_setSeqAntBit hw hcur hmL ((hw.prodMk hrL).comp computableInPolyTime_impRightRank))
        (pt_mkFrame hN (poly_bool false) (poly_nat 0)
          (pt_setSeqConBit hw hcur hmL ((hw.prodMk hrL).comp computableInPolyTime_impLeftRank))))
        hstk)
      (ComputableInPolyTime.ite (poly_lt hiR (poly_mul (poly_add hk (poly_nat 1)) hN))
        (pt_emit false false false
          (pt_setSeqConBit hw (pt_setSeqAntBit hw hcur hmR
            ((hw.prodMk hrR).comp computableInPolyTime_impLeftRank)) hmR
            ((hw.prodMk hrR).comp computableInPolyTime_impRightRank)) hstk)
        (ComputableInPolyTime.ite (poly_lt hiB (poly_mul hk hN))
          (pt_emit false false false
            (pt_setSeqAntBit hw (pt_setSeqAntBit hw hcur (poly_add hmB (poly_nat 1)) hrB)
              (poly_add hmB (poly_nat 1)) ((hw.prodMk hrB).comp computableInPolyTime_boxSubRank))
            hstk)
          (ComputableInPolyTime.ite (poly_lt hrLeaf hN)
            (poly_append (pt_emit false false false (pt_extendSeqBoxDB hw hcur hk hrLeaf)
              (pt_mkFrame hN (poly_bool true) (poly_add hrLeaf (poly_nat 1)) hcur)) hstk)
            (pt_emit false true false hcur hstk)))))
  exact ComputableInPolyTime.ite (poly_getD hs (poly_nat 0)) hret heval

/-- `dfProveStep` is computable in polynomial time under `(encodeFormula, id)`. -/
theorem computableInPolyTime_dfProveStep :
    ComputableInPolyTime (encodeProdList encodeFormula (id : List Bool → List Bool))
      (id : List Bool → List Bool) dfProveStep := by
  have h1 := computableInPolyTime_filterMap
    (fun x : Bool ⊕ Bool ↦ match x with | .inl a => some a | .inr _ => none)
  have h2 := computableInPolyTime_filterMap
    (fun x : Bool ⊕ Bool ↦ match x with | .inl _ => none | .inr b => some b)
  refine ((h1.prodMk h2).comp computableInPolyTime_dfProveStepRaw).reencode fun ⟨φ, s⟩ ↦ ?_
  have hf1 : (encodeProdList encodeFormula (id : List Bool → List Bool) (φ, s)).filterMap
      (fun x : Bool ⊕ Bool ↦ match x with | .inl a => some a | .inr _ => none) =
      encodeFormula φ := by
    simp [encodeProdList_apply, List.filterMap_append, List.filterMap_map]
  have hf2 : (encodeProdList encodeFormula (id : List Bool → List Bool) (φ, s)).filterMap
      (fun x : Bool ⊕ Bool ↦ match x with | .inl _ => none | .inr b => some b) = s := by
    simp [encodeProdList_apply, List.filterMap_append, List.filterMap_map]
  simp only [id_eq, Function.comp_apply, dfProveStep, hf1, hf2]

end PolyTimeStep

end Papers.arxiv_2606_03484
