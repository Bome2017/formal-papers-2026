module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julius A. Zeiss, "A counterexample to the
   quantum Hedetniemi conjecture", arXiv:2609.20690, https://arxiv.org/abs/2609.20690v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2609_20690.SmallOrbitsBase

import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Kronecker Diagonal-Dominance Certificate Engine for the 788-Vertex Base Graph

This module provides the `2^54`-base Kronecker polynomial multiplication and diagonal-dominance
verifier (`khatRowsForBlock`, `validLRow`, `checkDiagDomCert`, `posSemidef_khatBlockReal_of_cert`)
for the Walsh--Hadamard blocks `khatBlockReal a` (`a : Fin 4`) of `smallM0`, re-exporting all
base definitions and reductions from `Papers.arxiv_2609_20690.SmallOrbitsBase`, in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2609_20690.khatRowsForBlock`: sparse `(col, val)` rows of `khatBlock a`.
* `Papers.arxiv_2609_20690.validLRow`: packed `31`-bit sparse Cholesky row validator.
* `Papers.arxiv_2609_20690.checkDiagDomCert`: `2^54`-base Kronecker diagonal-dominance checker.
* `Papers.arxiv_2609_20690.posSemidef_khatBlockReal_of_cert`: soundness of `checkDiagDomCert`.

## Source correspondence

Corresponds to Appendix `sec:smaller`, equation `\eqref{eq:dd}` and `lem:small-certificate` of
`arXiv:2609.20690`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_20690

open scoped Matrix

private theorem getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : Nat}
    (hi : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private def unpack3LRows (f : Nat → Option (Nat × Int)) : List Nat → List (Nat × Int)
  | [] => []
  | w :: ws =>
    let t := unpack3LRows f ws
    let t3 := match f ((w >>> 62) &&& 0x7fffffff) with | none => t | some p => p :: t
    let t2 := match f ((w >>> 31) &&& 0x7fffffff) with | none => t3 | some p => p :: t3
    match f (w &&& 0x7fffffff) with | none => t2 | some p => p :: t2

/-- Scales all values of a sparse `(col, val)` row by an integer factor `s`. -/
@[expose] public def scaleSparse (s : Int) (r : List (Nat × Int)) : List (Nat × Int) :=
  if s == 1 then r else r.map fun p => (p.1, s * p.2)

/-- Merges and adds two column-sorted sparse `(col, val)` rows, dropping zeros. -/
@[expose] public def mergeAddSparse : List (Nat × Int) → List (Nat × Int) → List (Nat × Int)
  | [], ys => ys
  | xs, [] => xs
  | (cx, vx) :: xs, (cy, vy) :: ys =>
    if cx < cy then (cx, vx) :: mergeAddSparse xs ((cy, vy) :: ys)
    else if cy < cx then (cy, vy) :: mergeAddSparse ((cx, vx) :: xs) ys
    else let v := vx + vy; if v == 0 then mergeAddSparse xs ys else (cx, v) :: mergeAddSparse xs ys
termination_by xs ys => xs.length + ys.length

/-- Forms row `i` of Walsh--Hadamard block `a` from the four `K_z` sparse rows. -/
@[expose] public def combine4Rows (a : Nat) (r0 r1 r2 r3 : List (Nat × Int)) : List (Nat × Int) :=
  mergeAddSparse
    (mergeAddSparse (scaleSparse (walshSign a 0) r0) (scaleSparse (walshSign a 1) r1))
    (mergeAddSparse (scaleSparse (walshSign a 2) r2) (scaleSparse (walshSign a 3) r3))

/-- Zips four lists elementwise using a quaternary combining function `f`. -/
@[expose] public def zip4With {α β : Type*} (f : α → α → α → α → β) :
    List α → List α → List α → List α → List β
  | a :: as, b :: bs, c :: cs, d :: ds => f a b c d :: zip4With f as bs cs ds
  | _, _, _, _ => []

private theorem evalSparse_scaleSparse (j : Nat) (s : Int) :
    ∀ r, evalSparse j (scaleSparse s r) = s * evalSparse j r
  | [] => by by_cases hs : s == 1 <;> simp [scaleSparse, hs]
  | (c, _) :: rest => by
    by_cases hs : s == 1
    · have : s = 1 := beq_iff_eq.mp hs; simp [scaleSparse, this]
    · have ih := evalSparse_scaleSparse j s rest
      simp only [scaleSparse, hs, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      simp only [List.map_cons, evalSparse_cons, ih]; split_ifs <;> ring

private theorem evalSparse_mergeAddSparse (j : Nat) :
    ∀ xs ys : List (Nat × Int),
      evalSparse j (mergeAddSparse xs ys) = evalSparse j xs + evalSparse j ys
  | [], ys => by simp [mergeAddSparse]
  | _ :: _, [] => by simp [mergeAddSparse]
  | (cx, vx) :: xs, (cy, vy) :: ys => by
    by_cases h1 : cx < cy
    · have ih := evalSparse_mergeAddSparse j xs ((cy, vy) :: ys)
      simp only [mergeAddSparse, h1, ↓reduceIte, evalSparse_cons, ih]; ring
    · by_cases h2 : cy < cx
      · have ih := evalSparse_mergeAddSparse j ((cx, vx) :: xs) ys
        simp only [mergeAddSparse, h1, h2, ↓reduceIte, evalSparse_cons, ih]; ring
      · have hc : cx = cy := Nat.le_antisymm (Nat.not_lt.mp h2) (Nat.not_lt.mp h1)
        subst hc
        have ih := evalSparse_mergeAddSparse j xs ys
        simp only [mergeAddSparse, h1, ↓reduceIte]
        by_cases hv : vx + vy == 0
        · have hv0 : vx + vy = 0 := beq_iff_eq.mp hv
          simp only [hv, ↓reduceIte, ih, evalSparse_cons]; split_ifs <;> linarith
        · simp only [hv, Bool.false_eq_true, ↓reduceIte, evalSparse_cons, ih]; split_ifs <;> ring
termination_by xs ys => xs.length + ys.length

private theorem validSparseRowFrom_scaleSparse {lo : Nat} (s : Int) :
    ∀ r, validSparseRowFrom lo r = true → validSparseRowFrom lo (scaleSparse s r) = true
  | [], h => by by_cases hs : s == 1 <;> simp [scaleSparse, hs, h]
  | (c, _) :: rest, h => by
    by_cases hs : s == 1
    · simp [scaleSparse, hs, h]
    · have ih := validSparseRowFrom_scaleSparse (lo := c + 1) s rest
      simp only [scaleSparse, hs, Bool.false_eq_true, ↓reduceIte, validSparseRowFrom_cons,
        Bool.and_eq_true, decide_eq_true_eq, List.map_cons] at h ih ⊢
      exact ⟨h.1, ih h.2⟩

private theorem validSparseRowFrom_mergeAddSparse :
    ∀ (xs ys : List (Nat × Int)) lo,
      validSparseRowFrom lo xs = true → validSparseRowFrom lo ys = true →
      validSparseRowFrom lo (mergeAddSparse xs ys) = true
  | [], ys, _, _, hys => by simpa [mergeAddSparse] using hys
  | (cx, vx) :: xs, [], _, hxs, _ => by simpa [mergeAddSparse] using hxs
  | (cx, vx) :: xs, (cy, vy) :: ys, lo, hxs, hys => by
    simp only [validSparseRowFrom_cons, Bool.and_eq_true, decide_eq_true_eq] at hxs hys
    by_cases hlt1 : cx < cy
    · have ih := validSparseRowFrom_mergeAddSparse xs ((cy, vy) :: ys) (cx + 1) hxs.2
        (by simp [hlt1, hys.1.2, hys.2])
      simpa [mergeAddSparse, hlt1, hxs.1] using ih
    · by_cases hlt2 : cy < cx
      · have ih := validSparseRowFrom_mergeAddSparse ((cx, vx) :: xs) ys (cy + 1)
          (by simp [hlt2, hxs.1.2, hxs.2]) hys.2
        simpa [mergeAddSparse, hlt1, hlt2, hys.1] using ih
      · have hc : cx = cy := Nat.le_antisymm (Nat.not_lt.mp hlt2) (Nat.not_lt.mp hlt1)
        subst hc
        have ih := validSparseRowFrom_mergeAddSparse xs ys (cx + 1) hxs.2 hys.2
        simp only [mergeAddSparse, hlt1, ↓reduceIte]
        by_cases hv : vx + vy == 0
        · simp only [hv, ↓reduceIte]; exact validSparseRowFrom_mono_le (by omega) _ ih
        · simpa [hv, hxs.1] using ih
termination_by xs ys => xs.length + ys.length

private theorem zip4With_len {α β : Type*} (f : α → α → α → α → β) :
    ∀ (l0 l1 l2 l3 : List α) n, l0.length = n → l1.length = n → l2.length = n → l3.length = n →
      (zip4With f l0 l1 l2 l3).length = n
  | [], [], [], [], 0, _, _, _, _ => rfl
  | _ :: l0, _ :: l1, _ :: l2, _ :: l3, n + 1, h0, h1, h2, h3 => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h0 h1 h2 h3
    simp [zip4With, zip4With_len f l0 l1 l2 l3 n h0 h1 h2 h3]
  | [], _, _, _, _ + 1, h0, _, _, _ => by simp at h0
  | _, [], _, _, _ + 1, _, h1, _, _ => by simp at h1
  | _, _, [], _, _ + 1, _, _, h2, _ => by simp at h2
  | _, _, _, [], _ + 1, _, _, _, h3 => by simp at h3
  | _ :: _, _, _, _, 0, h0, _, _, _ => by simp at h0

private theorem zip4With_getD {α β : Type*} (f : α → α → α → α → β) (da : α) (db : β) :
    ∀ (l0 l1 l2 l3 : List α) n, l0.length = n → l1.length = n → l2.length = n → l3.length = n →
      ∀ i < n, (zip4With f l0 l1 l2 l3).getD i db =
        f (l0.getD i da) (l1.getD i da) (l2.getD i da) (l3.getD i da)
  | _ :: l0, _ :: l1, _ :: l2, _ :: l3, n + 1, h0, h1, h2, h3, 0, _ => rfl
  | _ :: l0, _ :: l1, _ :: l2, _ :: l3, n + 1, h0, h1, h2, h3, i + 1, hi => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h0 h1 h2 h3
    have hrec := zip4With_getD f da db l0 l1 l2 l3 n h0 h1 h2 h3 i (Nat.succ_lt_succ_iff.mp hi)
    have hdb : ∀ x xs i, (x :: xs).getD (i + 1) db = xs.getD i db := fun _ _ _ => rfl
    have hda : ∀ x xs i, (x :: xs).getD (i + 1) da = xs.getD i da := fun _ _ _ => rfl
    simpa [zip4With, hdb, hda] using hrec
  | [], _, _, _, _ + 1, h0, _, _, _, _, _ => by simp at h0
  | _, [], _, _, _ + 1, _, h1, _, _, _, _ => by simp at h1
  | _, _, [], _, _ + 1, _, _, h2, _, _, _ => by simp at h2
  | _, _, _, [], _ + 1, _, _, _, h3, _, _ => by simp at h3
  | _, _, _, _, 0, _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)

@[expose] public section

/-- Sparse `(col, val)` rows of the Walsh--Hadamard block `khatBlock a` for `a ∈ {0, 1, 2, 3}`. -/
def khatRowsForBlock (a : Nat) : List (List (Nat × Int)) :=
  zip4With (combine4Rows a) (decodeKiTable 0) (decodeKiTable 1)
    (decodeKiTable 2) (decodeKiTable 3)

end

private theorem khatRowsForBlock_spec (a : Fin 4) :
    (khatRowsForBlock a.val).length = 197 ∧
      (∀ i : Fin 197, validSparseRowFrom 0 ((khatRowsForBlock a.val).getD i.val []) = true) ∧
      (∀ i j : Fin 197,
        evalSparse j.val ((khatRowsForBlock a.val).getD i.val []) = khatBlock a i j) := by
  have hlen := zip4With_len (combine4Rows a.val) (decodeKiTable 0) (decodeKiTable 1)
    (decodeKiTable 2) (decodeKiTable 3) 197
    (checkKiSymm_len 0) (checkKiSymm_len 1) (checkKiSymm_len 2) (checkKiSymm_len 3)
  have hget : ∀ i : Fin 197, (khatRowsForBlock a.val).getD i.val [] =
      combine4Rows a.val ((decodeKiTable 0).getD i.val []) ((decodeKiTable 1).getD i.val [])
        ((decodeKiTable 2).getD i.val []) ((decodeKiTable 3).getD i.val []) := fun i =>
    zip4With_getD (combine4Rows a.val) [] [] (decodeKiTable 0) (decodeKiTable 1)
      (decodeKiTable 2) (decodeKiTable 3) 197
      (checkKiSymm_len 0) (checkKiSymm_len 1) (checkKiSymm_len 2) (checkKiSymm_len 3) i.val i.isLt
  refine ⟨hlen, fun i => ?_, fun i j => ?_⟩
  · rw [hget i, combine4Rows]
    exact validSparseRowFrom_mergeAddSparse _ _ 0
      (validSparseRowFrom_mergeAddSparse _ _ 0
        (validSparseRowFrom_scaleSparse _ _ (checkKiSymm_row 0 i).1)
        (validSparseRowFrom_scaleSparse _ _ (checkKiSymm_row 1 i).1))
      (validSparseRowFrom_mergeAddSparse _ _ 0
        (validSparseRowFrom_scaleSparse _ _ (checkKiSymm_row 2 i).1)
        (validSparseRowFrom_scaleSparse _ _ (checkKiSymm_row 3 i).1))
  · rw [hget i, combine4Rows]
    simp only [evalSparse_mergeAddSparse, evalSparse_scaleSparse, khatBlock_apply,
      Fin.sum_univ_four, kiBlock_apply]
    rw [show (0 : Fin 4).val = 0 from rfl, show (1 : Fin 4).val = 1 from rfl,
      show (2 : Fin 4).val = 2 from rfl, show (3 : Fin 4).val = 3 from rfl]
    ring

/-- `54`-bit bitmask extracting a single Kronecker coefficient slot. -/
@[expose] public def Bmask : Nat := 2 ^ 54 - 1
/-- Constant offset `2^22` shifting signed Cholesky entries to nonnegative digits. -/
@[expose] public def shiftNat : Nat := 2 ^ 22
/-- Squared scaling factor `2500^2 = 6250000` (after dividing `q = 10^6` by `400`). -/
@[expose] public def q2 : Int := 6250000
/-- Quadratic shift correction `197 * 2^44` for centered Kronecker dot products. -/
@[expose] public def shiftSqTerm : Int := 197 * (shiftNat : Int) * (shiftNat : Int)

/-- Kronecker polynomial with `1` in its first `k` slots in base `2^54`. -/
@[expose] public def onesPoly : Nat → Nat
  | 0 => 0
  | k + 1 => 1 + (onesPoly k <<< 54)

/-- Shifted all-ones Kronecker polynomial `2^22 * onesPoly 197`. -/
@[expose] public def baseShift : Nat := shiftNat * onesPoly 197

/-- Accumulates one packed Cholesky entry into positive and negative Kronecker parts. -/
@[expose] public def stepPoly (rev : Bool) (e pos neg : Nat) : Nat × Nat :=
  if e == 0 then (pos, neg)
  else
    let c := (e >>> 23) - 1
    let term := (e &&& 0x3fffff) <<< (54 * if rev then 196 - c else c)
    if ((e >>> 22) &&& 1) == 0 then (pos + term, neg) else (pos, neg + term)

/-- Encodes a packed sparse Cholesky row as a shifted base-`2^54` integer. -/
@[expose] public def sparsePolyAcc (rev : Bool) : List Nat → Nat → Nat → Nat
  | [], pos, neg => baseShift + pos - neg
  | w :: rest, pos, neg =>
    let (p1, n1) := stepPoly rev (w &&& 0x7fffffff) pos neg
    let (p2, n2) := stepPoly rev ((w >>> 31) &&& 0x7fffffff) p1 n1
    let (p3, n3) := stepPoly rev ((w >>> 62) &&& 0x7fffffff) p2 n2
    sparsePolyAcc rev rest p3 n3

/-- Accumulates the signed integer value of one packed Cholesky slot. -/
@[expose] public def stepSum (e : Nat) (acc : Int) : Int :=
  if e == 0 then acc
  else
    let v : Int := ((e &&& 0x3fffff : Nat) : Int)
    if ((e >>> 22) &&& 1) == 0 then acc + v else acc - v

/-- Computes the exact integer row sum of a packed sparse Cholesky row. -/
@[expose] public def rowSumL : List Nat → Int → Int
  | [], acc => acc
  | w :: rest, acc =>
    let a1 := stepSum (w &&& 0x7fffffff) acc
    let a2 := stepSum ((w >>> 31) &&& 0x7fffffff) a1
    rowSumL rest (stepSum ((w >>> 62) &&& 0x7fffffff) a2)

/-- Concatenates reversed shifted row polynomials into a single Kronecker integer `qAll`. -/
@[expose] public def packQAux : List Nat → Nat → Nat
  | [], acc => acc
  | q :: qs, acc => packQAux qs ((acc <<< (54 * 393)) + q)

/-- Recursively extracts `54`-bit Kronecker coefficients from packed dot-product `x`. -/
@[expose] public def treeExtract (len x : Nat) (acc : List Nat) : List Nat :=
  if _h : len ≤ 1 then if len = 0 then acc else (x &&& Bmask) :: acc
  else
    let half := len / 2; let sh := 54 * 393 * half; let hi := x >>> sh
    treeExtract half (x - (hi <<< sh)) (treeExtract (len - half) hi acc)
termination_by len

/-- Accumulates diagonal and off-diagonal absolute error on row `i` of `Δ_a`. -/
@[expose] public def checkRowAux (i : Nat) (rsi : Int) :
    Nat → List Nat → List Int → List (Nat × Int) → Int → Nat → (Int × Nat)
  | _, [], _, _, diag, off => (diag, off)
  | j, dot :: dots, rsj :: rs, kps, diag, off =>
    let llt : Int := (dot : Int) - (shiftNat : Int) * (rsi + rsj) - shiftSqTerm
    let (kval, kps') := match kps with
      | (kc, kv) :: krest => if kc == j then (kv, krest) else (0, kps)
      | [] => (0, [])
    let delta : Int := q2 * kval - llt
    if j == i then checkRowAux i rsi (j + 1) dots rs kps' delta off
    else checkRowAux i rsi (j + 1) dots rs kps' diag (off + Int.natAbs delta)
  | _, _ :: _, [], _, diag, off => (diag, off)

/-- Verifies diagonal dominance on every row of `6250000 • K̂_a - L Lᵀ`. -/
@[expose] public def checkAllRows (allRowSums : List Int) (qAll : Nat) :
    Nat → List (List Nat) → List Int → List (List (Nat × Int)) → Bool
  | _, [], [], [] => true
  | i, lr :: lrs, rsi :: rsis, kr :: krs =>
    let p := sparsePolyAcc false lr 0 0
    let dots := treeExtract 197 ((p * qAll) >>> (54 * 196)) []
    let (diag, off) := checkRowAux i rsi 0 dots allRowSums kr 0 0
    (diag ≥ (off : Int)) && checkAllRows allRowSums qAll (i + 1) lrs rsis krs
  | _, _, _, _ => false

/-- Validates one `31`-bit packed Cholesky slot against column monotonicity and bound. -/
@[expose] public def checkLSlot (e prev : Nat) : Option Nat :=
  if e == 0 then some prev
  else
    let c1 := e >>> 23
    if prev < c1 && c1 ≤ 197 && (e &&& 0x3fffff) < 2 ^ 21 then some c1 else none

/-- Checks strictly increasing columns in `[prev, 197)` and bounded values for a row. -/
@[expose] public def validLRowFrom : Nat → List Nat → Bool
  | _, [] => true
  | prev, w :: ws =>
    match checkLSlot (w &&& 0x7fffffff) prev with
    | none => false
    | some p1 => match checkLSlot ((w >>> 31) &&& 0x7fffffff) p1 with
      | none => false
      | some p2 => match checkLSlot ((w >>> 62) &&& 0x7fffffff) p2 with
        | none => false
        | some p3 => validLRowFrom p3 ws

@[expose] public section

/-- Checks that a `31`-bit packed sparse Cholesky row has strictly increasing column indices in
`0..196` and entry magnitudes strictly below `2^21`. -/
def validLRow (r : List Nat) : Bool := validLRowFrom 0 r

/-- Verifies via `2^54`-base Kronecker polynomial multiplication that the integer matrix
`6250000 • khatBlock a - L * Lᵀ` is diagonally dominant on every row. -/
def checkDiagDomCert (lRows : List (List Nat)) (a : Nat) : Bool :=
  let qs := lRows.map (fun r => sparsePolyAcc true r 0 0)
  let qAll := packQAux qs.reverse 0
  let rowSums := lRows.map (fun r => rowSumL r 0)
  checkAllRows rowSums qAll 0 lRows rowSums (khatRowsForBlock a)

end

private def decodeLSlot (e : Nat) : Option (Nat × Int) :=
  if e == 0 then none
  else
    let v : Int := ((e &&& 0x3fffff : Nat) : Int)
    some ((e >>> 23) - 1, if ((e >>> 22) &&& 1) == 0 then v else -v)

private abbrev decodeLRow : List Nat → List (Nat × Int) := unpack3LRows decodeLSlot

private theorem validLRowFrom_slot (e p q : Nat) (xs : List (Nat × Int))
    (hcs : checkLSlot e p = some q)
    (hxs : validSparseRowFrom q xs = true ∧ ∀ r ∈ xs, r.2.natAbs < 2 ^ 21) :
    let xs' := match decodeLSlot e with | none => xs | some r => r :: xs
    validSparseRowFrom p xs' = true ∧ ∀ r ∈ xs', r.2.natAbs < 2 ^ 21 := by
  by_cases he : e == 0
  · simp only [checkLSlot, decodeLSlot, he, ↓reduceIte, Option.some.injEq] at hcs ⊢
    exact hcs ▸ hxs
  · simp only [checkLSlot, he, Bool.false_eq_true, ↓reduceIte] at hcs
    split_ifs at hcs with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hq : q = e >>> 23 := (Option.some.inj hcs).symm
      have hsucc : (e >>> 23) - 1 + 1 = q := by omega
      simp only [decodeLSlot, he, Bool.false_eq_true, ↓reduceIte, validSparseRowFrom_cons,
        Bool.and_eq_true, decide_eq_true_eq, List.mem_cons]
      refine ⟨⟨⟨by omega, by omega⟩, by rw [hsucc]; exact hxs.1⟩, ?_⟩
      rintro r (rfl | hr)
      · split_ifs <;> simpa using hc.2
      · exact hxs.2 r hr

private theorem validLRowFrom_spec :
    ∀ r prev, validLRowFrom prev r = true →
      validSparseRowFrom prev (decodeLRow r) = true ∧ ∀ p ∈ decodeLRow r, p.2.natAbs < 2 ^ 21
  | [], _, _ => ⟨by simp [decodeLRow, unpack3LRows], fun _ h => nomatch h⟩
  | w :: ws, prev, h => by
    simp only [validLRowFrom] at h
    cases h0 : checkLSlot (w &&& 0x7fffffff) prev with
    | none => simp [h0] at h
    | some p1 =>
      simp only [h0] at h
      cases h1 : checkLSlot ((w >>> 31) &&& 0x7fffffff) p1 with
      | none => simp [h1] at h
      | some p2 =>
      simp only [h1] at h
      cases h2 : checkLSlot ((w >>> 62) &&& 0x7fffffff) p2 with
      | none => simp [h2] at h
      | some p3 =>
        simp only [h2] at h
        exact validLRowFrom_slot _ _ _ _ h0
          (validLRowFrom_slot _ _ _ _ h1
            (validLRowFrom_slot _ _ _ _ h2 (validLRowFrom_spec ws p3 h)))

private theorem rowSumL_eq : ∀ r acc, rowSumL r acc = acc + sumPairs (decodeLRow r)
  | [], acc => by simp [rowSumL, decodeLRow, unpack3LRows]
  | w :: ws, acc => by
    have hs : ∀ e a, stepSum e a = a + match decodeLSlot e with | none => 0 | some p => p.2 := by
      intro e a
      by_cases he : e == 0
      · simp [stepSum, decodeLSlot, he]
      · by_cases hbit : (e >>> 22) % 2 = 0
        · simp [stepSum, decodeLSlot, he, Nat.and_one_is_mod, hbit]
        · simp only [stepSum, decodeLSlot, he, Bool.false_eq_true, ↓reduceIte,
            Nat.and_one_is_mod, beq_iff_eq, hbit]; ring
    have hsp : ∀ (p : Nat × Int) (rs : List (Nat × Int)),
        sumPairs (p :: rs) = p.2 + sumPairs rs := fun ⟨_, _⟩ _ => sumPairs_cons _ _ _
    simp only [rowSumL, decodeLRow, unpack3LRows, hs, rowSumL_eq ws]
    cases decodeLSlot ((w >>> 62) &&& 0x7fffffff) <;>
      cases decodeLSlot ((w >>> 31) &&& 0x7fffffff) <;>
      cases decodeLSlot (w &&& 0x7fffffff) <;> simp [hsp] <;> ring

private theorem geom_pow_succ (B j : Nat) : 2 ^ (B * j) * 2 ^ B = 2 ^ (B * (j + 1)) := by
  rw [Nat.mul_add, Nat.mul_one, pow_add]

private theorem onesPoly_step (k : Nat) : onesPoly (k + 1) = 1 + onesPoly k * 2 ^ 54 := by
  change 1 + (onesPoly k <<< 54) = _; rw [Nat.shiftLeft_eq]

private theorem onesPoly_eq (n : Nat) : onesPoly n = ∑ k ∈ Finset.range n, 2 ^ (54 * k) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [onesPoly_step, ih, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_range_succ', mul_zero, pow_zero, add_comm]
    exact congrArg (1 + ·) (Finset.sum_congr rfl fun j _ => geom_pow_succ 54 j)

private theorem onesPoly_reflect :
    onesPoly 197 = ∑ k ∈ Finset.range 197, 2 ^ (54 * (196 - k)) := by
  rw [onesPoly_eq]
  have h : (∑ k ∈ Finset.range 197, 2 ^ (54 * k)) =
      ∑ k ∈ Finset.range 197, 2 ^ (54 * (197 - 1 - k)) :=
    (Finset.sum_range_reflect (fun k => 2 ^ (54 * k)) 197).symm
  rw [h]

private def lEntry (r : List Nat) (k : Nat) : ℤ := evalSparse k (decodeLRow r)
private def lShift (r : List Nat) (k : Nat) : Nat := ((shiftNat : ℤ) + lEntry r k).natAbs

private theorem evalSparse_natAbs_lt {lo : Nat} :
    ∀ xs, validSparseRowFrom lo xs = true → (∀ p ∈ xs, p.2.natAbs < 2 ^ 21) →
      ∀ k, (evalSparse k xs).natAbs < 2 ^ 21
  | [], _, _, _ => by simp
  | (c, v) :: rest, h, hb, k => by
    simp only [validSparseRowFrom_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hck : c = k
    · subst hck
      have h0 := evalSparse_eq_zero_of_lt rest h.2 c (Nat.lt_succ_self c)
      simpa [evalSparse_cons, h0] using hb (c, v) List.mem_cons_self
    · simp only [evalSparse_cons, beq_false_of_ne hck, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact evalSparse_natAbs_lt rest h.2 (fun p hp => hb p (List.mem_cons_of_mem _ hp)) k

private theorem lShift_bounds (r : List Nat) (hr : validLRow r = true) (k : Nat) :
    ((lShift r k : Nat) : ℤ) = (shiftNat : ℤ) + lEntry r k ∧ lShift r k < 2 ^ 23 := by
  obtain ⟨hv, hb⟩ := validLRowFrom_spec r 0 hr
  have hlt := evalSparse_natAbs_lt _ hv hb k
  change (evalSparse k (decodeLRow r)).natAbs < 2 ^ 21 at hlt
  have hge : (0 : ℤ) ≤ (shiftNat : ℤ) + lEntry r k := by
    rw [lEntry]; simp only [shiftNat]; omega
  refine ⟨Int.natAbs_of_nonneg hge, ?_⟩
  have hlt23 : (shiftNat : ℤ) + lEntry r k < 2 ^ 23 := by
    rw [lEntry]; simp only [shiftNat]; omega
  rw [lShift, ← Int.ofNat_lt, Int.natAbs_of_nonneg hge]
  exact hlt23

private def posPoly (rev : Bool) : List (Nat × Int) → Nat
  | [] => 0
  | (c, v) :: rest =>
    (if 0 ≤ v then v.natAbs * 2 ^ (54 * if rev then 196 - c else c) else 0) + posPoly rev rest

private def negPoly (rev : Bool) : List (Nat × Int) → Nat
  | [] => 0
  | (c, v) :: rest =>
    (if v < 0 then v.natAbs * 2 ^ (54 * if rev then 196 - c else c) else 0) + negPoly rev rest

private theorem stepPoly_slot (rev : Bool) (e p n : Nat) :
    let dP := match decodeLSlot e with
      | none => 0
      | some (c, v) => if 0 ≤ v then v.natAbs * 2 ^ (54 * if rev then 196 - c else c) else 0
    let dN := match decodeLSlot e with
      | none => 0
      | some (c, v) => if v < 0 then v.natAbs * 2 ^ (54 * if rev then 196 - c else c) else 0
    stepPoly rev e p n = (p + dP, n + dN) := by
  by_cases he : e == 0
  · simp [stepPoly, decodeLSlot, he]
  · simp only [stepPoly, decodeLSlot, he, Bool.false_eq_true, ↓reduceIte,
      Nat.and_one_is_mod, beq_iff_eq, Nat.shiftLeft_eq]
    by_cases h1 : (e >>> 22) % 2 = 0
    · have hnn : (0 : Int) ≤ ((e &&& 0x3fffff : Nat) : Int) := Int.natCast_nonneg _
      have hnl : ¬ (((e &&& 0x3fffff : Nat) : Int) < 0) := Int.not_lt.mpr hnn
      simp [h1, hnn, hnl]
    · rcases Nat.eq_zero_or_pos (e &&& 0x3fffff) with hv | hv
      · simp [h1, hv]
      · simp [h1, Nat.ne_of_gt hv]

private theorem sparsePolyAcc_eq (rev : Bool) :
    ∀ r pos neg, sparsePolyAcc rev r pos neg =
      baseShift + (pos + posPoly rev (decodeLRow r)) - (neg + negPoly rev (decodeLRow r))
  | [], pos, neg => by simp [sparsePolyAcc, decodeLRow, unpack3LRows, posPoly, negPoly]
  | w :: ws, pos, neg => by
    simp only [sparsePolyAcc, decodeLRow, unpack3LRows, stepPoly_slot, sparsePolyAcc_eq rev ws]
    cases decodeLSlot ((w >>> 62) &&& 0x7fffffff) <;>
      cases decodeLSlot ((w >>> 31) &&& 0x7fffffff) <;>
      cases decodeLSlot (w &&& 0x7fffffff) <;> simp [posPoly, negPoly, Nat.add_assoc]

private theorem sparsePolyAcc_eval (rev : Bool) (r : List Nat) (hr : validLRow r = true) :
    sparsePolyAcc rev r 0 0 =
      ∑ k ∈ Finset.range 197, lShift r k * 2 ^ (54 * if rev then 196 - k else k) := by
  rw [sparsePolyAcc_eq rev r 0 0, zero_add, zero_add]
  obtain ⟨hv, _⟩ := validLRowFrom_spec r 0 hr
  have hmem197 : ∀ p ∈ decodeLRow r, p.1 < 197 := fun p hp => (validSparseRowFrom_mem _ hv p hp).2
  have hdiff : ∀ xs : List (Nat × Int), (∀ p ∈ xs, p.1 < 197) →
      ((posPoly rev xs : Int) - (negPoly rev xs : Int)) =
        ∑ k ∈ Finset.range 197,
          evalSparse k xs * (2 ^ (54 * if rev then 196 - k else k) : Int) := by
    intro xs hxs
    induction xs with
    | nil => simp [posPoly, negPoly]
    | cons p rest ih =>
      rcases p with ⟨c, v⟩
      have hc : c < 197 := hxs (c, v) List.mem_cons_self
      have ih' := ih fun q hq => hxs q (List.mem_cons_of_mem _ hq)
      simp only [posPoly, negPoly, evalSparse_cons, add_mul, Finset.sum_add_distrib, beq_iff_eq,
        eq_comm (a := c)]
      have hterm : ∑ k ∈ Finset.range 197,
          (if k = c then v else 0) * (2 ^ (54 * if rev then 196 - k else k) : Int) =
          v * (2 ^ (54 * if rev then 196 - c else c) : Int) := by
        have hcongr : ∀ k ∈ Finset.range 197,
            (if k = c then v else 0) * (2 ^ (54 * if rev then 196 - k else k) : Int) =
            if k = c then v * (2 ^ (54 * if rev then 196 - c else c) : Int) else 0 := by
          intro k _; by_cases hkc : k = c <;> simp [hkc]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
        simp [hc]
      rw [hterm, ← ih']
      have hp_fac : (if 0 ≤ v then v.natAbs * 2 ^ (54 * if rev then 196 - c else c) else 0) =
          (if 0 ≤ v then v.natAbs else 0) * 2 ^ (54 * if rev then 196 - c else c) := by
        split_ifs <;> simp
      have hn_fac : (if v < 0 then v.natAbs * 2 ^ (54 * if rev then 196 - c else c) else 0) =
          (if v < 0 then v.natAbs else 0) * 2 ^ (54 * if rev then 196 - c else c) := by
        split_ifs <;> simp
      have hsub : ((if 0 ≤ v then v.natAbs * 2 ^ (54 * if rev then 196 - c else c) else 0 : Nat) :
          Int) -
          ((if v < 0 then v.natAbs * 2 ^ (54 * if rev then 196 - c else c) else 0 : Nat) :
            Int) = v * (2 ^ (54 * if rev then 196 - c else c) : Int) := by
        rw [hp_fac, hn_fac, Int.natCast_mul, Int.natCast_mul, ← sub_mul]
        congr 1; split_ifs <;> omega
      rw [Int.natCast_add, Int.natCast_add]
      linarith [hsub, ih']
  have hbase : baseShift =
      ∑ k ∈ Finset.range 197, shiftNat * 2 ^ (54 * if rev then 196 - k else k) := by
    change shiftNat * onesPoly 197 = _
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte, onesPoly_eq, Finset.mul_sum]
    · simp only [↓reduceIte, onesPoly_reflect, Finset.mul_sum]
  have hint : ((baseShift + posPoly rev (decodeLRow r) : Nat) : Int) -
      (negPoly rev (decodeLRow r) : Int) =
      ((∑ k ∈ Finset.range 197,
        lShift r k * 2 ^ (54 * if rev then 196 - k else k) : Nat) : Int) := by
    rw [Int.natCast_add, add_sub_assoc, hdiff _ hmem197, hbase]
    push_cast; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(lShift_bounds r hr k).1, lEntry]; ring
  omega

private theorem getD_append_right_len {α : Type*} (d : α) :
    ∀ (xs ys : List α), (xs ++ ys).getD xs.length d = ys.getD 0 d
  | [], _ => rfl
  | _ :: xs, ys => getD_append_right_len d xs ys

private def packQAuxShift (s : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | q :: qs, acc => packQAuxShift s qs ((acc <<< s) + q)

private theorem packQAux_eq_shift :
    ∀ (ys : List Nat) acc, packQAux ys acc = packQAuxShift (54 * 393) ys acc
  | [], _ => rfl
  | _ :: ys, _ => packQAux_eq_shift ys _

private theorem packQAuxShift_spec (s : Nat) : ∀ (ys : List Nat) acc,
    packQAuxShift s ys acc =
      acc * 2 ^ (s * ys.length) +
        ∑ j ∈ Finset.range ys.length, ys.reverse.getD j 0 * 2 ^ (s * j)
  | [], acc => by simp [packQAuxShift]
  | y :: ys, acc => by
    rw [packQAuxShift, packQAuxShift_spec s ys ((acc <<< s) + y), Nat.shiftLeft_eq]
    simp only [List.length_cons, List.reverse_cons, Finset.sum_range_succ]
    have hget_last : (ys.reverse ++ [y]).getD ys.length 0 = y := by
      have hlen : ys.reverse.length = ys.length := List.length_reverse
      rw [← hlen]; exact getD_append_right_len 0 ys.reverse [y]
    have hget_lt : ∀ j ∈ Finset.range ys.length,
        ys.reverse.getD j 0 = (ys.reverse ++ [y]).getD j 0 := fun j hj => by
      have hj' : j < ys.length := Finset.mem_range.mp hj
      have hjr : j < ys.reverse.length := by simp [hj']
      have hlen' : j < (ys.reverse ++ [y]).length := by simp; omega
      rw [getD_eq_getElem _ _ hjr, getD_eq_getElem _ _ hlen', List.getElem_append_left hjr]
    rw [hget_last]
    have hsum_congr : (∑ j ∈ Finset.range ys.length, ys.reverse.getD j 0 * 2 ^ (s * j)) =
        ∑ j ∈ Finset.range ys.length, (ys.reverse ++ [y]).getD j 0 * 2 ^ (s * j) :=
      Finset.sum_congr rfl fun j hj => by rw [hget_lt j hj]
    rw [hsum_congr, Nat.mul_add, Nat.mul_one, pow_add]; ring

private theorem packQAux_spec (ys : List Nat) (acc : Nat) :
    packQAux ys acc =
      acc * 2 ^ (54 * 393 * ys.length) +
        ∑ j ∈ Finset.range ys.length, ys.reverse.getD j 0 * 2 ^ (54 * 393 * j) :=
  (packQAux_eq_shift ys acc).trans (packQAuxShift_spec (54 * 393) ys acc)

private theorem div_pow_add_mod (x a b E : Nat) (hE : a + b = E) :
    ((x >>> a) / 2 ^ b) % 2 ^ 54 = (x / 2 ^ E) % 2 ^ 54 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add, hE]

private theorem p_mul_qAll_limb (lRows : List (List Nat)) (hl_len : lRows.length = 197)
    (hl_valid : ∀ r ∈ lRows, validLRow r = true) (i j₀ : Fin 197) :
    let qAll := packQAux (lRows.map (fun r => sparsePolyAcc true r 0 0)).reverse 0
    let p := sparsePolyAcc false (lRows.getD i.val []) 0 0
    let dot := ∑ k ∈ Finset.range 197,
      lShift (lRows.getD i.val []) k * lShift (lRows.getD j₀.val []) k
    (((p * qAll) >>> (54 * 196)) / 2 ^ (54 * 393 * j₀.val)) % 2 ^ 54 = dot := by
  intro qAll p dot
  have hrow_v : ∀ r : Fin 197, validLRow (lRows.getD r.val []) = true := fun r =>
    hl_valid _ (by
      rw [getD_eq_getElem _ _ (by rw [hl_len]; exact r.isLt)]; exact List.getElem_mem _)
  let u := lShift (lRows.getD i.val [])
  let v (j r : Nat) : Nat := lShift (lRows.getD j []) r
  have hu : ∀ k, u k < 2 ^ 23 := fun k => (lShift_bounds _ (hrow_v i) k).2
  have hv : ∀ j r, j < 197 → v j r < 2 ^ 23 := fun j r hj =>
    (lShift_bounds _ (hrow_v ⟨j, hj⟩) r).2
  have hp_eq : p = ∑ k ∈ Finset.range 197, u k * 2 ^ (54 * k) :=
    sparsePolyAcc_eval false _ (hrow_v i)
  have hqAll_eq : qAll = ∑ j ∈ Finset.range 197,
      (∑ r ∈ Finset.range 197, v j r * 2 ^ (54 * (196 - r))) * 2 ^ (54 * 393 * j) := by
    dsimp only [qAll]
    rw [packQAux_spec]; simp only [List.length_reverse, List.length_map, hl_len,
      List.reverse_reverse, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [getD_eq_getElem _ _ (by simp [hl_len, hj']), List.getElem_map,
      ← getD_eq_getElem _ _ (by rw [hl_len]; exact hj'),
      sparsePolyAcc_eval true _ (hrow_v ⟨j, hj'⟩)]
    simp only [↓reduceIte]; rfl
  let E : Nat := 393 * j₀.val + 196
  let exp (j k r : Nat) : Nat := 393 * j + 196 + k - r
  let loSum := ∑ j ∈ Finset.range 197, ∑ k ∈ Finset.range 197, ∑ r ∈ Finset.range 197,
    if exp j k r < E then u k * v j r * 2 ^ (54 * exp j k r) else 0
  let hiSum := ∑ j ∈ Finset.range 197, ∑ k ∈ Finset.range 197, ∑ r ∈ Finset.range 197,
    if E < exp j k r then u k * v j r * 2 ^ (54 * (exp j k r - (E + 1))) else 0
  have hprod : p * qAll = loSum + (dot + hiSum * 2 ^ 54) * 2 ^ (54 * E) := by
    rw [hp_eq, hqAll_eq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hreassoc :
        (∑ j ∈ Finset.range 197, ∑ k ∈ Finset.range 197,
          u k * 2 ^ (54 * k) *
            ((∑ r ∈ Finset.range 197, v j r * 2 ^ (54 * (196 - r))) * 2 ^ (54 * 393 * j))) =
        ∑ j ∈ Finset.range 197, ∑ k ∈ Finset.range 197, ∑ r ∈ Finset.range 197,
          u k * 2 ^ (54 * k) * (v j r * 2 ^ (54 * (196 - r)) * 2 ^ (54 * 393 * j)) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
    rw [hreassoc]
    have hsplit : ∀ j ∈ Finset.range 197, ∀ k ∈ Finset.range 197, ∀ r ∈ Finset.range 197,
        u k * 2 ^ (54 * k) * (v j r * 2 ^ (54 * (196 - r)) * 2 ^ (54 * 393 * j)) =
        (if exp j k r < E then u k * v j r * 2 ^ (54 * exp j k r) else 0) +
        (if exp j k r = E then u k * v j r * 2 ^ (54 * E) else 0) +
        (if E < exp j k r then
          u k * v j r * 2 ^ (54 * (exp j k r - (E + 1))) * 2 ^ (54 * (E + 1)) else 0) := by
      intro j _ k _ r hr; have hr' := Finset.mem_range.mp hr
      have hpow_eq : u k * 2 ^ (54 * k) * (v j r * 2 ^ (54 * (196 - r)) * 2 ^ (54 * 393 * j)) =
          u k * v j r * 2 ^ (54 * exp j k r) := by
        have h1 : 54 * k + 54 * (196 - r) + 54 * 393 * j = 54 * exp j k r := by simp [exp]; omega
        rw [← h1, pow_add, pow_add]; ring
      rw [hpow_eq]
      rcases lt_trichotomy (exp j k r) E with hlt | heq | hgt
      · simp [hlt, Nat.ne_of_lt hlt, Nat.not_lt_of_gt hlt]
      · simp [heq]
      · simp only [hgt, Nat.ne_of_gt hgt, Nat.not_lt_of_gt hgt, ↓reduceIte, zero_add]
        rw [show 54 * exp j k r = 54 * (exp j k r - (E + 1)) + 54 * (E + 1) by omega, pow_add,
          ← mul_assoc]
    have hsum3 :
        (∑ j ∈ Finset.range 197, ∑ k ∈ Finset.range 197, ∑ r ∈ Finset.range 197,
          u k * 2 ^ (54 * k) * (v j r * 2 ^ (54 * (196 - r)) * 2 ^ (54 * 393 * j))) =
        (∑ j ∈ Finset.range 197, ∑ k ∈ Finset.range 197, ∑ r ∈ Finset.range 197,
          ((if exp j k r < E then u k * v j r * 2 ^ (54 * exp j k r) else 0) +
           (if exp j k r = E then u k * v j r * 2 ^ (54 * E) else 0) +
           (if E < exp j k r then
             u k * v j r * 2 ^ (54 * (exp j k r - (E + 1))) * 2 ^ (54 * (E + 1)) else 0))) :=
      Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk =>
        Finset.sum_congr rfl fun r hr => hsplit j hj k hk r hr
    rw [hsum3]
    simp only [Finset.sum_add_distrib]
    have hmid :
        (∑ j ∈ Finset.range 197, ∑ k ∈ Finset.range 197, ∑ r ∈ Finset.range 197,
          if exp j k r = E then u k * v j r * 2 ^ (54 * E) else 0) =
        dot * 2 ^ (54 * E) := by
      have hiff : ∀ j ∈ Finset.range 197, ∀ k ∈ Finset.range 197, ∀ r ∈ Finset.range 197,
          (if exp j k r = E then u k * v j r * 2 ^ (54 * E) else 0) =
          if j = j₀.val then if r = k then u k * v j₀.val k * 2 ^ (54 * E) else 0 else 0 := by
        intro j _ k hk r hr
        have hk' := Finset.mem_range.mp hk; have hr' := Finset.mem_range.mp hr
        have heq : exp j k r = E ↔ j = j₀.val ∧ r = k := by
          simp only [exp, E]; omega
        by_cases hj0 : j = j₀.val <;> by_cases hrk : r = k
        · have h1 : exp j k r = E := heq.mpr ⟨hj0, hrk⟩
          simp only [h1, ↓reduceIte]; simp only [hj0, hrk, ↓reduceIte]
        · have hne : exp j k r ≠ E := fun h => hrk (heq.mp h).2
          simp only [hne, ↓reduceIte]; simp only [hj0, hrk, ↓reduceIte]
        · have hne : exp j k r ≠ E := fun h => hj0 (heq.mp h).1
          simp only [hne, ↓reduceIte, hj0]
        · have hne : exp j k r ≠ E := fun h => hj0 (heq.mp h).1
          simp only [hne, ↓reduceIte, hj0]
      rw [Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk =>
        Finset.sum_congr rfl fun r hr => hiff j hj k hk r hr]
      have hsum_r : ∀ j ∈ Finset.range 197, ∀ k ∈ Finset.range 197,
          (∑ r ∈ Finset.range 197,
            if j = j₀.val then if r = k then u k * v j₀.val k * 2 ^ (54 * E) else 0 else 0) =
          if j = j₀.val then u k * v j₀.val k * 2 ^ (54 * E) else 0 := by
        intro j _ k hk
        by_cases hj : j = j₀.val
        · simp only [hj, ↓reduceIte]; rw [Finset.sum_ite_eq']; simp [Finset.mem_range.mp hk]
        · simp [hj]
      rw [Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => hsum_r j hj k hk]
      have hcollapse : ∀ j ∈ Finset.range 197,
          (∑ k ∈ Finset.range 197,
            if j = j₀.val then u k * v j₀.val k * 2 ^ (54 * E) else 0) =
          if j = j₀.val then dot * 2 ^ (54 * E) else 0 := by
        intro j _
        by_cases hj : j = j₀.val
        · simp only [hj, ↓reduceIte, dot, Finset.sum_mul]; rfl
        · simp [hj]
      rw [Finset.sum_congr rfl hcollapse, Finset.sum_ite_eq']
      simp [j₀.isLt]
    have hhi :
        (∑ j ∈ Finset.range 197, ∑ k ∈ Finset.range 197, ∑ r ∈ Finset.range 197,
          if E < exp j k r then
            u k * v j r * 2 ^ (54 * (exp j k r - (E + 1))) * 2 ^ (54 * (E + 1)) else 0) =
        hiSum * 2 ^ 54 * 2 ^ (54 * E) := by
      have hf : ∀ j k r,
          (if E < exp j k r then
            u k * v j r * 2 ^ (54 * (exp j k r - (E + 1))) * 2 ^ (54 * (E + 1)) else 0) =
          (if E < exp j k r then u k * v j r * 2 ^ (54 * (exp j k r - (E + 1))) else 0) *
            (2 ^ 54 * 2 ^ (54 * E)) := fun j k r => by
        split_ifs
        · rw [show 54 * (E + 1) = 54 + 54 * E by omega, pow_add 2 54, ← mul_assoc]
        · simp
      simp_rw [hf, ← Finset.sum_mul]
      simp [hiSum, mul_assoc]
    rw [hmid, hhi, add_assoc, ← add_mul]
  have hlo_lt : loSum < 2 ^ (54 * E) := by
    have hE2 : 2 ≤ E := by simp [E]
    have hbound : ∀ j ∈ Finset.range 197, ∀ k ∈ Finset.range 197, ∀ r ∈ Finset.range 197,
        (if exp j k r < E then u k * v j r * 2 ^ (54 * exp j k r) else 0) ≤
        (if j = j₀.val then if k + 1 = r then 2 ^ 46 * 2 ^ (54 * (E - 1)) else 0 else 0) +
        (if exp j k r ≤ E - 2 then 2 ^ 46 * 2 ^ (54 * (E - 2)) else 0) := by
      intro j hj k hk r hr
      have hj' := Finset.mem_range.mp hj
      have hk' := Finset.mem_range.mp hk
      have hr' := Finset.mem_range.mp hr
      have huv : u k * v j r ≤ 2 ^ 46 := Nat.le_of_lt (by
        have := Nat.mul_lt_mul'' (hu k) (hv j r hj'); simpa using this)
      by_cases hlt : exp j k r < E
      · by_cases h1 : exp j k r = E - 1
        · have he1 : j = j₀.val ∧ k + 1 = r := by simp only [exp, E] at h1; omega
          simp only [hlt, ↓reduceIte]
          rw [h1]
          simp only [he1.1, he1.2, ↓reduceIte]
          rw [he1.1] at huv
          exact Nat.le_add_right_of_le (Nat.mul_le_mul_right _ huv)
        · have he2 : exp j k r ≤ E - 2 := by omega
          simp only [hlt, ↓reduceIte, he2]
          refine Nat.le_add_left_of_le (Nat.mul_le_mul huv ?_)
          exact Nat.pow_le_pow_right (by decide) (by omega)
      · simp [hlt]
    have hsum_le : loSum ≤
        (∑ j ∈ Finset.range 197, ∑ k ∈ Finset.range 197, ∑ r ∈ Finset.range 197,
          if j = j₀.val then if k + 1 = r then 2 ^ 46 * 2 ^ (54 * (E - 1)) else 0 else 0) +
        (∑ j ∈ Finset.range 197, ∑ k ∈ Finset.range 197, ∑ r ∈ Finset.range 197,
          if exp j k r ≤ E - 2 then 2 ^ 46 * 2 ^ (54 * (E - 2)) else 0) := by
      calc loSum
          ≤ ∑ j ∈ Finset.range 197, ∑ k ∈ Finset.range 197, ∑ r ∈ Finset.range 197,
              ((if j = j₀.val then if k + 1 = r then 2 ^ 46 * 2 ^ (54 * (E - 1)) else 0 else 0) +
               (if exp j k r ≤ E - 2 then 2 ^ 46 * 2 ^ (54 * (E - 2)) else 0)) :=
            Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk =>
              Finset.sum_le_sum fun r hr => hbound j hj k hk r hr
        _ = _ := by simp only [Finset.sum_add_distrib]
    have hb1 : (∑ j ∈ Finset.range 197, ∑ k ∈ Finset.range 197, ∑ r ∈ Finset.range 197,
        if j = j₀.val then if k + 1 = r then 2 ^ 46 * 2 ^ (54 * (E - 1)) else 0 else 0) ≤
        197 * (2 ^ 46 * 2 ^ (54 * (E - 1))) := by
      have hi1 : ∀ j ∈ Finset.range 197,
          (∑ k ∈ Finset.range 197, ∑ r ∈ Finset.range 197,
            if j = j₀.val then if k + 1 = r then 2 ^ 46 * 2 ^ (54 * (E - 1)) else 0 else 0) ≤
          if j = j₀.val then 197 * (2 ^ 46 * 2 ^ (54 * (E - 1))) else 0 := by
        intro j _
        by_cases hj : j = j₀.val
        · simp only [hj, ↓reduceIte]
          have hinner : ∀ k ∈ Finset.range 197,
              (∑ r ∈ Finset.range 197, if k + 1 = r then 2 ^ 46 * 2 ^ (54 * (E - 1)) else 0) ≤
              2 ^ 46 * 2 ^ (54 * (E - 1)) := fun k _ => by
            have hflip : (∑ r ∈ Finset.range 197,
                if k + 1 = r then 2 ^ 46 * 2 ^ (54 * (E - 1)) else 0) =
                ∑ r ∈ Finset.range 197,
                  if r = k + 1 then 2 ^ 46 * 2 ^ (54 * (E - 1)) else 0 :=
              Finset.sum_congr rfl fun r _ => by simp only [eq_comm]
            rw [hflip, Finset.sum_ite_eq']
            split_ifs <;> simp
          calc (∑ k ∈ Finset.range 197, ∑ r ∈ Finset.range 197,
                if k + 1 = r then 2 ^ 46 * 2 ^ (54 * (E - 1)) else 0)
              ≤ ∑ _k ∈ Finset.range 197, 2 ^ 46 * 2 ^ (54 * (E - 1)) :=
                Finset.sum_le_sum hinner
            _ = 197 * (2 ^ 46 * 2 ^ (54 * (E - 1))) := by simp
        · simp [hj]
      refine le_trans (Finset.sum_le_sum hi1) ?_
      rw [Finset.sum_ite_eq']; simp [j₀.isLt]
    have hb2 : (∑ j ∈ Finset.range 197, ∑ k ∈ Finset.range 197, ∑ r ∈ Finset.range 197,
        if exp j k r ≤ E - 2 then 2 ^ 46 * 2 ^ (54 * (E - 2)) else 0) <
        2 ^ 46 * 2 ^ (54 * (E - 1)) := by
      have hle : (∑ j ∈ Finset.range 197, ∑ k ∈ Finset.range 197, ∑ r ∈ Finset.range 197,
          if exp j k r ≤ E - 2 then 2 ^ 46 * 2 ^ (54 * (E - 2)) else 0) ≤
          197 * 197 * 197 * 2 ^ 46 * 2 ^ (54 * (E - 2)) := by
        calc (∑ j ∈ Finset.range 197, ∑ k ∈ Finset.range 197, ∑ r ∈ Finset.range 197,
              if exp j k r ≤ E - 2 then 2 ^ 46 * 2 ^ (54 * (E - 2)) else 0)
            ≤ ∑ _j ∈ Finset.range 197, ∑ _k ∈ Finset.range 197, ∑ _r ∈ Finset.range 197,
                (2 ^ 46 * 2 ^ (54 * (E - 2))) :=
              Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
                Finset.sum_le_sum fun r _ => by split_ifs <;> simp
          _ = 197 * 197 * 197 * 2 ^ 46 * 2 ^ (54 * (E - 2)) := by
              simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
      have hpow : 197 * 197 * 197 * 2 ^ 46 * 2 ^ (54 * (E - 2)) <
          2 ^ 46 * 2 ^ (54 * (E - 1)) := by
        rw [show 54 * (E - 1) = 54 + 54 * (E - 2) by omega, pow_add]
        have hlt : 197 * 197 * 197 < 2 ^ 54 := by decide
        have hpos : 0 < 2 ^ 46 * 2 ^ (54 * (E - 2)) :=
          Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (by decide))
        calc 197 * 197 * 197 * 2 ^ 46 * 2 ^ (54 * (E - 2))
            = (197 * 197 * 197) * (2 ^ 46 * 2 ^ (54 * (E - 2))) := by ring
          _ < 2 ^ 54 * (2 ^ 46 * 2 ^ (54 * (E - 2))) := Nat.mul_lt_mul_of_pos_right hlt hpos
          _ = _ := by ring
      exact lt_of_le_of_lt hle hpow
    have hpowE : 198 * (2 ^ 46 * 2 ^ (54 * (E - 1))) ≤ 2 ^ (54 * E) := by
      rw [show 54 * E = 54 + 54 * (E - 1) by omega, pow_add]
      have h198 : 198 * 2 ^ 46 ≤ 2 ^ 54 := by decide
      calc 198 * (2 ^ 46 * 2 ^ (54 * (E - 1)))
          = (198 * 2 ^ 46) * 2 ^ (54 * (E - 1)) := by ring
        _ ≤ 2 ^ 54 * 2 ^ (54 * (E - 1)) := Nat.mul_le_mul_right _ h198
    omega
  have hdot_lt : dot < 2 ^ 54 := by
    have h1 : dot ≤ ∑ _k ∈ Finset.range 197, (2 ^ 46 - 1) := Finset.sum_le_sum fun k _ =>
      Nat.le_pred_of_lt (by have := Nat.mul_lt_mul'' (hu k) (hv j₀.val k j₀.isLt); simpa using this)
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
    exact lt_of_le_of_lt h1 (by decide)
  rw [div_pow_add_mod _ _ _ (54 * E) (by simp [E]; omega), hprod,
    Nat.add_mul_div_right _ _ (Nat.one_le_pow _ _ (by decide)),
    Nat.div_eq_of_lt hlo_lt, zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hdot_lt]


private theorem treeExtract_spec : ∀ len x off (d : Nat → Nat) acc,
    (∀ k < len, (x / 2 ^ (54 * 393 * k)) % 2 ^ 54 = d (off + k)) →
    treeExtract len x acc = (List.range len).map (fun k => d (off + k)) ++ acc
  | 0, _, _, _, acc, _ => by simp [treeExtract]
  | 1, x, off, d, acc, hx => by
    have h0 := hx 0 (by decide)
    simp only [treeExtract, Nat.reduceLeDiff, ↓reduceDIte, one_ne_zero, ↓reduceIte,
      Bmask, Nat.and_two_pow_sub_one_eq_mod, List.range_one, List.map_singleton,
      List.singleton_append]
    simpa using h0
  | len + 2, x, off, d, acc, hx => by
    have hnot : ¬ (len + 2 ≤ 1) := by omega
    set half := (len + 2) / 2
    set sh := 54 * 393 * half
    set hi := x >>> sh
    set lo := x - (hi <<< sh)
    have hhi_eq : hi = x / 2 ^ sh := Nat.shiftRight_eq_div_pow x sh
    have hlo_eq : lo = x % 2 ^ sh := by
      have hdiv := Nat.div_add_mod x (2 ^ sh)
      rw [mul_comm] at hdiv
      have hsub : lo = x - (x / 2 ^ sh) * 2 ^ sh := by simp [lo, hhi_eq, Nat.shiftLeft_eq]
      omega
    have ih_hi := treeExtract_spec (len + 2 - half) hi (off + half) d acc fun k hk => by
      rw [hhi_eq, Nat.div_div_eq_div_mul, ← pow_add,
        show sh + 54 * 393 * k = 54 * 393 * (half + k) by omega,
        hx (half + k) (by omega), Nat.add_assoc]
    have ih_lo := treeExtract_spec half lo off d (treeExtract (len + 2 - half) hi acc)
      fun k hk => by
      rw [hlo_eq]
      have hdiv : sh = 54 * 393 * k + (54 + 54 * (393 * (half - k) - 1)) := by
        have hk1 : 1 ≤ half - k := by omega
        have : 393 * (half - k) ≥ 1 := by omega
        omega
      rw [hdiv, pow_add (2 : Nat), pow_add (2 : Nat) 54, Nat.mod_mul_right_div_self,
        Nat.mod_mul_right_mod _ _]
      exact hx k (by omega)
    rw [treeExtract]; simp only [hnot, ↓reduceDIte]
    rw [ih_lo, ih_hi, ← List.append_assoc]
    congr 1
    have hrange : List.range half ++ (List.range (len + 2 - half)).map (fun k => half + k) =
        List.range (len + 2) := by
      have : len + 2 = half + (len + 2 - half) := by omega
      conv_rhs => rw [this, List.range_add]
    conv_rhs => rw [← hrange]
    rw [List.map_append]
    congr 1
    simp only [List.map_map]
    exact List.map_congr_left fun k _ => by simp [Nat.add_assoc]

private theorem checkRowAux_diag_of_lt (i : Nat) (rsi : Int) :
    ∀ (dots : List Nat) (rs : List Int) (kps : List (Nat × Int)) j diag0 off0,
      i < j → (checkRowAux i rsi j dots rs kps diag0 off0).1 = diag0
  | [], _, _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _, _ => rfl
  | _ :: dots, _ :: rs, kps, j, diag0, off0, hlt => by
    have hne : (j == i) = false := beq_false_of_ne (by omega)
    simp only [checkRowAux, hne, Bool.false_eq_true, ↓reduceIte]
    exact checkRowAux_diag_of_lt i rsi dots rs _ (j + 1) diag0 _ (by omega)

private theorem checkRowAux_spec (i : Nat) (rsi : Int) (dotFn : Nat → Nat)
    (rsFn kFn : Nat → Int) :
    ∀ (dots : List Nat) (rs : List Int) (kps : List (Nat × Int)) j
      (diag0 : Int) (off0 : Nat),
      dots.length = rs.length →
      (∀ t (ht : t < dots.length), dots[t] = dotFn (j + t)) →
      (∀ t (ht : t < rs.length), rs[t] = rsFn (j + t)) →
      validSparseRowFrom j kps = true →
      (∀ c, j ≤ c → c < j + dots.length → evalSparse c kps = kFn c) →
      let (diag, off) := checkRowAux i rsi j dots rs kps diag0 off0
      let deltaFn := fun t =>
        q2 * kFn t - ((dotFn t : Int) - (shiftNat : Int) * (rsi + rsFn t) - shiftSqTerm)
      (j ≤ i → i < j + dots.length → diag = deltaFn i) ∧
        off = off0 + ∑ t ∈ Finset.range dots.length,
          if j + t = i then 0 else (deltaFn (j + t)).natAbs
  | [], [], _, j, diag0, off0, _, _, _, _, _ => by
    simp only [List.length_nil, checkRowAux, Finset.range_zero, Finset.sum_empty]
    exact ⟨fun h1 h2 => by omega, rfl⟩
  | dot :: dots, rsj :: rs, kps, j, diag0, off0, hlen, hdots, hrs, hkps, hkfn => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hdot0 : dot = dotFn j := hdots 0 (by simp)
    have hrs0 : rsj = rsFn j := hrs 0 (by simp)
    have hkj :
        (match kps with
          | (kc, kv) :: krest => if kc == j then (kv, krest) else (0, kps) | [] => (0, [])).1 =
            kFn j ∧
        let kps' := (match kps with
          | (kc, kv) :: krest => if kc == j then (kv, krest) else (0, kps) | [] => (0, [])).2
        validSparseRowFrom (j + 1) kps' = true ∧
          ∀ c, j + 1 ≤ c → c < j + 1 + dots.length → evalSparse c kps' = kFn c := by
      cases kps with
      | nil => exact ⟨by simpa using hkfn j (le_refl j) (by simp), validSparseRowFrom_nil (j + 1),
          fun c hc1 hc2 => hkfn c (by omega) (by simp; omega)⟩
      | cons p krest =>
        rcases p with ⟨kc, kv⟩
        simp only [validSparseRowFrom_cons, Bool.and_eq_true, decide_eq_true_eq] at hkps
        by_cases hcj : kc == j
        · have hcj' : kc = j := beq_iff_eq.mp hcj; subst hcj'
          have h0 := evalSparse_eq_zero_of_lt krest hkps.2 kc (Nat.lt_succ_self kc)
          have hk0 := hkfn kc (le_refl kc) (by simp)
          simp only [evalSparse_cons, beq_self_eq_true, ↓reduceIte, h0, add_zero] at hk0
          refine ⟨by simp [hk0], by simp [hkps.2], fun c hc1 hc2 => ?_⟩
          have hkc := hkfn c (by omega) (by simp; omega)
          simp only [evalSparse_cons, beq_false_of_ne (by omega : kc ≠ c), Bool.false_eq_true,
            ↓reduceIte, zero_add] at hkc
          simp [hkc]
        · have hne : kc ≠ j := fun e => hcj (beq_iff_eq.mpr e)
          have hge : j + 1 ≤ kc := by omega
          have hvalid_orig : validSparseRowFrom (j + 1) ((kc, kv) :: krest) = true := by
            simp [hge, hkps.1.2, hkps.2]
          have h0 := evalSparse_eq_zero_of_lt ((kc, kv) :: krest) hvalid_orig j (Nat.lt_succ_self j)
          have hkj0 := hkfn j (le_refl j) (by simp)
          rw [h0] at hkj0
          refine ⟨by simp [hcj, hkj0], by simp [hcj, hge, hkps.1.2, hkps.2],
            fun c hc1 hc2 => ?_⟩
          simp [hcj, hkfn c (by omega) (by simp; omega)]
    obtain ⟨hkval, hkps', hkfn'⟩ := hkj
    set res := match kps with
      | (kc, kv) :: krest => if kc == j then (kv, krest) else (0, kps) | [] => (0, [])
    set diag1 := if j == i then
      q2 * res.1 - ((dot : Int) - (shiftNat : Int) * (rsi + rsj) - shiftSqTerm) else diag0
    set off1 := if j == i then off0 else
      off0 + Int.natAbs (q2 * res.1 - ((dot : Int) - (shiftNat : Int) * (rsi + rsj) - shiftSqTerm))
    have ih := checkRowAux_spec i rsi dotFn rsFn kFn dots rs res.2 (j + 1) diag1 off1 hlen
      (fun t ht => by
        simpa [Nat.add_assoc, Nat.add_comm 1] using hdots (t + 1) (Nat.succ_lt_succ ht))
      (fun t ht => by
        simpa [Nat.add_assoc, Nat.add_comm 1] using hrs (t + 1) (Nat.succ_lt_succ ht))
      hkps' hkfn'
    have hsplit : checkRowAux i rsi j (dot :: dots) (rsj :: rs) kps diag0 off0 =
        checkRowAux i rsi (j + 1) dots rs res.2 diag1 off1 := by
      simp only [checkRowAux, res, diag1, off1]; split_ifs <;> rfl
    rw [hsplit]
    obtain ⟨ih_d, ih_o⟩ := ih
    refine ⟨fun h1 h2 => ?_, ?_⟩
    · by_cases hji : j = i
      · subst hji
        rw [checkRowAux_diag_of_lt _ _ _ _ _ _ _ _ (Nat.lt_succ_self j)]
        simp [diag1, hdot0, hrs0, hkval]
      · exact ih_d (by omega) (by simp only [List.length_cons] at h2; omega)
    · rw [ih_o, List.length_cons, Finset.sum_range_succ']
      dsimp only
      have hcongr : (∑ t ∈ Finset.range dots.length,
          if j + 1 + t = i then 0
          else (q2 * kFn (j + 1 + t) - ((dotFn (j + 1 + t) : Int) -
            (shiftNat : Int) * (rsi + rsFn (j + 1 + t)) - shiftSqTerm)).natAbs) =
          ∑ t ∈ Finset.range dots.length,
            if j + (t + 1) = i then 0
            else (q2 * kFn (j + (t + 1)) - ((dotFn (j + (t + 1)) : Int) -
              (shiftNat : Int) * (rsi + rsFn (j + (t + 1))) - shiftSqTerm)).natAbs :=
        Finset.sum_congr rfl fun t _ => by simp only [show j + 1 + t = j + (t + 1) by omega]
      rw [hcongr]
      by_cases hji : j = i
      · simp [off1, hji]
      · simp only [off1, beq_false_of_ne hji, Bool.false_eq_true, ↓reduceIte, hji, hdot0, hrs0,
          hkval, Nat.add_zero]
        rw [Nat.add_assoc]; congr 1; exact Nat.add_comm _ _
  | [], _ :: _, _, _, _, _, hlen, _, _, _, _ | _ :: _, [], _, _, _, _, hlen, _, _, _, _ => by
    simp at hlen

public section

/-- Soundness of the Kronecker diagonal-dominance certificate: if `lRows` has length `197`,
every row passes `validLRow`, and `checkDiagDomCert lRows a.val = true`, then `khatBlockReal a`
is positive semidefinite. -/
theorem posSemidef_khatBlockReal_of_cert (a : Fin 4) (lRows : List (List Nat))
    (hl_len : lRows.length = 197) (hl_valid : ∀ r ∈ lRows, validLRow r)
    (hcert : checkDiagDomCert lRows a.val = true) : (khatBlockReal a).PosSemidef := by
  have hvalid : ∀ r ∈ lRows, validLRow r = true := fun r hr => hl_valid r hr
  have hrow_valid : ∀ i : Fin 197, validLRow (lRows.getD i.val []) = true := fun i =>
    hvalid _ (by rw [getD_eq_getElem _ _ (by rw [hl_len]; exact i.isLt)]; exact List.getElem_mem _)
  let LMat : Matrix (Fin 197) (Fin 197) ℝ :=
    Matrix.of fun i k => (lEntry (lRows.getD i.val []) k.val : ℝ)
  let ΔInt : Matrix (Fin 197) (Fin 197) ℤ := Matrix.of fun i j =>
    q2 * khatBlock a i j -
      ∑ k : Fin 197, lEntry (lRows.getD i.val []) k.val * lEntry (lRows.getD j.val []) k.val
  let Δ : Matrix (Fin 197) (Fin 197) ℝ := ΔInt.map Int.cast
  have hdd_int : ∀ i : Fin 197,
      (∑ j ∈ Finset.univ.erase i, (ΔInt i j).natAbs : Int) ≤ ΔInt i i := by
    obtain ⟨hklen, hkvalid, hkeval⟩ := khatRowsForBlock_spec a
    let qs := lRows.map (fun r => sparsePolyAcc true r 0 0)
    let qAll := packQAux qs.reverse 0
    let rowSums := lRows.map (fun r => rowSumL r 0)
    have hcert' : checkAllRows rowSums qAll 0 lRows rowSums (khatRowsForBlock a.val) = true :=
      hcert
    have hrs_sum : ∀ (t : Nat) (ht : t < 197),
        rowSumL (lRows.getD t []) 0 = ∑ k : Fin 197, lEntry (lRows.getD t []) k.val := by
      intro t ht
      rw [rowSumL_eq, zero_add]
      have hmem : ∀ p ∈ decodeLRow (lRows.getD t []), p.1 < 197 := fun p hp =>
        (validSparseRowFrom_mem _ (validLRowFrom_spec _ 0 (hrow_valid ⟨t, ht⟩)).1 p hp).2
      rw [← sum_evalSparse_eq_sumPairs _ hmem, ← Fin.sum_univ_eq_sum_range]
      rfl
    have hloop : ∀ (n : Nat) (lrs : List (List Nat)) (rsis : List Int)
        (krs : List (List (Nat × Int))),
        n + lrs.length = 197 → rsis.length = lrs.length → krs.length = lrs.length →
        (∀ t, t < lrs.length → lrs.getD t [] = lRows.getD (n + t) []) →
        (∀ t, t < rsis.length → rsis.getD t 0 = rowSums.getD (n + t) 0) →
        (∀ t, t < krs.length → krs.getD t [] = (khatRowsForBlock a.val).getD (n + t) []) →
        checkAllRows rowSums qAll n lrs rsis krs = true →
        ∀ i : Fin 197, n ≤ i.val →
          (∑ j ∈ Finset.univ.erase i, (ΔInt i j).natAbs : Int) ≤ ΔInt i i := by
      intro n lrs rsis krs
      induction lrs generalizing n rsis krs with
      | nil =>
        intro hn _ _ _ _ _ _ i hi
        simp only [List.length_nil, Nat.add_zero] at hn; omega
      | cons lr lrs ih =>
        intro hn hrs_len hk_len hlrs hrsis hkrs hchk i hi
        cases rsis with
        | nil => simp at hrs_len
        | cons rsi rsis =>
          cases krs with
          | nil => simp at hk_len
          | cons kr krs =>
            simp only [checkAllRows, Bool.and_eq_true, decide_eq_true_eq] at hchk
            by_cases hin : i.val = n
            · have hlr_eq : lr = lRows.getD i.val [] := by
                have h0 := hlrs 0 (by simp); simpa [hin] using h0
              have hrsi_eq : rsi = ∑ k : Fin 197, lEntry (lRows.getD i.val []) k.val := by
                have h1 := hrsis 0 (by simp)
                have hrs_len' : rowSums.length = 197 := by simp [rowSums, hl_len]
                have hget : rowSums.getD i.val 0 = rowSumL (lRows.getD i.val []) 0 := by
                  rw [getD_eq_getElem _ _ (by rw [hrs_len']; exact i.isLt),
                    getD_eq_getElem _ _ (by rw [hl_len]; exact i.isLt)]
                  simp [rowSums]
                have h1' : rsi = rowSums.getD i.val 0 := by simpa [hin] using h1
                rw [h1', hget]; exact hrs_sum i.val i.isLt
              have hkr_eq : kr = (khatRowsForBlock a.val).getD i.val [] := by
                have h2 := hkrs 0 (by simp); simpa [hin] using h2
              let dotFn (j : Nat) : Nat := if hj : j < 197 then
                ∑ k ∈ Finset.range 197,
                  lShift (lRows.getD i.val []) k * lShift (lRows.getD j []) k
                else 0
              let rsFn (j : Nat) : Int :=
                if hj : j < 197 then ∑ k : Fin 197, lEntry (lRows.getD j []) k.val else 0
              let kFn (j : Nat) : Int :=
                if hj : j < 197 then khatBlock a i ⟨j, hj⟩ else 0
              have hdots_eq :
                  treeExtract 197 ((sparsePolyAcc false lr 0 0 * qAll) >>> (54 * 196)) [] =
                    (List.range 197).map dotFn := by
                rw [treeExtract_spec 197 _ 0 dotFn [] fun k hk => ?_]
                · simp
                · rw [hlr_eq]
                  simpa [dotFn, hk] using p_mul_qAll_limb lRows hl_len hvalid i ⟨k, hk⟩
              have hrs_eq : ∀ t (ht : t < rowSums.length), rowSums[t] = rsFn t := by
                intro t ht; have ht' : t < 197 := by simpa [rowSums, hl_len] using ht
                simp only [rowSums, List.getElem_map, rsFn, ht', ↓reduceDIte]
                rw [← getD_eq_getElem _ _ (by rw [hl_len]; exact ht')]
                exact hrs_sum t ht'
              have haux := checkRowAux_spec i.val rsi dotFn rsFn kFn
                (treeExtract 197 ((sparsePolyAcc false lr 0 0 * qAll) >>> (54 * 196)) [])
                rowSums kr 0 0 0
                (by simp [hdots_eq, rowSums, hl_len])
                (fun t ht => by simp [hdots_eq])
                (fun t ht => by simpa using hrs_eq t ht)
                (hkr_eq ▸ hkvalid i)
                (fun c _ hc => by
                  have hc' : c < 197 := by simpa [hdots_eq] using hc
                  rw [hkr_eq]; simpa [kFn, hc'] using hkeval i ⟨c, hc'⟩)
              have hle := hchk.1
              rw [← hin, hdots_eq] at hle
              rw [hdots_eq] at haux
              simp only [List.length_map, List.length_range, zero_add] at haux
              have hdelta (j : Fin 197) :
                  q2 * kFn j.val -
                    ((dotFn j.val : Int) - (shiftNat : Int) * (rsi + rsFn j.val) - shiftSqTerm) =
                    ΔInt i j := by
                simp only [ΔInt, Matrix.of_apply, kFn, j.isLt, ↓reduceDIte, dotFn, rsFn,
                  hrsi_eq, shiftSqTerm]
                have hexp :
                    ((∑ k ∈ Finset.range 197,
                      lShift (lRows.getD i.val []) k * lShift (lRows.getD j.val []) k : Nat) :
                        Int) =
                    ∑ k : Fin 197, ((shiftNat : Int) + lEntry (lRows.getD i.val []) k.val) *
                      ((shiftNat : Int) + lEntry (lRows.getD j.val []) k.val) := by
                  rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [Nat.cast_mul, (lShift_bounds _ (hrow_valid i) k.val).1,
                    (lShift_bounds _ (hrow_valid j) k.val).1]
                rw [hexp]
                have hsum_exp :
                    (∑ k : Fin 197, ((shiftNat : Int) + lEntry (lRows.getD i.val []) k.val) *
                      ((shiftNat : Int) + lEntry (lRows.getD j.val []) k.val)) =
                    197 * (shiftNat : Int) * (shiftNat : Int) +
                      (shiftNat : Int) * ((∑ k : Fin 197, lEntry (lRows.getD i.val []) k.val) +
                        ∑ k : Fin 197, lEntry (lRows.getD j.val []) k.val) +
                      ∑ k : Fin 197,
                        lEntry (lRows.getD i.val []) k.val *
                          lEntry (lRows.getD j.val []) k.val := by
                  simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_const,
                    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
                    ← Finset.sum_mul]
                  ring
                rw [hsum_exp]; ring
              obtain ⟨hd_eq, ho_eq⟩ := haux
              have hdi := hd_eq (Nat.zero_le _) i.isLt
              rw [hdelta i] at hdi
              have hle' : ((∑ t ∈ Finset.range 197, if t = i.val then 0 else
                  (q2 * kFn t - ((dotFn t : Int) - (shiftNat : Int) *
                    (rsi + rsFn t) - shiftSqTerm)).natAbs : Nat) : Int) ≤ ΔInt i i := by
                rw [← ho_eq, ← hdi]; exact hle
              have hsum_eq : (∑ j ∈ Finset.univ.erase i, (ΔInt i j).natAbs) =
                  ∑ t ∈ Finset.range 197, if t = i.val then 0 else
                    (q2 * kFn t - ((dotFn t : Int) - (shiftNat : Int) *
                      (rsi + rsFn t) - shiftSqTerm)).natAbs := by
                rw [← Fin.sum_univ_eq_sum_range,
                  ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
                simp only [↓reduceIte, zero_add]
                refine Finset.sum_congr rfl fun j hj => ?_
                have hjne : j.val ≠ i.val := fun e => (Finset.mem_erase.mp hj).1 (Fin.ext e)
                simp [hjne, hdelta j]
              rw [← hsum_eq] at hle'
              simp only [Nat.cast_sum] at hle'
              exact hle'
            · refine ih (n + 1) rsis krs (by simp at hn; omega) (by simp at hrs_len; omega)
                (by simp at hk_len; omega)
                (fun t ht => by
                  simpa [Nat.add_assoc, Nat.add_comm 1, List.getD] using
                    hlrs (t + 1) (Nat.succ_lt_succ ht))
                (fun t ht => by
                  simpa [Nat.add_assoc, Nat.add_comm 1, List.getD] using
                    hrsis (t + 1) (Nat.succ_lt_succ ht))
                (fun t ht => by
                  simpa [Nat.add_assoc, Nat.add_comm 1, List.getD] using
                    hkrs (t + 1) (Nat.succ_lt_succ ht))
                hchk.2 i (by omega)
    exact fun i => hloop 0 lRows rowSums (khatRowsForBlock a.val) (by simp [hl_len])
      (by simp [rowSums]) (by simp [hklen, hl_len]) (fun t _ => by simp) (fun t _ => by simp)
      (fun t _ => by simp) hcert' i (Nat.zero_le _)
  have hΔ_symm : Δ.IsSymm := by
    ext i j
    simp only [Δ, ΔInt, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply]
    have hk : khatBlock a j i = khatBlock a i j := by
      have h1 := (khatBlockReal_isSymm a).apply i j
      simp only [khatBlockReal_apply, Int.cast_inj] at h1
      exact h1
    rw [hk]; congr 2; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hΔ_psd : Δ.PosSemidef := diagDom_posSemidef Δ hΔ_symm fun i => by
    have hi := hdd_int i
    have hcast : (∑ j ∈ Finset.univ.erase i, |Δ i j|) =
        ((∑ j ∈ Finset.univ.erase i, (ΔInt i j).natAbs : ℤ) : ℝ) := by
      simp only [Δ, Matrix.map_apply]
      push_cast
      rfl
    rw [hcast]; simp only [Δ, Matrix.map_apply]; exact Int.cast_le.mpr hi
  have hLL_psd : (LMat * LMatᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose LMat
  have hsum_eq : (q2 : ℝ) • khatBlockReal a = Δ + LMat * LMatᴴ := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Δ, ΔInt, LMat, Matrix.map_apply,
      Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
      khatBlockReal_apply]
    push_cast; ring
  have hscaled_psd : ((q2 : ℝ) • khatBlockReal a).PosSemidef := hsum_eq ▸ hΔ_psd.add hLL_psd
  have hinv : khatBlockReal a = (1 / (q2 : ℝ)) • ((q2 : ℝ) • khatBlockReal a) := by
    ext i j; simp only [Matrix.smul_apply, smul_eq_mul, q2]; ring
  rw [hinv]
  exact hscaled_psd.smul (by norm_num [q2])

end

end Papers.arxiv_2609_20690
