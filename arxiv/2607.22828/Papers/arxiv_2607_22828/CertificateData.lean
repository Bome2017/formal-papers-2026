module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gyula Károlyi, József Solymosi, "A
   Salem-Spencer-Type Construction for Large Subsets of Integer Grids with No Isosceles Right
   Triangles", arXiv:2607.22828, https://arxiv.org/abs/2607.22828v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22828.CarryFreeDiamond
public import Papers.arxiv_2607_22828.Defs

import Mathlib.Tactic.LinearCombination

/-!
# The Ordered 281-Point Certificate Data (`arXiv:2607.22828v1`)

This module encodes the exact ordered 281-point Gaussian-integer list `alphaEvolvePoints` from
Appendix `\ref{app:points}` of Gyula Károlyi and József Solymosi (`arXiv:2607.22828v1`) and
certifies its length, membership in the carry-free diamond `carryFreeDiamond 25`,
duplicate-freeness, and the IRT-peeling property (`isIRTPeelingOrder_alphaEvolvePoints`) under
standard Lean axioms.

## Main declarations

* `alphaEvolvePoints`: the 281-element ordered list in `GaussianInt`.
* `alphaEvolvePoints_length`: `alphaEvolvePoints.length = 281`.
* `alphaEvolvePoints_mem_carryFreeDiamond`: every entry lies in `carryFreeDiamond 25`.
* `alphaEvolvePoints_nodup`: all 281 entries are pairwise distinct.
* `isIRTPeelingOrder_alphaEvolvePoints`: `alphaEvolvePoints` is an IRT-peeling order.

## Source correspondence

* `main.tex` (Appendix `\ref{app:points}` and Proposition
  `\ref{prop:certificate}`): `alphaEvolvePoints`, `alphaEvolvePoints_length`,
  `alphaEvolvePoints_mem_carryFreeDiamond`, `alphaEvolvePoints_nodup`,
  `isIRTPeelingOrder_alphaEvolvePoints`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_22828

/-- The 281-point AlphaEvolve certificate partitioned into eight blocks (`[36, ..., 36, 29]`). -/
@[expose] def alphaEvolveBlocks : List (List GaussianInt) :=
  [ [⟨15, -8⟩, ⟨-1, -20⟩, ⟨-2, -21⟩, ⟨16, -9⟩, ⟨15, 3⟩, ⟨16, -8⟩, ⟨15, -4⟩, ⟨-2, -22⟩, ⟨16, -3⟩,
     ⟨17, -8⟩, ⟨15, 0⟩, ⟨16, -4⟩, ⟨16, -1⟩, ⟨15, -2⟩, ⟨16, -6⟩, ⟨-1, -22⟩, ⟨15, -1⟩, ⟨17, -5⟩,
     ⟨17, -6⟩, ⟨4, -18⟩, ⟨18, -7⟩, ⟨20, -5⟩, ⟨19, -5⟩, ⟨18, -6⟩, ⟨19, -6⟩, ⟨1, -23⟩, ⟨1, -22⟩,
     ⟨6, -16⟩, ⟨2, -22⟩, ⟨2, -20⟩, ⟨2, -19⟩, ⟨1, -19⟩, ⟨20, -2⟩, ⟨20, -3⟩, ⟨21, -4⟩, ⟨21, -3⟩],
    [⟨10, 15⟩, ⟨8, 15⟩, ⟨9, 15⟩, ⟨-21, -5⟩, ⟨4, -21⟩, ⟨5, -19⟩, ⟨9, 16⟩, ⟨4, -20⟩, ⟨22, -3⟩,
     ⟨4, -19⟩, ⟨22, -2⟩, ⟨7, -17⟩, ⟨-20, -5⟩, ⟨23, -2⟩, ⟨-19, -5⟩, ⟨6, -17⟩, ⟨6, -19⟩, ⟨-21, -2⟩,
     ⟨4, -16⟩, ⟨6, -15⟩, ⟨23, 1⟩, ⟨24, 1⟩, ⟨8, 17⟩, ⟨25, 0⟩, ⟨23, -1⟩, ⟨13, -10⟩, ⟨4, -15⟩,
     ⟨24, 0⟩, ⟨5, -15⟩, ⟨24, -1⟩, ⟨11, -13⟩, ⟨7, 15⟩, ⟨5, 15⟩, ⟨5, 20⟩, ⟨7, 18⟩, ⟨6, 16⟩],
    [⟨1, 15⟩, ⟨3, 17⟩, ⟨4, 18⟩, ⟨5, 18⟩, ⟨10, -13⟩, ⟨5, 16⟩, ⟨14, -11⟩, ⟨5, -14⟩, ⟨4, -13⟩,
     ⟨11, -11⟩, ⟨10, -12⟩, ⟨9, -12⟩, ⟨5, -13⟩, ⟨2, 16⟩, ⟨4, 20⟩, ⟨5, 17⟩, ⟨4, 21⟩, ⟨8, -11⟩,
     ⟨9, -11⟩, ⟨7, -12⟩, ⟨2, 21⟩, ⟨2, 23⟩, ⟨5, -12⟩, ⟨3, 16⟩, ⟨3, 22⟩, ⟨0, 25⟩, ⟨5, -11⟩,
     ⟨7, -11⟩, ⟨0, 23⟩, ⟨6, -10⟩, ⟨-2, 23⟩, ⟨-1, 23⟩, ⟨-22, -2⟩, ⟨-23, -3⟩, ⟨-1, 24⟩, ⟨0, 20⟩],
    [⟨-1, 20⟩, ⟨-1, 21⟩, ⟨-2, 21⟩, ⟨-1, 15⟩, ⟨-3, 22⟩, ⟨-3, 21⟩, ⟨-2, 16⟩, ⟨-2, 15⟩, ⟨-4, 21⟩,
     ⟨-3, 19⟩, ⟨-4, 20⟩, ⟨-16, -10⟩, ⟨6, -11⟩, ⟨9, -6⟩, ⟨10, -6⟩, ⟨7, -9⟩, ⟨-16, -9⟩, ⟨6, -9⟩,
     ⟨4, -9⟩, ⟨8, -6⟩, ⟨-5, 19⟩, ⟨6, -8⟩, ⟨-4, 19⟩, ⟨-4, 16⟩, ⟨-4, 15⟩, ⟨-7, 18⟩, ⟨-6, 19⟩,
     ⟨-6, 16⟩, ⟨-3, 15⟩, ⟨-6, 18⟩, ⟨-6, 15⟩, ⟨5, -8⟩, ⟨-8, 17⟩, ⟨-19, -6⟩, ⟨-18, -6⟩, ⟨-15, -8⟩],
    [⟨-23, -2⟩, ⟨-24, -2⟩, ⟨-8, 15⟩, ⟨5, -7⟩, ⟨4, -6⟩, ⟨-7, 15⟩, ⟨-18, 7⟩, ⟨8, -4⟩, ⟨-17, 6⟩,
     ⟨-24, 0⟩, ⟨-15, 10⟩, ⟨-5, 17⟩, ⟨-18, -7⟩, ⟨4, -7⟩, ⟨-17, -5⟩, ⟨-14, -8⟩, ⟨-24, 1⟩,
     ⟨-16, -5⟩, ⟨-9, 16⟩, ⟨-25, -1⟩, ⟨-23, 2⟩, ⟨-24, -1⟩, ⟨-10, 15⟩, ⟨-9, 15⟩, ⟨-14, 11⟩,
     ⟨-23, 1⟩, ⟨-14, 8⟩, ⟨7, -4⟩, ⟨-10, 13⟩, ⟨-11, 13⟩, ⟨-16, -7⟩, ⟨-9, 13⟩, ⟨-15, -6⟩,
     ⟨-11, 14⟩, ⟨-14, 10⟩, ⟨-13, 8⟩],
    [⟨-13, 10⟩, ⟨-13, 9⟩, ⟨-16, -6⟩, ⟨-14, -6⟩, ⟨-14, -4⟩, ⟨-8, -11⟩, ⟨-13, -5⟩, ⟨-8, 12⟩,
     ⟨-12, -4⟩, ⟨-9, 11⟩, ⟨7, -5⟩, ⟨4, -5⟩, ⟨-9, 12⟩, ⟨-12, 9⟩, ⟨-11, 10⟩, ⟨-9, 10⟩, ⟨-9, -11⟩,
     ⟨-9, 9⟩, ⟨-11, 9⟩, ⟨-13, -4⟩, ⟨5, -4⟩, ⟨5, -5⟩, ⟨-10, 9⟩, ⟨-10, 8⟩, ⟨-11, 7⟩, ⟨-10, 7⟩,
     ⟨-10, 6⟩, ⟨-10, -7⟩, ⟨-11, -7⟩, ⟨-11, -5⟩, ⟨-11, -4⟩, ⟨6, -5⟩, ⟨-9, 6⟩, ⟨-10, -3⟩, ⟨-6, -9⟩,
     ⟨-10, -4⟩],
    [⟨-8, 7⟩, ⟨-7, -10⟩, ⟨-9, -4⟩, ⟨-8, -5⟩, ⟨-9, -5⟩, ⟨-6, -8⟩, ⟨-7, -5⟩, ⟨-8, 6⟩, ⟨-8, 4⟩,
     ⟨-4, 8⟩, ⟨-5, -8⟩, ⟨-5, -7⟩, ⟨-7, 4⟩, ⟨-7, -3⟩, ⟨-6, 4⟩, ⟨-7, 6⟩, ⟨-6, 5⟩, ⟨-3, 7⟩, ⟨-5, 6⟩,
     ⟨-6, -3⟩, ⟨-6, -5⟩, ⟨-5, 5⟩, ⟨-2, 6⟩, ⟨-4, -6⟩, ⟨-3, 5⟩, ⟨-4, -7⟩, ⟨-6, -4⟩, ⟨-5, -4⟩,
     ⟨-4, -5⟩, ⟨5, -3⟩, ⟨-3, 6⟩, ⟨-4, 4⟩, ⟨-4, -4⟩, ⟨-3, 2⟩, ⟨-3, 4⟩, ⟨-2, 3⟩],
    [⟨-3, 3⟩, ⟨-4, -2⟩, ⟨-3, -2⟩, ⟨-1, 4⟩, ⟨-3, -4⟩, ⟨1, 3⟩, ⟨-2, -3⟩, ⟨-3, -3⟩, ⟨-1, 3⟩, ⟨0, 3⟩,
     ⟨0, 2⟩, ⟨5, -2⟩, ⟨4, -2⟩, ⟨4, 0⟩, ⟨3, -1⟩, ⟨-1, -4⟩, ⟨1, -3⟩, ⟨-1, -3⟩, ⟨0, -3⟩, ⟨0, -2⟩,
     ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨2, -1⟩, ⟨4, -1⟩] ]

/-- The ordered 281-point AlphaEvolve Gaussian-integer certificate list `p_1, ..., p_281`. -/
@[expose] def alphaEvolvePoints : List GaussianInt :=
  alphaEvolveBlocks.flatten

/-- Definitional unfolding of `alphaEvolvePoints`. -/
theorem alphaEvolvePoints_def :
    alphaEvolvePoints = alphaEvolveBlocks.flatten := by
  rfl

/-- `alphaEvolvePoints` has exact length `281`. -/
@[simp, grind =]
theorem alphaEvolvePoints_length : alphaEvolvePoints.length = 281 := by
  rw [alphaEvolvePoints_def, List.length_flatten]
  have hlens : alphaEvolveBlocks.map List.length = [36, 36, 36, 36, 36, 36, 36, 29] :=
    Eq.refl _
  rw [hlens]
  decide

/-! ### Fast kernel verification of diamond membership, distinctness, and peeling -/

private def checkDiamondList : List GaussianInt → Bool
  | [] => true
  | z :: zs =>
    (-26 ≤ z.re + z.im) && (z.re + z.im ≤ 25) &&
    (-25 ≤ z.re - z.im) && (z.re - z.im ≤ 25) &&
    checkDiamondList zs

private lemma checkDiamondList_append (l₁ l₂ : List GaussianInt) :
    checkDiamondList (l₁ ++ l₂) = (checkDiamondList l₁ && checkDiamondList l₂) := by
  induction l₁ with
  | nil => simp [checkDiamondList]
  | cons w ws ih => simp [checkDiamondList, ih, Bool.and_assoc]

private lemma checkDiamondList_flatten (bs : List (List GaussianInt)) :
    checkDiamondList bs.flatten = bs.all checkDiamondList := by
  induction bs with
  | nil => simp [checkDiamondList]
  | cons b bs ih => simp [List.flatten_cons, checkDiamondList_append, ih]

private lemma mem_carryFreeDiamond_25_of_checkDiamondList {l : List GaussianInt}
    (hl : checkDiamondList l = true) {z : GaussianInt} (hz : z ∈ l) :
    z ∈ carryFreeDiamond 25 := by
  induction l with
  | nil => simp at hz
  | cons w ws ih =>
    simp only [checkDiamondList, Bool.and_eq_true, decide_eq_true_eq] at hl
    rcases List.mem_cons.mp hz with rfl | hmem
    · rw [mem_carryFreeDiamond, diagU_def, diagV_def]
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩ := hl
      refine ⟨by omega, by omega, by omega, by omega⟩
    · exact ih hl.2 hmem

/-- Every point of `alphaEvolvePoints` lies in the carry-free diamond `carryFreeDiamond 25`. -/
theorem alphaEvolvePoints_mem_carryFreeDiamond {z : GaussianInt} (hz : z ∈ alphaEvolvePoints) :
    z ∈ carryFreeDiamond 25 := by
  rw [alphaEvolvePoints_def] at hz
  have hall : alphaEvolveBlocks.all checkDiamondList = true := Eq.refl true
  rw [← checkDiamondList_flatten] at hall
  exact mem_carryFreeDiamond_25_of_checkDiamondList hall hz

private inductive Quad
  | q0 | q1 | q2 | q3

private def natToQuad6 (k : Nat) : Quad × Quad × Quad × Quad × Quad × Quad :=
  let d0 := match k % 4 with | 0 => Quad.q0 | 1 => .q1 | 2 => .q2 | _ => .q3
  let k1 := k / 4
  let d1 := match k1 % 4 with | 0 => Quad.q0 | 1 => .q1 | 2 => .q2 | _ => .q3
  let k2 := k1 / 4
  let d2 := match k2 % 4 with | 0 => Quad.q0 | 1 => .q1 | 2 => .q2 | _ => .q3
  let k3 := k2 / 4
  let d3 := match k3 % 4 with | 0 => Quad.q0 | 1 => .q1 | 2 => .q2 | _ => .q3
  let k4 := k3 / 4
  let d4 := match k4 % 4 with | 0 => Quad.q0 | 1 => .q1 | 2 => .q2 | _ => .q3
  let k5 := k4 / 4
  let d5 := match k5 % 4 with | 0 => Quad.q0 | 1 => .q1 | 2 => .q2 | _ => .q3
  (d0, d1, d2, d3, d4, d5)

private def shift25 : ℤ → Option Nat
  | .ofNat n => if Nat.ble n 25 then some (n + 25) else none
  | .negSucc n => if Nat.ble n 24 then some (24 - n) else none

private def boxPair? (z : GaussianInt) : Option (Nat × Nat) :=
  match shift25 z.re, shift25 z.im with
  | some rx, some ry => some (rx, ry)
  | _, _ => none

private def boxKey? (z : GaussianInt) : Option (Quad × Quad × Quad × Quad × Quad × Quad) :=
  match boxPair? z with
  | some (rx, ry) => some (natToQuad6 (rx * 64 + ry))
  | none => none

private inductive KeyTrie
  | empty
  | val (v : Nat)
  | branch (c0 c1 c2 c3 : KeyTrie)

private def trieInsert1 : KeyTrie → Quad → Nat → KeyTrie
  | .branch _ c1 c2 c3, .q0, v => .branch (.val v) c1 c2 c3
  | .branch c0 _ c2 c3, .q1, v => .branch c0 (.val v) c2 c3
  | .branch c0 c1 _ c3, .q2, v => .branch c0 c1 (.val v) c3
  | .branch c0 c1 c2 _, .q3, v => .branch c0 c1 c2 (.val v)
  | _, .q0, v => .branch (.val v) .empty .empty .empty
  | _, .q1, v => .branch .empty (.val v) .empty .empty
  | _, .q2, v => .branch .empty .empty (.val v) .empty
  | _, .q3, v => .branch .empty .empty .empty (.val v)

private def trieInsert2 : KeyTrie → Quad → Quad → Nat → KeyTrie
  | .branch c0 c1 c2 c3, .q0, d1, v => .branch (trieInsert1 c0 d1 v) c1 c2 c3
  | .branch c0 c1 c2 c3, .q1, d1, v => .branch c0 (trieInsert1 c1 d1 v) c2 c3
  | .branch c0 c1 c2 c3, .q2, d1, v => .branch c0 c1 (trieInsert1 c2 d1 v) c3
  | .branch c0 c1 c2 c3, .q3, d1, v => .branch c0 c1 c2 (trieInsert1 c3 d1 v)
  | _, .q0, d1, v => .branch (trieInsert1 .empty d1 v) .empty .empty .empty
  | _, .q1, d1, v => .branch .empty (trieInsert1 .empty d1 v) .empty .empty
  | _, .q2, d1, v => .branch .empty .empty (trieInsert1 .empty d1 v) .empty
  | _, .q3, d1, v => .branch .empty .empty .empty (trieInsert1 .empty d1 v)

private def trieInsert3 : KeyTrie → Quad → Quad → Quad → Nat → KeyTrie
  | .branch c0 c1 c2 c3, .q0, d1, d2, v => .branch (trieInsert2 c0 d1 d2 v) c1 c2 c3
  | .branch c0 c1 c2 c3, .q1, d1, d2, v => .branch c0 (trieInsert2 c1 d1 d2 v) c2 c3
  | .branch c0 c1 c2 c3, .q2, d1, d2, v => .branch c0 c1 (trieInsert2 c2 d1 d2 v) c3
  | .branch c0 c1 c2 c3, .q3, d1, d2, v => .branch c0 c1 c2 (trieInsert2 c3 d1 d2 v)
  | _, .q0, d1, d2, v => .branch (trieInsert2 .empty d1 d2 v) .empty .empty .empty
  | _, .q1, d1, d2, v => .branch .empty (trieInsert2 .empty d1 d2 v) .empty .empty
  | _, .q2, d1, d2, v => .branch .empty .empty (trieInsert2 .empty d1 d2 v) .empty
  | _, .q3, d1, d2, v => .branch .empty .empty .empty (trieInsert2 .empty d1 d2 v)

private def trieInsert4 : KeyTrie → Quad → Quad → Quad → Quad → Nat → KeyTrie
  | .branch c0 c1 c2 c3, .q0, d1, d2, d3, v => .branch (trieInsert3 c0 d1 d2 d3 v) c1 c2 c3
  | .branch c0 c1 c2 c3, .q1, d1, d2, d3, v => .branch c0 (trieInsert3 c1 d1 d2 d3 v) c2 c3
  | .branch c0 c1 c2 c3, .q2, d1, d2, d3, v => .branch c0 c1 (trieInsert3 c2 d1 d2 d3 v) c3
  | .branch c0 c1 c2 c3, .q3, d1, d2, d3, v => .branch c0 c1 c2 (trieInsert3 c3 d1 d2 d3 v)
  | _, .q0, d1, d2, d3, v => .branch (trieInsert3 .empty d1 d2 d3 v) .empty .empty .empty
  | _, .q1, d1, d2, d3, v => .branch .empty (trieInsert3 .empty d1 d2 d3 v) .empty .empty
  | _, .q2, d1, d2, d3, v => .branch .empty .empty (trieInsert3 .empty d1 d2 d3 v) .empty
  | _, .q3, d1, d2, d3, v => .branch .empty .empty .empty (trieInsert3 .empty d1 d2 d3 v)

private def trieInsert5 : KeyTrie → Quad → Quad → Quad → Quad → Quad → Nat → KeyTrie
  | .branch c0 c1 c2 c3, .q0, d1, d2, d3, d4, v =>
    .branch (trieInsert4 c0 d1 d2 d3 d4 v) c1 c2 c3
  | .branch c0 c1 c2 c3, .q1, d1, d2, d3, d4, v =>
    .branch c0 (trieInsert4 c1 d1 d2 d3 d4 v) c2 c3
  | .branch c0 c1 c2 c3, .q2, d1, d2, d3, d4, v =>
    .branch c0 c1 (trieInsert4 c2 d1 d2 d3 d4 v) c3
  | .branch c0 c1 c2 c3, .q3, d1, d2, d3, d4, v =>
    .branch c0 c1 c2 (trieInsert4 c3 d1 d2 d3 d4 v)
  | _, .q0, d1, d2, d3, d4, v => .branch (trieInsert4 .empty d1 d2 d3 d4 v) .empty .empty .empty
  | _, .q1, d1, d2, d3, d4, v => .branch .empty (trieInsert4 .empty d1 d2 d3 d4 v) .empty .empty
  | _, .q2, d1, d2, d3, d4, v => .branch .empty .empty (trieInsert4 .empty d1 d2 d3 d4 v) .empty
  | _, .q3, d1, d2, d3, d4, v => .branch .empty .empty .empty (trieInsert4 .empty d1 d2 d3 d4 v)

private def trieInsert (t : KeyTrie) (k : Quad × Quad × Quad × Quad × Quad × Quad) (v : Nat) :
    KeyTrie :=
  let (d0, d1, d2, d3, d4, d5) := k
  match t with
  | .branch c0 c1 c2 c3 =>
    match d0 with
    | .q0 => .branch (trieInsert5 c0 d1 d2 d3 d4 d5 v) c1 c2 c3
    | .q1 => .branch c0 (trieInsert5 c1 d1 d2 d3 d4 d5 v) c2 c3
    | .q2 => .branch c0 c1 (trieInsert5 c2 d1 d2 d3 d4 d5 v) c3
    | .q3 => .branch c0 c1 c2 (trieInsert5 c3 d1 d2 d3 d4 d5 v)
  | _ =>
    match d0 with
    | .q0 => .branch (trieInsert5 .empty d1 d2 d3 d4 d5 v) .empty .empty .empty
    | .q1 => .branch .empty (trieInsert5 .empty d1 d2 d3 d4 d5 v) .empty .empty
    | .q2 => .branch .empty .empty (trieInsert5 .empty d1 d2 d3 d4 d5 v) .empty
    | .q3 => .branch .empty .empty .empty (trieInsert5 .empty d1 d2 d3 d4 d5 v)

private def stepTrie : KeyTrie → Quad → KeyTrie
  | .branch c0 _ _ _, .q0 => c0
  | .branch _ c1 _ _, .q1 => c1
  | .branch _ _ c2 _, .q2 => c2
  | .branch _ _ _ c3, .q3 => c3
  | _, _ => .empty

private def treeLookup (t : KeyTrie) (k : Quad × Quad × Quad × Quad × Quad × Quad) : Option Nat :=
  let (d0, d1, d2, d3, d4, d5) := k
  match stepTrie (stepTrie (stepTrie (stepTrie (stepTrie (stepTrie t d0) d1) d2) d3) d4) d5 with
  | .val v => some v
  | _ => none

private def treeLookupGaussian (t : KeyTrie) (z : GaussianInt) : Option Nat :=
  match boxKey? z with
  | none => none
  | some k => treeLookup t k

private def trieMerge : KeyTrie → KeyTrie → KeyTrie
  | .empty, t => t
  | t, .empty => t
  | .branch a0 a1 a2 a3, .branch b0 b1 b2 b3 =>
    .branch (trieMerge a0 b0) (trieMerge a1 b1) (trieMerge a2 b2) (trieMerge a3 b3)
  | _, t => t

private def insertKeys : List GaussianInt → Nat → KeyTrie → KeyTrie
  | [], _, t => t
  | z :: zs, idx, t =>
    match boxKey? z with
    | none => insertKeys zs (idx + 1) t
    | some k => insertKeys zs (idx + 1) (trieInsert t k idx)

private def buildBlockTries : List (List GaussianInt) → Nat → List KeyTrie
  | [], _ => []
  | b :: bs, idx => insertKeys b idx .empty :: buildBlockTries bs (idx + b.length)

private def mergePairwise : List KeyTrie → List KeyTrie
  | [] => []
  | [t] => [t]
  | t₁ :: t₂ :: ts => trieMerge t₁ t₂ :: mergePairwise ts

private def mergeTrieList (ts : List KeyTrie) : KeyTrie :=
  match ts with
  | [] => .empty
  | [t] => t
  | _ =>
    let ts₁ := mergePairwise ts
    let ts₂ := mergePairwise ts₁
    let ts₃ := mergePairwise ts₂
    ts₃.foldl trieMerge .empty

private def insertKeysBlocks (bs : List (List GaussianInt)) (idx : Nat) : KeyTrie :=
  mergeTrieList (buildBlockTries bs idx)

private def checkRanks (t : KeyTrie) : List GaussianInt → Nat → Bool
  | [], _ => true
  | z :: zs, idx =>
    match boxKey? z with
    | none => false
    | some k =>
      match treeLookup t k with
      | none => false
      | some r => Nat.beq r idx && checkRanks t zs (idx + 1)

private lemma checkRanks_append (t : KeyTrie) (l₁ l₂ : List GaussianInt) (idx : Nat) :
    checkRanks t (l₁ ++ l₂) idx =
      (checkRanks t l₁ idx && checkRanks t l₂ (idx + l₁.length)) := by
  induction l₁ generalizing idx with
  | nil => simp [checkRanks]
  | cons w ws ih =>
    simp only [List.cons_append, checkRanks, List.length_cons]
    cases hbk : boxKey? w with
    | none => simp
    | some kw =>
      simp only []
      cases hlk : treeLookup t kw with
      | none => simp
      | some r => simp [ih, Bool.and_assoc, Nat.add_assoc, Nat.add_comm 1 ws.length]

private def checkRanksBlocks (t : KeyTrie) : List (List GaussianInt) → Nat → Bool
  | [], _ => true
  | b :: bs, idx => checkRanks t b idx && checkRanksBlocks t bs (idx + b.length)

private lemma checkRanksBlocks_eq (t : KeyTrie) (bs : List (List GaussianInt)) (idx : Nat) :
    checkRanksBlocks t bs idx = checkRanks t bs.flatten idx := by
  induction bs generalizing idx with
  | nil => simp [checkRanksBlocks, checkRanks]
  | cons b bs ih => simp [checkRanksBlocks, List.flatten_cons, checkRanks_append, ih]

private def checkSuffixAgainst (t : KeyTrie) (p : GaussianInt) (idx : Nat) :
    List GaussianInt → Bool
  | [] => true
  | c :: cs =>
    let a : GaussianInt := ⟨p.re - p.im + c.im, p.re + p.im - c.re⟩
    let ok := match treeLookupGaussian t a with
      | none => true
      | some r => Nat.blt r idx
    ok && checkSuffixAgainst t p idx cs

private lemma checkSuffixAgainst_append (t : KeyTrie) (p : GaussianInt) (idx : Nat)
    (l₁ l₂ : List GaussianInt) :
    checkSuffixAgainst t p idx (l₁ ++ l₂) =
      (checkSuffixAgainst t p idx l₁ && checkSuffixAgainst t p idx l₂) := by
  induction l₁ with
  | nil => simp [checkSuffixAgainst]
  | cons w ws ih => simp [checkSuffixAgainst, ih, Bool.and_assoc]

private lemma checkSuffixAgainst_flatten (t : KeyTrie) (p : GaussianInt) (idx : Nat)
    (bs : List (List GaussianInt)) :
    checkSuffixAgainst t p idx bs.flatten = bs.all (checkSuffixAgainst t p idx) := by
  induction bs with
  | nil => simp [checkSuffixAgainst]
  | cons b bs ih => simp [List.flatten_cons, checkSuffixAgainst_append, ih]

private def checkAllPeeling (t : KeyTrie) : List GaussianInt → Nat → Bool
  | [], _ => true
  | p :: ps, idx => checkSuffixAgainst t p idx ps && checkAllPeeling t ps (idx + 1)

private def checkBlockAgainstTail (t : KeyTrie) (tail : List (List GaussianInt)) :
    List GaussianInt → Nat → Bool
  | [], _ => true
  | p :: ps, idx =>
    checkSuffixAgainst t p idx ps &&
    (tail.all (checkSuffixAgainst t p idx) &&
    checkBlockAgainstTail t tail ps (idx + 1))

private lemma checkBlockAgainstTail_eq (t : KeyTrie) (b : List GaussianInt)
    (tail : List (List GaussianInt)) (idx : Nat) :
    checkBlockAgainstTail t tail b idx = true →
      (∀ (m : Nat) (hm : m < b.length),
        checkSuffixAgainst t b[m] (idx + m) (b.drop (m + 1) ++ tail.flatten) = true) := by
  induction b generalizing idx with
  | nil => intro _ m hm; simp at hm
  | cons w ws ih =>
    intro h m hm
    simp only [checkBlockAgainstTail, Bool.and_eq_true] at h
    cases m with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero,
        checkSuffixAgainst_append, checkSuffixAgainst_flatten, Bool.and_eq_true]
      exact ⟨h.1, h.2.1⟩
    | succ m' =>
      have hrec := ih (idx + 1) h.2.2 m' (by simp at hm; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 m'] using hrec

private def checkAllPeelingBlocks (t : KeyTrie) : List (List GaussianInt) → Nat → Bool
  | [], _ => true
  | b :: bs, idx =>
    checkBlockAgainstTail t bs b idx && checkAllPeelingBlocks t bs (idx + b.length)

private lemma checkAllPeeling_append_of_blocks (t : KeyTrie) (b : List GaussianInt)
    (rem : List GaussianInt) (idx : Nat)
    (hb : ∀ (m : Nat) (hm : m < b.length),
      checkSuffixAgainst t b[m] (idx + m) (b.drop (m + 1) ++ rem) = true)
    (hrem : checkAllPeeling t rem (idx + b.length) = true) :
    checkAllPeeling t (b ++ rem) idx = true := by
  induction b generalizing idx with
  | nil => simpa using hrem
  | cons w ws ih =>
    simp only [List.cons_append, checkAllPeeling, Bool.and_eq_true]
    refine ⟨?_, ih (idx + 1) (fun m hm ↦ ?_) (by simpa [Nat.add_assoc, Nat.add_comm 1] using hrem)⟩
    · have h0 := hb 0 (by simp)
      simpa using h0
    · have hrec := hb (m + 1) (Nat.succ_lt_succ hm)
      simp only [List.getElem_cons_succ, List.drop_succ_cons] at hrec
      rw [Nat.add_assoc, Nat.add_comm 1 m]
      exact hrec

private lemma checkAllPeelingBlocks_sound (t : KeyTrie) (bs : List (List GaussianInt)) (idx : Nat) :
    checkAllPeelingBlocks t bs idx = true → checkAllPeeling t bs.flatten idx = true := by
  induction bs generalizing idx with
  | nil => intro _; simp [checkAllPeeling]
  | cons b bs ih =>
    intro h
    simp only [checkAllPeelingBlocks, Bool.and_eq_true] at h
    rw [List.flatten_cons]
    exact checkAllPeeling_append_of_blocks t b bs.flatten idx
      (checkBlockAgainstTail_eq t b bs idx h.1) (ih (idx + b.length) h.2)

private def verifyPeelingBlocks (bs : List (List GaussianInt)) : Bool :=
  let t := insertKeysBlocks bs 0
  checkRanksBlocks t bs 0 && checkAllPeelingBlocks t bs 0

private lemma checkRanks_eq_some {t : KeyTrie} {l : List GaussianInt} {base idx : Nat}
    (h : checkRanks t l base = true) (hlo : base ≤ idx) (hhi : idx < base + l.length) :
    ∃ k, boxKey? (l[idx - base]'(by omega)) = some k ∧ treeLookup t k = some idx := by
  induction l generalizing base with
  | nil => simp only [List.length_nil, Nat.add_zero] at hhi; omega
  | cons w ws ih =>
    simp only [checkRanks] at h
    cases hbk : boxKey? w with
    | none => simp [hbk] at h
    | some kw =>
      simp only [hbk] at h
      cases hlk : treeLookup t kw with
      | none => simp [hlk] at h
      | some rw0 =>
        simp only [hlk, Bool.and_eq_true, Nat.beq_eq] at h
        rcases eq_or_lt_of_le hlo with rfl | hlt
        · refine ⟨kw, ?_, ?_⟩
          · simp [hbk]
          · simp [hlk, h.1]
        · have hsub : idx - base = (idx - (base + 1)) + 1 := by omega
          have hrec := ih h.2 (by omega) (by simp at hhi; omega)
          simpa [hsub] using hrec

private lemma nodup_of_checkRanks {t : KeyTrie} {l : List GaussianInt}
    (h : checkRanks t l 0 = true) : l.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  obtain ⟨ki, hbi, hli⟩ := checkRanks_eq_some h (Nat.zero_le i.1) (by simp [i.2])
  obtain ⟨kj, hbj, hlj⟩ := checkRanks_eq_some h (Nat.zero_le j.1) (by simp [j.2])
  simp only [Nat.sub_zero] at hbi hbj
  have hij' : l[i.1] = l[j.1] := hij
  rw [hij'] at hbi
  have hk : ki = kj := Option.some.inj (hbi.symm.trans hbj)
  rw [hk] at hli
  have heq : (i : Nat) = j := Option.some.inj (hli.symm.trans hlj)
  exact Fin.ext heq

private lemma checkSuffixAgainst_forall {t : KeyTrie} {p : GaussianInt} {idx : Nat}
    {cs : List GaussianInt} (h : checkSuffixAgainst t p idx cs = true)
    {c : GaussianInt} (hc : c ∈ cs) :
    match treeLookupGaussian t ⟨p.re - p.im + c.im, p.re + p.im - c.re⟩ with
    | none => True
    | some r => r < idx := by
  induction cs with
  | nil => simp at hc
  | cons y ys ih =>
    simp only [checkSuffixAgainst, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hc with rfl | hy
    · cases hlk : treeLookupGaussian t ⟨p.re - p.im + c.im, p.re + p.im - c.re⟩ with
      | none => trivial
      | some r =>
        have hok := h.1
        rw [hlk] at hok
        simpa using hok
    · exact ih h.2 hy

private lemma checkAllPeeling_drop {t : KeyTrie} {l : List GaussianInt} {base m : Nat}
    (h : checkAllPeeling t l base = true) (hm : m < l.length) :
    checkSuffixAgainst t l[m] (base + m) (l.drop (m + 1)) = true := by
  induction l generalizing base m with
  | nil => simp at hm
  | cons w ws ih =>
    simp only [checkAllPeeling, Bool.and_eq_true] at h
    cases m with
    | zero => simpa using h.1
    | succ m' =>
      have hrec := ih h.2 (m := m') (by simp at hm; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 m'] using hrec

private lemma isIRTPeelingOrder_of_verifyBlocks {bs : List (List GaussianInt)}
    (h : verifyPeelingBlocks bs = true) : IsIRTPeelingOrder bs.flatten := by
  simp only [verifyPeelingBlocks, Bool.and_eq_true] at h
  rcases h with ⟨hranksB, hpeelB⟩
  rw [checkRanksBlocks_eq] at hranksB
  set l := bs.flatten
  set t := insertKeysBlocks bs 0
  have hpeel : checkAllPeeling t l 0 = true := checkAllPeelingBlocks_sound t bs 0 hpeelB
  have hnodup : l.Nodup := nodup_of_checkRanks hranksB
  rw [isIRTPeelingOrder_iff]
  refine ⟨hnodup, fun idx a ha c hc heq ↦ ?_⟩
  rw [mem_peelingSuffix] at ha hc
  rcases eq_or_ne c l[idx] with rfl | hc_ne
  · refine ⟨?_, rfl⟩
    linear_combination heq
  · have hc_drop : c ∈ l.drop (idx.1 + 1) := by
      have hc' : c ∈ l[idx.1] :: l.drop (idx.1 + 1) := by
        rw [List.getElem_cons_drop idx.2]
        exact hc
      exact (List.mem_cons.mp hc').resolve_left hc_ne
    have ha_eq : a = ⟨l[idx.1].re - l[idx.1].im + c.im,
        l[idx.1].re + l[idx.1].im - c.re⟩ := by
      have ha_sol : a = (1 + gaussianI) * l[idx.1] - gaussianI * c := by
        linear_combination heq
      rw [ha_sol]
      ext <;> simp [gaussianI_def] <;> ring
    have hsuf := checkAllPeeling_drop (base := 0) hpeel idx.2
    simp only [Nat.zero_add] at hsuf
    have hlt := checkSuffixAgainst_forall hsuf hc_drop
    have hlt' : match treeLookupGaussian t a with
        | none => True
        | some r => r < idx.1 := by
      simpa [← ha_eq] using hlt
    obtain ⟨k, hk, hak⟩ := List.mem_iff_getElem.mp ha
    simp only [List.length_drop] at hk
    rw [List.getElem_drop] at hak
    obtain ⟨ka, hba, hla⟩ :=
      checkRanks_eq_some hranksB (Nat.zero_le (idx.1 + k)) (by omega)
    simp only [Nat.sub_zero] at hba
    rw [hak] at hba
    have htg : treeLookupGaussian t a = some (idx.1 + k) := by
      simp [treeLookupGaussian, hba, hla]
    rw [htg] at hlt'
    omega

private lemma checkBlockAgainstTail_append (t : KeyTrie) (tail : List (List GaussianInt))
    (b₁ b₂ : List GaussianInt) (idx : Nat) :
    checkBlockAgainstTail t tail (b₁ ++ b₂) idx =
      (checkBlockAgainstTail t (b₂ :: tail) b₁ idx &&
        checkBlockAgainstTail t tail b₂ (idx + b₁.length)) := by
  induction b₁ generalizing idx with
  | nil => simp [checkBlockAgainstTail]
  | cons w ws ih =>
    simp only [List.cons_append, checkBlockAgainstTail, checkSuffixAgainst_append,
      List.all_cons, List.length_cons, ih]
    ac_rfl

private lemma checkBlockAgainstTail_split (t : KeyTrie) (tail : List (List GaussianInt))
    (b : List GaussianInt) (idx : Nat)
    (h1 : checkBlockAgainstTail t (b.drop 18 :: tail) (b.take 18) idx = true)
    (h2 : checkBlockAgainstTail t tail (b.drop 18) (idx + (b.take 18).length) = true) :
    checkBlockAgainstTail t tail b idx = true := by
  rw [← List.take_append_drop 18 b, checkBlockAgainstTail_append, h1, h2]
  rfl

private lemma verifyRanks_alpha :
    checkRanksBlocks (insertKeysBlocks alphaEvolveBlocks 0) alphaEvolveBlocks 0 = true := by
  have hr0 : checkRanks (insertKeysBlocks alphaEvolveBlocks 0)
      alphaEvolveBlocks[0] 0 = true := Eq.refl true
  have hr1 : checkRanks (insertKeysBlocks alphaEvolveBlocks 0)
      alphaEvolveBlocks[1] 36 = true := Eq.refl true
  have hr2 : checkRanks (insertKeysBlocks alphaEvolveBlocks 0)
      alphaEvolveBlocks[2] 72 = true := Eq.refl true
  have hr3 : checkRanks (insertKeysBlocks alphaEvolveBlocks 0)
      alphaEvolveBlocks[3] 108 = true := Eq.refl true
  have hr4 : checkRanks (insertKeysBlocks alphaEvolveBlocks 0)
      alphaEvolveBlocks[4] 144 = true := Eq.refl true
  have hr5 : checkRanks (insertKeysBlocks alphaEvolveBlocks 0)
      alphaEvolveBlocks[5] 180 = true := Eq.refl true
  have hr6 : checkRanks (insertKeysBlocks alphaEvolveBlocks 0)
      alphaEvolveBlocks[6] 216 = true := Eq.refl true
  have hr7 : checkRanks (insertKeysBlocks alphaEvolveBlocks 0)
      alphaEvolveBlocks[7] 252 = true := Eq.refl true
  change checkRanks (insertKeysBlocks alphaEvolveBlocks 0) alphaEvolveBlocks[0] 0 &&
    (checkRanks (insertKeysBlocks alphaEvolveBlocks 0) alphaEvolveBlocks[1] 36 &&
    (checkRanks (insertKeysBlocks alphaEvolveBlocks 0) alphaEvolveBlocks[2] 72 &&
    (checkRanks (insertKeysBlocks alphaEvolveBlocks 0) alphaEvolveBlocks[3] 108 &&
    (checkRanks (insertKeysBlocks alphaEvolveBlocks 0) alphaEvolveBlocks[4] 144 &&
    (checkRanks (insertKeysBlocks alphaEvolveBlocks 0) alphaEvolveBlocks[5] 180 &&
    (checkRanks (insertKeysBlocks alphaEvolveBlocks 0) alphaEvolveBlocks[6] 216 &&
    (checkRanks (insertKeysBlocks alphaEvolveBlocks 0) alphaEvolveBlocks[7] 252 &&
      true))))))) = true
  rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7]
  rfl

private lemma verifyPeel0 :
    checkBlockAgainstTail (insertKeysBlocks alphaEvolveBlocks 0)
      (alphaEvolveBlocks.drop 1) alphaEvolveBlocks[0] 0 = true :=
  checkBlockAgainstTail_split _ _ _ _ (Eq.refl true) (Eq.refl true)

private lemma verifyPeel1 :
    checkBlockAgainstTail (insertKeysBlocks alphaEvolveBlocks 0)
      (alphaEvolveBlocks.drop 2) alphaEvolveBlocks[1] 36 = true :=
  checkBlockAgainstTail_split _ _ _ _ (Eq.refl true) (Eq.refl true)

private lemma verifyPeel2 :
    checkBlockAgainstTail (insertKeysBlocks alphaEvolveBlocks 0)
      (alphaEvolveBlocks.drop 3) alphaEvolveBlocks[2] 72 = true :=
  checkBlockAgainstTail_split _ _ _ _ (Eq.refl true) (Eq.refl true)

private lemma verifyPeel3 :
    checkBlockAgainstTail (insertKeysBlocks alphaEvolveBlocks 0)
      (alphaEvolveBlocks.drop 4) alphaEvolveBlocks[3] 108 = true :=
  checkBlockAgainstTail_split _ _ _ _ (Eq.refl true) (Eq.refl true)

private lemma verifyPeel4 :
    checkBlockAgainstTail (insertKeysBlocks alphaEvolveBlocks 0)
      (alphaEvolveBlocks.drop 5) alphaEvolveBlocks[4] 144 = true :=
  checkBlockAgainstTail_split _ _ _ _ (Eq.refl true) (Eq.refl true)

private lemma verifyPeel5 :
    checkBlockAgainstTail (insertKeysBlocks alphaEvolveBlocks 0)
      (alphaEvolveBlocks.drop 6) alphaEvolveBlocks[5] 180 = true :=
  checkBlockAgainstTail_split _ _ _ _ (Eq.refl true) (Eq.refl true)

private lemma verifyPeel6 :
    checkBlockAgainstTail (insertKeysBlocks alphaEvolveBlocks 0)
      (alphaEvolveBlocks.drop 7) alphaEvolveBlocks[6] 216 = true :=
  checkBlockAgainstTail_split _ _ _ _ (Eq.refl true) (Eq.refl true)

private lemma verifyPeel7 :
    checkBlockAgainstTail (insertKeysBlocks alphaEvolveBlocks 0)
      [] alphaEvolveBlocks[7] 252 = true :=
  Eq.refl true

private lemma verifyPeelAll_alpha :
    checkAllPeelingBlocks (insertKeysBlocks alphaEvolveBlocks 0) alphaEvolveBlocks 0 = true := by
  have hp0 := verifyPeel0
  have hp1 := verifyPeel1
  have hp2 := verifyPeel2
  have hp3 := verifyPeel3
  have hp4 := verifyPeel4
  have hp5 := verifyPeel5
  have hp6 := verifyPeel6
  have hp7 := verifyPeel7
  generalize insertKeysBlocks alphaEvolveBlocks 0 = t at hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 ⊢
  have h0 : alphaEvolveBlocks = alphaEvolveBlocks[0] :: alphaEvolveBlocks.drop 1 :=
    (List.cons_head_tail (by simp [alphaEvolveBlocks])).symm
  have h1 : alphaEvolveBlocks.drop 1 = alphaEvolveBlocks[1] :: alphaEvolveBlocks.drop 2 := by
    simp
  have h2 : alphaEvolveBlocks.drop 2 = alphaEvolveBlocks[2] :: alphaEvolveBlocks.drop 3 := by
    simp
  have h3 : alphaEvolveBlocks.drop 3 = alphaEvolveBlocks[3] :: alphaEvolveBlocks.drop 4 := by
    simp
  have h4 : alphaEvolveBlocks.drop 4 = alphaEvolveBlocks[4] :: alphaEvolveBlocks.drop 5 := by
    simp
  have h5 : alphaEvolveBlocks.drop 5 = alphaEvolveBlocks[5] :: alphaEvolveBlocks.drop 6 := by
    simp
  have h6 : alphaEvolveBlocks.drop 6 = alphaEvolveBlocks[6] :: alphaEvolveBlocks.drop 7 := by
    simp
  have h7 : alphaEvolveBlocks.drop 7 = [alphaEvolveBlocks[7]] := Eq.refl _
  have hl0 : (alphaEvolveBlocks[0]).length = 36 := Eq.refl 36
  have hl1 : (alphaEvolveBlocks[1]).length = 36 := Eq.refl 36
  have hl2 : (alphaEvolveBlocks[2]).length = 36 := Eq.refl 36
  have hl3 : (alphaEvolveBlocks[3]).length = 36 := Eq.refl 36
  have hl4 : (alphaEvolveBlocks[4]).length = 36 := Eq.refl 36
  have hl5 : (alphaEvolveBlocks[5]).length = 36 := Eq.refl 36
  have hl6 : (alphaEvolveBlocks[6]).length = 36 := Eq.refl 36
  have hl7 : (alphaEvolveBlocks[7]).length = 29 := Eq.refl 29
  rw [h0, checkAllPeelingBlocks, hp0, hl0,
    h1, checkAllPeelingBlocks, hp1, hl1,
    h2, checkAllPeelingBlocks, hp2, hl2,
    h3, checkAllPeelingBlocks, hp3, hl3,
    h4, checkAllPeelingBlocks, hp4, hl4,
    h5, checkAllPeelingBlocks, hp5, hl5,
    h6, checkAllPeelingBlocks, hp6, hl6,
    h7, checkAllPeelingBlocks, hp7, hl7, checkAllPeelingBlocks]
  rfl

private lemma verifyPeelingBlocks_alphaEvolveBlocks :
    verifyPeelingBlocks alphaEvolveBlocks = true := by
  rw [verifyPeelingBlocks, verifyRanks_alpha, verifyPeelAll_alpha]
  rfl

/-- All 281 points of `alphaEvolvePoints` are pairwise distinct. -/
theorem alphaEvolvePoints_nodup : alphaEvolvePoints.Nodup := by
  have h := isIRTPeelingOrder_of_verifyBlocks verifyPeelingBlocks_alphaEvolveBlocks
  rw [isIRTPeelingOrder_iff] at h
  simpa [alphaEvolvePoints_def] using h.1

/-- The ordered 281-point list `alphaEvolvePoints` is an IRT-peeling order. -/
theorem isIRTPeelingOrder_alphaEvolvePoints : IsIRTPeelingOrder alphaEvolvePoints := by
  rw [alphaEvolvePoints_def]
  exact isIRTPeelingOrder_of_verifyBlocks verifyPeelingBlocks_alphaEvolveBlocks

end Papers.arxiv_2607_22828
