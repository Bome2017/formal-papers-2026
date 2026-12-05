module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Pratt, "Breaking the $2^n$ barrier
   for graph $k$-coloring", arXiv:2607.27159, https://arxiv.org/abs/2607.27159. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Foundations.BooleanAnalysis.CoveringProduct
public import Papers.arxiv_2607_27159.StreamYates

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.WordTransducers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclic-butterfly trimmed Yates transform and trimmed subset convolution (`lem:construct`)

This module implements:
1. Single-list cyclic-butterfly trimmed subset zeta and Möbius transforms (`trimmedYates`) on
   `(ℕ × ℕ)` signed-integer vectors indexed by `lexBounded n s`.
2. Exact-size table subset convolution (`exactSizeConvTable`) in `O*(∑_{i ≤ s} C(n, i))` time.
3. Streaming LSD radix sort and deduplication (`alignFamilies`) plus ranked trimmed subset
   convolution (`trimmedConvAlg`), proving Björklund–Husfeldt–Kaski–Koivisto's trimmed subset
   convolution theorem (`Theorem lem:construct`).

## Main definitions

* `Papers.arxiv_2607_27159.IntPair`, `Papers.arxiv_2607_27159.intPairToInt`: signed integer
  pairs `(pos, neg)` representing `(pos : ℤ) - (neg : ℤ)`.
* `Papers.arxiv_2607_27159.trimmedYates`: `n`-pass single-list cyclic-butterfly trimmed zeta
  (`sign = true`) or Möbius (`sign = false`) transform.
* `Papers.arxiv_2607_27159.exactSizeConvTable`: exact-size subset convolution on lexicographic
  tables of weight `≤ s`.
* `Papers.arxiv_2607_27159.familyConv`: set-family subset convolution `F₁ ⊛ F₂`.
* `Papers.arxiv_2607_27159.TrimmedConvInput`, `Papers.arxiv_2607_27159.trimmedConvAlg`:
  input type and `O*(C(n, ≤ a + b))` multi-tape algorithm for trimmed subset convolution.

## Main results

* `Papers.arxiv_2607_27159.trimmedYates_correct`: exact agreement with
  `Cslib.BitString.subsetZeta` and `Cslib.BitString.subsetMobius`.
* `Papers.arxiv_2607_27159.computableInO_trimmedYates`: `O*(|L| * poly(n + W + log M))`
  multi-tape Turing-machine bound for `trimmedYates`.
* `Papers.arxiv_2607_27159.exactSizeConvTable_correct`,
  `Papers.arxiv_2607_27159.computableInO_exactSizeConvTable`: correctness and linear-pass
  complexity of exact-size table convolution.
* `Papers.arxiv_2607_27159.theorem_trimmed_subset_convolution`: correctness and
  `O*(C(n, ≤ a + b))` multi-tape Turing-machine complexity of trimmed subset convolution
  (`Theorem lem:construct`).
-/

public section

namespace Papers.arxiv_2607_27159

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.BitString

/-! ### Bitvector cyclic rotations -/

/-- Cyclic right rotation of a bitvector: moves the last bit to the front. -/
def rotR (bs : List Bool) : List Bool :=
  bs.getLast?.toList ++ bs.dropLast

/-- Cyclic left rotation of a bitvector by one step. -/
def rotL : List Bool → List Bool
  | [] => []
  | b :: p => p ++ [b]

@[simp] theorem rotL_nil : rotL [] = [] := by rfl

@[simp] theorem rotL_cons (b : Bool) (p : List Bool) : rotL (b :: p) = p ++ [b] := by rfl

@[simp] theorem rotR_nil : rotR [] = [] := by rfl

theorem rotR_append_singleton (p : List Bool) (b : Bool) :
    rotR (p ++ [b]) = b :: p := by
  simp [rotR]

theorem rotL_rotR (bs : List Bool) : rotL (rotR bs) = bs := by
  cases bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton p b => simp [rotR_append_singleton, rotL]

theorem rotR_rotL (bs : List Bool) : rotR (rotL bs) = bs := by
  cases bs with
  | nil => rfl
  | cons b p => simp [rotL, rotR_append_singleton]

theorem length_rotR (bs : List Bool) : (rotR bs).length = bs.length := by
  cases bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton p b => simp [rotR_append_singleton]

theorem iterate_rotL_eq_rotate (k : ℕ) (bs : List Bool) :
    rotL^[k] bs = bs.rotate k := by
  induction k generalizing bs with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    cases bs with
    | nil => simp [rotL]
    | cons b p => rw [rotL, List.rotate_cons_succ]

theorem iterate_rotR_length (bs : List Bool) : rotR^[bs.length] bs = bs := by
  have hinv : ∀ k (u : List Bool), rotR^[k] (rotL^[k] u) = u := by
    intro k
    induction k with
    | zero => intro u; rfl
    | succ k ih =>
      intro u
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, rotR_rotL]
  have hrot := iterate_rotL_eq_rotate bs.length bs
  rw [List.rotate_length] at hrot
  calc rotR^[bs.length] bs = rotR^[bs.length] (rotL^[bs.length] bs) := by rw [hrot]
    _ = bs := hinv bs.length bs

/-- `rotR` is polynomial-time computable on raw bitvectors. -/
theorem computableInPolyTime_rotR : ComputableInPolyTime rotR encBits encBits := by
  have h1 : ComputableInDegree (fun bs : List Bool => bs.getLast?.toList) encBits encBits 1 1 :=
    ComputableInDegree.of_bounds
      ⟨12, fun bs => by simp only [encBits_apply, pow_one]; omega⟩
      ⟨1, fun _ => by simp⟩ ComputableInTimeAndSpace.getLast?_toList_bits
  have h2 : ComputableInDegree (List.dropLast (α := Bool)) encBits encBits 1 1 :=
    ComputableInDegree.of_bounds
      ⟨12, fun bs => by simp only [encBits_apply, pow_one]; omega⟩
      ⟨1, fun _ => by simp⟩ ComputableInTimeAndSpace.dropLast_bits
  exact bitsAppend h1.computableInPolyTime h2.computableInPolyTime

/-- `List.getLast?` on raw bitvectors is polynomial-time computable. -/
theorem computableInPolyTime_getLast?_bits :
    ComputableInPolyTime (List.getLast? (α := Bool)) encBits (encOption encBool) := by
  have h : ComputableInDegree (List.getLast? (α := Bool)) encBits (encOption encBool) 1 1 :=
    ComputableInDegree.of_bounds
      ⟨12, fun bs => by simp only [encBits_apply, pow_one]; omega⟩
      ⟨1, fun _ => by simp⟩ ComputableInTimeAndSpace.getLast?_bits
  exact h.computableInPolyTime

/-! ### Signed integer pairs `(pos, neg)` -/

/-- Nonnegative pair `(pos, neg)` representing the integer `(pos : ℤ) - (neg : ℤ)`. -/
abbrev IntPair : Type := ℕ × ℕ

/-- Binary encoding of signed integer pairs. -/
abbrev encIntPair : IntPair ↪ List Bool := encPair encNat encNat

/-- Interpret an `IntPair` as an integer. -/
def intPairToInt (z : IntPair) : ℤ := (z.1 : ℤ) - (z.2 : ℤ)

theorem intPairToInt_eq (z : IntPair) : intPairToInt z = (z.1 : ℤ) - (z.2 : ℤ) := by rfl

/-- Yates combine step on `IntPair`: `sign = true` computes `z1 + z0`, `sign = false` computes
`z1 - z0`. -/
def intPairCombine (sign : Bool) (z0 z1 : IntPair) : IntPair :=
  if sign then (z1.1 + z0.1, z1.2 + z0.2) else (z1.1 + z0.2, z1.2 + z0.1)

theorem intPairToInt_combine (sign : Bool) (z0 z1 : IntPair) :
    intPairToInt (intPairCombine sign z0 z1) =
      intPairToInt z1 + (if sign then (1 : ℤ) else -1) * intPairToInt z0 := by
  cases sign <;> simp only [intPairCombine, intPairToInt, ↓reduceIte, Bool.false_eq_true] <;>
    push_cast <;> ring

theorem intPairCombine_sum_le (sign : Bool) (z0 z1 : IntPair) :
    (intPairCombine sign z0 z1).1 + (intPairCombine sign z0 z1).2 =
      (z0.1 + z0.2) + (z1.1 + z1.2) := by
  cases sign <;> simp only [intPairCombine, ↓reduceIte, Bool.false_eq_true] <;> omega

/-- Coordinatewise `intPairCombine` on equal-length vectors. -/
def vecCombine (sign : Bool) (v0 v1 : List IntPair) : List IntPair :=
  (v0.zip v1).map fun q => intPairCombine sign q.1 q.2

theorem length_vecCombine (sign : Bool) (v0 v1 : List IntPair) :
    (vecCombine sign v0 v1).length = min v0.length v1.length := by
  simp [vecCombine]

theorem getD_vecCombine (sign : Bool) (v0 v1 : List IntPair) {j : ℕ}
    (hj0 : j < v0.length) (hj1 : j < v1.length) :
    (vecCombine sign v0 v1).getD j (0, 0) =
      intPairCombine sign (v0.getD j (0, 0)) (v1.getD j (0, 0)) := by
  have hj : j < (v0.zip v1).length := by simp [hj0, hj1]
  rw [vecCombine, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
    List.getElem_zip, List.getD_eq_getElem _ _ hj0, List.getD_eq_getElem _ _ hj1]

theorem mem_vecCombine_sum_le (sign : Bool) {v0 v1 : List IntPair} {M : ℕ}
    (h0 : ∀ z ∈ v0, z.1 + z.2 ≤ M) (h1 : ∀ z ∈ v1, z.1 + z.2 ≤ M) :
    ∀ z ∈ vecCombine sign v0 v1, z.1 + z.2 ≤ 2 * M := by
  intro z hz
  rcases List.mem_map.mp hz with ⟨⟨a, b⟩, hab, rfl⟩
  have ha : a ∈ v0 := List.of_mem_zip hab |>.1
  have hb : b ∈ v1 := List.of_mem_zip hab |>.2
  rw [intPairCombine_sum_le]
  dsimp only
  have := h0 a ha
  have := h1 b hb
  omega

/-- `vecCombine sign` is polynomial-time computable on binary-encoded `IntPair` lists. -/
theorem computableInPolyTime_vecCombine (sign : Bool) :
    ComputableInPolyTime (fun p : List IntPair × List IntPair => vecCombine sign p.1 p.2)
      (encPair (encList encIntPair) (encList encIntPair)) (encList encIntPair) := by
  have hcomb : ComputableInPolyTime
      (fun q : IntPair × IntPair => intPairCombine sign q.1 q.2)
      (encPair encIntPair encIntPair) encIntPair := by
    cases sign
    · simp only [intPairCombine, Bool.false_eq_true, ↓reduceIte]
      exact (binary_add' (by fun_prop) (by fun_prop)).prod
        (binary_add' (by fun_prop) (by fun_prop))
    · simp only [intPairCombine, ↓reduceIte]
      exact (binary_add' (by fun_prop) (by fun_prop)).prod
        (binary_add' (by fun_prop) (by fun_prop))
  exact (ComputableInPolyTime.map hcomb).comp (ComputableInPolyTime.zip encIntPair encIntPair)

/-! ### Single-list cyclic-butterfly trimmed Yates transform -/

/-- A single row of the trimmed Yates table: key bitvector plus vector of signed integer pairs. -/
abbrev YatesRow : Type := List Bool × List IntPair

/-- Framing encoding of a `YatesRow`. -/
abbrev encYatesRow : YatesRow ↪ List Bool := encPair encBits (encList encIntPair)

/-- First half of one cyclic-butterfly pass: emit all `0`-ending entries with keys rotated right. -/
def yatesStep0 (L : List YatesRow) : List YatesRow :=
  L.flatMap fun r => if r.1.getLast? == some false then [(rotR r.1, r.2)] else []

private def yatesStep1Next (q : Option (List IntPair) × YatesRow) : Option (List IntPair) :=
  if q.2.1.getLast? == some false then some q.2.2 else none

private def yatesStep1Emit (sign : Bool) (q : Option (List IntPair) × YatesRow) : List YatesRow :=
  if q.2.1.getLast? == some true then
    [(rotR q.2.1, vecCombine sign (q.1.getD []) q.2.2)]
  else []

/-- Second half of one cyclic-butterfly pass: pair each `1`-ending entry with the immediately
preceding `0`-ending entry, combine their vectors, and rotate keys right. -/
def yatesStep1 (sign : Bool) (L : List YatesRow) : List YatesRow :=
  streamFoldEmit yatesStep1Next (yatesStep1Emit sign) none L

/-- One full cyclic-butterfly trimmed Yates pass (`yatesStep0 L ++ yatesStep1 sign L`). -/
def yatesPass (sign : Bool) (L : List YatesRow) : List YatesRow :=
  yatesStep0 L ++ yatesStep1 sign L

/-- `n`-pass single-list cyclic-butterfly trimmed Yates transform. -/
def trimmedYates (sign : Bool) (n : ℕ) (L : List YatesRow) : List YatesRow :=
  (yatesPass sign)^[n] L

/-- Filtering `lexBounded m s` to strict weight `< s` yields `lexBounded m (s - 1)`. -/
theorem filter_lt_lexBounded (m s : ℕ) :
    (lexBounded m s).filter (fun bs => decide (bitWeight bs < s)) =
      if s = 0 then [] else lexBounded m (s - 1) := by
  cases s with
  | zero =>
    simp only [Nat.not_lt_zero, decide_false, ↓reduceIte]
    induction lexBounded m 0 <;> simp [*]
  | succ s' =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    refine eq_of_pairwise_lexLt ((pairwise_lexLt_lexBounded m (s' + 1)).filter _)
      (pairwise_lexLt_lexBounded m s')
      (fun x hx => (mem_lexBounded_iff.mp (List.mem_filter.mp hx).1).1)
      (fun x hx => (mem_lexBounded_iff.mp hx).1)
      fun x => ?_
    simp only [List.mem_filter, mem_lexBounded_iff, decide_eq_true_eq]
    omega

private theorem yatesStep1_flatMap_aux (sign : Bool) (s : ℕ) (F : List Bool → List IntPair)
    (P : List (List Bool)) (st : Option (List IntPair)) :
    streamFoldEmit yatesStep1Next (yatesStep1Emit sign) st
      (P.flatMap fun p =>
        if bitWeight p < s then
          [(p ++ [false], F (p ++ [false])), (p ++ [true], F (p ++ [true]))]
        else [(p ++ [false], F (p ++ [false]))]) =
      (P.filter fun p => decide (bitWeight p < s)).map fun p =>
        (true :: p, vecCombine sign (F (p ++ [false])) (F (p ++ [true]))) := by
  induction P generalizing st with
  | nil => simp
  | cons p Ps ih =>
    have hlast (b : Bool) : (p ++ [b]).getLast? = some b := by simp
    simp only [List.flatMap_cons, List.filter_cons]
    by_cases h : bitWeight p < s
    · simp only [h, ↓reduceIte, decide_true, List.map_cons, List.cons_append, List.nil_append,
        streamFoldEmit_cons, yatesStep1Emit, yatesStep1Next, hlast, beq_self_eq_true,
        Option.getD_some, rotR_append_singleton]
      have hne : (some false == some true) = false := by decide
      have hne2 : (some true == some false) = false := by decide
      simp only [hne, hne2, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      exact congrArg _ (ih none)
    · simp only [h, ↓reduceIte, decide_false, List.cons_append, List.nil_append,
        streamFoldEmit_cons, yatesStep1Emit, yatesStep1Next, hlast, beq_self_eq_true]
      have hne : (some false == some true) = false := by decide
      simp only [hne, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      exact ih (some (F (p ++ [false])))

/-- Exact single-pass functional behavior of `yatesPass` on a `lexBounded (m + 1) s` table. -/
theorem yatesPass_map_lexBounded (sign : Bool) (m s : ℕ) (F : List Bool → List IntPair) :
    yatesPass sign ((lexBounded (m + 1) s).map fun bs => (bs, F bs)) =
      (lexBounded (m + 1) s).map fun bs =>
        (bs, match bs with
          | false :: p => F (p ++ [false])
          | true :: p => vecCombine sign (F (p ++ [false])) (F (p ++ [true]))
          | [] => []) := by
  rw [yatesPass]
  conv_lhs => rw [lexBounded_succ, List.map_flatMap]
  conv_rhs => rw [lexBounded_succ_head, List.map_append]
  have h0 : yatesStep0 ((lexBounded m s).flatMap fun bs =>
      (if bitWeight bs < s then [bs ++ [false], bs ++ [true]] else [bs ++ [false]]).map
        fun a => (a, F a)) =
      ((lexBounded m s).map (false :: ·)).map fun bs =>
        (bs, match bs with
          | false :: p => F (p ++ [false])
          | true :: p => vecCombine sign (F (p ++ [false])) (F (p ++ [true]))
          | [] => []) := by
    rw [yatesStep0, List.flatMap_assoc, List.map_map]
    have hmap : ∀ (L : List (List Bool)) (g : List Bool → YatesRow),
        L.flatMap (fun a => [g a]) = L.map g := fun L g => by
      induction L <;> simp [*]
    rw [← hmap]
    congr 1; funext p
    have hlast (b : Bool) : (p ++ [b]).getLast? = some b := by simp
    by_cases h : bitWeight p < s
    · simp only [h, ↓reduceIte, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        hlast, beq_self_eq_true, rotR_append_singleton, Function.comp_apply]
      have hne : (some true == some false) = false := by decide
      simp [hne]
    · simp only [h, ↓reduceIte, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        hlast, beq_self_eq_true, rotR_append_singleton, Function.comp_apply, List.append_nil]
  have h1 : yatesStep1 sign ((lexBounded m s).flatMap fun bs =>
      (if bitWeight bs < s then [bs ++ [false], bs ++ [true]] else [bs ++ [false]]).map
        fun a => (a, F a)) =
      (if s = 0 then [] else (lexBounded m (s - 1)).map (true :: ·)).map fun bs =>
        (bs, match bs with
          | false :: p => F (p ++ [false])
          | true :: p => vecCombine sign (F (p ++ [false])) (F (p ++ [true]))
          | [] => []) := by
    rw [yatesStep1]
    have hrew : ((lexBounded m s).flatMap fun bs =>
        (if bitWeight bs < s then [bs ++ [false], bs ++ [true]] else [bs ++ [false]]).map
          fun a => (a, F a)) =
        (lexBounded m s).flatMap fun p =>
          if bitWeight p < s then
            [(p ++ [false], F (p ++ [false])), (p ++ [true], F (p ++ [true]))]
          else [(p ++ [false], F (p ++ [false]))] := by
      congr 1; funext p; split_ifs <;> rfl
    rw [hrew, yatesStep1_flatMap_aux, filter_lt_lexBounded]
    split_ifs <;> simp [List.map_map]
  rw [h0, h1]

/-- Functional recurrence describing `t` passes of `yatesPass`. -/
def yatesEval (sign : Bool) (F : List Bool → List IntPair) : ℕ → List Bool → List IntPair
  | 0, bs => F bs
  | t + 1, bs =>
    match bs with
    | false :: p => yatesEval sign F t (p ++ [false])
    | true :: p => vecCombine sign (yatesEval sign F t (p ++ [false]))
        (yatesEval sign F t (p ++ [true]))
    | [] => []

theorem iterate_yatesPass_map_lexBounded (sign : Bool) (n s t : ℕ)
    (hn : 0 < n ∨ t = 0) (F : List Bool → List IntPair) :
    (yatesPass sign)^[t] ((lexBounded n s).map fun bs => (bs, F bs)) =
      (lexBounded n s).map fun bs => (bs, yatesEval sign F t bs) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rcases hn with hn | h0
    · cases n with
      | zero => omega
      | succ m =>
        rw [Function.iterate_succ_apply', ih (Or.inl (Nat.succ_pos m)), yatesPass_map_lexBounded]
        rfl
    · omega

private theorem bitWeight_append_false_le {b : Bool} {p : List Bool} {s : ℕ}
    (hwt : bitWeight (b :: p) ≤ s) : bitWeight (p ++ [false]) ≤ s := by
  rw [bitWeight_append]
  have := hwt; simp only [bitWeight_cons] at this
  cases b <;> simp at this ⊢ <;> omega

private theorem bitWeight_append_true_le {p : List Bool} {s : ℕ}
    (hwt : bitWeight (true :: p) ≤ s) : bitWeight (p ++ [true]) ≤ s := by
  rw [bitWeight_append]
  have := hwt; simp only [bitWeight_cons, ↓reduceIte] at this
  simp only [bitWeight_cons, bitWeight_nil, ↓reduceIte, add_zero]; omega

theorem yatesEval_bounds (sign : Bool) {n s W M : ℕ} {F : List Bool → List IntPair}
    (hF : ∀ bs, bs.length = n → bitWeight bs ≤ s →
      (F bs).length = W ∧ ∀ z ∈ F bs, z.1 + z.2 ≤ M) :
    ∀ t ≤ n, ∀ bs, bs.length = n → bitWeight bs ≤ s →
      (yatesEval sign F t bs).length = W ∧ ∀ z ∈ yatesEval sign F t bs, z.1 + z.2 ≤ 2 ^ t * M := by
  intro t
  induction t with
  | zero =>
    intro _ bs hlen hwt
    simpa [yatesEval] using hF bs hlen hwt
  | succ t ih =>
    intro ht bs hlen hwt
    cases bs with
    | nil =>
      simp only [List.length_nil] at hlen
      omega
    | cons b p =>
      have hp0_len : (p ++ [false]).length = n := by simpa using hlen
      have hp0_wt : bitWeight (p ++ [false]) ≤ s := bitWeight_append_false_le hwt
      cases b with
      | false =>
        obtain ⟨hl0, hb0⟩ := ih (by omega) (p ++ [false]) hp0_len hp0_wt
        refine ⟨hl0, fun z hz => (hb0 z hz).trans ?_⟩
        rw [pow_succ', Nat.mul_assoc]
        exact Nat.le_mul_of_pos_left _ (by decide)
      | true =>
        have hp1_len : (p ++ [true]).length = n := by simpa using hlen
        have hp1_wt : bitWeight (p ++ [true]) ≤ s := bitWeight_append_true_le hwt
        obtain ⟨hl0, hb0⟩ := ih (by omega) (p ++ [false]) hp0_len hp0_wt
        obtain ⟨hl1, hb1⟩ := ih (by omega) (p ++ [true]) hp1_len hp1_wt
        refine ⟨by rw [yatesEval, length_vecCombine, hl0, hl1, min_self], fun z hz => ?_⟩
        have h2 := mem_vecCombine_sum_le sign hb0 hb1 z hz
        rw [pow_succ']
        linarith

theorem yatesEval_true_snd_zero {n s : ℕ} {F : List Bool → List IntPair}
    (hF : ∀ bs, bs.length = n → bitWeight bs ≤ s → ∀ z ∈ F bs, z.2 = 0) :
    ∀ t ≤ n, ∀ bs, bs.length = n → bitWeight bs ≤ s →
      ∀ z ∈ yatesEval true F t bs, z.2 = 0 := by
  intro t
  induction t with
  | zero => intro _ bs h1 h2; exact hF bs h1 h2
  | succ t ih =>
    intro ht bs hlen hwt z hz
    cases bs with
    | nil => simp only [List.length_nil] at hlen; omega
    | cons b p =>
      have hp0_len : (p ++ [false]).length = n := by simpa using hlen
      have hp0_wt : bitWeight (p ++ [false]) ≤ s := bitWeight_append_false_le hwt
      cases b with
      | false => exact ih (by omega) (p ++ [false]) hp0_len hp0_wt z hz
      | true =>
        have hp1_len : (p ++ [true]).length = n := by simpa using hlen
        have hp1_wt : bitWeight (p ++ [true]) ≤ s := bitWeight_append_true_le hwt
        rw [yatesEval, vecCombine, List.mem_map] at hz
        rcases hz with ⟨⟨a, c⟩, hac, rfl⟩
        have ha := ih (by omega) (p ++ [false]) hp0_len hp0_wt a (List.of_mem_zip hac).1
        have hc := ih (by omega) (p ++ [true]) hp1_len hp1_wt c (List.of_mem_zip hac).2
        simp [intPairCombine, ha, hc]

private theorem setOfBits_rotate_step {n t : ℕ} (ht : t < n) (p : List Bool)
    (hp : p.length + 1 = n) (b : Bool) :
    let idx : Fin n := ⟨n - 1 - t, by omega⟩
    (b = false → idx ∉ setOfBits n ((p ++ [false]).rotate t)) ∧
    (b = true → idx ∈ setOfBits n ((p ++ [true]).rotate t) ∧
      (setOfBits n ((p ++ [true]).rotate t)).erase idx =
        setOfBits n ((p ++ [false]).rotate t)) := by
  intro idx
  have hlen (c : Bool) : ((p ++ [c]).rotate t).length = n := by
    rw [List.length_rotate, List.length_append, List.length_singleton, hp]
  have hget (c : Bool) (i : Fin n) :
      ((p ++ [c]).rotate t).getD i.val false =
        (p ++ [c]).getD ((i.val + t) % n) false := by
    have hi1 : i.val < ((p ++ [c]).rotate t).length := by rw [hlen c]; exact i.isLt
    have hi2 : (i.val + t) % n < (p ++ [c]).length := by
      rw [List.length_append, List.length_singleton, hp]
      exact Nat.mod_lt _ (by omega)
    rw [List.getD_eq_getElem _ _ hi1, List.getElem_rotate, List.getD_eq_getElem _ _ hi2]
    congr 1
    simp [hp]
  have hidx_mod : (idx.val + t) % n = n - 1 := by
    dsimp only [idx]
    have : n - 1 - t + t = n - 1 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  have hne_mod : ∀ i : Fin n, i ≠ idx → (i.val + t) % n < p.length := by
    intro i hi
    have hval : i.val ≠ n - 1 - t := fun h => hi (Fin.ext h)
    have hmod_lt : (i.val + t) % n < n := Nat.mod_lt _ (by omega)
    have hmod_ne : (i.val + t) % n ≠ n - 1 := by
      intro h
      by_cases hlt : i.val + t < n
      · rw [Nat.mod_eq_of_lt hlt] at h; omega
      · have hsub : (i.val + t) % n = i.val + t - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at h; omega
    omega
  constructor
  · rintro rfl
    rw [mem_setOfBits_iff, hget false idx, hidx_mod]
    have hlast : (p ++ [false]).getD (n - 1) false = false := by
      rw [List.getD_eq_getElem _ _ (by simp [hp]; omega), List.getElem_append_right (by omega)]
      simp [show n - 1 - p.length = 0 by omega]
    rw [hlast]; decide
  · rintro rfl
    have hmem : idx ∈ setOfBits n ((p ++ [true]).rotate t) := by
      rw [mem_setOfBits_iff, hget true idx, hidx_mod]
      rw [List.getD_eq_getElem _ _ (by simp [hp]; omega), List.getElem_append_right (by omega)]
      simp [show n - 1 - p.length = 0 by omega]
    refine ⟨hmem, ?_⟩
    ext i
    by_cases hi : i = idx
    · subst hi
      simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, false_iff]
      rw [mem_setOfBits_iff, hget false idx, hidx_mod]
      rw [List.getD_eq_getElem _ _ (by simp [hp]; omega), List.getElem_append_right (by omega)]
      simp [show n - 1 - p.length = 0 by omega]
    · simp only [Finset.mem_erase, ne_eq, hi, not_false_eq_true, true_and, mem_setOfBits_iff,
        hget true i, hget false i]
      have hlt := hne_mod i hi
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt,
        List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt]

private def revCoords (n t : ℕ) (ht : t ≤ n) : List (Fin n) :=
  List.ofFn fun r : Fin t => ⟨n - 1 - r.val, by omega⟩

private theorem nodup_revCoords (n t : ℕ) (ht : t ≤ n) : (revCoords n t ht).Nodup := by
  rw [revCoords, List.nodup_ofFn]
  intro a b hab
  have := congrArg Fin.val hab
  dsimp only at this
  exact Fin.ext (by omega)

private theorem mem_revCoords_all (n : ℕ) (i : Fin n) : i ∈ revCoords n n le_rfl := by
  rw [revCoords, List.mem_ofFn]
  refine ⟨⟨n - 1 - i.val, by omega⟩, Fin.ext (by dsimp only; omega)⟩

private theorem revCoords_succ (n t : ℕ) (ht : t + 1 ≤ n) :
    revCoords n (t + 1) ht = revCoords n t (by omega) ++ [⟨n - 1 - t, by omega⟩] := by
  unfold revCoords
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  simp only [List.length_ofFn] at hi₁
  by_cases h : i < t
  · rw [List.getElem_append_left (by simp [h]), List.getElem_ofFn, List.getElem_ofFn]
  · have hit : i = t := by omega
    subst hit
    rw [List.getElem_append_right (by simp), List.getElem_ofFn]
    simp

/-- Exact equivalence between `yatesEval` and `Cslib.BitString.yatesTransform` at every pass
`t ≤ n`. -/
private theorem yatesEval_eq_yatesTransform (sign : Bool) {n s W M : ℕ}
    {F : List Bool → List IntPair}
    (hF : ∀ bs, bs.length = n → bitWeight bs ≤ s →
      (F bs).length = W ∧ ∀ z ∈ F bs, z.1 + z.2 ≤ M)
    {j : ℕ} (hj : j < W) :
    let f₀ : Finset (Fin n) → ℤ := fun S =>
      if S.card ≤ s then intPairToInt ((F (bitsOfFinset S)).getD j (0, 0)) else 0
    ∀ (t : ℕ) (ht : t ≤ n) (bs : List Bool), bs.length = n → bitWeight bs ≤ s →
      intPairToInt ((yatesEval sign F t bs).getD j (0, 0)) =
        Cslib.BitString.yatesTransform (if sign then (1 : ℤ) else -1)
          (revCoords n t ht) f₀ (setOfBits n (bs.rotate t)) := by
  intro f₀ t
  induction t with
  | zero =>
    intro _ bs hlen hwt
    simp only [yatesEval, revCoords, List.ofFn_zero, yatesTransform_nil, List.rotate_zero, f₀]
    have hcard : (setOfBits n bs).card ≤ s := by
      rw [← bitWeight_eq_card_setOfBits hlen]; exact hwt
    simp only [hcard, ↓reduceIte, bitsOfFinset_setOfBits hlen]
  | succ t ih =>
    intro ht bs hlen hwt
    cases bs with
    | nil => simp only [List.length_nil] at hlen; omega
    | cons b p =>
      have hp : p.length + 1 = n := by simpa using hlen
      rw [revCoords_succ n t ht, yatesTransform_append, yatesTransform_cons, yatesTransform_nil,
        List.rotate_cons_succ]
      have hrot := setOfBits_rotate_step (by omega : t < n) p hp b
      have hp0_len : (p ++ [false]).length = n := by simp [hp]
      have hp0_wt : bitWeight (p ++ [false]) ≤ s := bitWeight_append_false_le hwt
      cases b with
      | false =>
        have hnot := hrot.1 rfl
        simp only [yatesEval, Cslib.BitString.yatesPass, hnot, ↓reduceIte]
        exact ih (by omega) (p ++ [false]) hp0_len hp0_wt
      | true =>
        obtain ⟨hmem, herase⟩ := hrot.2 rfl
        have hp1_len : (p ++ [true]).length = n := by simp [hp]
        have hp1_wt : bitWeight (p ++ [true]) ≤ s := bitWeight_append_true_le hwt
        have hbd0 := (yatesEval_bounds sign hF t (by omega) (p ++ [false]) hp0_len hp0_wt).1
        have hbd1 := (yatesEval_bounds sign hF t (by omega) (p ++ [true]) hp1_len hp1_wt).1
        rw [yatesEval, getD_vecCombine sign _ _ (by omega) (by omega), intPairToInt_combine]
        rw [ih (by omega) (p ++ [false]) hp0_len hp0_wt,
          ih (by omega) (p ++ [true]) hp1_len hp1_wt]
        simp only [Cslib.BitString.yatesPass, hmem, ↓reduceIte, herase, zsmul_eq_mul, Int.cast_id]

/-- **Main correctness theorem for `trimmedYates`**: on any `lexBounded n s` table of uniform
width `W`, `trimmedYates true n` computes `subsetZeta` and `trimmedYates false n` computes
`subsetMobius` on every coordinate `j < W` and every subset of size `≤ s`. -/
theorem trimmedYates_correct (sign : Bool) {n s W M : ℕ}
    {F : List Bool → List IntPair}
    (hF : ∀ bs, bs.length = n → bitWeight bs ≤ s →
      (F bs).length = W ∧ ∀ z ∈ F bs, z.1 + z.2 ≤ M) :
    trimmedYates sign n ((lexBounded n s).map fun bs => (bs, F bs)) =
      (lexBounded n s).map (fun bs => (bs, yatesEval sign F n bs)) ∧
    (∀ bs, bs.length = n → bitWeight bs ≤ s →
      (yatesEval sign F n bs).length = W ∧
      (∀ z ∈ yatesEval sign F n bs, z.1 + z.2 ≤ 2 ^ n * M) ∧
      ∀ j < W,
        let f₀ : Finset (Fin n) → ℤ := fun S =>
          if S.card ≤ s then intPairToInt ((F (bitsOfFinset S)).getD j (0, 0)) else 0
        intPairToInt ((yatesEval sign F n bs).getD j (0, 0)) =
          if sign then subsetZeta f₀ (setOfBits n bs) else subsetMobius f₀ (setOfBits n bs)) := by
  refine ⟨iterate_yatesPass_map_lexBounded sign n s n (by omega) F, fun bs hlen hwt => ?_⟩
  have hbd : (yatesEval sign F n bs).length = W ∧
      ∀ z ∈ yatesEval sign F n bs, z.1 + z.2 ≤ 2 ^ n * M :=
    yatesEval_bounds sign hF n le_rfl bs hlen hwt
  refine ⟨hbd.1, hbd.2, fun j hj => ?_⟩
  dsimp only
  set f₀ : Finset (Fin n) → ℤ := fun S =>
    if S.card ≤ s then intPairToInt ((F (bitsOfFinset S)).getD j (0, 0)) else 0
  have htr := yatesEval_eq_yatesTransform sign hF hj n le_rfl bs hlen hwt
  rw [show bs.rotate n = bs by rw [← hlen, List.rotate_length]] at htr
  rw [htr]
  have hsub : setOfBits n bs ⊆ (revCoords n n le_rfl).toFinset := by
    intro i _
    exact List.mem_toFinset.mpr (mem_revCoords_all n i)
  cases sign with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact yatesTransform_neg_one_apply (nodup_revCoords n n le_rfl) f₀ hsub
  | true =>
    simp only [↓reduceIte]
    rw [yatesTransform_apply_of_subset (1 : ℤ) (nodup_revCoords n n le_rfl) f₀ hsub, subsetZeta]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp

/-! ### Multi-tape Turing-machine complexity of `yatesPass` and `trimmedYates` -/

private theorem streamState_yatesStep1Next (L : List YatesRow) (j : ℕ) :
    streamState (none : Option (List IntPair)) yatesStep1Next L j = none ∨
      ∃ r ∈ L, streamState (none : Option (List IntPair)) yatesStep1Next L j = some r.2 := by
  have haux : ∀ (xs : List YatesRow) (st : Option (List IntPair)), xs ⊆ L →
      (st = none ∨ ∃ r ∈ L, st = some r.2) →
      xs.foldl (fun s a => yatesStep1Next (s, a)) st = none ∨
        ∃ r ∈ L, xs.foldl (fun s a => yatesStep1Next (s, a)) st = some r.2 := by
    intro xs
    induction xs with
    | nil => intro st _ hst; exact hst
    | cons a xs ih =>
      intro st hsub _
      simp only [List.foldl_cons, yatesStep1Next]
      refine ih _ (fun z hz => hsub (List.mem_cons_of_mem _ hz)) ?_
      split_ifs
      · exact Or.inr ⟨a, hsub List.mem_cons_self, rfl⟩
      · exact Or.inl rfl
  exact haux (L.take j) none (List.take_subset j L) (Or.inl rfl)

/-- One cyclic-butterfly pass `yatesPass sign` is computable in linear pass count times
polynomial in the maximum row length. -/
theorem computableInO_yatesPass (sign : Bool) :
    ∃ d, ComputableInO (yatesPass sign) (encList encYatesRow) (encList encYatesRow)
      (fun L => (encList encYatesRow L).length +
        (L.length + 1) * (listMax (fun r => (encYatesRow r).length) L + 1) ^ d)
      (fun L => (encList encYatesRow L).length +
        (L.length + 1) * (listMax (fun r => (encYatesRow r).length) L + 1) ^ d) := by
  have hlast_false : ComputableInPolyTime
      (fun r : YatesRow => r.1.getLast? == some false) encYatesRow encBool := by
    have heq : (fun r : YatesRow => r.1.getLast? == some false) =
        fun r => decide (r.1.getLast? = some false) := by
      funext r; cases r.1.getLast? with | none => rfl | some b => cases b <;> rfl
    rw [heq]
    exact (ComputableInDegree.eq (encOption encBool)).computableInPolyTime.comp
      ((computableInPolyTime_getLast?_bits.comp (fst encBits (encList encIntPair))).prod
        (const (some false)))
  have hlast_true : ComputableInPolyTime
      (fun r : YatesRow => r.1.getLast? == some true) encYatesRow encBool := by
    have heq : (fun r : YatesRow => r.1.getLast? == some true) =
        fun r => decide (r.1.getLast? = some true) := by
      funext r; cases r.1.getLast? with | none => rfl | some b => cases b <;> rfl
    rw [heq]
    exact (ComputableInDegree.eq (encOption encBool)).computableInPolyTime.comp
      ((computableInPolyTime_getLast?_bits.comp (fst encBits (encList encIntPair))).prod
        (const (some true)))
  -- `yatesStep0` via `streamFlatMap`
  have hcb0 : ComputableInPolyTime
      (fun q : Unit × YatesRow =>
        if q.2.1.getLast? == some false then [(rotR q.2.1, q.2.2)] else [])
      (encPair encUnit encYatesRow) (encList encYatesRow) :=
    (hlast_false.comp (snd encUnit encYatesRow)).ite
      (((computableInPolyTime_rotR.comp ((fst encBits (encList encIntPair)).comp
        (snd encUnit encYatesRow))).prod
        ((snd encBits (encList encIntPair)).comp (snd encUnit encYatesRow))).cons' (const []))
      (const [])
  obtain ⟨d0, h0_raw⟩ := computableInO_streamFlatMap hcb0
  have hwrap0 : ComputableInO (fun L : List YatesRow => ((), L))
      (encList encYatesRow) (encPair encUnit (encList encYatesRow))
      (fun L => (encList encYatesRow L).length) (fun L => (encList encYatesRow L).length) := by
    have hp := (ComputableInO.const (encIn := encList encYatesRow) (encMid := encUnit) ()).prod
      (ComputableInO.id' (encMid := encList encYatesRow))
    exact hp.mono 2 (fun _ => by omega) (fun _ => by omega)
  have h0 : ComputableInO yatesStep0 (encList encYatesRow) (encList encYatesRow)
      (fun L => (encList encYatesRow L).length +
        (L.length + 1) * (listMax (fun r => (encYatesRow r).length) L + 1) ^ d0)
      (fun L => (encList encYatesRow L).length +
        (L.length + 1) * (listMax (fun r => (encYatesRow r).length) L + 1) ^ d0) :=
    ((h0_raw.comp hwrap0).of_enc_eq fun L => rfl).mono 4
      (fun L => by
        simp only [length_encPair, encUnit_apply, List.length_nil, zero_add]; omega)
      (fun L => by
        simp only [length_encPair, encUnit_apply, List.length_nil, zero_add]; omega)
  -- `yatesStep1` via `streamFoldEmit`
  have hnext1 : ComputableInPolyTime yatesStep1Next
      (encPair (encOption (encList encIntPair)) encYatesRow) (encOption (encList encIntPair)) :=
    (hlast_false.comp (snd (encOption (encList encIntPair)) encYatesRow)).ite
      ((optionSome (encList encIntPair)).comp
        ((snd encBits (encList encIntPair)).comp
          (snd (encOption (encList encIntPair)) encYatesRow)))
      (const none)
  have hemit1 : ComputableInPolyTime (yatesStep1Emit sign)
      (encPair (encOption (encList encIntPair)) encYatesRow) (encList encYatesRow) := by
    have hget : ComputableInPolyTime
        (fun q : Option (List IntPair) × YatesRow => q.1.getD [])
        (encPair (encOption (encList encIntPair)) encYatesRow) (encList encIntPair) :=
      (ComputableInDegree.getD (enc₁ := encList encIntPair)
        (enc := encOption (encList encIntPair)) []).computableInPolyTime.comp
        (fst (encOption (encList encIntPair)) encYatesRow)
    have hcomb := (computableInPolyTime_vecCombine sign).comp
      (hget.prod ((snd encBits (encList encIntPair)).comp
        (snd (encOption (encList encIntPair)) encYatesRow)))
    have hrot := computableInPolyTime_rotR.comp
      ((fst encBits (encList encIntPair)).comp
        (snd (encOption (encList encIntPair)) encYatesRow))
    exact (hlast_true.comp (snd (encOption (encList encIntPair)) encYatesRow)).ite
      ((hrot.prod hcomb).cons' (const [])) (const [])
  obtain ⟨d1, h1_raw⟩ := computableInO_streamFoldEmit
    (encA := encYatesRow) (encS := encOption (encList encIntPair)) (encB := encYatesRow)
    hnext1 hemit1
    (fun p => (encOption (encList encIntPair) p.1).length +
      listMax (fun r => (encYatesRow r).length) p.2 + 2)
    (fun p j _ => by
      -- For `p.1 = none`, state is `none` or `some r.2`; in general handle arbitrary `p.1`.
      have hgen : ∀ (xs : List YatesRow) (st : Option (List IntPair)), xs ⊆ p.2 →
          (st = p.1 ∨ st = none ∨ ∃ r ∈ p.2, st = some r.2) →
          (xs.foldl (fun s a => yatesStep1Next (s, a)) st = p.1 ∨
            xs.foldl (fun s a => yatesStep1Next (s, a)) st = none ∨
            ∃ r ∈ p.2, xs.foldl (fun s a => yatesStep1Next (s, a)) st = some r.2) := by
        intro xs
        induction xs with
        | nil => intro st _ h; exact h
        | cons a xs ih =>
          intro st hsub _
          simp only [List.foldl_cons, yatesStep1Next]
          refine ih _ (fun z hz => hsub (List.mem_cons_of_mem _ hz)) ?_
          split_ifs
          · exact Or.inr (Or.inr ⟨a, hsub List.mem_cons_self, rfl⟩)
          · exact Or.inr (Or.inl rfl)
      rcases hgen (p.2.take j) p.1 (List.take_subset j p.2) (Or.inl rfl) with h | h | ⟨r, hr, h⟩
      · rw [streamState, h]; omega
      · rw [streamState, h, encOption_none]; simp
      · rw [streamState, h, encOption_some, List.length_cons]
        have hle := le_listMax (f := fun r => (encYatesRow r).length) hr
        have hlen_r : (encList encIntPair r.2).length ≤ (encYatesRow r).length := by
          rw [length_encPair]; omega
        omega)
    (fun p j hj => (le_listMax (f := fun r => (encYatesRow r).length) (List.getElem_mem hj)).trans
      (by omega))
  have hwrap1 : ComputableInO (fun L : List YatesRow => ((none : Option (List IntPair)), L))
      (encList encYatesRow) (encPair (encOption (encList encIntPair)) (encList encYatesRow))
      (fun L => (encList encYatesRow L).length) (fun L => (encList encYatesRow L).length) := by
    have hp := (ComputableInO.const (encIn := encList encYatesRow)
      (encMid := encOption (encList encIntPair)) (none : Option (List IntPair))).prod
      (ComputableInO.id' (encMid := encList encYatesRow))
    exact hp.mono 2 (fun _ => by omega) (fun _ => by omega)
  have h1 : ComputableInO (yatesStep1 sign) (encList encYatesRow) (encList encYatesRow)
      (fun L => (encList encYatesRow L).length +
        (L.length + 1) * (listMax (fun r => (encYatesRow r).length) L + 1) ^ d1)
      (fun L => (encList encYatesRow L).length +
        (L.length + 1) * (listMax (fun r => (encYatesRow r).length) L + 1) ^ d1) := by
    have hcomp := (h1_raw.comp hwrap1).of_enc_eq fun L => rfl
    refine hcomp.mono (3 ^ d1 + 4) (fun L => ?_) (fun L => ?_)
    all_goals
      dsimp only [Function.comp_apply]
      rw [length_encPair, encOption_none, List.length_nil, Nat.mul_zero, zero_add, zero_add]
      set A := (encList encYatesRow L).length
      set M := (L.length + 1) * (listMax (fun r => (encYatesRow r).length) L + 1) ^ d1
      have h3 : (listMax (fun r => (encYatesRow r).length) L + 2 + 1) ^ d1 ≤
          3 ^ d1 * (listMax (fun r => (encYatesRow r).length) L + 1) ^ d1 :=
        (Nat.pow_le_pow_left (by omega) d1).trans_eq (Nat.mul_pow _ _ _)
      have hmul : (L.length + 1) * (listMax (fun r => (encYatesRow r).length) L + 2 + 1) ^ d1 ≤
          3 ^ d1 * M := by
        calc _ ≤ (L.length + 1) *
              (3 ^ d1 * (listMax (fun r => (encYatesRow r).length) L + 1) ^ d1) :=
              Nat.mul_le_mul_left _ h3
          _ = 3 ^ d1 * M := by ring
      have hA : 2 * A ≤ (3 ^ d1 + 4) * A :=
        Nat.mul_le_mul_right A ((by decide : 2 ≤ 4).trans (Nat.le_add_left 4 _))
      have hM : 3 ^ d1 * M ≤ (3 ^ d1 + 4) * M := Nat.mul_le_mul_right M (Nat.le_add_right _ 4)
      have h1 : 1 ≤ 3 ^ d1 + 4 := (by decide : 1 ≤ 4).trans (Nat.le_add_left 4 _)
      calc A + (1 + A + (L.length + 1) * (listMax (fun r => (encYatesRow r).length) L + 2 + 1) ^ d1)
          ≤ 2 * A + 3 ^ d1 * M + 1 := by omega
        _ ≤ (3 ^ d1 + 4) * A + (3 ^ d1 + 4) * M + (3 ^ d1 + 4) := by omega
        _ = (3 ^ d1 + 4) * (A + M + 1) := by ring
  let d := max d0 d1
  have happ := ComputableInO.listAppend' h0 h1
  refine ⟨d, happ.mono 4 (fun L => ?_) (fun L => ?_)⟩
  all_goals
    have hle0 : (listMax (fun r => (encYatesRow r).length) L + 1) ^ d0 ≤
        (listMax (fun r => (encYatesRow r).length) L + 1) ^ d :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    have hle1 : (listMax (fun r => (encYatesRow r).length) L + 1) ^ d1 ≤
        (listMax (fun r => (encYatesRow r).length) L + 1) ^ d :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
    have hm0 := Nat.mul_le_mul_left (L.length + 1) hle0
    have hm1 := Nat.mul_le_mul_left (L.length + 1) hle1
    omega

/-- Encoding length bound for a single `YatesRow` whose key has length `n` and whose vector has
length `W` with each integer pair satisfying `z.1 + z.2 < 2 ^ Bbits`. -/
theorem length_encYatesRow_le {r : YatesRow} {n W Bbits : ℕ}
    (hk : r.1.length = n) (hv : r.2.length = W)
    (hz : ∀ z ∈ r.2, z.1 + z.2 < 2 ^ Bbits) :
    (encYatesRow r).length ≤ 2 * n + 1 + W * (6 * Bbits + 5) := by
  rw [length_encPair, encBits_apply, hk]
  have hlist : (encList encIntPair r.2).length ≤ W * (2 * (3 * Bbits + 2) + 1) := by
    have h1 := length_encList_le encIntPair r.2 (b := 3 * Bbits + 2) fun z hzr => by
      have hsum := hz z hzr
      have h1 : (encNat z.1).length ≤ Bbits := length_encNat_le_of_lt_two_pow (by omega)
      have h2 : (encNat z.2).length ≤ Bbits := length_encNat_le_of_lt_two_pow (by omega)
      rw [length_encPair]
      omega
    rw [hv] at h1
    exact h1
  have hmul : W * (2 * (3 * Bbits + 2) + 1) = W * (6 * Bbits + 5) := by ring
  omega

/-- Generic multi-tape complexity wrapper for `trimmedYates sign`: iterates `yatesPass sign`
`n x` times over a `lexBounded (n x) (s x)` table of width `W x` and initial value bound
`M x < 2 ^ (P x)`. -/
theorem computableInO_trimmedYates {γ : Type} {encIn : γ ↪ List Bool} (sign : Bool)
    {n s W P : γ → ℕ} {init : γ → List YatesRow}
    {Tn Sn Ti Si : γ → ℕ}
    (hn : ComputableInO n encIn encNat Tn Sn)
    (hinit : ComputableInO init encIn (encList encYatesRow) Ti Si)
    (htab : ∀ x, ∃ F : List Bool → List IntPair,
      init x = (lexBounded (n x) (s x)).map (fun bs => (bs, F bs)) ∧
      ∀ bs, bs.length = n x → bitWeight bs ≤ s x →
        (F bs).length = W x ∧ ∀ z ∈ F bs, z.1 + z.2 < 2 ^ P x) :
    ∃ d, ComputableInO (fun x => trimmedYates sign (n x) (init x)) encIn (encList encYatesRow)
      (fun x => Tn x + Ti x +
        (n x + 1) * ((∑ i ∈ Finset.range (s x + 1), (n x).choose i) + 1) *
          (n x + W x + P x + 1) ^ d + (n x + 1) * ((encNat (n x)).length + 1) ^ 2)
      (fun x => Sn x + Si x +
        ((∑ i ∈ Finset.range (s x + 1), (n x).choose i) + 1) *
          (n x + W x + P x + 1) ^ d + (encNat (n x)).length) := by
  obtain ⟨dp, hpass⟩ := computableInO_yatesPass sign
  let S : γ → ℕ := fun x => ∑ i ∈ Finset.range (s x + 1), (n x).choose i
  let rowCap : γ → ℕ := fun x => 16 * (n x + W x + P x + 1) ^ 2
  let R : γ → ℕ := fun x => (S x + 1) * (16 * (n x + W x + P x + 1) ^ 2 + 4) ^ (dp + 2)
  have hiter : ∀ x k, k ≤ n x →
      let st := (yatesPass sign)^[k] (init x)
      (encList encYatesRow st).length ≤ R x ∧
      (encList encYatesRow st).length +
        (st.length + 1) * (listMax (fun r => (encYatesRow r).length) st + 1) ^ dp ≤ R x := by
    intro x k hk
    obtain ⟨F, hinit_eq, hF⟩ := htab x
    have hst : (yatesPass sign)^[k] (init x) =
        (lexBounded (n x) (s x)).map fun bs => (bs, yatesEval sign F k bs) := by
      rw [hinit_eq]
      exact iterate_yatesPass_map_lexBounded sign (n x) (s x) k (by omega) F
    have hlen : ((yatesPass sign)^[k] (init x)).length = S x := by
      rw [hst, List.length_map, length_lexBounded]
    have hrow : ∀ r ∈ (yatesPass sign)^[k] (init x), (encYatesRow r).length ≤ rowCap x := by
      intro r hr
      rw [hst, List.mem_map] at hr
      obtain ⟨bs, hbs, rfl⟩ := hr
      obtain ⟨hbs_len, hbs_wt⟩ := mem_lexBounded_iff.mp hbs
      have hbd : (yatesEval sign F k bs).length = W x ∧
          ∀ z ∈ yatesEval sign F k bs, z.1 + z.2 < 2 ^ (k + P x) := by
        cases hnx : n x with
        | zero =>
          have hk0 : k = 0 := by omega
          subst hk0
          obtain ⟨h1, h2⟩ := hF bs hbs_len hbs_wt
          rw [zero_add]
          exact ⟨h1, h2⟩
        | succ m =>
          have hF' : ∀ bs', bs'.length = n x → bitWeight bs' ≤ s x →
              (F bs').length = W x ∧ ∀ z ∈ F bs', z.1 + z.2 ≤ 2 ^ P x - 1 := by
            intro bs' h1 h2
            obtain ⟨a, b⟩ := hF bs' h1 h2
            exact ⟨a, fun z hz => Nat.le_sub_one_of_lt (b z hz)⟩
          obtain ⟨h1, h2⟩ := yatesEval_bounds sign hF' k hk bs hbs_len hbs_wt
          refine ⟨h1, fun z hz => ?_⟩
          have hlt : 2 ^ k * (2 ^ P x - 1) < 2 ^ (k + P x) := by
            rw [pow_add]
            exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one)
              (Nat.two_pow_pos _)
          exact (h2 z hz).trans_lt hlt
      have hlt_np : ∀ z ∈ yatesEval sign F k bs, z.1 + z.2 < 2 ^ (n x + P x) :=
        fun z hz => (hbd.2 z hz).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have hle := length_encYatesRow_le (r := (bs, yatesEval sign F k bs)) hbs_len hbd.1 hlt_np
      dsimp only [rowCap]
      have hA : 2 * n x + 1 ≤ 2 * (n x + W x + P x + 1) := by omega
      have hB : 6 * (n x + P x) + 5 ≤ 6 * (n x + W x + P x + 1) := by omega
      have hW : W x ≤ n x + W x + P x + 1 := by omega
      have hsq : n x + W x + P x + 1 ≤ (n x + W x + P x + 1) ^ 2 :=
        Nat.le_self_pow two_ne_zero _
      nlinarith
    have hmax : listMax (fun r => (encYatesRow r).length) ((yatesPass sign)^[k] (init x)) ≤
        rowCap x := listMax_le hrow
    have hlist_enc : (encList encYatesRow ((yatesPass sign)^[k] (init x))).length ≤
        S x * (2 * rowCap x + 1) := by
      have h1 := length_encList_le encYatesRow _ hrow
      rwa [hlen] at h1
    have hbase : 1 ≤ rowCap x + 4 := by omega
    have hpow_dp1 : (rowCap x + 1) ^ dp ≤ (rowCap x + 4) ^ (dp + 1) := by
      have h1 : (rowCap x + 1) ^ dp ≤ (rowCap x + 4) ^ dp := Nat.pow_le_pow_left (by omega) dp
      exact h1.trans (Nat.pow_le_pow_right hbase (by omega))
    have hpow_lin : 2 * rowCap x + 1 ≤ 2 * (rowCap x + 4) ^ (dp + 1) := by
      have h1 : rowCap x + 4 ≤ (rowCap x + 4) ^ (dp + 1) := Nat.le_self_pow (by omega) _
      omega
    have hpow_tot : 3 * (rowCap x + 4) ^ (dp + 1) ≤ (rowCap x + 4) ^ (dp + 2) := by
      have hge4 : 3 ≤ rowCap x + 4 := by omega
      calc 3 * (rowCap x + 4) ^ (dp + 1)
          ≤ (rowCap x + 4) * (rowCap x + 4) ^ (dp + 1) := Nat.mul_le_mul_right _ hge4
        _ = (rowCap x + 4) ^ (dp + 2) := (pow_succ' _ _).symm
    have henc_le : (encList encYatesRow ((yatesPass sign)^[k] (init x))).length ≤
        2 * (S x + 1) * (rowCap x + 4) ^ (dp + 1) := by
      calc (encList encYatesRow ((yatesPass sign)^[k] (init x))).length
          ≤ S x * (2 * rowCap x + 1) := hlist_enc
        _ ≤ (S x + 1) * (2 * (rowCap x + 4) ^ (dp + 1)) :=
            Nat.mul_le_mul (Nat.le_succ _) hpow_lin
        _ = 2 * (S x + 1) * (rowCap x + 4) ^ (dp + 1) := by ring
    have h2 : (((yatesPass sign)^[k] (init x)).length + 1) *
        (listMax (fun r => (encYatesRow r).length) ((yatesPass sign)^[k] (init x)) + 1) ^ dp ≤
        (S x + 1) * (rowCap x + 4) ^ (dp + 1) := by
      rw [hlen]
      exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) dp).trans hpow_dp1)
    have hsum_le : 3 * (S x + 1) * (rowCap x + 4) ^ (dp + 1) ≤ R x := by
      dsimp only [R]
      calc 3 * (S x + 1) * (rowCap x + 4) ^ (dp + 1)
          = (S x + 1) * (3 * (rowCap x + 4) ^ (dp + 1)) := by ring
        _ ≤ (S x + 1) * (rowCap x + 4) ^ (dp + 2) := Nat.mul_le_mul_left _ hpow_tot
    refine ⟨henc_le.trans (by nlinarith), (Nat.add_le_add henc_le h2).trans (by nlinarith)⟩
  have hit := ComputableInO.iterate hn hinit hpass (R := R) (Q := R) (B := R)
    (fun x k hk => (hiter x k hk).2)
    (fun x k hk => (hiter x k hk).2)
    (fun x k hk => (hiter x k hk).1)
  refine ⟨2 * (dp + 2), hit.mono (2 * 20 ^ (dp + 2) + 4) (fun x => ?_) (fun x => ?_)⟩
  · have hR : R x ≤ 20 ^ (dp + 2) *
        ((S x + 1) * (n x + W x + P x + 1) ^ (2 * (dp + 2))) := by
      dsimp only [R]
      have h1 : 16 * (n x + W x + P x + 1) ^ 2 + 4 ≤ 20 * (n x + W x + P x + 1) ^ 2 := by
        have : 1 ≤ (n x + W x + P x + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
        nlinarith
      have h2 : (16 * (n x + W x + P x + 1) ^ 2 + 4) ^ (dp + 2) ≤
          20 ^ (dp + 2) * (n x + W x + P x + 1) ^ (2 * (dp + 2)) := by
        calc (16 * (n x + W x + P x + 1) ^ 2 + 4) ^ (dp + 2)
            ≤ (20 * (n x + W x + P x + 1) ^ 2) ^ (dp + 2) := Nat.pow_le_pow_left h1 _
          _ = 20 ^ (dp + 2) * ((n x + W x + P x + 1) ^ 2) ^ (dp + 2) := Nat.mul_pow _ _ _
          _ = 20 ^ (dp + 2) * (n x + W x + P x + 1) ^ (2 * (dp + 2)) := by rw [← pow_mul]
      calc (S x + 1) * (16 * (n x + W x + P x + 1) ^ 2 + 4) ^ (dp + 2)
          ≤ (S x + 1) * (20 ^ (dp + 2) * (n x + W x + P x + 1) ^ (2 * (dp + 2))) :=
            Nat.mul_le_mul_left _ h2
        _ = 20 ^ (dp + 2) * ((S x + 1) * (n x + W x + P x + 1) ^ (2 * (dp + 2))) := by ring
    set K := 2 * 20 ^ (dp + 2) + 4
    set M := (n x + 1) * (S x + 1) * (n x + W x + P x + 1) ^ (2 * (dp + 2))
    set L := (n x + 1) * ((encNat (n x)).length + 1) ^ 2
    have h2R : 2 * ((n x + 1) * R x) ≤ K * M := by
      have hRn : (n x + 1) * R x ≤ 20 ^ (dp + 2) * M := by
        calc (n x + 1) * R x
            ≤ (n x + 1) * (20 ^ (dp + 2) *
                ((S x + 1) * (n x + W x + P x + 1) ^ (2 * (dp + 2)))) := Nat.mul_le_mul_left _ hR
          _ = 20 ^ (dp + 2) * M := by ring
      have h2 := Nat.mul_le_mul_left 2 hRn
      have hK : 2 * 20 ^ (dp + 2) ≤ K := by dsimp [K]; omega
      exact h2.trans ((by ring : 2 * (20 ^ (dp + 2) * M) = (2 * 20 ^ (dp + 2)) * M).le.trans
        (Nat.mul_le_mul_right M hK))
    have hK1 : 1 ≤ K := by dsimp [K]; omega
    have hTn : Tn x ≤ K * Tn x := Nat.le_mul_of_pos_left _ hK1
    have hTi : Ti x ≤ K * Ti x := Nat.le_mul_of_pos_left _ hK1
    have hL : L ≤ K * L := Nat.le_mul_of_pos_left _ hK1
    calc Tn x + Ti x + (n x + 1) * (R x + R x + ((encNat (n x)).length + 1) ^ 2)
        = Tn x + Ti x + 2 * ((n x + 1) * R x) + L := by dsimp [L]; ring
      _ ≤ K * Tn x + K * Ti x + K * M + K * L := by omega
      _ ≤ K * Tn x + K * Ti x + K * M + K * L + K := Nat.le_add_right _ _
      _ = K * (Tn x + Ti x + M + L + 1) := by ring
  · have hR : R x ≤ 20 ^ (dp + 2) *
        ((S x + 1) * (n x + W x + P x + 1) ^ (2 * (dp + 2))) := by
      dsimp only [R]
      have h1 : 16 * (n x + W x + P x + 1) ^ 2 + 4 ≤ 20 * (n x + W x + P x + 1) ^ 2 := by
        have : 1 ≤ (n x + W x + P x + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
        nlinarith
      have h2 : (16 * (n x + W x + P x + 1) ^ 2 + 4) ^ (dp + 2) ≤
          20 ^ (dp + 2) * (n x + W x + P x + 1) ^ (2 * (dp + 2)) := by
        calc (16 * (n x + W x + P x + 1) ^ 2 + 4) ^ (dp + 2)
            ≤ (20 * (n x + W x + P x + 1) ^ 2) ^ (dp + 2) := Nat.pow_le_pow_left h1 _
          _ = 20 ^ (dp + 2) * ((n x + W x + P x + 1) ^ 2) ^ (dp + 2) := Nat.mul_pow _ _ _
          _ = 20 ^ (dp + 2) * (n x + W x + P x + 1) ^ (2 * (dp + 2)) := by rw [← pow_mul]
      calc (S x + 1) * (16 * (n x + W x + P x + 1) ^ 2 + 4) ^ (dp + 2)
          ≤ (S x + 1) * (20 ^ (dp + 2) * (n x + W x + P x + 1) ^ (2 * (dp + 2))) :=
            Nat.mul_le_mul_left _ h2
        _ = 20 ^ (dp + 2) * ((S x + 1) * (n x + W x + P x + 1) ^ (2 * (dp + 2))) := by ring
    set K := 2 * 20 ^ (dp + 2) + 4
    set M := (S x + 1) * (n x + W x + P x + 1) ^ (2 * (dp + 2))
    have h2R : R x + R x ≤ K * M := by
      have h2 := Nat.mul_le_mul_left 2 hR
      have hK : 2 * 20 ^ (dp + 2) ≤ K := by dsimp [K]; omega
      calc R x + R x = 2 * R x := by ring
        _ ≤ 2 * (20 ^ (dp + 2) * M) := h2
        _ = (2 * 20 ^ (dp + 2)) * M := by ring
        _ ≤ K * M := Nat.mul_le_mul_right M hK
    have hK1 : 1 ≤ K := by dsimp [K]; omega
    have hSn : Sn x ≤ K * Sn x := Nat.le_mul_of_pos_left _ hK1
    have hSi : Si x ≤ K * Si x := Nat.le_mul_of_pos_left _ hK1
    have hE : (encNat (n x)).length ≤ K * (encNat (n x)).length := Nat.le_mul_of_pos_left _ hK1
    calc Sn x + Si x + R x + R x + (encNat (n x)).length
        = Sn x + Si x + (R x + R x) + (encNat (n x)).length := by ring
      _ ≤ K * Sn x + K * Si x + K * M + K * (encNat (n x)).length := by omega
      _ ≤ K * Sn x + K * Si x + K * M + K * (encNat (n x)).length + K := Nat.le_add_right _ _
      _ = K * (Sn x + Si x + M + (encNat (n x)).length + 1) := by ring

end Papers.arxiv_2607_27159
