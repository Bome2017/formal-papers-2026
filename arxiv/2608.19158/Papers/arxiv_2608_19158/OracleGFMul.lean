module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Jordan Docter, Carmen Strassle,
   Li-Yang Tan, "Quantum Speedups Require Structure or Depth", arXiv:2608.19158,
   https://arxiv.org/abs/2608.19158. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial
public import Papers.arxiv_2608_19158.OracleRestrictEval

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Log

/-!
# Polylogarithmic-Depth Reversible `GF(2^{2 · 3^s})` Multiplication Circuit

This module constructs an explicit, polynomial-time computable, `O(log D)`-depth classical
reversible multiplier `gfMulLayers` over the binary trinomial field `Cslib.TrinomialField s`
(of degree `D = 2 * 3 ^ s`, limb size `r = 3 ^ s`), used in `OracleHashSubst.lean` to substitute
`k`-wise independent trinomial polynomial hashes inside QNC and BQP oracle circuits under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2608_19158.readNat`: little-endian unsigned integer read from a contiguous wire
  bank `[base, base + len)`.
* `Papers.arxiv_2608_19158.gfMulAncSize`, `gfMulDepth`, `gfMulLayers`: ancilla footprint,
  exact depth `≤ 4 ⌈log₂ D⌉ + 8`, and layered classical reversible circuit for `GF(2^{2r})`
  multiplication modulo `X^{2r} + X^r + 1`.

## Main results

* `Papers.arxiv_2608_19158.testBit_clmul_eq_foldl_xor`,
  `Papers.arxiv_2608_19158.testBit_reduceTrinomialCode`: bitwise characterizations of carryless
  multiplication and 4-limb trinomial reduction.
* `Papers.arxiv_2608_19158.length_gfMulLayers`, `gfMulDepth_le`: exact depth and logarithmic
  upper bound.
* `Papers.arxiv_2608_19158.isClassical_gfMulLayers`: well-formedness and classicality (allowing
  `aBase = bBase` for squaring).
* `Papers.arxiv_2608_19158.computableInPolyTime_gfMulLayers`: polynomial-time computability.
-/

public section

open scoped BigOperators
open Finset Cslib Cslib.Quantum Cslib.BitString Polynomial Turing.MultiTapeTM

namespace Papers.arxiv_2608_19158

/-! ### Part 1: Bitwise Arithmetic for `readNat`, `clmul`, and `reduceTrinomialCode` -/

/-- Little-endian natural number read from wires `[base, base + len)`. -/
def readNat {m : ℕ} (x : Fin m → Bool) (base len : ℕ) : ℕ :=
  lsbValue ((List.range len).map fun i ↦ readBit x (base + i))

lemma testBit_lsbValue (l : List Bool) (i : ℕ) :
    (lsbValue l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [lsbValue]
  | cons b rest ih =>
    simp only [lsbValue]
    cases i with
    | zero =>
      cases b <;> simp [Nat.testBit_zero]
    | succ k =>
      rw [Nat.testBit_succ]
      have hdiv : (b.toNat + 2 * lsbValue rest) / 2 = lsbValue rest := by
        cases b <;> simp; omega
      rw [hdiv, ih k]
      simp

lemma readNat_lt {m : ℕ} (x : Fin m → Bool) (base len : ℕ) :
    readNat x base len < 2 ^ len := by
  unfold readNat
  have h := lsbValue_lt_two_pow ((List.range len).map fun i ↦ readBit x (base + i))
  simpa using h

lemma testBit_readNat {m : ℕ} (x : Fin m → Bool) (base len i : ℕ) :
    (readNat x base len).testBit i = if i < len then readBit x (base + i) else false := by
  unfold readNat
  rw [testBit_lsbValue]
  by_cases hi : i < len
  · rw [ite_eq_left hi, List.getD_eq_getElem _ _ (by simp [hi])]
    simp
  · rw [ite_eq_right hi, List.getD_eq_default _ _ (by simp; omega)]

private lemma testBit_eq_false_of_lt_pow {a k : ℕ} (h : a < 2 ^ k) : a.testBit k = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
  rfl

lemma readNat_eq_of_testBit {m : ℕ} {x : Fin m → Bool} {base len v : ℕ} (hv : v < 2 ^ len)
    (hbits : ∀ i < len, readBit x (base + i) = v.testBit i) :
    readNat x base len = v := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [testBit_readNat]
  by_cases hi : i < len
  · rw [ite_eq_left hi, hbits i hi]
  · rw [ite_eq_right hi, (testBit_eq_false_of_lt_pow (lt_of_lt_of_le hv
      (Nat.pow_le_pow_right two_pos (not_lt.mp hi)))).symm]

private lemma foldl_xor_eq_true_iff_zmod2_sum (n : ℕ) (f : ℕ → Bool) :
    ((List.range n).map f).foldl xor false = true ↔
      (∑ i ∈ Finset.range n, if f i then (1 : ZMod 2) else 0) = 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
      List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
    set b := ((List.range k).map f).foldl xor false
    set S : ZMod 2 := ∑ i ∈ Finset.range k, if f i then (1 : ZMod 2) else 0
    have hS : (b = true) ↔ (S = 1) := ih
    have hS0 : (b = false) ↔ (S = 0) := by
      have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      cases hb : b
      · rw [hb] at hS
        rcases hcases S with h0 | h1
        · simp [h0]
        · exfalso; have := hS.mpr h1; simp at this
      · rw [hb] at hS
        have h1 := hS.mp rfl
        simp [h1]
    cases hb : b <;> cases hfk : f k
    · rw [hb] at hS0; simp [hS0.mp rfl]
    · rw [hb] at hS0; simp [hS0.mp rfl]
    · rw [hb] at hS; simp [hS.mp rfl]
    · rw [hb] at hS; simp [hS.mp rfl]

/-- Bitwise XOR-convolution formula for carryless multiplication `clmul a b`. -/
lemma testBit_clmul_eq_foldl_xor {a b D P d : ℕ} (ha : a < 2 ^ D) (hb : b < 2 ^ D)
    (hDP : D ≤ P) :
    (clmul a b).testBit d =
      ((List.range P).map fun i ↦
        if i < D ∧ i ≤ d ∧ d - i < D then a.testBit i && b.testBit (d - i) else false).foldl
          xor false := by
  rw [Bool.eq_iff_iff, foldl_xor_eq_true_iff_zmod2_sum]
  have hcoeff : ((clmul a b).testBit d = true) ↔ ((polyOfCode (clmul a b)).coeff d = 1) := by
    rw [coeff_polyOfCode]
    cases (clmul a b).testBit d <;> decide
  rw [hcoeff, polyOfCode_clmul, Polynomial.coeff_mul]
  have hanti :
      (∑ p ∈ Finset.antidiagonal d, (polyOfCode a).coeff p.1 * (polyOfCode b).coeff p.2) =
      ∑ i ∈ Finset.range P,
        if i < D ∧ i ≤ d ∧ d - i < D then
          if (a.testBit i && b.testBit (d - i)) = true then (1 : ZMod 2) else 0
        else 0 := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y ↦ (polyOfCode a).coeff x * (polyOfCode b).coeff y) d]
    have hsplit : ∀ n,
        (∑ i ∈ Finset.range n,
          if i ≤ d then (polyOfCode a).coeff i * (polyOfCode b).coeff (d - i) else 0) =
        ∑ i ∈ Finset.range n,
          if i < D ∧ i ≤ d ∧ d - i < D then
            if (a.testBit i && b.testBit (d - i)) = true then (1 : ZMod 2) else 0
          else 0 := fun n ↦ by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [coeff_polyOfCode, coeff_polyOfCode]
      by_cases hid : i ≤ d
      · rw [ite_eq_left hid]
        by_cases hiD : i < D
        · by_cases hdiD : d - i < D
          · rw [ite_eq_left ⟨hiD, hid, hdiD⟩]
            cases a.testBit i <;> cases b.testBit (d - i) <;> decide
          · rw [ite_eq_right (by omega)]
            have hbf : b.testBit (d - i) = false :=
              testBit_eq_false_of_lt_pow (lt_of_lt_of_le hb
                (Nat.pow_le_pow_right two_pos (not_lt.mp hdiD)))
            simp [hbf]
        · rw [ite_eq_right (by omega)]
          have haf : a.testBit i = false :=
            testBit_eq_false_of_lt_pow (lt_of_lt_of_le ha
              (Nat.pow_le_pow_right two_pos (not_lt.mp hiD)))
          simp [haf]
      · rw [ite_eq_right hid, ite_eq_right (by omega)]
    have hlhs :
        (∑ i ∈ Finset.range (d + 1), (polyOfCode a).coeff i * (polyOfCode b).coeff (d - i)) =
        ∑ i ∈ Finset.range (max (d + 1) P),
          if i ≤ d then (polyOfCode a).coeff i * (polyOfCode b).coeff (d - i) else 0 := by
      rw [← Finset.sum_subset (Finset.range_mono (le_max_left (d + 1) P))]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have := Finset.mem_range.mp hi
        rw [ite_eq_left (by omega)]
      · intro i _ hnot
        have : ¬i ≤ d := by simp [Finset.mem_range] at hnot; omega
        rw [ite_eq_right this]
    rw [hlhs, hsplit]
    symm
    refine Finset.sum_subset (Finset.range_mono (le_max_right (d + 1) P)) fun i _ hnot ↦ ?_
    have hiP : P ≤ i := by simp [Finset.mem_range] at hnot; omega
    rw [ite_eq_right (by omega)]
  rw [hanti]
  have hite : ∀ i,
      (if (if i < D ∧ i ≤ d ∧ d - i < D then a.testBit i && b.testBit (d - i) else false) = true
        then (1 : ZMod 2) else 0) =
      (if i < D ∧ i ≤ d ∧ d - i < D then
        if (a.testBit i && b.testBit (d - i)) = true then (1 : ZMod 2) else 0
      else 0) := fun i ↦ by
    by_cases h : i < D ∧ i ≤ d ∧ d - i < D <;> simp [h]
  simp_rw [hite]

/-- Bitwise formula for the 4-limb trinomial reduction `reduceTrinomialCode s c`. -/
lemma testBit_reduceTrinomialCode (s : ℕ) {c i : ℕ} (hc : c < 2 ^ (4 * 3 ^ s))
    (hi : i < 2 * 3 ^ s) :
    (reduceTrinomialCode s c).testBit i =
      (((c.testBit i ^^ (if i < 3 ^ s then c.testBit (3 * 3 ^ s + i) else false)) ^^
        (if i < 3 ^ s then c.testBit (2 * 3 ^ s + i) else false)) ^^
        (if 3 ^ s ≤ i then c.testBit (2 * 3 ^ s + (i - 3 ^ s)) else false)) := by
  set r := 3 ^ s
  unfold reduceTrinomialCode
  dsimp only
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  have h1 : decide (i < 2 * r) = true := decide_eq_true hi
  have h3 : (c.testBit (2 * r + i) && decide (i < r)) =
      if i < r then c.testBit (2 * r + i) else false := by
    by_cases hir : i < r <;> simp [hir]
  have h4 : (decide (r ≤ i) && (c.testBit (2 * r + (i - r)) && decide (i - r < r))) =
      if r ≤ i then c.testBit (2 * r + (i - r)) else false := by
    by_cases hir : r ≤ i
    · have : i - r < r := by omega
      simp [hir, this]
    · simp [hir]
  rw [h1, Bool.and_true, h3, h4]
  by_cases hir : i < r
  · simp [hir, r]
  · have hzero : c.testBit (3 * 3 ^ s + i) = false :=
      testBit_eq_false_of_lt_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right two_pos (by omega)))
    simp [hir, hzero, r]

/-! ### Part 2: `O(log D)`-Depth Reversible `GF(2^{2r})` Multiplier -/

/-- Ancilla bank size for `gfMulLayers r`. -/
@[expose] def gfMulAncSize (r : ℕ) : ℕ :=
  let D := 2 * r
  let L := Nat.clog 2 (max D 1)
  let cap := 2 * max D 1 + 2
  let P := cappedPow2 cap L
  4 * D * P + 2 * D * (max L 1 * P)

/-- Exact layer depth of `gfMulLayers r`. -/
@[expose] def gfMulDepth (r : ℕ) : ℕ :=
  let D := 2 * r
  let L := Nat.clog 2 (max D 1)
  let xorD := if L = 0 then 1 else 2 * L
  (L + 1) + (L + 1) + 1 + xorD + 4

/-- `O(log D)`-depth reversible classical multiplier for `2 * r`-bit polynomials modulo
`X^{2r} + X^r + 1`. Reads `[aBase, aBase + 2r)` and `[bBase, bBase + 2r)` (which may overlap or
coincide for squaring), uses clean ancillas `[ancBase, ancBase + gfMulAncSize r)`, and XORs the
reduced product into `[outBase, outBase + 2r)`. -/
@[expose] def gfMulLayers (r aBase bBase outBase ancBase : ℕ) : List (List GateCode) :=
  let D := 2 * r
  let L := Nat.clog 2 (max D 1)
  let cap := 2 * max D 1 + 2
  let P := cappedPow2 cap L
  let xorSz := max L 1 * P
  let xorD := if L = 0 then 1 else 2 * L
  let offB := D * P
  let offProd := 2 * D * P
  let offXor := 4 * D * P
  let fanA := transposeBlocks (L + 1)
    ((List.range D).map fun i ↦ fanOutTreeLayers cap (aBase + i) (ancBase + i * P) L)
  let fanB := transposeBlocks (L + 1)
    ((List.range D).map fun j ↦ fanOutTreeLayers cap (bBase + j) (ancBase + offB + j * P) L)
  let prodL : List GateCode :=
    (List.range (D * D)).map fun idx ↦
      let i := idx / D
      let j := idx % D
      (false, ancBase + offProd + (i + j) * P + i,
        [ancBase + i * P + j, ancBase + offB + j * P + i])
  let xorStage := transposeBlocks xorD
    ((List.range (2 * D)).map fun d ↦
      xorTreeLayers cap (ancBase + offProd + d * P) (ancBase + offXor + d * xorSz) L)
  let red1 : List GateCode :=
    (List.range D).map fun i ↦
      (false, outBase + i, [binTreeOutWire (ancBase + offXor + i * xorSz) P L])
  let red2 : List GateCode :=
    (List.range r).map fun i ↦
      (false, outBase + i, [binTreeOutWire (ancBase + offXor + (3 * r + i) * xorSz) P L])
  let red3 : List GateCode :=
    (List.range r).map fun i ↦
      (false, outBase + i, [binTreeOutWire (ancBase + offXor + (2 * r + i) * xorSz) P L])
  let red4 : List GateCode :=
    (List.range r).map fun i ↦
      (false, outBase + r + i, [binTreeOutWire (ancBase + offXor + (2 * r + i) * xorSz) P L])
  fanA ++ fanB ++ [prodL] ++ xorStage ++ [red1, red2, red3, red4]

lemma gfMulLayers_eq (r aBase bBase outBase ancBase : ℕ) :
    gfMulLayers r aBase bBase outBase ancBase =
      let D := 2 * r; let L := Nat.clog 2 (max D 1); let cap := 2 * max D 1 + 2
      let P := cappedPow2 cap L; let xorSz := max L 1 * P
      let xorD := if L = 0 then 1 else 2 * L
      let offB := D * P; let offProd := 2 * D * P; let offXor := 4 * D * P
      let fanA := transposeBlocks (L + 1)
        ((List.range D).map fun i ↦ fanOutTreeLayers cap (aBase + i) (ancBase + i * P) L)
      let fanB := transposeBlocks (L + 1)
        ((List.range D).map fun j ↦ fanOutTreeLayers cap (bBase + j) (ancBase + offB + j * P) L)
      let prodL : List GateCode :=
        (List.range (D * D)).map fun idx ↦
          let i := idx / D; let j := idx % D
          (false, ancBase + offProd + (i + j) * P + i,
            [ancBase + i * P + j, ancBase + offB + j * P + i])
      let xorStage := transposeBlocks xorD
        ((List.range (2 * D)).map fun d ↦
          xorTreeLayers cap (ancBase + offProd + d * P) (ancBase + offXor + d * xorSz) L)
      let red1 : List GateCode :=
        (List.range D).map fun i ↦
          (false, outBase + i, [binTreeOutWire (ancBase + offXor + i * xorSz) P L])
      let red2 : List GateCode :=
        (List.range r).map fun i ↦
          (false, outBase + i, [binTreeOutWire (ancBase + offXor + (3 * r + i) * xorSz) P L])
      let red3 : List GateCode :=
        (List.range r).map fun i ↦
          (false, outBase + i, [binTreeOutWire (ancBase + offXor + (2 * r + i) * xorSz) P L])
      let red4 : List GateCode :=
        (List.range r).map fun i ↦
          (false, outBase + r + i, [binTreeOutWire (ancBase + offXor + (2 * r + i) * xorSz) P L])
      fanA ++ fanB ++ [prodL] ++ xorStage ++ [red1, red2, red3, red4] := rfl

lemma length_gfMulLayers (r aBase bBase outBase ancBase : ℕ) :
    (gfMulLayers r aBase bBase outBase ancBase).length = gfMulDepth r := by
  unfold gfMulLayers gfMulDepth
  simp only [List.length_append, List.length_cons, List.length_nil, length_transposeBlocks]

lemma gfMulDepth_le (r : ℕ) :
    gfMulDepth r ≤ 4 * Nat.clog 2 (max (2 * r) 1) + 8 := by
  unfold gfMulDepth; dsimp only; split_ifs <;> omega

lemma gfMulAncSize_pos {r : ℕ} (hr : 1 ≤ r) : 1 ≤ gfMulAncSize r := by
  unfold gfMulAncSize; dsimp only
  set D := 2 * r
  set L := Nat.clog 2 (max D 1)
  set cap := 2 * max D 1 + 2
  have hcap : 2 ^ L ≤ cap := two_pow_clog_le_two_mul_add_two (max D 1)
  have hP : cappedPow2 cap L = 2 ^ L := by rw [cappedPow2_eq, min_eq_right hcap]
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 two_pos
  have h4 : 4 * D * 2 ^ L ≥ 8 := by
    have : 2 ≤ D := by omega
    nlinarith
  rw [hP]; omega

private lemma gfMul_params {r : ℕ} (hr : 1 ≤ r) :
    let D := 2 * r
    let L := Nat.clog 2 (max D 1)
    let cap := 2 * max D 1 + 2
    let P := cappedPow2 cap L
    let xorSz := max L 1 * P
    2 ^ L ≤ cap ∧ P = 2 ^ L ∧ D ≤ P ∧ 1 ≤ P ∧ 0 < D ∧
      2 * D * P = 2 * (D * P) ∧ 4 * D * P = 4 * (D * P) ∧ 2 * D * xorSz = 2 * (D * xorSz) := by
  intro D L cap P xorSz
  have hcap : 2 ^ L ≤ cap := two_pow_clog_le_two_mul_add_two (max D 1)
  have hP : P = 2 ^ L := by dsimp only [P]; rw [cappedPow2_eq, min_eq_right hcap]
  have hDP : D ≤ P := by
    rw [hP]; exact le_trans (le_max_left D 1) (Nat.le_pow_clog one_lt_two (max D 1))
  exact ⟨hcap, hP, hDP, by omega, by omega, by ring, by ring, by ring⟩

/-- Every wire touched by `gfMulLayers r aBase bBase outBase ancBase` lies in the input banks
`a`, `b`, the output bank `out`, or the ancilla bank `[ancBase, ancBase + gfMulAncSize r)`. -/
lemma mem_gateCodeWires_gfMulLayers {r aBase bBase outBase ancBase : ℕ} (hr : 1 ≤ r)
    {l : List GateCode} (hl : l ∈ gfMulLayers r aBase bBase outBase ancBase)
    {g : GateCode} (hg : g ∈ l) {w : ℕ} (hw : w ∈ gateCodeWires g) :
    (aBase ≤ w ∧ w < aBase + 2 * r) ∨
    (bBase ≤ w ∧ w < bBase + 2 * r) ∨
    (outBase ≤ w ∧ w < outBase + 2 * r) ∨
    (ancBase ≤ w ∧ w < ancBase + gfMulAncSize r) := by
  unfold gfMulLayers at hl; unfold gfMulAncSize; dsimp only at hl ⊢
  set D := 2 * r; set L := Nat.clog 2 (max D 1); set cap := 2 * max D 1 + 2
  set P := cappedPow2 cap L; set xorSz := max L 1 * P
  obtain ⟨(hcap : 2 ^ L ≤ cap), (hP : P = 2 ^ L), (hDP : D ≤ P), (hP1 : 1 ≤ P),
      (hDpos : 0 < D), (h2DP : 2 * D * P = 2 * (D * P)), (h4DP : 4 * D * P = 4 * (D * P)),
      (h2Dx : 2 * D * xorSz = 2 * (D * xorSz))⟩ := gfMul_params hr
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with (((h | h) | rfl) | h) | (rfl | rfl | rfl | rfl)
  · obtain ⟨B, hB, l', hl', hgl⟩ := mem_gateCodeWires_of_mem_transposeBlocks h hg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hB
    have hi' := List.mem_range.mp hi
    rcases mem_gateCodeWires_fanOutTreeLayers hcap hl' hgl hw with rfl | hrange
    · exact Or.inl ⟨by omega, by omega⟩
    · right; right; right
      have h1 : (i + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hi'
      rw [Nat.add_mul, one_mul] at h1
      rw [← hP] at hrange; omega
  · obtain ⟨B, hB, l', hl', hgl⟩ := mem_gateCodeWires_of_mem_transposeBlocks h hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hB
    have hj' := List.mem_range.mp hj
    rcases mem_gateCodeWires_fanOutTreeLayers hcap hl' hgl hw with rfl | hrange
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · right; right; right
      have h1 : (j + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hj'
      rw [Nat.add_mul, one_mul] at h1
      rw [← hP] at hrange; omega
  · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hg
    have hidx' := List.mem_range.mp hidx
    have hi : idx / D < D := Nat.div_lt_of_lt_mul hidx'
    have hj : idx % D < D := Nat.mod_lt _ hDpos
    generalize idx / D = i at hi hw
    generalize idx % D = j at hj hw
    right; right; right
    simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · have h1 : (i + j + 1) * P ≤ (2 * D) * P := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at h1
      have h2 : 2 * D * P + 2 * D * P = 4 * D * P := by ring
      omega
    · have h1 : (i + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hi
      rw [Nat.add_mul, one_mul] at h1; omega
    · have h1 : (j + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul, one_mul] at h1; omega
  · obtain ⟨B, hB, l', hl', hgl⟩ := mem_gateCodeWires_of_mem_transposeBlocks h hg
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hB
    have hd' := List.mem_range.mp hd
    right; right; right
    rcases mem_gateCodeWires_xorTreeLayers hcap hl' hgl hw with h1 | h2
    · have hmul : (d + 1) * P ≤ (2 * D) * P := Nat.mul_le_mul_right _ hd'
      rw [Nat.add_mul, one_mul] at hmul
      have h2' : 2 * D * P + 2 * D * P = 4 * D * P := by ring
      rw [← hP] at h1; omega
    · have hmul : (d + 1) * xorSz ≤ (2 * D) * xorSz := Nat.mul_le_mul_right _ hd'
      rw [Nat.add_mul, one_mul] at hmul
      rw [← hP] at h2; omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hi' := List.mem_range.mp hi
    simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · right; right; right
      have hbw := binTreeOutWire_bounds (ancBase + 4 * D * P + i * xorSz) P L hP1
      have hmul : (i + 1) * xorSz ≤ (2 * D) * xorSz := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at hmul; omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hi' := List.mem_range.mp hi
    simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · right; right; right
      have hbw := binTreeOutWire_bounds (ancBase + 4 * D * P + (3 * r + i) * xorSz) P L hP1
      have hmul : (3 * r + i + 1) * xorSz ≤ (2 * D) * xorSz := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at hmul; omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hi' := List.mem_range.mp hi
    simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · right; right; right
      have hbw := binTreeOutWire_bounds (ancBase + 4 * D * P + (D + i) * xorSz) P L hP1
      have hmul : (D + i + 1) * xorSz ≤ (2 * D) * xorSz := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at hmul; omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hi' := List.mem_range.mp hi
    simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · right; right; right
      have hbw := binTreeOutWire_bounds (ancBase + 4 * D * P + (D + i) * xorSz) P L hP1
      have hmul : (D + i + 1) * xorSz ≤ (2 * D) * xorSz := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at hmul; omega

/-- Every target wire modified by `gfMulLayers r aBase bBase outBase ancBase` lies in
`[outBase, outBase + 2 * r)` or `[ancBase, ancBase + gfMulAncSize r)`. -/
lemma target_mem_gfMulLayers {r aBase bBase outBase ancBase : ℕ} (hr : 1 ≤ r)
    {l : List GateCode} (hl : l ∈ gfMulLayers r aBase bBase outBase ancBase)
    {g : GateCode} (hg : g ∈ l) :
    (outBase ≤ g.2.1 ∧ g.2.1 < outBase + 2 * r) ∨
    (ancBase ≤ g.2.1 ∧ g.2.1 < ancBase + gfMulAncSize r) := by
  unfold gfMulLayers at hl; unfold gfMulAncSize; dsimp only at hl ⊢
  set D := 2 * r; set L := Nat.clog 2 (max D 1); set cap := 2 * max D 1 + 2
  set P := cappedPow2 cap L; set xorSz := max L 1 * P
  obtain ⟨(hcap : 2 ^ L ≤ cap), (hP : P = 2 ^ L), (hDP : D ≤ P), -,
      (hDpos : 0 < D), (h2DP : 2 * D * P = 2 * (D * P)), (h4DP : 4 * D * P = 4 * (D * P)),
      (h2Dx : 2 * D * xorSz = 2 * (D * xorSz))⟩ := gfMul_params hr
  have hL1 : 1 ≤ L := by
    have : 2 ≤ max D 1 := by omega
    calc 1 = Nat.clog 2 2 := by decide
      _ ≤ Nat.clog 2 (max D 1) := Nat.clog_mono_right 2 this
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with (((h | h) | rfl) | h) | (rfl | rfl | rfl | rfl)
  · obtain ⟨B, hB, l', hl', hgl⟩ := mem_gateCodeWires_of_mem_transposeBlocks h hg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hB
    have hi' := List.mem_range.mp hi
    have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 two_pos
    have hmul : (i + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hi'
    rw [Nat.add_mul, one_mul] at hmul
    right
    simp only [fanOutTreeLayers_eq, List.mem_cons, List.mem_map, List.mem_range] at hl'
    rcases hl' with rfl | ⟨k, hk, rfl⟩
    · rcases List.mem_singleton.mp hgl with rfl; dsimp only; omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hgl
      have hj' := List.mem_range.mp hj
      have hpr : cappedPow2 cap k = 2 ^ k := by
        rw [cappedPow2_eq,
          min_eq_right (le_trans (Nat.pow_le_pow_right two_pos hk.le) hcap)]
      rw [hpr] at hj' ⊢
      have h2 : 2 * 2 ^ k ≤ 2 ^ L := by
        calc 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
          _ ≤ 2 ^ L := Nat.pow_le_pow_right two_pos hk
      rw [← hP] at h2; dsimp only; omega
  · obtain ⟨B, hB, l', hl', hgl⟩ := mem_gateCodeWires_of_mem_transposeBlocks h hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hB
    have hj' := List.mem_range.mp hj
    have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 two_pos
    have hmul : (j + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hj'
    rw [Nat.add_mul, one_mul] at hmul
    right
    simp only [fanOutTreeLayers_eq, List.mem_cons, List.mem_map, List.mem_range] at hl'
    rcases hl' with rfl | ⟨k, hk, rfl⟩
    · rcases List.mem_singleton.mp hgl with rfl; dsimp only; omega
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hgl
      have hu' := List.mem_range.mp hu
      have hpr : cappedPow2 cap k = 2 ^ k := by
        rw [cappedPow2_eq,
          min_eq_right (le_trans (Nat.pow_le_pow_right two_pos hk.le) hcap)]
      rw [hpr] at hu' ⊢
      have h2 : 2 * 2 ^ k ≤ 2 ^ L := by
        calc 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
          _ ≤ 2 ^ L := Nat.pow_le_pow_right two_pos hk
      rw [← hP] at h2; dsimp only; omega
  · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hg
    have hidx' := List.mem_range.mp hidx
    have hi : idx / D < D := Nat.div_lt_of_lt_mul hidx'
    have hj : idx % D < D := Nat.mod_lt _ hDpos
    dsimp only
    generalize idx / D = i at hi ⊢
    generalize idx % D = j at hj ⊢
    have h1 : (i + j + 1) * P ≤ (2 * D) * P := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at h1
    have h2 : 2 * D * P + 2 * D * P = 4 * D * P := by ring
    right; omega
  · obtain ⟨B, hB, l', hl', hgl⟩ := mem_gateCodeWires_of_mem_transposeBlocks h hg
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hB
    have hd' := List.mem_range.mp hd
    have hmul : (d + 1) * xorSz ≤ (2 * D) * xorSz := Nat.mul_le_mul_right _ hd'
    rw [Nat.add_mul, one_mul] at hmul
    right
    simp only [xorTreeLayers_eq] at hl'
    split_ifs at hl' with h0
    · exfalso; omega
    · obtain ⟨k, hk, hl''⟩ := List.mem_flatMap.mp hl'
      have hk' := List.mem_range.mp hk
      have hp : cappedPow2 cap (L - 1 - k) = 2 ^ (L - 1 - k) := by
        rw [cappedPow2_eq,
          min_eq_right (le_trans (Nat.pow_le_pow_right two_pos (by omega)) hcap)]
      have h2p : 2 ^ (L - 1 - k) ≤ P := by
        rw [hP]; exact Nat.pow_le_pow_right two_pos (by omega)
      have hkm : (k + 1) * P ≤ xorSz := by
        dsimp only [xorSz]; exact Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at hkm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl''
      rcases hl'' with rfl | rfl <;> (
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hgl
        have hu' := List.mem_range.mp hu
        rw [hp] at hu'
        change ancBase ≤ ancBase + 4 * D * P + d * xorSz + k * P + u ∧
          ancBase + 4 * D * P + d * xorSz + k * P + u < ancBase + (4 * D * P + 2 * D * xorSz)
        omega)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hi' := List.mem_range.mp hi; left; dsimp only; omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hi' := List.mem_range.mp hi; left; dsimp only; omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hi' := List.mem_range.mp hi; left; dsimp only; omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hi' := List.mem_range.mp hi; left; dsimp only; omega

/-- Every layer of `gfMulLayers` is a well-formed classical gate layer (even when `aBase = bBase`
for squaring), provided `out` and `anc` are in bounds and disjoint from `a`, `b`, and each other. -/
lemma isClassical_gfMulLayers {m r aBase bBase outBase ancBase : ℕ} (hr : 1 ≤ r)
    (ha_lt : aBase + 2 * r ≤ m) (hb_lt : bBase + 2 * r ≤ m)
    (hout_lt : outBase + 2 * r ≤ m) (hanc_lt : ancBase + gfMulAncSize r ≤ m)
    (ha_anc : aBase + 2 * r ≤ ancBase ∨ ancBase + gfMulAncSize r ≤ aBase)
    (hb_anc : bBase + 2 * r ≤ ancBase ∨ ancBase + gfMulAncSize r ≤ bBase)
    (hout_anc : outBase + 2 * r ≤ ancBase ∨ ancBase + gfMulAncSize r ≤ outBase) :
    (∀ layer ∈ gfMulLayers r aBase bBase outBase ancBase, WellFormedGateLayer m layer) ∧
    (∀ layer ∈ gfMulLayers r aBase bBase outBase ancBase, ∀ g ∈ layer, g.1 = false) := by
  unfold gfMulLayers; unfold gfMulAncSize at hanc_lt ha_anc hb_anc hout_anc
  dsimp only at hanc_lt ha_anc hb_anc hout_anc ⊢
  set D := 2 * r; set L := Nat.clog 2 (max D 1); set cap := 2 * max D 1 + 2
  set P := cappedPow2 cap L; set xorSz := max L 1 * P; set xorD := if L = 0 then 1 else 2 * L
  obtain ⟨(hcap : 2 ^ L ≤ cap), (hP : P = 2 ^ L), (hDP : D ≤ P), (hP1 : 1 ≤ P),
      (hDpos : 0 < D), (h2DP : 2 * D * P = 2 * (D * P)), (h4DP : 4 * D * P = 4 * (D * P)),
      (h2Dx : 2 * D * xorSz = 2 * (D * xorSz))⟩ := gfMul_params hr
  have hfanA_wf : ∀ layer ∈ transposeBlocks (L + 1)
      ((List.range D).map fun i ↦ fanOutTreeLayers cap (aBase + i) (ancBase + i * P) L),
      WellFormedGateLayer m layer := by
    refine wellFormed_transposeBlocks ?_ ?_
    · intro B hB l hl
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hB
      have hi' := List.mem_range.mp hi
      have h1 : (i + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hi'
      rw [Nat.add_mul, one_mul] at h1
      exact (isClassical_fanOutTreeLayers (m := m) hcap (by omega) (by rw [← hP]; omega)
        (by rw [← hP]; rcases ha_anc with h | h <;> [exact Or.inl (by omega);
          exact Or.inr (by omega)])).1 l hl
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {i₁ i₂} hi₁ hi₂ hne ↦ ?_) List.nodup_range
      have hi₁' := List.mem_range.mp hi₁; have hi₂' := List.mem_range.mp hi₂
      intro l₁ hl₁ g₁ hg₁ l₂ hl₂ g₂ hg₂ w hw₁ hw₂
      have h1 := mem_gateCodeWires_fanOutTreeLayers hcap hl₁ hg₁ hw₁
      have h2 := mem_gateCodeWires_fanOutTreeLayers hcap hl₂ hg₂ hw₂
      rw [← hP] at h1 h2
      have hmul₁ : (i₁ + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hi₁'
      have hmul₂ : (i₂ + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hi₂'
      rw [Nat.add_mul, one_mul] at hmul₁ hmul₂
      rcases h1 with rfl | h1 <;> rcases h2 with h2 | h2
      · omega
      · rcases ha_anc with h | h <;> omega
      · rcases ha_anc with h | h <;> omega
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (i₁ + 1) * P ≤ i₂ * P := Nat.mul_le_mul_right _ hlt
          rw [Nat.add_mul, one_mul] at this; omega
        · have : (i₂ + 1) * P ≤ i₁ * P := Nat.mul_le_mul_right _ hgt
          rw [Nat.add_mul, one_mul] at this; omega
  have hfanB_wf : ∀ layer ∈ transposeBlocks (L + 1)
      ((List.range D).map fun j ↦ fanOutTreeLayers cap (bBase + j) (ancBase + D * P + j * P) L),
      WellFormedGateLayer m layer := by
    refine wellFormed_transposeBlocks ?_ ?_
    · intro B hB l hl
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hB
      have hj' := List.mem_range.mp hj
      have h1 : (j + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hj'
      rw [Nat.add_mul, one_mul] at h1
      exact (isClassical_fanOutTreeLayers (m := m) hcap (by omega) (by rw [← hP]; omega)
        (by rw [← hP]; rcases hb_anc with h | h <;> [exact Or.inl (by omega);
          exact Or.inr (by omega)])).1 l hl
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {j₁ j₂} hj₁ hj₂ hne ↦ ?_) List.nodup_range
      have hj₁' := List.mem_range.mp hj₁; have hj₂' := List.mem_range.mp hj₂
      intro l₁ hl₁ g₁ hg₁ l₂ hl₂ g₂ hg₂ w hw₁ hw₂
      have h1 := mem_gateCodeWires_fanOutTreeLayers hcap hl₁ hg₁ hw₁
      have h2 := mem_gateCodeWires_fanOutTreeLayers hcap hl₂ hg₂ hw₂
      rw [← hP] at h1 h2
      have hmul₁ : (j₁ + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hj₁'
      have hmul₂ : (j₂ + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hj₂'
      rw [Nat.add_mul, one_mul] at hmul₁ hmul₂
      rcases h1 with rfl | h1 <;> rcases h2 with h2 | h2
      · omega
      · rcases hb_anc with h | h <;> omega
      · rcases hb_anc with h | h <;> omega
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (j₁ + 1) * P ≤ j₂ * P := Nat.mul_le_mul_right _ hlt
          rw [Nat.add_mul, one_mul] at this; omega
        · have : (j₂ + 1) * P ≤ j₁ * P := Nat.mul_le_mul_right _ hgt
          rw [Nat.add_mul, one_mul] at this; omega
  have hprod_wf : WellFormedGateLayer m ((List.range (D * D)).map fun idx ↦
      (false, ancBase + 2 * D * P + (idx / D + idx % D) * P + idx / D,
        [ancBase + idx / D * P + idx % D, ancBase + D * P + idx % D * P + idx / D])) := by
    rw [wellFormedGateLayer_iff]
    have hdiv_mod_inj : ∀ {q₁ r₁ q₂ r₂ : ℕ}, r₁ < P → r₂ < P →
        q₁ * P + r₁ = q₂ * P + r₂ → q₁ = q₂ ∧ r₁ = r₂ := fun {q₁ r₁ q₂ r₂} hr₁ hr₂ heq ↦ by
      have heq' : r₁ + q₁ * P = r₂ + q₂ * P := by omega
      have hrem : r₁ = r₂ := by
        have := congrArg (· % P) heq'
        rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at this
      have hquo : q₁ = q₂ := by
        have := congrArg (· / P) heq'
        rwa [Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt hr₁, Nat.div_eq_of_lt hr₂, zero_add, zero_add] at this
      exact ⟨hquo, hrem⟩
    refine ⟨fun g hg ↦ ?_, ?_⟩
    · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hg
      have hidx' := List.mem_range.mp hidx
      have hi : idx / D < D := Nat.div_lt_of_lt_mul hidx'
      have hj : idx % D < D := Nat.mod_lt _ hDpos
      generalize idx / D = i at hi ⊢
      generalize idx % D = j at hj ⊢
      have h1 : (i + j + 1) * P ≤ (2 * D) * P := Nat.mul_le_mul_right _ (by omega)
      have h2 : (i + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hi
      have h3 : (j + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul, one_mul] at h1 h2 h3
      have h4 : 2 * D * P + 2 * D * P = 4 * D * P := by ring
      refine ⟨by simp, ?_, fun c hc ↦ ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨by omega, by omega⟩, by omega⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> omega
    · rw [List.flatMap_map, List.nodup_flatMap]
      refine ⟨fun idx hidx ↦ ?_, ?_⟩
      · have hidx' := List.mem_range.mp hidx
        have hi : idx / D < D := Nat.div_lt_of_lt_mul hidx'
        have hj : idx % D < D := Nat.mod_lt _ hDpos
        generalize idx / D = i at hi ⊢
        generalize idx % D = j at hj ⊢
        have h2 : (i + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hi
        have h3 : (j + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hj
        rw [Nat.add_mul, one_mul] at h2 h3
        simp only [gateCodeWires_eq, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_or, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨by omega, by omega⟩, by omega⟩
      · refine List.Pairwise.imp_of_mem (fun {idx₁ idx₂} h₁ h₂ hne ↦ ?_) List.nodup_range
        have h₁' := List.mem_range.mp h₁; have h₂' := List.mem_range.mp h₂
        have hi₁ : idx₁ / D < D := Nat.div_lt_of_lt_mul h₁'
        have hj₁ : idx₁ % D < D := Nat.mod_lt _ hDpos
        have hi₂ : idx₂ / D < D := Nat.div_lt_of_lt_mul h₂'
        have hj₂ : idx₂ % D < D := Nat.mod_lt _ hDpos
        have heq_idx : idx₁ / D = idx₂ / D → idx₁ % D = idx₂ % D → False := fun hq hr' ↦ by
          apply hne; rw [← Nat.div_add_mod idx₁ D, ← Nat.div_add_mod idx₂ D, hq, hr']
        intro w hw₁ hw₂
        simp only [gateCodeWires_eq, List.mem_cons, List.not_mem_nil, or_false] at hw₁ hw₂
        generalize idx₁ / D = i₁ at hi₁ heq_idx hw₁
        generalize idx₁ % D = j₁ at hj₁ heq_idx hw₁
        generalize idx₂ / D = i₂ at hi₂ heq_idx hw₂
        generalize idx₂ % D = j₂ at hj₂ heq_idx hw₂
        have h21 : (i₁ + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hi₁
        have h31 : (j₁ + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hj₁
        have h22 : (i₂ + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hi₂
        have h32 : (j₂ + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hj₂
        rw [Nat.add_mul, one_mul] at h21 h31 h22 h32
        rcases hw₁ with rfl | rfl | rfl <;> rcases hw₂ with h | h | h
        · obtain ⟨hs, hi⟩ := hdiv_mod_inj (by omega) (by omega) (by omega :
            (i₁ + j₁) * P + i₁ = (i₂ + j₂) * P + i₂)
          exact heq_idx hi (by omega)
        · omega
        · omega
        · omega
        · obtain ⟨hi, hj⟩ := hdiv_mod_inj (by omega) (by omega) (by omega :
            i₁ * P + j₁ = i₂ * P + j₂)
          exact heq_idx hi hj
        · omega
        · omega
        · omega
        · obtain ⟨hj, hi⟩ := hdiv_mod_inj (by omega) (by omega) (by omega :
            j₁ * P + i₁ = j₂ * P + i₂)
          exact heq_idx hi hj
  have hxor_wf : ∀ layer ∈ transposeBlocks xorD
      ((List.range (2 * D)).map fun d ↦
        xorTreeLayers cap (ancBase + 2 * D * P + d * P) (ancBase + 4 * D * P + d * xorSz) L),
      WellFormedGateLayer m layer := by
    refine wellFormed_transposeBlocks ?_ ?_
    · intro B hB l hl
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hB
      have hd' := List.mem_range.mp hd
      have h1 : (d + 1) * P ≤ (2 * D) * P := Nat.mul_le_mul_right _ hd'
      have h2 : (d + 1) * xorSz ≤ (2 * D) * xorSz := Nat.mul_le_mul_right _ hd'
      rw [Nat.add_mul, one_mul] at h1 h2
      have h3 : 2 * D * P + 2 * D * P = 4 * D * P := by ring
      exact (isClassical_xorTreeLayers (m := m) hcap (by rw [← hP]; omega)
        (by rw [← hP]; omega) (Or.inl (by rw [← hP]; omega))).1 l hl
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {d₁ d₂} hd₁ hd₂ hne ↦ ?_) List.nodup_range
      have hd₁' := List.mem_range.mp hd₁; have hd₂' := List.mem_range.mp hd₂
      intro l₁ hl₁ g₁ hg₁ l₂ hl₂ g₂ hg₂ w hw₁ hw₂
      have h1 := mem_gateCodeWires_xorTreeLayers hcap hl₁ hg₁ hw₁
      have h2 := mem_gateCodeWires_xorTreeLayers hcap hl₂ hg₂ hw₂
      rw [← hP] at h1 h2
      have h1p : (d₁ + 1) * P ≤ (2 * D) * P := Nat.mul_le_mul_right _ hd₁'
      have h2p : (d₂ + 1) * P ≤ (2 * D) * P := Nat.mul_le_mul_right _ hd₂'
      rw [Nat.add_mul, one_mul] at h1p h2p
      have h3 : 2 * D * P + 2 * D * P = 4 * D * P := by ring
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (d₁ + 1) * P ≤ d₂ * P := Nat.mul_le_mul_right _ hlt
          rw [Nat.add_mul, one_mul] at this; omega
        · have : (d₂ + 1) * P ≤ d₁ * P := Nat.mul_le_mul_right _ hgt
          rw [Nat.add_mul, one_mul] at this; omega
      · omega
      · omega
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (d₁ + 1) * xorSz ≤ d₂ * xorSz := Nat.mul_le_mul_right _ hlt
          rw [Nat.add_mul, one_mul] at this; omega
        · have : (d₂ + 1) * xorSz ≤ d₁ * xorSz := Nat.mul_le_mul_right _ hgt
          rw [Nat.add_mul, one_mul] at this; omega
  have hbw_inj : ∀ d₁ d₂,
      binTreeOutWire (ancBase + 4 * D * P + d₁ * xorSz) P L =
      binTreeOutWire (ancBase + 4 * D * P + d₂ * xorSz) P L → d₁ = d₂ := fun d₁ d₂ heq ↦ by
    have h1 := binTreeOutWire_bounds (ancBase + 4 * D * P + d₁ * xorSz) P L hP1
    have h2 := binTreeOutWire_bounds (ancBase + 4 * D * P + d₂ * xorSz) P L hP1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (d₁ + 1) * xorSz ≤ d₂ * xorSz := Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, one_mul] at this; omega
    · have : (d₂ + 1) * xorSz ≤ d₁ * xorSz := Nat.mul_le_mul_right _ hgt
      rw [Nat.add_mul, one_mul] at this; omega
  have hred_wf : ∀ (n offOut offSrc : ℕ), offOut + n ≤ D → offSrc + n ≤ 2 * D →
      WellFormedGateLayer m ((List.range n).map fun i ↦
        (false, outBase + offOut + i,
          [binTreeOutWire (ancBase + 4 * D * P + (offSrc + i) * xorSz) P L])) :=
    fun n offOut offSrc ho hs ↦
      wellFormedGateLayer_cnot_list List.nodup_range
        (fun i hi ↦ by have := List.mem_range.mp hi; omega)
        (fun i hi ↦ by
          have hi' := List.mem_range.mp hi
          have hbw := binTreeOutWire_bounds
            (ancBase + 4 * D * P + (offSrc + i) * xorSz) P L hP1
          have hmul : (offSrc + i + 1) * xorSz ≤ (2 * D) * xorSz :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at hmul; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun _ _ _ _ h ↦ by have := hbw_inj _ _ h; omega)
        (fun i hi j hj ↦ by
          have hi' := List.mem_range.mp hi; have hj' := List.mem_range.mp hj
          have hbw := binTreeOutWire_bounds
            (ancBase + 4 * D * P + (offSrc + j) * xorSz) P L hP1
          have hmul : (offSrc + j + 1) * xorSz ≤ (2 * D) * xorSz :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at hmul
          rcases hout_anc with h | h <;> omega)
  constructor
  · intro layer hl
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with (((h | h) | rfl) | h) | (rfl | rfl | rfl | rfl)
    · exact hfanA_wf layer h
    · exact hfanB_wf layer h
    · exact hprod_wf
    · exact hxor_wf layer h
    · simpa using hred_wf D 0 0 (by omega) (by omega)
    · simpa using hred_wf r 0 (3 * r) (by omega) (by omega)
    · simpa using hred_wf r 0 (2 * r) (by omega) (by omega)
    · simpa using hred_wf r r (2 * r) (by omega) (by omega)
  · intro layer hl g hg
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with (((h | h) | rfl) | h) | (rfl | rfl | rfl | rfl)
    · refine classical_transposeBlocks (fun B hB l' hl' g' hg' ↦ ?_) layer h g hg
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hB
      have hi' := List.mem_range.mp hi
      have h1 : (i + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hi'
      rw [Nat.add_mul, one_mul] at h1
      exact (isClassical_fanOutTreeLayers (m := m) hcap (by omega) (by rw [← hP]; omega)
        (by rw [← hP]; rcases ha_anc with h | h <;> [exact Or.inl (by omega);
          exact Or.inr (by omega)])).2 l' hl' g' hg'
    · refine classical_transposeBlocks (fun B hB l' hl' g' hg' ↦ ?_) layer h g hg
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hB
      have hj' := List.mem_range.mp hj
      have h1 : (j + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hj'
      rw [Nat.add_mul, one_mul] at h1
      exact (isClassical_fanOutTreeLayers (m := m) hcap (by omega) (by rw [← hP]; omega)
        (by rw [← hP]; rcases hb_anc with h | h <;> [exact Or.inl (by omega);
          exact Or.inr (by omega)])).2 l' hl' g' hg'
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; rfl
    · refine classical_transposeBlocks (fun B hB l' hl' g' hg' ↦ ?_) layer h g hg
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hB
      have hd' := List.mem_range.mp hd
      have h1 : (d + 1) * P ≤ (2 * D) * P := Nat.mul_le_mul_right _ hd'
      have h2 : (d + 1) * xorSz ≤ (2 * D) * xorSz := Nat.mul_le_mul_right _ hd'
      rw [Nat.add_mul, one_mul] at h1 h2
      have h3 : 2 * D * P + 2 * D * P = 4 * D * P := by ring
      exact (isClassical_xorTreeLayers (m := m) hcap (by rw [← hP]; omega)
        (by rw [← hP]; omega) (Or.inl (by rw [← hP]; omega))).2 l' hl' g' hg'
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; rfl

/-! ### Part 4: Polynomial-Time Computability of `gfMulLayers` -/

private lemma pt_unary_max {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x ↦ max (f x) (g x)) enc encUnary :=
  (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le.comp (hf.prod hg)) hg hf).of_enc_eq
    fun x ↦ by
      by_cases h : f x ≤ g x <;> simp [h, le_of_not_ge]

private lemma pt_gfMulP :
    ComputableInPolyTime (fun r : ℕ ↦
      let D := 2 * r
      cappedPow2 (2 * max D 1 + 2) (Nat.clog 2 (max D 1))) encUnary encUnary := by
  have hD : ComputableInPolyTime (fun r : ℕ ↦ 2 * r) encUnary encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) ComputableInPolyTime.id'
  have hmax : ComputableInPolyTime (fun r : ℕ ↦ max (2 * r) 1) encUnary encUnary :=
    pt_unary_max hD (ComputableInPolyTime.const 1)
  have hcap : ComputableInPolyTime (fun r : ℕ ↦ 2 * max (2 * r) 1 + 2) encUnary encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hmax)
      (ComputableInPolyTime.const 2)
  have hL : ComputableInPolyTime (fun r : ℕ ↦ Nat.clog 2 (max (2 * r) 1)) encUnary encUnary :=
    computableInPolyTime_clog2.comp hmax
  exact computableInPolyTime_cappedPow2.comp (hcap.prod hL)

/-- Polynomial-time computability of `gfMulAncSize`. -/
theorem computableInPolyTime_gfMulAncSize :
    ComputableInPolyTime gfMulAncSize encUnary encUnary := by
  have hD : ComputableInPolyTime (fun r : ℕ ↦ 2 * r) encUnary encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) ComputableInPolyTime.id'
  have hmax : ComputableInPolyTime (fun r : ℕ ↦ max (2 * r) 1) encUnary encUnary :=
    pt_unary_max hD (ComputableInPolyTime.const 1)
  have hL : ComputableInPolyTime (fun r : ℕ ↦ Nat.clog 2 (max (2 * r) 1)) encUnary encUnary :=
    computableInPolyTime_clog2.comp hmax
  have hxorSz : ComputableInPolyTime (fun r : ℕ ↦
      max (Nat.clog 2 (max (2 * r) 1)) 1 *
        cappedPow2 (2 * max (2 * r) 1 + 2) (Nat.clog 2 (max (2 * r) 1))) encUnary encUnary :=
    ComputableInPolyTime.unary_mul'
      (pt_unary_max hL (ComputableInPolyTime.const 1)) pt_gfMulP
  have h1 := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hD) pt_gfMulP
  have h2 := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hD) hxorSz
  exact (ComputableInPolyTime.unary_add' h1 h2).of_enc_eq fun r ↦
    congrArg encUnary (by unfold gfMulAncSize; rfl)

/-- Polynomial-time computability of `gfMulDepth`. -/
theorem computableInPolyTime_gfMulDepth :
    ComputableInPolyTime gfMulDepth encUnary encUnary := by
  have hD : ComputableInPolyTime (fun r : ℕ ↦ 2 * r) encUnary encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) ComputableInPolyTime.id'
  have hmax : ComputableInPolyTime (fun r : ℕ ↦ max (2 * r) 1) encUnary encUnary :=
    pt_unary_max hD (ComputableInPolyTime.const 1)
  have hL : ComputableInPolyTime (fun r : ℕ ↦ Nat.clog 2 (max (2 * r) 1)) encUnary encUnary :=
    computableInPolyTime_clog2.comp hmax
  have hL0 : ComputableInPolyTime (fun r : ℕ ↦ Nat.clog 2 (max (2 * r) 1) == 0)
      encUnary encBool :=
    ComputableInPolyTime.unary_beq hL (ComputableInPolyTime.const 0)
  have hxorD : ComputableInPolyTime
      (fun r : ℕ ↦ if Nat.clog 2 (max (2 * r) 1) = 0 then 1 else 2 * Nat.clog 2 (max (2 * r) 1))
      encUnary encUnary :=
    (ComputableInPolyTime.ite' hL0 (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hL)).of_enc_eq fun r ↦ by
      by_cases h : Nat.clog 2 (max (2 * r) 1) = 0 <;> simp [h]
  have hL1 := ComputableInPolyTime.unary_add' hL (ComputableInPolyTime.const 1)
  exact (ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' hL1 hL1)
        (ComputableInPolyTime.const 1))
      hxorD)
    (ComputableInPolyTime.const 4)).of_enc_eq fun r ↦
    congrArg encUnary (by unfold gfMulDepth; rfl)

private abbrev GFMulIn := ℕ × ℕ × ℕ × ℕ × ℕ

private abbrev encGFMulIn : GFMulIn ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))

private lemma pt_gfMulBinTreeOut :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ binTreeOutWire p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary encUnary)) encUnary := by
  let encP := encPair encUnary (encPair encUnary encUnary)
  have h1 : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ p.1) encP encUnary :=
    ComputableInPolyTime.id'.fst'
  have h2 : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ p.2.1) encP encUnary :=
    ComputableInPolyTime.id'.snd'.fst'
  have h3 : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ p.2.2) encP encUnary :=
    ComputableInPolyTime.id'.snd'.snd'
  have h0 : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ p.2.2 == 0) encP encBool :=
    ComputableInPolyTime.unary_beq h3 (ComputableInPolyTime.const 0)
  have hpos := ComputableInPolyTime.unary_add' h1
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_sub' h3 (ComputableInPolyTime.const 1)) h2)
  exact (ComputableInPolyTime.ite' h0 h1 hpos).of_enc_eq fun p ↦ by
    simp only [binTreeOutWire_eq]
    by_cases h : p.2.2 = 0 <;> simp [h]

/-- Polynomial-time computability of `gfMulLayers`. -/
theorem computableInPolyTime_gfMulLayers :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × ℕ × ℕ ↦ gfMulLayers p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))
      (encList (encList encGateCode)) := by
  have hr : ComputableInPolyTime (fun p : GFMulIn ↦ p.1) encGFMulIn encUnary :=
    ComputableInPolyTime.id'.fst'
  have ha : ComputableInPolyTime (fun p : GFMulIn ↦ p.2.1) encGFMulIn encUnary :=
    ComputableInPolyTime.id'.snd'.fst'
  have hb : ComputableInPolyTime (fun p : GFMulIn ↦ p.2.2.1) encGFMulIn encUnary :=
    ComputableInPolyTime.id'.snd'.snd'.fst'
  have hout : ComputableInPolyTime (fun p : GFMulIn ↦ p.2.2.2.1) encGFMulIn encUnary :=
    ComputableInPolyTime.id'.snd'.snd'.snd'.fst'
  have hanc : ComputableInPolyTime (fun p : GFMulIn ↦ p.2.2.2.2) encGFMulIn encUnary :=
    ComputableInPolyTime.id'.snd'.snd'.snd'.snd'
  have hD : ComputableInPolyTime (fun p : GFMulIn ↦ 2 * p.1) encGFMulIn encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hr
  have hmax : ComputableInPolyTime (fun p : GFMulIn ↦ max (2 * p.1) 1) encGFMulIn encUnary :=
    pt_unary_max hD (ComputableInPolyTime.const 1)
  have hL : ComputableInPolyTime (fun p : GFMulIn ↦ Nat.clog 2 (max (2 * p.1) 1))
      encGFMulIn encUnary := computableInPolyTime_clog2.comp hmax
  have hcap : ComputableInPolyTime (fun p : GFMulIn ↦ 2 * max (2 * p.1) 1 + 2)
      encGFMulIn encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hmax)
      (ComputableInPolyTime.const 2)
  have hP : ComputableInPolyTime
      (fun p : GFMulIn ↦ cappedPow2 (2 * max (2 * p.1) 1 + 2) (Nat.clog 2 (max (2 * p.1) 1)))
      encGFMulIn encUnary := pt_gfMulP.comp hr
  have hxorSz := ComputableInPolyTime.unary_mul'
    (pt_unary_max hL (ComputableInPolyTime.const 1)) hP
  have hL0 : ComputableInPolyTime (fun p : GFMulIn ↦ Nat.clog 2 (max (2 * p.1) 1) == 0)
      encGFMulIn encBool := ComputableInPolyTime.unary_beq hL (ComputableInPolyTime.const 0)
  have hxorD : ComputableInPolyTime
      (fun p : GFMulIn ↦
        if Nat.clog 2 (max (2 * p.1) 1) = 0 then 1 else 2 * Nat.clog 2 (max (2 * p.1) 1))
      encGFMulIn encUnary :=
    (ComputableInPolyTime.ite' hL0 (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hL)).of_enc_eq fun p ↦ by
      by_cases h : Nat.clog 2 (max (2 * p.1) 1) = 0 <;> simp [h]
  have hoffB := ComputableInPolyTime.unary_mul' hD hP
  have hoffProd := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hD) hP
  have hoffXor := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hD) hP
  let encQ := encPair encGFMulIn encUnary
  have hq1 : ComputableInPolyTime (fun q : GFMulIn × ℕ ↦ q.1) encQ encGFMulIn :=
    ComputableInPolyTime.id'.fst'
  have hq2 : ComputableInPolyTime (fun q : GFMulIn × ℕ ↦ q.2) encQ encUnary :=
    ComputableInPolyTime.id'.snd'
  -- Stage 1: `fanA`
  have hfanA : ComputableInPolyTime
      (fun p : GFMulIn ↦
        let D := 2 * p.1
        let L := Nat.clog 2 (max D 1)
        let cap := 2 * max D 1 + 2
        let P := cappedPow2 cap L
        transposeBlocks (L + 1)
          ((List.range D).map fun i ↦ fanOutTreeLayers cap (p.2.1 + i) (p.2.2.2.2 + i * P) L))
      encGFMulIn (encList (encList encGateCode)) := by
    have hbody : ComputableInPolyTime
        (fun q : GFMulIn × ℕ ↦
          let D := 2 * q.1.1
          let L := Nat.clog 2 (max D 1)
          let cap := 2 * max D 1 + 2
          let P := cappedPow2 cap L
          fanOutTreeLayers cap (q.1.2.1 + q.2) (q.1.2.2.2.2 + q.2 * P) L)
        encQ (encList (encList encGateCode)) := by
      have hsrc := ComputableInPolyTime.unary_add' (ha.comp hq1) hq2
      have hdst := ComputableInPolyTime.unary_add' (hanc.comp hq1)
        (ComputableInPolyTime.unary_mul' hq2 (hP.comp hq1))
      exact computableInPolyTime_fanOutTreeLayers (hcap.comp hq1) hsrc hdst (hL.comp hq1)
    have hbl := ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id'
      (hD.trans ComputableInPolyTime.range)
    exact computableInPolyTime_transposeBlocks
      (ComputableInPolyTime.unary_add' hL (ComputableInPolyTime.const 1)) hbl
  -- Stage 2: `fanB`
  have hfanB : ComputableInPolyTime
      (fun p : GFMulIn ↦
        let D := 2 * p.1
        let L := Nat.clog 2 (max D 1)
        let cap := 2 * max D 1 + 2
        let P := cappedPow2 cap L
        transposeBlocks (L + 1)
          ((List.range D).map fun j ↦
            fanOutTreeLayers cap (p.2.2.1 + j) (p.2.2.2.2 + D * P + j * P) L))
      encGFMulIn (encList (encList encGateCode)) := by
    have hbody : ComputableInPolyTime
        (fun q : GFMulIn × ℕ ↦
          let D := 2 * q.1.1
          let L := Nat.clog 2 (max D 1)
          let cap := 2 * max D 1 + 2
          let P := cappedPow2 cap L
          fanOutTreeLayers cap (q.1.2.2.1 + q.2) (q.1.2.2.2.2 + D * P + q.2 * P) L)
        encQ (encList (encList encGateCode)) := by
      have hsrc := ComputableInPolyTime.unary_add' (hb.comp hq1) hq2
      have hdst := ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (hanc.comp hq1) (hoffB.comp hq1))
        (ComputableInPolyTime.unary_mul' hq2 (hP.comp hq1))
      exact computableInPolyTime_fanOutTreeLayers (hcap.comp hq1) hsrc hdst (hL.comp hq1)
    have hbl := ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id'
      (hD.trans ComputableInPolyTime.range)
    exact computableInPolyTime_transposeBlocks
      (ComputableInPolyTime.unary_add' hL (ComputableInPolyTime.const 1)) hbl
  -- Stage 3: `prodL`
  have hprodL : ComputableInPolyTime
      (fun p : GFMulIn ↦
        let D := 2 * p.1
        let L := Nat.clog 2 (max D 1)
        let cap := 2 * max D 1 + 2
        let P := cappedPow2 cap L
        (List.range (D * D)).map fun idx ↦
          ((false, p.2.2.2.2 + 2 * D * P + (idx / D + idx % D) * P + idx / D,
            [p.2.2.2.2 + idx / D * P + idx % D,
             p.2.2.2.2 + D * P + idx % D * P + idx / D]) : GateCode))
      encGFMulIn (encList encGateCode) := by
    have hbody : ComputableInPolyTime
        (fun q : GFMulIn × ℕ ↦
          let D := 2 * q.1.1
          let L := Nat.clog 2 (max D 1)
          let cap := 2 * max D 1 + 2
          let P := cappedPow2 cap L
          ((false, q.1.2.2.2.2 + 2 * D * P + (q.2 / D + q.2 % D) * P + q.2 / D,
            [q.1.2.2.2.2 + q.2 / D * P + q.2 % D,
             q.1.2.2.2.2 + D * P + q.2 % D * P + q.2 / D]) : GateCode))
        encQ encGateCode := by
      have hi := ComputableInPolyTime.unary_div' hq2 (hD.comp hq1)
      have hj := ComputableInPolyTime.unary_mod' hq2 (hD.comp hq1)
      have hdst := ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' (hanc.comp hq1) (hoffProd.comp hq1))
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_add' hi hj) (hP.comp hq1)))
        hi
      have hc1 := ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (hanc.comp hq1)
          (ComputableInPolyTime.unary_mul' hi (hP.comp hq1)))
        hj
      have hc2 := ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' (hanc.comp hq1) (hoffB.comp hq1))
          (ComputableInPolyTime.unary_mul' hj (hP.comp hq1)))
        hi
      have hcs := ComputableInPolyTime.cons' hc1
        (ComputableInPolyTime.cons' hc2 (ComputableInPolyTime.const []))
      exact (ComputableInPolyTime.const false).prod (hdst.prod hcs)
    exact ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id'
      ((ComputableInPolyTime.unary_mul' hD hD).trans ComputableInPolyTime.range)
  -- Stage 4: `xorStage`
  have hxorStage : ComputableInPolyTime
      (fun p : GFMulIn ↦
        let D := 2 * p.1
        let L := Nat.clog 2 (max D 1)
        let cap := 2 * max D 1 + 2
        let P := cappedPow2 cap L
        let xorSz := max L 1 * P
        let xorD := if L = 0 then 1 else 2 * L
        transposeBlocks xorD
          ((List.range (2 * D)).map fun d ↦
            xorTreeLayers cap (p.2.2.2.2 + 2 * D * P + d * P)
              (p.2.2.2.2 + 4 * D * P + d * xorSz) L))
      encGFMulIn (encList (encList encGateCode)) := by
    have hbody : ComputableInPolyTime
        (fun q : GFMulIn × ℕ ↦
          let D := 2 * q.1.1
          let L := Nat.clog 2 (max D 1)
          let cap := 2 * max D 1 + 2
          let P := cappedPow2 cap L
          let xorSz := max L 1 * P
          xorTreeLayers cap (q.1.2.2.2.2 + 2 * D * P + q.2 * P)
            (q.1.2.2.2.2 + 4 * D * P + q.2 * xorSz) L)
        encQ (encList (encList encGateCode)) := by
      have hin := ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (hanc.comp hq1) (hoffProd.comp hq1))
        (ComputableInPolyTime.unary_mul' hq2 (hP.comp hq1))
      have ha' := ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (hanc.comp hq1) (hoffXor.comp hq1))
        (ComputableInPolyTime.unary_mul' hq2 (hxorSz.comp hq1))
      exact computableInPolyTime_xorTreeLayers (hcap.comp hq1) hin ha' (hL.comp hq1)
    have hbl := ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id'
      ((ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hD).trans
        ComputableInPolyTime.range)
    exact computableInPolyTime_transposeBlocks hxorD hbl
  -- Helper for stages 5–8 (`red1`..`red4`)
  have hmkRed : ∀ (nF offOutF offSrcF : GFMulIn → ℕ),
      ComputableInPolyTime nF encGFMulIn encUnary →
      ComputableInPolyTime offOutF encGFMulIn encUnary →
      ComputableInPolyTime offSrcF encGFMulIn encUnary →
      ComputableInPolyTime
        (fun p : GFMulIn ↦
          let D := 2 * p.1
          let L := Nat.clog 2 (max D 1)
          let cap := 2 * max D 1 + 2
          let P := cappedPow2 cap L
          let xorSz := max L 1 * P
          (List.range (nF p)).map fun i ↦
            ((false, p.2.2.2.1 + offOutF p + i,
              [binTreeOutWire (p.2.2.2.2 + 4 * D * P + (offSrcF p + i) * xorSz) P L]) : GateCode))
        encGFMulIn (encList encGateCode) := by
    intro nF offOutF offSrcF hnF hoffO hoffS
    have hbody : ComputableInPolyTime
        (fun q : GFMulIn × ℕ ↦
          let D := 2 * q.1.1
          let L := Nat.clog 2 (max D 1)
          let cap := 2 * max D 1 + 2
          let P := cappedPow2 cap L
          let xorSz := max L 1 * P
          ((false, q.1.2.2.2.1 + offOutF q.1 + q.2,
            [binTreeOutWire (q.1.2.2.2.2 + 4 * D * P + (offSrcF q.1 + q.2) * xorSz) P L]) :
              GateCode))
        encQ encGateCode := by
      have hdst := ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (hout.comp hq1) (hoffO.comp hq1)) hq2
      have hbase := ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (hanc.comp hq1) (hoffXor.comp hq1))
        (ComputableInPolyTime.unary_mul'
          (ComputableInPolyTime.unary_add' (hoffS.comp hq1) hq2) (hxorSz.comp hq1))
      have hsrc := pt_gfMulBinTreeOut.comp (hbase.prod ((hP.comp hq1).prod (hL.comp hq1)))
      have hcs := ComputableInPolyTime.cons' hsrc (ComputableInPolyTime.const [])
      exact (ComputableInPolyTime.const false).prod (hdst.prod hcs)
    exact ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id'
      (hnF.trans ComputableInPolyTime.range)
  have hred1 := hmkRed (fun p ↦ 2 * p.1) (fun _ ↦ 0) (fun _ ↦ 0)
    hD (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 0)
  have hred2 := hmkRed (fun p ↦ p.1) (fun _ ↦ 0) (fun p ↦ 3 * p.1)
    hr (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hr)
  have hred3 := hmkRed (fun p ↦ p.1) (fun _ ↦ 0) (fun p ↦ 2 * p.1)
    hr (ComputableInPolyTime.const 0) hD
  have hred4 := hmkRed (fun p ↦ p.1) (fun p ↦ p.1) (fun p ↦ 2 * p.1) hr hr hD
  have hreds := ComputableInPolyTime.cons' hred1
    (ComputableInPolyTime.cons' hred2
      (ComputableInPolyTime.cons' hred3
        (ComputableInPolyTime.cons' hred4 (ComputableInPolyTime.const []))))
  have hprodS := ComputableInPolyTime.cons' hprodL (ComputableInPolyTime.const [])
  have hall := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' hfanA hfanB) hprodS)
      hxorStage)
    hreds
  exact hall.of_enc_eq fun p ↦ by
    apply congrArg (encList (encList encGateCode))
    unfold gfMulLayers
    simp only [Nat.add_zero, Nat.zero_add]

end Papers.arxiv_2608_19158
