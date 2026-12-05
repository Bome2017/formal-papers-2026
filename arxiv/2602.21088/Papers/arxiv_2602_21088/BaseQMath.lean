module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Edenhofer, "A Space-space Trade-off
   for Directed st-Connectivity", arXiv:2602.21088, https://arxiv.org/abs/2602.21088. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21088.CRRBitEngine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Base-`q` Catalytic Register Algebra, Power-Series Division, and Binary Ripple Updates (Appendix A)

Formalizes the algebraic and bit-level foundation of Appendix A of Roman Edenhofer's paper
*"A Space-space Trade-off for Directed st-Connectivity"* (`arXiv:2602.21088`):

1. **Base-`q` bijection & MSB-flip**: bijective encoding between `Fin m → Fin q` and `Fin (q ^ m)`
   in `baseQBits q m = Nat.clog 2 (q ^ m)` bits, and the 1-bit MSB flip forcing every initial
   catalytic tape `cat : ℤ → Bool` into `[0, q ^ m)`.
2. **Exact algebraic register updates**: equivalence between Appendix A's modular carry-corrected
   update (`x ← x ± u · q^i (mod q^m)`, then `x ← x ∓ q^{i+1} (mod q^m)` on carry/borrow) and
   a single overflow-free/underflow-free addition or subtraction in `[0, q ^ m)`.
3. **Power-series division**: `powSeriesDivNum x Y B` reducing exact floor division `x / q ^ i`
   to modular arithmetic (`powSeriesGeomMod`) plus bit extraction via `CRRBitEngine`.
4. **Bit-by-bit ripple addition/subtraction**: exact soundness of single-pass LSB-to-MSB catalytic
   add and subtract on `B` bits.

## Main definitions

* `Papers.arxiv_2602_21088.baseQEncode`, `baseQDecode`, `baseQEquiv`, `baseQBits`.
* `Papers.arxiv_2602_21088.catReadNat`, `catWriteNat`, `baseQUpdateVal`.
* `Papers.arxiv_2602_21088.powSeriesGeomSum`, `powSeriesDivNum`, `powSeriesGeomMod`.
* `Papers.arxiv_2602_21088.rippleAddBit`, `rippleSubBit`, `rippleAddRun`, `rippleSubRun`.

## Main results

* `Papers.arxiv_2602_21088.msbFlip_lt_pow`: clearing bit `baseQBits q m - 1` guarantees a valid
  base-`q` configuration `< q ^ m` for every initial catalytic tape.
* `Papers.arxiv_2602_21088.baseQUpdateVal_spec`, `baseQUpdateVal_eq_twoStep`: exact register
  update algebra.
* `Papers.arxiv_2602_21088.powSeriesDivNum_div_eq`, `powSeriesGeomMod_inSpace`: exactness and
  `O(log q + log m)` computability of power-series division.
* `Papers.arxiv_2602_21088.rippleAddRun_eq`, `rippleSubRun_eq`: exactness of catalytic ripple
  addition and subtraction.
-/

public section

namespace Papers.arxiv_2602_21088

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Finset

/-! ### Part 1: Base-`q` Bijection, Catalytic Tape Nat Encoding, and MSB-Flip -/

/-- Encode `m` base-`q` registers `(r_0, ..., r_{m-1})` as `∑ i, r_i * q ^ i ∈ [0, q ^ m)`. -/
@[expose] def baseQEncode (q m : ℕ) (r : Fin m → Fin q) : ℕ :=
  ∑ i : Fin m, (r i).val * q ^ i.val

/-- Decode the `i`-th base-`q` register `⌊x / q ^ i⌋ mod q` from an integer `x`. -/
@[expose] def baseQDecode (q m : ℕ) (hq : 0 < q) (x : ℕ) (i : Fin m) : Fin q :=
  ⟨(x / q ^ i.val) % q, Nat.mod_lt _ hq⟩

theorem baseQDecode_val (q m : ℕ) (hq : 0 < q) (x : ℕ) (i : Fin m) :
    (baseQDecode q m hq x i).val = (x / q ^ i.val) % q := rfl

/-- Number of catalytic bits `⌈m log₂ q⌉ = Nat.clog 2 (q ^ m)` needed for `m` base-`q` registers. -/
@[expose] def baseQBits (q m : ℕ) : ℕ :=
  Nat.clog 2 (q ^ m)

theorem baseQEncode_lt {q m : ℕ} (hq : 0 < q) (r : Fin m → Fin q) :
    baseQEncode q m r < q ^ m := by
  unfold baseQEncode
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, pow_succ]
    have hlo : ∑ i : Fin m, (r i.castSucc).val * q ^ i.val < q ^ m := ih (fun i => r i.castSucc)
    have hhi : (r (Fin.last m)).val ≤ q - 1 := Nat.le_sub_one_of_lt (r (Fin.last m)).isLt
    have hmul : (r (Fin.last m)).val * q ^ m ≤ (q - 1) * q ^ m := Nat.mul_le_mul_right _ hhi
    have hq1 : (q - 1) * q ^ m + q ^ m = q ^ m * q := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hq, mul_comm]
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

theorem baseQDecode_baseQEncode {q m : ℕ} (hq : 0 < q) (r : Fin m → Fin q) (i : Fin m) :
    baseQDecode q m hq (baseQEncode q m r) i = r i := by
  ext
  simp only [baseQDecode, baseQEncode]
  have hsplit : ∑ j : Fin m, (r j).val * q ^ j.val =
      (∑ j ∈ Finset.range i.val,
        if h : j < m then (r ⟨j, h⟩).val * q ^ j else 0) +
      (r i).val * q ^ i.val +
      q ^ (i.val + 1) * (∑ k ∈ Finset.range (m - 1 - i.val),
        if h : i.val + 1 + k < m then (r ⟨i.val + 1 + k, h⟩).val * q ^ k else 0) := by
    have hrew : ∑ j : Fin m, (r j).val * q ^ j.val =
        ∑ j : Fin m, if h : j.val < m then (r ⟨j.val, h⟩).val * q ^ j.val else 0 :=
      Finset.sum_congr rfl fun j _ => by simp [j.isLt]
    rw [hrew, Fin.sum_univ_eq_sum_range
      (fun j => if h : j < m then (r ⟨j, h⟩).val * q ^ j else 0)]
    have h1 : m = (i.val + 1) + (m - 1 - i.val) := by omega
    have hadd := Finset.sum_range_add
      (fun j => if h : j < m then (r ⟨j, h⟩).val * q ^ j else 0) (i.val + 1) (m - 1 - i.val)
    rw [← h1] at hadd
    rw [hadd, Finset.sum_range_succ]
    simp only [i.isLt, ↓reduceDIte]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [pow_add]; ring
    · ring
  have hlo_lt : (∑ j ∈ Finset.range i.val,
      if h : j < m then (r ⟨j, h⟩).val * q ^ j else 0) < q ^ i.val := by
    let r' : Fin i.val → Fin q := fun j => r ⟨j.val, lt_trans j.isLt i.isLt⟩
    have heq : (∑ j ∈ Finset.range i.val,
        if h : j < m then (r ⟨j, h⟩).val * q ^ j else 0) = baseQEncode q i.val r' := by
      unfold baseQEncode
      have hrew' : ∑ j : Fin i.val, (r' j).val * q ^ j.val =
          ∑ j : Fin i.val, if h : j.val < i.val then (r' ⟨j.val, h⟩).val * q ^ j.val else 0 :=
        Finset.sum_congr rfl fun j _ => by simp [j.isLt]
      rw [hrew', Fin.sum_univ_eq_sum_range
        (fun j => if h : j < i.val then (r' ⟨j, h⟩).val * q ^ j else 0)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < i.val := Finset.mem_range.mp hj
      simp [r', hjlt, lt_trans hjlt i.isLt]
    rw [heq]
    exact baseQEncode_lt hq r'
  rw [hsplit]
  set lo := ∑ j ∈ Finset.range i.val, if h : j < m then (r ⟨j, h⟩).val * q ^ j else 0
  set hi := ∑ k ∈ Finset.range (m - 1 - i.val),
    if h : i.val + 1 + k < m then (r ⟨i.val + 1 + k, h⟩).val * q ^ k else 0
  have hqpow_pos : 0 < q ^ i.val := Nat.pow_pos hq
  have hrew : lo + (r i).val * q ^ i.val + q ^ (i.val + 1) * hi =
      lo + ((r i).val + q * hi) * q ^ i.val := by
    rw [pow_succ]; ring
  rw [hrew, Nat.add_mul_div_right _ _ hqpow_pos, Nat.div_eq_of_lt hlo_lt, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (r i).isLt]

theorem baseQEncode_baseQDecode {q m x : ℕ} (hq : 0 < q) (hx : x < q ^ m) :
    baseQEncode q m (baseQDecode q m hq x) = x := by
  induction m generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    simp [baseQEncode, show x = 0 by omega]
  | succ m ih =>
    unfold baseQEncode
    rw [Fin.sum_univ_succ]
    simp only [baseQDecode, Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ, pow_succ']
    have hdiv_lt : x / q < q ^ m := by
      rw [pow_succ'] at hx
      exact (Nat.div_lt_iff_lt_mul hq).mpr (by simpa [mul_comm] using hx)
    have htail : ∑ i : Fin m, (x / (q * q ^ i.val)) % q * (q * q ^ i.val) =
        q * baseQEncode q m (baseQDecode q m hq (x / q)) := by
      unfold baseQEncode
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [baseQDecode, Nat.div_div_eq_div_mul]
      ring
    rw [htail, ih hdiv_lt, add_comm, Nat.div_add_mod]

/-- Appendix A bijection between `m` registers over `Fin q` and `Fin (q ^ m)`. -/
def baseQEquiv (q m : ℕ) (hq : 0 < q) : (Fin m → Fin q) ≃ Fin (q ^ m) where
  toFun r := ⟨baseQEncode q m r, baseQEncode_lt hq r⟩
  invFun x := baseQDecode q m hq x.val
  left_inv r := funext fun i => baseQDecode_baseQEncode hq r i
  right_inv x := Fin.ext (baseQEncode_baseQDecode hq x.isLt)

theorem baseQBits_pos {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) : 1 ≤ baseQBits q m := by
  unfold baseQBits
  have hge2 : 2 ≤ q ^ m := by
    calc 2 ≤ q := hq
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ m := Nat.pow_le_pow_right (by omega) hm
  exact (Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by omega)

theorem baseQBits_le (q m : ℕ) : baseQBits q m ≤ m * (Nat.log2 q + 1) := by
  unfold baseQBits
  refine Nat.clog_le_of_le_pow ?_
  have hq : q ≤ 2 ^ (Nat.log2 q + 1) := Nat.lt_log2_self.le
  calc q ^ m ≤ (2 ^ (Nat.log2 q + 1)) ^ m := Nat.pow_le_pow_left hq m
    _ = 2 ^ (m * (Nat.log2 q + 1)) := by rw [← pow_mul, mul_comm]

/-- Read the natural number stored LSB-first in catalytic cells `0, 1, ..., B - 1`. -/
@[expose] def catReadNat (cat : ℤ → Bool) (B : ℕ) : ℕ :=
  ∑ b ∈ Finset.range B, (cat (b : ℤ)).toNat * 2 ^ b

theorem catReadNat_eq (cat : ℤ → Bool) (B : ℕ) :
    catReadNat cat B = ∑ b ∈ Finset.range B, (cat (b : ℤ)).toNat * 2 ^ b := rfl

/-- Write `x` LSB-first into catalytic cells `0, 1, ..., B - 1`, leaving all other cells fixed. -/
@[expose] def catWriteNat (cat : ℤ → Bool) (B x : ℕ) : ℤ → Bool :=
  fun z => if 0 ≤ z ∧ z < (B : ℤ) then x.testBit z.toNat else cat z

theorem catWriteNat_apply (cat : ℤ → Bool) (B x : ℕ) (z : ℤ) :
    catWriteNat cat B x z = if 0 ≤ z ∧ z < (B : ℤ) then x.testBit z.toNat else cat z := rfl

theorem catReadNat_lt (cat : ℤ → Bool) (B : ℕ) : catReadNat cat B < 2 ^ B := by
  unfold catReadNat
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hb : (cat (B : ℤ)).toNat ≤ 1 := by cases cat (B : ℤ) <;> simp
    have hmul : (cat (B : ℤ)).toNat * 2 ^ B ≤ 1 * 2 ^ B := Nat.mul_le_mul_right _ hb
    omega

theorem catReadNat_testBit (cat : ℤ → Bool) {B b : ℕ} (hb : b < B) :
    (catReadNat cat B).testBit b = cat (b : ℤ) := by
  let r : Fin B → Fin 2 := fun i => ⟨(cat (i.val : ℤ)).toNat, by cases cat (i.val : ℤ) <;> decide⟩
  have hbase : catReadNat cat B = baseQEncode 2 B r := by
    unfold catReadNat baseQEncode
    rw [← Fin.sum_univ_eq_sum_range (fun j => (cat (j : ℤ)).toNat * 2 ^ j) B]
  have hdec := baseQDecode_baseQEncode (q := 2) (m := B) (by decide) r ⟨b, hb⟩
  have hval : (catReadNat cat B / 2 ^ b) % 2 = (cat (b : ℤ)).toNat := by
    simpa [baseQDecode, hbase, r] using congrArg Fin.val hdec
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    hval]
  cases cat (b : ℤ) <;> decide

theorem catReadNat_catWriteNat {cat : ℤ → Bool} {B x : ℕ} (hx : x < 2 ^ B) :
    catReadNat (catWriteNat cat B x) B = x := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < B
  · rw [catReadNat_testBit _ hb]
    simp only [catWriteNat, Int.natCast_nonneg, Int.ofNat_lt.mpr hb, and_self, ↓reduceIte,
      Int.toNat_natCast]
  · rw [Nat.testBit_lt_two_pow ((catReadNat_lt _ B).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem catWriteNat_catReadNat (cat : ℤ → Bool) (B : ℕ) :
    catWriteNat cat B (catReadNat cat B) = cat := by
  funext z
  unfold catWriteNat
  split_ifs with h
  · have hz : z = (z.toNat : ℤ) := (Int.toNat_of_nonneg h.1).symm
    have hlt : z.toNat < B := by omega
    rw [catReadNat_testBit cat hlt, ← hz]
  · rfl

theorem catWriteNat_catWriteNat (cat : ℤ → Bool) (B x y : ℕ) :
    catWriteNat (catWriteNat cat B x) B y = catWriteNat cat B y := by
  funext z
  unfold catWriteNat
  by_cases h : 0 ≤ z ∧ z < (B : ℤ)
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]

theorem catReadNat_update_top_false {cat : ℤ → Bool} {B : ℕ} (hB : 1 ≤ B) :
    catReadNat (Function.update cat ((B - 1 : ℕ) : ℤ) false) B < 2 ^ (B - 1) := by
  unfold catReadNat
  have hsplit := Finset.sum_range_succ
    (f := fun b => (Function.update cat ((B - 1 : ℕ) : ℤ) false (b : ℤ)).toNat * 2 ^ b) (B - 1)
  rw [Nat.sub_add_cancel hB] at hsplit
  rw [hsplit]
  simp only [Function.update_self, Bool.toNat_false, zero_mul, add_zero]
  exact catReadNat_lt _ _

/-- **Appendix A MSB-flip validity**: clearing bit `baseQBits q m - 1` forces the integer stored in
bits `0 .. baseQBits q m - 1` strictly below `q ^ m` for EVERY initial catalytic tape `cat`. -/
theorem msbFlip_lt_pow {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) (cat : ℤ → Bool) :
    catReadNat (Function.update cat ((baseQBits q m - 1 : ℕ) : ℤ) false) (baseQBits q m) <
      q ^ m := by
  have hBpos : 1 ≤ baseQBits q m := baseQBits_pos hq hm
  have hlt1 := catReadNat_update_top_false (cat := cat) hBpos
  have hlt2 : 2 ^ (baseQBits q m - 1) < q ^ m := by
    have hlt_clog : baseQBits q m - 1 < Nat.clog 2 (q ^ m) := by
      dsimp only [baseQBits] at hBpos ⊢; omega
    exact (Nat.lt_clog_iff_pow_lt one_lt_two).mp hlt_clog
  exact hlt1.trans hlt2

/-! ### Part 2: Exact Base-`q` Register-Update Algebra -/

/-- Exact value of the joint base-`q` integer after updating register `i` by `± u (mod q)`. -/
@[expose] def baseQUpdateVal (q x i u : ℕ) (isSub : Bool) : ℕ :=
  let ri := (x / q ^ i) % q
  if isSub then
    if u ≤ ri then x - u * q ^ i else x + (q - u) * q ^ i
  else
    if ri + u < q then x + u * q ^ i else x - (q - u) * q ^ i

theorem baseQUpdateVal_eq (q x i u : ℕ) (isSub : Bool) :
    baseQUpdateVal q x i u isSub =
      let ri := (x / q ^ i) % q
      if isSub then
        if u ≤ ri then x - u * q ^ i else x + (q - u) * q ^ i
      else
        if ri + u < q then x + u * q ^ i else x - (q - u) * q ^ i := rfl

/-- Lower bound justifying no underflow in the subtraction branches of `baseQUpdateVal`. -/
theorem mul_pow_le_of_le_digit {q x i c : ℕ} (hc : c ≤ (x / q ^ i) % q) :
    c * q ^ i ≤ x := by
  have h1 : c * q ^ i ≤ ((x / q ^ i) % q) * q ^ i := Nat.mul_le_mul_right _ hc
  have h2 : ((x / q ^ i) % q) * q ^ i ≤ (x / q ^ i) * q ^ i :=
    Nat.mul_le_mul_right _ (Nat.mod_le _ _)
  have h3 : (x / q ^ i) * q ^ i ≤ x := by
    calc (x / q ^ i) * q ^ i = q ^ i * (x / q ^ i) := mul_comm _ _
      _ ≤ q ^ i * (x / q ^ i) + x % q ^ i := Nat.le_add_right _ _
      _ = x := Nat.div_add_mod x (q ^ i)
  exact (h1.trans h2).trans h3

/-- Upper bound justifying no overflow past `q ^ m` in the addition branches of `baseQUpdateVal`. -/
theorem add_mul_pow_lt_of_digit_add_lt {q m x i c : ℕ} (hq : 0 < q) (hi : i < m)
    (hx : x < q ^ m) (hc : (x / q ^ i) % q + c < q) :
    x + c * q ^ i < q ^ m := by
  let r := baseQDecode q m hq x
  let r' : Fin m → Fin q := fun j =>
    if hj : j.val = i then ⟨(r j).val + c, by simpa [r, baseQDecode, hj] using hc⟩ else r j
  have hsum : baseQEncode q m r' = x + c * q ^ i := by
    have hdiff : baseQEncode q m r' = baseQEncode q m r + c * q ^ i := by
      unfold baseQEncode
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨i, hi⟩ : Fin m)),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨i, hi⟩ : Fin m))]
      have hrest : ∑ j ∈ Finset.univ.erase (⟨i, hi⟩ : Fin m), (r' j).val * q ^ j.val =
          ∑ j ∈ Finset.univ.erase (⟨i, hi⟩ : Fin m), (r j).val * q ^ j.val := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j.val ≠ i := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        simp [r', hne]
      rw [hrest]
      simp only [r', ↓reduceDIte]
      ring
    rw [hdiff, baseQEncode_baseQDecode hq hx]
  rw [← hsum]
  exact baseQEncode_lt hq r'

/-- **Exact register-update theorem (Appendix A Lemma, algebraic core)**:
`baseQUpdateVal q x i u isSub` remains `< q ^ m` and updates register `i` to `(r_i ± u) % q` while
leaving every other register `j ≠ i` unchanged. -/
theorem baseQUpdateVal_spec {q m x i u : ℕ} (hq : 0 < q) (hi : i < m)
    (hx : x < q ^ m) (hu : u < q) (isSub : Bool) :
    baseQUpdateVal q x i u isSub < q ^ m ∧
    (∀ j : Fin m, baseQDecode q m hq (baseQUpdateVal q x i u isSub) j =
      if j.val = i then
        ⟨if isSub then ((baseQDecode q m hq x j).val + q - u) % q
         else ((baseQDecode q m hq x j).val + u) % q,
         by split_ifs <;> exact Nat.mod_lt _ hq⟩
      else baseQDecode q m hq x j) := by
  let r := baseQDecode q m hq x
  let newVal : ℕ := if isSub then ((r ⟨i, hi⟩).val + q - u) % q else ((r ⟨i, hi⟩).val + u) % q
  have hnewVal_lt : newVal < q := by dsimp only [newVal]; split_ifs <;> exact Nat.mod_lt _ hq
  let r' : Fin m → Fin q := fun j =>
    if j.val = i then ⟨newVal, hnewVal_lt⟩ else r j
  have hEncode_eq : baseQEncode q m r' = baseQUpdateVal q x i u isSub := by
    have hsplit : baseQEncode q m r' + (r ⟨i, hi⟩).val * q ^ i =
        baseQEncode q m r + newVal * q ^ i := by
      unfold baseQEncode
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨i, hi⟩ : Fin m)),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨i, hi⟩ : Fin m))]
      have hrest : ∑ j ∈ Finset.univ.erase (⟨i, hi⟩ : Fin m), (r' j).val * q ^ j.val =
          ∑ j ∈ Finset.univ.erase (⟨i, hi⟩ : Fin m), (r j).val * q ^ j.val := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j.val ≠ i := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        simp [r', hne]
      rw [hrest]
      simp only [r', ↓reduceIte]
      ring
    rw [baseQEncode_baseQDecode hq hx] at hsplit
    set ri := (x / q ^ i) % q
    have hri_lt : ri < q := Nat.mod_lt _ hq
    have hri_eq : (r ⟨i, hi⟩).val = ri := rfl
    rw [hri_eq] at hsplit
    unfold baseQUpdateVal
    cases isSub
    · simp only [Bool.false_eq_true, ↓reduceIte] at hsplit ⊢
      by_cases hlt : ri + u < q
      · rw [ite_eq_left hlt]
        have hnv : newVal = ri + u := by
          dsimp only [newVal]; rw [hri_eq]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact Nat.mod_eq_of_lt hlt
        rw [hnv, add_mul] at hsplit; omega
      · rw [ite_eq_right hlt]
        have hnv : newVal = ri + u - q := by
          dsimp only [newVal]; rw [hri_eq]; simp only [Bool.false_eq_true, ↓reduceIte]
          conv_lhs => rw [show ri + u = (ri + u - q) + q by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hle : (q - u) * q ^ i ≤ x := mul_pow_le_of_le_digit (by omega)
        have hmul_eq : newVal * q ^ i + (q - u) * q ^ i = ri * q ^ i := by
          rw [hnv, ← add_mul, show ri + u - q + (q - u) = ri by omega]
        omega
    · simp only [↓reduceIte] at hsplit ⊢
      by_cases hle : u ≤ ri
      · rw [ite_eq_left hle]
        have hnv : newVal = ri - u := by
          dsimp only [newVal]; rw [hri_eq]; simp only [↓reduceIte]
          rw [show ri + q - u = (ri - u) + q by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have hle_x : u * q ^ i ≤ x := mul_pow_le_of_le_digit hle
        have hmul_eq : newVal * q ^ i + u * q ^ i = ri * q ^ i := by
          rw [hnv, ← add_mul, Nat.sub_add_cancel hle]
        omega
      · rw [ite_eq_right hle]
        have hnv : newVal = ri + (q - u) := by
          dsimp only [newVal]; rw [hri_eq]; simp only [↓reduceIte]
          rw [show ri + q - u = ri + (q - u) by omega, Nat.mod_eq_of_lt (by omega)]
        rw [hnv, add_mul] at hsplit; omega
  rw [← hEncode_eq]
  refine ⟨baseQEncode_lt hq r', fun j => ?_⟩
  rw [baseQDecode_baseQEncode hq r' j]
  dsimp only [r', newVal, r]
  by_cases hj : j.val = i
  · rw [ite_eq_left hj, ite_eq_left hj]
    have hjeq : j = ⟨i, hi⟩ := Fin.ext hj
    subst hjeq; rfl
  · rw [ite_eq_right hj, ite_eq_right hj]

/-- Equivalence with Appendix A's two-step modular formula (`x ← x ± u · q^i (mod q^m)`, then
carry/borrow correction `x ← x ∓ q^{i+1} (mod q^m)`). -/
theorem baseQUpdateVal_eq_twoStep {q m x i u : ℕ} (hq : 0 < q) (hi : i < m)
    (hx : x < q ^ m) (hu : u < q) :
    ((x + u * q ^ i) % q ^ m +
      if q ≤ (x / q ^ i) % q + u then q ^ m - q ^ (i + 1) % q ^ m else 0) % q ^ m =
      baseQUpdateVal q x i u false ∧
    ((x + q ^ m - u * q ^ i) % q ^ m +
      if (x / q ^ i) % q < u then q ^ (i + 1) % q ^ m else 0) % q ^ m =
      baseQUpdateVal q x i u true := by
  have hqm_pos : 0 < q ^ m := Nat.pow_pos hq
  have huq_lt : u * q ^ i < q ^ m := by
    calc u * q ^ i < q * q ^ i := Nat.mul_lt_mul_of_pos_right hu (Nat.pow_pos hq)
      _ = q ^ (i + 1) := by rw [pow_succ']
      _ ≤ q ^ m := Nat.pow_le_pow_right hq hi
  have hqi1_le : q ^ (i + 1) ≤ q ^ m := Nat.pow_le_pow_right hq hi
  constructor
  · unfold baseQUpdateVal
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : (x / q ^ i) % q + u < q
    · have hnot : ¬ q ≤ (x / q ^ i) % q + u := by omega
      rw [ite_eq_right hnot, ite_eq_left hlt, add_zero, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (add_mul_pow_lt_of_digit_add_lt hq hi hx hlt)
    · have hge : q ≤ (x / q ^ i) % q + u := by omega
      rw [ite_eq_left hge, ite_eq_right hlt]
      have hsub_le : (q - u) * q ^ i ≤ x := mul_pow_le_of_le_digit (by omega)
      have hq1_split : q ^ (i + 1) = u * q ^ i + (q - u) * q ^ i := by
        rw [← add_mul, Nat.add_sub_of_le hu.le, pow_succ']
      have hstep : ((x + u * q ^ i) % q ^ m + (q ^ m - q ^ (i + 1) % q ^ m)) % q ^ m =
          (x - (q - u) * q ^ i) % q ^ m := by
        have hlt_q1 : q ^ (i + 1) % q ^ m < q ^ m := Nat.mod_lt _ hqm_pos
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hmul_eq : x + u * q ^ i + (q ^ m - q ^ (i + 1) % q ^ m) =
            (x - (q - u) * q ^ i) + (q ^ (i + 1) + q ^ m - q ^ (i + 1) % q ^ m) := by omega
        have hdvd : q ^ m ∣ q ^ (i + 1) + q ^ m - q ^ (i + 1) % q ^ m := by
          rcases eq_or_lt_of_le hqi1_le with heq | hlt'
          · rw [heq, Nat.mod_self]; exact ⟨2, by omega⟩
          · rw [Nat.mod_eq_of_lt hlt']; exact ⟨1, by omega⟩
        obtain ⟨k, hk⟩ := hdvd
        rw [hmul_eq, hk, Nat.add_mul_mod_self_left]
      rw [hstep, Nat.mod_eq_of_lt (by omega)]
  · unfold baseQUpdateVal
    simp only [↓reduceIte]
    by_cases hle : u ≤ (x / q ^ i) % q
    · have hnot : ¬ (x / q ^ i) % q < u := by omega
      rw [ite_eq_right hnot, ite_eq_left hle, add_zero, Nat.mod_mod]
      have hsub : u * q ^ i ≤ x := mul_pow_le_of_le_digit hle
      rw [show x + q ^ m - u * q ^ i = (x - u * q ^ i) + q ^ m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hlt : (x / q ^ i) % q < u := by omega
      rw [ite_eq_left hlt, ite_eq_right hle]
      have hq1_split : q ^ (i + 1) = u * q ^ i + (q - u) * q ^ i := by
        rw [← add_mul, Nat.add_sub_of_le hu.le, pow_succ']
      have hadd_lt : x + (q - u) * q ^ i < q ^ m :=
        add_mul_pow_lt_of_digit_add_lt hq hi hx (by omega)
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      have heq : x + q ^ m - u * q ^ i + q ^ (i + 1) = (x + (q - u) * q ^ i) + q ^ m := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hadd_lt]

/-! ### Part 3: Power-Series Division (`x / q ^ i`) in Logarithmic Space -/

/-- Truncated geometric series `∑_{t=0}^{T-1} (2^E - Y)^t · (2^E)^{T - 1 - t}`. -/
@[expose] def powSeriesGeomSum (E Y T : ℕ) : ℕ :=
  ∑ t ∈ Finset.range T, (2 ^ E - Y) ^ t * 2 ^ (E * (T - 1 - t))

private theorem powSeriesGeomSum_succ (E Y T : ℕ) :
    powSeriesGeomSum E Y (T + 1) = 2 ^ E * powSeriesGeomSum E Y T + (2 ^ E - Y) ^ T := by
  unfold powSeriesGeomSum
  rw [Finset.sum_range_succ, Finset.mul_sum]
  simp only [Nat.add_sub_cancel, Nat.sub_self, mul_zero, pow_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have htlt : t < T := Finset.mem_range.mp ht
  have hexp : E * (T - t) = E + E * (T - 1 - t) := by
    rw [show T - t = 1 + (T - 1 - t) by omega, mul_add, mul_one]
  rw [hexp, pow_add]; ring

theorem mul_powSeriesGeomSum {E Y T : ℕ} (hY : Y ≤ 2 ^ E) :
    Y * powSeriesGeomSum E Y T + (2 ^ E - Y) ^ T = 2 ^ (E * T) := by
  induction T with
  | zero => simp [powSeriesGeomSum]
  | succ T ih =>
    rw [powSeriesGeomSum_succ, mul_add, ← mul_assoc, mul_comm Y (2 ^ E), mul_assoc]
    have h1 : 2 ^ E * (Y * powSeriesGeomSum E Y T) + 2 ^ E * (2 ^ E - Y) ^ T =
        2 ^ (E * (T + 1)) := by
      rw [← mul_add, ih, ← pow_add, show E + E * T = E * (T + 1) by ring]
    have h2 : Y * (2 ^ E - Y) ^ T + (2 ^ E - Y) ^ (T + 1) = 2 ^ E * (2 ^ E - Y) ^ T := by
      rw [pow_succ', ← add_mul, Nat.add_sub_of_le hY]
    omega

/-- Power-series numerator for exact division `x / Y` (`1 ≤ Y < 2 ^ B`, `x < 2 ^ B`):
`powSeriesDivNum x Y B / 2 ^ ((Nat.log 2 Y + 1) * (2 * B + 2)) = x / Y`. -/
@[expose] def powSeriesDivNum (x Y B : ℕ) : ℕ :=
  let E := Nat.log 2 Y + 1
  let T := 2 * B + 2
  x * powSeriesGeomSum E Y T + 2 ^ (E * T - B - 1)

theorem powSeriesDivNum_eq (x Y B : ℕ) :
    powSeriesDivNum x Y B =
      x * powSeriesGeomSum (Nat.log 2 Y + 1) Y (2 * B + 2) +
        2 ^ ((Nat.log 2 Y + 1) * (2 * B + 2) - B - 1) := rfl

theorem powSeriesDivNum_div_eq {x Y B : ℕ} (hx : x < 2 ^ B) (hYpos : 1 ≤ Y) (hYlt : Y < 2 ^ B) :
    powSeriesDivNum x Y B / 2 ^ ((Nat.log 2 Y + 1) * (2 * B + 2)) = x / Y := by
  set E := Nat.log 2 Y + 1
  set T := 2 * B + 2
  set S := powSeriesGeomSum E Y T
  set u := 2 ^ E - Y
  have hE1 : 1 ≤ E := Nat.succ_le_succ (Nat.zero_le _)
  have hY_lt_2E : Y < 2 ^ E := Nat.lt_pow_succ_log_self one_lt_two Y
  have h2Em1_le : 2 ^ (E - 1) ≤ Y := Nat.pow_log_le_self 2 (by omega)
  have hu_le : u ≤ 2 ^ (E - 1) := by
    have hpow : 2 ^ E = 2 ^ (E - 1) + 2 ^ (E - 1) := by
      conv_lhs => rw [show E = (E - 1) + 1 by omega, pow_succ]
      omega
    omega
  have hT_le_ET : T ≤ E * T := Nat.le_mul_of_pos_left T hE1
  have hET_ge : B + 2 ≤ E * T := by dsimp only [T] at hT_le_ET ⊢; omega
  have hgeom : Y * S + u ^ T = 2 ^ (E * T) := mul_powSeriesGeomSum hY_lt_2E.le
  have huT_le : u ^ T ≤ 2 ^ (E * T - T) := by
    calc u ^ T ≤ (2 ^ (E - 1)) ^ T := Nat.pow_le_pow_left hu_le T
      _ = 2 ^ ((E - 1) * T) := by rw [← pow_mul]
      _ = 2 ^ (E * T - T) := by rw [Nat.sub_mul, one_mul]
  have hxuT_lt : x * u ^ T < Y * 2 ^ (E * T - B - 1) := by
    have hposPow : 0 < 2 ^ (E * T - T) := Nat.pow_pos (by decide)
    have h1 : x * u ^ T < 2 ^ B * 2 ^ (E * T - T) :=
      lt_of_le_of_lt (Nat.mul_le_mul_left x huT_le) (Nat.mul_lt_mul_of_pos_right hx hposPow)
    have h2 : 2 ^ B * 2 ^ (E * T - T) = 2 ^ (E * T - B - 2) := by
      rw [← pow_add]; congr 1; dsimp only [T] at hT_le_ET ⊢; omega
    have h3 : 2 ^ (E * T - B - 2) < 2 ^ (E * T - B - 1) :=
      Nat.pow_lt_pow_right one_lt_two (by omega)
    have h4 : 2 ^ (E * T - B - 1) ≤ Y * 2 ^ (E * T - B - 1) := Nat.le_mul_of_pos_left _ hYpos
    omega
  have hYshift_lt : Y * 2 ^ (E * T - B - 1) < 2 ^ (E * T) := by
    have hposSh : 0 < 2 ^ (E * T - B - 1) := Nat.pow_pos (by decide)
    calc Y * 2 ^ (E * T - B - 1) < 2 ^ B * 2 ^ (E * T - B - 1) :=
          Nat.mul_lt_mul_of_pos_right hYlt hposSh
      _ = 2 ^ (E * T - 1) := by rw [← pow_add]; congr 1; omega
      _ < 2 ^ (E * T) := Nat.pow_lt_pow_right one_lt_two (by omega)
  have hY_mul_num : Y * (x * S + 2 ^ (E * T - B - 1)) + x * u ^ T =
      x * 2 ^ (E * T) + Y * 2 ^ (E * T - B - 1) := by
    calc Y * (x * S + 2 ^ (E * T - B - 1)) + x * u ^ T
        = x * (Y * S + u ^ T) + Y * 2 ^ (E * T - B - 1) := by ring
      _ = x * 2 ^ (E * T) + Y * 2 ^ (E * T - B - 1) := by rw [hgeom]
  set d := x / Y
  set rem := x % Y
  have hx_eq : x = d * Y + rem := by rw [mul_comm]; exact (Nat.div_add_mod x Y).symm
  have hrem_lt : rem < Y := Nat.mod_lt x hYpos
  have hlo : d * 2 ^ (E * T) ≤ x * S + 2 ^ (E * T - B - 1) := by
    by_contra hlt
    push Not at hlt
    have hmul : Y * (x * S + 2 ^ (E * T - B - 1)) < Y * (d * 2 ^ (E * T)) :=
      Nat.mul_lt_mul_of_pos_left hlt hYpos
    have hge : Y * (d * 2 ^ (E * T)) ≤ x * 2 ^ (E * T) := by
      calc Y * (d * 2 ^ (E * T)) = d * Y * 2 ^ (E * T) := by ring
        _ ≤ (d * Y + rem) * 2 ^ (E * T) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
        _ = x * 2 ^ (E * T) := by rw [← hx_eq]
    omega
  have hhi : x * S + 2 ^ (E * T - B - 1) < (d + 1) * 2 ^ (E * T) := by
    by_contra hge
    push Not at hge
    have hmul : Y * ((d + 1) * 2 ^ (E * T)) ≤ Y * (x * S + 2 ^ (E * T - B - 1)) :=
      Nat.mul_le_mul_left Y hge
    have hle : x * 2 ^ (E * T) + 2 ^ (E * T) ≤ Y * ((d + 1) * 2 ^ (E * T)) := by
      have hx1 : x + 1 ≤ (d + 1) * Y := by rw [hx_eq, add_one_mul]; omega
      have h1 : (x + 1) * 2 ^ (E * T) ≤ ((d + 1) * Y) * 2 ^ (E * T) :=
        Nat.mul_le_mul_right _ hx1
      linarith
    omega
  have h2ET_pos : 0 < 2 ^ (E * T) := Nat.pow_pos (by decide)
  apply le_antisymm
  · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul h2ET_pos).mpr hhi)
  · exact (Nat.le_div_iff_mul_le h2ET_pos).mpr hlo

theorem powSeriesDivNum_lt {x Y B : ℕ} (hx : x < 2 ^ B) (hYpos : 1 ≤ Y) (hYlt : Y < 2 ^ B) :
    powSeriesDivNum x Y B < 2 ^ (B + (Nat.log 2 Y + 1) * (2 * B + 2)) := by
  have hdiv := powSeriesDivNum_div_eq hx hYpos hYlt
  have hq_lt : x / Y < 2 ^ B := lt_of_le_of_lt (Nat.div_le_self x Y) hx
  set E := Nat.log 2 Y + 1
  set T := 2 * B + 2
  have h2ET_pos : 0 < 2 ^ (E * T) := Nat.pow_pos (by decide)
  have hlt1 : powSeriesDivNum x Y B / 2 ^ (E * T) < 2 ^ B := hdiv ▸ hq_lt
  have hlt2 := (Nat.div_lt_iff_lt_mul h2ET_pos).mp hlt1
  rwa [← pow_add] at hlt2

/-- One step computing `powSeriesGeomSum E Y T % p` given `(2 ^ E % p, u % p, p)`. -/
@[expose] def powSeriesGeomStep (st : (ℕ × ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ × ℕ) × (ℕ × ℕ) :=
  let (p2E, uMod, p) := st.1
  let (acc, uPow) := st.2
  (st.1, ((acc * p2E + uPow) % p, (uPow * uMod) % p))

/-- Computable `powSeriesGeomSum E Y T % p` given `yMod = Y % p` (returns `0` if `p = 0`). -/
@[expose] def powSeriesGeomMod (E yMod T p : ℕ) : ℕ :=
  if p = 0 then 0
  else
    let p2E := modPowSafe 2 E p
    let uMod := (p2E + (p - yMod % p)) % p
    (powSeriesGeomStep^[T] ((p2E, uMod, p), (0, 1 % p))).2.1

theorem powSeriesGeomMod_eq {E Y T p : ℕ} (hY : Y ≤ 2 ^ E) (hp : 0 < p) :
    powSeriesGeomMod E (Y % p) T p = powSeriesGeomSum E Y T % p := by
  set p2E := modPowSafe 2 E p
  set uMod := (p2E + (p - (Y % p) % p)) % p
  have hp2E : p2E = 2 ^ E % p := modPowSafe_eq hp
  have huMod : uMod = (2 ^ E - Y) % p := by
    dsimp only [uMod]; rw [hp2E, Nat.mod_mod]
    have h1 : (2 ^ E - Y) + Y = 2 ^ E := Nat.sub_add_cancel hY
    have h2 := congrArg (· % p) h1
    rw [Nat.add_mod] at h2
    have hlt1 : (2 ^ E - Y) % p < p := Nat.mod_lt _ hp
    have hlt2 : Y % p < p := Nat.mod_lt _ hp
    have hlt3 : 2 ^ E % p < p := Nat.mod_lt _ hp
    have h3 : ((2 ^ E % p + (p - Y % p)) % p + Y % p) % p = 2 ^ E % p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show 2 ^ E % p + (p - Y % p) + Y % p = 2 ^ E % p + p by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hlt3]
    have hEq : ((2 ^ E % p + (p - Y % p)) % p + Y % p) % p =
        ((2 ^ E - Y) % p + Y % p) % p := h3.trans h2.symm
    have hltA : (2 ^ E % p + (p - Y % p)) % p < p := Nat.mod_lt _ hp
    set A := (2 ^ E % p + (p - Y % p)) % p
    set C := (2 ^ E - Y) % p
    set D := Y % p
    by_cases hAD : A + D < p <;> by_cases hCD : C + D < p
    · rw [Nat.mod_eq_of_lt hAD, Nat.mod_eq_of_lt hCD] at hEq; omega
    · rw [Nat.mod_eq_of_lt hAD, show C + D = (C + D - p) + p by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hEq; omega
    · rw [Nat.mod_eq_of_lt hCD, show A + D = (A + D - p) + p by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hEq; omega
    · rw [show A + D = (A + D - p) + p by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), show C + D = (C + D - p) + p by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hEq; omega
  have hiter : ∀ k, powSeriesGeomStep^[k] ((p2E, uMod, p), (0, 1 % p)) =
      ((p2E, uMod, p), (powSeriesGeomSum E Y k % p, (2 ^ E - Y) ^ k % p)) := by
    intro k; induction k with
    | zero => simp [powSeriesGeomSum]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      dsimp only [powSeriesGeomStep]
      congr 1; congr 1
      · rw [powSeriesGeomSum_succ, hp2E, Nat.add_mod, Nat.mod_mod,
          mul_comm (powSeriesGeomSum E Y k % p), ← Nat.mul_mod, ← Nat.add_mod]
      · rw [pow_succ, huMod, ← Nat.mul_mod]
  unfold powSeriesGeomMod
  rw [ite_eq_right hp.ne']
  dsimp only
  rw [hiter T]

theorem powSeriesGeomMod_inSpace :
    ComputableInSpace (fun p : ℕ × ℕ × ℕ × ℕ => powSeriesGeomMod p.1 p.2.1 p.2.2.1 p.2.2.2)
      encNat4 encNat fun p => (encNat4 p).length := by
  let encSt := encPair encNat3 encNat2
  have hstep : ComputableInSpace powSeriesGeomStep encSt encSt fun st => (encSt st).length := by
    have h1 := fst encNat3 encNat2; have h2 := snd encNat3 encNat2
    have hp2E := fst' h1; have huM := fst' (snd' h1); have hp := snd' (snd' h1)
    have hacc := fst' h2; have hup := snd' h2
    have hacc' := budget_natMod (budget_natAdd (budget_natMul hacc hp2E) hup) hp
    have hup' := budget_natMod (budget_natMul hup huM) hp
    exact budget_prod h1 (budget_prod hacc' hup')
  have hE := fst encNat encNat3
  have hyM := fst' (snd encNat encNat3)
  have hT := fst' (snd' (snd encNat encNat3))
  have hp := snd' (snd' (snd encNat encNat3))
  have hp2E := budget_modPowSafe (bNatConst 2) hE hp
  have huM := budget_natMod (budget_natAdd hp2E (budget_natSub hp (budget_natMod hyM hp))) hp
  have hinit : ComputableInSpace
      (fun p : ℕ × ℕ × ℕ × ℕ =>
        ((modPowSafe 2 p.1 p.2.2.2,
          (modPowSafe 2 p.1 p.2.2.2 + (p.2.2.2 - p.2.1 % p.2.2.2)) % p.2.2.2, p.2.2.2),
          (0, 1 % p.2.2.2)))
      encNat4 encSt fun p => (encNat4 p).length :=
    budget_prod (budget_prod hp2E (budget_prod huM hp))
      (budget_prod (bNatConst 0) (budget_natMod (bNatConst 1) hp))
  have hiter := budget_iterate
    (n := fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1)
    (init := fun p =>
      ((modPowSafe 2 p.1 p.2.2.2,
        (modPowSafe 2 p.1 p.2.2.2 + (p.2.2.2 - p.2.1 % p.2.2.2)) % p.2.2.2, p.2.2.2),
        (0, 1 % p.2.2.2)))
    (step := powSeriesGeomStep)
    (B := fun p => 32 * ((encNat4 p).length + 1))
    hT hinit hstep
    (fun p k _ => by
      rcases p with ⟨E, yMod, T, q⟩
      dsimp only
      have hmp0 : modPowSafe 2 E 0 = 0 := rfl
      have hinv : ∀ t,
          let st := powSeriesGeomStep^[t]
            ((modPowSafe 2 E q, (modPowSafe 2 E q + (q - yMod % q)) % q, q), (0, 1 % q))
          st.1 = (modPowSafe 2 E q, (modPowSafe 2 E q + (q - yMod % q)) % q, q) ∧
          st.2.1 ≤ q + 1 ∧ st.2.2 ≤ q + 1 := by
        intro t; induction t with
        | zero => exact ⟨rfl, Nat.zero_le _, by rcases Nat.eq_zero_or_pos q with rfl | hq <;>
            [simp; exact (Nat.mod_lt 1 hq).le.trans (by omega)]⟩
        | succ t iht =>
          rw [Function.iterate_succ_apply']
          rcases hst : powSeriesGeomStep^[t]
              ((modPowSafe 2 E q, (modPowSafe 2 E q + (q - yMod % q)) % q, q), (0, 1 % q)) with
            ⟨a1, a2⟩
          rw [hst] at iht; dsimp only at iht
          rcases iht.1 with rfl
          dsimp only [powSeriesGeomStep]
          rcases Nat.eq_zero_or_pos q with rfl | hq
          · refine ⟨rfl, ?_, ?_⟩
            · simp only [hmp0, mul_zero, zero_add, Nat.mod_zero]; exact iht.2.2
            · simp only [hmp0, Nat.mod_zero, zero_tsub, add_zero, mul_zero]; omega
          · exact ⟨rfl, (Nat.mod_lt _ hq).le.trans (by omega),
              (Nat.mod_lt _ hq).le.trans (by omega)⟩
      obtain ⟨h1, h2, h3⟩ := hinv k
      have hmp1 : modPowSafe 2 E q ≤ q := by
        rcases Nat.eq_zero_or_pos q with rfl | hq
        · simp [hmp0]
        · rw [modPowSafe_eq hq]; exact (Nat.mod_lt _ hq).le
      have hmp2 : (modPowSafe 2 E q + (q - yMod % q)) % q ≤ q := by
        rcases Nat.eq_zero_or_pos q with rfl | hq
        · simp [hmp0]
        · exact (Nat.mod_lt _ hq).le
      have hl1 := length_encNat_mono hmp1
      have hl2 := length_encNat_mono hmp2
      have hq_plus1 : ∀ v ≤ q + 1, (encNat v).length ≤ (encNat q).length + 2 := fun v hv => by
        have hq_lt : q < 2 ^ (encNat q).length := by
          rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self q
        have : q + 1 < 2 ^ ((encNat q).length + 2) := by
          have : 1 ≤ 2 ^ (encNat q).length := Nat.one_le_two_pow
          rw [pow_add]; omega
        exact length_encNat_le_of_lt_two_pow (lt_of_le_of_lt hv this)
      have hl3 := hq_plus1 _ h2
      have hl4 := hq_plus1 _ h3
      set st0 := ((modPowSafe 2 E q, (modPowSafe 2 E q + (q - yMod % q)) % q, q), (0, 1 % q))
      have heq : powSeriesGeomStep^[k] st0 =
          ((modPowSafe 2 E q, (modPowSafe 2 E q + (q - yMod % q)) % q, q),
            ((powSeriesGeomStep^[k] st0).2.1, (powSeriesGeomStep^[k] st0).2.2)) := by
        ext <;> simp [h1, st0]
      change (encSt (powSeriesGeomStep^[k] st0)).length ≤ _
      rw [heq]
      enc_len [encSt] at hl1 hl2 hl3 hl4 ⊢)
    (linear_mul 32)
  refine (budget_ite (budget_natEq hp (bNatConst 0)) (bNatConst 0) (fst' (snd' hiter))).of_enc_eq
    fun p => ?_
  rcases p with ⟨E, yMod, T, q⟩
  unfold powSeriesGeomMod
  by_cases hq : q = 0 <;> simp [hq]

theorem budget_powSeriesGeomMod {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {E yMod T p : α → ℕ} (hE : ComputableInSpace E encIn encNat Bs)
    (hyM : ComputableInSpace yMod encIn encNat Bs) (hT : ComputableInSpace T encIn encNat Bs)
    (hp : ComputableInSpace p encIn encNat Bs) :
    ComputableInSpace (fun x => powSeriesGeomMod (E x) (yMod x) (T x) (p x)) encIn encNat Bs :=
  (budget_comp_linear (g := fun p : ℕ × ℕ × ℕ × ℕ => powSeriesGeomMod p.1 p.2.1 p.2.2.1 p.2.2.2)
    powSeriesGeomMod_inSpace
    (budget_prod hE (budget_prod hyM (budget_prod hT hp)))).of_enc_eq fun _ => rfl

/-! ### Part 4: Bit-by-Bit Ripple Addition and Subtraction on Catalytic Bits -/

/-- One full-adder step `(sumBit, nextCarry)` for binary addition. -/
@[expose] def rippleAddBit (xb yb carry : Bool) : Bool × Bool :=
  (xor xb (xor yb carry), decide (2 ≤ xb.toNat + yb.toNat + carry.toNat))

/-- One full-subtractor step `(diffBit, nextBorrow)` for binary subtraction. -/
@[expose] def rippleSubBit (xb yb borrow : Bool) : Bool × Bool :=
  (xor xb (xor yb borrow), decide (xb.toNat < yb.toNat + borrow.toNat))

theorem rippleAddBit_spec (xb yb carry : Bool) :
    (rippleAddBit xb yb carry).1.toNat + 2 * (rippleAddBit xb yb carry).2.toNat =
      xb.toNat + yb.toNat + carry.toNat := by
  cases xb <;> cases yb <;> cases carry <;> decide

theorem rippleSubBit_spec (xb yb borrow : Bool) :
    (rippleSubBit xb yb borrow).1.toNat + yb.toNat + borrow.toNat =
      xb.toNat + 2 * (rippleSubBit xb yb borrow).2.toNat := by
  cases xb <;> cases yb <;> cases borrow <;> decide

/-- Inductive ripple-addition run over the first `k` bits. -/
@[expose] def rippleAddRun (x y : ℕ) : ℕ → (ℤ → Bool) → (ℤ → Bool) × Bool
  | 0, cat => (cat, false)
  | k + 1, cat =>
    let (cat', c) := rippleAddRun x y k cat
    let (ob, c') := rippleAddBit (x.testBit k) (y.testBit k) c
    (Function.update cat' (k : ℤ) ob, c')

theorem rippleAddRun_zero (x y : ℕ) (cat : ℤ → Bool) :
    rippleAddRun x y 0 cat = (cat, false) := rfl

theorem rippleAddRun_succ (x y k : ℕ) (cat : ℤ → Bool) :
    rippleAddRun x y (k + 1) cat =
      let (cat', c) := rippleAddRun x y k cat
      let (ob, c') := rippleAddBit (x.testBit k) (y.testBit k) c
      (Function.update cat' (k : ℤ) ob, c') := rfl

/-- Inductive ripple-subtraction run over the first `k` bits. -/
@[expose] def rippleSubRun (x y : ℕ) : ℕ → (ℤ → Bool) → (ℤ → Bool) × Bool
  | 0, cat => (cat, false)
  | k + 1, cat =>
    let (cat', b) := rippleSubRun x y k cat
    let (ob, b') := rippleSubBit (x.testBit k) (y.testBit k) b
    (Function.update cat' (k : ℤ) ob, b')

theorem rippleSubRun_zero (x y : ℕ) (cat : ℤ → Bool) :
    rippleSubRun x y 0 cat = (cat, false) := rfl

theorem rippleSubRun_succ (x y k : ℕ) (cat : ℤ → Bool) :
    rippleSubRun x y (k + 1) cat =
      let (cat', b) := rippleSubRun x y k cat
      let (ob, b') := rippleSubBit (x.testBit k) (y.testBit k) b
      (Function.update cat' (k : ℤ) ob, b') := rfl

private theorem nat_mod_two_pow_succ (n k : ℕ) :
    n % 2 ^ (k + 1) = n % 2 ^ k + (n.testBit k).toNat * 2 ^ k := by
  have htb : (n.testBit k).toNat = (n / 2 ^ k) % 2 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    interval_cases ((n / 2 ^ k) % 2) <;> decide
  have h1 := Nat.div_add_mod (n / 2 ^ k) 2
  have h2 := Nat.div_add_mod n (2 ^ k)
  have h3 := Nat.div_add_mod n (2 ^ k * 2)
  have h4 : n / (2 ^ k * 2) = n / 2 ^ k / 2 := (Nat.div_div_eq_div_mul n (2 ^ k) 2).symm
  have h5 : 2 ^ k * (2 * (n / 2 ^ k / 2) + n / 2 ^ k % 2) = 2 ^ k * (n / 2 ^ k) :=
    congrArg (2 ^ k * ·) h1
  rw [mul_add, ← mul_assoc, mul_comm (2 ^ k) (n / 2 ^ k % 2)] at h5
  rw [h4] at h3
  rw [htb, pow_succ]
  omega

theorem rippleAddRun_inv (x y : ℕ) (cat : ℤ → Bool) (k : ℕ) :
    let (cat', c) := rippleAddRun x y k cat
    catReadNat cat' k + c.toNat * 2 ^ k = x % 2 ^ k + y % 2 ^ k ∧
    ∀ z : ℤ, ¬ (0 ≤ z ∧ z < (k : ℤ)) → cat' z = cat z := by
  induction k with
  | zero => simp [rippleAddRun, catReadNat, Nat.mod_one]
  | succ k ih =>
    rcases hprev : rippleAddRun x y k cat with ⟨cat', c⟩
    rw [hprev] at ih
    dsimp only [rippleAddRun]
    rw [hprev]
    set ob := (rippleAddBit (x.testBit k) (y.testBit k) c).1
    set c' := (rippleAddBit (x.testBit k) (y.testBit k) c).2
    have hbit := rippleAddBit_spec (x.testBit k) (y.testBit k) c
    have hread : catReadNat (Function.update cat' (k : ℤ) ob) (k + 1) =
        catReadNat cat' k + ob.toNat * 2 ^ k := by
      unfold catReadNat
      rw [Finset.sum_range_succ, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < k := Finset.mem_range.mp hj
      rw [Function.update_of_ne (by omega)]
    refine ⟨?_, fun z hz => ?_⟩
    · rw [hread, nat_mod_two_pow_succ x k, nat_mod_two_pow_succ y k, pow_succ]
      have hmul : (ob.toNat + 2 * c'.toNat) * 2 ^ k =
          ((x.testBit k).toNat + (y.testBit k).toNat + c.toNat) * 2 ^ k :=
        congrArg (· * 2 ^ k) hbit
      linarith [ih.1]
    · rw [Function.update_of_ne (by omega)]
      exact ih.2 z (by omega)

theorem rippleAddRun_eq {x y B : ℕ} (cat : ℤ → Bool) (hsum : x + y < 2 ^ B) :
    (rippleAddRun x y B cat).1 = catWriteNat cat B (x + y) := by
  obtain ⟨hval, hout⟩ := rippleAddRun_inv x y cat B
  rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_right x y) hsum),
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left y x) hsum)] at hval
  have hc0 : (rippleAddRun x y B cat).2 = false := by
    cases h : (rippleAddRun x y B cat).2
    · rfl
    · rw [h] at hval; simp at hval; omega
  rw [hc0] at hval
  simp only [Bool.toNat_false, zero_mul, add_zero] at hval
  funext z
  unfold catWriteNat
  split_ifs with h
  · have hlt : z.toNat < B := by omega
    have hz : z = (z.toNat : ℤ) := (Int.toNat_of_nonneg h.1).symm
    conv_lhs => rw [hz]
    rw [← catReadNat_testBit (rippleAddRun x y B cat).1 hlt, hval]
  · exact hout z h

theorem rippleSubRun_inv (x y : ℕ) (cat : ℤ → Bool) (k : ℕ) :
    let (cat', b) := rippleSubRun x y k cat
    catReadNat cat' k + y % 2 ^ k = x % 2 ^ k + b.toNat * 2 ^ k ∧
    ∀ z : ℤ, ¬ (0 ≤ z ∧ z < (k : ℤ)) → cat' z = cat z := by
  induction k with
  | zero => simp [rippleSubRun, catReadNat, Nat.mod_one]
  | succ k ih =>
    rcases hprev : rippleSubRun x y k cat with ⟨cat', b⟩
    rw [hprev] at ih
    dsimp only [rippleSubRun]
    rw [hprev]
    set ob := (rippleSubBit (x.testBit k) (y.testBit k) b).1
    set b' := (rippleSubBit (x.testBit k) (y.testBit k) b).2
    have hbit := rippleSubBit_spec (x.testBit k) (y.testBit k) b
    have hread : catReadNat (Function.update cat' (k : ℤ) ob) (k + 1) =
        catReadNat cat' k + ob.toNat * 2 ^ k := by
      unfold catReadNat
      rw [Finset.sum_range_succ, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < k := Finset.mem_range.mp hj
      rw [Function.update_of_ne (by omega)]
    refine ⟨?_, fun z hz => ?_⟩
    · rw [hread, nat_mod_two_pow_succ x k, nat_mod_two_pow_succ y k, pow_succ]
      have hmul : (ob.toNat + (y.testBit k).toNat + b.toNat) * 2 ^ k =
          ((x.testBit k).toNat + 2 * b'.toNat) * 2 ^ k :=
        congrArg (· * 2 ^ k) hbit
      linarith [ih.1]
    · rw [Function.update_of_ne (by omega)]
      exact ih.2 z (by omega)

theorem rippleSubRun_eq {x y B : ℕ} (cat : ℤ → Bool) (hle : y ≤ x) (hx : x < 2 ^ B) :
    (rippleSubRun x y B cat).1 = catWriteNat cat B (x - y) := by
  obtain ⟨hval, hout⟩ := rippleSubRun_inv x y cat B
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (lt_of_le_of_lt hle hx)] at hval
  have hb0 : (rippleSubRun x y B cat).2 = false := by
    cases h : (rippleSubRun x y B cat).2
    · rfl
    · rw [h] at hval; simp at hval
      have := catReadNat_lt (rippleSubRun x y B cat).1 B
      omega
  rw [hb0] at hval
  simp only [Bool.toNat_false, zero_mul, add_zero] at hval
  have hread_eq : catReadNat (rippleSubRun x y B cat).1 B = x - y := by omega
  funext z
  unfold catWriteNat
  split_ifs with h
  · have hlt : z.toNat < B := by omega
    have hz : z = (z.toNat : ℤ) := (Int.toNat_of_nonneg h.1).symm
    conv_lhs => rw [hz]
    rw [← catReadNat_testBit (rippleSubRun x y B cat).1 hlt, hread_eq]
  · exact hout z h

end Papers.arxiv_2602_21088
