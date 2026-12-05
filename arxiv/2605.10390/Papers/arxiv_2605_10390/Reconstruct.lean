module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Dang'ana, "FractalSortCPU:
   Bandwidth-Efficient Compressed Radix Sort on CPU", arXiv:2605.10390,
   https://arxiv.org/abs/2605.10390. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2605_10390.Defs

import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# FractalSortCPU: Algorithm 5 (`FractalSortCPUA`) Reconstruction and Sorting

Formalizes Algorithm 5 (`ReconstructAll`, §3.7.3, `main.tex:339-370`) of Michael Dang'ana,
*FractalSortCPU: Bandwidth-Efficient Compressed Radix Sort on CPU* (`arXiv:2605.10390`).

## Main definitions

- `Papers.arxiv_2605_10390.encodeKeyLiteral`, `Papers.arxiv_2605_10390.decodeKeyLiteral`,
  `Papers.arxiv_2605_10390.treeWalkKey`, and `Papers.arxiv_2605_10390.reconstructAllLiteral`:
  1:1 formalization of the literal bit-packing and nested loop in Algorithm 5 (`main.tex:348-365`).
- `Papers.arxiv_2605_10390.encodeKeyMSB`, `Papers.arxiv_2605_10390.decodeKeyMSB`,
  `Papers.arxiv_2605_10390.reconstructAllMSB`, and `Papers.arxiv_2605_10390.fractalSortCPUA`:
  sharp MSB-first repair producing standard ascending numeric order.
- `Papers.arxiv_2605_10390.BinLayout` and `Papers.arxiv_2605_10390.BinLayout.IsEntrySorted`:
  compressed bin storage specification matching arrays `E`, `I`, and `C`.

## Main results

- `decodeKeyLiteral_encodeKeyLiteral`, `reconstructAllLiteral_perm`,
  `reconstructAllLiteral_sorted_by_treeWalkKey`, and `reconstructAllLiteralM_time`:
  lossless key recovery, permutation preservation, tree-walk order sorting, and exact
  `2 ^ (l_n - l_b) + n` loop complexity for literal Algorithm 5.
- `reconstructAllLiteral_not_sorted_counterexample`: explicit counterexample showing
  literal Algorithm 5 does not produce ascending numeric order (outputs `[0, 2, 1, 3]` on
  `[0, 1, 2, 3]` at `(p, l_n, l_b) = (2, 2, 0)` and `[4, 1]` at `(4, 2, 1)`).
- `decodeKeyMSB_encodeKeyMSB`, `reconstructAllMSB_perm`, `reconstructAllMSB_sorted`,
  `reconstructAllMSB_eq_mergeSort`, `fractalSortCPUA_eq_mergeSort`, and
  `reconstructAllMSBM_time`: full permutation, sortedness, and complexity proofs for the
  repaired MSB-first `FractalSortCPUA` pipeline, plus a concrete non-degenerate witness.
-/

public section

namespace Papers.arxiv_2605_10390

open Cslib.Algorithms.Lean

/-! ### Bit-Field Packing Arithmetic Helpers -/

private theorem testBit_add_mul_two_pow {a b w i : ℕ} (ha : a < 2 ^ w) :
    (a + b * 2 ^ w).testBit i = if i < w then a.testBit i else b.testBit (i - w) := by
  by_cases hi : i < w
  · simp only [hi, ↓reduceIte]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ w = 2 ^ i * 2 ^ (w - i) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hi)]
    have hmul : a + b * 2 ^ w = a + (b * 2 ^ (w - i)) * 2 ^ i := by
      rw [hpow]; ring
    rw [hmul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
    have hge : 1 ≤ w - i := by omega
    have heven : 2 ∣ 2 ^ (w - i) := by
      rw [← Nat.pow_one 2]
      exact Nat.pow_dvd_pow 2 hge
    rcases heven with ⟨q, hq⟩
    have hmod : (a / 2 ^ i + b * 2 ^ (w - i)) % 2 = (a / 2 ^ i) % 2 := by
      rw [hq]
      have hre : a / 2 ^ i + b * (2 * q) = a / 2 ^ i + 2 * (b * q) := by ring
      rw [hre, Nat.add_mul_mod_self_left]
    rw [hmod]
  · simp only [hi, ↓reduceIte]
    have hge : w ≤ i := Nat.le_of_not_lt hi
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 2 ^ w * 2 ^ (i - w) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hge]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),
      Nat.div_eq_of_lt ha, zero_add]

private theorem or_shiftLeft_eq_add_mul {a b w : ℕ} (ha : a < 2 ^ w) :
    a ||| (b <<< w) = a + b * 2 ^ w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, testBit_add_mul_two_pow ha]
  by_cases hi : i < w
  · have hnot : ¬ (w ≤ i) := by omega
    simp [hi, hnot]
  · have hge : w ≤ i := Nat.le_of_not_lt hi
    have ha0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hge))
    simp [hi, hge, ha0]

private theorem shiftLeft_or_eq_add_mul {a b w : ℕ} (ha : a < 2 ^ w) :
    (b <<< w) ||| a = a + b * 2 ^ w := by
  rw [Nat.or_comm]
  exact or_shiftLeft_eq_add_mul ha

private theorem and_two_pow_sub_one (x w : ℕ) : x &&& (2 ^ w - 1) = x % 2 ^ w := by
  exact Nat.and_two_pow_sub_one_eq_mod x w

/-! ### Literal Algorithm 5 Encoding and Decoding (`main.tex:348-365`) -/

/-- Compressed `(bin, entry)` encoding paired with literal Algorithm 5 (`main.tex:353-359`):
`b = BitReverse(k mod 2^(l_n - l_b), l_n - l_b)` and
`entry = (BitReverse((k / 2^(l_n - l_b)) mod 2^l_b, l_b) << (p - l_n)) | (k / 2^l_n)`. -/
def encodeKeyLiteral (p l_n l_b k : ℕ) : ℕ × ℕ :=
  let d := l_n - l_b
  let t := p - l_n
  let keyLow := k % 2 ^ d
  let offVal := (k / 2 ^ d) % 2 ^ l_b
  let trailing := k / 2 ^ l_n
  let b := bitReverse d keyLow
  let treeOff := bitReverse l_b offVal
  (b, (treeOff <<< t) ||| trailing)

/-- Exact 1:1 translation of the key decoding lines in Algorithm 5 (`main.tex:353, 356-359`). -/
def decodeKeyLiteral (p l_n l_b b entry : ℕ) : ℕ :=
  let t := p - l_n
  let keyLow := bitReverse (l_n - l_b) b
  let trailing := entry &&& (2 ^ t - 1)
  let treeOff := entry >>> t
  let offVal := bitReverse l_b treeOff
  keyLow ||| (offVal <<< (l_n - l_b)) ||| (trailing <<< l_n)

/-- The composite tree-walk key `(b << (l_b + (p - l_n))) | entry` ordered by literal
Algorithm 5 when bins are traversed sequentially and entries are sorted within each bin. -/
def treeWalkKey (p l_n l_b k : ℕ) : ℕ :=
  let enc := encodeKeyLiteral p l_n l_b k
  (enc.1 <<< (l_b + (p - l_n))) ||| enc.2

/-- Bin index produced by `encodeKeyLiteral` lies strictly below `2 ^ (l_n - l_b)`. -/
theorem encodeKeyLiteral_fst_lt (p l_n l_b k : ℕ) :
    (encodeKeyLiteral p l_n l_b k).1 < 2 ^ (l_n - l_b) := by
  exact bitReverse_lt (l_n - l_b) (k % 2 ^ (l_n - l_b))

/-- Compressed entry produced by `encodeKeyLiteral` for `k < 2 ^ p` lies below
`2 ^ (l_b + (p - l_n))`. -/
theorem encodeKeyLiteral_snd_lt {p l_n l_b k : ℕ} (hln : l_n ≤ p)
    (hk : k < 2 ^ p) :
    (encodeKeyLiteral p l_n l_b k).2 < 2 ^ (l_b + (p - l_n)) := by
  unfold encodeKeyLiteral
  dsimp only
  have htr : k / 2 ^ l_n < 2 ^ (p - l_n) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos l_n), ← Nat.pow_add]
    have hsum : p - l_n + l_n = p := Nat.sub_add_cancel hln
    rwa [hsum]
  have hoff : bitReverse l_b ((k / 2 ^ (l_n - l_b)) % 2 ^ l_b) < 2 ^ l_b :=
    bitReverse_lt l_b _
  rw [shiftLeft_or_eq_add_mul htr]
  have hpow : 2 ^ (l_b + (p - l_n)) = 2 ^ l_b * 2 ^ (p - l_n) := Nat.pow_add 2 l_b (p - l_n)
  rw [hpow]
  have hle : bitReverse l_b ((k / 2 ^ (l_n - l_b)) % 2 ^ l_b) + 1 ≤ 2 ^ l_b := hoff
  have hmul : (bitReverse l_b ((k / 2 ^ (l_n - l_b)) % 2 ^ l_b) + 1) * 2 ^ (p - l_n) ≤
      2 ^ l_b * 2 ^ (p - l_n) := Nat.mul_le_mul_right _ hle
  linarith

/-- Exact lossless reconstruction for literal Algorithm 5 (`main.tex:353-359`):
decoding `(encodeKeyLiteral p l_n l_b k)` recovers `k` for every `p`-bit key `k < 2 ^ p`. -/
theorem decodeKeyLiteral_encodeKeyLiteral {p l_n l_b k : ℕ} (hlb : l_b ≤ l_n) (hln : l_n ≤ p)
    (hk : k < 2 ^ p) :
    decodeKeyLiteral p l_n l_b (encodeKeyLiteral p l_n l_b k).1 (encodeKeyLiteral p l_n l_b k).2 =
      k := by
  unfold decodeKeyLiteral encodeKeyLiteral
  dsimp only
  set d := l_n - l_b
  set t := p - l_n
  have hd_add : d + l_b = l_n := Nat.sub_add_cancel hlb
  have htr_lt : k / 2 ^ l_n < 2 ^ t := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos l_n), ← Nat.pow_add]
    have hsum : t + l_n = p := Nat.sub_add_cancel hln
    rwa [hsum]
  set treeOff := bitReverse l_b ((k / 2 ^ d) % 2 ^ l_b)
  have hentry : (treeOff <<< t) ||| (k / 2 ^ l_n) = k / 2 ^ l_n + treeOff * 2 ^ t :=
    shiftLeft_or_eq_add_mul htr_lt
  rw [hentry, and_two_pow_sub_one, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htr_lt]
  rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos t),
    Nat.div_eq_of_lt htr_lt, zero_add]
  have hlow_lt : k % 2 ^ d < 2 ^ d := Nat.mod_lt k (Nat.two_pow_pos d)
  have hmid_lt : (k / 2 ^ d) % 2 ^ l_b < 2 ^ l_b := Nat.mod_lt _ (Nat.two_pow_pos l_b)
  rw [bitReverse_bitReverse hlow_lt, bitReverse_bitReverse hmid_lt]
  rw [or_shiftLeft_eq_add_mul hlow_lt]
  have hcomb_lt : k % 2 ^ d + ((k / 2 ^ d) % 2 ^ l_b) * 2 ^ d < 2 ^ l_n := by
    rw [← hd_add, Nat.pow_add]
    have hle : (k / 2 ^ d) % 2 ^ l_b + 1 ≤ 2 ^ l_b := hmid_lt
    have hmul : ((k / 2 ^ d) % 2 ^ l_b + 1) * 2 ^ d ≤ 2 ^ l_b * 2 ^ d :=
      Nat.mul_le_mul_right _ hle
    linarith [mul_comm (2 ^ d) (2 ^ l_b)]
  rw [or_shiftLeft_eq_add_mul hcomb_lt]
  have hdiv1 := Nat.div_add_mod k (2 ^ d)
  have hdiv2 := Nat.div_add_mod (k / 2 ^ d) (2 ^ l_b)
  have hdiv3 : (k / 2 ^ d) / 2 ^ l_b = k / 2 ^ l_n := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, hd_add]
  rw [hdiv3] at hdiv2
  have hpow : 2 ^ l_n = 2 ^ d * 2 ^ l_b := by rw [← hd_add, Nat.pow_add]
  calc
    k % 2 ^ d + k / 2 ^ d % 2 ^ l_b * 2 ^ d + k / 2 ^ l_n * 2 ^ l_n
        = 2 ^ d * (2 ^ l_b * (k / 2 ^ l_n) + k / 2 ^ d % 2 ^ l_b) + k % 2 ^ d := by
          rw [hpow]; ring
    _ = 2 ^ d * (k / 2 ^ d) + k % 2 ^ d := by rw [hdiv2]
    _ = k := hdiv1

/-- Inverse relation: `treeWalkKey` on a decoded literal key equals the composite bin/entry key. -/
theorem treeWalkKey_decodeKeyLiteral {p l_n l_b b entry : ℕ} (hlb : l_b ≤ l_n)
    (hb : b < 2 ^ (l_n - l_b)) (he : entry < 2 ^ (l_b + (p - l_n))) :
    treeWalkKey p l_n l_b (decodeKeyLiteral p l_n l_b b entry) =
      (b <<< (l_b + (p - l_n))) ||| entry := by
  set d := l_n - l_b
  set t := p - l_n
  have hd_add : d + l_b = l_n := Nat.sub_add_cancel hlb
  have hlt_low : bitReverse d b < 2 ^ d := bitReverse_lt d b
  have htr_lt : entry % 2 ^ t < 2 ^ t := Nat.mod_lt entry (Nat.two_pow_pos t)
  have htree_lt : entry / 2 ^ t < 2 ^ l_b := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t), ← Nat.pow_add]
    exact he
  have hoff_lt : bitReverse l_b (entry / 2 ^ t) < 2 ^ l_b := bitReverse_lt l_b _
  have hdec : decodeKeyLiteral p l_n l_b b entry =
      bitReverse d b + bitReverse l_b (entry / 2 ^ t) * 2 ^ d + (entry % 2 ^ t) * 2 ^ l_n := by
    unfold decodeKeyLiteral
    dsimp only
    rw [and_two_pow_sub_one, Nat.shiftRight_eq_div_pow]
    rw [or_shiftLeft_eq_add_mul hlt_low]
    have hmid_lt : bitReverse d b + bitReverse l_b (entry / 2 ^ t) * 2 ^ d < 2 ^ l_n := by
      rw [← hd_add, Nat.pow_add]
      have hle : bitReverse l_b (entry / 2 ^ t) + 1 ≤ 2 ^ l_b := hoff_lt
      have hmul : (bitReverse l_b (entry / 2 ^ t) + 1) * 2 ^ d ≤ 2 ^ l_b * 2 ^ d :=
        Nat.mul_le_mul_right _ hle
      linarith [mul_comm (2 ^ d) (2 ^ l_b)]
    exact or_shiftLeft_eq_add_mul hmid_lt
  have hpow : 2 ^ l_n = 2 ^ d * 2 ^ l_b := by rw [← hd_add, Nat.pow_add]
  have hmod_d : decodeKeyLiteral p l_n l_b b entry % 2 ^ d = bitReverse d b := by
    rw [hdec, hpow]
    have hre : bitReverse d b + bitReverse l_b (entry / 2 ^ t) * 2 ^ d +
        entry % 2 ^ t * (2 ^ d * 2 ^ l_b) =
        bitReverse d b + (bitReverse l_b (entry / 2 ^ t) + entry % 2 ^ t * 2 ^ l_b) * 2 ^ d := by
      ring
    rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_low]
  have hdiv_d : decodeKeyLiteral p l_n l_b b entry / 2 ^ d =
      bitReverse l_b (entry / 2 ^ t) + (entry % 2 ^ t) * 2 ^ l_b := by
    rw [hdec, hpow]
    have hre : bitReverse d b + bitReverse l_b (entry / 2 ^ t) * 2 ^ d +
        entry % 2 ^ t * (2 ^ d * 2 ^ l_b) =
        bitReverse d b + (bitReverse l_b (entry / 2 ^ t) + entry % 2 ^ t * 2 ^ l_b) * 2 ^ d := by
      ring
    rw [hre, Nat.add_mul_div_right _ _ (Nat.two_pow_pos d), Nat.div_eq_of_lt hlt_low, zero_add]
  have hdiv_ln : decodeKeyLiteral p l_n l_b b entry / 2 ^ l_n = entry % 2 ^ t := by
    rw [hdec]
    have hmid_lt : bitReverse d b + bitReverse l_b (entry / 2 ^ t) * 2 ^ d < 2 ^ l_n := by
      rw [← hd_add, Nat.pow_add]
      have hle : bitReverse l_b (entry / 2 ^ t) + 1 ≤ 2 ^ l_b := hoff_lt
      have hmul : (bitReverse l_b (entry / 2 ^ t) + 1) * 2 ^ d ≤ 2 ^ l_b * 2 ^ d :=
        Nat.mul_le_mul_right _ hle
      linarith [mul_comm (2 ^ d) (2 ^ l_b)]
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos l_n), Nat.div_eq_of_lt hmid_lt, zero_add]
  unfold treeWalkKey encodeKeyLiteral
  dsimp only
  rw [hmod_d, hdiv_d, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoff_lt, hdiv_ln]
  rw [bitReverse_bitReverse hb, bitReverse_bitReverse htree_lt]
  rw [shiftLeft_or_eq_add_mul htr_lt]
  have hrecon : entry % 2 ^ t + entry / 2 ^ t * 2 ^ t = entry := by
    have := Nat.div_add_mod entry (2 ^ t)
    linarith
  rw [hrecon]

/-! ### Repaired MSB-First Encoding and Decoding (Ascending Numeric Order) -/

/-- MSB-first compressed `(bin, entry)` encoding for `p`-bit keys:
`b` holds the top `l_n - l_b` bits and `entry` holds the remaining `l_b + (p - l_n)` bits
(middle `l_b` tree-offset bits concatenated with the lowest `p - l_n` trailing bits). -/
def encodeKeyMSB (p l_n l_b k : ℕ) : ℕ × ℕ :=
  let lowWidth := l_b + (p - l_n)
  (k >>> lowWidth, k &&& (2 ^ lowWidth - 1))

/-- MSB-first key reconstruction placing bin bits `b` in the top `l_n - l_b` bits,
within-bin offset bits `entry >>> t` in the next `l_b` bits, and trailing bits in the
lowest `t = p - l_n` bits. -/
def decodeKeyMSB (p l_n l_b b entry : ℕ) : ℕ :=
  let t := p - l_n
  let trailing := entry &&& (2 ^ t - 1)
  let treeOff := entry >>> t
  (b <<< (l_b + t)) ||| (treeOff <<< t) ||| trailing

/-- Bin index of `encodeKeyMSB` lies strictly below `2 ^ (l_n - l_b)` for `k < 2 ^ p`. -/
theorem encodeKeyMSB_fst_lt {p l_n l_b k : ℕ} (hlb : l_b ≤ l_n) (hln : l_n ≤ p)
    (hk : k < 2 ^ p) :
    (encodeKeyMSB p l_n l_b k).1 < 2 ^ (l_n - l_b) := by
  unfold encodeKeyMSB
  dsimp only
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
  have hsum : l_n - l_b + (l_b + (p - l_n)) = p := by omega
  rwa [hsum]

/-- Compressed entry of `encodeKeyMSB` lies strictly below `2 ^ (l_b + (p - l_n))`. -/
theorem encodeKeyMSB_snd_lt (p l_n l_b k : ℕ) :
    (encodeKeyMSB p l_n l_b k).2 < 2 ^ (l_b + (p - l_n)) := by
  unfold encodeKeyMSB
  dsimp only
  rw [and_two_pow_sub_one]
  exact Nat.mod_lt k (Nat.two_pow_pos _)

/-- Exact arithmetic identity for `decodeKeyMSB` when `entry < 2 ^ (l_b + (p - l_n))`. -/
theorem decodeKeyMSB_eq_add_mul {p l_n l_b b entry : ℕ}
    (he : entry < 2 ^ (l_b + (p - l_n))) :
    decodeKeyMSB p l_n l_b b entry = entry + b * 2 ^ (l_b + (p - l_n)) := by
  unfold decodeKeyMSB
  dsimp only
  set t := p - l_n
  rw [and_two_pow_sub_one, Nat.shiftRight_eq_div_pow]
  have htr_lt : entry % 2 ^ t < 2 ^ t := Nat.mod_lt entry (Nat.two_pow_pos t)
  have hpart : ((entry / 2 ^ t) <<< t) ||| (entry % 2 ^ t) = entry := by
    rw [shiftLeft_or_eq_add_mul htr_lt]
    have := Nat.div_add_mod entry (2 ^ t)
    linarith
  rw [Nat.or_assoc, hpart, shiftLeft_or_eq_add_mul he]

/-- Exact lossless reconstruction for MSB-first `decodeKeyMSB ∘ encodeKeyMSB`. -/
theorem decodeKeyMSB_encodeKeyMSB (p l_n l_b k : ℕ) :
    decodeKeyMSB p l_n l_b (encodeKeyMSB p l_n l_b k).1 (encodeKeyMSB p l_n l_b k).2 = k := by
  have he := encodeKeyMSB_snd_lt p l_n l_b k
  rw [decodeKeyMSB_eq_add_mul he]
  unfold encodeKeyMSB
  dsimp only
  rw [and_two_pow_sub_one, Nat.shiftRight_eq_div_pow]
  have := Nat.div_add_mod k (2 ^ (l_b + (p - l_n)))
  linarith

/-- Monotonicity of `decodeKeyMSB` across bins and within bins: if `(b₁, e₁) ≤ₗₑₓ (b₂, e₂)`
with `e₁, e₂ < 2 ^ (l_b + (p - l_n))`, then `decodeKeyMSB b₁ e₁ ≤ decodeKeyMSB b₂ e₂`. -/
theorem decodeKeyMSB_le_of_bin_le {p l_n l_b b₁ b₂ e₁ e₂ : ℕ}
    (he₁ : e₁ < 2 ^ (l_b + (p - l_n))) (he₂ : e₂ < 2 ^ (l_b + (p - l_n)))
    (h : b₁ < b₂ ∨ (b₁ = b₂ ∧ e₁ ≤ e₂)) :
    decodeKeyMSB p l_n l_b b₁ e₁ ≤ decodeKeyMSB p l_n l_b b₂ e₂ := by
  rw [decodeKeyMSB_eq_add_mul he₁, decodeKeyMSB_eq_add_mul he₂]
  rcases h with hlt | ⟨rfl, hle⟩
  · have hsucc : b₁ + 1 ≤ b₂ := hlt
    have hmul : (b₁ + 1) * 2 ^ (l_b + (p - l_n)) ≤ b₂ * 2 ^ (l_b + (p - l_n)) :=
      Nat.mul_le_mul_right _ hsucc
    linarith
  · omega

/-! ### Nested Loop Reconstruction (`ReconstructAll`, Algorithm 5) -/

/-- Generic nested-loop reconstruction matching lines 351–363 of Algorithm 5 (`main.tex:351-363`):
traverses bins `b, b + 1, ...` with running arrival offset `offset` and decodes each indexed
entry via `decode b entry`. -/
def reconstructBinsAux (decode : ℕ → ℕ → ℕ) (E I : List ℕ) :
    ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | b, offset, c :: cs =>
    let binOut :=
      (List.range c).map (fun s =>
        decode b (E.getD (offset + I.getD (offset + s) 0) 0))
    binOut ++ reconstructBinsAux decode E I (b + 1) (offset + c) cs

/-- Cost-tracked version of `reconstructBinsAux` using `Cslib.Algorithms.Lean.TimeM`:
charges `1` tick per outer-loop bin inspection plus `1` tick per inner-loop entry reconstruction
(`main.tex:369`). -/
def reconstructBinsAuxM (decode : ℕ → ℕ → ℕ) (E I : List ℕ) :
    ℕ → ℕ → List ℕ → TimeM ℕ (List ℕ)
  | _, _, [] => pure []
  | b, offset, c :: cs => do
    TimeM.tick 1
    TimeM.tick c
    let binOut :=
      (List.range c).map (fun s =>
        decode b (E.getD (offset + I.getD (offset + s) 0) 0))
    let rest ← reconstructBinsAuxM decode E I (b + 1) (offset + c) cs
    pure (binOut ++ rest)

/-- Literal Algorithm 5 (`ReconstructAll`, `main.tex:348-365`). -/
def reconstructAllLiteral (E I C : List ℕ) (p l_n l_b : ℕ) : List ℕ :=
  reconstructBinsAux (decodeKeyLiteral p l_n l_b) E I 0 0 C

/-- Cost-tracked literal Algorithm 5 (`main.tex:348-369`). -/
def reconstructAllLiteralM (E I C : List ℕ) (p l_n l_b : ℕ) : TimeM ℕ (List ℕ) :=
  reconstructBinsAuxM (decodeKeyLiteral p l_n l_b) E I 0 0 C

/-- Repaired MSB-first Algorithm 5 (`reconstructAllMSB`). -/
def reconstructAllMSB (E I C : List ℕ) (p l_n l_b : ℕ) : List ℕ :=
  reconstructBinsAux (decodeKeyMSB p l_n l_b) E I 0 0 C

/-- Cost-tracked repaired MSB-first Algorithm 5. -/
def reconstructAllMSBM (E I C : List ℕ) (p l_n l_b : ℕ) : TimeM ℕ (List ℕ) :=
  reconstructBinsAuxM (decodeKeyMSB p l_n l_b) E I 0 0 C

/-- Length of `reconstructBinsAux` equals the sum of bin counts `cs.sum`. -/
theorem reconstructBinsAux_length (decode : ℕ → ℕ → ℕ) (E I : List ℕ)
    (b offset : ℕ) (cs : List ℕ) :
    (reconstructBinsAux decode E I b offset cs).length = cs.sum := by
  induction cs generalizing b offset with
  | nil => simp [reconstructBinsAux]
  | cons c cs ih =>
    simp [reconstructBinsAux, ih]

/-- Return value of cost-tracked `reconstructBinsAuxM` agrees with `reconstructBinsAux`. -/
theorem reconstructBinsAuxM_ret (decode : ℕ → ℕ → ℕ) (E I : List ℕ)
    (b offset : ℕ) (cs : List ℕ) :
    (reconstructBinsAuxM decode E I b offset cs).ret =
      reconstructBinsAux decode E I b offset cs := by
  induction cs generalizing b offset with
  | nil => simp [reconstructBinsAuxM, reconstructBinsAux]
  | cons c cs ih =>
    simp [reconstructBinsAuxM, reconstructBinsAux, TimeM.ret_bind, ih]

/-- Exact total step count of `reconstructBinsAuxM` equals `cs.length + cs.sum`. -/
theorem reconstructBinsAuxM_time (decode : ℕ → ℕ → ℕ) (E I : List ℕ)
    (b offset : ℕ) (cs : List ℕ) :
    (reconstructBinsAuxM decode E I b offset cs).time = cs.length + cs.sum := by
  induction cs generalizing b offset with
  | nil => simp [reconstructBinsAuxM]
  | cons c cs ih =>
    simp only [reconstructBinsAuxM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      ih, List.length_cons, List.sum_cons]
    omega

/-! ### Compressed Bin Layout Structure (`BinLayout`) -/

/-- Valid compressed bin layout `(E, I, C)` for Algorithm 5 (`main.tex:346`) with respect to
a key-encoding map `encode : ℕ → ℕ × ℕ` and input list `keys`. -/
@[ext]
structure BinLayout (p l_n l_b : ℕ) (encode : ℕ → ℕ × ℕ) (keys : List ℕ) where
  /-- Compressed entry array `E` of length `n`. -/
  entries : List ℕ
  /-- Per-bin index permutation array `I` of length `n`. -/
  indices : List ℕ
  /-- Bin count array `C` of length `2 ^ (l_n - l_b)`. -/
  counts : List ℕ
  /-- Exact bin-count array length `n_bins = 2 ^ (l_n - l_b)`. -/
  counts_length : counts.length = 2 ^ (l_n - l_b)
  /-- Entry array length equals number of keys `n`. -/
  entries_length : entries.length = keys.length
  /-- Index array length equals number of keys `n`. -/
  indices_length : indices.length = keys.length
  /-- Total count across all bins equals `n`. -/
  counts_sum : counts.sum = keys.length
  /-- Each bin slice of `E` is a permutation of the encoded entries of keys falling in bin `b`. -/
  bin_entries_perm : ∀ (b : ℕ) (hb : b < counts.length),
    let off := (counts.take b).sum
    ((List.range (counts[b]'hb)).map (fun s => entries.getD (off + s) 0)).Perm
      ((keys.filter (fun k => decide ((encode k).1 = b))).map (fun k => (encode k).2))
  /-- Each bin slice of `I` is a permutation of `0, ..., C[b] - 1`. -/
  bin_index_perm : ∀ (b : ℕ) (hb : b < counts.length),
    let off := (counts.take b).sum
    ((List.range (counts[b]'hb)).map (fun s => indices.getD (off + s) 0)).Perm
      (List.range (counts[b]'hb))

/-- Within-bin sortedness condition for Algorithm 5 (`main.tex:340`): for every bin `b`,
traversing entries via `E[offset + I[offset + s]]` visits entries in ascending order. -/
def BinLayout.IsEntrySorted {p l_n l_b : ℕ} {encode : ℕ → ℕ × ℕ} {keys : List ℕ}
    (L : BinLayout p l_n l_b encode keys) : Prop :=
  ∀ (b : ℕ) (hb : b < L.counts.length),
    let off := (L.counts.take b).sum
    ((List.range (L.counts[b]'hb)).map (fun s =>
      L.entries.getD (off + L.indices.getD (off + s) 0) 0)).Pairwise (· ≤ ·)

private theorem flatMap_filter_range_perm (f : ℕ → ℕ) (m : ℕ) (keys : List ℕ)
    (hf : ∀ k ∈ keys, f k < m) :
    ((List.range m).flatMap (fun b => keys.filter (fun k => decide (f k = b)))).Perm keys := by
  induction keys with
  | nil =>
    simp
  | cons k ks ih =>
    have hfk : f k < m := hf k List.mem_cons_self
    have ih' := ih (fun x hx => hf x (List.mem_cons_of_mem k hx))
    have hsplit : List.range m =
        List.range (f k) ++ [f k] ++ (List.range (m - f k - 1)).map (fun j => f k + 1 + j) := by
      apply List.ext_getElem
      · simp only [List.length_range, List.length_append, List.length_singleton, List.length_map]
        omega
      · intro i hi₁ hi₂
        simp only [List.length_range] at hi₁
        rw [List.getElem_range]
        by_cases h1 : i < f k
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_range]
        · by_cases h2 : i = f k
          · subst h2
            rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
            simp
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_append, List.length_range, List.length_singleton,
              List.getElem_map, List.getElem_range]
            omega
    have hleft :
        ((List.range (f k)).flatMap
            (fun b => (k :: ks).filter (fun x => decide (f x = b)))) =
          (List.range (f k)).flatMap (fun b => ks.filter (fun x => decide (f x = b))) := by
      apply List.flatMap_congr
      intro b hb
      rw [List.mem_range] at hb
      simp [Nat.ne_of_gt hb]
    have hright :
        (((List.range (m - f k - 1)).map (fun j => f k + 1 + j)).flatMap
            (fun b => (k :: ks).filter (fun x => decide (f x = b)))) =
          ((List.range (m - f k - 1)).map (fun j => f k + 1 + j)).flatMap
            (fun b => ks.filter (fun x => decide (f x = b))) := by
      apply List.flatMap_congr
      intro b hb
      rw [List.mem_map] at hb
      rcases hb with ⟨j, _, rfl⟩
      have hne : f k ≠ f k + 1 + j := by omega
      simp [hne]
    have hmid :
        ([f k].flatMap (fun b => (k :: ks).filter (fun x => decide (f x = b)))) =
          k :: ks.filter (fun x => decide (f x = f k)) := by
      simp
    have hLHS :
        (List.range m).flatMap (fun b => (k :: ks).filter (fun x => decide (f x = b))) =
          ((List.range (f k)).flatMap (fun b => ks.filter (fun x => decide (f x = b)))) ++
            (k :: ks.filter (fun x => decide (f x = f k))) ++
            (((List.range (m - f k - 1)).map (fun j => f k + 1 + j)).flatMap
              (fun b => ks.filter (fun x => decide (f x = b)))) := by
      conv_lhs => rw [hsplit]
      rw [List.flatMap_append, List.flatMap_append, hleft, hmid, hright]
    have hRHS :
        (List.range m).flatMap (fun b => ks.filter (fun x => decide (f x = b))) =
          ((List.range (f k)).flatMap (fun b => ks.filter (fun x => decide (f x = b)))) ++
            (ks.filter (fun x => decide (f x = f k))) ++
            (((List.range (m - f k - 1)).map (fun j => f k + 1 + j)).flatMap
              (fun b => ks.filter (fun x => decide (f x = b)))) := by
      conv_lhs => rw [hsplit]
      simp [List.flatMap_append]
    rw [hLHS]
    have hmidPerm :
        (((List.range (f k)).flatMap (fun b => ks.filter (fun x => decide (f x = b)))) ++
          (k :: ks.filter (fun x => decide (f x = f k))) ++
          (((List.range (m - f k - 1)).map (fun j => f k + 1 + j)).flatMap
            (fun b => ks.filter (fun x => decide (f x = b))))).Perm
          (k :: (((List.range (f k)).flatMap (fun b => ks.filter (fun x => decide (f x = b)))) ++
            (ks.filter (fun x => decide (f x = f k))) ++
            (((List.range (m - f k - 1)).map (fun j => f k + 1 + j)).flatMap
              (fun b => ks.filter (fun x => decide (f x = b)))))) := by
      rw [List.append_assoc, List.append_assoc]
      exact List.perm_middle
    exact hmidPerm.trans ((hRHS ▸ ih').cons k)

private theorem reconstructBinsAux_perm_bins (decode : ℕ → ℕ → ℕ) (encode : ℕ → ℕ × ℕ)
    (E I C keys : List ℕ) (startBin : ℕ)
    (hdec : ∀ k ∈ keys, decode (encode k).1 (encode k).2 = k)
    (hE : ∀ (b : ℕ) (hb : b < C.length),
      ((List.range (C[b]'hb)).map (fun s => E.getD ((C.take b).sum + s) 0)).Perm
        ((keys.filter (fun k => decide ((encode k).1 = startBin + b))).map (fun k => (encode k).2)))
    (hI : ∀ (b : ℕ) (hb : b < C.length),
      ((List.range (C[b]'hb)).map (fun s => I.getD ((C.take b).sum + s) 0)).Perm
        (List.range (C[b]'hb))) :
    (reconstructBinsAux decode E I startBin 0 C).Perm
      ((List.range C.length).flatMap (fun b =>
        keys.filter (fun k => decide ((encode k).1 = startBin + b)))) := by
  have hgen :
      ∀ (cs : List ℕ) (b₀ off₀ : ℕ),
        (∀ (b : ℕ) (hb : b < cs.length),
          ((List.range (cs[b]'hb)).map (fun s => E.getD (off₀ + (cs.take b).sum + s) 0)).Perm
            ((keys.filter (fun k => decide ((encode k).1 = b₀ + b))).map
              (fun k => (encode k).2))) →
        (∀ (b : ℕ) (hb : b < cs.length),
          ((List.range (cs[b]'hb)).map (fun s => I.getD (off₀ + (cs.take b).sum + s) 0)).Perm
            (List.range (cs[b]'hb))) →
        (reconstructBinsAux decode E I b₀ off₀ cs).Perm
          ((List.range cs.length).flatMap (fun b =>
            keys.filter (fun k => decide ((encode k).1 = b₀ + b)))) := by
    intro cs
    induction cs with
    | nil =>
      intro b₀ off₀ _ _
      simp [reconstructBinsAux]
    | cons c cs ih =>
      intro b₀ off₀ hEc hIc
      simp only [reconstructBinsAux, List.length_cons, List.range_succ_eq_map,
        List.flatMap_cons, List.flatMap_map, Nat.add_zero]
      have hI0 := hIc 0 (by simp)
      have hE0 := hEc 0 (by simp)
      simp only [List.take_zero, List.sum_nil, add_zero, List.getElem_cons_zero] at hI0 hE0
      have hbin1 :
          ((List.range c).map (fun s => E.getD (off₀ + I.getD (off₀ + s) 0) 0)).Perm
            ((List.range c).map (fun s => E.getD (off₀ + s) 0)) := by
        have hm := hI0.map (fun j => E.getD (off₀ + j) 0)
        simpa [List.map_map, Function.comp_def] using hm
      have hbin2 :
          ((List.range c).map (fun s =>
              decode b₀ (E.getD (off₀ + I.getD (off₀ + s) 0) 0))).Perm
            (((keys.filter (fun k => decide ((encode k).1 = b₀))).map
              (fun k => (encode k).2)).map (decode b₀)) := by
        have hm := (hbin1.trans hE0).map (decode b₀)
        simpa [List.map_map, Function.comp_def] using hm
      have hbin3 :
          (((keys.filter (fun k => decide ((encode k).1 = b₀))).map
              (fun k => (encode k).2)).map (decode b₀)) =
            keys.filter (fun k => decide ((encode k).1 = b₀)) := by
        rw [List.map_map]
        conv_rhs => rw [← List.map_id (keys.filter (fun k => decide ((encode k).1 = b₀)))]
        apply List.map_congr_left
        intro k hk
        rw [List.mem_filter] at hk
        have hbk : (encode k).1 = b₀ := of_decide_eq_true hk.2
        simp only [Function.comp_apply, id_eq]
        rw [← hbk]
        exact hdec k hk.1
      rw [hbin3] at hbin2
      have hrest := ih (b₀ + 1) (off₀ + c)
        (fun b hb => by
          have h := hEc (b + 1) (by simpa using hb)
          have hadd : b₀ + (b + 1) = b₀ + 1 + b := by omega
          simpa [List.take_succ_cons, List.sum_cons, Nat.add_assoc, hadd] using h)
        (fun b hb => by
          have h := hIc (b + 1) (by simpa using hb)
          simpa [List.take_succ_cons, List.sum_cons, Nat.add_assoc] using h)
      have hshift :
          (List.range cs.length).flatMap
              (fun b => keys.filter (fun k => decide ((encode k).1 = b₀ + (b + 1)))) =
            (List.range cs.length).flatMap
              (fun b => keys.filter (fun k => decide ((encode k).1 = b₀ + 1 + b))) := by
        apply List.flatMap_congr
        intro b _
        have heq : b₀ + (b + 1) = b₀ + 1 + b := by omega
        simp [heq]
      rw [hshift]
      exact hbin2.append hrest
  exact hgen C startBin 0 (fun b hb => by simpa only [Nat.zero_add] using hE b hb)
    (fun b hb => by simpa only [Nat.zero_add] using hI b hb)

private theorem reconstructBinsAux_pairwise (decode : ℕ → ℕ → ℕ) (rel : ℕ → ℕ → Prop)
    (E I C : List ℕ) (b₀ off₀ : ℕ)
    (hbin : ∀ (b : ℕ) (hb : b < C.length),
      ((List.range (C[b]'hb)).map (fun s =>
        decode (b₀ + b)
          (E.getD (off₀ + (C.take b).sum + I.getD (off₀ + (C.take b).sum + s) 0) 0))).Pairwise rel)
    (hcross : ∀ (b₁ b₂ : ℕ) (hb₁ : b₁ < C.length) (hb₂ : b₂ < C.length), b₁ < b₂ →
      ∀ s₁ < C[b₁]'hb₁, ∀ s₂ < C[b₂]'hb₂,
        rel (decode (b₀ + b₁)
              (E.getD (off₀ + (C.take b₁).sum + I.getD (off₀ + (C.take b₁).sum + s₁) 0) 0))
            (decode (b₀ + b₂)
              (E.getD (off₀ + (C.take b₂).sum + I.getD (off₀ + (C.take b₂).sum + s₂) 0) 0))) :
    (reconstructBinsAux decode E I b₀ off₀ C).Pairwise rel := by
  induction C generalizing b₀ off₀ with
  | nil => simp [reconstructBinsAux]
  | cons c cs ih =>
    simp only [reconstructBinsAux]
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · have h0 := hbin 0 (by simp)
      simpa using h0
    · apply ih (b₀ + 1) (off₀ + c)
      · intro b hb
        have h := hbin (b + 1) (by simpa using hb)
        have hadd : b₀ + (b + 1) = b₀ + 1 + b := by omega
        simpa [List.take_succ_cons, List.sum_cons, Nat.add_assoc, hadd] using h
      · intro b₁ b₂ hb₁ hb₂ hlt s₁ hs₁ s₂ hs₂
        have h := hcross (b₁ + 1) (b₂ + 1) (by simpa using hb₁) (by simpa using hb₂)
          (by omega) s₁ hs₁ s₂ hs₂
        have h1 : b₀ + (b₁ + 1) = b₀ + 1 + b₁ := by omega
        have h2 : b₀ + (b₂ + 1) = b₀ + 1 + b₂ := by omega
        simpa [List.take_succ_cons, List.sum_cons, Nat.add_assoc, h1, h2] using h
    · intro x hx y hy
      rw [List.mem_map] at hx
      rcases hx with ⟨s₁, hs₁, rfl⟩
      rw [List.mem_range] at hs₁
      have hmem : ∀ (ds : List ℕ) (b' o' : ℕ),
          y ∈ reconstructBinsAux decode E I b' o' ds →
            ∃ (j : ℕ) (hj : j < ds.length) (s₂ : ℕ),
              s₂ < ds[j]'hj ∧
              y = decode (b' + j)
                (E.getD (o' + (ds.take j).sum + I.getD (o' + (ds.take j).sum + s₂) 0) 0) := by
        intro ds
        induction ds with
        | nil =>
          intro b' o' hm
          simp [reconstructBinsAux] at hm
        | cons d ds' ihd =>
          intro b' o' hm
          simp only [reconstructBinsAux, List.mem_append] at hm
          rcases hm with hm₁ | hm₂
          · rw [List.mem_map] at hm₁
            rcases hm₁ with ⟨s₂, hs₂, rfl⟩
            rw [List.mem_range] at hs₂
            exact ⟨0, by simp, s₂, by simpa using hs₂, by simp⟩
          · rcases ihd (b' + 1) (o' + d) hm₂ with ⟨j, hj, s₂, hs₂, rfl⟩
            refine ⟨j + 1, by simpa using hj, s₂, by simpa using hs₂, ?_⟩
            have hadd : b' + (j + 1) = b' + 1 + j := by omega
            simp [List.take_succ_cons, List.sum_cons, Nat.add_assoc, hadd]
      rcases hmem cs (b₀ + 1) (off₀ + c) hy with ⟨j, hj, s₂, hs₂, rfl⟩
      have hc := hcross 0 (j + 1) (by simp) (by simpa using hj) (by omega) s₁ hs₁ s₂ hs₂
      have hadd : b₀ + (j + 1) = b₀ + 1 + j := by omega
      simpa [List.take_succ_cons, List.sum_cons, Nat.add_assoc, hadd] using hc

/-! ### Main Theorems for Literal Algorithm 5 (`main.tex:342-370`) -/

/-- Output length of literal Algorithm 5 equals `n = keys.length` (`main.tex:347`). -/
theorem reconstructAllLiteral_length {p l_n l_b : ℕ} {keys : List ℕ}
    (L : BinLayout p l_n l_b (encodeKeyLiteral p l_n l_b) keys) :
    (reconstructAllLiteral L.entries L.indices L.counts p l_n l_b).length = keys.length := by
  rw [reconstructAllLiteral, reconstructBinsAux_length, L.counts_sum]

/-- Exact loop step count of literal Algorithm 5 (`main.tex:369`):
`2 ^ (l_n - l_b)` outer-loop bin checks plus `n` inner-loop entry decodes. -/
theorem reconstructAllLiteralM_time {p l_n l_b : ℕ} {keys : List ℕ}
    (L : BinLayout p l_n l_b (encodeKeyLiteral p l_n l_b) keys) :
    (reconstructAllLiteralM L.entries L.indices L.counts p l_n l_b).time =
      2 ^ (l_n - l_b) + keys.length := by
  rw [reconstructAllLiteralM, reconstructBinsAuxM_time, L.counts_length, L.counts_sum]

/-- Literal Algorithm 5 always reconstructs an exact permutation of the input `p`-bit keys. -/
theorem reconstructAllLiteral_perm {p l_n l_b : ℕ} (hlb : l_b ≤ l_n) (hln : l_n ≤ p)
    {keys : List ℕ} (hkeys : ∀ k ∈ keys, k < 2 ^ p)
    (L : BinLayout p l_n l_b (encodeKeyLiteral p l_n l_b) keys) :
    (reconstructAllLiteral L.entries L.indices L.counts p l_n l_b).Perm keys := by
  unfold reconstructAllLiteral
  have h1 := reconstructBinsAux_perm_bins (decodeKeyLiteral p l_n l_b)
    (encodeKeyLiteral p l_n l_b) L.entries L.indices L.counts keys 0
    (fun k hk => decodeKeyLiteral_encodeKeyLiteral hlb hln (hkeys k hk))
    (by simpa using L.bin_entries_perm)
    (by simpa using L.bin_index_perm)
  have h1' : (reconstructBinsAux (decodeKeyLiteral p l_n l_b) L.entries L.indices 0 0
      L.counts).Perm
      ((List.range (2 ^ (l_n - l_b))).flatMap (fun b =>
        keys.filter (fun k => decide ((encodeKeyLiteral p l_n l_b k).1 = b)))) := by
    simpa only [L.counts_length, Nat.zero_add] using h1
  have h2 := flatMap_filter_range_perm (fun k => (encodeKeyLiteral p l_n l_b k).1)
    (2 ^ (l_n - l_b)) keys (fun k _ => encodeKeyLiteral_fst_lt p l_n l_b k)
  exact h1'.trans h2

/-- When `I` sorts entries within each bin, literal Algorithm 5 outputs keys sorted by the
bit-reversed tree-walk order `treeWalkKey`. -/
theorem reconstructAllLiteral_sorted_by_treeWalkKey {p l_n l_b : ℕ} (hlb : l_b ≤ l_n)
    (hln : l_n ≤ p) {keys : List ℕ} (hkeys : ∀ k ∈ keys, k < 2 ^ p)
    (L : BinLayout p l_n l_b (encodeKeyLiteral p l_n l_b) keys)
    (hsort : L.IsEntrySorted) :
    (reconstructAllLiteral L.entries L.indices L.counts p l_n l_b).Pairwise
      (fun x y => treeWalkKey p l_n l_b x ≤ treeWalkKey p l_n l_b y) := by
  have hentryLt : ∀ (b : ℕ) (hb : b < L.counts.length) (s : ℕ), s < L.counts[b]'hb →
      L.entries.getD ((L.counts.take b).sum + L.indices.getD ((L.counts.take b).sum + s) 0) 0 <
        2 ^ (l_b + (p - l_n)) := by
    intro b hb s hs
    have hmemI : L.indices.getD ((L.counts.take b).sum + s) 0 ∈ List.range (L.counts[b]'hb) :=
      (L.bin_index_perm b hb).subset (List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩)
    have hmemE :
        L.entries.getD ((L.counts.take b).sum + L.indices.getD ((L.counts.take b).sum + s) 0) 0 ∈
          (keys.filter (fun k => decide ((encodeKeyLiteral p l_n l_b k).1 = b))).map
            (fun k => (encodeKeyLiteral p l_n l_b k).2) :=
      (L.bin_entries_perm b hb).subset
        (List.mem_map.mpr ⟨L.indices.getD ((L.counts.take b).sum + s) 0, hmemI, rfl⟩)
    rw [List.mem_map] at hmemE
    rcases hmemE with ⟨k, hk, heq⟩
    rw [List.mem_filter] at hk
    rw [← heq]
    exact encodeKeyLiteral_snd_lt hln (hkeys k hk.1)
  unfold reconstructAllLiteral
  apply reconstructBinsAux_pairwise
  · intro b hb
    simp only [Nat.zero_add]
    have hbinE := hsort b hb
    have hb_lt : b < 2 ^ (l_n - l_b) := by rwa [← L.counts_length]
    rw [List.pairwise_map] at hbinE ⊢
    refine (List.pairwise_iff_getElem.mpr ?_)
    intro i j hi hj hij
    have hpair := List.pairwise_iff_getElem.mp hbinE i j hi hj hij
    simp only [List.getElem_range] at hpair ⊢
    have hi' : i < L.counts[b]'hb := by simpa using hi
    have hj' : j < L.counts[b]'hb := by simpa using hj
    have he₁ := hentryLt b hb i hi'
    have he₂ := hentryLt b hb j hj'
    rw [treeWalkKey_decodeKeyLiteral hlb hb_lt he₁,
      treeWalkKey_decodeKeyLiteral hlb hb_lt he₂,
      shiftLeft_or_eq_add_mul he₁, shiftLeft_or_eq_add_mul he₂]
    omega
  · intro b₁ b₂ hb₁ hb₂ hlt s₁ hs₁ s₂ hs₂
    simp only [Nat.zero_add]
    have hb₁_lt : b₁ < 2 ^ (l_n - l_b) := by rwa [← L.counts_length]
    have hb₂_lt : b₂ < 2 ^ (l_n - l_b) := by rwa [← L.counts_length]
    have he₁ := hentryLt b₁ hb₁ s₁ hs₁
    have he₂ := hentryLt b₂ hb₂ s₂ hs₂
    rw [treeWalkKey_decodeKeyLiteral hlb hb₁_lt he₁,
      treeWalkKey_decodeKeyLiteral hlb hb₂_lt he₂,
      shiftLeft_or_eq_add_mul he₁, shiftLeft_or_eq_add_mul he₂]
    have hsucc : b₁ + 1 ≤ b₂ := hlt
    have hmul : (b₁ + 1) * 2 ^ (l_b + (p - l_n)) ≤ b₂ * 2 ^ (l_b + (p - l_n)) :=
      Nat.mul_le_mul_right _ hsucc
    linarith

/-- Discrepancy counterexample for literal Algorithm 5 (`main.tex:348-365`):
because `decodeKeyLiteral` places `BitReverse(b, l_n - l_b)` in the low bits and
`trailing` in the high bits, iterating `b = 0, ..., n_bins - 1` yields bit-reversed
tree-walk order rather than ascending integer order:
1. At `(p, l_n, l_b) = (2, 2, 0)` on `[0, 1, 2, 3]`, literal Algorithm 5 outputs `[0, 2, 1, 3]`.
2. At `(p, l_n, l_b) = (4, 2, 1)` on `[4, 1]`, literal Algorithm 5 outputs `[4, 1]`. -/
theorem reconstructAllLiteral_not_sorted_counterexample :
    (∃ (L₁ : BinLayout 2 2 0 (encodeKeyLiteral 2 2 0) [0, 1, 2, 3]),
        L₁.IsEntrySorted ∧
        reconstructAllLiteral L₁.entries L₁.indices L₁.counts 2 2 0 = [0, 2, 1, 3] ∧
        ¬ (reconstructAllLiteral L₁.entries L₁.indices L₁.counts 2 2 0).Pairwise (· ≤ ·)) ∧
    (∃ (L₂ : BinLayout 4 2 1 (encodeKeyLiteral 4 2 1) [4, 1]),
        L₂.IsEntrySorted ∧
        reconstructAllLiteral L₂.entries L₂.indices L₂.counts 4 2 1 = [4, 1] ∧
        ¬ (reconstructAllLiteral L₂.entries L₂.indices L₂.counts 4 2 1).Pairwise (· ≤ ·)) := by
  let hL₁ : BinLayout 2 2 0 (encodeKeyLiteral 2 2 0) [0, 1, 2, 3] :=
    { entries := [0, 0, 0, 0]
      indices := [0, 0, 0, 0]
      counts := [1, 1, 1, 1]
      counts_length := by decide
      entries_length := by decide
      indices_length := by decide
      counts_sum := by decide
      bin_entries_perm := by
        intro b hb
        have hb' : b < 4 := by simpa using hb
        interval_cases b <;>
          (simp only [encodeKeyLiteral, bitReverse_eq, Cslib.BitString.lowBits,
            Cslib.BitString.binaryValue, List.getElem_cons_zero, List.getElem_cons_succ];
            decide)
      bin_index_perm := by
        intro b hb
        have hb' : b < 4 := by simpa using hb
        interval_cases b <;> simp }
  let hL₂ : BinLayout 4 2 1 (encodeKeyLiteral 4 2 1) [4, 1] :=
    { entries := [1, 0]
      indices := [0, 0]
      counts := [1, 1]
      counts_length := by decide
      entries_length := by decide
      indices_length := by decide
      counts_sum := by decide
      bin_entries_perm := by
        intro b hb
        have hb' : b < 2 := by simpa using hb
        interval_cases b <;>
          (simp only [encodeKeyLiteral, bitReverse_eq, Cslib.BitString.lowBits,
            Cslib.BitString.binaryValue, List.getElem_cons_zero, List.getElem_cons_succ];
            decide)
      bin_index_perm := by
        intro b hb
        have hb' : b < 2 := by simpa using hb
        interval_cases b <;> simp }
  have heq₁ : reconstructAllLiteral hL₁.entries hL₁.indices hL₁.counts 2 2 0 = [0, 2, 1, 3] := by
    simp only [hL₁, reconstructAllLiteral, reconstructBinsAux, decodeKeyLiteral, bitReverse_eq,
      Cslib.BitString.lowBits, Cslib.BitString.binaryValue]
    decide
  have heq₂ : reconstructAllLiteral hL₂.entries hL₂.indices hL₂.counts 4 2 1 = [4, 1] := by
    simp only [hL₂, reconstructAllLiteral, reconstructBinsAux, decodeKeyLiteral, bitReverse_eq,
      Cslib.BitString.lowBits, Cslib.BitString.binaryValue]
    decide
  refine ⟨⟨hL₁, ?_, heq₁, ?_⟩, ⟨hL₂, ?_, heq₂, ?_⟩⟩
  · intro b hb
    have hb' : b < 4 := by simpa [hL₁] using hb
    interval_cases b <;> simp [hL₁]
  · intro hpw
    rw [heq₁] at hpw
    simp at hpw
  · intro b hb
    have hb' : b < 2 := by simpa [hL₂] using hb
    interval_cases b <;> simp [hL₂]
  · intro hpw
    rw [heq₂] at hpw
    simp at hpw

/-! ### Main Theorems for Repaired MSB-First Algorithm 5 (`reconstructAllMSB`) -/

/-- Exact loop complexity of repaired MSB-first Algorithm 5 (`main.tex:369`):
`2 ^ (l_n - l_b)` outer-loop bin checks plus `n` inner-loop entry decodes. -/
theorem reconstructAllMSBM_time {p l_n l_b : ℕ} {keys : List ℕ}
    (L : BinLayout p l_n l_b (encodeKeyMSB p l_n l_b) keys) :
    (reconstructAllMSBM L.entries L.indices L.counts p l_n l_b).time =
      2 ^ (l_n - l_b) + keys.length := by
  rw [reconstructAllMSBM, reconstructBinsAuxM_time, L.counts_length, L.counts_sum]

/-- Repaired MSB-first Algorithm 5 always outputs a permutation of the input `p`-bit keys. -/
theorem reconstructAllMSB_perm {p l_n l_b : ℕ} (hlb : l_b ≤ l_n) (hln : l_n ≤ p)
    {keys : List ℕ} (hkeys : ∀ k ∈ keys, k < 2 ^ p)
    (L : BinLayout p l_n l_b (encodeKeyMSB p l_n l_b) keys) :
    (reconstructAllMSB L.entries L.indices L.counts p l_n l_b).Perm keys := by
  unfold reconstructAllMSB
  have h1 := reconstructBinsAux_perm_bins (decodeKeyMSB p l_n l_b)
    (encodeKeyMSB p l_n l_b) L.entries L.indices L.counts keys 0
    (fun k _ => decodeKeyMSB_encodeKeyMSB p l_n l_b k)
    (by simpa using L.bin_entries_perm)
    (by simpa using L.bin_index_perm)
  have h1' : (reconstructBinsAux (decodeKeyMSB p l_n l_b) L.entries L.indices 0 0
      L.counts).Perm
      ((List.range (2 ^ (l_n - l_b))).flatMap (fun b =>
        keys.filter (fun k => decide ((encodeKeyMSB p l_n l_b k).1 = b)))) := by
    simpa only [L.counts_length, Nat.zero_add] using h1
  have h2 := flatMap_filter_range_perm (fun k => (encodeKeyMSB p l_n l_b k).1)
    (2 ^ (l_n - l_b)) keys (fun k hk => encodeKeyMSB_fst_lt hlb hln (hkeys k hk))
  exact h1'.trans h2

/-- Headline sorting theorem for repaired MSB-first Algorithm 5:
when `I` sorts entries within each bin, `reconstructAllMSB` outputs keys in ascending
numeric order (`List.Pairwise (· ≤ ·)`). -/
theorem reconstructAllMSB_sorted {p l_n l_b : ℕ} {keys : List ℕ}
    (L : BinLayout p l_n l_b (encodeKeyMSB p l_n l_b) keys)
    (hsort : L.IsEntrySorted) :
    (reconstructAllMSB L.entries L.indices L.counts p l_n l_b).Pairwise (· ≤ ·) := by
  have hentryLt : ∀ (b : ℕ) (hb : b < L.counts.length) (s : ℕ), s < L.counts[b]'hb →
      L.entries.getD ((L.counts.take b).sum + L.indices.getD ((L.counts.take b).sum + s) 0) 0 <
        2 ^ (l_b + (p - l_n)) := by
    intro b hb s hs
    have hmemI : L.indices.getD ((L.counts.take b).sum + s) 0 ∈ List.range (L.counts[b]'hb) :=
      (L.bin_index_perm b hb).subset (List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩)
    have hmemE :
        L.entries.getD ((L.counts.take b).sum + L.indices.getD ((L.counts.take b).sum + s) 0) 0 ∈
          (keys.filter (fun k => decide ((encodeKeyMSB p l_n l_b k).1 = b))).map
            (fun k => (encodeKeyMSB p l_n l_b k).2) :=
      (L.bin_entries_perm b hb).subset
        (List.mem_map.mpr ⟨L.indices.getD ((L.counts.take b).sum + s) 0, hmemI, rfl⟩)
    rw [List.mem_map] at hmemE
    rcases hmemE with ⟨k, _, heq⟩
    rw [← heq]
    exact encodeKeyMSB_snd_lt p l_n l_b k
  unfold reconstructAllMSB
  apply reconstructBinsAux_pairwise
  · intro b hb
    simp only [Nat.zero_add]
    have hbinE := hsort b hb
    rw [List.pairwise_map] at hbinE ⊢
    refine (List.pairwise_iff_getElem.mpr ?_)
    intro i j hi hj hij
    have hpair := List.pairwise_iff_getElem.mp hbinE i j hi hj hij
    simp only [List.getElem_range] at hpair ⊢
    have hi' : i < L.counts[b]'hb := by simpa using hi
    have hj' : j < L.counts[b]'hb := by simpa using hj
    exact decodeKeyMSB_le_of_bin_le (hentryLt b hb i hi') (hentryLt b hb j hj')
      (Or.inr ⟨rfl, hpair⟩)
  · intro b₁ b₂ hb₁ hb₂ hlt s₁ hs₁ s₂ hs₂
    simp only [Nat.zero_add]
    exact decodeKeyMSB_le_of_bin_le (hentryLt b₁ hb₁ s₁ hs₁) (hentryLt b₂ hb₂ s₂ hs₂)
      (Or.inl hlt)

/-- Complete functional specification of repaired Algorithm 5:
`reconstructAllMSB` equals `keys.mergeSort (· ≤ ·)`. -/
theorem reconstructAllMSB_eq_mergeSort {p l_n l_b : ℕ} (hlb : l_b ≤ l_n) (hln : l_n ≤ p)
    {keys : List ℕ} (hkeys : ∀ k ∈ keys, k < 2 ^ p)
    (L : BinLayout p l_n l_b (encodeKeyMSB p l_n l_b) keys)
    (hsort : L.IsEntrySorted) :
    reconstructAllMSB L.entries L.indices L.counts p l_n l_b = keys.mergeSort (· ≤ ·) := by
  have h1 := reconstructAllMSB_sorted L hsort
  have h2 := List.pairwise_mergeSort' (· ≤ ·) keys
  have hperm := (reconstructAllMSB_perm hlb hln hkeys L).trans
    (List.mergeSort_perm keys (· ≤ ·)).symm
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ hle hge => le_antisymm hle hge) h1 h2 hperm

/-! ### Constructive End-to-End `FractalSortCPUA` Pipeline and Non-Vacuity Witness -/

private theorem getD_flatMap_range {m : ℕ} (f : ℕ → List ℕ) (b s : ℕ)
    (hb : b < m) (hs : s < (f b).length) :
    ((List.range m).flatMap f).getD (((List.range b).map (fun j => (f j).length)).sum + s) 0 =
      (f b)[s]'hs := by
  have hsplit : List.range m =
      List.range b ++ [b] ++ (List.range (m - b - 1)).map (fun j => b + 1 + j) := by
    apply List.ext_getElem
    · simp only [List.length_range, List.length_append, List.length_singleton, List.length_map]
      omega
    · intro i hi₁ hi₂
      simp only [List.length_range] at hi₁
      rw [List.getElem_range]
      by_cases h1 : i < b
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_range]
      · by_cases h2 : i = b
        · subst h2
          rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
          simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_range, List.length_singleton,
            List.getElem_map, List.getElem_range]
          omega
  rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  have hlen :
      ((List.range b).flatMap f).length = ((List.range b).map (fun j => (f j).length)).sum :=
    List.length_flatMap
  have hidx : ((List.range b).map (fun j => (f j).length)).sum + s <
      (((List.range b).flatMap f) ++ f b ++
        ((List.range (m - b - 1)).map (fun j => b + 1 + j)).flatMap f).length := by
    simp only [List.length_append, hlen]
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
  rw [List.getElem_append_left (by simp only [List.length_append, hlen]; omega)]
  rw [List.getElem_append_right (by omega)]
  simp [hlen]

private theorem take_map_range {n b : ℕ} (hb : b < n) (g : ℕ → ℕ) :
    ((List.range n).map g).take b = (List.range b).map g := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi₁ hi₂
    simp

/-- Constructive sorted `BinLayout` builder for any input list `keys` of `p`-bit keys under
MSB-first encoding (`encodeKeyMSB`): bins entries, sorts each bin, and populates identity
per-bin indices, unconditionally inhabiting `BinLayout` and `BinLayout.IsEntrySorted`. -/
def buildMSBBinLayout {p l_n l_b : ℕ} (hlb : l_b ≤ l_n) (hln : l_n ≤ p)
    (keys : List ℕ) (hkeys : ∀ k ∈ keys, k < 2 ^ p) :
    BinLayout p l_n l_b (encodeKeyMSB p l_n l_b) keys :=
  let nBins := 2 ^ (l_n - l_b)
  let binEntries : ℕ → List ℕ := fun b =>
    ((keys.filter (fun k => decide ((encodeKeyMSB p l_n l_b k).1 = b))).map
      (fun k => (encodeKeyMSB p l_n l_b k).2)).mergeSort (· ≤ ·)
  let binIndices : ℕ → List ℕ := fun b => List.range (binEntries b).length
  let C := (List.range nBins).map (fun b => (binEntries b).length)
  have hsum : C.sum = keys.length := by
    have hperm := flatMap_filter_range_perm (fun k => (encodeKeyMSB p l_n l_b k).1)
      nBins keys (fun k hk => encodeKeyMSB_fst_lt hlb hln (hkeys k hk))
    have hlen : ((List.range nBins).flatMap (fun b =>
        keys.filter (fun k => decide ((encodeKeyMSB p l_n l_b k).1 = b)))).length = keys.length :=
      hperm.length_eq
    rw [List.length_flatMap] at hlen
    have heq : C = (List.range nBins).map (fun b =>
        (keys.filter (fun k => decide ((encodeKeyMSB p l_n l_b k).1 = b))).length) := by
      apply List.map_congr_left
      intro b _
      simp [binEntries, List.length_mergeSort]
    rw [heq]
    exact hlen
  { entries := (List.range nBins).flatMap binEntries
    indices := (List.range nBins).flatMap binIndices
    counts := C
    counts_length := by simp [C, nBins]
    entries_length := by
      rw [List.length_flatMap]
      exact hsum
    indices_length := by
      rw [List.length_flatMap]
      have : (List.range nBins).map (fun b => (binIndices b).length) = C := by
        apply List.map_congr_left
        intro b _
        simp [binIndices]
      rw [this]
      exact hsum
    counts_sum := hsum
    bin_entries_perm := by
      intro b hb
      dsimp only
      have hb' : b < nBins := by simpa [C] using hb
      have hCb : C[b]'hb = (binEntries b).length := by simp [C]
      have htake : (C.take b).sum = ((List.range b).map (fun j => (binEntries j).length)).sum := by
        rw [take_map_range hb']
      have hslice :
          (List.range (C[b]'hb)).map (fun s =>
              ((List.range nBins).flatMap binEntries).getD ((C.take b).sum + s) 0) =
            binEntries b := by
        apply List.ext_getElem
        · simp [hCb]
        · intro s hs₁ hs₂
          rw [List.getElem_map, List.getElem_range, htake]
          exact getD_flatMap_range binEntries b s hb' hs₂
      rw [hslice]
      exact List.mergeSort_perm _ (fun a b : ℕ => decide (a ≤ b))
    bin_index_perm := by
      intro b hb
      dsimp only
      have hb' : b < nBins := by simpa [C] using hb
      have hCb : C[b]'hb = (binEntries b).length := by simp [C]
      have htake : (C.take b).sum = ((List.range b).map (fun j => (binIndices j).length)).sum := by
        rw [take_map_range hb']
        congr 1
        apply List.map_congr_left
        intro j _
        simp [binIndices]
      have hslice :
          (List.range (C[b]'hb)).map (fun s =>
              ((List.range nBins).flatMap binIndices).getD ((C.take b).sum + s) 0) =
            List.range (C[b]'hb) := by
        apply List.ext_getElem
        · simp
        · intro s hs₁ hs₂
          have hs' : s < (binIndices b).length := by
            simp only [List.length_map, List.length_range, hCb] at hs₁
            simpa [binIndices] using hs₁
          rw [List.getElem_map, List.getElem_range, htake,
            getD_flatMap_range binIndices b s hb' hs']
          simp [binIndices]
      rw [hslice] }

/-- `buildMSBBinLayout` unconditionally satisfies `BinLayout.IsEntrySorted`. -/
theorem buildMSBBinLayout_isEntrySorted {p l_n l_b : ℕ} (hlb : l_b ≤ l_n) (hln : l_n ≤ p)
    (keys : List ℕ) (hkeys : ∀ k ∈ keys, k < 2 ^ p) :
    (buildMSBBinLayout hlb hln keys hkeys).IsEntrySorted := by
  intro b hb
  dsimp only
  set L := buildMSBBinLayout hlb hln keys hkeys
  set nBins := 2 ^ (l_n - l_b)
  let binEntries : ℕ → List ℕ := fun j =>
    ((keys.filter (fun k => decide ((encodeKeyMSB p l_n l_b k).1 = j))).map
      (fun k => (encodeKeyMSB p l_n l_b k).2)).mergeSort (· ≤ ·)
  let binIndices : ℕ → List ℕ := fun j => List.range (binEntries j).length
  have hb' : b < nBins := by simpa [L, buildMSBBinLayout, nBins] using hb
  have hCb : L.counts[b]'hb = (binEntries b).length := by
    simp [L, buildMSBBinLayout, binEntries]
  have htakeE :
      (L.counts.take b).sum = ((List.range b).map (fun j => (binEntries j).length)).sum := by
    have ht : L.counts.take b = (List.range b).map (fun j => (binEntries j).length) := by
      exact take_map_range hb' (fun j => (binEntries j).length)
    rw [ht]
  have htakeI :
      (L.counts.take b).sum = ((List.range b).map (fun j => (binIndices j).length)).sum := by
    rw [htakeE]
    congr 1
    apply List.map_congr_left
    intro j _
    simp [binIndices]
  have hslice :
      (List.range (L.counts[b]'hb)).map (fun s =>
          L.entries.getD ((L.counts.take b).sum + L.indices.getD ((L.counts.take b).sum + s) 0) 0) =
        binEntries b := by
    apply List.ext_getElem
    · simp [hCb]
    · intro s hs₁ hs₂
      have hsI : s < (binIndices b).length := by simpa [binIndices] using hs₂
      rw [List.getElem_map, List.getElem_range]
      have hIval : L.indices.getD ((L.counts.take b).sum + s) 0 = s := by
        rw [htakeI]
        change ((List.range nBins).flatMap binIndices).getD
          (((List.range b).map (fun j => (binIndices j).length)).sum + s) 0 = s
        rw [getD_flatMap_range binIndices b s hb' hsI]
        simp [binIndices]
      rw [hIval, htakeE]
      exact getD_flatMap_range binEntries b s hb' hs₂
  change ((List.range (L.counts[b]'hb)).map (fun s =>
      L.entries.getD ((L.counts.take b).sum +
        L.indices.getD ((L.counts.take b).sum + s) 0) 0)).Pairwise (· ≤ ·)
  rw [hslice]
  exact List.pairwise_mergeSort' (· ≤ ·) _

/-- Complete end-to-end MSB-first `FractalSortCPUA` sorting pipeline. -/
def fractalSortCPUA (p l_n l_b : ℕ) (hlb : l_b ≤ l_n) (hln : l_n ≤ p)
    (keys : List ℕ) (hkeys : ∀ k ∈ keys, k < 2 ^ p) : List ℕ :=
  let L := buildMSBBinLayout hlb hln keys hkeys
  reconstructAllMSB L.entries L.indices L.counts p l_n l_b

/-- End-to-end `fractalSortCPUA` equals `keys.mergeSort (· ≤ ·)`. -/
theorem fractalSortCPUA_eq_mergeSort {p l_n l_b : ℕ} (hlb : l_b ≤ l_n) (hln : l_n ≤ p)
    (keys : List ℕ) (hkeys : ∀ k ∈ keys, k < 2 ^ p) :
    fractalSortCPUA p l_n l_b hlb hln keys hkeys = keys.mergeSort (· ≤ ·) :=
  reconstructAllMSB_eq_mergeSort hlb hln hkeys
    (buildMSBBinLayout hlb hln keys hkeys)
    (buildMSBBinLayout_isEntrySorted hlb hln keys hkeys)

/-- End-to-end `fractalSortCPUA` preserves the input multiset (`List.Perm`). -/
theorem fractalSortCPUA_perm {p l_n l_b : ℕ} (hlb : l_b ≤ l_n) (hln : l_n ≤ p)
    (keys : List ℕ) (hkeys : ∀ k ∈ keys, k < 2 ^ p) :
    (fractalSortCPUA p l_n l_b hlb hln keys hkeys).Perm keys := by
  rw [fractalSortCPUA_eq_mergeSort]
  exact List.mergeSort_perm keys (· ≤ ·)

/-- End-to-end `fractalSortCPUA` produces keys in ascending numeric order. -/
theorem fractalSortCPUA_sorted {p l_n l_b : ℕ} (hlb : l_b ≤ l_n) (hln : l_n ≤ p)
    (keys : List ℕ) (hkeys : ∀ k ∈ keys, k < 2 ^ p) :
    (fractalSortCPUA p l_n l_b hlb hln keys hkeys).Pairwise (· ≤ ·) := by
  rw [fractalSortCPUA_eq_mergeSort]
  exact List.pairwise_mergeSort' (· ≤ ·) keys

/-- Unconditional non-degenerate joint witness for `BinLayout`, `IsEntrySorted`,
and `reconstructAllMSB` at nontrivial parameters `(p, l_n, l_b) = (4, 2, 1)` on the
4-key input `[13, 2, 9, 5]`, producing `[2, 5, 9, 13]` in `6` loop operations. -/
theorem reconstructAllMSB_nondegenerate_witness :
    ∃ (L : BinLayout 4 2 1 (encodeKeyMSB 4 2 1) [13, 2, 9, 5]),
      L.IsEntrySorted ∧
      reconstructAllMSB L.entries L.indices L.counts 4 2 1 = [2, 5, 9, 13] ∧
      (reconstructAllMSBM L.entries L.indices L.counts 4 2 1).time = 6 := by
  have hkeys : ∀ k ∈ ([13, 2, 9, 5] : List ℕ), k < 2 ^ 4 := by decide
  refine ⟨buildMSBBinLayout (by decide : 1 ≤ 2) (by decide : 2 ≤ 4) [13, 2, 9, 5] hkeys,
    buildMSBBinLayout_isEntrySorted _ _ _ hkeys, ?_, ?_⟩
  · have h := fractalSortCPUA_eq_mergeSort (by decide : 1 ≤ 2) (by decide : 2 ≤ 4)
      [13, 2, 9, 5] hkeys
    unfold fractalSortCPUA at h
    rw [h]
    have hsort₁ : ([13, 2, 9, 5].mergeSort (· ≤ ·)).Pairwise (· ≤ ·) :=
      List.pairwise_mergeSort' (· ≤ ·) _
    have hsort₂ : ([2, 5, 9, 13] : List ℕ).Pairwise (· ≤ ·) := by decide
    have hperm : ([13, 2, 9, 5].mergeSort (· ≤ ·)).Perm [2, 5, 9, 13] := by
      have hp1 := List.mergeSort_perm [13, 2, 9, 5] (· ≤ ·)
      have hp2 : ([13, 2, 9, 5] : List ℕ).Perm [2, 5, 9, 13] := by decide
      exact hp1.trans hp2
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ hle hge => le_antisymm hle hge) hsort₁ hsort₂ hperm
  · exact reconstructAllMSBM_time _

end Papers.arxiv_2605_10390
