module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Sharif Curi Martínez, Rodrigo
   Ramele, "Renting the Cracking Machine with a Cost-and-Time Analysis of Exhaustive DES-56 Key
   Search in the Cloud", arXiv:2607.23443, https://arxiv.org/abs/2607.23443. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff
public import CslibFrontier.Foundations.Data.BitString.BitVec
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# FIPS PUB 46 Data Encryption Standard (DES) and Parity-Bit Invariance

This module formalizes the full 64-bit, 16-round Data Encryption Standard (DES) referenced in
Section 2.1 (`main.tex:109-115`), Section 3.4 (`main.tex:315-317`), and Section 4.3
(`main.tex:464-472`) of Curi Martínez and Ramele (`arXiv:2607.23443`).

## Main definitions

* `Papers.arxiv_2607_23443.bitSelect`: MSB-0-indexed bit selection / permutation operator on
  `BitVec`.
* `Papers.arxiv_2607_23443.ip`, `Papers.arxiv_2607_23443.ipInv`,
  `Papers.arxiv_2607_23443.expandE`, `Papers.arxiv_2607_23443.permP`,
  `Papers.arxiv_2607_23443.pc1`, `Papers.arxiv_2607_23443.pc2`,
  `Papers.arxiv_2607_23443.sboxLayer`: the standard FIPS PUB 46 bit tables and S-boxes.
* `Papers.arxiv_2607_23443.keySchedule`: the 16-round DES subkey schedule.
* `Papers.arxiv_2607_23443.desCipher`, `Papers.arxiv_2607_23443.desEncrypt`,
  `Papers.arxiv_2607_23443.desDecrypt`: DES as a permutation `Equiv.Perm (BitVec 64)` bridged to
  `Cslib.Crypto.LubyRackoff.feistelNetwork`.
* `Papers.arxiv_2607_23443.canonicalKey`, `Papers.arxiv_2607_23443.stripParity`,
  `Papers.arxiv_2607_23443.parityEquiv`: the 56-bit effective keyspace and 8-bit parity
  decomposition.

## Main results

* `Papers.arxiv_2607_23443.desCipher_symm_apply`: DES decryption equals encryption with the 16
  subkeys in reverse order (via
  `Cslib.Crypto.LubyRackoff.prodComm_trans_feistelNetwork_reverse_trans_prodComm`).
* `Papers.arxiv_2607_23443.desDecrypt_desEncrypt`,
  `Papers.arxiv_2607_23443.desEncrypt_desDecrypt`: exact block-cipher invertibility.
* `Papers.arxiv_2607_23443.desEncrypt_parity_invariant`,
  `Papers.arxiv_2607_23443.desEncrypt_canonicalKey_stripParity`,
  `Papers.arxiv_2607_23443.card_parityEquivClass`: parity-bit invariance and exact 256-to-1
  reduction from `2^64` keys to `2^56` canonical keys.
* `Papers.arxiv_2607_23443.fips46_test_vector_encrypt`,
  `Papers.arxiv_2607_23443.fips46_test_vector_decrypt`: kernel verification of the official
  FIPS-46 test vector cited in Section 3.4 (`main.tex:315-317`).
-/

public section

namespace Papers.arxiv_2607_23443

open Cslib.BitString
open Cslib.Crypto.LubyRackoff

/-! ### MSB-0 bit vector construction and bit selection operator -/

/-- Tail-recursive helper building the unsigned integer of an `m`-bit word from MSB to LSB. -/
@[expose] def ofMsbFnAux {m : ℕ} (f : Fin m → Bool) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc =>
    let idx := m - 1 - k
    let bit := if h : idx < m then if f ⟨idx, h⟩ then 1 else 0 else 0
    ofMsbFnAux f k ((acc <<< 1) ||| bit)

private theorem testBit_ofMsbFnAux {m : ℕ} (f : Fin m → Bool) :
    ∀ k (_ : k ≤ m) (acc j : ℕ),
      (ofMsbFnAux f k acc).testBit j =
        if h : j < k then f ⟨m - 1 - j, by omega⟩ else acc.testBit (j - k)
  | 0, _, acc, j => by simp [ofMsbFnAux]
  | k + 1, hk, acc, j => by
    simp only [ofMsbFnAux]
    rw [testBit_ofMsbFnAux f k (by omega)]
    by_cases hjk : j < k
    · have hjk1 : j < k + 1 := by omega
      simp [hjk, hjk1]
    · by_cases hjeq : j = k
      · subst hjeq
        have hlt : j < j + 1 := by omega
        have hidx : m - 1 - j < m := by omega
        simp only [Nat.lt_irrefl, ↓reduceDIte, hlt, Nat.sub_self, Nat.testBit_or,
          Nat.testBit_shiftLeft, hidx]
        cases f ⟨m - 1 - j, hidx⟩ <;> simp
      · have hgt : ¬ (j < k + 1) := by omega
        have hpos : 1 ≤ j - k := by omega
        have hsub : j - k - 1 = j - (k + 1) := by omega
        have hidx : m - 1 - k < m := by omega
        simp only [hjk, hgt, ↓reduceDIte, Nat.testBit_or, Nat.testBit_shiftLeft, hidx]
        have h1 : decide (1 ≤ j - k) = true := by simp [hpos]
        have h2 : (if f ⟨m - 1 - k, hidx⟩ = true then 1 else 0).testBit (j - k) = false := by
          cases f ⟨m - 1 - k, hidx⟩
          · simp
          · simp only [↓reduceIte]
            have hne : j - k ≠ 0 := by omega
            cases hd : j - k with
            | zero => exact absurd hd hne
            | succ n => simp [Nat.testBit_succ]
        simp [h1, h2, hsub]

/-- Build an `m`-bit `BitVec` from its MSB-0 bit function `f : Fin m → Bool`. -/
@[expose] def ofMsbFn {m : ℕ} (f : Fin m → Bool) : BitVec m :=
  BitVec.ofNat m (ofMsbFnAux f m 0)

@[simp]
theorem getMsbD_ofMsbFn {m : ℕ} (f : Fin m → Bool) (i : ℕ) :
    (ofMsbFn f).getMsbD i = if h : i < m then f ⟨i, h⟩ else false := by
  by_cases hi : i < m
  · rw [ofMsbFn, BitVec.getMsbD_eq_getLsbD]
    simp only [hi, decide_true, Bool.true_and, ↓reduceDIte, BitVec.getLsbD_ofNat]
    have hlt : m - 1 - i < m := by omega
    rw [testBit_ofMsbFnAux f m (le_refl m) 0 (m - 1 - i)]
    simp only [hlt, decide_true, Bool.true_and, ↓reduceDIte]
    congr 1
    ext
    dsimp only
    omega
  · rw [BitVec.getMsbD_eq_getLsbD]
    simp [hi]

/-- Extract `m` bits from an `n`-bit word `x` according to an MSB-0-indexed table `table`.
Bit `i` (counted from MSB = `0`) of `bitSelect table x` is bit `table i` of `x`. -/
@[expose] def bitSelect {m n : ℕ} (table : Fin m → Fin n) (x : BitVec n) : BitVec m :=
  ofMsbFn fun i => x.getMsbD (table i).val

@[simp]
theorem getMsbD_bitSelect {m n : ℕ} (table : Fin m → Fin n) (x : BitVec n) (i : ℕ) :
    (bitSelect table x).getMsbD i =
      if h : i < m then x.getMsbD (table ⟨i, h⟩).val else false := by
  simp [bitSelect]

theorem getMsbD_bitSelect_of_lt {m n : ℕ} (table : Fin m → Fin n) (x : BitVec n)
    {i : ℕ} (hi : i < m) :
    (bitSelect table x).getMsbD i = x.getMsbD (table ⟨i, hi⟩).val := by
  simp [bitSelect, hi]

theorem bitSelect_comp {k m n : ℕ} (t₁ : Fin k → Fin m) (t₂ : Fin m → Fin n) (x : BitVec n) :
    bitSelect t₁ (bitSelect t₂ x) = bitSelect (t₂ ∘ t₁) x := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  simp [bitSelect, hi]

theorem bitSelect_id {n : ℕ} (x : BitVec n) : bitSelect id x = x := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  simp [bitSelect, hi]

theorem bitSelect_xor {m n : ℕ} (table : Fin m → Fin n) (a b : BitVec n) :
    bitSelect table (a ^^^ b) = bitSelect table a ^^^ bitSelect table b := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  simp [bitSelect, hi]

theorem bitSelect_or {m n : ℕ} (table : Fin m → Fin n) (a b : BitVec n) :
    bitSelect table (a ||| b) = bitSelect table a ||| bitSelect table b := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  simp [bitSelect, hi]

theorem bitSelect_and {m n : ℕ} (table : Fin m → Fin n) (a b : BitVec n) :
    bitSelect table (a &&& b) = bitSelect table a &&& bitSelect table b := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  simp [bitSelect, hi]

theorem bitSelect_zero {m n : ℕ} (table : Fin m → Fin n) :
    bitSelect table (0#n) = 0#m := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  simp [bitSelect, hi]

/-! ### Standard FIPS PUB 46 tables (converted from 1-indexed MSB to 0-indexed `Fin`) -/

/-- Convert a 1-indexed FIPS-46 table list into a 0-indexed `Fin m → Fin n` lookup function. -/
@[expose] def tableOf1 {m n : ℕ} (l : List ℕ) (hlen : l.length = m := by decide)
    (hbnd : ∀ x ∈ l, 1 ≤ x ∧ x ≤ n := by decide) : Fin m → Fin n :=
  fun i =>
    let x := l.get ⟨i.val, by omega⟩
    have hx : x ∈ l := List.get_mem l ⟨i.val, by omega⟩
    ⟨x - 1, by have := hbnd x hx; omega⟩

/-- FIPS-46 Initial Permutation `IP` table (0-indexed MSB). -/
@[expose] def ipTable : Fin 64 → Fin 64 :=
  tableOf1
    [58, 50, 42, 34, 26, 18, 10,  2, 60, 52, 44, 36, 28, 20, 12,  4,
     62, 54, 46, 38, 30, 22, 14,  6, 64, 56, 48, 40, 32, 24, 16,  8,
     57, 49, 41, 33, 25, 17,  9,  1, 59, 51, 43, 35, 27, 19, 11,  3,
     61, 53, 45, 37, 29, 21, 13,  5, 63, 55, 47, 39, 31, 23, 15,  7]

/-- FIPS-46 Final Permutation `IP⁻¹` table (0-indexed MSB). -/
@[expose] def ipInvTable : Fin 64 → Fin 64 :=
  tableOf1
    [40,  8, 48, 16, 56, 24, 64, 32, 39,  7, 47, 15, 55, 23, 63, 31,
     38,  6, 46, 14, 54, 22, 62, 30, 37,  5, 45, 13, 53, 21, 61, 29,
     36,  4, 44, 12, 52, 20, 60, 28, 35,  3, 43, 11, 51, 19, 59, 27,
     34,  2, 42, 10, 50, 18, 58, 26, 33,  1, 41,  9, 49, 17, 57, 25]

/-- FIPS-46 Expansion `E` table (`32 → 48` bits, 0-indexed MSB). -/
@[expose] def expTable : Fin 48 → Fin 32 :=
  tableOf1
    [32,  1,  2,  3,  4,  5,  4,  5,  6,  7,  8,  9,
      8,  9, 10, 11, 12, 13, 12, 13, 14, 15, 16, 17,
     16, 17, 18, 19, 20, 21, 20, 21, 22, 23, 24, 25,
     24, 25, 26, 27, 28, 29, 28, 29, 30, 31, 32,  1]

/-- FIPS-46 Permutation `P` table (`32 → 32` bits, 0-indexed MSB). -/
@[expose] def pTable : Fin 32 → Fin 32 :=
  tableOf1
    [16,  7, 20, 21, 29, 12, 28, 17,  1, 15, 23, 26,  5, 18, 31, 10,
      2,  8, 24, 14, 32, 27,  3,  9, 19, 13, 30,  6, 22, 11,  4, 25]

/-- FIPS-46 Permuted Choice 1 (`PC-1`, `64 → 56` bits, skipping the 8 parity bits). -/
@[expose] def pc1Table : Fin 56 → Fin 64 :=
  tableOf1
    [57, 49, 41, 33, 25, 17,  9,  1, 58, 50, 42, 34, 26, 18,
     10,  2, 59, 51, 43, 35, 27, 19, 11,  3, 60, 52, 44, 36,
     63, 55, 47, 39, 31, 23, 15,  7, 62, 54, 46, 38, 30, 22,
     14,  6, 61, 53, 45, 37, 29, 21, 13,  5, 28, 20, 12,  4]

/-- FIPS-46 Permuted Choice 2 (`PC-2`, `56 → 48` bits). -/
@[expose] def pc2Table : Fin 48 → Fin 56 :=
  tableOf1
    [14, 17, 11, 24,  1,  5,  3, 28, 15,  6, 21, 10,
     23, 19, 12,  4, 26,  8, 16,  7, 27, 20, 13,  2,
     41, 52, 31, 37, 47, 55, 30, 40, 51, 45, 33, 48,
     44, 49, 39, 56, 34, 53, 46, 42, 50, 36, 29, 32]

/-- FIPS-46 key-schedule left-circular shift counts across the 16 rounds. -/
@[expose] def keyShifts : List ℕ :=
  [1, 1, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 1]

/-- The 8 official FIPS PUB 46 S-box tables (`8 × 64` 4-bit entries). -/
@[expose] def sboxData : List (List ℕ) :=
  [ [14,  4, 13,  1,  2, 15, 11,  8,  3, 10,  6, 12,  5,  9,  0,  7,
      0, 15,  7,  4, 14,  2, 13,  1, 10,  6, 12, 11,  9,  5,  3,  8,
      4,  1, 14,  8, 13,  6,  2, 11, 15, 12,  9,  7,  3, 10,  5,  0,
     15, 12,  8,  2,  4,  9,  1,  7,  5, 11,  3, 14, 10,  0,  6, 13],
    [15,  1,  8, 14,  6, 11,  3,  4,  9,  7,  2, 13, 12,  0,  5, 10,
      3, 13,  4,  7, 15,  2,  8, 14, 12,  0,  1, 10,  6,  9, 11,  5,
      0, 14,  7, 11, 10,  4, 13,  1,  5,  8, 12,  6,  9,  3,  2, 15,
     13,  8, 10,  1,  3, 15,  4,  2, 11,  6,  7, 12,  0,  5, 14,  9],
    [10,  0,  9, 14,  6,  3, 15,  5,  1, 13, 12,  7, 11,  4,  2,  8,
     13,  7,  0,  9,  3,  4,  6, 10,  2,  8,  5, 14, 12, 11, 15,  1,
     13,  6,  4,  9,  8, 15,  3,  0, 11,  1,  2, 12,  5, 10, 14,  7,
      1, 10, 13,  0,  6,  9,  8,  7,  4, 15, 14,  3, 11,  5,  2, 12],
    [ 7, 13, 14,  3,  0,  6,  9, 10,  1,  2,  8,  5, 11, 12,  4, 15,
     13,  8, 11,  5,  6, 15,  0,  3,  4,  7,  2, 12,  1, 10, 14,  9,
     10,  6,  9,  0, 12, 11,  7, 13, 15,  1,  3, 14,  5,  2,  8,  4,
      3, 15,  0,  6, 10,  1, 13,  8,  9,  4,  5, 11, 12,  7,  2, 14],
    [ 2, 12,  4,  1,  7, 10, 11,  6,  8,  5,  3, 15, 13,  0, 14,  9,
     14, 11,  2, 12,  4,  7, 13,  1,  5,  0, 15, 10,  3,  9,  8,  6,
      4,  2,  1, 11, 10, 13,  7,  8, 15,  9, 12,  5,  6,  3,  0, 14,
     11,  8, 12,  7,  1, 14,  2, 13,  6, 15,  0,  9, 10,  4,  5,  3],
    [12,  1, 10, 15,  9,  2,  6,  8,  0, 13,  3,  4, 14,  7,  5, 11,
     10, 15,  4,  2,  7, 12,  9,  5,  6,  1, 13, 14,  0, 11,  3,  8,
      9, 14, 15,  5,  2,  8, 12,  3,  7,  0,  4, 10,  1, 13, 11,  6,
      4,  3,  2, 12,  9,  5, 15, 10, 11, 14,  1,  7,  6,  0,  8, 13],
    [ 4, 11,  2, 14, 15,  0,  8, 13,  3, 12,  9,  7,  5, 10,  6,  1,
     13,  0, 11,  7,  4,  9,  1, 10, 14,  3,  5, 12,  2, 15,  8,  6,
      1,  4, 11, 13, 12,  3,  7, 14, 10, 15,  6,  8,  0,  5,  9,  2,
      6, 11, 13,  8,  1,  4, 10,  7,  9,  5,  0, 15, 14,  2,  3, 12],
    [13,  2,  8,  4,  6, 15, 11,  1, 10,  9,  3, 14,  5,  0, 12,  7,
      1, 15, 13,  8, 10,  3,  7,  4, 12,  5,  6, 11,  0, 14,  9,  2,
      7, 11,  4,  1,  9, 12, 14,  2,  0,  6, 10, 13, 15,  3,  5,  8,
      2,  1, 14,  7,  4, 10,  8, 13, 15, 12,  9,  0,  3,  5,  6, 11] ]

/-- Look up the 4-bit FIPS-46 S-box output for box `s : Fin 8` on 6-bit input `b : BitVec 6`.
Outer bits `(b_0, b_5)` select the row (`0..3`) and middle 4 bits `(b_1..b_4)` select the column
(`0..15`). -/
@[expose] def sboxLookup (s : Fin 8) (b : BitVec 6) : BitVec 4 :=
  let row := (if b.getMsbD 0 then 2 else 0) + (if b.getMsbD 5 then 1 else 0)
  let col := (b.toNat >>> 1) % 16
  let box := sboxData.getD s.val []
  BitVec.ofNat 4 (box.getD (16 * row + col) 0)

/-! ### DES bit-permutation operators and table invariants -/

/-- DES Initial Permutation `IP`. -/
@[expose] def ip (x : BitVec 64) : BitVec 64 := bitSelect ipTable x

/-- DES Final Permutation `IP⁻¹`. -/
@[expose] def ipInv (x : BitVec 64) : BitVec 64 := bitSelect ipInvTable x

/-- DES Expansion `E : BitVec 32 → BitVec 48`. -/
@[expose] def expandE (r : BitVec 32) : BitVec 48 := bitSelect expTable r

/-- DES round Permutation `P : BitVec 32 → BitVec 32`. -/
@[expose] def permP (x : BitVec 32) : BitVec 32 := bitSelect pTable x

/-- DES Permuted Choice 1 `PC-1 : BitVec 64 → BitVec 56`. -/
@[expose] def pc1 (k : BitVec 64) : BitVec 56 := bitSelect pc1Table k

/-- DES Permuted Choice 2 `PC-2 : BitVec 56 → BitVec 48`. -/
@[expose] def pc2 (cd : BitVec 56) : BitVec 48 := bitSelect pc2Table cd

theorem getMsbD_ip (x : BitVec 64) {i : ℕ} (hi : i < 64) :
    (ip x).getMsbD i = x.getMsbD (ipTable ⟨i, hi⟩).val :=
  getMsbD_bitSelect_of_lt ipTable x hi

theorem getMsbD_ipInv (x : BitVec 64) {i : ℕ} (hi : i < 64) :
    (ipInv x).getMsbD i = x.getMsbD (ipInvTable ⟨i, hi⟩).val :=
  getMsbD_bitSelect_of_lt ipInvTable x hi

theorem getMsbD_expandE (r : BitVec 32) {i : ℕ} (hi : i < 48) :
    (expandE r).getMsbD i = r.getMsbD (expTable ⟨i, hi⟩).val :=
  getMsbD_bitSelect_of_lt expTable r hi

theorem getMsbD_pc1 (k : BitVec 64) {i : ℕ} (hi : i < 56) :
    (pc1 k).getMsbD i = k.getMsbD (pc1Table ⟨i, hi⟩).val :=
  getMsbD_bitSelect_of_lt pc1Table k hi

theorem getMsbD_pc2 (cd : BitVec 56) {i : ℕ} (hi : i < 48) :
    (pc2 cd).getMsbD i = cd.getMsbD (pc2Table ⟨i, hi⟩).val :=
  getMsbD_bitSelect_of_lt pc2Table cd hi

/-- Permutation `P` is linear over XOR: `P(A ⊕ B) = P(A) ⊕ P(B)` (`main.tex:261`). -/
theorem permP_xor (a b : BitVec 32) : permP (a ^^^ b) = permP a ^^^ permP b :=
  bitSelect_xor pTable a b

/-- Permutation `P` distributes over bitwise OR. -/
theorem permP_or (a b : BitVec 32) : permP (a ||| b) = permP a ||| permP b :=
  bitSelect_or pTable a b

/-- Permutation `P` distributes over bitwise AND. -/
theorem permP_and (a b : BitVec 32) : permP (a &&& b) = permP a &&& permP b :=
  bitSelect_and pTable a b

/-- Permutation `P` maps `0` to `0`. -/
theorem permP_zero : permP 0#32 = 0#32 :=
  bitSelect_zero pTable

theorem ipTable_comp_ipInvTable : ∀ i : Fin 64, ipTable (ipInvTable i) = i := by
  decide

theorem ipInvTable_comp_ipTable : ∀ i : Fin 64, ipInvTable (ipTable i) = i := by
  decide

private def pInvTable : Fin 32 → Fin 32 :=
  tableOf1
    [ 9, 17, 23, 31, 13, 28,  2, 18, 24, 16, 30,  6, 26, 20, 10,  1,
      8, 14, 25,  3,  4, 29, 11, 19, 32, 12, 22,  7,  5, 27, 15, 21]

private def pc1LeftInv : Fin 64 → Fin 56 :=
  tableOf1
    [ 8, 16, 24, 56, 52, 44, 36,  1,  7, 15, 23, 55, 51, 43, 35,  1,
      6, 14, 22, 54, 50, 42, 34,  1,  5, 13, 21, 53, 49, 41, 33,  1,
      4, 12, 20, 28, 48, 40, 32,  1,  3, 11, 19, 27, 47, 39, 31,  1,
      2, 10, 18, 26, 46, 38, 30,  1,  1,  9, 17, 25, 45, 37, 29,  1]

private def pc2LeftInv : Fin 56 → Fin 48 :=
  tableOf1
    [ 5, 24,  7, 16,  6, 10, 20, 18,  1, 12,  3, 15, 23,  1,  9, 19,
      2,  1, 14, 22, 11,  1, 13,  4,  1, 17, 21,  8, 47, 31, 27, 48,
     35, 41,  1, 46, 28,  1, 39, 32, 25, 44,  1, 37, 34, 43, 29, 36,
     38, 45, 33, 26, 42,  1, 30, 40]

theorem pTable_bijective : Function.Bijective pTable := by
  have hl : Function.LeftInverse pInvTable pTable := by decide
  have hr : Function.RightInverse pInvTable pTable := by decide
  exact ⟨hl.injective, hr.surjective⟩

theorem pc1Table_avoids_parity : ∀ i : Fin 56, (pc1Table i).val % 8 ≠ 7 := by
  decide

theorem pc1Table_injective : Function.Injective pc1Table :=
  Function.LeftInverse.injective (g := pc1LeftInv) (by decide)

theorem pc2Table_injective : Function.Injective pc2Table :=
  Function.LeftInverse.injective (g := pc2LeftInv) (by decide)

theorem keyShifts_length : keyShifts.length = 16 := by rfl

theorem keyShifts_sum : keyShifts.sum = 28 := by rfl

@[simp]
theorem ipInv_ip (x : BitVec 64) : ipInv (ip x) = x := by
  rw [ipInv, ip, bitSelect_comp]
  have h : ipTable ∘ ipInvTable = id := funext ipTable_comp_ipInvTable
  rw [h, bitSelect_id]

@[simp]
theorem ip_ipInv (x : BitVec 64) : ip (ipInv x) = x := by
  rw [ip, ipInv, bitSelect_comp]
  have h : ipInvTable ∘ ipTable = id := funext ipInvTable_comp_ipTable
  rw [h, bitSelect_id]

/-- DES Initial Permutation as an explicit equivalence `Equiv.Perm (BitVec 64)`. -/
def ipEquiv : Equiv.Perm (BitVec 64) where
  toFun := ip
  invFun := ipInv
  left_inv := ipInv_ip
  right_inv := ip_ipInv

@[simp]
theorem ipEquiv_apply (x : BitVec 64) : ipEquiv x = ip x := by rfl

@[simp]
theorem ipEquiv_symm_apply (x : BitVec 64) : ipEquiv.symm x = ipInv x := by rfl

/-! ### S-box layer, Feistel round function, and 16-round key schedule -/

/-- Extract the `s`-th 6-bit slice (MSB-0) from a 48-bit word. -/
@[expose] def extract6 (s : Fin 8) (x : BitVec 48) : BitVec 6 :=
  (x >>> (42 - 6 * s.val)).setWidth 6

theorem getMsbD_extract6 (s : Fin 8) (x : BitVec 48) {j : ℕ} (hj : j < 6) :
    (extract6 s x).getMsbD j = x.getMsbD (6 * s.val + j) := by
  rw [extract6, BitVec.getMsbD_eq_getLsbD, BitVec.getMsbD_eq_getLsbD]
  have hlt1 : 5 - j < 6 := by omega
  have hlt2 : 6 * s.val + j < 48 := by omega
  simp only [hj, hlt2, decide_true, Bool.true_and, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, hlt1]
  congr 1
  omega

/-- Place a 4-bit S-box output into its 4-bit nibble slot `s : Fin 8` (MSB-0) inside a 32-bit
word. -/
@[expose] def placeNibble (s : Fin 8) (v : BitVec 4) : BitVec 32 :=
  (v.setWidth 32) <<< (28 - 4 * s.val)

theorem getMsbD_placeNibble (s : Fin 8) (v : BitVec 4) {i : ℕ} (hi : i < 32) :
    (placeNibble s v).getMsbD i =
      if i / 4 = s.val then v.getMsbD (i % 4) else false := by
  rw [placeNibble, BitVec.getMsbD_eq_getLsbD]
  simp only [hi, decide_true, Bool.true_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases hdiv : i / 4 = s.val
  · simp only [hdiv, ↓reduceIte]
    have hlt32 : 31 - i < 32 := by omega
    have hnot : ¬ (31 - i < 28 - 4 * s.val) := by omega
    have hlt32' : 31 - i - (28 - 4 * s.val) < 32 := by omega
    have hmod : i % 4 < 4 := Nat.mod_lt i (by omega)
    simp only [hlt32, hnot, hlt32', decide_true, decide_false, Bool.not_false, Bool.true_and,
      BitVec.getMsbD_eq_getLsbD, hmod]
    congr 1
    omega
  · simp only [hdiv, ↓reduceIte]
    by_cases hlt : 31 - i < 28 - 4 * s.val
    · simp [hlt]
    · have hge4 : 4 ≤ 31 - i - (28 - 4 * s.val) := by omega
      simp only [hlt, decide_false, Bool.not_false]
      have hfalse : v.getLsbD (31 - i - (28 - 4 * s.val)) = false :=
        BitVec.getLsbD_of_ge v _ hge4
      simp [hfalse]

/-- Apply all 8 FIPS-46 S-boxes in parallel (`48 → 32` bits). -/
@[expose] def sboxLayer (x : BitVec 48) : BitVec 32 :=
  placeNibble 0 (sboxLookup 0 (extract6 0 x)) |||
  placeNibble 1 (sboxLookup 1 (extract6 1 x)) |||
  placeNibble 2 (sboxLookup 2 (extract6 2 x)) |||
  placeNibble 3 (sboxLookup 3 (extract6 3 x)) |||
  placeNibble 4 (sboxLookup 4 (extract6 4 x)) |||
  placeNibble 5 (sboxLookup 5 (extract6 5 x)) |||
  placeNibble 6 (sboxLookup 6 (extract6 6 x)) |||
  placeNibble 7 (sboxLookup 7 (extract6 7 x))

theorem getMsbD_sboxLayer (x : BitVec 48) {i : ℕ} (hi : i < 32) :
    (sboxLayer x).getMsbD i =
      (sboxLookup ⟨i / 4, by omega⟩ (extract6 ⟨i / 4, by omega⟩ x)).getMsbD (i % 4) := by
  simp only [sboxLayer, BitVec.getMsbD_or, getMsbD_placeNibble _ _ hi]
  have hcases : i / 4 = 0 ∨ i / 4 = 1 ∨ i / 4 = 2 ∨ i / 4 = 3 ∨
      i / 4 = 4 ∨ i / 4 = 5 ∨ i / 4 = 6 ∨ i / 4 = 7 := by omega
  rcases hcases with h | h | h | h | h | h | h | h <;> simp [h]

/-- The DES Feistel round function `f(R, K_i) = P(S(E(R) ⊕ K_i))` (`main.tex:111-113`). -/
@[expose] def desRoundFn (subkey : BitVec 48) (r : BitVec 32) : BitVec 32 :=
  permP (sboxLayer (expandE r ^^^ subkey))

theorem desRoundFn_eq_or_permP_nibble (subkey : BitVec 48) (r : BitVec 32) :
    desRoundFn subkey r =
      permP (placeNibble 0 (sboxLookup 0 (extract6 0 (expandE r ^^^ subkey)))) |||
      permP (placeNibble 1 (sboxLookup 1 (extract6 1 (expandE r ^^^ subkey)))) |||
      permP (placeNibble 2 (sboxLookup 2 (extract6 2 (expandE r ^^^ subkey)))) |||
      permP (placeNibble 3 (sboxLookup 3 (extract6 3 (expandE r ^^^ subkey)))) |||
      permP (placeNibble 4 (sboxLookup 4 (extract6 4 (expandE r ^^^ subkey)))) |||
      permP (placeNibble 5 (sboxLookup 5 (extract6 5 (expandE r ^^^ subkey)))) |||
      permP (placeNibble 6 (sboxLookup 6 (extract6 6 (expandE r ^^^ subkey)))) |||
      permP (placeNibble 7 (sboxLookup 7 (extract6 7 (expandE r ^^^ subkey)))) := by
  simp only [desRoundFn, sboxLayer, permP_or]

/-- Recursive step of the FIPS-46 DES key schedule. -/
@[expose] def keyScheduleGo (shifts : List ℕ) (c d : BitVec 28) : List (BitVec 48) :=
  match shifts with
  | [] => []
  | s :: rest =>
    let c' := c.rotateLeft s
    let d' := d.rotateLeft s
    pc2 (c' ++ d') :: keyScheduleGo rest c' d'

@[simp]
theorem keyScheduleGo_nil (c d : BitVec 28) : keyScheduleGo [] c d = [] := by rfl

@[simp]
theorem keyScheduleGo_cons (s : ℕ) (rest : List ℕ) (c d : BitVec 28) :
    keyScheduleGo (s :: rest) c d =
      pc2 (c.rotateLeft s ++ d.rotateLeft s) ::
        keyScheduleGo rest (c.rotateLeft s) (d.rotateLeft s) := by rfl

/-- Generate the 16 48-bit DES round subkeys from a 64-bit key `k` (`main.tex:113-114`). -/
@[expose] def keySchedule (k : BitVec 64) : List (BitVec 48) :=
  let k56 := pc1 k
  keyScheduleGo keyShifts ((k56 >>> 28).setWidth 28) (k56.setWidth 28)

theorem keySchedule_eq_go (k : BitVec 64) :
    keySchedule k =
      keyScheduleGo keyShifts (((pc1 k) >>> 28).setWidth 28) ((pc1 k).setWidth 28) := by rfl

theorem keySchedule_length (k : BitVec 64) : (keySchedule k).length = 16 := by rfl

/-! ### Splitting a 64-bit block and bridging to `Cslib.Crypto.LubyRackoff` -/

/-- Split a 64-bit word into its upper (left) and lower (right) 32-bit halves. -/
@[expose] def split64 (x : BitVec 64) : BitVec 32 × BitVec 32 :=
  ((x >>> 32).setWidth 32, x.setWidth 32)

/-- Join upper (left) and lower (right) 32-bit halves into a 64-bit word. -/
@[expose] def join64 (p : BitVec 32 × BitVec 32) : BitVec 64 :=
  p.1 ++ p.2

theorem join64_split64 (x : BitVec 64) : join64 (split64 x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [join64, split64, BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight]
  by_cases h : i < 32
  · simp [h]
  · have h' : i - 32 < 32 := by omega
    have hadd : 32 + (i - 32) = i := by omega
    simp [h, h', hadd]

theorem split64_join64 (p : BitVec 32 × BitVec 32) : split64 (join64 p) = p := by
  rcases p with ⟨l, r⟩
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · simp only [split64, join64, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    have hnot : ¬ (32 + i < 32) := by omega
    simp [hnot]
  · simp only [split64, join64, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi,
      decide_true, Bool.true_and, ↓reduceIte]

/-- Equivalence between `BitVec 64` and `BitVec 32 × BitVec 32`. -/
def split64Equiv : BitVec 64 ≃ BitVec 32 × BitVec 32 where
  toFun := split64
  invFun := join64
  left_inv := join64_split64
  right_inv := split64_join64

/-- Equivalence between `BitVec 64` and `Cslib.BitString 32 × Cslib.BitString 32`. -/
def blockToBitStringPair : BitVec 64 ≃ Cslib.BitString 32 × Cslib.BitString 32 :=
  split64Equiv.trans (Equiv.prodCongr equivBitVec.symm equivBitVec.symm)

private theorem equivBitVec_add (a b : Cslib.BitString 32) :
    equivBitVec (a + b) = equivBitVec a ^^^ equivBitVec b := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [getElem_equivBitVec, BitVec.getElem_xor, Pi.add_apply]
  rfl

private theorem equivBitVec_symm_xor (a b : BitVec 32) :
    equivBitVec.symm (a ^^^ b) = equivBitVec.symm a + equivBitVec.symm b := by
  apply equivBitVec.injective
  rw [equivBitVec_add, equivBitVec.apply_symm_apply, equivBitVec.apply_symm_apply,
    equivBitVec.apply_symm_apply]

/-- Direct `BitVec`-level Feistel fold (computes identically to `Cslib.Crypto.LubyRackoff`
`feistelNetwork`, without intermediate `BitString` conversions). -/
@[expose] def desFeistelFold (subkeys : List (BitVec 48)) (p : BitVec 32 × BitVec 32) :
    BitVec 32 × BitVec 32 :=
  subkeys.foldl (fun q sk => (q.2, q.1 ^^^ desRoundFn sk q.2)) p

@[simp]
theorem desFeistelFold_nil (p : BitVec 32 × BitVec 32) : desFeistelFold [] p = p := by rfl

@[simp]
theorem desFeistelFold_cons (sk : BitVec 48) (rest : List (BitVec 48)) (p : BitVec 32 × BitVec 32) :
    desFeistelFold (sk :: rest) p = desFeistelFold rest (p.2, p.1 ^^^ desRoundFn sk p.2) := by rfl

/-- The DES core encryption routine parameterized by an explicit subkey list: `IP`, followed by
Feistel rounds, final half-swap, and `IP⁻¹`. -/
@[expose] def desEncryptCore (subkeys : List (BitVec 48)) (x : BitVec 64) : BitVec 64 :=
  let lr := desFeistelFold subkeys (split64 (ip x))
  ipInv (join64 lr.swap)

theorem desEncryptCore_eq_ipInv (subkeys : List (BitVec 48)) (x : BitVec 64) :
    desEncryptCore subkeys x = ipInv (join64 (desFeistelFold subkeys (split64 (ip x))).swap) := by
  rfl

private def roundFnBitString (sk : BitVec 48) (r : Cslib.BitString 32) : Cslib.BitString 32 :=
  equivBitVec.symm (desRoundFn sk (equivBitVec r))

/-- The 16-round Feistel network on `Cslib.BitString 32 × Cslib.BitString 32` constructed directly
via `Cslib.Crypto.LubyRackoff.feistelNetwork`. -/
def desFeistelBitString (subkeys : List (BitVec 48)) :
    Equiv.Perm (Cslib.BitString 32 × Cslib.BitString 32) :=
  feistelNetwork (subkeys.map roundFnBitString)

theorem desFeistelFold_eq_lubyRackoff (subkeys : List (BitVec 48)) (p : BitVec 32 × BitVec 32) :
    desFeistelFold subkeys p =
      (Equiv.prodCongr equivBitVec equivBitVec)
        (desFeistelBitString subkeys
          ((Equiv.prodCongr equivBitVec.symm equivBitVec.symm) p)) := by
  induction subkeys generalizing p with
  | nil =>
    rcases p with ⟨l, r⟩
    simp [desFeistelFold, desFeistelBitString]
  | cons sk rest ih =>
    have hcons : desFeistelFold (sk :: rest) p =
        desFeistelFold rest (p.2, p.1 ^^^ desRoundFn sk p.2) := rfl
    rw [hcons, ih]
    simp only [desFeistelBitString, List.map_cons, feistelNetwork_cons, Equiv.trans_apply]
    congr 2
    apply Prod.ext
    · rfl
    · simp [feistelRound, roundFnBitString, equivBitVec_symm_xor]

private theorem blockToBitStringPair_apply (x : BitVec 64) :
    blockToBitStringPair x =
      (Equiv.prodCongr equivBitVec.symm equivBitVec.symm) (split64 x) := rfl

private theorem blockToBitStringPair_symm_apply (p : Cslib.BitString 32 × Cslib.BitString 32) :
    blockToBitStringPair.symm p =
      join64 ((Equiv.prodCongr equivBitVec equivBitVec) p) := by
  rcases p with ⟨a, b⟩
  rfl

/-- Parameterized DES block cipher for an arbitrary subkey list `subkeys`. -/
def desCipherCore (subkeys : List (BitVec 48)) : Equiv.Perm (BitVec 64) :=
  ipEquiv.trans <|
    blockToBitStringPair.trans <|
      (desFeistelBitString subkeys).trans <|
        (Equiv.prodComm (Cslib.BitString 32) (Cslib.BitString 32)).trans <|
          blockToBitStringPair.symm.trans ipEquiv.symm

/-- The DES block cipher under key `k : BitVec 64` as a permutation `Equiv.Perm (BitVec 64)`,
assembled from `ipEquiv`, `Cslib.Crypto.LubyRackoff.feistelNetwork`, final half-swap, and
`ipEquiv.symm`. -/
def desCipher (k : BitVec 64) : Equiv.Perm (BitVec 64) :=
  desCipherCore (keySchedule k)

/-- DES encryption of a 64-bit plaintext block `m` under a 64-bit key `k`. -/
@[expose] def desEncrypt (k m : BitVec 64) : BitVec 64 :=
  desEncryptCore (keySchedule k) m

theorem desEncrypt_eq_core (k m : BitVec 64) :
    desEncrypt k m = desEncryptCore (keySchedule k) m := by rfl

/-- DES decryption of a 64-bit ciphertext block `c` under a 64-bit key `k`. -/
@[expose] def desDecrypt (k c : BitVec 64) : BitVec 64 :=
  desEncryptCore (keySchedule k).reverse c

theorem desDecrypt_eq_core (k c : BitVec 64) :
    desDecrypt k c = desEncryptCore (keySchedule k).reverse c := by rfl

private theorem prodCongr_swap {α β : Type*} (e : α ≃ β) (p : α × α) :
    (Equiv.prodCongr e e) p.swap = ((Equiv.prodCongr e e) p).swap := by
  rcases p with ⟨a, b⟩
  rfl

private theorem desCipherCore_apply (subkeys : List (BitVec 48)) (m : BitVec 64) :
    desCipherCore subkeys m = desEncryptCore subkeys m := by
  simp only [desCipherCore, desEncryptCore, Equiv.trans_apply, ipEquiv_apply, ipEquiv_symm_apply,
    blockToBitStringPair_apply, blockToBitStringPair_symm_apply, Equiv.prodComm_apply]
  rw [desFeistelFold_eq_lubyRackoff, prodCongr_swap]

theorem desCipher_apply (k m : BitVec 64) : desCipher k m = desEncrypt k m :=
  desCipherCore_apply (keySchedule k) m

private theorem bitString_neg_eq_self (x : Cslib.BitString 32) : -x = x :=
  neg_eq_of_add_eq_zero_left (Cslib.BitString.add_self x)

private theorem desCipherCore_symm_apply (subkeys : List (BitVec 48)) (c : BitVec 64) :
    (desCipherCore subkeys).symm c = desEncryptCore subkeys.reverse c := by
  have hrev := prodComm_trans_feistelNetwork_reverse_trans_prodComm
    bitString_neg_eq_self (subkeys.map roundFnBitString)
  have hmap : (subkeys.map roundFnBitString).reverse =
      subkeys.reverse.map roundFnBitString := (List.map_reverse).symm
  rw [hmap] at hrev
  have hswap : (Equiv.prodComm (Cslib.BitString 32) (Cslib.BitString 32)).symm =
      Equiv.prodComm (Cslib.BitString 32) (Cslib.BitString 32) := by
    ext ⟨a, b⟩ <;> rfl
  simp only [desCipherCore, desEncryptCore, Equiv.symm_trans_apply, Equiv.symm_symm,
    ipEquiv_apply, ipEquiv_symm_apply, blockToBitStringPair_apply,
    blockToBitStringPair_symm_apply, hswap, Equiv.prodComm_apply]
  rw [desFeistelFold_eq_lubyRackoff]
  congr 2
  rw [← prodCongr_swap equivBitVec]
  congr 1
  have hpt := Equiv.congr_fun hrev
    ((Equiv.prodCongr equivBitVec.symm equivBitVec.symm) (split64 (ip c))).swap
  simp only [Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_swap] at hpt
  exact hpt.symm

/-- DES decryption equals encryption with the 16 subkeys in reverse order, deduced directly from
`Cslib.Crypto.LubyRackoff.prodComm_trans_feistelNetwork_reverse_trans_prodComm`. -/
theorem desCipher_symm_apply (k c : BitVec 64) : (desCipher k).symm c = desDecrypt k c :=
  desCipherCore_symm_apply (keySchedule k) c

/-- Exact invertibility of DES: decrypting an encrypted block recovers the plaintext
(`main.tex:111`, Section 3.2 `main.tex:234-236`). -/
@[simp]
theorem desDecrypt_desEncrypt (k m : BitVec 64) : desDecrypt k (desEncrypt k m) = m := by
  rw [← desCipher_apply, ← desCipher_symm_apply]
  exact (desCipher k).symm_apply_apply m

/-- Exact invertibility of DES: encrypting a decrypted block recovers the ciphertext. -/
@[simp]
theorem desEncrypt_desDecrypt (k c : BitVec 64) : desEncrypt k (desDecrypt k c) = c := by
  rw [← desCipher_apply, ← desCipher_symm_apply]
  exact (desCipher k).apply_symm_apply c

/-- Known-plaintext attack (KPA) verification equivalence (`main.tex:234-236`): a candidate key
decrypts ciphertext `c` to known plaintext `p` iff it encrypts `p` to `c`. -/
theorem desCipher_kpa_iff (k p c : BitVec 64) :
    desDecrypt k c = p ↔ desEncrypt k p = c := by
  constructor
  · intro h
    rw [← h, desEncrypt_desDecrypt]
  · intro h
    rw [← h, desDecrypt_desEncrypt]

/-! ### DES parity bits and the `2^56` canonical keyspace (`main.tex:142-144, 464-472`) -/

/-- Expand a 56-bit effective key into its canonical 64-bit DES key by inserting a `0` parity bit
at the least significant bit of each of the 8 bytes (`main.tex:467-470`). -/
@[expose] def canonicalKey (e : BitVec 56) : BitVec 64 :=
  ofMsbFn fun i =>
    if i.val % 8 = 7 then false
    else e.getMsbD (7 * (i.val / 8) + i.val % 8)

theorem getMsbD_canonicalKey (e : BitVec 56) {i : ℕ} (hi : i < 64) :
    (canonicalKey e).getMsbD i =
      if i % 8 = 7 then false else e.getMsbD (7 * (i / 8) + i % 8) := by
  simp [canonicalKey, hi]

/-- Extract the 56 effective key bits from a 64-bit DES key by discarding the least significant
(parity) bit of each of the 8 bytes (`main.tex:467-470`). -/
@[expose] def stripParity (k : BitVec 64) : BitVec 56 :=
  ofMsbFn fun i => k.getMsbD (8 * (i.val / 7) + i.val % 7)

/-- Extract the 8 parity bits (least significant bit of each byte) from a 64-bit DES key. -/
@[expose] def parityBits (k : BitVec 64) : BitVec 8 :=
  ofMsbFn fun b => k.getMsbD (8 * b.val + 7)

/-- Assemble a 64-bit DES key from 56 effective key bits and 8 byte parity bits. -/
@[expose] def insertParity (e : BitVec 56) (p : BitVec 8) : BitVec 64 :=
  ofMsbFn fun i =>
    if i.val % 8 = 7 then p.getMsbD (i.val / 8)
    else e.getMsbD (7 * (i.val / 8) + i.val % 8)

@[simp]
theorem stripParity_insertParity (e : BitVec 56) (p : BitVec 8) :
    stripParity (insertParity e p) = e := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  have h1 : 8 * (i / 7) + i % 7 < 64 := by omega
  have hmod : (8 * (i / 7) + i % 7) % 8 = i % 7 := by omega
  have hdiv : (8 * (i / 7) + i % 7) / 8 = i / 7 := by omega
  have hne : i % 7 ≠ 7 := by omega
  have hidx : 7 * (i / 7) + i % 7 = i := by omega
  simp only [stripParity, insertParity, getMsbD_ofMsbFn, hi, h1, ↓reduceDIte, hmod, hne,
    ↓reduceIte, hdiv, hidx]

@[simp]
theorem parityBits_insertParity (e : BitVec 56) (p : BitVec 8) :
    parityBits (insertParity e p) = p := by
  apply BitVec.eq_of_getMsbD_eq
  intro b hb
  have h1 : 8 * b + 7 < 64 := by omega
  have hmod : (8 * b + 7) % 8 = 7 := by omega
  have hdiv : (8 * b + 7) / 8 = b := by omega
  simp only [parityBits, insertParity, getMsbD_ofMsbFn, hb, h1, ↓reduceDIte, hmod, ↓reduceIte,
    hdiv]

@[simp]
theorem insertParity_stripParity_parityBits (k : BitVec 64) :
    insertParity (stripParity k) (parityBits k) = k := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  simp only [insertParity, stripParity, parityBits, getMsbD_ofMsbFn, hi, ↓reduceDIte]
  by_cases h7 : i % 8 = 7
  · have hdiv : i / 8 < 8 := by omega
    have hidx : 8 * (i / 8) + 7 = i := by omega
    simp only [h7, ↓reduceIte, hdiv, ↓reduceDIte, hidx]
  · have hlt : 7 * (i / 8) + i % 8 < 56 := by omega
    have hdiv : (7 * (i / 8) + i % 8) / 7 = i / 8 := by omega
    have hmod : (7 * (i / 8) + i % 8) % 7 = i % 8 := by omega
    have hidx : 8 * (i / 8) + i % 8 = i := by omega
    simp only [h7, ↓reduceIte, hlt, ↓reduceDIte, hdiv, hmod, hidx]

/-- Exact decomposition `BitVec 64 ≃ BitVec 56 × BitVec 8` separating the 56 effective key bits
from the 8 byte-parity bits (`main.tex:467-468`). -/
def parityEquiv : BitVec 64 ≃ BitVec 56 × BitVec 8 where
  toFun k := (stripParity k, parityBits k)
  invFun ep := insertParity ep.1 ep.2
  left_inv := insertParity_stripParity_parityBits
  right_inv ep := Prod.ext (stripParity_insertParity ep.1 ep.2) (parityBits_insertParity ep.1 ep.2)

theorem canonicalKey_eq_insertParity_zero (e : BitVec 56) :
    canonicalKey e = insertParity e 0#8 := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  simp [canonicalKey, insertParity, hi]

@[simp]
theorem stripParity_canonicalKey (e : BitVec 56) : stripParity (canonicalKey e) = e := by
  rw [canonicalKey_eq_insertParity_zero, stripParity_insertParity]

@[simp]
theorem parityBits_canonicalKey (e : BitVec 56) : parityBits (canonicalKey e) = 0#8 := by
  rw [canonicalKey_eq_insertParity_zero, parityBits_insertParity]

theorem canonicalKey_injective : Function.Injective canonicalKey :=
  Function.LeftInverse.injective stripParity_canonicalKey

/-- Two 64-bit keys with the same 56 effective bits have identical `PC-1` output. -/
theorem pc1_parity_invariant {k₁ k₂ : BitVec 64} (h : stripParity k₁ = stripParity k₂) :
    pc1 k₁ = pc1 k₂ := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  rw [pc1, pc1, getMsbD_bitSelect_of_lt _ _ hi, getMsbD_bitSelect_of_lt _ _ hi]
  set p := pc1Table ⟨i, hi⟩
  have hp7 : p.val % 8 ≠ 7 := pc1Table_avoids_parity ⟨i, hi⟩
  have hlt56 : 7 * (p.val / 8) + p.val % 8 < 56 := by omega
  have hbit := congrArg (fun v : BitVec 56 => v.getMsbD (7 * (p.val / 8) + p.val % 8)) h
  have hdiv : (7 * (p.val / 8) + p.val % 8) / 7 = p.val / 8 := by omega
  have hmod : (7 * (p.val / 8) + p.val % 8) % 7 = p.val % 8 := by omega
  have hrec : 8 * (p.val / 8) + p.val % 8 = p.val := by omega
  simpa [stripParity, hlt56, hdiv, hmod, hrec] using hbit

/-- Any two 64-bit DES keys differing only in parity bits generate identical 16-round subkeys. -/
theorem keySchedule_parity_invariant {k₁ k₂ : BitVec 64} (h : stripParity k₁ = stripParity k₂) :
    keySchedule k₁ = keySchedule k₂ := by
  unfold keySchedule
  rw [pc1_parity_invariant h]

/-- Parity-bit invariance of DES encryption (`main.tex:468-469`): any two keys differing only in
parity bits encrypt every block identically. -/
theorem desEncrypt_parity_invariant {k₁ k₂ : BitVec 64} (h : stripParity k₁ = stripParity k₂)
    (m : BitVec 64) : desEncrypt k₁ m = desEncrypt k₂ m := by
  unfold desEncrypt
  rw [keySchedule_parity_invariant h]

/-- Parity-bit invariance of DES decryption: any two keys differing only in parity bits decrypt
every block identically. -/
theorem desDecrypt_parity_invariant {k₁ k₂ : BitVec 64} (h : stripParity k₁ = stripParity k₂)
    (c : BitVec 64) : desDecrypt k₁ c = desDecrypt k₂ c := by
  unfold desDecrypt
  rw [keySchedule_parity_invariant h]

/-- Every 64-bit DES key encrypts identically to its unique canonical form with zeroed parity
bits (`main.tex:467-469`). -/
theorem desEncrypt_canonicalKey_stripParity (k m : BitVec 64) :
    desEncrypt (canonicalKey (stripParity k)) m = desEncrypt k m :=
  desEncrypt_parity_invariant (stripParity_canonicalKey (stripParity k)) m

/-- Every 64-bit DES key decrypts identically to its unique canonical form with zeroed parity
bits. -/
theorem desDecrypt_canonicalKey_stripParity (k c : BitVec 64) :
    desDecrypt (canonicalKey (stripParity k)) c = desDecrypt k c :=
  desDecrypt_parity_invariant (stripParity_canonicalKey (stripParity k)) c

private theorem card_bitVec (w : ℕ) : Fintype.card (BitVec w) = 2 ^ w := by
  rw [Fintype.card_congr equivBitVec.symm]
  exact Cslib.BitString.card

/-- The effective DES keyspace has exact cardinality `2 ^ 56`. -/
theorem card_effectiveKeys : Fintype.card (BitVec 56) = 2 ^ 56 :=
  card_bitVec 56

/-- Every 56-bit effective key has exactly `2 ^ 8 = 256` equivalent 64-bit DES keys differing only
in their 8 parity bits. -/
theorem card_parityEquivClass (e : BitVec 56) :
    (Finset.univ.filter fun k : BitVec 64 => stripParity k = e).card = 2 ^ 8 := by
  let emb : BitVec 8 ↪ BitVec 64 :=
    ⟨fun p => insertParity e p, fun p₁ p₂ hp => by
      have := congrArg parityBits hp
      simpa using this⟩
  have heq : (Finset.univ.filter fun k : BitVec 64 => stripParity k = e) = Finset.univ.map emb := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hk
      refine ⟨parityBits k, ?_⟩
      change insertParity e (parityBits k) = k
      rw [← hk, insertParity_stripParity_parityBits]
    · rintro ⟨p, rfl⟩
      exact stripParity_insertParity e p
  rw [heq, Finset.card_map, Finset.card_univ]
  exact card_bitVec 8

/-! ### Fast GMP-packed table evaluation equivalence (kernel accelerator, zero extra axioms) -/

private def pack1Indexed6 : List ℕ → ℕ
  | [] => 0
  | x :: xs => (x - 1) ||| (pack1Indexed6 xs <<< 6)

private theorem pack1Indexed6_get :
    ∀ (l : List ℕ) (_ : ∀ x ∈ l, 1 ≤ x ∧ x ≤ 64) (i : ℕ) (hi : i < l.length),
      ((pack1Indexed6 l) >>> (6 * i)) &&& 63 = l.get ⟨i, hi⟩ - 1
  | [], _, i, hi => by simp at hi
  | x :: xs, hbnd, 0, _ => by
    have hx := hbnd x (List.mem_cons_self ..)
    have hlt : x - 1 < 64 := by omega
    simp only [pack1Indexed6, Nat.mul_zero, Nat.shiftRight_zero, List.get_eq_getElem,
      List.getElem_cons_zero]
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hj : j < 6
    · have h63 : (63 : ℕ).testBit j = true := by
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have hge : ¬ (6 ≤ j) := by omega
      simp [h63, hge]
    · have h63 : (63 : ℕ).testBit j = false := by
        have hpow : 2 ^ 6 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 63 < 2 ^ 6) hpow)
      have hx0 : (x - 1).testBit j = false := by
        have hpow : 2 ^ 6 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : x - 1 < 2 ^ 6) hpow)
      simp [h63, hx0]
  | x :: xs, hbnd, i + 1, hi => by
    have hx := hbnd x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, 1 ≤ y ∧ y ≤ 64 := fun y hy => hbnd y (List.mem_cons_of_mem x hy)
    have hlt : x - 1 < 64 := by omega
    have hshift : (pack1Indexed6 (x :: xs)) >>> (6 * (i + 1)) =
        (pack1Indexed6 xs) >>> (6 * i) := by
      apply Nat.eq_of_testBit_eq
      intro j
      simp only [pack1Indexed6, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hge6 : 6 ≤ 6 * (i + 1) + j := by omega
      have hpow : 2 ^ 6 ≤ 2 ^ (6 * (i + 1) + j) := Nat.pow_le_pow_right (by omega : 0 < 2) hge6
      have hx0 : (x - 1).testBit (6 * (i + 1) + j) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : x - 1 < 2 ^ 6) hpow)
      have hsub : 6 * (i + 1) + j - 6 = 6 * i + j := by omega
      simp [hx0, hge6, hsub]
    rw [hshift]
    simpa using pack1Indexed6_get xs hxs i (by simpa using hi)

private def bitSelectPackedAux (m n p : ℕ) (x : BitVec n) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc =>
    let idx := m - 1 - k
    let pos := (p >>> (6 * idx)) &&& 63
    let bit := if x.getMsbD pos then 1 else 0
    bitSelectPackedAux m n p x k ((acc <<< 1) ||| bit)

private def bitSelectPacked (m n p : ℕ) (x : BitVec n) : BitVec m :=
  BitVec.ofNat m (bitSelectPackedAux m n p x m 0)

private theorem bitSelect_eq_packed {m n : ℕ} (table : Fin m → Fin n) (p : ℕ)
    (hp : ∀ i : Fin m, (table i).val = (p >>> (6 * i.val)) &&& 63) (x : BitVec n) :
    bitSelect table x = bitSelectPacked m n p x := by
  have haux : ∀ k (_ : k ≤ m) (acc : ℕ),
      ofMsbFnAux (fun i : Fin m => x.getMsbD (table i).val) k acc =
        bitSelectPackedAux m n p x k acc := by
    intro k hk
    induction k with
    | zero => intro acc; rfl
    | succ k ih =>
      intro acc
      simp only [ofMsbFnAux, bitSelectPackedAux]
      have hlt : m - 1 - k < m := by omega
      simp only [hlt, ↓reduceDIte, hp ⟨m - 1 - k, hlt⟩]
      exact ih (by omega) _
  simp only [bitSelect, ofMsbFn, bitSelectPacked, haux m (le_refl m) 0]

private def pack4 : List ℕ → ℕ
  | [] => 0
  | x :: xs => x ||| (pack4 xs <<< 4)

private theorem pack4_getD :
    ∀ (l : List ℕ) (_ : ∀ x ∈ l, x < 16) (i : ℕ) (_ : i < l.length),
      ((pack4 l) >>> (4 * i)) &&& 15 = l.getD i 0
  | [], _, i, hi => by simp at hi
  | x :: xs, hbnd, 0, _ => by
    have hx := hbnd x (List.mem_cons_self ..)
    simp only [pack4, Nat.mul_zero, Nat.shiftRight_zero, List.getD_cons_zero]
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hj : j < 4
    · have h15 : (15 : ℕ).testBit j = true := by
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> rfl
      have hge : ¬ (4 ≤ j) := by omega
      simp [h15, hge]
    · have hpow : 2 ^ 4 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
      have h15 : (15 : ℕ).testBit j = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 15 < 2 ^ 4) hpow)
      have hx0 : x.testBit j = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : x < 2 ^ 4) hpow)
      simp [h15, hx0]
  | x :: xs, hbnd, i + 1, hi => by
    have hx := hbnd x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, y < 16 := fun y hy => hbnd y (List.mem_cons_of_mem x hy)
    have hshift : (pack4 (x :: xs)) >>> (4 * (i + 1)) = (pack4 xs) >>> (4 * i) := by
      apply Nat.eq_of_testBit_eq
      intro j
      simp only [pack4, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hge4 : 4 ≤ 4 * (i + 1) + j := by omega
      have hpow : 2 ^ 4 ≤ 2 ^ (4 * (i + 1) + j) := Nat.pow_le_pow_right (by omega : 0 < 2) hge4
      have hx0 : x.testBit (4 * (i + 1) + j) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : x < 2 ^ 4) hpow)
      have hsub : 4 * (i + 1) + j - 4 = 4 * i + j := by omega
      simp [hx0, hge4, hsub]
    rw [hshift]
    simpa [List.getD_cons_succ] using pack4_getD xs hxs i (by simpa using hi)

private theorem bitSelect_tableOf1_eq_packed {m n : ℕ} (l : List ℕ) (hlen : l.length = m)
    (hbnd : ∀ x ∈ l, 1 ≤ x ∧ x ≤ n) (hn : n ≤ 64) (p : ℕ) (hp : pack1Indexed6 l = p)
    (x : BitVec n) :
    bitSelect (tableOf1 l hlen hbnd) x = bitSelectPacked m n p x := by
  apply bitSelect_eq_packed
  intro i
  have hbnd64 : ∀ y ∈ l, 1 ≤ y ∧ y ≤ 64 := fun y hy => ⟨(hbnd y hy).1, le_trans (hbnd y hy).2 hn⟩
  rw [← hp]
  exact (pack1Indexed6_get l hbnd64 i.val (by omega)).symm

/-! ### Official FIPS PUB 46 test vector validation (`main.tex:315-317`) -/

private def sboxPacked : Fin 8 → ℕ
  | ⟨0, _⟩ => 0xd60ae3b5719428cf05a379cfb26d8e148359bc6a1d2e47f07095c6a38bf21d4e
  | ⟨1, _⟩ => 0x9e50c76b24f31a8df2396c851d4ab7e05b96a10ce82f74d3a50cd27943b6e81f
  | ⟨2, _⟩ => 0xc25b3ef478960da17ea5c21b03f8946d1fbce582a643907d824b7cd15f36e90a
  | ⟨3, _⟩ => 0xe27cb5498d1a60f34825e31fd7bc096a9ea1c27430f65b8df4cb5821a9603ed7
  | ⟨4, _⟩ => 0x354a90f6d2e17c8be0365c9f87dab1246893af051d74c2be9e0df3586ba714c2
  | ⟨5, _⟩ => 0xd80671ebaf59c2346bd1a4073c825fe983b0ed1659c724fab57e43d08629fa1c
  | ⟨6, _⟩ => 0xc32ef0597a418db6295086fae73cdb4168f2c53ea1947b0d16a579c3d80fe2b4
  | ⟨7, _⟩ => 0xb65309cfd8a47e12853fda602ec914b729e0b65c473a8df17c05e39a1bf6482d

private def sboxLookupFast (s : Fin 8) (b : BitVec 6) : BitVec 4 :=
  let row := (if b.getMsbD 0 then 2 else 0) + (if b.getMsbD 5 then 1 else 0)
  let col := (b.toNat >>> 1) % 16
  BitVec.ofNat 4 (((sboxPacked s) >>> (4 * (16 * row + col))) &&& 15)

private theorem sboxLookup_eq_fast (s : Fin 8) (b : BitVec 6) :
    sboxLookup s b = sboxLookupFast s b := by
  have hlt64 : 16 * ((if b.getMsbD 0 then 2 else 0) + (if b.getMsbD 5 then 1 else 0)) +
      (b.toNat >>> 1) % 16 < 64 := by
    split_ifs <;> omega
  have hall : ∀ s : Fin 8, (sboxData.getD s.val []).length = 64 ∧
      (∀ x ∈ sboxData.getD s.val [], x < 16) ∧
      pack4 (sboxData.getD s.val []) = sboxPacked s := by
    intro s
    fin_cases s <;> exact ⟨by decide, by decide, by decide⟩
  obtain ⟨hlen, hbnd, hpack⟩ := hall s
  unfold sboxLookup sboxLookupFast
  dsimp only
  rw [← hpack, pack4_getD _ hbnd _ (by omega)]

private def sboxLayerFast (x : BitVec 48) : BitVec 32 :=
  placeNibble 0 (sboxLookupFast 0 (extract6 0 x)) |||
  placeNibble 1 (sboxLookupFast 1 (extract6 1 x)) |||
  placeNibble 2 (sboxLookupFast 2 (extract6 2 x)) |||
  placeNibble 3 (sboxLookupFast 3 (extract6 3 x)) |||
  placeNibble 4 (sboxLookupFast 4 (extract6 4 x)) |||
  placeNibble 5 (sboxLookupFast 5 (extract6 5 x)) |||
  placeNibble 6 (sboxLookupFast 6 (extract6 6 x)) |||
  placeNibble 7 (sboxLookupFast 7 (extract6 7 x))

private theorem sboxLayer_eq_fast (x : BitVec 48) : sboxLayer x = sboxLayerFast x := by
  simp only [sboxLayer, sboxLayerFast, sboxLookup_eq_fast]

private def ipPacked : ℕ :=
  (0x18e59e9aedbe10c51c92cd3c08a49a8aacba008418828c38 <<< 192) |||
    0x1cf5df9efdff14d55d96dd7d0cb4db8ebcfb049459869c79

private def ipInvPacked : ℕ :=
  (0x6384302280206794712690616ba4b22aa0a26fb4f32eb0e3 <<< 192) |||
    0x73c53432c12477d57536d1657be5b63ae1a67ff5f73ef1e7

private def expPacked : ℕ :=
  0x1f79d71b71b69961761759551351349140f40f38d30b30b28920720718510310308101f

private def pPacked : ℕ :=
  0x60329515d31220269f3571c125e44465638041b2dc51318f

private def pc1Packed : ℕ :=
  (0xcb4db10c51c92cd3c14d55d96dd7d18e59e9aedbe8eb <<< 156) |||
    0xcfb08a49a8aacba049459869c79008418828c38

private def pc2Packed : ℕ :=
  0x7dc8f1a6dd21de6c2bbe0b329dddae91ece804c4da18f1d90cb49625414e6c21005ca40d

private theorem ip_eq_fast (x : BitVec 64) : ip x = bitSelectPacked 64 64 ipPacked x :=
  bitSelect_tableOf1_eq_packed _ _ _ (by decide) ipPacked (by decide) x

private theorem ipInv_eq_fast (x : BitVec 64) : ipInv x = bitSelectPacked 64 64 ipInvPacked x :=
  bitSelect_tableOf1_eq_packed _ _ _ (by decide) ipInvPacked (by decide) x

private theorem expandE_eq_fast (x : BitVec 32) :
    expandE x = bitSelectPacked 48 32 expPacked x :=
  bitSelect_tableOf1_eq_packed _ _ _ (by decide) expPacked (by decide) x

private theorem permP_eq_fast (x : BitVec 32) : permP x = bitSelectPacked 32 32 pPacked x :=
  bitSelect_tableOf1_eq_packed _ _ _ (by decide) pPacked (by decide) x

private theorem pc1_eq_fast (x : BitVec 64) : pc1 x = bitSelectPacked 56 64 pc1Packed x :=
  bitSelect_tableOf1_eq_packed _ _ _ (by decide) pc1Packed (by decide) x

private theorem pc2_eq_fast (x : BitVec 56) : pc2 x = bitSelectPacked 48 56 pc2Packed x :=
  bitSelect_tableOf1_eq_packed _ _ _ (by decide) pc2Packed (by decide) x

/-- Official FIPS-46 encryption test vector cited in Section 3.4 (`main.tex:315-317`):
key `0x133457799BBCDFF1`, plaintext `0x0123456789ABCDEF`, ciphertext `0x85E813540F0AB405`. -/
theorem fips46_test_vector_encrypt :
    desEncrypt 0x133457799BBCDFF1#64 0x0123456789ABCDEF#64 = 0x85E813540F0AB405#64 := by
  have hksStep : ∀ (s : ℕ) (rest : List ℕ) (c d c' d' : BitVec 28) (cd : BitVec 56)
      (sk : BitVec 48), c.rotateLeft s = c' → d.rotateLeft s = d' → c' ++ d' = cd →
      bitSelectPacked 48 56 pc2Packed cd = sk →
      keyScheduleGo (s :: rest) c d = sk :: keyScheduleGo rest c' d' := by
    intro s rest c d c' d' cd sk hc hd hcd hpc2
    simp only [keyScheduleGo, hc, hd, hcd, pc2_eq_fast, hpc2]
  have hpc1 : pc1 0x133457799BBCDFF1#64 = 0xF0CCAAF556678F#56 := by
    rw [pc1_eq_fast]; decide
  have hks : keySchedule 0x133457799BBCDFF1#64 =
      [ 0x1B02EFFC7072#48, 0x79AED9DBC9E5#48, 0x55FC8A42CF99#48, 0x72ADD6DB351D#48,
        0x7CEC07EB53A8#48, 0x63A53E507B2F#48, 0xEC84B7F618BC#48, 0xF78A3AC13BFB#48,
        0xE0DBEBEDE781#48, 0xB1F347BA464F#48, 0x215FD3DED386#48, 0x7571F59467E9#48,
        0x97C5D1FABA41#48, 0x5F43B7F2E73A#48, 0xBF918D3D3F0A#48, 0xCB3D8B0E17F5#48 ] := by
    unfold keySchedule
    rw [hpc1]
    dsimp only
    have hc0 : (0xF0CCAAF556678F#56 >>> 28).setWidth 28 = 0xF0CCAAF#28 := by decide
    have hd0 : (0xF0CCAAF556678F#56).setWidth 28 = 0x556678F#28 := by decide
    rw [hc0, hd0, keyShifts]
    rw [hksStep 1 _ _ _ 0xE19955F#28 0xAACCF1E#28 0xE19955FAACCF1E#56 0x1B02EFFC7072#48
      (by decide) (by decide) (by decide) (by decide)]
    rw [hksStep 1 _ _ _ 0xC332ABF#28 0x5599E3D#28 0xC332ABF5599E3D#56 0x79AED9DBC9E5#48
      (by decide) (by decide) (by decide) (by decide)]
    rw [hksStep 2 _ _ _ 0x0CCAAFF#28 0x56678F5#28 0x0CCAAFF56678F5#56 0x55FC8A42CF99#48
      (by decide) (by decide) (by decide) (by decide)]
    rw [hksStep 2 _ _ _ 0x332ABFC#28 0x599E3D5#28 0x332ABFC599E3D5#56 0x72ADD6DB351D#48
      (by decide) (by decide) (by decide) (by decide)]
    rw [hksStep 2 _ _ _ 0xCCAAFF0#28 0x6678F55#28 0xCCAAFF06678F55#56 0x7CEC07EB53A8#48
      (by decide) (by decide) (by decide) (by decide)]
    rw [hksStep 2 _ _ _ 0x32ABFC3#28 0x99E3D55#28 0x32ABFC399E3D55#56 0x63A53E507B2F#48
      (by decide) (by decide) (by decide) (by decide)]
    rw [hksStep 2 _ _ _ 0xCAAFF0C#28 0x678F556#28 0xCAAFF0C678F556#56 0xEC84B7F618BC#48
      (by decide) (by decide) (by decide) (by decide)]
    rw [hksStep 2 _ _ _ 0x2ABFC33#28 0x9E3D559#28 0x2ABFC339E3D559#56 0xF78A3AC13BFB#48
      (by decide) (by decide) (by decide) (by decide)]
    rw [hksStep 1 _ _ _ 0x557F866#28 0x3C7AAB3#28 0x557F8663C7AAB3#56 0xE0DBEBEDE781#48
      (by decide) (by decide) (by decide) (by decide)]
    rw [hksStep 2 _ _ _ 0x55FE199#28 0xF1EAACC#28 0x55FE199F1EAACC#56 0xB1F347BA464F#48
      (by decide) (by decide) (by decide) (by decide)]
    rw [hksStep 2 _ _ _ 0x57F8665#28 0xC7AAB33#28 0x57F8665C7AAB33#56 0x215FD3DED386#48
      (by decide) (by decide) (by decide) (by decide)]
    rw [hksStep 2 _ _ _ 0x5FE1995#28 0x1EAACCF#28 0x5FE19951EAACCF#56 0x7571F59467E9#48
      (by decide) (by decide) (by decide) (by decide)]
    rw [hksStep 2 _ _ _ 0x7F86655#28 0x7AAB33C#28 0x7F866557AAB33C#56 0x97C5D1FABA41#48
      (by decide) (by decide) (by decide) (by decide)]
    rw [hksStep 2 _ _ _ 0xFE19955#28 0xEAACCF1#28 0xFE19955EAACCF1#56 0x5F43B7F2E73A#48
      (by decide) (by decide) (by decide) (by decide)]
    rw [hksStep 2 _ _ _ 0xF866557#28 0xAAB33C7#28 0xF866557AAB33C7#56 0xBF918D3D3F0A#48
      (by decide) (by decide) (by decide) (by decide)]
    rw [hksStep 1 _ _ _ 0xF0CCAAF#28 0x556678F#28 0xF0CCAAF556678F#56 0xCB3D8B0E17F5#48
      (by decide) (by decide) (by decide) (by decide)]
    rfl
  have hround : ∀ (sk : BitVec 48) (rest : List (BitVec 48)) (l r : BitVec 32)
      (er : BitVec 48) (sb f nr : BitVec 32),
      bitSelectPacked 48 32 expPacked r = er → sboxLayerFast (er ^^^ sk) = sb →
      bitSelectPacked 32 32 pPacked sb = f → l ^^^ f = nr →
      desFeistelFold (sk :: rest) (l, r) = desFeistelFold rest (r, nr) := by
    intro sk rest l r er sb f nr her hsb hf hnr
    simp only [desFeistelFold, List.foldl_cons, desRoundFn, expandE_eq_fast, her,
      sboxLayer_eq_fast, hsb, permP_eq_fast, hf, hnr]
  unfold desEncrypt desEncryptCore
  have hip0 : ip 0x0123456789ABCDEF#64 = 0xCC00CCFFF0AAF0AA#64 := by
    rw [ip_eq_fast]; decide
  have hsp0 : split64 0xCC00CCFFF0AAF0AA#64 = (0xCC00CCFF#32, 0xF0AAF0AA#32) := by decide
  rw [hks, hip0, hsp0]
  have hfold :
      desFeistelFold
        [ 0x1B02EFFC7072#48, 0x79AED9DBC9E5#48, 0x55FC8A42CF99#48, 0x72ADD6DB351D#48,
          0x7CEC07EB53A8#48, 0x63A53E507B2F#48, 0xEC84B7F618BC#48, 0xF78A3AC13BFB#48,
          0xE0DBEBEDE781#48, 0xB1F347BA464F#48, 0x215FD3DED386#48, 0x7571F59467E9#48,
          0x97C5D1FABA41#48, 0x5F43B7F2E73A#48, 0xBF918D3D3F0A#48, 0xCB3D8B0E17F5#48 ]
        (0xCC00CCFF#32, 0xF0AAF0AA#32) = (0x43423234#32, 0x0A4CD995#32) := by
    rw [hround _ _ 0xCC00CCFF#32 0xF0AAF0AA#32 0x7A15557A1555#48 0x5C82B597#32 0x234AA9BB#32
      0xEF4A6544#32 (by decide) (by decide) (by decide) (by decide)]
    rw [hround _ _ 0xF0AAF0AA#32 0xEF4A6544#32 0x75EA5430AA09#48 0xF8D03AAE#32 0x3CAB87A3#32
      0xCC017709#32 (by decide) (by decide) (by decide) (by decide)]
    rw [hround _ _ 0xEF4A6544#32 0xCC017709#32 0xE58002BAE853#48 0x2710E16F#32 0x4D166EB0#32
      0xA25C0BF4#32 (by decide) (by decide) (by decide) (by decide)]
    rw [hround _ _ 0xCC017709#32 0xA25C0BF4#32 0x5042F8057FA9#48 0x21ED9F3A#32 0xBB23774C#32
      0x77220045#32 (by decide) (by decide) (by decide) (by decide)]
    rw [hround _ _ 0xA25C0BF4#32 0x77220045#32 0xBAE90400020A#48 0x50C831EB#32 0x2813ADC3#32
      0x8A4FA637#32 (by decide) (by decide) (by decide) (by decide)]
    rw [hround _ _ 0x77220045#32 0x8A4FA637#32 0xC5425FD0C1AF#48 0x41F34C3D#32 0x9E45CD2C#32
      0xE967CD69#32 (by decide) (by decide) (by decide) (by decide)]
    rw [hround _ _ 0x8A4FA637#32 0xE967CD69#32 0xF52B0FE5AB53#48 0x107540AD#32 0x8C051C27#32
      0x064ABA10#32 (by decide) (by decide) (by decide) (by decide)]
    rw [hround _ _ 0xE967CD69#32 0x064ABA10#32 0x00C2555F40A0#48 0x6C187CAE#32 0x3C0E86F9#32
      0xD5694B90#32 (by decide) (by decide) (by decide) (by decide)]
    rw [hround _ _ 0x064ABA10#32 0xD5694B90#32 0x6AAB52A57CA1#48 0x110C5777#32 0x22367C6A#32
      0x247CC67A#32 (by decide) (by decide) (by decide) (by decide)]
    rw [hround _ _ 0xD5694B90#32 0x247CC67A#32 0x1083F960C3F4#48 0xDA045275#32 0x62BC9C22#32
      0xB7D5D7B2#32 (by decide) (by decide) (by decide) (by decide)]
    rw [hround _ _ 0x247CC67A#32 0xB7D5D7B2#32 0x5AFEABEAFDA5#48 0x7305D101#32 0xE104FA02#32
      0xC5783C78#32 (by decide) (by decide) (by decide) (by decide)]
    rw [hround _ _ 0xB7D5D7B2#32 0xC5783C78#32 0x60ABF01F83F1#48 0x7B8B2635#32 0xC268CFEA#32
      0x75BD1858#32 (by decide) (by decide) (by decide) (by decide)]
    rw [hround _ _ 0xC5783C78#32 0x75BD1858#32 0x3ABDFA8F02F0#48 0x9AD18B4F#32 0xDDBB2922#32
      0x18C3155A#32 (by decide) (by decide) (by decide) (by decide)]
    rw [hround _ _ 0x75BD1858#32 0x18C3155A#32 0x0F16068AAAF4#48 0x64799AF1#32 0xB7318E55#32
      0xC28C960D#32 (by decide) (by decide) (by decide) (by decide)]
    rw [hround _ _ 0x18C3155A#32 0xC28C960D#32 0xE054594AC05B#48 0xB2E88D3C#32 0x5B81276E#32
      0x43423234#32 (by decide) (by decide) (by decide) (by decide)]
    rw [hround _ _ 0xC28C960D#32 0x43423234#32 0x206A041A41A8#48 0xA7832429#32 0xC8C04F98#32
      0x0A4CD995#32 (by decide) (by decide) (by decide) (by decide)]
    rfl
  rw [hfold]
  dsimp only
  have hjoin : join64 (0x43423234#32, 0x0A4CD995#32).swap = 0x0A4CD99543423234#64 := by decide
  rw [hjoin, ipInv_eq_fast]
  decide

/-- Official FIPS-46 decryption test vector (`main.tex:315-317`). -/
theorem fips46_test_vector_decrypt :
    desDecrypt 0x133457799BBCDFF1#64 0x85E813540F0AB405#64 = 0x0123456789ABCDEF#64 := by
  rw [← fips46_test_vector_encrypt, desDecrypt_desEncrypt]

end Papers.arxiv_2607_23443
