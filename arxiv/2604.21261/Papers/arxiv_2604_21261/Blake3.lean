module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Duarte Melo, "ECCFROG522PP: An
   Enhanced 522 bit Weierstrass Elliptic Curve", arXiv:2604.21261,
   https://arxiv.org/abs/2604.21261. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Primitives.ByteString
public import Papers.arxiv_2604_21261.Params

/-!
# BLAKE3 Deterministic Parameter Derivation for ECCFROG522PP

This module specifies the single-block 64-byte BLAKE3 cryptographic hash function (O'Connor,
Aumasson, Neves, and Wilcox-O'Hearn, 2020) over `Cslib.Crypto.Byte` / `FixedBytes` and proves
that the deterministic derivation rules of Section 5 of Victor Duarte Melo, *"ECCFROG522PP: An
Enhanced 522 bit Weierstrass Elliptic Curve"* (`arXiv:2604.21261`, equations (5) and (6))
reproduce the published curve coefficient `coeffB` and base-point coordinate `basePointX` from
the public seed `ECCFrog522PP|v1` and published indices `i = 1,294,798` and `j = 0`.

## Main definitions

* `Blake3Words`: 16-word (512-bit) BLAKE3 compression state / message block.
* `blake3Compress`: the 7-round BLAKE3 compression function.
* `blake3SingleBlock64`: the 64-byte BLAKE3 XOF output for single-block messages (`≤ 64` bytes).
* `bytesToNatBE`: big-endian unsigned integer decoding of a byte list.
* `deriveCoeffB`, `deriveBasePointX`: Section 5.1 and 5.2 deterministic parameter derivation rules.

## Main results

* `blake3_empty_prefix32`: sanity check against the official BLAKE3 empty-message 32-byte vector.
* `deriveCoeffB_bounds`: `deriveCoeffB seed i ∈ [2, fieldPrime - 2]` for every seed and index.
* `deriveBasePointX_lt`: `deriveBasePointX seed j < fieldPrime` for every seed and index.
* `deriveCoeffB_eq_coeffB`: `deriveCoeffB publicSeed coeffIndex = coeffB` (Section 5.1, eq. (5)).
* `deriveBasePointX_eq_basePointX`: `deriveBasePointX publicSeed basePointIndex = basePointX`
  (Section 5.2, eq. (6)).
-/

public section

namespace Papers.arxiv_2604_21261

open Cslib.Crypto

/-- A 16-word (512-bit) block of 32-bit unsigned words used for BLAKE3 compression state and
message blocks. -/
@[ext]
structure Blake3Words where
  /-- Word 0. -/
  w0 : Nat
  /-- Word 1. -/
  w1 : Nat
  /-- Word 2. -/
  w2 : Nat
  /-- Word 3. -/
  w3 : Nat
  /-- Word 4. -/
  w4 : Nat
  /-- Word 5. -/
  w5 : Nat
  /-- Word 6. -/
  w6 : Nat
  /-- Word 7. -/
  w7 : Nat
  /-- Word 8. -/
  w8 : Nat
  /-- Word 9. -/
  w9 : Nat
  /-- Word 10. -/
  w10 : Nat
  /-- Word 11. -/
  w11 : Nat
  /-- Word 12. -/
  w12 : Nat
  /-- Word 13. -/
  w13 : Nat
  /-- Word 14. -/
  w14 : Nat
  /-- Word 15. -/
  w15 : Nat
  deriving DecidableEq

/-- The 32-bit mask `2^32 - 1`. -/
private def mask32 : Nat := 0xFFFFFFFF

/-- 32-bit right rotation on `Nat` values masked to 32 bits. -/
private def rotr32 (x n : Nat) : Nat :=
  ((x >>> n) ||| ((x <<< (32 - n)) &&& mask32)) &&& mask32

/-- The BLAKE3 quarter-round mixing function `G`. -/
private def blake3G (a b c d mx my : Nat) : Nat × Nat × Nat × Nat :=
  let a1 := (a + b + mx) &&& mask32
  let d1 := rotr32 (d ^^^ a1) 16
  let c1 := (c + d1) &&& mask32
  let b1 := rotr32 (b ^^^ c1) 12
  let a2 := (a1 + b1 + my) &&& mask32
  let d2 := rotr32 (d1 ^^^ a2) 8
  let c2 := (c1 + d2) &&& mask32
  let b2 := rotr32 (b1 ^^^ c2) 7
  (a2, b2, c2, d2)

/-- One full BLAKE3 round (four column quarter-rounds followed by four diagonal quarter-rounds). -/
def blake3Round (st m : Blake3Words) : Blake3Words :=
  let (s0, s4, s8, s12) := blake3G st.w0 st.w4 st.w8 st.w12 m.w0 m.w1
  let (s1, s5, s9, s13) := blake3G st.w1 st.w5 st.w9 st.w13 m.w2 m.w3
  let (s2, s6, s10, s14) := blake3G st.w2 st.w6 st.w10 st.w14 m.w4 m.w5
  let (s3, s7, s11, s15) := blake3G st.w3 st.w7 st.w11 st.w15 m.w6 m.w7
  let (s0, s5, s10, s15) := blake3G s0 s5 s10 s15 m.w8 m.w9
  let (s1, s6, s11, s12) := blake3G s1 s6 s11 s12 m.w10 m.w11
  let (s2, s7, s8, s13) := blake3G s2 s7 s8 s13 m.w12 m.w13
  let (s3, s4, s9, s14) := blake3G s3 s4 s9 s14 m.w14 m.w15
  ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15⟩

/-- The BLAKE3 message-word schedule permutation `[2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14,
15, 8]`. -/
def blake3Permute (m : Blake3Words) : Blake3Words :=
  ⟨m.w2, m.w6, m.w3, m.w10, m.w7, m.w0, m.w4, m.w13,
    m.w1, m.w11, m.w12, m.w5, m.w9, m.w14, m.w15, m.w8⟩

/-- The BLAKE3 7-round compression function returning the full 16-word (64-byte) output block for
an arbitrary chaining value `(cv0..cv7)`, message block `m`, 64-bit counter `counter`, byte
length `blockLen`, and domain flags `flags`. -/
def blake3Compress (cv0 cv1 cv2 cv3 cv4 cv5 cv6 cv7 : Nat) (m : Blake3Words)
    (counter blockLen flags : Nat) : Blake3Words :=
  let st0 : Blake3Words :=
    ⟨cv0, cv1, cv2, cv3, cv4, cv5, cv6, cv7,
      0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
      counter &&& mask32, (counter >>> 32) &&& mask32, blockLen &&& mask32, flags &&& mask32⟩
  let st1 := blake3Round st0 m
  let m1 := blake3Permute m
  let st2 := blake3Round st1 m1
  let m2 := blake3Permute m1
  let st3 := blake3Round st2 m2
  let m3 := blake3Permute m2
  let st4 := blake3Round st3 m3
  let m4 := blake3Permute m3
  let st5 := blake3Round st4 m4
  let m5 := blake3Permute m4
  let st6 := blake3Round st5 m5
  let m6 := blake3Permute m5
  let st7 := blake3Round st6 m6
  ⟨st7.w0 ^^^ st7.w8, st7.w1 ^^^ st7.w9, st7.w2 ^^^ st7.w10, st7.w3 ^^^ st7.w11,
    st7.w4 ^^^ st7.w12, st7.w5 ^^^ st7.w13, st7.w6 ^^^ st7.w14, st7.w7 ^^^ st7.w15,
    st7.w8 ^^^ cv0, st7.w9 ^^^ cv1, st7.w10 ^^^ cv2, st7.w11 ^^^ cv3,
    st7.w12 ^^^ cv4, st7.w13 ^^^ cv5, st7.w14 ^^^ cv6, st7.w15 ^^^ cv7⟩

/-- Zero-pad a byte list to 64 bytes and parse it as 16 little-endian 32-bit words. -/
def bytesToBlake3Words (bs : List Byte) : Blake3Words :=
  let g (i : Nat) : Nat := (bs.getD i ⟨0, by decide⟩).val
  let w (i : Nat) : Nat :=
    g (4 * i) ||| (g (4 * i + 1) <<< 8) ||| (g (4 * i + 2) <<< 16) ||| (g (4 * i + 3) <<< 24)
  ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10, w 11, w 12, w 13, w 14, w 15⟩

/-- Serialize a 32-bit word into 4 little-endian bytes. -/
private def wordToBytesLE (w : Nat) : List Byte :=
  [⟨w % 256, Nat.mod_lt _ (by decide)⟩,
   ⟨(w >>> 8) % 256, Nat.mod_lt _ (by decide)⟩,
   ⟨(w >>> 16) % 256, Nat.mod_lt _ (by decide)⟩,
   ⟨(w >>> 24) % 256, Nat.mod_lt _ (by decide)⟩]

/-- Serialize a 16-word BLAKE3 output block into 64 bytes (little-endian per 32-bit word). -/
def blake3WordsToBytes (st : Blake3Words) : List Byte :=
  wordToBytesLE st.w0 ++ wordToBytesLE st.w1 ++ wordToBytesLE st.w2 ++ wordToBytesLE st.w3 ++
  wordToBytesLE st.w4 ++ wordToBytesLE st.w5 ++ wordToBytesLE st.w6 ++ wordToBytesLE st.w7 ++
  wordToBytesLE st.w8 ++ wordToBytesLE st.w9 ++ wordToBytesLE st.w10 ++ wordToBytesLE st.w11 ++
  wordToBytesLE st.w12 ++ wordToBytesLE st.w13 ++ wordToBytesLE st.w14 ++ wordToBytesLE st.w15

/-- Every serialized 16-word BLAKE3 output block has length 64 bytes. -/
@[simp] theorem length_blake3WordsToBytes (st : Blake3Words) :
    (blake3WordsToBytes st).length = 64 := by
  simp [blake3WordsToBytes, wordToBytesLE]

/-- Raw 16-word BLAKE3 compression output for a single-block message (`msg.length ≤ 64`), using
the standard IV and flags `CHUNK_START | CHUNK_END | ROOT = 11`. -/
def blake3SingleBlockWords (msg : List Byte) : Blake3Words :=
  blake3Compress
    0x6A09E667 0xBB67AE85 0x3C6EF372 0xA54FF53A
    0x510E527F 0x9B05688C 0x1F83D9AB 0x5BE0CD19
    (bytesToBlake3Words msg) 0 msg.length 11

/-- The 64-byte BLAKE3 digest for a single-block message (`msg.length ≤ 64`), using the standard
IV and flags `CHUNK_START | CHUNK_END | ROOT = 11`. -/
def blake3SingleBlock64 (msg : List Byte) : FixedBytes 64 :=
  FixedBytes.ofListExact (blake3WordsToBytes (blake3SingleBlockWords msg))
    (length_blake3WordsToBytes _)

/-- The list view of `blake3SingleBlock64` equals the 64 serialized bytes of
`blake3SingleBlockWords`. -/
@[simp] theorem blake3SingleBlock64_toList (msg : List Byte) :
    (blake3SingleBlock64 msg).toList = blake3WordsToBytes (blake3SingleBlockWords msg) :=
  FixedBytes.toList_ofListExact _ _

/-- Decode a byte list as an unsigned big-endian natural number. -/
def bytesToNatBE (bs : List Byte) : Nat :=
  bs.foldl (fun acc b ↦ acc * 256 + b.val) 0

/-- Interpret the 64-byte BLAKE3 digest of a single-block message as a big-endian natural
number. -/
def blake3SingleBlock64Nat (msg : List Byte) : Nat :=
  bytesToNatBE (blake3SingleBlock64 msg).toList

/-- The big-endian integer digest equals `bytesToNatBE` of the serialized output words. -/
theorem blake3SingleBlock64Nat_eq (msg : List Byte) :
    blake3SingleBlock64Nat msg =
      bytesToNatBE (blake3WordsToBytes (blake3SingleBlockWords msg)) := by
  rw [blake3SingleBlock64Nat, blake3SingleBlock64_toList]

/-- Encode an ASCII string as a list of `Cslib.Crypto.Byte` values. -/
def stringToBytes (s : String) : List Byte :=
  s.toList.map fun c ↦ ⟨c.toNat % 256, Nat.mod_lt _ (by decide)⟩

/-- Helper encoding a positive natural number into big-endian ASCII decimal digit bytes. -/
private def natToDecimalBytesAux (fuel n : Nat) (acc : List Byte) : List Byte :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    if n == 0 then acc
    else
      let d : Byte := ⟨48 + n % 10, by omega⟩
      natToDecimalBytesAux fuel' (n / 10) (d :: acc)

/-- Standard ASCII decimal byte encoding of a natural number (`0 ↦ "0"`, `1294798 ↦ "1294798"`). -/
def natToDecimalBytes (n : Nat) : List Byte :=
  if n == 0 then [⟨48, by decide⟩]
  else natToDecimalBytesAux (n + 1) n []

/-- Deterministic derivation rule for the curve coefficient `b` (Section 5.1, eq. (5)):
`b = (BLAKE3(seed || "|b|" || i) mod (p - 3)) + 2`. -/
def deriveCoeffB (seed : String) (i : Nat) : Nat :=
  let input := stringToBytes (seed ++ "|b|") ++ natToDecimalBytes i
  (blake3SingleBlock64Nat input % (fieldPrime - 3)) + 2

/-- Deterministic derivation rule for the base point coordinate `G_x` (Section 5.2, eq. (6)):
`G_x = BLAKE3(seed || "|G|" || j) mod p`. -/
def deriveBasePointX (seed : String) (j : Nat) : Nat :=
  let input := stringToBytes (seed ++ "|G|") ++ natToDecimalBytes j
  blake3SingleBlock64Nat input % fieldPrime

/-- Sanity check against the official BLAKE3 32-byte test vector on the empty input `""`:
`af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262`. -/
theorem blake3_empty_test_vector :
    bytesToNatBE ((blake3SingleBlock64 []).toList.take 32) =
      0xaf1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262 := by
  rw [blake3SingleBlock64_toList]
  decide +kernel

/-- The deterministic coefficient derivation constrains every candidate `b` to the interval
`[2, p - 2]` (Section 5.1, `main.tex:193`). -/
theorem deriveCoeffB_bounds (seed : String) (i : Nat) :
    2 ≤ deriveCoeffB seed i ∧ deriveCoeffB seed i ≤ fieldPrime - 2 := by
  have hp : 3 < fieldPrime := by decide +kernel
  have hlt :
      blake3SingleBlock64Nat (stringToBytes (seed ++ "|b|") ++ natToDecimalBytes i) %
          (fieldPrime - 3) < fieldPrime - 3 :=
    Nat.mod_lt _ (by omega)
  dsimp only [deriveCoeffB]
  omega

/-- The deterministic base point `x`-coordinate derivation always produces a residue strictly
below `fieldPrime` (Section 5.2, eq. (6)). -/
theorem deriveBasePointX_lt (seed : String) (j : Nat) :
    deriveBasePointX seed j < fieldPrime := by
  have hp : 0 < fieldPrime := by decide +kernel
  exact Nat.mod_lt _ hp

/-- The published curve coefficient `coeffB` is reproduced by the Section 5.1 BLAKE3 rule from
`publicSeed = "ECCFrog522PP|v1"` at `coeffIndex = 1,294,798` (`main.tex:190`). -/
theorem deriveCoeffB_eq_coeffB :
    deriveCoeffB publicSeed coeffIndex = coeffB := by
  rw [deriveCoeffB, blake3SingleBlock64Nat_eq]
  decide +kernel

/-- The published base point coordinate `basePointX` is reproduced by the Section 5.2 BLAKE3 rule
from `publicSeed = "ECCFrog522PP|v1"` at `basePointIndex = 0` (`main.tex:199`). -/
theorem deriveBasePointX_eq_basePointX :
    deriveBasePointX publicSeed basePointIndex = basePointX := by
  rw [deriveBasePointX, blake3SingleBlock64Nat_eq]
  decide +kernel

end Papers.arxiv_2604_21261
