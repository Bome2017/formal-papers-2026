module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Duarte Melo, "FrogBard-512: Design
   and Experimental Evaluation of a Four-Voice Permutation-Based Hash Function",
   arXiv:2606.21779, https://arxiv.org/abs/2606.21779. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.BitVec
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# FrogBard-512 Core Types, Encodings, and Deterministic Constant Generators

This module formalizes the state layout, little-endian word serialization, public seed phrases,
and deterministic constant-generation primitives of FrogBard-512 from Sections 2 and 3 of
Victor Duarte Melo, *FrogBard-512: Design and Experimental Evaluation of a Four-Voice
Permutation-Based Hash Function* (`arXiv:2606.21779`, `main.tex:101-199, 228-242`).

## Main definitions

* `Papers.arxiv_2606_21779.Word`, `Byte`, `Voice`, `State`, `Block128`, `Digest`:
  the 64-bit word carrier `W = ZMod (2 ^ 64) ≃ BitVec 64`, 8-bit byte, 8-lane voice,
  4-voice 2048-bit state (1024-bit rate + 1024-bit capacity), 128-byte sequential block,
  and 64-byte (512-bit) digest.
* `le64`, `toLe64Bytes`, `le64Equiv`: little-endian 8-byte to 64-bit word encoding
  (`main.tex:143-146`) and its exact inverse.
* `publicPhrases`, `mix64`, `splitMix64State`, `splitMix64Mix`, `splitMix64Step`:
  the four public ASCII seed phrases, the `Mix64` recurrence (`main.tex:180-190`),
  and the SplitMix64 generator (`main.tex:192-198`).
* `sigma0`, `roundConstTransform`, `RoundConstants`: the `FROGBARD` constant and round-constant
  transformation (`main.tex:228-238`).

## Main results

* `wordEquivZMod`: ring isomorphism `BitVec 64 ≃+* ZMod (2 ^ 64)` realizing `W = ℤ/2⁶⁴ℤ`.
* `toLe64Bytes_le64`, `le64_toLe64Bytes`: exact round-trip bijectivity of `LE64`.
* `le64_eq_sum`: `le64` agrees with the positional sum `∑ i : Fin 8, b_i * 2^(8*i)`.
* `stateEquivRateCapacity`, `stateEquivBits`, `digestEquivBits`: canonical bit-level equivalences
  confirming the 2048-bit state, 1024-bit rate/capacity split, and 512-bit digest.
* `splitMix64StateEquiv`, `splitMix64MixEquiv`: exact invertibility and bijectivity of the
  SplitMix64 state transition and output finalizer on `Word`.
* `roundConstTransform_involutive`, `card_roundConst_indices`: each round-constant transform is
  an involution in the stream word, and the round-constant table indexes 512 words.
-/

public section

namespace Papers.arxiv_2606_21779

open Cslib

/-! ### Core state and word types (`§2.1`, `main.tex:103-148`) -/

/-- A 64-bit word, representing `W = ℤ/2⁶⁴ℤ` equipped with modular arithmetic and bitwise ops. -/
public abbrev Word := BitVec 64

/-- An 8-bit byte. -/
public abbrev Byte := BitVec 8

/-- A 512-bit voice consisting of eight 64-bit lanes. -/
public abbrev Voice := Fin 8 → Word

/-- The 2048-bit FrogBard-512 internal state: four 512-bit voices `(V₀, V₁, V₂, V₃)`. -/
public abbrev State := Fin 4 → Voice

/-- A 128-byte (1024-bit) sequential message block. -/
public abbrev Block128 := Fin 128 → Byte

/-- A 64-byte (512-bit) hash digest. -/
public abbrev Digest := Fin 64 → Byte

/-- A 1024-bit rate or capacity half-state consisting of two 512-bit voices. -/
public abbrev HalfState := Fin 2 → Voice

/-- Ring isomorphism identifying `Word = BitVec 64` with `ℤ/2⁶⁴ℤ` (`main.tex:105-107`). -/
def wordEquivZMod : Word ≃+* ZMod (2 ^ 64) where
  toFun w := (w.toNat : ZMod (2 ^ 64))
  invFun z := BitVec.ofNat 64 z.val
  left_inv w := by
    apply BitVec.eq_of_toNat_eq
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt w.isLt]
  right_inv z := by
    simp [BitVec.toNat_ofNat]
  map_mul' x y := by
    simp [BitVec.toNat_mul, Nat.cast_mul]
  map_add' x y := by
    simp [BitVec.toNat_add, Nat.cast_add]

/-- The 1024-bit rate portion `(V₀, V₁)` of the FrogBard-512 state (`main.tex:113`). -/
@[expose] def stateRate (V : State) : HalfState :=
  fun i ↦ V ⟨i.val, by omega⟩

theorem stateRate_apply (V : State) (i : Fin 2) (l : Fin 8) :
    stateRate V i l = V ⟨i.val, by omega⟩ l := rfl

/-- The 1024-bit capacity portion `(V₂, V₃)` of the FrogBard-512 state (`main.tex:113`). -/
@[expose] def stateCapacity (V : State) : HalfState :=
  fun i ↦ V ⟨i.val + 2, by omega⟩

theorem stateCapacity_apply (V : State) (i : Fin 2) (l : Fin 8) :
    stateCapacity V i l = V ⟨i.val + 2, by omega⟩ l := rfl

/-- Reassemble a FrogBard-512 state from its 1024-bit rate and 1024-bit capacity halves. -/
@[expose] def stateOfRateCapacity (rc : HalfState × HalfState) : State :=
  fun v ↦ if hv : v.val < 2 then rc.1 ⟨v.val, hv⟩ else rc.2 ⟨v.val - 2, by omega⟩

/-- The FrogBard-512 state decomposes equivalently into 1024-bit rate and 1024-bit capacity. -/
def stateEquivRateCapacity : State ≃ HalfState × HalfState where
  toFun V := (stateRate V, stateCapacity V)
  invFun := stateOfRateCapacity
  left_inv V := by
    funext v l
    fin_cases v <;> rfl
  right_inv rc := by
    apply Prod.ext <;> funext i l <;> fin_cases i <;> rfl

/-- Extract bit `k` of a 1024-bit half-state (voice `k / 512`, lane `(k % 512) / 64`,
bit `k % 64`). -/
@[expose] def halfStateToBits (H : HalfState) : BitString 1024 :=
  fun k ↦ (H ⟨k.val / 512, by omega⟩ ⟨(k.val % 512) / 64, by omega⟩).getLsbD (k.val % 64)

theorem halfStateToBits_apply (H : HalfState) (k : Fin 1024) :
    halfStateToBits H k =
      (H ⟨k.val / 512, by omega⟩ ⟨(k.val % 512) / 64, by omega⟩).getLsbD (k.val % 64) := rfl

/-- Pack 1024 bits into a two-voice half-state. -/
@[expose] def halfStateOfBits (bits : BitString 1024) : HalfState :=
  fun v l ↦ BitString.equivBitVec fun b : Fin 64 ↦ bits ⟨512 * v.val + 64 * l.val + b.val, by omega⟩

/-- Equivalence between a two-voice half-state and `BitString 1024` (1024 bits). -/
def halfStateEquivBits : HalfState ≃ BitString 1024 where
  toFun := halfStateToBits
  invFun := halfStateOfBits
  left_inv H := by
    funext v l
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    rw [halfStateOfBits, BitString.getLsbD_equivBitVec _ ⟨b, hb⟩]
    simp only [halfStateToBits]
    have h1 : (512 * v.val + 64 * l.val + b) / 512 = v.val := by omega
    have h2 : (512 * v.val + 64 * l.val + b) % 512 / 64 = l.val := by omega
    have h3 : (512 * v.val + 64 * l.val + b) % 64 = b := by omega
    simp [h1, h2, h3]
  right_inv bits := by
    funext k
    simp only [halfStateToBits, halfStateOfBits]
    rw [BitString.getLsbD_equivBitVec _ ⟨k.val % 64, Nat.mod_lt _ (by decide)⟩]
    congr 1
    ext
    dsimp
    omega

/-- Pack 2048 bits into a FrogBard-512 state. -/
@[expose] def stateOfBits (bits : BitString 2048) : State :=
  fun v l ↦ BitString.equivBitVec fun b : Fin 64 ↦ bits ⟨512 * v.val + 64 * l.val + b.val, by omega⟩

/-- Unpack a FrogBard-512 state into 2048 bits. -/
@[expose] def stateToBits (V : State) : BitString 2048 :=
  fun k ↦ (V ⟨k.val / 512, by omega⟩ ⟨(k.val % 512) / 64, by omega⟩).getLsbD (k.val % 64)

/-- Equivalence confirming the 2048-bit state representation (`main.tex:113, 308`). -/
def stateEquivBits : State ≃ BitString 2048 where
  toFun := stateToBits
  invFun := stateOfBits
  left_inv V := by
    funext v l
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    rw [stateOfBits, BitString.getLsbD_equivBitVec _ ⟨b, hb⟩]
    simp only [stateToBits]
    have h1 : (512 * v.val + 64 * l.val + b) / 512 = v.val := by omega
    have h2 : (512 * v.val + 64 * l.val + b) % 512 / 64 = l.val := by omega
    have h3 : (512 * v.val + 64 * l.val + b) % 64 = b := by omega
    simp [h1, h2, h3]
  right_inv bits := by
    funext k
    simp only [stateToBits, stateOfBits]
    rw [BitString.getLsbD_equivBitVec _ ⟨k.val % 64, Nat.mod_lt _ (by decide)⟩]
    congr 1
    ext
    dsimp
    omega

/-- Equivalence confirming that a 64-byte digest carries exactly 512 bits (`main.tex:113, 130`). -/
def digestEquivBits : Digest ≃ BitString 512 where
  toFun d k := (d ⟨k.val / 8, by omega⟩).getLsbD (k.val % 8)
  invFun bits i := BitString.equivBitVec fun b : Fin 8 ↦ bits ⟨8 * i.val + b.val, by omega⟩
  left_inv d := by
    funext i
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    rw [BitString.getLsbD_equivBitVec _ ⟨b, hb⟩]
    have h1 : (8 * i.val + b) / 8 = i.val := by omega
    have h2 : (8 * i.val + b) % 8 = b := by omega
    simp [h1, h2]
  right_inv bits := by
    funext k
    dsimp only
    rw [BitString.getLsbD_equivBitVec _ ⟨k.val % 8, Nat.mod_lt _ (by decide)⟩]
    congr 1
    ext
    dsimp
    omega

/-! ### Little-endian 64-bit word, voice, and 128-byte block encodings (`§2.1`) -/

/-- Little-endian decoding of eight bytes into a 64-bit word (`main.tex:143-146`):
`LE64(b₀, ..., b₇) = ∑_{i=0}^{7} b_i * 2^(8*i)`. -/
@[expose] def le64 (b : Fin 8 → Byte) : Word :=
  BitVec.ofNat 64 (∑ i : Fin 8, (b i).toNat * 2 ^ (8 * i.val))

/-- Little-endian serialization of a 64-bit word into eight bytes. -/
@[expose] def toLe64Bytes (w : Word) : Fin 8 → Byte :=
  fun i ↦ BitVec.ofNat 8 (w.toNat / 2 ^ (8 * i.val))

/-- Convert a list of 8 bytes into a little-endian 64-bit word (zero-padding if short). -/
@[expose] def le64List (bs : List Byte) : Word :=
  le64 fun i ↦ bs.getD i.val 0#8

/-- Serialize a 64-bit word to an 8-element little-endian byte list. -/
@[expose] def toLe64List (w : Word) : List Byte :=
  List.ofFn (toLe64Bytes w)

@[simp]
theorem length_toLe64List (w : Word) : (toLe64List w).length = 8 := by
  simp [toLe64List]

private theorem sum_le64_lt (b : Fin 8 → Byte) :
    (∑ i : Fin 8, (b i).toNat * 2 ^ (8 * i.val)) < 2 ^ 64 := by
  have hb : ∀ i : Fin 8, (b i).toNat ≤ 255 := fun i ↦ Nat.le_pred_of_lt (b i).isLt
  calc ∑ i : Fin 8, (b i).toNat * 2 ^ (8 * i.val)
      ≤ ∑ i : Fin 8, 255 * 2 ^ (8 * i.val) :=
        Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (hb i)
    _ < 2 ^ 64 := by decide

private theorem toNat_le64 (b : Fin 8 → Byte) :
    (le64 b).toNat = ∑ i : Fin 8, (b i).toNat * 2 ^ (8 * i.val) := by
  simp only [le64, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (sum_le64_lt b)

private theorem le64_div_mod (b : Fin 8 → Byte) (k : Fin 8) :
    (∑ i : Fin 8, (b i).toNat * 2 ^ (8 * i.val)) / 2 ^ (8 * k.val) % 256 = (b k).toNat := by
  have h0 := (b 0).isLt; have h1 := (b 1).isLt; have h2 := (b 2).isLt; have h3 := (b 3).isLt
  have h4 := (b 4).isLt; have h5 := (b 5).isLt; have h6 := (b 6).isLt; have h7 := (b 7).isLt
  simp only [Fin.sum_univ_eight, Fin.val_zero, Fin.val_one, Fin.val_two]
  fin_cases k <;> dsimp <;> omega

/-- Little-endian serialization followed by `le64` recovers the original 64-bit word. -/
@[simp]
theorem le64_toLe64Bytes (w : Word) : le64 (toLe64Bytes w) = w := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_le64]
  have hw := w.isLt
  simp only [toLe64Bytes, BitVec.toNat_ofNat, Fin.sum_univ_eight]
  dsimp
  omega

/-- `le64` followed by little-endian serialization recovers the original eight bytes. -/
@[simp]
theorem toLe64Bytes_le64 (b : Fin 8 → Byte) : toLe64Bytes (le64 b) = b := by
  funext k
  apply BitVec.eq_of_toNat_eq
  simp only [toLe64Bytes, toNat_le64, BitVec.toNat_ofNat]
  exact le64_div_mod b k

/-- Little-endian encoding is a bijection between 8-byte tuples and 64-bit words. -/
def le64Equiv : (Fin 8 → Byte) ≃ Word where
  toFun := le64
  invFun := toLe64Bytes
  left_inv := toLe64Bytes_le64
  right_inv := le64_toLe64Bytes

/-- `toLe64List` is injective on 64-bit words. -/
theorem toLe64List_injective : Function.Injective toLe64List := by
  intro x y h
  have hfn : toLe64Bytes x = toLe64Bytes y := List.ofFn_injective h
  exact le64Equiv.symm.injective hfn

/-- Serialize a 512-bit voice into 64 bytes little endian (`main.tex:343`). -/
@[expose] def voiceToDigest (V : Voice) : Digest :=
  fun i ↦ toLe64Bytes (V ⟨i.val / 8, by omega⟩) ⟨i.val % 8, by omega⟩

/-- Deserialize 64 bytes little endian into a 512-bit voice. -/
@[expose] def digestToVoice (d : Digest) : Voice :=
  fun l ↦ le64 fun j ↦ d ⟨8 * l.val + j.val, by omega⟩

@[simp]
theorem digestToVoice_voiceToDigest (V : Voice) : digestToVoice (voiceToDigest V) = V := by
  funext l
  have h : (fun j : Fin 8 ↦ voiceToDigest V ⟨8 * l.val + j.val, by omega⟩) =
      toLe64Bytes (V l) := by
    funext j
    simp only [voiceToDigest]
    have h1 : (8 * l.val + j.val) / 8 = l.val := by omega
    have h2 : (8 * l.val + j.val) % 8 = j.val := by omega
    simp [h1, h2]
  simp [digestToVoice, h]

@[simp]
theorem voiceToDigest_digestToVoice (d : Digest) : voiceToDigest (digestToVoice d) = d := by
  funext i
  simp only [voiceToDigest, digestToVoice, toLe64Bytes_le64]
  congr 1
  ext
  dsimp
  omega

/-- Little-endian serialization is a bijection between a 512-bit voice and a 64-byte digest. -/
def voiceEquivDigest : Voice ≃ Digest where
  toFun := voiceToDigest
  invFun := digestToVoice
  left_inv := digestToVoice_voiceToDigest
  right_inv := voiceToDigest_digestToVoice

/-- Decode a 128-byte sequential block into the 1024-bit rate half-state (`main.tex:317-323`). -/
@[expose] def block128ToRate (B : Block128) : HalfState :=
  fun v l ↦ le64 fun j ↦ B ⟨64 * v.val + 8 * l.val + j.val, by omega⟩

/-- Encode a 1024-bit rate half-state as a 128-byte block little endian. -/
@[expose] def rateToBlock128 (R : HalfState) : Block128 :=
  fun i ↦ toLe64Bytes (R ⟨i.val / 64, by omega⟩ ⟨(i.val % 64) / 8, by omega⟩)
    ⟨i.val % 8, by omega⟩

@[simp]
theorem block128ToRate_rateToBlock128 (R : HalfState) :
    block128ToRate (rateToBlock128 R) = R := by
  funext v l
  have h : (fun j : Fin 8 ↦ rateToBlock128 R ⟨64 * v.val + 8 * l.val + j.val, by omega⟩) =
      toLe64Bytes (R v l) := by
    funext j
    simp only [rateToBlock128]
    have h1 : (64 * v.val + 8 * l.val + j.val) / 64 = v.val := by omega
    have h2 : (64 * v.val + 8 * l.val + j.val) % 64 / 8 = l.val := by omega
    have h3 : (64 * v.val + 8 * l.val + j.val) % 8 = j.val := by omega
    simp [h1, h2, h3]
  simp [block128ToRate, h]

@[simp]
theorem rateToBlock128_block128ToRate (B : Block128) :
    rateToBlock128 (block128ToRate B) = B := by
  funext i
  simp only [rateToBlock128, block128ToRate, toLe64Bytes_le64]
  congr 1
  ext
  dsimp
  omega

/-- Little-endian block decoding is a bijection between 128-byte blocks and 1024-bit rates. -/
def block128EquivRate : Block128 ≃ HalfState where
  toFun := block128ToRate
  invFun := rateToBlock128
  left_inv := rateToBlock128_block128ToRate
  right_inv := block128ToRate_rateToBlock128

/-! ### Public seed phrases, `Mix64`, and `SplitMix64` (`§3.1–3.2`, `main.tex:170-199`) -/

/-- Convert an ASCII string into its list of bytes. -/
@[expose] def asciiBytes (s : String) : List Byte :=
  s.toList.map fun c ↦ BitVec.ofNat 8 c.toNat

/-- The four public ASCII seed phrases (`§3.1`, `main.tex:171-177`). -/
@[expose] def publicPhrases : Fin 4 → List Byte
  | ⟨0, _⟩ => asciiBytes "Libertas per Croack!"
  | ⟨1, _⟩ => asciiBytes "Presunto"
  | ⟨2, _⟩ => asciiBytes "Floquinha"
  | ⟨3, _⟩ => asciiBytes "In Frog we Trust!"

/-- Initial state constant in `Mix64` (`main.tex:183`). -/
@[expose] def mix64Init : Word := 1469598103934665603#64

/-- Multiplier constant in `Mix64` (`main.tex:184-188`). -/
@[expose] def mix64Prime : Word := 1099511628211#64

/-- One byte absorption step of `Mix64`: `h ↦ (h ⊕ b) * 1099511628211` mod `2⁶⁴`. -/
@[expose] def mix64ByteStep (h : Word) (b : Byte) : Word :=
  (h ^^^ b.zeroExtend 64) * mix64Prime

/-- The deterministic `Mix64(D, P, c)` mixer (`§3.2`, `main.tex:180-190`). -/
@[expose] def mix64 (D P : List Byte) (c : Word) : Word :=
  let h₁ := D.foldl mix64ByteStep mix64Init
  let h₂ := mix64ByteStep h₁ 0#8
  let h₃ := P.foldl mix64ByteStep h₂
  (toLe64List c).foldl mix64ByteStep h₃

/-- SplitMix64 state increment `s' = s ⊞ 0x9e3779b97f4a7c15` (`main.tex:194`). -/
@[expose] def splitMix64State (s : Word) : Word :=
  s + 0x9e3779b97f4a7c15#64

/-- Exact inverse of `splitMix64State`. -/
@[expose] def splitMix64StateInv (s' : Word) : Word :=
  s' - 0x9e3779b97f4a7c15#64

/-- SplitMix64 output finalizer (`main.tex:195-197`). -/
@[expose] def splitMix64Mix (s' : Word) : Word :=
  let z₁ := (s' ^^^ (s' >>> 30)) * 0xbf58476d1ce4e5b9#64
  let z₂ := (z₁ ^^^ (z₁ >>> 27)) * 0x94d049bb133111eb#64
  z₂ ^^^ (z₂ >>> 31)

/-- Exact inverse of `x ↦ x ⊕ (x >>> k)` on 64-bit words for any shift `k ≥ 22`
(since `3 * k ≥ 64`, two self-compositions at shifts `k` and `2 * k` recover `x`). -/
@[expose] def unXorShiftR (k : ℕ) (y : Word) : Word :=
  let u := y ^^^ (y >>> k)
  u ^^^ (u >>> (2 * k))

/-- Exact inverse of `splitMix64Mix`, using the modular inverses of the odd multipliers
mod `2⁶⁴`. -/
@[expose] def splitMix64MixInv (z₃ : Word) : Word :=
  let z₂ := unXorShiftR 31 z₃
  let z₁ := unXorShiftR 27 (z₂ * 0x319642b2d24d8ec3#64)
  unXorShiftR 30 (z₁ * 0x96de1b173f119089#64)

/-- Full SplitMix64 step returning `(nextState, outputWord)`. -/
@[expose] def splitMix64Step (s : Word) : Word × Word :=
  let s' := splitMix64State s
  (s', splitMix64Mix s')

private theorem getLsbD_eq_false_of_ge {w : ℕ} (x : BitVec w) {j : ℕ} (hj : w ≤ j) :
    x.getLsbD j = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hj))

private theorem unXorShiftR_left_inv {k : ℕ} (hk : 64 ≤ 3 * k) (x : Word) :
    unXorShiftR k (x ^^^ (x >>> k)) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [unXorShiftR, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
  have hkk : k + (k + i) = 2 * k + i := by omega
  have h3a : 64 ≤ k + (2 * k + i) := by omega
  have h4 : 64 ≤ k + (k + (2 * k + i)) := by omega
  rw [hkk, getLsbD_eq_false_of_ge x h3a, getLsbD_eq_false_of_ge x h4]
  cases x.getLsbD i <;> cases x.getLsbD (k + i) <;> cases x.getLsbD (2 * k + i) <;> rfl

private theorem unXorShiftR_right_inv {k : ℕ} (hk : 64 ≤ 3 * k) (y : Word) :
    let x := unXorShiftR k y
    x ^^^ (x >>> k) = y := by
  dsimp only
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [unXorShiftR, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
  have hkk : k + (k + i) = 2 * k + i := by omega
  have h3a : 64 ≤ k + (2 * k + i) := by omega
  have h3b : 64 ≤ 2 * k + (k + i) := by omega
  have h4 : 64 ≤ k + (2 * k + (k + i)) := by omega
  rw [hkk, getLsbD_eq_false_of_ge y h3a, getLsbD_eq_false_of_ge y h3b,
    getLsbD_eq_false_of_ge y h4]
  cases y.getLsbD i <;> cases y.getLsbD (k + i) <;> cases y.getLsbD (2 * k + i) <;> rfl

private theorem splitMix64_mul1_inv :
    (0xbf58476d1ce4e5b9#64 : Word) * 0x96de1b173f119089#64 = 1#64 := by
  decide

private theorem splitMix64_mul2_inv :
    (0x94d049bb133111eb#64 : Word) * 0x319642b2d24d8ec3#64 = 1#64 := by
  decide

/-- `splitMix64StateInv` is the left inverse of `splitMix64State`. -/
@[simp]
theorem splitMix64StateInv_splitMix64State (s : Word) :
    splitMix64StateInv (splitMix64State s) = s := by
  simp [splitMix64StateInv, splitMix64State, BitVec.add_sub_cancel]

/-- `splitMix64StateInv` is the right inverse of `splitMix64State`. -/
@[simp]
theorem splitMix64State_splitMix64StateInv (s' : Word) :
    splitMix64State (splitMix64StateInv s') = s' := by
  simp [splitMix64StateInv, splitMix64State, BitVec.sub_add_cancel]

/-- The SplitMix64 state increment is a bijection on `Word`. -/
def splitMix64StateEquiv : Word ≃ Word where
  toFun := splitMix64State
  invFun := splitMix64StateInv
  left_inv := splitMix64StateInv_splitMix64State
  right_inv := splitMix64State_splitMix64StateInv

/-- `splitMix64MixInv` is the exact left inverse of `splitMix64Mix`. -/
@[simp]
theorem splitMix64MixInv_splitMix64Mix (s' : Word) :
    splitMix64MixInv (splitMix64Mix s') = s' := by
  simp only [splitMix64MixInv, splitMix64Mix]
  rw [unXorShiftR_left_inv (by omega), BitVec.mul_assoc, splitMix64_mul2_inv, BitVec.mul_one]
  rw [unXorShiftR_left_inv (by omega), BitVec.mul_assoc, splitMix64_mul1_inv, BitVec.mul_one]
  exact unXorShiftR_left_inv (by omega) s'

/-- `splitMix64MixInv` is the exact right inverse of `splitMix64Mix`. -/
@[simp]
theorem splitMix64Mix_splitMix64MixInv (z₃ : Word) :
    splitMix64Mix (splitMix64MixInv z₃) = z₃ := by
  simp only [splitMix64Mix, splitMix64MixInv]
  rw [unXorShiftR_right_inv (by omega), BitVec.mul_assoc, BitVec.mul_comm _ 0xbf58476d1ce4e5b9#64,
    splitMix64_mul1_inv, BitVec.mul_one]
  rw [unXorShiftR_right_inv (by omega), BitVec.mul_assoc, BitVec.mul_comm _ 0x94d049bb133111eb#64,
    splitMix64_mul2_inv, BitVec.mul_one]
  exact unXorShiftR_right_inv (by omega) z₃

/-- The SplitMix64 output finalizer is a bijection on `Word`. -/
def splitMix64MixEquiv : Word ≃ Word where
  toFun := splitMix64Mix
  invFun := splitMix64MixInv
  left_inv := splitMix64MixInv_splitMix64Mix
  right_inv := splitMix64Mix_splitMix64MixInv

/-! ### Round constants and `σ₀` (`§3.4`, `main.tex:228-242`) -/

/-- The public seed constant `σ₀ = 0x46524f4742415244`, spelling ASCII `"FROGBARD"`
(`main.tex:231-232`). -/
@[expose] def sigma0 : Word := 0x46524f4742415244#64

/-- Big-endian 8-byte serialization of a 64-bit word (used to inspect ASCII magic constants). -/
@[expose] def toBe64List (w : Word) : List Byte :=
  (toLe64List w).reverse

/-- The big-endian bytes of `sigma0` spell the exact ASCII string `"FROGBARD"` (`main.tex:232`). -/
theorem toBe64List_sigma0 : toBe64List sigma0 = asciiBytes "FROGBARD" := by
  decide

/-- Round-constant mixing mask for round `r`, voice `v`, lane `ℓ` (`main.tex:235-237`). -/
@[expose] def roundConstMask (r : Fin 16) (v : Fin 4) (l : Fin 8) : Word :=
  (0x9e3779b97f4a7c15#64 * BitVec.ofNat 64 (r.val + 1)) ^^^
    ((0xd1b54a32d192ed03#64 * BitVec.ofNat 64 (v.val + 1)).rotateLeft (l.val + 1))

/-- Round-constant transformation `RC_{r,v,ℓ}` applied to a SplitMix64 stream word `x`
(`main.tex:235-237`). -/
@[expose] def roundConstTransform (r : Fin 16) (v : Fin 4) (l : Fin 8) (x : Word) : Word :=
  x ^^^ roundConstMask r v l

/-- The round-constant transformation is an involution (hence bijective) in the stream word `x`. -/
theorem roundConstTransform_involutive (r : Fin 16) (v : Fin 4) (l : Fin 8) :
    Function.Involutive (roundConstTransform r v l) := by
  intro x
  simp [roundConstTransform, BitVec.xor_assoc]

/-- A 16-round table of round constants (512 64-bit words total, `main.tex:239`). -/
public abbrev RoundConstants := Fin 16 → State

/-- The round-constant table indexes exactly 512 64-bit words (`main.tex:239`). -/
theorem card_roundConst_indices : Fintype.card (Fin 16 × Fin 4 × Fin 8) = 512 := by
  simp [Fintype.card_prod]

end Papers.arxiv_2606_21779
