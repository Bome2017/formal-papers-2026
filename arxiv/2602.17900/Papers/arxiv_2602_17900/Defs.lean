module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Duarte Melo, "Symfrog-512:
   High-Capacity Sponge-Based AEAD Cipher (1024-bit State)", arXiv:2602.17900,
   https://arxiv.org/abs/2602.17900, DOI: https://doi.org/10.5281/zenodo.18705686. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Primitives.ByteString
public import Mathlib.Data.BitVec
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SymFrog-512 Core Types, Serialization, Padding, and Output Transform

This module formalizes the fixed parameters, little-endian word/byte serialization, `10*1` rate
padding, and SplitMix64-based output transform of SymFrog-512 from Victor Duarte Melo,
*Symfrog-512: High-Capacity Sponge-Based AEAD Cipher (1024-bit State)* (`arXiv:2602.17900`,
Sections 3 and 5.4, and Appendix A.2).

## Main definitions

* `Papers.arxiv_2602_17900.Word`, `Rate`, `Capacity`, `State`, `Key`, `Nonce`, `Tag`, `IV`:
  core fixed-width carriers (`1024`-bit state split into `512`-bit rate `Cslib.Crypto.FixedBytes 64`
  and `512`-bit capacity `Cslib.Crypto.FixedBytes 64`, `256`-bit nonce, `256`-bit tag, `1024`-bit
  key).
* `Papers.arxiv_2602_17900.wordsEquivFixedBytes`: canonical little-endian equivalence between
  `8` 64-bit words (`Fin 8 → Word`) and `64` bytes (`FixedBytes 64`).
* `Papers.arxiv_2602_17900.padRateBlock`, `splitPadBlocks`: `10*1` byte padding on 64-byte rate
  blocks (Section 3.3).
* `Papers.arxiv_2602_17900.splitMix64`, `outputTransform`, `outputTransformEquiv`: SplitMix64
  finalizer and non-linear output transform `Out(S)` (Section 5.4), together with the simplified
  pseudocode variant `appendixOutputTransform` (Appendix A.2).

## Main results

* `Papers.arxiv_2602_17900.card_rate`, `card_capacity`, `card_state`, `card_tag`: exact finite
  carrier cardinalities (`2^512`, `2^512`, `2^1024`, `2^256`).
* `Papers.arxiv_2602_17900.padRateBlock_injective`, `splitPadBlocks_injective`: injectivity of
  `10*1` rate padding.
* `Papers.arxiv_2602_17900.splitMix64_bijective`, `outputTransform_bijective_rate`: bijectivity
  of SplitMix64 and of `R ↦ Out(R, C)` for every fixed capacity `C`.
* `Papers.arxiv_2602_17900.outputTransform_ne_appendixOutputTransform`: witness that the
  Section 5.4 and Appendix A.2 output-transform formulas differ on concrete states.
-/

public section

namespace Papers.arxiv_2602_17900

open Cslib.Crypto

/-! ### Fixed parameters and state carriers (Section 3.1–3.2) -/

/-- A 64-bit unsigned word (`ℤ / 2^64 ℤ`). -/
abbrev Word := BitVec 64

/-- The 512-bit rate portion of the state (`S[0..7]`, 64 little-endian bytes). -/
abbrev Rate := FixedBytes 64

/-- The 512-bit capacity portion of the state (`S[8..15]`, 64 little-endian bytes). -/
abbrev Capacity := FixedBytes 64

/-- The 1024-bit internal sponge state `S = (S_R, S_C)`. -/
abbrev State := Rate × Capacity

/-- A 1024-bit SymFrog-512 key (128 bytes / 16 little-endian 64-bit words). -/
abbrev Key := State

/-- A 256-bit SymFrog-512 nonce (32 bytes / 4 little-endian 64-bit words). -/
abbrev Nonce := FixedBytes 32

/-- A 256-bit initialization identifier (`S[8..11]`, 32 bytes / 4 little-endian 64-bit words). -/
abbrev IV := FixedBytes 32

/-- A 256-bit authentication tag (32 bytes). -/
abbrev Tag := FixedBytes 32

/-- Rate width in bits (`r = 512`). -/
@[expose] def rateBits : ℕ := 512

/-- Capacity width in bits (`c = 512`). -/
@[expose] def capacityBits : ℕ := 512

/-- Numerical value of `capacityBits`. -/
theorem capacityBits_eq : capacityBits = 512 := rfl

/-- Rate width in bytes (`64`). -/
@[expose] def rateBytes : ℕ := 64

/-- Tag length in bits (`t = 256`). -/
@[expose] def tagBits : ℕ := 256

/-- Tag length in bytes (`32`). -/
@[expose] def tagBytes : ℕ := 32

/-- Numerical value of `tagBytes`. -/
theorem tagBytes_eq : tagBytes = 32 := rfl

/-- Number of rounds in `P1024-v2` (`24`). -/
@[expose] def numRounds : ℕ := 24

/-- Exact cardinality of `Rate`: `2^512`. -/
theorem card_rate : Fintype.card Rate = 2 ^ 512 :=
  Eq.trans (Fintype.card_fun (α := Fin 64) (β := Byte)) <|
    Eq.trans (congrArg₂ (· ^ ·) (Fintype.card_fin (2 ^ 8)) (Fintype.card_fin 64)) <|
      Eq.trans (pow_mul 2 8 64).symm (congrArg (2 ^ ·) rfl)

/-- Exact cardinality of `Capacity`: `2^512`. -/
theorem card_capacity : Fintype.card Capacity = 2 ^ 512 :=
  card_rate

/-- Exact cardinality of `State`: `2^1024`. -/
theorem card_state : Fintype.card State = 2 ^ 1024 :=
  Eq.trans (Fintype.card_prod Rate Capacity) <|
    Eq.trans (congrArg₂ (· * ·) card_rate card_capacity) <|
      Eq.trans (pow_add 2 512 512).symm (congrArg (2 ^ ·) rfl)

/-- Exact cardinality of `Tag`: `2^256`. -/
theorem card_tag : Fintype.card Tag = 2 ^ 256 :=
  Eq.trans (Fintype.card_fun (α := Fin 32) (β := Byte)) <|
    Eq.trans (congrArg₂ (· ^ ·) (Fintype.card_fin (2 ^ 8)) (Fintype.card_fin 32)) <|
      Eq.trans (pow_mul 2 8 32).symm (congrArg (2 ^ ·) rfl)

/-! ### Bitwise XOR on bytes, fixed byte arrays, words, and states -/

/-- Bitwise XOR on unsigned bytes (`Fin 256`). -/
@[expose] def byteXor (a b : Byte) : Byte :=
  (BitVec.ofFin a ^^^ BitVec.ofFin b).toFin

/-- Bytewise XOR is commutative. -/
theorem byteXor_comm (a b : Byte) : byteXor a b = byteXor b a := by
  simp only [byteXor, BitVec.xor_comm]

/-- Bytewise XOR is associative. -/
theorem byteXor_assoc (a b c : Byte) : byteXor (byteXor a b) c = byteXor a (byteXor b c) := by
  simp only [byteXor, BitVec.ofFin_toFin, BitVec.xor_assoc]

/-- Bytewise XOR cancels a repeated operand. -/
@[simp] theorem byteXor_self (a : Byte) : byteXor a a = 0 := by
  simp only [byteXor, BitVec.xor_self]
  rfl

/-- Zero is a left identity for bytewise XOR. -/
@[simp] theorem zero_byteXor (a : Byte) : byteXor 0 a = a := by
  change (0#8 ^^^ BitVec.ofFin a).toFin = a
  simp only [BitVec.zero_xor, BitVec.toFin_ofFin]

/-- Zero is a right identity for bytewise XOR. -/
@[simp] theorem byteXor_zero (a : Byte) : byteXor a 0 = a := by
  rw [byteXor_comm, zero_byteXor]

/-- Left cancellation for bytewise XOR. -/
@[simp] theorem byteXor_cancel_left (a b : Byte) : byteXor a (byteXor a b) = b := by
  rw [← byteXor_assoc, byteXor_self, zero_byteXor]

/-- Right cancellation for bytewise XOR. -/
@[simp] theorem byteXor_cancel_right (a b : Byte) : byteXor (byteXor a b) b = a := by
  rw [byteXor_assoc, byteXor_self, byteXor_zero]

/-- Bytewise XOR on fixed-length byte arrays. -/
@[expose] def fixedBytesXor {n : ℕ} (a b : FixedBytes n) : FixedBytes n :=
  fun i ↦ byteXor (a i) (b i)

/-- Entrywise evaluation of `fixedBytesXor`. -/
theorem fixedBytesXor_apply {n : ℕ} (a b : FixedBytes n) (i : Fin n) :
    fixedBytesXor a b i = byteXor (a i) (b i) := rfl

/-- The all-zero fixed-length byte array. -/
@[expose] def zeroBytes (n : ℕ) : FixedBytes n := fun _ ↦ 0

/-- Entrywise evaluation of `zeroBytes`. -/
theorem zeroBytes_apply (n : ℕ) (i : Fin n) : zeroBytes n i = 0 := rfl

/-- Fixed-byte XOR is commutative. -/
theorem fixedBytesXor_comm {n : ℕ} (a b : FixedBytes n) :
    fixedBytesXor a b = fixedBytesXor b a := by
  funext i
  exact byteXor_comm (a i) (b i)

/-- Fixed-byte XOR is associative. -/
theorem fixedBytesXor_assoc {n : ℕ} (a b c : FixedBytes n) :
    fixedBytesXor (fixedBytesXor a b) c = fixedBytesXor a (fixedBytesXor b c) := by
  funext i
  exact byteXor_assoc (a i) (b i) (c i)

/-- Fixed-byte XOR cancels itself. -/
@[simp] theorem fixedBytesXor_self {n : ℕ} (a : FixedBytes n) :
    fixedBytesXor a a = zeroBytes n := by
  funext i
  exact byteXor_self (a i)

/-- Zero is a right identity for fixed-byte XOR. -/
@[simp] theorem fixedBytesXor_zero {n : ℕ} (a : FixedBytes n) :
    fixedBytesXor a (zeroBytes n) = a := by
  funext i
  exact byteXor_zero (a i)

/-- Zero is a left identity for fixed-byte XOR. -/
@[simp] theorem zero_fixedBytesXor {n : ℕ} (a : FixedBytes n) :
    fixedBytesXor (zeroBytes n) a = a := by
  funext i
  exact zero_byteXor (a i)

/-- Left cancellation for fixed-byte XOR. -/
@[simp] theorem fixedBytesXor_cancel_left {n : ℕ} (a b : FixedBytes n) :
    fixedBytesXor a (fixedBytesXor a b) = b := by
  rw [← fixedBytesXor_assoc, fixedBytesXor_self, zero_fixedBytesXor]

/-- Right cancellation for fixed-byte XOR. -/
@[simp] theorem fixedBytesXor_cancel_right {n : ℕ} (a b : FixedBytes n) :
    fixedBytesXor (fixedBytesXor a b) b = a := by
  rw [fixedBytesXor_assoc, fixedBytesXor_self, fixedBytesXor_zero]

/-- XORing a fixed byte array is an equivalence on `FixedBytes n`. -/
def fixedBytesXorEquiv {n : ℕ} (c : FixedBytes n) : FixedBytes n ≃ FixedBytes n where
  toFun x := fixedBytesXor x c
  invFun x := fixedBytesXor x c
  left_inv x := fixedBytesXor_cancel_right x c
  right_inv x := fixedBytesXor_cancel_right x c

/-- Evaluation of `fixedBytesXorEquiv`. -/
@[simp] theorem fixedBytesXorEquiv_apply {n : ℕ} (c x : FixedBytes n) :
    fixedBytesXorEquiv c x = fixedBytesXor x c := by
  simp only [fixedBytesXorEquiv, Equiv.coe_fn_mk]

/-- Evaluation of `(fixedBytesXorEquiv c).symm`. -/
@[simp] theorem fixedBytesXorEquiv_symm_apply {n : ℕ} (c x : FixedBytes n) :
    (fixedBytesXorEquiv c).symm x = fixedBytesXor x c := by
  simp only [fixedBytesXorEquiv, Equiv.coe_fn_symm_mk]

/-- Wordwise XOR on 64-bit word vectors. -/
@[expose] def wordsXor {n : ℕ} (a b : Fin n → Word) : Fin n → Word :=
  fun i ↦ a i ^^^ b i

/-- Right cancellation for wordwise XOR. -/
@[simp] theorem wordsXor_cancel_right {n : ℕ} (a b : Fin n → Word) :
    wordsXor (wordsXor a b) b = a := by
  funext i
  simp only [wordsXor, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Componentwise XOR on 1024-bit states. -/
@[expose] def stateXor (s t : State) : State :=
  (fixedBytesXor s.1 t.1, fixedBytesXor s.2 t.2)

/-- Statewise XOR is commutative. -/
theorem stateXor_comm (s t : State) : stateXor s t = stateXor t s :=
  Prod.ext (fixedBytesXor_comm s.1 t.1) (fixedBytesXor_comm s.2 t.2)

/-- Statewise XOR is associative. -/
theorem stateXor_assoc (s t u : State) :
    stateXor (stateXor s t) u = stateXor s (stateXor t u) :=
  Prod.ext (fixedBytesXor_assoc s.1 t.1 u.1) (fixedBytesXor_assoc s.2 t.2 u.2)

/-- Left cancellation for statewise XOR. -/
@[simp] theorem stateXor_cancel_left (s t : State) : stateXor s (stateXor s t) = t :=
  Prod.ext (fixedBytesXor_cancel_left s.1 t.1) (fixedBytesXor_cancel_left s.2 t.2)

/-- Right cancellation for statewise XOR. -/
@[simp] theorem stateXor_cancel_right (s t : State) : stateXor (stateXor s t) t = s :=
  Prod.ext (fixedBytesXor_cancel_right s.1 t.1) (fixedBytesXor_cancel_right s.2 t.2)

/-- XORing a fixed state is an equivalence on `State`. -/
def stateXorEquiv (c : State) : State ≃ State where
  toFun s := stateXor s c
  invFun s := stateXor s c
  left_inv s := stateXor_cancel_right s c
  right_inv s := stateXor_cancel_right s c

/-- Evaluation of `stateXorEquiv`. -/
@[simp] theorem stateXorEquiv_apply (c s : State) : stateXorEquiv c s = stateXor s c := by
  simp only [stateXorEquiv, Equiv.coe_fn_mk]

/-- Evaluation of `(stateXorEquiv c).symm`. -/
@[simp] theorem stateXorEquiv_symm_apply (c s : State) :
    (stateXorEquiv c).symm s = stateXor s c := by
  simp only [stateXorEquiv, Equiv.coe_fn_symm_mk]

/-! ### Little-endian word/byte serialization (Section 3.1) -/

/-- Serialize one 64-bit word to 8 little-endian bytes. -/
def wordToBytesLE (w : Word) : FixedBytes 8 :=
  fun j ↦ (w.extractLsb' (8 * j.val) 8).toFin

/-- Deserialize 8 little-endian bytes to one 64-bit word. -/
def bytesToWordLE (bs : FixedBytes 8) : Word :=
  BitVec.ofNat 64 (∑ j : Fin 8, (bs j).val * 2 ^ (8 * j.val))

private theorem sum_bytes_lt_two_pow_64 (bs : FixedBytes 8) :
    ∑ j : Fin 8, (bs j).val * 2 ^ (8 * j.val) < 2 ^ 64 := by
  have hle : ∀ j : Fin 8, (bs j).val * 2 ^ (8 * j.val) ≤ 255 * 2 ^ (8 * j.val) := fun j ↦
    Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (bs j).isLt)
  calc
    ∑ j : Fin 8, (bs j).val * 2 ^ (8 * j.val)
      ≤ ∑ j : Fin 8, 255 * 2 ^ (8 * j.val) := Finset.sum_le_sum fun j _ ↦ hle j
    _ < 2 ^ 64 := by
        rw [Fin.sum_univ_eight]
        norm_num

private theorem toNat_bytesToWordLE (bs : FixedBytes 8) :
    (bytesToWordLE bs).toNat = ∑ j : Fin 8, (bs j).val * 2 ^ (8 * j.val) := by
  rw [bytesToWordLE, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (sum_bytes_lt_two_pow_64 bs)]

private theorem sum_prefix_lt_pow (k : Fin 8) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin 8 ↦ j.val < k.val),
      255 * 2 ^ (8 * j.val) < 2 ^ (8 * k.val) := by
  have hgeom : ∀ m : ℕ, ∑ i ∈ Finset.range m, 255 * 2 ^ (8 * i) < 2 ^ (8 * m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, show 8 * (m + 1) = 8 * m + 8 by omega, Nat.pow_add]
      have : 2 ^ 8 = 256 := by norm_num
      omega
  have hsub :
      ∑ j ∈ Finset.univ.filter (fun j : Fin 8 ↦ j.val < k.val), 255 * 2 ^ (8 * j.val) =
        ∑ i ∈ Finset.range k.val, 255 * 2 ^ (8 * i) := by
    refine Finset.sum_bij (fun j _ ↦ j.val) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_range.mpr hj
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro i hi
      have hlt : i < k.val := Finset.mem_range.mp hi
      refine ⟨⟨i, lt_trans hlt k.isLt⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hlt
    · intro j _
      rfl
  rw [hsub]
  exact hgeom k.val

private theorem sum_div_mod_256 (bs : FixedBytes 8) (k : Fin 8) :
    (∑ j : Fin 8, (bs j).val * 2 ^ (8 * j.val)) / 2 ^ (8 * k.val) % 256 = (bs k).val := by
  have hsplit :
      ∑ j : Fin 8, (bs j).val * 2 ^ (8 * j.val) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin 8 ↦ j.val < k.val),
          (bs j).val * 2 ^ (8 * j.val)) +
        (bs k).val * 2 ^ (8 * k.val) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin 8 ↦ k.val < j.val),
          (bs j).val * 2 ^ (8 * j.val)) := by
    have hdisj1 :
        Disjoint (Finset.univ.filter (fun j : Fin 8 ↦ j.val < k.val)) {k} := by
      simp only [Finset.disjoint_singleton_right, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hdisj2 :
        Disjoint (Finset.univ.filter (fun j : Fin 8 ↦ j.val < k.val) ∪ {k})
          (Finset.univ.filter (fun j : Fin 8 ↦ k.val < j.val)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hj1 hj2
      rcases hj1 with hlt | rfl <;> omega
    have hunion :
        (Finset.univ.filter (fun j : Fin 8 ↦ j.val < k.val) ∪ {k}) ∪
          Finset.univ.filter (fun j : Fin 8 ↦ k.val < j.val) = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, iff_true]
      rcases lt_trichotomy j.val k.val with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Fin.ext h))
      · exact Or.inr h
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
  have hlow :
      (∑ j ∈ Finset.univ.filter (fun j : Fin 8 ↦ j.val < k.val),
        (bs j).val * 2 ^ (8 * j.val)) < 2 ^ (8 * k.val) := by
    have hle :
        ∑ j ∈ Finset.univ.filter (fun j : Fin 8 ↦ j.val < k.val),
          (bs j).val * 2 ^ (8 * j.val) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin 8 ↦ j.val < k.val),
          255 * 2 ^ (8 * j.val) :=
      Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (bs j).isLt)
    exact lt_of_le_of_lt hle (sum_prefix_lt_pow k)
  have hhigh_dvd :
      2 ^ (8 * (k.val + 1)) ∣
        ∑ j ∈ Finset.univ.filter (fun j : Fin 8 ↦ k.val < j.val),
          (bs j).val * 2 ^ (8 * j.val) := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) _
  rcases hhigh_dvd with ⟨m, hm⟩
  rw [hsplit, hm]
  set low := ∑ j ∈ Finset.univ.filter (fun j : Fin 8 ↦ j.val < k.val),
    (bs j).val * 2 ^ (8 * j.val)
  have hpow : 2 ^ (8 * (k.val + 1)) = 2 ^ (8 * k.val) * 256 := by
    rw [show 8 * (k.val + 1) = 8 * k.val + 8 by omega, Nat.pow_add]
  have hpos : 0 < 2 ^ (8 * k.val) := Nat.pow_pos (by decide)
  have hrew : low + (bs k).val * 2 ^ (8 * k.val) + 2 ^ (8 * (k.val + 1)) * m =
      low + 2 ^ (8 * k.val) * ((bs k).val + 256 * m) := by
    rw [hpow]
    ring
  rw [hrew, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlow, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bs k).isLt]

private theorem base256_reconstruct (m n : ℕ) (hn : n < 2 ^ (8 * m)) :
    ∑ i ∈ Finset.range m, (n / 2 ^ (8 * i) % 256) * 2 ^ (8 * i) = n := by
  induction m generalizing n with
  | zero =>
    simp only [Nat.mul_zero, pow_zero] at hn
    simp [Nat.lt_one_iff.mp hn]
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.mul_zero, pow_zero, Nat.div_one, mul_one]
    have h256 : 2 ^ 8 = 256 := by norm_num
    have hdiv : n / 256 < 2 ^ (8 * m) := by
      rw [show 8 * (m + 1) = 8 + 8 * m by omega, Nat.pow_add, h256] at hn
      exact Nat.div_lt_of_lt_mul hn
    have hshift :
        ∑ i ∈ Finset.range m, (n / 2 ^ (8 * (i + 1)) % 256) * 2 ^ (8 * (i + 1)) =
          (∑ i ∈ Finset.range m, ((n / 256) / 2 ^ (8 * i) % 256) * 2 ^ (8 * i)) * 256 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show 8 * (i + 1) = 8 + 8 * i by omega, Nat.pow_add, h256, Nat.div_div_eq_div_mul]
      ring
    rw [hshift, ih (n / 256) hdiv]
    omega

/-- Round-trip: deserializing then serializing 8 little-endian bytes is the identity. -/
@[simp] theorem wordToBytesLE_bytesToWordLE (bs : FixedBytes 8) :
    wordToBytesLE (bytesToWordLE bs) = bs := by
  funext k
  apply Fin.ext
  dsimp only [wordToBytesLE]
  rw [BitVec.val_toFin, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, toNat_bytesToWordLE]
  exact sum_div_mod_256 bs k

/-- Round-trip: serializing then deserializing a 64-bit word is the identity. -/
@[simp] theorem bytesToWordLE_wordToBytesLE (w : Word) :
    bytesToWordLE (wordToBytesLE w) = w := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_bytesToWordLE]
  have hsum :
      ∑ j : Fin 8, (wordToBytesLE w j).val * 2 ^ (8 * j.val) =
        ∑ i ∈ Finset.range 8, (w.toNat / 2 ^ (8 * i) % 256) * 2 ^ (8 * i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ (w.toNat / 2 ^ (8 * i) % 256) * 2 ^ (8 * i)) 8]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [wordToBytesLE]
    rw [BitVec.val_toFin, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [hsum]
  exact base256_reconstruct 8 w.toNat w.isLt

/-- Little-endian equivalence between one 64-bit word and 8 bytes. -/
def wordEquivFixedBytes : Word ≃ FixedBytes 8 where
  toFun := wordToBytesLE
  invFun := bytesToWordLE
  left_inv := bytesToWordLE_wordToBytesLE
  right_inv := wordToBytesLE_bytesToWordLE

/-- Serialization commutes with wordwise/bytewise XOR. -/
theorem wordToBytesLE_xor (a b : Word) :
    wordToBytesLE (a ^^^ b) = fixedBytesXor (wordToBytesLE a) (wordToBytesLE b) := by
  funext j
  simp only [wordToBytesLE, fixedBytesXor, byteXor, BitVec.ofFin_toFin, BitVec.extractLsb'_xor]

/-- Serialize 8 64-bit words to 64 little-endian bytes (`Rate` or `Capacity`). -/
def wordsToBytesLE (ws : Fin 8 → Word) : FixedBytes 64 :=
  fun i ↦ wordToBytesLE (ws ⟨i.val / 8, by omega⟩) ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩

/-- Deserialize 64 little-endian bytes to 8 64-bit words. -/
def bytesToWordsLE (bs : FixedBytes 64) : Fin 8 → Word :=
  fun w ↦ bytesToWordLE (fun j ↦ bs ⟨8 * w.val + j.val, by omega⟩)

/-- Round-trip: serializing then deserializing 8 64-bit words is the identity. -/
@[simp] theorem bytesToWordsLE_wordsToBytesLE (ws : Fin 8 → Word) :
    bytesToWordsLE (wordsToBytesLE ws) = ws := by
  funext w
  have hfun : (fun j : Fin 8 ↦ wordsToBytesLE ws ⟨8 * w.val + j.val, by omega⟩) =
      wordToBytesLE (ws w) := by
    funext j
    simp only [wordsToBytesLE]
    congr 1
    · congr 1
      apply Fin.ext
      dsimp
      omega
    · apply Fin.ext
      dsimp
      omega
  simpa only [bytesToWordsLE, hfun] using bytesToWordLE_wordToBytesLE (ws w)

/-- Round-trip: deserializing then serializing 64 little-endian bytes is the identity. -/
@[simp] theorem wordsToBytesLE_bytesToWordsLE (bs : FixedBytes 64) :
    wordsToBytesLE (bytesToWordsLE bs) = bs := by
  funext i
  simp only [wordsToBytesLE, bytesToWordsLE, wordToBytesLE_bytesToWordLE]
  congr 1
  apply Fin.ext
  dsimp
  omega

/-- Canonical little-endian equivalence between 8 64-bit words and 64 bytes. -/
def wordsEquivFixedBytes : (Fin 8 → Word) ≃ FixedBytes 64 where
  toFun := wordsToBytesLE
  invFun := bytesToWordsLE
  left_inv := bytesToWordsLE_wordsToBytesLE
  right_inv := wordsToBytesLE_bytesToWordsLE

/-- Serialization of 8 words commutes with XOR. -/
theorem wordsToBytesLE_wordsXor (a b : Fin 8 → Word) :
    wordsToBytesLE (wordsXor a b) = fixedBytesXor (wordsToBytesLE a) (wordsToBytesLE b) := by
  funext i
  simp only [wordsToBytesLE, wordsXor, wordToBytesLE_xor, fixedBytesXor]

/-- Deserialization of 64 bytes commutes with XOR. -/
theorem bytesToWordsLE_fixedBytesXor (a b : FixedBytes 64) :
    bytesToWordsLE (fixedBytesXor a b) = wordsXor (bytesToWordsLE a) (bytesToWordsLE b) := by
  apply wordsEquivFixedBytes.injective
  simp only [wordsEquivFixedBytes, Equiv.coe_fn_mk, wordsToBytesLE_bytesToWordsLE,
    wordsToBytesLE_wordsXor]

/-- Extract the 32-byte (256-bit) authentication tag as the first 32 bytes of a 64-byte output
block (Section 5.6). -/
def tagFromRate (r : Rate) : Tag :=
  fun i ↦ r ⟨i.val, by omega⟩

/-- Extract the upper 32 bytes (bytes `32..63`) of a 64-byte output block. -/
def upperBytesFromRate (r : Rate) : FixedBytes 32 :=
  fun i ↦ r ⟨i.val + 32, by omega⟩

/-- Splitting a 64-byte rate into its 32-byte tag prefix and 32-byte suffix is an equivalence. -/
def rateEquivTagProd : Rate ≃ Tag × FixedBytes 32 where
  toFun r := (tagFromRate r, upperBytesFromRate r)
  invFun p := fun i ↦ if h : i.val < 32 then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - 32, by omega⟩
  left_inv r := by
    funext i
    simp only [tagFromRate, upperBytesFromRate]
    split_ifs with h
    · rfl
    · congr 1
      apply Fin.ext
      dsimp
      omega
  right_inv p := by
    apply Prod.ext <;> funext i
    · simp only [tagFromRate, i.isLt, dite_true]
    · simp only [upperBytesFromRate]
      have h : ¬ (i.val + 32 < 32) := by omega
      simp only [h, dite_false]
      congr 1

/-- Evaluation of `rateEquivTagProd`. -/
@[simp] theorem rateEquivTagProd_apply (r : Rate) :
    rateEquivTagProd r = (tagFromRate r, upperBytesFromRate r) := by
  simp only [rateEquivTagProd, Equiv.coe_fn_mk]

/-- Exact fiber cardinality of `tagFromRate`: every 256-bit tag has exactly `2^256` rate
preimages. -/
theorem card_fiber_tagFromRate (t : Tag) :
    Fintype.card { r : Rate // tagFromRate r = t } = 2 ^ 256 := by
  let e : { r : Rate // tagFromRate r = t } ≃ FixedBytes 32 :=
    { toFun := fun r ↦ upperBytesFromRate r.1
      invFun := fun u ↦ ⟨rateEquivTagProd.symm (t, u),
        congrArg Prod.fst (rateEquivTagProd.apply_symm_apply (t, u))⟩
      left_inv := fun ⟨r, hr⟩ ↦ Subtype.ext <|
        rateEquivTagProd.injective (by
          rw [rateEquivTagProd.apply_symm_apply]
          exact Prod.ext hr.symm rfl)
      right_inv := fun u ↦ congrArg Prod.snd (rateEquivTagProd.apply_symm_apply (t, u)) }
  exact (Fintype.card_congr e).trans card_tag

/-! ### `10*1` rate padding (Section 3.3) -/

/-- `10*1` padding block for a final partial byte string `tail` of length `ℓ < 64`: copies `tail`
into positions `0..ℓ-1`, XORs `0x80` at position `ℓ`, and XORs `0x01` at position `63`
(Section 3.3). -/
def padRateBlock (tail : List Byte) : Rate :=
  fun i ↦
    let base : Byte := if h : i.val < tail.length then tail[i.val] else 0
    let with80 : Byte := if i.val = tail.length then byteXor base ⟨0x80, by decide⟩ else base
    if i.val = 63 then byteXor with80 ⟨0x01, by decide⟩ else with80

private def unpadTrailingOne (bs : Rate) : Rate :=
  fun i ↦ if i.val = 63 then byteXor (bs i) ⟨0x01, by decide⟩ else bs i

private theorem unpadTrailingOne_padRateBlock (tail : List Byte) (i : Fin 64) :
    unpadTrailingOne (padRateBlock tail) i =
      if i.val = tail.length then ⟨0x80, by decide⟩
      else if h : i.val < tail.length then tail[i.val]
      else 0 := by
  simp only [unpadTrailingOne, padRateBlock]
  by_cases h63 : i.val = 63
  · simp only [h63, ↓reduceIte, byteXor_cancel_right]
    by_cases hlen : 63 = tail.length
    · simp only [hlen, ↓reduceIte, Nat.lt_irrefl, dite_false, zero_byteXor]
    · simp only [hlen, ↓reduceIte]
  · simp only [h63, ↓reduceIte]
    by_cases hlen : i.val = tail.length
    · simp only [hlen, ↓reduceIte, Nat.lt_irrefl, dite_false, zero_byteXor]
    · simp only [hlen, ↓reduceIte]

/-- `padRateBlock` is injective on partial blocks of length `< 64`. -/
theorem padRateBlock_injective {t₁ t₂ : List Byte} (h₁ : t₁.length < 64) (h₂ : t₂.length < 64)
    (heq : padRateBlock t₁ = padRateBlock t₂) : t₁ = t₂ := by
  have hu : ∀ i : Fin 64, unpadTrailingOne (padRateBlock t₁) i =
      unpadTrailingOne (padRateBlock t₂) i := fun i ↦ by rw [heq]
  have hlen : t₁.length = t₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := hu ⟨t₂.length, h₂⟩
      rw [unpadTrailingOne_padRateBlock, unpadTrailingOne_padRateBlock] at h
      have h1 : ¬ (t₂.length = t₁.length) := by omega
      have h2 : ¬ (t₂.length < t₁.length) := by omega
      simp only [h1, h2, ↓reduceIte, dite_false] at h
      exact absurd h (by decide)
    · have h := hu ⟨t₁.length, h₁⟩
      rw [unpadTrailingOne_padRateBlock, unpadTrailingOne_padRateBlock] at h
      have h1 : ¬ (t₁.length = t₂.length) := by omega
      have h2 : ¬ (t₁.length < t₂.length) := by omega
      simp only [h1, h2, ↓reduceIte, dite_false] at h
      exact absurd h (by decide)
  apply List.ext_getElem hlen
  intro idx hi₁ hi₂
  have h := hu ⟨idx, by omega⟩
  rw [unpadTrailingOne_padRateBlock, unpadTrailingOne_padRateBlock] at h
  have hne1 : ¬ (idx = t₁.length) := by omega
  have hne2 : ¬ (idx = t₂.length) := by omega
  simp only [hne1, hne2, ↓reduceIte, hi₁, hi₂, dite_true] at h
  exact h

/-- Split an arbitrary byte string into a non-empty list of 64-byte rate blocks: `X.length / 64`
full blocks followed by one `10*1`-padded final partial block (Section 3.3, Section 5.3). -/
def splitPadBlocks (X : List Byte) : List Rate :=
  if h : X.length < 64 then
    [padRateBlock X]
  else
    have hlen : (X.take 64).length = 64 := by
      rw [List.length_take]
      omega
    FixedBytes.ofListExact (X.take 64) hlen :: splitPadBlocks (X.drop 64)
termination_by X.length
decreasing_by
  simp only [List.length_drop]
  omega

/-- Unfolding equation for `splitPadBlocks` on short byte strings (`X.length < 64`). -/
theorem splitPadBlocks_of_lt {X : List Byte} (h : X.length < 64) :
    splitPadBlocks X = [padRateBlock X] := by
  unfold splitPadBlocks
  simp only [h, ↓reduceDIte]

/-- Unfolding equation for `splitPadBlocks` on byte strings of length `≥ 64`. -/
theorem splitPadBlocks_of_not_lt {X : List Byte} (h : ¬ X.length < 64) :
    splitPadBlocks X =
      FixedBytes.ofListExact (X.take 64) (by rw [List.length_take]; omega) ::
        splitPadBlocks (X.drop 64) := by
  conv_lhs => unfold splitPadBlocks
  simp only [h, ↓reduceDIte]

/-- `splitPadBlocks` always produces `X.length / 64 + 1` blocks. -/
@[simp] theorem length_splitPadBlocks (X : List Byte) :
    (splitPadBlocks X).length = X.length / 64 + 1 := by
  induction hn : X.length using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    unfold splitPadBlocks
    split_ifs with hlt
    · simp only [List.length_singleton]
      have : X.length / 64 = 0 := Nat.div_eq_of_lt hlt
      omega
    · simp only [List.length_cons]
      have hdrop : (X.drop 64).length < n := by
        rw [List.length_drop]
        omega
      rw [ih (X.drop 64).length hdrop (X.drop 64) rfl, List.length_drop]
      omega

/-- `splitPadBlocks X` is never empty (even when `X = []`). -/
theorem splitPadBlocks_ne_nil (X : List Byte) : splitPadBlocks X ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [length_splitPadBlocks, List.length_nil] at this
  omega

/-- `splitPadBlocks` is injective on arbitrary byte strings. -/
theorem splitPadBlocks_injective : Function.Injective splitPadBlocks := by
  intro X₁
  induction hn : X₁.length using Nat.strong_induction_on generalizing X₁ with
  | ind n ih =>
    intro X₂ heq
    have hlen_blocks : (splitPadBlocks X₁).length = (splitPadBlocks X₂).length :=
      congrArg List.length heq
    rw [length_splitPadBlocks, length_splitPadBlocks] at hlen_blocks
    have hdiv : X₁.length / 64 = X₂.length / 64 := by omega
    by_cases hlt1 : X₁.length < 64
    · have hlt2 : X₂.length < 64 := by omega
      unfold splitPadBlocks at heq
      simp only [hlt1, hlt2, ↓reduceDIte, List.cons.injEq, and_true] at heq
      exact padRateBlock_injective hlt1 hlt2 heq
    · have hlt2 : ¬ (X₂.length < 64) := by omega
      unfold splitPadBlocks at heq
      simp only [hlt1, hlt2, ↓reduceDIte, List.cons.injEq] at heq
      rcases heq with ⟨hhead, htail⟩
      have htake : X₁.take 64 = X₂.take 64 := by
        have := congrArg FixedBytes.toList hhead
        simpa only [FixedBytes.toList_ofListExact] using this
      have hdrop : X₁.drop 64 = X₂.drop 64 := by
        have hlt_drop : (X₁.drop 64).length < n := by
          rw [List.length_drop]
          omega
        exact ih (X₁.drop 64).length hlt_drop rfl htail
      rw [← List.take_append_drop 64 X₁, ← List.take_append_drop 64 X₂, htake, hdrop]

/-! ### Output transform `Out(S)` and SplitMix64 finalizer (Section 5.4 & Appendix A.2) -/

/-- Golden-ratio odd constant `γ = 0x9E3779B97F4A7C15` (Sections 4.3 and 5.4). -/
@[expose] def goldenConst : Word := 0x9E3779B97F4A7C15#64

/-- SplitMix64 first multiplier `α = 0xBF58476D1CE4E5B9` (Section 5.4). -/
@[expose] def splitMixAlpha : Word := 0xBF58476D1CE4E5B9#64

/-- Modular inverse of `splitMixAlpha` modulo `2^64`. -/
@[expose] def splitMixAlphaInv : Word := 0x96DE1B173F119089#64

/-- SplitMix64 second multiplier `β = 0x94D049BB133111EB` (Section 5.4). -/
@[expose] def splitMixBeta : Word := 0x94D049BB133111EB#64

/-- Modular inverse of `splitMixBeta` modulo `2^64`. -/
@[expose] def splitMixBetaInv : Word := 0x319642B2D24D8EC3#64

private theorem splitMixAlpha_mul_inv : splitMixAlpha * splitMixAlphaInv = 1 := by
  apply BitVec.eq_of_toNat_eq
  simp only [splitMixAlpha, splitMixAlphaInv, BitVec.toNat_mul, BitVec.toNat_ofNat]
  norm_num

private theorem splitMixBeta_mul_inv : splitMixBeta * splitMixBetaInv = 1 := by
  apply BitVec.eq_of_toNat_eq
  simp only [splitMixBeta, splitMixBetaInv, BitVec.toNat_mul, BitVec.toNat_ofNat]
  norm_num

private theorem xor_ushiftRight_cancel {k : ℕ} (hk : 64 ≤ 3 * k) (x : Word) :
    let y := x ^^^ (x >>> k)
    y ^^^ (y >>> k) ^^^ (y >>> (2 * k)) = x := by
  intro y
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h2k : 2 * k = k + k := by omega
  simp only [y, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, h2k, Nat.add_assoc]
  have hgt : x.getLsbD (k + (k + (k + i))) = false :=
    BitVec.getLsbD_of_ge x (k + (k + (k + i))) (by omega)
  rw [hgt]
  cases x.getLsbD i <;> cases x.getLsbD (k + i) <;> cases x.getLsbD (k + (k + i)) <;> rfl

private theorem xor_ushiftRight_cancel_inv {k : ℕ} (hk : 64 ≤ 3 * k) (y : Word) :
    let x := y ^^^ (y >>> k) ^^^ (y >>> (2 * k))
    x ^^^ (x >>> k) = y := by
  intro x
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h2k : 2 * k = k + k := by omega
  simp only [x, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, h2k, Nat.add_assoc]
  have hgt : y.getLsbD (k + (k + (k + i))) = false :=
    BitVec.getLsbD_of_ge y (k + (k + (k + i))) (by omega)
  rw [hgt]
  cases y.getLsbD i <;> cases y.getLsbD (k + i) <;> cases y.getLsbD (k + (k + i)) <;> rfl

/-- SplitMix64 64-bit finalizer `SM(x)` (Section 5.4, main.tex:191–199). -/
def splitMix64 (x : Word) : Word :=
  let x1 := x ^^^ (x >>> 30)
  let x2 := x1 * splitMixAlpha
  let x3 := x2 ^^^ (x2 >>> 27)
  let x4 := x3 * splitMixBeta
  x4 ^^^ (x4 >>> 31)

/-- Explicit inverse of `splitMix64` on 64-bit words. -/
def splitMix64Inv (y : Word) : Word :=
  let y1 := y ^^^ (y >>> 31) ^^^ (y >>> 62)
  let y2 := y1 * splitMixBetaInv
  let y3 := y2 ^^^ (y2 >>> 27) ^^^ (y2 >>> 54)
  let y4 := y3 * splitMixAlphaInv
  y4 ^^^ (y4 >>> 30) ^^^ (y4 >>> 60)

/-- `splitMix64Inv` is a left inverse of `splitMix64`. -/
@[simp] theorem splitMix64Inv_splitMix64 (x : Word) : splitMix64Inv (splitMix64 x) = x := by
  dsimp only [splitMix64, splitMix64Inv]
  have h31 := xor_ushiftRight_cancel (k := 31) (by decide)
  have h27 := xor_ushiftRight_cancel (k := 27) (by decide)
  have h30 := xor_ushiftRight_cancel (k := 30) (by decide)
  dsimp only at h31 h27 h30
  rw [show (62 : ℕ) = 2 * 31 by decide, h31, mul_assoc, splitMixBeta_mul_inv, mul_one,
    show (54 : ℕ) = 2 * 27 by decide, h27, mul_assoc, splitMixAlpha_mul_inv, mul_one,
    show (60 : ℕ) = 2 * 30 by decide, h30]

/-- `splitMix64Inv` is a right inverse of `splitMix64`. -/
@[simp] theorem splitMix64_splitMix64Inv (y : Word) : splitMix64 (splitMix64Inv y) = y := by
  dsimp only [splitMix64, splitMix64Inv]
  have h30 := xor_ushiftRight_cancel_inv (k := 30) (by decide)
  have h27 := xor_ushiftRight_cancel_inv (k := 27) (by decide)
  have h31 := xor_ushiftRight_cancel_inv (k := 31) (by decide)
  dsimp only at h30 h27 h31
  have ha : splitMixAlphaInv * splitMixAlpha = 1 := by
    rw [mul_comm]
    exact splitMixAlpha_mul_inv
  have hb : splitMixBetaInv * splitMixBeta = 1 := by
    rw [mul_comm]
    exact splitMixBeta_mul_inv
  rw [show (60 : ℕ) = 2 * 30 by decide, h30, mul_assoc, ha, mul_one,
    show (54 : ℕ) = 2 * 27 by decide, h27, mul_assoc, hb, mul_one,
    show (62 : ℕ) = 2 * 31 by decide, h31]

/-- `splitMix64` is a bijection on 64-bit words. -/
theorem splitMix64_bijective : Function.Bijective splitMix64 :=
  Function.bijective_iff_has_inverse.mpr ⟨splitMix64Inv, splitMix64Inv_splitMix64,
    splitMix64_splitMix64Inv⟩

/-- Capacity-dependent mask `ROTL(C[i], 17) ⊕ ROTL(C[(i+3) mod 8], 41) ⊕ γ·(i+1)` on 8 words
used in the Section 5.4 output transform `Out(S)`. -/
def outputMaskWords (cap : Capacity) : Fin 8 → Word :=
  let cw := bytesToWordsLE cap
  fun i ↦
    (cw i).rotateLeft 17 ^^^
      (cw ⟨(i.val + 3) % 8, Nat.mod_lt _ (by decide)⟩).rotateLeft 41 ^^^
      goldenConst * BitVec.ofNat 64 (i.val + 1)

/-- SymFrog-512 output transform `Out(S)` from Section 5.4 (main.tex:183–199), serialized in
little-endian byte order to 64 bytes (`Rate`). -/
def outputTransform (s : State) : Rate :=
  let rw := bytesToWordsLE s.1
  let mask := outputMaskWords s.2
  wordsToBytesLE (fun i ↦ splitMix64 (rw i ^^^ mask i))

/-- Inverse of `outputTransform (·, cap)` on the rate for a fixed capacity `cap`. -/
def outputTransformInv (cap : Capacity) (z : Rate) : Rate :=
  let zw := bytesToWordsLE z
  let mask := outputMaskWords cap
  wordsToBytesLE (fun i ↦ splitMix64Inv (zw i) ^^^ mask i)

/-- Left inverse of `outputTransform (·, cap)` on the rate. -/
@[simp] theorem outputTransformInv_outputTransform (s : State) :
    outputTransformInv s.2 (outputTransform s) = s.1 := by
  simp only [outputTransformInv, outputTransform, bytesToWordsLE_wordsToBytesLE,
    splitMix64Inv_splitMix64, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  exact wordsToBytesLE_bytesToWordsLE s.1

/-- Right inverse of `outputTransform (·, cap)` on the rate. -/
@[simp] theorem outputTransform_outputTransformInv (cap : Capacity) (z : Rate) :
    outputTransform (outputTransformInv cap z, cap) = z := by
  simp only [outputTransform, outputTransformInv, bytesToWordsLE_wordsToBytesLE,
    BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, splitMix64_splitMix64Inv]
  exact wordsToBytesLE_bytesToWordsLE z

/-- For every fixed capacity `cap`, the map `R ↦ Out(R, cap)` is a bijection on `Rate`. -/
theorem outputTransform_bijective_rate (cap : Capacity) :
    Function.Bijective (fun r : Rate ↦ outputTransform (r, cap)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨outputTransformInv cap, fun r ↦ outputTransformInv_outputTransform (r, cap),
      outputTransform_outputTransformInv cap⟩

/-- The joint map `(R, C) ↦ (Out(R, C), C)` is an equivalence on `State`. -/
def outputTransformEquiv : State ≃ State where
  toFun s := (outputTransform s, s.2)
  invFun p := (outputTransformInv p.2 p.1, p.2)
  left_inv s := Prod.ext (outputTransformInv_outputTransform s) rfl
  right_inv p := Prod.ext (outputTransform_outputTransformInv p.2 p.1) rfl

/-- Evaluation of `outputTransformEquiv`. -/
@[simp] theorem outputTransformEquiv_apply (s : State) :
    outputTransformEquiv s = (outputTransform s, s.2) := by
  simp only [outputTransformEquiv, Equiv.coe_fn_mk]

/-- Evaluation of `outputTransformEquiv.symm`. -/
@[simp] theorem outputTransformEquiv_symm_apply (p : State) :
    outputTransformEquiv.symm p = (outputTransformInv p.2 p.1, p.2) := by
  simp only [outputTransformEquiv, Equiv.coe_fn_symm_mk]

/-- The simplified output-transform formula written in Appendix A.2 (main.tex:523–525):
`T[i] = S[i] ⊕ S[i+8]`, followed by `SM(T[i])`. -/
def appendixOutputTransform (s : State) : Rate :=
  let rw := bytesToWordsLE s.1
  let cw := bytesToWordsLE s.2
  wordsToBytesLE (fun i ↦ splitMix64 (rw i ^^^ cw i))

/-- The Appendix A.2 variant is also bijective in the rate for every fixed capacity. -/
theorem appendixOutputTransform_bijective_rate (cap : Capacity) :
    Function.Bijective (fun r : Rate ↦ appendixOutputTransform (r, cap)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun z ↦ wordsToBytesLE (fun i ↦ splitMix64Inv (bytesToWordsLE z i) ^^^ bytesToWordsLE cap i),
     fun r ↦ by
       simp only [appendixOutputTransform, bytesToWordsLE_wordsToBytesLE,
         splitMix64Inv_splitMix64, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
       exact wordsToBytesLE_bytesToWordsLE r,
     fun z ↦ by
       simp only [appendixOutputTransform, bytesToWordsLE_wordsToBytesLE,
         BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, splitMix64_splitMix64Inv]
       exact wordsToBytesLE_bytesToWordsLE z⟩

private theorem bytesToWordsLE_zeroBytes : bytesToWordsLE (zeroBytes 64) = fun _ ↦ 0#64 := by
  funext w
  simp [bytesToWordsLE, bytesToWordLE, zeroBytes]

/-- Witness that the Section 5.4 output transform (`main.tex:185`) and the simplified Appendix A.2
pseudocode formula (`main.tex:524`) disagree on the all-zero state. -/
theorem outputTransform_ne_appendixOutputTransform :
    outputTransform (zeroBytes 64, zeroBytes 64) ≠
      appendixOutputTransform (zeroBytes 64, zeroBytes 64) := by
  intro h
  have hw := congrArg bytesToWordsLE h
  simp only [outputTransform, appendixOutputTransform, bytesToWordsLE_wordsToBytesLE] at hw
  have h0 := congrFun hw 0
  have hinj := splitMix64_bijective.1 h0
  simp only [outputMaskWords, bytesToWordsLE_zeroBytes] at hinj
  revert hinj
  decide

end Papers.arxiv_2602_17900
